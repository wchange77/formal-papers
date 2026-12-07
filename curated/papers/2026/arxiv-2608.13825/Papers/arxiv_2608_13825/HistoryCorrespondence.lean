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

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Kernel.Composition.MeasureCompProd
public import Papers.arxiv_2608_13825.InformationState

/-!
# Measurable History Correspondence and Policy Classes

This module formalizes the one-stage conditional cost identity, the Borel-measurable
correspondence between observable histories and information-state histories, and the canonical
Ionescu–Tulcea trajectory spaces and policy correspondence maps for partially observable control
under finite partition-based observations under standard Lean axioms:

- Conditional and unconditional expectation equivalence of the hidden-state stage cost
  $c(X_t, U_t)$ and the filtered stage cost $g(I_t, U_t)$.
- Measurable observable and information-state history spaces $\mathsf{H}_t^{\mathrm{o}}$ and
  $\mathsf{H}_t^{\mathrm{I}}$, the recursive Bayesian filter map
  $\Gamma_t : \mathsf{H}_t^{\mathrm{o}} \to \mathsf{H}_t^{\mathrm{I}}$, the class-label projection
  $\Lambda_t : \mathsf{H}_t^{\mathrm{I}} \to \mathsf{H}_t^{\mathrm{o}}$ satisfying
  $\Lambda_t \circ \Gamma_t = \mathrm{id}$, Borel measurability of
  $\Gamma_t(\mathsf{H}_t^{\mathrm{o}})$, and $\mathbb{P}$-almost-sure pathwise consistency along
  `BasicModelAssumptions`.
- Canonical infinite-horizon sample spaces `PomdpSampleSpace` and `InfoMdpSampleSpace`,
  randomized and admissible history-dependent policy classes (`ObsPolicy`, `AdmissibleObsPolicy`,
  `InfoPolicy`, `AdmissibleInfoPolicy`), trajectory laws `pomdpTrajMeasure` and
  `infoMdpTrajMeasure` constructed via `ProbabilityTheory.Kernel.trajMeasure`, and bidirectional
  policy pullback/extension maps.

## Main declarations

* `Papers.arxiv_2608_13825.condExp_stageCost_ae_eq_filteredCost`,
  `Papers.arxiv_2608_13825.condExp_stageCost_ae_eq_filteredCost_bdd`,
  `Papers.arxiv_2608_13825.integral_stageCost_eq_filteredCost`: conditional and unconditional
  one-stage cost equivalence $\mathbb{E}[c(X_t, U_t) \mid \mathcal{H}_t] = g(I_t, U_t)$.
* `Papers.arxiv_2608_13825.ObsHistorySpace`, `Papers.arxiv_2608_13825.RawObsHistorySpace`,
  `Papers.arxiv_2608_13825.InfoHistorySpace`, `Papers.arxiv_2608_13825.initInfoState`,
  `Papers.arxiv_2608_13825.obsToInfoHistory`, `Papers.arxiv_2608_13825.infoToObsHistory`,
  `Papers.arxiv_2608_13825.infoToObsHistory_comp_obsToInfoHistory`,
  `Papers.arxiv_2608_13825.obsToInfoHistory_sampleObsHistory_ae_eq`: measurable history spaces,
  recursive filter map $\Gamma_t$, class-label projection $\Lambda_t$, left-inverse identity, and
  almost-sure pathwise consistency.
* `Papers.arxiv_2608_13825.ObsPolicy`, `Papers.arxiv_2608_13825.AdmissibleObsPolicy`,
  `Papers.arxiv_2608_13825.InfoPolicy`, `Papers.arxiv_2608_13825.AdmissibleInfoPolicy`,
  `Papers.arxiv_2608_13825.pomdpTrajMeasure`, `Papers.arxiv_2608_13825.infoMdpTrajMeasure`,
  `Papers.arxiv_2608_13825.obsToInfoPolicy`, `Papers.arxiv_2608_13825.infoToObsPolicy`:
  canonical Ionescu–Tulcea trajectory measures and policy correspondence maps.

## Source correspondence

* Section 5.6 (, ,
  , ,
  , `arXiv:2608.13825v1`).
* Appendix B (, `arXiv:2608.13825v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_13825

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Filtered stage cost conditional expectation -/

private structure SubMeasEq (Ω : Type*) (_𝒢 : MeasurableSpace Ω) where val : Ω

private instance instMeasurableSpaceSubMeasEq {Ω : Type*} (𝒢 : MeasurableSpace Ω) :
    MeasurableSpace (SubMeasEq Ω 𝒢) := 𝒢.comap SubMeasEq.val

private def toSubMeasEq {Ω : Type*} (𝒢 : MeasurableSpace Ω) (ω : Ω) : SubMeasEq Ω 𝒢 := ⟨ω⟩

private theorem measurable_toSubMeasEq {Ω : Type*} {𝒢 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (h𝒢 : 𝒢 ≤ mΩ) : Measurable (toSubMeasEq 𝒢) := by
  rw [measurable_iff_comap_le]
  exact (MeasurableSpace.comap_comp.trans MeasurableSpace.comap_id).trans_le h𝒢

private def subMeasEqKernel {Ω 𝒳 : Type*} {𝒢 : MeasurableSpace Ω} [MeasurableSpace 𝒳]
    (π : Ω → ProbabilityMeasure 𝒳) (hπ : Measurable[𝒢] π) : Kernel (SubMeasEq Ω 𝒢) 𝒳 :=
  ⟨fun ω ↦ (π ω.val : Measure 𝒳),
    fun _ hs ↦ (@Measurable.of_comap_le (SubMeasEq Ω 𝒢) Ω _ 𝒢 SubMeasEq.val le_rfl)
      (hπ (measurable_subtype_coe hs))⟩

private instance instIsMarkovKernelSubMeasEqKernel {Ω 𝒳 : Type*} {𝒢 : MeasurableSpace Ω}
    [MeasurableSpace 𝒳] (π : Ω → ProbabilityMeasure 𝒳) (hπ : Measurable[𝒢] π) :
    IsMarkovKernel (subMeasEqKernel π hπ) := ⟨fun ω ↦ (π ω.val).prop⟩

private theorem compProd_subMeasEq_eq_map {Ω 𝒳 : Type*} {𝒢 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳] {P : Measure Ω} [IsFiniteMeasure P]
    {h𝒢 : 𝒢 ≤ mΩ} {X_t : Ω → 𝒳} {π : Ω → ProbabilityMeasure 𝒳}
    (hπ : IsRegularCondProbVersion 𝒢 P h𝒢 X_t π) (hX : Measurable X_t) :
    (P.map (toSubMeasEq 𝒢)) ⊗ₘ subMeasEqKernel π hπ.measurable =
      P.map (fun ω ↦ (toSubMeasEq 𝒢 ω, X_t ω)) := by
  have hsub : Measurable (toSubMeasEq 𝒢) := measurable_toSubMeasEq h𝒢
  have hP' : IsFiniteMeasure (P.map (toSubMeasEq 𝒢)) := Measure.isFiniteMeasure_map P _
  let κ := subMeasEqKernel π hπ.measurable
  refine Measure.ext_prod fun {A} {C} hA hC ↦ ?_
  rw [Measure.compProd_apply_prod hA hC, Measure.restrict_map hsub hA,
    lintegral_map (κ.measurable_coe hC) hsub,
    Measure.map_apply (hsub.prodMk hX) (hA.prod hC), mk_preimage_prod]
  rcases hA with ⟨D, hD, rfl⟩
  have hreal : ∫ ω in D, (π ω : Measure 𝒳).real C ∂P = P.real (D ∩ X_t ⁻¹' C) := by
    rw [setIntegral_congr_ae (h𝒢 D hD) ((hπ.measureReal_ae_eq_condExp hC).mono fun _ h _ ↦ h)]
    change ∫ ω in D, P[(X_t ⁻¹' C).indicator (fun _ ↦ (1 : ℝ)) | 𝒢] ω ∂P = _
    rw [setIntegral_condExp h𝒢 ((integrable_const (1 : ℝ)).indicator (hX hC)) hD,
      setIntegral_indicator (hX hC), setIntegral_const, smul_eq_mul, mul_one, inter_comm]
  simp_rw [Measure.real] at hreal
  have hm : Measurable fun ω : Ω ↦ (π ω : Measure 𝒳) C := (κ.measurable_coe hC).comp hsub
  rw [integral_toReal hm.aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top _ _)] at hreal
  have hfin : (∫⁻ a in D, (π a : Measure 𝒳) C ∂P) ≠ ⊤ :=
    ((setLIntegral_le_lintegral _ _).trans_lt ((lintegral_mono fun a ↦
      (measure_mono (subset_univ C)).trans_eq (π a).prop.measure_univ).trans_lt
      (by rw [lintegral_const, one_mul]; exact measure_lt_top P univ))).ne
  exact (ENNReal.toReal_eq_toReal_iff' hfin (measure_ne_top P _)).mp hreal

private theorem condExp_regular_pair_ae_eq {Ω 𝒳 𝒰 : Type*} {𝒢 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
    {P : Measure Ω} [IsFiniteMeasure P] {h𝒢 : 𝒢 ≤ mΩ} {X_t : Ω → 𝒳} {U_t : Ω → 𝒰}
    {π : Ω → ProbabilityMeasure 𝒳} (hπ : IsRegularCondProbVersion 𝒢 P h𝒢 X_t π)
    (hX : Measurable X_t) (hU : Measurable[𝒢] U_t) {c : 𝒳 × 𝒰 → ℝ} (hc : Measurable c)
    (hc_int : Integrable (fun ω ↦ c (X_t ω, U_t ω)) P) :
    P[fun ω ↦ c (X_t ω, U_t ω) | 𝒢] =ᵐ[P] fun ω ↦ ∫ x, c (x, U_t ω) ∂(π ω : Measure 𝒳) := by
  have hsub : Measurable (toSubMeasEq 𝒢) := measurable_toSubMeasEq h𝒢
  have hP' : IsFiniteMeasure (P.map (toSubMeasEq 𝒢)) := Measure.isFiniteMeasure_map P _
  let κ := subMeasEqKernel π hπ.measurable
  have hcomp := compProd_subMeasEq_eq_map hπ hX
  have hU' : Measurable fun y : SubMeasEq Ω 𝒢 ↦ U_t y.val := fun _ hs ↦
    (@Measurable.of_comap_le (SubMeasEq Ω 𝒢) Ω _ 𝒢 SubMeasEq.val le_rfl) (hU hs)
  let Ψ : SubMeasEq Ω 𝒢 × 𝒳 → ℝ := fun p ↦ c (p.2, U_t p.1.val)
  have hΨ : Measurable Ψ := hc.comp (measurable_snd.prodMk (hU'.comp measurable_fst))
  have hPair : Measurable fun ω ↦ (toSubMeasEq 𝒢 ω, X_t ω) := hsub.prodMk hX
  have hProdInt : Integrable Ψ ((P.map (toSubMeasEq 𝒢)) ⊗ₘ κ) := by
    rw [hcomp]; exact (integrable_map_measure hΨ.aestronglyMeasurable hPair.aemeasurable).mpr hc_int
  have hNormInt' := (Measure.integrable_compProd_iff hΨ.aestronglyMeasurable).mp hProdInt |>.2
  have hSM' : StronglyMeasurable fun y : SubMeasEq Ω 𝒢 ↦ ∫ x, Ψ (y, x) ∂κ y :=
    hΨ.stronglyMeasurable.integral_kernel_prod_right'
  have hSM : StronglyMeasurable[𝒢] fun ω ↦ ∫ x, c (x, U_t ω) ∂(π ω : Measure 𝒳) :=
    hSM'.comp_measurable (@measurable_toSubMeasEq Ω 𝒢 𝒢 le_rfl)
  have hNormInt : Integrable (fun ω ↦ ∫ x, ‖c (x, U_t ω)‖ ∂(π ω : Measure 𝒳)) P :=
    (integrable_map_measure
      hΨ.norm.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable
      hsub.aemeasurable).mp hNormInt'
  have hInt : Integrable (fun ω ↦ ∫ x, c (x, U_t ω) ∂(π ω : Measure 𝒳)) P :=
    ⟨(hSM.mono h𝒢).aestronglyMeasurable,
      hNormInt.hasFiniteIntegral.mono' (ae_of_all _ fun _ ↦ norm_integral_le_integral_norm _)⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq h𝒢 hc_int
    (fun _ _ _ ↦ hInt.integrableOn) (fun A hA _ ↦ ?_) hSM.aestronglyMeasurable).symm
  let A' : Set (SubMeasEq Ω 𝒢) := SubMeasEq.val ⁻¹' A
  have hA' : MeasurableSet A' := ⟨A, hA, rfl⟩
  change ∫ ω in toSubMeasEq 𝒢 ⁻¹' A',
      (fun y : SubMeasEq Ω 𝒢 ↦ ∫ x, Ψ (y, x) ∂κ y) (toSubMeasEq 𝒢 ω) ∂P = _
  rw [← setIntegral_map hA' hSM'.aestronglyMeasurable hsub.aemeasurable]
  simp_rw [show ∀ y : SubMeasEq Ω 𝒢, ∫ x, Ψ (y, x) ∂κ y = ∫ x in Set.univ, Ψ (y, x) ∂κ y from
    fun _ ↦ by simp]
  rw [← Measure.setIntegral_compProd hA' MeasurableSet.univ hProdInt.integrableOn, hcomp,
    setIntegral_map (hA'.prod MeasurableSet.univ) hΨ.aestronglyMeasurable hPair.aemeasurable]
  have hpre : (fun ω ↦ (toSubMeasEq 𝒢 ω, X_t ω)) ⁻¹' (A' ×ˢ Set.univ) = A := by
    ext ω; simp [A', toSubMeasEq]
  rw [hpre]; rfl

/-- Joint Borel measurability of the uncurried filtered one-stage cost
$(I, u) \mapsto g(I, u) = \int_{\mathcal{X}} c(x, u)\,\mu(dx)$ on $\mathcal{I} \times
\mathcal{U}$. -/
theorem measurable_uncurry_filteredCost {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒰] {m r : ℕ} {Part : ObservablePartition 𝒳 m r}
    {c : 𝒳 × 𝒰 → ℝ} (hc : Measurable c) :
    Measurable fun p : InfoSpace Part × 𝒰 ↦ filteredCost c p.1 p.2 := by
  let κ : Kernel (InfoSpace Part × 𝒰) 𝒳 :=
    ⟨fun p ↦ (p.1.belief : Measure 𝒳),
      measurable_subtype_coe.comp (InfoSpace.measurable_belief.comp measurable_fst)⟩
  have : IsMarkovKernel κ := ⟨fun p ↦ p.1.belief.prop⟩
  have hΨ : Measurable fun q : (InfoSpace Part × 𝒰) × 𝒳 ↦ c (q.2, q.1.2) :=
    hc.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  simp_rw [filteredCost_apply]
  exact (hΨ.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

section FilteredStageCost

variable {Ω 𝒳 𝒰 E V : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
  [MeasurableSpace E] [MeasurableSpace V] {m r : ℕ}
  (M : BasicModelAssumptions Ω 𝒳 𝒰 E V m r) (Z : ZeroMassBranchReference M.part) (t : ℕ)

/-- Conditional expectation identity $\mathbb{E}[c(X_t, U_t) \mid \mathcal{H}_t] = g(I_t, U_t)$
holding $\mathbb{P}$-almost surely for integrable $c(X_t, U_t)$. -/
theorem condExp_stageCost_ae_eq_filteredCost {c : 𝒳 × 𝒰 → ℝ} (hc : Measurable c)
    (hc_int : Integrable (fun ω ↦ c (M.X t ω, M.U t ω)) M.P) :
    M.P[fun ω ↦ c (M.X t ω, M.U t ω) | ctrlFiltration (obsProcess M.part M.X) M.U t] =ᵐ[M.P]
      fun ω ↦ filteredCost c (infoStateProcess M Z t ω) (M.U t ω) :=
  (condExp_regular_pair_ae_eq (M.isRegular_π t) (M.measurable_X t)
    (M.admissible.nonanticipative t) hc hc_int).trans
    ((infoStateProcess_belief_ae_eq M Z t).symm.mono fun _ hω ↦ by
      simp only [filteredCost_apply, hω])

/-- Integrability of the filtered one-stage cost $g(I_t, U_t)$ when $c(X_t, U_t)$ is integrable. -/
theorem integrable_filteredCost_of_integrable {c : 𝒳 × 𝒰 → ℝ} (hc : Measurable c)
    (hc_int : Integrable (fun ω ↦ c (M.X t ω, M.U t ω)) M.P) :
    Integrable (fun ω ↦ filteredCost c (infoStateProcess M Z t ω) (M.U t ω)) M.P :=
  (integrable_condExp (μ := M.P) (m := ctrlFiltration (obsProcess M.part M.X) M.U t)).congr
    (condExp_stageCost_ae_eq_filteredCost M Z t hc hc_int)

/-- Unconditional one-stage expected cost identity $\mathbb{E}[c(X_t, U_t)] =
\mathbb{E}[g(I_t, U_t)]$ for integrable $c(X_t, U_t)$. -/
theorem integral_stageCost_eq_filteredCost {c : 𝒳 × 𝒰 → ℝ} (hc : Measurable c)
    (hc_int : Integrable (fun ω ↦ c (M.X t ω, M.U t ω)) M.P) :
    ∫ ω, c (M.X t ω, M.U t ω) ∂M.P =
      ∫ ω, filteredCost c (infoStateProcess M Z t ω) (M.U t ω) ∂M.P := by
  rw [← integral_condExp (M.ctrlFiltration_le t) (f := fun ω ↦ c (M.X t ω, M.U t ω))]
  exact integral_congr_ae (condExp_stageCost_ae_eq_filteredCost M Z t hc hc_int)

/-- Conditional expectation identity $\mathbb{E}[c(X_t, U_t) \mid \mathcal{H}_t] = g(I_t, U_t)$
specialized to bounded Borel measurable stage costs. -/
theorem condExp_stageCost_ae_eq_filteredCost_bdd {c : 𝒳 × 𝒰 → ℝ} (hc : Measurable c)
    (hc_bdd : ∃ C_c : ℝ, ∀ x u, |c (x, u)| ≤ C_c) :
    M.P[fun ω ↦ c (M.X t ω, M.U t ω) | ctrlFiltration (obsProcess M.part M.X) M.U t] =ᵐ[M.P]
      fun ω ↦ filteredCost c (infoStateProcess M Z t ω) (M.U t ω) := by
  obtain ⟨C_c, hC⟩ := hc_bdd
  exact condExp_stageCost_ae_eq_filteredCost M Z t hc (Integrable.of_bound
    (hc.comp ((M.measurable_X t).prodMk (M.measurable_U t))).aestronglyMeasurable C_c
    (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hC (M.X t ω) (M.U t ω)))

/-- Unconditional one-stage expected cost identity $\mathbb{E}[c(X_t, U_t)] =
\mathbb{E}[g(I_t, U_t)]$ for bounded Borel measurable stage costs. -/
theorem integral_stageCost_eq_filteredCost_bdd {c : 𝒳 × 𝒰 → ℝ} (hc : Measurable c)
    (hc_bdd : ∃ C_c : ℝ, ∀ x u, |c (x, u)| ≤ C_c) :
    ∫ ω, c (M.X t ω, M.U t ω) ∂M.P =
      ∫ ω, filteredCost c (infoStateProcess M Z t ω) (M.U t ω) ∂M.P := by
  obtain ⟨C_c, hC⟩ := hc_bdd
  exact integral_stageCost_eq_filteredCost M Z t hc (Integrable.of_bound
    (hc.comp ((M.measurable_X t).prodMk (M.measurable_U t))).aestronglyMeasurable C_c
    (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hC (M.X t ω) (M.U t ω)))

end FilteredStageCost

/-! ### Measurable history spaces and filter correspondence ($\Gamma_t$ and $\Lambda_t$) -/

private theorem measurable_finSnoc {α : Type*} [MeasurableSpace α] (t : ℕ) :
    Measurable fun p : (Fin t → α) × α ↦ @Fin.snoc t (fun _ ↦ α) p.1 p.2 := by
  refine measurable_pi_iff.mpr fun i ↦ Fin.lastCases ?_ (fun s ↦ ?_) i
  · simp only [Fin.snoc_last]; exact measurable_snd
  · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply s).comp measurable_fst

/-- Observable history space $\mathsf{H}_t^{\mathrm{o}} = \mathsf{J} \times (\mathcal{U} \times
\mathsf{J})^t$ of nonempty observable class labels and applied controls up to time $t$. -/
abbrev ObsHistorySpace {𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    (Part : ObservablePartition 𝒳 m r) (𝒰 : Type*) (t : ℕ) : Type _ :=
  NonemptyObsClass Part × (Fin t → 𝒰 × NonemptyObsClass Part)

/-- Ambient raw observation-control history space $\mathsf{O}^{t+1} \times \mathcal{U}^t$ matching
`ctrlHistoryTuple`. -/
abbrev RawObsHistorySpace (r : ℕ) (𝒰 : Type*) (t : ℕ) : Type _ :=
  (Fin (t + 1) → Fin (r + 1)) × (Fin t → 𝒰)

section HistoryDefs

variable {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}

/-- Canonical embedding of an observable history $h_o \in \mathsf{H}_t^{\mathrm{o}}$ into the
ambient tuple space $\mathsf{O}^{t+1} \times \mathcal{U}^t$. -/
def obsHistoryToRaw {Part : ObservablePartition 𝒳 m r} (t : ℕ)
    (h_o : ObsHistorySpace Part 𝒰 t) : RawObsHistorySpace r 𝒰 t :=
  (Fin.cases h_o.1.1 (fun s ↦ (h_o.2 s).2.1), fun s ↦ (h_o.2 s).1)

theorem obsHistoryToRaw_apply {Part : ObservablePartition 𝒳 m r} (t : ℕ)
    (h_o : ObsHistorySpace Part 𝒰 t) :
    obsHistoryToRaw t h_o = (Fin.cases h_o.1.1 (fun s ↦ (h_o.2 s).2.1), fun s ↦ (h_o.2 s).1) :=
  rfl

/-- `obsHistoryToRaw` is Borel measurable at every stage $t \in \mathbb{N}$. -/
theorem measurable_obsHistoryToRaw [MeasurableSpace 𝒰] (Part : ObservablePartition 𝒳 m r)
    (t : ℕ) : Measurable (obsHistoryToRaw (Part := Part) (𝒰 := 𝒰) t) := by
  refine Measurable.prodMk (measurable_pi_iff.mpr fun i ↦ ?_)
    (measurable_pi_iff.mpr fun s ↦
      measurable_fst.comp ((measurable_pi_apply s).comp measurable_snd))
  exact Fin.cases (measurable_subtype_coe.comp measurable_fst)
    (fun s ↦ measurable_subtype_coe.comp
      (measurable_snd.comp ((measurable_pi_apply s).comp measurable_snd))) i

/-- Appends a control-observation pair $(U_t, Y_{t+1})$ to an observable history
$H_t^{\mathrm{o}} \in \mathsf{H}_t^{\mathrm{o}}$. -/
def obsHistoryAppend (Part : ObservablePartition 𝒳 m r) (t : ℕ)
    (p : (ObsHistorySpace Part 𝒰 t × 𝒰) × NonemptyObsClass Part) :
    ObsHistorySpace Part 𝒰 (t + 1) :=
  (p.1.1.1, @Fin.snoc t (fun _ ↦ 𝒰 × NonemptyObsClass Part) p.1.1.2 (p.1.2, p.2))

theorem obsHistoryAppend_apply (Part : ObservablePartition 𝒳 m r) (t : ℕ)
    (p : (ObsHistorySpace Part 𝒰 t × 𝒰) × NonemptyObsClass Part) :
    obsHistoryAppend Part t p =
      (p.1.1.1, @Fin.snoc t (fun _ ↦ 𝒰 × NonemptyObsClass Part) p.1.1.2 (p.1.2, p.2)) := rfl

/-- `obsHistoryAppend` is Borel measurable at every stage $t \in \mathbb{N}$. -/
theorem measurable_obsHistoryAppend [MeasurableSpace 𝒰] (Part : ObservablePartition 𝒳 m r)
    (t : ℕ) : Measurable (obsHistoryAppend Part (𝒰 := 𝒰) t) :=
  (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
    ((measurable_finSnoc t).comp
      ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))

/-- Information-state history space $\mathsf{H}_t^{\mathrm{I}} = \mathcal{I} \times (\mathcal{U}
\times \mathcal{I})^t$ up to time $t$. -/
abbrev InfoHistorySpace (Part : ObservablePartition 𝒳 m r) (𝒰 : Type*) (t : ℕ) : Type _ :=
  InfoSpace Part × (Fin t → 𝒰 × InfoSpace Part)

/-- Current stage-$t$ observable class label $Y_t \in \mathsf{J}$ of an observable history
$h_o \in \mathsf{H}_t^{\mathrm{o}}$. -/
def obsHistoryCurrent {Part : ObservablePartition 𝒳 m r} :
    ∀ {t : ℕ}, ObsHistorySpace Part 𝒰 t → NonemptyObsClass Part
  | 0, h_o => h_o.1
  | t + 1, h_o => (h_o.2 (Fin.last t)).2

@[simp, grind =]
theorem obsHistoryCurrent_zero {Part : ObservablePartition 𝒳 m r}
    (h_o : ObsHistorySpace Part 𝒰 0) : obsHistoryCurrent h_o = h_o.1 := rfl

@[simp, grind =]
theorem obsHistoryCurrent_succ {Part : ObservablePartition 𝒳 m r} {t : ℕ}
    (h_o : ObsHistorySpace Part 𝒰 (t + 1)) : obsHistoryCurrent h_o = (h_o.2 (Fin.last t)).2 := rfl

/-- Current stage-$t$ information state $I_t \in \mathcal{I}$ of an information history
$h_I \in \mathsf{H}_t^{\mathrm{I}}$. -/
def infoHistoryCurrent {Part : ObservablePartition 𝒳 m r} :
    ∀ {t : ℕ}, InfoHistorySpace Part 𝒰 t → InfoSpace Part
  | 0, h_I => h_I.1
  | t + 1, h_I => (h_I.2 (Fin.last t)).2

@[simp, grind =]
theorem infoHistoryCurrent_zero {Part : ObservablePartition 𝒳 m r}
    (h_I : InfoHistorySpace Part 𝒰 0) : infoHistoryCurrent h_I = h_I.1 := rfl

@[simp, grind =]
theorem infoHistoryCurrent_succ {Part : ObservablePartition 𝒳 m r} {t : ℕ}
    (h_I : InfoHistorySpace Part 𝒰 (t + 1)) :
    infoHistoryCurrent h_I = (h_I.2 (Fin.last t)).2 := rfl

/-- `infoHistoryCurrent` is Borel measurable at every stage $t \in \mathbb{N}$. -/
theorem measurable_infoHistoryCurrent [MeasurableSpace 𝒰] (Part : ObservablePartition 𝒳 m r)
    (t : ℕ) : Measurable (infoHistoryCurrent (Part := Part) (𝒰 := 𝒰) (t := t)) := by
  cases t with
  | zero => exact measurable_fst
  | succ t => exact measurable_snd.comp ((measurable_pi_apply (Fin.last t)).comp measurable_snd)

/-- Appends a control-state pair $(U_t, I_{t+1})$ to an information history $H_t^{\mathrm{I}}$. -/
def infoHistoryAppend {Part : ObservablePartition 𝒳 m r} (t : ℕ)
    (p : (InfoHistorySpace Part 𝒰 t × 𝒰) × InfoSpace Part) : InfoHistorySpace Part 𝒰 (t + 1) :=
  (p.1.1.1, @Fin.snoc t (fun _ ↦ 𝒰 × InfoSpace Part) p.1.1.2 (p.1.2, p.2))

theorem infoHistoryAppend_apply {Part : ObservablePartition 𝒳 m r} (t : ℕ)
    (p : (InfoHistorySpace Part 𝒰 t × 𝒰) × InfoSpace Part) :
    infoHistoryAppend t p =
      (p.1.1.1, @Fin.snoc t (fun _ ↦ 𝒰 × InfoSpace Part) p.1.1.2 (p.1.2, p.2)) := rfl

/-- `infoHistoryAppend` is Borel measurable at every stage $t \in \mathbb{N}$. -/
theorem measurable_infoHistoryAppend [MeasurableSpace 𝒰] (Part : ObservablePartition 𝒳 m r)
    (t : ℕ) : Measurable (infoHistoryAppend (Part := Part) (𝒰 := 𝒰) t) :=
  (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
    ((measurable_finSnoc t).comp
      ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))

end HistoryDefs

section HistoryCorrespondence

variable {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] {m r : ℕ}
  (Part : ObservablePartition 𝒳 m r)

/-- Initial Bayes information state $I_0 = (k_0, \mu_0^{O_{k_0}})$ induced by an initial prior
$\mu_0 \in \mathcal{P}(\mathcal{X})$ and observed initial class $k_0 \in \mathsf{J}$, falling back
to the fixed reference measure $\rho_{k_0}$ when $\mu_0(O_{k_0}) = 0$. -/
noncomputable def initInfoState (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳)
    (k₀ : NonemptyObsClass Part) : InfoSpace Part := by
  classical
  exact if h : (μ₀ : Measure 𝒳) (Part.obsClass k₀.1) = 0
    then InfoSpace.mk' k₀ (Z.ref k₀.1 k₀.2) (Z.ref_obsClass_eq_one k₀.1 k₀.2)
    else InfoSpace.mk' k₀ (condProbMeasure μ₀ (Part.obsClass k₀.1) h)
      (condProbMeasure_self μ₀ (Part.obsClass k₀.1) h)

@[simp, grind =]
theorem initInfoState_obsLabel (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳)
    (k₀ : NonemptyObsClass Part) : (initInfoState Part Z μ₀ k₀).obsLabel = k₀ := by
  classical dsimp only [initInfoState]; split_ifs <;> rfl

@[simp, grind =]
theorem initInfoState_obsIndex (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳)
    (k₀ : NonemptyObsClass Part) : (initInfoState Part Z μ₀ k₀).obsIndex = k₀.1 := by
  rw [← InfoSpace.val_obsLabel, initInfoState_obsLabel]

theorem initInfoState_belief_of_ne_zero (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) (k₀ : NonemptyObsClass Part)
    (h : (μ₀ : Measure 𝒳) (Part.obsClass k₀.1) ≠ 0) :
    (initInfoState Part Z μ₀ k₀).belief = condProbMeasure μ₀ (Part.obsClass k₀.1) h := by
  classical dsimp only [initInfoState]; split_ifs with h0; exacts [(h h0).elim, rfl]

theorem initInfoState_belief_of_eq_zero (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) (k₀ : NonemptyObsClass Part)
    (h : (μ₀ : Measure 𝒳) (Part.obsClass k₀.1) = 0) :
    (initInfoState Part Z μ₀ k₀).belief = Z.ref k₀.1 k₀.2 := by
  classical dsimp only [initInfoState]; split_ifs; rfl

/-- `initInfoState` is Borel measurable from $\mathsf{J}$ to $\mathcal{I}$. -/
theorem measurable_initInfoState (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) :
    Measurable (initInfoState Part Z μ₀) := Measurable.of_discrete

/-- Recursive Bayesian history mapping $\Gamma_t : \mathsf{H}_t^{\mathrm{o}} \to
\mathsf{H}_t^{\mathrm{I}}$ generating the full information-state history from an observable history
starting from prior $\mu_0$. -/
noncomputable def obsToInfoHistory (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) :
    ∀ (t : ℕ), ObsHistorySpace Part 𝒰 t → InfoHistorySpace Part 𝒰 t
  | 0, h_o => (initInfoState Part Z μ₀ h_o.1, fun s ↦ Fin.elim0 s)
  | t + 1, h_o =>
    let h_prev := obsToInfoHistory Q Z μ₀ t (h_o.1, fun s ↦ h_o.2 s.castSucc)
    let step := h_o.2 (Fin.last t)
    let I_next := infoUpdate Part Q Z (infoHistoryCurrent h_prev) step.1 step.2
    (h_prev.1, @Fin.snoc t (fun _ ↦ 𝒰 × InfoSpace Part) h_prev.2 (step.1, I_next))

theorem obsToInfoHistory_zero (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳)
    (h_o : ObsHistorySpace Part 𝒰 0) :
    obsToInfoHistory Part Q Z μ₀ 0 h_o = (initInfoState Part Z μ₀ h_o.1, fun s ↦ Fin.elim0 s) :=
  rfl

/-- Current stage-$t$ information state $I_t = \mathrm{curr}(\Gamma_t(h_o)) \in \mathcal{I}$
recursively computed from an observable history $h_o \in \mathsf{H}_t^{\mathrm{o}}$. -/
noncomputable def obsToInfoHistoryCurrent (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) (t : ℕ)
    (h_o : ObsHistorySpace Part 𝒰 t) : InfoSpace Part :=
  infoHistoryCurrent (obsToInfoHistory Part Q Z μ₀ t h_o)

theorem obsToInfoHistoryCurrent_def (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) (t : ℕ)
    (h_o : ObsHistorySpace Part 𝒰 t) :
    obsToInfoHistoryCurrent Part Q Z μ₀ t h_o =
      infoHistoryCurrent (obsToInfoHistory Part Q Z μ₀ t h_o) := rfl

@[simp, grind =]
theorem obsToInfoHistoryCurrent_zero (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳)
    (h_o : ObsHistorySpace Part 𝒰 0) :
    obsToInfoHistoryCurrent Part Q Z μ₀ 0 h_o = initInfoState Part Z μ₀ h_o.1 := rfl

@[simp, grind =]
theorem obsToInfoHistoryCurrent_succ (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) (t : ℕ)
    (h_o : ObsHistorySpace Part 𝒰 (t + 1)) :
    obsToInfoHistoryCurrent Part Q Z μ₀ (t + 1) h_o =
      infoUpdate Part Q Z
        (obsToInfoHistoryCurrent Part Q Z μ₀ t (h_o.1, fun s ↦ h_o.2 s.castSucc))
        (h_o.2 (Fin.last t)).1 (h_o.2 (Fin.last t)).2 := by
  simp [obsToInfoHistoryCurrent, obsToInfoHistory]

@[simp]
theorem obsToInfoHistory_obsHistoryAppend (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) (t : ℕ)
    (p : (ObsHistorySpace Part 𝒰 t × 𝒰) × NonemptyObsClass Part) :
    obsToInfoHistory Part Q Z μ₀ (t + 1) (obsHistoryAppend Part t p) =
      infoHistoryAppend t ((obsToInfoHistory Part Q Z μ₀ t p.1.1, p.1.2),
        infoUpdate Part Q Z (obsToInfoHistoryCurrent Part Q Z μ₀ t p.1.1) p.1.2 p.2) := by
  have hprefix : ((obsHistoryAppend Part t p).1,
      fun s : Fin t ↦ (obsHistoryAppend Part t p).2 s.castSucc) = p.1.1 :=
    Prod.ext rfl (funext fun s ↦ by simp [obsHistoryAppend])
  dsimp only [obsToInfoHistory, infoHistoryAppend, obsToInfoHistoryCurrent]
  rw [hprefix]
  exact Prod.ext rfl (funext fun i ↦
    Fin.lastCases (by simp [obsHistoryAppend]) (fun _ ↦ by simp [obsHistoryAppend]) i)

theorem obsToInfoHistoryCurrent_obsHistoryAppend (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) (t : ℕ)
    (p : (ObsHistorySpace Part 𝒰 t × 𝒰) × NonemptyObsClass Part) :
    obsToInfoHistoryCurrent Part Q Z μ₀ (t + 1) (obsHistoryAppend Part t p) =
      infoUpdate Part Q Z (obsToInfoHistoryCurrent Part Q Z μ₀ t p.1.1) p.1.2 p.2 := by
  rw [obsToInfoHistoryCurrent_def, obsToInfoHistory_obsHistoryAppend]
  simp [infoHistoryAppend]

/-- Class-label projection $\Lambda_t : \mathsf{H}_t^{\mathrm{I}} \to \mathsf{H}_t^{\mathrm{o}}$
retaining the observable class coordinate of each information state along the history. -/
def infoToObsHistory (𝒰 : Type*) (t : ℕ)
    (h_I : InfoHistorySpace Part 𝒰 t) : ObsHistorySpace Part 𝒰 t :=
  (h_I.1.obsLabel, fun s ↦ ((h_I.2 s).1, (h_I.2 s).2.obsLabel))

theorem infoToObsHistory_apply (𝒰 : Type*) (t : ℕ) (h_I : InfoHistorySpace Part 𝒰 t) :
    infoToObsHistory Part 𝒰 t h_I =
      (h_I.1.obsLabel, fun s ↦ ((h_I.2 s).1, (h_I.2 s).2.obsLabel)) := rfl

omit [MeasurableSpace 𝒰] in
@[simp]
theorem infoToObsHistory_infoHistoryAppend (t : ℕ)
    (p : (InfoHistorySpace Part 𝒰 t × 𝒰) × InfoSpace Part) :
    infoToObsHistory Part 𝒰 (t + 1) (infoHistoryAppend t p) =
      obsHistoryAppend Part t ((infoToObsHistory Part 𝒰 t p.1.1, p.1.2), p.2.obsLabel) := by
  refine Prod.ext rfl (funext fun i ↦ Fin.lastCases ?_ (fun s ↦ ?_) i)
  · simp [infoToObsHistory, infoHistoryAppend, obsHistoryAppend]
  · simp [infoToObsHistory, infoHistoryAppend, obsHistoryAppend]

/-- Borel measurability of the recursive history map $\Gamma_t : \mathsf{H}_t^{\mathrm{o}} \to
\mathsf{H}_t^{\mathrm{I}}$. -/
theorem measurable_obsToInfoHistory (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) (t : ℕ) :
    Measurable (obsToInfoHistory Part Q Z μ₀ t (𝒰 := 𝒰)) := by
  induction t with
  | zero =>
    exact (measurable_initInfoState Part Z μ₀).comp measurable_fst |>.prodMk
      (measurable_pi_iff.mpr fun s ↦ Fin.elim0 s)
  | succ t ih =>
    have hm_init : Measurable fun h_o : ObsHistorySpace Part 𝒰 (t + 1) ↦
        (h_o.1, fun s : Fin t ↦ h_o.2 s.castSucc) :=
      measurable_fst.prodMk (measurable_pi_iff.mpr fun s ↦
        (measurable_pi_apply s.castSucc).comp measurable_snd)
    have hm_prev := ih.comp hm_init
    have hm_step : Measurable fun h_o : ObsHistorySpace Part 𝒰 (t + 1) ↦ h_o.2 (Fin.last t) :=
      (measurable_pi_apply (Fin.last t)).comp measurable_snd
    have hm_next := (measurable_infoUpdate Part Q Z).comp
      (((measurable_infoHistoryCurrent Part t).comp hm_prev).prodMk hm_step)
    exact (measurable_fst.comp hm_prev).prodMk ((measurable_finSnoc t).comp
      ((measurable_snd.comp hm_prev).prodMk ((measurable_fst.comp hm_step).prodMk hm_next)))

/-- Borel measurability of `obsToInfoHistoryCurrent`. -/
theorem measurable_obsToInfoHistoryCurrent (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) (t : ℕ) :
    Measurable (obsToInfoHistoryCurrent Part Q Z μ₀ t (𝒰 := 𝒰)) :=
  (measurable_infoHistoryCurrent Part t).comp (measurable_obsToInfoHistory Part Q Z μ₀ t)

/-- Borel measurability of the class-label history projection $\Lambda_t :
\mathsf{H}_t^{\mathrm{I}} \to \mathsf{H}_t^{\mathrm{o}}$. -/
theorem measurable_infoToObsHistory (t : ℕ) :
    Measurable (infoToObsHistory Part 𝒰 t) :=
  (InfoSpace.measurable_obsLabel.comp measurable_fst).prodMk
    (measurable_pi_iff.mpr fun s ↦
      (measurable_fst.comp ((measurable_pi_apply s).comp measurable_snd)).prodMk
        (InfoSpace.measurable_obsLabel.comp
          (measurable_snd.comp ((measurable_pi_apply s).comp measurable_snd))))

@[simp, grind =]
theorem infoToObsHistory_obsToInfoHistory (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) (t : ℕ)
    (h_o : ObsHistorySpace Part 𝒰 t) :
    infoToObsHistory Part 𝒰 t (obsToInfoHistory Part Q Z μ₀ t h_o) = h_o := by
  induction t with
  | zero =>
    exact Prod.ext (by simp [infoToObsHistory, obsToInfoHistory]) (funext fun s ↦ Fin.elim0 s)
  | succ t ih =>
    have hprev := ih (h_o.1, fun s ↦ h_o.2 s.castSucc)
    refine Prod.ext ?_ (funext fun i ↦ Fin.lastCases ?_ (fun s ↦ ?_) i)
    · simpa [infoToObsHistory, obsToInfoHistory] using congrArg Prod.fst hprev
    · simp [infoToObsHistory, obsToInfoHistory]
    · simpa [infoToObsHistory, obsToInfoHistory] using congrFun (congrArg Prod.snd hprev) s

/-- Left-inverse identity $\Lambda_t \circ \Gamma_t = \mathrm{id}$ on
$\mathsf{H}_t^{\mathrm{o}}$. -/
theorem infoToObsHistory_comp_obsToInfoHistory (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) (t : ℕ) :
    infoToObsHistory Part 𝒰 t ∘ obsToInfoHistory Part Q Z μ₀ t = id :=
  funext (infoToObsHistory_obsToInfoHistory Part Q Z μ₀ t)

@[simp, grind =]
theorem obsToInfoHistoryCurrent_obsLabel (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) (t : ℕ)
    (h_o : ObsHistorySpace Part 𝒰 t) :
    (obsToInfoHistoryCurrent Part Q Z μ₀ t h_o).obsLabel = obsHistoryCurrent h_o := by
  cases t <;> simp

/-- Borel measurability of the reachable information-history image
$\Gamma_t(\mathsf{H}_t^{\mathrm{o}}) \subseteq \mathsf{H}_t^{\mathrm{I}}$ on standard Borel state
and action spaces. -/
theorem measurableSet_range_obsToInfoHistory [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q] (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) (t : ℕ) :
    MeasurableSet (Set.range (obsToInfoHistory Part Q Z μ₀ t (𝒰 := 𝒰))) := by
  have heq : Set.range (obsToInfoHistory Part Q Z μ₀ t (𝒰 := 𝒰)) =
      {h_I : InfoHistorySpace Part 𝒰 t |
        obsToInfoHistory Part Q Z μ₀ t (infoToObsHistory Part 𝒰 t h_I) = h_I} := by
    ext h_I
    exact ⟨by rintro ⟨h_o, rfl⟩; simp, fun h ↦ ⟨infoToObsHistory Part 𝒰 t h_I, h⟩⟩
  rw [heq]
  exact measurableSet_eq_fun
    ((measurable_obsToInfoHistory Part Q Z μ₀ t).comp (measurable_infoToObsHistory Part t))
    measurable_id

end HistoryCorrespondence

/-- Sample-path observable history $H_t^{\mathrm{o}}(\omega) \in \mathsf{H}_t^{\mathrm{o}}$
extracted from a state process $X$ and control process $U$. -/
noncomputable def sampleObsHistory {Ω 𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    (Part : ObservablePartition 𝒳 m r) (X : ℕ → Ω → 𝒳) (U : ℕ → Ω → 𝒰) (t : ℕ) (ω : Ω) :
    ObsHistorySpace Part 𝒰 t :=
  (NonemptyObsClass.ofPoint Part (X 0 ω),
    fun s ↦ (U s ω, NonemptyObsClass.ofPoint Part (X (s.1 + 1) ω)))

theorem sampleObsHistory_apply {Ω 𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    (Part : ObservablePartition 𝒳 m r) (X : ℕ → Ω → 𝒳) (U : ℕ → Ω → 𝒰) (t : ℕ) (ω : Ω) :
    sampleObsHistory Part X U t ω =
      (NonemptyObsClass.ofPoint Part (X 0 ω),
        fun s : Fin t ↦ (U s.1 ω, NonemptyObsClass.ofPoint Part (X (s.1 + 1) ω))) := rfl

/-- `sampleObsHistory` is measurable whenever each stage state and action map is measurable. -/
theorem measurable_sampleObsHistory {Ω 𝒳 𝒰 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] {m r : ℕ} (Part : ObservablePartition 𝒳 m r)
    {X : ℕ → Ω → 𝒳} {U : ℕ → Ω → 𝒰} (hX : ∀ t, Measurable (X t)) (hU : ∀ t, Measurable (U t))
    (t : ℕ) : Measurable (sampleObsHistory Part X U t) :=
  ((measurable_nonemptyObsClass_ofPoint Part).comp (hX 0)).prodMk
    (measurable_pi_iff.mpr fun s ↦
      (hU s.1).prodMk ((measurable_nonemptyObsClass_ofPoint Part).comp (hX (s.1 + 1))))

@[simp]
theorem obsHistoryToRaw_sampleObsHistory {Ω 𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    (Part : ObservablePartition 𝒳 m r) (X : ℕ → Ω → 𝒳) (U : ℕ → Ω → 𝒰) (t : ℕ) (ω : Ω) :
    obsHistoryToRaw t (sampleObsHistory Part X U t ω) =
      ctrlHistoryTuple (obsProcess Part X) U t ω :=
  Prod.ext (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i) rfl

/-- Sample-path information-state history $H_t^{\mathrm{I}}(\omega) \in \mathsf{H}_t^{\mathrm{I}}$
along a `BasicModelAssumptions` realization. -/
noncomputable def sampleInfoHistory {Ω 𝒳 𝒰 E V : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒰] [MeasurableSpace E] [MeasurableSpace V] {m r : ℕ}
    (M : BasicModelAssumptions Ω 𝒳 𝒰 E V m r) (Z : ZeroMassBranchReference M.part)
    (t : ℕ) (ω : Ω) : InfoHistorySpace M.part 𝒰 t :=
  (infoStateProcess M Z 0 ω, fun s ↦ (M.U s ω, infoStateProcess M Z (s.1 + 1) ω))

theorem sampleInfoHistory_apply {Ω 𝒳 𝒰 E V : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒰] [MeasurableSpace E] [MeasurableSpace V] {m r : ℕ}
    (M : BasicModelAssumptions Ω 𝒳 𝒰 E V m r) (Z : ZeroMassBranchReference M.part)
    (t : ℕ) (ω : Ω) :
    sampleInfoHistory M Z t ω =
      (infoStateProcess M Z 0 ω, fun s : Fin t ↦ (M.U s.1 ω, infoStateProcess M Z (s.1 + 1) ω)) :=
  rfl

/-- Markov kernel mapping an observed class $k \in \mathsf{J}$ to the conditional belief
$\mu^{O_k}$ (with fallback $\rho_k$ on zero-mass classes). -/
noncomputable def initBeliefKernel {𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    (Part : ObservablePartition 𝒳 m r) (Z : ZeroMassBranchReference Part)
    (μ : ProbabilityMeasure 𝒳) : Kernel (NonemptyObsClass Part) 𝒳 :=
  ⟨fun k ↦ ((initInfoState Part Z μ k).belief : Measure 𝒳), Measurable.of_discrete⟩

@[simp, grind =]
theorem initBeliefKernel_apply {𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    (Part : ObservablePartition 𝒳 m r) (Z : ZeroMassBranchReference Part)
    (μ : ProbabilityMeasure 𝒳) (k : NonemptyObsClass Part) :
    initBeliefKernel Part Z μ k = ((initInfoState Part Z μ k).belief : Measure 𝒳) := rfl

/-- `initBeliefKernel` is a Markov probability kernel on $\mathcal{X}$. -/
instance instIsMarkovKernelInitBeliefKernel {𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    (Part : ObservablePartition 𝒳 m r) (Z : ZeroMassBranchReference Part)
    (μ : ProbabilityMeasure 𝒳) : IsMarkovKernel (initBeliefKernel Part Z μ) :=
  ⟨fun k ↦ (initInfoState Part Z μ k).belief.prop⟩

/-- Disintegration of any prior $\mu \in \mathcal{P}(\mathcal{X})$ along its observable class map
`NonemptyObsClass.ofPoint` and posterior kernel `initBeliefKernel`. -/
theorem compProd_initBeliefKernel_eq_map {𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    (Part : ObservablePartition 𝒳 m r) (Z : ZeroMassBranchReference Part)
    (μ : ProbabilityMeasure 𝒳) :
    ((μ : Measure 𝒳).map (NonemptyObsClass.ofPoint Part)) ⊗ₘ initBeliefKernel Part Z μ =
      (μ : Measure 𝒳).map (fun x ↦ (NonemptyObsClass.ofPoint Part x, x)) := by
  have hm_of := measurable_nonemptyObsClass_ofPoint Part
  have hm_pair : Measurable fun x : 𝒳 ↦ (NonemptyObsClass.ofPoint Part x, x) :=
    hm_of.prodMk measurable_id
  have : IsProbabilityMeasure ((μ : Measure 𝒳).map (NonemptyObsClass.ofPoint Part)) :=
    ⟨by rw [Measure.map_apply hm_of MeasurableSet.univ]; simp⟩
  refine Measure.ext_prod fun {S} {C} hS hC ↦ ?_
  rw [Measure.compProd_apply_prod hS hC, Measure.restrict_map hm_of hS,
    lintegral_map ((initBeliefKernel Part Z μ).measurable_coe hC) hm_of,
    Measure.map_apply hm_pair (hS.prod hC)]
  classical
  let J_S : Finset (NonemptyObsClass Part) := Finset.univ.filter (· ∈ S)
  have hpre_S : NonemptyObsClass.ofPoint Part ⁻¹' S = ⋃ k ∈ J_S, Part.obsClass k.1 := by
    ext x; simp only [mem_preimage, mem_iUnion, J_S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx ↦ ⟨NonemptyObsClass.ofPoint Part x, hx, Part.mem_obsClass_obsClassMap x⟩,
      fun ⟨k, hkS, hxk⟩ ↦ by rwa [show NonemptyObsClass.ofPoint Part x = k from
        NonemptyObsClass.ext (Part.obsClassMap_eq_iff.mpr hxk)]⟩
  have hdisj : (J_S : Set (NonemptyObsClass Part)).PairwiseDisjoint
      (fun k ↦ Part.obsClass k.1) :=
    fun k₁ _ k₂ _ hne ↦ Part.pairwiseDisjoint_obsClass fun h ↦ hne (NonemptyObsClass.ext h)
  rw [hpre_S, lintegral_biUnion_finset hdisj (fun k _ ↦ Part.measurableSet_obsClass k.1)]
  have hrhs_pre : (fun x ↦ (NonemptyObsClass.ofPoint Part x, x)) ⁻¹' (S ×ˢ C) =
      ⋃ k ∈ J_S, C ∩ Part.obsClass k.1 := by
    ext x; simp only [mk_preimage_prod, mem_inter_iff, hpre_S, mem_iUnion]
    exact ⟨fun ⟨⟨k, hk, hxk⟩, hxC⟩ ↦ ⟨k, hk, hxC, hxk⟩,
      fun ⟨k, hk, hxC, hxk⟩ ↦ ⟨⟨k, hk, hxk⟩, hxC⟩⟩
  rw [hrhs_pre, measure_biUnion_finset
    (fun k₁ hk₁ k₂ hk₂ hne ↦ (hdisj hk₁ hk₂ hne).mono inter_subset_right inter_subset_right)
    (fun k _ ↦ hC.inter (Part.measurableSet_obsClass k.1))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h0 : (μ : Measure 𝒳) (Part.obsClass k.1) = 0
  · rw [setLIntegral_measure_zero _ _ h0]; exact (measure_mono_null inter_subset_right h0).symm
  · have hconst : EqOn (fun x ↦ initBeliefKernel Part Z μ (NonemptyObsClass.ofPoint Part x) C)
        (fun _ ↦ (μ : Measure 𝒳) (C ∩ Part.obsClass k.1) / (μ : Measure 𝒳) (Part.obsClass k.1))
        (Part.obsClass k.1) := fun x hx ↦ by
      have hk_eq : NonemptyObsClass.ofPoint Part x = k :=
        NonemptyObsClass.ext (Part.obsClassMap_eq_iff.mpr hx)
      simp only [initBeliefKernel_apply, hk_eq, initInfoState_belief_of_ne_zero Part Z μ k h0,
        condProbMeasure_toMeasure_apply μ _ h0 hC]
    rw [setLIntegral_congr_fun (Part.measurableSet_obsClass k.1) hconst, lintegral_const,
      Measure.restrict_apply_univ,
      ENNReal.div_mul_cancel h0 (measure_ne_top (μ : Measure 𝒳) _)]

section PathwiseConsistency

variable {Ω 𝒳 𝒰 E V : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
  [MeasurableSpace E] [MeasurableSpace V] {m r : ℕ}
  (M : BasicModelAssumptions Ω 𝒳 𝒰 E V m r) (Z : ZeroMassBranchReference M.part)

/-- When the initial hidden state $X_0$ has law $\mu_0$, the initial Bayes posterior
`initInfoState` agrees $\mathbb{P}$-almost surely with `infoStateProcess M Z 0`. -/
theorem initInfoState_ae_eq_infoStateProcess_zero {μ₀ : ProbabilityMeasure 𝒳}
    (hX₀ : M.P.map (M.X 0) = (μ₀ : Measure 𝒳)) :
    (fun ω ↦ initInfoState M.part Z μ₀ (NonemptyObsClass.ofPoint M.part (M.X 0 ω))) =ᵐ[M.P]
      infoStateProcess M Z 0 := by
  have := M.standardBorel_𝒳
  let Y := obsProcess M.part M.X
  let k_fn : Ω → NonemptyObsClass M.part := fun ω ↦ NonemptyObsClass.ofPoint M.part (M.X 0 ω)
  let π₀_cand : Ω → ProbabilityMeasure 𝒳 := fun ω ↦ (initInfoState M.part Z μ₀ (k_fn ω)).belief
  have hk_m : Measurable[ctrlFiltration Y M.U 0] k_fn :=
    @Measurable.subtype_mk Ω (Fin (r + 1)) (ctrlFiltration Y M.U 0) _
      (fun j ↦ (M.part.obsClass j).Nonempty) (Y 0) (measurable_Y_ctrlFiltration Y M.U le_rfl)
      (fun ω ↦ ⟨M.X 0 ω, M.part.mem_obsClass_obsClassMap (M.X 0 ω)⟩)
  have hk_ambient : Measurable k_fn := hk_m.mono (M.ctrlFiltration_le 0) le_rfl
  have hm_cand : Measurable[ctrlFiltration Y M.U 0] π₀_cand :=
    fun _ hs ↦ hk_m ((measurable_initInfoState M.part Z μ₀) (InfoSpace.measurable_belief hs))
  have hReg : IsRegularCondProbVersion (ctrlFiltration Y M.U 0) M.P (M.ctrlFiltration_le 0)
      (M.X 0) π₀_cand := by
    refine ⟨hm_cand, fun C hC ↦ ?_⟩
    have hSM : StronglyMeasurable[ctrlFiltration Y M.U 0]
        (fun ω ↦ (π₀_cand ω : Measure 𝒳).real C) :=
      ((@ProbabilityMeasure.measurable_iff_forall_measurableSet_apply
        Ω 𝒳 (ctrlFiltration Y M.U 0) _ _).mp hm_cand C hC).ennreal_toReal.stronglyMeasurable
    have hInt_cand : Integrable (fun ω ↦ (π₀_cand ω : Measure 𝒳).real C) M.P :=
      Integrable.of_bound (hSM.mono (M.ctrlFiltration_le 0)).aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]
          exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one)
    refine ae_eq_condExp_of_forall_setIntegral_eq (M.ctrlFiltration_le 0)
      ((integrable_const (1 : ℝ)).indicator (M.measurable_X 0 hC))
      (fun _ _ _ ↦ hInt_cand.integrableOn) (fun E_set hE _ ↦ ?_) hSM.aestronglyMeasurable
    rw [ctrlFiltration_zero] at hE
    rcases hE with ⟨S, _, rfl⟩
    let S' : Set (NonemptyObsClass M.part) := Subtype.val ⁻¹' S
    have hcomp := compProd_initBeliefKernel_eq_map M.part Z μ₀
    have hm_pair : Measurable fun x : 𝒳 ↦ (NonemptyObsClass.ofPoint M.part x, x) :=
      (measurable_nonemptyObsClass_ofPoint M.part).prodMk measurable_id
    have hmap_k : M.P.map k_fn = (μ₀ : Measure 𝒳).map (NonemptyObsClass.ofPoint M.part) := by
      rw [← hX₀, Measure.map_map (measurable_nonemptyObsClass_ofPoint M.part) (M.measurable_X 0)]
      rfl
    have hprod_eq := congrArg (fun ν ↦ ν (S' ×ˢ C)) hcomp
    rw [Measure.compProd_apply_prod MeasurableSet.of_discrete hC, ← hmap_k,
      Measure.restrict_map hk_ambient MeasurableSet.of_discrete,
      lintegral_map ((initBeliefKernel M.part Z μ₀).measurable_coe hC) hk_ambient, ← hX₀,
      Measure.map_map hm_pair (M.measurable_X 0),
      Measure.map_apply (hm_pair.comp (M.measurable_X 0))
        (MeasurableSet.of_discrete.prod hC)] at hprod_eq
    have htoReal := congrArg ENNReal.toReal hprod_eq
    have hm_fn : Measurable fun a : Ω ↦ (initBeliefKernel M.part Z μ₀ (k_fn a)) C :=
      ((initBeliefKernel M.part Z μ₀).measurable_coe hC).comp hk_ambient
    rw [← integral_toReal (μ := M.P.restrict (k_fn ⁻¹' S')) hm_fn.aemeasurable
      (ae_of_all _ fun _ ↦ measure_lt_top _ _)] at htoReal
    rw [show k_fn ⁻¹' S' = obsProcess M.part M.X 0 ⁻¹' S from rfl] at htoReal
    have hrhs : ∫ x in obsProcess M.part M.X 0 ⁻¹' S,
        ((C.indicator fun _ ↦ (1 : ℝ)) ∘ M.X 0) x ∂M.P =
        (M.P ((fun x ↦ (NonemptyObsClass.ofPoint M.part x, x)) ∘ M.X 0 ⁻¹' (S' ×ˢ C))).toReal := by
      have hind : ((C.indicator fun _ ↦ (1 : ℝ)) ∘ M.X 0) =
          (M.X 0 ⁻¹' C).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; by_cases h : M.X 0 ω ∈ C <;> simp [Set.indicator, h]
      rw [hind, setIntegral_indicator (M.measurable_X 0 hC), setIntegral_const, smul_eq_mul,
        mul_one, Measure.real]
      refine congrArg ENNReal.toReal (congrArg _ (Set.ext fun ω ↦ ?_))
      simp only [mem_inter_iff, mem_preimage, obsProcess_apply, Function.comp_apply, mem_prod,
        and_comm]
      exact Iff.rfl
    rw [hrhs]; simpa [π₀_cand, initBeliefKernel_apply, Measure.real] using htoReal
  refine (hReg.ae_eq (M.isRegular_π 0) |>.and (infoStateProcess_belief_ae_eq M Z 0)).mono
    fun ω ⟨h₁, h₂⟩ ↦ InfoSpace.ext (by simp) (h₁.trans h₂.symm)

/-- Almost-sure sample-path consistency of the recursively filtered belief state
`obsToInfoHistoryCurrent` with `infoStateProcess M Z t` at every stage $t \in \mathbb{N}$. -/
theorem obsToInfoHistoryCurrent_sampleObsHistory_ae_eq {μ₀ : ProbabilityMeasure 𝒳}
    (hX₀ : M.P.map (M.X 0) = (μ₀ : Measure 𝒳)) (t : ℕ) :
    (fun ω ↦ obsToInfoHistoryCurrent M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε) Z μ₀ t
      (sampleObsHistory M.part M.X M.U t ω)) =ᵐ[M.P] infoStateProcess M Z t := by
  induction t with
  | zero => exact initInfoState_ae_eq_infoStateProcess_zero M Z hX₀
  | succ t ih =>
    refine (ih.and (infoStateProcess_succ_ae_eq M Z t)).mono fun ω ⟨h_prev, h_succ⟩ ↦ ?_
    have hprefix : ((sampleObsHistory M.part M.X M.U (t + 1) ω).1,
        fun s : Fin t ↦ (sampleObsHistory M.part M.X M.U (t + 1) ω).2 s.castSucc) =
        sampleObsHistory M.part M.X M.U t ω := rfl
    dsimp only at h_prev h_succ ⊢
    rw [obsToInfoHistoryCurrent_succ, hprefix, h_prev, h_succ]; rfl

/-- Almost-sure sample-path consistency of the full recursively filtered information history
$\Gamma_t(H_t^{\mathrm{o}})$ with `sampleInfoHistory M Z t` at every stage $t \in \mathbb{N}$. -/
theorem obsToInfoHistory_sampleObsHistory_ae_eq {μ₀ : ProbabilityMeasure 𝒳}
    (hX₀ : M.P.map (M.X 0) = (μ₀ : Measure 𝒳)) (t : ℕ) :
    (fun ω ↦ obsToInfoHistory M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε) Z μ₀ t
      (sampleObsHistory M.part M.X M.U t ω)) =ᵐ[M.P] sampleInfoHistory M Z t := by
  induction t with
  | zero =>
    refine (initInfoState_ae_eq_infoStateProcess_zero M Z hX₀).mono fun ω h₀ ↦
      Prod.ext h₀ (funext fun s ↦ Fin.elim0 s)
  | succ t ih =>
    refine (ih.and (obsToInfoHistoryCurrent_sampleObsHistory_ae_eq M Z hX₀ (t + 1))).mono
      fun ω ⟨h_prev, h_curr⟩ ↦ ?_
    have hprefix : ((sampleObsHistory M.part M.X M.U (t + 1) ω).1,
        fun s : Fin t ↦ (sampleObsHistory M.part M.X M.U (t + 1) ω).2 s.castSucc) =
        sampleObsHistory M.part M.X M.U t ω := rfl
    dsimp only [sampleInfoHistory] at h_prev h_curr ⊢
    refine Prod.ext ?_ (funext fun i ↦ Fin.lastCases ?_ (fun s ↦ ?_) i)
    · simpa [obsToInfoHistory, hprefix] using congrArg Prod.fst h_prev
    · simp only [obsToInfoHistory, Fin.snoc_last]
      exact Prod.ext rfl (by simpa only [obsToInfoHistoryCurrent, obsToInfoHistory,
        infoHistoryCurrent_succ, Fin.snoc_last, Fin.val_last] using h_curr)
    · simpa [obsToInfoHistory, hprefix] using congrFun (congrArg Prod.snd h_prev) s

end PathwiseConsistency

/-! ### Canonical Ionescu–Tulcea trajectory spaces and policy classes -/

/-- Canonical POMDP infinite-horizon sample-path space $\mathbb{N} \to \mathcal{X} \times
\mathcal{U} \times \mathsf{E} \times \mathsf{V}$. -/
abbrev PomdpSampleSpace (𝒳 𝒰 E V : Type*) : Type _ := ℕ → 𝒳 × 𝒰 × E × V

/-- Stage-$t$ control coordinate $U_t(\omega)$ on `PomdpSampleSpace`. -/
def pomdpAction {𝒳 𝒰 E V : Type*} (t : ℕ) (ω : PomdpSampleSpace 𝒳 𝒰 E V) : 𝒰 := (ω t).2.1

@[simp, grind =]
theorem pomdpAction_apply {𝒳 𝒰 E V : Type*} (t : ℕ) (ω : PomdpSampleSpace 𝒳 𝒰 E V) :
    pomdpAction t ω = (ω t).2.1 := rfl

/-- Stage-$t$ first exogenous perturbation $\eta_{t+1}(\omega)$ on `PomdpSampleSpace`. -/
def pomdpEta {𝒳 𝒰 E V : Type*} (t : ℕ) (ω : PomdpSampleSpace 𝒳 𝒰 E V) : E := (ω t).2.2.1

@[simp, grind =]
theorem pomdpEta_apply {𝒳 𝒰 E V : Type*} (t : ℕ) (ω : PomdpSampleSpace 𝒳 𝒰 E V) :
    pomdpEta t ω = (ω t).2.2.1 := rfl

/-- Stage-$t$ second exogenous perturbation $\varepsilon_{t+1}(\omega)$ on `PomdpSampleSpace`. -/
def pomdpEps {𝒳 𝒰 E V : Type*} (t : ℕ) (ω : PomdpSampleSpace 𝒳 𝒰 E V) : V := (ω t).2.2.2

@[simp, grind =]
theorem pomdpEps_apply {𝒳 𝒰 E V : Type*} (t : ℕ) (ω : PomdpSampleSpace 𝒳 𝒰 E V) :
    pomdpEps t ω = (ω t).2.2.2 := rfl

/-- Recursively generated hidden-state trajectory $X_{t+1}(\omega) = G(X_t(\omega), U_t(\omega),
\eta_{t+1}(\omega), \varepsilon_{t+1}(\omega))$ on `PomdpSampleSpace`. -/
def pomdpState {𝒳 𝒰 E V : Type*} (G : 𝒳 × 𝒰 × E × V → 𝒳) :
    ℕ → PomdpSampleSpace 𝒳 𝒰 E V → 𝒳
  | 0, ω => (ω 0).1
  | t + 1, ω => G (pomdpState G t ω, pomdpAction t ω, pomdpEta t ω, pomdpEps t ω)

@[simp, grind =]
theorem pomdpState_zero {𝒳 𝒰 E V : Type*} (G : 𝒳 × 𝒰 × E × V → 𝒳)
    (ω : PomdpSampleSpace 𝒳 𝒰 E V) : pomdpState G 0 ω = (ω 0).1 := rfl

@[simp, grind =]
theorem pomdpState_succ {𝒳 𝒰 E V : Type*} (G : 𝒳 × 𝒰 × E × V → 𝒳) (t : ℕ)
    (ω : PomdpSampleSpace 𝒳 𝒰 E V) :
    pomdpState G (t + 1) ω =
      G (pomdpState G t ω, pomdpAction t ω, pomdpEta t ω, pomdpEps t ω) := rfl

/-- `pomdpState` satisfies `IsControlledStateDynamics` on `PomdpSampleSpace`. -/
theorem isControlledStateDynamics_pomdpState {𝒳 𝒰 E V : Type*} (G : 𝒳 × 𝒰 × E × V → 𝒳) :
    IsControlledStateDynamics G (pomdpState G) pomdpAction pomdpEta pomdpEps := fun _ _ ↦ rfl

/-- Stage-$s$ hidden state extracted from a stage-$t$ POMDP trajectory prefix ($s \le t + 1$). -/
def pomdpPrefixState {𝒳 𝒰 E V : Type*} (G : 𝒳 × 𝒰 × E × V → 𝒳) (t : ℕ) :
    ∀ (s : ℕ), s ≤ t + 1 → (Π _ : Finset.Iic t, 𝒳 × 𝒰 × E × V) → 𝒳
  | 0, _, w => (w ⟨0, Finset.mem_Iic.mpr (Nat.zero_le t)⟩).1
  | s + 1, hs, w =>
    let step := w ⟨s, Finset.mem_Iic.mpr (Nat.le_of_succ_le_succ hs)⟩
    G (pomdpPrefixState G t s (Nat.le_of_succ_le hs) w, step.2.1, step.2.2.1, step.2.2.2)

@[simp]
theorem pomdpPrefixState_zero {𝒳 𝒰 E V : Type*} (G : 𝒳 × 𝒰 × E × V → 𝒳) (t : ℕ)
    (h0 : 0 ≤ t + 1) (w : Π _ : Finset.Iic t, 𝒳 × 𝒰 × E × V) :
    pomdpPrefixState G t 0 h0 w = (w ⟨0, Finset.mem_Iic.mpr (Nat.zero_le t)⟩).1 := rfl

@[simp]
theorem pomdpPrefixState_succ {𝒳 𝒰 E V : Type*} (G : 𝒳 × 𝒰 × E × V → 𝒳) (t s : ℕ)
    (hs : s + 1 ≤ t + 1) (w : Π _ : Finset.Iic t, 𝒳 × 𝒰 × E × V) :
    pomdpPrefixState G t (s + 1) hs w =
      G (pomdpPrefixState G t s (Nat.le_of_succ_le hs) w,
        (w ⟨s, Finset.mem_Iic.mpr (Nat.le_of_succ_le_succ hs)⟩).2.1,
        (w ⟨s, Finset.mem_Iic.mpr (Nat.le_of_succ_le_succ hs)⟩).2.2.1,
        (w ⟨s, Finset.mem_Iic.mpr (Nat.le_of_succ_le_succ hs)⟩).2.2.2) := rfl

@[simp]
theorem pomdpPrefixState_frestrictLe {𝒳 𝒰 E V : Type*} (G : 𝒳 × 𝒰 × E × V → 𝒳)
    (t : ℕ) : ∀ (s : ℕ) (hs : s ≤ t + 1) (ω : PomdpSampleSpace 𝒳 𝒰 E V),
    pomdpPrefixState G t s hs (Preorder.frestrictLe t ω) = pomdpState G s ω
  | 0, _, _ => rfl
  | s + 1, hs, ω => by
    simp only [pomdpPrefixState_succ, pomdpPrefixState_frestrictLe G t s (Nat.le_of_succ_le hs) ω]
    rfl

/-- Stage-$(t+1)$ observable history extracted from a stage-$t$ POMDP trajectory prefix. -/
noncomputable def pomdpNextObsHistory {𝒳 𝒰 E V : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    (Part : ObservablePartition 𝒳 m r) (G : 𝒳 × 𝒰 × E × V → 𝒳) (t : ℕ)
    (w : Π _ : Finset.Iic t, 𝒳 × 𝒰 × E × V) : ObsHistorySpace Part 𝒰 (t + 1) :=
  (NonemptyObsClass.ofPoint Part (pomdpPrefixState G t 0 (Nat.zero_le _) w),
    fun s ↦ ((w ⟨s.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ s.isLt)⟩).2.1,
      NonemptyObsClass.ofPoint Part (pomdpPrefixState G t (s.1 + 1) s.isLt w)))

@[simp]
theorem pomdpNextObsHistory_frestrictLe {𝒳 𝒰 E V : Type*} [MeasurableSpace 𝒳]
    {m r : ℕ} (Part : ObservablePartition 𝒳 m r) (G : 𝒳 × 𝒰 × E × V → 𝒳) (t : ℕ)
    (ω : PomdpSampleSpace 𝒳 𝒰 E V) :
    pomdpNextObsHistory Part G t (Preorder.frestrictLe t ω) =
      sampleObsHistory Part (pomdpState G) pomdpAction (t + 1) ω := by
  refine Prod.ext ?_ (funext fun s ↦ Prod.ext rfl ?_) <;>
    simp [pomdpNextObsHistory, sampleObsHistory]

section PomdpMeasurable

variable {𝒳 𝒰 E V : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] [MeasurableSpace E]
  [MeasurableSpace V]

/-- Stage-$t$ action projection `pomdpAction t` is Borel measurable. -/
theorem measurable_pomdpAction (t : ℕ) :
    Measurable (pomdpAction (𝒳 := 𝒳) (𝒰 := 𝒰) (E := E) (V := V) t) :=
  measurable_fst.comp (measurable_snd.comp (measurable_pi_apply t))

/-- Stage-$t$ perturbation projection `pomdpEta t` is Borel measurable. -/
theorem measurable_pomdpEta (t : ℕ) :
    Measurable (pomdpEta (𝒳 := 𝒳) (𝒰 := 𝒰) (E := E) (V := V) t) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply t)))

/-- Stage-$t$ perturbation projection `pomdpEps t` is Borel measurable. -/
theorem measurable_pomdpEps (t : ℕ) :
    Measurable (pomdpEps (𝒳 := 𝒳) (𝒰 := 𝒰) (E := E) (V := V) t) :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply t)))

/-- Recursively generated hidden state `pomdpState G t` is Borel measurable when $G$ is
measurable. -/
theorem measurable_pomdpState {G : 𝒳 × 𝒰 × E × V → 𝒳} (hG : Measurable G) (t : ℕ) :
    Measurable (pomdpState G t) := by
  induction t with
  | zero => exact measurable_fst.comp (measurable_pi_apply 0)
  | succ t ih =>
    exact hG.comp (ih.prodMk ((measurable_pomdpAction t).prodMk
      ((measurable_pomdpEta t).prodMk (measurable_pomdpEps t))))

/-- `pomdpPrefixState` is Borel measurable for every $s \le t + 1$. -/
theorem measurable_pomdpPrefixState {G : 𝒳 × 𝒰 × E × V → 𝒳} (hG : Measurable G) (t : ℕ) :
    ∀ (s : ℕ) (hs : s ≤ t + 1), Measurable (pomdpPrefixState G t s hs)
  | 0, _ =>
    measurable_fst.comp (measurable_pi_apply (X := fun _ : Finset.Iic t ↦ 𝒳 × 𝒰 × E × V)
      ⟨0, Finset.mem_Iic.mpr (Nat.zero_le t)⟩)
  | s + 1, hs => by
    have hm := measurable_pi_apply (X := fun _ : Finset.Iic t ↦ 𝒳 × 𝒰 × E × V)
      ⟨s, Finset.mem_Iic.mpr (Nat.le_of_succ_le_succ hs)⟩
    exact hG.comp ((measurable_pomdpPrefixState hG t s (Nat.le_of_succ_le hs)).prodMk
      ((measurable_fst.comp (measurable_snd.comp hm)).prodMk
        ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hm))).prodMk
          (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hm))))))

/-- `pomdpNextObsHistory` is Borel measurable when $G$ is measurable. -/
theorem measurable_pomdpNextObsHistory {m r : ℕ} (Part : ObservablePartition 𝒳 m r)
    {G : 𝒳 × 𝒰 × E × V → 𝒳} (hG : Measurable G) (t : ℕ) :
    Measurable (pomdpNextObsHistory (𝒰 := 𝒰) Part G t) :=
  ((measurable_nonemptyObsClass_ofPoint Part).comp
    (measurable_pomdpPrefixState hG t 0 (Nat.zero_le _))).prodMk
    (measurable_pi_iff.mpr fun s ↦
      (measurable_fst.comp (measurable_snd.comp
        (measurable_pi_apply (X := fun _ : Finset.Iic t ↦ 𝒳 × 𝒰 × E × V)
          ⟨s.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ s.isLt)⟩))).prodMk
        ((measurable_nonemptyObsClass_ofPoint Part).comp
          (measurable_pomdpPrefixState hG t (s.1 + 1) s.isLt)))

end PomdpMeasurable

/-- Randomized observation-history policy $\pi_o = \{\pi_{o,t}\}_{t \ge 0}$ consisting of Markov
action kernels conditioned on $\mathsf{H}_t^{\mathrm{o}}$. -/
structure ObsPolicy {𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    (Part : ObservablePartition 𝒳 m r) (𝒰 : Type*) [MeasurableSpace 𝒰] where
  /-- Stage-$t$ randomized control kernel $\pi_{o,t}(\cdot \mid H_t^{\mathrm{o}})$. -/
  kernel : ∀ t : ℕ, Kernel (ObsHistorySpace Part 𝒰 t) 𝒰
  /-- Each stage kernel is a Markov probability kernel. -/
  isMarkov : ∀ t : ℕ, IsMarkovKernel (kernel t)

attribute [instance] ObsPolicy.isMarkov

@[ext]
theorem ObsPolicy.ext {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] {m r : ℕ}
    {Part : ObservablePartition 𝒳 m r} {π₁ π₂ : ObsPolicy Part 𝒰}
    (h : ∀ t, π₁.kernel t = π₂.kernel t) : π₁ = π₂ := by
  cases π₁; cases π₂; simp only [mk.injEq]; exact funext h

/-- Admissible randomized observation-history policy $\pi_o$ concentrating at every stage $t$ and
observable history $h_o$ on $\mathcal{U}(\mathrm{curr}(\Gamma_t(h_o)))$. -/
structure AdmissibleObsPolicy {𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    (Part : ObservablePartition 𝒳 m r) (𝒰 : Type*) [MeasurableSpace 𝒰]
    (admissibleActions : 𝒳 → Set 𝒰) (μ₀ : ProbabilityMeasure 𝒳)
    (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q] (Z : ZeroMassBranchReference Part)
    extends ObsPolicy Part 𝒰 where
  /-- Stage-$t$ control law concentrates on the belief-admissible action set. -/
  admissible : ∀ (t : ℕ) (h_o : ObsHistorySpace Part 𝒰 t),
    kernel t h_o (infoAdmissibleActions admissibleActions
      (obsToInfoHistoryCurrent Part Q Z μ₀ t h_o)) = 1

@[ext]
theorem AdmissibleObsPolicy.ext {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] {m r : ℕ}
    {Part : ObservablePartition 𝒳 m r} {admissibleActions : 𝒳 → Set 𝒰}
    {μ₀ : ProbabilityMeasure 𝒳} {Q : Kernel (𝒳 × 𝒰) 𝒳} [IsMarkovKernel Q]
    {Z : ZeroMassBranchReference Part}
    {π₁ π₂ : AdmissibleObsPolicy Part 𝒰 admissibleActions μ₀ Q Z}
    (h : ∀ t, π₁.kernel t = π₂.kernel t) : π₁ = π₂ := by
  cases π₁; cases π₂; congr 1; exact ObsPolicy.ext h

section PomdpMeasures

variable {𝒳 𝒰 E V : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] [MeasurableSpace E]
  [MeasurableSpace V] {m r : ℕ} (Part : ObservablePartition 𝒳 m r)

/-- Initial stage-$0$ measure on $\mathcal{X} \times \mathcal{U} \times \mathsf{E} \times
\mathsf{V}$ drawing $X_0 \sim \mu_0$, $U_0 \sim \pi_{o,0}(\cdot \mid Y_0)$, and $(\eta_1,
\varepsilon_1) \sim \nu_\eta \otimes \nu_\varepsilon$. -/
noncomputable def pomdpInitMeasure (ν_η : Measure E) (ν_ε : Measure V)
    (μ₀ : ProbabilityMeasure 𝒳) (π_o : ObsPolicy Part 𝒰) : Measure (𝒳 × 𝒰 × E × V) :=
  (μ₀ : Measure 𝒳) ⊗ₘ (((π_o.kernel 0).comap
    (fun x₀ ↦ (NonemptyObsClass.ofPoint Part x₀, fun s ↦ Fin.elim0 s))
    ((measurable_nonemptyObsClass_ofPoint Part).prodMk
      (measurable_pi_iff.mpr fun s ↦ Fin.elim0 s))) ×ₖ Kernel.const _ (ν_η.prod ν_ε))

theorem pomdpInitMeasure_def (ν_η : Measure E) (ν_ε : Measure V)
    (μ₀ : ProbabilityMeasure 𝒳) (π_o : ObsPolicy Part 𝒰) :
    pomdpInitMeasure Part ν_η ν_ε μ₀ π_o =
      (μ₀ : Measure 𝒳) ⊗ₘ (((π_o.kernel 0).comap
        (fun x₀ ↦ (NonemptyObsClass.ofPoint Part x₀, fun s ↦ Fin.elim0 s))
        ((measurable_nonemptyObsClass_ofPoint Part).prodMk
          (measurable_pi_iff.mpr fun s ↦ Fin.elim0 s))) ×ₖ Kernel.const _ (ν_η.prod ν_ε)) := rfl

/-- `pomdpInitMeasure` is a probability measure. -/
instance instIsProbabilityMeasurePomdpInitMeasure (ν_η : Measure E) [IsProbabilityMeasure ν_η]
    (ν_ε : Measure V) [IsProbabilityMeasure ν_ε] (μ₀ : ProbabilityMeasure 𝒳)
    (π_o : ObsPolicy Part 𝒰) : IsProbabilityMeasure (pomdpInitMeasure Part ν_η ν_ε μ₀ π_o) := by
  dsimp only [pomdpInitMeasure]; infer_instance

/-- One-step POMDP transition kernel propagating $X_{t+1} = G(X_t, U_t, \eta_{t+1},
\varepsilon_{t+1})$ and drawing $U_{t+1} \sim \pi_{o,t+1}(\cdot \mid H_{t+1}^{\mathrm{o}})$ and
$(\eta_{t+2}, \varepsilon_{t+2}) \sim \nu_\eta \otimes \nu_\varepsilon$. -/
noncomputable def pomdpStepKernel (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G)
    (ν_η : Measure E) (ν_ε : Measure V) (π_o : ObsPolicy Part 𝒰) (t : ℕ) :
    Kernel (Π _ : Finset.Iic t, 𝒳 × 𝒰 × E × V) (𝒳 × 𝒰 × E × V) :=
  Kernel.deterministic (pomdpPrefixState G t (t + 1) le_rfl)
    (measurable_pomdpPrefixState hG t (t + 1) le_rfl) ×ₖ
    (((π_o.kernel (t + 1)).comap (pomdpNextObsHistory Part G t)
      (measurable_pomdpNextObsHistory Part hG t)) ×ₖ Kernel.const _ (ν_η.prod ν_ε))

theorem pomdpStepKernel_def (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G)
    (ν_η : Measure E) (ν_ε : Measure V) (π_o : ObsPolicy Part 𝒰) (t : ℕ) :
    pomdpStepKernel Part G hG ν_η ν_ε π_o t =
      Kernel.deterministic (pomdpPrefixState G t (t + 1) le_rfl)
        (measurable_pomdpPrefixState hG t (t + 1) le_rfl) ×ₖ
        (((π_o.kernel (t + 1)).comap (pomdpNextObsHistory Part G t)
          (measurable_pomdpNextObsHistory Part hG t)) ×ₖ Kernel.const _ (ν_η.prod ν_ε)) := rfl

/-- `pomdpStepKernel` is a Markov probability kernel. -/
instance instIsMarkovKernelPomdpStepKernel (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G)
    (ν_η : Measure E) [IsProbabilityMeasure ν_η] (ν_ε : Measure V) [IsProbabilityMeasure ν_ε]
    (π_o : ObsPolicy Part 𝒰) (t : ℕ) :
    IsMarkovKernel (pomdpStepKernel Part G hG ν_η ν_ε π_o t) := by
  dsimp only [pomdpStepKernel]; infer_instance

/-- Canonical POMDP trajectory probability measure on `PomdpSampleSpace` generated via
`ProbabilityTheory.Kernel.trajMeasure`. -/
noncomputable def pomdpTrajMeasure (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G)
    (ν_η : Measure E) [IsProbabilityMeasure ν_η] (ν_ε : Measure V) [IsProbabilityMeasure ν_ε]
    (μ₀ : ProbabilityMeasure 𝒳) (π_o : ObsPolicy Part 𝒰) : Measure (PomdpSampleSpace 𝒳 𝒰 E V) :=
  Kernel.trajMeasure (X := fun _ ↦ 𝒳 × 𝒰 × E × V)
    (pomdpInitMeasure Part ν_η ν_ε μ₀ π_o) (pomdpStepKernel Part G hG ν_η ν_ε π_o)

theorem pomdpTrajMeasure_def (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G)
    (ν_η : Measure E) [IsProbabilityMeasure ν_η] (ν_ε : Measure V) [IsProbabilityMeasure ν_ε]
    (μ₀ : ProbabilityMeasure 𝒳) (π_o : ObsPolicy Part 𝒰) :
    pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o =
      Kernel.trajMeasure (X := fun _ ↦ 𝒳 × 𝒰 × E × V)
        (pomdpInitMeasure Part ν_η ν_ε μ₀ π_o) (pomdpStepKernel Part G hG ν_η ν_ε π_o) := rfl

/-- `pomdpTrajMeasure` is a probability measure on `PomdpSampleSpace`. -/
instance instIsProbabilityMeasurePomdpTrajMeasure (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G)
    (ν_η : Measure E) [IsProbabilityMeasure ν_η] (ν_ε : Measure V) [IsProbabilityMeasure ν_ε]
    (μ₀ : ProbabilityMeasure 𝒳) (π_o : ObsPolicy Part 𝒰) :
    IsProbabilityMeasure (pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o) := by
  dsimp only [pomdpTrajMeasure]; infer_instance

end PomdpMeasures

/-- Canonical infinite-horizon trajectory space $\mathbb{N} \to \mathcal{I} \times \mathcal{U}$
of the completely observable information-state MDP. -/
abbrev InfoMdpSampleSpace {𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    (Part : ObservablePartition 𝒳 m r) (𝒰 : Type*) : Type _ :=
  ℕ → InfoSpace Part × 𝒰

/-- Stage-$t$ information state $I_t(\omega) \in \mathcal{I}$ on `InfoMdpSampleSpace`. -/
def infoMdpState {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    {Part : ObservablePartition 𝒳 m r} (t : ℕ) (ω : InfoMdpSampleSpace Part 𝒰) : InfoSpace Part :=
  (ω t).1

@[simp, grind =]
theorem infoMdpState_apply {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    {Part : ObservablePartition 𝒳 m r} (t : ℕ) (ω : InfoMdpSampleSpace Part 𝒰) :
    infoMdpState t ω = (ω t).1 := rfl

/-- Stage-$t$ control action $U_t(\omega) \in \mathcal{U}$ on `InfoMdpSampleSpace`. -/
def infoMdpAction {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    {Part : ObservablePartition 𝒳 m r} (t : ℕ) (ω : InfoMdpSampleSpace Part 𝒰) : 𝒰 :=
  (ω t).2

@[simp, grind =]
theorem infoMdpAction_apply {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    {Part : ObservablePartition 𝒳 m r} (t : ℕ) (ω : InfoMdpSampleSpace Part 𝒰) :
    infoMdpAction t ω = (ω t).2 := rfl

/-- Sample-path information history $H_t^{\mathrm{I}}(\omega) \in \mathsf{H}_t^{\mathrm{I}}$ on
`InfoMdpSampleSpace`. -/
def sampleInfoMdpHistory {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    (Part : ObservablePartition 𝒳 m r) (t : ℕ) (ω : InfoMdpSampleSpace Part 𝒰) :
    InfoHistorySpace Part 𝒰 t :=
  ((ω 0).1, fun s ↦ ((ω s.1).2, (ω (s.1 + 1)).1))

@[simp]
theorem infoHistoryCurrent_sampleInfoMdpHistory {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    (Part : ObservablePartition 𝒳 m r) (t : ℕ) (ω : InfoMdpSampleSpace Part 𝒰) :
    infoHistoryCurrent (sampleInfoMdpHistory Part t ω) = infoMdpState t ω := by
  cases t <;> rfl

/-- Randomized information-history policy $\boldsymbol{\gamma} = \{\gamma_t\}_{t \ge 0}$ consisting
of Markov action kernels conditioned on $\mathsf{H}_t^{\mathrm{I}}$. -/
structure InfoPolicy {𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    (Part : ObservablePartition 𝒳 m r) (𝒰 : Type*) [MeasurableSpace 𝒰] where
  /-- Stage-$t$ randomized control kernel $\gamma_t(\cdot \mid H_t^{\mathrm{I}})$. -/
  kernel : ∀ t : ℕ, Kernel (InfoHistorySpace Part 𝒰 t) 𝒰
  /-- Each stage kernel is a Markov probability kernel. -/
  isMarkov : ∀ t : ℕ, IsMarkovKernel (kernel t)

attribute [instance] InfoPolicy.isMarkov

@[ext]
theorem InfoPolicy.ext {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] {m r : ℕ}
    {Part : ObservablePartition 𝒳 m r} {γ₁ γ₂ : InfoPolicy Part 𝒰}
    (h : ∀ t, γ₁.kernel t = γ₂.kernel t) : γ₁ = γ₂ := by
  cases γ₁; cases γ₂; simp only [mk.injEq]; exact funext h

/-- Admissible randomized information-history policy $\boldsymbol{\gamma}$ concentrating at every
stage $t$ and history $h_{\mathrm{I}}$ on $\mathcal{U}(\mathrm{curr}(h_{\mathrm{I}}))$. -/
structure AdmissibleInfoPolicy {𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    (Part : ObservablePartition 𝒳 m r) (𝒰 : Type*) [MeasurableSpace 𝒰]
    (admissibleActions : 𝒳 → Set 𝒰) extends InfoPolicy Part 𝒰 where
  /-- Stage-$t$ control law concentrates on the information-state admissible action set. -/
  admissible : ∀ (t : ℕ) (h_I : InfoHistorySpace Part 𝒰 t),
    kernel t h_I (infoAdmissibleActions admissibleActions (infoHistoryCurrent h_I)) = 1

@[ext]
theorem AdmissibleInfoPolicy.ext {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
    {m r : ℕ} {Part : ObservablePartition 𝒳 m r} {admissibleActions : 𝒳 → Set 𝒰}
    {γ₁ γ₂ : AdmissibleInfoPolicy Part 𝒰 admissibleActions}
    (h : ∀ t, γ₁.kernel t = γ₂.kernel t) : γ₁ = γ₂ := by
  cases γ₁; cases γ₂; congr 1; exact InfoPolicy.ext h

section InfoMdpMeasures

variable {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] {m r : ℕ}
  (Part : ObservablePartition 𝒳 m r)

/-- `infoMdpState t` is Borel measurable on `InfoMdpSampleSpace`. -/
theorem measurable_infoMdpState (t : ℕ) :
    Measurable (infoMdpState (Part := Part) (𝒰 := 𝒰) t) :=
  measurable_fst.comp (measurable_pi_apply t)

/-- `infoMdpAction t` is Borel measurable on `InfoMdpSampleSpace`. -/
theorem measurable_infoMdpAction (t : ℕ) :
    Measurable (infoMdpAction (Part := Part) (𝒰 := 𝒰) t) :=
  measurable_snd.comp (measurable_pi_apply t)

/-- `sampleInfoMdpHistory` is Borel measurable at every stage $t \in \mathbb{N}$. -/
theorem measurable_sampleInfoMdpHistory (t : ℕ) :
    Measurable (sampleInfoMdpHistory Part (𝒰 := 𝒰) t) :=
  (measurable_fst.comp (measurable_pi_apply 0)).prodMk
    (measurable_pi_iff.mpr fun s ↦
      (measurable_snd.comp (measurable_pi_apply s.1)).prodMk
        (measurable_fst.comp (measurable_pi_apply (s.1 + 1))))

/-- Measurable equivalence identifying a stage-$t$ MDP trajectory prefix $\prod_{i \le t}
(\mathcal{I} \times \mathcal{U})$ with $\mathsf{H}_t^{\mathrm{I}} \times \mathcal{U}$. -/
def infoMdpPrefixEquiv (t : ℕ) :
    (Π _ : Finset.Iic t, InfoSpace Part × 𝒰) ≃ᵐ InfoHistorySpace Part 𝒰 t × 𝒰 where
  toFun w := (((w ⟨0, Finset.mem_Iic.mpr (Nat.zero_le t)⟩).1,
    fun s : Fin t ↦ ((w ⟨s.1, Finset.mem_Iic.mpr (Nat.le_of_lt s.isLt)⟩).2,
      (w ⟨s.1 + 1, Finset.mem_Iic.mpr s.isLt⟩).1)),
    (w ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2)
  invFun p j :=
    (Nat.casesOn j.1 (fun _ ↦ p.1.1)
      (fun s hs ↦ (p.1.2 ⟨s, Nat.lt_of_succ_le (Finset.mem_Iic.mp hs)⟩).2) j.2,
     if hlt : j.1 < t then (p.1.2 ⟨j.1, hlt⟩).1 else p.2)
  left_inv w := by
    funext ⟨i, hi⟩
    refine Prod.ext ?_ ?_
    · cases i <;> rfl
    · dsimp only
      split_ifs with hlt
      · rfl
      · have hi_eq : i = t := le_antisymm (Finset.mem_Iic.mp hi) (not_lt.mp hlt)
        subst hi_eq; rfl
  right_inv p := by
    rcases p with ⟨⟨I₀, f⟩, u_t⟩
    refine Prod.ext (Prod.ext rfl (funext fun s ↦ Prod.ext ?_ rfl)) ?_
    · simp [s.isLt]
    · simp
  measurable_toFun :=
    ((measurable_fst.comp (measurable_pi_apply (X := fun _ : Finset.Iic t ↦ InfoSpace Part × 𝒰)
      ⟨0, Finset.mem_Iic.mpr (Nat.zero_le t)⟩)).prodMk
      (measurable_pi_iff.mpr fun s : Fin t ↦
        (measurable_snd.comp (measurable_pi_apply
          (X := fun _ : Finset.Iic t ↦ InfoSpace Part × 𝒰)
          ⟨s.1, Finset.mem_Iic.mpr (Nat.le_of_lt s.isLt)⟩)).prodMk
          (measurable_fst.comp (measurable_pi_apply
            (X := fun _ : Finset.Iic t ↦ InfoSpace Part × 𝒰)
            ⟨s.1 + 1, Finset.mem_Iic.mpr s.isLt⟩)))).prodMk
      (measurable_snd.comp (measurable_pi_apply (X := fun _ : Finset.Iic t ↦ InfoSpace Part × 𝒰)
        ⟨t, Finset.mem_Iic.mpr le_rfl⟩))
  measurable_invFun := measurable_pi_iff.mpr fun ⟨i, hi⟩ ↦ by
    refine Measurable.prodMk ?_ ?_
    · cases i with
      | zero => exact measurable_fst.comp measurable_fst
      | succ s =>
        exact measurable_snd.comp
          ((measurable_pi_apply (X := fun _ : Fin t ↦ 𝒰 × InfoSpace Part)
            ⟨s, Nat.lt_of_succ_le (Finset.mem_Iic.mp hi)⟩).comp
            (measurable_snd.comp measurable_fst))
    · dsimp only
      split_ifs with hlt
      · exact measurable_fst.comp ((measurable_pi_apply (X := fun _ : Fin t ↦ 𝒰 × InfoSpace Part)
          ⟨i, hlt⟩).comp (measurable_snd.comp measurable_fst))
      · exact measurable_snd

/-- Initial probability distribution of $I_0 = \mathrm{initInfoState}(h(X_0))$ on $\mathcal{I}$
induced by $\mu_0 \in \mathcal{P}(\mathcal{X})$. -/
noncomputable def initInfoMeasure (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) : Measure (InfoSpace Part) :=
  (μ₀ : Measure 𝒳).map (initInfoState Part Z μ₀ ∘ NonemptyObsClass.ofPoint Part)

omit [MeasurableSpace 𝒰] in
theorem initInfoMeasure_def (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) :
    initInfoMeasure Part Z μ₀ =
      (μ₀ : Measure 𝒳).map (initInfoState Part Z μ₀ ∘ NonemptyObsClass.ofPoint Part) := rfl

/-- `initInfoMeasure` is a probability measure on $\mathcal{I}$. -/
instance instIsProbabilityMeasureInitInfoMeasure (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) : IsProbabilityMeasure (initInfoMeasure Part Z μ₀) :=
  ⟨by rw [initInfoMeasure, Measure.map_apply
    ((measurable_initInfoState Part Z μ₀).comp (measurable_nonemptyObsClass_ofPoint Part))
    MeasurableSet.univ]; simp⟩

/-- Initial stage-$0$ measure on $\mathcal{I} \times \mathcal{U}$ drawing $I_0 \sim
\mathrm{initInfoMeasure}$ and $U_0 \sim \gamma_0(\cdot \mid I_0)$. -/
noncomputable def infoMdpInitMeasure (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) (γ : InfoPolicy Part 𝒰) : Measure (InfoSpace Part × 𝒰) :=
  initInfoMeasure Part Z μ₀ ⊗ₘ (γ.kernel 0).comap
    (fun I₀ ↦ (I₀, fun s ↦ Fin.elim0 s))
    (measurable_id.prodMk (measurable_pi_iff.mpr fun s ↦ Fin.elim0 s))

theorem infoMdpInitMeasure_def (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) (γ : InfoPolicy Part 𝒰) :
    infoMdpInitMeasure Part Z μ₀ γ =
      initInfoMeasure Part Z μ₀ ⊗ₘ (γ.kernel 0).comap
        (fun I₀ ↦ (I₀, fun s ↦ Fin.elim0 s))
        (measurable_id.prodMk (measurable_pi_iff.mpr fun s ↦ Fin.elim0 s)) := rfl

/-- `infoMdpInitMeasure` is a probability measure on $\mathcal{I} \times \mathcal{U}$. -/
instance instIsProbabilityMeasureInfoMdpInitMeasure (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) (γ : InfoPolicy Part 𝒰) :
    IsProbabilityMeasure (infoMdpInitMeasure Part Z μ₀ γ) := by
  dsimp only [infoMdpInitMeasure]; infer_instance

/-- One-step MDP transition kernel drawing $I_{t+1} \sim \mathcal{K}(\cdot \mid I_t, U_t)$ and
$U_{t+1} \sim \gamma_{t+1}(\cdot \mid H_{t+1}^{\mathrm{I}})$. -/
noncomputable def infoMdpStepKernel (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (γ : InfoPolicy Part 𝒰) (t : ℕ) :
    Kernel (Π _ : Finset.Iic t, InfoSpace Part × 𝒰) (InfoSpace Part × 𝒰) :=
  (((infoKernel Part Q Z).comap
      (fun hu : InfoHistorySpace Part 𝒰 t × 𝒰 ↦ (infoHistoryCurrent hu.1, hu.2))
      (((measurable_infoHistoryCurrent Part t).comp measurable_fst).prodMk measurable_snd)) ⊗ₖ
    ((γ.kernel (t + 1)).comap (infoHistoryAppend t)
      (measurable_infoHistoryAppend Part t))).comap
    (infoMdpPrefixEquiv Part t) (infoMdpPrefixEquiv Part t).measurable

theorem infoMdpStepKernel_def (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (γ : InfoPolicy Part 𝒰) (t : ℕ) :
    infoMdpStepKernel Part Q Z γ t =
      (((infoKernel Part Q Z).comap
          (fun hu : InfoHistorySpace Part 𝒰 t × 𝒰 ↦ (infoHistoryCurrent hu.1, hu.2))
          (((measurable_infoHistoryCurrent Part t).comp measurable_fst).prodMk measurable_snd)) ⊗ₖ
        ((γ.kernel (t + 1)).comap (infoHistoryAppend t)
          (measurable_infoHistoryAppend Part t))).comap
        (infoMdpPrefixEquiv Part t) (infoMdpPrefixEquiv Part t).measurable := rfl

/-- `infoMdpStepKernel` is a Markov probability kernel. -/
instance instIsMarkovKernelInfoMdpStepKernel (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (γ : InfoPolicy Part 𝒰) (t : ℕ) :
    IsMarkovKernel (infoMdpStepKernel Part Q Z γ t) := by
  dsimp only [infoMdpStepKernel]; infer_instance

/-- Canonical information-state MDP trajectory probability measure on `InfoMdpSampleSpace`
generated via `ProbabilityTheory.Kernel.trajMeasure`. -/
noncomputable def infoMdpTrajMeasure (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) (γ : InfoPolicy Part 𝒰) :
    Measure (InfoMdpSampleSpace Part 𝒰) :=
  Kernel.trajMeasure (X := fun _ ↦ InfoSpace Part × 𝒰)
    (infoMdpInitMeasure Part Z μ₀ γ) (infoMdpStepKernel Part Q Z γ)

theorem infoMdpTrajMeasure_def (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) (γ : InfoPolicy Part 𝒰) :
    infoMdpTrajMeasure Part Q Z μ₀ γ =
      Kernel.trajMeasure (X := fun _ ↦ InfoSpace Part × 𝒰)
        (infoMdpInitMeasure Part Z μ₀ γ) (infoMdpStepKernel Part Q Z γ) := rfl

/-- `infoMdpTrajMeasure` is a probability measure on `InfoMdpSampleSpace`. -/
instance instIsProbabilityMeasureInfoMdpTrajMeasure (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) (γ : InfoPolicy Part 𝒰) :
    IsProbabilityMeasure (infoMdpTrajMeasure Part Q Z μ₀ γ) := by
  dsimp only [infoMdpTrajMeasure]; infer_instance

end InfoMdpMeasures

/-! ### Policy correspondence maps -/

section PolicyCorrespondence

variable {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] {m r : ℕ}

/-- Pullback of an observation-history policy $\pi_o$ along $\Lambda_t$, producing the
corresponding information-history policy $\pi_o \circ \Lambda_t$. -/
noncomputable def obsToInfoPolicyRaw {Part : ObservablePartition 𝒳 m r} (π_o : ObsPolicy Part 𝒰) :
    InfoPolicy Part 𝒰 where
  kernel t := (π_o.kernel t).comap (infoToObsHistory Part 𝒰 t) (measurable_infoToObsHistory Part t)
  isMarkov _ := inferInstance

@[simp]
theorem obsToInfoPolicyRaw_kernel {Part : ObservablePartition 𝒳 m r}
    (π_o : ObsPolicy Part 𝒰) (t : ℕ) :
    (obsToInfoPolicyRaw π_o).kernel t =
      (π_o.kernel t).comap (infoToObsHistory Part 𝒰 t) (measurable_infoToObsHistory Part t) := rfl

/-- Pullback of an information-history policy $\boldsymbol{\gamma}$ along $\Gamma_t$, implementing
$\boldsymbol{\gamma}$ as an observation-history policy. -/
noncomputable def infoToObsPolicyRaw (Part : ObservablePartition 𝒳 m r)
    (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q] (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) (γ : InfoPolicy Part 𝒰) : ObsPolicy Part 𝒰 where
  kernel t := (γ.kernel t).comap (obsToInfoHistory Part Q Z μ₀ t)
    (measurable_obsToInfoHistory Part Q Z μ₀ t)
  isMarkov _ := inferInstance

@[simp]
theorem infoToObsPolicyRaw_kernel (Part : ObservablePartition 𝒳 m r)
    (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q] (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) (γ : InfoPolicy Part 𝒰) (t : ℕ) :
    (infoToObsPolicyRaw Part Q Z μ₀ γ).kernel t =
      (γ.kernel t).comap (obsToInfoHistory Part Q Z μ₀ t)
        (measurable_obsToInfoHistory Part Q Z μ₀ t) := rfl

@[simp]
theorem infoToObsPolicyRaw_obsToInfoPolicyRaw (Part : ObservablePartition 𝒳 m r)
    (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q] (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) (π_o : ObsPolicy Part 𝒰) :
    infoToObsPolicyRaw Part Q Z μ₀ (obsToInfoPolicyRaw π_o) = π_o := by
  ext t h_o D hD
  simp only [infoToObsPolicyRaw_kernel, obsToInfoPolicyRaw_kernel, Kernel.comap_apply,
    infoToObsHistory_obsToInfoHistory]

/-- Admissible pullback of an admissible information-history policy $\boldsymbol{\gamma}$ along
$\Gamma_t$. -/
noncomputable def infoToObsPolicy (Part : ObservablePartition 𝒳 m r)
    (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q] (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) {admissibleActions : 𝒳 → Set 𝒰}
    (γ : AdmissibleInfoPolicy Part 𝒰 admissibleActions) :
    AdmissibleObsPolicy Part 𝒰 admissibleActions μ₀ Q Z where
  toObsPolicy := infoToObsPolicyRaw Part Q Z μ₀ γ.toInfoPolicy
  admissible t h_o := γ.admissible t (obsToInfoHistory Part Q Z μ₀ t h_o)

@[simp]
theorem infoToObsPolicy_toObsPolicy (Part : ObservablePartition 𝒳 m r)
    (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q] (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) {admissibleActions : 𝒳 → Set 𝒰}
    (γ : AdmissibleInfoPolicy Part 𝒰 admissibleActions) :
    (infoToObsPolicy Part Q Z μ₀ γ).toObsPolicy = infoToObsPolicyRaw Part Q Z μ₀ γ.toInfoPolicy :=
  rfl

/-- Admissible extension of an admissible observation-history policy $\pi_o$ to
$\mathsf{H}_t^{\mathrm{I}}$ via $\pi_o \circ \Lambda_t$ on $\mathrm{range}(\Gamma_t)$ and a
baseline admissible policy $\boldsymbol{\gamma}_0$ off $\mathrm{range}(\Gamma_t)$. -/
noncomputable def obsToInfoPolicy [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳)
    {admissibleActions : 𝒳 → Set 𝒰}
    (π_o : AdmissibleObsPolicy Part 𝒰 admissibleActions μ₀ Q Z)
    (γ₀ : AdmissibleInfoPolicy Part 𝒰 admissibleActions) :
    AdmissibleInfoPolicy Part 𝒰 admissibleActions := by
  classical
  exact
    { kernel := fun t ↦
        Kernel.piecewise (measurableSet_range_obsToInfoHistory Part Q Z μ₀ t)
          ((π_o.kernel t).comap (infoToObsHistory Part 𝒰 t) (measurable_infoToObsHistory Part t))
          (γ₀.kernel t)
      isMarkov := fun _ ↦ inferInstance
      admissible := fun t h_I ↦ by
        rw [Kernel.piecewise_apply]
        split_ifs with hmem
        · obtain ⟨h_o, rfl⟩ := hmem
          simpa [obsToInfoHistoryCurrent] using π_o.admissible t h_o
        · exact γ₀.admissible t h_I }

@[simp]
theorem infoToObsPolicy_obsToInfoPolicy [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳)
    {admissibleActions : 𝒳 → Set 𝒰}
    (π_o : AdmissibleObsPolicy Part 𝒰 admissibleActions μ₀ Q Z)
    (γ₀ : AdmissibleInfoPolicy Part 𝒰 admissibleActions) :
    infoToObsPolicy Part Q Z μ₀ (obsToInfoPolicy Part Q Z μ₀ π_o γ₀) = π_o := by
  classical
  ext t h_o D hD
  have hmem : obsToInfoHistory Part Q Z μ₀ t h_o ∈
      Set.range (obsToInfoHistory Part Q Z μ₀ t (𝒰 := 𝒰)) := ⟨h_o, rfl⟩
  simp [infoToObsPolicy, obsToInfoPolicy, Kernel.piecewise_apply, hmem]

end PolicyCorrespondence

end Papers.arxiv_2608_13825
