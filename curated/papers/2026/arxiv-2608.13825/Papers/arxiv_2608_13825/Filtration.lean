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

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Probability.Kernel.ProbabilityMeasure
public import Papers.arxiv_2608_13825.Model

/-!
# Filtrations, Admissible Controls, and Standing Model Assumptions

This module formalizes the observation history and filtration $\mathcal{Y}_t$, controller history
and filtration $\mathcal{H}_t$, nonanticipative and state-constrained admissible controls, causal
measurability and step-$t$ perturbation independence, regular conditional probability versions
valued in $\mathcal{P}(\mathcal{X})$, their constructive existence on standard Borel spaces, and
the standing basic model assumptions under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_13825.obsHistoryTuple`, `Papers.arxiv_2608_13825.ctrlHistoryTuple`,
  `Papers.arxiv_2608_13825.obsFiltration`, `Papers.arxiv_2608_13825.ctrlFiltration`,
  `Papers.arxiv_2608_13825.IsNonanticipativeControl`,
  `Papers.arxiv_2608_13825.IsAdmissibleControlProcess`: observation filtration $\mathcal{Y}_t$,
  controller filtration $\mathcal{H}_t$, and admissible nonanticipative control processes.
* `Papers.arxiv_2608_13825.indep_ctrlFiltration_sup_state_noise`: independence of step-$t$
  perturbations $(\eta_{t+1}, \varepsilon_{t+1})$ from $\mathcal{H}_t \vee \sigma(X_t)$.
* `Papers.arxiv_2608_13825.IsRegularCondProbVersion`,
  `Papers.arxiv_2608_13825.exists_isRegularCondProbVersion`,
  `Papers.arxiv_2608_13825.BasicModelAssumptions`: regular conditional probability versions
  valued in $\mathcal{P}(\mathcal{X})$, conditional expectation integral representation,
  almost-sure uniqueness and existence on standard Borel spaces, and standing model assumptions.

## Source correspondence

* Section 2.5–2.6 (, ,
  , , Assumption 2
  , `arXiv:2608.13825v1`): `obsFiltration`, `ctrlFiltration`,
  `IsAdmissibleControlProcess`, `IsRegularCondProbVersion`, `exists_isRegularCondProbVersion`,
  `BasicModelAssumptions`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_13825

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Observation and controller filtrations and admissible controls -/

/-- Observation history tuple $(Y_0(\omega), \dots, Y_t(\omega)) \in \mathsf{O}^{t+1}$. -/
def obsHistoryTuple {Ω : Type*} {r : ℕ} (Y : ℕ → Ω → Fin (r + 1)) (t : ℕ) (ω : Ω) :
    Fin (t + 1) → Fin (r + 1) :=
  fun s ↦ Y s ω

/-- Controller history tuple $H_t^{\mathrm{o}}(\omega) = ((Y_0, \dots, Y_t), (U_0, \dots,
U_{t-1}))$. -/
def ctrlHistoryTuple {Ω 𝒰 : Type*} {r : ℕ}
    (Y : ℕ → Ω → Fin (r + 1)) (U : ℕ → Ω → 𝒰) (t : ℕ) (ω : Ω) :
    (Fin (t + 1) → Fin (r + 1)) × (Fin t → 𝒰) :=
  (fun s ↦ Y s ω, fun s ↦ U s ω)

/-- Observation filtration $\mathcal{Y}_t = \sigma(Y_0, \dots, Y_t)$. -/
@[instance_reducible]
def obsFiltration {Ω : Type*} {r : ℕ} (Y : ℕ → Ω → Fin (r + 1)) (t : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (obsHistoryTuple Y t) inferInstance

/-- Controller filtration $\mathcal{H}_t = \sigma(Y_0, U_0, \dots, U_{t-1}, Y_t)$ with
$\mathcal{H}_0 = \sigma(Y_0)$. -/
@[instance_reducible]
def ctrlFiltration {Ω 𝒰 : Type*} [MeasurableSpace 𝒰] {r : ℕ}
    (Y : ℕ → Ω → Fin (r + 1)) (U : ℕ → Ω → 𝒰) (t : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (ctrlHistoryTuple Y U t) inferInstance

theorem obsFiltration_eq_iSup {Ω : Type*} {r : ℕ} (Y : ℕ → Ω → Fin (r + 1)) (t : ℕ) :
    obsFiltration Y t = ⨆ s ≤ t, MeasurableSpace.comap (Y s) inferInstance := by
  change (⨆ s : Fin (t + 1), MeasurableSpace.comap (fun f ↦ f s) inferInstance).comap
      (obsHistoryTuple Y t) = _
  rw [MeasurableSpace.comap_iSup]
  simp_rw [MeasurableSpace.comap_comp]
  exact le_antisymm
    (iSup_le fun s : Fin (t + 1) ↦ le_iSup₂_of_le (s : ℕ) (Nat.lt_succ_iff.mp s.isLt) le_rfl)
    (iSup₂_le fun s hs ↦ le_iSup_of_le ⟨s, Nat.lt_succ_of_le hs⟩ le_rfl)

theorem measurable_Y_ctrlFiltration {Ω 𝒰 : Type*} [MeasurableSpace 𝒰] {r : ℕ}
    (Y : ℕ → Ω → Fin (r + 1)) (U : ℕ → Ω → 𝒰) {s t : ℕ} (hst : s ≤ t) :
    Measurable[ctrlFiltration Y U t] (Y s) := by
  let idx : Fin (t + 1) := ⟨s, Nat.lt_succ_of_le hst⟩
  change Measurable[ctrlFiltration Y U t]
    (((fun f : Fin (t + 1) → Fin (r + 1) ↦ f idx) ∘ Prod.fst) ∘ ctrlHistoryTuple Y U t)
  exact ((measurable_pi_apply idx).comp measurable_fst).comp
    (@Measurable.of_comap_le Ω _ _ _ (ctrlHistoryTuple Y U t) le_rfl)

theorem measurable_U_ctrlFiltration {Ω 𝒰 : Type*} [MeasurableSpace 𝒰] {r : ℕ}
    (Y : ℕ → Ω → Fin (r + 1)) (U : ℕ → Ω → 𝒰) {s t : ℕ} (hst : s < t) :
    Measurable[ctrlFiltration Y U t] (U s) := by
  let idx : Fin t := ⟨s, hst⟩
  change Measurable[ctrlFiltration Y U t]
    (((fun f : Fin t → 𝒰 ↦ f idx) ∘ Prod.snd) ∘ ctrlHistoryTuple Y U t)
  exact ((measurable_pi_apply idx).comp measurable_snd).comp
    (@Measurable.of_comap_le Ω _ _ _ (ctrlHistoryTuple Y U t) le_rfl)

theorem ctrlFiltration_eq_iSup {Ω 𝒰 : Type*} [MeasurableSpace 𝒰] {r : ℕ}
    (Y : ℕ → Ω → Fin (r + 1)) (U : ℕ → Ω → 𝒰) (t : ℕ) :
    ctrlFiltration Y U t =
      (⨆ s ≤ t, MeasurableSpace.comap (Y s) inferInstance) ⊔
        (⨆ s < t, MeasurableSpace.comap (U s) inferInstance) := by
  change (MeasurableSpace.prod _ _).comap
      (fun ω ↦ (obsHistoryTuple Y t ω, fun s : Fin t ↦ U s ω)) = _
  rw [MeasurableSpace.comap_prodMk]
  congr 1
  · exact obsFiltration_eq_iSup Y t
  · change (⨆ s : Fin t, MeasurableSpace.comap (fun f ↦ f s) inferInstance).comap
        (fun ω (s : Fin t) ↦ U s ω) = _
    rw [MeasurableSpace.comap_iSup]
    simp_rw [MeasurableSpace.comap_comp]
    exact le_antisymm
      (iSup_le fun s : Fin t ↦ le_iSup₂_of_le (s : ℕ) s.isLt le_rfl)
      (iSup₂_le fun s hs ↦ le_iSup_of_le ⟨s, hs⟩ le_rfl)

@[simp]
theorem ctrlFiltration_zero {Ω 𝒰 : Type*} [MeasurableSpace 𝒰] {r : ℕ}
    (Y : ℕ → Ω → Fin (r + 1)) (U : ℕ → Ω → 𝒰) :
    ctrlFiltration Y U 0 = MeasurableSpace.comap (Y 0) inferInstance := by
  rw [ctrlFiltration_eq_iSup]
  simp

theorem ctrlFiltration_succ {Ω 𝒰 : Type*} [MeasurableSpace 𝒰] {r : ℕ}
    (Y : ℕ → Ω → Fin (r + 1)) (U : ℕ → Ω → 𝒰) (t : ℕ) :
    ctrlFiltration Y U (t + 1) =
      ctrlFiltration Y U t ⊔ MeasurableSpace.comap (U t) inferInstance ⊔
        MeasurableSpace.comap (Y (t + 1)) inferInstance := by
  apply le_antisymm
  · rw [ctrlFiltration_eq_iSup]
    refine sup_le (iSup₂_le fun s hs ↦ ?_) (iSup₂_le fun s hs ↦ ?_)
    · rcases Nat.of_le_succ hs with hst | rfl
      · exact (measurable_Y_ctrlFiltration Y U hst).comap_le.trans
          (le_sup_left.trans le_sup_left)
      · exact le_sup_right
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hst | rfl
      · exact (measurable_U_ctrlFiltration Y U hst).comap_le.trans
          (le_sup_left.trans le_sup_left)
      · exact le_sup_right.trans le_sup_left
  · refine sup_le (sup_le ?_ ?_) ?_
    · rw [ctrlFiltration_eq_iSup]
      exact sup_le
        (iSup₂_le fun _ hs ↦ (measurable_Y_ctrlFiltration Y U (Nat.le_succ_of_le hs)).comap_le)
        (iSup₂_le fun _ hs ↦ (measurable_U_ctrlFiltration Y U (Nat.lt_succ_of_lt hs)).comap_le)
    · exact (measurable_U_ctrlFiltration Y U (Nat.lt_succ_self t)).comap_le
    · exact (measurable_Y_ctrlFiltration Y U (le_refl (t + 1))).comap_le

theorem obsFiltration_mono {Ω : Type*} {r : ℕ} (Y : ℕ → Ω → Fin (r + 1)) :
    Monotone (obsFiltration Y) := fun a b hab ↦ by
  rw [obsFiltration_eq_iSup, obsFiltration_eq_iSup]
  exact biSup_mono fun _ hs ↦ hs.trans hab

theorem ctrlFiltration_mono {Ω 𝒰 : Type*} [MeasurableSpace 𝒰] {r : ℕ}
    (Y : ℕ → Ω → Fin (r + 1)) (U : ℕ → Ω → 𝒰) :
    Monotone (ctrlFiltration Y U) :=
  monotone_nat_of_le_succ fun t ↦ by
    rw [ctrlFiltration_succ]
    exact le_sup_left.trans le_sup_left

theorem obsFiltration_le_ctrlFiltration {Ω 𝒰 : Type*} [MeasurableSpace 𝒰] {r : ℕ}
    (Y : ℕ → Ω → Fin (r + 1)) (U : ℕ → Ω → 𝒰) (t : ℕ) :
    obsFiltration Y t ≤ ctrlFiltration Y U t := by
  rw [obsFiltration_eq_iSup]
  exact iSup₂_le fun _ hs ↦ (measurable_Y_ctrlFiltration Y U hs).comap_le

theorem ctrlFiltration_le {Ω 𝒰 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒰] {r : ℕ}
    {Y : ℕ → Ω → Fin (r + 1)} {U : ℕ → Ω → 𝒰} {t : ℕ}
    (hY : ∀ s ≤ t, Measurable (Y s)) (hU : ∀ s < t, Measurable (U s)) :
    ctrlFiltration Y U t ≤ mΩ := by
  rw [ctrlFiltration_eq_iSup]
  exact sup_le (iSup₂_le fun s hs ↦ (hY s hs).comap_le) (iSup₂_le fun s hs ↦ (hU s hs).comap_le)

/-- When $U_t$ is $\mathcal{H}_t$-measurable, $\mathcal{H}_{t+1} = \sigma(\mathcal{H}_t \cup
\sigma(Y_{t+1}))$. -/
theorem ctrlFiltration_succ_of_measurable_U {Ω 𝒰 : Type*} [MeasurableSpace 𝒰] {r : ℕ}
    {Y : ℕ → Ω → Fin (r + 1)} {U : ℕ → Ω → 𝒰} {t : ℕ}
    (hUt : Measurable[ctrlFiltration Y U t] (U t)) :
    ctrlFiltration Y U (t + 1) =
      ctrlFiltration Y U t ⊔ MeasurableSpace.comap (Y (t + 1)) inferInstance := by
  rw [ctrlFiltration_succ, sup_eq_left.mpr hUt.comap_le]

/-- Nonanticipative control requirement: $U_t$ is $\mathcal{H}_t$-measurable for every $t$. -/
def IsNonanticipativeControl {Ω 𝒰 : Type*} [MeasurableSpace 𝒰] {r : ℕ}
    (Y : ℕ → Ω → Fin (r + 1)) (U : ℕ → Ω → 𝒰) : Prop :=
  ∀ t : ℕ, Measurable[ctrlFiltration Y U t] (U t)

/-- Admissible control process relative to a state-dependent admissible action correspondence
$\mathcal{U}(x) \subseteq \mathcal{U}$: nonanticipative and $U_t \in \mathcal{U}(X_t)$ $P$-a.e. -/
structure IsAdmissibleControlProcess {Ω 𝒳 𝒰 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒰]
    {r : ℕ} (P : Measure Ω) (admissibleActions : 𝒳 → Set 𝒰)
    (X : ℕ → Ω → 𝒳) (Y : ℕ → Ω → Fin (r + 1)) (U : ℕ → Ω → 𝒰) : Prop where
  /-- $U_t$ is measurable with respect to the controller filtration $\mathcal{H}_t$. -/
  nonanticipative : IsNonanticipativeControl Y U
  /-- $U_t(\omega) \in \mathcal{U}(X_t(\omega))$ holds $P$-almost surely at every stage $t$. -/
  mem_admissible_ae : ∀ t : ℕ, ∀ᵐ ω ∂P, U t ω ∈ admissibleActions (X t ω)

theorem noiseHistorySigma_mono {Ω 𝒳 E V : Type*} [MeasurableSpace 𝒳] [MeasurableSpace E]
    [MeasurableSpace V] (X₀ : Ω → 𝒳) (η : ℕ → Ω → E) (ε : ℕ → Ω → V) :
    Monotone (noiseHistorySigma X₀ η ε) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  have hproj : Measurable fun p : 𝒳 × (Fin (t + 1) → E × V) ↦
      (p.1, fun s : Fin t ↦ p.2 s.castSucc) :=
    measurable_fst.prodMk (measurable_pi_iff.mpr fun s : Fin t ↦
      (measurable_pi_apply s.castSucc).comp measurable_snd)
  exact (hproj.comp
    (@Measurable.of_comap_le Ω _ _ _ (noiseHistory X₀ η ε (t + 1)) le_rfl)).comap_le

/-- Under the controlled state recursion and nonanticipative controls up to time $t - 1$, both
$X_t$ and the controller filtration $\mathcal{H}_t$ are measurable with respect to the initial
state and past perturbations $(X_0, (\eta_s, \varepsilon_s)_{s < t})$. -/
theorem measurable_state_and_ctrlFiltration_le_noiseHistorySigma {Ω 𝒳 𝒰 E V : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] [MeasurableSpace E] [MeasurableSpace V] {m r : ℕ}
    {G : 𝒳 × 𝒰 × E × V → 𝒳} (hG : Measurable G) (Part : ObservablePartition 𝒳 m r)
    {X : ℕ → Ω → 𝒳} {U : ℕ → Ω → 𝒰} {η : ℕ → Ω → E} {ε : ℕ → Ω → V}
    (hdyn : IsControlledStateDynamics G X U η ε) :
    ∀ t : ℕ, (∀ s < t, Measurable[ctrlFiltration (obsProcess Part X) U s] (U s)) →
      Measurable[noiseHistorySigma (X 0) η ε t] (X t) ∧
        ctrlFiltration (obsProcess Part X) U t ≤ noiseHistorySigma (X 0) η ε t
  | 0, _ => by
    have hX0 : Measurable[noiseHistorySigma (X 0) η ε 0] (X 0) :=
      measurable_fst.comp (@Measurable.of_comap_le Ω _ _ _ (noiseHistory (X 0) η ε 0) le_rfl)
    rw [ctrlFiltration_zero]
    exact ⟨hX0, (Part.measurable_obsClassMap.comp hX0).comap_le⟩
  | t + 1, hU => by
    obtain ⟨hXt, hHt⟩ := measurable_state_and_ctrlFiltration_le_noiseHistorySigma hG Part hdyn t
      (fun s hs ↦ hU s (Nat.lt_succ_of_lt hs))
    have hmono := noiseHistorySigma_mono (X 0) η ε (Nat.le_succ t)
    have hUt_t : Measurable[noiseHistorySigma (X 0) η ε t] (U t) :=
      (hU t (Nat.lt_succ_self t)).mono hHt le_rfl
    have hXt' : Measurable[noiseHistorySigma (X 0) η ε (t + 1)] (X t) := hXt.mono hmono le_rfl
    have hUt' : Measurable[noiseHistorySigma (X 0) η ε (t + 1)] (U t) := hUt_t.mono hmono le_rfl
    have hPair : Measurable[noiseHistorySigma (X 0) η ε (t + 1)] (fun ω ↦ (η t ω, ε t ω)) :=
      ((measurable_pi_apply (Fin.last t)).comp measurable_snd).comp
        (@Measurable.of_comap_le Ω _ _ _ (noiseHistory (X 0) η ε (t + 1)) le_rfl)
    have hXt1 : Measurable[noiseHistorySigma (X 0) η ε (t + 1)] (X (t + 1)) := by
      rw [hdyn.step_eq t]
      exact hG.comp (hXt'.prodMk (hUt'.prodMk ((measurable_fst.comp hPair).prodMk
        (measurable_snd.comp hPair))))
    have hYt1 : Measurable[noiseHistorySigma (X 0) η ε (t + 1)] (obsProcess Part X (t + 1)) :=
      Part.measurable_obsClassMap.comp hXt1
    rw [ctrlFiltration_succ]
    exact ⟨hXt1, sup_le (sup_le (hHt.trans hmono) hUt'.comap_le) hYt1.comap_le⟩

/-- At every step $t$, the perturbation pair $(\eta_t, \varepsilon_t)$ acting in $X_t \to X_{t+1}$
is independent of $\mathcal{H}_t \vee \sigma(X_t)$ under $P$. -/
theorem indep_ctrlFiltration_sup_state_noise {Ω 𝒳 𝒰 E V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
    [MeasurableSpace E] [MeasurableSpace V] {m r : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {G : 𝒳 × 𝒰 × E × V → 𝒳} (hG : Measurable G)
    (Part : ObservablePartition 𝒳 m r)
    {X : ℕ → Ω → 𝒳} {U : ℕ → Ω → 𝒰} {η : ℕ → Ω → E} {ε : ℕ → Ω → V}
    {ν_η : Measure E} {ν_ε : Measure V}
    (hdyn : IsControlledStateDynamics G X U η ε)
    (hind : ExogenousNoiseIndependence P (X 0) η ε ν_η ν_ε)
    (hX₀ : Measurable (X 0)) (hη : ∀ s, Measurable (η s)) (hε : ∀ s, Measurable (ε s))
    {t : ℕ} (hU : ∀ s < t, Measurable[ctrlFiltration (obsProcess Part X) U s] (U s)) :
    Indep (ctrlFiltration (obsProcess Part X) U t ⊔ MeasurableSpace.comap (X t) inferInstance)
      (MeasurableSpace.comap (fun ω ↦ (η t ω, ε t ω)) inferInstance) P := by
  obtain ⟨hXt, hHt⟩ :=
    measurable_state_and_ctrlFiltration_le_noiseHistorySigma hG Part hdyn t hU
  exact hind.indep_of_le_noiseHistory hX₀ hη hε (sup_le hHt hXt.comap_le)

/-! ### Regular conditional probability versions and standing model assumptions -/

/-- Wrapper of `Ω` carrying a fixed sub-σ-algebra `𝒢`, avoiding typeclass and transparency
collisions with an ambient `MeasurableSpace Ω`. -/
private structure SubMeas (Ω : Type*) (_𝒢 : MeasurableSpace Ω) where
  ofMeas ::
  val : Ω

private instance instMeasurableSpaceSubMeas {Ω : Type*} (𝒢 : MeasurableSpace Ω) :
    MeasurableSpace (SubMeas Ω 𝒢) :=
  𝒢.comap SubMeas.val

private def toSubMeas {Ω : Type*} (𝒢 : MeasurableSpace Ω) (ω : Ω) : SubMeas Ω 𝒢 := ⟨ω⟩

private theorem comap_toSubMeas {Ω : Type*} (𝒢 : MeasurableSpace Ω) :
    MeasurableSpace.comap (toSubMeas 𝒢) (instMeasurableSpaceSubMeas 𝒢) = 𝒢 := by
  change (𝒢.comap SubMeas.val).comap (toSubMeas 𝒢) = 𝒢
  rw [MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_id

private theorem measurable_toSubMeas {Ω : Type*} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (h𝒢 : 𝒢 ≤ mΩ) : Measurable (toSubMeas 𝒢) := by
  rw [measurable_iff_comap_le, comap_toSubMeas]
  exact h𝒢

private theorem measurable_toSubMeas_self {Ω : Type*} (𝒢 : MeasurableSpace Ω) :
    @Measurable Ω (SubMeas Ω 𝒢) 𝒢 (instMeasurableSpaceSubMeas 𝒢) (toSubMeas 𝒢) :=
  @measurable_toSubMeas Ω 𝒢 𝒢 le_rfl

private theorem measurable_val_subMeas {Ω : Type*} (𝒢 : MeasurableSpace Ω) :
    @Measurable (SubMeas Ω 𝒢) Ω (instMeasurableSpaceSubMeas 𝒢) 𝒢 SubMeas.val :=
  @Measurable.of_comap_le (SubMeas Ω 𝒢) Ω (instMeasurableSpaceSubMeas 𝒢) 𝒢 SubMeas.val le_rfl

private theorem measurableSet_preimage_toSubMeas {Ω : Type*} {𝒢 : MeasurableSpace Ω}
    {A : Set (SubMeas Ω 𝒢)} (hA : MeasurableSet A) :
    MeasurableSet[𝒢] (toSubMeas 𝒢 ⁻¹' A) := by
  rcases hA with ⟨B, hB, rfl⟩
  exact hB

/-- A random probability measure $\pi : \Omega \to \mathcal{P}(\mathcal{X})$ is a regular
conditional probability version of $Z : \Omega \to \mathcal{X}$ given a sub-σ-algebra
$\mathcal{G} \le \mathcal{F}$ under $P$ if $\pi$ is $\mathcal{G}$-measurable into
$\mathcal{P}(\mathcal{X})$ and $\pi_\omega(C) = P(Z \in C \mid \mathcal{G})(\omega)$ holds
$P$-almost surely for every Borel set $C \in \mathcal{B}(\mathcal{X})$. -/
structure IsRegularCondProbVersion {Ω 𝒳 : Type*} (𝒢 : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (P : Measure Ω) (_h𝒢 : 𝒢 ≤ mΩ)
    (Z : Ω → 𝒳) (π : Ω → ProbabilityMeasure 𝒳) : Prop where
  /-- $\pi$ is measurable from $(\Omega, \mathcal{G})$ into the Giry space
  $\mathcal{P}(\mathcal{X})$. -/
  measurable : Measurable[𝒢] π
  /-- Setwise conditional probability identity on all Borel sets $C \subseteq \mathcal{X}$. -/
  measureReal_ae_eq_condExp :
    ∀ ⦃C : Set 𝒳⦄, MeasurableSet C →
      (fun ω ↦ (π ω : Measure 𝒳).real C) =ᵐ[P] P[(C.indicator fun _ ↦ (1 : ℝ)) ∘ Z | 𝒢]

private def subMeasKernel {Ω 𝒳 : Type*} {𝒢 : MeasurableSpace Ω} [MeasurableSpace 𝒳]
    (π : Ω → ProbabilityMeasure 𝒳) (hπ : Measurable[𝒢] π) : Kernel (SubMeas Ω 𝒢) 𝒳 :=
  ⟨fun ω ↦ (π ω.val : Measure 𝒳),
    (measurable_subtype_coe.comp hπ).comp (measurable_val_subMeas 𝒢)⟩

private instance instIsMarkovKernelSubMeasKernel {Ω 𝒳 : Type*} {𝒢 : MeasurableSpace Ω}
    [MeasurableSpace 𝒳] (π : Ω → ProbabilityMeasure 𝒳) (hπ : Measurable[𝒢] π) :
    IsMarkovKernel (subMeasKernel π hπ) :=
  ⟨fun ω ↦ (π ω.val).prop⟩

@[simp]
private theorem subMeasKernel_apply {Ω 𝒳 : Type*} {𝒢 : MeasurableSpace Ω} [MeasurableSpace 𝒳]
    (π : Ω → ProbabilityMeasure 𝒳) (hπ : Measurable[𝒢] π) (ω : SubMeas Ω 𝒢) :
    subMeasKernel π hπ ω = (π ω.val : Measure 𝒳) := rfl

/-- Two $\mathcal{G}$-measurable random probability measures on a standard Borel space that agree
$P$-almost surely on every Borel set are $P$-almost surely equal in $\mathcal{P}(\mathcal{X})$. -/
theorem ae_eq_of_forall_measurableSet_measureReal_eq {Ω 𝒳 : Type*}
    {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳]
    {P : Measure Ω} [IsFiniteMeasure P] (h𝒢 : 𝒢 ≤ mΩ)
    {π₁ π₂ : Ω → ProbabilityMeasure 𝒳}
    (hπ₁ : Measurable[𝒢] π₁) (hπ₂ : Measurable[𝒢] π₂)
    (h_eq : ∀ ⦃C : Set 𝒳⦄, MeasurableSet C →
      (fun ω ↦ (π₁ ω : Measure 𝒳).real C) =ᵐ[P] fun ω ↦ (π₂ ω : Measure 𝒳).real C) :
    π₁ =ᵐ[P] π₂ := by
  let P' : Measure (SubMeas Ω 𝒢) := P.map (toSubMeas 𝒢)
  have hsub : Measurable (toSubMeas 𝒢) := measurable_toSubMeas h𝒢
  have hP' : IsFiniteMeasure P' := Measure.isFiniteMeasure_map P (toSubMeas 𝒢)
  let κ₁ := subMeasKernel π₁ hπ₁
  let κ₂ := subMeasKernel π₂ hπ₂
  have hcomp : P' ⊗ₘ κ₁ = P' ⊗ₘ κ₂ := by
    refine Measure.ext_prod fun {A} {C} hA hC ↦ ?_
    rw [Measure.compProd_apply_prod hA hC, Measure.compProd_apply_prod hA hC]
    dsimp only [P']
    rw [Measure.restrict_map hsub hA,
      lintegral_map (κ₁.measurable_coe hC) hsub,
      lintegral_map (κ₂.measurable_coe hC) hsub]
    have hreal : ∫ ω in toSubMeas 𝒢 ⁻¹' A, (π₁ ω : Measure 𝒳).real C ∂P =
        ∫ ω in toSubMeas 𝒢 ⁻¹' A, (π₂ ω : Measure 𝒳).real C ∂P :=
      setIntegral_congr_ae (hsub hA) ((h_eq hC).mono fun _ h _ ↦ h)
    simp_rw [Measure.real] at hreal
    have hm₁ : Measurable fun ω : Ω ↦ (π₁ ω : Measure 𝒳) C := (κ₁.measurable_coe hC).comp hsub
    have hm₂ : Measurable fun ω : Ω ↦ (π₂ ω : Measure 𝒳) C := (κ₂.measurable_coe hC).comp hsub
    rw [integral_toReal hm₁.aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top _ _),
      integral_toReal hm₂.aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top _ _)] at hreal
    have hfin₁ : (∫⁻ a in toSubMeas 𝒢 ⁻¹' A, (π₁ a : Measure 𝒳) C ∂P) ≠ ⊤ :=
      ((setLIntegral_le_lintegral _ _).trans_lt
        ((lintegral_mono fun a ↦
          (measure_mono (subset_univ C)).trans_eq (π₁ a).prop.measure_univ).trans_lt
          (by rw [lintegral_const, one_mul]; exact measure_lt_top P univ))).ne
    have hfin₂ : (∫⁻ a in toSubMeas 𝒢 ⁻¹' A, (π₂ a : Measure 𝒳) C ∂P) ≠ ⊤ :=
      ((setLIntegral_le_lintegral _ _).trans_lt
        ((lintegral_mono fun a ↦
          (measure_mono (subset_univ C)).trans_eq (π₂ a).prop.measure_univ).trans_lt
          (by rw [lintegral_const, one_mul]; exact measure_lt_top P univ))).ne
    exact (ENNReal.toReal_eq_toReal_iff' hfin₁ hfin₂).mp hreal
  have hae : ∀ᵐ ω ∂P', κ₁ ω = κ₂ ω := Kernel.ae_eq_of_compProd_eq hcomp
  exact (ae_of_ae_map hsub.aemeasurable hae).mono fun _ hω ↦
    ProbabilityMeasure.toMeasure_injective hω

namespace IsRegularCondProbVersion

variable {Ω 𝒳 : Type*} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳]
  {P : Measure Ω} {h𝒢 : 𝒢 ≤ mΩ} {Z : Ω → 𝒳} {π : Ω → ProbabilityMeasure 𝒳}

private theorem compProd_subMeas_eq_map [IsFiniteMeasure P]
    (hπ : IsRegularCondProbVersion 𝒢 P h𝒢 Z π) (hZ : Measurable Z) :
    (P.map (toSubMeas 𝒢)) ⊗ₘ subMeasKernel π hπ.measurable =
      P.map (fun ω ↦ (toSubMeas 𝒢 ω, Z ω)) := by
  have hsub : Measurable (toSubMeas 𝒢) := measurable_toSubMeas h𝒢
  have hP' : IsFiniteMeasure (P.map (toSubMeas 𝒢)) := Measure.isFiniteMeasure_map P (toSubMeas 𝒢)
  let κ := subMeasKernel π hπ.measurable
  refine Measure.ext_prod fun {A} {C} hA hC ↦ ?_
  rw [Measure.compProd_apply_prod hA hC, Measure.restrict_map hsub hA,
    lintegral_map (κ.measurable_coe hC) hsub,
    Measure.map_apply (hsub.prodMk hZ) (hA.prod hC), mk_preimage_prod]
  have hA𝒢 : MeasurableSet[𝒢] (toSubMeas 𝒢 ⁻¹' A) := measurableSet_preimage_toSubMeas hA
  have hreal : ∫ ω in toSubMeas 𝒢 ⁻¹' A, (π ω : Measure 𝒳).real C ∂P =
      P.real (toSubMeas 𝒢 ⁻¹' A ∩ Z ⁻¹' C) := by
    have hind : (C.indicator fun _ ↦ (1 : ℝ)) ∘ Z = (Z ⁻¹' C).indicator fun _ ↦ (1 : ℝ) := rfl
    rw [setIntegral_congr_ae (hsub hA) ((hπ.measureReal_ae_eq_condExp hC).mono fun _ h _ ↦ h)]
    simp_rw [hind]
    rw [setIntegral_condExp h𝒢 ((integrable_const (1 : ℝ)).indicator (hZ hC)) hA𝒢,
      setIntegral_indicator (hZ hC), setIntegral_const, smul_eq_mul, mul_one, inter_comm]
  simp_rw [Measure.real] at hreal
  have hm : Measurable fun ω : Ω ↦ (π ω : Measure 𝒳) C := (κ.measurable_coe hC).comp hsub
  rw [integral_toReal hm.aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top _ _)] at hreal
  have hfin : (∫⁻ a in toSubMeas 𝒢 ⁻¹' A, (π a : Measure 𝒳) C ∂P) ≠ ⊤ :=
    ((setLIntegral_le_lintegral _ _).trans_lt
      ((lintegral_mono fun a ↦
        (measure_mono (subset_univ C)).trans_eq (π a).prop.measure_univ).trans_lt
        (by rw [lintegral_const, one_mul]; exact measure_lt_top P univ))).ne
  exact (ENNReal.toReal_eq_toReal_iff' hfin (measure_ne_top P _)).mp hreal

private theorem comp_subMeas_eq_map [IsFiniteMeasure P]
    (hπ : IsRegularCondProbVersion 𝒢 P h𝒢 Z π) (hZ : Measurable Z) :
    subMeasKernel π hπ.measurable ∘ₘ P.map (toSubMeas 𝒢) = P.map Z := by
  have hsub : Measurable (toSubMeas 𝒢) := measurable_toSubMeas h𝒢
  have hP' : IsFiniteMeasure (P.map (toSubMeas 𝒢)) := Measure.isFiniteMeasure_map P (toSubMeas 𝒢)
  rw [← Measure.snd_compProd, hπ.compProd_subMeas_eq_map hZ, Measure.snd_map_prodMk hsub hZ]

theorem ae_integrable_of_integrable [IsFiniteMeasure P]
    (hπ : IsRegularCondProbVersion 𝒢 P h𝒢 Z π) (hZ : Measurable Z)
    {φ : 𝒳 → ℝ} (hφ_meas : Measurable φ) (hφ_int : Integrable (φ ∘ Z) P) :
    ∀ᵐ ω ∂P, Integrable φ (π ω : Measure 𝒳) := by
  have hsub : Measurable (toSubMeas 𝒢) := measurable_toSubMeas h𝒢
  have hmap : Integrable φ (subMeasKernel π hπ.measurable ∘ₘ P.map (toSubMeas 𝒢)) := by
    rw [hπ.comp_subMeas_eq_map hZ,
      integrable_map_measure hφ_meas.aestronglyMeasurable hZ.aemeasurable]
    exact hφ_int
  exact ae_of_ae_map hsub.aemeasurable (Measure.ae_integrable_of_integrable_comp hmap)

/-- Conditional expectation representation: for every Borel measurable $\varphi : \mathcal{X} \to
\mathbb{R}$ with $\varphi \circ Z$ integrable under $P$,
$\mathbb{E}[\varphi(Z) \mid \mathcal{G}] = \int_{\mathcal{X}} \varphi(x)\,\pi_\omega(dx)$ holds
$P$-almost surely. -/
theorem condExp_ae_eq_integral [IsFiniteMeasure P]
    (hπ : IsRegularCondProbVersion 𝒢 P h𝒢 Z π) (hZ : Measurable Z)
    {φ : 𝒳 → ℝ} (hφ_meas : Measurable φ) (hφ_int : Integrable (φ ∘ Z) P) :
    P[φ ∘ Z | 𝒢] =ᵐ[P] fun ω ↦ ∫ x, φ x ∂(π ω : Measure 𝒳) := by
  have hsub : Measurable (toSubMeas 𝒢) := measurable_toSubMeas h𝒢
  have hP' : IsFiniteMeasure (P.map (toSubMeas 𝒢)) := Measure.isFiniteMeasure_map P (toSubMeas 𝒢)
  let κ := subMeasKernel π hπ.measurable
  have hcomp_eq := hπ.compProd_subMeas_eq_map hZ
  have hPair : Measurable (fun ω ↦ (toSubMeas 𝒢 ω, Z ω)) := hsub.prodMk hZ
  have hProdInt : Integrable (fun p : SubMeas Ω 𝒢 × 𝒳 ↦ φ p.2)
      ((P.map (toSubMeas 𝒢)) ⊗ₘ κ) := by
    rw [hcomp_eq]
    change Integrable (φ ∘ Prod.snd) (P.map fun ω ↦ (toSubMeas 𝒢 ω, Z ω))
    rw [integrable_map_measure (hφ_meas.comp measurable_snd).aestronglyMeasurable
      hPair.aemeasurable]
    exact hφ_int
  have hNormInt : Integrable (fun ω ↦ ∫ x, ‖φ x‖ ∂(π ω : Measure 𝒳)) P := by
    have hmap : Integrable φ (κ ∘ₘ P.map (toSubMeas 𝒢)) := by
      rw [hπ.comp_subMeas_eq_map hZ,
        integrable_map_measure hφ_meas.aestronglyMeasurable hZ.aemeasurable]
      exact hφ_int
    exact (integrable_map_measure
      ((hφ_meas.norm.stronglyMeasurable.comp_measurable
        measurable_snd).integral_kernel_prod_right'.aestronglyMeasurable)
      hsub.aemeasurable).mp (Measure.integrable_integral_norm_of_integrable_comp hmap)
  have hSM' : StronglyMeasurable (fun ω : SubMeas Ω 𝒢 ↦ ∫ x, φ x ∂κ ω) :=
    (hφ_meas.stronglyMeasurable.comp_measurable measurable_snd).integral_kernel_prod_right'
  have hSM : StronglyMeasurable[𝒢] (fun ω : Ω ↦ ∫ x, φ x ∂(π ω : Measure 𝒳)) :=
    hSM'.comp_measurable (measurable_toSubMeas_self 𝒢)
  have hInt : Integrable (fun ω ↦ ∫ x, φ x ∂(π ω : Measure 𝒳)) P :=
    ⟨(hSM.mono h𝒢).aestronglyMeasurable,
      hNormInt.hasFiniteIntegral.mono' (ae_of_all _ fun _ ↦ norm_integral_le_integral_norm φ)⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq h𝒢 hφ_int
    (fun _ _ _ ↦ hInt.integrableOn) (fun A hA _ ↦ ?_) hSM.aestronglyMeasurable).symm
  let A' : Set (SubMeas Ω 𝒢) := SubMeas.val ⁻¹' A
  have hA' : MeasurableSet A' := ⟨A, hA, rfl⟩
  change ∫ ω in toSubMeas 𝒢 ⁻¹' A',
      (fun y : SubMeas Ω 𝒢 ↦ ∫ x, φ x ∂κ y) (toSubMeas 𝒢 ω) ∂P = _
  rw [← setIntegral_map hA' hSM'.aestronglyMeasurable hsub.aemeasurable]
  have huniv : ∀ y : SubMeas Ω 𝒢, ∫ x, φ x ∂κ y =
      ∫ x in Set.univ, (fun p : SubMeas Ω 𝒢 × 𝒳 ↦ φ p.2) (y, x) ∂κ y := fun y ↦ by simp
  simp_rw [huniv]
  rw [← Measure.setIntegral_compProd hA' MeasurableSet.univ hProdInt.integrableOn]
  conv_lhs => rw [hcomp_eq]
  change ∫ x in A' ×ˢ univ, (φ ∘ Prod.snd) x ∂P.map (fun ω ↦ (toSubMeas 𝒢 ω, Z ω)) = _
  rw [setIntegral_map (hA'.prod MeasurableSet.univ)
    (hφ_meas.comp measurable_snd).aestronglyMeasurable hPair.aemeasurable]
  have hpre : (fun ω ↦ (toSubMeas 𝒢 ω, Z ω)) ⁻¹' (A' ×ˢ Set.univ) = A := by
    ext ω; simp [A', toSubMeas]
  rw [hpre]
  rfl

theorem ae_eq [StandardBorelSpace 𝒳] [IsFiniteMeasure P]
    (h₁ : IsRegularCondProbVersion 𝒢 P h𝒢 Z π)
    {π' : Ω → ProbabilityMeasure 𝒳} (h₂ : IsRegularCondProbVersion 𝒢 P h𝒢 Z π') :
    π =ᵐ[P] π' :=
  ae_eq_of_forall_measurableSet_measureReal_eq h𝒢 h₁.measurable h₂.measurable fun _ hC ↦
    (h₁.measureReal_ae_eq_condExp hC).trans (h₂.measureReal_ae_eq_condExp hC).symm

end IsRegularCondProbVersion

/-- Constructive existence of regular conditional probability versions valued in
$\mathcal{P}(\mathcal{X})$ on any nonempty standard Borel state space $\mathcal{X}$. -/
theorem exists_isRegularCondProbVersion {Ω 𝒳 : Type*}
    (𝒢 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    (P : Measure Ω) [IsFiniteMeasure P] (h𝒢 : 𝒢 ≤ mΩ)
    {Z : Ω → 𝒳} (hZ : Measurable Z) :
    ∃ π : Ω → ProbabilityMeasure 𝒳, IsRegularCondProbVersion 𝒢 P h𝒢 Z π := by
  have hsub : Measurable (toSubMeas 𝒢) := measurable_toSubMeas h𝒢
  let κ : Kernel (SubMeas Ω 𝒢) 𝒳 := condDistrib Z (toSubMeas 𝒢) P
  refine ⟨fun ω ↦ Kernel.probabilityMeasure κ (toSubMeas 𝒢 ω),
    (Kernel.measurable_probabilityMeasure κ).comp (measurable_toSubMeas_self 𝒢), fun C hC ↦ ?_⟩
  have hcd := condDistrib_ae_eq_condExp (μ := P) hsub hZ hC
  have hind : (Z ⁻¹' C).indicator (fun _ : Ω ↦ (1 : ℝ)) = (C.indicator fun _ ↦ (1 : ℝ)) ∘ Z := rfl
  rw [comap_toSubMeas, hind] at hcd
  simpa only [Kernel.probabilityMeasure_toMeasure] using hcd

/-- Standing basic model assumptions packaging standard Borel state/action/perturbation spaces,
measurable controlled dynamics, exogenous noise independence, finite measurable primary and
observable partitions, nonanticipative admissible controls, and $\mathcal{P}(\mathcal{X})$-valued
regular conditional probability versions $\pi_t$ (filtered) and $\pi_t^{\mathrm{pred}}$
(representing the one-step predictive law $\pi_{t+1}^-$ of $X_{t+1}$ given $\mathcal{H}_t$). -/
structure BasicModelAssumptions (Ω 𝒳 𝒰 E V : Type*)
    [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
    [MeasurableSpace E] [MeasurableSpace V] (m r : ℕ) where
  /-- Ambient probability measure $\mathbb{P}$ on $(\Omega, \mathcal{F})$. -/
  P : Measure Ω
  isProbabilityMeasure_P : IsProbabilityMeasure P
  /-- Marginal law $\nu_\eta$ of the first perturbation sequence. -/
  ν_η : Measure E
  isProbabilityMeasure_η : IsProbabilityMeasure ν_η
  /-- Marginal law $\nu_\varepsilon$ of the second perturbation sequence. -/
  ν_ε : Measure V
  isProbabilityMeasure_ε : IsProbabilityMeasure ν_ε
  standardBorel_𝒳 : StandardBorelSpace 𝒳
  standardBorel_𝒰 : StandardBorelSpace 𝒰
  standardBorel_E : StandardBorelSpace E
  standardBorel_V : StandardBorelSpace V
  /-- Borel-measurable state-transition map $G : \mathcal{X} \times \mathcal{U} \times \mathsf{E}
  \times \mathsf{V} \to \mathcal{X}$. -/
  G : 𝒳 × 𝒰 × E × V → 𝒳
  measurable_G : Measurable G
  /-- Nonempty admissible action correspondence $\mathcal{U}(x) \subseteq \mathcal{U}$. -/
  admissibleActions : 𝒳 → Set 𝒰
  admissibleActions_nonempty : ∀ x, (admissibleActions x).Nonempty
  /-- Finite measurable primary partition and observable classes. -/
  part : ObservablePartition 𝒳 m r
  /-- Hidden state process $\{X_t\}_{t \ge 0}$. -/
  X : ℕ → Ω → 𝒳
  /-- Control process $\{U_t\}_{t \ge 0}$. -/
  U : ℕ → Ω → 𝒰
  /-- First exogenous perturbation sequence (with `η t` acting in `X t → X (t + 1)`). -/
  η : ℕ → Ω → E
  /-- Second exogenous perturbation sequence (with `ε t` acting in `X t → X (t + 1)`). -/
  ε : ℕ → Ω → V
  measurable_X₀ : Measurable (X 0)
  measurable_η : ∀ t, Measurable (η t)
  measurable_ε : ∀ t, Measurable (ε t)
  dynamics : IsControlledStateDynamics G X U η ε
  independence : ExogenousNoiseIndependence P (X 0) η ε ν_η ν_ε
  admissible : IsAdmissibleControlProcess P admissibleActions X (obsProcess part X) U
  /-- Ambient sub-σ-algebra bound derived from measurability, bundled to index `π` and `π_pred`. -/
  ctrlFiltration_le : ∀ t, ctrlFiltration (obsProcess part X) U t ≤ mΩ
  /-- Filtered conditional distributions $\pi_t(C) = \mathbb{P}(X_t \in C \mid \mathcal{H}_t)$. -/
  π : ℕ → Ω → ProbabilityMeasure 𝒳
  /-- One-step predictive conditional distributions $\pi_{t+1}^-(C) = \mathbb{P}(X_{t+1} \in C
  \mid \mathcal{H}_t)$, indexed by $t \in \mathbb{N}$. -/
  π_pred : ℕ → Ω → ProbabilityMeasure 𝒳
  isRegular_π : ∀ t, IsRegularCondProbVersion (ctrlFiltration (obsProcess part X) U t) P
    (ctrlFiltration_le t) (X t) (π t)
  isRegular_π_pred : ∀ t, IsRegularCondProbVersion (ctrlFiltration (obsProcess part X) U t) P
    (ctrlFiltration_le t) (X (t + 1)) (π_pred t)

theorem measurable_state_and_ctrlFiltration_le_of_nonanticipative {Ω 𝒳 𝒰 E V : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
    [MeasurableSpace E] [MeasurableSpace V] {m r : ℕ}
    {G : 𝒳 × 𝒰 × E × V → 𝒳} (hG : Measurable G) (Part : ObservablePartition 𝒳 m r)
    {X : ℕ → Ω → 𝒳} {U : ℕ → Ω → 𝒰} {η : ℕ → Ω → E} {ε : ℕ → Ω → V}
    (hdyn : IsControlledStateDynamics G X U η ε)
    (hX₀ : Measurable (X 0)) (hη : ∀ t, Measurable (η t)) (hε : ∀ t, Measurable (ε t))
    (hU : IsNonanticipativeControl (obsProcess Part X) U) :
    ∀ t : ℕ, Measurable (X t) ∧ ctrlFiltration (obsProcess Part X) U t ≤ mΩ
  | 0 => by
    rw [ctrlFiltration_zero]
    exact ⟨hX₀, (Part.measurable_obsClassMap.comp hX₀).comap_le⟩
  | t + 1 => by
    obtain ⟨hXt, hHt⟩ :=
      measurable_state_and_ctrlFiltration_le_of_nonanticipative hG Part hdyn hX₀ hη hε hU t
    have hUt : Measurable (U t) := (hU t).mono hHt le_rfl
    have hXt1 : Measurable (X (t + 1)) := by
      rw [hdyn.step_eq t]
      exact hG.comp (hXt.prodMk (hUt.prodMk ((hη t).prodMk (hε t))))
    rw [ctrlFiltration_succ]
    exact ⟨hXt1, sup_le (sup_le hHt hUt.comap_le)
      (Part.measurable_obsClassMap.comp hXt1).comap_le⟩

theorem BasicModelAssumptions.measurable_X {Ω 𝒳 𝒰 E V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
    [MeasurableSpace E] [MeasurableSpace V] {m r : ℕ}
    (M : BasicModelAssumptions Ω 𝒳 𝒰 E V m r) (t : ℕ) :
    Measurable (M.X t) :=
  (measurable_state_and_ctrlFiltration_le_of_nonanticipative M.measurable_G M.part M.dynamics
    M.measurable_X₀ M.measurable_η M.measurable_ε M.admissible.nonanticipative t).1

theorem BasicModelAssumptions.measurable_U {Ω 𝒳 𝒰 E V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
    [MeasurableSpace E] [MeasurableSpace V] {m r : ℕ}
    (M : BasicModelAssumptions Ω 𝒳 𝒰 E V m r) (t : ℕ) :
    Measurable (M.U t) :=
  (M.admissible.nonanticipative t).mono (M.ctrlFiltration_le t) le_rfl

end Papers.arxiv_2608_13825
