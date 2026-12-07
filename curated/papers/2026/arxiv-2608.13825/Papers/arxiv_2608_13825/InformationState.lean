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
public import Mathlib.MeasureTheory.Measure.DiracProba
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
public import PaperLib.MeasureTheory.Constructions.SuslinProbability
public import Papers.arxiv_2608_13825.RecursiveFiltering

/-!
# Information-State Space, Update Operator, and Controlled Markov Property

This module formalizes the information-state reduction for controlled hidden-state processes
observed through finite measurable state-space partitions under standard Lean axioms:
the nonempty observable class index set $\mathsf{J}$, class-supported probability simplices
$\mathcal{P}_j$ and standard Borel / weak-Borel information space $\mathcal{I}$, singleton-class
collapse and almost-sure reachability of $\mathcal{I}$ for all $t \ge 0$, admissible action sets
$\mathcal{U}(I)$ and their graph $\mathrm{Gr}(\mathcal{U})$, the Borel-measurable update operator
$\Psi$, observation probabilities $\vartheta_k$ and stochastic observation kernel $R$, the
controlled transition kernel $\mathcal{K}$ and its zero-mass branch invariance, coincidence of
filtrations $\mathscr{I}_t = \mathcal{H}_t$, and the controlled Markov property of $\{I_t\}$.

## Main declarations

* `Papers.arxiv_2608_13825.NonemptyObsClass`, `Papers.arxiv_2608_13825.ClassSupportedProb`,
  `Papers.arxiv_2608_13825.InfoSpace`, `Papers.arxiv_2608_13825.tendsto_infoSpace_iff`.
* `Papers.arxiv_2608_13825.rawInfoState`, `Papers.arxiv_2608_13825.information_state_reachable`,
  `Papers.arxiv_2608_13825.classSupportedProb_singleton_eq`,
  `Papers.arxiv_2608_13825.infoStateProcess`, `Papers.arxiv_2608_13825.infoAdmissibleActions`,
  `Papers.arxiv_2608_13825.infoActionGraph`.
* `Papers.arxiv_2608_13825.infoUpdate`, `Papers.arxiv_2608_13825.measurable_infoUpdate`,
  `Papers.arxiv_2608_13825.infoObsProb`, `Papers.arxiv_2608_13825.infoObsKernel`,
  `Papers.arxiv_2608_13825.infoKernel`, `Papers.arxiv_2608_13825.integral_infoKernel`,
  `Papers.arxiv_2608_13825.infoKernel_indep_zeroMassBranchReference`.
* `Papers.arxiv_2608_13825.infoFiltration`,
  `Papers.arxiv_2608_13825.infoFiltration_eq_ctrlFiltration`,
  `Papers.arxiv_2608_13825.info_controlled_markov_ctrlFiltration`,
  `Papers.arxiv_2608_13825.info_controlled_markov_infoFiltration`,
  `Papers.arxiv_2608_13825.condExp_infoStateProcess_succ_ae_eq_integral_infoKernel`.

## Source correspondence

* Section 5.1–5.5 (, Definition 1
  , Remark 7 ,
  Propositions 6–9, Theorem 4 , `arXiv:2608.13825v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_13825

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ProbabilityTheory Topology

private theorem measurable_sub_prodMk {Ω β γ : Type*} {𝒢 : MeasurableSpace Ω}
    [MeasurableSpace β] [MeasurableSpace γ] {f : Ω → β} {g : Ω → γ}
    (hf : Measurable[𝒢] f) (hg : Measurable[𝒢] g) : Measurable[𝒢] (fun ω ↦ (f ω, g ω)) :=
  @Measurable.prodMk Ω 𝒢 β γ _ _ f g hf hg

private theorem finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, add_apply, ih, Finset.sum_insert hi]

/-! ### Nonempty observable class index set $\mathsf{J}$ -/

/-- Index set $\mathsf{J} = \{j \in \{1, \dots, r + 1\} : O_j \neq \varnothing\}$ of nonempty
observable classes associated with an `ObservablePartition`. -/
def NonemptyObsClass {𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    (Part : ObservablePartition 𝒳 m r) : Type :=
  {j : Fin (r + 1) // (Part.obsClass j).Nonempty}

@[ext] theorem NonemptyObsClass.ext {𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    {Part : ObservablePartition 𝒳 m r} {k₁ k₂ : NonemptyObsClass Part} (h : k₁.1 = k₂.1) :
    k₁ = k₂ := Subtype.ext h

section NonemptyObsClassInstances
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ} (Part : ObservablePartition 𝒳 m r)
/-- Computable decidable equality on `NonemptyObsClass Part` inherited from `Fin (r + 1)`. -/
instance instDecidableEqNonemptyObsClass : DecidableEq (NonemptyObsClass Part) :=
  fun a b ↦ decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm
/-- Finite enumeration of the nonempty observable classes $\mathsf{J}$. -/
noncomputable instance instFintypeNonemptyObsClass : Fintype (NonemptyObsClass Part) := by
  classical exact Subtype.fintype fun j : Fin (r + 1) ↦ (Part.obsClass j).Nonempty
/-- Discrete topology on the finite class index set $\mathsf{J}$. -/
instance instTopologicalSpaceNonemptyObsClass : TopologicalSpace (NonemptyObsClass Part) :=
  inferInstanceAs (TopologicalSpace (Subtype _))
/-- Every subset of $\mathsf{J}$ is open. -/
instance instDiscreteTopologyNonemptyObsClass : DiscreteTopology (NonemptyObsClass Part) :=
  inferInstanceAs (DiscreteTopology (Subtype _))
/-- $\mathsf{J}$ is compact as a finite discrete space. -/
instance instCompactSpaceNonemptyObsClass : CompactSpace (NonemptyObsClass Part) :=
  Finite.compactSpace
/-- $\mathsf{J}$ is a Polish space in the discrete topology. -/
instance instPolishSpaceNonemptyObsClass : PolishSpace (NonemptyObsClass Part) :=
  inferInstanceAs (PolishSpace (Subtype _))
/-- Discrete measurable structure on $\mathsf{J}$. -/
instance instMeasurableSpaceNonemptyObsClass : MeasurableSpace (NonemptyObsClass Part) :=
  inferInstanceAs (MeasurableSpace (Subtype _))
/-- Every subset of $\mathsf{J}$ is measurable. -/
instance instDiscreteMeasurableSpaceNonemptyObsClass :
    DiscreteMeasurableSpace (NonemptyObsClass Part) :=
  inferInstanceAs (DiscreteMeasurableSpace (Subtype _))
/-- Singletons in $\mathsf{J}$ are measurable. -/
instance instMeasurableSingletonClassNonemptyObsClass :
    MeasurableSingletonClass (NonemptyObsClass Part) :=
  inferInstanceAs (MeasurableSingletonClass (Subtype _))
/-- Borel compatibility of the discrete topology and discrete $\sigma$-field on $\mathsf{J}$. -/
instance instBorelSpaceNonemptyObsClass : BorelSpace (NonemptyObsClass Part) :=
  inferInstanceAs (BorelSpace (Subtype _))
/-- $\mathsf{J}$ is a standard Borel space. -/
instance instStandardBorelSpaceNonemptyObsClass : StandardBorelSpace (NonemptyObsClass Part) :=
  standardBorel_of_polish
/-- Canonical nonempty observable class index attached to a state point $x \in \mathcal{X}$. -/
noncomputable def NonemptyObsClass.ofPoint (x : 𝒳) : NonemptyObsClass Part :=
  ⟨Part.obsClassMap x, x, Part.mem_obsClass_obsClassMap x⟩
@[simp, grind =] theorem NonemptyObsClass.val_ofPoint (x : 𝒳) :
    (NonemptyObsClass.ofPoint Part x).1 = Part.obsClassMap x := rfl
theorem measurable_nonemptyObsClass_ofPoint : Measurable (NonemptyObsClass.ofPoint Part) :=
  Part.measurable_obsClassMap.subtype_mk
/-- Whenever $\mathcal{X}$ is nonempty, $\mathsf{J}$ is nonempty. -/
instance instNonemptyNonemptyObsClass [h𝒳 : Nonempty 𝒳] : Nonempty (NonemptyObsClass Part) :=
  ⟨NonemptyObsClass.ofPoint Part h𝒳.some⟩
end NonemptyObsClassInstances

/-! ### Class-supported probability simplices $\mathcal{P}_j$ and information space $\mathcal{I}$ -/

/-- Class-supported probability simplex $\mathcal{P}_j = \{\mu \in \mathcal{P}(\mathcal{X}) :
\mu(O_j) = 1\}$ of probability measures concentrating on observable class $O_j$. -/
def ClassSupportedProb {𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    (Part : ObservablePartition 𝒳 m r) (j : Fin (r + 1)) : Set (ProbabilityMeasure 𝒳) :=
  {μ : ProbabilityMeasure 𝒳 | (μ : Measure 𝒳) (Part.obsClass j) = 1}

@[simp, grind =] theorem mem_classSupportedProb_iff {𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    {Part : ObservablePartition 𝒳 m r} {j : Fin (r + 1)} {μ : ProbabilityMeasure 𝒳} :
    μ ∈ ClassSupportedProb Part j ↔ (μ : Measure 𝒳) (Part.obsClass j) = 1 := Iff.rfl

/-- Information space $\mathcal{I} = \bigcup_{j \in \mathsf{J}} (\{j\} \times \mathcal{P}_j)$
pairing nonempty observable class labels with probability measures supported on that class. -/
def InfoSpace {𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    (Part : ObservablePartition 𝒳 m r) : Type _ :=
  {p : NonemptyObsClass Part × ProbabilityMeasure 𝒳 // p.2 ∈ ClassSupportedProb Part p.1.1}

section InfoSpaceAccessors
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ} {Part : ObservablePartition 𝒳 m r}
/-- Nonempty observable class label $j \in \mathsf{J}$ of an information state $I = (j, \mu)$. -/
def InfoSpace.obsLabel (I : InfoSpace Part) : NonemptyObsClass Part := I.1.1
/-- Ambient class index in $\{1, \dots, r + 1\}$ of an information state $I = (j, \mu)$. -/
def InfoSpace.obsIndex (I : InfoSpace Part) : Fin (r + 1) := I.1.1.1
/-- Posterior probability measure $\mu \in \mathcal{P}(\mathcal{X})$ of $I = (j, \mu)$. -/
def InfoSpace.belief (I : InfoSpace Part) : ProbabilityMeasure 𝒳 := I.1.2
theorem InfoSpace.obsClass_nonempty (I : InfoSpace Part) :
    (Part.obsClass I.obsIndex).Nonempty := I.1.1.2
theorem InfoSpace.belief_mem_classSupportedProb (I : InfoSpace Part) :
    I.belief ∈ ClassSupportedProb Part I.obsIndex := I.2
theorem InfoSpace.belief_obsClass_eq_one (I : InfoSpace Part) :
    (I.belief : Measure 𝒳) (Part.obsClass I.obsIndex) = 1 := I.2
theorem InfoSpace.belief_compl_obsClass_eq_zero (I : InfoSpace Part) :
    (I.belief : Measure 𝒳) (Part.obsClass I.obsIndex)ᶜ = 0 := by
  rw [prob_compl_eq_one_sub (Part.measurableSet_obsClass I.obsIndex), I.belief_obsClass_eq_one,
    tsub_self]
/-- Constructor building an element of `InfoSpace Part` from $k \in \mathsf{J}$,
$\mu \in \mathcal{P}(\mathcal{X})$, and $\mu(O_k) = 1$. -/
def InfoSpace.mk' (k : NonemptyObsClass Part) (μ : ProbabilityMeasure 𝒳)
    (hμ : (μ : Measure 𝒳) (Part.obsClass k.1) = 1) : InfoSpace Part := ⟨(k, μ), hμ⟩
section MkSimp
variable (k : NonemptyObsClass Part) (μ : ProbabilityMeasure 𝒳)
  (hμ : (μ : Measure 𝒳) (Part.obsClass k.1) = 1)
@[simp, grind =] theorem InfoSpace.obsLabel_mk' : (InfoSpace.mk' k μ hμ).obsLabel = k := rfl
@[simp, grind =] theorem InfoSpace.obsIndex_mk' : (InfoSpace.mk' k μ hμ).obsIndex = k.1 := rfl
@[simp, grind =] theorem InfoSpace.belief_mk' : (InfoSpace.mk' k μ hμ).belief = μ := rfl
end MkSimp
@[simp, grind =] theorem InfoSpace.val_obsLabel (I : InfoSpace Part) :
    I.obsLabel.1 = I.obsIndex := rfl
@[ext] theorem InfoSpace.ext {I₁ I₂ : InfoSpace Part}
    (h₁ : I₁.obsLabel = I₂.obsLabel) (h₂ : I₁.belief = I₂.belief) : I₁ = I₂ :=
  Subtype.ext (Prod.ext h₁ h₂)
end InfoSpaceAccessors

/-- Whenever $\mathcal{X}$ is standard Borel, $\mathcal{P}(\mathcal{X})$ is standard Borel. -/
theorem standardBorelSpace_probabilityMeasure (𝒳 : Type*) [MeasurableSpace 𝒳]
    [StandardBorelSpace 𝒳] : StandardBorelSpace (ProbabilityMeasure 𝒳) := by
  let U := upgradeStandardBorel 𝒳
  let _ : TopologicalSpace 𝒳 := U.toTopologicalSpace
  have := U.toBorelSpace; have := U.toPolishSpace; exact standardBorel_of_polish

section InfoSpaceInstances
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ} (Part : ObservablePartition 𝒳 m r)
/-- Whenever $\mathcal{X}$ is nonempty, the information space $\mathcal{I}$ is nonempty. -/
instance instNonemptyInfoSpace [h𝒳 : Nonempty 𝒳] : Nonempty (InfoSpace Part) :=
  let x := h𝒳.some
  ⟨InfoSpace.mk' (NonemptyObsClass.ofPoint Part x) (diracProba x)
    (diracProba_toMeasure_apply_of_mem (Part.mem_obsClass_obsClassMap x))⟩
/-- Trace $\sigma$-field on $\mathcal{I}$ inherited from $\mathsf{J} \times
\mathcal{P}(\mathcal{X})$. -/
instance instMeasurableSpaceInfoSpace : MeasurableSpace (InfoSpace Part) :=
  inferInstanceAs (MeasurableSpace (Subtype _))
/-- Subtype weak topology on $\mathcal{I}$ inherited from discrete $\mathsf{J}$ and narrow
convergence on $\mathcal{P}(\mathcal{X})$. -/
instance instTopologicalSpaceInfoSpace [TopologicalSpace 𝒳] [OpensMeasurableSpace 𝒳] :
    TopologicalSpace (InfoSpace Part) := inferInstanceAs (TopologicalSpace (Subtype _))
theorem measurableSet_classSupportedProb (j : Fin (r + 1)) :
    MeasurableSet (ClassSupportedProb Part j) :=
  (ProbabilityMeasure.measurable_iff_forall_measurableSet_apply.mp measurable_id
    (Part.obsClass j) (Part.measurableSet_obsClass j)) (measurableSet_singleton 1)
theorem measurableSet_infoSpaceSubtype :
    MeasurableSet {p : NonemptyObsClass Part × ProbabilityMeasure 𝒳 |
      p.2 ∈ ClassSupportedProb Part p.1.1} := by
  have heq : {p : NonemptyObsClass Part × ProbabilityMeasure 𝒳 |
      p.2 ∈ ClassSupportedProb Part p.1.1} =
      ⋃ k : NonemptyObsClass Part, ({k} : Set _) ×ˢ ClassSupportedProb Part k.1 := by
    ext ⟨k, μ⟩; simp
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦
    (measurableSet_singleton k).prod (measurableSet_classSupportedProb Part k.1)
/-- On a Polish Borel state space $\mathcal{X}$, the trace Giry $\sigma$-field on $\mathcal{I}$
coincides with the Borel $\sigma$-field of its class-disjoint weak topology. -/
instance instBorelSpaceInfoSpace [TopologicalSpace 𝒳] [PolishSpace 𝒳] [BorelSpace 𝒳] :
    BorelSpace (InfoSpace Part) := inferInstanceAs (BorelSpace (Subtype _))
/-- On a Polish Borel state space $\mathcal{X}$, $\mathcal{I}$ is Hausdorff in its weak
topology. -/
instance instT2SpaceInfoSpace [TopologicalSpace 𝒳] [PolishSpace 𝒳] [BorelSpace 𝒳] :
    T2Space (InfoSpace Part) := inferInstanceAs (T2Space (Subtype _))
/-- Whenever $\mathcal{X}$ is standard Borel, $(\mathcal{I}, \mathcal{B}(\mathcal{I}))$ is
standard Borel. -/
instance instStandardBorelSpaceInfoSpace [StandardBorelSpace 𝒳] :
    StandardBorelSpace (InfoSpace Part) := by
  have := standardBorelSpace_probabilityMeasure 𝒳
  exact MeasurableSet.standardBorel (measurableSet_infoSpaceSubtype Part)
end InfoSpaceInstances

section InfoSpaceTopologyAndMeasurability
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ} {Part : ObservablePartition 𝒳 m r}
theorem InfoSpace.measurable_obsLabel : Measurable (InfoSpace.obsLabel (Part := Part)) :=
  measurable_fst.comp measurable_subtype_coe
theorem InfoSpace.measurable_obsIndex : Measurable (InfoSpace.obsIndex (Part := Part)) :=
  measurable_subtype_coe.comp InfoSpace.measurable_obsLabel
theorem InfoSpace.measurable_belief : Measurable (InfoSpace.belief (Part := Part)) :=
  measurable_snd.comp measurable_subtype_coe
theorem InfoSpace.measurable_iff {α : Type*} {mα : MeasurableSpace α} {f : α → InfoSpace Part} :
    Measurable[mα] f ↔
      Measurable[mα] (fun a ↦ (f a).obsLabel) ∧ Measurable[mα] (fun a ↦ (f a).belief) :=
  ⟨fun hf ↦ ⟨fun _ hs ↦ hf (InfoSpace.measurable_obsLabel hs),
      fun _ hs ↦ hf (InfoSpace.measurable_belief hs)⟩,
    fun ⟨h₁, h₂⟩ ↦ (measurable_sub_prodMk h₁ h₂).subtype_mk⟩
theorem InfoSpace.continuous_obsLabel [TopologicalSpace 𝒳] [OpensMeasurableSpace 𝒳] :
    Continuous (InfoSpace.obsLabel (Part := Part)) := continuous_fst.comp continuous_subtype_val
theorem InfoSpace.continuous_belief [TopologicalSpace 𝒳] [OpensMeasurableSpace 𝒳] :
    Continuous (InfoSpace.belief (Part := Part)) := continuous_snd.comp continuous_subtype_val
/-- Convergence in the weak topology on $\mathcal{I}$ holds iff the class label stabilizes
eventually and the posterior converges weakly in $\mathcal{P}(\mathcal{X})$. -/
theorem tendsto_infoSpace_iff [TopologicalSpace 𝒳] [OpensMeasurableSpace 𝒳] {α : Type*}
    {l : Filter α} {f : α → InfoSpace Part} {I : InfoSpace Part} :
    Tendsto f l (𝓝 I) ↔ (∀ᶠ a in l, (f a).obsLabel = I.obsLabel) ∧
      Tendsto (fun a ↦ (f a).belief) l (𝓝 I.belief) := by
  refine ⟨fun hf ↦ ⟨?_, (InfoSpace.continuous_belief.tendsto I).comp hf⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · simpa [nhds_discrete] using (InfoSpace.continuous_obsLabel.tendsto I).comp hf
  · have h₁' : Tendsto (fun a ↦ (f a).obsLabel) l (𝓝 I.obsLabel) := by
      rwa [nhds_discrete, tendsto_pure]
    exact tendsto_subtype_rng.mpr (h₁'.prodMk_nhds h₂)
end InfoSpaceTopologyAndMeasurability

/-! ### Information-state process, singleton classes, reachability, and admissible actions -/

section RawAndSingleton
variable {Ω 𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
/-- Ambient information state $I_t(\omega) = (Y_t(\omega), \pi_t(\omega))$. -/
noncomputable def rawInfoState (Part : ObservablePartition 𝒳 m r) (X : ℕ → Ω → 𝒳)
    (π : ℕ → Ω → ProbabilityMeasure 𝒳) (t : ℕ) (ω : Ω) : Fin (r + 1) × ProbabilityMeasure 𝒳 :=
  (obsProcess Part X t ω, π t ω)
@[simp, grind =] theorem rawInfoState_apply (Part : ObservablePartition 𝒳 m r) (X : ℕ → Ω → 𝒳)
    (π : ℕ → Ω → ProbabilityMeasure 𝒳) (t : ℕ) (ω : Ω) :
    rawInfoState Part X π t ω = (obsProcess Part X t ω, π t ω) := rfl
/-- Ambient subset of $\{1, \dots, r + 1\} \times \mathcal{P}(\mathcal{X})$ representing
$\mathcal{I}$. -/
def rawInfoSpaceSet (Part : ObservablePartition 𝒳 m r) :
    Set (Fin (r + 1) × ProbabilityMeasure 𝒳) :=
  {p | (Part.obsClass p.1).Nonempty ∧ (p.2 : Measure 𝒳) (Part.obsClass p.1) = 1}
@[simp, grind =] theorem mem_rawInfoSpaceSet_iff {Part : ObservablePartition 𝒳 m r}
    {p : Fin (r + 1) × ProbabilityMeasure 𝒳} : p ∈ rawInfoSpaceSet Part ↔
      (Part.obsClass p.1).Nonempty ∧ (p.2 : Measure 𝒳) (Part.obsClass p.1) = 1 := Iff.rfl
/-- When $O_j = \{x_j\}$ is a singleton, $\mathcal{P}_j = \{\delta_{x_j}\}$. -/
theorem classSupportedProb_singleton_eq (Part : ObservablePartition 𝒳 m r) {j : Fin (r + 1)}
    {x_j : 𝒳} (hsingle : Part.obsClass j = {x_j}) :
    ClassSupportedProb Part j = {MeasureTheory.diracProba x_j} := by
  ext μ; simp only [mem_classSupportedProb_iff, mem_singleton_iff]
  refine ⟨fun hμ ↦ ?_, fun h ↦ by rw [h, hsingle]; exact diracProba_toMeasure_apply_of_mem rfl⟩
  have h₁ : (μ : Measure 𝒳) {x_j} = 1 := hsingle ▸ hμ
  have h₀ : (μ : Measure 𝒳) ({x_j} : Set 𝒳)ᶜ = 0 := by
    rw [prob_compl_eq_one_sub (hsingle ▸ Part.measurableSet_obsClass j), h₁, tsub_self]
  refine ProbabilityMeasure.toMeasure_injective (Measure.ext fun C hC ↦ ?_)
  by_cases hx : x_j ∈ C
  · rw [le_antisymm prob_le_one (h₁ ▸ measure_mono (singleton_subset_iff.mpr hx)),
      diracProba_toMeasure_apply_of_mem hx]
  · rw [measure_mono_null (subset_compl_singleton_iff.mpr hx) h₀,
      diracProba_toMeasure_apply' x_j hC, indicator_of_notMem hx]
theorem InfoSpace.belief_eq_diracProba_of_singleton {Part : ObservablePartition 𝒳 m r}
    (I : InfoSpace Part) {x_j : 𝒳} (hsingle : Part.obsClass I.obsIndex = {x_j}) :
    I.belief = MeasureTheory.diracProba x_j := by
  have hmem := I.belief_mem_classSupportedProb
  rwa [classSupportedProb_singleton_eq Part hsingle, mem_singleton_iff] at hmem
theorem InfoSpace.eq_mk'_diracProba_of_singleton {Part : ObservablePartition 𝒳 m r}
    (I : InfoSpace Part) (k : NonemptyObsClass Part) {x_j : 𝒳}
    (hk : I.obsLabel = k) (hsingle : Part.obsClass k.1 = {x_j}) :
    I = InfoSpace.mk' k (MeasureTheory.diracProba x_j)
      (by rw [hsingle]; exact diracProba_toMeasure_apply_of_mem (mem_singleton x_j)) :=
  InfoSpace.ext hk (I.belief_eq_diracProba_of_singleton (by rw [← I.val_obsLabel, hk, hsingle]))
end RawAndSingleton

section InfoStateProcessAndReachability
variable {Ω 𝒳 𝒰 E V : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
  [MeasurableSpace E] [MeasurableSpace V] {m r : ℕ} (M : BasicModelAssumptions Ω 𝒳 𝒰 E V m r)

/-- At every stage $t \in \mathbb{N}$, $\pi_t(O_{Y_t}) = 1$ holds $\mathbb{P}$-almost surely. -/
theorem posterior_support_current_class_ae (t : ℕ) :
    ∀ᵐ ω ∂M.P, (M.π t ω : Measure 𝒳) (M.part.obsClass (obsProcess M.part M.X t ω)) = 1 := by
  let Y := obsProcess M.part M.X
  suffices hall : ∀ j : Fin (r + 1), ∀ᵐ ω ∂M.P,
      Y t ω = j → (M.π t ω : Measure 𝒳) (M.part.obsClass j) = 1 from
    (ae_all_iff.mpr hall).mono fun ω hω ↦ hω (Y t ω) rfl
  intro j
  let A : Set Ω := {ω | Y t ω = j}
  let O_j : Set 𝒳 := M.part.obsClass j
  have hO_j : MeasurableSet O_j := M.part.measurableSet_obsClass j
  have hA_ctrl : MeasurableSet[ctrlFiltration Y M.U t] A :=
    measurable_Y_ctrlFiltration Y M.U (le_refl t) (measurableSet_singleton j)
  have hA : MeasurableSet A := M.ctrlFiltration_le t A hA_ctrl
  have hset_eq : ∫ ω in A, (M.π t ω : Measure 𝒳).real O_j ∂M.P = ∫ _ in A, (1 : ℝ) ∂M.P := by
    rw [setIntegral_congr_ae hA
      (((M.isRegular_π t).measureReal_ae_eq_condExp hO_j).mono fun _ h _ ↦ h)]
    simp_rw [show (O_j.indicator fun _ ↦ (1 : ℝ)) ∘ M.X t = A.indicator (fun _ ↦ (1 : ℝ)) from
      funext fun ω ↦ (indicator_obsProcess_eq M.part M.X (1 : ℝ) t j ω).symm]
    rw [setIntegral_condExp (M.ctrlFiltration_le t) ((integrable_const (1 : ℝ)).indicator hA)
      hA_ctrl, setIntegral_indicator hA, inter_self]
  have hm_π : Measurable fun ω ↦ (M.π t ω : Measure 𝒳).real O_j :=
    ((ProbabilityMeasure.measurable_iff_forall_measurableSet_apply.mp
      ((M.isRegular_π t).measurable.mono (M.ctrlFiltration_le t) le_rfl) O_j hO_j)).ennreal_toReal
  have hInt_π : Integrable (fun ω ↦ (M.π t ω : Measure 𝒳).real O_j) M.P :=
    Integrable.of_bound hm_π.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one)
  have hdiff_zero : ∫ ω in A, (1 - (M.π t ω : Measure 𝒳).real O_j) ∂M.P = 0 := by
    rw [integral_sub (integrable_const (1 : ℝ)).integrableOn hInt_π.integrableOn, hset_eq, sub_self]
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun _ ↦ sub_nonneg.mpr (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one))
    ((integrable_const (1 : ℝ)).sub hInt_π).integrableOn).mp hdiff_zero
  refine (ae_restrict_iff' hA).mp (hae_zero.mono fun ω hω ↦ ?_)
  have h0 : 1 - (M.π t ω : Measure 𝒳).real O_j = 0 := hω
  have hof := congrArg ENNReal.ofReal (sub_eq_zero.mp h0).symm
  rwa [ofReal_measureReal (measure_ne_top _ _), ENNReal.ofReal_one] at hof

/-- Reachability of the information space: $\mathbb{P}(I_t \in \mathcal{I}) = 1$ for all $t$. -/
theorem information_state_reachable (t : ℕ) :
    M.P {ω | rawInfoState M.part M.X M.π t ω ∈ rawInfoSpaceSet M.part} = 1 := by
  let S : Set Ω := {ω | rawInfoState M.part M.X M.π t ω ∈ rawInfoSpaceSet M.part}
  have hcompl : M.P Sᶜ = 0 := ae_iff.mp <| (posterior_support_current_class_ae M t).mono
    fun ω hω ↦ ⟨⟨M.X t ω, M.part.mem_obsClass_obsClassMap (M.X t ω)⟩, hω⟩
  exact le_antisymm prob_le_one <| by
    calc (1 : ℝ≥0∞) = M.P (S ∪ Sᶜ) := by rw [union_compl_self, measure_univ]
      _ ≤ M.P S + M.P Sᶜ := measure_union_le S Sᶜ
      _ = M.P S := by rw [hcompl, add_zero]

variable (Z : ZeroMassBranchReference M.part)
/-- Canonical $\mathcal{I}$-valued information-state process $I_t : \Omega \to \mathcal{I}$. -/
noncomputable def infoStateProcess (t : ℕ) (ω : Ω) : InfoSpace M.part := by
  classical
  let k : NonemptyObsClass M.part := NonemptyObsClass.ofPoint M.part (M.X t ω)
  exact if h : (M.π t ω : Measure 𝒳) (M.part.obsClass k.1) = 1
    then InfoSpace.mk' k (M.π t ω) h
    else InfoSpace.mk' k (Z.ref k.1 k.2) (Z.ref_obsClass_eq_one k.1 k.2)
@[simp, grind =] theorem infoStateProcess_obsLabel (t : ℕ) (ω : Ω) :
    (infoStateProcess M Z t ω).obsLabel = NonemptyObsClass.ofPoint M.part (M.X t ω) := by
  classical dsimp only [infoStateProcess]; split_ifs <;> rfl
@[simp, grind =] theorem infoStateProcess_obsIndex (t : ℕ) (ω : Ω) :
    (infoStateProcess M Z t ω).obsIndex = obsProcess M.part M.X t ω := by
  rw [← InfoSpace.val_obsLabel, infoStateProcess_obsLabel]; rfl
theorem infoStateProcess_belief_of_obsClass_eq_one {t : ℕ} {ω : Ω}
    (h : (M.π t ω : Measure 𝒳) (M.part.obsClass (obsProcess M.part M.X t ω)) = 1) :
    (infoStateProcess M Z t ω).belief = M.π t ω := by
  classical dsimp only [infoStateProcess]; split_ifs with h'; exacts [rfl, (h' h).elim]
theorem infoStateProcess_belief_ae_eq (t : ℕ) :
    (fun ω ↦ (infoStateProcess M Z t ω).belief) =ᵐ[M.P] M.π t :=
  (posterior_support_current_class_ae M t).mono fun _ hω ↦
    infoStateProcess_belief_of_obsClass_eq_one M Z hω

/-- `infoStateProcess M Z t` is measurable with respect to $\mathcal{H}_t$. -/
theorem measurable_infoStateProcess_ctrlFiltration (t : ℕ) :
    Measurable[ctrlFiltration (obsProcess M.part M.X) M.U t] (infoStateProcess M Z t) := by
  classical
  let Y := obsProcess M.part M.X
  have hk_m : Measurable[ctrlFiltration Y M.U t]
      (fun ω ↦ NonemptyObsClass.ofPoint M.part (M.X t ω)) :=
    @Measurable.subtype_mk Ω (Fin (r + 1)) (ctrlFiltration Y M.U t) _
      (fun j ↦ (M.part.obsClass j).Nonempty) (Y t) (measurable_Y_ctrlFiltration Y M.U (le_refl t))
      (fun ω ↦ ⟨M.X t ω, M.part.mem_obsClass_obsClassMap (M.X t ω)⟩)
  rw [InfoSpace.measurable_iff]
  refine ⟨by simp_rw [infoStateProcess_obsLabel]; exact hk_m, ?_⟩
  rw [@ProbabilityMeasure.measurable_iff_forall_measurableSet_apply Ω 𝒳 (ctrlFiltration Y M.U t) _]
  intro C hC
  have hm_π : ∀ {B : Set 𝒳}, MeasurableSet B →
      Measurable[ctrlFiltration Y M.U t] (fun ω ↦ (M.π t ω : Measure 𝒳) B) := fun hB ↦
    (@ProbabilityMeasure.measurable_iff_forall_measurableSet_apply Ω 𝒳
      (ctrlFiltration Y M.U t) _ _).mp (M.isRegular_π t).measurable _ hB
  have hsum : (fun ω ↦ ((infoStateProcess M Z t ω).belief : Measure 𝒳) C) = fun ω ↦
      ∑ k : NonemptyObsClass M.part,
        ((fun ω' ↦ NonemptyObsClass.ofPoint M.part (M.X t ω')) ⁻¹' {k}).indicator
          ({ω' : Ω | (M.π t ω' : Measure 𝒳) (M.part.obsClass k.1) = 1}.piecewise
            (fun ω' ↦ (M.π t ω' : Measure 𝒳) C) (fun _ ↦ (Z.ref k.1 k.2 : Measure 𝒳) C)) ω := by
    ext ω; rw [Finset.sum_eq_single (NonemptyObsClass.ofPoint M.part (M.X t ω))]
    · rw [indicator_of_mem (rfl : _ ∈ _ ⁻¹' {_})]
      by_cases h1 : (M.π t ω : Measure 𝒳) (M.part.obsClass (Y t ω)) = 1
      · rw [piecewise_eq_of_mem _ _ _ h1, infoStateProcess_belief_of_obsClass_eq_one M Z h1]
      · rw [piecewise_eq_of_notMem _ _ _ h1]
        dsimp only [infoStateProcess]; split_ifs with h1'; exacts [(h1 h1').elim, rfl]
    · intro k _ hne; exact indicator_of_notMem (Ne.symm hne) _
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hsum]
  exact Finset.measurable_sum (m := ctrlFiltration Y M.U t) Finset.univ fun k _ ↦
    (Measurable.piecewise (m := ctrlFiltration Y M.U t)
      (hm_π (M.part.measurableSet_obsClass k.1) (measurableSet_singleton 1))
      (hm_π hC) measurable_const).indicator (hk_m (measurableSet_singleton k))

theorem measurable_infoStateProcess (t : ℕ) : Measurable (infoStateProcess M Z t) :=
  (measurable_infoStateProcess_ctrlFiltration M Z t).mono (M.ctrlFiltration_le t) le_rfl
end InfoStateProcessAndReachability

section InfoAdmissibleActions
variable {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] {m r : ℕ} {Part : ObservablePartition 𝒳 m r}
/-- Belief-level admissible action set $\mathcal{U}(I) = \{u \in \mathcal{U} :
\mu(\{x \in \mathcal{X} : u \in \mathcal{U}(x)\}) = 1\}$. -/
def infoAdmissibleActions (admissibleActions : 𝒳 → Set 𝒰) (I : InfoSpace Part) : Set 𝒰 :=
  {u : 𝒰 | (I.belief : Measure 𝒳) {x : 𝒳 | u ∈ admissibleActions x} = 1}
@[simp, grind =] theorem mem_infoAdmissibleActions_iff {admissibleActions : 𝒳 → Set 𝒰}
    {I : InfoSpace Part} {u : 𝒰} : u ∈ infoAdmissibleActions admissibleActions I ↔
      (I.belief : Measure 𝒳) {x : 𝒳 | u ∈ admissibleActions x} = 1 := Iff.rfl
/-- Graph $\mathrm{Gr}(\mathcal{U}) = \{(I, u) \in \mathcal{I} \times \mathcal{U} :
u \in \mathcal{U}(I)\}$ of admissible information state–action pairs. -/
def infoActionGraph (admissibleActions : 𝒳 → Set 𝒰) : Set (InfoSpace Part × 𝒰) :=
  {p | p.2 ∈ infoAdmissibleActions admissibleActions p.1}
@[simp, grind =] theorem mem_infoActionGraph_iff {admissibleActions : 𝒳 → Set 𝒰}
    {p : InfoSpace Part × 𝒰} : p ∈ infoActionGraph (Part := Part) admissibleActions ↔
      p.2 ∈ infoAdmissibleActions admissibleActions p.1 := Iff.rfl
@[simp] theorem infoAdmissibleActions_univ (I : InfoSpace Part) :
    infoAdmissibleActions (fun _ : 𝒳 ↦ (Set.univ : Set 𝒰)) I = Set.univ := by ext; simp
@[simp] theorem infoActionGraph_univ :
    (infoActionGraph (Part := Part) (fun _ : 𝒳 ↦ (Set.univ : Set 𝒰))) = Set.univ := by ext; simp
end InfoAdmissibleActions

/-! ### Information-state update operator $\Psi$ and measurability -/

section InfoUpdate
variable {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] {m r : ℕ}
  (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
  (Z : ZeroMassBranchReference Part)
section Pointwise
variable (I : InfoSpace Part) (u : 𝒰) (k : NonemptyObsClass Part)
/-- Information-state update operator $\Psi(I, u, k) = (k, \Phi_k(\mu, u))$. -/
noncomputable def infoUpdate : InfoSpace Part :=
  InfoSpace.mk' k (filterUpdate Part Q Z k.1 k.2 I.belief u)
    (filterUpdate_obsClass_eq_one Part Q Z k.1 k.2 I.belief u)
@[simp, grind =] theorem infoUpdate_obsLabel : (infoUpdate Part Q Z I u k).obsLabel = k := rfl
@[simp, grind =] theorem infoUpdate_obsIndex : (infoUpdate Part Q Z I u k).obsIndex = k.1 := rfl
@[simp, grind =] theorem infoUpdate_belief :
    (infoUpdate Part Q Z I u k).belief = filterUpdate Part Q Z k.1 k.2 I.belief u := rfl
theorem infoUpdate_belief_obsClass_eq_one :
    ((infoUpdate Part Q Z I u k).belief : Measure 𝒳) (Part.obsClass k.1) = 1 :=
  filterUpdate_obsClass_eq_one Part Q Z k.1 k.2 I.belief u
end Pointwise

/-- Joint Borel measurability of $\Psi : \mathcal{I} \times \mathcal{U} \times \mathsf{J} \to
\mathcal{I}$. -/
theorem measurable_infoUpdate :
    Measurable fun p : InfoSpace Part × 𝒰 × NonemptyObsClass Part ↦
      infoUpdate Part Q Z p.1 p.2.1 p.2.2 := by
  rw [InfoSpace.measurable_iff]; refine ⟨measurable_snd.comp measurable_snd, ?_⟩
  rw [ProbabilityMeasure.measurable_iff_forall_measurableSet_apply]; intro C hC
  have hsum : (fun p : InfoSpace Part × 𝒰 × NonemptyObsClass Part ↦
      (filterUpdate Part Q Z p.2.2.1 p.2.2.2 p.1.belief p.2.1 : Measure 𝒳) C) = fun p ↦
      ∑ k : NonemptyObsClass Part,
        ((fun q : InfoSpace Part × 𝒰 × NonemptyObsClass Part ↦ q.2.2) ⁻¹' {k}).indicator
          (fun q ↦ (filterUpdate Part Q Z k.1 k.2 q.1.belief q.2.1 : Measure 𝒳) C) p := by
    ext p; rw [Finset.sum_eq_single p.2.2]
    · simp
    · intro k _ hk; exact indicator_of_notMem (show p.2.2 ≠ k from Ne.symm hk) _
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  simp only [infoUpdate_belief]; rw [hsum]
  have hm_pair : Measurable fun q : InfoSpace Part × 𝒰 × NonemptyObsClass Part ↦
      (q.1.belief, q.2.1) :=
    (show Measurable fun q : InfoSpace Part × 𝒰 × NonemptyObsClass Part ↦ q.1.belief from
      fun _ hs ↦ measurable_fst (InfoSpace.measurable_belief hs)).prodMk
      (measurable_fst.comp measurable_snd)
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  have hm_upd := ProbabilityMeasure.measurable_iff_forall_measurableSet_apply.mp
    (measurable_filterUpdate Part Q Z k.1 k.2) C hC
  exact (show Measurable fun q : InfoSpace Part × 𝒰 × NonemptyObsClass Part ↦
      (filterUpdate Part Q Z k.1 k.2 q.1.belief q.2.1 : Measure 𝒳) C from
    fun _ hs ↦ hm_pair (hm_upd hs)).indicator
    ((measurable_snd.comp measurable_snd) (measurableSet_singleton k))

/-- Borel measurability of the restriction of $\Psi$ to $\mathrm{Gr}(\mathcal{U}) \times
\mathsf{J}$. -/
theorem measurable_infoUpdate_on_graph (admissibleActions : 𝒳 → Set 𝒰) :
    Measurable fun p : infoActionGraph (Part := Part) admissibleActions × NonemptyObsClass Part ↦
      infoUpdate Part Q Z p.1.1.1 p.1.1.2 p.2 :=
  let hm_dom : Measurable
      fun p : infoActionGraph (Part := Part) admissibleActions × NonemptyObsClass Part ↦
        (p.1.1.1, p.1.1.2, p.2) :=
    ((measurable_fst.comp measurable_subtype_coe).comp measurable_fst).prodMk
      (((measurable_snd.comp measurable_subtype_coe).comp measurable_fst).prodMk measurable_snd)
  fun _ hs ↦ hm_dom (measurable_infoUpdate Part Q Z hs)
end InfoUpdate

/-- Sample-path recursion $I_{t+1} = \Psi(I_t, U_t, Y_{t+1})$ holding $\mathbb{P}$-almost surely. -/
theorem infoStateProcess_succ_ae_eq {Ω 𝒳 𝒰 E V : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒰] [MeasurableSpace E] [MeasurableSpace V] {m r : ℕ}
    (M : BasicModelAssumptions Ω 𝒳 𝒰 E V m r) (Z : ZeroMassBranchReference M.part) (t : ℕ) :
    ∀ᵐ ω ∂M.P, infoStateProcess M Z (t + 1) ω =
      infoUpdate M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε) Z
        (infoStateProcess M Z t ω) (M.U t ω)
        (NonemptyObsClass.ofPoint M.part (M.X (t + 1) ω)) := by
  refine ((infoStateProcess_belief_ae_eq M Z t).and
    ((infoStateProcess_belief_ae_eq M Z (t + 1)).and (random_filter_recursion M Z t))).mono
      fun ω ⟨h₀, h₁, hrec⟩ ↦ InfoSpace.ext (by simp) ?_
  dsimp only at h₀ h₁; rw [h₁, infoUpdate_belief, h₀, hrec]; rfl

/-! ### Observation probabilities $\vartheta_k$ and stochastic observation kernel $R$ -/

section InfoObsProbAndKernel
variable {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] {m r : ℕ}
  (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
/-- One-step observation probability $\vartheta_k(I, u) = p_k(\mu, u) = (\mathcal{L}_u\mu)(O_k)$. -/
noncomputable def infoObsProb (I : InfoSpace Part) (u : 𝒰) (k : NonemptyObsClass Part) : ℝ :=
  classProb Part Q I.belief u k.1
theorem infoObsProb_eq_classProb (I : InfoSpace Part) (u : 𝒰) (k : NonemptyObsClass Part) :
    infoObsProb Part Q I u k = classProb Part Q I.belief u k.1 := rfl
theorem infoObsProb_nonneg (I : InfoSpace Part) (u : 𝒰) (k : NonemptyObsClass Part) :
    0 ≤ infoObsProb Part Q I u k := classProb_nonneg Part Q I.belief u k.1
theorem infoObsProb_le_one (I : InfoSpace Part) (u : 𝒰) (k : NonemptyObsClass Part) :
    infoObsProb Part Q I u k ≤ 1 := classProb_le_one Part Q I.belief u k.1
theorem ofReal_infoObsProb_eq_classProbENNReal (I : InfoSpace Part) (u : 𝒰)
    (k : NonemptyObsClass Part) :
    ENNReal.ofReal (infoObsProb Part Q I u k) = classProbENNReal Part Q I.belief u k.1 :=
  ENNReal.ofReal_toReal (measure_ne_top _ _)
theorem measurable_infoObsProb (k : NonemptyObsClass Part) :
    Measurable fun p : InfoSpace Part × 𝒰 ↦ infoObsProb Part Q p.1 p.2 k :=
  let hm_pair : Measurable fun p : InfoSpace Part × 𝒰 ↦ (p.1.belief, p.2) :=
    (show Measurable fun p : InfoSpace Part × 𝒰 ↦ p.1.belief from
      fun _ hs ↦ measurable_fst (InfoSpace.measurable_belief hs)).prodMk measurable_snd
  fun _ hs ↦ hm_pair (measurable_classProb Part Q k.1 hs)

/-- Observation probabilities over $\mathsf{J}$ sum to $1$. -/
theorem sum_infoObsProb_eq_one (I : InfoSpace Part) (u : 𝒰) :
    ∑ k : NonemptyObsClass Part, infoObsProb Part Q I u k = 1 := by
  classical
  let s := Finset.univ.filter fun j : Fin (r + 1) ↦ (Part.obsClass j).Nonempty
  have hsub : ∑ k : NonemptyObsClass Part, infoObsProb Part Q I u k =
      ∑ j ∈ s, classProb Part Q I.belief u j :=
    (Finset.sum_subtype s (fun _ ↦ by simp [s]) (fun j ↦ classProb Part Q I.belief u j)).symm
  rw [hsub, Finset.sum_subset (Finset.subset_univ s) fun j _ hjs ↦
    (classProb_eq_zero_iff Part Q I.belief u j).mpr
      (by simp [not_nonempty_iff_eq_empty.mp (by simpa [s] using hjs)])]
  exact sum_classProb_eq_one Part Q I.belief u

theorem sum_ofReal_infoObsProb_eq_one (I : InfoSpace Part) (u : 𝒰) :
    ∑ k : NonemptyObsClass Part, ENNReal.ofReal (infoObsProb Part Q I u k) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ infoObsProb_nonneg Part Q I u k),
    sum_infoObsProb_eq_one, ENNReal.ofReal_one]

/-- Stochastic observation kernel $R(\{k\} \mid I, u) = \vartheta_k(I, u)$ on $\mathsf{J}$. -/
noncomputable def infoObsKernel : Kernel (InfoSpace Part × 𝒰) (NonemptyObsClass Part) :=
  ⟨fun p ↦ ∑ k : NonemptyObsClass Part,
      ENNReal.ofReal (infoObsProb Part Q p.1 p.2 k) • Measure.dirac k,
    Measure.measurable_of_measurable_coe _ fun S hS ↦ by
      simp_rw [finset_sum_measure_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS]
      exact Finset.measurable_sum Finset.univ fun k _ ↦
        (measurable_infoObsProb Part Q k).ennreal_ofReal.mul measurable_const⟩

theorem infoObsKernel_apply (I : InfoSpace Part) (u : 𝒰) (S : Set (NonemptyObsClass Part)) :
    infoObsKernel Part Q (I, u) S =
      ∑ k : NonemptyObsClass Part, ENNReal.ofReal (infoObsProb Part Q I u k) * S.indicator 1 k := by
  change (∑ k, ENNReal.ofReal (infoObsProb Part Q I u k) • Measure.dirac k) S = _
  rw [finset_sum_measure_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]

@[simp] theorem infoObsKernel_singleton (I : InfoSpace Part) (u : 𝒰) (k : NonemptyObsClass Part) :
    infoObsKernel Part Q (I, u) {k} = ENNReal.ofReal (infoObsProb Part Q I u k) := by
  rw [infoObsKernel_apply, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk]
  · intro hmem; exact (hmem (Finset.mem_univ k)).elim

theorem infoObsKernel_real_singleton (I : InfoSpace Part) (u : 𝒰) (k : NonemptyObsClass Part) :
    (infoObsKernel Part Q (I, u)).real {k} = infoObsProb Part Q I u k := by
  rw [Measure.real, infoObsKernel_singleton,
    ENNReal.toReal_ofReal (infoObsProb_nonneg Part Q I u k)]
/-- `infoObsKernel Part Q` is a Markov kernel on $\mathsf{J}$. -/
instance instIsMarkovKernelInfoObsKernel : IsMarkovKernel (infoObsKernel Part Q) :=
  ⟨fun ⟨I, u⟩ ↦ ⟨by rw [infoObsKernel_apply]; simp [sum_ofReal_infoObsProb_eq_one]⟩⟩
/-- Restriction of the stochastic observation kernel $R$ to $\mathrm{Gr}(\mathcal{U})$. -/
noncomputable def infoObsKernelOnGraph (admissibleActions : 𝒳 → Set 𝒰) :
    Kernel (infoActionGraph (Part := Part) admissibleActions) (NonemptyObsClass Part) :=
  (infoObsKernel Part Q).comap Subtype.val measurable_subtype_coe
/-- `infoObsKernelOnGraph` is a Markov kernel on $\mathsf{J}$ given $\mathrm{Gr}(\mathcal{U})$. -/
instance instIsMarkovKernelInfoObsKernelOnGraph (admissibleActions : 𝒳 → Set 𝒰) :
    IsMarkovKernel (infoObsKernelOnGraph Part Q admissibleActions) :=
  inferInstanceAs (IsMarkovKernel ((infoObsKernel Part Q).comap Subtype.val measurable_subtype_coe))
@[simp] theorem infoObsKernelOnGraph_singleton (admissibleActions : 𝒳 → Set 𝒰)
    (p : infoActionGraph (Part := Part) admissibleActions) (k : NonemptyObsClass Part) :
    infoObsKernelOnGraph Part Q admissibleActions p {k} =
      ENNReal.ofReal (infoObsProb Part Q p.1.1 p.1.2 k) :=
  infoObsKernel_singleton Part Q p.1.1 p.1.2 k
end InfoObsProbAndKernel

/-- Along the controlled process, $\vartheta_k(I_t, U_t) = \mathbb{P}(Y_{t+1} = k \mid
\mathcal{H}_t)$ holds $\mathbb{P}$-almost surely. -/
theorem infoObsProb_ae_eq_condExp {Ω 𝒳 𝒰 E V : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒰] [MeasurableSpace E] [MeasurableSpace V] {m r : ℕ}
    (M : BasicModelAssumptions Ω 𝒳 𝒰 E V m r) (Z : ZeroMassBranchReference M.part) (t : ℕ)
    (k : NonemptyObsClass M.part) :
    (fun ω ↦ infoObsProb M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε)
      (infoStateProcess M Z t ω) (M.U t ω) k) =ᵐ[M.P]
    M.P[{ω | obsProcess M.part M.X (t + 1) ω = k.1}.indicator (fun _ ↦ (1 : ℝ)) |
      ctrlFiltration (obsProcess M.part M.X) M.U t] :=
  Filter.EventuallyEq.trans
    ((infoStateProcess_belief_ae_eq M Z t).mono fun _ hω ↦ by simp only [infoObsProb, hω])
    (condExp_obsProcess_succ_eq_classProb M t k.1).symm

/-! ### Controlled transition kernel $\mathcal{K}$ and zero-mass branch invariance -/

section InfoKernel
variable {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] {m r : ℕ}
  (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
  (Z : ZeroMassBranchReference Part)
/-- Controlled transition kernel $\mathcal{K}(D \mid I, u) = \sum_{k \in \mathsf{J}}
\vartheta_k(I, u)\,\mathbf{1}_D(\Psi(I, u, k))$ on $(\mathcal{I}, \mathcal{B}(\mathcal{I}))$. -/
noncomputable def infoKernel : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part) :=
  ⟨fun p ↦ ∑ k : NonemptyObsClass Part,
      ENNReal.ofReal (infoObsProb Part Q p.1 p.2 k) • Measure.dirac (infoUpdate Part Q Z p.1 p.2 k),
    Measure.measurable_of_measurable_coe _ fun D hD ↦ by
      simp_rw [finset_sum_measure_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hD]
      refine Finset.measurable_sum Finset.univ fun k _ ↦
        (measurable_infoObsProb Part Q k).ennreal_ofReal.mul ?_
      have hm_k : Measurable fun p : InfoSpace Part × 𝒰 ↦ (p.1, p.2, k) :=
        measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
      exact fun _ hs ↦ hm_k (measurable_infoUpdate Part Q Z ((measurable_one.indicator hD) hs))⟩
theorem infoKernel_toMeasure (I : InfoSpace Part) (u : 𝒰) :
    infoKernel Part Q Z (I, u) = ∑ k : NonemptyObsClass Part,
      ENNReal.ofReal (infoObsProb Part Q I u k) • Measure.dirac (infoUpdate Part Q Z I u k) := rfl
theorem infoKernel_apply (I : InfoSpace Part) (u : 𝒰) {D : Set (InfoSpace Part)}
    (hD : MeasurableSet D) :
    infoKernel Part Q Z (I, u) D = ∑ k : NonemptyObsClass Part,
      ENNReal.ofReal (infoObsProb Part Q I u k) * D.indicator 1 (infoUpdate Part Q Z I u k) := by
  rw [infoKernel_toMeasure, finset_sum_measure_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hD]
theorem infoKernel_real_apply (I : InfoSpace Part) (u : 𝒰) {D : Set (InfoSpace Part)}
    (hD : MeasurableSet D) :
    (infoKernel Part Q Z (I, u)).real D = ∑ k : NonemptyObsClass Part,
      infoObsProb Part Q I u k *
        D.indicator (1 : InfoSpace Part → ℝ) (infoUpdate Part Q Z I u k) := by
  rw [Measure.real, infoKernel_apply Part Q Z I u hD,
    ENNReal.toReal_sum (fun k _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
      by_cases hk : infoUpdate Part Q Z I u k ∈ D <;> simp [hk]))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (infoObsProb_nonneg Part Q I u k)]
  by_cases hk : infoUpdate Part Q Z I u k ∈ D <;> simp [hk]
/-- `infoKernel Part Q Z` is a Markov transition kernel on $\mathcal{I}$. -/
instance instIsMarkovKernelInfoKernel : IsMarkovKernel (infoKernel Part Q Z) :=
  ⟨fun ⟨I, u⟩ ↦ ⟨by
    rw [infoKernel_apply Part Q Z I u MeasurableSet.univ]; simp [sum_ofReal_infoObsProb_eq_one]⟩⟩
/-- Restriction of the controlled transition kernel $\mathcal{K}$ to $\mathrm{Gr}(\mathcal{U})$. -/
noncomputable def infoKernelOnGraph (admissibleActions : 𝒳 → Set 𝒰) :
    Kernel (infoActionGraph (Part := Part) admissibleActions) (InfoSpace Part) :=
  (infoKernel Part Q Z).comap Subtype.val measurable_subtype_coe
/-- `infoKernelOnGraph` is a Markov transition kernel on $\mathcal{I}$ given
$\mathrm{Gr}(\mathcal{U})$. -/
instance instIsMarkovKernelInfoKernelOnGraph (admissibleActions : 𝒳 → Set 𝒰) :
    IsMarkovKernel (infoKernelOnGraph Part Q Z admissibleActions) :=
  inferInstanceAs (IsMarkovKernel ((infoKernel Part Q Z).comap Subtype.val measurable_subtype_coe))
theorem infoKernelOnGraph_apply (admissibleActions : 𝒳 → Set 𝒰)
    (p : infoActionGraph (Part := Part) admissibleActions) {D : Set (InfoSpace Part)}
    (hD : MeasurableSet D) :
    infoKernelOnGraph Part Q Z admissibleActions p D = ∑ k : NonemptyObsClass Part,
      ENNReal.ofReal (infoObsProb Part Q p.1.1 p.1.2 k) *
        D.indicator 1 (infoUpdate Part Q Z p.1.1 p.1.2 k) :=
  infoKernel_apply Part Q Z p.1.1 p.1.2 hD
end InfoKernel

section InfoKernelIntegralAndInvariance
variable {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] {m r : ℕ}
section Integral
variable [StandardBorelSpace 𝒳] (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
  [IsMarkovKernel Q] (Z : ZeroMassBranchReference Part) (I : InfoSpace Part) (u : 𝒰)
  (v : InfoSpace Part → ℝ)
theorem integrable_infoKernel : Integrable v (infoKernel Part Q Z (I, u)) := by
  rw [infoKernel_toMeasure]
  exact integrable_finsetSum_measure.mpr fun _ _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
/-- Integral representation $\int_{\mathcal{I}} v(I')\,\mathcal{K}(dI' \mid I, u) =
\sum_{k \in \mathsf{J}} \vartheta_k(I, u)\,v(\Psi(I, u, k))$. -/
theorem integral_infoKernel : ∫ I', v I' ∂infoKernel Part Q Z (I, u) =
    ∑ k : NonemptyObsClass Part, infoObsProb Part Q I u k * v (infoUpdate Part Q Z I u k) := by
  rw [infoKernel_toMeasure, integral_finsetSum_measure
    (fun _ _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (infoObsProb_nonneg Part Q I u k), integral_dirac]
end Integral
variable (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
  (Z₁ Z₂ : ZeroMassBranchReference Part)
/-- Zero-mass branch invariance of the controlled transition kernel $\mathcal{K}$. -/
theorem infoKernel_indep_zeroMassBranchReference : infoKernel Part Q Z₁ = infoKernel Part Q Z₂ := by
  ext ⟨I, u⟩ D hD; rw [infoKernel_apply Part Q Z₁ I u hD, infoKernel_apply Part Q Z₂ I u hD]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h0 : infoObsProb Part Q I u k = 0
  · simp [h0]
  · have hpos := lt_of_le_of_ne (infoObsProb_nonneg Part Q I u k) (Ne.symm h0)
    have hupd : infoUpdate Part Q Z₁ I u k = infoUpdate Part Q Z₂ I u k :=
      InfoSpace.ext rfl (by
        simp only [infoUpdate_belief]
        rw [filterUpdate_of_pos Part Q Z₁ k.1 k.2 hpos, filterUpdate_of_pos Part Q Z₂ k.1 k.2 hpos])
    rw [hupd]
theorem infoKernelOnGraph_indep_zeroMassBranchReference (admissibleActions : 𝒳 → Set 𝒰) :
    infoKernelOnGraph Part Q Z₁ admissibleActions =
      infoKernelOnGraph Part Q Z₂ admissibleActions := by
  simp [infoKernelOnGraph, infoKernel_indep_zeroMassBranchReference Part Q Z₁ Z₂]
end InfoKernelIntegralAndInvariance

/-! ### Information filtration $\mathscr{I}_t$ and controlled Markov property -/

/-- Information-state history tuple $((I_0(\omega), \dots, I_t(\omega)),
(U_0(\omega), \dots, U_{t-1}(\omega)))$ available prior to selecting $U_t$. -/
def infoHistoryTuple {Ω 𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    {Part : ObservablePartition 𝒳 m r} (I_proc : ℕ → Ω → InfoSpace Part) (U : ℕ → Ω → 𝒰)
    (t : ℕ) (ω : Ω) : (Fin (t + 1) → InfoSpace Part) × (Fin t → 𝒰) :=
  (fun s ↦ I_proc s ω, fun s ↦ U s ω)

private theorem comap_pi_fin_eq_biSup {Ω α : Type*} [MeasurableSpace α] (X : ℕ → Ω → α) (n : ℕ) :
    MeasurableSpace.comap (fun ω (s : Fin n) ↦ X s ω) inferInstance =
      ⨆ s < n, MeasurableSpace.comap (X s) inferInstance := by
  change (⨆ s : Fin n, MeasurableSpace.comap (fun f : Fin n → α ↦ f s) inferInstance).comap
      (fun ω (s : Fin n) ↦ X s ω) = _
  rw [MeasurableSpace.comap_iSup]; simp_rw [MeasurableSpace.comap_comp]
  exact le_antisymm (iSup_le fun s : Fin n ↦ le_iSup₂_of_le (s : ℕ) s.isLt le_rfl)
    (iSup₂_le fun s hs ↦ le_iSup_of_le ⟨s, hs⟩ le_rfl)

section InfoFiltrationDefs
variable {Ω 𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] {m r : ℕ}
  {Part : ObservablePartition 𝒳 m r}
/-- Information-state filtration $\mathscr{I}_t = \sigma(I_0, U_0, \dots, U_{t-1}, I_t)$. -/
@[instance_reducible]
def infoFiltration (I_proc : ℕ → Ω → InfoSpace Part) (U : ℕ → Ω → 𝒰) (t : ℕ) :
    MeasurableSpace Ω :=
  MeasurableSpace.comap (infoHistoryTuple I_proc U t) inferInstance
theorem measurable_I_infoFiltration (I_proc : ℕ → Ω → InfoSpace Part) (U : ℕ → Ω → 𝒰) {s t : ℕ}
    (hst : s ≤ t) : Measurable[infoFiltration I_proc U t] (I_proc s) := by
  let idx : Fin (t + 1) := ⟨s, Nat.lt_succ_of_le hst⟩
  change Measurable[infoFiltration I_proc U t]
    (((fun f : Fin (t + 1) → InfoSpace Part ↦ f idx) ∘ Prod.fst) ∘ infoHistoryTuple I_proc U t)
  exact ((measurable_pi_apply idx).comp measurable_fst).comp
    (@Measurable.of_comap_le Ω _ _ _ (infoHistoryTuple I_proc U t) le_rfl)
theorem measurable_U_infoFiltration (I_proc : ℕ → Ω → InfoSpace Part) (U : ℕ → Ω → 𝒰) {s t : ℕ}
    (hst : s < t) : Measurable[infoFiltration I_proc U t] (U s) := by
  let idx : Fin t := ⟨s, hst⟩
  change Measurable[infoFiltration I_proc U t]
    (((fun f : Fin t → 𝒰 ↦ f idx) ∘ Prod.snd) ∘ infoHistoryTuple I_proc U t)
  exact ((measurable_pi_apply idx).comp measurable_snd).comp
    (@Measurable.of_comap_le Ω _ _ _ (infoHistoryTuple I_proc U t) le_rfl)
theorem infoFiltration_eq_iSup (I_proc : ℕ → Ω → InfoSpace Part) (U : ℕ → Ω → 𝒰) (t : ℕ) :
    infoFiltration I_proc U t =
      (⨆ s ≤ t, MeasurableSpace.comap (I_proc s) inferInstance) ⊔
        (⨆ s < t, MeasurableSpace.comap (U s) inferInstance) := by
  change (MeasurableSpace.prod _ _).comap
      (fun ω ↦ (fun s : Fin (t + 1) ↦ I_proc s ω, fun s : Fin t ↦ U s ω)) = _
  rw [MeasurableSpace.comap_prodMk, comap_pi_fin_eq_biSup, comap_pi_fin_eq_biSup]
  simp_rw [Nat.lt_succ_iff]
@[simp] theorem infoFiltration_zero (I_proc : ℕ → Ω → InfoSpace Part) (U : ℕ → Ω → 𝒰) :
    infoFiltration I_proc U 0 = MeasurableSpace.comap (I_proc 0) inferInstance := by
  rw [infoFiltration_eq_iSup]; simp
theorem infoFiltration_mono (I_proc : ℕ → Ω → InfoSpace Part) (U : ℕ → Ω → 𝒰) :
    Monotone (infoFiltration I_proc U) := fun _ _ hab ↦ by
  rw [infoFiltration_eq_iSup, infoFiltration_eq_iSup]
  exact sup_le_sup (biSup_mono fun _ hs ↦ hs.trans hab)
    (biSup_mono fun _ hs ↦ lt_of_lt_of_le hs hab)
end InfoFiltrationDefs

section ControlledMarkov
variable {Ω 𝒳 𝒰 E V : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
  [MeasurableSpace E] [MeasurableSpace V] {m r : ℕ}
  (M : BasicModelAssumptions Ω 𝒳 𝒰 E V m r) (Z : ZeroMassBranchReference M.part) (t : ℕ)

theorem infoFiltration_le_ctrlFiltration :
    infoFiltration (infoStateProcess M Z) M.U t ≤
      ctrlFiltration (obsProcess M.part M.X) M.U t := by
  rw [infoFiltration_eq_iSup]
  exact sup_le (iSup₂_le fun s hs ↦ ((measurable_infoStateProcess_ctrlFiltration M Z s).mono
      (ctrlFiltration_mono _ _ hs) le_rfl).comap_le)
    (iSup₂_le fun s hs ↦ (measurable_U_ctrlFiltration _ _ hs).comap_le)

theorem ctrlFiltration_le_infoFiltration :
    ctrlFiltration (obsProcess M.part M.X) M.U t ≤
      infoFiltration (infoStateProcess M Z) M.U t := by
  rw [ctrlFiltration_eq_iSup]
  refine sup_le (iSup₂_le fun s hs ↦ ?_)
    (iSup₂_le fun s hs ↦ (measurable_U_infoFiltration _ _ hs).comap_le)
  rw [show obsProcess M.part M.X s = InfoSpace.obsIndex ∘ infoStateProcess M Z s from
    funext fun ω ↦ (infoStateProcess_obsIndex M Z s ω).symm]
  exact @Measurable.comap_le Ω _ (infoFiltration (infoStateProcess M Z) M.U t) _ _
    (fun _ hs' ↦ measurable_I_infoFiltration (infoStateProcess M Z) M.U hs
      (InfoSpace.measurable_obsIndex hs'))

/-- Exact coincidence $\mathscr{I}_t = \mathcal{H}_t$ at every stage $t \in \mathbb{N}$. -/
theorem infoFiltration_eq_ctrlFiltration :
    infoFiltration (infoStateProcess M Z) M.U t =
      ctrlFiltration (obsProcess M.part M.X) M.U t :=
  le_antisymm (infoFiltration_le_ctrlFiltration M Z t) (ctrlFiltration_le_infoFiltration M Z t)

/-- Conditional expectation of any bounded Borel function of $I_{t+1}$ given $\mathcal{H}_t$ equals
its integral against $\mathcal{K}(\cdot \mid I_t, U_t)$ $\mathbb{P}$-almost surely. -/
theorem condExp_infoStateProcess_succ_ae_eq_integral_infoKernel
    {v : InfoSpace M.part → ℝ} (hv : Measurable v) (hv_bdd : ∃ B, ∀ I', ‖v I'‖ ≤ B) :
    M.P[v ∘ infoStateProcess M Z (t + 1) | ctrlFiltration (obsProcess M.part M.X) M.U t] =ᵐ[M.P]
      fun ω ↦ ∫ I', v I' ∂infoKernel M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε) Z
        (infoStateProcess M Z t ω, M.U t ω) := by
  set Q := stateKernel M.G M.measurable_G M.ν_η M.ν_ε
  have : IsMarkovKernel Q := inferInstance
  have := M.standardBorel_𝒳
  obtain ⟨B, hB⟩ := hv_bdd
  let f : NonemptyObsClass M.part → Ω → ℝ :=
    fun k ω ↦ v (infoUpdate M.part Q Z (infoStateProcess M Z t ω) (M.U t ω) k)
  let ind : NonemptyObsClass M.part → Ω → ℝ :=
    fun k ω ↦ {ω' | obsProcess M.part M.X (t + 1) ω' = k.1}.indicator (fun _ ↦ (1 : ℝ)) ω
  have hdecomp : v ∘ infoStateProcess M Z (t + 1) =ᵐ[M.P]
      ∑ k ∈ (Finset.univ : Finset (NonemptyObsClass M.part)), fun ω ↦ f k ω * ind k ω := by
    refine (infoStateProcess_succ_ae_eq M Z t).mono fun ω hω ↦ ?_
    rw [Finset.sum_apply]; dsimp only [Function.comp_apply, f, ind]
    rw [hω, Finset.sum_eq_single (NonemptyObsClass.ofPoint M.part (M.X (t + 1) ω))]
    · rw [indicator_of_mem (rfl : obsProcess M.part M.X (t + 1) ω = _), mul_one]
    · intro k _ hk
      have hnot : ω ∉ {ω' | obsProcess M.part M.X (t + 1) ω' = k.1} :=
        fun hy ↦ hk (NonemptyObsClass.ext (Eq.symm hy))
      rw [indicator_of_notMem hnot, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hPair := measurable_sub_prodMk (measurable_infoStateProcess_ctrlFiltration M Z t)
    (M.admissible.nonanticipative t)
  have hf_sm : ∀ k, StronglyMeasurable[ctrlFiltration (obsProcess M.part M.X) M.U t] (f k) :=
    fun k ↦ by
      have hm_arg : Measurable fun p : InfoSpace M.part × 𝒰 ↦ (p.1, p.2, k) :=
        measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
      exact (show Measurable[ctrlFiltration (obsProcess M.part M.X) M.U t] (f k) from
        fun _ hs ↦ hPair (hm_arg (measurable_infoUpdate M.part Q Z (hv hs)))).stronglyMeasurable
  have hm_Y : ∀ k : NonemptyObsClass M.part,
      MeasurableSet {ω' | obsProcess M.part M.X (t + 1) ω' = k.1} := fun k ↦ by
    rw [setOf_obsProcess_eq]; exact M.measurable_X (t + 1) (M.part.measurableSet_obsClass k.1)
  have hprod_int : ∀ k, Integrable (fun ω ↦ f k ω * ind k ω) M.P := fun k ↦
    Integrable.of_bound (((hf_sm k).mono (M.ctrlFiltration_le t)).measurable.mul
      (measurable_const.indicator (hm_Y k))).aestronglyMeasurable (max B 0)
      (ae_of_all _ fun ω ↦ by
        dsimp only [ind]
        by_cases hy : obsProcess M.part M.X (t + 1) ω = k.1
        · rw [indicator_of_mem hy, mul_one]; exact (hB _).trans (le_max_left B 0)
        · rw [indicator_of_notMem (show ω ∉ {ω' | _ = k.1} from hy), mul_zero]; simp)
  have hsum_ce := (condExp_congr_ae hdecomp).trans
    (condExp_finsetSum (fun k _ ↦ hprod_int k) (ctrlFiltration (obsProcess M.part M.X) M.U t))
  have hterm_ce : ∀ k : NonemptyObsClass M.part,
      M.P[fun ω ↦ f k ω * ind k ω | ctrlFiltration (obsProcess M.part M.X) M.U t] =ᵐ[M.P]
        fun ω ↦ infoObsProb M.part Q (infoStateProcess M Z t ω) (M.U t ω) k * f k ω := fun k ↦
    (condExp_mul_of_stronglyMeasurable_left (hf_sm k) (hprod_int k)
      ((integrable_const (1 : ℝ)).indicator (hm_Y k))).trans
      ((infoObsProb_ae_eq_condExp M Z t k).symm.mono fun _ hprob ↦ by
        dsimp only [Pi.mul_apply, ind]; rw [hprob, mul_comm])
  refine hsum_ce.trans ((ae_all_iff.mpr hterm_ce).mono fun ω hω ↦ ?_)
  dsimp only
  rw [Finset.sum_apply, integral_infoKernel M.part Q Z (infoStateProcess M Z t ω) (M.U t ω) v]
  exact Finset.sum_congr rfl fun k _ ↦ hω k

/-- Controlled Markov property with respect to $\mathcal{H}_t$:
$\mathbb{P}(I_{t+1} \in D \mid \mathcal{H}_t) = \mathcal{K}(D \mid I_t, U_t)$ $\mathbb{P}$-a.s. -/
theorem info_controlled_markov_ctrlFiltration {D : Set (InfoSpace M.part)} (hD : MeasurableSet D) :
    M.P[(D.indicator fun _ ↦ (1 : ℝ)) ∘ infoStateProcess M Z (t + 1) |
      ctrlFiltration (obsProcess M.part M.X) M.U t] =ᵐ[M.P]
    fun ω ↦ (infoKernel M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε) Z
      (infoStateProcess M Z t ω, M.U t ω)).real D := by
  have hbdd : ∃ B, ∀ I' : InfoSpace M.part, ‖D.indicator (fun _ ↦ (1 : ℝ)) I'‖ ≤ B :=
    ⟨1, fun I' ↦ by by_cases h : I' ∈ D <;> simp [h]⟩
  refine (condExp_infoStateProcess_succ_ae_eq_integral_infoKernel M Z t
    (measurable_const.indicator hD) hbdd).mono fun _ hω ↦ ?_
  simpa [integral_indicator hD] using hω

/-- Controlled Markov property with respect to $\sigma(\mathscr{I}_t, U_t)$:
$\mathbb{P}(I_{t+1} \in D \mid \mathscr{I}_t, U_t) = \mathcal{K}(D \mid I_t, U_t)$
$\mathbb{P}$-a.s. -/
theorem info_controlled_markov_infoFiltration {D : Set (InfoSpace M.part)} (hD : MeasurableSet D) :
    M.P[(D.indicator fun _ ↦ (1 : ℝ)) ∘ infoStateProcess M Z (t + 1) |
      infoFiltration (infoStateProcess M Z) M.U t ⊔
        MeasurableSpace.comap (M.U t) inferInstance] =ᵐ[M.P]
    fun ω ↦ (infoKernel M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε) Z
      (infoStateProcess M Z t ω, M.U t ω)).real D := by
  set Q := stateKernel M.G M.measurable_G M.ν_η M.ν_ε
  have : IsMarkovKernel Q := inferInstance
  let g : Ω → ℝ := fun ω ↦ (infoKernel M.part Q Z (infoStateProcess M Z t ω, M.U t ω)).real D
  have hm_ker : Measurable fun p : InfoSpace M.part × 𝒰 ↦ (infoKernel M.part Q Z p).real D :=
    ((infoKernel M.part Q Z).measurable_coe hD).ennreal_toReal
  have hI_m : Measurable[infoFiltration (infoStateProcess M Z) M.U t ⊔
      MeasurableSpace.comap (M.U t) inferInstance] (infoStateProcess M Z t) :=
    (measurable_I_infoFiltration (infoStateProcess M Z) M.U (le_refl t)).mono le_sup_left le_rfl
  have hU_m : Measurable[infoFiltration (infoStateProcess M Z) M.U t ⊔
      MeasurableSpace.comap (M.U t) inferInstance] (M.U t) :=
    (@Measurable.of_comap_le Ω 𝒰 (MeasurableSpace.comap (M.U t) inferInstance) _
      (M.U t) le_rfl).mono le_sup_right le_rfl
  have hPair_I := measurable_sub_prodMk hI_m hU_m
  have hle : infoFiltration (infoStateProcess M Z) M.U t ⊔
      MeasurableSpace.comap (M.U t) inferInstance ≤
      ctrlFiltration (obsProcess M.part M.X) M.U t :=
    sup_le (infoFiltration_le_ctrlFiltration M Z t)
      (@Measurable.comap_le Ω _ (ctrlFiltration (obsProcess M.part M.X) M.U t) _ _
        (M.admissible.nonanticipative t))
  have hg_meas : Measurable[infoFiltration (infoStateProcess M Z) M.U t ⊔
      MeasurableSpace.comap (M.U t) inferInstance] g := fun _ hs ↦ hPair_I (hm_ker hs)
  have hg_int : Integrable g M.P :=
    Integrable.of_bound
      ((hg_meas.mono (hle.trans (M.ctrlFiltration_le t)) le_rfl).aestronglyMeasurable) 1
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one)
  refine (condExp_condExp_of_le (μ := M.P)
    (f := (D.indicator fun _ ↦ (1 : ℝ)) ∘ infoStateProcess M Z (t + 1))
    hle (M.ctrlFiltration_le t)).symm.trans
    ((condExp_congr_ae (info_controlled_markov_ctrlFiltration M Z t hD)).trans ?_)
  rw [condExp_of_stronglyMeasurable (hle.trans (M.ctrlFiltration_le t))
    hg_meas.stronglyMeasurable hg_int]
end ControlledMarkov

/-! ### Filtered one-stage cost -/

/-- Information-state filtered one-stage cost $g(I, u) := \int_{\mathcal{X}} c(x, u)\,\mu(dx)$ for
$I = (j, \mu) \in \mathcal{I}$. -/
noncomputable def filteredCost {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    {Part : ObservablePartition 𝒳 m r} (c : 𝒳 × 𝒰 → ℝ) (I : InfoSpace Part) (u : 𝒰) : ℝ :=
  ∫ x, c (x, u) ∂(I.belief : Measure 𝒳)

@[simp, grind =]
theorem filteredCost_apply {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    {Part : ObservablePartition 𝒳 m r} (c : 𝒳 × 𝒰 → ℝ) (I : InfoSpace Part) (u : 𝒰) :
    filteredCost c I u = ∫ x, c (x, u) ∂(I.belief : Measure 𝒳) := rfl

end Papers.arxiv_2608_13825
