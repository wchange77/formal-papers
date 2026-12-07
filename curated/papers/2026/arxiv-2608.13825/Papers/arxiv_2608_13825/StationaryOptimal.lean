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

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import TauCeti.MeasureTheory.Measure.Prokhorov
public import TauCeti.Probability.Kernel.ProbabilityMeasure
public import PaperLib.MeasureTheory.Constructions.UscMaximumSelection
public import Papers.arxiv_2608_13825.DiscountedBellman

/-!
# Weak Continuity and Stationary Deterministic Optimal Policies

This module formalizes weak continuity of the controlled information-state kernel and the
existence of stationary deterministic optimal policies for the discounted information-state MDP
under standard Lean axioms:

- Metrizability of the class-disjoint weak topology on $\mathcal{I}$, weak continuity of
  transition kernels $\mathcal{K}$ globally and on subsets, and the weakly continuous dynamic
  programming model assumptions (Assumption 6).
- Sufficient branch-wise continuity conditions (Proposition 12) globally and on subsets.
- Primitive kernel and null-frontier continuity conditions (Assumption 8) and the full
  Portmanteau/Prokhorov derivation of weak continuity of the predictive operator
  $\mathcal{L}_u$, observation probabilities $\vartheta_k$, normalized filter updates
  $\Phi_k$, and information kernel $\mathcal{K}$ (Appendix C).
- Preservation of bounded lower semicontinuity under weakly continuous kernels and the Bellman
  infimum, uniqueness of the bounded fixed point $V^*$ on the closed subspace of lower
  semicontinuous functions, and existence of a Borel measurable stationary deterministic optimal
  policy $f^* : \mathcal{I} \to \mathcal{U}$ attaining $J_{f^*}(I) = V^*(I)$ (Theorem 7).

## Main declarations

* `Papers.arxiv_2608_13825.IsWeaklyContinuousInfoKernel`,
  `Papers.arxiv_2608_13825.IsWeaklyContinuousInfoKernelOn`,
  `Papers.arxiv_2608_13825.WeaklyContinuousDPModel`: weak continuity of $\mathcal{K}$ and
  Assumption 6.
* `Papers.arxiv_2608_13825.isWeaklyContinuousInfoKernel_of_branchConditions`,
  `Papers.arxiv_2608_13825.isWeaklyContinuousInfoKernelOn_of_branchConditions`: Proposition 12
  sufficient conditions globally and on subsets.
* `Papers.arxiv_2608_13825.HasUniformBranchLowerBound`,
  `Papers.arxiv_2608_13825.PrimitiveContinuityConditionsOn`,
  `Papers.arxiv_2608_13825.PrimitiveContinuityConditions`,
  `Papers.arxiv_2608_13825.continuous_predictiveOp_of_weaklyContinuous_kernel`,
  `Papers.arxiv_2608_13825.continuousOn_infoObsProb_of_null_frontier`,
  `Papers.arxiv_2608_13825.continuousOn_filterUpdate_of_null_frontier`,
  `Papers.arxiv_2608_13825.isWeaklyContinuousInfoKernelOn_of_primitiveContinuity`,
  `Papers.arxiv_2608_13825.isWeaklyContinuousInfoKernel_of_primitiveContinuity`,
  `Papers.arxiv_2608_13825.hasUniformBranchLowerBound_of_isCompact`:
  primitive continuity conditions (Assumption 8) and Portmanteau weak-continuity theorems
  (Appendix C).
* `Papers.arxiv_2608_13825.lowerSemicontinuous_integral_infoKernel`,
  `Papers.arxiv_2608_13825.lowerSemicontinuous_rawBellmanOp`,
  `Papers.arxiv_2608_13825.lowerSemicontinuous_optimalDiscountedValue`,
  `Papers.arxiv_2608_13825.exists_stationaryDeterministicPolicy_optimal`,
  `Papers.arxiv_2608_13825.exists_stationaryDeterministicPolicy_optimal_filteredCost`:
  Portmanteau LSC preservation, closed LSC Bellman fixed point, and Theorem 7.

## Source correspondence

* Section 6.6 (, Assumption 6
  , Proposition 12 ,
  Theorem 7 ) and Appendix C
  (, Assumption 8 ,
  `arXiv:2608.13825v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_13825

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ProbabilityTheory Topology
universe u

/-! ### Metrizability of $\mathcal{I}$, weak continuity of $\mathcal{K}$, and Assumption 6 -/

/-- On a Polish Borel state space $\mathcal{X}$, the class-disjoint weak topology on
$\mathcal{I}$ is metrizable. -/
instance instMetrizableSpaceInfoSpace {𝒳 : Type*} [TopologicalSpace 𝒳] [PolishSpace 𝒳]
    [MeasurableSpace 𝒳] [BorelSpace 𝒳] {m r : ℕ} (Part : ObservablePartition 𝒳 m r) :
    TopologicalSpace.MetrizableSpace (InfoSpace Part) :=
  Topology.IsEmbedding.metrizableSpace ⟨⟨rfl⟩, Subtype.coe_injective⟩

/-- On a Polish Borel state space $\mathcal{X}$, the class-disjoint weak topology on
$\mathcal{I}$ is second-countable. -/
instance instSecondCountableTopologyInfoSpace {𝒳 : Type*} [TopologicalSpace 𝒳] [PolishSpace 𝒳]
    [MeasurableSpace 𝒳] [BorelSpace 𝒳] {m r : ℕ} (Part : ObservablePartition 𝒳 m r) :
    SecondCountableTopology (InfoSpace Part) :=
  Topology.IsInducing.secondCountableTopology ⟨rfl⟩

/-- Weak (Feller) continuity of an information-state transition kernel
$\mathcal{K} : \mathcal{I} \times \mathcal{U} \to \mathcal{P}(\mathcal{I})$: for every bounded
continuous $v \in C_b(\mathcal{I})$, $(I, u) \mapsto \int_{\mathcal{I}} v(I')\,\mathcal{K}(dI'
\mid I, u)$ is continuous on $\mathcal{I} \times \mathcal{U}$. -/
def IsWeaklyContinuousInfoKernel {𝒳 𝒰 : Type*} [TopologicalSpace 𝒳] [MeasurableSpace 𝒳]
    [OpensMeasurableSpace 𝒳] [TopologicalSpace 𝒰] [MeasurableSpace 𝒰] {m r : ℕ}
    {Part : ObservablePartition 𝒳 m r}
    (K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)) : Prop :=
  ∀ v : BoundedContinuousFunction (InfoSpace Part) ℝ,
    Continuous fun p : InfoSpace Part × 𝒰 ↦ ∫ I', v I' ∂K p

/-- Subset-restricted weak continuity of an information-state transition kernel $\mathcal{K}$ on
$S \subseteq \mathcal{I} \times \mathcal{U}$. -/
def IsWeaklyContinuousInfoKernelOn {𝒳 𝒰 : Type*} [TopologicalSpace 𝒳] [MeasurableSpace 𝒳]
    [OpensMeasurableSpace 𝒳] [TopologicalSpace 𝒰] [MeasurableSpace 𝒰] {m r : ℕ}
    {Part : ObservablePartition 𝒳 m r}
    (K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part))
    (S : Set (InfoSpace Part × 𝒰)) : Prop :=
  ∀ v : BoundedContinuousFunction (InfoSpace Part) ℝ,
    ContinuousOn (fun p : InfoSpace Part × 𝒰 ↦ ∫ I', v I' ∂K p) S

theorem isWeaklyContinuousInfoKernel_iff_on_univ {𝒳 𝒰 : Type*} [TopologicalSpace 𝒳]
    [MeasurableSpace 𝒳] [OpensMeasurableSpace 𝒳] [TopologicalSpace 𝒰] [MeasurableSpace 𝒰]
    {m r : ℕ} {Part : ObservablePartition 𝒳 m r}
    {K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)} :
    IsWeaklyContinuousInfoKernel K ↔ IsWeaklyContinuousInfoKernelOn K Set.univ := by
  simp only [IsWeaklyContinuousInfoKernel, IsWeaklyContinuousInfoKernelOn, continuousOn_univ]

theorem IsWeaklyContinuousInfoKernel.isWeaklyContinuousInfoKernelOn {𝒳 𝒰 : Type*}
    [TopologicalSpace 𝒳] [MeasurableSpace 𝒳] [OpensMeasurableSpace 𝒳] [TopologicalSpace 𝒰]
    [MeasurableSpace 𝒰] {m r : ℕ} {Part : ObservablePartition 𝒳 m r}
    {K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)}
    (hK : IsWeaklyContinuousInfoKernel K) (S : Set (InfoSpace Part × 𝒰)) :
    IsWeaklyContinuousInfoKernelOn K S :=
  fun v ↦ (hK v).continuousOn

/-- A weakly continuous Markov kernel on $\mathcal{I}$ defines a continuous map into
$\mathcal{P}(\mathcal{I})$ equipped with the topology of weak convergence. -/
theorem IsWeaklyContinuousInfoKernel.continuous_probabilityMeasure {𝒳 𝒰 : Type*}
    [TopologicalSpace 𝒳] [PolishSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳]
    [TopologicalSpace 𝒰] [MeasurableSpace 𝒰] {m r : ℕ} {Part : ObservablePartition 𝒳 m r}
    {K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)} [IsMarkovKernel K]
    (hK : IsWeaklyContinuousInfoKernel K) :
    Continuous fun p : InfoSpace Part × 𝒰 ↦ Kernel.probabilityMeasure K p := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro v
  simpa only [Kernel.probabilityMeasure_toMeasure] using (hK v).continuousAt.tendsto

/-- A Markov kernel on $\mathcal{I}$ that is weakly continuous on $S \subseteq \mathcal{I} \times
\mathcal{U}$ defines a continuous map on $S$ into $\mathcal{P}(\mathcal{I})$. -/
theorem IsWeaklyContinuousInfoKernelOn.continuousOn_probabilityMeasure {𝒳 𝒰 : Type*}
    [TopologicalSpace 𝒳] [PolishSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳]
    [TopologicalSpace 𝒰] [MeasurableSpace 𝒰] {m r : ℕ} {Part : ObservablePartition 𝒳 m r}
    {K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)} [IsMarkovKernel K]
    {S : Set (InfoSpace Part × 𝒰)} (hK : IsWeaklyContinuousInfoKernelOn K S) :
    ContinuousOn (fun p : InfoSpace Part × 𝒰 ↦ Kernel.probabilityMeasure K p) S := by
  intro p hp
  rw [ContinuousWithinAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro v
  simpa only [Kernel.probabilityMeasure_toMeasure] using (hK v p hp).tendsto

/-- Weakly continuous discounted dynamic-programming model: compact action space $\mathcal{U}$,
jointly lower semicontinuous one-stage cost $g : \mathcal{I} \times \mathcal{U} \to \mathbb{R}$,
and weakly continuous information-state transition kernel $\mathcal{K}$. -/
structure WeaklyContinuousDPModel {𝒳 𝒰 : Type*} [TopologicalSpace 𝒳] [MeasurableSpace 𝒳]
    [OpensMeasurableSpace 𝒳] [TopologicalSpace 𝒰] [MeasurableSpace 𝒰] {m r : ℕ}
    (Part : ObservablePartition 𝒳 m r)
    (g : InfoSpace Part → 𝒰 → ℝ)
    (K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)) [IsMarkovKernel K] : Prop where
  /-- Compactness of the action space $\mathcal{U}$. -/
  compact_𝒰 : CompactSpace 𝒰
  /-- Joint lower semicontinuity of the one-stage cost $g$ on $\mathcal{I} \times \mathcal{U}$. -/
  lowerSemicontinuous_g : LowerSemicontinuous (Function.uncurry g)
  /-- Weak continuity of the information-state transition kernel $\mathcal{K}$. -/
  weaklyContinuous_K : IsWeaklyContinuousInfoKernel K

/-! ### Proposition 12: Sufficient branch-wise conditions for weak continuity of $\mathcal{K}$ -/

private lemma tendsto_sum_finset {α ι : Type*} {l : Filter α} {s : Finset ι} {f : ι → α → ℝ}
    {g : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

section SufficientWeakContinuity

variable {𝒳 𝒰 : Type*} [TopologicalSpace 𝒳] [MeasurableSpace 𝒳]
  [OpensMeasurableSpace 𝒳] [TopologicalSpace 𝒰] [MeasurableSpace 𝒰] {m r : ℕ}
  {Part : ObservablePartition 𝒳 m r} {Q : Kernel (𝒳 × 𝒰) 𝒳} [IsMarkovKernel Q]
  {Z : ZeroMassBranchReference Part}

private lemma continuousWithinAt_infoUpdate_of_continuousWithinAt_filterUpdate
    {k : NonemptyObsClass Part} {S : Set (InfoSpace Part × 𝒰)} {p : InfoSpace Part × 𝒰}
    (hfilt : ContinuousWithinAt
      (fun q : InfoSpace Part × 𝒰 ↦ filterUpdate Part Q Z k.1 k.2 q.1.belief q.2) S p) :
    ContinuousWithinAt (fun q : InfoSpace Part × 𝒰 ↦ infoUpdate Part Q Z q.1 q.2 k) S p :=
  tendsto_infoSpace_iff.mpr ⟨Filter.Eventually.of_forall fun _ ↦ rfl, hfilt⟩

private lemma tendsto_zero_branchTerm_within {k : NonemptyObsClass Part}
    {S : Set (InfoSpace Part × 𝒰)} {p : InfoSpace Part × 𝒰}
    (hprob0 : infoObsProb Part Q p.1 p.2 k = 0)
    (htend : Tendsto (fun q : InfoSpace Part × 𝒰 ↦ infoObsProb Part Q q.1 q.2 k) (𝓝[S] p) (𝓝 0))
    (v : BoundedContinuousFunction (InfoSpace Part) ℝ) :
    Tendsto (fun q : InfoSpace Part × 𝒰 ↦
        infoObsProb Part Q q.1 q.2 k * v (infoUpdate Part Q Z q.1 q.2 k))
      (𝓝[S] p) (𝓝 (infoObsProb Part Q p.1 p.2 k * v (infoUpdate Part Q Z p.1 p.2 k))) := by
  rw [hprob0, zero_mul]
  refine squeeze_zero_norm (fun q ↦ ?_) (by simpa using htend.mul_const ‖v‖)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (infoObsProb_nonneg Part Q q.1 q.2 k)]
  exact mul_le_mul_of_nonneg_left
    (by rw [← Real.norm_eq_abs]; exact v.norm_coe_le_norm _)
    (infoObsProb_nonneg Part Q q.1 q.2 k)

variable [StandardBorelSpace 𝒳]

/-- Branch-wise continuity of the observation probabilities $\vartheta_k$ on $S \subseteq
\mathcal{I} \times \mathcal{U}$ and weak continuity of the normalized filter updates $\Phi_k$ on
$S \cap \{\vartheta_k > 0\}$ imply weak continuity of `infoKernel Part Q Z` on $S$. -/
theorem isWeaklyContinuousInfoKernelOn_of_branchConditions
    {S : Set (InfoSpace Part × 𝒰)}
    (hi : ∀ k : NonemptyObsClass Part,
      ContinuousOn (fun p : InfoSpace Part × 𝒰 ↦ infoObsProb Part Q p.1 p.2 k) S)
    (hii : ∀ k : NonemptyObsClass Part,
      ContinuousOn (fun p : InfoSpace Part × 𝒰 ↦ filterUpdate Part Q Z k.1 k.2 p.1.belief p.2)
        (S ∩ {p | 0 < infoObsProb Part Q p.1 p.2 k})) :
    IsWeaklyContinuousInfoKernelOn (infoKernel Part Q Z) S := by
  intro v p hp
  simp_rw [integral_infoKernel Part Q Z]
  refine tendsto_sum_finset fun k _ ↦ ?_
  rcases eq_or_lt_of_le (infoObsProb_nonneg Part Q p.1 p.2 k) with h0 | hpos
  · exact tendsto_zero_branchTerm_within h0.symm (by simpa [← h0] using (hi k p hp).tendsto) v
  · have hpos_nhds : {q : InfoSpace Part × 𝒰 | 0 < infoObsProb Part Q q.1 q.2 k} ∈ 𝓝[S] p :=
      (hi k p hp).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hpos)
    have hfilt_p : ContinuousWithinAt
        (fun q : InfoSpace Part × 𝒰 ↦ filterUpdate Part Q Z k.1 k.2 q.1.belief q.2) S p :=
      (continuousWithinAt_inter' hpos_nhds).mp (hii k p ⟨hp, hpos⟩)
    exact (hi k p hp).mul
      (v.continuous.continuousAt.comp_continuousWithinAt
        (continuousWithinAt_infoUpdate_of_continuousWithinAt_filterUpdate hfilt_p))

/-- If for every $k \in \mathsf{J}$, $\vartheta_k$ is continuous on $\mathcal{I} \times
\mathcal{U}$ and $\Phi_k$ is weakly continuous on $\{\vartheta_k > 0\}$, then
`infoKernel Part Q Z` is weakly continuous on $\mathcal{I} \times \mathcal{U}$. -/
theorem isWeaklyContinuousInfoKernel_of_branchConditions
    (hi : ∀ k : NonemptyObsClass Part,
      Continuous fun p : InfoSpace Part × 𝒰 ↦ infoObsProb Part Q p.1 p.2 k)
    (hii : ∀ k : NonemptyObsClass Part,
      ContinuousOn (fun p : InfoSpace Part × 𝒰 ↦ filterUpdate Part Q Z k.1 k.2 p.1.belief p.2)
        {p | 0 < infoObsProb Part Q p.1 p.2 k}) :
    IsWeaklyContinuousInfoKernel (infoKernel Part Q Z) :=
  isWeaklyContinuousInfoKernel_iff_on_univ.mpr <|
    isWeaklyContinuousInfoKernelOn_of_branchConditions (S := Set.univ)
      (fun k ↦ (hi k).continuousOn)
      (fun k ↦ by simpa [Set.univ_inter] using hii k)

end SufficientWeakContinuity

/-! ### Assumption 8 and Appendix C Portmanteau weak-continuity proofs -/

/-- Uniform positive lower bound $\underline{p}_k(\mathcal{R}) > 0$ on the predictive class
probability $p_k(\mu, u)$ over a retained subset $\mathcal{R} \subseteq \mathcal{I} \times
\mathcal{U}$. -/
def HasUniformBranchLowerBound {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
    {m r : ℕ} (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (k : NonemptyObsClass Part) (R_sub : Set (InfoSpace Part × 𝒰)) : Prop :=
  ∃ p_low : ℝ, 0 < p_low ∧ ∀ p ∈ R_sub, p_low ≤ classProb Part Q p.1.belief p.2 k.1

/-- Primitive continuity conditions `(C1)` and `(C2)` on a subset
$S \subseteq \mathcal{I} \times \mathcal{U}$: weak continuity of the state kernel
$Q(\cdot \mid x, u)$ and nullity of class boundaries $\partial O_k$ under predictive laws
generated from $S$. -/
structure PrimitiveContinuityConditionsOn {𝒳 𝒰 : Type*} [TopologicalSpace 𝒳]
    [MeasurableSpace 𝒳] [OpensMeasurableSpace 𝒳] [TopologicalSpace 𝒰] [MeasurableSpace 𝒰]
    {m r : ℕ} (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (S : Set (InfoSpace Part × 𝒰)) : Prop where
  /-- Weak continuity of the controlled state kernel $(x, u) \mapsto Q(\cdot \mid x, u)$. -/
  weaklyContinuous_Q : Continuous fun p : 𝒳 × 𝒰 ↦ Kernel.probabilityMeasure Q p
  /-- Nullity of every observable class boundary $\partial O_k$ under predictive laws generated
  from $S$. -/
  null_frontier : ∀ p ∈ S, ∀ k : NonemptyObsClass Part,
    (predictiveOp Q p.2 p.1.belief : Measure 𝒳) (frontier (Part.obsClass k.1)) = 0

/-- Global primitive continuity conditions `(C1)` and `(C2)` on all of
$\mathcal{I} \times \mathcal{U}$. -/
abbrev PrimitiveContinuityConditions {𝒳 𝒰 : Type*} [TopologicalSpace 𝒳] [MeasurableSpace 𝒳]
    [OpensMeasurableSpace 𝒳] [TopologicalSpace 𝒰] [MeasurableSpace 𝒰] {m r : ℕ}
    (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q] : Prop :=
  PrimitiveContinuityConditionsOn Part Q Set.univ

section PortmanteauAndAppendixC

private lemma integral_le_liminf_integral_of_lowerSemicontinuous {Ω : Type*} [MeasurableSpace Ω]
    [TopologicalSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {μs : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (μs n)]
    {f : Ω → ℝ} (hf_lsc : LowerSemicontinuous f) (hf_nn : ∀ x, 0 ≤ f x)
    {B : ℝ} (hf_le : ∀ x, f x ≤ B)
    (h_opens : ∀ G, IsOpen G → μ G ≤ atTop.liminf (fun n ↦ μs n G)) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ atTop.liminf (fun n ↦ ENNReal.ofReal (∫ x, f x ∂(μs n))) := by
  have hf_meas : Measurable f := hf_lsc.measurable
  have hInt : ∀ ρ : Measure Ω, IsProbabilityMeasure ρ → Integrable f ρ := fun ρ _ ↦
    Integrable.of_bound hf_meas.aestronglyMeasurable (max B 0) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hf_nn x)]; exact (hf_le x).trans (le_max_left B 0))
  rw [ofReal_integral_eq_lintegral_ofReal (hInt μ inferInstance) (ae_of_all _ hf_nn)]
  simp_rw [fun n ↦ ofReal_integral_eq_lintegral_ofReal
      (hInt (μs n) inferInstance) (ae_of_all _ hf_nn),
    lintegral_eq_lintegral_meas_lt _ (ae_of_all _ hf_nn) hf_meas.aemeasurable]
  calc ∫⁻ t : ℝ in Set.Ioi 0, μ {x | t < f x}
      ≤ ∫⁻ t : ℝ in Set.Ioi 0, atTop.liminf (fun n ↦ μs n {x | t < f x}) :=
        lintegral_mono fun t ↦ h_opens _ (hf_lsc.isOpen_preimage t)
    _ ≤ atTop.liminf (fun n ↦ ∫⁻ t : ℝ in Set.Ioi 0, μs n {x | t < f x}) :=
        lintegral_liminf_le fun _ ↦ Antitone.measurable fun _ _ hst ↦
          measure_mono fun _ hx ↦ lt_of_le_of_lt hst hx

private lemma lowerSemicontinuous_indicator_isOpen {Ω : Type*} [TopologicalSpace Ω]
    {G : Set Ω} (hG : IsOpen G) {ψ : Ω → ℝ} (hψ_cont : Continuous ψ) (hψ_nn : ∀ x, 0 ≤ ψ x) :
    LowerSemicontinuous (G.indicator ψ) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro t
  by_cases ht : t < 0
  · have huniv : G.indicator ψ ⁻¹' Set.Ioi t = Set.univ := by
      ext x
      simp only [mem_preimage, mem_Ioi, mem_univ, iff_true]
      by_cases hx : x ∈ G
      · rw [indicator_of_mem hx]; exact ht.trans_le (hψ_nn x)
      · rw [indicator_of_notMem hx]; exact ht
    rw [huniv]
    exact isOpen_univ
  · push Not at ht
    have heq : G.indicator ψ ⁻¹' Set.Ioi t = G ∩ {x | t < ψ x} := by
      ext x
      simp only [mem_preimage, mem_Ioi, mem_inter_iff, mem_ofPred_eq]
      by_cases hx : x ∈ G
      · simp [hx]
      · simp [hx, ht]
    rw [heq]
    exact hG.inter (isOpen_lt continuous_const hψ_cont)

private lemma lowerSemicontinuous_sub_indicator_isClosed {Ω : Type*} [TopologicalSpace Ω]
    {F : Set Ω} (hF : IsClosed F) {ψ : Ω → ℝ} (hψ_cont : Continuous ψ)
    (hψ_nn : ∀ x, 0 ≤ ψ x) (C : ℝ) :
    LowerSemicontinuous fun x ↦ C - F.indicator ψ x := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro t
  by_cases ht : C ≤ t
  · have hemp : (fun x ↦ C - F.indicator ψ x) ⁻¹' Set.Ioi t = ∅ := by
      ext x
      simp only [mem_preimage, mem_Ioi, mem_empty_iff_false, iff_false, not_lt]
      by_cases hx : x ∈ F
      · rw [indicator_of_mem hx]; linarith [hψ_nn x]
      · rw [indicator_of_notMem hx]; linarith
    rw [hemp]
    exact isOpen_empty
  · push Not at ht
    have heq : (fun x ↦ C - F.indicator ψ x) ⁻¹' Set.Ioi t = Fᶜ ∪ {x | ψ x < C - t} := by
      ext x
      simp only [mem_preimage, mem_Ioi, mem_union, mem_compl_iff, mem_ofPred_eq]
      by_cases hx : x ∈ F
      · simp only [hx, indicator_of_mem, not_true_eq_false, false_or]
        constructor <;> intro h <;> linarith
      · simp [hx, ht]
    rw [heq]
    exact hF.isOpen_compl.union (isOpen_lt hψ_cont continuous_const)

private lemma tendsto_probabilityMeasure_apply_of_null_frontier {𝒳 : Type*} [TopologicalSpace 𝒳]
    [PolishSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳] {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure 𝒳} {μ : ProbabilityMeasure 𝒳}
    (hμ : Tendsto μs l (𝓝 μ)) {E : Set 𝒳} (hfront : (μ : Measure 𝒳) (frontier E) = 0) :
    Tendsto (fun i ↦ (μs i : Measure 𝒳) E) l (𝓝 ((μ : Measure 𝒳) E)) := by
  let _ : MetricSpace 𝒳 := TopologicalSpace.completelyMetrizableMetric 𝒳
  exact ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ hfront

private lemma tendsto_setIntegral_of_tendsto_probabilityMeasure_of_null_frontier {𝒳 : Type*}
    [TopologicalSpace 𝒳] [PolishSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳]
    {νs : ℕ → ProbabilityMeasure 𝒳} {ν : ProbabilityMeasure 𝒳}
    (hν : Tendsto νs atTop (𝓝 ν)) {O : Set 𝒳} (hO : MeasurableSet O)
    (hfront : (ν : Measure 𝒳) (frontier O) = 0) (φ : BoundedContinuousFunction 𝒳 ℝ) :
    Tendsto (fun n ↦ ∫ x in O, φ x ∂(νs n : Measure 𝒳)) atTop
      (𝓝 (∫ x in O, φ x ∂(ν : Measure 𝒳))) := by
  let _ : MetricSpace 𝒳 := TopologicalSpace.completelyMetrizableMetric 𝒳
  have hO_real : Tendsto (fun n ↦ (νs n : Measure 𝒳).real O) atTop
      (𝓝 ((ν : Measure 𝒳).real O)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_probabilityMeasure_apply_of_null_frontier hν hfront)
  have h_opens : ∀ G : Set 𝒳, IsOpen G →
      (ν : Measure 𝒳) G ≤ atTop.liminf (fun n ↦ (νs n : Measure 𝒳) G) :=
    le_liminf_measure_open_of_forall_tendsto_measure fun {E} _ hE_front ↦
      tendsto_probabilityMeasure_apply_of_null_frontier hν hE_front
  let C : ℝ := ‖φ‖
  let ψ : 𝒳 → ℝ := fun x ↦ φ x + C
  have hψ_cont : Continuous ψ := φ.continuous.add continuous_const
  have hψ_nn : ∀ x, 0 ≤ ψ x := fun x ↦ by
    have h1 : ‖φ x‖ ≤ ‖φ‖ := φ.norm_coe_le_norm x
    rw [Real.norm_eq_abs, abs_le] at h1
    dsimp only [ψ, C]; linarith [h1.1]
  have hψ_le : ∀ x, ψ x ≤ 2 * C := fun x ↦ by
    have h1 : ‖φ x‖ ≤ ‖φ‖ := φ.norm_coe_le_norm x
    rw [Real.norm_eq_abs, abs_le] at h1
    dsimp only [ψ, C]; linarith [h1.2]
  have hψ_int : ∀ μ : Measure 𝒳, IsProbabilityMeasure μ →
      ∫ x in O, ψ x ∂μ = ∫ x in O, φ x ∂μ + C * μ.real O := fun μ _ ↦ by
    dsimp only [ψ]
    rw [integral_add (φ.integrable μ).integrableOn (integrable_const C).integrableOn,
      setIntegral_const, smul_eq_mul, mul_comm]
  have hInd_int : ∀ {S : Set 𝒳} (hS : MeasurableSet S) (μ : Measure 𝒳) [IsProbabilityMeasure μ],
      Integrable (S.indicator ψ) μ := fun {S} hS μ _ ↦
    Integrable.of_bound (hψ_cont.measurable.indicator hS).aestronglyMeasurable (2 * C)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (indicator_nonneg (fun y _ ↦ hψ_nn y) x)]
        exact indicator_le' (fun y _ ↦ hψ_le y) (fun _ _ ↦ by positivity) x)
  let g_in : 𝒳 → ℝ := (interior O).indicator ψ
  let g_out : 𝒳 → ℝ := (closure O).indicator ψ
  have hg_in_le_O : ∀ μ : Measure 𝒳, IsProbabilityMeasure μ →
      ∫ x, g_in x ∂μ ≤ ∫ x in O, ψ x ∂μ := fun μ _ ↦ by
    rw [← integral_indicator hO]
    exact integral_mono (hInd_int measurableSet_interior μ) (hInd_int hO μ)
      fun x ↦ indicator_le_indicator_of_subset interior_subset hψ_nn x
  have hO_le_g_out : ∀ μ : Measure 𝒳, IsProbabilityMeasure μ →
      ∫ x in O, ψ x ∂μ ≤ ∫ x, g_out x ∂μ := fun μ _ ↦ by
    rw [← integral_indicator hO]
    exact integral_mono (hInd_int hO μ) (hInd_int measurableSet_closure μ)
      fun x ↦ indicator_le_indicator_of_subset subset_closure hψ_nn x
  have hg_ae : g_in =ᵐ[(ν : Measure 𝒳)] g_out := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hfront
    change ¬ (g_in x = g_out x) at hx
    have hcl : x ∈ closure O := by
      by_contra hnc
      have hni : x ∉ interior O := fun hi ↦ hnc (subset_closure (interior_subset hi))
      simp [g_in, g_out, hnc, hni] at hx
    have hni : x ∉ interior O := fun hi ↦ by
      simp [g_in, g_out, hi, subset_closure (interior_subset hi)] at hx
    exact ⟨hcl, hni⟩
  have h_eq_in_out : ∫ x, g_in x ∂(ν : Measure 𝒳) = ∫ x, g_out x ∂(ν : Measure 𝒳) :=
    integral_congr_ae hg_ae
  have h_eq_O : ∫ x in O, ψ x ∂(ν : Measure 𝒳) = ∫ x, g_in x ∂(ν : Measure 𝒳) :=
    le_antisymm ((hO_le_g_out _ inferInstance).trans_eq h_eq_in_out.symm)
      (hg_in_le_O _ inferInstance)
  have h_low : ENNReal.ofReal (∫ x in O, ψ x ∂(ν : Measure 𝒳)) ≤
      atTop.liminf (fun n ↦ ENNReal.ofReal (∫ x in O, ψ x ∂(νs n : Measure 𝒳))) := by
    rw [h_eq_O]
    exact (integral_le_liminf_integral_of_lowerSemicontinuous
      (lowerSemicontinuous_indicator_isOpen isOpen_interior hψ_cont hψ_nn)
      (fun x ↦ indicator_nonneg (fun y _ ↦ hψ_nn y) x)
      (fun x ↦ indicator_le' (fun y _ ↦ hψ_le y) (fun _ _ ↦ by positivity) x)
      h_opens).trans (liminf_le_liminf (Filter.Eventually.of_forall fun n ↦
        ENNReal.ofReal_le_ofReal (hg_in_le_O (νs n : Measure 𝒳) inferInstance)))
  have h_high : ENNReal.ofReal (2 * C - ∫ x in O, ψ x ∂(ν : Measure 𝒳)) ≤
      atTop.liminf (fun n ↦ ENNReal.ofReal (2 * C - ∫ x in O, ψ x ∂(νs n : Measure 𝒳))) := by
    have h_eq_sub : 2 * C - ∫ x in O, ψ x ∂(ν : Measure 𝒳) =
        ∫ x, (2 * C - g_out x) ∂(ν : Measure 𝒳) := by
      rw [h_eq_O, h_eq_in_out, integral_sub (integrable_const _)
        (hInd_int measurableSet_closure _), integral_const, probReal_univ, one_smul]
    rw [h_eq_sub]
    refine (integral_le_liminf_integral_of_lowerSemicontinuous
      (lowerSemicontinuous_sub_indicator_isClosed isClosed_closure hψ_cont hψ_nn (2 * C))
      (fun x ↦ sub_nonneg.mpr (indicator_le' (fun y _ ↦ hψ_le y) (fun _ _ ↦ by positivity) x))
      (fun x ↦ sub_le_self _ (indicator_nonneg (fun y _ ↦ hψ_nn y) x))
      h_opens).trans
      (liminf_le_liminf (Filter.Eventually.of_forall fun n ↦ ENNReal.ofReal_le_ofReal ?_))
    rw [integral_sub (integrable_const _) (hInd_int measurableSet_closure _),
      integral_const, probReal_univ, one_smul]
    linarith [hO_le_g_out (νs n : Measure 𝒳) inferInstance]
  have hψ_tend : Tendsto (fun n ↦ ∫ x in O, ψ x ∂(νs n : Measure 𝒳)) atTop
      (𝓝 (∫ x in O, ψ x ∂(ν : Measure 𝒳))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h1 : ∀ᶠ n in atTop, ∫ x in O, ψ x ∂(ν : Measure 𝒳) - ε <
        ∫ x in O, ψ x ∂(νs n : Measure 𝒳) := by
      by_cases hy : ∫ x in O, ψ x ∂(ν : Measure 𝒳) - ε < 0
      · exact Filter.Eventually.of_forall fun n ↦
          hy.trans_le (setIntegral_nonneg hO fun x _ ↦ hψ_nn x)
      · push Not at hy
        have hlt : ENNReal.ofReal (∫ x in O, ψ x ∂(ν : Measure 𝒳) - ε) <
            atTop.liminf (fun n ↦ ENNReal.ofReal (∫ x in O, ψ x ∂(νs n : Measure 𝒳))) :=
          lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hy).mpr (by linarith)) h_low
        filter_upwards [eventually_lt_of_lt_liminf hlt] with n hn
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hy).mp hn
    have h2 : ∀ᶠ n in atTop, ∫ x in O, ψ x ∂(νs n : Measure 𝒳) <
        ∫ x in O, ψ x ∂(ν : Measure 𝒳) + ε := by
      by_cases hy : 2 * C - (∫ x in O, ψ x ∂(ν : Measure 𝒳) + ε) < 0
      · refine Filter.Eventually.of_forall fun n ↦ ?_
        have hle : ∫ x in O, ψ x ∂(νs n : Measure 𝒳) ≤ 2 * C := by
          rw [← integral_indicator hO]
          refine (integral_mono (hInd_int hO _) (integrable_const _) fun x ↦
            indicator_le' (fun y _ ↦ hψ_le y) (fun _ _ ↦ by positivity) x).trans_eq ?_
          rw [integral_const, probReal_univ, one_smul]
        linarith
      · push Not at hy
        have hlt : ENNReal.ofReal (2 * C - (∫ x in O, ψ x ∂(ν : Measure 𝒳) + ε)) <
            atTop.liminf (fun n ↦ ENNReal.ofReal (2 * C - ∫ x in O, ψ x ∂(νs n : Measure 𝒳))) :=
          lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hy).mpr (by linarith)) h_high
        filter_upwards [eventually_lt_of_lt_liminf hlt] with n hn
        have hn' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hy).mp hn
        linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.and h2)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(hN n hn).1], by linarith [(hN n hn).2]⟩
  have hsub_eq : (fun n ↦ ∫ x in O, φ x ∂(νs n : Measure 𝒳)) =
      fun n ↦ ∫ x in O, ψ x ∂(νs n : Measure 𝒳) - C * (νs n : Measure 𝒳).real O := by
    ext n; linarith [hψ_int (νs n : Measure 𝒳) inferInstance]
  rw [hsub_eq, show ∫ x in O, φ x ∂(ν : Measure 𝒳) =
      ∫ x in O, ψ x ∂(ν : Measure 𝒳) - C * (ν : Measure 𝒳).real O by
    linarith [hψ_int (ν : Measure 𝒳) inferInstance]]
  exact hψ_tend.sub (tendsto_const_nhds.mul hO_real)

/-- If $(x, u) \mapsto Q(\cdot \mid x, u)$ is weakly continuous on a Polish Borel state space
$\mathcal{X}$ and first-countable action space $\mathcal{U}$, then $(\mu, u) \mapsto
\mathcal{L}_u \mu$ is weakly continuous on $\mathcal{P}(\mathcal{X}) \times \mathcal{U}$. -/
theorem continuous_predictiveOp_of_weaklyContinuous_kernel {𝒳 𝒰 : Type*} [TopologicalSpace 𝒳]
    [PolishSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳] [TopologicalSpace 𝒰]
    [FirstCountableTopology 𝒰] [MeasurableSpace 𝒰] (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (hQ : Continuous fun p : 𝒳 × 𝒰 ↦ Kernel.probabilityMeasure Q p) :
    Continuous fun p : ProbabilityMeasure 𝒳 × 𝒰 ↦ predictiveOp Q p.2 p.1 := by
  rw [continuous_iff_seqContinuous]
  intro ps p hp
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro φ
  have hμ : Tendsto (fun n ↦ (ps n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hp
  have hu : Tendsto (fun n ↦ (ps n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hp
  let f : 𝒳 × 𝒰 → ℝ := fun q ↦ ∫ y, φ y ∂Q q
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro q
    rw [ContinuousAt]
    have hq := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (hQ.continuousAt.tendsto (x := q))) φ
    simpa only [f, Kernel.probabilityMeasure_toMeasure] using hq
  let C : ℝ := ‖φ‖ + 1
  have hC : 0 < C := by positivity
  have hf_bdd : ∀ q : 𝒳 × 𝒰, |f q| ≤ C := fun q ↦ by
    have h1 : |f q| ≤ ‖φ‖ := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ((integral_mono (φ.integrable _).norm
        (integrable_const ‖φ‖) (fun y ↦ φ.norm_coe_le_norm y)).trans_eq ?_)
      rw [integral_const, probReal_univ, one_smul]
    dsimp only [C]; linarith
  have htight := TauCeti.isTightMeasureSet_range_of_tendsto hμ
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ_pos : 0 < ε / (8 * C) := div_pos hε (mul_pos (by norm_num) hC)
  obtain ⟨K, hK_comp, hK_tight⟩ := htight (ENNReal.ofReal (ε / (8 * C)))
    (ENNReal.ofReal_pos.mpr hδ_pos)
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hK_real : ∀ n : ℕ, ((ps n).1 : Measure 𝒳).real Kᶜ ≤ ε / (8 * C) := fun n ↦ by
    have hle := hK_tight ((ps n).1 : Measure 𝒳) ⟨n, rfl⟩
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal hδ_pos.le] at hto
  have h_unif_K : ∀ᶠ n in atTop, ∀ x ∈ K, |f (x, (ps n).2) - f (x, p.2)| < ε / 4 := by
    have hloc : ∀ x : 𝒳, ∃ (Vx : Set 𝒳) (Wx : Set 𝒰),
        IsOpen Vx ∧ x ∈ Vx ∧ IsOpen Wx ∧ p.2 ∈ Wx ∧
          ∀ x' ∈ Vx, ∀ u' ∈ Wx, |f (x', u') - f (x, p.2)| < ε / 8 := fun x ↦ by
      have hopen : IsOpen {q : 𝒳 × 𝒰 | |f q - f (x, p.2)| < ε / 8} :=
        isOpen_lt (hf_cont.sub continuous_const).norm continuous_const
      have hmem : (x, p.2) ∈ {q : 𝒳 × 𝒰 | |f q - f (x, p.2)| < ε / 8} := by
        simp [div_pos hε (by norm_num : (0 : ℝ) < 8)]
      obtain ⟨Vx, Wx, hVx, hxV, hWx, huW, hsub⟩ :=
        mem_nhds_prod_iff'.mp (hopen.mem_nhds hmem)
      exact ⟨Vx, Wx, hVx, hxV, hWx, huW, fun x' hx' u' hu' ↦ hsub ⟨hx', hu'⟩⟩
    choose Vx Wx hVx hxV hWx huW hsub using hloc
    obtain ⟨s, hs_cover⟩ :=
      hK_comp.elim_finite_subcover Vx hVx fun x _ ↦ mem_iUnion.mpr ⟨x, hxV x⟩
    have hW_mem : (⋂ x ∈ s, Wx x) ∈ 𝓝 p.2 :=
      (biInter_mem s.finite_toSet).mpr fun x _ ↦ (hWx x).mem_nhds (huW x)
    filter_upwards [hu hW_mem] with n hn x hxK
    obtain ⟨x₀, hx₀s, hxVx₀⟩ := mem_iUnion₂.mp (hs_cover hxK)
    have h1 := hsub x₀ x hxVx₀ (ps n).2 (mem_iInter₂.mp hn x₀ hx₀s)
    have h2 := hsub x₀ x hxVx₀ p.2 (huW x₀)
    have htri := abs_sub_le (f (x, (ps n).2)) (f (x₀, p.2)) (f (x, p.2))
    rw [abs_sub_comm (f (x₀, p.2)) (f (x, p.2))] at htri
    linarith
  let fu : BoundedContinuousFunction 𝒳 ℝ :=
    { toFun := fun x ↦ f (x, p.2)
      continuous_toFun := hf_cont.comp (continuous_id.prodMk continuous_const)
      map_bounded' := ⟨2 * C, fun x y ↦ by
        rw [Real.dist_eq]
        exact (abs_sub _ _).trans (by linarith [hf_bdd (x, p.2), hf_bdd (y, p.2)])⟩ }
  have h_lim_fu : ∀ᶠ n in atTop,
      |∫ x, f (x, p.2) ∂((ps n).1 : Measure 𝒳) - ∫ x, f (x, p.2) ∂(p.1 : Measure 𝒳)| < ε / 4 := by
    have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) fu
    exact (Metric.tendsto_nhds.mp ht (ε / 4) (by linarith)).mono fun n hn ↦ by
      simpa only [fu, BoundedContinuousFunction.coe_mk, ContinuousMap.coe_mk, Real.dist_eq]
        using hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h_unif_K.and h_lim_fu)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hK_n, hfu_n⟩ := hN n hn
  have heq_n : ∫ x', φ x' ∂(predictiveOp Q (ps n).2 (ps n).1 : Measure 𝒳) =
      ∫ x, f (x, (ps n).2) ∂((ps n).1 : Measure 𝒳) :=
    integral_predictiveOp Q (ps n).2 (ps n).1 (φ.integrable _)
  have heq_p : ∫ x', φ x' ∂(predictiveOp Q p.2 p.1 : Measure 𝒳) =
      ∫ x, f (x, p.2) ∂(p.1 : Measure 𝒳) :=
    integral_predictiveOp Q p.2 p.1 (φ.integrable _)
  dsimp only [Function.comp_apply]
  rw [heq_n, heq_p, Real.dist_eq]
  have hInt1 : Integrable (fun x ↦ f (x, (ps n).2)) ((ps n).1 : Measure 𝒳) :=
    Integrable.of_bound
      ((hf_cont.comp (continuous_id.prodMk continuous_const)).measurable.aestronglyMeasurable) C
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hf_bdd _)
  have hInt2 : Integrable (fun x ↦ f (x, p.2)) ((ps n).1 : Measure 𝒳) := fu.integrable _
  have hdiff : ∫ x, f (x, (ps n).2) ∂((ps n).1 : Measure 𝒳) -
      ∫ x, f (x, p.2) ∂((ps n).1 : Measure 𝒳) =
      ∫ x in K, (f (x, (ps n).2) - f (x, p.2)) ∂((ps n).1 : Measure 𝒳) +
      ∫ x in Kᶜ, (f (x, (ps n).2) - f (x, p.2)) ∂((ps n).1 : Measure 𝒳) := by
    rw [← integral_sub hInt1 hInt2]
    exact (integral_add_compl hK_meas (hInt1.sub hInt2)).symm
  have h_on_K : |∫ x in K, (f (x, (ps n).2) - f (x, p.2)) ∂((ps n).1 : Measure 𝒳)| ≤ ε / 4 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (integrable_const (ε / 4)).integrableOn ?_).trans ?_)
    · rw [Filter.EventuallyLE, ae_restrict_iff' hK_meas]
      exact ae_of_all _ fun x hxK ↦ by rw [Real.norm_eq_abs]; exact (hK_n x hxK).le
    · rw [setIntegral_const, smul_eq_mul, mul_comm]
      exact mul_le_of_le_one_right (by positivity)
        (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one)
  have h_on_Kc : |∫ x in Kᶜ, (f (x, (ps n).2) - f (x, p.2)) ∂((ps n).1 : Measure 𝒳)| ≤ ε / 4 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (integrable_const (2 * C)).integrableOn (ae_of_all _ fun x ↦ ?_)).trans ?_)
    · dsimp only; rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by linarith [hf_bdd (x, (ps n).2), hf_bdd (x, p.2)])
    · rw [setIntegral_const, smul_eq_mul, mul_comm]
      calc (2 * C) * ((ps n).1 : Measure 𝒳).real Kᶜ
          ≤ (2 * C) * (ε / (8 * C)) := mul_le_mul_of_nonneg_left (hK_real n) (by positivity)
        _ = ε / 4 := by field_simp [hC.ne']; ring
  have htri := abs_sub_le (∫ x, f (x, (ps n).2) ∂((ps n).1 : Measure 𝒳))
    (∫ x, f (x, p.2) ∂((ps n).1 : Measure 𝒳)) (∫ x, f (x, p.2) ∂(p.1 : Measure 𝒳))
  rw [hdiff] at htri
  linarith [abs_add_le (∫ x in K, (f (x, (ps n).2) - f (x, p.2)) ∂((ps n).1 : Measure 𝒳))
    (∫ x in Kᶜ, (f (x, (ps n).2) - f (x, p.2)) ∂((ps n).1 : Measure 𝒳)), h_on_K, h_on_Kc, hfu_n]

private lemma continuous_infoPredictiveOp {𝒳 𝒰 : Type*} [TopologicalSpace 𝒳]
    [PolishSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳] [TopologicalSpace 𝒰]
    [FirstCountableTopology 𝒰] [MeasurableSpace 𝒰] {m r : ℕ}
    {Part : ObservablePartition 𝒳 m r} {Q : Kernel (𝒳 × 𝒰) 𝒳} [IsMarkovKernel Q]
    (hQ : Continuous fun p : 𝒳 × 𝒰 ↦ Kernel.probabilityMeasure Q p) :
    Continuous fun p : InfoSpace Part × 𝒰 ↦ predictiveOp Q p.2 p.1.belief := by
  have hbel : Continuous (InfoSpace.belief (Part := Part)) :=
    InfoSpace.continuous_belief (Part := Part)
  have hfst : Continuous (Prod.fst : InfoSpace Part × 𝒰 → InfoSpace Part) := continuous_fst
  have hsnd : Continuous (Prod.snd : InfoSpace Part × 𝒰 → 𝒰) := continuous_snd
  have hpair : Continuous (fun p : InfoSpace Part × 𝒰 ↦ (p.1.belief, p.2)) :=
    (hbel.comp hfst).prodMk hsnd
  have hpred : Continuous (fun q : ProbabilityMeasure 𝒳 × 𝒰 ↦ predictiveOp Q q.2 q.1) :=
    continuous_predictiveOp_of_weaklyContinuous_kernel Q hQ
  exact Continuous.comp
    (g := fun q : ProbabilityMeasure 𝒳 × 𝒰 ↦ predictiveOp Q q.2 q.1)
    (f := fun p : InfoSpace Part × 𝒰 ↦ (p.1.belief, p.2)) hpred hpair

/-- If $(x, u) \mapsto Q(\cdot \mid x, u)$ is weakly continuous and every observable class
boundary $\partial O_k$ is null under predictive laws generated from $S \subseteq \mathcal{I}
\times \mathcal{U}$, then $(I, u) \mapsto \vartheta_k(I, u)$ is continuous on $S$ for every
$k \in \mathsf{J}$. -/
theorem continuousOn_infoObsProb_of_null_frontier {𝒳 𝒰 : Type*} [TopologicalSpace 𝒳]
    [PolishSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳] [TopologicalSpace 𝒰]
    [FirstCountableTopology 𝒰] [MeasurableSpace 𝒰] {m r : ℕ}
    {Part : ObservablePartition 𝒳 m r} {Q : Kernel (𝒳 × 𝒰) 𝒳} [IsMarkovKernel Q]
    (hQ : Continuous fun p : 𝒳 × 𝒰 ↦ Kernel.probabilityMeasure Q p)
    {S : Set (InfoSpace Part × 𝒰)}
    (hfront : ∀ p ∈ S, ∀ k : NonemptyObsClass Part,
      (predictiveOp Q p.2 p.1.belief : Measure 𝒳) (frontier (Part.obsClass k.1)) = 0)
    (k : NonemptyObsClass Part) :
    ContinuousOn (fun p : InfoSpace Part × 𝒰 ↦ infoObsProb Part Q p.1 p.2 k) S := by
  intro p hp
  have htend := tendsto_probabilityMeasure_apply_of_null_frontier
    ((continuous_infoPredictiveOp (Part := Part) hQ).continuousWithinAt (s := S) (x := p)).tendsto
    (hfront p hp k)
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp htend

/-- If $(x, u) \mapsto Q(\cdot \mid x, u)$ is weakly continuous and every observable class
boundary $\partial O_k$ is null under predictive laws generated from $S \subseteq \mathcal{I}
\times \mathcal{U}$, then $(I, u) \mapsto \Phi_k(\mu, u)$ is weakly continuous on
$\{p \in S : \vartheta_k(p) > 0\}$ for every $k \in \mathsf{J}$. -/
theorem continuousOn_filterUpdate_of_null_frontier {𝒳 𝒰 : Type*} [TopologicalSpace 𝒳]
    [PolishSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳] [TopologicalSpace 𝒰]
    [FirstCountableTopology 𝒰] [MeasurableSpace 𝒰] {m r : ℕ}
    {Part : ObservablePartition 𝒳 m r} {Q : Kernel (𝒳 × 𝒰) 𝒳} [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part)
    (hQ : Continuous fun p : 𝒳 × 𝒰 ↦ Kernel.probabilityMeasure Q p)
    {S : Set (InfoSpace Part × 𝒰)}
    (hfront : ∀ p ∈ S, ∀ k : NonemptyObsClass Part,
      (predictiveOp Q p.2 p.1.belief : Measure 𝒳) (frontier (Part.obsClass k.1)) = 0)
    (k : NonemptyObsClass Part) :
    ContinuousOn (fun p : InfoSpace Part × 𝒰 ↦ filterUpdate Part Q Z k.1 k.2 p.1.belief p.2)
      (S ∩ {p | 0 < infoObsProb Part Q p.1 p.2 k}) := by
  intro p hp
  rw [ContinuousWithinAt, Filter.tendsto_iff_seq_tendsto]
  intro ps hps
  rw [tendsto_nhdsWithin_iff] at hps
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro φ
  have hν_tend : Tendsto (fun n ↦ predictiveOp Q (ps n).2 (ps n).1.belief) atTop
      (𝓝 (predictiveOp Q p.2 p.1.belief)) :=
    ((continuous_infoPredictiveOp (Part := Part) hQ).tendsto p).comp hps.1
  have hnum_tend := tendsto_setIntegral_of_tendsto_probabilityMeasure_of_null_frontier
    hν_tend (Part.measurableSet_obsClass k.1) (hfront p hp.1 k) φ
  have hden_tend : Tendsto (fun n ↦ infoObsProb Part Q (ps n).1 (ps n).2 k) atTop
      (𝓝 (infoObsProb Part Q p.1 p.2 k)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_probabilityMeasure_apply_of_null_frontier hν_tend (hfront p hp.1 k))
  have hint_eq : ∀ q : InfoSpace Part × 𝒰, 0 < infoObsProb Part Q q.1 q.2 k →
      ∫ x, φ x ∂(filterUpdate Part Q Z k.1 k.2 q.1.belief q.2 : Measure 𝒳) =
      (∫ x in Part.obsClass k.1, φ x ∂(predictiveOp Q q.2 q.1.belief : Measure 𝒳)) /
        infoObsProb Part Q q.1 q.2 k := fun q hq ↦ by
    rw [filterUpdate_of_pos Part Q Z k.1 k.2 hq, integral_condProbMeasure, smul_eq_mul, mul_comm]
    exact (div_eq_mul_inv _ _).symm
  have h_ev : (fun n ↦ ∫ x, φ x ∂(filterUpdate Part Q Z k.1 k.2 (ps n).1.belief (ps n).2 :
        Measure 𝒳)) =ᶠ[atTop]
      fun n ↦ (∫ x in Part.obsClass k.1, φ x ∂(predictiveOp Q (ps n).2 (ps n).1.belief :
        Measure 𝒳)) / infoObsProb Part Q (ps n).1 (ps n).2 k :=
    hps.2.mono fun n hn ↦ hint_eq (ps n) hn.2
  rw [hint_eq p hp.2]
  exact (hnum_tend.div hden_tend hp.2.ne').congr' h_ev.symm

/-- Under primitive continuity conditions `(C1)` and `(C2)` on
$S \subseteq \mathcal{I} \times \mathcal{U}$, `infoKernel Part Q Z` is weakly continuous on $S$.
-/
theorem isWeaklyContinuousInfoKernelOn_of_primitiveContinuity {𝒳 𝒰 : Type*} [TopologicalSpace 𝒳]
    [PolishSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳] [TopologicalSpace 𝒰]
    [FirstCountableTopology 𝒰] [MeasurableSpace 𝒰] {m r : ℕ}
    {Part : ObservablePartition 𝒳 m r} {Q : Kernel (𝒳 × 𝒰) 𝒳} [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) {S : Set (InfoSpace Part × 𝒰)}
    (hprim : PrimitiveContinuityConditionsOn Part Q S) :
    IsWeaklyContinuousInfoKernelOn (infoKernel Part Q Z) S :=
  isWeaklyContinuousInfoKernelOn_of_branchConditions
    (continuousOn_infoObsProb_of_null_frontier hprim.weaklyContinuous_Q hprim.null_frontier)
    (continuousOn_filterUpdate_of_null_frontier Z hprim.weaklyContinuous_Q hprim.null_frontier)

/-- Under global primitive continuity conditions `(C1)` and `(C2)` on
$\mathcal{I} \times \mathcal{U}$, `infoKernel Part Q Z` is weakly continuous. -/
theorem isWeaklyContinuousInfoKernel_of_primitiveContinuity {𝒳 𝒰 : Type*} [TopologicalSpace 𝒳]
    [PolishSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳] [TopologicalSpace 𝒰]
    [FirstCountableTopology 𝒰] [MeasurableSpace 𝒰] {m r : ℕ}
    {Part : ObservablePartition 𝒳 m r} {Q : Kernel (𝒳 × 𝒰) 𝒳} [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part)
    (hprim : PrimitiveContinuityConditions Part Q) :
    IsWeaklyContinuousInfoKernel (infoKernel Part Q Z) :=
  isWeaklyContinuousInfoKernel_iff_on_univ.mpr
    (isWeaklyContinuousInfoKernelOn_of_primitiveContinuity Z hprim)

/-- Condition `(C3)` of Assumption 8 on compact positive-branch subsets: under `(C1)` and `(C2)`
on $S$, every compact subset $\mathcal{R} \subseteq S$ on which branch $k$ stays strictly
positive admits a uniform positive lower bound $\underline{p}_k(\mathcal{R}) > 0$ on
$p_k(\mu, u)$. -/
theorem hasUniformBranchLowerBound_of_isCompact {𝒳 𝒰 : Type*} [TopologicalSpace 𝒳]
    [PolishSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳] [TopologicalSpace 𝒰]
    [FirstCountableTopology 𝒰] [MeasurableSpace 𝒰] {m r : ℕ}
    {Part : ObservablePartition 𝒳 m r} {Q : Kernel (𝒳 × 𝒰) 𝒳} [IsMarkovKernel Q]
    {S R_sub : Set (InfoSpace Part × 𝒰)} (hprim : PrimitiveContinuityConditionsOn Part Q S)
    (hRS : R_sub ⊆ S) (hR_comp : IsCompact R_sub) (k : NonemptyObsClass Part)
    (hk_pos : ∀ p ∈ R_sub, 0 < classProb Part Q p.1.belief p.2 k.1) :
    HasUniformBranchLowerBound Part Q k R_sub := by
  rcases R_sub.eq_empty_or_nonempty with rfl | hR_ne
  · exact ⟨1, zero_lt_one, fun _ h ↦ h.elim⟩
  · have hcont : ContinuousOn (fun p : InfoSpace Part × 𝒰 ↦
        classProb Part Q p.1.belief p.2 k.1) R_sub := by
      simp_rw [← infoObsProb_eq_classProb]
      exact (continuousOn_infoObsProb_of_null_frontier hprim.weaklyContinuous_Q
        hprim.null_frontier k).mono hRS
    obtain ⟨p₀, hp₀, hmin⟩ := hR_comp.exists_isMinOn hR_ne hcont
    exact ⟨classProb Part Q p₀.1.belief p₀.2 k.1, hk_pos p₀ hp₀, fun p hp ↦ hmin hp⟩

end PortmanteauAndAppendixC

/-! ### Portmanteau LSC preservation, closed LSC Bellman fixed point, and Theorem 7 -/

section MeasurableBellmanHelpers

variable {𝒳 𝒰 : Type u} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] {m r : ℕ}
  {Part : ObservablePartition 𝒳 m r}

private lemma abs_integral_boundedBorelMap_le
    (μ : Measure (InfoSpace Part)) [IsProbabilityMeasure μ]
    (v : BoundedBorelMap (InfoSpace Part) ℝ) :
    |∫ I', v I' ∂μ| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (v.integrable _).norm
    (integrable_const ‖v‖) (fun I' ↦ v.norm_coe_le_norm I')).trans_eq ?_)
  rw [integral_const, probReal_univ, one_smul]

private lemma abs_actionBellman_le'
    {g : InfoSpace Part → 𝒰 → ℝ} {K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)}
    [IsMarkovKernel K] {C_g : ℝ} (hg_le : ∀ I u, |g I u| ≤ C_g)
    {α : ℝ} (hα₀ : 0 ≤ α) (v : BoundedBorelMap (InfoSpace Part) ℝ)
    (I : InfoSpace Part) (u : 𝒰) :
    |g I u + α * ∫ I', v I' ∂K (I, u)| ≤ C_g + α * ‖v‖ :=
  (abs_add_le _ _).trans (by
    rw [abs_mul, abs_of_nonneg hα₀]
    exact add_le_add (hg_le I u)
      (mul_le_mul_of_nonneg_left (abs_integral_boundedBorelMap_le _ v) hα₀))

private lemma abs_rawBellmanOp_le [Nonempty 𝒰]
    {g : InfoSpace Part → 𝒰 → ℝ} {K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)}
    [IsMarkovKernel K] {C_g : ℝ} (hg_le : ∀ I u, |g I u| ≤ C_g)
    {α : ℝ} (hα₀ : 0 ≤ α) (v : BoundedBorelMap (InfoSpace Part) ℝ) (I : InfoSpace Part) :
    |rawBellmanOp g K α v I| ≤ C_g + α * ‖v‖ := by
  have hbdd : BddBelow (Set.range fun u : 𝒰 ↦ g I u + α * ∫ I', v I' ∂K (I, u)) :=
    ⟨-(C_g + α * ‖v‖), by
      rintro _ ⟨u, rfl⟩; exact neg_le_of_abs_le (abs_actionBellman_le' hg_le hα₀ v I u)⟩
  obtain ⟨u₀⟩ := (inferInstance : Nonempty 𝒰)
  rw [abs_le]
  exact ⟨le_ciInf fun u ↦ neg_le_of_abs_le (abs_actionBellman_le' hg_le hα₀ v I u),
    (ciInf_le hbdd u₀).trans (le_of_abs_le (abs_actionBellman_le' hg_le hα₀ v I u₀))⟩

private lemma rawBellmanOp_sub_le [Nonempty 𝒰]
    {g : InfoSpace Part → 𝒰 → ℝ} {K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)}
    [IsMarkovKernel K] {C_g : ℝ} (hg_le : ∀ I u, |g I u| ≤ C_g)
    {α : ℝ} (hα₀ : 0 ≤ α) (v w : BoundedBorelMap (InfoSpace Part) ℝ) (I : InfoSpace Part) :
    rawBellmanOp g K α v I - rawBellmanOp g K α w I ≤ α * ‖v - w‖ := by
  have hbdd_v : BddBelow (Set.range fun u : 𝒰 ↦ g I u + α * ∫ I', v I' ∂K (I, u)) :=
    ⟨-(C_g + α * ‖v‖), by
      rintro _ ⟨u, rfl⟩; exact neg_le_of_abs_le (abs_actionBellman_le' hg_le hα₀ v I u)⟩
  suffices h : rawBellmanOp g K α v I - α * ‖v - w‖ ≤ rawBellmanOp g K α w I by linarith
  refine le_ciInf fun u ↦ ?_
  have hint : ∫ I', v I' ∂K (I, u) - ∫ I', w I' ∂K (I, u) ≤ ‖v - w‖ := by
    rw [← integral_sub (v.integrable _) (w.integrable _)]
    exact (le_abs_self _).trans (abs_integral_boundedBorelMap_le _ (v - w))
  have hinf : rawBellmanOp g K α v I ≤ g I u + α * ∫ I', v I' ∂K (I, u) := ciInf_le hbdd_v u
  linarith [mul_le_mul_of_nonneg_left hint hα₀]

private lemma integral_step_policyTrajMeasure'
    {g : InfoSpace Part → 𝒰 → ℝ} (hg : Measurable (Function.uncurry g))
    {C_g : ℝ} (hg_le : ∀ I u, |g I u| ≤ C_g)
    (K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)) [IsMarkovKernel K]
    (α : ℝ) (v : BoundedBorelMap (InfoSpace Part) ℝ)
    (γ : RandomizedHistoryPolicy Part 𝒰) (I₀ : InfoSpace Part) (t : ℕ) :
    ∫ ω, g (trajState t ω) (trajAction t ω) ∂policyTrajMeasure K γ I₀ +
      α * ∫ ω, v (trajState (t + 1) ω) ∂policyTrajMeasure K γ I₀ =
    ∫ h, (∫ u, (g (trajPrefixCurrentInfo t h) u +
        α * ∫ I', v I' ∂K (trajPrefixCurrentInfo t h, u)) ∂γ.kernel t h)
      ∂(policyTrajMeasure K γ I₀).map (Preorder.frestrictLe t) := by
  let μ := policyTrajMeasure K γ I₀
  let ν := μ.map (Preorder.frestrictLe t)
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (Preorder.measurable_frestrictLe t).aemeasurable).mpr
      inferInstance
  let Φ : (Π i : Finset.Iic t, InfoTrajStage Part 𝒰 i) × InfoTrajStage Part 𝒰 (t + 1) → ℝ :=
    fun p ↦ g (trajPrefixCurrentInfo t p.1) p.2.1 + α * v p.2.2
  have hΦ_meas : Measurable Φ :=
    (hg.comp (((measurable_trajPrefixCurrentInfo t).comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).add
      (measurable_const.mul (v.measurable.comp (measurable_snd.comp measurable_snd)))
  have hΦ_bdd : ∀ p, ‖Φ p‖ ≤ max C_g 0 + |α| * ‖v‖ := fun p ↦ (norm_add_le _ _).trans (by
    rw [Real.norm_eq_abs, norm_mul, Real.norm_eq_abs]
    exact add_le_add ((hg_le _ _).trans (le_max_left C_g 0))
      (mul_le_mul_of_nonneg_left (v.norm_coe_le_norm _) (abs_nonneg α)))
  have hm_g : Measurable
      fun ω : Π n, InfoTrajStage Part 𝒰 n ↦ g (trajState t ω) (trajAction t ω) :=
    hg.comp ((measurable_trajState t).prodMk (measurable_trajAction t))
  have hInt_g : Integrable (fun ω ↦ g (trajState t ω) (trajAction t ω)) μ :=
    Integrable.of_bound hm_g.aestronglyMeasurable (max C_g 0)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact (hg_le _ _).trans (le_max_left C_g 0))
  have hInt_v : Integrable (fun ω ↦ α * v (trajState (t + 1) ω)) μ := by
    have : IsProbabilityMeasure (μ.map (trajState (t + 1))) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_trajState (t + 1)).aemeasurable).mpr
        inferInstance
    exact ((v.integrable (μ.map (trajState (t + 1)))).comp_measurable
      (measurable_trajState (t + 1))).const_mul α
  have hm_pair : Measurable fun ω : Π n, InfoTrajStage Part 𝒰 n ↦
      (Preorder.frestrictLe t ω, ω (t + 1)) :=
    (Preorder.measurable_frestrictLe t).prodMk (@measurable_pi_apply ℕ (InfoTrajStage Part 𝒰) _ _)
  have hcomp : ν ⊗ₘ policyStepKernel K γ t =
      μ.map fun ω ↦ (Preorder.frestrictLe t ω, ω (t + 1)) :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  have hlhs : ∫ ω, g (trajState t ω) (trajAction t ω) ∂μ + α * ∫ ω, v (trajState (t + 1) ω) ∂μ =
      ∫ ω, Φ (Preorder.frestrictLe t ω, ω (t + 1)) ∂μ := by
    rw [← integral_const_mul, ← integral_add hInt_g hInt_v]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only [Φ]; rw [trajState_eq_trajPrefixCurrentInfo_frestrictLe]; rfl)
  rw [hlhs, ← integral_map hm_pair.aemeasurable hΦ_meas.aestronglyMeasurable, ← hcomp,
    Measure.integral_compProd (Integrable.of_bound hΦ_meas.aestronglyMeasurable _
      (ae_of_all _ hΦ_bdd))]
  refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
  dsimp only
  have hm_Φh : Measurable fun q : InfoTrajStage Part 𝒰 (t + 1) ↦ Φ (h, q) :=
    hΦ_meas.comp (measurable_const.prodMk measurable_id)
  change ∫ q, Φ (h, q) ∂(γ.kernel t ⊗ₖ K.comap (fun p ↦ (trajPrefixCurrentInfo t p.1, p.2))
      ((measurable_trajPrefixCurrentInfo t).prodMap measurable_id)) h = _
  rw [ProbabilityTheory.integral_compProd (Integrable.of_bound
    hm_Φh.aestronglyMeasurable _ (ae_of_all _ fun q ↦ hΦ_bdd (h, q)))]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [Kernel.comap_apply]
  dsimp only [Φ]
  rw [integral_add (integrable_const _) ((v.integrable _).const_mul α),
    integral_const, probReal_univ, one_smul, integral_const_mul]

private lemma tendsto_partialDiscounted_policyTrajMeasure
    {g : InfoSpace Part → 𝒰 → ℝ} (hg : Measurable (Function.uncurry g))
    {C_g : ℝ} (hg_le : ∀ I u, |g I u| ≤ C_g)
    (K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)) [IsMarkovKernel K]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (v : BoundedBorelMap (InfoSpace Part) ℝ)
    (γ : RandomizedHistoryPolicy Part 𝒰) (I₀ : InfoSpace Part) :
    Tendsto
      (fun n ↦ (∑ t ∈ Finset.range n, α ^ t * ∫ ω, g (trajState t ω) (trajAction t ω)
        ∂policyTrajMeasure K γ I₀) + α ^ n * ∫ ω, v (trajState n ω) ∂policyTrajMeasure K γ I₀)
      atTop (𝓝 (policyDiscountedCost g K α γ I₀)) := by
  let μ := policyTrajMeasure K γ I₀
  have hsum_g : Summable fun t : ℕ ↦ α ^ t * ∫ ω, g (trajState t ω) (trajAction t ω) ∂μ := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hα₀ hα₁).mul_right C_g) fun t ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hα₀ t), Real.norm_eq_abs]
    have hm_g : Measurable
        fun ω : Π n, InfoTrajStage Part 𝒰 n ↦ g (trajState t ω) (trajAction t ω) :=
      hg.comp ((measurable_trajState t).prodMk (measurable_trajAction t))
    have hInt_g : Integrable (fun ω ↦ g (trajState t ω) (trajAction t ω)) μ :=
      Integrable.of_bound hm_g.aestronglyMeasurable C_g
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_le _ _)
    have h1 : |∫ ω, g (trajState t ω) (trajAction t ω) ∂μ| ≤ C_g := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ((integral_mono hInt_g.norm
        (integrable_const C_g) (fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_le _ _)).trans_eq ?_)
      rw [integral_const, probReal_univ, one_smul]
    exact mul_le_mul_of_nonneg_left h1 (pow_nonneg hα₀ t)
  have htail : Tendsto (fun n ↦ α ^ n * ∫ ω, v (trajState n ω) ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      (by simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hα₀ hα₁).mul_const ‖v‖)
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hα₀ n), Real.norm_eq_abs]
    have h1 : |∫ ω, v (trajState n ω) ∂μ| ≤ ‖v‖ := by
      rw [← Real.norm_eq_abs]
      have hv_int : Integrable (fun ω ↦ v (trajState n ω)) μ :=
        Integrable.of_bound (v.measurable.comp (measurable_trajState n)).aestronglyMeasurable ‖v‖
          (ae_of_all _ fun ω ↦ v.norm_coe_le_norm _)
      refine (norm_integral_le_integral_norm _).trans ((integral_mono hv_int.norm
        (integrable_const ‖v‖) (fun ω ↦ v.norm_coe_le_norm _)).trans_eq ?_)
      rw [integral_const, probReal_univ, one_smul]
    exact mul_le_mul_of_nonneg_left h1 (pow_nonneg hα₀ n)
  rw [policyDiscountedCost_eq_tsum hg hg_le K hα₀ hα₁ γ I₀]
  simpa [add_zero] using hsum_g.hasSum.tendsto_sum_nat.add htail

private lemma lsc_fixedPoint_le_optimalDiscountedValue [Nonempty 𝒰]
    {g : InfoSpace Part → 𝒰 → ℝ} (hg : Measurable (Function.uncurry g))
    {C_g : ℝ} (hg_le : ∀ I u, |g I u| ≤ C_g)
    {K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)} [IsMarkovKernel K]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (V : BoundedBorelMap (InfoSpace Part) ℝ)
    (hV_fix : ∀ I : InfoSpace Part, rawBellmanOp g K α V I = V I)
    (I₀ : InfoSpace Part) :
    V I₀ ≤ optimalDiscountedValue g K α I₀ := by
  refine le_ciInf fun γ ↦ ?_
  let μ := policyTrajMeasure K γ I₀
  have hbdd_below : ∀ I : InfoSpace Part,
      BddBelow (Set.range fun u : 𝒰 ↦ g I u + α * ∫ I', V I' ∂K (I, u)) := fun I ↦
    ⟨-(C_g + α * ‖V‖), by
      rintro _ ⟨u, rfl⟩; exact neg_le_of_abs_le (abs_actionBellman_le' hg_le hα₀ V I u)⟩
  have hQ_m : Measurable fun p : InfoSpace Part × 𝒰 ↦ g p.1 p.2 + α * ∫ I', V I' ∂K p :=
    hg.add (measurable_const.mul
      (V.measurable.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'.measurable)
  have hfin : ∀ n : ℕ, V I₀ ≤
      (∑ t ∈ Finset.range n, α ^ t * ∫ ω, g (trajState t ω) (trajAction t ω) ∂μ) +
        α ^ n * ∫ ω, V (trajState n ω) ∂μ := fun n ↦ by
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, one_mul]
      exact (integral_trajState_zero_policyTrajMeasure K γ I₀ V.measurable).ge
    | succ n ih =>
      have hstep : ∫ ω, V (trajState n ω) ∂μ ≤
          ∫ ω, g (trajState n ω) (trajAction n ω) ∂μ + α * ∫ ω, V (trajState (n + 1) ω) ∂μ := by
        rw [integral_step_policyTrajMeasure' hg hg_le K α V γ I₀ n]
        let ν := μ.map (Preorder.frestrictLe n)
        have : IsProbabilityMeasure ν :=
          (Measure.isProbabilityMeasure_map_iff
            (Preorder.measurable_frestrictLe n).aemeasurable).mpr inferInstance
        have hm_V : Measurable fun h : Π i : Finset.Iic n, InfoTrajStage Part 𝒰 i ↦
            V (trajPrefixCurrentInfo n h) :=
          V.measurable.comp (measurable_trajPrefixCurrentInfo n)
        rw [show ∫ ω, V (trajState n ω) ∂μ = ∫ h, V (trajPrefixCurrentInfo n h) ∂ν by
          rw [integral_map (Preorder.measurable_frestrictLe n).aemeasurable
            hm_V.aestronglyMeasurable]
          exact integral_congr_ae (ae_of_all _ fun ω ↦ by
            dsimp only; rw [trajState_eq_trajPrefixCurrentInfo_frestrictLe])]
        have hm_uh : ∀ h : Π i : Finset.Iic n, InfoTrajStage Part 𝒰 i, Measurable fun u : 𝒰 ↦
            g (trajPrefixCurrentInfo n h) u + α * ∫ I', V I' ∂K (trajPrefixCurrentInfo n h, u) :=
          fun h ↦ hQ_m.comp (measurable_const.prodMk measurable_id)
        have hint_u : ∀ h : Π i : Finset.Iic n, InfoTrajStage Part 𝒰 i,
            Integrable (fun u : 𝒰 ↦ g (trajPrefixCurrentInfo n h) u +
              α * ∫ I', V I' ∂K (trajPrefixCurrentInfo n h, u)) (γ.kernel n h) := fun h ↦
          Integrable.of_bound (hm_uh h).aestronglyMeasurable (C_g + α * ‖V‖)
            (ae_of_all _ fun u ↦ abs_actionBellman_le' hg_le hα₀ V _ u)
        have hsm : StronglyMeasurable fun h : Π i : Finset.Iic n, InfoTrajStage Part 𝒰 i ↦
            ∫ u, (g (trajPrefixCurrentInfo n h) u +
              α * ∫ I', V I' ∂K (trajPrefixCurrentInfo n h, u)) ∂γ.kernel n h :=
          ((hQ_m.comp (((measurable_trajPrefixCurrentInfo n).comp measurable_fst).prodMk
            measurable_snd)).stronglyMeasurable).integral_kernel_prod_right'
        have hInt_in : Integrable (fun h ↦ ∫ u, (g (trajPrefixCurrentInfo n h) u +
            α * ∫ I', V I' ∂K (trajPrefixCurrentInfo n h, u)) ∂γ.kernel n h) ν :=
          Integrable.of_bound hsm.aestronglyMeasurable (C_g + α * ‖V‖) (ae_of_all _ fun h ↦
            (norm_integral_le_integral_norm _).trans ((integral_mono (hint_u h).norm
              (integrable_const (C_g + α * ‖V‖))
              (fun u ↦ abs_actionBellman_le' hg_le hα₀ V _ u)).trans_eq
              (by rw [integral_const, probReal_univ, one_smul])))
        have hInt_V : Integrable (fun h ↦ V (trajPrefixCurrentInfo n h)) ν :=
          Integrable.of_bound hm_V.aestronglyMeasurable ‖V‖
            (ae_of_all _ fun h ↦ V.norm_coe_le_norm _)
        refine integral_mono hInt_V hInt_in fun h ↦ ?_
        rw [show V (trajPrefixCurrentInfo n h) = ∫ _, V (trajPrefixCurrentInfo n h) ∂γ.kernel n h
          by rw [integral_const, probReal_univ, one_smul]]
        refine integral_mono (integrable_const _) (hint_u h) fun u ↦ ?_
        rw [← hV_fix (trajPrefixCurrentInfo n h)]
        exact ciInf_le (hbdd_below (trajPrefixCurrentInfo n h)) u
      have hstep' := mul_le_mul_of_nonneg_left hstep (pow_nonneg hα₀ n)
      rw [mul_add] at hstep'
      rw [Finset.sum_range_succ, pow_succ, mul_assoc]
      linarith [ih, hstep']
  exact ge_of_tendsto (tendsto_partialDiscounted_policyTrajMeasure hg hg_le K hα₀ hα₁ V γ I₀)
    (Filter.Eventually.of_forall hfin)

private lemma policyDiscountedCost_eq_of_stationarySelector
    {g : InfoSpace Part → 𝒰 → ℝ} (hg : Measurable (Function.uncurry g))
    {C_g : ℝ} (hg_le : ∀ I u, |g I u| ≤ C_g)
    {K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)} [IsMarkovKernel K]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (V : BoundedBorelMap (InfoSpace Part) ℝ)
    (f : StationaryDeterministicPolicy Part 𝒰)
    (hf : ∀ I, g I (f.selector I) + α * ∫ I', V I' ∂K (I, f.selector I) = V I)
    (I₀ : InfoSpace Part) :
    policyDiscountedCost g K α f.toRandomizedHistoryPolicy I₀ = V I₀ := by
  let γ := f.toRandomizedHistoryPolicy
  let μ := policyTrajMeasure K γ I₀
  have hQ_m : Measurable fun p : InfoSpace Part × 𝒰 ↦ g p.1 p.2 + α * ∫ I', V I' ∂K p :=
    hg.add (measurable_const.mul
      (V.measurable.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'.measurable)
  have hfin : ∀ n : ℕ,
      (∑ t ∈ Finset.range n, α ^ t * ∫ ω, g (trajState t ω) (trajAction t ω) ∂μ) +
        α ^ n * ∫ ω, V (trajState n ω) ∂μ = V I₀ := fun n ↦ by
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, one_mul]
      exact integral_trajState_zero_policyTrajMeasure K γ I₀ V.measurable
    | succ n ih =>
      have hstep : ∫ ω, g (trajState n ω) (trajAction n ω) ∂μ +
          α * ∫ ω, V (trajState (n + 1) ω) ∂μ = ∫ ω, V (trajState n ω) ∂μ := by
        rw [integral_step_policyTrajMeasure' hg hg_le K α V γ I₀ n]
        let ν := μ.map (Preorder.frestrictLe n)
        have : IsProbabilityMeasure ν :=
          (Measure.isProbabilityMeasure_map_iff
            (Preorder.measurable_frestrictLe n).aemeasurable).mpr inferInstance
        have hm_V : Measurable fun h : Π i : Finset.Iic n, InfoTrajStage Part 𝒰 i ↦
            V (trajPrefixCurrentInfo n h) :=
          V.measurable.comp (measurable_trajPrefixCurrentInfo n)
        rw [show ∫ ω, V (trajState n ω) ∂μ = ∫ h, V (trajPrefixCurrentInfo n h) ∂ν by
          rw [integral_map (Preorder.measurable_frestrictLe n).aemeasurable
            hm_V.aestronglyMeasurable]
          exact integral_congr_ae (ae_of_all _ fun ω ↦ by
            dsimp only; rw [trajState_eq_trajPrefixCurrentInfo_frestrictLe])]
        refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
        dsimp only
        have hm_uh : Measurable fun u : 𝒰 ↦ g (trajPrefixCurrentInfo n h) u +
            α * ∫ I', V I' ∂K (trajPrefixCurrentInfo n h, u) :=
          hQ_m.comp (measurable_const.prodMk measurable_id)
        have hker : γ.kernel n h = Measure.dirac (f.selector (trajPrefixCurrentInfo n h)) := by
          change (Kernel.deterministic f.selector f.measurable_selector).comap
            (trajPrefixCurrentInfo n) (measurable_trajPrefixCurrentInfo n) h = _
          rw [Kernel.comap_apply, Kernel.deterministic_apply]
        rw [hker, integral_dirac' _ _ hm_uh.stronglyMeasurable, hf (trajPrefixCurrentInfo n h)]
      have hstep' : α ^ n * (∫ ω, g (trajState n ω) (trajAction n ω) ∂μ +
          α * ∫ ω, V (trajState (n + 1) ω) ∂μ) = α ^ n * ∫ ω, V (trajState n ω) ∂μ :=
        congrArg (fun x ↦ α ^ n * x) hstep
      rw [mul_add] at hstep'
      rw [Finset.sum_range_succ, pow_succ, mul_assoc]
      linarith [ih, hstep']
  exact tendsto_nhds_unique
    (tendsto_partialDiscounted_policyTrajMeasure hg hg_le K hα₀ hα₁ V γ I₀)
    (tendsto_const_nhds.congr fun n ↦ (hfin n).symm)

end MeasurableBellmanHelpers

private lemma isClosed_setOf_lowerSemicontinuous {𝒳 : Type u} [TopologicalSpace 𝒳]
    [MeasurableSpace 𝒳] [OpensMeasurableSpace 𝒳] {m r : ℕ} {Part : ObservablePartition 𝒳 m r} :
    IsClosed {v : BoundedBorelMap (InfoSpace Part) ℝ | LowerSemicontinuous v} := by
  rw [← isSeqClosed_iff_isClosed]
  intro vs v hvs hv_lim I y hy
  let ε : ℝ := (v I - y) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv_lim ε hε
  simp only [dist_eq_norm] at hN
  have h_at_I : y + ε < vs N I := by
    have hn := ((vs N - v).norm_coe_le_norm I).trans_lt (hN N le_rfl)
    rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs, abs_lt] at hn
    dsimp [ε] at *; linarith
  filter_upwards [hvs N I (y + ε) h_at_I] with I' hI'
  have hn := ((vs N - v).norm_coe_le_norm I').trans_lt (hN N le_rfl)
  rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs, abs_lt] at hn
  linarith

section StationaryOptimalPolicy

variable {𝒳 𝒰 : Type u} [TopologicalSpace 𝒳] [PolishSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳]
  [TopologicalSpace 𝒰] [MeasurableSpace 𝒰] {m r : ℕ} {Part : ObservablePartition 𝒳 m r}

private lemma lowerSemicontinuous_integral_probabilityMeasure
    {v : InfoSpace Part → ℝ} (hv_lsc : LowerSemicontinuous v)
    (hv_bdd : ∃ M : ℝ, ∀ I, |v I| ≤ M) :
    LowerSemicontinuous
      fun μ : ProbabilityMeasure (InfoSpace Part) ↦ ∫ I', v I' ∂(μ : Measure (InfoSpace Part)) := by
  obtain ⟨M, hM⟩ := hv_bdd
  let M' : ℝ := max M 0
  have hv_le' : ∀ I, |v I| ≤ M' := fun I ↦ (hM I).trans (le_max_left M 0)
  let f : InfoSpace Part → ℝ := fun I' ↦ v I' + M'
  have hf_lsc : LowerSemicontinuous f := hv_lsc.add lowerSemicontinuous_const
  have hf_nn : ∀ I', 0 ≤ f I' := fun I' ↦ by
    have := neg_le_of_abs_le (hv_le' I'); dsimp only [f]; linarith
  have hf_le : ∀ I', f I' ≤ 2 * M' := fun I' ↦ by
    have := le_of_abs_le (hv_le' I'); dsimp only [f]; linarith
  have hf_int : ∀ μ : ProbabilityMeasure (InfoSpace Part),
      ∫ I', f I' ∂(μ : Measure (InfoSpace Part)) =
        ∫ I', v I' ∂(μ : Measure (InfoSpace Part)) + M' := fun μ ↦ by
    have hv_int : Integrable v (μ : Measure (InfoSpace Part)) :=
      Integrable.of_bound hv_lsc.measurable.aestronglyMeasurable M'
        (ae_of_all _ fun I' ↦ by rw [Real.norm_eq_abs]; exact hv_le' I')
    dsimp only [f]
    rw [integral_add hv_int (integrable_const M'), integral_const, probReal_univ, one_smul]
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  rw [← isSeqClosed_iff_isClosed]
  intro μs μ hμs hμ_lim
  simp only [mem_preimage, mem_Iic] at hμs ⊢
  have h_opens : ∀ G : Set (InfoSpace Part), IsOpen G →
      (μ : Measure (InfoSpace Part)) G ≤
        atTop.liminf (fun n ↦ (μs n : Measure (InfoSpace Part)) G) :=
    le_liminf_measure_open_of_forall_tendsto_measure fun {E} _ hE_front ↦
      ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ_lim hE_front
  have h_liminf := integral_le_liminf_integral_of_lowerSemicontinuous hf_lsc hf_nn hf_le h_opens
  by_cases hy : y + M' < 0
  · exfalso
    have h_nonneg : 0 ≤ ∫ I', f I' ∂(μs 0 : Measure (InfoSpace Part)) := integral_nonneg hf_nn
    linarith [hf_int (μs 0), hμs 0]
  · push Not at hy
    have hle_enn : atTop.liminf
        (fun n ↦ ENNReal.ofReal (∫ I', f I' ∂(μs n : Measure (InfoSpace Part)))) ≤
        ENNReal.ofReal (y + M') := by
      refine (liminf_le_liminf (Filter.Eventually.of_forall fun n ↦ ?_)).trans_eq
        (liminf_const (ENNReal.ofReal (y + M')))
      exact ENNReal.ofReal_le_ofReal (by rw [hf_int]; linarith [hμs n])
    have hreal := (ENNReal.ofReal_le_ofReal_iff hy).mp (h_liminf.trans hle_enn)
    rw [hf_int] at hreal
    linarith

/-- If $\mathcal{K}$ is weakly continuous on $\mathcal{I} \times \mathcal{U}$ and
$v : \mathcal{I} \to \mathbb{R}$ is bounded and lower semicontinuous, then
$(I, u) \mapsto \int_{\mathcal{I}} v(I')\,\mathcal{K}(dI' \mid I, u)$ is lower semicontinuous on
$\mathcal{I} \times \mathcal{U}$. -/
theorem lowerSemicontinuous_integral_infoKernel
    {K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)} [IsMarkovKernel K]
    (hK : IsWeaklyContinuousInfoKernel K)
    {v : InfoSpace Part → ℝ} (hv_lsc : LowerSemicontinuous v)
    (hv_bdd : ∃ M : ℝ, ∀ I, |v I| ≤ M) :
    LowerSemicontinuous fun p : InfoSpace Part × 𝒰 ↦ ∫ I', v I' ∂K p := by
  have hlsc := lowerSemicontinuous_integral_probabilityMeasure (Part := Part) hv_lsc hv_bdd
  simpa only [Function.comp_def, Kernel.probabilityMeasure_toMeasure] using
    hlsc.comp hK.continuous_probabilityMeasure

private lemma lowerSemicontinuous_const_mul {α : Type*} [TopologicalSpace α] {a : ℝ} (ha : 0 ≤ a)
    {f : α → ℝ} (hf : LowerSemicontinuous f) : LowerSemicontinuous fun x ↦ a * f x := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simpa using (lowerSemicontinuous_const : LowerSemicontinuous fun _ : α ↦ (0 : ℝ))
  · rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro y
    have heq : (fun x ↦ a * f x) ⁻¹' Set.Ioi y = f ⁻¹' Set.Ioi (y / a) := by
      ext x; simp only [mem_preimage, mem_Ioi]; exact (div_lt_iff₀' hpos).symm
    rw [heq]
    exact hf.isOpen_preimage (y / a)

/-- Under `WeaklyContinuousDPModel`, for every bounded lower semicontinuous
$v : \mathcal{I} \to \mathbb{R}$ and $\alpha \ge 0$, the Bellman image $(\mathcal{B} v)(I) =
\inf_{u \in \mathcal{U}} \{g(I, u) + \alpha \int_{\mathcal{I}} v(I')\,\mathcal{K}(dI' \mid I,
u)\}$ is lower semicontinuous on $\mathcal{I}$. -/
theorem lowerSemicontinuous_rawBellmanOp [Nonempty 𝒰]
    {g : InfoSpace Part → 𝒰 → ℝ} {K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)}
    [IsMarkovKernel K] (wdp : WeaklyContinuousDPModel Part g K)
    {α : ℝ} (hα₀ : 0 ≤ α) {v : InfoSpace Part → ℝ} (hv_lsc : LowerSemicontinuous v)
    (hv_bdd : ∃ M : ℝ, ∀ I, |v I| ≤ M) :
    LowerSemicontinuous (rawBellmanOp g K α v) := by
  have := wdp.compact_𝒰
  let Q_v : InfoSpace Part → 𝒰 → ℝ := fun I u ↦ g I u + α * ∫ I', v I' ∂K (I, u)
  have hQ_lsc : LowerSemicontinuous (Function.uncurry Q_v) :=
    wdp.lowerSemicontinuous_g.add
      (lowerSemicontinuous_const_mul hα₀
        (lowerSemicontinuous_integral_infoKernel wdp.weaklyContinuous_K hv_lsc hv_bdd))
  let F_v : InfoSpace Part → 𝒰 → ℝ := fun I u ↦ -Q_v I u
  have hF_usc : UpperSemicontinuous (Function.uncurry F_v) := hQ_lsc.neg
  let Γ : InfoSpace Part → Set 𝒰 := fun _ ↦ Set.univ
  have hΓ_uhc : UpperHemicontinuous Γ :=
    upperHemicontinuous_iff.mpr fun _ _ ht ↦ Filter.Eventually.of_forall fun _ ↦ ht
  have hsup_usc : UpperSemicontinuous (correspondenceSup Γ F_v) :=
    upperSemicontinuous_correspondenceSup (fun _ ↦ Set.univ_nonempty) (fun _ ↦ isCompact_univ)
      hΓ_uhc hF_usc
  have hrel : rawBellmanOp g K α v = fun I ↦ -correspondenceSup Γ F_v I := by
    ext I
    have hbdd : BddAbove (F_v I '' Γ I) :=
      ((upperSemicontinuousOn_slice_of_upperSemicontinuousOn_graph
        (hF_usc.upperSemicontinuousOn _) I).bddAbove_of_isCompact isCompact_univ)
    have hbdd_below : BddBelow (Set.range (Q_v I)) := by
      obtain ⟨M_sup, hM_sup⟩ := hbdd
      refine ⟨-M_sup, ?_⟩
      rintro _ ⟨u, rfl⟩
      have hu := hM_sup ⟨u, mem_univ u, rfl⟩
      dsimp only [F_v] at hu
      linarith
    refine le_antisymm ?_ ?_
    · have hle : correspondenceSup Γ F_v I ≤ -rawBellmanOp g K α v I :=
        correspondenceSup_le_of_forall_le (Γ := Γ) (F := F_v) (x := I) Set.univ_nonempty
          fun u _ ↦ by
            have hinf : rawBellmanOp g K α v I ≤ Q_v I u := ciInf_le hbdd_below u
            dsimp only [F_v]
            linarith [hinf]
      linarith
    · refine le_ciInf fun u ↦ ?_
      have hu := le_correspondenceSup_of_mem_of_bddAbove hbdd (mem_univ u)
      dsimp only [F_v] at hu
      linarith
  rw [hrel]
  exact hsup_usc.neg

private theorem exists_lsc_bellmanFixedPoint [Nonempty 𝒰]
    {g : InfoSpace Part → 𝒰 → ℝ} {K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)}
    [IsMarkovKernel K] (wdp : WeaklyContinuousDPModel Part g K)
    {C_g : ℝ} (hC_g : 0 ≤ C_g) (hg_le : ∀ I u, |g I u| ≤ C_g)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    ∃ V : BoundedBorelMap (InfoSpace Part) ℝ,
      LowerSemicontinuous V ∧ ∀ I : InfoSpace Part, rawBellmanOp g K α V I = V I := by
  let LSC : Set (BoundedBorelMap (InfoSpace Part) ℝ) := {v | LowerSemicontinuous v}
  have hLSC_closed : IsClosed LSC := isClosed_setOf_lowerSemicontinuous
  have : CompleteSpace LSC := hLSC_closed.completeSpace_coe
  have : Nonempty LSC := ⟨⟨0, lowerSemicontinuous_const⟩⟩
  let T : LSC → LSC := fun v ↦
    let hlsc := lowerSemicontinuous_rawBellmanOp wdp hα₀ v.2
      ⟨‖v.1‖, fun I ↦ by rw [← Real.norm_eq_abs]; exact v.1.norm_coe_le_norm I⟩
    ⟨BoundedBorelMap.ofFunction (rawBellmanOp g K α v.1) hlsc.measurable
      ⟨C_g + α * ‖v.1‖, by positivity, fun I ↦ by
        rw [Real.norm_eq_abs]; exact abs_rawBellmanOp_le hg_le hα₀ v.1 I⟩,
      by
        change LowerSemicontinuous _
        convert hlsc using 1
        ext I
        exact BoundedBorelMap.ofFunction_apply _ _ _ I⟩
  have hT_apply : ∀ (v : LSC) (I : InfoSpace Part), (T v).1 I = rawBellmanOp g K α v.1 I :=
    fun v I ↦ BoundedBorelMap.ofFunction_apply _ _ _ I
  let α_nn : ℝ≥0 := ⟨α, hα₀⟩
  have hT_contr : ContractingWith α_nn T := by
    refine ⟨NNReal.coe_lt_coe.mp hα₁, lipschitzWith_iff_dist_le_mul.mpr fun v w ↦ ?_⟩
    have hd₁ : dist (T v) (T w) = ‖(T v).1 - (T w).1‖ :=
      (Subtype.dist_eq (T v) (T w)).trans (dist_eq_norm (T v).1 (T w).1)
    have hd₂ : dist v w = ‖v.1 - w.1‖ :=
      (Subtype.dist_eq v w).trans (dist_eq_norm v.1 w.1)
    have hcoe : (α_nn : ℝ) = α := rfl
    rw [hd₁, hd₂, hcoe]
    refine (BoundedBorelMap.norm_le (f := (T v).1 - (T w).1)
      (mul_nonneg hα₀ (norm_nonneg (v.1 - w.1)))).mpr fun I ↦ ?_
    rw [BoundedBorelMap.sub_apply, hT_apply v I, hT_apply w I, Real.norm_eq_abs, abs_sub_le_iff]
    exact ⟨rawBellmanOp_sub_le hg_le hα₀ v.1 w.1 I,
      by rw [norm_sub_rev]; exact rawBellmanOp_sub_le hg_le hα₀ w.1 v.1 I⟩
  let v_fix := hT_contr.fixedPoint T
  refine ⟨v_fix.1, v_fix.2, fun I ↦ ?_⟩
  rw [← hT_apply v_fix I, hT_contr.fixedPoint_isFixedPt]

variable [PolishSpace 𝒰] [BorelSpace 𝒰] [Nonempty 𝒰]

private theorem exists_lsc_optimalDiscountedValue_and_selector
    {g : InfoSpace Part → 𝒰 → ℝ} {K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)}
    [IsMarkovKernel K] (wdp : WeaklyContinuousDPModel Part g K)
    {C_g : ℝ} (hC_g : 0 ≤ C_g) (hg_le : ∀ I u, |g I u| ≤ C_g)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    ∃ (V : BoundedBorelMap (InfoSpace Part) ℝ) (f_star : StationaryDeterministicPolicy Part 𝒰),
      LowerSemicontinuous V ∧
      (∀ I : InfoSpace Part, rawBellmanOp g K α V I = V I) ∧
      (∀ I : InfoSpace Part, V I = optimalDiscountedValue g K α I) ∧
      (∀ I : InfoSpace Part,
        g I (f_star.selector I) + α * ∫ I', V I' ∂K (I, f_star.selector I) = V I) := by
  have : StandardBorelSpace 𝒰 := standardBorel_of_polish
  obtain ⟨V, hV_lsc, hV_fix⟩ := exists_lsc_bellmanFixedPoint wdp hC_g hg_le hα₀ hα₁
  have := wdp.compact_𝒰
  let Q_star : InfoSpace Part → 𝒰 → ℝ := fun I u ↦ g I u + α * ∫ I', V I' ∂K (I, u)
  have hQ_lsc : LowerSemicontinuous (Function.uncurry Q_star) :=
    wdp.lowerSemicontinuous_g.add
      (lowerSemicontinuous_const_mul hα₀
        (lowerSemicontinuous_integral_infoKernel wdp.weaklyContinuous_K hV_lsc
          ⟨‖V‖, fun I ↦ by rw [← Real.norm_eq_abs]; exact V.norm_coe_le_norm I⟩))
  let F_star : InfoSpace Part → 𝒰 → ℝ := fun I u ↦ -Q_star I u
  have hF_usc : UpperSemicontinuous (Function.uncurry F_star) := hQ_lsc.neg
  let Γ : InfoSpace Part → Set 𝒰 := fun _ ↦ Set.univ
  have hΓ_uhc : UpperHemicontinuous Γ :=
    upperHemicontinuous_iff.mpr fun _ _ ht ↦ Filter.Eventually.of_forall fun _ ↦ ht
  obtain ⟨σ, hσ_meas, hσ_max, _, _⟩ :=
    MeasureTheory.exists_measurable_mem_argmaxCorrespondence_of_upperSemicontinuous
      (fun _ ↦ Set.univ_nonempty) (fun _ ↦ isCompact_univ) hΓ_uhc hF_usc
  have hbdd_below : ∀ I : InfoSpace Part, BddBelow (Set.range (Q_star I)) := fun I ↦
    ⟨-(C_g + α * ‖V‖), by
      rintro _ ⟨u, rfl⟩; exact neg_le_of_abs_le (abs_actionBellman_le' hg_le hα₀ V I u)⟩
  let f_star : StationaryDeterministicPolicy Part 𝒰 :=
    { selector := σ, measurable_selector := hσ_meas }
  have hf_sel_V : ∀ I : InfoSpace Part,
      g I (f_star.selector I) + α * ∫ I', V I' ∂K (I, f_star.selector I) = V I := fun I ↦ by
    have hle : Q_star I (σ I) ≤ rawBellmanOp g K α V I :=
      le_ciInf fun u ↦ by
        have hmax : F_star I u ≤ F_star I (σ I) := isMaxOn_iff.mp (hσ_max I).2 u (mem_univ u)
        dsimp only [F_star] at hmax
        linarith
    exact (le_antisymm hle (ciInf_le (hbdd_below I) (σ I))).trans (hV_fix I)
  have hV_eq_Vstar : ∀ I : InfoSpace Part, V I = optimalDiscountedValue g K α I := fun I ↦ by
    have h1 := lsc_fixedPoint_le_optimalDiscountedValue wdp.lowerSemicontinuous_g.measurable
      hg_le hα₀ hα₁ V hV_fix I
    have h2 := optimalDiscountedValue_le_policyDiscountedCost
      wdp.lowerSemicontinuous_g.measurable hC_g hg_le K hα₀ hα₁ f_star.toRandomizedHistoryPolicy I
    have h3 := policyDiscountedCost_eq_of_stationarySelector wdp.lowerSemicontinuous_g.measurable
      hg_le hα₀ hα₁ V f_star hf_sel_V I
    linarith
  exact ⟨V, f_star, hV_lsc, hV_fix, hV_eq_Vstar, hf_sel_V⟩

/-- Under `WeaklyContinuousDPModel`, boundedness of $g$, and $0 \le \alpha < 1$, the optimal
value function $V^*$ is lower semicontinuous on $\mathcal{I}$. -/
theorem lowerSemicontinuous_optimalDiscountedValue
    {g : InfoSpace Part → 𝒰 → ℝ} {K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)}
    [IsMarkovKernel K] (wdp : WeaklyContinuousDPModel Part g K)
    {C_g : ℝ} (hC_g : 0 ≤ C_g) (hg_le : ∀ I u, |g I u| ≤ C_g)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    LowerSemicontinuous (optimalDiscountedValue g K α) := by
  obtain ⟨V, _, hV_lsc, _, hV_eq, _⟩ :=
    exists_lsc_optimalDiscountedValue_and_selector wdp hC_g hg_le hα₀ hα₁
  rwa [show optimalDiscountedValue g K α = ⇑V from funext fun I ↦ (hV_eq I).symm]

/-- On Polish Borel state and action spaces $\mathcal{X}, \mathcal{U}$ with $\mathcal{U}$
nonempty, under boundedness of $g$ and `WeaklyContinuousDPModel`, the optimal value $V^*$ is the
unique bounded Borel solution of $V = \mathcal{B} V$ and there exists a Borel measurable
stationary deterministic policy $f^* : \mathcal{I} \to \mathcal{U}$ attaining both the pointwise
Bellman minimum and $J_{f^*}(I) = V^*(I)$ for all $I \in \mathcal{I}$. -/
theorem exists_stationaryDeterministicPolicy_optimal
    {g : InfoSpace Part → 𝒰 → ℝ} {K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)}
    [IsMarkovKernel K] (wdp : WeaklyContinuousDPModel Part g K)
    {C_g : ℝ} (hC_g : 0 ≤ C_g) (hg_le : ∀ I u, |g I u| ≤ C_g)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    (∀ I : InfoSpace Part,
      optimalDiscountedValue g K α I = rawBellmanOp g K α (optimalDiscountedValue g K α) I) ∧
    (∀ W : BoundedBorelMap (InfoSpace Part) ℝ,
      (∀ I : InfoSpace Part, W I = rawBellmanOp g K α W I) ↔
        ∀ I : InfoSpace Part, W I = optimalDiscountedValue g K α I) ∧
    ∃ f_star : StationaryDeterministicPolicy Part 𝒰,
      (∀ I : InfoSpace Part,
        optimalDiscountedValue g K α I =
          g I (f_star.selector I) +
            α * ∫ I', optimalDiscountedValue g K α I' ∂K (I, f_star.selector I)) ∧
      (∀ I : InfoSpace Part,
        policyDiscountedCost g K α f_star.toRandomizedHistoryPolicy I =
          optimalDiscountedValue g K α I) := by
  have : StandardBorelSpace 𝒰 := standardBorel_of_polish
  obtain ⟨V, f_star, _, hV_fix, hV_eq_Vstar, hf_sel_V⟩ :=
    exists_lsc_optimalDiscountedValue_and_selector wdp hC_g hg_le hα₀ hα₁
  have hfun : optimalDiscountedValue g K α = ⇑V := funext fun I ↦ (hV_eq_Vstar I).symm
  refine ⟨fun I ↦ ?_, fun W ↦ ?_, ⟨f_star, fun I ↦ ?_, fun I ↦ ?_⟩⟩
  · rw [hfun, hV_fix I]
  · constructor
    · intro hW I
      have hnorm : ‖W - V‖ ≤ α * ‖W - V‖ := by
        refine (BoundedBorelMap.norm_le (by positivity)).mpr fun I' ↦ ?_
        rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs, abs_sub_le_iff]
        refine ⟨?_, ?_⟩
        · rw [hW I', ← hV_fix I']
          exact rawBellmanOp_sub_le hg_le hα₀ W V I'
        · rw [← hV_fix I', hW I', norm_sub_rev]
          exact rawBellmanOp_sub_le hg_le hα₀ V W I'
      have h0 : ‖W - V‖ = 0 := by nlinarith [norm_nonneg (W - V)]
      have hWV : W = V := sub_eq_zero.mp (norm_eq_zero.mp h0)
      rw [hWV, hV_eq_Vstar I]
    · intro hW I
      have hWV : W = V := BoundedBorelMap.ext fun I' ↦ (hW I').trans (hV_eq_Vstar I').symm
      rw [hWV, hV_fix I]
  · rw [hfun]
    exact (hf_sel_V I).symm
  · rw [hfun]
    exact policyDiscountedCost_eq_of_stationarySelector wdp.lowerSemicontinuous_g.measurable
      hg_le hα₀ hα₁ V f_star hf_sel_V I

/-- Specialization of stationary deterministic policy optimality to the filtered stage cost
$g = \mathrm{filteredCost}\; c$ and information kernel $\mathcal{K} = \mathrm{infoKernel}\;
\mathrm{Part}\; Q\; Z$ under `BoundedStageCost c` and `WeaklyContinuousDPModel`. -/
theorem exists_stationaryDeterministicPolicy_optimal_filteredCost
    (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) {c : 𝒳 × 𝒰 → ℝ} (hc : BoundedStageCost c)
    (wdp : WeaklyContinuousDPModel Part (filteredCost c) (infoKernel Part Q Z))
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    (∀ I : InfoSpace Part,
      optimalDiscountedValue (filteredCost c) (infoKernel Part Q Z) α I =
        rawBellmanOp (filteredCost c) (infoKernel Part Q Z) α
          (optimalDiscountedValue (filteredCost c) (infoKernel Part Q Z) α) I) ∧
    (∀ W : BoundedBorelMap (InfoSpace Part) ℝ,
      (∀ I : InfoSpace Part, W I = rawBellmanOp (filteredCost c) (infoKernel Part Q Z) α W I) ↔
        ∀ I : InfoSpace Part,
          W I = optimalDiscountedValue (filteredCost c) (infoKernel Part Q Z) α I) ∧
    ∃ f_star : StationaryDeterministicPolicy Part 𝒰,
      (∀ I : InfoSpace Part,
        optimalDiscountedValue (filteredCost c) (infoKernel Part Q Z) α I =
          filteredCost c I (f_star.selector I) +
            α * ∫ I', optimalDiscountedValue (filteredCost c) (infoKernel Part Q Z) α I'
              ∂infoKernel Part Q Z (I, f_star.selector I)) ∧
      (∀ I : InfoSpace Part,
        policyDiscountedCost (filteredCost c) (infoKernel Part Q Z) α
            f_star.toRandomizedHistoryPolicy I =
          optimalDiscountedValue (filteredCost c) (infoKernel Part Q Z) α I) :=
  exists_stationaryDeterministicPolicy_optimal
    wdp hc.bound_nonneg (abs_filteredCost_le hc) hα₀ hα₁

end StationaryOptimalPolicy

end Papers.arxiv_2608_13825
