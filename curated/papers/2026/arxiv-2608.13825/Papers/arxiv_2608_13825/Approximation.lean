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

public import Papers.arxiv_2608_13825.DiscountedBellman
public import Papers.arxiv_2608_13825.ProjectedFilter

/-!
# Approximate Bellman Operator and Discounted Value-Error Bounds

This module formalizes the approximate dynamic-programming operator and discounted value-error
estimates for the classwise projected information-state MDP under standard Lean axioms: the
projected one-stage cost $g_N((j, \mu), u) = g((j, \Pi_{N,j}\mu), u)$ and countable-action
measurable dynamic-programming models, the restricted supremum seminorm
$\|\cdot\|_{\infty,\mathcal{S}}$ and uniform reachable cost error $\varepsilon_N^g$, the
approximate Bellman contraction $\mathcal{B}_N$ and its unique fixed point $V_N^*$, the Bellman
perturbation error $\varepsilon_N^{\mathcal{B}}$ and value-kernel error
$\varepsilon_N^{\mathcal{K}}(v)$ with one-step perturbation bounds (without forward-invariance)
on any subset $\mathcal{S} \subseteq \mathcal{I}$, kernel forward invariance and restricted
contraction, and repaired abstract and projected-filter discounted value-error bounds with
asymptotic convergence.

## Main declarations

* `Papers.arxiv_2608_13825.projectedStageCost`,
  `Papers.arxiv_2608_13825.measurableDPModel_of_countable_action`,
  `Papers.arxiv_2608_13825.supNormOn`, `Papers.arxiv_2608_13825.stageCostApproxError`,
  `Papers.arxiv_2608_13825.approxBellmanOp`, `Papers.arxiv_2608_13825.approxBellmanFixedPoint`.
* `Papers.arxiv_2608_13825.bellmanPerturbationError`,
  `Papers.arxiv_2608_13825.valueKernelError`,
  `Papers.arxiv_2608_13825.bellmanPerturbationError_le_cost_add_kernel`,
  `Papers.arxiv_2608_13825.projected_errors_on_reachable`.
* `Papers.arxiv_2608_13825.IsKernelForwardInvariant`,
  `Papers.arxiv_2608_13825.supNormOn_bellmanOp_sub_le_of_forwardInvariant`,
  `Papers.arxiv_2608_13825.abstract_value_error_on_approxInvariant`,
  `Papers.arxiv_2608_13825.abstract_value_error_on_exactReachable`,
  `Papers.arxiv_2608_13825.projected_filter_value_error`,
  `Papers.arxiv_2608_13825.tendsto_supNormOn_approxBellmanFixedPoint_sub_zero`.

## Source correspondence

* Section 7.5–7.6 (,
  , ,
  , ,
  , ,
  , ,
  , ,
  , Theorem 8 ,
  Corollary 3 ) and Appendix D
  (, `arXiv:2608.13825v1`).

## Formalization Notes

In `arXiv:2608.13825v1`, Theorem 8 and Corollary 3 bound $\sup_{I \in \mathcal{R}} |V_N^*(I) -
V^*(I)|$
solely in terms of one-step errors over $\mathcal{R}$ without requiring $\mathcal{R}$ (or an
enclosing comparison domain $\mathcal{S} \supseteq \mathcal{R}$) to be forward-invariant under
$\mathcal{K}_N$ or $\mathcal{K}$; see `README.md#formalization-notes` and
`Papers/arxiv_2608_13825/ApproximationCounterexample.lean`. The sharp repaired bounds in this
module require forward invariance of the comparison domain under $\mathcal{K}_N$ (or forward
closure of $\mathcal{R}$ under $\mathcal{K}$).
-/

@[expose] public section

namespace Papers.arxiv_2608_13825

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ProbabilityTheory Topology
universe u

private theorem sSup_image_nonneg {α : Type*} {S : Set α} {f : α → ℝ}
    (hf0 : ∀ x ∈ S, 0 ≤ f x) (hbdd : BddAbove (f '' S)) : 0 ≤ sSup (f '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [image_empty, Real.sSup_empty]
  · exact (hf0 x hx).trans (le_csSup hbdd ⟨x, hx, rfl⟩)

private theorem sSup_image_le {α : Type*} {S : Set α} {f : α → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ x ∈ S, f x ≤ c) : sSup (f '' S) ≤ c := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [image_empty, Real.sSup_empty]; exact hc
  · refine csSup_le (hne.image f) ?_; rintro _ ⟨x, hx, rfl⟩; exact hf x hx

private theorem finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, add_apply, ih, Finset.sum_insert hi]

private theorem bddAbove_abs_image_of_le {α : Type*} (S : Set α) {f : α → ℝ} {B : ℝ}
    (hB : ∀ x ∈ S, |f x| ≤ B) : BddAbove ((fun x ↦ |f x|) '' S) :=
  ⟨B, by rintro _ ⟨x, hx, rfl⟩; exact hB x hx⟩

private theorem abs_integral_sub_integral_le_two_mul_norm {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {B : ℝ} {v : α → ℝ} (hv : Measurable v) (hv_le : ∀ x, |v x| ≤ B) :
    |∫ x, v x ∂μ - ∫ x, v x ∂ν| ≤ 2 * max B 0 := by
  have hbound : ∀ (η : Measure α), [IsProbabilityMeasure η] → |∫ x, v x ∂η| ≤ max B 0 := by
    intro η _
    have hInt : Integrable v η := Integrable.of_bound hv.aestronglyMeasurable (max B 0)
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact (hv_le x).trans (le_max_left B 0))
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans ((integral_mono hInt.norm
      (integrable_const (max B 0)) fun x ↦ by
        rw [Real.norm_eq_abs]; exact (hv_le x).trans (le_max_left B 0)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul]))
  exact (abs_sub _ _).trans ((add_le_add (hbound μ) (hbound ν)).trans_eq (two_mul _).symm)

/-! ### Projected one-stage cost and countable-action DP models -/

section ProjectedStageCost
variable {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] {m r : ℕ} {Part : ObservablePartition 𝒳 m r}

/-- Projected one-stage filtered cost $g_N((j, \mu), u) := g((j, \Pi_{N,j}\mu), u)$. -/
noncomputable def projectedStageCost (c : 𝒳 × 𝒰 → ℝ) (P_scheme : ClassProjectionScheme Part)
    (N : ℕ) (I : InfoSpace Part) (u : 𝒰) : ℝ :=
  filteredCost c
    (InfoSpace.mk' I.obsLabel (P_scheme.proj N I.obsLabel I.belief)
      (P_scheme.proj_obsClass_eq_one N I.obsLabel I.belief)) u

@[simp, grind =] theorem projectedStageCost_apply (c : 𝒳 × 𝒰 → ℝ)
    (P_scheme : ClassProjectionScheme Part) (N : ℕ) (I : InfoSpace Part) (u : 𝒰) :
    projectedStageCost c P_scheme N I u =
      ∫ x, c (x, u) ∂(P_scheme.proj N I.obsLabel I.belief : Measure 𝒳) := rfl

theorem abs_projectedStageCost_le [MeasurableSpace 𝒰] {c : 𝒳 × 𝒰 → ℝ} (hc : BoundedStageCost c)
    (P_scheme : ClassProjectionScheme Part) (N : ℕ) (I : InfoSpace Part) (u : 𝒰) :
    |projectedStageCost c P_scheme N I u| ≤ hc.bound := abs_filteredCost_le hc _ u

private def projInfoState (P_scheme : ClassProjectionScheme Part) (N : ℕ)
    (I : InfoSpace Part) : InfoSpace Part :=
  InfoSpace.mk' I.obsLabel (P_scheme.proj N I.obsLabel I.belief)
    (P_scheme.proj_obsClass_eq_one N I.obsLabel I.belief)

private theorem measurable_projInfoState (P_scheme : ClassProjectionScheme Part) (N : ℕ) :
    Measurable (projInfoState P_scheme N) := by
  refine InfoSpace.measurable_iff.mpr ⟨InfoSpace.measurable_obsLabel, ?_⟩
  have hm_pair : Measurable fun q : NonemptyObsClass Part × ProbabilityMeasure 𝒳 ↦
      P_scheme.proj N q.1 q.2 :=
    measurable_from_prod_countable_right fun j ↦ P_scheme.measurable_proj N j
  exact hm_pair.comp (InfoSpace.measurable_obsLabel.prodMk InfoSpace.measurable_belief)

/-- Joint Borel measurability of the projected one-stage cost $g_N$. -/
theorem measurable_projectedStageCost [MeasurableSpace 𝒰] {c : 𝒳 × 𝒰 → ℝ}
    (hc : BoundedStageCost c) (P_scheme : ClassProjectionScheme Part) (N : ℕ) :
    Measurable (Function.uncurry (projectedStageCost c P_scheme N : InfoSpace Part → 𝒰 → ℝ)) :=
  (measurable_filteredCost hc).comp ((measurable_projInfoState P_scheme N).prodMap measurable_id)

/-- Construct a `MeasurableDPModel` automatically whenever $\mathcal{U}$ is countable and
nonempty. -/
noncomputable def measurableDPModel_of_countable_action [MeasurableSpace 𝒰] [Countable 𝒰]
    [Nonempty 𝒰] (Part : ObservablePartition 𝒳 m r) {g : InfoSpace Part → 𝒰 → ℝ}
    (hg : Measurable (Function.uncurry g)) (bound : ℝ) (hbound : 0 ≤ bound)
    (habs : ∀ I u, |g I u| ≤ bound)
    (K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)) [IsMarkovKernel K] (α : ℝ) :
    MeasurableDPModel Part g K α :=
  MeasurableDPModel.ofMeasurable hg bound hbound habs fun v ↦
    Measurable.iInf fun u ↦
      (hg.comp (measurable_id.prodMk (@measurable_const _ _ _ _ u))).add
        (measurable_const.mul
          (((v.measurable.comp
            measurable_snd).stronglyMeasurable.integral_kernel_prod_right').measurable.comp
            (measurable_id.prodMk (@measurable_const _ _ _ _ u))))

/-- Canonical `MeasurableDPModel` for the exact filtered model $(g, \mathcal{K})$ with countable
nonempty action space $\mathcal{U}$. -/
noncomputable def exactMeasurableDPModel_of_countable_action [MeasurableSpace 𝒰] [Countable 𝒰]
    [Nonempty 𝒰] (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) {c : 𝒳 × 𝒰 → ℝ} (hc : BoundedStageCost c) (α : ℝ) :
    MeasurableDPModel Part (filteredCost c) (infoKernel Part Q Z) α :=
  measurableDPModel_of_countable_action Part (measurable_filteredCost hc) hc.bound hc.bound_nonneg
    (abs_filteredCost_le hc) (infoKernel Part Q Z) α

/-- Canonical `MeasurableDPModel` for the projected model $(g_N, \mathcal{K}_N)$ with countable
nonempty action space $\mathcal{U}$. -/
noncomputable def approxMeasurableDPModel_of_countable_action [MeasurableSpace 𝒰] [Countable 𝒰]
    [Nonempty 𝒰] (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (P_scheme : ClassProjectionScheme Part) (N : ℕ)
    {c : 𝒳 × 𝒰 → ℝ} (hc : BoundedStageCost c) (α : ℝ) :
    MeasurableDPModel Part (projectedStageCost c P_scheme N)
      (approxInfoKernel Part Q Z P_scheme N) α :=
  measurableDPModel_of_countable_action Part (measurable_projectedStageCost hc P_scheme N)
    hc.bound hc.bound_nonneg (abs_projectedStageCost_le hc P_scheme N)
    (approxInfoKernel Part Q Z P_scheme N) α

end ProjectedStageCost

/-! ### Restricted supremum seminorm and uniform reachable cost error -/

section SupNormAndStageCostError
variable {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] {m r : ℕ} {Part : ObservablePartition 𝒳 m r}

/-- Restricted supremum seminorm $\|f\|_{\infty,\mathcal{S}} = \sup_{I \in \mathcal{S}} |f(I)|$
on a subset $\mathcal{S} \subseteq \mathcal{I}$. -/
noncomputable def supNormOn (S : Set (InfoSpace Part)) (f : InfoSpace Part → ℝ) : ℝ :=
  sSup ((fun I ↦ |f I|) '' S)

theorem supNormOn_def (S : Set (InfoSpace Part)) (f : InfoSpace Part → ℝ) :
    supNormOn S f = sSup ((fun I ↦ |f I|) '' S) := rfl

@[simp] theorem supNormOn_empty (f : InfoSpace Part → ℝ) :
    supNormOn (∅ : Set (InfoSpace Part)) f = 0 := by simp [supNormOn]

theorem supNormOn_nonneg (S : Set (InfoSpace Part)) (f : InfoSpace Part → ℝ) :
    0 ≤ supNormOn S f := by
  by_cases hbdd : BddAbove ((fun I ↦ |f I|) '' S)
  · exact sSup_image_nonneg (fun _ _ ↦ abs_nonneg _) hbdd
  · rw [supNormOn, Real.sSup_of_not_bddAbove hbdd]

theorem abs_apply_le_supNormOn {S : Set (InfoSpace Part)} {f : InfoSpace Part → ℝ}
    (hbdd : BddAbove ((fun I ↦ |f I|) '' S)) {I : InfoSpace Part} (hI : I ∈ S) :
    |f I| ≤ supNormOn S f := le_csSup hbdd ⟨I, hI, rfl⟩

theorem abs_apply_le_supNormOn_of_le {S : Set (InfoSpace Part)} {f : InfoSpace Part → ℝ} {B : ℝ}
    (hB : ∀ I ∈ S, |f I| ≤ B) {I : InfoSpace Part} (hI : I ∈ S) :
    |f I| ≤ supNormOn S f := abs_apply_le_supNormOn (bddAbove_abs_image_of_le S hB) hI

theorem supNormOn_le {S : Set (InfoSpace Part)} {f : InfoSpace Part → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ I ∈ S, |f I| ≤ M) : supNormOn S f ≤ M := sSup_image_le hM hf

theorem supNormOn_le_iff {S : Set (InfoSpace Part)} {f : InfoSpace Part → ℝ}
    (hbdd : BddAbove ((fun I ↦ |f I|) '' S)) {M : ℝ} (hM : 0 ≤ M) :
    supNormOn S f ≤ M ↔ ∀ I ∈ S, |f I| ≤ M :=
  ⟨fun h _ hI ↦ (abs_apply_le_supNormOn hbdd hI).trans h, supNormOn_le hM⟩

theorem supNormOn_mono {S₁ S₂ : Set (InfoSpace Part)} (hsub : S₁ ⊆ S₂)
    {f : InfoSpace Part → ℝ} (hbdd : BddAbove ((fun I ↦ |f I|) '' S₂)) :
    supNormOn S₁ f ≤ supNormOn S₂ f :=
  supNormOn_le (supNormOn_nonneg S₂ f) fun _ hI ↦ abs_apply_le_supNormOn hbdd (hsub hI)

theorem supNormOn_add_le {S : Set (InfoSpace Part)} {f g : InfoSpace Part → ℝ}
    (hf : BddAbove ((fun I ↦ |f I|) '' S)) (hg : BddAbove ((fun I ↦ |g I|) '' S)) :
    supNormOn S (fun I ↦ f I + g I) ≤ supNormOn S f + supNormOn S g :=
  supNormOn_le (add_nonneg (supNormOn_nonneg S f) (supNormOn_nonneg S g)) fun I hI ↦
    (abs_add_le (f I) (g I)).trans
      (add_le_add (abs_apply_le_supNormOn hf hI) (abs_apply_le_supNormOn hg hI))

theorem supNormOn_sub_le {S : Set (InfoSpace Part)} {f g h : InfoSpace Part → ℝ}
    (hfg : BddAbove ((fun I ↦ |f I - g I|) '' S))
    (hgh : BddAbove ((fun I ↦ |g I - h I|) '' S)) :
    supNormOn S (fun I ↦ f I - h I) ≤
      supNormOn S (fun I ↦ f I - g I) + supNormOn S (fun I ↦ g I - h I) := by
  have heq : (fun I ↦ f I - h I) = fun I ↦ (f I - g I) + (g I - h I) :=
    funext fun I ↦ (sub_add_sub_cancel (f I) (g I) (h I)).symm
  rw [heq]; exact supNormOn_add_le hfg hgh

theorem bddAbove_abs_image_boundedInfoFn (S : Set (InfoSpace Part)) (v : BoundedInfoFn Part) :
    BddAbove ((fun I ↦ |v I|) '' S) :=
  bddAbove_abs_image_of_le S fun I _ ↦ by rw [← Real.norm_eq_abs]; exact v.norm_coe_le_norm I

theorem supNormOn_univ_boundedInfoFn (v : BoundedInfoFn Part) : supNormOn Set.univ v = ‖v‖ := by
  refine le_antisymm ?_ ?_
  · exact supNormOn_le (norm_nonneg v) fun I _ ↦ by
      rw [← Real.norm_eq_abs]; exact v.norm_coe_le_norm I
  · exact (BoundedBorelMap.norm_le (supNormOn_nonneg Set.univ v)).mpr fun I ↦ by
      rw [Real.norm_eq_abs]
      exact abs_apply_le_supNormOn (bddAbove_abs_image_boundedInfoFn Set.univ v) (Set.mem_univ I)

/-- Uniform one-stage cost approximation error
$\varepsilon_N^g(\mathcal{S}) = \sup_{I \in \mathcal{S},\, u \in \mathcal{U}}
|g_N(I, u) - g(I, u)|$. -/
noncomputable def stageCostApproxError (g g_N : InfoSpace Part → 𝒰 → ℝ)
    (S : Set (InfoSpace Part)) : ℝ :=
  sSup ((fun p : InfoSpace Part × 𝒰 ↦ |g_N p.1 p.2 - g p.1 p.2|) '' (S ×ˢ Set.univ))

theorem stageCostApproxError_def (g g_N : InfoSpace Part → 𝒰 → ℝ)
    (S : Set (InfoSpace Part)) :
    stageCostApproxError g g_N S =
      sSup ((fun p : InfoSpace Part × 𝒰 ↦ |g_N p.1 p.2 - g p.1 p.2|) '' (S ×ˢ Set.univ)) := rfl

theorem stageCostApproxError_nonneg (g g_N : InfoSpace Part → 𝒰 → ℝ)
    (S : Set (InfoSpace Part)) : 0 ≤ stageCostApproxError g g_N S := by
  by_cases hbdd :
      BddAbove ((fun p : InfoSpace Part × 𝒰 ↦ |g_N p.1 p.2 - g p.1 p.2|) '' (S ×ˢ Set.univ))
  · exact sSup_image_nonneg (fun _ _ ↦ abs_nonneg _) hbdd
  · rw [stageCostApproxError, Real.sSup_of_not_bddAbove hbdd]

theorem abs_stageCost_sub_le_stageCostApproxError {g g_N : InfoSpace Part → 𝒰 → ℝ}
    {S : Set (InfoSpace Part)}
    (hbdd : BddAbove ((fun p : InfoSpace Part × 𝒰 ↦ |g_N p.1 p.2 - g p.1 p.2|) '' (S ×ˢ Set.univ)))
    {I : InfoSpace Part} (hI : I ∈ S) (u : 𝒰) :
    |g_N I u - g I u| ≤ stageCostApproxError g g_N S :=
  le_csSup hbdd ⟨(I, u), ⟨hI, Set.mem_univ u⟩, rfl⟩

theorem stageCostApproxError_le {g g_N : InfoSpace Part → 𝒰 → ℝ}
    {S : Set (InfoSpace Part)} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ I ∈ S, ∀ u : 𝒰, |g_N I u - g I u| ≤ M) :
    stageCostApproxError g g_N S ≤ M := sSup_image_le hM fun p ⟨hI, _⟩ ↦ h p.1 hI p.2

theorem stageCostApproxError_mono {g g_N : InfoSpace Part → 𝒰 → ℝ}
    {S₁ S₂ : Set (InfoSpace Part)} (hsub : S₁ ⊆ S₂)
    (hbdd : BddAbove
      ((fun p : InfoSpace Part × 𝒰 ↦ |g_N p.1 p.2 - g p.1 p.2|) '' (S₂ ×ˢ Set.univ))) :
    stageCostApproxError g g_N S₁ ≤ stageCostApproxError g g_N S₂ :=
  stageCostApproxError_le (stageCostApproxError_nonneg g g_N S₂) fun _ hI u ↦
    abs_stageCost_sub_le_stageCostApproxError hbdd (hsub hI) u

end SupNormAndStageCostError

/-! ### Approximate Bellman operator and value equation -/

section ApproxBellman
variable {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] {m r : ℕ}
  {Part : ObservablePartition 𝒳 m r} {g_N : InfoSpace Part → 𝒰 → ℝ}
  {K_N : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)} [IsMarkovKernel K_N] {α : ℝ}

/-- Approximate Bellman operator $\mathcal{B}_N : B_b(\mathcal{I}) \to B_b(\mathcal{I})$. -/
noncomputable def approxBellmanOp (dp_N : MeasurableDPModel Part g_N K_N α)
    (v : BoundedInfoFn Part) : BoundedInfoFn Part := bellmanOp dp_N v

@[simp, grind =] theorem approxBellmanOp_apply (dp_N : MeasurableDPModel Part g_N K_N α)
    (v : BoundedInfoFn Part) (I : InfoSpace Part) :
    approxBellmanOp dp_N v I = rawBellmanOp g_N K_N α v I := bellmanOp_apply dp_N v I

theorem norm_approxBellmanOp_sub_le (dp_N : MeasurableDPModel Part g_N K_N α) (hα₀ : 0 ≤ α)
    [Nonempty 𝒰] (v w : BoundedInfoFn Part) :
    ‖approxBellmanOp dp_N v - approxBellmanOp dp_N w‖ ≤ α * ‖v - w‖ :=
  norm_bellmanOp_sub_le dp_N hα₀ v w

theorem contractingWith_approxBellmanOp (dp_N : MeasurableDPModel Part g_N K_N α) (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) [Nonempty 𝒰] : ContractingWith (⟨α, hα₀⟩ : ℝ≥0) (approxBellmanOp dp_N) :=
  contractingWith_bellmanOp dp_N hα₀ hα₁

/-- Unique bounded fixed point $V_N^* \in B_b(\mathcal{I})$ of $\mathcal{B}_N$. -/
noncomputable def approxBellmanFixedPoint (dp_N : MeasurableDPModel Part g_N K_N α)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) [Nonempty 𝒰] : BoundedInfoFn Part :=
  bellmanFixedPoint dp_N hα₀ hα₁

@[simp] theorem approxBellmanOp_approxBellmanFixedPoint
    (dp_N : MeasurableDPModel Part g_N K_N α) (hα₀ : 0 ≤ α) (hα₁ : α < 1) [Nonempty 𝒰] :
    approxBellmanOp dp_N (approxBellmanFixedPoint dp_N hα₀ hα₁) =
      approxBellmanFixedPoint dp_N hα₀ hα₁ := bellmanOp_bellmanFixedPoint dp_N hα₀ hα₁

theorem eq_approxBellmanFixedPoint_of_fixedPoint (dp_N : MeasurableDPModel Part g_N K_N α)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) [Nonempty 𝒰] {v : BoundedInfoFn Part}
    (hv : approxBellmanOp dp_N v = v) : v = approxBellmanFixedPoint dp_N hα₀ hα₁ :=
  eq_bellmanFixedPoint_of_fixedPoint dp_N hα₀ hα₁ hv

theorem existsUnique_approxBellmanFixedPoint (dp_N : MeasurableDPModel Part g_N K_N α)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) [Nonempty 𝒰] :
    ∃! v : BoundedInfoFn Part, approxBellmanOp dp_N v = v :=
  existsUnique_bellmanFixedPoint dp_N hα₀ hα₁

theorem norm_approxBellmanFixedPoint_le (dp_N : MeasurableDPModel Part g_N K_N α)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) [Nonempty 𝒰] :
    ‖approxBellmanFixedPoint dp_N hα₀ hα₁‖ ≤ dp_N.bound / (1 - α) :=
  norm_bellmanFixedPoint_le dp_N hα₀ hα₁

end ApproxBellman

/-! ### Bellman perturbation error, kernel value error, and one-step perturbation bounds -/

section PerturbationBounds
variable {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] {m r : ℕ}
  {Part : ObservablePartition 𝒳 m r}

/-- Uniform Bellman operator perturbation error
$\varepsilon_N^{\mathcal{B}}(\mathcal{S}) = \sup_{I \in \mathcal{S}}
|(\mathcal{B}_N v)(I) - (\mathcal{B} v)(I)|$. -/
noncomputable def bellmanPerturbationError {g g_N : InfoSpace Part → 𝒰 → ℝ}
    {K K_N : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)}
    [IsMarkovKernel K] [IsMarkovKernel K_N] {α : ℝ}
    (dp : MeasurableDPModel Part g K α) (dp_N : MeasurableDPModel Part g_N K_N α)
    (S : Set (InfoSpace Part)) (v : BoundedInfoFn Part) : ℝ :=
  supNormOn S (fun I ↦ bellmanOp dp_N v I - bellmanOp dp v I)

theorem bellmanPerturbationError_nonneg {g g_N : InfoSpace Part → 𝒰 → ℝ}
    {K K_N : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)}
    [IsMarkovKernel K] [IsMarkovKernel K_N] {α : ℝ}
    (dp : MeasurableDPModel Part g K α) (dp_N : MeasurableDPModel Part g_N K_N α)
    (S : Set (InfoSpace Part)) (v : BoundedInfoFn Part) :
    0 ≤ bellmanPerturbationError dp dp_N S v := supNormOn_nonneg S _

theorem bellmanPerturbationError_mono {g g_N : InfoSpace Part → 𝒰 → ℝ}
    {K K_N : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)}
    [IsMarkovKernel K] [IsMarkovKernel K_N] {α : ℝ}
    (dp : MeasurableDPModel Part g K α) (dp_N : MeasurableDPModel Part g_N K_N α)
    {S₁ S₂ : Set (InfoSpace Part)} (hsub : S₁ ⊆ S₂) (v : BoundedInfoFn Part) :
    bellmanPerturbationError dp dp_N S₁ v ≤ bellmanPerturbationError dp dp_N S₂ v :=
  supNormOn_mono hsub (bddAbove_abs_image_boundedInfoFn S₂ (bellmanOp dp_N v - bellmanOp dp v))

/-- Uniform transition-kernel integration error
$\varepsilon_N^{\mathcal{K}}(v; \mathcal{S}) = \sup_{I \in \mathcal{S},\, u \in \mathcal{U}}
|\int_{\mathcal{I}} v(I')\,\mathcal{K}_N(dI' \mid I, u) -
\int_{\mathcal{I}} v(I')\,\mathcal{K}(dI' \mid I, u)|$. -/
noncomputable def valueKernelError (K K_N : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part))
    (S : Set (InfoSpace Part)) (v : InfoSpace Part → ℝ) : ℝ :=
  sSup ((fun p : InfoSpace Part × 𝒰 ↦ |∫ I', v I' ∂K_N p - ∫ I', v I' ∂K p|) '' (S ×ˢ Set.univ))

theorem valueKernelError_nonneg (K K_N : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part))
    (S : Set (InfoSpace Part)) (v : InfoSpace Part → ℝ) :
    0 ≤ valueKernelError K K_N S v := by
  by_cases hbdd : BddAbove
      ((fun p : InfoSpace Part × 𝒰 ↦ |∫ I', v I' ∂K_N p - ∫ I', v I' ∂K p|) '' (S ×ˢ Set.univ))
  · exact sSup_image_nonneg (fun _ _ ↦ abs_nonneg _) hbdd
  · rw [valueKernelError, Real.sSup_of_not_bddAbove hbdd]

theorem valueKernelError_le {K K_N : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)}
    {S : Set (InfoSpace Part)} {v : InfoSpace Part → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ I ∈ S, ∀ u : 𝒰, |∫ I', v I' ∂K_N (I, u) - ∫ I', v I' ∂K (I, u)| ≤ M) :
    valueKernelError K K_N S v ≤ M := sSup_image_le hM fun p ⟨hI, _⟩ ↦ h p.1 hI p.2

theorem valueKernelError_mono {K K_N : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)}
    {S₁ S₂ : Set (InfoSpace Part)} (hsub : S₁ ⊆ S₂) {v : InfoSpace Part → ℝ}
    (hbdd : BddAbove
      ((fun p : InfoSpace Part × 𝒰 ↦ |∫ I', v I' ∂K_N p - ∫ I', v I' ∂K p|) '' (S₂ ×ˢ Set.univ))) :
    valueKernelError K K_N S₁ v ≤ valueKernelError K K_N S₂ v :=
  valueKernelError_le (valueKernelError_nonneg K K_N S₂ v) fun I hI u ↦
    le_csSup hbdd ⟨(I, u), ⟨hsub hI, Set.mem_univ u⟩, rfl⟩

/-- Unconditional decomposition of the one-step Bellman perturbation error on any subset
$\mathcal{S} \subseteq \mathcal{I}$:
$\varepsilon_N^{\mathcal{B}}(v; \mathcal{S}) \le \varepsilon_N^g(\mathcal{S}) +
\alpha \varepsilon_N^{\mathcal{K}}(v; \mathcal{S})$. -/
theorem bellmanPerturbationError_le_cost_add_kernel {g g_N : InfoSpace Part → 𝒰 → ℝ}
    {K K_N : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)}
    [IsMarkovKernel K] [IsMarkovKernel K_N] {α : ℝ}
    (dp : MeasurableDPModel Part g K α) (dp_N : MeasurableDPModel Part g_N K_N α)
    (hα₀ : 0 ≤ α) [Nonempty 𝒰] (S : Set (InfoSpace Part)) (v : BoundedInfoFn Part) :
    bellmanPerturbationError dp dp_N S v ≤
      stageCostApproxError g g_N S + α * valueKernelError K K_N S v := by
  have hbdd_g :
      BddAbove ((fun p : InfoSpace Part × 𝒰 ↦ |g_N p.1 p.2 - g p.1 p.2|) '' (S ×ˢ Set.univ)) :=
    bddAbove_abs_image_of_le (S ×ˢ Set.univ) fun p _ ↦
      (abs_sub _ _).trans (add_le_add (dp_N.abs_g_le p.1 p.2) (dp.abs_g_le p.1 p.2))
  have hbdd_K : BddAbove ((fun p : InfoSpace Part × 𝒰 ↦
      |∫ I', v I' ∂K_N p - ∫ I', v I' ∂K p|) '' (S ×ˢ Set.univ)) :=
    bddAbove_abs_image_of_le (S ×ˢ Set.univ) fun p _ ↦
      (abs_integral_sub_integral_le_two_mul_norm (K_N p) (K p) v.measurable
        (fun I' ↦ by rw [← Real.norm_eq_abs]; exact v.norm_coe_le_norm I')).trans_eq
        (by rw [max_eq_left (norm_nonneg v)])
  set M := stageCostApproxError g g_N S + α * valueKernelError K K_N S v
  have hM : 0 ≤ M := add_nonneg (stageCostApproxError_nonneg g g_N S)
    (mul_nonneg hα₀ (valueKernelError_nonneg K K_N S v))
  refine supNormOn_le hM fun I hI ↦ abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · suffices h : bellmanOp dp_N v I - M ≤ bellmanOp dp v I by linarith
    refine le_bellmanOp dp v fun u ↦ ?_
    have hg_u : g_N I u - g I u ≤ stageCostApproxError g g_N S :=
      (le_abs_self _).trans (abs_stageCost_sub_le_stageCostApproxError hbdd_g hI u)
    have hK_u : ∫ I', v I' ∂K_N (I, u) - ∫ I', v I' ∂K (I, u) ≤ valueKernelError K K_N S v :=
      (le_abs_self _).trans (le_csSup hbdd_K ⟨(I, u), ⟨hI, Set.mem_univ u⟩, rfl⟩)
    linarith [bellmanOp_le dp_N v I u, mul_le_mul_of_nonneg_left hK_u hα₀]
  · suffices h : bellmanOp dp v I - M ≤ bellmanOp dp_N v I by linarith
    refine le_bellmanOp dp_N v fun u ↦ ?_
    have hg_u : g I u - g_N I u ≤ stageCostApproxError g g_N S := by
      rw [← neg_sub]
      exact (neg_le_abs _).trans (abs_stageCost_sub_le_stageCostApproxError hbdd_g hI u)
    have hK_u : ∫ I', v I' ∂K (I, u) - ∫ I', v I' ∂K_N (I, u) ≤ valueKernelError K K_N S v := by
      rw [← neg_sub]
      exact (neg_le_abs _).trans (le_csSup hbdd_K ⟨(I, u), ⟨hI, Set.mem_univ u⟩, rfl⟩)
    linarith [bellmanOp_le dp v I u, mul_le_mul_of_nonneg_left hK_u hα₀]

/-- Every bounded measurable stage cost induces a classwise total-variation Lipschitz filtered
cost with constant $2 C_c$. -/
theorem isClasswiseTVLipschitz_filteredCost_of_boundedStageCost {c : 𝒳 × 𝒰 → ℝ}
    (hc : BoundedStageCost c) (u : 𝒰) :
    IsClasswiseTVLipschitz (2 * hc.bound) (fun I : InfoSpace Part ↦ filteredCost c I u) := by
  refine ⟨mul_nonneg zero_le_two hc.bound_nonneg, fun I₁ I₂ _ ↦ ?_⟩
  dsimp only; rw [filteredCost_apply, filteredCost_apply]
  exact abs_integral_sub_le_two_mul_tvProbDist I₁.belief I₂.belief
    (hc.measurable_c.comp measurable_prodMk_right) (fun x ↦ hc.abs_le x u)

section
omit [MeasurableSpace 𝒰]

/-- Unconditional stage-cost approximation error bound $\varepsilon_N^g(\mathcal{R}) \le
L_g\,\varepsilon_N^\Pi(\mathcal{R})$ on any belief family $\mathcal{R}$. -/
theorem stageCostApproxError_projectedStageCost_le {c : 𝒳 × 𝒰 → ℝ}
    (P_scheme : ClassProjectionScheme Part)
    (R : NonemptyObsClass Part → Set (ProbabilityMeasure 𝒳)) (N : ℕ) {L_g : ℝ}
    (hLg : 0 ≤ L_g)
    (hg_lip : ∀ u : 𝒰, IsClasswiseTVLipschitz L_g (fun I : InfoSpace Part ↦ filteredCost c I u)) :
    stageCostApproxError (filteredCost c) (projectedStageCost c P_scheme N)
      (ReachableInfoSet Part R) ≤ L_g * globalProjError P_scheme R N := by
  refine stageCostApproxError_le (mul_nonneg hLg (globalProjError_nonneg P_scheme R N))
    fun I hI u ↦ ?_
  let I_N : InfoSpace Part := InfoSpace.mk' I.obsLabel (P_scheme.proj N I.obsLabel I.belief)
    (P_scheme.proj_obsClass_eq_one N I.obsLabel I.belief)
  exact ((hg_lip u).2 I_N I rfl).trans
    (mul_le_mul_of_nonneg_left (tvProbDist_proj_le_globalProjError P_scheme R N hI) hLg)

end

/-- Unconditional kernel value-error bound $\varepsilon_N^{\mathcal{K}}(v; \mathcal{R}) \le
L_v\,\varepsilon_N^\Phi(\mathcal{R})$ on any belief family $\mathcal{R}$. -/
theorem valueKernelError_approxInfoKernel_le (Part : ObservablePartition 𝒳 m r)
    (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q] (Z : ZeroMassBranchReference Part)
    (P_scheme : ClassProjectionScheme Part)
    (R : NonemptyObsClass Part → Set (ProbabilityMeasure 𝒳)) (N : ℕ) {L_v : ℝ}
    {v : InfoSpace Part → ℝ} (hv_meas : Measurable v) (hv_lip : IsClasswiseTVLipschitz L_v v) :
    valueKernelError (infoKernel Part Q Z) (approxInfoKernel Part Q Z P_scheme N)
      (ReachableInfoSet Part R) v ≤ L_v * reachableFilterError Part Q Z P_scheme R N :=
  valueKernelError_le (mul_nonneg hv_lip.1 (reachableFilterError_nonneg Part Q Z P_scheme R N))
    fun _ hI u ↦ abs_integral_approxInfoKernel_sub_le Part Q Z P_scheme R N hv_meas hv_lip hI u

/-- Unconditional projected-filter error bounds on $\mathcal{R}$ for both stage cost and kernel
integration. -/
theorem projected_errors_on_reachable (Part : ObservablePartition 𝒳 m r)
    (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q] (Z : ZeroMassBranchReference Part)
    (P_scheme : ClassProjectionScheme Part)
    (R : NonemptyObsClass Part → Set (ProbabilityMeasure 𝒳)) (N : ℕ) {c : 𝒳 × 𝒰 → ℝ}
    {L_g L_v : ℝ} (hLg : 0 ≤ L_g)
    (hg_lip : ∀ u : 𝒰, IsClasswiseTVLipschitz L_g (fun I : InfoSpace Part ↦ filteredCost c I u))
    {v : InfoSpace Part → ℝ} (hv_meas : Measurable v) (hv_lip : IsClasswiseTVLipschitz L_v v) :
    stageCostApproxError (filteredCost c) (projectedStageCost c P_scheme N)
        (ReachableInfoSet Part R) ≤ L_g * globalProjError P_scheme R N ∧
      valueKernelError (infoKernel Part Q Z) (approxInfoKernel Part Q Z P_scheme N)
        (ReachableInfoSet Part R) v ≤ L_v * reachableFilterError Part Q Z P_scheme R N :=
  ⟨stageCostApproxError_projectedStageCost_le P_scheme R N hLg hg_lip,
    valueKernelError_approxInfoKernel_le Part Q Z P_scheme R N hv_meas hv_lip⟩

end PerturbationBounds

/-! ### Kernel forward invariance and restricted Bellman contraction -/

section ForwardInvarianceAndContraction
variable {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] {m r : ℕ}
  {Part : ObservablePartition 𝒳 m r}

/-- Forward invariance of $\mathcal{S} \subseteq \mathcal{I}$ under a transition kernel
$\mathcal{K}$: for every $I \in \mathcal{S}$ and $u \in \mathcal{U}$,
$\mathcal{K}(\mathcal{S} \mid I, u) = 1$. -/
def IsKernelForwardInvariant (K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part))
    (S : Set (InfoSpace Part)) : Prop :=
  ∀ I ∈ S, ∀ u : 𝒰, ∀ᵐ I' ∂K (I, u), I' ∈ S

theorem isKernelForwardInvariant_univ (K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)) :
    IsKernelForwardInvariant K Set.univ :=
  fun _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _

/-- Every set $\mathcal{S} \supseteq \mathcal{I}_N$ is forward-invariant under $\mathcal{K}_N$. -/
theorem isKernelForwardInvariant_approxInfoKernel_of_approxInfoSpace_subset
    [StandardBorelSpace 𝒳]
    (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (P_scheme : ClassProjectionScheme Part) (N : ℕ)
    {S : Set (InfoSpace Part)} (hsub : ApproxInfoSpace Part P_scheme.family N ⊆ S) :
    IsKernelForwardInvariant (approxInfoKernel Part Q Z P_scheme N) S := by
  intro I _ u
  rw [ae_iff, approxInfoKernel_toMeasure, finset_sum_measure_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply,
    indicator_of_notMem (not_not.mpr (hsub (approxInfoUpdate_mem_approxInfoSpace Part Q Z P_scheme
      N I u k))), mul_zero]

theorem isKernelForwardInvariant_approxInfoKernel_union_approxInfoSpace
    [StandardBorelSpace 𝒳]
    (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (P_scheme : ClassProjectionScheme Part) (N : ℕ)
    (S : Set (InfoSpace Part)) :
    IsKernelForwardInvariant (approxInfoKernel Part Q Z P_scheme N)
      (S ∪ ApproxInfoSpace Part P_scheme.family N) :=
  isKernelForwardInvariant_approxInfoKernel_of_approxInfoSpace_subset Part Q Z P_scheme N
    Set.subset_union_right

/-- Every forward-closed belief family induces an exact-kernel forward-invariant information
set. -/
theorem isKernelForwardInvariant_infoKernel_of_forwardClosed
    [StandardBorelSpace 𝒳]
    (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part)
    {R : NonemptyObsClass Part → Set (ProbabilityMeasure 𝒳)}
    (hclosed : IsForwardClosedBeliefFamily Part Q Z R) :
    IsKernelForwardInvariant (infoKernel Part Q Z) (ReachableInfoSet Part R) := by
  intro I hI u
  rw [ae_iff, infoKernel_toMeasure, finset_sum_measure_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases h0 : infoObsProb Part Q I u k = 0
  · simp [h0]
  · have hpos : 0 < infoObsProb Part Q I u k :=
      lt_of_le_of_ne (infoObsProb_nonneg Part Q I u k) (Ne.symm h0)
    have hmem : infoUpdate Part Q Z I u k ∈ ReachableInfoSet Part R :=
      hclosed.2 I.obsLabel I.belief hI u k hpos
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply, indicator_of_notMem (not_not.mpr hmem),
      mul_zero]

/-- Any belief family closed under positive-probability exact updates and level-$N$ projections
induces a $\mathcal{K}_N$-forward-invariant information set. -/
theorem isKernelForwardInvariant_approxInfoKernel_of_forwardClosed_and_proj
    [StandardBorelSpace 𝒳]
    (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (P_scheme : ClassProjectionScheme Part) (N : ℕ)
    {R : NonemptyObsClass Part → Set (ProbabilityMeasure 𝒳)}
    (hclosed : IsForwardClosedBeliefFamily Part Q Z R)
    (hproj : ∀ j μ, μ ∈ R j → P_scheme.proj N j μ ∈ R j) :
    IsKernelForwardInvariant (approxInfoKernel Part Q Z P_scheme N) (ReachableInfoSet Part R) := by
  intro I hI u
  rw [ae_iff, approxInfoKernel_toMeasure, finset_sum_measure_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases h0 : infoObsProb Part Q I u k = 0
  · simp [h0]
  · have hpos : 0 < infoObsProb Part Q I u k :=
      lt_of_le_of_ne (infoObsProb_nonneg Part Q I u k) (Ne.symm h0)
    have hmem : approxInfoUpdate Part Q Z P_scheme N I u k ∈ ReachableInfoSet Part R :=
      hproj k _ (hclosed.2 I.obsLabel I.belief hI u k hpos)
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply, indicator_of_notMem (not_not.mpr hmem),
      mul_zero]

/-- Restricted $\alpha$-contraction of any Bellman operator $\mathcal{B}'$ on a
$\mathcal{K}'$-forward-invariant subset $\mathcal{S} \subseteq \mathcal{I}$. -/
theorem supNormOn_bellmanOp_sub_le_of_forwardInvariant
    {g' : InfoSpace Part → 𝒰 → ℝ} {K' : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)}
    [IsMarkovKernel K'] {α : ℝ} (dp' : MeasurableDPModel Part g' K' α) (hα₀ : 0 ≤ α)
    [Nonempty 𝒰] {S : Set (InfoSpace Part)} (hinv : IsKernelForwardInvariant K' S)
    (v w : BoundedInfoFn Part) :
    supNormOn S (fun I ↦ bellmanOp dp' v I - bellmanOp dp' w I) ≤
      α * supNormOn S (fun I ↦ v I - w I) := by
  let D := supNormOn S (fun I ↦ v I - w I)
  have hD0 : 0 ≤ D := supNormOn_nonneg S _
  have hbdd : BddAbove ((fun I ↦ |v I - w I|) '' S) := bddAbove_abs_image_boundedInfoFn S (v - w)
  have hhalf : ∀ v₁ v₂ : BoundedInfoFn Part, (∀ I' ∈ S, v₁ I' - v₂ I' ≤ D) →
      ∀ I ∈ S, bellmanOp dp' v₁ I - bellmanOp dp' v₂ I ≤ α * D := by
    intro v₁ v₂ hle I hI
    suffices h : bellmanOp dp' v₁ I - α * D ≤ bellmanOp dp' v₂ I by linarith
    refine le_bellmanOp dp' v₂ fun u ↦ ?_
    have hint_le : ∫ I', v₁ I' ∂K' (I, u) - ∫ I', v₂ I' ∂K' (I, u) ≤ D := by
      rw [← integral_sub (v₁.integrable _) (v₂.integrable _)]
      exact (integral_mono_ae ((v₁.integrable _).sub (v₂.integrable _)) (integrable_const D)
        ((hinv I hI u).mono fun I' hI' ↦ hle I' hI')).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
    linarith [mul_le_mul_of_nonneg_left hint_le hα₀, bellmanOp_le dp' v₁ I u]
  refine supNormOn_le (mul_nonneg hα₀ hD0) fun I hI ↦ abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · exact hhalf v w (fun I' hI' ↦ (le_abs_self _).trans (abs_apply_le_supNormOn hbdd hI')) I hI
  · refine hhalf w v (fun I' hI' ↦ ?_) I hI
    rw [← neg_sub]; exact (neg_le_abs _).trans (abs_apply_le_supNormOn hbdd hI')

end ForwardInvarianceAndContraction

/-! ### Repaired abstract discounted value-error bounds -/

section AbstractValueError
variable {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] {m r : ℕ}
  {Part : ObservablePartition 𝒳 m r} {g g_N : InfoSpace Part → 𝒰 → ℝ}
  {K K_N : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)}
  [IsMarkovKernel K] [IsMarkovKernel K_N] {α : ℝ}

/-- Repaired abstract discounted value-error bound on any $\mathcal{K}_N$-forward-invariant
domain $\mathcal{S} \subseteq \mathcal{I}$:
$\|V_N^* - V^*\|_{\infty,\mathcal{S}} \le \frac{\varepsilon_N^{\mathcal{B}}(V^*; \mathcal{S})}
{1 - \alpha}$. -/
theorem abstract_value_error_on_approxInvariant
    (dp : MeasurableDPModel Part g K α) (dp_N : MeasurableDPModel Part g_N K_N α)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) [Nonempty 𝒰]
    {S : Set (InfoSpace Part)} (hinv : IsKernelForwardInvariant K_N S) :
    supNormOn S (fun I ↦ bellmanFixedPoint dp_N hα₀ hα₁ I - bellmanFixedPoint dp hα₀ hα₁ I) ≤
      bellmanPerturbationError dp dp_N S (bellmanFixedPoint dp hα₀ hα₁) / (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have heq :
      (fun I ↦ bellmanFixedPoint dp_N hα₀ hα₁ I - bellmanFixedPoint dp hα₀ hα₁ I) =
        fun I ↦ bellmanOp dp_N (bellmanFixedPoint dp_N hα₀ hα₁) I -
          bellmanOp dp (bellmanFixedPoint dp hα₀ hα₁) I :=
    funext fun I ↦ by rw [bellmanOp_bellmanFixedPoint, bellmanOp_bellmanFixedPoint]
  have htri :
      supNormOn S
          (fun I ↦ bellmanOp dp_N (bellmanFixedPoint dp_N hα₀ hα₁) I -
            bellmanOp dp (bellmanFixedPoint dp hα₀ hα₁) I) ≤
        supNormOn S
          (fun I ↦ bellmanOp dp_N (bellmanFixedPoint dp_N hα₀ hα₁) I -
            bellmanOp dp_N (bellmanFixedPoint dp hα₀ hα₁) I) +
          bellmanPerturbationError dp dp_N S (bellmanFixedPoint dp hα₀ hα₁) :=
    supNormOn_sub_le
      (bddAbove_abs_image_boundedInfoFn S
        (bellmanOp dp_N (bellmanFixedPoint dp_N hα₀ hα₁) -
          bellmanOp dp_N (bellmanFixedPoint dp hα₀ hα₁)))
      (bddAbove_abs_image_boundedInfoFn S
        (bellmanOp dp_N (bellmanFixedPoint dp hα₀ hα₁) -
          bellmanOp dp (bellmanFixedPoint dp hα₀ hα₁)))
  have hcon := supNormOn_bellmanOp_sub_le_of_forwardInvariant dp_N hα₀ hinv
    (bellmanFixedPoint dp_N hα₀ hα₁) (bellmanFixedPoint dp hα₀ hα₁)
  have hstep :
      supNormOn S (fun I ↦ bellmanFixedPoint dp_N hα₀ hα₁ I - bellmanFixedPoint dp hα₀ hα₁ I) ≤
        α * supNormOn S
          (fun I ↦ bellmanFixedPoint dp_N hα₀ hα₁ I - bellmanFixedPoint dp hα₀ hα₁ I) +
          bellmanPerturbationError dp dp_N S (bellmanFixedPoint dp hα₀ hα₁) := by
    conv_lhs => rw [heq]
    exact htri.trans (add_le_add_left hcon _)
  generalize hD :
    supNormOn S (fun I ↦ bellmanFixedPoint dp_N hα₀ hα₁ I - bellmanFixedPoint dp hα₀ hα₁ I) = D
  generalize hB : bellmanPerturbationError dp dp_N S (bellmanFixedPoint dp hα₀ hα₁) = B
  rw [hD, hB] at hstep
  rw [le_div_iff₀ h1α]; linarith

/-- Explicit $\varepsilon_N^{\mathcal{B}}$-parameterized form of
`abstract_value_error_on_approxInvariant`. -/
theorem abstract_value_error_on_approxInvariant_of_le
    (dp : MeasurableDPModel Part g K α) (dp_N : MeasurableDPModel Part g_N K_N α)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) [Nonempty 𝒰]
    {S : Set (InfoSpace Part)} (hinv : IsKernelForwardInvariant K_N S) {ε_B : ℝ}
    (hε : bellmanPerturbationError dp dp_N S (bellmanFixedPoint dp hα₀ hα₁) ≤ ε_B) :
    supNormOn S (fun I ↦ bellmanFixedPoint dp_N hα₀ hα₁ I - bellmanFixedPoint dp hα₀ hα₁ I) ≤
      ε_B / (1 - α) :=
  (abstract_value_error_on_approxInvariant dp dp_N hα₀ hα₁ hinv).trans
    (div_le_div_of_nonneg_right hε (sub_nonneg.mpr hα₁.le))

/-- Componentwise abstract discounted value-error bound on any $\mathcal{K}_N$-forward-invariant
domain $\mathcal{S} \subseteq \mathcal{I}$. -/
theorem general_value_error_on_approxInvariant
    (dp : MeasurableDPModel Part g K α) (dp_N : MeasurableDPModel Part g_N K_N α)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) [Nonempty 𝒰]
    {S : Set (InfoSpace Part)} (hinv : IsKernelForwardInvariant K_N S) :
    supNormOn S (fun I ↦ bellmanFixedPoint dp_N hα₀ hα₁ I - bellmanFixedPoint dp hα₀ hα₁ I) ≤
      (stageCostApproxError g g_N S +
        α * valueKernelError K K_N S (bellmanFixedPoint dp hα₀ hα₁)) / (1 - α) :=
  (abstract_value_error_on_approxInvariant dp dp_N hα₀ hα₁ hinv).trans
    (div_le_div_of_nonneg_right (bellmanPerturbationError_le_cost_add_kernel dp dp_N hα₀ S _)
      (sub_nonneg.mpr hα₁.le))

/-- Unconditional global supremum-norm discounted value-error bound on $\mathcal{I}$. -/
theorem norm_bellmanFixedPoint_sub_le
    (dp : MeasurableDPModel Part g K α) (dp_N : MeasurableDPModel Part g_N K_N α)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) [Nonempty 𝒰] :
    ‖bellmanFixedPoint dp_N hα₀ hα₁ - bellmanFixedPoint dp hα₀ hα₁‖ ≤
      (stageCostApproxError g g_N Set.univ +
        α * valueKernelError K K_N Set.univ (bellmanFixedPoint dp hα₀ hα₁)) / (1 - α) := by
  have heq : (⇑(bellmanFixedPoint dp_N hα₀ hα₁ - bellmanFixedPoint dp hα₀ hα₁) :
      InfoSpace Part → ℝ) =
      fun I ↦ bellmanFixedPoint dp_N hα₀ hα₁ I - bellmanFixedPoint dp hα₀ hα₁ I :=
    funext fun I ↦ BoundedBorelMap.sub_apply _ _ I
  rw [← supNormOn_univ_boundedInfoFn, heq]
  exact general_value_error_on_approxInvariant dp dp_N hα₀ hα₁ (isKernelForwardInvariant_univ K_N)

/-- Dual abstract discounted value-error bound on any exact-kernel forward-invariant domain
$\mathcal{S} \subseteq \mathcal{I}$, evaluated against $V_N^*$. -/
theorem abstract_value_error_on_exactInvariant
    (dp : MeasurableDPModel Part g K α) (dp_N : MeasurableDPModel Part g_N K_N α)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) [Nonempty 𝒰]
    {S : Set (InfoSpace Part)} (hinv : IsKernelForwardInvariant K S) :
    supNormOn S (fun I ↦ bellmanFixedPoint dp_N hα₀ hα₁ I - bellmanFixedPoint dp hα₀ hα₁ I) ≤
      (stageCostApproxError g g_N S +
        α * valueKernelError K K_N S (bellmanFixedPoint dp_N hα₀ hα₁)) / (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have heq :
      (fun I ↦ bellmanFixedPoint dp_N hα₀ hα₁ I - bellmanFixedPoint dp hα₀ hα₁ I) =
        fun I ↦ bellmanOp dp_N (bellmanFixedPoint dp_N hα₀ hα₁) I -
          bellmanOp dp (bellmanFixedPoint dp hα₀ hα₁) I :=
    funext fun I ↦ by rw [bellmanOp_bellmanFixedPoint, bellmanOp_bellmanFixedPoint]
  have htri :
      supNormOn S
          (fun I ↦ bellmanOp dp_N (bellmanFixedPoint dp_N hα₀ hα₁) I -
            bellmanOp dp (bellmanFixedPoint dp hα₀ hα₁) I) ≤
        bellmanPerturbationError dp dp_N S (bellmanFixedPoint dp_N hα₀ hα₁) +
          supNormOn S
            (fun I ↦ bellmanOp dp (bellmanFixedPoint dp_N hα₀ hα₁) I -
              bellmanOp dp (bellmanFixedPoint dp hα₀ hα₁) I) :=
    supNormOn_sub_le
      (bddAbove_abs_image_boundedInfoFn S
        (bellmanOp dp_N (bellmanFixedPoint dp_N hα₀ hα₁) -
          bellmanOp dp (bellmanFixedPoint dp_N hα₀ hα₁)))
      (bddAbove_abs_image_boundedInfoFn S
        (bellmanOp dp (bellmanFixedPoint dp_N hα₀ hα₁) -
          bellmanOp dp (bellmanFixedPoint dp hα₀ hα₁)))
  have hcon := supNormOn_bellmanOp_sub_le_of_forwardInvariant dp hα₀ hinv
    (bellmanFixedPoint dp_N hα₀ hα₁) (bellmanFixedPoint dp hα₀ hα₁)
  have hstep :
      supNormOn S (fun I ↦ bellmanFixedPoint dp_N hα₀ hα₁ I - bellmanFixedPoint dp hα₀ hα₁ I) ≤
        α * supNormOn S
          (fun I ↦ bellmanFixedPoint dp_N hα₀ hα₁ I - bellmanFixedPoint dp hα₀ hα₁ I) +
          bellmanPerturbationError dp dp_N S (bellmanFixedPoint dp_N hα₀ hα₁) := by
    conv_lhs => rw [heq]
    rw [add_comm]
    exact htri.trans (add_le_add_right hcon _)
  generalize hD :
    supNormOn S (fun I ↦ bellmanFixedPoint dp_N hα₀ hα₁ I - bellmanFixedPoint dp hα₀ hα₁ I) = D
  generalize hB : bellmanPerturbationError dp dp_N S (bellmanFixedPoint dp_N hα₀ hα₁) = B
  rw [hD, hB] at hstep
  have hdiv : D ≤ B / (1 - α) := by rw [le_div_iff₀ h1α]; linarith
  exact hdiv.trans (div_le_div_of_nonneg_right
    (hB ▸ bellmanPerturbationError_le_cost_add_kernel dp dp_N hα₀ S _) h1α.le)

/-- Exact-reachable discounted value-error bound on $\mathcal{R}$ for any forward-closed belief
family $\mathcal{R}$, with no extra invariance hypothesis beyond forward closure under exact
Bayesian updates. -/
theorem abstract_value_error_on_exactReachable [StandardBorelSpace 𝒳]
    (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q] (Z : ZeroMassBranchReference Part)
    (dp : MeasurableDPModel Part g (infoKernel Part Q Z) α)
    (dp_N : MeasurableDPModel Part g_N K_N α)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) [Nonempty 𝒰]
    {R : NonemptyObsClass Part → Set (ProbabilityMeasure 𝒳)}
    (hclosed : IsForwardClosedBeliefFamily Part Q Z R) :
    supNormOn (ReachableInfoSet Part R)
        (fun I ↦ bellmanFixedPoint dp_N hα₀ hα₁ I - bellmanFixedPoint dp hα₀ hα₁ I) ≤
      (stageCostApproxError g g_N (ReachableInfoSet Part R) +
        α * valueKernelError (infoKernel Part Q Z) K_N (ReachableInfoSet Part R)
          (bellmanFixedPoint dp_N hα₀ hα₁)) / (1 - α) :=
  abstract_value_error_on_exactInvariant dp dp_N hα₀ hα₁
    (isKernelForwardInvariant_infoKernel_of_forwardClosed Part Q Z hclosed)

end AbstractValueError

/-! ### Repaired projected-filter value-error bounds and consistency -/

section ProjectedFilterValueError
variable {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [MeasurableSpace 𝒰] {m r : ℕ}
  {Part : ObservablePartition 𝒳 m r} (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
  (Z : ZeroMassBranchReference Part) (P_scheme : ClassProjectionScheme Part)

/-- Repaired projected-filter discounted value-error bound on $\mathcal{R} \subseteq
\mathcal{R}_N$ when $\mathcal{R}_N$ is forward-closed under exact Bayesian updates and contains
the target projection families $\mathcal{Z}_{N,j}$. -/
theorem projected_filter_value_error_of_levelInvariant {c : 𝒳 × 𝒰 → ℝ} {α : ℝ}
    (dp : MeasurableDPModel Part (filteredCost c) (infoKernel Part Q Z) α)
    {N : ℕ}
    (dp_N : MeasurableDPModel Part (projectedStageCost c P_scheme N)
      (approxInfoKernel Part Q Z P_scheme N) α)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) [Nonempty 𝒰]
    {R R_N : NonemptyObsClass Part → Set (ProbabilityMeasure 𝒳)}
    (hsub : ∀ j, R j ⊆ R_N j)
    (hclosed : IsForwardClosedBeliefFamily Part Q Z R_N)
    (hfam : ∀ j, P_scheme.family N j ⊆ R_N j)
    {L_g L_V : ℝ} (hLg : 0 ≤ L_g)
    (hg_lip : ∀ u : 𝒰, IsClasswiseTVLipschitz L_g (fun I : InfoSpace Part ↦ filteredCost c I u))
    (hV_lip : IsClasswiseTVLipschitz L_V (bellmanFixedPoint dp hα₀ hα₁)) :
    supNormOn (ReachableInfoSet Part R)
        (fun I ↦ approxBellmanFixedPoint dp_N hα₀ hα₁ I - bellmanFixedPoint dp hα₀ hα₁ I) ≤
      (L_g * globalProjError P_scheme R_N N +
        α * L_V * reachableFilterError Part Q Z P_scheme R_N N) / (1 - α) := by
  have hinv : IsKernelForwardInvariant (approxInfoKernel Part Q Z P_scheme N)
      (ReachableInfoSet Part R_N) :=
    isKernelForwardInvariant_approxInfoKernel_of_forwardClosed_and_proj Part Q Z P_scheme N
      hclosed (fun j μ _ ↦ hfam j (P_scheme.proj_mem_family N j μ))
  have hmono : supNormOn (ReachableInfoSet Part R)
        (fun I ↦ approxBellmanFixedPoint dp_N hα₀ hα₁ I - bellmanFixedPoint dp hα₀ hα₁ I) ≤
      supNormOn (ReachableInfoSet Part R_N)
        (fun I ↦ approxBellmanFixedPoint dp_N hα₀ hα₁ I - bellmanFixedPoint dp hα₀ hα₁ I) :=
    supNormOn_mono (fun I hI ↦ hsub I.obsLabel hI)
      (bddAbove_abs_image_boundedInfoFn _
        (approxBellmanFixedPoint dp_N hα₀ hα₁ - bellmanFixedPoint dp hα₀ hα₁))
  obtain ⟨herr_g, herr_K⟩ := projected_errors_on_reachable Part Q Z P_scheme R_N N hLg hg_lip
    (bellmanFixedPoint dp hα₀ hα₁).measurable hV_lip
  have hnum : stageCostApproxError (filteredCost c) (projectedStageCost c P_scheme N)
        (ReachableInfoSet Part R_N) +
      α * valueKernelError (infoKernel Part Q Z) (approxInfoKernel Part Q Z P_scheme N)
        (ReachableInfoSet Part R_N) (bellmanFixedPoint dp hα₀ hα₁) ≤
      L_g * globalProjError P_scheme R_N N +
        α * L_V * reachableFilterError Part Q Z P_scheme R_N N :=
    add_le_add herr_g ((mul_le_mul_of_nonneg_left herr_K hα₀).trans_eq (mul_assoc _ _ _).symm)
  exact hmono.trans ((general_value_error_on_approxInvariant dp dp_N hα₀ hα₁ hinv).trans
    (div_le_div_of_nonneg_right hnum (sub_nonneg.mpr hα₁.le)))

/-- Projection-only value-error bound on $\mathcal{R} \subseteq \mathcal{R}_N$ using
$\varepsilon_N^\Phi(\mathcal{R}_N) \le \varepsilon_N^\Pi(\mathcal{R}_N)$. -/
theorem projected_filter_projection_only_value_error_of_levelInvariant {c : 𝒳 × 𝒰 → ℝ} {α : ℝ}
    (dp : MeasurableDPModel Part (filteredCost c) (infoKernel Part Q Z) α)
    {N : ℕ}
    (dp_N : MeasurableDPModel Part (projectedStageCost c P_scheme N)
      (approxInfoKernel Part Q Z P_scheme N) α)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) [Nonempty 𝒰]
    {R R_N : NonemptyObsClass Part → Set (ProbabilityMeasure 𝒳)}
    (hsub : ∀ j, R j ⊆ R_N j)
    (hclosed : IsForwardClosedBeliefFamily Part Q Z R_N)
    (hfam : ∀ j, P_scheme.family N j ⊆ R_N j)
    {L_g L_V : ℝ} (hLg : 0 ≤ L_g)
    (hg_lip : ∀ u : 𝒰, IsClasswiseTVLipschitz L_g (fun I : InfoSpace Part ↦ filteredCost c I u))
    (hV_lip : IsClasswiseTVLipschitz L_V (bellmanFixedPoint dp hα₀ hα₁)) :
    supNormOn (ReachableInfoSet Part R)
        (fun I ↦ approxBellmanFixedPoint dp_N hα₀ hα₁ I - bellmanFixedPoint dp hα₀ hα₁ I) ≤
      ((L_g + α * L_V) / (1 - α)) * globalProjError P_scheme R_N N := by
  have h := projected_filter_value_error_of_levelInvariant Q Z P_scheme dp dp_N hα₀ hα₁
    hsub hclosed hfam hLg hg_lip hV_lip
  have hfilt := reachableFilterError_le_globalProjError Part Q Z P_scheme R_N hclosed N
  have hnum : L_g * globalProjError P_scheme R_N N +
        α * L_V * reachableFilterError Part Q Z P_scheme R_N N ≤
      (L_g + α * L_V) * globalProjError P_scheme R_N N := by
    have hmul := mul_le_mul_of_nonneg_left hfilt (mul_nonneg hα₀ hV_lip.1)
    linarith [show (L_g + α * L_V) * globalProjError P_scheme R_N N =
      L_g * globalProjError P_scheme R_N N + α * L_V * globalProjError P_scheme R_N N by ring]
  exact h.trans ((div_le_div_of_nonneg_right hnum (sub_nonneg.mpr hα₁.le)).trans_eq
    (div_mul_eq_mul_div _ _ _).symm)

/-- Repaired projected-filter discounted value-error bound on any $(\text{exact} +
\text{projected})$-forward-closed belief family $\mathcal{R}_{\mathrm{inv}} \supseteq
\mathcal{R}$ independent of $N$. -/
theorem projected_filter_value_error {c : 𝒳 × 𝒰 → ℝ} {α : ℝ}
    (dp : MeasurableDPModel Part (filteredCost c) (infoKernel Part Q Z) α)
    (N : ℕ)
    (dp_N : MeasurableDPModel Part (projectedStageCost c P_scheme N)
      (approxInfoKernel Part Q Z P_scheme N) α)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) [Nonempty 𝒰]
    {R R_inv : NonemptyObsClass Part → Set (ProbabilityMeasure 𝒳)}
    (hsub : ∀ j, R j ⊆ R_inv j)
    (hclosed : IsForwardClosedBeliefFamily Part Q Z R_inv)
    (hproj : ∀ N' j μ, μ ∈ R_inv j → P_scheme.proj N' j μ ∈ R_inv j)
    {L_g L_V : ℝ} (hLg : 0 ≤ L_g)
    (hg_lip : ∀ u : 𝒰, IsClasswiseTVLipschitz L_g (fun I : InfoSpace Part ↦ filteredCost c I u))
    (hV_lip : IsClasswiseTVLipschitz L_V (bellmanFixedPoint dp hα₀ hα₁)) :
    supNormOn (ReachableInfoSet Part R)
        (fun I ↦ approxBellmanFixedPoint dp_N hα₀ hα₁ I - bellmanFixedPoint dp hα₀ hα₁ I) ≤
      (L_g * globalProjError P_scheme R_inv N +
        α * L_V * reachableFilterError Part Q Z P_scheme R_inv N) / (1 - α) := by
  have hinv : IsKernelForwardInvariant (approxInfoKernel Part Q Z P_scheme N)
      (ReachableInfoSet Part R_inv) :=
    isKernelForwardInvariant_approxInfoKernel_of_forwardClosed_and_proj Part Q Z P_scheme N
      hclosed (hproj N)
  have hmono : supNormOn (ReachableInfoSet Part R)
        (fun I ↦ approxBellmanFixedPoint dp_N hα₀ hα₁ I - bellmanFixedPoint dp hα₀ hα₁ I) ≤
      supNormOn (ReachableInfoSet Part R_inv)
        (fun I ↦ approxBellmanFixedPoint dp_N hα₀ hα₁ I - bellmanFixedPoint dp hα₀ hα₁ I) :=
    supNormOn_mono (fun I hI ↦ hsub I.obsLabel hI)
      (bddAbove_abs_image_boundedInfoFn _
        (approxBellmanFixedPoint dp_N hα₀ hα₁ - bellmanFixedPoint dp hα₀ hα₁))
  obtain ⟨herr_g, herr_K⟩ := projected_errors_on_reachable Part Q Z P_scheme R_inv N hLg hg_lip
    (bellmanFixedPoint dp hα₀ hα₁).measurable hV_lip
  have hnum : stageCostApproxError (filteredCost c) (projectedStageCost c P_scheme N)
        (ReachableInfoSet Part R_inv) +
      α * valueKernelError (infoKernel Part Q Z) (approxInfoKernel Part Q Z P_scheme N)
        (ReachableInfoSet Part R_inv) (bellmanFixedPoint dp hα₀ hα₁) ≤
      L_g * globalProjError P_scheme R_inv N +
        α * L_V * reachableFilterError Part Q Z P_scheme R_inv N :=
    add_le_add herr_g ((mul_le_mul_of_nonneg_left herr_K hα₀).trans_eq (mul_assoc _ _ _).symm)
  exact hmono.trans ((general_value_error_on_approxInvariant dp dp_N hα₀ hα₁ hinv).trans
    (div_le_div_of_nonneg_right hnum (sub_nonneg.mpr hα₁.le)))

/-- Projection-only value-error bound on any $(\text{exact} + \text{projected})$-forward-closed
belief family $\mathcal{R}_{\mathrm{inv}} \supseteq \mathcal{R}$ independent of $N$. -/
theorem projected_filter_projection_only_value_error {c : 𝒳 × 𝒰 → ℝ} {α : ℝ}
    (dp : MeasurableDPModel Part (filteredCost c) (infoKernel Part Q Z) α)
    (N : ℕ)
    (dp_N : MeasurableDPModel Part (projectedStageCost c P_scheme N)
      (approxInfoKernel Part Q Z P_scheme N) α)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) [Nonempty 𝒰]
    {R R_inv : NonemptyObsClass Part → Set (ProbabilityMeasure 𝒳)}
    (hsub : ∀ j, R j ⊆ R_inv j)
    (hclosed : IsForwardClosedBeliefFamily Part Q Z R_inv)
    (hproj : ∀ N' j μ, μ ∈ R_inv j → P_scheme.proj N' j μ ∈ R_inv j)
    {L_g L_V : ℝ} (hLg : 0 ≤ L_g)
    (hg_lip : ∀ u : 𝒰, IsClasswiseTVLipschitz L_g (fun I : InfoSpace Part ↦ filteredCost c I u))
    (hV_lip : IsClasswiseTVLipschitz L_V (bellmanFixedPoint dp hα₀ hα₁)) :
    supNormOn (ReachableInfoSet Part R)
        (fun I ↦ approxBellmanFixedPoint dp_N hα₀ hα₁ I - bellmanFixedPoint dp hα₀ hα₁ I) ≤
      ((L_g + α * L_V) / (1 - α)) * globalProjError P_scheme R_inv N := by
  have h := projected_filter_value_error Q Z P_scheme dp N dp_N hα₀ hα₁
    hsub hclosed hproj hLg hg_lip hV_lip
  have hfilt := reachableFilterError_le_globalProjError Part Q Z P_scheme R_inv hclosed N
  have hnum : L_g * globalProjError P_scheme R_inv N +
        α * L_V * reachableFilterError Part Q Z P_scheme R_inv N ≤
      (L_g + α * L_V) * globalProjError P_scheme R_inv N := by
    have hmul := mul_le_mul_of_nonneg_left hfilt (mul_nonneg hα₀ hV_lip.1)
    linarith [show (L_g + α * L_V) * globalProjError P_scheme R_inv N =
      L_g * globalProjError P_scheme R_inv N + α * L_V * globalProjError P_scheme R_inv N by ring]
  exact h.trans ((div_le_div_of_nonneg_right hnum (sub_nonneg.mpr hα₁.le)).trans_eq
    (div_mul_eq_mul_div _ _ _).symm)

/-- Asymptotic convergence $\sup_{I \in \mathcal{R}} |V_N^*(I) - V^*(I)| \to 0$ as
$N \to \infty$ under reachable-set projection consistency on an $(\text{exact} +
\text{projected})$-forward-closed domain $\mathcal{R}_{\mathrm{inv}} \supseteq \mathcal{R}$. -/
theorem tendsto_supNormOn_approxBellmanFixedPoint_sub_zero {c : 𝒳 × 𝒰 → ℝ} {α : ℝ}
    (dp : MeasurableDPModel Part (filteredCost c) (infoKernel Part Q Z) α)
    (dp_N : ∀ N : ℕ, MeasurableDPModel Part (projectedStageCost c P_scheme N)
      (approxInfoKernel Part Q Z P_scheme N) α)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) [Nonempty 𝒰]
    {R R_inv : NonemptyObsClass Part → Set (ProbabilityMeasure 𝒳)}
    (hsub : ∀ j, R j ⊆ R_inv j)
    (hclosed : IsForwardClosedBeliefFamily Part Q Z R_inv)
    (hproj : ∀ N' j μ, μ ∈ R_inv j → P_scheme.proj N' j μ ∈ R_inv j)
    (hcons : ReachableProjectionConsistency P_scheme R_inv)
    {L_g L_V : ℝ} (hLg : 0 ≤ L_g)
    (hg_lip : ∀ u : 𝒰, IsClasswiseTVLipschitz L_g (fun I : InfoSpace Part ↦ filteredCost c I u))
    (hV_lip : IsClasswiseTVLipschitz L_V (bellmanFixedPoint dp hα₀ hα₁)) :
    Tendsto (fun N ↦ supNormOn (ReachableInfoSet Part R)
        (fun I ↦ approxBellmanFixedPoint (dp_N N) hα₀ hα₁ I - bellmanFixedPoint dp hα₀ hα₁ I))
      atTop (𝓝 0) := by
  have hglob : Tendsto (fun N ↦ ((L_g + α * L_V) / (1 - α)) * globalProjError P_scheme R_inv N)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_globalProjError_zero_iff P_scheme R_inv).mp hcons).const_mul
        ((L_g + α * L_V) / (1 - α))
  exact squeeze_zero (fun N ↦ supNormOn_nonneg _ _)
    (fun N ↦ projected_filter_projection_only_value_error Q Z P_scheme dp N (dp_N N) hα₀ hα₁
      hsub hclosed hproj hLg hg_lip hV_lip)
    hglob

end ProjectedFilterValueError

/-- Asymptotic convergence of optimal discounted values on standard Borel action spaces. -/
theorem tendsto_supNormOn_approxOptimalValue_sub_zero {𝒳 𝒰 : Type u} [MeasurableSpace 𝒳]
    [StandardBorelSpace 𝒳] [MeasurableSpace 𝒰] [StandardBorelSpace 𝒰] [Nonempty 𝒰] {m r : ℕ}
    {Part : ObservablePartition 𝒳 m r} (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (P_scheme : ClassProjectionScheme Part)
    {c : 𝒳 × 𝒰 → ℝ} {α : ℝ}
    (dp : MeasurableDPModel Part (filteredCost c) (infoKernel Part Q Z) α)
    (dp_N : ∀ N : ℕ, MeasurableDPModel Part (projectedStageCost c P_scheme N)
      (approxInfoKernel Part Q Z P_scheme N) α)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {R R_inv : NonemptyObsClass Part → Set (ProbabilityMeasure 𝒳)}
    (hsub : ∀ j, R j ⊆ R_inv j)
    (hclosed : IsForwardClosedBeliefFamily Part Q Z R_inv)
    (hproj : ∀ N' j μ, μ ∈ R_inv j → P_scheme.proj N' j μ ∈ R_inv j)
    (hcons : ReachableProjectionConsistency P_scheme R_inv)
    {L_g L_V : ℝ} (hLg : 0 ≤ L_g)
    (hg_lip : ∀ u : 𝒰, IsClasswiseTVLipschitz L_g (fun I : InfoSpace Part ↦ filteredCost c I u))
    (hV_lip : IsClasswiseTVLipschitz L_V (bellmanFixedPoint dp hα₀ hα₁)) :
    Tendsto (fun N ↦ supNormOn (ReachableInfoSet Part R)
        (fun I ↦ optimalDiscountedValue (projectedStageCost c P_scheme N)
          (approxInfoKernel Part Q Z P_scheme N) α I -
          optimalDiscountedValue (filteredCost c) (infoKernel Part Q Z) α I))
      atTop (𝓝 0) := by
  have hconv := tendsto_supNormOn_approxBellmanFixedPoint_sub_zero Q Z P_scheme dp dp_N hα₀ hα₁
    hsub hclosed hproj hcons hLg hg_lip hV_lip
  refine hconv.congr fun N ↦ congrArg (supNormOn (ReachableInfoSet Part R)) (funext fun I ↦ ?_)
  dsimp only [approxBellmanFixedPoint]
  rw [bellmanFixedPoint_eq_optimalDiscountedValue (dp_N N) hα₀ hα₁ I,
    bellmanFixedPoint_eq_optimalDiscountedValue dp hα₀ hα₁ I]

end Papers.arxiv_2608_13825
