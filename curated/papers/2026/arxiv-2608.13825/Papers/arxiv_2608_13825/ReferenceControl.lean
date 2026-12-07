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

public import Papers.arxiv_2608_13825.Approximation
public import Papers.arxiv_2608_13825.InformationEquivalence
public import Papers.arxiv_2608_13825.ReferenceDynamics
public import Papers.arxiv_2608_13825.StationaryOptimal

/-!
# Reference Information Dynamics and Stationary Optimal Control

This module formalizes the information-state dynamics, weak continuity, and stationary optimal
control for the illustrative saturated controlled reference model on $\mathcal{X} = [0, 1]$ and
$\mathcal{U} = \{-1, 0, 1\}$ from Section 8.4–8.5 of `arXiv:2608.13825v1` under standard Lean
axioms:

- Controlled information-state operator $\Psi(I, u, k)$ (`refInfoUpdate`), information-state
  Markov transition kernel $\mathcal{K}$ (`refInfoKernel`), exact frontier structure and nullity
  of the interior continuous component on all class boundaries, weak continuity of the primitive
  state kernel $Q$ (`continuous_refStateKernel`), global continuity of the branch probabilities
  $\vartheta_k$ and positive-branch continuity of $\Phi_k$, and global weak continuity of
  $\mathcal{K}$ (`isWeaklyContinuousInfoKernel_refInfoKernel`).
- Bounded one-stage hidden cost $c(x, u)$ (`refStageCost`, `refBoundedStageCost`), exact closed-form
  filtered cost $g((j, \mu), u)$ (`filteredCost_refStageCost_eq`) and its joint continuity on the
  class-disjoint information space $\mathcal{I}$, instantiation of `WeaklyContinuousDPModel`
  (`weaklyContinuousDPModel_ref`), and existence of an optimal Borel stationary deterministic
  policy $f^* : \mathcal{I} \to \{-1, 0, 1\}$ attaining the $\alpha = 0.95$ Bellman equation
  (`exists_stationaryDeterministicPolicy_optimal_ref`).

## Main declarations

* `Papers.arxiv_2608_13825.refStateKernel`, `Papers.arxiv_2608_13825.refObs0`–`refObs3`,
  `Papers.arxiv_2608_13825.refZeroMassRef`, `Papers.arxiv_2608_13825.refInfoUpdate`,
  `Papers.arxiv_2608_13825.refInfoKernel`.
* `Papers.arxiv_2608_13825.continuous_refStateKernel`,
  `Papers.arxiv_2608_13825.isWeaklyContinuousInfoKernel_refInfoKernel`.
* `Papers.arxiv_2608_13825.refStageCost`, `Papers.arxiv_2608_13825.refBoundedStageCost`,
  `Papers.arxiv_2608_13825.filteredCost_refStageCost_eq`,
  `Papers.arxiv_2608_13825.weaklyContinuousDPModel_ref`,
  `Papers.arxiv_2608_13825.exists_stationaryDeterministicPolicy_optimal_ref`,
  `Papers.arxiv_2608_13825.refBellman_equation`.

## Source correspondence

* Section 8.4 (,
  , ,
  , `arXiv:2608.13825v1`).
* Section 8.5 (, ,
  , , `arXiv:2608.13825v1`).

## Formalization Notes

None. (In Section 8.4,  applies to the interior continuous
component at $\underline{x}$ while atomic boundaries $0, 1$ are handled separately; weak continuity
of `refInfoKernel` holds globally across $\mathcal{I} \times \mathcal{U}$.)
-/

@[expose] public section

namespace Papers.arxiv_2608_13825

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ProbabilityTheory Topology

private lemma refThreshold_eq : refThreshold = 35 / 100 := rfl
private lemma refBeta0_eq (μ : ProbabilityMeasure RefState) (u : RefAction) :
    refBeta0 μ u = ∫ x, refLowerAtom x u ∂(μ : Measure RefState) := rfl
private lemma refBeta1_eq (μ : ProbabilityMeasure RefState) (u : RefAction) :
    refBeta1 μ u = ∫ x, refUpperAtom x u ∂(μ : Measure RefState) := rfl

/-! ### Local topological instances and reference information-state kernel -/

/-- Polish space structure on the finite discrete action space $\mathcal{U} = \{-1, 0, 1\}$. -/
scoped instance instPolishSpaceRefAction : PolishSpace RefAction :=
  RefActionFinset.finite_toSet.isClosed.polishSpace

/-- Nonemptiness of the reference control space $\mathcal{U} = \{-1, 0, 1\}$. -/
scoped instance instNonemptyRefAction : Nonempty RefAction := ⟨refActZero⟩

/-- Nonemptiness of the reference state space $\mathcal{X} = [0, 1]$. -/
scoped instance instNonemptyRefState : Nonempty RefState := ⟨refZero⟩

/-- Controlled Markov state-transition kernel $Q(\cdot \mid x, u)$ of the reference model. -/
noncomputable abbrev refStateKernel : Kernel (RefState × RefAction) RefState :=
  stateKernel refG measurable_refG refNoiseEta refNoiseEps

/-- Nonempty observable class index $O_1 = \{0\}$. -/
def refObs0 : NonemptyObsClass refPartition :=
  ⟨0, (refPartition_obsClass_nonempty 0)⟩

/-- Nonempty observable class index $O_2 = (0, \underline{x}]$. -/
def refObs1 : NonemptyObsClass refPartition :=
  ⟨1, (refPartition_obsClass_nonempty 1)⟩

/-- Nonempty observable class index $O_3 = (\underline{x}, 1)$. -/
def refObs2 : NonemptyObsClass refPartition :=
  ⟨2, (refPartition_obsClass_nonempty 2)⟩

/-- Nonempty observable class index $O_4 = \{1\}$. -/
def refObs3 : NonemptyObsClass refPartition :=
  ⟨3, (refPartition_obsClass_nonempty 3)⟩

@[simp] theorem val_refObs0 : refObs0.1 = 0 := rfl
@[simp] theorem val_refObs1 : refObs1.1 = 1 := rfl
@[simp] theorem val_refObs2 : refObs2.1 = 2 := rfl
@[simp] theorem val_refObs3 : refObs3.1 = 3 := rfl

theorem refObs_cases (k : NonemptyObsClass refPartition) :
    k = refObs0 ∨ k = refObs1 ∨ k = refObs2 ∨ k = refObs3 := by
  rcases k with ⟨j, hj⟩
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · change (refPartition.obsClass (Fin.last 4)).Nonempty at hj
    rw [refPartition_obsClass_last] at hj
    exact absurd hj Set.not_nonempty_empty

/-- Explicit reference probability measures $\rho_j \in \mathcal{P}_j$ for zero-mass branches. -/
noncomputable def refZeroMassRef : ZeroMassBranchReference refPartition where
  ref j hj := match j with
    | ⟨0, _⟩ => diracProba refZero
    | ⟨1, _⟩ => diracProba refThresholdState
    | ⟨2, _⟩ => diracProba ⟨1 / 2, by norm_num⟩
    | ⟨3, _⟩ => diracProba refOne
    | ⟨4, _⟩ => False.elim (by
        have h4 : (⟨4, by omega⟩ : Fin 5) = Fin.last 4 := rfl
        rw [h4, refPartition_obsClass_last] at hj
        exact Set.not_nonempty_empty hj)
  ref_obsClass_eq_one j hj := by
    fin_cases j
    · exact diracProba_toMeasure_apply_of_mem (refPartition_obsClass_zero.symm ▸ rfl)
    · exact diracProba_toMeasure_apply_of_mem (refPartition_obsClass_one.symm ▸
        (show (0 : ℝ) < refThreshold ∧ refThreshold ≤ refThreshold by
          rw [refThreshold_eq]; norm_num))
    · exact diracProba_toMeasure_apply_of_mem (refPartition_obsClass_two.symm ▸
        (show refThreshold < (1 : ℝ) / 2 ∧ (1 : ℝ) / 2 < 1 by
          rw [refThreshold_eq]; norm_num))
    · exact diracProba_toMeasure_apply_of_mem (refPartition_obsClass_three.symm ▸ rfl)
    · change (refPartition.obsClass (Fin.last 4)).Nonempty at hj
      rw [refPartition_obsClass_last] at hj
      exact absurd hj Set.not_nonempty_empty

theorem predictiveOp_refStateKernel_eq (u : RefAction) (μ : ProbabilityMeasure RefState) :
    predictiveOp refStateKernel u μ = refPredictiveMeasure μ u := rfl

theorem classProb_refStateKernel_eq (μ : ProbabilityMeasure RefState) (u : RefAction) (k : Fin 4) :
    classProb refPartition refStateKernel μ u k.castSucc = refObsProb μ u k := rfl

@[simp] theorem infoObsProb_refObs0 (I : InfoSpace refPartition) (u : RefAction) :
    infoObsProb refPartition refStateKernel I u refObs0 = refObsProb I.belief u 0 := rfl

@[simp] theorem infoObsProb_refObs1 (I : InfoSpace refPartition) (u : RefAction) :
    infoObsProb refPartition refStateKernel I u refObs1 = refObsProb I.belief u 1 := rfl

@[simp] theorem infoObsProb_refObs2 (I : InfoSpace refPartition) (u : RefAction) :
    infoObsProb refPartition refStateKernel I u refObs2 = refObsProb I.belief u 2 := rfl

@[simp] theorem infoObsProb_refObs3 (I : InfoSpace refPartition) (u : RefAction) :
    infoObsProb refPartition refStateKernel I u refObs3 = refObsProb I.belief u 3 := rfl

/-- Reference information-state update operator $\Psi(I, u, k) = (k, \Phi_k(\mu, u))$. -/
noncomputable def refInfoUpdate (I : InfoSpace refPartition) (u : RefAction)
    (k : NonemptyObsClass refPartition) : InfoSpace refPartition :=
  infoUpdate refPartition refStateKernel refZeroMassRef I u k

/-- Reference controlled Markov transition kernel $\mathcal{K}(D \mid I, u)$ on $\mathcal{I}$. -/
noncomputable abbrev refInfoKernel :
    Kernel (InfoSpace refPartition × RefAction) (InfoSpace refPartition) :=
  infoKernel refPartition refStateKernel refZeroMassRef

theorem integral_refInfoKernel (I : InfoSpace refPartition) (u : RefAction)
    (v : InfoSpace refPartition → ℝ) :
    ∫ I', v I' ∂refInfoKernel (I, u) =
      refObsProb I.belief u 0 * v (refInfoUpdate I u refObs0) +
        refObsProb I.belief u 1 * v (refInfoUpdate I u refObs1) +
        refObsProb I.belief u 2 * v (refInfoUpdate I u refObs2) +
        refObsProb I.belief u 3 * v (refInfoUpdate I u refObs3) := by
  let f : NonemptyObsClass refPartition → ℝ :=
    fun k ↦ infoObsProb refPartition refStateKernel I u k * v (refInfoUpdate I u k)
  let e : Fin 4 ≃ NonemptyObsClass refPartition :=
    { toFun := ![refObs0, refObs1, refObs2, refObs3]
      invFun := fun k ↦ match k.1 with
        | ⟨0, _⟩ => 0
        | ⟨1, _⟩ => 1
        | ⟨2, _⟩ => 2
        | ⟨3, _⟩ => 3
        | ⟨4, _⟩ => 0
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun k ↦ by rcases refObs_cases k with rfl | rfl | rfl | rfl <;> rfl }
  have he0 : e 0 = refObs0 := rfl
  have he1 : e 1 = refObs1 := rfl
  have he2 : e 2 = refObs2 := rfl
  have he3 : e 3 = refObs3 := rfl
  have hsum : ∑ k : NonemptyObsClass refPartition, f k = ∑ i : Fin 4, f (e i) :=
    (Fintype.sum_equiv e (fun i ↦ f (e i)) f fun _ ↦ rfl).symm
  rw [integral_infoKernel, show (∑ k : NonemptyObsClass refPartition,
      infoObsProb refPartition refStateKernel I u k *
        v (infoUpdate refPartition refStateKernel refZeroMassRef I u k)) =
      ∑ k : NonemptyObsClass refPartition, f k from rfl, hsum, Fin.sum_univ_four]
  dsimp only [f]
  rw [he0, he1, he2, he3, infoObsProb_refObs0, infoObsProb_refObs1,
    infoObsProb_refObs2, infoObsProb_refObs3]

theorem filterUpdate_refObs0_of_pos {μ : ProbabilityMeasure RefState} {u : RefAction}
    (h : 0 < refObsProb μ u 0) :
    filterUpdate refPartition refStateKernel refZeroMassRef 0 refObs0.2 μ u =
      diracProba refZero := by
  rw [filterUpdate_of_pos _ _ _ 0 refObs0.2 h]
  exact refFilter_lower_atom_diracProba μ u _

theorem filterUpdate_refObs3_of_pos {μ : ProbabilityMeasure RefState} {u : RefAction}
    (h : 0 < refObsProb μ u 3) :
    filterUpdate refPartition refStateKernel refZeroMassRef 3 refObs3.2 μ u =
      diracProba refOne := by
  rw [filterUpdate_of_pos _ _ _ 3 refObs3.2 h]
  exact refFilter_upper_atom_diracProba μ u _

/-! ### Boundary nullity of the continuous interior component and global weak continuity -/

/-- Exact frontier containment and interior-component nullity on all class boundaries
$\partial O_k \subseteq \{0, \underline{x}, 1\}$. -/
theorem refPredictiveMeasure_interior_frontier_eq_zero (μ : ProbabilityMeasure RefState)
    (u : RefAction) (k : Fin 4) :
    ((refLeb.restrict {y : RefState | (0 : ℝ) < y.1 ∧ y.1 < 1}).withDensity
        (fun y ↦ ENNReal.ofReal (refPredInteriorDensity μ u y)))
      (frontier (refPartition.obsClass k.castSucc)) = 0 := by
  rw [withDensity_apply' _ _]
  refine setLIntegral_measure_zero _ _ (le_antisymm ?_ bot_le)
  have hfront : frontier (refPartition.obsClass k.castSucc) ⊆
      ({refZero, refThresholdState, refOne} : Set RefState) := by
    have h0 : frontier ({refZero} : Set RefState) = {refZero} := by
      rw [isClosed_singleton.frontier_eq]
      ext x
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
      rintro rfl hmem
      obtain ⟨U, hUsub, hUopen, h0U⟩ := mem_interior.mp hmem
      rw [Metric.isOpen_iff] at hUopen
      obtain ⟨ε, hε, hball⟩ := hUopen refZero h0U
      let x : RefState :=
        ⟨min (ε / 2) (1 / 2), ⟨by positivity, by linarith [min_le_right (ε / 2) (1 / 2)]⟩⟩
      have hdist : dist x refZero < ε := by
        rw [Subtype.dist_eq, Real.dist_eq, coe_refZero, sub_zero, abs_of_nonneg x.2.1]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
      have hx0 := hUsub (hball hdist)
      have hpos : (0 : ℝ) < x.1 := lt_min (half_pos hε) (by norm_num)
      exact hpos.ne' (congrArg Subtype.val hx0)
    have h3 : frontier ({refOne} : Set RefState) = {refOne} := by
      rw [isClosed_singleton.frontier_eq]
      ext x
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
      rintro rfl hmem
      obtain ⟨U, hUsub, hUopen, h1U⟩ := mem_interior.mp hmem
      rw [Metric.isOpen_iff] at hUopen
      obtain ⟨ε, hε, hball⟩ := hUopen refOne h1U
      have hmin_pos : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
      let x : RefState := ⟨1 - min (ε / 2) (1 / 2),
        ⟨by linarith [min_le_right (ε / 2) (1 / 2)], by linarith [hmin_pos]⟩⟩
      have hdist : dist x refOne < ε := by
        rw [Subtype.dist_eq, Real.dist_eq, coe_refOne, abs_sub_comm, abs_of_nonneg (by
          change 0 ≤ 1 - (1 - min (ε / 2) (1 / 2))
          linarith [hmin_pos])]
        dsimp [x]; linarith [min_le_left (ε / 2) (1 / 2), half_lt_self hε]
      have hx1 := hUsub (hball hdist)
      have hlt : x.1 < 1 := by
        dsimp [x]; linarith [lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 2)]
      exact hlt.ne (congrArg Subtype.val hx1)
    fin_cases k
    · change frontier (refPartition.obsClass 0) ⊆ _
      rw [refPartition_obsClass_zero, h0]; rintro _ rfl; simp
    · change frontier (refPartition.obsClass 1) ⊆ _
      intro x ⟨hxcl, hxint⟩
      by_cases hx0 : x = refZero
      · exact Or.inl hx0
      · by_cases hxth : x = refThresholdState
        · exact Or.inr (Or.inl hxth)
        · exfalso
          have hx_cl : x.1 ∈ Set.Icc (0 : ℝ) refThreshold := by
            have hcl_sub : closure (refPartition.obsClass 1) ⊆
                {y : RefState | (0 : ℝ) ≤ y.1 ∧ y.1 ≤ refThreshold} :=
              closure_minimal
                (fun y hy ↦ by rw [refPartition_obsClass_one] at hy; exact ⟨hy.1.le, hy.2⟩)
                ((isClosed_le continuous_const continuous_subtype_val).inter
                  (isClosed_le continuous_subtype_val continuous_const))
            exact hcl_sub hxcl
          have h0lt : (0 : ℝ) < x.1 := lt_of_le_of_ne hx_cl.1 (fun h ↦ hx0 (Subtype.ext h.symm))
          have hlt_th : x.1 < refThreshold :=
            lt_of_le_of_ne hx_cl.2 (fun h ↦ hxth (Subtype.ext h))
          have hopen : IsOpen {y : RefState | (0 : ℝ) < y.1 ∧ y.1 < refThreshold} :=
            (isOpen_lt continuous_const continuous_subtype_val).inter
              (isOpen_lt continuous_subtype_val continuous_const)
          exact hxint (interior_maximal (fun y hy ↦ by
            rw [refPartition_obsClass_one]; exact ⟨hy.1, hy.2.le⟩) hopen ⟨h0lt, hlt_th⟩)
    · change frontier (refPartition.obsClass 2) ⊆ _
      intro x ⟨hxcl, hxint⟩
      by_cases hxth : x = refThresholdState
      · exact Or.inr (Or.inl hxth)
      · by_cases hx1 : x = refOne
        · exact Or.inr (Or.inr hx1)
        · exfalso
          have hx_cl : x.1 ∈ Set.Icc refThreshold 1 := by
            have hcl_sub : closure (refPartition.obsClass 2) ⊆
                {y : RefState | refThreshold ≤ y.1 ∧ y.1 ≤ 1} :=
              closure_minimal
                (fun y hy ↦ by rw [refPartition_obsClass_two] at hy; exact ⟨hy.1.le, hy.2.le⟩)
                ((isClosed_le continuous_const continuous_subtype_val).inter
                  (isClosed_le continuous_subtype_val continuous_const))
            exact hcl_sub hxcl
          have hth_lt : refThreshold < x.1 :=
            lt_of_le_of_ne hx_cl.1 (fun h ↦ hxth (Subtype.ext h.symm))
          have hlt1 : x.1 < 1 := lt_of_le_of_ne hx_cl.2 (fun h ↦ hx1 (Subtype.ext h))
          have hopen : IsOpen {y : RefState | refThreshold < y.1 ∧ y.1 < 1} :=
            (isOpen_lt continuous_const continuous_subtype_val).inter
              (isOpen_lt continuous_subtype_val continuous_const)
          exact hxint (interior_maximal (fun y hy ↦ by
            rw [refPartition_obsClass_two]; exact hy) hopen ⟨hth_lt, hlt1⟩)
    · change frontier (refPartition.obsClass 3) ⊆ _
      rw [refPartition_obsClass_three, h3]; rintro _ rfl; simp
  refine (Measure.restrict_apply_le _ _).trans ((measure_mono hfront).trans_eq ?_)
  rw [Set.insert_eq, Set.insert_eq]
  exact measure_union_null (refLeb_singleton_eq_zero _)
    (measure_union_null (refLeb_singleton_eq_zero _) (refLeb_singleton_eq_zero _))

private lemma continuous_prod_right_of_discrete {α β γ : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [DiscreteTopology β] [TopologicalSpace γ] {f : α × β → γ}
    (hf : ∀ b, Continuous fun a ↦ f (a, b)) : Continuous f := by
  rw [continuous_def]
  intro U hU
  have heq : f ⁻¹' U = ⋃ b : β, ((fun a ↦ f (a, b)) ⁻¹' U) ×ˢ ({b} : Set β) := by
    ext ⟨a, b⟩; simp
  rw [heq]
  exact isOpen_iUnion fun b ↦ (hU.preimage (hf b)).prod (isOpen_discrete _)

/-- Weak continuity of the primitive reference state transition kernel
$(x, u) \mapsto Q(\cdot \mid x, u)$. -/
theorem continuous_refStateKernel :
    Continuous fun p : RefState × RefAction ↦ Kernel.probabilityMeasure refStateKernel p := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro φ
  have hcomp (q : RefState × RefAction) :
      ∫ y, φ y ∂(Kernel.probabilityMeasure refStateKernel q : Measure RefState) =
        ∫ ev : ℝ × ℝ, φ (refG (q.1, q.2, ev.1, ev.2)) ∂(refNoiseEta.prod refNoiseEps) := by
    rw [Kernel.probabilityMeasure_toMeasure, stateKernel_apply_eq_map]
    have hm : Measurable fun ev : ℝ × ℝ ↦ refG (q.1, q.2, ev.1, ev.2) :=
      measurable_refG.comp (measurable_const.prodMk
        (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))
    exact integral_map hm.aemeasurable φ.continuous.aestronglyMeasurable
  simp_rw [hcomp]
  have hc : Continuous fun q : RefState × RefAction ↦
      ∫ ev : ℝ × ℝ, φ (refG (q.1, q.2, ev.1, ev.2)) ∂(refNoiseEta.prod refNoiseEps) :=
    continuous_of_dominated
      (fun q ↦ (φ.continuous.comp (continuous_refG.comp
        (continuous_const.prodMk (continuous_const.prodMk
          (continuous_fst.prodMk continuous_snd))))).aestronglyMeasurable)
      (bound := fun _ ↦ ‖φ‖)
      (fun q ↦ ae_of_all _ fun ev ↦ φ.norm_coe_le_norm _)
      (integrable_const ‖φ‖)
      (ae_of_all _ fun ev ↦ φ.continuous.comp (continuous_refG.comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))))
  exact hc.continuousAt.tendsto

private lemma continuous_integral_refState_of_continuous {φ : RefState → ℝ} (hφ : Continuous φ) :
    Continuous fun μ : ProbabilityMeasure RefState ↦ ∫ x, φ x ∂(μ : Measure RefState) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  let ψ : BoundedContinuousFunction RefState ℝ :=
    { toFun := φ
      continuous_toFun := hφ
      map_bounded' := ⟨2 * C, fun x y ↦ by
        have hx := hC x (mem_univ x)
        have hy := hC y (mem_univ y)
        rw [Real.norm_eq_abs] at hx hy
        rw [Real.dist_eq]
        exact (abs_sub _ _).trans (by linarith)⟩ }
  rw [continuous_iff_continuousAt]
  intro μ
  rw [ContinuousAt]
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (continuous_id.tendsto μ)) ψ

private lemma abs_refPredInteriorDensity_le (μ : ProbabilityMeasure RefState) (u : RefAction)
    (y : RefState) : refPredInteriorDensity μ u y ≤ 25 / 2 := by
  have hc : Continuous fun x : RefState ↦ refInteriorDensity y x u :=
    continuous_refInteriorDensity.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hInt : Integrable (fun x : RefState ↦ refInteriorDensity y x u) (μ : Measure RefState) :=
    Integrable.of_bound hc.aestronglyMeasurable B (ae_of_all _ fun x ↦ hB x (mem_univ x))
  exact (integral_mono hInt (integrable_const _) fun x ↦ refNoiseDensity_le _).trans_eq
    (by simp)

/-- Global continuity of the lower boundary atom probability $\beta_0(\mu, u)$. -/
theorem continuous_refBeta0 :
    Continuous fun p : ProbabilityMeasure RefState × RefAction ↦ refBeta0 p.1 p.2 :=
  continuous_prod_right_of_discrete fun u ↦ by
    have hφ : Continuous fun x : RefState ↦ refLowerAtom x u :=
      continuous_refLowerAtom.comp (continuous_id.prodMk continuous_const)
    simp_rw [refBeta0_eq]
    exact continuous_integral_refState_of_continuous hφ

/-- Global continuity of the upper boundary atom probability $\beta_1(\mu, u)$. -/
theorem continuous_refBeta1 :
    Continuous fun p : ProbabilityMeasure RefState × RefAction ↦ refBeta1 p.1 p.2 :=
  continuous_prod_right_of_discrete fun u ↦ by
    have hφ : Continuous fun x : RefState ↦ refUpperAtom x u :=
      continuous_refUpperAtom.comp (continuous_id.prodMk continuous_const)
    simp_rw [refBeta1_eq]
    exact continuous_integral_refState_of_continuous hφ

/-- Global continuity of all branch observation probabilities
$(I, u) \mapsto \vartheta_k(I, u)$ on $\mathcal{I} \times \mathcal{U}$. -/
theorem continuous_infoObsProb_ref (k : NonemptyObsClass refPartition) :
    Continuous fun p : InfoSpace refPartition × RefAction ↦
      infoObsProb refPartition refStateKernel p.1 p.2 k := by
  refine continuous_prod_right_of_discrete fun u ↦ ?_
  rcases refObs_cases k with rfl | rfl | rfl | rfl
  · simp_rw [infoObsProb_refObs0, refObsProb_zero]
    exact continuous_refBeta0.comp (InfoSpace.continuous_belief.prodMk
      (continuous_const : Continuous fun _ : InfoSpace refPartition ↦ u))
  · simp_rw [infoObsProb_refObs1, refObsProb_one,
      intervalIntegral.integral_of_le (by rw [refThreshold_eq]; norm_num : (0 : ℝ) ≤ refThreshold)]
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) refThreshold)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    exact continuous_of_dominated
      (fun I ↦ ((continuous_refPredInteriorDensity I.belief u).comp
        continuous_refSat).aestronglyMeasurable)
      (bound := fun _ ↦ (25 : ℝ) / 2)
      (fun I ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (refPredInteriorDensity_nonneg I.belief u (refSat y))]
        exact abs_refPredInteriorDensity_le I.belief u (refSat y))
      (integrable_const _)
      (ae_of_all _ fun y ↦ by
        have hφ : Continuous fun x : RefState ↦ refInteriorDensity (refSat y) x u :=
          continuous_refInteriorDensity.comp
            (continuous_const.prodMk (continuous_id.prodMk continuous_const))
        exact (continuous_integral_refState_of_continuous hφ).comp InfoSpace.continuous_belief)
  · simp_rw [infoObsProb_refObs2, refObsProb_two,
      intervalIntegral.integral_of_le (by rw [refThreshold_eq]; norm_num : refThreshold ≤ 1)]
    have : IsFiniteMeasure (volume.restrict (Set.Ioc refThreshold (1 : ℝ))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    exact continuous_of_dominated
      (fun I ↦ ((continuous_refPredInteriorDensity I.belief u).comp
        continuous_refSat).aestronglyMeasurable)
      (bound := fun _ ↦ (25 : ℝ) / 2)
      (fun I ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (refPredInteriorDensity_nonneg I.belief u (refSat y))]
        exact abs_refPredInteriorDensity_le I.belief u (refSat y))
      (integrable_const _)
      (ae_of_all _ fun y ↦ by
        have hφ : Continuous fun x : RefState ↦ refInteriorDensity (refSat y) x u :=
          continuous_refInteriorDensity.comp
            (continuous_const.prodMk (continuous_id.prodMk continuous_const))
        exact (continuous_integral_refState_of_continuous hφ).comp InfoSpace.continuous_belief)
  · simp_rw [infoObsProb_refObs3, refObsProb_three]
    exact continuous_refBeta1.comp (InfoSpace.continuous_belief.prodMk
      (continuous_const : Continuous fun _ : InfoSpace refPartition ↦ u))

/-- Weak continuity of the normalized filter updates $\Phi_k(\mu, u)$ on positive-probability
branches $\{\vartheta_k(I, u) > 0\}$. -/
theorem continuousOn_filterUpdate_ref (k : NonemptyObsClass refPartition) :
    ContinuousOn
      (fun p : InfoSpace refPartition × RefAction ↦
        filterUpdate refPartition refStateKernel refZeroMassRef k.1 k.2 p.1.belief p.2)
      {p | 0 < infoObsProb refPartition refStateKernel p.1 p.2 k} := by
  have hopen : IsOpen {p : InfoSpace refPartition × RefAction |
      0 < infoObsProb refPartition refStateKernel p.1 p.2 k} :=
    isOpen_lt continuous_const (continuous_infoObsProb_ref k)
  rw [hopen.continuousOn_iff]
  rintro ⟨I₀, u₀⟩ hp₀
  have hcont_at_u₀ : ∀ {f : InfoSpace refPartition × RefAction → ProbabilityMeasure RefState},
      ContinuousAt (fun I ↦ f (I, u₀)) I₀ → ContinuousAt f (I₀, u₀) := by
    intro f hf
    rw [ContinuousAt]
    have hnhds : Tendsto (fun q : InfoSpace refPartition × RefAction ↦ q.1)
        (𝓝 (I₀, u₀)) (𝓝 I₀) := continuous_fst.continuousAt
    have heq_ev : ∀ᶠ q in 𝓝 (I₀, u₀), f q = f (q.1, u₀) := by
      have hu_mem : Set.univ ×ˢ ({u₀} : Set RefAction) ∈ 𝓝 (I₀, u₀) :=
        (isOpen_univ.prod (isOpen_discrete {u₀})).mem_nhds ⟨trivial, rfl⟩
      filter_upwards [hu_mem] with q hq
      have hq' : q = (q.1, u₀) := Prod.ext rfl hq.2
      rw [hq']
    exact (hf.tendsto.comp hnhds).congr' (heq_ev.mono fun _ h ↦ h.symm)
  apply hcont_at_u₀
  dsimp only
  rcases refObs_cases k with rfl | rfl | rfl | rfl
  · change 0 < refObsProb I₀.belief u₀ 0 at hp₀
    have hcont0 : Continuous fun I : InfoSpace refPartition ↦ refObsProb I.belief u₀ 0 := by
      simpa only [infoObsProb_refObs0, Function.comp_def, id_eq] using
        (continuous_infoObsProb_ref refObs0).comp
          (continuous_id.prodMk (continuous_const : Continuous fun _ : InfoSpace refPartition ↦ u₀))
    have hopen0 : IsOpen {I : InfoSpace refPartition | 0 < refObsProb I.belief u₀ 0} :=
      isOpen_lt continuous_const hcont0
    have hconst : ∀ᶠ I in 𝓝 I₀,
        filterUpdate refPartition refStateKernel refZeroMassRef refObs0.1 refObs0.2 I.belief u₀ =
          diracProba refZero :=
      Filter.eventually_of_mem (hopen0.mem_nhds hp₀) fun I hI ↦ by
        change filterUpdate refPartition refStateKernel refZeroMassRef 0 refObs0.2 I.belief u₀ = _
        exact filterUpdate_refObs0_of_pos hI
    rw [ContinuousAt, hconst.self_of_nhds]
    exact tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm)
  · change 0 < refObsProb I₀.belief u₀ 1 at hp₀
    rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro φ
    have hcont_prob : Continuous fun I : InfoSpace refPartition ↦ refObsProb I.belief u₀ 1 := by
      simpa only [infoObsProb_refObs1, Function.comp_def, id_eq] using
        (continuous_infoObsProb_ref refObs1).comp
          (continuous_id.prodMk (continuous_const : Continuous fun _ : InfoSpace refPartition ↦ u₀))
    let U : Set (InfoSpace refPartition) :=
      {I | refObsProb I₀.belief u₀ 1 / 2 < refObsProb I.belief u₀ 1}
    have hU : U ∈ 𝓝 I₀ := (isOpen_lt continuous_const hcont_prob).mem_nhds (by dsimp [U]; linarith)
    have hI_int : ∀ I ∈ U, ∫ y, φ y ∂(filterUpdate refPartition refStateKernel refZeroMassRef
          refObs1.1 refObs1.2 I.belief u₀ : Measure RefState) =
        ∫ y in refPartition.obsClass 1,
          (refPredInteriorDensity I.belief u₀ y / refObsProb I.belief u₀ 1) * φ y ∂refLeb := by
      intro I hI
      have hpos : 0 < refObsProb I.belief u₀ 1 := lt_trans (by positivity) hI
      have hpos_cp : 0 < classProb refPartition refStateKernel I.belief u₀ 1 :=
        (classProb_refStateKernel_eq I.belief u₀ 1).symm ▸ hpos
      have hmeas : (filterUpdate refPartition refStateKernel refZeroMassRef refObs1.1 refObs1.2
          I.belief u₀ : Measure RefState) = (refDomMeasure 1).withDensity
          (fun y ↦ ENNReal.ofReal (refPredInteriorDensity I.belief u₀ y /
            refObsProb I.belief u₀ 1)) := by
        change (filterUpdate refPartition refStateKernel refZeroMassRef 1 refObs1.2
            I.belief u₀ : Measure RefState) = _
        rw [filterUpdate_of_pos _ _ _ 1 refObs1.2 hpos_cp]
        exact refFilter_lower_interior_domMeasure I.belief u₀ _
      rw [hmeas]
      let g : RefState → ℝ≥0 := fun y ↦
        Real.toNNReal (refPredInteriorDensity I.belief u₀ y / refObsProb I.belief u₀ 1)
      have hg_meas : Measurable g :=
        ((continuous_refPredInteriorDensity I.belief u₀).measurable.div_const _).real_toNNReal
      have heq_dens : (fun y ↦ ENNReal.ofReal
          (refPredInteriorDensity I.belief u₀ y / refObsProb I.belief u₀ 1)) =
          fun y ↦ (g y : ℝ≥0∞) := rfl
      rw [heq_dens, refDomMeasure_one, integral_withDensity_eq_integral_smul hg_meas]
      refine setIntegral_congr_fun (refPartition.measurableSet_obsClass 1) fun y _ ↦ ?_
      have hnn : 0 ≤ refPredInteriorDensity I.belief u₀ y / refObsProb I.belief u₀ 1 :=
        div_nonneg (refPredInteriorDensity_nonneg I.belief u₀ y) hpos.le
      simp only [g, NNReal.smul_def, Real.coe_toNNReal _ hnn, smul_eq_mul]
    let μ₁ := refLeb.restrict (refPartition.obsClass 1)
    let bound := ((25 : ℝ) / 2) / (refObsProb I₀.belief u₀ 1 / 2) * ‖φ‖
    have h_ten : Tendsto (fun I : InfoSpace refPartition ↦
        ∫ y, (refPredInteriorDensity I.belief u₀ y / refObsProb I.belief u₀ 1) * φ y ∂μ₁)
        (𝓝 I₀) (𝓝 (∫ y,
          (refPredInteriorDensity I₀.belief u₀ y / refObsProb I₀.belief u₀ 1) * φ y ∂μ₁)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ bound)
        (Filter.Eventually.of_forall fun I ↦
          (((continuous_refPredInteriorDensity I.belief u₀).measurable.div_const _).mul
            φ.continuous.measurable).aestronglyMeasurable)
        (Filter.eventually_of_mem hU fun I hI ↦ ae_of_all _ fun y ↦ by
          have hpos : 0 < refObsProb I.belief u₀ 1 := lt_trans (by positivity) hI
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
            (div_nonneg (refPredInteriorDensity_nonneg I.belief u₀ y) hpos.le),
            ← Real.norm_eq_abs]
          refine mul_le_mul
            (div_le_div₀ (by positivity) (abs_refPredInteriorDensity_le I.belief u₀ y)
              (by positivity) hI.le)
            (φ.norm_coe_le_norm y) (norm_nonneg _) (by positivity))
        (integrable_const bound)
        (ae_of_all _ fun y ↦ (((continuous_integral_refState_of_continuous
          (continuous_refInteriorDensity.comp
            (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).comp
          InfoSpace.continuous_belief).continuousAt.div hcont_prob.continuousAt hp₀.ne').mul
          continuousAt_const)
    rw [hI_int I₀ (by dsimp [U]; linarith)]
    refine h_ten.congr' (Filter.eventually_of_mem hU fun I hI ↦ ?_)
    exact (hI_int I hI).symm
  · change 0 < refObsProb I₀.belief u₀ 2 at hp₀
    rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro φ
    have hcont_prob : Continuous fun I : InfoSpace refPartition ↦ refObsProb I.belief u₀ 2 := by
      simpa only [infoObsProb_refObs2, Function.comp_def, id_eq] using
        (continuous_infoObsProb_ref refObs2).comp
          (continuous_id.prodMk (continuous_const : Continuous fun _ : InfoSpace refPartition ↦ u₀))
    let U : Set (InfoSpace refPartition) :=
      {I | refObsProb I₀.belief u₀ 2 / 2 < refObsProb I.belief u₀ 2}
    have hU : U ∈ 𝓝 I₀ := (isOpen_lt continuous_const hcont_prob).mem_nhds (by dsimp [U]; linarith)
    have hI_int : ∀ I ∈ U, ∫ y, φ y ∂(filterUpdate refPartition refStateKernel refZeroMassRef
          refObs2.1 refObs2.2 I.belief u₀ : Measure RefState) =
        ∫ y in refPartition.obsClass 2,
          (refPredInteriorDensity I.belief u₀ y / refObsProb I.belief u₀ 2) * φ y ∂refLeb := by
      intro I hI
      have hpos : 0 < refObsProb I.belief u₀ 2 := lt_trans (by positivity) hI
      have hpos_cp : 0 < classProb refPartition refStateKernel I.belief u₀ 2 :=
        (classProb_refStateKernel_eq I.belief u₀ 2).symm ▸ hpos
      have hmeas : (filterUpdate refPartition refStateKernel refZeroMassRef refObs2.1 refObs2.2
          I.belief u₀ : Measure RefState) = (refDomMeasure 2).withDensity
          (fun y ↦ ENNReal.ofReal (refPredInteriorDensity I.belief u₀ y /
            refObsProb I.belief u₀ 2)) := by
        change (filterUpdate refPartition refStateKernel refZeroMassRef 2 refObs2.2
            I.belief u₀ : Measure RefState) = _
        rw [filterUpdate_of_pos _ _ _ 2 refObs2.2 hpos_cp]
        exact refFilter_upper_interior_domMeasure I.belief u₀ _
      rw [hmeas]
      let g : RefState → ℝ≥0 := fun y ↦
        Real.toNNReal (refPredInteriorDensity I.belief u₀ y / refObsProb I.belief u₀ 2)
      have hg_meas : Measurable g :=
        ((continuous_refPredInteriorDensity I.belief u₀).measurable.div_const _).real_toNNReal
      have heq_dens : (fun y ↦ ENNReal.ofReal
          (refPredInteriorDensity I.belief u₀ y / refObsProb I.belief u₀ 2)) =
          fun y ↦ (g y : ℝ≥0∞) := rfl
      rw [heq_dens, refDomMeasure_two, integral_withDensity_eq_integral_smul hg_meas]
      refine setIntegral_congr_fun (refPartition.measurableSet_obsClass 2) fun y _ ↦ ?_
      have hnn : 0 ≤ refPredInteriorDensity I.belief u₀ y / refObsProb I.belief u₀ 2 :=
        div_nonneg (refPredInteriorDensity_nonneg I.belief u₀ y) hpos.le
      simp only [g, NNReal.smul_def, Real.coe_toNNReal _ hnn, smul_eq_mul]
    let μ₂ := refLeb.restrict (refPartition.obsClass 2)
    let bound := ((25 : ℝ) / 2) / (refObsProb I₀.belief u₀ 2 / 2) * ‖φ‖
    have h_ten : Tendsto (fun I : InfoSpace refPartition ↦
        ∫ y, (refPredInteriorDensity I.belief u₀ y / refObsProb I.belief u₀ 2) * φ y ∂μ₂)
        (𝓝 I₀) (𝓝 (∫ y,
          (refPredInteriorDensity I₀.belief u₀ y / refObsProb I₀.belief u₀ 2) * φ y ∂μ₂)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ bound)
        (Filter.Eventually.of_forall fun I ↦
          (((continuous_refPredInteriorDensity I.belief u₀).measurable.div_const _).mul
            φ.continuous.measurable).aestronglyMeasurable)
        (Filter.eventually_of_mem hU fun I hI ↦ ae_of_all _ fun y ↦ by
          have hpos : 0 < refObsProb I.belief u₀ 2 := lt_trans (by positivity) hI
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
            (div_nonneg (refPredInteriorDensity_nonneg I.belief u₀ y) hpos.le),
            ← Real.norm_eq_abs]
          refine mul_le_mul
            (div_le_div₀ (by positivity) (abs_refPredInteriorDensity_le I.belief u₀ y)
              (by positivity) hI.le)
            (φ.norm_coe_le_norm y) (norm_nonneg _) (by positivity))
        (integrable_const bound)
        (ae_of_all _ fun y ↦ (((continuous_integral_refState_of_continuous
          (continuous_refInteriorDensity.comp
            (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).comp
          InfoSpace.continuous_belief).continuousAt.div hcont_prob.continuousAt hp₀.ne').mul
          continuousAt_const)
    rw [hI_int I₀ (by dsimp [U]; linarith)]
    refine h_ten.congr' (Filter.eventually_of_mem hU fun I hI ↦ ?_)
    exact (hI_int I hI).symm
  · change 0 < refObsProb I₀.belief u₀ 3 at hp₀
    have hcont3 : Continuous fun I : InfoSpace refPartition ↦ refObsProb I.belief u₀ 3 := by
      simpa only [infoObsProb_refObs3, Function.comp_def, id_eq] using
        (continuous_infoObsProb_ref refObs3).comp
          (continuous_id.prodMk (continuous_const : Continuous fun _ : InfoSpace refPartition ↦ u₀))
    have hopen3 : IsOpen {I : InfoSpace refPartition | 0 < refObsProb I.belief u₀ 3} :=
      isOpen_lt continuous_const hcont3
    have hconst : ∀ᶠ I in 𝓝 I₀,
        filterUpdate refPartition refStateKernel refZeroMassRef refObs3.1 refObs3.2 I.belief u₀ =
          diracProba refOne :=
      Filter.eventually_of_mem (hopen3.mem_nhds hp₀) fun I hI ↦ by
        change filterUpdate refPartition refStateKernel refZeroMassRef 3 refObs3.2 I.belief u₀ = _
        exact filterUpdate_refObs3_of_pos hI
    rw [ContinuousAt, hconst.self_of_nhds]
    exact tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm)

/-- Global weak continuity of the reference information-state kernel $\mathcal{K}$ on
$\mathcal{I} \times \mathcal{U}$. -/
theorem isWeaklyContinuousInfoKernel_refInfoKernel :
    IsWeaklyContinuousInfoKernel refInfoKernel :=
  isWeaklyContinuousInfoKernel_of_branchConditions
    continuous_infoObsProb_ref continuousOn_filterUpdate_ref

/-! ### Bellman equation and existence of stationary deterministic optimal policy -/

/-- Target state $x_{\mathrm{tar}} = 0.6$. -/
noncomputable def refTarget : ℝ := 6 / 10
/-- Quadratic tracking weight $q = 1$. -/
noncomputable def refCostQ : ℝ := 1
/-- Quadratic control penalty weight $r = 0.05$. -/
noncomputable def refCostR : ℝ := 5 / 100
/-- Lower saturation boundary penalty $M_0 = 2$. -/
noncomputable def refPenalty0 : ℝ := 2
/-- Upper saturation boundary penalty $M_1 = 2$. -/
noncomputable def refPenalty1 : ℝ := 2
/-- Reference discount factor $\alpha = 0.95$. -/
noncomputable def refAlpha : ℝ := 95 / 100

theorem refTarget_eq : refTarget = 6 / 10 := rfl
theorem refCostQ_eq : refCostQ = 1 := rfl
theorem refCostR_eq : refCostR = 5 / 100 := rfl
theorem refPenalty0_eq : refPenalty0 = 2 := rfl
theorem refPenalty1_eq : refPenalty1 = 2 := rfl

theorem refAlpha_nonneg : 0 ≤ refAlpha := by norm_num [refAlpha]
theorem refAlpha_lt_one : refAlpha < 1 := by norm_num [refAlpha]

/-- One-stage hidden-state cost $c(x, u) = q (x - x_{\mathrm{tar}})^2 + r u^2 +
M_0 \mathbf{1}_{\{0\}}(x) + M_1 \mathbf{1}_{\{1\}}(x)$. -/
noncomputable def refStageCost (p : RefState × RefAction) : ℝ :=
  refCostQ * ((p.1 : ℝ) - refTarget) ^ 2 + refCostR * (p.2 : ℝ) ^ 2 +
    ({refZero} : Set RefState).indicator (fun _ ↦ refPenalty0) p.1 +
    ({refOne} : Set RefState).indicator (fun _ ↦ refPenalty1) p.1

theorem measurable_refStageCost : Measurable refStageCost := by
  have h1 : Measurable fun p : RefState × RefAction ↦
      refCostQ * ((p.1 : ℝ) - refTarget) ^ 2 + refCostR * (p.2 : ℝ) ^ 2 :=
    (measurable_const.mul ((measurable_subtype_coe.comp measurable_fst).sub
      measurable_const |>.pow_const 2)).add
      (measurable_const.mul ((measurable_subtype_coe.comp measurable_snd).pow_const 2))
  have h0 : Measurable fun p : RefState × RefAction ↦
      ({refZero} : Set RefState).indicator (fun _ ↦ refPenalty0) p.1 :=
    (measurable_const.indicator (measurableSet_singleton refZero)).comp measurable_fst
  have h2 : Measurable fun p : RefState × RefAction ↦
      ({refOne} : Set RefState).indicator (fun _ ↦ refPenalty1) p.1 :=
    (measurable_const.indicator (measurableSet_singleton refOne)).comp measurable_fst
  exact (h1.add h0).add h2

theorem refStageCost_nonneg (p : RefState × RefAction) : 0 ≤ refStageCost p := by
  dsimp [refStageCost, refCostQ, refCostR, refPenalty0, refPenalty1]
  have hp0 : 0 ≤ ({refZero} : Set RefState).indicator (fun _ ↦ (2 : ℝ)) p.1 :=
    Set.indicator_nonneg (fun _ _ ↦ by norm_num) p.1
  have hp1 : 0 ≤ ({refOne} : Set RefState).indicator (fun _ ↦ (2 : ℝ)) p.1 :=
    Set.indicator_nonneg (fun _ _ ↦ by norm_num) p.1
  positivity

theorem refStageCost_le (p : RefState × RefAction) : refStageCost p ≤ 241 / 100 := by
  have hsq : ((p.1 : ℝ) - refTarget) ^ 2 ≤ 36 / 100 := by
    have h0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
    have h1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
    rw [refTarget]; nlinarith
  have hu : (p.2 : ℝ) ^ 2 ≤ 1 := by
    have hmem : (p.2 : ℝ) ∈ (({-1, 0, 1} : Finset ℝ) : Set ℝ) := p.2.2
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h <;> rw [h] <;> norm_num
  have hind : ({refZero} : Set RefState).indicator (fun _ ↦ refPenalty0) p.1 +
      ({refOne} : Set RefState).indicator (fun _ ↦ refPenalty1) p.1 ≤ 2 := by
    by_cases h0 : p.1 = refZero
    · rw [Set.indicator_of_mem h0, Set.indicator_of_notMem (by simp [h0, refZero_ne_refOne])]
      norm_num [refPenalty0]
    · by_cases h1 : p.1 = refOne
      · rw [Set.indicator_of_notMem (by simp [h0]), Set.indicator_of_mem h1]
        norm_num [refPenalty1]
      · rw [Set.indicator_of_notMem (by simp [h0]), Set.indicator_of_notMem (by simp [h1])]
        norm_num
  dsimp [refStageCost, refCostQ, refCostR] at *; linarith

/-- `BoundedStageCost` bundle for `refStageCost` with sharp bound $C_c = 2.41$. -/
noncomputable def refBoundedStageCost : BoundedStageCost refStageCost where
  measurable_c := measurable_refStageCost
  bound := 241 / 100
  bound_nonneg := by norm_num
  abs_le x u := (abs_of_nonneg (refStageCost_nonneg (x, u))).trans_le (refStageCost_le (x, u))

/-- Explicit closed-form filtered one-stage cost $g((j, \mu), u)$ for the reference model. -/
theorem filteredCost_refStageCost_eq (I : InfoSpace refPartition) (u : RefAction) :
    filteredCost refStageCost I u =
      refCostQ * (∫ x, ((x : ℝ) - refTarget) ^ 2 ∂(I.belief : Measure RefState)) +
        refCostR * (u : ℝ) ^ 2 +
        refPenalty0 * (I.belief : Measure RefState).real {refZero} +
        refPenalty1 * (I.belief : Measure RefState).real {refOne} := by
  rw [filteredCost_apply]
  let ν : Measure RefState := (I.belief : Measure RefState)
  have hcont_q : Continuous fun x : RefState ↦ refCostQ * ((x : ℝ) - refTarget) ^ 2 :=
    continuous_const.mul ((Continuous.sub continuous_subtype_val continuous_const).pow 2)
  have hInt_q : Integrable (fun x : RefState ↦ refCostQ * ((x : ℝ) - refTarget) ^ 2) ν := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_q.continuousOn
    exact Integrable.of_bound hcont_q.aestronglyMeasurable B (ae_of_all _ fun x ↦ hB x (mem_univ x))
  have hInt_c : Integrable (fun _ : RefState ↦ refCostR * (u : ℝ) ^ 2) ν := integrable_const _
  have hInt_0 : Integrable
      (fun x : RefState ↦ ({refZero} : Set RefState).indicator (fun _ ↦ refPenalty0) x) ν :=
    (integrable_const refPenalty0).indicator (measurableSet_singleton refZero)
  have hInt_1 : Integrable
      (fun x : RefState ↦ ({refOne} : Set RefState).indicator (fun _ ↦ refPenalty1) x) ν :=
    (integrable_const refPenalty1).indicator (measurableSet_singleton refOne)
  have hInt_qc : Integrable
      (fun x : RefState ↦ refCostQ * ((x : ℝ) - refTarget) ^ 2 + refCostR * (u : ℝ) ^ 2) ν :=
    hInt_q.add hInt_c
  have hInt_qc0 : Integrable
      (fun x : RefState ↦ refCostQ * ((x : ℝ) - refTarget) ^ 2 + refCostR * (u : ℝ) ^ 2 +
        ({refZero} : Set RefState).indicator (fun _ ↦ refPenalty0) x) ν :=
    hInt_qc.add hInt_0
  have hsplit : (∫ x, refStageCost (x, u) ∂ν) =
      (∫ x, refCostQ * ((x : ℝ) - refTarget) ^ 2 ∂ν) +
        (∫ _ : RefState, refCostR * (u : ℝ) ^ 2 ∂ν) +
        (∫ x, ({refZero} : Set RefState).indicator (fun _ ↦ refPenalty0) x ∂ν) +
        (∫ x, ({refOne} : Set RefState).indicator (fun _ ↦ refPenalty1) x ∂ν) := by
    dsimp only [refStageCost]
    rw [integral_add hInt_qc0 hInt_1, integral_add hInt_qc hInt_0, integral_add hInt_q hInt_c]
  rw [hsplit, integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_indicator (measurableSet_singleton refZero), setIntegral_const, smul_eq_mul,
    mul_comm _ refPenalty0, integral_indicator (measurableSet_singleton refOne),
    setIntegral_const, smul_eq_mul, mul_comm _ refPenalty1]

/-- Indicator evaluation of $\{0\}$ under an information-state belief via its class label. -/
theorem belief_real_refZero_eq_ite (I : InfoSpace refPartition) :
    (I.belief : Measure RefState).real {refZero} = if I.obsLabel = refObs0 then 1 else 0 := by
  rcases refObs_cases I.obsLabel with h0 | h1 | h2 | h3
  · simp only [h0, ↓reduceIte, Measure.real]
    have hμ : (I.belief : Measure RefState) {refZero} = 1 := by
      have := I.belief_obsClass_eq_one
      rwa [← I.val_obsLabel, h0, val_refObs0, refPartition_obsClass_zero] at this
    rw [hμ, ENNReal.toReal_one]
  · have hdisj : Disjoint ({refZero} : Set RefState) (refPartition.obsClass I.obsIndex) := by
      rw [← I.val_obsLabel, h1, val_refObs1, refPartition_obsClass_one, Set.disjoint_singleton_left]
      exact fun h ↦ lt_irrefl (0 : ℝ) h.1
    have hne : I.obsLabel ≠ refObs0 := fun h ↦
      absurd (congrArg (fun k : NonemptyObsClass refPartition ↦ k.1.1) (h1.symm.trans h))
        (by decide)
    simp only [hne, ↓reduceIte, Measure.real]
    rw [measure_mono_null (Set.subset_compl_iff_disjoint_right.mpr hdisj)
      I.belief_compl_obsClass_eq_zero, ENNReal.toReal_zero]
  · have hdisj : Disjoint ({refZero} : Set RefState) (refPartition.obsClass I.obsIndex) := by
      rw [← I.val_obsLabel, h2, val_refObs2, refPartition_obsClass_two, Set.disjoint_singleton_left]
      exact fun h ↦ absurd h.1 (by rw [refThreshold_eq]; norm_num)
    have hne : I.obsLabel ≠ refObs0 := fun h ↦
      absurd (congrArg (fun k : NonemptyObsClass refPartition ↦ k.1.1) (h2.symm.trans h))
        (by decide)
    simp only [hne, ↓reduceIte, Measure.real]
    rw [measure_mono_null (Set.subset_compl_iff_disjoint_right.mpr hdisj)
      I.belief_compl_obsClass_eq_zero, ENNReal.toReal_zero]
  · have hdisj : Disjoint ({refZero} : Set RefState) (refPartition.obsClass I.obsIndex) := by
      rw [← I.val_obsLabel, h3, val_refObs3, refPartition_obsClass_three, Set.disjoint_singleton]
      exact refZero_ne_refOne
    have hne : I.obsLabel ≠ refObs0 := fun h ↦
      absurd (congrArg (fun k : NonemptyObsClass refPartition ↦ k.1.1) (h3.symm.trans h))
        (by decide)
    simp only [hne, ↓reduceIte, Measure.real]
    rw [measure_mono_null (Set.subset_compl_iff_disjoint_right.mpr hdisj)
      I.belief_compl_obsClass_eq_zero, ENNReal.toReal_zero]

/-- Indicator evaluation of $\{1\}$ under an information-state belief via its class label. -/
theorem belief_real_refOne_eq_ite (I : InfoSpace refPartition) :
    (I.belief : Measure RefState).real {refOne} = if I.obsLabel = refObs3 then 1 else 0 := by
  rcases refObs_cases I.obsLabel with h0 | h1 | h2 | h3
  · have hdisj : Disjoint ({refOne} : Set RefState) (refPartition.obsClass I.obsIndex) := by
      rw [← I.val_obsLabel, h0, val_refObs0, refPartition_obsClass_zero, Set.disjoint_singleton]
      exact refZero_ne_refOne.symm
    have hne : I.obsLabel ≠ refObs3 := fun h ↦
      absurd (congrArg (fun k : NonemptyObsClass refPartition ↦ k.1.1) (h0.symm.trans h))
        (by decide)
    simp only [hne, ↓reduceIte, Measure.real]
    rw [measure_mono_null (Set.subset_compl_iff_disjoint_right.mpr hdisj)
      I.belief_compl_obsClass_eq_zero, ENNReal.toReal_zero]
  · have hdisj : Disjoint ({refOne} : Set RefState) (refPartition.obsClass I.obsIndex) := by
      rw [← I.val_obsLabel, h1, val_refObs1, refPartition_obsClass_one, Set.disjoint_singleton_left]
      exact fun h ↦ absurd h.2 (by rw [refThreshold_eq]; norm_num)
    have hne : I.obsLabel ≠ refObs3 := fun h ↦
      absurd (congrArg (fun k : NonemptyObsClass refPartition ↦ k.1.1) (h1.symm.trans h))
        (by decide)
    simp only [hne, ↓reduceIte, Measure.real]
    rw [measure_mono_null (Set.subset_compl_iff_disjoint_right.mpr hdisj)
      I.belief_compl_obsClass_eq_zero, ENNReal.toReal_zero]
  · have hdisj : Disjoint ({refOne} : Set RefState) (refPartition.obsClass I.obsIndex) := by
      rw [← I.val_obsLabel, h2, val_refObs2, refPartition_obsClass_two, Set.disjoint_singleton_left]
      exact fun h ↦ lt_irrefl (1 : ℝ) h.2
    have hne : I.obsLabel ≠ refObs3 := fun h ↦
      absurd (congrArg (fun k : NonemptyObsClass refPartition ↦ k.1.1) (h2.symm.trans h))
        (by decide)
    simp only [hne, ↓reduceIte, Measure.real]
    rw [measure_mono_null (Set.subset_compl_iff_disjoint_right.mpr hdisj)
      I.belief_compl_obsClass_eq_zero, ENNReal.toReal_zero]
  · simp only [h3, ↓reduceIte, Measure.real]
    have hμ : (I.belief : Measure RefState) {refOne} = 1 := by
      have := I.belief_obsClass_eq_one
      rwa [← I.val_obsLabel, h3, val_refObs3, refPartition_obsClass_three] at this
    rw [hμ, ENNReal.toReal_one]

/-- Joint continuity of the filtered one-stage cost $g(I, u)$ on $\mathcal{I} \times \mathcal{U}$.
-/
theorem continuous_filteredCost_refStageCost :
    Continuous
      (Function.uncurry (filteredCost refStageCost : InfoSpace refPartition → RefAction → ℝ)) := by
  refine continuous_prod_right_of_discrete fun u ↦ ?_
  dsimp only [Function.uncurry]
  simp_rw [filteredCost_refStageCost_eq, belief_real_refZero_eq_ite, belief_real_refOne_eq_ite]
  have h1 : Continuous fun I : InfoSpace refPartition ↦
      refCostQ * ∫ x, ((x : ℝ) - refTarget) ^ 2 ∂(I.belief : Measure RefState) :=
    continuous_const.mul ((continuous_integral_refState_of_continuous
      ((Continuous.sub continuous_subtype_val continuous_const).pow 2)).comp
      InfoSpace.continuous_belief)
  have h2 : Continuous fun I : InfoSpace refPartition ↦
      refPenalty0 * if I.obsLabel = refObs0 then (1 : ℝ) else 0 :=
    continuous_const.mul ((continuous_of_discreteTopology
      (f := fun k : NonemptyObsClass refPartition ↦ if k = refObs0 then (1 : ℝ) else 0)).comp
      InfoSpace.continuous_obsLabel)
  have h3 : Continuous fun I : InfoSpace refPartition ↦
      refPenalty1 * if I.obsLabel = refObs3 then (1 : ℝ) else 0 :=
    continuous_const.mul ((continuous_of_discreteTopology
      (f := fun k : NonemptyObsClass refPartition ↦ if k = refObs3 then (1 : ℝ) else 0)).comp
      InfoSpace.continuous_obsLabel)
  exact ((h1.add continuous_const).add h2).add h3

/-- `WeaklyContinuousDPModel` instantiation for the saturated reference model. -/
theorem weaklyContinuousDPModel_ref :
    WeaklyContinuousDPModel refPartition (filteredCost refStageCost) refInfoKernel where
  compact_𝒰 := inferInstance
  lowerSemicontinuous_g := continuous_filteredCost_refStageCost.lowerSemicontinuous
  weaklyContinuous_K := isWeaklyContinuousInfoKernel_refInfoKernel

/-- Canonical `MeasurableDPModel` for the exact reference model at discount factor $\alpha$. -/
noncomputable def measurableDPModel_ref (α : ℝ) :
    MeasurableDPModel refPartition (filteredCost refStageCost) refInfoKernel α :=
  exactMeasurableDPModel_of_countable_action refPartition refStateKernel refZeroMassRef
    refBoundedStageCost α

/-- Existence of a Borel measurable stationary deterministic optimal policy $f^* : \mathcal{I} \to
\{-1, 0, 1\}$ solving the reference discounted Bellman equation at $\alpha = 0.95$. -/
theorem exists_stationaryDeterministicPolicy_optimal_ref :
    (∀ I : InfoSpace refPartition,
      optimalDiscountedValue (filteredCost refStageCost) refInfoKernel refAlpha I =
        rawBellmanOp (filteredCost refStageCost) refInfoKernel refAlpha
          (optimalDiscountedValue (filteredCost refStageCost) refInfoKernel refAlpha) I) ∧
    (∀ W : BoundedBorelMap (InfoSpace refPartition) ℝ,
      (∀ I : InfoSpace refPartition,
          W I = rawBellmanOp (filteredCost refStageCost) refInfoKernel refAlpha W I) ↔
        ∀ I : InfoSpace refPartition,
          W I = optimalDiscountedValue (filteredCost refStageCost) refInfoKernel refAlpha I) ∧
    ∃ f_star : StationaryDeterministicPolicy refPartition RefAction,
      (∀ I : InfoSpace refPartition,
        optimalDiscountedValue (filteredCost refStageCost) refInfoKernel refAlpha I =
          filteredCost refStageCost I (f_star.selector I) +
            refAlpha * ∫ I',
              optimalDiscountedValue (filteredCost refStageCost) refInfoKernel refAlpha I'
              ∂refInfoKernel (I, f_star.selector I)) ∧
      (∀ I : InfoSpace refPartition,
        policyDiscountedCost (filteredCost refStageCost) refInfoKernel refAlpha
            f_star.toRandomizedHistoryPolicy I =
          optimalDiscountedValue (filteredCost refStageCost) refInfoKernel refAlpha I) :=
  exists_stationaryDeterministicPolicy_optimal_filteredCost refPartition refStateKernel
    refZeroMassRef refBoundedStageCost weaklyContinuousDPModel_ref refAlpha_nonneg refAlpha_lt_one

/-- Explicit four-branch Bellman fixed-point equation for the reference optimal value $V^*$. -/
theorem refBellman_equation (I : InfoSpace refPartition) :
    optimalDiscountedValue (filteredCost refStageCost) refInfoKernel refAlpha I =
      ⨅ u : RefAction,
        (filteredCost refStageCost I u +
          refAlpha * (refObsProb I.belief u 0 *
            optimalDiscountedValue (filteredCost refStageCost) refInfoKernel refAlpha
              (refInfoUpdate I u refObs0) +
            refObsProb I.belief u 1 *
              optimalDiscountedValue (filteredCost refStageCost) refInfoKernel refAlpha
                (refInfoUpdate I u refObs1) +
            refObsProb I.belief u 2 *
              optimalDiscountedValue (filteredCost refStageCost) refInfoKernel refAlpha
                (refInfoUpdate I u refObs2) +
            refObsProb I.belief u 3 *
              optimalDiscountedValue (filteredCost refStageCost) refInfoKernel refAlpha
                (refInfoUpdate I u refObs3))) := by
  have h := exists_stationaryDeterministicPolicy_optimal_ref.1 I
  rw [h]
  change ⨅ u : RefAction, (filteredCost refStageCost I u +
    refAlpha * ∫ I', optimalDiscountedValue (filteredCost refStageCost) refInfoKernel refAlpha I'
      ∂refInfoKernel (I, u)) = _
  refine congrArg sInf (Set.ext fun y ↦ ?_)
  simp_rw [integral_refInfoKernel]

end Papers.arxiv_2608_13825
