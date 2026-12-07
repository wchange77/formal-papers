module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Christoforos N.
   Hadjicostis, Karl H. Johansson, "Fast Quantized Average Consensus over Static and Dynamic
   Directed Graphs", arXiv:2103.05172 (v1), https://arxiv.org/abs/2103.05172. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05172.Absorption
public import Papers.arxiv_2103_05172.DynamicGraph
public import Papers.arxiv_2103_05172.Example1
public import Papers.arxiv_2103_05172.MultiPhase

/-!
# Probabilistic and Almost-Sure Quantized Average Consensus over Dynamic Digraphs

This module formalizes the convergence analysis of the dynamic quantized mass-splitting consensus
algorithm (Algorithm 2) over deterministic joint-connectivity switching digraphs and random i.i.d.
digraph ensembles from Rikos, Hadjicostis, and Johansson (*Fast Quantized Average Consensus over
Static and Dynamic Directed Graphs*, arXiv:2103.05172v1), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_05172.remark5_dynTransitionMatrix_const`,
  `Papers.arxiv_2103_05172.theorem2_dynamic_quantized_average_consensus`,
  `Papers.arxiv_2103_05172.theorem2_dynamic_strict_quantized_average_consensus`,
  `Papers.arxiv_2103_05172.theorem2_dynamic_almost_sure_consensus`
- `Papers.arxiv_2103_05172.ensembleTrajectoryMeasure`,
  `Papers.arxiv_2103_05172.runEnsembleTrajectory`,
  `Papers.arxiv_2103_05172.theorem2_dynamic_iid_quantized_average_consensus`,
  `Papers.arxiv_2103_05172.theorem2_dynamic_iid_almost_sure_consensus`
- `Papers.arxiv_2103_05172.example1_theorem2_dynamic_nonvacuous`,
  `Papers.arxiv_2103_05172.example1_theorem2_iid_nonvacuous`

## Source correspondence

- `Quant_Journal_MassSplitting_20_AUTO_v05.tex`:
  Section 5 (Assumption 1, Algorithm 2, Remark 5 lines 1415–1419) and Section 5.1 (Theorem 2
  `` lines 1501–1566, Remark 6 lines 1568–1576, and
  finite-time convergence lines 1579–1582).

## Formalization Notes

None.
-/

public section

open Finset Function Matrix MeasureTheory ProbabilityTheory Relation

namespace Papers.arxiv_2103_05172

/-! ### 1. Static Reduction of Dynamic Transition Matrices -/

section StaticReduction
variable {V : Type*} [Fintype V]

/-- On a constant sequence `fun _ ↦ G`, `dynTransitionMatrix` equals `transitionMatrix G`. -/
theorem remark5_dynTransitionMatrix_const (G : Digraph V) (k : ℕ) :
    dynTransitionMatrix (fun _ ↦ G) k = transitionMatrix G := by rfl

/-- On a constant sequence `fun _ ↦ G`, `matrixSeqProd` reduces to `transitionMatrix G ^ K`. -/
theorem remark5_matrixSeqProd_const [DecidableEq V] (G : Digraph V) (k₀ K : ℕ) :
    matrixSeqProd (dynTransitionMatrix (fun _ ↦ G)) k₀ K = transitionMatrix G ^ K :=
  matrixSeqProd_const (transitionMatrix G) k₀ K

end StaticReduction

/-! ### 2. Dynamic Convergence under Deterministic Window Connectivity -/

section DynamicWindowConvergence
variable {V : Type*} [Fintype V]

private def dynStateInv (y₀ : V → ℤ) (s : AlgState V) : Prop :=
  ConservesInitialMass y₀ s ∧ tokenSqSum s ≤ tokenSqSum (initState y₀)
private lemma dynStateInv_initState (y₀ : V → ℤ) : dynStateInv y₀ (initState y₀) :=
  ⟨conservesInitialMass_initState y₀, le_rfl⟩
private lemma dynStateInv_stepState (ord : V ≃ Fin (Fintype.card V)) {y₀ : V → ℤ}
    {s : AlgState V} (hs : dynStateInv y₀ s) (σ : V → V) : dynStateInv y₀ (s.stepState ord σ) :=
  ⟨hs.1.stepState ord σ, (tokenSqSum_stepState_le ord s σ).trans hs.2⟩
private noncomputable def finStepsRouting (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V)
    {K : ℕ} (η : Fin K → StepTable V) (t : ℕ) (l : V) : V :=
  if ht : t < K then
    η ⟨t, ht⟩ l ((runFinSteps ord s t (fun i : Fin t ↦ η ⟨i.1, i.2.trans ht⟩)).loc l) else l
private lemma runFinSteps_prefix_eq_runStepsFrom (ord : V ≃ Fin (Fintype.card V))
    (s : AlgState V) {K : ℕ} (η : Fin K → StepTable V) : ∀ (k : ℕ) (hk : k ≤ K),
      runFinSteps ord s k (fun i : Fin k ↦ η ⟨i.1, lt_of_lt_of_le i.2 hk⟩) =
        runStepsFrom ord s (finStepsRouting ord s η) k
  | 0, _ => by rw [runFinSteps_zero, runStepsFrom_zero]
  | k + 1, hk => by
    have hk_lt : k < K := hk
    rw [runFinSteps_succ, runStepsFrom_succ]; simp only [Fin.val_castSucc, Fin.val_last]
    have hrout : (fun l ↦ η ⟨k, hk_lt⟩ l ((runFinSteps ord s k
        (fun i : Fin k ↦ η ⟨i.1, lt_of_lt_of_le i.2 (le_of_lt hk_lt)⟩)).loc l)) =
        finStepsRouting ord s η k := funext fun l ↦ by simp [finStepsRouting, hk_lt]
    rw [hrout, runFinSteps_prefix_eq_runStepsFrom ord s η k (le_of_lt hk_lt)]
private lemma exists_target_drop_finSteps (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ)
    (W : ℕ) (s' : AlgState V) (hs' : dynStateInv y₀ s') (hnot : ¬ IsAbsorbingConsensus y₀ s') :
    ∃ j : V, ∀ (η₀ : Fin W → StepTable V) (ξ : StepTable V),
      (∀ l : V, (runFinSteps ord s' W η₀).loc l = j) →
        statePotential y₀ ((runFinSteps ord s' W η₀).stepState ord
          (fun l ↦ ξ l ((runFinSteps ord s' W η₀).loc l))) + 1 ≤ statePotential y₀ s' := by
  obtain ⟨j, hj⟩ := exists_target_node_of_not_isAbsorbingConsensus ord hs'.1 hs'.2 hnot
  refine ⟨j, fun η₀ ξ hloc ↦ ?_⟩
  rw [runFinSteps_prefix_eq_runStepsFrom ord s' η₀ W le_rfl] at hloc ⊢
  exact hj (finStepsRouting ord s' η₀) W _ hloc
private lemma exists_eps_pow_eq (M : ℕ) (hM : 0 < M) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) :
    ∃ ε' : ℝ, 0 < ε' ∧ ε' < 1 ∧ (1 - ε') ^ M = p₀ := by
  have hM_pos : 0 < (M : ℝ) := by exact_mod_cast hM
  let r : ℝ := (2 : ℝ) ^ (Real.logb 2 p₀ / (M : ℝ))
  have hr_pow : r ^ M = p₀ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      div_mul_cancel₀ _ (ne_of_gt hM_pos), Real.rpow_logb (by norm_num) (by norm_num) hp₀]
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (Real.logb_neg (by norm_num) hp₀ hp₁) hM_pos)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  exact ⟨1 - r, by linarith, by linarith, by simpa using hr_pow⟩
private lemma measure_eq_one_of_forall_lt_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {S : Set α}
    (hge : ∀ p₀ : ℝ, 0 < p₀ → p₀ < 1 → ENNReal.ofReal p₀ ≤ μ S) : μ S = 1 := by
  have hle : μ S ≤ 1 := prob_le_one
  by_contra hnot
  have hfin : μ S ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le (lt_of_le_of_ne hle hnot) le_top)
  let r : ℝ := (μ S).toReal
  have hofReal_r : ENNReal.ofReal r = μ S := ENNReal.ofReal_toReal hfin
  have hr_lt : r < 1 := by
    by_contra hr_ge; push Not at hr_ge
    exact hnot (le_antisymm hle (ENNReal.ofReal_one ▸ hofReal_r ▸ ENNReal.ofReal_le_ofReal hr_ge))
  have hm := hge ((r + 1) / 2) (by positivity) (by linarith)
  rw [← hofReal_r, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hm; linarith
private lemma reachesConsensus_of_forall_absorbing [Nonempty V] (ord : V ≃ Fin (Fintype.card V))
    {y₀ : V → ℤ} {ξ : ℕ → StepTable V} {k₀ : ℕ}
    (h : ∀ k ≥ k₀, IsAbsorbingConsensus y₀ (runTrajectory ord y₀ ξ k)) :
    ReachesQuantizedAverageConsensusFrom y₀ (fun k j ↦ (runTrajectory ord y₀ ξ k).stateQ j) k₀ := by
  have h0 : IsAbsorbingConsensus y₀ (runSteps ord y₀ (trajectoryRouting ord y₀ ξ) k₀) :=
    runTrajectory_eq_runSteps ord y₀ ξ k₀ ▸ h k₀ le_rfl
  simpa only [← runTrajectory_eq_runSteps] using h0.reachesQuantizedAverageConsensusFrom ord
private lemma stateQ_eq_yIns_of_forall_absorbing (ord : V ≃ Fin (Fintype.card V))
    {y₀ : V → ℤ} {ξ : ℕ → StepTable V} {k₀ k : ℕ}
    (h : ∀ t ≥ k₀, IsAbsorbingConsensus y₀ (runTrajectory ord y₀ ξ t)) (hk : k₀ ≤ k) :
    (runTrajectory ord y₀ ξ k).stateQ = (runTrajectory ord y₀ ξ k₀).yIns := by
  have h0 : IsAbsorbingConsensus y₀ (runSteps ord y₀ (trajectoryRouting ord y₀ ξ) k₀) :=
    runTrajectory_eq_runSteps ord y₀ ξ k₀ ▸ h k₀ le_rfl
  rw [runTrajectory_eq_runSteps, runTrajectory_eq_runSteps]
  conv_lhs => rw [(Nat.add_sub_of_le hk).symm, runSteps_add]
  exact (h0.runStepsFrom_invariants ord
    (fun t ↦ trajectoryRouting ord y₀ ξ (k₀ + t)) (k - k₀)).2.2

section WindowMeasureTheorems
variable [Nonempty V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
  (ord : V ≃ Fin (Fintype.card V)) {G : ℕ → Digraph V} (hG : ∀ k : ℕ, (G k).IsLoopless)
  {G_nom : Digraph V} {l : ℕ}

/-- Absorbing consensus convergence under `UniformWindowConnectivity`. -/
theorem theorem2_uniformWindow_absorbing_consensus (hU : UniformWindowConnectivity G G_nom l)
    (y₀ : V → ℤ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ k₀ : ℕ, ENNReal.ofReal ((1 - ε) ^ (initialError y₀ + Fintype.card V)) ≤
      trajectoryMeasure G hG
        {ξ | ∀ k ≥ k₀, IsAbsorbingConsensus y₀ (runTrajectory ord y₀ ξ k)} := by
  let W : ℕ := l * (Fintype.card V - 1)
  let M : ℕ := statePotential y₀ (initState y₀) + 1
  have hN_pos : 0 < initialError y₀ + Fintype.card V :=
    Nat.add_pos_right (initialError y₀) Fintype.card_pos
  obtain ⟨ε', hε'₀, hε'₁, hε'_pow⟩ := exists_eps_pow_eq M (Nat.succ_pos _)
    (p₀ := (1 - ε) ^ (initialError y₀ + Fintype.card V))
    (pow_pos (show 0 < 1 - ε by linarith) _)
    (pow_lt_one₀ (by linarith) (by linarith) (ne_of_gt hN_pos))
  rw [← hε'_pow]
  exact exists_trajectoryMeasure_absorb_ge_pow ord y₀ hG (dynStateInv_initState y₀)
    (fun _ σ hs ↦ dynStateInv_stepState ord hs σ) (fun _ σ habs ↦ habs.stepState ord σ)
    (fun _ σ hs ↦ (statePotential_stepState_le ord hs.2 σ).1) W
    (exists_target_drop_finSteps ord y₀ W) (p := ((1 + (G_nom.maxOutDegree : ℝ))⁻¹) ^ W)
    (by positivity) (fun b j u ↦ dynTokenProb_of_uniformWindowConnectivity hU (b * (W + 1)) u j)
    (Nat.lt_succ_self _) hε'₀ hε'₁

/-- Oscillation-free quantized average consensus under `UniformWindowConnectivity`. -/
theorem theorem2_uniformWindow_quantized_average_consensus
    (hU : UniformWindowConnectivity G G_nom l) (y₀ : V → ℤ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ k₀ : ℕ, ENNReal.ofReal ((1 - ε) ^ (initialError y₀ + Fintype.card V)) ≤
      trajectoryMeasure G hG {ξ | ReachesQuantizedAverageConsensusFrom y₀
        (fun k j ↦ (runTrajectory ord y₀ ξ k).stateQ j) k₀} := by
  obtain ⟨k₀, hk₀⟩ := theorem2_uniformWindow_absorbing_consensus ord hG hU y₀ hε₀ hε₁
  exact ⟨k₀, hk₀.trans (measure_mono fun _ h ↦ reachesConsensus_of_forall_absorbing ord h)⟩

/-- Absorbing consensus convergence under general non-periodic `DynamicWindowAssumption`. -/
theorem theorem2_dynamic_absorbing_consensus {tseq : ℕ → ℕ}
    (hA2 : DynamicWindowAssumption G G_nom l tseq) (y₀ : V → ℤ) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε < 1) :
    ∃ k₀ : ℕ, ENNReal.ofReal ((1 - ε) ^ (initialError y₀ + Fintype.card V)) ≤
      trajectoryMeasure G hG
        {ξ | ∀ k ≥ k₀, IsAbsorbingConsensus y₀ (runTrajectory ord y₀ ξ k)} :=
  theorem2_uniformWindow_absorbing_consensus ord hG hA2.uniformWindowConnectivity_two_mul y₀ hε₀ hε₁

/-- Probabilistic oscillation-free quantized average consensus over dynamic digraphs under
non-periodic window connectivity `DynamicWindowAssumption`. -/
theorem theorem2_dynamic_quantized_average_consensus {tseq : ℕ → ℕ}
    (hA2 : DynamicWindowAssumption G G_nom l tseq) (y₀ : V → ℤ) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε < 1) :
    ∃ k₀ : ℕ, ENNReal.ofReal ((1 - ε) ^ (initialError y₀ + Fintype.card V)) ≤
      trajectoryMeasure G hG {ξ | ReachesQuantizedAverageConsensusFrom y₀
        (fun k j ↦ (runTrajectory ord y₀ ξ k).stateQ j) k₀} :=
  theorem2_uniformWindow_quantized_average_consensus ord hG hA2.uniformWindowConnectivity_two_mul
    y₀ hε₀ hε₁

/-- Probabilistic oscillation-free quantized average consensus over dynamic digraphs under strict
window-length bounds `DynamicWindowAssumptionStrict` (`0 < tseq (m + 1) - tseq m < l`). -/
theorem theorem2_dynamic_strict_quantized_average_consensus {tseq : ℕ → ℕ}
    (hA2 : DynamicWindowAssumptionStrict G G_nom l tseq) (y₀ : V → ℤ) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε < 1) :
    ∃ k₀ : ℕ, ENNReal.ofReal ((1 - ε) ^ (initialError y₀ + Fintype.card V)) ≤
      trajectoryMeasure G hG {ξ | ReachesQuantizedAverageConsensusFrom y₀
        (fun k j ↦ (runTrajectory ord y₀ ξ k).stateQ j) k₀} :=
  theorem2_dynamic_quantized_average_consensus ord hG hA2.toDynamicWindowAssumption y₀ hε₀ hε₁

/-- Dynamic floor-consensus specialization when `2 * initialRemainder y₀ ≤ Fintype.card V`. -/
theorem theorem2_dynamic_case1_floor_consensus {tseq : ℕ → ℕ}
    (hA2 : DynamicWindowAssumption G G_nom l tseq) (y₀ : V → ℤ)
    (hR : 2 * initialRemainder y₀ ≤ (Fintype.card V : ℤ)) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ k₀ : ℕ, ENNReal.ofReal ((1 - ε) ^ (initialError y₀ + Fintype.card V)) ≤
      trajectoryMeasure G hG
        {ξ | ∀ j : V, ∀ k ≥ k₀, (runTrajectory ord y₀ ξ k).stateQ j = floorAverage y₀} := by
  obtain ⟨k₀, hk₀⟩ := theorem2_dynamic_absorbing_consensus ord hG hA2 y₀ hε₀ hε₁
  exact ⟨k₀, hk₀.trans (measure_mono fun _ h j k hk ↦
    ((h k hk).yIns_eq_floorAverage_of_two_mul_rem_le hR j).2)⟩

/-- Dynamic node-partition specialization when `(Fintype.card V : ℤ) < 2 * initialRemainder y₀`. -/
theorem theorem2_dynamic_case2_partition_consensus [DecidableEq V] {tseq : ℕ → ℕ}
    (hA2 : DynamicWindowAssumption G G_nom l tseq) (y₀ : V → ℤ)
    (hR : (Fintype.card V : ℤ) < 2 * initialRemainder y₀) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ k₀ : ℕ, ENNReal.ofReal ((1 - ε) ^ (initialError y₀ + Fintype.card V)) ≤
      trajectoryMeasure G hG {ξ | ∃ V₁ V₂ : Finset V,
        Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Finset.univ ∧
          V₁.card = 2 * Fintype.card V - 2 * (initialRemainder y₀).toNat ∧
          V₂.card = 2 * (initialRemainder y₀).toNat - Fintype.card V ∧
          (∀ j ∈ V₁, ∀ k ≥ k₀, (runTrajectory ord y₀ ξ k).stateQ j = floorAverage y₀) ∧
          (∀ j ∈ V₂, ∀ k ≥ k₀, (runTrajectory ord y₀ ξ k).stateQ j = ceilAverage y₀)} := by
  obtain ⟨k₀, hk₀⟩ := theorem2_dynamic_absorbing_consensus ord hG hA2 y₀ hε₀ hε₁
  refine ⟨k₀, hk₀.trans (measure_mono fun ξ h ↦ ?_)⟩
  obtain ⟨V₁, V₂, hdisj, hunion, hc1, hc2, hV1, hV2⟩ :=
    (h k₀ le_rfl).exists_partition_of_lt_two_mul_rem hR
  exact ⟨V₁, V₂, hdisj, hunion, hc1, hc2,
    fun j hj k hk ↦ (congrFun (stateQ_eq_yIns_of_forall_absorbing ord h hk) j).trans (hV1 j hj).1,
    fun j hj k hk ↦ (congrFun (stateQ_eq_yIns_of_forall_absorbing ord h hk) j).trans (hV2 j hj).1⟩

/-- Almost-sure finite-time oscillation-free quantized average consensus over dynamic digraphs
under `DynamicWindowAssumption`. -/
theorem theorem2_dynamic_almost_sure_consensus {tseq : ℕ → ℕ}
    (hA2 : DynamicWindowAssumption G G_nom l tseq) (y₀ : V → ℤ) :
    trajectoryMeasure G hG
      {ξ | ReachesQuantizedAverageConsensus y₀
        (fun k j ↦ (runTrajectory ord y₀ ξ k).stateQ j)} = 1 := by
  refine measure_eq_one_of_forall_lt_one (trajectoryMeasure G hG) fun p₀ hp₀ hp₁ ↦ ?_
  rcases one_sub_targetEpsilon_pow_eq y₀ hp₀ hp₁ with ⟨hε₀, hε₁, hpow⟩
  obtain ⟨k₀, hk₀⟩ := theorem2_dynamic_quantized_average_consensus ord hG hA2 y₀ hε₀ hε₁
  rw [← hpow]; exact hk₀.trans (measure_mono fun _ h ↦ ⟨k₀, h⟩)

end WindowMeasureTheorems
end DynamicWindowConvergence

/-! ### 3. Dynamic Convergence over Random i.i.d. Digraph Ensembles -/

section RandomEnsembleConvergence

/-- Coupled one-step outcome `(θ, ξ)` of a topology index `θ : Θ` and a table `ξ : StepTable V`. -/
abbrev EnsembleStep (Θ V : Type*) := Θ × StepTable V

variable {Θ V : Type*}

section EnsembleCarrierAPI
variable [Fintype V]

/-- One-step joint probability `p_θ e.1 * stepTableProb (G_fam e.1) e.2` in an i.i.d. ensemble. -/
noncomputable def ensembleStepProb (G_fam : Θ → Digraph V) (p_θ : Θ → ℝ)
    (e : EnsembleStep Θ V) : ℝ := p_θ e.1 * stepTableProb (G_fam e.1) e.2

/-- Definitional unfolding of `ensembleStepProb`. -/
lemma ensembleStepProb_def (G_fam : Θ → Digraph V) (p_θ : Θ → ℝ) (e : EnsembleStep Θ V) :
    ensembleStepProb G_fam p_θ e = p_θ e.1 * stepTableProb (G_fam e.1) e.2 := by rfl

/-- Evaluation of `ensembleStepProb` on a pair `(θ, ξ)`. -/
@[simp, grind =] theorem ensembleStepProb_apply (G_fam : Θ → Digraph V) (p_θ : Θ → ℝ) (θ : Θ)
    (ξ : StepTable V) :
    ensembleStepProb G_fam p_θ (θ, ξ) = p_θ θ * stepTableProb (G_fam θ) ξ := by rfl

/-- Non-negativity of `ensembleStepProb` when `p_θ` is non-negative. -/
theorem ensembleStepProb_nonneg (G_fam : Θ → Digraph V) {p_θ : Θ → ℝ} (hp : ∀ θ : Θ, 0 ≤ p_θ θ)
    (e : EnsembleStep Θ V) : 0 ≤ ensembleStepProb G_fam p_θ e :=
  mul_nonneg (hp e.1) (stepTableProb_nonneg (G_fam e.1) e.2)

/-- Normalization of `ensembleStepProb` over `EnsembleStep Θ V`. -/
theorem sum_ensembleStepProb [Fintype Θ] [DecidableEq V] {G_fam : Θ → Digraph V}
    (hG : ∀ θ : Θ, (G_fam θ).IsLoopless) {p_θ : Θ → ℝ} (hp_sum : ∑ θ : Θ, p_θ θ = 1) :
    ∑ e : EnsembleStep Θ V, ensembleStepProb G_fam p_θ e = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [ensembleStepProb_apply, ← Finset.mul_sum, sum_stepTableProb (hG _), mul_one, hp_sum]

/-- One-step probability mass function (`PMF (EnsembleStep Θ V)`) of an i.i.d. digraph ensemble. -/
noncomputable def ensembleStepPMF [Fintype Θ] (G_fam : Θ → Digraph V)
    (hG : ∀ θ : Θ, (G_fam θ).IsLoopless) {p_θ : Θ → ℝ} (hp_nonneg : ∀ θ : Θ, 0 ≤ p_θ θ)
    (hp_sum : ∑ θ : Θ, p_θ θ = 1) : PMF (EnsembleStep Θ V) := by
  classical exact PMF.ofFintype (fun e ↦ ENNReal.ofReal (ensembleStepProb G_fam p_θ e)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ ↦ ensembleStepProb_nonneg G_fam hp_nonneg e),
      sum_ensembleStepProb hG hp_sum, ENNReal.ofReal_one])

/-- Evaluation of `ensembleStepPMF` at `e : EnsembleStep Θ V`. -/
@[simp, grind =] theorem ensembleStepPMF_apply [Fintype Θ] (G_fam : Θ → Digraph V)
    (hG : ∀ θ : Θ, (G_fam θ).IsLoopless) {p_θ : Θ → ℝ} (hp_nonneg : ∀ θ : Θ, 0 ≤ p_θ θ)
    (hp_sum : ∑ θ : Θ, p_θ θ = 1) (e : EnsembleStep Θ V) :
    ensembleStepPMF G_fam hG hp_nonneg hp_sum e = ENNReal.ofReal (ensembleStepProb G_fam p_θ e) :=
  by classical simp [ensembleStepPMF]

/-- Infinite-horizon i.i.d. trajectory measure on `ℕ → EnsembleStep Θ V`. -/
noncomputable def ensembleTrajectoryMeasure [Fintype Θ] [MeasurableSpace Θ] [MeasurableSpace V]
    (G_fam : Θ → Digraph V) (hG : ∀ θ : Θ, (G_fam θ).IsLoopless) {p_θ : Θ → ℝ}
    (hp_nonneg : ∀ θ : Θ, 0 ≤ p_θ θ) (hp_sum : ∑ θ : Θ, p_θ θ = 1) :
    Measure (ℕ → EnsembleStep Θ V) :=
  Measure.infinitePi (fun _ : ℕ ↦ (ensembleStepPMF G_fam hG hp_nonneg hp_sum).toMeasure)

/-- Definitional unfolding of `ensembleTrajectoryMeasure`. -/
lemma ensembleTrajectoryMeasure_def [Fintype Θ] [MeasurableSpace Θ] [MeasurableSpace V]
    (G_fam : Θ → Digraph V) (hG : ∀ θ : Θ, (G_fam θ).IsLoopless) {p_θ : Θ → ℝ}
    (hp_nonneg : ∀ θ : Θ, 0 ≤ p_θ θ) (hp_sum : ∑ θ : Θ, p_θ θ = 1) :
    ensembleTrajectoryMeasure G_fam hG hp_nonneg hp_sum =
      Measure.infinitePi (fun _ : ℕ ↦ (ensembleStepPMF G_fam hG hp_nonneg hp_sum).toMeasure) := by
  rfl

/-- `ensembleTrajectoryMeasure` is a probability measure on `ℕ → EnsembleStep Θ V`. -/
scoped instance instIsProbabilityMeasureEnsembleTrajectoryMeasure [Fintype Θ] [MeasurableSpace Θ]
    [MeasurableSpace V] (G_fam : Θ → Digraph V) (hG : ∀ θ : Θ, (G_fam θ).IsLoopless)
    {p_θ : Θ → ℝ} (hp_nonneg : ∀ θ : Θ, 0 ≤ p_θ θ) (hp_sum : ∑ θ : Θ, p_θ θ = 1) :
    IsProbabilityMeasure (ensembleTrajectoryMeasure G_fam hG hp_nonneg hp_sum) := by
  rw [ensembleTrajectoryMeasure_def]; infer_instance

/-- Coupled algorithm trajectory `runEnsembleTrajectory ord y₀ ω` on `ℕ → EnsembleStep Θ V`. -/
noncomputable def runEnsembleTrajectory (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ)
    (ω : ℕ → EnsembleStep Θ V) : ℕ → AlgState V := runTrajectory ord y₀ (fun k ↦ (ω k).2)

/-- Definitional unfolding of `runEnsembleTrajectory`. -/
lemma runEnsembleTrajectory_def (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ)
    (ω : ℕ → EnsembleStep Θ V) :
    runEnsembleTrajectory ord y₀ ω = runTrajectory ord y₀ (fun k ↦ (ω k).2) := by rfl

/-- At `k = 0`, `runEnsembleTrajectory ord y₀ ω 0 = initState y₀`. -/
@[simp] theorem runEnsembleTrajectory_zero (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ)
    (ω : ℕ → EnsembleStep Θ V) : runEnsembleTrajectory ord y₀ ω 0 = initState y₀ := by
  rw [runEnsembleTrajectory_def, runTrajectory_zero]

/-- One-step recurrence for `runEnsembleTrajectory`. -/
@[simp] theorem runEnsembleTrajectory_succ (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ)
    (ω : ℕ → EnsembleStep Θ V) (k : ℕ) :
    runEnsembleTrajectory ord y₀ ω (k + 1) = (runEnsembleTrajectory ord y₀ ω k).stepState ord
      (fun l ↦ (ω k).2 l ((runEnsembleTrajectory ord y₀ ω k).loc l)) := by
  rw [runEnsembleTrajectory_def, runTrajectory_succ, ← runEnsembleTrajectory_def]

end EnsembleCarrierAPI

private def ReachableFrom [Fintype V] (ord : V ≃ Fin (Fintype.card V))
    (s s' : AlgState V) : Prop := ∃ (ω : ℕ → V → V) (K : ℕ), runStepsFrom ord s ω K = s'
private lemma ReachableFrom.step [Fintype V] {ord : V ≃ Fin (Fintype.card V)} {s s' : AlgState V}
    (h : ReachableFrom ord s s') (σ : V → V) : ReachableFrom ord s (s'.stepState ord σ) := by
  rcases h with ⟨ω, K, rfl⟩
  let ω' : ℕ → V → V := fun t ↦ if t < K then ω t else σ
  have hpre : ∀ k ≤ K, runStepsFrom ord s ω' k = runStepsFrom ord s ω k := fun k hk ↦ by
    induction k with
    | zero => rw [runStepsFrom_zero, runStepsFrom_zero]
    | succ k ih =>
      rw [runStepsFrom_succ, runStepsFrom_succ, ih (le_of_lt hk),
        show ω' k = ω k by simp [ω', show k < K by omega]]
  exact ⟨ω', K + 1, by rw [runStepsFrom_succ, hpre K le_rfl, show ω' K = σ by simp [ω']]⟩
private noncomputable def ensembleFinProb [Fintype V] (G_fam : Θ → Digraph V) (p_θ : Θ → ℝ)
    (K : ℕ) (η : Fin K → EnsembleStep Θ V) : ℝ :=
  ∏ i : Fin K, ensembleStepProb G_fam p_θ (η i)
private def consFin {α : Type*} {K : ℕ} (x : α) (η : Fin K → α) : Fin (K + 1) → α := Fin.cases x η
private def finConsEquiv (K : ℕ) (α : Type*) : (α × (Fin K → α)) ≃ (Fin (K + 1) → α) where
  toFun p := consFin p.1 p.2
  invFun η := (η 0, fun j ↦ η j.succ)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
private lemma runFinSteps_cons [Fintype V] (ord : V ≃ Fin (Fintype.card V)) :
    ∀ (K : ℕ) (s : AlgState V) (ξ₀ : StepTable V) (η : Fin K → StepTable V),
      runFinSteps ord s (K + 1) (consFin ξ₀ η) =
        runFinSteps ord (s.stepState ord (fun l ↦ ξ₀ l (s.loc l))) K η
  | 0, _, _, _ => by rw [runFinSteps_succ, runFinSteps_zero, runFinSteps_zero]; rfl
  | K + 1, s, ξ₀, η => by
    have hcast : (fun i : Fin (K + 1) ↦ consFin ξ₀ η i.castSucc) =
        consFin ξ₀ (fun j : Fin K ↦ η j.castSucc) := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    rw [runFinSteps_succ, hcast, show consFin ξ₀ η (Fin.last (K + 1)) = η (Fin.last K) from rfl,
      runFinSteps_cons ord K s ξ₀ _, ← runFinSteps_succ]

section EnsReach
variable [Fintype Θ] [Fintype V] [DecidableEq V]

private noncomputable def ensReachProb (ord : V ≃ Fin (Fintype.card V)) (G_fam : Θ → Digraph V)
    (p_θ : Θ → ℝ) (P : AlgState V → Prop) : ℕ → AlgState V → ℝ
  | 0, s => by classical exact if P s then 1 else 0
  | K + 1, s => ∑ e : EnsembleStep Θ V, ensembleStepProb G_fam p_θ e *
      ensReachProb ord G_fam p_θ P K (s.stepState ord (fun l ↦ e.2 l (s.loc l)))
private lemma ensReachProb_zero (ord : V ≃ Fin (Fintype.card V)) (G_fam : Θ → Digraph V)
    (p_θ : Θ → ℝ) (P : AlgState V → Prop) [DecidablePred P] (s : AlgState V) :
    ensReachProb ord G_fam p_θ P 0 s = if P s then 1 else 0 := by
  dsimp [ensReachProb]; split_ifs <;> rfl
private lemma ensReachProb_bounds (ord : V ≃ Fin (Fintype.card V)) {G_fam : Θ → Digraph V}
    (hG : ∀ θ, (G_fam θ).IsLoopless) {p_θ : Θ → ℝ} (hp : ∀ θ, 0 ≤ p_θ θ)
    (hp_sum : ∑ θ, p_θ θ = 1) (P : AlgState V → Prop) : ∀ (K : ℕ) (s : AlgState V),
      0 ≤ ensReachProb ord G_fam p_θ P K s ∧ ensReachProb ord G_fam p_θ P K s ≤ 1
  | 0, _ => by classical rw [ensReachProb_zero]; split_ifs <;> constructor <;> norm_num
  | K + 1, _ =>
    ⟨Finset.sum_nonneg fun e _ ↦ mul_nonneg (ensembleStepProb_nonneg G_fam hp e)
        (ensReachProb_bounds ord hG hp hp_sum P K _).1,
     (Finset.sum_le_sum fun e _ ↦ mul_le_of_le_one_right (ensembleStepProb_nonneg G_fam hp e)
        (ensReachProb_bounds ord hG hp hp_sum P K _).2).trans_eq (sum_ensembleStepProb hG hp_sum)⟩
private lemma ensReachProb_true (ord : V ≃ Fin (Fintype.card V)) {G_fam : Θ → Digraph V}
    (hG : ∀ θ, (G_fam θ).IsLoopless) {p_θ : Θ → ℝ} (hp_sum : ∑ θ, p_θ θ = 1) :
    ∀ (K : ℕ) (s : AlgState V), ensReachProb ord G_fam p_θ (fun _ ↦ True) K s = 1
  | 0, _ => by rw [ensReachProb_zero]; simp
  | K + 1, _ => by
    dsimp only [ensReachProb]
    simp_rw [ensReachProb_true ord hG hp_sum K, mul_one, sum_ensembleStepProb hG hp_sum]
private lemma ensReachProb_add_ge_linear (ord : V ≃ Fin (Fintype.card V)) {G_fam : Θ → Digraph V}
    (hG : ∀ θ, (G_fam θ).IsLoopless) {p_θ : Θ → ℝ} (hp : ∀ θ, 0 ≤ p_θ θ)
    (hp_sum : ∑ θ, p_θ θ = 1) {Inv P₁ P₂ : AlgState V → Prop}
    (hInv : ∀ s σ, Inv s → Inv (s.stepState ord σ)) {K₂ : ℕ} {c₁ c₂ : ℝ}
    (h₁ : ∀ s', Inv s' → P₁ s' → c₁ ≤ ensReachProb ord G_fam p_θ P₂ K₂ s')
    (h₂ : ∀ s', Inv s' → ¬ P₁ s' → c₂ ≤ ensReachProb ord G_fam p_θ P₂ K₂ s') :
    ∀ (K₁ : ℕ) {s : AlgState V}, Inv s →
      c₂ + (c₁ - c₂) * ensReachProb ord G_fam p_θ P₁ K₁ s ≤
        ensReachProb ord G_fam p_θ P₂ (K₁ + K₂) s
  | 0, s, hs => by
    classical rw [Nat.zero_add, ensReachProb_zero]
    split_ifs with hP <;> [linarith [h₁ s hs hP]; linarith [h₂ s hs hP]]
  | K₁ + 1, s, hs => by
    rw [Nat.succ_add]; dsimp only [ensReachProb]
    have hrew : c₂ + (c₁ - c₂) * ∑ e : EnsembleStep Θ V, ensembleStepProb G_fam p_θ e *
          ensReachProb ord G_fam p_θ P₁ K₁ (s.stepState ord (fun l ↦ e.2 l (s.loc l))) =
        ∑ e : EnsembleStep Θ V, ensembleStepProb G_fam p_θ e * (c₂ + (c₁ - c₂) *
          ensReachProb ord G_fam p_θ P₁ K₁ (s.stepState ord (fun l ↦ e.2 l (s.loc l)))) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_ensembleStepProb hG hp_sum,
        one_mul, Finset.mul_sum, mul_left_comm (c₁ - c₂)]
    rw [hrew]
    exact Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left
      (ensReachProb_add_ge_linear ord hG hp hp_sum hInv h₁ h₂ K₁ (hInv s _ hs))
      (ensembleStepProb_nonneg G_fam hp e)
private lemma ensReachProb_add_ge_mul (ord : V ≃ Fin (Fintype.card V)) {G_fam : Θ → Digraph V}
    (hG : ∀ θ, (G_fam θ).IsLoopless) {p_θ : Θ → ℝ} (hp : ∀ θ, 0 ≤ p_θ θ)
    (hp_sum : ∑ θ, p_θ θ = 1) {Inv P₁ P₂ : AlgState V → Prop}
    (hInv : ∀ s σ, Inv s → Inv (s.stepState ord σ)) {K₂ : ℕ} {c : ℝ} (K₁ : ℕ) {s : AlgState V}
    (hs : Inv s) (h₁ : ∀ s', Inv s' → P₁ s' → c ≤ ensReachProb ord G_fam p_θ P₂ K₂ s') :
    c * ensReachProb ord G_fam p_θ P₁ K₁ s ≤ ensReachProb ord G_fam p_θ P₂ (K₁ + K₂) s := by
  have h := ensReachProb_add_ge_linear ord hG hp hp_sum hInv (c₁ := c) (c₂ := 0) h₁
    (fun s' _ _ ↦ (ensReachProb_bounds ord hG hp hp_sum P₂ K₂ s').1) K₁ hs
  linarith
private lemma ensReachProb_mono_inv (ord : V ≃ Fin (Fintype.card V)) {G_fam : Θ → Digraph V}
    (hG : ∀ θ, (G_fam θ).IsLoopless) {p_θ : Θ → ℝ} (hp : ∀ θ, 0 ≤ p_θ θ)
    (hp_sum : ∑ θ, p_θ θ = 1) {Inv P₁ P₂ : AlgState V → Prop}
    (hInv : ∀ s σ, Inv s → Inv (s.stepState ord σ)) (K : ℕ) {s : AlgState V} (hs : Inv s)
    (hPQ : ∀ s', Inv s' → P₁ s' → P₂ s') :
    ensReachProb ord G_fam p_θ P₁ K s ≤ ensReachProb ord G_fam p_θ P₂ K s := by
  classical
  have h := ensReachProb_add_ge_mul ord hG hp hp_sum hInv (P₁ := P₁) (P₂ := P₂) (K₂ := 0) (c := 1)
    K hs fun s' hs' hP ↦ by
      rw [ensReachProb_zero, ite_eq_left_iff.mpr fun hn ↦ (hn (hPQ s' hs' hP)).elim]
  simpa using h

private lemma le_ensReachProb_all_tokens_gather [Nonempty Θ] (ord : V ≃ Fin (Fintype.card V))
    {G_fam : Θ → Digraph V} (hG : ∀ θ, (G_fam θ).IsLoopless)
    (hSC : (ensembleUnionDigraph G_fam).IsStronglyConnected) {p_θ : Θ → ℝ} (hp : ∀ θ, 0 ≤ p_θ θ)
    (hp_sum : ∑ θ, p_θ θ = 1) (s : AlgState V) (j : V) :
    (minEnsembleProb p_θ *
        ((1 + (maxEnsembleOutDegree G_fam : ℝ))⁻¹) ^ (Fintype.card V * Fintype.card V)) ^
        (Fintype.card V * (Fintype.card V - 1)) ≤
      ensReachProb ord G_fam p_θ (fun s' ↦ ∀ l : V, s'.loc l = j)
        (Fintype.card V * (Fintype.card V - 1)) s := by
  classical
  let N := Fintype.card V - 1
  let c : ℝ := minEnsembleProb p_θ *
    ((1 + (maxEnsembleOutDegree G_fam : ℝ))⁻¹) ^ (Fintype.card V * Fintype.card V)
  have hc_nn : 0 ≤ c := mul_nonneg
    (by rw [minEnsembleProb_def]; exact Finset.le_inf' _ _ fun θ _ ↦ hp θ) (by positivity)
  have hone : ∀ (s₀ : AlgState V) (l_star : V), c ^ N ≤ ensReachProb ord G_fam p_θ
      (fun s' ↦ s'.loc l_star = j ∧ ∀ l : V, l ≠ l_star → s'.loc l = s₀.loc l) N s₀ := by
    intro s₀ l_star
    obtain ⟨w, hw0, hwN, hstep⟩ := exists_reflAdj_walk_card_sub_one hSC (s₀.loc l_star) j
    let P_goal (s' : AlgState V) : Prop :=
      s'.loc l_star = j ∧ ∀ l : V, l ≠ l_star → s'.loc l = s₀.loc l
    have hind₁ : ∀ (t : ℕ) (_ : t ≤ N) (s' : AlgState V),
        s'.loc l_star = w (N - t) → (∀ l : V, l ≠ l_star → s'.loc l = s₀.loc l) →
          c ^ t ≤ ensReachProb ord G_fam p_θ P_goal t s' := by
      intro t ht s' hsl hso; induction t generalizing s' with
      | zero =>
        rw [pow_zero, ensReachProb_zero, ite_eq_left_iff.mpr]
        exact fun hn ↦ (hn ⟨by simpa using hsl.trans hwN, hso⟩).elim
      | succ t ih =>
        have hex : ∃ θ : Θ, w (N - (t + 1) + 1) = w (N - (t + 1)) ∨
            (G_fam θ).Adj (w (N - (t + 1))) (w (N - (t + 1) + 1)) :=
          (hstep _ (by omega)).elim (fun hEq ↦ ⟨Classical.arbitrary Θ, .inl hEq⟩) fun hadj ↦
            let ⟨θ, hθ⟩ := (ensembleUnionDigraph_adj G_fam _ _).mp hadj; ⟨θ, .inr hθ⟩
        let θ₀ := hex.choose
        let ξ₀ : StepTable V := fun l u ↦
          if l = l_star ∧ u = w (N - (t + 1)) then w (N - (t + 1) + 1) else u
        have hdeg : ((G_fam θ₀).maxOutDegree : ℝ) ≤ (maxEnsembleOutDegree G_fam : ℝ) := by
          exact_mod_cast maxOutDegree_le_maxEnsembleOutDegree G_fam θ₀
        have hinv : (1 + (maxEnsembleOutDegree G_fam : ℝ))⁻¹ ≤
            (1 + ((G_fam θ₀).maxOutDegree : ℝ))⁻¹ := inv_anti₀ (by positivity) (by linarith)
        have htable : ((1 + (maxEnsembleOutDegree G_fam : ℝ))⁻¹) ^
            (Fintype.card V * Fintype.card V) ≤ stepTableProb (G_fam θ₀) ξ₀ := by
          rw [stepTableProb_def, pow_mul, show (((1 + (maxEnsembleOutDegree G_fam : ℝ))⁻¹) ^
              Fintype.card V) ^ Fintype.card V = ∏ _l : V, ∏ _u : V,
                (1 + (maxEnsembleOutDegree G_fam : ℝ))⁻¹ by simp [Finset.prod_const]]
          refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
            fun l _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun u _ ↦ hinv.trans ?_
          refine inv_one_add_maxOutDegree_le_transitionMatrix ?_
          dsimp only [ξ₀]; split_ifs with hlu <;> [exact hlu.2 ▸ hex.choose_spec; exact .inl rfl]
        have he_prob : c ≤ ensembleStepProb G_fam p_θ (θ₀, ξ₀) :=
          mul_le_mul (minEnsembleProb_le p_θ θ₀) htable (by positivity) (hp θ₀)
        let s₁ := s'.stepState ord (fun l ↦ ξ₀ l (s'.loc l))
        have hs₁_l : s₁.loc l_star = w (N - t) := by
          rw [stepState_loc, hsl]; simp [ξ₀, show N - (t + 1) + 1 = N - t by omega]
        have hs₁_o : ∀ l : V, l ≠ l_star → s₁.loc l = s₀.loc l := fun l hl ↦ by
          rw [stepState_loc]; simp [ξ₀, hl, hso l hl]
        dsimp only [ensReachProb]; rw [pow_succ']
        exact (mul_le_mul he_prob (ih (le_of_lt ht) s₁ hs₁_l hs₁_o) (pow_nonneg hc_nn t)
          (ensembleStepProb_nonneg G_fam hp (θ₀, ξ₀))).trans
          (Finset.single_le_sum (f := fun e : EnsembleStep Θ V ↦ ensembleStepProb G_fam p_θ e *
            ensReachProb ord G_fam p_θ P_goal t (s'.stepState ord (fun l ↦ e.2 l (s'.loc l))))
            (fun e _ ↦ mul_nonneg (ensembleStepProb_nonneg G_fam hp e)
              (ensReachProb_bounds ord hG hp hp_sum P_goal t _).1) (Finset.mem_univ (θ₀, ξ₀)))
    exact hind₁ N le_rfl s₀ (by rw [Nat.sub_self]; exact hw0.symm) fun _ _ ↦ rfl
  have hind : ∀ (m : ℕ) (_ : m ≤ Fintype.card V), c ^ (m * N) ≤ ensReachProb ord G_fam p_θ
      (fun s' ↦ ∀ l : V, (ord l).1 < m → s'.loc l = j) (m * N) s := by
    intro m hm; induction m with
    | zero =>
      rw [Nat.zero_mul, pow_zero, ensReachProb_zero, ite_eq_left_iff.mpr]
      exact fun hn ↦ (hn fun _ hl ↦ (Nat.not_lt_zero _ hl).elim).elim
    | succ m ih =>
      rw [Nat.succ_mul, pow_add, mul_comm (c ^ (m * N)) (c ^ N)]
      refine (mul_le_mul_of_nonneg_left (ih (le_of_lt hm)) (pow_nonneg hc_nn N)).trans
        (ensReachProb_add_ge_mul ord hG hp hp_sum (Inv := fun _ ↦ True) (fun _ _ _ ↦ trivial)
          (m * N) trivial fun s' _ hs' ↦ ?_)
      let l_m : V := ord.symm ⟨m, hm⟩
      refine (hone s' l_m).trans (ensReachProb_mono_inv ord hG hp hp_sum (Inv := fun _ ↦ True)
        (fun _ _ _ ↦ trivial) N trivial fun s'' _ ⟨hs''_l, hs''_o⟩ l hl ↦ ?_)
      rcases eq_or_ne l l_m with rfl | hne
      · exact hs''_l
      · have hne' : (ord l).1 ≠ m := fun hEq ↦ hne (ord.injective (by ext; simp [l_m, hEq]))
        exact (hs''_o l hne).trans (hs' l (by omega))
  exact (hind (Fintype.card V) le_rfl).trans (ensReachProb_mono_inv ord hG hp hp_sum
    (Inv := fun _ ↦ True) (fun _ _ _ ↦ trivial) _ trivial fun _ _ hs' l ↦ hs' l (ord l).2)

private lemma le_ensReachProb_multiStage_absorb (ord : V ≃ Fin (Fintype.card V))
    {G_fam : Θ → Digraph V} (hG : ∀ θ, (G_fam θ).IsLoopless) {p_θ : Θ → ℝ} (hp : ∀ θ, 0 ≤ p_θ θ)
    (hp_sum : ∑ θ, p_θ θ = 1) (y₀ : V → ℤ) (B : ℕ) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hdrop : ∀ s', dynStateInv y₀ s' → ¬ IsAbsorbingConsensus y₀ s' →
      q ≤ ensReachProb ord G_fam p_θ
        (fun s'' ↦ statePotential y₀ s'' + 1 ≤ statePotential y₀ s') B s')
    (τ M : ℕ) {s₀ : AlgState V} (hs₀ : dynStateInv y₀ s₀) (hM : statePotential y₀ s₀ < M) :
    (1 - (1 - q) ^ τ) ^ M ≤
      ensReachProb ord G_fam p_θ (IsAbsorbingConsensus y₀) (M * (τ * B)) s₀ := by
  classical
  let Q (m : ℕ) (s s' : AlgState V) : Prop :=
    IsAbsorbingConsensus y₀ s' ∨ statePotential y₀ s' + m ≤ statePotential y₀ s
  have hInv : ∀ s σ, dynStateInv y₀ s → dynStateInv y₀ (s.stepState ord σ) :=
    fun _ σ hs ↦ dynStateInv_stepState ord hs σ
  have hQ_stay : ∀ (m : ℕ) (s s' : AlgState V) (K : ℕ),
      dynStateInv y₀ s' → Q m s s' → 1 ≤ ensReachProb ord G_fam p_θ (Q m s) K s' := by
    intro m s s' K hs' hQ; rw [← ensReachProb_true ord hG hp_sum K s']
    refine ensReachProb_mono_inv ord hG hp hp_sum
      (Inv := fun u ↦ dynStateInv y₀ u ∧ Q m s u) (fun u σ ⟨hu, hqu⟩ ↦ ⟨hInv u σ hu, ?_⟩) K
      ⟨hs', hQ⟩ fun _ hu _ ↦ hu.2
    exact hqu.elim (fun ha ↦ .inl (ha.stepState ord σ)) fun _ ↦ .inr
      (by have := (statePotential_stepState_le ord hu.2 σ).1; omega)
  have hstage : ∀ {s : AlgState V}, dynStateInv y₀ s →
      1 - (1 - q) ^ τ ≤ ensReachProb ord G_fam p_θ (Q 1 s) (τ * B) s := fun {s} hs ↦ by
    induction τ with
    | zero => rw [pow_zero, sub_self]; exact (ensReachProb_bounds ord hG hp hp_sum _ _ _).1
    | succ τ ih =>
      rw [Nat.succ_mul]
      have hlin := ensReachProb_add_ge_linear ord hG hp hp_sum
        (Inv := fun u ↦ dynStateInv y₀ u ∧ statePotential y₀ u ≤ statePotential y₀ s)
        (fun u σ ⟨hu, hψ⟩ ↦ ⟨hInv u σ hu, (statePotential_stepState_le ord hu.2 σ).1.trans hψ⟩)
        (K₂ := B) (c₁ := 1) (c₂ := q) (fun s' hs' hQ ↦ hQ_stay 1 s s' B hs'.1 hQ)
        (fun s' ⟨hs', _⟩ hnQ ↦ ?_) (τ * B) ⟨hs, le_rfl⟩
      · have hmul := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 - q by linarith)
        rw [pow_succ]; linarith
      · dsimp only [Q] at hnQ; push Not at hnQ
        exact (hdrop s' hs' hnQ.1).trans (ensReachProb_mono_inv ord hG hp hp_sum
          (Inv := fun _ ↦ True) (fun _ _ _ ↦ trivial) B trivial fun _ _ hd ↦ .inr (by omega))
  have hstage_nn : 0 ≤ 1 - (1 - q) ^ τ := by
    have : (1 - q) ^ τ ≤ 1 := pow_le_one₀ (by linarith) (by linarith); linarith
  have hstage_le : 1 - (1 - q) ^ τ ≤ 1 := by
    have : 0 ≤ (1 - q) ^ τ := pow_nonneg (by linarith) τ; linarith
  have hmulti : ∀ m : ℕ, (1 - (1 - q) ^ τ) ^ m ≤
      ensReachProb ord G_fam p_θ (Q m s₀) (m * (τ * B)) s₀ := fun m ↦ by
    induction m with
    | zero =>
      rw [Nat.zero_mul, pow_zero, ensReachProb_zero, ite_eq_left_iff.mpr]
      exact fun hn ↦ (hn (.inr (by omega))).elim
    | succ m ih =>
      rw [Nat.succ_mul, pow_succ']
      refine (mul_le_mul_of_nonneg_left ih hstage_nn).trans
        (ensReachProb_add_ge_mul ord hG hp hp_sum hInv (m * (τ * B)) hs₀ fun s' hs' hQ ↦ ?_)
      exact hQ.elim (fun ha ↦ hstage_le.trans (hQ_stay (m + 1) s₀ s' (τ * B) hs' (.inl ha)))
        fun _ ↦ (hstage hs').trans (ensReachProb_mono_inv ord hG hp hp_sum (Inv := fun _ ↦ True)
          (fun _ _ _ ↦ trivial) (τ * B) trivial fun _ _ h1 ↦ h1.elim .inl fun _ ↦ .inr (by omega))
  exact (hmulti M).trans (ensReachProb_mono_inv ord hG hp hp_sum (Inv := fun _ ↦ True)
    (fun _ _ _ ↦ trivial) _ trivial fun _ _ hQ ↦ hQ.elim id fun _ ↦ by omega)

private lemma ensReachProb_eq_sum (ord : V ≃ Fin (Fintype.card V)) (G_fam : Θ → Digraph V)
    (p_θ : Θ → ℝ) (P : AlgState V → Prop) [DecidablePred P] : ∀ (K : ℕ) (s : AlgState V),
      ensReachProb ord G_fam p_θ P K s = ∑ η : (Fin K → EnsembleStep Θ V),
        if P (runFinSteps ord s K (fun i ↦ (η i).2)) then ensembleFinProb G_fam p_θ K η else 0
  | 0, _ => by simp [ensReachProb_zero, runFinSteps_zero, ensembleFinProb]
  | K + 1, s => by
    dsimp only [ensReachProb]
    have hsum : (∑ η : (Fin (K + 1) → EnsembleStep Θ V),
        if P (runFinSteps ord s (K + 1) (fun i ↦ (η i).2)) then
          ensembleFinProb G_fam p_θ (K + 1) η else 0) =
        ∑ e : EnsembleStep Θ V, ∑ η : (Fin K → EnsembleStep Θ V),
          if P (runFinSteps ord s (K + 1) (fun i ↦ (consFin e η i).2)) then
            ensembleFinProb G_fam p_θ (K + 1) (consFin e η) else 0 := by
      rw [← (finConsEquiv K (EnsembleStep Θ V)).sum_comp, Fintype.sum_prod_type]; rfl
    rw [hsum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [ensReachProb_eq_sum ord G_fam p_θ P K, Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    have hproj : (fun i : Fin (K + 1) ↦ (consFin e η i).2) = consFin e.2 (fun j ↦ (η j).2) :=
      funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    have hprob : ensembleFinProb G_fam p_θ (K + 1) (consFin e η) =
        ensembleStepProb G_fam p_θ e * ensembleFinProb G_fam p_θ K η := by
      simp [ensembleFinProb, consFin, Fin.prod_univ_succ]
    rw [hproj, runFinSteps_cons, hprob, mul_ite, mul_zero]

private lemma ensembleTrajectoryMeasure_eq_ensReachProb [MeasurableSpace Θ]
    [DiscreteMeasurableSpace Θ] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ) (G_fam : Θ → Digraph V)
    (hG : ∀ θ, (G_fam θ).IsLoopless) {p_θ : Θ → ℝ} (hp_nonneg : ∀ θ, 0 ≤ p_θ θ)
    (hp_sum : ∑ θ, p_θ θ = 1) (K : ℕ) (P : AlgState V → Prop) :
    ensembleTrajectoryMeasure G_fam hG hp_nonneg hp_sum
        {ω | P (runEnsembleTrajectory ord y₀ ω K)} =
      ENNReal.ofReal (ensReachProb ord G_fam p_θ P K (initState y₀)) := by
  classical
  let cyl (η : Fin K → EnsembleStep Θ V) : Set (ℕ → EnsembleStep Θ V) :=
    Set.pi (Finset.range K) (fun k ↦ if hk : k < K then {η ⟨k, hk⟩} else Set.univ)
  have hmem : ∀ η ω, ω ∈ cyl η ↔ (fun i : Fin K ↦ ω i.1) = η := fun η ω ↦ by
    simp only [cyl, Set.mem_pi, Finset.mem_coe, Finset.mem_range, funext_iff, Fin.forall_iff]
    exact ⟨fun h k hk ↦ by simpa [hk] using h k hk, fun h k hk ↦ by simp [hk, h k hk]⟩
  let Q : (Fin K → EnsembleStep Θ V) → Prop :=
    fun η ↦ P (runFinSteps ord (initState y₀) K (fun i ↦ (η i).2))
  have hset : {ω | P (runEnsembleTrajectory ord y₀ ω K)} = ⋃ η ∈ Finset.univ.filter Q, cyl η := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, hmem]
    rw [runEnsembleTrajectory_def, runTrajectory_eq_runFinSteps]
    exact ⟨fun h ↦ ⟨fun i ↦ ω i.1, h, rfl⟩, by rintro ⟨_, hQ, rfl⟩; exact hQ⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter Q) : Set _) cyl :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
      hne (((hmem _ ω).mp h1).symm.trans ((hmem _ ω).mp h2))
  have hmeas : ∀ η ∈ Finset.univ.filter Q, MeasurableSet (cyl η) := fun _ _ ↦
    MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ MeasurableSet.of_discrete
  rw [hset, measure_biUnion_finset hdisj hmeas, ensReachProb_eq_sum]
  have hcyl : ∀ η : Fin K → EnsembleStep Θ V,
      ensembleTrajectoryMeasure G_fam hG hp_nonneg hp_sum (cyl η) =
        ENNReal.ofReal (ensembleFinProb G_fam p_θ K η) := fun η ↦ by
    rw [ensembleTrajectoryMeasure_def,
      Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete), ← Fin.prod_univ_eq_prod_range]
    have hprod : (∏ i : Fin K, (ensembleStepPMF G_fam hG hp_nonneg hp_sum).toMeasure
        (if hk : i.1 < K then {η ⟨i.1, hk⟩} else Set.univ)) =
        ∏ i : Fin K, ENNReal.ofReal (ensembleStepProb G_fam p_θ (η i)) :=
      Finset.prod_congr rfl fun i _ ↦ by
        simp [i.2, (ensembleStepPMF G_fam hG hp_nonneg hp_sum).toMeasure_apply_singleton (η i)
          (measurableSet_singleton _)]
    rw [hprod, ensembleFinProb,
      ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ ensembleStepProb_nonneg G_fam hp_nonneg (η i))]
  simp_rw [hcyl]
  have hnn : ∀ η ∈ Finset.univ.filter Q, 0 ≤ ensembleFinProb G_fam p_θ K η :=
    fun η _ ↦ Finset.prod_nonneg fun i _ ↦ ensembleStepProb_nonneg G_fam hp_nonneg (η i)
  rw [← ENNReal.ofReal_sum_of_nonneg hnn, Finset.sum_filter]

end EnsReach

section EnsembleMeasureTheorems
variable [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
  [Fintype V] [Nonempty V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
  (ord : V ≃ Fin (Fintype.card V)) {G_fam : Θ → Digraph V} (hG : ∀ θ : Θ, (G_fam θ).IsLoopless)

/-- Absorbing consensus convergence over an i.i.d. random digraph ensemble with strongly connected
`ensembleUnionDigraph G_fam` and positive probabilities `p_θ`. -/
theorem theorem2_dynamic_iid_absorbing_consensus
    (hSC : (ensembleUnionDigraph G_fam).IsStronglyConnected) {p_θ : Θ → ℝ}
    (hp_pos : ∀ θ : Θ, 0 < p_θ θ) (hp_sum : ∑ θ : Θ, p_θ θ = 1) (y₀ : V → ℤ) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ k₀ : ℕ, ENNReal.ofReal ((1 - ε) ^ (initialError y₀ + Fintype.card V)) ≤
      ensembleTrajectoryMeasure G_fam hG (fun θ ↦ le_of_lt (hp_pos θ)) hp_sum
        {ω | ∀ k ≥ k₀, IsAbsorbingConsensus y₀ (runEnsembleTrajectory ord y₀ ω k)} := by
  classical
  let hp_nonneg : ∀ θ : Θ, 0 ≤ p_θ θ := fun θ ↦ le_of_lt (hp_pos θ)
  let W : ℕ := Fintype.card V * (Fintype.card V - 1)
  let q : ℝ := (minEnsembleProb p_θ *
    ((1 + (maxEnsembleOutDegree G_fam : ℝ))⁻¹) ^ (Fintype.card V * Fintype.card V)) ^ W
  have hmin_pos : 0 < minEnsembleProb p_θ := minEnsembleProb_pos hp_pos
  have hq_pos : 0 < q := by positivity
  have hq_le_one : q ≤ 1 :=
    (le_ensReachProb_all_tokens_gather ord hG hSC hp_nonneg hp_sum (initState y₀)
      (Classical.arbitrary V)).trans (ensReachProb_bounds ord hG hp_nonneg hp_sum _ _ _).2
  let M : ℕ := statePotential y₀ (initState y₀) + 1
  have hN_pos : 0 < initialError y₀ + Fintype.card V :=
    Nat.add_pos_right (initialError y₀) Fintype.card_pos
  obtain ⟨ε', hε'₀, hε'₁, hε'_pow⟩ := exists_eps_pow_eq M (Nat.succ_pos _)
    (p₀ := (1 - ε) ^ (initialError y₀ + Fintype.card V))
    (pow_pos (show 0 < 1 - ε by linarith) _)
    (pow_lt_one₀ (by linarith) (by linarith) (ne_of_gt hN_pos))
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ, (1 - q) ^ τ ≤ ε' := (lt_or_eq_of_le hq_le_one).elim
    (fun hq_lt ↦ ⟨⌈Real.log ε' / Real.log (1 - q)⌉.toNat,
      one_sub_pow_le_of_ceil_log_div_le hε'₀ hq_pos hq_lt (Int.self_le_toNat _)⟩)
    fun hq_eq ↦ ⟨1, by rw [hq_eq, sub_self, pow_one]; exact le_of_lt hε'₀⟩
  let k₀ : ℕ := M * (τ * (W + 1))
  refine ⟨k₀, ?_⟩
  have hset_eq : {ω : ℕ → EnsembleStep Θ V |
      ∀ k ≥ k₀, IsAbsorbingConsensus y₀ (runEnsembleTrajectory ord y₀ ω k)} =
      {ω | IsAbsorbingConsensus y₀ (runEnsembleTrajectory ord y₀ ω k₀)} := by
    ext ω; simp only [Set.mem_ofPred_eq, runEnsembleTrajectory_def]
    exact ⟨fun h ↦ h k₀ le_rfl, fun h k hk ↦
      absorb_runTrajectory_of_le ord y₀ (fun _ σ ha ↦ ha.stepState ord σ) (fun t ↦ (ω t).2) hk h⟩
  have hdrop : ∀ s' : AlgState V, dynStateInv y₀ s' → ¬ IsAbsorbingConsensus y₀ s' →
      q ≤ ensReachProb ord G_fam p_θ
        (fun s'' ↦ statePotential y₀ s'' + 1 ≤ statePotential y₀ s') (W + 1) s' := by
    intro s' hs' hnot'
    obtain ⟨j, hj⟩ := exists_target_node_of_not_isAbsorbingConsensus ord hs'.1 hs'.2 hnot'
    refine (le_ensReachProb_all_tokens_gather ord hG hSC hp_nonneg hp_sum s' j).trans ?_
    have hstep := ensReachProb_add_ge_mul ord hG hp_nonneg hp_sum (Inv := ReachableFrom ord s')
      (P₁ := fun u ↦ ∀ l : V, u.loc l = j)
      (P₂ := fun u ↦ statePotential y₀ u + 1 ≤ statePotential y₀ s')
      (fun _ σ hr ↦ hr.step σ) (K₂ := 1) (c := 1) W ⟨fun _ l ↦ l, 0, runStepsFrom_zero ord s' _⟩
      fun sW ⟨ω, K, hK⟩ hloc ↦ by
        change 1 ≤ ∑ e : EnsembleStep Θ V, ensembleStepProb G_fam p_θ e *
          ensReachProb ord G_fam p_θ (fun u ↦ statePotential y₀ u + 1 ≤ statePotential y₀ s') 0
            (sW.stepState ord (fun l ↦ e.2 l (sW.loc l)))
        have hterm : ∀ e : EnsembleStep Θ V,
            ensReachProb ord G_fam p_θ (fun u ↦ statePotential y₀ u + 1 ≤ statePotential y₀ s') 0
              (sW.stepState ord (fun l ↦ e.2 l (sW.loc l))) = 1 := fun _ ↦ by
          rw [ensReachProb_zero, ite_eq_left_iff.mpr fun hn ↦
            (hn (by subst hK; exact hj ω K _ hloc)).elim]
        simp_rw [hterm, mul_one, sum_ensembleStepProb hG hp_sum]; exact le_rfl
    linarith
  rw [hset_eq, ensembleTrajectoryMeasure_eq_ensReachProb, ← hε'_pow]
  have hbase : 1 - ε' ≤ 1 - (1 - q) ^ τ := by linarith
  exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by linarith) hbase M).trans
    (le_ensReachProb_multiStage_absorb ord hG hp_nonneg hp_sum y₀ (W + 1) (le_of_lt hq_pos)
      hq_le_one hdrop τ M (dynStateInv_initState y₀) (Nat.lt_succ_self _)))

/-- Probabilistic oscillation-free quantized average consensus over an i.i.d. random digraph
ensemble whose union digraph `ensembleUnionDigraph G_fam` is strongly connected. -/
theorem theorem2_dynamic_iid_quantized_average_consensus
    (hSC : (ensembleUnionDigraph G_fam).IsStronglyConnected) {p_θ : Θ → ℝ}
    (hp_pos : ∀ θ : Θ, 0 < p_θ θ) (hp_sum : ∑ θ : Θ, p_θ θ = 1) (y₀ : V → ℤ) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ k₀ : ℕ, ENNReal.ofReal ((1 - ε) ^ (initialError y₀ + Fintype.card V)) ≤
      ensembleTrajectoryMeasure G_fam hG (fun θ ↦ le_of_lt (hp_pos θ)) hp_sum
        {ω | ReachesQuantizedAverageConsensusFrom y₀
          (fun k j ↦ (runEnsembleTrajectory ord y₀ ω k).stateQ j) k₀} := by
  obtain ⟨k₀, hk₀⟩ :=
    theorem2_dynamic_iid_absorbing_consensus ord hG hSC hp_pos hp_sum y₀ hε₀ hε₁
  exact ⟨k₀, hk₀.trans (measure_mono fun _ h ↦ reachesConsensus_of_forall_absorbing ord h)⟩

/-- Floor-consensus specialization over an i.i.d. random digraph ensemble when
`2 * initialRemainder y₀ ≤ Fintype.card V`. -/
theorem theorem2_dynamic_iid_case1_floor_consensus
    (hSC : (ensembleUnionDigraph G_fam).IsStronglyConnected) {p_θ : Θ → ℝ}
    (hp_pos : ∀ θ : Θ, 0 < p_θ θ) (hp_sum : ∑ θ : Θ, p_θ θ = 1) (y₀ : V → ℤ)
    (hR : 2 * initialRemainder y₀ ≤ (Fintype.card V : ℤ)) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ k₀ : ℕ, ENNReal.ofReal ((1 - ε) ^ (initialError y₀ + Fintype.card V)) ≤
      ensembleTrajectoryMeasure G_fam hG (fun θ ↦ le_of_lt (hp_pos θ)) hp_sum
        {ω | ∀ j : V, ∀ k ≥ k₀, (runEnsembleTrajectory ord y₀ ω k).stateQ j = floorAverage y₀} := by
  obtain ⟨k₀, hk₀⟩ :=
    theorem2_dynamic_iid_absorbing_consensus ord hG hSC hp_pos hp_sum y₀ hε₀ hε₁
  exact ⟨k₀, hk₀.trans (measure_mono fun _ h j k hk ↦
    ((h k hk).yIns_eq_floorAverage_of_two_mul_rem_le hR j).2)⟩

/-- Node-partition specialization over an i.i.d. random digraph ensemble when
`(Fintype.card V : ℤ) < 2 * initialRemainder y₀`. -/
theorem theorem2_dynamic_iid_case2_partition_consensus [DecidableEq V]
    (hSC : (ensembleUnionDigraph G_fam).IsStronglyConnected) {p_θ : Θ → ℝ}
    (hp_pos : ∀ θ : Θ, 0 < p_θ θ) (hp_sum : ∑ θ : Θ, p_θ θ = 1) (y₀ : V → ℤ)
    (hR : (Fintype.card V : ℤ) < 2 * initialRemainder y₀) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ k₀ : ℕ, ENNReal.ofReal ((1 - ε) ^ (initialError y₀ + Fintype.card V)) ≤
      ensembleTrajectoryMeasure G_fam hG (fun θ ↦ le_of_lt (hp_pos θ)) hp_sum
        {ω | ∃ V₁ V₂ : Finset V, Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Finset.univ ∧
          V₁.card = 2 * Fintype.card V - 2 * (initialRemainder y₀).toNat ∧
          V₂.card = 2 * (initialRemainder y₀).toNat - Fintype.card V ∧
          (∀ j ∈ V₁, ∀ k ≥ k₀, (runEnsembleTrajectory ord y₀ ω k).stateQ j = floorAverage y₀) ∧
          (∀ j ∈ V₂, ∀ k ≥ k₀, (runEnsembleTrajectory ord y₀ ω k).stateQ j = ceilAverage y₀)} := by
  obtain ⟨k₀, hk₀⟩ :=
    theorem2_dynamic_iid_absorbing_consensus ord hG hSC hp_pos hp_sum y₀ hε₀ hε₁
  refine ⟨k₀, hk₀.trans (measure_mono fun ω h ↦ ?_)⟩
  obtain ⟨V₁, V₂, hdisj, hunion, hc1, hc2, hV1, hV2⟩ :=
    (h k₀ le_rfl).exists_partition_of_lt_two_mul_rem hR
  exact ⟨V₁, V₂, hdisj, hunion, hc1, hc2,
    fun j hj k hk ↦ by
      rw [runEnsembleTrajectory_def, congrFun (stateQ_eq_yIns_of_forall_absorbing ord h hk) j]
      exact (hV1 j hj).1,
    fun j hj k hk ↦ by
      rw [runEnsembleTrajectory_def, congrFun (stateQ_eq_yIns_of_forall_absorbing ord h hk) j]
      exact (hV2 j hj).1⟩

/-- Almost-sure finite-time oscillation-free quantized average consensus over an i.i.d. random
digraph ensemble whose union digraph `ensembleUnionDigraph G_fam` is strongly connected. -/
theorem theorem2_dynamic_iid_almost_sure_consensus
    (hSC : (ensembleUnionDigraph G_fam).IsStronglyConnected) {p_θ : Θ → ℝ}
    (hp_pos : ∀ θ : Θ, 0 < p_θ θ) (hp_sum : ∑ θ : Θ, p_θ θ = 1) (y₀ : V → ℤ) :
    ensembleTrajectoryMeasure G_fam hG (fun θ ↦ le_of_lt (hp_pos θ)) hp_sum
      {ω | ReachesQuantizedAverageConsensus y₀
        (fun k j ↦ (runEnsembleTrajectory ord y₀ ω k).stateQ j)} = 1 := by
  refine measure_eq_one_of_forall_lt_one
    (ensembleTrajectoryMeasure G_fam hG (fun θ ↦ le_of_lt (hp_pos θ)) hp_sum) fun p₀ hp₀ hp₁ ↦ ?_
  rcases one_sub_targetEpsilon_pow_eq y₀ hp₀ hp₁ with ⟨hε₀, hε₁, hpow⟩
  obtain ⟨k₀, hk₀⟩ :=
    theorem2_dynamic_iid_quantized_average_consensus ord hG hSC hp_pos hp_sum y₀ hε₀ hε₁
  rw [← hpow]; exact hk₀.trans (measure_mono fun _ h ↦ ⟨k₀, h⟩)

end EnsembleMeasureTheorems
end RandomEnsembleConvergence

/-! ### 4. Dynamic Switching Non-Vacuity Witnesses on `Fin 4` -/

section DynamicWitnesses

/-- First loopless 4-node sub-digraph of `example1Digraph` (outgoing links from `0` and `1`). -/
def example1SplitEven : Digraph (Fin 4) := ⟨fun j l ↦ (j = 0 ∧ (l = 1 ∨ l = 2)) ∨ (j = 1 ∧ l = 3)⟩
/-- Definitional unfolding of `example1SplitEven`. -/
lemma example1SplitEven_def :
    example1SplitEven = ⟨fun j l ↦ (j = 0 ∧ (l = 1 ∨ l = 2)) ∨ (j = 1 ∧ l = 3)⟩ := by rfl
/-- Adjacency characterization for `example1SplitEven`. -/
@[simp, grind =] theorem example1SplitEven_adj (j l : Fin 4) :
    example1SplitEven.Adj j l ↔ (j = 0 ∧ (l = 1 ∨ l = 2)) ∨ (j = 1 ∧ l = 3) := by rfl
/-- Decidable adjacency predicate for `example1SplitEven`. -/
scoped instance instDecidableRelExample1SplitEvenAdj : DecidableRel example1SplitEven.Adj :=
  fun j l ↦ by rw [example1SplitEven_adj]; infer_instance

/-- Second loopless 4-node sub-digraph of `example1Digraph` (outgoing links from `2` and `3`). -/
def example1SplitOdd : Digraph (Fin 4) := ⟨fun j l ↦ (j = 2 ∧ (l = 0 ∨ l = 1)) ∨ (j = 3 ∧ l = 2)⟩
/-- Definitional unfolding of `example1SplitOdd`. -/
lemma example1SplitOdd_def :
    example1SplitOdd = ⟨fun j l ↦ (j = 2 ∧ (l = 0 ∨ l = 1)) ∨ (j = 3 ∧ l = 2)⟩ := by rfl
/-- Adjacency characterization for `example1SplitOdd`. -/
@[simp, grind =] theorem example1SplitOdd_adj (j l : Fin 4) :
    example1SplitOdd.Adj j l ↔ (j = 2 ∧ (l = 0 ∨ l = 1)) ∨ (j = 3 ∧ l = 2) := by rfl
/-- Decidable adjacency predicate for `example1SplitOdd`. -/
scoped instance instDecidableRelExample1SplitOddAdj : DecidableRel example1SplitOdd.Adj :=
  fun j l ↦ by rw [example1SplitOdd_adj]; infer_instance

/-- `example1SplitEven` is loopless. -/
theorem example1SplitEven_isLoopless : example1SplitEven.IsLoopless :=
  fun j ↦ by fin_cases j <;> decide
/-- `example1SplitOdd` is loopless. -/
theorem example1SplitOdd_isLoopless : example1SplitOdd.IsLoopless :=
  fun j ↦ by fin_cases j <;> decide

/-- `example1SplitEven` is not strongly connected (vertex `3` has no outgoing edges). -/
theorem example1SplitEven_not_isStronglyConnected : ¬ example1SplitEven.IsStronglyConnected := by
  intro hSC; rcases (hSC.reflTransGen 3 0).cases_head with hEq | ⟨y, hadj, _⟩
  · exact absurd hEq (by decide)
  · revert hadj; fin_cases y <;> decide
/-- `example1SplitOdd` is not strongly connected (vertex `0` has no outgoing edges). -/
theorem example1SplitOdd_not_isStronglyConnected : ¬ example1SplitOdd.IsStronglyConnected := by
  intro hSC; rcases (hSC.reflTransGen 0 2).cases_head with hEq | ⟨y, hadj, _⟩
  · exact absurd hEq (by decide)
  · revert hadj; fin_cases y <;> decide

/-- Alternating dynamic digraph sequence switching between `example1SplitEven` and
`example1SplitOdd`. -/
def example1DynamicSeq (k : ℕ) : Digraph (Fin 4) :=
  if k % 2 = 0 then example1SplitEven else example1SplitOdd
/-- Definitional unfolding of `example1DynamicSeq`. -/
lemma example1DynamicSeq_def (k : ℕ) :
    example1DynamicSeq k = if k % 2 = 0 then example1SplitEven else example1SplitOdd := by rfl
/-- Every snapshot `example1DynamicSeq k` is loopless. -/
theorem example1DynamicSeq_isLoopless (k : ℕ) : (example1DynamicSeq k).IsLoopless := by
  rw [example1DynamicSeq_def]; split_ifs
  exacts [example1SplitEven_isLoopless, example1SplitOdd_isLoopless]
/-- No individual snapshot `example1DynamicSeq k` is strongly connected. -/
theorem example1DynamicSeq_not_isStronglyConnected (k : ℕ) :
    ¬ (example1DynamicSeq k).IsStronglyConnected := by
  rw [example1DynamicSeq_def]; split_ifs
  exacts [example1SplitEven_not_isStronglyConnected, example1SplitOdd_not_isStronglyConnected]

/-- `example1DynamicSeq` satisfies `DynamicWindowAssumptionStrict` with nominal `example1Digraph`,
window bound `l = 3`, and boundaries `tseq m = 2 * m`. -/
theorem example1DynamicSeq_strictWindowAssumption :
    DynamicWindowAssumptionStrict example1DynamicSeq example1Digraph 3 (fun m ↦ 2 * m) := by
  rw [dynamicWindowAssumptionStrict_iff]
  refine ⟨rfl, example1Digraph_isStronglyConnected, fun m ↦ ⟨by omega, by omega, ?_⟩⟩
  ext u v; rw [unionDigraph_adj]
  have hiff : (∃ k : ℕ, 2 * m ≤ k ∧ k ≤ 2 * (m + 1) - 1 ∧ (example1DynamicSeq k).Adj u v) ↔
      example1SplitEven.Adj u v ∨ example1SplitOdd.Adj u v :=
    ⟨fun ⟨k, _, _, hadj⟩ ↦ (by omega : k = 2 * m ∨ k = 2 * m + 1).elim
        (fun h ↦ .inl (by subst h; simpa [example1DynamicSeq_def] using hadj))
        (fun h ↦ .inr (by subst h; simpa [example1DynamicSeq_def, Nat.add_mod] using hadj)),
     fun h ↦ h.elim (fun he ↦ ⟨2 * m, le_rfl, by omega, by simpa [example1DynamicSeq_def] using he⟩)
        (fun ho ↦ ⟨2 * m + 1, by omega, by omega,
          by simpa [example1DynamicSeq_def, Nat.add_mod] using ho⟩)⟩
  rw [hiff, example1SplitEven_adj, example1SplitOdd_adj, example1Digraph_adj]; tauto

/-- Non-vacuous dynamic switching instantiation on `Fin 4`: no snapshot of `example1DynamicSeq`
is strongly connected, yet `example1DynamicSeq` satisfies `DynamicWindowAssumptionStrict` and
converges from `example1InitialState` with probability at least `(9 / 10) ^ 9` and almost surely. -/
theorem example1_theorem2_dynamic_nonvacuous :
    (∀ k : ℕ, (example1DynamicSeq k).IsLoopless) ∧
      (∀ k : ℕ, ¬ (example1DynamicSeq k).IsStronglyConnected) ∧
      DynamicWindowAssumptionStrict example1DynamicSeq example1Digraph 3 (fun m ↦ 2 * m) ∧
      (∃ k₀ : ℕ, ENNReal.ofReal ((9 / 10 : ℝ) ^ 9) ≤
        trajectoryMeasure example1DynamicSeq example1DynamicSeq_isLoopless
          {ξ | ReachesQuantizedAverageConsensusFrom example1InitialState
            (fun k j ↦ (runTrajectory finFourOrd example1InitialState ξ k).stateQ j) k₀}) ∧
      trajectoryMeasure example1DynamicSeq example1DynamicSeq_isLoopless
        {ξ | ReachesQuantizedAverageConsensus example1InitialState
          (fun k j ↦ (runTrajectory finFourOrd example1InitialState ξ k).stateQ j)} = 1 := by
  obtain ⟨k₀, hk₀⟩ :=
    theorem2_dynamic_strict_quantized_average_consensus finFourOrd example1DynamicSeq_isLoopless
      example1DynamicSeq_strictWindowAssumption example1InitialState
      (ε := (1 / 10 : ℝ)) (by norm_num) (by norm_num)
  have hpow : (1 - (1 / 10 : ℝ)) ^ (initialError example1InitialState + Fintype.card (Fin 4)) =
      (9 / 10 : ℝ) ^ 9 := by rw [example1_initialError, Fintype.card_fin]; norm_num
  exact ⟨example1DynamicSeq_isLoopless, example1DynamicSeq_not_isStronglyConnected,
    example1DynamicSeq_strictWindowAssumption, ⟨k₀, hpow ▸ hk₀⟩,
    theorem2_dynamic_almost_sure_consensus finFourOrd example1DynamicSeq_isLoopless
      example1DynamicSeq_strictWindowAssumption.toDynamicWindowAssumption example1InitialState⟩

/-- Two-topology random digraph ensemble `![example1SplitEven, example1SplitOdd]` on `Fin 4`. -/
def example1Ensemble : Fin 2 → Digraph (Fin 4) := ![example1SplitEven, example1SplitOdd]
/-- Definitional unfolding of `example1Ensemble`. -/
lemma example1Ensemble_def : example1Ensemble = ![example1SplitEven, example1SplitOdd] := by rfl
/-- Selection probability vector `![1 / 3, 2 / 3]` for `example1Ensemble`. -/
noncomputable def example1EnsembleProb : Fin 2 → ℝ := ![1 / 3, 2 / 3]
/-- Definitional unfolding of `example1EnsembleProb`. -/
lemma example1EnsembleProb_def : example1EnsembleProb = ![1 / 3, 2 / 3] := by rfl
/-- Both digraphs in `example1Ensemble` are loopless. -/
theorem example1Ensemble_isLoopless (θ : Fin 2) : (example1Ensemble θ).IsLoopless := by
  fin_cases θ <;> [exact example1SplitEven_isLoopless; exact example1SplitOdd_isLoopless]
/-- Neither digraph in `example1Ensemble` is individually strongly connected. -/
theorem example1Ensemble_not_isStronglyConnected (θ : Fin 2) :
    ¬ (example1Ensemble θ).IsStronglyConnected := by
  fin_cases θ
  exacts [example1SplitEven_not_isStronglyConnected, example1SplitOdd_not_isStronglyConnected]
/-- The ensemble union digraph `ensembleUnionDigraph example1Ensemble` is strongly connected. -/
theorem example1Ensemble_union_isStronglyConnected :
    (ensembleUnionDigraph example1Ensemble).IsStronglyConnected := by
  have hEq : ensembleUnionDigraph example1Ensemble = example1Digraph := by
    ext u v; rw [ensembleUnionDigraph_adj, Fin.exists_fin_two, example1Ensemble_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, example1SplitEven_adj,
      example1SplitOdd_adj, example1Digraph_adj]; tauto
  exact hEq ▸ example1Digraph_isStronglyConnected
/-- Strict positivity of `example1EnsembleProb`. -/
theorem example1EnsembleProb_pos (θ : Fin 2) : 0 < example1EnsembleProb θ := by
  fin_cases θ <;> simp [example1EnsembleProb_def]
/-- Normalization `∑ θ, example1EnsembleProb θ = 1`. -/
theorem example1EnsembleProb_sum : ∑ θ : Fin 2, example1EnsembleProb θ = 1 := by
  rw [Fin.sum_univ_two, example1EnsembleProb_def]; norm_num

/-- Non-vacuous i.i.d. random-ensemble instantiation on `Fin 4`: neither member of
`example1Ensemble` is strongly connected, their union digraph is strongly connected, and
`runEnsembleTrajectory` converges from `example1InitialState` with probability at least
`(9 / 10) ^ 9` and almost surely in finite time. -/
theorem example1_theorem2_iid_nonvacuous :
    (∀ θ : Fin 2, (example1Ensemble θ).IsLoopless) ∧
      (∀ θ : Fin 2, ¬ (example1Ensemble θ).IsStronglyConnected) ∧
      (ensembleUnionDigraph example1Ensemble).IsStronglyConnected ∧
      (∀ θ : Fin 2, 0 < example1EnsembleProb θ) ∧
      (∑ θ : Fin 2, example1EnsembleProb θ = 1) ∧
      (∃ k₀ : ℕ, ENNReal.ofReal ((9 / 10 : ℝ) ^ 9) ≤
        ensembleTrajectoryMeasure example1Ensemble example1Ensemble_isLoopless
          (fun θ ↦ le_of_lt (example1EnsembleProb_pos θ)) example1EnsembleProb_sum
          {ω | ReachesQuantizedAverageConsensusFrom example1InitialState
            (fun k j ↦ (runEnsembleTrajectory finFourOrd example1InitialState ω k).stateQ j) k₀}) ∧
      ensembleTrajectoryMeasure example1Ensemble example1Ensemble_isLoopless
        (fun θ ↦ le_of_lt (example1EnsembleProb_pos θ)) example1EnsembleProb_sum
        {ω | ReachesQuantizedAverageConsensus example1InitialState
          (fun k j ↦
            (runEnsembleTrajectory finFourOrd example1InitialState ω k).stateQ j)} = 1 := by
  obtain ⟨k₀, hk₀⟩ :=
    theorem2_dynamic_iid_quantized_average_consensus finFourOrd example1Ensemble_isLoopless
      example1Ensemble_union_isStronglyConnected example1EnsembleProb_pos
      example1EnsembleProb_sum example1InitialState (ε := (1 / 10 : ℝ)) (by norm_num) (by norm_num)
  have hpow : (1 - (1 / 10 : ℝ)) ^ (initialError example1InitialState + Fintype.card (Fin 4)) =
      (9 / 10 : ℝ) ^ 9 := by rw [example1_initialError, Fintype.card_fin]; norm_num
  exact ⟨example1Ensemble_isLoopless, example1Ensemble_not_isStronglyConnected,
    example1Ensemble_union_isStronglyConnected, example1EnsembleProb_pos,
    example1EnsembleProb_sum, ⟨k₀, hpow ▸ hk₀⟩,
    theorem2_dynamic_iid_almost_sure_consensus finFourOrd example1Ensemble_isLoopless
      example1Ensemble_union_isStronglyConnected example1EnsembleProb_pos
      example1EnsembleProb_sum example1InitialState⟩

end DynamicWitnesses

end Papers.arxiv_2103_05172
