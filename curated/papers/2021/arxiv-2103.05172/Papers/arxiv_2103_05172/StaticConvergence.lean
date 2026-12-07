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
public import Papers.arxiv_2103_05172.Example1
public import Papers.arxiv_2103_05172.Markov
import Papers.arxiv_2103_05172.MultiPhase

/-!
# Probabilistic Convergence over Static Strongly Connected Digraphs

This module formalizes the probabilistic finite-time convergence analysis, explicit convergence
horizon bounds, Remark 3 threshold and horizon analysis, and concrete worked instantiations for
oscillation-free quantized average consensus over static strongly connected directed graphs
(Algorithm 1, Theorem 1, and Remark 3) from Rikos, Hadjicostis, and Johansson (*Fast Quantized
Average Consensus over Static and Dynamic Directed Graphs*, arXiv:2103.05172v1) under standard
Lean axioms:

1. **Static trajectory probability measure and consensus event measurability**:
   - Infinite-horizon trajectory probability measure `staticTrajectoryMeasure G hG` on
     `ℕ → StepTable V` for a static loopless finite digraph `G`, with its `IsProbabilityMeasure`
     instance `instIsProbabilityMeasureStaticTrajectoryMeasure`.
   - Measurability of finite-horizon and eventual oscillation-free quantized average consensus
     events (`measurableSet_reachesQuantizedAverageConsensusFrom`,
     `measurableSet_reachesQuantizedAverageConsensus`).
2. **Probabilistic and almost-sure finite-time convergence (Theorem 1)**:
   - Multi-phase absorbing consensus convergence `theorem1_static_absorbing_consensus` achieving
     any target confidence `0 < p₀ < 1`.
   - Zero-Lyapunov convergence `theorem1_static_lyapunov_zero` at confidence
     `(1 - ε) ^ initialError y₀`.
   - Main static convergence theorem `theorem1_static_quantized_average_consensus` establishing
     that for every `0 < ε < 1`, there exists `k₀ : ℕ` from which oscillation-free quantized
     average consensus holds permanently with probability at least
     `(1 - ε) ^ (initialError y₀ + Fintype.card V)`.
   - Case 1 (`2 * initialRemainder y₀ ≤ Fintype.card V`) uniform floor stabilization
     `theorem1_static_case1_floor_consensus` and Case 2 (`Fintype.card V < 2 * initialRemainder y₀`)
     disjoint node-partition stabilization `theorem1_static_case2_partition_consensus`.
   - Almost-sure finite-time quantized average consensus `theorem1_static_almost_sure_consensus`
     with probability `1`.
3. **Target confidence threshold inversion, explicit static horizon, and concrete instantiation**:
   - Sharp equivalence `le_one_sub_pow_iff_le_targetEpsilon` characterizing
     `p₀ ≤ (1 - ε) ^ (initialError y₀ + Fintype.card V)` by `ε ≤ targetEpsilon y₀ p₀`.
   - Explicit computable upper horizon `explicitStaticHorizon G y₀ p₀` and permanent quantized
     average consensus guarantee `remark3_explicit_static_horizon_consensus` for all
     `k₀ ≥ explicitStaticHorizon G y₀ p₀`.
   - Concrete non-vacuity instantiation `example1_theorem1_nonvacuous` on the 4-node network
     `example1Digraph`.

## Main declarations

- `Papers.arxiv_2103_05172.staticTrajectoryMeasure`,
  `Papers.arxiv_2103_05172.instIsProbabilityMeasureStaticTrajectoryMeasure`,
  `Papers.arxiv_2103_05172.measurableSet_reachesQuantizedAverageConsensusFrom`,
  `Papers.arxiv_2103_05172.measurableSet_reachesQuantizedAverageConsensus`
- `Papers.arxiv_2103_05172.theorem1_static_absorbing_consensus`,
  `Papers.arxiv_2103_05172.theorem1_static_lyapunov_zero`,
  `Papers.arxiv_2103_05172.theorem1_static_quantized_average_consensus`,
  `Papers.arxiv_2103_05172.theorem1_static_case1_floor_consensus`,
  `Papers.arxiv_2103_05172.theorem1_static_case2_partition_consensus`,
  `Papers.arxiv_2103_05172.theorem1_static_almost_sure_consensus`
- `Papers.arxiv_2103_05172.le_one_sub_pow_iff_le_targetEpsilon`,
  `Papers.arxiv_2103_05172.explicitStaticHorizon`,
  `Papers.arxiv_2103_05172.remark3_explicit_static_horizon_consensus`,
  `Papers.arxiv_2103_05172.errata_remark3_epsilon_inequality`,
  `Papers.arxiv_2103_05172.errata_remark3_horizon_counterexample`,
  `Papers.arxiv_2103_05172.example1_theorem1_nonvacuous`

## Source correspondence

- `Quant_Journal_MassSplitting_20_AUTO_v05.tex`:
  - Section 4.1, Theorem 1 (``, lines 1155–1313):
    `staticTrajectoryMeasure`, `theorem1_static_absorbing_consensus`,
    `theorem1_static_lyapunov_zero`, `theorem1_static_quantized_average_consensus`,
    `theorem1_static_case1_floor_consensus`, `theorem1_static_case2_partition_consensus`,
    `theorem1_static_almost_sure_consensus`, `example1_theorem1_nonvacuous`.
  - Section 4.1, Remark 3 (lines 1316–1325):
    `le_one_sub_pow_iff_le_targetEpsilon`, `explicitStaticHorizon`,
    `remark3_explicit_static_horizon_consensus`, `errata_remark3_epsilon_inequality`,
    `errata_remark3_horizon_counterexample`.

## Formalization Notes

- In Section 4.1, Remark 3
  (`Quant_Journal_MassSplitting_20_AUTO_v05.tex`, lines 1318–1319,
  arXiv:2103.05172v1), solving for $\varepsilon \in (0, 1)$ to guarantee convergence probability
  $(1 - \varepsilon)^{y^{\mathrm{init}} + n} \ge p_0$ is written with the reversed inequality
  $\varepsilon \ge 1 - 2^{\frac{\log_2 p_0}{y^{\mathrm{init}} + n}}$. Because $\varepsilon \mapsto
  (1 - \varepsilon)^{y^{\mathrm{init}} + n}$ is strictly decreasing on $(0, 1)$, the sharp
  condition is $\varepsilon \le 1 - 2^{\frac{\log_2 p_0}{y^{\mathrm{init}} + n}}$
  (`le_one_sub_pow_iff_le_targetEpsilon`), and on the 4-node network of Example 1 with
  $p_0 = 1 / 2$ there exist $\varepsilon \in (0, 1)$ satisfying the printed lower bound for which
  $(1 - \varepsilon)^{y^{\mathrm{init}} + n} < p_0$ (`errata_remark3_epsilon_inequality`).
- In Section 4.1, Remark 3
  (`Quant_Journal_MassSplitting_20_AUTO_v05.tex`, line 1322,
  arXiv:2103.05172v1), the displayed step bound
  $k_0 \ge (y^{\mathrm{init}} + n) \frac{\log_2(1 - 2^{\log_2 p_0 / (y^{\mathrm{init}} + n)})}
  {\log_2(1 - (1 + \mathcal{D}_{\max}^+)^{-(n - 1)})} (n - 1)$ omits the integer ceiling on the
  window count $\tau$ from eq. (13) (``). On the strongly
  connected 4-node digraph `example1Digraph` and initial state `example1InitialState` with
  $p_0 = 2^{-90} \in (0, 1)$ and $k_0 = 1$, the displayed inequality holds strictly whereas
  oscillation-free consensus from $k_0 = 1$ onward has probability $0 < p_0$ since node $v_4$
  attains $q_4^s[1] = 2 \notin \{4, 5\}$ on every positive-probability trajectory
  (`errata_remark3_horizon_counterexample`). Retaining the integer ceiling with $\tau \ge 1$ on the
  coupled multi-stage potential gives the rigorous explicit bound `explicitStaticHorizon`
  (`remark3_explicit_static_horizon_consensus`).
-/

public section

open Finset Function Matrix MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2103_05172

/-! ### 1. Static Trajectory Probability Measure and Consensus Event Measurability -/

section StaticMeasureAndMeasurability
variable {V : Type*}

/-- The infinite-horizon Markov trajectory probability measure on `ℕ → StepTable V` for a static
loopless finite digraph `G : Digraph V`, specializing `trajectoryMeasure` to the constant graph
sequence `fun _ ↦ G`. -/
noncomputable def staticTrajectoryMeasure [Fintype V] [MeasurableSpace V] (G : Digraph V)
    (hG : G.IsLoopless) : Measure (ℕ → StepTable V) :=
  trajectoryMeasure (fun _ ↦ G) (fun _ ↦ hG)

/-- Definitional unfolding of `staticTrajectoryMeasure`. -/
lemma staticTrajectoryMeasure_def [Fintype V] [MeasurableSpace V] (G : Digraph V)
    (hG : G.IsLoopless) :
    staticTrajectoryMeasure G hG = trajectoryMeasure (fun _ ↦ G) (fun _ ↦ hG) := by rfl

/-- The static trajectory measure `staticTrajectoryMeasure G hG` is a probability measure on
`ℕ → StepTable V`. -/
scoped instance instIsProbabilityMeasureStaticTrajectoryMeasure [Fintype V] [MeasurableSpace V]
    (G : Digraph V) (hG : G.IsLoopless) :
    IsProbabilityMeasure (staticTrajectoryMeasure G hG) := by
  rw [staticTrajectoryMeasure_def]
  infer_instance

/-- Measurability of the permanent oscillation-free quantized average consensus event from time
step `k₀` onward on `ℕ → StepTable V`. -/
theorem measurableSet_reachesQuantizedAverageConsensusFrom [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ) (k₀ : ℕ) :
    MeasurableSet
      {ξ : ℕ → StepTable V |
        ReachesQuantizedAverageConsensusFrom y₀
          (fun k j ↦ (runTrajectory ord y₀ ξ k).stateQ j) k₀} := by
  have : Countable V := Finite.to_countable
  have hEq :
      {ξ : ℕ → StepTable V |
        ReachesQuantizedAverageConsensusFrom y₀
          (fun k j ↦ (runTrajectory ord y₀ ξ k).stateQ j) k₀} =
        ⋂ j : V,
          ({ξ : ℕ → StepTable V |
              ∀ k ≥ k₀, (runTrajectory ord y₀ ξ k).stateQ j = floorAverage y₀} ∪
            {ξ : ℕ → StepTable V |
              ∀ k ≥ k₀, (runTrajectory ord y₀ ξ k).stateQ j = ceilAverage y₀}) := by
    ext ξ
    simp [reachesQuantizedAverageConsensusFrom_iff]
  rw [hEq]
  exact MeasurableSet.iInter fun j ↦
    (measurableSet_forall_ge_runTrajectory_event ord y₀ k₀
      (fun s ↦ s.stateQ j = floorAverage y₀)).union
    (measurableSet_forall_ge_runTrajectory_event ord y₀ k₀
      (fun s ↦ s.stateQ j = ceilAverage y₀))

/-- Measurability of the eventual finite-time oscillation-free quantized average consensus event on
`ℕ → StepTable V`. -/
theorem measurableSet_reachesQuantizedAverageConsensus [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ) :
    MeasurableSet
      {ξ : ℕ → StepTable V |
        ReachesQuantizedAverageConsensus y₀
          (fun k j ↦ (runTrajectory ord y₀ ξ k).stateQ j)} := by
  have hEq :
      {ξ : ℕ → StepTable V |
        ReachesQuantizedAverageConsensus y₀
          (fun k j ↦ (runTrajectory ord y₀ ξ k).stateQ j)} =
        ⋃ k₀ : ℕ,
          {ξ : ℕ → StepTable V |
            ReachesQuantizedAverageConsensusFrom y₀
              (fun k j ↦ (runTrajectory ord y₀ ξ k).stateQ j) k₀} := by
    ext ξ
    simp [reachesQuantizedAverageConsensus_iff]
  rw [hEq]
  exact MeasurableSet.iUnion fun k₀ ↦
    measurableSet_reachesQuantizedAverageConsensusFrom ord y₀ k₀

end StaticMeasureAndMeasurability

/-! ### 2. Probabilistic and Almost-Sure Convergence on Static Digraphs -/

section StaticConvergenceTheorems
variable {V : Type*}

private lemma runStepsFrom_congr [Fintype V] (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V)
    {ω₁ ω₂ : ℕ → V → V} {K : ℕ} (h : ∀ t < K, ω₁ t = ω₂ t) :
    runStepsFrom ord s ω₁ K = runStepsFrom ord s ω₂ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [runStepsFrom_succ, runStepsFrom_succ,
      ih (fun t ht ↦ h t (Nat.lt_succ_of_lt ht)), h K (Nat.lt_succ_self K)]

private lemma runFinSteps_eq_runStepsFrom [Fintype V] (ord : V ≃ Fin (Fintype.card V))
    (s : AlgState V) (W : ℕ) (η₀ : Fin W → StepTable V) :
    ∃ ω : ℕ → V → V, runFinSteps ord s W η₀ = runStepsFrom ord s ω W := by
  induction W with
  | zero => exact ⟨fun _ l ↦ l, by simp⟩
  | succ W ih =>
    obtain ⟨ω₀, hω₀⟩ := ih (fun i ↦ η₀ i.castSucc)
    let σW : V → V :=
      fun l ↦ η₀ (Fin.last W) l ((runFinSteps ord s W (fun i ↦ η₀ i.castSucc)).loc l)
    let ω : ℕ → V → V := fun t ↦ if t < W then ω₀ t else σW
    refine ⟨ω, ?_⟩
    have hpre : runStepsFrom ord s ω W = runStepsFrom ord s ω₀ W :=
      runStepsFrom_congr ord s fun t ht ↦ by simp [ω, ht]
    have hlast : ω W = σW := by simp [ω]
    rw [runFinSteps_succ, runStepsFrom_succ, hpre, ← hω₀, hlast]

private noncomputable def stageEpsilon (M : ℕ) (p₀ : ℝ) : ℝ :=
  1 - (2 : ℝ) ^ (Real.logb 2 p₀ / (M : ℝ))

private lemma stageEpsilon_spec {M : ℕ} (hM : 0 < M) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) :
    0 < stageEpsilon M p₀ ∧ stageEpsilon M p₀ < 1 ∧ (1 - stageEpsilon M p₀) ^ M = p₀ := by
  have hM_pos : 0 < (M : ℝ) := by exact_mod_cast hM
  have hpow : ((2 : ℝ) ^ (Real.logb 2 p₀ / (M : ℝ))) ^ M = p₀ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      div_mul_cancel₀ _ (ne_of_gt hM_pos), Real.rpow_logb (by norm_num) (by norm_num) hp₀]
  have hlt1 : (2 : ℝ) ^ (Real.logb 2 p₀ / (M : ℝ)) < 1 := by
    have hlog : Real.logb 2 p₀ < 0 := Real.logb_neg (by norm_num) hp₀ hp₁
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos hlog hM_pos)
  have hpos : 0 < (2 : ℝ) ^ (Real.logb 2 p₀ / (M : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  dsimp only [stageEpsilon]
  refine ⟨by linarith, by linarith, ?_⟩
  simpa using hpow

private lemma static_matrixSeqProd_ge [Fintype V] {G : Digraph V} (hSC : G.IsStronglyConnected)
    (k₀ : ℕ) (j u : V) :
    ((1 + (G.maxOutDegree : ℝ))⁻¹) ^ (Fintype.card V - 1) ≤
      matrixSeqProd (dynTransitionMatrix (fun _ ↦ G)) k₀ (Fintype.card V - 1) j u := by
  classical
  have hEq : dynTransitionMatrix (fun _ : ℕ ↦ G) = fun _ ↦ transitionMatrix G :=
    funext fun _ ↦ dynTransitionMatrix_def (fun _ ↦ G) _
  rw [hEq, matrixSeqProd_const, ← tokenProbAfter_eq_pow]
  exact lemma1_tokenProbAfter_ge hSC u j

private lemma static_potential_drop [Fintype V] (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ)
    (W : ℕ) (s' : AlgState V)
    (hs' : ConservesInitialMass y₀ s' ∧ tokenSqSum s' ≤ tokenSqSum (initState y₀))
    (hnot : ¬ IsAbsorbingConsensus y₀ s') :
    ∃ j : V, ∀ (η₀ : Fin W → StepTable V) (ξ : StepTable V),
      (∀ l : V, (runFinSteps ord s' W η₀).loc l = j) →
        statePotential y₀
          ((runFinSteps ord s' W η₀).stepState ord
            (fun l ↦ ξ l ((runFinSteps ord s' W η₀).loc l))) + 1 ≤
          statePotential y₀ s' := by
  obtain ⟨j, hj⟩ := exists_target_node_of_not_isAbsorbingConsensus ord hs'.1 hs'.2 hnot
  refine ⟨j, fun η₀ ξ hloc ↦ ?_⟩
  obtain ⟨ω, hω⟩ := runFinSteps_eq_runStepsFrom ord s' W η₀
  rw [hω] at hloc ⊢
  exact hj ω W (fun l ↦ ξ l ((runStepsFrom ord s' ω W).loc l)) hloc

/-- On any finite loopless strongly connected digraph `G`, for every initial integer vector `y₀`
and target probability `0 < p₀ < 1`, there exists a finite horizon `k₀ : ℕ` from which the coupled
token trajectory remains permanently in an absorbing consensus configuration with probability at
least `p₀`. -/
theorem theorem1_static_absorbing_consensus [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (ord : V ≃ Fin (Fintype.card V)) {G : Digraph V}
    (hG : G.IsLoopless) (hSC : G.IsStronglyConnected) (y₀ : V → ℤ) {p₀ : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) :
    ∃ k₀ : ℕ,
      ENNReal.ofReal p₀ ≤
        staticTrajectoryMeasure G hG
          {ξ : ℕ → StepTable V |
            ∀ k ≥ k₀, IsAbsorbingConsensus y₀ (runTrajectory ord y₀ ξ k)} := by
  rcases stageEpsilon_spec (Nat.succ_pos _) hp₀ hp₁ with ⟨hε₀, hε₁, hpow⟩
  let Inv : AlgState V → Prop :=
    fun s ↦ ConservesInitialMass y₀ s ∧ tokenSqSum s ≤ tokenSqSum (initState y₀)
  have hp_pos : (0 : ℝ) < ((1 + (G.maxOutDegree : ℝ))⁻¹) ^ (Fintype.card V - 1) := by positivity
  obtain ⟨k₀, hk₀⟩ :=
    exists_trajectoryMeasure_absorb_ge_pow (V := V) ord y₀ (G := fun _ ↦ G) (fun _ ↦ hG)
      (Inv := Inv) (Absorb := IsAbsorbingConsensus y₀) (Ψ := statePotential y₀)
      ⟨conservesInitialMass_initState y₀, le_rfl⟩
      (fun s σ hs ↦ ⟨hs.1.stepState ord σ, (tokenSqSum_stepState_le ord s σ).trans hs.2⟩)
      (fun _ σ hs ↦ hs.stepState ord σ)
      (fun _ σ hs ↦ (statePotential_stepState_le ord hs.2 σ).1)
      (Fintype.card V - 1)
      (static_potential_drop ord y₀ (Fintype.card V - 1))
      hp_pos
      (fun b j u ↦ static_matrixSeqProd_ge hSC (b * (Fintype.card V - 1 + 1)) j u)
      (Nat.lt_succ_self (statePotential y₀ (initState y₀)))
      hε₀ hε₁
  refine ⟨k₀, ?_⟩
  rw [staticTrajectoryMeasure_def, ← hpow]
  exact hk₀

/-- On a nonempty finite loopless strongly connected digraph `G`, for every `0 < ε < 1` there
exists a finite horizon `k₀' : ℕ` from which both `tokenLyapunov` and `nodeLyapunov` vanish
permanently (confining all stationary and moving token values to
`{floorAverage y₀, ceilAverage y₀}`) with probability at least `(1 - ε) ^ initialError y₀`. -/
theorem theorem1_static_lyapunov_zero [Fintype V] [Nonempty V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (ord : V ≃ Fin (Fintype.card V)) {G : Digraph V}
    (hG : G.IsLoopless) (hSC : G.IsStronglyConnected) (y₀ : V → ℤ) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ k₀' : ℕ,
      ENNReal.ofReal ((1 - ε) ^ initialError y₀) ≤
        staticTrajectoryMeasure G hG
          {ξ : ℕ → StepTable V |
            ∀ k ≥ k₀',
              tokenLyapunov y₀ (runTrajectory ord y₀ ξ k) = 0 ∧
                nodeLyapunov y₀ (runTrajectory ord y₀ ξ k) = 0} := by
  rcases eq_or_ne (initialError y₀) 0 with herr0 | herr_ne
  · refine ⟨0, ?_⟩
    have hEq :
        {ξ : ℕ → StepTable V |
          ∀ k ≥ 0,
            tokenLyapunov y₀ (runTrajectory ord y₀ ξ k) = 0 ∧
              nodeLyapunov y₀ (runTrajectory ord y₀ ξ k) = 0} = Set.univ := by
      ext ξ
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro k _
      rw [runTrajectory_eq_runSteps]
      have htok_le :=
        tokenLyapunov_runSteps_le_two_mul_initialError ord y₀ (trajectoryRouting ord y₀ ξ) k
      rw [herr0, mul_zero, Nat.le_zero] at htok_le
      have hnode_le :=
        nodeLyapunov_le_tokenLyapunov y₀ (runSteps ord y₀ (trajectoryRouting ord y₀ ξ) k)
      exact ⟨htok_le, by omega⟩
    rw [herr0, pow_zero, ENNReal.ofReal_one, hEq, measure_univ]
  · have hp₀ : 0 < (1 - ε) ^ initialError y₀ := pow_pos (by linarith) _
    have hp₁ : (1 - ε) ^ initialError y₀ < 1 := pow_lt_one₀ (by linarith) (by linarith) herr_ne
    obtain ⟨k₀', hk₀'⟩ := theorem1_static_absorbing_consensus ord hG hSC y₀ hp₀ hp₁
    refine ⟨k₀', hk₀'.trans (measure_mono fun ξ hξ k hk ↦ ?_)⟩
    have htok0 : tokenLyapunov y₀ (runTrajectory ord y₀ ξ k) = 0 :=
      (hξ k hk).tokenLyapunov_eq_zero
    have hnode_le := nodeLyapunov_le_tokenLyapunov y₀ (runTrajectory ord y₀ ξ k)
    exact ⟨htok0, by omega⟩

private lemma exists_static_absorbing_consensus_pow [Fintype V] [Nonempty V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (ord : V ≃ Fin (Fintype.card V)) {G : Digraph V}
    (hG : G.IsLoopless) (hSC : G.IsStronglyConnected) (y₀ : V → ℤ) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ k₀ : ℕ,
      ENNReal.ofReal ((1 - ε) ^ (initialError y₀ + Fintype.card V)) ≤
        staticTrajectoryMeasure G hG
          {ξ : ℕ → StepTable V |
            ∀ k ≥ k₀, IsAbsorbingConsensus y₀ (runTrajectory ord y₀ ξ k)} := by
  have hN_ne : initialError y₀ + Fintype.card V ≠ 0 :=
    ne_of_gt (Nat.add_pos_right (initialError y₀) Fintype.card_pos)
  exact theorem1_static_absorbing_consensus ord hG hSC y₀ (pow_pos (by linarith) _)
    (pow_lt_one₀ (by linarith) (by linarith) hN_ne)

/-- **Probabilistic finite-time quantized average consensus on static strongly connected digraphs**:
for any nonempty finite loopless strongly connected digraph `G`, initial integer state `y₀`, and
`0 < ε < 1`, there exists `k₀ : ℕ` such that oscillation-free quantized average consensus from `k₀`
onward holds with probability at least `(1 - ε) ^ (initialError y₀ + Fintype.card V)`. -/
theorem theorem1_static_quantized_average_consensus [Fintype V] [Nonempty V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (ord : V ≃ Fin (Fintype.card V)) {G : Digraph V}
    (hG : G.IsLoopless) (hSC : G.IsStronglyConnected) (y₀ : V → ℤ) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ k₀ : ℕ,
      ENNReal.ofReal ((1 - ε) ^ (initialError y₀ + Fintype.card V)) ≤
        staticTrajectoryMeasure G hG
          {ξ : ℕ → StepTable V |
            ReachesQuantizedAverageConsensusFrom y₀
              (fun k j ↦ (runTrajectory ord y₀ ξ k).stateQ j) k₀} := by
  obtain ⟨k₀, hk₀⟩ := exists_static_absorbing_consensus_pow ord hG hSC y₀ hε₀ hε₁
  refine ⟨k₀, hk₀.trans (measure_mono fun ξ hξ ↦ ?_)⟩
  have habs₀ : IsAbsorbingConsensus y₀ (runSteps ord y₀ (trajectoryRouting ord y₀ ξ) k₀) := by
    rw [← runTrajectory_eq_runSteps]
    exact hξ k₀ le_rfl
  simp only [Set.mem_ofPred_eq, runTrajectory_eq_runSteps]
  exact habs₀.reachesQuantizedAverageConsensusFrom ord

/-- When `2 * initialRemainder y₀ ≤ (Fintype.card V : ℤ)` ($2n - 2R \ge n$), for every `0 < ε < 1`
there exists `k₀ : ℕ` from which every node's stationary token `yIns` and quantized estimate
`stateQ` stabilize permanently to `floorAverage y₀` with probability at least
`(1 - ε) ^ (initialError y₀ + Fintype.card V)`. -/
theorem theorem1_static_case1_floor_consensus [Fintype V] [Nonempty V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (ord : V ≃ Fin (Fintype.card V)) {G : Digraph V}
    (hG : G.IsLoopless) (hSC : G.IsStronglyConnected) (y₀ : V → ℤ)
    (hR : 2 * initialRemainder y₀ ≤ (Fintype.card V : ℤ)) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ k₀ : ℕ,
      ENNReal.ofReal ((1 - ε) ^ (initialError y₀ + Fintype.card V)) ≤
        staticTrajectoryMeasure G hG
          {ξ : ℕ → StepTable V |
            ∀ k ≥ k₀, ∀ j : V,
              (runTrajectory ord y₀ ξ k).yIns j = floorAverage y₀ ∧
                (runTrajectory ord y₀ ξ k).stateQ j = floorAverage y₀} := by
  obtain ⟨k₀, hk₀⟩ := exists_static_absorbing_consensus_pow ord hG hSC y₀ hε₀ hε₁
  refine ⟨k₀, hk₀.trans (measure_mono fun ξ hξ k hk j ↦ ?_)⟩
  exact (hξ k hk).yIns_eq_floorAverage_of_two_mul_rem_le hR j

/-- When `(Fintype.card V : ℤ) < 2 * initialRemainder y₀` ($2n - 2R < n$), for every `0 < ε < 1`
there exists `k₀ : ℕ` such that with probability at least
`(1 - ε) ^ (initialError y₀ + Fintype.card V)` the vertex set partitions into disjoint subsets `V₁`
of cardinality `2 * Fintype.card V - 2 * (initialRemainder y₀).toNat` and `V₂` of cardinality
`2 * (initialRemainder y₀).toNat - Fintype.card V` on which `yIns` and `stateQ` stabilize
permanently from `k₀` onward to `floorAverage y₀` and `ceilAverage y₀`, respectively. -/
theorem theorem1_static_case2_partition_consensus [Fintype V] [Nonempty V] [DecidableEq V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (ord : V ≃ Fin (Fintype.card V))
    {G : Digraph V} (hG : G.IsLoopless) (hSC : G.IsStronglyConnected) (y₀ : V → ℤ)
    (hR : (Fintype.card V : ℤ) < 2 * initialRemainder y₀) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ k₀ : ℕ,
      ENNReal.ofReal ((1 - ε) ^ (initialError y₀ + Fintype.card V)) ≤
        staticTrajectoryMeasure G hG
          {ξ : ℕ → StepTable V |
            ∃ V₁ V₂ : Finset V,
              Disjoint V₁ V₂ ∧
                V₁ ∪ V₂ = Finset.univ ∧
                  V₁.card = 2 * Fintype.card V - 2 * (initialRemainder y₀).toNat ∧
                    V₂.card = 2 * (initialRemainder y₀).toNat - Fintype.card V ∧
                      (∀ k ≥ k₀, ∀ j ∈ V₁,
                        (runTrajectory ord y₀ ξ k).yIns j = floorAverage y₀ ∧
                          (runTrajectory ord y₀ ξ k).stateQ j = floorAverage y₀) ∧
                        (∀ k ≥ k₀, ∀ j ∈ V₂,
                          (runTrajectory ord y₀ ξ k).yIns j = ceilAverage y₀ ∧
                            (runTrajectory ord y₀ ξ k).stateQ j = ceilAverage y₀)} := by
  obtain ⟨k₀, hk₀⟩ := exists_static_absorbing_consensus_pow ord hG hSC y₀ hε₀ hε₁
  refine ⟨k₀, hk₀.trans (measure_mono fun ξ hξ ↦ ?_)⟩
  have habs₀ : IsAbsorbingConsensus y₀ (runTrajectory ord y₀ ξ k₀) := hξ k₀ le_rfl
  obtain ⟨V₁, V₂, hdisj, hunion, hcard₁, hcard₂, hV₁, hV₂⟩ :=
    habs₀.exists_partition_of_lt_two_mul_rem hR
  have hstab :
      ∀ k ≥ k₀,
        (runTrajectory ord y₀ ξ k).yIns = (runTrajectory ord y₀ ξ k₀).yIns ∧
          (runTrajectory ord y₀ ξ k).stateQ = (runTrajectory ord y₀ ξ k₀).yIns := by
    intro k hk
    have habs_steps :
        IsAbsorbingConsensus y₀ (runSteps ord y₀ (trajectoryRouting ord y₀ ξ) k₀) := by
      rwa [← runTrajectory_eq_runSteps]
    have hstep_k :
        runTrajectory ord y₀ ξ k =
          runStepsFrom ord (runSteps ord y₀ (trajectoryRouting ord y₀ ξ) k₀)
            (fun t ↦ trajectoryRouting ord y₀ ξ (k₀ + t)) (k - k₀) := by
      rw [runTrajectory_eq_runSteps, ← runSteps_add, Nat.add_sub_of_le hk]
    rw [hstep_k, runTrajectory_eq_runSteps ord y₀ ξ k₀]
    exact (habs_steps.runStepsFrom_invariants ord
      (fun t ↦ trajectoryRouting ord y₀ ξ (k₀ + t)) (k - k₀)).2
  refine ⟨V₁, V₂, hdisj, hunion, hcard₁, hcard₂, fun k hk j hj ↦ ?_, fun k hk j hj ↦ ?_⟩
  · rcases hstab k hk with ⟨hyins, hstateQ⟩
    have hj₀ := (hV₁ j hj).1
    exact ⟨(congrFun hyins j).trans hj₀, (congrFun hstateQ j).trans hj₀⟩
  · rcases hstab k hk with ⟨hyins, hstateQ⟩
    have hj₀ := (hV₂ j hj).1
    exact ⟨(congrFun hyins j).trans hj₀, (congrFun hstateQ j).trans hj₀⟩

/-- **Almost-sure finite-time oscillation-free quantized average consensus**: on any nonempty
finite loopless strongly connected digraph `G` and initial integer state `y₀`, the trajectory
measure of eventual permanent quantized average consensus equals `1`. -/
theorem theorem1_static_almost_sure_consensus [Fintype V] [Nonempty V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (ord : V ≃ Fin (Fintype.card V)) {G : Digraph V}
    (hG : G.IsLoopless) (hSC : G.IsStronglyConnected) (y₀ : V → ℤ) :
    staticTrajectoryMeasure G hG
      {ξ : ℕ → StepTable V |
        ReachesQuantizedAverageConsensus y₀
          (fun k j ↦ (runTrajectory ord y₀ ξ k).stateQ j)} = 1 := by
  set μ := staticTrajectoryMeasure G hG
  set E : Set (ℕ → StepTable V) :=
    {ξ | ReachesQuantizedAverageConsensus y₀ (fun k j ↦ (runTrajectory ord y₀ ξ k).stateQ j)}
  refine le_antisymm prob_le_one ?_
  have hfin : μ E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
  set r : ℝ := (μ E).toReal
  have hr_nonneg : 0 ≤ r := ENNReal.toReal_nonneg
  have hr_ofReal : ENNReal.ofReal r = μ E := ENNReal.ofReal_toReal hfin
  have hr_ge_one : 1 ≤ r := by
    by_contra hlt
    push Not at hlt
    let p₀ : ℝ := (r + 1) / 2
    have hp₀ : 0 < p₀ := by dsimp [p₀]; linarith
    have hp₁ : p₀ < 1 := by dsimp [p₀]; linarith
    obtain ⟨k₀, hk₀⟩ := theorem1_static_absorbing_consensus ord hG hSC y₀ hp₀ hp₁
    have hsub :
        {ξ : ℕ → StepTable V |
          ∀ k ≥ k₀, IsAbsorbingConsensus y₀ (runTrajectory ord y₀ ξ k)} ⊆ E := by
      intro ξ hξ
      refine ⟨k₀, ?_⟩
      have habs₀ : IsAbsorbingConsensus y₀ (runSteps ord y₀ (trajectoryRouting ord y₀ ξ) k₀) := by
        rw [← runTrajectory_eq_runSteps]
        exact hξ k₀ le_rfl
      simp only [runTrajectory_eq_runSteps]
      exact habs₀.reachesQuantizedAverageConsensusFrom ord
    have hle_E : ENNReal.ofReal p₀ ≤ ENNReal.ofReal r := by
      rw [hr_ofReal]
      exact hk₀.trans (measure_mono hsub)
    have hp_le_r : p₀ ≤ r := (ENNReal.ofReal_le_ofReal_iff hr_nonneg).mp hle_E
    dsimp [p₀] at hp_le_r
    linarith
  rw [← ENNReal.ofReal_one, ← hr_ofReal]
  exact ENNReal.ofReal_le_ofReal hr_ge_one

end StaticConvergenceTheorems

/-! ### 3. Confidence Threshold Inversion, Explicit Horizon, and Errata Counterexamples -/

section HorizonAndCounterexamples
variable {V : Type*}

/-- Sharp confidence-threshold inversion: for `0 < p₀ < 1` and `ε ≤ 1` on a nonempty finite
network, `p₀ ≤ (1 - ε) ^ (initialError y₀ + Fintype.card V)` holds if and only if
`ε ≤ targetEpsilon y₀ p₀`. -/
theorem le_one_sub_pow_iff_le_targetEpsilon [Fintype V] [Nonempty V] (y₀ : V → ℤ) {p₀ ε : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) (hε₁ : ε ≤ 1) :
    p₀ ≤ (1 - ε) ^ (initialError y₀ + Fintype.card V) ↔ ε ≤ targetEpsilon y₀ p₀ := by
  set N : ℕ := initialError y₀ + Fintype.card V
  have hN_ne : N ≠ 0 := ne_of_gt (Nat.add_pos_right (initialError y₀) Fintype.card_pos)
  rcases one_sub_targetEpsilon_pow_eq y₀ hp₀ hp₁ with ⟨_, ht₁, hpow⟩
  change p₀ ≤ (1 - ε) ^ N ↔ ε ≤ targetEpsilon y₀ p₀
  conv_lhs => rw [← hpow]
  rw [pow_le_pow_iff_left₀ (by linarith) (by linarith) hN_ne]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Explicit finite-time convergence horizon `explicitStaticHorizon G y₀ p₀` guaranteeing permanent
oscillation-free quantized average consensus with probability at least `p₀ ∈ (0, 1)` on a nonempty
loopless strongly connected digraph `G`. -/
noncomputable def explicitStaticHorizon [Fintype V] (G : Digraph V) (y₀ : V → ℤ) (p₀ : ℝ) : ℕ :=
  let M := statePotential y₀ (initState y₀) + 1
  let ε' := 1 - (2 : ℝ) ^ (Real.logb 2 p₀ / (M : ℝ))
  let q := (((1 + (G.maxOutDegree : ℝ))⁻¹) ^ (Fintype.card V - 1)) ^ Fintype.card V
  let τ := max 1 ⌈Real.log ε' / Real.log (1 - q)⌉.toNat
  M * (τ * Fintype.card V)

/-- Definitional unfolding of `explicitStaticHorizon`. -/
lemma explicitStaticHorizon_def [Fintype V] (G : Digraph V) (y₀ : V → ℤ) (p₀ : ℝ) :
    explicitStaticHorizon G y₀ p₀ =
      (let M := statePotential y₀ (initState y₀) + 1
       let ε' := 1 - (2 : ℝ) ^ (Real.logb 2 p₀ / (M : ℝ))
       let q := (((1 + (G.maxOutDegree : ℝ))⁻¹) ^ (Fintype.card V - 1)) ^ Fintype.card V
       let τ := max 1 ⌈Real.log ε' / Real.log (1 - q)⌉.toNat
       M * (τ * Fintype.card V)) := by rfl

/-- Quantitative finite-time convergence bound for static strongly connected digraphs: for every
`0 < p₀ < 1` and every time step `k₀ ≥ explicitStaticHorizon G y₀ p₀`, permanent oscillation-free
quantized average consensus from `k₀` onward holds with probability at least `p₀`. -/
theorem remark3_explicit_static_horizon_consensus [Fintype V] [Nonempty V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (ord : V ≃ Fin (Fintype.card V)) {G : Digraph V}
    (hG : G.IsLoopless) (hSC : G.IsStronglyConnected) (y₀ : V → ℤ) {p₀ : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) {k₀ : ℕ} (hk₀ : explicitStaticHorizon G y₀ p₀ ≤ k₀) :
    ENNReal.ofReal p₀ ≤
      staticTrajectoryMeasure G hG
        {ξ : ℕ → StepTable V |
          ReachesQuantizedAverageConsensusFrom y₀
            (fun k j ↦ (runTrajectory ord y₀ ξ k).stateQ j) k₀} := by
  set M : ℕ := statePotential y₀ (initState y₀) + 1
  set ε' : ℝ := stageEpsilon M p₀
  set W : ℕ := Fintype.card V - 1
  set p : ℝ := ((1 + (G.maxOutDegree : ℝ))⁻¹) ^ W
  set q : ℝ := p ^ Fintype.card V
  set τ : ℕ := max 1 ⌈Real.log ε' / Real.log (1 - q)⌉.toNat
  rcases stageEpsilon_spec (Nat.succ_pos _) hp₀ hp₁ with ⟨hε'₀, hε'₁, hpowM⟩
  have hp_pos : 0 < p := by positivity
  have hp_le_one : p ≤ 1 := by
    have hinv : (1 + (G.maxOutDegree : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) G.maxOutDegree])
    exact pow_le_one₀ (by positivity) hinv
  have hq_pos : 0 < q := pow_pos hp_pos _
  have hq_le_one : q ≤ 1 := pow_le_one₀ (le_of_lt hp_pos) hp_le_one
  have hτ_decay : (1 - q) ^ τ ≤ ε' := by
    rcases lt_or_eq_of_le hq_le_one with hq_lt | hq_eq
    · have hceil_le : ⌈Real.log ε' / Real.log (1 - q)⌉ ≤ (τ : ℤ) := by
        have h1 :
            ⌈Real.log ε' / Real.log (1 - q)⌉ ≤
              (⌈Real.log ε' / Real.log (1 - q)⌉.toNat : ℤ) :=
          Int.self_le_toNat _
        have h2 : (⌈Real.log ε' / Real.log (1 - q)⌉.toNat : ℤ) ≤ (τ : ℤ) := by
          exact_mod_cast le_max_right 1 _
        exact h1.trans h2
      exact one_sub_pow_le_of_ceil_log_div_le hε'₀ hq_pos hq_lt hceil_le
    · have hτ_pos : τ ≠ 0 := ne_of_gt (lt_of_lt_of_le Nat.one_pos (le_max_left 1 _))
      rw [hq_eq, sub_self, zero_pow hτ_pos]
      exact le_of_lt hε'₀
  let Inv : AlgState V → Prop :=
    fun s ↦ ConservesInitialMass y₀ s ∧ tokenSqSum s ≤ tokenSqSum (initState y₀)
  have habs_bound :=
    pow_one_sub_le_trajectoryMeasure_absorb (V := V) ord y₀ (G := fun _ ↦ G) (fun _ ↦ hG)
      (Inv := Inv) (Absorb := IsAbsorbingConsensus y₀) (Ψ := statePotential y₀)
      ⟨conservesInitialMass_initState y₀, le_rfl⟩
      (fun s σ hs ↦ ⟨hs.1.stepState ord σ, (tokenSqSum_stepState_le ord s σ).trans hs.2⟩)
      (fun _ σ hs ↦ hs.stepState ord σ)
      (fun _ σ hs ↦ (statePotential_stepState_le ord hs.2 σ).1)
      W
      (static_potential_drop ord y₀ W)
      (le_of_lt hp_pos)
      (fun b j u ↦ static_matrixSeqProd_ge hSC (b * (W + 1)) j u)
      (Nat.lt_succ_self (statePotential y₀ (initState y₀)))
      (le_of_lt hε'₁)
      hτ_decay
  have hW1 : W + 1 = Fintype.card V := Nat.sub_add_cancel Fintype.card_pos
  have hhor : M * (τ * (W + 1)) = explicitStaticHorizon G y₀ p₀ := by
    rw [hW1, explicitStaticHorizon_def]
    rfl
  rw [hpowM, hhor, ← staticTrajectoryMeasure_def] at habs_bound
  refine habs_bound.trans (measure_mono fun ξ hξ ↦ ?_)
  have habs_k₀ : IsAbsorbingConsensus y₀ (runSteps ord y₀ (trajectoryRouting ord y₀ ξ) k₀) := by
    rw [← runTrajectory_eq_runSteps]
    exact hξ k₀ hk₀
  simp only [Set.mem_ofPred_eq, runTrajectory_eq_runSteps]
  exact habs_k₀.reachesQuantizedAverageConsensusFrom ord

/-- Counterexample to the reversed threshold inequality $\varepsilon \ge 1 -
2^{\frac{\log_2 p_0}{y^{\mathrm{init}} + n}}$: on `example1InitialState` (`Fin 4`) and target
probability `p₀ = 1 / 2`, there exists `ε ∈ (0, 1)` satisfying `targetEpsilon
example1InitialState (1 / 2) ≤ ε` for which `(1 - ε) ^ (initialError example1InitialState +
Fintype.card (Fin 4)) < 1 / 2`. -/
theorem errata_remark3_epsilon_inequality :
    ∃ ε : ℝ,
      0 < ε ∧
        ε < 1 ∧
          targetEpsilon example1InitialState (1 / 2 : ℝ) ≤ ε ∧
            (1 - ε) ^ (initialError example1InitialState + Fintype.card (Fin 4)) < (1 / 2 : ℝ) := by
  have hp₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hp₁ : (1 / 2 : ℝ) < 1 := by norm_num
  rcases one_sub_targetEpsilon_pow_eq example1InitialState hp₀ hp₁ with ⟨ht₀, ht₁, _⟩
  let ε : ℝ := (1 + targetEpsilon example1InitialState (1 / 2 : ℝ)) / 2
  have hε₀ : 0 < ε := by dsimp [ε]; linarith
  have hε₁ : ε < 1 := by dsimp [ε]; linarith
  have hgt : targetEpsilon example1InitialState (1 / 2 : ℝ) < ε := by dsimp [ε]; linarith
  refine ⟨ε, hε₀, hε₁, le_of_lt hgt, lt_of_not_ge fun hge ↦ ?_⟩
  have hle :=
    (le_one_sub_pow_iff_le_targetEpsilon example1InitialState hp₀ hp₁ (le_of_lt hε₁)).mp hge
  linarith

private lemma one_sub_mul_le_pow_of_le_one {x : ℝ} (hx₁ : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hsq : 0 ≤ (n : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)
    have hid :
        (1 - (n : ℝ) * x) * (1 - x) = 1 - ((n + 1 : ℕ) : ℝ) * x + (n : ℝ) * x ^ 2 := by
      push_cast; ring
    rw [pow_succ]
    linarith

private lemma example1_step1_stateQ_node3_eq_two (σ : Fin 4 → Fin 4)
    (hσ : ∀ l : Fin 4, σ l = l ∨ example1Digraph.Adj l (σ l)) :
    ((initState example1InitialState).stepState finFourOrd σ).stateQ 3 = 2 := by
  have h0_ne : σ 0 ≠ 3 := by
    rcases hσ 0 with h | h
    · rw [h]; decide
    · rw [example1Digraph_adj] at h; omega
  have h2_ne : σ 2 ≠ 3 := by
    rcases hσ 2 with h | h
    · rw [h]; decide
    · rw [example1Digraph_adj] at h; omega
  set s₁ := (initState example1InitialState).stepState finFourOrd σ
  have hs₁_yIns : ∀ j : Fin 4, s₁.yIns j = example1InitialState j := by
    intro j
    rw [stepState_yIns, AlgState.splitDelta_def, AlgState.massY_def, AlgState.massZ_def,
      sum_tokensAt_eq_sum, card_tokensAt_eq_sum]
    fin_cases j <;> simp [example1InitialState_def]
  have hs₁_yOut : ∀ j : Fin 4, s₁.yOut j = example1InitialState j := by
    intro j
    rw [stepState_yOut, AlgState.nextYOut_def, AlgState.splitDelta_def, AlgState.splitRem_def,
      AlgState.massY_def, AlgState.massZ_def, sum_tokensAt_eq_sum, card_tokensAt_eq_sum,
      tokenRank_eq_sum]
    fin_cases j <;> simp [example1InitialState_def]
  have hs₁_qsPrev3 : s₁.qsPrev 3 = 2 := by
    rw [stepState_qsPrev, AlgState.stateQ_def, AlgState.massY_def, AlgState.massZ_def,
      sum_tokensAt_eq_sum, card_tokensAt_eq_sum]
    simp [example1InitialState_def]
  have hloc : s₁.loc = σ := rfl
  rw [AlgState.stateQ_def, AlgState.massY_def, AlgState.massZ_def, sum_tokensAt_eq_sum,
    card_tokensAt_eq_sum, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [hs₁_yIns, hs₁_yOut, hs₁_qsPrev3, hloc, h0_ne, h2_ne, ↓reduceIte,
    example1InitialState_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_three]
  by_cases h1 : σ 1 = 3 <;> by_cases h3 : σ 3 = 3 <;> simp [h1, h3]

/-- Counterexample to the unrounded step-horizon formula on `example1Digraph` (`Fin 4`) and
`example1InitialState` with target probability $p_0 = 2^{-90} \in (0, 1)$ and $k_0 = 1$: the
unrounded displayed lower bound holds at $k_0 = 1$, yet permanent oscillation-free quantized
average consensus from $k_0 = 1$ onward has measure `0 < ENNReal.ofReal p₀`. -/
theorem errata_remark3_horizon_counterexample :
    let p₀ : ℝ := (2 : ℝ) ^ (-90 : ℤ)
    let k₀ : ℕ := 1
    (0 < p₀ ∧ p₀ < 1) ∧
      ((initialError example1InitialState + Fintype.card (Fin 4) : ℕ) : ℝ) *
        (Real.logb 2 (targetEpsilon example1InitialState p₀) /
          Real.logb 2
            (1 -
              ((1 + (example1Digraph.maxOutDegree : ℝ))⁻¹) ^
                (Fintype.card (Fin 4) - 1))) *
        ((Fintype.card (Fin 4) - 1 : ℕ) : ℝ) ≤ (k₀ : ℝ) ∧
        staticTrajectoryMeasure example1Digraph example1Digraph_isLoopless
          {ξ : ℕ → StepTable (Fin 4) |
            ReachesQuantizedAverageConsensusFrom example1InitialState
              (fun k j ↦ (runTrajectory finFourOrd example1InitialState ξ k).stateQ j) k₀} = 0 ∧
          0 < ENNReal.ofReal p₀ := by
  dsimp only
  set p₀ : ℝ := (2 : ℝ) ^ (-90 : ℤ)
  have hp₀ : 0 < p₀ := by positivity
  have hp₁ : p₀ < 1 := by
    dsimp [p₀]
    norm_num
  refine ⟨⟨hp₀, hp₁⟩, ?_, ?_, ENNReal.ofReal_pos.mpr hp₀⟩
  · have hlog_p₀ : Real.logb 2 p₀ = -90 := by
      have hp₀_rpow : p₀ = (2 : ℝ) ^ (-90 : ℝ) := by simp [p₀]
      rw [hp₀_rpow, Real.logb_rpow (by norm_num) (by norm_num)]
    have htarget : targetEpsilon example1InitialState p₀ = 1023 / 1024 := by
      rw [targetEpsilon_def, example1_initialError, Fintype.card_fin, hlog_p₀]
      have hexp : (-90 : ℝ) / ((5 : ℕ) + (4 : ℕ) : ℝ) = ((-10 : ℤ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_intCast]
      norm_num
    have hbase :
        1 -
            ((1 + (example1Digraph.maxOutDegree : ℝ))⁻¹) ^ (Fintype.card (Fin 4) - 1) =
          26 / 27 := by
      rw [example1Digraph_maxOutDegree, Fintype.card_fin]
      norm_num
    rw [htarget, hbase, example1_initialError, Fintype.card_fin]
    have hpow_gt : (26 / 27 : ℝ) < (1023 / 1024 : ℝ) ^ (27 : ℕ) := by
      have hbern :=
        one_sub_mul_le_pow_of_le_one (x := (1 / 1024 : ℝ)) (by norm_num) 27
      have hsub : (1 : ℝ) - 1 / 1024 = 1023 / 1024 := by norm_num
      rw [hsub] at hbern
      linarith
    have hlog_lt :
        Real.logb 2 (26 / 27 : ℝ) < 27 * Real.logb 2 (1023 / 1024 : ℝ) := by
      have hlt_pow :
          Real.logb 2 (26 / 27 : ℝ) < Real.logb 2 ((1023 / 1024 : ℝ) ^ (27 : ℕ)) :=
        Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)
          (Set.mem_Ioi.mpr (by norm_num)) (Set.mem_Ioi.mpr (by positivity)) hpow_gt
      have hpow_rpow : ((1023 / 1024 : ℝ) ^ (27 : ℕ)) = (1023 / 1024 : ℝ) ^ (27 : ℝ) := by
        simp
      rw [hpow_rpow, Real.logb_rpow_eq_mul_logb_of_pos (by positivity)] at hlt_pow
      exact hlt_pow
    have hden_neg : Real.logb 2 (26 / 27 : ℝ) < 0 :=
      Real.logb_neg (by norm_num) (by norm_num) (by norm_num)
    have hdiv_lt :
        (27 * Real.logb 2 (1023 / 1024 : ℝ)) / Real.logb 2 (26 / 27 : ℝ) < 1 :=
      (div_lt_one_of_neg hden_neg).mpr hlog_lt
    have hring :
        (((5 + 4 : ℕ) : ℝ) *
            (Real.logb 2 (1023 / 1024 : ℝ) / Real.logb 2 (26 / 27 : ℝ)) *
            ((4 - 1 : ℕ) : ℝ)) =
          (27 * Real.logb 2 (1023 / 1024 : ℝ)) / Real.logb 2 (26 / 27 : ℝ) := by
      push_cast; ring
    rw [hring]
    linarith
  · let P : AlgState (Fin 4) → Prop := fun s ↦ s.stateQ 3 = 4 ∨ s.stateQ 3 = 5
    have hsub :
        {ξ : ℕ → StepTable (Fin 4) |
          ReachesQuantizedAverageConsensusFrom example1InitialState
            (fun k j ↦ (runTrajectory finFourOrd example1InitialState ξ k).stateQ j) 1} ⊆
          {ξ : ℕ → StepTable (Fin 4) |
            P (runTrajectory finFourOrd example1InitialState ξ 1)} := by
      intro ξ hξ
      have h3 := hξ 3
      rw [example1_floorAverage, example1_ceilAverage] at h3
      exact h3.imp (fun h ↦ h 1 le_rfl) (fun h ↦ h 1 le_rfl)
    refine measure_mono_null hsub ?_
    classical
    rw [staticTrajectoryMeasure_def, trajectoryMeasure_runTrajectory_eq_ofReal_sum]
    have hsum_zero :
        (∑ η : Fin 1 → StepTable (Fin 4),
          if P (runFinSteps finFourOrd (initState example1InitialState) 1 η) then
            finStepsProb (fun _ ↦ example1Digraph) 0 1 η
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun η _ ↦ ?_
      have hprob_eq :
          finStepsProb (fun _ ↦ example1Digraph) 0 1 η =
            stepTableProb example1Digraph (η 0) := by
        rw [finStepsProb_succ, finStepsProb_zero, one_mul]
        rfl
      rw [hprob_eq]
      rcases eq_or_lt_of_le (stepTableProb_nonneg example1Digraph (η 0)) with h0 | hpos
      · rw [← h0, ite_self]
      · have hstep_eq :
            runFinSteps finFourOrd (initState example1InitialState) 1 η =
              (initState example1InitialState).stepState finFourOrd
                (fun l ↦ η 0 l l) := by
          rw [runFinSteps_succ, runFinSteps_zero]
          rfl
        have hq2 :
            (runFinSteps finFourOrd (initState example1InitialState) 1 η).stateQ 3 = 2 := by
          rw [hstep_eq]
          exact example1_step1_stateQ_node3_eq_two (fun l ↦ η 0 l l)
            (fun l ↦ eq_or_adj_of_stepTableProb_pos hpos l l)
        have hnotP : ¬ P (runFinSteps finFourOrd (initState example1InitialState) 1 η) := by
          dsimp [P]
          rw [hq2]
          omega
        exact ite_eq_right_iff.mpr fun hP ↦ (hnotP hP).elim
    rw [hsum_zero, ENNReal.ofReal_zero]

/-! ### 4. Concrete Non-Vacuity Instantiation on the 4-Node Digraph -/

/-- Concrete instantiation of static probabilistic quantized average consensus on the 4-node
loopless strongly connected digraph `example1Digraph` with initial state
`example1InitialState = ![5, 3, 7, 2]` and `ε = 1 / 10`: there exists `k₀ : ℕ` from which every
node stabilizes permanently to `4` or `5` with probability at least `(9 / 10) ^ 9`. -/
theorem example1_theorem1_nonvacuous :
    ∃ k₀ : ℕ,
      ENNReal.ofReal ((9 / 10 : ℝ) ^ 9) ≤
        staticTrajectoryMeasure example1Digraph example1Digraph_isLoopless
          {ξ : ℕ → StepTable (Fin 4) |
            ReachesQuantizedAverageConsensusFrom example1InitialState
              (fun k j ↦ (runTrajectory finFourOrd example1InitialState ξ k).stateQ j) k₀} := by
  obtain ⟨k₀, hk₀⟩ :=
    theorem1_static_quantized_average_consensus finFourOrd example1Digraph_isLoopless
      example1Digraph_isStronglyConnected example1InitialState
      (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1)
  refine ⟨k₀, ?_⟩
  rw [example1_initialError, Fintype.card_fin] at hk₀
  have hnum : ((1 - (1 / 10 : ℝ)) ^ (5 + 4)) = (9 / 10 : ℝ) ^ 9 := by norm_num
  rwa [hnum] at hk₀

end HorizonAndCounterexamples

end Papers.arxiv_2103_05172
