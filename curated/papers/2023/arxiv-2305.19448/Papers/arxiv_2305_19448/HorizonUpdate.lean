module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zawadi Mdoe, Dinesh Krishnamoorthy,
   Johannes Jäschke, "Stability Properties of the Adaptive Horizon Multi-Stage MPC",
   arXiv:2305.19448, https://arxiv.org/abs/2305.19448, DOI:
   https://doi.org/10.1016/j.jprocont.2023.103002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19448.KKTSensitivity
public import Papers.arxiv_2305_19448.VariableTransformation

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Sensitivity-Based Adaptive Horizon Update Algorithm and Joint Non-Vacuity Witness

Formalization of the admissible and feasible prediction-horizon sets, the one-step-ahead successor
state set $\mathcal{X}_{k+1}$, the scenario and worst-case terminal-reaching stage operators, the
sensitivity-based horizon update law, horizon-update admissibility and feasibility predicates, and a
concrete `Fin 2` witness jointly instantiating parametric KKT sensitivity, exact linear sensitivity
prediction, horizon shortening, and multi-stage MPC feasibility from Section 4.5 of Zawadi Mdoe,
Dinesh Krishnamoorthy, and Johannes Jäschke, *Stability Properties of the Adaptive Horizon
Multi-Stage MPC* (`arXiv:2305.19448v1`, `manuscript.tex`), proved
under standard Lean axioms.

## Main declarations

- **Admissible and feasible horizon sets**: `admissibleHorizons`, `feasibleHorizons`,
  `IsAdmissibleHorizonUpdate`, `IsFeasibleHorizonUpdate`,
  `IsFeasibleHorizonUpdate.isAdmissibleHorizonUpdate`.
- **Sensitivity-based horizon update operators**: `oneStepSuccessorSet`, `stageReachingTerminal`,
  `scenarioPredictedStage`, `worstCasePredictedStage`, `sensitivityHorizonUpdate`,
  `sensitivityHorizonUpdate_mem_admissibleHorizons`,
  `exists_mem_terminal_le_sensitivityHorizonUpdate`,
  `isAdmissibleHorizonUpdate_sensitivityHorizonUpdate`, `sensitivityPredictedStates`,
  `algorithm1HorizonUpdate`, `algorithm1HorizonUpdate_mem_admissibleHorizons`,
  `isAdmissibleHorizonUpdate_algorithm1HorizonUpdate`.
- **Concrete `Fin 2` joint witness**:
  `exists_parametric_kkt_sensitivity_and_horizon_witness_fin2`.

## Source correspondence

- `manuscript.tex` (`arXiv:2305.19448v1`):
  - Section 4.5 (`\label{sec:horizonupdatealg}`, lines 636–677):
    `oneStepSuccessorSet` ($\mathcal{X}_{k+1}$, line 660), `stageReachingTerminal` ($N_T^c$, line
    666), `scenarioPredictedStage` ($N_T(x_{k+1}^r)$, lines 665–670), `worstCasePredictedStage`
    ($N_T$, line 672), `sensitivityHorizonUpdate` ($N_{k+1} = \min(N_{\max}, N_T + N_{\min})$, line
    673), `sensitivityPredictedStates`, `algorithm1HorizonUpdate`,
    `exists_mem_terminal_le_sensitivityHorizonUpdate`.
  - Section 4.5 (`\label{def:horizonupdate}`, lines 686–691): `admissibleHorizons` ($\mathcal{N}$),
    `feasibleHorizons` ($\mathcal{N}_k$), `IsAdmissibleHorizonUpdate`, `IsFeasibleHorizonUpdate`,
    `isAdmissibleHorizonUpdate_sensitivityHorizonUpdate`.

## Formalization Notes

- **Algorithm 1 Step 1 vs. Theorem 4 / Definition 6 (`manuscript.tex` lines 637, 656)**:
  Step 1 prints $N_{\min} > N_R$, which conflicts with $N_R = N_k \ge N_{\min}$ in Theorem 4
  (line 792) and Definition 6 (line 688). Further, Step 7's linear Taylor predictor (15) does not
  guarantee nonlinear recursive feasibility (counterexample in `Algorithm1Counterexample`).
-/

public section

open Filter Set
open scoped Topology BigOperators ContDiff Matrix

namespace Papers.arxiv_2305_19448

/-! ## Section 4.5: Horizon Sets, Successor States, and Sensitivity Horizon Update -/

section HorizonUpdate

variable {C Q : Type*} {nx nu nd : ℕ}

/-- Universal set $\mathcal{N} = \{N \in \mathbb{N} \mid N_{\min} \le N \le N_{\max}\}$ of
admissible prediction horizon lengths. -/
def admissibleHorizons (Nmin Nmax : ℕ) : Set ℕ := Set.Icc Nmin Nmax

/-- Unfolding identity for `admissibleHorizons`. -/
theorem admissibleHorizons_def (Nmin Nmax : ℕ) :
    admissibleHorizons Nmin Nmax = Set.Icc Nmin Nmax := by rfl

/-- Membership characterization for `admissibleHorizons`. -/
@[simp, grind =] lemma mem_admissibleHorizons_iff (Nmin Nmax N : ℕ) :
    N ∈ admissibleHorizons Nmin Nmax ↔ Nmin ≤ N ∧ N ≤ Nmax := by rfl

/-- Nonemptiness characterization of `admissibleHorizons`. -/
theorem admissibleHorizons_nonempty_iff (Nmin Nmax : ℕ) :
    (admissibleHorizons Nmin Nmax).Nonempty ↔ Nmin ≤ Nmax := Set.nonempty_Icc

/-- Subset $\mathcal{N}_k \subseteq \mathcal{N}$ of admissible prediction horizons `N` for which
`P.withHorizon N` admits a feasible multi-stage trajectory from state `x`. -/
def feasibleHorizons (P : MultiStageMPCProblem C Q nx nu nd) (Nmin Nmax : ℕ)
    (x : EuclideanSpace ℝ (Fin nx)) : Set ℕ :=
  {N ∈ admissibleHorizons Nmin Nmax | ∃ z ν, IsMultiStageFeasible (P.withHorizon N) x z ν}

/-- Unfolding identity for `feasibleHorizons`. -/
theorem feasibleHorizons_def (P : MultiStageMPCProblem C Q nx nu nd) (Nmin Nmax : ℕ)
    (x : EuclideanSpace ℝ (Fin nx)) : feasibleHorizons P Nmin Nmax x =
      {N ∈ admissibleHorizons Nmin Nmax |
        ∃ z ν, IsMultiStageFeasible (P.withHorizon N) x z ν} := by rfl

/-- Membership characterization for `feasibleHorizons`. -/
@[simp, grind =] lemma mem_feasibleHorizons_iff (P : MultiStageMPCProblem C Q nx nu nd)
    (Nmin Nmax : ℕ) (x : EuclideanSpace ℝ (Fin nx)) (N : ℕ) :
    N ∈ feasibleHorizons P Nmin Nmax x ↔ N ∈ admissibleHorizons Nmin Nmax ∧
      ∃ z ν, IsMultiStageFeasible (P.withHorizon N) x z ν := by rfl

/-- Every feasible horizon length belongs to `admissibleHorizons`. -/
theorem feasibleHorizons_subset_admissibleHorizons (P : MultiStageMPCProblem C Q nx nu nd)
    (Nmin Nmax : ℕ) (x : EuclideanSpace ℝ (Fin nx)) :
    feasibleHorizons P Nmin Nmax x ⊆ admissibleHorizons Nmin Nmax := fun _ h ↦ h.1

/-- Set $\mathcal{X}_{k+1} = \{f(x_k, u_k, d^r) \mid r \in \mathbb{Q}\}$ of one-step-ahead
successor states generated across all discrete disturbance realizations `dParam r`. -/
def oneStepSuccessorSet (plant : UncertainPlant nx nu nd)
    (dParam : Q → EuclideanSpace ℝ (Fin nd)) (x_k : EuclideanSpace ℝ (Fin nx))
    (u_k : EuclideanSpace ℝ (Fin nu)) : Set (EuclideanSpace ℝ (Fin nx)) :=
  Set.range fun r ↦ plant.dynamics x_k u_k (dParam r)

/-- Unfolding identity for `oneStepSuccessorSet`. -/
theorem oneStepSuccessorSet_def (plant : UncertainPlant nx nu nd)
    (dParam : Q → EuclideanSpace ℝ (Fin nd)) (x_k : EuclideanSpace ℝ (Fin nx))
    (u_k : EuclideanSpace ℝ (Fin nu)) :
    oneStepSuccessorSet plant dParam x_k u_k =
      Set.range (fun r ↦ plant.dynamics x_k u_k (dParam r)) := by rfl

/-- Membership characterization for `oneStepSuccessorSet`. -/
@[simp, grind =] lemma mem_oneStepSuccessorSet_iff (plant : UncertainPlant nx nu nd)
    (dParam : Q → EuclideanSpace ℝ (Fin nd)) (x_k : EuclideanSpace ℝ (Fin nx))
    (u_k : EuclideanSpace ℝ (Fin nu)) (x : EuclideanSpace ℝ (Fin nx)) :
    x ∈ oneStepSuccessorSet plant dParam x_k u_k ↔
      ∃ r, plant.dynamics x_k u_k (dParam r) = x := by rfl

/-- The successor state under realization `r` belongs to `oneStepSuccessorSet`. -/
theorem dynamics_mem_oneStepSuccessorSet (plant : UncertainPlant nx nu nd)
    (dParam : Q → EuclideanSpace ℝ (Fin nd)) (x_k : EuclideanSpace ℝ (Fin nx))
    (u_k : EuclideanSpace ℝ (Fin nu)) (r : Q) :
    plant.dynamics x_k u_k (dParam r) ∈ oneStepSuccessorSet plant dParam x_k u_k := ⟨r, rfl⟩

/-- Nonemptiness of `oneStepSuccessorSet` whenever the realization index type `Q` is nonempty. -/
theorem oneStepSuccessorSet_nonempty [Nonempty Q] (plant : UncertainPlant nx nu nd)
    (dParam : Q → EuclideanSpace ℝ (Fin nd)) (x_k : EuclideanSpace ℝ (Fin nx))
    (u_k : EuclideanSpace ℝ (Fin nu)) :
    (oneStepSuccessorSet plant dParam x_k u_k).Nonempty := Set.range_nonempty _

section StageReaching

variable (Xf : Set (EuclideanSpace ℝ (Fin nx))) (N_k : ℕ)
  (zPred : ℕ → EuclideanSpace ℝ (Fin nx))

/-- Earliest stage $N_T^c \le N_k$ at which a predicted state trajectory `zPred` enters terminal
region `Xf`, defaulting to `N_k` when no stage up to `N_k` lies in `Xf`. -/
noncomputable def stageReachingTerminal : ℕ :=
  @dite _ (∃ i ≤ N_k, zPred i ∈ Xf) (Classical.propDecidable _)
    (fun h ↦ @Nat.find (fun i ↦ i ≤ N_k ∧ zPred i ∈ Xf) (Classical.decPred _) h) (fun _ ↦ N_k)

/-- Unfolding identity for `stageReachingTerminal`. -/
theorem stageReachingTerminal_def : stageReachingTerminal Xf N_k zPred =
    @dite _ (∃ i ≤ N_k, zPred i ∈ Xf) (Classical.propDecidable _)
      (fun h ↦ @Nat.find (fun i ↦ i ≤ N_k ∧ zPred i ∈ Xf) (Classical.decPred _) h)
      (fun _ ↦ N_k) := by rfl

/-- Upper bound `stageReachingTerminal Xf N_k zPred ≤ N_k`. -/
theorem stageReachingTerminal_le : stageReachingTerminal Xf N_k zPred ≤ N_k := by
  rw [stageReachingTerminal_def]; by_cases h : ∃ i ≤ N_k, zPred i ∈ Xf
  · rw [dite_eq_left h]; exact (@Nat.find_spec _ (Classical.decPred _) h).1
  · rw [dite_eq_right h]

/-- Terminal-set membership at `stageReachingTerminal` whenever `zPred` enters `Xf` by stage
`N_k`. -/
theorem stageReachingTerminal_mem {Xf : Set (EuclideanSpace ℝ (Fin nx))} {N_k : ℕ}
    {zPred : ℕ → EuclideanSpace ℝ (Fin nx)} (hex : ∃ i ≤ N_k, zPred i ∈ Xf) :
    zPred (stageReachingTerminal Xf N_k zPred) ∈ Xf := by
  rw [stageReachingTerminal_def, dite_eq_left hex]
  exact (@Nat.find_spec _ (Classical.decPred _) hex).2

/-- Terminal-set membership at `stageReachingTerminal` when the terminal state `zPred N_k` lies in
`Xf`. -/
theorem stageReachingTerminal_mem_of_end {Xf : Set (EuclideanSpace ℝ (Fin nx))} {N_k : ℕ}
    {zPred : ℕ → EuclideanSpace ℝ (Fin nx)} (hend : zPred N_k ∈ Xf) :
    zPred (stageReachingTerminal Xf N_k zPred) ∈ Xf := stageReachingTerminal_mem ⟨N_k, le_rfl, hend⟩

/-- Minimality of `stageReachingTerminal` among all stages `i ≤ N_k` with `zPred i ∈ Xf`. -/
theorem stageReachingTerminal_le_of_mem {Xf : Set (EuclideanSpace ℝ (Fin nx))} {N_k i : ℕ}
    {zPred : ℕ → EuclideanSpace ℝ (Fin nx)} (hi : i ≤ N_k) (hmem : zPred i ∈ Xf) :
    stageReachingTerminal Xf N_k zPred ≤ i := by
  have hex : ∃ j ≤ N_k, zPred j ∈ Xf := ⟨i, hi, hmem⟩
  rw [stageReachingTerminal_def, dite_eq_left hex]
  exact @Nat.find_min' _ (Classical.decPred _) hex i ⟨hi, hmem⟩

/-- Every stage strictly preceding `stageReachingTerminal` lies outside `Xf` when `Xf` is reached by
`N_k`. -/
theorem stageReachingTerminal_not_mem_of_lt {Xf : Set (EuclideanSpace ℝ (Fin nx))} {N_k i : ℕ}
    {zPred : ℕ → EuclideanSpace ℝ (Fin nx)} (hi : i < stageReachingTerminal Xf N_k zPred)
    (hex : ∃ j ≤ N_k, zPred j ∈ Xf) : zPred i ∉ Xf := by
  rw [stageReachingTerminal_def, dite_eq_left hex] at hi
  exact fun hmem ↦ @Nat.find_min _ (Classical.decPred _) hex i hi
    ⟨hi.le.trans (@Nat.find_spec _ (Classical.decPred _) hex).1, hmem⟩

/-- Fallback value `stageReachingTerminal Xf N_k zPred = N_k` when `zPred` does not enter `Xf` by
stage `N_k`. -/
theorem stageReachingTerminal_eq_of_not_exists {Xf : Set (EuclideanSpace ℝ (Fin nx))} {N_k : ℕ}
    {zPred : ℕ → EuclideanSpace ℝ (Fin nx)} (hnot : ¬ ∃ i ≤ N_k, zPred i ∈ Xf) :
    stageReachingTerminal Xf N_k zPred = N_k := by
  rw [stageReachingTerminal_def, dite_eq_right hnot]

end StageReaching

section ScenarioStage

variable [Fintype C] [Nonempty C] (r : C → Q) (Xf : Q → Set (EuclideanSpace ℝ (Fin nx)))
  (N_k Nmax : ℕ) (zPred : C → ℕ → EuclideanSpace ℝ (Fin nx))

/-- Scenario-wise predicted reaching stage $N_T(x_{k+1}^r)$: equals $\max_{c \in \mathbb{C}} N_T^c$
when every scenario terminal state `zPred c N_k` lies in `Xf (r c)`, and `Nmax` otherwise. -/
noncomputable def scenarioPredictedStage : ℕ :=
  @dite _ (∀ c : C, zPred c N_k ∈ Xf (r c)) (Classical.propDecidable _)
    (fun _ ↦ Finset.univ.sup' Finset.univ_nonempty
      fun c ↦ stageReachingTerminal (Xf (r c)) N_k (zPred c)) (fun _ ↦ Nmax)

/-- Unfolding identity for `scenarioPredictedStage`. -/
theorem scenarioPredictedStage_def : scenarioPredictedStage r Xf N_k Nmax zPred =
    @dite _ (∀ c : C, zPred c N_k ∈ Xf (r c)) (Classical.propDecidable _)
      (fun _ ↦ Finset.univ.sup' Finset.univ_nonempty
        fun c ↦ stageReachingTerminal (Xf (r c)) N_k (zPred c)) (fun _ ↦ Nmax) := by rfl

/-- Reduction of `scenarioPredictedStage` to the scenario supremum when all terminal states reach
their terminal regions. -/
theorem scenarioPredictedStage_eq_sup'_of_forall_mem (hmem : ∀ c : C, zPred c N_k ∈ Xf (r c)) :
    scenarioPredictedStage r Xf N_k Nmax zPred = Finset.univ.sup' Finset.univ_nonempty
      fun c ↦ stageReachingTerminal (Xf (r c)) N_k (zPred c) := by
  rw [scenarioPredictedStage_def, dite_eq_left hmem]

/-- Fallback `scenarioPredictedStage = Nmax` when some scenario terminal state fails to lie in its
terminal region. -/
theorem scenarioPredictedStage_eq_of_not_forall_mem (hnot : ¬ ∀ c : C, zPred c N_k ∈ Xf (r c)) :
    scenarioPredictedStage r Xf N_k Nmax zPred = Nmax := by
  rw [scenarioPredictedStage_def, dite_eq_right hnot]

/-- Each scenario's `stageReachingTerminal` is bounded above by `scenarioPredictedStage` when all
terminal states reach their terminal regions. -/
theorem stageReachingTerminal_le_scenarioPredictedStage (hmem : ∀ c : C, zPred c N_k ∈ Xf (r c))
    (c : C) : stageReachingTerminal (Xf (r c)) N_k (zPred c) ≤
      scenarioPredictedStage r Xf N_k Nmax zPred := by
  rw [scenarioPredictedStage_eq_sup'_of_forall_mem r Xf N_k Nmax zPred hmem]
  exact Finset.le_sup' (fun c' ↦ stageReachingTerminal (Xf (r c')) N_k (zPred c'))
    (Finset.mem_univ c)

/-- Upper bound `scenarioPredictedStage ≤ M` whenever every scenario reaches its terminal region at
stage `N_k` and also at some stage `i ≤ M`. -/
theorem scenarioPredictedStage_le_of_forall_mem {N_k Nmax M : ℕ}
    (zPred : C → ℕ → EuclideanSpace ℝ (Fin nx)) (hmem : ∀ c : C, zPred c N_k ∈ Xf (r c))
    (hreach : ∀ c : C, ∃ i ≤ M, zPred c i ∈ Xf (r c)) :
    scenarioPredictedStage r Xf N_k Nmax zPred ≤ M := by
  rw [scenarioPredictedStage_eq_sup'_of_forall_mem r Xf N_k Nmax zPred hmem]
  refine Finset.sup'_le _ _ fun c _ ↦ ?_; obtain ⟨i, hiM, himem⟩ := hreach c
  by_cases hiN : i ≤ N_k
  · exact (stageReachingTerminal_le_of_mem hiN himem).trans hiM
  · exact (stageReachingTerminal_le (Xf (r c)) N_k (zPred c)).trans (by omega)

/-- Upper bound `scenarioPredictedStage ≤ Nmax` whenever `N_k ≤ Nmax`. -/
theorem scenarioPredictedStage_le {N_k Nmax : ℕ} (zPred : C → ℕ → EuclideanSpace ℝ (Fin nx))
    (hN : N_k ≤ Nmax) : scenarioPredictedStage r Xf N_k Nmax zPred ≤ Nmax := by
  by_cases hmem : ∀ c : C, zPred c N_k ∈ Xf (r c)
  · rw [scenarioPredictedStage_eq_sup'_of_forall_mem r Xf N_k Nmax zPred hmem]
    exact Finset.sup'_le _ _ fun c _ ↦ (stageReachingTerminal_le _ _ _).trans hN
  · rw [scenarioPredictedStage_eq_of_not_forall_mem r Xf N_k Nmax zPred hmem]

end ScenarioStage

section SensUpdate

variable [Fintype C] [Nonempty C] [Fintype Q] [Nonempty Q] (r : C → Q)
  (Xf : Q → Set (EuclideanSpace ℝ (Fin nx))) (N_k Nmin Nmax : ℕ)
  (zPredNext : Q → C → ℕ → EuclideanSpace ℝ (Fin nx))

/-- Worst-case predicted terminal-reaching stage $N_T = \max_{q \in \mathbb{Q}} N_T(x_{k+1}^q)$
across all one-step-ahead disturbance realizations. -/
noncomputable def worstCasePredictedStage : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty
    fun q : Q ↦ scenarioPredictedStage r Xf N_k Nmax (zPredNext q)

/-- Unfolding identity for `worstCasePredictedStage`. -/
theorem worstCasePredictedStage_def :
    worstCasePredictedStage r Xf N_k Nmax zPredNext =
      Finset.univ.sup' Finset.univ_nonempty
        fun q : Q ↦ scenarioPredictedStage r Xf N_k Nmax (zPredNext q) := by rfl

/-- Each realization's `scenarioPredictedStage` is bounded above by `worstCasePredictedStage`. -/
theorem scenarioPredictedStage_le_worstCasePredictedStage (q : Q) :
    scenarioPredictedStage r Xf N_k Nmax (zPredNext q) ≤
      worstCasePredictedStage r Xf N_k Nmax zPredNext :=
  Finset.le_sup' (fun q' : Q ↦ scenarioPredictedStage r Xf N_k Nmax (zPredNext q'))
    (Finset.mem_univ q)

/-- Every scenario's `stageReachingTerminal` under realization `q` is bounded above by
`worstCasePredictedStage` when all scenario terminal states reach `Xf`. -/
theorem stageReachingTerminal_le_worstCasePredictedStage
    (hmem : ∀ q : Q, ∀ c : C, zPredNext q c N_k ∈ Xf (r c)) (q : Q) (c : C) :
    stageReachingTerminal (Xf (r c)) N_k (zPredNext q c) ≤
      worstCasePredictedStage r Xf N_k Nmax zPredNext :=
  (stageReachingTerminal_le_scenarioPredictedStage r Xf N_k Nmax (zPredNext q) (hmem q) c).trans
    (scenarioPredictedStage_le_worstCasePredictedStage r Xf N_k Nmax zPredNext q)

/-- Upper bound `worstCasePredictedStage ≤ M` when all scenarios reach their terminal sets at `N_k`
and by stage `M`. -/
theorem worstCasePredictedStage_le_of_forall_mem {N_k Nmax M : ℕ}
    {zPredNext : Q → C → ℕ → EuclideanSpace ℝ (Fin nx)}
    (hmem : ∀ q : Q, ∀ c : C, zPredNext q c N_k ∈ Xf (r c))
    (hreach : ∀ q : Q, ∀ c : C, ∃ i ≤ M, zPredNext q c i ∈ Xf (r c)) :
    worstCasePredictedStage r Xf N_k Nmax zPredNext ≤ M :=
  Finset.sup'_le _ _ fun q _ ↦
    scenarioPredictedStage_le_of_forall_mem r Xf (zPredNext q) (hmem q) (hreach q)

/-- Upper bound `worstCasePredictedStage ≤ Nmax` whenever `N_k ≤ Nmax`. -/
theorem worstCasePredictedStage_le {N_k Nmax : ℕ}
    (zPredNext : Q → C → ℕ → EuclideanSpace ℝ (Fin nx)) (hN : N_k ≤ Nmax) :
    worstCasePredictedStage r Xf N_k Nmax zPredNext ≤ Nmax :=
  Finset.sup'_le _ _ fun q _ ↦ scenarioPredictedStage_le r Xf (zPredNext q) hN

/-- Sensitivity-based adaptive horizon update
$N_{k+1} = \min(N_{\max}, N_T + N_{\min})$ with $N_T = \mathrm{worstCasePredictedStage}$. -/
noncomputable def sensitivityHorizonUpdate : ℕ :=
  min Nmax (worstCasePredictedStage r Xf N_k Nmax zPredNext + Nmin)

/-- Unfolding identity for `sensitivityHorizonUpdate`. -/
theorem sensitivityHorizonUpdate_def :
    sensitivityHorizonUpdate r Xf N_k Nmin Nmax zPredNext =
      min Nmax (worstCasePredictedStage r Xf N_k Nmax zPredNext + Nmin) := by rfl

/-- Explicit `Finset.sup'` expansion of `sensitivityHorizonUpdate`. -/
theorem sensitivityHorizonUpdate_eq_min_sup' :
    sensitivityHorizonUpdate r Xf N_k Nmin Nmax zPredNext = min Nmax
      ((Finset.univ.sup' Finset.univ_nonempty
        fun q : Q ↦ scenarioPredictedStage r Xf N_k Nmax (zPredNext q)) + Nmin) := by
  rw [sensitivityHorizonUpdate_def, worstCasePredictedStage_def]

/-- Upper bound `sensitivityHorizonUpdate ≤ Nmax`. -/
theorem sensitivityHorizonUpdate_le_Nmax :
    sensitivityHorizonUpdate r Xf N_k Nmin Nmax zPredNext ≤ Nmax := min_le_left _ _

/-- Lower bound `Nmin ≤ sensitivityHorizonUpdate` whenever `Nmin ≤ Nmax`. -/
theorem Nmin_le_sensitivityHorizonUpdate {N_k Nmin Nmax : ℕ}
    {zPredNext : Q → C → ℕ → EuclideanSpace ℝ (Fin nx)} (hmin : Nmin ≤ Nmax) :
    Nmin ≤ sensitivityHorizonUpdate r Xf N_k Nmin Nmax zPredNext :=
  le_min hmin (Nat.le_add_left _ _)

/-- Whenever `Nmin ≤ Nmax`, `sensitivityHorizonUpdate` lies in `admissibleHorizons Nmin Nmax`. -/
theorem sensitivityHorizonUpdate_mem_admissibleHorizons {N_k Nmin Nmax : ℕ}
    {zPredNext : Q → C → ℕ → EuclideanSpace ℝ (Fin nx)} (hmin : Nmin ≤ Nmax) :
    sensitivityHorizonUpdate r Xf N_k Nmin Nmax zPredNext ∈ admissibleHorizons Nmin Nmax :=
  ⟨Nmin_le_sensitivityHorizonUpdate r Xf hmin,
    sensitivityHorizonUpdate_le_Nmax r Xf N_k Nmin Nmax zPredNext⟩

/-- Fallback `sensitivityHorizonUpdate = Nmax` whenever at least one predicted realization fails the
terminal constraint at `N_k`. -/
theorem sensitivityHorizonUpdate_eq_Nmax_of_not_mem
    (hfail : ∃ q : Q, ¬ ∀ c : C, zPredNext q c N_k ∈ Xf (r c)) :
    sensitivityHorizonUpdate r Xf N_k Nmin Nmax zPredNext = Nmax := by
  obtain ⟨q, hq⟩ := hfail; rw [sensitivityHorizonUpdate_eq_min_sup']
  have hge : Nmax ≤ Finset.univ.sup' Finset.univ_nonempty
      fun q' : Q ↦ scenarioPredictedStage r Xf N_k Nmax (zPredNext q') :=
    calc Nmax = scenarioPredictedStage r Xf N_k Nmax (zPredNext q) :=
          (scenarioPredictedStage_eq_of_not_forall_mem r Xf N_k Nmax (zPredNext q) hq).symm
      _ ≤ _ := Finset.le_sup' (fun q' ↦ scenarioPredictedStage r Xf N_k Nmax (zPredNext q'))
            (Finset.mem_univ q)
  exact min_eq_left (hge.trans (Nat.le_add_right _ _))

/-- Horizon reduction bound `sensitivityHorizonUpdate ≤ min Nmax (M + Nmin)` when all predicted
scenarios reach their terminal sets at `N_k` and by stage `M`. -/
theorem sensitivityHorizonUpdate_le_add_of_le {N_k Nmin Nmax M : ℕ}
    {zPredNext : Q → C → ℕ → EuclideanSpace ℝ (Fin nx)}
    (hmem : ∀ q : Q, ∀ c : C, zPredNext q c N_k ∈ Xf (r c))
    (hreach : ∀ q : Q, ∀ c : C, ∃ i ≤ M, zPredNext q c i ∈ Xf (r c)) :
    sensitivityHorizonUpdate r Xf N_k Nmin Nmax zPredNext ≤ min Nmax (M + Nmin) := by
  rw [sensitivityHorizonUpdate_def]
  exact min_le_min le_rfl
    (Nat.add_le_add_right (worstCasePredictedStage_le_of_forall_mem r Xf hmem hreach) Nmin)

/-- Terminal-reachability guarantee for `sensitivityHorizonUpdate`: if `N_k ≤ Nmax` and every
predicted trajectory reaches `Xf (r c)` at stage `N_k`, then for every realization `q` and scenario
`c` there exists a stage `i ≤ sensitivityHorizonUpdate` with `i ≤ N_k` and
`zPredNext q c i ∈ Xf (r c)`. -/
theorem exists_mem_terminal_le_sensitivityHorizonUpdate {N_k Nmin Nmax : ℕ}
    {zPredNext : Q → C → ℕ → EuclideanSpace ℝ (Fin nx)} (hN : N_k ≤ Nmax)
    (hmem : ∀ q : Q, ∀ c : C, zPredNext q c N_k ∈ Xf (r c)) (q : Q) (c : C) :
    ∃ i ≤ sensitivityHorizonUpdate r Xf N_k Nmin Nmax zPredNext,
      i ≤ N_k ∧ zPredNext q c i ∈ Xf (r c) := by
  let i := stageReachingTerminal (Xf (r c)) N_k (zPredNext q c)
  have hi_N : i ≤ N_k := stageReachingTerminal_le (Xf (r c)) N_k (zPredNext q c)
  have hi_wc : i ≤ worstCasePredictedStage r Xf N_k Nmax zPredNext :=
    stageReachingTerminal_le_worstCasePredictedStage r Xf N_k Nmax zPredNext hmem q c
  refine ⟨i, ?_, hi_N, stageReachingTerminal_mem_of_end (hmem q c)⟩
  rw [sensitivityHorizonUpdate_def]
  exact le_min (hi_N.trans hN) (hi_wc.trans (Nat.le_add_right _ _))

end SensUpdate

section UpdateDef

variable (P : MultiStageMPCProblem C Q nx nu nd) (Nmin Nmax : ℕ)
  (H : EuclideanSpace ℝ (Fin nx) → ℕ → EuclideanSpace ℝ (Fin nx) → ℕ)
  (x_k : EuclideanSpace ℝ (Fin nx)) (N_k : ℕ) (x_next : EuclideanSpace ℝ (Fin nx))

/-- Admissibility predicate `H x_k N_k x_next ∈ admissibleHorizons Nmin Nmax` for a horizon update
mapping `H`. -/
def IsAdmissibleHorizonUpdate : Prop := H x_k N_k x_next ∈ admissibleHorizons Nmin Nmax

/-- Unfolding identity for `IsAdmissibleHorizonUpdate`. -/
theorem isAdmissibleHorizonUpdate_def : IsAdmissibleHorizonUpdate Nmin Nmax H x_k N_k x_next =
    (H x_k N_k x_next ∈ admissibleHorizons Nmin Nmax) := by rfl

/-- Characterization of `IsAdmissibleHorizonUpdate`. -/
@[simp, grind =] lemma isAdmissibleHorizonUpdate_iff :
    IsAdmissibleHorizonUpdate Nmin Nmax H x_k N_k x_next ↔
      H x_k N_k x_next ∈ admissibleHorizons Nmin Nmax := by rfl

/-- Feasibility predicate `H x_k N_k x_next ∈ feasibleHorizons P Nmin Nmax x_next` for a horizon
update mapping `H` at successor state `x_next`. -/
def IsFeasibleHorizonUpdate : Prop := H x_k N_k x_next ∈ feasibleHorizons P Nmin Nmax x_next

/-- Unfolding identity for `IsFeasibleHorizonUpdate`. -/
theorem isFeasibleHorizonUpdate_def : IsFeasibleHorizonUpdate P Nmin Nmax H x_k N_k x_next =
    (H x_k N_k x_next ∈ feasibleHorizons P Nmin Nmax x_next) := by rfl

/-- Characterization of `IsFeasibleHorizonUpdate`. -/
@[simp, grind =] lemma isFeasibleHorizonUpdate_iff :
    IsFeasibleHorizonUpdate P Nmin Nmax H x_k N_k x_next ↔
      H x_k N_k x_next ∈ feasibleHorizons P Nmin Nmax x_next := by rfl

end UpdateDef

/-- Every feasible horizon update is admissible. -/
theorem IsFeasibleHorizonUpdate.isAdmissibleHorizonUpdate
    {P : MultiStageMPCProblem C Q nx nu nd} {Nmin Nmax : ℕ}
    {H : EuclideanSpace ℝ (Fin nx) → ℕ → EuclideanSpace ℝ (Fin nx) → ℕ}
    {x_k : EuclideanSpace ℝ (Fin nx)} {N_k : ℕ} {x_next : EuclideanSpace ℝ (Fin nx)}
    (hf : IsFeasibleHorizonUpdate P Nmin Nmax H x_k N_k x_next) :
    IsAdmissibleHorizonUpdate Nmin Nmax H x_k N_k x_next :=
  feasibleHorizons_subset_admissibleHorizons P Nmin Nmax x_next hf

/-- Any horizon-update rule induced by `sensitivityHorizonUpdate` satisfies
`IsAdmissibleHorizonUpdate` whenever `Nmin ≤ Nmax`. -/
theorem isAdmissibleHorizonUpdate_sensitivityHorizonUpdate [Fintype C] [Nonempty C] [Fintype Q]
    [Nonempty Q] (r : C → Q) (Xf : Q → Set (EuclideanSpace ℝ (Fin nx))) {Nmin Nmax : ℕ}
    (hmin : Nmin ≤ Nmax) (zPredMap : EuclideanSpace ℝ (Fin nx) → ℕ →
      EuclideanSpace ℝ (Fin nx) → Q → C → ℕ → EuclideanSpace ℝ (Fin nx))
    (x_k : EuclideanSpace ℝ (Fin nx)) (N_k : ℕ) (x_next : EuclideanSpace ℝ (Fin nx)) :
    IsAdmissibleHorizonUpdate Nmin Nmax
      (fun x N xn ↦ sensitivityHorizonUpdate r Xf N Nmin Nmax (zPredMap x N xn))
      x_k N_k x_next :=
  sensitivityHorizonUpdate_mem_admissibleHorizons r Xf hmin

section Algorithm1Sensitivity

variable {nw np : ℕ}
  (plant : UncertainPlant nx nu nd) (dParam : Q → EuclideanSpace ℝ (Fin nd))
  (r : C → Q) (Xf : Q → Set (EuclideanSpace ℝ (Fin nx)))
  (w₀ : EuclideanSpace ℝ (Fin nw))
  (Dw_p₀ : EuclideanSpace ℝ (Fin np) →L[ℝ] EuclideanSpace ℝ (Fin nw))
  (encodeParam : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np))
  (extractStates : EuclideanSpace ℝ (Fin nw) → C → ℕ → EuclideanSpace ℝ (Fin nx))

/-- One-step-ahead sensitivity-predicted scenario trajectories (Algorithm 1 Steps 5–7,
Equations (14)–(15)) evaluated via `linearSensitivityApprox` at each one-step successor
`plant.dynamics x_k u_k (dParam q)`. -/
noncomputable def sensitivityPredictedStates
    (x_k : EuclideanSpace ℝ (Fin nx)) (u_k : EuclideanSpace ℝ (Fin nu)) (q : Q)
    (c : C) (i : ℕ) : EuclideanSpace ℝ (Fin nx) :=
  extractStates (linearSensitivityApprox w₀ Dw_p₀ (encodeParam x_k)
    (encodeParam (plant.dynamics x_k u_k (dParam q)))) c i

/-- Unfolding identity for `sensitivityPredictedStates`. -/
theorem sensitivityPredictedStates_def (x_k : EuclideanSpace ℝ (Fin nx))
    (u_k : EuclideanSpace ℝ (Fin nu)) (q : Q) (c : C) (i : ℕ) :
    sensitivityPredictedStates plant dParam w₀ Dw_p₀ encodeParam extractStates x_k u_k q c i =
      extractStates (linearSensitivityApprox w₀ Dw_p₀ (encodeParam x_k)
        (encodeParam (plant.dynamics x_k u_k (dParam q)))) c i := by rfl

section Algorithm1Horizon

variable [Fintype C] [Nonempty C] [Fintype Q] [Nonempty Q]

/-- Complete Algorithm 1 horizon update rule wiring
`sensitivityHorizonUpdate` to `linearSensitivityApprox` over `oneStepSuccessorSet`. -/
noncomputable def algorithm1HorizonUpdate (N_k Nmin Nmax : ℕ)
    (x_k : EuclideanSpace ℝ (Fin nx)) (u_k : EuclideanSpace ℝ (Fin nu)) : ℕ :=
  sensitivityHorizonUpdate r Xf N_k Nmin Nmax
    (sensitivityPredictedStates plant dParam w₀ Dw_p₀ encodeParam extractStates x_k u_k)

/-- Unfolding identity for `algorithm1HorizonUpdate`. -/
theorem algorithm1HorizonUpdate_def (N_k Nmin Nmax : ℕ)
    (x_k : EuclideanSpace ℝ (Fin nx)) (u_k : EuclideanSpace ℝ (Fin nu)) :
    algorithm1HorizonUpdate plant dParam r Xf w₀ Dw_p₀ encodeParam extractStates
        N_k Nmin Nmax x_k u_k =
      sensitivityHorizonUpdate r Xf N_k Nmin Nmax
        (sensitivityPredictedStates plant dParam w₀ Dw_p₀ encodeParam extractStates
          x_k u_k) := by rfl

/-- Whenever `Nmin ≤ Nmax`, `algorithm1HorizonUpdate` lies in `admissibleHorizons Nmin Nmax`. -/
theorem algorithm1HorizonUpdate_mem_admissibleHorizons {N_k Nmin Nmax : ℕ} (hmin : Nmin ≤ Nmax)
    (x_k : EuclideanSpace ℝ (Fin nx)) (u_k : EuclideanSpace ℝ (Fin nu)) :
    algorithm1HorizonUpdate plant dParam r Xf w₀ Dw_p₀ encodeParam extractStates
      N_k Nmin Nmax x_k u_k ∈ admissibleHorizons Nmin Nmax :=
  sensitivityHorizonUpdate_mem_admissibleHorizons r Xf hmin

/-- Admissibility of any closed-loop update rule calling `algorithm1HorizonUpdate`. -/
theorem isAdmissibleHorizonUpdate_algorithm1HorizonUpdate {Nmin Nmax : ℕ} (hmin : Nmin ≤ Nmax)
    (uLaw : EuclideanSpace ℝ (Fin nx) → ℕ → EuclideanSpace ℝ (Fin nu))
    (x_k : EuclideanSpace ℝ (Fin nx)) (N_k : ℕ) (x_next : EuclideanSpace ℝ (Fin nx)) :
    IsAdmissibleHorizonUpdate Nmin Nmax
      (fun x N _ ↦ algorithm1HorizonUpdate plant dParam r Xf w₀ Dw_p₀ encodeParam extractStates
        N Nmin Nmax x (uLaw x N))
      x_k N_k x_next :=
  algorithm1HorizonUpdate_mem_admissibleHorizons plant dParam r Xf w₀ Dw_p₀ encodeParam
    extractStates hmin x_k (uLaw x_k N_k)

end Algorithm1Horizon

end Algorithm1Sensitivity

end HorizonUpdate

/-! ## Section 4.5: Joint `Fin 2` Witness for KKT Sensitivity and Horizon Shortening -/

section Witnesses

private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private abbrev R1' := EuclideanSpace ℝ (Fin 1)
private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) i
private lemma proj2_apply (i : Fin 2) (x : R2) : proj2 i x = x i := rfl
private noncomputable def vec2 (a b : ℝ) : R2 := WithLp.toLp 2 fun i ↦ if i = 0 then a else b
private noncomputable def vec1 (a : ℝ) : R1' := WithLp.toLp 2 fun _ ↦ a

/-- Concrete two-dimensional parametric nonlinear program and scenario-tree multi-stage MPC witness
jointly instantiating `HasLeConLICQ`, `IsLeConKKTPoint`, `HasLeConStrictComplementarity`, and
`HasLeConSSOSC`, exact affine `linearSensitivityApprox` prediction, the negated KKT sensitivity
system, one-step successor membership in `oneStepSuccessorSet`, horizon shortening from
`Nmax = 5` to `sensitivityHorizonUpdate = 4`, and multi-stage feasibility in `feasibleHorizons`. -/
theorem exists_parametric_kkt_sensitivity_and_horizon_witness_fin2 :
    ∃ (J : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ)
      (h : Fin 1 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : Fin 1 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ)
      (w₀ p₀ : EuclideanSpace ℝ (Fin 2)) (lam₀ mu₀ : Fin 1 → ℝ),
      ContDiff ℝ 2 J ∧ (∀ i, ContDiff ℝ 2 (h i)) ∧ (∀ j, ContDiff ℝ 2 (g j)) ∧
      HasLeConLICQ h g w₀ p₀ ∧ IsLeConKKTPoint J h g w₀ lam₀ mu₀ p₀ ∧
      HasLeConStrictComplementarity g w₀ mu₀ p₀ ∧ HasLeConSSOSC J h g w₀ lam₀ mu₀ p₀ ∧
      (∃ (wStar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (lamEqStar : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ)
        (muIneqStar : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ)
        (U V : Set (EuclideanSpace ℝ (Fin 2))),
        IsOpen U ∧ p₀ ∈ U ∧ IsOpen V ∧ w₀ ∈ V ∧
        (∀ p ∈ U, wStar p = WithLp.toLp 2 ![p 1, p 0 - p 1] ∧
          lamEqStar p = (fun _ ↦ p 1 - p 0) ∧ muIneqStar p = (fun _ ↦ 2 + p 1 - p 0) ∧
          linearSensitivityApprox w₀ (fderiv ℝ wStar p₀) p₀ p = wStar p ∧
          IsLeConKKTPoint J h g (wStar p) (lamEqStar p) (muIneqStar p) p) ∧
        (∀ dp : EuclideanSpace ℝ (Fin 2),
          fderiv ℝ wStar p₀ dp = WithLp.toLp 2 ![dp 1, dp 0 - dp 1] ∧
          linearSensitivityApprox w₀ (fderiv ℝ wStar p₀) p₀ (p₀ + dp) =
            WithLp.toLp 2 ![(p₀ + dp) 1, (p₀ + dp) 0 - (p₀ + dp) 1] ∧
          leConLagrangianSecondDeriv J h g w₀ lam₀ mu₀ p₀ (fderiv ℝ wStar p₀ dp) +
            (∑ i : Fin 1, fderiv ℝ lamEqStar p₀ dp i • fderiv ℝ (fun w ↦ h i (w, p₀)) w₀) +
            (∑ j : Fin 1, fderiv ℝ muIneqStar p₀ dp j • fderiv ℝ (fun w ↦ g j (w, p₀)) w₀) =
          -fderiv ℝ (fun p ↦ fderiv ℝ (fun w ↦ leConLagrangian J h g w lam₀ mu₀ p) w₀) p₀ dp) ∧
        ∃ (P : MultiStageMPCProblem (Fin 2) (Fin 2) 2 1 1)
          (Xf : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)))
          (zPredNext : Fin 2 → Fin 2 → ℕ → EuclideanSpace ℝ (Fin 2))
          (encodeParam : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          (extractStates : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℕ → EuclideanSpace ℝ (Fin 2))
          (x_k x_next : EuclideanSpace ℝ (Fin 2)),
          x_next ∈ oneStepSuccessorSet (P.plant 0) P.tree.disturbanceParam x_k 0 ∧
          zPredNext = sensitivityPredictedStates (P.plant 0) P.tree.disturbanceParam w₀
            (fderiv ℝ wStar p₀) encodeParam extractStates x_k 0 ∧
          worstCasePredictedStage P.tree.leafRealization Xf 4 5 zPredNext = 2 ∧
          algorithm1HorizonUpdate (P.plant 0) P.tree.disturbanceParam P.tree.leafRealization Xf w₀
            (fderiv ℝ wStar p₀) encodeParam extractStates 4 2 5 x_k 0 = 4 ∧
          4 ∈ admissibleHorizons 2 5 ∧ 4 ∈ feasibleHorizons P 2 5 x_next) := by
  let J : R2 × R2 → ℝ := fun wp ↦ 2 * wp.1 0 + (1 / 2 : ℝ) * (wp.1 1) ^ 2
  let h : Fin 1 → R2 × R2 → ℝ := fun _ wp ↦ wp.1 0 + wp.1 1 - wp.2 0
  let g : Fin 1 → R2 × R2 → ℝ := fun _ wp ↦ wp.2 1 - wp.1 0
  let w₀ : R2 := !₂[1, 1]; let p₀ : R2 := !₂[2, 1]
  let lam₀ : Fin 1 → ℝ := fun _ ↦ -1; let mu₀ : Fin 1 → ℝ := fun _ ↦ 1
  have hJ_cd : ContDiff ℝ 2 J := (contDiff_const.mul ((proj2 0).comp (.fst ℝ R2 R2)).contDiff).add
    (contDiff_const.mul (((proj2 1).comp (.fst ℝ R2 R2)).contDiff.pow 2))
  have hh_cd : ∀ i : Fin 1, ContDiff ℝ 2 (h i) := fun _ ↦
    (((proj2 0).comp (.fst ℝ R2 R2)).contDiff.add
      ((proj2 1).comp (.fst ℝ R2 R2)).contDiff).sub ((proj2 0).comp (.snd ℝ R2 R2)).contDiff
  have hg_cd : ∀ j : Fin 1, ContDiff ℝ 2 (g j) := fun _ ↦
    ((proj2 1).comp (.snd ℝ R2 R2)).contDiff.sub ((proj2 0).comp (.fst ℝ R2 R2)).contDiff
  have hf_w : ∀ p w : R2, fderiv ℝ (fun y ↦ J (y, p)) w = (2 : ℝ) • proj2 0 + (w 1) • proj2 1 :=
    fun p w ↦ (((proj2 0).hasFDerivAt.const_mul (2 : ℝ)).add
      ((((proj2 1).hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv
        (by ext v; simp; ring))).fderiv
  have hh_w : ∀ p w : R2, fderiv ℝ (fun y ↦ h 0 (y, p)) w = proj2 0 + proj2 1 := fun p w ↦
    (((proj2 0).hasFDerivAt.add (proj2 1).hasFDerivAt).sub_const (p 0)).fderiv
  have hg_w : ∀ p w : R2, fderiv ℝ (fun y ↦ g 0 (y, p)) w = -proj2 0 := fun p w ↦
    (((hasFDerivAt_const (p 1) w).sub (proj2 0).hasFDerivAt).congr_fderiv (by ext v; simp)).fderiv
  have hact₀ : (0 : Fin 1) ∈ leConActiveSet g w₀ p₀ := by
    rw [mem_leConActiveSet_iff]; change p₀ 1 - w₀ 0 = 0; simp [w₀, p₀]
  have hlicq₀ : HasLeConLICQ h g w₀ p₀ := by
    rw [hasLeConLICQ_iff_forall_sum_eq_zero]; intro dlam dmu _ hsum
    have hsum' : dlam 0 • (proj2 0 + proj2 1) + dmu 0 • (-proj2 0) = 0 := by
      simpa [hh_w, hg_w] using hsum
    have h1 : dlam 0 = 0 := by
      simpa [proj2_apply] using congr_arg (fun L : StrongDual ℝ R2 ↦ L !₂[0, 1]) hsum'
    have h0 : dmu 0 = 0 := by
      have he := congr_arg (fun L : StrongDual ℝ R2 ↦ L !₂[1, 0]) hsum'
      simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, proj2_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_apply] at he; linarith
    exact ⟨funext fun i ↦ by fin_cases i; exact h1, funext fun j ↦ by fin_cases j; exact h0⟩
  let candW : R2 → R2 := fun p ↦ !₂[p 1, p 0 - p 1]
  let candLam : R2 → Fin 1 → ℝ := fun p _ ↦ p 1 - p 0
  let candMu : R2 → Fin 1 → ℝ := fun p _ ↦ 2 + p 1 - p 0
  have hkkt_ball : ∀ p : R2, p 0 - p 1 < 2 →
      IsLeConKKTPoint J h g (candW p) (candLam p) (candMu p) p := fun p hp ↦ by
    refine (isLeConKKTPoint_iff J h g (candW p) (candLam p) (candMu p) p).2
      ⟨(isLeConFeasible_iff h g (candW p) p).2 ⟨fun i ↦ ?_, fun j ↦ ?_⟩,
        fun j ↦ ?_, fun j ↦ ?_, ?_⟩
    · fin_cases i; change p 1 + (p 0 - p 1) - p 0 = 0; ring
    · fin_cases j; change p 1 - p 1 ≤ 0; linarith
    · fin_cases j; change 0 ≤ 2 + p 1 - p 0; linarith
    · fin_cases j; change (2 + p 1 - p 0) * (p 1 - p 1) = 0; ring
    · rw [hf_w, Fin.sum_univ_one, Fin.sum_univ_one, hh_w, hg_w]
      ext v; simp [candW, candLam, candMu]; ring
  have hkkt₀ : IsLeConKKTPoint J h g w₀ lam₀ mu₀ p₀ := by
    have h0 := hkkt_ball p₀ (by simp [p₀])
    have hwe : candW p₀ = w₀ := by
      ext i; fin_cases i
      · simp [candW, w₀, p₀]
      · simp [candW, w₀, p₀]; norm_num
    have hle : candLam p₀ = lam₀ := by ext i; fin_cases i; simp [candLam, lam₀, p₀]; norm_num
    have hme : candMu p₀ = mu₀ := by ext i; fin_cases i; simp [candMu, mu₀, p₀]
    rwa [hwe, hle, hme] at h0
  have hsc₀ : HasLeConStrictComplementarity g w₀ mu₀ p₀ :=
    (hasLeConStrictComplementarity_iff g w₀ mu₀ p₀).2 fun j _ ↦ by fin_cases j; simp [mu₀]
  have hssosc₀ : HasLeConSSOSC J h g w₀ lam₀ mu₀ p₀ :=
    (hasLeConSSOSC_iff J h g w₀ lam₀ mu₀ p₀).2 fun q hq hne ↦ by
      have hmem := (mem_leConStrongActiveKernel_iff h g w₀ mu₀ p₀ q).1 hq
      have hq01 : q 0 + q 1 = 0 := by simpa [hh_w, proj2_apply] using hmem.1 0
      have hq0 : -q 0 = 0 := by simpa [hg_w, proj2_apply] using hmem.2 0 hact₀ (by simp [mu₀])
      have hq0' : q 0 = 0 := by linarith
      have hq1' : q 1 = 0 := by linarith
      exact absurd (by ext i; fin_cases i <;> [exact hq0'; exact hq1']) hne
  obtain ⟨wStar, lamEqStar, muIneqStar, U, V, hU_open, hp₀_U, hV_open, hw₀_V,
      _, _, _, _, _, _, _, _, _, _, _, _, _, hU_prop, _, hSens, _, _⟩ :=
    exists_leCon_kkt_sensitivity_of_licq_ssosc_sc J h g hJ_cd.contDiffAt
      (fun i ↦ (hh_cd i).contDiffAt) (fun j ↦ (hg_cd j).contDiffAt) hlicq₀ hkkt₀ hsc₀ hssosc₀
  let linW : R2 →L[ℝ] R2 := LinearMap.toContinuousLinearMap
    { toFun := fun dp ↦ !₂[dp 1, dp 0 - dp 1]
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp; ring }
  have hlin0 : linW p₀ = w₀ := by
    ext i; fin_cases i
    · simp [linW, p₀, w₀]
    · simp [linW, p₀, w₀]; norm_num
  have hopen_lt : IsOpen {p : R2 | p 0 - p 1 < 2} :=
    isOpen_lt ((proj2 0).continuous.sub (proj2 1).continuous) continuous_const
  obtain ⟨U', hU'_sub, hU'_open, hp₀_U'⟩ := mem_nhds_iff.1 <|
    Filter.inter_mem (hU_open.mem_nhds hp₀_U) <| Filter.inter_mem
      (linW.continuous.continuousAt.tendsto.eventually (hlin0 ▸ hV_open.mem_nhds hw₀_V))
      (hopen_lt.mem_nhds (by simp [p₀]))
  have hmatch : ∀ p ∈ U', wStar p = candW p ∧ lamEqStar p = candLam p ∧
      muIneqStar p = candMu p := fun p hp ↦ by
    obtain ⟨hpU, hpV, hplt⟩ := hU'_sub hp
    have huniq := (hU_prop p hpU).2.2.2.2.2.2.2.2 (candW p) hpV (candLam p) (candMu p)
      (hkkt_ball p hplt)
    exact ⟨huniq.1.symm, huniq.2.1.symm, huniq.2.2.symm⟩
  have hw_fderiv : fderiv ℝ wStar p₀ = linW := by
    have hev : wStar =ᶠ[𝓝 p₀] linW :=
      Eventually.mono (hU'_open.mem_nhds hp₀_U') fun p hp ↦ (hmatch p hp).1
    rw [hev.fderiv_eq, linW.hasFDerivAt.fderiv]
  refine ⟨J, h, g, w₀, p₀, lam₀, mu₀, hJ_cd, hh_cd, hg_cd, hlicq₀, hkkt₀, hsc₀, hssosc₀,
    ⟨wStar, lamEqStar, muIneqStar, U', V, hU'_open, hp₀_U', hV_open, hw₀_V, fun p hp ↦ ?_,
      fun dp ↦ ?_, ?_⟩⟩
  · obtain ⟨hwm, hlm, hmm⟩ := hmatch p hp
    refine ⟨hwm, hlm, hmm, ?_, (hU_prop p (hU'_sub hp).1).2.2.2.1⟩
    rw [linearSensitivityApprox_apply, hw_fderiv, hwm]
    ext i; fin_cases i <;> simp [w₀, p₀, candW, linW]; ring
  · refine ⟨by rw [hw_fderiv]; rfl, ?_, (hSens dp).1⟩
    rw [linearSensitivityApprox_apply, hw_fderiv]; ext i; fin_cases i <;> simp [w₀, p₀, linW]; ring
  · let d0 : R1' := vec1 0; let d1 : R1' := vec1 1
    let plant : UncertainPlant 2 1 1 :=
      { dynamics := fun x u _ ↦ (1 / 2 : ℝ) • x + !₂[u 0, 0]
        stateSet := Set.univ, inputSet := Set.univ, disturbanceSet := Set.univ }
    let Xf : Fin 2 → Set R2 := fun _ ↦ {x | ‖x‖ ≤ 1}
    let tree : ScenarioTree (Fin 2) (Fin 2) 1 :=
      { weight := fun _ ↦ 1 / 2, disturbanceParam := fun r ↦ if r = 0 then d0 else d1
        scenarioDisturbance := fun c _ ↦ if c = 0 then d0 else d1
        leafRealization := id, robustHorizon := 1 }
    let P : MultiStageMPCProblem (Fin 2) (Fin 2) 2 1 1 := MultiStageMPCProblem.ofPlant plant
      (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) (fun c ↦ Xf (tree.leafRealization c)) tree 4
    let x_k : R2 := vec2 4 0
    let x_next : R2 := vec2 2 0
    have hx_succ : x_next ∈ oneStepSuccessorSet (P.plant 0) P.tree.disturbanceParam x_k 0 := by
      refine (mem_oneStepSuccessorSet_iff _ _ _ _ _).2 ⟨0, ?_⟩
      simp only [P, MultiStageMPCProblem.ofPlant_plant, plant]
      ext i; fin_cases i <;> simp [x_k, x_next, vec2]; norm_num
    let encodeParam : R2 → R2 := fun x ↦ vec2 (x 0 - 2) 1
    let extractStates : R2 → Fin 2 → ℕ → R2 := fun w c i ↦
      if i = 0 then x_next else if c = 0 then vec2 (w 0 - 1 / 2) 0 else
        if i = 1 then x_next else vec2 (w 0 - 1 / 2) 0
    let zPredNext : Fin 2 → Fin 2 → ℕ → R2 := sensitivityPredictedStates (P.plant 0)
      P.tree.disturbanceParam w₀ (fderiv ℝ wStar p₀) encodeParam extractStates x_k 0
    have hlin_val : ∀ q : Fin 2, linearSensitivityApprox w₀ (fderiv ℝ wStar p₀) (encodeParam x_k)
        (encodeParam (plant.dynamics x_k 0 (tree.disturbanceParam q))) = !₂[1, -1] := fun q ↦ by
      have hxk : encodeParam x_k = p₀ := by
        ext i; fin_cases i <;> simp [encodeParam, x_k, vec2, p₀]; norm_num
      have hdyn : plant.dynamics x_k 0 (tree.disturbanceParam q) = x_next := by
        ext i; fin_cases i <;> simp [plant, x_k, x_next, vec2]; norm_num
      have hxn : encodeParam x_next = !₂[0, 1] := by
        ext i; fin_cases i <;> simp [encodeParam, x_next, vec2]
      rw [hxk, hdyn, hxn, linearSensitivityApprox_apply, hw_fderiv]
      ext i; fin_cases i <;> simp [w₀, p₀, linW]; norm_num
    have hpred_eq : ∀ q c i, zPredNext q c i = if i = 0 then x_next else if c = 0 then
        vec2 (1 / 2) 0 else if i = 1 then x_next else vec2 (1 / 2) 0 := fun q c i ↦ by
      dsimp only [zPredNext, P, MultiStageMPCProblem.ofPlant_plant,
        MultiStageMPCProblem.ofPlant_tree]
      rw [sensitivityPredictedStates_def, hlin_val q]
      dsimp only [extractStates]; simp; norm_num
    let zRoll : Fin 2 → ℕ → R2 := fun c i ↦
      (P.plant c).rollout x_next (fun _ ↦ 0) (P.tree.scenarioDisturbance c) i
    have hmem_xf : ‖vec2 (1 / 2) 0‖ ≤ 1 := by rw [EuclideanSpace.norm_eq]; simp [vec2]; norm_num
    have hnot_xf : ¬ ‖x_next‖ ≤ 1 := by rw [EuclideanSpace.norm_eq]; simp [x_next, vec2]
    have hstage2 : ∀ {z : ℕ → R2} {r0 : Fin 2}, z 0 = x_next → z 1 = x_next →
        z 2 = vec2 (1 / 2) 0 → stageReachingTerminal (Xf r0) 4 z = 2 := by
      intro z r0 h0 h1 h2
      have h2m : z 2 ∈ Xf r0 := by simp only [Xf, Set.mem_ofPred_eq, h2]; exact hmem_xf
      refine le_antisymm (stageReachingTerminal_le_of_mem (by norm_num) h2m) ?_
      by_contra hlt; have hlt2 : stageReachingTerminal (Xf r0) 4 z < 2 := by omega
      have hmem := stageReachingTerminal_mem (N_k := 4) ⟨2, by norm_num, h2m⟩
      rcases (by omega : stageReachingTerminal (Xf r0) 4 z = 0 ∨
          stageReachingTerminal (Xf r0) 4 z = 1) with he | he <;>
        (rw [he] at hmem; exact hnot_xf (by simpa [Xf, h0, h1] using hmem))
    have hwc_eq : worstCasePredictedStage P.tree.leafRealization Xf 4 5 zPredNext = 2 := by
      rw [worstCasePredictedStage_def]
      have hx_mem : ∀ q c : Fin 2, zPredNext q c 4 ∈ Xf (P.tree.leafRealization c) := by
        intro q c; change ‖zPredNext q c 4‖ ≤ 1
        fin_cases c <;> simpa [hpred_eq] using hmem_xf
      have hq_val : ∀ q : Fin 2,
          scenarioPredictedStage P.tree.leafRealization Xf 4 5 (zPredNext q) = 2 := fun q ↦ by
        rw [scenarioPredictedStage_eq_sup'_of_forall_mem _ _ _ _ _ (hx_mem q)]
        have hz01 : zPredNext q 0 1 ∈ Xf (P.tree.leafRealization 0) := by
          change ‖zPredNext q 0 1‖ ≤ 1; simpa [hpred_eq] using hmem_xf
        have hc0 : stageReachingTerminal (Xf (P.tree.leafRealization 0)) 4 (zPredNext q 0) = 1 :=
          by
            refine le_antisymm (stageReachingTerminal_le_of_mem (by norm_num) hz01) ?_
            by_contra hlt
            have h0 : stageReachingTerminal (Xf (P.tree.leafRealization 0)) 4 (zPredNext q 0) = 0 :=
              by omega
            have hmem := stageReachingTerminal_mem (N_k := 4) ⟨1, by norm_num, hz01⟩
            rw [h0] at hmem; exact hnot_xf (by simpa [hpred_eq, Xf] using hmem)
        have hc1 := hstage2 (z := zPredNext q 1) (r0 := P.tree.leafRealization 1)
          (by simp [hpred_eq]) (by simp [hpred_eq]) (by simp [hpred_eq])
        have hfin : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
        simp [hfin, hc0, hc1]
      have hfin : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      simp [hfin, hq_val]
    have hN_eq : algorithm1HorizonUpdate (P.plant 0) P.tree.disturbanceParam
        P.tree.leafRealization Xf w₀ (fderiv ℝ wStar p₀) encodeParam extractStates 4 2 5 x_k 0 =
        4 := by
      rw [algorithm1HorizonUpdate_def, sensitivityHorizonUpdate_def]
      change min 5 (worstCasePredictedStage P.tree.leafRealization Xf 4 5 zPredNext + 2) = 4
      rw [hwc_eq]; norm_num
    have hfeas4 : IsMultiStageFeasible (P.withHorizon 4) x_next zRoll (fun _ _ ↦ 0) := by
      refine (isMultiStageFeasible_iff (P.withHorizon 4) x_next zRoll (fun _ _ ↦ 0)).2
        ⟨by norm_num, fun c i _ ↦ ?_, fun c ↦ UncertainPlant.rollout_zero _ _ _ _,
          fun _ _ _ _ _ ↦ rfl, fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun c _ _ ↦ ?_, fun c ↦ ?_⟩
      · simp [zRoll, P]
      · simp only [P, MultiStageMPCProblem.withHorizon_plant, MultiStageMPCProblem.ofPlant_plant]
        exact Set.mem_univ _
      · simp only [P, MultiStageMPCProblem.withHorizon_plant, MultiStageMPCProblem.ofPlant_plant]
        exact Set.mem_univ _
      · refine ⟨⟨c, by fin_cases c <;> simp [P, tree]⟩, ?_⟩
        simp only [P, MultiStageMPCProblem.withHorizon_plant, MultiStageMPCProblem.ofPlant_plant]
        exact Set.mem_univ _
      · have hz4 : zRoll c 4 = (1 / 16 : ℝ) • x_next := by
          simp only [zRoll, P, MultiStageMPCProblem.ofPlant_plant,
            UncertainPlant.rollout_succ, UncertainPlant.rollout_zero]
          ext i; fin_cases i <;> [simp [plant, x_next, vec2]; simp [plant, x_next, vec2]]
          norm_num
        have hxnorm : ‖x_next‖ = 2 := by rw [EuclideanSpace.norm_eq]; simp [x_next, vec2]
        simp only [MultiStageMPCProblem.withHorizon_horizon,
          MultiStageMPCProblem.withHorizon_terminalSet, P, MultiStageMPCProblem.ofPlant_terminalSet,
          Xf, Set.mem_ofPred_eq]
        rw [hz4, norm_smul, Real.norm_eq_abs, hxnorm]; norm_num
    exact ⟨P, Xf, zPredNext, encodeParam, extractStates, x_k, x_next, hx_succ, rfl, hwc_eq, hN_eq,
      by simp, (mem_feasibleHorizons_iff P 2 5 x_next 4).2 ⟨by simp, zRoll, fun _ _ ↦ 0, hfeas4⟩⟩

end Witnesses

end Papers.arxiv_2305_19448
