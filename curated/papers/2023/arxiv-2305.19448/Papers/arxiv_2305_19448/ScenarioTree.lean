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

public import PaperLib.Optimization.Control.DiscreteISpS.Comparison
public import PaperLib.Optimization.Control.InvariantSet
public import PaperLib.Optimization.Control.StateRollout

/-!
# Uncertain Nonlinear Plants, Standard Nominal MPC, and Scenario-Tree Multi-Stage MPC

Formalization of the discrete-time uncertain nonlinear plant, standard nominal model predictive
control, and scenario-tree multi-stage model predictive control from Sections 1, 2, and 3 of
Zawadi Mdoe, Dinesh Krishnamoorthy, and Johannes Jäschke, *Stability Properties of the Adaptive
Horizon Multi-Stage MPC* (`arXiv:2305.19448v1`, `manuscript.tex`).

## Main declarations

- **Uncertain nonlinear plant**: `UncertainPlant`, `UncertainPlant.rollout`,
  `UncertainPlant.rollout_def`, `UncertainPlant.rollout_eq_stateRollout`,
  `UncertainPlant.isTrajectoryUpTo_iff_eq_rollout`, `UncertainPlant.rollout_congr`,
  `UncertainPlant.rollout_add`.
- **Standard nominal MPC**: `StandardMPCProblem`, `IsNominalFeasible`, `nominalObjective`,
  `nominalValue`, `nominalValue_le`, `le_nominalValue`, `nominalValue_nonneg`, `IsNominalOptimal`,
  `isNominalOptimal_of_le`, `isNominalOptimal_iff_le`, `nominalFeedback`, `nominalFeedback_spec`,
  `nominalFeedback_mem_inputSet`, `nominalFeedback_eq_of_unique`.
- **Scenario trees and multi-stage MPC**: `ScenarioTree`, `HasConstantTailAfterRobustHorizon`,
  `IsFullyBranchedTree`, `MultiStageMPCProblem`, `MultiStageMPCProblem.ofPlant`,
  `IsMultiStageFeasible`, `IsMultiStageFeasible.root_input_eq`, `multiStageObjective`,
  `multiStageValue`, `multiStageValue_le`, `le_multiStageValue`, `multiStageValue_nonneg`,
  `multiStageValue_mono`, `IsMultiStageOptimal`, `multiStageFeedback`, `multiStageFeedback_spec`,
  `multiStageFeedback_mem_inputSet`, `isMultiStageFeasible_ofPlant_const_iff`,
  `multiStageObjective_ofPlant_const_eq`, `multiStageValue_ofPlant_eq_nominalValue`.

## Source correspondence

- `manuscript.tex` (`arXiv:2305.19448v1`):
  - Section 1 (`\label{eq:uncertainNLsystem}`, lines 290–299): `UncertainPlant`,
    `UncertainPlant.rollout`, `UncertainPlant.rollout_eq_stateRollout`.
  - Section 2 (`\label{sec:standardmpc}`,
    `\label{eq:objstandardNMPCformulation}`–`\label{eq:TCstandardNMPCformulation}`, lines 300–328):
    `StandardMPCProblem`, `IsNominalFeasible`, `nominalObjective`, `nominalValue`,
    `IsNominalOptimal`, `nominalFeedback`.
  - Section 3 (`\label{sec:multistagempc}`,
    `\label{eq:scenarioNLPformulation}`–`\label{eq:scenarioNLPbounds}`, lines 329–367):
    `ScenarioTree`, `HasConstantTailAfterRobustHorizon`, `IsFullyBranchedTree`,
    `MultiStageMPCProblem`, `IsMultiStageFeasible`, `multiStageObjective`, `multiStageValue`,
    `IsMultiStageOptimal`, `multiStageFeedback`, `multiStageValue_ofPlant_eq_nominalValue`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_19448

open Dynamics PaperLib.Dynamics

/-! ## Section 1: Discrete-Time Uncertain Nonlinear Plant -/

section UncertainPlant

variable {nx nu nd : ℕ}

/-- Discrete-time uncertain nonlinear plant $x_{k+1} = f(x_k, u_k, d_k)$ with state constraint set
$\mathbb{X} \subseteq \mathbb{R}^{n_x}$, input constraint set
$\mathbb{U} \subseteq \mathbb{R}^{n_u}$, and disturbance set
$\mathbb{D}_c \subseteq \mathbb{R}^{n_d}$. -/
@[ext]
structure UncertainPlant (nx nu nd : ℕ) where
  /-- One-step nonlinear state transition map $f(x, u, d)$. -/
  dynamics : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
    EuclideanSpace ℝ (Fin nd) → EuclideanSpace ℝ (Fin nx)
  /-- Admissible state constraint set $\mathbb{X} \subseteq \mathbb{R}^{n_x}$. -/
  stateSet : Set (EuclideanSpace ℝ (Fin nx))
  /-- Admissible input constraint set $\mathbb{U} \subseteq \mathbb{R}^{n_u}$. -/
  inputSet : Set (EuclideanSpace ℝ (Fin nu))
  /-- Uncertain parameter / disturbance set $\mathbb{D}_c \subseteq \mathbb{R}^{n_d}$. -/
  disturbanceSet : Set (EuclideanSpace ℝ (Fin nd))

/-- Discrete-time trajectory rollout $k \mapsto x_k$ starting at $x_0$ under input sequence $u$
and disturbance sequence $d$. -/
def UncertainPlant.rollout (plant : UncertainPlant nx nu nd) (x₀ : EuclideanSpace ℝ (Fin nx))
    (u : ℕ → EuclideanSpace ℝ (Fin nu)) (d : ℕ → EuclideanSpace ℝ (Fin nd)) :
    ℕ → EuclideanSpace ℝ (Fin nx)
  | 0 => x₀
  | k + 1 => plant.dynamics (plant.rollout x₀ u d k) (u k) (d k)

section RolloutAPI

variable (plant : UncertainPlant nx nu nd) (x₀ : EuclideanSpace ℝ (Fin nx))
  (u : ℕ → EuclideanSpace ℝ (Fin nu)) (d : ℕ → EuclideanSpace ℝ (Fin nd))

/-- Unfolding identity expressing `UncertainPlant.rollout` via `Nat.rec`. -/
theorem UncertainPlant.rollout_def : UncertainPlant.rollout plant x₀ u d =
    Nat.rec x₀ (fun k xk ↦ plant.dynamics xk (u k) (d k)) := by
  funext k; induction k with | zero => rfl | succ k ih => simp only [UncertainPlant.rollout, ih]

@[simp, grind =] lemma UncertainPlant.rollout_zero : plant.rollout x₀ u d 0 = x₀ := by rfl

@[simp, grind =] lemma UncertainPlant.rollout_succ (k : ℕ) :
    plant.rollout x₀ u d (k + 1) = plant.dynamics (plant.rollout x₀ u d k) (u k) (d k) := by rfl

/-- Exact bridge from `UncertainPlant.rollout` to `Dynamics.stateRollout`. -/
theorem UncertainPlant.rollout_eq_stateRollout : plant.rollout x₀ u d =
    stateRollout (fun _ x p ↦ plant.dynamics x p.1 p.2) x₀ (fun k ↦ (u k, d k)) := by
  funext k; induction k with | zero => simp | succ k ih => simp [ih]

/-- Finite-horizon trajectory characterization of `UncertainPlant.rollout`. -/
theorem UncertainPlant.isTrajectoryUpTo_iff_eq_rollout (x : ℕ → EuclideanSpace ℝ (Fin nx))
    (T : ℕ) : (x 0 = x₀ ∧ ∀ k < T, x (k + 1) = plant.dynamics (x k) (u k) (d k)) ↔
      ∀ k ≤ T, x k = plant.rollout x₀ u d k := by
  rw [rollout_eq_stateRollout]
  exact isStateTrajectoryUpTo_iff_eq_stateRollout
    (fun _ s p ↦ plant.dynamics s p.1 p.2) x₀ (fun k ↦ (u k, d k)) x T

/-- Semigroup shift identity for `UncertainPlant.rollout`. -/
theorem UncertainPlant.rollout_add (m n : ℕ) :
    plant.rollout x₀ u d (m + n) =
      plant.rollout (plant.rollout x₀ u d m) (fun k ↦ u (m + k)) (fun k ↦ d (m + k)) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, rollout_succ, ih, rollout_succ]

end RolloutAPI

/-- Strict causality of `UncertainPlant.rollout` up to step `k`. -/
theorem UncertainPlant.rollout_congr (plant : UncertainPlant nx nu nd)
    {x₀ : EuclideanSpace ℝ (Fin nx)} {u₁ u₂ : ℕ → EuclideanSpace ℝ (Fin nu)}
    {d₁ d₂ : ℕ → EuclideanSpace ℝ (Fin nd)} {k : ℕ}
    (hu : ∀ t < k, u₁ t = u₂ t) (hd : ∀ t < k, d₁ t = d₂ t) :
    plant.rollout x₀ u₁ d₁ k = plant.rollout x₀ u₂ d₁ k ∧
      plant.rollout x₀ u₁ d₁ k = plant.rollout x₀ u₂ d₂ k := by
  have h1 : plant.rollout x₀ u₁ d₁ k = plant.rollout x₀ u₂ d₁ k := by
    rw [rollout_eq_stateRollout, rollout_eq_stateRollout]
    exact stateRollout_congr_control fun t ht ↦ Prod.ext (hu t ht) rfl
  have h2 : plant.rollout x₀ u₁ d₁ k = plant.rollout x₀ u₂ d₂ k := by
    rw [rollout_eq_stateRollout, rollout_eq_stateRollout]
    exact stateRollout_congr_control fun t ht ↦ Prod.ext (hu t ht) (hd t ht)
  exact ⟨h1, h2⟩

end UncertainPlant

/-! ## Section 2: Standard Nominal MPC -/

section StandardMPC

variable {nx nu nd : ℕ}

/-- Standard nominal nonlinear MPC problem at prediction horizon $N$ and nominal disturbance
$d^0$. -/
@[ext]
structure StandardMPCProblem (nx nu nd : ℕ) where
  /-- Underlying uncertain discrete-time plant $(f, \mathbb{X}, \mathbb{U}, \mathbb{D}_c)$. -/
  plant : UncertainPlant nx nu nd
  /-- Stage cost $\ell(x, u, d)$. -/
  stageCost : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
    EuclideanSpace ℝ (Fin nd) → ℝ
  /-- Terminal cost $\psi(x, d)$. -/
  terminalCost : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nd) → ℝ
  /-- Terminal constraint set $\mathbb{X}_f$. -/
  terminalSet : Set (EuclideanSpace ℝ (Fin nx))
  /-- Prediction horizon $N$. -/
  horizon : ℕ
  /-- Nominal parameter / disturbance vector $d^0$. -/
  nominalDisturbance : EuclideanSpace ℝ (Fin nd)

section StandardAPIs

variable (P : StandardMPCProblem nx nu nd) (x₀ : EuclideanSpace ℝ (Fin nx))
  (z : ℕ → EuclideanSpace ℝ (Fin nx)) (ν : ℕ → EuclideanSpace ℝ (Fin nu))

/-- Feasibility of state-input trajectory `(z, ν)` for standard nominal MPC `P` from `x₀`,
guarded by `0 < P.horizon`. -/
def IsNominalFeasible : Prop := 0 < P.horizon ∧ z 0 = x₀ ∧
  (∀ i < P.horizon, z (i + 1) = P.plant.dynamics (z i) (ν i) P.nominalDisturbance) ∧
  (∀ i ≤ P.horizon, z i ∈ P.plant.stateSet) ∧ (∀ i < P.horizon, ν i ∈ P.plant.inputSet) ∧
  P.nominalDisturbance ∈ P.plant.disturbanceSet ∧ z P.horizon ∈ P.terminalSet

/-- Unfolding identity for `IsNominalFeasible`. -/
theorem isNominalFeasible_def : IsNominalFeasible P x₀ z ν = (0 < P.horizon ∧ z 0 = x₀ ∧
    (∀ i < P.horizon, z (i + 1) = P.plant.dynamics (z i) (ν i) P.nominalDisturbance) ∧
    (∀ i ≤ P.horizon, z i ∈ P.plant.stateSet) ∧ (∀ i < P.horizon, ν i ∈ P.plant.inputSet) ∧
    P.nominalDisturbance ∈ P.plant.disturbanceSet ∧ z P.horizon ∈ P.terminalSet) := by rfl

@[simp, grind =] lemma isNominalFeasible_iff : IsNominalFeasible P x₀ z ν ↔ 0 < P.horizon ∧
    z 0 = x₀ ∧ (∀ i < P.horizon, z (i + 1) = P.plant.dynamics (z i) (ν i) P.nominalDisturbance) ∧
    (∀ i ≤ P.horizon, z i ∈ P.plant.stateSet) ∧ (∀ i < P.horizon, ν i ∈ P.plant.inputSet) ∧
    P.nominalDisturbance ∈ P.plant.disturbanceSet ∧ z P.horizon ∈ P.terminalSet := by rfl

/-- Objective $\psi(z_N, d^0) + \sum_{i=0}^{N-1} \ell(z_i, \nu_i, d^0)$ for standard MPC. -/
noncomputable def nominalObjective : ℝ := P.terminalCost (z P.horizon) P.nominalDisturbance +
  ∑ i ∈ Finset.range P.horizon, P.stageCost (z i) (ν i) P.nominalDisturbance

/-- Unfolding identity for `nominalObjective`. -/
theorem nominalObjective_def : nominalObjective P z ν = P.terminalCost (z P.horizon)
    P.nominalDisturbance + ∑ i ∈ Finset.range P.horizon,
      P.stageCost (z i) (ν i) P.nominalDisturbance := by rfl

/-- Optimal value $V_N^{\mathrm{nom}}(x_0, d^0)$ of standard nominal MPC via `sInf`. -/
noncomputable def nominalValue : ℝ :=
  sInf {v : ℝ | ∃ z ν, IsNominalFeasible P x₀ z ν ∧ nominalObjective P z ν = v}

/-- Unfolding identity for `nominalValue`. -/
theorem nominalValue_def : nominalValue P x₀ =
    sInf {v : ℝ | ∃ z ν, IsNominalFeasible P x₀ z ν ∧ nominalObjective P z ν = v} := by rfl

/-- Optimality predicate for standard nominal MPC: feasible and attaining `nominalValue`. -/
def IsNominalOptimal : Prop :=
  IsNominalFeasible P x₀ z ν ∧ nominalObjective P z ν = nominalValue P x₀

/-- Unfolding identity for `IsNominalOptimal`. -/
theorem isNominalOptimal_def : IsNominalOptimal P x₀ z ν =
    (IsNominalFeasible P x₀ z ν ∧ nominalObjective P z ν = nominalValue P x₀) := by rfl

@[simp, grind =] lemma isNominalOptimal_iff : IsNominalOptimal P x₀ z ν ↔
    IsNominalFeasible P x₀ z ν ∧ nominalObjective P z ν = nominalValue P x₀ := by rfl

/-- Implicit receding-horizon feedback law $\kappa(x_0) = \nu_0^\star$ extracted from an optimal
nominal MPC solution when one exists, defaulting to `0` otherwise. -/
noncomputable def nominalFeedback : EuclideanSpace ℝ (Fin nu) :=
  @dite _ (∃ z ν, IsNominalOptimal P x₀ z ν) (Classical.propDecidable _)
    (fun h ↦ (Classical.choose (Classical.choose_spec h)) 0) (fun _ ↦ 0)

/-- Unfolding identity for `nominalFeedback`. -/
theorem nominalFeedback_def : nominalFeedback P x₀ = @dite _ (∃ z ν, IsNominalOptimal P x₀ z ν)
    (Classical.propDecidable _) (fun h ↦ (Classical.choose (Classical.choose_spec h)) 0)
    (fun _ ↦ 0) := by rfl

end StandardAPIs

section StandardTheorems

variable {P : StandardMPCProblem nx nu nd} {x₀ : EuclideanSpace ℝ (Fin nx)}
  {z : ℕ → EuclideanSpace ℝ (Fin nx)} {ν : ℕ → EuclideanSpace ℝ (Fin nu)}

/-- Every feasible nominal state sequence equals the plant rollout under `P.nominalDisturbance`. -/
theorem IsNominalFeasible.eq_rollout (h : IsNominalFeasible P x₀ z ν) {k : ℕ} (hk : k ≤ P.horizon) :
    z k = P.plant.rollout x₀ ν (fun _ ↦ P.nominalDisturbance) k :=
  (P.plant.isTrajectoryUpTo_iff_eq_rollout x₀ ν (fun _ ↦ P.nominalDisturbance) z P.horizon).mp
    ⟨h.2.1, h.2.2.1⟩ k hk

/-- Upper bound on `nominalValue` from a feasible trajectory and `BddBelow`. -/
theorem nominalValue_le (hf : IsNominalFeasible P x₀ z ν) (hbdd : BddBelow
    {v : ℝ | ∃ z' ν', IsNominalFeasible P x₀ z' ν' ∧ nominalObjective P z' ν' = v}) :
    nominalValue P x₀ ≤ nominalObjective P z ν := csInf_le hbdd ⟨z, ν, hf, rfl⟩

/-- Lower bound on `nominalValue` from nonemptiness and a uniform objective lower bound. -/
theorem le_nominalValue {c : ℝ} (hne : ∃ z ν, IsNominalFeasible P x₀ z ν)
    (hlb : ∀ z ν, IsNominalFeasible P x₀ z ν → c ≤ nominalObjective P z ν) :
    c ≤ nominalValue P x₀ := by
  obtain ⟨z₀, ν₀, hf₀⟩ := hne
  exact le_csInf ⟨nominalObjective P z₀ ν₀, z₀, ν₀, hf₀, rfl⟩ fun _ ⟨z, ν, hf, hv⟩ ↦
    hv ▸ hlb z ν hf

/-- Nonnegativity of `nominalValue` under nonnegative stage costs and nonnegative terminal cost on
`P.terminalSet`, guarded by feasibility. -/
theorem nominalValue_nonneg (hne : ∃ z ν, IsNominalFeasible P x₀ z ν)
    (hstage : ∀ x u, 0 ≤ P.stageCost x u P.nominalDisturbance)
    (hterm : ∀ x ∈ P.terminalSet, 0 ≤ P.terminalCost x P.nominalDisturbance) :
    0 ≤ nominalValue P x₀ :=
  le_nominalValue hne fun z ν hf ↦
    add_nonneg (hterm (z P.horizon) hf.2.2.2.2.2.2) (Finset.sum_nonneg fun i _ ↦ hstage (z i) (ν i))

/-- A nominal-feasible trajectory minimizing `nominalObjective` satisfies `IsNominalOptimal`. -/
theorem isNominalOptimal_of_le (hf : IsNominalFeasible P x₀ z ν)
    (hmin : ∀ z' ν', IsNominalFeasible P x₀ z' ν' →
      nominalObjective P z ν ≤ nominalObjective P z' ν') : IsNominalOptimal P x₀ z ν :=
  ⟨hf, le_antisymm (le_nominalValue ⟨z, ν, hf⟩ hmin)
    (nominalValue_le hf ⟨nominalObjective P z ν, fun _ ⟨z', ν', hf', hv'⟩ ↦ hv' ▸ hmin z' ν' hf'⟩)⟩

/-- Equivalence between `IsNominalOptimal` and minimizing `nominalObjective`, guarded by
`BddBelow`. -/
theorem isNominalOptimal_iff_le (hbdd : BddBelow
    {v : ℝ | ∃ z' ν', IsNominalFeasible P x₀ z' ν' ∧ nominalObjective P z' ν' = v}) :
    IsNominalOptimal P x₀ z ν ↔ IsNominalFeasible P x₀ z ν ∧
      ∀ z' ν', IsNominalFeasible P x₀ z' ν' → nominalObjective P z ν ≤ nominalObjective P z' ν' :=
  ⟨fun h ↦ ⟨h.1, fun _ _ hf' ↦ h.2.symm ▸ nominalValue_le hf' hbdd⟩,
    fun ⟨hf, hmin⟩ ↦ isNominalOptimal_of_le hf hmin⟩

/-- Witness extraction for `nominalFeedback`. -/
theorem nominalFeedback_spec (hopt : ∃ z ν, IsNominalOptimal P x₀ z ν) :
    ∃ z ν, IsNominalOptimal P x₀ z ν ∧ ν 0 = nominalFeedback P x₀ := by
  classical
  refine ⟨Classical.choose hopt, Classical.choose (Classical.choose_spec hopt),
    Classical.choose_spec (Classical.choose_spec hopt), ?_⟩
  simp only [nominalFeedback_def, hopt, ↓reduceDIte]

/-- Whenever an optimal nominal trajectory exists at `x₀`, `nominalFeedback P x₀` lies in
`P.plant.inputSet`. -/
theorem nominalFeedback_mem_inputSet (hopt : ∃ z ν, IsNominalOptimal P x₀ z ν) :
    nominalFeedback P x₀ ∈ P.plant.inputSet := by
  obtain ⟨z, ν, hopt', hν⟩ := nominalFeedback_spec hopt
  exact hν ▸ hopt'.1.2.2.2.2.1 0 hopt'.1.1

/-- Uniqueness characterization for `nominalFeedback`. -/
theorem nominalFeedback_eq_of_unique {u₀ : EuclideanSpace ℝ (Fin nu)}
    (hopt : ∃ z ν, IsNominalOptimal P x₀ z ν)
    (huniq : ∀ z ν, IsNominalOptimal P x₀ z ν → ν 0 = u₀) : nominalFeedback P x₀ = u₀ := by
  obtain ⟨z, ν, hopt', hν⟩ := nominalFeedback_spec hopt
  exact hν.symm.trans (huniq z ν hopt')

end StandardTheorems

end StandardMPC

/-! ## Section 3: Scenario Trees and Multi-Stage MPC -/

section ScenarioTree

variable {C Q : Type*} {nd : ℕ}

/-- Scenario tree parametrizing multi-stage MPC over scenario index type `C` and parameter
realization index type `Q` in dimension `nd`. -/
@[ext]
structure ScenarioTree (C Q : Type*) (nd : ℕ) where
  /-- Scenario probability weights $\omega_c$. -/
  weight : C → ℝ
  /-- Discrete parameter realizations $d^r \in \mathbb{R}^{n_d}$ indexed by $r \in \mathbb{Q}$. -/
  disturbanceParam : Q → EuclideanSpace ℝ (Fin nd)
  /-- Stage-indexed disturbance sequence $d_i^c \in \mathbb{R}^{n_d}$ along scenario $c$. -/
  scenarioDisturbance : C → ℕ → EuclideanSpace ℝ (Fin nd)
  /-- Map $r \colon \mathbb{C} \to \mathbb{Q}$ taking each scenario to its leaf realization. -/
  leafRealization : C → Q
  /-- Robust horizon $N_R$ after which branching stops. -/
  robustHorizon : ℕ

/-- Constant-tail condition $d_{i-1}^c = d_i^c$ for $i \ge N_R$ up to horizon $N$, written with
shifted index $i + 1$ to guard against totalized natural subtraction. -/
def HasConstantTailAfterRobustHorizon (tree : ScenarioTree C Q nd) (N : ℕ) : Prop :=
  ∀ c : C, ∀ i : ℕ, tree.robustHorizon ≤ i + 1 → i + 1 < N →
    tree.scenarioDisturbance c (i + 1) = tree.scenarioDisturbance c i

/-- Unfolding identity for `HasConstantTailAfterRobustHorizon`. -/
theorem hasConstantTailAfterRobustHorizon_def (tree : ScenarioTree C Q nd) (N : ℕ) :
    HasConstantTailAfterRobustHorizon tree N = (∀ c : C, ∀ i : ℕ, tree.robustHorizon ≤ i + 1 →
      i + 1 < N → tree.scenarioDisturbance c (i + 1) = tree.scenarioDisturbance c i) := by rfl

@[simp, grind =] lemma hasConstantTailAfterRobustHorizon_iff {tree : ScenarioTree C Q nd}
    {N : ℕ} : HasConstantTailAfterRobustHorizon tree N ↔ ∀ c : C, ∀ i : ℕ,
      tree.robustHorizon ≤ i + 1 → i + 1 < N →
        tree.scenarioDisturbance c (i + 1) = tree.scenarioDisturbance c i := by rfl

/-- Under `HasConstantTailAfterRobustHorizon tree N` and `0 < tree.robustHorizon`, scenario
disturbances are constant from stage `robustHorizon - 1` up to `N - 1`. -/
theorem HasConstantTailAfterRobustHorizon.eq_of_le {tree : ScenarioTree C Q nd} {N : ℕ}
    (htail : HasConstantTailAfterRobustHorizon tree N) (hNR : 0 < tree.robustHorizon) (c : C)
    {j : ℕ} (hj_lo : tree.robustHorizon - 1 ≤ j) (hj_hi : j < N) :
    tree.scenarioDisturbance c j = tree.scenarioDisturbance c (tree.robustHorizon - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj_lo; clear hj_lo
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, htail c (tree.robustHorizon - 1 + k) (by omega) (by omega), ih (by omega)]

/-- Leaf-stage specialization of `HasConstantTailAfterRobustHorizon.eq_of_le` at `N - 1`,
guarded by `0 < tree.robustHorizon ≤ N`. -/
theorem HasConstantTailAfterRobustHorizon.leaf_eq_robustHorizon {tree : ScenarioTree C Q nd}
    {N : ℕ} (htail : HasConstantTailAfterRobustHorizon tree N)
    (hNR : 0 < tree.robustHorizon) (hN : tree.robustHorizon ≤ N) (c : C) :
    tree.scenarioDisturbance c (N - 1) = tree.scenarioDisturbance c (tree.robustHorizon - 1) :=
  htail.eq_of_le hNR c (by omega) (by omega)

/-- Fully branched scenario tree condition $N_R = N$ at prediction horizon $N$. -/
def IsFullyBranchedTree (tree : ScenarioTree C Q nd) (N : ℕ) : Prop := tree.robustHorizon = N

/-- Unfolding identity for `IsFullyBranchedTree`. -/
theorem isFullyBranchedTree_def (tree : ScenarioTree C Q nd) (N : ℕ) :
    IsFullyBranchedTree tree N = (tree.robustHorizon = N) := by rfl

@[simp, grind =] lemma isFullyBranchedTree_iff {tree : ScenarioTree C Q nd} {N : ℕ} :
    IsFullyBranchedTree tree N ↔ tree.robustHorizon = N := by rfl

/-- Every fully branched scenario tree ($N_R = N$) satisfies `HasConstantTailAfterRobustHorizon`. -/
theorem IsFullyBranchedTree.hasConstantTailAfterRobustHorizon {tree : ScenarioTree C Q nd}
    {N : ℕ} (hfull : IsFullyBranchedTree tree N) :
    HasConstantTailAfterRobustHorizon tree N := fun _ _ h1 _ ↦ by
  rw [isFullyBranchedTree_iff.mp hfull] at h1; omega

end ScenarioTree

section MultiStageMPC

variable {C Q : Type*} {nx nu nd : ℕ}

/-- Multi-stage scenario-tree MPC optimal control problem. -/
@[ext]
structure MultiStageMPCProblem (C Q : Type*) (nx nu nd : ℕ) where
  /-- Scenario-indexed discrete-time plants `(f_c, X_c, U_c, D_c)`. -/
  plant : C → UncertainPlant nx nu nd
  /-- Scenario-indexed stage cost $\ell_c(x, u, d)$. -/
  stageCost : C → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
    EuclideanSpace ℝ (Fin nd) → ℝ
  /-- Scenario-indexed terminal cost $\psi_c(x, d)$. -/
  terminalCost : C → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nd) → ℝ
  /-- Scenario-indexed terminal constraint set $\mathbb{X}_f^c$. -/
  terminalSet : C → Set (EuclideanSpace ℝ (Fin nx))
  /-- Underlying scenario tree $(\omega_c, d^r, d_i^c, r, N_R)$. -/
  tree : ScenarioTree C Q nd
  /-- Prediction horizon $N$. -/
  horizon : ℕ

section OfPlant

variable (plant : UncertainPlant nx nu nd) (ℓ : EuclideanSpace ℝ (Fin nx) →
    EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nd) → ℝ)
  (ψ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nd) → ℝ)
  (Xf : C → Set (EuclideanSpace ℝ (Fin nx))) (tree : ScenarioTree C Q nd) (N : ℕ)

/-- Constructs a `MultiStageMPCProblem` from a shared `UncertainPlant` and shared costs. -/
@[expose]
def MultiStageMPCProblem.ofPlant : MultiStageMPCProblem C Q nx nu nd where
  plant := fun _ ↦ plant
  stageCost := fun _ ↦ ℓ
  terminalCost := fun _ ↦ ψ
  terminalSet := Xf
  tree := tree
  horizon := N

/-- Unfolding identity for `MultiStageMPCProblem.ofPlant`. -/
theorem MultiStageMPCProblem.ofPlant_def : MultiStageMPCProblem.ofPlant plant ℓ ψ Xf tree N =
    { plant := fun _ ↦ plant, stageCost := fun _ ↦ ℓ, terminalCost := fun _ ↦ ψ,
      terminalSet := Xf, tree := tree, horizon := N } := rfl

@[simp, grind =] lemma MultiStageMPCProblem.ofPlant_plant (c : C) :
    (MultiStageMPCProblem.ofPlant plant ℓ ψ Xf tree N).plant c = plant := rfl
@[simp, grind =] lemma MultiStageMPCProblem.ofPlant_stageCost (c : C) :
    (MultiStageMPCProblem.ofPlant plant ℓ ψ Xf tree N).stageCost c = ℓ := rfl
@[simp, grind =] lemma MultiStageMPCProblem.ofPlant_terminalCost (c : C) :
    (MultiStageMPCProblem.ofPlant plant ℓ ψ Xf tree N).terminalCost c = ψ := rfl
@[simp, grind =] lemma MultiStageMPCProblem.ofPlant_terminalSet :
    (MultiStageMPCProblem.ofPlant plant ℓ ψ Xf tree N).terminalSet = Xf := rfl
@[simp, grind =] lemma MultiStageMPCProblem.ofPlant_tree :
    (MultiStageMPCProblem.ofPlant plant ℓ ψ Xf tree N).tree = tree := rfl
@[simp, grind =] lemma MultiStageMPCProblem.ofPlant_horizon :
    (MultiStageMPCProblem.ofPlant plant ℓ ψ Xf tree N).horizon = N := rfl

end OfPlant

section MultiStageAPIs

variable (P : MultiStageMPCProblem C Q nx nu nd) (x₀ : EuclideanSpace ℝ (Fin nx))
  (z : C → ℕ → EuclideanSpace ℝ (Fin nx)) (ν : C → ℕ → EuclideanSpace ℝ (Fin nu))

/-- Feasibility of `(z, ν)` for `P` from `x₀`, requiring `0 < P.horizon`, dynamics, initial state
`z c 0 = x₀`, non-anticipativity constraints `∀ c c' i, i < N → z c i = z c' i → ν c i = ν c' i`,
state/input/disturbance bounds, and terminal constraints `z c N ∈ P.terminalSet c`. -/
def IsMultiStageFeasible : Prop := 0 < P.horizon ∧ (∀ c i, i < P.horizon → z c (i + 1) =
    (P.plant c).dynamics (z c i) (ν c i) (P.tree.scenarioDisturbance c i)) ∧
  (∀ c, z c 0 = x₀) ∧ (∀ c c' i, i < P.horizon → z c i = z c' i → ν c i = ν c' i) ∧
  (∀ c i, i ≤ P.horizon → z c i ∈ (P.plant c).stateSet) ∧
  (∀ c i, i < P.horizon → ν c i ∈ (P.plant c).inputSet) ∧
  (∀ c i, i < P.horizon → P.tree.scenarioDisturbance c i ∈ Set.range P.tree.disturbanceParam ∧
    P.tree.scenarioDisturbance c i ∈ (P.plant c).disturbanceSet) ∧
  (∀ c, z c P.horizon ∈ P.terminalSet c)

/-- Unfolding identity for `IsMultiStageFeasible`. -/
theorem isMultiStageFeasible_def : IsMultiStageFeasible P x₀ z ν = (0 < P.horizon ∧
    (∀ c i, i < P.horizon → z c (i + 1) = (P.plant c).dynamics (z c i) (ν c i)
      (P.tree.scenarioDisturbance c i)) ∧ (∀ c, z c 0 = x₀) ∧
    (∀ c c' i, i < P.horizon → z c i = z c' i → ν c i = ν c' i) ∧
    (∀ c i, i ≤ P.horizon → z c i ∈ (P.plant c).stateSet) ∧
    (∀ c i, i < P.horizon → ν c i ∈ (P.plant c).inputSet) ∧ (∀ c i, i < P.horizon →
      P.tree.scenarioDisturbance c i ∈ Set.range P.tree.disturbanceParam ∧
      P.tree.scenarioDisturbance c i ∈ (P.plant c).disturbanceSet) ∧
    (∀ c, z c P.horizon ∈ P.terminalSet c)) := by rfl

@[simp, grind =] lemma isMultiStageFeasible_iff : IsMultiStageFeasible P x₀ z ν ↔ 0 < P.horizon ∧
    (∀ c i, i < P.horizon → z c (i + 1) = (P.plant c).dynamics (z c i) (ν c i)
      (P.tree.scenarioDisturbance c i)) ∧ (∀ c, z c 0 = x₀) ∧
    (∀ c c' i, i < P.horizon → z c i = z c' i → ν c i = ν c' i) ∧
    (∀ c i, i ≤ P.horizon → z c i ∈ (P.plant c).stateSet) ∧
    (∀ c i, i < P.horizon → ν c i ∈ (P.plant c).inputSet) ∧ (∀ c i, i < P.horizon →
      P.tree.scenarioDisturbance c i ∈ Set.range P.tree.disturbanceParam ∧
      P.tree.scenarioDisturbance c i ∈ (P.plant c).disturbanceSet) ∧
    (∀ c, z c P.horizon ∈ P.terminalSet c) := by rfl

/-- Multi-stage objective $\sum_{c \in \mathbb{C}} \omega_c (\psi_c(z_N^c, d_{N-1}^c) +
\sum_{i=0}^{N-1} \ell_c(z_i^c, \nu_i^c, d_i^c))$, guarded by `0 < P.horizon`. -/
noncomputable def multiStageObjective [Fintype C] : ℝ :=
  if 0 < P.horizon then ∑ c : C, P.tree.weight c * (P.terminalCost c (z c P.horizon)
    (P.tree.scenarioDisturbance c (P.horizon - 1)) + ∑ i ∈ Finset.range P.horizon,
      P.stageCost c (z c i) (ν c i) (P.tree.scenarioDisturbance c i)) else 0

/-- Unfolding identity for `multiStageObjective`. -/
theorem multiStageObjective_def [Fintype C] : multiStageObjective P z ν = if 0 < P.horizon then
    ∑ c : C, P.tree.weight c * (P.terminalCost c (z c P.horizon)
      (P.tree.scenarioDisturbance c (P.horizon - 1)) + ∑ i ∈ Finset.range P.horizon,
        P.stageCost c (z c i) (ν c i) (P.tree.scenarioDisturbance c i)) else 0 := by rfl

/-- Optimal value $V_N^{\mathrm{ms}}(x_0, \mathbf{d}^c)$ of multi-stage MPC via `sInf`. -/
noncomputable def multiStageValue [Fintype C] : ℝ :=
  sInf {v : ℝ | ∃ z ν, IsMultiStageFeasible P x₀ z ν ∧ multiStageObjective P z ν = v}

/-- Unfolding identity for `multiStageValue`. -/
theorem multiStageValue_def [Fintype C] : multiStageValue P x₀ =
    sInf {v : ℝ | ∃ z ν, IsMultiStageFeasible P x₀ z ν ∧ multiStageObjective P z ν = v} := by rfl

/-- Optimality predicate for multi-stage MPC: feasible and attaining `multiStageValue`. -/
def IsMultiStageOptimal [Fintype C] : Prop :=
  IsMultiStageFeasible P x₀ z ν ∧ multiStageObjective P z ν = multiStageValue P x₀

/-- Unfolding identity for `IsMultiStageOptimal`. -/
theorem isMultiStageOptimal_def [Fintype C] : IsMultiStageOptimal P x₀ z ν =
    (IsMultiStageFeasible P x₀ z ν ∧ multiStageObjective P z ν = multiStageValue P x₀) := by rfl

@[simp, grind =] lemma isMultiStageOptimal_iff [Fintype C] : IsMultiStageOptimal P x₀ z ν ↔
    IsMultiStageFeasible P x₀ z ν ∧ multiStageObjective P z ν = multiStageValue P x₀ := by rfl

/-- Receding-horizon multi-stage feedback law $u_0 = \nu_0^\star$ extracted from an optimal
multi-stage solution when one exists (independent of the scenario by root NACs), defaulting to
`0` otherwise. -/
noncomputable def multiStageFeedback [Fintype C] [Nonempty C] : EuclideanSpace ℝ (Fin nu) :=
  @dite _ (∃ z ν, IsMultiStageOptimal P x₀ z ν) (Classical.propDecidable _)
    (fun h ↦ (Classical.choose (Classical.choose_spec h)) (Classical.arbitrary C) 0) (fun _ ↦ 0)

/-- Unfolding identity for `multiStageFeedback`. -/
theorem multiStageFeedback_def [Fintype C] [Nonempty C] : multiStageFeedback P x₀ =
    @dite _ (∃ z ν, IsMultiStageOptimal P x₀ z ν) (Classical.propDecidable _)
      (fun h ↦ (Classical.choose (Classical.choose_spec h)) (Classical.arbitrary C) 0)
      (fun _ ↦ 0) := by rfl

end MultiStageAPIs

section MultiStageTheorems

variable {P : MultiStageMPCProblem C Q nx nu nd} {x₀ : EuclideanSpace ℝ (Fin nx)}
  {z : C → ℕ → EuclideanSpace ℝ (Fin nx)} {ν : C → ℕ → EuclideanSpace ℝ (Fin nu)}

@[simp, grind =] lemma multiStageObjective_of_pos [Fintype C] (hN : 0 < P.horizon) :
    multiStageObjective P z ν = ∑ c : C, P.tree.weight c *
      (P.terminalCost c (z c P.horizon) (P.tree.scenarioDisturbance c (P.horizon - 1)) +
        ∑ i ∈ Finset.range P.horizon,
          P.stageCost c (z c i) (ν c i) (P.tree.scenarioDisturbance c i)) := by
  simp [multiStageObjective_def, hN]

@[simp, grind =] lemma multiStageObjective_zero [Fintype C] (hN : P.horizon = 0) :
    multiStageObjective P z ν = 0 := by simp [multiStageObjective_def, hN]

/-- Root non-anticipativity: every feasible multi-stage control profile applies a single common
first-stage control action $\nu_0^c = \nu_0^{c'}$ across all scenarios. -/
theorem IsMultiStageFeasible.root_input_eq (h : IsMultiStageFeasible P x₀ z ν) (c c' : C) :
    ν c 0 = ν c' 0 :=
  h.2.2.2.1 c c' 0 h.1 ((h.2.2.1 c).trans (h.2.2.1 c').symm)

/-- Each scenario trajectory of a multi-stage feasible solution matches `UncertainPlant.rollout`. -/
theorem IsMultiStageFeasible.eq_rollout (h : IsMultiStageFeasible P x₀ z ν) (c : C) {k : ℕ}
    (hk : k ≤ P.horizon) : z c k = (P.plant c).rollout x₀ (ν c) (P.tree.scenarioDisturbance c) k :=
  ((P.plant c).isTrajectoryUpTo_iff_eq_rollout x₀ (ν c) (P.tree.scenarioDisturbance c) (z c)
    P.horizon).mp ⟨h.2.2.1 c, h.2.1 c⟩ k hk

/-- Upper bound on `multiStageValue` from feasibility and `BddBelow`. -/
theorem multiStageValue_le [Fintype C] (hf : IsMultiStageFeasible P x₀ z ν) (hbdd : BddBelow
    {v : ℝ | ∃ z' ν', IsMultiStageFeasible P x₀ z' ν' ∧ multiStageObjective P z' ν' = v}) :
    multiStageValue P x₀ ≤ multiStageObjective P z ν := csInf_le hbdd ⟨z, ν, hf, rfl⟩

/-- Lower bound on `multiStageValue` from nonemptiness and a uniform objective lower bound. -/
theorem le_multiStageValue [Fintype C] {c : ℝ} (hne : ∃ z ν, IsMultiStageFeasible P x₀ z ν)
    (hlb : ∀ z ν, IsMultiStageFeasible P x₀ z ν → c ≤ multiStageObjective P z ν) :
    c ≤ multiStageValue P x₀ := by
  obtain ⟨z₀, ν₀, hf₀⟩ := hne
  exact le_csInf ⟨multiStageObjective P z₀ ν₀, z₀, ν₀, hf₀, rfl⟩ fun _ ⟨z, ν, hf, hv⟩ ↦
    hv ▸ hlb z ν hf

/-- Nonnegativity of `multiStageValue` under nonnegative weights, stage costs, and terminal cost
on `P.terminalSet c`. -/
theorem multiStageValue_nonneg [Fintype C] (hne : ∃ z ν, IsMultiStageFeasible P x₀ z ν)
    (hw : ∀ c, 0 ≤ P.tree.weight c) (hstage : ∀ c x u d, 0 ≤ P.stageCost c x u d)
    (hterm : ∀ c, ∀ x ∈ P.terminalSet c, ∀ d, 0 ≤ P.terminalCost c x d) :
    0 ≤ multiStageValue P x₀ := by
  refine le_multiStageValue hne fun z ν hf ↦ ?_
  rw [multiStageObjective_of_pos hf.1]
  exact Finset.sum_nonneg fun c _ ↦ mul_nonneg (hw c)
    (add_nonneg (hterm c (z c P.horizon) (hf.2.2.2.2.2.2.2 c) _)
      (Finset.sum_nonneg fun i _ ↦ hstage c _ _ _))

/-- Monotonicity of `multiStageValue` under feasible-set relaxation and objective dominance,
guarded by nonemptiness and `BddBelow`. -/
theorem multiStageValue_mono [Fintype C] {P₁ P₂ : MultiStageMPCProblem C Q nx nu nd}
    (hfeas : ∀ z ν, IsMultiStageFeasible P₁ x₀ z ν → IsMultiStageFeasible P₂ x₀ z ν)
    (hobj : ∀ z ν, IsMultiStageFeasible P₁ x₀ z ν →
      multiStageObjective P₂ z ν ≤ multiStageObjective P₁ z ν)
    (hne : ∃ z ν, IsMultiStageFeasible P₁ x₀ z ν) (hbdd : BddBelow
      {v : ℝ | ∃ z' ν', IsMultiStageFeasible P₂ x₀ z' ν' ∧ multiStageObjective P₂ z' ν' = v}) :
    multiStageValue P₂ x₀ ≤ multiStageValue P₁ x₀ :=
  le_multiStageValue hne fun z ν hf ↦ (multiStageValue_le (hfeas z ν hf) hbdd).trans (hobj z ν hf)

/-- A feasible trajectory minimizing `multiStageObjective` satisfies `IsMultiStageOptimal`. -/
theorem isMultiStageOptimal_of_le [Fintype C] (hf : IsMultiStageFeasible P x₀ z ν)
    (hmin : ∀ z' ν', IsMultiStageFeasible P x₀ z' ν' →
      multiStageObjective P z ν ≤ multiStageObjective P z' ν') : IsMultiStageOptimal P x₀ z ν :=
  ⟨hf, le_antisymm (le_multiStageValue ⟨z, ν, hf⟩ hmin) (multiStageValue_le hf
    ⟨multiStageObjective P z ν, fun _ ⟨z', ν', hf', hv'⟩ ↦ hv' ▸ hmin z' ν' hf'⟩)⟩

/-- Equivalence between `IsMultiStageOptimal` and minimizing `multiStageObjective`, guarded by
`BddBelow`. -/
theorem isMultiStageOptimal_iff_le [Fintype C] (hbdd : BddBelow
    {v : ℝ | ∃ z' ν', IsMultiStageFeasible P x₀ z' ν' ∧ multiStageObjective P z' ν' = v}) :
    IsMultiStageOptimal P x₀ z ν ↔ IsMultiStageFeasible P x₀ z ν ∧
      ∀ z' ν', IsMultiStageFeasible P x₀ z' ν' →
        multiStageObjective P z ν ≤ multiStageObjective P z' ν' :=
  ⟨fun h ↦ ⟨h.1, fun _ _ hf' ↦ h.2.symm ▸ multiStageValue_le hf' hbdd⟩,
    fun ⟨hf, hmin⟩ ↦ isMultiStageOptimal_of_le hf hmin⟩

/-- Coherent optimal-solution extraction for `multiStageFeedback`: across all scenarios `c`, the
first-stage control `ν c 0` equals `multiStageFeedback P x₀`. -/
theorem multiStageFeedback_spec [Fintype C] [Nonempty C]
    (hopt : ∃ z ν, IsMultiStageOptimal P x₀ z ν) :
    ∃ z ν, IsMultiStageOptimal P x₀ z ν ∧ ∀ c, ν c 0 = multiStageFeedback P x₀ := by
  classical
  let zStar := Classical.choose hopt
  let νStar := Classical.choose (Classical.choose_spec hopt)
  have hStar : IsMultiStageOptimal P x₀ zStar νStar :=
    Classical.choose_spec (Classical.choose_spec hopt)
  refine ⟨zStar, νStar, hStar, fun c ↦ ?_⟩
  rw [multiStageFeedback_def, dite_eq_left hopt]
  exact hStar.1.root_input_eq c (Classical.arbitrary C)

/-- Whenever an optimal multi-stage trajectory exists at `x₀`, `multiStageFeedback P x₀` belongs to
`(P.plant c).inputSet` for every scenario `c`. -/
theorem multiStageFeedback_mem_inputSet [Fintype C] [Nonempty C]
    (hopt : ∃ z ν, IsMultiStageOptimal P x₀ z ν) (c : C) :
    multiStageFeedback P x₀ ∈ (P.plant c).inputSet := by
  obtain ⟨z, ν, hopt', hν⟩ := multiStageFeedback_spec hopt
  exact (hν c) ▸ hopt'.1.2.2.2.2.2.1 c 0 hopt'.1.1

end MultiStageTheorems

/-- Identical-disturbance trajectory collapse: constant-across-scenarios lifting preserves
feasibility if and only if `IsNominalFeasible` holds. -/
theorem isMultiStageFeasible_ofPlant_const_iff (S : StandardMPCProblem nx nu nd)
    (tree : ScenarioTree C Q nd) [Nonempty C]
    (hd_eq : ∀ c i, i < S.horizon → tree.scenarioDisturbance c i = S.nominalDisturbance)
    (hd_mem : S.nominalDisturbance ∈ Set.range tree.disturbanceParam)
    {x₀ : EuclideanSpace ℝ (Fin nx)} (z : ℕ → EuclideanSpace ℝ (Fin nx))
    (ν : ℕ → EuclideanSpace ℝ (Fin nu)) :
    IsMultiStageFeasible (MultiStageMPCProblem.ofPlant S.plant S.stageCost S.terminalCost
        (fun _ ↦ S.terminalSet) tree S.horizon) x₀ (fun _ ↦ z) (fun _ ↦ ν) ↔
      IsNominalFeasible S x₀ z ν := by
  let c₀ : C := Classical.arbitrary C
  refine ⟨fun h ↦ ⟨h.1, h.2.2.1 c₀, fun i hi ↦ ?_, h.2.2.2.2.1 c₀, h.2.2.2.2.2.1 c₀, ?_,
      h.2.2.2.2.2.2.2 c₀⟩, fun h ↦ ⟨h.1, fun c i hi ↦ ?_, fun _ ↦ h.2.1, fun _ _ _ _ _ ↦ rfl,
      fun _ ↦ h.2.2.2.1, fun _ ↦ h.2.2.2.2.1, fun c i hi ↦ ?_, fun _ ↦ h.2.2.2.2.2.2⟩⟩
  · simpa [hd_eq c₀ i hi] using h.2.1 c₀ i hi
  · simpa [hd_eq c₀ 0 h.1] using (h.2.2.2.2.2.2.1 c₀ 0 h.1).2
  · simp [hd_eq c i hi, h.2.2.1 i hi]
  · simp only [MultiStageMPCProblem.ofPlant_tree, MultiStageMPCProblem.ofPlant_plant, hd_eq c i hi]
    exact ⟨hd_mem, h.2.2.2.2.2.1⟩

/-- Identical-disturbance objective collapse for constant-across-scenarios trajectories when
scenario weights sum to `1`. -/
theorem multiStageObjective_ofPlant_const_eq [Fintype C] (S : StandardMPCProblem nx nu nd)
    (tree : ScenarioTree C Q nd) (hN : 0 < S.horizon) (hsum : ∑ c : C, tree.weight c = 1)
    (hd_eq : ∀ c i, i < S.horizon → tree.scenarioDisturbance c i = S.nominalDisturbance)
    (z : ℕ → EuclideanSpace ℝ (Fin nx)) (ν : ℕ → EuclideanSpace ℝ (Fin nu)) :
    multiStageObjective (MultiStageMPCProblem.ofPlant S.plant S.stageCost S.terminalCost
        (fun _ ↦ S.terminalSet) tree S.horizon) (fun _ ↦ z) (fun _ ↦ ν) =
      nominalObjective S z ν := by
  rw [multiStageObjective_of_pos (by simp [hN])]
  have hinner : ∀ c : C, S.terminalCost (z S.horizon) (tree.scenarioDisturbance c (S.horizon - 1)) +
      ∑ i ∈ Finset.range S.horizon, S.stageCost (z i) (ν i) (tree.scenarioDisturbance c i) =
      nominalObjective S z ν := fun c ↦ by
    rw [hd_eq c (S.horizon - 1) (Nat.sub_lt hN Nat.zero_lt_one), nominalObjective_def]
    congr 1; exact Finset.sum_congr rfl fun i hi ↦ by rw [hd_eq c i (Finset.mem_range.mp hi)]
  simp only [MultiStageMPCProblem.ofPlant_tree, MultiStageMPCProblem.ofPlant_terminalCost,
    MultiStageMPCProblem.ofPlant_horizon, MultiStageMPCProblem.ofPlant_stageCost]
  calc ∑ c : C, tree.weight c * (S.terminalCost (z S.horizon)
        (tree.scenarioDisturbance c (S.horizon - 1)) + ∑ i ∈ Finset.range S.horizon,
          S.stageCost (z i) (ν i) (tree.scenarioDisturbance c i))
      = ∑ c : C, tree.weight c * nominalObjective S z ν :=
        Finset.sum_congr rfl fun c _ ↦ by rw [hinner c]
    _ = nominalObjective S z ν := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Identical-disturbance value collapse: when all scenarios share `S.nominalDisturbance` and
nonnegative weights sum to `1`, `multiStageValue` equals `nominalValue S x₀`. -/
theorem multiStageValue_ofPlant_eq_nominalValue [Fintype C] (S : StandardMPCProblem nx nu nd)
    (tree : ScenarioTree C Q nd) (x₀ : EuclideanSpace ℝ (Fin nx)) (hw : ∀ c, 0 ≤ tree.weight c)
    (hsum : ∑ c : C, tree.weight c = 1)
    (hd_eq : ∀ c i, i < S.horizon → tree.scenarioDisturbance c i = S.nominalDisturbance)
    (hd_mem : S.nominalDisturbance ∈ Set.range tree.disturbanceParam)
    (hne : ∃ z ν, IsNominalFeasible S x₀ z ν)
    (hbdd : BddBelow {v : ℝ | ∃ z ν, IsNominalFeasible S x₀ z ν ∧ nominalObjective S z ν = v}) :
    multiStageValue (MultiStageMPCProblem.ofPlant S.plant S.stageCost S.terminalCost
        (fun _ ↦ S.terminalSet) tree S.horizon) x₀ = nominalValue S x₀ := by
  have hC : Nonempty C := by by_contra hneC; rw [not_nonempty_iff] at hneC; simp at hsum
  let P := MultiStageMPCProblem.ofPlant S.plant S.stageCost S.terminalCost
    (fun _ ↦ S.terminalSet) tree S.horizon
  have hsingle : ∀ {z : C → ℕ → EuclideanSpace ℝ (Fin nx)}
      {ν : C → ℕ → EuclideanSpace ℝ (Fin nu)},
      IsMultiStageFeasible P x₀ z ν → ∀ c : C, IsNominalFeasible S x₀ (z c) (ν c) := fun hf c ↦
    ⟨hf.1, hf.2.2.1 c, fun i hi ↦ by simpa [P, hd_eq c i hi] using hf.2.1 c i hi,
      hf.2.2.2.2.1 c, hf.2.2.2.2.2.1 c,
      by simpa [P, hd_eq c 0 hf.1] using (hf.2.2.2.2.2.2.1 c 0 hf.1).2, hf.2.2.2.2.2.2.2 c⟩
  have hP_obj : ∀ {z : C → ℕ → EuclideanSpace ℝ (Fin nx)}
      {ν : C → ℕ → EuclideanSpace ℝ (Fin nu)}, IsMultiStageFeasible P x₀ z ν →
      multiStageObjective P z ν = ∑ c : C, tree.weight c * nominalObjective S (z c) (ν c) := by
    intro z ν hf; rw [multiStageObjective_of_pos hf.1]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [P, MultiStageMPCProblem.ofPlant_tree, MultiStageMPCProblem.ofPlant_terminalCost,
      MultiStageMPCProblem.ofPlant_horizon, MultiStageMPCProblem.ofPlant_stageCost]
    rw [hd_eq c (S.horizon - 1) (Nat.sub_lt hf.1 Nat.zero_lt_one), nominalObjective_def]
    congr 2; exact Finset.sum_congr rfl fun i hi ↦ by rw [hd_eq c i (Finset.mem_range.mp hi)]
  obtain ⟨z₀, ν₀, hf₀⟩ := hne
  have hP_ne : ∃ z ν, IsMultiStageFeasible P x₀ z ν := ⟨fun _ ↦ z₀, fun _ ↦ ν₀,
    (isMultiStageFeasible_ofPlant_const_iff S tree hd_eq hd_mem z₀ ν₀).mpr hf₀⟩
  have hP_bdd : BddBelow
      {v : ℝ | ∃ z ν, IsMultiStageFeasible P x₀ z ν ∧ multiStageObjective P z ν = v} := by
    obtain ⟨B, hB⟩ := hbdd; refine ⟨B, fun _ ⟨z, ν, hf, hv⟩ ↦ ?_⟩; rw [← hv, hP_obj hf]
    calc B = ∑ c : C, tree.weight c * B := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun c _ ↦
        mul_le_mul_of_nonneg_left (hB ⟨z c, ν c, hsingle hf c, rfl⟩) (hw c)
  refine le_antisymm (le_nominalValue ⟨z₀, ν₀, hf₀⟩ fun z ν hf ↦
      (multiStageValue_le ((isMultiStageFeasible_ofPlant_const_iff S tree hd_eq hd_mem z ν).mpr
        hf) hP_bdd).trans_eq (multiStageObjective_ofPlant_const_eq S tree hf.1 hsum hd_eq z ν))
    (le_multiStageValue hP_ne fun z ν hf ↦ ?_)
  rw [hP_obj hf]
  calc nominalValue S x₀ = ∑ c : C, tree.weight c * nominalValue S x₀ := by
        rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun c _ ↦
      mul_le_mul_of_nonneg_left (nominalValue_le (hsingle hf c) hbdd) (hw c)

end MultiStageMPC

end Papers.arxiv_2305_19448
