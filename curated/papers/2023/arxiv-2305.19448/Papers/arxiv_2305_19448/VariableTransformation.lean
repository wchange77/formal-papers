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

public import Papers.arxiv_2305_19448.ScenarioTree

/-!
# Steady-State Variable Transformation and Adaptive-Horizon Multi-Stage MPC Family

Formalization of steady-state equilibrium pairs, variable transformations around scenario-specific
implicit references, the adaptive-horizon multi-stage MPC problem family, and its nominal
equivalent from Sections 4.1, 4.3, and 5 of Zawadi Mdoe, Dinesh Krishnamoorthy, and Johannes
Jäschke, *Stability Properties of the Adaptive Horizon Multi-Stage MPC* (`arXiv:2305.19448v1`,
`manuscript.tex`).

## Main declarations

- **Equilibrium pairs and steady-state assumption**: `IsStableEquilibriumPair`,
  `IsOptimalEquilibriumPair`, `HasSteadyStateSolutions`.
- **Variable transformation**: `transformedDynamics`, `transformedStageCost`,
  `transformedTerminalCost`, `transformedStateSet`, `transformedInputSet`,
  `transformedDynamics_zero_eq_zero`, `transformedStageCost_zero_eq_zero`,
  `transformedTerminalCost_zero_eq_zero`, `transformMultiStageProblem`,
  `isMultiStageFeasible_transform_iff`, `multiStageObjective_transform_eq`,
  `multiStageValue_transform_eq`, `isMultiStageOptimal_transform_iff`.
- **Adaptive-horizon problem family and nominal equivalent**: `MultiStageMPCProblem.withHorizon`,
  `adaptiveValue`, `adaptiveValue_le`, `le_adaptiveValue`, `adaptiveFeedback`,
  `adaptiveFeedback_spec`, `adaptiveFeedback_mem_inputSet`, `ScenarioTree.withNominalDisturbance`,
  `MultiStageMPCProblem.nominalEquivalent`, `exists_nonlinear_multiStage_witness_fin_two`.

## Source correspondence

- `manuscript.tex` (`arXiv:2305.19448v1`):
  - Section 4.1 (`\label{ass:steadystatesolution}`, `\label{eq:statetransformation}`–
    `\label{eq:terminalcosttransformation}`, lines 374–426): `IsStableEquilibriumPair`,
    `IsOptimalEquilibriumPair`, `HasSteadyStateSolutions`, `transformedDynamics`,
    `transformedStageCost`, `transformedTerminalCost`, `transformedStateSet`, `transformedInputSet`,
    `transformMultiStageProblem`, `isMultiStageFeasible_transform_iff`,
    `multiStageObjective_transform_eq`, `multiStageValue_transform_eq`,
    `isMultiStageOptimal_transform_iff`.
  - Section 4.3 (`\label{eq:AHscenarioNLPformulation}`, lines 512–530):
    `MultiStageMPCProblem.withHorizon`, `adaptiveValue`, `adaptiveFeedback`.
  - Section 5 (`\label{eq:AHscenarioNLPnominalequiv}`, lines 725–740):
    `ScenarioTree.withNominalDisturbance`, `MultiStageMPCProblem.nominalEquivalent`.

## Formalization Notes

- **Section 4.1 (`\label{eq:statetransformation}`–`\label{eq:terminalcosttransformation}`,
  lines 395–425 of `arXiv:2305.19448v1`)**: Eq. (4) writes $z_i^c = z_i^c - x_f^r$,
  $\nu_i^c = \nu_i^c - \nu_f^r$ for $\overline{z}_i^c, \overline{\nu}_i^c, u_f^r$; moreover, if
  $(x_f^r, u_f^r)$ varies across scenarios $r(c)$, shifting each scenario $c$ around its own leaf
  equilibrium admits no common transformed initial state $x_0 - x_f^{r(c)}$ and distorts NACs
  (`exists_distinct_equilibria_transform_mismatch`). Repaired theorems require shared
  `(x₀Eq, u₀Eq)`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_19448

/-! ## Section 4.1: Variable Transformation around Equilibrium Pairs -/

section VariableTransformation

variable {C Q : Type*} {nx nu nd : ℕ}

section Equilibrium

variable (plant : UncertainPlant nx nu nd)
  (stageCost : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
    EuclideanSpace ℝ (Fin nd) → ℝ) (d_r : EuclideanSpace ℝ (Fin nd))
  (xEq : EuclideanSpace ℝ (Fin nx)) (uEq : EuclideanSpace ℝ (Fin nu))

/-- State-input pair `(xEq, uEq) ∈ X × U` satisfying the steady-state equation
`xEq = plant.dynamics xEq uEq d_r` at parameter realization `d_r`. -/
def IsStableEquilibriumPair : Prop :=
  xEq ∈ plant.stateSet ∧ uEq ∈ plant.inputSet ∧ xEq = plant.dynamics xEq uEq d_r

/-- Unfolding identity for `IsStableEquilibriumPair`. -/
theorem isStableEquilibriumPair_def : IsStableEquilibriumPair plant d_r xEq uEq =
    (xEq ∈ plant.stateSet ∧ uEq ∈ plant.inputSet ∧ xEq = plant.dynamics xEq uEq d_r) := by rfl

@[simp, grind =] lemma isStableEquilibriumPair_iff :
    IsStableEquilibriumPair plant d_r xEq uEq ↔
      xEq ∈ plant.stateSet ∧ uEq ∈ plant.inputSet ∧ xEq = plant.dynamics xEq uEq d_r := by rfl

/-- Optimal steady-state equilibrium pair minimizing `stageCost · · d_r` over all stable
equilibrium pairs for `plant` at `d_r`. -/
def IsOptimalEquilibriumPair : Prop := IsStableEquilibriumPair plant d_r xEq uEq ∧
  ∀ x u, IsStableEquilibriumPair plant d_r x u → stageCost xEq uEq d_r ≤ stageCost x u d_r

/-- Unfolding identity for `IsOptimalEquilibriumPair`. -/
theorem isOptimalEquilibriumPair_def : IsOptimalEquilibriumPair plant stageCost d_r xEq uEq =
    (IsStableEquilibriumPair plant d_r xEq uEq ∧ ∀ x u,
      IsStableEquilibriumPair plant d_r x u → stageCost xEq uEq d_r ≤ stageCost x u d_r) := by rfl

@[simp, grind =] lemma isOptimalEquilibriumPair_iff :
    IsOptimalEquilibriumPair plant stageCost d_r xEq uEq ↔
      IsStableEquilibriumPair plant d_r xEq uEq ∧ ∀ x u,
        IsStableEquilibriumPair plant d_r x u → stageCost xEq uEq d_r ≤ stageCost x u d_r := by rfl

end Equilibrium

/-- Steady-state existence condition asserting that every parameter realization `dParam r` admits
an optimal equilibrium pair `(x_f^r, u_f^r)`. -/
def HasSteadyStateSolutions (plant : UncertainPlant nx nu nd)
    (stageCost : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nd) → ℝ)
    (dParam : Q → EuclideanSpace ℝ (Fin nd)) : Prop :=
  ∀ r : Q, ∃ xEq uEq, IsOptimalEquilibriumPair plant stageCost (dParam r) xEq uEq

/-- Unfolding identity for `HasSteadyStateSolutions`. -/
theorem hasSteadyStateSolutions_def (plant : UncertainPlant nx nu nd)
    (stageCost : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nd) → ℝ)
    (dParam : Q → EuclideanSpace ℝ (Fin nd)) :
    HasSteadyStateSolutions plant stageCost dParam =
      (∀ r : Q, ∃ xEq uEq, IsOptimalEquilibriumPair plant stageCost (dParam r) xEq uEq) := by rfl

@[simp, grind =] lemma hasSteadyStateSolutions_iff {plant : UncertainPlant nx nu nd}
    {stageCost : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nd) → ℝ}
    {dParam : Q → EuclideanSpace ℝ (Fin nd)} :
    HasSteadyStateSolutions plant stageCost dParam ↔
      ∀ r : Q, ∃ xEq uEq, IsOptimalEquilibriumPair plant stageCost (dParam r) xEq uEq := by rfl

section TransformedOps

variable (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
    EuclideanSpace ℝ (Fin nd) → EuclideanSpace ℝ (Fin nx))
  (ℓ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nd) → ℝ)
  (ψ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nd) → ℝ)
  (X : Set (EuclideanSpace ℝ (Fin nx))) (U : Set (EuclideanSpace ℝ (Fin nu)))
  (xEq : EuclideanSpace ℝ (Fin nx)) (uEq : EuclideanSpace ℝ (Fin nu))

/-- Shifted dynamics $\overline{f}(x, u, d) = f(x + x_f, u + u_f, d) - x_f$. -/
def transformedDynamics (x : EuclideanSpace ℝ (Fin nx)) (u : EuclideanSpace ℝ (Fin nu))
    (d : EuclideanSpace ℝ (Fin nd)) : EuclideanSpace ℝ (Fin nx) := f (x + xEq) (u + uEq) d - xEq

/-- Unfolding identity for `transformedDynamics`. -/
theorem transformedDynamics_def :
    transformedDynamics f xEq uEq = fun x u d ↦ f (x + xEq) (u + uEq) d - xEq := by rfl

@[simp, grind =] lemma transformedDynamics_apply (x : EuclideanSpace ℝ (Fin nx))
    (u : EuclideanSpace ℝ (Fin nu)) (d : EuclideanSpace ℝ (Fin nd)) :
    transformedDynamics f xEq uEq x u d = f (x + xEq) (u + uEq) d - xEq := by rfl

/-- Shifted stage cost $\overline{\ell}(x, u, d) = \ell(x + x_f, u + u_f, d) -
\ell(x_f, u_f, d)$. -/
def transformedStageCost (x : EuclideanSpace ℝ (Fin nx)) (u : EuclideanSpace ℝ (Fin nu))
    (d : EuclideanSpace ℝ (Fin nd)) : ℝ := ℓ (x + xEq) (u + uEq) d - ℓ xEq uEq d

/-- Unfolding identity for `transformedStageCost`. -/
theorem transformedStageCost_def :
    transformedStageCost ℓ xEq uEq = fun x u d ↦ ℓ (x + xEq) (u + uEq) d - ℓ xEq uEq d := by rfl

@[simp, grind =] lemma transformedStageCost_apply (x : EuclideanSpace ℝ (Fin nx))
    (u : EuclideanSpace ℝ (Fin nu)) (d : EuclideanSpace ℝ (Fin nd)) :
    transformedStageCost ℓ xEq uEq x u d = ℓ (x + xEq) (u + uEq) d - ℓ xEq uEq d := by rfl

/-- Shifted terminal cost $\overline{\psi}(x, d) = \psi(x + x_f, d) - \psi(x_f, d)$. -/
def transformedTerminalCost (x : EuclideanSpace ℝ (Fin nx)) (d : EuclideanSpace ℝ (Fin nd)) : ℝ :=
  ψ (x + xEq) d - ψ xEq d

/-- Unfolding identity for `transformedTerminalCost`. -/
theorem transformedTerminalCost_def :
    transformedTerminalCost ψ xEq = fun x d ↦ ψ (x + xEq) d - ψ xEq d := by rfl

@[simp, grind =] lemma transformedTerminalCost_apply (x : EuclideanSpace ℝ (Fin nx))
    (d : EuclideanSpace ℝ (Fin nd)) :
    transformedTerminalCost ψ xEq x d = ψ (x + xEq) d - ψ xEq d := by rfl

/-- Shifted state constraint set $\overline{\mathbb{X}} = \{x \mid x + x_f \in \mathbb{X}\}$. -/
def transformedStateSet : Set (EuclideanSpace ℝ (Fin nx)) := {x | x + xEq ∈ X}

/-- Unfolding identity for `transformedStateSet`. -/
theorem transformedStateSet_def : transformedStateSet X xEq = {x | x + xEq ∈ X} := by rfl

/-- Shifted input constraint set $\overline{\mathbb{U}} = \{u \mid u + u_f \in \mathbb{U}\}$. -/
def transformedInputSet : Set (EuclideanSpace ℝ (Fin nu)) := {u | u + uEq ∈ U}

/-- Unfolding identity for `transformedInputSet`. -/
theorem transformedInputSet_def : transformedInputSet U uEq = {u | u + uEq ∈ U} := by rfl

end TransformedOps

@[simp, grind =] lemma mem_transformedStateSet_iff {X : Set (EuclideanSpace ℝ (Fin nx))}
    {xEq x : EuclideanSpace ℝ (Fin nx)} : x ∈ transformedStateSet X xEq ↔ x + xEq ∈ X := by rfl

@[simp, grind =] lemma mem_transformedInputSet_iff {U : Set (EuclideanSpace ℝ (Fin nu))}
    {uEq u : EuclideanSpace ℝ (Fin nu)} : u ∈ transformedInputSet U uEq ↔ u + uEq ∈ U := by rfl

/-- At a stable equilibrium pair `(xEq, uEq)` for `d_r`, `transformedDynamics` vanishes at
`(0, 0, d_r)`. -/
theorem transformedDynamics_zero_eq_zero {plant : UncertainPlant nx nu nd}
    {d_r : EuclideanSpace ℝ (Fin nd)} {xEq : EuclideanSpace ℝ (Fin nx)}
    {uEq : EuclideanSpace ℝ (Fin nu)} (heq : IsStableEquilibriumPair plant d_r xEq uEq) :
    transformedDynamics plant.dynamics xEq uEq 0 0 d_r = 0 := by
  rw [transformedDynamics_apply, zero_add, zero_add, ← heq.2.2, sub_self]

/-- At the shifted origin `(0, 0)`, `transformedStageCost` vanishes identically. -/
theorem transformedStageCost_zero_eq_zero
    (ℓ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nd) → ℝ)
    (xEq : EuclideanSpace ℝ (Fin nx)) (uEq : EuclideanSpace ℝ (Fin nu))
    (d : EuclideanSpace ℝ (Fin nd)) : transformedStageCost ℓ xEq uEq 0 0 d = 0 := by
  simp [transformedStageCost_apply]

/-- At the shifted origin `0`, `transformedTerminalCost` vanishes identically. -/
theorem transformedTerminalCost_zero_eq_zero
    (ψ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nd) → ℝ)
    (xEq : EuclideanSpace ℝ (Fin nx)) (d : EuclideanSpace ℝ (Fin nd)) :
    transformedTerminalCost ψ xEq 0 d = 0 := by simp [transformedTerminalCost_apply]

section TransformProblem

variable (P : MultiStageMPCProblem C Q nx nu nd)
  (xEq : Q → EuclideanSpace ℝ (Fin nx)) (uEq : Q → EuclideanSpace ℝ (Fin nu))

/-- Transforms each scenario `c` of `P` around `(xEq r, uEq r)` where
`r := P.tree.leafRealization c`. -/
@[expose]
def transformMultiStageProblem : MultiStageMPCProblem C Q nx nu nd where
  plant := fun c ↦
    { dynamics := transformedDynamics (P.plant c).dynamics
        (xEq (P.tree.leafRealization c)) (uEq (P.tree.leafRealization c))
      stateSet := transformedStateSet (P.plant c).stateSet (xEq (P.tree.leafRealization c))
      inputSet := transformedInputSet (P.plant c).inputSet (uEq (P.tree.leafRealization c))
      disturbanceSet := (P.plant c).disturbanceSet }
  stageCost := fun c ↦ transformedStageCost (P.stageCost c)
    (xEq (P.tree.leafRealization c)) (uEq (P.tree.leafRealization c))
  terminalCost := fun c ↦
    transformedTerminalCost (P.terminalCost c) (xEq (P.tree.leafRealization c))
  terminalSet := fun c ↦ transformedStateSet (P.terminalSet c) (xEq (P.tree.leafRealization c))
  tree := P.tree
  horizon := P.horizon

/-- Unfolding identity for `transformMultiStageProblem`. -/
theorem transformMultiStageProblem_def : transformMultiStageProblem P xEq uEq =
    { plant := fun c ↦
        { dynamics := transformedDynamics (P.plant c).dynamics
            (xEq (P.tree.leafRealization c)) (uEq (P.tree.leafRealization c))
          stateSet := transformedStateSet (P.plant c).stateSet (xEq (P.tree.leafRealization c))
          inputSet := transformedInputSet (P.plant c).inputSet (uEq (P.tree.leafRealization c))
          disturbanceSet := (P.plant c).disturbanceSet }
      stageCost := fun c ↦ transformedStageCost (P.stageCost c)
        (xEq (P.tree.leafRealization c)) (uEq (P.tree.leafRealization c))
      terminalCost := fun c ↦
        transformedTerminalCost (P.terminalCost c) (xEq (P.tree.leafRealization c))
      terminalSet := fun c ↦ transformedStateSet (P.terminalSet c) (xEq (P.tree.leafRealization c))
      tree := P.tree, horizon := P.horizon } := rfl

@[simp, grind =] lemma transformMultiStageProblem_plant (c : C) :
    (transformMultiStageProblem P xEq uEq).plant c =
      { dynamics := transformedDynamics (P.plant c).dynamics
          (xEq (P.tree.leafRealization c)) (uEq (P.tree.leafRealization c))
        stateSet := transformedStateSet (P.plant c).stateSet (xEq (P.tree.leafRealization c))
        inputSet := transformedInputSet (P.plant c).inputSet (uEq (P.tree.leafRealization c))
        disturbanceSet := (P.plant c).disturbanceSet } := rfl
@[simp, grind =] lemma transformMultiStageProblem_stageCost (c : C) :
    (transformMultiStageProblem P xEq uEq).stageCost c = transformedStageCost (P.stageCost c)
      (xEq (P.tree.leafRealization c)) (uEq (P.tree.leafRealization c)) := rfl
@[simp, grind =] lemma transformMultiStageProblem_terminalCost (c : C) :
    (transformMultiStageProblem P xEq uEq).terminalCost c =
      transformedTerminalCost (P.terminalCost c) (xEq (P.tree.leafRealization c)) := rfl
@[simp, grind =] lemma transformMultiStageProblem_terminalSet (c : C) :
    (transformMultiStageProblem P xEq uEq).terminalSet c =
      transformedStateSet (P.terminalSet c) (xEq (P.tree.leafRealization c)) := rfl
@[simp, grind =] lemma transformMultiStageProblem_tree :
    (transformMultiStageProblem P xEq uEq).tree = P.tree := rfl
@[simp, grind =] lemma transformMultiStageProblem_horizon :
    (transformMultiStageProblem P xEq uEq).horizon = P.horizon := rfl

end TransformProblem

section TransformTheorems

variable (P : MultiStageMPCProblem C Q nx nu nd)
  (xEq : Q → EuclideanSpace ℝ (Fin nx)) (uEq : Q → EuclideanSpace ℝ (Fin nu))

/-- Exact feasibility equivalence under `transformMultiStageProblem` when all realized scenarios
share a common equilibrium `(x₀Eq, u₀Eq)`. -/
theorem isMultiStageFeasible_transform_iff (x₀ : EuclideanSpace ℝ (Fin nx))
    {x₀Eq : EuclideanSpace ℝ (Fin nx)} {u₀Eq : EuclideanSpace ℝ (Fin nu)}
    (hxEq : ∀ c, xEq (P.tree.leafRealization c) = x₀Eq)
    (huEq : ∀ c, uEq (P.tree.leafRealization c) = u₀Eq)
    (z : C → ℕ → EuclideanSpace ℝ (Fin nx)) (ν : C → ℕ → EuclideanSpace ℝ (Fin nu)) :
    IsMultiStageFeasible (transformMultiStageProblem P xEq uEq) (x₀ - x₀Eq)
        (fun c i ↦ z c i - xEq (P.tree.leafRealization c))
        (fun c i ↦ ν c i - uEq (P.tree.leafRealization c)) ↔ IsMultiStageFeasible P x₀ z ν := by
  simp only [isMultiStageFeasible_iff, transformMultiStageProblem_horizon,
    transformMultiStageProblem_plant, transformMultiStageProblem_tree,
    transformMultiStageProblem_terminalSet, transformedDynamics_apply, mem_transformedStateSet_iff,
    mem_transformedInputSet_iff, sub_add_cancel, sub_left_inj, hxEq, huEq]

/-- Exact objective shift identity under `transformMultiStageProblem` for arbitrary `(xEq, uEq)`. -/
theorem multiStageObjective_transform_eq [Fintype C]
    (z : C → ℕ → EuclideanSpace ℝ (Fin nx)) (ν : C → ℕ → EuclideanSpace ℝ (Fin nu)) :
    multiStageObjective (transformMultiStageProblem P xEq uEq)
        (fun c i ↦ z c i - xEq (P.tree.leafRealization c))
        (fun c i ↦ ν c i - uEq (P.tree.leafRealization c)) =
      multiStageObjective P z ν - multiStageObjective P
        (fun c _ ↦ xEq (P.tree.leafRealization c)) (fun c _ ↦ uEq (P.tree.leafRealization c)) := by
  by_cases hN : 0 < P.horizon
  · rw [multiStageObjective_of_pos (by simp [hN]), multiStageObjective_of_pos hN,
      multiStageObjective_of_pos hN]
    simp only [transformMultiStageProblem_tree, transformMultiStageProblem_terminalCost,
      transformMultiStageProblem_horizon, transformMultiStageProblem_stageCost,
      transformedTerminalCost_apply, transformedStageCost_apply, sub_add_cancel]
    simp_rw [Finset.sum_sub_distrib, sub_add_sub_comm, mul_sub, Finset.sum_sub_distrib]
  · have hN0 : P.horizon = 0 := Nat.eq_zero_of_not_pos hN
    rw [multiStageObjective_zero (by simp [hN0]), multiStageObjective_zero hN0,
      multiStageObjective_zero hN0, sub_zero]

/-- Exact optimal-value shift identity under `transformMultiStageProblem`, guarded by feasibility
and `BddBelow`. -/
theorem multiStageValue_transform_eq [Fintype C] (x₀ : EuclideanSpace ℝ (Fin nx))
    {x₀Eq : EuclideanSpace ℝ (Fin nx)} {u₀Eq : EuclideanSpace ℝ (Fin nu)}
    (hxEq : ∀ c, xEq (P.tree.leafRealization c) = x₀Eq)
    (huEq : ∀ c, uEq (P.tree.leafRealization c) = u₀Eq)
    (hne : ∃ z ν, IsMultiStageFeasible P x₀ z ν) (hbdd : BddBelow
      {v : ℝ | ∃ z ν, IsMultiStageFeasible P x₀ z ν ∧ multiStageObjective P z ν = v}) :
    multiStageValue (transformMultiStageProblem P xEq uEq) (x₀ - x₀Eq) = multiStageValue P x₀ -
      multiStageObjective P (fun c _ ↦ xEq (P.tree.leafRealization c))
        (fun c _ ↦ uEq (P.tree.leafRealization c)) := by
  let P' := transformMultiStageProblem P xEq uEq
  let C_shift := multiStageObjective P
    (fun c _ ↦ xEq (P.tree.leafRealization c)) (fun c _ ↦ uEq (P.tree.leafRealization c))
  have hadd_f : ∀ z' ν', IsMultiStageFeasible P' (x₀ - x₀Eq) z' ν' ↔ IsMultiStageFeasible P x₀
      (fun c i ↦ z' c i + xEq (P.tree.leafRealization c))
      (fun c i ↦ ν' c i + uEq (P.tree.leafRealization c)) := fun z' ν' ↦ by
    simpa only [add_sub_cancel_right] using isMultiStageFeasible_transform_iff P xEq uEq x₀ hxEq
      huEq (fun c i ↦ z' c i + xEq (P.tree.leafRealization c))
      (fun c i ↦ ν' c i + uEq (P.tree.leafRealization c))
  have hadd_o : ∀ z' ν', multiStageObjective P' z' ν' = multiStageObjective P
      (fun c i ↦ z' c i + xEq (P.tree.leafRealization c))
      (fun c i ↦ ν' c i + uEq (P.tree.leafRealization c)) - C_shift := fun z' ν' ↦ by
    simpa only [add_sub_cancel_right] using multiStageObjective_transform_eq P xEq uEq
      (fun c i ↦ z' c i + xEq (P.tree.leafRealization c))
      (fun c i ↦ ν' c i + uEq (P.tree.leafRealization c))
  obtain ⟨z₀, ν₀, hf₀⟩ := hne
  have hne' : ∃ z' ν', IsMultiStageFeasible P' (x₀ - x₀Eq) z' ν' :=
    ⟨_, _, (isMultiStageFeasible_transform_iff P xEq uEq x₀ hxEq huEq z₀ ν₀).mpr hf₀⟩
  have hbdd' : BddBelow {v : ℝ | ∃ z' ν', IsMultiStageFeasible P' (x₀ - x₀Eq) z' ν' ∧
      multiStageObjective P' z' ν' = v} := by
    obtain ⟨B, hB⟩ := hbdd; refine ⟨B - C_shift, fun _ ⟨z', ν', hf', hv'⟩ ↦ ?_⟩
    rw [← hv', hadd_o]; linarith [hB ⟨_, _, (hadd_f z' ν').mp hf', rfl⟩]
  refine le_antisymm ?_ ?_
  · rw [le_sub_iff_add_le]; refine le_multiStageValue ⟨z₀, ν₀, hf₀⟩ fun z ν hf ↦ ?_
    have hle := multiStageValue_le
      ((isMultiStageFeasible_transform_iff P xEq uEq x₀ hxEq huEq z ν).mpr hf) hbdd'
    rw [multiStageObjective_transform_eq] at hle; linarith
  · refine le_multiStageValue hne' fun z' ν' hf' ↦ ?_
    have hle := multiStageValue_le ((hadd_f z' ν').mp hf') hbdd; rw [hadd_o]; linarith

/-- Optimality equivalence under `transformMultiStageProblem`, guarded by `BddBelow`. -/
theorem isMultiStageOptimal_transform_iff [Fintype C] (x₀ : EuclideanSpace ℝ (Fin nx))
    {x₀Eq : EuclideanSpace ℝ (Fin nx)} {u₀Eq : EuclideanSpace ℝ (Fin nu)}
    (hxEq : ∀ c, xEq (P.tree.leafRealization c) = x₀Eq)
    (huEq : ∀ c, uEq (P.tree.leafRealization c) = u₀Eq) (hbdd : BddBelow
      {v : ℝ | ∃ z₁ ν₁, IsMultiStageFeasible P x₀ z₁ ν₁ ∧ multiStageObjective P z₁ ν₁ = v})
    (z : C → ℕ → EuclideanSpace ℝ (Fin nx)) (ν : C → ℕ → EuclideanSpace ℝ (Fin nu)) :
    IsMultiStageOptimal (transformMultiStageProblem P xEq uEq) (x₀ - x₀Eq)
        (fun c i ↦ z c i - xEq (P.tree.leafRealization c))
        (fun c i ↦ ν c i - uEq (P.tree.leafRealization c)) ↔ IsMultiStageOptimal P x₀ z ν := by
  have hfeas := isMultiStageFeasible_transform_iff P xEq uEq x₀ hxEq huEq z ν
  have hobj := multiStageObjective_transform_eq P xEq uEq z ν
  rw [isMultiStageOptimal_iff, isMultiStageOptimal_iff]
  refine ⟨fun ⟨hf', heq'⟩ ↦ ⟨hfeas.mp hf', ?_⟩, fun ⟨hf, heq⟩ ↦ ⟨hfeas.mpr hf, ?_⟩⟩
  · linarith [hobj, heq',
      multiStageValue_transform_eq P xEq uEq x₀ hxEq huEq ⟨z, ν, hfeas.mp hf'⟩ hbdd]
  · linarith [hobj, heq, multiStageValue_transform_eq P xEq uEq x₀ hxEq huEq ⟨z, ν, hf⟩ hbdd]

end TransformTheorems

end VariableTransformation

/-! ## Section 4.3 & Nominal Equivalent: Adaptive-Horizon Multi-Stage MPC Family -/

section AdaptiveHorizon

variable {C Q : Type*} {nx nu nd : ℕ}

section WithHorizon

variable (P : MultiStageMPCProblem C Q nx nu nd) (N : ℕ)

/-- Updates the prediction horizon of a `MultiStageMPCProblem` to `N`. -/
@[expose]
def MultiStageMPCProblem.withHorizon : MultiStageMPCProblem C Q nx nu nd := { P with horizon := N }

/-- Unfolding identity for `MultiStageMPCProblem.withHorizon`. -/
theorem MultiStageMPCProblem.withHorizon_def : P.withHorizon N = { P with horizon := N } := rfl

@[simp, grind =] lemma MultiStageMPCProblem.withHorizon_plant :
    (P.withHorizon N).plant = P.plant := rfl
@[simp, grind =] lemma MultiStageMPCProblem.withHorizon_stageCost :
    (P.withHorizon N).stageCost = P.stageCost := rfl
@[simp, grind =] lemma MultiStageMPCProblem.withHorizon_terminalCost :
    (P.withHorizon N).terminalCost = P.terminalCost := rfl
@[simp, grind =] lemma MultiStageMPCProblem.withHorizon_terminalSet :
    (P.withHorizon N).terminalSet = P.terminalSet := rfl
@[simp, grind =] lemma MultiStageMPCProblem.withHorizon_tree :
    (P.withHorizon N).tree = P.tree := rfl
@[simp, grind =] lemma MultiStageMPCProblem.withHorizon_horizon :
    (P.withHorizon N).horizon = N := rfl
@[simp, grind =] lemma MultiStageMPCProblem.withHorizon_withHorizon (N₂ : ℕ) :
    (P.withHorizon N).withHorizon N₂ = P.withHorizon N₂ := rfl
@[simp, grind =] lemma MultiStageMPCProblem.withHorizon_self : P.withHorizon P.horizon = P := rfl

end WithHorizon

section NominalEquivalent

/-- Replaces all scenario disturbance trajectories in `tree` by a constant nominal parameter
`d₀`. -/
@[expose]
def ScenarioTree.withNominalDisturbance (tree : ScenarioTree C Q nd)
    (d₀ : EuclideanSpace ℝ (Fin nd)) : ScenarioTree C Q nd :=
  { tree with scenarioDisturbance := fun _ _ ↦ d₀ }

/-- Unfolding identity for `ScenarioTree.withNominalDisturbance`. -/
theorem ScenarioTree.withNominalDisturbance_def (tree : ScenarioTree C Q nd)
    (d₀ : EuclideanSpace ℝ (Fin nd)) :
    tree.withNominalDisturbance d₀ = { tree with scenarioDisturbance := fun _ _ ↦ d₀ } := rfl

@[simp, grind =] lemma ScenarioTree.withNominalDisturbance_weight (tree : ScenarioTree C Q nd)
    (d₀ : EuclideanSpace ℝ (Fin nd)) : (tree.withNominalDisturbance d₀).weight = tree.weight := rfl
@[simp, grind =] lemma ScenarioTree.withNominalDisturbance_disturbanceParam
    (tree : ScenarioTree C Q nd) (d₀ : EuclideanSpace ℝ (Fin nd)) :
    (tree.withNominalDisturbance d₀).disturbanceParam = tree.disturbanceParam := rfl
@[simp, grind =] lemma ScenarioTree.withNominalDisturbance_scenarioDisturbance
    (tree : ScenarioTree C Q nd) (d₀ : EuclideanSpace ℝ (Fin nd)) (c : C) (i : ℕ) :
    (tree.withNominalDisturbance d₀).scenarioDisturbance c i = d₀ := rfl
@[simp, grind =] lemma ScenarioTree.withNominalDisturbance_leafRealization
    (tree : ScenarioTree C Q nd) (d₀ : EuclideanSpace ℝ (Fin nd)) :
    (tree.withNominalDisturbance d₀).leafRealization = tree.leafRealization := rfl
@[simp, grind =] lemma ScenarioTree.withNominalDisturbance_robustHorizon
    (tree : ScenarioTree C Q nd) (d₀ : EuclideanSpace ℝ (Fin nd)) :
    (tree.withNominalDisturbance d₀).robustHorizon = tree.robustHorizon := rfl

/-- Nominal equivalent multi-stage MPC problem obtained by setting $d_i^c = d^0$ across all
scenarios and stages. -/
@[expose]
def MultiStageMPCProblem.nominalEquivalent (P : MultiStageMPCProblem C Q nx nu nd)
    (d₀ : EuclideanSpace ℝ (Fin nd)) : MultiStageMPCProblem C Q nx nu nd :=
  { P with tree := P.tree.withNominalDisturbance d₀ }

/-- Unfolding identity for `MultiStageMPCProblem.nominalEquivalent`. -/
theorem MultiStageMPCProblem.nominalEquivalent_def (P : MultiStageMPCProblem C Q nx nu nd)
    (d₀ : EuclideanSpace ℝ (Fin nd)) :
    P.nominalEquivalent d₀ = { P with tree := P.tree.withNominalDisturbance d₀ } := rfl

@[simp, grind =] lemma MultiStageMPCProblem.nominalEquivalent_plant
    (P : MultiStageMPCProblem C Q nx nu nd) (d₀ : EuclideanSpace ℝ (Fin nd)) :
    (P.nominalEquivalent d₀).plant = P.plant := rfl
@[simp, grind =] lemma MultiStageMPCProblem.nominalEquivalent_stageCost
    (P : MultiStageMPCProblem C Q nx nu nd) (d₀ : EuclideanSpace ℝ (Fin nd)) :
    (P.nominalEquivalent d₀).stageCost = P.stageCost := rfl
@[simp, grind =] lemma MultiStageMPCProblem.nominalEquivalent_terminalCost
    (P : MultiStageMPCProblem C Q nx nu nd) (d₀ : EuclideanSpace ℝ (Fin nd)) :
    (P.nominalEquivalent d₀).terminalCost = P.terminalCost := rfl
@[simp, grind =] lemma MultiStageMPCProblem.nominalEquivalent_terminalSet
    (P : MultiStageMPCProblem C Q nx nu nd) (d₀ : EuclideanSpace ℝ (Fin nd)) :
    (P.nominalEquivalent d₀).terminalSet = P.terminalSet := rfl
@[simp, grind =] lemma MultiStageMPCProblem.nominalEquivalent_tree
    (P : MultiStageMPCProblem C Q nx nu nd) (d₀ : EuclideanSpace ℝ (Fin nd)) :
    (P.nominalEquivalent d₀).tree = P.tree.withNominalDisturbance d₀ := rfl
@[simp, grind =] lemma MultiStageMPCProblem.nominalEquivalent_horizon
    (P : MultiStageMPCProblem C Q nx nu nd) (d₀ : EuclideanSpace ℝ (Fin nd)) :
    (P.nominalEquivalent d₀).horizon = P.horizon := rfl
@[simp, grind =] lemma MultiStageMPCProblem.nominalEquivalent_withHorizon
    (P : MultiStageMPCProblem C Q nx nu nd) (d₀ : EuclideanSpace ℝ (Fin nd)) (N : ℕ) :
    (P.nominalEquivalent d₀).withHorizon N = (P.withHorizon N).nominalEquivalent d₀ := rfl

end NominalEquivalent

section AdaptiveAPIs

variable [Fintype C] (P : MultiStageMPCProblem C Q nx nu nd) (N : ℕ)
  (x₀ : EuclideanSpace ℝ (Fin nx))

/-- Adaptive-horizon multi-stage MPC optimal value $V^{\mathrm{ahm}}_N(x_0)$ evaluated at `N`. -/
noncomputable def adaptiveValue : ℝ := multiStageValue (P.withHorizon N) x₀

/-- Unfolding identity for `adaptiveValue`. -/
theorem adaptiveValue_def : adaptiveValue P N x₀ = multiStageValue (P.withHorizon N) x₀ := by rfl

@[simp, grind =] lemma adaptiveValue_horizon_self :
    adaptiveValue P P.horizon x₀ = multiStageValue P x₀ := by simp [adaptiveValue_def]

/-- Adaptive-horizon receding-horizon feedback law $\kappa_N(x_0) = \nu_{0|k}^\star$ at horizon
`N`. -/
noncomputable def adaptiveFeedback [Nonempty C] : EuclideanSpace ℝ (Fin nu) :=
  multiStageFeedback (P.withHorizon N) x₀

/-- Unfolding identity for `adaptiveFeedback`. -/
theorem adaptiveFeedback_def [Nonempty C] :
    adaptiveFeedback P N x₀ = multiStageFeedback (P.withHorizon N) x₀ := by rfl

end AdaptiveAPIs

/-- Upper bound on `adaptiveValue` from horizon-`N` feasibility and `BddBelow`. -/
theorem adaptiveValue_le [Fintype C] {P : MultiStageMPCProblem C Q nx nu nd} {N : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin nx)} {z : C → ℕ → EuclideanSpace ℝ (Fin nx)}
    {ν : C → ℕ → EuclideanSpace ℝ (Fin nu)} (hf : IsMultiStageFeasible (P.withHorizon N) x₀ z ν)
    (hbdd : BddBelow {v : ℝ | ∃ z' ν', IsMultiStageFeasible (P.withHorizon N) x₀ z' ν' ∧
      multiStageObjective (P.withHorizon N) z' ν' = v}) :
    adaptiveValue P N x₀ ≤ multiStageObjective (P.withHorizon N) z ν := multiStageValue_le hf hbdd

/-- Lower bound on `adaptiveValue` from nonemptiness and a uniform objective lower bound. -/
theorem le_adaptiveValue [Fintype C] {P : MultiStageMPCProblem C Q nx nu nd} {N : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin nx)} {c : ℝ}
    (hne : ∃ z ν, IsMultiStageFeasible (P.withHorizon N) x₀ z ν)
    (hlb : ∀ z ν, IsMultiStageFeasible (P.withHorizon N) x₀ z ν →
      c ≤ multiStageObjective (P.withHorizon N) z ν) :
    c ≤ adaptiveValue P N x₀ := le_multiStageValue hne hlb

/-- Optimal-solution extraction for `adaptiveFeedback`. -/
theorem adaptiveFeedback_spec [Fintype C] [Nonempty C] {P : MultiStageMPCProblem C Q nx nu nd}
    {N : ℕ} {x₀ : EuclideanSpace ℝ (Fin nx)}
    (hopt : ∃ z ν, IsMultiStageOptimal (P.withHorizon N) x₀ z ν) :
    ∃ z ν, IsMultiStageOptimal (P.withHorizon N) x₀ z ν ∧
      ∀ c, ν c 0 = adaptiveFeedback P N x₀ := by
  simpa only [adaptiveFeedback_def] using multiStageFeedback_spec hopt

/-- Input-constraint membership for `adaptiveFeedback`. -/
theorem adaptiveFeedback_mem_inputSet [Fintype C] [Nonempty C]
    {P : MultiStageMPCProblem C Q nx nu nd} {N : ℕ} {x₀ : EuclideanSpace ℝ (Fin nx)}
    (hopt : ∃ z ν, IsMultiStageOptimal (P.withHorizon N) x₀ z ν) (c : C) :
    adaptiveFeedback P N x₀ ∈ (P.plant c).inputSet := by
  simpa only [adaptiveFeedback_def, MultiStageMPCProblem.withHorizon_plant] using
    multiStageFeedback_mem_inputSet hopt c

end AdaptiveHorizon

/-! ## Concrete `Fin 2` Non-Vacuity Witness -/

section Witnesses

private noncomputable def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ if i = 0 then a else b

private noncomputable def vec1 (a : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ a

/-- Concrete `Fin 2` non-vacuity witness (`nx = 2, nu = 1, nd = 1`) exhibiting a nonlinear plant,
a 2-scenario tree with distinct parameter realizations and nonzero common optimal equilibrium
`(xEq₀, uEq₀) ≠ (0, 0)` satisfying `HasSteadyStateSolutions`, feasible branching trajectories from
`x₀ ≠ xEq₀` at `N = 1, 2`, nontrivial equilibrium shift equivalence with nonzero objective shift,
and `adaptiveValue` finiteness. -/
theorem exists_nonlinear_multiStage_witness_fin_two :
    ∃ (P : MultiStageMPCProblem (Fin 2) (Fin 2) 2 1 1)
      (x₀ xEq₀ : EuclideanSpace ℝ (Fin 2)) (uEq₀ : EuclideanSpace ℝ (Fin 1))
      (z : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 2)) (ν : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 1)),
      (P.plant 0).dynamics ((2 : ℝ) • (x₀ - xEq₀) + xEq₀) uEq₀ (P.tree.disturbanceParam 0) 0 -
          (P.plant 0).dynamics xEq₀ uEq₀ (P.tree.disturbanceParam 0) 0 ≠
        2 * ((P.plant 0).dynamics x₀ uEq₀ (P.tree.disturbanceParam 0) 0 -
          (P.plant 0).dynamics xEq₀ uEq₀ (P.tree.disturbanceParam 0) 0) ∧
      xEq₀ ≠ 0 ∧ uEq₀ ≠ 0 ∧ x₀ ≠ xEq₀ ∧
      P.tree.disturbanceParam 0 ≠ P.tree.disturbanceParam 1 ∧
      HasSteadyStateSolutions (P.plant 0) (P.stageCost 0) P.tree.disturbanceParam ∧
      (∀ r : Fin 2, IsOptimalEquilibriumPair (P.plant 0) (P.stageCost 0)
        (P.tree.disturbanceParam r) xEq₀ uEq₀) ∧
      IsFullyBranchedTree P.tree 1 ∧ HasConstantTailAfterRobustHorizon P.tree 2 ∧
      IsMultiStageFeasible (P.withHorizon 1) x₀ z ν ∧
      IsMultiStageFeasible (P.withHorizon 2) x₀ z ν ∧ z 0 1 ≠ z 1 1 ∧
      IsMultiStageFeasible
        (transformMultiStageProblem (P.withHorizon 1) (fun _ ↦ xEq₀) (fun _ ↦ uEq₀))
        (x₀ - xEq₀) (fun c i ↦ z c i - xEq₀) (fun c i ↦ ν c i - uEq₀) ∧
      multiStageObjective
        (transformMultiStageProblem (P.withHorizon 1) (fun _ ↦ xEq₀) (fun _ ↦ uEq₀))
        (fun c i ↦ z c i - xEq₀) (fun c i ↦ ν c i - uEq₀) =
        multiStageObjective (P.withHorizon 1) z ν - 2 ∧
      (2 ≤ adaptiveValue P 1 x₀ ∧
        adaptiveValue P 1 x₀ ≤ multiStageObjective (P.withHorizon 1) z ν) ∧
      (3 ≤ adaptiveValue P 2 x₀ ∧
        adaptiveValue P 2 x₀ ≤ multiStageObjective (P.withHorizon 2) z ν) := by
  let xEq₀ := vec2 1 0; let uEq₀ := vec1 1; let d0 := vec1 1; let d1 := vec1 2; let x₀ := vec2 1 1
  let plant : UncertainPlant 2 1 1 :=
    { dynamics := fun x u d ↦ vec2 (1 + (1 / 2) * (x 0 - 1) + (1 / 4) * (x 1) ^ 2 * d 0)
        ((1 / 2) * x 1 + (u 0 - 1) + (1 / 4) * (x 0 - 1) ^ 2 * d 0)
      stateSet := {x | |x 0 - 1| ≤ 2 ∧ |x 1| ≤ 2}
      inputSet := {u | |u 0 - 1| ≤ 2}, disturbanceSet := {d | 0 ≤ d 0 ∧ d 0 ≤ 3} }
  let stageCost := fun (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1))
      (_ : EuclideanSpace ℝ (Fin 1)) ↦ ‖x - xEq₀‖ ^ 2 + ‖u - uEq₀‖ ^ 2 + 1
  let terminalCost := fun (x : EuclideanSpace ℝ (Fin 2)) (_ : EuclideanSpace ℝ (Fin 1)) ↦
    ‖x - xEq₀‖ ^ 2 + 1
  let tree : ScenarioTree (Fin 2) (Fin 2) 1 :=
    { weight := fun _ ↦ 1 / 2, disturbanceParam := fun r ↦ if r = 0 then d0 else d1
      scenarioDisturbance := fun c _ ↦ if c = 0 then d0 else d1
      leafRealization := id, robustHorizon := 1 }
  let P := MultiStageMPCProblem.ofPlant plant stageCost terminalCost
    (fun _ ↦ {x | |x 0 - 1| ≤ 1 ∧ |x 1| ≤ 1}) tree 1
  let ν : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ uEq₀
  let z : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun c i ↦ plant.rollout x₀ (ν c) (tree.scenarioDisturbance c) i
  have hz10 : z 0 1 = vec2 (5 / 4) (1 / 2) := by
    simp only [z, UncertainPlant.rollout_succ, UncertainPlant.rollout_zero]
    ext i; fin_cases i <;> simp [plant, x₀, ν, uEq₀, tree, d0, vec2, vec1]; norm_num
  have hz11 : z 1 1 = vec2 (3 / 2) (1 / 2) := by
    simp only [z, UncertainPlant.rollout_succ, UncertainPlant.rollout_zero]
    ext i; fin_cases i <;> simp [plant, x₀, ν, uEq₀, tree, d1, vec2, vec1]; norm_num
  have hz20 : z 0 2 = vec2 (19 / 16) (17 / 64) := by
    simp only [z, UncertainPlant.rollout_succ, UncertainPlant.rollout_zero]
    ext i; fin_cases i <;> simp [plant, x₀, ν, uEq₀, tree, d0, vec2, vec1] <;> norm_num
  have hz21 : z 1 2 = vec2 (11 / 8) (3 / 8) := by
    simp only [z, UncertainPlant.rollout_succ, UncertainPlant.rollout_zero]
    ext i; fin_cases i <;> simp [plant, x₀, ν, uEq₀, tree, d1, vec2, vec1] <;> norm_num
  have hf_le : ∀ N : ℕ, 0 < N → N ≤ 2 → IsMultiStageFeasible (P.withHorizon N) x₀ z ν :=
    fun N hN0 hN2 ↦ (isMultiStageFeasible_iff _ _ _ _).mpr
      ⟨hN0, fun c i _ ↦ by simp [z, P], fun _ ↦ by simp [z], fun _ _ _ _ _ ↦ rfl,
      fun c i hi ↦ by
        simp only [MultiStageMPCProblem.withHorizon_horizon] at hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · simp [z, P, plant, x₀, vec2]
        · fin_cases c <;> simp [hz10, hz11, P, plant, vec2] <;> norm_num
        · fin_cases c <;> simp [hz20, hz21, P, plant, vec2] <;> norm_num,
      fun _ _ _ ↦ by simp [ν, P, plant, uEq₀, vec1],
      fun c _ _ ↦ by
        fin_cases c <;> [exact ⟨⟨0, by simp [P, tree]⟩, by simp [P, plant, tree, d0, vec1]⟩;
          exact ⟨⟨1, by simp [P, tree]⟩, by simp [P, plant, tree, d1, vec1]; norm_num⟩],
      fun c ↦ by
        simp only [MultiStageMPCProblem.withHorizon_horizon]
        rcases (by omega : N = 1 ∨ N = 2) with rfl | rfl <;>
          fin_cases c <;> simp [P, hz10, hz11, hz20, hz21, vec2] <;> norm_num⟩
  have hf1 := hf_le 1 Nat.zero_lt_one (by norm_num)
  have hf2 := hf_le 2 (by norm_num) le_rfl
  have hlb : ∀ (N : ℕ) (hN : 0 < N) z' ν',
      (N : ℝ) + 1 ≤ multiStageObjective (P.withHorizon N) z' ν' := fun N hN z' ν' ↦ by
    rw [multiStageObjective_of_pos (by simp [hN])]
    have hinner : ∀ c : Fin 2, (N : ℝ) + 1 ≤ P.terminalCost c (z' c N)
        (P.tree.scenarioDisturbance c (N - 1)) + ∑ i ∈ Finset.range N,
        P.stageCost c (z' c i) (ν' c i) (P.tree.scenarioDisturbance c i) := fun c ↦ by
      have hterm : 1 ≤ P.terminalCost c (z' c N) (P.tree.scenarioDisturbance c (N - 1)) := by
        simp only [P, MultiStageMPCProblem.ofPlant_terminalCost, terminalCost]
        linarith [sq_nonneg ‖z' c N - xEq₀‖]
      have hsum : (N : ℝ) ≤ ∑ i ∈ Finset.range N, P.stageCost c (z' c i) (ν' c i)
          (P.tree.scenarioDisturbance c i) := (by simp : (N : ℝ) = ∑ _ ∈ Finset.range N,
          (1 : ℝ)).trans_le <| Finset.sum_le_sum fun i _ ↦ by
        simp only [P, MultiStageMPCProblem.ofPlant_stageCost, stageCost]
        linarith [sq_nonneg ‖z' c i - xEq₀‖, sq_nonneg ‖ν' c i - uEq₀‖]
      linarith
    calc (N : ℝ) + 1 = ∑ c : Fin 2, P.tree.weight c * ((N : ℝ) + 1) := by simp [P, tree]
      _ ≤ _ := Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hinner c) (by simp [P, tree])
  have hlb1 : ∀ z' ν', IsMultiStageFeasible (P.withHorizon 1) x₀ z' ν' →
      2 ≤ multiStageObjective (P.withHorizon 1) z' ν' := fun z' ν' _ ↦
    by have h := hlb 1 Nat.zero_lt_one z' ν'; norm_num at h; exact h
  have hlb2 : ∀ z' ν', IsMultiStageFeasible (P.withHorizon 2) x₀ z' ν' →
      3 ≤ multiStageObjective (P.withHorizon 2) z' ν' := fun z' ν' _ ↦
    by have h := hlb 2 (by norm_num) z' ν'; norm_num at h; exact h
  have hc2 : ∀ {u v : EuclideanSpace ℝ (Fin 2)} i, u i ≠ v i → u ≠ v := fun _ h heq ↦ h (heq ▸ rfl)
  have hc1 : ∀ {u v : EuclideanSpace ℝ (Fin 1)}, u 0 ≠ v 0 → u ≠ v := fun h heq ↦ h (heq ▸ rfl)
  have heq_opt : ∀ r : Fin 2,
      IsOptimalEquilibriumPair (P.plant 0) (P.stageCost 0) (P.tree.disturbanceParam r) xEq₀ uEq₀ :=
    fun r ↦ ⟨⟨by simp [P, plant, xEq₀, vec2], by simp [P, plant, uEq₀, vec1], by
      ext i; fin_cases i <;> simp [P, plant, xEq₀, uEq₀, vec2, vec1]⟩, fun x u _ ↦ by
      simp only [P, MultiStageMPCProblem.ofPlant_stageCost, stageCost, sub_self, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      linarith [sq_nonneg ‖x - xEq₀‖, sq_nonneg ‖u - uEq₀‖]⟩
  refine ⟨P, x₀, xEq₀, uEq₀, z, ν, ?_, hc2 0 (by simp [xEq₀, vec2]), hc1 (by simp [uEq₀, vec1]),
    hc2 1 (by simp [x₀, xEq₀, vec2]), hc1 (by simp [P, tree, d0, d1, vec1]),
    fun r ↦ ⟨xEq₀, uEq₀, heq_opt r⟩, heq_opt, isFullyBranchedTree_iff.mpr rfl,
    hasConstantTailAfterRobustHorizon_iff.mpr fun c _ _ _ ↦ by simp [P, tree],
    hf1, hf2, hc2 0 (by rw [hz10, hz11]; simp [vec2]; norm_num),
    (isMultiStageFeasible_transform_iff (P.withHorizon 1) (fun _ ↦ xEq₀) (fun _ ↦ uEq₀) x₀
      (fun _ ↦ rfl) (fun _ ↦ rfl) z ν).mpr hf1, ?_,
    ⟨le_adaptiveValue ⟨z, ν, hf1⟩ hlb1, adaptiveValue_le hf1 ⟨2, fun _ ⟨z', ν', hf', hv'⟩ ↦
      hv' ▸ hlb1 z' ν' hf'⟩⟩,
    ⟨le_adaptiveValue ⟨z, ν, hf2⟩ hlb2, adaptiveValue_le hf2 ⟨3, fun _ ⟨z', ν', hf', hv'⟩ ↦
      hv' ▸ hlb2 z' ν' hf'⟩⟩⟩
  · have h2x : ((2 : ℝ) • (x₀ - xEq₀) + xEq₀) = vec2 1 2 := by
      ext i; fin_cases i <;> simp [x₀, xEq₀, vec2]
    rw [h2x]; simp [P, tree, plant, uEq₀, d0, xEq₀, x₀, vec2, vec1]; norm_num
  · rw [multiStageObjective_transform_eq]
    have hshift : multiStageObjective (P.withHorizon 1) (fun _ _ ↦ xEq₀) (fun _ _ ↦ uEq₀) = 2 := by
      rw [multiStageObjective_of_pos (by simp)]; simp [P, tree, terminalCost, stageCost]; norm_num
    rw [hshift]

/-- Compiling Section 4.1 counterexample: when optimal equilibrium pairs `(xEq r, uEq r)` depend on
realization `r`, transforming each scenario around `xEq (P.tree.leafRealization c)` destroys both
the common initial state `z c 0 - xEq (r c)` and the non-anticipativity constraint structure
(distinct untransformed states `z 0 1 ≠ z 1 1` collapse to equal shifted states `0 = 0` with
`ν' 0 1 ≠ ν' 1 1`), so `transformMultiStageProblem` is infeasible for every `x₀Bar`. -/
theorem exists_distinct_equilibria_transform_mismatch :
    ∃ (P : MultiStageMPCProblem (Fin 2) (Fin 2) 1 1 1)
      (xEq : Fin 2 → EuclideanSpace ℝ (Fin 1)) (uEq : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (x₀ : EuclideanSpace ℝ (Fin 1)) (z : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 1))
      (ν : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 1)),
      HasSteadyStateSolutions (P.plant 0) (P.stageCost 0) P.tree.disturbanceParam ∧
      (∀ r : Fin 2, IsOptimalEquilibriumPair (P.plant 0) (P.stageCost 0)
        (P.tree.disturbanceParam r) (xEq r) (uEq r)) ∧
      xEq (P.tree.leafRealization 0) ≠ xEq (P.tree.leafRealization 1) ∧
      IsMultiStageFeasible P x₀ z ν ∧ z 0 1 ≠ z 1 1 ∧
      z 0 1 - xEq (P.tree.leafRealization 0) = z 1 1 - xEq (P.tree.leafRealization 1) ∧
      ν 0 1 - uEq (P.tree.leafRealization 0) ≠ ν 1 1 - uEq (P.tree.leafRealization 1) ∧
      (∀ x₀Bar : EuclideanSpace ℝ (Fin 1), ¬ ∀ c : Fin 2,
        z c 0 - xEq (P.tree.leafRealization c) = x₀Bar) ∧
      (∀ x₀Bar : EuclideanSpace ℝ (Fin 1), ¬ IsMultiStageFeasible
        (transformMultiStageProblem P xEq uEq) x₀Bar
        (fun c i ↦ z c i - xEq (P.tree.leafRealization c))
        (fun c i ↦ ν c i - uEq (P.tree.leafRealization c))) := by
  let d0 := vec1 0; let d1 := vec1 1
  let plant : UncertainPlant 1 1 1 :=
    { dynamics := fun _ _ d ↦ d, stateSet := {x | |x 0| ≤ 2}, inputSet := {u | |u 0| ≤ 2},
      disturbanceSet := {d | |d 0| ≤ 2} }
  let stageCost := fun (x : EuclideanSpace ℝ (Fin 1)) (u d : EuclideanSpace ℝ (Fin 1)) ↦
    ‖x - d‖ ^ 2 + ‖u‖ ^ 2
  let tree : ScenarioTree (Fin 2) (Fin 2) 1 :=
    { weight := fun _ ↦ 1 / 2, disturbanceParam := fun r ↦ if r = 0 then d0 else d1,
      scenarioDisturbance := fun c _ ↦ if c = 0 then d0 else d1,
      leafRealization := id, robustHorizon := 1 }
  let P := MultiStageMPCProblem.ofPlant plant stageCost (fun _ _ ↦ 0) (fun _ ↦ plant.stateSet)
    tree 2
  let xEq : Fin 2 → EuclideanSpace ℝ (Fin 1) := tree.disturbanceParam
  let uEq : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ vec1 0
  let x₀ := vec1 0
  let z : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 1) := fun c i ↦ if i = 0 then x₀ else xEq c
  let ν : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 1) := fun c i ↦ if c = 1 ∧ i = 1 then vec1 1 else vec1 0
  have heq : ∀ r : Fin 2, IsOptimalEquilibriumPair (P.plant 0) (P.stageCost 0)
      (P.tree.disturbanceParam r) (xEq r) (uEq r) := fun r ↦ by
    refine ⟨⟨by fin_cases r <;> simp [P, plant, xEq, tree, d0, d1, vec1],
      by simp [P, plant, uEq, vec1], rfl⟩, fun x u _ ↦ ?_⟩
    have hv0 : vec1 0 = (0 : EuclideanSpace ℝ (Fin 1)) := by ext i; simp [vec1]
    dsimp only [P, MultiStageMPCProblem.ofPlant_stageCost, stageCost, xEq, uEq,
      MultiStageMPCProblem.ofPlant_tree]
    rw [sub_self, norm_zero, hv0, norm_zero, zero_pow two_ne_zero, add_zero]
    positivity
  have hf : IsMultiStageFeasible P x₀ z ν := by
    refine (isMultiStageFeasible_iff P x₀ z ν).mpr ⟨by simp [P], fun c i _ ↦ ?_,
      fun c ↦ by simp [z], fun c c' i hi hz ↦ ?_, fun c i _ ↦ ?_, fun c i _ ↦ ?_,
      fun c _ _ ↦ ?_, fun c ↦ ?_⟩
    · fin_cases c <;> simp [P, plant, z, xEq, tree, d0, d1, vec1]
    · by_cases hi0 : i = 0
      · subst hi0; simp [ν]
      · have hi1 : i = 1 := by simp [P] at hi; omega
        subst hi1; fin_cases c <;> fin_cases c'
        · rfl
        · exact absurd (congrFun (congrArg WithLp.ofLp hz) 0) (by
            simp [z, xEq, tree, d0, d1, vec1])
        · exact absurd (congrFun (congrArg WithLp.ofLp hz) 0) (by
            simp [z, xEq, tree, d0, d1, vec1])
        · rfl
    · fin_cases c <;> by_cases hi0 : i = 0 <;> simp [P, plant, z, x₀, xEq, tree, d0, d1, vec1, hi0]
    · fin_cases c <;> by_cases hi1 : i = 1 <;> simp [P, plant, ν, vec1, hi1]
    · fin_cases c <;> [exact ⟨⟨0, by simp [P, tree]⟩, by simp [P, plant, tree, d0, vec1]⟩;
        exact ⟨⟨1, by simp [P, tree]⟩, by simp [P, plant, tree, d1, vec1]⟩]
    · fin_cases c <;> simp [P, plant, z, xEq, tree, d0, d1, vec1]
  have hneq : xEq (P.tree.leafRealization 0) ≠ xEq (P.tree.leafRealization 1) := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 0; simp [P, xEq, tree, d0, d1, vec1] at this
  have hzc : z 0 1 ≠ z 1 1 := fun h ↦ hneq (by simpa [z, P, tree] using h)
  have hνneq : ν 0 1 - uEq (P.tree.leafRealization 0) ≠
      ν 1 1 - uEq (P.tree.leafRealization 1) := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 0
    simp [P, ν, uEq, tree, vec1] at this
  refine ⟨P, xEq, uEq, x₀, z, ν, fun r ↦ ⟨xEq r, uEq r, heq r⟩, heq, hneq, hf, hzc,
    by simp [P, z, xEq, tree, d0, d1, vec1], hνneq, fun x₀Bar h ↦ ?_, fun x₀Bar hf' ↦ ?_⟩
  · have h0 := h 0; have h1 := h 1; rw [← h0] at h1
    have hc := congrFun (congrArg WithLp.ofLp h1) 0
    simp [P, z, x₀, xEq, tree, d0, d1, vec1] at hc
  · have hp := (isMultiStageFeasible_iff _ _ _ _).mp hf'
    have h0 := hp.2.2.1 0; have h1 := hp.2.2.1 1; rw [← h0] at h1
    have hc := congrFun (congrArg WithLp.ofLp h1) 0
    simp [P, z, x₀, xEq, tree, d0, d1, vec1] at hc

end Witnesses

end Papers.arxiv_2305_19448
