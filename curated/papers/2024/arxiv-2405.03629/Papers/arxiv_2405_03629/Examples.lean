module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Badalamenti, Sampath Kumar
   Mulagaleti, Alberto Bemporad, Boris Houska, Mario Eduardo Villanueva,
   "Configuration-Constrained Tube MPC for Tracking", arXiv:2405.03629,
   https://arxiv.org/abs/2405.03629, DOI: https://doi.org/10.1109/LCSYS.2024.3408750. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Filippo Badalamenti, Sampath Kumar Mulagaleti,
Alberto Bemporad, Boris Houska, Mario Eduardo Villanueva, "Configuration-Constrained Tube MPC for
Tracking", arXiv:2405.03629 (v1), https://arxiv.org/abs/2405.03629, DOI:
10.1109/LCSYS.2024.3408750. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2405_03629.Convergence
public import Papers.arxiv_2405_03629.Counterexample

import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Numerical Case Studies, Online Uncertainty Reduction, and Computational Complexity

Formalization of Section 4 ("Numerical Examples") of Filippo Badalamenti,
Sampath Kumar Mulagaleti, Alberto Bemporad, Boris Houska, and Mario Eduardo Villanueva,
*Configuration-Constrained Tube MPC for Tracking* (`arXiv:2405.03629v1`):

1. **Lyapunov terminal matrix scaling ($P = (1 - \gamma^2)^{-1} Q$ with $\gamma = 0.95$)**:
   - Contraction factor `exampleGamma` ($\gamma = 19/20 = 0.95 \in [0, 1)$), scaled terminal
     matrix `lyapunovTerminalMatrix` ($P := (1 - \gamma^2)^{-1} Q$), positive definiteness
     preservation `posDef_lyapunovTerminalMatrix`, exact Lyapunov matrix identity
     $Q + \gamma^2 P = P$ (`add_sq_smul_lyapunovTerminalMatrix`), and positive semidefiniteness
     `posSemidef_sub_lyapunovTerminalMatrix`.
2. **Section 4.1: Illustrative 2D LTI system**:
   - System matrices `illustrativeA`, `illustrativeB`, `illustrativeC`, `illustrativeD`,
     open-loop instability `illustrativeA_openLoop_unstable` (eigenvalue $1.1 > 1$), two-step
     deadbeat stabilizability `illustrative_deadbeat_stabilizable`, steady-state nullspace basis
     `illustrativeSteadyStateM` (`isSteadyStateMatrix_illustrativeSteadyStateM`,
     `isSteadyStateBasis_illustrativeSteadyStateM`), and exact output reachability
     `illustrativeSteadyState_output_eq`.
   - Convex constraint sets `illustrativeStateConstraint` ($\mathcal{X}$),
     `illustrativeInputConstraint` ($\mathcal{U}$), and `illustrativeDisturbanceSet`
     ($\mathcal{W}$), initial state $x_0 = (-3.12, 2.95) \in \mathcal{X}$ and switching reference
     $r_t = 5$ ($t \le 14$), $r_t = -5$ ($t \ge 15$) from Figure 1.
   - Positive definite weight matrices `illustrativeQv`, `illustrativeQc`, `illustrativeQr`,
     dispersion-regularized tracking matrix `illustrativeTrackingQ`
     ($Q = \sum_{k=1}^v \mathbf{V}_k^\top Q_{\mathrm{v}} \mathbf{V}_k + 10^{-3} \mathbb{I}$), and
     terminal matrix `illustrativeTerminalP`.
3. **Section 4.2: Autonomous vehicle lane-change maneuver and online uncertainty reduction**:
   - Four-state lateral vehicle LPV dynamics `lateralSystemMatrix`, `lateralNextState`, and
     `lateralOutput` ($z = e_y$), speed-dependent parameter set `lateralParameterSet`
     ($\mathcal{P}(v_t^x)$), antitonicity `lateralParameterSet_antitone`
     ($\mathcal{P}(v_{t_2}^x) \subseteq \mathcal{P}(v_{t_1}^x)$ for $v_{t_1}^x \le v_{t_2}^x$),
     over-approximating polytope `lateralParamVertices` and `lateralParamPolytope`
     ($\hat{\mathcal{P}}$), and affine LPV uncertainty embedding
     `lateralSystemMatrix_mem_uncertaintyPolytope`.
   - State, input, and disturbance constraint sets `lateralStateConstraint`,
     `lateralInputConstraint`, `lateralDisturbanceInterval`, facet generator `lateralShat`,
     transformation matrix `lateralTransformT` (nonsingularity `lateralTransformT_det_ne_zero`
     and `lateralTransformT_mul_inv`), facet matrix `lateralFacetMatrix` ($F = \hat{S} T^{-1}$),
     and positive definite weight matrices `lateralQv`, `lateralQc`, `lateralQr`,
     `lateralTrackingQ`, `lateralTerminalP`.
   - Online uncertainty reduction theorems
     `transitionSet_subset_of_vertices_mem_uncertaintyPolytope`,
     `isFeasibleImplementedCCTMPC_of_vertices_mem_uncertaintyPolytope`, and
     `implementedCCTMPCValue_le_of_vertices_mem_uncertaintyPolytope` establishing that shrinking
     the multiplicative uncertainty polytope $\Delta_{t+1} \subseteq \Delta_t$ enlarges $\mathbb{S}$
     and preserves recursive feasibility and Lyapunov descent.
4. **Section 4.3: Computational complexity and joint intended-domain non-vacuity**:
   - Inequality constraint count `cctmpcNumInequalityConstraints`
     ($(N + 1) v [m(1 + p) + n_{\mathcal{X}} + n_{\mathcal{U}}] + m$) and optimization variable
     count `cctmpcNumDecisionVariables` ($(N + 1)(m + v n_u)$).
   - Non-degenerate 2D multi-vertex multiplicative+additive joint intended-domain non-vacuity
     verification `joint_nonvacuity_cctmpc`, and joint non-vacuity verification
     `joint_nonvacuity_repaired_corollary1` witnessing all hypotheses of the non-circular
     `corollary1_part_ii_repaired`.

## Main declarations

- `Papers.arxiv_2405_03629.exampleGamma`,
  `Papers.arxiv_2405_03629.lyapunovTerminalMatrix`,
  `Papers.arxiv_2405_03629.posDef_lyapunovTerminalMatrix`,
  `Papers.arxiv_2405_03629.posSemidef_sub_lyapunovTerminalMatrix`.
- `Papers.arxiv_2405_03629.illustrativeA`,
  `Papers.arxiv_2405_03629.illustrativeB`,
  `Papers.arxiv_2405_03629.illustrativeC`,
  `Papers.arxiv_2405_03629.illustrativeD`,
  `Papers.arxiv_2405_03629.illustrativeA_openLoop_unstable`,
  `Papers.arxiv_2405_03629.illustrative_deadbeat_stabilizable`,
  `Papers.arxiv_2405_03629.illustrativeSteadyStateM`,
  `Papers.arxiv_2405_03629.isSteadyStateMatrix_illustrativeSteadyStateM`,
  `Papers.arxiv_2405_03629.isSteadyStateBasis_illustrativeSteadyStateM`,
  `Papers.arxiv_2405_03629.illustrativeStateConstraint`,
  `Papers.arxiv_2405_03629.illustrativeInputConstraint`,
  `Papers.arxiv_2405_03629.illustrativeDisturbanceSet`,
  `Papers.arxiv_2405_03629.illustrativeQv`,
  `Papers.arxiv_2405_03629.illustrativeQc`,
  `Papers.arxiv_2405_03629.illustrativeQr`,
  `Papers.arxiv_2405_03629.illustrativeTrackingQ`,
  `Papers.arxiv_2405_03629.posDef_illustrativeTrackingQ`.
- `Papers.arxiv_2405_03629.lateralSystemMatrix`,
  `Papers.arxiv_2405_03629.lateralNextState`,
  `Papers.arxiv_2405_03629.lateralOutput`,
  `Papers.arxiv_2405_03629.lateralParameterSet`,
  `Papers.arxiv_2405_03629.lateralParameterSet_antitone`,
  `Papers.arxiv_2405_03629.lateralParamVertices`,
  `Papers.arxiv_2405_03629.lateralParamPolytope`,
  `Papers.arxiv_2405_03629.lateralSystemMatrix_mem_uncertaintyPolytope`,
  `Papers.arxiv_2405_03629.lateralStateConstraint`,
  `Papers.arxiv_2405_03629.lateralInputConstraint`,
  `Papers.arxiv_2405_03629.lateralDisturbanceInterval`,
  `Papers.arxiv_2405_03629.lateralShat`,
  `Papers.arxiv_2405_03629.lateralTransformT`,
  `Papers.arxiv_2405_03629.lateralTransformT_det_ne_zero`,
  `Papers.arxiv_2405_03629.lateralTransformT_mul_inv`,
  `Papers.arxiv_2405_03629.lateralFacetMatrix`,
  `Papers.arxiv_2405_03629.lateralQv`,
  `Papers.arxiv_2405_03629.lateralQc`,
  `Papers.arxiv_2405_03629.lateralQr`,
  `Papers.arxiv_2405_03629.lateralTrackingQ`,
  `Papers.arxiv_2405_03629.lateralTerminalP`,
  `Papers.arxiv_2405_03629.transitionSet_subset_of_vertices_mem_uncertaintyPolytope`,
  `Papers.arxiv_2405_03629.isFeasibleImplementedCCTMPC_of_vertices_mem_uncertaintyPolytope`,
  `Papers.arxiv_2405_03629.implementedCCTMPCValue_le_of_vertices_mem_uncertaintyPolytope`.
- `Papers.arxiv_2405_03629.cctmpcNumInequalityConstraints`,
  `Papers.arxiv_2405_03629.cctmpcNumDecisionVariables`,
  `Papers.arxiv_2405_03629.joint_nonvacuity_cctmpc`,
  `Papers.arxiv_2405_03629.joint_nonvacuity_repaired_corollary1`.

## Source correspondence

In `cctmpc_t.tex`:
- Section 4 preamble: `exampleGamma`, `lyapunovTerminalMatrix`, `posDef_lyapunovTerminalMatrix`,
  `posSemidef_sub_lyapunovTerminalMatrix`.
- `\label{eq:illustrative_system}`, `\label{fig:Lyapunov}`:
  `illustrativeA`, `illustrativeB`, `illustrativeC`, `illustrativeD`,
  `illustrativeA_openLoop_unstable`, `illustrative_deadbeat_stabilizable`,
  `illustrativeSteadyStateM`, `isSteadyStateMatrix_illustrativeSteadyStateM`,
  `isSteadyStateBasis_illustrativeSteadyStateM`, `illustrativeStateConstraint`,
  `illustrativeInputConstraint`, `illustrativeDisturbanceSet`, `illustrativeQv`,
  `illustrativeQc`, `illustrativeQr`, `illustrativeTrackingQ`, `posDef_illustrativeTrackingQ`,
  `illustrativeReference`, `illustrativeInitialState`.
- `\label{eq:lateral_model}`, `\label{fig:Lyapunov}`:
  `lateralSystemMatrix`, `lateralNextState`, `lateralOutput`, `lateralParameterSet`,
  `lateralParameterSet_antitone`, `lateralParamVertices`, `lateralParamPolytope`,
  `lateralSystemMatrix_mem_uncertaintyPolytope`, `lateralStateConstraint`,
  `lateralInputConstraint`, `lateralDisturbanceInterval`, `lateralShat`, `lateralTransformT`,
  `lateralTransformT_det_ne_zero`, `lateralTransformT_mul_inv`, `lateralFacetMatrix`,
  `lateralQv`, `lateralQc`, `lateralQr`, `lateralTrackingQ`, `lateralTerminalP`,
  `transitionSet_subset_of_vertices_mem_uncertaintyPolytope`,
  `isFeasibleImplementedCCTMPC_of_vertices_mem_uncertaintyPolytope`,
  `implementedCCTMPCValue_le_of_vertices_mem_uncertaintyPolytope`.
- Section 4.3 (Computational aspects): `cctmpcNumInequalityConstraints`,
  `cctmpcNumDecisionVariables`, `joint_nonvacuity_cctmpc`,
  `joint_nonvacuity_repaired_corollary1`.

## Formalization Notes

None in Section 4.
-/

public section

open Filter Topology
open scoped Matrix

namespace Papers.arxiv_2405_03629

/-! ## Section 4.0: Lyapunov Terminal Matrix Scaling ($P = (1 - \gamma^2)^{-1} Q$) -/

section LyapunovScaling

variable {n : Type*}

/-- Contraction rate $\gamma = 0.95 = 19/20 \in [0, 1)$ used in both numerical case studies. -/
noncomputable def exampleGamma : ℝ := 19 / 20

/-- `exampleGamma` satisfies $0 \le \gamma < 1$ and $1 - \gamma^2 > 0$. -/
theorem exampleGamma_bounds :
    0 ≤ exampleGamma ∧ exampleGamma < 1 ∧ 0 < 1 - exampleGamma ^ 2 := by
  unfold exampleGamma
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Terminal weight matrix $P := (1 - \gamma^2)^{-1} Q$ solving the discrete Lyapunov equation
$Q + \gamma^2 P = P$. -/
noncomputable def lyapunovTerminalMatrix (γ : ℝ) (Q : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 - γ ^ 2)⁻¹ • Q

/-- Definitional expansion of `lyapunovTerminalMatrix`. -/
theorem lyapunovTerminalMatrix_def (γ : ℝ) (Q : Matrix n n ℝ) :
    lyapunovTerminalMatrix γ Q = (1 - γ ^ 2)⁻¹ • Q := by
  unfold lyapunovTerminalMatrix; rfl

/-- When $\gamma \in [0, 1)$, $P = (1 - \gamma^2)^{-1} Q$ satisfies $Q + \gamma^2 P = P$
identically. -/
theorem add_sq_smul_lyapunovTerminalMatrix
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Q : Matrix n n ℝ) :
    Q + γ ^ 2 • lyapunovTerminalMatrix γ Q = lyapunovTerminalMatrix γ Q := by
  have hpos : 0 < 1 - γ ^ 2 := by nlinarith
  ext i j
  simp only [lyapunovTerminalMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hpos.ne']
  ring

/-- When $\gamma \in [0, 1)$ and $Q$ is positive definite, `lyapunovTerminalMatrix γ Q` is
positive definite. -/
theorem posDef_lyapunovTerminalMatrix
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    (lyapunovTerminalMatrix γ Q).PosDef := by
  have hpos : 0 < (1 - γ ^ 2)⁻¹ := inv_pos.mpr (by nlinarith)
  exact hQ.smul hpos

/-- When $\gamma \in [0, 1)$, $P = (1 - \gamma^2)^{-1} Q$ satisfies
$(P - (Q + \gamma^2 P)).\mathrm{PosSemidef}$. -/
theorem posSemidef_sub_lyapunovTerminalMatrix
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Q : Matrix n n ℝ) :
    (lyapunovTerminalMatrix γ Q -
      (Q + γ ^ 2 • lyapunovTerminalMatrix γ Q)).PosSemidef := by
  rw [add_sq_smul_lyapunovTerminalMatrix hγ₀ hγ₁ Q, sub_self]
  exact Matrix.PosSemidef.zero

/-- For any positive number $c > 0$ on an index type `n` with `[DecidableEq n]`, the scaled
identity matrix $c \mathbb{I}_n$ is positive definite. -/
private lemma posDef_smul_one [DecidableEq n] {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix n n ℝ)).PosDef :=
  Matrix.PosDef.one.smul hc

/-- The sum $M_1 + M_2$ of a positive semidefinite matrix $M_1$ and a positive definite matrix
$M_2$ is positive definite. -/
theorem posDef_add_of_posSemidef_of_posDef [Finite n]
    {M₁ M₂ : Matrix n n ℝ} (h₁ : M₁.PosSemidef) (h₂ : M₂.PosDef) :
    (M₁ + M₂).PosDef := by
  cases nonempty_fintype n
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (h₁.1.add h₂.1) fun z hz ↦ ?_
  have hnonneg : 0 ≤ quadNormSq M₁ z := quadNormSq_nonneg h₁ z
  have hpos : 0 < quadNormSq M₂ z := quadNormSq_pos_of_ne_zero h₂ hz
  have hsum : star z ⬝ᵥ ((M₁ + M₂) *ᵥ z) = quadNormSq M₁ z + quadNormSq M₂ z := by
    simp [Matrix.add_mulVec, dotProduct_add]
  linarith

end LyapunovScaling

/-! ## Section 4.1: Illustrative 2D LTI Example -/

section IllustrativeExample

/-- State transition matrix $A = \begin{bmatrix} 1.1 & 1 \\ 0 & 1 \end{bmatrix}$ of the
illustrative 2D LTI system. -/
noncomputable def illustrativeA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 11 / 10 else 1) else (if j = 0 then 0 else 1)

/-- Input matrix $B = \begin{bmatrix} 0.5 \\ 1 \end{bmatrix}$ of the illustrative 2D LTI system. -/
noncomputable def illustrativeB : Matrix (Fin 2) Unit ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 / 2 else 1

/-- Output matrix $C = \begin{bmatrix} 1 & 0 \end{bmatrix}$ of the illustrative 2D LTI system. -/
def illustrativeC : Matrix Unit (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

/-- Feedthrough matrix $D = 0$ of the illustrative 2D LTI system. -/
def illustrativeD : Matrix Unit Unit ℝ := 0

/-- Open-loop instability of `illustrativeA`: the basis vector $e_0 = (1, 0)$ is an eigenvector
with eigenvalue $1.1 > 1$. -/
theorem illustrativeA_openLoop_unstable :
    illustrativeA *ᵥ ![1, 0] = (11 / 10 : ℝ) • ![1, 0] ∧ (1 : ℝ) < 11 / 10 := by
  refine ⟨?_, by norm_num⟩
  ext i
  fin_cases i <;>
    simp [illustrativeA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Two-step deadbeat stabilizability of $(A, B)$: with feedback gain
$K = [-121/105, -32/21]$, the closed-loop matrix $A_{\mathrm{cl}} = A + B K$ is nilpotent
($A_{\mathrm{cl}}^2 = 0$). -/
theorem illustrative_deadbeat_stabilizable :
    let K : Matrix Unit (Fin 2) ℝ :=
      Matrix.of fun _ j ↦ if j = 0 then -121 / 105 else -32 / 21
    (illustrativeA + illustrativeB * K) ^ 2 = 0 := by
  intro K
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [illustrativeA, illustrativeB, K, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

/-- Steady-state nullspace basis matrix $M = [1, -0.1, 0]^\top \in \mathbb{R}^{(2 + 1) \times 1}$
for the illustrative 2D LTI system. -/
noncomputable def illustrativeSteadyStateM : Matrix (Fin 2 ⊕ Unit) Unit ℝ :=
  Matrix.of fun idx _ ↦
    match idx with
    | Sum.inl i => if i = 0 then 1 else -1 / 10
    | Sum.inr _ => 0

/-- `illustrativeSteadyStateM` lies in the nullspace of $[A - \mathbb{I}_2 \ \ B]$. -/
theorem isSteadyStateMatrix_illustrativeSteadyStateM :
    IsSteadyStateMatrix illustrativeA illustrativeB illustrativeSteadyStateM := by
  rw [isSteadyStateMatrix_def]
  ext i ⟨⟩
  fin_cases i
  · simp [blockRow2_def, illustrativeA, illustrativeB, illustrativeSteadyStateM,
      Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply]
    norm_num
  · simp [blockRow2_def, illustrativeA, illustrativeB, illustrativeSteadyStateM,
      Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply]

/-- `illustrativeSteadyStateM` forms a full basis for the steady-state subspace
$\ker [A - \mathbb{I}_2 \ \ B]$. -/
theorem isSteadyStateBasis_illustrativeSteadyStateM :
    IsSteadyStateBasis illustrativeA illustrativeB illustrativeSteadyStateM := by
  rw [isSteadyStateBasis_def]
  refine ⟨isSteadyStateMatrix_illustrativeSteadyStateM, ?_, ?_⟩
  · intro θ₁ θ₂ hθ
    have h0 := congrFun hθ (Sum.inl 0)
    ext ⟨⟩
    simpa [illustrativeSteadyStateM, Matrix.mulVec, dotProduct] using h0
  · intro x u hxu
    have h0 : 11 / 10 * x 0 + x 1 + 1 / 2 * u () = x 0 := by
      simpa [illustrativeA, illustrativeB, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun hxu 0
    have h1 : x 1 + u () = x 1 := by
      simpa [illustrativeA, illustrativeB, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun hxu 1
    have hu0 : u () = 0 := by linarith
    have hx1 : x 1 = -(1 / 10 : ℝ) * x 0 := by linarith
    refine ⟨fun _ ↦ x 0, ?_⟩
    ext idx
    cases idx with
    | inl i =>
      fin_cases i
      · simp [illustrativeSteadyStateM, Matrix.mulVec, dotProduct]
      · simp [illustrativeSteadyStateM, Matrix.mulVec, dotProduct]
        linarith
    | inr j =>
      cases j
      simp [illustrativeSteadyStateM, Matrix.mulVec, dotProduct, hu0]

/-- For any reference scalar $r$, the steady state $(x_{\mathrm{ss}}, u_{\mathrm{ss}}) = M r$ has
output $[C \ \ D] M r = r$. -/
theorem illustrativeSteadyState_output_eq (r : Unit → ℝ) :
    blockRow2 illustrativeC illustrativeD *ᵥ (illustrativeSteadyStateM *ᵥ r) = r := by
  ext ⟨⟩
  simp [blockRow2_def, illustrativeC, illustrativeD, illustrativeSteadyStateM,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- State constraint set $\mathcal{X} = \{x \in \mathbb{R}^2 \mid (-5, -2) \le x \le (5, 3)\}$
of the illustrative 2D LTI system. -/
def illustrativeStateConstraint : Set (Fin 2 → ℝ) :=
  {x | (-5 ≤ x 0 ∧ x 0 ≤ 5) ∧ (-2 ≤ x 1 ∧ x 1 ≤ 3)}

/-- Input constraint set $\mathcal{U} = \{u \in \mathbb{R} \mid -1 \le u \le 2\}$ of the
illustrative 2D LTI system. -/
def illustrativeInputConstraint : Set (Unit → ℝ) :=
  {u | -1 ≤ u () ∧ u () ≤ 2}

/-- Disturbance constraint set $\mathcal{W} = \{w \in \mathbb{R}^2 \mid |w_0| \le 0 \land
|w_1| \le 0.5\}$ of the illustrative 2D LTI system. -/
def illustrativeDisturbanceSet : Set (Fin 2 → ℝ) :=
  {w | |w 0| ≤ 0 ∧ |w 1| ≤ 1 / 2}

/-- Initial state $x_0 = (-3.12, 2.95)$ of the illustrative 2D LTI system. -/
noncomputable def illustrativeInitialState : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then -312 / 100 else 295 / 100

/-- Piecewise constant reference trajectory $r_t = 5$ for $t \in [0, 14]$ and $r_t = -5$ for
$t \ge 15$ of the illustrative 2D LTI system. -/
def illustrativeReference (t : ℕ) : Unit → ℝ :=
  fun _ ↦ if t ≤ 14 then 5 else -5

/-- Convexity and nonemptiness of the illustrative state, input, and disturbance sets, and
membership $x_0 \in \mathcal{X}$. -/
theorem illustrativeConstraints_convex_and_initialState_mem :
    Convex ℝ illustrativeStateConstraint ∧
      Convex ℝ illustrativeInputConstraint ∧
      Convex ℝ illustrativeDisturbanceSet ∧
      illustrativeInitialState ∈ illustrativeStateConstraint ∧
      (0 : Unit → ℝ) ∈ illustrativeInputConstraint ∧
      (0 : Fin 2 → ℝ) ∈ illustrativeDisturbanceSet := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    simp only [illustrativeStateConstraint, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hx₁ hx₂ ⊢
    refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    simp only [illustrativeInputConstraint, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hu₁ hu₂ ⊢
    exact ⟨by nlinarith, by nlinarith⟩
  · intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    refine ⟨?_, ?_⟩
    · calc
        |a * w₁ 0 + b * w₂ 0| ≤ |a * w₁ 0| + |b * w₂ 0| := abs_add_le _ _
        _ = a * |w₁ 0| + b * |w₂ 0| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 0 + b * 0 := add_le_add
            (mul_le_mul_of_nonneg_left hw₁.1 ha) (mul_le_mul_of_nonneg_left hw₂.1 hb)
        _ = 0 := by ring
    · calc
        |a * w₁ 1 + b * w₂ 1| ≤ |a * w₁ 1| + |b * w₂ 1| := abs_add_le _ _
        _ = a * |w₁ 1| + b * |w₂ 1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * (1 / 2) + b * (1 / 2) := add_le_add
            (mul_le_mul_of_nonneg_left hw₁.2 ha) (mul_le_mul_of_nonneg_left hw₂.2 hb)
        _ = 1 / 2 := by linear_combination (1 / 2 : ℝ) * hab
  · simp [illustrativeStateConstraint, illustrativeInitialState]
    norm_num
  · simp [illustrativeInputConstraint]
  · simp [illustrativeDisturbanceSet]

/-- Dispersion weight matrix $Q_{\mathrm{v}} = \mathrm{blkd}(10 \mathbb{I}_2, 1)$ of the
illustrative example. -/
def illustrativeQv : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ :=
  blockDiag2 ((10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (1 : Matrix Unit Unit ℝ)

/-- Center tracking weight matrix $Q_{\mathrm{c}} = \mathrm{blkd}(\mathbb{I}_2, 1)$ of the
illustrative example. -/
def illustrativeQc : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ :=
  blockDiag2 (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix Unit Unit ℝ)

/-- Reference tracking weight matrix $Q_{\mathrm{r}} = 100 \mathbb{I}_1$ of the illustrative
example. -/
def illustrativeQr : Matrix Unit Unit ℝ :=
  (100 : ℝ) • (1 : Matrix Unit Unit ℝ)

/-- `illustrativeQv`, `illustrativeQc`, and `illustrativeQr` are positive definite. -/
theorem posDef_illustrativeWeights :
    illustrativeQv.PosDef ∧ illustrativeQc.PosDef ∧ illustrativeQr.PosDef := by
  refine ⟨posDef_blockDiag2 (posDef_smul_one (by norm_num)) Matrix.PosDef.one,
    posDef_blockDiag2 Matrix.PosDef.one Matrix.PosDef.one,
    posDef_smul_one (by norm_num)⟩

/-- Combined vertex-control deviation matrix
$\mathbf{V}_k := \begin{bmatrix} \overline{V} - V_k & 0 \\ 0 & \overline{U} - U_k \end{bmatrix}$
mapping $(y, u)$ to $((\overline{V} - V_k) y, (\overline{U} - U_k) u)$. -/
noncomputable def dispersionDeviationMatrix {m v : Type*} [Fintype v]
    (V : v → Matrix (Fin 2) m ℝ) (U : v → Matrix Unit (v × Unit) ℝ) (k : v) :
    Matrix (Fin 2 ⊕ Unit) (m ⊕ v × Unit) ℝ :=
  Matrix.fromBlocks (meanVertexMatrix V - V k) 0 0 (meanControlMatrix U - U k)

/-- Tracking stage weight matrix
$Q = \sum_{k=1}^v \mathbf{V}_k^\top Q_{\mathrm{v}} \mathbf{V}_k + 10^{-3} \mathbb{I}$
of the illustrative 2D LTI example. -/
noncomputable def illustrativeTrackingQ {m v : Type*} [Fintype v]
    [DecidableEq (m ⊕ v × Unit)]
    (V : v → Matrix (Fin 2) m ℝ) (U : v → Matrix Unit (v × Unit) ℝ) :
    Matrix (m ⊕ v × Unit) (m ⊕ v × Unit) ℝ :=
  (∑ k : v, (dispersionDeviationMatrix V U k)ᵀ * illustrativeQv *
    dispersionDeviationMatrix V U k) +
    (1000⁻¹ : ℝ) • (1 : Matrix (m ⊕ v × Unit) (m ⊕ v × Unit) ℝ)

/-- For any vertex parameterization matrices $(V, U)$, `illustrativeTrackingQ V U` is positive
definite, and `lyapunovTerminalMatrix exampleGamma (illustrativeTrackingQ V U)` is positive
definite and satisfies $Q + \gamma^2 P \preceq P$. -/
theorem posDef_illustrativeTrackingQ {m v : Type*} [Finite m] [Fintype v]
    [DecidableEq (m ⊕ v × Unit)]
    (V : v → Matrix (Fin 2) m ℝ) (U : v → Matrix Unit (v × Unit) ℝ) :
    (illustrativeTrackingQ V U).PosDef ∧
      (lyapunovTerminalMatrix exampleGamma (illustrativeTrackingQ V U)).PosDef ∧
      (lyapunovTerminalMatrix exampleGamma (illustrativeTrackingQ V U) -
        (illustrativeTrackingQ V U +
          exampleGamma ^ 2 •
            lyapunovTerminalMatrix exampleGamma (illustrativeTrackingQ V U))).PosSemidef := by
  have hQv : illustrativeQv.PosDef := posDef_illustrativeWeights.1
  have hSum_psd :
      (∑ k : v, (dispersionDeviationMatrix V U k)ᵀ * illustrativeQv *
        dispersionDeviationMatrix V U k).PosSemidef := by
    refine Matrix.posSemidef_sum _ fun k _ ↦ ?_
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hQv.posSemidef.conjTranspose_mul_mul_same (dispersionDeviationMatrix V U k)
  have hReg_pd :
      ((1000⁻¹ : ℝ) • (1 : Matrix (m ⊕ v × Unit) (m ⊕ v × Unit) ℝ)).PosDef :=
    posDef_smul_one (by norm_num)
  have hQ_pd : (illustrativeTrackingQ V U).PosDef :=
    posDef_add_of_posSemidef_of_posDef hSum_psd hReg_pd
  have hγ := exampleGamma_bounds
  exact ⟨hQ_pd, posDef_lyapunovTerminalMatrix hγ.1 hγ.2.1 hQ_pd,
    posSemidef_sub_lyapunovTerminalMatrix hγ.1 hγ.2.1 (illustrativeTrackingQ V U)⟩

end IllustrativeExample

/-! ## Section 4.2: Autonomous Vehicle Lane-Change Maneuver and Online Uncertainty Reduction -/

section LaneChangeManeuver

/-- Lateral vehicle LPV state matrix
$A(p_1, p_2) := A_0 + p_1 A_1 + p_2 A_2$ for parameter pair $(p_1, p_2) = (v^x, (v^x)^{-1})$. -/
def lateralSystemMatrix
    (A₀ A₁ A₂ : Matrix (Fin 4) (Fin 4) ℝ) (p_param : ℝ × ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  A₀ + p_param.1 • A₁ + p_param.2 • A₂

/-- Definitional expansion of `lateralSystemMatrix`. -/
theorem lateralSystemMatrix_def
    (A₀ A₁ A₂ : Matrix (Fin 4) (Fin 4) ℝ) (p_param : ℝ × ℝ) :
    lateralSystemMatrix A₀ A₁ A₂ p_param = A₀ + p_param.1 • A₁ + p_param.2 • A₂ := by
  unfold lateralSystemMatrix; rfl

/-- Lateral vehicle dynamics state transition
$x^+ = (A_0 + v^x A_1 + (v^x)^{-1} A_2) x + B u + B_w w$. -/
noncomputable def lateralNextState
    (A₀ A₁ A₂ : Matrix (Fin 4) (Fin 4) ℝ)
    (B : Matrix (Fin 4) (Fin 2) ℝ) (B_w : Matrix (Fin 4) Unit ℝ)
    (v_x : ℝ) (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) (w : Unit → ℝ) : Fin 4 → ℝ :=
  nextState (lateralSystemMatrix A₀ A₁ A₂ (v_x, v_x⁻¹)) B x u (B_w *ᵥ w)

/-- Lateral vehicle output $z = e_y = x_0$. -/
def lateralOutput (x : Fin 4 → ℝ) : Unit → ℝ :=
  fun _ ↦ x 0

/-- Speed-dependent LPV parameter set
$\mathcal{P}(v_t^x) := \{(v^x, (v^x)^{-1}) \mid v^x \in [v_t^x, 65] / 3.6\}$. -/
def lateralParameterSet (v_t : ℝ) : Set (ℝ × ℝ) :=
  {p_param | ∃ v_x : ℝ,
    v_t / (36 / 10) ≤ v_x ∧ v_x ≤ 65 / (36 / 10) ∧ p_param = (v_x, v_x⁻¹)}

/-- Definitional expansion of `lateralParameterSet`. -/
theorem lateralParameterSet_def (v_t : ℝ) :
    lateralParameterSet v_t =
      {p_param | ∃ v_x : ℝ,
        v_t / (36 / 10) ≤ v_x ∧ v_x ≤ 65 / (36 / 10) ∧ p_param = (v_x, v_x⁻¹)} := by
  unfold lateralParameterSet; rfl

/-- Antitonicity of the parameter set $\mathcal{P}(v_t^x)$: when the vehicle accelerates from a
slow lane to a fast lane ($v_{t_1}^x \le v_{t_2}^x$),
$\mathcal{P}(v_{t_2}^x) \subseteq \mathcal{P}(v_{t_1}^x)$. -/
theorem lateralParameterSet_antitone {v₁ v₂ : ℝ} (hv : v₁ ≤ v₂) :
    lateralParameterSet v₂ ⊆ lateralParameterSet v₁ := by
  rintro _ ⟨v_x, hv_low, hv_high, rfl⟩
  refine ⟨v_x, ?_, hv_high, rfl⟩
  have hdiv : v₁ / (36 / 10) ≤ v₂ / (36 / 10) :=
    div_le_div_of_nonneg_right hv (by norm_num)
  exact hdiv.trans hv_low

/-- Four vertices of the over-approximating LPV parameter polytope $\hat{\mathcal{P}}$. -/
noncomputable def lateralParamVertices : Fin 4 → ℝ × ℝ
  | 0 => (11111 / 1000, 90 / 1000)
  | 1 => (18056 / 1000, 55 / 1000)
  | 2 => (11111 / 1000, 86 / 1000)
  | 3 => (17217 / 1000, 55 / 1000)

/-- Over-approximating parameter polytope
$\hat{\mathcal{P}} := \mathrm{convh}\{(11.111, 0.090), (18.056, 0.055), (11.111, 0.086),
(17.217, 0.055)\}$. -/
noncomputable def lateralParamPolytope : Set (ℝ × ℝ) :=
  convexHull ℝ (Set.range lateralParamVertices)

/-- Because `lateralSystemMatrix` is affine in $(p_1, p_2)$, any parameter pair
$p_{\mathrm{param}} \in \mathrm{convh}(\{p_{\mathrm{vert}, i}\}_{i=1}^p)$ induces a state-input
matrix pair $(A(p_{\mathrm{param}}), B)$ inside the multiplicative uncertainty polytope
$\Delta = \mathrm{convh}(\{(A(p_{\mathrm{vert}, i}), B)\}_{i=1}^p)$. -/
theorem lateralSystemMatrix_mem_uncertaintyPolytope {p : Type*}
    (A₀ A₁ A₂ : Matrix (Fin 4) (Fin 4) ℝ)
    (B : Matrix (Fin 4) (Fin 2) ℝ)
    (p_vert : p → ℝ × ℝ)
    {p_param : ℝ × ℝ} (hp : p_param ∈ convexHull ℝ (Set.range p_vert)) :
    (lateralSystemMatrix A₀ A₁ A₂ p_param, B) ∈
      uncertaintyPolytope
        (fun i ↦ lateralSystemMatrix A₀ A₁ A₂ (p_vert i))
        (fun _ ↦ B) := by
  have hsub :
      convexHull ℝ (Set.range p_vert) ⊆
        {q : ℝ × ℝ |
          (lateralSystemMatrix A₀ A₁ A₂ q, B) ∈
            uncertaintyPolytope
              (fun i ↦ lateralSystemMatrix A₀ A₁ A₂ (p_vert i))
              (fun _ ↦ B)} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨i, rfl⟩
      exact vertex_mem_uncertaintyPolytope _ _ i
    · intro q₁ hq₁ q₂ hq₂ a b ha hb hab
      simp only [Set.mem_ofPred_eq] at hq₁ hq₂ ⊢
      have hconv :=
        convex_uncertaintyPolytope
          (fun i ↦ lateralSystemMatrix A₀ A₁ A₂ (p_vert i))
          (fun _ ↦ B) hq₁ hq₂ ha hb hab
      have hEq :
          (lateralSystemMatrix A₀ A₁ A₂ (a • q₁ + b • q₂), B) =
            a • (lateralSystemMatrix A₀ A₁ A₂ q₁, B) +
              b • (lateralSystemMatrix A₀ A₁ A₂ q₂, B) := by
        refine Prod.ext ?_ ?_
        · ext i j
          simp only [lateralSystemMatrix, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          linear_combination -A₀ i j * hab
        · ext i j
          simp only [Prod.snd_add, Prod.smul_snd, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          linear_combination -B i j * hab
      rw [hEq]
      exact hconv
  exact hsub hp

/-- Lateral vehicle input constraint set
$\mathcal{U} = \{u \in \mathbb{R}^2 \mid |u_0| \le 10\pi/180 \land |u_1| \le 2\}$. -/
def lateralInputConstraint : Set (Fin 2 → ℝ) :=
  {u | |u 0| ≤ 10 * Real.pi / 180 ∧ |u 1| ≤ 2}

/-- Lateral vehicle state constraint set
$\mathcal{X} = \{x \in \mathbb{R}^4 \mid |x_0| \le 3 \land |x_1| \le 4 \land
|x_2| \le 20\pi/180 \land |x_3| \le 3\}$. -/
def lateralStateConstraint : Set (Fin 4 → ℝ) :=
  {x | |x 0| ≤ 3 ∧ |x 1| ≤ 4 ∧ |x 2| ≤ 20 * Real.pi / 180 ∧ |x 3| ≤ 3}

/-- Lateral vehicle disturbance interval $[0, 100]$. -/
def lateralDisturbanceInterval : Set (Unit → ℝ) :=
  {w | 0 ≤ w () ∧ w () ≤ 100}

/-- Hypercube facet template $\hat{S} = [\mathbb{I}_4 \ \ -\mathbb{I}_4]^\top \in
\mathbb{R}^{8 \times 4}$. -/
def lateralShat : Matrix (Fin 4 ⊕ Fin 4) (Fin 4) ℝ :=
  Matrix.of fun row col ↦
    match row with
    | Sum.inl i => if i = col then 1 else 0
    | Sum.inr i => if i = col then -1 else 0

/-- $4 \times 4$ linear transformation matrix $T$ used to construct the facet matrix
$F = \hat{S} T^{-1}$ of the lane-change example. -/
noncomputable def lateralTransformT : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 712 / 10000
    | 0, 1 => -2667 / 10000
    | 0, 2 => 2667 / 10000
    | 0, 3 => 712 / 10000
    | 1, 0 => 25077 / 10000
    | 1, 1 => 0
    | 1, 2 => 0
    | 1, 3 => -14923 / 10000
    | 2, 0 => -718 / 10000
    | 2, 1 => -24 / 10000
    | 2, 2 => -1472 / 10000
    | 2, 3 => -11 / 10000
    | 3, 0 => 0
    | 3, 1 => 11729 / 10000
    | 3, 2 => 18271 / 10000
    | 3, 3 => 0

/-- Nonsingularity guard for `lateralTransformT`: $\det(T) \ne 0$, confirming that
`lateralTransformT⁻¹` in `lateralFacetMatrix` is a genuine matrix inverse rather than a
totalized zero fallback. -/
theorem lateralTransformT_det_ne_zero : lateralTransformT.det ≠ 0 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
    lateralTransformT]
  norm_num

/-- Genuine two-sided invertibility of `lateralTransformT`. -/
theorem lateralTransformT_mul_inv :
    lateralTransformT * lateralTransformT⁻¹ = 1 ∧
      lateralTransformT⁻¹ * lateralTransformT = 1 := by
  have hunit : IsUnit lateralTransformT.det := isUnit_iff_ne_zero.mpr lateralTransformT_det_ne_zero
  exact ⟨Matrix.mul_nonsing_inv lateralTransformT hunit,
    Matrix.nonsing_inv_mul lateralTransformT hunit⟩

/-- Facet matrix $F = \hat{S} T^{-1} \in \mathbb{R}^{8 \times 4}$ of the lane-change CCTMPC
controller. -/
noncomputable def lateralFacetMatrix : Matrix (Fin 4 ⊕ Fin 4) (Fin 4) ℝ :=
  lateralShat * lateralTransformT⁻¹

/-- Dispersion weight matrix $Q_{\mathrm{v}} = \mathrm{blkd}(10^{-3} \mathbb{I}_4,
10^{-2} \mathbb{I}_2)$ of the lane-change example. -/
noncomputable def lateralQv : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℝ :=
  blockDiag2 ((1000⁻¹ : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))
    ((100⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))

/-- Center tracking weight matrix $Q_{\mathrm{c}} = \mathrm{blkd}(10^2 \mathbb{I}_4,
10^{-2} \mathbb{I}_2)$ of the lane-change example. -/
noncomputable def lateralQc : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℝ :=
  blockDiag2 ((100 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))
    ((100⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))

/-- Reference tracking weight matrix $Q_{\mathrm{r}} = 10 \mathbb{I}_1$ of the lane-change
example. -/
def lateralQr : Matrix Unit Unit ℝ :=
  (10 : ℝ) • (1 : Matrix Unit Unit ℝ)

/-- Stage tracking weight matrix $Q = \mathrm{blkd}(10^{-3} \mathbb{I}_8,
10^{-2} \mathbb{I}_{32})$ of the lane-change example ($m = 8, v = 16, n_u = 2$). -/
noncomputable def lateralTrackingQ :
    Matrix ((Fin 4 ⊕ Fin 4) ⊕ (Fin 16 × Fin 2)) ((Fin 4 ⊕ Fin 4) ⊕ (Fin 16 × Fin 2)) ℝ :=
  blockDiag2
    ((1000⁻¹ : ℝ) • (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ))
    ((100⁻¹ : ℝ) • (1 : Matrix (Fin 16 × Fin 2) (Fin 16 × Fin 2) ℝ))

/-- Terminal tracking weight matrix $P = (1 - \gamma^2)^{-1} Q$ of the lane-change example. -/
noncomputable def lateralTerminalP :
    Matrix ((Fin 4 ⊕ Fin 4) ⊕ (Fin 16 × Fin 2)) ((Fin 4 ⊕ Fin 4) ⊕ (Fin 16 × Fin 2)) ℝ :=
  lyapunovTerminalMatrix exampleGamma lateralTrackingQ

/-- All weight matrices of the lane-change example (`lateralQv`, `lateralQc`, `lateralQr`,
`lateralTrackingQ`, `lateralTerminalP`) are positive definite and satisfy
$Q + \gamma^2 P \preceq P$. -/
theorem posDef_lateralWeights :
    lateralQv.PosDef ∧
      lateralQc.PosDef ∧
      lateralQr.PosDef ∧
      lateralTrackingQ.PosDef ∧
      lateralTerminalP.PosDef ∧
      (lateralTerminalP - (lateralTrackingQ + exampleGamma ^ 2 • lateralTerminalP)).PosSemidef := by
  have hQv : lateralQv.PosDef :=
    posDef_blockDiag2 (posDef_smul_one (by norm_num)) (posDef_smul_one (by norm_num))
  have hQc : lateralQc.PosDef :=
    posDef_blockDiag2 (posDef_smul_one (by norm_num)) (posDef_smul_one (by norm_num))
  have hQr : lateralQr.PosDef := posDef_smul_one (by norm_num)
  have hQ : lateralTrackingQ.PosDef :=
    posDef_blockDiag2 (posDef_smul_one (by norm_num)) (posDef_smul_one (by norm_num))
  have hγ := exampleGamma_bounds
  have hP : lateralTerminalP.PosDef :=
    posDef_lyapunovTerminalMatrix hγ.1 hγ.2.1 hQ
  have hPQ :
      (lateralTerminalP - (lateralTrackingQ + exampleGamma ^ 2 • lateralTerminalP)).PosSemidef := by
    unfold lateralTerminalP
    exact posSemidef_sub_lyapunovTerminalMatrix hγ.1 hγ.2.1 lateralTrackingQ
  exact ⟨hQv, hQc, hQr, hQ, hP, hPQ⟩

/-! ### Online Model Adaptation and Multiplicative Uncertainty Reduction -/

variable {p p' v e m n_x n_u n_z : Type*}
variable [Fintype n_x] [Fintype n_u]

/-- If a state-input vector pair $(x, u) \in \mathbb{R}^{n_x} \times \mathbb{R}^{n_u}$ satisfies
$F(A_i x + B_i u) + d \le y^+$ at every vertex $(A_i, B_i)$, then $F(A' x + B' u) + d \le y^+$
holds for every pair $(A', B') \in \Delta(A, B)$. -/
theorem facet_le_of_mem_uncertaintyPolytope
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {d y_next : m → ℝ}
    {x : n_x → ℝ} {u : n_u → ℝ}
    (hvert : ∀ i : p, F *ᵥ (A i *ᵥ x + B i *ᵥ u) + d ≤ y_next)
    {A_cur : Matrix n_x n_x ℝ} {B_cur : Matrix n_x n_u ℝ}
    (hAB : (A_cur, B_cur) ∈ uncertaintyPolytope A B) :
    F *ᵥ (A_cur *ᵥ x + B_cur *ᵥ u) + d ≤ y_next := by
  have h_uncert :
      uncertaintyPolytope A B ⊆
        {AB' : Matrix n_x n_x ℝ × Matrix n_x n_u ℝ |
          F *ᵥ (AB'.1 *ᵥ x + AB'.2 *ᵥ u) + d ≤ y_next} := by
    rw [uncertaintyPolytope_def]
    refine convexHull_min ?_ ?_
    · rintro _ ⟨i, rfl⟩
      exact hvert i
    · intro AB₁ hAB₁ AB₂ hAB₂ a b ha hb hab
      simp only [Set.mem_ofPred_eq] at hAB₁ hAB₂ ⊢
      intro k
      have h1 := mul_le_mul_of_nonneg_left (hAB₁ k) ha
      have h2 := mul_le_mul_of_nonneg_left (hAB₂ k) hb
      have hd_ab : a * d k + b * d k = d k := by linear_combination d k * hab
      have hy_ab : a * y_next k + b * y_next k = y_next k := by
        linear_combination y_next k * hab
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at h1 h2 ⊢
      linarith
  exact @h_uncert (A_cur, B_cur) hAB

variable [Fintype m] [Fintype v]

/-- Online uncertainty reduction enlarges the polytopic tube transition set $\mathbb{S}$: if every
refined vertex model $(A'_{i'}, B'_{i'})$ lies in the coarse model uncertainty polytope
$\Delta(A, B)$, then $\mathbb{S}(A, B) \subseteq \mathbb{S}(A', B')$. -/
theorem transitionSet_subset_of_vertices_mem_uncertaintyPolytope
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {A' : p' → Matrix n_x n_x ℝ} {B' : p' → Matrix n_x n_u ℝ}
    (hsub : ∀ i' : p', (A' i', B' i') ∈ uncertaintyPolytope A B)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ)) :
    transitionSet A B F E V U d 𝒳 𝒰 ⊆ transitionSet A' B' F E V U d 𝒳 𝒰 := by
  intro tr htr
  rw [mem_transitionSet_iff] at htr ⊢
  refine ⟨htr.1, fun i' j ↦ ?_, htr.2.2.1, htr.2.2.2⟩
  have hvert : ∀ i : p, F *ᵥ (A i *ᵥ (V j *ᵥ tr.1) + B i *ᵥ (U j *ᵥ tr.2.1)) + d ≤ tr.2.2 := by
    intro i
    simpa [Matrix.mulVec_mulVec] using htr.2.1 i j
  simpa [Matrix.mulVec_mulVec] using facet_le_of_mem_uncertaintyPolytope hvert (hsub i')

/-- Online model refinement preserves feasibility of the implemented single-QP CCTMPC problem:
if every refined vertex model $(A'_{i'}, B'_{i'})$ lies in $\Delta(A, B)$, then any feasible
solution $(\mathbf{y}, \mathbf{u}, y_{\mathrm{s}}, u_{\mathrm{s}})$ under $(A, B)$ remains
feasible under $(A', B')$. -/
theorem isFeasibleImplementedCCTMPC_of_vertices_mem_uncertaintyPolytope
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {A' : p' → Matrix n_x n_x ℝ} {B' : p' → Matrix n_x n_u ℝ}
    (hsub : ∀ i' : p', (A' i', B' i') ∈ uncertaintyPolytope A B)
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {γ : ℝ} {N : ℕ} {x : n_x → ℝ}
    {y : ℕ → m → ℝ} {u : ℕ → v × n_u → ℝ}
    {y_s : m → ℝ} {u_s : v × n_u → ℝ}
    (hfeas : IsFeasibleImplementedCCTMPC A B F E V U d 𝒳 𝒰 γ N x y u y_s u_s) :
    IsFeasibleImplementedCCTMPC A' B' F E V U d 𝒳 𝒰 γ N x y u y_s u_s := by
  have hS := transitionSet_subset_of_vertices_mem_uncertaintyPolytope hsub F E V U d 𝒳 𝒰
  rw [isFeasibleImplementedCCTMPC_iff] at hfeas ⊢
  exact ⟨hfeas.1, hS hfeas.2.1, fun k hk ↦ hS (hfeas.2.2.1 k hk), hS hfeas.2.2.2⟩

/-- Online model refinement cannot increase the optimal CCTMPC cost $\mathcal{C}^*(x, r)$:
if every refined vertex model $(A'_{i'}, B'_{i'})$ lies in $\Delta(A, B)$, then
$\mathcal{C}^*_{(A', B')}(x, r) \le \mathcal{C}^*_{(A, B)}(x, r)$. -/
theorem implementedCCTMPCValue_le_of_vertices_mem_uncertaintyPolytope
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {A' : p' → Matrix n_x n_x ℝ} {B' : p' → Matrix n_x n_u ℝ}
    (hsub : ∀ i' : p', (A' i', B' i') ∈ uncertaintyPolytope A B)
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ}
    {P Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    {γ : ℝ} {N : ℕ} {x : n_x → ℝ} {r : n_z → ℝ}
    (hbdd' : BddBelow ((fun yu : (m → ℝ) × (v × n_u → ℝ) ↦ ℓ yu.1 yu.2 r) ''
      rciParameterSet A' B' F E V U d 𝒳 𝒰))
    (hfeas : (implementedCCTMPCFeasibleSet A B F E V U d 𝒳 𝒰 γ N x).Nonempty) :
    implementedCCTMPCValue A' B' F E V U d 𝒳 𝒰 ℓ P Q γ N x r ≤
      implementedCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N x r := by
  rw [implementedCCTMPCValue_def, implementedCCTMPCValue_def]
  refine csInf_le_csInf ?_ (hfeas.image _) ?_
  · refine ⟨optimalRCIValue A' B' F E V U d 𝒳 𝒰 ℓ r, ?_⟩
    rintro _ ⟨⟨y, u, y_s, u_s⟩, hsol, rfl⟩
    rw [implementedCCTMPCFeasibleSet_def, Set.mem_ofPred_eq] at hsol
    exact optimalRCIValue_le_implementedCCTMPCObj hP hQ hbdd' hsol
  · refine Set.image_mono fun sol hsol ↦ ?_
    rw [implementedCCTMPCFeasibleSet_def, Set.mem_ofPred_eq] at hsol ⊢
    exact isFeasibleImplementedCCTMPC_of_vertices_mem_uncertaintyPolytope hsub hsol

end LaneChangeManeuver

/-! ## Section 4.3: Computational Complexity and Joint Intended-Domain Non-Vacuity -/

section ComputationalAspects

/-- Number of scalar inequality constraints
$(N + 1) v [m(1 + p) + n_{\mathcal{X}} + n_{\mathcal{U}}] + m$
in the implemented single-QP CCTMPC scheme. -/
def cctmpcNumInequalityConstraints (N v m p n_X n_U : ℕ) : ℕ :=
  (N + 1) * v * (m * (1 + p) + n_X + n_U) + m

/-- Definitional expansion of `cctmpcNumInequalityConstraints`. -/
theorem cctmpcNumInequalityConstraints_def (N v m p n_X n_U : ℕ) :
    cctmpcNumInequalityConstraints N v m p n_X n_U =
      (N + 1) * v * (m * (1 + p) + n_X + n_U) + m := by
  unfold cctmpcNumInequalityConstraints; rfl

/-- Number of scalar optimization variables $(N + 1)(m + v n_u)$ in the implemented single-QP
CCTMPC scheme. -/
def cctmpcNumDecisionVariables (N m v n_u : ℕ) : ℕ :=
  (N + 1) * (m + v * n_u)

/-- Definitional expansion of `cctmpcNumDecisionVariables`. -/
theorem cctmpcNumDecisionVariables_def (N m v n_u : ℕ) :
    cctmpcNumDecisionVariables N m v n_u = (N + 1) * (m + v * n_u) := by
  unfold cctmpcNumDecisionVariables; rfl

/-- Concrete QP dimension counts for the illustrative 2D LTI example
($N = 5, m = 12, v = 12, p = 1, n_u = 1, n_{\mathcal{X}} = 4, n_{\mathcal{U}} = 2$) and the
lane-change LPV example
($N = 3, m = 8, v = 16, p = 4, n_u = 2, n_{\mathcal{X}} = 8, n_{\mathcal{U}} = 4$). -/
theorem cctmpcExamples_dimension_counts :
    cctmpcNumInequalityConstraints 5 12 12 1 4 2 = 2172 ∧
      cctmpcNumDecisionVariables 5 12 12 1 = 144 ∧
      cctmpcNumInequalityConstraints 3 16 8 4 8 4 = 3336 ∧
      cctmpcNumDecisionVariables 3 8 16 2 = 160 := by
  unfold cctmpcNumInequalityConstraints cctmpcNumDecisionVariables
  decide

/-- Box facet normal matrix $F \in \mathbb{R}^{4 \times 2}$ defining 2D axis-aligned rectangles
$X(y) = [-y_1, y_0] \times [-y_3, y_2]$. -/
def box2DFacetMatrix : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun k j ↦
    match k, j with
    | 0, 0 => 1
    | 1, 0 => -1
    | 2, 1 => 1
    | 3, 1 => -1
    | _, _ => 0

/-- Box configuration cone matrix $E \in \mathbb{R}^{2 \times 4}$ encoding
$y_0 + y_1 \ge 0$ and $y_2 + y_3 \ge 0$. -/
def box2DConfigMatrix : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun r k ↦
    match r, k with
    | 0, 0 => -1
    | 0, 1 => -1
    | 1, 2 => -1
    | 1, 3 => -1
    | _, _ => 0

/-- Box vertex modifier matrices $V_0, V_1, V_2, V_3 \in \mathbb{R}^{2 \times 4}$ mapping $y$ to
the four corners $(y_0, y_2), (-y_1, y_2), (y_0, -y_3), (-y_1, -y_3)$. -/
def box2DVertexMatrix : Fin 4 → Matrix (Fin 2) (Fin 4) ℝ
  | 0 => Matrix.of fun i k ↦
      match i, k with | 0, 0 => 1 | 1, 2 => 1 | _, _ => 0
  | 1 => Matrix.of fun i k ↦
      match i, k with | 0, 1 => -1 | 1, 2 => 1 | _, _ => 0
  | 2 => Matrix.of fun i k ↦
      match i, k with | 0, 0 => 1 | 1, 3 => -1 | _, _ => 0
  | 3 => Matrix.of fun i k ↦
      match i, k with | 0, 1 => -1 | 1, 3 => -1 | _, _ => 0

/-- `box2DVertexMatrix` is an exact vertex parameterization of the 2D box polytope
$X(y) = [-y_1, y_0] \times [-y_3, y_2]$ on the configuration cone
$y_0 + y_1 \ge 0,\ y_2 + y_3 \ge 0$. -/
theorem hasVertexParameterization_box2D :
    HasVertexParameterization box2DFacetMatrix box2DConfigMatrix box2DVertexMatrix := by
  rw [hasVertexParameterization_def]
  intro y hy
  rw [mem_configCone_iff] at hy
  have hy01 : 0 ≤ y 0 + y 1 := by
    have h := hy 0
    simp only [box2DConfigMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
      Pi.zero_apply] at h
    linarith
  have hy23 : 0 ≤ y 2 + y 3 := by
    have h := hy 1
    simp only [box2DConfigMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
      Pi.zero_apply] at h
    linarith
  have hv0 : box2DVertexMatrix 0 *ᵥ y = ![y 0, y 2] := by
    ext i; fin_cases i <;> simp [box2DVertexMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hv1 : box2DVertexMatrix 1 *ᵥ y = ![-y 1, y 2] := by
    ext i; fin_cases i <;> simp [box2DVertexMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hv2 : box2DVertexMatrix 2 *ᵥ y = ![y 0, -y 3] := by
    ext i; fin_cases i <;> simp [box2DVertexMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hv3 : box2DVertexMatrix 3 *ᵥ y = ![-y 1, -y 3] := by
    ext i; fin_cases i <;> simp [box2DVertexMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ext x
  constructor
  · intro hx
    rw [mem_configPolytope_iff] at hx
    have hx0_le : x 0 ≤ y 0 := by
      have h := hx 0
      simpa [box2DFacetMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
    have hx0_ge : -y 1 ≤ x 0 := by
      have h := hx 1
      have h' : -x 0 ≤ y 1 := by
        simpa [box2DFacetMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
      linarith
    have hx1_le : x 1 ≤ y 2 := by
      have h := hx 2
      simpa [box2DFacetMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
    have hx1_ge : -y 3 ≤ x 1 := by
      have h := hx 3
      have h' : -x 1 ≤ y 3 := by
        simpa [box2DFacetMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
      linarith
    have h1d : ∀ (t a b : ℝ), -b ≤ t → t ≤ a →
        ∃ c₀ c₁ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧ c₀ + c₁ = 1 ∧ c₀ * a + c₁ * (-b) = t := by
      intro t a b hlo hhi
      by_cases hab : a + b = 0
      · exact ⟨1, 0, by norm_num, by norm_num, by norm_num, by linarith⟩
      · have hpos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hab)
        refine ⟨(t + b) / (a + b), (a - t) / (a + b), div_nonneg (by linarith) hpos.le,
          div_nonneg (by linarith) hpos.le, ?_, ?_⟩
        · field_simp [hpos.ne']; ring
        · field_simp [hpos.ne']; ring
    obtain ⟨α₀, α₁, hα₀, hα₁, hα_sum, hα_eq⟩ := h1d (x 0) (y 0) (y 1) hx0_ge hx0_le
    obtain ⟨β₀, β₁, hβ₀, hβ₁, hβ_sum, hβ_eq⟩ := h1d (x 1) (y 2) (y 3) hx1_ge hx1_le
    let S := convexHull ℝ (Set.range fun j : Fin 4 ↦ box2DVertexMatrix j *ᵥ y)
    have hmem : ∀ j : Fin 4, box2DVertexMatrix j *ᵥ y ∈ S :=
      fun j ↦ subset_convexHull ℝ _ ⟨j, rfl⟩
    have htop : α₀ • (box2DVertexMatrix 0 *ᵥ y) + α₁ • (box2DVertexMatrix 1 *ᵥ y) ∈ S :=
      convex_convexHull ℝ _ (hmem 0) (hmem 1) hα₀ hα₁ hα_sum
    have hbot : α₀ • (box2DVertexMatrix 2 *ᵥ y) + α₁ • (box2DVertexMatrix 3 *ᵥ y) ∈ S :=
      convex_convexHull ℝ _ (hmem 2) (hmem 3) hα₀ hα₁ hα_sum
    have hcomb :
        β₀ • (α₀ • (box2DVertexMatrix 0 *ᵥ y) + α₁ • (box2DVertexMatrix 1 *ᵥ y)) +
          β₁ • (α₀ • (box2DVertexMatrix 2 *ᵥ y) + α₁ • (box2DVertexMatrix 3 *ᵥ y)) = x := by
      ext i
      fin_cases i
      · simp [hv0, hv1, hv2, hv3]
        linear_combination (β₀ + β₁) * hα_eq + x 0 * hβ_sum
      · simp [hv0, hv1, hv2, hv3]
        linear_combination (β₀ * y 2 - β₁ * y 3) * hα_sum + hβ_eq
    rw [← hcomb]
    exact convex_convexHull ℝ _ htop hbot hβ₀ hβ₁ hβ_sum
  · intro hx
    have hsub :
        convexHull ℝ (Set.range fun j : Fin 4 ↦ box2DVertexMatrix j *ᵥ y) ⊆
          configPolytope box2DFacetMatrix y := by
      refine convexHull_min ?_ (convex_configPolytope box2DFacetMatrix y)
      rintro _ ⟨j, rfl⟩
      rw [mem_configPolytope_iff]
      intro k
      fin_cases j <;> fin_cases k <;>
        simp [box2DFacetMatrix, box2DVertexMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Fin.sum_univ_four]
      all_goals linarith
    exact hsub hx

/-- Joint intended-domain non-vacuity verification on a genuinely non-degenerate 2D multi-vertex
multiplicative and additive uncertain system: $n_x = n_u = 2$, $p = 2$ with distinct vertex
dynamics $A_0 = \frac{1}{2} \mathbb{I}_2$ and open-loop unstable $A_1 = \frac{3}{2} \mathbb{I}_2$,
non-trivial additive disturbance set $\mathcal{W} = [-1/4, 1/4]^2$ ($d = (1/4, 1/4, 1/4, 1/4)$),
4-facet / 4-vertex configuration-constrained box polytopes, non-zero RCI tube
$X(y_{\mathrm{s}}) = [-1, 1]^2$, and non-zero initial state $x_0 = (1/2, -1/2)$. All standing
tube, invariance, contractive terminal, RCI feasibility, and implemented single-QP CCTMPC
hypotheses hold simultaneously. -/
theorem joint_nonvacuity_cctmpc :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦
      if i = 0 then (1 / 2 : ℝ) • 1 else (3 / 2 : ℝ) • 1
    let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let F : Matrix (Fin 4) (Fin 2) ℝ := box2DFacetMatrix
    let E : Matrix (Fin 2) (Fin 4) ℝ := box2DConfigMatrix
    let V : Fin 4 → Matrix (Fin 2) (Fin 4) ℝ := box2DVertexMatrix
    let U : Fin 4 → Matrix (Fin 2) (Fin 4 × Fin 2) ℝ := vertexControlMatrix
    let d : Fin 4 → ℝ := fun _ ↦ 1 / 4
    let 𝒳 : Set (Fin 2 → ℝ) := {x | (|x 0| ≤ 2) ∧ (|x 1| ≤ 2)}
    let 𝒰 : Set (Fin 2 → ℝ) := {u | (|u 0| ≤ 2) ∧ (|u 1| ≤ 2)}
    let 𝒲 : Set (Fin 2 → ℝ) := {w | (|w 0| ≤ 1 / 4) ∧ (|w 1| ≤ 1 / 4)}
    let Q : Matrix (Fin 4 ⊕ Fin 4 × Fin 2) (Fin 4 ⊕ Fin 4 × Fin 2) ℝ := 1
    let γ : ℝ := exampleGamma
    let P : Matrix (Fin 4 ⊕ Fin 4 × Fin 2) (Fin 4 ⊕ Fin 4 × Fin 2) ℝ :=
      lyapunovTerminalMatrix γ Q
    let x₀ : Fin 2 → ℝ := ![1 / 2, -1 / 2]
    let y_s : Fin 4 → ℝ := fun _ ↦ 1
    let u_s : Fin 4 × Fin 2 → ℝ := fun ju ↦ -(V ju.1 *ᵥ y_s) ju.2
    A 0 ≠ A 1 ∧
      x₀ ≠ 0 ∧
      HasVertexParameterization F E V ∧
      IsDisturbanceSupport F 𝒲 d ∧
      Convex ℝ 𝒳 ∧
      Convex ℝ 𝒰 ∧
      Q.PosDef ∧
      P.PosDef ∧
      0 ≤ γ ∧ γ < 1 ∧
      (P - (Q + γ ^ 2 • P)).PosSemidef ∧
      HasFeasibleRCI A B F E V U d 𝒳 𝒰 ∧
      IsRFIT (uncertaintyPolytope A B) 𝒳 𝒰 𝒲 (fun _ ↦ configPolytope F y_s) ∧
      IsFeasibleImplementedCCTMPC A B F E V U d 𝒳 𝒰 γ 5 x₀ (fun _ ↦ y_s) (fun _ ↦ u_s)
        y_s u_s := by
  intro A B F E V U d 𝒳 𝒰 𝒲 Q γ P x₀ y_s u_s
  have hA_ne : A 0 ≠ A 1 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [A] at h00
    norm_num at h00
  have hx0_ne : x₀ ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [x₀] at h0
  have hV : HasVertexParameterization F E V := hasVertexParameterization_box2D
  have hd : IsDisturbanceSupport F 𝒲 d := by
    rw [isDisturbanceSupport_def]
    intro w hw k
    rcases hw with ⟨hw0, hw1⟩
    rw [abs_le] at hw0 hw1
    fin_cases k <;>
      (simp [F, box2DFacetMatrix, d, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
       linarith)
  have hbox_conv : ∀ c : ℝ, Convex ℝ {z : Fin 2 → ℝ | |z 0| ≤ c ∧ |z 1| ≤ c} := by
    intro c z₁ hz₁ z₂ hz₂ a b ha hb hab
    refine ⟨?_, ?_⟩
    · calc
        |a * z₁ 0 + b * z₂ 0| ≤ |a * z₁ 0| + |b * z₂ 0| := abs_add_le _ _
        _ = a * |z₁ 0| + b * |z₂ 0| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * c + b * c := add_le_add
            (mul_le_mul_of_nonneg_left hz₁.1 ha) (mul_le_mul_of_nonneg_left hz₂.1 hb)
        _ = c := by linear_combination c * hab
    · calc
        |a * z₁ 1 + b * z₂ 1| ≤ |a * z₁ 1| + |b * z₂ 1| := abs_add_le _ _
        _ = a * |z₁ 1| + b * |z₂ 1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * c + b * c := add_le_add
            (mul_le_mul_of_nonneg_left hz₁.2 ha) (mul_le_mul_of_nonneg_left hz₂.2 hb)
        _ = c := by linear_combination c * hab
  have h𝒳 : Convex ℝ 𝒳 := hbox_conv 2
  have h𝒰 : Convex ℝ 𝒰 := hbox_conv 2
  have hQ : Q.PosDef := Matrix.PosDef.one
  have hγ := exampleGamma_bounds
  have hP : P.PosDef := posDef_lyapunovTerminalMatrix hγ.1 hγ.2.1 hQ
  have hPQ : (P - (Q + γ ^ 2 • P)).PosSemidef := by
    dsimp [P]
    exact posSemidef_sub_lyapunovTerminalMatrix hγ.1 hγ.2.1 Q
  have hV_ys : ∀ j : Fin 4, ∀ r : Fin 2, |((V j *ᵥ y_s) r)| ≤ 1 := by
    intro j r
    fin_cases j <;> fin_cases r <;>
      simp [V, box2DVertexMatrix, y_s, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hU_us : ∀ j : Fin 4, U j *ᵥ u_s = -(V j *ᵥ y_s) := by
    intro j
    ext r
    simp [U, vertexControlMatrix_def, u_s, Matrix.mulVec, dotProduct]
  have hys_tr : (y_s, u_s, y_s) ∈ transitionSet A B F E V U d 𝒳 𝒰 := by
    rw [mem_transitionSet_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r
      fin_cases r <;>
        simp [E, box2DConfigMatrix, y_s, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · intro i j k
      have hdyn_eq :
          A i *ᵥ (V j *ᵥ y_s) + B i *ᵥ (U j *ᵥ u_s) =
            (if i = 0 then (-1 / 2 : ℝ) else (1 / 2 : ℝ)) • (V j *ᵥ y_s) := by
        rw [hU_us j]
        ext r
        fin_cases i <;>
          (simp [A, B, Matrix.smul_mulVec]
           ring)
      dsimp only
      rw [hdyn_eq]
      have h0 := abs_le.mp (hV_ys j 0)
      have h1 := abs_le.mp (hV_ys j 1)
      generalize V j *ᵥ y_s = v at h0 h1 ⊢
      fin_cases i <;> fin_cases k <;>
        (simp [F, box2DFacetMatrix, d, y_s, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
         linarith)
    · intro j
      exact ⟨(hV_ys j 0).trans (by norm_num), (hV_ys j 1).trans (by norm_num)⟩
    · intro j
      rw [hU_us j]
      simp only [𝒰, Set.mem_ofPred_eq, Pi.neg_apply, abs_neg]
      exact ⟨(hV_ys j 0).trans (by norm_num), (hV_ys j 1).trans (by norm_num)⟩
  have hfeasRCI : HasFeasibleRCI A B F E V U d 𝒳 𝒰 := by
    rw [hasFeasibleRCI_def]
    exact ⟨(y_s, u_s), mem_rciParameterSet_iff.mpr hys_tr⟩
  have hRFIT : IsRFIT (uncertaintyPolytope A B) 𝒳 𝒰 𝒲 (fun _ ↦ configPolytope F y_s) :=
    isRFIT_configPolytope_of_forall_mem_transitionSet (fun _ ↦ ⟨u_s, hys_tr⟩) hV hd h𝒳 h𝒰
  have hfeasMPC :
      IsFeasibleImplementedCCTMPC A B F E V U d 𝒳 𝒰 γ 5 x₀ (fun _ ↦ y_s) (fun _ ↦ u_s)
        y_s u_s := by
    rw [isFeasibleImplementedCCTMPC_iff]
    refine ⟨?_, hys_tr, fun _ _ ↦ hys_tr, ?_⟩
    · intro k
      fin_cases k <;>
        (simp [F, box2DFacetMatrix, x₀, y_s, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
         norm_num)
    · rw [contractTarget_self]
      exact hys_tr
  exact ⟨hA_ne, hx0_ne, hV, hd, h𝒳, h𝒰, hQ, hP, hγ.1, hγ.2.1, hPQ, hfeasRCI, hRFIT, hfeasMPC⟩

private lemma fourSq_strictConvex (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ w : ℝ)
    (hw₀ : 0 < w) (hw₁ : w < 1)
    (hne : a₁ ≠ a₂ ∨ b₁ ≠ b₂ ∨ c₁ ≠ c₂ ∨ d₁ ≠ d₂) :
    ((1 - w) * a₁ + w * a₂ - 1) ^ 2 + ((1 - w) * b₁ + w * b₂ - 1) ^ 2 +
        ((1 - w) * c₁ + w * c₂) ^ 2 + ((1 - w) * d₁ + w * d₂) ^ 2 <
      (1 - w) * ((a₁ - 1) ^ 2 + (b₁ - 1) ^ 2 + c₁ ^ 2 + d₁ ^ 2) +
        w * ((a₂ - 1) ^ 2 + (b₂ - 1) ^ 2 + c₂ ^ 2 + d₂ ^ 2) := by
  have hdiff :
      ((1 - w) * ((a₁ - 1) ^ 2 + (b₁ - 1) ^ 2 + c₁ ^ 2 + d₁ ^ 2) +
          w * ((a₂ - 1) ^ 2 + (b₂ - 1) ^ 2 + c₂ ^ 2 + d₂ ^ 2)) -
        (((1 - w) * a₁ + w * a₂ - 1) ^ 2 + ((1 - w) * b₁ + w * b₂ - 1) ^ 2 +
          ((1 - w) * c₁ + w * c₂) ^ 2 + ((1 - w) * d₁ + w * d₂) ^ 2) =
        w * (1 - w) * ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 + (c₁ - c₂) ^ 2 + (d₁ - d₂) ^ 2) := by
    ring
  have hsum_pos : 0 < (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 + (c₁ - c₂) ^ 2 + (d₁ - d₂) ^ 2 := by
    rcases hne with h | h | h | h
    · have : 0 < (a₁ - a₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
      linarith [sq_nonneg (b₁ - b₂), sq_nonneg (c₁ - c₂), sq_nonneg (d₁ - d₂)]
    · have : 0 < (b₁ - b₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
      linarith [sq_nonneg (a₁ - a₂), sq_nonneg (c₁ - c₂), sq_nonneg (d₁ - d₂)]
    · have : 0 < (c₁ - c₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
      linarith [sq_nonneg (a₁ - a₂), sq_nonneg (b₁ - b₂), sq_nonneg (d₁ - d₂)]
    · have : 0 < (d₁ - d₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
      linarith [sq_nonneg (a₁ - a₂), sq_nonneg (b₁ - b₂), sq_nonneg (c₁ - c₂)]
  have hpos :
      0 < w * (1 - w) * ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 + (c₁ - c₂) ^ 2 + (d₁ - d₂) ^ 2) :=
    mul_pos (mul_pos hw₀ (sub_pos.mpr hw₁)) hsum_pos
  linarith

private lemma fourSq_sublevel_gt_half {a b c d : ℝ}
    (hle : (a - 1) ^ 2 + (b - 1) ^ 2 + c ^ 2 + d ^ 2 ≤ 1 / 5) :
    (1 / 2 : ℝ) < a ∧ (1 / 2 : ℝ) < b := by
  have ha : (a - 1) ^ 2 ≤ 1 / 5 := by linarith [sq_nonneg (b - 1), sq_nonneg c, sq_nonneg d]
  have hb : (b - 1) ^ 2 ≤ 1 / 5 := by linarith [sq_nonneg (a - 1), sq_nonneg c, sq_nonneg d]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Joint intended-domain non-vacuity verification for the non-circular repaired Corollary 1(ii)
(`corollary1_part_ii_repaired`): on the concrete damped 1D system $x^+ = \frac{1}{2} x + u + w$
with non-trivial additive disturbance $\mathcal{W} = [-1/4, 1/4]$ ($d = (1/4, 1/4)$), non-zero
state $x_t = 1/2$, non-zero disturbance $w_t = 1/4$, non-trivial RCI tube $X(y_{\mathrm{o}}) =
[-1, 1]$, and strictly convex continuous RCI cost
$\ell(y, u, 0) = (y_0 - 1)^2 + (y_1 - 1)^2 + u_0^2 + u_1^2$, every hypothesis of
`corollary1_part_ii_repaired` (including `IsStrictlyConvexRCIStageCost` and `HasStrictFacetSlack`
across the entire sublevel set $\{\ell \le 1/5\}$) is simultaneously satisfied and directly yields
its strict Lyapunov descent and convergence conclusions. -/
theorem joint_nonvacuity_repaired_corollary1 :
    let A : Unit → Matrix Unit Unit ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1 / 2
    let B : Unit → Matrix Unit Unit ℝ := fun _ ↦ 1
    let F : Matrix (Fin 2) Unit ℝ := errata1DFacetMatrix
    let E : Matrix Unit (Fin 2) ℝ := errata1DConfigMatrix
    let V : Fin 2 → Matrix Unit (Fin 2) ℝ := errata1DVertexMatrix
    let U : Fin 2 → Matrix Unit (Fin 2 × Unit) ℝ := vertexControlMatrix
    let d : Fin 2 → ℝ := fun _ ↦ 1 / 4
    let 𝒳 : Set (Unit → ℝ) := {x | -2 ≤ x () ∧ x () ≤ 2}
    let 𝒰 : Set (Unit → ℝ) := {u | -2 ≤ u () ∧ u () ≤ 2}
    let 𝒲 : Set (Unit → ℝ) := {w | |w ()| ≤ 1 / 4}
    let ℓ : (Fin 2 → ℝ) → (Fin 2 × Unit → ℝ) → (Unit → ℝ) → ℝ :=
      fun y u _ ↦ (y 0 - 1) ^ 2 + (y 1 - 1) ^ 2 + (u (0, ())) ^ 2 + (u (1, ())) ^ 2
    let Q : Matrix (Fin 2 ⊕ Fin 2 × Unit) (Fin 2 ⊕ Fin 2 × Unit) ℝ := 1
    let γ : ℝ := 1 / 2
    let P : Matrix (Fin 2 ⊕ Fin 2 × Unit) (Fin 2 ⊕ Fin 2 × Unit) ℝ := (2 : ℝ) • 1
    let y_o : Fin 2 → ℝ := fun _ ↦ 1
    let u_o : Fin 2 × Unit → ℝ := 0
    let x_seq : ℕ → Unit → ℝ := fun _ _ ↦ 1 / 2
    let lam_seq : ℕ → Fin 2 → ℝ := fun _ j ↦ if j = 0 then 3 / 4 else 1 / 4
    let w_seq : ℕ → Unit → ℝ := fun _ _ ↦ 1 / 4
    IsDisturbanceSupport F 𝒲 d ∧
      IsOptimalRCI A B F E V U d 𝒳 𝒰 ℓ 0 y_o u_o ∧
      IsStrictlyConvexRCIStageCost A B F E V U d 𝒳 𝒰 ℓ 0 ∧
      (∀ y_s u_s, (y_s, u_s) ∈ rciParameterSet A B F E V U d 𝒳 𝒰 →
          ℓ y_s u_s 0 ≤ 1 / 5 → HasStrictFacetSlack A B F V U d 𝒰 y_s) ∧
      (∀ t : ℕ,
        0 ≤ cctmpcLyapunov A B F E V U d 𝒳 𝒰 ℓ P Q γ 2 (x_seq t) 0 ∧
          (0 < cctmpcLyapunov A B F E V U d 𝒳 𝒰 ℓ P Q γ 2 (x_seq t) 0 →
            cctmpcLyapunov A B F E V U d 𝒳 𝒰 ℓ P Q γ 2 (x_seq (t + 1)) 0 <
              cctmpcLyapunov A B F E V U d 𝒳 𝒰 ℓ P Q γ 2 (x_seq t) 0)) ∧
      Tendsto (fun t ↦ implementedCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ 2 (x_seq t) 0)
        atTop (𝓝 (optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ 0)) ∧
      Tendsto (fun t ↦ cctmpcLyapunov A B F E V U d 𝒳 𝒰 ℓ P Q γ 2 (x_seq t) 0)
        atTop (𝓝 0) ∧
      (∀ t, x_seq (t + 1) =
        closedLoopNextState (A ()) (B ()) U (x_seq t) (lam_seq t) u_o (w_seq t)) := by
  intro A B F E V U d 𝒳 𝒰 𝒲 ℓ Q γ P y_o u_o x_seq lam_seq w_seq
  have hd : IsDisturbanceSupport F 𝒲 d := by
    rw [isDisturbanceSupport_def]
    intro w hw k
    change |w ()| ≤ 1 / 4 at hw
    have hw' := abs_le.mp hw
    fin_cases k <;>
      (simp [F, errata1DFacetMatrix_def, d, Matrix.mulVec, dotProduct]
       linarith)
  have h𝒳_conv : Convex ℝ 𝒳 := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    simp only [𝒳, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx₁ hx₂ ⊢
    exact ⟨by nlinarith, by nlinarith⟩
  have h𝒰_conv : Convex ℝ 𝒰 := by
    intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    simp only [𝒰, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu₁ hu₂ ⊢
    exact ⟨by nlinarith, by nlinarith⟩
  have h𝒳_closed : IsClosed 𝒳 :=
    (isClosed_le continuous_const (continuous_apply ())).inter
      (isClosed_le (continuous_apply ()) continuous_const)
  have h𝒰_closed : IsClosed 𝒰 :=
    (isClosed_le continuous_const (continuous_apply ())).inter
      (isClosed_le (continuous_apply ()) continuous_const)
  have hQ : Q.PosDef := Matrix.PosDef.one
  have hP : P.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hPQ : (P - (Q + γ ^ 2 • P)).PosSemidef := by
    have hEq :
        P - (Q + γ ^ 2 • P) =
          ((1 / 2 : ℝ) • (1 : Matrix (Fin 2 ⊕ Fin 2 × Unit) (Fin 2 ⊕ Fin 2 × Unit) ℝ)) := by
      ext i j
      simp only [P, Q, γ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hEq]
    exact Matrix.PosSemidef.one.smul (by norm_num)
  have hyo_tr : (y_o, u_o, y_o) ∈ transitionSet A B F E V U d 𝒳 𝒰 := by
    rw [mem_transitionSet_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ⟨⟩
      simp [E, errata1DConfigMatrix_def, y_o, Matrix.mulVec, dotProduct]
    · intro ⟨⟩ j k
      fin_cases j <;> fin_cases k <;>
        (simp [A, B, F, errata1DFacetMatrix_def, V, errata1DVertexMatrix_zero,
          errata1DVertexMatrix_one, U, vertexControlMatrix_def,
          d, y_o, u_o, Matrix.mul_apply, Matrix.mulVec, dotProduct]
         norm_num)
    · intro j
      fin_cases j <;>
        (simp [𝒳, V, errata1DVertexMatrix_zero, errata1DVertexMatrix_one,
          y_o, Matrix.mulVec, dotProduct]
         norm_num)
    · intro j
      fin_cases j <;>
        simp [𝒰, U, vertexControlMatrix_def, u_o]
  have hopt_o : IsOptimalRCI A B F E V U d 𝒳 𝒰 ℓ 0 y_o u_o := by
    rw [isOptimalRCI_def]
    refine ⟨mem_rciParameterSet_iff.mpr hyo_tr, fun y u _ ↦ ?_⟩
    dsimp only [ℓ, y_o, u_o]
    simp only [Pi.zero_apply]
    linarith [sq_nonneg (y 0 - 1), sq_nonneg (y 1 - 1),
      sq_nonneg (u (0, ())), sq_nonneg (u (1, ()))]
  have hstrict : IsStrictlyConvexRCIStageCost A B F E V U d 𝒳 𝒰 ℓ 0 := by
    rw [isStrictlyConvexRCIStageCost_def]
    refine ⟨convex_rciParameterSet A B F E V U d h𝒳_conv h𝒰_conv,
      fun z₁ _ z₂ _ hne a b ha hb hab ↦ ?_⟩
    change ℓ (a • z₁.1 + b • z₂.1) (a • z₁.2 + b • z₂.2) 0 <
      a * ℓ z₁.1 z₁.2 0 + b * ℓ z₂.1 z₂.2 0
    have ha_eq : a = 1 - b := by linarith
    have hb_lt : b < 1 := by linarith
    have hcoord : z₁.1 0 ≠ z₂.1 0 ∨ z₁.1 1 ≠ z₂.1 1 ∨
        z₁.2 (0, ()) ≠ z₂.2 (0, ()) ∨ z₁.2 (1, ()) ≠ z₂.2 (1, ()) := by
      by_contra h
      push Not at h
      apply hne
      ext k
      · fin_cases k
        · exact h.1
        · exact h.2.1
      · rcases k with ⟨j, ⟨⟩⟩
        fin_cases j
        · exact h.2.2.1
        · exact h.2.2.2
    dsimp only [ℓ]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha_eq]
    exact fourSq_strictConvex (z₁.1 0) (z₁.1 1) (z₁.2 (0, ())) (z₁.2 (1, ()))
      (z₂.1 0) (z₂.1 1) (z₂.2 (0, ())) (z₂.2 (1, ())) b hb hb_lt hcoord
  have hℓ_cont : Continuous (fun yu : (Fin 2 → ℝ) × (Fin 2 × Unit → ℝ) ↦ ℓ yu.1 yu.2 0) := by
    dsimp only [ℓ]
    fun_prop
  have hslack_sub :
      ∀ y_s u_s, (y_s, u_s) ∈ rciParameterSet A B F E V U d 𝒳 𝒰 →
        ℓ y_s u_s 0 ≤ 1 / 5 → HasStrictFacetSlack A B F V U d 𝒰 y_s := by
    intro y_s u_s _ hle
    obtain ⟨hy0_gt, hy1_gt⟩ := fourSq_sublevel_gt_half hle
    rw [hasStrictFacetSlack_def]
    refine ⟨0, fun j ↦ ?_, fun ⟨⟩ j k ↦ ?_⟩
    · fin_cases j <;> simp [𝒰, U, vertexControlMatrix_def]
    · fin_cases j <;> fin_cases k <;>
        (simp [A, B, F, errata1DFacetMatrix_def, V, errata1DVertexMatrix_zero,
          errata1DVertexMatrix_one, U, vertexControlMatrix_def, d, Matrix.mul_apply,
          Matrix.mulVec, dotProduct]
         linarith)
  have hopt_traj :
      ∀ t, IsOptimalImplementedCCTMPC A B F E V U d 𝒳 𝒰 ℓ P Q γ 2 (x_seq t) 0
        (fun _ ↦ y_o) (fun _ ↦ u_o) y_o u_o := by
    intro t
    rw [isOptimalImplementedCCTMPC_def]
    refine ⟨?_, fun y' u' y_s' u_s' _ ↦ ?_⟩
    · rw [isFeasibleImplementedCCTMPC_iff]
      refine ⟨?_, hyo_tr, fun _ _ ↦ hyo_tr, ?_⟩
      · intro k
        fin_cases k <;>
          (simp [F, errata1DFacetMatrix_def, x_seq, y_o, Matrix.mulVec, dotProduct]
           norm_num)
      · rw [contractTarget_self]
        exact hyo_tr
    · have h0 : implementedCCTMPCObj ℓ P Q 2 0 (fun _ ↦ y_o) (fun _ ↦ u_o) y_o u_o = 0 := by
        rw [implementedCCTMPCObj_def]
        simp [ℓ, y_o, u_o]
      rw [h0, implementedCCTMPCObj_def]
      have hℓ_nn : 0 ≤ ℓ y_s' u_s' 0 := by
        dsimp only [ℓ]; positivity
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range 2, trackingStageCost Q (y' k) (u' k) y_s' u_s' :=
        Finset.sum_nonneg fun k _ ↦ trackingStageCost_nonneg hQ.posSemidef _ _ _ _
      have hterm_nn : 0 ≤ trackingStageCost P (y' 2) (u' 2) y_s' u_s' :=
        trackingStageCost_nonneg hP.posSemidef _ _ _ _
      linarith
  have hC0_zero : implementedCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ 2 (x_seq 0) 0 = 0 := by
    rw [implementedCCTMPCValue_eq_of_isOptimalImplementedCCTMPC (hopt_traj 0),
      implementedCCTMPCObj_def]
    simp [ℓ, y_o, u_o]
  have hdyn : ∀ t, x_seq (t + 1) =
      closedLoopNextState (A ()) (B ()) U (x_seq t) (lam_seq t) u_o (w_seq t) := by
    intro t
    ext ⟨⟩
    simp [closedLoopNextState_def, mpcControlLaw_def, A, B, U, vertexControlMatrix_def,
      x_seq, lam_seq, u_o, w_seq, Matrix.mulVec, dotProduct]
    norm_num
  have hlam : ∀ t, IsVertexConvexComb V y_o (x_seq t) (lam_seq t) := by
    intro t
    rw [isVertexConvexComb_iff, isSimplexWeight_iff]
    refine ⟨⟨fun j ↦ by fin_cases j <;> norm_num [lam_seq], ?_⟩, ?_⟩
    · simp [lam_seq]; norm_num
    · ext ⟨⟩
      simp [lam_seq, V, errata1DVertexMatrix_zero, errata1DVertexMatrix_one,
        y_o, x_seq, Matrix.mulVec, dotProduct]
      norm_num
  have hconv :=
    corollary1_part_ii_repaired hP hQ (by norm_num [γ]) (by norm_num [γ]) hPQ hd
      h𝒳_conv h𝒰_conv h𝒳_closed h𝒰_closed (by omega) hopt_o hstrict hℓ_cont
      (fun _ ↦ vertex_mem_uncertaintyPolytope A B ())
      (fun _ ↦ by norm_num [𝒲, w_seq])
      hdyn hopt_traj hlam
      (fun y_s u_s hmem hle ↦ hslack_sub y_s u_s hmem (by rw [hC0_zero] at hle; linarith))
  exact ⟨hd, hopt_o, hstrict, hslack_sub, hconv.1, hconv.2.1, hconv.2.2.1, hdyn⟩

end ComputationalAspects

end Papers.arxiv_2405_03629
