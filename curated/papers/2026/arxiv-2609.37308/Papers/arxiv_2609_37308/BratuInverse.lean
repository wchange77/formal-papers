module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Luthfi Shahab, Gabriella Alfa
   Indahsari, Imam Mukhlash, Hadi Susanto, "Hybrid Joint-Selective Optimization: Reduced-Space
   Levenberg-Marquardt Refinement of Low-Dimensional Parameters of Interest", arXiv:2609.37308,
   https://arxiv.org/abs/2609.37308. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2609_37308.Defs
public import Papers.arxiv_2609_37308.Descent
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# HJSO Benchmark Formulation: Two-Parameter Bratu Equation Inverse Problem

This module formalizes the two-parameter nonlinear Bratu boundary-value inverse problem and its
Physics-Informed Neural Network (PINN) Hybrid Joint-Selective Optimization (HJSO) structure:

- Hard homogeneous Dirichlet trial ansatz `x (1 - x) ũ(x)` vanishing at `x = 0` and `x = 1`.
- Exact analytical reference profile `u*(x) = 2 log (cosh ϑ / cosh (ϑ (1 - 2x)))`, existence of
  `ϑ ∈ (0, 1)` solving `cosh ϑ = 2 ϑ`, and verification of `u*''(x) + 2 exp(u*(x)) = 0` with
  `u*(0) = u*(1) = 0`.
- Interior 99-point collocation grid `x_i = 0.01 (i + 1) ∈ (0, 1)`, physics residual vector
  `r_f`, vanishing residual on `u*` at `(λ₁*, λ₂*) = (2, 1)`, joint PINN loss `MSE_f + α² MSE_u`,
  reduced selective objective `Φ`, and selective objective compatibility (`c = 2 / N_f > 0`,
  `C = α² MSE_u`).
- Analytical `N_f × 2` POI Jacobian `[exp(λ₂ u(x_i)), λ₁ u(x_i) exp(λ₂ u(x_i))]`, partial
  derivative verification, nonsingular `2 × 2` damped Levenberg-Marquardt step solvability for
  `μ > 0`, accepted-step monotonicity, and conditional cycle-wise descent.

All results are proved under standard Lean axioms.

## Main declarations

- `bratuHardBC`, `bratuHardBC_zero`, `bratuHardBC_one`.
- `bratuExactSol`, `bratuExactSol_zero`, `bratuExactSol_one`, `exists_bratu_theta`,
  `bratuExactSol_solves_ode`.
- `bratuGridPt`, `bratuGridPt_mem_Ioo`, `bratuInitialPoi`, `poiVec2`.
- `bratuPhysicsResidual`, `bratuPhysicsResidual_exactSol_eq_zero`, `bratuMseF`, `bratuMseU`,
  `bratuJointLoss`, `bratuReducedObj`, `bratu_selective_compatible`.
- `bratuJacobian`, `hasDerivAt_bratuPhysicsResidual_lam1`, `hasDerivAt_bratuPhysicsResidual_lam2`.
- `bratuCandidateLMStep`, `bratuCandidateLMStep_isLMStep`, `bratuAcceptedLMStep`,
  `bratu_hjsoCycle_descent`, `bratu_grid_hjsoCycle_descent`.

## Source correspondence

- `main.tex` (`arXiv:2609.37308`, Subsection `subsec:bratu_inverse`,
  lines 1231-1528):
  - Equations `eq:bratu_general`–`eq:bratu_true_solution` (lines 1236-1276):
    `bratuExactSol`, `bratuExactSol_zero`, `bratuExactSol_one`, `exists_bratu_theta`,
    `bratuExactSol_solves_ode`.
  - Equations `eq:bratu_points`–`eq:bratu_lambda_initial` (lines 1280-1343):
    `bratuGridPt`, `bratuHardBC`, `bratuMseF`, `bratuMseU`, `bratuJointLoss`, `bratuInitialPoi`.
  - Equations `eq:bratu_parameter_partition`–`eq:pinn_special_jacobian` (lines 1347-1430):
    `bratuPhysicsResidual`, `bratuPhysicsResidual_exactSol_eq_zero`, `bratuReducedObj`,
    `bratu_selective_compatible`, `bratuJacobian`, `hasDerivAt_bratuPhysicsResidual_lam1`,
    `hasDerivAt_bratuPhysicsResidual_lam2`, `bratuCandidateLMStep_isLMStep`,
    `bratu_hjsoCycle_descent`, `bratu_grid_hjsoCycle_descent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_37308

open scoped Matrix

/-- Hard homogeneous Dirichlet trial ansatz `u(x) = x (1 - x) ũ(x)` on `[0, 1]`. -/
def bratuHardBC (uTilde : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * (1 - x) * uTilde x

theorem bratuHardBC_apply (uTilde : ℝ → ℝ) (x : ℝ) :
    bratuHardBC uTilde x = x * (1 - x) * uTilde x := by
  unfold bratuHardBC; rfl

/-- The hard boundary-condition ansatz vanishes identically at `x = 0`. -/
@[simp]
theorem bratuHardBC_zero (uTilde : ℝ → ℝ) : bratuHardBC uTilde 0 = 0 := by
  simp [bratuHardBC_apply]

/-- The hard boundary-condition ansatz vanishes identically at `x = 1`. -/
@[simp]
theorem bratuHardBC_one (uTilde : ℝ → ℝ) : bratuHardBC uTilde 1 = 0 := by
  simp [bratuHardBC_apply]

/-- Analytical reference profile `u*(x) = 2 log (cosh ϑ / cosh (ϑ (1 - 2x)))` for the Bratu
boundary-value problem. -/
noncomputable def bratuExactSol (ϑ x : ℝ) : ℝ :=
  2 * Real.log (Real.cosh ϑ / Real.cosh (ϑ * (1 - 2 * x)))

theorem bratuExactSol_apply (ϑ x : ℝ) :
    bratuExactSol ϑ x = 2 * Real.log (Real.cosh ϑ / Real.cosh (ϑ * (1 - 2 * x))) := by
  unfold bratuExactSol; rfl

/-- The exact Bratu profile satisfies the left Dirichlet boundary condition `u*(0) = 0`. -/
@[simp]
theorem bratuExactSol_zero (ϑ : ℝ) : bratuExactSol ϑ 0 = 0 := by
  rw [bratuExactSol_apply]
  simp [(Real.cosh_pos ϑ).ne']

/-- The exact Bratu profile satisfies the right Dirichlet boundary condition `u*(1) = 0`. -/
@[simp]
theorem bratuExactSol_one (ϑ : ℝ) : bratuExactSol ϑ 1 = 0 := by
  rw [bratuExactSol_apply]
  have harg : ϑ * (1 - 2 * (1 : ℝ)) = -ϑ := by ring
  rw [harg, Real.cosh_neg, div_self (Real.cosh_pos ϑ).ne', Real.log_one, mul_zero]

/-- Existence of a parameter `ϑ ∈ (0, 1)` solving the transcendental Bratu relation
`cosh ϑ = 2 ϑ` corresponding to reference parameters `(λ₁*, λ₂*) = (2, 1)`. -/
theorem exists_bratu_theta : ∃ ϑ ∈ Set.Ioo (0 : ℝ) 1, Real.cosh ϑ = 2 * ϑ := by
  let f : ℝ → ℝ := fun t ↦ Real.cosh t - 2 * t
  have hf_cont : Continuous f :=
    Real.continuous_cosh.sub (continuous_const.mul continuous_id)
  have hf0 : f 0 = 1 := by simp [f]
  have hf1 : f 1 < 0 := by
    have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hexp_neg1 : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hcosh1 : Real.cosh 1 < 2 := by rw [Real.cosh_eq]; linarith
    dsimp only [f]; linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := by
    rw [Set.mem_Icc, hf0]; exact ⟨hf1.le, zero_le_one⟩
  obtain ⟨ϑ, hϑIcc, hϑzero⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hf_cont.continuousOn hmem
  rw [Set.mem_Icc] at hϑIcc
  have hne0 : ϑ ≠ 0 := by rintro rfl; linarith [hf0, hϑzero]
  have hne1 : ϑ ≠ 1 := by rintro rfl; linarith [hf1, hϑzero]
  refine ⟨ϑ, ⟨lt_of_le_of_ne hϑIcc.1 hne0.symm, lt_of_le_of_ne hϑIcc.2 hne1⟩, ?_⟩
  dsimp only [f] at hϑzero
  linarith

private lemma hasDerivAt_bratuExactSol (ϑ x : ℝ) :
    HasDerivAt (bratuExactSol ϑ) (4 * ϑ * Real.tanh (ϑ * (1 - 2 * x))) x := by
  have hfun : bratuExactSol ϑ =
      fun y ↦ 2 * (Real.log (Real.cosh ϑ) - Real.log (Real.cosh (ϑ * (1 - 2 * y)))) := by
    ext y
    rw [bratuExactSol_apply, Real.log_div (Real.cosh_pos ϑ).ne' (Real.cosh_pos _).ne']
  rw [hfun]
  have hinner : HasDerivAt (fun y : ℝ ↦ ϑ * (1 - 2 * y)) (-2 * ϑ) x := by
    simpa [mul_comm, mul_assoc, mul_left_comm] using
      ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul 2)).const_mul ϑ
  have hlogcosh := HasDerivAt.comp x (Real.hasDerivAt_log_cosh (ϑ * (1 - 2 * x))) hinner
  change HasDerivAt (fun y ↦ Real.log (Real.cosh (ϑ * (1 - 2 * y))))
    (Real.tanh (ϑ * (1 - 2 * x)) * (-2 * ϑ)) x at hlogcosh
  have hsub := (hlogcosh.const_sub (Real.log (Real.cosh ϑ))).const_mul 2
  convert hsub using 1
  ring

private lemma hasDerivAt_deriv_bratuExactSol (ϑ x : ℝ) :
    HasDerivAt (deriv (bratuExactSol ϑ))
      (-(8 * ϑ ^ 2) / Real.cosh (ϑ * (1 - 2 * x)) ^ 2) x := by
  have hderiv_eq : deriv (bratuExactSol ϑ) = fun y ↦ 4 * ϑ * Real.tanh (ϑ * (1 - 2 * y)) :=
    funext fun y ↦ (hasDerivAt_bratuExactSol ϑ y).deriv
  rw [hderiv_eq]
  have hinner : HasDerivAt (fun y : ℝ ↦ ϑ * (1 - 2 * y)) (-2 * ϑ) x := by
    simpa [mul_comm, mul_assoc, mul_left_comm] using
      ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul 2)).const_mul ϑ
  have htanh := HasDerivAt.comp x (Real.hasDerivAt_tanh (ϑ * (1 - 2 * x))) hinner
  change HasDerivAt (fun y ↦ Real.tanh (ϑ * (1 - 2 * y)))
    ((1 / Real.cosh (ϑ * (1 - 2 * x)) ^ 2) * (-2 * ϑ)) x at htanh
  have hmul := htanh.const_mul (4 * ϑ)
  convert hmul using 1
  ring

/-- Whenever `cosh ϑ = 2 ϑ`, the analytical profile `bratuExactSol ϑ` satisfies the two-parameter
Bratu differential equation `u''(x) + 2 exp(u(x)) = 0` at reference parameters
`(λ₁*, λ₂*) = (2, 1)` for every `x ∈ ℝ`. -/
theorem bratuExactSol_solves_ode {ϑ : ℝ} (hϑ : Real.cosh ϑ = 2 * ϑ) (x : ℝ) :
    deriv (deriv (bratuExactSol ϑ)) x + 2 * Real.exp (bratuExactSol ϑ x) = 0 := by
  rw [(hasDerivAt_deriv_bratuExactSol ϑ x).deriv]
  set r := Real.cosh ϑ / Real.cosh (ϑ * (1 - 2 * x))
  have hr_pos : 0 < r := div_pos (Real.cosh_pos ϑ) (Real.cosh_pos _)
  have hexp : Real.exp (bratuExactSol ϑ x) = r ^ 2 := by
    rw [bratuExactSol_apply]
    change Real.exp (2 * Real.log r) = r ^ 2
    rw [two_mul, Real.exp_add, Real.exp_log hr_pos, sq]
  rw [hexp]
  dsimp only [r]
  rw [div_pow, hϑ]
  ring

/-- Interior uniform collocation grid `x_i = 0.01 (i + 1)` (`i : Fin 99`) on `(0, 1)`. -/
noncomputable def bratuGridPt (i : Fin 99) : ℝ :=
  (1 / 100 : ℝ) * ((i.val : ℝ) + 1)

@[simp]
theorem bratuGridPt_apply (i : Fin 99) :
    bratuGridPt i = (1 / 100 : ℝ) * ((i.val : ℝ) + 1) := by
  unfold bratuGridPt; rfl

/-- Every collocation grid point `bratuGridPt i` lies strictly inside `(0, 1)`. -/
theorem bratuGridPt_mem_Ioo (i : Fin 99) : bratuGridPt i ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [Set.mem_Ioo, bratuGridPt_apply]
  have hi : (i.val : ℝ) < 99 := by exact_mod_cast i.isLt
  have h0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg i.val
  constructor <;> linarith

/-- Zero initialization `(0, 0)ᵀ ∈ ℝ²` for the Bratu POI vector `(λ₁, λ₂)ᵀ`. -/
noncomputable def bratuInitialPoi : EuclideanSpace ℝ (Fin 2) := 0

/-- Embeds a pair of scalar Bratu parameters `(λ₁, λ₂)` into `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def poiVec2 (lam1 lam2 : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then lam1 else lam2

@[simp]
theorem poiVec2_ofLp_zero (lam1 lam2 : ℝ) : (poiVec2 lam1 lam2).ofLp 0 = lam1 := by
  unfold poiVec2; simp

@[simp]
theorem poiVec2_ofLp_one (lam1 lam2 : ℝ) : (poiVec2 lam1 lam2).ofLp 1 = lam2 := by
  unfold poiVec2; simp

/-- Collocation physics residual vector `r_f(w, λ₁, λ₂) ∈ ℝ^{n_F}` with `i`-th component
`u_xx(x_i; w) + λ₁ exp(λ₂ u(x_i; w))`. -/
noncomputable def bratuPhysicsResidual {p nF : ℕ} (u : EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (xF : Fin nF → ℝ) (w : EuclideanSpace ℝ (Fin p))
    (θpoi : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin nF) :=
  WithLp.toLp 2 fun i : Fin nF ↦
    deriv (deriv (u w)) (xF i) +
      θpoi.ofLp 0 * Real.exp (θpoi.ofLp 1 * u w (xF i))

@[simp]
theorem bratuPhysicsResidual_ofLp_apply {p nF : ℕ} (u : EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (xF : Fin nF → ℝ) (w : EuclideanSpace ℝ (Fin p))
    (θpoi : EuclideanSpace ℝ (Fin 2)) (i : Fin nF) :
    (bratuPhysicsResidual u xF w θpoi).ofLp i =
      deriv (deriv (u w)) (xF i) +
        θpoi.ofLp 0 * Real.exp (θpoi.ofLp 1 * u w (xF i)) := by
  unfold bratuPhysicsResidual; rfl

/-- At the exact analytical solution `bratuExactSol ϑ` (`cosh ϑ = 2 ϑ`) and true parameters
`(λ₁*, λ₂*) = (2, 1)`, the collocation physics residual vanishes identically on any grid `xF`. -/
theorem bratuPhysicsResidual_exactSol_eq_zero {p nF : ℕ}
    {u : EuclideanSpace ℝ (Fin p) → ℝ → ℝ} {w : EuclideanSpace ℝ (Fin p)} {ϑ : ℝ}
    (hϑ : Real.cosh ϑ = 2 * ϑ) (hu : u w = bratuExactSol ϑ) (xF : Fin nF → ℝ) :
    bratuPhysicsResidual u xF w (poiVec2 2 1) = 0 := by
  ext i
  simp [hu, one_mul, bratuExactSol_solves_ode hϑ (xF i)]

/-- Mean-squared physics residual loss `MSE_f = (1 / N_f) ∑_i r_f(x_i)²`. -/
noncomputable def bratuMseF {p nF : ℕ} (u : EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (xF : Fin nF → ℝ) (w : EuclideanSpace ℝ (Fin p))
    (θpoi : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / (nF : ℝ)) * ∑ i : Fin nF, ((bratuPhysicsResidual u xF w θpoi).ofLp i) ^ 2

@[simp]
theorem bratuMseF_apply {p nF : ℕ} (u : EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (xF : Fin nF → ℝ) (w : EuclideanSpace ℝ (Fin p))
    (θpoi : EuclideanSpace ℝ (Fin 2)) :
    bratuMseF u xF w θpoi =
      (1 / (nF : ℝ)) * ∑ i : Fin nF, ((bratuPhysicsResidual u xF w θpoi).ofLp i) ^ 2 := by
  unfold bratuMseF; rfl

/-- Mean-squared observation loss `MSE_u = (1 / N_u) ∑_i (u(x_i; w) - u*(x_i))²`. -/
noncomputable def bratuMseU {p nU : ℕ} (u : EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (xU : Fin nU → ℝ) (uStar : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / (nU : ℝ)) * ∑ i : Fin nU, (u w (xU i) - uStar (xU i)) ^ 2

@[simp]
theorem bratuMseU_apply {p nU : ℕ} (u : EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (xU : Fin nU → ℝ) (uStar : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin p)) :
    bratuMseU u xU uStar w =
      (1 / (nU : ℝ)) * ∑ i : Fin nU, (u w (xU i) - uStar (xU i)) ^ 2 := by
  unfold bratuMseU; rfl

/-- Joint PINN objective `L(w, λ₁, λ₂) = MSE_f(w, λ₁, λ₂) + α² MSE_u(w)` on `ParamVec p 2`. -/
noncomputable def bratuJointLoss {p nF nU : ℕ} (u : EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (xF : Fin nF → ℝ) (xU : Fin nU → ℝ) (uStar : ℝ → ℝ) (α : ℝ)
    (θ : ParamVec p 2) : ℝ :=
  bratuMseF u xF (remBlock θ) (poiBlock θ) + α ^ 2 * bratuMseU u xU uStar (remBlock θ)

@[simp]
theorem bratuJointLoss_apply {p nF nU : ℕ} (u : EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (xF : Fin nF → ℝ) (xU : Fin nU → ℝ) (uStar : ℝ → ℝ) (α : ℝ)
    (θ : ParamVec p 2) :
    bratuJointLoss u xF xU uStar α θ =
      bratuMseF u xF (remBlock θ) (poiBlock θ) + α ^ 2 * bratuMseU u xU uStar (remBlock θ) := by
  unfold bratuJointLoss; rfl

/-- Selective-phase reduced nonlinear least-squares objective
`Φ(λ₁, λ₂) = (1 / 2) ‖r_f(w̄, λ₁, λ₂)‖₂²` for frozen network parameters `w̄`. -/
noncomputable def bratuReducedObj {p nF : ℕ} (u : EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (xF : Fin nF → ℝ) (wBar : EuclideanSpace ℝ (Fin p))
    (θpoi : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  reducedLeastSquaresObj (bratuPhysicsResidual u xF wBar θpoi)

@[simp]
theorem bratuReducedObj_apply {p nF : ℕ} (u : EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (xF : Fin nF → ℝ) (wBar : EuclideanSpace ℝ (Fin p))
    (θpoi : EuclideanSpace ℝ (Fin 2)) :
    bratuReducedObj u xF wBar θpoi =
      reducedLeastSquaresObj (bratuPhysicsResidual u xF wBar θpoi) := by
  unfold bratuReducedObj; rfl

/-- Exact affine identity relating `bratuJointLoss` at frozen `w̄` to `bratuReducedObj` with
scaling factor `c = 2 / n_F` and POI-independent offset `C = α² MSE_u(w̄)`. -/
theorem bratuJointLoss_eq_selective {p nF nU : ℕ} (u : EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (xF : Fin nF → ℝ) (xU : Fin nU → ℝ) (uStar : ℝ → ℝ) (α : ℝ)
    (wBar : EuclideanSpace ℝ (Fin p)) (θpoi : EuclideanSpace ℝ (Fin 2)) :
    bratuJointLoss u xF xU uStar α (recombineBlock wBar θpoi) =
      (2 / (nF : ℝ)) * reducedLeastSquaresObj (bratuPhysicsResidual u xF wBar θpoi) +
        α ^ 2 * bratuMseU u xU uStar wBar := by
  rw [bratuJointLoss_apply, remBlock_recombineBlock, poiBlock_recombineBlock, bratuMseF_apply,
    reducedLeastSquaresObj_apply, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- Selective objective compatibility for the inverse Bratu PINN loss holds for every positive
collocation count `0 < n_F` with `c = 2 / n_F > 0` and `C = α² MSE_u(w̄)`. -/
theorem bratu_selective_compatible {p nF nU : ℕ} {u : EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {xF : Fin nF → ℝ} (hnF : 0 < nF) (xU : Fin nU → ℝ) (uStar : ℝ → ℝ) (α : ℝ)
    (wBar : EuclideanSpace ℝ (Fin p)) :
    IsSelectiveCompatible (bratuJointLoss u xF xU uStar α) (bratuPhysicsResidual u xF) wBar := by
  rw [isSelectiveCompatible_def]
  have hnF_pos : (0 : ℝ) < (nF : ℝ) := Nat.cast_pos.mpr hnF
  refine ⟨2 / (nF : ℝ), α ^ 2 * bratuMseU u xU uStar wBar, by positivity, ?_⟩
  exact bratuJointLoss_eq_selective u xF xU uStar α wBar

/-- Analytical `n_F × 2` Jacobian matrix `J_poi` of `bratuPhysicsResidual` with respect to
`(λ₁, λ₂)`, whose `i`-th row is `[exp(λ₂ u(x_i; w̄)), λ₁ u(x_i; w̄) exp(λ₂ u(x_i; w̄))]`. -/
noncomputable def bratuJacobian {p nF : ℕ} (u : EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (xF : Fin nF → ℝ) (wBar : EuclideanSpace ℝ (Fin p))
    (θpoi : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin nF) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if j = 0 then Real.exp (θpoi.ofLp 1 * u wBar (xF i))
    else θpoi.ofLp 0 * u wBar (xF i) * Real.exp (θpoi.ofLp 1 * u wBar (xF i))

@[simp]
theorem bratuJacobian_apply_zero {p nF : ℕ} (u : EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (xF : Fin nF → ℝ) (wBar : EuclideanSpace ℝ (Fin p))
    (θpoi : EuclideanSpace ℝ (Fin 2)) (i : Fin nF) :
    bratuJacobian u xF wBar θpoi i 0 = Real.exp (θpoi.ofLp 1 * u wBar (xF i)) := by
  unfold bratuJacobian; simp

@[simp]
theorem bratuJacobian_apply_one {p nF : ℕ} (u : EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (xF : Fin nF → ℝ) (wBar : EuclideanSpace ℝ (Fin p))
    (θpoi : EuclideanSpace ℝ (Fin 2)) (i : Fin nF) :
    bratuJacobian u xF wBar θpoi i 1 =
      θpoi.ofLp 0 * u wBar (xF i) * Real.exp (θpoi.ofLp 1 * u wBar (xF i)) := by
  unfold bratuJacobian; simp

/-- Partial derivative `∂r_f(x_i) / ∂λ₁ = exp(λ₂ u(x_i; w̄))` matching column `0` of
`bratuJacobian`. -/
theorem hasDerivAt_bratuPhysicsResidual_lam1 {p nF : ℕ}
    (u : EuclideanSpace ℝ (Fin p) → ℝ → ℝ) (xF : Fin nF → ℝ)
    (wBar : EuclideanSpace ℝ (Fin p)) (lam1 lam2 : ℝ) (i : Fin nF) :
    HasDerivAt (fun l1 : ℝ ↦ (bratuPhysicsResidual u xF wBar (poiVec2 l1 lam2)).ofLp i)
      (Real.exp (lam2 * u wBar (xF i))) lam1 := by
  have heq :
      (fun l1 : ℝ ↦ (bratuPhysicsResidual u xF wBar (poiVec2 l1 lam2)).ofLp i) =
        fun l1 : ℝ ↦ deriv (deriv (u wBar)) (xF i) + l1 * Real.exp (lam2 * u wBar (xF i)) := by
    ext l1; simp
  rw [heq]
  have hmul : HasDerivAt (fun l1 : ℝ ↦ l1 * Real.exp (lam2 * u wBar (xF i)))
      (Real.exp (lam2 * u wBar (xF i))) lam1 := by
    simpa only [id_eq, one_mul] using
      (hasDerivAt_id lam1).mul_const (Real.exp (lam2 * u wBar (xF i)))
  exact hmul.const_add (deriv (deriv (u wBar)) (xF i))

/-- Partial derivative `∂r_f(x_i) / ∂λ₂ = λ₁ u(x_i; w̄) exp(λ₂ u(x_i; w̄))` matching column `1`
of `bratuJacobian`. -/
theorem hasDerivAt_bratuPhysicsResidual_lam2 {p nF : ℕ}
    (u : EuclideanSpace ℝ (Fin p) → ℝ → ℝ) (xF : Fin nF → ℝ)
    (wBar : EuclideanSpace ℝ (Fin p)) (lam1 lam2 : ℝ) (i : Fin nF) :
    HasDerivAt (fun l2 : ℝ ↦ (bratuPhysicsResidual u xF wBar (poiVec2 lam1 l2)).ofLp i)
      (lam1 * u wBar (xF i) * Real.exp (lam2 * u wBar (xF i))) lam2 := by
  have heq :
      (fun l2 : ℝ ↦ (bratuPhysicsResidual u xF wBar (poiVec2 lam1 l2)).ofLp i) =
        fun l2 : ℝ ↦ deriv (deriv (u wBar)) (xF i) + lam1 * Real.exp (l2 * u wBar (xF i)) := by
    ext l2; simp
  rw [heq]
  have hlin : HasDerivAt (fun l2 : ℝ ↦ l2 * u wBar (xF i)) (u wBar (xF i)) lam2 := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id lam2).mul_const (u wBar (xF i))
  have hexp := HasDerivAt.comp lam2 (Real.hasDerivAt_exp (lam2 * u wBar (xF i))) hlin
  change HasDerivAt (fun l2 ↦ Real.exp (l2 * u wBar (xF i)))
    (Real.exp (lam2 * u wBar (xF i)) * u wBar (xF i)) lam2 at hexp
  have hterm := (hexp.const_mul lam1).const_add (deriv (deriv (u wBar)) (xF i))
  convert hterm using 1
  ring

/-- Unique damped Levenberg-Marquardt trial update
`θ_poi - (Jᵀ J + μ I₂)⁻¹ Jᵀ r_f` for the two-parameter Bratu selective problem. -/
noncomputable def bratuCandidateLMStep {p nF : ℕ} (u : EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (xF : Fin nF → ℝ) (μ : ℝ) (wBar : EuclideanSpace ℝ (Fin p))
    (θpoi : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let J := bratuJacobian u xF wBar θpoi
  let r := (bratuPhysicsResidual u xF wBar θpoi).ofLp
  WithLp.toLp 2 (θpoi.ofLp - (lmNormalMatrix J μ)⁻¹ *ᵥ lmRhs J r)

/-- For every `μ > 0`, `bratuCandidateLMStep` solves the `2 × 2` Levenberg-Marquardt normal
system `IsLMStep`. -/
theorem bratuCandidateLMStep_isLMStep {p nF : ℕ} (u : EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (xF : Fin nF → ℝ) {μ : ℝ} (hμ : 0 < μ) (wBar : EuclideanSpace ℝ (Fin p))
    (θpoi : EuclideanSpace ℝ (Fin 2)) :
    IsLMStep (bratuJacobian u xF wBar θpoi) (bratuPhysicsResidual u xF wBar θpoi).ofLp μ
      θpoi (bratuCandidateLMStep u xF μ wBar θpoi) := by
  set J := bratuJacobian u xF wBar θpoi
  set r := (bratuPhysicsResidual u xF wBar θpoi).ofLp
  have hpd : (lmNormalMatrix J μ).PosDef := lmNormalMatrix_posDef J hμ
  have hunit : IsUnit (lmNormalMatrix J μ).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  rw [isLMStep_def]
  have hdiff : θpoi.ofLp - (bratuCandidateLMStep u xF μ wBar θpoi).ofLp =
      (lmNormalMatrix J μ)⁻¹ *ᵥ lmRhs J r := by
    unfold bratuCandidateLMStep
    change θpoi.ofLp - (θpoi.ofLp - (lmNormalMatrix J μ)⁻¹ *ᵥ lmRhs J r) = _
    abel
  rw [hdiff, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- Accepted Levenberg-Marquardt selective update for the two-parameter Bratu subproblem,
retaining `bratuCandidateLMStep` whenever it does not increase `bratuReducedObj`. -/
noncomputable def bratuAcceptedLMStep {p nF : ℕ} (u : EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (xF : Fin nF → ℝ) (μ : ℝ) (wBar : EuclideanSpace ℝ (Fin p))
    (θpoi : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let cand := bratuCandidateLMStep u xF μ wBar θpoi
  if bratuReducedObj u xF wBar cand ≤ bratuReducedObj u xF wBar θpoi then cand else θpoi

/-- Every accepted Bratu LM selective update is monotone non-increasing on `bratuReducedObj`. -/
theorem bratuReducedObj_acceptedLMStep_le {p nF : ℕ} (u : EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (xF : Fin nF → ℝ) (μ : ℝ) (wBar : EuclideanSpace ℝ (Fin p))
    (θpoi : EuclideanSpace ℝ (Fin 2)) :
    bratuReducedObj u xF wBar (bratuAcceptedLMStep u xF μ wBar θpoi) ≤
      bratuReducedObj u xF wBar θpoi := by
  unfold bratuAcceptedLMStep
  dsimp only
  split_ifs with h
  · exact h
  · exact le_rfl

/-- Conditional cycle-wise descent instantiated on the two-parameter inverse Bratu PINN problem
(`0 < n_F`): whenever the joint phase does not increase `bratuJointLoss` and the selective LM
phase does not increase `bratuReducedObj`, the completed HJSO cycle does not increase
`bratuJointLoss`. -/
theorem bratu_hjsoCycle_descent {p nF nU : ℕ} {u : EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {xF : Fin nF → ℝ} (hnF : 0 < nF) {xU : Fin nU → ℝ} {uStar : ℝ → ℝ} {α : ℝ}
    {foUpdate : ParamVec p 2 → ParamVec p 2} {stopFO : ParamVec p 2 → Bool}
    {lmUpdate : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {stopLM : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin 2) → Bool}
    {tFO tLM : ℕ} {θ : ParamVec p 2}
    (hJoint : bratuJointLoss u xF xU uStar α (foPhase foUpdate stopFO tFO θ) ≤
      bratuJointLoss u xF xU uStar α θ)
    (hSel :
      bratuReducedObj u xF (remBlock (foPhase foUpdate stopFO tFO θ))
        (lmPhase lmUpdate stopLM (remBlock (foPhase foUpdate stopFO tFO θ)) tLM
          (poiBlock (foPhase foUpdate stopFO tFO θ))) ≤
      bratuReducedObj u xF (remBlock (foPhase foUpdate stopFO tFO θ))
        (poiBlock (foPhase foUpdate stopFO tFO θ))) :
    bratuJointLoss u xF xU uStar α (hjsoCycle foUpdate stopFO lmUpdate stopLM tFO tLM θ) ≤
      bratuJointLoss u xF xU uStar α θ := by
  apply conditional_cyclewise_descent (r := bratuPhysicsResidual u xF) hJoint
  · exact bratu_selective_compatible hnF xU uStar α _
  · simpa only [bratuReducedObj_apply] using hSel

/-- Concrete instantiation of `bratu_hjsoCycle_descent` on the 99-point Bratu collocation grid
`bratuGridPt` with hard Dirichlet boundary enforcement `bratuHardBC`, zero POI initialization
`bratuInitialPoi`, and accepted damped LM refinement `bratuAcceptedLMStep`. -/
theorem bratu_grid_hjsoCycle_descent {p : ℕ} (uTilde : EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (uStar : ℝ → ℝ) (α μ : ℝ)
    (stopLM : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin 2) → Bool)
    (tLM : ℕ) (w₀ : EuclideanSpace ℝ (Fin p)) :
    let uAnsatz : EuclideanSpace ℝ (Fin p) → ℝ → ℝ := fun w ↦ bratuHardBC (uTilde w)
    let θ₀ := recombineBlock w₀ bratuInitialPoi
    bratuJointLoss uAnsatz bratuGridPt bratuGridPt uStar α
      (hjsoCycle id (fun _ ↦ true) (bratuAcceptedLMStep uAnsatz bratuGridPt μ)
        stopLM 0 tLM θ₀) ≤
    bratuJointLoss uAnsatz bratuGridPt bratuGridPt uStar α θ₀ := by
  let uAnsatz : EuclideanSpace ℝ (Fin p) → ℝ → ℝ := fun w ↦ bratuHardBC (uTilde w)
  apply bratu_hjsoCycle_descent (u := uAnsatz) (by decide : 0 < 99) (by simp)
  exact lmPhase_monotone (Φ := bratuReducedObj uAnsatz bratuGridPt _) stopLM
    (bratuReducedObj_acceptedLMStep_le uAnsatz bratuGridPt μ _) tLM _

end Papers.arxiv_2609_37308
