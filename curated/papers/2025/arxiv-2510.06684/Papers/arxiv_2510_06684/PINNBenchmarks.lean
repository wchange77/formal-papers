module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kang An, Chenhao Si, Ming Yan, Shiqian Ma,
   "AutoBalance: An Automatic Balancing Framework for Training Physics-Informed Neural
   Networks", arXiv:2510.06684 (v1), https://arxiv.org/abs/2510.06684v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# PINN Loss Formulations, Evaluation Metrics, and Benchmark PDEs

This module formalizes the physics-informed neural network (PINN) forward and inverse loss
functionals, discrete test evaluation metrics, neural-network smoothness properties, and exact
analytical benchmark PDE solutions from An, Si, Yan, and Ma (`arXiv:2510.06684v1`):

1. **Forward and inverse PINN collocation losses (Section 3.1, Appendix A.1)**:
   For scalar-valued differential and boundary operators `D, B : (X → ℝ) → X → ℝ`, interior
   collocation points `x_r : Fin N_f → X`, boundary points `x_b : Fin N_b → X`, and weights
   `lamF, lamB : ℝ`, we define `pinnResidualLoss`, `pinnBoundaryLoss`, and `pinnCompositeLoss`,
   together with the inverse-problem observational loss `pinnDataObservationLoss` and composite
   inverse loss `pinnInverseLoss` for parameterized PDE operators `D : P → (X → ℝ) → X → ℝ`.
   We prove exact equivalences with `NeuralNetwork.physicsLoss`, `NeuralNetwork.boundaryLoss`,
   `NeuralNetwork.pinnLoss`, `NeuralNetwork.dataLoss`, and `NeuralNetwork.pinnDataLoss`,
   nonnegativity, exact-solution vanishing and characterization lemmas, and `ContDiff ℝ ⊤`
   smoothness for `Real.tanh`-activated `NeuralNetwork.ANN` scalar realizations and parameter- or
   shift-dependent loss functionals.
2. **Test evaluation metrics (Appendix A.3)**:
   We formalize the unnormalized sum of squared errors `testSumSquaredError` and the discrete
   $L^\infty$ norm `testLInfError` (guarded at `N = 0`), establish their nonnegativity, exact-match
   zero characterizations, bridges to `NeuralNetwork.maxAbsError` and
   `NumericalAnalysis.rootMeanSquareError`, and the sharp inequality
   `testLInfError u_hat u ≤ Real.sqrt (testSumSquaredError u_hat u)`.
3. **Exact analytical solutions for the three benchmark PDEs (Appendix A.2)**:
   - *1D reaction-diffusion system* on $[-\pi, \pi] \times [0, 1]$: `reactionDiffusionExact` and
     `reactionDiffusionSource`, with exact temporal and second spatial derivatives, PDE
     satisfaction $u_t = u_{xx} + R(x, t)$, odd reflection symmetry, homogeneous Dirichlet
     boundary values at $x = \pm\pi$, and initial profile at $t = 0$.
   - *2D Helmholtz equation* on $[-1, 1]^2$: `helmholtzExact` and `helmholtzSource`, with exact
     second partial derivatives, PDE satisfaction $u_{xx} + u_{yy} + k^2 u - q = 0$, homogeneous
     Dirichlet values on $\partial([-1, 1]^2)$ for any integer wavenumber $a \in \mathbb{Z}$, and
     specialization to the benchmark parameters $a = 5, k = 1$.
   - *2D Poisson inverse problem* on $[0, 1]^2$: `poissonInverseExactU`, `poissonInverseExactA`,
     and `poissonInverseSourceF`, establishing denominator lower bounds ($1 \le D(x, y)$ globally
     and $1/5 \le a(x, y)$ on $[0, 1]^2$), exact flux divergence identity
     $-\nabla \cdot (a \nabla u) = f$, and homogeneous Dirichlet boundary conditions on
     $\partial([0, 1]^2)$.
   Finally, we show that the exact solutions of all three benchmarks achieve zero forward or
   inverse PINN loss on arbitrary interior, boundary, and exact observation grids.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

In `namespace Papers.arxiv_2510_06684`:

- **PINN losses & smoothness**: `pinnResidualLoss`, `pinnResidualLoss_def`, `pinnBoundaryLoss`,
  `pinnBoundaryLoss_def`, `pinnCompositeLoss`, `pinnCompositeLoss_def`,
  `pinnDataObservationLoss`, `pinnDataObservationLoss_def`, `pinnInverseLoss`,
  `pinnInverseLoss_def`, `pinnResidualLoss_eq_physicsLoss`, `pinnResidualLoss_sub_eq_physicsLoss`,
  `pinnBoundaryLoss_eq_boundaryLoss`, `pinnBoundaryLoss_sub_eq_boundaryLoss`,
  `pinnCompositeLoss_eq_pinnLoss`, `pinnDataObservationLoss_eq_dataLoss`,
  `pinnInverseLoss_eq_pinnDataLoss`, `pinnCompositeLoss_nonneg`, `pinnInverseLoss_nonneg`,
  `pinnCompositeLoss_eq_zero_of_exact`, `pinnInverseLoss_eq_zero_of_exact`,
  `pinnCompositeLoss_eq_zero_iff`, `pinnInverseLoss_eq_zero_iff`,
  `ann_realizeEuclidScalar_tanh_contDiff`, `contDiff_pinnResidualLoss`,
  `contDiff_pinnCompositeLoss`, `contDiff_pinnInverseLoss`,
  `ann_shift_pinnResidualLoss_tanh_contDiff`, `ann_bias_pinnCompositeLoss_tanh_contDiff`.
- **Evaluation metrics**: `testSumSquaredError`, `testSumSquaredError_def`, `testLInfError`,
  `testLInfError_def`, `testSumSquaredError_nonneg`, `testLInfError_nonneg`,
  `testSumSquaredError_eq_zero_iff`, `testLInfError_eq_zero_iff`,
  `testLInfError_eq_zero_iff_of_pos`, `testLInfError_eq_maxAbsError`,
  `testLInfError_eq_maxAbsError_of_pos`, `testSumSquaredError_eq_card_mul_rootMeanSquareError_sq`,
  `testLInfError_le_sqrt_testSumSquaredError`.
- **Benchmark PDEs & exact solutions**: `reactionDiffusionExact`, `reactionDiffusionSource`,
  `reactionDiffusionExact_pde`, `reactionDiffusionExact_neg_x`,
  `reactionDiffusionExact_boundary_pi`, `reactionDiffusionExact_boundary_neg_pi`,
  `reactionDiffusionExact_initial`, `helmholtzExact`, `helmholtzSource`, `helmholtzExact_pde`,
  `helmholtzExact_boundary`, `helmholtzExact_benchmark_five_pde`,
  `helmholtzExact_benchmark_five_boundary`, `poissonInverseExactU`, `poissonInverseExactA`,
  `poissonInverseSourceF`, `one_le_poissonInverseDenom`, `poissonInverseExactA_pos`,
  `poissonInverseExactA_ge_one_fifth`, `poissonInverseExact_pde`,
  `poissonInverseExactU_boundary`, `reactionDiffusionExact_pinnCompositeLoss_eq_zero`,
  `helmholtzExact_pinnCompositeLoss_eq_zero`, `poissonInverseExact_pinnInverseLoss_eq_zero`.

## Source correspondence

From `main.tex` (`arXiv:2510.06684v1`):

- Section 3.1, Eqs.,,: `pinnResidualLoss`, `pinnBoundaryLoss`, `pinnCompositeLoss`,
  `pinnResidualLoss_eq_physicsLoss`, `pinnBoundaryLoss_eq_boundaryLoss`,
  `pinnCompositeLoss_eq_pinnLoss`, `ann_realizeEuclidScalar_tanh_contDiff`.
- Appendix A.1, Eqs.,,: `pinnDataObservationLoss`, `pinnInverseLoss`,
  `pinnDataObservationLoss_eq_dataLoss`, `pinnInverseLoss_eq_pinnDataLoss`.
- Appendix A.2: `reactionDiffusionExact`,
  `reactionDiffusionSource`, `helmholtzExact`, `helmholtzSource`, `poissonInverseExactU`,
  `poissonInverseExactA`, `poissonInverseSourceF`, and their PDE/boundary theorems.
- Appendix A.3, Eqs.,: `testSumSquaredError`,
  `testLInfError`, `testLInfError_eq_maxAbsError`, `testLInfError_le_sqrt_testSumSquaredError`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_06684

/-! ### Section 1: PINN Forward and Inverse Loss Formulations -/

section PINNLosses

variable {X : Type*}

/-- Mean-squared PDE residual collocation loss `(1 / N_f) * ∑ i : Fin N_f, (D u (x_r i)) ^ 2`. -/
noncomputable def pinnResidualLoss {N_f : ℕ} (D : (X → ℝ) → X → ℝ)
    (x_r : Fin N_f → X) (u : X → ℝ) : ℝ :=
  (1 / (N_f : ℝ)) * ∑ i : Fin N_f, (D u (x_r i)) ^ 2

/-- Definitional expansion of `pinnResidualLoss`. -/
lemma pinnResidualLoss_def {N_f : ℕ} (D : (X → ℝ) → X → ℝ) (x_r : Fin N_f → X) (u : X → ℝ) :
    pinnResidualLoss D x_r u = (1 / (N_f : ℝ)) * ∑ i : Fin N_f, (D u (x_r i)) ^ 2 := rfl

/-- Mean-squared boundary collocation loss `(1 / N_b) * ∑ j : Fin N_b, (B u (x_b j)) ^ 2`. -/
noncomputable def pinnBoundaryLoss {N_b : ℕ} (B : (X → ℝ) → X → ℝ)
    (x_b : Fin N_b → X) (u : X → ℝ) : ℝ :=
  (1 / (N_b : ℝ)) * ∑ j : Fin N_b, (B u (x_b j)) ^ 2

/-- Definitional expansion of `pinnBoundaryLoss`. -/
lemma pinnBoundaryLoss_def {N_b : ℕ} (B : (X → ℝ) → X → ℝ) (x_b : Fin N_b → X) (u : X → ℝ) :
    pinnBoundaryLoss B x_b u = (1 / (N_b : ℝ)) * ∑ j : Fin N_b, (B u (x_b j)) ^ 2 := rfl

/-- Weighted composite forward PINN loss `lamF * L_res + lamB * L_bc`. -/
noncomputable def pinnCompositeLoss {N_f N_b : ℕ} (lamF lamB : ℝ)
    (D B : (X → ℝ) → X → ℝ) (x_r : Fin N_f → X) (x_b : Fin N_b → X) (u : X → ℝ) : ℝ :=
  lamF * pinnResidualLoss D x_r u + lamB * pinnBoundaryLoss B x_b u

/-- Definitional expansion of `pinnCompositeLoss`. -/
lemma pinnCompositeLoss_def {N_f N_b : ℕ} (lamF lamB : ℝ)
    (D B : (X → ℝ) → X → ℝ) (x_r : Fin N_f → X) (x_b : Fin N_b → X) (u : X → ℝ) :
    pinnCompositeLoss lamF lamB D B x_r x_b u =
      lamF * pinnResidualLoss D x_r u + lamB * pinnBoundaryLoss B x_b u := rfl

/-- Mean-squared observational data loss `(1 / N_data) * ∑ j, (u (x_data j) - u_obs j) ^ 2`. -/
noncomputable def pinnDataObservationLoss {N_data : ℕ} (x_data : Fin N_data → X)
    (u_obs : Fin N_data → ℝ) (u : X → ℝ) : ℝ :=
  (1 / (N_data : ℝ)) * ∑ j : Fin N_data, (u (x_data j) - u_obs j) ^ 2

/-- Definitional expansion of `pinnDataObservationLoss`. -/
lemma pinnDataObservationLoss_def {N_data : ℕ} (x_data : Fin N_data → X)
    (u_obs : Fin N_data → ℝ) (u : X → ℝ) :
    pinnDataObservationLoss x_data u_obs u =
      (1 / (N_data : ℝ)) * ∑ j : Fin N_data, (u (x_data j) - u_obs j) ^ 2 := rfl

/-- Weighted composite inverse-problem PINN loss `lamF * L_res(a, u) + lamData * L_data(u)`. -/
noncomputable def pinnInverseLoss {P : Type*} {N_f N_data : ℕ} (lamF lamData : ℝ)
    (D : P → (X → ℝ) → X → ℝ) (x_r : Fin N_f → X)
    (x_data : Fin N_data → X) (u_obs : Fin N_data → ℝ) (a : P) (u : X → ℝ) : ℝ :=
  lamF * pinnResidualLoss (D a) x_r u + lamData * pinnDataObservationLoss x_data u_obs u

/-- Definitional expansion of `pinnInverseLoss`. -/
lemma pinnInverseLoss_def {P : Type*} {N_f N_data : ℕ} (lamF lamData : ℝ)
    (D : P → (X → ℝ) → X → ℝ) (x_r : Fin N_f → X)
    (x_data : Fin N_data → X) (u_obs : Fin N_data → ℝ) (a : P) (u : X → ℝ) :
    pinnInverseLoss lamF lamData D x_r x_data u_obs a u =
      lamF * pinnResidualLoss (D a) x_r u +
        lamData * pinnDataObservationLoss x_data u_obs u := rfl

private lemma mean_sq_eq_div_card {N : ℕ} (g : Fin N → ℝ) :
    (1 / (N : ℝ)) * ∑ i : Fin N, g i ^ 2 =
      (∑ i : Fin N, ‖g i‖ ^ 2) / (Fintype.card (Fin N) : ℝ) := by
  simp only [Real.norm_eq_abs, sq_abs, Fintype.card_fin]; ring

/-- `pinnResidualLoss` coincides with `NeuralNetwork.physicsLoss` with zero right-hand side. -/
theorem pinnResidualLoss_eq_physicsLoss {N_f : ℕ} (D : (X → ℝ) → X → ℝ)
    (x_r : Fin N_f → X) (u : X → ℝ) :
    pinnResidualLoss D x_r u = NeuralNetwork.physicsLoss D 0 x_r u := by
  rw [pinnResidualLoss_def, NeuralNetwork.physicsLoss_def, mean_sq_eq_div_card]
  simp only [NeuralNetwork.physicsResidual_apply, Pi.zero_apply, sub_zero]

/-- `pinnResidualLoss` for `v x ↦ D v x - f x` coincides with `NeuralNetwork.physicsLoss D f`. -/
theorem pinnResidualLoss_sub_eq_physicsLoss {N_f : ℕ} (D : (X → ℝ) → X → ℝ) (f : X → ℝ)
    (x_r : Fin N_f → X) (u : X → ℝ) :
    pinnResidualLoss (fun v x ↦ D v x - f x) x_r u = NeuralNetwork.physicsLoss D f x_r u := by
  rw [pinnResidualLoss_def, NeuralNetwork.physicsLoss_def, mean_sq_eq_div_card]
  simp only [NeuralNetwork.physicsResidual_apply]

/-- `pinnBoundaryLoss` coincides with `NeuralNetwork.boundaryLoss` with zero boundary target. -/
theorem pinnBoundaryLoss_eq_boundaryLoss {N_b : ℕ} (B : (X → ℝ) → X → ℝ)
    (x_b : Fin N_b → X) (u : X → ℝ) :
    pinnBoundaryLoss B x_b u = NeuralNetwork.boundaryLoss B 0 x_b u := by
  rw [pinnBoundaryLoss_def, NeuralNetwork.boundaryLoss_def, mean_sq_eq_div_card]
  simp only [Pi.zero_apply, sub_zero]

/-- `pinnBoundaryLoss` for `v x ↦ B v x - φ x` coincides with `NeuralNetwork.boundaryLoss B φ`. -/
theorem pinnBoundaryLoss_sub_eq_boundaryLoss {N_b : ℕ} (B : (X → ℝ) → X → ℝ) (φ : X → ℝ)
    (x_b : Fin N_b → X) (u : X → ℝ) :
    pinnBoundaryLoss (fun v x ↦ B v x - φ x) x_b u = NeuralNetwork.boundaryLoss B φ x_b u := by
  rw [pinnBoundaryLoss_def, NeuralNetwork.boundaryLoss_def, mean_sq_eq_div_card]

/-- `pinnCompositeLoss` coincides with `NeuralNetwork.pinnLoss` with zero forcing terms. -/
theorem pinnCompositeLoss_eq_pinnLoss {N_f N_b : ℕ} (lamF lamB : ℝ)
    (D B : (X → ℝ) → X → ℝ) (x_r : Fin N_f → X) (x_b : Fin N_b → X) (u : X → ℝ) :
    pinnCompositeLoss lamF lamB D B x_r x_b u =
      NeuralNetwork.pinnLoss lamF lamB D 0 B 0 x_r x_b u := by
  rw [pinnCompositeLoss_def, NeuralNetwork.pinnLoss_def,
    pinnResidualLoss_eq_physicsLoss, pinnBoundaryLoss_eq_boundaryLoss]

/-- `pinnDataObservationLoss` coincides with `NeuralNetwork.dataLoss`. -/
theorem pinnDataObservationLoss_eq_dataLoss {N_data : ℕ} (x_data : Fin N_data → X)
    (u_obs : Fin N_data → ℝ) (u : X → ℝ) :
    pinnDataObservationLoss x_data u_obs u = NeuralNetwork.dataLoss x_data u_obs u := by
  rw [pinnDataObservationLoss_def, NeuralNetwork.dataLoss_def, mean_sq_eq_div_card]

/-- `pinnInverseLoss` coincides with `NeuralNetwork.pinnDataLoss` with zero boundary weight. -/
theorem pinnInverseLoss_eq_pinnDataLoss {P : Type*} {N_f N_b N_data : ℕ}
    (lamF lamData : ℝ) (D : P → (X → ℝ) → X → ℝ) (B : (X → ℝ) → X → ℝ)
    (x_r : Fin N_f → X) (x_b : Fin N_b → X) (x_data : Fin N_data → X)
    (u_obs : Fin N_data → ℝ) (a : P) (u : X → ℝ) :
    pinnInverseLoss lamF lamData D x_r x_data u_obs a u =
      NeuralNetwork.pinnDataLoss lamF 0 lamData (D a) 0 B 0 x_r x_b x_data u_obs u := by
  rw [pinnInverseLoss_def, NeuralNetwork.pinnDataLoss_def, NeuralNetwork.pinnLoss_def,
    pinnResidualLoss_eq_physicsLoss, pinnDataObservationLoss_eq_dataLoss]
  ring

/-- `pinnResidualLoss` is always nonnegative. -/
theorem pinnResidualLoss_nonneg {N_f : ℕ} (D : (X → ℝ) → X → ℝ) (x_r : Fin N_f → X) (u : X → ℝ) :
    0 ≤ pinnResidualLoss D x_r u := by
  rw [pinnResidualLoss_eq_physicsLoss]; exact NeuralNetwork.physicsLoss_nonneg D 0 x_r u

/-- `pinnBoundaryLoss` is always nonnegative. -/
theorem pinnBoundaryLoss_nonneg {N_b : ℕ} (B : (X → ℝ) → X → ℝ) (x_b : Fin N_b → X) (u : X → ℝ) :
    0 ≤ pinnBoundaryLoss B x_b u := by
  rw [pinnBoundaryLoss_eq_boundaryLoss]; exact NeuralNetwork.boundaryLoss_nonneg B 0 x_b u

/-- `pinnDataObservationLoss` is always nonnegative. -/
theorem pinnDataObservationLoss_nonneg {N_data : ℕ} (x_data : Fin N_data → X)
    (u_obs : Fin N_data → ℝ) (u : X → ℝ) : 0 ≤ pinnDataObservationLoss x_data u_obs u := by
  rw [pinnDataObservationLoss_eq_dataLoss]; exact NeuralNetwork.dataLoss_nonneg x_data u_obs u

/-- `pinnCompositeLoss` is nonnegative whenever both loss weights are nonnegative. -/
theorem pinnCompositeLoss_nonneg {N_f N_b : ℕ} {lamF lamB : ℝ}
    (hF : 0 ≤ lamF) (hB : 0 ≤ lamB) (D B : (X → ℝ) → X → ℝ)
    (x_r : Fin N_f → X) (x_b : Fin N_b → X) (u : X → ℝ) :
    0 ≤ pinnCompositeLoss lamF lamB D B x_r x_b u := by
  rw [pinnCompositeLoss_eq_pinnLoss]; exact NeuralNetwork.pinnLoss_nonneg hF hB D 0 B 0 x_r x_b u

/-- `pinnInverseLoss` is nonnegative whenever both loss weights are nonnegative. -/
theorem pinnInverseLoss_nonneg {P : Type*} {N_f N_data : ℕ} {lamF lamData : ℝ}
    (hF : 0 ≤ lamF) (hdata : 0 ≤ lamData) (D : P → (X → ℝ) → X → ℝ)
    (x_r : Fin N_f → X) (x_data : Fin N_data → X) (u_obs : Fin N_data → ℝ)
    (a : P) (u : X → ℝ) : 0 ≤ pinnInverseLoss lamF lamData D x_r x_data u_obs a u :=
  add_nonneg (mul_nonneg hF (pinnResidualLoss_nonneg (D a) x_r u))
    (mul_nonneg hdata (pinnDataObservationLoss_nonneg x_data u_obs u))

/-- Any function `u` satisfying `D u (x_r i) = 0` on `x_r` has zero `pinnResidualLoss`. -/
theorem pinnResidualLoss_eq_zero_of_exact {N_f : ℕ} (D : (X → ℝ) → X → ℝ)
    (x_r : Fin N_f → X) {u : X → ℝ} (hD : ∀ i, D u (x_r i) = 0) :
    pinnResidualLoss D x_r u = 0 := by
  rw [pinnResidualLoss_eq_physicsLoss]; exact NeuralNetwork.physicsLoss_eq_zero_of_exact D 0 x_r hD

/-- Any function `u` satisfying `B u (x_b j) = 0` on `x_b` has zero `pinnBoundaryLoss`. -/
theorem pinnBoundaryLoss_eq_zero_of_exact {N_b : ℕ} (B : (X → ℝ) → X → ℝ)
    (x_b : Fin N_b → X) {u : X → ℝ} (hB : ∀ j, B u (x_b j) = 0) :
    pinnBoundaryLoss B x_b u = 0 := by
  rw [pinnBoundaryLoss_eq_boundaryLoss]
  exact NeuralNetwork.boundaryLoss_eq_zero_of_exact B 0 x_b hB

/-- Any function `u` matching all observations `u (x_data j) = u_obs j` has zero
`pinnDataObservationLoss`. -/
theorem pinnDataObservationLoss_eq_zero_of_exact {N_data : ℕ} (x_data : Fin N_data → X)
    (u_obs : Fin N_data → ℝ) {u : X → ℝ} (hdata : ∀ j, u (x_data j) = u_obs j) :
    pinnDataObservationLoss x_data u_obs u = 0 := by
  rw [pinnDataObservationLoss_eq_dataLoss]
  exact NeuralNetwork.dataLoss_eq_zero_of_exact x_data u_obs hdata

/-- Any exact solution satisfying `D u = 0` on `x_r` and `B u = 0` on `x_b` has zero
`pinnCompositeLoss`. -/
theorem pinnCompositeLoss_eq_zero_of_exact {N_f N_b : ℕ} (lamF lamB : ℝ)
    (D B : (X → ℝ) → X → ℝ) (x_r : Fin N_f → X) (x_b : Fin N_b → X) {u : X → ℝ}
    (hD : ∀ i, D u (x_r i) = 0) (hB : ∀ j, B u (x_b j) = 0) :
    pinnCompositeLoss lamF lamB D B x_r x_b u = 0 := by
  rw [pinnCompositeLoss_def, pinnResidualLoss_eq_zero_of_exact D x_r hD,
    pinnBoundaryLoss_eq_zero_of_exact B x_b hB, mul_zero, mul_zero, add_zero]

/-- Any pair `(a, u)` satisfying `D a u = 0` on `x_r` and matching observations on `x_data` has
zero `pinnInverseLoss`. -/
theorem pinnInverseLoss_eq_zero_of_exact {P : Type*} {N_f N_data : ℕ} (lamF lamData : ℝ)
    (D : P → (X → ℝ) → X → ℝ) (x_r : Fin N_f → X) (x_data : Fin N_data → X)
    (u_obs : Fin N_data → ℝ) {a : P} {u : X → ℝ}
    (hD : ∀ i, D a u (x_r i) = 0) (hdata : ∀ j, u (x_data j) = u_obs j) :
    pinnInverseLoss lamF lamData D x_r x_data u_obs a u = 0 := by
  rw [pinnInverseLoss_def, pinnResidualLoss_eq_zero_of_exact (D a) x_r hD,
    pinnDataObservationLoss_eq_zero_of_exact x_data u_obs hdata, mul_zero, mul_zero, add_zero]

private lemma mean_sq_eq_zero_iff {N : ℕ} (hN : 0 < N) (g : Fin N → ℝ) :
    (1 / (N : ℝ)) * ∑ i : Fin N, g i ^ 2 = 0 ↔ ∀ i, g i = 0 := by
  have hne : (1 / (N : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  rw [mul_eq_zero, or_iff_right hne, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp

private lemma weighted_mean_sq_add_eq_zero_iff {N₁ N₂ : ℕ} (h₁ : 0 < N₁) (h₂ : 0 < N₂)
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (g₁ : Fin N₁ → ℝ) (g₂ : Fin N₂ → ℝ) :
    w₁ * ((1 / (N₁ : ℝ)) * ∑ i, g₁ i ^ 2) + w₂ * ((1 / (N₂ : ℝ)) * ∑ j, g₂ j ^ 2) = 0 ↔
      (∀ i, g₁ i = 0) ∧ (∀ j, g₂ j = 0) := by
  have hnn : ∀ {N : ℕ} (g : Fin N → ℝ), 0 ≤ (1 / (N : ℝ)) * ∑ i, g i ^ 2 := fun g ↦
    mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [add_eq_zero_iff_of_nonneg (mul_nonneg hw₁.le (hnn g₁)) (mul_nonneg hw₂.le (hnn g₂)),
    mul_eq_zero, or_iff_right hw₁.ne', mean_sq_eq_zero_iff h₁,
    mul_eq_zero, or_iff_right hw₂.ne', mean_sq_eq_zero_iff h₂]

/-- On nonempty grids (`0 < N_f`, `0 < N_b`) with positive weights, `pinnCompositeLoss` vanishes
iff both residuals vanish at all sampled points. -/
theorem pinnCompositeLoss_eq_zero_iff {N_f N_b : ℕ} (hNf : 0 < N_f) (hNb : 0 < N_b)
    {lamF lamB : ℝ} (hF : 0 < lamF) (hB : 0 < lamB)
    (D B : (X → ℝ) → X → ℝ) (x_r : Fin N_f → X) (x_b : Fin N_b → X) (u : X → ℝ) :
    pinnCompositeLoss lamF lamB D B x_r x_b u = 0 ↔
      (∀ i, D u (x_r i) = 0) ∧ (∀ j, B u (x_b j) = 0) :=
  weighted_mean_sq_add_eq_zero_iff hNf hNb hF hB _ _

/-- On nonempty grids (`0 < N_f`, `0 < N_data`) with positive weights, `pinnInverseLoss` vanishes
iff the PDE residual vanishes on `x_r` and `u` matches `u_obs` on `x_data`. -/
theorem pinnInverseLoss_eq_zero_iff {P : Type*} {N_f N_data : ℕ} (hNf : 0 < N_f)
    (hNd : 0 < N_data) {lamF lamData : ℝ} (hF : 0 < lamF) (hdata : 0 < lamData)
    (D : P → (X → ℝ) → X → ℝ) (x_r : Fin N_f → X) (x_data : Fin N_data → X)
    (u_obs : Fin N_data → ℝ) (a : P) (u : X → ℝ) :
    pinnInverseLoss lamF lamData D x_r x_data u_obs a u = 0 ↔
      (∀ i, D a u (x_r i) = 0) ∧ (∀ j, u (x_data j) = u_obs j) := by
  rw [pinnInverseLoss_def, pinnResidualLoss_def, pinnDataObservationLoss_def,
    weighted_mean_sq_add_eq_zero_iff hNf hNd hF hdata]
  simp only [sub_eq_zero]

/-- Every `Real.tanh`-activated Euclidean scalar realization of a `NeuralNetwork.ANN` is
`ContDiff ℝ ⊤`. -/
theorem ann_realizeEuclidScalar_tanh_contDiff (net : NeuralNetwork.ANN) {d : ℕ}
    (hin : net.inDim = d) (hout : net.outDim = 1) :
    ContDiff ℝ ⊤ (net.realizeEuclidScalar Real.tanh hin hout) :=
  net.contDiff_realizeEuclidScalar_tanh hin hout

/-- Smoothness (`ContDiff ℝ k`) of `pinnResidualLoss` with respect to parameters `w : W`. -/
theorem contDiff_pinnResidualLoss {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {N_f : ℕ} {k : WithTop ℕ∞} (D : (X → ℝ) → X → ℝ) (x_r : Fin N_f → X)
    (u : W → X → ℝ) (hu : ∀ i, ContDiff ℝ k (fun w ↦ D (u w) (x_r i))) :
    ContDiff ℝ k (fun w ↦ pinnResidualLoss D x_r (u w)) :=
  contDiff_const.mul (ContDiff.sum fun i _ ↦ (hu i).pow 2)

/-- Smoothness (`ContDiff ℝ k`) of `pinnCompositeLoss` with respect to parameters `w : W`. -/
theorem contDiff_pinnCompositeLoss {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {N_f N_b : ℕ} {k : WithTop ℕ∞} (lamF lamB : ℝ)
    (D B : (X → ℝ) → X → ℝ) (x_r : Fin N_f → X) (x_b : Fin N_b → X) (u : W → X → ℝ)
    (hD : ∀ i, ContDiff ℝ k (fun w ↦ D (u w) (x_r i)))
    (hB : ∀ j, ContDiff ℝ k (fun w ↦ B (u w) (x_b j))) :
    ContDiff ℝ k (fun w ↦ pinnCompositeLoss lamF lamB D B x_r x_b (u w)) :=
  (contDiff_const.mul (contDiff_pinnResidualLoss D x_r u hD)).add
    (contDiff_const.mul (contDiff_const.mul (ContDiff.sum fun j _ ↦ (hB j).pow 2)))

/-- Smoothness (`ContDiff ℝ k`) of `pinnInverseLoss` with respect to joint parameters `w : W`. -/
theorem contDiff_pinnInverseLoss {W P : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {N_f N_data : ℕ} {k : WithTop ℕ∞} (lamF lamData : ℝ)
    (D : P → (X → ℝ) → X → ℝ) (x_r : Fin N_f → X) (x_data : Fin N_data → X)
    (u_obs : Fin N_data → ℝ) (a : W → P) (u : W → X → ℝ)
    (hD : ∀ i, ContDiff ℝ k (fun w ↦ D (a w) (u w) (x_r i)))
    (hu : ∀ j, ContDiff ℝ k (fun w ↦ u w (x_data j))) :
    ContDiff ℝ k (fun w ↦ pinnInverseLoss lamF lamData D x_r x_data u_obs (a w) (u w)) :=
  (contDiff_const.mul (contDiff_const.mul (ContDiff.sum fun i _ ↦ (hD i).pow 2))).add
    (contDiff_const.mul (contDiff_const.mul
      (ContDiff.sum fun j _ ↦ ((hu j).sub contDiff_const).pow 2)))

/-- Evaluating `pinnResidualLoss` of a `Real.tanh`-activated `NeuralNetwork.ANN` scalar
realization on shifted collocation points `x ↦ x_r i + x` is `ContDiff ℝ ⊤`. -/
theorem ann_shift_pinnResidualLoss_tanh_contDiff (net : NeuralNetwork.ANN) {d N_f : ℕ}
    (hin : net.inDim = d) (hout : net.outDim = 1)
    (x_r : Fin N_f → EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦
      pinnResidualLoss (fun v y ↦ v y) (fun i ↦ x_r i + x)
        (net.realizeEuclidScalar Real.tanh hin hout)) :=
  contDiff_const.mul (ContDiff.sum fun _ _ ↦
    ((ann_realizeEuclidScalar_tanh_contDiff net hin hout).comp
      (contDiff_const.add contDiff_id)).pow 2)

/-- Varying the scalar output bias `b : ℝ` of a `Real.tanh`-activated `NeuralNetwork.ANN`
yields a `ContDiff ℝ ⊤` composite PINN loss function. -/
theorem ann_bias_pinnCompositeLoss_tanh_contDiff (net : NeuralNetwork.ANN) {d N_f N_b : ℕ}
    (hin : net.inDim = d) (hout : net.outDim = 1) (lamF lamB : ℝ)
    (f φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_r : Fin N_f → EuclideanSpace ℝ (Fin d)) (x_b : Fin N_b → EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ⊤ (fun b : ℝ ↦
      pinnCompositeLoss lamF lamB (fun v x ↦ v x - f x) (fun v x ↦ v x - φ x) x_r x_b
        (fun x ↦ net.realizeEuclidScalar Real.tanh hin hout x + b)) :=
  contDiff_pinnCompositeLoss lamF lamB _ _ x_r x_b _
    (fun _ ↦ (contDiff_const.add contDiff_id).sub contDiff_const)
    (fun _ ↦ (contDiff_const.add contDiff_id).sub contDiff_const)

end PINNLosses

/-! ### Section 2: Test Evaluation Metrics (Appendix A.3) -/

section EvaluationMetrics

/-- Sum of squared pointwise errors `∑ k : Fin N, |u_hat k - u k| ^ 2` on `N` test points. -/
noncomputable def testSumSquaredError {N : ℕ} (u_hat u : Fin N → ℝ) : ℝ :=
  ∑ k : Fin N, |u_hat k - u k| ^ 2

/-- Definitional expansion of `testSumSquaredError`. -/
lemma testSumSquaredError_def {N : ℕ} (u_hat u : Fin N → ℝ) :
    testSumSquaredError u_hat u = ∑ k : Fin N, |u_hat k - u k| ^ 2 := rfl

/-- Reflexivity of `testSumSquaredError`. -/
@[simp, grind =]
lemma testSumSquaredError_self {N : ℕ} (u : Fin N → ℝ) : testSumSquaredError u u = 0 := by
  simp [testSumSquaredError_def]

/-- Discrete $L^\infty$ error `max_{k=1,...,N} |u_hat k - u k|`, guarded at `N = 0`. -/
noncomputable def testLInfError {N : ℕ} (u_hat u : Fin N → ℝ) : ℝ :=
  if h : 0 < N then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun k ↦ |u_hat k - u k|)
  else 0

/-- Definitional expansion of `testLInfError`. -/
lemma testLInfError_def {N : ℕ} (u_hat u : Fin N → ℝ) :
    testLInfError u_hat u =
      if h : 0 < N then
        Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun k ↦ |u_hat k - u k|)
      else 0 := rfl

/-- Reflexivity of `testLInfError`. -/
@[simp, grind =]
lemma testLInfError_self {N : ℕ} (u : Fin N → ℝ) : testLInfError u u = 0 := by
  rw [testLInfError_def]; split_ifs
  · simp only [sub_self, abs_zero]; exact Finset.sup'_const _ 0
  · rfl

/-- Unfolding `testLInfError` when `0 < N`. -/
lemma testLInfError_eq_of_pos {N : ℕ} (h : 0 < N) (u_hat u : Fin N → ℝ) :
    testLInfError u_hat u =
      Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun k ↦ |u_hat k - u k|) := by
  rw [testLInfError_def]; split_ifs; rfl

/-- `testSumSquaredError` is always nonnegative. -/
theorem testSumSquaredError_nonneg {N : ℕ} (u_hat u : Fin N → ℝ) :
    0 ≤ testSumSquaredError u_hat u := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `testLInfError` is always nonnegative. -/
theorem testLInfError_nonneg {N : ℕ} (u_hat u : Fin N → ℝ) : 0 ≤ testLInfError u_hat u := by
  rw [testLInfError_def]; split_ifs with h
  · exact (abs_nonneg _).trans (Finset.le_sup' (fun k ↦ |u_hat k - u k|) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

/-- Bridge from `testLInfError` to `NeuralNetwork.maxAbsError` when `[Nonempty (Fin N)]`. -/
theorem testLInfError_eq_maxAbsError {N : ℕ} [Nonempty (Fin N)] (u_hat u : Fin N → ℝ) :
    testLInfError u_hat u = NeuralNetwork.maxAbsError u_hat u := by
  obtain ⟨k⟩ := ‹Nonempty (Fin N)›
  rw [testLInfError_eq_of_pos k.pos, NeuralNetwork.maxAbsError_def]

/-- Bridge from `testLInfError` to `NeuralNetwork.maxAbsError` given `0 < N`. -/
theorem testLInfError_eq_maxAbsError_of_pos {N : ℕ} (h : 0 < N) (u_hat u : Fin N → ℝ) :
    testLInfError u_hat u = @NeuralNetwork.maxAbsError (Fin N) _ ⟨⟨0, h⟩⟩ u_hat u := by
  rw [testLInfError_eq_of_pos h, @NeuralNetwork.maxAbsError_def (Fin N) _ ⟨⟨0, h⟩⟩]

/-- Scaling bridge between `testSumSquaredError` and `NumericalAnalysis.rootMeanSquareError`. -/
theorem testSumSquaredError_eq_card_mul_rootMeanSquareError_sq {N : ℕ} (u_hat u : Fin N → ℝ) :
    testSumSquaredError u_hat u =
      (N : ℝ) * NumericalAnalysis.rootMeanSquareError u_hat u ^ 2 := by
  rw [testSumSquaredError_def, NumericalAnalysis.rootMeanSquareError_sq, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · simp only [sq_abs]; exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')).symm

/-- Exact-match zero characterization for `testSumSquaredError`. -/
theorem testSumSquaredError_eq_zero_iff {N : ℕ} (u_hat u : Fin N → ℝ) :
    testSumSquaredError u_hat u = 0 ↔ u_hat = u := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, testSumSquaredError_self]⟩
  ext k
  rw [testSumSquaredError_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (sq_eq_zero_iff.mp (h k (Finset.mem_univ k))))

/-- Exact-match zero characterization for `testLInfError` under `[NeZero N]`. -/
theorem testLInfError_eq_zero_iff {N : ℕ} [NeZero N] (u_hat u : Fin N → ℝ) :
    testLInfError u_hat u = 0 ↔ u_hat = u := by
  rw [testLInfError_eq_maxAbsError_of_pos (NeZero.pos N),
    @NeuralNetwork.maxAbsError_eq_zero_iff (Fin N) _ ⟨⟨0, NeZero.pos N⟩⟩]

/-- Pointwise exact-match zero characterization for `testLInfError` under `0 < N`. -/
theorem testLInfError_eq_zero_iff_of_pos {N : ℕ} (h : 0 < N) (u_hat u : Fin N → ℝ) :
    testLInfError u_hat u = 0 ↔ ∀ k, u_hat k = u k := by
  rw [testLInfError_eq_maxAbsError_of_pos h,
    @NeuralNetwork.maxAbsError_eq_zero_iff (Fin N) _ ⟨⟨0, h⟩⟩, funext_iff]

/-- Comparison `testLInfError u_hat u ≤ Real.sqrt (testSumSquaredError u_hat u)`. -/
theorem testLInfError_le_sqrt_testSumSquaredError {N : ℕ} (u_hat u : Fin N → ℝ) :
    testLInfError u_hat u ≤ Real.sqrt (testSumSquaredError u_hat u) := by
  rw [testLInfError_def, testSumSquaredError_def]; split_ifs with h
  · refine Finset.sup'_le _ _ fun k _ ↦ Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j ↦ |u_hat j - u j| ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)
  · exact Real.sqrt_nonneg _

end EvaluationMetrics

/-! ### Section 3: Exact Analytical Solutions for the Benchmark PDEs (Appendix A.2) -/

section BenchmarkPDEs

private lemma hasDerivAt_sin_const_mul (c x : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (c * s)) (c * Real.cos (c * x)) x := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_sin (c * x)).comp x ((hasDerivAt_id x).const_mul c)

private lemma hasDerivAt_cos_const_mul (c x : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (c * s)) (-c * Real.sin (c * x)) x := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_cos (c * x)).comp x ((hasDerivAt_id x).const_mul c)

private lemma hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
  simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg

/-! #### Benchmark 1: 1D Reaction-Diffusion System -/

/-- Exact solution `u(x, t)` for the 1D reaction-diffusion benchmark on `[-π, π] × [0, 1]`. -/
noncomputable def reactionDiffusionExact (x t : ℝ) : ℝ :=
  Real.exp (-t) *
    (Real.sin x + Real.sin (2 * x) / 2 + Real.sin (3 * x) / 3 +
      Real.sin (4 * x) / 4 + Real.sin (8 * x) / 8)

/-- Definitional expansion of `reactionDiffusionExact`. -/
lemma reactionDiffusionExact_def (x t : ℝ) :
    reactionDiffusionExact x t =
      Real.exp (-t) * (Real.sin x + Real.sin (2 * x) / 2 + Real.sin (3 * x) / 3 +
        Real.sin (4 * x) / 4 + Real.sin (8 * x) / 8) := rfl

/-- Reaction source term `R(x, t)` for the 1D reaction-diffusion benchmark. -/
noncomputable def reactionDiffusionSource (x t : ℝ) : ℝ :=
  Real.exp (-t) *
    ((3 / 2) * Real.sin (2 * x) + (8 / 3) * Real.sin (3 * x) +
      (15 / 4) * Real.sin (4 * x) + (63 / 8) * Real.sin (8 * x))

/-- Definitional expansion of `reactionDiffusionSource`. -/
lemma reactionDiffusionSource_def (x t : ℝ) :
    reactionDiffusionSource x t =
      Real.exp (-t) * ((3 / 2) * Real.sin (2 * x) + (8 / 3) * Real.sin (3 * x) +
        (15 / 4) * Real.sin (4 * x) + (63 / 8) * Real.sin (8 * x)) := rfl

/-- Exact temporal `HasDerivAt` for `reactionDiffusionExact`. -/
theorem hasDerivAt_reactionDiffusionExact_t (x t : ℝ) :
    HasDerivAt (fun s ↦ reactionDiffusionExact x s) (-reactionDiffusionExact x t) t :=
  ((hasDerivAt_exp_neg t).mul_const _).congr_deriv (by rw [reactionDiffusionExact_def]; ring)

/-- Exact first spatial `HasDerivAt` for `reactionDiffusionExact`. -/
theorem hasDerivAt_reactionDiffusionExact_x (x t : ℝ) :
    HasDerivAt (fun y ↦ reactionDiffusionExact y t)
      (Real.exp (-t) * (Real.cos x + Real.cos (2 * x) + Real.cos (3 * x) +
        Real.cos (4 * x) + Real.cos (8 * x))) x := by
  have hterm (c : ℝ) (hc : c ≠ 0) :
      HasDerivAt (fun y ↦ Real.sin (c * y) / c) (Real.cos (c * x)) x :=
    ((hasDerivAt_sin_const_mul c x).div_const c).congr_deriv (mul_div_cancel_left₀ _ hc)
  exact ((((Real.hasDerivAt_sin x).add (hterm 2 (by norm_num))).add
    (hterm 3 (by norm_num))).add (hterm 4 (by norm_num))).add
    (hterm 8 (by norm_num)) |>.const_mul (Real.exp (-t))

/-- Exact second spatial `HasDerivAt` for `reactionDiffusionExact`. -/
theorem hasSecondDerivAt_reactionDiffusionExact_x (x t : ℝ) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ reactionDiffusionExact z t) y)
      (Real.exp (-t) * (-Real.sin x - 2 * Real.sin (2 * x) - 3 * Real.sin (3 * x) -
        4 * Real.sin (4 * x) - 8 * Real.sin (8 * x))) x := by
  have heq : (fun y ↦ deriv (fun z ↦ reactionDiffusionExact z t) y) =
      fun y ↦ Real.exp (-t) * (Real.cos y + Real.cos (2 * y) + Real.cos (3 * y) +
        Real.cos (4 * y) + Real.cos (8 * y)) :=
    funext fun y ↦ (hasDerivAt_reactionDiffusionExact_x y t).deriv
  rw [heq]
  exact (((((Real.hasDerivAt_cos x).add (hasDerivAt_cos_const_mul 2 x)).add
    (hasDerivAt_cos_const_mul 3 x)).add (hasDerivAt_cos_const_mul 4 x)).add
    (hasDerivAt_cos_const_mul 8 x)).const_mul (Real.exp (-t)) |>.congr_deriv (by ring)

/-- `reactionDiffusionExact` satisfies `u_t = u_{xx} + R(x, t)` everywhere on `ℝ × ℝ`. -/
theorem reactionDiffusionExact_pde (x t : ℝ) :
    deriv (fun s ↦ reactionDiffusionExact x s) t =
      deriv (deriv (fun y ↦ reactionDiffusionExact y t)) x + reactionDiffusionSource x t := by
  rw [(hasDerivAt_reactionDiffusionExact_t x t).deriv,
    (hasSecondDerivAt_reactionDiffusionExact_x x t).deriv,
    reactionDiffusionExact_def, reactionDiffusionSource_def]; ring

/-- Homogeneous Dirichlet boundary condition `u(π, t) = 0` for `reactionDiffusionExact`. -/
theorem reactionDiffusionExact_boundary_pi (t : ℝ) :
    reactionDiffusionExact Real.pi t = 0 := by
  have h2 : Real.sin (2 * Real.pi) = 0 := by simp
  have h3 : Real.sin (3 * Real.pi) = 0 := by simpa using Real.sin_nat_mul_pi 3
  have h4 : Real.sin (4 * Real.pi) = 0 := by simpa using Real.sin_nat_mul_pi 4
  have h8 : Real.sin (8 * Real.pi) = 0 := by simpa using Real.sin_nat_mul_pi 8
  rw [reactionDiffusionExact_def, Real.sin_pi, h2, h3, h4, h8]; ring

/-- Odd spatial reflection symmetry `u(-x, t) = -u(x, t)` for `reactionDiffusionExact`. -/
theorem reactionDiffusionExact_neg_x (x t : ℝ) :
    reactionDiffusionExact (-x) t = -reactionDiffusionExact x t := by
  have harg : ∀ c : ℝ, c * (-x) = -(c * x) := fun c ↦ by ring
  rw [reactionDiffusionExact_def, reactionDiffusionExact_def, Real.sin_neg,
    harg 2, Real.sin_neg, harg 3, Real.sin_neg, harg 4, Real.sin_neg, harg 8, Real.sin_neg]; ring

/-- Homogeneous Dirichlet boundary condition `u(-π, t) = 0` for `reactionDiffusionExact`. -/
theorem reactionDiffusionExact_boundary_neg_pi (t : ℝ) :
    reactionDiffusionExact (-Real.pi) t = 0 := by
  rw [reactionDiffusionExact_neg_x, reactionDiffusionExact_boundary_pi, neg_zero]

/-- Initial condition at `t = 0` for `reactionDiffusionExact`. -/
theorem reactionDiffusionExact_initial (x : ℝ) :
    reactionDiffusionExact x 0 =
      Real.sin x + Real.sin (2 * x) / 2 + Real.sin (3 * x) / 3 +
        Real.sin (4 * x) / 4 + Real.sin (8 * x) / 8 := by
  rw [reactionDiffusionExact_def, neg_zero, Real.exp_zero, one_mul]

/-! #### Benchmark 2: 2D Helmholtz Equation -/

/-- Exact analytical solution `u(x, y) = sin(a π x) sin(a π y)` for the 2D Helmholtz benchmark. -/
noncomputable def helmholtzExact (a x y : ℝ) : ℝ :=
  Real.sin (a * Real.pi * x) * Real.sin (a * Real.pi * y)

/-- Definitional expansion of `helmholtzExact`. -/
lemma helmholtzExact_def (a x y : ℝ) :
    helmholtzExact a x y = Real.sin (a * Real.pi * x) * Real.sin (a * Real.pi * y) := rfl

/-- Source term `q(x, y) = (k^2 - 2(aπ)^2) sin(aπx) sin(aπy)` for the 2D Helmholtz benchmark. -/
noncomputable def helmholtzSource (k a x y : ℝ) : ℝ :=
  (k ^ 2 - 2 * (a * Real.pi) ^ 2) * Real.sin (a * Real.pi * x) * Real.sin (a * Real.pi * y)

/-- Definitional expansion of `helmholtzSource`. -/
lemma helmholtzSource_def (k a x y : ℝ) :
    helmholtzSource k a x y =
      (k ^ 2 - 2 * (a * Real.pi) ^ 2) * Real.sin (a * Real.pi * x) * Real.sin (a * Real.pi * y) :=
  rfl

/-- Coordinate symmetry `helmholtzExact a y x = helmholtzExact a x y`. -/
lemma helmholtzExact_symm (a x y : ℝ) : helmholtzExact a y x = helmholtzExact a x y := by
  rw [helmholtzExact_def, helmholtzExact_def, mul_comm]

/-- Exact first `x`-derivative of `helmholtzExact`. -/
theorem hasDerivAt_helmholtzExact_x (a x y : ℝ) :
    HasDerivAt (fun s ↦ helmholtzExact a s y)
      ((a * Real.pi) * Real.cos (a * Real.pi * x) * Real.sin (a * Real.pi * y)) x :=
  (hasDerivAt_sin_const_mul (a * Real.pi) x).mul_const (Real.sin (a * Real.pi * y))

/-- Exact second `x`-derivative of `helmholtzExact`. -/
theorem hasSecondDerivAt_helmholtzExact_x (a x y : ℝ) :
    HasDerivAt (fun s ↦ deriv (fun z ↦ helmholtzExact a z y) s)
      (-((a * Real.pi) ^ 2) * helmholtzExact a x y) x := by
  have heq : (fun s ↦ deriv (fun z ↦ helmholtzExact a z y) s) =
      fun s ↦ (a * Real.pi) * Real.cos (a * Real.pi * s) * Real.sin (a * Real.pi * y) :=
    funext fun s ↦ (hasDerivAt_helmholtzExact_x a s y).deriv
  rw [heq]
  exact (((hasDerivAt_cos_const_mul (a * Real.pi) x).const_mul (a * Real.pi)).mul_const
    (Real.sin (a * Real.pi * y))).congr_deriv (by rw [helmholtzExact_def]; ring)

/-- Exact second `y`-derivative of `helmholtzExact`. -/
theorem hasSecondDerivAt_helmholtzExact_y (a x y : ℝ) :
    HasDerivAt (fun t ↦ deriv (fun z ↦ helmholtzExact a x z) t)
      (-((a * Real.pi) ^ 2) * helmholtzExact a x y) y := by
  have hfun : (fun t ↦ deriv (fun z ↦ helmholtzExact a x z) t) =
      fun t ↦ deriv (fun z ↦ helmholtzExact a z x) t := by
    ext t; simp only [helmholtzExact_symm a x]
  rw [hfun, ← helmholtzExact_symm a x y]
  exact hasSecondDerivAt_helmholtzExact_x a y x

/-- `helmholtzExact` satisfies `u_{xx} + u_{yy} + k^2 u - q(x, y) = 0` everywhere on `ℝ × ℝ`. -/
theorem helmholtzExact_pde (k a x y : ℝ) :
    deriv (deriv (fun s ↦ helmholtzExact a s y)) x +
      deriv (deriv (fun t ↦ helmholtzExact a x t)) y +
      k ^ 2 * helmholtzExact a x y - helmholtzSource k a x y = 0 := by
  rw [(hasSecondDerivAt_helmholtzExact_x a x y).deriv,
    (hasSecondDerivAt_helmholtzExact_y a x y).deriv,
    helmholtzExact_def, helmholtzSource_def]; ring

private lemma sin_int_mul_pi_mul_pm_one (a : ℤ) {z : ℝ} (hz : z = 1 ∨ z = -1) :
    Real.sin ((a : ℝ) * Real.pi * z) = 0 := by
  rcases hz with rfl | rfl
  · simp [Real.sin_int_mul_pi a]
  · have harg : (a : ℝ) * Real.pi * (-1) = -((a : ℝ) * Real.pi) := by ring
    rw [harg, Real.sin_neg, Real.sin_int_mul_pi, neg_zero]

/-- Homogeneous Dirichlet boundary condition `helmholtzExact a x y = 0` on `∂([-1, 1]^2)`
for any integer wavenumber `a : ℤ`. -/
theorem helmholtzExact_boundary (a : ℤ) {x y : ℝ}
    (h : x = 1 ∨ x = -1 ∨ y = 1 ∨ y = -1) : helmholtzExact (a : ℝ) x y = 0 := by
  rw [helmholtzExact_def]
  rcases h with hx | hx | hy | hy
  · rw [sin_int_mul_pi_mul_pm_one a (Or.inl hx), zero_mul]
  · rw [sin_int_mul_pi_mul_pm_one a (Or.inr hx), zero_mul]
  · rw [sin_int_mul_pi_mul_pm_one a (Or.inl hy), mul_zero]
  · rw [sin_int_mul_pi_mul_pm_one a (Or.inr hy), mul_zero]

/-- PDE satisfaction for the paper's benchmark parameters `a = 5, k = 1`. -/
theorem helmholtzExact_benchmark_five_pde (x y : ℝ) :
    deriv (deriv (fun s ↦ helmholtzExact 5 s y)) x +
      deriv (deriv (fun t ↦ helmholtzExact 5 x t)) y +
      1 ^ 2 * helmholtzExact 5 x y - helmholtzSource 1 5 x y = 0 :=
  helmholtzExact_pde 1 5 x y

/-- Homogeneous Dirichlet boundary condition on `∂([-1, 1]^2)` for `a = 5`. -/
theorem helmholtzExact_benchmark_five_boundary {x y : ℝ}
    (h : x = 1 ∨ x = -1 ∨ y = 1 ∨ y = -1) : helmholtzExact 5 x y = 0 := by
  have hb := helmholtzExact_boundary 5 h; norm_num at hb; exact hb

/-! #### Benchmark 3: 2D Poisson Inverse Problem -/

/-- Exact solution `u(x, y) = sin(π x) sin(π y)` for the 2D Poisson inverse problem. -/
noncomputable def poissonInverseExactU (x y : ℝ) : ℝ :=
  Real.sin (Real.pi * x) * Real.sin (Real.pi * y)

/-- Definitional expansion of `poissonInverseExactU`. -/
lemma poissonInverseExactU_def (x y : ℝ) :
    poissonInverseExactU x y = Real.sin (Real.pi * x) * Real.sin (Real.pi * y) := rfl

/-- Ground-truth diffusion coefficient `a(x, y) = 1 / (1 + x^2 + y^2 + (x - 1)^2 + (y - 1)^2)`. -/
noncomputable def poissonInverseExactA (x y : ℝ) : ℝ :=
  1 / (1 + x ^ 2 + y ^ 2 + (x - 1) ^ 2 + (y - 1) ^ 2)

/-- Definitional expansion of `poissonInverseExactA`. -/
lemma poissonInverseExactA_def (x y : ℝ) :
    poissonInverseExactA x y = 1 / (1 + x ^ 2 + y ^ 2 + (x - 1) ^ 2 + (y - 1) ^ 2) := rfl

/-- Known source term `f(x, y) = -∇ · (a ∇ u)` for the 2D Poisson inverse problem. -/
noncomputable def poissonInverseSourceF (x y : ℝ) : ℝ :=
  2 * Real.pi ^ 2 * Real.sin (Real.pi * x) * Real.sin (Real.pi * y) /
    (1 + x ^ 2 + y ^ 2 + (x - 1) ^ 2 + (y - 1) ^ 2) +
  2 * Real.pi * ((2 * x - 1) * Real.cos (Real.pi * x) * Real.sin (Real.pi * y) +
    (2 * y - 1) * Real.cos (Real.pi * y) * Real.sin (Real.pi * x)) /
    (1 + x ^ 2 + y ^ 2 + (x - 1) ^ 2 + (y - 1) ^ 2) ^ 2

/-- Definitional expansion of `poissonInverseSourceF`. -/
lemma poissonInverseSourceF_def (x y : ℝ) :
    poissonInverseSourceF x y =
      2 * Real.pi ^ 2 * Real.sin (Real.pi * x) * Real.sin (Real.pi * y) /
        (1 + x ^ 2 + y ^ 2 + (x - 1) ^ 2 + (y - 1) ^ 2) +
      2 * Real.pi * ((2 * x - 1) * Real.cos (Real.pi * x) * Real.sin (Real.pi * y) +
        (2 * y - 1) * Real.cos (Real.pi * y) * Real.sin (Real.pi * x)) /
        (1 + x ^ 2 + y ^ 2 + (x - 1) ^ 2 + (y - 1) ^ 2) ^ 2 := rfl

/-- Global lower bound `1 ≤ 1 + x^2 + y^2 + (x - 1)^2 + (y - 1)^2` on `ℝ^2`. -/
theorem one_le_poissonInverseDenom (x y : ℝ) :
    1 ≤ 1 + x ^ 2 + y ^ 2 + (x - 1) ^ 2 + (y - 1) ^ 2 := by
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x - 1), sq_nonneg (y - 1)]

/-- Strict positivity `0 < poissonInverseExactA x y` everywhere on `ℝ^2`. -/
theorem poissonInverseExactA_pos (x y : ℝ) : 0 < poissonInverseExactA x y :=
  div_pos zero_lt_one (lt_of_lt_of_le zero_lt_one (one_le_poissonInverseDenom x y))

/-- Uniform lower bound `1 / 5 ≤ poissonInverseExactA x y` on the unit square `[0, 1]^2`. -/
theorem poissonInverseExactA_ge_one_fifth {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : 1 / 5 ≤ poissonInverseExactA x y := by
  have hpos : 0 < 1 + x ^ 2 + y ^ 2 + (x - 1) ^ 2 + (y - 1) ^ 2 :=
    lt_of_lt_of_le zero_lt_one (one_le_poissonInverseDenom x y)
  have hle : 1 + x ^ 2 + y ^ 2 + (x - 1) ^ 2 + (y - 1) ^ 2 ≤ 5 := by
    nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x - 1), sq_nonneg (y - 1)]
  exact div_le_div_of_nonneg_left zero_le_one hpos hle

private lemma poissonInverseExactU_symm (x y : ℝ) :
    poissonInverseExactU y x = poissonInverseExactU x y := by
  rw [poissonInverseExactU_def, poissonInverseExactU_def, mul_comm]

private lemma poissonInverseExactA_symm (x y : ℝ) :
    poissonInverseExactA y x = poissonInverseExactA x y := by
  rw [poissonInverseExactA_def, poissonInverseExactA_def]; ring

private lemma hasDerivAt_poissonInverseExactU_x (x y : ℝ) :
    HasDerivAt (fun s ↦ poissonInverseExactU s y)
      (Real.pi * Real.cos (Real.pi * x) * Real.sin (Real.pi * y)) x :=
  (hasDerivAt_sin_const_mul Real.pi x).mul_const (Real.sin (Real.pi * y))

private lemma hasDerivAt_poissonInverseExactA_x (x y : ℝ) :
    HasDerivAt (fun s ↦ poissonInverseExactA s y)
      (-(2 * (2 * x - 1)) / (1 + x ^ 2 + y ^ 2 + (x - 1) ^ 2 + (y - 1) ^ 2) ^ 2) x := by
  have hfun : (fun s ↦ poissonInverseExactA s y) =
      fun s ↦ (1 + s ^ 2 + y ^ 2 + (s - 1) ^ 2 + (y - 1) ^ 2)⁻¹ :=
    funext fun s ↦ by rw [poissonInverseExactA_def, one_div]
  rw [hfun]
  have hd_sq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x) x :=
    (hasDerivAt_pow 2 x).congr_deriv (by simp)
  have hd_sub : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) (2 * (x - 1)) x :=
    (((hasDerivAt_id x).sub_const 1).fun_pow 2).congr_deriv (by simp)
  have hd_denom : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2 + y ^ 2 + (s - 1) ^ 2 + (y - 1) ^ 2)
      (2 * (2 * x - 1)) x :=
    (((((hasDerivAt_const x (1 : ℝ)).add hd_sq).add
      (hasDerivAt_const x (y ^ 2))).add hd_sub).add
      (hasDerivAt_const x ((y - 1) ^ 2))).congr_deriv (by ring)
  have hne : 1 + x ^ 2 + y ^ 2 + (x - 1) ^ 2 + (y - 1) ^ 2 ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (one_le_poissonInverseDenom x y)).ne'
  exact (hd_denom.inv hne).congr_deriv (by ring)

private lemma deriv_poissonInverseFlux_x (x y : ℝ) :
    deriv (fun s ↦ poissonInverseExactA s y * deriv (fun z ↦ poissonInverseExactU z y) s) x =
      (-(2 * (2 * x - 1)) / (1 + x ^ 2 + y ^ 2 + (x - 1) ^ 2 + (y - 1) ^ 2) ^ 2) *
        (Real.pi * Real.cos (Real.pi * x) * Real.sin (Real.pi * y)) +
      poissonInverseExactA x y *
        (-(Real.pi ^ 2 * Real.sin (Real.pi * x) * Real.sin (Real.pi * y))) := by
  have heq : (fun s ↦ poissonInverseExactA s y * deriv (fun z ↦ poissonInverseExactU z y) s) =
      fun s ↦ poissonInverseExactA s y *
        (Real.pi * Real.cos (Real.pi * s) * Real.sin (Real.pi * y)) :=
    funext fun s ↦ by rw [(hasDerivAt_poissonInverseExactU_x s y).deriv]
  rw [heq]
  have hux : HasDerivAt (fun s ↦ Real.pi * Real.cos (Real.pi * s) * Real.sin (Real.pi * y))
      (-(Real.pi ^ 2 * Real.sin (Real.pi * x) * Real.sin (Real.pi * y))) x :=
    (((hasDerivAt_cos_const_mul Real.pi x).const_mul Real.pi).mul_const
      (Real.sin (Real.pi * y))).congr_deriv (by ring)
  exact ((hasDerivAt_poissonInverseExactA_x x y).mul hux).deriv

/-- `poissonInverseExactU` and `poissonInverseExactA` satisfy the 2D Poisson inverse PDE
`-(∂_x (a ∂_x u) + ∂_y (a ∂_y u)) = f` everywhere on `ℝ × ℝ`. -/
theorem poissonInverseExact_pde (x y : ℝ) :
    -(deriv (fun s ↦ poissonInverseExactA s y *
        deriv (fun z ↦ poissonInverseExactU z y) s) x +
      deriv (fun t ↦ poissonInverseExactA x t *
        deriv (fun z ↦ poissonInverseExactU x z) t) y) =
      poissonInverseSourceF x y := by
  have hflux_y :
      deriv (fun t ↦ poissonInverseExactA x t * deriv (fun z ↦ poissonInverseExactU x z) t) y =
        deriv (fun t ↦ poissonInverseExactA t x *
          deriv (fun z ↦ poissonInverseExactU z x) t) y :=
    congr_arg (fun f ↦ deriv f y) (funext fun t ↦ by
      rw [poissonInverseExactA_symm x t,
        congr_arg (fun g ↦ deriv g t) (funext fun z ↦ poissonInverseExactU_symm x z)])
  rw [hflux_y, deriv_poissonInverseFlux_x x y, deriv_poissonInverseFlux_x y x]
  have hdenom_symm : 1 + y ^ 2 + x ^ 2 + (y - 1) ^ 2 + (x - 1) ^ 2 =
      1 + x ^ 2 + y ^ 2 + (x - 1) ^ 2 + (y - 1) ^ 2 := by ring
  rw [hdenom_symm, poissonInverseExactA_def, poissonInverseExactA_def,
    hdenom_symm, poissonInverseSourceF_def]
  have hne : 1 + x ^ 2 + y ^ 2 + (x - 1) ^ 2 + (y - 1) ^ 2 ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (one_le_poissonInverseDenom x y)).ne'
  field_simp [hne]; ring

/-- Homogeneous Dirichlet boundary condition `poissonInverseExactU x y = 0` on `∂([0, 1]^2)`. -/
theorem poissonInverseExactU_boundary {x y : ℝ}
    (h : x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1) : poissonInverseExactU x y = 0 := by
  rw [poissonInverseExactU_def]
  rcases h with rfl | rfl | rfl | rfl <;> simp [Real.sin_pi]

/-! #### Vanishing of PINN Losses on Exact Benchmark Solutions -/

/-- The 1D reaction-diffusion exact solution achieves zero `pinnCompositeLoss` on any interior
collocation grid and any boundary/initial grid on `({-π, π} × ℝ) ∪ (ℝ × {0})`. -/
theorem reactionDiffusionExact_pinnCompositeLoss_eq_zero {N_f N_b : ℕ} (lamF lamB : ℝ)
    (x_r : Fin N_f → ℝ × ℝ) (x_b : Fin N_b → ℝ × ℝ)
    (hb : ∀ j, (x_b j).1 = Real.pi ∨ (x_b j).1 = -Real.pi ∨ (x_b j).2 = 0) :
    pinnCompositeLoss lamF lamB
      (fun u p ↦ deriv (fun s ↦ u (p.1, s)) p.2 -
        deriv (deriv (fun y ↦ u (y, p.2))) p.1 - reactionDiffusionSource p.1 p.2)
      (fun u p ↦ u p - if p.2 = 0 then reactionDiffusionExact p.1 0 else 0)
      x_r x_b (Function.uncurry reactionDiffusionExact) = 0 := by
  refine pinnCompositeLoss_eq_zero_of_exact lamF lamB _ _ x_r x_b (fun i ↦ ?_) (fun j ↦ ?_)
  · dsimp [Function.uncurry]; rw [reactionDiffusionExact_pde (x_r i).1 (x_r i).2]; ring
  · dsimp [Function.uncurry]; split_ifs with ht
    · rw [ht, sub_self]
    · rcases hb j with hpi | hnpi | ht0
      · rw [hpi, reactionDiffusionExact_boundary_pi, sub_zero]
      · rw [hnpi, reactionDiffusionExact_boundary_neg_pi, sub_zero]
      · exact absurd ht0 ht

/-- The 2D Helmholtz exact solution achieves zero `pinnCompositeLoss` on `∂([-1, 1]^2)`. -/
theorem helmholtzExact_pinnCompositeLoss_eq_zero {N_f N_b : ℕ} (lamF lamB k : ℝ) (a : ℤ)
    (x_r : Fin N_f → ℝ × ℝ) (x_b : Fin N_b → ℝ × ℝ)
    (hb : ∀ j, (x_b j).1 = 1 ∨ (x_b j).1 = -1 ∨ (x_b j).2 = 1 ∨ (x_b j).2 = -1) :
    pinnCompositeLoss lamF lamB
      (fun u p ↦ deriv (deriv (fun s ↦ u (s, p.2))) p.1 +
        deriv (deriv (fun t ↦ u (p.1, t))) p.2 + k ^ 2 * u p - helmholtzSource k a p.1 p.2)
      (fun u p ↦ u p) x_r x_b (Function.uncurry (helmholtzExact (a : ℝ))) = 0 :=
  pinnCompositeLoss_eq_zero_of_exact lamF lamB _ _ x_r x_b
    (fun i ↦ helmholtzExact_pde k a (x_r i).1 (x_r i).2)
    (fun j ↦ helmholtzExact_boundary a (hb j))

/-- The 2D Poisson inverse exact pair achieves zero `pinnInverseLoss` on exact observations. -/
theorem poissonInverseExact_pinnInverseLoss_eq_zero {N_f N_data : ℕ} (lamF lamData : ℝ)
    (x_r : Fin N_f → ℝ × ℝ) (x_data : Fin N_data → ℝ × ℝ) :
    pinnInverseLoss lamF lamData
      (fun a u p ↦ -(deriv (fun s ↦ a (s, p.2) * deriv (fun z ↦ u (z, p.2)) s) p.1 +
        deriv (fun t ↦ a (p.1, t) * deriv (fun z ↦ u (p.1, z)) t) p.2) -
        poissonInverseSourceF p.1 p.2)
      x_r x_data (fun j ↦ poissonInverseExactU (x_data j).1 (x_data j).2)
      (Function.uncurry poissonInverseExactA) (Function.uncurry poissonInverseExactU) = 0 :=
  pinnInverseLoss_eq_zero_of_exact lamF lamData _ x_r x_data _
    (fun i ↦ sub_eq_zero.mpr (poissonInverseExact_pde (x_r i).1 (x_r i).2)) (fun _ ↦ rfl)

end BenchmarkPDEs

end Papers.arxiv_2510_06684
