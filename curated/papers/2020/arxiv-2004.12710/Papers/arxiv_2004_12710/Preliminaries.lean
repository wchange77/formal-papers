module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Pavlov, Iman Shames, Chris Manzie,
   "Interior Point Differential Dynamic Programming", arXiv:2004.12710 (v1),
   https://arxiv.org/abs/2004.12710v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2004_12710.Defs

import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Instances.Matrix

/-!
# Preliminaries: Perturbed KKT System, Assumption 1, Bellman Recursion, and Matrix Infrastructure

Formalization of Section 2, the Bellman and primal-dual dynamic programming
equivalence at the start of Section 3, and shared block-matrix, positive
definiteness, and Euclidean norm equivalence helpers for `arXiv:2004.12710v1`:

1. **Optimal value and stage Lagrangian coordinate derivatives**: `optimalValue_le_totalCost`,
   `stageLagrangianX`, `stageLagrangianU`, `stageLagrangianXX`, `stageLagrangianUU`,
   `stageLagrangianXU`, and `stageLagrangianUX`.
2. **Full Lagrangian gradients and perturbed KKT**:
   `gradLagrangianX`, `gradLagrangianXN`, `gradLagrangianU`, `gradLagrangianLambda0`,
   `gradLagrangianLambdaSucc`, `IsPerturbedKKT`, `IsPerturbedKKT.isOCPFeasible`, and `IsKKT`.
3. **Assumption 1**: `HasStrictComplementarity`,
   `hasStrictComplementarity_iff_not_both_zero`, `IsCriticalDirection`, `lagrangianQuadForm`, and
   `SatisfiesAssumption1`.
4. **Bellman optimality principle and primal-dual min-max recursion**: `bellmanValue`,
`optimalValue_eq_bellmanValue`, `primalDualStageSup`,
   `primalDualStageSup_eq_of_le_zero`, and `bellmanValue_succ_eq_primalDual`.
5. **Positive definiteness, Schur complements, block products, and Euclidean norms**: canonical
   `Matrix.PosDef` and `Matrix.SchurComplement` lemmas, sup-norm and `EuclideanSpace` norm
   equivalences (`FeasEuclidean`, `InfeasEuclidean`).

## Main declarations

- `Papers.arxiv_2004_12710.OptimalControlProblem.optimalValue_le_totalCost`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.stageLagrangianX`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.stageLagrangianU`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.stageLagrangianXX`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.stageLagrangianUU`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.stageLagrangianXU`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.stageLagrangianUX`.
- `Papers.arxiv_2004_12710.OptimalControlProblem.gradLagrangianX`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.gradLagrangianXN`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.gradLagrangianU`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.gradLagrangianLambda0`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.gradLagrangianLambdaSucc`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.IsPerturbedKKT`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.IsKKT`.
- `Papers.arxiv_2004_12710.OptimalControlProblem.HasStrictComplementarity`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.IsCriticalDirection`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.lagrangianQuadForm`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.SatisfiesAssumption1`.
- `Papers.arxiv_2004_12710.OptimalControlProblem.bellmanValue`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.optimalValue_eq_bellmanValue`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.primalDualStageSup`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.primalDualStageSup_eq_of_le_zero`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.bellmanValue_succ_eq_primalDual`.
- `Papers.arxiv_2004_12710.isUnit_fromBlocks_of_schur`,
  `Papers.arxiv_2004_12710.inv_fromBlocks_of_schur`,
  `Papers.arxiv_2004_12710.feasToEuclidean`,
  `Papers.arxiv_2004_12710.infeasToEuclidean`.

## Source correspondence

In `ms.tex`:
- , ,  (lines 182–210): `IsPerturbedKKT`, `IsKKT`,
  `gradLagrangianX`, `gradLagrangianXN`, `gradLagrangianU`, `gradLagrangianLambda0`,
  `gradLagrangianLambdaSucc`.
- Assumption 1 (, lines 211–218): `HasStrictComplementarity`, `IsCriticalDirection`,
  `lagrangianQuadForm`, `SatisfiesAssumption1`.
- Section 3 (, , , lines 227–250):
  `bellmanValue`, `optimalValue_eq_bellmanValue`, `primalDualStageSup`,
  `primalDualStageSup_eq_of_le_zero`, `bellmanValue_succ_eq_primalDual`.

## Formalization Notes

None in Section 2 or the Bellman / primal-dual formulation of Section 3.
-/

@[expose] public section

namespace Papers.arxiv_2004_12710

open Matrix Finset Filter Set
open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise

namespace OptimalControlProblem
variable {n m l N : ℕ}

/-! ### 1. Optimal Value and Stage Lagrangian Derivatives -/

/-- Any feasible state-control trajectory $(\bm{x}, \bm{u})$ for `\eqref{CFTOCP}` has total cost at
least $J_N^\star(\bar x_0)$. -/
theorem optimalValue_le_totalCost (P : OptimalControlProblem n m l N) {x₀ : Fin n → ℝ}
    {x : Fin (N + 1) → Fin n → ℝ} {u : Fin N → Fin m → ℝ} (h : P.IsOCPFeasible x₀ x u) :
    P.optimalValue x₀ ≤ (P.totalCost x u : EReal) := by
  rw [optimalValue_def]
  exact sInf_le ⟨x, u, h, rfl⟩

/-- Partial gradient $\ell_x(x, u, s)$ of the stage Lagrangian with respect to $x$. -/
noncomputable def stageLagrangianX (P : OptimalControlProblem n m l N)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (s : Fin l → ℝ) : Fin n → ℝ :=
  partialGradX (fun x' u' ↦ P.stageLagrangian x' u' s) x u

/-- Definitional unfolding of `OptimalControlProblem.stageLagrangianX`. -/
theorem stageLagrangianX_def (P : OptimalControlProblem n m l N)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (s : Fin l → ℝ) :
    P.stageLagrangianX x u s = partialGradX (fun x' u' ↦ P.stageLagrangian x' u' s) x u := rfl

/-- Partial gradient $\ell_u(x, u, s)$ of the stage Lagrangian with respect to $u$. -/
noncomputable def stageLagrangianU (P : OptimalControlProblem n m l N)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (s : Fin l → ℝ) : Fin m → ℝ :=
  partialGradU (fun x' u' ↦ P.stageLagrangian x' u' s) x u

/-- Definitional unfolding of `OptimalControlProblem.stageLagrangianU`. -/
theorem stageLagrangianU_def (P : OptimalControlProblem n m l N)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (s : Fin l → ℝ) :
    P.stageLagrangianU x u s = partialGradU (fun x' u' ↦ P.stageLagrangian x' u' s) x u := rfl

/-- Partial Hessian $\ell_{xx}(x, u, s)$ of the stage Lagrangian with respect to $x$. -/
noncomputable def stageLagrangianXX (P : OptimalControlProblem n m l N)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (s : Fin l → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  partialHessXX (fun x' u' ↦ P.stageLagrangian x' u' s) x u

/-- Definitional unfolding of `OptimalControlProblem.stageLagrangianXX`. -/
theorem stageLagrangianXX_def (P : OptimalControlProblem n m l N)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (s : Fin l → ℝ) :
    P.stageLagrangianXX x u s = partialHessXX (fun x' u' ↦ P.stageLagrangian x' u' s) x u := rfl

/-- Partial Hessian $\ell_{uu}(x, u, s)$ of the stage Lagrangian with respect to $u$. -/
noncomputable def stageLagrangianUU (P : OptimalControlProblem n m l N)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (s : Fin l → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  partialHessUU (fun x' u' ↦ P.stageLagrangian x' u' s) x u

/-- Definitional unfolding of `OptimalControlProblem.stageLagrangianUU`. -/
theorem stageLagrangianUU_def (P : OptimalControlProblem n m l N)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (s : Fin l → ℝ) :
    P.stageLagrangianUU x u s = partialHessUU (fun x' u' ↦ P.stageLagrangian x' u' s) x u := rfl

/-- Mixed partial Hessian $\ell_{xu}(x, u, s)$ of the stage Lagrangian with respect to $(x, u)$. -/
noncomputable def stageLagrangianXU (P : OptimalControlProblem n m l N)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (s : Fin l → ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  partialHessXU (fun x' u' ↦ P.stageLagrangian x' u' s) x u

/-- Definitional unfolding of `OptimalControlProblem.stageLagrangianXU`. -/
theorem stageLagrangianXU_def (P : OptimalControlProblem n m l N)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (s : Fin l → ℝ) :
    P.stageLagrangianXU x u s = partialHessXU (fun x' u' ↦ P.stageLagrangian x' u' s) x u := rfl

/-- Mixed partial Hessian $\ell_{ux}(x, u, s) = (\ell_{xu}(x, u, s))^T$. -/
noncomputable def stageLagrangianUX (P : OptimalControlProblem n m l N)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (s : Fin l → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  (P.stageLagrangianXU x u s)ᵀ

/-- Definitional unfolding of `OptimalControlProblem.stageLagrangianUX`. -/
theorem stageLagrangianUX_def (P : OptimalControlProblem n m l N)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (s : Fin l → ℝ) :
    P.stageLagrangianUX x u s = (P.stageLagrangianXU x u s)ᵀ := rfl

/-! ### 2. Full Lagrangian Partial Gradients and Perturbed KKT System -/

/-- Partial gradient $\nabla_{x_t} L(\bm{x}, \bm{u}, \bm{\lambda}, \bm{s}) =
\ell_x(x_t, u_t, s_t) + f_x(x_t, u_t)^T \lambda_{t+1} - \lambda_t$ for $t \in \{0, \ldots, N-1\}$.
-/
noncomputable def gradLagrangianX (P : OptimalControlProblem n m l N)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ)
    (lam : Fin (N + 1) → Fin n → ℝ) (s : Fin N → Fin l → ℝ) (t : Fin N) : Fin n → ℝ :=
  P.stageLagrangianX (x t.castSucc) (u t) (s t) +
    (jacobianX P.f (x t.castSucc) (u t))ᵀ *ᵥ lam t.succ - lam t.castSucc

/-- Definitional unfolding of `OptimalControlProblem.gradLagrangianX`. -/
theorem gradLagrangianX_def (P : OptimalControlProblem n m l N)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ)
    (lam : Fin (N + 1) → Fin n → ℝ) (s : Fin N → Fin l → ℝ) (t : Fin N) :
    P.gradLagrangianX x u lam s t =
      P.stageLagrangianX (x t.castSucc) (u t) (s t) +
        (jacobianX P.f (x t.castSucc) (u t))ᵀ *ᵥ lam t.succ - lam t.castSucc := rfl

/-- Partial gradient $\nabla_{x_N} L(\bm{x}, \bm{u}, \bm{\lambda}, \bm{s}) =
p_x(x_N) - \lambda_N$ at the terminal time $t = N$. -/
noncomputable def gradLagrangianXN (P : OptimalControlProblem n m l N)
    (x : Fin (N + 1) → Fin n → ℝ) (lam : Fin (N + 1) → Fin n → ℝ) : Fin n → ℝ :=
  gradVec P.p (x (Fin.last N)) - lam (Fin.last N)

/-- Definitional unfolding of `OptimalControlProblem.gradLagrangianXN`. -/
theorem gradLagrangianXN_def (P : OptimalControlProblem n m l N)
    (x : Fin (N + 1) → Fin n → ℝ) (lam : Fin (N + 1) → Fin n → ℝ) :
    P.gradLagrangianXN x lam = gradVec P.p (x (Fin.last N)) - lam (Fin.last N) := rfl

/-- Partial gradient $\nabla_{u_t} L(\bm{x}, \bm{u}, \bm{\lambda}, \bm{s}) =
\ell_u(x_t, u_t, s_t) + f_u(x_t, u_t)^T \lambda_{t+1}$ for $t \in \{0, \ldots, N-1\}$. -/
noncomputable def gradLagrangianU (P : OptimalControlProblem n m l N)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ)
    (lam : Fin (N + 1) → Fin n → ℝ) (s : Fin N → Fin l → ℝ) (t : Fin N) : Fin m → ℝ :=
  P.stageLagrangianU (x t.castSucc) (u t) (s t) +
    (jacobianU P.f (x t.castSucc) (u t))ᵀ *ᵥ lam t.succ

/-- Definitional unfolding of `OptimalControlProblem.gradLagrangianU`. -/
theorem gradLagrangianU_def (P : OptimalControlProblem n m l N)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ)
    (lam : Fin (N + 1) → Fin n → ℝ) (s : Fin N → Fin l → ℝ) (t : Fin N) :
    P.gradLagrangianU x u lam s t =
      P.stageLagrangianU (x t.castSucc) (u t) (s t) +
        (jacobianU P.f (x t.castSucc) (u t))ᵀ *ᵥ lam t.succ := rfl

/-- Partial gradient $\nabla_{\lambda_0} L(\bm{x}, \bm{u}, \bm{\lambda}, \bm{s}) =
\bar x_0 - x_0$. -/
def gradLagrangianLambda0 (x₀ : Fin n → ℝ) (x : Fin (N + 1) → Fin n → ℝ) : Fin n → ℝ :=
  x₀ - x 0

/-- Definitional unfolding of `OptimalControlProblem.gradLagrangianLambda0`. -/
theorem gradLagrangianLambda0_def (x₀ : Fin n → ℝ) (x : Fin (N + 1) → Fin n → ℝ) :
    gradLagrangianLambda0 x₀ x = x₀ - x 0 := rfl

/-- Partial gradient $\nabla_{\lambda_{t+1}} L(\bm{x}, \bm{u}, \bm{\lambda}, \bm{s}) =
f(x_t, u_t) - x_{t+1}$ for $t \in \{0, \ldots, N-1\}$. -/
def gradLagrangianLambdaSucc (P : OptimalControlProblem n m l N)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ) (t : Fin N) : Fin n → ℝ :=
  P.f (x t.castSucc) (u t) - x t.succ

/-- Definitional unfolding of `OptimalControlProblem.gradLagrangianLambdaSucc`. -/
theorem gradLagrangianLambdaSucc_def (P : OptimalControlProblem n m l N)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ) (t : Fin N) :
    P.gradLagrangianLambdaSucc x u t = P.f (x t.castSucc) (u t) - x t.succ := rfl

/-- Perturbed KKT system `\eqref{KKT}` at initial state $\bar x_0$ and perturbation $\mu$:
$\nabla_{\bm{x}} L = 0$, $\nabla_{\bm{u}} L = 0$, $\nabla_{\bm{\lambda}} L = 0$,
$\bm{S}\bm{c}(\bm{x}, \bm{u}) + \bm{\mu} = 0$, $\bm{c}(\bm{x}, \bm{u}) \le 0$, and
$\bm{s} \ge 0$. -/
def IsPerturbedKKT (P : OptimalControlProblem n m l N) (x₀ : Fin n → ℝ) (μ : ℝ)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ)
    (lam : Fin (N + 1) → Fin n → ℝ) (s : Fin N → Fin l → ℝ) : Prop :=
  (∀ t : Fin N, P.gradLagrangianX x u lam s t = 0) ∧
    P.gradLagrangianXN x lam = 0 ∧
    (∀ t : Fin N, P.gradLagrangianU x u lam s t = 0) ∧
    gradLagrangianLambda0 x₀ x = 0 ∧
    (∀ t : Fin N, P.gradLagrangianLambdaSucc x u t = 0) ∧
    (∀ t : Fin N, P.compResidual μ (x t.castSucc) (u t) (s t) = 0) ∧
    (∀ t : Fin N, P.c (x t.castSucc) (u t) ≤ 0) ∧
    (∀ t : Fin N, 0 ≤ s t)

/-- Definitional unfolding of `OptimalControlProblem.IsPerturbedKKT`. -/
theorem isPerturbedKKT_def (P : OptimalControlProblem n m l N) (x₀ : Fin n → ℝ) (μ : ℝ)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ)
    (lam : Fin (N + 1) → Fin n → ℝ) (s : Fin N → Fin l → ℝ) :
    P.IsPerturbedKKT x₀ μ x u lam s =
      ((∀ t : Fin N, P.gradLagrangianX x u lam s t = 0) ∧
        P.gradLagrangianXN x lam = 0 ∧
        (∀ t : Fin N, P.gradLagrangianU x u lam s t = 0) ∧
        gradLagrangianLambda0 x₀ x = 0 ∧
        (∀ t : Fin N, P.gradLagrangianLambdaSucc x u t = 0) ∧
        (∀ t : Fin N, P.compResidual μ (x t.castSucc) (u t) (s t) = 0) ∧
        (∀ t : Fin N, P.c (x t.castSucc) (u t) ≤ 0) ∧
        (∀ t : Fin N, 0 ≤ s t)) := rfl

@[simp, grind =]
theorem isPerturbedKKT_iff (P : OptimalControlProblem n m l N) (x₀ : Fin n → ℝ) (μ : ℝ)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ)
    (lam : Fin (N + 1) → Fin n → ℝ) (s : Fin N → Fin l → ℝ) :
    P.IsPerturbedKKT x₀ μ x u lam s ↔
      (∀ t : Fin N, P.gradLagrangianX x u lam s t = 0) ∧
        P.gradLagrangianXN x lam = 0 ∧
        (∀ t : Fin N, P.gradLagrangianU x u lam s t = 0) ∧
        gradLagrangianLambda0 x₀ x = 0 ∧
        (∀ t : Fin N, P.gradLagrangianLambdaSucc x u t = 0) ∧
        (∀ t : Fin N, P.compResidual μ (x t.castSucc) (u t) (s t) = 0) ∧
        (∀ t : Fin N, P.c (x t.castSucc) (u t) ≤ 0) ∧
        (∀ t : Fin N, 0 ≤ s t) := Iff.rfl

/-- Any solution of the perturbed KKT system is feasible for `\eqref{CFTOCP}`. -/
theorem IsPerturbedKKT.isOCPFeasible {P : OptimalControlProblem n m l N} {x₀ : Fin n → ℝ} {μ : ℝ}
    {x : Fin (N + 1) → Fin n → ℝ} {u : Fin N → Fin m → ℝ}
    {lam : Fin (N + 1) → Fin n → ℝ} {s : Fin N → Fin l → ℝ}
    (h : P.IsPerturbedKKT x₀ μ x u lam s) : P.IsOCPFeasible x₀ x u := by
  rw [isOCPFeasible_iff, isDynamicallyFeasible_iff, isConstraintFeasible_iff]
  refine ⟨(sub_eq_zero.1 h.2.2.2.1).symm, fun t ↦ ?_, h.2.2.2.2.2.2.1⟩
  exact (sub_eq_zero.1 (h.2.2.2.2.1 t)).symm

/-- Unperturbed KKT system (`\eqref{KKT}` with $\mu = 0$). -/
def IsKKT (P : OptimalControlProblem n m l N) (x₀ : Fin n → ℝ)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ)
    (lam : Fin (N + 1) → Fin n → ℝ) (s : Fin N → Fin l → ℝ) : Prop :=
  P.IsPerturbedKKT x₀ 0 x u lam s

/-- Definitional unfolding of `OptimalControlProblem.IsKKT`. -/
theorem isKKT_def (P : OptimalControlProblem n m l N) (x₀ : Fin n → ℝ)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ)
    (lam : Fin (N + 1) → Fin n → ℝ) (s : Fin N → Fin l → ℝ) :
    P.IsKKT x₀ x u lam s = P.IsPerturbedKKT x₀ 0 x u lam s := rfl

@[simp, grind =]
theorem isKKT_iff (P : OptimalControlProblem n m l N) (x₀ : Fin n → ℝ)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ)
    (lam : Fin (N + 1) → Fin n → ℝ) (s : Fin N → Fin l → ℝ) :
    P.IsKKT x₀ x u lam s ↔ P.IsPerturbedKKT x₀ 0 x u lam s := Iff.rfl

/-! ### 3. Assumption 1 -/

/-- Strict complementarity condition of Assumption 1:
$c(x_t^\star, u_t^\star) < s_t^\star$ elementwise for all $t \in \{0, \ldots, N-1\}$. -/
def HasStrictComplementarity (P : OptimalControlProblem n m l N)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ) (s : Fin N → Fin l → ℝ) : Prop :=
  ∀ t : Fin N, VecLT (P.c (x t.castSucc) (u t)) (s t)

/-- Definitional unfolding of `OptimalControlProblem.HasStrictComplementarity`. -/
theorem hasStrictComplementarity_def (P : OptimalControlProblem n m l N)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ) (s : Fin N → Fin l → ℝ) :
    P.HasStrictComplementarity x u s =
      (∀ t : Fin N, VecLT (P.c (x t.castSucc) (u t)) (s t)) := rfl

@[simp, grind =]
theorem hasStrictComplementarity_iff (P : OptimalControlProblem n m l N)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ) (s : Fin N → Fin l → ℝ) :
    P.HasStrictComplementarity x u s ↔
      ∀ t : Fin N, VecLT (P.c (x t.castSucc) (u t)) (s t) := Iff.rfl

/-- At any primal-dual feasible point ($c(x_t, u_t) \le 0$ and $s_t \ge 0$), strict
complementarity $c(x_t, u_t) < s_t$ holds if and only if no component satisfies both
$c_i(x_t, u_t) = 0$ and $(s_t)_i = 0$. -/
theorem hasStrictComplementarity_iff_not_both_zero (P : OptimalControlProblem n m l N)
    {x : Fin (N + 1) → Fin n → ℝ} {u : Fin N → Fin m → ℝ} {s : Fin N → Fin l → ℝ}
    (hc : ∀ t : Fin N, P.c (x t.castSucc) (u t) ≤ 0) (hs : ∀ t : Fin N, 0 ≤ s t) :
    P.HasStrictComplementarity x u s ↔
      ∀ (t : Fin N) (i : Fin l), ¬(P.c (x t.castSucc) (u t) i = 0 ∧ s t i = 0) := by
  simp only [hasStrictComplementarity_iff, vecLT_iff]
  refine ⟨fun h t i ⟨h0, hs0⟩ ↦ by linarith [h t i], fun h t i ↦ ?_⟩
  have hc0 : P.c (x t.castSucc) (u t) i ≤ 0 := hc t i
  have hs0 : 0 ≤ s t i := hs t i
  have hle : P.c (x t.castSucc) (u t) i ≤ s t i := hc0.trans hs0
  refine lt_of_le_of_ne hle fun heq ↦ h t i ⟨?_, ?_⟩
  · linarith
  · linarith

/-- Critical linearized subspace at $(\bm{x}, \bm{u})$ for the second-order constrained
optimality condition in Assumption 1: directions $(\delta \bm{x}, \delta \bm{u})$
satisfying $\delta x_0 = 0$, $\delta x_{t+1} = f_x \delta x_t + f_u \delta u_t$, and active
linearized constraints $c_{x,i} \delta x_t + c_{u,i} \delta u_t = 0$ whenever $c_i(x_t, u_t) = 0$.
-/
def IsCriticalDirection (P : OptimalControlProblem n m l N)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ)
    (dx : Fin (N + 1) → Fin n → ℝ) (du : Fin N → Fin m → ℝ) : Prop :=
  dx 0 = 0 ∧
    (∀ t : Fin N, dx t.succ =
      jacobianX P.f (x t.castSucc) (u t) *ᵥ dx t.castSucc +
        jacobianU P.f (x t.castSucc) (u t) *ᵥ du t) ∧
    (∀ (t : Fin N) (i : Fin l), P.c (x t.castSucc) (u t) i = 0 →
      ((jacobianX P.c (x t.castSucc) (u t) *ᵥ dx t.castSucc) i +
        (jacobianU P.c (x t.castSucc) (u t) *ᵥ du t) i) = 0)

/-- Definitional unfolding of `OptimalControlProblem.IsCriticalDirection`. -/
theorem isCriticalDirection_def (P : OptimalControlProblem n m l N)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ)
    (dx : Fin (N + 1) → Fin n → ℝ) (du : Fin N → Fin m → ℝ) :
    P.IsCriticalDirection x u dx du =
      (dx 0 = 0 ∧
        (∀ t : Fin N, dx t.succ =
          jacobianX P.f (x t.castSucc) (u t) *ᵥ dx t.castSucc +
            jacobianU P.f (x t.castSucc) (u t) *ᵥ du t) ∧
        (∀ (t : Fin N) (i : Fin l), P.c (x t.castSucc) (u t) i = 0 →
          ((jacobianX P.c (x t.castSucc) (u t) *ᵥ dx t.castSucc) i +
            (jacobianU P.c (x t.castSucc) (u t) *ᵥ du t) i) = 0)) := rfl

/-- Second-order quadratic form of the full Lagrangian $L$ along $(\delta \bm{x}, \delta \bm{u})$
at $(\bm{x}, \bm{u}, \bm{\lambda}, \bm{s})$. -/
noncomputable def lagrangianQuadForm (P : OptimalControlProblem n m l N)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ)
    (lam : Fin (N + 1) → Fin n → ℝ) (s : Fin N → Fin l → ℝ)
    (dx : Fin (N + 1) → Fin n → ℝ) (du : Fin N → Fin m → ℝ) : ℝ :=
  (∑ t : Fin N,
    (dx t.castSucc ⬝ᵥ
        ((P.stageLagrangianXX (x t.castSucc) (u t) (s t) +
            tensorContract (lam t.succ) (tensorXX P.f (x t.castSucc) (u t))) *ᵥ dx t.castSucc) +
      2 * (dx t.castSucc ⬝ᵥ
        ((P.stageLagrangianXU (x t.castSucc) (u t) (s t) +
            tensorContract (lam t.succ) (tensorXU P.f (x t.castSucc) (u t))) *ᵥ du t)) +
      du t ⬝ᵥ
        ((P.stageLagrangianUU (x t.castSucc) (u t) (s t) +
            tensorContract (lam t.succ) (tensorUU P.f (x t.castSucc) (u t))) *ᵥ du t))) +
    dx (Fin.last N) ⬝ᵥ (hessianMat P.p (x (Fin.last N)) *ᵥ dx (Fin.last N))

/-- Definitional unfolding of `OptimalControlProblem.lagrangianQuadForm`. -/
theorem lagrangianQuadForm_def (P : OptimalControlProblem n m l N)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ)
    (lam : Fin (N + 1) → Fin n → ℝ) (s : Fin N → Fin l → ℝ)
    (dx : Fin (N + 1) → Fin n → ℝ) (du : Fin N → Fin m → ℝ) :
    P.lagrangianQuadForm x u lam s dx du =
      (∑ t : Fin N,
        (dx t.castSucc ⬝ᵥ
            ((P.stageLagrangianXX (x t.castSucc) (u t) (s t) +
                tensorContract (lam t.succ) (tensorXX P.f (x t.castSucc) (u t))) *ᵥ
              dx t.castSucc) +
          2 * (dx t.castSucc ⬝ᵥ
            ((P.stageLagrangianXU (x t.castSucc) (u t) (s t) +
                tensorContract (lam t.succ) (tensorXU P.f (x t.castSucc) (u t))) *ᵥ du t)) +
          du t ⬝ᵥ
            ((P.stageLagrangianUU (x t.castSucc) (u t) (s t) +
                tensorContract (lam t.succ) (tensorUU P.f (x t.castSucc) (u t))) *ᵥ du t))) +
        dx (Fin.last N) ⬝ᵥ (hessianMat P.p (x (Fin.last N)) *ᵥ dx (Fin.last N)) := rfl

/-- Assumption 1: the KKT system has a solution
$(\bm{x}^\star, \bm{u}^\star, \bm{\lambda}^\star, \bm{s}^\star)$ satisfying strict complementarity
$c(x_t^\star, u_t^\star) < s_t^\star$ and the second-order sufficient optimality condition on all
nonzero critical directions. -/
def SatisfiesAssumption1 (P : OptimalControlProblem n m l N) (x₀ : Fin n → ℝ)
    (xStar : Fin (N + 1) → Fin n → ℝ) (uStar : Fin N → Fin m → ℝ)
    (lamStar : Fin (N + 1) → Fin n → ℝ) (sStar : Fin N → Fin l → ℝ) : Prop :=
  P.IsKKT x₀ xStar uStar lamStar sStar ∧
    P.HasStrictComplementarity xStar uStar sStar ∧
    (∀ (dx : Fin (N + 1) → Fin n → ℝ) (du : Fin N → Fin m → ℝ),
      P.IsCriticalDirection xStar uStar dx du → (dx ≠ 0 ∨ du ≠ 0) →
        0 < P.lagrangianQuadForm xStar uStar lamStar sStar dx du)

/-- Definitional unfolding of `OptimalControlProblem.SatisfiesAssumption1`. -/
theorem satisfiesAssumption1_def (P : OptimalControlProblem n m l N) (x₀ : Fin n → ℝ)
    (xStar : Fin (N + 1) → Fin n → ℝ) (uStar : Fin N → Fin m → ℝ)
    (lamStar : Fin (N + 1) → Fin n → ℝ) (sStar : Fin N → Fin l → ℝ) :
    P.SatisfiesAssumption1 x₀ xStar uStar lamStar sStar =
      (P.IsKKT x₀ xStar uStar lamStar sStar ∧
        P.HasStrictComplementarity xStar uStar sStar ∧
        (∀ (dx : Fin (N + 1) → Fin n → ℝ) (du : Fin N → Fin m → ℝ),
          P.IsCriticalDirection xStar uStar dx du → (dx ≠ 0 ∨ du ≠ 0) →
            0 < P.lagrangianQuadForm xStar uStar lamStar sStar dx du)) := rfl

@[simp, grind =]
theorem satisfiesAssumption1_iff (P : OptimalControlProblem n m l N) (x₀ : Fin n → ℝ)
    (xStar : Fin (N + 1) → Fin n → ℝ) (uStar : Fin N → Fin m → ℝ)
    (lamStar : Fin (N + 1) → Fin n → ℝ) (sStar : Fin N → Fin l → ℝ) :
    P.SatisfiesAssumption1 x₀ xStar uStar lamStar sStar ↔
      P.IsKKT x₀ xStar uStar lamStar sStar ∧
        P.HasStrictComplementarity xStar uStar sStar ∧
        (∀ (dx : Fin (N + 1) → Fin n → ℝ) (du : Fin N → Fin m → ℝ),
          P.IsCriticalDirection xStar uStar dx du → (dx ≠ 0 ∨ du ≠ 0) →
            0 < P.lagrangianQuadForm xStar uStar lamStar sStar dx du) := Iff.rfl

/-! ### 4. Bellman Principle of Optimality and Primal-Dual Min-Max Recursion -/

/-- Bellman value function recursion $J_k^\star(x)$ from `\eqref{nested}` in `EReal`:
$J_0^\star(x) := p(x)$ and
$J_{k+1}^\star(x) := \inf_{u : c(x, u) \le 0} (q(x, u) + J_k^\star(f(x, u)))$. -/
noncomputable def bellmanValue (P : OptimalControlProblem n m l N) : ℕ → (Fin n → ℝ) → EReal
  | 0, x => (P.p x : EReal)
  | k + 1, x =>
      sInf {v : EReal | ∃ u : Fin m → ℝ, P.c x u ≤ 0 ∧
        v = (P.q x u : EReal) + P.bellmanValue k (P.f x u)}

/-- Definitional unfolding of `OptimalControlProblem.bellmanValue` at $k = 0$. -/
@[simp, grind =]
theorem bellmanValue_zero (P : OptimalControlProblem n m l N) (x : Fin n → ℝ) :
    P.bellmanValue 0 x = (P.p x : EReal) := rfl

/-- Definitional unfolding of `OptimalControlProblem.bellmanValue` at $k + 1$ (`\eqref{nested}`).
-/
theorem bellmanValue_succ (P : OptimalControlProblem n m l N) (k : ℕ) (x : Fin n → ℝ) :
    P.bellmanValue (k + 1) x =
      sInf {v : EReal | ∃ u : Fin m → ℝ, P.c x u ≤ 0 ∧
        v = (P.q x u : EReal) + P.bellmanValue k (P.f x u)} := rfl

private def horizonCostSet (P : OptimalControlProblem n m l N) (k : ℕ) (x₀ : Fin n → ℝ) :
    Set EReal :=
  {v : EReal | ∃ (x : Fin (k + 1) → Fin n → ℝ) (u : Fin k → Fin m → ℝ),
    x 0 = x₀ ∧ (∀ t : Fin k, x t.succ = P.f (x t.castSucc) (u t)) ∧
      (∀ t : Fin k, P.c (x t.castSucc) (u t) ≤ 0) ∧
      v = (((∑ t : Fin k, P.q (x t.castSucc) (u t)) + P.p (x (Fin.last k))) : EReal)}

private lemma ereal_coe_add_sInf (a : ℝ) (S : Set EReal) :
    (a : EReal) + sInf S = sInf ((fun y ↦ (a : EReal) + y) '' S) := by
  have hcancel : ∀ z : EReal, ((-a : ℝ) : EReal) + ((a : EReal) + z) = z := by
    intro z
    cases z using EReal.rec with
    | bot => simp
    | top => simp
    | coe z =>
        rw [← add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, zero_add]
  have hcancel' : ∀ z : EReal, (a : EReal) + (((-a : ℝ) : EReal) + z) = z := by
    intro z
    cases z using EReal.rec with
    | bot => simp
    | top => simp
    | coe z =>
        rw [← add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, zero_add]
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨y, hy, rfl⟩
    exact add_le_add le_rfl (sInf_le hy)
  · set b := sInf ((fun y ↦ (a : EReal) + y) '' S)
    have hb : ((-a : ℝ) : EReal) + b ≤ sInf S := by
      refine le_sInf fun y hy ↦ ?_
      have h1 : b ≤ (a : EReal) + y := sInf_le ⟨y, hy, rfl⟩
      simpa only [hcancel y] using add_le_add (le_rfl : ((-a : ℝ) : EReal) ≤ ((-a : ℝ) : EReal)) h1
    simpa only [hcancel' b] using add_le_add (le_rfl : (a : EReal) ≤ (a : EReal)) hb

private lemma bellmanValue_eq_sInf_horizonCostSet (P : OptimalControlProblem n m l N) :
    ∀ (k : ℕ) (x₀ : Fin n → ℝ), P.bellmanValue k x₀ = sInf (P.horizonCostSet k x₀)
  | 0, x₀ => by
      have hset : P.horizonCostSet 0 x₀ = {(P.p x₀ : EReal)} := by
        ext v
        simp only [horizonCostSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, u, hx0, _, _, hv⟩
          have hxlast : x (Fin.last 0) = x₀ := hx0
          rw [hv, Fin.sum_univ_zero, EReal.coe_zero, zero_add, hxlast]
        · rintro rfl
          exact ⟨fun _ ↦ x₀, Fin.elim0, rfl, fun t ↦ t.elim0, fun t ↦ t.elim0, by simp⟩
      rw [hset, sInf_singleton, bellmanValue_zero]
  | k + 1, x₀ => by
      rw [bellmanValue_succ]
      have ih := fun x' ↦ P.bellmanValue_eq_sInf_horizonCostSet k x'
      have hsub : ∀ u₀ : Fin m → ℝ, P.c x₀ u₀ ≤ 0 →
          (fun y ↦ (P.q x₀ u₀ : EReal) + y) '' P.horizonCostSet k (P.f x₀ u₀) ⊆
            P.horizonCostSet (k + 1) x₀ := by
        rintro u₀ hc₀ _ ⟨y, ⟨x', u', hx'0, hdyn', hcon', rfl⟩, rfl⟩
        refine ⟨Fin.cons x₀ x', Fin.cons u₀ u', rfl, ?_, ?_, ?_⟩
        · intro t
          refine Fin.cases ?_ (fun j ↦ ?_) t
          · simp [hx'0]
          · simp only [Fin.cons_succ, Fin.castSucc_succ]
            exact hdyn' j
        · intro t
          refine Fin.cases ?_ (fun j ↦ ?_) t
          · simpa using hc₀
          · simp only [Fin.castSucc_succ, Fin.cons_succ]
            exact hcon' j
        · rw [Fin.sum_univ_succ]
          simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.castSucc_succ, Fin.cons_succ,
            ← Fin.succ_last, EReal.coe_add, add_assoc]
      apply le_antisymm
      · refine le_sInf ?_
        rintro _ ⟨x, u, hx0, hdyn, hcon, rfl⟩
        have h0 : P.c x₀ (u 0) ≤ 0 := by simpa [Fin.castSucc_zero, hx0] using hcon 0
        have hy : ((∑ j : Fin k, P.q (x j.succ.castSucc) (u j.succ) +
            P.p (x (Fin.last (k + 1)))) : EReal) ∈ P.horizonCostSet k (P.f x₀ (u 0)) := by
          refine ⟨fun j ↦ x j.succ, fun j ↦ u j.succ, ?_, ?_, ?_, ?_⟩
          · simpa [hx0] using hdyn 0
          · intro j; simpa using hdyn j.succ
          · intro j; simpa using hcon j.succ
          · simp [Fin.succ_last]
        have hinf : P.bellmanValue k (P.f x₀ (u 0)) ≤
            ((∑ j : Fin k, P.q (x j.succ.castSucc) (u j.succ) +
              P.p (x (Fin.last (k + 1)))) : EReal) := by
          rw [ih]; exact sInf_le hy
        have hstep : sInf {v : EReal | ∃ u : Fin m → ℝ, P.c x₀ u ≤ 0 ∧
            v = (P.q x₀ u : EReal) + P.bellmanValue k (P.f x₀ u)} ≤
            (P.q x₀ (u 0) : EReal) + P.bellmanValue k (P.f x₀ (u 0)) :=
          sInf_le ⟨u 0, h0, rfl⟩
        calc sInf {v : EReal | ∃ u : Fin m → ℝ, P.c x₀ u ≤ 0 ∧
              v = (P.q x₀ u : EReal) + P.bellmanValue k (P.f x₀ u)}
            ≤ (P.q x₀ (u 0) : EReal) + P.bellmanValue k (P.f x₀ (u 0)) := hstep
          _ ≤ (P.q x₀ (u 0) : EReal) +
              ((∑ j : Fin k, P.q (x j.succ.castSucc) (u j.succ) +
                P.p (x (Fin.last (k + 1)))) : EReal) := add_le_add le_rfl hinf
          _ = (((∑ t : Fin (k + 1), P.q (x t.castSucc) (u t)) +
                P.p (x (Fin.last (k + 1)))) : EReal) := by
              rw [Fin.sum_univ_succ]
              simp only [Fin.castSucc_zero, hx0, EReal.coe_add, add_assoc]
      · refine le_sInf ?_
        rintro _ ⟨u₀, hc₀, rfl⟩
        rw [ih, ereal_coe_add_sInf]
        exact sInf_le_sInf (hsub u₀ hc₀)

/-- **Bellman Principle of Optimality (`\eqref{nested}`)**: the constrained optimal value
$J_N^\star(\bar x_0)$ of `\eqref{CFTOCP}` equals the terminal Bellman recursion value
`P.bellmanValue N x₀`. -/
theorem optimalValue_eq_bellmanValue (P : OptimalControlProblem n m l N) (x₀ : Fin n → ℝ) :
    P.optimalValue x₀ = P.bellmanValue N x₀ := by
  rw [P.bellmanValue_eq_sInf_horizonCostSet N x₀, optimalValue_def]
  congr 1
  ext v
  simp only [horizonCostSet, Set.mem_ofPred_eq, isOCPFeasible_iff, isDynamicallyFeasible_iff,
    isConstraintFeasible_iff, totalCost_def]
  tauto

/-- Inner dual supremum $\sup_{s \ge 0} (\ell(x, u, s) + J_k^\star(f(x, u)))$ from the primal-dual
nested formulation `\eqref{pdnested}`. -/
noncomputable def primalDualStageSup (P : OptimalControlProblem n m l N)
    (k : ℕ) (x : Fin n → ℝ) (u : Fin m → ℝ) : EReal :=
  sSup {v : EReal | ∃ s : Fin l → ℝ, 0 ≤ s ∧
    v = (P.stageLagrangian x u s : EReal) + P.bellmanValue k (P.f x u)}

/-- Definitional unfolding of `OptimalControlProblem.primalDualStageSup`. -/
theorem primalDualStageSup_def (P : OptimalControlProblem n m l N)
    (k : ℕ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    P.primalDualStageSup k x u =
      sSup {v : EReal | ∃ s : Fin l → ℝ, 0 ≤ s ∧
        v = (P.stageLagrangian x u s : EReal) + P.bellmanValue k (P.f x u)} := rfl

/-- When $c(x, u) \le 0$, the inner dual supremum $\sup_{s \ge 0} (\ell(x, u, s) +
J_k^\star(f(x, u)))$ is attained at $s = 0$ and equals $q(x, u) + J_k^\star(f(x, u))$. -/
theorem primalDualStageSup_eq_of_le_zero (P : OptimalControlProblem n m l N)
    (k : ℕ) (x : Fin n → ℝ) {u : Fin m → ℝ} (hc : P.c x u ≤ 0) :
    P.primalDualStageSup k x u = (P.q x u : EReal) + P.bellmanValue k (P.f x u) := by
  rw [primalDualStageSup_def]
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨s, hs, rfl⟩
    have hdot : s ⬝ᵥ P.c x u ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hs i) (hc i)
    have hle : P.stageLagrangian x u s ≤ P.q x u := by
      rw [stageLagrangian_def]; linarith
    exact add_le_add (EReal.coe_le_coe_iff.2 hle) le_rfl
  · refine le_sSup ⟨0, le_rfl, ?_⟩
    rw [stageLagrangian_zero_dual]

/-- Equivalence between the constrained Bellman step `\eqref{nested}` and the primal-dual min-max
step `\eqref{pdnested}` over feasible controls $c(x, u) \le 0$. -/
theorem bellmanValue_succ_eq_primalDual (P : OptimalControlProblem n m l N)
    (k : ℕ) (x : Fin n → ℝ) :
    P.bellmanValue (k + 1) x =
      sInf {v : EReal | ∃ u : Fin m → ℝ, P.c x u ≤ 0 ∧ v = P.primalDualStageSup k x u} := by
  rw [bellmanValue_succ]
  congr 1
  ext v
  refine ⟨fun ⟨u, hc, hv⟩ ↦ ⟨u, hc, hv.trans (P.primalDualStageSup_eq_of_le_zero k x hc).symm⟩,
    fun ⟨u, hc, hv⟩ ↦ ⟨u, hc, hv.trans (P.primalDualStageSup_eq_of_le_zero k x hc)⟩⟩

/-- When $c(x, u) \not\le 0$ and $J_k^\star(f(x, u)) \ne \bot$, the inner dual supremum
$\sup_{s \ge 0} (\ell(x, u, s) + J_k^\star(f(x, u)))$ equals $\top$. -/
theorem primalDualStageSup_eq_top_of_not_le_zero (P : OptimalControlProblem n m l N)
    (k : ℕ) (x : Fin n → ℝ) {u : Fin m → ℝ} (hnc : ¬ P.c x u ≤ 0)
    (hnbot : P.bellmanValue k (P.f x u) ≠ ⊥) :
    P.primalDualStageSup k x u = ⊤ := by
  classical
  rw [primalDualStageSup_def]
  have hex : ∃ i : Fin l, 0 < P.c x u i := by
    by_contra h
    push Not at h
    exact hnc h
  rcases hex with ⟨i, hi⟩
  cases hval : P.bellmanValue k (P.f x u) using EReal.rec with
  | bot => exact absurd hval hnbot
  | top =>
      refine top_unique (le_sSup ⟨0, le_rfl, ?_⟩)
      rw [stageLagrangian_zero_dual]
      exact (EReal.coe_add_top _).symm
  | coe b =>
      have hge : ∀ M : ℝ, (M : EReal) ≤
          sSup {v : EReal | ∃ s : Fin l → ℝ, 0 ≤ s ∧
            v = (P.stageLagrangian x u s : EReal) + (b : EReal)} := by
        intro M
        let t : ℝ := max 0 ((M - P.q x u - b) / P.c x u i) + 1
        let s : Fin l → ℝ := Pi.single i t
        have ht0 : 0 ≤ t := by positivity
        have hs0 : 0 ≤ s := fun j ↦ by
          dsimp [s]
          rw [Pi.single_apply]
          split_ifs
          · exact ht0
          · exact le_rfl
        have hdot : s ⬝ᵥ P.c x u = t * P.c x u i := by
          simp [s, dotProduct, Pi.single_apply]
        have hlt_div : (M - P.q x u - b) / P.c x u i < t := by
          dsimp [t]
          linarith [le_max_right 0 ((M - P.q x u - b) / P.c x u i)]
        have hlt_mul : M - P.q x u - b < t * P.c x u i := (div_lt_iff₀ hi).1 hlt_div
        refine le_trans ?_ (le_sSup ⟨s, hs0, rfl⟩)
        rw [stageLagrangian_def, hdot, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith
      cases hs : sSup {v : EReal | ∃ s : Fin l → ℝ, 0 ≤ s ∧
          v = (P.stageLagrangian x u s : EReal) + (b : EReal)} using EReal.rec with
      | bot =>
          have h0 := hge 0
          rw [hs] at h0
          simp at h0
      | top => rfl
      | coe r =>
          have h1 := hge (r + 1)
          rw [hs, EReal.coe_le_coe_iff] at h1
          linarith

/-- Full unconstrained equivalence `\eqref{pdnested}`: when $J_k^\star(f(x, u)) \ne \bot$ for all
$u$, $J_{k+1}^\star(x) = \inf_{u} \sup_{s \ge 0} (\ell(x, u, s) + J_k^\star(f(x, u)))$. -/
theorem bellmanValue_succ_eq_sInf_primalDual (P : OptimalControlProblem n m l N)
    (k : ℕ) (x : Fin n → ℝ) (hnbot : ∀ u : Fin m → ℝ, P.bellmanValue k (P.f x u) ≠ ⊥) :
    P.bellmanValue (k + 1) x = sInf (Set.range fun u ↦ P.primalDualStageSup k x u) := by
  classical
  rw [P.bellmanValue_succ_eq_primalDual k x]
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨u, rfl⟩
    by_cases hc : P.c x u ≤ 0
    · exact sInf_le ⟨u, hc, rfl⟩
    · dsimp only
      rw [P.primalDualStageSup_eq_top_of_not_le_zero k x hc (hnbot u)]
      exact le_top
  · refine le_sInf ?_
    rintro _ ⟨u, _, rfl⟩
    exact sInf_le ⟨u, rfl⟩

end OptimalControlProblem

/-! ### 5. Positive Definiteness, Schur Complements, Block Matrices, and Euclidean Norms -/

section MatrixInfra

/-- Any diagonal matrix $\mathrm{diag}[v]$ is symmetric. -/
theorem isSymm_diagMat {d : ℕ} (v : Fin d → ℝ) : (diagMat v).IsSymm :=
  diagMat_transpose v

/-- The matrix inverse $(\mathrm{diag}[v])^{-1}$ is always symmetric (even at singular diagonals).
-/
theorem isSymm_inv_diagMat {d : ℕ} (v : Fin d → ℝ) : ((diagMat v)⁻¹).IsSymm := by
  change ((diagMat v)⁻¹)ᵀ = (diagMat v)⁻¹
  rw [Matrix.transpose_nonsing_inv, diagMat_transpose]

/-- Any diagonal matrix with strictly positive diagonal entries is positive definite
(`Matrix.PosDef`). -/
theorem posDef_diagMat_of_pos {d : ℕ} {v : Fin d → ℝ} (hv : VecLT 0 v) :
    (diagMat v).PosDef := by
  rw [diagMat_def]
  exact Matrix.posDef_diagonal_iff.2 fun i ↦ hv i

/-- Over `ℝ`, `M.PosDef` holds if and only if `M` is symmetric and $v^T M v > 0$ for all nonzero
vectors $v$. -/
theorem posDef_iff_isSymm_and_dotProduct_mulVec_pos {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    M.PosDef ↔ M.IsSymm ∧ ∀ v : Fin d → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v) := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  simp only [star_trivial]

/-- If $-M$ is positive definite, then $M$ is invertible (`IsUnit M`). -/
theorem isUnit_neg_of_posDef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : (-M).PosDef) :
    IsUnit M := by
  rw [← neg_neg M]
  exact hM.isUnit.neg

/-- Block $2 \times 2$ Schur-complement invertibility using Mathlib's
`Matrix.isUnit_fromBlocks_iff_of_invertible₂₂`. -/
theorem isUnit_fromBlocks_of_schur {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {A : Matrix α α ℝ} {B : Matrix α β ℝ} {C : Matrix β α ℝ} {D : Matrix β β ℝ}
    (hD : IsUnit D) (hS : IsUnit (A - B * D⁻¹ * C)) :
    IsUnit (Matrix.fromBlocks A B C D) := by
  cases hD.nonempty_invertible
  rw [Matrix.isUnit_fromBlocks_iff_of_invertible₂₂, Matrix.invOf_eq_nonsing_inv]
  exact hS

/-- Explicit $2 \times 2$ block inverse formula in terms of `D⁻¹` and the Schur complement
`S = A - B * D⁻¹ * C` via Mathlib's `Matrix.invOf_fromBlocks₂₂_eq`. -/
theorem inv_fromBlocks_of_schur {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {A : Matrix α α ℝ} {B : Matrix α β ℝ} {C : Matrix β α ℝ} {D : Matrix β β ℝ}
    (hD : IsUnit D) (hS : IsUnit (A - B * D⁻¹ * C)) :
    (Matrix.fromBlocks A B C D)⁻¹ =
      let S := A - B * D⁻¹ * C
      Matrix.fromBlocks S⁻¹ (-S⁻¹ * B * D⁻¹) (-D⁻¹ * C * S⁻¹) (D⁻¹ + D⁻¹ * C * S⁻¹ * B * D⁻¹) := by
  cases hD.nonempty_invertible
  have hS' : IsUnit (A - B * ⅟D * C) := by rwa [Matrix.invOf_eq_nonsing_inv]
  cases hS'.nonempty_invertible
  have hM : IsUnit (Matrix.fromBlocks A B C D) :=
    (Matrix.isUnit_fromBlocks_iff_of_invertible₂₂).2 hS'
  cases hM.nonempty_invertible
  rw [← Matrix.invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₂₂_eq]
  simp only [Matrix.invOf_eq_nonsing_inv]
  congr 1 <;> simp [Matrix.neg_mul, Matrix.mul_assoc]

/-- Continuity of matrix inversion $x \mapsto (M(x))^{-1}$ at $x_0$ when $M$ is continuous at $x_0$
and $M(x_0)$ is invertible. -/
theorem ContinuousAt.matrix_inv {X ι : Type*} [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
    {M : X → Matrix ι ι ℝ} {x₀ : X} (hcont : ContinuousAt M x₀) (hunit : IsUnit (M x₀)) :
    ContinuousAt (fun x ↦ (M x)⁻¹) x₀ := by
  have hdet : (M x₀).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det (M x₀)).1 hunit).ne_zero
  have hinv : ContinuousAt Inv.inv (M x₀) :=
    continuousAt_matrix_inv (M x₀) (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet)
  exact hinv.comp hcont

/-- Operator-norm bound $\|M *ᵥ v\| \le d \|M\| \|v\|$ in the sup norm on `Fin k → ℝ` and
`Matrix (Fin k) (Fin d) ℝ`. -/
theorem norm_mulVec_le {k d : ℕ} (M : Matrix (Fin k) (Fin d) ℝ) (v : Fin d → ℝ) :
    ‖M *ᵥ v‖ ≤ (d : ℝ) * ‖M‖ * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc |∑ j : Fin d, M i j * v j|
      ≤ ∑ j : Fin d, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin d, |M i j| * |v j| := by simp_rw [abs_mul]
    _ ≤ ∑ _j : Fin d, ‖M‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg _)
        · exact (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)
        · exact norm_le_pi_norm v j
    _ = (d : ℝ) * ‖M‖ * ‖v‖ := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Sup-norm bound on `Matrix.mulVec` for arbitrary finite index types. -/
theorem norm_mulVec_le_card {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (v : β → ℝ) :
    ‖M *ᵥ v‖ ≤ (Fintype.card β : ℝ) * ‖M‖ * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc |∑ j : β, M i j * v j|
      ≤ ∑ j : β, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : β, |M i j| * |v j| := by simp_rw [abs_mul]
    _ ≤ ∑ _j : β, ‖M‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg _)
        · exact (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)
        · exact norm_le_pi_norm v j
    _ = (Fintype.card β : ℝ) * ‖M‖ * ‖v‖ := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Norm of `Sum.elim v w` in the product sup norm. -/
theorem norm_sum_elim_le {α β : Type*} [Fintype α] [Fintype β]
    (v : α → ℝ) (w : β → ℝ) :
    ‖Sum.elim v w‖ ≤ max ‖v‖ ‖w‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  rintro (i | j)
  · exact (norm_le_pi_norm v i).trans (le_max_left _ _)
  · exact (norm_le_pi_norm w j).trans (le_max_right _ _)

/-- Norm bound on the left summand of `Sum.elim`. -/
theorem norm_sum_left_le {α β : Type*} [Fintype α] [Fintype β]
    (z : α ⊕ β → ℝ) : ‖fun i ↦ z (.inl i)‖ ≤ ‖z‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  exact norm_le_pi_norm z (.inl i)

/-- Norm bound on the right summand of `Sum.elim`. -/
theorem norm_sum_right_le {α β : Type*} [Fintype α] [Fintype β]
    (z : α ⊕ β → ℝ) : ‖fun j ↦ z (.inr j)‖ ≤ ‖z‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  exact norm_le_pi_norm z (.inr j)

/-- Matrix-vector multiplication identity for `Matrix.fromBlocks` applied to `Sum.elim v w`. -/
theorem fromBlocks_mulVec_sum_elim {α β γ δ : Type*} [Fintype γ]
    [Fintype δ] (A : Matrix α γ ℝ) (B : Matrix α δ ℝ) (C : Matrix β γ ℝ) (D : Matrix β δ ℝ)
    (v : γ → ℝ) (w : δ → ℝ) :
    Matrix.fromBlocks A B C D *ᵥ Sum.elim v w = Sum.elim (A *ᵥ v + B *ᵥ w) (C *ᵥ v + D *ᵥ w) := by
  ext (i | j) <;> simp [Matrix.fromBlocks, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-! ### 6. Canonical Euclidean `L²` Space Embeddings for Convergence Corollaries -/

section EuclideanEquiv

private lemma pi_norm_le_euclidean {ι : Type*} [Fintype ι] (z : EuclideanSpace ℝ ι) :
    ‖WithLp.ofLp z‖ ≤ ‖z‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg z)]
  intro i
  have hsq : ‖(WithLp.ofLp z) i‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖z j‖) (Finset.mem_univ i)
  exact le_of_sq_le_sq hsq (norm_nonneg z)

private lemma euclidean_norm_le_sqrt_card_mul_pi {ι : Type*} [Fintype ι]
    (z : EuclideanSpace ℝ ι) :
    ‖z‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * ‖WithLp.ofLp z‖ := by
  have hsq : ‖z‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ‖WithLp.ofLp z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : ι, ‖z i‖ ^ 2
        ≤ ∑ _i : ι, ‖WithLp.ofLp z‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (WithLp.ofLp z) i) 2
      _ = (Fintype.card ι : ℝ) * ‖WithLp.ofLp z‖ ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
  calc ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg z)).symm
    _ ≤ Real.sqrt ((Fintype.card ι : ℝ) * ‖WithLp.ofLp z‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt (‖WithLp.ofLp z‖ ^ 2) :=
        Real.sqrt_mul (Nat.cast_nonneg _) _
    _ = Real.sqrt (Fintype.card ι : ℝ) * ‖WithLp.ofLp z‖ := by
        rw [Real.sqrt_sq (norm_nonneg _)]

/-- Linear equivalence embedding `FeasTuple n m l N` into Mathlib's `L²`-normed
`EuclideanSpace ℝ`, enabling Euclidean-norm formulations of local quadratic convergence. -/
noncomputable def feasToEuclidean (n m l N : ℕ) :
    OptimalControlProblem.FeasTuple n m l N ≃ₗ[ℝ]
      EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m) ⊕ (Fin N × Fin l)) where
  toFun w := WithLp.toLp 2 (Sum.elim (Function.uncurry w.1)
    (Sum.elim (Function.uncurry w.2.1) (Function.uncurry w.2.2)))
  invFun z :=
    (fun t i ↦ (WithLp.ofLp z) (.inl (t, i)),
     fun t j ↦ (WithLp.ofLp z) (.inr (.inl (t, j))),
     fun t a ↦ (WithLp.ofLp z) (.inr (.inr (t, a))))
  left_inv w := by
    rcases w with ⟨x, u, s⟩
    ext <;> rfl
  right_inv z := by
    ext (⟨t, i⟩ | ⟨t, j⟩ | ⟨t, a⟩) <;> rfl
  map_add' w₁ w₂ := by
    ext (⟨t, i⟩ | ⟨t, j⟩ | ⟨t, a⟩) <;> rfl
  map_smul' c w := by
    ext (⟨t, i⟩ | ⟨t, j⟩ | ⟨t, a⟩) <;> rfl

/-- Sup-norm is bounded above by the Euclidean $L^2$ norm on `FeasTuple n m l N`. -/
theorem norm_le_norm_feasToEuclidean {n m l N : ℕ}
    (w : OptimalControlProblem.FeasTuple n m l N) :
    ‖w‖ ≤ ‖feasToEuclidean n m l N w‖ := by
  have hpi := pi_norm_le_euclidean (feasToEuclidean n m l N w)
  refine max_le ?_ (max_le ?_ ?_) <;> rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)] <;>
    intro t <;> rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)] <;> intro i
  · exact (norm_le_pi_norm _ (.inl (t, i))).trans hpi
  · exact (norm_le_pi_norm _ (.inr (.inl (t, i)))).trans hpi
  · exact (norm_le_pi_norm _ (.inr (.inr (t, i)))).trans hpi

/-- Euclidean $L^2$ norm on `FeasTuple n m l N` is bounded by $\sqrt{D} \|w\|$ in the sup norm,
where $D = (N + 1) n + N m + N l$. -/
theorem norm_feasToEuclidean_le {n m l N : ℕ}
    (w : OptimalControlProblem.FeasTuple n m l N) :
    ‖feasToEuclidean n m l N w‖ ≤
      Real.sqrt (((N + 1) * n + N * m + N * l : ℕ) : ℝ) * ‖w‖ := by
  have h := euclidean_norm_le_sqrt_card_mul_pi (feasToEuclidean n m l N w)
  have hcard : Fintype.card ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m) ⊕ (Fin N × Fin l)) =
      (N + 1) * n + N * m + N * l := by
    simp [Fintype.card_sum, Fintype.card_prod, Nat.add_assoc]
  have hsup : ‖WithLp.ofLp (feasToEuclidean n m l N w)‖ ≤ ‖w‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg w)]
    rintro (⟨t, i⟩ | ⟨t, j⟩ | ⟨t, a⟩)
    · exact ((norm_le_pi_norm (w.1 t) i).trans (norm_le_pi_norm w.1 t)).trans (le_max_left _ _)
    · exact ((norm_le_pi_norm (w.2.1 t) j).trans (norm_le_pi_norm w.2.1 t)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact ((norm_le_pi_norm (w.2.2 t) a).trans (norm_le_pi_norm w.2.2 t)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  rw [hcard] at h
  exact h.trans (mul_le_mul_of_nonneg_left hsup (Real.sqrt_nonneg _))

/-- Linear equivalence embedding `InfeasTuple n m l N` into Mathlib's `L²`-normed
`EuclideanSpace ℝ`, enabling Euclidean-norm formulations of local quadratic convergence. -/
noncomputable def infeasToEuclidean (n m l N : ℕ) :
    OptimalControlProblem.InfeasTuple n m l N ≃ₗ[ℝ]
      EuclideanSpace ℝ
        ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m) ⊕ (Fin N × Fin l) ⊕ (Fin N × Fin l)) where
  toFun w := WithLp.toLp 2 (Sum.elim (Function.uncurry w.1)
    (Sum.elim (Function.uncurry w.2.1)
      (Sum.elim (Function.uncurry w.2.2.1) (Function.uncurry w.2.2.2))))
  invFun z :=
    (fun t i ↦ (WithLp.ofLp z) (.inl (t, i)),
     fun t j ↦ (WithLp.ofLp z) (.inr (.inl (t, j))),
     fun t a ↦ (WithLp.ofLp z) (.inr (.inr (.inl (t, a)))),
     fun t a ↦ (WithLp.ofLp z) (.inr (.inr (.inr (t, a)))))
  left_inv w := by
    rcases w with ⟨x, u, s, y⟩
    ext <;> rfl
  right_inv z := by
    ext (⟨t, i⟩ | ⟨t, j⟩ | ⟨t, a⟩ | ⟨t, a⟩) <;> rfl
  map_add' w₁ w₂ := by
    ext (⟨t, i⟩ | ⟨t, j⟩ | ⟨t, a⟩ | ⟨t, a⟩) <;> rfl
  map_smul' c w := by
    ext (⟨t, i⟩ | ⟨t, j⟩ | ⟨t, a⟩ | ⟨t, a⟩) <;> rfl

/-- Sup-norm is bounded above by the Euclidean $L^2$ norm on `InfeasTuple n m l N`. -/
theorem norm_le_norm_infeasToEuclidean {n m l N : ℕ}
    (w : OptimalControlProblem.InfeasTuple n m l N) :
    ‖w‖ ≤ ‖infeasToEuclidean n m l N w‖ := by
  have hpi := pi_norm_le_euclidean (infeasToEuclidean n m l N w)
  refine max_le ?_ (max_le ?_ (max_le ?_ ?_)) <;>
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)] <;>
    intro t <;> rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)] <;> intro i
  · exact (norm_le_pi_norm _ (.inl (t, i))).trans hpi
  · exact (norm_le_pi_norm _ (.inr (.inl (t, i)))).trans hpi
  · exact (norm_le_pi_norm _ (.inr (.inr (.inl (t, i))))).trans hpi
  · exact (norm_le_pi_norm _ (.inr (.inr (.inr (t, i))))).trans hpi

/-- Euclidean $L^2$ norm on `InfeasTuple n m l N` is bounded by $\sqrt{D} \|w\|$ in the sup norm,
where $D = (N + 1) n + N m + N l + N l$. -/
theorem norm_infeasToEuclidean_le {n m l N : ℕ}
    (w : OptimalControlProblem.InfeasTuple n m l N) :
    ‖infeasToEuclidean n m l N w‖ ≤
      Real.sqrt (((N + 1) * n + N * m + N * l + N * l : ℕ) : ℝ) * ‖w‖ := by
  have h := euclidean_norm_le_sqrt_card_mul_pi (infeasToEuclidean n m l N w)
  have hcard : Fintype.card
      ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m) ⊕ (Fin N × Fin l) ⊕ (Fin N × Fin l)) =
      (N + 1) * n + N * m + N * l + N * l := by
    simp [Fintype.card_sum, Fintype.card_prod, Nat.add_assoc]
  have hsup : ‖WithLp.ofLp (infeasToEuclidean n m l N w)‖ ≤ ‖w‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg w)]
    rintro (⟨t, i⟩ | ⟨t, j⟩ | ⟨t, a⟩ | ⟨t, a⟩)
    · exact ((norm_le_pi_norm (w.1 t) i).trans (norm_le_pi_norm w.1 t)).trans (le_max_left _ _)
    · exact ((norm_le_pi_norm (w.2.1 t) j).trans (norm_le_pi_norm w.2.1 t)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact ((norm_le_pi_norm (w.2.2.1 t) a).trans (norm_le_pi_norm w.2.2.1 t)).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact ((norm_le_pi_norm (w.2.2.2 t) a).trans (norm_le_pi_norm w.2.2.2 t)).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  rw [hcard] at h
  exact h.trans (mul_le_mul_of_nonneg_left hsup (Real.sqrt_nonneg _))

end EuclideanEquiv

end MatrixInfra

end Papers.arxiv_2004_12710
