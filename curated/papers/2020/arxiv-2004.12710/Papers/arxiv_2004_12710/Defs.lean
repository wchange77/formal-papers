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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Core Definitions for Interior Point Differential Dynamic Programming

Core data structures and definitions for the finite-horizon constrained optimal control problem and
the Feasible- and Infeasible-IPDDP algorithms of `arXiv:2004.12710v1`:

1. **Vector, diagonal-matrix, and horizon recursion primitives**: `diagMat`, `hadamardProd`,
   `perturbationVec`, `VecLT`, `finBackwardRec`, `finForwardRec`, `fin_backward_induction`, and
   `fin_forward_induction`.
2. **Coordinate Fréchet calculus definitions**: `gradVec`, `hessianMat`, `partialGradX`,
   `partialGradU`, `jacobianX`, `jacobianU`, `partialHessXX`, `partialHessUU`, `partialHessXU`,
   `partialHessUX`, `tensorXX`, `tensorUU`, `tensorXU`, `tensorUX`, and `tensorContract`.
3. **Optimal control problem and Lagrangian carriers**: `OptimalControlProblem`, `IsC2`, `IsC3`,
   `totalCost`, `IsDynamicallyFeasible`, `IsConstraintFeasible`, `IsOCPFeasible`, `optimalValue`,
   `stageLagrangian`, `lagrangian`, and `compResidual`.
4. **Algorithmic iterate and backward-pass carriers**: `FeasTuple`, `InfeasTuple`, `ValueModel`,
   `StageQModel`, `FeasHatQ`, `FeasBackwardCoeffs`, `InfeasHatQ`, and `InfeasBackwardCoeffs`.

## Main declarations

- `Papers.arxiv_2004_12710.diagMat`, `Papers.arxiv_2004_12710.hadamardProd`,
  `Papers.arxiv_2004_12710.perturbationVec`, `Papers.arxiv_2004_12710.VecLT`.
- `Papers.arxiv_2004_12710.finBackwardRec`, `Papers.arxiv_2004_12710.finForwardRec`,
  `Papers.arxiv_2004_12710.fin_backward_induction`,
  `Papers.arxiv_2004_12710.fin_forward_induction`.
- `Papers.arxiv_2004_12710.gradVec`, `Papers.arxiv_2004_12710.hessianMat`,
  `Papers.arxiv_2004_12710.partialGradX`, `Papers.arxiv_2004_12710.partialGradU`,
  `Papers.arxiv_2004_12710.jacobianX`, `Papers.arxiv_2004_12710.jacobianU`,
  `Papers.arxiv_2004_12710.partialHessXX`, `Papers.arxiv_2004_12710.partialHessUU`,
  `Papers.arxiv_2004_12710.partialHessXU`, `Papers.arxiv_2004_12710.partialHessUX`,
  `Papers.arxiv_2004_12710.tensorXX`, `Papers.arxiv_2004_12710.tensorUU`,
  `Papers.arxiv_2004_12710.tensorXU`, `Papers.arxiv_2004_12710.tensorUX`,
  `Papers.arxiv_2004_12710.tensorContract`.
- `Papers.arxiv_2004_12710.OptimalControlProblem`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.FeasTuple`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.InfeasTuple`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.ValueModel`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.StageQModel`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.FeasHatQ`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.FeasBackwardCoeffs`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.InfeasHatQ`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.InfeasBackwardCoeffs`.

## Source correspondence

In `ms.tex`:
- Section 2 (, , , ,
  lines 173–210): `OptimalControlProblem`, `totalCost`, `stageLagrangian`, `lagrangian`,
  `compResidual`.
- Section 3.A and 3.C (lines 255–377, 517–594): `StageQModel`, `FeasHatQ`, `FeasBackwardCoeffs`,
  `FeasTuple`, `InfeasHatQ`, `InfeasBackwardCoeffs`, `InfeasTuple`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Finset
open scoped BigOperators Topology ContDiff

namespace Papers.arxiv_2004_12710

/-! ### 1. Vector, Diagonal-Matrix, and Elementwise Operations -/

section VectorOps
variable {k : ℕ}

/-- Diagonal matrix $\mathrm{diag}[v] \in \mathbb{R}^{k \times k}$ obtained by placing vector $v$
on its main diagonal. -/
def diagMat (v : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal v

/-- Definitional unfolding of `diagMat`. -/
theorem diagMat_def (v : Fin k → ℝ) : diagMat v = Matrix.diagonal v := rfl

@[simp, grind =]
theorem diagMat_apply_self (v : Fin k → ℝ) (i : Fin k) : diagMat v i i = v i := by
  simp [diagMat]

theorem diagMat_apply_ne (v : Fin k → ℝ) {i j : Fin k} (h : i ≠ j) : diagMat v i j = 0 :=
  Matrix.diagonal_apply_ne _ h

/-- Elementwise (Hadamard) vector multiplication $u \odot v$ on $\mathbb{R}^k$. -/
def hadamardProd (u v : Fin k → ℝ) : Fin k → ℝ :=
  fun i ↦ u i * v i

/-- Definitional unfolding of `hadamardProd`. -/
theorem hadamardProd_def (u v : Fin k → ℝ) : hadamardProd u v = fun i ↦ u i * v i := rfl

@[simp, grind =]
theorem hadamardProd_apply (u v : Fin k → ℝ) (i : Fin k) :
    hadamardProd u v i = u i * v i := rfl

theorem hadamardProd_comm (u v : Fin k → ℝ) : hadamardProd u v = hadamardProd v u := by
  ext i; exact mul_comm (u i) (v i)

@[simp, grind =]
theorem diagMat_mulVec (u v : Fin k → ℝ) : diagMat u *ᵥ v = hadamardProd u v := by
  ext i; simp [diagMat, hadamardProd, mulVec, dotProduct, Matrix.diagonal_apply]

@[simp, grind =]
theorem diagMat_transpose (v : Fin k → ℝ) : (diagMat v)ᵀ = diagMat v :=
  Matrix.diagonal_transpose v

@[simp, grind =]
theorem diagMat_mul_diagMat (u v : Fin k → ℝ) :
    diagMat u * diagMat v = diagMat (hadamardProd u v) :=
  Matrix.diagonal_mul_diagonal u v

/-- A diagonal matrix $\mathrm{diag}[v]$ is invertible if and only if all entries of $v$ are
nonzero. -/
theorem isUnit_diagMat_iff (v : Fin k → ℝ) : IsUnit (diagMat v) ↔ ∀ i, v i ≠ 0 := by
  rw [diagMat, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  simp

/-- Explicit inverse of a diagonal matrix $\mathrm{diag}[v]$ with nonzero entries. -/
theorem inv_diagMat {v : Fin k → ℝ} (h : ∀ i, v i ≠ 0) :
    (diagMat v)⁻¹ = diagMat (fun i ↦ (v i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [diagMat_mul_diagMat]
  have h1 : hadamardProd v (fun i ↦ (v i)⁻¹) = fun _ ↦ 1 := by
    ext i; exact mul_inv_cancel₀ (h i)
  rw [h1, diagMat, Matrix.diagonal_one]

/-- Constant perturbation vector $\bm{\mu} = (\mu, \ldots, \mu)^T \in \mathbb{R}^k$. -/
def perturbationVec (k : ℕ) (μ : ℝ) : Fin k → ℝ :=
  fun _ ↦ μ

/-- Definitional unfolding of `perturbationVec`. -/
theorem perturbationVec_def (k : ℕ) (μ : ℝ) : perturbationVec k μ = fun _ ↦ μ := rfl

@[simp, grind =]
theorem perturbationVec_apply (k : ℕ) (μ : ℝ) (i : Fin k) :
    perturbationVec k μ i = μ := rfl

/-- Componentwise strict inequality $u < v$ on vectors in $\mathbb{R}^k$ ($u_i < v_i$ for all
$i$). -/
def VecLT (u v : Fin k → ℝ) : Prop :=
  ∀ i, u i < v i

/-- Definitional unfolding of `VecLT`. -/
theorem vecLT_def (u v : Fin k → ℝ) : VecLT u v = (∀ i, u i < v i) := rfl

@[simp, grind =]
theorem vecLT_iff (u v : Fin k → ℝ) : VecLT u v ↔ ∀ i, u i < v i := Iff.rfl

/-- Componentwise strict inequality implies componentwise non-strict inequality. -/
theorem VecLT.le {u v : Fin k → ℝ} (h : VecLT u v) : u ≤ v :=
  fun i ↦ (h i).le

/-- If $u < 0$ componentwise, then $\mathrm{diag}[u]$ is invertible. -/
theorem VecLT.isUnit_diagMat_of_neg {u : Fin k → ℝ} (h : VecLT u 0) : IsUnit (diagMat u) :=
  (isUnit_diagMat_iff u).2 fun i ↦ (h i).ne

/-- If $0 < u$ componentwise, then $\mathrm{diag}[u]$ is invertible. -/
theorem VecLT.isUnit_diagMat_of_pos {u : Fin k → ℝ} (h : VecLT 0 u) : IsUnit (diagMat u) :=
  (isUnit_diagMat_iff u).2 fun i ↦ (h i).ne'

end VectorOps

/-! ### 2. Horizon Recursion and Induction Principles -/

section HorizonRecursion

/-- Backward recursion over `Fin (N + 1)` from terminal index `Fin.last N` down to `0`. -/
def finBackwardRec : ∀ {N : ℕ} {α : Type*}, α → (Fin N → α → α) → Fin (N + 1) → α
  | 0, _, init, _, _ => init
  | _ + 1, _, init, step, t =>
      Fin.cases (step 0 (finBackwardRec init (fun i ↦ step i.succ) 0))
        (fun i ↦ finBackwardRec init (fun j ↦ step j.succ) i) t

@[simp, grind =]
theorem finBackwardRec_last :
    ∀ {N : ℕ} {α : Type*} (init : α) (step : Fin N → α → α),
      finBackwardRec init step (Fin.last N) = init
  | 0, _, init, _ => rfl
  | N + 1, _, init, step => by
      change finBackwardRec init (fun j ↦ step j.succ) (Fin.last N) = init
      exact finBackwardRec_last init (fun j ↦ step j.succ)

@[simp, grind =]
theorem finBackwardRec_castSucc :
    ∀ {N : ℕ} {α : Type*} (init : α) (step : Fin N → α → α) (t : Fin N),
      finBackwardRec init step t.castSucc = step t (finBackwardRec init step t.succ)
  | N + 1, _, init, step, t => by
      refine Fin.cases ?_ (fun i ↦ ?_) t
      · rfl
      · change finBackwardRec init (fun j ↦ step j.succ) i.castSucc =
          step i.succ (finBackwardRec init (fun j ↦ step j.succ) i.succ)
        exact finBackwardRec_castSucc init (fun j ↦ step j.succ) i

/-- Backward induction principle on `Fin (N + 1)` from `Fin.last N` down to `0`. -/
theorem fin_backward_induction :
    ∀ {N : ℕ} {motive : Fin (N + 1) → Prop},
      motive (Fin.last N) →
      (∀ t : Fin N, motive t.succ → motive t.castSucc) →
      ∀ t : Fin (N + 1), motive t
  | 0, _, hlast, _, t => by
      rw [Fin.eq_zero t]; exact hlast
  | N + 1, motive, hlast, hstep, t => by
      refine Fin.cases ?_ (fun i ↦ ?_) t
      · exact hstep 0 (fin_backward_induction (motive := fun j ↦ motive j.succ)
          hlast (fun j hj ↦ hstep j.succ hj) 0)
      · exact fin_backward_induction (motive := fun j ↦ motive j.succ)
          hlast (fun j hj ↦ hstep j.succ hj) i

/-- Forward recursion over `Fin (N + 1)` from initial index `0` up to `Fin.last N`. -/
def finForwardRec : ∀ {N : ℕ} {α : Type*}, α → (Fin N → α → α) → Fin (N + 1) → α
  | 0, _, init, _, _ => init
  | _ + 1, _, init, step, t =>
      Fin.lastCases
        (step (Fin.last _) (finForwardRec init (fun i ↦ step i.castSucc) (Fin.last _)))
        (fun i ↦ finForwardRec init (fun j ↦ step j.castSucc) i) t

@[simp, grind =]
theorem finForwardRec_zero :
    ∀ {N : ℕ} {α : Type*} (init : α) (step : Fin N → α → α),
      finForwardRec init step 0 = init
  | 0, _, init, _ => rfl
  | N + 1, _, init, step => by
      change finForwardRec init step (0 : Fin (N + 1)).castSucc = init
      rw [finForwardRec, Fin.lastCases_castSucc]
      exact finForwardRec_zero init (fun j ↦ step j.castSucc)

@[simp, grind =]
theorem finForwardRec_succ :
    ∀ {N : ℕ} {α : Type*} (init : α) (step : Fin N → α → α) (t : Fin N),
      finForwardRec init step t.succ = step t (finForwardRec init step t.castSucc)
  | N + 1, _, init, step, t => by
      refine Fin.lastCases ?_ (fun i ↦ ?_) t
      · change finForwardRec init step (Fin.last (N + 1)) =
          step (Fin.last N) (finForwardRec init step (Fin.last N).castSucc)
        simp [finForwardRec]
      · change finForwardRec init step i.succ.castSucc =
          step i.castSucc (finForwardRec init step i.castSucc.castSucc)
        conv_lhs => rw [finForwardRec, Fin.lastCases_castSucc]
        conv_rhs => rw [finForwardRec, Fin.lastCases_castSucc]
        exact finForwardRec_succ init (fun j ↦ step j.castSucc) i

/-- Forward induction principle on `Fin (N + 1)` from `0` up to `Fin.last N`. -/
theorem fin_forward_induction :
    ∀ {N : ℕ} {motive : Fin (N + 1) → Prop},
      motive 0 →
      (∀ t : Fin N, motive t.castSucc → motive t.succ) →
      ∀ t : Fin (N + 1), motive t
  | 0, _, h0, _, t => by
      rw [Fin.eq_zero t]; exact h0
  | N + 1, motive, h0, hstep, t => by
      refine Fin.lastCases ?_ (fun i ↦ ?_) t
      · exact hstep (Fin.last N) (fin_forward_induction (motive := fun j ↦ motive j.castSucc)
          h0 (fun j hj ↦ hstep j.castSucc hj) (Fin.last N))
      · exact fin_forward_induction (motive := fun j ↦ motive j.castSucc)
          h0 (fun j hj ↦ hstep j.castSucc hj) i

end HorizonRecursion

/-! ### 3. Coordinate Gradients, Jacobians, Hessians, and Tensor Contractions -/

section CoordinateCalculus
variable {n m l k : ℕ}

private lemma sum_smul_single_eq (v : Fin n → ℝ) :
    ∑ i : Fin n, v i • (Pi.single i (1 : ℝ) : Fin n → ℝ) = v := by
  ext j; simp [Pi.single_apply]

private lemma sum_prod_single_eq (dx : Fin n → ℝ) (du : Fin m → ℝ) :
    (∑ i : Fin n, dx i • ((Pi.single i (1 : ℝ) : Fin n → ℝ), (0 : Fin m → ℝ))) +
      (∑ j : Fin m, du j • ((0 : Fin n → ℝ), (Pi.single j (1 : ℝ) : Fin m → ℝ))) = (dx, du) := by
  ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]

/-- Coordinate gradient vector $\nabla \varphi(x) \in \mathbb{R}^n$ of a scalar function
$\varphi : \mathbb{R}^n \to \mathbb{R}$. -/
noncomputable def gradVec (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ fderiv ℝ φ x (Pi.single i 1)

/-- Definitional unfolding of `gradVec`. -/
theorem gradVec_def (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    gradVec φ x = fun i ↦ fderiv ℝ φ x (Pi.single i 1) := rfl

@[simp, grind =]
theorem gradVec_apply (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    gradVec φ x i = fderiv ℝ φ x (Pi.single i 1) := rfl

/-- The dot product $\nabla \varphi(x)^T \delta x$ equals the directional Fréchet derivative
$\mathrm{fderiv}\,\varphi(x)(\delta x)$. -/
theorem gradVec_dotProduct (φ : (Fin n → ℝ) → ℝ) (x dx : Fin n → ℝ) :
    gradVec φ x ⬝ᵥ dx = fderiv ℝ φ x dx := by
  conv_rhs => rw [← sum_smul_single_eq dx]
  simp [map_sum, map_smul, dotProduct, gradVec_apply, mul_comm]

/-- Coordinate Hessian matrix $\nabla^2 \varphi(x) \in \mathbb{R}^{n \times n}$ of a scalar
function $\varphi : \mathbb{R}^n \to \mathbb{R}$. -/
noncomputable def hessianMat (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ φ) x (Pi.single i 1) (Pi.single j 1)

/-- Definitional unfolding of `hessianMat`. -/
theorem hessianMat_def (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    hessianMat φ x =
      Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ φ) x (Pi.single i 1) (Pi.single j 1) := rfl

@[simp, grind =]
theorem hessianMat_apply (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    hessianMat φ x i j = fderiv ℝ (fderiv ℝ φ) x (Pi.single i 1) (Pi.single j 1) := rfl

/-- Bilinear evaluation identity $\delta x_1^T \nabla^2 \varphi(x) \delta x_2 =
D^2 \varphi(x)(\delta x_1, \delta x_2)$. -/
theorem dotProduct_hessianMat_mulVec (φ : (Fin n → ℝ) → ℝ) (x dx₁ dx₂ : Fin n → ℝ) :
    dx₁ ⬝ᵥ (hessianMat φ x *ᵥ dx₂) = fderiv ℝ (fderiv ℝ φ) x dx₁ dx₂ := by
  conv_rhs => rw [← sum_smul_single_eq dx₁]
  rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, dotProduct, mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  conv_rhs => rw [← sum_smul_single_eq dx₂]
  simp [map_sum, map_smul, hessianMat_apply, mul_comm]

/-- The coordinate Hessian matrix $\nabla^2 \varphi(x)$ is symmetric whenever $\varphi$ is $C^2$
at $x$. -/
theorem hessianMat_isSymm {φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hφ : ContDiffAt ℝ 2 φ x) :
    (hessianMat φ x).IsSymm := by
  ext i j
  exact hφ.isSymmSndFDerivAt (by norm_num) (Pi.single j 1) (Pi.single i 1)

/-- Partial gradient $g_x(x, u) \in \mathbb{R}^n$ of $g : \mathbb{R}^n \to \mathbb{R}^m \to
\mathbb{R}$ with respect to $x$. -/
noncomputable def partialGradX (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin n → ℝ :=
  fun i ↦ fderiv ℝ (Function.uncurry g) (x, u) (Pi.single i 1, 0)

/-- Definitional unfolding of `partialGradX`. -/
theorem partialGradX_def (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    partialGradX g x u = fun i ↦ fderiv ℝ (Function.uncurry g) (x, u) (Pi.single i 1, 0) := rfl

@[simp, grind =]
theorem partialGradX_apply (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (i : Fin n) :
    partialGradX g x u i = fderiv ℝ (Function.uncurry g) (x, u) (Pi.single i 1, 0) := rfl

/-- Partial gradient $g_u(x, u) \in \mathbb{R}^m$ of $g : \mathbb{R}^n \to \mathbb{R}^m \to
\mathbb{R}$ with respect to $u$. -/
noncomputable def partialGradU (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin m → ℝ :=
  fun j ↦ fderiv ℝ (Function.uncurry g) (x, u) (0, Pi.single j 1)

/-- Definitional unfolding of `partialGradU`. -/
theorem partialGradU_def (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    partialGradU g x u = fun j ↦ fderiv ℝ (Function.uncurry g) (x, u) (0, Pi.single j 1) := rfl

@[simp, grind =]
theorem partialGradU_apply (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (j : Fin m) :
    partialGradU g x u j = fderiv ℝ (Function.uncurry g) (x, u) (0, Pi.single j 1) := rfl

/-- Total first-order variation decomposition
$Dg(x, u)(\delta x, \delta u) = g_x(x, u)^T \delta x + g_u(x, u)^T \delta u$. -/
theorem fderiv_uncurry_eq_partialGrad (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x dx : Fin n → ℝ) (u du : Fin m → ℝ) :
    fderiv ℝ (Function.uncurry g) (x, u) (dx, du) =
      partialGradX g x u ⬝ᵥ dx + partialGradU g x u ⬝ᵥ du := by
  let L := fderiv ℝ (Function.uncurry g) (x, u)
  change L (dx, du) = partialGradX g x u ⬝ᵥ dx + partialGradU g x u ⬝ᵥ du
  rw [← sum_prod_single_eq dx du, L.map_add, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [L.map_smul, smul_eq_mul, mul_comm]; rfl
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [L.map_smul, smul_eq_mul, mul_comm]; rfl

/-- Partial Jacobian matrix $F_x(x, u) \in \mathbb{R}^{k \times n}$ of a vector-valued function
$F : \mathbb{R}^n \to \mathbb{R}^m \to \mathbb{R}^k$ with respect to $x$. -/
noncomputable def jacobianX (F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin k → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) : Matrix (Fin k) (Fin n) ℝ :=
  Matrix.of fun a i ↦ fderiv ℝ (Function.uncurry F) (x, u) (Pi.single i 1, 0) a

/-- Definitional unfolding of `jacobianX`. -/
theorem jacobianX_def (F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin k → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    jacobianX F x u =
      Matrix.of fun a i ↦ fderiv ℝ (Function.uncurry F) (x, u) (Pi.single i 1, 0) a := rfl

@[simp, grind =]
theorem jacobianX_apply (F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin k → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) (a : Fin k) (i : Fin n) :
    jacobianX F x u a i = fderiv ℝ (Function.uncurry F) (x, u) (Pi.single i 1, 0) a := rfl

/-- Partial Jacobian matrix $F_u(x, u) \in \mathbb{R}^{k \times m}$ of a vector-valued function
$F : \mathbb{R}^n \to \mathbb{R}^m \to \mathbb{R}^k$ with respect to $u$. -/
noncomputable def jacobianU (F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin k → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) : Matrix (Fin k) (Fin m) ℝ :=
  Matrix.of fun a j ↦ fderiv ℝ (Function.uncurry F) (x, u) (0, Pi.single j 1) a

/-- Definitional unfolding of `jacobianU`. -/
theorem jacobianU_def (F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin k → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    jacobianU F x u =
      Matrix.of fun a j ↦ fderiv ℝ (Function.uncurry F) (x, u) (0, Pi.single j 1) a := rfl

@[simp, grind =]
theorem jacobianU_apply (F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin k → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) (a : Fin k) (j : Fin m) :
    jacobianU F x u a j = fderiv ℝ (Function.uncurry F) (x, u) (0, Pi.single j 1) a := rfl

/-- Total first-order variation of a vector-valued map:
$DF(x, u)(\delta x, \delta u) = F_x(x, u) \delta x + F_u(x, u) \delta u$. -/
theorem fderiv_vec_uncurry_eq_jacobian (F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin k → ℝ))
    (x dx : Fin n → ℝ) (u du : Fin m → ℝ) :
    fderiv ℝ (Function.uncurry F) (x, u) (dx, du) =
      jacobianX F x u *ᵥ dx + jacobianU F x u *ᵥ du := by
  let L := fderiv ℝ (Function.uncurry F) (x, u)
  change L (dx, du) = jacobianX F x u *ᵥ dx + jacobianU F x u *ᵥ du
  rw [← sum_prod_single_eq dx du, L.map_add, map_sum, map_sum]
  ext a
  simp only [Pi.add_apply, Finset.sum_apply, mulVec, dotProduct, jacobianX_apply, jacobianU_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [L.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [L.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Partial Hessian matrix $g_{xx}(x, u) \in \mathbb{R}^{n \times n}$ of $g : \mathbb{R}^n \to
\mathbb{R}^m \to \mathbb{R}$. -/
noncomputable def partialHessXX (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦
    fderiv ℝ (fderiv ℝ (Function.uncurry g)) (x, u) (Pi.single i 1, 0) (Pi.single k 1, 0)

/-- Definitional unfolding of `partialHessXX`. -/
theorem partialHessXX_def (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    partialHessXX g x u = Matrix.of fun i k ↦
      fderiv ℝ (fderiv ℝ (Function.uncurry g)) (x, u) (Pi.single i 1, 0) (Pi.single k 1, 0) := rfl

@[simp, grind =]
theorem partialHessXX_apply (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (i k : Fin n) :
    partialHessXX g x u i k =
      fderiv ℝ (fderiv ℝ (Function.uncurry g)) (x, u) (Pi.single i 1, 0) (Pi.single k 1, 0) := rfl

/-- Partial Hessian matrix $g_{uu}(x, u) \in \mathbb{R}^{m \times m}$ of $g : \mathbb{R}^n \to
\mathbb{R}^m \to \mathbb{R}$. -/
noncomputable def partialHessUU (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j l ↦
    fderiv ℝ (fderiv ℝ (Function.uncurry g)) (x, u) (0, Pi.single j 1) (0, Pi.single l 1)

/-- Definitional unfolding of `partialHessUU`. -/
theorem partialHessUU_def (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    partialHessUU g x u = Matrix.of fun j l ↦
      fderiv ℝ (fderiv ℝ (Function.uncurry g)) (x, u) (0, Pi.single j 1) (0, Pi.single l 1) := rfl

@[simp, grind =]
theorem partialHessUU_apply (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (j l : Fin m) :
    partialHessUU g x u j l =
      fderiv ℝ (fderiv ℝ (Function.uncurry g)) (x, u) (0, Pi.single j 1) (0, Pi.single l 1) := rfl

/-- Mixed partial Hessian matrix $g_{xu}(x, u) \in \mathbb{R}^{n \times m}$ of $g : \mathbb{R}^n
\to \mathbb{R}^m \to \mathbb{R}$. -/
noncomputable def partialHessXU (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ (Function.uncurry g)) (x, u) (Pi.single i 1, 0) (0, Pi.single j 1)

/-- Definitional unfolding of `partialHessXU`. -/
theorem partialHessXU_def (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    partialHessXU g x u = Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ (Function.uncurry g)) (x, u) (Pi.single i 1, 0) (0, Pi.single j 1) := rfl

@[simp, grind =]
theorem partialHessXU_apply (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (i : Fin n) (j : Fin m) :
    partialHessXU g x u i j =
      fderiv ℝ (fderiv ℝ (Function.uncurry g)) (x, u) (Pi.single i 1, 0) (0, Pi.single j 1) := rfl

/-- Mixed partial Hessian matrix $g_{ux}(x, u) = (g_{xu}(x, u))^T \in \mathbb{R}^{m \times n}$. -/
noncomputable def partialHessUX (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  (partialHessXU g x u)ᵀ

/-- Definitional unfolding of `partialHessUX`. -/
theorem partialHessUX_def (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    partialHessUX g x u = (partialHessXU g x u)ᵀ := rfl

@[simp, grind =]
theorem partialHessUX_apply (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (j : Fin m) (i : Fin n) :
    partialHessUX g x u j i = partialHessXU g x u i j := rfl

/-- Symmetry of $g_{xx}(x, u)$ when $\mathrm{uncurry}\,g$ is $C^2$ at $(x, u)$. -/
theorem partialHessXX_isSymm {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {x : Fin n → ℝ} {u : Fin m → ℝ}
    (hg : ContDiffAt ℝ 2 (Function.uncurry g) (x, u)) : (partialHessXX g x u).IsSymm := by
  ext i k
  exact hg.isSymmSndFDerivAt (by norm_num) (Pi.single k 1, 0) (Pi.single i 1, 0)

/-- Symmetry of $g_{uu}(x, u)$ when $\mathrm{uncurry}\,g$ is $C^2$ at $(x, u)$. -/
theorem partialHessUU_isSymm {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {x : Fin n → ℝ} {u : Fin m → ℝ}
    (hg : ContDiffAt ℝ 2 (Function.uncurry g) (x, u)) : (partialHessUU g x u).IsSymm := by
  ext j l
  exact hg.isSymmSndFDerivAt (by norm_num) (0, Pi.single l 1) (0, Pi.single j 1)

/-- Third-order state-state derivative tensor $F_{xx}(x, u) : \mathrm{Fin}\,k \to
\mathbb{R}^{n \times n}$ of $F : \mathbb{R}^n \to \mathbb{R}^m \to \mathbb{R}^k$. -/
noncomputable def tensorXX (F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin k → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin k → Matrix (Fin n) (Fin n) ℝ :=
  fun a ↦ partialHessXX (fun x' u' ↦ F x' u' a) x u

/-- Definitional unfolding of `tensorXX`. -/
theorem tensorXX_def (F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin k → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    tensorXX F x u = fun a ↦ partialHessXX (fun x' u' ↦ F x' u' a) x u := rfl

@[simp, grind =]
theorem tensorXX_apply (F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin k → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) (a : Fin k) :
    tensorXX F x u a = partialHessXX (fun x' u' ↦ F x' u' a) x u := rfl

/-- Third-order control-control derivative tensor $F_{uu}(x, u) : \mathrm{Fin}\,k \to
\mathbb{R}^{m \times m}$ of $F : \mathbb{R}^n \to \mathbb{R}^m \to \mathbb{R}^k$. -/
noncomputable def tensorUU (F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin k → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin k → Matrix (Fin m) (Fin m) ℝ :=
  fun a ↦ partialHessUU (fun x' u' ↦ F x' u' a) x u

/-- Definitional unfolding of `tensorUU`. -/
theorem tensorUU_def (F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin k → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    tensorUU F x u = fun a ↦ partialHessUU (fun x' u' ↦ F x' u' a) x u := rfl

@[simp, grind =]
theorem tensorUU_apply (F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin k → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) (a : Fin k) :
    tensorUU F x u a = partialHessUU (fun x' u' ↦ F x' u' a) x u := rfl

/-- Third-order state-control derivative tensor $F_{xu}(x, u) : \mathrm{Fin}\,k \to
\mathbb{R}^{n \times m}$ of $F : \mathbb{R}^n \to \mathbb{R}^m \to \mathbb{R}^k$. -/
noncomputable def tensorXU (F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin k → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin k → Matrix (Fin n) (Fin m) ℝ :=
  fun a ↦ partialHessXU (fun x' u' ↦ F x' u' a) x u

/-- Definitional unfolding of `tensorXU`. -/
theorem tensorXU_def (F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin k → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    tensorXU F x u = fun a ↦ partialHessXU (fun x' u' ↦ F x' u' a) x u := rfl

@[simp, grind =]
theorem tensorXU_apply (F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin k → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) (a : Fin k) :
    tensorXU F x u a = partialHessXU (fun x' u' ↦ F x' u' a) x u := rfl

/-- Third-order control-state derivative tensor $F_{ux}(x, u) : \mathrm{Fin}\,k \to
\mathbb{R}^{m \times n}$ of $F : \mathbb{R}^n \to \mathbb{R}^m \to \mathbb{R}^k$. -/
noncomputable def tensorUX (F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin k → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin k → Matrix (Fin m) (Fin n) ℝ :=
  fun a ↦ (tensorXU F x u a)ᵀ

/-- Definitional unfolding of `tensorUX`. -/
theorem tensorUX_def (F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin k → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    tensorUX F x u = fun a ↦ (tensorXU F x u a)ᵀ := rfl

@[simp, grind =]
theorem tensorUX_apply (F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin k → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) (a : Fin k) :
    tensorUX F x u a = (tensorXU F x u a)ᵀ := rfl

/-- Contraction $v \cdot T = \sum_{a} v_a T_a$ of a vector $v \in \mathbb{R}^k$ with a
matrix-valued family $T : \mathrm{Fin}\,k \to \mathrm{Matrix}\,\alpha\,\beta\,\mathbb{R}$. -/
def tensorContract {α β : Type*} (v : Fin k → ℝ) (T : Fin k → Matrix α β ℝ) : Matrix α β ℝ :=
  ∑ a : Fin k, v a • T a

/-- Definitional unfolding of `tensorContract`. -/
theorem tensorContract_def {α β : Type*} (v : Fin k → ℝ) (T : Fin k → Matrix α β ℝ) :
    tensorContract v T = ∑ a : Fin k, v a • T a := rfl

@[simp, grind =]
theorem tensorContract_apply {α β : Type*} (v : Fin k → ℝ) (T : Fin k → Matrix α β ℝ)
    (i : α) (j : β) : tensorContract v T i j = ∑ a : Fin k, v a * T a i j := by
  simp [tensorContract, Matrix.sum_apply]

@[simp, grind =]
theorem tensorContract_zero_left {α β : Type*} (T : Fin k → Matrix α β ℝ) :
    tensorContract (0 : Fin k → ℝ) T = 0 := by
  simp [tensorContract]

@[simp, grind =]
theorem tensorContract_transpose {α β : Type*} (v : Fin k → ℝ) (T : Fin k → Matrix α β ℝ) :
    (tensorContract v T)ᵀ = tensorContract v (fun a ↦ (T a)ᵀ) := by
  ext j i; simp [tensorContract_apply]

end CoordinateCalculus

/-! ### 4. Constrained Finite-Time Optimal Control Problem and Algorithmic Carriers -/

/-- Discrete-time finite-horizon inequality-constrained optimal control problem `\eqref{CFTOCP}`
with state dimension `n`, control dimension `m`, constraint dimension `l`, and horizon length
`N`: dynamics $x_{t+1} = f(x_t, u_t)$, stage inequality constraints $c(x_t, u_t) \le 0$, stage cost
$q(x_t, u_t)$, and terminal cost $p(x_N)$. -/
@[ext]
structure OptimalControlProblem (n m l N : ℕ) where
  /-- Discrete-time state transition map $f : \mathbb{R}^n \times \mathbb{R}^m \to \mathbb{R}^n$. -/
  f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)
  /-- Stage inequality constraint map $c : \mathbb{R}^n \times \mathbb{R}^m \to \mathbb{R}^l$
  ($c(x_t, u_t) \le 0$). -/
  c : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)
  /-- Stage cost function $q : \mathbb{R}^n \times \mathbb{R}^m \to \mathbb{R}$. -/
  q : (Fin n → ℝ) → (Fin m → ℝ) → ℝ
  /-- Terminal cost function $p : \mathbb{R}^n \to \mathbb{R}$. -/
  p : (Fin n → ℝ) → ℝ

namespace OptimalControlProblem
variable {n m l N : ℕ}

/-- Standing $C^2$ smoothness condition of Section 2: $f$, $c$, $q$, and $p$ are twice continuously
differentiable. -/
def IsC2 (P : OptimalControlProblem n m l N) : Prop :=
  ContDiff ℝ 2 (Function.uncurry P.f) ∧
    ContDiff ℝ 2 (Function.uncurry P.c) ∧
    ContDiff ℝ 2 (Function.uncurry P.q) ∧
    ContDiff ℝ 2 P.p

/-- Definitional unfolding of `OptimalControlProblem.IsC2`. -/
theorem isC2_def (P : OptimalControlProblem n m l N) :
    P.IsC2 = (ContDiff ℝ 2 (Function.uncurry P.f) ∧
      ContDiff ℝ 2 (Function.uncurry P.c) ∧
      ContDiff ℝ 2 (Function.uncurry P.q) ∧
      ContDiff ℝ 2 P.p) := rfl

@[simp, grind =]
theorem isC2_iff (P : OptimalControlProblem n m l N) :
    P.IsC2 ↔ ContDiff ℝ 2 (Function.uncurry P.f) ∧
      ContDiff ℝ 2 (Function.uncurry P.c) ∧
      ContDiff ℝ 2 (Function.uncurry P.q) ∧
      ContDiff ℝ 2 P.p := Iff.rfl

/-- $C^3$ smoothness condition on $f$, $c$, $q$, and $p$, ensuring locally Lipschitz second
derivatives for quadratic Taylor remainders of the first-order optimality map. -/
def IsC3 (P : OptimalControlProblem n m l N) : Prop :=
  ContDiff ℝ 3 (Function.uncurry P.f) ∧
    ContDiff ℝ 3 (Function.uncurry P.c) ∧
    ContDiff ℝ 3 (Function.uncurry P.q) ∧
    ContDiff ℝ 3 P.p

/-- Definitional unfolding of `OptimalControlProblem.IsC3`. -/
theorem isC3_def (P : OptimalControlProblem n m l N) :
    P.IsC3 = (ContDiff ℝ 3 (Function.uncurry P.f) ∧
      ContDiff ℝ 3 (Function.uncurry P.c) ∧
      ContDiff ℝ 3 (Function.uncurry P.q) ∧
      ContDiff ℝ 3 P.p) := rfl

@[simp, grind =]
theorem isC3_iff (P : OptimalControlProblem n m l N) :
    P.IsC3 ↔ ContDiff ℝ 3 (Function.uncurry P.f) ∧
      ContDiff ℝ 3 (Function.uncurry P.c) ∧
      ContDiff ℝ 3 (Function.uncurry P.q) ∧
      ContDiff ℝ 3 P.p := Iff.rfl

/-- Every $C^3$ optimal control problem is $C^2$. -/
theorem IsC3.isC2 {P : OptimalControlProblem n m l N} (h : P.IsC3) : P.IsC2 :=
  ⟨h.1.of_le (by norm_num), h.2.1.of_le (by norm_num),
    h.2.2.1.of_le (by norm_num), h.2.2.2.of_le (by norm_num)⟩

/-- Total finite-horizon objective cost
$J(\bm{x}, \bm{u}) = \sum_{t=0}^{N-1} q(x_t, u_t) + p(x_N)$ in `\eqref{CFTOCP}`. -/
def totalCost (P : OptimalControlProblem n m l N)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ) : ℝ :=
  (∑ t : Fin N, P.q (x t.castSucc) (u t)) + P.p (x (Fin.last N))

/-- Definitional unfolding of `OptimalControlProblem.totalCost`. -/
theorem totalCost_def (P : OptimalControlProblem n m l N)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ) :
    P.totalCost x u = (∑ t : Fin N, P.q (x t.castSucc) (u t)) + P.p (x (Fin.last N)) := rfl

/-- Dynamic feasibility of a state-control pair $(\bm{x}, \bm{u})$: $x_{t+1} = f(x_t, u_t)$ for all
$t \in \{0, \ldots, N-1\}$. -/
def IsDynamicallyFeasible (P : OptimalControlProblem n m l N)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ) : Prop :=
  ∀ t : Fin N, x t.succ = P.f (x t.castSucc) (u t)

/-- Definitional unfolding of `OptimalControlProblem.IsDynamicallyFeasible`. -/
theorem isDynamicallyFeasible_def (P : OptimalControlProblem n m l N)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ) :
    P.IsDynamicallyFeasible x u = (∀ t : Fin N, x t.succ = P.f (x t.castSucc) (u t)) := rfl

@[simp, grind =]
theorem isDynamicallyFeasible_iff (P : OptimalControlProblem n m l N)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ) :
    P.IsDynamicallyFeasible x u ↔ ∀ t : Fin N, x t.succ = P.f (x t.castSucc) (u t) := Iff.rfl

/-- Inequality constraint satisfaction $c(x_t, u_t) \le 0$ for all $t \in \{0, \ldots, N-1\}$. -/
def IsConstraintFeasible (P : OptimalControlProblem n m l N)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ) : Prop :=
  ∀ t : Fin N, P.c (x t.castSucc) (u t) ≤ 0

/-- Definitional unfolding of `OptimalControlProblem.IsConstraintFeasible`. -/
theorem isConstraintFeasible_def (P : OptimalControlProblem n m l N)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ) :
    P.IsConstraintFeasible x u = (∀ t : Fin N, P.c (x t.castSucc) (u t) ≤ 0) := rfl

@[simp, grind =]
theorem isConstraintFeasible_iff (P : OptimalControlProblem n m l N)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ) :
    P.IsConstraintFeasible x u ↔ ∀ t : Fin N, P.c (x t.castSucc) (u t) ≤ 0 := Iff.rfl

/-- Full feasibility in `\eqref{CFTOCP}` at initial state $\bar x_0$: $x_0 = \bar x_0$,
$x_{t+1} = f(x_t, u_t)$, and $c(x_t, u_t) \le 0$ for all $t \in \{0, \ldots, N-1\}$. -/
def IsOCPFeasible (P : OptimalControlProblem n m l N) (x₀ : Fin n → ℝ)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ) : Prop :=
  x 0 = x₀ ∧ P.IsDynamicallyFeasible x u ∧ P.IsConstraintFeasible x u

/-- Definitional unfolding of `OptimalControlProblem.IsOCPFeasible`. -/
theorem isOCPFeasible_def (P : OptimalControlProblem n m l N) (x₀ : Fin n → ℝ)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ) :
    P.IsOCPFeasible x₀ x u =
      (x 0 = x₀ ∧ P.IsDynamicallyFeasible x u ∧ P.IsConstraintFeasible x u) := rfl

@[simp, grind =]
theorem isOCPFeasible_iff (P : OptimalControlProblem n m l N) (x₀ : Fin n → ℝ)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ) :
    P.IsOCPFeasible x₀ x u ↔
      x 0 = x₀ ∧ P.IsDynamicallyFeasible x u ∧ P.IsConstraintFeasible x u := Iff.rfl

/-- Optimal value $J_N^\star(\bar x_0)$ of `\eqref{CFTOCP}` in `EReal`, defined as the infimum of
`totalCost` over all feasible state-control trajectories starting at $\bar x_0$. -/
noncomputable def optimalValue (P : OptimalControlProblem n m l N) (x₀ : Fin n → ℝ) : EReal :=
  sInf {v : EReal | ∃ (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ),
    P.IsOCPFeasible x₀ x u ∧ v = (P.totalCost x u : EReal)}

/-- Definitional unfolding of `OptimalControlProblem.optimalValue`. -/
theorem optimalValue_def (P : OptimalControlProblem n m l N) (x₀ : Fin n → ℝ) :
    P.optimalValue x₀ =
      sInf {v : EReal | ∃ (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ),
        P.IsOCPFeasible x₀ x u ∧ v = (P.totalCost x u : EReal)} := rfl

/-- Stage Lagrangian function $\ell(x, u, s) := q(x, u) + s^T c(x, u)$ from `\eqref{pdnested}`. -/
def stageLagrangian (P : OptimalControlProblem n m l N)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (s : Fin l → ℝ) : ℝ :=
  P.q x u + s ⬝ᵥ P.c x u

/-- Definitional unfolding of `OptimalControlProblem.stageLagrangian`. -/
theorem stageLagrangian_def (P : OptimalControlProblem n m l N)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (s : Fin l → ℝ) :
    P.stageLagrangian x u s = P.q x u + s ⬝ᵥ P.c x u := rfl

@[simp, grind =]
theorem stageLagrangian_zero_dual (P : OptimalControlProblem n m l N)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    P.stageLagrangian x u 0 = P.q x u := by
  simp [stageLagrangian]

/-- Full Lagrangian function $L(\bm{x}, \bm{u}, \bm{\lambda}, \bm{s})$ for `\eqref{CFTOCP}` at
initial state $\bar x_0$. -/
def lagrangian (P : OptimalControlProblem n m l N) (x₀ : Fin n → ℝ)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ)
    (lam : Fin (N + 1) → Fin n → ℝ) (s : Fin N → Fin l → ℝ) : ℝ :=
  (∑ t : Fin N, P.stageLagrangian (x t.castSucc) (u t) (s t)) + P.p (x (Fin.last N)) +
    lam 0 ⬝ᵥ (x₀ - x 0) +
    ∑ t : Fin N, lam t.succ ⬝ᵥ (P.f (x t.castSucc) (u t) - x t.succ)

/-- Definitional unfolding of `OptimalControlProblem.lagrangian`. -/
theorem lagrangian_def (P : OptimalControlProblem n m l N) (x₀ : Fin n → ℝ)
    (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ)
    (lam : Fin (N + 1) → Fin n → ℝ) (s : Fin N → Fin l → ℝ) :
    P.lagrangian x₀ x u lam s =
      (∑ t : Fin N, P.stageLagrangian (x t.castSucc) (u t) (s t)) + P.p (x (Fin.last N)) +
        lam 0 ⬝ᵥ (x₀ - x 0) +
        ∑ t : Fin N, lam t.succ ⬝ᵥ (P.f (x t.castSucc) (u t) - x t.succ) := rfl

/-- Perturbed complementarity residual $r_t := S_t c(x_t, u_t) + \bm{\mu}$ at time step $t$. -/
def compResidual (P : OptimalControlProblem n m l N) (μ : ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (s : Fin l → ℝ) : Fin l → ℝ :=
  diagMat s *ᵥ P.c x u + perturbationVec l μ

/-- Definitional unfolding of `OptimalControlProblem.compResidual`. -/
theorem compResidual_def (P : OptimalControlProblem n m l N) (μ : ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (s : Fin l → ℝ) :
    P.compResidual μ x u s = diagMat s *ᵥ P.c x u + perturbationVec l μ := rfl

@[simp, grind =]
theorem compResidual_apply (P : OptimalControlProblem n m l N) (μ : ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (s : Fin l → ℝ) (i : Fin l) :
    P.compResidual μ x u s i = s i * P.c x u i + μ := by
  simp [compResidual]

/-- Value-function gradient and Hessian pair $(V_x^t, V_{xx}^t)$ propagated backward across
$t = N, \ldots, 0$. -/
abbrev ValueModel (n : ℕ) := (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ

/-- Trajectory tuple $w = (\bm{x}, \bm{u}, \bm{s})$ for Feasible-IPDDP (Section 3.A–3.B). -/
abbrev FeasTuple (n m l N : ℕ) :=
  (Fin (N + 1) → Fin n → ℝ) × (Fin N → Fin m → ℝ) × (Fin N → Fin l → ℝ)

/-- State trajectory $\bm{x} = (x_0, \ldots, x_N)$ of a Feasible-IPDDP tuple $w$. -/
def FeasTuple.x (w : FeasTuple n m l N) : Fin (N + 1) → Fin n → ℝ := w.1

/-- Definitional unfolding of `FeasTuple.x`. -/
theorem FeasTuple.x_def (w : FeasTuple n m l N) : w.x = w.1 := rfl

/-- Control sequence $\bm{u} = (u_0, \ldots, u_{N-1})$ of a Feasible-IPDDP tuple $w$. -/
def FeasTuple.u (w : FeasTuple n m l N) : Fin N → Fin m → ℝ := w.2.1

/-- Definitional unfolding of `FeasTuple.u`. -/
theorem FeasTuple.u_def (w : FeasTuple n m l N) : w.u = w.2.1 := rfl

/-- Dual multiplier sequence $\bm{s} = (s_0, \ldots, s_{N-1})$ of a Feasible-IPDDP tuple $w$. -/
def FeasTuple.s (w : FeasTuple n m l N) : Fin N → Fin l → ℝ := w.2.2

/-- Definitional unfolding of `FeasTuple.s`. -/
theorem FeasTuple.s_def (w : FeasTuple n m l N) : w.s = w.2.2 := rfl

@[simp] theorem FeasTuple.x_mk (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ)
    (s : Fin N → Fin l → ℝ) : FeasTuple.x (x, u, s) = x := rfl

@[simp] theorem FeasTuple.u_mk (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ)
    (s : Fin N → Fin l → ℝ) : FeasTuple.u (x, u, s) = u := rfl

@[simp] theorem FeasTuple.s_mk (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ)
    (s : Fin N → Fin l → ℝ) : FeasTuple.s (x, u, s) = s := rfl

/-- Trajectory tuple $w = (\bm{x}, \bm{u}, \bm{s}, \bm{y})$ with slack variables $\bm{y}$ for
Infeasible-IPDDP (Section 3.C–3.D). -/
abbrev InfeasTuple (n m l N : ℕ) :=
  (Fin (N + 1) → Fin n → ℝ) × (Fin N → Fin m → ℝ) ×
    (Fin N → Fin l → ℝ) × (Fin N → Fin l → ℝ)

/-- State trajectory $\bm{x} = (x_0, \ldots, x_N)$ of an Infeasible-IPDDP tuple $w$. -/
def InfeasTuple.x (w : InfeasTuple n m l N) : Fin (N + 1) → Fin n → ℝ := w.1

/-- Definitional unfolding of `InfeasTuple.x`. -/
theorem InfeasTuple.x_def (w : InfeasTuple n m l N) : w.x = w.1 := rfl

/-- Control sequence $\bm{u} = (u_0, \ldots, u_{N-1})$ of an Infeasible-IPDDP tuple $w$. -/
def InfeasTuple.u (w : InfeasTuple n m l N) : Fin N → Fin m → ℝ := w.2.1

/-- Definitional unfolding of `InfeasTuple.u`. -/
theorem InfeasTuple.u_def (w : InfeasTuple n m l N) : w.u = w.2.1 := rfl

/-- Dual multiplier sequence $\bm{s} = (s_0, \ldots, s_{N-1})$ of an Infeasible-IPDDP tuple $w$. -/
def InfeasTuple.s (w : InfeasTuple n m l N) : Fin N → Fin l → ℝ := w.2.2.1

/-- Definitional unfolding of `InfeasTuple.s`. -/
theorem InfeasTuple.s_def (w : InfeasTuple n m l N) : w.s = w.2.2.1 := rfl

/-- Slack sequence $\bm{y} = (y_0, \ldots, y_{N-1})$ of an Infeasible-IPDDP tuple $w$. -/
def InfeasTuple.y (w : InfeasTuple n m l N) : Fin N → Fin l → ℝ := w.2.2.2

/-- Definitional unfolding of `InfeasTuple.y`. -/
theorem InfeasTuple.y_def (w : InfeasTuple n m l N) : w.y = w.2.2.2 := rfl

@[simp] theorem InfeasTuple.x_mk (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ)
    (s y : Fin N → Fin l → ℝ) : InfeasTuple.x (x, u, s, y) = x := rfl

@[simp] theorem InfeasTuple.u_mk (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ)
    (s y : Fin N → Fin l → ℝ) : InfeasTuple.u (x, u, s, y) = u := rfl

@[simp] theorem InfeasTuple.s_mk (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ)
    (s y : Fin N → Fin l → ℝ) : InfeasTuple.s (x, u, s, y) = s := rfl

@[simp] theorem InfeasTuple.y_mk (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ)
    (s y : Fin N → Fin l → ℝ) : InfeasTuple.y (x, u, s, y) = y := rfl

/-- Stage $Q$-model coefficients `\eqref{dQ}` at stage $(x_t, u_t, s_t)$ given future value model
$(V_x^{t+1}, V_{xx}^{t+1})$. -/
@[ext]
structure StageQModel (n m l : ℕ) where
  /-- $Q_s^t = c(x_t, u_t)$. -/
  Qs : Fin l → ℝ
  /-- $Q_{sx}^t = c_x(x_t, u_t)$. -/
  Qsx : Matrix (Fin l) (Fin n) ℝ
  /-- $Q_{su}^t = c_u(x_t, u_t)$. -/
  Qsu : Matrix (Fin l) (Fin m) ℝ
  /-- $Q_x^t = \ell_x + f_x^T V_x^{t+1}$. -/
  Qx : Fin n → ℝ
  /-- $Q_u^t = \ell_u + f_u^T V_x^{t+1}$. -/
  Qu : Fin m → ℝ
  /-- $Q_{xx}^t = \ell_{xx} + f_x^T V_{xx}^{t+1} f_x + V_x^{t+1} \cdot f_{xx}$. -/
  Qxx : Matrix (Fin n) (Fin n) ℝ
  /-- $Q_{uu}^t = \ell_{uu} + f_u^T V_{xx}^{t+1} f_u + V_x^{t+1} \cdot f_{uu}$. -/
  Quu : Matrix (Fin m) (Fin m) ℝ
  /-- $Q_{xu}^t = \ell_{xu} + f_x^T V_{xx}^{t+1} f_u + V_x^{t+1} \cdot f_{xu}$. -/
  Qxu : Matrix (Fin n) (Fin m) ℝ

/-- Transpose $Q_{xs}^t = (Q_{sx}^t)^T$. -/
def StageQModel.Qxs {n m l : ℕ} (Q : StageQModel n m l) : Matrix (Fin n) (Fin l) ℝ :=
  Q.Qsxᵀ

/-- Definitional unfolding of `StageQModel.Qxs`. -/
theorem StageQModel.Qxs_def {n m l : ℕ} (Q : StageQModel n m l) : Q.Qxs = Q.Qsxᵀ := rfl

/-- Transpose $Q_{us}^t = (Q_{su}^t)^T$. -/
def StageQModel.Qus {n m l : ℕ} (Q : StageQModel n m l) : Matrix (Fin m) (Fin l) ℝ :=
  Q.Qsuᵀ

/-- Definitional unfolding of `StageQModel.Qus`. -/
theorem StageQModel.Qus_def {n m l : ℕ} (Q : StageQModel n m l) : Q.Qus = Q.Qsuᵀ := rfl

/-- Transpose $Q_{ux}^t = (Q_{xu}^t)^T$. -/
def StageQModel.Qux {n m l : ℕ} (Q : StageQModel n m l) : Matrix (Fin m) (Fin n) ℝ :=
  Q.Qxuᵀ

/-- Definitional unfolding of `StageQModel.Qux`. -/
theorem StageQModel.Qux_def {n m l : ℕ} (Q : StageQModel n m l) : Q.Qux = Q.Qxuᵀ := rfl

/-- Condensed $Q$-coefficients `\eqref{hatQ}` in Feasible-IPDDP:
$\hat Q_x, \hat Q_u, \hat Q_{xx}, \hat Q_{xu}, \hat Q_{uu}$. -/
@[ext]
structure FeasHatQ (n m : ℕ) where
  /-- $\hat Q_x^t = Q_x^t - Q_{xs}^t C_t^{-1} r_t$. -/
  hatQx : Fin n → ℝ
  /-- $\hat Q_u^t = Q_u^t - Q_{us}^t C_t^{-1} r_t$. -/
  hatQu : Fin m → ℝ
  /-- $\hat Q_{xx}^t = Q_{xx}^t - Q_{xs}^t C_t^{-1} S_t Q_{sx}^t$. -/
  hatQxx : Matrix (Fin n) (Fin n) ℝ
  /-- $\hat Q_{xu}^t = Q_{xu}^t - Q_{xs}^t C_t^{-1} S_t Q_{su}^t$. -/
  hatQxu : Matrix (Fin n) (Fin m) ℝ
  /-- $\hat Q_{uu}^t = Q_{uu}^t - Q_{us}^t C_t^{-1} S_t Q_{su}^t$. -/
  hatQuu : Matrix (Fin m) (Fin m) ℝ

/-- $\hat Q_{ux}^t = (\hat Q_{xu}^t)^T$. -/
def FeasHatQ.hatQux {n m : ℕ} (H : FeasHatQ n m) : Matrix (Fin m) (Fin n) ℝ :=
  H.hatQxuᵀ

/-- Definitional unfolding of `FeasHatQ.hatQux`. -/
theorem FeasHatQ.hatQux_def {n m : ℕ} (H : FeasHatQ n m) : H.hatQux = H.hatQxuᵀ := rfl

/-- Backward update coefficients $(\alpha_t, \beta_t, \eta_t, \theta_t)$ solving
`\eqref{coefficients}` via $P_t$. -/
@[ext]
structure FeasBackwardCoeffs (n m l : ℕ) where
  /-- Feedforward control step $\alpha_t \in \mathbb{R}^m$. -/
  alpha : Fin m → ℝ
  /-- Feedback control gain $\beta_t \in \mathbb{R}^{m \times n}$. -/
  beta : Matrix (Fin m) (Fin n) ℝ
  /-- Feedforward dual step $\eta_t \in \mathbb{R}^l$. -/
  eta : Fin l → ℝ
  /-- Feedback dual gain $\theta_t \in \mathbb{R}^{l \times n}$. -/
  theta : Matrix (Fin l) (Fin n) ℝ

/-- Condensed $Q$-coefficients `\eqref{hatQinfeas}` in Infeasible-IPDDP:
$\hat Q_x, \hat Q_u, \hat Q_{xx}, \hat Q_{xu}, \hat Q_{uu}$. -/
@[ext]
structure InfeasHatQ (n m : ℕ) where
  /-- $\hat Q_x^t = Q_x^t + Q_{xs}^t Y_t^{-1} \hat r_t$. -/
  hatQx : Fin n → ℝ
  /-- $\hat Q_u^t = Q_u^t + Q_{us}^t Y_t^{-1} \hat r_t$. -/
  hatQu : Fin m → ℝ
  /-- $\hat Q_{xx}^t = Q_{xx}^t + Q_{xs}^t Y_t^{-1} S_t Q_{sx}^t$. -/
  hatQxx : Matrix (Fin n) (Fin n) ℝ
  /-- $\hat Q_{xu}^t = Q_{xu}^t + Q_{xs}^t Y_t^{-1} S_t Q_{su}^t$. -/
  hatQxu : Matrix (Fin n) (Fin m) ℝ
  /-- $\hat Q_{uu}^t = Q_{uu}^t + Q_{us}^t Y_t^{-1} S_t Q_{su}^t$. -/
  hatQuu : Matrix (Fin m) (Fin m) ℝ

/-- $\hat Q_{ux}^t = (\hat Q_{xu}^t)^T$. -/
def InfeasHatQ.hatQux {n m : ℕ} (H : InfeasHatQ n m) : Matrix (Fin m) (Fin n) ℝ :=
  H.hatQxuᵀ

/-- Definitional unfolding of `InfeasHatQ.hatQux`. -/
theorem InfeasHatQ.hatQux_def {n m : ℕ} (H : InfeasHatQ n m) : H.hatQux = H.hatQxuᵀ := rfl

/-- Backward update coefficients $(\alpha_t, \beta_t, \eta_t, \theta_t, \chi_t, \zeta_t)$ solving
`\eqref{infeas:sys}` in Infeasible-IPDDP. -/
@[ext]
structure InfeasBackwardCoeffs (n m l : ℕ) where
  /-- Feedforward control step $\alpha_t \in \mathbb{R}^m$. -/
  alpha : Fin m → ℝ
  /-- Feedback control gain $\beta_t \in \mathbb{R}^{m \times n}$. -/
  beta : Matrix (Fin m) (Fin n) ℝ
  /-- Feedforward dual step $\eta_t \in \mathbb{R}^l$. -/
  eta : Fin l → ℝ
  /-- Feedback dual gain $\theta_t \in \mathbb{R}^{l \times n}$. -/
  theta : Matrix (Fin l) (Fin n) ℝ
  /-- Feedforward slack step $\chi_t \in \mathbb{R}^l$. -/
  chi : Fin l → ℝ
  /-- Feedback slack gain $\zeta_t \in \mathbb{R}^{l \times n}$. -/
  zeta : Matrix (Fin l) (Fin n) ℝ

end OptimalControlProblem

end Papers.arxiv_2004_12710
