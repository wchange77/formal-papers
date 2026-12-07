module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Alcalde, Giovanni Fantuzzi,
   "Data-driven discovery of polynomial ODEs with provably bounded solutions", arXiv:2604.26933v1,
   https://arxiv.org/abs/2604.26933v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AbsorbingSet
public import PaperLib.Optimization.SumOfSquares.ClosedCone
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2604_26933.DataDrivenDiscovery
public import Papers.arxiv_2604_26933.LyapunovAbsorbing
public import Papers.arxiv_2604_26933.PolynomialSOS

import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Topology.Order.Compact

/-!
# The SILAS Framework, Well-Posedness, and Block-Coordinate Algorithm

Formalization of Section 2.4 (`\label{ss:overall-method}`, `\label{eq:monster}`,
`\label{th:monster-problem}`, `\label{alg:learn-ode}`) of
`sections/02-methods.tex` for Albert Alcalde and Giovanni Fantuzzi,
*Data-driven discovery of polynomial ODEs with provably bounded solutions* (`arXiv:2604.26933`),
proved in Lean with standard axioms:

1. **Matrix polynomial vector fields and Jacobian–Lie derivative identity**: `matrixFieldPoly`
   parameterizing $\dot{x} = F \zeta(x)$, total-degree and evaluation identities, `basisJacobian`
   for $\nabla \varphi(x)$, and the exact Lie-derivative identity
   `eval x (lieDerivPoly (matrixFieldPoly ζ F) (basisPolyLin φ u))` equaling
   `dotProduct (F *ᵥ ζ(x)) ((basisJacobian φ x)ᵀ *ᵥ u)`.
2. **Joint nonconvex optimization problem (`\label{eq:monster}`)**: objective `monsterObj` with
   Euclidean data-residual equivalence, nonnegativity, continuity, and coercivity
   (`isCoercive_monsterObj` under Frobenius norm); feasibility predicate `IsFeasibleMonster` and
   closedness `isClosed_setOf_isFeasibleMonster` via bounded-degree SOS cone closedness.
3. **Well-posedness and boundedness (`\label{th:monster-problem}`)**: unconditional feasibility
   `monsterProblem_feasible` for `2 ≤ d_v`, global minimum attainment
   `monsterProblem_attains_min`, trajectory boundedness and absorbing-set certification
   `monsterProblem_bounded` (covering both $c = 0$ and $0 < c$), and combined well-posedness
   `monsterProblem_wellPosed`.
4. **Block-coordinate SILAS algorithm (`\label{alg:learn-ode}`)**: initialization feasibility
   `algLearnODE_init_feasible` from any coercivity-feasible Lyapunov coefficient vector (including
   feasible points of the constrained and penalized data-driven problems), attainment of global
   minima in the `F`- and `u`-subproblems (`algLearnODE_FStep_attains_min`,
   `algLearnODE_uStep_attains_min`), the step relation `SilasStep`, and inductive preservation of
   feasibility, monotonic objective decrease, and ODE boundedness
   (`algLearnODE_iterate_step_valid`).

## Main declarations

* `matrixFieldPoly`, `matrixFieldPoly_def`, `matrixFieldPoly_apply`,
  `matrixFieldPoly_totalDegree_le`, `eval_matrixFieldPoly`, `polyVectorFieldEval_matrixFieldPoly`,
  `basisJacobian`, `basisJacobian_def`, `basisJacobian_apply`,
  `eval_lieDerivPoly_matrixFieldPoly`, `inner_polyVectorFieldEval_matrixFieldPoly_gradient`.
* `monsterObj`, `monsterObj_def`, `monsterObj_eq_euclidean_norm_sum`, `monsterObj_nonneg`,
  `continuous_monsterObj`, `isCoercive_monsterObj`, `IsFeasibleMonster`, `isFeasibleMonster_def`,
  `isFeasibleMonster_iff`, `isClosed_setOf_isFeasibleMonster`.
* `monsterProblem_feasible`, `monsterProblem_attains_min`, `monsterProblem_bounded`,
  `monsterProblem_wellPosed`.
* `algLearnODE_init_feasible`, `IsFeasibleDataLyapCNSTR.to_init_feasibleMonster`,
  `IsFeasibleDataLyapPenalized.to_init_feasibleMonster`, `exists_algLearnODE_init_feasible`,
  `algLearnODE_FStep_attains_min`, `algLearnODE_uStep_attains_min`, `SilasStep`, `silasStep_def`,
  `silasStep_iff`, `exists_silasStep`, `algLearnODE_iterate_step_valid`,
  `exists_silasSequence_from_init`.

## Source correspondence

* `sections/02-methods.tex` (`\label{ss:overall-method}`):
  * Matrix parameterization and Jacobian identity: `matrixFieldPoly`, `basisJacobian`,
    `eval_lieDerivPoly_matrixFieldPoly`.
  * `\label{eq:monster}`: `monsterObj`, `IsFeasibleMonster`, `isCoercive_monsterObj`,
    `isClosed_setOf_isFeasibleMonster`.
  * `\label{th:monster-problem}`: `monsterProblem_feasible`, `monsterProblem_attains_min`,
    `monsterProblem_bounded`, `monsterProblem_wellPosed`.
  * `\label{alg:learn-ode}`: `algLearnODE_init_feasible`, `algLearnODE_FStep_attains_min`,
    `algLearnODE_uStep_attains_min`, `SilasStep`, `algLearnODE_iterate_step_valid`.

-/

@[expose] public section

open MvPolynomial Optimization.SumOfSquares
open scoped Gradient InnerProductSpace Matrix Topology

namespace Papers.arxiv_2604_26933

/-! ## 1. Matrix Polynomial Vector Fields and Basis Jacobian Identity -/

section MatrixVectorField

/-- Polynomial vector field `f i = basisPolyLin ζ (F i)` parameterized by a coefficient matrix
`F : Matrix (Fin n) (Fin r) ℝ` and a basis `ζ` of `restrictTotalDegree (Fin n) ℝ d_f`. -/
noncomputable def matrixFieldPoly {n r d_f : ℕ}
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f))
    (F : Matrix (Fin n) (Fin r) ℝ) : Fin n → MvPolynomial (Fin n) ℝ :=
  fun i ↦ basisPolyLin ζ (F i)

/-- Definitional formula for `matrixFieldPoly`. -/
theorem matrixFieldPoly_def {n r d_f : ℕ}
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f))
    (F : Matrix (Fin n) (Fin r) ℝ) :
    matrixFieldPoly ζ F = fun i ↦ basisPolyLin ζ (F i) := rfl

/-- Component formula for `matrixFieldPoly`. -/
theorem matrixFieldPoly_apply {n r d_f : ℕ}
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f))
    (F : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) :
    matrixFieldPoly ζ F i = basisPolyLin ζ (F i) := rfl

/-- Every coordinate of `matrixFieldPoly ζ F` has total degree at most `d_f`. -/
theorem matrixFieldPoly_totalDegree_le {n r d_f : ℕ}
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f))
    (F : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) :
    (matrixFieldPoly ζ F i).totalDegree ≤ d_f :=
  basisPolyLin_totalDegree_le ζ (F i)

/-- Pointwise evaluation formula for `matrixFieldPoly ζ F` as the matrix-vector product `F *ᵥ ζ(x)`.
-/
@[simp, grind =]
theorem eval_matrixFieldPoly {n r d_f : ℕ}
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f))
    (F : Matrix (Fin n) (Fin r) ℝ) (x : Fin n → ℝ) (i : Fin n) :
    eval x (matrixFieldPoly ζ F i) =
      (F *ᵥ fun k ↦ eval x (ζ k : MvPolynomial (Fin n) ℝ)) i := by
  rw [matrixFieldPoly_apply, eval_basisPolyLin, Matrix.mulVec]

/-- Euclidean-space vector field evaluation formula for `matrixFieldPoly ζ F`. -/
theorem polyVectorFieldEval_matrixFieldPoly {n r d_f : ℕ}
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f))
    (F : Matrix (Fin n) (Fin r) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    polyVectorFieldEval (matrixFieldPoly ζ F) x =
      WithLp.toLp 2 (F *ᵥ fun k ↦ eval (fun j ↦ x j) (ζ k : MvPolynomial (Fin n) ℝ)) := by
  ext i
  rw [polyVectorFieldEval_coord, eval_matrixFieldPoly]

/-- Jacobian matrix `∇φ(x) : Matrix (Fin p) (Fin n) ℝ` of a polynomial basis `φ` evaluated at
`x : Fin n → ℝ`, with `(j, i)`-entry `eval x (pderiv i (φ j))`. -/
noncomputable def basisJacobian {n p d_v : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (x : Fin n → ℝ) : Matrix (Fin p) (Fin n) ℝ :=
  Matrix.of fun j i ↦ eval x (pderiv i (φ j : MvPolynomial (Fin n) ℝ))

/-- Definitional formula for `basisJacobian`. -/
theorem basisJacobian_def {n p d_v : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (x : Fin n → ℝ) :
    basisJacobian φ x =
      Matrix.of fun j i ↦ eval x (pderiv i (φ j : MvPolynomial (Fin n) ℝ)) := rfl

/-- Entrywise evaluation formula for `basisJacobian`. -/
@[simp, grind =]
theorem basisJacobian_apply {n p d_v : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (x : Fin n → ℝ) (j : Fin p) (i : Fin n) :
    basisJacobian φ x j i = eval x (pderiv i (φ j : MvPolynomial (Fin n) ℝ)) := rfl

/-- Exact Jacobian–Lie derivative identity: evaluating `lieDerivPoly (matrixFieldPoly ζ F)
(basisPolyLin φ u)` at `x` equals `dotProduct (F *ᵥ ζ(x)) ((basisJacobian φ x)ᵀ *ᵥ u)`. -/
theorem eval_lieDerivPoly_matrixFieldPoly {n p r d_v d_f : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f))
    (F : Matrix (Fin n) (Fin r) ℝ) (u : Fin p → ℝ) (x : Fin n → ℝ) :
    eval x (lieDerivPoly (matrixFieldPoly ζ F) (basisPolyLin φ u)) =
      dotProduct (F *ᵥ fun k ↦ eval x (ζ k : MvPolynomial (Fin n) ℝ))
        ((basisJacobian φ x)ᵀ *ᵥ u) := by
  rw [eval_lieDerivPoly, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval_matrixFieldPoly, pderiv_basisPolyLin, map_sum, Matrix.mulVec, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  rw [map_mul, eval_C, Matrix.transpose_apply, basisJacobian_apply, mul_comm]

/-- Euclidean gradient–inner product form of the Jacobian–Lie derivative identity. -/
theorem inner_polyVectorFieldEval_matrixFieldPoly_gradient {n p r d_v d_f : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f))
    (F : Matrix (Fin n) (Fin r) ℝ) (u : Fin p → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪polyVectorFieldEval (matrixFieldPoly ζ F) x,
        ∇ (polyScalarEval (basisPolyLin φ u)) x⟫_ℝ =
      dotProduct (F *ᵥ fun k ↦ eval (fun j ↦ x j) (ζ k : MvPolynomial (Fin n) ℝ))
        ((basisJacobian φ (fun j ↦ x j))ᵀ *ᵥ u) := by
  rw [inner_polyVectorFieldEval_gradient_polyScalarEval, eval_lieDerivPoly_matrixFieldPoly]

end MatrixVectorField

/-! ## 2. Joint Nonconvex Optimization Problem -/

section MonsterProblemDef

/-- Objective function of the joint polynomial ODE and Lyapunov discovery optimization problem:
data-fit `ℓ²` residual root-sum-of-squares plus `ℓ¹`-regularized penalties on `c - 1`, `b`, `F`,
and `u`. -/
noncomputable def monsterObj {n p r m d_f : ℕ} (ε₁ ε₂ ε₃ ε₄ : ℝ)
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f))
    (xData yData : Fin m → Fin n → ℝ)
    (F : Matrix (Fin n) (Fin r) ℝ) (u : Fin p → ℝ) (b c : ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin m, ∑ l : Fin n,
    ((F *ᵥ fun k ↦ eval (xData i) (ζ k : MvPolynomial (Fin n) ℝ)) l - yData i l) ^ 2) +
    ε₁ * |c - 1| + ε₃ * |b| + ε₂ * (∑ i : Fin n, ∑ k : Fin r, |F i k|) +
    ε₄ * (∑ j : Fin p, |u j|)

/-- Definitional formula for `monsterObj`. -/
theorem monsterObj_def {n p r m d_f : ℕ} (ε₁ ε₂ ε₃ ε₄ : ℝ)
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f))
    (xData yData : Fin m → Fin n → ℝ)
    (F : Matrix (Fin n) (Fin r) ℝ) (u : Fin p → ℝ) (b c : ℝ) :
    monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData F u b c =
      Real.sqrt (∑ i : Fin m, ∑ l : Fin n,
        ((F *ᵥ fun k ↦ eval (xData i) (ζ k : MvPolynomial (Fin n) ℝ)) l - yData i l) ^ 2) +
        ε₁ * |c - 1| + ε₃ * |b| + ε₂ * (∑ i : Fin n, ∑ k : Fin r, |F i k|) +
        ε₄ * (∑ j : Fin p, |u j|) := rfl

/-- Identification of the data-residual term of `monsterObj` with the root-sum-of-squares of
Euclidean norms `‖WithLp.toLp 2 (F *ᵥ ζ(x_i)) - WithLp.toLp 2 (y_i)‖ ^ 2`. -/
theorem monsterObj_eq_euclidean_norm_sum {n p r m d_f : ℕ} (ε₁ ε₂ ε₃ ε₄ : ℝ)
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f))
    (xData yData : Fin m → Fin n → ℝ)
    (F : Matrix (Fin n) (Fin r) ℝ) (u : Fin p → ℝ) (b c : ℝ) :
    monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData F u b c =
      Real.sqrt (∑ i : Fin m,
        ‖WithLp.toLp 2 (F *ᵥ fun k ↦ eval (xData i) (ζ k : MvPolynomial (Fin n) ℝ)) -
          WithLp.toLp 2 (yData i)‖ ^ 2) +
        ε₁ * |c - 1| + ε₃ * |b| + ε₂ * (∑ i : Fin n, ∑ k : Fin r, |F i k|) +
        ε₄ * (∑ j : Fin p, |u j|) := by
  rw [monsterObj_def]
  refine congrArg (· + _) (congrArg (· + _) (congrArg (· + _) (congrArg (· + _)
    (congrArg Real.sqrt ?_))))
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

/-- Nonnegativity of `monsterObj` when `0 ≤ ε₁, ε₂, ε₃, ε₄`. -/
theorem monsterObj_nonneg {n p r m d_f : ℕ} {ε₁ ε₂ ε₃ ε₄ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hε₃ : 0 ≤ ε₃) (hε₄ : 0 ≤ ε₄)
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f))
    (xData yData : Fin m → Fin n → ℝ)
    (F : Matrix (Fin n) (Fin r) ℝ) (u : Fin p → ℝ) (b c : ℝ) :
    0 ≤ monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData F u b c := by
  rw [monsterObj_def]
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg hε₁ (abs_nonneg _))) (mul_nonneg hε₃ (abs_nonneg _)))
    (mul_nonneg hε₂ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
    (mul_nonneg hε₄ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

/-- Continuity of `monsterObj` on the product space
`Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ`. -/
theorem continuous_monsterObj {n p r m d_f : ℕ} (ε₁ ε₂ ε₃ ε₄ : ℝ)
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f))
    (xData yData : Fin m → Fin n → ℝ) :
    Continuous (fun z : Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ ↦
      monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  simp_rw [monsterObj_def]
  have hF : ∀ i l, Continuous fun z : Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ ↦ z.1 i l :=
    fun i l ↦ continuous_fst.matrix_elem i l
  have hu : ∀ j, Continuous fun z : Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ ↦ z.2.1 j :=
    fun j ↦ (continuous_apply j).comp (continuous_fst.comp continuous_snd)
  have hb : Continuous fun z : Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ ↦ z.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hc : Continuous fun z : Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ ↦ z.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hres : Continuous fun z : Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ ↦
      Real.sqrt (∑ i : Fin m, ∑ l : Fin n,
        ((z.1 *ᵥ fun k ↦ eval (xData i) (ζ k : MvPolynomial (Fin n) ℝ)) l - yData i l) ^ 2) := by
    refine Continuous.sqrt (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_finsetSum Finset.univ fun l _ ↦ ?_)
    have hmul : Continuous fun z : Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ ↦
        ∑ k : Fin r, z.1 l k * eval (xData i) (ζ k : MvPolynomial (Fin n) ℝ) :=
      continuous_finsetSum Finset.univ fun k _ ↦ (hF l k).mul continuous_const
    exact (hmul.sub continuous_const).pow 2
  have hcTerm : Continuous fun z : Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ ↦
      ε₁ * |z.2.2.2 - 1| :=
    continuous_const.mul ((hc.sub continuous_const).abs)
  have hbTerm : Continuous fun z : Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ ↦
      ε₃ * |z.2.2.1| :=
    continuous_const.mul hb.abs
  have hFTerm : Continuous fun z : Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ ↦
      ε₂ * (∑ i : Fin n, ∑ k : Fin r, |z.1 i k|) :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_finsetSum Finset.univ fun k _ ↦ (hF i k).abs)
  have huTerm : Continuous fun z : Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ ↦
      ε₄ * (∑ j : Fin p, |z.2.1 j|) :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦ (hu j).abs)
  exact (((hres.add hcTerm).add hbTerm).add hFTerm).add huTerm

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ x ∈ s, 0 ≤ f x) :
    ∑ x ∈ s, f x ^ 2 ≤ (∑ x ∈ s, f x) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hf hx) (hf x hx)

section CoercivityHelpers

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_le_sum_abs {n r : ℕ} (F : Matrix (Fin n) (Fin r) ℝ) :
    ‖F‖ ≤ ∑ i : Fin n, ∑ k : Fin r, |F i k| := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  refine Real.sqrt_le_iff.mpr
    ⟨Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  have h1 : (∑ i : Fin n, ∑ k : Fin r, ‖F i k‖ ^ (2 : ℝ)) =
      ∑ i : Fin n, ∑ k : Fin r, |F i k| ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.norm_eq_abs, Real.rpow_two]
  rw [h1, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact sum_sq_le_sq_sum Finset.univ fun _ _ ↦ abs_nonneg _

private lemma pi_norm_le_sum_abs {p : ℕ} (u : Fin p → ℝ) :
    ‖u‖ ≤ ∑ j : Fin p, |u j| := by
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mpr fun j ↦ ?_
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (u k)) (Finset.mem_univ j)

private lemma norm_prod_le_add {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (x : E × F) : ‖x‖ ≤ ‖x.1‖ + ‖x.2‖ :=
  max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

private lemma abs_sub_one_le (c : ℝ) : |c| - 1 ≤ |c - 1| := by
  have h := abs_add_le (c - 1) 1
  simp only [sub_add_cancel, abs_one] at h
  linarith

/-- Coercivity of `monsterObj` on the product space
`Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ` equipped with the Frobenius norm on matrices
when `0 < ε₁, ε₂, ε₃, ε₄`. -/
theorem isCoercive_monsterObj {n p r m d_f : ℕ} {ε₁ ε₂ ε₃ ε₄ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) (hε₄ : 0 < ε₄)
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f))
    (xData yData : Fin m → Fin n → ℝ) :
    ODE.IsCoercive (fun z : Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ ↦
      monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  let δ : ℝ := min (min ε₁ ε₂) (min ε₃ ε₄)
  have hδ : 0 < δ := lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄)
  have hδε₁ : δ ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδε₂ : δ ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδε₃ : δ ≤ ε₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hδε₄ : δ ≤ ε₄ := (min_le_right _ _).trans (min_le_right _ _)
  refine (ODE.isCoercive_norm.const_smul hδ).sub_const δ |>.of_le fun z ↦ ?_
  rcases z with ⟨F, u, b, c⟩
  have hnorm : ‖(F, u, b, c)‖ ≤ ‖F‖ + ‖u‖ + |b| + |c| := by
    calc ‖(F, (u, (b, c)))‖ ≤ ‖F‖ + ‖(u, (b, c))‖ := norm_prod_le_add (F, (u, (b, c)))
      _ ≤ ‖F‖ + (‖u‖ + ‖(b, c)‖) := by gcongr; exact norm_prod_le_add (u, (b, c))
      _ ≤ ‖F‖ + (‖u‖ + (‖b‖ + ‖c‖)) := by gcongr; exact norm_prod_le_add (b, c)
      _ = ‖F‖ + ‖u‖ + |b| + |c| := by rw [Real.norm_eq_abs, Real.norm_eq_abs]; ring
  have hF : δ * ‖F‖ ≤ ε₂ * ∑ i : Fin n, ∑ k : Fin r, |F i k| :=
    calc δ * ‖F‖ ≤ δ * ∑ i : Fin n, ∑ k : Fin r, |F i k| :=
          mul_le_mul_of_nonneg_left (frobenius_norm_le_sum_abs F) hδ.le
      _ ≤ ε₂ * ∑ i : Fin n, ∑ k : Fin r, |F i k| :=
          mul_le_mul_of_nonneg_right hδε₂
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hu : δ * ‖u‖ ≤ ε₄ * ∑ j : Fin p, |u j| :=
    calc δ * ‖u‖ ≤ δ * ∑ j : Fin p, |u j| :=
          mul_le_mul_of_nonneg_left (pi_norm_le_sum_abs u) hδ.le
      _ ≤ ε₄ * ∑ j : Fin p, |u j| :=
          mul_le_mul_of_nonneg_right hδε₄ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hb : δ * |b| ≤ ε₃ * |b| := mul_le_mul_of_nonneg_right hδε₃ (abs_nonneg b)
  have hc : δ * |c| - δ ≤ ε₁ * |c - 1| :=
    calc δ * |c| - δ = δ * (|c| - 1) := by ring
      _ ≤ δ * |c - 1| := mul_le_mul_of_nonneg_left (abs_sub_one_le c) hδ.le
      _ ≤ ε₁ * |c - 1| := mul_le_mul_of_nonneg_right hδε₁ (abs_nonneg _)
  have hlin : δ * ‖(F, u, b, c)‖ - δ ≤ δ * ‖F‖ + δ * ‖u‖ + δ * |b| + (δ * |c| - δ) := by
    have hm := mul_le_mul_of_nonneg_left hnorm hδ.le
    linarith
  have hsqrt : 0 ≤ Real.sqrt (∑ i : Fin m, ∑ l : Fin n,
      ((F *ᵥ fun k ↦ eval (xData i) (ζ k : MvPolynomial (Fin n) ℝ)) l - yData i l) ^ 2) :=
    Real.sqrt_nonneg _
  rw [monsterObj_def]
  linarith

end CoercivityHelpers

/-- Feasibility predicate for the joint polynomial ODE and Lyapunov discovery optimization problem:
bounded-degree SOS Lyapunov dissipation with weight `c` and decay rate `α`, bounded-degree SOS
coercivity lower bound above `‖Λ x + μ‖ ^ 2`, `0 ≤ c ≤ 1`, and `|b| ≤ β * c`. -/
def IsFeasibleMonster {n p r : ℕ} (d_v d_f : ℕ) (α β : ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f))
    (F : Matrix (Fin n) (Fin r) ℝ) (u : Fin p → ℝ) (b c : ℝ) : Prop :=
  IsBoundedDegreeSOS ((d_v + d_f - 1) / 2)
      (C b - C c * basisPolyLin φ u -
        C α * lieDerivPoly (matrixFieldPoly ζ F) (basisPolyLin φ u)) ∧
    IsBoundedDegreeSOS (d_v / 2) (basisPolyLin φ u - quadPenaltyPoly Λ μ) ∧
    (0 ≤ c ∧ c ≤ 1) ∧ |b| ≤ β * c

/-- Definitional formula for `IsFeasibleMonster`. -/
theorem isFeasibleMonster_def {n p r : ℕ} (d_v d_f : ℕ) (α β : ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f))
    (F : Matrix (Fin n) (Fin r) ℝ) (u : Fin p → ℝ) (b c : ℝ) :
    IsFeasibleMonster d_v d_f α β Λ μ φ ζ F u b c =
      (IsBoundedDegreeSOS ((d_v + d_f - 1) / 2)
          (C b - C c * basisPolyLin φ u -
            C α * lieDerivPoly (matrixFieldPoly ζ F) (basisPolyLin φ u)) ∧
        IsBoundedDegreeSOS (d_v / 2) (basisPolyLin φ u - quadPenaltyPoly Λ μ) ∧
        (0 ≤ c ∧ c ≤ 1) ∧ |b| ≤ β * c) := rfl

/-- Characterization of `IsFeasibleMonster`. -/
@[grind =]
theorem isFeasibleMonster_iff {n p r d_v d_f : ℕ} {α β : ℝ}
    {Λ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    {φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v)}
    {ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f)}
    {F : Matrix (Fin n) (Fin r) ℝ} {u : Fin p → ℝ} {b c : ℝ} :
    IsFeasibleMonster d_v d_f α β Λ μ φ ζ F u b c ↔
      IsBoundedDegreeSOS ((d_v + d_f - 1) / 2)
          (C b - C c * basisPolyLin φ u -
            C α * lieDerivPoly (matrixFieldPoly ζ F) (basisPolyLin φ u)) ∧
        IsBoundedDegreeSOS (d_v / 2) (basisPolyLin φ u - quadPenaltyPoly Λ μ) ∧
        (0 ≤ c ∧ c ≤ 1) ∧ |b| ≤ β * c := Iff.rfl

private lemma totalDegree_sub_le' {σ : Type*} {p q : MvPolynomial σ ℝ} :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  refine (totalDegree_add p (-q)).trans (max_le_max_left _ ?_)
  simpa only [neg_one_smul] using totalDegree_smul_le (-1 : ℝ) q

private lemma lieDerivPoly_matrixFieldPoly_eq_sum {n p r d_v d_f : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f))
    (F : Matrix (Fin n) (Fin r) ℝ) (u : Fin p → ℝ) :
    lieDerivPoly (matrixFieldPoly ζ F) (basisPolyLin φ u) =
      ∑ i : Fin n, ∑ k : Fin r, ∑ j : Fin p,
        C (F i k * u j) *
          ((ζ k : MvPolynomial (Fin n) ℝ) * pderiv i (φ j : MvPolynomial (Fin n) ℝ)) := by
  rw [lieDerivPoly_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [matrixFieldPoly_apply, basisPolyLin_def, pderiv_basisPolyLin, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul]
  ring

/-- Closedness of the feasible set `{z | IsFeasibleMonster ... z}` in
`Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ`. -/
theorem isClosed_setOf_isFeasibleMonster {n p r : ℕ} (d_v d_f : ℕ) (α β : ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f)) :
    IsClosed {z : Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ |
      IsFeasibleMonster d_v d_f α β Λ μ φ ζ z.1 z.2.1 z.2.2.1 z.2.2.2} := by
  let X := Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ
  have hF : ∀ i k, Continuous fun z : X ↦ z.1 i k :=
    fun i k ↦ continuous_fst.matrix_elem i k
  have hu : ∀ j, Continuous fun z : X ↦ z.2.1 j :=
    fun j ↦ (continuous_apply j).comp (continuous_fst.comp continuous_snd)
  have hb : Continuous fun z : X ↦ z.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hc : Continuous fun z : X ↦ z.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  let p₁ : X → MvPolynomial (Fin n) ℝ := fun z ↦
    C z.2.2.1 - C z.2.2.2 * basisPolyLin φ z.2.1 -
      C α * lieDerivPoly (matrixFieldPoly ζ z.1) (basisPolyLin φ z.2.1)
  let p₂ : X → MvPolynomial (Fin n) ℝ := fun z ↦
    basisPolyLin φ z.2.1 - quadPenaltyPoly Λ μ
  have hp₁_deg : ∀ z : X, (p₁ z).totalDegree ≤ max d_v (d_v + d_f - 1) := fun z ↦ by
    refine totalDegree_sub_le'.trans (max_le ?_ ?_)
    · refine totalDegree_sub_le'.trans (max_le (by simp) ?_)
      exact (totalDegree_mul _ _).trans (by
        rw [totalDegree_C, zero_add]
        exact (basisPolyLin_totalDegree_le φ z.2.1).trans (le_max_left _ _))
    · refine (totalDegree_mul _ _).trans (by
        rw [totalDegree_C, zero_add]
        exact (totalDegree_lieDerivPoly_le (basisPolyLin_totalDegree_le φ z.2.1)
          (matrixFieldPoly_totalDegree_le ζ z.1)).trans (le_max_right _ _))
  have hp₁_cont : ∀ γ : BoundedDegreeIndex (Fin n) (max d_v (d_v + d_f - 1)),
      Continuous fun z : X ↦ (p₁ z).coeff γ.1 := fun γ ↦ by
    have hcoeff : (fun z : X ↦ (p₁ z).coeff γ.1) = fun z : X ↦
        (if γ.1 = 0 then (1 : ℝ) else 0) * z.2.2.1 -
          z.2.2.2 * (∑ j : Fin p, z.2.1 j * (φ j : MvPolynomial (Fin n) ℝ).coeff γ.1) -
          α * ∑ i : Fin n, ∑ k : Fin r, ∑ j : Fin p, (z.1 i k * z.2.1 j) *
            ((ζ k : MvPolynomial (Fin n) ℝ) * pderiv i (φ j : MvPolynomial (Fin n) ℝ)).coeff
              γ.1 := by
      ext z
      dsimp [p₁]
      rw [lieDerivPoly_matrixFieldPoly_eq_sum, basisPolyLin_def]
      simp only [coeff_C, coeff_C_mul, coeff_sum]
      refine congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ rfl) rfl
      by_cases hγ : γ.1 = 0 <;> simp [hγ, eq_comm]
    rw [hcoeff]
    refine ((continuous_const.mul hb).sub ?_).sub ?_
    · exact hc.mul (continuous_finsetSum Finset.univ fun j _ ↦ (hu j).mul continuous_const)
    · exact continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_finsetSum Finset.univ fun k _ ↦
          continuous_finsetSum Finset.univ fun j _ ↦
            ((hF i k).mul (hu j)).mul continuous_const)
  have hp₂_deg : ∀ z : X, (p₂ z).totalDegree ≤ max d_v 2 := fun z ↦
    totalDegree_sub_le'.trans (max_le
      ((basisPolyLin_totalDegree_le φ z.2.1).trans (le_max_left _ _))
      ((quadPenaltyPoly_totalDegree_le Λ μ).trans (le_max_right _ _)))
  have hp₂_cont : ∀ γ : BoundedDegreeIndex (Fin n) (max d_v 2),
      Continuous fun z : X ↦ (p₂ z).coeff γ.1 := fun γ ↦ by
    have hcoeff : (fun z : X ↦ (p₂ z).coeff γ.1) = fun z : X ↦
        (∑ j : Fin p, z.2.1 j * (φ j : MvPolynomial (Fin n) ℝ).coeff γ.1) -
          (quadPenaltyPoly Λ μ).coeff γ.1 := by
      ext z
      dsimp [p₂]
      simp only [basisPolyLin_def, coeff_sum, coeff_C_mul]
    rw [hcoeff]
    exact (continuous_finsetSum Finset.univ fun j _ ↦
      (hu j).mul continuous_const).sub continuous_const
  have hc₁ : IsClosed {z : X | IsBoundedDegreeSOS ((d_v + d_f - 1) / 2) (p₁ z)} :=
    isClosed_setOf_isBoundedDegreeSOS_of_continuous_coeff _ _ hp₁_deg hp₁_cont
  have hc₂ : IsClosed {z : X | IsBoundedDegreeSOS (d_v / 2) (p₂ z)} :=
    isClosed_setOf_isBoundedDegreeSOS_of_continuous_coeff _ _ hp₂_deg hp₂_cont
  have hc₃ : IsClosed {z : X | 0 ≤ z.2.2.2 ∧ z.2.2.2 ≤ 1} :=
    (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  have hc₄ : IsClosed {z : X | |z.2.2.1| ≤ β * z.2.2.2} :=
    isClosed_le hb.abs (continuous_const.mul hc)
  have heq : {z : X | IsFeasibleMonster d_v d_f α β Λ μ φ ζ z.1 z.2.1 z.2.2.1 z.2.2.2} =
      {z : X | IsBoundedDegreeSOS ((d_v + d_f - 1) / 2) (p₁ z)} ∩
        ({z : X | IsBoundedDegreeSOS (d_v / 2) (p₂ z)} ∩
          ({z : X | 0 ≤ z.2.2.2 ∧ z.2.2.2 ≤ 1} ∩ {z : X | |z.2.2.1| ≤ β * z.2.2.2})) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, isFeasibleMonster_iff, p₁, p₂]
  rw [heq]
  exact hc₁.inter (hc₂.inter (hc₃.inter hc₄))

end MonsterProblemDef

/-! ## 3. Well-Posedness and Boundedness -/

section WellPosedness

private lemma exists_isMinOn_of_isClosed_of_isCoercive {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {f : E → ℝ} {S : Set E} (hf_cont : Continuous f)
    (hf_coerc : ODE.IsCoercive f) (hS_closed : IsClosed S) (hS_ne : S.Nonempty) :
    ∃ z ∈ S, IsMinOn f S z := by
  obtain ⟨z₀, hz₀⟩ := hS_ne
  have hlim : Filter.Tendsto f (Filter.cocompact E) Filter.atTop := by
    rwa [← Metric.cobounded_eq_cocompact]
  exact hf_cont.continuousOn.exists_isMinOn' hS_closed hz₀
    ((hlim.eventually (Filter.eventually_ge_atTop (f z₀))).filter_mono inf_le_left)

/-- Feasibility witness for the joint optimization problem: when `2 ≤ d_v`, choosing
`u₀ j := φ.repr ⟨quadPenaltyPoly Λ μ, _⟩ j` yields a feasible point `(0, u₀, 0, 0)` with
`basisPolyLin φ u₀ = quadPenaltyPoly Λ μ`. -/
theorem monsterProblem_feasible {n p r d_v d_f : ℕ} (hdv : 2 ≤ d_v) (α β : ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f)) :
    let hmem : quadPenaltyPoly Λ μ ∈ restrictTotalDegree (Fin n) ℝ d_v :=
      (mem_restrictTotalDegree _ _ _).mpr ((quadPenaltyPoly_totalDegree_le Λ μ).trans hdv)
    let u₀ : Fin p → ℝ := fun j ↦ φ.repr ⟨quadPenaltyPoly Λ μ, hmem⟩ j
    IsFeasibleMonster d_v d_f α β Λ μ φ ζ 0 u₀ 0 0 ∧
      basisPolyLin φ u₀ = quadPenaltyPoly Λ μ := by
  intro hmem u₀
  have hu₀ : basisPolyLin φ u₀ = quadPenaltyPoly Λ μ := basisPolyLin_repr_eq_self φ hmem
  have hF0 : matrixFieldPoly ζ 0 = 0 := by
    ext1 i
    rw [matrixFieldPoly_apply, show (0 : Matrix (Fin n) (Fin r) ℝ) i = 0 from funext fun _ ↦ rfl,
      map_zero]
    rfl
  refine ⟨⟨?_, ?_, ⟨le_rfl, zero_le_one⟩, by simp⟩, hu₀⟩
  · have hzero : C (0 : ℝ) - C (0 : ℝ) * basisPolyLin φ u₀ -
        C α * lieDerivPoly (matrixFieldPoly ζ 0) (basisPolyLin φ u₀) = 0 := by
      rw [hF0]
      simp [lieDerivPoly_def]
    rw [hzero]
    exact isBoundedDegreeSOS_zero _
  · rw [hu₀, sub_self]
    exact isBoundedDegreeSOS_zero _

/-- Attainment of a global minimum for the joint optimization problem whenever `2 ≤ d_v` and
`0 < ε₁, ε₂, ε₃, ε₄`. -/
theorem monsterProblem_attains_min {n p r m d_v d_f : ℕ} (hdv : 2 ≤ d_v)
    {ε₁ ε₂ ε₃ ε₄ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) (hε₄ : 0 < ε₄)
    (α β : ℝ) (Λ : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f))
    (xData yData : Fin m → Fin n → ℝ) :
    ∃ (F_opt : Matrix (Fin n) (Fin r) ℝ) (u_opt : Fin p → ℝ) (b_opt c_opt : ℝ),
      IsFeasibleMonster d_v d_f α β Λ μ φ ζ F_opt u_opt b_opt c_opt ∧
      IsMinOn
        (fun z : Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ ↦
          monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData z.1 z.2.1 z.2.2.1 z.2.2.2)
        {z | IsFeasibleMonster d_v d_f α β Λ μ φ ζ z.1 z.2.1 z.2.2.1 z.2.2.2}
        (F_opt, u_opt, b_opt, c_opt) := by
  open scoped Matrix.Norms.Frobenius in
  let S : Set (Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ) :=
    {z | IsFeasibleMonster d_v d_f α β Λ μ φ ζ z.1 z.2.1 z.2.2.1 z.2.2.2}
  obtain ⟨hfeas0, _⟩ := monsterProblem_feasible hdv α β Λ μ φ ζ
  have hS_ne : S.Nonempty := ⟨⟨0, _, 0, 0⟩, hfeas0⟩
  have hS_closed : IsClosed S := isClosed_setOf_isFeasibleMonster d_v d_f α β Λ μ φ ζ
  have hcont := continuous_monsterObj (p := p) (m := m) ε₁ ε₂ ε₃ ε₄ ζ xData yData
  have hcoerc := isCoercive_monsterObj (p := p) hε₁ hε₂ hε₃ hε₄ ζ xData yData
  obtain ⟨⟨F_opt, u_opt, b_opt, c_opt⟩, hmem, hmin⟩ :=
    exists_isMinOn_of_isClosed_of_isCoercive hcont hcoerc hS_closed hS_ne
  exact ⟨F_opt, u_opt, b_opt, c_opt, hmem, hmin⟩

/-- Boundedness and absorbing-set certification for every feasible tuple `(F, u, b, c)` of the
joint optimization problem under invertible `Λ` and `0 < α`:
* `v := polyScalarEval (basisPolyLin φ u)` is norm-coercive;
* every initial condition `x₀ : EuclideanSpace ℝ (Fin n)` admits a unique global forward ODE
  solution `x` of `f := polyVectorFieldEval (matrixFieldPoly ζ F)`, trapped in a compact sublevel
  of `v` and uniformly bounded in forward time;
* if `c = 0`, then `b = 0` and nonpositive Lyapunov dissipation `0 ≤ -⟪f z, ∇ v z⟫_ℝ` confines
  every trajectory inside `{z | v z ≤ v x₀}`;
* if `0 < c`, then `{z | v z ≤ b / c}` is a compact absorbing set `ODE.IsAbsorbingSet` with
  exponential Grönwall decay toward `b / c` and compact trapping sublevel
  `{z | v z ≤ max (v x₀) (b / c)}`. -/
theorem monsterProblem_bounded {n p r d_v d_f : ℕ} {α β : ℝ}
    {Λ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    {φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v)}
    {ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f)}
    {F : Matrix (Fin n) (Fin r) ℝ} {u : Fin p → ℝ} {b c : ℝ}
    (hΛ : IsUnit Λ) (hα : 0 < α)
    (hfeas : IsFeasibleMonster d_v d_f α β Λ μ φ ζ F u b c) :
    let f := polyVectorFieldEval (matrixFieldPoly ζ F)
    let v := polyScalarEval (basisPolyLin φ u)
    ODE.IsCoercive v ∧
    (∀ x₀ : EuclideanSpace ℝ (Fin n),
      ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
        ODE.IsGlobalForwardODESol f Set.univ x₀ x ∧
        (∀ t ≥ (0 : ℝ), v (x t) ≤ max (v x₀) (if c = 0 then v x₀ else b / c)) ∧
        IsCompact {z : EuclideanSpace ℝ (Fin n) |
          v z ≤ max (v x₀) (if c = 0 then v x₀ else b / c)} ∧
        Bornology.IsBounded (Set.range (fun t : {t : ℝ // 0 ≤ t} ↦ x t)) ∧
        ∀ y : ℝ → EuclideanSpace ℝ (Fin n),
          ODE.IsGlobalForwardODESol f Set.univ x₀ y → Set.EqOn y x (Set.Ici 0)) ∧
    (c = 0 → b = 0 ∧ (∀ z : EuclideanSpace ℝ (Fin n), 0 ≤ -⟪f z, ∇ v z⟫_ℝ) ∧
      ∀ x₀ : EuclideanSpace ℝ (Fin n),
        IsCompact {z : EuclideanSpace ℝ (Fin n) | v z ≤ v x₀} ∧
        ∀ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f Set.univ x₀ x →
          ∀ t ≥ (0 : ℝ), v (x t) ≤ v x₀) ∧
    (0 < c → ODE.IsAbsorbingSet f {z : EuclideanSpace ℝ (Fin n) | v z ≤ b / c} ∧
      ∀ x₀ : EuclideanSpace ℝ (Fin n),
        IsCompact {z : EuclideanSpace ℝ (Fin n) | v z ≤ max (v x₀) (b / c)} ∧
        ∀ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f Set.univ x₀ x →
          (∀ t ≥ (0 : ℝ), v (x t) ≤ b / c + (v x₀ - b / c) * Real.exp (-c * t / α)) ∧
          (∀ t ≥ (0 : ℝ), v (x t) ≤ max (v x₀) (b / c))) := by
  intro f v
  have hv_c1 : ContDiff ℝ 1 (v : EuclideanSpace ℝ (Fin n) → ℝ) :=
    (contDiff_polyScalarEval (basisPolyLin φ u)).of_le le_top
  have hf_c1 : ContDiff ℝ 1 f :=
    (contDiff_polyVectorFieldEval (matrixFieldPoly ζ F)).of_le le_top
  have hf_lip : LocallyLipschitzOn Set.univ f :=
    locallyLipschitzOn_polyVectorFieldEval (matrixFieldPoly ζ F)
  have hv_coerc : ODE.IsCoercive v := by
    refine isCoercive_polyScalarEval_of_quadPenaltyPoly_le (μ := μ) hΛ fun x ↦ ?_
    have hx := hfeas.2.1.eval_nonneg x
    rw [map_sub] at hx
    linarith
  have hdiss_raw : ∀ z : EuclideanSpace ℝ (Fin n),
      0 ≤ b - c * v z - α * ⟪f z, ∇ v z⟫_ℝ := fun z ↦ by
    have hz := hfeas.1.eval_nonneg (fun j ↦ z j)
    rw [map_sub, map_sub, eval_C, map_mul, eval_C, map_mul, eval_C,
      ← inner_polyVectorFieldEval_gradient_polyScalarEval, ← polyScalarEval_apply] at hz
    exact hz
  have hzero : c = 0 → b = 0 ∧ (∀ z : EuclideanSpace ℝ (Fin n), 0 ≤ -⟪f z, ∇ v z⟫_ℝ) ∧
      ∀ x₀ : EuclideanSpace ℝ (Fin n),
        IsCompact {z : EuclideanSpace ℝ (Fin n) | v z ≤ v x₀} ∧
        ∀ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f Set.univ x₀ x →
          ∀ t ≥ (0 : ℝ), v (x t) ≤ v x₀ := by
    intro hc0
    have hb0 : b = 0 := by
      have hle := hfeas.2.2.2
      rw [hc0, mul_zero] at hle
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg b))
    have hdiss0 : ∀ z : EuclideanSpace ℝ (Fin n), 0 ≤ -⟪f z, ∇ v z⟫_ℝ := fun z ↦ by
      have hz := hdiss_raw z
      rw [hc0, hb0] at hz
      have hmul : 0 ≤ α * (-⟪f z, ∇ v z⟫_ℝ) := by linarith
      exact (mul_nonneg_iff_right_nonneg_of_pos hα).mp hmul
    refine ⟨hb0, hdiss0, fun x₀ ↦ ⟨hv_coerc.isCompact_sublevel hv_c1.continuous (v x₀),
      fun x hx ↦ (uniformlyBounded_of_lyapunov_dissipative hv_c1 hv_coerc hdiss0 hx).1⟩⟩
  have hpos : 0 < c → ODE.IsAbsorbingSet f {z : EuclideanSpace ℝ (Fin n) | v z ≤ b / c} ∧
      ∀ x₀ : EuclideanSpace ℝ (Fin n),
        IsCompact {z : EuclideanSpace ℝ (Fin n) | v z ≤ max (v x₀) (b / c)} ∧
        ∀ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f Set.univ x₀ x →
          (∀ t ≥ (0 : ℝ), v (x t) ≤ b / c + (v x₀ - b / c) * Real.exp (-c * t / α)) ∧
          (∀ t ≥ (0 : ℝ), v (x t) ≤ max (v x₀) (b / c)) := by
    intro hc_pos
    have hαc : 0 < α / c := div_pos hα hc_pos
    have hdiss_pos : ∀ z : EuclideanSpace ℝ (Fin n),
        0 ≤ (b / c) - v z - (α / c) * ⟪f z, ∇ v z⟫_ℝ := fun z ↦ by
      have hz := hdiss_raw z
      have heq : (b / c) - v z - (α / c) * ⟪f z, ∇ v z⟫_ℝ =
          (b - c * v z - α * ⟪f z, ∇ v z⟫_ℝ) / c := by
        field_simp [hc_pos.ne']
      rw [heq]
      exact div_nonneg hz hc_pos.le
    have hAbs := isAbsorbingSet_sublevel_of_contDiff_lyapunov_euclidean hf_c1 hv_c1 hv_coerc hαc
      hdiss_pos
    refine ⟨hAbs, fun x₀ ↦ ⟨hv_coerc.isCompact_sublevel hv_c1.continuous _,
      fun x hx ↦ ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩⟩⟩
    · have hdec := (sublevel_absorbing_trajectories_of_lyapunov hv_c1 hv_coerc hαc
        hdiss_pos).2.2 x₀ x hx |>.1 t ht
      have hexp : -t / (α / c) = -c * t / α := by
        field_simp [hc_pos.ne', hα.ne']
      rwa [hexp] at hdec
    · have hdec := (sublevel_absorbing_trajectories_of_lyapunov hv_c1 hv_coerc hαc
        hdiss_pos).2.2 x₀ x hx |>.1 t ht
      have hexp_le : Real.exp (-t / (α / c)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hαc.le)
      have hexp_nn : 0 ≤ Real.exp (-t / (α / c)) := (Real.exp_pos _).le
      rcases le_total (v x₀) (b / c) with hle | hge
      · have hnp : (v x₀ - b / c) * Real.exp (-t / (α / c)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hexp_nn
        linarith [le_max_right (v x₀) (b / c)]
      · have hmul : (v x₀ - b / c) * Real.exp (-t / (α / c)) ≤ v x₀ - b / c := by
          nlinarith [sub_nonneg.mpr hge]
        linarith [le_max_left (v x₀) (b / c)]
  have htraj : ∀ x₀ : EuclideanSpace ℝ (Fin n),
      ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
        ODE.IsGlobalForwardODESol f Set.univ x₀ x ∧
        (∀ t ≥ (0 : ℝ), v (x t) ≤ max (v x₀) (if c = 0 then v x₀ else b / c)) ∧
        IsCompact {z : EuclideanSpace ℝ (Fin n) |
          v z ≤ max (v x₀) (if c = 0 then v x₀ else b / c)} ∧
        Bornology.IsBounded (Set.range (fun t : {t : ℝ // 0 ≤ t} ↦ x t)) ∧
        ∀ y : ℝ → EuclideanSpace ℝ (Fin n),
          ODE.IsGlobalForwardODESol f Set.univ x₀ y → Set.EqOn y x (Set.Ici 0) := by
    intro x₀
    rcases eq_or_lt_of_le hfeas.2.2.1.1 with rfl | hc_pos
    · obtain ⟨_, hdiss0, hsub0⟩ := hzero rfl
      obtain ⟨x, hxSol, hle, hbdd, huniq⟩ :=
        existsUnique_bounded_globalForwardODESol_of_contDiff_lyapunov_dissipative
          hf_c1 hv_c1 hv_coerc hdiss0 x₀
      refine ⟨x, hxSol, fun t ht ↦ ?_, ?_, hbdd, huniq⟩
      · simpa only [↓reduceIte, max_self] using hle t ht
      · simpa only [↓reduceIte, max_self] using (hsub0 x₀).1
    · have hc_ne : c ≠ 0 := hc_pos.ne'
      have hαc : 0 < α / c := div_pos hα hc_pos
      have hdiss_pos : ∀ z : EuclideanSpace ℝ (Fin n),
          0 ≤ (b / c) - v z - (α / c) * ⟪f z, ∇ v z⟫_ℝ := fun z ↦ by
        have hz := hdiss_raw z
        have heq : (b / c) - v z - (α / c) * ⟪f z, ∇ v z⟫_ℝ =
            (b - c * v z - α * ⟪f z, ∇ v z⟫_ℝ) / c := by
          field_simp [hc_ne]
        rw [heq]
        exact div_nonneg hz hc_pos.le
      obtain ⟨x, hxSol, _, hmax, huniq⟩ :=
        ODE.existsUnique_globalForwardODESol_of_coercive_exp_dissipative hf_lip hv_coerc
          (fun z ↦ (hv_c1.differentiable_one z).hasFDerivAt) hαc hdiss_pos x₀
      have hbdd : Bornology.IsBounded (Set.range (fun t : {t : ℝ // 0 ≤ t} ↦ x t)) :=
        ODE.isBounded_range_of_lyapunov_sublevel hv_coerc hmax
      refine ⟨x, hxSol, fun t ht ↦ ?_, ?_, hbdd, huniq⟩
      · simpa only [hc_ne, ↓reduceIte] using hmax t ht
      · simpa only [hc_ne, ↓reduceIte] using
          hv_coerc.isCompact_sublevel hv_c1.continuous (max (v x₀) (b / c))
  exact ⟨hv_coerc, htraj, hzero, hpos⟩

/-- Combined well-posedness and boundedness theorem for the joint optimization problem:
(a) whenever `2 ≤ d_v` and `0 < ε₁, ε₂, ε₃, ε₄`, the problem is feasible and attains a global
minimum `(F_opt, u_opt, b_opt, c_opt)`;
(b) whenever `Λ` is invertible and `0 < α`, every admissible tuple `(F, u, b, c)` generates a
well-posed polynomial ODE `polyVectorFieldEval (matrixFieldPoly ζ F)` whose trajectories are
uniformly bounded in forward time, with nonpositive Lyapunov dissipation when `c = 0` and compact
absorbing sublevel `{z | polyScalarEval (basisPolyLin φ u) z ≤ b / c}` when `0 < c`. -/
theorem monsterProblem_wellPosed {n p r m d_v d_f : ℕ} (hdv : 2 ≤ d_v)
    {α : ℝ} (hα : 0 < α) (β : ℝ) {ε₁ ε₂ ε₃ ε₄ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) (hε₄ : 0 < ε₄)
    {Λ : Matrix (Fin n) (Fin n) ℝ} (hΛ : IsUnit Λ) (μ : Fin n → ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f))
    (xData yData : Fin m → Fin n → ℝ) :
    (∃ (F_opt : Matrix (Fin n) (Fin r) ℝ) (u_opt : Fin p → ℝ) (b_opt c_opt : ℝ),
      IsFeasibleMonster d_v d_f α β Λ μ φ ζ F_opt u_opt b_opt c_opt ∧
      IsMinOn
        (fun z : Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ ↦
          monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData z.1 z.2.1 z.2.2.1 z.2.2.2)
        {z | IsFeasibleMonster d_v d_f α β Λ μ φ ζ z.1 z.2.1 z.2.2.1 z.2.2.2}
        (F_opt, u_opt, b_opt, c_opt)) ∧
    (∀ (F : Matrix (Fin n) (Fin r) ℝ) (u : Fin p → ℝ) (b c : ℝ),
      IsFeasibleMonster d_v d_f α β Λ μ φ ζ F u b c →
        let f := polyVectorFieldEval (matrixFieldPoly ζ F)
        let v := polyScalarEval (basisPolyLin φ u)
        (∀ x₀ : EuclideanSpace ℝ (Fin n),
          ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
            ODE.IsGlobalForwardODESol f Set.univ x₀ x ∧
            Bornology.IsBounded (Set.range (fun t : {t : ℝ // 0 ≤ t} ↦ x t)) ∧
            ∀ y : ℝ → EuclideanSpace ℝ (Fin n),
              ODE.IsGlobalForwardODESol f Set.univ x₀ y → Set.EqOn y x (Set.Ici 0)) ∧
        (c = 0 → b = 0 ∧ ∀ z : EuclideanSpace ℝ (Fin n), 0 ≤ -⟪f z, ∇ v z⟫_ℝ) ∧
        (0 < c → ODE.IsAbsorbingSet f {z : EuclideanSpace ℝ (Fin n) | v z ≤ b / c})) := by
  refine ⟨monsterProblem_attains_min hdv hε₁ hε₂ hε₃ hε₄ α β Λ μ φ ζ xData yData,
    fun F u b c hfeas ↦ ?_⟩
  obtain ⟨_, htraj, hzero, hpos⟩ := monsterProblem_bounded hΛ hα hfeas
  refine ⟨fun x₀ ↦ ?_, fun hc0 ↦ ⟨(hzero hc0).1, (hzero hc0).2.1⟩, fun hcp ↦ (hpos hcp).1⟩
  obtain ⟨x, hxSol, _, _, hbdd, huniq⟩ := htraj x₀
  exact ⟨x, hxSol, hbdd, huniq⟩

end WellPosedness

/-! ## 4. Block-Coordinate SILAS Algorithm Guarantees -/

section BlockCoordinateAlgorithm

/-- Any Lyapunov coefficient vector `u` satisfying the SOS coercivity condition
`IsBoundedDegreeSOS (d_v / 2) (basisPolyLin φ u - quadPenaltyPoly Λ μ)` yields a feasible
initial iterate `(0, u, 0, 0)` for the joint optimization problem. -/
theorem algLearnODE_init_feasible {n p r d_v d_f : ℕ} (α β : ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f))
    {u : Fin p → ℝ}
    (hu : IsBoundedDegreeSOS (d_v / 2) (basisPolyLin φ u - quadPenaltyPoly Λ μ)) :
    IsFeasibleMonster d_v d_f α β Λ μ φ ζ 0 u 0 0 := by
  have hF0 : matrixFieldPoly ζ 0 = 0 := by
    ext1 i
    rw [matrixFieldPoly_apply, show (0 : Matrix (Fin n) (Fin r) ℝ) i = 0 from funext fun _ ↦ rfl,
      map_zero]
    rfl
  refine ⟨?_, hu, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hzero : C (0 : ℝ) - C (0 : ℝ) * basisPolyLin φ u -
      C α * lieDerivPoly (matrixFieldPoly ζ 0) (basisPolyLin φ u) = 0 := by
    rw [hF0]
    simp [lieDerivPoly_def]
  rw [hzero]
  exact isBoundedDegreeSOS_zero _

/-- Every feasible solution `(u, b)` of the constrained data-driven Lyapunov SOS problem initializes
a feasible point `(0, u, 0, 0)` of the joint optimization problem. -/
theorem IsFeasibleDataLyapCNSTR.to_init_feasibleMonster {n p q r d_v d_f : ℕ} {α₀ : ℝ}
    (α β : ℝ) {Λ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    {φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v)}
    {ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1))}
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f))
    {G : Matrix (Fin p) (Fin q) ℝ} {u : Fin p → ℝ} {b : ℝ}
    (hfeas : IsFeasibleDataLyapCNSTR d_v d_f α₀ Λ μ φ ϑ G u b) :
    IsFeasibleMonster d_v d_f α β Λ μ φ ζ 0 u 0 0 :=
  algLearnODE_init_feasible α β Λ μ φ ζ hfeas.1

/-- Every feasible triple `(u, σ)` of the penalized data-driven Lyapunov SOS problem initializes a
feasible point `(0, u, 0, 0)` of the joint optimization problem. -/
theorem IsFeasibleDataLyapPenalized.to_init_feasibleMonster {n p r d_v d_f : ℕ}
    (α β : ℝ) {Λ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    {φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v)}
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f))
    {u : Fin p → ℝ} {σ : restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)}
    (hfeas : IsFeasibleDataLyapPenalized d_v d_f Λ μ φ u σ) :
    IsFeasibleMonster d_v d_f α β Λ μ φ ζ 0 u 0 0 :=
  algLearnODE_init_feasible α β Λ μ φ ζ hfeas.1

/-- Existence of a valid initialization `(0, u₀, 0, 0)` for `algLearnODE` via the penalized
data-driven Lyapunov problem whenever `2 ≤ d_v`. -/
theorem exists_algLearnODE_init_feasible {n p r d_v : ℕ} (d_f : ℕ) (hdv : 2 ≤ d_v)
    (α β : ℝ) (Λ : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f)) :
    ∃ (u₀ : Fin p → ℝ) (σ : restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)),
      IsFeasibleDataLyapPenalized d_v d_f Λ μ φ u₀ σ ∧
      IsFeasibleMonster d_v d_f α β Λ μ φ ζ 0 u₀ 0 0 := by
  obtain ⟨u₀, σ, hpen, _, _⟩ := exists_feasible_dataLyapPenalized d_f hdv Λ μ φ
  exact ⟨u₀, σ, hpen, hpen.to_init_feasibleMonster α β ζ⟩

section SubproblemHelpers

open scoped Matrix.Norms.Frobenius

private lemma isCoercive_monsterObj_FStep {n p r m d_f : ℕ}
    {ε₁ ε₂ ε₃ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) (ε₄ : ℝ)
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f))
    (xData yData : Fin m → Fin n → ℝ) (u : Fin p → ℝ) :
    ODE.IsCoercive (fun w : Matrix (Fin n) (Fin r) ℝ × ℝ × ℝ ↦
      monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData w.1 u w.2.1 w.2.2) := by
  let δ : ℝ := min ε₁ (min ε₂ ε₃)
  have hδ : 0 < δ := lt_min hε₁ (lt_min hε₂ hε₃)
  have hδε₁ : δ ≤ ε₁ := min_le_left _ _
  have hδε₂ : δ ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hδε₃ : δ ≤ ε₃ := (min_le_right _ _).trans (min_le_right _ _)
  let C₀ : ℝ := ε₄ * ∑ j : Fin p, |u j| - δ
  refine ((ODE.isCoercive_norm.const_smul hδ).add_const C₀).of_le fun w ↦ ?_
  rcases w with ⟨F, b, c⟩
  have hnorm : ‖(F, b, c)‖ ≤ ‖F‖ + |b| + |c| := by
    calc ‖(F, (b, c))‖ ≤ ‖F‖ + ‖(b, c)‖ := norm_prod_le_add (F, (b, c))
      _ ≤ ‖F‖ + (‖b‖ + ‖c‖) := by gcongr; exact norm_prod_le_add (b, c)
      _ = ‖F‖ + |b| + |c| := by rw [Real.norm_eq_abs, Real.norm_eq_abs]; ring
  have hF : δ * ‖F‖ ≤ ε₂ * ∑ i : Fin n, ∑ k : Fin r, |F i k| :=
    calc δ * ‖F‖ ≤ δ * ∑ i : Fin n, ∑ k : Fin r, |F i k| :=
          mul_le_mul_of_nonneg_left (frobenius_norm_le_sum_abs F) hδ.le
      _ ≤ ε₂ * ∑ i : Fin n, ∑ k : Fin r, |F i k| :=
          mul_le_mul_of_nonneg_right hδε₂
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hb : δ * |b| ≤ ε₃ * |b| := mul_le_mul_of_nonneg_right hδε₃ (abs_nonneg b)
  have hc : δ * |c| - δ ≤ ε₁ * |c - 1| :=
    calc δ * |c| - δ = δ * (|c| - 1) := by ring
      _ ≤ δ * |c - 1| := mul_le_mul_of_nonneg_left (abs_sub_one_le c) hδ.le
      _ ≤ ε₁ * |c - 1| := mul_le_mul_of_nonneg_right hδε₁ (abs_nonneg _)
  have hlin : δ * ‖(F, b, c)‖ + C₀ ≤
      δ * ‖F‖ + δ * |b| + (δ * |c| - δ) + ε₄ * ∑ j : Fin p, |u j| := by
    have hm : δ * max ‖F‖ (max |b| |c|) ≤ δ * (‖F‖ + |b| + |c|) :=
      mul_le_mul_of_nonneg_left hnorm hδ.le
    dsimp [C₀]
    linarith
  have hsqrt : 0 ≤ Real.sqrt (∑ i : Fin m, ∑ l : Fin n,
      ((F *ᵥ fun k ↦ eval (xData i) (ζ k : MvPolynomial (Fin n) ℝ)) l - yData i l) ^ 2) :=
    Real.sqrt_nonneg _
  change δ * ‖(F, b, c)‖ + C₀ ≤ monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData F u b c
  rw [monsterObj_def]
  linarith

private lemma isCoercive_monsterObj_uStep {n p r m d_f : ℕ}
    (ε₁ ε₂ : ℝ) {ε₃ ε₄ : ℝ} (hε₃ : 0 < ε₃) (hε₄ : 0 < ε₄)
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f))
    (xData yData : Fin m → Fin n → ℝ)
    (F : Matrix (Fin n) (Fin r) ℝ) (c : ℝ) :
    ODE.IsCoercive (fun w : (Fin p → ℝ) × ℝ ↦
      monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData F w.1 w.2 c) := by
  let δ : ℝ := min ε₃ ε₄
  have hδ : 0 < δ := lt_min hε₃ hε₄
  have hδε₃ : δ ≤ ε₃ := min_le_left _ _
  have hδε₄ : δ ≤ ε₄ := min_le_right _ _
  let C₀ : ℝ :=
    Real.sqrt (∑ i : Fin m, ∑ l : Fin n,
      ((F *ᵥ fun k ↦ eval (xData i) (ζ k : MvPolynomial (Fin n) ℝ)) l - yData i l) ^ 2) +
      ε₁ * |c - 1| + ε₂ * (∑ i : Fin n, ∑ k : Fin r, |F i k|)
  refine ((ODE.isCoercive_norm.const_smul hδ).add_const C₀).of_le fun w ↦ ?_
  rcases w with ⟨u, b⟩
  have hnorm : max ‖u‖ |b| ≤ ‖u‖ + |b| :=
    max_le (le_add_of_nonneg_right (abs_nonneg b)) (le_add_of_nonneg_left (norm_nonneg u))
  have hu : δ * ‖u‖ ≤ ε₄ * ∑ j : Fin p, |u j| :=
    calc δ * ‖u‖ ≤ δ * ∑ j : Fin p, |u j| :=
          mul_le_mul_of_nonneg_left (pi_norm_le_sum_abs u) hδ.le
      _ ≤ ε₄ * ∑ j : Fin p, |u j| :=
          mul_le_mul_of_nonneg_right hδε₄ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hb : δ * |b| ≤ ε₃ * |b| := mul_le_mul_of_nonneg_right hδε₃ (abs_nonneg b)
  have hlin : δ * max ‖u‖ |b| + C₀ ≤ C₀ + δ * |b| + δ * ‖u‖ := by
    have hm := mul_le_mul_of_nonneg_left hnorm hδ.le
    linarith
  change δ * max ‖u‖ |b| + C₀ ≤ monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData F u b c
  rw [monsterObj_def]
  dsimp [C₀]
  linarith

end SubproblemHelpers

/-- Well-posedness of the `F`-subproblem in the block-coordinate algorithm: for any fixed `u`
satisfying the SOS coercivity constraint and `0 < ε₁, ε₂, ε₃`, minimizing over `(F, b, c)` is
feasible and attains a global minimum `(F', b', c')`, which improves or preserves `monsterObj`
relative to every feasible `(F, u, b, c)`. -/
theorem algLearnODE_FStep_attains_min {n p r m d_v d_f : ℕ}
    {ε₁ ε₂ ε₃ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) (ε₄ : ℝ)
    (α β : ℝ) (Λ : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f))
    (xData yData : Fin m → Fin n → ℝ) {u : Fin p → ℝ}
    (hu : IsBoundedDegreeSOS (d_v / 2) (basisPolyLin φ u - quadPenaltyPoly Λ μ)) :
    ∃ (F' : Matrix (Fin n) (Fin r) ℝ) (b' c' : ℝ),
      IsFeasibleMonster d_v d_f α β Λ μ φ ζ F' u b' c' ∧
      IsMinOn
        (fun w : Matrix (Fin n) (Fin r) ℝ × ℝ × ℝ ↦
          monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData w.1 u w.2.1 w.2.2)
        {w | IsFeasibleMonster d_v d_f α β Λ μ φ ζ w.1 u w.2.1 w.2.2}
        (F', b', c') ∧
      ∀ (F : Matrix (Fin n) (Fin r) ℝ) (b c : ℝ),
        IsFeasibleMonster d_v d_f α β Λ μ φ ζ F u b c →
          monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData F' u b' c' ≤
            monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData F u b c := by
  open scoped Matrix.Norms.Frobenius in
  let embed : Matrix (Fin n) (Fin r) ℝ × ℝ × ℝ →
      Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ :=
    fun w ↦ (w.1, u, w.2.1, w.2.2)
  let g : Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ → ℝ :=
    fun z ↦ monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData z.1 z.2.1 z.2.2.1 z.2.2.2
  let S : Set (Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ) :=
    {z | IsFeasibleMonster d_v d_f α β Λ μ φ ζ z.1 z.2.1 z.2.2.1 z.2.2.2}
  have hembed_cont : Continuous embed :=
    continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have hS_ne : (embed ⁻¹' S).Nonempty :=
    ⟨(0, 0, 0), algLearnODE_init_feasible α β Λ μ φ ζ hu⟩
  have hS_closed : IsClosed (embed ⁻¹' S) :=
    (isClosed_setOf_isFeasibleMonster d_v d_f α β Λ μ φ ζ).preimage hembed_cont
  have hobj_cont : Continuous (g ∘ embed) :=
    (continuous_monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData).comp hembed_cont
  have hobj_coerc : ODE.IsCoercive (g ∘ embed) :=
    isCoercive_monsterObj_FStep hε₁ hε₂ hε₃ ε₄ ζ xData yData u
  obtain ⟨⟨F', b', c'⟩, hmem, hmin⟩ :=
    exists_isMinOn_of_isClosed_of_isCoercive hobj_cont hobj_coerc hS_closed hS_ne
  exact ⟨F', b', c', hmem, hmin, fun F b c hF ↦ @hmin (F, b, c) hF⟩

/-- Well-posedness of the `u`-subproblem in the block-coordinate algorithm: for any feasible
`(F, u₀, b₀, c)` and `0 < ε₃, ε₄`, minimizing over `(u, b)` is feasible and attains a global
minimum `(u', b')` satisfying `monsterObj ... F u' b' c ≤ monsterObj ... F u₀ b₀ c`. -/
theorem algLearnODE_uStep_attains_min {n p r m d_v d_f : ℕ}
    (ε₁ ε₂ : ℝ) {ε₃ ε₄ : ℝ} (hε₃ : 0 < ε₃) (hε₄ : 0 < ε₄)
    {α β : ℝ} {Λ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    {φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v)}
    {ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f)}
    (xData yData : Fin m → Fin n → ℝ)
    {F : Matrix (Fin n) (Fin r) ℝ} {u₀ : Fin p → ℝ} {b₀ c : ℝ}
    (hfeas : IsFeasibleMonster d_v d_f α β Λ μ φ ζ F u₀ b₀ c) :
    ∃ (u' : Fin p → ℝ) (b' : ℝ),
      IsFeasibleMonster d_v d_f α β Λ μ φ ζ F u' b' c ∧
      IsMinOn
        (fun w : (Fin p → ℝ) × ℝ ↦ monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData F w.1 w.2 c)
        {w | IsFeasibleMonster d_v d_f α β Λ μ φ ζ F w.1 w.2 c}
        (u', b') ∧
      monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData F u' b' c ≤
        monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData F u₀ b₀ c := by
  open scoped Matrix.Norms.Frobenius in
  let embed : (Fin p → ℝ) × ℝ → Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ :=
    fun w ↦ (F, w.1, w.2, c)
  let g : Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ → ℝ :=
    fun z ↦ monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData z.1 z.2.1 z.2.2.1 z.2.2.2
  let S : Set (Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ) :=
    {z | IsFeasibleMonster d_v d_f α β Λ μ φ ζ z.1 z.2.1 z.2.2.1 z.2.2.2}
  have hembed_cont : Continuous embed :=
    continuous_const.prodMk (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hS_ne : (embed ⁻¹' S).Nonempty := ⟨(u₀, b₀), hfeas⟩
  have hS_closed : IsClosed (embed ⁻¹' S) :=
    (isClosed_setOf_isFeasibleMonster d_v d_f α β Λ μ φ ζ).preimage hembed_cont
  have hobj_cont : Continuous (g ∘ embed) :=
    (continuous_monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData).comp hembed_cont
  have hobj_coerc : ODE.IsCoercive (g ∘ embed) :=
    isCoercive_monsterObj_uStep ε₁ ε₂ hε₃ hε₄ ζ xData yData F c
  obtain ⟨⟨u', b'⟩, hmem, hmin⟩ :=
    exists_isMinOn_of_isClosed_of_isCoercive hobj_cont hobj_coerc hS_closed hS_ne
  exact ⟨u', b', hmem, hmin, @hmin (u₀, b₀) hfeas⟩

/-- One outer iteration of the block-coordinate alternating minimization algorithm: either
termination (`z' = z`), or minimizing over `(F, b, c)` at fixed `u` (producing intermediate
threshold `b_half`) followed by minimizing over `(u, b)` at fixed `(F', c')`. -/
def SilasStep {n p r m d_v d_f : ℕ} (α β ε₁ ε₂ ε₃ ε₄ : ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f))
    (xData yData : Fin m → Fin n → ℝ)
    (z z' : Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ) : Prop :=
  z' = z ∨
    ∃ b_half : ℝ,
      IsFeasibleMonster d_v d_f α β Λ μ φ ζ z'.1 z.2.1 b_half z'.2.2.2 ∧
      IsMinOn
        (fun w : Matrix (Fin n) (Fin r) ℝ × ℝ × ℝ ↦
          monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData w.1 z.2.1 w.2.1 w.2.2)
        {w | IsFeasibleMonster d_v d_f α β Λ μ φ ζ w.1 z.2.1 w.2.1 w.2.2}
        (z'.1, b_half, z'.2.2.2) ∧
      IsFeasibleMonster d_v d_f α β Λ μ φ ζ z'.1 z'.2.1 z'.2.2.1 z'.2.2.2 ∧
      IsMinOn
        (fun w : (Fin p → ℝ) × ℝ ↦
          monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData z'.1 w.1 w.2 z'.2.2.2)
        {w | IsFeasibleMonster d_v d_f α β Λ μ φ ζ z'.1 w.1 w.2 z'.2.2.2}
        (z'.2.1, z'.2.2.1)

/-- Definitional formula for `SilasStep`. -/
theorem silasStep_def {n p r m d_v d_f : ℕ} (α β ε₁ ε₂ ε₃ ε₄ : ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f))
    (xData yData : Fin m → Fin n → ℝ)
    (z z' : Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ) :
    SilasStep α β ε₁ ε₂ ε₃ ε₄ Λ μ φ ζ xData yData z z' =
      (z' = z ∨
        ∃ b_half : ℝ,
          IsFeasibleMonster d_v d_f α β Λ μ φ ζ z'.1 z.2.1 b_half z'.2.2.2 ∧
          IsMinOn
            (fun w : Matrix (Fin n) (Fin r) ℝ × ℝ × ℝ ↦
              monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData w.1 z.2.1 w.2.1 w.2.2)
            {w | IsFeasibleMonster d_v d_f α β Λ μ φ ζ w.1 z.2.1 w.2.1 w.2.2}
            (z'.1, b_half, z'.2.2.2) ∧
          IsFeasibleMonster d_v d_f α β Λ μ φ ζ z'.1 z'.2.1 z'.2.2.1 z'.2.2.2 ∧
          IsMinOn
            (fun w : (Fin p → ℝ) × ℝ ↦
              monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData z'.1 w.1 w.2 z'.2.2.2)
            {w | IsFeasibleMonster d_v d_f α β Λ μ φ ζ z'.1 w.1 w.2 z'.2.2.2}
            (z'.2.1, z'.2.2.1)) := rfl

/-- Characterization of `SilasStep`. -/
@[grind =]
theorem silasStep_iff {n p r m d_v d_f : ℕ} {α β ε₁ ε₂ ε₃ ε₄ : ℝ}
    {Λ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    {φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v)}
    {ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f)}
    {xData yData : Fin m → Fin n → ℝ}
    {z z' : Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ} :
    SilasStep α β ε₁ ε₂ ε₃ ε₄ Λ μ φ ζ xData yData z z' ↔
      z' = z ∨
        ∃ b_half : ℝ,
          IsFeasibleMonster d_v d_f α β Λ μ φ ζ z'.1 z.2.1 b_half z'.2.2.2 ∧
          IsMinOn
            (fun w : Matrix (Fin n) (Fin r) ℝ × ℝ × ℝ ↦
              monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData w.1 z.2.1 w.2.1 w.2.2)
            {w | IsFeasibleMonster d_v d_f α β Λ μ φ ζ w.1 z.2.1 w.2.1 w.2.2}
            (z'.1, b_half, z'.2.2.2) ∧
          IsFeasibleMonster d_v d_f α β Λ μ φ ζ z'.1 z'.2.1 z'.2.2.1 z'.2.2.2 ∧
          IsMinOn
            (fun w : (Fin p → ℝ) × ℝ ↦
              monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData z'.1 w.1 w.2 z'.2.2.2)
            {w | IsFeasibleMonster d_v d_f α β Λ μ φ ζ z'.1 w.1 w.2 z'.2.2.2}
            (z'.2.1, z'.2.2.1) := Iff.rfl

/-- Existence of a valid non-terminating two-block `SilasStep` update from any feasible iterate
`z` whenever `0 < ε₁, ε₂, ε₃, ε₄`. -/
theorem exists_silasStep {n p r m d_v d_f : ℕ} {α β ε₁ ε₂ ε₃ ε₄ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) (hε₄ : 0 < ε₄)
    {Λ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f))
    (xData yData : Fin m → Fin n → ℝ)
    {z : Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ}
    (hz : IsFeasibleMonster d_v d_f α β Λ μ φ ζ z.1 z.2.1 z.2.2.1 z.2.2.2) :
    ∃ z' : Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ,
      SilasStep α β ε₁ ε₂ ε₃ ε₄ Λ μ φ ζ xData yData z z' ∧
      IsFeasibleMonster d_v d_f α β Λ μ φ ζ z'.1 z'.2.1 z'.2.2.1 z'.2.2.2 ∧
      monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData z'.1 z'.2.1 z'.2.2.1 z'.2.2.2 ≤
        monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  obtain ⟨F', b_half, c', hF'_feas, hF'_min, hF'_le⟩ :=
    algLearnODE_FStep_attains_min hε₁ hε₂ hε₃ ε₄ α β Λ μ φ ζ xData yData hz.2.1
  obtain ⟨u', b', hu'_feas, hu'_min, hu'_le⟩ :=
    algLearnODE_uStep_attains_min ε₁ ε₂ hε₃ hε₄ xData yData hF'_feas
  refine ⟨(F', u', b', c'), Or.inr ⟨b_half, hF'_feas, hF'_min, hu'_feas, hu'_min⟩, hu'_feas, ?_⟩
  exact hu'_le.trans (hF'_le z.1 z.2.2.1 z.2.2.2 hz)

private lemma silasStep_antitone_step {n p r m d_v d_f : ℕ} {α β ε₁ ε₂ ε₃ ε₄ : ℝ}
    {Λ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    {φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v)}
    {ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f)}
    {xData yData : Fin m → Fin n → ℝ}
    {z z' : Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ}
    (hz : IsFeasibleMonster d_v d_f α β Λ μ φ ζ z.1 z.2.1 z.2.2.1 z.2.2.2)
    (hst : SilasStep α β ε₁ ε₂ ε₃ ε₄ Λ μ φ ζ xData yData z z') :
    IsFeasibleMonster d_v d_f α β Λ μ φ ζ z'.1 z'.2.1 z'.2.2.1 z'.2.2.2 ∧
    monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData z'.1 z'.2.1 z'.2.2.1 z'.2.2.2 ≤
      monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  rcases hst with rfl | ⟨b_half, hhalf_feas, hF_min, hfeas_next, hu_min⟩
  · exact ⟨hz, le_rfl⟩
  · refine ⟨hfeas_next, ?_⟩
    have h1 : monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData z'.1 z'.2.1 z'.2.2.1 z'.2.2.2 ≤
        monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData z'.1 z.2.1 b_half z'.2.2.2 :=
      @hu_min (z.2.1, b_half) hhalf_feas
    have h2 : monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData z'.1 z.2.1 b_half z'.2.2.2 ≤
        monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData z.1 z.2.1 z.2.2.1 z.2.2.2 :=
      @hF_min (z.1, z.2.2.1, z.2.2.2) hz
    exact h1.trans h2

/-- Inductive invariance of the block-coordinate SILAS algorithm: any sequence `seq : ℕ → ...`
starting at a feasible iterate `seq 0` and advancing by `SilasStep` preserves `IsFeasibleMonster`
at every step `k`, produces a monotonically non-increasing objective sequence, and returns an ODE
`matrixFieldPoly ζ (seq k).1` with unique bounded global forward solutions and compact absorbing
set (when `0 < c_k`) or nonpositive Lyapunov dissipation (when `c_k = 0`). -/
theorem algLearnODE_iterate_step_valid {n p r m d_v d_f : ℕ}
    {α : ℝ} (hα : 0 < α) (β ε₁ ε₂ ε₃ ε₄ : ℝ)
    {Λ : Matrix (Fin n) (Fin n) ℝ} (hΛ : IsUnit Λ) (μ : Fin n → ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f))
    (xData yData : Fin m → Fin n → ℝ)
    (seq : ℕ → Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ)
    (h0 : IsFeasibleMonster d_v d_f α β Λ μ φ ζ
      (seq 0).1 (seq 0).2.1 (seq 0).2.2.1 (seq 0).2.2.2)
    (hstep : ∀ k : ℕ, SilasStep α β ε₁ ε₂ ε₃ ε₄ Λ μ φ ζ xData yData (seq k) (seq (k + 1))) :
    (∀ k : ℕ, IsFeasibleMonster d_v d_f α β Λ μ φ ζ
      (seq k).1 (seq k).2.1 (seq k).2.2.1 (seq k).2.2.2) ∧
    Antitone (fun k : ℕ ↦ monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData
      (seq k).1 (seq k).2.1 (seq k).2.2.1 (seq k).2.2.2) ∧
    (∀ k : ℕ,
      let f := polyVectorFieldEval (matrixFieldPoly ζ (seq k).1)
      let v := polyScalarEval (basisPolyLin φ (seq k).2.1)
      (∀ x₀ : EuclideanSpace ℝ (Fin n),
        ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
          ODE.IsGlobalForwardODESol f Set.univ x₀ x ∧
          Bornology.IsBounded (Set.range (fun t : {t : ℝ // 0 ≤ t} ↦ x t)) ∧
          ∀ y : ℝ → EuclideanSpace ℝ (Fin n),
            ODE.IsGlobalForwardODESol f Set.univ x₀ y → Set.EqOn y x (Set.Ici 0)) ∧
      ((seq k).2.2.2 = 0 → (seq k).2.2.1 = 0 ∧
        ∀ z : EuclideanSpace ℝ (Fin n), 0 ≤ -⟪f z, ∇ v z⟫_ℝ) ∧
      (0 < (seq k).2.2.2 →
        ODE.IsAbsorbingSet f
          {z : EuclideanSpace ℝ (Fin n) | v z ≤ (seq k).2.2.1 / (seq k).2.2.2})) := by
  have hfeas_all : ∀ k : ℕ, IsFeasibleMonster d_v d_f α β Λ μ φ ζ
      (seq k).1 (seq k).2.1 (seq k).2.2.1 (seq k).2.2.2 := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih => exact (silasStep_antitone_step ih (hstep k)).1
  have hanti : Antitone (fun k : ℕ ↦ monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData
      (seq k).1 (seq k).2.1 (seq k).2.2.1 (seq k).2.2.2) :=
    antitone_nat_of_succ_le fun k ↦ (silasStep_antitone_step (hfeas_all k) (hstep k)).2
  refine ⟨hfeas_all, hanti, fun k ↦ ?_⟩
  obtain ⟨_, htraj, hzero, hpos⟩ := monsterProblem_bounded hΛ hα (hfeas_all k)
  refine ⟨fun x₀ ↦ ?_, fun hc0 ↦ ⟨(hzero hc0).1, (hzero hc0).2.1⟩, fun hcp ↦ (hpos hcp).1⟩
  obtain ⟨x, hxSol, _, _, hbdd, huniq⟩ := htraj x₀
  exact ⟨x, hxSol, hbdd, huniq⟩

/-- Existence of a complete valid SILAS iterate sequence starting from any coercivity-feasible
initial Lyapunov coefficient vector `u₀` when `0 < ε₁, ε₂, ε₃, ε₄`. -/
theorem exists_silasSequence_from_init {n p r m d_v d_f : ℕ}
    {α : ℝ} (hα : 0 < α) (β : ℝ) {ε₁ ε₂ ε₃ ε₄ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) (hε₄ : 0 < ε₄)
    {Λ : Matrix (Fin n) (Fin n) ℝ} (hΛ : IsUnit Λ) (μ : Fin n → ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ζ : Module.Basis (Fin r) ℝ (restrictTotalDegree (Fin n) ℝ d_f))
    (xData yData : Fin m → Fin n → ℝ) {u₀ : Fin p → ℝ}
    (hu₀ : IsBoundedDegreeSOS (d_v / 2) (basisPolyLin φ u₀ - quadPenaltyPoly Λ μ)) :
    ∃ seq : ℕ → Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ,
      seq 0 = (0, u₀, 0, 0) ∧
      (∀ k : ℕ, SilasStep α β ε₁ ε₂ ε₃ ε₄ Λ μ φ ζ xData yData (seq k) (seq (k + 1))) ∧
      (∀ k : ℕ, IsFeasibleMonster d_v d_f α β Λ μ φ ζ
        (seq k).1 (seq k).2.1 (seq k).2.2.1 (seq k).2.2.2) ∧
      Antitone (fun k : ℕ ↦ monsterObj ε₁ ε₂ ε₃ ε₄ ζ xData yData
        (seq k).1 (seq k).2.1 (seq k).2.2.1 (seq k).2.2.2) := by
  classical
  let Z := Matrix (Fin n) (Fin r) ℝ × (Fin p → ℝ) × ℝ × ℝ
  let P : Z → Prop := fun z ↦ IsFeasibleMonster d_v d_f α β Λ μ φ ζ z.1 z.2.1 z.2.2.1 z.2.2.2
  have hstep_sub : ∀ z : {z : Z // P z}, ∃ z' : {z' : Z // P z'},
      SilasStep α β ε₁ ε₂ ε₃ ε₄ Λ μ φ ζ xData yData z.1 z'.1 := by
    intro z
    obtain ⟨z', hst, hP, _⟩ := exists_silasStep hε₁ hε₂ hε₃ hε₄ φ ζ xData yData z.2
    exact ⟨⟨z', hP⟩, hst⟩
  choose next hnext using hstep_sub
  let z₀ : {z : Z // P z} := ⟨(0, u₀, 0, 0), algLearnODE_init_feasible α β Λ μ φ ζ hu₀⟩
  let seqSub : ℕ → {z : Z // P z} := Nat.rec z₀ (fun _ prev ↦ next prev)
  let seq : ℕ → Z := fun k ↦ (seqSub k).1
  have h0 : P (seq 0) := (seqSub 0).2
  have hst : ∀ k : ℕ, SilasStep α β ε₁ ε₂ ε₃ ε₄ Λ μ φ ζ xData yData (seq k) (seq (k + 1)) :=
    fun k ↦ hnext (seqSub k)
  obtain ⟨hfeas, hanti, _⟩ := algLearnODE_iterate_step_valid hα β ε₁ ε₂ ε₃ ε₄ hΛ μ φ ζ
    xData yData seq h0 hst
  exact ⟨seq, rfl, hst, hfeas, hanti⟩

end BlockCoordinateAlgorithm

end Papers.arxiv_2604_26933
