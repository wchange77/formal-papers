module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailin Xu, Hongxia Wang, Renmin Han,
   and Huanshui Zhang, "A novel algorithm for optimizing bundle adjustment in image sequence
   alignment", arXiv:2411.06343 (v2, 2025-04-01), https://arxiv.org/abs/2411.06343v2.
   Original paper copyright (c) 2024-2025 Hailin Xu, Hongxia Wang, Renmin Han, and Huanshui
   Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical models, algorithms, and proofs translated and formalized in
   Lean 4; no endorsement by the original authors or licensors is implied.
   See README.md. -/

public import PaperLib.Optimization.TrustRegion.QuadraticModel
public import Papers.arxiv_2411_06343.OptimalControlProblem

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Optimal Control Algorithm, Stationarity, and Spectral Contraction

Formalization of Section 3.2 (*Optimal control algorithm*, Equations (20)–(22) and Algorithm 2,
lines 292–334) of Hailin Xu, Hongxia Wang, Renmin Han, and Huanshui Zhang,
*A novel algorithm for optimizing bundle adjustment in image sequence alignment*
(`arXiv:2411.06343v2`), under standard Lean axioms (see
`Papers/arxiv_2411_06343/OptimalControlConvergence.lean` for Q-superlinear convergence and
Algorithm 3 adaptive weight bisection):

1. **Canonical Euclidean Hessian matrix and outer OCA iteration
   (`Papers.arxiv_2411_06343.hessianMatrix`,
   `Papers.arxiv_2411_06343.ocaStep`, `Papers.arxiv_2411_06343.ocaOuterStep`,
   `Papers.arxiv_2411_06343.ocaTrajectory`,
   `Papers.arxiv_2411_06343.iterStoppedWithin`)**: matrix representation of
   `Optimization.gradHessian f x`,
   Schwarz symmetry, exact quadratic gradient/Hessian, outer OCA step, Stein–Lyapunov contraction
   for powers of `ocaIterMatrix R H`, and stationarity equivalence.
2. **Spectral contraction and scalar/Loewner monotonicity
   (`Papers.arxiv_2411_06343.ocaIterMatrix`)**:
   Householder–John criterion, symmetry/positivity/monotonicity/strict monotonicity/Loewner
   anti-monotonicity for `R = lam • 1`, Rayleigh lower-bound operator-norm estimate, `lam → 0⁺`
   Newton limit, and negative-eigenvalue instability.

## Main declarations

- `Papers.arxiv_2411_06343.hessianMatrix`, `Papers.arxiv_2411_06343.hessianMatrix_def`,
  `Papers.arxiv_2411_06343.toEuclideanLin_hessianMatrix`,
  `Papers.arxiv_2411_06343.toEuclideanCLM_hessianMatrix`,
  `Papers.arxiv_2411_06343.hessianMatrix_eq_of_hasFDerivAt_gradient`,
  `Papers.arxiv_2411_06343.hessianMatrix_eq_zero_of_not_differentiableAt`,
  `Papers.arxiv_2411_06343.isSymm_hessianMatrix_of_eventually`,
  `Papers.arxiv_2411_06343.isSymm_hessianMatrix`,
  `Papers.arxiv_2411_06343.isHermitian_hessianMatrix`,
  `Papers.arxiv_2411_06343.gradient_quadratic`,
  `Papers.arxiv_2411_06343.hessianMatrix_quadratic`.
- `Papers.arxiv_2411_06343.ocaStep`, `Papers.arxiv_2411_06343.ocaStep_def`,
  `Papers.arxiv_2411_06343.ocaStep_zero_grad`,
  `Papers.arxiv_2411_06343.ocaOuterStep`, `Papers.arxiv_2411_06343.ocaOuterStep_def`,
  `Papers.arxiv_2411_06343.ocaOuterStep_eq_sub`, `Papers.arxiv_2411_06343.ocaTrajectory`,
  `Papers.arxiv_2411_06343.ocaTrajectory_def`, `Papers.arxiv_2411_06343.ocaTrajectory_zero`,
  `Papers.arxiv_2411_06343.ocaTrajectory_succ`, `Papers.arxiv_2411_06343.iterStoppedWithin`,
  `Papers.arxiv_2411_06343.iterStoppedWithin_def`,
  `Papers.arxiv_2411_06343.iterStoppedWithin_iff`,
  `Papers.arxiv_2411_06343.exists_iterStoppedWithin_of_tendsto`,
  `Papers.arxiv_2411_06343.ocaOuterStep_of_gradient_eq_zero`,
  `Papers.arxiv_2411_06343.ocaTrajectory_of_gradient_eq_zero`,
  `Papers.arxiv_2411_06343.posDef_stein_oca_pow`,
  `Papers.arxiv_2411_06343.ocaOuterStep_eq_self_iff_gradient_eq_zero`.
- `Papers.arxiv_2411_06343.posDef_iff_spectralRadius_ocaIterMatrix_lt_one`,
  `Papers.arxiv_2411_06343.isSymm_ocaIterMatrix_smul_one`,
  `Papers.arxiv_2411_06343.posDef_ocaIterMatrix_smul_one`,
  `Papers.arxiv_2411_06343.spectralRadius_ocaIterMatrix_smul_one_eq_ofReal_norm`,
  `Papers.arxiv_2411_06343.l2_opNorm_ocaIterMatrix_smul_one_mono`,
  `Papers.arxiv_2411_06343.l2_opNorm_ocaIterMatrix_smul_one_lt_one`,
  `Papers.arxiv_2411_06343.spectralRadius_ocaIterMatrix_smul_one_mono`,
  `Papers.arxiv_2411_06343.spectralRadius_ocaIterMatrix_smul_one_lt_one`,
  `Papers.arxiv_2411_06343.l2_opNorm_ocaIterMatrix_smul_one_strictMono`,
  `Papers.arxiv_2411_06343.spectralRadius_ocaIterMatrix_smul_one_strictMono`,
  `Papers.arxiv_2411_06343.l2_opNorm_ocaIterMatrix_smul_one_smul_le_of_le_eigenvalues`,
  `Papers.arxiv_2411_06343.l2_opNorm_ocaIterMatrix_smul_one_anti_loewner`,
  `Papers.arxiv_2411_06343.spectralRadius_ocaIterMatrix_smul_one_anti_loewner`,
  `Papers.arxiv_2411_06343.tendsto_ocaStep_smul_one_nhdsWithin_zero`,
  `Papers.arxiv_2411_06343.one_lt_spectralRadius_ocaIterMatrix_smul_one_of_not_posSemidef`.

## Source correspondence

In `main.tex`, Section 3.2 (lines 292–392):
- Equations (20)–(22) and Algorithm 2 (lines 292–331): `hessianMatrix`, `ocaStep`, `ocaOuterStep`,
  `ocaTrajectory`, `iterStoppedWithin`, `exists_iterStoppedWithin_of_tendsto`,
  `ocaOuterStep_eq_self_iff_gradient_eq_zero`.
- Scalar weight `R = λ I` and convergence-speed dependence (lines 334 & 392):
  `posDef_iff_spectralRadius_ocaIterMatrix_lt_one`, `l2_opNorm_ocaIterMatrix_smul_one_mono`,
  `l2_opNorm_ocaIterMatrix_smul_one_strictMono`, `spectralRadius_ocaIterMatrix_smul_one_mono`,
  `spectralRadius_ocaIterMatrix_smul_one_strictMono`,
  `l2_opNorm_ocaIterMatrix_smul_one_smul_le_of_le_eigenvalues`,
  `l2_opNorm_ocaIterMatrix_smul_one_anti_loewner`,
  `spectralRadius_ocaIterMatrix_smul_one_anti_loewner`,
  `tendsto_ocaStep_smul_one_nhdsWithin_zero`,
  `one_lt_spectralRadius_ocaIterMatrix_smul_one_of_not_posSemidef`.

## Formalization Notes

- **Line 334**: Under `(R + H(x_0)) > 0`, smaller `λ > 0` gives faster contraction when `H.PosDef`
  (`spectralRadius_ocaIterMatrix_smul_one_strictMono`), whereas if symmetric `H` has a negative
  eigenvalue while `(lam • 1 + H).PosDef`, then `1 < spectralRadius`
  (`one_lt_spectralRadius_ocaIterMatrix_smul_one_of_not_posSemidef`).
- **Line 392**: Antitone `λ_k` yields antitone `ρ((R_k + H(x_k))^{-1} R_k)` for fixed `H.PosDef`
  or Loewner non-decreasing `H` (`spectralRadius_ocaIterMatrix_smul_one_anti_loewner`); see
  `Papers/arxiv_2411_06343/OptimalControlConvergence.lean` for the varying-Hessian counterexample.
-/

@[expose] public section

open Filter Matrix Set
open scoped BigOperators ComplexOrder ContDiff Gradient InnerProductSpace Topology

namespace Papers.arxiv_2411_06343

private lemma isHermitian_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    A.IsHermitian := by
  simpa [Matrix.IsHermitian, Matrix.IsSymm] using hA

private lemma isSymm_of_isHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    A.IsSymm := by
  simpa [Matrix.IsHermitian, Matrix.IsSymm] using hA

private lemma inner_toEuclideanLin_eq_dotProduct {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, Matrix.toEuclideanLin M v⟫_ℝ = u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

/-! ### 1. Canonical Euclidean Hessian matrix and outer OCA iteration -/

section OuterIteration

/-- Canonical Euclidean Hessian matrix of `f : EuclideanSpace ℝ (Fin n) → ℝ` at `x`, defined as
the matrix of `Optimization.gradHessian f x` in the standard orthonormal basis
`EuclideanSpace.basisFun (Fin n) ℝ`. -/
noncomputable def hessianMatrix {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (Optimization.gradHessian f x).toLinearMap

/-- Definitional formula for `Papers.arxiv_2411_06343.hessianMatrix`. -/
theorem hessianMatrix_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix f x =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (Optimization.gradHessian f x).toLinearMap :=
  rfl

/-- `Matrix.toEuclideanLin (hessianMatrix f x)` equals `(Optimization.gradHessian f x).toLinearMap`.
-/
@[simp]
theorem toEuclideanLin_hessianMatrix {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (hessianMatrix f x) = (Optimization.gradHessian f x).toLinearMap := by
  rw [hessianMatrix_def, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]

/-- `Matrix.toEuclideanCLM (hessianMatrix f x)` equals `Optimization.gradHessian f x`. -/
@[simp]
theorem toEuclideanCLM_hessianMatrix {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessianMatrix f x) =
      Optimization.gradHessian f x := by
  ext v i
  exact congr_fun (congr_arg WithLp.ofLp
    (LinearMap.congr_fun (toEuclideanLin_hessianMatrix f x) v)) i

/-- If `gradient f` has Fréchet derivative `(Matrix.toEuclideanLin H).toContinuousLinearMap` at
`x`, then `hessianMatrix f x = H`. -/
theorem hessianMatrix_eq_of_hasFDerivAt_gradient {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin n) (Fin n) ℝ}
    (h : HasFDerivAt (gradient f) (Matrix.toEuclideanLin H).toContinuousLinearMap x) :
    hessianMatrix f x = H := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_hessianMatrix, Optimization.gradHessian_eq_of_hasFDerivAt h]
  rfl

/-- Totalized-value guard: `hessianMatrix f x = 0` when `gradient f` is not differentiable at
`x`. -/
theorem hessianMatrix_eq_zero_of_not_differentiableAt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : ¬ DifferentiableAt ℝ (gradient f) x) :
    hessianMatrix f x = 0 := by
  rw [hessianMatrix_def, Optimization.gradHessian_eq_zero_of_not_differentiableAt h]
  simp

/-- Schwarz symmetry of `hessianMatrix f x` when `f` is differentiable in a neighborhood of `x`. -/
theorem isSymm_hessianMatrix_of_eventually {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) :
    (hessianMatrix f x).IsSymm := by
  have hsym : (Matrix.toEuclideanLin (hessianMatrix f x)).IsSymmetric := by
    rw [toEuclideanLin_hessianMatrix]
    exact Optimization.isSymmetric_gradHessian_of_eventually hf
  exact isSymm_of_isHermitian (Matrix.isSymmetric_toEuclideanLin_iff.mp hsym)

/-- If `f` is `C^2` at `x`, then `hessianMatrix f x` is symmetric. -/
theorem isSymm_hessianMatrix {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) :
    (hessianMatrix f x).IsSymm := by
  have hsym : (Matrix.toEuclideanLin (hessianMatrix f x)).IsSymmetric := by
    rw [toEuclideanLin_hessianMatrix]
    exact Optimization.isSymmetric_gradHessian hf le_rfl
  exact isSymm_of_isHermitian (Matrix.isSymmetric_toEuclideanLin_iff.mp hsym)

/-- If `f` is `C^2` at `x`, then `hessianMatrix f x` is Hermitian. -/
theorem isHermitian_hessianMatrix {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) :
    (hessianMatrix f x).IsHermitian :=
  isHermitian_of_isSymm (isSymm_hessianMatrix hf)

private lemma quadratic_eq_quadraticModel {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    (fun x : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * ((x - xStar).ofLp ⬝ᵥ (H *ᵥ (x - xStar).ofLp)) + c) =
      Optimization.quadraticModel c 0 (Matrix.toEuclideanLin H).toContinuousLinearMap xStar := by
  ext x
  rw [Optimization.quadraticModel_def, inner_zero_left, add_zero,
    ← inner_toEuclideanLin_eq_dotProduct H (x - xStar) (x - xStar), add_comm]
  rfl

/-- Gradient of a centered quadratic `(1 / 2) * (x - xStar)ᵀ H (x - xStar) + c` when `H.IsSymm`. -/
theorem gradient_quadratic {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (xStar : EuclideanSpace ℝ (Fin n)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * ((y - xStar).ofLp ⬝ᵥ (H *ᵥ (y - xStar).ofLp)) + c) x =
      Matrix.toEuclideanLin H (x - xStar) := by
  rw [quadratic_eq_quadraticModel]
  have hsym : ((Matrix.toEuclideanLin H).toContinuousLinearMap :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_of_isSymm hH)
  rw [Optimization.gradient_quadraticModel c 0 hsym xStar x, zero_add]
  rfl

/-- Hessian matrix of `(1 / 2) * (x - xStar)ᵀ H (x - xStar) + c` equals `H` everywhere when
`H.IsSymm`. -/
theorem hessianMatrix_quadratic {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (xStar : EuclideanSpace ℝ (Fin n)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * ((y - xStar).ofLp ⬝ᵥ (H *ᵥ (y - xStar).ofLp)) + c) x = H := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_hessianMatrix, quadratic_eq_quadraticModel]
  have hsym : ((Matrix.toEuclideanLin H).toContinuousLinearMap :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_of_isSymm hH)
  rw [Optimization.gradHessian_quadraticModel c 0 hsym xStar x]
  rfl

/-- Additive outer OCA increment `-WithLp.toLp 2 (ocaDir R H g.ofLp k)` at outer step index `k`. -/
noncomputable def ocaStep {n : ℕ} (R H : Matrix (Fin n) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  -WithLp.toLp 2 (ocaDir R H g.ofLp k)

/-- Definitional formula for `Papers.arxiv_2411_06343.ocaStep`. -/
theorem ocaStep_def {n : ℕ} (R H : Matrix (Fin n) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ocaStep R H g k = -WithLp.toLp 2 (ocaDir R H g.ofLp k) :=
  rfl

/-- Zero-gradient simplification: `ocaStep R H 0 k = 0`. -/
@[simp, grind =]
theorem ocaStep_zero_grad {n : ℕ} (R H : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    ocaStep R H 0 k = 0 := by
  simp [ocaStep_def]

/-- One outer iteration of Algorithm 2 at outer index `k`:
`x ↦ x + ocaStep R (hessianMatrix f x) (gradient f x) k`. -/
noncomputable def ocaOuterStep {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x + ocaStep R (hessianMatrix f x) (gradient f x) k

/-- Definitional formula for `Papers.arxiv_2411_06343.ocaOuterStep`. -/
theorem ocaOuterStep_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ocaOuterStep R f k x = x + ocaStep R (hessianMatrix f x) (gradient f x) k :=
  rfl

/-- Subtraction form `x - WithLp.toLp 2 (ocaDir R (hessianMatrix f x) (gradient f x).ofLp k)` of
`Papers.arxiv_2411_06343.ocaOuterStep`. -/
theorem ocaOuterStep_eq_sub {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ocaOuterStep R f k x =
      x - WithLp.toLp 2 (ocaDir R (hessianMatrix f x) (gradient f x).ofLp k) := by
  rw [ocaOuterStep_def, ocaStep_def, sub_eq_add_neg]

/-- Constant-weight outer OCA trajectory (Algorithm 2): `x₀` at `k = 0`, and
`ocaOuterStep R f k (ocaTrajectory R f x₀ k)` at `k + 1`. -/
noncomputable def ocaTrajectory {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => ocaOuterStep R f k (ocaTrajectory R f x₀ k)

/-- Structural `Nat.rec` characterization of `Papers.arxiv_2411_06343.ocaTrajectory`. -/
theorem ocaTrajectory_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ocaTrajectory R f x₀ = Nat.rec x₀ (fun k x ↦ ocaOuterStep R f k x) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp only [ocaTrajectory, ih]

/-- Initial iterate `ocaTrajectory R f x₀ 0 = x₀`. -/
@[simp, grind =]
theorem ocaTrajectory_zero {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ocaTrajectory R f x₀ 0 = x₀ :=
  rfl

/-- Successor step `ocaTrajectory R f x₀ (k + 1) = ocaOuterStep R f k (ocaTrajectory R f x₀ k)`. -/
@[simp, grind =]
theorem ocaTrajectory_succ {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ocaTrajectory R f x₀ (k + 1) = ocaOuterStep R f k (ocaTrajectory R f x₀ k) :=
  rfl

/-- Stopping criterion `‖x (k + 1) - x k‖ < ε` of Algorithm 2 (line 325) and Algorithm 3
(line 384). -/
def iterStoppedWithin {n : ℕ} (ε : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : Prop :=
  ‖x (k + 1) - x k‖ < ε

/-- Definitional formula for `Papers.arxiv_2411_06343.iterStoppedWithin`. -/
theorem iterStoppedWithin_def {n : ℕ} (ε : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    iterStoppedWithin ε x k = (‖x (k + 1) - x k‖ < ε) :=
  rfl

/-- Simplification lemma for `Papers.arxiv_2411_06343.iterStoppedWithin`. -/
@[simp, grind =]
theorem iterStoppedWithin_iff {n : ℕ} {ε : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {k : ℕ} :
    iterStoppedWithin ε x k ↔ ‖x (k + 1) - x k‖ < ε :=
  Iff.rfl

/-- Any convergent sequence `x : ℕ → EuclideanSpace ℝ (Fin n)` eventually satisfies
`iterStoppedWithin ε x k` for every positive tolerance `ε > 0`. -/
theorem exists_iterStoppedWithin_of_tendsto {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto x atTop (𝓝 xStar)) :
    ∃ k, iterStoppedWithin ε x k := by
  have hdiff : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
    simpa [sub_self] using (((tendsto_add_atTop_iff_nat 1).mpr hx).sub hx).norm
  exact (hdiff.eventually (gt_mem_nhds hε)).exists

/-- At any critical point (`gradient f x = 0`), `ocaOuterStep` leaves `x` fixed. -/
theorem ocaOuterStep_of_gradient_eq_zero {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hg : gradient f x = 0) (k : ℕ) :
    ocaOuterStep R f k x = x := by
  simp [ocaOuterStep_def, hg]

/-- Starting at a critical point (`gradient f x₀ = 0`), `ocaTrajectory` remains constant at `x₀`. -/
theorem ocaTrajectory_of_gradient_eq_zero {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hg : gradient f x₀ = 0) (k : ℕ) :
    ocaTrajectory R f x₀ k = x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ocaTrajectory_succ, ih, ocaOuterStep_of_gradient_eq_zero R hg]

/-- Stein–Lyapunov positive definiteness for every positive power `(ocaIterMatrix R H) ^ m` when
`R.PosDef` and `H.PosDef`. -/
theorem posDef_stein_oca_pow {n : ℕ} {R H : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) (hH : H.PosDef) (m : ℕ) (hm : 0 < m) :
    (H - (ocaIterMatrix R H ^ m)ᴴ * H * ocaIterMatrix R H ^ m).PosDef := by
  have hRH : (R + H).PosDef := hR.add hH
  have hsplit : H.IsMatrixSplitting (R + H) R := isMatrixSplitting_oca hRH.isUnit
  have hSL : H - (ocaIterMatrix R H)ᴴ * H * ocaIterMatrix R H =
      (1 - ocaIterMatrix R H)ᴴ * ((R + H)ᴴ + R) * (1 - ocaIterMatrix R H) := by
    rw [ocaIterMatrix_eq_splittingIterMatrix]
    exact hH.isHermitian.stein_lyapunov_splittingIterMatrix hsplit
  have h1G_unit : IsUnit (1 - ocaIterMatrix R H) := by
    rw [ocaIterMatrix_eq_splittingIterMatrix, Matrix.one_sub_splittingIterMatrix hsplit]
    exact (isUnit_iff_exists_inv.mpr ⟨R + H, nonsing_inv_mul (R + H)
      ((R + H).isUnit_iff_isUnit_det.mp hRH.isUnit)⟩).mul hH.isUnit
  set G := ocaIterMatrix R H
  set Q := (1 - G)ᴴ * ((R + H)ᴴ + R) * (1 - G)
  have hM_pd : ((R + H)ᴴ + R).PosDef := by rw [hRH.isHermitian.eq]; exact hRH.add hR
  have hQ_pd : Q.PosDef :=
    hM_pd.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr h1G_unit)
  have htele : ∀ s : ℕ, H - (G ^ s)ᴴ * H * G ^ s =
      ∑ j ∈ Finset.range s, (G ^ j)ᴴ * Q * G ^ j := fun s ↦ by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Finset.sum_range_succ, ← ih, ← hSL, pow_succ' G s, conjTranspose_mul]
      noncomm_ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [htele (k + 1), Finset.sum_range_succ', pow_zero, conjTranspose_one, Matrix.one_mul,
    Matrix.mul_one, add_comm]
  exact hQ_pd.add_posSemidef (posSemidef_sum _ fun j _ ↦
    hQ_pd.posSemidef.conjTranspose_mul_mul_same (G ^ (j + 1)))

/-- When `R.PosDef` and `(hessianMatrix f x).PosDef`, `x` is a fixed point of `ocaOuterStep R f k`
if and only if `gradient f x = 0`. -/
theorem ocaOuterStep_eq_self_iff_gradient_eq_zero {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hR : R.PosDef) (hH : (hessianMatrix f x).PosDef) (k : ℕ) :
    ocaOuterStep R f k x = x ↔ gradient f x = 0 := by
  refine ⟨fun hfix ↦ ?_, fun hg ↦ ocaOuterStep_of_gradient_eq_zero R hg k⟩
  have hstep0 : ocaDir R (hessianMatrix f x) (gradient f x).ofLp k = 0 := by
    rw [ocaOuterStep_eq_sub, sub_eq_self] at hfix
    simpa using congr_arg WithLp.ofLp hfix
  set H := hessianMatrix f x
  have hRH : (R + H).PosDef := hR.add hH
  rw [ocaDir_eq_one_sub_pow_mul_inv hRH.isUnit hH.isUnit] at hstep0
  set u := H⁻¹ *ᵥ (gradient f x).ofLp
  have hGu : ocaIterMatrix R H ^ (k + 1) *ᵥ u = u := by
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at hstep0; exact hstep0.symm
  have hstein := posDef_stein_oca_pow hR hH (k + 1) (Nat.succ_pos k)
  have hu0 : u = 0 := by
    by_contra hne
    have hpos : 0 < u ⬝ᵥ ((H - (ocaIterMatrix R H ^ (k + 1))ᴴ * H *
        ocaIterMatrix R H ^ (k + 1)) *ᵥ u) := by simpa using hstein.re_dotProduct_pos hne
    have hzero : u ⬝ᵥ ((H - (ocaIterMatrix R H ^ (k + 1))ᴴ * H *
        ocaIterMatrix R H ^ (k + 1)) *ᵥ u) = 0 := by
      set P := ocaIterMatrix R H ^ (k + 1)
      have hquad : u ⬝ᵥ ((Pᴴ * H * P) *ᵥ u) = (P *ᵥ u) ⬝ᵥ (H *ᵥ (P *ᵥ u)) := by
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
          conjTranspose_eq_transpose_of_trivial, vecMul_transpose]
      rw [sub_mulVec, dotProduct_sub, hquad, hGu, sub_self]
    linarith
  have hdetH : IsUnit H.det := H.isUnit_iff_isUnit_det.mp hH.isUnit
  have hg_ofLp : (gradient f x).ofLp = 0 := by
    calc (gradient f x).ofLp = (H * H⁻¹) *ᵥ (gradient f x).ofLp := by
          rw [mul_nonsing_inv H hdetH, one_mulVec]
      _ = H *ᵥ u := (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hu0, mulVec_zero]
  exact WithLp.ofLp_injective 2 hg_ofLp

end OuterIteration

/-! ### 2. Spectral theory of `ocaIterMatrix` and monotonicity in `λ` -/

section SpectralTheory

open scoped Matrix.Norms.L2Operator

private lemma isHermitian_map_ofReal_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    (A.map Complex.ofReal).IsHermitian ↔ A.IsSymm := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i j
    simpa [conjTranspose_apply, transpose_apply] using congr_fun (congr_fun h i) j
  · ext i j
    simp [conjTranspose_apply, ← h.apply j i]

private lemma posDef_map_ofReal_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    (A.map Complex.ofReal).PosDef ↔ A.PosDef := by
  refine ⟨fun hC ↦ ?_, fun hR ↦ ?_⟩
  · have hsymm : A.IsSymm := isHermitian_map_ofReal_iff.mp hC.isHermitian
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_of_isSymm hsymm) fun x hx ↦ ?_
    let z : Fin n → ℂ := fun i ↦ (x i : ℂ)
    have hz : z ≠ 0 := fun h ↦ hx (funext fun i ↦ Complex.ofReal_injective (congr_fun h i))
    have heq : Complex.re (star z ⬝ᵥ ((A.map Complex.ofReal) *ᵥ z)) = x ⬝ᵥ (A *ᵥ x) := by
      simp [z, dotProduct, mulVec]
    simpa [heq] using hC.re_dotProduct_pos hz
  · have hsymm : A.IsSymm := isSymm_of_isHermitian hR.isHermitian
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_map_ofReal_iff.mpr hsymm) fun z hz ↦ ?_
    let x : Fin n → ℝ := fun i ↦ (z i).re
    let y : Fin n → ℝ := fun i ↦ (z i).im
    have hxy : x ≠ 0 ∨ y ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact hz (funext fun i ↦ Complex.ext (congr_fun hboth.1 i) (congr_fun hboth.2 i))
    have hcross : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hsymm.eq, dotProduct_comm]
    have hprod : star z ⬝ᵥ ((A.map Complex.ofReal) *ᵥ z) =
        ((x ⬝ᵥ (A *ᵥ x) + y ⬝ᵥ (A *ᵥ y) : ℝ) : ℂ) := by
      have hre_im : (star z ⬝ᵥ ((A.map Complex.ofReal) *ᵥ z)).im =
          x ⬝ᵥ (A *ᵥ y) - y ⬝ᵥ (A *ᵥ x) := by
        simp only [dotProduct, mulVec, map_apply, Pi.star_apply, Complex.star_def,
          Complex.im_sum, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, Finset.mul_sum, Complex.mul_re, sub_zero]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [x, y]; ring
      have hre_re : (star z ⬝ᵥ ((A.map Complex.ofReal) *ᵥ z)).re =
          x ⬝ᵥ (A *ᵥ x) + y ⬝ᵥ (A *ᵥ y) := by
        simp only [dotProduct, mulVec, map_apply, Pi.star_apply, Complex.star_def,
          Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Finset.mul_sum, Complex.mul_im, add_zero]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [x, y]; ring
      exact Complex.ext (by simp [hre_re]) (by simp [hre_im, hcross])
    rw [hprod, RCLike.pos_iff]
    refine ⟨?_, rfl⟩
    change 0 < x ⬝ᵥ (A *ᵥ x) + y ⬝ᵥ (A *ᵥ y)
    rcases hxy with hx | hy
    · exact add_pos_of_pos_of_nonneg (hR.re_dotProduct_pos hx)
        (hR.posSemidef.re_dotProduct_nonneg y)
    · exact add_pos_of_nonneg_of_pos (hR.posSemidef.re_dotProduct_nonneg x)
        (hR.re_dotProduct_pos hy)

private lemma map_ofReal_ocaIterMatrix {n : ℕ} {R H : Matrix (Fin n) (Fin n) ℝ}
    (hRH : IsUnit (R + H)) :
    (ocaIterMatrix R H).map Complex.ofReal =
      Matrix.splittingIterMatrix ((R + H).map Complex.ofReal) (R.map Complex.ofReal) := by
  let φ : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ :=
    RingHom.mapMatrix Complex.ofRealHom
  change φ (ocaIterMatrix R H) = Matrix.splittingIterMatrix (φ (R + H)) (φ R)
  rw [ocaIterMatrix_def, Matrix.splittingIterMatrix_def, map_mul]
  congr 1
  symm
  apply Matrix.inv_eq_right_inv
  rw [← map_mul, mul_nonsing_inv (R + H) ((R + H).isUnit_iff_isUnit_det.mp hRH), map_one]

/-- **Householder–John spectral criterion for `ocaIterMatrix`**: when `H` is symmetric and `R` and
`R + H` are positive definite, `H` is positive definite if and only if
`spectralRadius ℂ ((ocaIterMatrix R H).map Complex.ofReal) < 1`. -/
theorem posDef_iff_spectralRadius_ocaIterMatrix_lt_one {n : ℕ}
    {R H : Matrix (Fin n) (Fin n) ℝ} (hH_symm : H.IsSymm) (hR : R.PosDef)
    (hRH : (R + H).PosDef) :
    H.PosDef ↔ spectralRadius ℂ ((ocaIterMatrix R H).map Complex.ofReal) < 1 := by
  rw [← posDef_map_ofReal_iff, map_ofReal_ocaIterMatrix hRH.isUnit]
  have hA : (H.map Complex.ofReal).IsHermitian := isHermitian_map_ofReal_iff.mpr hH_symm
  have hRH_c : ((R + H).map Complex.ofReal).PosDef := posDef_map_ofReal_iff.mpr hRH
  have hsplit : (H.map Complex.ofReal).IsMatrixSplitting
      ((R + H).map Complex.ofReal) (R.map Complex.ofReal) := by
    rw [Matrix.isMatrixSplitting_iff]
    exact ⟨hRH_c.isUnit, by ext i j; simp⟩
  have hP : (H.map Complex.ofReal).IsPRegularSplitting
      ((R + H).map Complex.ofReal) (R.map Complex.ofReal) := by
    rw [Matrix.isPRegularSplitting_iff]
    refine ⟨hsplit, ?_⟩
    rw [hRH_c.isHermitian.eq,
      show (R + H).map Complex.ofReal + R.map Complex.ofReal = ((R + H) + R).map Complex.ofReal by
        ext i j; simp, posDef_map_ofReal_iff]
    exact hRH.add hR
  exact hA.posDef_iff_spectralRadius_splittingIterMatrix_lt_one hP

/-- For any symmetric `H` and scalar weight `lam : ℝ`, `ocaIterMatrix (lam • 1) H` is symmetric. -/
theorem isSymm_ocaIterMatrix_smul_one {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (lam : ℝ) :
    (ocaIterMatrix (lam • 1) H).IsSymm := by
  have hMH : (lam • (1 : Matrix (Fin n) (Fin n) ℝ) + H).IsSymm := (isSymm_one.smul lam).add hH
  rw [Matrix.IsSymm, ocaIterMatrix_def, transpose_mul, transpose_smul, transpose_one,
    transpose_nonsing_inv, hMH.eq, smul_one_mul, mul_smul_one]

/-- When `0 < lam` and `(lam • 1 + H).PosDef`, `ocaIterMatrix (lam • 1) H` is positive definite. -/
theorem posDef_ocaIterMatrix_smul_one {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hRH : (lam • 1 + H).PosDef) :
    (ocaIterMatrix (lam • 1) H).PosDef := by
  rw [ocaIterMatrix_def, mul_smul_one]
  exact hRH.inv.smul hlam

private lemma spectralRadius_map_ofReal_eq_ofReal_norm_of_isSymm {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) :
    spectralRadius ℂ (S.map Complex.ofReal) = ENNReal.ofReal ‖S‖ := by
  have hS_herm : S.IsHermitian := isHermitian_of_isSymm hS
  let U : Matrix (Fin n) (Fin n) ℝ := (hS_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_mem : U ∈ unitaryGroup (Fin n) ℝ := hS_herm.eigenvectorUnitary.prop
  let φ : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ :=
    RingHom.mapMatrix Complex.ofRealHom
  let UC : Matrix (Fin n) (Fin n) ℂ := φ U
  have hUC_star : star UC = φ (star U) := by ext i j; simp [UC, φ, star_eq_conjTranspose]
  have hUC_mem : UC ∈ unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff']
    rw [hUC_star, ← map_mul, Unitary.star_mul_self_of_mem hU_mem, map_one]
  let UC_u : unitaryGroup (Fin n) ℂ := ⟨UC, hUC_mem⟩
  have hSC_diag : S.map Complex.ofReal =
      (UC_u : Matrix (Fin n) (Fin n) ℂ) *
        diagonal (fun i ↦ (hS_herm.eigenvalues i : ℂ)) *
        star (UC_u : Matrix (Fin n) (Fin n) ℂ) := by
    change φ S = UC * diagonal (fun i ↦ (hS_herm.eigenvalues i : ℂ)) * star UC
    have hspec : S = U * diagonal hS_herm.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hS_herm.spectral_theorem
    conv_lhs => rw [hspec]
    rw [map_mul, map_mul, hUC_star]
    congr 2; ext i j; by_cases hij : i = j <;> simp [φ, hij]
  have hnorm_eq : ‖S.map Complex.ofReal‖ = ‖S‖ := by
    rw [hS_herm.l2_opNorm_eq_norm_eigenvalues, hSC_diag, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
    simp only [Pi.norm_def]
    congr 2; funext i; apply NNReal.eq; simp
  have hSA : IsSelfAdjoint (S.map Complex.ofReal) := isHermitian_map_ofReal_iff.mpr hS
  rw [hSA.spectralRadius_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, hnorm_eq]

/-- For symmetric `H`, the complex spectral radius of `ocaIterMatrix (lam • 1) H` equals
`ENNReal.ofReal ‖ocaIterMatrix (lam • 1) H‖` in the `L²` operator norm. -/
theorem spectralRadius_ocaIterMatrix_smul_one_eq_ofReal_norm {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (lam : ℝ) :
    spectralRadius ℂ ((ocaIterMatrix (lam • 1) H).map Complex.ofReal) =
      ENNReal.ofReal ‖ocaIterMatrix (lam • 1) H‖ :=
  spectralRadius_map_ofReal_eq_ofReal_norm_of_isSymm (isSymm_ocaIterMatrix_smul_one hH lam)

private lemma unitary_conj_inv {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ unitaryGroup (Fin n) ℝ) {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) :
    (U * diagonal d * star U)⁻¹ = U * diagonal (fun i ↦ (d i)⁻¹) * star U := by
  apply Matrix.inv_eq_right_inv
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star U) U, Unitary.star_mul_self_of_mem hU, Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal _) (diagonal _), diagonal_mul_diagonal]
  have hid : (diagonal fun i ↦ d i * (d i)⁻¹) = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [hd]
    · simp [hij]
  rw [hid, Matrix.one_mul, Unitary.mul_star_self_of_mem hU]

private lemma ocaIterMatrix_smul_one_spectral_eq {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) {lam : ℝ} (hdenom : ∀ i : Fin n, lam + hH.eigenvalues i ≠ 0) :
    ocaIterMatrix (lam • 1) H =
      (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        diagonal (fun i ↦ lam / (lam + hH.eigenvalues i)) *
        star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU : U ∈ unitaryGroup (Fin n) ℝ := hH.eigenvectorUnitary.prop
  have hMH_eq : lam • (1 : Matrix (Fin n) (Fin n) ℝ) + H =
      U * diagonal (fun i ↦ lam + hH.eigenvalues i) * star U := by
    have hone : (1 : Matrix (Fin n) (Fin n) ℝ) = U * diagonal (fun _ ↦ (1 : ℝ)) * star U := by
      rw [diagonal_one, Matrix.mul_one, Unitary.mul_star_self_of_mem hU]
    have hspec : H = U * diagonal hH.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
    conv_lhs => rw [hone, hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul, ← Matrix.add_mul,
      ← Matrix.mul_add, ← diagonal_add]
    congr 2; ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [ocaIterMatrix_def, mul_smul_one, hMH_eq, unitary_conj_inv hU hdenom,
    ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
  rfl

private lemma l2_opNorm_ocaIterMatrix_smul_one_eq_norm_div {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) {lam : ℝ} (hdenom : ∀ i : Fin n, lam + hH.eigenvalues i ≠ 0) :
    ‖ocaIterMatrix (lam • 1) H‖ = ‖fun i : Fin n ↦ lam / (lam + hH.eigenvalues i)‖ := by
  rw [ocaIterMatrix_smul_one_spectral_eq hH hdenom, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]

/-- **Monotonicity of `‖ocaIterMatrix (lam • 1) H‖` in `lam`**: for `H.PosDef` and
`0 < lam₁ ≤ lam₂`, `‖ocaIterMatrix (lam₁ • 1) H‖ ≤ ‖ocaIterMatrix (lam₂ • 1) H‖`. -/
theorem l2_opNorm_ocaIterMatrix_smul_one_mono {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hle : lam₁ ≤ lam₂) :
    ‖ocaIterMatrix (lam₁ • 1) H‖ ≤ ‖ocaIterMatrix (lam₂ • 1) H‖ := by
  have hlam₂ : 0 < lam₂ := hlam₁.trans_le hle
  rw [l2_opNorm_ocaIterMatrix_smul_one_eq_norm_div hH.isHermitian
      (fun i ↦ (add_pos hlam₁ (hH.eigenvalues_pos i)).ne'),
    l2_opNorm_ocaIterMatrix_smul_one_eq_norm_div hH.isHermitian
      (fun i ↦ (add_pos hlam₂ (hH.eigenvalues_pos i)).ne')]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
  have hμ := hH.eigenvalues_pos i
  have hpos₁ : 0 ≤ lam₁ / (lam₁ + hH.isHermitian.eigenvalues i) := div_nonneg hlam₁.le (by linarith)
  have hpos₂ : 0 ≤ lam₂ / (lam₂ + hH.isHermitian.eigenvalues i) := div_nonneg hlam₂.le (by linarith)
  have hle_i : lam₁ / (lam₁ + hH.isHermitian.eigenvalues i) ≤
      lam₂ / (lam₂ + hH.isHermitian.eigenvalues i) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  simpa [Real.norm_of_nonneg hpos₁, Real.norm_of_nonneg hpos₂] using
    hle_i.trans ((Real.norm_of_nonneg hpos₂).symm ▸ norm_le_pi_norm
      (fun j : Fin n ↦ lam₂ / (lam₂ + hH.isHermitian.eigenvalues j)) i)

/-- For `H.PosDef` and `0 < lam`, `‖ocaIterMatrix (lam • 1) H‖ < 1`. -/
theorem l2_opNorm_ocaIterMatrix_smul_one_lt_one {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    ‖ocaIterMatrix (lam • 1) H‖ < 1 := by
  rw [l2_opNorm_ocaIterMatrix_smul_one_eq_norm_div hH.isHermitian
    (fun i ↦ (add_pos hlam (hH.eigenvalues_pos i)).ne')]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show (fun i : Fin 0 ↦ lam / (lam + hH.isHermitian.eigenvalues i)) = 0 from
      Subsingleton.elim _ _, norm_zero]
    exact zero_lt_one
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    let w : Fin n → ℝ := fun i ↦ lam / (lam + hH.isHermitian.eigenvalues i)
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin n ↦ ‖w i‖)
    have hsup : ‖w‖ = ‖w i₀‖ := le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
        (Finset.le_sup' (fun j : Fin n ↦ ‖w j‖) (Finset.mem_univ i)).trans_eq hi₀)
      (norm_le_pi_norm w i₀)
    have hμ := hH.eigenvalues_pos i₀
    change ‖w‖ < 1
    rw [hsup, Real.norm_of_nonneg (div_nonneg hlam.le (by linarith)), div_lt_one (by linarith)]
    linarith

/-- **Monotonicity of `spectralRadius` of `ocaIterMatrix (lam • 1) H` in `lam`**: for `H.PosDef`
and `0 < lam₁ ≤ lam₂`, smaller `lam` yields a smaller or equal spectral radius. -/
theorem spectralRadius_ocaIterMatrix_smul_one_mono {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hle : lam₁ ≤ lam₂) :
    spectralRadius ℂ ((ocaIterMatrix (lam₁ • 1) H).map Complex.ofReal) ≤
      spectralRadius ℂ ((ocaIterMatrix (lam₂ • 1) H).map Complex.ofReal) := by
  have hsymm := isSymm_of_isHermitian hH.isHermitian
  rw [spectralRadius_ocaIterMatrix_smul_one_eq_ofReal_norm hsymm lam₁,
    spectralRadius_ocaIterMatrix_smul_one_eq_ofReal_norm hsymm lam₂]
  exact ENNReal.ofReal_le_ofReal (l2_opNorm_ocaIterMatrix_smul_one_mono hH hlam₁ hle)

/-- For `H.PosDef` and `0 < lam`,
`spectralRadius ℂ ((ocaIterMatrix (lam • 1) H).map Complex.ofReal) < 1`. -/
theorem spectralRadius_ocaIterMatrix_smul_one_lt_one {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    spectralRadius ℂ ((ocaIterMatrix (lam • 1) H).map Complex.ofReal) < 1 := by
  rw [spectralRadius_ocaIterMatrix_smul_one_eq_ofReal_norm
    (isSymm_of_isHermitian hH.isHermitian) lam]
  exact ENNReal.ofReal_lt_one.mpr (l2_opNorm_ocaIterMatrix_smul_one_lt_one hH hlam)

/-- **Strict monotonicity of `‖ocaIterMatrix (lam • 1) H‖` in `lam`**: for `0 < n`, `H.PosDef`,
and `0 < lam₁ < lam₂`, `‖ocaIterMatrix (lam₁ • 1) H‖ < ‖ocaIterMatrix (lam₂ • 1) H‖`. -/
theorem l2_opNorm_ocaIterMatrix_smul_one_strictMono {n : ℕ} (hn : 0 < n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlt : lam₁ < lam₂) :
    ‖ocaIterMatrix (lam₁ • 1) H‖ < ‖ocaIterMatrix (lam₂ • 1) H‖ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hlam₂ : 0 < lam₂ := hlam₁.trans hlt
  rw [l2_opNorm_ocaIterMatrix_smul_one_eq_norm_div hH.isHermitian
      (fun i ↦ (add_pos hlam₁ (hH.eigenvalues_pos i)).ne'),
    l2_opNorm_ocaIterMatrix_smul_one_eq_norm_div hH.isHermitian
      (fun i ↦ (add_pos hlam₂ (hH.eigenvalues_pos i)).ne')]
  let v₁ : Fin n → ℝ := fun i ↦ lam₁ / (lam₁ + hH.isHermitian.eigenvalues i)
  let v₂ : Fin n → ℝ := fun i ↦ lam₂ / (lam₂ + hH.isHermitian.eigenvalues i)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin n ↦ ‖v₁ i‖)
  have hsup₁ : ‖v₁‖ = ‖v₁ i₀‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
      (Finset.le_sup' (fun j : Fin n ↦ ‖v₁ j‖) (Finset.mem_univ i)).trans_eq hi₀)
    (norm_le_pi_norm v₁ i₀)
  have hμ := hH.eigenvalues_pos i₀
  have hpos₁ : 0 ≤ v₁ i₀ := div_nonneg hlam₁.le (by linarith)
  have hpos₂ : 0 ≤ v₂ i₀ := div_nonneg hlam₂.le (by linarith)
  have hlt_i₀ : v₁ i₀ < v₂ i₀ := by
    dsimp only [v₁, v₂]; rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  change ‖v₁‖ < ‖v₂‖
  rw [hsup₁, Real.norm_of_nonneg hpos₁]
  exact hlt_i₀.trans_le ((Real.norm_of_nonneg hpos₂).symm ▸ norm_le_pi_norm v₂ i₀)

/-- **Strict monotonicity of `spectralRadius` of `ocaIterMatrix (lam • 1) H` in `lam`**: for
`0 < n`, `H.PosDef`, and `0 < lam₁ < lam₂`,
`spectralRadius ℂ ((ocaIterMatrix (lam₁ • 1) H).map Complex.ofReal) <
spectralRadius ℂ ((ocaIterMatrix (lam₂ • 1) H).map Complex.ofReal)`. -/
theorem spectralRadius_ocaIterMatrix_smul_one_strictMono {n : ℕ} (hn : 0 < n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlt : lam₁ < lam₂) :
    spectralRadius ℂ ((ocaIterMatrix (lam₁ • 1) H).map Complex.ofReal) <
      spectralRadius ℂ ((ocaIterMatrix (lam₂ • 1) H).map Complex.ofReal) := by
  have hsymm := isSymm_of_isHermitian hH.isHermitian
  rw [spectralRadius_ocaIterMatrix_smul_one_eq_ofReal_norm hsymm lam₁,
    spectralRadius_ocaIterMatrix_smul_one_eq_ofReal_norm hsymm lam₂]
  have hnorm_lt := l2_opNorm_ocaIterMatrix_smul_one_strictMono hn hH hlam₁ hlt
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (norm_nonneg _) hnorm_lt)).mpr hnorm_lt

private lemma min_eigenvalue_le_rayleigh {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    Finset.univ.inf' (by simp [Fin.pos_iff_nonempty.mp hn]) hA.eigenvalues ≤
      u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let c : Fin n → ℝ := fun i ↦ ⟪hA.eigenvectorBasis i, u⟫_ℝ
  have hu_sum : u = ∑ i : Fin n, c i • hA.eigenvectorBasis i :=
    (hA.eigenvectorBasis.sum_repr' u).symm
  have hnorm_c : ∑ i : Fin n, ‖c i‖ ^ 2 = 1 := by
    have hinner_u : ⟪u, u⟫_ℝ = ∑ i : Fin n, ‖c i‖ ^ 2 := by
      conv_lhs => rw [hu_sum]
      rw [hA.eigenvectorBasis.orthonormal.inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs, sq]
    rw [real_inner_self_eq_norm_sq, hu, one_pow] at hinner_u
    exact hinner_u.symm
  rw [← inner_toEuclideanLin_eq_dotProduct]
  conv_rhs => rw [hu_sum]
  have hexp := hA.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
  simp only [RCLike.ofReal_real_eq_id] at hexp
  rw [hexp]
  set μ_min := Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues
  calc μ_min = μ_min * ∑ i : Fin n, ‖c i‖ ^ 2 := by rw [hnorm_c, mul_one]
    _ = ∑ i : Fin n, μ_min * ‖c i‖ ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin n, hA.eigenvalues i * ‖c i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le hA.eigenvalues (Finset.mem_univ i)) (sq_nonneg _)


/-- **Scaled-Hessian contraction bound from minimum eigenvalue**: for `0 < n`, `H.PosDef`,
`0 < lam`, `0 < c`, `0 < μ`, and `∀ i, μ ≤ hH.isHermitian.eigenvalues i`,
`‖ocaIterMatrix (lam • 1) (c • H)‖ ≤ lam / (lam + c * μ)`. -/
theorem l2_opNorm_ocaIterMatrix_smul_one_smul_le_of_le_eigenvalues {n : ℕ} (hn : 0 < n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) {lam c μ : ℝ}
    (hlam : 0 < lam) (hc : 0 < c) (hμ : 0 < μ)
    (hle : ∀ i : Fin n, μ ≤ hH.isHermitian.eigenvalues i) :
    ‖ocaIterMatrix (lam • 1) (c • H)‖ ≤ lam / (lam + c * μ) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hcH : (c • H).PosDef := hH.smul hc
  let hHh := hH.isHermitian
  let hcHh := hcH.isHermitian
  rw [l2_opNorm_ocaIterMatrix_smul_one_eq_norm_div hcHh
    (fun i ↦ (add_pos hlam (hcH.eigenvalues_pos i)).ne')]
  refine (pi_norm_le_iff_of_nonneg (div_pos hlam (by positivity)).le).mpr fun i ↦ ?_
  let v : EuclideanSpace ℝ (Fin n) := hcHh.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hcHh.eigenvectorBasis.norm_eq_one i
  have hc_eig : hcHh.eigenvalues i = c * (v.ofLp ⬝ᵥ (H *ᵥ v.ofLp)) := by
    have h1 := congr_arg (fun w ↦ ⟪v, w⟫_ℝ) (hcHh.toEuclideanLin_eigenvectorBasis i)
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one] at h1
    change ⟪v, (c • H).toEuclideanLin v⟫_ℝ = (hcHh.eigenvalues i : ℝ) at h1
    rw [← h1, inner_toEuclideanLin_eq_dotProduct, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hmin_le : μ ≤ Finset.univ.inf' Finset.univ_nonempty hHh.eigenvalues :=
    (Finset.le_inf'_iff _ _).mpr fun j _ ↦ hle j
  have hcm_le : c * μ ≤ hcHh.eigenvalues i := by
    rw [hc_eig]
    exact mul_le_mul_of_nonneg_left
      (hmin_le.trans (min_eigenvalue_le_rayleigh hn hHh v hv_norm)) hc.le
  have hcm_pos : 0 < c * μ := mul_pos hc hμ
  have heig_pos : 0 < hcHh.eigenvalues i := hcH.eigenvalues_pos i
  have hpos_i : 0 ≤ lam / (lam + hcHh.eigenvalues i) := div_nonneg hlam.le (by linarith)
  rw [Real.norm_of_nonneg hpos_i, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma l2_opNorm_inv_le_of_posDef_loewner {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hBA : (B - A).PosSemidef) :
    ‖B⁻¹‖ ≤ ‖A⁻¹‖ := by
  have hB : B.PosDef := by
    rw [show B = A + (B - A) by abel]; exact hA.add_posSemidef hBA
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Subsingleton.elim B⁻¹ 0, Subsingleton.elim A⁻¹ 0]
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    let hAh := hA.isHermitian
    let hBh := hB.isHermitian
    have hinv_norm : ∀ {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef),
        ‖M⁻¹‖ = ‖fun i : Fin n ↦ (hM.isHermitian.eigenvalues i)⁻¹‖ := fun {M} hM ↦ by
      let hMh := hM.isHermitian
      have hM_spec : M = (hMh.eigenvectorUnitary : Matrix _ _ ℝ) *
          diagonal hMh.eigenvalues * star (hMh.eigenvectorUnitary : Matrix _ _ ℝ) := by
        simpa [Unitary.conjStarAlgAut_apply] using hMh.spectral_theorem
      conv_lhs =>
        rw [hM_spec,
          unitary_conj_inv hMh.eigenvectorUnitary.prop (fun i ↦ (hM.eigenvalues_pos i).ne'),
          ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
          l2_opNorm_diagonal]
    rw [hinv_norm hB, hinv_norm hA]
    obtain ⟨i_min, _, hi_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hAh.eigenvalues
    have ha_pos : 0 < hAh.eigenvalues i_min := hA.eigenvalues_pos i_min
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ ?_
    let u : EuclideanSpace ℝ (Fin n) := hBh.eigenvectorBasis j
    have hu_norm : ‖u‖ = 1 := hBh.eigenvectorBasis.norm_eq_one j
    have huBu : u.ofLp ⬝ᵥ (B *ᵥ u.ofLp) = hBh.eigenvalues j := by
      rw [← inner_toEuclideanLin_eq_dotProduct, hBh.toEuclideanLin_eigenvectorBasis j,
        inner_smul_right, real_inner_self_eq_norm_sq, hu_norm]
      simp
    have hAu_le : u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) ≤ hBh.eigenvalues j := by
      have hdiff_nn : 0 ≤ u.ofLp ⬝ᵥ ((B - A) *ᵥ u.ofLp) := hBA.re_dotProduct_nonneg u.ofLp
      rw [sub_mulVec, dotProduct_sub, huBu] at hdiff_nn
      linarith
    have ha_le_b : hAh.eigenvalues i_min ≤ hBh.eigenvalues j := by
      rw [← hi_min]
      exact (min_eigenvalue_le_rayleigh hn hAh u hu_norm).trans hAu_le
    have hb_pos : 0 < hBh.eigenvalues j := ha_pos.trans_le ha_le_b
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le)]
    exact (inv_anti₀ ha_pos ha_le_b).trans
      ((Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le)).symm ▸
        norm_le_pi_norm (fun i : Fin n ↦ (hAh.eigenvalues i)⁻¹) i_min)

private lemma ocaIterMatrix_smul_one_eq_inv_one_add {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    {lam : ℝ} (hlam : lam ≠ 0) (hRH : IsUnit (lam • 1 + H)) :
    ocaIterMatrix (lam • 1) H = (1 + lam⁻¹ • H)⁻¹ := by
  have h1H_eq : lam • ((1 : Matrix (Fin n) (Fin n) ℝ) + lam⁻¹ • H) = lam • 1 + H := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hlam, one_smul]
  have h1H_unit : IsUnit ((1 : Matrix (Fin n) (Fin n) ℝ) + lam⁻¹ • H) := by
    have hu : IsUnit ((lam⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) * (lam • 1 + H)) :=
      (isUnit_iff_exists_inv.mpr ⟨lam • 1, by
        rw [smul_mul_smul_comm, inv_mul_cancel₀ hlam, one_smul, Matrix.one_mul]⟩).mul hRH
    rwa [smul_one_mul, ← h1H_eq, smul_smul, inv_mul_cancel₀ hlam, one_smul] at hu
  have hdetRH := (lam • 1 + H).isUnit_iff_isUnit_det.mp hRH
  have hdet1H := (1 + lam⁻¹ • H).isUnit_iff_isUnit_det.mp h1H_unit
  calc ocaIterMatrix (lam • 1) H = (lam • 1 + H)⁻¹ * (lam • 1) := ocaIterMatrix_def _ _
    _ = (lam • 1 + H)⁻¹ * ((lam • 1 + H) * (1 + lam⁻¹ • H)⁻¹) := by
        rw [← h1H_eq, Matrix.smul_mul, mul_nonsing_inv _ hdet1H]
    _ = ((lam • 1 + H)⁻¹ * (lam • 1 + H)) * (1 + lam⁻¹ • H)⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = (1 + lam⁻¹ • H)⁻¹ := by rw [nonsing_inv_mul _ hdetRH, Matrix.one_mul]

/-- **Joint scalar and Loewner monotonicity of `‖ocaIterMatrix (lam • 1) H‖`**: if
`0 < lam₂ ≤ lam₁`, `H₁.PosDef`, and `(H₂ - H₁).PosSemidef`, then
`‖ocaIterMatrix (lam₂ • 1) H₂‖ ≤ ‖ocaIterMatrix (lam₁ • 1) H₁‖`. -/
theorem l2_opNorm_ocaIterMatrix_smul_one_anti_loewner {n : ℕ}
    {H₁ H₂ : Matrix (Fin n) (Fin n) ℝ} {lam₁ lam₂ : ℝ}
    (hlam₂ : 0 < lam₂) (hle : lam₂ ≤ lam₁) (hH₁ : H₁.PosDef) (hH₁₂ : (H₂ - H₁).PosSemidef) :
    ‖ocaIterMatrix (lam₂ • 1) H₂‖ ≤ ‖ocaIterMatrix (lam₁ • 1) H₁‖ := by
  have hlam₁ : 0 < lam₁ := hlam₂.trans_le hle
  have hH₂ : H₂.PosDef := by rw [show H₂ = H₁ + (H₂ - H₁) by abel]; exact hH₁.add_posSemidef hH₁₂
  rw [ocaIterMatrix_smul_one_eq_inv_one_add hlam₂.ne' ((PosDef.one.smul hlam₂).add hH₂).isUnit,
    ocaIterMatrix_smul_one_eq_inv_one_add hlam₁.ne' ((PosDef.one.smul hlam₁).add hH₁).isUnit]
  have hA : ((1 : Matrix (Fin n) (Fin n) ℝ) + lam₁⁻¹ • H₁).PosDef :=
    PosDef.one.add (hH₁.smul (inv_pos.mpr hlam₁))
  have hdiff : (((1 : Matrix (Fin n) (Fin n) ℝ) + lam₂⁻¹ • H₂) - (1 + lam₁⁻¹ • H₁)).PosSemidef := by
    rw [show ((1 : Matrix (Fin n) (Fin n) ℝ) + lam₂⁻¹ • H₂) - (1 + lam₁⁻¹ • H₁) =
        lam₂⁻¹ • (H₂ - H₁) + (lam₂⁻¹ - lam₁⁻¹) • H₁ by rw [smul_sub, sub_smul]; abel]
    exact (hH₁₂.smul (inv_nonneg.mpr hlam₂.le)).add
      (hH₁.posSemidef.smul (sub_nonneg.mpr (inv_anti₀ hlam₂ hle)))
  exact l2_opNorm_inv_le_of_posDef_loewner hA hdiff

/-- **Joint scalar and Loewner monotonicity of `spectralRadius` of `ocaIterMatrix (lam • 1) H`**:
if `0 < lam₂ ≤ lam₁`, `H₁.PosDef`, and `(H₂ - H₁).PosSemidef`, then
`spectralRadius ℂ ((ocaIterMatrix (lam₂ • 1) H₂).map Complex.ofReal) ≤
spectralRadius ℂ ((ocaIterMatrix (lam₁ • 1) H₁).map Complex.ofReal)`. -/
theorem spectralRadius_ocaIterMatrix_smul_one_anti_loewner {n : ℕ}
    {H₁ H₂ : Matrix (Fin n) (Fin n) ℝ} {lam₁ lam₂ : ℝ}
    (hlam₂ : 0 < lam₂) (hle : lam₂ ≤ lam₁) (hH₁ : H₁.PosDef) (hH₁₂ : (H₂ - H₁).PosSemidef) :
    spectralRadius ℂ ((ocaIterMatrix (lam₂ • 1) H₂).map Complex.ofReal) ≤
      spectralRadius ℂ ((ocaIterMatrix (lam₁ • 1) H₁).map Complex.ofReal) := by
  have hH₂ : H₂.PosDef := by rw [show H₂ = H₁ + (H₂ - H₁) by abel]; exact hH₁.add_posSemidef hH₁₂
  rw [spectralRadius_ocaIterMatrix_smul_one_eq_ofReal_norm
      (isSymm_of_isHermitian hH₂.isHermitian) lam₂,
    spectralRadius_ocaIterMatrix_smul_one_eq_ofReal_norm
      (isSymm_of_isHermitian hH₁.isHermitian) lam₁]
  exact ENNReal.ofReal_le_ofReal (l2_opNorm_ocaIterMatrix_smul_one_anti_loewner hlam₂ hle hH₁ hH₁₂)

/-- **Zero-weight Newton limit (`lam → 0⁺`)**: when `H.PosDef`, for every outer index `k` and
gradient `g`, `ocaStep (lam • 1) H g k` converges to the exact Newton step
`-WithLp.toLp 2 (H⁻¹ *ᵥ g.ofLp)` as `lam → 0⁺`. -/
theorem tendsto_ocaStep_smul_one_nhdsWithin_zero {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) (g : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    Tendsto (fun lam : ℝ ↦ ocaStep (lam • 1) H g k) (𝓝[>] 0)
      (𝓝 (-WithLp.toLp 2 (H⁻¹ *ᵥ g.ofLp))) := by
  have hT_zero : Tendsto (fun lam : ℝ ↦ ocaIterMatrix (lam • 1) H) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hrhs : Tendsto (fun lam : ℝ ↦ lam * ‖H⁻¹‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)).mul_const ‖H⁻¹‖
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrhs
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    have hdiff : ((lam • (1 : Matrix (Fin n) (Fin n) ℝ) + H) - H).PosSemidef := by
      rw [add_sub_cancel_right]; exact (PosDef.one.smul hlam).posSemidef
    rw [ocaIterMatrix_def, mul_smul_one, norm_smul, Real.norm_of_nonneg hlam.le]
    exact mul_le_mul_of_nonneg_left (l2_opNorm_inv_le_of_posDef_loewner hH hdiff) hlam.le
  have hpow_zero : Tendsto (fun lam : ℝ ↦ ocaIterMatrix (lam • 1) H ^ (k + 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow (Nat.succ_ne_zero k)] using hT_zero.pow (k + 1)
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (H⁻¹ *ᵥ g.ofLp)
  let φ : Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (Fin n) :=
    fun M ↦ -(u - Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M u)
  have hφ_cont : Continuous φ := Continuous.neg (continuous_const.sub
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) u).continuous.comp
      Matrix.continuous_toEuclideanCLM))
  have hlim :
      Tendsto (fun lam : ℝ ↦ φ (ocaIterMatrix (lam • 1) H ^ (k + 1))) (𝓝[>] 0) (𝓝 (-u)) := by
    simpa only [Function.comp_def, show φ 0 = -u by simp [φ]] using
      (hφ_cont.tendsto 0).comp hpow_zero
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  rw [ocaStep_def, ocaDir_eq_one_sub_pow_mul_inv ((PosDef.one.smul hlam).add hH).isUnit hH.isUnit]
  ext i
  simp [φ, u, sub_mul, sub_mulVec, mulVec_mulVec]

/-- **Negative-eigenvalue instability boundary (line 334)**: if symmetric `H` is not positive
semidefinite (has a negative eigenvalue) while `0 < lam` is large enough that
`(lam • 1 + H).PosDef`, then
`1 < spectralRadius ℂ ((ocaIterMatrix (lam • 1) H).map Complex.ofReal)`. -/
theorem one_lt_spectralRadius_ocaIterMatrix_smul_one_of_not_posSemidef {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (hnot : ¬ H.PosSemidef)
    {lam : ℝ} (_hlam : 0 < lam) (hRH : (lam • 1 + H).PosDef) :
    1 < spectralRadius ℂ ((ocaIterMatrix (lam • 1) H).map Complex.ofReal) := by
  let hHh := isHermitian_of_isSymm hH
  have hex_neg : ∃ i₀ : Fin n, hHh.eigenvalues i₀ < 0 := by
    by_contra hall; push Not at hall
    exact hnot (hHh.posSemidef_iff_eigenvalues_nonneg.mpr hall)
  obtain ⟨i₀, hμ₀_neg⟩ := hex_neg
  have hdenom_pos : ∀ i : Fin n, 0 < lam + hHh.eigenvalues i := fun i ↦ by
    let v : EuclideanSpace ℝ (Fin n) := hHh.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hHh.eigenvectorBasis.norm_eq_one i
    have hv_ne : v.ofLp ≠ 0 := fun h0 ↦ by
      have : v = 0 := WithLp.ofLp_injective 2 h0
      simp [this] at hv_norm
    have hpos := hRH.re_dotProduct_pos hv_ne
    have hHv : H *ᵥ v.ofLp = hHh.eigenvalues i • v.ofLp := by
      simpa using hHh.mulVec_eigenvectorBasis i
    have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have h1 : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv_norm, one_pow]
      rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
    have heval : v.ofLp ⬝ᵥ ((lam • (1 : Matrix (Fin n) (Fin n) ℝ) + H) *ᵥ v.ofLp) =
        lam + hHh.eigenvalues i := by
      rw [add_mulVec, smul_mulVec, one_mulVec, hHv, dotProduct_add, dotProduct_smul,
        dotProduct_smul, hv_dot, smul_eq_mul, mul_one, smul_eq_mul, mul_one]
    simpa [heval] using hpos
  rw [spectralRadius_ocaIterMatrix_smul_one_eq_ofReal_norm hH lam]
  have hnorm_gt : 1 < ‖ocaIterMatrix (lam • 1) H‖ := by
    rw [l2_opNorm_ocaIterMatrix_smul_one_eq_norm_div hHh (fun i ↦ (hdenom_pos i).ne')]
    have hgt1 : 1 < lam / (lam + hHh.eigenvalues i₀) :=
      (one_lt_div (hdenom_pos i₀)).mpr (by linarith)
    exact hgt1.trans_le ((Real.norm_of_nonneg (zero_lt_one.trans hgt1).le).symm ▸
      norm_le_pi_norm (fun i : Fin n ↦ lam / (lam + hHh.eigenvalues i)) i₀)
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hnorm_gt)).mpr hnorm_gt

end SpectralTheory

end Papers.arxiv_2411_06343
