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
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Papers.arxiv_2411_06343.LevenbergMarquardt
public import Papers.arxiv_2411_06343.ProjectionModel

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Joint Cryo-ET Bundle Adjustment, Occlusion Triangulation, and Zero-Residual Hessian Theory

This module bridges the cryo-ET projection geometry (`Papers.arxiv_2411_06343.ProjectionModel`)
and the Levenberg–Marquardt framework (`Papers.arxiv_2411_06343.LevenbergMarquardt`) for
Hailin Xu, Hongxia Wang, Renmin Han, and Huanshui Zhang, *A novel algorithm for optimizing bundle
adjustment in image sequence alignment* (`arXiv:2411.06343v2`), under standard Lean axioms:

1. **Canonical Euclidean Jacobian & zero-residual Hessian
   (`Papers.arxiv_2411_06343.jacobianMatrix`)**:
   Orthonormal-basis Jacobian `jacobianMatrix φ x`, totalized-value guard, Fréchet/gradient
   identities, exact zero-residual Hessian `∇²Φ(x*) = J(x*)ᵀ J(x*)`, and Gram positive definiteness
   under full column rank (`posDef_gram_jacobianMatrix_of_mulVec_injective`).
2. **Joint `(6m + 3n)` parameter space (`Papers.arxiv_2411_06343.baParamEquiv`,
   `baJointObjective`)**:
   Coordinate equivalences and `ℓ²`-isometry packing `m` cameras and `n` 3D markers, open positive
   scale domain `baPosScaleDomain`, `C^∞` smoothness, Euclidean gradient `J(θ)ᵀ φ(θ)`, and positive
   damping invariance along adaptive Levenberg–Marquardt trajectories.
3. **Visibility-masked multi-view triangulation & occlusion resilience (`baMaskedPointHessian`,
   `baMultiMarkerObjective`, `baMultiMarkerHessian`)**:
   Two-view visible tilt triangulation, positive definiteness under `≤ 30%` invisible projections
   on the 64-view Centriole and 21-view VEEV schedules, exact quadratic form, constant
   `gradHessian`, and unique global minimizer for arbitrary noisy/outlier observations `z`.
4. **Concrete 9D nonlinear joint camera-and-point witness (`cryoJointWitnessObjective`)**:
   Gauge-anchored two-view, four-marker cryo-ET Bundle Adjustment problem in `ℝ⁹` with `C^∞`
   smoothness, zero residual, full-column-rank `16 × 9` Jacobian, and positive-definite `9 × 9`
   exact Hessian at ground truth `cryoJointWitnessStar`.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2411_06343`:

- `jacobianMatrix`, `hasFDerivAt_gradient_nlsObjective_of_eq_zero`,
  `gradHessian_nlsObjective_of_eq_zero`, `posDef_gram_jacobianMatrix_of_mulVec_injective`.
- `baPointPackEquiv`, `baPointPackIsometry`, `baParamEquiv`, `baJointResidual`,
  `baJointObjective`, `baPosScaleDomain`, `contDiffAt_baJointResidual`,
  `contDiffAt_baJointObjective`, `gradient_baJointObjective`, `lmTrajectory_baJoint_mu_pos`.
- `baMaskedPointHessian`, `posDef_baMaskedPointHessian_of_visible_tilt_pair`,
  `posDef_baMaskedPointHessian_centriole_of_invisible_le_thirty_percent`,
  `posDef_baMaskedPointHessian_veev_of_invisible_le_thirty_percent`.
- `baMultiMarkerResidual`, `baMultiMarkerObjective`, `baMultiMarkerHessian`,
  `posDef_baMultiMarkerHessian`, `baMultiMarkerObjective_eq_quadratic`,
  `gradHessian_baMultiMarkerObjective`, `existsUnique_isLeast_baMultiMarkerObjective`.
- `cryoJointWitnessStar`, `cryoJointWitnessResidual`, `cryoJointWitnessObjective`,
  `injective_mulVec_jacobianMatrix_cryoJointWitness`,
  `posDef_gram_jacobianMatrix_cryoJointWitness`,
  `hasFDerivAt_gradient_cryoJointWitnessObjective`.

## Source correspondence

- Section 2.1, Equations (1)–(5) and Algorithm 1 (`arXiv:2411.06343v2`, lines 60–139), and
  Section 3.1, Equations (6)–(10) (`\label{op}`, lines 147–238): `jacobianMatrix`, `baParamEquiv`,
  `baJointResidual`, `baJointObjective`, `gradient_baJointObjective`, `lmTrajectory_baJoint_mu_pos`.
- Section 3.2, Equations (11) and (20)–(22), Algorithms 2–3 (`arXiv:2411.06343v2`, lines 241–390):
  `hasFDerivAt_gradient_nlsObjective_of_eq_zero`,
  `posDef_gram_jacobianMatrix_of_mulVec_injective`, `posDef_baMultiMarkerHessian`,
  `posDef_gram_jacobianMatrix_cryoJointWitness`.
- Section 4.1–4.2 (`arXiv:2411.06343v2`, lines 398–441), occlusion (`≤ 30%` invisible views) and
  noisy/outlier triangulation:
  `posDef_baMaskedPointHessian_centriole_of_invisible_le_thirty_percent`,
  `posDef_baMaskedPointHessian_veev_of_invisible_le_thirty_percent`,
  `existsUnique_isLeast_baMultiMarkerObjective`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Set
open scoped BigOperators ContDiff Gradient InnerProductSpace Topology

namespace Papers.arxiv_2411_06343

/-! ### 1. Canonical Euclidean Jacobian Matrix & Zero-Residual Nonlinear Least-Squares Hessian -/

section JacobianAndHessian

/-- Canonical Euclidean `m × n` Jacobian matrix of a map
`φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)` at `x`, representing `(fderiv ℝ φ x)` in
the standard orthonormal coordinate bases `EuclideanSpace.basisFun`. Defaults to `0` when `φ` is
not Fréchet differentiable at `x`. -/
noncomputable def jacobianMatrix {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  LinearMap.toMatrix
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (fderiv ℝ φ x).toLinearMap

theorem jacobianMatrix_def {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix φ x =
      LinearMap.toMatrix
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
        (fderiv ℝ φ x).toLinearMap :=
  rfl

/-- Applying `Matrix.toEuclideanLin` to `jacobianMatrix φ x` recovers `(fderiv ℝ φ x).toLinearMap`.
-/
@[simp, grind =]
theorem toEuclideanLin_jacobianMatrix {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (jacobianMatrix φ x) = (fderiv ℝ φ x).toLinearMap := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, jacobianMatrix_def, Matrix.toLin_toMatrix]

/-- Continuous linear map form of `toEuclideanLin_jacobianMatrix`. -/
theorem toContinuousLinearMap_jacobianMatrix {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    (Matrix.toEuclideanLin (jacobianMatrix φ x)).toContinuousLinearMap = fderiv ℝ φ x := by
  ext v
  simp

/-- If `φ` has Fréchet derivative `(Matrix.toEuclideanLin J).toContinuousLinearMap` at `x`, then
`jacobianMatrix φ x = J`. -/
theorem jacobianMatrix_eq_of_hasFDerivAt {n m : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {J : Matrix (Fin m) (Fin n) ℝ}
    (hφ : HasFDerivAt φ (Matrix.toEuclideanLin J).toContinuousLinearMap x) :
    jacobianMatrix φ x = J := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_jacobianMatrix, hφ.fderiv]
  rfl

/-- Totalized-value guard: `jacobianMatrix φ x = 0` when `φ` is not differentiable at `x`. -/
theorem jacobianMatrix_eq_zero_of_not_differentiableAt {n m : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : ¬ DifferentiableAt ℝ φ x) :
    jacobianMatrix φ x = 0 := by
  rw [jacobianMatrix_def, fderiv_zero_of_not_differentiableAt hφ,
    ContinuousLinearMap.toLinearMap_zero, map_zero]

/-- When `φ` is Fréchet differentiable at `x`, its Fréchet derivative is represented by
`jacobianMatrix φ x`. -/
theorem hasFDerivAt_jacobianMatrix {n m : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ x) :
    HasFDerivAt φ (Matrix.toEuclideanLin (jacobianMatrix φ x)).toContinuousLinearMap x := by
  rw [toContinuousLinearMap_jacobianMatrix]
  exact hφ.hasFDerivAt

/-- **Euclidean gradient via `jacobianMatrix`.** Whenever `φ` is differentiable at `x`,
`gradient (nlsObjective φ) x = WithLp.toLp 2 ((jacobianMatrix φ x)ᵀ *ᵥ (φ x).ofLp)`. -/
theorem gradient_nlsObjective_eq_jacobianMatrix {n m : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ x) :
    gradient (nlsObjective φ) x =
      WithLp.toLp 2 ((jacobianMatrix φ x)ᵀ *ᵥ (φ x).ofLp) :=
  gradient_nlsObjective (hasFDerivAt_jacobianMatrix hφ)

/-- At any zero-residual point `φ xStar = 0`, the nonlinear least-squares gradient vanishes
unconditionally. -/
theorem gradient_nlsObjective_of_eq_zero {n m : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xStar : EuclideanSpace ℝ (Fin n)} (h0 : φ xStar = 0) :
    gradient (nlsObjective φ) xStar = 0 := by
  have hmin : IsLocalMin (nlsObjective φ) xStar := by
    refine Filter.Eventually.of_forall fun y ↦ ?_
    rw [show nlsObjective φ xStar = 0 from nlsObjective_eq_zero_iff.mpr h0]
    exact nlsObjective_nonneg φ y
  rw [gradient, hmin.fderiv_eq_zero, map_zero]

private lemma adjoint_jacobianMatrix_apply {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) (r : EuclideanSpace ℝ (Fin m)) :
    (fderiv ℝ φ y).adjoint r = WithLp.toLp 2 ((jacobianMatrix φ y)ᵀ *ᵥ r.ofLp) := by
  rw [← toContinuousLinearMap_jacobianMatrix φ y]
  change (Matrix.toEuclideanLin (jacobianMatrix φ y)).adjoint r = _
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  rfl

/-- **Zero-residual exact Hessian Fréchet derivative.** If `φ` is `C²` at `xStar` and has zero
residual `φ xStar = 0`, then `gradient (nlsObjective φ)` is Fréchet differentiable at `xStar` with
exact Gauss–Newton Gram derivative `(jacobianMatrix φ xStar)ᵀ * jacobianMatrix φ xStar`. -/
theorem hasFDerivAt_gradient_nlsObjective_of_eq_zero {n m : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ xStar) (h0 : φ xStar = 0) :
    HasFDerivAt (gradient (nlsObjective φ))
      (Matrix.toEuclideanLin
        ((jacobianMatrix φ xStar)ᵀ * jacobianMatrix φ xStar)).toContinuousLinearMap
      xStar := by
  let X := EuclideanSpace ℝ (Fin n)
  let Y := EuclideanSpace ℝ (Fin m)
  let adjCLM : (X →L[ℝ] Y) →L[ℝ] (Y →L[ℝ] X) :=
    (ContinuousLinearMap.adjoint :
      (X →L[ℝ] Y) ≃ₗᵢ⋆[ℝ] (Y →L[ℝ] X)).toLinearIsometry.toContinuousLinearMap
  have hdiff_ev : ∀ᶠ y in 𝓝 xStar, DifferentiableAt ℝ φ y :=
    (hφ.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hgrad_ev : gradient (nlsObjective φ) =ᶠ[𝓝 xStar]
      fun y ↦ (fderiv ℝ φ y).adjoint (φ y) := by
    refine hdiff_ev.mono fun y hy ↦ ?_
    dsimp only
    rw [gradient_nlsObjective_eq_jacobianMatrix hy, adjoint_jacobianMatrix_apply]
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ φ) xStar :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hadj_diff : HasFDerivAt (fun y ↦ (fderiv ℝ φ y).adjoint)
      (adjCLM.comp (fderiv ℝ (fderiv ℝ φ) xStar)) xStar :=
    adjCLM.hasFDerivAt.comp xStar hfderiv_diff.hasFDerivAt
  have hφ_fderiv : HasFDerivAt φ (fderiv ℝ φ xStar) xStar :=
    (hφ.differentiableAt (by norm_num)).hasFDerivAt
  have hclm := hadj_diff.clm_apply hφ_fderiv
  have hmain : HasFDerivAt (fun y ↦ (fderiv ℝ φ y).adjoint (φ y))
      (Matrix.toEuclideanLin
        ((jacobianMatrix φ xStar)ᵀ * jacobianMatrix φ xStar)).toContinuousLinearMap
      xStar := by
    refine hclm.congr_fderiv ?_
    ext v r
    simp only [h0, map_zero, add_zero, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap']
    rw [adjoint_jacobianMatrix_apply, ← toContinuousLinearMap_jacobianMatrix]
    simp [Matrix.toLpLin_apply]
  exact hmain.congr_of_eventuallyEq hgrad_ev

/-- **Zero-residual exact Hessian operator.** If `φ` is `C²` at `xStar` and `φ xStar = 0`, then
`Optimization.gradHessian (nlsObjective φ) xStar` equals the Gauss–Newton Gram operator. -/
theorem gradHessian_nlsObjective_of_eq_zero {n m : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ xStar) (h0 : φ xStar = 0) :
    Optimization.gradHessian (nlsObjective φ) xStar =
      (Matrix.toEuclideanLin
        ((jacobianMatrix φ xStar)ᵀ * jacobianMatrix φ xStar)).toContinuousLinearMap :=
  Optimization.gradHessian_eq_of_hasFDerivAt (hasFDerivAt_gradient_nlsObjective_of_eq_zero hφ h0)

/-- **Full-column-rank Gram matrix positive definiteness.** Whenever
`(jacobianMatrix φ xStar).mulVec` is injective, the zero-residual Hessian matrix
`(jacobianMatrix φ xStar)ᵀ * jacobianMatrix φ xStar` is positive definite. -/
theorem posDef_gram_jacobianMatrix_of_mulVec_injective {n m : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hinj : Function.Injective (jacobianMatrix φ xStar).mulVec) :
    ((jacobianMatrix φ xStar)ᵀ * jacobianMatrix φ xStar).PosDef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.PosDef.conjTranspose_mul_self (jacobianMatrix φ xStar) hinj

end JacobianAndHessian

/-! ### 2. Joint Cryo-ET Bundle Adjustment Parameter Space `ℝ^(6m + 3n)` & LM Specialization -/

section JointParameterSpace

private def finProdThreeEquiv (n : ℕ) : Fin n × Fin 3 ≃ Fin (3 * n) where
  toFun p := ⟨3 * p.1.val + p.2.val, by omega⟩
  invFun k := (⟨k.val / 3, by omega⟩, ⟨k.val % 3, by omega⟩)
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  right_inv k := Fin.ext (by dsimp; omega)

/-- Canonical linear equivalence packing `n` three-dimensional marker coordinate vectors
`xp : Fin n → EuclideanSpace ℝ (Fin 3)` into a single vector in `EuclideanSpace ℝ (Fin (3 * n))`,
placing coordinate `r : Fin 3` of marker `i : Fin n` at index `3 * i + r`. -/
def baPointPackEquiv (n : ℕ) :
    (Fin n → EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (3 * n)) where
  toFun xp := WithLp.toLp 2 fun k ↦ xp ⟨k.val / 3, by omega⟩ ⟨k.val % 3, by omega⟩
  invFun x i := WithLp.toLp 2 fun r ↦ x ⟨3 * i.val + r.val, by omega⟩
  left_inv xp := by
    ext i r
    change xp ⟨(3 * i.val + r.val) / 3, _⟩ ⟨(3 * i.val + r.val) % 3, _⟩ = xp i r
    rw [show (⟨(3 * i.val + r.val) / 3, by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega),
      show (⟨(3 * i.val + r.val) % 3, by omega⟩ : Fin 3) = r from Fin.ext (by dsimp; omega)]
  right_inv x := by
    ext k
    change x ⟨3 * (k.val / 3) + k.val % 3, _⟩ = x k
    rw [show (⟨3 * (k.val / 3) + k.val % 3, by omega⟩ : Fin (3 * n)) = k from
      Fin.ext (by dsimp; omega)]
  map_add' _ _ := by ext k; simp
  map_smul' _ _ := by ext k; simp

/-- Definitional formula for `Papers.arxiv_2411_06343.baPointPackEquiv`. -/
theorem baPointPackEquiv_def {n : ℕ} (xp : Fin n → EuclideanSpace ℝ (Fin 3)) (k : Fin (3 * n)) :
    baPointPackEquiv n xp k = xp ⟨k.val / 3, by omega⟩ ⟨k.val % 3, by omega⟩ :=
  rfl

@[simp, grind =]
theorem baPointPackEquiv_apply {n : ℕ} (xp : Fin n → EuclideanSpace ℝ (Fin 3))
    (i : Fin n) (r : Fin 3) :
    baPointPackEquiv n xp ⟨3 * i.val + r.val, by omega⟩ = xp i r := by
  rw [baPointPackEquiv_def]
  rw [show (⟨(3 * i.val + r.val) / 3, by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega),
    show (⟨(3 * i.val + r.val) % 3, by omega⟩ : Fin 3) = r from Fin.ext (by dsimp; omega)]

@[simp, grind =]
theorem baPointPackEquiv_symm_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin (3 * n)))
    (i : Fin n) (r : Fin 3) :
    (baPointPackEquiv n).symm x i r = x ⟨3 * i.val + r.val, by omega⟩ :=
  rfl

/-- Sum-of-squared-norms preservation `∑ i, ‖xp i‖² = ‖baPointPackEquiv n xp‖²`. -/
theorem sum_norm_sq_eq_norm_baPointPackEquiv_sq {n : ℕ}
    (xp : Fin n → EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin n, ‖xp i‖ ^ 2) = ‖baPointPackEquiv n xp‖ ^ 2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [← (finProdThreeEquiv n).sum_comp (fun k ↦ (baPointPackEquiv n xp k) ^ 2),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  exact congrArg (· ^ 2) (baPointPackEquiv_apply xp i r).symm

/-- Euclidean `ℓ²`-isometry packing `PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 3))` into
`EuclideanSpace ℝ (Fin (3 * n))`. -/
noncomputable def baPointPackIsometry (n : ℕ) :
    PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 3)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (3 * n)) where
  toLinearEquiv := (WithLp.linearEquiv 2 ℝ (Fin n → EuclideanSpace ℝ (Fin 3))).trans
    (baPointPackEquiv n)
  norm_map' xp := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 3)) xp]
    exact (sum_norm_sq_eq_norm_baPointPackEquiv_sq xp.ofLp).symm

/-- Definitional formula for `Papers.arxiv_2411_06343.baPointPackIsometry`. -/
theorem baPointPackIsometry_def {n : ℕ}
    (xp : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 3))) :
    baPointPackIsometry n xp = baPointPackEquiv n xp.ofLp :=
  rfl

/-- Canonical coordinate equivalence packing `m` six-parameter cryo-ET cameras and `n`
three-dimensional fiducial markers into the joint parameter vector
`θ ∈ EuclideanSpace ℝ (Fin (6 * m + 3 * n))`, placing camera `j` coordinate `c : Fin 6` at
`6 * j + c` and marker `i` coordinate `r : Fin 3` at `6 * m + 3 * i + r`. -/
def baParamEquiv (m n : ℕ) :
    ((Fin m → CameraParams) × (Fin n → EuclideanSpace ℝ (Fin 3))) ≃
      EuclideanSpace ℝ (Fin (6 * m + 3 * n)) where
  toFun p := WithLp.toLp 2 fun k ↦
    if hk : k.val < 6 * m then
      (p.1 ⟨k.val / 6, by omega⟩).toEuclidean ⟨k.val % 6, by omega⟩
    else
      p.2 ⟨(k.val - 6 * m) / 3, by omega⟩ ⟨(k.val - 6 * m) % 3, by omega⟩
  invFun θ :=
    (fun j ↦ CameraParams.ofEuclidean (WithLp.toLp 2 fun c ↦
        θ ⟨6 * j.val + c.val, by omega⟩),
     fun i ↦ WithLp.toLp 2 fun r ↦
        θ ⟨6 * m + 3 * i.val + r.val, by omega⟩)
  left_inv p := by
    rcases p with ⟨xc, xp⟩
    refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ ?_)
    · have hcam : (WithLp.toLp 2 fun c : Fin 6 ↦
          (if hk : 6 * j.val + c.val < 6 * m then
            (xc ⟨(6 * j.val + c.val) / 6, by omega⟩).toEuclidean
              ⟨(6 * j.val + c.val) % 6, by omega⟩
          else
            xp ⟨(6 * j.val + c.val - 6 * m) / 3, by omega⟩
              ⟨(6 * j.val + c.val - 6 * m) % 3, by omega⟩)) = (xc j).toEuclidean := by
        ext c
        change (if hk : 6 * j.val + c.val < 6 * m then _ else _) = (xc j).toEuclidean c
        rw [dite_eq_left_of_eq_true (eq_true (by omega)),
          show (⟨(6 * j.val + c.val) / 6, by omega⟩ : Fin m) = j from Fin.ext (by dsimp; omega),
          show (⟨(6 * j.val + c.val) % 6, by omega⟩ : Fin 6) = c from Fin.ext (by dsimp; omega)]
      dsimp only
      rw [hcam, CameraParams.ofEuclidean_toEuclidean]
    · ext r
      change (if hk : 6 * m + 3 * i.val + r.val < 6 * m then _ else _) = xp i r
      rw [dite_eq_right_of_eq_false (eq_false (by omega)),
        show (⟨(6 * m + 3 * i.val + r.val - 6 * m) / 3, by omega⟩ : Fin n) = i from
          Fin.ext (by dsimp; omega),
        show (⟨(6 * m + 3 * i.val + r.val - 6 * m) % 3, by omega⟩ : Fin 3) = r from
          Fin.ext (by dsimp; omega)]
  right_inv θ := by
    ext k; dsimp only
    by_cases hk : k.val < 6 * m
    · change (if h : k.val < 6 * m then _ else _) = θ k
      rw [dite_eq_left_of_eq_true (eq_true hk), CameraParams.toEuclidean_ofEuclidean]
      exact congrArg θ (Fin.ext (by dsimp; omega))
    · change (if h : k.val < 6 * m then _ else _) = θ k
      rw [dite_eq_right_of_eq_false (eq_false hk)]
      exact congrArg θ (Fin.ext (by dsimp; omega))

/-- Definitional formula for `Papers.arxiv_2411_06343.baParamEquiv`. -/
theorem baParamEquiv_def {m n : ℕ}
    (p : (Fin m → CameraParams) × (Fin n → EuclideanSpace ℝ (Fin 3)))
    (k : Fin (6 * m + 3 * n)) :
    baParamEquiv m n p k =
      if hk : k.val < 6 * m then
        (p.1 ⟨k.val / 6, by omega⟩).toEuclidean ⟨k.val % 6, by omega⟩
      else
        p.2 ⟨(k.val - 6 * m) / 3, by omega⟩ ⟨(k.val - 6 * m) % 3, by omega⟩ :=
  rfl

@[simp, grind =]
theorem baParamEquiv_apply_camera {m n : ℕ}
    (xc : Fin m → CameraParams) (xp : Fin n → EuclideanSpace ℝ (Fin 3))
    (j : Fin m) (c : Fin 6) :
    baParamEquiv m n (xc, xp) ⟨6 * j.val + c.val, by omega⟩ = (xc j).toEuclidean c := by
  rw [baParamEquiv_def]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true (by omega)),
    show (⟨(6 * j.val + c.val) / 6, by omega⟩ : Fin m) = j from Fin.ext (by dsimp; omega),
    show (⟨(6 * j.val + c.val) % 6, by omega⟩ : Fin 6) = c from Fin.ext (by dsimp; omega)]

@[simp, grind =]
theorem baParamEquiv_apply_point {m n : ℕ}
    (xc : Fin m → CameraParams) (xp : Fin n → EuclideanSpace ℝ (Fin 3))
    (i : Fin n) (r : Fin 3) :
    baParamEquiv m n (xc, xp) ⟨6 * m + 3 * i.val + r.val, by omega⟩ = xp i r := by
  rw [baParamEquiv_def]
  dsimp only
  rw [dite_eq_right_of_eq_false (eq_false (by omega)),
    show (⟨(6 * m + 3 * i.val + r.val - 6 * m) / 3, by omega⟩ : Fin n) = i from
      Fin.ext (by dsimp; omega),
    show (⟨(6 * m + 3 * i.val + r.val - 6 * m) % 3, by omega⟩ : Fin 3) = r from
      Fin.ext (by dsimp; omega)]

@[simp, grind =]
theorem baParamEquiv_symm_camera {m n : ℕ}
    (θ : EuclideanSpace ℝ (Fin (6 * m + 3 * n))) (j : Fin m) :
    ((baParamEquiv m n).symm θ).1 j =
      CameraParams.ofEuclidean (WithLp.toLp 2 fun c : Fin 6 ↦
        θ ⟨6 * j.val + c.val, by omega⟩) :=
  rfl

@[simp, grind =]
theorem baParamEquiv_symm_point {m n : ℕ}
    (θ : EuclideanSpace ℝ (Fin (6 * m + 3 * n))) (i : Fin n) :
    ((baParamEquiv m n).symm θ).2 i =
      WithLp.toLp 2 fun r : Fin 3 ↦ θ ⟨6 * m + 3 * i.val + r.val, by omega⟩ :=
  rfl

/-- Stacked `2 m n`-dimensional joint residual map `φ(θ)` on the full `(6m + 3n)`-dimensional
camera-and-marker parameter space. -/
noncomputable def baJointResidual {n m : ℕ}
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2)) (δ : Fin n → Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin (6 * m + 3 * n))) :
    EuclideanSpace ℝ (Fin (n * m * 2)) :=
  baResidualVec z δ ((baParamEquiv m n).symm θ).1 ((baParamEquiv m n).symm θ).2

theorem baJointResidual_def {n m : ℕ}
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2)) (δ : Fin n → Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin (6 * m + 3 * n))) :
    baJointResidual z δ θ =
      baResidualVec z δ ((baParamEquiv m n).symm θ).1 ((baParamEquiv m n).symm θ).2 :=
  rfl

/-- Joint cryo-ET Bundle Adjustment objective `Φ(θ)` on `EuclideanSpace ℝ (Fin (6 * m + 3 * n))`.
-/
noncomputable def baJointObjective {n m : ℕ}
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2)) (δ : Fin n → Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin (6 * m + 3 * n))) : ℝ :=
  baCost z δ ((baParamEquiv m n).symm θ).1 ((baParamEquiv m n).symm θ).2

theorem baJointObjective_def {n m : ℕ}
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2)) (δ : Fin n → Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin (6 * m + 3 * n))) :
    baJointObjective z δ θ =
      baCost z δ ((baParamEquiv m n).symm θ).1 ((baParamEquiv m n).symm θ).2 :=
  rfl

/-- Under a `{0, 1}` visibility mask `δ`, the nonlinear least-squares objective
`nlsObjective (baJointResidual z δ)` coincides identically with `baJointObjective z δ`. -/
theorem nlsObjective_baJointResidual {n m : ℕ}
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2)) {δ : Fin n → Fin m → ℝ}
    (hδ : IsVisibilityMask δ) (θ : EuclideanSpace ℝ (Fin (6 * m + 3 * n))) :
    nlsObjective (baJointResidual z δ) θ = baJointObjective z δ θ := by
  rw [nlsObjective_def, baJointResidual_def, baJointObjective_def,
    half_norm_baResidualVec_sq_eq_baCost z hδ]

/-- Open physical domain of joint parameter vectors `θ ∈ ℝ^(6m + 3n)` in which every camera view
`j : Fin m` has strictly positive image scale `s_j > 0`. -/
def baPosScaleDomain (m n : ℕ) : Set (EuclideanSpace ℝ (Fin (6 * m + 3 * n))) :=
  {θ | ∀ j : Fin m, 0 < (((baParamEquiv m n).symm θ).1 j).s}

theorem baPosScaleDomain_def (m n : ℕ) :
    baPosScaleDomain m n =
      {θ | ∀ j : Fin m, 0 < (((baParamEquiv m n).symm θ).1 j).s} :=
  rfl

@[simp, grind =]
theorem mem_baPosScaleDomain_iff {m n : ℕ} {θ : EuclideanSpace ℝ (Fin (6 * m + 3 * n))} :
    θ ∈ baPosScaleDomain m n ↔ ∀ j : Fin m, 0 < θ ⟨6 * j.val, by omega⟩ := by
  simp [baPosScaleDomain_def]

/-- `baPosScaleDomain m n` is an open subset of `EuclideanSpace ℝ (Fin (6 * m + 3 * n))`. -/
theorem isOpen_baPosScaleDomain (m n : ℕ) : IsOpen (baPosScaleDomain m n) := by
  have heq : baPosScaleDomain m n =
      ⋂ j : Fin m, {θ : EuclideanSpace ℝ (Fin (6 * m + 3 * n)) |
        0 < θ ⟨6 * j.val, by omega⟩} := by
    ext θ
    simp
  rw [heq]
  refine isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const ?_
  fun_prop

/-- Smoothness (`ContDiffAt ℝ ⊤`) of the joint Bundle Adjustment residual vector `baJointResidual`
at every parameter vector `θ ∈ baPosScaleDomain m n`. -/
theorem contDiffAt_baJointResidual {n m : ℕ}
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2)) (δ : Fin n → Fin m → ℝ)
    {θ : EuclideanSpace ℝ (Fin (6 * m + 3 * n))} (hθ : θ ∈ baPosScaleDomain m n) :
    ContDiffAt ℝ ⊤ (baJointResidual z δ) θ := by
  refine contDiffAt_piLp' 2 fun k ↦ ?_
  obtain ⟨⟨⟨i, j⟩, r⟩, rfl⟩ := (baResidualIndexEquiv n m).surjective k
  let camExtract : EuclideanSpace ℝ (Fin (6 * m + 3 * n)) → EuclideanSpace ℝ (Fin 6) :=
    fun η ↦ WithLp.toLp 2 fun c : Fin 6 ↦ η ⟨6 * j.val + c.val, by omega⟩
  let ptExtract : EuclideanSpace ℝ (Fin (6 * m + 3 * n)) → EuclideanSpace ℝ (Fin 3) :=
    fun η ↦ WithLp.toLp 2 fun s : Fin 3 ↦ η ⟨6 * m + 3 * i.val + s.val, by omega⟩
  have hk_eq : (fun η ↦ baJointResidual z δ η (baResidualIndexEquiv n m ((i, j), r))) =
      fun η ↦ δ i j * (z i j r -
        (cryoProject (CameraParams.ofEuclidean (camExtract η)) (ptExtract η)) r) := by
    ext η
    rw [baJointResidual_def, baResidualVec_apply_equiv, reprojError_apply,
      baParamEquiv_symm_camera, baParamEquiv_symm_point]
  rw [hk_eq]
  have hs : camExtract θ 0 ≠ 0 := (mem_baPosScaleDomain_iff.mp hθ j).ne'
  have hcam_smooth : ContDiff ℝ ⊤ camExtract :=
    contDiff_piLp' 2 fun c ↦
      contDiff_piLp_apply (p := 2) (i := (⟨6 * j.val + c.val, by omega⟩ : Fin (6 * m + 3 * n)))
  have hpt_smooth : ContDiff ℝ ⊤ ptExtract :=
    contDiff_piLp' 2 fun s ↦
      contDiff_piLp_apply (p := 2)
        (i := (⟨6 * m + 3 * i.val + s.val, by omega⟩ : Fin (6 * m + 3 * n)))
  let pairMap : EuclideanSpace ℝ (Fin (6 * m + 3 * n)) →
      EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 3) :=
    fun η ↦ (camExtract η, ptExtract η)
  have hpair : ContDiffAt ℝ ⊤ pairMap θ :=
    hcam_smooth.contDiffAt.prodMk hpt_smooth.contDiffAt
  have hproj : ContDiffAt ℝ ⊤
      ((fun q : EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 3) ↦
        cryoProject (CameraParams.ofEuclidean q.1) q.2) ∘ pairMap) θ :=
    ContDiffAt.comp θ (contDiffAt_cryoProject (camExtract θ) (ptExtract θ) hs) hpair
  have hcoord : ContDiffAt ℝ ⊤
      (fun η ↦ (cryoProject (CameraParams.ofEuclidean (camExtract η)) (ptExtract η)) r) θ :=
    (contDiffAt_piLp 2).mp hproj r
  exact contDiffAt_const.mul (contDiffAt_const.sub hcoord)

/-- Smoothness (`ContDiffAt ℝ ⊤`) of the joint Bundle Adjustment cost `baJointObjective` at every
`θ ∈ baPosScaleDomain m n` under a `{0, 1}` visibility mask `δ`. -/
theorem contDiffAt_baJointObjective {n m : ℕ}
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2)) {δ : Fin n → Fin m → ℝ}
    (hδ : IsVisibilityMask δ) {θ : EuclideanSpace ℝ (Fin (6 * m + 3 * n))}
    (hθ : θ ∈ baPosScaleDomain m n) :
    ContDiffAt ℝ ⊤ (baJointObjective z δ) θ := by
  have heq : baJointObjective z δ = fun η ↦
      (1 / 2 : ℝ) * ∑ k : Fin (n * m * 2), (baJointResidual z δ η k) ^ 2 := by
    ext η
    rw [← nlsObjective_baJointResidual z hδ η, nlsObjective_eq_half_sum_sq]
  rw [heq]
  refine contDiffAt_const.mul (ContDiffAt.sum fun k _ ↦ ?_)
  have hk : ContDiffAt ℝ ⊤ (fun η ↦ baJointResidual z δ η k) θ :=
    (contDiffAt_piLp 2).mp (contDiffAt_baJointResidual z δ hθ) k
  exact hk.pow 2

/-- **Euclidean gradient of the joint Bundle Adjustment objective.** Under a `{0, 1}` visibility
mask `δ` and positive camera scales `θ ∈ baPosScaleDomain m n`,
`gradient (baJointObjective z δ) θ = J(θ)ᵀ φ(θ)`. -/
theorem gradient_baJointObjective {n m : ℕ}
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2)) {δ : Fin n → Fin m → ℝ}
    (hδ : IsVisibilityMask δ) {θ : EuclideanSpace ℝ (Fin (6 * m + 3 * n))}
    (hθ : θ ∈ baPosScaleDomain m n) :
    gradient (baJointObjective z δ) θ =
      WithLp.toLp 2
        ((jacobianMatrix (baJointResidual z δ) θ)ᵀ *ᵥ (baJointResidual z δ θ).ofLp) := by
  have heq : baJointObjective z δ = nlsObjective (baJointResidual z δ) :=
    funext (fun η ↦ (nlsObjective_baJointResidual z hδ η).symm)
  rw [heq]
  exact gradient_nlsObjective_eq_jacobianMatrix
    ((contDiffAt_baJointResidual z δ hθ).differentiableAt (by simp))

/-- Every iterate of the adaptive Levenberg–Marquardt trajectory on the joint cryo-ET Bundle
Adjustment residual with canonical Jacobian `jacobianMatrix (baJointResidual z δ)` preserves a
strictly positive damping parameter `0 < μ_k` whenever `0 < μ₀`. -/
theorem lmTrajectory_baJoint_mu_pos {n m : ℕ}
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2)) (δ : Fin n → Fin m → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin (6 * m + 3 * n))) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (k : ℕ) :
    0 < (lmTrajectory (baJointResidual z δ) (jacobianMatrix (baJointResidual z δ)) θ₀ μ₀ k).μ :=
  lmTrajectory_mu_pos (baJointResidual z δ) (jacobianMatrix (baJointResidual z δ)) θ₀ hμ₀ k

end JointParameterSpace

/-! ### 3. Visibility-Masked Multi-View Triangulation & Section 4.1–4.2 Occlusion Theory -/

section MaskedTriangulation

/-- Visibility-masked `3 × 3` multi-view normal matrix `∑_j δ_{ij} A_jᵀ A_j` governing 3D
triangulation of fiducial marker `i` from `m` cryo-ET projections under visibility mask `δ`. -/
noncomputable def baMaskedPointHessian {n m : ℕ} (δ : Fin n → Fin m → ℝ)
    (xc : Fin m → CameraParams) (i : Fin n) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ j : Fin m, δ i j • ((baCameraLinear (xc j))ᵀ * baCameraLinear (xc j))

theorem baMaskedPointHessian_def {n m : ℕ} (δ : Fin n → Fin m → ℝ)
    (xc : Fin m → CameraParams) (i : Fin n) :
    baMaskedPointHessian δ xc i =
      ∑ j : Fin m, δ i j • ((baCameraLinear (xc j))ᵀ * baCameraLinear (xc j)) :=
  rfl

/-- Under full visibility (`δ = 1`), `baMaskedPointHessian` coincides with `baPointHessian`. -/
@[simp, grind =]
theorem baMaskedPointHessian_const_one {n m : ℕ} (xc : Fin m → CameraParams) (i : Fin n) :
    baMaskedPointHessian (fun (_ : Fin n) (_ : Fin m) ↦ (1 : ℝ)) xc i = baPointHessian xc := by
  simp [baMaskedPointHessian_def, baPointHessian_def]

/-- `baMaskedPointHessian` is symmetric for any real weight mask `δ`. -/
theorem isSymm_baMaskedPointHessian {n m : ℕ} (δ : Fin n → Fin m → ℝ)
    (xc : Fin m → CameraParams) (i : Fin n) :
    (baMaskedPointHessian δ xc i).IsSymm := by
  rw [Matrix.IsSymm, baMaskedPointHessian_def, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.transpose_smul, Matrix.transpose_mul]

/-- Under a `{0, 1}` visibility mask `δ`, `baMaskedPointHessian δ xc i` is positive semidefinite. -/
theorem posSemidef_baMaskedPointHessian {n m : ℕ} {δ : Fin n → Fin m → ℝ}
    (hδ : IsVisibilityMask δ) (xc : Fin m → CameraParams) (i : Fin n) :
    (baMaskedPointHessian δ xc i).PosSemidef := by
  rw [baMaskedPointHessian_def]
  refine Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_
  have hpsd : ((baCameraLinear (xc j))ᵀ * baCameraLinear (xc j)).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (baCameraLinear (xc j))
  exact hpsd.smul (hδ.nonneg i j)

private lemma mulVec_baMaskedPointHessian_eq_zero_iff {n m : ℕ} {δ : Fin n → Fin m → ℝ}
    (hδ : IsVisibilityMask δ) (xc : Fin m → CameraParams) (i : Fin n) (v : Fin 3 → ℝ) :
    baMaskedPointHessian δ xc i *ᵥ v = 0 ↔
      ∀ j : Fin m, δ i j = 1 → baCameraLinear (xc j) *ᵥ v = 0 := by
  rw [← (posSemidef_baMaskedPointHessian hδ xc i).dotProduct_mulVec_zero_iff]
  have hquad : star v ⬝ᵥ (baMaskedPointHessian δ xc i *ᵥ v) =
      ∑ j : Fin m, δ i j * ((baCameraLinear (xc j) *ᵥ v) ⬝ᵥ (baCameraLinear (xc j) *ᵥ v)) := by
    simp only [baMaskedPointHessian_def, star_trivial, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hquad, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hδ.nonneg i j) (by
    simpa only [star_trivial] using dotProduct_self_star_nonneg (baCameraLinear (xc j) *ᵥ v))]
  refine ⟨fun h j hj1 ↦ ?_, fun h j _ ↦ ?_⟩
  · have hj := h j (Finset.mem_univ j)
    rw [hj1, one_mul, dotProduct_self_eq_zero] at hj
    exact hj
  · rcases hδ i j with hj0 | hj1
    · simp [hj0]
    · simp [hj1, h j hj1]

/-- **Visibility-masked two-view cryo-ET tilt triangulation theorem.** If marker `i` is visible
(`δ i j₁ = 1` and `δ i j₂ = 1`) in two views with nonzero scales, zero `α` angles, and
`sin (β₁ - β₂) ≠ 0`, then `baMaskedPointHessian δ xc i` is positive definite. -/
theorem posDef_baMaskedPointHessian_of_visible_tilt_pair {n m : ℕ}
    {δ : Fin n → Fin m → ℝ} (hδ : IsVisibilityMask δ)
    {xc : Fin m → CameraParams} {i : Fin n} {j₁ j₂ : Fin m}
    (hvis₁ : δ i j₁ = 1) (hvis₂ : δ i j₂ = 1)
    (hs₁ : (xc j₁).s ≠ 0) (hs₂ : (xc j₂).s ≠ 0)
    (hα₁ : (xc j₁).α = 0) (hα₂ : (xc j₂).α = 0)
    (hβ : Real.sin ((xc j₁).β - (xc j₂).β) ≠ 0) :
    (baMaskedPointHessian δ xc i).PosDef := by
  rw [Matrix.posDef_iff_posSemidef_and_mulVec_injective]
  refine ⟨posSemidef_baMaskedPointHessian hδ xc i, fun v₁ v₂ hv ↦ ?_⟩
  set v := v₁ - v₂
  have hv0 : baMaskedPointHessian δ xc i *ᵥ v = 0 := by
    simp only [v, Matrix.mulVec_sub, hv, sub_self]
  rw [mulVec_baMaskedPointHessian_eq_zero_iff hδ xc i v] at hv0
  let pairCam : Fin 2 → CameraParams := ![xc j₁, xc j₂]
  have hpair_pd : (baPointHessian pairCam).PosDef :=
    posDef_baPointHessian_of_tilt_pair (xc := pairCam) (j₁ := 0) (j₂ := 1)
      hs₁ hs₂ hα₁ hα₂ hβ
  have hpair_zero : baPointHessian pairCam *ᵥ v = 0 := by
    rw [baPointHessian_def, Fin.sum_univ_two, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    dsimp only [pairCam, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hv0 j₁ hvis₁, hv0 j₂ hvis₂, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
  have hv_eq_zero : v = 0 := hpair_pd.mulVec_injective (by simpa using hpair_zero)
  exact sub_eq_zero.mp hv_eq_zero

/-- Pairwise tilt non-collinearity on the 64-projection Centriole cryo-ET dataset: any two distinct
views `j₁ ≠ j₂` satisfy `sin (β_{j₁} - β_{j₂}) ≠ 0`. -/
theorem sin_sub_centrioleUnitCameras_ne_zero {j₁ j₂ : Fin 64} (hne : j₁ ≠ j₂) :
    Real.sin ((centrioleUnitCameras j₁).β - (centrioleUnitCameras j₂).β) ≠ 0 := by
  have hj1 : (j₁ : ℝ) < 64 := by exact_mod_cast j₁.isLt
  have hj2 : (j₂ : ℝ) < 64 := by exact_mod_cast j₂.isLt
  have hj1_nn : (0 : ℝ) ≤ j₁ := Nat.cast_nonneg _
  have hj2_nn : (0 : ℝ) ≤ j₂ := Nat.cast_nonneg _
  have hval_ne : (j₁ : ℝ) ≠ (j₂ : ℝ) := by exact_mod_cast Fin.val_ne_of_ne hne
  have hΔ : (centrioleUnitCameras j₁).β - (centrioleUnitCameras j₂).β =
      (2 * ((j₁ : ℝ) - (j₂ : ℝ)) / 180) * Real.pi := by
    simp only [centrioleUnitCameras_β, centrioleTiltDeg_def]; ring
  have hpi := Real.pi_pos
  exact mt (Real.sin_eq_zero_iff_of_lt_of_lt (by rw [hΔ]; nlinarith) (by rw [hΔ]; nlinarith)).mp
    (by rw [hΔ]; intro h0; exact hval_ne (sub_eq_zero.mp (by nlinarith)))

/-- Pairwise tilt non-collinearity on the 21-projection VEEV cryo-ET dataset: any two distinct
views `j₁ ≠ j₂` satisfy `sin (β_{j₁} - β_{j₂}) ≠ 0`. -/
theorem sin_sub_veevUnitCameras_ne_zero {j₁ j₂ : Fin 21} (hne : j₁ ≠ j₂) :
    Real.sin ((veevUnitCameras j₁).β - (veevUnitCameras j₂).β) ≠ 0 := by
  have hj1 : (j₁ : ℝ) < 21 := by exact_mod_cast j₁.isLt
  have hj2 : (j₂ : ℝ) < 21 := by exact_mod_cast j₂.isLt
  have hj1_nn : (0 : ℝ) ≤ j₁ := Nat.cast_nonneg _
  have hj2_nn : (0 : ℝ) ≤ j₂ := Nat.cast_nonneg _
  have hval_ne : (j₁ : ℝ) ≠ (j₂ : ℝ) := by exact_mod_cast Fin.val_ne_of_ne hne
  have hΔ : (veevUnitCameras j₁).β - (veevUnitCameras j₂).β =
      (5 * ((j₁ : ℝ) - (j₂ : ℝ)) / 180) * Real.pi := by
    simp only [veevUnitCameras_β, veevTiltDeg_def]; ring
  have hpi := Real.pi_pos
  exact mt (Real.sin_eq_zero_iff_of_lt_of_lt (by rw [hΔ]; nlinarith) (by rw [hΔ]; nlinarith)).mp
    (by rw [hΔ]; intro h0; exact hval_ne (sub_eq_zero.mp (by nlinarith)))

/-- On the 64-view Centriole tilt schedule, any `{0, 1}` visibility mask `δ` leaving at least `2`
visible projections for marker `i` yields a positive definite normal matrix
`baMaskedPointHessian δ centrioleUnitCameras i`. -/
theorem posDef_baMaskedPointHessian_centriole_of_two_visible {n : ℕ}
    {δ : Fin n → Fin 64 → ℝ} (hδ : IsVisibilityMask δ) {i : Fin n}
    (hvis : 2 ≤ (Finset.univ.filter (fun j : Fin 64 ↦ δ i j = 1)).card) :
    (baMaskedPointHessian δ centrioleUnitCameras i).PosDef := by
  have h1lt : 1 < (Finset.univ.filter (fun j : Fin 64 ↦ δ i j = 1)).card := by omega
  obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp h1lt
  rw [Finset.mem_filter] at hj₁ hj₂
  exact posDef_baMaskedPointHessian_of_visible_tilt_pair hδ hj₁.2 hj₂.2
    one_ne_zero one_ne_zero rfl rfl (sin_sub_centrioleUnitCameras_ne_zero hne)

/-- On the 21-view VEEV tilt schedule, any `{0, 1}` visibility mask `δ` leaving at least `2`
visible projections for marker `i` yields a positive definite normal matrix
`baMaskedPointHessian δ veevUnitCameras i`. -/
theorem posDef_baMaskedPointHessian_veev_of_two_visible {n : ℕ}
    {δ : Fin n → Fin 21 → ℝ} (hδ : IsVisibilityMask δ) {i : Fin n}
    (hvis : 2 ≤ (Finset.univ.filter (fun j : Fin 21 ↦ δ i j = 1)).card) :
    (baMaskedPointHessian δ veevUnitCameras i).PosDef := by
  have h1lt : 1 < (Finset.univ.filter (fun j : Fin 21 ↦ δ i j = 1)).card := by omega
  obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp h1lt
  rw [Finset.mem_filter] at hj₁ hj₂
  exact posDef_baMaskedPointHessian_of_visible_tilt_pair hδ hj₁.2 hj₂.2
    one_ne_zero one_ne_zero rfl rfl (sin_sub_veevUnitCameras_ne_zero hne)

private lemma card_visible_add_card_invisible {n m : ℕ} {δ : Fin n → Fin m → ℝ}
    (hδ : IsVisibilityMask δ) (i : Fin n) :
    (Finset.univ.filter (fun j : Fin m ↦ δ i j = 1)).card +
      (Finset.univ.filter (fun j : Fin m ↦ δ i j = 0)).card = m := by
  have hcompl : Finset.univ.filter (fun j : Fin m ↦ δ i j = 0) =
      Finset.univ.filter (fun j : Fin m ↦ ¬ (δ i j = 1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hδ i j with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  rw [hcompl, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

/-- **Occlusion resilience under ≤ 30% invisible projections (Centriole, `m = 64`).** When at most
`30%` of the 64 Centriole projections are invisible (`card {j | δ i j = 0} ≤ (3 * 64) / 10`), at
least 45 views remain visible and `baMaskedPointHessian δ centrioleUnitCameras i` is positive
definite. -/
theorem posDef_baMaskedPointHessian_centriole_of_invisible_le_thirty_percent {n : ℕ}
    {δ : Fin n → Fin 64 → ℝ} (hδ : IsVisibilityMask δ) {i : Fin n}
    (hocc : (Finset.univ.filter (fun j : Fin 64 ↦ δ i j = 0)).card ≤ (3 * 64) / 10) :
    (baMaskedPointHessian δ centrioleUnitCameras i).PosDef := by
  have hsum := card_visible_add_card_invisible hδ i
  exact posDef_baMaskedPointHessian_centriole_of_two_visible hδ (by omega)

/-- **Occlusion resilience under ≤ 30% invisible projections (VEEV, `m = 21`).** When at most `30%`
of the 21 VEEV projections are invisible (`card {j | δ i j = 0} ≤ (3 * 21) / 10`), at least 15
views remain visible and `baMaskedPointHessian δ veevUnitCameras i` is positive definite. -/
theorem posDef_baMaskedPointHessian_veev_of_invisible_le_thirty_percent {n : ℕ}
    {δ : Fin n → Fin 21 → ℝ} (hδ : IsVisibilityMask δ) {i : Fin n}
    (hocc : (Finset.univ.filter (fun j : Fin 21 ↦ δ i j = 0)).card ≤ (3 * 21) / 10) :
    (baMaskedPointHessian δ veevUnitCameras i).PosDef := by
  have hsum := card_visible_add_card_invisible hδ i
  exact posDef_baMaskedPointHessian_veev_of_two_visible hδ (by omega)

/-- Stacked `2 m n`-dimensional multi-marker residual vector for fixed cameras `xc` as a function of
the packed `3n`-dimensional marker vector `x ∈ EuclideanSpace ℝ (Fin (3 * n))`. -/
noncomputable def baMultiMarkerResidual {n m : ℕ}
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2)) (δ : Fin n → Fin m → ℝ)
    (xc : Fin m → CameraParams) (x : EuclideanSpace ℝ (Fin (3 * n))) :
    EuclideanSpace ℝ (Fin (n * m * 2)) :=
  baResidualVec z δ xc ((baPointPackEquiv n).symm x)

theorem baMultiMarkerResidual_def {n m : ℕ}
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2)) (δ : Fin n → Fin m → ℝ)
    (xc : Fin m → CameraParams) (x : EuclideanSpace ℝ (Fin (3 * n))) :
    baMultiMarkerResidual z δ xc x = baResidualVec z δ xc ((baPointPackEquiv n).symm x) :=
  rfl

/-- Multi-marker Bundle Adjustment objective on `EuclideanSpace ℝ (Fin (3 * n))` for fixed camera
parameters `xc`. -/
noncomputable def baMultiMarkerObjective {n m : ℕ}
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2)) (δ : Fin n → Fin m → ℝ)
    (xc : Fin m → CameraParams) (x : EuclideanSpace ℝ (Fin (3 * n))) : ℝ :=
  baCost z δ xc ((baPointPackEquiv n).symm x)

theorem baMultiMarkerObjective_def {n m : ℕ}
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2)) (δ : Fin n → Fin m → ℝ)
    (xc : Fin m → CameraParams) (x : EuclideanSpace ℝ (Fin (3 * n))) :
    baMultiMarkerObjective z δ xc x = baCost z δ xc ((baPointPackEquiv n).symm x) :=
  rfl

/-- Under a `{0, 1}` visibility mask `δ`, `nlsObjective (baMultiMarkerResidual z δ xc)` coincides
with `baMultiMarkerObjective z δ xc`. -/
theorem nlsObjective_baMultiMarkerResidual {n m : ℕ}
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2)) {δ : Fin n → Fin m → ℝ}
    (hδ : IsVisibilityMask δ) (xc : Fin m → CameraParams)
    (x : EuclideanSpace ℝ (Fin (3 * n))) :
    nlsObjective (baMultiMarkerResidual z δ xc) x = baMultiMarkerObjective z δ xc x := by
  rw [nlsObjective_def, baMultiMarkerResidual_def, baMultiMarkerObjective_def,
    half_norm_baResidualVec_sq_eq_baCost z hδ]

/-- Global smoothness (`ContDiff ℝ ⊤`) of `baMultiMarkerObjective` on `EuclideanSpace ℝ (Fin (3*n))`
for any observations `z`, mask `δ`, and fixed camera parameters `xc`. -/
theorem contDiff_baMultiMarkerObjective {n m : ℕ}
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2)) (δ : Fin n → Fin m → ℝ)
    (xc : Fin m → CameraParams) :
    ContDiff ℝ ⊤ (baMultiMarkerObjective z δ xc) := by
  have heq : baMultiMarkerObjective z δ xc = fun x ↦
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin m,
        ((z i j 0 - cryoProject (xc j) ((baPointPackEquiv n).symm x i) 0) ^ 2 +
          (z i j 1 - cryoProject (xc j) ((baPointPackEquiv n).symm x i) 1) ^ 2) * δ i j := by
    ext x
    rw [baMultiMarkerObjective_def, baCost_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, reprojError_apply, reprojError_apply]
  rw [heq]
  refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_)
  let ptExtract : EuclideanSpace ℝ (Fin (3 * n)) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ (baPointPackEquiv n).symm x i
  have hpt : ContDiff ℝ ⊤ ptExtract :=
    contDiff_piLp' 2 fun r ↦
      contDiff_piLp_apply (p := 2) (i := (⟨3 * i.val + r.val, by omega⟩ : Fin (3 * n)))
  have hproj : ContDiff ℝ ⊤ (fun x ↦ cryoProject (xc j) (ptExtract x)) :=
    (contDiff_cryoProject (xc j)).comp hpt
  have h0 : ContDiff ℝ ⊤ (fun x ↦ cryoProject (xc j) (ptExtract x) 0) :=
    (contDiff_piLp 2).mp hproj 0
  have h1 : ContDiff ℝ ⊤ (fun x ↦ cryoProject (xc j) (ptExtract x) 1) :=
    (contDiff_piLp 2).mp hproj 1
  exact (((contDiff_const.sub h0).pow 2).add ((contDiff_const.sub h1).pow 2)).mul contDiff_const

/-- Block-diagonal `(3n) × (3n)` multi-marker Hessian matrix placing the `3 × 3` block
`baMaskedPointHessian δ xc i` on the `i`-th diagonal block (`k / 3 = l / 3 = i`). -/
noncomputable def baMultiMarkerHessian {n m : ℕ} (δ : Fin n → Fin m → ℝ)
    (xc : Fin m → CameraParams) : Matrix (Fin (3 * n)) (Fin (3 * n)) ℝ :=
  Matrix.of fun k l ↦
    if k.val / 3 = l.val / 3 then
      baMaskedPointHessian δ xc ⟨k.val / 3, by omega⟩ ⟨k.val % 3, by omega⟩ ⟨l.val % 3, by omega⟩
    else 0

theorem baMultiMarkerHessian_def {n m : ℕ} (δ : Fin n → Fin m → ℝ)
    (xc : Fin m → CameraParams) :
    baMultiMarkerHessian δ xc = Matrix.of fun k l ↦
      if k.val / 3 = l.val / 3 then
        baMaskedPointHessian δ xc ⟨k.val / 3, by omega⟩ ⟨k.val % 3, by omega⟩ ⟨l.val % 3, by omega⟩
      else 0 :=
  rfl

/-- Applying `baMultiMarkerHessian δ xc` to a packed `3n`-vector applies each `3 × 3` block
`baMaskedPointHessian δ xc i` independently to marker `i`. -/
theorem mulVec_baMultiMarkerHessian_eq_pack {n m : ℕ} (δ : Fin n → Fin m → ℝ)
    (xc : Fin m → CameraParams) (x : EuclideanSpace ℝ (Fin (3 * n))) :
    baMultiMarkerHessian δ xc *ᵥ x.ofLp =
      (baPointPackEquiv n fun i ↦
        Matrix.toEuclideanLin (baMaskedPointHessian δ xc i)
          ((baPointPackEquiv n).symm x i)).ofLp := by
  ext k
  let i : Fin n := ⟨k.val / 3, by omega⟩
  let r : Fin 3 := ⟨k.val % 3, by omega⟩
  have hk : k = ⟨3 * i.val + r.val, by omega⟩ := Fin.ext (by dsimp [i, r]; omega)
  rw [hk]
  change (baMultiMarkerHessian δ xc *ᵥ x.ofLp) ⟨3 * i.val + r.val, by omega⟩ =
    baPointPackEquiv n (fun i' ↦
      Matrix.toEuclideanLin (baMaskedPointHessian δ xc i') ((baPointPackEquiv n).symm x i'))
      ⟨3 * i.val + r.val, by omega⟩
  rw [baPointPackEquiv_apply]
  simp only [Matrix.mulVec, dotProduct]
  rw [← (finProdThreeEquiv n).sum_comp, Fintype.sum_prod_type]
  have hsum_i :
      (∑ i' : Fin n, ∑ s : Fin 3,
        baMultiMarkerHessian δ xc ⟨3 * i.val + r.val, by omega⟩ (finProdThreeEquiv n (i', s)) *
          x.ofLp (finProdThreeEquiv n (i', s))) =
      ∑ s : Fin 3,
        baMultiMarkerHessian δ xc ⟨3 * i.val + r.val, by omega⟩ (finProdThreeEquiv n (i, s)) *
          x.ofLp (finProdThreeEquiv n (i, s)) := by
    refine Finset.sum_eq_single i (fun i' _ hi' ↦ Finset.sum_eq_zero fun s _ ↦ ?_)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)
    have hdiv_ne : (3 * i.val + r.val) / 3 ≠ (finProdThreeEquiv n (i', s)).val / 3 := fun hdiv ↦
      hi' (Fin.ext (by dsimp [finProdThreeEquiv] at hdiv; omega))
    simp [baMultiMarkerHessian_def, hdiv_ne]
  rw [hsum_i]
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hdiv_eq : (3 * i.val + r.val) / 3 = (finProdThreeEquiv n (i, s)).val / 3 := by
    dsimp [finProdThreeEquiv]; omega
  have hi_eq : (⟨(3 * i.val + r.val) / 3, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
  have hr_eq : (⟨(3 * i.val + r.val) % 3, by omega⟩ : Fin 3) = r := Fin.ext (by dsimp; omega)
  have hs_eq : (⟨(finProdThreeEquiv n (i, s)).val % 3, by omega⟩ : Fin 3) = s :=
    Fin.ext (by dsimp [finProdThreeEquiv]; omega)
  dsimp only [baMultiMarkerHessian, Matrix.of_apply]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hdiv_eq h, hi_eq, hr_eq, hs_eq]
  rfl

private lemma dotProduct_baMultiMarkerHessian_eq_sum {n m : ℕ} (δ : Fin n → Fin m → ℝ)
    (xc : Fin m → CameraParams) (u v : EuclideanSpace ℝ (Fin (3 * n))) :
    u.ofLp ⬝ᵥ (baMultiMarkerHessian δ xc *ᵥ v.ofLp) =
      ∑ i : Fin n, ((baPointPackEquiv n).symm u i).ofLp ⬝ᵥ
        (baMaskedPointHessian δ xc i *ᵥ ((baPointPackEquiv n).symm v i).ofLp) := by
  rw [mulVec_baMultiMarkerHessian_eq_pack]
  simp only [dotProduct]
  rw [← (finProdThreeEquiv n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  change u ⟨3 * i.val + r.val, by omega⟩ *
      baPointPackEquiv n (fun i' ↦
        Matrix.toEuclideanLin (baMaskedPointHessian δ xc i') ((baPointPackEquiv n).symm v i'))
        ⟨3 * i.val + r.val, by omega⟩ = _
  rw [baPointPackEquiv_apply]
  rfl

/-- Symmetry of the block-diagonal multi-marker Hessian matrix `baMultiMarkerHessian δ xc`. -/
theorem isSymm_baMultiMarkerHessian {n m : ℕ} (δ : Fin n → Fin m → ℝ)
    (xc : Fin m → CameraParams) :
    (baMultiMarkerHessian δ xc).IsSymm := by
  ext k l
  simp only [Matrix.transpose_apply, baMultiMarkerHessian_def, Matrix.of_apply]
  by_cases hkl : l.val / 3 = k.val / 3
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkl h,
      ite_eq_left_iff.mpr fun h ↦ absurd hkl.symm h]
    have hi : (⟨l.val / 3, by omega⟩ : Fin n) = ⟨k.val / 3, by omega⟩ := Fin.ext hkl
    rw [hi]
    exact Matrix.IsSymm.apply (isSymm_baMaskedPointHessian δ xc ⟨k.val / 3, by omega⟩) _ _
  · have hkl' : k.val / 3 ≠ l.val / 3 := fun h ↦ hkl h.symm
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkl,
      ite_eq_right_iff.mpr fun h ↦ absurd h hkl']

/-- **Block-diagonal positive-definiteness theorem.** `baMultiMarkerHessian δ xc` is positive
definite whenever each marker's masked `3 × 3` point Hessian `baMaskedPointHessian δ xc i` is
positive definite. -/
theorem posDef_baMultiMarkerHessian {n m : ℕ} {δ : Fin n → Fin m → ℝ}
    {xc : Fin m → CameraParams} (hpd : ∀ i : Fin n, (baMaskedPointHessian δ xc i).PosDef) :
    (baMultiMarkerHessian δ xc).PosDef := by
  have hherm : (baMultiMarkerHessian δ xc).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_baMultiMarkerHessian δ xc
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun v hv ↦ ?_
  let x : EuclideanSpace ℝ (Fin (3 * n)) := WithLp.toLp 2 v
  have hx_ne : (baPointPackEquiv n).symm x ≠ 0 := by
    intro h0
    have hx0 : x = 0 := (baPointPackEquiv n).symm.injective (by simpa using h0)
    exact hv (congr_arg WithLp.ofLp hx0)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx_ne
  have hi₀_ofLp : ((baPointPackEquiv n).symm x i₀).ofLp ≠ 0 := fun h ↦
    hi₀ (WithLp.ofLp_injective 2 h)
  have hsum : star v ⬝ᵥ (baMultiMarkerHessian δ xc *ᵥ v) =
      ∑ i : Fin n, ((baPointPackEquiv n).symm x i).ofLp ⬝ᵥ
        (baMaskedPointHessian δ xc i *ᵥ ((baPointPackEquiv n).symm x i).ofLp) := by
    simpa only [star_trivial] using dotProduct_baMultiMarkerHessian_eq_sum δ xc x x
  rw [hsum]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · simpa only [star_trivial] using
      (hpd i).posSemidef.dotProduct_mulVec_nonneg ((baPointPackEquiv n).symm x i).ofLp
  · simpa only [star_trivial] using (hpd i₀).dotProduct_mulVec_pos hi₀_ofLp

/-- Effective 2D translation-adjusted observation `z_{ij} + R_{γ_j}⁻¹ t_j` for marker `i` in view
`j`, making `reprojError (z i j) (xc j) (xp i) = baEffectiveObs z xc i j - A_j xp_i`. -/
noncomputable def baEffectiveObs {n m : ℕ}
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2)) (xc : Fin m → CameraParams)
    (i : Fin n) (j : Fin m) : EuclideanSpace ℝ (Fin 2) :=
  z i j + Matrix.toEuclideanLin (rotGamma (xc j).γ)⁻¹ (xc j).translationVec

theorem baEffectiveObs_def {n m : ℕ}
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2)) (xc : Fin m → CameraParams)
    (i : Fin n) (j : Fin m) :
    baEffectiveObs z xc i j =
      z i j + Matrix.toEuclideanLin (rotGamma (xc j).γ)⁻¹ (xc j).translationVec :=
  rfl

private lemma reprojError_eq_baEffectiveObs_sub {n m : ℕ}
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2)) (xc : Fin m → CameraParams)
    (i : Fin n) (j : Fin m) (p : EuclideanSpace ℝ (Fin 3)) :
    reprojError (z i j) (xc j) p =
      baEffectiveObs z xc i j - Matrix.toEuclideanLin (baCameraLinear (xc j)) p := by
  rw [reprojError_def, cryoProject_eq_baCameraLinear, baEffectiveObs_def]
  abel

/-- Right-hand-side `3n`-dimensional normal-equation vector packing
`∑_j δ_{ij} A_jᵀ (z_{ij} + R_{γ_j}⁻¹ t_j)` across all `n` markers. -/
noncomputable def baMultiMarkerRHS {n m : ℕ}
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2)) (δ : Fin n → Fin m → ℝ)
    (xc : Fin m → CameraParams) : EuclideanSpace ℝ (Fin (3 * n)) :=
  baPointPackEquiv n fun i ↦
    WithLp.toLp 2 (∑ j : Fin m,
      δ i j • ((baCameraLinear (xc j))ᵀ *ᵥ (baEffectiveObs z xc i j).ofLp))

theorem baMultiMarkerRHS_def {n m : ℕ}
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2)) (δ : Fin n → Fin m → ℝ)
    (xc : Fin m → CameraParams) :
    baMultiMarkerRHS z δ xc =
      baPointPackEquiv n fun i ↦
        WithLp.toLp 2 (∑ j : Fin m,
          δ i j • ((baCameraLinear (xc j))ᵀ *ᵥ (baEffectiveObs z xc i j).ofLp)) :=
  rfl

/-- **Exact quadratic representation of `baMultiMarkerObjective` with constant Hessian.** For any
observations `z` (including Gaussian noise and outliers), weights `δ`, and fixed cameras `xc`,
`baMultiMarkerObjective` is an exact quadratic function on `ℝ^(3n)` with Hessian matrix
`baMultiMarkerHessian δ xc`. -/
theorem baMultiMarkerObjective_eq_quadratic {n m : ℕ}
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2)) (δ : Fin n → Fin m → ℝ)
    (xc : Fin m → CameraParams) (x : EuclideanSpace ℝ (Fin (3 * n))) :
    baMultiMarkerObjective z δ xc x =
      baMultiMarkerObjective z δ xc 0 - (baMultiMarkerRHS z δ xc).ofLp ⬝ᵥ x.ofLp +
        (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (baMultiMarkerHessian δ xc *ᵥ x.ofLp)) := by
  have h0 : baMultiMarkerObjective z δ xc 0 =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin m, ‖baEffectiveObs z xc i j‖ ^ 2 * δ i j := by
    rw [baMultiMarkerObjective_def, map_zero, baCost_def]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Pi.zero_apply, reprojError_eq_baEffectiveObs_sub, map_zero, sub_zero]
  have hrhs : (baMultiMarkerRHS z δ xc).ofLp ⬝ᵥ x.ofLp =
      ∑ i : Fin n, ∑ j : Fin m,
        δ i j * ⟪baEffectiveObs z xc i j,
          Matrix.toEuclideanLin (baCameraLinear (xc j)) ((baPointPackEquiv n).symm x i)⟫_ℝ := by
    simp only [dotProduct]
    rw [← (finProdThreeEquiv n).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpack : ∑ r : Fin 3,
        (baMultiMarkerRHS z δ xc).ofLp (finProdThreeEquiv n (i, r)) *
          x.ofLp (finProdThreeEquiv n (i, r)) =
        (∑ j : Fin m, δ i j • ((baCameraLinear (xc j))ᵀ *ᵥ (baEffectiveObs z xc i j).ofLp)) ⬝ᵥ
          ((baPointPackEquiv n).symm x i).ofLp := by
      simp only [dotProduct]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      have he : finProdThreeEquiv n (i, r) = ⟨3 * i.val + r.val, by omega⟩ := rfl
      rw [he, baMultiMarkerRHS_def]
      change baPointPackEquiv n _ ⟨3 * i.val + r.val, by omega⟩ * _ = _
      rw [baPointPackEquiv_apply]; rfl
    rw [hpack, sum_dotProduct]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_dotProduct, smul_eq_mul]; congr 1
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
      Matrix.toLpLin_apply]
  have hquad : x.ofLp ⬝ᵥ (baMultiMarkerHessian δ xc *ᵥ x.ofLp) =
      ∑ i : Fin n, ∑ j : Fin m,
        δ i j * ‖Matrix.toEuclideanLin (baCameraLinear (xc j))
          ((baPointPackEquiv n).symm x i)‖ ^ 2 := by
    rw [dotProduct_baMultiMarkerHessian_eq_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [baMaskedPointHessian_def, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; congr 1
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      EuclideanSpace.real_norm_sq_eq]
    simp only [Matrix.toLpLin_apply, dotProduct, sq]
  rw [baMultiMarkerObjective_def, baCost_def, h0, hrhs, hquad]
  have hexpand : ∑ i : Fin n, ∑ j : Fin m,
      ‖reprojError (z i j) (xc j) ((baPointPackEquiv n).symm x i)‖ ^ 2 * δ i j =
      ∑ i : Fin n, ∑ j : Fin m, (‖baEffectiveObs z xc i j‖ ^ 2 * δ i j -
        2 * (δ i j * ⟪baEffectiveObs z xc i j,
          Matrix.toEuclideanLin (baCameraLinear (xc j)) ((baPointPackEquiv n).symm x i)⟫_ℝ) +
        δ i j * ‖Matrix.toEuclideanLin (baCameraLinear (xc j))
          ((baPointPackEquiv n).symm x i)‖ ^ 2) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [reprojError_eq_baEffectiveObs_sub, norm_sub_sq_real]; ring
  rw [hexpand]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

/-- Constant gradient Hessian `Optimization.gradHessian (baMultiMarkerObjective z δ xc) x` equal to
`Matrix.toEuclideanLin (baMultiMarkerHessian δ xc)` at every `x ∈ ℝ^(3n)`. -/
theorem gradHessian_baMultiMarkerObjective {n m : ℕ}
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2)) (δ : Fin n → Fin m → ℝ)
    (xc : Fin m → CameraParams) (x : EuclideanSpace ℝ (Fin (3 * n))) :
    Optimization.gradHessian (baMultiMarkerObjective z δ xc) x =
      (Matrix.toEuclideanLin (baMultiMarkerHessian δ xc)).toContinuousLinearMap := by
  let B := (Matrix.toEuclideanLin (baMultiMarkerHessian δ xc)).toContinuousLinearMap
  let g : EuclideanSpace ℝ (Fin (3 * n)) := -(baMultiMarkerRHS z δ xc)
  have hB_symm : (B : EuclideanSpace ℝ (Fin (3 * n)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (3 * n))).IsSymmetric := fun u v ↦ by
    change ⟪Matrix.toEuclideanLin (baMultiMarkerHessian δ xc) u, v⟫_ℝ =
      ⟪u, Matrix.toEuclideanLin (baMultiMarkerHessian δ xc) v⟫_ℝ
    have h1 : ⟪Matrix.toEuclideanLin (baMultiMarkerHessian δ xc) u, v⟫_ℝ =
        v.ofLp ⬝ᵥ (baMultiMarkerHessian δ xc *ᵥ u.ofLp) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        dotProduct]
    have h2 : ⟪u, Matrix.toEuclideanLin (baMultiMarkerHessian δ xc) v⟫_ℝ =
        (baMultiMarkerHessian δ xc *ᵥ v.ofLp) ⬝ᵥ u.ofLp := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        dotProduct]
    rw [h1, h2, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
      (isSymm_baMultiMarkerHessian δ xc).eq]
  have heq : baMultiMarkerObjective z δ xc =
      Optimization.quadraticModel (baMultiMarkerObjective z δ xc 0) g B 0 := by
    ext y; rw [baMultiMarkerObjective_eq_quadratic, Optimization.quadraticModel_def, sub_zero]
    have hinner1 : ⟪g, y⟫_ℝ = -((baMultiMarkerRHS z δ xc).ofLp ⬝ᵥ y.ofLp) := by
      simp only [g, inner_neg_left, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
    have hinner2 : ⟪y, B y⟫_ℝ = y.ofLp ⬝ᵥ (baMultiMarkerHessian δ xc *ᵥ y.ofLp) := by
      simp only [B, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hinner1, hinner2]; ring
  rw [heq, Optimization.gradHessian_quadraticModel _ _ hB_symm]

/-- **Unique global multi-marker triangulated minimizer under arbitrary observations and noise.**
Whenever every marker's masked `3 × 3` normal matrix `baMaskedPointHessian δ xc i` is positive
definite, `baMultiMarkerObjective z δ xc` admits a unique global minimizer
`x* = (baMultiMarkerHessian δ xc)⁻¹ *ᵥ (baMultiMarkerRHS z δ xc)` for arbitrary (possibly noisy or
outlier-corrupted) 2D observations `z`. -/
theorem existsUnique_isLeast_baMultiMarkerObjective {n m : ℕ}
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2)) {δ : Fin n → Fin m → ℝ}
    {xc : Fin m → CameraParams} (hpd : ∀ i : Fin n, (baMaskedPointHessian δ xc i).PosDef) :
    ∃! xStar : EuclideanSpace ℝ (Fin (3 * n)),
      ∀ x : EuclideanSpace ℝ (Fin (3 * n)),
        baMultiMarkerObjective z δ xc xStar ≤ baMultiMarkerObjective z δ xc x := by
  let H := baMultiMarkerHessian δ xc
  have hH_pd : H.PosDef := posDef_baMultiMarkerHessian hpd
  have hH_symm : H.IsSymm := isSymm_baMultiMarkerHessian δ xc
  have hH_det : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH_pd.isUnit
  let b := (baMultiMarkerRHS z δ xc).ofLp
  let xStar : EuclideanSpace ℝ (Fin (3 * n)) := WithLp.toLp 2 (H⁻¹ *ᵥ b)
  have hHxStar : H *ᵥ xStar.ofLp = b := by
    change H *ᵥ (H⁻¹ *ᵥ b) = b
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hH_det, Matrix.one_mulVec]
  have hexcess (x : EuclideanSpace ℝ (Fin (3 * n))) :
      baMultiMarkerObjective z δ xc x - baMultiMarkerObjective z δ xc xStar =
        (1 / 2 : ℝ) * ((x - xStar).ofLp ⬝ᵥ (H *ᵥ (x - xStar).ofLp)) := by
    set d := (x - xStar).ofLp
    have hx : x.ofLp = xStar.ofLp + d := by simp [d]
    have hsym_dot : xStar.ofLp ⬝ᵥ (H *ᵥ d) = d ⬝ᵥ (H *ᵥ xStar.ofLp) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hH_symm.eq, dotProduct_comm]
    rw [baMultiMarkerObjective_eq_quadratic z δ xc x,
      baMultiMarkerObjective_eq_quadratic z δ xc xStar]
    change (baMultiMarkerObjective z δ xc 0 - b ⬝ᵥ x.ofLp +
        (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (H *ᵥ x.ofLp))) -
      (baMultiMarkerObjective z δ xc 0 - b ⬝ᵥ xStar.ofLp +
        (1 / 2 : ℝ) * (xStar.ofLp ⬝ᵥ (H *ᵥ xStar.ofLp))) = _
    rw [hx, dotProduct_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      hsym_dot, hHxStar, dotProduct_comm d b]; ring
  refine ⟨xStar, fun x ↦ ?_, fun y hy ↦ ?_⟩
  · have hnn : 0 ≤ (x - xStar).ofLp ⬝ᵥ (H *ᵥ (x - xStar).ofLp) := by
      simpa only [star_trivial] using hH_pd.posSemidef.dotProduct_mulVec_nonneg (x - xStar).ofLp
    linarith [hexcess x]
  · by_contra hne
    have hd_ne : (y - xStar).ofLp ≠ 0 := fun h0 ↦
      hne (sub_eq_zero.mp (WithLp.ofLp_injective 2 h0))
    have hpos : 0 < (y - xStar).ofLp ⬝ᵥ (H *ᵥ (y - xStar).ofLp) := by
      simpa only [star_trivial] using hH_pd.dotProduct_mulVec_pos hd_ne
    linarith [hy xStar, hexcess y]

end MaskedTriangulation

/-! ### 4. Concrete 9D Nonlinear Joint Camera-and-Point Cryo-ET Bundle Adjustment Witness -/

section CryoJointWitness

/-- Ground-truth 9D joint parameter vector `θ* = (1, 0, 0, 0, 0, 0, 1, 2, 3)ᵀ` packing the
6D unanchored camera `xc₂* = ⟨1, 0, 0, 0, 0, 0⟩` and the 3D unanchored 4th fiducial marker
`p₃* = (1, 2, 3)ᵀ`. -/
def cryoJointWitnessStar : EuclideanSpace ℝ (Fin 9) :=
  WithLp.toLp 2 ![1, 0, 0, 0, 0, 0, 1, 2, 3]

theorem cryoJointWitnessStar_def :
    cryoJointWitnessStar = WithLp.toLp 2 ![1, 0, 0, 0, 0, 0, 1, 2, 3] :=
  rfl

/-- Two-view camera family parameterized by `θ ∈ ℝ⁹`: view `0` is gauge-anchored at
`⟨1, 0, π / 2, 0, 0, 0⟩` (`90°` tilt) and view `1` is parameterized by `θ₀..θ₅`. -/
noncomputable def cryoJointWitnessCameras (θ : EuclideanSpace ℝ (Fin 9)) : Fin 2 → CameraParams
  | ⟨0, _⟩ => { s := 1, α := 0, β := Real.pi / 2, γ := 0, t₀ := 0, t₁ := 0 }
  | ⟨1, _⟩ => { s := θ 0, α := θ 1, β := θ 2, γ := θ 3, t₀ := θ 4, t₁ := θ 5 }

theorem cryoJointWitnessCameras_zero (θ : EuclideanSpace ℝ (Fin 9)) :
    cryoJointWitnessCameras θ 0 =
      { s := 1, α := 0, β := Real.pi / 2, γ := 0, t₀ := 0, t₁ := 0 } := rfl

theorem cryoJointWitnessCameras_one (θ : EuclideanSpace ℝ (Fin 9)) :
    cryoJointWitnessCameras θ 1 =
      { s := θ 0, α := θ 1, β := θ 2, γ := θ 3, t₀ := θ 4, t₁ := θ 5 } := rfl

/-- Four-marker 3D configuration parameterized by `θ ∈ ℝ⁹`: markers `0, 1, 2` are gauge-fixing
reference markers `(0, 0, 0)`, `(1, 0, 0)`, `(0, 0, 1)` and marker `3` is free in `ℝ³` via
`(θ₆, θ₇, θ₈)`. -/
def cryoJointWitnessPoints (θ : EuclideanSpace ℝ (Fin 9)) :
    Fin 4 → EuclideanSpace ℝ (Fin 3)
  | ⟨0, _⟩ => WithLp.toLp 2 ![0, 0, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![1, 0, 0]
  | ⟨2, _⟩ => WithLp.toLp 2 ![0, 0, 1]
  | ⟨3, _⟩ => WithLp.toLp 2 ![θ 6, θ 7, θ 8]

theorem cryoJointWitnessPoints_three (θ : EuclideanSpace ℝ (Fin 9)) :
    cryoJointWitnessPoints θ 3 = WithLp.toLp 2 ![θ 6, θ 7, θ 8] := rfl

/-- Exact noiseless 2D cryo-ET image observations `z_{ij} = h(xc_j*, xp_i*)` generated by the
ground-truth 9D configuration `cryoJointWitnessStar`. -/
noncomputable def cryoJointWitnessObs (i : Fin 4) (j : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  cryoProject (cryoJointWitnessCameras cryoJointWitnessStar j)
    (cryoJointWitnessPoints cryoJointWitnessStar i)

theorem cryoJointWitnessObs_def (i : Fin 4) (j : Fin 2) :
    cryoJointWitnessObs i j =
      cryoProject (cryoJointWitnessCameras cryoJointWitnessStar j)
        (cryoJointWitnessPoints cryoJointWitnessStar i) :=
  rfl

/-- Full 16-dimensional nonlinear cryo-ET Bundle Adjustment residual vector
`φ : EuclideanSpace ℝ (Fin 9) → EuclideanSpace ℝ (Fin (4 * 2 * 2))` across all `n = 4` markers and
`m = 2` tilt views. -/
noncomputable def cryoJointWitnessResidual (θ : EuclideanSpace ℝ (Fin 9)) :
    EuclideanSpace ℝ (Fin (4 * 2 * 2)) :=
  baResidualVec cryoJointWitnessObs (fun _ _ ↦ 1)
    (cryoJointWitnessCameras θ) (cryoJointWitnessPoints θ)

theorem cryoJointWitnessResidual_def (θ : EuclideanSpace ℝ (Fin 9)) :
    cryoJointWitnessResidual θ =
      baResidualVec cryoJointWitnessObs (fun _ _ ↦ 1)
        (cryoJointWitnessCameras θ) (cryoJointWitnessPoints θ) :=
  rfl

/-- Nonlinear least-squares Bundle Adjustment objective `Φ(θ) = (1 / 2) ‖φ(θ)‖²` on `ℝ⁹`. -/
noncomputable def cryoJointWitnessObjective (θ : EuclideanSpace ℝ (Fin 9)) : ℝ :=
  nlsObjective cryoJointWitnessResidual θ

theorem cryoJointWitnessObjective_def (θ : EuclideanSpace ℝ (Fin 9)) :
    cryoJointWitnessObjective θ = nlsObjective cryoJointWitnessResidual θ :=
  rfl

/-- `cryoJointWitnessObjective` coincides identically with the full cryo-ET `baCost`. -/
theorem cryoJointWitnessObjective_eq_baCost (θ : EuclideanSpace ℝ (Fin 9)) :
    cryoJointWitnessObjective θ =
      baCost cryoJointWitnessObs (fun _ _ ↦ 1)
        (cryoJointWitnessCameras θ) (cryoJointWitnessPoints θ) := by
  rw [cryoJointWitnessObjective_def, nlsObjective_def, cryoJointWitnessResidual_def,
    half_norm_baResidualVec_sq_eq_baCost cryoJointWitnessObs isVisibilityMask_const_one]

private lemma cryoJointWitnessEmbed_smooth :
    ContDiff ℝ ⊤ (fun θ : EuclideanSpace ℝ (Fin 9) ↦
      baParamEquiv 2 4 (cryoJointWitnessCameras θ, cryoJointWitnessPoints θ)) := by
  refine contDiff_piLp' 2 fun k ↦ ?_
  have hc (c : ℝ) : ContDiff ℝ ⊤ (fun _ : EuclideanSpace ℝ (Fin 9) ↦ c) := contDiff_const
  have hp (i : Fin 9) : ContDiff ℝ ⊤ (fun θ : EuclideanSpace ℝ (Fin 9) ↦ θ i) :=
    contDiff_piLp_apply (p := 2) (i := i)
  fin_cases k
  all_goals first
    | exact hc 0 | exact hc 1 | exact hc (Real.pi / 2)
    | exact hp 0 | exact hp 1 | exact hp 2 | exact hp 3 | exact hp 4 | exact hp 5
    | exact hp 6 | exact hp 7 | exact hp 8

private lemma cryoJointWitnessResidual_eq_comp :
    cryoJointWitnessResidual =
      baJointResidual cryoJointWitnessObs (fun _ _ ↦ 1) ∘
        (fun θ ↦ baParamEquiv 2 4 (cryoJointWitnessCameras θ, cryoJointWitnessPoints θ)) := by
  ext θ k
  simp [cryoJointWitnessResidual_def, baJointResidual_def]

private lemma cryoJointWitnessStar_embed_mem_posScale :
    baParamEquiv 2 4
      (cryoJointWitnessCameras cryoJointWitnessStar,
        cryoJointWitnessPoints cryoJointWitnessStar) ∈ baPosScaleDomain 2 4 := by
  rw [mem_baPosScaleDomain_iff]
  intro j
  fin_cases j <;> change (0 : ℝ) < 1 <;> norm_num

/-- Smoothness (`ContDiffAt ℝ ⊤`) of `cryoJointWitnessResidual` at `cryoJointWitnessStar`. -/
theorem contDiffAt_cryoJointWitnessResidual :
    ContDiffAt ℝ ⊤ cryoJointWitnessResidual cryoJointWitnessStar := by
  rw [cryoJointWitnessResidual_eq_comp]
  exact ContDiffAt.comp cryoJointWitnessStar
    (contDiffAt_baJointResidual cryoJointWitnessObs (fun _ _ ↦ 1)
      cryoJointWitnessStar_embed_mem_posScale)
    cryoJointWitnessEmbed_smooth.contDiffAt

/-- Smoothness (`ContDiffAt ℝ ⊤`) of `cryoJointWitnessObjective` at `cryoJointWitnessStar`. -/
theorem contDiffAt_cryoJointWitnessObjective :
    ContDiffAt ℝ ⊤ cryoJointWitnessObjective cryoJointWitnessStar := by
  have heq : cryoJointWitnessObjective =
      baJointObjective cryoJointWitnessObs (fun _ _ ↦ 1) ∘
        (fun θ ↦ baParamEquiv 2 4 (cryoJointWitnessCameras θ, cryoJointWitnessPoints θ)) := by
    ext θ
    simp [cryoJointWitnessObjective_eq_baCost, baJointObjective_def]
  rw [heq]
  exact ContDiffAt.comp cryoJointWitnessStar
    (contDiffAt_baJointObjective cryoJointWitnessObs isVisibilityMask_const_one
      cryoJointWitnessStar_embed_mem_posScale)
    cryoJointWitnessEmbed_smooth.contDiffAt

/-- Zero-residual property `cryoJointWitnessResidual cryoJointWitnessStar = 0` at ground truth. -/
@[simp, grind =]
theorem cryoJointWitnessResidual_star :
    cryoJointWitnessResidual cryoJointWitnessStar = 0 := by
  ext k
  obtain ⟨⟨⟨i, j⟩, r⟩, rfl⟩ := (baResidualIndexEquiv 4 2).surjective k
  rw [cryoJointWitnessResidual_def, baResidualVec_apply_equiv, one_mul, reprojError_apply,
    cryoJointWitnessObs_def, sub_self]
  rfl

/-- Zero Bundle Adjustment cost `cryoJointWitnessObjective cryoJointWitnessStar = 0` at ground
truth. -/
@[simp, grind =]
theorem cryoJointWitnessObjective_star :
    cryoJointWitnessObjective cryoJointWitnessStar = 0 := by
  rw [cryoJointWitnessObjective_def, nlsObjective_eq_zero_iff]
  exact cryoJointWitnessResidual_star

/-- Stationarity `gradient cryoJointWitnessObjective cryoJointWitnessStar = 0` at ground truth. -/
@[simp, grind =]
theorem gradient_cryoJointWitnessObjective_star :
    gradient cryoJointWitnessObjective cryoJointWitnessStar = 0 := by
  rw [show cryoJointWitnessObjective = nlsObjective cryoJointWitnessResidual from rfl]
  exact gradient_nlsObjective_of_eq_zero cryoJointWitnessResidual_star

private lemma cryoJointWitness_ray_derivs (d : Fin 9 → ℝ) :
    let ray := fun (i : Fin 4) (j : Fin 2) (r : Fin 2) (τ : ℝ) ↦
      cryoJointWitnessResidual (cryoJointWitnessStar + τ • WithLp.toLp 2 d)
        (baResidualIndexEquiv 4 2 ((i, j), r))
    HasDerivAt (ray 0 1 0) (d 4) 0 ∧
    HasDerivAt (ray 0 1 1) (d 5) 0 ∧
    HasDerivAt (ray 1 1 0) (d 0 + d 4) 0 ∧
    HasDerivAt (ray 1 1 1) (-d 3 + d 5) 0 ∧
    HasDerivAt (ray 2 1 0) (d 2 + d 4) 0 ∧
    HasDerivAt (ray 2 1 1) (-d 1 + d 5) 0 ∧
    HasDerivAt (ray 3 0 0) (d 8) 0 ∧
    HasDerivAt (ray 3 0 1) (-d 7) 0 ∧
    HasDerivAt (ray 3 1 0) (d 0 + 3 * d 2 + 2 * d 3 + d 4 - d 6) 0 := by
  intro ray
  have hval (i : Fin 4) (j : Fin 2) (r : Fin 2) (τ : ℝ) :
      ray i j r τ =
        cryoProject (cryoJointWitnessCameras cryoJointWitnessStar j)
          (cryoJointWitnessPoints cryoJointWitnessStar i) r -
        cryoProject (cryoJointWitnessCameras (cryoJointWitnessStar + τ • WithLp.toLp 2 d) j)
          (cryoJointWitnessPoints (cryoJointWitnessStar + τ • WithLp.toLp 2 d) i) r := by
    dsimp only [ray]
    rw [cryoJointWitnessResidual_def, baResidualVec_apply_equiv, one_mul, reprojError_apply,
      cryoJointWitnessObs_def]
  have hs0 : (1 : ℝ) + 0 * d 0 ≠ 0 := by norm_num
  have hlin (k : Fin 9) : HasDerivAt (fun τ : ℝ ↦ τ * d k) (d k) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (d k)
  have hinv_s : HasDerivAt (fun τ : ℝ ↦ 1 / ((1 : ℝ) + τ * d 0)) (-d 0) 0 := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ (1 : ℝ) + τ * d 0) (d 0) 0 := by
      simpa using (hlin 0).const_add 1
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div h1 hs0 using 1
    simp
  have hcos (k : Fin 9) : HasDerivAt (fun τ : ℝ ↦ Real.cos (τ * d k)) 0 0 := by
    convert (hlin k).cos using 1; simp
  have hsin (k : Fin 9) : HasDerivAt (fun τ : ℝ ↦ Real.sin (τ * d k)) (d k) 0 := by
    convert (hlin k).sin using 1; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hf : ray 0 1 0 =
        fun τ ↦ Real.cos (τ * d 3) * (τ * d 4) - Real.sin (τ * d 3) * (τ * d 5) := by
      ext τ; rw [hval]; simp [cryoProject_zero, cryoJointWitnessCameras, cryoJointWitnessPoints,
        cryoJointWitnessStar_def]; ring
    rw [hf]; convert ((hcos 3).mul (hlin 4)).sub ((hsin 3).mul (hlin 5)) using 1; simp
  · have hf : ray 0 1 1 =
        fun τ ↦ Real.sin (τ * d 3) * (τ * d 4) + Real.cos (τ * d 3) * (τ * d 5) := by
      ext τ; rw [hval]; simp [cryoProject_one, cryoJointWitnessCameras, cryoJointWitnessPoints,
        cryoJointWitnessStar_def]; ring
    rw [hf]; convert ((hsin 3).mul (hlin 4)).add ((hcos 3).mul (hlin 5)) using 1; simp
  · have hf : ray 1 1 0 = fun τ ↦
        1 - (Real.cos (τ * d 3) * ((1 / (1 + τ * d 0)) * Real.cos (τ * d 2) - τ * d 4) +
          Real.sin (τ * d 3) * (τ * d 5)) := by
      ext τ; rw [hval]; simp [cryoProject_zero, cryoJointWitnessCameras, cryoJointWitnessPoints,
        cryoJointWitnessStar_def]
    rw [hf]; convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
      (((hcos 3).mul ((hinv_s.mul (hcos 2)).sub (hlin 4))).add ((hsin 3).mul (hlin 5))) using 1
    simp; ring
  · have hf : ray 1 1 1 = fun τ ↦
        -(Real.sin (τ * d 3) * ((1 / (1 + τ * d 0)) * Real.cos (τ * d 2) - τ * d 4) -
          Real.cos (τ * d 3) * (τ * d 5)) := by
      ext τ; rw [hval]; simp [cryoProject_one, cryoJointWitnessCameras, cryoJointWitnessPoints,
        cryoJointWitnessStar_def]; ring
    rw [hf]; convert (((hsin 3).mul ((hinv_s.mul (hcos 2)).sub (hlin 4))).sub
      ((hcos 3).mul (hlin 5))).neg using 1; simp; ring
  · have hf : ray 2 1 0 = fun τ ↦ -(Real.cos (τ * d 3) *
        (-(1 / (1 + τ * d 0)) * (Real.sin (τ * d 2) * Real.cos (τ * d 1)) - τ * d 4) -
      Real.sin (τ * d 3) * ((1 / (1 + τ * d 0)) * Real.sin (τ * d 1) - τ * d 5)) := by
      ext τ; rw [hval]; simp [cryoProject_zero, cryoJointWitnessCameras, cryoJointWitnessPoints,
        cryoJointWitnessStar_def]
    rw [hf]; convert (((hcos 3).mul (((hinv_s.neg).mul ((hsin 2).mul (hcos 1))).sub (hlin 4))).sub
      ((hsin 3).mul ((hinv_s.mul (hsin 1)).sub (hlin 5)))).neg using 1; simp; ring
  · have hf : ray 2 1 1 = fun τ ↦ -(Real.sin (τ * d 3) *
        (-(1 / (1 + τ * d 0)) * (Real.sin (τ * d 2) * Real.cos (τ * d 1)) - τ * d 4) +
      Real.cos (τ * d 3) * ((1 / (1 + τ * d 0)) * Real.sin (τ * d 1) - τ * d 5)) := by
      ext τ; rw [hval]; simp [cryoProject_one, cryoJointWitnessCameras, cryoJointWitnessPoints,
        cryoJointWitnessStar_def]
    rw [hf]; convert (((hsin 3).mul (((hinv_s.neg).mul ((hsin 2).mul (hcos 1))).sub (hlin 4))).add
      ((hcos 3).mul ((hinv_s.mul (hsin 1)).sub (hlin 5)))).neg using 1; simp; ring
  · have hf : ray 3 0 0 = fun τ ↦ τ * d 8 := by
      ext τ; rw [hval]; simp [cryoProject_zero, cryoJointWitnessCameras, cryoJointWitnessPoints,
        cryoJointWitnessStar_def]
    rw [hf]; exact hlin 8
  · have hf : ray 3 0 1 = fun τ ↦ -(τ * d 7) := by
      ext τ; rw [hval]; simp [cryoProject_one, cryoJointWitnessCameras, cryoJointWitnessPoints,
        cryoJointWitnessStar_def]
    rw [hf]; exact (hlin 7).neg
  · have hp (c : ℝ) (k : Fin 9) : HasDerivAt (fun τ : ℝ ↦ c + τ * d k) (d k) 0 := by
      simpa using (hlin k).const_add c
    have hf : ray 3 1 0 = fun τ ↦ 1 - (Real.cos (τ * d 3) *
        ((1 / (1 + τ * d 0)) * (Real.cos (τ * d 2) * (1 + τ * d 6) +
          Real.sin (τ * d 2) * Real.sin (τ * d 1) * (2 + τ * d 7) -
          Real.sin (τ * d 2) * Real.cos (τ * d 1) * (3 + τ * d 8)) - τ * d 4) -
      Real.sin (τ * d 3) * ((1 / (1 + τ * d 0)) *
        (Real.cos (τ * d 1) * (2 + τ * d 7) + Real.sin (τ * d 1) * (3 + τ * d 8)) - τ * d 5)) := by
      ext τ; rw [hval]; simp [cryoProject_zero, cryoJointWitnessCameras, cryoJointWitnessPoints,
        cryoJointWitnessStar_def]
    rw [hf]
    have hA := (((hcos 2).mul (hp 1 6)).add (((hsin 2).mul (hsin 1)).mul (hp 2 7))).sub
      (((hsin 2).mul (hcos 1)).mul (hp 3 8))
    have hB := ((hcos 1).mul (hp 2 7)).add ((hsin 1).mul (hp 3 8))
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
      (((hcos 3).mul ((hinv_s.mul hA).sub (hlin 4))).sub
        ((hsin 3).mul ((hinv_s.mul hB).sub (hlin 5)))) using 1
    simp; ring

/-- **Full column rank of the 16 × 9 joint Bundle Adjustment Jacobian.** At ground truth
`cryoJointWitnessStar`, the canonical Jacobian matrix
`jacobianMatrix cryoJointWitnessResidual cryoJointWitnessStar` has injective `mulVec`. -/
theorem injective_mulVec_jacobianMatrix_cryoJointWitness :
    Function.Injective (jacobianMatrix cryoJointWitnessResidual cryoJointWitnessStar).mulVec := by
  intro u v huv
  set d := u - v
  have hd0 : (jacobianMatrix cryoJointWitnessResidual cryoJointWitnessStar) *ᵥ d = 0 := by
    simp only [d, Matrix.mulVec_sub, huv, sub_self]
  have hfderiv : HasFDerivAt cryoJointWitnessResidual
      (Matrix.toEuclideanLin
        (jacobianMatrix cryoJointWitnessResidual cryoJointWitnessStar)).toContinuousLinearMap
      (cryoJointWitnessStar + (0 : ℝ) • WithLp.toLp 2 d) := by
    simpa only [zero_smul, add_zero] using
      hasFDerivAt_jacobianMatrix (contDiffAt_cryoJointWitnessResidual.differentiableAt (by simp))
  have hline : HasDerivAt (fun τ : ℝ ↦ cryoJointWitnessStar + τ • WithLp.toLp 2 d)
      (WithLp.toLp 2 d) 0 := by
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (WithLp.toLp 2 d)).const_add cryoJointWitnessStar
  have hray_vec : HasDerivAt
      (fun τ : ℝ ↦ cryoJointWitnessResidual (cryoJointWitnessStar + τ • WithLp.toLp 2 d)) 0 0 := by
    have hc := hfderiv.comp_hasDerivAt 0 hline
    have hval0 : (Matrix.toEuclideanLin
        (jacobianMatrix cryoJointWitnessResidual cryoJointWitnessStar)).toContinuousLinearMap
        (WithLp.toLp 2 d) = 0 := WithLp.ofLp_injective 2 hd0
    rwa [hval0] at hc
  have hcoord_zero (i : Fin 4) (j : Fin 2) (r : Fin 2) :
      HasDerivAt
        (fun τ : ℝ ↦ cryoJointWitnessResidual
          (cryoJointWitnessStar + τ • WithLp.toLp 2 d)
          (baResidualIndexEquiv 4 2 ((i, j), r))) 0 0 := by
    let projCLM : EuclideanSpace ℝ (Fin (4 * 2 * 2)) →L[ℝ] ℝ :=
      PiLp.proj 2 (fun _ ↦ ℝ) (baResidualIndexEquiv 4 2 ((i, j), r))
    have hp := projCLM.hasFDerivAt.comp_hasDerivAt 0 hray_vec
    rw [map_zero] at hp
    exact hp
  obtain ⟨h010, h011, h110, h111, h210, h211, h300, h301, h310⟩ := cryoJointWitness_ray_derivs d
  have e4 := h010.unique (hcoord_zero 0 1 0)
  have e5 := h011.unique (hcoord_zero 0 1 1)
  have e0 := h110.unique (hcoord_zero 1 1 0)
  have e3 := h111.unique (hcoord_zero 1 1 1)
  have e2 := h210.unique (hcoord_zero 2 1 0)
  have e1 := h211.unique (hcoord_zero 2 1 1)
  have e8 := h300.unique (hcoord_zero 3 0 0)
  have e7 := h301.unique (hcoord_zero 3 0 1)
  have e6 := h310.unique (hcoord_zero 3 1 0)
  have hd_eq_zero : d = 0 := by
    ext k; fin_cases k <;>
      (first | change d 0 = 0 | change d 1 = 0 | change d 2 = 0 | change d 3 = 0 | change d 4 = 0
             | change d 5 = 0 | change d 6 = 0 | change d 7 = 0 | change d 8 = 0) <;>
      linarith
  exact sub_eq_zero.mp hd_eq_zero

/-- **Positive-definiteness of the 9 × 9 joint Bundle Adjustment Hessian matrix at ground truth.**
-/
theorem posDef_gram_jacobianMatrix_cryoJointWitness :
    ((jacobianMatrix cryoJointWitnessResidual cryoJointWitnessStar)ᵀ *
      jacobianMatrix cryoJointWitnessResidual cryoJointWitnessStar).PosDef :=
  posDef_gram_jacobianMatrix_of_mulVec_injective injective_mulVec_jacobianMatrix_cryoJointWitness

/-- **Exact zero-residual Fréchet derivative of the 9D joint Bundle Adjustment gradient.** -/
theorem hasFDerivAt_gradient_cryoJointWitnessObjective :
    HasFDerivAt (gradient cryoJointWitnessObjective)
      (Matrix.toEuclideanLin
        ((jacobianMatrix cryoJointWitnessResidual cryoJointWitnessStar)ᵀ *
          jacobianMatrix cryoJointWitnessResidual cryoJointWitnessStar)).toContinuousLinearMap
      cryoJointWitnessStar := by
  rw [show cryoJointWitnessObjective = nlsObjective cryoJointWitnessResidual from rfl]
  exact hasFDerivAt_gradient_nlsObjective_of_eq_zero
    (contDiffAt_cryoJointWitnessResidual.of_le (by simp))
    cryoJointWitnessResidual_star

end CryoJointWitness

end Papers.arxiv_2411_06343
