module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Unyi, "Gradient Calculations for
   Nonrigid Surface Registration", arXiv:2401.02449, https://arxiv.org/abs/2401.02449. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.RigidBody.EulerAngles
public import PaperLib.Dynamics.RigidBody.InertiaTensor
public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import PaperLib.Geometry.Euclidean.MedialAxis
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Foundations for Nonrigid Surface Registration Gradient Calculations

Foundational three-dimensional Euclidean cross-product and hat-matrix identities (built on
`InnerProductGeometry.cross3`, `Matrix.toEuclideanLin`, `TauCeti.crossProductMatrix`, and
`Dynamics.inertiaTensor`), Hilbert-space gradient rules, small-angle Tait--Bryan Euler rotation
linearization (`Dynamics.rotMatX`/`rotMatY`/`rotMatZ`), and closest-point projection bridges
(`Metric.metricProjSet` and `Metric.nearestPointProj`).

## Main declarations

- **Euclidean vector and hat-matrix identities**: `inner_euclidean3_eq_dot`, `inner_cross3_left`,
  `inner_cross3_right`, `hatMatrix`, `hatMatrix_def`, `hatMatrix_apply`, `hatMatrix_transpose`,
  `hatMatrix_zero`, `hatMatrix_neg`, `hatMatrix_add`, `hatMatrix_sub`, `hatMatrix_smul`,
  `toEuclideanLin_vecMulVec`, `inner_toEuclideanLin_left`, `inner_toEuclideanLin_right`,
  `hatMatrix_toEuclideanLin`, `cross3_eq_neg_hatMatrix`, `inner_neg_hatMatrix_sq_self`,
  `sum_neg_hatMatrix_sq_eq_inertiaTensor`.
- **Hilbert-space gradient rules**: `hasGradientAt_const_val`, `hasGradientAt_const_add`,
  `hasGradientAt_const_mul`, `hasGradientAt_add`, `hasGradientAt_congr_grad`,
  `hasGradientAt_norm_sq_clm_add`, `hasGradientAt_norm_sq_sub_left`,
  `hasGradientAt_norm_sq_cross_add`, `hasGradientAt_norm_sq_add_const`,
  `hasGradientAt_sq_inner_sub`, `hasGradientAt_sq_inner_sub'`, `hasGradientAt_finset_sum`.
- **Small-angle Tait--Bryan Euler rotations**: `eulerZYX`, `eulerZYX_def`, `eulerZYX_apply`,
  `eulerZYX_zero`, `eulerZYX_mem_specialOrthogonalGroup`, `eulerXYZIntrinsic`,
  `eulerXYZIntrinsic_def`, `eulerXYZIntrinsic_apply`, `eulerXYZIntrinsic_zero`,
  `eulerXYZIntrinsic_mem_specialOrthogonalGroup`, `hasFDerivAt_eulerZYX_zero`,
  `hasFDerivAt_eulerXYZIntrinsic_zero`, `eulerXYZIntrinsic_sub_one_add_hatMatrix_entry_le`,
  `eulerZYX_fderiv_ne_hatMatrix_witness`.
- **Closest-point projection bridges**: `metricProjSet_nonempty_of_isCompact`,
  `nearestPointProj_mem_of_isCompact`, `dist_nearestPointProj_le_of_isCompact`,
  `hasUniqueNearestPoint_of_isClosed_convex`, `nearestPointProj_eq_self_of_mem`,
  `xyPlane`, `xyPlane_def`, `mem_xyPlane_iff`, `xyPlane_nonempty`, `isClosed_xyPlane`,
  `convex_xyPlane`, `nearestPointProj_xyPlane`.

## Source correspondence

From Dániel Unyi, *Nonrigid Surface Registration: Gradient Calculations*
(`arXiv:2401.02449v1`):
- Rigid registration linearization and gradient calculations: small-angle Euler rotation
  linearization, skew-symmetric hat-matrix and inertia-tensor identities, Hilbert-space
  quadratic and cross-product gradients, and closest-point projection $\Pi_{\mathcal{Y}}$.
- Point-to-plane error: outer-product inner-product squared gradient
  `hasGradientAt_sq_inner_sub`.

## Formalization notes

1. In Section 1 (`main.tex:78-86`), the Euler product is written
   $\mathbf{R}_z(\alpha)\mathbf{R}_y(\beta)\mathbf{R}_x(\gamma)$ (`eulerZYX`), whereas the
   small-angle expansion places $\alpha$ in the $x$-rotation slots and $\gamma$ in the $z$-rotation
   slots (`eulerXYZIntrinsic` with generator $\hat{\mathbf{r}}$, witnessed by
   `eulerZYX_fderiv_ne_hatMatrix_witness`). Prose line 77 also writes $\sin(\cdot)\approx 0$
   while retaining the first-order linear angles in the expansion.
-/

public section

namespace Papers.arxiv_2401_02449

open InnerProductGeometry Matrix
open scoped Matrix

/-! ### 1. Three-dimensional Euclidean cross-product and hat-matrix identities -/

section Euclidean3

/-- Inner product on `EuclideanSpace ℝ (Fin 3)` as `dotProduct` of underlying vectors. -/
theorem inner_euclidean3_eq_dot (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Cyclic scalar triple product shifting `InnerProductGeometry.cross3` from left to right. -/
theorem inner_cross3_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (cross3 u v) w = inner ℝ u (cross3 v w) := by
  rw [← tripleProduct3_eq_inner_cross3_left, ← tripleProduct3_def]

/-- Cyclic scalar triple product shifting `InnerProductGeometry.cross3` from right to left. -/
theorem inner_cross3_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u (cross3 v w) = inner ℝ (cross3 u v) w :=
  (inner_cross3_left u v w).symm

/-- Skew-symmetric hat matrix `u^` associated to `u : EuclideanSpace ℝ (Fin 3)`. -/
def hatMatrix (u : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  TauCeti.crossProductMatrix ℝ u.ofLp

/-- Definitional expansion of `hatMatrix`. -/
theorem hatMatrix_def (u : EuclideanSpace ℝ (Fin 3)) :
    hatMatrix u = TauCeti.crossProductMatrix ℝ u.ofLp := by rfl

/-- Entry `(i, j)` of `hatMatrix u`. -/
@[simp, grind =]
theorem hatMatrix_apply (u : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    hatMatrix u i j = TauCeti.crossProductMatrix ℝ u.ofLp i j := by rfl

/-- Skew-symmetry of `hatMatrix u`: `(hatMatrix u)ᵀ = -hatMatrix u`. -/
@[simp]
theorem hatMatrix_transpose (u : EuclideanSpace ℝ (Fin 3)) :
    (hatMatrix u)ᵀ = -hatMatrix u :=
  TauCeti.transpose_crossProductMatrix u.ofLp

/-- The hat matrix of `0` is `0`. -/
@[simp]
theorem hatMatrix_zero : hatMatrix 0 = 0 := by
  rw [hatMatrix_def, WithLp.ofLp_zero, map_zero]

/-- Negation compatibility of `hatMatrix`. -/
@[simp]
theorem hatMatrix_neg (u : EuclideanSpace ℝ (Fin 3)) :
    hatMatrix (-u) = -hatMatrix u := by
  rw [hatMatrix_def, WithLp.ofLp_neg, map_neg, hatMatrix_def]

/-- Additivity of `hatMatrix`. -/
@[simp]
theorem hatMatrix_add (u v : EuclideanSpace ℝ (Fin 3)) :
    hatMatrix (u + v) = hatMatrix u + hatMatrix v := by
  rw [hatMatrix_def, WithLp.ofLp_add, map_add, hatMatrix_def, hatMatrix_def]

/-- Subtraction compatibility of `hatMatrix`. -/
@[simp]
theorem hatMatrix_sub (u v : EuclideanSpace ℝ (Fin 3)) :
    hatMatrix (u - v) = hatMatrix u - hatMatrix v := by
  rw [hatMatrix_def, WithLp.ofLp_sub, map_sub, hatMatrix_def, hatMatrix_def]

/-- Scalar multiplication compatibility of `hatMatrix`. -/
@[simp]
theorem hatMatrix_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    hatMatrix (c • u) = c • hatMatrix u := by
  rw [hatMatrix_def, WithLp.ofLp_smul, map_smul, hatMatrix_def]

/-- Action of a rank-one outer product `Matrix.vecMulVec u.ofLp v.ofLp` via `toEuclideanLin`. -/
theorem toEuclideanLin_vecMulVec (u v w : EuclideanSpace ℝ (Fin 3)) :
    (Matrix.vecMulVec u.ofLp v.ofLp).toEuclideanLin w = (inner ℝ v w) • u := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec, inner_euclidean3_eq_dot]

/-- Adjoint identity for `Matrix.toEuclideanLin` in the left argument of `inner`. -/
theorem inner_toEuclideanLin_left (M : Matrix (Fin 3) (Fin 3) ℝ)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (M.toEuclideanLin u) v = inner ℝ u (Mᵀ.toEuclideanLin v) := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

/-- Adjoint identity for `Matrix.toEuclideanLin` in the right argument of `inner`. -/
theorem inner_toEuclideanLin_right (M : Matrix (Fin 3) (Fin 3) ℝ)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u (M.toEuclideanLin v) = inner ℝ (Mᵀ.toEuclideanLin u) v :=
  (inner_toEuclideanLin_left Mᵀ u v).symm

/-- Action of `hatMatrix u` via `Matrix.toEuclideanLin` equals `cross3 u`. -/
theorem hatMatrix_toEuclideanLin (u v : EuclideanSpace ℝ (Fin 3)) :
    (hatMatrix u).toEuclideanLin v = cross3 u v := by
  ext i
  simp [Matrix.toLpLin_apply, hatMatrix_def, TauCeti.crossProductMatrix_mulVec, cross3_def]

/-- Expressing `cross3 r x` via `-(hatMatrix x).toEuclideanLin r`. -/
theorem cross3_eq_neg_hatMatrix (r x : EuclideanSpace ℝ (Fin 3)) :
    cross3 r x = -(hatMatrix x).toEuclideanLin r := by
  rw [hatMatrix_toEuclideanLin, cross3_anticomm]

/-- Quadratic form identity:
`inner ℝ u ((-(hatMatrix x * hatMatrix x)).toEuclideanLin u) = ‖cross3 x u‖ ^ 2`. -/
theorem inner_neg_hatMatrix_sq_self (u x : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u ((-(hatMatrix x * hatMatrix x)).toEuclideanLin u) = ‖cross3 x u‖ ^ 2 := by
  rw [map_neg, LinearMap.neg_apply, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    hatMatrix_toEuclideanLin, hatMatrix_toEuclideanLin, inner_neg_right, inner_cross3_right,
    cross3_anticomm x u, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, ← norm_neg,
    ← cross3_anticomm]

/-- Equivalence between `- ∑ i, hatMatrix (x i) * hatMatrix (x i)` and the unit-mass
`Dynamics.inertiaTensor`. -/
theorem sum_neg_hatMatrix_sq_eq_inertiaTensor {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    - ∑ i : Fin N, hatMatrix (x i) * hatMatrix (x i) =
      Dynamics.inertiaTensor (fun _ : Fin N ↦ (1 : ℝ)) (fun i ↦ (x i).ofLp) := by
  rw [Dynamics.inertiaTensor_eq_neg_sum_sq_crossProductMatrix]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_smul, pow_two, hatMatrix_def]

end Euclidean3

/-! ### 2. Hilbert-space gradient rules -/

section GradientRules

/-- Gradient of a constant scalar function on a real Hilbert space. -/
theorem hasGradientAt_const_val {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (c : ℝ) (x : E) : HasGradientAt (fun _ : E ↦ c) 0 x := by
  have h : HasFDerivAt (fun _ : E ↦ c) (InnerProductSpace.toDual ℝ E 0) x := by
    rw [map_zero]
    exact hasFDerivAt_const c x
  exact h

/-- Constant-left addition rule for `HasGradientAt`. -/
theorem hasGradientAt_const_add {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (c : ℝ) {f : E → ℝ} {f' x : E} (hf : HasGradientAt f f' x) :
    HasGradientAt (fun y ↦ c + f y) f' x := by
  simpa only [hasGradientAt_iff_hasFDerivAt, zero_add] using
    (hasFDerivAt_const c x).fun_add hf.hasFDerivAt

/-- Scalar-left multiplication rule for `HasGradientAt`. -/
theorem hasGradientAt_const_mul {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (c : ℝ) {f : E → ℝ} {f' x : E} (hf : HasGradientAt f f' x) :
    HasGradientAt (fun y ↦ c * f y) (c • f') x := by
  have h : HasFDerivAt (fun y ↦ c • f y) (c • InnerProductSpace.toDual ℝ E f') x :=
    hf.hasFDerivAt.const_smul c
  rwa [← map_smul (InnerProductSpace.toDual ℝ E) c f'] at h

/-- Sum rule for `HasGradientAt`. -/
theorem hasGradientAt_add {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f g : E → ℝ} {f' g' x : E} (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  have h : HasFDerivAt (fun y ↦ f y + g y)
      (InnerProductSpace.toDual ℝ E f' + InnerProductSpace.toDual ℝ E g') x :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  rwa [← map_add (InnerProductSpace.toDual ℝ E) f' g'] at h

/-- Congruence on the gradient vector in `HasGradientAt`. -/
theorem hasGradientAt_congr_grad {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {f₁' f₂' x : E} (hf : HasGradientAt f f₁' x) (h : f₁' = f₂') :
    HasGradientAt f f₂' x := h ▸ hf

/-- Gradient of `y ↦ ‖T y + c‖ ^ 2` for a continuous linear map `T : E →L[ℝ] F` between real
Hilbert spaces. -/
theorem hasGradientAt_norm_sq_clm_add {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) (c : F) (x : E) :
    HasGradientAt (fun y : E ↦ ‖T y + c‖ ^ 2) ((2 : ℝ) • T.adjoint (T x + c)) x := by
  have hf : HasFDerivAt (fun y : E ↦ ‖T y + c‖ ^ 2)
      ((2 : ℕ) • (innerSL ℝ (T x + c)).comp T) x :=
    (T.hasFDerivAt.add_const c).norm_sq
  have hdual : (2 : ℕ) • (innerSL ℝ (T x + c)).comp T =
      InnerProductSpace.toDual ℝ E ((2 : ℝ) • T.adjoint (T x + c)) := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left, two_smul]
  rw [hdual] at hf
  exact hf

/-- Gradient of `z' ↦ ‖p - z'‖ ^ 2` at `z`. -/
theorem hasGradientAt_norm_sq_sub_left (p z : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun z' : EuclideanSpace ℝ (Fin 3) ↦ ‖p - z'‖ ^ 2) ((2 : ℝ) • (z - p)) z := by
  have h := hasGradientAt_norm_sq_clm_add
    (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) p z
  have hfun : (fun z' : EuclideanSpace ℝ (Fin 3) ↦
      ‖(-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) z' + p‖ ^ 2) =
      (fun z' : EuclideanSpace ℝ (Fin 3) ↦ ‖p - z'‖ ^ 2) := by
    ext z'
    simp [neg_add_eq_sub]
  rw [hfun, map_neg, ContinuousLinearMap.adjoint_id] at h
  simpa [neg_add_eq_sub, sub_eq_add_neg, add_comm] using h

/-- Gradient of `r' ↦ ‖x + cross3 r' x + t - z‖ ^ 2` at `r`. -/
theorem hasGradientAt_norm_sq_cross_add (x t z r : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun r' : EuclideanSpace ℝ (Fin 3) ↦ ‖x + cross3 r' x + t - z‖ ^ 2)
      ((2 : ℝ) • cross3 x (x + cross3 r x + t - z)) r := by
  let T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (-hatMatrix x).toEuclideanLin.toContinuousLinearMap
  have hT : ∀ r', T r' = cross3 r' x := fun r' ↦ by
    change (-hatMatrix x).toEuclideanLin r' = cross3 r' x
    rw [map_neg, LinearMap.neg_apply, hatMatrix_toEuclideanLin, cross3_anticomm, neg_neg]
  have hadj : ∀ v, T.adjoint v = cross3 x v := fun v ↦ by
    refine ext_inner_left ℝ fun r' ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, hT r', inner_cross3_left]
  have h := hasGradientAt_norm_sq_clm_add T (x + t - z) r
  have hfun : (fun r' : EuclideanSpace ℝ (Fin 3) ↦ ‖T r' + (x + t - z)‖ ^ 2) =
      (fun r' : EuclideanSpace ℝ (Fin 3) ↦ ‖x + cross3 r' x + t - z‖ ^ 2) := by
    ext r'
    rw [hT r', ← add_sub_assoc, ← add_assoc, add_comm (cross3 r' x) x]
  have hgrad : T r + (x + t - z) = x + cross3 r x + t - z := by
    rw [hT r, ← add_sub_assoc, ← add_assoc, add_comm (cross3 r x) x]
  rw [hfun, hadj, hgrad] at h
  exact h

/-- Gradient of `t' ↦ ‖u + t'‖ ^ 2` at `t`. -/
theorem hasGradientAt_norm_sq_add_const (u t : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun t' : EuclideanSpace ℝ (Fin 3) ↦ ‖u + t'‖ ^ 2) ((2 : ℝ) • (u + t)) t := by
  have h := hasGradientAt_norm_sq_clm_add
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) u t
  have hfun : (fun t' : EuclideanSpace ℝ (Fin 3) ↦
      ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) t' + u‖ ^ 2) =
      (fun t' : EuclideanSpace ℝ (Fin 3) ↦ ‖u + t'‖ ^ 2) := by
    ext t'
    simp [add_comm]
  rw [hfun, ContinuousLinearMap.adjoint_id] at h
  simpa [add_comm] using h

/-- Gradient of `z' ↦ (inner ℝ n (p - z')) ^ 2` at `z` in scalar-multiple form. -/
theorem hasGradientAt_sq_inner_sub' (n p z : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun z' : EuclideanSpace ℝ (Fin 3) ↦ (inner ℝ n (p - z')) ^ 2)
      (((2 : ℝ) * inner ℝ n (z - p)) • n) z := by
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun z' ↦ inner ℝ n (p - z')
  have hg_eq : g = fun z' ↦ (innerSL ℝ (-n)) z' + inner ℝ n p := by
    ext z'
    simp only [g, innerSL_apply_apply, inner_sub_right, inner_neg_left]
    ring
  have hg : HasFDerivAt g (innerSL ℝ (-n)) z := by
    rw [hg_eq]
    exact (innerSL ℝ (-n)).hasFDerivAt.add_const (inner ℝ n p)
  have hf : HasFDerivAt (fun z' ↦ g z' ^ 2)
      (((2 : ℕ) • g z ^ (2 - 1)) • innerSL ℝ (-n)) z :=
    hg.pow 2
  have hdual : ((2 : ℕ) • g z ^ (2 - 1)) • innerSL ℝ (-n) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
        (((2 : ℝ) * inner ℝ n (z - p)) • n) := by
    ext v
    simp only [smul_apply, innerSL_apply_apply, inner_neg_left, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, inner_smul_left, RCLike.conj_to_real, g,
      Nat.add_one_sub_one, pow_one, inner_sub_right, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hdual] at hf
  exact hf

/-- Gradient of `z' ↦ (inner ℝ n (p - z')) ^ 2` at `z` in outer-product matrix form. -/
theorem hasGradientAt_sq_inner_sub (n p z : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun z' : EuclideanSpace ℝ (Fin 3) ↦ (inner ℝ n (p - z')) ^ 2)
      ((2 : ℝ) • (Matrix.vecMulVec n.ofLp n.ofLp).toEuclideanLin (z - p)) z := by
  rw [toEuclideanLin_vecMulVec, smul_smul]
  exact hasGradientAt_sq_inner_sub' n p z

/-- Finite-sum rule for `HasGradientAt`. -/
theorem hasGradientAt_finset_sum {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) {f : ι → E → ℝ} {f' : ι → E} {x : E}
    (hf : ∀ i ∈ s, HasGradientAt (f i) (f' i) x) :
    HasGradientAt (fun y : E ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  have hsum : HasFDerivAt (fun y : E ↦ ∑ i ∈ s, f i y)
      (∑ i ∈ s, InnerProductSpace.toDual ℝ E (f' i)) x :=
    HasFDerivAt.fun_sum fun i hi ↦ (hf i hi).hasFDerivAt
  rw [← map_sum (InnerProductSpace.toDual ℝ E) f' s] at hsum
  exact hsum

end GradientRules

/-! ### 3. Small-angle Tait-Bryan Euler rotations and linearization -/

section EulerLinearization

/-- Extrinsic $Z$–$Y$–$X$ Tait--Bryan Euler rotation matrix
`Dynamics.rotMatZ α * Dynamics.rotMatY β * Dynamics.rotMatX γ`. -/
noncomputable def eulerZYX (α β γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Dynamics.rotMatZ α * Dynamics.rotMatY β * Dynamics.rotMatX γ

/-- Definitional expansion of `eulerZYX`. -/
theorem eulerZYX_def (α β γ : ℝ) :
    eulerZYX α β γ = Dynamics.rotMatZ α * Dynamics.rotMatY β * Dynamics.rotMatX γ := by rfl

/-- Entry `(i, j)` of `eulerZYX α β γ`. -/
@[simp, grind =]
theorem eulerZYX_apply (α β γ : ℝ) (i j : Fin 3) :
    eulerZYX α β γ i j =
      (Dynamics.rotMatZ α * Dynamics.rotMatY β * Dynamics.rotMatX γ) i j := by rfl

/-- At zero angles, `eulerZYX 0 0 0` is the identity matrix. -/
@[simp]
theorem eulerZYX_zero : eulerZYX 0 0 0 = 1 := by
  simp [eulerZYX_def]

/-- Every `eulerZYX α β γ` belongs to `SO(3)`. -/
theorem eulerZYX_mem_specialOrthogonalGroup (α β γ : ℝ) :
    eulerZYX α β γ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [eulerZYX_def]
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ (Dynamics.rotMatZ_mem_specialOrthogonalGroup α)
      (Dynamics.rotMatY_mem_specialOrthogonalGroup β))
    (Dynamics.rotMatX_mem_specialOrthogonalGroup γ)

/-- Intrinsic $X$–$Y$–$Z$ Tait--Bryan Euler rotation matrix
`Dynamics.rotMatZ γ * Dynamics.rotMatY β * Dynamics.rotMatX α` parameterized by `(α, β, γ)`. -/
noncomputable def eulerXYZIntrinsic (α β γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Dynamics.rotMatZ γ * Dynamics.rotMatY β * Dynamics.rotMatX α

/-- Definitional expansion of `eulerXYZIntrinsic`. -/
theorem eulerXYZIntrinsic_def (α β γ : ℝ) :
    eulerXYZIntrinsic α β γ =
      Dynamics.rotMatZ γ * Dynamics.rotMatY β * Dynamics.rotMatX α := by rfl

/-- Entry `(i, j)` of `eulerXYZIntrinsic α β γ`. -/
@[simp, grind =]
theorem eulerXYZIntrinsic_apply (α β γ : ℝ) (i j : Fin 3) :
    eulerXYZIntrinsic α β γ i j =
      (Dynamics.rotMatZ γ * Dynamics.rotMatY β * Dynamics.rotMatX α) i j := by rfl

/-- At zero angles, `eulerXYZIntrinsic 0 0 0` is the identity matrix. -/
@[simp]
theorem eulerXYZIntrinsic_zero : eulerXYZIntrinsic 0 0 0 = 1 := by
  simp [eulerXYZIntrinsic_def]

/-- Every `eulerXYZIntrinsic α β γ` belongs to `SO(3)`. -/
theorem eulerXYZIntrinsic_mem_specialOrthogonalGroup (α β γ : ℝ) :
    eulerXYZIntrinsic α β γ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [eulerXYZIntrinsic_def]
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ (Dynamics.rotMatZ_mem_specialOrthogonalGroup γ)
      (Dynamics.rotMatY_mem_specialOrthogonalGroup β))
    (Dynamics.rotMatX_mem_specialOrthogonalGroup α)

private lemma hasFDerivAt_proj_cos_zero (k : Fin 3) :
    let _ : NormedAddCommGroup (Fin 3 → ℝ) := Pi.normedAddCommGroup
    let _ : NormedSpace ℝ (Fin 3 → ℝ) := Pi.normedSpace
    HasFDerivAt (fun θ : Fin 3 → ℝ ↦ Real.cos (θ k)) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 := by
  let _ : NormedAddCommGroup (Fin 3 → ℝ) := Pi.normedAddCommGroup
  let _ : NormedSpace ℝ (Fin 3 → ℝ) := Pi.normedSpace
  have hp : HasFDerivAt (fun θ : Fin 3 → ℝ ↦ θ k)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) k) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) k).hasFDerivAt
  have hcos : HasFDerivAt Real.cos (0 : ℝ →L[ℝ] ℝ) ((0 : Fin 3 → ℝ) k) := by
    simpa using (Real.hasDerivAt_cos 0).hasFDerivAt
  obtain ⟨hiso⟩ := hcos.comp (0 : Fin 3 → ℝ) hp
  refine ⟨?_⟩
  convert hiso <;> rfl

private lemma hasFDerivAt_proj_sin_zero (k : Fin 3) :
    let _ : NormedAddCommGroup (Fin 3 → ℝ) := Pi.normedAddCommGroup
    let _ : NormedSpace ℝ (Fin 3 → ℝ) := Pi.normedSpace
    HasFDerivAt (fun θ : Fin 3 → ℝ ↦ Real.sin (θ k))
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) k) 0 := by
  let _ : NormedAddCommGroup (Fin 3 → ℝ) := Pi.normedAddCommGroup
  let _ : NormedSpace ℝ (Fin 3 → ℝ) := Pi.normedSpace
  have hp : HasFDerivAt (fun θ : Fin 3 → ℝ ↦ θ k)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) k) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) k).hasFDerivAt
  have hsin : HasFDerivAt Real.sin (ContinuousLinearMap.id ℝ ℝ) ((0 : Fin 3 → ℝ) k) := by
    refine (Real.hasDerivAt_sin 0).hasFDerivAt.congr_fderiv ?_
    ext
    simp
  obtain ⟨hiso⟩ := hsin.comp (0 : Fin 3 → ℝ) hp
  refine ⟨?_⟩
  convert hiso <;> rfl

private lemma hasFDerivAt_matrix_mul_of_eq_one
    {A B : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {A' B' : Fin 3 → Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ}
    (hA0 : A 0 = 1) (hB0 : B 0 = 1)
    (hA : ∀ i j,
      let _ : NormedAddCommGroup (Fin 3 → ℝ) := Pi.normedAddCommGroup
      let _ : NormedSpace ℝ (Fin 3 → ℝ) := Pi.normedSpace
      HasFDerivAt (fun θ ↦ A θ i j) (A' i j) 0)
    (hB : ∀ i j,
      let _ : NormedAddCommGroup (Fin 3 → ℝ) := Pi.normedAddCommGroup
      let _ : NormedSpace ℝ (Fin 3 → ℝ) := Pi.normedSpace
      HasFDerivAt (fun θ ↦ B θ i j) (B' i j) 0)
    (i j : Fin 3) :
    let _ : NormedAddCommGroup (Fin 3 → ℝ) := Pi.normedAddCommGroup
    let _ : NormedSpace ℝ (Fin 3 → ℝ) := Pi.normedSpace
    HasFDerivAt (fun θ ↦ (A θ * B θ) i j) (A' i j + B' i j) 0 := by
  let _ : NormedAddCommGroup (Fin 3 → ℝ) := Pi.normedAddCommGroup
  let _ : NormedSpace ℝ (Fin 3 → ℝ) := Pi.normedSpace
  simp only [Matrix.mul_apply]
  refine (HasFDerivAt.fun_sum fun r _ ↦ (hA i r).mul (hB r j)).congr_fderiv ?_
  ext dθ
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply,
    smul_apply, smul_eq_mul, hA0, hB0, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] <;> ring

private lemma hasFDerivAt_rotMatX_comp_zero (k : Fin 3) (i j : Fin 3) :
    let _ : NormedAddCommGroup (Fin 3 → ℝ) := Pi.normedAddCommGroup
    let _ : NormedSpace ℝ (Fin 3 → ℝ) := Pi.normedSpace
    HasFDerivAt (fun θ : Fin 3 → ℝ ↦ Dynamics.rotMatX (θ k) i j)
      (TauCeti.crossProductMatrix ℝ ![1, 0, 0] i j •
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) k) 0 := by
  let _ : NormedAddCommGroup (Fin 3 → ℝ) := Pi.normedAddCommGroup
  let _ : NormedSpace ℝ (Fin 3 → ℝ) := Pi.normedSpace
  fin_cases i <;> fin_cases j <;>
    simp only [Dynamics.rotMatX_apply, TauCeti.crossProductMatrix_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      neg_zero, zero_smul, one_smul, neg_smul]
  · exact hasFDerivAt_const (1 : ℝ) (0 : Fin 3 → ℝ)
  · exact hasFDerivAt_const (0 : ℝ) (0 : Fin 3 → ℝ)
  · exact hasFDerivAt_const (0 : ℝ) (0 : Fin 3 → ℝ)
  · exact hasFDerivAt_const (0 : ℝ) (0 : Fin 3 → ℝ)
  · exact hasFDerivAt_proj_cos_zero k
  · exact (hasFDerivAt_proj_sin_zero k).neg
  · exact hasFDerivAt_const (0 : ℝ) (0 : Fin 3 → ℝ)
  · exact hasFDerivAt_proj_sin_zero k
  · exact hasFDerivAt_proj_cos_zero k

private lemma hasFDerivAt_rotMatY_comp_zero (k : Fin 3) (i j : Fin 3) :
    let _ : NormedAddCommGroup (Fin 3 → ℝ) := Pi.normedAddCommGroup
    let _ : NormedSpace ℝ (Fin 3 → ℝ) := Pi.normedSpace
    HasFDerivAt (fun θ : Fin 3 → ℝ ↦ Dynamics.rotMatY (θ k) i j)
      (TauCeti.crossProductMatrix ℝ ![0, 1, 0] i j •
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) k) 0 := by
  let _ : NormedAddCommGroup (Fin 3 → ℝ) := Pi.normedAddCommGroup
  let _ : NormedSpace ℝ (Fin 3 → ℝ) := Pi.normedSpace
  fin_cases i <;> fin_cases j <;>
    simp only [Dynamics.rotMatY_apply, TauCeti.crossProductMatrix_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      neg_zero, zero_smul, one_smul, neg_smul]
  · exact hasFDerivAt_proj_cos_zero k
  · exact hasFDerivAt_const (0 : ℝ) (0 : Fin 3 → ℝ)
  · exact hasFDerivAt_proj_sin_zero k
  · exact hasFDerivAt_const (0 : ℝ) (0 : Fin 3 → ℝ)
  · exact hasFDerivAt_const (1 : ℝ) (0 : Fin 3 → ℝ)
  · exact hasFDerivAt_const (0 : ℝ) (0 : Fin 3 → ℝ)
  · exact (hasFDerivAt_proj_sin_zero k).neg
  · exact hasFDerivAt_const (0 : ℝ) (0 : Fin 3 → ℝ)
  · exact hasFDerivAt_proj_cos_zero k

private lemma hasFDerivAt_rotMatZ_comp_zero (k : Fin 3) (i j : Fin 3) :
    let _ : NormedAddCommGroup (Fin 3 → ℝ) := Pi.normedAddCommGroup
    let _ : NormedSpace ℝ (Fin 3 → ℝ) := Pi.normedSpace
    HasFDerivAt (fun θ : Fin 3 → ℝ ↦ Dynamics.rotMatZ (θ k) i j)
      (TauCeti.crossProductMatrix ℝ ![0, 0, 1] i j •
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) k) 0 := by
  let _ : NormedAddCommGroup (Fin 3 → ℝ) := Pi.normedAddCommGroup
  let _ : NormedSpace ℝ (Fin 3 → ℝ) := Pi.normedSpace
  fin_cases i <;> fin_cases j <;>
    simp only [Dynamics.rotMatZ_apply, TauCeti.crossProductMatrix_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      neg_zero, zero_smul, one_smul, neg_smul]
  · exact hasFDerivAt_proj_cos_zero k
  · exact (hasFDerivAt_proj_sin_zero k).neg
  · exact hasFDerivAt_const (0 : ℝ) (0 : Fin 3 → ℝ)
  · exact hasFDerivAt_proj_sin_zero k
  · exact hasFDerivAt_proj_cos_zero k
  · exact hasFDerivAt_const (0 : ℝ) (0 : Fin 3 → ℝ)
  · exact hasFDerivAt_const (0 : ℝ) (0 : Fin 3 → ℝ)
  · exact hasFDerivAt_const (0 : ℝ) (0 : Fin 3 → ℝ)
  · exact hasFDerivAt_const (1 : ℝ) (0 : Fin 3 → ℝ)

private lemma hasFDerivAt_pi_top_of_entrywise
    {f : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {L : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ i j : Fin 3,
      let _ : NormedAddCommGroup (Fin 3 → ℝ) := Pi.normedAddCommGroup
      let _ : NormedSpace ℝ (Fin 3 → ℝ) := Pi.normedSpace
      HasFDerivAt (fun θ ↦ f θ i j)
        ({ toFun := fun dθ ↦ L dθ i j
           map_add' := fun u v ↦ by simp
           map_smul' := fun c u ↦ by simp } : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap 0) :
    HasFDerivAt f L.toContinuousLinearMap 0 := by
  let _ : NormedAddCommGroup (Fin 3 → ℝ) := Pi.normedAddCommGroup
  let _ : NormedSpace ℝ (Fin 3 → ℝ) := Pi.normedSpace
  let L' : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → Fin 3 → ℝ) :=
    { toFun := fun dθ i j ↦ L dθ i j
      map_add' := fun u v ↦ by ext i j; simp
      map_smul' := fun c u ↦ by ext i j; simp }
  have hpi : HasFDerivAt (fun θ (i j : Fin 3) ↦ f θ i j) L'.toContinuousLinearMap 0 := by
    rw [hasFDerivAt_pi']
    intro i
    rw [hasFDerivAt_pi']
    intro j
    refine (h i j).congr_fderiv ?_
    ext dθ
    rfl
  let ofMat : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    { toLinearMap :=
        { toFun := Matrix.of
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i) }
  obtain ⟨hiso⟩ := hpi
  have hcomp := ofMat.isBigOTVS_comp.trans_isLittleOTVS hiso
  refine ⟨?_⟩
  convert hcomp; rfl

/-- Fréchet derivative of `θ ↦ eulerZYX (θ 0) (θ 1) (θ 2)` at `0`: maps `dθ` to
`TauCeti.crossProductMatrix ℝ ![dθ 2, dθ 1, dθ 0]`. -/
theorem hasFDerivAt_eulerZYX_zero :
    HasFDerivAt (fun θ : Fin 3 → ℝ ↦ eulerZYX (θ 0) (θ 1) (θ 2))
      ((TauCeti.crossProductMatrix ℝ).comp
        ({ toFun := fun dθ : Fin 3 → ℝ ↦ ![dθ 2, dθ 1, dθ 0]
           map_add' := fun u v ↦ by ext i; fin_cases i <;> rfl
           map_smul' := fun c u ↦ by ext i; fin_cases i <;> rfl } :
          (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))).toContinuousLinearMap 0 := by
  simp_rw [eulerZYX_def]
  refine hasFDerivAt_pi_top_of_entrywise fun i j ↦ ?_
  let _ : NormedAddCommGroup (Fin 3 → ℝ) := Pi.normedAddCommGroup
  let _ : NormedSpace ℝ (Fin 3 → ℝ) := Pi.normedSpace
  have hZY : ∀ a b, HasFDerivAt
      (fun θ : Fin 3 → ℝ ↦ (Dynamics.rotMatZ (θ 0) * Dynamics.rotMatY (θ 1)) a b)
      (TauCeti.crossProductMatrix ℝ ![0, 0, 1] a b •
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 0 +
        TauCeti.crossProductMatrix ℝ ![0, 1, 0] a b •
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 1) 0 :=
    hasFDerivAt_matrix_mul_of_eq_one (by simp) (by simp)
      (hasFDerivAt_rotMatZ_comp_zero 0) (hasFDerivAt_rotMatY_comp_zero 1)
  have hZYX := hasFDerivAt_matrix_mul_of_eq_one
    (A := fun θ : Fin 3 → ℝ ↦ Dynamics.rotMatZ (θ 0) * Dynamics.rotMatY (θ 1))
    (B := fun θ : Fin 3 → ℝ ↦ Dynamics.rotMatX (θ 2))
    (by simp) (by simp) hZY (hasFDerivAt_rotMatX_comp_zero 2) i j
  refine hZYX.congr_fderiv ?_
  ext dθ
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.crossProductMatrix_apply, ContinuousLinearMap.proj_apply]

/-- Fréchet derivative of `θ ↦ eulerXYZIntrinsic (θ 0) (θ 1) (θ 2)` at `0`: equals
`(TauCeti.crossProductMatrix ℝ).toContinuousLinearMap`. -/
theorem hasFDerivAt_eulerXYZIntrinsic_zero :
    HasFDerivAt (fun θ : Fin 3 → ℝ ↦ eulerXYZIntrinsic (θ 0) (θ 1) (θ 2))
      (TauCeti.crossProductMatrix ℝ).toContinuousLinearMap 0 := by
  simp_rw [eulerXYZIntrinsic_def]
  refine hasFDerivAt_pi_top_of_entrywise fun i j ↦ ?_
  let _ : NormedAddCommGroup (Fin 3 → ℝ) := Pi.normedAddCommGroup
  let _ : NormedSpace ℝ (Fin 3 → ℝ) := Pi.normedSpace
  have hZY : ∀ a b, HasFDerivAt
      (fun θ : Fin 3 → ℝ ↦ (Dynamics.rotMatZ (θ 2) * Dynamics.rotMatY (θ 1)) a b)
      (TauCeti.crossProductMatrix ℝ ![0, 0, 1] a b •
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 2 +
        TauCeti.crossProductMatrix ℝ ![0, 1, 0] a b •
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 1) 0 :=
    hasFDerivAt_matrix_mul_of_eq_one (by simp) (by simp)
      (hasFDerivAt_rotMatZ_comp_zero 2) (hasFDerivAt_rotMatY_comp_zero 1)
  have hZYX := hasFDerivAt_matrix_mul_of_eq_one
    (A := fun θ : Fin 3 → ℝ ↦ Dynamics.rotMatZ (θ 2) * Dynamics.rotMatY (θ 1))
    (B := fun θ : Fin 3 → ℝ ↦ Dynamics.rotMatX (θ 0))
    (by simp) (by simp) hZY (hasFDerivAt_rotMatX_comp_zero 0) i j
  refine hZYX.congr_fderiv ?_
  ext dθ
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.crossProductMatrix_apply, ContinuousLinearMap.proj_apply]

/-- Concrete witness of the Euler-angle factor-ordering discrepancy: for `dθ = ![1, 0, 0]`, the
Fréchet derivative of `eulerZYX` at `0` evaluates to `TauCeti.crossProductMatrix ℝ ![0, 0, 1]`,
which differs from `TauCeti.crossProductMatrix ℝ ![1, 0, 0]` (the derivative of
`eulerXYZIntrinsic`). -/
theorem eulerZYX_fderiv_ne_hatMatrix_witness :
    fderiv ℝ (fun θ : Fin 3 → ℝ ↦ eulerZYX (θ 0) (θ 1) (θ 2)) 0 ![1, 0, 0] ≠
      TauCeti.crossProductMatrix ℝ ![1, 0, 0] := by
  rw [hasFDerivAt_eulerZYX_zero.fderiv]
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [TauCeti.crossProductMatrix_apply] at h01

private lemma abs_sin_sub_self_le_sq {x : ℝ} (hx : |x| ≤ 1) : |Real.sin x - x| ≤ x ^ 2 := by
  rw [abs_sub_comm]
  have h1 : |x - Real.sin x| ≤ |x| ^ 3 / 6 := Real.abs_sub_sin_le x
  have h2 : |x| ^ 3 ≤ x ^ 2 := by
    calc |x| ^ 3 = |x| * |x| ^ 2 := by ring
      _ ≤ 1 * |x| ^ 2 := mul_le_mul_of_nonneg_right hx (sq_nonneg _)
      _ = x ^ 2 := by rw [one_mul, sq_abs]
  have h0 : 0 ≤ x ^ 2 := sq_nonneg x
  linarith

private lemma abs_cos_sub_one_le_sq (x : ℝ) : |Real.cos x - 1| ≤ x ^ 2 := by
  rw [abs_le]
  have h1 : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  have h2 : Real.cos x ≤ 1 := Real.cos_le_one x
  have hsq : 0 ≤ x ^ 2 := sq_nonneg x
  constructor <;> linarith

private lemma abs_cos_mul_cos_sub_one_le (x y : ℝ) :
    |Real.cos x * Real.cos y - 1| ≤ x ^ 2 + y ^ 2 := by
  have heq : Real.cos x * Real.cos y - 1 = (Real.cos x - 1) * Real.cos y + (Real.cos y - 1) := by
    ring
  rw [heq]
  calc |(Real.cos x - 1) * Real.cos y + (Real.cos y - 1)|
      ≤ |(Real.cos x - 1) * Real.cos y| + |Real.cos y - 1| := abs_add_le _ _
    _ = |Real.cos x - 1| * |Real.cos y| + |Real.cos y - 1| := by rw [abs_mul]
    _ ≤ x ^ 2 * 1 + y ^ 2 :=
        add_le_add (mul_le_mul (abs_cos_sub_one_le_sq x) (Real.abs_cos_le_one y)
          (abs_nonneg _) (sq_nonneg x)) (abs_cos_sub_one_le_sq y)
    _ = x ^ 2 + y ^ 2 := by rw [mul_one]

private lemma abs_sin_mul_sin_le (x y : ℝ) :
    |Real.sin x * Real.sin y| ≤ x ^ 2 + y ^ 2 := by
  rw [abs_mul]
  have hxy : |Real.sin x| * |Real.sin y| ≤ |x| * |y| :=
    mul_le_mul Real.abs_sin_le_abs Real.abs_sin_le_abs (abs_nonneg _) (abs_nonneg _)
  have hsq : |x| * |y| ≤ x ^ 2 + y ^ 2 := by
    nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  exact hxy.trans hsq

private lemma abs_sin_mul_cos_sub_self_le {x y : ℝ} (hx : |x| ≤ 1) :
    |Real.sin x * Real.cos y - x| ≤ x ^ 2 + y ^ 2 := by
  have heq : Real.sin x * Real.cos y - x = (Real.sin x - x) + Real.sin x * (Real.cos y - 1) := by
    ring
  rw [heq]
  calc |(Real.sin x - x) + Real.sin x * (Real.cos y - 1)|
      ≤ |Real.sin x - x| + |Real.sin x * (Real.cos y - 1)| := abs_add_le _ _
    _ = |Real.sin x - x| + |Real.sin x| * |Real.cos y - 1| := by rw [abs_mul]
    _ ≤ x ^ 2 + 1 * y ^ 2 :=
        add_le_add (abs_sin_sub_self_le_sq hx)
          (mul_le_mul (Real.abs_sin_le_one x) (abs_cos_sub_one_le_sq y)
            (abs_nonneg _) zero_le_one)
    _ = x ^ 2 + y ^ 2 := by rw [one_mul]

private lemma abs_cos_mul_sin_mul_sin_le (z y x : ℝ) :
    |Real.cos z * Real.sin y * Real.sin x| ≤ y ^ 2 + x ^ 2 := by
  rw [mul_assoc, abs_mul]
  calc |Real.cos z| * |Real.sin y * Real.sin x|
      ≤ 1 * (y ^ 2 + x ^ 2) :=
        mul_le_mul (Real.abs_cos_le_one z) (abs_sin_mul_sin_le y x) (abs_nonneg _) zero_le_one
    _ = y ^ 2 + x ^ 2 := one_mul _

/-- Quadratic error bound for the small-angle linearization
`eulerXYZIntrinsic α β γ ≈ 1 + TauCeti.crossProductMatrix ℝ ![α, β, γ]` on `[-1, 1]³`. -/
theorem eulerXYZIntrinsic_sub_one_add_hatMatrix_entry_le {α β γ : ℝ}
    (hα : |α| ≤ 1) (hβ : |β| ≤ 1) (hγ : |γ| ≤ 1) (i j : Fin 3) :
    |eulerXYZIntrinsic α β γ i j - (1 + TauCeti.crossProductMatrix ℝ ![α, β, γ]) i j| ≤
      3 * (α ^ 2 + β ^ 2 + γ ^ 2) := by
  have ha0 : 0 ≤ α ^ 2 := sq_nonneg α
  have hb0 : 0 ≤ β ^ 2 := sq_nonneg β
  have hc0 : 0 ≤ γ ^ 2 := sq_nonneg γ
  fin_cases i <;> fin_cases j <;>
    simp only [eulerXYZIntrinsic_apply, Matrix.add_apply, Matrix.one_apply,
      TauCeti.crossProductMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Dynamics.rotMatZ_apply, Dynamics.rotMatY_apply, Dynamics.rotMatX_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      ↓reduceIte, Fin.reduceEq]
  · have h00 : (Real.cos γ * Real.cos β + -Real.sin γ * 0 + 0 * -Real.sin β) * 1 +
        (Real.cos γ * 0 + -Real.sin γ * 1 + 0 * 0) * 0 +
        (Real.cos γ * Real.sin β + -Real.sin γ * 0 + 0 * Real.cos β) * 0 - (1 + 0) =
        Real.cos γ * Real.cos β - 1 := by ring
    rw [h00]
    linarith [abs_cos_mul_cos_sub_one_le γ β]
  · have h01 : (Real.cos γ * Real.cos β + -Real.sin γ * 0 + 0 * -Real.sin β) * 0 +
        (Real.cos γ * 0 + -Real.sin γ * 1 + 0 * 0) * Real.cos α +
        (Real.cos γ * Real.sin β + -Real.sin γ * 0 + 0 * Real.cos β) * Real.sin α - (0 + -γ) =
        -(Real.sin γ * Real.cos α - γ) + Real.cos γ * Real.sin β * Real.sin α := by ring
    rw [h01]
    have h1 : |-(Real.sin γ * Real.cos α - γ) + Real.cos γ * Real.sin β * Real.sin α| ≤
        |Real.sin γ * Real.cos α - γ| + |Real.cos γ * Real.sin β * Real.sin α| :=
      (abs_add_le _ _).trans_eq (by rw [abs_neg])
    linarith [abs_sin_mul_cos_sub_self_le (y := α) hγ, abs_cos_mul_sin_mul_sin_le γ β α]
  · have h02 : (Real.cos γ * Real.cos β + -Real.sin γ * 0 + 0 * -Real.sin β) * 0 +
        (Real.cos γ * 0 + -Real.sin γ * 1 + 0 * 0) * -Real.sin α +
        (Real.cos γ * Real.sin β + -Real.sin γ * 0 + 0 * Real.cos β) * Real.cos α - (0 + β) =
        Real.sin γ * Real.sin α + (Real.sin β * Real.cos α - β) +
          (Real.cos γ - 1) * Real.sin β * Real.cos α := by ring
    rw [h02]
    have htri : |Real.sin γ * Real.sin α + (Real.sin β * Real.cos α - β) +
        (Real.cos γ - 1) * Real.sin β * Real.cos α| ≤
        |Real.sin γ * Real.sin α| + |Real.sin β * Real.cos α - β| +
        |(Real.cos γ - 1) * Real.sin β * Real.cos α| := by
      calc |Real.sin γ * Real.sin α + (Real.sin β * Real.cos α - β) +
            (Real.cos γ - 1) * Real.sin β * Real.cos α|
          ≤ |Real.sin γ * Real.sin α + (Real.sin β * Real.cos α - β)| +
              |(Real.cos γ - 1) * Real.sin β * Real.cos α| := abs_add_le _ _
        _ ≤ |Real.sin γ * Real.sin α| + |Real.sin β * Real.cos α - β| +
              |(Real.cos γ - 1) * Real.sin β * Real.cos α| := by
            gcongr
            exact abs_add_le _ _
    have hprod : |(Real.cos γ - 1) * Real.sin β * Real.cos α| ≤ γ ^ 2 := by
      rw [abs_mul, abs_mul]
      calc |Real.cos γ - 1| * |Real.sin β| * |Real.cos α|
          ≤ γ ^ 2 * 1 * 1 :=
            mul_le_mul (mul_le_mul (abs_cos_sub_one_le_sq γ) (Real.abs_sin_le_one β)
              (abs_nonneg _) hc0) (Real.abs_cos_le_one α) (abs_nonneg _) (by positivity)
        _ = γ ^ 2 := by ring
    linarith [abs_sin_mul_sin_le γ α, abs_sin_mul_cos_sub_self_le (y := α) hβ]
  · have h10 : (Real.sin γ * Real.cos β + Real.cos γ * 0 + 0 * -Real.sin β) * 1 +
        (Real.sin γ * 0 + Real.cos γ * 1 + 0 * 0) * 0 +
        (Real.sin γ * Real.sin β + Real.cos γ * 0 + 0 * Real.cos β) * 0 - (0 + γ) =
        Real.sin γ * Real.cos β - γ := by ring
    rw [h10]
    linarith [abs_sin_mul_cos_sub_self_le (y := β) hγ]
  · have h11 : (Real.sin γ * Real.cos β + Real.cos γ * 0 + 0 * -Real.sin β) * 0 +
        (Real.sin γ * 0 + Real.cos γ * 1 + 0 * 0) * Real.cos α +
        (Real.sin γ * Real.sin β + Real.cos γ * 0 + 0 * Real.cos β) * Real.sin α - (1 + 0) =
        (Real.cos γ * Real.cos α - 1) + Real.sin γ * Real.sin β * Real.sin α := by ring
    rw [h11]
    have htri := abs_add_le (Real.cos γ * Real.cos α - 1) (Real.sin γ * Real.sin β * Real.sin α)
    have hprod : |Real.sin γ * Real.sin β * Real.sin α| ≤ γ ^ 2 + β ^ 2 := by
      rw [abs_mul]
      calc |Real.sin γ * Real.sin β| * |Real.sin α|
          ≤ (γ ^ 2 + β ^ 2) * 1 :=
            mul_le_mul (abs_sin_mul_sin_le γ β) (Real.abs_sin_le_one α) (abs_nonneg _)
              (by positivity)
        _ = γ ^ 2 + β ^ 2 := mul_one _
    linarith [abs_cos_mul_cos_sub_one_le γ α]
  · have h12 : (Real.sin γ * Real.cos β + Real.cos γ * 0 + 0 * -Real.sin β) * 0 +
        (Real.sin γ * 0 + Real.cos γ * 1 + 0 * 0) * -Real.sin α +
        (Real.sin γ * Real.sin β + Real.cos γ * 0 + 0 * Real.cos β) * Real.cos α - (0 + -α) =
        -(Real.sin α * Real.cos γ - α) + Real.sin γ * Real.sin β * Real.cos α := by ring
    rw [h12]
    have htri : |-(Real.sin α * Real.cos γ - α) + Real.sin γ * Real.sin β * Real.cos α| ≤
        |Real.sin α * Real.cos γ - α| + |Real.sin γ * Real.sin β * Real.cos α| :=
      (abs_add_le _ _).trans_eq (by rw [abs_neg])
    have hprod : |Real.sin γ * Real.sin β * Real.cos α| ≤ γ ^ 2 + β ^ 2 := by
      rw [abs_mul]
      calc |Real.sin γ * Real.sin β| * |Real.cos α|
          ≤ (γ ^ 2 + β ^ 2) * 1 :=
            mul_le_mul (abs_sin_mul_sin_le γ β) (Real.abs_cos_le_one α) (abs_nonneg _)
              (by positivity)
        _ = γ ^ 2 + β ^ 2 := mul_one _
    linarith [abs_sin_mul_cos_sub_self_le (y := γ) hα]
  · have h20 : (0 * Real.cos β + 0 * 0 + 1 * -Real.sin β) * 1 +
        (0 * 0 + 0 * 1 + 1 * 0) * 0 +
        (0 * Real.sin β + 0 * 0 + 1 * Real.cos β) * 0 - (0 + -β) =
        -(Real.sin β - β) := by ring
    rw [h20, abs_neg]
    linarith [abs_sin_sub_self_le_sq hβ]
  · have h21 : (0 * Real.cos β + 0 * 0 + 1 * -Real.sin β) * 0 +
        (0 * 0 + 0 * 1 + 1 * 0) * Real.cos α +
        (0 * Real.sin β + 0 * 0 + 1 * Real.cos β) * Real.sin α - (0 + α) =
        Real.sin α * Real.cos β - α := by ring
    rw [h21]
    linarith [abs_sin_mul_cos_sub_self_le (y := β) hα]
  · have h22 : (0 * Real.cos β + 0 * 0 + 1 * -Real.sin β) * 0 +
        (0 * 0 + 0 * 1 + 1 * 0) * -Real.sin α +
        (0 * Real.sin β + 0 * 0 + 1 * Real.cos β) * Real.cos α - (1 + 0) =
        Real.cos β * Real.cos α - 1 := by ring
    rw [h22]
    linarith [abs_cos_mul_cos_sub_one_le β α]

end EulerLinearization

/-! ### 4. Closest-point projection bridges onto target surfaces -/

section ClosestPoint

/-- Any nonempty compact target surface `Y ⊆ ℝ³` has a nonempty metric projection set
`Metric.metricProjSet Y z` at every `z`. -/
theorem metricProjSet_nonempty_of_isCompact {Y : Set (EuclideanSpace ℝ (Fin 3))}
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) (z : EuclideanSpace ℝ (Fin 3)) :
    (Metric.metricProjSet Y z).Nonempty :=
  Metric.metricProjSet_nonempty hY_ne hY_comp.isClosed z

/-- On any nonempty compact target surface `Y ⊆ ℝ³`, `Metric.nearestPointProj Y z` belongs to
`Y`. -/
theorem nearestPointProj_mem_of_isCompact {Y : Set (EuclideanSpace ℝ (Fin 3))}
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) (z : EuclideanSpace ℝ (Fin 3)) :
    Metric.nearestPointProj Y z ∈ Y :=
  Metric.nearestPointProj_mem (metricProjSet_nonempty_of_isCompact hY_ne hY_comp z)

/-- On any nonempty compact target surface `Y ⊆ ℝ³`, `Metric.nearestPointProj Y z` minimizes
Euclidean distance to `z` over `Y`. -/
theorem dist_nearestPointProj_le_of_isCompact {Y : Set (EuclideanSpace ℝ (Fin 3))}
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) (z : EuclideanSpace ℝ (Fin 3))
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ Y) :
    ‖Metric.nearestPointProj Y z - z‖ ≤ ‖y - z‖ := by
  simpa only [dist_eq_norm, norm_sub_rev] using
    Metric.dist_nearestPointProj_le (metricProjSet_nonempty_of_isCompact hY_ne hY_comp z) hy

/-- Any nonempty closed convex target surface `Y ⊆ ℝ³` admits a unique closest point
`Metric.HasUniqueNearestPoint Y z` at every `z`. -/
theorem hasUniqueNearestPoint_of_isClosed_convex {Y : Set (EuclideanSpace ℝ (Fin 3))}
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (z : EuclideanSpace ℝ (Fin 3)) :
    Metric.HasUniqueNearestPoint Y z := by
  have huniv := Metric.unpSet_eq_univ_of_isClosed_convex hY_ne hY_closed hY_conv
  rw [← Metric.mem_unpSet_iff, huniv]
  exact Set.mem_univ z

/-- Every point `z ∈ Y` equals its own closest-point projection `Metric.nearestPointProj Y z`. -/
theorem nearestPointProj_eq_self_of_mem {Y : Set (EuclideanSpace ℝ (Fin 3))}
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ Y) :
    Metric.nearestPointProj Y z = z :=
  (Metric.eq_nearestPointProj_of_mem_unpSet
    (Metric.mem_unpSet_iff.mpr (Metric.hasUniqueNearestPoint_of_mem hz))
    (Metric.self_mem_metricProjSet hz)).symm

/-- The horizontal coordinate plane `{y ∈ ℝ³ | y 2 = 0}` as a smooth 2D model surface. -/
def xyPlane : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | y 2 = 0}

/-- Definitional expansion of `xyPlane`. -/
theorem xyPlane_def : xyPlane = {y : EuclideanSpace ℝ (Fin 3) | y 2 = 0} := by rfl

/-- Membership in `xyPlane` holds iff the third coordinate vanishes. -/
@[simp, grind =]
theorem mem_xyPlane_iff (y : EuclideanSpace ℝ (Fin 3)) : y ∈ xyPlane ↔ y 2 = 0 := by rfl

/-- The coordinate plane `xyPlane` is nonempty (`0 ∈ xyPlane`). -/
theorem xyPlane_nonempty : xyPlane.Nonempty := ⟨0, rfl⟩

/-- The coordinate plane `xyPlane` is closed in `ℝ³`. -/
theorem isClosed_xyPlane : IsClosed xyPlane :=
  isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const

/-- The coordinate plane `xyPlane` is convex in `ℝ³`. -/
theorem convex_xyPlane : Convex ℝ xyPlane := by
  intro x hx y hy a b _ha _hb _hab
  simp only [mem_xyPlane_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  rw [hx, hy, mul_zero, mul_zero, add_zero]

/-- Explicit formula for `Metric.nearestPointProj xyPlane z`: orthogonal projection onto
`{y ∈ ℝ³ | y 2 = 0}` drops the third coordinate. -/
theorem nearestPointProj_xyPlane (z : EuclideanSpace ℝ (Fin 3)) :
    Metric.nearestPointProj xyPlane z = WithLp.toLp 2 ![z 0, z 1, 0] := by
  have hunp : z ∈ Metric.unpSet xyPlane :=
    Metric.mem_unpSet_iff.mpr
      (hasUniqueNearestPoint_of_isClosed_convex xyPlane_nonempty isClosed_xyPlane convex_xyPlane z)
  symm
  refine Metric.eq_nearestPointProj_of_mem_unpSet hunp ?_
  rw [Metric.mem_metricProjSet_iff_norm]
  refine ⟨rfl, fun q hq ↦ ?_⟩
  rw [mem_xyPlane_iff] at hq
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sub_self, hq,
    sub_zero]
  nlinarith [sq_nonneg (z 0 - q 0), sq_nonneg (z 1 - q 1)]

end ClosestPoint

end Papers.arxiv_2401_02449
