module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Coulson, Alberto Padoan, Cyrus
   Mostajeran, "Geometrically robust least squares through manifold optimization",
   arXiv:2511.03644 (v1), https://arxiv.org/abs/2511.03644. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.Grassmannian
public import PaperLib.Geometry.Riemannian.StiefelSubmersion
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Papers.arxiv_2511_03644.RiemannianMinimax
public import TauCeti.Geometry.Manifold.Riemannian.Basic

import PaperLib.Geometry.Riemannian.GrassmannianRankOne
import PaperLib.Topology.Grassmannian.ChordalMetric
import PaperLib.Topology.Grassmannian.GapMetric
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic

/-!
# Classical, Matrix-Ball, and Geometrically Robust Least Squares

Formalization under standard Lean axioms of the least-squares formulations, worst-case matrix-ball
characterizations, Grassmannian geometric minimax formulation, Stiefel projector chordal-distance
identities, smooth log-sum-exp relaxation, explicit partial Riemannian gradients, Stiefel
horizontal-lift gradient representation, unconditional TSRGDA update splitting, and constrained
boundary stationarity counterexample from *Geometrically robust least squares through manifold
optimization* (`arXiv:2511.03644v1`, Sections 1–2).

## Main declarations

* Classical least squares: `classicalLeastSquaresResidual`,
  `convexOn_classicalLeastSquaresResidual`, `isMinOn_classicalLeastSquaresResidual_iff`,
  `exists_isMinOn_classicalLeastSquaresResidual`.
* Tikhonov–Frobenius robust least squares:
  `frobeniusMatrixBall`, `classicalLeastSquaresResidual_le_tikhonov`,
  `exists_mem_frobeniusMatrixBall_eq_tikhonov`, `isGreatest_frobeniusRobustLeastSquares`,
  `exists_isMinOn_tikhonovRobustObjective`.
* El Ghaoui–Lebret robust least squares:
  `elGhaouiBall`, `isGreatest_elGhaouiRobustLeastSquares`, `exists_isMinOn_elGhaouiRobustObjective`.
* Grassmannian geometrically robust least squares: `geoLeastSquaresCost`,
  `convexOn_geoLeastSquaresCost_left`,
  `exists_not_concave_geoLeastSquaresCost_right`, `grassmannMetricBall`,
  `exists_isMaxOn_geoLeastSquaresCost_chordalBall`,
  `exists_isLocalMinimaxPoint_geoLeastSquaresCost_chordalBall`.
* Stiefel projector chordal distance: `stiefelMatrix`, `stiefelProjectorMatrix`,
  `chordalDist_toGrassmann_eq`, `sq_chordalDist_toGrassmann_eq_half_sum_sq`,
  `chordalDist_toGrassmann_eq_frobenius_norm`.
* Smooth relaxation, gradients & TSRGDA: `exactGeoLeastSquares`, `smoothGeoLeastSquares`,
  `contMDiff_smoothGeoLeastSquares`, `fromTangentSpace_mgradient_left_smoothGeoLeastSquares`,
  `mgradient_stiefel_smoothGeoLeastSquares`, `norm_mgradient_stiefel_smoothGeoLeastSquares`,
  `tsrgdaStep_smoothGeoLeastSquares_eq_prod`,
  `exists_isLocalMinimaxPointUnconstrained_smoothGeoLeastSquares`.
* Boundary stationarity counterexample (`README.md#formalization-notes`):
  `exists_isLocalMinimaxPoint_constrained_mgradient_ne_zero`.
-/

public section

open Bundle Filter Function Manifold Matrix Set Topology
open scoped BigOperators ContDiff Manifold RealInnerProductSpace TauCeti

noncomputable section

namespace Papers.arxiv_2511_03644

/-! ### 1. Classical Least Squares -/

/-- Squared Euclidean residual `‖A x - b‖₂²` of the classical linear least-squares problem for
design matrix `A ∈ ℝ^{n × k}`, observation vector `b ∈ ℝⁿ`, and parameter vector `x ∈ ℝᵏ`. -/
def classicalLeastSquaresResidual {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ‖A.toEuclideanLin x - b‖ ^ 2

theorem classicalLeastSquaresResidual_def {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    classicalLeastSquaresResidual A b = fun x ↦ ‖A.toEuclideanLin x - b‖ ^ 2 := by rfl

@[simp]
theorem classicalLeastSquaresResidual_apply {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin k)) :
    classicalLeastSquaresResidual A b x = ‖A.toEuclideanLin x - b‖ ^ 2 := by rfl

/-- Nonnegativity of the classical least-squares squared residual. -/
theorem classicalLeastSquaresResidual_nonneg {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin k)) :
    0 ≤ classicalLeastSquaresResidual A b x := by
  rw [classicalLeastSquaresResidual_apply]; exact sq_nonneg _

private lemma convexOn_norm_sq_linear_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (L : E →ₗ[ℝ] F) (b : F) :
    ConvexOn ℝ univ (fun x : E ↦ ‖L x - b‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
  dsimp only
  set u : F := L x - b
  set v : F := L y - b
  have hlin : L (a • x + c • y) - b = a • u + c • v := by
    calc L (a • x + c • y) - b
        = a • L x + c • L y - (a + c) • b := by rw [map_add, map_smul, map_smul, hac, one_smul]
      _ = a • (L x - b) + c • (L y - b) := by module
  rw [hlin]
  have h1 : ‖a • u + c • v‖ ^ 2 = a ^ 2 * ‖u‖ ^ 2 + 2 * a * c * ⟪u, v⟫ + c ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hc]; ring
  have h2 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2 := norm_sub_sq_real u v
  have hdiff : a • ‖u‖ ^ 2 + c • ‖v‖ ^ 2 - ‖a • u + c • v‖ ^ 2 = a * c * ‖u - v‖ ^ 2 := by
    simp only [smul_eq_mul]
    have ha' : 1 - a = c := by linarith
    have hc' : 1 - c = a := by linarith
    calc a * ‖u‖ ^ 2 + c * ‖v‖ ^ 2 - ‖a • u + c • v‖ ^ 2
        = a * (1 - a) * ‖u‖ ^ 2 - 2 * a * c * ⟪u, v⟫ + c * (1 - c) * ‖v‖ ^ 2 := by rw [h1]; ring
      _ = a * c * ‖u - v‖ ^ 2 := by rw [ha', hc', h2]; ring
  nlinarith [mul_nonneg (mul_nonneg ha hc) (sq_nonneg ‖u - v‖), hdiff]

/-- Convexity of `x ↦ ‖A x - b‖₂²` on `ℝᵏ`. -/
theorem convexOn_classicalLeastSquaresResidual {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ univ (classicalLeastSquaresResidual A b) := by
  rw [classicalLeastSquaresResidual_def]; exact convexOn_norm_sq_linear_sub A.toEuclideanLin b

/-- Orthogonal Pythagorean decomposition of the classical least-squares residual relative to the
column space `range(A)`. -/
theorem classicalLeastSquaresResidual_eq_add_norm_sq_starProjection {n k : ℕ}
    (A : Matrix (Fin n) (Fin k) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin k)) :
    classicalLeastSquaresResidual A b x =
      ‖A.toEuclideanLin x - (LinearMap.range A.toEuclideanLin).starProjection b‖ ^ 2 +
        ‖(LinearMap.range A.toEuclideanLin).starProjection b - b‖ ^ 2 := by
  set U : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range A.toEuclideanLin
  set u : EuclideanSpace ℝ (Fin n) := A.toEuclideanLin x - U.starProjection b
  set v : EuclideanSpace ℝ (Fin n) := U.starProjection b - b
  have hu : u ∈ U := U.sub_mem (LinearMap.mem_range_self _ x) (U.starProjection_apply_mem b)
  have horth : ⟪u, v⟫ = 0 := by
    rw [show v = -(b - U.starProjection b) by simp [v], inner_neg_right, real_inner_comm,
      U.starProjection_inner_eq_zero b u hu, neg_zero]
  rw [classicalLeastSquaresResidual_apply, show A.toEuclideanLin x - b = u + v by simp [u, v],
    norm_add_sq_real, horth]
  ring

/-- Normal-equations optimality characterization: `x_*` globally minimizes `‖A x - b‖₂²` iff
`Aᵀ (A x_* - b) = 0`. -/
theorem isMinOn_classicalLeastSquaresResidual_iff {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin k)) :
    IsMinOn (classicalLeastSquaresResidual A b) univ x₀ ↔
      A.transpose.toEuclideanLin (A.toEuclideanLin x₀ - b) = 0 := by
  set U : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range A.toEuclideanLin
  have hadj : A.transpose.toEuclideanLin = A.toEuclideanLin.adjoint := by
    simpa using Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := A)
  have hproj_iff : A.toEuclideanLin x₀ = U.starProjection b ↔
      A.transpose.toEuclideanLin (A.toEuclideanLin x₀ - b) = 0 := by
    constructor
    · intro h
      apply ext_inner_left ℝ; intro w
      rw [hadj, LinearMap.adjoint_inner_right, inner_zero_right, h,
        show U.starProjection b - b = -(b - U.starProjection b) by abel, inner_neg_right,
        real_inner_comm, U.starProjection_inner_eq_zero b _ (LinearMap.mem_range_self _ w),
        neg_zero]
    · intro h; symm
      apply U.eq_starProjection_of_mem_of_inner_eq_zero (LinearMap.mem_range_self _ x₀)
      rintro _ ⟨w, rfl⟩
      have hw : ⟪A.toEuclideanLin w, A.toEuclideanLin x₀ - b⟫ = 0 := by
        rw [← LinearMap.adjoint_inner_right, ← hadj, h, inner_zero_right]
      rw [show b - A.toEuclideanLin x₀ = -(A.toEuclideanLin x₀ - b) by abel, inner_neg_left,
        real_inner_comm, hw, neg_zero]
  rw [← hproj_iff]
  constructor
  · intro hmin
    obtain ⟨x₁, hx₁⟩ : U.starProjection b ∈ U := U.starProjection_apply_mem b
    have hle := hmin (mem_univ x₁)
    change classicalLeastSquaresResidual A b x₀ ≤ classicalLeastSquaresResidual A b x₁ at hle
    rw [classicalLeastSquaresResidual_eq_add_norm_sq_starProjection A b x₀,
      classicalLeastSquaresResidual_eq_add_norm_sq_starProjection A b x₁, hx₁, sub_self,
      norm_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by nlinarith) (sq_nonneg _))))
  · intro hx₀ x _
    change classicalLeastSquaresResidual A b x₀ ≤ classicalLeastSquaresResidual A b x
    rw [classicalLeastSquaresResidual_eq_add_norm_sq_starProjection A b x₀,
      classicalLeastSquaresResidual_eq_add_norm_sq_starProjection A b x, hx₀, sub_self, norm_zero]
    nlinarith [sq_nonneg ‖A.toEuclideanLin x - U.starProjection b‖]

/-- Every classical least-squares problem admits a global minimizer `x_* ∈ ℝᵏ` achieving the
orthogonal-projection residual `‖P_{range(A)} b - b‖₂²`. -/
theorem exists_isMinOn_classicalLeastSquaresResidual {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    ∃ x₀ : EuclideanSpace ℝ (Fin k),
      IsMinOn (classicalLeastSquaresResidual A b) univ x₀ ∧
        A.toEuclideanLin x₀ = (LinearMap.range A.toEuclideanLin).starProjection b ∧
        classicalLeastSquaresResidual A b x₀ =
          ‖(LinearMap.range A.toEuclideanLin).starProjection b - b‖ ^ 2 := by
  obtain ⟨x₀, hx₀⟩ := (LinearMap.range A.toEuclideanLin).starProjection_apply_mem b
  refine ⟨x₀, fun x _ ↦ ?_, hx₀, by rw [classicalLeastSquaresResidual_apply, hx₀]⟩
  change classicalLeastSquaresResidual A b x₀ ≤ classicalLeastSquaresResidual A b x
  rw [classicalLeastSquaresResidual_eq_add_norm_sq_starProjection A b x₀,
    classicalLeastSquaresResidual_eq_add_norm_sq_starProjection A b x, hx₀, sub_self, norm_zero]
  nlinarith [sq_nonneg
    ‖A.toEuclideanLin x - (LinearMap.range A.toEuclideanLin).starProjection b‖]

/-! ### 2. Tikhonov–Frobenius Robust Least Squares -/

/-- Closed Frobenius matrix uncertainty ball `B^F_ρ(Â) = {A ∈ ℝ^{n × k} | ‖A - Â‖_F ≤ ρ}`. -/
def frobeniusMatrixBall {n k : ℕ} (Ahat : Matrix (Fin n) (Fin k) ℝ) (ρ : ℝ) :
    Set (Matrix (Fin n) (Fin k) ℝ) :=
  {A | Real.sqrt (∑ i : Fin n, ∑ j : Fin k, (A i j - Ahat i j) ^ 2) ≤ ρ}

theorem frobeniusMatrixBall_def {n k : ℕ} (Ahat : Matrix (Fin n) (Fin k) ℝ) (ρ : ℝ) :
    frobeniusMatrixBall Ahat ρ =
      {A | Real.sqrt (∑ i : Fin n, ∑ j : Fin k, (A i j - Ahat i j) ^ 2) ≤ ρ} := by rfl

@[simp]
theorem mem_frobeniusMatrixBall_iff {n k : ℕ} {Ahat A : Matrix (Fin n) (Fin k) ℝ} {ρ : ℝ} :
    A ∈ frobeniusMatrixBall Ahat ρ ↔
      Real.sqrt (∑ i : Fin n, ∑ j : Fin k, (A i j - Ahat i j) ^ 2) ≤ ρ := by rfl

/-- For `0 ≤ ρ`, membership in `frobeniusMatrixBall Ahat ρ` is equivalent to the squared-entry
bound `∑ i, ∑ j, (A i j - Ahat i j)² ≤ ρ²`. -/
theorem mem_frobeniusMatrixBall_iff_sum_sq_le {n k : ℕ} {Ahat A : Matrix (Fin n) (Fin k) ℝ}
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    A ∈ frobeniusMatrixBall Ahat ρ ↔
      (∑ i : Fin n, ∑ j : Fin k, (A i j - Ahat i j) ^ 2) ≤ ρ ^ 2 := by
  rw [mem_frobeniusMatrixBall_iff, Real.sqrt_le_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hρ, h⟩⟩

/-- Equivalence between `frobeniusMatrixBall` and Mathlib's `Matrix.frobeniusSeminormedAddCommGroup`
norm bound `‖A - Ahat‖_F ≤ ρ` for all `ρ : ℝ`. -/
theorem mem_frobeniusMatrixBall_iff_frobenius_norm {n k : ℕ} (Ahat A : Matrix (Fin n) (Fin k) ℝ)
    (ρ : ℝ) :
    let _ : SeminormedAddCommGroup (Matrix (Fin n) (Fin k) ℝ) :=
      Matrix.frobeniusSeminormedAddCommGroup
    A ∈ frobeniusMatrixBall Ahat ρ ↔ ‖A - Ahat‖ ≤ ρ := by
  let _ : SeminormedAddCommGroup (Matrix (Fin n) (Fin k) ℝ) :=
    Matrix.frobeniusSeminormedAddCommGroup
  dsimp only
  rw [mem_frobeniusMatrixBall_iff, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hentry : (∑ i : Fin n, ∑ j : Fin k, ‖(A - Ahat) i j‖ ^ (2 : ℝ)) =
      ∑ i : Fin n, ∑ j : Fin k, (A i j - Ahat i j) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hentry]

/-- For `ρ < 0`, the Frobenius matrix ball is empty. -/
theorem frobeniusMatrixBall_eq_empty_of_neg {n k : ℕ} (Ahat : Matrix (Fin n) (Fin k) ℝ)
    {ρ : ℝ} (hρ : ρ < 0) :
    frobeniusMatrixBall Ahat ρ = ∅ := by
  ext A; simp only [mem_frobeniusMatrixBall_iff, mem_empty_iff_false, iff_false, not_le]
  exact hρ.trans_le (Real.sqrt_nonneg _)

/-- For `0 ≤ ρ`, the nominal matrix `Ahat` belongs to `frobeniusMatrixBall Ahat ρ`. -/
theorem self_mem_frobeniusMatrixBall {n k : ℕ} (Ahat : Matrix (Fin n) (Fin k) ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Ahat ∈ frobeniusMatrixBall Ahat ρ := by
  simp [mem_frobeniusMatrixBall_iff, hρ]

private lemma norm_sq_euclideanSpace {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    ‖v‖ ^ 2 = ∑ j : Fin m, (v.ofLp j) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; simp

private lemma toEuclideanLin_ofLp_apply {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) (i : Fin n) :
    (M.toEuclideanLin x).ofLp i = ∑ j : Fin k, M i j * x.ofLp j := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma norm_toEuclideanLin_sq_le_frobenius {n k : ℕ} (Δ : Matrix (Fin n) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    ‖Δ.toEuclideanLin x‖ ^ 2 ≤ (∑ i : Fin n, ∑ j : Fin k, (Δ i j) ^ 2) * ‖x‖ ^ 2 := by
  rw [norm_sq_euclideanSpace, norm_sq_euclideanSpace, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [toEuclideanLin_ofLp_apply]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ Δ i j) (fun j ↦ x.ofLp j)

private lemma exists_unit_vec_smul_eq {n : ℕ} (hn : 0 < n) (r : EuclideanSpace ℝ (Fin n)) :
    ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ ‖r‖ • u = r := by
  by_cases hr : r = 0
  · exact ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), by simp, by simp [hr]⟩
  · have hpos : 0 < ‖r‖ := norm_pos_iff.mpr hr
    refine ⟨(‖r‖)⁻¹ • r, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    · rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

private lemma sum_sq_rankOne_matrix {n k : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin k)) :
    (∑ i : Fin n, ∑ j : Fin k, (c * u.ofLp i * x.ofLp j) ^ 2) = c ^ 2 * ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_sq_euclideanSpace u, norm_sq_euclideanSpace x]
  calc (∑ i : Fin n, ∑ j : Fin k, (c * u.ofLp i * x.ofLp j) ^ 2)
      = ∑ i : Fin n, (c ^ 2 * u.ofLp i ^ 2) * ∑ j : Fin k, x.ofLp j ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = c ^ 2 * (∑ i : Fin n, u.ofLp i ^ 2) * ∑ j : Fin k, x.ofLp j ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]

private lemma toEuclideanLin_rankOne_matrix {n k : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin k)) :
    (Matrix.of fun i j ↦ c * u.ofLp i * x.ofLp j).toEuclideanLin x = (c * ‖x‖ ^ 2) • u := by
  ext i
  rw [toEuclideanLin_ofLp_apply]
  simp only [Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, norm_sq_euclideanSpace x,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma exists_isMinOn_of_coercive {k : ℕ} {φ : EuclideanSpace ℝ (Fin k) → ℝ}
    (hcont : Continuous φ) {R : ℝ} (hR : 0 ≤ R) (hcoerc : ∀ x, R < ‖x‖ → φ 0 ≤ φ x) :
    ∃ x₀ : EuclideanSpace ℝ (Fin k), IsMinOn φ univ x₀ := by
  obtain ⟨x₀, _, hx₀_min⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) R).exists_isMinOn
    (Metric.nonempty_closedBall.mpr hR) hcont.continuousOn
  refine ⟨x₀, fun x _ ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R
  · exact hx₀_min hx
  · exact (hx₀_min (by simpa [Metric.mem_closedBall] using hR)).trans
      (hcoerc x (by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx))

/-- **Tikhonov upper bound**: for every `A ∈ B^F_ρ(Â)`,
`‖A x - b‖₂² ≤ (‖Â x - b‖₂ + ρ ‖x‖₂)²`. -/
theorem classicalLeastSquaresResidual_le_tikhonov {n k : ℕ}
    {Ahat A : Matrix (Fin n) (Fin k) ℝ} (b : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin k)) {ρ : ℝ} (hA : A ∈ frobeniusMatrixBall Ahat ρ) :
    classicalLeastSquaresResidual A b x ≤ (‖Ahat.toEuclideanLin x - b‖ + ρ * ‖x‖) ^ 2 := by
  have hρ : 0 ≤ ρ := (Real.sqrt_nonneg _).trans hA
  have hsum := (mem_frobeniusMatrixBall_iff_sum_sq_le hρ).mp hA
  have hsq : ‖(A - Ahat).toEuclideanLin x‖ ^ 2 ≤ (ρ * ‖x‖) ^ 2 :=
    (norm_toEuclideanLin_sq_le_frobenius (A - Ahat) x).trans
      ((mul_le_mul_of_nonneg_right hsum (sq_nonneg _)).trans_eq (by ring))
  have hnorm_delta : ‖(A - Ahat).toEuclideanLin x‖ ≤ ρ * ‖x‖ := by
    nlinarith [mul_nonneg hρ (norm_nonneg x), norm_nonneg ((A - Ahat).toEuclideanLin x)]
  have hdecomp : A.toEuclideanLin x - b =
      (Ahat.toEuclideanLin x - b) + (A - Ahat).toEuclideanLin x := by
    rw [map_sub, LinearMap.sub_apply]; module
  rw [classicalLeastSquaresResidual_apply]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [hdecomp]; linarith [norm_add_le (Ahat.toEuclideanLin x - b) ((A - Ahat).toEuclideanLin x)]

/-- **Tikhonov worst-case attainment**: when `0 < n` and `0 ≤ ρ`, there exists an explicit
rank-one perturbation `A_* ∈ B^F_ρ(Â)` attaining `(‖Â x - b‖₂ + ρ ‖x‖₂)²`. -/
theorem exists_mem_frobeniusMatrixBall_eq_tikhonov {n k : ℕ} (hn : 0 < n)
    (Ahat : Matrix (Fin n) (Fin k) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin k)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ A ∈ frobeniusMatrixBall Ahat ρ,
      classicalLeastSquaresResidual A b x = (‖Ahat.toEuclideanLin x - b‖ + ρ * ‖x‖) ^ 2 := by
  by_cases hx : x = 0
  · exact ⟨Ahat, self_mem_frobeniusMatrixBall Ahat hρ, by simp [hx]⟩
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set r : EuclideanSpace ℝ (Fin n) := Ahat.toEuclideanLin x - b
    obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_vec_smul_eq hn r
    let Δ : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦ (ρ / ‖x‖) * u.ofLp i * x.ofLp j
    refine ⟨Ahat + Δ, ?_, ?_⟩
    · rw [mem_frobeniusMatrixBall_iff_sum_sq_le hρ]
      simp only [Δ, Matrix.add_apply, Matrix.of_apply, add_sub_cancel_left]
      rw [sum_sq_rankOne_matrix, hu_norm, one_pow, mul_one, div_pow,
        div_mul_cancel₀ _ (pow_ne_zero 2 hx_pos.ne')]
    · have hΔx : Δ.toEuclideanLin x = (ρ * ‖x‖) • u := by
        rw [toEuclideanLin_rankOne_matrix]; congr 1; have hne : ‖x‖ ≠ 0 := hx_pos.ne'; field_simp
      have hres : (Ahat + Δ).toEuclideanLin x - b = (‖r‖ + ρ * ‖x‖) • u := by
        calc (Ahat + Δ).toEuclideanLin x - b
            = r + Δ.toEuclideanLin x := by simp only [r, map_add, LinearMap.add_apply]; module
          _ = ‖r‖ • u + (ρ * ‖x‖) • u := congrArg₂ (· + ·) hu_eq.symm hΔx
          _ = (‖r‖ + ρ * ‖x‖) • u := (add_smul _ _ _).symm
      rw [classicalLeastSquaresResidual_apply, hres, norm_smul, hu_norm, mul_one,
        Real.norm_of_nonneg (add_nonneg (norm_nonneg r) (mul_nonneg hρ hx_pos.le))]

/-- **Exact Tikhonov closed form for Frobenius-ball robust least squares**: for `0 < n` and
`0 ≤ ρ`, `(‖Â x - b‖₂ + ρ ‖x‖₂)²` is the greatest value of `‖A x - b‖₂²` over `A ∈ B^F_ρ(Â)`. -/
theorem isGreatest_frobeniusRobustLeastSquares {n k : ℕ} (hn : 0 < n)
    (Ahat : Matrix (Fin n) (Fin k) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin k)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsGreatest ((fun A ↦ classicalLeastSquaresResidual A b x) '' frobeniusMatrixBall Ahat ρ)
      ((‖Ahat.toEuclideanLin x - b‖ + ρ * ‖x‖) ^ 2) := by
  refine ⟨?_, fun _ ⟨A, hA, hEq⟩ ↦ hEq ▸ classicalLeastSquaresResidual_le_tikhonov b x hA⟩
  obtain ⟨A, hA, hEq⟩ := exists_mem_frobeniusMatrixBall_eq_tikhonov hn Ahat b x hρ
  exact ⟨A, hA, hEq⟩

/-- Existence of a global outer minimizer `x_* ∈ ℝᵏ` for the Tikhonov worst-case least-squares
objective (`0 ≤ ρ`). -/
theorem exists_isMinOn_tikhonovRobustObjective {n k : ℕ} (Ahat : Matrix (Fin n) (Fin k) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ x₀ : EuclideanSpace ℝ (Fin k),
      IsMinOn (fun x ↦ (‖Ahat.toEuclideanLin x - b‖ + ρ * ‖x‖) ^ 2) univ x₀ := by
  rcases hρ.eq_or_lt with rfl | hρ_pos
  · obtain ⟨x₀, hx₀, _, _⟩ := exists_isMinOn_classicalLeastSquaresResidual Ahat b
    exact ⟨x₀, by simpa [classicalLeastSquaresResidual_def] using hx₀⟩
  · refine exists_isMinOn_of_coercive
      (((((ContinuousLinearMap.continuous
        (LinearMap.toContinuousLinearMap Ahat.toEuclideanLin)).sub continuous_const).norm).add
        (continuous_const.mul continuous_norm)).pow 2)
      (div_nonneg (norm_nonneg b) hρ_pos.le) fun x hx ↦ ?_
    have hρx : ‖b‖ < ρ * ‖x‖ := (div_lt_iff₀' hρ_pos).mp hx
    simp only [map_zero, zero_sub, norm_neg, norm_zero, mul_zero, add_zero]
    exact pow_le_pow_left₀ (norm_nonneg b) (by linarith [norm_nonneg (Ahat.toEuclideanLin x - b)]) 2

/-! ### 3. El Ghaoui–Lebret Joint Data-Matrix Robust Least Squares -/

/-- Closed Frobenius uncertainty ball `B^F_ρ([Â b̂])` on augmented data pairs
`(A, b) ∈ ℝ^{n × k} × ℝⁿ`: `√(‖A - Â‖_F² + ‖b - b̂‖₂²) ≤ ρ`. -/
def elGhaouiBall {n k : ℕ} (Ahat : Matrix (Fin n) (Fin k) ℝ)
    (bhat : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    Set (Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n)) :=
  {p | Real.sqrt ((∑ i : Fin n, ∑ j : Fin k, (p.1 i j - Ahat i j) ^ 2) + ‖p.2 - bhat‖ ^ 2) ≤ ρ}

theorem elGhaouiBall_def {n k : ℕ} (Ahat : Matrix (Fin n) (Fin k) ℝ)
    (bhat : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    elGhaouiBall Ahat bhat ρ =
      {p | Real.sqrt ((∑ i : Fin n, ∑ j : Fin k, (p.1 i j - Ahat i j) ^ 2) +
        ‖p.2 - bhat‖ ^ 2) ≤ ρ} := by rfl

@[simp]
theorem mem_elGhaouiBall_iff {n k : ℕ} {Ahat : Matrix (Fin n) (Fin k) ℝ}
    {bhat : EuclideanSpace ℝ (Fin n)} {ρ : ℝ}
    {p : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n)} :
    p ∈ elGhaouiBall Ahat bhat ρ ↔
      Real.sqrt ((∑ i : Fin n, ∑ j : Fin k, (p.1 i j - Ahat i j) ^ 2) +
        ‖p.2 - bhat‖ ^ 2) ≤ ρ := by rfl

/-- For `0 ≤ ρ`, `(A, b) ∈ elGhaouiBall Ahat bhat ρ` iff `‖A - Â‖_F² + ‖b - b̂‖₂² ≤ ρ²`. -/
theorem mem_elGhaouiBall_iff_sum_sq_le {n k : ℕ} {Ahat : Matrix (Fin n) (Fin k) ℝ}
    {bhat : EuclideanSpace ℝ (Fin n)} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {p : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n)} :
    p ∈ elGhaouiBall Ahat bhat ρ ↔
      (∑ i : Fin n, ∑ j : Fin k, (p.1 i j - Ahat i j) ^ 2) + ‖p.2 - bhat‖ ^ 2 ≤ ρ ^ 2 := by
  rw [mem_elGhaouiBall_iff, Real.sqrt_le_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hρ, h⟩⟩

/-- For `0 ≤ ρ`, the nominal pair `(Ahat, bhat)` belongs to `elGhaouiBall Ahat bhat ρ`. -/
theorem self_mem_elGhaouiBall {n k : ℕ} (Ahat : Matrix (Fin n) (Fin k) ℝ)
    (bhat : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (Ahat, bhat) ∈ elGhaouiBall Ahat bhat ρ := by
  simp [mem_elGhaouiBall_iff, hρ]

/-- **El Ghaoui–Lebret upper bound**: for every `(A, b) ∈ B^F_ρ([Â b̂])`,
`‖A x - b‖₂² ≤ (‖Â x - b̂‖₂ + ρ √(‖x‖₂² + 1))²`. -/
theorem classicalLeastSquaresResidual_le_elGhaoui {n k : ℕ}
    {Ahat : Matrix (Fin n) (Fin k) ℝ} {bhat : EuclideanSpace ℝ (Fin n)}
    {p : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n)}
    (x : EuclideanSpace ℝ (Fin k)) {ρ : ℝ} (hp : p ∈ elGhaouiBall Ahat bhat ρ) :
    classicalLeastSquaresResidual p.1 p.2 x ≤
      (‖Ahat.toEuclideanLin x - bhat‖ + ρ * Real.sqrt (‖x‖ ^ 2 + 1)) ^ 2 := by
  have hρ : 0 ≤ ρ := (Real.sqrt_nonneg _).trans hp
  have hsum := (mem_elGhaouiBall_iff_sum_sq_le hρ).mp hp
  set ΔA : Matrix (Fin n) (Fin k) ℝ := p.1 - Ahat
  set Δb : EuclideanSpace ℝ (Fin n) := p.2 - bhat
  have hrow : ∀ i : Fin n, ((ΔA.toEuclideanLin x - Δb).ofLp i) ^ 2 ≤
      ((∑ j : Fin k, (ΔA i j) ^ 2) + (Δb.ofLp i) ^ 2) * (‖x‖ ^ 2 + 1) := by
    intro i
    set SA : ℝ := ∑ j : Fin k, (ΔA i j) ^ 2
    set α : ℝ := Real.sqrt SA
    have hα_sq : α ^ 2 = SA := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hcs : (∑ j : Fin k, ΔA i j * x.ofLp j) ^ 2 ≤ (α * ‖x‖) ^ 2 := by
      rw [mul_pow, hα_sq, norm_sq_euclideanSpace]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ΔA i j) (fun j ↦ x.ofLp j)
    have habs_S : |∑ j : Fin k, ΔA i j * x.ofLp j| ≤ α * ‖x‖ := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))]
      exact Real.sqrt_le_sqrt hcs
    have habs_diff : |(ΔA.toEuclideanLin x - Δb).ofLp i| ≤ α * ‖x‖ + |Δb.ofLp i| := by
      simp only [PiLp.sub_apply, toEuclideanLin_ofLp_apply]
      linarith [abs_sub (∑ j : Fin k, ΔA i j * x.ofLp j) (Δb.ofLp i), habs_S]
    have hsq1 : ((ΔA.toEuclideanLin x - Δb).ofLp i) ^ 2 ≤ (α * ‖x‖ + |Δb.ofLp i|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs_diff 2
    have hid : (SA + (Δb.ofLp i) ^ 2) * (‖x‖ ^ 2 + 1) - (α * ‖x‖ + |Δb.ofLp i|) ^ 2 =
        (α - |Δb.ofLp i| * ‖x‖) ^ 2 := by
      rw [← hα_sq, ← sq_abs (Δb.ofLp i)]; ring
    nlinarith [sq_nonneg (α - |Δb.ofLp i| * ‖x‖), hsq1, hid]
  have hnorm_sq : ‖ΔA.toEuclideanLin x - Δb‖ ^ 2 ≤ (ρ * Real.sqrt (‖x‖ ^ 2 + 1)) ^ 2 := by
    rw [norm_sq_euclideanSpace (ΔA.toEuclideanLin x - Δb)]
    calc (∑ i : Fin n, ((ΔA.toEuclideanLin x - Δb).ofLp i) ^ 2)
        ≤ ∑ i : Fin n, (((∑ j : Fin k, (ΔA i j) ^ 2) + (Δb.ofLp i) ^ 2) * (‖x‖ ^ 2 + 1)) :=
          Finset.sum_le_sum fun i _ ↦ hrow i
      _ = ((∑ i : Fin n, ∑ j : Fin k, (ΔA i j) ^ 2) + ‖Δb‖ ^ 2) * (‖x‖ ^ 2 + 1) := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, norm_sq_euclideanSpace Δb]
      _ ≤ ρ ^ 2 * (‖x‖ ^ 2 + 1) := mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = (ρ * Real.sqrt (‖x‖ ^ 2 + 1)) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hnorm_delta : ‖ΔA.toEuclideanLin x - Δb‖ ≤ ρ * Real.sqrt (‖x‖ ^ 2 + 1) := by
    nlinarith [mul_nonneg hρ (Real.sqrt_nonneg (‖x‖ ^ 2 + 1)),
      norm_nonneg (ΔA.toEuclideanLin x - Δb)]
  have hdecomp : p.1.toEuclideanLin x - p.2 =
      (Ahat.toEuclideanLin x - bhat) + (ΔA.toEuclideanLin x - Δb) := by
    simp only [ΔA, Δb, map_sub, LinearMap.sub_apply]; module
  rw [classicalLeastSquaresResidual_apply]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [hdecomp]; linarith [norm_add_le (Ahat.toEuclideanLin x - bhat) (ΔA.toEuclideanLin x - Δb)]

/-- **El Ghaoui–Lebret worst-case attainment**: when `0 < n` and `0 ≤ ρ`, there exists an explicit
augmented perturbation `(A_*, b_*) ∈ B^F_ρ([Â b̂])` attaining
`(‖Â x - b̂‖₂ + ρ √(‖x‖₂² + 1))²`. -/
theorem exists_mem_elGhaouiBall_eq {n k : ℕ} (hn : 0 < n)
    (Ahat : Matrix (Fin n) (Fin k) ℝ) (bhat : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin k)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ p ∈ elGhaouiBall Ahat bhat ρ,
      classicalLeastSquaresResidual p.1 p.2 x =
        (‖Ahat.toEuclideanLin x - bhat‖ + ρ * Real.sqrt (‖x‖ ^ 2 + 1)) ^ 2 := by
  set w : ℝ := Real.sqrt (‖x‖ ^ 2 + 1)
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by positivity)
  have hw_sq : w ^ 2 = ‖x‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  set r : EuclideanSpace ℝ (Fin n) := Ahat.toEuclideanLin x - bhat
  obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_vec_smul_eq hn r
  let ΔA : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦ (ρ / w) * u.ofLp i * x.ofLp j
  let Δb : EuclideanSpace ℝ (Fin n) := -((ρ / w) • u)
  refine ⟨(Ahat + ΔA, bhat + Δb), ?_, ?_⟩
  · rw [mem_elGhaouiBall_iff_sum_sq_le hρ]
    simp only [ΔA, Δb, Matrix.add_apply, Matrix.of_apply, add_sub_cancel_left, norm_neg,
      norm_smul, hu_norm, mul_one, Real.norm_eq_abs, sq_abs]
    rw [sum_sq_rankOne_matrix, hu_norm, one_pow, mul_one]
    have htot : (ρ / w) ^ 2 * ‖x‖ ^ 2 + (ρ / w) ^ 2 = ρ ^ 2 := by
      calc (ρ / w) ^ 2 * ‖x‖ ^ 2 + (ρ / w) ^ 2
          = (ρ ^ 2 / w ^ 2) * w ^ 2 := by rw [div_pow, hw_sq]; ring
        _ = ρ ^ 2 := div_mul_cancel₀ _ (pow_ne_zero 2 hw_pos.ne')
    exact htot.le
  · have hpert : ΔA.toEuclideanLin x - Δb = (ρ * w) • u := by
      rw [toEuclideanLin_rankOne_matrix]; dsimp only [Δb]; rw [sub_neg_eq_add, ← add_smul]
      congr 1; have hw_ne : w ≠ 0 := hw_pos.ne'
      calc (ρ / w) * ‖x‖ ^ 2 + ρ / w = (ρ / w) * w ^ 2 := by rw [hw_sq]; ring
        _ = ρ * w := by field_simp
    have hres : (Ahat + ΔA).toEuclideanLin x - (bhat + Δb) = (‖r‖ + ρ * w) • u := by
      calc (Ahat + ΔA).toEuclideanLin x - (bhat + Δb)
          = r + (ΔA.toEuclideanLin x - Δb) := by simp only [r, map_add, LinearMap.add_apply]; module
        _ = ‖r‖ • u + (ρ * w) • u := congrArg₂ (· + ·) hu_eq.symm hpert
        _ = (‖r‖ + ρ * w) • u := (add_smul _ _ _).symm
    rw [classicalLeastSquaresResidual_apply, hres, norm_smul, hu_norm, mul_one,
      Real.norm_of_nonneg (add_nonneg (norm_nonneg r) (mul_nonneg hρ hw_pos.le))]

/-- **Exact El Ghaoui–Lebret closed form** (El Ghaoui & Lebret 1997): when `0 < n` and `0 ≤ ρ`,
`(‖Â x - b̂‖₂ + ρ √(‖x‖₂² + 1))²` is the greatest value of `‖A x - b‖₂²` over
`(A, b) ∈ B^F_ρ([Â b̂])`. -/
theorem isGreatest_elGhaouiRobustLeastSquares {n k : ℕ} (hn : 0 < n)
    (Ahat : Matrix (Fin n) (Fin k) ℝ) (bhat : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin k)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsGreatest ((fun p ↦ classicalLeastSquaresResidual p.1 p.2 x) '' elGhaouiBall Ahat bhat ρ)
      ((‖Ahat.toEuclideanLin x - bhat‖ + ρ * Real.sqrt (‖x‖ ^ 2 + 1)) ^ 2) := by
  refine ⟨?_, fun _ ⟨p, hp, hEq⟩ ↦ hEq ▸ classicalLeastSquaresResidual_le_elGhaoui x hp⟩
  obtain ⟨p, hp, hEq⟩ := exists_mem_elGhaouiBall_eq hn Ahat bhat x hρ
  exact ⟨p, hp, hEq⟩

/-- Existence of a global outer minimizer `x_* ∈ ℝᵏ` for the El Ghaoui–Lebret worst-case
least-squares objective (`0 ≤ ρ`). -/
theorem exists_isMinOn_elGhaouiRobustObjective {n k : ℕ} (Ahat : Matrix (Fin n) (Fin k) ℝ)
    (bhat : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ x₀ : EuclideanSpace ℝ (Fin k),
      IsMinOn (fun x ↦ (‖Ahat.toEuclideanLin x - bhat‖ + ρ * Real.sqrt (‖x‖ ^ 2 + 1)) ^ 2)
        univ x₀ := by
  rcases hρ.eq_or_lt with rfl | hρ_pos
  · obtain ⟨x₀, hx₀, _, _⟩ := exists_isMinOn_classicalLeastSquaresResidual Ahat bhat
    exact ⟨x₀, by simpa [classicalLeastSquaresResidual_def] using hx₀⟩
  · refine exists_isMinOn_of_coercive
      (((((ContinuousLinearMap.continuous
        (LinearMap.toContinuousLinearMap Ahat.toEuclideanLin)).sub continuous_const).norm).add
        (continuous_const.mul (((continuous_norm.pow 2).add continuous_const).sqrt))).pow 2)
      (div_nonneg (add_nonneg (norm_nonneg bhat) hρ_pos.le) hρ_pos.le) fun x hx ↦ ?_
    have hx_le : ‖x‖ ≤ Real.sqrt (‖x‖ ^ 2 + 1) := Real.le_sqrt_of_sq_le (by linarith)
    have hρx : ‖bhat‖ + ρ < ρ * Real.sqrt (‖x‖ ^ 2 + 1) :=
      ((div_lt_iff₀' hρ_pos).mp hx).trans_le (mul_le_mul_of_nonneg_left hx_le hρ_pos.le)
    simp only [map_zero, zero_sub, norm_neg, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add, Real.sqrt_one, mul_one]
    exact pow_le_pow_left₀ (add_nonneg (norm_nonneg bhat) hρ_pos.le)
      (by linarith [norm_nonneg (Ahat.toEuclideanLin x - bhat)]) 2

/-! ### 4. Geometrically Robust Least Squares on the Grassmannian -/

/-- Geometric least-squares residual cost `f(x, y) = ‖P_y x - b‖₂²` on the Riemannian product
manifold `ℝⁿ × Gr(k, n)`, where `P_y` is the orthogonal projection onto the `k`-plane `y`. -/
def geoLeastSquaresCost {k n : ℕ} (b : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) ×
      TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n)) : ℝ :=
  ‖TauCeti.finiteGrassmannian.starProjectionMap p.2.ofWithMetric p.1 - b‖ ^ 2

theorem geoLeastSquaresCost_def {k n : ℕ} (b : EuclideanSpace ℝ (Fin n)) :
    geoLeastSquaresCost (k := k) b =
      fun p ↦ ‖TauCeti.finiteGrassmannian.starProjectionMap p.2.ofWithMetric p.1 - b‖ ^ 2 := by
  rfl

@[simp]
theorem geoLeastSquaresCost_apply {k n : ℕ} (b : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) ×
      TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n)) :
    geoLeastSquaresCost b p =
      ‖TauCeti.finiteGrassmannian.starProjectionMap p.2.ofWithMetric p.1 - b‖ ^ 2 := by rfl

/-- Nonnegativity of `geoLeastSquaresCost`. -/
theorem geoLeastSquaresCost_nonneg {k n : ℕ} (b : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) ×
      TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n)) :
    0 ≤ geoLeastSquaresCost b p := by
  rw [geoLeastSquaresCost_apply]; exact sq_nonneg _

/-- Orthogonal Pythagorean decomposition `‖P_y x - b‖₂² = ‖P_y (x - b)‖₂² + ‖P_y b - b‖₂²`. -/
theorem geoLeastSquaresCost_eq_add_orth {k n : ℕ} (b x : EuclideanSpace ℝ (Fin n))
    (y : TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n)) :
    geoLeastSquaresCost b (x, y) =
      ‖TauCeti.finiteGrassmannian.starProjectionMap y.ofWithMetric (x - b)‖ ^ 2 +
        ‖TauCeti.finiteGrassmannian.starProjectionMap y.ofWithMetric b - b‖ ^ 2 := by
  set U := y.ofWithMetric.toEuclidean
  set u := TauCeti.finiteGrassmannian.starProjectionMap y.ofWithMetric (x - b)
  set v := TauCeti.finiteGrassmannian.starProjectionMap y.ofWithMetric b - b
  have hu : u ∈ U := by
    dsimp only [u]; rw [TauCeti.finiteGrassmannian.starProjectionMap_def]
    exact U.starProjection_apply_mem (x - b)
  have horth : ⟪u, v⟫ = 0 := by
    rw [show v = -(b - U.starProjection b) by
        simp [v, U, TauCeti.finiteGrassmannian.starProjectionMap_def],
      inner_neg_right, real_inner_comm, U.starProjection_inner_eq_zero b u hu, neg_zero]
  have hsum : TauCeti.finiteGrassmannian.starProjectionMap y.ofWithMetric x - b = u + v := by
    simp only [u, v, map_sub]; abel
  rw [geoLeastSquaresCost_apply, hsum, norm_add_sq_real, horth]
  ring

/-- For every `x` and `y`, `geoLeastSquaresCost b (b, y) ≤ geoLeastSquaresCost b (x, y)`. -/
theorem geoLeastSquaresCost_self_le {k n : ℕ} (b x : EuclideanSpace ℝ (Fin n))
    (y : TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n)) :
    geoLeastSquaresCost b (b, y) ≤ geoLeastSquaresCost b (x, y) := by
  rw [geoLeastSquaresCost_eq_add_orth b x y, geoLeastSquaresCost_apply]
  nlinarith [sq_nonneg ‖TauCeti.finiteGrassmannian.starProjectionMap y.ofWithMetric (x - b)‖]

/-- Global minimization criterion in `x` for fixed `y ∈ Gr(k, n)`: `x₀` minimizes
`x ↦ geoLeastSquaresCost b (x, y)` on `ℝⁿ` iff `P_y x₀ = P_y b`. -/
theorem isMinOn_geoLeastSquaresCost_left_iff {k n : ℕ} (b : EuclideanSpace ℝ (Fin n))
    (y : TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun x ↦ geoLeastSquaresCost b (x, y)) univ x₀ ↔
      TauCeti.finiteGrassmannian.starProjectionMap y.ofWithMetric x₀ =
        TauCeti.finiteGrassmannian.starProjectionMap y.ofWithMetric b := by
  constructor
  · intro hmin
    have hle : geoLeastSquaresCost b (x₀, y) ≤ geoLeastSquaresCost b (b, y) := hmin (mem_univ b)
    rw [geoLeastSquaresCost_eq_add_orth b x₀ y, geoLeastSquaresCost_apply] at hle
    have h0 : TauCeti.finiteGrassmannian.starProjectionMap y.ofWithMetric (x₀ - b) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))
    rwa [map_sub, sub_eq_zero] at h0
  · intro hEq x _
    change geoLeastSquaresCost b (x₀, y) ≤ geoLeastSquaresCost b (x, y)
    rw [geoLeastSquaresCost_eq_add_orth b x₀ y, geoLeastSquaresCost_eq_add_orth b x y, map_sub,
      hEq, sub_self, norm_zero]
    nlinarith [sq_nonneg ‖TauCeti.finiteGrassmannian.starProjectionMap y.ofWithMetric (x - b)‖]

/-- Convexity of `geoLeastSquaresCost` in its first variable `x ∈ ℝⁿ` for fixed `y ∈ Gr(k, n)`. -/
theorem convexOn_geoLeastSquaresCost_left {k n : ℕ} (b : EuclideanSpace ℝ (Fin n))
    (y : TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n)) :
    ConvexOn ℝ univ (fun x ↦ geoLeastSquaresCost b (x, y)) := by
  have heq : (fun x ↦ geoLeastSquaresCost b (x, y)) = fun x ↦
      ‖(TauCeti.finiteGrassmannian.starProjectionMap y.ofWithMetric).toLinearMap x - b‖ ^ 2 := by
    ext x; simp
  rw [heq]
  exact convexOn_norm_sq_linear_sub
    (TauCeti.finiteGrassmannian.starProjectionMap y.ofWithMetric).toLinearMap b

/-- **Geodesic non-concavity and non-convexity of `geoLeastSquaresCost` in `y` on `Gr(1, 2)`**:
there exist a non-constant all-time Riemannian geodesic `γ : ℝ → Gr(1, 2)` (`γ 0 ≠ γ 1`),
an observation `b ∈ ℝ²`, and vectors `x₁, x₂ ∈ ℝ²` such that `t ↦ geoLeastSquaresCost b (x₁, γ t)`
is not concave on `[0, 1]` and `t ↦ geoLeastSquaresCost b (x₂, γ t)` is not convex on `[0, 1]`. -/
theorem exists_not_concave_geoLeastSquaresCost_right :
    ∃ (b x₁ x₂ : EuclideanSpace ℝ (Fin 2))
      (γ : ℝ → TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric 1 2)),
      TauCeti.Manifold.IsGeodesicCurve 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) γ ∧
      γ 0 ≠ γ 1 ∧
      ¬ ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ geoLeastSquaresCost b (x₁, γ t)) ∧
      ¬ ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ geoLeastSquaresCost b (x₂, γ t)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have horth01 : ⟪e₀, e₁⟫ = 0 := by simp [e₀, e₁, PiLp.inner_apply]
  have horth10 : ⟪e₁, e₀⟫ = 0 := by rw [real_inner_comm, horth01]
  let u₀ : EuclideanSpace ℝ (Fin 2) := (1 / Real.sqrt 2) • (e₀ - e₁)
  let q₀ : EuclideanSpace ℝ (Fin 2) := (1 / Real.sqrt 2) • (e₀ + e₁)
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hsq : ‖e₀ - e₁‖ ^ 2 = 2 := by rw [norm_sub_sq_real, he₀, he₁, horth01]; norm_num
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← Real.sqrt_sq (norm_nonneg (e₀ - e₁)),
      hsq, one_div_mul_cancel (by positivity)]
  have hq₀_norm : ‖q₀‖ = 1 := by
    have hsq : ‖e₀ + e₁‖ ^ 2 = 2 := by rw [norm_add_sq_real, he₀, he₁, horth01]; norm_num
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← Real.sqrt_sq (norm_nonneg (e₀ + e₁)),
      hsq, one_div_mul_cancel (by positivity)]
  let pS : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨u₀, mem_sphere_zero_iff_norm.mpr hu₀_norm⟩
  let qS : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨q₀, mem_sphere_zero_iff_norm.mpr hq₀_norm⟩
  have hpq : ⟪(pS : EuclideanSpace ℝ (Fin 2)), (qS : EuclideanSpace ℝ (Fin 2))⟫ = 0 := by
    change ⟪u₀, q₀⟫ = 0
    simp only [u₀, q₀, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
      inner_add_right, real_inner_self_eq_norm_sq, he₀, he₁, horth01, horth10]
    ring
  let γ_raw : ℝ → TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric 1 2) :=
    (Grassmannian.realProjectiveRiemannianIsometry 1) ∘
      (TauCeti.RealProjectiveSpace.projWithMetric 1) ∘ (TauCeti.sphereGreatCircle pS qS hpq)
  let γ : ℝ → TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric 1 2) :=
    γ_raw ∘ fun t : ℝ ↦ (Real.pi / 2) * t + 0
  have hgeo : TauCeti.Manifold.IsGeodesicCurve 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) γ := by
    have hs : TauCeti.Manifold.IsGeodesicCurve (𝓡 1) (TauCeti.sphereGreatCircle pS qS hpq) :=
      TauCeti.isGeodesicCurve_sphereGreatCircle pS qS hpq
    have hproj : TauCeti.Manifold.IsGeodesicCurve (𝓡 1)
        ((TauCeti.RealProjectiveSpace.projWithMetric 1) ∘
          TauCeti.sphereGreatCircle pS qS hpq) := by
      rw [← TauCeti.Manifold.isGeodesicCurveOn_univ] at hs ⊢
      exact (TauCeti.RealProjectiveSpace.isLocalRiemannianIsometry_projWithMetric
        1).isGeodesicCurveOn_comp hs
    exact ((Grassmannian.realProjectiveRiemannianIsometry
      1).isGeodesicCurve_comp_iff.mpr hproj).comp_affine (Real.pi / 2) 0
  have hcost : ∀ (t : ℝ) (w : EuclideanSpace ℝ (Fin 2)),
      geoLeastSquaresCost 0 (w, γ t) =
        ⟪(TauCeti.sphereGreatCircle pS qS hpq ((Real.pi / 2) * t) : EuclideanSpace ℝ (Fin 2)),
          w⟫ ^ 2 := by
    intro t w
    rw [geoLeastSquaresCost_apply, sub_zero]
    dsimp only [γ, γ_raw, Function.comp_apply]
    simp only [add_zero, Grassmannian.coe_realProjectiveRiemannianIsometry,
      Grassmannian.realProjectiveWithMetricEquiv_apply,
      TauCeti.WithMetric.ofWithMetric_toWithMetric,
      TauCeti.RealProjectiveSpace.ofWithMetric_projWithMetric,
      TauCeti.finiteGrassmannian.starProjectionMap_realProjectiveHomeomorph_mk,
      norm_smul, mem_sphere_zero_iff_norm.mp (TauCeti.sphereGreatCircle pS qS hpq _).2,
      mul_one, Real.norm_eq_abs, sq_abs]
  have hmid_vec : (TauCeti.sphereGreatCircle pS qS hpq ((Real.pi / 2) * (1 / 2)) :
      EuclideanSpace ℝ (Fin 2)) = e₀ := by
    rw [TauCeti.coe_sphereGreatCircle, show (Real.pi / 2) * (1 / 2 : ℝ) = Real.pi / 4 by ring,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    change (Real.sqrt 2 / 2) • ((1 / Real.sqrt 2) • (e₀ - e₁)) +
      (Real.sqrt 2 / 2) • ((1 / Real.sqrt 2) • (e₀ + e₁)) = e₀
    rw [smul_smul, smul_smul, show (Real.sqrt 2 / 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) by
      have hs2 : Real.sqrt 2 ≠ 0 := by positivity
      field_simp]
    module
  have hne01 : γ 0 ≠ γ 1 := by
    intro heq
    have hc := congrArg (fun z ↦ geoLeastSquaresCost 0 (u₀, z)) heq
    rw [hcost 0 u₀, hcost 1 u₀, mul_zero, mul_one, TauCeti.sphereGreatCircle_zero,
      TauCeti.sphereGreatCircle_pi_div_two] at hc
    have hp_self : ⟪(pS : EuclideanSpace ℝ (Fin 2)), u₀⟫ = 1 := by
      change ⟪u₀, u₀⟫ = 1; rw [real_inner_self_eq_norm_sq, hu₀_norm, one_pow]
    have hqp : ⟪(qS : EuclideanSpace ℝ (Fin 2)), u₀⟫ = 0 := by rw [real_inner_comm]; exact hpq
    rw [hp_self, hqp] at hc; norm_num at hc
  have hs2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hf0_e1 : geoLeastSquaresCost 0 (e₁, γ 0) = 1 / 2 := by
    rw [hcost 0 e₁, mul_zero, TauCeti.sphereGreatCircle_zero]; change ⟪u₀, e₁⟫ ^ 2 = 1 / 2
    simp only [u₀, real_inner_smul_left, inner_sub_left, horth01, real_inner_self_eq_norm_sq, he₁,
      mul_pow, hs2]; norm_num
  have hf1_e1 : geoLeastSquaresCost 0 (e₁, γ 1) = 1 / 2 := by
    rw [hcost 1 e₁, mul_one, TauCeti.sphereGreatCircle_pi_div_two]; change ⟪q₀, e₁⟫ ^ 2 = 1 / 2
    simp only [q₀, real_inner_smul_left, inner_add_left, horth01, real_inner_self_eq_norm_sq, he₁,
      mul_pow, hs2]; norm_num
  have hfmid_e1 : geoLeastSquaresCost 0 (e₁, γ (1 / 2)) = 0 := by
    rw [hcost (1 / 2) e₁, hmid_vec, horth01]; ring
  have hf0_e0 : geoLeastSquaresCost 0 (e₀, γ 0) = 1 / 2 := by
    rw [hcost 0 e₀, mul_zero, TauCeti.sphereGreatCircle_zero]; change ⟪u₀, e₀⟫ ^ 2 = 1 / 2
    simp only [u₀, real_inner_smul_left, inner_sub_left, horth10, real_inner_self_eq_norm_sq, he₀,
      mul_pow, hs2]; norm_num
  have hf1_e0 : geoLeastSquaresCost 0 (e₀, γ 1) = 1 / 2 := by
    rw [hcost 1 e₀, mul_one, TauCeti.sphereGreatCircle_pi_div_two]; change ⟪q₀, e₀⟫ ^ 2 = 1 / 2
    simp only [q₀, real_inner_smul_left, inner_add_left, horth10, real_inner_self_eq_norm_sq, he₀,
      mul_pow, hs2]; norm_num
  have hfmid_e0 : geoLeastSquaresCost 0 (e₀, γ (1 / 2)) = 1 := by
    rw [hcost (1 / 2) e₀, hmid_vec, real_inner_self_eq_norm_sq, he₀]; ring
  have hmid_arg : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 1 / 2 := by norm_num
  refine ⟨0, e₁, e₀, γ, hgeo, hne01, fun hconc ↦ ?_, fun hconv ↦ ?_⟩
  · have hineq := hconc.2 (by norm_num : (0 : ℝ) ∈ Icc 0 1) (by norm_num : (1 : ℝ) ∈ Icc 0 1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hmid_arg] at hineq; simp only [smul_eq_mul, hf0_e1, hf1_e1, hfmid_e1] at hineq; linarith
  · have hineq := hconv.2 (by norm_num : (0 : ℝ) ∈ Icc 0 1) (by norm_num : (1 : ℝ) ∈ Icc 0 1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hmid_arg] at hineq; simp only [smul_eq_mul, hf0_e0, hf1_e0, hfmid_e0] at hineq; linarith

/-- Closed metric uncertainty ball `B^d_ρ(ŷ) = {y ∈ Gr(k, n) | d(y, ŷ) ≤ ρ}` on the Riemannian
Grassmannian with respect to a subspace distance `d`. -/
def grassmannMetricBall {k n : ℕ}
    (d : TauCeti.finiteGrassmannian ℝ k n → TauCeti.finiteGrassmannian ℝ k n → ℝ)
    (yHat : TauCeti.finiteGrassmannian ℝ k n) (ρ : ℝ) :
    Set (TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n)) :=
  {y | d y.ofWithMetric yHat ≤ ρ}

theorem grassmannMetricBall_def {k n : ℕ}
    (d : TauCeti.finiteGrassmannian ℝ k n → TauCeti.finiteGrassmannian ℝ k n → ℝ)
    (yHat : TauCeti.finiteGrassmannian ℝ k n) (ρ : ℝ) :
    grassmannMetricBall d yHat ρ = {y | d y.ofWithMetric yHat ≤ ρ} := by rfl

@[simp]
theorem mem_grassmannMetricBall_iff {k n : ℕ}
    {d : TauCeti.finiteGrassmannian ℝ k n → TauCeti.finiteGrassmannian ℝ k n → ℝ}
    {yHat : TauCeti.finiteGrassmannian ℝ k n} {ρ : ℝ}
    {y : TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n)} :
    y ∈ grassmannMetricBall d yHat ρ ↔ d y.ofWithMetric yHat ≤ ρ := by rfl

/-- Compactness of `grassmannMetricBall d yHat ρ` whenever `y ↦ d(y, yHat)` is continuous. -/
theorem isCompact_grassmannMetricBall {k n : ℕ}
    {d : TauCeti.finiteGrassmannian ℝ k n → TauCeti.finiteGrassmannian ℝ k n → ℝ}
    (yHat : TauCeti.finiteGrassmannian ℝ k n) (ρ : ℝ) (hd : Continuous fun y ↦ d y yHat) :
    IsCompact (grassmannMetricBall d yHat ρ) :=
  (isClosed_Iic.preimage (hd.comp TauCeti.WithMetric.continuous_ofWithMetric)).isCompact

/-- Nonemptiness of `grassmannMetricBall d yHat ρ` when `d yHat yHat = 0` and `0 ≤ ρ`. -/
theorem grassmannMetricBall_nonempty {k n : ℕ}
    {d : TauCeti.finiteGrassmannian ℝ k n → TauCeti.finiteGrassmannian ℝ k n → ℝ}
    (yHat : TauCeti.finiteGrassmannian ℝ k n) {ρ : ℝ} (hd0 : d yHat yHat = 0) (hρ : 0 ≤ ρ) :
    (grassmannMetricBall d yHat ρ).Nonempty :=
  ⟨TauCeti.WithMetric.toWithMetric _ yHat, by simp [mem_grassmannMetricBall_iff, hd0, hρ]⟩

/-- Compactness of the chordal Grassmannian uncertainty ball `B^κ_ρ(ŷ)`. -/
theorem isCompact_grassmannMetricBall_chordalDist {k n : ℕ}
    (yHat : TauCeti.finiteGrassmannian ℝ k n) (ρ : ℝ) :
    IsCompact (grassmannMetricBall TauCeti.finiteGrassmannian.chordalDist yHat ρ) :=
  isCompact_grassmannMetricBall yHat ρ
    (TauCeti.finiteGrassmannian.continuous_chordalDist.comp (continuous_id.prodMk continuous_const))

/-- Nonemptiness of the chordal Grassmannian uncertainty ball `B^κ_ρ(ŷ)` for `0 ≤ ρ`. -/
theorem grassmannMetricBall_chordalDist_nonempty {k n : ℕ}
    (yHat : TauCeti.finiteGrassmannian ℝ k n) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (grassmannMetricBall TauCeti.finiteGrassmannian.chordalDist yHat ρ).Nonempty :=
  grassmannMetricBall_nonempty yHat (TauCeti.finiteGrassmannian.chordalDist_self yHat) hρ

/-- Analyticity (`C^ω`, hence `C^m` for all `m : ℕ∞ω`) of `geoLeastSquaresCost b` on
`ℝⁿ × Gr(k, n)`. -/
theorem contMDiff_geoLeastSquaresCost {k n : ℕ} {m : ℕ∞ω} (b : EuclideanSpace ℝ (Fin n)) :
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, Fin k → Fin (n - k) → ℝ)) 𝓘(ℝ) m
      (geoLeastSquaresCost (k := k) b) := by
  rw [geoLeastSquaresCost_def]
  have hP : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, Fin k → Fin (n - k) → ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) m
      (fun p : EuclideanSpace ℝ (Fin n) ×
          TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n) ↦
        TauCeti.finiteGrassmannian.starProjectionMap p.2.ofWithMetric) :=
    (TauCeti.finiteGrassmannian.contMDiff_starProjectionMap.of_le le_top).comp
      (TauCeti.WithMetric.contMDiff_ofWithMetric.comp contMDiff_snd)
  have heval : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, Fin k → Fin (n - k) → ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) m
      (fun p : EuclideanSpace ℝ (Fin n) ×
          TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n) ↦
        TauCeti.finiteGrassmannian.starProjectionMap p.2.ofWithMetric p.1 - b) :=
    ((isBoundedBilinearMap_apply.contDiff.contMDiff).comp (hP.prodMk_space contMDiff_fst)).sub
      contMDiff_const
  exact (contDiff_norm_sq ℝ).contMDiff.comp heval

/-- For `0 ≤ ρ` and any fixed `x ∈ ℝⁿ`, `y ↦ geoLeastSquaresCost b (x, y)` attains its maximum on
the chordal uncertainty ball `grassmannMetricBall chordalDist yHat ρ`. -/
theorem exists_isMaxOn_geoLeastSquaresCost_chordalBall {k n : ℕ}
    (b x : EuclideanSpace ℝ (Fin n)) (yHat : TauCeti.finiteGrassmannian ℝ k n)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ y₀ ∈ grassmannMetricBall TauCeti.finiteGrassmannian.chordalDist yHat ρ,
      IsMaxOn (fun y ↦ geoLeastSquaresCost b (x, y))
        (grassmannMetricBall TauCeti.finiteGrassmannian.chordalDist yHat ρ) y₀ := by
  have hcont : Continuous (fun y : TauCeti.WithMetric
      (TauCeti.finiteGrassmannian.grassmannianMetric k n) ↦ geoLeastSquaresCost b (x, y)) :=
    (contMDiff_geoLeastSquaresCost (k := k) (m := ω) b).continuous.comp
      (continuous_const.prodMk continuous_id)
  exact (isCompact_grassmannMetricBall_chordalDist yHat ρ).exists_isMaxOn
    (grassmannMetricBall_chordalDist_nonempty yHat hρ) hcont.continuousOn

/-- **Global saddle and constrained local minimax existence for geometrically robust least
squares**: for `0 ≤ ρ`, there exists `y_* ∈ B^κ_ρ(ŷ)` such that `(b, y_*)` is a global saddle
point and constrained `IsLocalMinimaxPoint` of `geoLeastSquaresCost b` on `ℝⁿ × B^κ_ρ(ŷ)`. -/
theorem exists_isLocalMinimaxPoint_geoLeastSquaresCost_chordalBall {k n : ℕ}
    (b : EuclideanSpace ℝ (Fin n)) (yHat : TauCeti.finiteGrassmannian ℝ k n)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ y₀ ∈ grassmannMetricBall TauCeti.finiteGrassmannian.chordalDist yHat ρ,
      (∀ x : EuclideanSpace ℝ (Fin n),
        ∀ y ∈ grassmannMetricBall TauCeti.finiteGrassmannian.chordalDist yHat ρ,
          geoLeastSquaresCost b (b, y) ≤ geoLeastSquaresCost b (b, y₀) ∧
            geoLeastSquaresCost b (b, y₀) ≤ geoLeastSquaresCost b (x, y₀)) ∧
      IsLocalMinimaxPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, Fin k → Fin (n - k) → ℝ)
        (geoLeastSquaresCost b) univ
        (grassmannMetricBall TauCeti.finiteGrassmannian.chordalDist yHat ρ) (b, y₀) := by
  obtain ⟨y₀, hy₀_mem, hy₀_max⟩ := exists_isMaxOn_geoLeastSquaresCost_chordalBall b b yHat hρ
  refine ⟨y₀, hy₀_mem, fun x y hy ↦ ⟨hy₀_max hy, geoLeastSquaresCost_self_le b x y₀⟩, ?_⟩
  rw [isLocalMinimaxPoint_def]
  refine ⟨⟨mem_univ b, hy₀_mem⟩, 1, one_pos, fun _ ↦ 0, fun _ _ ↦ le_rfl, tendsto_const_nhds,
    fun _ _ x _ y hy _ _ ↦ ⟨hy₀_max hy, y₀, hy₀_mem, ?_, geoLeastSquaresCost_self_le b x y₀⟩⟩
  simp [riemannianEDist_self]

/-! ### 5. Chordal Distance via Stiefel Projectors -/

/-- Column matrix `Y ∈ ℝ^{n × k}` associated to an orthonormal Stiefel `k`-frame in `ℝⁿ`. -/
def stiefelMatrix {k n : ℕ} (Y : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) k) :
    Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i l ↦ (Y.1 l).ofLp i

theorem stiefelMatrix_def {k n : ℕ} (Y : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) k) :
    stiefelMatrix Y = Matrix.of fun i l ↦ (Y.1 l).ofLp i := by rfl

@[simp]
theorem stiefelMatrix_apply {k n : ℕ} (Y : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) k)
    (i : Fin n) (l : Fin k) :
    stiefelMatrix Y i l = (Y.1 l).ofLp i := by rfl

/-- Orthonormality of Stiefel columns in matrix form: `Yᵀ Y = I_k`. -/
theorem transpose_stiefelMatrix_mul_self {k n : ℕ}
    (Y : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) k) :
    (stiefelMatrix Y).transpose * stiefelMatrix Y = 1 := by
  have horth : Orthonormal ℝ Y.1 := TauCeti.mem_stiefel_iff.mp Y.2
  ext l m
  simp only [Matrix.mul_apply, Matrix.transpose_apply, stiefelMatrix_apply, Matrix.one_apply]
  have hinner : ⟪Y.1 l, Y.1 m⟫ = ∑ i : Fin n, (Y.1 l).ofLp i * (Y.1 m).ofLp i := by
    simp [PiLp.inner_apply, mul_comm]
  rw [← hinner]
  split_ifs with hlm
  · subst hlm; rw [real_inner_self_eq_norm_sq, horth.1 l, one_pow]
  · exact horth.2 hlm

/-- Orthogonal projector matrix `Y Yᵀ ∈ ℝ^{n × n}` of a Stiefel `k`-frame `Y`. -/
def stiefelProjectorMatrix {k n : ℕ} (Y : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) k) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∑ l : Fin k, (Y.1 l).ofLp i * (Y.1 l).ofLp j

theorem stiefelProjectorMatrix_def {k n : ℕ}
    (Y : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) k) :
    stiefelProjectorMatrix Y =
      Matrix.of fun i j ↦ ∑ l : Fin k, (Y.1 l).ofLp i * (Y.1 l).ofLp j := by rfl

@[simp]
theorem stiefelProjectorMatrix_apply {k n : ℕ}
    (Y : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) k) (i j : Fin n) :
    stiefelProjectorMatrix Y i j = ∑ l : Fin k, (Y.1 l).ofLp i * (Y.1 l).ofLp j := by rfl

/-- Factorization `stiefelProjectorMatrix Y = Y Yᵀ`. -/
theorem stiefelProjectorMatrix_eq_mul_transpose {k n : ℕ}
    (Y : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) k) :
    stiefelProjectorMatrix Y = stiefelMatrix Y * (stiefelMatrix Y).transpose := by
  ext i j; simp [Matrix.mul_apply]

/-- `stiefelProjectorMatrix Y` represents the Grassmannian orthogonal projection `P_{im(Y)}`. -/
theorem toEuclideanCLM_stiefelProjectorMatrix {k n : ℕ}
    (Y : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) k) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (stiefelProjectorMatrix Y) =
      TauCeti.finiteGrassmannian.starProjectionMap (Stiefel.toGrassmann Y) := by
  ext x i
  rw [Stiefel.starProjectionMap_toGrassmann]
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, stiefelProjectorMatrix_apply,
    WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  calc (∑ j : Fin n, (∑ l : Fin k, (Y.1 l).ofLp i * (Y.1 l).ofLp j) * x.ofLp j)
      = ∑ l : Fin k, (∑ j : Fin n, (Y.1 l).ofLp j * x.ofLp j) * (Y.1 l).ofLp i := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ l : Fin k, ⟪Y.1 l, x⟫ * (Y.1 l).ofLp i := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          congr 1; simp [PiLp.inner_apply, mul_comm]

/-- Chordal distance between subspaces spanned by Stiefel frames `Y₁, Y₂` in terms of the
Euclidean projector embedding. -/
theorem chordalDist_toGrassmann_eq {k n : ℕ}
    (Y₁ Y₂ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) k) :
    TauCeti.finiteGrassmannian.chordalDist (Stiefel.toGrassmann Y₁)
        (Stiefel.toGrassmann Y₂) =
      (1 / Real.sqrt 2) *
        ‖TauCeti.finiteGrassmannian.projectorEuclidean (Stiefel.toGrassmann Y₁) -
          TauCeti.finiteGrassmannian.projectorEuclidean (Stiefel.toGrassmann Y₂)‖ := by
  rw [TauCeti.finiteGrassmannian.norm_sub_projectorEuclidean]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp

/-- Squared chordal distance between `im(Y₁)` and `im(Y₂)` equals
`(1 / 2) ‖Y₁ Y₁ᵀ - Y₂ Y₂ᵀ‖_F²` entrywise. -/
theorem sq_chordalDist_toGrassmann_eq_half_sum_sq {k n : ℕ}
    (Y₁ Y₂ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) k) :
    TauCeti.finiteGrassmannian.chordalDist (Stiefel.toGrassmann Y₁)
        (Stiefel.toGrassmann Y₂) ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        (stiefelProjectorMatrix Y₁ i j - stiefelProjectorMatrix Y₂ i j) ^ 2 := by
  have hproj := TauCeti.finiteGrassmannian.sq_norm_sub_projectorEuclidean
    (Stiefel.toGrassmann Y₁) (Stiefel.toGrassmann Y₂)
  have hsum : ‖TauCeti.finiteGrassmannian.projectorEuclidean (Stiefel.toGrassmann Y₁) -
        TauCeti.finiteGrassmannian.projectorEuclidean (Stiefel.toGrassmann Y₂)‖ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n,
        (stiefelProjectorMatrix Y₁ i j - stiefelProjectorMatrix Y₂ i j) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply,
        Stiefel.projectorEuclidean_toGrassmann, stiefelProjectorMatrix_apply]
  linarith

/-- Explicit Frobenius-norm Stiefel projector formula for chordal distance:
`d_κ(im(Y₁), im(Y₂)) = (1 / √2) ‖Y₁ Y₁ᵀ - Y₂ Y₂ᵀ‖_F`. -/
theorem chordalDist_toGrassmann_eq_frobenius_norm {k n : ℕ}
    (Y₁ Y₂ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) k) :
    let _ : SeminormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ) :=
      Matrix.frobeniusSeminormedAddCommGroup
    TauCeti.finiteGrassmannian.chordalDist (Stiefel.toGrassmann Y₁)
        (Stiefel.toGrassmann Y₂) =
      (1 / Real.sqrt 2) * ‖stiefelProjectorMatrix Y₁ - stiefelProjectorMatrix Y₂‖ := by
  let _ : SeminormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.frobeniusSeminormedAddCommGroup
  dsimp only
  rw [← Real.sqrt_sq (TauCeti.finiteGrassmannian.chordalDist_nonneg _ _),
    ← Real.sqrt_sq (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2) (norm_nonneg _)),
    sq_chordalDist_toGrassmann_eq_half_sum_sq]
  congr 1
  rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity), Matrix.frobenius_norm_def,
    ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp

/-! ### 6. Smooth Relaxed Geometrically Robust Least Squares, Gradients, and TSRGDA -/

/-- Exact penalty relaxation of the geometrically robust least-squares objective with chordal
ball constraint `d_κ(y, ŷ) ≤ ρ` and penalty weight `λ`:
`‖P_y x - b‖₂² + λ min(0, ρ² - d_κ(y, ŷ)²)`. -/
def exactGeoLeastSquares {k n : ℕ} (b : EuclideanSpace ℝ (Fin n))
    (yHat : TauCeti.finiteGrassmannian ℝ k n) (ρ lam : ℝ) :
    EuclideanSpace ℝ (Fin n) ×
      TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n) → ℝ :=
  exactPenaltyObjective (geoLeastSquaresCost b)
    (fun y₁ y₂ ↦ TauCeti.finiteGrassmannian.chordalDist y₁.ofWithMetric y₂.ofWithMetric)
    (TauCeti.WithMetric.toWithMetric _ yHat) ρ lam

theorem exactGeoLeastSquares_def {k n : ℕ} (b : EuclideanSpace ℝ (Fin n))
    (yHat : TauCeti.finiteGrassmannian ℝ k n) (ρ lam : ℝ) :
    exactGeoLeastSquares b yHat ρ lam =
      exactPenaltyObjective (geoLeastSquaresCost b)
        (fun y₁ y₂ ↦ TauCeti.finiteGrassmannian.chordalDist y₁.ofWithMetric y₂.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric _ yHat) ρ lam := by rfl

@[simp]
theorem exactGeoLeastSquares_apply {k n : ℕ} (b : EuclideanSpace ℝ (Fin n))
    (yHat : TauCeti.finiteGrassmannian ℝ k n) (ρ lam : ℝ)
    (p : EuclideanSpace ℝ (Fin n) ×
      TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n)) :
    exactGeoLeastSquares b yHat ρ lam p =
      ‖TauCeti.finiteGrassmannian.starProjectionMap p.2.ofWithMetric p.1 - b‖ ^ 2 +
        lam * min 0 (ρ ^ 2 - TauCeti.finiteGrassmannian.chordalDist p.2.ofWithMetric yHat ^ 2) := by
  simp [exactGeoLeastSquares_def, exactPenaltyObjective_def]

/-- Smooth log-sum-exp penalty relaxation of the geometrically robust least-squares objective:
`‖P_y x - b‖₂² - λ u log(1 + exp((d_κ(y, ŷ)² - ρ²) / u))`. -/
def smoothGeoLeastSquares {k n : ℕ} (b : EuclideanSpace ℝ (Fin n))
    (yHat : TauCeti.finiteGrassmannian ℝ k n) (ρ lam u : ℝ) :
    EuclideanSpace ℝ (Fin n) ×
      TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n) → ℝ :=
  smoothPenaltyObjective (geoLeastSquaresCost b)
    (fun y₁ y₂ ↦ TauCeti.finiteGrassmannian.chordalDist y₁.ofWithMetric y₂.ofWithMetric)
    (TauCeti.WithMetric.toWithMetric _ yHat) ρ lam u

theorem smoothGeoLeastSquares_def {k n : ℕ} (b : EuclideanSpace ℝ (Fin n))
    (yHat : TauCeti.finiteGrassmannian ℝ k n) (ρ lam u : ℝ) :
    smoothGeoLeastSquares b yHat ρ lam u =
      smoothPenaltyObjective (geoLeastSquaresCost b)
        (fun y₁ y₂ ↦ TauCeti.finiteGrassmannian.chordalDist y₁.ofWithMetric y₂.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric _ yHat) ρ lam u := by rfl

@[simp]
theorem smoothGeoLeastSquares_apply {k n : ℕ} (b : EuclideanSpace ℝ (Fin n))
    (yHat : TauCeti.finiteGrassmannian ℝ k n) (ρ lam u : ℝ)
    (p : EuclideanSpace ℝ (Fin n) ×
      TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n)) :
    smoothGeoLeastSquares b yHat ρ lam u p =
      ‖TauCeti.finiteGrassmannian.starProjectionMap p.2.ofWithMetric p.1 - b‖ ^ 2 -
        lam * u * Real.log
          (1 + Real.exp
            ((TauCeti.finiteGrassmannian.chordalDist p.2.ofWithMetric yHat ^ 2 - ρ ^ 2) / u)) := by
  simp [smoothGeoLeastSquares_def, smoothPenaltyObjective_def]

/-- Analyticity (`C^ω`, hence `C^m` for all `m : ℕ∞ω`) of the squared chordal distance
`y ↦ d_κ(y, ŷ)²` on the Riemannian Grassmannian `Gr(k, n)`. -/
theorem contMDiff_chordalDist_sq {k n : ℕ} {m : ℕ∞ω}
    (yHat : TauCeti.finiteGrassmannian ℝ k n) :
    ContMDiff 𝓘(ℝ, Fin k → Fin (n - k) → ℝ) 𝓘(ℝ) m
      (fun y : TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n) ↦
        TauCeti.finiteGrassmannian.chordalDist y.ofWithMetric yHat ^ 2) := by
  have heq : (fun y : TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n) ↦
        TauCeti.finiteGrassmannian.chordalDist y.ofWithMetric yHat ^ 2) =
      fun y ↦ ‖TauCeti.finiteGrassmannian.scaledProjectorEuclidean y.ofWithMetric -
        TauCeti.finiteGrassmannian.scaledProjectorEuclidean yHat‖ ^ 2 := by
    ext y
    exact (TauCeti.finiteGrassmannian.sq_norm_sub_scaledProjectorEuclidean y.ofWithMetric yHat).symm
  rw [heq]
  exact (contDiff_norm_sq ℝ).contMDiff.comp
    (((TauCeti.finiteGrassmannian.contMDiff_scaledProjectorEuclidean.of_le le_top).comp
      TauCeti.WithMetric.contMDiff_ofWithMetric).sub contMDiff_const)

/-- Analyticity (`C^ω`, hence `C^m` for all `m : ℕ∞ω`) of `smoothGeoLeastSquares` whenever
`u ≠ 0`. -/
theorem contMDiff_smoothGeoLeastSquares {k n : ℕ} {m : ℕ∞ω}
    (b : EuclideanSpace ℝ (Fin n)) (yHat : TauCeti.finiteGrassmannian ℝ k n)
    (ρ lam : ℝ) {u : ℝ} (hu : u ≠ 0) :
    ContMDiff
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, Fin k → Fin (n - k) → ℝ)) 𝓘(ℝ) m
      (smoothGeoLeastSquares b yHat ρ lam u) := by
  rw [smoothGeoLeastSquares_def]
  exact contMDiff_smoothPenaltyObjective ρ lam hu (contMDiff_geoLeastSquaresCost b)
    (contMDiff_chordalDist_sq (m := m) yHat)

/-- Inside the chordal ball `d_κ(y, ŷ) ≤ ρ` (`0 ≤ ρ`), `exactGeoLeastSquares` coincides with
`geoLeastSquaresCost`. -/
theorem exactGeoLeastSquares_eq_of_mem_chordalBall {k n : ℕ}
    (b : EuclideanSpace ℝ (Fin n)) (yHat : TauCeti.finiteGrassmannian ℝ k n)
    {ρ lam : ℝ} (hρ : 0 ≤ ρ)
    {p : EuclideanSpace ℝ (Fin n) ×
      TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n)}
    (hp : p.2 ∈ grassmannMetricBall TauCeti.finiteGrassmannian.chordalDist yHat ρ) :
    exactGeoLeastSquares b yHat ρ lam p = geoLeastSquaresCost b p := by
  rw [exactGeoLeastSquares_def]
  exact exactPenaltyObjective_eq_of_le (geoLeastSquaresCost b) _ _ hρ
    (TauCeti.finiteGrassmannian.chordalDist_nonneg _ _) (mem_grassmannMetricBall_iff.mp hp)

/-- Uniform upper bound `smoothGeoLeastSquares ≤ exactGeoLeastSquares` (`0 ≤ λ`, `0 < u`). -/
theorem smoothGeoLeastSquares_le_exactGeoLeastSquares {k n : ℕ}
    (b : EuclideanSpace ℝ (Fin n)) (yHat : TauCeti.finiteGrassmannian ℝ k n)
    (ρ : ℝ) {lam u : ℝ} (hlam : 0 ≤ lam) (hu : 0 < u)
    (p : EuclideanSpace ℝ (Fin n) ×
      TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n)) :
    smoothGeoLeastSquares b yHat ρ lam u p ≤ exactGeoLeastSquares b yHat ρ lam p := by
  rw [smoothGeoLeastSquares_def, exactGeoLeastSquares_def]
  exact smoothPenaltyObjective_le_exactPenaltyObjective _ _ _ ρ hlam hu p

/-- Uniform `λ u log 2` lower approximation bound between `exactGeoLeastSquares` and
`smoothGeoLeastSquares` (`0 ≤ λ`, `0 < u`). -/
theorem exactGeoLeastSquares_sub_le_smoothGeoLeastSquares {k n : ℕ}
    (b : EuclideanSpace ℝ (Fin n)) (yHat : TauCeti.finiteGrassmannian ℝ k n)
    (ρ : ℝ) {lam u : ℝ} (hlam : 0 ≤ lam) (hu : 0 < u)
    (p : EuclideanSpace ℝ (Fin n) ×
      TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n)) :
    exactGeoLeastSquares b yHat ρ lam p - lam * u * Real.log 2 ≤
      smoothGeoLeastSquares b yHat ρ lam u p := by
  rw [smoothGeoLeastSquares_def, exactGeoLeastSquares_def]
  exact exactPenaltyObjective_sub_le_smoothPenaltyObjective _ _ _ ρ hlam hu p

/-- Pointwise convergence `smoothGeoLeastSquares → exactGeoLeastSquares` as `u → 0⁺` (`0 ≤ λ`). -/
theorem tendsto_smoothGeoLeastSquares_nhdsGT {k n : ℕ}
    (b : EuclideanSpace ℝ (Fin n)) (yHat : TauCeti.finiteGrassmannian ℝ k n)
    (ρ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (p : EuclideanSpace ℝ (Fin n) ×
      TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n)) :
    Tendsto (fun u : ℝ ↦ smoothGeoLeastSquares b yHat ρ lam u p) (𝓝[>] (0 : ℝ))
      (𝓝 (exactGeoLeastSquares b yHat ρ lam p)) := by
  simp_rw [smoothGeoLeastSquares_def, exactGeoLeastSquares_def]
  exact tendsto_smoothPenaltyObjective_nhdsGT _ _ _ ρ hlam p

/-- Convexity of `smoothGeoLeastSquares` in its first variable `x ∈ ℝⁿ`. -/
theorem convexOn_smoothGeoLeastSquares_left {k n : ℕ}
    (b : EuclideanSpace ℝ (Fin n)) (yHat : TauCeti.finiteGrassmannian ℝ k n)
    (ρ lam u : ℝ)
    (y : TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n)) :
    ConvexOn ℝ univ (fun x ↦ smoothGeoLeastSquares b yHat ρ lam u (x, y)) := by
  have heq : (fun x ↦ smoothGeoLeastSquares b yHat ρ lam u (x, y)) =
      fun x ↦ geoLeastSquaresCost b (x, y) +
        (-(lam * u * Real.log
          (1 + Real.exp
            ((TauCeti.finiteGrassmannian.chordalDist y.ofWithMetric yHat ^ 2 - ρ ^ 2) / u)))) := by
    ext x; simp [sub_eq_add_neg]
  rw [heq]
  exact (convexOn_geoLeastSquaresCost_left b y).add_const _

/-- Explicit partial Riemannian gradient of `geoLeastSquaresCost` with respect to `x ∈ ℝⁿ`:
using `P_y^* = P_y` and `P_y² = P_y`, `grad_x ‖P_y x - b‖₂² = 2 (P_y x - P_y b)`. -/
theorem fromTangentSpace_mgradient_left_geoLeastSquaresCost {k n : ℕ}
    (b : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n) ×
      TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n)) :
    NormedSpace.fromTangentSpace p.1 (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (fun x' ↦ geoLeastSquaresCost b (x', p.2)) p.1) =
      (2 : ℝ) • (TauCeti.finiteGrassmannian.starProjectionMap p.2.ofWithMetric p.1 -
        TauCeti.finiteGrassmannian.starProjectionMap p.2.ofWithMetric b) := by
  set P := TauCeti.finiteGrassmannian.starProjectionMap p.2.ofWithMetric
  set U := p.2.ofWithMetric.toEuclidean
  have hP_eq : P = U.starProjection := TauCeti.finiteGrassmannian.starProjectionMap_def _
  have hfderiv : HasFDerivAt (fun x' ↦ geoLeastSquaresCost b (x', p.2))
      (((2 : ℕ) • innerSL ℝ (P p.1 - b)).comp P) p.1 := by
    have hfun : (fun x' ↦ geoLeastSquaresCost b (x', p.2)) = fun x' ↦ ‖P x' - b‖ ^ 2 := by
      ext x'; simp [P]
    rw [hfun]; exact (TauCeti.hasFDerivAt_norm_sq_sub b (P p.1)).comp p.1 P.hasFDerivAt
  apply ext_inner_right ℝ; intro v
  calc ⟪NormedSpace.fromTangentSpace p.1 (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
            (fun x' ↦ geoLeastSquaresCost b (x', p.2)) p.1), v⟫
      = ⟪TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (fun x' ↦ geoLeastSquaresCost b (x', p.2)) p.1,
          (NormedSpace.fromTangentSpace p.1).symm v⟫ :=
        (TauCeti.Manifold.inner_tangentSpace_vectorSpace _ _).symm
    _ = mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun x' ↦ geoLeastSquaresCost b (x', p.2)) p.1
          ((NormedSpace.fromTangentSpace p.1).symm v) := TauCeti.Manifold.inner_mgradient _
    _ = (((2 : ℕ) • innerSL ℝ (P p.1 - b)).comp P) v := by
        rw [mvfderiv_eq_fderiv, hfderiv.fderiv]; rfl
    _ = (2 : ℝ) * ⟪P p.1 - b, P v⟫ := by
        simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply, nsmul_eq_mul,
          Nat.cast_ofNat]
    _ = ⟪(2 : ℝ) • (P p.1 - P b), v⟫ := by
        have hb : ⟪b - P b, P v⟫ = 0 := by
          rw [hP_eq]; exact U.starProjection_inner_eq_zero b _ (U.starProjection_apply_mem v)
        have hv : ⟪v - P v, P p.1 - P b⟫ = 0 := by
          rw [hP_eq]; exact U.starProjection_inner_eq_zero v _
            (U.sub_mem (U.starProjection_apply_mem p.1) (U.starProjection_apply_mem b))
        have h1 : ⟪P p.1 - b, P v⟫ = ⟪P p.1 - P b, P v⟫ - ⟪b - P b, P v⟫ := by
          rw [← inner_sub_left]; congr 1; abel
        have h2 : ⟪P p.1 - P b, v⟫ - ⟪P p.1 - P b, P v⟫ = ⟪v - P v, P p.1 - P b⟫ := by
          rw [← inner_sub_right, real_inner_comm]
        rw [h1, hb, sub_zero, real_inner_smul_left]; linarith

/-- Explicit partial Riemannian gradient of `smoothGeoLeastSquares` with respect to `x ∈ ℝⁿ`:
`grad_x smoothGeoLeastSquares = 2 (P_y x - P_y b)`. -/
theorem fromTangentSpace_mgradient_left_smoothGeoLeastSquares {k n : ℕ}
    (b : EuclideanSpace ℝ (Fin n)) (yHat : TauCeti.finiteGrassmannian ℝ k n) (ρ lam u : ℝ)
    (p : EuclideanSpace ℝ (Fin n) ×
      TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n)) :
    NormedSpace.fromTangentSpace p.1 (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (fun x' ↦ smoothGeoLeastSquares b yHat ρ lam u (x', p.2)) p.1) =
      (2 : ℝ) • (TauCeti.finiteGrassmannian.starProjectionMap p.2.ofWithMetric p.1 -
        TauCeti.finiteGrassmannian.starProjectionMap p.2.ofWithMetric b) := by
  rw [smoothGeoLeastSquares_def, mgradient_left_smoothPenaltyObjective,
    fromTangentSpace_mgradient_left_geoLeastSquaresCost]

/-- First-order `x`-stationarity criterion for `smoothGeoLeastSquares`:
`grad_x smoothGeoLeastSquares(x, y) = 0 ↔ P_y x = P_y b`. -/
theorem mgradient_left_smoothGeoLeastSquares_eq_zero_iff {k n : ℕ}
    (b : EuclideanSpace ℝ (Fin n)) (yHat : TauCeti.finiteGrassmannian ℝ k n) (ρ lam u : ℝ)
    (p : EuclideanSpace ℝ (Fin n) ×
      TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n)) :
    TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (fun x' ↦ smoothGeoLeastSquares b yHat ρ lam u (x', p.2)) p.1 = 0 ↔
      TauCeti.finiteGrassmannian.starProjectionMap p.2.ofWithMetric p.1 =
        TauCeti.finiteGrassmannian.starProjectionMap p.2.ofWithMetric b := by
  rw [← (NormedSpace.fromTangentSpace p.1).map_eq_zero_iff,
    fromTangentSpace_mgradient_left_smoothGeoLeastSquares, smul_eq_zero, sub_eq_zero]; simp

/-- Explicit sigmoid decomposition of the Grassmannian partial gradient `grad_y` of
`smoothGeoLeastSquares` (`u ≠ 0`). -/
theorem mgradient_right_smoothGeoLeastSquares {k n : ℕ}
    (b : EuclideanSpace ℝ (Fin n)) (yHat : TauCeti.finiteGrassmannian ℝ k n)
    (ρ lam : ℝ) {u : ℝ} (hu : u ≠ 0) (p : EuclideanSpace ℝ (Fin n) ×
      TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n)) :
    TauCeti.Manifold.mgradient 𝓘(ℝ, Fin k → Fin (n - k) → ℝ)
        (fun y' ↦ smoothGeoLeastSquares b yHat ρ lam u (p.1, y')) p.2 =
      TauCeti.Manifold.mgradient 𝓘(ℝ, Fin k → Fin (n - k) → ℝ)
          (fun y' ↦ geoLeastSquaresCost b (p.1, y')) p.2 -
        (lam * (Real.exp ((TauCeti.finiteGrassmannian.chordalDist p.2.ofWithMetric yHat ^ 2 -
            ρ ^ 2) / u) /
          (1 + Real.exp ((TauCeti.finiteGrassmannian.chordalDist p.2.ofWithMetric yHat ^ 2 -
            ρ ^ 2) / u)))) •
          TauCeti.Manifold.mgradient 𝓘(ℝ, Fin k → Fin (n - k) → ℝ)
            (fun y' ↦ TauCeti.finiteGrassmannian.chordalDist y'.ofWithMetric yHat ^ 2) p.2 := by
  have hfy := ((contMDiff_geoLeastSquaresCost (k := k) (m := 1) b).comp
    ((contMDiff_const (c := p.1)).prodMk contMDiff_id)).mdifferentiable one_ne_zero p.2
  have hdy := (contMDiff_chordalDist_sq (m := 1) yHat).mdifferentiable one_ne_zero p.2
  rw [smoothGeoLeastSquares_def]
  exact mgradient_right_smoothPenaltyObjective (J := 𝓘(ℝ, Fin k → Fin (n - k) → ℝ))
    (f := geoLeastSquaresCost b)
    (d := fun y₁ y₂ ↦ TauCeti.finiteGrassmannian.chordalDist y₁.ofWithMetric y₂.ofWithMetric)
    (yHat := TauCeti.WithMetric.toWithMetric
      (TauCeti.finiteGrassmannian.grassmannianMetric k n) yHat) ρ lam hu p hfy hdy

/-- **Stiefel horizontal-lift representation of the `y`-gradient**: for `u ≠ 0` and any Stiefel
representative `Y ∈ St(k, n)` of `y = toGrassmannWithMetric Y`, the Stiefel Riemannian gradient of
`Y' ↦ smoothGeoLeastSquares(x, toGrassmannWithMetric Y')` equals the isometric horizontal lift of
the Grassmannian partial gradient `grad_y smoothGeoLeastSquares(x, y)`. -/
theorem mgradient_stiefel_smoothGeoLeastSquares {k n : ℕ}
    (b x : EuclideanSpace ℝ (Fin n)) (yHat : TauCeti.finiteGrassmannian ℝ k n)
    (ρ lam : ℝ) {u : ℝ} (hu : u ≠ 0)
    (Y : TauCeti.WithMetric (Stiefel.stiefelMetric (EuclideanSpace ℝ (Fin n)) k)) :
    TauCeti.Manifold.mgradient
        𝓘(ℝ, Fin (k * Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (k + 1).choose 2) → ℝ)
        (fun Y' ↦ smoothGeoLeastSquares b yHat ρ lam u
          (x, Stiefel.toGrassmannWithMetric Y')) Y =
      Stiefel.isRiemannianSubmersion_toGrassmannWithMetric.horizontalLift Y
        (TauCeti.Manifold.mgradient 𝓘(ℝ, Fin k → Fin (n - k) → ℝ)
          (fun y' ↦ smoothGeoLeastSquares b yHat ρ lam u (x, y'))
          (Stiefel.toGrassmannWithMetric Y)) :=
  Stiefel.mgradient_comp_toGrassmannWithMetric
    (((contMDiff_smoothGeoLeastSquares (m := 1) b yHat ρ lam hu).comp
      (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero _)

/-- Isometric Frobenius norm equality between the Stiefel-lifted `y`-gradient and the Grassmannian
`y`-gradient of `smoothGeoLeastSquares` (`u ≠ 0`). -/
theorem norm_mgradient_stiefel_smoothGeoLeastSquares {k n : ℕ}
    (b x : EuclideanSpace ℝ (Fin n)) (yHat : TauCeti.finiteGrassmannian ℝ k n)
    (ρ lam : ℝ) {u : ℝ} (hu : u ≠ 0)
    (Y : TauCeti.WithMetric (Stiefel.stiefelMetric (EuclideanSpace ℝ (Fin n)) k)) :
    ‖TauCeti.Manifold.mgradient
        𝓘(ℝ, Fin (k * Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (k + 1).choose 2) → ℝ)
        (fun Y' ↦ smoothGeoLeastSquares b yHat ρ lam u
          (x, Stiefel.toGrassmannWithMetric Y')) Y‖ =
      ‖TauCeti.Manifold.mgradient 𝓘(ℝ, Fin k → Fin (n - k) → ℝ)
        (fun y' ↦ smoothGeoLeastSquares b yHat ρ lam u (x, y'))
        (Stiefel.toGrassmannWithMetric Y)‖ :=
  Stiefel.norm_mgradient_comp_toGrassmannWithMetric
    (((contMDiff_smoothGeoLeastSquares (m := 1) b yHat ρ lam hu).comp
      (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero _)

/-- Total product Riemannian gradient norm squared of `smoothGeoLeastSquares` at
`(x, toGrassmannWithMetric Y)` in terms of the Euclidean `x`-gradient and Frobenius Stiefel-lifted
`y`-gradient (`u ≠ 0`). -/
theorem norm_sq_mgradient_smoothGeoLeastSquares_stiefel {k n : ℕ}
    (b x : EuclideanSpace ℝ (Fin n)) (yHat : TauCeti.finiteGrassmannian ℝ k n)
    (ρ lam : ℝ) {u : ℝ} (hu : u ≠ 0)
    (Y : TauCeti.WithMetric (Stiefel.stiefelMetric (EuclideanSpace ℝ (Fin n)) k)) :
    let y := Stiefel.toGrassmannWithMetric Y
    ‖TauCeti.Manifold.mgradient
        (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, Fin k → Fin (n - k) → ℝ))
        (smoothGeoLeastSquares b yHat ρ lam u) (x, y)‖ ^ 2 =
      ‖(2 : ℝ) • (TauCeti.finiteGrassmannian.starProjectionMap y.ofWithMetric x -
          TauCeti.finiteGrassmannian.starProjectionMap y.ofWithMetric b)‖ ^ 2 +
        ‖TauCeti.Manifold.mgradient
          𝓘(ℝ, Fin (k * Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (k + 1).choose 2) → ℝ)
          (fun Y' ↦ smoothGeoLeastSquares b yHat ρ lam u
            (x, Stiefel.toGrassmannWithMetric Y')) Y‖ ^ 2 := by
  dsimp only
  set y := Stiefel.toGrassmannWithMetric Y
  have hf := (contMDiff_smoothGeoLeastSquares (m := 1) b yHat ρ lam hu).mdifferentiable
    one_ne_zero (x, y)
  set G := TauCeti.Manifold.mgradient
    (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, Fin k → Fin (n - k) → ℝ))
    (smoothGeoLeastSquares b yHat ρ lam u) (x, y)
  have hprod_inner := TauCeti.Manifold.inner_tangentSpace_prod (x, y) G G
  rw [real_inner_self_eq_norm_sq, tangentSpaceProdEquiv_mgradient _ hf] at hprod_inner
  simp only [real_inner_self_eq_norm_sq] at hprod_inner
  have hgx := fromTangentSpace_mgradient_left_smoothGeoLeastSquares b yHat ρ lam u (x, y)
  dsimp only at hgx
  rw [hprod_inner, norm_tangentSpace_vectorSpace, hgx,
    norm_mgradient_stiefel_smoothGeoLeastSquares b x yHat ρ lam hu Y]

/-- **Unconditional componentwise TSRGDA update splitting for `smoothGeoLeastSquares`**: because
both `ℝⁿ` and `(Gr(k, n), grassmannianMetric k n)` are geodesically complete, the TSRGDA step
splits for all step sizes `η_x, η_y ∈ ℝ` into Euclidean projected gradient descent in `x` and
Grassmannian exponential gradient ascent in `y`. -/
theorem tsrgdaStep_smoothGeoLeastSquares_eq_prod {k n : ℕ}
    (b : EuclideanSpace ℝ (Fin n)) (yHat : TauCeti.finiteGrassmannian ℝ k n)
    (ρ lam u ηx ηy : ℝ)
    (p : EuclideanSpace ℝ (Fin n) ×
      TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n)) :
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        (EuclideanSpace ℝ (Fin n))
        (fun x : EuclideanSpace ℝ (Fin n) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
      (IsContMDiffRiemannianBundle.vectorSpace).of_le le_top
    tsrgdaStep 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, Fin k → Fin (n - k) → ℝ)
        (smoothGeoLeastSquares b yHat ρ lam u) ηx ηy p =
      (p.1 - (2 * ηx) •
          (TauCeti.finiteGrassmannian.starProjectionMap p.2.ofWithMetric p.1 -
            TauCeti.finiteGrassmannian.starProjectionMap p.2.ofWithMetric b),
        TauCeti.Manifold.riemannianExp 𝓘(ℝ, Fin k → Fin (n - k) → ℝ)
          (TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n)) p.2
          (ηy • TauCeti.Manifold.mgradient 𝓘(ℝ, Fin k → Fin (n - k) → ℝ)
            (fun y' ↦ smoothGeoLeastSquares b yHat ρ lam u (p.1, y')) p.2)) := by
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
    (IsContMDiffRiemannianBundle.vectorSpace).of_le le_top
  dsimp only
  have hx_dom : (-ηx) • TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (fun x' ↦ smoothGeoLeastSquares b yHat ρ lam u (x', p.2)) p.1 ∈
      TauCeti.Manifold.expDomain 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) p.1 := by
    rw [TauCeti.Manifold.expDomain_model_space]; exact mem_univ _
  have hy_dom : ηy • TauCeti.Manifold.mgradient 𝓘(ℝ, Fin k → Fin (n - k) → ℝ)
        (fun y' ↦ smoothGeoLeastSquares b yHat ρ lam u (p.1, y')) p.2 ∈
      TauCeti.Manifold.expDomain 𝓘(ℝ, Fin k → Fin (n - k) → ℝ)
        (TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n)) p.2 := by
    rw [Grassmannian.expDomain_grassmannian_eq_univ]; exact mem_univ _
  rw [tsrgdaStep_eq_prod _ _ hx_dom hy_dom, TauCeti.Manifold.riemannianExp_model_space,
    map_smul, fromTangentSpace_mgradient_left_smoothGeoLeastSquares]
  congr 1
  rw [neg_smul, smul_smul, ← sub_eq_add_neg, mul_comm ηx 2]

/-- **Existence of an unconstrained local minimax point (global saddle) and TSRGDA fixed point for
`smoothGeoLeastSquares`** (`u ≠ 0`): maximizing `y ↦ smoothGeoLeastSquares b yHat ρ lam u (b, y)`
on the compact Grassmannian `Gr(k, n)` yields `y_*` such that `(b, y_*)` is a global saddle point,
satisfies `IsLocalMinimaxPointUnconstrained`, has vanishing partial Riemannian gradients, and is
fixed by `tsrgdaStep` for all step sizes `(η_x, η_y)`. -/
theorem exists_isLocalMinimaxPointUnconstrained_smoothGeoLeastSquares {k n : ℕ}
    (b : EuclideanSpace ℝ (Fin n)) (yHat : TauCeti.finiteGrassmannian ℝ k n)
    (ρ lam : ℝ) {u : ℝ} (hu : u ≠ 0) :
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        (EuclideanSpace ℝ (Fin n))
        (fun x : EuclideanSpace ℝ (Fin n) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
      (IsContMDiffRiemannianBundle.vectorSpace).of_le le_top
    ∃ y₀ : TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n),
      (∀ (x : EuclideanSpace ℝ (Fin n))
          (y : TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n)),
        smoothGeoLeastSquares b yHat ρ lam u (b, y) ≤
          smoothGeoLeastSquares b yHat ρ lam u (b, y₀) ∧
        smoothGeoLeastSquares b yHat ρ lam u (b, y₀) ≤
          smoothGeoLeastSquares b yHat ρ lam u (x, y₀)) ∧
      IsLocalMinimaxPointUnconstrained
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, Fin k → Fin (n - k) → ℝ)
        (smoothGeoLeastSquares b yHat ρ lam u) (b, y₀) ∧
      TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (fun x' ↦ smoothGeoLeastSquares b yHat ρ lam u (x', y₀)) b = 0 ∧
      TauCeti.Manifold.mgradient 𝓘(ℝ, Fin k → Fin (n - k) → ℝ)
        (fun y' ↦ smoothGeoLeastSquares b yHat ρ lam u (b, y')) y₀ = 0 ∧
      ∀ ηx ηy : ℝ, tsrgdaStep 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, Fin k → Fin (n - k) → ℝ)
        (smoothGeoLeastSquares b yHat ρ lam u) ηx ηy (b, y₀) = (b, y₀) := by
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
    (IsContMDiffRiemannianBundle.vectorSpace).of_le le_top
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (n := ∞)
  dsimp only
  have hne : (univ : Set (TauCeti.WithMetric
      (TauCeti.finiteGrassmannian.grassmannianMetric k n))).Nonempty :=
    ⟨TauCeti.WithMetric.toWithMetric _ yHat, mem_univ _⟩
  have hcont : Continuous (fun y : TauCeti.WithMetric
      (TauCeti.finiteGrassmannian.grassmannianMetric k n) ↦
        smoothGeoLeastSquares b yHat ρ lam u (b, y)) :=
    (contMDiff_smoothGeoLeastSquares (m := ω) b yHat ρ lam hu).continuous.comp
      (continuous_const.prodMk continuous_id)
  obtain ⟨y₀, _, hy₀_max⟩ := isCompact_univ.exists_isMaxOn hne hcont.continuousOn
  have hsaddle : ∀ (x : EuclideanSpace ℝ (Fin n))
      (y : TauCeti.WithMetric (TauCeti.finiteGrassmannian.grassmannianMetric k n)),
      smoothGeoLeastSquares b yHat ρ lam u (b, y) ≤
        smoothGeoLeastSquares b yHat ρ lam u (b, y₀) ∧
      smoothGeoLeastSquares b yHat ρ lam u (b, y₀) ≤
        smoothGeoLeastSquares b yHat ρ lam u (x, y₀) := fun x y ↦ by
    refine ⟨hy₀_max (mem_univ y), ?_⟩
    have hcost := geoLeastSquaresCost_self_le b x y₀
    simp only [smoothGeoLeastSquares_apply]
    simp only [geoLeastSquaresCost_apply] at hcost
    linarith
  have hminimax : IsLocalMinimaxPointUnconstrained
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, Fin k → Fin (n - k) → ℝ)
      (smoothGeoLeastSquares b yHat ρ lam u) (b, y₀) := by
    rw [isLocalMinimaxPointUnconstrained_iff]
    refine ⟨1, one_pos, fun _ ↦ 0, fun _ _ ↦ le_rfl, tendsto_const_nhds,
      fun _ _ x y _ _ ↦ ⟨(hsaddle x y).1, y₀, ?_, (hsaddle x y₀).2⟩⟩
    simp [riemannianEDist_self]
  have hf_c1 :=
    (contMDiff_smoothGeoLeastSquares (m := 1) b yHat ρ lam hu).contMDiffAt (x := (b, y₀))
  obtain ⟨hx_grad, hy_grad⟩ := eq_zero_mgradient_of_isLocalMinimaxPointUnconstrained hminimax hf_c1
  exact ⟨y₀, hsaddle, hminimax, hx_grad, hy_grad, fun ηx ηy ↦
    tsrgdaStep_eq_self_of_mgradient_eq_zero _ _ ηx ηy hx_grad hy_grad⟩

/-! ### 7. Boundary Counterexample for Constrained Local Minimax Stationarity -/

/-- **Boundary counterexample to unconstrained gradient stationarity on constrained domains**:
on `ℝ × ℝ` with `X = univ`, `Y = [0, 1]`, and analytic objective `f(x, y) = x² + y`, the boundary
point `(0, 1) ∈ X ×ˢ Y` (`1 ∉ interior Y`) is a constrained local minimax point
(`IsLocalMinimaxPoint`), yet its partial Riemannian gradient in `y` at `(0, 1)` equals `1 ≠ 0`,
demonstrating that the interior hypothesis in
`eq_zero_mgradient_of_isLocalMinimaxPoint_mem_interior` cannot be dropped. -/
theorem exists_isLocalMinimaxPoint_constrained_mgradient_ne_zero :
    let f : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 + p.2
    (0, (1 : ℝ)) ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ∧
      (1 : ℝ) ∉ interior (Icc (0 : ℝ) 1) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ω f ∧
      IsLocalMinimaxPoint 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f univ (Icc (0 : ℝ) 1) (0, 1) ∧
      NormedSpace.fromTangentSpace (1 : ℝ)
        (TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) (fun y' ↦ f (0, y')) 1) = 1 ∧
      TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) (fun y' ↦ f (0, y')) 1 ≠ 0 := by
  dsimp only
  set f : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 + p.2
  have hmem : (0, (1 : ℝ)) ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 :=
    ⟨mem_univ 0, ⟨zero_le_one, le_rfl⟩⟩
  have hnot_int : (1 : ℝ) ∉ interior (Icc (0 : ℝ) 1) := by rw [interior_Icc]; simp
  have hf_smooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ω f :=
    (contMDiff_fst.pow 2).add contMDiff_snd
  have hminimax : IsLocalMinimaxPoint 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f univ (Icc (0 : ℝ) 1) (0, 1) := by
    rw [isLocalMinimaxPoint_def]
    refine ⟨hmem, 1, one_pos, fun _ ↦ 0, fun _ _ ↦ le_rfl, tendsto_const_nhds,
      fun _ _ x _ y hy _ _ ↦ ⟨by simp only [f]; linarith [hy.2], 1, ⟨zero_le_one, le_rfl⟩,
        by simp [riemannianEDist_self], by simp only [f]; nlinarith [sq_nonneg x]⟩⟩
  have hgrad_val : NormedSpace.fromTangentSpace (1 : ℝ)
      (TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) (fun y' ↦ f (0, y')) 1) = 1 := by
    have hfderiv : HasFDerivAt (fun y' : ℝ ↦ f (0, y')) (ContinuousLinearMap.id ℝ ℝ) 1 :=
      (hasFDerivAt_id (1 : ℝ)).const_add ((0 : ℝ) ^ 2)
    apply ext_inner_right ℝ; intro v
    calc ⟪NormedSpace.fromTangentSpace (1 : ℝ)
            (TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) (fun y' ↦ f (0, y')) 1), v⟫
        = ⟪TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) (fun y' ↦ f (0, y')) 1,
            (NormedSpace.fromTangentSpace (1 : ℝ)).symm v⟫ :=
          (TauCeti.Manifold.inner_tangentSpace_vectorSpace _ _).symm
      _ = mvfderiv 𝓘(ℝ, ℝ) (fun y' ↦ f (0, y')) 1
            ((NormedSpace.fromTangentSpace (1 : ℝ)).symm v) :=
          TauCeti.Manifold.inner_mgradient _
      _ = (ContinuousLinearMap.id ℝ ℝ) v := by rw [mvfderiv_eq_fderiv, hfderiv.fderiv]; rfl
      _ = ⟪(1 : ℝ), v⟫ := by simp
  have hgrad_ne : TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) (fun y' ↦ f (0, y')) 1 ≠ 0 := by
    intro h0; rw [h0, map_zero] at hgrad_val; exact zero_ne_one hgrad_val
  exact ⟨hmem, hnot_int, hf_smooth, hminimax, hgrad_val, hgrad_ne⟩

end Papers.arxiv_2511_03644
