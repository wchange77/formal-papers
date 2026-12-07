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

public import PaperLib.Geometry.Riemannian.GrassmannianRankOne
public import Papers.arxiv_2511_03644.RiemannianMinimax

import PaperLib.Topology.Grassmannian.ChordalMetric
import PaperLib.Topology.Grassmannian.GapMetric
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

/-!
# Rank-One Planar Grassmannian Example for Geometrically Robust Least Squares

Complete formalization under standard Lean axioms of the rank-one planar Grassmannian benchmark
problem (`n = 2`, `k = 1`) from Section 3 and Figures 1–2 of *Geometrically robust least squares
through manifold optimization* (`arXiv:2511.03644v1`).

We construct the unit-circle parameterization `θ ↦ circleLine θ` of `Gr(1, 2)` and prove that its
metric-equipped lift `circleLineWithMetric` is an analytic local Riemannian isometry from `ℝ` onto
`WithMetric (grassmannianMetric 1 2)`. We establish closed-form formulas for the chordal
uncertainty ball around `ŷ = span(1, 0)ᵀ` with radius `ρ = sin(π / 8)`, verify that its boundary
consists of the two lines at angles `±π / 8` where the chordal distance `sin(π / 8)` is strictly
smaller than the intrinsic Riemannian geodesic distance `π / 8`, compute exact partial and full
Riemannian gradients of the smoothed robust least squares objective, and prove the existence of
both an interior-of-ball stationary fixed point via the Intermediate Value Theorem and a global
saddle / unconstrained local minimax point `(exampleB, y_*)` whose adversarial subspace `y_*` lies
strictly inside the open chordal uncertainty ball in `θ_* ∈ (-π / 8, 0)` and is fixed by TSRGDA.

## Main declarations

* `Papers.arxiv_2511_03644.circleUnitVec`, `Papers.arxiv_2511_03644.circleLine`,
  `Papers.arxiv_2511_03644.circleLineWithMetric`: unit-circle parameterization of `Gr(1, 2)`.
* `Papers.arxiv_2511_03644.exampleYHat`, `Papers.arxiv_2511_03644.exampleB`,
  `Papers.arxiv_2511_03644.exampleRho`, `Papers.arxiv_2511_03644.exampleU`,
  `Papers.arxiv_2511_03644.exampleLambda`, `Papers.arxiv_2511_03644.exampleEtaX`,
  `Papers.arxiv_2511_03644.exampleEtaY`, `Papers.arxiv_2511_03644.exampleCost`,
  `Papers.arxiv_2511_03644.exampleExactObjective`,
  `Papers.arxiv_2511_03644.exampleSmoothObjective`: concrete problem data and objectives.
* `Papers.arxiv_2511_03644.chordalDist_circleLine_le_exampleRho_iff`,
  `Papers.arxiv_2511_03644.chordalDist_circleLine_eq_exampleRho_iff`,
  `Papers.arxiv_2511_03644.chordalDist_lt_geodesicDist_at_boundary`: geometry of the chordal
  uncertainty ball, its two boundary lines at `±π / 8`, and strict chordal-vs-geodesic comparison.
* `Papers.arxiv_2511_03644.isLocalRiemannianIsometry_circleLineWithMetric`,
  `Papers.arxiv_2511_03644.norm_mgradient_circleLineWithMetric`,
  `Papers.arxiv_2511_03644.mgradient_circleLineWithMetric_eq_zero_iff`: unit-speed local
  Riemannian isometry property of `circleLineWithMetric` and angular gradient reduction.
* `Papers.arxiv_2511_03644.mgradient_left_exampleSmoothObjective_eq_zero_iff`,
  `Papers.arxiv_2511_03644.mgradient_right_exampleSmoothObjective_circleLine_eq_zero_iff`,
  `Papers.arxiv_2511_03644.norm_sq_mgradient_exampleSmoothObjective`: partial-gradient
  characterizations via `exampleStationarityFn` and product gradient norm squared.
* `Papers.arxiv_2511_03644.exists_interior_chordalBall_stationary_fixedPoint`,
  `Papers.arxiv_2511_03644.exists_globalSaddle_isLocalMinimaxPointUnconstrained_example`:
  existence of stationary TSRGDA fixed points and of a global saddle / unconstrained local minimax
  point strictly inside the chordal uncertainty ball.

## Source correspondence

`root.tex` (`arXiv:2511.03644v1`, Section 2 lines 134–171 and
Section 3 lines 174–239):
* `\label{eq:least_squares_robust_smooth}` (lines 135–138) specialized to `n = 2, k = 1`:
  `exampleCost`, `exampleSmoothObjective`.
* Chordal vs. Riemannian distance on `Gr(1, 2)` (lines 163–171):
  `chordalDist_circleLine_exampleYHat`, `geodesicDist_circleLine_exampleYHat`,
  `chordalDist_lt_geodesicDist_at_boundary`.
* Section 3 problem parameters (lines 174–179): `exampleYHat`, `exampleB`, `exampleRho`,
  `exampleU`, `exampleLambda`, `exampleEtaX`, `exampleEtaY`.
* Figure 1 (`\label{fig:geometry}`, lines 181–214) & Figure 2 (`\label{fig:gradients}`,
  lines 216–238): `chordalDist_circleLine_le_exampleRho_iff`,
  `chordalDist_circleLine_eq_exampleRho_iff`, `norm_sq_mgradient_exampleSmoothObjective`,
  `exists_interior_chordalBall_stationary_fixedPoint`,
  `exists_globalSaddle_isLocalMinimaxPointUnconstrained_example`.

## Formalization Notes

None.
-/

public section

open Bundle Filter Function Manifold Metric Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Real RealInnerProductSpace TauCeti

noncomputable section

namespace Papers.arxiv_2511_03644

open Grassmannian TauCeti.finiteGrassmannian TauCeti.Manifold

/-- Smoothness instance for the standard Euclidean Riemannian metric on `ℝ²` scoped to this
paper's namespace, enabling direct specialization of `tsrgdaStep` and `tsrgdaIterates`. -/
scoped instance instIsContMDiffRiemannianBundleInftyEuclideanTwo :
    IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
  (IsContMDiffRiemannianBundle.vectorSpace).of_le le_top

/-- Continuity instance for the standard Euclidean Riemannian metric on `ℝ²` scoped to this
paper's namespace. -/
scoped instance instIsContinuousRiemannianBundleEuclideanTwo :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (n := ∞)

/-- Dimension fact `finrank ℝ ℝ² = 1 + 1` scoped to this paper's namespace. -/
scoped instance instFactFinrankEuclideanTwo :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
  TauCeti.finrank_euclideanSpace_fin_succ_fact 1

/-! ### 1. Unit-Circle Parameterization of `Gr(1, 2)` and Problem Data -/

/-- Unit vector `(cos θ, sin θ)ᵀ` on the unit circle in `ℝ²`. -/
def circleUnitVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

theorem circleUnitVec_def (θ : ℝ) :
    circleUnitVec θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by rfl

@[simp]
theorem circleUnitVec_ofLp_zero (θ : ℝ) : (circleUnitVec θ).ofLp 0 = Real.cos θ := by rfl

@[simp]
theorem circleUnitVec_ofLp_one (θ : ℝ) : (circleUnitVec θ).ofLp 1 = Real.sin θ := by rfl

/-- Every `circleUnitVec θ` has Euclidean norm `1`. -/
@[simp]
theorem norm_circleUnitVec (θ : ℝ) : ‖circleUnitVec θ‖ = 1 := by
  have hsq : ‖circleUnitVec θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, circleUnitVec_ofLp_zero,
      circleUnitVec_ofLp_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (circleUnitVec θ)]

/-- Inner product of two unit circle vectors: `⟪u(θ₁), u(θ₂)⟫ = cos(θ₁ - θ₂)`. -/
theorem inner_circleUnitVec (θ₁ θ₂ : ℝ) :
    ⟪circleUnitVec θ₁, circleUnitVec θ₂⟫ = Real.cos (θ₁ - θ₂) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, circleUnitVec_ofLp_zero, circleUnitVec_ofLp_one,
    circleUnitVec_ofLp_zero, circleUnitVec_ofLp_one, Real.cos_sub]
  simp [mul_comm]

/-- Shifting the angle by `π` negates `circleUnitVec`. -/
theorem circleUnitVec_add_pi (θ : ℝ) : circleUnitVec (θ + Real.pi) = -circleUnitVec θ := by
  ext i; fin_cases i <;> simp [circleUnitVec_def, Real.cos_add_pi, Real.sin_add_pi]

/-- One-dimensional subspace of `ℝ²` spanned by `circleUnitVec θ`, as a point of `Gr(1, 2)`. -/
def circleLine (θ : ℝ) : TauCeti.finiteGrassmannian ℝ 1 2 :=
  ofUnitVec (circleUnitVec θ) (norm_circleUnitVec θ)

theorem circleLine_def (θ : ℝ) :
    circleLine θ = ofUnitVec (circleUnitVec θ) (norm_circleUnitVec θ) := by rfl

/-- Metric-equipped line in `WithMetric (grassmannianMetric 1 2)` at angle `θ`. -/
def circleLineWithMetric (θ : ℝ) : TauCeti.WithMetric (grassmannianMetric 1 2) :=
  TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 2) (circleLine θ)

theorem circleLineWithMetric_def (θ : ℝ) :
    circleLineWithMetric θ =
      TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 2) (circleLine θ) := by rfl

@[simp]
theorem ofWithMetric_circleLineWithMetric (θ : ℝ) :
    (circleLineWithMetric θ).ofWithMetric = circleLine θ := by
  rw [circleLineWithMetric_def, TauCeti.WithMetric.ofWithMetric_toWithMetric]

/-- Reference subspace `ŷ = span(1, 0)ᵀ` in `Gr(1, 2)`. -/
def exampleYHat : TauCeti.finiteGrassmannian ℝ 1 2 := circleLine 0

theorem exampleYHat_def : exampleYHat = circleLine 0 := by rfl

/-- Metric-equipped copy of the reference subspace `ŷ = span(1, 0)ᵀ`. -/
def exampleYHatWithMetric : TauCeti.WithMetric (grassmannianMetric 1 2) := circleLineWithMetric 0

theorem exampleYHatWithMetric_def : exampleYHatWithMetric = circleLineWithMetric 0 := by rfl

@[simp]
theorem ofWithMetric_exampleYHatWithMetric : exampleYHatWithMetric.ofWithMetric = exampleYHat := by
  rw [exampleYHatWithMetric_def, ofWithMetric_circleLineWithMetric, exampleYHat_def]

/-- The reference subspace `exampleYHat` equals `ofUnitVec (1, 0)ᵀ`. -/
theorem exampleYHat_eq_ofUnitVec_single :
    exampleYHat = ofUnitVec (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp) := by
  have hv : circleUnitVec 0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [circleUnitVec_def]
  rw [exampleYHat_def, circleLine_def]; congr 1

/-- Observation vector `b = (cos(π / 16), sin(π / 16))ᵀ ∈ ℝ²`. -/
def exampleB : EuclideanSpace ℝ (Fin 2) := circleUnitVec (Real.pi / 16)

theorem exampleB_def : exampleB = circleUnitVec (Real.pi / 16) := by rfl

@[simp]
theorem norm_exampleB : ‖exampleB‖ = 1 := by rw [exampleB_def, norm_circleUnitVec]

/-- Chordal ball radius `ρ = sin(π / 8)`. -/
def exampleRho : ℝ := Real.sin (Real.pi / 8)

theorem exampleRho_def : exampleRho = Real.sin (Real.pi / 8) := by rfl

theorem exampleRho_pos : 0 < exampleRho := by
  rw [exampleRho_def]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

/-- Smoothing parameter `u = 0.01 = 1 / 100`. -/
def exampleU : ℝ := 1 / 100

theorem exampleU_def : exampleU = 1 / 100 := by rfl

theorem exampleU_pos : 0 < exampleU := by rw [exampleU_def]; norm_num

/-- Exact-penalty weight `λ = 70`. -/
def exampleLambda : ℝ := 70

theorem exampleLambda_def : exampleLambda = 70 := by rfl

theorem exampleLambda_pos : 0 < exampleLambda := by rw [exampleLambda_def]; norm_num

/-- Primal descent step size `η_x = 0.01 = 1 / 100`. -/
def exampleEtaX : ℝ := 1 / 100

theorem exampleEtaX_def : exampleEtaX = 1 / 100 := by rfl

theorem exampleEtaX_pos : 0 < exampleEtaX := by rw [exampleEtaX_def]; norm_num

/-- Dual ascent step size `η_y = 0.1 = 1 / 10`. -/
def exampleEtaY : ℝ := 1 / 10

theorem exampleEtaY_def : exampleEtaY = 1 / 10 := by rfl

theorem exampleEtaY_pos : 0 < exampleEtaY := by rw [exampleEtaY_def]; norm_num

/-- Least-squares projection residual cost `‖P_y x - b‖₂²` on `ℝ² × Gr(1, 2)`. -/
def exampleCost
    (p : EuclideanSpace ℝ (Fin 2) × TauCeti.WithMetric (grassmannianMetric 1 2)) : ℝ :=
  ‖starProjectionMap p.2.ofWithMetric p.1 - exampleB‖ ^ 2

theorem exampleCost_def :
    exampleCost = fun p ↦ ‖starProjectionMap p.2.ofWithMetric p.1 - exampleB‖ ^ 2 := by rfl

@[simp]
theorem exampleCost_apply
    (p : EuclideanSpace ℝ (Fin 2) × TauCeti.WithMetric (grassmannianMetric 1 2)) :
    exampleCost p = ‖starProjectionMap p.2.ofWithMetric p.1 - exampleB‖ ^ 2 := by rfl

/-- Exact-penalty robust least squares objective on `ℝ² × Gr(1, 2)` for the planar benchmark. -/
def exampleExactObjective :
    EuclideanSpace ℝ (Fin 2) × TauCeti.WithMetric (grassmannianMetric 1 2) → ℝ :=
  exactPenaltyObjective exampleCost
    (fun y₁ y₂ ↦ chordalDist y₁.ofWithMetric y₂.ofWithMetric)
    exampleYHatWithMetric exampleRho exampleLambda

theorem exampleExactObjective_def :
    exampleExactObjective = exactPenaltyObjective exampleCost
      (fun y₁ y₂ ↦ chordalDist y₁.ofWithMetric y₂.ofWithMetric)
      exampleYHatWithMetric exampleRho exampleLambda := by rfl

@[simp]
theorem exampleExactObjective_apply
    (p : EuclideanSpace ℝ (Fin 2) × TauCeti.WithMetric (grassmannianMetric 1 2)) :
    exampleExactObjective p = exampleCost p +
      exampleLambda * min 0 (exampleRho ^ 2 - chordalDist p.2.ofWithMetric exampleYHat ^ 2) := by
  rw [exampleExactObjective_def, exactPenaltyObjective_def, ofWithMetric_exampleYHatWithMetric]

/-- Smoothed exact-penalty robust least squares objective on `ℝ² × Gr(1, 2)` for the planar
benchmark. -/
def exampleSmoothObjective :
    EuclideanSpace ℝ (Fin 2) × TauCeti.WithMetric (grassmannianMetric 1 2) → ℝ :=
  smoothPenaltyObjective exampleCost
    (fun y₁ y₂ ↦ chordalDist y₁.ofWithMetric y₂.ofWithMetric)
    exampleYHatWithMetric exampleRho exampleLambda exampleU

theorem exampleSmoothObjective_def :
    exampleSmoothObjective = smoothPenaltyObjective exampleCost
      (fun y₁ y₂ ↦ chordalDist y₁.ofWithMetric y₂.ofWithMetric)
      exampleYHatWithMetric exampleRho exampleLambda exampleU := by rfl

@[simp]
theorem exampleSmoothObjective_apply
    (p : EuclideanSpace ℝ (Fin 2) × TauCeti.WithMetric (grassmannianMetric 1 2)) :
    exampleSmoothObjective p = exampleCost p - exampleLambda * exampleU * Real.log (1 + Real.exp
      ((chordalDist p.2.ofWithMetric exampleYHat ^ 2 - exampleRho ^ 2) / exampleU)) := by
  rw [exampleSmoothObjective_def, smoothPenaltyObjective_def, ofWithMetric_exampleYHatWithMetric]

/-- Uniform upper bound `exampleSmoothObjective ≤ exampleExactObjective`. -/
theorem exampleSmoothObjective_le_exampleExactObjective
    (p : EuclideanSpace ℝ (Fin 2) × TauCeti.WithMetric (grassmannianMetric 1 2)) :
    exampleSmoothObjective p ≤ exampleExactObjective p := by
  rw [exampleSmoothObjective_def, exampleExactObjective_def]
  exact smoothPenaltyObjective_le_exactPenaltyObjective _ _ _ _ exampleLambda_pos.le exampleU_pos p

/-- Uniform smoothing gap `(7 / 10) * log 2` between `exampleExactObjective` and
`exampleSmoothObjective`. -/
theorem exampleExactObjective_sub_le_exampleSmoothObjective
    (p : EuclideanSpace ℝ (Fin 2) × TauCeti.WithMetric (grassmannianMetric 1 2)) :
    exampleExactObjective p - (7 / 10 : ℝ) * Real.log 2 ≤ exampleSmoothObjective p := by
  have hgap := exactPenaltyObjective_sub_le_smoothPenaltyObjective exampleCost
    (fun y₁ y₂ ↦ chordalDist y₁.ofWithMetric y₂.ofWithMetric)
    exampleYHatWithMetric exampleRho exampleLambda_pos.le exampleU_pos p
  rw [← exampleExactObjective_def, ← exampleSmoothObjective_def, exampleLambda_def,
    exampleU_def] at hgap
  linarith

/-! ### 2. Geometry of the Chordal Ball `B^d_ρ(ŷ)` and Geodesic Comparison -/

/-- Orthogonal projection onto `ofUnitVec u hu` is `x ↦ ⟪u, x⟫ • u`. -/
theorem starProjectionMap_ofUnitVec {n : ℕ}
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : ‖u‖ = 1) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    starProjectionMap (ofUnitVec u hu) x = ⟪u, x⟫ • u := by
  let su : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
  have h := realProjectiveRiemannianIsometry_projWithMetric_eq_ofUnitVec n su
  rw [coe_realProjectiveRiemannianIsometry, realProjectiveWithMetricEquiv_apply,
    TauCeti.RealProjectiveSpace.ofWithMetric_projWithMetric,
    TauCeti.WithMetric.toWithMetric_inj] at h
  rw [← h]
  exact starProjectionMap_realProjectiveHomeomorph_mk su x

/-- Negating a unit vector preserves the rank-one subspace `ofUnitVec`. -/
theorem ofUnitVec_neg {N : ℕ} {u : EuclideanSpace ℝ (Fin N)} (hu : ‖u‖ = 1) :
    ofUnitVec (-u) (by simpa using hu) = ofUnitVec u hu := by
  apply starProjectionMap_injective
  rcases N with _ | n
  · ext x i; exact Fin.elim0 i
  · ext x
    rw [starProjectionMap_ofUnitVec, starProjectionMap_ofUnitVec, inner_neg_left, neg_smul,
      smul_neg, neg_neg]

/-- Shifting the angle by `π` leaves `circleLine` unchanged. -/
theorem circleLine_add_pi (θ : ℝ) : circleLine (θ + Real.pi) = circleLine θ := by
  rw [circleLine_def, circleLine_def]
  convert ofUnitVec_neg (norm_circleUnitVec θ) using 1
  congr 1; exact circleUnitVec_add_pi θ

/-- Every line in `Gr(1, 2)` is represented by `circleLine θ` for some `θ ∈ [-π / 2, π / 2]`. -/
theorem exists_circleLine_mem_Icc (V : TauCeti.finiteGrassmannian ℝ 1 2) :
    ∃ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), circleLine θ = V := by
  obtain ⟨f, hf⟩ := frameSpan_toFullRankFrame_surjective V
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (f.1 0)
  have hu : ‖u‖ = 1 := f.2.1 0
  have hV : ofUnitVec u hu = V := by
    rw [← hf, ofUnitVec_def]; congr 1
    refine Subtype.ext <| funext fun i ↦ ?_
    rw [TauCeti.finiteOrthonormalFrame.coe_toFullRankFrame,
      TauCeti.finiteOrthonormalFrame.coe_toFullRankFrame, Subsingleton.elim i 0]
  let w : EuclideanSpace ℝ (Fin 2) := if 0 ≤ u.ofLp 0 then u else -u
  have hw_norm : ‖w‖ = 1 := by dsimp only [w]; split_ifs <;> simp [hu]
  have hw0_nonneg : 0 ≤ w.ofLp 0 := by
    dsimp only [w]; split_ifs with h
    · exact h
    · simp; linarith
  have hw_span : ofUnitVec w hw_norm = V := by
    rw [← hV]; dsimp only [w]; split_ifs with h
    · rfl
    · exact ofUnitVec_neg hu
  have hw_sq : w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 := by rw [hw_norm, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at hsq
    exact hsq
  have hw1_le : w.ofLp 1 ∈ Icc (-1 : ℝ) 1 :=
    ⟨by nlinarith [sq_nonneg (w.ofLp 0)], by nlinarith [sq_nonneg (w.ofLp 0)]⟩
  let θ : ℝ := Real.arcsin (w.ofLp 1)
  refine ⟨θ, ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩, ?_⟩
  have hsin : Real.sin θ = w.ofLp 1 := Real.sin_arcsin hw1_le.1 hw1_le.2
  have hcos : Real.cos θ = w.ofLp 0 := by
    rw [Real.cos_arcsin, show 1 - w.ofLp 1 ^ 2 = w.ofLp 0 ^ 2 by linarith,
      Real.sqrt_sq hw0_nonneg]
  have hcw : circleUnitVec θ = w := by
    ext i; fin_cases i
    · exact hcos
    · exact hsin
  rw [← hw_span, circleLine_def]; congr 1

/-- Every metric-equipped line in `WithMetric (grassmannianMetric 1 2)` is represented by
`circleLineWithMetric θ` for some `θ ∈ [-π / 2, π / 2]`. -/
theorem exists_circleLineWithMetric_mem_Icc (y : TauCeti.WithMetric (grassmannianMetric 1 2)) :
    ∃ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), circleLineWithMetric θ = y := by
  obtain ⟨θ, hθ, hline⟩ := exists_circleLine_mem_Icc y.ofWithMetric
  exact ⟨θ, hθ, by
    rw [circleLineWithMetric_def, hline, TauCeti.WithMetric.toWithMetric_ofWithMetric]⟩

/-- Orthogonal projection onto `circleLine θ` sends `x` to
`⟪circleUnitVec θ, x⟫ • circleUnitVec θ`. -/
theorem starProjectionMap_circleLine (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    starProjectionMap (circleLine θ) x = ⟪circleUnitVec θ, x⟫ • circleUnitVec θ := by
  rw [circleLine_def, starProjectionMap_ofUnitVec]

/-- Chordal distance between `circleLine θ₁` and `circleLine θ₂` equals `|sin(θ₁ - θ₂)|`. -/
theorem chordalDist_circleLine (θ₁ θ₂ : ℝ) :
    chordalDist (circleLine θ₁) (circleLine θ₂) = |Real.sin (θ₁ - θ₂)| := by
  rw [circleLine_def, circleLine_def, chordalDist_ofUnitVec_eq_sqrt_one_sub_sq,
    inner_circleUnitVec, Real.norm_eq_abs, sq_abs, ← Real.sin_sq, Real.sqrt_sq_eq_abs]

/-- Chordal distance from `circleLine θ` to `exampleYHat` equals `|sin θ|`. -/
theorem chordalDist_circleLine_exampleYHat (θ : ℝ) :
    chordalDist (circleLine θ) exampleYHat = |Real.sin θ| := by
  rw [exampleYHat_def, chordalDist_circleLine, sub_zero]

private theorem abs_sin_eq_sin_abs_of_mem_Icc {θ : ℝ}
    (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) : |Real.sin θ| = Real.sin |θ| := by
  have habs_le : |θ| ≤ Real.pi := by have := abs_le.mpr hθ; linarith [Real.pi_pos]
  have hsin_nonneg : 0 ≤ Real.sin |θ| := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg θ) habs_le
  rcases le_total 0 θ with h | h
  · rw [abs_of_nonneg h] at hsin_nonneg ⊢; exact abs_of_nonneg hsin_nonneg
  · rw [abs_of_nonpos h] at hsin_nonneg ⊢
    rw [Real.sin_neg] at hsin_nonneg
    rw [← abs_neg, abs_of_nonneg hsin_nonneg, Real.sin_neg]

/-- Intrinsic Riemannian geodesic distance from `circleLineWithMetric θ` to
`exampleYHatWithMetric` equals `|θ|` for `θ ∈ [-π / 2, π / 2]`. -/
theorem geodesicDist_circleLine_exampleYHat {θ : ℝ}
    (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    let ms := TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ)
      (TauCeti.WithMetric (grassmannianMetric 1 2))
    @dist _ ms.toDist (circleLineWithMetric θ) exampleYHatWithMetric = |θ| := by
  intro ms
  rw [circleLineWithMetric_def, exampleYHatWithMetric_def, circleLineWithMetric_def,
    circleLine_def, circleLine_def, dist_ofUnitVec (n := 1) le_rfl, inner_circleUnitVec, sub_zero]
  have hcos_nonneg : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩
  have habs_le : |θ| ≤ Real.pi := by have := abs_le.mpr hθ; linarith [Real.pi_pos]
  rw [abs_of_nonneg hcos_nonneg, ← Real.cos_abs θ, Real.arccos_cos (abs_nonneg θ) habs_le]

/-- On `[-π / 2, π / 2]`, `circleLine θ` belongs to the closed chordal ball of radius
`exampleRho` around `exampleYHat` if and only if `|θ| ≤ π / 8`. -/
theorem chordalDist_circleLine_le_exampleRho_iff {θ : ℝ}
    (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    chordalDist (circleLine θ) exampleYHat ≤ exampleRho ↔ |θ| ≤ Real.pi / 8 := by
  rw [chordalDist_circleLine_exampleYHat, abs_sin_eq_sin_abs_of_mem_Icc hθ, exampleRho_def]
  have habs_le : |θ| ≤ Real.pi / 2 := abs_le.mpr hθ
  exact Real.strictMonoOn_sin.le_iff_le
    ⟨by linarith [abs_nonneg θ, Real.pi_pos], habs_le⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- On `[-π / 2, π / 2]`, `circleLine θ` belongs to the open chordal ball of radius
`exampleRho` around `exampleYHat` if and only if `|θ| < π / 8`. -/
theorem chordalDist_circleLine_lt_exampleRho_iff {θ : ℝ}
    (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    chordalDist (circleLine θ) exampleYHat < exampleRho ↔ |θ| < Real.pi / 8 := by
  rw [chordalDist_circleLine_exampleYHat, abs_sin_eq_sin_abs_of_mem_Icc hθ, exampleRho_def]
  have habs_le : |θ| ≤ Real.pi / 2 := abs_le.mpr hθ
  exact Real.strictMonoOn_sin.lt_iff_lt
    ⟨by linarith [abs_nonneg θ, Real.pi_pos], habs_le⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- On `[-π / 2, π / 2]`, the boundary `chordalDist (circleLine θ) exampleYHat = exampleRho`
consists precisely of the two lines at angles `θ = π / 8` and `θ = -π / 8`. -/
theorem chordalDist_circleLine_eq_exampleRho_iff {θ : ℝ}
    (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    chordalDist (circleLine θ) exampleYHat = exampleRho ↔
      θ = Real.pi / 8 ∨ θ = -(Real.pi / 8) := by
  have hle := chordalDist_circleLine_le_exampleRho_iff hθ
  have hlt := chordalDist_circleLine_lt_exampleRho_iff hθ
  have heq_abs : chordalDist (circleLine θ) exampleYHat = exampleRho ↔ |θ| = Real.pi / 8 :=
    ⟨fun h ↦ le_antisymm (hle.mp h.le) (not_lt.mp fun h' ↦ (hlt.mpr h').ne h),
      fun h ↦ le_antisymm (hle.mpr h.le) (not_lt.mp fun h' ↦ (hlt.mp h').ne h)⟩
  rw [heq_abs, abs_eq (by positivity)]

/-- At both boundary lines `θ = ±π / 8` of the chordal uncertainty ball, the chordal distance
`exampleRho = sin(π / 8)` is strictly smaller than the intrinsic Riemannian geodesic distance
`π / 8`. -/
theorem chordalDist_lt_geodesicDist_at_boundary :
    let ms := TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ)
      (TauCeti.WithMetric (grassmannianMetric 1 2))
    (chordalDist (circleLine (Real.pi / 8)) exampleYHat = exampleRho ∧
      @dist _ ms.toDist (circleLineWithMetric (Real.pi / 8)) exampleYHatWithMetric =
        Real.pi / 8 ∧
      chordalDist (circleLine (Real.pi / 8)) exampleYHat <
        @dist _ ms.toDist (circleLineWithMetric (Real.pi / 8)) exampleYHatWithMetric) ∧
    (chordalDist (circleLine (-(Real.pi / 8))) exampleYHat = exampleRho ∧
      @dist _ ms.toDist (circleLineWithMetric (-(Real.pi / 8))) exampleYHatWithMetric =
        Real.pi / 8 ∧
      chordalDist (circleLine (-(Real.pi / 8))) exampleYHat <
        @dist _ ms.toDist (circleLineWithMetric (-(Real.pi / 8))) exampleYHatWithMetric) := by
  intro ms
  have hmem_pos : Real.pi / 8 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hmem_neg : -(Real.pi / 8) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hc_pos : chordalDist (circleLine (Real.pi / 8)) exampleYHat = exampleRho :=
    (chordalDist_circleLine_eq_exampleRho_iff hmem_pos).mpr (Or.inl rfl)
  have hc_neg : chordalDist (circleLine (-(Real.pi / 8))) exampleYHat = exampleRho :=
    (chordalDist_circleLine_eq_exampleRho_iff hmem_neg).mpr (Or.inr rfl)
  have hd_pos : @dist _ ms.toDist (circleLineWithMetric (Real.pi / 8)) exampleYHatWithMetric =
      Real.pi / 8 := by
    rw [geodesicDist_circleLine_exampleYHat hmem_pos, abs_of_pos (by positivity)]
  have hd_neg : @dist _ ms.toDist (circleLineWithMetric (-(Real.pi / 8))) exampleYHatWithMetric =
      Real.pi / 8 := by
    rw [geodesicDist_circleLine_exampleYHat hmem_neg, abs_neg, abs_of_pos (by positivity)]
  have hlt : exampleRho < Real.pi / 8 := by rw [exampleRho_def]; exact Real.sin_lt (by positivity)
  exact ⟨⟨hc_pos, hd_pos, by rw [hc_pos, hd_pos]; exact hlt⟩,
    ⟨hc_neg, hd_neg, by rw [hc_neg, hd_neg]; exact hlt⟩⟩

/-! ### 3. Analyticity and Local Riemannian Isometry of `circleLineWithMetric` -/

private def circleSphere (θ : ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨circleUnitVec θ, mem_sphere_zero_iff_norm.mpr (norm_circleUnitVec θ)⟩

private theorem circleUnitVec_eq_smul_single (θ : ℝ) :
    circleUnitVec θ = Real.cos θ • EuclideanSpace.single 0 1 +
      Real.sin θ • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [circleUnitVec_def]

private theorem contDiff_circleUnitVec {n : ℕ∞ω} : ContDiff ℝ n circleUnitVec := by
  rw [funext circleUnitVec_eq_smul_single]
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

private theorem hasDerivAt_circleUnitVec (θ : ℝ) :
    HasDerivAt circleUnitVec (circleUnitVec (θ + Real.pi / 2)) θ := by
  rw [funext circleUnitVec_eq_smul_single]
  refine (((Real.hasDerivAt_cos θ).smul_const (EuclideanSpace.single 0 1)).add
    ((Real.hasDerivAt_sin θ).smul_const (EuclideanSpace.single 1 1))).congr_deriv ?_
  ext i; fin_cases i <;> simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

private theorem contMDiff_circleSphere {n : ℕ∞ω} : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) n circleSphere :=
  (contDiff_circleUnitVec (n := n)).contMDiff.codRestrict_sphere _

private theorem circleLineWithMetric_eq_comp_circleSphere :
    circleLineWithMetric =
      realProjectiveRiemannianIsometry 1 ∘
        TauCeti.RealProjectiveSpace.projWithMetric 1 ∘ circleSphere := by
  ext θ
  simp only [Function.comp_apply, realProjectiveRiemannianIsometry_projWithMetric_eq_ofUnitVec]
  rfl

/-- The angle parameterization `circleLineWithMetric : ℝ → WithMetric (grassmannianMetric 1 2)`
is real-analytic (`C^ω`). -/
theorem contMDiff_circleLineWithMetric :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) ω circleLineWithMetric := by
  have heq : circleLineWithMetric =
      TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 2) ∘ realProjectiveHomeomorph 1 ∘
        TauCeti.WithMetric.ofWithMetric ∘
        TauCeti.RealProjectiveSpace.projWithMetric 1 ∘ circleSphere := by
    rw [circleLineWithMetric_eq_comp_circleSphere]; ext θ
    simp [coe_realProjectiveRiemannianIsometry]
  rw [heq]
  exact TauCeti.WithMetric.contMDiff_toWithMetric.comp
    ((contMDiff_realProjectiveHomeomorph 1).comp
      (TauCeti.WithMetric.contMDiff_ofWithMetric.comp
        (((TauCeti.RealProjectiveSpace.isLocalDiffeomorph_projWithMetric 1).contMDiff).comp
          contMDiff_circleSphere)))

/-- The angle parameterization `circleLine : ℝ → Gr(1, 2)` is real-analytic (`C^ω`). -/
theorem contMDiff_circleLine :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) ω circleLine := by
  have heq : circleLine = TauCeti.WithMetric.ofWithMetric ∘ circleLineWithMetric :=
    funext fun θ ↦ (ofWithMetric_circleLineWithMetric θ).symm
  rw [heq]
  exact TauCeti.WithMetric.contMDiff_ofWithMetric.comp contMDiff_circleLineWithMetric

private theorem norm_mfderiv_circleSphere_one (θ : ℝ) :
    ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 1) circleSphere θ (1 : TangentSpace 𝓘(ℝ, ℝ) θ)‖ = 1 := by
  let E := EuclideanSpace ℝ (Fin 2)
  let S := Metric.sphere (0 : E) 1
  have hcs : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) circleSphere θ :=
    (contMDiff_circleSphere (n := 1) θ).mdifferentiableAt one_ne_zero
  have hcoe : MDifferentiableAt (𝓡 1) 𝓘(ℝ, E) (Subtype.val : S → E) (circleSphere θ) :=
    (contMDiff_coe_sphere (E := E) (n := 1) (m := 1)).mdifferentiableAt one_ne_zero
  rw [TauCeti.norm_tangentSpace_sphere]
  have hchain : mvfderiv (𝓡 1) (Subtype.val : S → E) (circleSphere θ)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) circleSphere θ (1 : TangentSpace 𝓘(ℝ, ℝ) θ)) =
      mvfderiv 𝓘(ℝ, ℝ) circleUnitVec θ (1 : TangentSpace 𝓘(ℝ, ℝ) θ) := by
    have hcomp : ((Subtype.val : S → E) ∘ circleSphere) = circleUnitVec := rfl
    rw [← hcomp]
    exact (mvfderiv_comp_apply θ hcoe hcs (1 : TangentSpace 𝓘(ℝ, ℝ) θ)).symm
  rw [hchain, mvfderiv_eq_fderiv]
  have hd : fderiv ℝ circleUnitVec θ (1 : ℝ) = circleUnitVec (θ + Real.pi / 2) := by
    simpa using DFunLike.congr_fun (hasDerivAt_circleUnitVec θ).hasFDerivAt.fderiv (1 : ℝ)
  change ‖fderiv ℝ circleUnitVec θ (1 : ℝ)‖ = 1
  rw [hd, norm_circleUnitVec]

/-- The parameterization `circleLineWithMetric : ℝ → WithMetric (grassmannianMetric 1 2)` is a
unit-speed local Riemannian isometry (`IsLocalRiemannianIsometry`). -/
theorem isLocalRiemannianIsometry_circleLineWithMetric :
    TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ)
      circleLineWithMetric := by
  let Φ := realProjectiveRiemannianIsometry 1 ∘ TauCeti.RealProjectiveSpace.projWithMetric 1
  have hloc_up : TauCeti.IsLocalRiemannianIsometry (𝓡 1) 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) Φ :=
    (realProjectiveRiemannianIsometry 1).isLocalRiemannianIsometry.comp
      (TauCeti.RealProjectiveSpace.isLocalRiemannianIsometry_projWithMetric 1)
  have hnorm_one : ∀ θ : ℝ,
      ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) circleLineWithMetric θ
        (1 : TangentSpace 𝓘(ℝ, ℝ) θ)‖ = 1 := by
    rw [circleLineWithMetric_eq_comp_circleSphere]
    intro θ
    have hcs : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) circleSphere θ :=
      (contMDiff_circleSphere (n := 1) θ).mdifferentiableAt one_ne_zero
    obtain ⟨e, he⟩ := hloc_up.exists_linearIsometryEquiv_eq_mfderiv (circleSphere θ)
    have hcomp : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) (Φ ∘ circleSphere) θ
        (1 : TangentSpace 𝓘(ℝ, ℝ) θ) =
        e (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) circleSphere θ (1 : TangentSpace 𝓘(ℝ, ℝ) θ)) := by
      rw [he]
      exact mfderiv_comp_apply θ (hloc_up.mdifferentiableAt (circleSphere θ)) hcs _
    change ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) (Φ ∘ circleSphere) θ
      (1 : TangentSpace 𝓘(ℝ, ℝ) θ)‖ = 1
    rw [hcomp, LinearIsometryEquiv.norm_map, norm_mfderiv_circleSphere_one]
  have hinner : ∀ (θ : ℝ) (v w : TangentSpace 𝓘(ℝ, ℝ) θ),
      inner ℝ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) circleLineWithMetric θ v)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) circleLineWithMetric θ w) =
        inner ℝ v w := by
    intro θ v w
    let L := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) circleLineWithMetric θ
    let e1 : TangentSpace 𝓘(ℝ, ℝ) θ := (1 : ℝ)
    let a : ℝ := NormedSpace.fromTangentSpace θ v
    let b : ℝ := NormedSpace.fromTangentSpace θ w
    have hv : v = a • e1 := by change (a : ℝ) = a * 1; ring
    have hw : w = b • e1 := by change (b : ℝ) = b * 1; ring
    have hL1 : inner ℝ (L e1) (L e1) = 1 := by
      have h1 : ‖L e1‖ = 1 := hnorm_one θ
      rw [real_inner_self_eq_norm_sq, h1, one_pow]
    have he1 : inner ℝ e1 e1 = 1 := by change inner ℝ (1 : ℝ) (1 : ℝ) = 1; simp
    rw [hv, hw, map_smul, map_smul, real_inner_smul_left, real_inner_smul_right, hL1,
      real_inner_smul_left, real_inner_smul_right, he1]
  refine ⟨contMDiff_circleLineWithMetric.of_le le_top, fun θ ↦ ?_, hinner⟩
  let L := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) circleLineWithMetric θ
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun v hv ↦ by
    have h0 := hinner θ v v
    rw [hv, inner_zero_left] at h0
    exact inner_self_eq_zero.1 h0.symm
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℝ) θ) =
      Module.finrank ℝ
        (TangentSpace 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) (circleLineWithMetric θ)) := by
    change Module.finrank ℝ ℝ = Module.finrank ℝ (Fin 1 → Fin (2 - 1) → ℝ)
    simp [Module.finrank_pi_fintype]
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℝ) θ) := inferInstanceAs (FiniteDimensional ℝ ℝ)
  have : FiniteDimensional ℝ
      (TangentSpace 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) (circleLineWithMetric θ)) :=
    inferInstanceAs (FiniteDimensional ℝ (Fin 1 → Fin (2 - 1) → ℝ))
  exact ⟨(LinearMap.linearEquivOfInjective L.toLinearMap hinj hdim).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun v ↦ LinearMap.linearEquivOfInjective_apply hinj hdim v⟩

/-- Along `circleLineWithMetric θ`, the Riemannian gradient of a differentiable function `g` on
`WithMetric (grassmannianMetric 1 2)` equals `deriv (g ∘ circleLineWithMetric) θ` times the unit
velocity vector of `circleLineWithMetric`. -/
theorem mgradient_circleLineWithMetric
    {g : TauCeti.WithMetric (grassmannianMetric 1 2) → ℝ} (θ : ℝ)
    (hg : MDifferentiableAt 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) 𝓘(ℝ) g (circleLineWithMetric θ)) :
    mgradient 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) g (circleLineWithMetric θ) =
      deriv (g ∘ circleLineWithMetric) θ •
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) circleLineWithMetric θ
          (1 : TangentSpace 𝓘(ℝ, ℝ) θ) := by
  obtain ⟨e, he⟩ :=
    isLocalRiemannianIsometry_circleLineWithMetric.exists_linearIsometryEquiv_eq_mfderiv θ
  have hcs : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) circleLineWithMetric θ :=
    isLocalRiemannianIsometry_circleLineWithMetric.mdifferentiableAt θ
  apply ext_inner_right ℝ
  intro w
  obtain ⟨r, rfl⟩ := e.surjective w
  let r0 : ℝ := NormedSpace.fromTangentSpace θ r
  have hr : e r = r0 • mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ)
      circleLineWithMetric θ (1 : TangentSpace 𝓘(ℝ, ℝ) θ) := by
    have h1 : r = r0 • (1 : TangentSpace 𝓘(ℝ, ℝ) θ) := by change r0 = r0 * 1; ring
    rw [he, h1, map_smul]
  rw [inner_mgradient, hr, map_smul, real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
  have hnorm1 : inner ℝ
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) circleLineWithMetric θ
        (1 : TangentSpace 𝓘(ℝ, ℝ) θ))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) circleLineWithMetric θ
        (1 : TangentSpace 𝓘(ℝ, ℝ) θ)) = 1 := by
    rw [isLocalRiemannianIsometry_circleLineWithMetric.inner_mfderiv]
    change inner ℝ (1 : ℝ) (1 : ℝ) = 1; simp
  rw [hnorm1, mul_one]
  have hchain := mvfderiv_comp_apply θ hg hcs (1 : TangentSpace 𝓘(ℝ, ℝ) θ)
  rw [← hchain, mvfderiv_eq_fderiv]
  exact mul_comm r0 (deriv (g ∘ circleLineWithMetric) θ)

/-- Along `circleLineWithMetric θ`, the Riemannian gradient norm equals
`|deriv (g ∘ circleLineWithMetric) θ|`. -/
theorem norm_mgradient_circleLineWithMetric
    {g : TauCeti.WithMetric (grassmannianMetric 1 2) → ℝ} (θ : ℝ)
    (hg : MDifferentiableAt 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) 𝓘(ℝ) g (circleLineWithMetric θ)) :
    ‖mgradient 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) g (circleLineWithMetric θ)‖ =
      |deriv (g ∘ circleLineWithMetric) θ| := by
  rw [mgradient_circleLineWithMetric θ hg, norm_smul, Real.norm_eq_abs]
  have hnorm1 : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) circleLineWithMetric θ
      (1 : TangentSpace 𝓘(ℝ, ℝ) θ)‖ = 1 := by
    have hsq : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) circleLineWithMetric θ
        (1 : TangentSpace 𝓘(ℝ, ℝ) θ)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq,
        isLocalRiemannianIsometry_circleLineWithMetric.inner_mfderiv]
      change inner ℝ (1 : ℝ) (1 : ℝ) = 1; simp
    nlinarith [norm_nonneg (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) circleLineWithMetric θ
      (1 : TangentSpace 𝓘(ℝ, ℝ) θ))]
  rw [hnorm1, mul_one]

/-- Stationarity equivalence on `Gr(1, 2)`: the Riemannian gradient of `g` vanishes at
`circleLineWithMetric θ` if and only if `deriv (g ∘ circleLineWithMetric) θ = 0`. -/
theorem mgradient_circleLineWithMetric_eq_zero_iff
    {g : TauCeti.WithMetric (grassmannianMetric 1 2) → ℝ} (θ : ℝ)
    (hg : MDifferentiableAt 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) 𝓘(ℝ) g (circleLineWithMetric θ)) :
    mgradient 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) g (circleLineWithMetric θ) = 0 ↔
      deriv (g ∘ circleLineWithMetric) θ = 0 := by
  rw [← norm_eq_zero, norm_mgradient_circleLineWithMetric θ hg, abs_eq_zero]

/-! ### 4. Smoothness, Orthogonal Decomposition, and Partial Gradients of the Objective -/

private theorem contDiff_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ContDiff ℝ ω (fun v : E ↦ ‖v‖ ^ 2) := by
  have heq : (fun v : E ↦ ‖v‖ ^ 2) = fun v : E ↦ ⟪v, v⟫ :=
    funext fun v ↦ (real_inner_self_eq_norm_sq v).symm
  rw [heq]; exact contDiff_id.inner ℝ contDiff_id

/-- The least-squares residual cost `exampleCost` is real-analytic (`C^ω`) on `ℝ² × Gr(1, 2)`. -/
theorem contMDiff_exampleCost :
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ)) 𝓘(ℝ) ω
      exampleCost := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hP : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ)) 𝓘(ℝ, E →L[ℝ] E) ω
      (fun p : E × TauCeti.WithMetric (grassmannianMetric 1 2) ↦
        starProjectionMap p.2.ofWithMetric) :=
    contMDiff_starProjectionMap.comp (TauCeti.WithMetric.contMDiff_ofWithMetric.comp contMDiff_snd)
  rw [exampleCost_def]
  exact contDiff_norm_sq.comp_contMDiff ((hP.clm_apply contMDiff_fst).sub contMDiff_const)

/-- Squared chordal distance to `exampleYHat` is real-analytic (`C^ω`) on
`WithMetric (grassmannianMetric 1 2)`. -/
theorem contMDiff_sq_chordalDist_exampleYHat :
    ContMDiff 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) 𝓘(ℝ) ω
      (fun y : TauCeti.WithMetric (grassmannianMetric 1 2) ↦
        chordalDist y.ofWithMetric exampleYHat ^ 2) := by
  have heq : (fun y : TauCeti.WithMetric (grassmannianMetric 1 2) ↦
      chordalDist y.ofWithMetric exampleYHat ^ 2) =
      fun y ↦ ‖scaledProjectorEuclidean y.ofWithMetric -
        scaledProjectorEuclidean exampleYHat‖ ^ 2 :=
    funext fun y ↦ (sq_norm_sub_scaledProjectorEuclidean _ _).symm
  rw [heq]
  exact contDiff_norm_sq.comp_contMDiff
    ((contMDiff_scaledProjectorEuclidean.comp TauCeti.WithMetric.contMDiff_ofWithMetric).sub
      contMDiff_const)

/-- The smoothed robust least squares objective `exampleSmoothObjective` is real-analytic (`C^ω`)
on `ℝ² × WithMetric (grassmannianMetric 1 2)`. -/
theorem contMDiff_exampleSmoothObjective :
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ)) 𝓘(ℝ) ω
      exampleSmoothObjective := by
  rw [exampleSmoothObjective_def]
  refine contMDiff_smoothPenaltyObjective exampleRho exampleLambda exampleU_pos.ne'
    contMDiff_exampleCost ?_
  simpa only [ofWithMetric_exampleYHatWithMetric] using contMDiff_sq_chordalDist_exampleYHat

/-- Pythagorean orthogonal decomposition of `exampleCost`:
`‖P_y x - b‖² = ‖P_y(x - b)‖² + ‖P_y b - b‖²`. -/
theorem exampleCost_eq_add_sq (x : EuclideanSpace ℝ (Fin 2))
    (y : TauCeti.WithMetric (grassmannianMetric 1 2)) :
    exampleCost (x, y) =
      ‖starProjectionMap y.ofWithMetric (x - exampleB)‖ ^ 2 + exampleCost (exampleB, y) := by
  let P := starProjectionMap y.ofWithMetric
  have hidem : P.comp P = P := isIdempotentElem_starProjectionMap _
  have hsa : IsSelfAdjoint P := isSelfAdjoint_starProjectionMap _
  have hsplit : P x - exampleB = P (x - exampleB) + (P exampleB - exampleB) := by
    rw [map_sub]; abel
  have horth : ⟪P (x - exampleB), P exampleB - exampleB⟫ = 0 := by
    have hadj : ContinuousLinearMap.adjoint P = P := hsa
    have hadj_in := ContinuousLinearMap.adjoint_inner_right P (x - exampleB)
      (P exampleB - exampleB)
    have hPP : P (P exampleB) = P exampleB := DFunLike.congr_fun hidem exampleB
    rw [hadj] at hadj_in
    rw [← hadj_in, map_sub, hPP, sub_self, inner_zero_right]
  simp only [exampleCost_apply]
  change ‖P x - exampleB‖ ^ 2 = ‖P (x - exampleB)‖ ^ 2 + ‖P exampleB - exampleB‖ ^ 2
  rw [hsplit, norm_add_sq_real, horth]; ring

/-- For every subspace `y`, `x = exampleB` globally minimizes `x ↦ exampleCost (x, y)`. -/
theorem exampleCost_exampleB_le (x : EuclideanSpace ℝ (Fin 2))
    (y : TauCeti.WithMetric (grassmannianMetric 1 2)) :
    exampleCost (exampleB, y) ≤ exampleCost (x, y) := by
  rw [exampleCost_eq_add_sq x y]
  nlinarith [sq_nonneg ‖starProjectionMap y.ofWithMetric (x - exampleB)‖]

/-- For every subspace `y`, `x = exampleB` globally minimizes
`x ↦ exampleSmoothObjective (x, y)`. -/
theorem exampleSmoothObjective_exampleB_le (x : EuclideanSpace ℝ (Fin 2))
    (y : TauCeti.WithMetric (grassmannianMetric 1 2)) :
    exampleSmoothObjective (exampleB, y) ≤ exampleSmoothObjective (x, y) := by
  simp only [exampleSmoothObjective_apply]; linarith [exampleCost_exampleB_le x y]

/-- At `x = exampleB`, `exampleCost (exampleB, y)` equals the squared chordal distance between `y`
and `circleLine (π / 16)`. -/
theorem exampleCost_exampleB_eq_sq_chordalDist (y : TauCeti.WithMetric (grassmannianMetric 1 2)) :
    exampleCost (exampleB, y) = chordalDist y.ofWithMetric (circleLine (Real.pi / 16)) ^ 2 := by
  obtain ⟨θ, _, hθ⟩ := exists_circleLine_mem_Icc y.ofWithMetric
  rw [exampleCost_apply, ← hθ, starProjectionMap_circleLine, exampleB_def, chordalDist_circleLine,
    sq_abs, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, norm_circleUnitVec, mul_one, sq_abs,
    inner_smul_left, RCLike.conj_to_real, inner_circleUnitVec, norm_circleUnitVec, one_pow,
    Real.sin_sq]
  ring

/-- Along `circleLineWithMetric θ`, `exampleCost (exampleB, circleLineWithMetric θ)` equals
`sin²(θ - π / 16)`. -/
theorem exampleCost_exampleB_circleLineWithMetric (θ : ℝ) :
    exampleCost (exampleB, circleLineWithMetric θ) = Real.sin (θ - Real.pi / 16) ^ 2 := by
  rw [exampleCost_exampleB_eq_sq_chordalDist, ofWithMetric_circleLineWithMetric,
    chordalDist_circleLine, sq_abs]

/-- Partial Riemannian gradient of `exampleSmoothObjective` with respect to `x`:
`grad_x Φ(x, y) = 2 • (P_y x - P_y b)`. -/
theorem mgradient_left_exampleSmoothObjective (x : EuclideanSpace ℝ (Fin 2))
    (y : TauCeti.WithMetric (grassmannianMetric 1 2)) :
    mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun x' ↦ exampleSmoothObjective (x', y)) x =
      (NormedSpace.fromTangentSpace x).symm
        ((2 : ℝ) • (starProjectionMap y.ofWithMetric x -
          starProjectionMap y.ofWithMetric exampleB)) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let P := starProjectionMap y.ofWithMetric
  have hidem : P.comp P = P := isIdempotentElem_starProjectionMap _
  have hsa : IsSelfAdjoint P := isSelfAdjoint_starProjectionMap _
  rw [exampleSmoothObjective_def,
    mgradient_left_smoothPenaltyObjective exampleRho exampleLambda exampleU (x, y)]
  apply ext_inner_right ℝ
  intro v
  rw [inner_mgradient, inner_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply,
    mvfderiv_eq_fderiv]
  have hcost : (fun x' : E ↦ exampleCost (x', y)) =
      fun x' : E ↦ ⟪P x' - exampleB, P x' - exampleB⟫ :=
    funext fun x' ↦ by rw [exampleCost_apply, ← real_inner_self_eq_norm_sq]
  have hsub_fd : HasFDerivAt (fun x' : E ↦ P x' - exampleB) P x :=
    P.hasFDerivAt.sub_const exampleB
  have hfd := hsub_fd.inner ℝ hsub_fd
  change fderiv ℝ (fun x' : E ↦ exampleCost (x', y)) x (NormedSpace.fromTangentSpace x v) = _
  rw [hcost, hfd.fderiv]
  set w : E := NormedSpace.fromTangentSpace x v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply]
  have hadj : ContinuousLinearMap.adjoint P = P := hsa
  have hadj_in := ContinuousLinearMap.adjoint_inner_right P w (P x - exampleB)
  have hPPx : P (P x) = P x := DFunLike.congr_fun hidem x
  rw [hadj] at hadj_in
  have h1 : ⟪P w, P x - exampleB⟫ = ⟪P x - P exampleB, w⟫ := by
    rw [← hadj_in, map_sub, hPPx, real_inner_comm]
  have h2 : ⟪P x - exampleB, P w⟫ = ⟪P x - P exampleB, w⟫ := by rw [real_inner_comm, h1]
  change ⟪P x - exampleB, P w⟫ + ⟪P w, P x - exampleB⟫ = ⟪(2 : ℝ) • (P x - P exampleB), w⟫
  rw [h1, h2, real_inner_smul_left]; ring

/-- Primal first-order stationarity characterization: `grad_x Φ(x, y) = 0` if and only if
`P_y x = P_y b`. -/
theorem mgradient_left_exampleSmoothObjective_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2))
    (y : TauCeti.WithMetric (grassmannianMetric 1 2)) :
    mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun x' ↦ exampleSmoothObjective (x', y)) x = 0 ↔
      starProjectionMap y.ofWithMetric x = starProjectionMap y.ofWithMetric exampleB := by
  rw [mgradient_left_exampleSmoothObjective, map_eq_zero_iff _
    (NormedSpace.fromTangentSpace x).symm.injective, smul_eq_zero_iff_right two_ne_zero,
    sub_eq_zero]

/-- Squared Riemannian norm of the full product gradient of `exampleSmoothObjective`:
`‖grad Φ(x, y)‖² = 4 * ‖P_y x - P_y b‖² + ‖grad_y Φ(x, y)‖²`. -/
theorem norm_sq_mgradient_exampleSmoothObjective
    (p : EuclideanSpace ℝ (Fin 2) × TauCeti.WithMetric (grassmannianMetric 1 2)) :
    ‖mgradient (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ))
        exampleSmoothObjective p‖ ^ 2 =
      4 * ‖starProjectionMap p.2.ofWithMetric p.1 -
          starProjectionMap p.2.ofWithMetric exampleB‖ ^ 2 +
        ‖mgradient 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ)
          (fun y' ↦ exampleSmoothObjective (p.1, y')) p.2‖ ^ 2 := by
  have hdiff : MDifferentiableAt
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ)) 𝓘(ℝ)
      exampleSmoothObjective p :=
    (contMDiff_exampleSmoothObjective p).mdifferentiableAt (by simp)
  set g := mgradient (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ))
    exampleSmoothObjective p
  rw [← real_inner_self_eq_norm_sq, inner_tangentSpace_prod p g g,
    tangentSpaceProdEquiv_mgradient exampleSmoothObjective hdiff,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hx : ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun x' ↦ exampleSmoothObjective (x', p.2)) p.1‖ ^ 2 =
      4 * ‖starProjectionMap p.2.ofWithMetric p.1 -
        starProjectionMap p.2.ofWithMetric exampleB‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, mgradient_left_exampleSmoothObjective,
      inner_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply,
      real_inner_self_eq_norm_sq, norm_smul]
    norm_num
    ring
  rw [hx]

/-- Scalar angular stationarity function governing `grad_y Φ(x, circleLineWithMetric θ)` along the
primal-optimal locus `P_{circleLine θ} x = P_{circleLine θ} b`:
`sin(2θ - π / 8) - λ * σ((sin² θ - ρ²) / u) * sin(2θ)`. -/
def exampleStationarityFn (θ : ℝ) : ℝ :=
  Real.sin (2 * θ - Real.pi / 8) -
    exampleLambda *
      (Real.exp ((Real.sin θ ^ 2 - exampleRho ^ 2) / exampleU) /
        (1 + Real.exp ((Real.sin θ ^ 2 - exampleRho ^ 2) / exampleU))) *
      Real.sin (2 * θ)

theorem exampleStationarityFn_def :
    exampleStationarityFn = fun θ ↦
      Real.sin (2 * θ - Real.pi / 8) - exampleLambda *
        (Real.exp ((Real.sin θ ^ 2 - exampleRho ^ 2) / exampleU) /
          (1 + Real.exp ((Real.sin θ ^ 2 - exampleRho ^ 2) / exampleU))) *
        Real.sin (2 * θ) := by rfl

@[simp]
theorem exampleStationarityFn_apply (θ : ℝ) :
    exampleStationarityFn θ =
      Real.sin (2 * θ - Real.pi / 8) - exampleLambda *
        (Real.exp ((Real.sin θ ^ 2 - exampleRho ^ 2) / exampleU) /
          (1 + Real.exp ((Real.sin θ ^ 2 - exampleRho ^ 2) / exampleU))) *
        Real.sin (2 * θ) := by rfl

private theorem hasDerivAt_inner_circleUnitVec (w : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ⟪circleUnitVec t, w⟫) ⟪circleUnitVec (θ + Real.pi / 2), w⟫ θ := by
  have heq : (fun t : ℝ ↦ ⟪circleUnitVec t, w⟫) =
      fun t : ℝ ↦ Real.cos t * w.ofLp 0 + Real.sin t * w.ofLp 1 := by
    ext t
    rw [PiLp.inner_apply, Fin.sum_univ_two, circleUnitVec_ofLp_zero, circleUnitVec_ofLp_one]
    simp [mul_comm]
  have hrhs : ⟪circleUnitVec (θ + Real.pi / 2), w⟫ =
      -Real.sin θ * w.ofLp 0 + Real.cos θ * w.ofLp 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, circleUnitVec_ofLp_zero, circleUnitVec_ofLp_one,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    simp [mul_comm]
  rw [heq, hrhs]
  exact ((Real.hasDerivAt_cos θ).mul_const (w.ofLp 0)).add
    ((Real.hasDerivAt_sin θ).mul_const (w.ofLp 1))

private theorem hasDerivAt_exampleCost_circleLineWithMetric
    (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ exampleCost (x, circleLineWithMetric t))
      (2 * ⟪circleUnitVec (θ + Real.pi / 2), x⟫ *
        (⟪circleUnitVec θ, x⟫ - ⟪circleUnitVec θ, exampleB⟫) +
        Real.sin (2 * θ - Real.pi / 8) +
        2 * (⟪circleUnitVec θ, exampleB⟫ - ⟪circleUnitVec θ, x⟫) *
          ⟪circleUnitVec (θ + Real.pi / 2), exampleB⟫) θ := by
  have hform : (fun t : ℝ ↦ exampleCost (x, circleLineWithMetric t)) =
      fun t : ℝ ↦ ⟪circleUnitVec t, x⟫ * ⟪circleUnitVec t, x⟫ -
        2 * (⟪circleUnitVec t, x⟫ * ⟪circleUnitVec t, exampleB⟫) + 1 := by
    ext t
    rw [exampleCost_apply, ofWithMetric_circleLineWithMetric, starProjectionMap_circleLine,
      norm_sub_sq_real, norm_smul, Real.norm_eq_abs, norm_circleUnitVec, mul_one, sq_abs,
      inner_smul_left, RCLike.conj_to_real, norm_exampleB, one_pow, sq]
  rw [hform]
  have hdx := hasDerivAt_inner_circleUnitVec x θ
  have hdb := hasDerivAt_inner_circleUnitVec exampleB θ
  refine (((hdx.mul hdx).sub ((hdx.mul hdb).const_mul 2)).add_const 1).congr_deriv ?_
  have hub : ⟪circleUnitVec θ, exampleB⟫ = Real.cos (θ - Real.pi / 16) := by
    rw [exampleB_def, inner_circleUnitVec]
  have hu'b : ⟪circleUnitVec (θ + Real.pi / 2), exampleB⟫ = -Real.sin (θ - Real.pi / 16) := by
    rw [exampleB_def, inner_circleUnitVec,
      show θ + Real.pi / 2 - Real.pi / 16 = (θ - Real.pi / 16) + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two]
  have hsin2 : Real.sin (2 * θ - Real.pi / 8) =
      -2 * (⟪circleUnitVec θ, exampleB⟫ * ⟪circleUnitVec (θ + Real.pi / 2), exampleB⟫) := by
    rw [hub, hu'b, show 2 * θ - Real.pi / 8 = 2 * (θ - Real.pi / 16) by ring, Real.sin_two_mul]
    ring
  rw [hsin2]; ring

/-- Exact angular derivative of `exampleSmoothObjective (x, circleLineWithMetric θ)` at any point
`(x, θ)` satisfying primal stationarity `P_{circleLine θ} x = P_{circleLine θ} b`. -/
theorem hasDerivAt_exampleSmoothObjective_circleLineWithMetric_of_proj_eq
    {x : EuclideanSpace ℝ (Fin 2)} {θ : ℝ}
    (hx : starProjectionMap (circleLine θ) x = starProjectionMap (circleLine θ) exampleB) :
    HasDerivAt (fun t : ℝ ↦ exampleSmoothObjective (x, circleLineWithMetric t))
      (exampleStationarityFn θ) θ := by
  have hinner_eq : ⟪circleUnitVec θ, x⟫ = ⟪circleUnitVec θ, exampleB⟫ := by
    rw [starProjectionMap_circleLine, starProjectionMap_circleLine] at hx
    have hsmul := congrArg (fun v ↦ ⟪circleUnitVec θ, v⟫) hx
    have huu : ⟪circleUnitVec θ, circleUnitVec θ⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_circleUnitVec, one_pow]
    simpa [inner_smul_right, huu] using hsmul
  have hdcost : HasDerivAt (fun t : ℝ ↦ exampleCost (x, circleLineWithMetric t))
      (Real.sin (2 * θ - Real.pi / 8)) θ := by
    refine (hasDerivAt_exampleCost_circleLineWithMetric x θ).congr_deriv ?_
    rw [hinner_eq]; ring
  have hform : (fun t : ℝ ↦ exampleSmoothObjective (x, circleLineWithMetric t)) =
      fun t : ℝ ↦ exampleCost (x, circleLineWithMetric t) - exampleLambda * exampleU *
        Real.log (1 + Real.exp ((Real.sin t ^ 2 - exampleRho ^ 2) / exampleU)) := by
    ext t
    rw [exampleSmoothObjective_apply, ofWithMetric_circleLineWithMetric,
      chordalDist_circleLine_exampleYHat, sq_abs]
  rw [hform]
  have hdsin2 : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 2) (Real.sin (2 * θ)) θ := by
    have hmul := (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_sin θ)
    simp only [← sq] at hmul
    refine hmul.congr_deriv ?_
    rw [Real.sin_two_mul]; ring
  have hdarg : HasDerivAt (fun t : ℝ ↦ (Real.sin t ^ 2 - exampleRho ^ 2) / exampleU)
      (Real.sin (2 * θ) / exampleU) θ :=
    (hdsin2.sub_const (exampleRho ^ 2)).div_const exampleU
  set E₀ : ℝ := Real.exp ((Real.sin θ ^ 2 - exampleRho ^ 2) / exampleU)
  have hdexp : HasDerivAt
      (fun t : ℝ ↦ 1 + Real.exp ((Real.sin t ^ 2 - exampleRho ^ 2) / exampleU))
      (E₀ * (Real.sin (2 * θ) / exampleU)) θ := by
    simpa [E₀] using hdarg.exp.const_add 1
  have hdlog : HasDerivAt
      (fun t : ℝ ↦ exampleLambda * exampleU *
        Real.log (1 + Real.exp ((Real.sin t ^ 2 - exampleRho ^ 2) / exampleU)))
      (exampleLambda * (E₀ / (1 + E₀)) * Real.sin (2 * θ)) θ := by
    refine ((hdexp.log (by positivity)).const_mul (exampleLambda * exampleU)).congr_deriv ?_
    have hu_ne : exampleU ≠ 0 := exampleU_pos.ne'
    dsimp only [E₀]; field_simp
  rw [exampleStationarityFn_apply]
  convert hdcost.sub hdlog using 1

/-- Exact angular derivative of
`θ ↦ exampleSmoothObjective (exampleB, circleLineWithMetric θ)`. -/
theorem hasDerivAt_exampleSmoothObjective_exampleB_circleLineWithMetric (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ exampleSmoothObjective (exampleB, circleLineWithMetric t))
      (exampleStationarityFn θ) θ :=
  hasDerivAt_exampleSmoothObjective_circleLineWithMetric_of_proj_eq rfl

/-- Along the primal-stationary locus `P_{circleLine θ} x = P_{circleLine θ} b`, the norm of the
`y`-partial Riemannian gradient equals `|exampleStationarityFn θ|`. -/
theorem norm_mgradient_right_exampleSmoothObjective_circleLine
    {x : EuclideanSpace ℝ (Fin 2)} {θ : ℝ}
    (hx : starProjectionMap (circleLine θ) x = starProjectionMap (circleLine θ) exampleB) :
    ‖mgradient 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ)
        (fun y' ↦ exampleSmoothObjective (x, y')) (circleLineWithMetric θ)‖ =
      |exampleStationarityFn θ| := by
  have hfy : MDifferentiableAt 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) 𝓘(ℝ)
      (fun y' ↦ exampleSmoothObjective (x, y')) (circleLineWithMetric θ) :=
    ((contMDiff_exampleSmoothObjective (x, circleLineWithMetric θ)).mdifferentiableAt
      (by simp)).comp (circleLineWithMetric θ)
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  rw [norm_mgradient_circleLineWithMetric θ hfy]
  exact congrArg abs (hasDerivAt_exampleSmoothObjective_circleLineWithMetric_of_proj_eq hx).deriv

/-- Along the primal-stationary locus `P_{circleLine θ} x = P_{circleLine θ} b`, the `y`-partial
Riemannian gradient vanishes if and only if `exampleStationarityFn θ = 0`. -/
theorem mgradient_right_exampleSmoothObjective_circleLine_eq_zero_iff
    {x : EuclideanSpace ℝ (Fin 2)} {θ : ℝ}
    (hx : starProjectionMap (circleLine θ) x = starProjectionMap (circleLine θ) exampleB) :
    mgradient 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ)
        (fun y' ↦ exampleSmoothObjective (x, y')) (circleLineWithMetric θ) = 0 ↔
      exampleStationarityFn θ = 0 := by
  rw [← norm_eq_zero, norm_mgradient_right_exampleSmoothObjective_circleLine hx, abs_eq_zero]

/-! ### 5. Interior Stationary Fixed Point and Global Saddle / Local Minimax Solution -/

/-- At `θ = 0` (`y = exampleYHat`), `exampleStationarityFn 0 = -exampleRho < 0`. -/
theorem exampleStationarityFn_zero :
    exampleStationarityFn 0 = -exampleRho ∧ exampleStationarityFn 0 < 0 := by
  have hval : exampleStationarityFn 0 = -exampleRho := by
    rw [exampleStationarityFn_apply, exampleRho_def]; simp [Real.sin_neg]
  exact ⟨hval, hval ▸ neg_neg_of_pos exampleRho_pos⟩

/-- At the lower chordal ball boundary `θ = -π / 8`, `exampleStationarityFn (-π / 8) > 0`. -/
theorem exampleStationarityFn_neg_pi_div_eight_pos :
    0 < exampleStationarityFn (-(Real.pi / 8)) := by
  rw [exampleStationarityFn_apply, exampleLambda_def, exampleRho_def]
  have hsin_sq : Real.sin (-(Real.pi / 8)) ^ 2 - Real.sin (Real.pi / 8) ^ 2 = 0 := by
    rw [Real.sin_neg, neg_sq, sub_self]
  have h2 : 2 * -(Real.pi / 8) = -(Real.pi / 4) := by ring
  rw [hsin_sq, zero_div, Real.exp_zero, h2, Real.sin_neg, Real.sin_pi_div_four]
  have hsqrt2 : (1 : ℝ) < √2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hsin_ge : -1 ≤ Real.sin (-(Real.pi / 4) - Real.pi / 8) := Real.neg_one_le_sin _
  nlinarith

/-- By the Intermediate Value Theorem on `[-π / 8, 0]`, there exists an angle
`θ_* ∈ (-π / 8, 0)` where `exampleStationarityFn θ_* = 0`. -/
theorem exists_exampleStationarityFn_eq_zero_mem_Ioo :
    ∃ θ ∈ Ioo (-(Real.pi / 8)) 0, exampleStationarityFn θ = 0 := by
  have hcont : Continuous exampleStationarityFn := by
    rw [exampleStationarityFn_def]
    refine (Real.continuous_sin.comp
      ((continuous_const.mul continuous_id).sub continuous_const)).sub ?_
    refine (continuous_const.mul ?_).mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))
    have hexp : Continuous (fun θ : ℝ ↦
        Real.exp ((Real.sin θ ^ 2 - exampleRho ^ 2) / exampleU)) :=
      Real.continuous_exp.comp
        (((Real.continuous_sin.pow 2).sub continuous_const).div_const exampleU)
    exact hexp.div (continuous_const.add hexp) fun θ ↦ by positivity
  have ha : -(Real.pi / 8) ≤ 0 := by linarith [Real.pi_pos]
  have hneg := exampleStationarityFn_zero.2
  have hpos := exampleStationarityFn_neg_pi_div_eight_pos
  obtain ⟨θ, hθ_Icc, hθ_zero⟩ := intermediate_value_Icc' ha hcont.continuousOn
    (⟨hneg.le, hpos.le⟩ : (0 : ℝ) ∈ Icc _ _)
  refine ⟨θ, ⟨lt_of_le_of_ne hθ_Icc.1 ?_, lt_of_le_of_ne hθ_Icc.2 ?_⟩, hθ_zero⟩ <;>
    (intro heq; subst heq; linarith)

/-- Any stationary angle `θ_*` (`exampleStationarityFn θ_* = 0`) and vector `x_*` satisfying
`P_{circleLine θ_*} x_* = P_{circleLine θ_*} b` give a joint stationary point of
`exampleSmoothObjective` (with zero partial and full Riemannian gradients) fixed by TSRGDA. -/
theorem stationary_and_tsrgdaFixedPoint_of_exampleStationarityFn_eq_zero
    {x : EuclideanSpace ℝ (Fin 2)} {θ : ℝ}
    (hx : starProjectionMap (circleLine θ) x = starProjectionMap (circleLine θ) exampleB)
    (hθ : exampleStationarityFn θ = 0) :
    let y := circleLineWithMetric θ
    mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun x' ↦ exampleSmoothObjective (x', y)) x = 0 ∧
      mgradient 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) (fun y' ↦ exampleSmoothObjective (x, y')) y = 0 ∧
      mgradient (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ))
        exampleSmoothObjective (x, y) = 0 ∧
      tsrgdaStep 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ)
        exampleSmoothObjective exampleEtaX exampleEtaY (x, y) = (x, y) ∧
      ∀ k : ℕ, tsrgdaIterates 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ)
        exampleSmoothObjective exampleEtaX exampleEtaY (x, y) k = (x, y) := by
  intro y
  have hgx : mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun x' ↦ exampleSmoothObjective (x', y)) x = 0 :=
    (mgradient_left_exampleSmoothObjective_eq_zero_iff x y).mpr
      (by simpa [y, ofWithMetric_circleLineWithMetric] using hx)
  have hgy : mgradient 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ)
      (fun y' ↦ exampleSmoothObjective (x, y')) y = 0 :=
    (mgradient_right_exampleSmoothObjective_circleLine_eq_zero_iff hx).mpr hθ
  have hdiff : MDifferentiableAt
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ)) 𝓘(ℝ)
      exampleSmoothObjective (x, y) :=
    (contMDiff_exampleSmoothObjective (x, y)).mdifferentiableAt (by simp)
  have hgtot : mgradient (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ))
      exampleSmoothObjective (x, y) = 0 := by
    apply (tangentSpaceProdEquiv (x, y)).injective
    rw [tangentSpaceProdEquiv_mgradient exampleSmoothObjective hdiff, hgx, hgy, map_zero]; rfl
  have hstep : tsrgdaStep 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ)
      exampleSmoothObjective exampleEtaX exampleEtaY (x, y) = (x, y) :=
    tsrgdaStep_eq_self_of_mgradient_eq_zero _ _ exampleEtaX exampleEtaY hgx hgy
  refine ⟨hgx, hgy, hgtot, hstep, fun k ↦ ?_⟩
  induction k with
  | zero => rfl
  | succ k ih => rw [tsrgdaIterates_succ, ih, hstep]

/-- **Interior-of-ball stationary fixed point theorem**: there exists `θ_* ∈ (-π / 8, 0)` such
that `y_* = circleLineWithMetric θ_*` lies strictly inside the open chordal uncertainty ball
around `exampleYHat` (`0 < chordalDist < exampleRho`), and for `x_* = P_{y_*} exampleB`,
`(x_*, y_*)` has vanishing partial and full Riemannian gradients and is fixed by TSRGDA. -/
theorem exists_interior_chordalBall_stationary_fixedPoint :
    ∃ θ ∈ Ioo (-(Real.pi / 8)) 0,
      let y := circleLineWithMetric θ
      let x := starProjectionMap y.ofWithMetric exampleB
      0 < chordalDist y.ofWithMetric exampleYHat ∧
        chordalDist y.ofWithMetric exampleYHat < exampleRho ∧
        starProjectionMap y.ofWithMetric x = starProjectionMap y.ofWithMetric exampleB ∧
        mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun x' ↦ exampleSmoothObjective (x', y)) x = 0 ∧
        mgradient 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) (fun y' ↦ exampleSmoothObjective (x, y')) y = 0 ∧
        mgradient (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ))
          exampleSmoothObjective (x, y) = 0 ∧
        ∀ k : ℕ, tsrgdaIterates 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ)
          exampleSmoothObjective exampleEtaX exampleEtaY (x, y) k = (x, y) := by
  obtain ⟨θ, hθ_mem, hθ_zero⟩ := exists_exampleStationarityFn_eq_zero_mem_Ioo
  refine ⟨θ, hθ_mem, ?_⟩
  dsimp only
  have hIcc : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hθ_mem.1, Real.pi_pos], by linarith [hθ_mem.2, Real.pi_pos]⟩
  have hd_pos : 0 < chordalDist (circleLine θ) exampleYHat := by
    rw [chordalDist_circleLine_exampleYHat, abs_pos]
    exact ne_of_lt (Real.sin_neg_of_neg_of_neg_pi_lt hθ_mem.2
      (by linarith [hθ_mem.1, Real.pi_pos]))
  have hd_lt : chordalDist (circleLine θ) exampleYHat < exampleRho :=
    (chordalDist_circleLine_lt_exampleRho_iff hIcc).mpr
      (abs_lt.mpr ⟨hθ_mem.1, by linarith [hθ_mem.2, Real.pi_pos]⟩)
  have hproj := DFunLike.congr_fun (isIdempotentElem_starProjectionMap (circleLine θ)) exampleB
  obtain ⟨hgx, hgy, hgtot, _, hiter⟩ :=
    stationary_and_tsrgdaFixedPoint_of_exampleStationarityFn_eq_zero hproj hθ_zero
  simpa only [ofWithMetric_circleLineWithMetric] using
    ⟨hd_pos, hd_lt, hproj, hgx, hgy, hgtot, hiter⟩

private theorem exampleRho_sq_eq : exampleRho ^ 2 = (2 - √2) / 4 := by
  rw [exampleRho_def]
  have h := Real.sin_sq (Real.pi / 8)
  have hcos : Real.cos (2 * (Real.pi / 8)) = √2 / 2 := by
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four]
  linarith [Real.cos_two_mul (Real.pi / 8)]

private theorem exampleSmoothObjective_exampleB_neg_of_ge_exampleRho
    {y : TauCeti.WithMetric (grassmannianMetric 1 2)}
    (hy : exampleRho ≤ chordalDist y.ofWithMetric exampleYHat) :
    exampleSmoothObjective (exampleB, y) < 0 := by
  set d := chordalDist y.ofWithMetric exampleYHat
  have hd_nonneg : 0 ≤ d := chordalDist_nonneg _ _
  have hrho_nonneg : 0 ≤ exampleRho := exampleRho_pos.le
  have hsq_nonneg : 0 ≤ d ^ 2 - exampleRho ^ 2 := by nlinarith
  by_cases hlarge : (3 / 140 : ℝ) ≤ d ^ 2 - exampleRho ^ 2
  · have hcd : chordalDist y.ofWithMetric (circleLine (Real.pi / 16)) ≤ 1 := by
      simpa using chordalDist_le_sqrt_rank y.ofWithMetric (circleLine (Real.pi / 16))
    have hcd0 := chordalDist_nonneg y.ofWithMetric (circleLine (Real.pi / 16))
    have hcost_le_one : exampleCost (exampleB, y) ≤ 1 := by
      rw [exampleCost_exampleB_eq_sq_chordalDist]; nlinarith
    have hexact := exampleSmoothObjective_le_exampleExactObjective (exampleB, y)
    rw [exampleExactObjective_apply, exampleLambda_def,
      min_eq_right (show exampleRho ^ 2 - d ^ 2 ≤ 0 by linarith)] at hexact
    linarith
  · push Not at hlarge
    have hsqrt2_gt : (7 / 5 : ℝ) < √2 := by
      rw [show (7 / 5 : ℝ) = √((7 / 5 : ℝ) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    have hrho_sq_lt : exampleRho ^ 2 < 3 / 20 := by rw [exampleRho_sq_eq]; linarith
    have hd_sq_lt : d ^ 2 < (3 / 7 : ℝ) ^ 2 := by linarith
    have hd_lt : d < 3 / 7 := by nlinarith
    have hsin16_lt : chordalDist exampleYHat (circleLine (Real.pi / 16)) < 1 / 5 := by
      rw [chordalDist_comm, chordalDist_circleLine_exampleYHat,
        abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))]
      calc Real.sin (Real.pi / 16) < Real.pi / 16 := Real.sin_lt (by positivity)
        _ < 3.15 / 16 := by linarith [Real.pi_lt_d2]
        _ < 1 / 5 := by norm_num
    have htri : chordalDist y.ofWithMetric (circleLine (Real.pi / 16)) < 22 / 35 := by
      calc chordalDist y.ofWithMetric (circleLine (Real.pi / 16))
          ≤ d + chordalDist exampleYHat (circleLine (Real.pi / 16)) :=
            chordalDist_triangle _ _ _
        _ < 3 / 7 + 1 / 5 := add_lt_add hd_lt hsin16_lt
        _ = 22 / 35 := by norm_num
    have hcd0 := chordalDist_nonneg y.ofWithMetric (circleLine (Real.pi / 16))
    have hcost_lt : exampleCost (exampleB, y) < (22 / 35 : ℝ) ^ 2 := by
      rw [exampleCost_exampleB_eq_sq_chordalDist]; nlinarith
    have hexp_ge_one : 1 ≤ Real.exp ((d ^ 2 - exampleRho ^ 2) / exampleU) :=
      Real.one_le_exp (div_nonneg hsq_nonneg exampleU_pos.le)
    have hlog_ge : Real.log 2 ≤
        Real.log (1 + Real.exp ((d ^ 2 - exampleRho ^ 2) / exampleU)) :=
      Real.log_le_log two_pos (by linarith)
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    rw [exampleSmoothObjective_apply, exampleLambda_def, exampleU_def]
    rw [exampleU_def] at hlog_ge
    nlinarith

private theorem exampleSmoothObjective_exampleB_neg_pi_div_sixteen_pos :
    0 < exampleSmoothObjective (exampleB, circleLineWithMetric (-(Real.pi / 16))) := by
  rw [exampleSmoothObjective_apply, exampleCost_exampleB_circleLineWithMetric,
    ofWithMetric_circleLineWithMetric, chordalDist_circleLine_exampleYHat, sq_abs,
    Real.sin_neg, neg_sq, exampleLambda_def, exampleU_def,
    show -(Real.pi / 16) - Real.pi / 16 = -(Real.pi / 8) by ring, Real.sin_neg, neg_sq,
    ← exampleRho_def]
  have hsqrt2_lt : √2 < (29 / 20 : ℝ) := by
    rw [show (29 / 20 : ℝ) = √((29 / 20 : ℝ) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hrho_sq_gt : (11 / 80 : ℝ) < exampleRho ^ 2 := by rw [exampleRho_sq_eq]; linarith
  have hcos_ge : √2 / 2 ≤ Real.cos (Real.pi / 16) := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hsin_double : exampleRho ^ 2 =
      4 * Real.sin (Real.pi / 16) ^ 2 * Real.cos (Real.pi / 16) ^ 2 := by
    rw [exampleRho_def, show Real.pi / 8 = 2 * (Real.pi / 16) by ring, Real.sin_two_mul]; ring
  have hcos_sq_ge : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / 16) ^ 2 := by
    have hsq : (√2 / 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hsin16_le : Real.sin (Real.pi / 16) ^ 2 ≤ (1 / 2 : ℝ) * exampleRho ^ 2 := by
    rw [hsin_double]; nlinarith [sq_nonneg (Real.sin (Real.pi / 16))]
  have hquot_lt : (Real.sin (Real.pi / 16) ^ 2 - exampleRho ^ 2) / (1 / 100 : ℝ) < -6 := by
    linarith
  have hexp6 : (7 : ℝ) ≤ Real.exp 6 := by linarith [Real.add_one_le_exp (6 : ℝ)]
  have hexp_le : Real.exp ((Real.sin (Real.pi / 16) ^ 2 - exampleRho ^ 2) / (1 / 100 : ℝ)) ≤
      1 / 7 := by
    calc Real.exp ((Real.sin (Real.pi / 16) ^ 2 - exampleRho ^ 2) / (1 / 100 : ℝ))
        ≤ Real.exp (-6) := Real.exp_le_exp.mpr hquot_lt.le
      _ = (Real.exp 6)⁻¹ := Real.exp_neg 6
      _ ≤ (7 : ℝ)⁻¹ := inv_anti₀ (by positivity) hexp6
      _ = 1 / 7 := by norm_num
  have hlog_le : Real.log
      (1 + Real.exp ((Real.sin (Real.pi / 16) ^ 2 - exampleRho ^ 2) / (1 / 100 : ℝ))) ≤
      1 / 7 := by
    set E := Real.exp ((Real.sin (Real.pi / 16) ^ 2 - exampleRho ^ 2) / (1 / 100 : ℝ))
    calc Real.log (1 + E) ≤ (1 + E) - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = E := by ring
      _ ≤ 1 / 7 := hexp_le
  nlinarith

private theorem exampleSmoothObjective_exampleB_lt_neg_angle {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    exampleSmoothObjective (exampleB, circleLineWithMetric θ) <
      exampleSmoothObjective (exampleB, circleLineWithMetric (-θ)) := by
  simp only [exampleSmoothObjective_apply, exampleCost_exampleB_circleLineWithMetric,
    ofWithMetric_circleLineWithMetric, chordalDist_circleLine_exampleYHat, sq_abs,
    Real.sin_neg, neg_sq]
  have hdiff : Real.sin (-θ - Real.pi / 16) ^ 2 - Real.sin (θ - Real.pi / 16) ^ 2 =
      Real.sin (2 * θ) * exampleRho := by
    rw [exampleRho_def]
    have h1 : Real.sin (-θ - Real.pi / 16) ^ 2 = (1 - Real.cos (2 * θ + Real.pi / 8)) / 2 := by
      have ha : -θ - Real.pi / 16 = -(θ + Real.pi / 16) := by ring
      have hb : 2 * θ + Real.pi / 8 = 2 * (θ + Real.pi / 16) := by ring
      rw [ha, Real.sin_neg, neg_sq, Real.sin_sq, hb, Real.cos_two_mul]; ring
    have h2 : Real.sin (θ - Real.pi / 16) ^ 2 = (1 - Real.cos (2 * θ - Real.pi / 8)) / 2 := by
      have hb : 2 * θ - Real.pi / 8 = 2 * (θ - Real.pi / 16) := by ring
      rw [Real.sin_sq, hb, Real.cos_two_mul]; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
  have hpos : 0 < Real.sin (2 * θ) * exampleRho :=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2]))
      exampleRho_pos
  linarith

/-- **Global saddle and unconstrained local minimax theorem for the planar benchmark**:
there exists `θ_* ∈ (-π / 8, 0)` such that `y_* = circleLineWithMetric θ_*` satisfies:
1. `0 < chordalDist y_*.ofWithMetric exampleYHat < exampleRho` (strictly inside the chordal
   uncertainty ball and distinct from `exampleYHat`);
2. `(exampleB, y_*)` is a **global saddle point** of `exampleSmoothObjective` on
   `ℝ² × WithMetric (grassmannianMetric 1 2)`;
3. `(exampleB, y_*)` is an **unconstrained local minimax point**
   (`IsLocalMinimaxPointUnconstrained`);
4. Both partial Riemannian gradients and the full product Riemannian gradient of
   `exampleSmoothObjective` vanish at `(exampleB, y_*)` and at `(P_{y_*} exampleB, y_*)`;
5. Both `(exampleB, y_*)` and `(P_{y_*} exampleB, y_*)` are fixed points of TSRGDA. -/
theorem exists_globalSaddle_isLocalMinimaxPointUnconstrained_example :
    ∃ θ ∈ Ioo (-(Real.pi / 8)) 0,
      let y := circleLineWithMetric θ
      let xProj := starProjectionMap y.ofWithMetric exampleB
      0 < chordalDist y.ofWithMetric exampleYHat ∧
        chordalDist y.ofWithMetric exampleYHat < exampleRho ∧
        (∀ (x : EuclideanSpace ℝ (Fin 2)) (y' : TauCeti.WithMetric (grassmannianMetric 1 2)),
          exampleSmoothObjective (exampleB, y') ≤ exampleSmoothObjective (exampleB, y) ∧
            exampleSmoothObjective (exampleB, y) ≤ exampleSmoothObjective (x, y)) ∧
        IsLocalMinimaxPointUnconstrained 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) exampleSmoothObjective (exampleB, y) ∧
        mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (fun x' ↦ exampleSmoothObjective (x', y)) exampleB = 0 ∧
        mgradient 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ)
          (fun y' ↦ exampleSmoothObjective (exampleB, y')) y = 0 ∧
        mgradient (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ))
          exampleSmoothObjective (exampleB, y) = 0 ∧
        (∀ k : ℕ, tsrgdaIterates 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ)
          exampleSmoothObjective exampleEtaX exampleEtaY (exampleB, y) k = (exampleB, y)) ∧
        (∀ k : ℕ, tsrgdaIterates 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ)
          exampleSmoothObjective exampleEtaX exampleEtaY (xProj, y) k = (xProj, y)) := by
  let N := TauCeti.WithMetric (grassmannianMetric 1 2)
  have hcont_y : Continuous (fun y' : N ↦ exampleSmoothObjective (exampleB, y')) :=
    contMDiff_exampleSmoothObjective.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨yStar, _, hyMax⟩ := isCompact_univ.exists_isMaxOn
    (⟨exampleYHatWithMetric, mem_univ _⟩ : (univ : Set N).Nonempty) hcont_y.continuousOn
  obtain ⟨θ, hθ_Icc, hθ_eq⟩ := exists_circleLineWithMetric_mem_Icc yStar
  subst hθ_eq
  have hmax_le : ∀ y' : N, exampleSmoothObjective (exampleB, y') ≤
      exampleSmoothObjective (exampleB, circleLineWithMetric θ) :=
    fun y' ↦ hyMax (mem_univ y')
  have hpos_val : 0 < exampleSmoothObjective (exampleB, circleLineWithMetric θ) :=
    lt_of_lt_of_le exampleSmoothObjective_exampleB_neg_pi_div_sixteen_pos
      (hmax_le (circleLineWithMetric (-(Real.pi / 16))))
  have hd_lt : chordalDist (circleLine θ) exampleYHat < exampleRho := by
    by_contra hge
    push Not at hge
    have hneg := exampleSmoothObjective_exampleB_neg_of_ge_exampleRho
      (y := circleLineWithMetric θ) (by simpa using hge)
    linarith
  have habs_lt : |θ| < Real.pi / 8 := (chordalDist_circleLine_lt_exampleRho_iff hθ_Icc).mp hd_lt
  have hθ_nonpos : θ ≤ 0 := by
    by_contra hθ_pos
    push Not at hθ_pos
    have hθ_lt_half : θ < Real.pi / 2 := by
      have := (abs_lt.mp habs_lt).2; linarith [Real.pi_pos]
    linarith [exampleSmoothObjective_exampleB_lt_neg_angle ⟨hθ_pos, hθ_lt_half⟩,
      hmax_le (circleLineWithMetric (-θ))]
  have hmax_theta :
      IsLocalMax (fun t : ℝ ↦ exampleSmoothObjective (exampleB, circleLineWithMetric t)) θ :=
    Filter.Eventually.of_forall fun t ↦ hmax_le (circleLineWithMetric t)
  have hstat : exampleStationarityFn θ = 0 := by
    rw [← (hasDerivAt_exampleSmoothObjective_exampleB_circleLineWithMetric θ).deriv]
    exact hmax_theta.deriv_eq_zero
  have hθ_ne_zero : θ ≠ 0 := fun h0 ↦ by subst h0; linarith [exampleStationarityFn_zero.2]
  have hθ_Ioo : θ ∈ Ioo (-(Real.pi / 8)) 0 :=
    ⟨(abs_lt.mp habs_lt).1, lt_of_le_of_ne hθ_nonpos hθ_ne_zero⟩
  have hd_pos : 0 < chordalDist (circleLine θ) exampleYHat := by
    rw [chordalDist_circleLine_exampleYHat, abs_pos]
    exact ne_of_lt (Real.sin_neg_of_neg_of_neg_pi_lt hθ_Ioo.2
      (by linarith [hθ_Ioo.1, Real.pi_pos]))
  have hsaddle : ∀ (x : EuclideanSpace ℝ (Fin 2)) (y' : N),
      exampleSmoothObjective (exampleB, y') ≤
          exampleSmoothObjective (exampleB, circleLineWithMetric θ) ∧
        exampleSmoothObjective (exampleB, circleLineWithMetric θ) ≤
          exampleSmoothObjective (x, circleLineWithMetric θ) :=
    fun x y' ↦ ⟨hmax_le y', exampleSmoothObjective_exampleB_le x (circleLineWithMetric θ)⟩
  have hminimax : IsLocalMinimaxPointUnconstrained 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) exampleSmoothObjective
      (exampleB, circleLineWithMetric θ) := by
    rw [isLocalMinimaxPointUnconstrained_iff]
    refine ⟨1, one_pos, fun _ ↦ 0, fun _ _ ↦ le_rfl, tendsto_const_nhds,
      fun δ _ x y' _ _ ↦ ⟨(hsaddle x y').1, circleLineWithMetric θ, ?_, (hsaddle x y').2⟩⟩
    simp [riemannianEDist_self]
  have hf_c1 : ContMDiffAt
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ)) 𝓘(ℝ) 1
      exampleSmoothObjective (exampleB, circleLineWithMetric θ) :=
    (contMDiff_exampleSmoothObjective.of_le (by simp)).contMDiffAt
  obtain ⟨hgx, hgy⟩ := eq_zero_mgradient_of_isLocalMinimaxPointUnconstrained hminimax hf_c1
  obtain ⟨_, _, hgtot, _, hiter_b⟩ :=
    stationary_and_tsrgdaFixedPoint_of_exampleStationarityFn_eq_zero (x := exampleB) rfl hstat
  have hidem := DFunLike.congr_fun (isIdempotentElem_starProjectionMap (circleLine θ)) exampleB
  obtain ⟨_, _, _, _, hiter_proj⟩ :=
    stationary_and_tsrgdaFixedPoint_of_exampleStationarityFn_eq_zero hidem hstat
  refine ⟨θ, hθ_Ioo, ?_⟩
  simpa only [ofWithMetric_circleLineWithMetric] using
    ⟨hd_pos, hd_lt, hsaddle, hminimax, hgx, hgy, hgtot, hiter_b, hiter_proj⟩

end Papers.arxiv_2511_03644
