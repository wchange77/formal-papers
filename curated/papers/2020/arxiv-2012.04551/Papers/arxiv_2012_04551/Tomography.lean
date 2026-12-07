module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Kadu, Tristan van Leeuwen, K Joost
   Batenburg, "CoShaRP: a convex program for single-shot tomographic shape sensing",
   arXiv:2012.04551, https://arxiv.org/abs/2012.04551, DOI:
   https://doi.org/10.1088/1361-6420/ac1776. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Support

/-!
# Single-Shot X-Ray Tomography and Roto-Translation Shape Dictionary

Formalization of Section 2 (single-shot X-ray tomography, the cone-beam transform, and the ray
coverage assumption on the discretized forward matrix) and Section 3.1 (the roto-translation image
model and the shape dictionary $\boldsymbol{\Psi}$) of Kadu, van Leeuwen, and Batenburg,
"CoShaRP: a convex program for single-shot tomographic shape sensing" (`arXiv:2012.04551`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_04551.coneBeamTransform`: the half-line cone-beam integral
  $\int_0^\infty x(r + t \varphi) \, \mathrm{d}t$, together with compactness/integrability along
  nonzero rays (`integrableOn_ray_of_continuous_hasCompactSupport`) and linearity.
* `Papers.arxiv_2012_04551.singleShotMeasurements`: the finite-ray single-shot measurement
  vector and its linearity on compactly supported combinations.
* `Papers.arxiv_2012_04551.HasRayCoverage`: every column of the discretized projection matrix
  contains at least one nonzero entry, implying non-vanishing of the continuous linear operator
  (`HasRayCoverage.toEuclideanCLM_ne_zero`).
* `Papers.arxiv_2012_04551.rotoTranslate`, `Papers.arxiv_2012_04551.rotMatrix2D`, and
  `Papers.arxiv_2012_04551.shapeImageModel`: the $SO(d)$-roto-translation action, explicit 2D
  rotation matrices, and the multi-copy shape superposition model.
* `Papers.arxiv_2012_04551.ShapeDictionary` and
  `Papers.arxiv_2012_04551.exists_binary_coeff_of_contained`: exact binary coefficient
  representation and factorization through the discretized forward operator.
* Non-vacuous 2D witness (`radialHat2D`, `demoShapeDict2D`, `demoRayMatrix2D`,
  `exists_binary_coeff_demo2D`, `coneBeamTransform_radialHat2D_zero_e0`).
-/

public section

namespace Papers.arxiv_2012_04551

open MeasureTheory
open scoped Matrix

/-! ### 1. Cone-beam transform -/

section ConeBeamTransform

/-- The cone-beam transform $(A_C x)(r, \varphi) = \int_0^\infty x(r + t \varphi) \, \mathrm{d}t$
along the ray starting at $r \in \mathbb{R}^d$ in direction $\varphi \in \mathbb{R}^d$. -/
noncomputable def coneBeamTransform {d : ℕ} (x : EuclideanSpace ℝ (Fin d) → ℝ)
    (r φ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ t in Set.Ici (0 : ℝ), x (r + t • φ)

/-- Unapplied definitional equation for `coneBeamTransform`. -/
theorem coneBeamTransform_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d) → ℝ) :
    coneBeamTransform x = fun r φ ↦ ∫ t in Set.Ici (0 : ℝ), x (r + t • φ) :=
  (rfl)

/-- Pointwise evaluation formula for `coneBeamTransform`. -/
theorem coneBeamTransform_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d) → ℝ)
    (r φ : EuclideanSpace ℝ (Fin d)) :
    coneBeamTransform x r φ = ∫ t in Set.Ici (0 : ℝ), x (r + t • φ) :=
  (rfl)

/-- The cone-beam transform of the zero image is zero. -/
@[simp, grind =]
theorem coneBeamTransform_zero {d : ℕ} (r φ : EuclideanSpace ℝ (Fin d)) :
    coneBeamTransform (0 : EuclideanSpace ℝ (Fin d) → ℝ) r φ = 0 := by
  simp [coneBeamTransform_apply]

/-- Scaling invariance of the cone-beam transform. -/
theorem coneBeamTransform_smul {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d) → ℝ)
    (r φ : EuclideanSpace ℝ (Fin d)) :
    coneBeamTransform (c • x) r φ = c * coneBeamTransform x r φ := by
  simp only [coneBeamTransform_apply, Pi.smul_apply, smul_eq_mul, integral_const_mul]

/-- Additivity of the cone-beam transform for functions integrable along the ray. -/
theorem coneBeamTransform_add {d : ℕ} {x y : EuclideanSpace ℝ (Fin d) → ℝ}
    {r φ : EuclideanSpace ℝ (Fin d)}
    (hx : IntegrableOn (fun t : ℝ ↦ x (r + t • φ)) (Set.Ici 0) volume)
    (hy : IntegrableOn (fun t : ℝ ↦ y (r + t • φ)) (Set.Ici 0) volume) :
    coneBeamTransform (x + y) r φ = coneBeamTransform x r φ + coneBeamTransform y r φ := by
  simpa only [coneBeamTransform_apply, Pi.add_apply] using integral_add hx hy

/-- Finite additivity of the cone-beam transform for functions integrable along the ray. -/
theorem coneBeamTransform_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d) → ℝ) {r φ : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i ∈ s, IntegrableOn (fun t : ℝ ↦ f i (r + t • φ)) (Set.Ici 0) volume) :
    coneBeamTransform (∑ i ∈ s, f i) r φ = ∑ i ∈ s, coneBeamTransform (f i) r φ := by
  simpa only [coneBeamTransform_apply, Finset.sum_apply] using integral_finsetSum s hf

private lemma exists_ray_cutoff_of_hasCompactSupport {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d) → ℝ} (hx_supp : HasCompactSupport x)
    (r : EuclideanSpace ℝ (Fin d)) {φ : EuclideanSpace ℝ (Fin d)} (hφ : φ ≠ 0) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T < |t| → x (r + t • φ) = 0 := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_ball r |>.mp hx_supp.isCompact.isBounded
  have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
  refine ⟨max 0 (R / ‖φ‖), le_max_left 0 _, fun t ht ↦ ?_⟩
  have hRlt : R < |t| * ‖φ‖ := by
    have hdiv : R / ‖φ‖ < |t| := lt_of_le_of_lt (le_max_right 0 _) ht
    exact (div_lt_iff₀ hφ_pos).mp hdiv
  have hnotmem : r + t • φ ∉ Metric.ball r R := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact not_lt_of_gt hRlt
  have hnot_tsupp : r + t • φ ∉ tsupport x := fun hmem ↦ hnotmem (hR hmem)
  exact image_eq_zero_of_notMem_tsupport hnot_tsupp

/-- Any compactly supported image remains compactly supported along every nonzero ray. -/
theorem hasCompactSupport_ray_of_hasCompactSupport {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d) → ℝ} (hx_supp : HasCompactSupport x)
    (r : EuclideanSpace ℝ (Fin d)) {φ : EuclideanSpace ℝ (Fin d)} (hφ : φ ≠ 0) :
    HasCompactSupport (fun t : ℝ ↦ x (r + t • φ)) := by
  obtain ⟨T, -, hT⟩ := exists_ray_cutoff_of_hasCompactSupport hx_supp r hφ
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T))
    fun t ht ↦ ?_
  by_contra hnot
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
  have hTlt : T < |t| := by
    rcases hnot with hlt | hlt
    · exact lt_of_lt_of_le (by linarith) (neg_le_abs t)
    · exact lt_of_lt_of_le hlt (le_abs_self t)
  exact ht (hT t hTlt)

/-- If $x : \mathbb{R}^d \to \mathbb{R}$ is continuous and compactly supported and
$\varphi \neq 0$, then $t \mapsto x(r + t\varphi)$ is integrable on $[0, \infty)$ and there
exists $T \ge 0$ such that $x(r + t\varphi) = 0$ for all $t > T$ and the cone-beam integral
equals $\int_{[0, T]} x(r + t\varphi)\,\mathrm{d}t$. -/
theorem integrableOn_ray_of_continuous_hasCompactSupport {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d) → ℝ} (hx_cont : Continuous x)
    (hx_supp : HasCompactSupport x) (r : EuclideanSpace ℝ (Fin d))
    {φ : EuclideanSpace ℝ (Fin d)} (hφ : φ ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ x (r + t • φ)) (Set.Ici 0) volume ∧
      ∃ T : ℝ, 0 ≤ T ∧
        coneBeamTransform x r φ = ∫ t in Set.Icc 0 T, x (r + t • φ) ∧
        ∀ t : ℝ, T < t → x (r + t • φ) = 0 := by
  have hcont_ray : Continuous (fun t : ℝ ↦ x (r + t • φ)) := by fun_prop
  have hsupp_ray : HasCompactSupport (fun t : ℝ ↦ x (r + t • φ)) :=
    hasCompactSupport_ray_of_hasCompactSupport hx_supp r hφ
  have hint : IntegrableOn (fun t : ℝ ↦ x (r + t • φ)) (Set.Ici 0) volume :=
    (hcont_ray.integrable_of_hasCompactSupport hsupp_ray).integrableOn
  obtain ⟨T, hT_nonneg, hT_zero⟩ := exists_ray_cutoff_of_hasCompactSupport hx_supp r hφ
  have hzero_tail : ∀ t : ℝ, T < t → x (r + t • φ) = 0 := fun t ht ↦
    hT_zero t (lt_of_lt_of_le ht (le_abs_self t))
  have hint_eq : coneBeamTransform x r φ = ∫ t in Set.Icc 0 T, x (r + t • φ) := by
    rw [coneBeamTransform_apply]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
      (s := Set.Icc (0 : ℝ) T) (t := Set.Ici (0 : ℝ)) (f := fun t : ℝ ↦ x (r + t • φ))
      measurableSet_Ici (fun _ ht ↦ ht.1) fun t ht ↦
        hzero_tail t (lt_of_not_ge fun hle ↦ ht.2 ⟨ht.1, hle⟩)
  exact ⟨hint, T, hT_nonneg, hint_eq, hzero_tail⟩

/-- Ray integrability when the direction $\varphi$ lies on the unit sphere $\mathbb{S}^{d-1}$. -/
theorem integrableOn_ray_of_mem_sphere {d : ℕ} {x : EuclideanSpace ℝ (Fin d) → ℝ}
    (hx_cont : Continuous x) (hx_supp : HasCompactSupport x)
    (r : EuclideanSpace ℝ (Fin d)) {φ : EuclideanSpace ℝ (Fin d)}
    (hφ : φ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    IntegrableOn (fun t : ℝ ↦ x (r + t • φ)) (Set.Ici 0) volume ∧
      ∃ T : ℝ, 0 ≤ T ∧
        coneBeamTransform x r φ = ∫ t in Set.Icc 0 T, x (r + t • φ) ∧
        ∀ t : ℝ, T < t → x (r + t • φ) = 0 := by
  have hφ_ne : φ ≠ 0 := by
    intro hzero
    rw [hzero, Metric.mem_sphere, dist_self] at hφ
    linarith
  exact integrableOn_ray_of_continuous_hasCompactSupport hx_cont hx_supp r hφ_ne

/-- Linearity of `coneBeamTransform` on finite linear combinations of continuous, compactly
supported functions along any nonzero ray. -/
theorem coneBeamTransform_sum {d : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (u : ι → EuclideanSpace ℝ (Fin d) → ℝ) (hu_cont : ∀ i ∈ s, Continuous (u i))
    (hu_supp : ∀ i ∈ s, HasCompactSupport (u i)) (r : EuclideanSpace ℝ (Fin d))
    {φ : EuclideanSpace ℝ (Fin d)} (hφ : φ ≠ 0) :
    coneBeamTransform (∑ i ∈ s, c i • u i) r φ =
      ∑ i ∈ s, c i * coneBeamTransform (u i) r φ := by
  have hint : ∀ i ∈ s, IntegrableOn (fun t : ℝ ↦ (c i • u i) (r + t • φ)) (Set.Ici 0) volume :=
    fun i hi ↦ by
      have hi_ray := (integrableOn_ray_of_continuous_hasCompactSupport
        (hu_cont i hi) (hu_supp i hi) r hφ).1
      exact hi_ray.smul (c i)
  rw [coneBeamTransform_finset_sum s (fun i ↦ c i • u i) hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact coneBeamTransform_smul (c i) (u i) r φ

end ConeBeamTransform

/-! ### 2. Single-shot tomography measurements and ray coverage -/

section SingleShot

/-- Single-shot X-ray tomography measurement vector
$y_i = (A_C x)(r_0, \varphi_i)$ for $i = 1, \dots, m$ from a point source $r_0$ along ray
directions $\varphi_i$. -/
noncomputable def singleShotMeasurements {d m : ℕ} (r₀ : EuclideanSpace ℝ (Fin d))
    (φ : Fin m → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ coneBeamTransform x r₀ (φ i)

/-- Definitional equation for `singleShotMeasurements`. -/
theorem singleShotMeasurements_def {d m : ℕ} (r₀ : EuclideanSpace ℝ (Fin d))
    (φ : Fin m → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d) → ℝ) :
    singleShotMeasurements r₀ φ x = WithLp.toLp 2 fun i ↦ coneBeamTransform x r₀ (φ i) :=
  (rfl)

/-- Coordinate evaluation of `singleShotMeasurements`. -/
@[simp, grind =]
theorem singleShotMeasurements_apply {d m : ℕ} (r₀ : EuclideanSpace ℝ (Fin d))
    (φ : Fin m → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin m) :
    singleShotMeasurements r₀ φ x i = coneBeamTransform x r₀ (φ i) :=
  (rfl)

/-- Single-shot measurements of the zero image vanish. -/
@[simp, grind =]
theorem singleShotMeasurements_zero {d m : ℕ} (r₀ : EuclideanSpace ℝ (Fin d))
    (φ : Fin m → EuclideanSpace ℝ (Fin d)) :
    singleShotMeasurements r₀ φ (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by
  ext i
  simp

/-- Scalar homogeneity of `singleShotMeasurements`. -/
theorem singleShotMeasurements_smul {d m : ℕ} (r₀ : EuclideanSpace ℝ (Fin d))
    (φ : Fin m → EuclideanSpace ℝ (Fin d)) (c : ℝ) (x : EuclideanSpace ℝ (Fin d) → ℝ) :
    singleShotMeasurements r₀ φ (c • x) = c • singleShotMeasurements r₀ φ x := by
  ext i
  simp [coneBeamTransform_smul]

/-- Additivity of `singleShotMeasurements` on images integrable along each ray. -/
theorem singleShotMeasurements_add {d m : ℕ} (r₀ : EuclideanSpace ℝ (Fin d))
    (φ : Fin m → EuclideanSpace ℝ (Fin d)) {x y : EuclideanSpace ℝ (Fin d) → ℝ}
    (hx : ∀ i : Fin m, IntegrableOn (fun t : ℝ ↦ x (r₀ + t • φ i)) (Set.Ici 0) volume)
    (hy : ∀ i : Fin m, IntegrableOn (fun t : ℝ ↦ y (r₀ + t • φ i)) (Set.Ici 0) volume) :
    singleShotMeasurements r₀ φ (x + y) =
      singleShotMeasurements r₀ φ x + singleShotMeasurements r₀ φ y := by
  ext i
  simp [coneBeamTransform_add (hx i) (hy i)]

/-- Linearity of `singleShotMeasurements` on finite linear combinations of continuous,
compactly supported images along nonzero rays. -/
theorem singleShotMeasurements_sum {d m : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (u : ι → EuclideanSpace ℝ (Fin d) → ℝ) (hu_cont : ∀ j ∈ s, Continuous (u j))
    (hu_supp : ∀ j ∈ s, HasCompactSupport (u j)) (r₀ : EuclideanSpace ℝ (Fin d))
    (φ : Fin m → EuclideanSpace ℝ (Fin d)) (hφ : ∀ i : Fin m, φ i ≠ 0) :
    singleShotMeasurements r₀ φ (∑ j ∈ s, c j • u j) =
      ∑ j ∈ s, c j • singleShotMeasurements r₀ φ (u j) := by
  ext i
  simp [coneBeamTransform_sum s c u hu_cont hu_supp r₀ (hφ i)]

/-- Ray-coverage assumption on the discretized forward matrix $A \in \mathbb{R}^{m \times n}$:
every voxel $j$ is intersected by at least one ray $i$, so every column of $A$ contains at least
one nonzero entry. -/
def HasRayCoverage {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ j : Fin n, ∃ i : Fin m, A i j ≠ 0

/-- Definitional equation for `HasRayCoverage`. -/
theorem hasRayCoverage_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    HasRayCoverage A ↔ ∀ j : Fin n, ∃ i : Fin m, A i j ≠ 0 :=
  Iff.rfl

/-- Characterization of `HasRayCoverage`. -/
@[simp, grind =]
theorem hasRayCoverage_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    HasRayCoverage A ↔ ∀ j : Fin n, ∃ i : Fin m, A i j ≠ 0 :=
  Iff.rfl

/-- Ray coverage with at least one voxel forces at least one ray measurement. -/
theorem HasRayCoverage.pos_of_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : HasRayCoverage A) (hn : 0 < n) : 0 < m := by
  obtain ⟨i, -⟩ := hA ⟨0, hn⟩
  exact i.pos

/-- Ray coverage on a non-empty voxel grid guarantees `A.toEuclideanLin ≠ 0`. -/
theorem HasRayCoverage.toEuclideanLin_ne_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : HasRayCoverage A) (hn : 0 < n) : A.toEuclideanLin ≠ 0 := by
  intro hzero
  let j₀ : Fin n := ⟨0, hn⟩
  obtain ⟨i₀, hi₀⟩ := hA j₀
  have hcol := congrArg (fun (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) ↦
    L (EuclideanSpace.single j₀ (1 : ℝ)) i₀) hzero
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single,
    PiLp.ofLp_single, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
    Matrix.col_apply, PiLp.toLp_apply, LinearMap.zero_apply, PiLp.zero_apply] at hcol
  exact hi₀ hcol

/-- Ray coverage on a non-empty voxel grid guarantees that the continuous linear map induced by
$A$ on Euclidean space is nonzero. -/
theorem HasRayCoverage.toEuclideanCLM_ne_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : HasRayCoverage A) (hn : 0 < n) :
    A.toEuclideanLin.toContinuousLinearMap ≠ 0 := by
  intro hzero
  apply hA.toEuclideanLin_ne_zero hn
  ext x i
  have hx := congrArg (fun (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) ↦
    L x i) hzero
  simpa using hx

/-- Adjoint of the rectangular continuous linear operator of a real matrix $A$ equals the
operator of its transpose $A^\top$. -/
theorem adjoint_toContinuousLinearMap_toEuclideanLin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    A.toEuclideanLin.toContinuousLinearMap.adjoint =
      Aᵀ.toEuclideanLin.toContinuousLinearMap := by
  rw [← LinearMap.adjoint_toContinuousLinearMap, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

/-- For a square real matrix, `A.toEuclideanLin.toContinuousLinearMap` coincides with
`Matrix.toEuclideanCLM A` and its adjoint matches `Matrix.adjoint_toEuclideanCLM`. -/
theorem toContinuousLinearMap_toEuclideanLin_eq_toEuclideanCLM {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    A.toEuclideanLin.toContinuousLinearMap = Matrix.toEuclideanCLM (𝕜 := ℝ) A ∧
      A.toEuclideanLin.toContinuousLinearMap.adjoint = Matrix.toEuclideanCLM (𝕜 := ℝ) Aᴴ := by
  have hclm : A.toEuclideanLin.toContinuousLinearMap = Matrix.toEuclideanCLM (𝕜 := ℝ) A := by
    ext x i
    simp [Matrix.toEuclideanCLM_apply]
  refine ⟨hclm, ?_⟩
  rw [hclm, Matrix.adjoint_toEuclideanCLM]

end SingleShot

/-! ### 3. Roto-translation image model and 2D rotations -/

section RotoTranslation

/-- Roto-translation of a shape function $u : \mathbb{R}^d \to \mathbb{R}$ by rotation
$R \in SO(d)$ and shift $s \in \mathbb{R}^d$, evaluated at $r \in \mathbb{R}^d$:
$(u \circ (R \cdot + s))(r) = u(Rr + s)$. -/
def rotoTranslate {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin d) ℝ) (s r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  u (WithLp.toLp 2 (R.1 *ᵥ r.ofLp) + s)

/-- Unapplied definitional equation for `rotoTranslate`. -/
theorem rotoTranslate_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin d) ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    rotoTranslate u R s = fun r ↦ u (WithLp.toLp 2 (R.1 *ᵥ r.ofLp) + s) :=
  (rfl)

/-- Pointwise evaluation formula for `rotoTranslate`. -/
theorem rotoTranslate_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin d) ℝ) (s r : EuclideanSpace ℝ (Fin d)) :
    rotoTranslate u R s r = u (WithLp.toLp 2 (R.1 *ᵥ r.ofLp) + s) :=
  (rfl)

/-- Roto-translation of the zero shape vanishes. -/
@[simp, grind =]
theorem rotoTranslate_zero {d : ℕ} (R : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (s r : EuclideanSpace ℝ (Fin d)) :
    rotoTranslate (0 : EuclideanSpace ℝ (Fin d) → ℝ) R s r = 0 :=
  (rfl)

/-- Pointwise additivity of `rotoTranslate` in the shape function. -/
theorem rotoTranslate_add {d : ℕ} (u v : EuclideanSpace ℝ (Fin d) → ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin d) ℝ) (s r : EuclideanSpace ℝ (Fin d)) :
    rotoTranslate (u + v) R s r = rotoTranslate u R s r + rotoTranslate v R s r :=
  (rfl)

/-- Scalar homogeneity of `rotoTranslate` in the shape function. -/
theorem rotoTranslate_smul {d : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin d) ℝ) (s r : EuclideanSpace ℝ (Fin d)) :
    rotoTranslate (c • u) R s r = c * rotoTranslate u R s r :=
  (rfl)

/-- Connection between `rotoTranslate` and `Matrix.toEuclideanCLM` on the rotation matrix. -/
theorem rotoTranslate_eq_toEuclideanCLM {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin d) ℝ) (s r : EuclideanSpace ℝ (Fin d)) :
    rotoTranslate u R s r = u (Matrix.toEuclideanCLM (𝕜 := ℝ) R.1 r + s) := by
  rw [rotoTranslate_apply, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply]

/-- Connection between `rotoTranslate` and `Matrix.UnitaryGroup.toLinearIsometryEquiv`. -/
theorem rotoTranslate_eq_toLinearIsometryEquiv {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin d) ℝ) (s r : EuclideanSpace ℝ (Fin d)) :
    rotoTranslate u R s r =
      u (Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨R.1, R.2.1⟩ r + s) := by
  rw [rotoTranslate_apply, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]

private noncomputable def rotoHomeomorph {d : ℕ}
    (R : Matrix.specialOrthogonalGroup (Fin d) ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
  (Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨R.1, R.2.1⟩).toHomeomorph.trans
    (Homeomorph.addRight s)

private lemma rotoHomeomorph_apply {d : ℕ} (R : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (s r : EuclideanSpace ℝ (Fin d)) :
    rotoHomeomorph R s r = WithLp.toLp 2 (R.1 *ᵥ r.ofLp) + s := by
  simp [rotoHomeomorph, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]

/-- Continuity of a roto-translated shape function. -/
theorem continuous_rotoTranslate {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : Continuous u) (R : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (s : EuclideanSpace ℝ (Fin d)) : Continuous (rotoTranslate u R s) := by
  have hfun : rotoTranslate u R s = fun r ↦ u (rotoHomeomorph R s r) := by
    ext r
    rw [rotoTranslate_apply, rotoHomeomorph_apply]
  rw [hfun]
  exact hu.comp (rotoHomeomorph R s).continuous

/-- Compact support is preserved by roto-translations. -/
theorem hasCompactSupport_rotoTranslate {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : HasCompactSupport u) (R : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (s : EuclideanSpace ℝ (Fin d)) : HasCompactSupport (rotoTranslate u R s) := by
  let e := rotoHomeomorph R s
  have hfun : rotoTranslate u R s = fun r ↦ u (e r) := by
    ext r
    rw [rotoTranslate_apply, rotoHomeomorph_apply]
  rw [hfun]
  refine HasCompactSupport.of_support_subset_isCompact
    (hu.isCompact.image e.symm.continuous) fun r hr ↦ ?_
  refine ⟨e r, subset_tsupport u hr, ?_⟩
  exact e.symm_apply_apply r

/-- Planar rotation matrix $R(\theta) = \begin{pmatrix} \cos\theta & -\sin\theta \\
\sin\theta & \cos\theta \end{pmatrix}$ in $SO(2)$. -/
noncomputable def rotMatrix2D (θ : ℝ) : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  ⟨!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ],
    Matrix.of_mem_specialOrthogonalGroup_fin_two_iff.mpr
      ⟨rfl, rfl, by rw [neg_sq]; exact Real.cos_sq_add_sin_sq θ⟩⟩

/-- Definitional equation for `rotMatrix2D`. -/
theorem rotMatrix2D_def (θ : ℝ) :
    rotMatrix2D θ =
      ⟨!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ],
        Matrix.of_mem_specialOrthogonalGroup_fin_two_iff.mpr
          ⟨rfl, rfl, by rw [neg_sq]; exact Real.cos_sq_add_sin_sq θ⟩⟩ :=
  (rfl)

/-- Underlying matrix of `rotMatrix2D θ`. -/
@[simp, grind =]
theorem rotMatrix2D_coe (θ : ℝ) :
    (rotMatrix2D θ : Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] :=
  (rfl)

/-- Orthogonality relation $R(\theta)^\top R(\theta) = I$. -/
theorem rotMatrix2D_transpose_mul_self (θ : ℝ) :
    (rotMatrix2D θ : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (rotMatrix2D θ : Matrix (Fin 2) (Fin 2) ℝ) =
      1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp (rotMatrix2D θ).2.1

/-- Orthogonality relation $R(\theta) R(\theta)^\top = I$. -/
theorem rotMatrix2D_mul_transpose_self (θ : ℝ) :
    (rotMatrix2D θ : Matrix (Fin 2) (Fin 2) ℝ) * (rotMatrix2D θ : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
      1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp (rotMatrix2D θ).2.1

/-- Determinant of `rotMatrix2D θ` equals $1$. -/
theorem rotMatrix2D_det (θ : ℝ) :
    (rotMatrix2D θ : Matrix (Fin 2) (Fin 2) ℝ).det = 1 :=
  (rotMatrix2D θ).2.2

/-- Rotation by $0$ is the identity in $SO(2)$. -/
@[simp]
theorem rotMatrix2D_zero : rotMatrix2D 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Composition of 2D rotations corresponds to angle addition. -/
theorem rotMatrix2D_add (θ₁ θ₂ : ℝ) :
    rotMatrix2D (θ₁ + θ₂) = rotMatrix2D θ₁ * rotMatrix2D θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- Inverse of a 2D rotation is rotation by the negated angle. -/
theorem rotMatrix2D_neg (θ : ℝ) : rotMatrix2D (-θ) = (rotMatrix2D θ)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← rotMatrix2D_add, neg_add_cancel, rotMatrix2D_zero]

/-- Multi-copy roto-translation image model from Section 3.1:
$x(r) = \sum_{i=1}^S \sum_{j=1}^{k_i} u_i(R_{i,j} r + s_{i,j})$. -/
def shapeImageModel {d S : ℕ} (u : Fin S → EuclideanSpace ℝ (Fin d) → ℝ) (k : Fin S → ℕ)
    (R : (i : Fin S) → Fin (k i) → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (s : (i : Fin S) → Fin (k i) → EuclideanSpace ℝ (Fin d))
    (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin S, ∑ j : Fin (k i), rotoTranslate (u i) (R i j) (s i j) r

/-- Unapplied definitional equation for `shapeImageModel`. -/
theorem shapeImageModel_def {d S : ℕ} (u : Fin S → EuclideanSpace ℝ (Fin d) → ℝ)
    (k : Fin S → ℕ) (R : (i : Fin S) → Fin (k i) → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (s : (i : Fin S) → Fin (k i) → EuclideanSpace ℝ (Fin d)) :
    shapeImageModel u k R s =
      fun r ↦ ∑ i : Fin S, ∑ j : Fin (k i), rotoTranslate (u i) (R i j) (s i j) r :=
  (rfl)

/-- Pointwise evaluation formula for `shapeImageModel`. -/
theorem shapeImageModel_apply {d S : ℕ} (u : Fin S → EuclideanSpace ℝ (Fin d) → ℝ)
    (k : Fin S → ℕ) (R : (i : Fin S) → Fin (k i) → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (s : (i : Fin S) → Fin (k i) → EuclideanSpace ℝ (Fin d))
    (r : EuclideanSpace ℝ (Fin d)) :
    shapeImageModel u k R s r =
      ∑ i : Fin S, ∑ j : Fin (k i), rotoTranslate (u i) (R i j) (s i j) r :=
  (rfl)

/-- Continuity of `shapeImageModel` when every template shape is continuous. -/
theorem continuous_shapeImageModel {d S : ℕ} {u : Fin S → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ i : Fin S, Continuous (u i)) (k : Fin S → ℕ)
    (R : (i : Fin S) → Fin (k i) → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (s : (i : Fin S) → Fin (k i) → EuclideanSpace ℝ (Fin d)) :
    Continuous (shapeImageModel u k R s) := by
  have hfun : shapeImageModel u k R s =
      fun r ↦ ∑ i : Fin S, ∑ j : Fin (k i), rotoTranslate (u i) (R i j) (s i j) r := by
    ext r
    exact shapeImageModel_apply u k R s r
  rw [hfun]
  exact continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦ continuous_rotoTranslate (hu i) (R i j) (s i j)

/-- Compact support of `shapeImageModel` when every template shape has compact support. -/
theorem hasCompactSupport_shapeImageModel {d S : ℕ}
    {u : Fin S → EuclideanSpace ℝ (Fin d) → ℝ} (hu : ∀ i : Fin S, HasCompactSupport (u i))
    (k : Fin S → ℕ) (R : (i : Fin S) → Fin (k i) → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (s : (i : Fin S) → Fin (k i) → EuclideanSpace ℝ (Fin d)) :
    HasCompactSupport (shapeImageModel u k R s) := by
  have hfun : shapeImageModel u k R s =
      ∑ i : Fin S, ∑ j : Fin (k i), rotoTranslate (u i) (R i j) (s i j) := by
    ext r
    simp [shapeImageModel_apply]
  rw [hfun]
  refine HasCompactSupport.finset_sum fun i _ ↦ HasCompactSupport.finset_sum fun j _ ↦ ?_
  exact hasCompactSupport_rotoTranslate (hu i) (R i j) (s i j)

end RotoTranslation

/-! ### 4. Shape dictionary and binary coefficient representation -/

section ShapeDictionary

/-- Shape dictionary $\boldsymbol{\Psi}$ consisting of $S$ template shapes, each paired with
$J$ candidate rotations and translations in $\mathbb{R}^d$ (total $p = SJ$ atoms). -/
@[ext]
structure ShapeDictionary (d S J : ℕ) where
  /-- Template shapes $u_1, \dots, u_S : \mathbb{R}^d \to \mathbb{R}$. -/
  shapes : Fin S → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Candidate rotations $R_{i,j} \in SO(d)$ for shape $i$ and slot $j$. -/
  rotations : Fin S → Fin J → Matrix.specialOrthogonalGroup (Fin d) ℝ
  /-- Candidate translations $s_{i,j} \in \mathbb{R}^d$ for shape $i$ and slot $j$. -/
  shifts : Fin S → Fin J → EuclideanSpace ℝ (Fin d)

namespace ShapeDictionary

/-- Total dictionary size $p = SJ$. -/
def dim {d S J : ℕ} (_dict : ShapeDictionary d S J) : ℕ :=
  S * J

/-- Definitional equation for `ShapeDictionary.dim`. -/
theorem dim_def {d S J : ℕ} (dict : ShapeDictionary d S J) : dict.dim = S * J :=
  (rfl)

/-- Simplification of `ShapeDictionary.dim` to `S * J`. -/
@[simp, grind =]
theorem dim_eq_mul {d S J : ℕ} (dict : ShapeDictionary d S J) : dict.dim = S * J :=
  (rfl)

/-- Cardinality of the product index type `Fin S × Fin J` equals `dict.dim`. -/
theorem card_prod_eq_dim {d S J : ℕ} (dict : ShapeDictionary d S J) :
    Fintype.card (Fin S × Fin J) = dict.dim := by
  simp

/-- Dictionary atom $\psi_{i,j}(r) = u_i(R_{i,j} r + s_{i,j})$. -/
def atom {d S J : ℕ} (dict : ShapeDictionary d S J) (idx : Fin S × Fin J) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  rotoTranslate (dict.shapes idx.1) (dict.rotations idx.1 idx.2) (dict.shifts idx.1 idx.2)

/-- Unapplied definitional equation for `ShapeDictionary.atom`. -/
theorem atom_def {d S J : ℕ} (dict : ShapeDictionary d S J) (idx : Fin S × Fin J) :
    dict.atom idx =
      rotoTranslate (dict.shapes idx.1) (dict.rotations idx.1 idx.2) (dict.shifts idx.1 idx.2) :=
  (rfl)

/-- Pointwise evaluation of a dictionary atom. -/
@[simp, grind =]
theorem atom_apply {d S J : ℕ} (dict : ShapeDictionary d S J) (idx : Fin S × Fin J)
    (r : EuclideanSpace ℝ (Fin d)) :
    dict.atom idx r =
      rotoTranslate (dict.shapes idx.1) (dict.rotations idx.1 idx.2)
        (dict.shifts idx.1 idx.2) r :=
  (rfl)

/-- Voxel-sampled dictionary matrix $\boldsymbol{\Psi} \in \mathbb{R}^{n \times (SJ)}$ whose
columns evaluate each dictionary atom at the voxel grid points `voxels : Fin n → ℝ^d`. -/
def voxelMatrix {d S J n : ℕ} (dict : ShapeDictionary d S J)
    (voxels : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin S × Fin J) ℝ :=
  Matrix.of fun v idx ↦ dict.atom idx (voxels v)

/-- Definitional equation for `ShapeDictionary.voxelMatrix`. -/
theorem voxelMatrix_def {d S J n : ℕ} (dict : ShapeDictionary d S J)
    (voxels : Fin n → EuclideanSpace ℝ (Fin d)) :
    dict.voxelMatrix voxels = Matrix.of fun v idx ↦ dict.atom idx (voxels v) :=
  (rfl)

/-- Entrywise evaluation of `ShapeDictionary.voxelMatrix`. -/
@[simp, grind =]
theorem voxelMatrix_apply {d S J n : ℕ} (dict : ShapeDictionary d S J)
    (voxels : Fin n → EuclideanSpace ℝ (Fin d)) (v : Fin n) (idx : Fin S × Fin J) :
    dict.voxelMatrix voxels v idx = dict.atom idx (voxels v) :=
  (rfl)

/-- Synthesized image $r \mapsto \sum_{\mathrm{idx}} z_{\mathrm{idx}} \psi_{\mathrm{idx}}(r)$
determined by a dictionary coefficient vector $z \in \mathbb{R}^{SJ}$. -/
def imageOfCoeff {d S J : ℕ} (dict : ShapeDictionary d S J)
    (z : EuclideanSpace ℝ (Fin S × Fin J)) (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ idx : Fin S × Fin J, z idx * dict.atom idx r

/-- Unapplied definitional equation for `ShapeDictionary.imageOfCoeff`. -/
theorem imageOfCoeff_def {d S J : ℕ} (dict : ShapeDictionary d S J)
    (z : EuclideanSpace ℝ (Fin S × Fin J)) :
    dict.imageOfCoeff z = fun r ↦ ∑ idx : Fin S × Fin J, z idx * dict.atom idx r :=
  (rfl)

/-- Pointwise evaluation of `ShapeDictionary.imageOfCoeff`. -/
@[simp, grind =]
theorem imageOfCoeff_apply {d S J : ℕ} (dict : ShapeDictionary d S J)
    (z : EuclideanSpace ℝ (Fin S × Fin J)) (r : EuclideanSpace ℝ (Fin d)) :
    dict.imageOfCoeff z r = ∑ idx : Fin S × Fin J, z idx * dict.atom idx r :=
  (rfl)

/-- Image synthesized by the zero coefficient vector vanishes. -/
theorem imageOfCoeff_zero {d S J : ℕ} (dict : ShapeDictionary d S J)
    (r : EuclideanSpace ℝ (Fin d)) : dict.imageOfCoeff 0 r = 0 := by
  simp

/-- Additivity of `ShapeDictionary.imageOfCoeff` in the coefficient vector. -/
theorem imageOfCoeff_add {d S J : ℕ} (dict : ShapeDictionary d S J)
    (z₁ z₂ : EuclideanSpace ℝ (Fin S × Fin J)) (r : EuclideanSpace ℝ (Fin d)) :
    dict.imageOfCoeff (z₁ + z₂) r = dict.imageOfCoeff z₁ r + dict.imageOfCoeff z₂ r := by
  simp only [imageOfCoeff_apply, PiLp.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `ShapeDictionary.imageOfCoeff` in the coefficient vector. -/
theorem imageOfCoeff_smul {d S J : ℕ} (dict : ShapeDictionary d S J) (c : ℝ)
    (z : EuclideanSpace ℝ (Fin S × Fin J)) (r : EuclideanSpace ℝ (Fin d)) :
    dict.imageOfCoeff (c • z) r = c * dict.imageOfCoeff z r := by
  simp only [imageOfCoeff_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Binary indicator coefficient vector selects the sum of the active atoms. -/
theorem imageOfCoeff_binary {d S J : ℕ} (dict : ShapeDictionary d S J)
    (T : Finset (Fin S × Fin J)) (r : EuclideanSpace ℝ (Fin d)) :
    dict.imageOfCoeff (WithLp.toLp 2 fun idx ↦ if idx ∈ T then (1 : ℝ) else 0) r =
      ∑ idx ∈ T, dict.atom idx r := by
  classical
  simp [imageOfCoeff_apply, ite_mul, one_mul, zero_mul]

/-- Continuity of `dict.imageOfCoeff z` when all template shapes are continuous. -/
theorem continuous_imageOfCoeff {d S J : ℕ} (dict : ShapeDictionary d S J)
    (hu : ∀ i : Fin S, Continuous (dict.shapes i))
    (z : EuclideanSpace ℝ (Fin S × Fin J)) : Continuous (dict.imageOfCoeff z) := by
  have hfun : dict.imageOfCoeff z =
      fun r ↦ ∑ idx : Fin S × Fin J, z idx * dict.atom idx r := by
    ext r
    exact imageOfCoeff_apply dict z r
  rw [hfun]
  refine continuous_finsetSum _ fun idx _ ↦ continuous_const.mul ?_
  exact continuous_rotoTranslate (hu idx.1) (dict.rotations idx.1 idx.2) (dict.shifts idx.1 idx.2)

/-- Compact support of `dict.imageOfCoeff z` when all template shapes have compact support. -/
theorem hasCompactSupport_imageOfCoeff {d S J : ℕ} (dict : ShapeDictionary d S J)
    (hu : ∀ i : Fin S, HasCompactSupport (dict.shapes i))
    (z : EuclideanSpace ℝ (Fin S × Fin J)) : HasCompactSupport (dict.imageOfCoeff z) := by
  have hfun : dict.imageOfCoeff z =
      ∑ idx : Fin S × Fin J, z idx • dict.atom idx := by
    ext r
    simp [imageOfCoeff_apply]
  rw [hfun]
  refine HasCompactSupport.finset_sum fun idx _ ↦ HasCompactSupport.smul_left ?_
  exact hasCompactSupport_rotoTranslate (hu idx.1)
    (dict.rotations idx.1 idx.2) (dict.shifts idx.1 idx.2)

/-- Single-shot measurements of a dictionary synthesis expand linearly over the atoms. -/
theorem singleShotMeasurements_imageOfCoeff {d S J m : ℕ} (dict : ShapeDictionary d S J)
    (hu_cont : ∀ i : Fin S, Continuous (dict.shapes i))
    (hu_supp : ∀ i : Fin S, HasCompactSupport (dict.shapes i))
    (z : EuclideanSpace ℝ (Fin S × Fin J)) (r₀ : EuclideanSpace ℝ (Fin d))
    (φ : Fin m → EuclideanSpace ℝ (Fin d)) (hφ : ∀ i : Fin m, φ i ≠ 0) :
    singleShotMeasurements r₀ φ (dict.imageOfCoeff z) =
      ∑ idx : Fin S × Fin J, z idx • singleShotMeasurements r₀ φ (dict.atom idx) := by
  have hfun : dict.imageOfCoeff z =
      ∑ idx : Fin S × Fin J, z idx • dict.atom idx := by
    ext r
    simp [imageOfCoeff_apply]
  rw [hfun]
  exact singleShotMeasurements_sum Finset.univ (fun idx ↦ z idx) dict.atom
    (fun idx _ ↦ continuous_rotoTranslate (hu_cont idx.1) _ _)
    (fun idx _ ↦ hasCompactSupport_rotoTranslate (hu_supp idx.1) _ _) r₀ φ hφ

/-- Evaluating the linear map of the voxel dictionary matrix at `z` recovers `dict.imageOfCoeff z`
at every voxel. -/
@[simp, grind =]
theorem toEuclideanLin_voxelMatrix_apply {d S J n : ℕ} (dict : ShapeDictionary d S J)
    (voxels : Fin n → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin S × Fin J))
    (v : Fin n) :
    (dict.voxelMatrix voxels).toEuclideanLin z v = dict.imageOfCoeff z (voxels v) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    PiLp.toLp_apply, voxelMatrix_apply, imageOfCoeff_apply]
  refine Finset.sum_congr rfl fun idx _ ↦ mul_comm _ _

/-- Evaluating the continuous linear map of the voxel dictionary matrix at `z` recovers
`dict.imageOfCoeff z` at every voxel. -/
theorem toEuclideanCLM_voxelMatrix_apply {d S J n : ℕ} (dict : ShapeDictionary d S J)
    (voxels : Fin n → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin S × Fin J))
    (v : Fin n) :
    (dict.voxelMatrix voxels).toEuclideanLin.toContinuousLinearMap z v =
      dict.imageOfCoeff z (voxels v) := by
  simp

end ShapeDictionary

/-- Exact binary coefficient representation theorem (Section 3.1): if a multi-copy
roto-translation image `shapeImageModel u k R s` has its shapes in `dict.shapes` and its distinct
copies `(i, j)` embedded injectively into dictionary slots `slot i j`, then there exists a binary
coefficient vector $z \in \{0, 1\}^{SJ}$ with total mass $\sum z = \sum_i k_i$ that reproduces
$x(r)$ everywhere and factors the discretized measurement vector $A x$ as $A \Psi z$. -/
theorem exists_binary_coeff_of_contained {d S J : ℕ} (dict : ShapeDictionary d S J)
    (u : Fin S → EuclideanSpace ℝ (Fin d) → ℝ) (k : Fin S → ℕ)
    (R : (i : Fin S) → Fin (k i) → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (s : (i : Fin S) → Fin (k i) → EuclideanSpace ℝ (Fin d))
    (slot : (i : Fin S) → Fin (k i) → Fin J)
    (hu : ∀ i, u i = dict.shapes i)
    (hR : ∀ i j, R i j = dict.rotations i (slot i j))
    (hs : ∀ i j, s i j = dict.shifts i (slot i j))
    (hinj : ∀ i, Function.Injective (slot i)) :
    ∃ z : EuclideanSpace ℝ (Fin S × Fin J),
      (∀ idx, z idx = 0 ∨ z idx = 1) ∧
      ∑ idx, z idx = ((∑ i, k i : ℕ) : ℝ) ∧
      (∀ r, dict.imageOfCoeff z r = shapeImageModel u k R s r) ∧
      ∀ {m n : ℕ} (voxels : Fin n → EuclideanSpace ℝ (Fin d))
        (A : Matrix (Fin m) (Fin n) ℝ),
        (A.toEuclideanLin.toContinuousLinearMap).comp
          ((dict.voxelMatrix voxels).toEuclideanLin.toContinuousLinearMap) z =
          A.toEuclideanLin.toContinuousLinearMap
            (WithLp.toLp 2 fun v ↦ shapeImageModel u k R s (voxels v)) := by
  classical
  let z : EuclideanSpace ℝ (Fin S × Fin J) :=
    WithLp.toLp 2 fun idx ↦ if idx.2 ∈ Finset.univ.image (slot idx.1) then (1 : ℝ) else 0
  have hz_img : ∀ r, dict.imageOfCoeff z r = shapeImageModel u k R s r := fun r ↦ by
    rw [ShapeDictionary.imageOfCoeff_apply, Fintype.sum_prod_type, shapeImageModel_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum : ∑ a : Fin J, z (i, a) * dict.atom (i, a) r =
        ∑ a ∈ Finset.univ.image (slot i), dict.atom (i, a) r := by
      calc ∑ a : Fin J, z (i, a) * dict.atom (i, a) r
          = ∑ a : Fin J, (if a ∈ Finset.univ.image (slot i) then dict.atom (i, a) r else 0) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            change (if a ∈ Finset.univ.image (slot i) then (1 : ℝ) else 0) * dict.atom (i, a) r =
              _
            split_ifs <;> simp
        _ = ∑ a ∈ Finset.univ.image (slot i), dict.atom (i, a) r := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsum, Finset.sum_image fun a _ b _ hab ↦ hinj i hab]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ShapeDictionary.atom_apply, ← hu i, ← hR i j, ← hs i j]
  refine ⟨z, ?_, ?_, hz_img, ?_⟩
  · intro idx
    change (if idx.2 ∈ Finset.univ.image (slot idx.1) then (1 : ℝ) else 0) = 0 ∨
      (if idx.2 ∈ Finset.univ.image (slot idx.1) then (1 : ℝ) else 0) = 1
    split_ifs <;> simp
  · rw [Fintype.sum_prod_type]
    have hrow : ∀ i : Fin S, ∑ a : Fin J, z (i, a) = (k i : ℝ) := fun i ↦ by
      change ∑ a : Fin J, (if a ∈ Finset.univ.image (slot i) then (1 : ℝ) else 0) = (k i : ℝ)
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_image_of_injective _ (hinj i), Finset.card_fin]
    simp_rw [hrow]
    push_cast
    rfl
  · intro m n voxels A
    rw [ContinuousLinearMap.comp_apply]
    congr 1
    ext v
    rw [ShapeDictionary.toEuclideanCLM_voxelMatrix_apply]
    exact hz_img (voxels v)

end ShapeDictionary

/-! ### 5. Non-vacuous 2D tomography and shape dictionary witness -/

section Witness2D

/-- Concrete radially symmetric 2D hat template of support radius `radius`. -/
noncomputable def radialHat2D (radius : ℝ) (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max (1 - ‖r‖ / radius) 0

/-- Definitional equation for `radialHat2D`. -/
theorem radialHat2D_def (radius : ℝ) :
    radialHat2D radius = fun r ↦ max (1 - ‖r‖ / radius) 0 :=
  (rfl)

/-- Pointwise evaluation of `radialHat2D`. -/
@[simp, grind =]
theorem radialHat2D_apply (radius : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    radialHat2D radius r = max (1 - ‖r‖ / radius) 0 :=
  (rfl)

/-- Continuity of `radialHat2D`. -/
theorem continuous_radialHat2D (radius : ℝ) : Continuous (radialHat2D radius) := by
  have hfun : radialHat2D radius = fun r ↦ max (1 - ‖r‖ / radius) 0 := by
    ext r
    exact radialHat2D_apply radius r
  rw [hfun]
  fun_prop

/-- Compact support of `radialHat2D` for positive `radius`. -/
theorem hasCompactSupport_radialHat2D {radius : ℝ} (hr : 0 < radius) :
    HasCompactSupport (radialHat2D radius) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) radius) fun r hr_supp ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  rw [not_le] at hlt
  have hdiv : 1 < ‖r‖ / radius := (one_lt_div hr).mpr hlt
  have hzero : radialHat2D radius r = 0 := by
    rw [radialHat2D_apply, max_eq_right]
    linarith
  exact hr_supp hzero

/-- Exact cone-beam integral of the unit 2D hat function from the origin along `e₀ = (1, 0)`. -/
theorem coneBeamTransform_radialHat2D_zero_e0 :
    coneBeamTransform (radialHat2D 1) 0 (WithLp.toLp 2 ![1, 0]) = 1 / 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₀, Fin.sum_univ_two]
  have hcutoff : ∀ t : ℝ, 1 < t → radialHat2D 1 (0 + t • e₀) = 0 := fun t ht ↦ by
    rw [zero_add, radialHat2D_apply, div_one, norm_smul, he₀_norm, mul_one,
      Real.norm_of_nonneg (by linarith), max_eq_right (by linarith)]
  have hcone_eq : coneBeamTransform (radialHat2D 1) 0 e₀ =
      ∫ t in Set.Icc (0 : ℝ) 1, radialHat2D 1 (0 + t • e₀) := by
    rw [coneBeamTransform_apply]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
      (s := Set.Icc (0 : ℝ) 1) (t := Set.Ici (0 : ℝ))
      (f := fun t : ℝ ↦ radialHat2D 1 (0 + t • e₀)) measurableSet_Ici
      (fun _ ht ↦ ht.1) fun t ht ↦
        hcutoff t (lt_of_not_ge fun hle ↦ ht.2 ⟨ht.1, hle⟩)
  have hcongr : ∫ t in Set.Icc (0 : ℝ) 1, radialHat2D 1 (0 + t • e₀) =
      ∫ t in Set.Ioc (0 : ℝ) 1, (1 - t) := by
    rw [integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [zero_add, radialHat2D_apply, div_one, norm_smul, he₀_norm, mul_one,
      Real.norm_of_nonneg ht.1.le, max_eq_left (sub_nonneg.mpr ht.2)]
  have hsub_int : ∫ t in (0 : ℝ)..1, (1 - t) =
      (∫ _ in (0 : ℝ)..1, (1 : ℝ)) - ∫ t in (0 : ℝ)..1, t :=
    intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun t : ℝ ↦ t)
      continuousOn_const.intervalIntegrable continuousOn_id.intervalIntegrable
  rw [hcone_eq, hcongr, ← intervalIntegral.integral_of_le (zero_le_one' ℝ),
    hsub_int, intervalIntegral.integral_const, integral_id]
  norm_num

/-- Explicit 2-shape, 2-slot 2D dictionary using `radialHat2D` and `rotMatrix2D`. -/
noncomputable def demoShapeDict2D : ShapeDictionary 2 2 2 where
  shapes := ![radialHat2D 1, radialHat2D 2]
  rotations := ![
    ![rotMatrix2D 0, rotMatrix2D (Real.pi / 2)],
    ![rotMatrix2D (Real.pi / 4), rotMatrix2D (Real.pi / 3)]
  ]
  shifts := ![
    ![0, WithLp.toLp 2 ![2, 0]],
    ![WithLp.toLp 2 ![0, 2], WithLp.toLp 2 ![1, 1]]
  ]

/-- Explicit 4-point 2D voxel grid for the 2D witness. -/
noncomputable def demoVoxels2D : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![0, WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![2, 0]]

/-- Explicit $2 \times 4$ forward ray matrix with full ray coverage across all 4 voxels. -/
def demoRayMatrix2D : Matrix (Fin 2) (Fin 4) ℝ :=
  !![1, 1, 0, 0; 0, 0, 1, 1]

/-- `demoRayMatrix2D` satisfies the ray-coverage assumption. -/
theorem hasRayCoverage_demoRayMatrix2D : HasRayCoverage demoRayMatrix2D := by
  intro j
  fin_cases j
  · exact ⟨0, by norm_num [demoRayMatrix2D]⟩
  · exact ⟨0, by norm_num [demoRayMatrix2D]⟩
  · exact ⟨1, by norm_num [demoRayMatrix2D]⟩
  · exact ⟨1, by norm_num [demoRayMatrix2D]⟩

/-- The forward operator of `demoRayMatrix2D` is nonzero. -/
theorem demoRayMatrix2D_clm_ne_zero :
    demoRayMatrix2D.toEuclideanLin.toContinuousLinearMap ≠ 0 :=
  hasRayCoverage_demoRayMatrix2D.toEuclideanCLM_ne_zero (by norm_num)

/-- Non-vacuous 2D instantiation of `exists_binary_coeff_of_contained`, together with nontrivial
ray-measurement and cone-beam integral evaluations. -/
theorem exists_binary_coeff_demo2D :
    ∃ z : EuclideanSpace ℝ (Fin 2 × Fin 2),
      (∀ idx, z idx = 0 ∨ z idx = 1) ∧
      ∑ idx, z idx = 2 ∧
      (∀ r, demoShapeDict2D.imageOfCoeff z r =
        shapeImageModel demoShapeDict2D.shapes (fun _ ↦ 1)
          (fun i _ ↦ if i = 0 then rotMatrix2D 0 else rotMatrix2D (Real.pi / 3))
          (fun i _ ↦ if i = 0 then (0 : EuclideanSpace ℝ (Fin 2)) else WithLp.toLp 2 ![1, 1]) r) ∧
      (demoRayMatrix2D.toEuclideanLin.toContinuousLinearMap).comp
        ((demoShapeDict2D.voxelMatrix demoVoxels2D).toEuclideanLin.toContinuousLinearMap) z ≠
        0 := by
  let k : Fin 2 → ℕ := fun _ ↦ 1
  let R : (i : Fin 2) → Fin (k i) → Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
    fun i _ ↦ if i = 0 then rotMatrix2D 0 else rotMatrix2D (Real.pi / 3)
  let s : (i : Fin 2) → Fin (k i) → EuclideanSpace ℝ (Fin 2) :=
    fun i _ ↦ if i = 0 then (0 : EuclideanSpace ℝ (Fin 2)) else WithLp.toLp 2 ![1, 1]
  let slot : (i : Fin 2) → Fin (k i) → Fin 2 := fun i _ ↦ if i = 0 then 0 else 1
  have hR : ∀ i j, R i j = demoShapeDict2D.rotations i (slot i j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hs : ∀ i j, s i j = demoShapeDict2D.shifts i (slot i j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hinj : ∀ i, Function.Injective (slot i) := by
    intro i a b _
    exact Subsingleton.elim a b
  obtain ⟨z, hz_bin, hz_sum, hz_img, hz_meas⟩ := exists_binary_coeff_of_contained
    demoShapeDict2D demoShapeDict2D.shapes k R s slot (fun _ ↦ rfl) hR hs hinj
  refine ⟨z, hz_bin, ?_, hz_img, ?_⟩
  · simpa [k, Fin.sum_univ_two] using hz_sum
  · rw [hz_meas demoVoxels2D demoRayMatrix2D]
    intro hzero
    have h0 := congrArg (fun (y : EuclideanSpace ℝ (Fin 2)) ↦ y 0) hzero
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, PiLp.toLp_apply, PiLp.zero_apply,
      Fin.sum_univ_four, demoRayMatrix2D, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, one_mul, zero_mul, add_zero] at h0
    have hterm_nonneg : ∀ i v, 0 ≤ rotoTranslate (demoShapeDict2D.shapes i)
        (R i ⟨0, Nat.zero_lt_one⟩) (s i ⟨0, Nat.zero_lt_one⟩) (demoVoxels2D v) := fun i v ↦ by
      fin_cases i <;> simp [rotoTranslate_apply, demoShapeDict2D, radialHat2D_apply]
    have hpos0 : 1 ≤ shapeImageModel demoShapeDict2D.shapes k R s (demoVoxels2D 0) := by
      rw [shapeImageModel_apply, Fin.sum_univ_two]
      simp only [k, Fin.sum_univ_one]
      have hfirst : rotoTranslate (demoShapeDict2D.shapes 0) (R 0 ⟨0, Nat.zero_lt_one⟩)
          (s 0 ⟨0, Nat.zero_lt_one⟩) (demoVoxels2D 0) = 1 := by
        simp [R, s, rotoTranslate_apply, demoShapeDict2D, demoVoxels2D, radialHat2D_apply]
      have hsecond := hterm_nonneg 1 0
      linarith
    have hnonneg1 : 0 ≤ shapeImageModel demoShapeDict2D.shapes k R s (demoVoxels2D 1) := by
      rw [shapeImageModel_apply, Fin.sum_univ_two]
      simp only [k, Fin.sum_univ_one]
      exact add_nonneg (hterm_nonneg 0 1) (hterm_nonneg 1 1)
    linarith

end Witness2D

end Papers.arxiv_2012_04551
