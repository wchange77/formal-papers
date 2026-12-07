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

public import PaperLib.Optimization.BoxProjection.ExtremePoints
public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2012_04551.Tomography

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Order.Compact

/-!
# Convex Shape Recovery Program (CoShaRP), $K$-Simplex Geometry, and Comparison with SSC

Formalization of Section 3.2 (the Convex Shape Recovery Program , the
$K$-simplex $\Delta_p^K$, the 2D recovery geometry of Figure 2 , and the 3D
$K$-simplex geometry of Figure 3 ) and Remark 1
(, comparison with Sparse Shape Composition ) of
Kadu, van Leeuwen, and Batenburg, "CoShaRP: a convex program for single-shot tomographic shape
sensing" (`arXiv:2012.04551`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_04551.kSimplex`: the $K$-simplex feasible region
  $\Delta_p^K = \{z \in \mathbb{R}^p \mid 0 \le z \le 1,\; \sum_{i=1}^p z_i = K\}$, together with
  feasibility (`kSimplex_nonempty_iff`), convexity, compactness, and specialization to the
  standard probability simplex at $K = 1$ (`kSimplex_one_eq_stdSimplex`).
* `Papers.arxiv_2012_04551.cosharpObj` and `Papers.arxiv_2012_04551.IsCosharpSolution`: the
  Euclidean residual objective $\|M z - y\|_2$ and global optimality over $\Delta_p^K$, existence
  of minimizers (`exists_isCosharpSolution`), convexity of the solution set
  (`convex_setOf_isCosharpSolution`), and noiseless exact recovery
  (`isCosharpSolution_of_eq_and_inj`).
* `Papers.arxiv_2012_04551.dictionaryMeasurementMap` and
  `Papers.arxiv_2012_04551.IsCosharpDictSolution`: composition $A \boldsymbol{\Psi}$ on the
  roto-translation shape dictionary and noiseless binary dictionary recovery
  (`exists_binary_isCosharpDictSolution_of_contained`).
* Extreme points, $\binom{p}{K}$ vertex count, Minkowski--Carathéodory convex-hull reconstruction,
  coordinate-permutation vertex-transitivity, coordinate-facet counts, and 3D regular triangle /
  singleton geometry (`mem_extremePoints_kSimplex_iff`, `ncard_extremePoints_kSimplex`,
  `convexHull_extremePoints_kSimplex`,
  `exists_permLinearIsometry_eq_of_mem_extremePoints_kSimplex`, `fin3_kSimplex_geometry`).
* 2D geometric witnesses (`exists_cosharp_unique_binary_fin2` and
  `exists_cosharp_unique_nonbinary_fin2`) realizing unique binary corner recovery and unique
  interior non-binary recovery at $(7/20, 13/20)$.
* `Papers.arxiv_2012_04551.sscConstraint`, `Papers.arxiv_2012_04551.sscObj`, and
  `Papers.arxiv_2012_04551.IsSscSolution`: Sparse Shape Composition over the $\ell_1$-ball,
  strict constraint inclusion $\Delta_p^K \subsetneq B_1(K)$, exact characterization on
  $[0, 1]^p$, and `exists_ssc_nonunique_while_cosharp_unique_binary`.
-/

public section

namespace Papers.arxiv_2012_04551

open Set
open scoped Matrix

/-! ### 1. $K$-simplex feasible set and the Convex Shape Recovery Program -/

section CosharpProgram

/-- The $K$-simplex feasible set
$\Delta_p^K = \{z \in \mathbb{R}^p \mid (\forall i,\; 0 \le z_i \le 1) \wedge \sum_i z_i = K\}$,
realized via `BoxProjection.uniformBoxSimplexSet 0 1 K`. -/
def kSimplex (p : ℕ) (K : ℝ) : Set (EuclideanSpace ℝ (Fin p)) :=
  BoxProjection.uniformBoxSimplexSet 0 1 K

/-- Definitional equation for `kSimplex`. -/
theorem kSimplex_def (p : ℕ) (K : ℝ) :
    kSimplex p K = BoxProjection.uniformBoxSimplexSet 0 1 K :=
  (rfl)

/-- Identification of `kSimplex p K` with `BoxProjection.boxSimplexSet 0 1 K`. -/
theorem kSimplex_eq_boxSimplexSet (p : ℕ) (K : ℝ) :
    kSimplex p K = BoxProjection.boxSimplexSet (fun _ : Fin p ↦ (0 : ℝ)) (fun _ ↦ 1) K :=
  BoxProjection.uniformBoxSimplexSet_eq_boxSimplexSet 0 1 K

/-- Pointwise coordinate and sum characterization of membership in `kSimplex p K`. -/
@[simp, grind =]
theorem mem_kSimplex_iff {p : ℕ} {K : ℝ} {z : EuclideanSpace ℝ (Fin p)} :
    z ∈ kSimplex p K ↔ (∀ i : Fin p, 0 ≤ z i ∧ z i ≤ 1) ∧ ∑ i : Fin p, z i = K := by
  rw [kSimplex_def, BoxProjection.mem_uniformBoxSimplexSet_iff,
    BoxProjection.isUniformBoxSimplexFeasible_iff]

/-- At unit budget $K = 1$, the $K$-simplex coincides with the standard probability simplex. -/
theorem kSimplex_one_eq_stdSimplex (p : ℕ) :
    kSimplex p 1 = Optimization.stdSimplex (Fin p) := by
  rw [kSimplex_eq_boxSimplexSet, Optimization.stdSimplex_eq_boxSimplexSet]

/-- The $K$-simplex $\Delta_p^K$ is nonempty if and only if $0 \le K \le p$. -/
theorem kSimplex_nonempty_iff {p : ℕ} {K : ℝ} :
    (kSimplex p K).Nonempty ↔ 0 ≤ K ∧ K ≤ (p : ℝ) := by
  rw [kSimplex_eq_boxSimplexSet, BoxProjection.boxSimplexSet_nonempty_iff]
  simp [zero_le_one]

/-- Convexity of the $K$-simplex $\Delta_p^K$. -/
theorem convex_kSimplex (p : ℕ) (K : ℝ) : Convex ℝ (kSimplex p K) := by
  rw [kSimplex_def]
  exact BoxProjection.convex_uniformBoxSimplexSet 0 1 K

/-- Closedness of the $K$-simplex $\Delta_p^K$. -/
theorem isClosed_kSimplex (p : ℕ) (K : ℝ) : IsClosed (kSimplex p K) := by
  rw [kSimplex_eq_boxSimplexSet]
  exact BoxProjection.isClosed_boxSimplexSet _ _ _

/-- Compactness of the $K$-simplex $\Delta_p^K$. -/
theorem isCompact_kSimplex (p : ℕ) (K : ℝ) : IsCompact (kSimplex p K) := by
  rw [kSimplex_def]
  exact BoxProjection.isCompact_uniformBoxSimplexSet 0 1 K

/-- Completeness of the $K$-simplex $\Delta_p^K$. -/
theorem isComplete_kSimplex (p : ℕ) (K : ℝ) : IsComplete (kSimplex p K) :=
  (isCompact_kSimplex p K).isComplete

/-- CoShaRP Euclidean data-misfit objective $z \mapsto \|M z - y\|_2$. -/
noncomputable def cosharpObj {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ‖M z - y‖

/-- Unapplied definitional equation for `cosharpObj`. -/
theorem cosharpObj_def {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) :
    cosharpObj M y = fun z ↦ ‖M z - y‖ :=
  (rfl)

/-- Pointwise evaluation formula for `cosharpObj`. -/
@[simp, grind =]
theorem cosharpObj_apply {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin p)) :
    cosharpObj M y z = ‖M z - y‖ :=
  (rfl)

/-- Nonnegativity of the CoShaRP objective. -/
theorem cosharpObj_nonneg {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin p)) :
    0 ≤ cosharpObj M y z :=
  norm_nonneg _

/-- The CoShaRP objective vanishes at $z$ if and only if $M z = y$. -/
theorem cosharpObj_eq_zero_iff {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin p)) :
    cosharpObj M y z = 0 ↔ M z = y := by
  rw [cosharpObj_apply, norm_sub_eq_zero_iff]

/-- Continuity of the CoShaRP objective $z \mapsto \|M z - y\|_2$. -/
theorem continuous_cosharpObj {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) :
    Continuous (cosharpObj M y) := by
  rw [cosharpObj_def]
  fun_prop

/-- Global convexity of the CoShaRP objective on $\mathbb{R}^p$. -/
theorem convexOn_univ_cosharpObj {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) :
    ConvexOn ℝ Set.univ (cosharpObj M y) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [cosharpObj_apply, smul_eq_mul]
  have hlin : M (a • z₁ + b • z₂) - y = a • (M z₁ - y) + b • (M z₂ - y) := by
    calc M (a • z₁ + b • z₂) - y
        = a • M z₁ + b • M z₂ - (a + b) • y := by rw [map_add, map_smul, map_smul, hab, one_smul]
      _ = a • (M z₁ - y) + b • (M z₂ - y) := by rw [add_smul, smul_sub, smul_sub]; abel
  calc ‖M (a • z₁ + b • z₂) - y‖
      = ‖a • (M z₁ - y) + b • (M z₂ - y)‖ := by rw [hlin]
    _ ≤ ‖a • (M z₁ - y)‖ + ‖b • (M z₂ - y)‖ := norm_add_le _ _
    _ = a * ‖M z₁ - y‖ + b * ‖M z₂ - y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- Convexity of the CoShaRP objective on the $K$-simplex $\Delta_p^K$. -/
theorem convexOn_cosharpObj {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (K : ℝ) :
    ConvexOn ℝ (kSimplex p K) (cosharpObj M y) :=
  (convexOn_univ_cosharpObj M y).subset (Set.subset_univ _) (convex_kSimplex p K)

/-- Global optimality predicate for the Convex Shape Recovery Program:
$z \in \Delta_p^K$ minimizes $\|M w - y\|_2$ over all $w \in \Delta_p^K$. -/
def IsCosharpSolution {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (K : ℝ) (z : EuclideanSpace ℝ (Fin p)) : Prop :=
  z ∈ kSimplex p K ∧ IsMinOn (cosharpObj M y) (kSimplex p K) z

/-- Unapplied definitional equation for `IsCosharpSolution`. -/
theorem isCosharpSolution_def {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (K : ℝ) :
    IsCosharpSolution M y K =
      fun z ↦ z ∈ kSimplex p K ∧ IsMinOn (cosharpObj M y) (kSimplex p K) z :=
  (rfl)

/-- Characterization of `IsCosharpSolution`. -/
@[simp, grind =]
theorem isCosharpSolution_iff {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (K : ℝ) (z : EuclideanSpace ℝ (Fin p)) :
    IsCosharpSolution M y K z ↔ z ∈ kSimplex p K ∧ IsMinOn (cosharpObj M y) (kSimplex p K) z :=
  Iff.rfl

/-- Pointwise inequality characterization of `IsCosharpSolution`. -/
theorem isCosharpSolution_iff_forall {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (K : ℝ) (z : EuclideanSpace ℝ (Fin p)) :
    IsCosharpSolution M y K z ↔
      z ∈ kSimplex p K ∧ ∀ w ∈ kSimplex p K, ‖M z - y‖ ≤ ‖M w - y‖ := by
  rw [isCosharpSolution_iff, isMinOn_iff]
  rfl

/-- The set of CoShaRP optimal solutions forms a convex subset of $\Delta_p^K$. -/
theorem convex_setOf_isCosharpSolution {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (K : ℝ) :
    Convex ℝ {z | IsCosharpSolution M y K z} := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isCosharpSolution_iff_forall] at hz₁ hz₂ ⊢
  refine ⟨convex_kSimplex p K hz₁.1 hz₂.1 ha hb hab, fun w hw ↦ ?_⟩
  have hconv := (convexOn_cosharpObj M y K).2 hz₁.1 hz₂.1 ha hb hab
  simp only [cosharpObj_apply, smul_eq_mul] at hconv
  calc ‖M (a • z₁ + b • z₂) - y‖
      ≤ a * ‖M z₁ - y‖ + b * ‖M z₂ - y‖ := hconv
    _ ≤ a * ‖M w - y‖ + b * ‖M w - y‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (hz₁.2 w hw) ha)
          (mul_le_mul_of_nonneg_left (hz₂.2 w hw) hb)
    _ = ‖M w - y‖ := by rw [← add_mul, hab, one_mul]

/-- Existence of a global CoShaRP minimizer whenever $0 \le K \le p$. -/
theorem exists_isCosharpSolution {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) {K : ℝ} (hK0 : 0 ≤ K) (hKp : K ≤ (p : ℝ)) :
    ∃ z : EuclideanSpace ℝ (Fin p), IsCosharpSolution M y K z := by
  have hne : (kSimplex p K).Nonempty := kSimplex_nonempty_iff.mpr ⟨hK0, hKp⟩
  obtain ⟨z, hz, hmin⟩ :=
    (isCompact_kSimplex p K).exists_isMinOn hne (continuous_cosharpObj M y).continuousOn
  exact ⟨z, hz, hmin⟩

/-- Any feasible coefficient vector $z^\star \in \Delta_p^K$ satisfying $M z^\star = y$ is a
global CoShaRP solution. -/
theorem isCosharpSolution_of_eq {m p : ℕ}
    {M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {y : EuclideanSpace ℝ (Fin m)} {K : ℝ} {zStar : EuclideanSpace ℝ (Fin p)}
    (hz : zStar ∈ kSimplex p K) (hM : M zStar = y) :
    IsCosharpSolution M y K zStar := by
  rw [isCosharpSolution_iff_forall]
  refine ⟨hz, fun w _ ↦ ?_⟩
  rw [hM, sub_self, norm_zero]
  exact norm_nonneg _

/-- Noiseless exact recovery criterion: if $z^\star \in \Delta_p^K$ satisfies $M z^\star = y$ and
no other feasible vector in $\Delta_p^K$ maps to $y$, then $z^\star$ is the unique CoShaRP
solution. -/
theorem isCosharpSolution_of_eq_and_inj {m p : ℕ}
    {M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {y : EuclideanSpace ℝ (Fin m)} {K : ℝ} {zStar : EuclideanSpace ℝ (Fin p)}
    (hz : zStar ∈ kSimplex p K) (hM : M zStar = y)
    (hinj : ∀ z ∈ kSimplex p K, M z = y → z = zStar) :
    IsCosharpSolution M y K zStar ∧ ∀ z, IsCosharpSolution M y K z → z = zStar := by
  refine ⟨isCosharpSolution_of_eq hz hM, fun z hzSol ↦ ?_⟩
  rw [isCosharpSolution_iff_forall] at hzSol
  have hle := hzSol.2 zStar hz
  rw [hM, sub_self, norm_zero] at hle
  have hzero : ‖M z - y‖ = 0 := le_antisymm hle (norm_nonneg _)
  exact hinj z hzSol.1 (norm_sub_eq_zero_iff.mp hzero)

/-- Composite dictionary measurement operator $A \boldsymbol{\Psi}$ mapping dictionary
coefficients in $\mathbb{R}^{S \times J}$ through the voxel-sampled shape dictionary and the
discretized tomographic projection matrix $A \in \mathbb{R}^{m \times n}$. -/
noncomputable def dictionaryMeasurementMap {d S J n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (dict : ShapeDictionary d S J)
    (voxels : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin S × Fin J) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (A.toEuclideanLin.toContinuousLinearMap).comp
    ((dict.voxelMatrix voxels).toEuclideanLin.toContinuousLinearMap)

/-- Definitional equation for `dictionaryMeasurementMap`. -/
theorem dictionaryMeasurementMap_def {d S J n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (dict : ShapeDictionary d S J)
    (voxels : Fin n → EuclideanSpace ℝ (Fin d)) :
    dictionaryMeasurementMap A dict voxels =
      (A.toEuclideanLin.toContinuousLinearMap).comp
        ((dict.voxelMatrix voxels).toEuclideanLin.toContinuousLinearMap) :=
  (rfl)

/-- Evaluation of `dictionaryMeasurementMap` on a dictionary coefficient vector. -/
@[simp, grind =]
theorem dictionaryMeasurementMap_apply {d S J n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (dict : ShapeDictionary d S J)
    (voxels : Fin n → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin S × Fin J)) :
    dictionaryMeasurementMap A dict voxels z =
      A.toEuclideanLin.toContinuousLinearMap
        ((dict.voxelMatrix voxels).toEuclideanLin.toContinuousLinearMap z) :=
  (rfl)

/-- `dictionaryMeasurementMap` coincides with the continuous linear operator induced by the matrix
product $A \boldsymbol{\Psi}$. -/
theorem dictionaryMeasurementMap_eq_toContinuousLinearMap_mul {d S J n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (dict : ShapeDictionary d S J)
    (voxels : Fin n → EuclideanSpace ℝ (Fin d)) :
    dictionaryMeasurementMap A dict voxels =
      (A * dict.voxelMatrix voxels).toEuclideanLin.toContinuousLinearMap := by
  ext z i
  simp [dictionaryMeasurementMap_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec_mulVec]

/-- Evaluating `dictionaryMeasurementMap` applies $A$ to the voxel samples of
`dict.imageOfCoeff z`. -/
theorem dictionaryMeasurementMap_eq_imageOfCoeff {d S J n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (dict : ShapeDictionary d S J)
    (voxels : Fin n → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin S × Fin J)) :
    dictionaryMeasurementMap A dict voxels z =
      A.toEuclideanLin.toContinuousLinearMap
        (WithLp.toLp 2 fun v ↦ dict.imageOfCoeff z (voxels v)) := by
  rw [dictionaryMeasurementMap_apply]
  congr 1
  ext v
  exact dict.toEuclideanCLM_voxelMatrix_apply voxels z v

/-- CoShaRP optimality directly over the product-indexed dictionary $K$-simplex
$\Delta_{S \times J}^K$. -/
def IsCosharpDictSolution {d S J n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (dict : ShapeDictionary d S J) (voxels : Fin n → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin m)) (K : ℝ)
    (z : EuclideanSpace ℝ (Fin S × Fin J)) : Prop :=
  z ∈ BoxProjection.uniformBoxSimplexSet 0 1 K ∧
    IsMinOn (fun w ↦ ‖dictionaryMeasurementMap A dict voxels w - y‖)
      (BoxProjection.uniformBoxSimplexSet 0 1 K) z

/-- Unapplied definitional equation for `IsCosharpDictSolution`. -/
theorem isCosharpDictSolution_def {d S J n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (dict : ShapeDictionary d S J) (voxels : Fin n → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin m)) (K : ℝ) :
    IsCosharpDictSolution A dict voxels y K =
      fun z ↦ z ∈ BoxProjection.uniformBoxSimplexSet 0 1 K ∧
        IsMinOn (fun w ↦ ‖dictionaryMeasurementMap A dict voxels w - y‖)
          (BoxProjection.uniformBoxSimplexSet 0 1 K) z :=
  (rfl)

/-- Characterization of `IsCosharpDictSolution`. -/
@[simp, grind =]
theorem isCosharpDictSolution_iff {d S J n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (dict : ShapeDictionary d S J) (voxels : Fin n → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin m)) (K : ℝ)
    (z : EuclideanSpace ℝ (Fin S × Fin J)) :
    IsCosharpDictSolution A dict voxels y K z ↔
      z ∈ BoxProjection.uniformBoxSimplexSet 0 1 K ∧
        IsMinOn (fun w ↦ ‖dictionaryMeasurementMap A dict voxels w - y‖)
          (BoxProjection.uniformBoxSimplexSet 0 1 K) z :=
  Iff.rfl

/-- Equivalence between `IsCosharpDictSolution` over `Fin S × Fin J` and `IsCosharpSolution` over
the flattened index `Fin (S * J)` induced by `finProdFinEquiv`. -/
theorem isCosharpDictSolution_iff_isCosharpSolution {d S J n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (dict : ShapeDictionary d S J)
    (voxels : Fin n → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin m)) (K : ℝ)
    (z : EuclideanSpace ℝ (Fin S × Fin J)) :
    let e : EuclideanSpace ℝ (Fin S × Fin J) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (S * J)) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv
    IsCosharpDictSolution A dict voxels y K z ↔
      IsCosharpSolution
        ((dictionaryMeasurementMap A dict voxels).comp e.symm.toContinuousLinearMap)
        y K (e z) := by
  intro e
  have hmem : ∀ w : EuclideanSpace ℝ (Fin S × Fin J),
      e w ∈ kSimplex (S * J) K ↔ w ∈ BoxProjection.uniformBoxSimplexSet 0 1 K := fun w ↦ by
    simp only [mem_kSimplex_iff, BoxProjection.mem_uniformBoxSimplexSet_iff,
      BoxProjection.isUniformBoxSimplexFeasible_iff, e,
      LinearIsometryEquiv.piLpCongrLeft_apply]
    rw [← Equiv.sum_comp finProdFinEquiv.symm (fun idx ↦ w idx)]
    exact and_congr
      (Equiv.forall_congr_right (e := finProdFinEquiv.symm)
        (q := fun idx ↦ 0 ≤ w idx ∧ w idx ≤ 1)) Iff.rfl
  rw [isCosharpDictSolution_iff, isCosharpSolution_iff_forall, isMinOn_iff, hmem z]
  refine and_congr_right fun _ ↦ ⟨fun h u hu ↦ ?_, fun h w hw ↦ ?_⟩
  · have hu' : e.symm u ∈ BoxProjection.uniformBoxSimplexSet 0 1 K := by
      rw [← hmem (e.symm u), e.apply_symm_apply]
      exact hu
    simpa [ContinuousLinearMap.comp_apply, e.symm_apply_apply] using h (e.symm u) hu'
  · simpa [ContinuousLinearMap.comp_apply, e.symm_apply_apply] using h (e w) ((hmem w).mpr hw)

/-- When a multi-copy roto-translation image is contained in `dict`, its binary indicator vector
is an extreme point of the dictionary $K$-simplex ($K = \sum_i k_i$) and solves CoShaRP with zero
residual on noiseless measurements. -/
theorem exists_binary_isCosharpDictSolution_of_contained {d S J n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (dict : ShapeDictionary d S J)
    (voxels : Fin n → EuclideanSpace ℝ (Fin d))
    (u : Fin S → EuclideanSpace ℝ (Fin d) → ℝ) (k : Fin S → ℕ)
    (R : (i : Fin S) → Fin (k i) → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (s : (i : Fin S) → Fin (k i) → EuclideanSpace ℝ (Fin d))
    (slot : (i : Fin S) → Fin (k i) → Fin J)
    (hu : ∀ i, u i = dict.shapes i)
    (hR : ∀ i j, R i j = dict.rotations i (slot i j))
    (hs : ∀ i j, s i j = dict.shifts i (slot i j))
    (hinj : ∀ i, Function.Injective (slot i)) :
    let K : ℕ := ∑ i, k i
    let y : EuclideanSpace ℝ (Fin m) :=
      A.toEuclideanLin.toContinuousLinearMap
        (WithLp.toLp 2 fun v ↦ shapeImageModel u k R s (voxels v))
    ∃ z : EuclideanSpace ℝ (Fin S × Fin J),
      z ∈ Set.extremePoints ℝ (BoxProjection.uniformBoxSimplexSet 0 1 (K : ℝ)) ∧
      (∀ r, dict.imageOfCoeff z r = shapeImageModel u k R s r) ∧
      dictionaryMeasurementMap A dict voxels z = y ∧
      IsCosharpDictSolution A dict voxels y (K : ℝ) z := by
  intro K y
  obtain ⟨z, hz01, hzsum, hzimg, hzmeas⟩ :=
    exists_binary_coeff_of_contained dict u k R s slot hu hR hs hinj
  have hext : z ∈ Set.extremePoints ℝ (BoxProjection.uniformBoxSimplexSet 0 1 (K : ℝ)) :=
    BoxProjection.mem_extremePoints_uniformBoxSimplexSet_iff.mpr ⟨hz01, hzsum⟩
  have hMz : dictionaryMeasurementMap A dict voxels z = y := hzmeas voxels A
  refine ⟨z, hext, hzimg, hMz, hext.1, fun w _ ↦ ?_⟩
  dsimp only
  rw [hMz, sub_self, norm_zero]
  exact norm_nonneg _

end CosharpProgram

/-! ### 2. Polytope combinatorics, vertex-transitivity, and 3D simplex geometry -/

section PolytopeGeometry

/-- Extreme points of the $K$-simplex $\Delta_p^K$ ($K \in \mathbb{N}$) are precisely the binary
vectors $z \in \{0, 1\}^p$ summing to $K$. -/
theorem mem_extremePoints_kSimplex_iff {p K : ℕ} {z : EuclideanSpace ℝ (Fin p)} :
    z ∈ Set.extremePoints ℝ (kSimplex p (K : ℝ)) ↔
      (∀ i : Fin p, z i = 0 ∨ z i = 1) ∧ ∑ i : Fin p, z i = (K : ℝ) := by
  rw [kSimplex_def, BoxProjection.mem_extremePoints_uniformBoxSimplexSet_iff]

/-- Canonical bijection between $K$-element subsets of `Fin p` and extreme points of
`kSimplex p K`. -/
noncomputable def kSubsetEquivExtremePointsKSimplex (p K : ℕ) :
    {S : Finset (Fin p) // S.card = K} ≃ ↥(Set.extremePoints ℝ (kSimplex p (K : ℝ))) :=
  BoxProjection.kSubsetEquivExtremePoints (ι := Fin p) K

/-- Pointwise evaluation of `kSubsetEquivExtremePointsKSimplex`. -/
@[simp, grind =]
theorem kSubsetEquivExtremePointsKSimplex_apply (p K : ℕ)
    (S : {S : Finset (Fin p) // S.card = K}) :
    (kSubsetEquivExtremePointsKSimplex p K S : EuclideanSpace ℝ (Fin p)) =
      BoxProjection.binarySetIndicator S.1 :=
  BoxProjection.kSubsetEquivExtremePoints_apply K S

/-- The $K$-simplex $\Delta_p^K$ has exactly $\binom{p}{K}$ extreme points. -/
theorem ncard_extremePoints_kSimplex (p K : ℕ) :
    (Set.extremePoints ℝ (kSimplex p (K : ℝ))).ncard = Nat.choose p K := by
  rw [kSimplex_def, BoxProjection.ncard_extremePoints_uniformBoxSimplexSet, Fintype.card_fin]

/-- Minkowski--Carathéodory representation: $\Delta_p^K$ equals the convex hull of its extreme
points. -/
theorem convexHull_extremePoints_kSimplex (p K : ℕ) :
    convexHull ℝ (Set.extremePoints ℝ (kSimplex p (K : ℝ))) = kSimplex p (K : ℝ) := by
  rw [kSimplex_def, BoxProjection.convexHull_extremePoints_uniformBoxSimplexSet]

/-- Coordinate permutations preserve `kSimplex p K`. -/
theorem permLinearIsometry_mem_kSimplex_iff {p : ℕ} {K : ℝ} (σ : Equiv.Perm (Fin p))
    (z : EuclideanSpace ℝ (Fin p)) :
    BoxProjection.permLinearIsometry σ z ∈ kSimplex p K ↔ z ∈ kSimplex p K := by
  rw [kSimplex_def, BoxProjection.permLinearIsometry_mem_uniformBoxSimplexSet_iff]

/-- Vertex-transitivity of $\Delta_p^K$ under coordinate permutations: any two extreme points are
mapped to one another by `BoxProjection.permLinearIsometry σ` for some $\sigma \in S_p$. -/
theorem exists_permLinearIsometry_eq_of_mem_extremePoints_kSimplex {p K : ℕ}
    {u v : EuclideanSpace ℝ (Fin p)}
    (hu : u ∈ Set.extremePoints ℝ (kSimplex p (K : ℝ)))
    (hv : v ∈ Set.extremePoints ℝ (kSimplex p (K : ℝ))) :
    ∃ σ : Equiv.Perm (Fin p), BoxProjection.permLinearIsometry σ u = v := by
  rw [kSimplex_def] at hu hv
  exact BoxProjection.exists_permLinearIsometry_eq_of_mem_extremePoints hu hv

/-- Number of vertices of $\Delta_p^K$ on the lower coordinate facet $z_{i_0} = 0$. -/
theorem ncard_extremePoints_kSimplex_inter_coord_eq_zero {p : ℕ} (i₀ : Fin p) (K : ℕ) :
    (Set.extremePoints ℝ (kSimplex p (K : ℝ)) ∩
        {z : EuclideanSpace ℝ (Fin p) | z i₀ = 0}).ncard =
      Nat.choose (p - 1) K := by
  rw [kSimplex_def, BoxProjection.ncard_extremePoints_uniformBoxSimplexSet_inter_coord_eq_zero,
    Fintype.card_fin]

/-- Number of vertices of $\Delta_p^K$ on the upper coordinate facet $z_{i_0} = 1$. -/
theorem ncard_extremePoints_kSimplex_inter_coord_eq_one {p : ℕ} (i₀ : Fin p) (K : ℕ) :
    (Set.extremePoints ℝ (kSimplex p (K : ℝ)) ∩
        {z : EuclideanSpace ℝ (Fin p) | z i₀ = 1}).ncard =
      if K = 0 then 0 else Nat.choose (p - 1) (K - 1) := by
  rw [kSimplex_def, BoxProjection.ncard_extremePoints_uniformBoxSimplexSet_inter_coord_eq_one,
    Fintype.card_fin]

/-- Geometry of the 3D $K$-simplices $\Delta_3^K$ for $K \in \{1, 2, 3\}$: $\Delta_3^1$ and
$\Delta_3^2$ each have $3$ vertices forming equilateral triangles of side length $\sqrt{2}$, while
$\Delta_3^3$ collapses to the singleton $\{(1, 1, 1)\}$. -/
theorem fin3_kSimplex_geometry :
    (Set.extremePoints ℝ (kSimplex 3 1)).ncard = 3 ∧
    (∀ u ∈ Set.extremePoints ℝ (kSimplex 3 1), ∀ v ∈ Set.extremePoints ℝ (kSimplex 3 1),
      u ≠ v → dist u v = √2) ∧
    (Set.extremePoints ℝ (kSimplex 3 2)).ncard = 3 ∧
    (∀ u ∈ Set.extremePoints ℝ (kSimplex 3 2), ∀ v ∈ Set.extremePoints ℝ (kSimplex 3 2),
      u ≠ v → dist u v = √2) ∧
    kSimplex 3 3 = {WithLp.toLp 2 fun _ ↦ (1 : ℝ)} := by
  simp only [kSimplex_def]
  exact ⟨BoxProjection.ncard_extremePoints_uniformBoxSimplexSet_fin3_one,
    fun u hu v hv huv ↦ BoxProjection.dist_eq_sqrt_two_of_mem_extremePoints_fin3_one hu hv huv,
    BoxProjection.ncard_extremePoints_uniformBoxSimplexSet_fin3_two,
    fun u hu v hv huv ↦ BoxProjection.dist_eq_sqrt_two_of_mem_extremePoints_fin3_two hu hv huv,
    BoxProjection.uniformBoxSimplexSet_fin3_three_eq_singleton⟩

end PolytopeGeometry

/-! ### 3. 2D recovery geometry of CoShaRP -/

section Geometry2D

private lemma norm_fin1 (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]

private lemma toEuclideanLin_row_fin2_apply (a b : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    (!![a, b] : Matrix (Fin 1) (Fin 2) ℝ).toEuclideanLin.toContinuousLinearMap z 0 =
      a * z 0 + b * z 1 := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]

/-- Planar noisy CoShaRP witness with unique binary corner recovery: for
$M = \begin{pmatrix} 7 & 9 \end{pmatrix}$ and $y = (123 / 10)$, the measurement line $M z = y$
misses both $(0, 1)$ and $(1, 0)$ and intersects $z_1 + z_2 = 1$ at $(-33/20, 53/20)$ strictly
outside $[0, 1]^2$, yet $(0, 1)$ is the unique CoShaRP solution on $\Delta_2^1$. -/
theorem exists_cosharp_unique_binary_fin2 :
    ∃ (M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (y : EuclideanSpace ℝ (Fin 1)),
      M !₂[(0 : ℝ), 1] ≠ y ∧
      M !₂[(1 : ℝ), 0] ≠ y ∧
      (∃ z : EuclideanSpace ℝ (Fin 2), M z = y ∧ ∑ i, z i = 1) ∧
      (∀ z : EuclideanSpace ℝ (Fin 2),
        M z = y ∧ ∑ i, z i = 1 → ¬ ∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
      !₂[(0 : ℝ), 1] ∈ Set.extremePoints ℝ (kSimplex 2 1) ∧
      ∀ z : EuclideanSpace ℝ (Fin 2),
        IsCosharpSolution M y 1 z ↔ z = !₂[(0 : ℝ), 1] := by
  let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (!![(7 : ℝ), 9] : Matrix (Fin 1) (Fin 2) ℝ).toEuclideanLin.toContinuousLinearMap
  let y : EuclideanSpace ℝ (Fin 1) := !₂[(123 / 10 : ℝ)]
  let zStar : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]
  have hM_apply : ∀ z : EuclideanSpace ℝ (Fin 2), M z 0 = 7 * z 0 + 9 * z 1 :=
    toEuclideanLin_row_fin2_apply 7 9
  have hzStar_ext : zStar ∈ Set.extremePoints ℝ (kSimplex 2 1) := by
    rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, mem_extremePoints_kSimplex_iff]
    exact ⟨fun i ↦ by fin_cases i <;> simp [zStar], by simp [zStar, Fin.sum_univ_two]⟩
  refine ⟨M, y, ?_, ?_, ?_, ?_, hzStar_ext, fun z ↦ ?_⟩
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    rw [hM_apply] at h0; simp [y] at h0; norm_num at h0
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    rw [hM_apply] at h0; simp [y] at h0; norm_num at h0
  · refine ⟨!₂[(-33 / 20 : ℝ), 53 / 20], ?_, by simp [Fin.sum_univ_two]; norm_num⟩
    ext i; rw [Subsingleton.elim i 0, hM_apply]; simp [y]; norm_num
  · rintro z ⟨hMz, hsum⟩ hbox
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hMz
    rw [hM_apply] at h0; simp only [y, Matrix.cons_val_zero] at h0
    rw [Fin.sum_univ_two] at hsum
    linarith [(hbox 0).1]
  · rw [isCosharpSolution_iff_forall]
    have hzStar_mem : zStar ∈ kSimplex 2 1 := hzStar_ext.1
    have hzStar_res : ‖M zStar - y‖ = 33 / 10 := by
      rw [norm_fin1, PiLp.sub_apply, hM_apply]; simp [zStar, y]; norm_num
    have hres_ge : ∀ w ∈ kSimplex 2 1, 33 / 10 ≤ ‖M w - y‖ := fun w hw ↦ by
      rw [mem_kSimplex_iff, Fin.sum_univ_two] at hw
      rw [norm_fin1, PiLp.sub_apply, hM_apply]; simp only [y, Matrix.cons_val_zero]
      have hneg : 7 * w 0 + 9 * w 1 - 123 / 10 ≤ -33 / 10 := by linarith [hw.2, (hw.1 1).2]
      rw [abs_of_nonpos (by linarith)]; linarith
    refine ⟨fun ⟨hz, hmin⟩ ↦ ?_, fun hEq ↦ ?_⟩
    · have hle : ‖M z - y‖ ≤ 33 / 10 := hzStar_res ▸ hmin zStar hzStar_mem
      rw [mem_kSimplex_iff, Fin.sum_univ_two] at hz
      rw [norm_fin1, PiLp.sub_apply, hM_apply] at hle
      simp only [y, Matrix.cons_val_zero] at hle
      have h1 : z 1 = 1 := by
        have hneg : 7 * z 0 + 9 * z 1 - 123 / 10 ≤ -33 / 10 := by linarith [hz.2, (hz.1 1).2]
        rw [abs_of_nonpos (by linarith)] at hle; linarith [(hz.1 1).2]
      have h0 : z 0 = 0 := by linarith [hz.2]
      ext i; fin_cases i <;> simp [h0, h1]
    · subst hEq
      exact ⟨hzStar_mem, fun w hw ↦ hzStar_res.trans_le (hres_ge w hw)⟩

/-- Planar noisy CoShaRP witness with unique interior non-binary solution: for
$M = \begin{pmatrix} 6 & 1 \end{pmatrix}$ and $y = (11 / 4)$, the measurement line $M z = y$
misses both $(0, 1)$ and $(1, 0)$ and intersects $\Delta_2^1$ inside $[0, 1]^2$ at
$z^\star = (7/20, 13/20)$, making $z^\star$ the unique (non-binary) CoShaRP solution. -/
theorem exists_cosharp_unique_nonbinary_fin2 :
    ∃ (M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (y : EuclideanSpace ℝ (Fin 1)),
      M !₂[(0 : ℝ), 1] ≠ y ∧
      M !₂[(1 : ℝ), 0] ≠ y ∧
      M !₂[(7 / 20 : ℝ), 13 / 20] = y ∧
      !₂[(7 / 20 : ℝ), 13 / 20] ∈ kSimplex 2 1 ∧
      (¬ ∀ i : Fin 2, (!₂[(7 / 20 : ℝ), 13 / 20] : EuclideanSpace ℝ (Fin 2)) i = 0 ∨
        (!₂[(7 / 20 : ℝ), 13 / 20] : EuclideanSpace ℝ (Fin 2)) i = 1) ∧
      ∀ z : EuclideanSpace ℝ (Fin 2),
        IsCosharpSolution M y 1 z ↔ z = !₂[(7 / 20 : ℝ), 13 / 20] := by
  let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (!![(6 : ℝ), 1] : Matrix (Fin 1) (Fin 2) ℝ).toEuclideanLin.toContinuousLinearMap
  let y : EuclideanSpace ℝ (Fin 1) := !₂[(11 / 4 : ℝ)]
  let zStar : EuclideanSpace ℝ (Fin 2) := !₂[(7 / 20 : ℝ), 13 / 20]
  have hM_apply : ∀ z : EuclideanSpace ℝ (Fin 2), M z 0 = 6 * z 0 + 1 * z 1 :=
    toEuclideanLin_row_fin2_apply 6 1
  have hzStar_mem : zStar ∈ kSimplex 2 1 := by
    rw [mem_kSimplex_iff]
    exact ⟨fun i ↦ by fin_cases i <;> simp [zStar] <;> norm_num,
      by simp [zStar, Fin.sum_univ_two]; norm_num⟩
  have hMzStar : M zStar = y := by
    ext i; rw [Subsingleton.elim i 0, hM_apply]; simp [zStar, y]; norm_num
  have hinj : ∀ z ∈ kSimplex 2 1, M z = y → z = zStar := fun z hz hMz ↦ by
    rw [mem_kSimplex_iff, Fin.sum_univ_two] at hz
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hMz
    rw [hM_apply] at h0; simp only [y, Matrix.cons_val_zero] at h0
    have hz0 : z 0 = 7 / 20 := by linarith [hz.2]
    have hz1 : z 1 = 13 / 20 := by linarith [hz.2]
    dsimp only [zStar]; ext i; fin_cases i <;> simp [hz0, hz1]
  have huniq := isCosharpSolution_of_eq_and_inj hzStar_mem hMzStar hinj
  refine ⟨M, y, ?_, ?_, hMzStar, hzStar_mem, ?_, fun z ↦ ⟨huniq.2 z, fun h ↦ h ▸ huniq.1⟩⟩
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    rw [hM_apply] at h0; simp [y] at h0; norm_num at h0
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    rw [hM_apply] at h0; simp [y] at h0; norm_num at h0
  · intro hbin
    have h0 := hbin 0
    simp only [Matrix.cons_val_zero] at h0
    norm_num at h0

end Geometry2D

/-! ### 4. Comparison of CoShaRP with Sparse Shape Composition (SSC) -/

section ComparisonWithSSC

/-- Sparse Shape Composition (SSC) feasible set: the closed $\ell_1$-ball
$\{z \in \mathbb{R}^p \mid \sum_{i=1}^p |z_i| \le K\}$, realized via `Optimization.l1Ball K`. -/
def sscConstraint (p : ℕ) (K : ℝ) : Set (EuclideanSpace ℝ (Fin p)) :=
  Optimization.l1Ball K

/-- Definitional equation for `sscConstraint`. -/
theorem sscConstraint_def (p : ℕ) (K : ℝ) :
    sscConstraint p K = Optimization.l1Ball K :=
  (rfl)

/-- Pointwise $\ell_1$-norm characterization of `sscConstraint p K`. -/
@[simp, grind =]
theorem mem_sscConstraint_iff {p : ℕ} {K : ℝ} {z : EuclideanSpace ℝ (Fin p)} :
    z ∈ sscConstraint p K ↔ ∑ i : Fin p, |z i| ≤ K :=
  Iff.rfl

/-- Convexity of the SSC $\ell_1$-ball constraint set. -/
theorem convex_sscConstraint (p : ℕ) (K : ℝ) : Convex ℝ (sscConstraint p K) :=
  Optimization.convex_l1Ball K

/-- Closedness of the SSC $\ell_1$-ball constraint set. -/
theorem isClosed_sscConstraint (p : ℕ) (K : ℝ) : IsClosed (sscConstraint p K) :=
  Optimization.isClosed_l1Ball K

/-- Sparse Shape Composition squared-misfit objective
$z \mapsto \frac{1}{2} \|M z - y\|_2^2$. -/
noncomputable def sscObj {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / 2 : ℝ) * ‖M z - y‖ ^ 2

/-- Unapplied definitional equation for `sscObj`. -/
theorem sscObj_def {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) :
    sscObj M y = fun z ↦ (1 / 2 : ℝ) * ‖M z - y‖ ^ 2 :=
  (rfl)

/-- Pointwise evaluation formula for `sscObj`. -/
@[simp, grind =]
theorem sscObj_apply {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin p)) :
    sscObj M y z = (1 / 2 : ℝ) * ‖M z - y‖ ^ 2 :=
  (rfl)

/-- Nonnegativity of `sscObj`. -/
theorem sscObj_nonneg {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin p)) :
    0 ≤ sscObj M y z := by
  rw [sscObj_apply]
  positivity

/-- Algebraic relation $\text{sscObj}(z) = \frac{1}{2} (\text{cosharpObj}(z))^2$. -/
theorem sscObj_eq_half_cosharpObj_sq {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin p)) :
    sscObj M y z = (1 / 2 : ℝ) * cosharpObj M y z ^ 2 :=
  (rfl)

/-- Minimizing the squared misfit `sscObj M y` on any constraint set $S$ is equivalent to
minimizing the unsquared norm misfit `cosharpObj M y` on $S$. -/
theorem isMinOn_sscObj_iff_isMinOn_cosharpObj {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (S : Set (EuclideanSpace ℝ (Fin p)))
    (z : EuclideanSpace ℝ (Fin p)) :
    IsMinOn (sscObj M y) S z ↔ IsMinOn (cosharpObj M y) S z := by
  simp only [isMinOn_iff, sscObj_apply, cosharpObj_apply]
  refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
  · have hsq : ‖M z - y‖ ^ 2 ≤ ‖M w - y‖ ^ 2 := by linarith [h w hw]
    nlinarith [norm_nonneg (M z - y), norm_nonneg (M w - y)]
  · have hle := h w hw
    have hsq : ‖M z - y‖ ^ 2 ≤ ‖M w - y‖ ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
    linarith

/-- Global optimality predicate for Sparse Shape Composition:
$z \in B_1(K)$ minimizes $\frac{1}{2} \|M w - y\|_2^2$ over all $w \in B_1(K)$. -/
def IsSscSolution {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (K : ℝ) (z : EuclideanSpace ℝ (Fin p)) : Prop :=
  z ∈ sscConstraint p K ∧ IsMinOn (sscObj M y) (sscConstraint p K) z

/-- Unapplied definitional equation for `IsSscSolution`. -/
theorem isSscSolution_def {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (K : ℝ) :
    IsSscSolution M y K =
      fun z ↦ z ∈ sscConstraint p K ∧ IsMinOn (sscObj M y) (sscConstraint p K) z :=
  (rfl)

/-- Characterization of `IsSscSolution`. -/
@[simp, grind =]
theorem isSscSolution_iff {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (K : ℝ) (z : EuclideanSpace ℝ (Fin p)) :
    IsSscSolution M y K z ↔
      z ∈ sscConstraint p K ∧ IsMinOn (sscObj M y) (sscConstraint p K) z :=
  Iff.rfl

/-- Every point of the $K$-simplex $\Delta_p^K$ lies in the SSC $\ell_1$-ball $B_1(K)$. -/
theorem kSimplex_subset_sscConstraint (p : ℕ) (K : ℝ) :
    kSimplex p K ⊆ sscConstraint p K := by
  intro z hz
  rw [mem_kSimplex_iff] at hz
  rw [mem_sscConstraint_iff]
  have habs : ∑ i : Fin p, |z i| = ∑ i : Fin p, z i :=
    Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hz.1 i).1
  rw [habs, hz.2]

/-- The $K$-simplex coincides with the $\ell_1$-sphere $\{z \mid \|z\|_1 = K\}$ intersected with
the unit hyperbox $[0, 1]^p$. -/
theorem kSimplex_eq_l1Norm_sphere_inter_box (p : ℕ) (K : ℝ) :
    kSimplex p K =
      {z : EuclideanSpace ℝ (Fin p) | ∑ i, |z i| = K} ∩
        {z | ∀ i, 0 ≤ z i ∧ z i ≤ 1} := by
  ext z
  simp only [mem_kSimplex_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hbox, hsum⟩ ↦ ⟨?_, hbox⟩, fun ⟨hsum, hbox⟩ ↦ ⟨hbox, ?_⟩⟩
  · rwa [Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hbox i).1]
  · rwa [← Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hbox i).1]

/-- For every positive budget $K > 0$, the $K$-simplex is a strict subset of the SSC $\ell_1$-ball
since $0 \in B_1(K) \setminus \Delta_p^K$. -/
theorem kSimplex_ssubset_sscConstraint (p : ℕ) {K : ℝ} (hK : 0 < K) :
    kSimplex p K ⊂ sscConstraint p K := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨kSimplex_subset_sscConstraint p K, fun hEq ↦ ?_⟩
  have h0_ssc : (0 : EuclideanSpace ℝ (Fin p)) ∈ sscConstraint p K := by
    rw [mem_sscConstraint_iff]; simp [hK.le]
  have h0_ks : (0 : EuclideanSpace ℝ (Fin p)) ∈ kSimplex p K := hEq.symm ▸ h0_ssc
  rw [mem_kSimplex_iff] at h0_ks
  simp only [PiLp.zero_apply, Finset.sum_const_zero] at h0_ks
  linarith [h0_ks.2]

/-- Concrete 2D recovery separation ($K = 1$): for $M = \begin{pmatrix} 1 & -1 \end{pmatrix}$ and
$y = (1)$, CoShaRP uniquely recovers the binary corner $(1, 0) \in \Delta_2^1$, whereas SSC admits
the entire continuum $\{(t, t - 1) \mid t \in [0, 1]\}$ of optimal solutions, including the
non-binary signed vector $(1/2, -1/2) \notin \Delta_2^1$. -/
theorem exists_ssc_nonunique_while_cosharp_unique_binary :
    ∃ (M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (y : EuclideanSpace ℝ (Fin 1)),
      !₂[(1 : ℝ), 0] ∈ Set.extremePoints ℝ (kSimplex 2 1) ∧
      (∀ z : EuclideanSpace ℝ (Fin 2),
        IsCosharpSolution M y 1 z ↔ z = !₂[(1 : ℝ), 0]) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, IsSscSolution M y 1 !₂[t, t - 1]) ∧
      IsSscSolution M y 1 !₂[(1 / 2 : ℝ), -(1 / 2)] ∧
      !₂[(1 / 2 : ℝ), -(1 / 2)] ∉ kSimplex 2 1 ∧
      ¬ ∀ i : Fin 2, (!₂[(1 / 2 : ℝ), -(1 / 2)] : EuclideanSpace ℝ (Fin 2)) i = 0 ∨
        (!₂[(1 / 2 : ℝ), -(1 / 2)] : EuclideanSpace ℝ (Fin 2)) i = 1 := by
  let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (!![(1 : ℝ), -1] : Matrix (Fin 1) (Fin 2) ℝ).toEuclideanLin.toContinuousLinearMap
  let y : EuclideanSpace ℝ (Fin 1) := !₂[(1 : ℝ)]
  let zStar : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  have hM_apply : ∀ z : EuclideanSpace ℝ (Fin 2), M z 0 = 1 * z 0 + (-1) * z 1 :=
    toEuclideanLin_row_fin2_apply 1 (-1)
  have hzStar_ext : zStar ∈ Set.extremePoints ℝ (kSimplex 2 1) := by
    rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, mem_extremePoints_kSimplex_iff]
    exact ⟨fun i ↦ by fin_cases i <;> simp [zStar], by simp [zStar, Fin.sum_univ_two]⟩
  have hMzStar : M zStar = y := by
    ext i; rw [Subsingleton.elim i 0, hM_apply]; simp [zStar, y]
  have hinj : ∀ z ∈ kSimplex 2 1, M z = y → z = zStar := fun z hz hMz ↦ by
    rw [mem_kSimplex_iff, Fin.sum_univ_two] at hz
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hMz
    rw [hM_apply] at h0; simp only [y, Matrix.cons_val_zero] at h0
    have hz0 : z 0 = 1 := by linarith [hz.2]
    have hz1 : z 1 = 0 := by linarith [hz.2]
    dsimp only [zStar]; ext i; fin_cases i <;> simp [hz0, hz1]
  have huniq := isCosharpSolution_of_eq_and_inj hzStar_ext.1 hMzStar hinj
  have hssc_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSscSolution M y 1 !₂[t, t - 1] := fun t ht ↦ by
    rw [isSscSolution_iff]
    refine ⟨?_, fun w _ ↦ ?_⟩
    · rw [mem_sscConstraint_iff, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [abs_of_nonneg ht.1, abs_of_nonpos (by linarith [ht.2])]; linarith
    · have hMt : M !₂[t, t - 1] = y := by
        ext i; rw [Subsingleton.elim i 0, hM_apply]; simp [y]
      change sscObj M y !₂[t, t - 1] ≤ sscObj M y w
      rw [sscObj_apply, hMt, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
      exact sscObj_nonneg M y w
  refine ⟨M, y, hzStar_ext, fun z ↦ ⟨huniq.2 z, fun h ↦ h ▸ huniq.1⟩, hssc_seg, ?_, ?_, ?_⟩
  · convert hssc_seg (1 / 2) ⟨by norm_num, by norm_num⟩ using 1
    ext i; fin_cases i <;> simp; norm_num
  · rw [mem_kSimplex_iff]
    intro ⟨hbox, _⟩
    have h1 := (hbox 1).1; simp at h1; linarith
  · intro hbin
    have h0 := hbin 0
    simp only [Matrix.cons_val_zero] at h0
    norm_num at h0

end ComparisonWithSSC

end Papers.arxiv_2012_04551
