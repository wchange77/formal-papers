module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriele Gradoni, Federico Panichi, Giorgio
   Turchetti, "Propagation of rays in 2D and 3D waveguides: a stability analysis with Lyapunov
   and Reversibility fast indicators", arXiv:2101.04589 (v1), https://arxiv.org/abs/2101.04589,
   DOI: https://doi.org/10.1063/5.0043782. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.CovarianceBilin
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.SymplecticGroup

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration

/-!
# Symplectic Lyapunov Error and Tangent Cocycle

Formalization of isotropic unit noise, independent noise families, squared Lyapunov error, basis
independence, symplectic norm bounds, and the tangent cocycle first-order limit from Section 4 of
Gradoni–Panichi–Turchetti (`arXiv:2101.04589v1`), proved under standard Lean axioms.

## Main Declarations

* `IsIsotropicUnitNoise`: zero-mean, unit-covariance random vector with Gaussian witness
  `exists_isotropicUnitNoise`.
* `IsIndependentNoiseFamily`: independent family of isotropic unit noise vectors with
  product-Gaussian witness `exists_independentNoiseFamily`.
* `lyapunovErrorSq`: squared Lyapunov error `Matrix.trace (Aᵀ * A)`, equal to squared Frobenius
  seminorm, basis-independent, invariant under symplectic inversion, and bounded below by
  `2 * Fintype.card l` on `Matrix.symplecticGroup l ℝ`.
* `cocycleProduct`, `hasFDerivAt_iterate`, `tendsto_forwardInitialNoisy_div`: tangent cocycle
  `L_n(x) = DM^n(x)` and exact `ε → 0` directional displacement limit.

## Source Correspondence

`paper.tex`, Section 4 (`eq15`, `eq16`, `eq17`, `eq18`, `eq21`).

## Formalization Notes

None in the definitions and identities of this module.
-/

namespace Papers.arxiv_2101_04589

public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped InnerProductSpace Topology

section IsotropicUnitNoise

/-- A random vector `ξ : Ω → EuclideanSpace ℝ ι` with zero mean and unit covariance operator. -/
def IsIsotropicUnitNoise {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (μ : Measure Ω) (ξ : Ω → EuclideanSpace ℝ ι) : Prop :=
  IsProbabilityMeasure μ ∧
    MemLp ξ 2 μ ∧
    (∫ ω, ξ ω ∂μ = 0) ∧
    ProbabilityTheory.covarianceOperator (μ.map ξ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)

/-- Unfolding characterization of `IsIsotropicUnitNoise`. -/
theorem isIsotropicUnitNoise_def {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (μ : Measure Ω) (ξ : Ω → EuclideanSpace ℝ ι) :
    IsIsotropicUnitNoise μ ξ ↔
      IsProbabilityMeasure μ ∧
        MemLp ξ 2 μ ∧
        (∫ ω, ξ ω ∂μ = 0) ∧
        ProbabilityTheory.covarianceOperator (μ.map ξ) =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) :=
  Iff.rfl

namespace IsIsotropicUnitNoise

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
  {μ : Measure Ω} {ξ : Ω → EuclideanSpace ℝ ι}

theorem isProbabilityMeasure (h : IsIsotropicUnitNoise μ ξ) : IsProbabilityMeasure μ :=
  h.1

theorem memLp (h : IsIsotropicUnitNoise μ ξ) : MemLp ξ 2 μ :=
  h.2.1

theorem aemeasurable (h : IsIsotropicUnitNoise μ ξ) : AEMeasurable ξ μ :=
  h.memLp.aestronglyMeasurable.aemeasurable

theorem integrable (h : IsIsotropicUnitNoise μ ξ) : Integrable ξ μ := by
  have := h.isProbabilityMeasure
  exact h.memLp.integrable (by simp)

theorem integral_eq_zero (h : IsIsotropicUnitNoise μ ξ) : ∫ ω, ξ ω ∂μ = 0 :=
  h.2.2.1

theorem covarianceOperator_eq (h : IsIsotropicUnitNoise μ ξ) :
    ProbabilityTheory.covarianceOperator (μ.map ξ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) :=
  h.2.2.2

private theorem memLp_id_map (h : IsIsotropicUnitNoise μ ξ) : MemLp id 2 (μ.map ξ) :=
  (memLp_map_measure_iff aestronglyMeasurable_id h.aemeasurable).2 h.memLp

private theorem integral_id_map (h : IsIsotropicUnitNoise μ ξ) :
    ∫ z, id z ∂(μ.map ξ) = 0 := by
  rw [integral_map h.aemeasurable aestronglyMeasurable_id]
  exact h.integral_eq_zero

/-- The covariance bilinear form of an isotropic unit noise vector equals the inner product. -/
theorem covarianceBilin_eq (h : IsIsotropicUnitNoise μ ξ) :
    ProbabilityTheory.covarianceBilin (μ.map ξ) = innerSL ℝ := by
  have := h.isProbabilityMeasure
  have := (Measure.isProbabilityMeasure_map_iff h.aemeasurable).2 h.isProbabilityMeasure
  have hmem := h.memLp_id_map
  ext x y
  rw [covarianceBilin_apply hmem, h.integral_id_map]
  simp only [sub_zero, innerSL_apply_apply ℝ]
  rw [← covarianceOperator_inner hmem, h.covarianceOperator_eq]
  rfl

/-- Uncentered inner product second moment `∫ ω, ⟪x, ξ ω⟫ * ⟪y, ξ ω⟫ ∂μ = ⟪x, y⟫`. -/
theorem integral_inner_mul_inner (h : IsIsotropicUnitNoise μ ξ) (x y : EuclideanSpace ℝ ι) :
    ∫ ω, ⟪x, ξ ω⟫_ℝ * ⟪y, ξ ω⟫_ℝ ∂μ = ⟪x, y⟫_ℝ := by
  have := h.isProbabilityMeasure
  have := (Measure.isProbabilityMeasure_map_iff h.aemeasurable).2 h.isProbabilityMeasure
  have hmem := h.memLp_id_map
  have hcov : ⟪ProbabilityTheory.covarianceOperator (μ.map ξ) x, y⟫_ℝ = ⟪x, y⟫_ℝ := by
    rw [h.covarianceOperator_eq]; rfl
  rw [covarianceOperator_inner hmem] at hcov
  rw [integral_map h.aemeasurable] at hcov
  · exact hcov
  · exact ((continuous_const.inner continuous_id).mul
      (continuous_const.inner continuous_id)).aestronglyMeasurable

/-- Second-moment norm identity `∫ ω, ‖ξ ω‖^2 ∂μ = card ι`. -/
theorem integral_norm_sq (h : IsIsotropicUnitNoise μ ξ) :
    ∫ ω, ‖ξ ω‖ ^ 2 ∂μ = Fintype.card ι := by
  have hint : ∀ i : ι, Integrable (fun ω ↦ ⟪EuclideanSpace.basisFun ι ℝ i, ξ ω⟫_ℝ ^ 2) μ := by
    intro i
    have hi : MemLp (fun ω ↦ ⟪EuclideanSpace.basisFun ι ℝ i, ξ ω⟫_ℝ) 2 μ :=
      (innerSL ℝ (EuclideanSpace.basisFun ι ℝ i)).comp_memLp' h.memLp
    simpa [pow_two] using hi.integrable_sq
  have hsum : ∀ ω : Ω, ‖ξ ω‖ ^ 2 = ∑ i : ι, ⟪EuclideanSpace.basisFun ι ℝ i, ξ ω⟫_ℝ ^ 2 := by
    intro ω
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [EuclideanSpace.basisFun_inner, Real.norm_eq_abs, sq_abs]
  simp_rw [hsum]
  rw [MeasureTheory.integral_finsetSum _ (fun i _ ↦ hint i)]
  have hterm : ∀ i : ι,
      (∫ ω, ⟪EuclideanSpace.basisFun ι ℝ i, ξ ω⟫_ℝ ^ 2 ∂μ) = 1 := by
    intro i
    have h1 := h.integral_inner_mul_inner (EuclideanSpace.basisFun ι ℝ i)
      (EuclideanSpace.basisFun ι ℝ i)
    simp only [← pow_two] at h1
    rw [h1, real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun ι ℝ).orthonormal.1 i, one_pow]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  simp

end IsIsotropicUnitNoise

/-- The standard multivariate Gaussian on `EuclideanSpace ℝ ι` is an isotropic unit noise. -/
theorem isIsotropicUnitNoise_stdGaussian (ι : Type*) [Fintype ι] :
    IsIsotropicUnitNoise (stdGaussian (EuclideanSpace ℝ ι)) id := by
  have hmem : MemLp id 2 (stdGaussian (EuclideanSpace ℝ ι)) :=
    IsGaussian.memLp_id _ 2 (by simp)
  refine ⟨inferInstance, hmem, integral_id_stdGaussian, ?_⟩
  rw [Measure.map_id]
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  have hbilin := covarianceBilin_stdGaussian (E := EuclideanSpace ℝ ι)
  have h1 : ProbabilityTheory.covarianceBilin (stdGaussian (EuclideanSpace ℝ ι)) x y =
      ⟪x, y⟫_ℝ := by
    rw [hbilin]; rfl
  have h0 : ∫ z : EuclideanSpace ℝ ι, id z ∂(stdGaussian (EuclideanSpace ℝ ι)) = 0 :=
    integral_id_stdGaussian
  rw [covarianceBilin_apply hmem, h0] at h1
  simp only [sub_zero] at h1
  rw [covarianceOperator_inner hmem]
  simpa [ContinuousLinearMap.id_apply] using h1

/-- Existence of a canonical isotropic unit noise vector on finite-dimensional phase space. -/
theorem exists_isotropicUnitNoise (ι : Type*) [Fintype ι] :
    ∃ (μ : Measure (EuclideanSpace ℝ ι)), IsIsotropicUnitNoise μ id :=
  ⟨stdGaussian (EuclideanSpace ℝ ι), isIsotropicUnitNoise_stdGaussian ι⟩

/-- A finite family of mutually independent isotropic unit noise vectors. -/
def IsIndependentNoiseFamily {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (μ : Measure Ω) {m : ℕ} (ξ : Fin m → Ω → EuclideanSpace ℝ ι) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ j, IsIsotropicUnitNoise μ (ξ j)) ∧ iIndepFun ξ μ

/-- Unfolding characterization of `IsIndependentNoiseFamily`. -/
theorem isIndependentNoiseFamily_def {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (μ : Measure Ω) {m : ℕ} (ξ : Fin m → Ω → EuclideanSpace ℝ ι) :
    IsIndependentNoiseFamily μ ξ ↔
      IsProbabilityMeasure μ ∧ (∀ j, IsIsotropicUnitNoise μ (ξ j)) ∧ iIndepFun ξ μ :=
  Iff.rfl

namespace IsIndependentNoiseFamily

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
  {μ : Measure Ω} {m : ℕ} {ξ : Fin m → Ω → EuclideanSpace ℝ ι}

theorem isProbabilityMeasure (h : IsIndependentNoiseFamily μ ξ) : IsProbabilityMeasure μ :=
  h.1

theorem isIsotropicUnitNoise (h : IsIndependentNoiseFamily μ ξ) (j : Fin m) :
    IsIsotropicUnitNoise μ (ξ j) :=
  h.2.1 j

theorem iIndepFun (h : IsIndependentNoiseFamily μ ξ) : iIndepFun ξ μ :=
  h.2.2

end IsIndependentNoiseFamily

/-- Cross-correlation of linear images of an independent noise family vanishes off-diagonal. -/
theorem IsIndependentNoiseFamily.integral_inner_linear_ne {Ω : Type*} [MeasurableSpace Ω]
    {ι : Type*} [Fintype ι] {μ : Measure Ω} {m : ℕ} {ξ : Fin m → Ω → EuclideanSpace ℝ ι}
    (h : IsIndependentNoiseFamily μ ξ) {j k : Fin m} (hjk : j ≠ k)
    (A B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    ∫ ω, ⟪A (ξ j ω), B (ξ k ω)⟫_ℝ ∂μ = 0 := by
  have := h.1
  have hind : IndepFun (fun ω ↦ A (ξ j ω)) (fun ω ↦ B (ξ k ω)) μ :=
    (h.2.2.indepFun hjk).comp A.continuous.measurable B.continuous.measurable
  have hj := h.2.1 j
  have hk := h.2.1 k
  have hint_j : Integrable (fun ω ↦ A (ξ j ω)) μ := A.integrable_comp hj.integrable
  have hint_k : Integrable (fun ω ↦ B (ξ k ω)) μ := B.integrable_comp hk.integrable
  have hbilin := hind.integral_bilin hint_j hint_k (innerSL ℝ)
  have h0_j : ∫ ω, A (ξ j ω) ∂μ = 0 := by
    rw [A.integral_comp_comm hj.integrable, hj.integral_eq_zero, map_zero]
  simpa [innerSL_apply_apply ℝ, h0_j] using hbilin

/-- Product of `m` standard Gaussians yields an independent isotropic unit noise family. -/
theorem isIndependentNoiseFamily_pi_stdGaussian (ι : Type*) [Fintype ι] (m : ℕ) :
    IsIndependentNoiseFamily (Measure.pi (fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ ι)))
      (fun j (ω : Fin m → EuclideanSpace ℝ ι) ↦ ω j) := by
  refine ⟨inferInstance, fun j ↦ ?_, iIndepFun_pi (fun _ ↦ aemeasurable_id)⟩
  have hmp := measurePreserving_eval (fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ ι)) j
  have hmeas : Measurable (fun ω : Fin m → EuclideanSpace ℝ ι ↦ ω j) := measurable_pi_apply j
  have hstd := isIsotropicUnitNoise_stdGaussian ι
  let μp : Measure (Fin m → EuclideanSpace ℝ ι) :=
    Measure.pi (fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ ι))
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · exact (memLp_map_measure_iff aestronglyMeasurable_id (hmeas.aemeasurable (μ := μp))).mp
      (by simpa [μp, hmp.map_eq] using hstd.memLp)
  · have heq : ∫ y, y ∂(μp.map fun ω ↦ ω j) = ∫ ω, ω j ∂μp :=
      integral_map (μ := μp) hmeas.aemeasurable aestronglyMeasurable_id
    rw [hmp.map_eq, integral_id_stdGaussian] at heq
    exact heq.symm
  · rw [hmp.map_eq]
    simpa [Measure.map_id] using hstd.covarianceOperator_eq

/-- Existence of an independent family of `m` isotropic unit noise vectors. -/
theorem exists_independentNoiseFamily (ι : Type*) [Fintype ι] (m : ℕ) :
    ∃ (μ : Measure (Fin m → EuclideanSpace ℝ ι)),
      IsIndependentNoiseFamily μ (fun j ω ↦ ω j) :=
  ⟨Measure.pi (fun _ ↦ stdGaussian (EuclideanSpace ℝ ι)),
    isIndependentNoiseFamily_pi_stdGaussian ι m⟩

end IsotropicUnitNoise

section LyapunovError

/-- Squared Lyapunov error `Matrix.trace (Aᵀ * A)`. -/
@[expose] def lyapunovErrorSq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : ℝ :=
  Matrix.trace (Aᵀ * A)

theorem lyapunovErrorSq_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    lyapunovErrorSq A = Matrix.trace (Aᵀ * A) :=
  rfl

@[simp]
theorem lyapunovErrorSq_zero {ι : Type*} [Fintype ι] :
    lyapunovErrorSq (0 : Matrix ι ι ℝ) = 0 := by
  simp [lyapunovErrorSq]

@[simp]
theorem lyapunovErrorSq_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    lyapunovErrorSq (1 : Matrix ι ι ℝ) = Fintype.card ι := by
  simp [lyapunovErrorSq]

theorem lyapunovErrorSq_eq_sum_sq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    lyapunovErrorSq A = ∑ i : ι, ∑ j : ι, A i j ^ 2 := by
  simp only [lyapunovErrorSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem lyapunovErrorSq_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    0 ≤ lyapunovErrorSq A := by
  rw [lyapunovErrorSq_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem lyapunovErrorSq_eq_trace_mul_transpose {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    lyapunovErrorSq A = Matrix.trace (A * Aᵀ) := by
  rw [lyapunovErrorSq, Matrix.trace_mul_comm]

@[simp]
theorem lyapunovErrorSq_transpose {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    lyapunovErrorSq Aᵀ = lyapunovErrorSq A := by
  rw [lyapunovErrorSq, Matrix.transpose_transpose, ← lyapunovErrorSq_eq_trace_mul_transpose]

/-- Squared Lyapunov error equals the squared Frobenius seminorm of `Matrix.toEuclideanLin A`. -/
theorem lyapunovErrorSq_eq_sq_frobenius {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    lyapunovErrorSq A =
      (TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)
        (Matrix.toEuclideanLin A)) ^ 2 := by
  rw [TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply (EuclideanSpace.basisFun ι ℝ)]
  rw [lyapunovErrorSq_eq_sum_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [EuclideanSpace.basisFun_apply, Matrix.toEuclideanLin, Real.norm_eq_abs, sq_abs]

/-- Basis independence: `∑ j, ‖A (b j)‖^2 = lyapunovErrorSq A` for any orthonormal basis `b`
of `EuclideanSpace ℝ ι`. -/
theorem lyapunovErrorSq_eq_sum_orthonormalBasis {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (A : Matrix ι ι ℝ) (b : OrthonormalBasis κ ℝ (EuclideanSpace ℝ ι)) :
    ∑ j : κ, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (b j)‖ ^ 2 = lyapunovErrorSq A := by
  rw [lyapunovErrorSq_eq_sq_frobenius]
  exact (TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b (Matrix.toEuclideanLin A)).symm

/-- Variance formula: `∫ ω, ‖A (ξ ω)‖^2 ∂μ = lyapunovErrorSq A` for isotropic unit noise `ξ`. -/
theorem integral_norm_sq_toEuclideanCLM_eq_lyapunovErrorSq {Ω : Type*} [MeasurableSpace Ω]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure Ω} {ξ : Ω → EuclideanSpace ℝ ι}
    (hξ : IsIsotropicUnitNoise μ ξ) (A : Matrix ι ι ℝ) :
    ∫ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (ξ ω)‖ ^ 2 ∂μ = lyapunovErrorSq A := by
  let r : ι → EuclideanSpace ℝ ι := fun i ↦ WithLp.toLp 2 (A i)
  have hsum : ∀ ω : Ω, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (ξ ω)‖ ^ 2 =
      ∑ i : ι, ⟪r i, ξ ω⟫_ℝ ^ 2 := by
    intro ω
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : ⟪r i, ξ ω⟫_ℝ = Matrix.toEuclideanCLM (𝕜 := ℝ) A (ξ ω) i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanCLM_apply_apply]
      simp [r, dotProduct, mul_comm]
    rw [hinner, Real.norm_eq_abs, sq_abs]
  have hint : ∀ i : ι, Integrable (fun ω ↦ ⟪r i, ξ ω⟫_ℝ ^ 2) μ := by
    intro i
    have hi : MemLp (fun ω ↦ ⟪r i, ξ ω⟫_ℝ) 2 μ :=
      (innerSL ℝ (r i)).comp_memLp' hξ.memLp
    simpa [pow_two] using hi.integrable_sq
  simp_rw [hsum]
  rw [MeasureTheory.integral_finsetSum _ (fun i _ ↦ hint i), lyapunovErrorSq_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := hξ.integral_inner_mul_inner (r i) (r i)
  simp only [← pow_two] at hi
  rw [hi, EuclideanSpace.inner_eq_star_dotProduct]
  simp [r, dotProduct, pow_two]

/-- Covariance operator formula: `covarianceOperator (μ.map (A ∘ ξ)) = A * Aᵀ` for isotropic
unit noise `ξ`. -/
theorem covarianceOperator_map_toEuclideanCLM {Ω : Type*} [MeasurableSpace Ω]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure Ω} {ξ : Ω → EuclideanSpace ℝ ι}
    (hξ : IsIsotropicUnitNoise μ ξ) (A : Matrix ι ι ℝ) :
    ProbabilityTheory.covarianceOperator
        (μ.map (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A (ξ ω))) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (A * Aᵀ) := by
  have := hξ.isProbabilityMeasure
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hmeas : AEMeasurable (fun ω ↦ L (ξ ω)) μ :=
    L.continuous.measurable.comp_aemeasurable hξ.aemeasurable
  have hmem_map : MemLp id 2 (μ.map (fun ω ↦ L (ξ ω))) := by
    refine (memLp_map_measure_iff aestronglyMeasurable_id hmeas).2 ?_
    exact L.comp_memLp' hξ.memLp
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [covarianceOperator_inner hmem_map, integral_map hmeas]
  swap
  · exact ((continuous_const.inner continuous_id).mul
      (continuous_const.inner continuous_id)).aestronglyMeasurable
  have hadj : ∀ z : EuclideanSpace ℝ ι, ⟪x, L z⟫_ℝ = ⟪L.adjoint x, z⟫_ℝ := fun z ↦
    (ContinuousLinearMap.adjoint_inner_left L z x).symm
  have hadj_y : ∀ z : EuclideanSpace ℝ ι, ⟪y, L z⟫_ℝ = ⟪L.adjoint y, z⟫_ℝ := fun z ↦
    (ContinuousLinearMap.adjoint_inner_left L z y).symm
  simp only [hadj, hadj_y]
  rw [hξ.integral_inner_mul_inner (L.adjoint x) (L.adjoint y), real_inner_comm,
    ← hadj_y (L.adjoint x)]
  have hcomp : L (L.adjoint x) = Matrix.toEuclideanCLM (𝕜 := ℝ) (A * Aᵀ) x := by
    simp only [L, Matrix.adjoint_toEuclideanCLM]
    ext i
    simp only [Matrix.toEuclideanCLM_apply_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hsym : ⟪y, L (L.adjoint x)⟫_ℝ = ⟪L (L.adjoint x), y⟫_ℝ := real_inner_comm _ _
  rw [hsym, hcomp]

/-- Symplectic matrices preserve squared Lyapunov error under inversion
(`Tr((A⁻¹)ᵀ A⁻¹) = Tr(Aᵀ A)`). -/
theorem symplectic_inv_lyapunovErrorSq {l : Type*} [Fintype l] [DecidableEq l]
    {A : Matrix (l ⊕ l) (l ⊕ l) ℝ} (hA : A ∈ Matrix.symplecticGroup l ℝ) :
    lyapunovErrorSq A⁻¹ = lyapunovErrorSq A := by
  rw [lyapunovErrorSq_def, SymplecticGroup.inv_eq_symplectic_inv A hA]
  have hJ : (-Matrix.J l ℝ)ᵀ * (-Matrix.J l ℝ) = 1 := by
    rw [Matrix.transpose_neg, Matrix.J_transpose, neg_neg]
    exact Matrix.J_mul_neg_J l ℝ
  calc
    Matrix.trace (((-Matrix.J l ℝ) * Aᵀ * Matrix.J l ℝ)ᵀ * ((-Matrix.J l ℝ) * Aᵀ * Matrix.J l ℝ))
        = Matrix.trace ((Matrix.J l ℝ)ᵀ * A * (-Matrix.J l ℝ)ᵀ *
            ((-Matrix.J l ℝ) * Aᵀ * Matrix.J l ℝ)) := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = Matrix.trace ((-Matrix.J l ℝ) * (A * (((-Matrix.J l ℝ)ᵀ * (-Matrix.J l ℝ)) * Aᵀ)) *
          Matrix.J l ℝ) := by
          rw [Matrix.J_transpose]
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((-Matrix.J l ℝ) * (A * Aᵀ) * Matrix.J l ℝ) := by
          rw [hJ, Matrix.one_mul]
    _ = Matrix.trace (Matrix.J l ℝ * (-Matrix.J l ℝ) * (A * Aᵀ)) := by
          simpa [Matrix.mul_assoc] using
            Matrix.trace_mul_cycle (-Matrix.J l ℝ) (A * Aᵀ) (Matrix.J l ℝ)
    _ = lyapunovErrorSq A := by
          rw [Matrix.J_mul_neg_J l ℝ, Matrix.one_mul, ← lyapunovErrorSq_eq_trace_mul_transpose]

/-- Lower bound `2d ≤ E_{L,n}^2` for any `A ∈ Sp(d, ℝ)` via Cauchy–Schwarz on `Tr(A⁻¹ A) = 2d`. -/
theorem two_mul_card_le_lyapunovErrorSq_of_mem_symplecticGroup {l : Type*} [Fintype l]
    [DecidableEq l] {A : Matrix (l ⊕ l) (l ⊕ l) ℝ} (hA : A ∈ Matrix.symplecticGroup l ℝ) :
    (2 * Fintype.card l : ℝ) ≤ lyapunovErrorSq A := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ((l ⊕ l) × (l ⊕ l)))
    (fun p ↦ A⁻¹ p.1 p.2) (fun p ↦ A p.2 p.1)
  have hlhs : ∑ p : (l ⊕ l) × (l ⊕ l), A⁻¹ p.1 p.2 * A p.2 p.1 =
      (2 * Fintype.card l : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hmul : ∑ x : l ⊕ l, ∑ y : l ⊕ l, A⁻¹ x y * A y x = Matrix.trace (A⁻¹ * A) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    have hdet : IsUnit A.det := SymplecticGroup.symplectic_det hA
    rw [hmul, Matrix.nonsing_inv_mul A hdet, Matrix.trace_one, Fintype.card_sum]
    push_cast; ring
  have hnorm1 : ∑ p : (l ⊕ l) × (l ⊕ l), A⁻¹ p.1 p.2 ^ 2 = lyapunovErrorSq A⁻¹ := by
    rw [Fintype.sum_prod_type, lyapunovErrorSq_eq_sum_sq]
  have hnorm2 : ∑ p : (l ⊕ l) × (l ⊕ l), A p.2 p.1 ^ 2 = lyapunovErrorSq A := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, lyapunovErrorSq_eq_sum_sq]
  rw [hlhs, hnorm1, hnorm2, symplectic_inv_lyapunovErrorSq hA, ← pow_two] at hcs
  have hnonneg : 0 ≤ (2 * Fintype.card l : ℝ) := by positivity
  nlinarith [lyapunovErrorSq_nonneg A]

/-- Operator norm squared is bounded above by squared Lyapunov error (`‖A‖^2 ≤ Tr(Aᵀ A)`). -/
theorem opNorm_sq_le_lyapunovErrorSq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2 ≤ lyapunovErrorSq A := by
  have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ Real.sqrt (lyapunovErrorSq A) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    rw [← Real.sqrt_sq (norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) A x)),
      ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul (lyapunovErrorSq_nonneg A)]
    refine Real.sqrt_le_sqrt ?_
    rw [EuclideanSpace.norm_sq_eq, lyapunovErrorSq_eq_sum_sq]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.toEuclideanCLM_apply_apply]
    calc
      ∑ i : ι, (∑ j : ι, A i j * x j) ^ 2
          ≤ ∑ i : ι, (∑ j : ι, A i j ^ 2) * (∑ j : ι, x j ^ 2) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x j)
      _ = (∑ i : ι, ∑ j : ι, A i j ^ 2) * ‖x‖ ^ 2 := by
            rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
            simp [Real.norm_eq_abs, sq_abs]
  calc
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2
        ≤ Real.sqrt (lyapunovErrorSq A) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) A),
            Real.sqrt_nonneg (lyapunovErrorSq A)]) hle
    _ = lyapunovErrorSq A := Real.sq_sqrt (lyapunovErrorSq_nonneg A)

/-- Squared Lyapunov error is bounded by `card ι * ‖A‖^2`. -/
theorem lyapunovErrorSq_le_card_mul_opNorm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    lyapunovErrorSq A ≤ Fintype.card ι * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2 := by
  rw [← lyapunovErrorSq_eq_sum_orthonormalBasis A (EuclideanSpace.basisFun ι ℝ)]
  calc
    ∑ j : ι, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (EuclideanSpace.basisFun ι ℝ j)‖ ^ 2
        ≤ ∑ _j : ι, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (EuclideanSpace.basisFun ι ℝ j)‖ ≤
              ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by
            simpa [(EuclideanSpace.basisFun ι ℝ).orthonormal.1 j] using
              (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm (EuclideanSpace.basisFun ι ℝ j)
          exact sq_le_sq' (by linarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) A
            (EuclideanSpace.basisFun ι ℝ j)), norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) A)]) hle
    _ = Fintype.card ι * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]

end LyapunovError

section TangentCocycle

/-- Tangent map cocycle product `L_n(x) = DM(M^{n-1}(x)) ∘ ... ∘ DM(x)`. -/
@[expose] def cocycleProduct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E → E) (DM : E → (E →L[ℝ] E)) (x : E) : ℕ → (E →L[ℝ] E)
  | 0 => ContinuousLinearMap.id ℝ E
  | n + 1 => DM (M^[n] x) ∘L cocycleProduct M DM x n

@[simp]
theorem cocycleProduct_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E → E) (DM : E → (E →L[ℝ] E)) (x : E) :
    cocycleProduct M DM x 0 = ContinuousLinearMap.id ℝ E := rfl

@[simp]
theorem cocycleProduct_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E → E) (DM : E → (E →L[ℝ] E)) (x : E) (n : ℕ) :
    cocycleProduct M DM x (n + 1) = DM (M^[n] x) ∘L cocycleProduct M DM x n := rfl

/-- Matrix-valued tangent cocycle product `L_n(x) = DM(M^{n-1}(x)) * ... * DM(x)`. -/
@[expose] def matrixCocycle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (DM : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | n + 1 => DM (M^[n] x) * matrixCocycle M DM x n

@[simp]
theorem matrixCocycle_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (DM : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    matrixCocycle M DM x 0 = 1 := rfl

@[simp]
theorem matrixCocycle_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (DM : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (n : ℕ) :
    matrixCocycle M DM x (n + 1) = DM (M^[n] x) * matrixCocycle M DM x n := rfl

/-- Converting `matrixCocycle` via `toEuclideanCLM` equals `cocycleProduct`. -/
theorem toEuclideanCLM_matrixCocycle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (DM : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (n : ℕ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixCocycle M DM x n) =
      cocycleProduct M (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (DM y)) x n := by
  induction n with
  | zero =>
    ext1 v
    ext i
    simp
  | succ n ih =>
    rw [matrixCocycle_succ, cocycleProduct_succ, ← ih]
    ext1 v
    ext i
    simp only [ContinuousLinearMap.comp_apply, Matrix.toEuclideanCLM_apply_apply,
      Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- Symplectic closure of `matrixCocycle`: if every step matrix is symplectic, so is `L_n(x)`. -/
theorem matrixCocycle_mem_symplecticGroup {l : Type*} [Fintype l] [DecidableEq l]
    (M : EuclideanSpace ℝ (l ⊕ l) → EuclideanSpace ℝ (l ⊕ l))
    (DM : EuclideanSpace ℝ (l ⊕ l) → Matrix (l ⊕ l) (l ⊕ l) ℝ)
    (hsp : ∀ y, DM y ∈ Matrix.symplecticGroup l ℝ) (x : EuclideanSpace ℝ (l ⊕ l)) (n : ℕ) :
    matrixCocycle M DM x n ∈ Matrix.symplecticGroup l ℝ := by
  induction n with
  | zero => exact (Matrix.symplecticGroup l ℝ).one_mem
  | succ n ih => exact (Matrix.symplecticGroup l ℝ).mul_mem (hsp _) ih

/-- Chain rule for iterates: `DM^n(x) = cocycleProduct M DM x n`. -/
theorem hasFDerivAt_iterate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → E} {DM : E → (E →L[ℝ] E)} (hM : ∀ y, HasFDerivAt M (DM y) y)
    (x : E) (n : ℕ) :
    HasFDerivAt (fun y ↦ M^[n] y) (cocycleProduct M DM x n) x := by
  induction n with
  | zero => exact hasFDerivAt_id x
  | succ n ih =>
    have hcomp : (fun y ↦ M^[n + 1] y) = fun y ↦ M (M^[n] y) := by
      funext y; exact Function.iterate_succ_apply' M n y
    rw [hcomp, cocycleProduct_succ]
    exact (hM (M^[n] x)).comp x ih

/-- First-order `ε → 0` directional derivative limit
`lim (M^n(x + ε v) - M^n(x)) / ε = L_n(x) v`. -/
theorem tendsto_forwardInitialNoisy_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → E} {DM : E → (E →L[ℝ] E)} (hM : ∀ y, HasFDerivAt M (DM y) y)
    (x v : E) (n : ℕ) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ • (M^[n] (x + ε • v) - M^[n] x)) (𝓝[≠] 0)
      (𝓝 (cocycleProduct M DM x n v)) := by
  have hd : HasDerivAt (fun ε : ℝ ↦ M^[n] (x + ε • v)) (cocycleProduct M DM x n v) 0 := by
    have hline : HasDerivAt (fun ε : ℝ ↦ x + ε • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hf : HasFDerivAt (fun y ↦ M^[n] y) (cocycleProduct M DM x n) (x + (0 : ℝ) • v) := by
      simpa [zero_smul, add_zero] using hasFDerivAt_iterate hM x n
    exact hf.comp_hasDerivAt 0 hline
  have hsl := hd.tendsto_slope_zero
  simpa [slope_def_module, zero_smul, add_zero] using hsl

end TangentCocycle

end

end Papers.arxiv_2101_04589
