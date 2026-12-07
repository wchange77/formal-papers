module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nacira Agram, Bernt Øksendal, Frank Proske,
   Olena Tymoshenko, "A Kalman filter for linear systems driven by time-space Brownian sheet",
   arXiv:2407.06386, https://arxiv.org/abs/2407.06386. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BrownianSheet
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Euclidean
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Moments.Covariance

/-!
# Two-Parameter Brownian Sheets on `ℝ≥0 × ℝ≥0` and Joint Filtering Noise Systems

This module formalizes the centered Gaussian two-parameter Brownian sheet on `ℝ≥0 × ℝ≥0` from
Section 2 of `arXiv:2407.06386` (`main.tex:199-214`):

1. **Covariance kernel and intrinsic predicate**: `twoParamSheetCov`, its positive
   semidefiniteness `isCovarianceKernel_twoParamSheetCov`, `IsTwoParamBrownianSheet`, basic `L²`
   and moment API, and the direct bridge `IsTwoParamBrownianSheet.isBrownianSheet_cube01` to the
   canonical unit-cube carrier `ProbabilityTheory.IsBrownianSheet 2`.
2. **Continuous measurable realization**: `twoParamSheetLaw`, continuous paths on `ℝ≥0 × ℝ≥0`
   vanishing everywhere along the axes `{t = 0}` and `{x = 0}` via multidimensional
   Kolmogorov–Chentsov continuity (`exists_measurable_locallyHolder_modification_pi_real`).
3. **Joint filtering noise system**: `IsFilteringNoiseSystem` (independent Gaussian `Y₀` and
   independent two-parameter Brownian sheets `(B₁, B₂)`), joint Gaussianity
   `IsFilteringNoiseSystem.isGaussianProcess_joint`, and canonical product-space realization
   `exists_continuous_filteringNoiseSystem`.
-/

public section

noncomputable section

open Finset Filter Matrix MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2407_06386

/-! ### 1. Two-parameter Brownian sheet covariance kernel -/

section Covariance

/-- Covariance kernel `K((t, x), (t', x')) = min t t' * min x x'` of a one-dimensional
two-parameter Brownian sheet on `ℝ≥0 × ℝ≥0` (`main.tex:200`). -/
def twoParamSheetCov (z w : ℝ≥0 × ℝ≥0) : ℝ :=
  min (z.1 : ℝ) (w.1 : ℝ) * min (z.2 : ℝ) (w.2 : ℝ)

/-- Definitional unfolding of `twoParamSheetCov`. -/
theorem twoParamSheetCov_def (z w : ℝ≥0 × ℝ≥0) :
    twoParamSheetCov z w = min (z.1 : ℝ) (w.1 : ℝ) * min (z.2 : ℝ) (w.2 : ℝ) := by rfl

/-- Symmetry of `twoParamSheetCov`. -/
theorem twoParamSheetCov_symm (z w : ℝ≥0 × ℝ≥0) :
    twoParamSheetCov z w = twoParamSheetCov w z := by
  simp only [twoParamSheetCov_def, min_comm]

/-- Diagonal variance `twoParamSheetCov (t, x) (t, x) = t * x`. -/
@[simp]
theorem twoParamSheetCov_diag (z : ℝ≥0 × ℝ≥0) :
    twoParamSheetCov z z = (z.1 : ℝ) * (z.2 : ℝ) := by
  simp [twoParamSheetCov_def]

/-- Nonnegativity of `twoParamSheetCov`. -/
theorem twoParamSheetCov_nonneg (z w : ℝ≥0 × ℝ≥0) : 0 ≤ twoParamSheetCov z w := by
  rw [twoParamSheetCov_def]
  exact mul_nonneg (le_min z.1.2 w.1.2) (le_min z.2.2 w.2.2)

/-- Vanishing on the left boundary `{t = 0}` or `{x = 0}`. -/
theorem twoParamSheetCov_zero_left {z w : ℝ≥0 × ℝ≥0} (hz : z.1 = 0 ∨ z.2 = 0) :
    twoParamSheetCov z w = 0 := by
  rw [twoParamSheetCov_def]
  rcases hz with h1 | h2
  · simp [h1]
  · simp [h2]

/-- Vanishing on the right boundary `{t' = 0}` or `{x' = 0}`. -/
theorem twoParamSheetCov_zero_right {z w : ℝ≥0 × ℝ≥0} (hw : w.1 = 0 ∨ w.2 = 0) :
    twoParamSheetCov z w = 0 := by
  rw [twoParamSheetCov_symm]
  exact twoParamSheetCov_zero_left hw

private lemma isCovarianceKernel_mul_of {T : Type*} {K₁ K₂ : T → T → ℝ}
    (h₁ : IsCovarianceKernel K₁) (h₂ : IsCovarianceKernel K₂) :
    IsCovarianceKernel (fun s t ↦ K₁ s t * K₂ s t) := fun J ↦ by
  have heq : (Matrix.of fun i j : J ↦ K₁ i.1 j.1 * K₂ i.1 j.1) =
      (Matrix.of fun i j : J ↦ K₁ i.1 j.1) ⊙ (Matrix.of fun i j : J ↦ K₂ i.1 j.1) := by
    ext; simp
  exact heq ▸ (h₁ J).hadamard (h₂ J)

/-- Positive semidefiniteness of `twoParamSheetCov` on `ℝ≥0 × ℝ≥0`. -/
theorem isCovarianceKernel_twoParamSheetCov : IsCovarianceKernel twoParamSheetCov := by
  have h1 : IsCovarianceKernel (fun z w : ℝ≥0 × ℝ≥0 ↦ min (z.1 : ℝ) (w.1 : ℝ)) :=
    isCovarianceKernel_min.comp Prod.fst
  have h2 : IsCovarianceKernel (fun z w : ℝ≥0 × ℝ≥0 ↦ min (z.2 : ℝ) (w.2 : ℝ)) :=
    isCovarianceKernel_min.comp Prod.snd
  exact isCovarianceKernel_mul_of h1 h2

end Covariance

/-! ### 2. Intrinsic two-parameter Brownian sheet predicate and `IsBrownianSheet 2` bridge -/

section BrownianSheetPredicate

/-- A real-valued stochastic process `B : ℝ≥0 × ℝ≥0 → Ω → ℝ` is a two-parameter Brownian sheet
under `P` if it is a centered Gaussian process with covariance `twoParamSheetCov` (`main.tex:199`).
-/
def IsTwoParamBrownianSheet {Ω : Type*} [MeasurableSpace Ω]
    (B : ℝ≥0 × ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop :=
  IsGaussianProcess B P ∧ (∀ z, ∫ ω, B z ω ∂P = 0) ∧
    (∀ z w, cov[B z, B w; P] = twoParamSheetCov z w)

/-- Definitional unfolding of `IsTwoParamBrownianSheet`. -/
theorem isTwoParamBrownianSheet_def {Ω : Type*} [MeasurableSpace Ω]
    (B : ℝ≥0 × ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    IsTwoParamBrownianSheet B P =
      (IsGaussianProcess B P ∧ (∀ z, ∫ ω, B z ω ∂P = 0) ∧
        (∀ z w, cov[B z, B w; P] = twoParamSheetCov z w)) := by rfl

/-- Equivalence characterization of `IsTwoParamBrownianSheet`. -/
@[simp]
theorem isTwoParamBrownianSheet_iff {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 × ℝ≥0 → Ω → ℝ} {P : Measure Ω} :
    IsTwoParamBrownianSheet B P ↔
      IsGaussianProcess B P ∧ (∀ z, ∫ ω, B z ω ∂P = 0) ∧
        (∀ z w, cov[B z, B w; P] = twoParamSheetCov z w) := by exact Iff.rfl

namespace IsTwoParamBrownianSheet

variable {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 × ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- A two-parameter Brownian sheet is a Gaussian process. -/
theorem isGaussianProcess (hB : IsTwoParamBrownianSheet B P) : IsGaussianProcess B P :=
  (isTwoParamBrownianSheet_iff.mp hB).1

/-- Ambient measure of a two-parameter Brownian sheet is a probability measure. -/
theorem isProbabilityMeasure (hB : IsTwoParamBrownianSheet B P) : IsProbabilityMeasure P :=
  hB.isGaussianProcess.isProbabilityMeasure

/-- Every evaluation `B z` has expectation zero. -/
theorem integral_eval (hB : IsTwoParamBrownianSheet B P) (z : ℝ≥0 × ℝ≥0) :
    ∫ ω, B z ω ∂P = 0 := (isTwoParamBrownianSheet_iff.mp hB).2.1 z

/-- Covariance of `B z` and `B w` equals `twoParamSheetCov z w`. -/
theorem covariance_eval (hB : IsTwoParamBrownianSheet B P) (z w : ℝ≥0 × ℝ≥0) :
    cov[B z, B w; P] = twoParamSheetCov z w := (isTwoParamBrownianSheet_iff.mp hB).2.2 z w

/-- Second-moment inner product `∫ ω, B z ω * B w ω ∂P = twoParamSheetCov z w`. -/
theorem integral_mul_eval (hB : IsTwoParamBrownianSheet B P) (z w : ℝ≥0 × ℝ≥0) :
    ∫ ω, B z ω * B w ω ∂P = twoParamSheetCov z w := by
  have := hB.isProbabilityMeasure
  have hLz := (hB.isGaussianProcess.hasGaussianLaw_eval z).memLp_two
  have hLw := (hB.isGaussianProcess.hasGaussianLaw_eval w).memLp_two
  have hcov := covariance_eq_sub hLz hLw
  rw [hB.integral_eval z, hB.integral_eval w, mul_zero, sub_zero, hB.covariance_eval z w] at hcov
  exact hcov.symm

/-- Variance of `B (t, x)` equals `t * x`. -/
theorem variance_eval (hB : IsTwoParamBrownianSheet B P) (z : ℝ≥0 × ℝ≥0) :
    Var[B z; P] = (z.1 : ℝ) * (z.2 : ℝ) := by
  rw [← covariance_self (hB.isGaussianProcess.hasGaussianLaw_eval z).aemeasurable,
    hB.covariance_eval, twoParamSheetCov_diag]

/-- Every evaluation `B z` belongs to `L²(P)`. -/
theorem memLp_two (hB : IsTwoParamBrownianSheet B P) (z : ℝ≥0 × ℝ≥0) : MemLp (B z) 2 P :=
  (hB.isGaussianProcess.hasGaussianLaw_eval z).memLp_two

/-- Every evaluation `B z` is integrable. -/
theorem integrable (hB : IsTwoParamBrownianSheet B P) (z : ℝ≥0 × ℝ≥0) : Integrable (B z) P :=
  (hB.isGaussianProcess.hasGaussianLaw_eval z).integrable

/-- Every evaluation `B z` is `AEMeasurable` with respect to `P`. -/
theorem aemeasurable (hB : IsTwoParamBrownianSheet B P) (z : ℝ≥0 × ℝ≥0) :
    AEMeasurable (B z) P :=
  (hB.isGaussianProcess.hasGaussianLaw_eval z).aemeasurable

/-- `L²(P)` equivalence class of `B z`. -/
def toL2 (hB : IsTwoParamBrownianSheet B P) (z : ℝ≥0 × ℝ≥0) : Lp ℝ 2 P :=
  (hB.memLp_two z).toLp (B z)

/-- A.e. evaluation representative of `hB.toL2 z`. -/
theorem coeFn_toL2 (hB : IsTwoParamBrownianSheet B P) (z : ℝ≥0 × ℝ≥0) :
    ⇑(hB.toL2 z) =ᵐ[P] B z :=
  (hB.memLp_two z).coeFn_toLp

/-- `L²(P)` inner product identity for `hB.toL2`. -/
@[simp]
theorem inner_toL2 (hB : IsTwoParamBrownianSheet B P) (z w : ℝ≥0 × ℝ≥0) :
    ⟪hB.toL2 z, hB.toL2 w⟫_ℝ = twoParamSheetCov z w := by
  rw [L2.inner_def]
  have hae : (fun ω ↦ ⟪(hB.toL2 z) ω, (hB.toL2 w) ω⟫_ℝ) =ᵐ[P] fun ω ↦ B z ω * B w ω := by
    filter_upwards [hB.coeFn_toL2 z, hB.coeFn_toL2 w] with ω hz hw
    simp [hz, hw, RCLike.inner_apply, mul_comm]
  rw [integral_congr_ae hae, hB.integral_mul_eval z w]

/-- `L²(P)` squared norm of `hB.toL2 z`. -/
@[simp]
theorem norm_toL2_sq (hB : IsTwoParamBrownianSheet B P) (z : ℝ≥0 × ℝ≥0) :
    ‖hB.toL2 z‖ ^ 2 = (z.1 : ℝ) * (z.2 : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, hB.inner_toL2, twoParamSheetCov_diag]

/-- Almost-sure vanishing along the axes `{t = 0}` or `{x = 0}`. -/
theorem ae_eq_zero_of_coord_zero (hB : IsTwoParamBrownianSheet B P) {z : ℝ≥0 × ℝ≥0}
    (hz : z.1 = 0 ∨ z.2 = 0) : ∀ᵐ ω ∂P, B z ω = 0 := by
  have := hB.isProbabilityMeasure
  have hvar : Var[B z; P] = 0 := by
    rw [← covariance_self (hB.aemeasurable z), hB.covariance_eval]
    exact twoParamSheetCov_zero_left hz
  filter_upwards [ae_eq_integral_of_variance_eq_zero (hB.memLp_two z) hvar] with ω hω
  exact hω.trans (hB.integral_eval z)

private lemma covariance_congr_ae {X X' Y Y' : Ω → ℝ} (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') :
    cov[X, Y; P] = cov[X', Y'; P] := by
  simp only [covariance, integral_congr_ae hX, integral_congr_ae hY]
  refine integral_congr_ae ?_
  filter_upwards [hX, hY] with ω hx hy
  rw [hx, hy]

/-- Congruent modification preserves `IsTwoParamBrownianSheet`. -/
theorem congr {B' : ℝ≥0 × ℝ≥0 → Ω → ℝ} (hB : IsTwoParamBrownianSheet B P)
    (h : ∀ z, B z =ᵐ[P] B' z) : IsTwoParamBrownianSheet B' P := by
  rw [isTwoParamBrownianSheet_iff]
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨fun J ↦ (hB.isGaussianProcess.hasGaussianLaw J).congr
      ((eventually_all_finset J).mpr (fun z _ ↦ h z) |>.mono fun ω hω ↦
        funext fun z ↦ hω z.1 z.2)⟩
  · intro z
    rw [← integral_congr_ae (h z), hB.integral_eval z]
  · intro z w
    rw [← covariance_congr_ae (h z) (h w), hB.covariance_eval]

/-- Canonical embedding `Cube01 2 → ℝ≥0 × ℝ≥0`. -/
def fromCube01 (u : Cube01 2) : ℝ≥0 × ℝ≥0 :=
  (⟨(u 0 : ℝ), (u 0).2.1⟩, ⟨(u 1 : ℝ), (u 1).2.1⟩)

/-- Covariance agreement with `ProbabilityTheory.brownianSheetCov 2`. -/
theorem twoParamSheetCov_fromCube01 (u v : Cube01 2) :
    twoParamSheetCov (fromCube01 u) (fromCube01 v) = brownianSheetCov 2 u v := by
  rw [twoParamSheetCov_def, brownianSheetCov_def, Fin.prod_univ_two]
  rfl

/-- Restricting a two-parameter Brownian sheet to `Cube01 2` recovers the canonical PaperLib
carrier `ProbabilityTheory.IsBrownianSheet 2`. -/
theorem isBrownianSheet_cube01 (hB : IsTwoParamBrownianSheet B P) :
    IsBrownianSheet 2 (fun u ω ↦ B (fromCube01 u) ω) P := by
  rw [isBrownianSheet_iff]
  refine ⟨?_, fun u ↦ hB.integral_eval (fromCube01 u), fun u v ↦ ?_⟩
  · refine hB.isGaussianProcess.of_isGaussianProcess fun u ↦ ?_
    classical
    exact ⟨{fromCube01 u}, ContinuousLinearMap.proj (R := ℝ) ⟨fromCube01 u, by simp⟩,
      fun ω ↦ rfl⟩
  · rw [hB.covariance_eval, twoParamSheetCov_fromCube01]

end IsTwoParamBrownianSheet

end BrownianSheetPredicate

/-! ### 3. Continuous measurable realization via Kolmogorov–Chentsov on `ℝ²` -/

section Realization

/-- Canonical projective-limit probability measure on `(ℝ≥0 × ℝ≥0) → ℝ` with covariance
`twoParamSheetCov`. -/
def twoParamSheetLaw : Measure ((ℝ≥0 × ℝ≥0) → ℝ) :=
  gaussianProcessLaw 0 twoParamSheetCov isCovarianceKernel_twoParamSheetCov

instance instIsProbabilityMeasureTwoParamSheetLaw :
    IsProbabilityMeasure twoParamSheetLaw :=
  instIsProbabilityMeasureGaussianProcessLaw _ _ _

/-- Coordinate evaluation under `twoParamSheetLaw` is a two-parameter Brownian sheet. -/
theorem isTwoParamBrownianSheet_eval_twoParamSheetLaw :
    IsTwoParamBrownianSheet (fun z (ω : (ℝ≥0 × ℝ≥0) → ℝ) ↦ ω z) twoParamSheetLaw :=
  isTwoParamBrownianSheet_iff.mpr
    ⟨isGaussianProcess_eval_gaussianProcessLaw _ _ _,
     integral_eval_gaussianProcessLaw _ _ _,
     covariance_eval_gaussianProcessLaw _ _ _⟩

private lemma integral_pow_six_of_centered_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P) (hmean : ∫ ω, Z ω ∂P = 0) :
    ∫ ω, |Z ω| ^ (6 : ℝ) ∂P = stdGaussianAbsMoment 6 * Var[Z; P] ^ (3 : ℕ) := by
  have hlaw : HasLaw Z (gaussianReal 0 Var[Z; P].toNNReal) P := by
    refine ⟨hZ.aemeasurable, ?_⟩
    rw [hZ.map_eq_gaussianReal, hmean]
  have hcomp : ∫ ω, |Z ω| ^ (6 : ℝ) ∂P =
      ∫ z : ℝ, |z| ^ (6 : ℝ) ∂gaussianReal 0 Var[Z; P].toNNReal :=
    hlaw.integral_comp (f := fun z : ℝ ↦ |z| ^ (6 : ℝ)) (by fun_prop)
  rw [hcomp]
  set v : ℝ≥0 := Var[Z; P].toNNReal
  have hv_coe : (v : ℝ) = Var[Z; P] := Real.coe_toNNReal _ (variance_nonneg Z P)
  by_cases hv : v = 0
  · rw [hv, gaussianReal_zero_var, integral_dirac, abs_zero, Real.zero_rpow (by norm_num),
      ← hv_coe, hv, NNReal.coe_zero, zero_pow (by norm_num), mul_zero]
  · have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (fun z : ℝ ↦ √(v : ℝ) * z) := by
      rw [gaussianReal_map_const_mul]; congr 1
      · ring
      · ext; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
    rw [hmap, integral_map (by fun_prop) (by fun_prop)]
    have hpull : (fun x : ℝ ↦ |√(v : ℝ) * x| ^ (6 : ℝ)) =
        fun x : ℝ ↦ (v : ℝ) ^ (3 : ℕ) * |x| ^ (6 : ℝ) := funext fun x ↦ by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_rpow (Real.sqrt_nonneg _)
        (abs_nonneg x), Real.sqrt_eq_rpow, ← Real.rpow_mul (NNReal.coe_nonneg v),
        show (1 / 2 : ℝ) * 6 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hpull, integral_const_mul, ← stdGaussianAbsMoment_def, hv_coe, mul_comm]

private lemma sheet_diff_var_le {u v : Fin 2 → ℝ} {R : ℕ}
    (hu : ∀ i, u i ∈ Icc (-(R : ℝ)) (R : ℝ)) (hv : ∀ i, v i ∈ Icc (-(R : ℝ)) (R : ℝ)) :
    let u' : ℝ≥0 × ℝ≥0 := ((u 0).toNNReal, (u 1).toNNReal)
    let v' : ℝ≥0 × ℝ≥0 := ((v 0).toNNReal, (v 1).toNNReal)
    twoParamSheetCov u' u' + twoParamSheetCov v' v' - 2 * twoParamSheetCov u' v' ≤
      4 * (R : ℝ) * dist u v := by
  intro u' v'
  have hbound (x : Fin 2 → ℝ) (hx : ∀ i, x i ∈ Icc (-(R : ℝ)) (R : ℝ)) (i : Fin 2) :
      ((x i).toNNReal : ℝ) ≤ R := by
    rw [Real.coe_toNNReal']
    exact max_le (hx i).2 (Nat.cast_nonneg R)
  have hdiff (i : Fin 2) : |((u i).toNNReal : ℝ) - ((v i).toNNReal : ℝ)| ≤ dist u v := by
    have h1 : |max (u i) 0 - max (v i) 0| ≤ |u i - v i| := by
      rcases le_total (u i) 0 with hu0 | hu0 <;> rcases le_total (v i) 0 with hv0 | hv0
      · simp [max_eq_right hu0, max_eq_right hv0]
      · rw [max_eq_right hu0, max_eq_left hv0, zero_sub, abs_neg, abs_of_nonneg hv0]
        rw [abs_of_nonpos (by linarith)]
        linarith
      · rw [max_eq_left hu0, max_eq_right hv0, sub_zero, abs_of_nonneg hu0]
        rw [abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_left hu0, max_eq_left hv0]
    simp only [Real.coe_toNNReal']
    exact h1.trans ((Real.dist_eq (u i) (v i)) ▸ dist_le_pi_dist u v i)
  have hstep (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
      (haR : a ≤ R) (hbR : b ≤ R) (hac : |a - c| ≤ dist u v) (hbd : |b - d| ≤ dist u v) :
      a * b - min a c * min b d ≤ 2 * (R : ℝ) * dist u v := by
    have h1 : a - min a c ≤ dist u v := by
      rcases le_total a c with h | h
      · rw [min_eq_left h, sub_self]; exact dist_nonneg
      · rw [min_eq_right h]; exact (abs_of_nonneg (sub_nonneg.mpr h)) ▸ hac
    have h2 : b - min b d ≤ dist u v := by
      rcases le_total b d with h | h
      · rw [min_eq_left h, sub_self]; exact dist_nonneg
      · rw [min_eq_right h]; exact (abs_of_nonneg (sub_nonneg.mpr h)) ▸ hbd
    have hmin_ac : 0 ≤ min a c := le_min ha hc
    have hmin_ac_R : min a c ≤ R := (min_le_left a c).trans haR
    have hbmin : 0 ≤ b - min b d := sub_nonneg.mpr (min_le_left b d)
    have hdecomp : a * b - min a c * min b d = (a - min a c) * b + min a c * (b - min b d) := by
      ring
    rw [hdecomp]
    calc (a - min a c) * b + min a c * (b - min b d)
        ≤ dist u v * (R : ℝ) + (R : ℝ) * dist u v := by gcongr
      _ = 2 * (R : ℝ) * dist u v := by ring
  have hlhs := hstep (u'.1 : ℝ) (u'.2 : ℝ) (v'.1 : ℝ) (v'.2 : ℝ) u'.1.2 u'.2.2 v'.1.2 v'.2.2
    (hbound u hu 0) (hbound u hu 1) (hdiff 0) (hdiff 1)
  have hdiff' (i : Fin 2) : |((v i).toNNReal : ℝ) - ((u i).toNNReal : ℝ)| ≤ dist u v := by
    rw [abs_sub_comm]
    exact hdiff i
  have hrhs := hstep (v'.1 : ℝ) (v'.2 : ℝ) (u'.1 : ℝ) (u'.2 : ℝ) v'.1.2 v'.2.2 u'.1.2 u'.2.2
    (hbound v hv 0) (hbound v hv 1) (hdiff' 0) (hdiff' 1)
  simp only [twoParamSheetCov_diag, twoParamSheetCov_def] at hlhs hrhs ⊢
  rw [min_comm (v'.1 : ℝ) (u'.1 : ℝ), min_comm (v'.2 : ℝ) (u'.2 : ℝ)] at hrhs
  linarith

/-- Existence of a measurable, everywhere-continuous two-parameter Brownian sheet on
`ℝ≥0 × ℝ≥0` vanishing identically along the coordinate axes `{t = 0}` and `{x = 0}`. -/
theorem exists_continuous_twoParamBrownianSheet_on_law :
    ∃ W : ℝ≥0 × ℝ≥0 → ((ℝ≥0 × ℝ≥0) → ℝ) → ℝ,
      IsTwoParamBrownianSheet W twoParamSheetLaw ∧
      (∀ z, Measurable (W z)) ∧
      (∀ ω, Continuous (W · ω)) ∧
      (∀ ω x, W (0, x) ω = 0) ∧
      (∀ ω t, W (t, 0) ω = 0) := by
  classical
  let X : (Fin 2 → ℝ) → ((ℝ≥0 × ℝ≥0) → ℝ) → ℝ :=
    fun u ω ↦ ω ((u 0).toNNReal, (u 1).toNNReal)
  have hB := isTwoParamBrownianSheet_eval_twoParamSheetLaw
  have hX_ae (R : ℕ) (_ : 1 ≤ R) :
      ∃ M_R : ℝ≥0, IsAEKolmogorovProcess
        (fun u : Fin 2 → Icc (-(R : ℝ)) (R : ℝ) ↦ X (fun i ↦ (u i).1))
        twoParamSheetLaw 6 3 M_R := by
    let C_R : ℝ := stdGaussianAbsMoment 6 * (4 * (R : ℝ)) ^ 3
    refine ⟨C_R.toNNReal, fun u ↦ X (fun i ↦ (u i).1), ?_, fun _ ↦ EventuallyEq.rfl⟩
    refine IsKolmogorovProcess.mk_of_secondCountableTopology
      (fun u ↦ measurable_pi_apply _) (fun u v ↦ ?_) (by norm_num) (by norm_num)
    let u' : ℝ≥0 × ℝ≥0 := (((u 0).1).toNNReal, ((u 1).1).toNNReal)
    let v' : ℝ≥0 × ℝ≥0 := (((v 0).1).toNNReal, ((v 1).1).toNNReal)
    have hdiff_law : HasGaussianLaw (fun ω ↦ X (fun i ↦ (u i).1) ω - X (fun i ↦ (v i).1) ω)
        twoParamSheetLaw := by
      let L : (({u', v'} : Finset (ℝ≥0 × ℝ≥0)) → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) ⟨u', by simp⟩ -
          ContinuousLinearMap.proj (R := ℝ) ⟨v', by simp⟩
      have hG := (hB.isGaussianProcess.hasGaussianLaw {u', v'}).map_fun L
      simpa [L, X, u', v'] using hG
    have hdiff_mean : ∫ ω, (X (fun i ↦ (u i).1) ω - X (fun i ↦ (v i).1) ω) ∂twoParamSheetLaw =
        0 := by
      rw [integral_sub (hB.integrable u') (hB.integrable v'),
        hB.integral_eval u', hB.integral_eval v', sub_self]
    have hvar_eq : Var[fun ω ↦ X (fun i ↦ (u i).1) ω - X (fun i ↦ (v i).1) ω; twoParamSheetLaw] =
        twoParamSheetCov u' u' + twoParamSheetCov v' v' - 2 * twoParamSheetCov u' v' := by
      rw [← covariance_self hdiff_law.aemeasurable]
      change cov[fun ω ↦ ω u' - ω v', fun ω ↦ ω u' - ω v'; twoParamSheetLaw] = _
      have hsub_mem : MemLp (fun ω ↦ ω u' - ω v') 2 twoParamSheetLaw :=
        (hB.memLp_two u').sub (hB.memLp_two v')
      rw [covariance_fun_sub_left (hB.memLp_two u') (hB.memLp_two v') hsub_mem,
        covariance_fun_sub_right (hB.memLp_two u') (hB.memLp_two u') (hB.memLp_two v'),
        covariance_fun_sub_right (hB.memLp_two v') (hB.memLp_two u') (hB.memLp_two v'),
        hB.covariance_eval u' u', hB.covariance_eval u' v', hB.covariance_eval v' u',
        hB.covariance_eval v' v', twoParamSheetCov_symm v' u']
      ring
    have hvar_bd : Var[fun ω ↦ X (fun i ↦ (u i).1) ω - X (fun i ↦ (v i).1) ω; twoParamSheetLaw] ≤
        4 * (R : ℝ) * dist u v := by
      rw [hvar_eq]
      have hdist_eq : dist (fun i : Fin 2 ↦ (u i).1) (fun i : Fin 2 ↦ (v i).1) = dist u v :=
        le_antisymm ((dist_pi_le_iff dist_nonneg).mpr fun i ↦ dist_le_pi_dist u v i)
          ((dist_pi_le_iff dist_nonneg).mpr fun i ↦
            dist_le_pi_dist (fun j ↦ (u j).1) (fun j ↦ (v j).1) i)
      simpa [hdist_eq, u', v'] using sheet_diff_var_le (fun i ↦ (u i).2) (fun i ↦ (v i).2)
    have hint6 : Integrable (fun ω ↦ |X (fun i ↦ (u i).1) ω - X (fun i ↦ (v i).1) ω| ^ (6 : ℝ))
        twoParamSheetLaw := by
      have hmap : HasLaw (fun ω ↦ X (fun i ↦ (u i).1) ω - X (fun i ↦ (v i).1) ω)
          (gaussianReal 0 Var[fun ω ↦ X (fun i ↦ (u i).1) ω - X (fun i ↦ (v i).1) ω;
            twoParamSheetLaw].toNNReal) twoParamSheetLaw := by
        refine ⟨hdiff_law.aemeasurable, ?_⟩
        rw [hdiff_law.map_eq_gaussianReal, hdiff_mean]
      have hg := hmap.map_eq ▸ integrable_abs_rpow_gaussianReal (p := (6 : ℝ))
        Var[fun ω ↦ X (fun i ↦ (u i).1) ω - X (fun i ↦ (v i).1) ω; twoParamSheetLaw].toNNReal
        (by norm_num)
      exact (integrable_map_measure hg.aestronglyMeasurable hmap.aemeasurable).mp hg
    have hmom_bd :
        ∫ ω, |X (fun i ↦ (u i).1) ω - X (fun i ↦ (v i).1) ω| ^ (6 : ℝ) ∂twoParamSheetLaw ≤
          C_R * dist u v ^ (3 : ℝ) := by
      rw [integral_pow_six_of_centered_gaussian hdiff_law hdiff_mean]
      have hpow : Var[fun ω ↦ X (fun i ↦ (u i).1) ω - X (fun i ↦ (v i).1) ω; twoParamSheetLaw] ^ 3 ≤
          (4 * (R : ℝ) * dist u v) ^ 3 :=
        pow_le_pow_left₀ (variance_nonneg _ _) hvar_bd 3
      calc stdGaussianAbsMoment 6 *
              Var[fun ω ↦ X (fun i ↦ (u i).1) ω - X (fun i ↦ (v i).1) ω; twoParamSheetLaw] ^ 3
          ≤ stdGaussianAbsMoment 6 * (4 * (R : ℝ) * dist u v) ^ 3 :=
            mul_le_mul_of_nonneg_left hpow (stdGaussianAbsMoment_nonneg 6)
        _ = C_R * dist u v ^ (3 : ℝ) := by
            rw [Real.rpow_ofNat, mul_pow]; dsimp only [C_R]; ring
    have hlint := ofReal_integral_eq_lintegral_ofReal hint6 (.of_forall fun _ ↦ by positivity)
    calc ∫⁻ ω, edist (X (fun i ↦ (u i).1) ω) (X (fun i ↦ (v i).1) ω) ^ (6 : ℝ) ∂twoParamSheetLaw
        = ∫⁻ ω, ENNReal.ofReal (|X (fun i ↦ (u i).1) ω - X (fun i ↦ (v i).1) ω| ^ (6 : ℝ))
            ∂twoParamSheetLaw := lintegral_congr fun ω ↦ by
          rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
      _ = ENNReal.ofReal (∫ ω, |X (fun i ↦ (u i).1) ω - X (fun i ↦ (v i).1) ω| ^ (6 : ℝ)
            ∂twoParamSheetLaw) := hlint.symm
      _ ≤ ENNReal.ofReal (C_R * dist u v ^ (3 : ℝ)) := ENNReal.ofReal_le_ofReal hmom_bd
      _ = (C_R.toNNReal : ℝ≥0∞) * edist u v ^ (3 : ℝ) := by
          have hC_nn : 0 ≤ C_R :=
            mul_nonneg (stdGaussianAbsMoment_nonneg 6) (pow_nonneg (by positivity) 3)
          rw [ENNReal.ofReal_mul hC_nn, ← ENNReal.ofReal_coe_nnreal,
            Real.coe_toNNReal C_R hC_nn, ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num),
            ← edist_dist]
  obtain ⟨Y, hY_mod, hY_meas, hY_cont, _, _, _⟩ :=
    exists_measurable_locallyHolder_modification_pi_real (d := 2) (p := 6) (q := 3)
      (by norm_num) hX_ae
  let pt (z : ℝ≥0 × ℝ≥0) : Fin 2 → ℝ := ![(z.1 : ℝ), (z.2 : ℝ)]
  have hpt_cont : Continuous pt := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_subtype_val.comp continuous_fst
    · exact continuous_subtype_val.comp continuous_snd
  let Good : Set ((ℝ≥0 × ℝ≥0) → ℝ) :=
    ⋂ (q : ℚ), {ω | Y ![max (q : ℝ) 0, 0] ω = 0} ∩ {ω | Y ![0, max (q : ℝ) 0] ω = 0}
  have hGood_meas : MeasurableSet Good := by
    refine MeasurableSet.iInter fun q ↦ MeasurableSet.inter ?_ ?_
    · exact measurableSet_eq_fun (hY_meas _) measurable_const
    · exact measurableSet_eq_fun (hY_meas _) measurable_const
  have hGood_ae : ∀ᵐ ω ∂twoParamSheetLaw, ω ∈ Good := by
    simp only [Good, mem_iInter]
    refine ae_all_iff.mpr fun q ↦ ?_
    have hqmax : (max (q : ℝ) 0).toNNReal = (q : ℝ).toNNReal :=
      NNReal.coe_injective (by simp [Real.coe_toNNReal'])
    have hq1 : ∀ᵐ ω ∂twoParamSheetLaw, Y ![max (q : ℝ) 0, 0] ω = 0 := by
      filter_upwards [(hY_mod ![max (q : ℝ) 0, 0]).symm,
        hB.ae_eq_zero_of_coord_zero (z := ((q : ℝ).toNNReal, 0)) (Or.inr rfl)] with ω h1 h2
      rw [h1]
      simpa [X, hqmax] using h2
    have hq2 : ∀ᵐ ω ∂twoParamSheetLaw, Y ![0, max (q : ℝ) 0] ω = 0 := by
      filter_upwards [(hY_mod ![0, max (q : ℝ) 0]).symm,
        hB.ae_eq_zero_of_coord_zero (z := (0, (q : ℝ).toNNReal)) (Or.inl rfl)] with ω h1 h2
      rw [h1]
      simpa [X, hqmax] using h2
    filter_upwards [hq1, hq2] with ω h1 h2 using ⟨h1, h2⟩
  let W : ℝ≥0 × ℝ≥0 → ((ℝ≥0 × ℝ≥0) → ℝ) → ℝ :=
    fun z ω ↦ if ω ∈ Good then Y (pt z) ω else 0
  have hW_mod : ∀ z, (fun ω ↦ ω z) =ᵐ[twoParamSheetLaw] W z := fun z ↦ by
    filter_upwards [hY_mod (pt z), hGood_ae] with ω h1 h2
    have hz_eq : ((pt z 0).toNNReal, (pt z 1).toNNReal) = z := by
      ext <;> simp [pt]
    simp only [W, ite_eq_left h2]
    simpa [X, hz_eq] using h1
  refine ⟨W, hB.congr hW_mod, fun z ↦ Measurable.ite hGood_meas (hY_meas (pt z)) measurable_const,
    fun ω ↦ ?_, fun ω x ↦ ?_, fun ω t ↦ ?_⟩
  · by_cases hω : ω ∈ Good
    · simp only [W, ite_eq_left hω]; exact (hY_cont ω).comp hpt_cont
    · simp only [W, ite_eq_right hω]; exact continuous_const
  · by_cases hω : ω ∈ Good
    · simp only [W, ite_eq_left hω]
      have hcont : Continuous (fun r : ℝ ↦ Y ![0, max r 0] ω) := by
        refine (hY_cont ω).comp (continuous_pi fun i ↦ ?_)
        fin_cases i
        · exact continuous_const
        · exact continuous_id.max continuous_const
      have heq : (fun r : ℝ ↦ Y ![0, max r 0] ω) = fun _ ↦ 0 := by
        refine Rat.denseRange_cast.equalizer hcont continuous_const (funext fun q ↦ ?_)
        simpa using (mem_iInter.mp hω q).2
      have hpt0 : pt (0, x) = ![0, max (x : ℝ) 0] := by
        ext i; fin_cases i <;> simp [pt]
      rw [hpt0]
      exact congrFun heq (x : ℝ)
    · simp [W, ite_eq_right hω]
  · by_cases hω : ω ∈ Good
    · simp only [W, ite_eq_left hω]
      have hcont : Continuous (fun r : ℝ ↦ Y ![max r 0, 0] ω) := by
        refine (hY_cont ω).comp (continuous_pi fun i ↦ ?_)
        fin_cases i
        · exact continuous_id.max continuous_const
        · exact continuous_const
      have heq : (fun r : ℝ ↦ Y ![max r 0, 0] ω) = fun _ ↦ 0 := by
        refine Rat.denseRange_cast.equalizer hcont continuous_const (funext fun q ↦ ?_)
        simpa using (mem_iInter.mp hω q).1
      have hpt0 : pt (t, 0) = ![max (t : ℝ) 0, 0] := by
        ext i; fin_cases i <;> simp [pt]
      rw [hpt0]
      exact congrFun heq (t : ℝ)
    · simp [W, ite_eq_right hω]

end Realization

/-! ### 4. Joint filtering noise system `(Y₀, B₁, B₂)` -/

section JointNoise

/-- Standing §2 probabilistic noise assumptions (`main.tex:204-214`): `Y₀` is Gaussian, `B₁` and
`B₂` are independent two-parameter Brownian sheets, and `Y₀` is independent of `(B₁, B₂)`. -/
def IsFilteringNoiseSystem {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y₀ : Ω → ℝ) (B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ) : Prop :=
  HasGaussianLaw Y₀ P ∧
  IsTwoParamBrownianSheet B₁ P ∧
  IsTwoParamBrownianSheet B₂ P ∧
  IndepFun (fun ω z ↦ B₁ z ω) (fun ω z ↦ B₂ z ω) P ∧
  IndepFun Y₀ (fun ω ↦ (fun z ↦ B₁ z ω, fun z ↦ B₂ z ω)) P

/-- Definitional unfolding of `IsFilteringNoiseSystem`. -/
theorem isFilteringNoiseSystem_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y₀ : Ω → ℝ) (B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ) :
    IsFilteringNoiseSystem P Y₀ B₁ B₂ =
      (HasGaussianLaw Y₀ P ∧ IsTwoParamBrownianSheet B₁ P ∧ IsTwoParamBrownianSheet B₂ P ∧
        IndepFun (fun ω z ↦ B₁ z ω) (fun ω z ↦ B₂ z ω) P ∧
        IndepFun Y₀ (fun ω ↦ (fun z ↦ B₁ z ω, fun z ↦ B₂ z ω)) P) := by rfl

namespace IsFilteringNoiseSystem

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}

theorem hasGaussianLaw_Y₀ (h : IsFilteringNoiseSystem P Y₀ B₁ B₂) : HasGaussianLaw Y₀ P := h.1
theorem sheet₁ (h : IsFilteringNoiseSystem P Y₀ B₁ B₂) : IsTwoParamBrownianSheet B₁ P := h.2.1
theorem sheet₂ (h : IsFilteringNoiseSystem P Y₀ B₁ B₂) : IsTwoParamBrownianSheet B₂ P := h.2.2.1
theorem isProbabilityMeasure (h : IsFilteringNoiseSystem P Y₀ B₁ B₂) : IsProbabilityMeasure P :=
  h.hasGaussianLaw_Y₀.isProbabilityMeasure

/-- `Y₀` is independent of `B₁`. -/
theorem indepFun_Y₀_B₁ (h : IsFilteringNoiseSystem P Y₀ B₁ B₂) :
    IndepFun Y₀ (fun ω z ↦ B₁ z ω) P :=
  h.2.2.2.2.comp measurable_id measurable_fst

/-- `Y₀` is independent of `B₂`. -/
theorem indepFun_Y₀_B₂ (h : IsFilteringNoiseSystem P Y₀ B₁ B₂) :
    IndepFun Y₀ (fun ω z ↦ B₂ z ω) P :=
  h.2.2.2.2.comp measurable_id measurable_snd

/-- Joint Gaussianity of `(Y₀, B₁, B₂)` as a single stochastic process indexed by
`Option ((ℝ≥0 × ℝ≥0) ⊕ (ℝ≥0 × ℝ≥0))`. -/
theorem isGaussianProcess_joint (h : IsFilteringNoiseSystem P Y₀ B₁ B₂) :
    IsGaussianProcess (fun k ω ↦ Option.elim k (Y₀ ω) (Sum.elim (B₁ · ω) (B₂ · ω))) P := by
  classical
  refine ⟨fun K ↦ ?_⟩
  let J₁ : Finset (ℝ≥0 × ℝ≥0) :=
    K.biUnion fun k ↦ match k with
      | none => ∅
      | some (Sum.inl z) => {z}
      | some (Sum.inr _) => ∅
  let J₂ : Finset (ℝ≥0 × ℝ≥0) :=
    K.biUnion fun k ↦ match k with
      | none => ∅
      | some (Sum.inl _) => ∅
      | some (Sum.inr w) => {w}
  have hG1 : HasGaussianLaw (fun ω ↦ J₁.restrict (B₁ · ω)) P :=
    h.sheet₁.isGaussianProcess.hasGaussianLaw J₁
  have hG2 : HasGaussianLaw (fun ω ↦ J₂.restrict (B₂ · ω)) P :=
    h.sheet₂.isGaussianProcess.hasGaussianLaw J₂
  have hind12 : IndepFun (fun ω ↦ J₁.restrict (B₁ · ω)) (fun ω ↦ J₂.restrict (B₂ · ω)) P :=
    h.2.2.2.1.comp (Finset.measurable_restrict J₁) (Finset.measurable_restrict J₂)
  have hG12 : HasGaussianLaw (fun ω ↦ (J₁.restrict (B₁ · ω), J₂.restrict (B₂ · ω))) P :=
    hind12.hasGaussianLaw hG1 hG2
  have hind0 : IndepFun Y₀ (fun ω ↦ (J₁.restrict (B₁ · ω), J₂.restrict (B₂ · ω))) P :=
    h.2.2.2.2.comp measurable_id
      ((Finset.measurable_restrict J₁).prodMap (Finset.measurable_restrict J₂))
  have hGall : HasGaussianLaw
      (fun ω ↦ (Y₀ ω, (J₁.restrict (B₁ · ω), J₂.restrict (B₂ · ω)))) P :=
    hind0.hasGaussianLaw h.hasGaussianLaw_Y₀ hG12
  let L_lin : (ℝ × ((J₁ → ℝ) × (J₂ → ℝ))) →ₗ[ℝ] (K → ℝ) :=
    { toFun x k := Option.elim k.1 x.1
        (Sum.elim (fun z ↦ if hz : z ∈ J₁ then x.2.1 ⟨z, hz⟩ else 0)
          (fun w ↦ if hw : w ∈ J₂ then x.2.2 ⟨w, hw⟩ else 0))
      map_add' x y := by
        ext k
        dsimp only [Pi.add_apply]
        rcases hk : k.1 with _ | (z | w)
        · simp [Option.elim]
        · simp only [Option.elim, Sum.elim, Prod.fst_add, Prod.snd_add, Pi.add_apply]
          split_ifs <;> simp
        · simp only [Option.elim, Sum.elim, Prod.snd_add, Pi.add_apply]
          split_ifs <;> simp
      map_smul' c x := by
        ext k
        dsimp only [Pi.smul_apply, RingHom.id_apply]
        rcases hk : k.1 with _ | (z | w)
        · simp [Option.elim]
        · simp only [Option.elim, Sum.elim, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]
          split_ifs <;> simp
        · simp only [Option.elim, Sum.elim, Prod.smul_snd, Pi.smul_apply]
          split_ifs <;> simp }
  let L : (ℝ × ((J₁ → ℝ) × (J₂ → ℝ))) →L[ℝ] (K → ℝ) := L_lin.toContinuousLinearMap
  have hmap := hGall.map_fun L
  refine hmap.congr (.of_forall fun ω ↦ ?_)
  ext k
  rcases hk : k.1 with _ | (z | w)
  · simp [L, L_lin, hk]
  · have hz : z ∈ J₁ := Finset.mem_biUnion.mpr ⟨k, k.2, by simp [hk]⟩
    simp [L, L_lin, hk, hz, Finset.restrict_def]
  · have hw : w ∈ J₂ := Finset.mem_biUnion.mpr ⟨k, k.2, by simp [hk]⟩
    simp [L, L_lin, hk, hw, Finset.restrict_def]

end IsFilteringNoiseSystem

/-- Canonical product probability space carrying a Gaussian random variable `Y₀ ~ N(μ₀, v₀)` and
two independent continuous measurable two-parameter Brownian sheets `(B₁, B₂)` vanishing everywhere
along `{t = 0}` and `{x = 0}`. -/
theorem exists_continuous_filteringNoiseSystem (μ₀ : ℝ) (v₀ : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y₀ : Ω → ℝ) (B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ),
      IsFilteringNoiseSystem P Y₀ B₁ B₂ ∧
      HasLaw Y₀ (gaussianReal μ₀ v₀) P ∧
      Measurable Y₀ ∧
      (∀ z, Measurable (B₁ z)) ∧ (∀ z, Measurable (B₂ z)) ∧
      (∀ ω, Continuous (B₁ · ω)) ∧ (∀ ω, Continuous (B₂ · ω)) ∧
      (∀ ω x, B₁ (0, x) ω = 0) ∧ (∀ ω t, B₁ (t, 0) ω = 0) ∧
      (∀ ω x, B₂ (0, x) ω = 0) ∧ (∀ ω t, B₂ (t, 0) ω = 0) := by
  obtain ⟨W, hW_sheet, hW_meas, hW_cont, hW_0x, hW_t0⟩ :=
    exists_continuous_twoParamBrownianSheet_on_law
  let P₀ : Measure ℝ := gaussianReal μ₀ v₀
  let P₁₂ : Measure (((ℝ≥0 × ℝ≥0) → ℝ) × ((ℝ≥0 × ℝ≥0) → ℝ)) :=
    twoParamSheetLaw.prod twoParamSheetLaw
  let P : Measure (ℝ × (((ℝ≥0 × ℝ≥0) → ℝ) × ((ℝ≥0 × ℝ≥0) → ℝ))) := P₀.prod P₁₂
  let Y₀ : ℝ × (((ℝ≥0 × ℝ≥0) → ℝ) × ((ℝ≥0 × ℝ≥0) → ℝ)) → ℝ := Prod.fst
  let B₁ : ℝ≥0 × ℝ≥0 → ℝ × (((ℝ≥0 × ℝ≥0) → ℝ) × ((ℝ≥0 × ℝ≥0) → ℝ)) → ℝ :=
    fun z ω ↦ W z ω.2.1
  let B₂ : ℝ≥0 × ℝ≥0 → ℝ × (((ℝ≥0 × ℝ≥0) → ℝ) × ((ℝ≥0 × ℝ≥0) → ℝ)) → ℝ :=
    fun z ω ↦ W z ω.2.2
  have hY₀_law : HasLaw Y₀ P₀ P := ⟨measurable_fst.aemeasurable, by simp [P, Y₀]⟩
  have hB₁_mp : MeasurePreserving (fun ω ↦ ω.2.1) P twoParamSheetLaw := by
    have h1 : MeasurePreserving Prod.snd P P₁₂ := ⟨measurable_snd, by simp [P]⟩
    have h2 : MeasurePreserving Prod.fst P₁₂ twoParamSheetLaw := ⟨measurable_fst, by simp [P₁₂]⟩
    exact h2.comp h1
  have hB₂_mp : MeasurePreserving (fun ω ↦ ω.2.2) P twoParamSheetLaw := by
    have h1 : MeasurePreserving Prod.snd P P₁₂ := ⟨measurable_snd, by simp [P]⟩
    have h2 : MeasurePreserving Prod.snd P₁₂ twoParamSheetLaw := ⟨measurable_snd, by simp [P₁₂]⟩
    exact h2.comp h1
  have hB₁_sheet : IsTwoParamBrownianSheet B₁ P := by
    rw [isTwoParamBrownianSheet_iff]
    refine ⟨⟨fun J ↦ ?_⟩, fun z ↦ ?_, fun z w ↦ ?_⟩
    · have hG := hW_sheet.isGaussianProcess.hasGaussianLaw J
      have hmW : Measurable (fun ψ : (ℝ≥0 × ℝ≥0) → ℝ ↦ J.restrict (W · ψ)) :=
        (Finset.measurable_restrict J).comp (measurable_pi_iff.mpr hW_meas)
      have hmap : P.map (fun ω ↦ J.restrict (B₁ · ω)) =
          twoParamSheetLaw.map (fun ψ ↦ J.restrict (W · ψ)) := by
        change P.map ((fun ψ ↦ J.restrict (W · ψ)) ∘ fun ω ↦ ω.2.1) = _
        rw [← Measure.map_map hmW hB₁_mp.measurable, hB₁_mp.map_eq]
      exact ⟨(hmW.comp hB₁_mp.measurable).aemeasurable, hmap ▸ hG.isGaussian_map⟩
    · change ∫ ω, W z ω.2.1 ∂P = 0
      rw [← integral_map hB₁_mp.aemeasurable (hW_meas z).aestronglyMeasurable,
        hB₁_mp.map_eq, hW_sheet.integral_eval z]
    · change cov[W z ∘ (fun ω ↦ ω.2.1), W w ∘ (fun ω ↦ ω.2.1); P] = twoParamSheetCov z w
      rw [← covariance_map (hW_meas z).aestronglyMeasurable (hW_meas w).aestronglyMeasurable
        hB₁_mp.aemeasurable, hB₁_mp.map_eq, hW_sheet.covariance_eval z w]
  have hB₂_sheet : IsTwoParamBrownianSheet B₂ P := by
    rw [isTwoParamBrownianSheet_iff]
    refine ⟨⟨fun J ↦ ?_⟩, fun z ↦ ?_, fun z w ↦ ?_⟩
    · have hG := hW_sheet.isGaussianProcess.hasGaussianLaw J
      have hmW : Measurable (fun ψ : (ℝ≥0 × ℝ≥0) → ℝ ↦ J.restrict (W · ψ)) :=
        (Finset.measurable_restrict J).comp (measurable_pi_iff.mpr hW_meas)
      have hmap : P.map (fun ω ↦ J.restrict (B₂ · ω)) =
          twoParamSheetLaw.map (fun ψ ↦ J.restrict (W · ψ)) := by
        change P.map ((fun ψ ↦ J.restrict (W · ψ)) ∘ fun ω ↦ ω.2.2) = _
        rw [← Measure.map_map hmW hB₂_mp.measurable, hB₂_mp.map_eq]
      exact ⟨(hmW.comp hB₂_mp.measurable).aemeasurable, hmap ▸ hG.isGaussian_map⟩
    · change ∫ ω, W z ω.2.2 ∂P = 0
      rw [← integral_map hB₂_mp.aemeasurable (hW_meas z).aestronglyMeasurable,
        hB₂_mp.map_eq, hW_sheet.integral_eval z]
    · change cov[W z ∘ (fun ω ↦ ω.2.2), W w ∘ (fun ω ↦ ω.2.2); P] = twoParamSheetCov z w
      rw [← covariance_map (hW_meas z).aestronglyMeasurable (hW_meas w).aestronglyMeasurable
        hB₂_mp.aemeasurable, hB₂_mp.map_eq, hW_sheet.covariance_eval z w]
  have hind_prod : IndepFun (Prod.fst : _ → ℝ) Prod.snd P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    simp [P]
  have hind12 : IndepFun (fun ω z ↦ B₁ z ω) (fun ω z ↦ B₂ z ω) P := by
    have hSnd : IndepFun (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2) P := by
      rw [indepFun_iff_map_prod_eq_prod_map_map hB₁_mp.measurable.aemeasurable
        hB₂_mp.measurable.aemeasurable, hB₁_mp.map_eq, hB₂_mp.map_eq]
      exact (Measure.snd_prod : P.snd = P₁₂)
    exact hSnd.comp (measurable_pi_iff.mpr hW_meas) (measurable_pi_iff.mpr hW_meas)
  have hind0 : IndepFun Y₀ (fun ω ↦ (fun z ↦ B₁ z ω, fun z ↦ B₂ z ω)) P :=
    hind_prod.comp measurable_id
      ((measurable_pi_iff.mpr hW_meas).prodMap (measurable_pi_iff.mpr hW_meas))
  refine ⟨_, inferInstance, P, inferInstance, Y₀, B₁, B₂,
    ⟨hY₀_law.hasGaussianLaw, hB₁_sheet, hB₂_sheet, hind12, hind0⟩,
    hY₀_law, measurable_fst,
    fun z ↦ (hW_meas z).comp (measurable_fst.comp measurable_snd),
    fun z ↦ (hW_meas z).comp (measurable_snd.comp measurable_snd),
    fun ω ↦ hW_cont ω.2.1, fun ω ↦ hW_cont ω.2.2,
    fun ω x ↦ hW_0x ω.2.1 x, fun ω t ↦ hW_t0 ω.2.1 t,
    fun ω x ↦ hW_0x ω.2.2 x, fun ω t ↦ hW_t0 ω.2.2 t⟩

end JointNoise

end Papers.arxiv_2407_06386
