module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Berman, Jacob Ginesin, Marco Pacini,
   Robin Walters, "On Uncertainty Calibration for Equivariant Functions", arXiv:2510.21691 (v1),
   https://arxiv.org/abs/2510.21691. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Orthogonal
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2510_21691.EquivariantErrorBounds
public import TauCeti.Probability.Distributions.Gaussian.Moments

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Invariant and Equivariant Regression Calibration and Aleatoric Bleed

This module formalizes the invariant and equivariant regression calibration theory (Section 5) and
the symmetry-induced aleatoric bleed bounds and `O(3)`/`SO(3)` vector-field regression taxonomy
(Section 6) of Edward Berman, Jacob Ginesin, Marco Pacini, and Robin Walters, *On Uncertainty
Calibration for Equivariant Functions* (`arXiv:2510.21691v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.21691».integral_abs_sub_gaussianReal`,
  `Papers.«arxiv-2510.21691».integral_sub_sq_gaussianReal`,
  `Papers.«arxiv-2510.21691».norm_vecSqrt_two_div_pi_smul_sq`,
  `Papers.«arxiv-2510.21691».norm_vecSqrt_sub_vecAbs_sq_le`,
  `Papers.«arxiv-2510.21691».genceSq_fin_one_eq_genceSqScalar`: Geary `√(2/π)` Gaussian mean
  absolute deviation identity, nonnegative-orthant squared-norm bound, and `1`-dimensional
  equivalence between `genceSq` and `genceSqScalar`.
* `Papers.«arxiv-2510.21691».gence_nonneg`,
  `Papers.«arxiv-2510.21691».gence_le_one_add_integral_fiberErrReg`,
  `Papers.«arxiv-2510.21691».gence_le_one_add_integral_orbitVariance_of_minimizer`,
  `Papers.«arxiv-2510.21691».gence_orbitMean_le_one_add_integral_orbitVariance`: GENCE nonnegativity
  and invariant regression calibration upper bounds.
* `Papers.«arxiv-2510.21691».fiberErrReg_withDensity_ge_equivariant_orbitBound`,
  `Papers.«arxiv-2510.21691».gence_le_one_add_integral_equivariant_orbitBound_of_minimizer`,
  `Papers.«arxiv-2510.21691».exists_positive_density_not_integrable_gence_ratio`,
  `Papers.«arxiv-2510.21691».integrable_gence_ratio_of_sublinear_bound`: GENCE equivariant upper
  bounds and convergence/divergence analysis of the `χ²`-type ratio.
* `Papers.«arxiv-2510.21691».sq_sub_fiberErrReg_le_integral_sq`,
  `Papers.«arxiv-2510.21691».genceSqScalar_ge_integral_Icc_of_fiberErrReg_ge`,
  `Papers.«arxiv-2510.21691».genceSqScalar_ge_integral_Icc_of_invariant`: scalar `GENCE_sq`
  invariant lower bound and orbit-constancy vacuity characterization.
* `Papers.«arxiv-2510.21691».aleatoricBleed_withDensity_ge_equivariant_orbitBound`,
  `Papers.«arxiv-2510.21691».aleatoricBleed_withDensity_ge_integral_orbitVariance`,
  `Papers.«arxiv-2510.21691».aleatoricBleed_zero_groundTruth`,
  `Papers.«arxiv-2510.21691».aleatoricBleed_evidential_eq`,
  `Papers.«arxiv-2510.21691».spiralVectorField`,
  `Papers.«arxiv-2510.21691».sinusoidalVectorField`: symmetry lower bounds on `aleatoricBleed` and
  the `SO(3)`/`O(3)` equivariance taxonomy for the spiral and sinusoidal vector fields.

## Source correspondence

* Section 5.1, `rmk:clarify_factor`, `def:GENCE`, `eq:alt_ENCE` (`main.tex:796-815`):
  `integral_abs_sub_gaussianReal`, `integral_sub_sq_gaussianReal`,
  `norm_vecSqrt_two_div_pi_smul_sq`, `norm_vecSqrt_sub_vecAbs_sq_le`,
  `genceSq_fin_one_eq_genceSqScalar`.
* Section 5.2, `thm:GENCE_UB`, `eq:expratio`, `eq:specialcase` (`main.tex:823-853`):
  `gence_nonneg`, `gence_le_one_add_integral_fiberErrReg`,
  `gence_le_one_add_integral_orbitVariance_of_minimizer`,
  `gence_orbitMean_le_one_add_integral_orbitVariance`.
* Section 5.3, `thm:equi_UQ_final_thm`, `eq:ence_ub`, `rmk:converge` (`main.tex:862-892`):
  `fiberErrReg_withDensity_ge_equivariant_orbitBound`,
  `gence_le_one_add_integral_equivariant_orbitBound_of_minimizer`,
  `exists_positive_density_not_integrable_gence_ratio`,
  `integrable_gence_ratio_of_sublinear_bound`.
* Section 5.5, Theorem 5 (`main.tex:932-963`):
  `sq_sub_fiberErrReg_le_integral_sq`, `genceSqScalar_ge_integral_Icc_of_fiberErrReg_ge`,
  `genceSqScalar_ge_integral_Icc_of_invariant`, `orbitVariance_eq_zero_of_const_on_orbit`,
  `genceSqScalar_lowerBound_eq_zero_of_const_on_orbit`.
* Section 6 & Section 6.1.1 (`main.tex:965-1025`):
  `aleatoricBleed_withDensity_ge_equivariant_orbitBound`,
  `aleatoricBleed_withDensity_ge_integral_orbitVariance`,
  `aleatoricBleed_zero_groundTruth`, `aleatoricBleed_evidential_eq`,
  `rotZ90Matrix_mem_specialOrthogonalGroup`, `spiralVectorField`, `sinusoidalVectorField`,
  `not_isEquivariant_specialOrthogonalGroup_spiralVectorField`,
  `exists_isPointwiseIncorrectEquivariant_spiralVectorField`,
  `exists_isPointwiseExtrinsicEquivariant_planarDiskDensity`,
  `isEquivariant_orthogonalGroup_sinusoidalVectorField`,
  `hasCorrectEquivariance_orthogonalGroup_sinusoidalVectorField`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2510_21691

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix

/-! ### Geary MAD constant, nonnegative-orthant norm bounds, and `1`-D `GENCE_sq` (Section 5.1) -/

section GearyAndVectorNorms

/-- Under a univariate Gaussian `N(μ, v)` (`gaussianReal μ v`), the mean absolute deviation around
`μ` equals Geary's constant `√(2 v / π)`. -/
theorem integral_abs_sub_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    ∫ y, |y - μ| ∂gaussianReal μ v = √(2 * (v : ℝ) / Real.pi) := by
  have hmap := ProbabilityTheory.gaussianReal_map_sub_const (μ := μ) (v := v) μ
  rw [sub_self] at hmap
  have hm : Measurable fun y : ℝ ↦ y - μ := measurable_id.sub measurable_const
  calc ∫ y, |y - μ| ∂gaussianReal μ v
      = ∫ z, |z| ∂(gaussianReal μ v).map (· - μ) :=
        (integral_map hm.aemeasurable continuous_abs.measurable.aestronglyMeasurable).symm
    _ = ∫ z, |z| ∂gaussianReal 0 v := by rw [hmap]
    _ = √(2 * (v : ℝ) / Real.pi) := TauCeti.Probability.integral_abs_gaussianReal v

/-- Under a univariate Gaussian `N(μ, v)`, the expected squared deviation around `μ` equals `v`. -/
theorem integral_sub_sq_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    ∫ y, (y - μ) ^ 2 ∂gaussianReal μ v = v := by
  simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal μ v 1

/-- For any variance vector `s : EuclideanSpace ℝ (Fin n)` with nonnegative coordinates,
`‖vecSqrt ((2 / π) • s)‖² = (2 / π) ∑ i, s_i`. -/
theorem norm_vecSqrt_two_div_pi_smul_sq {n : ℕ} {s : EuclideanSpace ℝ (Fin n)}
    (hs : ∀ i, 0 ≤ s i) :
    ‖vecSqrt ((2 / Real.pi) • s)‖ ^ 2 = (2 / Real.pi) * ∑ i, s i := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hpi : 0 ≤ 2 / Real.pi := by positivity
  have hterm : ∀ i : Fin n,
      ‖(vecSqrt ((2 / Real.pi) • s)).ofLp i‖ ^ 2 = (2 / Real.pi) * s i := by
    intro i
    rw [vecSqrt_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (mul_nonneg hpi (hs i))
  simp_rw [hterm, ← Finset.mul_sum]

/-- For `s : EuclideanSpace ℝ (Fin n)` with nonnegative coordinates, the `GENCE` denominator norm
`‖vecSqrt ((2 / π) • s)‖` is nonzero if and only if at least one coordinate `s i` is strictly
positive. -/
theorem norm_vecSqrt_two_div_pi_smul_ne_zero_iff {n : ℕ} {s : EuclideanSpace ℝ (Fin n)}
    (hs : ∀ i, 0 ≤ s i) :
    ‖vecSqrt ((2 / Real.pi) • s)‖ ≠ 0 ↔ ∃ i, 0 < s i := by
  have hpi : 0 < 2 / Real.pi := by positivity
  have hsq_zero : ‖vecSqrt ((2 / Real.pi) • s)‖ = 0 ↔
      ‖vecSqrt ((2 / Real.pi) • s)‖ ^ 2 = 0 := by
    constructor
    · intro h; simp [h]
    · exact eq_zero_of_pow_eq_zero
  rw [ne_eq, hsq_zero, norm_vecSqrt_two_div_pi_smul_sq hs, mul_eq_zero,
    or_iff_right hpi.ne', Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hs i)]
  push Not
  constructor
  · rintro ⟨i, _, hne⟩
    exact ⟨i, (hs i).lt_of_ne' hne⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Finset.mem_univ i, hi.ne'⟩

private theorem norm_sub_sq_le_of_nonneg {n : ℕ} {a b : EuclideanSpace ℝ (Fin n)}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ‖a - b‖ ^ 2 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have hinner : 0 ≤ ⟪a, b⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hb i) (by simpa using ha i)
  rw [norm_sub_sq_real]
  linarith

/-- Pointwise nonnegative-orthant squared-norm bound comparing `√((2 / π) s)` and `|h_μ(x) - f(x)|`:
because both vectors have nonnegative coordinates, their inner product is nonnegative and
`‖vecSqrt ((2 / π) • s) - vecAbs (hμ x - f x)‖² ≤ ‖vecSqrt ((2 / π) • s)‖² + ‖hμ x - f x‖²`. -/
theorem norm_vecSqrt_sub_vecAbs_sq_le {X : Type*} {n : ℕ}
    (s : EuclideanSpace ℝ (Fin n)) (f hμ : X → EuclideanSpace ℝ (Fin n)) (x : X) :
    ‖vecSqrt ((2 / Real.pi) • s) - vecAbs (hμ x - f x)‖ ^ 2 ≤
      ‖vecSqrt ((2 / Real.pi) • s)‖ ^ 2 + ‖hμ x - f x‖ ^ 2 := by
  have h := norm_sub_sq_le_of_nonneg
    (a := vecSqrt ((2 / Real.pi) • s)) (b := vecAbs (hμ x - f x))
    (fun i ↦ by rw [vecSqrt_apply]; exact Real.sqrt_nonneg _)
    (fun i ↦ by rw [vecAbs_apply]; exact abs_nonneg _)
  rwa [norm_vecAbs] at h

/-- Canonical measurable equivalence `EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ` evaluating coordinate `0`. -/
def euclideanFinOneMeasurableEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

/-- Definitional unfolding of `euclideanFinOneMeasurableEquiv`. -/
theorem euclideanFinOneMeasurableEquiv_def :
    euclideanFinOneMeasurableEquiv =
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ) := by
  rfl

@[simp]
theorem euclideanFinOneMeasurableEquiv_apply (v : EuclideanSpace ℝ (Fin 1)) :
    euclideanFinOneMeasurableEquiv v = v 0 := by rfl

@[simp]
theorem euclideanFinOneMeasurableEquiv_symm_apply (r : ℝ) (i : Fin 1) :
    (euclideanFinOneMeasurableEquiv.symm r) i = r := by
  rw [Fin.eq_zero i]
  rfl

/-- In dimension `n = 1`, `genceSq` on `EuclideanSpace ℝ (Fin 1)` coincides with `genceSqScalar`
under the coordinate measurable equivalence `euclideanFinOneMeasurableEquiv`. -/
theorem genceSq_fin_one_eq_genceSqScalar {X : Type*} [MeasurableSpace X]
    (μS : Measure (EuclideanSpace ℝ (Fin 1)))
    (κ : EuclideanSpace ℝ (Fin 1) → Measure X)
    (f hμ : X → EuclideanSpace ℝ (Fin 1)) :
    genceSq μS κ f hμ =
      genceSqScalar (μS.map euclideanFinOneMeasurableEquiv)
        (κ ∘ euclideanFinOneMeasurableEquiv.symm)
        (euclideanFinOneMeasurableEquiv ∘ f)
        (euclideanFinOneMeasurableEquiv ∘ hμ) := by
  rw [genceSq_def, genceSqScalar_def,
    MeasureTheory.integral_map_equiv euclideanFinOneMeasurableEquiv]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [MeasurableEquiv.symm_apply_apply]
  have hnorm_s : ‖s‖ ^ 2 = (s 0) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
    rw [Real.norm_eq_abs, sq_abs]
  have hnorm_res : ∀ x : X,
      ‖s - vecSq (hμ x - f x)‖ ^ 2 = (s 0 - (hμ x 0 - f x 0) ^ 2) ^ 2 := by
    intro x
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
    rw [PiLp.sub_apply, vecSq_apply, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm_s, hnorm_res, euclideanFinOneMeasurableEquiv_apply]

end GearyAndVectorNorms

/-! ### GENCE invariant upper bound (`thm:GENCE_UB`, Section 5.2) -/

section GenceInvariantUpperBound

/-- Generalized Expected Normalized Calibration Error (`gence`) is nonnegative for every measure
`μS` and fiber conditional family `κ`. -/
theorem gence_nonneg {X : Type*} [MeasurableSpace X] {n : ℕ}
    (μS : Measure (EuclideanSpace ℝ (Fin n)))
    (κ : EuclideanSpace ℝ (Fin n) → Measure X)
    (f hμ : X → EuclideanSpace ℝ (Fin n)) :
    0 ≤ gence μS κ f hμ := by
  rw [gence_def]
  exact integral_nonneg fun s ↦
    div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)

/-- General `GENCE` upper bound in terms of fiberwise regression error `fiberErrReg`: when `μS` is
a probability measure supported away from zero variance and `κ s` are fiber probability measures,
`gence μS κ f hμ ≤ 1 + ∫ s, fiberErrReg κ f hμ s / ‖vecSqrt ((2 / π) • s)‖² ∂μS`. -/
theorem gence_le_one_add_integral_fiberErrReg {X : Type*} [MeasurableSpace X] {n : ℕ}
    (μS : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μS]
    (κ : EuclideanSpace ℝ (Fin n) → Measure X)
    (f hμ : X → EuclideanSpace ℝ (Fin n))
    (hκ_prob : ∀ᵐ s ∂μS, IsProbabilityMeasure (κ s))
    (hs_ne : ∀ᵐ s ∂μS, ‖vecSqrt ((2 / Real.pi) • s)‖ ≠ 0)
    (herr_int : ∀ᵐ s ∂μS, Integrable (fun x ↦ ‖hμ x - f x‖ ^ 2) (κ s))
    (hratio_int : Integrable
      (fun s ↦ fiberErrReg κ f hμ s / ‖vecSqrt ((2 / Real.pi) • s)‖ ^ 2) μS) :
    gence μS κ f hμ ≤
      1 + ∫ s, fiberErrReg κ f hμ s / ‖vecSqrt ((2 / Real.pi) • s)‖ ^ 2 ∂μS := by
  rw [gence_def]
  set G : EuclideanSpace ℝ (Fin n) → ℝ := fun s ↦
    (∫ x, ‖vecSqrt ((2 / Real.pi) • s) - vecAbs (hμ x - f x)‖ ^ 2 ∂κ s) /
      ‖vecSqrt ((2 / Real.pi) • s)‖ ^ 2
  by_cases hG : Integrable G μS
  · have hrhs_int : Integrable
        (fun s ↦ 1 + fiberErrReg κ f hμ s / ‖vecSqrt ((2 / Real.pi) • s)‖ ^ 2) μS :=
      (integrable_const (1 : ℝ)).add hratio_int
    have hae : G ≤ᵐ[μS] fun s ↦
        1 + fiberErrReg κ f hμ s / ‖vecSqrt ((2 / Real.pi) • s)‖ ^ 2 := by
      filter_upwards [hκ_prob, hs_ne, herr_int] with s hprob hne herr
      let c := ‖vecSqrt ((2 / Real.pi) • s)‖ ^ 2
      have hc_pos : 0 < c := sq_pos_of_ne_zero hne
      have hnum_le : ∫ x, ‖vecSqrt ((2 / Real.pi) • s) - vecAbs (hμ x - f x)‖ ^ 2 ∂κ s ≤
          c + fiberErrReg κ f hμ s := by
        by_cases hinner : Integrable
            (fun x ↦ ‖vecSqrt ((2 / Real.pi) • s) - vecAbs (hμ x - f x)‖ ^ 2) (κ s)
        · calc ∫ x, ‖vecSqrt ((2 / Real.pi) • s) - vecAbs (hμ x - f x)‖ ^ 2 ∂κ s
              ≤ ∫ x, (c + ‖hμ x - f x‖ ^ 2) ∂κ s :=
                integral_mono hinner ((integrable_const c).add herr)
                  (fun x ↦ norm_vecSqrt_sub_vecAbs_sq_le s f hμ x)
            _ = (∫ _ : X, c ∂κ s) + ∫ x, ‖hμ x - f x‖ ^ 2 ∂κ s :=
                integral_add (integrable_const c) herr
            _ = c + fiberErrReg κ f hμ s := by simp [fiberErrReg_apply]
        · rw [integral_undef hinner, fiberErrReg_def]
          exact add_nonneg hc_pos.le (errReg_nonneg (κ s) f hμ)
      calc G s ≤ (c + fiberErrReg κ f hμ s) / c := div_le_div_of_nonneg_right hnum_le hc_pos.le
        _ = 1 + fiberErrReg κ f hμ s / c := by rw [add_div, div_self hc_pos.ne']
    calc ∫ s, G s ∂μS
        ≤ ∫ s, (1 + fiberErrReg κ f hμ s / ‖vecSqrt ((2 / Real.pi) • s)‖ ^ 2) ∂μS :=
          integral_mono_ae hG hrhs_int hae
      _ = 1 + ∫ s, fiberErrReg κ f hμ s / ‖vecSqrt ((2 / Real.pi) • s)‖ ^ 2 ∂μS := by
          rw [integral_add (integrable_const (1 : ℝ)) hratio_int, integral_const, probReal_univ,
            one_smul]
  · rw [integral_undef hG]
    have hnn : 0 ≤ ∫ s, fiberErrReg κ f hμ s / ‖vecSqrt ((2 / Real.pi) • s)‖ ^ 2 ∂μS :=
      integral_nonneg fun s ↦ by
        rw [fiberErrReg_def]
        exact div_nonneg (errReg_nonneg (κ s) f hμ) (sq_nonneg _)
    linarith

/-- Invariant `GENCE` upper bound under fiberwise error minimization: if `fiberErrReg κ f hμ s` is
at most the fiber orbit variance integral `∫_{F_s} q_s(Gx_s) 𝕍_{Gx_s}[f] dν_s` for `μS`-almost
every `s`, then `0 ≤ gence` and `gence` is bounded above by `1` plus the expected normalized orbit
variance. -/
theorem gence_le_one_add_integral_orbitVariance_of_minimizer
    {G X : Type*} [MeasurableSpace G] [MeasurableSpace X] [SMul G X] {n : ℕ}
    (μS : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μS]
    (κ : EuclideanSpace ℝ (Fin n) → Measure X)
    (Fs : EuclideanSpace ℝ (Fin n) → Set X)
    (νs : EuclideanSpace ℝ (Fin n) → Measure X)
    (μG : Measure G) (αs : EuclideanSpace ℝ (Fin n) → X → G → ℝ)
    (qs : EuclideanSpace ℝ (Fin n) → X → ℝ)
    (f hμ : X → EuclideanSpace ℝ (Fin n))
    (hκ_prob : ∀ᵐ s ∂μS, IsProbabilityMeasure (κ s))
    (hs_ne : ∀ᵐ s ∂μS, ‖vecSqrt ((2 / Real.pi) • s)‖ ≠ 0)
    (herr_int : ∀ᵐ s ∂μS, Integrable (fun x ↦ ‖hμ x - f x‖ ^ 2) (κ s))
    (hratio_int : Integrable
      (fun s ↦ fiberErrReg κ f hμ s / ‖vecSqrt ((2 / Real.pi) • s)‖ ^ 2) μS)
    (hvar_int : Integrable
      (fun s ↦ (∫ x in Fs s, orbitDensity (orbitMeasure μG (αs s)) (qs s) x *
        orbitVariance (orbitMeasure μG (αs s)) (qs s) f x ∂νs s) /
          ‖vecSqrt ((2 / Real.pi) • s)‖ ^ 2) μS)
    (hmin : ∀ᵐ s ∂μS, fiberErrReg κ f hμ s ≤
      ∫ x in Fs s, orbitDensity (orbitMeasure μG (αs s)) (qs s) x *
        orbitVariance (orbitMeasure μG (αs s)) (qs s) f x ∂νs s) :
    0 ≤ gence μS κ f hμ ∧
      gence μS κ f hμ ≤ 1 + ∫ s,
        (∫ x in Fs s, orbitDensity (orbitMeasure μG (αs s)) (qs s) x *
          orbitVariance (orbitMeasure μG (αs s)) (qs s) f x ∂νs s) /
            ‖vecSqrt ((2 / Real.pi) • s)‖ ^ 2 ∂μS := by
  refine ⟨gence_nonneg μS κ f hμ, ?_⟩
  refine (gence_le_one_add_integral_fiberErrReg μS κ f hμ hκ_prob hs_ne herr_int hratio_int).trans
    (add_le_add_right ?_ 1)
  refine integral_mono_ae hratio_int hvar_int ?_
  filter_upwards [hmin] with s hs
  exact div_le_div_of_nonneg_right hs (sq_nonneg _)

/-- When a predictor `hμ` agrees on the support `{x | q x ≠ 0}` of a fiber density `q` with the
fiber `orbitMean`, its domain-restricted regression error `errReg (μX.withDensity q) f hμ` equals
the integrated orbit variance `∫_{x ∈ F} q(Gx) 𝕍_{Gx}[f] dν(x)`. -/
theorem errReg_withDensity_eq_orbitVariance_of_eq_orbitMean
    {G X E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [MeasurableSpace X] [MulAction G X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {F : Set X} {μX ν : Measure X} {μG : Measure G} [SFinite μG] {α : X → G → ℝ}
    (hdec : IsOrbitDecomposition G F μX ν μG α)
    {q : X → ℝ} (hq_meas : Measurable q) (hq_nn : ∀ x, 0 ≤ q x)
    {f hμ : X → E} (hf_meas : Measurable f)
    (hf_int : ∀ x, Integrable (fun z ↦ q z • f z) (orbitMeasure μG α x))
    (hf2_int : ∀ x, Integrable (fun z ↦ q z * ‖f z‖ ^ 2) (orbitMeasure μG α x))
    (hq_orb_int : ∀ x, Integrable q (orbitMeasure μG α x))
    (herr_int : Integrable
      (fun x ↦ q x * ‖orbitMean (orbitMeasure μG α) q f x - f x‖ ^ 2) μX)
    (hhμ_eq : ∀ x, q x ≠ 0 → hμ x = orbitMean (orbitMeasure μG α) q f x) :
    errReg (μX.withDensity fun x ↦ ENNReal.ofReal (q x)) f hμ =
      ∫ x in F, orbitDensity (orbitMeasure μG α) q x *
        orbitVariance (orbitMeasure μG α) q f x ∂ν := by
  have hcongr : errReg (μX.withDensity fun x ↦ ENNReal.ofReal (q x)) f hμ =
      errReg (μX.withDensity fun x ↦ ENNReal.ofReal (q x)) f
        (orbitMean (orbitMeasure μG α) q f) := by
    rw [errReg_def, errReg_def,
      integral_withDensity_eq_integral_toReal_smul hq_meas.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hq_meas.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hqx : q x = 0
    · simp [hqx]
    · simp [hhμ_eq x hqx]
  rw [hcongr]
  exact errReg_withDensity_orbitMean_eq hdec hq_meas hq_nn hf_meas hf_int hf2_int hq_orb_int
    herr_int

/-- Complete fiberwise `orbitMean` attainment theorem for `GENCE`: when each variance fiber `s`
carries an orbit decomposition `IsOrbitDecomposition G (Fs s) (μXs s) (νs s) μG (αs s)` with
probability measure `κ s = (μXs s).withDensity (qs s)` and `hμ` agrees with the fiber `orbitMean` on
`{x | qs s x ≠ 0}` for `μS`-almost every `s`, the minimized invariant `GENCE` upper bound holds
without separate error-ratio integrability or minimization hypotheses. -/
theorem gence_orbitMean_le_one_add_integral_orbitVariance
    {G X : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [MeasurableSpace X] [MulAction G X] {n : ℕ}
    (μS : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μS]
    (Fs : EuclideanSpace ℝ (Fin n) → Set X)
    (μXs νs : EuclideanSpace ℝ (Fin n) → Measure X)
    (μG : Measure G) [SFinite μG]
    (αs : EuclideanSpace ℝ (Fin n) → X → G → ℝ)
    (qs : EuclideanSpace ℝ (Fin n) → X → ℝ)
    (f hμ : X → EuclideanSpace ℝ (Fin n)) (hf_meas : Measurable f)
    (hdec : ∀ᵐ s ∂μS, IsOrbitDecomposition G (Fs s) (μXs s) (νs s) μG (αs s))
    (hprob : ∀ᵐ s ∂μS,
      IsProbabilityMeasure ((μXs s).withDensity fun x ↦ ENNReal.ofReal (qs s x)))
    (hs_ne : ∀ᵐ s ∂μS, ‖vecSqrt ((2 / Real.pi) • s)‖ ≠ 0)
    (hqs_meas : ∀ᵐ s ∂μS, Measurable (qs s))
    (hqs_nn : ∀ᵐ s ∂μS, ∀ x, 0 ≤ qs s x)
    (hf_int : ∀ᵐ s ∂μS, ∀ x,
      Integrable (fun z ↦ qs s z • f z) (orbitMeasure μG (αs s) x))
    (hf2_int : ∀ᵐ s ∂μS, ∀ x,
      Integrable (fun z ↦ qs s z * ‖f z‖ ^ 2) (orbitMeasure μG (αs s) x))
    (hqs_orb_int : ∀ᵐ s ∂μS, ∀ x, Integrable (qs s) (orbitMeasure μG (αs s) x))
    (herr_mean_int : ∀ᵐ s ∂μS, Integrable
      (fun x ↦ qs s x *
        ‖orbitMean (orbitMeasure μG (αs s)) (qs s) f x - f x‖ ^ 2) (μXs s))
    (hhμ_eq : ∀ᵐ s ∂μS, ∀ x, qs s x ≠ 0 →
      hμ x = orbitMean (orbitMeasure μG (αs s)) (qs s) f x)
    (hvar_int : Integrable
      (fun s ↦ (∫ x in Fs s, orbitDensity (orbitMeasure μG (αs s)) (qs s) x *
        orbitVariance (orbitMeasure μG (αs s)) (qs s) f x ∂νs s) /
          ‖vecSqrt ((2 / Real.pi) • s)‖ ^ 2) μS) :
    let κ := fun s ↦ (μXs s).withDensity fun x ↦ ENNReal.ofReal (qs s x)
    0 ≤ gence μS κ f hμ ∧
      gence μS κ f hμ ≤ 1 + ∫ s,
        (∫ x in Fs s, orbitDensity (orbitMeasure μG (αs s)) (qs s) x *
          orbitVariance (orbitMeasure μG (αs s)) (qs s) f x ∂νs s) /
            ‖vecSqrt ((2 / Real.pi) • s)‖ ^ 2 ∂μS := by
  intro κ
  have heq_ae : ∀ᵐ s ∂μS,
      (Integrable (fun x ↦ ‖hμ x - f x‖ ^ 2) (κ s)) ∧
        fiberErrReg κ f hμ s =
          ∫ x in Fs s, orbitDensity (orbitMeasure μG (αs s)) (qs s) x *
            orbitVariance (orbitMeasure μG (αs s)) (qs s) f x ∂νs s := by
    filter_upwards [hdec, hqs_meas, hqs_nn, hf_int, hf2_int, hqs_orb_int, herr_mean_int, hhμ_eq]
      with s hdec_s hqm hqnn hfi hf2i hqoi herri hheq
    have herr_hμ : Integrable (fun x ↦ qs s x * ‖hμ x - f x‖ ^ 2) (μXs s) := by
      refine herri.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hqx : qs s x = 0
      · simp [hqx]
      · simp [hheq x hqx]
    have hint_κ : Integrable (fun x ↦ ‖hμ x - f x‖ ^ 2) (κ s) := by
      rw [integrable_withDensity_iff hqm.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine herr_hμ.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      simp [ENNReal.toReal_ofReal (hqnn x), mul_comm]
    refine ⟨hint_κ, ?_⟩
    rw [fiberErrReg_def]
    exact @errReg_withDensity_eq_orbitVariance_of_eq_orbitMean G X _ _ _ _ _ _ _ _ _ _ _ _
      (Fs s) (μXs s) (νs s) μG _ (αs s) hdec_s (qs s) hqm hqnn f hμ hf_meas hfi hf2i hqoi
      herri hheq
  have herr_κ_int : ∀ᵐ s ∂μS, Integrable (fun x ↦ ‖hμ x - f x‖ ^ 2) (κ s) :=
    heq_ae.mono fun _ h ↦ h.1
  have hfib_eq : ∀ᵐ s ∂μS, fiberErrReg κ f hμ s =
      ∫ x in Fs s, orbitDensity (orbitMeasure μG (αs s)) (qs s) x *
        orbitVariance (orbitMeasure μG (αs s)) (qs s) f x ∂νs s :=
    heq_ae.mono fun _ h ↦ h.2
  have hratio_int : Integrable
      (fun s ↦ fiberErrReg κ f hμ s / ‖vecSqrt ((2 / Real.pi) • s)‖ ^ 2) μS := by
    refine hvar_int.congr ?_
    filter_upwards [hfib_eq] with s hs
    rw [hs]
  exact gence_le_one_add_integral_orbitVariance_of_minimizer μS κ Fs νs μG αs qs f hμ
    hprob hs_ne herr_κ_int hratio_int hvar_int (hfib_eq.mono fun _ hs ↦ hs.le)

end GenceInvariantUpperBound

/-! ### GENCE equivariant upper bound and convergence (`thm:equi_UQ_final_thm`, Section 5.3) -/

section GenceEquivariantUpperBound

/-- On any variance fiber `s` whose conditional distribution `κ s = μX.withDensity (qs s)` is
defined over the global domain `X` (with `qs s` vanishing outside `X_s`), the domain-restricted
regression error `fiberErrReg κ f hμ s` of any `ρY`-equivariant predictor `hμ` is bounded below by
the equivariant orbit error functional over `F × G`. -/
theorem fiberErrReg_withDensity_ge_equivariant_orbitBound
    {G X : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X] {n : ℕ}
    {F : Set X} {μX ν : Measure X} {μG : Measure G} [SFinite μG] {α : X → G → ℝ}
    (hdec : IsOrbitDecomposition G F μX ν μG α)
    {ρY : G →* (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {qs : EuclideanSpace ℝ (Fin n) → X → ℝ}
    {s : EuclideanSpace ℝ (Fin n)}
    (hqs_meas : Measurable (qs s)) (hqs_nn : ∀ x, 0 ≤ qs s x)
    {f hμ : X → EuclideanSpace ℝ (Fin n)}
    (hf_meas : Measurable f) (hh_meas : Measurable hμ)
    (hh_eq : IsRepEquivariant ρY hμ)
    (hQ_int : ∀ x ∈ F, Integrable
      (fun g ↦ (qs s (g • x) * α x g) • ((ρY g).adjoint * ρY g)) μG)
    (hv_int : ∀ x ∈ F, Integrable
      (fun g ↦ (qs s (g • x) * α x g) • (ρY g).adjoint (f (g • x))) μG)
    (hf2_int : ∀ x ∈ F, Integrable (fun g ↦ qs s (g • x) * ‖f (g • x)‖ ^ 2 * α x g) μG)
    (hreg : ∀ x ∈ F, IsUnit (equivariantOrbitGram μG ρY (qs s) α x) ∨
      (fun g ↦ qs s (g • x) * α x g) =ᵐ[μG] 0)
    (hlb_int : IntegrableOn
      (fun x ↦ ∫ g, qs s (g • x) *
        ‖f (g • x) - ρY g (equivariantOrbitMean μG ρY (qs s) α f x)‖ ^ 2 * α x g ∂μG) F ν)
    (herr_int : Integrable (fun x ↦ qs s x * ‖hμ x - f x‖ ^ 2) μX) :
    ∫ x in F, (∫ g, qs s (g • x) *
        ‖f (g • x) - ρY g (equivariantOrbitMean μG ρY (qs s) α f x)‖ ^ 2 * α x g ∂μG) ∂ν ≤
      fiberErrReg (fun t ↦ μX.withDensity fun x ↦ ENNReal.ofReal (qs t x)) f hμ s := by
  rw [fiberErrReg_def]
  exact errReg_withDensity_ge_equivariant_orbitBound hdec hqs_meas hqs_nn hf_meas hh_meas hh_eq
    hQ_int hv_int hf2_int hreg hlb_int herr_int

/-- Equivariant `GENCE` upper bound under fiberwise error minimization: when `fiberErrReg κ f hμ s`
attains (or lies at or below) the equivariant orbit error functional
`∫_F ∫_G q_s(g • x) ‖f(g • x) - ρ_Y(g) ℰ_G[f, x]‖² α(x, g) dg dν(x)` for `μS`-almost every `s`,
`0 ≤ gence` and `gence` is bounded above by `1` plus its `μS`-expectation normalized by
`‖vecSqrt ((2 / π) • s)‖²`. -/
theorem gence_le_one_add_integral_equivariant_orbitBound_of_minimizer
    {G X : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X] {n : ℕ}
    (μS : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μS]
    (κ : EuclideanSpace ℝ (Fin n) → Measure X)
    (F : Set X) (ν : Measure X) (μG : Measure G)
    (ρY : G →* (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (α : X → G → ℝ) (qs : EuclideanSpace ℝ (Fin n) → X → ℝ)
    (f hμ : X → EuclideanSpace ℝ (Fin n))
    (hκ_prob : ∀ᵐ s ∂μS, IsProbabilityMeasure (κ s))
    (hs_ne : ∀ᵐ s ∂μS, ‖vecSqrt ((2 / Real.pi) • s)‖ ≠ 0)
    (herr_int : ∀ᵐ s ∂μS, Integrable (fun x ↦ ‖hμ x - f x‖ ^ 2) (κ s))
    (hratio_int : Integrable
      (fun s ↦ fiberErrReg κ f hμ s / ‖vecSqrt ((2 / Real.pi) • s)‖ ^ 2) μS)
    (heq_int : Integrable
      (fun s ↦ (∫ x in F, (∫ g, qs s (g • x) *
        ‖f (g • x) - ρY g (equivariantOrbitMean μG ρY (qs s) α f x)‖ ^ 2 * α x g ∂μG) ∂ν) /
          ‖vecSqrt ((2 / Real.pi) • s)‖ ^ 2) μS)
    (hmin : ∀ᵐ s ∂μS, fiberErrReg κ f hμ s ≤
      ∫ x in F, (∫ g, qs s (g • x) *
        ‖f (g • x) - ρY g (equivariantOrbitMean μG ρY (qs s) α f x)‖ ^ 2 * α x g ∂μG) ∂ν) :
    0 ≤ gence μS κ f hμ ∧
      gence μS κ f hμ ≤ 1 + ∫ s,
        (∫ x in F, (∫ g, qs s (g • x) *
          ‖f (g • x) - ρY g (equivariantOrbitMean μG ρY (qs s) α f x)‖ ^ 2 * α x g ∂μG) ∂ν) /
            ‖vecSqrt ((2 / Real.pi) • s)‖ ^ 2 ∂μS := by
  refine ⟨gence_nonneg μS κ f hμ, ?_⟩
  refine (gence_le_one_add_integral_fiberErrReg μS κ f hμ hκ_prob hs_ne herr_int hratio_int).trans
    (add_le_add_right ?_ 1)
  refine integral_mono_ae hratio_int heq_int ?_
  filter_upwards [hmin] with s hs
  exact div_le_div_of_nonneg_right hs (sq_nonneg _)

/-- Divergence witness for the `GENCE` `χ²`-type upper bound: there exist a strictly positive
probability density `r : ℝ → ℝ` on `(0, ∞)` (`∫_{(0, ∞)} r(s) ds = 1`, `r(s) > 0` for all `s > 0`)
and a nonnegative fiber error function `e : ℝ → ℝ` diverging to `+∞` as `s → ∞` such that the
normalized integrand `s ↦ r s * (e s / ((2 / π) * s))` is not Lebesgue integrable on `(0, ∞)`. -/
theorem exists_positive_density_not_integrable_gence_ratio :
    ∃ (r e : ℝ → ℝ),
      (∀ s ∈ Ioi (0 : ℝ), 0 < r s) ∧
      ∫ s in Ioi (0 : ℝ), r s = 1 ∧
      (∀ s ∈ Ioi (0 : ℝ), 0 ≤ e s) ∧
      Tendsto e atTop atTop ∧
      ¬ IntegrableOn (fun s ↦ r s * (e s / ((2 / Real.pi) * s))) (Ioi (0 : ℝ)) volume := by
  refine ⟨fun s ↦ if 0 < s then Real.exp (-s) else 0, fun s ↦ s * Real.exp s, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hs_pos : 0 < s := hs
    simp [hs_pos, Real.exp_pos]
  · have hcongr : Set.EqOn (fun s : ℝ ↦ if 0 < s then Real.exp (-s) else 0)
        (fun s : ℝ ↦ Real.exp (-s)) (Ioi 0) := by
      intro s hs
      have hs_pos : 0 < s := hs
      simp [hs_pos]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    exact integral_exp_neg_Ioi_zero
  · intro s hs
    exact mul_nonneg (le_of_lt hs) (Real.exp_pos s).le
  · exact Filter.Tendsto.atTop_mul_atTop₀ tendsto_id Real.tendsto_exp_atTop
  · intro hint
    have hcongr : Set.EqOn
        (fun s : ℝ ↦ (if 0 < s then Real.exp (-s) else 0) *
          (s * Real.exp s / ((2 / Real.pi) * s)))
        (fun _ : ℝ ↦ Real.pi / 2) (Ioi 0) := by
      intro s hs
      have hs_pos : 0 < s := hs
      have hs_ne : s ≠ 0 := hs_pos.ne'
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ (h hs_pos).elim]
      have hexp : Real.exp (-s) * Real.exp s = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc Real.exp (-s) * (s * Real.exp s / ((2 / Real.pi) * s))
          = (Real.exp (-s) * Real.exp s) * (s / ((2 / Real.pi) * s)) := by ring
        _ = 1 * (s / ((2 / Real.pi) * s)) := by rw [hexp]
        _ = Real.pi / 2 := by field_simp
    have hconst : Integrable (fun _ : ℝ ↦ Real.pi / 2) (volume.restrict (Ioi (0 : ℝ))) :=
      (integrableOn_congr_fun hcongr measurableSet_Ioi).mp hint
    have hpi_half_ne : (Real.pi / 2 : ℝ) ≠ 0 := by positivity
    rcases MeasureTheory.integrable_const_iff.mp hconst with hzero | hfin
    · exact hpi_half_ne hzero
    · have hlt := hfin.measure_univ_lt_top
      rw [Measure.restrict_apply_univ, Real.volume_Ioi] at hlt
      exact lt_irrefl ⊤ hlt

/-- Logarithmic growth sufficiency for `GENCE` upper-bound convergence: if
`(‖vecSqrt ((2/π)•s)‖²)⁻¹` and `log(1 + ‖s‖) / ‖vecSqrt ((2/π)•s)‖²` are `μS`-integrable, then
any measurable nonnegative fiber error function `e` satisfying
`e s ≤ C * (1 + log(1 + ‖s‖))` `μS`-almost everywhere yields a `μS`-integrable `GENCE` ratio
`s ↦ e s / ‖vecSqrt ((2 / π) • s)‖²`. -/
theorem integrable_gence_ratio_of_sublinear_bound {n : ℕ}
    {μS : Measure (EuclideanSpace ℝ (Fin n))}
    {e : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (he_meas : AEStronglyMeasurable e μS)
    (he_nn : ∀ᵐ s ∂μS, 0 ≤ e s)
    (he_le : ∀ᵐ s ∂μS, e s ≤ C * (1 + Real.log (1 + ‖s‖)))
    (h_inv_int : Integrable (fun s ↦ (‖vecSqrt ((2 / Real.pi) • s)‖ ^ 2)⁻¹) μS)
    (h_log_int : Integrable
      (fun s ↦ Real.log (1 + ‖s‖) / ‖vecSqrt ((2 / Real.pi) • s)‖ ^ 2) μS) :
    Integrable (fun s ↦ e s / ‖vecSqrt ((2 / Real.pi) • s)‖ ^ 2) μS := by
  have hdom_int : Integrable
      (fun s ↦ max C 0 * ((‖vecSqrt ((2 / Real.pi) • s)‖ ^ 2)⁻¹ +
        Real.log (1 + ‖s‖) / ‖vecSqrt ((2 / Real.pi) • s)‖ ^ 2)) μS :=
    (h_inv_int.add h_log_int).const_mul (max C 0)
  have hmeas_div : AEStronglyMeasurable
      (fun s ↦ e s / ‖vecSqrt ((2 / Real.pi) • s)‖ ^ 2) μS :=
    (he_meas.mul h_inv_int.aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun s ↦ (div_eq_mul_inv (e s) _).symm)
  refine hdom_int.mono' hmeas_div ?_
  filter_upwards [he_nn, he_le] with s hnn hle
  set d := ‖vecSqrt ((2 / Real.pi) • s)‖ ^ 2
  have hd_nn : 0 ≤ d := sq_nonneg _
  have hlog_nn : 0 ≤ Real.log (1 + ‖s‖) :=
    Real.log_nonneg (by linarith [norm_nonneg s])
  have h1log_nn : 0 ≤ 1 + Real.log (1 + ‖s‖) := by linarith
  have he_le_max : e s ≤ max C 0 * (1 + Real.log (1 + ‖s‖)) :=
    hle.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) h1log_nn)
  rw [Real.norm_of_nonneg (div_nonneg hnn hd_nn)]
  calc e s / d
      ≤ (max C 0 * (1 + Real.log (1 + ‖s‖))) / d :=
        div_le_div_of_nonneg_right he_le_max hd_nn
    _ = max C 0 * (d⁻¹ + Real.log (1 + ‖s‖) / d) := by ring

end GenceEquivariantUpperBound

/-! ### Scalar `GENCE_sq` invariant lower bound (Theorem 5, Section 5.5) -/

section GenceSqScalarLowerBound

/-- Fiberwise variance / Jensen inequality for scalar regression residuals: for any probability
measure `μ`, variance scalar `s : ℝ`, and integrable squared residuals `(hμ x - f x)²` and
`(s - (hμ x - f x)²)²`, `(s - errReg μ f hμ)² ≤ ∫ x, (s - (hμ x - f x)²)² ∂μ`. -/
theorem sq_sub_fiberErrReg_le_integral_sq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (s : ℝ) (f hμ : X → ℝ)
    (h1 : Integrable (fun x ↦ (hμ x - f x) ^ 2) μ)
    (h2 : Integrable (fun x ↦ (s - (hμ x - f x) ^ 2) ^ 2) μ) :
    (s - errReg μ f hμ) ^ 2 ≤ ∫ x, (s - (hμ x - f x) ^ 2) ^ 2 ∂μ := by
  have herr : errReg μ f hμ = ∫ x, (hμ x - f x) ^ 2 ∂μ := by
    rw [errReg_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, sq_abs]
  set Z : X → ℝ := fun x ↦ s - (hμ x - f x) ^ 2
  set mZ : ℝ := s - errReg μ f hμ
  have hZ_int : Integrable Z μ := (integrable_const s).sub h1
  have hZ_mean : ∫ x, Z x ∂μ = mZ := by
    rw [integral_sub (integrable_const s) h1, integral_const, probReal_univ, one_smul]
    dsimp only [mZ]
    rw [herr]
  have h0 : 0 ≤ ∫ x, (Z x - mZ) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hcross_int : Integrable (fun x ↦ 2 * mZ * Z x) μ := hZ_int.const_mul (2 * mZ)
  have hdiff_int : Integrable (fun x ↦ Z x ^ 2 - 2 * mZ * Z x) μ := h2.sub hcross_int
  have hexpand : (fun x ↦ (Z x - mZ) ^ 2) =
      fun x ↦ (Z x ^ 2 - 2 * mZ * Z x) + mZ ^ 2 := by
    ext x; ring
  have hint_expand : ∫ x, (Z x - mZ) ^ 2 ∂μ = (∫ x, Z x ^ 2 ∂μ) - mZ ^ 2 := by
    calc ∫ x, (Z x - mZ) ^ 2 ∂μ
        = ∫ x, ((Z x ^ 2 - 2 * mZ * Z x) + mZ ^ 2) ∂μ := by rw [hexpand]
      _ = (∫ x, (Z x ^ 2 - 2 * mZ * Z x) ∂μ) + ∫ _ : X, mZ ^ 2 ∂μ :=
          integral_add hdiff_int (integrable_const (mZ ^ 2))
      _ = ((∫ x, Z x ^ 2 ∂μ) - ∫ x, 2 * mZ * Z x ∂μ) + mZ ^ 2 := by
          rw [integral_sub h2 hcross_int, integral_const, probReal_univ, one_smul]
      _ = (∫ x, Z x ^ 2 ∂μ) - mZ ^ 2 := by
          rw [integral_const_mul, hZ_mean]
          ring
  linarith

/-- Scalar `GENCE_sq` lower bound from a uniform fiberwise regression error floor `m`: if `μS` is
supported on `(0, ∞)` (`μS (Iic 0) = 0`), each fiber `κ s` (`s > 0`) is a probability measure with
`m ≤ errReg (κ s) f hμ`, and the `genceSqScalar` integrand is `μS`-integrable, then
`∫ s in Icc 0 m, (s - m)² / s² ∂μS ≤ genceSqScalar μS κ f hμ`. -/
theorem genceSqScalar_ge_integral_Icc_of_fiberErrReg_ge {X : Type*} [MeasurableSpace X]
    (μS : Measure ℝ) (hμS : μS (Iic 0) = 0)
    (κ : ℝ → Measure X) (f hμ : X → ℝ) (m : ℝ)
    (hκ_prob : ∀ s > 0, IsProbabilityMeasure (κ s))
    (hsq_int : ∀ s > 0, Integrable (fun x ↦ (hμ x - f x) ^ 2) (κ s))
    (hres_int : ∀ s > 0, Integrable (fun x ↦ (s - (hμ x - f x) ^ 2) ^ 2) (κ s))
    (herr_ge : ∀ s > 0, m ≤ errReg (κ s) f hμ)
    (hgence_int : Integrable
      (fun s ↦ (∫ x, (s - (hμ x - f x) ^ 2) ^ 2 ∂κ s) / s ^ 2) μS) :
    ∫ s in Icc 0 m, (s - m) ^ 2 / s ^ 2 ∂μS ≤ genceSqScalar μS κ f hμ := by
  rw [genceSqScalar_def]
  set F : ℝ → ℝ := fun s ↦ (∫ x, (s - (hμ x - f x) ^ 2) ^ 2 ∂κ s) / s ^ 2
  have hs_pos : ∀ᵐ s ∂μS, 0 < s := by
    rw [ae_iff]
    have hset : {s : ℝ | ¬ 0 < s} = Iic 0 := by ext s; simp
    rw [hset]
    exact hμS
  have hs_pos_Icc : ∀ᵐ s ∂μS.restrict (Icc 0 m), 0 < s := ae_restrict_of_ae hs_pos
  have hs_mem_Icc : ∀ᵐ s ∂μS.restrict (Icc 0 m), s ∈ Icc 0 m :=
    ae_restrict_mem measurableSet_Icc
  have hpt_le : ∀ᵐ s ∂μS.restrict (Icc 0 m), (s - m) ^ 2 / s ^ 2 ≤ F s := by
    filter_upwards [hs_pos_Icc, hs_mem_Icc] with s hs hmem
    have _ : IsProbabilityMeasure (κ s) := hκ_prob s hs
    have hm_le : m ≤ errReg (κ s) f hμ := herr_ge s hs
    have hs_le_m : s ≤ m := hmem.2
    have hsq_mono : (s - m) ^ 2 ≤ (s - errReg (κ s) f hμ) ^ 2 := by nlinarith
    have hjensen : (s - errReg (κ s) f hμ) ^ 2 ≤ ∫ x, (s - (hμ x - f x) ^ 2) ^ 2 ∂κ s :=
      sq_sub_fiberErrReg_le_integral_sq (κ s) s f hμ (hsq_int s hs) (hres_int s hs)
    exact div_le_div_of_nonneg_right (hsq_mono.trans hjensen) (sq_nonneg s)
  have hlhs_meas : Measurable fun s : ℝ ↦ (s - m) ^ 2 / s ^ 2 :=
    ((measurable_id.sub measurable_const).pow_const 2).div (measurable_id.pow_const 2)
  have hlhs_int : IntegrableOn (fun s ↦ (s - m) ^ 2 / s ^ 2) (Icc 0 m) μS := by
    refine hgence_int.integrableOn.mono' hlhs_meas.aestronglyMeasurable ?_
    filter_upwards [hpt_le] with s hs
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact hs
  calc ∫ s in Icc 0 m, (s - m) ^ 2 / s ^ 2 ∂μS
      ≤ ∫ s in Icc 0 m, F s ∂μS := integral_mono_ae hlhs_int hgence_int.integrableOn hpt_le
    _ ≤ ∫ s, F s ∂μS := MeasureTheory.setIntegral_le_integral hgence_int
        (Filter.Eventually.of_forall fun s ↦
          div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg s))

/-- Scalar `GENCE_sq` invariant lower bound: for any `G`-invariant scalar predictor `hμ : X → ℝ`
whose positive-variance fibers `s > 0` carry orbit decompositions with fiber orbit variance bounded
below by `m`, `∫ s in Icc 0 m, (s - m)² / s² ∂μS ≤ genceSqScalar μS κ f hμ`. -/
theorem genceSqScalar_ge_integral_Icc_of_invariant
    {G X : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X]
    (μS : Measure ℝ) (hμS : μS (Iic 0) = 0)
    (Fs : ℝ → Set X) (μXs νs : ℝ → Measure X) (μG : Measure G) [SFinite μG]
    (αs : ℝ → X → G → ℝ) (qs : ℝ → X → ℝ)
    (f hμ : X → ℝ) (hf_meas : Measurable f) (hh_meas : Measurable hμ)
    (hh_inv : IsInvariant G hμ) (m : ℝ)
    (hdec : ∀ s > 0, IsOrbitDecomposition G (Fs s) (μXs s) (νs s) μG (αs s))
    (hprob : ∀ s > 0,
      IsProbabilityMeasure ((μXs s).withDensity fun x ↦ ENNReal.ofReal (qs s x)))
    (hqs_meas : ∀ s > 0, Measurable (qs s))
    (hqs_nn : ∀ s > 0, ∀ x, 0 ≤ qs s x)
    (hf_int : ∀ s > 0, ∀ x,
      Integrable (fun z ↦ qs s z • f z) (orbitMeasure μG (αs s) x))
    (hf2_int : ∀ s > 0, ∀ x,
      Integrable (fun z ↦ qs s z * ‖f z‖ ^ 2) (orbitMeasure μG (αs s) x))
    (hqs_orb_int : ∀ s > 0, ∀ x, Integrable (qs s) (orbitMeasure μG (αs s) x))
    (herr_int : ∀ s > 0, Integrable (fun x ↦ qs s x * ‖hμ x - f x‖ ^ 2) (μXs s))
    (hres_int : ∀ s > 0, Integrable (fun x ↦ (s - (hμ x - f x) ^ 2) ^ 2)
      ((μXs s).withDensity fun x ↦ ENNReal.ofReal (qs s x)))
    (hm_le : ∀ s > 0, m ≤ ∫ x in Fs s, orbitDensity (orbitMeasure μG (αs s)) (qs s) x *
      orbitVariance (orbitMeasure μG (αs s)) (qs s) f x ∂νs s)
    (hgence_int : Integrable
      (fun s ↦ (∫ x, (s - (hμ x - f x) ^ 2) ^ 2
        ∂((μXs s).withDensity fun x ↦ ENNReal.ofReal (qs s x))) / s ^ 2) μS) :
    let κ := fun s ↦ (μXs s).withDensity fun x ↦ ENNReal.ofReal (qs s x)
    ∫ s in Icc 0 m, (s - m) ^ 2 / s ^ 2 ∂μS ≤ genceSqScalar μS κ f hμ := by
  intro κ
  have hsq_int : ∀ s > 0, Integrable (fun x ↦ (hμ x - f x) ^ 2) (κ s) := by
    intro s hs
    rw [integrable_withDensity_iff (hqs_meas s hs).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (herr_int s hs).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hqs_nn s hs x), Real.norm_eq_abs, sq_abs]
    ring
  have herr_ge : ∀ s > 0, m ≤ errReg (κ s) f hμ := by
    intro s hs
    refine (hm_le s hs).trans ?_
    exact @errReg_withDensity_ge_integral_orbitVariance G X ℝ _ _ _ _ _ _ _ _ _ _
      (Fs s) (μXs s) (νs s) μG _ (αs s) (hdec s hs) (qs s) (hqs_meas s hs) (hqs_nn s hs)
      f hμ hf_meas hh_meas hh_inv (hf_int s hs) (hf2_int s hs) (hqs_orb_int s hs) (herr_int s hs)
  exact genceSqScalar_ge_integral_Icc_of_fiberErrReg_ge μS hμS κ f hμ m hprob hsq_int hres_int
    herr_ge hgence_int

/-- If `f` is constant along the `G`-orbit of `x` (`∀ g, f (g • x) = f x`), then the orbit variance
`orbitVariance (orbitMeasure μG α) q f x` vanishes. -/
theorem orbitVariance_eq_zero_of_const_on_orbit
    {G X E : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {F : Set X} {μX ν : Measure X} {μG : Measure G} {α : X → G → ℝ}
    (hdec : IsOrbitDecomposition G F μX ν μG α)
    {q : X → ℝ} (hq_meas : Measurable q)
    {f : X → E} (hf_meas : Measurable f) {x : X}
    (hconst : ∀ g : G, f (g • x) = f x) :
    orbitVariance (orbitMeasure μG α) q f x = 0 := by
  by_cases hP : orbitDensity (orbitMeasure μG α) q x = 0
  · rw [orbitVariance_def, hP, inv_zero, zero_mul]
  · have hqf_meas : Measurable fun z : X ↦ q z • f z := hq_meas.smul hf_meas
    have hmean : orbitMean (orbitMeasure μG α) q f x = f x := by
      rw [orbitMean_def,
        integral_orbitMeasure (hdec.measurable_smul_left x) (hdec.measurable_weight_apply x)
          (hdec.weight_nonneg x) hqf_meas.aestronglyMeasurable]
      have hrew : (fun g : G ↦ α x g • (q (g • x) • f (g • x))) =
          fun g : G ↦ (q (g • x) * α x g) • f x := by
        ext g
        rw [hconst g, smul_smul, mul_comm]
      rw [hrew, integral_smul_const,
        ← integral_orbitMeasure_real (hdec.measurable_smul_left x)
          (hdec.measurable_weight_apply x) (hdec.weight_nonneg x) hq_meas.aestronglyMeasurable,
        ← orbitDensity_def, smul_smul, inv_mul_cancel₀ hP, one_smul]
    rw [orbitVariance_def, hmean]
    have hm_zero : Measurable fun z : X ↦ q z * ‖f x - f z‖ ^ 2 :=
      hq_meas.mul ((measurable_const.sub hf_meas).norm.pow_const 2)
    rw [integral_orbitMeasure_real (hdec.measurable_smul_left x) (hdec.measurable_weight_apply x)
        (hdec.weight_nonneg x) hm_zero.aestronglyMeasurable]
    have hint_zero : (fun g : G ↦ q (g • x) * ‖f x - f (g • x)‖ ^ 2 * α x g) = 0 := by
      ext g
      simp [hconst g]
    rw [hint_zero, Pi.zero_def, integral_zero, mul_zero]

/-- Vacuity characterization for the scalar `GENCE_sq` lower bound: for the canonical fiberwise
orbit-variance infimum `m = ⨅ s : Ioi (0 : ℝ), ∫_{F_s} q_s(Gx_s) 𝕍_{Gx_s}[f] dν_s`, if on some
positive-variance fiber `s₀ > 0` the ground truth `f` is constant along every orbit in `Fs s₀`,
then `m = 0` and when `μS (Iic 0) = 0` the lower-bound integral `∫ s in Icc 0 m, (s - m)² / s² ∂μS`
vanishes. -/
theorem genceSqScalar_lowerBound_eq_zero_of_const_on_orbit
    {G X E : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μS : Measure ℝ} (hμS : μS (Iic 0) = 0)
    {Fs : ℝ → Set X} {μXs νs : ℝ → Measure X} {μG : Measure G} {αs : ℝ → X → G → ℝ}
    {qs : ℝ → X → ℝ} (hqs_nn : ∀ s : Ioi (0 : ℝ), ∀ z, 0 ≤ qs s.1 z)
    {f : X → E} (hf_meas : Measurable f)
    {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hdec₀ : IsOrbitDecomposition G (Fs s₀) (μXs s₀) (νs s₀) μG (αs s₀))
    (hqs₀_meas : Measurable (qs s₀))
    (hconst : ∀ x ∈ Fs s₀, ∀ g : G, f (g • x) = f x) :
    let m := ⨅ s : Ioi (0 : ℝ), ∫ x in Fs s.1,
      orbitDensity (orbitMeasure μG (αs s.1)) (qs s.1) x *
        orbitVariance (orbitMeasure μG (αs s.1)) (qs s.1) f x ∂νs s.1
    m = 0 ∧ ∫ s in Icc 0 m, (s - m) ^ 2 / s ^ 2 ∂μS = 0 := by
  intro m
  have hterm_nn : ∀ s : Ioi (0 : ℝ), 0 ≤ ∫ x in Fs s.1,
      orbitDensity (orbitMeasure μG (αs s.1)) (qs s.1) x *
        orbitVariance (orbitMeasure μG (αs s.1)) (qs s.1) f x ∂νs s.1 :=
    fun s ↦ integral_nonneg fun x ↦ mul_nonneg
      (orbitDensity_nonneg _ (hqs_nn s) x) (orbitVariance_nonneg _ (hqs_nn s) f x)
  have hm_nn : 0 ≤ m := Real.iInf_nonneg hterm_nn
  have hint0 : ∫ x in Fs s₀, orbitDensity (orbitMeasure μG (αs s₀)) (qs s₀) x *
      orbitVariance (orbitMeasure μG (αs s₀)) (qs s₀) f x ∂νs s₀ = 0 := by
    have hae_mem : ∀ᵐ x ∂(νs s₀).restrict (Fs s₀), x ∈ Fs s₀ := by
      rw [hdec₀.restrict_eq_self]
      exact mem_ae_iff.mpr hdec₀.null_compl
    refine integral_eq_zero_of_ae (hae_mem.mono fun x hx ↦ ?_)
    dsimp only [Pi.zero_apply]
    rw [orbitVariance_eq_zero_of_const_on_orbit hdec₀ hqs₀_meas hf_meas (hconst x hx), mul_zero]
  have hm_le : m ≤ 0 :=
    (ciInf_le ⟨0, Set.forall_mem_range.mpr hterm_nn⟩ ⟨s₀, hs₀⟩).trans_eq hint0
  have hm_eq : m = 0 := le_antisymm hm_le hm_nn
  refine ⟨hm_eq, ?_⟩
  have hnull : μS (Icc 0 m) = 0 :=
    measure_mono_null (fun s hs ↦ hs.2.trans hm_le) hμS
  rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]

end GenceSqScalarLowerBound

/-! ### Aleatoric bleed bounds and `O(3)`/`SO(3)` vector-field regression (Section 6) -/

section AleatoricBleedAndVectorFields

/-- Aleatoric bleed is nonnegative for any measure `μ`. -/
theorem aleatoricBleed_nonneg {X E : Type*} [MeasurableSpace X] [SeminormedAddCommGroup E]
    (μ : Measure X) (f h : X → E) :
    0 ≤ aleatoricBleed μ f h := by
  rw [aleatoricBleed_def]
  exact errReg_nonneg μ f h

/-- Structural equivariant symmetry lower bound on `aleatoricBleed`: for any `ρY`-equivariant
aleatoric uncertainty predictor `h : X → E` against ground-truth dispersion `f : X → E`,
`aleatoricBleed` is bounded below by the equivariant orbit error functional. -/
theorem aleatoricBleed_withDensity_ge_equivariant_orbitBound
    {G X E : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : Set X} {μX ν : Measure X} {μG : Measure G} [SFinite μG] {α : X → G → ℝ}
    (hdec : IsOrbitDecomposition G F μX ν μG α)
    {ρY : G →* (E →L[ℝ] E)} {p : X → ℝ} (hp_meas : Measurable p) (hp_nn : ∀ x, 0 ≤ p x)
    {f h : X → E} (hf_meas : Measurable f) (hh_meas : Measurable h)
    (hh_eq : IsRepEquivariant ρY h)
    (hQ_int : ∀ x ∈ F, Integrable (fun g ↦ (p (g • x) * α x g) • ((ρY g).adjoint * ρY g)) μG)
    (hv_int : ∀ x ∈ F, Integrable (fun g ↦ (p (g • x) * α x g) • (ρY g).adjoint (f (g • x))) μG)
    (hf2_int : ∀ x ∈ F, Integrable (fun g ↦ p (g • x) * ‖f (g • x)‖ ^ 2 * α x g) μG)
    (hreg : ∀ x ∈ F, IsUnit (equivariantOrbitGram μG ρY p α x) ∨
      (fun g ↦ p (g • x) * α x g) =ᵐ[μG] 0)
    (hlb_int : IntegrableOn
      (fun x ↦ ∫ g, p (g • x) *
        ‖f (g • x) - ρY g (equivariantOrbitMean μG ρY p α f x)‖ ^ 2 * α x g ∂μG) F ν)
    (herr_int : Integrable (fun x ↦ p x * ‖h x - f x‖ ^ 2) μX) :
    ∫ x in F, (∫ g, p (g • x) *
        ‖f (g • x) - ρY g (equivariantOrbitMean μG ρY p α f x)‖ ^ 2 * α x g ∂μG) ∂ν ≤
      aleatoricBleed (μX.withDensity fun x ↦ ENNReal.ofReal (p x)) f h := by
  rw [aleatoricBleed_def]
  exact errReg_withDensity_ge_equivariant_orbitBound hdec hp_meas hp_nn hf_meas hh_meas hh_eq
    hQ_int hv_int hf2_int hreg hlb_int herr_int

/-- Structural invariant symmetry lower bound on `aleatoricBleed`: for any `G`-invariant aleatoric
uncertainty predictor `h : X → E` against ground-truth dispersion `f : X → E`, `aleatoricBleed` is
bounded below by the integrated orbit variance `∫_{x ∈ F} p(Gx) 𝕍_{Gx}[f] dν(x)`. -/
theorem aleatoricBleed_withDensity_ge_integral_orbitVariance
    {G X E : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {F : Set X} {μX ν : Measure X} {μG : Measure G} [SFinite μG] {α : X → G → ℝ}
    (hdec : IsOrbitDecomposition G F μX ν μG α)
    {q : X → ℝ} (hq_meas : Measurable q) (hq_nn : ∀ x, 0 ≤ q x)
    {f h : X → E} (hf_meas : Measurable f) (hh_meas : Measurable h) (hh_inv : IsInvariant G h)
    (hf_int : ∀ x, Integrable (fun z ↦ q z • f z) (orbitMeasure μG α x))
    (hf2_int : ∀ x, Integrable (fun z ↦ q z * ‖f z‖ ^ 2) (orbitMeasure μG α x))
    (hq_orb_int : ∀ x, Integrable q (orbitMeasure μG α x))
    (herr_int : Integrable (fun x ↦ q x * ‖h x - f x‖ ^ 2) μX) :
    ∫ x in F, orbitDensity (orbitMeasure μG α) q x *
        orbitVariance (orbitMeasure μG α) q f x ∂ν ≤
      aleatoricBleed (μX.withDensity fun x ↦ ENNReal.ofReal (q x)) f h := by
  rw [aleatoricBleed_def]
  exact errReg_withDensity_ge_integral_orbitVariance hdec hq_meas hq_nn hf_meas hh_meas hh_inv
    hf_int hf2_int hq_orb_int herr_int

/-- For deterministic ground-truth processes with identically zero aleatoric dispersion (`f = 0`),
`aleatoricBleed` reduces to the expected squared norm `∫ x, ‖h x‖² ∂μ` of predicted aleatoric
uncertainty. -/
theorem aleatoricBleed_zero_groundTruth {X E : Type*} [MeasurableSpace X]
    [SeminormedAddCommGroup E] (μ : Measure X) (h : X → E) :
    aleatoricBleed μ 0 h = ∫ x, ‖h x‖ ^ 2 ∂μ := by
  simp [aleatoricBleed_apply]

/-- Under Normal-Inverse-Gamma evidential regression `m : X → NormalInverseGammaPrior`, the scalar
aleatoric bleed against ground-truth dispersion `s : X → ℝ` equals
`∫ x, (β(x) / (α(x) - 1) - s(x))² ∂μ`. -/
theorem aleatoricBleed_evidential_eq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (s : X → ℝ) (m : X → NormalInverseGammaPrior) :
    aleatoricBleed μ s (fun x ↦ (m x).aleatoricUncertainty) =
      ∫ x, ((m x).β / ((m x).α - 1) - s x) ^ 2 ∂μ := by
  rw [aleatoricBleed_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [NormalInverseGammaPrior.aleatoricUncertainty_def, Real.norm_eq_abs, sq_abs]

/-- Vector-valued Normal-Inverse-Gamma evidential aleatoric bleed: for coordinatewise priors
`m : X → Fin n → NormalInverseGammaPrior` and ground-truth dispersion vector
`s : X → EuclideanSpace ℝ (Fin n)`, `aleatoricBleed` equals
`∫ x, ∑ i, (β_i(x) / (α_i(x) - 1) - s_i(x))² ∂μ`. -/
theorem aleatoricBleed_evidential_vec_eq {X : Type*} [MeasurableSpace X] {n : ℕ}
    (μ : Measure X) (s : X → EuclideanSpace ℝ (Fin n))
    (m : X → Fin n → NormalInverseGammaPrior) :
    aleatoricBleed μ s (fun x ↦ WithLp.toLp 2 fun i ↦ (m x i).aleatoricUncertainty) =
      ∫ x, (∑ i : Fin n, ((m x i).β / ((m x i).α - 1) - s x i) ^ 2) ∂μ := by
  rw [aleatoricBleed_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.sub_apply, WithLp.ofLp_toLp, NormalInverseGammaPrior.aleatoricUncertainty_def,
    Real.norm_eq_abs, sq_abs]

/-- Every orthogonal matrix `g : Matrix.orthogonalGroup ι ℝ` preserves the Euclidean `L²` norm on
`EuclideanSpace ℝ ι`. -/
theorem norm_smul_orthogonalGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Matrix.orthogonalGroup ι ℝ) (x : EuclideanSpace ℝ ι) :
    ‖g • x‖ = ‖x‖ := by
  have hg : g.1ᵀ * g.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (A := g.1)).1 g.2
  have hsq : ‖g • x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change (g.1.mulVec x.ofLp) ⬝ᵥ star (g.1.mulVec x.ofLp) = x.ofLp ⬝ᵥ star x.ofLp
    simp only [star_trivial]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hg, Matrix.vecMul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Every special orthogonal matrix `g : Matrix.specialOrthogonalGroup ι ℝ` preserves the Euclidean
`L²` norm on `EuclideanSpace ℝ ι`. -/
theorem norm_smul_specialOrthogonalGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Matrix.specialOrthogonalGroup ι ℝ) (x : EuclideanSpace ℝ ι) :
    ‖g • x‖ = ‖x‖ :=
  norm_smul_orthogonalGroup ⟨g.1, (Matrix.mem_specialOrthogonalGroup_iff.mp g.2).1⟩ x

/-- Counterclockwise `90°` planar rotation matrix in `ℝ³` around the `z`-axis fixing the `xy`-plane:
`Q = [[0, -1, 0], [1, 0, 0], [0, 0, 1]]`. -/
def rotZ90Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]]

/-- Definitional unfolding of `rotZ90Matrix`. -/
theorem rotZ90Matrix_def :
    rotZ90Matrix = Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]] := by rfl

@[simp]
theorem rotZ90Matrix_apply (i j : Fin 3) :
    rotZ90Matrix i j = ![![(0 : ℝ), -1, 0], ![1, 0, 0], ![0, 0, 1]] i j := by rfl

/-- `rotZ90Matrix` belongs to `SO(3)` (`Matrix.specialOrthogonalGroup (Fin 3) ℝ`). -/
theorem rotZ90Matrix_mem_specialOrthogonalGroup :
    rotZ90Matrix ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotZ90Matrix_apply, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [rotZ90Matrix_apply, Matrix.det_fin_three]

/-- Deterministic spiral vector field `f(x) = Q x` on `EuclideanSpace ℝ (Fin 3)` generated by the
`90°` rotation matrix `rotZ90Matrix`. -/
def spiralVectorField (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (rotZ90Matrix.mulVec x.ofLp)

/-- Definitional unfolding of `spiralVectorField`. -/
theorem spiralVectorField_def :
    spiralVectorField = fun x : EuclideanSpace ℝ (Fin 3) ↦
      WithLp.toLp 2 (rotZ90Matrix.mulVec x.ofLp) := by rfl

@[simp]
theorem spiralVectorField_apply (x : EuclideanSpace ℝ (Fin 3)) :
    spiralVectorField x = WithLp.toLp 2 (rotZ90Matrix.mulVec x.ofLp) := by rfl

/-- Indicator density `p(x) = 1_{x_2 = 0 ∧ ‖x‖ ≤ 1}(x)` supported on the unit disk in the
`xy`-plane of `ℝ³`. -/
noncomputable def planarDiskDensity (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  {z : EuclideanSpace ℝ (Fin 3) | z 2 = 0 ∧ ‖z‖ ≤ 1}.indicator 1 x

/-- Definitional unfolding of `planarDiskDensity`. -/
theorem planarDiskDensity_def :
    planarDiskDensity = fun x : EuclideanSpace ℝ (Fin 3) ↦
      {z : EuclideanSpace ℝ (Fin 3) | z 2 = 0 ∧ ‖z‖ ≤ 1}.indicator 1 x := by rfl

@[simp]
theorem planarDiskDensity_apply (x : EuclideanSpace ℝ (Fin 3)) :
    planarDiskDensity x =
      {z : EuclideanSpace ℝ (Fin 3) | z 2 = 0 ∧ ‖z‖ ≤ 1}.indicator 1 x := by rfl

private def rotX180SO3 : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Matrix.of ![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]], by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Matrix.det_fin_three]⟩

private def rotX90SO3 : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Matrix.of ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]], by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Matrix.det_fin_three]⟩

/-- The spiral vector field `f(x) = Q x` is not `SO(3)`-equivariant because rotations in `SO(3)` do
not commute with `rotZ90Matrix`. -/
theorem not_isEquivariant_specialOrthogonalGroup_spiralVectorField :
    ¬ IsEquivariant (Matrix.specialOrthogonalGroup (Fin 3) ℝ) spiralVectorField := by
  rw [isEquivariant_iff]
  intro heq
  let e0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) (heq rotX180SO3 e0)
  have hlhs : (spiralVectorField (rotX180SO3 • e0)) 1 = 1 := by
    change (rotZ90Matrix.mulVec (rotX180SO3.1.mulVec ![1, 0, 0])) 1 = 1
    simp [rotZ90Matrix, rotX180SO3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hrhs : (rotX180SO3 • spiralVectorField e0) 1 = -1 := by
    change (rotX180SO3.1.mulVec (rotZ90Matrix.mulVec ![1, 0, 0])) 1 = -1
    simp [rotZ90Matrix, rotX180SO3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  linarith

/-- On the planar `xy`-disk density `planarDiskDensity`, `spiralVectorField` exhibits pointwise
incorrect `SO(3)`-equivariance: a `180°` rotation about the `x`-axis keeps `e₀ = (1, 0, 0)` inside
the disk support while reversing the `y`-component of `spiralVectorField`. -/
theorem exists_isPointwiseIncorrectEquivariant_spiralVectorField :
    ∃ (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      IsPointwiseIncorrectEquivariant planarDiskDensity spiralVectorField g x := by
  let e0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  refine ⟨rotX180SO3, e0, ?_⟩
  rw [isPointwiseIncorrectEquivariant_iff]
  have he0_norm : ‖e0‖ ≤ 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp [e0]
    nlinarith [norm_nonneg e0]
  have hge0 : rotX180SO3 • e0 = e0 := by
    ext i
    fin_cases i <;>
      simp [e0, rotX180SO3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hp_e0 : planarDiskDensity e0 ≠ 0 := by
    rw [planarDiskDensity_apply, Set.indicator_of_mem]
    · exact one_ne_zero
    · exact ⟨rfl, he0_norm⟩
  have hp_ge0 : planarDiskDensity (rotX180SO3 • e0) ≠ 0 := by
    rwa [hge0]
  refine ⟨hp_e0, hp_ge0, fun hfeq ↦ ?_⟩
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hfeq
  have hlhs : (spiralVectorField (rotX180SO3 • e0)) 1 = 1 := by
    rw [hge0]
    change (rotZ90Matrix.mulVec ![1, 0, 0]) 1 = 1
    simp [rotZ90Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hrhs : (rotX180SO3 • spiralVectorField e0) 1 = -1 := by
    change (rotX180SO3.1.mulVec (rotZ90Matrix.mulVec ![1, 0, 0])) 1 = -1
    simp [rotZ90Matrix, rotX180SO3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  linarith

/-- On the planar `xy`-disk density `planarDiskDensity`, `SO(3)` also exhibits pointwise extrinsic
equivariance: a `90°` rotation about the `x`-axis maps `e₁ = (0, 1, 0)` out of the `xy`-plane to
`(0, 0, 1)` where `planarDiskDensity` vanishes. -/
theorem exists_isPointwiseExtrinsicEquivariant_planarDiskDensity :
    ∃ (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      IsPointwiseExtrinsicEquivariant planarDiskDensity g x := by
  let e1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  refine ⟨rotX90SO3, e1, ?_⟩
  rw [isPointwiseExtrinsicEquivariant_iff]
  have he1_norm : ‖e1‖ ≤ 1 := by
    have hsq : ‖e1‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp [e1]
    nlinarith [norm_nonneg e1]
  have hp_e1 : planarDiskDensity e1 ≠ 0 := by
    rw [planarDiskDensity_apply, Set.indicator_of_mem]
    · exact one_ne_zero
    · exact ⟨rfl, he1_norm⟩
  have hp_ge1 : planarDiskDensity (rotX90SO3 • e1) = 0 := by
    rw [planarDiskDensity_apply, Set.indicator_of_notMem]
    rintro ⟨hz2, _⟩
    have hz2_eq : (rotX90SO3 • e1) 2 = 1 := by
      change (rotX90SO3.1.mulVec ![0, 1, 0]) 2 = 1
      simp [rotX90SO3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linarith
  exact ⟨hp_e1, hp_ge1⟩

/-- Deterministic radial sinusoidal vector field `f(x) = -sin²(‖x‖) • x` on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def sinusoidalVectorField
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (-Real.sin ‖x‖ ^ 2) • x

/-- Definitional unfolding of `sinusoidalVectorField`. -/
theorem sinusoidalVectorField_def :
    sinusoidalVectorField = fun x : EuclideanSpace ℝ (Fin 3) ↦ (-Real.sin ‖x‖ ^ 2) • x := by
  rfl

@[simp]
theorem sinusoidalVectorField_apply (x : EuclideanSpace ℝ (Fin 3)) :
    sinusoidalVectorField x = (-Real.sin ‖x‖ ^ 2) • x := by rfl

/-- Because orthogonal transformations preserve `‖x‖` and commute with real scalar multiplication,
`sinusoidalVectorField` is `O(3)`-equivariant. -/
theorem isEquivariant_orthogonalGroup_sinusoidalVectorField :
    IsEquivariant (Matrix.orthogonalGroup (Fin 3) ℝ) sinusoidalVectorField := by
  rw [isEquivariant_iff]
  intro g x
  rw [sinusoidalVectorField_apply, sinusoidalVectorField_apply, norm_smul_orthogonalGroup]
  exact (smul_comm g (-Real.sin ‖x‖ ^ 2) x).symm

/-- `sinusoidalVectorField` is `SO(3)`-equivariant. -/
theorem isEquivariant_specialOrthogonalGroup_sinusoidalVectorField :
    IsEquivariant (Matrix.specialOrthogonalGroup (Fin 3) ℝ) sinusoidalVectorField := by
  rw [isEquivariant_iff]
  intro g x
  rw [sinusoidalVectorField_apply, sinusoidalVectorField_apply, norm_smul_specialOrthogonalGroup]
  exact (smul_comm g (-Real.sin ‖x‖ ^ 2) x).symm

/-- For any `O(3)`-invariant input density `p` on `EuclideanSpace ℝ (Fin 3)`,
`sinusoidalVectorField` satisfies global `HasCorrectEquivariance` under `O(3)`. -/
theorem hasCorrectEquivariance_orthogonalGroup_sinusoidalVectorField
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp : IsInvariant (Matrix.orthogonalGroup (Fin 3) ℝ) p) :
    HasCorrectEquivariance (Matrix.orthogonalGroup (Fin 3) ℝ) p sinusoidalVectorField := by
  rw [hasCorrectEquivariance_iff]
  intro g x hx
  rw [isPointwiseCorrectEquivariant_iff]
  refine ⟨hx, ?_, isEquivariant_iff.mp isEquivariant_orthogonalGroup_sinusoidalVectorField g x⟩
  rwa [isInvariant_iff.mp hp g x]

end AleatoricBleedAndVectorFields

end Papers.arxiv_2510_21691
