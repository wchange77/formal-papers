module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideitsu Hino, "Projective Maximum Entropy:
   Universality and Acceptance-Region Calibration", arXiv:2607.16547v1,
   https://arxiv.org/abs/2607.16547. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import TauCeti.Probability.Distributions.MultivariateT.PDF

import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.MeasureTheory.Integral.Bochner.Affine
import TauCeti.MeasureTheory.Integral.Radial

/-!
# Euclidean Beta Integrals, $q$-Gaussian and Student-$t$ Densities, and Calibration Identities

This module formalizes the parametric candidate densities, Euclidean Beta and Student-$t$ integral
evaluations, moment and covariance identities, $(1 + \gamma)$-power integrability properties,
support and closure-of-support characterizations, and acceptance-region calibration constant
identities for `arXiv:2607.16547v1` under standard Lean axioms:

1. **Positive-deformation $q$-Gaussian parameters and density**: the slope parameter
   `qGaussianSlope` ($a_{\gamma,d}$), normalizing factor `qGaussianConst` ($A_{\gamma,d}$),
   squared support radius `qGaussianRadiusSq` ($R_\gamma^2$), and compactly supported density
   `qGaussianPDF` ($p_\gamma(x; \mu, V)$ for $\gamma > 0$), together with positivity, continuity,
   support, closure-of-support, and compact-support properties.
2. **Euclidean Beta integrals and $q$-Gaussian moments**: polar-coordinate Beta evaluations on
   balls (`setIntegral_ball_one_sub_norm_sq_rpow`) and on $\mathbb{R}^d$
   (`integral_one_sub_norm_sq_pos_rpow`, `integral_norm_sq_mul_one_sub_norm_sq_pos_rpow`),
   followed by whitening via `CFC.sqrt V` to establish unit total mass, mean $\mu$, covariance
   matrix $V$, expected squared Mahalanobis distance $d$, and $(1 + \gamma)$-power integrability
   of `qGaussianPDF`.
3. **Negative-deformation Student-$t$ parameters, density, and moments**: the degrees-of-freedom
   map `studentDoF` ($\nu = -2/\gamma - d$), density `studentMaxEntPDF`, two-branch wrapper
   `meanCovMaxEntPDF`, exact identification with `TauCeti.Probability.multivariateTPDFReal` at
   covariance-matched scale $((\nu - 2)/\nu) V$, and resulting positivity, normalization, mean
   $\mu$, covariance $V$, Mahalanobis expectation $d$, and $(1 + \gamma)$-power integrability.
4. **Acceptance-region calibration parameters and constant identity**: `calibratedGamma`
   ($\gamma_R$), `calibratedAlpha` ($\alpha_R$), `calibratedConst` ($C_{d,R}$),
   `acceptanceEllipsoid` ($A_{\mu,V}(R)$), `calibratedRefPDF` ($q_R(x; \mu, V)$), the algebraic
   transformation $A_{\gamma_R,d} = C_{d,R}$, the identity $q_R = p_{\gamma_R}$, and endogenous
   generation of the acceptance ellipsoid $\overline{\mathrm{supp}(q_R)} = A_{\mu,V}(R)$.

## Main declarations

* `Papers.arxiv_2607_16547.qGaussianSlope`, `Papers.arxiv_2607_16547.qGaussianConst`,
  `Papers.arxiv_2607_16547.qGaussianRadiusSq`, `Papers.arxiv_2607_16547.qGaussianPDF`,
  `Papers.arxiv_2607_16547.continuous_qGaussianPDF`,
  `Papers.arxiv_2607_16547.support_qGaussianPDF`,
  `Papers.arxiv_2607_16547.closure_support_qGaussianPDF`,
  `Papers.arxiv_2607_16547.hasCompactSupport_qGaussianPDF`.
* `Papers.arxiv_2607_16547.setIntegral_ball_one_sub_norm_sq_rpow`,
  `Papers.arxiv_2607_16547.setIntegral_ball_norm_sq_mul_one_sub_norm_sq_rpow`,
  `Papers.arxiv_2607_16547.integral_one_sub_norm_sq_pos_rpow`,
  `Papers.arxiv_2607_16547.integral_norm_sq_mul_one_sub_norm_sq_pos_rpow`,
  `Papers.arxiv_2607_16547.integral_qGaussianPDF_eq_one`,
  `Papers.arxiv_2607_16547.integrable_qGaussianPDF`,
  `Papers.arxiv_2607_16547.integrable_norm_sq_mul_qGaussianPDF`,
  `Papers.arxiv_2607_16547.integral_smul_qGaussianPDF_eq_mean`,
  `Papers.arxiv_2607_16547.integral_cov_qGaussianPDF`,
  `Papers.arxiv_2607_16547.integral_mahalanobisSq_mul_qGaussianPDF`,
  `Papers.arxiv_2607_16547.integrable_rpow_qGaussianPDF`.
* `Papers.arxiv_2607_16547.studentDoF`, `Papers.arxiv_2607_16547.two_lt_studentDoF_iff`,
  `Papers.arxiv_2607_16547.studentMaxEntPDF`, `Papers.arxiv_2607_16547.meanCovMaxEntPDF`,
  `Papers.arxiv_2607_16547.studentMaxEntPDF_eq_multivariateTPDFReal`,
  `Papers.arxiv_2607_16547.studentMaxEntPDF_pos`,
  `Papers.arxiv_2607_16547.integrable_studentMaxEntPDF`,
  `Papers.arxiv_2607_16547.integral_studentMaxEntPDF_eq_one`,
  `Papers.arxiv_2607_16547.integrable_norm_sq_mul_studentMaxEntPDF`,
  `Papers.arxiv_2607_16547.integral_smul_studentMaxEntPDF_eq_mean`,
  `Papers.arxiv_2607_16547.integral_cov_studentMaxEntPDF`,
  `Papers.arxiv_2607_16547.integral_mahalanobisSq_mul_studentMaxEntPDF`,
  `Papers.arxiv_2607_16547.integrable_rpow_studentMaxEntPDF`.
* `Papers.arxiv_2607_16547.calibratedGamma`, `Papers.arxiv_2607_16547.calibratedAlpha`,
  `Papers.arxiv_2607_16547.calibratedConst`, `Papers.arxiv_2607_16547.acceptanceEllipsoid`,
  `Papers.arxiv_2607_16547.calibratedRefPDF`,
  `Papers.arxiv_2607_16547.qGaussianRadiusSq_calibratedGamma`,
  `Papers.arxiv_2607_16547.qGaussianRadiusSq_eq_iff`,
  `Papers.arxiv_2607_16547.qGaussianSlope_calibratedGamma`,
  `Papers.arxiv_2607_16547.qGaussianConst_calibratedGamma`,
  `Papers.arxiv_2607_16547.calibratedRefPDF_eq_qGaussianPDF`,
  `Papers.arxiv_2607_16547.closure_support_calibratedRefPDF`.

## Source correspondence

Corresponds to `projective_MaxEnt_arXiv.tex`:
* Section 5, Theorem 3 (`projective_MaxEnt_arXiv.tex:451-514`):
  - Eq. (14) (`projective_MaxEnt_arXiv.tex:468-474`): `qGaussianPDF`, `meanCovMaxEntPDF_of_pos`.
  - Eq. (15) (`projective_MaxEnt_arXiv.tex:476-479`): `qGaussianSlope`.
  - Eq. (16) (`projective_MaxEnt_arXiv.tex:480-486`): `qGaussianConst`.
  - Eq. (17) (`projective_MaxEnt_arXiv.tex:488-495`): `qGaussianRadiusSq`, `support_qGaussianPDF`,
    `closure_support_qGaussianPDF`.
  - Eq. (18) (`projective_MaxEnt_arXiv.tex:500-507`): `studentMaxEntPDF`, `meanCovMaxEntPDF_of_neg`,
    `studentMaxEntPDF_eq_multivariateTPDFReal`.
  - Eq. (19) (`projective_MaxEnt_arXiv.tex:509-512`): `studentDoF`, `two_lt_studentDoF_iff`.
* Section 6, Theorem 4 (`projective_MaxEnt_arXiv.tex:522-560`):
  - Eq. (20) (`projective_MaxEnt_arXiv.tex:528-533`): `calibratedGamma`, `calibratedAlpha`,
    `calibratedGamma_pos`, `calibratedAlpha_pos`, `inv_calibratedGamma_eq_calibratedAlpha`,
    `qGaussianRadiusSq_eq_iff`.
  - Eq. (21) (`projective_MaxEnt_arXiv.tex:540-546`): `acceptanceEllipsoid`, `calibratedRefPDF`,
    `calibratedRefPDF_eq_qGaussianPDF`, `closure_support_calibratedRefPDF`.
  - Eq. (22) (`projective_MaxEnt_arXiv.tex:548-554`): `calibratedConst`,
    `qGaussianConst_calibratedGamma`.
* Appendix A.1 (`projective_MaxEnt_arXiv.tex:721-756`):
  - Eq. (26) (`projective_MaxEnt_arXiv.tex:728-737`): `setIntegral_ball_one_sub_norm_sq_rpow`,
    `integral_one_sub_norm_sq_pos_rpow`, `integral_qGaussianPDF_eq_one`.
  - Eq. (27) (`projective_MaxEnt_arXiv.tex:744-749`):
    `integral_norm_sq_mul_one_sub_norm_sq_pos_rpow`, `integral_smul_qGaussianPDF_eq_mean`,
    `integral_cov_qGaussianPDF`, `integral_mahalanobisSq_mul_qGaussianPDF`,
    `integrable_rpow_qGaussianPDF`.
* Appendix A.3 (`projective_MaxEnt_arXiv.tex:784-818`):
  - Normalization, moments, covariance, and $(1 + \gamma)$-power integrability of
    `studentMaxEntPDF`: `integral_studentMaxEntPDF_eq_one`,
    `integral_smul_studentMaxEntPDF_eq_mean`, `integral_cov_studentMaxEntPDF`,
    `integral_mahalanobisSq_mul_studentMaxEntPDF`, `integrable_rpow_studentMaxEntPDF`.
* Appendix A.4 (`projective_MaxEnt_arXiv.tex:819-839`):
  - `qGaussianSlope_calibratedGamma`, `qGaussianConst_calibratedGamma`.
-/

public section

noncomputable section

open MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_16547

/-! ### 1. Positive-Deformation $q$-Gaussian Parameters, Density, and Support -/

/-- The positive-deformation quadratic slope parameter
$a_{\gamma,d} = \gamma / (2 + \gamma (d + 2))$. -/
@[expose] def qGaussianSlope (γ : ℝ) (d : ℕ) : ℝ :=
  γ / (2 + γ * ((d : ℝ) + 2))

/-- Unfolding lemma for `qGaussianSlope`. -/
theorem qGaussianSlope_def (γ : ℝ) (d : ℕ) :
    qGaussianSlope γ d = γ / (2 + γ * ((d : ℝ) + 2)) := rfl

/-- The positive-deformation normalizing factor
$A_{\gamma,d} = a_{\gamma,d}^{d/2} \Gamma(1 + \gamma^{-1} + d/2) /
  (\pi^{d/2} \Gamma(1 + \gamma^{-1}))$. -/
@[expose] def qGaussianConst (γ : ℝ) (d : ℕ) : ℝ :=
  (qGaussianSlope γ d) ^ ((d : ℝ) / 2) * Real.Gamma (1 + γ⁻¹ + (d : ℝ) / 2) /
    (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (1 + γ⁻¹))

/-- Unfolding lemma for `qGaussianConst`. -/
theorem qGaussianConst_def (γ : ℝ) (d : ℕ) :
    qGaussianConst γ d =
      (qGaussianSlope γ d) ^ ((d : ℝ) / 2) * Real.Gamma (1 + γ⁻¹ + (d : ℝ) / 2) /
        (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (1 + γ⁻¹)) := rfl

/-- The squared Mahalanobis support radius $R_\gamma^2 = d + 2 + 2 / \gamma$ of the positive
deformation branch. -/
@[expose] def qGaussianRadiusSq (γ : ℝ) (d : ℕ) : ℝ :=
  (d : ℝ) + 2 + 2 / γ

/-- Unfolding lemma for `qGaussianRadiusSq`. -/
theorem qGaussianRadiusSq_def (γ : ℝ) (d : ℕ) :
    qGaussianRadiusSq γ d = (d : ℝ) + 2 + 2 / γ := rfl

/-- The compactly supported positive-deformation $q$-Gaussian probability density
$p_\gamma(x; \mu, V) = (A_{\gamma,d} / \sqrt{\det V}) (1 - a_{\gamma,d} Q_{\mu,V}(x))_+^{1/\gamma}$
on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def qGaussianPDF {d : ℕ} (γ : ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (qGaussianConst γ d / Real.sqrt V.det) *
    (max (1 - qGaussianSlope γ d * ProbabilityTheory.mahalanobisSq μ V x) 0) ^ (1 / γ)

/-- Unfolding lemma for `qGaussianPDF`. -/
theorem qGaussianPDF_def {d : ℕ} (γ : ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    qGaussianPDF γ μ V x =
      (qGaussianConst γ d / Real.sqrt V.det) *
        (max (1 - qGaussianSlope γ d * ProbabilityTheory.mahalanobisSq μ V x) 0) ^ (1 / γ) := rfl

/-- For `0 < γ`, the slope parameter `qGaussianSlope γ d` is strictly positive. -/
theorem qGaussianSlope_pos {γ : ℝ} (hγ : 0 < γ) (d : ℕ) : 0 < qGaussianSlope γ d := by
  rw [qGaussianSlope_def]
  positivity

/-- For `0 < γ`, the normalizing constant `qGaussianConst γ d` is strictly positive. -/
theorem qGaussianConst_pos {γ : ℝ} (hγ : 0 < γ) (d : ℕ) : 0 < qGaussianConst γ d := by
  have ha : 0 < qGaussianSlope γ d := qGaussianSlope_pos hγ d
  have h1 : 0 < 1 + γ⁻¹ := by positivity
  have h2 : 0 < 1 + γ⁻¹ + (d : ℝ) / 2 := by positivity
  have hG1 : 0 < Real.Gamma (1 + γ⁻¹) := Real.Gamma_pos_of_pos h1
  have hG2 : 0 < Real.Gamma (1 + γ⁻¹ + (d : ℝ) / 2) := Real.Gamma_pos_of_pos h2
  rw [qGaussianConst_def]
  positivity

/-- For `0 < γ`, the squared support radius `qGaussianRadiusSq γ d` is strictly positive. -/
theorem qGaussianRadiusSq_pos {γ : ℝ} (hγ : 0 < γ) (d : ℕ) : 0 < qGaussianRadiusSq γ d := by
  rw [qGaussianRadiusSq_def]
  positivity

/-- For `0 < γ`, `qGaussianSlope γ d` and `qGaussianRadiusSq γ d` are reciprocals. -/
theorem qGaussianSlope_mul_qGaussianRadiusSq {γ : ℝ} (hγ : 0 < γ) (d : ℕ) :
    qGaussianSlope γ d * qGaussianRadiusSq γ d = 1 := by
  have hden : 2 + γ * ((d : ℝ) + 2) ≠ 0 := by positivity
  rw [qGaussianSlope_def, qGaussianRadiusSq_def]
  field_simp [hγ.ne', hden]
  ring

/-- Expresses `2 * qGaussianSlope γ d * (1 / γ + 1 + d / 2) = 1` for `0 < γ`. -/
theorem two_mul_qGaussianSlope_mul_add {γ : ℝ} (hγ : 0 < γ) (d : ℕ) :
    2 * qGaussianSlope γ d * (1 / γ + 1 + (d : ℝ) / 2) = 1 := by
  have hden : 2 + γ * ((d : ℝ) + 2) ≠ 0 := by positivity
  rw [qGaussianSlope_def]
  field_simp [hγ.ne', hden]
  ring

/-- For `0 < γ`, `qGaussianPDF γ μ V` is nonnegative everywhere. -/
theorem qGaussianPDF_nonneg {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (μ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ qGaussianPDF γ μ V x := by
  have hA : 0 < qGaussianConst γ d := qGaussianConst_pos hγ d
  rw [qGaussianPDF_def]
  positivity

/-- Continuity of `mahalanobisSq μ V` on finite-dimensional `EuclideanSpace ℝ (Fin d)`. -/
private lemma continuous_mahalanobisSq {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (ProbabilityTheory.mahalanobisSq μ V) := by
  have hlin : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ V⁻¹.toEuclideanLin (x - μ)) :=
    V⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  rw [funext (mahalanobisSq_def μ V)]
  exact (continuous_id.sub continuous_const).inner hlin

/-- For `0 < γ`, the density `qGaussianPDF γ μ V` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_qGaussianPDF {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (μ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (qGaussianPDF γ μ V) := by
  have hbase : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      max (1 - qGaussianSlope γ d * ProbabilityTheory.mahalanobisSq μ V x) 0) :=
    (continuous_const.sub (continuous_const.mul (continuous_mahalanobisSq μ V))).max
      continuous_const
  have hrpow : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      (max (1 - qGaussianSlope γ d * ProbabilityTheory.mahalanobisSq μ V x) 0) ^ (1 / γ)) :=
    hbase.rpow_const fun _ ↦ Or.inr (by positivity)
  rw [funext (qGaussianPDF_def γ μ V)]
  exact continuous_const.mul hrpow

/-! ### Whitening Equivalence via `CFC.sqrt V` -/

private lemma posDef_cfcSqrt {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    (CFC.sqrt V).PosDef := by
  have hpsd : (CFC.sqrt V).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V)
  have hsq : CFC.sqrt V * CFC.sqrt V = V := CFC.sqrt_mul_sqrt_self V hV.posSemidef.nonneg
  refine hpsd.posDef_iff_det_ne_zero.mpr fun h ↦ ?_
  have hp := hV.det_pos
  rw [← hsq, Matrix.det_mul, h, mul_zero] at hp
  exact lt_irrefl 0 hp

private lemma isSymm_cfcSqrt {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    (CFC.sqrt V).IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (posDef_cfcSqrt hV).isHermitian.eq

private lemma det_cfcSqrt_eq_sqrt_det {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    (CFC.sqrt V).det = Real.sqrt V.det := by
  have hpos : 0 < (CFC.sqrt V).det := (posDef_cfcSqrt hV).det_pos
  have hsq : (CFC.sqrt V).det * (CFC.sqrt V).det = V.det := by
    rw [← Matrix.det_mul, CFC.sqrt_mul_sqrt_self V hV.posSemidef.nonneg]
  rw [← hsq, Real.sqrt_mul_self hpos.le]

private def whitenCLE {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (CFC.sqrt V).toEuclideanCLE (posDef_cfcSqrt hV).det_pos.ne'

private lemma abs_det_whitenCLE {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    |LinearMap.det (whitenCLE hV : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| =
      Real.sqrt V.det := by
  rw [whitenCLE, Matrix.det_toEuclideanCLE, det_cfcSqrt_eq_sqrt_det hV,
    abs_of_pos (Real.sqrt_pos.mpr hV.det_pos)]

private lemma mahalanobisSq_eq_norm_sq_whitenCLE_symm {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : V.PosDef) (μ x : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.mahalanobisSq μ V x = ‖(whitenCLE hV).symm (x - μ)‖ ^ 2 := by
  rw [mahalanobisSq_eq_mahalanobisForm, mahalanobisForm_eq_norm_sq_inv_cfcSqrt hV, whitenCLE,
    Matrix.toEuclideanCLE_symm_apply]

private lemma mahalanobisSq_add_whitenCLE {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : V.PosDef) (μ z : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.mahalanobisSq μ V (μ + whitenCLE hV z) = ‖z‖ ^ 2 := by
  rw [mahalanobisSq_eq_norm_sq_whitenCLE_symm hV, add_sub_cancel_left,
    ContinuousLinearEquiv.symm_apply_apply]

private lemma image_add_whitenCLE_univ {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    (μ : EuclideanSpace ℝ (Fin d)) :
    (fun z ↦ μ + whitenCLE hV z) '' (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = Set.univ := by
  ext x
  refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨(whitenCLE hV).symm (x - μ), trivial, ?_⟩⟩
  simp

private lemma integral_whiten {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) (μ : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → E) :
    ∫ x, f x = ∫ z, Real.sqrt V.det • f (μ + whitenCLE hV z) := by
  have h := ContinuousLinearEquiv.integral_image_affine (whitenCLE hV) μ f Set.univ volume
  rw [image_add_whitenCLE_univ hV μ, setIntegral_univ, setIntegral_univ, abs_det_whitenCLE hV] at h
  exact h

private lemma sqrt_det_mul_qGaussianPDF_whiten {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : V.PosDef) (γ : ℝ) (μ z : EuclideanSpace ℝ (Fin d)) :
    Real.sqrt V.det * qGaussianPDF γ μ V (μ + whitenCLE hV z) =
      qGaussianConst γ d * (max (1 - qGaussianSlope γ d * ‖z‖ ^ 2) 0) ^ (1 / γ) := by
  have hdet : Real.sqrt V.det ≠ 0 := (Real.sqrt_pos.mpr hV.det_pos).ne'
  rw [qGaussianPDF_def, mahalanobisSq_add_whitenCLE hV]
  field_simp [hdet]

/-- For `0 < γ` and positive definite `V`, the open support of `qGaussianPDF γ μ V` is the open
Mahalanobis ellipsoid `{x | mahalanobisSq μ V x < qGaussianRadiusSq γ d}`. -/
theorem support_qGaussianPDF {d : ℕ} {γ : ℝ} (hγ : 0 < γ) {μ : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    Function.support (qGaussianPDF γ μ V) =
      {x | ProbabilityTheory.mahalanobisSq μ V x < qGaussianRadiusSq γ d} := by
  have hcoef : qGaussianConst γ d / Real.sqrt V.det ≠ 0 :=
    div_ne_zero (qGaussianConst_pos hγ d).ne' (Real.sqrt_pos.mpr hV.det_pos).ne'
  have ha : 0 < qGaussianSlope γ d := qGaussianSlope_pos hγ d
  have hmul : qGaussianSlope γ d * qGaussianRadiusSq γ d = 1 :=
    qGaussianSlope_mul_qGaussianRadiusSq hγ d
  have hexp : (1 : ℝ) / γ ≠ 0 := one_div_ne_zero hγ.ne'
  ext x
  simp only [Function.mem_support, Set.mem_ofPred_eq, qGaussianPDF_def, mul_ne_zero_iff]
  constructor
  · rintro ⟨_, hpow⟩
    have hmax : max (1 - qGaussianSlope γ d * ProbabilityTheory.mahalanobisSq μ V x) 0 ≠ 0 :=
      fun h0 ↦ hpow (by rw [h0, Real.zero_rpow hexp])
    have hpos : 0 < 1 - qGaussianSlope γ d * ProbabilityTheory.mahalanobisSq μ V x := by
      by_contra hle
      push Not at hle
      exact hmax (max_eq_right hle)
    have hlt : qGaussianSlope γ d * ProbabilityTheory.mahalanobisSq μ V x <
        qGaussianSlope γ d * qGaussianRadiusSq γ d := by linarith
    exact lt_of_mul_lt_mul_left hlt ha.le
  · intro hlt
    have hlt' : qGaussianSlope γ d * ProbabilityTheory.mahalanobisSq μ V x < 1 := by
      calc
        qGaussianSlope γ d * ProbabilityTheory.mahalanobisSq μ V x <
            qGaussianSlope γ d * qGaussianRadiusSq γ d := mul_lt_mul_of_pos_left hlt ha
        _ = 1 := hmul
    have hpos : 0 < max (1 - qGaussianSlope γ d * ProbabilityTheory.mahalanobisSq μ V x) 0 :=
      lt_max_of_lt_left (sub_pos.mpr hlt')
    exact ⟨hcoef, (Real.rpow_pos_of_pos hpos _).ne'⟩

/-- For `0 < γ` and positive definite `V`, the closure of the support of `qGaussianPDF γ μ V` is
the closed Mahalanobis ellipsoid `{x | mahalanobisSq μ V x ≤ qGaussianRadiusSq γ d}`. -/
theorem closure_support_qGaussianPDF {d : ℕ} {γ : ℝ} (hγ : 0 < γ) {μ : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    closure (Function.support (qGaussianPDF γ μ V)) =
      {x | ProbabilityTheory.mahalanobisSq μ V x ≤ qGaussianRadiusSq γ d} := by
  let R := Real.sqrt (qGaussianRadiusSq γ d)
  have hR2 : 0 < qGaussianRadiusSq γ d := qGaussianRadiusSq_pos hγ d
  have hR : 0 < R := Real.sqrt_pos.mpr hR2
  let φ : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    (Homeomorph.subRight μ).trans (whitenCLE hV).symm.toHomeomorph
  have hφ (x : EuclideanSpace ℝ (Fin d)) : φ x = (whitenCLE hV).symm (x - μ) := rfl
  have hopen : {x | ProbabilityTheory.mahalanobisSq μ V x < qGaussianRadiusSq γ d} =
      φ ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_ball_zero_iff, hφ,
      mahalanobisSq_eq_norm_sq_whitenCLE_symm hV]
    constructor
    · intro h
      have h1 : Real.sqrt (‖(whitenCLE hV).symm (x - μ)‖ ^ 2) < R :=
        Real.sqrt_lt_sqrt (sq_nonneg _) h
      rwa [Real.sqrt_sq (norm_nonneg _)] at h1
    · intro h
      have hsq : ‖(whitenCLE hV).symm (x - μ)‖ ^ 2 < R ^ 2 :=
        pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt hR2.le] at hsq
  have hclosed : {x | ProbabilityTheory.mahalanobisSq μ V x ≤ qGaussianRadiusSq γ d} =
      φ ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_closedBall_zero_iff, hφ,
      mahalanobisSq_eq_norm_sq_whitenCLE_symm hV]
    constructor
    · intro h
      have h1 : Real.sqrt (‖(whitenCLE hV).symm (x - μ)‖ ^ 2) ≤ R := Real.sqrt_le_sqrt h
      rwa [Real.sqrt_sq (norm_nonneg _)] at h1
    · intro h
      have hsq : ‖(whitenCLE hV).symm (x - μ)‖ ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
      rwa [Real.sq_sqrt hR2.le] at hsq
  rw [support_qGaussianPDF hγ hV, hopen, ← φ.preimage_closure, closure_ball 0 hR.ne', hclosed]

/-- For `0 < γ` and positive definite `V`, `qGaussianPDF γ μ V` has compact support. -/
theorem hasCompactSupport_qGaussianPDF {d : ℕ} {γ : ℝ} (hγ : 0 < γ) {μ : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    HasCompactSupport (qGaussianPDF γ μ V) := by
  rw [HasCompactSupport, tsupport, closure_support_qGaussianPDF hγ hV]
  let R := Real.sqrt (qGaussianRadiusSq γ d)
  have hR2 : 0 ≤ qGaussianRadiusSq γ d := (qGaussianRadiusSq_pos hγ d).le
  have hsub : {x | ProbabilityTheory.mahalanobisSq μ V x ≤ qGaussianRadiusSq γ d} =
      (fun z ↦ μ + whitenCLE hV z) '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, mem_closedBall_zero_iff]
    constructor
    · intro hx
      refine ⟨(whitenCLE hV).symm (x - μ), ?_, by simp⟩
      rw [mahalanobisSq_eq_norm_sq_whitenCLE_symm hV] at hx
      have h1 : Real.sqrt (‖(whitenCLE hV).symm (x - μ)‖ ^ 2) ≤ R := Real.sqrt_le_sqrt hx
      rwa [Real.sqrt_sq (norm_nonneg _)] at h1
    · rintro ⟨z, hz, rfl⟩
      rw [mahalanobisSq_add_whitenCLE hV]
      have hsq : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
      rwa [Real.sq_sqrt hR2] at hsq
  rw [hsub]
  exact (isCompact_closedBall 0 R).image (continuous_const.add (whitenCLE hV).continuous)

/-! ### 2. Euclidean Beta Integrals and $q$-Gaussian Moments -/

private lemma volume_real_univ_fin_zero :
    (volume : Measure (EuclideanSpace ℝ (Fin 0))).real Set.univ = 1 := by
  have _ : ∀ i : Fin 0, IsProbabilityMeasure (volume : Measure ℝ) := fun i ↦ i.elim0
  have hmp := PiLp.volume_preserving_toLp (Fin 0)
  have hmeas := hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet
  simp only [Set.preimage_univ, measure_univ] at hmeas
  rw [measureReal_def, ← hmeas, ENNReal.toReal_one]

private lemma dim_mul_volume_unitBall {d : ℕ} (hd : d ≠ 0) :
    (d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) =
      2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero hd
  have _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd0
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd0
  have hvol := EuclideanSpace.volume_ball (Fin d) 0 1
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul] at hvol
  have hnn : 0 ≤ √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by positivity
  have hreal : (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) =
      √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
    rw [measureReal_def, hvol, ENNReal.toReal_ofReal hnn]
  have hpi : √Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    ring_nf
  have hG : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [hreal, hpi, Real.Gamma_add_one (by positivity)]
  field_simp [hd_real.ne', hG]

/-- **Euclidean Beta integral over the open ball of radius $1/\sqrt{a}$**: for all `d : ℕ`,
`0 < a`, and `-1 < m` (including `m = 0`),
$\int_{\|z\| < 1/\sqrt{a}} (1 - a\|z\|^2)^m \, dz
  = \pi^{d/2} a^{-d/2} \Gamma(m + 1) / \Gamma(m + 1 + d/2)$. -/
theorem setIntegral_ball_one_sub_norm_sq_rpow {d : ℕ} {a m : ℝ} (ha : 0 < a) (hm : -1 < m) :
    ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / Real.sqrt a),
        (1 - a * ‖z‖ ^ 2) ^ m =
      Real.pi ^ ((d : ℝ) / 2) * a ^ (-(d : ℝ) / 2) *
        (Real.Gamma (m + 1) / Real.Gamma (m + 1 + (d : ℝ) / 2)) := by
  have hm1 : 0 < m + 1 := by linarith
  rcases eq_or_ne d 0 with rfl | hd
  · have hR : 0 < 1 / Real.sqrt a := by positivity
    have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) (1 / Real.sqrt a) = Set.univ := by
      ext z
      simp only [mem_ball, Subsingleton.elim z 0, dist_self, mem_univ, iff_true]
      exact hR
    have hG : Real.Gamma (m + 1) ≠ 0 := (Real.Gamma_pos_of_pos hm1).ne'
    rw [hball, setIntegral_univ]
    have h1 : (fun z : EuclideanSpace ℝ (Fin 0) ↦ (1 - a * ‖z‖ ^ 2) ^ m) = fun _ ↦ 1 := by
      ext z
      simp [Subsingleton.elim z 0]
    rw [h1, integral_const, volume_real_univ_fin_zero]
    simp [hG]
  · have hd0 : 0 < d := Nat.pos_of_ne_zero hd
    have _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd0
    have _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
    let R := 1 / Real.sqrt a
    let f : ℝ → ℝ := (Set.Iio R).indicator fun r ↦ (1 - a * r ^ 2) ^ m
    have hind : ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, (1 - a * ‖z‖ ^ 2) ^ m =
        ∫ z : EuclideanSpace ℝ (Fin d), f ‖z‖ := by
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      by_cases hz : ‖z‖ < R <;> simp [f, hz]
    rw [hind, MeasureTheory.integral_fun_norm_addHaar volume f]
    simp only [finrank_euclideanSpace, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
      dim_mul_volume_unitBall hd]
    let g : ℝ → ℝ := (Set.Iio 1).indicator fun u ↦ u ^ ((d : ℝ) / 2 - 1) * (1 - u) ^ ((m + 1) - 1)
    have hg_int : ∫ u in Set.Ioi (0 : ℝ), g u = ProbabilityTheory.beta ((d : ℝ) / 2) (m + 1) := by
      have hsub : ∫ u in Set.Ioi (0 : ℝ), g u =
          ∫ u in Set.Ioo (0 : ℝ) 1, u ^ ((d : ℝ) / 2 - 1) * (1 - u) ^ ((m + 1) - 1) := by
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (.of_forall fun u ↦ ?_)
        by_cases hu0 : 0 < u
        · by_cases hu1 : u < 1 <;> simp [g, hu0, hu1]
        · have hnot : u ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ hu0 h.1
          simp [hu0, hnot]
      rw [hsub, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one,
        TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) hm1]
    have hscale : ∫ y in Set.Ioi (0 : ℝ), g (a * y) =
        a⁻¹ * ProbabilityTheory.beta ((d : ℝ) / 2) (m + 1) := by
      have h := integral_comp_mul_left_Ioi g 0 ha
      simpa only [mul_zero, smul_eq_mul, hg_int] using h
    have hrpow := integral_comp_rpow_Ioi_of_pos (g := fun y ↦ g (a * y)) zero_lt_two
    rw [← hrpow] at hscale
    have hrad : ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * f r =
        (2 * a ^ ((d : ℝ) / 2 - 1))⁻¹ *
          ∫ r in Set.Ioi (0 : ℝ), (2 * r ^ ((2 : ℝ) - 1)) • g (a * r ^ (2 : ℝ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      have hiff : a * r ^ 2 < 1 ↔ r < R := by
        have hsqrt : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
        constructor
        · intro hlt
          have h1 : (Real.sqrt a * r) ^ 2 < 1 ^ 2 := by
            simpa only [mul_pow, Real.sq_sqrt ha.le, one_pow] using hlt
          have h2 : Real.sqrt a * r < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one h1
          exact (lt_div_iff₀' hsqrt).mpr h2
        · intro hlt
          have h1 : Real.sqrt a * r < 1 := (lt_div_iff₀' hsqrt).mp hlt
          have h2 : (Real.sqrt a * r) ^ 2 < 1 ^ 2 :=
            pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
          simpa only [mul_pow, Real.sq_sqrt ha.le, one_pow] using h2
      have h2sub1 : (2 : ℝ) - 1 = 1 := by norm_num
      rw [Real.rpow_two, h2sub1, Real.rpow_one, smul_eq_mul]
      by_cases hlt : r < R
      · have har : a * r ^ 2 < 1 := hiff.mpr hlt
        have hlt_mem : r ∈ Set.Iio R := hlt
        have har_mem : a * r ^ 2 ∈ Set.Iio (1 : ℝ) := har
        simp only [f, g, Set.indicator_of_mem hlt_mem, Set.indicator_of_mem har_mem,
          add_sub_cancel_right]
        have hr_pow : r * (r ^ 2) ^ ((d : ℝ) / 2 - 1) = r ^ (d - 1) := by
          calc
            r * (r ^ 2) ^ ((d : ℝ) / 2 - 1) =
                r ^ (1 : ℝ) * r ^ ((2 : ℝ) * ((d : ℝ) / 2 - 1)) := by
              rw [Real.rpow_one, ← Real.rpow_two, ← Real.rpow_mul hr.le]
            _ = r ^ ((1 : ℝ) + (2 : ℝ) * ((d : ℝ) / 2 - 1)) := (Real.rpow_add hr _ _).symm
            _ = r ^ (((d - 1 : ℕ) : ℝ)) := by
              congr 1
              rw [Nat.cast_sub hd0]
              push_cast
              ring
            _ = r ^ (d - 1) := Real.rpow_natCast r (d - 1)
        rw [Real.mul_rpow ha.le (sq_nonneg r)]
        have ha_ne : a ^ ((d : ℝ) / 2 - 1) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
        calc
          r ^ (d - 1) * (1 - a * r ^ 2) ^ m =
              (2 * a ^ ((d : ℝ) / 2 - 1))⁻¹ *
                (2 * a ^ ((d : ℝ) / 2 - 1) * (r * (r ^ 2) ^ ((d : ℝ) / 2 - 1)) *
                  (1 - a * r ^ 2) ^ m) := by
            rw [hr_pow]
            field_simp [ha_ne]
          _ = (2 * a ^ ((d : ℝ) / 2 - 1))⁻¹ *
                (2 * r * (a ^ ((d : ℝ) / 2 - 1) * (r ^ 2) ^ ((d : ℝ) / 2 - 1) *
                  (1 - a * r ^ 2) ^ m)) := by ring
      · have har : ¬ a * r ^ 2 < 1 := fun h ↦ hlt (hiff.mp h)
        have hlt_nmem : r ∉ Set.Iio R := hlt
        have har_nmem : a * r ^ 2 ∉ Set.Iio (1 : ℝ) := har
        simp [f, g, Set.indicator_of_notMem hlt_nmem, Set.indicator_of_notMem har_nmem]
    rw [hrad, hscale, ProbabilityTheory.beta]
    have ha_pow : (2 * a ^ ((d : ℝ) / 2 - 1))⁻¹ * a⁻¹ = 2⁻¹ * a ^ (-(d : ℝ) / 2) := by
      have hd_sub : (d : ℝ) / 2 - 1 + 1 = (d : ℝ) / 2 := by ring
      have ha1 : a ^ (-(d : ℝ) / 2) = (a ^ ((d : ℝ) / 2 - 1) * a)⁻¹ := by
        rw [← Real.rpow_add_one ha.ne', hd_sub, ← Real.rpow_neg ha.le, neg_div]
      rw [ha1, mul_inv]
      ring
    have hGd : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hGm : Real.Gamma (m + 1 + (d : ℝ) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hdm : (d : ℝ) / 2 + (m + 1) = m + 1 + (d : ℝ) / 2 := by ring
    rw [hdm]
    calc
      2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
          ((2 * a ^ ((d : ℝ) / 2 - 1))⁻¹ *
            (a⁻¹ * (Real.Gamma ((d : ℝ) / 2) * Real.Gamma (m + 1) /
              Real.Gamma (m + 1 + (d : ℝ) / 2)))) =
          (2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)) *
            ((2 * a ^ ((d : ℝ) / 2 - 1))⁻¹ * a⁻¹) *
            (Real.Gamma ((d : ℝ) / 2) * Real.Gamma (m + 1) /
              Real.Gamma (m + 1 + (d : ℝ) / 2)) := by ring
      _ = Real.pi ^ ((d : ℝ) / 2) * a ^ (-(d : ℝ) / 2) *
            (Real.Gamma (m + 1) / Real.Gamma (m + 1 + (d : ℝ) / 2)) := by
        rw [ha_pow]
        field_simp [hGd, hGm]

/-- Integrability on `ball 0 (1 / √a)` of `z ↦ (1 - a * ‖z‖ ^ 2) ^ m` for `0 < a` and
`-1 < m` (including `m = 0`). -/
theorem integrableOn_ball_one_sub_norm_sq_rpow {d : ℕ} {a m : ℝ} (ha : 0 < a) (hm : -1 < m) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 - a * ‖z‖ ^ 2) ^ m)
      (Metric.ball 0 (1 / Real.sqrt a)) volume := by
  have hm1 : 0 < m + 1 := by linarith
  refine Integrable.of_integral_ne_zero ?_
  rw [setIntegral_ball_one_sub_norm_sq_rpow ha hm]
  have hG1 : 0 < Real.Gamma (m + 1) := Real.Gamma_pos_of_pos hm1
  have hG2 : 0 < Real.Gamma (m + 1 + (d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- **Euclidean Beta second-moment identity on the open ball of radius $1/\sqrt{a}$**: for all
`d : ℕ`, `0 < a`, and `-1 < m` (including `m = 0`),
$\int_{\|z\| < 1/\sqrt{a}} \|z\|^2 (1 - a\|z\|^2)^m \, dz
  = \frac{d}{2 a (m + 1 + d/2)} \int_{\|z\| < 1/\sqrt{a}} (1 - a\|z\|^2)^m \, dz$. -/
theorem setIntegral_ball_norm_sq_mul_one_sub_norm_sq_rpow {d : ℕ} {a m : ℝ} (ha : 0 < a)
    (hm : -1 < m) :
    ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / Real.sqrt a),
        ‖z‖ ^ 2 * (1 - a * ‖z‖ ^ 2) ^ m =
      ((d : ℝ) / (2 * a * (m + 1 + (d : ℝ) / 2))) *
        ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / Real.sqrt a),
          (1 - a * ‖z‖ ^ 2) ^ m := by
  have hm1 : 0 < m + 1 := by linarith
  have hsqrt : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / Real.sqrt a)
  have hcongr : ∫ z in B, ‖z‖ ^ 2 * (1 - a * ‖z‖ ^ 2) ^ m =
      ∫ z in B, a⁻¹ * ((1 - a * ‖z‖ ^ 2) ^ m - (1 - a * ‖z‖ ^ 2) ^ (m + 1)) := by
    refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
    rw [mem_ball_zero_iff] at hz
    have h1 : Real.sqrt a * ‖z‖ < 1 := (lt_div_iff₀' hsqrt).mp hz
    have h2 : a * ‖z‖ ^ 2 < 1 := by
      simpa only [mul_pow, Real.sq_sqrt ha.le, one_pow] using
        pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
    have hpos : 0 < 1 - a * ‖z‖ ^ 2 := by linarith
    rw [Real.rpow_add_one hpos.ne']
    field_simp [ha.ne']
    ring
  have hint0 := integrableOn_ball_one_sub_norm_sq_rpow (d := d) ha hm
  have hint1 := integrableOn_ball_one_sub_norm_sq_rpow (d := d) ha (by linarith : -1 < m + 1)
  rw [hcongr, integral_const_mul, integral_sub hint0 hint1,
    setIntegral_ball_one_sub_norm_sq_rpow ha hm,
    setIntegral_ball_one_sub_norm_sq_rpow ha (by linarith : -1 < m + 1)]
  have hG1 : Real.Gamma (m + 1) ≠ 0 := (Real.Gamma_pos_of_pos hm1).ne'
  have hGd : 0 < m + 1 + (d : ℝ) / 2 := by positivity
  have hG2 : Real.Gamma (m + 1 + (d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hGd).ne'
  have hshift : m + 1 + 1 + (d : ℝ) / 2 = (m + 1 + (d : ℝ) / 2) + 1 := by ring
  rw [Real.Gamma_add_one hm1.ne', hshift, Real.Gamma_add_one hGd.ne']
  field_simp [ha.ne', hm1.ne', hGd.ne', hG1, hG2]
  ring

private lemma max_one_sub_norm_sq_rpow_eq_indicator {d : ℕ} {a m : ℝ} (ha : 0 < a) (hm0 : m ≠ 0)
    (z : EuclideanSpace ℝ (Fin d)) :
    (max (1 - a * ‖z‖ ^ 2) 0) ^ m =
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / Real.sqrt a)).indicator
        (fun w ↦ (1 - a * ‖w‖ ^ 2) ^ m) z := by
  have hsqrt : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / Real.sqrt a)
  · rw [Set.indicator_of_mem hz]
    rw [mem_ball_zero_iff] at hz
    have h1 : Real.sqrt a * ‖z‖ < 1 := (lt_div_iff₀' hsqrt).mp hz
    have h2 : a * ‖z‖ ^ 2 < 1 := by
      simpa only [mul_pow, Real.sq_sqrt ha.le, one_pow] using
        pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
    rw [max_eq_left (by linarith)]
  · rw [Set.indicator_of_notMem hz]
    rw [mem_ball_zero_iff, not_lt] at hz
    have h1 : 1 ≤ Real.sqrt a * ‖z‖ := (div_le_iff₀' hsqrt).mp hz
    have h2 : 1 ≤ a * ‖z‖ ^ 2 := by
      simpa only [mul_pow, Real.sq_sqrt ha.le, one_pow] using
        pow_le_pow_left₀ zero_le_one h1 2
    rw [max_eq_right (by linarith), Real.zero_rpow hm0]

/-- **Euclidean Beta normalization integral**: for all `d : ℕ`, `0 < a`, and `-1 < m` with
`m ≠ 0` (guarding `0 ^ 0 = 1` outside the open ball; see `setIntegral_ball_one_sub_norm_sq_rpow`
for arbitrary `-1 < m`),
$\int_{\mathbb{R}^d} (1 - a\|z\|^2)_+^m \, dz
  = \pi^{d/2} a^{-d/2} \Gamma(m + 1) / \Gamma(m + 1 + d/2)$. -/
theorem integral_one_sub_norm_sq_pos_rpow {d : ℕ} {a m : ℝ} (ha : 0 < a) (hm : -1 < m)
    (hm0 : m ≠ 0) :
    ∫ z : EuclideanSpace ℝ (Fin d), (max (1 - a * ‖z‖ ^ 2) 0) ^ m =
      Real.pi ^ ((d : ℝ) / 2) * a ^ (-(d : ℝ) / 2) *
        (Real.Gamma (m + 1) / Real.Gamma (m + 1 + (d : ℝ) / 2)) := by
  simp_rw [max_one_sub_norm_sq_rpow_eq_indicator ha hm0]
  rw [integral_indicator measurableSet_ball]
  exact setIntegral_ball_one_sub_norm_sq_rpow ha hm

/-- Integrability of `z ↦ (max (1 - a * ‖z‖ ^ 2) 0) ^ m` for `0 < a`, `-1 < m`, and `m ≠ 0`. -/
theorem integrable_one_sub_norm_sq_pos_rpow {d : ℕ} {a m : ℝ} (ha : 0 < a) (hm : -1 < m)
    (hm0 : m ≠ 0) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (max (1 - a * ‖z‖ ^ 2) 0) ^ m) volume := by
  have hm1 : 0 < m + 1 := by linarith
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_one_sub_norm_sq_pos_rpow ha hm hm0]
  have hG1 : 0 < Real.Gamma (m + 1) := Real.Gamma_pos_of_pos hm1
  have hG2 : 0 < Real.Gamma (m + 1 + (d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- **Euclidean Beta second-moment identity**: for all `d : ℕ`, `0 < a`, and `-1 < m` with
`m ≠ 0` (guarding `0 ^ 0 = 1` outside the open ball; see
`setIntegral_ball_norm_sq_mul_one_sub_norm_sq_rpow` for arbitrary `-1 < m`),
$\int_{\mathbb{R}^d} \|z\|^2 (1 - a\|z\|^2)_+^m \, dz
  = \frac{d}{2 a (m + 1 + d/2)} \int_{\mathbb{R}^d} (1 - a\|z\|^2)_+^m \, dz$. -/
theorem integral_norm_sq_mul_one_sub_norm_sq_pos_rpow {d : ℕ} {a m : ℝ} (ha : 0 < a)
    (hm : -1 < m) (hm0 : m ≠ 0) :
    ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 2 * (max (1 - a * ‖z‖ ^ 2) 0) ^ m =
      ((d : ℝ) / (2 * a * (m + 1 + (d : ℝ) / 2))) *
        ∫ z : EuclideanSpace ℝ (Fin d), (max (1 - a * ‖z‖ ^ 2) 0) ^ m := by
  have hpt : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 * (max (1 - a * ‖z‖ ^ 2) 0) ^ m) =
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / Real.sqrt a)).indicator
        (fun z ↦ ‖z‖ ^ 2 * (1 - a * ‖z‖ ^ 2) ^ m) := by
    ext z
    rw [max_one_sub_norm_sq_rpow_eq_indicator ha hm0]
    by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / Real.sqrt a)
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero]
  rw [hpt, integral_indicator measurableSet_ball,
    setIntegral_ball_norm_sq_mul_one_sub_norm_sq_rpow ha hm]
  simp_rw [max_one_sub_norm_sq_rpow_eq_indicator ha hm0]
  rw [integral_indicator measurableSet_ball]

/-- **Normalization of `qGaussianPDF`**: for `0 < γ` and positive definite `V`,
`∫ x, qGaussianPDF γ μ V x = 1`. -/
theorem integral_qGaussianPDF_eq_one {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (μ : EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    ∫ x, qGaussianPDF γ μ V x = 1 := by
  have ha : 0 < qGaussianSlope γ d := qGaussianSlope_pos hγ d
  have hm : 0 < 1 / γ := one_div_pos.mpr hγ
  rw [integral_whiten hV μ]
  simp_rw [smul_eq_mul, sqrt_det_mul_qGaussianPDF_whiten hV]
  rw [integral_const_mul, integral_one_sub_norm_sq_pos_rpow ha (by linarith) hm.ne',
    qGaussianConst_def]
  have hpi : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have h1 : 1 / γ + 1 = 1 + γ⁻¹ := by ring
  rw [h1]
  have hG1 : Real.Gamma (1 + γ⁻¹) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2 : Real.Gamma (1 + γ⁻¹ + (d : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hapow :
      (qGaussianSlope γ d) ^ ((d : ℝ) / 2) * (qGaussianSlope γ d) ^ (-(d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add ha, neg_div, add_neg_cancel, Real.rpow_zero]
  calc
    (qGaussianSlope γ d) ^ ((d : ℝ) / 2) * Real.Gamma (1 + γ⁻¹ + (d : ℝ) / 2) /
        (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (1 + γ⁻¹)) *
        (Real.pi ^ ((d : ℝ) / 2) * (qGaussianSlope γ d) ^ (-(d : ℝ) / 2) *
          (Real.Gamma (1 + γ⁻¹) / Real.Gamma (1 + γ⁻¹ + (d : ℝ) / 2))) =
      ((qGaussianSlope γ d) ^ ((d : ℝ) / 2) * (qGaussianSlope γ d) ^ (-(d : ℝ) / 2)) *
        (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (1 + γ⁻¹) *
          Real.Gamma (1 + γ⁻¹ + (d : ℝ) / 2)) /
        (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (1 + γ⁻¹) *
          Real.Gamma (1 + γ⁻¹ + (d : ℝ) / 2)) := by ring
    _ = 1 := by
      rw [hapow, one_mul]
      exact div_self (mul_ne_zero (mul_ne_zero hpi hG1) hG2)

/-- For `0 < γ` and positive definite `V`, `qGaussianPDF γ μ V` is integrable with respect to
Lebesgue measure. -/
theorem integrable_qGaussianPDF {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (μ : EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    Integrable (qGaussianPDF γ μ V) volume :=
  (continuous_qGaussianPDF hγ μ V).integrable_of_hasCompactSupport
    (hasCompactSupport_qGaussianPDF hγ hV)

/-- For `0 < γ` and positive definite `V`, `x ↦ ‖x‖ ^ 2 * qGaussianPDF γ μ V x` is integrable. -/
theorem integrable_norm_sq_mul_qGaussianPDF {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (μ : EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    Integrable (fun x ↦ ‖x‖ ^ 2 * qGaussianPDF γ μ V x) volume :=
  ((continuous_norm.pow 2).mul (continuous_qGaussianPDF hγ μ V)).integrable_of_hasCompactSupport
    ((hasCompactSupport_qGaussianPDF hγ hV).mul_left)

/-- **Mean of `qGaussianPDF`**: for `0 < γ` and positive definite `V`,
`∫ x, qGaussianPDF γ μ V x • x = μ`. -/
theorem integral_smul_qGaussianPDF_eq_mean {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (μ : EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    ∫ x, qGaussianPDF γ μ V x • x = μ := by
  have h1 : Integrable (fun x ↦ qGaussianPDF γ μ V x • (x - μ)) volume :=
    ((continuous_qGaussianPDF hγ μ V).smul
      (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
      ((hasCompactSupport_qGaussianPDF hγ hV).smul_right)
  have h2 : Integrable (fun x ↦ qGaussianPDF γ μ V x • μ) volume :=
    (integrable_qGaussianPDF hγ μ hV).smul_const μ
  have hsplit : (fun x ↦ qGaussianPDF γ μ V x • x) =
      fun x ↦ qGaussianPDF γ μ V x • (x - μ) + qGaussianPDF γ μ V x • μ := by
    ext x
    rw [← smul_add, sub_add_cancel]
  have hzero : ∫ x, qGaussianPDF γ μ V x • (x - μ) = 0 := by
    rw [← integral_add_left_eq_self (fun x ↦ qGaussianPDF γ μ V x • (x - μ)) μ]
    simp only [add_sub_cancel_left]
    refine MeasureTheory.integral_eq_zero_of_odd
      (g := fun z ↦ qGaussianPDF γ μ V (μ + z) • z) fun z ↦ ?_
    have hq : ProbabilityTheory.mahalanobisSq μ V (μ + -z) =
        ProbabilityTheory.mahalanobisSq μ V (μ + z) := by
      rw [mahalanobisSq_eq_mahalanobisForm, mahalanobisSq_eq_mahalanobisForm,
        add_sub_cancel_left, add_sub_cancel_left, mahalanobisForm_neg]
    simp only [qGaussianPDF_def, hq, smul_neg]
  rw [hsplit, integral_add h1 h2, hzero, zero_add, integral_smul_const,
    integral_qGaussianPDF_eq_one hγ μ hV, one_smul]

/-- **Expected squared Mahalanobis distance under `qGaussianPDF`**: for `0 < γ` and positive
definite `V`, `∫ x, mahalanobisSq μ V x * qGaussianPDF γ μ V x = d`. -/
theorem integral_mahalanobisSq_mul_qGaussianPDF {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (μ : EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    ∫ x, ProbabilityTheory.mahalanobisSq μ V x * qGaussianPDF γ μ V x = (d : ℝ) := by
  have ha : 0 < qGaussianSlope γ d := qGaussianSlope_pos hγ d
  have hm : 0 < 1 / γ := one_div_pos.mpr hγ
  rw [integral_whiten hV μ]
  have hpt (z : EuclideanSpace ℝ (Fin d)) :
      Real.sqrt V.det •
          (ProbabilityTheory.mahalanobisSq μ V (μ + whitenCLE hV z) *
            qGaussianPDF γ μ V (μ + whitenCLE hV z)) =
        qGaussianConst γ d * (‖z‖ ^ 2 * (max (1 - qGaussianSlope γ d * ‖z‖ ^ 2) 0) ^ (1 / γ)) := by
    rw [smul_eq_mul, mahalanobisSq_add_whitenCLE hV, ← mul_left_comm (‖z‖ ^ 2),
      sqrt_det_mul_qGaussianPDF_whiten hV]
    ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_norm_sq_mul_one_sub_norm_sq_pos_rpow ha (by linarith) hm.ne',
    two_mul_qGaussianSlope_mul_add hγ d, div_one]
  have hiso : qGaussianConst γ d *
      ∫ z : EuclideanSpace ℝ (Fin d), (max (1 - qGaussianSlope γ d * ‖z‖ ^ 2) 0) ^ (1 / γ) =
      ∫ z : EuclideanSpace ℝ (Fin d), qGaussianPDF γ 0 1 z := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp [qGaussianPDF_def, mahalanobisSq_one]
  rw [mul_left_comm (qGaussianConst γ d), hiso,
    integral_qGaussianPDF_eq_one hγ 0 Matrix.PosDef.one, mul_one]

/-- **Covariance matrix entries of `qGaussianPDF`**: for `0 < γ` and positive definite `V`,
`∫ x, (x i - μ i) * (x j - μ j) * qGaussianPDF γ μ V x = V i j`. -/
theorem integral_cov_qGaussianPDF {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (μ : EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) (i j : Fin d) :
    ∫ x, (x i - μ i) * (x j - μ j) * qGaussianPDF γ μ V x = V i j := by
  have _ : Nonempty (Fin d) := ⟨i⟩
  have _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr i.pos
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt V)
  let fi : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := (EuclideanSpace.proj i).comp L
  let fj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := (EuclideanSpace.proj j).comp L
  let B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fi.smulRight fj
  let w : ℝ → ℝ := fun r ↦ qGaussianConst γ d * (max (1 - qGaussianSlope γ d * r ^ 2) 0) ^ (1 / γ)
  let R := Real.sqrt (qGaussianRadiusSq γ d)
  have hR2 : 0 < qGaussianRadiusSq γ d := qGaussianRadiusSq_pos hγ d
  have hw_cont : Continuous w := by
    refine continuous_const.mul ?_
    exact ((continuous_const.sub (continuous_const.mul (continuous_pow 2))).max
      continuous_const).rpow_const fun _ ↦ Or.inr (by positivity)
  have hw_zero {r : ℝ} (hr : R ≤ r) : w r = 0 := by
    have hr2 : qGaussianRadiusSq γ d ≤ r ^ 2 := by
      have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hr
      simpa only [sq, R, Real.mul_self_sqrt hR2.le] using hsq
    have hmul : 1 ≤ qGaussianSlope γ d * r ^ 2 := by
      calc
        1 = qGaussianSlope γ d * qGaussianRadiusSq γ d :=
          (qGaussianSlope_mul_qGaussianRadiusSq hγ d).symm
        _ ≤ qGaussianSlope γ d * r ^ 2 := mul_le_mul_of_nonneg_left hr2 (qGaussianSlope_pos hγ d).le
    simp only [w]
    rw [max_eq_right (by linarith), Real.zero_rpow (one_div_ne_zero hγ.ne'), mul_zero]
  rw [integral_whiten hV μ]
  have hpt (z : EuclideanSpace ℝ (Fin d)) :
      Real.sqrt V.det •
          (((μ + whitenCLE hV z) i - μ i) * ((μ + whitenCLE hV z) j - μ j) *
            qGaussianPDF γ μ V (μ + whitenCLE hV z)) =
        B z z * w ‖z‖ := by
    have hsub : (μ + whitenCLE hV z) - μ = L z := by
      simp [L, whitenCLE]
    have hi : (μ + whitenCLE hV z) i - μ i = fi z := by
      have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u i) hsub
      simpa only [fi, ContinuousLinearMap.comp_apply, PiLp.proj_apply, PiLp.sub_apply] using h1
    have hj : (μ + whitenCLE hV z) j - μ j = fj z := by
      have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u j) hsub
      simpa only [fj, ContinuousLinearMap.comp_apply, PiLp.proj_apply, PiLp.sub_apply] using h1
    rw [smul_eq_mul, hi, hj, ← mul_left_comm (fi z * fj z), sqrt_det_mul_qGaussianPDF_whiten hV]
    simp [B, w, mul_comm]
  simp_rw [hpt]
  have hball_B : ∫ z, B z z * w ‖z‖ =
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, B (z - 0) (z - 0) * w ‖z - 0‖ := by
    simp only [sub_zero]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
    rw [mem_ball_zero_iff, not_lt] at hz
    rw [hw_zero hz, mul_zero]
  have hball_N : ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ‖z - 0‖ ^ 2 * w ‖z - 0‖ = (d : ℝ) := by
    simp only [sub_zero]
    have hfull : ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖z‖ ^ 2 * w ‖z‖ =
        ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 2 * w ‖z‖ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        rw [mem_ball_zero_iff, not_lt] at hz
        rw [hw_zero hz, mul_zero]
    rw [hfull]
    have hiso : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 * w ‖z‖) =
        fun z ↦ ProbabilityTheory.mahalanobisSq 0 1 z * qGaussianPDF γ 0 1 z := by
      ext z
      simp [w, qGaussianPDF_def, mahalanobisSq_one, mul_comm]
    rw [hiso, integral_mahalanobisSq_mul_qGaussianPDF hγ 0 Matrix.PosDef.one]
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [hball_B, TauCeti.setIntegral_ball_bilinear_self_mul_radial volume b B 0 hw_cont.continuousOn,
    hball_N, finrank_euclideanSpace, Fintype.card_fin, div_mul_cancel₀ _ hd_pos.ne']
  have hsum : ∑ k : Fin d, B (b k) (b k) = (CFC.sqrt V * CFC.sqrt V) i j := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hbk : b k = EuclideanSpace.single k 1 := by simp [b]
    have hLi : fi (b k) = CFC.sqrt V i k := by
      dsimp only [fi, L]
      rw [ContinuousLinearMap.comp_apply, PiLp.proj_apply, Matrix.toEuclideanCLM_apply_apply, hbk]
      simp [PiLp.single_apply]
    have hLj : fj (b k) = CFC.sqrt V k j := by
      rw [← (isSymm_cfcSqrt hV).apply k j]
      dsimp only [fj, L]
      rw [ContinuousLinearMap.comp_apply, PiLp.proj_apply, Matrix.toEuclideanCLM_apply_apply, hbk]
      simp [PiLp.single_apply]
    simp [B, hLi, hLj]
  rw [hsum, CFC.sqrt_mul_sqrt_self V hV.posSemidef.nonneg]

/-- **$(1 + \gamma)$-power integrability of `qGaussianPDF`**: for `0 < γ` and positive definite `V`,
`x ↦ (qGaussianPDF γ μ V x) ^ (1 + γ)` is integrable on `EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_rpow_qGaussianPDF {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (μ : EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    Integrable (fun x ↦ (qGaussianPDF γ μ V x) ^ (1 + γ)) volume := by
  have hcont : Continuous (fun x ↦ (qGaussianPDF γ μ V x) ^ (1 + γ)) :=
    (continuous_qGaussianPDF hγ μ V).rpow_const fun _ ↦ Or.inr (by linarith)
  have hcomp : HasCompactSupport (fun x ↦ (qGaussianPDF γ μ V x) ^ (1 + γ)) :=
    (hasCompactSupport_qGaussianPDF hγ hV).comp_left (g := fun t : ℝ ↦ t ^ (1 + γ))
      (Real.zero_rpow (by linarith))
  exact hcont.integrable_of_hasCompactSupport hcomp

/-! ### 3. Negative-Deformation Student-$t$ Parameters, Density, and Moments -/

/-- The negative-deformation degrees-of-freedom parameter $\nu = -2 / \gamma - d$. -/
@[expose] def studentDoF (γ : ℝ) (d : ℕ) : ℝ :=
  -2 / γ - (d : ℝ)

/-- Unfolding lemma for `studentDoF`. -/
theorem studentDoF_def (γ : ℝ) (d : ℕ) :
    studentDoF γ d = -2 / γ - (d : ℝ) := rfl

/-- For `γ < 0`, the finite-covariance condition `2 < studentDoF γ d` holds if and only if
`-2 / ((d : ℝ) + 2) < γ`. -/
theorem two_lt_studentDoF_iff {γ : ℝ} (hγ : γ < 0) (d : ℕ) :
    2 < studentDoF γ d ↔ -2 / ((d : ℝ) + 2) < γ := by
  have hneg : 0 < -γ := neg_pos.mpr hγ
  have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  rw [studentDoF_def]
  constructor
  · intro h
    have h1 : (d : ℝ) + 2 < 2 / (-γ) := by
      have : (d : ℝ) + 2 < -2 / γ := by linarith
      simpa only [div_neg, neg_div] using this
    have h2 : ((d : ℝ) + 2) * (-γ) < 2 := (lt_div_iff₀ hneg).mp h1
    exact (div_lt_iff₀ hd2).mpr (by linarith)
  · intro h
    have h1 : -2 < γ * ((d : ℝ) + 2) := (div_lt_iff₀ hd2).mp h
    have h2 : (d : ℝ) + 2 < 2 / (-γ) := (lt_div_iff₀ hneg).mpr (by linarith)
    have h3 : (d : ℝ) + 2 < -2 / γ := by simpa only [div_neg, neg_div] using h2
    linarith

/-- The negative-deformation multivariate Student-$t$ candidate density
$p_\gamma(x; \mu, V) = \frac{\Gamma((\nu + d)/2)}{\Gamma(\nu/2)\{\pi(\nu - 2)\}^{d/2}\sqrt{\det V}}
  \left(1 + \frac{Q_{\mu,V}(x)}{\nu - 2}\right)^{-(\nu + d)/2}$
with $\nu = \mathrm{studentDoF}(\gamma, d)$. -/
@[expose] def studentMaxEntPDF {d : ℕ} (γ : ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.Gamma ((studentDoF γ d + (d : ℝ)) / 2) /
    (Real.Gamma (studentDoF γ d / 2) * (Real.pi * (studentDoF γ d - 2)) ^ ((d : ℝ) / 2) *
      Real.sqrt V.det) *
    (1 + ProbabilityTheory.mahalanobisSq μ V x / (studentDoF γ d - 2)) ^
      (-(studentDoF γ d + (d : ℝ)) / 2)

/-- Unfolding lemma for `studentMaxEntPDF`. -/
theorem studentMaxEntPDF_def {d : ℕ} (γ : ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    studentMaxEntPDF γ μ V x =
      Real.Gamma ((studentDoF γ d + (d : ℝ)) / 2) /
        (Real.Gamma (studentDoF γ d / 2) * (Real.pi * (studentDoF γ d - 2)) ^ ((d : ℝ) / 2) *
          Real.sqrt V.det) *
        (1 + ProbabilityTheory.mahalanobisSq μ V x / (studentDoF γ d - 2)) ^
          (-(studentDoF γ d + (d : ℝ)) / 2) := rfl

/-- Two-branch mean–covariance projective maximum-entropy density wrapper combining `qGaussianPDF`
for `0 < γ` and `studentMaxEntPDF` for `-2 / (d + 2) < γ < 0`. -/
@[expose] def meanCovMaxEntPDF {d : ℕ} (γ : ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < γ then qGaussianPDF γ μ V x
  else if -2 / ((d : ℝ) + 2) < γ ∧ γ < 0 then studentMaxEntPDF γ μ V x
  else 0

/-- Unfolding lemma for `meanCovMaxEntPDF`. -/
theorem meanCovMaxEntPDF_def {d : ℕ} (γ : ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    meanCovMaxEntPDF γ μ V x =
      if 0 < γ then qGaussianPDF γ μ V x
      else if -2 / ((d : ℝ) + 2) < γ ∧ γ < 0 then studentMaxEntPDF γ μ V x
      else 0 := rfl

/-- For `0 < γ`, `meanCovMaxEntPDF` selects `qGaussianPDF`. -/
@[simp, grind =]
theorem meanCovMaxEntPDF_of_pos {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (μ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    meanCovMaxEntPDF γ μ V x = qGaussianPDF γ μ V x := by
  rw [meanCovMaxEntPDF_def, ite_eq_left hγ]

/-- For `-2 / (d + 2) < γ < 0`, `meanCovMaxEntPDF` selects `studentMaxEntPDF`. -/
@[simp, grind =]
theorem meanCovMaxEntPDF_of_neg {d : ℕ} {γ : ℝ} (hγ_lo : -2 / ((d : ℝ) + 2) < γ)
    (hγ_hi : γ < 0) (μ : EuclideanSpace ℝ (Fin d)) (V : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    meanCovMaxEntPDF γ μ V x = studentMaxEntPDF γ μ V x := by
  rw [meanCovMaxEntPDF_def, ite_eq_right (not_lt_of_gt hγ_hi), ite_eq_left ⟨hγ_lo, hγ_hi⟩]

/-- At `γ = 0`, `meanCovMaxEntPDF` evaluates to `0`. -/
@[simp, grind =]
theorem meanCovMaxEntPDF_zero {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    meanCovMaxEntPDF 0 μ V x = 0 := by
  simp [meanCovMaxEntPDF_def]

/-- Below the finite-covariance threshold `γ ≤ -2 / (d + 2)`, `meanCovMaxEntPDF` vanishes. -/
@[simp, grind =]
theorem meanCovMaxEntPDF_of_le {d : ℕ} {γ : ℝ} (hγ : γ ≤ -2 / ((d : ℝ) + 2))
    (μ : EuclideanSpace ℝ (Fin d)) (V : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    meanCovMaxEntPDF γ μ V x = 0 := by
  have hneg : γ < 0 := lt_of_le_of_lt hγ (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  rw [meanCovMaxEntPDF_def, ite_eq_right (not_lt_of_gt hneg),
    ite_eq_right fun h ↦ not_lt_of_ge hγ h.1]

/-- **Exact bridge to `TauCeti.Probability.multivariateTPDFReal`**: for `-2 / (d + 2) < γ < 0` and
positive definite `V`, `studentMaxEntPDF γ μ V` equals the multivariate-$t$ density with location
`μ`, covariance-matched scale matrix `((ν - 2) / ν) • V`, and degrees of freedom
`ν = studentDoF γ d`. -/
theorem studentMaxEntPDF_eq_multivariateTPDFReal {d : ℕ} {γ : ℝ}
    (hγ_lo : -2 / ((d : ℝ) + 2) < γ) (hγ_hi : γ < 0) (μ : EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    studentMaxEntPDF γ μ V x =
      TauCeti.Probability.multivariateTPDFReal μ
        (((studentDoF γ d - 2) / studentDoF γ d) • V) (studentDoF γ d) x := by
  set ν := studentDoF γ d
  have hν2 : 2 < ν := (two_lt_studentDoF_iff hγ_hi d).mpr hγ_lo
  have hν0 : 0 < ν := lt_trans zero_lt_two hν2
  have hν_sub : 0 < ν - 2 := sub_pos.mpr hν2
  set c := (ν - 2) / ν
  have hc : 0 < c := div_pos hν_sub hν0
  have hS : (c • V).PosDef := hV.smul hc
  rw [TauCeti.Probability.multivariateTPDFReal_of_posDef μ hν0 hS x, Fintype.card_fin,
    studentMaxEntPDF_def]
  change Real.Gamma ((ν + (d : ℝ)) / 2) /
      (Real.Gamma (ν / 2) * (Real.pi * (ν - 2)) ^ ((d : ℝ) / 2) * Real.sqrt V.det) *
      (1 + ProbabilityTheory.mahalanobisSq μ V x / (ν - 2)) ^ (-(ν + (d : ℝ)) / 2) = _
  have hdet : Real.sqrt (c • V).det = c ^ ((d : ℝ) / 2) * Real.sqrt V.det := by
    rw [Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    ring_nf
  have hpi : (ν * Real.pi) ^ ((d : ℝ) / 2) * c ^ ((d : ℝ) / 2) =
      (Real.pi * (ν - 2)) ^ ((d : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) hc.le]
    congr 1
    dsimp only [c]
    field_simp [hν0.ne']
  have hquad : ⟪x - μ, (c • V)⁻¹.toEuclideanLin (x - μ)⟫ / ν =
      ProbabilityTheory.mahalanobisSq μ V x / (ν - 2) := by
    change ProbabilityTheory.mahalanobisSq μ (c • V) x / ν = _
    rw [mahalanobisSq_smul_left hc]
    dsimp only [c]
    field_simp [hν0.ne', hν_sub.ne']
  have hden : Real.Gamma (ν / 2) * (ν * Real.pi) ^ ((d : ℝ) / 2) *
      (c ^ ((d : ℝ) / 2) * Real.sqrt V.det) =
      Real.Gamma (ν / 2) * (Real.pi * (ν - 2)) ^ ((d : ℝ) / 2) * Real.sqrt V.det := by
    calc
      Real.Gamma (ν / 2) * (ν * Real.pi) ^ ((d : ℝ) / 2) *
          (c ^ ((d : ℝ) / 2) * Real.sqrt V.det) =
        Real.Gamma (ν / 2) * ((ν * Real.pi) ^ ((d : ℝ) / 2) * c ^ ((d : ℝ) / 2)) *
          Real.sqrt V.det := by ring
      _ = Real.Gamma (ν / 2) * (Real.pi * (ν - 2)) ^ ((d : ℝ) / 2) * Real.sqrt V.det := by
        rw [hpi]
  rw [hdet, hden, hquad, neg_div]

private lemma integral_multivariateTMeasure_covScale_eq {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ} (hγ_lo : -2 / ((d : ℝ) + 2) < γ)
    (hγ_hi : γ < 0) (μ : EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : V.PosDef) (g : EuclideanSpace ℝ (Fin d) → E) :
    ∫ x, g x ∂TauCeti.Probability.multivariateTMeasure μ
        (((studentDoF γ d - 2) / studentDoF γ d) • V) (studentDoF γ d) =
      ∫ x, studentMaxEntPDF γ μ V x • g x := by
  set ν := studentDoF γ d
  have hν2 : 2 < ν := (two_lt_studentDoF_iff hγ_hi d).mpr hγ_lo
  have hν0 : 0 < ν := lt_trans zero_lt_two hν2
  have hc : 0 < (ν - 2) / ν := div_pos (sub_pos.mpr hν2) hν0
  have hS : (((ν - 2) / ν) • V).PosDef := hV.smul hc
  have hlt_top : ∀ᵐ x ∂volume,
      TauCeti.Probability.multivariateTPDF μ (((ν - 2) / ν) • V) ν x < ∞ :=
    .of_forall fun x ↦ by
      rw [TauCeti.Probability.multivariateTPDF_eq_ofReal]
      exact ENNReal.ofReal_lt_top
  rw [TauCeti.Probability.multivariateTMeasure_eq_withDensity μ hν0 hS,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateTPDF μ _ ν) hlt_top]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.toReal_multivariateTPDF,
    ← studentMaxEntPDF_eq_multivariateTPDFReal hγ_lo hγ_hi μ hV x]

/-- For `-2 / (d + 2) < γ < 0` and positive definite `V`, `studentMaxEntPDF γ μ V` is strictly
positive everywhere. -/
theorem studentMaxEntPDF_pos {d : ℕ} {γ : ℝ} (hγ_lo : -2 / ((d : ℝ) + 2) < γ) (hγ_hi : γ < 0)
    (μ : EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < studentMaxEntPDF γ μ V x := by
  have hν2 : 2 < studentDoF γ d := (two_lt_studentDoF_iff hγ_hi d).mpr hγ_lo
  have hν0 : 0 < studentDoF γ d := lt_trans zero_lt_two hν2
  have hc : 0 < (studentDoF γ d - 2) / studentDoF γ d := div_pos (sub_pos.mpr hν2) hν0
  rw [studentMaxEntPDF_eq_multivariateTPDFReal hγ_lo hγ_hi μ hV x]
  exact TauCeti.Probability.multivariateTPDFReal_pos μ hν0 (hV.smul hc) x

/-- **Normalization of `studentMaxEntPDF`**: for `-2 / (d + 2) < γ < 0` and positive definite `V`,
`∫ x, studentMaxEntPDF γ μ V x = 1`. -/
theorem integral_studentMaxEntPDF_eq_one {d : ℕ} {γ : ℝ} (hγ_lo : -2 / ((d : ℝ) + 2) < γ)
    (hγ_hi : γ < 0) (μ : EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : V.PosDef) :
    ∫ x, studentMaxEntPDF γ μ V x = 1 := by
  have hν2 : 2 < studentDoF γ d := (two_lt_studentDoF_iff hγ_hi d).mpr hγ_lo
  have hν0 : 0 < studentDoF γ d := lt_trans zero_lt_two hν2
  have hc : 0 < (studentDoF γ d - 2) / studentDoF γ d := div_pos (sub_pos.mpr hν2) hν0
  simp_rw [studentMaxEntPDF_eq_multivariateTPDFReal hγ_lo hγ_hi μ hV]
  exact TauCeti.Probability.integral_multivariateTPDFReal_eq_one μ hν0 (hV.smul hc)

/-- For `-2 / (d + 2) < γ < 0` and positive definite `V`, `studentMaxEntPDF γ μ V` is integrable
with respect to Lebesgue measure. -/
theorem integrable_studentMaxEntPDF {d : ℕ} {γ : ℝ} (hγ_lo : -2 / ((d : ℝ) + 2) < γ)
    (hγ_hi : γ < 0) (μ : EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : V.PosDef) :
    Integrable (studentMaxEntPDF γ μ V) volume := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_studentMaxEntPDF_eq_one hγ_lo hγ_hi μ hV]
  exact one_ne_zero

/-- For `-2 / (d + 2) < γ < 0` and positive definite `V`, `x ↦ ‖x‖ ^ 2 * studentMaxEntPDF γ μ V x`
is integrable. -/
theorem integrable_norm_sq_mul_studentMaxEntPDF {d : ℕ} {γ : ℝ}
    (hγ_lo : -2 / ((d : ℝ) + 2) < γ) (hγ_hi : γ < 0) (μ : EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    Integrable (fun x ↦ ‖x‖ ^ 2 * studentMaxEntPDF γ μ V x) volume := by
  set ν := studentDoF γ d
  have hν2 : 2 < ν := (two_lt_studentDoF_iff hγ_hi d).mpr hγ_lo
  have hν0 : 0 < ν := lt_trans zero_lt_two hν2
  set S := ((ν - 2) / ν) • V
  have hc : 0 < (ν - 2) / ν := div_pos (sub_pos.mpr hν2) hν0
  have hS : S.PosDef := hV.smul hc
  have hintP : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
      (TauCeti.Probability.multivariateTMeasure μ S ν) :=
    (TauCeti.Probability.integrable_norm_pow_multivariateTMeasure_iff (m := μ) hν0 hS.posSemidef
      2).mpr (Or.inr (by exact_mod_cast hν2))
  have hlt_top : ∀ᵐ x ∂volume, TauCeti.Probability.multivariateTPDF μ S ν x < ∞ :=
    .of_forall fun x ↦ by
      rw [TauCeti.Probability.multivariateTPDF_eq_ofReal]
      exact ENNReal.ofReal_lt_top
  rw [TauCeti.Probability.multivariateTMeasure_eq_withDensity μ hν0 hS,
    integrable_withDensity_iff (TauCeti.Probability.measurable_multivariateTPDF μ S ν)
      hlt_top] at hintP
  refine hintP.congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.toReal_multivariateTPDF,
    ← studentMaxEntPDF_eq_multivariateTPDFReal hγ_lo hγ_hi μ hV x]

/-- **Mean of `studentMaxEntPDF`**: for `-2 / (d + 2) < γ < 0` and positive definite `V`,
`∫ x, studentMaxEntPDF γ μ V x • x = μ`. -/
theorem integral_smul_studentMaxEntPDF_eq_mean {d : ℕ} {γ : ℝ}
    (hγ_lo : -2 / ((d : ℝ) + 2) < γ) (hγ_hi : γ < 0) (μ : EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    ∫ x, studentMaxEntPDF γ μ V x • x = μ := by
  have hν2 : 2 < studentDoF γ d := (two_lt_studentDoF_iff hγ_hi d).mpr hγ_lo
  have hν1 : 1 < studentDoF γ d := lt_trans one_lt_two hν2
  have hc : 0 < (studentDoF γ d - 2) / studentDoF γ d :=
    div_pos (sub_pos.mpr hν2) (lt_trans zero_lt_two hν2)
  rw [← integral_multivariateTMeasure_covScale_eq hγ_lo hγ_hi μ hV (fun x ↦ x)]
  exact TauCeti.Probability.integral_id_multivariateTMeasure hν1 (hV.smul hc).posSemidef

/-- **Covariance matrix entries of `studentMaxEntPDF`**: for `-2 / (d + 2) < γ < 0` and positive
definite `V`, `∫ x, (x i - μ i) * (x j - μ j) * studentMaxEntPDF γ μ V x = V i j`. -/
theorem integral_cov_studentMaxEntPDF {d : ℕ} {γ : ℝ} (hγ_lo : -2 / ((d : ℝ) + 2) < γ)
    (hγ_hi : γ < 0) (μ : EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    (i j : Fin d) :
    ∫ x, (x i - μ i) * (x j - μ j) * studentMaxEntPDF γ μ V x = V i j := by
  set ν := studentDoF γ d
  have hν2 : 2 < ν := (two_lt_studentDoF_iff hγ_hi d).mpr hγ_lo
  have hν1 : 1 < ν := lt_trans one_lt_two hν2
  have hν0 : 0 < ν := lt_trans zero_lt_two hν2
  set S := ((ν - 2) / ν) • V
  have hc : 0 < (ν - 2) / ν := div_pos (sub_pos.mpr hν2) hν0
  have hS : S.PosDef := hV.smul hc
  set P := TauCeti.Probability.multivariateTMeasure μ S ν
  have _ : IsProbabilityMeasure P :=
    TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure μ hν0 hS.posSemidef
  have hmem : MemLp id 2 P :=
    TauCeti.Probability.memLp_two_id_multivariateTMeasure hν2 hS.posSemidef
  have hmean : ∫ y, y ∂P = μ :=
    TauCeti.Probability.integral_id_multivariateTMeasure hν1 hS.posSemidef
  have hmean_coord (k : Fin d) : ∫ y, y k ∂P = μ k := by
    have hint : ∀ l : Fin d, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ y l) P := fun l ↦ by
      simpa only [id_eq, EuclideanSpace.coe_proj] using
        (hmem.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj l)).integrable one_le_two
    rw [← eval_integral_piLp hint k, hmean]
  have hcov : TauCeti.covMatrix P i j = V i j := by
    rw [ProbabilityTheory.covMatrix_multivariateTMeasure_covScale hν2 hV.posSemidef μ]
  rw [TauCeti.covMatrix_apply, ProbabilityTheory.covariance, hmean_coord i, hmean_coord j,
    integral_multivariateTMeasure_covScale_eq hγ_lo hγ_hi μ hV] at hcov
  rw [← hcov]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]

/-- **Expected squared Mahalanobis distance under `studentMaxEntPDF`**: for `-2 / (d + 2) < γ < 0`
and positive definite `V`, `∫ x, mahalanobisSq μ V x * studentMaxEntPDF γ μ V x = d`. -/
theorem integral_mahalanobisSq_mul_studentMaxEntPDF {d : ℕ} {γ : ℝ}
    (hγ_lo : -2 / ((d : ℝ) + 2) < γ) (hγ_hi : γ < 0) (μ : EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    ∫ x, ProbabilityTheory.mahalanobisSq μ V x * studentMaxEntPDF γ μ V x = (d : ℝ) := by
  set ν := studentDoF γ d
  have hν2 : 2 < ν := (two_lt_studentDoF_iff hγ_hi d).mpr hγ_lo
  have hν1 : 1 < ν := lt_trans one_lt_two hν2
  have hν0 : 0 < ν := lt_trans zero_lt_two hν2
  set S := ((ν - 2) / ν) • V
  have hc : 0 < (ν - 2) / ν := div_pos (sub_pos.mpr hν2) hν0
  have hS : S.PosDef := hV.smul hc
  set P := TauCeti.Probability.multivariateTMeasure μ S ν
  have _ : IsProbabilityMeasure P :=
    TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure μ hν0 hS.posSemidef
  have hmem : MemLp id 2 P :=
    TauCeti.Probability.memLp_two_id_multivariateTMeasure hν2 hS.posSemidef
  have htr := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix P hmem V⁻¹
  rw [TauCeti.Probability.integral_id_multivariateTMeasure hν1 hS.posSemidef,
    ProbabilityTheory.covMatrix_multivariateTMeasure_covScale hν2 hV.posSemidef μ,
    Matrix.nonsing_inv_mul V hV.det_pos.ne'.isUnit, Matrix.trace_one, Fintype.card_fin,
    integral_multivariateTMeasure_covScale_eq hγ_lo hγ_hi μ hV] at htr
  rw [← htr]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [mahalanobisSq_def, real_inner_comm, smul_eq_mul, mul_comm]

/-- **$(1 + \gamma)$-power integrability of `studentMaxEntPDF`**: for `-2 / (d + 2) < γ < 0` and
positive definite `V`, `x ↦ (studentMaxEntPDF γ μ V x) ^ (1 + γ)` is integrable on
`EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_rpow_studentMaxEntPDF {d : ℕ} {γ : ℝ} (hγ_lo : -2 / ((d : ℝ) + 2) < γ)
    (hγ_hi : γ < 0) (μ : EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : V.PosDef) :
    Integrable (fun x ↦ (studentMaxEntPDF γ μ V x) ^ (1 + γ)) volume := by
  set ν := studentDoF γ d
  have hν2 : 2 < ν := (two_lt_studentDoF_iff hγ_hi d).mpr hγ_lo
  have hν_sub : 0 < ν - 2 := sub_pos.mpr hν2
  have hdet : 0 < V.det := hV.det_pos
  set C := Real.Gamma ((ν + (d : ℝ)) / 2) /
    (Real.Gamma (ν / 2) * (Real.pi * (ν - 2)) ^ ((d : ℝ) / 2) * Real.sqrt V.det)
  have hC : 0 < C := by
    have hG1 : 0 < Real.Gamma ((ν + (d : ℝ)) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hG2 : 0 < Real.Gamma (ν / 2) := Real.Gamma_pos_of_pos (by positivity)
    dsimp only [C]
    positivity
  set C' := Real.Gamma ((ν - 2 + (d : ℝ)) / 2) /
    (Real.Gamma ((ν - 2) / 2) * ((ν - 2) * Real.pi) ^ ((d : ℝ) / 2) * Real.sqrt V.det)
  have hC' : 0 < C' := by
    have hG1 : 0 < Real.Gamma ((ν - 2 + (d : ℝ)) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hG2 : 0 < Real.Gamma ((ν - 2) / 2) := Real.Gamma_pos_of_pos (by positivity)
    dsimp only [C']
    positivity
  have hexp : -(ν + (d : ℝ)) / 2 * (1 + γ) = -((ν - 2 + (d : ℝ)) / 2) := by
    have he1 : -(-2 / γ - (d : ℝ) + (d : ℝ)) / 2 = γ⁻¹ := by ring
    have he2 : -((-2 / γ - (d : ℝ) - 2 + (d : ℝ)) / 2) = γ⁻¹ + 1 := by ring
    dsimp only [ν]
    rw [studentDoF_def, he1, he2, mul_add, mul_one, inv_mul_cancel₀ hγ_hi.ne]
  have hint_t : Integrable (TauCeti.Probability.multivariateTPDFReal μ V (ν - 2)) volume := by
    refine Integrable.of_integral_ne_zero ?_
    rw [TauCeti.Probability.integral_multivariateTPDFReal_eq_one μ hν_sub hV]
    exact one_ne_zero
  refine (hint_t.const_mul (C ^ (1 + γ) / C')).congr (.of_forall fun x ↦ ?_)
  dsimp only
  have hq : 0 ≤ ProbabilityTheory.mahalanobisSq μ V x := mahalanobisSq_nonneg hV.posSemidef μ x
  have hK : 0 < 1 + ProbabilityTheory.mahalanobisSq μ V x / (ν - 2) := by positivity
  rw [TauCeti.Probability.multivariateTPDFReal_of_posDef μ hν_sub hV x, Fintype.card_fin,
    studentMaxEntPDF_def]
  change C ^ (1 + γ) / C' *
      (C' * (1 + ProbabilityTheory.mahalanobisSq μ V x / (ν - 2)) ^ (-((ν - 2 + (d : ℝ)) / 2))) =
    (C * (1 + ProbabilityTheory.mahalanobisSq μ V x / (ν - 2)) ^ (-(ν + (d : ℝ)) / 2)) ^ (1 + γ)
  rw [Real.mul_rpow hC.le (Real.rpow_nonneg hK.le _), ← Real.rpow_mul hK.le, hexp]
  field_simp [hC'.ne']

/-! ### 4. Acceptance-Region Calibration Parameters and Constant Identity -/

/-- The calibrated deformation parameter $\gamma_R = 2 / (R^2 - d - 2)$ associated with squared
Mahalanobis acceptance radius $R^2$. -/
@[expose] def calibratedGamma (d : ℕ) (R : ℝ) : ℝ :=
  2 / (R ^ 2 - (d : ℝ) - 2)

/-- Unfolding lemma for `calibratedGamma`. -/
theorem calibratedGamma_def (d : ℕ) (R : ℝ) :
    calibratedGamma d R = 2 / (R ^ 2 - (d : ℝ) - 2) := rfl

/-- The calibrated boundary shape exponent $\alpha_R = (R^2 - d - 2) / 2 = 1 / \gamma_R$. -/
@[expose] def calibratedAlpha (d : ℕ) (R : ℝ) : ℝ :=
  (R ^ 2 - (d : ℝ) - 2) / 2

/-- Unfolding lemma for `calibratedAlpha`. -/
theorem calibratedAlpha_def (d : ℕ) (R : ℝ) :
    calibratedAlpha d R = (R ^ 2 - (d : ℝ) - 2) / 2 := rfl

/-- The calibrated normalizing constant
$C_{d,R} = \Gamma(R^2 / 2) / \{(\pi R^2)^{d/2} \Gamma((R^2 - d) / 2)\}$. -/
@[expose] def calibratedConst (d : ℕ) (R : ℝ) : ℝ :=
  Real.Gamma (R ^ 2 / 2) /
    ((Real.pi * R ^ 2) ^ ((d : ℝ) / 2) * Real.Gamma ((R ^ 2 - (d : ℝ)) / 2))

/-- Unfolding lemma for `calibratedConst`. -/
theorem calibratedConst_def (d : ℕ) (R : ℝ) :
    calibratedConst d R =
      Real.Gamma (R ^ 2 / 2) /
        ((Real.pi * R ^ 2) ^ ((d : ℝ) / 2) * Real.Gamma ((R ^ 2 - (d : ℝ)) / 2)) := rfl

/-- The prescribed Mahalanobis acceptance ellipsoid
$A_{\mu,V}(R) = \{x \in \mathbb{R}^d : Q_{\mu,V}(x) \le R^2\}$. -/
@[expose] def acceptanceEllipsoid {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ProbabilityTheory.mahalanobisSq μ V x ≤ R ^ 2}

/-- Unfolding lemma for `acceptanceEllipsoid`. -/
theorem acceptanceEllipsoid_def {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) (R : ℝ) :
    acceptanceEllipsoid μ V R = {x | ProbabilityTheory.mahalanobisSq μ V x ≤ R ^ 2} := rfl

/-- Membership in `acceptanceEllipsoid μ V R`. -/
@[simp, grind =]
theorem mem_acceptanceEllipsoid_iff {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ acceptanceEllipsoid μ V R ↔ ProbabilityTheory.mahalanobisSq μ V x ≤ R ^ 2 := Iff.rfl

/-- The calibrated reference density
$q_R(x; \mu, V) = (C_{d,R} / \sqrt{\det V}) (1 - Q_{\mu,V}(x) / R^2)_+^{\alpha_R}$. -/
@[expose] def calibratedRefPDF {d : ℕ} (R : ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (calibratedConst d R / Real.sqrt V.det) *
    (max (1 - ProbabilityTheory.mahalanobisSq μ V x / R ^ 2) 0) ^ (calibratedAlpha d R)

/-- Unfolding lemma for `calibratedRefPDF`. -/
theorem calibratedRefPDF_def {d : ℕ} (R : ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    calibratedRefPDF R μ V x =
      (calibratedConst d R / Real.sqrt V.det) *
        (max (1 - ProbabilityTheory.mahalanobisSq μ V x / R ^ 2) 0) ^ (calibratedAlpha d R) := rfl

/-- For `(d : ℝ) + 2 < R ^ 2`, `calibratedGamma d R` is strictly positive. -/
theorem calibratedGamma_pos {d : ℕ} {R : ℝ} (hR : (d : ℝ) + 2 < R ^ 2) :
    0 < calibratedGamma d R := by
  have hsub : 0 < R ^ 2 - (d : ℝ) - 2 := by linarith
  rw [calibratedGamma_def]
  positivity

/-- For `(d : ℝ) + 2 < R ^ 2`, `calibratedAlpha d R` is strictly positive. -/
theorem calibratedAlpha_pos {d : ℕ} {R : ℝ} (hR : (d : ℝ) + 2 < R ^ 2) :
    0 < calibratedAlpha d R := by
  have hsub : 0 < R ^ 2 - (d : ℝ) - 2 := by linarith
  rw [calibratedAlpha_def]
  positivity

/-- For `(d : ℝ) + 2 < R ^ 2`, `calibratedConst d R` is strictly positive. -/
theorem calibratedConst_pos {d : ℕ} {R : ℝ} (hR : (d : ℝ) + 2 < R ^ 2) :
    0 < calibratedConst d R := by
  have hR2 : 0 < R ^ 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hsub : 0 < R ^ 2 - (d : ℝ) := by linarith
  have hG1 : 0 < Real.Gamma (R ^ 2 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma ((R ^ 2 - (d : ℝ)) / 2) := Real.Gamma_pos_of_pos (by positivity)
  rw [calibratedConst_def]
  positivity

/-- Reciprocal identity `(calibratedGamma d R)⁻¹ = calibratedAlpha d R`. -/
@[simp, grind =]
theorem inv_calibratedGamma_eq_calibratedAlpha (d : ℕ) (R : ℝ) :
    (calibratedGamma d R)⁻¹ = calibratedAlpha d R := by
  rw [calibratedGamma_def, calibratedAlpha_def, inv_div]

/-- Evaluating `qGaussianRadiusSq` at `calibratedGamma d R` recovers `R ^ 2` when
`(d : ℝ) + 2 < R ^ 2`. -/
@[simp, grind =]
theorem qGaussianRadiusSq_calibratedGamma {d : ℕ} {R : ℝ} (hR : (d : ℝ) + 2 < R ^ 2) :
    qGaussianRadiusSq (calibratedGamma d R) d = R ^ 2 := by
  have hsub : R ^ 2 - (d : ℝ) - 2 ≠ 0 := by linarith
  rw [qGaussianRadiusSq_def, calibratedGamma_def]
  field_simp [hsub]
  ring

/-- For `0 < γ`, the squared support radius `qGaussianRadiusSq γ d` equals `R ^ 2` if and only if
`γ = calibratedGamma d R`. -/
theorem qGaussianRadiusSq_eq_iff {d : ℕ} {γ R : ℝ} (hγ : 0 < γ) :
    qGaussianRadiusSq γ d = R ^ 2 ↔ γ = calibratedGamma d R := by
  rw [qGaussianRadiusSq_def, calibratedGamma_def]
  constructor
  · intro h
    have hsub : R ^ 2 - (d : ℝ) - 2 = 2 / γ := by linarith
    rw [hsub]
    field_simp [hγ.ne']
  · intro h
    have hpos : 0 < 2 / (R ^ 2 - (d : ℝ) - 2) := h ▸ hγ
    have hsub : R ^ 2 - (d : ℝ) - 2 ≠ 0 := fun h0 ↦ by
      rw [h0, div_zero] at hpos
      exact lt_irrefl 0 hpos
    rw [h]
    field_simp [hsub]
    ring

/-- At `γ = calibratedGamma d R` (`(d : ℝ) + 2 < R ^ 2`), `qGaussianSlope` equals `(R ^ 2)⁻¹`. -/
@[simp, grind =]
theorem qGaussianSlope_calibratedGamma {d : ℕ} {R : ℝ} (hR : (d : ℝ) + 2 < R ^ 2) :
    qGaussianSlope (calibratedGamma d R) d = (R ^ 2)⁻¹ := by
  have hmul := qGaussianSlope_mul_qGaussianRadiusSq (calibratedGamma_pos hR) d
  rw [qGaussianRadiusSq_calibratedGamma hR] at hmul
  exact eq_inv_of_mul_eq_one_left hmul

/-- **Calibration normalizing constant identity**: for `(d : ℝ) + 2 < R ^ 2`,
`qGaussianConst (calibratedGamma d R) d = calibratedConst d R`. -/
theorem qGaussianConst_calibratedGamma {d : ℕ} {R : ℝ} (hR : (d : ℝ) + 2 < R ^ 2) :
    qGaussianConst (calibratedGamma d R) d = calibratedConst d R := by
  have hR2 : 0 < R ^ 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [qGaussianConst_def, qGaussianSlope_calibratedGamma hR,
    inv_calibratedGamma_eq_calibratedAlpha, calibratedAlpha_def, calibratedConst_def,
    Real.inv_rpow hR2.le, Real.mul_rpow hpi.le hR2.le]
  have ha1 : 1 + (R ^ 2 - (d : ℝ) - 2) / 2 + (d : ℝ) / 2 = R ^ 2 / 2 := by ring
  have ha2 : 1 + (R ^ 2 - (d : ℝ) - 2) / 2 = (R ^ 2 - (d : ℝ)) / 2 := by ring
  rw [ha1, ha2]
  have hpow : (R ^ 2) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hR2 _).ne'
  have hpipow : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hpi _).ne'
  have hG : Real.Gamma ((R ^ 2 - (d : ℝ)) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [hpow, hpipow, hG]

/-- **Calibrated reference density equals `qGaussianPDF` at `calibratedGamma d R`**: for
`(d : ℝ) + 2 < R ^ 2`, `calibratedRefPDF R μ V x = qGaussianPDF (calibratedGamma d R) μ V x`. -/
theorem calibratedRefPDF_eq_qGaussianPDF {d : ℕ} {R : ℝ} (hR : (d : ℝ) + 2 < R ^ 2)
    (μ : EuclideanSpace ℝ (Fin d)) (V : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    calibratedRefPDF R μ V x = qGaussianPDF (calibratedGamma d R) μ V x := by
  rw [calibratedRefPDF_def, qGaussianPDF_def, qGaussianConst_calibratedGamma hR,
    qGaussianSlope_calibratedGamma hR, one_div, inv_calibratedGamma_eq_calibratedAlpha,
    div_eq_inv_mul (ProbabilityTheory.mahalanobisSq μ V x) (R ^ 2)]

/-- **Endogenous acceptance ellipsoid of `calibratedRefPDF`**: for `(d : ℝ) + 2 < R ^ 2` and
positive definite `V`, the closure of the support of `calibratedRefPDF R μ V` is
`acceptanceEllipsoid μ V R`. -/
theorem closure_support_calibratedRefPDF {d : ℕ} {R : ℝ} (hR : (d : ℝ) + 2 < R ^ 2)
    (μ : EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    closure (Function.support (calibratedRefPDF R μ V)) = acceptanceEllipsoid μ V R := by
  have hfun : calibratedRefPDF R μ V = qGaussianPDF (calibratedGamma d R) μ V :=
    funext (calibratedRefPDF_eq_qGaussianPDF hR μ V)
  rw [hfun, closure_support_qGaussianPDF (calibratedGamma_pos hR) hV,
    qGaussianRadiusSq_calibratedGamma hR, acceptanceEllipsoid_def]

end Papers.arxiv_2607_16547

end
