module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Al Ghattas, Jiajun Bao, Daniel
   Sanz-Alonso, "Ensemble Kalman Filters with Resampling", arXiv:2308.08751 (v1),
   https://arxiv.org/abs/2308.08751, DOI: https://doi.org/10.1137/23M1594935. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08751.REnKFProcess

import Mathlib.Probability.Independence.Integration

/-!
# One-Step Fiberwise and Process-Lifted $L^q$ Bounds for $\mathsf{REnKF}$

Establishes $L^q$ square-root calculus helpers, quadratic trace inequality, one-step fiberwise
$L^q$ bounds on `renkfStepKernel`, process-lifted one-step $L^q$ bounds on `IsREnKFProcess`,
the initial step law, and the exact trace expectation of standard Gaussian sample covariance
matrices for *Ensemble Kalman Filters with Resampling* (`arXiv:2308.08751v1`), using standard
Lean axioms only.

## Main declarations

- `Papers.«arxiv-2308.08751».eLpNorm_const_mul_nonneg`,
  `Papers.«arxiv-2308.08751».eLpNorm_le_eLpNorm_double`,
  `Papers.«arxiv-2308.08751».eLpNorm_sqrt_two_mul_le`,
  `Papers.«arxiv-2308.08751».eLpNorm_sqrt_le`,
  `Papers.«arxiv-2308.08751».eLpNorm_sqrt_mul_sqrt_le`,
  `Papers.«arxiv-2308.08751».trace_conjTranspose_mul_posSemidef_le`: $L^q$ square-root helpers
  and congruence trace inequality.
- `Papers.«arxiv-2308.08751».fiber_eLpNorm_sampleMean_*`, `fiber_eLpNorm_sampleCov_*`,
  `fiber_eLpNorm_sampleCrossCov_*`, `fiber_eLpNorm_trace_CHat_le`: fiberwise one-step $L^q$
  bounds on `renkfStepKernel`.
- `Papers.«arxiv-2308.08751».process_eLpNorm_sampleMean_*`, `process_eLpNorm_sampleCov_*`,
  `process_eLpNorm_sampleCrossCov_*`, `process_eLpNorm_trace_CHat_le`: process-lifted one-step
  $L^q$ bounds on `IsREnKFProcess`.
- `Papers.«arxiv-2308.08751».map_stepNoise_zero`,
  `Papers.«arxiv-2308.08751».integral_trace_sampleCov_stdGaussian`,
  `Papers.«arxiv-2308.08751».eLpNorm_one_trace_sampleCov_stdGaussian`: initial step law and
  exact trace expectation of standard Gaussian sample covariance.

## Source correspondence

- `main.tex`: Sections 5.2 (`\label{ssec:base}`) and 5.3
  (`\label{ssec:induction}`, `\label{sssec:covtracebound}`), combining
  `\label{lem:GaussianTraceLqBound}`, `\label{lem:TraceConcentration2}`, and
  `\label{lem:CrossCovarianceBound}` along the one-step resampling transition kernel.
-/

public section

namespace Papers.arxiv_2308_08751

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal
  RealInnerProductSpace Topology

/-! ### 1. $L^q$ and Square-Root Calculus Helpers + Quadratic Trace Inequality -/

section LpSqrtHelpers

/-- Scaling `eLpNorm` by a nonnegative real constant pulls out `ENNReal.ofReal c`. -/
theorem eLpNorm_const_mul_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ c * f ω) p P = ENNReal.ofReal c * eLpNorm f p P := by
  change eLpNorm (c • f) p P = _
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hc]

/-- On a probability space, `L^q` norm is bounded by `L^{2q}` norm for `0 < q`. -/
theorem eLpNorm_le_eLpNorm_double {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} [IsProbabilityMeasure P] (f : Ω → E) {q : ℝ} (hq : 0 < q) :
    eLpNorm f (ENNReal.ofReal q) P ≤ eLpNorm f (ENNReal.ofReal (2 * q)) P :=
  MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le
    (ENNReal.ofReal_le_ofReal (by linarith [hq]))

/-- Square-root `L^{2q}` bound from an `L^q` bound on a nonnegative a.e. function. -/
theorem eLpNorm_sqrt_two_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : Ω → ℝ} {q B : ℝ} (hq : 0 < q) (hB : 0 ≤ B)
    (ha : AEStronglyMeasurable a P) (ha_nn : 0 ≤ᵐ[P] a)
    (hle : eLpNorm a (ENNReal.ofReal q) P ≤ ENNReal.ofReal B) :
    eLpNorm (fun ω ↦ Real.sqrt (a ω)) (ENNReal.ofReal (2 * q)) P ≤
      ENNReal.ofReal (Real.sqrt B) := by
  have hs : AEStronglyMeasurable (fun ω ↦ Real.sqrt (a ω)) P :=
    Real.continuous_sqrt.comp_aestronglyMeasurable ha
  have hsq : eLpNorm (fun ω ↦ Real.sqrt (a ω)) (ENNReal.ofReal (2 * q)) P ^ 2 ≤
      ENNReal.ofReal (Real.sqrt B) ^ 2 := by
    rw [← eLpNorm_sq_eq hs hq]
    have hae : (fun ω ↦ Real.sqrt (a ω) ^ 2) =ᵐ[P] a := by
      filter_upwards [ha_nn] with ω hω
      exact Real.sq_sqrt hω
    rw [eLpNorm_congr_ae hae]
    refine hle.trans_eq ?_
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg B), Real.sq_sqrt hB]
  have hrpow := ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul] at hrpow
  norm_num at hrpow
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hrpow
  exact hrpow

/-- Square-root `L^q` bound from an `L^q` bound on a probability space. -/
theorem eLpNorm_sqrt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : Ω → ℝ} {q B : ℝ} (hq : 0 < q) (hB : 0 ≤ B)
    (ha : AEStronglyMeasurable a P) (ha_nn : 0 ≤ᵐ[P] a)
    (hle : eLpNorm a (ENNReal.ofReal q) P ≤ ENNReal.ofReal B) :
    eLpNorm (fun ω ↦ Real.sqrt (a ω)) (ENNReal.ofReal q) P ≤ ENNReal.ofReal (Real.sqrt B) :=
  (eLpNorm_le_eLpNorm_double (fun ω ↦ Real.sqrt (a ω)) hq).trans
    (eLpNorm_sqrt_two_mul_le hq hB ha ha_nn hle)

/-- Product of two square roots bounded in `L^q` via Cauchy–Schwarz (`1 ≤ q`). -/
theorem eLpNorm_sqrt_mul_sqrt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b : Ω → ℝ} {q A B : ℝ} (hq : 1 ≤ q) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : AEStronglyMeasurable a P) (hb : AEStronglyMeasurable b P)
    (ha_nn : 0 ≤ᵐ[P] a) (hb_nn : 0 ≤ᵐ[P] b)
    (hleA : eLpNorm a (ENNReal.ofReal q) P ≤ ENNReal.ofReal A)
    (hleB : eLpNorm b (ENNReal.ofReal q) P ≤ ENNReal.ofReal B) :
    eLpNorm (fun ω ↦ Real.sqrt (a ω) * Real.sqrt (b ω)) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (Real.sqrt A * Real.sqrt B) := by
  have hq0 : 0 < q := by linarith
  have hsa : AEStronglyMeasurable (fun ω ↦ Real.sqrt (a ω)) P :=
    Real.continuous_sqrt.comp_aestronglyMeasurable ha
  have hsb : AEStronglyMeasurable (fun ω ↦ Real.sqrt (b ω)) P :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hb
  calc eLpNorm (fun ω ↦ Real.sqrt (a ω) * Real.sqrt (b ω)) (ENNReal.ofReal q) P
      ≤ eLpNorm (fun ω ↦ Real.sqrt (a ω)) (ENNReal.ofReal (2 * q)) P *
          eLpNorm (fun ω ↦ Real.sqrt (b ω)) (ENNReal.ofReal (2 * q)) P :=
        eLpNorm_mul_le_eLpNorm_two_mul_eLpNorm_two hq hsa hsb
    _ ≤ ENNReal.ofReal (Real.sqrt A) * ENNReal.ofReal (Real.sqrt B) :=
        mul_le_mul' (eLpNorm_sqrt_two_mul_le hq0 hA ha ha_nn hleA)
          (eLpNorm_sqrt_two_mul_le hq0 hB hb hb_nn hleB)
    _ = ENNReal.ofReal (Real.sqrt A * Real.sqrt B) :=
        (ENNReal.ofReal_mul (Real.sqrt_nonneg A)).symm

/-- Congruence trace inequality: `Tr(A S Aᵀ) ≤ ‖A‖ ^ 2 * Tr(S)` for PSD `S`. -/
theorem trace_conjTranspose_mul_posSemidef_le {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℝ) {S : Matrix d d ℝ} (hS : S.PosSemidef) :
    (A * S * Aᵀ).trace ≤ ‖A‖ ^ 2 * S.trace := by
  have hAT : ‖Aᵀ‖ = ‖A‖ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose A
  calc (A * S * Aᵀ).trace
      = ((Aᵀ * A) * S).trace := by rw [Matrix.trace_mul_comm (A * S) Aᵀ, Matrix.mul_assoc]
    _ ≤ ‖Aᵀ * A‖ * S.trace := trace_mul_le_l2_opNorm_mul_trace (Aᵀ * A) hS
    _ ≤ (‖Aᵀ‖ * ‖A‖) * S.trace :=
        mul_le_mul_of_nonneg_right (l2_opNorm_mul_le Aᵀ A) hS.trace_nonneg
    _ = ‖A‖ ^ 2 * S.trace := by rw [hAT, sq]

end LpSqrtHelpers

/-! ### 2. Fiberwise One-Step $L^q$ Bounds on `renkfStepKernel` -/

section FiberwiseBounds

private lemma indepFun_toLp_pair {Ω d k : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {f : Ω → Fin N → d → ℝ} {g : Ω → Fin N → k → ℝ} (hind : IndepFun f g P) :
    IndepFun (fun ω n ↦ WithLp.toLp 2 (f ω n)) (fun ω n ↦ WithLp.toLp 2 (g ω n)) P := by
  have hf : Measurable (fun x : Fin N → d → ℝ ↦ fun n ↦ WithLp.toLp 2 (x n)) :=
    measurable_pi_iff.mpr fun n ↦ (WithLp.measurable_toLp 2 (d → ℝ)).comp (measurable_pi_apply n)
  have hg : Measurable (fun y : Fin N → k → ℝ ↦ fun n ↦ WithLp.toLp 2 (y n)) :=
    measurable_pi_iff.mpr fun n ↦ (WithLp.measurable_toLp 2 (k → ℝ)).comp (measurable_pi_apply n)
  exact hind.comp hf hg

private lemma l2_opNorm_mul_sqrt_effectiveDim_div_eq {d : Type*} [Fintype d] [DecidableEq d]
    {S : Matrix d d ℝ} (hS : S.PosSemidef) (N : ℕ) :
    ‖S‖ * Real.sqrt (effectiveDim S / N) = Real.sqrt (‖S‖ * S.trace / N) := by
  calc ‖S‖ * Real.sqrt (effectiveDim S / N)
      = Real.sqrt (‖S‖ ^ 2) * Real.sqrt (effectiveDim S / N) := by
        rw [Real.sqrt_sq (norm_nonneg S)]
    _ = Real.sqrt (‖S‖ ^ 2 * (effectiveDim S / N)) := (Real.sqrt_mul (sq_nonneg _) _).symm
    _ = Real.sqrt (‖S‖ * (‖S‖ * effectiveDim S) / N) := by congr 1; ring
    _ = Real.sqrt (‖S‖ * S.trace / N) := by rw [← trace_eq_l2_opNorm_mul_effectiveDim hS]

/-- Fiberwise $L^q$ bound on the resampled ensemble sample mean error `|ū - m|₂`. -/
theorem fiber_eLpNorm_sampleMean_u_sub_le {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ} {N : ℕ}
    (hN : 0 < N) {m : d → ℝ} {S : Matrix d d ℝ} (hS : S.PosSemidef) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun w : REnKFStepNoise d k N ↦ vecL2Norm (sampleMean w.1 - m))
        (ENNReal.ofReal q) (renkfStepKernel d k Ξ Γ N (m, S)) ≤
      ENNReal.ofReal (gaussianMeanLqConst q * Real.sqrt (S.trace / N)) :=
  eLpNorm_sampleMean_sub_le hN (iIndepFun_renkfStepKernel_u Ξ Γ N m S)
    (hasLaw_renkfStepKernel_u Ξ Γ N m S) hS hq

private lemma hasLaw_renkfStepKernel_xi' {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (N : ℕ)
    (m : d → ℝ) (S : Matrix d d ℝ) (n : Fin N) :
    HasLaw (fun w : REnKFStepNoise d k N ↦ WithLp.toLp 2 (w.2.1 n))
      (multivariateGaussian (WithLp.toLp 2 (0 : d → ℝ)) Ξ)
      (renkfStepKernel d k Ξ Γ N (m, S)) := by
  rw [show WithLp.toLp 2 (0 : d → ℝ) = 0 by ext; simp]
  exact hasLaw_renkfStepKernel_xi Ξ Γ N m S n

private lemma hasLaw_renkfStepKernel_eta' {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (N : ℕ)
    (m : d → ℝ) (S : Matrix d d ℝ) (n : Fin N) :
    HasLaw (fun w : REnKFStepNoise d k N ↦ WithLp.toLp 2 (w.2.2 n))
      (multivariateGaussian (WithLp.toLp 2 (0 : k → ℝ)) Γ)
      (renkfStepKernel d k Ξ Γ N (m, S)) := by
  rw [show WithLp.toLp 2 (0 : k → ℝ) = 0 by ext; simp]
  exact hasLaw_renkfStepKernel_eta Ξ Γ N m S n

/-- Fiberwise $L^q$ bound on the forecast noise sample mean `|\bar{ξ}|₂`. -/
theorem fiber_eLpNorm_sampleMean_xi_le {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ} {N : ℕ}
    (hN : 0 < N) {m : d → ℝ} {S : Matrix d d ℝ} (hΞ : Ξ.PosSemidef) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun w : REnKFStepNoise d k N ↦ vecL2Norm (sampleMean w.2.1))
        (ENNReal.ofReal q) (renkfStepKernel d k Ξ Γ N (m, S)) ≤
      ENNReal.ofReal (gaussianMeanLqConst q * Real.sqrt (Ξ.trace / N)) := by
  simpa only [sub_zero] using
    eLpNorm_sampleMean_sub_le hN (iIndepFun_renkfStepKernel_xi Ξ Γ N m S)
      (hasLaw_renkfStepKernel_xi' Ξ Γ N m S) hΞ hq

/-- Fiberwise $L^q$ bound on the observation perturbation sample mean `|\bar{η}|₂`. -/
theorem fiber_eLpNorm_sampleMean_eta_le {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ} {N : ℕ}
    (hN : 0 < N) {m : d → ℝ} {S : Matrix d d ℝ} (hΓ : Γ.PosSemidef) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun w : REnKFStepNoise d k N ↦ vecL2Norm (sampleMean w.2.2))
        (ENNReal.ofReal q) (renkfStepKernel d k Ξ Γ N (m, S)) ≤
      ENNReal.ofReal (gaussianMeanLqConst q * Real.sqrt (Γ.trace / N)) := by
  simpa only [sub_zero] using
    eLpNorm_sampleMean_sub_le hN (iIndepFun_renkfStepKernel_eta Ξ Γ N m S)
      (hasLaw_renkfStepKernel_eta' Ξ Γ N m S) hΓ hq

/-- Fiberwise $L^q$ bound on the resampled ensemble sample covariance error
`‖\widehat{S} - S‖`. -/
theorem fiber_eLpNorm_sampleCov_u_sub_le {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ} {N : ℕ}
    (hN : 0 < N) {m : d → ℝ} {S : Matrix d d ℝ} (hS : S.PosSemidef)
    (hNeff : effectiveDim S ≤ (N : ℝ)) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun w : REnKFStepNoise d k N ↦ ‖sampleCov w.1 - S‖)
        (ENNReal.ofReal q) (renkfStepKernel d k Ξ Γ N (m, S)) ≤
      ENNReal.ofReal (centeredSampleCovLqConst q * Real.sqrt (‖S‖ * S.trace / N)) := by
  have h := eLpNorm_sampleCov_sub_sqrt_le hN (iIndepFun_renkfStepKernel_u Ξ Γ N m S)
    (hasLaw_renkfStepKernel_u Ξ Γ N m S) hS hNeff hq
  rwa [mul_assoc, l2_opNorm_mul_sqrt_effectiveDim_div_eq hS N] at h

/-- Fiberwise $L^q$ bound on the forecast noise sample covariance error
`‖\widehat{\Xi} - \Xi‖`. -/
theorem fiber_eLpNorm_sampleCov_xi_sub_le {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ} {N : ℕ}
    (hN : 0 < N) {m : d → ℝ} {S : Matrix d d ℝ} (hΞ : Ξ.PosSemidef)
    (hNΞ : effectiveDim Ξ ≤ (N : ℝ)) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun w : REnKFStepNoise d k N ↦ ‖sampleCov w.2.1 - Ξ‖)
        (ENNReal.ofReal q) (renkfStepKernel d k Ξ Γ N (m, S)) ≤
      ENNReal.ofReal (centeredSampleCovLqConst q * ‖Ξ‖ * Real.sqrt (effectiveDim Ξ / N)) :=
  eLpNorm_sampleCov_sub_sqrt_le hN (iIndepFun_renkfStepKernel_xi Ξ Γ N m S)
    (hasLaw_renkfStepKernel_xi' Ξ Γ N m S) hΞ hNΞ hq

/-- Fiberwise $L^q$ bound on the observation noise sample covariance error
`‖\widehat{\Gamma} - \Gamma‖`. -/
theorem fiber_eLpNorm_sampleCov_eta_sub_le {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ} {N : ℕ}
    (hN : 0 < N) {m : d → ℝ} {S : Matrix d d ℝ} (hΓ : Γ.PosSemidef)
    (hNΓ : effectiveDim Γ ≤ (N : ℝ)) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun w : REnKFStepNoise d k N ↦ ‖sampleCov w.2.2 - Γ‖)
        (ENNReal.ofReal q) (renkfStepKernel d k Ξ Γ N (m, S)) ≤
      ENNReal.ofReal (centeredSampleCovLqConst q * ‖Γ‖ * Real.sqrt (effectiveDim Γ / N)) :=
  eLpNorm_sampleCov_sub_sqrt_le hN (iIndepFun_renkfStepKernel_eta Ξ Γ N m S)
    (hasLaw_renkfStepKernel_eta' Ξ Γ N m S) hΓ hNΓ hq

/-- Fiberwise $L^q$ bound on the sample cross-covariance `‖\widehat{C}_{u\xi}‖`. -/
theorem fiber_eLpNorm_sampleCrossCov_u_xi_le {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ} {N : ℕ}
    (hN : 0 < N) {m : d → ℝ} {S : Matrix d d ℝ} (hS : S.PosSemidef) (hΞ : Ξ.PosSemidef)
    (hNeff : effectiveDim S ≤ (N : ℝ)) (hNΞ : effectiveDim Ξ ≤ (N : ℝ))
    {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun w : REnKFStepNoise d k N ↦ ‖sampleCrossCov w.1 w.2.1‖)
        (ENNReal.ofReal q) (renkfStepKernel d k Ξ Γ N (m, S)) ≤
      ENNReal.ofReal (gaussianCrossCovLqConst q *
        max (Real.sqrt (‖Ξ‖ * S.trace / N)) (Real.sqrt (‖S‖ * Ξ.trace / N))) :=
  eLpNorm_sampleCrossCov_scaled_le hN (iIndepFun_renkfStepKernel_u Ξ Γ N m S)
    (iIndepFun_renkfStepKernel_xi Ξ Γ N m S)
    (indepFun_toLp_pair (indepFun_renkfStepKernel_u_xi Ξ Γ N m S))
    (hasLaw_renkfStepKernel_u Ξ Γ N m S) (hasLaw_renkfStepKernel_xi Ξ Γ N m S)
    hS hΞ hNeff hNΞ hq

/-- Fiberwise $L^q$ bound on the sample cross-covariance `‖\widehat{C}_{u\eta}‖`. -/
theorem fiber_eLpNorm_sampleCrossCov_u_eta_le {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ} {N : ℕ}
    (hN : 0 < N) {m : d → ℝ} {S : Matrix d d ℝ} (hS : S.PosSemidef) (hΓ : Γ.PosSemidef)
    (hNeff : effectiveDim S ≤ (N : ℝ)) (hNΓ : effectiveDim Γ ≤ (N : ℝ))
    {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun w : REnKFStepNoise d k N ↦ ‖sampleCrossCov w.1 w.2.2‖)
        (ENNReal.ofReal q) (renkfStepKernel d k Ξ Γ N (m, S)) ≤
      ENNReal.ofReal (gaussianCrossCovLqConst q *
        max (Real.sqrt (‖Γ‖ * S.trace / N)) (Real.sqrt (‖S‖ * Γ.trace / N))) :=
  eLpNorm_sampleCrossCov_scaled_le hN (iIndepFun_renkfStepKernel_u Ξ Γ N m S)
    (iIndepFun_renkfStepKernel_eta Ξ Γ N m S)
    (indepFun_toLp_pair (indepFun_renkfStepKernel_u_eta Ξ Γ N m S))
    (hasLaw_renkfStepKernel_u Ξ Γ N m S) (hasLaw_renkfStepKernel_eta Ξ Γ N m S)
    hS hΓ hNeff hNΓ hq

/-- Fiberwise $L^q$ bound on the sample cross-covariance `‖\widehat{C}_{\xi\eta}‖`. -/
theorem fiber_eLpNorm_sampleCrossCov_xi_eta_le {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ} {N : ℕ}
    (hN : 0 < N) {m : d → ℝ} {S : Matrix d d ℝ} (hΞ : Ξ.PosSemidef) (hΓ : Γ.PosSemidef)
    (hNΞ : effectiveDim Ξ ≤ (N : ℝ)) (hNΓ : effectiveDim Γ ≤ (N : ℝ))
    {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun w : REnKFStepNoise d k N ↦ ‖sampleCrossCov w.2.1 w.2.2‖)
        (ENNReal.ofReal q) (renkfStepKernel d k Ξ Γ N (m, S)) ≤
      ENNReal.ofReal (gaussianCrossCovLqConst q * Real.sqrt (‖Γ‖ * ‖Ξ‖) *
        max (Real.sqrt (effectiveDim Ξ / N)) (Real.sqrt (effectiveDim Γ / N))) := by
  have hbase := eLpNorm_sampleCrossCov_scaled_le hN (iIndepFun_renkfStepKernel_xi Ξ Γ N m S)
    (iIndepFun_renkfStepKernel_eta Ξ Γ N m S)
    (indepFun_toLp_pair (indepFun_renkfStepKernel_xi_eta Ξ Γ N m S))
    (hasLaw_renkfStepKernel_xi' Ξ Γ N m S) (hasLaw_renkfStepKernel_eta Ξ Γ N m S)
    hΞ hΓ hNΞ hNΓ hq
  have h1 : Real.sqrt (‖Γ‖ * Ξ.trace / N) =
      Real.sqrt (‖Γ‖ * ‖Ξ‖) * Real.sqrt (effectiveDim Ξ / N) := by
    rw [trace_eq_l2_opNorm_mul_effectiveDim hΞ,
      show ‖Γ‖ * (‖Ξ‖ * effectiveDim Ξ) / N = (‖Γ‖ * ‖Ξ‖) * (effectiveDim Ξ / N) by ring,
      Real.sqrt_mul (mul_nonneg (norm_nonneg Γ) (norm_nonneg Ξ))]
  have h2 : Real.sqrt (‖Ξ‖ * Γ.trace / N) =
      Real.sqrt (‖Γ‖ * ‖Ξ‖) * Real.sqrt (effectiveDim Γ / N) := by
    rw [trace_eq_l2_opNorm_mul_effectiveDim hΓ,
      show ‖Ξ‖ * (‖Γ‖ * effectiveDim Γ) / N = (‖Γ‖ * ‖Ξ‖) * (effectiveDim Γ / N) by ring,
      Real.sqrt_mul (mul_nonneg (norm_nonneg Γ) (norm_nonneg Ξ))]
  refine hbase.trans_eq ?_
  rw [h1, h2, ← mul_max_of_nonneg _ _ (Real.sqrt_nonneg _), ← mul_assoc]

/-- Fiberwise $L^q$ bound on the forecast covariance trace `Tr(\widehat{C})`. -/
theorem fiber_eLpNorm_trace_CHat_le {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] {A Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ} {N : ℕ}
    (hN : 0 < N) {m : d → ℝ} {S : Matrix d d ℝ} (hS : S.PosSemidef) (hΞ : Ξ.PosSemidef)
    {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun w : REnKFStepNoise d k N ↦ (renkfCycleForecastCov A w).trace)
        (ENNReal.ofReal q) (renkfStepKernel d k Ξ Γ N (m, S)) ≤
      ENNReal.ofReal ((2 * gaussianTraceLqConst q + 2) * (‖A‖ ^ 2 * S.trace + Ξ.trace)) := by
  have hASAΞ : (A * S * Aᵀ + Ξ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hS.mul_mul_conjTranspose_same A).add hΞ
  have hbase := eLpNorm_trace_sampleCov_le hN
    (iIndepFun_renkfCycleForecastParticles A Ξ Γ N m S)
    (hasLaw_renkfCycleForecastParticles A Ξ Γ N m hS hΞ) hASAΞ hq
  have hc_nn : 0 ≤ 2 * gaussianTraceLqConst q + 2 := by
    have _ := gaussianTraceLqConst_pos (by linarith : 0 < q)
    linarith
  have htr : (A * S * Aᵀ + Ξ).trace ≤ ‖A‖ ^ 2 * S.trace + Ξ.trace := by
    rw [Matrix.trace_add]
    exact add_le_add_left (trace_conjTranspose_mul_posSemidef_le A hS) _
  simp_rw [renkfCycleForecastCov_def]
  exact hbase.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left htr hc_nn))

end FiberwiseBounds

/-! ### 3. Process-Lifted One-Step $L^q$ Bounds on `IsREnKFProcess` -/

section ProcessStepBounds

private lemma measurable_vecL2Norm {d : Type*} [Fintype d] :
    Measurable (vecL2Norm : (d → ℝ) → ℝ) := by
  have h : (vecL2Norm : (d → ℝ) → ℝ) = fun v ↦ ‖(WithLp.toLp 2 v : EuclideanSpace ℝ d)‖ := by
    funext v; exact vecL2Norm_def v
  rw [h]
  exact (WithLp.measurable_toLp 2 (d → ℝ)).norm

private lemma measurable_matrix_trace {d : Type*} [Fintype d] :
    Measurable (Matrix.trace : Matrix d d ℝ → ℝ) := by
  have h : (Matrix.trace : Matrix d d ℝ → ℝ) = fun M ↦ ∑ i : d, M i i := rfl
  rw [h]
  exact Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp (measurable_pi_apply i)

private lemma measurable_matrix_l2_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    Measurable (fun M : Matrix m n ℝ ↦ ‖M‖) :=
  continuous_norm.measurable

private lemma eLpNorm_step_le_const {Ω d k : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℝ} {A : Matrix d d ℝ} {H : Matrix k d ℝ}
    {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ} {μ₀ : d → ℝ} {S₀ : Matrix d d ℝ}
    {y : ℕ → k → ℝ} {N : ℕ} (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N)
    (hS₀ : S₀.PosSemidef) (hNeff₀ : effectiveDim S₀ ≤ (N : ℝ)) (hφ : φ = 0 ∨ φ = 1)
    (hΓ : Γ.PosDef) {q : ℝ} (hq : 0 < q)
    {f : REnKFStepNoise d k N → ℝ} (hf_meas : Measurable f) {c : ℝ} (hc : 0 ≤ c)
    (hfiber : ∀ m S, S.PosSemidef → effectiveDim S ≤ (N : ℝ) →
      eLpNorm f (ENNReal.ofReal q) (renkfStepKernel d k Ξ Γ N (m, S)) ≤ ENNReal.ofReal c)
    (j : ℕ) :
    eLpNorm (fun ω ↦ f (proc.stepNoise j ω)) (ENNReal.ofReal q) P ≤ ENNReal.ofReal c := by
  have hstep := eLpNorm_step_le_of_fiber proc hS₀ hNeff₀ hφ hΓ hq
    (f := fun _ w ↦ f w) (hf_meas.comp measurable_snd) measurable_const
    (fun _ _ ↦ hc) hfiber j
  refine hstep.trans_eq ?_
  rw [eLpNorm_const_of_isProbabilityMeasure c hq, abs_of_nonneg hc]

private lemma eLpNorm_SHat_trace_div_le {Ω d k : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k]
    {P : Measure Ω} [IsFiniteMeasure P] {φ : ℝ} {A : Matrix d d ℝ} {H : Matrix k d ℝ}
    {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ} {μ₀ : d → ℝ} {S₀ : Matrix d d ℝ}
    {y : ℕ → k → ℝ} {N : ℕ} (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N)
    {q Btr : ℝ} (j : ℕ)
    (hStr : eLpNorm (fun ω ↦ |(proc.SHat j ω).trace|) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal Btr) :
    eLpNorm (fun ω ↦ |(proc.SHat j ω).trace| / N) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (Btr / N) := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have heq : (fun ω ↦ |(proc.SHat j ω).trace| / N) =
      fun ω ↦ (N : ℝ)⁻¹ * |(proc.SHat j ω).trace| := by
    funext ω; rw [div_eq_inv_mul]
  rw [heq, eLpNorm_const_mul_nonneg hN0, div_eq_inv_mul, ENNReal.ofReal_mul hN0]
  exact mul_le_mul' le_rfl hStr

private lemma eLpNorm_sqrt_SHat_trace_div_le {Ω d k : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℝ} {A : Matrix d d ℝ} {H : Matrix k d ℝ}
    {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ} {μ₀ : d → ℝ} {S₀ : Matrix d d ℝ}
    {y : ℕ → k → ℝ} {N : ℕ} (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N)
    {q Btr : ℝ} (hq : 0 < q) (hBtr : 0 ≤ Btr) (j : ℕ)
    (hStr : eLpNorm (fun ω ↦ |(proc.SHat j ω).trace|) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal Btr) :
    eLpNorm (fun ω ↦ Real.sqrt (|(proc.SHat j ω).trace| / N)) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (Real.sqrt (Btr / N)) :=
  eLpNorm_sqrt_le hq (div_nonneg hBtr (Nat.cast_nonneg N))
    ((continuous_abs.measurable.comp
      (measurable_matrix_trace.comp (proc.measurable_SHat j))).div_const
        (N : ℝ)).aestronglyMeasurable
    (ae_of_all P fun _ ↦ div_nonneg (abs_nonneg _) (Nat.cast_nonneg N))
    (eLpNorm_SHat_trace_div_le proc j hStr)

/-- Process-lifted $L^q$ bound on the resampled ensemble sample mean error
`|ū^{(j)} - \widehat{μ}^{(j)}|₂`. -/
theorem process_eLpNorm_sampleMean_u_sub_le {Ω d k : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℝ} {A : Matrix d d ℝ} {H : Matrix k d ℝ}
    {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ} {μ₀ : d → ℝ} {S₀ : Matrix d d ℝ}
    {y : ℕ → k → ℝ} {N : ℕ} (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N)
    (hS₀ : S₀.PosSemidef) (hNeff₀ : effectiveDim S₀ ≤ (N : ℝ)) (hφ : φ = 0 ∨ φ = 1)
    (hΓ : Γ.PosDef) (hN : 0 < N) {q : ℝ} (hq : 1 ≤ q) (j : ℕ)
    {Btr : ℝ} (hBtr : 0 ≤ Btr)
    (hStr : eLpNorm (fun ω ↦ |(proc.SHat j ω).trace|) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal Btr) :
    eLpNorm (fun ω ↦ vecL2Norm (sampleMean (proc.uResampled j ω) - proc.μHat j ω))
        (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (gaussianMeanLqConst q * Real.sqrt (Btr / N)) := by
  have hq0 : 0 < q := by linarith
  let f : ((d → ℝ) × Matrix d d ℝ) → REnKFStepNoise d k N → ℝ :=
    fun p w ↦ vecL2Norm (sampleMean w.1 - p.1)
  let B : (d → ℝ) → Matrix d d ℝ → ℝ :=
    fun _ S ↦ gaussianMeanLqConst q * Real.sqrt (|S.trace| / N)
  have hf_meas : Measurable (Function.uncurry f) :=
    measurable_vecL2Norm.comp
      ((measurable_sampleMean.comp (measurable_fst.comp measurable_snd)).sub
        (measurable_fst.comp measurable_fst))
  have hB_meas : Measurable (Function.uncurry B) :=
    measurable_const.mul
      (((continuous_abs.measurable.comp
        (measurable_matrix_trace.comp measurable_snd)).div_const (N : ℝ)).sqrt)
  have hstep := eLpNorm_step_le_of_fiber proc hS₀ hNeff₀ hφ hΓ hq0 hf_meas hB_meas
    (fun _ _ ↦ mul_nonneg (gaussianMeanLqConst_pos q).le (Real.sqrt_nonneg _))
    (fun m S hS _ ↦ (fiber_eLpNorm_sampleMean_u_sub_le hN hS hq).trans_eq (by
      simp [B, abs_of_nonneg hS.trace_nonneg])) j
  rw [show (fun ω ↦ vecL2Norm (sampleMean (proc.uResampled j ω) - proc.μHat j ω)) =
      fun ω ↦ f (proc.μHat j ω, proc.SHat j ω) (proc.stepNoise j ω) from
    funext fun ω ↦ by simp [f]]
  refine hstep.trans ?_
  change eLpNorm (fun ω ↦ gaussianMeanLqConst q *
      Real.sqrt (|(proc.SHat j ω).trace| / N)) (ENNReal.ofReal q) P ≤ _
  rw [eLpNorm_const_mul_nonneg (gaussianMeanLqConst_pos q).le,
    ENNReal.ofReal_mul (gaussianMeanLqConst_pos q).le]
  exact mul_le_mul' le_rfl (eLpNorm_sqrt_SHat_trace_div_le proc hq0 hBtr j hStr)

/-- Process-lifted $L^q$ bound on the forecast noise sample mean `|\bar{ξ}^{(j+1)}|₂`. -/
theorem process_eLpNorm_sampleMean_xi_le {Ω d k : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℝ} {A : Matrix d d ℝ} {H : Matrix k d ℝ}
    {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ} {μ₀ : d → ℝ} {S₀ : Matrix d d ℝ}
    {y : ℕ → k → ℝ} {N : ℕ} (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N)
    (hS₀ : S₀.PosSemidef) (hNeff₀ : effectiveDim S₀ ≤ (N : ℝ)) (hφ : φ = 0 ∨ φ = 1)
    (hΓ : Γ.PosDef) (hN : 0 < N) (hΞ : Ξ.PosSemidef) {q : ℝ} (hq : 1 ≤ q) (j : ℕ) :
    eLpNorm (fun ω ↦ vecL2Norm (sampleMean (proc.xiNoise j ω))) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (gaussianMeanLqConst q * Real.sqrt (Ξ.trace / N)) := by
  simpa only [IsREnKFProcess.stepNoise_snd_fst] using
    eLpNorm_step_le_const proc hS₀ hNeff₀ hφ hΓ (by linarith)
      (f := fun w ↦ vecL2Norm (sampleMean w.2.1))
      (measurable_vecL2Norm.comp
        (measurable_sampleMean.comp (measurable_fst.comp measurable_snd)))
      (mul_nonneg (gaussianMeanLqConst_pos q).le (Real.sqrt_nonneg _))
      (fun _ _ _ _ ↦ fiber_eLpNorm_sampleMean_xi_le hN hΞ hq) j

/-- Process-lifted $L^q$ bound on the observation perturbation sample mean
`|\bar{η}^{(j+1)}|₂`. -/
theorem process_eLpNorm_sampleMean_eta_le {Ω d k : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℝ} {A : Matrix d d ℝ} {H : Matrix k d ℝ}
    {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ} {μ₀ : d → ℝ} {S₀ : Matrix d d ℝ}
    {y : ℕ → k → ℝ} {N : ℕ} (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N)
    (hS₀ : S₀.PosSemidef) (hNeff₀ : effectiveDim S₀ ≤ (N : ℝ)) (hφ : φ = 0 ∨ φ = 1)
    (hΓ : Γ.PosDef) (hN : 0 < N) {q : ℝ} (hq : 1 ≤ q) (j : ℕ) :
    eLpNorm (fun ω ↦ vecL2Norm (sampleMean (proc.etaNoise j ω))) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (gaussianMeanLqConst q * Real.sqrt (Γ.trace / N)) := by
  simpa only [IsREnKFProcess.stepNoise_snd_snd] using
    eLpNorm_step_le_const proc hS₀ hNeff₀ hφ hΓ (by linarith)
      (f := fun w ↦ vecL2Norm (sampleMean w.2.2))
      (measurable_vecL2Norm.comp
        (measurable_sampleMean.comp (measurable_snd.comp measurable_snd)))
      (mul_nonneg (gaussianMeanLqConst_pos q).le (Real.sqrt_nonneg _))
      (fun _ _ _ _ ↦ fiber_eLpNorm_sampleMean_eta_le hN hΓ.posSemidef hq) j

/-- Process-lifted $L^q$ bound on the resampled ensemble sample covariance error
`‖\widehat{S}^{(j)} - \widehat{\Sigma}^{(j)}‖`. -/
theorem process_eLpNorm_sampleCov_u_sub_le {Ω d k : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℝ} {A : Matrix d d ℝ} {H : Matrix k d ℝ}
    {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ} {μ₀ : d → ℝ} {S₀ : Matrix d d ℝ}
    {y : ℕ → k → ℝ} {N : ℕ} (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N)
    (hS₀ : S₀.PosSemidef) (hNeff₀ : effectiveDim S₀ ≤ (N : ℝ)) (hφ : φ = 0 ∨ φ = 1)
    (hΓ : Γ.PosDef) (hN : 0 < N) {q : ℝ} (hq : 1 ≤ q) (j : ℕ)
    {Bnorm Btr : ℝ} (hBnorm : 0 ≤ Bnorm) (hBtr : 0 ≤ Btr)
    (hSnorm : eLpNorm (fun ω ↦ ‖proc.SHat j ω‖) (ENNReal.ofReal q) P ≤ ENNReal.ofReal Bnorm)
    (hStr : eLpNorm (fun ω ↦ |(proc.SHat j ω).trace|) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal Btr) :
    eLpNorm (fun ω ↦ ‖sampleCov (proc.uResampled j ω) - proc.SHat j ω‖) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (centeredSampleCovLqConst q * Real.sqrt Bnorm * Real.sqrt (Btr / N)) := by
  have hq0 : 0 < q := by linarith
  have hc_nn : 0 ≤ centeredSampleCovLqConst q := (centeredSampleCovLqConst_pos hq0.le).le
  let f : ((d → ℝ) × Matrix d d ℝ) → REnKFStepNoise d k N → ℝ :=
    fun p w ↦ ‖sampleCov w.1 - p.2‖
  let B : (d → ℝ) → Matrix d d ℝ → ℝ :=
    fun _ S ↦ centeredSampleCovLqConst q * (Real.sqrt ‖S‖ * Real.sqrt (|S.trace| / N))
  have hf_meas : Measurable (Function.uncurry f) :=
    measurable_matrix_l2_opNorm.comp
      ((measurable_sampleCov.comp (measurable_fst.comp measurable_snd)).sub
        (measurable_snd.comp measurable_fst))
  have hB_meas : Measurable (Function.uncurry B) :=
    measurable_const.mul
      ((measurable_matrix_l2_opNorm.comp measurable_snd).sqrt.mul
        ((continuous_abs.measurable.comp
          (measurable_matrix_trace.comp measurable_snd)).div_const (N : ℝ)).sqrt)
  have hfiber : ∀ m S, S.PosSemidef → effectiveDim S ≤ (N : ℝ) →
      eLpNorm (f (m, S)) (ENNReal.ofReal q) (renkfStepKernel d k Ξ Γ N (m, S)) ≤
        ENNReal.ofReal (B m S) := fun m S hS hNeff ↦ by
    refine (fiber_eLpNorm_sampleCov_u_sub_le hN hS hNeff hq).trans_eq ?_
    congr 1; dsimp only [B]
    rw [abs_of_nonneg hS.trace_nonneg, ← Real.sqrt_mul (norm_nonneg S), mul_div_assoc]
  have hstep := eLpNorm_step_le_of_fiber proc hS₀ hNeff₀ hφ hΓ hq0 hf_meas hB_meas
    (fun _ _ ↦ mul_nonneg hc_nn (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    hfiber j
  have hprod := eLpNorm_sqrt_mul_sqrt_le hq hBnorm (div_nonneg hBtr (Nat.cast_nonneg N))
    (measurable_matrix_l2_opNorm.comp (proc.measurable_SHat j)).aestronglyMeasurable
    ((continuous_abs.measurable.comp
      (measurable_matrix_trace.comp (proc.measurable_SHat j))).div_const
        (N : ℝ)).aestronglyMeasurable
    (ae_of_all P fun _ ↦ norm_nonneg _)
    (ae_of_all P fun _ ↦ div_nonneg (abs_nonneg _) (Nat.cast_nonneg N))
    hSnorm (eLpNorm_SHat_trace_div_le proc j hStr)
  rw [show (fun ω ↦ ‖sampleCov (proc.uResampled j ω) - proc.SHat j ω‖) =
      fun ω ↦ f (proc.μHat j ω, proc.SHat j ω) (proc.stepNoise j ω) from
    funext fun ω ↦ by simp [f]]
  refine hstep.trans ?_
  change eLpNorm (fun ω ↦ centeredSampleCovLqConst q *
      (Real.sqrt ‖proc.SHat j ω‖ * Real.sqrt (|(proc.SHat j ω).trace| / N)))
      (ENNReal.ofReal q) P ≤ _
  rw [eLpNorm_const_mul_nonneg hc_nn, mul_assoc, ENNReal.ofReal_mul hc_nn]
  exact mul_le_mul' le_rfl hprod

/-- Process-lifted $L^q$ bound on the forecast noise sample covariance error
`‖\widehat{\Xi}^{(j+1)} - \Xi‖`. -/
theorem process_eLpNorm_sampleCov_xi_sub_le {Ω d k : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℝ} {A : Matrix d d ℝ} {H : Matrix k d ℝ}
    {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ} {μ₀ : d → ℝ} {S₀ : Matrix d d ℝ}
    {y : ℕ → k → ℝ} {N : ℕ} (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N)
    (hS₀ : S₀.PosSemidef) (hNeff₀ : effectiveDim S₀ ≤ (N : ℝ)) (hφ : φ = 0 ∨ φ = 1)
    (hΓ : Γ.PosDef) (hN : 0 < N) (hΞ : Ξ.PosSemidef) (hNΞ : effectiveDim Ξ ≤ (N : ℝ))
    {q : ℝ} (hq : 1 ≤ q) (j : ℕ) :
    eLpNorm (fun ω ↦ ‖sampleCov (proc.xiNoise j ω) - Ξ‖) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (centeredSampleCovLqConst q * ‖Ξ‖ * Real.sqrt (effectiveDim Ξ / N)) := by
  have hq0 : 0 < q := by linarith
  simpa only [IsREnKFProcess.stepNoise_snd_fst] using
    eLpNorm_step_le_const proc hS₀ hNeff₀ hφ hΓ hq0
      (f := fun w ↦ ‖sampleCov w.2.1 - Ξ‖)
      (measurable_matrix_l2_opNorm.comp
        ((measurable_sampleCov.comp (measurable_fst.comp measurable_snd)).sub measurable_const))
      (mul_nonneg (mul_nonneg (centeredSampleCovLqConst_pos hq0.le).le (norm_nonneg Ξ))
        (Real.sqrt_nonneg _))
      (fun _ _ _ _ ↦ fiber_eLpNorm_sampleCov_xi_sub_le hN hΞ hNΞ hq) j

/-- Process-lifted $L^q$ bound on the observation noise sample covariance error
`‖\widehat{\Gamma}^{(j+1)} - \Gamma‖`. -/
theorem process_eLpNorm_sampleCov_eta_sub_le {Ω d k : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℝ} {A : Matrix d d ℝ} {H : Matrix k d ℝ}
    {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ} {μ₀ : d → ℝ} {S₀ : Matrix d d ℝ}
    {y : ℕ → k → ℝ} {N : ℕ} (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N)
    (hS₀ : S₀.PosSemidef) (hNeff₀ : effectiveDim S₀ ≤ (N : ℝ)) (hφ : φ = 0 ∨ φ = 1)
    (hΓ : Γ.PosDef) (hN : 0 < N) (hNΓ : effectiveDim Γ ≤ (N : ℝ))
    {q : ℝ} (hq : 1 ≤ q) (j : ℕ) :
    eLpNorm (fun ω ↦ ‖sampleCov (proc.etaNoise j ω) - Γ‖) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (centeredSampleCovLqConst q * ‖Γ‖ * Real.sqrt (effectiveDim Γ / N)) := by
  have hq0 : 0 < q := by linarith
  simpa only [IsREnKFProcess.stepNoise_snd_snd] using
    eLpNorm_step_le_const proc hS₀ hNeff₀ hφ hΓ hq0
      (f := fun w ↦ ‖sampleCov w.2.2 - Γ‖)
      (measurable_matrix_l2_opNorm.comp
        ((measurable_sampleCov.comp (measurable_snd.comp measurable_snd)).sub measurable_const))
      (mul_nonneg (mul_nonneg (centeredSampleCovLqConst_pos hq0.le).le (norm_nonneg Γ))
        (Real.sqrt_nonneg _))
      (fun _ _ _ _ ↦ fiber_eLpNorm_sampleCov_eta_sub_le hN hΓ.posSemidef hNΓ hq) j

private lemma eLpNorm_sampleCrossCov_u_noise_le {Ω d k m : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℝ} {A : Matrix d d ℝ} {H : Matrix k d ℝ}
    {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ} {μ₀ : d → ℝ} {S₀ : Matrix d d ℝ}
    {y : ℕ → k → ℝ} {N : ℕ} (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N)
    (hS₀ : S₀.PosSemidef) (hNeff₀ : effectiveDim S₀ ≤ (N : ℝ)) (hφ : φ = 0 ∨ φ = 1)
    (hΓ : Γ.PosDef) (M : Matrix m m ℝ)
    (proj : REnKFStepNoise d k N → Fin N → m → ℝ) (hproj : Measurable proj)
    {q : ℝ} (hq : 1 ≤ q)
    (hfiber_proj : ∀ m₀ S, S.PosSemidef → effectiveDim S ≤ (N : ℝ) →
      eLpNorm (fun w : REnKFStepNoise d k N ↦ ‖sampleCrossCov w.1 (proj w)‖)
          (ENNReal.ofReal q) (renkfStepKernel d k Ξ Γ N (m₀, S)) ≤
        ENNReal.ofReal (gaussianCrossCovLqConst q *
          max (Real.sqrt (‖M‖ * S.trace / N)) (Real.sqrt (‖S‖ * M.trace / N))))
    (j : ℕ) {Bnorm Btr : ℝ} (hBnorm : 0 ≤ Bnorm) (hBtr : 0 ≤ Btr)
    (hSnorm : eLpNorm (fun ω ↦ ‖proc.SHat j ω‖) (ENNReal.ofReal q) P ≤ ENNReal.ofReal Bnorm)
    (hStr : eLpNorm (fun ω ↦ |(proc.SHat j ω).trace|) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal Btr) :
    eLpNorm (fun ω ↦ ‖sampleCrossCov (proc.uResampled j ω) (proj (proc.stepNoise j ω))‖)
        (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (gaussianCrossCovLqConst q *
        (Real.sqrt ‖M‖ * Real.sqrt (Btr / N) + Real.sqrt Bnorm * Real.sqrt (M.trace / N))) := by
  have hq0 : 0 < q := by linarith
  have hp : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
  have hc_nn : 0 ≤ gaussianCrossCovLqConst q := (gaussianCrossCovLqConst_pos hq0.le).le
  let f : ((d → ℝ) × Matrix d d ℝ) → REnKFStepNoise d k N → ℝ :=
    fun _ w ↦ ‖sampleCrossCov w.1 (proj w)‖
  let B : (d → ℝ) → Matrix d d ℝ → ℝ := fun _ S ↦
    gaussianCrossCovLqConst q *
      (Real.sqrt ‖M‖ * Real.sqrt (|S.trace| / N) + Real.sqrt ‖S‖ * Real.sqrt (M.trace / N))
  have hf_meas : Measurable (Function.uncurry f) :=
    measurable_matrix_l2_opNorm.comp
      (measurable_sampleCrossCov.comp
        ((measurable_fst.comp measurable_snd).prodMk (hproj.comp measurable_snd)))
  have hB_meas : Measurable (Function.uncurry B) :=
    measurable_const.mul
      ((measurable_const.mul ((continuous_abs.measurable.comp
        (measurable_matrix_trace.comp measurable_snd)).div_const (N : ℝ)).sqrt).add
        ((measurable_matrix_l2_opNorm.comp measurable_snd).sqrt.mul measurable_const))
  have hfiber : ∀ m₀ S, S.PosSemidef → effectiveDim S ≤ (N : ℝ) →
      eLpNorm (f (m₀, S)) (ENNReal.ofReal q) (renkfStepKernel d k Ξ Γ N (m₀, S)) ≤
        ENNReal.ofReal (B m₀ S) := fun m₀ S hS hNeff ↦ by
    refine (hfiber_proj m₀ S hS hNeff).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hc_nn))
    rw [show Real.sqrt (‖M‖ * S.trace / N) = Real.sqrt ‖M‖ * Real.sqrt (|S.trace| / N) by
        rw [abs_of_nonneg hS.trace_nonneg, mul_div_assoc, Real.sqrt_mul (norm_nonneg M)],
      show Real.sqrt (‖S‖ * M.trace / N) = Real.sqrt ‖S‖ * Real.sqrt (M.trace / N) by
        rw [mul_div_assoc, Real.sqrt_mul (norm_nonneg S)]]
    exact max_le_add_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hstep := eLpNorm_step_le_of_fiber proc hS₀ hNeff₀ hφ hΓ hq0 hf_meas hB_meas
    (fun _ _ ↦ mul_nonneg hc_nn (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))
    hfiber j
  have hterm1 : eLpNorm (fun ω ↦ Real.sqrt ‖M‖ * Real.sqrt (|(proc.SHat j ω).trace| / N))
      (ENNReal.ofReal q) P ≤ ENNReal.ofReal (Real.sqrt ‖M‖ * Real.sqrt (Btr / N)) := by
    rw [eLpNorm_const_mul_nonneg (Real.sqrt_nonneg _), ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact mul_le_mul' le_rfl (eLpNorm_sqrt_SHat_trace_div_le proc hq0 hBtr j hStr)
  have hterm2 : eLpNorm (fun ω ↦ Real.sqrt ‖proc.SHat j ω‖ * Real.sqrt (M.trace / N))
      (ENNReal.ofReal q) P ≤ ENNReal.ofReal (Real.sqrt Bnorm * Real.sqrt (M.trace / N)) := by
    rw [show (fun ω ↦ Real.sqrt ‖proc.SHat j ω‖ * Real.sqrt (M.trace / N)) =
        fun ω ↦ Real.sqrt (M.trace / N) * Real.sqrt ‖proc.SHat j ω‖ from
        funext fun _ ↦ mul_comm _ _,
      eLpNorm_const_mul_nonneg (Real.sqrt_nonneg _), mul_comm (Real.sqrt Bnorm),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact mul_le_mul' le_rfl (eLpNorm_sqrt_le hq0 hBnorm
      (measurable_matrix_l2_opNorm.comp (proc.measurable_SHat j)).aestronglyMeasurable
      (ae_of_all P fun _ ↦ norm_nonneg _) hSnorm)
  rw [show (fun ω ↦ ‖sampleCrossCov (proc.uResampled j ω) (proj (proc.stepNoise j ω))‖) =
      fun ω ↦ f (proc.μHat j ω, proc.SHat j ω) (proc.stepNoise j ω) from
    funext fun ω ↦ by simp [f]]
  refine hstep.trans ?_
  change eLpNorm (fun ω ↦ gaussianCrossCovLqConst q *
      (Real.sqrt ‖M‖ * Real.sqrt (|(proc.SHat j ω).trace| / N) +
        Real.sqrt ‖proc.SHat j ω‖ * Real.sqrt (M.trace / N))) (ENNReal.ofReal q) P ≤ _
  rw [eLpNorm_const_mul_nonneg hc_nn, ENNReal.ofReal_mul hc_nn,
    ENNReal.ofReal_add (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  exact mul_le_mul' le_rfl ((eLpNorm_add_le hp).trans (add_le_add hterm1 hterm2))

/-- Process-lifted $L^q$ bound on the sample cross-covariance
`‖\widehat{C}_{u\xi}^{(j+1)}‖`. -/
theorem process_eLpNorm_sampleCrossCov_u_xi_le {Ω d k : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℝ} {A : Matrix d d ℝ} {H : Matrix k d ℝ}
    {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ} {μ₀ : d → ℝ} {S₀ : Matrix d d ℝ}
    {y : ℕ → k → ℝ} {N : ℕ} (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N)
    (hS₀ : S₀.PosSemidef) (hNeff₀ : effectiveDim S₀ ≤ (N : ℝ)) (hφ : φ = 0 ∨ φ = 1)
    (hΓ : Γ.PosDef) (hN : 0 < N) (hΞ : Ξ.PosSemidef) (hNΞ : effectiveDim Ξ ≤ (N : ℝ))
    {q : ℝ} (hq : 1 ≤ q) (j : ℕ) {Bnorm Btr : ℝ} (hBnorm : 0 ≤ Bnorm) (hBtr : 0 ≤ Btr)
    (hSnorm : eLpNorm (fun ω ↦ ‖proc.SHat j ω‖) (ENNReal.ofReal q) P ≤ ENNReal.ofReal Bnorm)
    (hStr : eLpNorm (fun ω ↦ |(proc.SHat j ω).trace|) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal Btr) :
    eLpNorm (fun ω ↦ ‖sampleCrossCov (proc.uResampled j ω) (proc.xiNoise j ω)‖)
        (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (gaussianCrossCovLqConst q *
        (Real.sqrt ‖Ξ‖ * Real.sqrt (Btr / N) + Real.sqrt Bnorm * Real.sqrt (Ξ.trace / N))) := by
  simpa only [IsREnKFProcess.stepNoise_snd_fst] using
    eLpNorm_sampleCrossCov_u_noise_le proc hS₀ hNeff₀ hφ hΓ Ξ (fun w ↦ w.2.1)
      (measurable_fst.comp measurable_snd) hq
      (fun _ _ hS hNeff ↦ fiber_eLpNorm_sampleCrossCov_u_xi_le hN hS hΞ hNeff hNΞ hq)
      j hBnorm hBtr hSnorm hStr

/-- Process-lifted $L^q$ bound on the sample cross-covariance
`‖\widehat{C}_{u\eta}^{(j+1)}‖`. -/
theorem process_eLpNorm_sampleCrossCov_u_eta_le {Ω d k : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℝ} {A : Matrix d d ℝ} {H : Matrix k d ℝ}
    {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ} {μ₀ : d → ℝ} {S₀ : Matrix d d ℝ}
    {y : ℕ → k → ℝ} {N : ℕ} (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N)
    (hS₀ : S₀.PosSemidef) (hNeff₀ : effectiveDim S₀ ≤ (N : ℝ)) (hφ : φ = 0 ∨ φ = 1)
    (hΓ : Γ.PosDef) (hN : 0 < N) (hNΓ : effectiveDim Γ ≤ (N : ℝ))
    {q : ℝ} (hq : 1 ≤ q) (j : ℕ) {Bnorm Btr : ℝ} (hBnorm : 0 ≤ Bnorm) (hBtr : 0 ≤ Btr)
    (hSnorm : eLpNorm (fun ω ↦ ‖proc.SHat j ω‖) (ENNReal.ofReal q) P ≤ ENNReal.ofReal Bnorm)
    (hStr : eLpNorm (fun ω ↦ |(proc.SHat j ω).trace|) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal Btr) :
    eLpNorm (fun ω ↦ ‖sampleCrossCov (proc.uResampled j ω) (proc.etaNoise j ω)‖)
        (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (gaussianCrossCovLqConst q *
        (Real.sqrt ‖Γ‖ * Real.sqrt (Btr / N) + Real.sqrt Bnorm * Real.sqrt (Γ.trace / N))) := by
  simpa only [IsREnKFProcess.stepNoise_snd_snd] using
    eLpNorm_sampleCrossCov_u_noise_le proc hS₀ hNeff₀ hφ hΓ Γ (fun w ↦ w.2.2)
      (measurable_snd.comp measurable_snd) hq
      (fun _ _ hS hNeff ↦ fiber_eLpNorm_sampleCrossCov_u_eta_le hN hS hΓ.posSemidef hNeff hNΓ hq)
      j hBnorm hBtr hSnorm hStr

/-- Process-lifted $L^q$ bound on the sample cross-covariance
`‖\widehat{C}_{\xi\eta}^{(j+1)}‖`. -/
theorem process_eLpNorm_sampleCrossCov_xi_eta_le {Ω d k : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℝ} {A : Matrix d d ℝ} {H : Matrix k d ℝ}
    {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ} {μ₀ : d → ℝ} {S₀ : Matrix d d ℝ}
    {y : ℕ → k → ℝ} {N : ℕ} (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N)
    (hS₀ : S₀.PosSemidef) (hNeff₀ : effectiveDim S₀ ≤ (N : ℝ)) (hφ : φ = 0 ∨ φ = 1)
    (hΓ : Γ.PosDef) (hN : 0 < N) (hΞ : Ξ.PosSemidef)
    (hNΞ : effectiveDim Ξ ≤ (N : ℝ)) (hNΓ : effectiveDim Γ ≤ (N : ℝ))
    {q : ℝ} (hq : 1 ≤ q) (j : ℕ) :
    eLpNorm (fun ω ↦ ‖sampleCrossCov (proc.xiNoise j ω) (proc.etaNoise j ω)‖)
        (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (gaussianCrossCovLqConst q * Real.sqrt (‖Γ‖ * ‖Ξ‖) *
        max (Real.sqrt (effectiveDim Ξ / N)) (Real.sqrt (effectiveDim Γ / N))) := by
  have hq0 : 0 < q := by linarith
  simpa only [IsREnKFProcess.stepNoise_snd_fst, IsREnKFProcess.stepNoise_snd_snd] using
    eLpNorm_step_le_const proc hS₀ hNeff₀ hφ hΓ hq0
      (f := fun w ↦ ‖sampleCrossCov w.2.1 w.2.2‖)
      (measurable_matrix_l2_opNorm.comp (measurable_sampleCrossCov.comp
        ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))))
      (mul_nonneg (mul_nonneg (gaussianCrossCovLqConst_pos hq0.le).le (Real.sqrt_nonneg _))
        (le_trans (Real.sqrt_nonneg _) (le_max_left _ _)))
      (fun _ _ _ _ ↦ fiber_eLpNorm_sampleCrossCov_xi_eta_le hN hΞ hΓ.posSemidef hNΞ hNΓ hq) j

/-- Process-lifted $L^q$ bound on the forecast covariance trace
`|\mathrm{Tr}(\widehat{C}^{(j+1)})|`. -/
theorem process_eLpNorm_trace_CHat_le {Ω d k : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℝ} {A : Matrix d d ℝ} {H : Matrix k d ℝ}
    {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ} {μ₀ : d → ℝ} {S₀ : Matrix d d ℝ}
    {y : ℕ → k → ℝ} {N : ℕ} (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N)
    (hS₀ : S₀.PosSemidef) (hNeff₀ : effectiveDim S₀ ≤ (N : ℝ)) (hφ : φ = 0 ∨ φ = 1)
    (hΓ : Γ.PosDef) (hN : 0 < N) (hΞ : Ξ.PosSemidef) {q : ℝ} (hq : 1 ≤ q) (j : ℕ)
    {Btr : ℝ} (hBtr : 0 ≤ Btr)
    (hStr : eLpNorm (fun ω ↦ |(proc.SHat j ω).trace|) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal Btr) :
    eLpNorm (fun ω ↦ |(proc.CHat (j + 1) ω).trace|) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal ((2 * gaussianTraceLqConst q + 2) * (‖A‖ ^ 2 * Btr + Ξ.trace)) := by
  have hq0 : 0 < q := by linarith
  have hc_nn : 0 ≤ 2 * gaussianTraceLqConst q + 2 := by
    have _ := gaussianTraceLqConst_pos hq0; linarith
  let f : ((d → ℝ) × Matrix d d ℝ) → REnKFStepNoise d k N → ℝ :=
    fun _ w ↦ |(renkfCycleForecastCov A w).trace|
  let B : (d → ℝ) → Matrix d d ℝ → ℝ :=
    fun _ S ↦ (2 * gaussianTraceLqConst q + 2) * (‖A‖ ^ 2 * |S.trace| + Ξ.trace)
  have hf_meas : Measurable (Function.uncurry f) := continuous_abs.measurable.comp
    (measurable_matrix_trace.comp ((measurable_renkfCycleForecastCov A).comp measurable_snd))
  have hB_meas : Measurable (Function.uncurry B) :=
    measurable_const.mul ((measurable_const.mul (continuous_abs.measurable.comp
      (measurable_matrix_trace.comp measurable_snd))).add measurable_const)
  have hfiber : ∀ m S, S.PosSemidef → effectiveDim S ≤ (N : ℝ) →
      eLpNorm (f (m, S)) (ENNReal.ofReal q) (renkfStepKernel d k Ξ Γ N (m, S)) ≤
        ENNReal.ofReal (B m S) := fun m S hS _ ↦ by
    rw [show f (m, S) = fun w ↦ (renkfCycleForecastCov A w).trace from
      funext fun w ↦ abs_of_nonneg (posSemidef_renkfCycleForecastCov A w).trace_nonneg]
    refine (fiber_eLpNorm_trace_CHat_le hN hS hΞ hq).trans_eq ?_
    simp [B, abs_of_nonneg hS.trace_nonneg]
  have hstep := eLpNorm_step_le_of_fiber proc hS₀ hNeff₀ hφ hΓ hq0 hf_meas hB_meas
    (fun _ _ ↦ mul_nonneg hc_nn (add_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))
      hΞ.trace_nonneg)) hfiber j
  rw [show (fun ω ↦ |(proc.CHat (j + 1) ω).trace|) =
      fun ω ↦ f (proc.μHat j ω, proc.SHat j ω) (proc.stepNoise j ω) from
    funext fun ω ↦ by rw [proc.CHat_succ_eq j ω, ← proc.stepNoise_def j ω]]
  refine hstep.trans ?_
  change eLpNorm (fun ω ↦ (2 * gaussianTraceLqConst q + 2) *
      (‖A‖ ^ 2 * |(proc.SHat j ω).trace| + Ξ.trace)) (ENNReal.ofReal q) P ≤ _
  rw [eLpNorm_const_mul_nonneg hc_nn, ENNReal.ofReal_mul hc_nn]
  refine mul_le_mul' le_rfl ?_
  have h1 : eLpNorm (fun ω ↦ ‖A‖ ^ 2 * |(proc.SHat j ω).trace|) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (‖A‖ ^ 2 * Btr) := by
    rw [eLpNorm_const_mul_nonneg (sq_nonneg ‖A‖), ENNReal.ofReal_mul (sq_nonneg ‖A‖)]
    exact mul_le_mul' le_rfl hStr
  have h2 : eLpNorm (fun _ : Ω ↦ Ξ.trace) (ENNReal.ofReal q) P = ENNReal.ofReal Ξ.trace := by
    rw [eLpNorm_const_of_isProbabilityMeasure Ξ.trace hq0, abs_of_nonneg hΞ.trace_nonneg]
  rw [ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) hBtr) hΞ.trace_nonneg]
  exact (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hq)).trans (add_le_add h1 h2.le)

end ProcessStepBounds

/-! ### 4. Initial Step Law and Exact Standard Gaussian Sample Covariance Trace -/

section InitialStepAndExactTrace

/-- At cycle `0`, the law of `proc.stepNoise 0` equals `renkfStepKernel d k Ξ Γ N (μ₀, S₀)`. -/
theorem map_stepNoise_zero {Ω d k : Type*} [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℝ}
    {A : Matrix d d ℝ} {H : Matrix k d ℝ} {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ}
    {μ₀ : d → ℝ} {S₀ : Matrix d d ℝ} {y : ℕ → k → ℝ} {N : ℕ}
    (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N) :
    P.map (proc.stepNoise 0) = renkfStepKernel d k Ξ Γ N (μ₀, S₀) := by
  have : StandardBorelSpace (REnKFStepNoise d k N) :=
    @StandardBorelSpace.prod _ _ _ _ inferInstance
      (@StandardBorelSpace.prod _ _ _ _ inferInstance inferInstance)
  let X : Ω → (d → ℝ) × Matrix d d ℝ := fun ω ↦ (proc.μHat 0 ω, proc.SHat 0 ω)
  let Y : Ω → REnKFStepNoise d k N := proc.stepNoise 0
  have hX_meas : Measurable X := (proc.measurable_μHat 0).prodMk (proc.measurable_SHat 0)
  have hY_meas : Measurable Y := proc.measurable_stepNoise' 0
  have hmapX : P.map X = Measure.dirac (μ₀, S₀) := by
    have hX_ae : X =ᵐ[P] fun _ ↦ (μ₀, S₀) := by
      filter_upwards [proc.init_mean_ae, proc.init_cov_ae] with ω hμ hS
      exact Prod.ext hμ hS
    rw [Measure.map_congr hX_ae, Measure.map_const, measure_univ, one_smul]
  refine Measure.ext fun s hs ↦ ?_
  have hpre : (P.map Y) s = (P.map (fun ω ↦ (X ω, Y ω))) (Set.univ ×ˢ s) := by
    rw [Measure.map_apply hY_meas hs, Measure.map_apply (hX_meas.prodMk hY_meas)
      (MeasurableSet.univ.prod hs)]
    congr 1; ext ω; simp
  rw [hpre, ← compProd_map_condDistrib hX_meas.aemeasurable hY_meas.aemeasurable,
    Measure.compProd_apply (MeasurableSet.univ.prod hs)]
  simp_rw [show ∀ p : (d → ℝ) × Matrix d d ℝ, Prod.mk p ⁻¹' (Set.univ ×ˢ s) = s from
    fun _ ↦ by ext _; simp]
  have hcond : (∫⁻ p, condDistrib Y X P p s ∂(P.map X)) =
      ∫⁻ p, renkfStepKernel d k Ξ Γ N p s ∂(P.map X) := by
    refine lintegral_congr_ae ?_
    filter_upwards [proc.condDistrib_step_ae 0] with p hp
    rw [show Y = fun ω ↦ (proc.uResampled 0 ω, proc.xiNoise 0 ω, proc.etaNoise 0 ω) from
      funext fun ω ↦ proc.stepNoise_def 0 ω, hp]
  rw [hcond, hmapX, lintegral_dirac' _ (Kernel.measurable_coe _ hs)]

private lemma integrable_and_integral_trace_sampleCov_stdGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} (hN : 2 ≤ N) {X : Fin N → Ω → Fin N → ℝ}
    (hindep : iIndepFun (fun n ω ↦ WithLp.toLp 2 (X n ω)) P)
    (hX : ∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (X n ω))
      (multivariateGaussian 0 (1 : Matrix (Fin N) (Fin N) ℝ)) P) :
    Integrable (fun ω ↦ (sampleCov (fun n ↦ X n ω)).trace) P ∧
      ∫ ω, (sampleCov (fun n ↦ X n ω)).trace ∂P = (N : ℝ) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := by linarith
  have hN1ne : (N : ℝ) - 1 ≠ 0 := by linarith
  have hcoord (i : Fin N) :
      Integrable (fun ω ↦ sampleCov (fun n ↦ X n ω) i i) P ∧
        ∫ ω, sampleCov (fun n ↦ X n ω) i i ∂P = 1 := by
    let Z : Fin N → Ω → ℝ := fun n ω ↦ X n ω i
    let eval_i : EuclideanSpace ℝ (Fin N) → ℝ := fun v ↦ v i
    have heval_meas : Measurable eval_i := by fun_prop
    have heval_law : HasLaw eval_i (gaussianReal 0 1)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) 1) := by
      refine ⟨heval_meas.aemeasurable, ?_⟩
      have h1 := TauCeti.Probability.multivariateGaussian_one_eq_map_pi
        (0 : EuclideanSpace ℝ (Fin N))
      simp only [PiLp.zero_apply] at h1
      rw [h1, Measure.map_map heval_meas (WithLp.measurable_toLp 2 (Fin N → ℝ))]
      exact (measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) i).map_eq
    have hZn_law (n : Fin N) : HasLaw (Z n) (gaussianReal 0 1) P := heval_law.comp (hX n)
    have hZn_memLp (n : Fin N) : MemLp (Z n) 2 P :=
      (memLp_map_measure_iff measurable_id.aestronglyMeasurable (hZn_law n).aemeasurable).mp
        (by rw [(hZn_law n).map_eq]; exact memLp_id_gaussianReal 2)
    have hmul_int (n m : Fin N) : Integrable (fun ω ↦ Z n ω * Z m ω) P :=
      (hZn_memLp n).integrable_mul (hZn_memLp m)
    have hsq_int (n : Fin N) : Integrable (fun ω ↦ Z n ω ^ 2) P := by
      simpa [sq] using hmul_int n n
    have hZn_int (n : Fin N) : ∫ ω, Z n ω ∂P = 0 := by
      change ∫ ω, id (Z n ω) ∂P = 0
      rw [← integral_map (hZn_law n).aemeasurable measurable_id.aestronglyMeasurable,
        (hZn_law n).map_eq]
      simp only [id_eq, integral_id_gaussianReal]
    have hZn_sq (n : Fin N) : ∫ ω, Z n ω ^ 2 ∂P = 1 := by
      rw [← integral_map (hZn_law n).aemeasurable (continuous_pow 2).aestronglyMeasurable,
        (hZn_law n).map_eq]
      have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral measurable_id.aemeasurable] at hvar
      simpa only [id_eq, integral_id_gaussianReal, sub_zero, NNReal.coe_one] using hvar
    have hZn_indep_int (n m : Fin N) (hnm : n ≠ m) : ∫ ω, Z n ω * Z m ω ∂P = 0 := by
      have hind : IndepFun (Z n) (Z m) P := (hindep.indepFun hnm).comp heval_meas heval_meas
      rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind
        (hZn_law n).aemeasurable.aestronglyMeasurable
        (hZn_law m).aemeasurable.aestronglyMeasurable, hZn_int n, hZn_int m, mul_zero]
    have hdiag_eq : (fun ω ↦ sampleCov (fun n ↦ X n ω) i i) =
        fun ω ↦ ((N : ℝ) - 1)⁻¹ *
          ((1 - (N : ℝ)⁻¹) * ∑ n : Fin N, Z n ω ^ 2 -
            (N : ℝ)⁻¹ * ∑ n : Fin N, ∑ m ∈ Finset.univ.erase n, Z n ω * Z m ω) := by
      funext ω
      rw [sampleCov_apply]
      congr 1
      set S : ℝ := ∑ n : Fin N, Z n ω
      have hsq_sum : ∑ n : Fin N, (Z n ω - (N : ℝ)⁻¹ * S) ^ 2 =
          (∑ n : Fin N, Z n ω ^ 2) - (N : ℝ)⁻¹ * S ^ 2 := by
        have hpt (n : Fin N) : (Z n ω - (N : ℝ)⁻¹ * S) ^ 2 =
            Z n ω ^ 2 - 2 * ((N : ℝ)⁻¹ * S) * Z n ω + ((N : ℝ)⁻¹ * S) ^ 2 := by ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        change _ - 2 * ((N : ℝ)⁻¹ * S) * S + (N : ℝ) * ((N : ℝ)⁻¹ * S) ^ 2 = _
        field_simp [hNne]; ring
      have hS_sq : S ^ 2 = (∑ n : Fin N, Z n ω ^ 2) +
          ∑ n : Fin N, ∑ m ∈ Finset.univ.erase n, Z n ω * Z m ω := by
        rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun n _ ↦ by
          rw [← Finset.add_sum_erase Finset.univ (fun m ↦ Z n ω * Z m ω) (Finset.mem_univ n), sq]
      rw [show ∑ n : Fin N, (X n ω i - sampleMean (fun m ↦ X m ω) i) *
            (X n ω i - sampleMean (fun m ↦ X m ω) i) =
          ∑ n : Fin N, (Z n ω - (N : ℝ)⁻¹ * S) ^ 2 from
        Finset.sum_congr rfl fun n _ ↦ by simp [sampleMean_apply, Z, S, sq], hsq_sum, hS_sq]
      ring
    have hint_sum1 : Integrable (fun ω ↦ ∑ n : Fin N, Z n ω ^ 2) P :=
      integrable_finsetSum Finset.univ fun n _ ↦ hsq_int n
    have hint_sum2 :
        Integrable (fun ω ↦ ∑ n : Fin N, ∑ m ∈ Finset.univ.erase n, Z n ω * Z m ω) P :=
      integrable_finsetSum Finset.univ fun n _ ↦
        integrable_finsetSum (Finset.univ.erase n) fun m _ ↦ hmul_int n m
    refine ⟨by rw [hdiag_eq]; exact ((hint_sum1.const_mul _).sub
        (hint_sum2.const_mul _)).const_mul _, ?_⟩
    rw [hdiag_eq, integral_const_mul,
      integral_sub (hint_sum1.const_mul _) (hint_sum2.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_finsetSum Finset.univ fun n _ ↦ hsq_int n,
      integral_finsetSum Finset.univ fun n _ ↦
        integrable_finsetSum (Finset.univ.erase n) fun m _ ↦ hmul_int n m,
      show ∑ n : Fin N, ∫ ω, Z n ω ^ 2 ∂P = (N : ℝ) by simp_rw [hZn_sq]; simp,
      Finset.sum_eq_zero fun n _ ↦ by
        rw [integral_finsetSum (Finset.univ.erase n) fun m _ ↦ hmul_int n m]
        exact Finset.sum_eq_zero fun m hm ↦ hZn_indep_int n m (Finset.ne_of_mem_erase hm).symm,
      mul_zero, sub_zero, show (1 - (N : ℝ)⁻¹) * (N : ℝ) = (N : ℝ) - 1 by field_simp [hNne],
      inv_mul_cancel₀ hN1ne]
  have hint_tr : Integrable (fun ω ↦ (sampleCov (fun n ↦ X n ω)).trace) P := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hcoord i).1
  refine ⟨hint_tr, ?_⟩
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hcoord i).1]
  simp_rw [fun i ↦ (hcoord i).2]; simp

/-- Exact expectation of the trace of the sample covariance of `N ≥ 2` i.i.d. `N(0, I_N)` vectors:
`∫ ω, Tr(\widehat{S}) ∂P = N`. -/
theorem integral_trace_sampleCov_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 2 ≤ N) {X : Fin N → Ω → Fin N → ℝ}
    (hindep : iIndepFun (fun n ω ↦ WithLp.toLp 2 (X n ω)) P)
    (hX : ∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (X n ω))
      (multivariateGaussian 0 (1 : Matrix (Fin N) (Fin N) ℝ)) P) :
    ∫ ω, (sampleCov (fun n ↦ X n ω)).trace ∂P = (N : ℝ) :=
  (integrable_and_integral_trace_sampleCov_stdGaussian hN hindep hX).2

/-- Exact `L¹` norm of the trace of the sample covariance of `N ≥ 2` i.i.d. `N(0, I_N)` vectors:
`‖Tr(\widehat{S})‖₁ = N`. -/
theorem eLpNorm_one_trace_sampleCov_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 2 ≤ N) {X : Fin N → Ω → Fin N → ℝ}
    (hindep : iIndepFun (fun n ω ↦ WithLp.toLp 2 (X n ω)) P)
    (hX : ∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (X n ω))
      (multivariateGaussian 0 (1 : Matrix (Fin N) (Fin N) ℝ)) P) :
    eLpNorm (fun ω ↦ (sampleCov (fun n ↦ X n ω)).trace) 1 P = ENNReal.ofReal (N : ℝ) := by
  obtain ⟨hint, hint_eq⟩ := integrable_and_integral_trace_sampleCov_stdGaussian hN hindep hX
  have hnn : ∀ᵐ ω ∂P, 0 ≤ (sampleCov (fun n ↦ X n ω)).trace :=
    ae_of_all P fun ω ↦ (sampleCov_posSemidef _).trace_nonneg
  rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    lintegral_congr_ae (hnn.mono fun ω hω ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hω]),
    ← ofReal_integral_eq_lintegral_ofReal hint hnn, hint_eq]

end InitialStepAndExactTrace

end Papers.arxiv_2308_08751
