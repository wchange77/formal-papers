module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "A Hybrid Zernike-Lyapunov
   Framework for Aberration-Based Statistical Wavefront Reconstruction of Chaotic Optical
   Surfaces", arXiv:2506.16847 (v1), https://arxiv.org/abs/2506.16847v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16847.WavefrontSWRF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Statistical Wavefront Reconstruction Framework (SWRF) — Statistical Consistency & Counterexamples

Formalization under standard Lean axioms of the finite statistical realization model, consistency
theorems, pointwise-variance erratum, and literal spectral-consistency counterexamples from Moriya
(`arXiv:2506.16847v1`, Appendix A.3.1, `\ref{sec:SWRF}`, `ACH_16.tex:1375–1396`):

1. **Modal Realizations & Quadrature Helpers**: `swrfModalCoeffGen`, `swrfRealization`,
   `integral_zernikeDisk_sq_measure`, `integral_sq_finset_sum_uncorrelated`, and
   `integral_sq_finset_sum_zernike`.
2. **Statistical Consistency & Pointwise Variance Erratum**: `swrf_statistical_consistency`
   (five-part consistency identity under independent $\mathcal{N}(0, 1)$ modes) and
   `erratum_swrf_pointwise_variance_not_const`.
3. **Spectral Consistency Counterexample**: `uniformAngleMeasure`,
   `isProbabilityMeasure_uniformAngleMeasure`, `randomPlaneWaveField`, and
   `erratum_swrf_spectral_consistency_counterexample` (finite-disk zero-frequency leakage and
   random plane-wave off-diagonal modal covariance collapse).

## Formalization Notes

- Appendix A pointwise variance $\sum_{j=1}^N \omega_j Z_j(\boldsymbol{\rho})^2$ varies across the
  pupil (`erratum_swrf_pointwise_variance_not_const`) and equals $\sum_{j=1}^N \omega_j$ after
  normalized unit-disk averaging (`swrf_statistical_consistency`).
- Appendix A literal spectral consistency claim $\mathrm{PSD}(\Phi_{\mathrm{pert}}) \to
  \kappa^2 \mathrm{PSD}(\mathbf{f})$ fails for finite-disk or independent-mode realizations
  (`erratum_swrf_spectral_consistency_counterexample`), and is repaired in
  `Papers.arxiv_2506_16847.SWRFSpectralConsistency`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_16847

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Real Topology

/-! ### Section 1: Statistical Realization, Consistency & Counterexamples -/

section StatisticalReconstruction

/-- Modal coefficient generator $C_j = \sqrt{\omega_j}\,\xi_j$. -/
def swrfModalCoeffGen (ω ξ : ℝ) : ℝ := Real.sqrt ω * ξ
theorem swrfModalCoeffGen_def (ω : ℝ) :
    swrfModalCoeffGen ω = fun ξ ↦ Real.sqrt ω * ξ := by rfl
@[simp, grind =] theorem swrfModalCoeffGen_apply (ω ξ : ℝ) :
    swrfModalCoeffGen ω ξ = Real.sqrt ω * ξ := by rfl

/-- Finite statistical realization $\Phi_{\mathrm{pert}}(\mathbf{x}) =
\sum_{j} \sqrt{\omega_j}\,\xi_j\,Z_{n_j}^{m_j}(\mathbf{x})$ on the normalized unit disk. -/
def swrfRealization {Ω : Type*} {M : ℕ} (ω : Fin M → ℝ) (ξ : Fin M → Ω → ℝ)
    (idx : Fin M → Polynomial.ValidZernikeIndex) (s : Ω) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ j : Fin M, swrfModalCoeffGen (ω j) (ξ j s) * Polynomial.zernikeDisk (idx j).1.1 (idx j).1.2 x
theorem swrfRealization_def {Ω : Type*} {M : ℕ} (ω : Fin M → ℝ) (ξ : Fin M → Ω → ℝ)
    (idx : Fin M → Polynomial.ValidZernikeIndex) : swrfRealization ω ξ idx = fun s x ↦
      ∑ j : Fin M, swrfModalCoeffGen (ω j) (ξ j s) *
        Polynomial.zernikeDisk (idx j).1.1 (idx j).1.2 x := by rfl
@[simp, grind =] theorem swrfRealization_apply {Ω : Type*} {M : ℕ} (ω : Fin M → ℝ)
    (ξ : Fin M → Ω → ℝ) (idx : Fin M → Polynomial.ValidZernikeIndex) (s : Ω)
    (x : EuclideanSpace ℝ (Fin 2)) : swrfRealization ω ξ idx s x =
      ∑ j : Fin M, swrfModalCoeffGen (ω j) (ξ j s) *
        Polynomial.zernikeDisk (idx j).1.1 (idx j).1.2 x := by rfl

private lemma integral_sq_gaussianReal_std : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hv; simpa using hv

/-- Unit-disk $L^2(\mu_{\mathrm{disk}})$ norm-squared identity for valid Zernike modes. -/
theorem integral_zernikeDisk_sq_measure (k : Polynomial.ValidZernikeIndex) :
    ∫ x, (Polynomial.zernikeDisk k.1.1 k.1.2 x) ^ 2 ∂Polynomial.zernikeDiskMeasure = 1 := by
  have hk := (Polynomial.validZernikeIndex_iff _ _).mp k.2
  simp_rw [sq]; rw [Polynomial.integral_zernikeDiskMeasure,
    Polynomial.integral_zernikeDisk_mul hk.1 hk.2 hk.1 hk.2]; simp

/-- Second moment of a finite linear combination of orthonormal $L^2(P)$ random variables. -/
theorem integral_sq_finset_sum_uncorrelated {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (S : Finset ι) {a : ι → ℝ} {ξ : ι → Ω → ℝ}
    (hξ_mem : ∀ j ∈ S, MemLp (ξ j) 2 P) (hξ_sq : ∀ j ∈ S, ∫ s, (ξ j s) ^ 2 ∂P = 1)
    (hξ_orth : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → ∫ s, ξ j s * ξ k s ∂P = 0) :
    ∫ s, (∑ j ∈ S, a j * ξ j s) ^ 2 ∂P = ∑ j ∈ S, a j ^ 2 := by
  have hexp : ∀ s, (∑ j ∈ S, a j * ξ j s) ^ 2 =
      ∑ j ∈ S, ∑ k ∈ S, (a j * a k) * (ξ j s * ξ k s) := fun s ↦ by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hint_jk : ∀ j ∈ S, ∀ k ∈ S, Integrable (fun s ↦ (a j * a k) * (ξ j s * ξ k s)) P :=
    fun j hj k hk ↦ ((hξ_mem j hj).integrable_mul (hξ_mem k hk)).const_mul (a j * a k)
  simp_rw [hexp]
  rw [integral_finsetSum S fun j hj ↦ integrable_finsetSum S fun k hk ↦ hint_jk j hj k hk]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_finsetSum S fun k hk ↦ hint_jk j hj k hk, Finset.sum_eq_single j]
  · rw [integral_const_mul]; simp_rw [← sq]; rw [hξ_sq j hj, mul_one]
  · intro k hk hkj; rw [integral_const_mul, hξ_orth j hj k hk hkj.symm, mul_zero]
  · intro hjn; exact absurd hj hjn

/-- Parseval energy identity for a finite linear combination of distinct Zernike modes on
`Polynomial.zernikeDiskMeasure`. -/
theorem integral_sq_finset_sum_zernike {ι : Type*} (S : Finset ι)
    {idx : ι → Polynomial.ValidZernikeIndex} (hidx : Function.Injective idx) (c : ι → ℝ) :
    ∫ x, (∑ j ∈ S, c j * Polynomial.zernikeDisk (idx j).1.1 (idx j).1.2 x) ^ 2
      ∂Polynomial.zernikeDiskMeasure = ∑ j ∈ S, c j ^ 2 := by
  let Zd : ι → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun j ↦ Polynomial.zernikeDisk (idx j).1.1 (idx j).1.2
  have hmem : ∀ j : ι, MemLp (Zd j) 2 Polynomial.zernikeDiskMeasure := fun j ↦ by
    simpa only [Zd, Algebra.algebraMap_self, RingHom.id_apply] using
      Polynomial.memLp_zernikeDisk ℝ (idx j).1.1 (idx j).1.2
  have hexp : ∀ x, (∑ j ∈ S, c j * Zd j x) ^ 2 =
      ∑ j ∈ S, ∑ k ∈ S, (c j * c k) * (Zd j x * Zd k x) := fun x ↦ by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hint_jk : ∀ j k : ι, Integrable (fun x ↦ (c j * c k) * (Zd j x * Zd k x))
      Polynomial.zernikeDiskMeasure := fun j k ↦
    ((hmem j).integrable_mul (hmem k)).const_mul (c j * c k)
  change ∫ x, (∑ j ∈ S, c j * Zd j x) ^ 2 ∂Polynomial.zernikeDiskMeasure = ∑ j ∈ S, c j ^ 2
  simp_rw [hexp]
  rw [integral_finsetSum S fun j _ ↦ integrable_finsetSum S fun k _ ↦ hint_jk j k]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_finsetSum S fun k _ ↦ hint_jk j k, Finset.sum_eq_single j]
  · rw [integral_const_mul]; simp_rw [← sq]; rw [integral_zernikeDisk_sq_measure (idx j), mul_one]
  · intro k _ hkj
    have hne : (idx j).1 ≠ (idx k).1 := fun h ↦ hkj (hidx (Subtype.ext h)).symm
    rw [integral_const_mul, Polynomial.integral_zernikeDiskMeasure,
      Polynomial.integral_zernikeDisk_mul_eq_zero hne, mul_zero]
  · intro hjn; exact absurd hj hjn

/-- **SWRF Statistical Consistency Theorem**: for nonnegative modal weights $\omega_j \ge 0$,
distinct valid Zernike indices `idx`, and independent standard normal coefficients
$\xi_j \sim \mathcal{N}(0, 1)$, the finite realization `swrfRealization ω ξ idx` satisfies:
1. **Mean preservation**: $\mathbb{E}[\Phi_{\mathrm{pert}}(\mathbf{x})] = 0$.
2. **Exact pointwise variance**: $\mathbb{E}[\Phi_{\mathrm{pert}}(\mathbf{x})^2] =
   \sum_j \omega_j Z_j(\mathbf{x})^2$.
3. **Pupil-averaged variance preservation**:
   $\int_{B(0,1)} \mathbb{E}[\Phi_{\mathrm{pert}}(\mathbf{x})^2]\,d\mu_{\mathrm{disk}} =
   \sum_j \omega_j$.
4. **Modal variance consistency**: $\mathbb{E}[C_j^2] = \omega_j$.
5. **Pathwise Parseval identity**:
   $\int_{B(0,1)} \Phi_{\mathrm{pert}}(s, \mathbf{x})^2\,d\mu_{\mathrm{disk}} = \sum_j C_j(s)^2$. -/
theorem swrf_statistical_consistency {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} {ω : Fin M → ℝ} (hω : ∀ j, 0 ≤ ω j)
    {idx : Fin M → Polynomial.ValidZernikeIndex} (hidx : Function.Injective idx)
    {ξ : Fin M → Ω → ℝ} (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ j, HasLaw (ξ j) (gaussianReal 0 1) P) :
    (∀ x, ∫ s, swrfRealization ω ξ idx s x ∂P = 0) ∧
      (∀ x, ∫ s, (swrfRealization ω ξ idx s x) ^ 2 ∂P =
        ∑ j : Fin M, ω j * (Polynomial.zernikeDisk (idx j).1.1 (idx j).1.2 x) ^ 2) ∧
      (∫ x, (∫ s, (swrfRealization ω ξ idx s x) ^ 2 ∂P) ∂Polynomial.zernikeDiskMeasure =
        ∑ j : Fin M, ω j) ∧
      (∀ j, ∫ s, (swrfModalCoeffGen (ω j) (ξ j s)) ^ 2 ∂P = ω j) ∧
      (∀ s, ∫ x, (swrfRealization ω ξ idx s x) ^ 2 ∂Polynomial.zernikeDiskMeasure =
        ∑ j : Fin M, (swrfModalCoeffGen (ω j) (ξ j s)) ^ 2) := by
  have hξ_mem2 : ∀ j, MemLp (ξ j) 2 P := fun j ↦ (hξ_law j).memLp (memLp_id_gaussianReal 2)
  have hξ_int : ∀ j, Integrable (ξ j) P := fun j ↦
    (hξ_law j).integrable (memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1))
  have hξ_mean : ∀ j, ∫ s, ξ j s ∂P = 0 := fun j ↦ by simpa using (hξ_law j).integral_eq
  have hξ_sq : ∀ j, ∫ s, (ξ j s) ^ 2 ∂P = 1 := fun j ↦ by
    have hc := (hξ_law j).integral_comp (f := fun t : ℝ ↦ t ^ 2) (by fun_prop)
    dsimp only [Function.comp_def] at hc; exact hc.trans integral_sq_gaussianReal_std
  have hξ_orth : ∀ j k, j ≠ k → ∫ s, ξ j s * ξ k s ∂P = 0 := fun j k hjk ↦ by
    rw [(hξ_indep.indepFun hjk).integral_fun_mul_eq_mul_integral
      (hξ_law j).aemeasurable.aestronglyMeasurable (hξ_law k).aemeasurable.aestronglyMeasurable,
      hξ_mean j, zero_mul]
  have hmean : ∀ x, ∫ s, swrfRealization ω ξ idx s x ∂P = 0 := fun x ↦ by
    have hrew : (fun s ↦ swrfRealization ω ξ idx s x) = fun s ↦ ∑ j : Fin M,
        (Real.sqrt (ω j) * Polynomial.zernikeDisk (idx j).1.1 (idx j).1.2 x) * ξ j s := by
      ext s; rw [swrfRealization_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [swrfModalCoeffGen_apply]; ring
    rw [hrew, integral_finsetSum _ fun j _ ↦ (hξ_int j).const_mul _]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, hξ_mean j, mul_zero]
  have hpt_var : ∀ x, ∫ s, (swrfRealization ω ξ idx s x) ^ 2 ∂P =
      ∑ j : Fin M, ω j * (Polynomial.zernikeDisk (idx j).1.1 (idx j).1.2 x) ^ 2 := fun x ↦ by
    let a : Fin M → ℝ := fun j ↦ Real.sqrt (ω j) * Polynomial.zernikeDisk (idx j).1.1 (idx j).1.2 x
    have hrew : (fun s ↦ (swrfRealization ω ξ idx s x) ^ 2) =
        fun s ↦ (∑ j : Fin M, a j * ξ j s) ^ 2 := by
      ext s; congr 1; rw [swrfRealization_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [a]; rw [swrfModalCoeffGen_apply]; ring
    rw [hrew, integral_sq_finset_sum_uncorrelated Finset.univ
      (fun j _ ↦ hξ_mem2 j) (fun j _ ↦ hξ_sq j) (fun j _ k _ hjk ↦ hξ_orth j k hjk)]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [a]; rw [mul_pow, Real.sq_sqrt (hω j)]
  have hpupil : ∫ x, (∫ s, (swrfRealization ω ξ idx s x) ^ 2 ∂P)
      ∂Polynomial.zernikeDiskMeasure = ∑ j : Fin M, ω j := by
    simp_rw [hpt_var]; rw [integral_finsetSum _ fun j _ ↦ by
      simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
        (Polynomial.memLp_zernikeDisk ℝ (idx j).1.1 (idx j).1.2).integrable_sq.const_mul (ω j)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_const_mul, integral_zernikeDisk_sq_measure (idx j), mul_one]
  refine ⟨hmean, hpt_var, hpupil, fun j ↦ ?_, fun s ↦ ?_⟩
  · simp_rw [swrfModalCoeffGen_apply, mul_pow, Real.sq_sqrt (hω j)]
    rw [integral_const_mul, hξ_sq j, mul_one]
  · simpa only [swrfRealization_apply] using
      integral_sq_finset_sum_zernike Finset.univ hidx (fun j ↦ swrfModalCoeffGen (ω j) (ξ j s))

/-- **Erratum Counterexample (Pointwise vs. Pupil-Averaged Variance)**: for horizontal tilt
$Z_1^1(x_0, x_1) = 2 x_0$ with $\omega_0 = 1$ and $\xi_0 \sim \mathcal{N}(0, 1)$, the pointwise
second moment equals $0 \neq 1$ at $(0, 0)$ and $9 / 4 \neq 1$ at $(3/4, 0) \in B(0, 1)$, while its
unit-disk average equals $\omega_0 = 1$. -/
theorem erratum_swrf_pointwise_variance_not_const :
    let idx : Fin 1 → Polynomial.ValidZernikeIndex :=
      fun _ ↦ ⟨(1, 1), (Polynomial.validZernikeIndex_iff 1 1).mpr ⟨by decide, by decide⟩⟩
    let ω : Fin 1 → ℝ := fun _ ↦ 1
    let ξ : Fin 1 → ℝ → ℝ := fun _ ↦ id
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let x₁ : EuclideanSpace ℝ (Fin 2) := !₂[(3 / 4 : ℝ), 0]
    x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      x₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      (∫ s, (swrfRealization ω ξ idx s x₀) ^ 2 ∂(gaussianReal 0 1) = 0) ∧
      (∫ s, (swrfRealization ω ξ idx s x₁) ^ 2 ∂(gaussianReal 0 1) = 9 / 4) ∧
      (∫ s, (swrfRealization ω ξ idx s x₀) ^ 2 ∂(gaussianReal 0 1) ≠ ∑ j : Fin 1, ω j) ∧
      (∫ s, (swrfRealization ω ξ idx s x₁) ^ 2 ∂(gaussianReal 0 1) ≠ ∑ j : Fin 1, ω j) ∧
      (∫ x, (∫ s, (swrfRealization ω ξ idx s x) ^ 2 ∂(gaussianReal 0 1))
          ∂Polynomial.zernikeDiskMeasure = ∑ j : Fin 1, ω j) := by
  dsimp only
  let idx : Fin 1 → Polynomial.ValidZernikeIndex :=
    fun _ ↦ ⟨(1, 1), (Polynomial.validZernikeIndex_iff 1 1).mpr ⟨by decide, by decide⟩⟩
  let ω : Fin 1 → ℝ := fun _ ↦ 1
  let ξ : Fin 1 → ℝ → ℝ := fun _ ↦ id
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let x₁ : EuclideanSpace ℝ (Fin 2) := !₂[(3 / 4 : ℝ), 0]
  have hx₁ : x₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [x₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    rw [show ((3 / 4 : ℝ) ^ 2 + (0 : ℝ) ^ 2) = (3 / 4 : ℝ) ^ 2 by ring,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)]; norm_num
  have hreal : ∀ x : EuclideanSpace ℝ (Fin 2),
      ∫ s, (swrfRealization ω ξ idx s x) ^ 2 ∂(gaussianReal 0 1) =
        (Polynomial.zernikeDisk 1 1 x) ^ 2 := fun x ↦ by
    have hfun : (fun s : ℝ ↦ (swrfRealization ω ξ idx s x) ^ 2) =
        fun s ↦ (Polynomial.zernikeDisk 1 1 x) ^ 2 * s ^ 2 := by
      ext s; simp only [swrfRealization_apply, Fin.sum_univ_one, swrfModalCoeffGen_apply, ω, ξ, idx,
        Real.sqrt_one, one_mul, id_eq]; ring
    rw [hfun, integral_const_mul, integral_sq_gaussianReal_std, mul_one]
  have hv₀ : ∫ s, (swrfRealization ω ξ idx s x₀) ^ 2 ∂(gaussianReal 0 1) = 0 := by
    rw [hreal, Polynomial.zernikeDisk_one_one]; simp [x₀]
  have hv₁ : ∫ s, (swrfRealization ω ξ idx s x₁) ^ 2 ∂(gaussianReal 0 1) = 9 / 4 := by
    rw [hreal, Polynomial.zernikeDisk_one_one]; simp only [x₁, Matrix.cons_val_zero]; norm_num
  have havg : ∫ x, (∫ s, (swrfRealization ω ξ idx s x) ^ 2 ∂(gaussianReal 0 1))
      ∂Polynomial.zernikeDiskMeasure = ∑ j : Fin 1, ω j := by
    simp_rw [hreal]; simpa [idx, ω] using integral_zernikeDisk_sq_measure (idx 0)
  have hsum_ω : ∑ j : Fin 1, ω j = 1 := by simp [ω]
  exact ⟨by simp, hx₁, hv₀, hv₁, by rw [hv₀, hsum_ω]; norm_num, by rw [hv₁, hsum_ω]; norm_num, havg⟩

/-- Uniform probability measure on the phase interval $(0, 2\pi]$. -/
def uniformAngleMeasure : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))
theorem uniformAngleMeasure_def : uniformAngleMeasure =
    (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi)) := by rfl

/-- `uniformAngleMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_uniformAngleMeasure :
    IsProbabilityMeasure uniformAngleMeasure := by
  refine ⟨?_⟩
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [uniformAngleMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Ioc, sub_zero, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpi).ne'
      ENNReal.ofReal_ne_top]

/-- Continuous random plane-wave field
$h_{\mathrm{pw}}(\theta, \mathbf{x}) = \sqrt{2}\cos(2\pi \langle \mathbf{f}_0, \mathbf{x}\rangle
+ \theta)$ on $\mathbb{R}^2$. -/
def randomPlaneWaveField (f₀ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt 2 * Real.cos (2 * Real.pi * inner ℝ f₀ x + θ)
theorem randomPlaneWaveField_def (f₀ : EuclideanSpace ℝ (Fin 2)) :
    randomPlaneWaveField f₀ = fun θ x ↦
      Real.sqrt 2 * Real.cos (2 * Real.pi * inner ℝ f₀ x + θ) := by rfl
@[simp, grind =] theorem randomPlaneWaveField_apply (f₀ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    randomPlaneWaveField f₀ θ x = Real.sqrt 2 * Real.cos (2 * Real.pi * inner ℝ f₀ x + θ) := by rfl

private lemma besselJ_three_one_pos : 0 < Real.besselJ 3 1 := by
  have ha_sum := Real.hasSum_besselJ_natCast 3 1; simp only [Nat.cast_ofNat] at ha_sum
  set a : ℕ → ℝ := fun j ↦
    (-1 : ℝ) ^ j * ((1 : ℝ) / 2) ^ (2 * j + 3) /
      ((j.factorial : ℝ) * ((j + 3).factorial : ℝ))
  have hsplit : Real.besselJ 3 1 = a 0 + ∑' k : ℕ, a (k + 1) := by
    rw [← ha_sum.tsum_eq, ha_sum.summable.tsum_eq_zero_add]
  have ha0 : a 0 = 1 / 48 := by norm_num [a]
  set b : ℕ → ℝ := fun k ↦ -((1 / 768 : ℝ) * (1 / 4 : ℝ) ^ k)
  have hb_sum : Summable b :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left
      (1 / 768 : ℝ)).neg
  have hb_tsum : ∑' k : ℕ, b k = -(1 / 576 : ℝ) := by
    simp only [b, tsum_neg, tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)]; norm_num
  have hle : ∀ k : ℕ, b k ≤ a (k + 1) := fun k ↦ by
    have h1 : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
    have hk1 : 1 ≤ k.factorial := Nat.factorial_pos k
    have h4n : 24 ≤ (k + 1 + 3).factorial := by
      rw [show k + 1 + 3 = k + 4 by omega, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ, Nat.factorial_succ]
      exact (by decide : 24 ≤ 4 * (3 * (2 * (1 * 1)))).trans
        (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
          (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) hk1))))
    have h2 : (24 : ℝ) ≤ ((k + 1 + 3).factorial : ℝ) := by exact_mod_cast h4n
    have hfac : (24 : ℝ) ≤ ((k + 1).factorial : ℝ) * ((k + 1 + 3).factorial : ℝ) := by nlinarith
    refine neg_le_of_abs_le ?_; dsimp only [a]
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ (2 * (k + 1) + 3)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1).factorial : ℝ) *
        ((k + 1 + 3).factorial : ℝ))]
    refine (div_le_div_of_nonneg_left (by positivity) (by norm_num) hfac).trans_eq ?_
    rw [show 2 * (k + 1) + 3 = 5 + 2 * k by omega, pow_add, pow_mul]; norm_num; ring
  have htail_ge : -(1 / 576 : ℝ) ≤ ∑' k : ℕ, a (k + 1) := by
    rw [← hb_tsum]; exact hb_sum.tsum_le_tsum hle ((summable_nat_add_iff 1).mpr ha_sum.summable)
  rw [hsplit, ha0]; linarith

private lemma integral_uniformAngleMeasure (g : ℝ → ℝ) :
    ∫ θ, g θ ∂uniformAngleMeasure = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  rw [uniformAngleMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hpi, smul_eq_mul, intervalIntegral.integral_of_le hpi]

private lemma intervalIntegral_cos_add (a : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (a + θ) = 0 := by
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t ↦ Real.sin (a + t)) (Real.cos (a + θ)) θ := fun θ _ ↦
    ((Real.hasDerivAt_sin (a + θ)).comp θ ((hasDerivAt_id θ).const_add a)).congr_deriv (by simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp [Real.sin_add_two_pi]

private lemma intervalIntegral_cos_add_two_mul (a : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (a + 2 * θ) = 0 := by
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t ↦ (1 / 2 : ℝ) * Real.sin (a + 2 * t)) (Real.cos (a + 2 * θ)) θ :=
    fun θ _ ↦ (((Real.hasDerivAt_sin (a + 2 * θ)).comp θ
      (((hasDerivAt_id θ).const_mul 2).const_add a)).const_mul (1 / 2 : ℝ)).congr_deriv
      (by simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have h4pi : a + 2 * (2 * Real.pi) = (a + 2 * Real.pi) + 2 * Real.pi := by ring
  simp [h4pi, Real.sin_add_two_pi]

private lemma integral_cos_sq_uniformAngleMeasure :
    ∫ θ, (Real.cos θ) ^ 2 ∂uniformAngleMeasure = 1 / 2 := by
  rw [integral_uniformAngleMeasure]
  have hfun : (fun θ : ℝ ↦ (Real.cos θ) ^ 2) =
      fun θ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (0 + 2 * θ) := by
    ext θ; rw [zero_add, Real.cos_two_mul]; ring
  rw [hfun, intervalIntegral.integral_add (intervalIntegrable_const)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_const_mul, intervalIntegral_cos_add_two_mul, mul_zero, add_zero]
  field_simp [Real.pi_ne_zero]

private lemma swrfModalCoeff_randomPlaneWaveField_even {n : ℕ} (hn : n % 2 = 0)
    (hk : Polynomial.validZernikeIndex n 0) {f₀ : EuclideanSpace ℝ (Fin 2)} (hf₀ : f₀ ≠ 0)
    (θ : ℝ) :
    swrfModalCoeff (randomPlaneWaveField f₀ θ) ⟨(n, 0), hk⟩ =
      (-1 : ℝ) ^ (n / 2) * Real.sqrt (n + 1) * Real.sqrt 2 *
        (Real.besselJ (n + 1) (2 * Real.pi * ‖f₀‖) / (Real.pi * ‖f₀‖)) * Real.cos θ := by
  let Z : EuclideanSpace ℝ (Fin 2) → ℝ := Polynomial.zernikeDisk n 0
  let A : ℝ := (-1 : ℝ) ^ (n / 2) * Real.sqrt (n + 1) *
    (Real.besselJ (n + 1) (2 * Real.pi * ‖f₀‖) / ‖f₀‖)
  have hft : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (Z x : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f₀ x * Complex.I) = (A : ℂ) := by
    have h := swrf_radial_zernike_fourier_true hn one_pos hf₀
    rw [zernikeBasisFT_apply] at h
    have h1 : ∀ x : EuclideanSpace ℝ (Fin 2),
        Polynomial.zernikeDisk n 0 ((1 : ℝ)⁻¹ • x) = Z x := fun x ↦ by
      simp [Z]
    simp_rw [h1] at h; rw [h]; dsimp only [A]; push_cast; simp
  have hmul_c : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (Z x : ℂ) * Complex.exp (((-(2 * Real.pi * inner ℝ f₀ x + θ) : ℝ) : ℂ) * Complex.I) =
      (A : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    rw [← hft, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [mul_assoc (Z x : ℂ), ← Complex.exp_add]; congr 2; push_cast; ring
  have hint_c : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (Z x : ℂ) * Complex.exp (((-(2 * Real.pi * inner ℝ f₀ x + θ) : ℝ) : ℂ) * Complex.I))
      (Metric.ball 0 1) volume :=
    ((by fun_prop : Continuous _).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
  have hre := congrArg Complex.re hmul_c
  change Complex.reCLM (∫ x in Metric.ball 0 1, _) = _ at hre
  rw [← Complex.reCLM.integral_comp_comm hint_c] at hre
  have hre_lhs : (fun x : EuclideanSpace ℝ (Fin 2) ↦ Complex.reCLM
      ((Z x : ℂ) * Complex.exp (((-(2 * Real.pi * inner ℝ f₀ x + θ) : ℝ) : ℂ) * Complex.I))) =
      fun x ↦ Real.cos (2 * Real.pi * inner ℝ f₀ x + θ) * Z x := by
    ext x
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, Real.cos_neg]
    ring
  have hre_rhs : ((A : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)).re = A * Real.cos θ := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  rw [hre_lhs, hre_rhs] at hre
  rw [swrfModalCoeff_apply]
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ randomPlaneWaveField f₀ θ x * Z x) =
      fun x ↦ Real.sqrt 2 * (Real.cos (2 * Real.pi * inner ℝ f₀ x + θ) * Z x) := by
    ext x; rw [randomPlaneWaveField_apply]; ring
  change (1 / Real.pi) * ∫ x in Metric.ball 0 1, randomPlaneWaveField f₀ θ x * Z x = _
  rw [hfun, integral_const_mul, hre]; dsimp only [A]
  field_simp [Real.pi_ne_zero]

private lemma swrfModalCoeff_swrfRealization {Ω : Type*} {M : ℕ} (ω : Fin M → ℝ)
    (ξ : Fin M → Ω → ℝ) {idx : Fin M → Polynomial.ValidZernikeIndex}
    (hidx : Function.Injective idx) (s : Ω) (j : Fin M) :
    swrfModalCoeff (swrfRealization ω ξ idx s) (idx j) = swrfModalCoeffGen (ω j) (ξ j s) := by
  rw [swrfModalCoeff_apply, ← Polynomial.integral_zernikeDiskMeasure]
  have hfun : (fun x ↦ swrfRealization ω ξ idx s x *
      Polynomial.zernikeDisk (idx j).1.1 (idx j).1.2 x) =
      fun x ↦ ∑ l : Fin M, swrfModalCoeffGen (ω l) (ξ l s) *
        (Polynomial.zernikeDisk (idx l).1.1 (idx l).1.2 x *
          Polynomial.zernikeDisk (idx j).1.1 (idx j).1.2 x) := by
    ext x; rw [swrfRealization_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hfun, integral_finsetSum _ fun l _ ↦ by
    simpa only [Algebra.algebraMap_self, RingHom.id_apply, Pi.mul_apply] using
      ((Polynomial.memLp_zernikeDisk ℝ (idx l).1.1 (idx l).1.2).integrable_mul
        (Polynomial.memLp_zernikeDisk ℝ (idx j).1.1 (idx j).1.2)).const_mul _]
  rw [Finset.sum_eq_single j]
  · rw [integral_const_mul]; simp_rw [← sq]; rw [integral_zernikeDisk_sq_measure (idx j), mul_one]
  · intro l _ hlj
    have hne : (idx l).1 ≠ (idx j).1 := fun h ↦ hlj (hidx (Subtype.ext h))
    rw [integral_const_mul, Polynomial.integral_zernikeDiskMeasure,
      Polynomial.integral_zernikeDisk_mul_eq_zero hne, mul_zero]
  · intro hjn; exact absurd (Finset.mem_univ j) hjn

/-- **Erratum Counterexample (Spectral Consistency, Appendix A.3 Item 3)**:
1. *Finite-disk zero-frequency leakage*: for piston $Z_0^0 \equiv 1$ with $\omega_0 = 1$ and
   $\xi_0 \sim \mathcal{N}(0, 1)$, the zero-frequency disk Fourier energy equals $\pi^2 \neq 0$
   (and $1 \neq 0$ under `Polynomial.zernikeDiskMeasure`), contradicting
   $\kappa^2 \mathrm{PSD}(0) = 0$ when $\mathrm{PSD}(0) = 0$.
2. *Off-diagonal covariance collapse*: for the continuous zero-mean stationary random plane wave
   $h_{\mathrm{pw}}(\theta, \mathbf{x}) = \sqrt{2}\cos(2\pi \langle \mathbf{f}_0, \mathbf{x}\rangle
   + \theta)$ at $\mathbf{f}_0 = ((2\pi)^{-1}, 0)$ with $\theta \sim \mathrm{Uniform}(0, 2\pi]$,
   the piston-defocus modal cross-covariance is nonzero ($\propto J_1(1) J_3(1) \neq 0$), whereas
   every independent-mode `swrfRealization` forces $\mathbb{E}[C_j C_k] = 0$ for all $j \neq k$. -/
theorem erratum_swrf_spectral_consistency_counterexample :
    (let idx₁ : Fin 1 → Polynomial.ValidZernikeIndex :=
      fun _ ↦ ⟨(0, 0), (Polynomial.validZernikeIndex_iff 0 0).mpr ⟨by decide, by decide⟩⟩
     let ω₁ : Fin 1 → ℝ := fun _ ↦ 1
     let ξ₁ : Fin 1 → ℝ → ℝ := fun _ ↦ id
     (∫ s, ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
         (swrfRealization ω₁ ξ₁ idx₁ s x : ℂ) * Complex.exp 0‖ ^ 2 ∂(gaussianReal 0 1) =
       Real.pi ^ 2) ∧
     (∫ s, ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
         (swrfRealization ω₁ ξ₁ idx₁ s x : ℂ) * Complex.exp 0‖ ^ 2 ∂(gaussianReal 0 1) ≠ 0) ∧
     (∫ s, ‖∫ x, (swrfRealization ω₁ ξ₁ idx₁ s x : ℂ) * Complex.exp 0
         ∂Polynomial.zernikeDiskMeasure‖ ^ 2 ∂(gaussianReal 0 1) = 1)) ∧
    (let f₀ : EuclideanSpace ℝ (Fin 2) := !₂[(2 * Real.pi)⁻¹, 0]
     let k₀ : Polynomial.ValidZernikeIndex :=
       ⟨(0, 0), (Polynomial.validZernikeIndex_iff 0 0).mpr ⟨by decide, by decide⟩⟩
     let k₂ : Polynomial.ValidZernikeIndex :=
       ⟨(2, 0), (Polynomial.validZernikeIndex_iff 2 0).mpr ⟨by decide, by decide⟩⟩
     Continuous (Function.uncurry (randomPlaneWaveField f₀)) ∧
     (∀ x, ∫ θ, randomPlaneWaveField f₀ θ x ∂uniformAngleMeasure = 0) ∧
     (∀ x y, ∫ θ, randomPlaneWaveField f₀ θ x * randomPlaneWaveField f₀ θ y
         ∂uniformAngleMeasure = Real.cos (2 * Real.pi * inner ℝ f₀ (x - y))) ∧
     (∫ θ, swrfModalCoeff (randomPlaneWaveField f₀ θ) k₀ *
         swrfModalCoeff (randomPlaneWaveField f₀ θ) k₂ ∂uniformAngleMeasure ≠ 0)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ} (ω : Fin M → ℝ)
      {ξ : Fin M → Ω → ℝ}, iIndepFun ξ P → (∀ j, Integrable (ξ j) P) →
      (∀ j, ∫ s, ξ j s ∂P = 0) → ∀ (idx : Fin M → Polynomial.ValidZernikeIndex)
      {j k : Fin M}, j ≠ k →
      ∫ s, swrfModalCoeffGen (ω j) (ξ j s) * swrfModalCoeffGen (ω k) (ξ k s) ∂P = 0 ∧
        (Function.Injective idx →
          ∫ s, swrfModalCoeff (swrfRealization ω ξ idx s) (idx j) *
            swrfModalCoeff (swrfRealization ω ξ idx s) (idx k) ∂P = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    let idx₁ : Fin 1 → Polynomial.ValidZernikeIndex :=
      fun _ ↦ ⟨(0, 0), (Polynomial.validZernikeIndex_iff 0 0).mpr ⟨by decide, by decide⟩⟩
    let ω₁ : Fin 1 → ℝ := fun _ ↦ 1
    let ξ₁ : Fin 1 → ℝ → ℝ := fun _ ↦ id
    have hball1 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, (1 : ℂ) = (Real.pi : ℂ) := by
      have h1 := Polynomial.integral_zernikeDiskMeasure_rclike (𝕜 := ℂ)
        (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℂ))
      rw [integral_const, measureReal_def, Polynomial.zernikeDiskMeasure_univ, ENNReal.toReal_one,
        one_smul, Complex.coe_algebraMap, Complex.ofReal_div, Complex.ofReal_one] at h1
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have h2 := congrArg ((Real.pi : ℂ) * ·) h1
      simpa [one_div, mul_inv_cancel₀ hpi] using h2.symm
    have hdisk1 : ∀ s : ℝ, ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (swrfRealization ω₁ ξ₁ idx₁ s x : ℂ) * Complex.exp 0 = (s : ℂ) * (Real.pi : ℂ) := fun s ↦ by
      have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (swrfRealization ω₁ ξ₁ idx₁ s x : ℂ) * Complex.exp 0) = fun _ ↦ (s : ℂ) * (1 : ℂ) := by
        ext x; simp [swrfRealization_apply, idx₁, ω₁, ξ₁, Polynomial.zernikeDisk_zero_zero]
      rw [hfun, integral_const_mul, hball1]
    have hnorm1 : (fun s : ℝ ↦ ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (swrfRealization ω₁ ξ₁ idx₁ s x : ℂ) * Complex.exp 0‖ ^ 2) =
        fun s ↦ Real.pi ^ 2 * s ^ 2 := by
      ext s; rw [hdisk1 s, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have heval1 : ∫ s, ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (swrfRealization ω₁ ξ₁ idx₁ s x : ℂ) * Complex.exp 0‖ ^ 2 ∂(gaussianReal 0 1) =
        Real.pi ^ 2 := by
      rw [hnorm1, integral_const_mul, integral_sq_gaussianReal_std, mul_one]
    have hnorm_m : (fun s : ℝ ↦ ‖∫ x, (swrfRealization ω₁ ξ₁ idx₁ s x : ℂ) * Complex.exp 0
        ∂Polynomial.zernikeDiskMeasure‖ ^ 2) = fun s ↦ s ^ 2 := by
      ext s
      rw [Polynomial.integral_zernikeDiskMeasure_rclike, Complex.coe_algebraMap, hdisk1 s,
        Complex.ofReal_div, Complex.ofReal_one, one_div,
        mul_left_comm, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), mul_one,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact ⟨heval1, by rw [heval1]; positivity,
      by rw [hnorm_m, integral_sq_gaussianReal_std]⟩
  · dsimp only
    let f₀ : EuclideanSpace ℝ (Fin 2) := !₂[(2 * Real.pi)⁻¹, 0]
    let k₀ : Polynomial.ValidZernikeIndex :=
      ⟨(0, 0), (Polynomial.validZernikeIndex_iff 0 0).mpr ⟨by decide, by decide⟩⟩
    let k₂ : Polynomial.ValidZernikeIndex :=
      ⟨(2, 0), (Polynomial.validZernikeIndex_iff 2 0).mpr ⟨by decide, by decide⟩⟩
    have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ by
      have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      simp [f₀, Real.pi_ne_zero] at h00
    have hf₀_norm : ‖f₀‖ = (2 * Real.pi)⁻¹ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [f₀, Real.pi_pos.le]
    have hcont : Continuous (Function.uncurry (randomPlaneWaveField f₀)) := by
      unfold Function.uncurry randomPlaneWaveField; fun_prop
    have hmean : ∀ x, ∫ θ, randomPlaneWaveField f₀ θ x ∂uniformAngleMeasure = 0 := fun x ↦ by
      rw [integral_uniformAngleMeasure]
      have hfun : (fun θ ↦ randomPlaneWaveField f₀ θ x) =
          fun θ ↦ Real.sqrt 2 * Real.cos (2 * Real.pi * inner ℝ f₀ x + θ) := rfl
      rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral_cos_add, mul_zero, mul_zero]
    have hstat : ∀ x y, ∫ θ, randomPlaneWaveField f₀ θ x * randomPlaneWaveField f₀ θ y
        ∂uniformAngleMeasure = Real.cos (2 * Real.pi * inner ℝ f₀ (x - y)) := fun x y ↦ by
      rw [integral_uniformAngleMeasure]
      let α : ℝ := 2 * Real.pi * inner ℝ f₀ x
      let β : ℝ := 2 * Real.pi * inner ℝ f₀ y
      have htrig : (fun θ ↦ randomPlaneWaveField f₀ θ x * randomPlaneWaveField f₀ θ y) =
          fun θ ↦ Real.cos (α - β) + Real.cos ((α + β) + 2 * θ) := by
        ext θ; simp only [randomPlaneWaveField_apply]
        have hcos : 2 * (Real.cos (α + θ) * Real.cos (β + θ)) =
            Real.cos (α - β) + Real.cos ((α + β) + 2 * θ) := by
          have hc1 := Real.cos_sub (α + θ) (β + θ)
          have hc2 := Real.cos_add (α + θ) (β + θ)
          rw [show (α + θ) - (β + θ) = α - β by ring] at hc1
          rw [show (α + θ) + (β + θ) = (α + β) + 2 * θ by ring] at hc2
          linarith
        calc Real.sqrt 2 * Real.cos (α + θ) * (Real.sqrt 2 * Real.cos (β + θ))
            = (Real.sqrt 2 ^ 2) * (Real.cos (α + θ) * Real.cos (β + θ)) := by ring
          _ = 2 * (Real.cos (α + θ) * Real.cos (β + θ)) := by rw [Real.sq_sqrt (by norm_num)]
          _ = Real.cos (α - β) + Real.cos ((α + β) + 2 * θ) := hcos
      rw [htrig, intervalIntegral.integral_add intervalIntegrable_const
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        intervalIntegral_cos_add_two_mul, add_zero]
      have hαβ : α - β = 2 * Real.pi * inner ℝ f₀ (x - y) := by
        dsimp only [α, β]; rw [inner_sub_right]; ring
      rw [hαβ]; field_simp [Real.pi_ne_zero]
    have hcoeff0 : ∀ θ, swrfModalCoeff (randomPlaneWaveField f₀ θ) k₀ =
        (2 * Real.sqrt 2 * Real.besselJ 1 1) * Real.cos θ := fun θ ↦ by
      have h := swrfModalCoeff_randomPlaneWaveField_even (by decide) k₀.2 hf₀_ne θ
      dsimp only [k₀] at h
      rw [hf₀_norm, mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), Nat.zero_div,
        pow_zero, one_mul, Nat.cast_zero, zero_add, Real.sqrt_one, one_mul] at h
      rw [h]; field_simp [Real.pi_ne_zero]
    have hcoeff2 : ∀ θ, swrfModalCoeff (randomPlaneWaveField f₀ θ) k₂ =
        -(2 * Real.sqrt 6 * Real.besselJ 3 1) * Real.cos θ := fun θ ↦ by
      have h := swrfModalCoeff_randomPlaneWaveField_even (by decide) k₂.2 hf₀_ne θ
      dsimp only [k₂] at h
      rw [hf₀_norm, mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)] at h
      have hsq : Real.sqrt ((2 : ℕ) + 1) * Real.sqrt 2 = Real.sqrt 6 := by
        rw [Nat.cast_ofNat, ← Real.sqrt_mul (by norm_num)]; norm_num
      have hn2 : (-1 : ℝ) ^ ((2 : ℕ) / 2) = -1 := by norm_num
      have hpi : Real.pi * (2 * Real.pi)⁻¹ = 1 / 2 := by field_simp [Real.pi_ne_zero]
      rw [h, show (-1 : ℝ) ^ ((2 : ℕ) / 2) * Real.sqrt ((2 : ℕ) + 1) * Real.sqrt 2 = -Real.sqrt 6
        by rw [hn2, neg_one_mul, neg_mul, hsq], show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num, hpi]
      ring
    have hcross : ∫ θ, swrfModalCoeff (randomPlaneWaveField f₀ θ) k₀ *
        swrfModalCoeff (randomPlaneWaveField f₀ θ) k₂ ∂uniformAngleMeasure =
        -(2 * Real.sqrt 2 * Real.sqrt 6 * Real.besselJ 1 1 * Real.besselJ 3 1) := by
      have hfun : (fun θ ↦ swrfModalCoeff (randomPlaneWaveField f₀ θ) k₀ *
          swrfModalCoeff (randomPlaneWaveField f₀ θ) k₂) =
          fun θ ↦ -(4 * Real.sqrt 2 * Real.sqrt 6 * Real.besselJ 1 1 * Real.besselJ 3 1) *
            (Real.cos θ) ^ 2 := by
        ext θ; rw [hcoeff0 θ, hcoeff2 θ]; ring
      rw [hfun, integral_const_mul, integral_cos_sq_uniformAngleMeasure]; ring
    have hcross_ne : ∫ θ, swrfModalCoeff (randomPlaneWaveField f₀ θ) k₀ *
        swrfModalCoeff (randomPlaneWaveField f₀ θ) k₂ ∂uniformAngleMeasure ≠ 0 := by
      rw [hcross]; refine neg_ne_zero.mpr ?_
      have hj1 := besselJ_one_one_pos
      have hj3 := besselJ_three_one_pos
      positivity
    exact ⟨hcont, hmean, hstat, hcross_ne⟩
  · intro Ω _ P M ω ξ hξ_indep hξ_int hξ_mean idx j k hjk
    have horth : ∫ s, swrfModalCoeffGen (ω j) (ξ j s) * swrfModalCoeffGen (ω k) (ξ k s) ∂P = 0 := by
      have hfun : (fun s ↦ swrfModalCoeffGen (ω j) (ξ j s) * swrfModalCoeffGen (ω k) (ξ k s)) =
          fun s ↦ (Real.sqrt (ω j) * Real.sqrt (ω k)) * (ξ j s * ξ k s) := by
        ext s; simp only [swrfModalCoeffGen_apply]; ring
      rw [hfun, integral_const_mul,
        (hξ_indep.indepFun hjk).integral_fun_mul_eq_mul_integral
          (hξ_int j).aestronglyMeasurable (hξ_int k).aestronglyMeasurable,
        hξ_mean j, zero_mul, mul_zero]
    exact ⟨horth, fun hidx ↦ by
      simp_rw [swrfModalCoeff_swrfRealization ω ξ hidx]; exact horth⟩

end StatisticalReconstruction

end Papers.arxiv_2506_16847
end
