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

public import Papers.arxiv_2506_16847.SWRFConsistency
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Statistical Wavefront Reconstruction Framework — Spectral Consistency & Ray Correspondence

Formalization under standard Lean axioms of the repaired spectral consistency theorem, modal
truncation bounds, Parseval total variance, and geometric-optics wave-vector correspondence from
Moriya (`arXiv:2506.16847v1`, Appendix A.3.1--A.5, `\ref{sec:SWRF}`, `ACH_16.tex:1375–1463`):

1. **Repaired Spectral Consistency**: `swrfZernikeProj`, `swrfDiskFT`, `swrfDiskFT_zernikeDisk`,
   and `swrf_spectral_consistency_repaired` (Karhunen--Loève / Zernike projection consistency
   across finite sets, enumerations, individual modal spectral weights, and total Parseval energy).
2. **Truncation Error, Parseval Total Variance & Convergence Criterion** (Appendix A.3.2):
   `swrfTruncationErrorSq`, `swrfTruncationErrorSq_eq_tsum_sub`,
   `tendsto_swrfTruncationErrorSq_zero`, `swrf_truncation_l2_mean_square`,
   `swrf_total_variance_parseval`, `swrf_convergence_criterion_iff`, and
   `exists_swrf_convergence_order`.
3. **Geometric-Optics Wave-Vector Deflection & Validity Conditions** (Appendix A.4--A.5):
   `swrfWaveDeflection`, `swrfWaveVector`, `swrfWaveVector_decomp`,
   `swrfWaveDeflection_phaseFromField`, and `norm_swrfWaveDeflection_le`.

## Formalization Notes

- Appendix A literal spectral consistency claim $\mathrm{PSD}(\Phi_{\mathrm{pert}}) \to
  \kappa^2 \mathrm{PSD}(\mathbf{f})$ fails for finite-disk or independent-mode realizations (see
  `erratum_swrf_spectral_consistency_counterexample` in `SWRFConsistency`), and holds in repaired
  form for disk-projected quadratic forms along Zernike Hilbert-basis truncations and Parseval total
  modal variance (`swrf_spectral_consistency_repaired`).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_16847

open Filter InnerProductSpace MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Gradient NNReal Real Topology

/-! ### Section 1: Repaired Spectral Consistency via Zernike Projection -/

section RepairedSpectralConsistency

/-- Finite Zernike modal projection $P_S \psi(\mathbf{x}) =
\sum_{k \in S} C_k(\psi)\,Z_{n_k}^{m_k}(\mathbf{x})$ for a finite index set
$S \subset \mathrm{ValidZernikeIndex}$. -/
def swrfZernikeProj (S : Finset Polynomial.ValidZernikeIndex)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ k ∈ S, swrfModalCoeff ψ k * Polynomial.zernikeDisk k.1.1 k.1.2 x
theorem swrfZernikeProj_def (S : Finset Polynomial.ValidZernikeIndex)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    swrfZernikeProj S ψ = fun x ↦
      ∑ k ∈ S, swrfModalCoeff ψ k * Polynomial.zernikeDisk k.1.1 k.1.2 x := by rfl
@[simp, grind =] theorem swrfZernikeProj_apply (S : Finset Polynomial.ValidZernikeIndex)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    swrfZernikeProj S ψ x =
      ∑ k ∈ S, swrfModalCoeff ψ k * Polynomial.zernikeDisk k.1.1 k.1.2 x := by rfl

/-- Unit-disk normalized 2D Fourier transform
$\widehat{\phi}_{\mathbb{D}}(\mathbf{f}) = \pi^{-1} \int_{B(0, 1)} \phi(\mathbf{x})\,
e^{-i 2\pi \langle \mathbf{f}, \mathbf{x}\rangle}\,d\mathbf{x}$. -/
def swrfDiskFT (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (f : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
    (φ x : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I)
theorem swrfDiskFT_def (φ : EuclideanSpace ℝ (Fin 2) → ℝ) : swrfDiskFT φ = fun f ↦
    (Real.pi : ℂ)⁻¹ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (φ x : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I) := by rfl
@[simp, grind =] theorem swrfDiskFT_apply (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : EuclideanSpace ℝ (Fin 2)) : swrfDiskFT φ f =
      (Real.pi : ℂ)⁻¹ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (φ x : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I) := by rfl

/-- Evaluation of `swrfDiskFT` on unit-disk Zernike modes recovers `zernikeNormalizedBasisFT`. -/
theorem swrfDiskFT_zernikeDisk (n : ℕ) (m : ℤ) (f : EuclideanSpace ℝ (Fin 2)) :
    swrfDiskFT (Polynomial.zernikeDisk n m) f = zernikeNormalizedBasisFT n m 1 f := by
  simp [swrfDiskFT_apply, zernikeNormalizedBasisFT_one, zernikeBasisFT_apply]

private lemma swrf_cov_abs_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {h : Ω → EuclideanSpace ℝ (Fin 2) → ℝ} {R_h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcov_int : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Integrable (fun s ↦ h s x * h s y) P)
    (hcov : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ∫ s, h s x * h s y ∂P = R_h (x - y)) :
    (0 ≤ R_h 0) ∧
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |R_h (x - y)| ≤ R_h 0 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball 0 1 := Metric.mem_ball_self one_pos
  have hR0 : 0 ≤ R_h 0 := by
    rw [← sub_self (0 : EuclideanSpace ℝ (Fin 2)), ← hcov 0 h0 0 h0]
    exact integral_nonneg fun s ↦ mul_self_nonneg _
  refine ⟨hR0, fun x hx y hy ↦ ?_⟩
  rw [← hcov x hx y hy]
  refine abs_integral_le_integral_abs.trans ?_
  have hint_bound : Integrable (fun s ↦ (1 / 2 : ℝ) * (h s x * h s x + h s y * h s y)) P :=
    ((hcov_int x hx x hx).add (hcov_int y hy y hy)).const_mul (1 / 2 : ℝ)
  refine (integral_mono (hcov_int x hx y hy).abs hint_bound fun s ↦ ?_).trans_eq ?_
  · rw [abs_mul]
    nlinarith [sq_nonneg (|h s x| - |h s y|), sq_abs (h s x), sq_abs (h s y)]
  · rw [integral_const_mul, integral_add (hcov_int x hx x hx) (hcov_int y hy y hy),
      hcov x hx x hx, hcov y hy y hy, sub_self, sub_self]; ring

private lemma swrf_quad_form_disk_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (κ : ℝ)
    {h : Ω → EuclideanSpace ℝ (Fin 2) → ℝ} (hh_meas : Measurable (Function.uncurry h))
    {R_h : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_cont : Continuous R_h) (hR_int : Integrable R_h)
    (hPSD_int : Integrable (swrfPSD (fun τ ↦ (R_h τ : ℂ))))
    (hcov_int : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Integrable (fun s ↦ h s x * h s y) P)
    (hcov : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ∫ s, h s x * h s y ∂P = R_h (x - y))
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContinuousOn φ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    Integrable (fun s ↦ (∫ x, swrfPhaseFromField κ (h s) x * φ x
        ∂Polynomial.zernikeDiskMeasure) ^ 2) P ∧
      ∫ s, (∫ x, swrfPhaseFromField κ (h s) x * φ x ∂Polynomial.zernikeDiskMeasure) ^ 2 ∂P =
        κ ^ 2 * ∫ f : EuclideanSpace ℝ (Fin 2),
          (swrfPSD (fun τ ↦ (R_h τ : ℂ)) f).re * ‖swrfDiskFT φ f‖ ^ 2 := by
  let Z : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.pi⁻¹ * φ x
  have hZ : ContinuousOn Z (Metric.closedBall 0 1) := continuousOn_const.mul hφ
  have hrew : ∀ s : Ω,
      ∫ x, swrfPhaseFromField κ (h s) x * φ x ∂Polynomial.zernikeDiskMeasure =
        κ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, h s x * Z x := fun s ↦ by
    rw [Polynomial.integral_zernikeDiskMeasure, one_div, ← integral_const_mul,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [Z]; rw [swrfPhaseFromField_apply]; ring
  have hint := (swrf_disk_quadratic_form_eq_and_integrable P κ 1 one_pos hh_meas hcov_int
    hcov hZ).1
  have hsw := swrf_spectral_weight_formula P κ 1 one_pos hh_meas hR_cont hR_int hPSD_int hcov_int
    hcov hZ
  have hft : ∀ f : EuclideanSpace ℝ (Fin 2),
      ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (Z x : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I)‖ ^ 2 =
        ‖swrfDiskFT φ f‖ ^ 2 := fun f ↦ by
    congr 2; rw [swrfDiskFT_apply, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [Z]; push_cast; ring
  simp_rw [hrew]; refine ⟨hint, ?_⟩
  rw [hsw]; simp_rw [hft]

private lemma swrf_quad_form_disk_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (κ : ℝ)
    {h : Ω → EuclideanSpace ℝ (Fin 2) → ℝ} (hh_meas : Measurable (Function.uncurry h))
    {R_h : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_cont : Continuous R_h)
    (hcov_int : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Integrable (fun s ↦ h s x * h s y) P)
    (hcov : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ∫ s, h s x * h s y ∂P = R_h (x - y))
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContinuousOn φ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    ∫ s, (∫ x, swrfPhaseFromField κ (h s) x * φ x ∂Polynomial.zernikeDiskMeasure) ^ 2 ∂P ≤
      κ ^ 2 * R_h 0 * ∫ x, φ x ^ 2 ∂Polynomial.zernikeDiskMeasure := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  set D : Set E2 := Metric.ball 0 1
  set μB : Measure E2 := volume.restrict D
  obtain ⟨hR0_nn, hR_le⟩ := swrf_cov_abs_le P hcov_int hcov
  let Z : E2 → ℝ := fun x ↦ Real.pi⁻¹ * φ x
  have hZ : ContinuousOn Z (Metric.closedBall 0 1) := continuousOn_const.mul hφ
  have hrew : ∀ s : Ω,
      ∫ x, swrfPhaseFromField κ (h s) x * φ x ∂Polynomial.zernikeDiskMeasure =
        κ * ∫ x in D, h s x * Z x := fun s ↦ by
    rw [Polynomial.integral_zernikeDiskMeasure, one_div, ← integral_const_mul,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [Z]; rw [swrfPhaseFromField_apply]; ring
  simp_rw [hrew]
  rw [(swrf_disk_quadratic_form_eq_and_integrable P κ 1 one_pos hh_meas hcov_int hcov hZ).2,
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg κ)
  have hμB_fin : IsFiniteMeasure μB :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hZ_int : Integrable Z μB :=
    (hZ.integrableOn_compact (isCompact_closedBall (0 : E2) 1)).mono_set
      Metric.ball_subset_closedBall
  have hφ_int : Integrable φ μB :=
    (hφ.integrableOn_compact (isCompact_closedBall (0 : E2) 1)).mono_set
      Metric.ball_subset_closedBall
  have hφ_sq_int : Integrable (fun x ↦ φ x ^ 2) Polynomial.zernikeDiskMeasure := by
    have hcont_sq : ContinuousOn (fun x ↦ φ x ^ 2) (Metric.closedBall 0 1) := hφ.pow 2
    have h1 : Integrable (fun x ↦ φ x ^ 2) μB :=
      (hcont_sq.integrableOn_compact (isCompact_closedBall (0 : E2) 1)).mono_set
        Metric.ball_subset_closedBall
    rw [Polynomial.zernikeDiskMeasure_def]
    exact h1.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.pi_pos).ne')
  have hae_prod : ∀ᵐ q ∂(μB.prod μB), q.1 ∈ D ∧ q.2 ∈ D := by
    rw [Measure.prod_restrict D D]
    exact ae_restrict_mem (measurableSet_ball.prod measurableSet_ball)
  have hdom_int : Integrable (fun q : E2 × E2 ↦ R_h 0 * (|Z q.1| * |Z q.2|)) (μB.prod μB) :=
    (hZ_int.abs.mul_prod hZ_int.abs).const_mul (R_h 0)
  have hq_int : Integrable (fun q : E2 × E2 ↦ Z q.1 * Z q.2 * R_h (q.1 - q.2)) (μB.prod μB) := by
    refine hdom_int.mono' (((hZ_int.aestronglyMeasurable.comp_fst).mul
      (hZ_int.aestronglyMeasurable.comp_snd)).mul
      (hR_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable) ?_
    filter_upwards [hae_prod] with q ⟨hq1, hq2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |Z q.1| * |Z q.2| * |R_h (q.1 - q.2)|
        ≤ |Z q.1| * |Z q.2| * R_h 0 :=
          mul_le_mul_of_nonneg_left (hR_le q.1 hq1 q.2 hq2) (by positivity)
      _ = R_h 0 * (|Z q.1| * |Z q.2|) := by ring
  have hstep_a : ∫ q : E2 × E2, Z q.1 * Z q.2 * R_h (q.1 - q.2) ∂(μB.prod μB) ≤
      R_h 0 * (∫ x, |φ x| ∂Polynomial.zernikeDiskMeasure) ^ 2 := by
    refine (integral_mono_ae hq_int hdom_int ?_).trans_eq ?_
    · filter_upwards [hae_prod] with q ⟨hq1, hq2⟩
      calc Z q.1 * Z q.2 * R_h (q.1 - q.2)
          ≤ |Z q.1 * Z q.2 * R_h (q.1 - q.2)| := le_abs_self _
        _ = |Z q.1| * |Z q.2| * |R_h (q.1 - q.2)| := by rw [abs_mul, abs_mul]
        _ ≤ |Z q.1| * |Z q.2| * R_h 0 :=
            mul_le_mul_of_nonneg_left (hR_le q.1 hq1 q.2 hq2) (by positivity)
        _ = R_h 0 * (|Z q.1| * |Z q.2|) := by ring
    · rw [integral_const_mul,
        integral_prod_mul (μ := μB) (ν := μB) (fun x ↦ |Z x|) (fun x ↦ |Z x|)]
      have hZ_abs : ∫ x, |Z x| ∂μB = ∫ x, |φ x| ∂Polynomial.zernikeDiskMeasure := by
        change ∫ x in Metric.ball (0 : E2) 1, |Z x| = _
        rw [Polynomial.integral_zernikeDiskMeasure, one_div, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [Z]; rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
      rw [hZ_abs, sq]
  have hφ_int_μD : Integrable φ Polynomial.zernikeDiskMeasure := by
    rw [Polynomial.zernikeDiskMeasure_def]
    exact hφ_int.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.pi_pos).ne')
  have hstep_b : (∫ x, |φ x| ∂Polynomial.zernikeDiskMeasure) ^ 2 ≤
      ∫ x, φ x ^ 2 ∂Polynomial.zernikeDiskMeasure := by
    set m : ℝ := ∫ x, |φ x| ∂Polynomial.zernikeDiskMeasure
    have h2m : ∫ x, 2 * m * |φ x| ∂Polynomial.zernikeDiskMeasure ≤
        ∫ x, (m ^ 2 + φ x ^ 2) ∂Polynomial.zernikeDiskMeasure := by
      refine integral_mono (hφ_int_μD.abs.const_mul (2 * m))
        ((integrable_const (m ^ 2)).add hφ_sq_int) fun x ↦ ?_
      nlinarith [sq_nonneg (m - |φ x|), sq_abs (φ x)]
    rw [integral_const_mul, integral_add (integrable_const _) hφ_sq_int, integral_const,
      measureReal_def, Polynomial.zernikeDiskMeasure_univ, ENNReal.toReal_one, one_smul] at h2m
    change 2 * m * m ≤ m ^ 2 + ∫ x, φ x ^ 2 ∂Polynomial.zernikeDiskMeasure at h2m
    linarith
  exact hstep_a.trans (mul_le_mul_of_nonneg_left hstep_b hR0_nn)

private lemma swrf_zernikeProj_tendsto_l2_zero {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContinuousOn ψ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    Tendsto (fun S : Finset Polynomial.ValidZernikeIndex ↦
      ∫ x, (ψ x - swrfZernikeProj S ψ x) ^ 2 ∂Polynomial.zernikeDiskMeasure) atTop (𝓝 0) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let b := Polynomial.zernikeDiskHilbertBasis ℝ
  have hψ_mem : MemLp ψ 2 Polynomial.zernikeDiskMeasure := by
    have hcont_sq : ContinuousOn (fun x ↦ ψ x ^ 2) (Metric.closedBall 0 1) := hψ.pow 2
    have h1 : Integrable (fun x ↦ ψ x ^ 2) (volume.restrict (Metric.ball 0 1)) :=
      (hcont_sq.integrableOn_compact (isCompact_closedBall (0 : E2) 1)).mono_set
        Metric.ball_subset_closedBall
    have h2 : Integrable (fun x ↦ ψ x ^ 2) Polynomial.zernikeDiskMeasure := by
      rw [Polynomial.zernikeDiskMeasure_def]
      exact h1.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.pi_pos).ne')
    have hmeas : AEStronglyMeasurable ψ Polynomial.zernikeDiskMeasure := by
      rw [Polynomial.zernikeDiskMeasure_def]
      exact ((hψ.mono Metric.ball_subset_closedBall).aestronglyMeasurable
        measurableSet_ball).smul_measure _
    exact (memLp_two_iff_integrable_sq hmeas).mpr h2
  let ψ_Lp : Lp ℝ 2 Polynomial.zernikeDiskMeasure := hψ_mem.toLp ψ
  have hinner_ψ : ∀ k : Polynomial.ValidZernikeIndex, inner ℝ (b k) ψ_Lp = swrfModalCoeff ψ k := by
    intro k
    rw [inner_zernikeDiskHilbertBasis_eq_swrfModalCoeff, swrfModalCoeff_apply, swrfModalCoeff_apply]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [Polynomial.ae_zernikeDiskMeasure_iff.mp hψ_mem.coeFn_toLp] with x hx
    rw [hx]
  have hae_proj : ∀ S : Finset Polynomial.ValidZernikeIndex,
      (⇑(∑ k ∈ S, inner ℝ (b k) ψ_Lp • b k) : E2 → ℝ) =ᵐ[Polynomial.zernikeDiskMeasure]
        swrfZernikeProj S ψ := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, swrfZernikeProj_def]
      filter_upwards [Lp.coeFn_zero ℝ 2 Polynomial.zernikeDiskMeasure] with x hx; exact hx
    | @insert k S hk ih =>
      rw [Finset.sum_insert hk]
      filter_upwards [Lp.coeFn_add (inner ℝ (b k) ψ_Lp • b k)
        (∑ j ∈ S, inner ℝ (b j) ψ_Lp • b j),
        Lp.coeFn_smul (inner ℝ (b k) ψ_Lp) (b k),
        Polynomial.coeFn_zernikeDiskHilbertBasis ℝ k, ih] with x hadd hsmul hbk hih
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hbk, Algebra.algebraMap_self,
        RingHom.id_apply, hinner_ψ k, hih]
      simp only [swrfZernikeProj_apply, Finset.sum_insert hk]
  have hnorm_diff : ∀ S : Finset Polynomial.ValidZernikeIndex,
      ∫ x, (ψ x - swrfZernikeProj S ψ x) ^ 2 ∂Polynomial.zernikeDiskMeasure =
        ‖ψ_Lp - ∑ k ∈ S, inner ℝ (b k) ψ_Lp • b k‖ ^ 2 := fun S ↦ by
    let d : Lp ℝ 2 Polynomial.zernikeDiskMeasure := ψ_Lp - ∑ k ∈ S, inner ℝ (b k) ψ_Lp • b k
    have hd_ae : (⇑d : E2 → ℝ) =ᵐ[Polynomial.zernikeDiskMeasure]
        fun x ↦ ψ x - swrfZernikeProj S ψ x := by
      filter_upwards [Lp.coeFn_sub ψ_Lp (∑ k ∈ S, inner ℝ (b k) ψ_Lp • b k),
        hψ_mem.coeFn_toLp, hae_proj S] with x hsub hψx hpx
      rw [hsub, Pi.sub_apply, hψx, hpx]
    rw [← inner_self_eq_norm_sq (𝕜 := ℝ) d, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hd_ae] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm_diff]
  have hsum_fin : Tendsto (fun S : Finset Polynomial.ValidZernikeIndex ↦
      ∑ k ∈ S, inner ℝ (b k) ψ_Lp • b k) atTop (𝓝 ψ_Lp) :=
    Polynomial.hasSum_repr_zernikeDisk ℝ ψ_Lp
  have hnorm0 : Tendsto (fun S : Finset Polynomial.ValidZernikeIndex ↦
      ‖ψ_Lp - ∑ k ∈ S, inner ℝ (b k) ψ_Lp • b k‖) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hsum_fin).congr fun S ↦ norm_sub_rev _ ψ_Lp
  have ht2 : Tendsto (fun S : Finset Polynomial.ValidZernikeIndex ↦
      ‖ψ_Lp - ∑ k ∈ S, inner ℝ (b k) ψ_Lp • b k‖ ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) :=
    (continuous_pow 2).continuousAt.tendsto.comp hnorm0
  simpa only [zero_pow two_ne_zero] using ht2

private lemma swrf_phase_integrable_sq_prod {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (κ : ℝ)
    {h : Ω → EuclideanSpace ℝ (Fin 2) → ℝ} (hh_meas : Measurable (Function.uncurry h))
    {R_h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcov_int : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Integrable (fun s ↦ h s x * h s y) P)
    (hcov : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ∫ s, h s x * h s y ∂P = R_h (x - y)) :
    Integrable (fun p : Ω × EuclideanSpace ℝ (Fin 2) ↦ (κ * h p.1 p.2) ^ 2)
        (P.prod Polynomial.zernikeDiskMeasure) ∧
      ∀ᵐ s ∂P, MemLp (fun x ↦ κ * h s x) 2 Polynomial.zernikeDiskMeasure := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  have hae_ball : ∀ᵐ x ∂Polynomial.zernikeDiskMeasure, x ∈ Metric.ball (0 : E2) 1 :=
    Polynomial.ae_zernikeDiskMeasure_iff.mpr (ae_restrict_mem measurableSet_ball)
  let G : Ω × E2 → ℝ := fun p ↦ (κ * h p.1 p.2) ^ 2
  have hG_meas : Measurable G := (hh_meas.const_mul κ).pow_const 2
  have hG_int : Integrable G (P.prod Polynomial.zernikeDiskMeasure) := by
    refine ⟨hG_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hG_meas.eNorm.aemeasurable]
    have hbound : ∀ᵐ x ∂Polynomial.zernikeDiskMeasure,
        ∫⁻ s, ‖G (s, x)‖ₑ ∂P = ENNReal.ofReal (κ ^ 2 * R_h 0) := by
      filter_upwards [hae_ball] with x hx
      have hs_int : Integrable (fun s ↦ G (s, x)) P := by
        have hfun : (fun s ↦ G (s, x)) = fun s ↦ κ ^ 2 * (h s x * h s x) := by
          ext s; dsimp only [G]; ring
        rw [hfun]; exact (hcov_int x hx x hx).const_mul (κ ^ 2)
      have h_enorm : ∀ s, ‖G (s, x)‖ₑ = ENNReal.ofReal (G (s, x)) :=
        fun s ↦ Real.eNorm_eq_ofReal (sq_nonneg _)
      simp_rw [h_enorm]
      rw [← ofReal_integral_eq_lintegral_ofReal hs_int (ae_of_all _ fun s ↦ sq_nonneg _)]
      congr 1
      have hfun : (fun s ↦ G (s, x)) = fun s ↦ κ ^ 2 * (h s x * h s x) := by
        ext s; dsimp only [G]; ring
      rw [hfun, integral_const_mul, hcov x hx x hx, sub_self]
    rw [lintegral_congr_ae hbound, lintegral_const, Polynomial.zernikeDiskMeasure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  refine ⟨hG_int, ?_⟩
  filter_upwards [hG_int.prod_right_ae] with s hs
  exact (memLp_two_iff_integrable_sq
    ((hh_meas.comp measurable_prodMk_left).const_mul κ).aestronglyMeasurable).mpr hs

private lemma swrf_phase_pairing_aestronglyMeasurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (κ : ℝ)
    {h : Ω → EuclideanSpace ℝ (Fin 2) → ℝ} (hh_meas : Measurable (Function.uncurry h))
    (hG_int : Integrable (fun p : Ω × EuclideanSpace ℝ (Fin 2) ↦ (κ * h p.1 p.2) ^ 2)
      (P.prod Polynomial.zernikeDiskMeasure))
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContinuousOn φ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    AEStronglyMeasurable
      (fun s ↦ ∫ x, swrfPhaseFromField κ (h s) x * φ x ∂Polynomial.zernikeDiskMeasure) P := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  obtain ⟨Mφ, hMφ⟩ := (isCompact_closedBall (0 : E2) 1).exists_bound_of_continuousOn hφ
  let Mφ₀ : ℝ := max 0 Mφ
  have hφ_meas : AEStronglyMeasurable φ Polynomial.zernikeDiskMeasure := by
    rw [Polynomial.zernikeDiskMeasure_def]
    exact ((hφ.mono Metric.ball_subset_closedBall).aestronglyMeasurable
      measurableSet_ball).smul_measure _
  let H : Ω × E2 → ℝ := fun p ↦ swrfPhaseFromField κ (h p.1) p.2 * φ p.2
  have hH_meas : AEStronglyMeasurable H (P.prod Polynomial.zernikeDiskMeasure) := by
    refine (((hh_meas.const_mul κ).aestronglyMeasurable).mul
      (hφ_meas.comp_snd (μ := P))).congr (ae_of_all _ fun p ↦ ?_)
    simp [H, Function.uncurry, swrfPhaseFromField_apply]
  have hae_ball : ∀ᵐ x ∂Polynomial.zernikeDiskMeasure, x ∈ Metric.ball (0 : E2) 1 :=
    Polynomial.ae_zernikeDiskMeasure_iff.mpr (ae_restrict_mem measurableSet_ball)
  have hae_D : ∀ᵐ p ∂(P.prod Polynomial.zernikeDiskMeasure), p.2 ∈ Metric.ball (0 : E2) 1 := by
    have hmD : MeasurableSet {p : Ω × E2 | p.2 ∈ Metric.ball (0 : E2) 1} :=
      measurableSet_ball.preimage measurable_snd
    rw [Measure.ae_prod_iff_ae_ae hmD]
    exact ae_of_all P fun _ ↦ hae_ball
  have hH_int : Integrable H (P.prod Polynomial.zernikeDiskMeasure) := by
    refine (((integrable_const (1 : ℝ)).add hG_int).const_mul (Mφ₀ / 2)).mono' hH_meas ?_
    filter_upwards [hae_D] with p hp
    have hφp : |φ p.2| ≤ Mφ₀ := by
      have h0 : |φ p.2| ≤ Mφ := by
        simpa only [Real.norm_eq_abs] using hMφ p.2 (Metric.ball_subset_closedBall hp)
      exact h0.trans (le_max_right 0 Mφ)
    have habs : |κ * h p.1 p.2| ≤ (1 + (κ * h p.1 p.2) ^ 2) / 2 := by
      nlinarith [sq_nonneg (|κ * h p.1 p.2| - 1), sq_abs (κ * h p.1 p.2)]
    rw [Real.norm_eq_abs]
    calc |H p| = |κ * h p.1 p.2| * |φ p.2| := by simp [H, swrfPhaseFromField_apply, abs_mul]
      _ ≤ ((1 + (κ * h p.1 p.2) ^ 2) / 2) * Mφ₀ :=
          mul_le_mul habs hφp (abs_nonneg _) (by positivity)
      _ = Mφ₀ / 2 * (1 + (κ * h p.1 p.2) ^ 2) := by ring
  exact hH_int.integral_prod_left.aestronglyMeasurable

private lemma swrf_spectral_quadratic_tendsto_finset {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (κ : ℝ)
    {h : Ω → EuclideanSpace ℝ (Fin 2) → ℝ} (hh_meas : Measurable (Function.uncurry h))
    {R_h : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_cont : Continuous R_h) (hR_int : Integrable R_h)
    (hPSD_int : Integrable (swrfPSD (fun τ ↦ (R_h τ : ℂ))))
    (hcov_int : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Integrable (fun s ↦ h s x * h s y) P)
    (hcov : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ∫ s, h s x * h s y ∂P = R_h (x - y))
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContinuousOn ψ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    Tendsto (fun S : Finset Polynomial.ValidZernikeIndex ↦
        κ ^ 2 * ∫ f : EuclideanSpace ℝ (Fin 2),
          (swrfPSD (fun τ ↦ (R_h τ : ℂ)) f).re * ‖swrfDiskFT (swrfZernikeProj S ψ) f‖ ^ 2)
      atTop
      (𝓝 (κ ^ 2 * ∫ f : EuclideanSpace ℝ (Fin 2),
        (swrfPSD (fun τ ↦ (R_h τ : ℂ)) f).re * ‖swrfDiskFT ψ f‖ ^ 2)) := by
  obtain ⟨hG_int, hae_h_mem⟩ := swrf_phase_integrable_sq_prod P κ hh_meas hcov_int hcov
  have hproj_cont : ∀ S : Finset Polynomial.ValidZernikeIndex, Continuous (swrfZernikeProj S ψ) :=
    fun S ↦ continuous_finsetSum _ fun k _ ↦
      continuous_const.mul (Polynomial.continuous_zernikeDisk k.1.1 k.1.2)
  have hquad_ψ := swrf_quad_form_disk_eq P κ hh_meas hR_cont hR_int hPSD_int hcov_int hcov hψ
  have hS_eq : ∀ S : Finset Polynomial.ValidZernikeIndex,
      ∫ s, (∫ x, swrfPhaseFromField κ (h s) x * swrfZernikeProj S ψ x
          ∂Polynomial.zernikeDiskMeasure) ^ 2 ∂P =
        κ ^ 2 * ∫ f : EuclideanSpace ℝ (Fin 2), (swrfPSD (fun τ ↦ (R_h τ : ℂ)) f).re *
          ‖swrfDiskFT (swrfZernikeProj S ψ) f‖ ^ 2 := fun S ↦
    (swrf_quad_form_disk_eq P κ hh_meas hR_cont hR_int hPSD_int hcov_int hcov
      (hproj_cont S).continuousOn).2
  let X : Ω → ℝ := fun s ↦ ∫ x, swrfPhaseFromField κ (h s) x * ψ x ∂Polynomial.zernikeDiskMeasure
  let X_S : Finset Polynomial.ValidZernikeIndex → Ω → ℝ :=
    fun S s ↦ ∫ x, swrfPhaseFromField κ (h s) x * swrfZernikeProj S ψ x
      ∂Polynomial.zernikeDiskMeasure
  have hX_int : Integrable (fun s ↦ X s ^ 2) P := hquad_ψ.1
  have hXS_int : ∀ S, Integrable (fun s ↦ X_S S s ^ 2) P := fun S ↦
    (swrf_quad_form_disk_eq P κ hh_meas hR_cont hR_int hPSD_int hcov_int hcov
      (hproj_cont S).continuousOn).1
  have hX_meas : AEStronglyMeasurable X P :=
    swrf_phase_pairing_aestronglyMeasurable P κ hh_meas hG_int hψ
  have hXS_meas : ∀ S, AEStronglyMeasurable (X_S S) P := fun S ↦
    swrf_phase_pairing_aestronglyMeasurable P κ hh_meas hG_int (hproj_cont S).continuousOn
  have hdiff_ae : ∀ S : Finset Polynomial.ValidZernikeIndex,
      (fun s ↦ (X s - X_S S s) ^ 2) =ᵐ[P] fun s ↦ (∫ x, swrfPhaseFromField κ (h s) x *
        (ψ x - swrfZernikeProj S ψ x) ∂Polynomial.zernikeDiskMeasure) ^ 2 := by
    intro S
    obtain ⟨Mψ, hMψ⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).exists_bound_of_continuousOn hψ
    obtain ⟨MP, hMP⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).exists_bound_of_continuousOn
        (hproj_cont S).continuousOn
    filter_upwards [hae_h_mem] with s hs
    have h1_int : Integrable (fun x ↦ swrfPhaseFromField κ (h s) x * ψ x)
        Polynomial.zernikeDiskMeasure := by
      have h1 : Integrable (fun x ↦ ψ x * (κ * h s x)) Polynomial.zernikeDiskMeasure := by
        refine (hs.integrable one_le_two).bdd_mul (c := Mψ) ?_ ?_
        · rw [Polynomial.zernikeDiskMeasure_def]
          exact ((hψ.mono Metric.ball_subset_closedBall).aestronglyMeasurable
            measurableSet_ball).smul_measure _
        · filter_upwards [Polynomial.ae_zernikeDiskMeasure_iff.mpr
            (ae_restrict_mem measurableSet_ball)] with x hx
          exact hMψ x (Metric.ball_subset_closedBall hx)
      exact h1.congr (ae_of_all _ fun x ↦ by dsimp only; rw [swrfPhaseFromField_apply, mul_comm])
    have h2_int : Integrable (fun x ↦ swrfPhaseFromField κ (h s) x * swrfZernikeProj S ψ x)
        Polynomial.zernikeDiskMeasure := by
      have h2 : Integrable (fun x ↦ swrfZernikeProj S ψ x * (κ * h s x))
          Polynomial.zernikeDiskMeasure := by
        refine (hs.integrable one_le_two).bdd_mul (c := MP)
          (hproj_cont S).aestronglyMeasurable ?_
        filter_upwards [Polynomial.ae_zernikeDiskMeasure_iff.mpr
          (ae_restrict_mem measurableSet_ball)] with x hx
        exact hMP x (Metric.ball_subset_closedBall hx)
      exact h2.congr (ae_of_all _ fun x ↦ by dsimp only; rw [swrfPhaseFromField_apply, mul_comm])
    dsimp only [X, X_S]
    rw [← integral_sub h1_int h2_int]
    congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); ring
  have hdiff_tend : Tendsto (fun S : Finset Polynomial.ValidZernikeIndex ↦
      ∫ s, (X s - X_S S s) ^ 2 ∂P) atTop (𝓝 0) := by
    have hle : ∀ S : Finset Polynomial.ValidZernikeIndex,
        0 ≤ ∫ s, (X s - X_S S s) ^ 2 ∂P ∧
          ∫ s, (X s - X_S S s) ^ 2 ∂P ≤ κ ^ 2 * R_h 0 *
            ∫ x, (ψ x - swrfZernikeProj S ψ x) ^ 2 ∂Polynomial.zernikeDiskMeasure := fun S ↦ by
      rw [integral_congr_ae (hdiff_ae S)]
      exact ⟨integral_nonneg fun s ↦ sq_nonneg _,
        swrf_quad_form_disk_le P κ hh_meas hR_cont hcov_int hcov
          (hψ.sub (hproj_cont S).continuousOn)⟩
    have htop : Tendsto (fun S : Finset Polynomial.ValidZernikeIndex ↦
        κ ^ 2 * R_h 0 * ∫ x, (ψ x - swrfZernikeProj S ψ x) ^ 2
          ∂Polynomial.zernikeDiskMeasure) atTop (𝓝 0) := by
      simpa only [mul_zero] using (swrf_zernikeProj_tendsto_l2_zero hψ).const_mul (κ ^ 2 * R_h 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
      (fun S ↦ (hle S).1) (fun S ↦ (hle S).2)
  simp_rw [← hS_eq, ← hquad_ψ.2]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C : ℝ := ∫ s, X s ^ 2 ∂P + 1
  have hC : 0 < C := by
    have h0 : 0 ≤ ∫ s, X s ^ 2 ∂P := integral_nonneg fun s ↦ sq_nonneg _
    linarith
  set t : ℝ := Real.sqrt ((ε / 2) / C)
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht_sq : t ^ 2 * C = ε / 2 := by
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hC.ne']
  have hδ : 0 < (ε / 2) / (1 + t⁻¹ ^ 2) := by positivity
  obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.mp hdiff_tend ((ε / 2) / (1 + t⁻¹ ^ 2)) hδ
  refine ⟨S₀, fun S hS ↦ ?_⟩
  have hdiff_int : Integrable (fun s ↦ (X s - X_S S s) ^ 2) P := by
    refine ((hX_int.add (hXS_int S)).const_mul 2).mono' ((hX_meas.sub (hXS_meas S)).pow 2) ?_
    refine ae_of_all P fun s ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change (X s - X_S S s) ^ 2 ≤ 2 * (X s ^ 2 + X_S S s ^ 2)
    nlinarith [sq_nonneg (X s + X_S S s)]
  have habs_int : Integrable (fun s ↦ |X s ^ 2 - X_S S s ^ 2|) P :=
    (hX_int.sub (hXS_int S)).abs
  have hbound_int : Integrable
      (fun s ↦ t ^ 2 * X s ^ 2 + (1 + t⁻¹ ^ 2) * (X s - X_S S s) ^ 2) P :=
    (hX_int.const_mul (t ^ 2)).add (hdiff_int.const_mul (1 + t⁻¹ ^ 2))
  have hpt : ∀ s : Ω, |X s ^ 2 - X_S S s ^ 2| ≤
      t ^ 2 * X s ^ 2 + (1 + t⁻¹ ^ 2) * (X s - X_S S s) ^ 2 := fun s ↦ by
    set a := X s
    set d := X s - X_S S s
    have hxs : X_S S s = a - d := by dsimp [a, d]; ring
    rw [hxs, show a ^ 2 - (a - d) ^ 2 = 2 * a * d - d ^ 2 by ring]
    have h1 : |2 * a * d - d ^ 2| ≤ 2 * |a| * |d| + d ^ 2 := by
      calc |2 * a * d - d ^ 2| ≤ |2 * a * d| + |d ^ 2| := abs_sub _ _
        _ = 2 * |a| * |d| + d ^ 2 := by
            rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg d)]
    have h2 : 2 * |a| * |d| ≤ t ^ 2 * a ^ 2 + t⁻¹ ^ 2 * d ^ 2 := by
      have hsq : 0 ≤ (t * |a| - t⁻¹ * |d|) ^ 2 := sq_nonneg _
      have hti : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
      calc 2 * |a| * |d| = 2 * (t * t⁻¹) * |a| * |d| := by rw [hti, mul_one]
        _ = 2 * (t * |a|) * (t⁻¹ * |d|) := by ring
        _ ≤ (t * |a|) ^ 2 + (t⁻¹ * |d|) ^ 2 := by nlinarith
        _ = t ^ 2 * a ^ 2 + t⁻¹ ^ 2 * d ^ 2 := by rw [mul_pow, mul_pow, sq_abs, sq_abs]
    linarith
  have hS_dist := hS₀ S hS
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun s ↦ sq_nonneg _)] at hS_dist
  rw [Real.dist_eq, abs_sub_comm]
  change |∫ s, X s ^ 2 ∂P - ∫ s, X_S S s ^ 2 ∂P| < ε
  rw [← integral_sub hX_int (hXS_int S)]
  calc |∫ s, (X s ^ 2 - X_S S s ^ 2) ∂P|
      ≤ ∫ s, |X s ^ 2 - X_S S s ^ 2| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ s, (t ^ 2 * X s ^ 2 + (1 + t⁻¹ ^ 2) * (X s - X_S S s) ^ 2) ∂P :=
        integral_mono habs_int hbound_int hpt
    _ = t ^ 2 * ∫ s, X s ^ 2 ∂P + (1 + t⁻¹ ^ 2) * ∫ s, (X s - X_S S s) ^ 2 ∂P := by
        rw [integral_add (hX_int.const_mul _) (hdiff_int.const_mul _),
          integral_const_mul, integral_const_mul]
    _ < t ^ 2 * C + (1 + t⁻¹ ^ 2) * ((ε / 2) / (1 + t⁻¹ ^ 2)) := by
        have h1 : t ^ 2 * ∫ s, X s ^ 2 ∂P < t ^ 2 * C :=
          mul_lt_mul_of_pos_left (by dsimp only [C]; linarith) (sq_pos_of_pos ht)
        have h2 : (1 + t⁻¹ ^ 2) * ∫ s, (X s - X_S S s) ^ 2 ∂P <
            (1 + t⁻¹ ^ 2) * ((ε / 2) / (1 + t⁻¹ ^ 2)) :=
          mul_lt_mul_of_pos_left hS_dist (by positivity)
        linarith
    _ = ε := by rw [ht_sq, mul_div_cancel₀ _ (by positivity)]; ring

private lemma swrf_spectral_modal_hasSum (κ : ℝ) {R_h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hPSD_int : Integrable (swrfPSD (fun τ ↦ (R_h τ : ℂ)))) :
    HasSum (fun k : Polynomial.ValidZernikeIndex ↦ κ ^ 2 * ∫ f : EuclideanSpace ℝ (Fin 2),
        (swrfPSD (fun τ ↦ (R_h τ : ℂ)) f).re * ‖zernikeNormalizedBasisFT k.1.1 k.1.2 1 f‖ ^ 2)
      (κ ^ 2 * ∫ f : EuclideanSpace ℝ (Fin 2), (swrfPSD (fun τ ↦ (R_h τ : ℂ)) f).re) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let g : E2 → ℝ := fun f ↦ (swrfPSD (fun τ ↦ (R_h τ : ℂ)) f).re
  let w : Polynomial.ValidZernikeIndex → E2 → ℝ :=
    fun k f ↦ ‖zernikeNormalizedBasisFT k.1.1 k.1.2 1 f‖ ^ 2
  have hg_int : Integrable g := Complex.reCLM.integrable_comp hPSD_int
  have hw_tsum : ∀ f : E2, ∑' k : Polynomial.ValidZernikeIndex, w k f = 1 := fun f ↦ by
    simpa only [w, zernikeNormalizedBasisFT_one, zernikeBasisFT_apply, inv_one, one_smul] using
      Polynomial.tsum_normSq_fourier_zernikeDisk_eq_one f
  have hw_sum : ∀ f : E2, Summable (fun k : Polynomial.ValidZernikeIndex ↦ w k f) :=
    fun f ↦ by_contra fun hns ↦ by linarith [hw_tsum f, tsum_eq_zero_of_not_summable hns]
  have hw_hasSum : ∀ f : E2, HasSum (fun k : Polynomial.ValidZernikeIndex ↦ w k f) 1 :=
    fun f ↦ by simpa only [hw_tsum f] using (hw_sum f).hasSum
  have hw_le_one : ∀ (S : Finset Polynomial.ValidZernikeIndex) (f : E2),
      ∑ k ∈ S, w k f ≤ 1 := fun S f ↦
    ((hw_sum f).sum_le_tsum S fun _ _ ↦ sq_nonneg _).trans_eq (hw_tsum f)
  have hw_cont : ∀ k : Polynomial.ValidZernikeIndex, Continuous (w k) := fun k ↦ by
    dsimp only [w]
    simp_rw [zernikeNormalizedBasisFT_one]
    exact ((continuous_const.mul (continuous_zernikeBasisFT_unit k.1.1 k.1.2)).norm).pow 2
  have hgw_int : ∀ k : Polynomial.ValidZernikeIndex, Integrable (fun f ↦ g f * w k f) :=
    fun k ↦ by
    refine hg_int.abs.mono' (hg_int.aestronglyMeasurable.mul (hw_cont k).aestronglyMeasurable)
      (ae_of_all _ fun f ↦ ?_)
    have hwk_le : w k f ≤ 1 :=
      ((hw_sum f).le_tsum k fun _ _ ↦ sq_nonneg _).trans_eq (hw_tsum f)
    have hwk_nn : 0 ≤ w k f := sq_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hwk_nn]
    exact mul_le_of_le_one_right (abs_nonneg (g f)) hwk_le
  have htend_g : Tendsto (fun S : Finset Polynomial.ValidZernikeIndex ↦
      ∫ f : E2, g f * ∑ k ∈ S, w k f) atTop (𝓝 (∫ f : E2, g f)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun f ↦ |g f|)
      (Eventually.of_forall fun S ↦ hg_int.aestronglyMeasurable.mul
        (continuous_finsetSum S fun k _ ↦ hw_cont k).aestronglyMeasurable)
      (Eventually.of_forall fun S ↦ ae_of_all _ fun f ↦ ?_) hg_int.abs
      (ae_of_all _ fun f ↦ ?_)
    · have hS_nn : 0 ≤ ∑ k ∈ S, w k f := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hS_nn]
      exact mul_le_of_le_one_right (abs_nonneg (g f)) (hw_le_one S f)
    · simpa only [SummationFilter.unconditional_filter, mul_one] using
        (hw_hasSum f).const_mul (g f)
  have hsum_eq : ∀ S : Finset Polynomial.ValidZernikeIndex,
      ∫ f : E2, g f * ∑ k ∈ S, w k f = ∑ k ∈ S, ∫ f : E2, g f * w k f := fun S ↦ by
    simp_rw [Finset.mul_sum]
    exact integral_finsetSum S fun k _ ↦ hgw_int k
  have hhas0 : HasSum (fun k : Polynomial.ValidZernikeIndex ↦ ∫ f : E2, g f * w k f)
      (∫ f : E2, g f) := by
    rw [HasSum, SummationFilter.unconditional_filter]
    simpa only [hsum_eq] using htend_g
  exact hhas0.mul_left (κ ^ 2)

/-- **Repaired Spectral Consistency Theorem (Karhunen--Loève / Zernike Projection Consistency)**:
for any jointly measurable stationary second-order random field $h$ on $B(0, 1)$ with continuous
integrable covariance $R_h$ and integrable `swrfPSD`, and any test profile $\psi$ continuous on
$\overline{B(0, 1)}$:
1. For every finite Zernike index set $S$, the mean-square disk pairing of $\Phi_{\mathrm{pert}} =
   \kappa h$ against $P_S \psi$ equals $\kappa^2 \int_{\mathbb{R}^2} \mathrm{Re}(\mathrm{PSD}
   (\mathbf{f}))\,|\widehat{P_S\psi}_{\mathbb{D}}(\mathbf{f})|^2\,d\mathbf{f}$.
2. This spectral quadratic form converges along `Finset` truncations $S \to \infty$ (and along
   every sequential enumeration $e : \mathbb{N} \simeq \mathrm{ValidZernikeIndex}$) to
   $\kappa^2 \int_{\mathbb{R}^2} \mathrm{Re}(\mathrm{PSD}(\mathbf{f}))
   \,|\widehat{\psi}_{\mathbb{D}}(\mathbf{f})|^2\,d\mathbf{f}$.
3. The modal variances $\mathbb{E}[C_k^2]$ match the normalized spectral weights and are
   unconditionally summable to the total Parseval energy $\kappa^2 \int_{\mathbb{R}^2}
   \mathrm{Re}(\mathrm{PSD}(\mathbf{f}))\,d\mathbf{f}$. -/
theorem swrf_spectral_consistency_repaired {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (κ : ℝ)
    {h : Ω → EuclideanSpace ℝ (Fin 2) → ℝ} (hh_meas : Measurable (Function.uncurry h))
    {R_h : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_cont : Continuous R_h) (hR_int : Integrable R_h)
    (hPSD_int : Integrable (swrfPSD (fun τ ↦ (R_h τ : ℂ))))
    (hcov_int : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Integrable (fun s ↦ h s x * h s y) P)
    (hcov : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ∫ s, h s x * h s y ∂P = R_h (x - y))
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContinuousOn ψ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    (∀ S : Finset Polynomial.ValidZernikeIndex,
      ∫ s, (∫ x, swrfPhaseFromField κ (h s) x * swrfZernikeProj S ψ x
          ∂Polynomial.zernikeDiskMeasure) ^ 2 ∂P =
        κ ^ 2 * ∫ f : EuclideanSpace ℝ (Fin 2),
          (swrfPSD (fun τ ↦ (R_h τ : ℂ)) f).re * ‖swrfDiskFT (swrfZernikeProj S ψ) f‖ ^ 2) ∧
    Tendsto (fun S : Finset Polynomial.ValidZernikeIndex ↦
        κ ^ 2 * ∫ f : EuclideanSpace ℝ (Fin 2),
          (swrfPSD (fun τ ↦ (R_h τ : ℂ)) f).re * ‖swrfDiskFT (swrfZernikeProj S ψ) f‖ ^ 2)
      atTop
      (𝓝 (κ ^ 2 * ∫ f : EuclideanSpace ℝ (Fin 2),
        (swrfPSD (fun τ ↦ (R_h τ : ℂ)) f).re * ‖swrfDiskFT ψ f‖ ^ 2)) ∧
    (∀ e : ℕ ≃ Polynomial.ValidZernikeIndex,
      Tendsto (fun N : ℕ ↦
          κ ^ 2 * ∫ f : EuclideanSpace ℝ (Fin 2),
            (swrfPSD (fun τ ↦ (R_h τ : ℂ)) f).re *
              ‖swrfDiskFT (swrfZernikeProj ((Finset.range N).map e.toEmbedding) ψ) f‖ ^ 2)
        atTop
        (𝓝 (κ ^ 2 * ∫ f : EuclideanSpace ℝ (Fin 2),
          (swrfPSD (fun τ ↦ (R_h τ : ℂ)) f).re * ‖swrfDiskFT ψ f‖ ^ 2))) ∧
    (∀ k : Polynomial.ValidZernikeIndex,
      ∫ s, (swrfModalCoeff (swrfPhaseFromField κ (h s)) k) ^ 2 ∂P =
        κ ^ 2 * ∫ f : EuclideanSpace ℝ (Fin 2),
          (swrfPSD (fun τ ↦ (R_h τ : ℂ)) f).re *
            ‖zernikeNormalizedBasisFT k.1.1 k.1.2 1 f‖ ^ 2) ∧
    HasSum (fun k : Polynomial.ValidZernikeIndex ↦
        ∫ s, (swrfModalCoeff (swrfPhaseFromField κ (h s)) k) ^ 2 ∂P)
      (κ ^ 2 * ∫ f : EuclideanSpace ℝ (Fin 2), (swrfPSD (fun τ ↦ (R_h τ : ℂ)) f).re) := by
  have hproj_cont : ∀ S : Finset Polynomial.ValidZernikeIndex, Continuous (swrfZernikeProj S ψ) :=
    fun S ↦ continuous_finsetSum _ fun k _ ↦
      continuous_const.mul (Polynomial.continuous_zernikeDisk k.1.1 k.1.2)
  have hS_eq : ∀ S : Finset Polynomial.ValidZernikeIndex,
      ∫ s, (∫ x, swrfPhaseFromField κ (h s) x * swrfZernikeProj S ψ x
          ∂Polynomial.zernikeDiskMeasure) ^ 2 ∂P =
        κ ^ 2 * ∫ f : EuclideanSpace ℝ (Fin 2), (swrfPSD (fun τ ↦ (R_h τ : ℂ)) f).re *
          ‖swrfDiskFT (swrfZernikeProj S ψ) f‖ ^ 2 := fun S ↦
    (swrf_quad_form_disk_eq P κ hh_meas hR_cont hR_int hPSD_int hcov_int hcov
      (hproj_cont S).continuousOn).2
  have htend_fin := swrf_spectral_quadratic_tendsto_finset P κ hh_meas hR_cont hR_int hPSD_int
    hcov_int hcov hψ
  have htend_enum : ∀ e : ℕ ≃ Polynomial.ValidZernikeIndex,
      Tendsto (fun N : ℕ ↦
          κ ^ 2 * ∫ f : EuclideanSpace ℝ (Fin 2), (swrfPSD (fun τ ↦ (R_h τ : ℂ)) f).re *
            ‖swrfDiskFT (swrfZernikeProj ((Finset.range N).map e.toEmbedding) ψ) f‖ ^ 2)
        atTop
        (𝓝 (κ ^ 2 * ∫ f : EuclideanSpace ℝ (Fin 2),
          (swrfPSD (fun τ ↦ (R_h τ : ℂ)) f).re * ‖swrfDiskFT ψ f‖ ^ 2)) := by
    intro e
    refine htend_fin.comp (Filter.tendsto_atTop_atTop.mpr fun S₀ ↦ ?_)
    refine ⟨S₀.sup (fun k ↦ e.symm k + 1), fun N hN k hk ↦ ?_⟩
    refine Finset.mem_map.mpr ⟨e.symm k, Finset.mem_range.mpr ?_, e.apply_symm_apply k⟩
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (e.symm k))
      ((Finset.le_sup (f := fun j ↦ e.symm j + 1) hk).trans hN)
  have hmodal_k : ∀ k : Polynomial.ValidZernikeIndex,
      ∫ s, (swrfModalCoeff (swrfPhaseFromField κ (h s)) k) ^ 2 ∂P =
        κ ^ 2 * ∫ f : EuclideanSpace ℝ (Fin 2), (swrfPSD (fun τ ↦ (R_h τ : ℂ)) f).re *
          ‖zernikeNormalizedBasisFT k.1.1 k.1.2 1 f‖ ^ 2 := fun k ↦ by
    simpa only [swrfPhaseFromField_def] using
      swrf_normalized_zernike_spectral_weight_formula P κ k hh_meas hR_cont hR_int hPSD_int
        hcov_int hcov
  have hhas_sum : HasSum (fun k : Polynomial.ValidZernikeIndex ↦
        ∫ s, (swrfModalCoeff (swrfPhaseFromField κ (h s)) k) ^ 2 ∂P)
      (κ ^ 2 * ∫ f : EuclideanSpace ℝ (Fin 2), (swrfPSD (fun τ ↦ (R_h τ : ℂ)) f).re) := by
    simpa only [← hmodal_k] using swrf_spectral_modal_hasSum κ hPSD_int
  exact ⟨hS_eq, htend_fin, htend_enum, hmodal_k, hhas_sum⟩

end RepairedSpectralConsistency

/-! ### Section 2: Truncation Error, Parseval Total Variance & Convergence Criterion -/

section TruncationAndConvergence

/-- Mean-square truncation tail $\varepsilon_N^2 = \sum_{j = N}^{\infty} \omega_j$ (0-indexed tail
corresponding to $\sum_{j=N+1}^\infty \omega_j$ in 1-indexed notation). -/
def swrfTruncationErrorSq (ω : ℕ → ℝ) (N : ℕ) : ℝ := ∑' j : ℕ, if N ≤ j then ω j else 0
theorem swrfTruncationErrorSq_def (ω : ℕ → ℝ) :
    swrfTruncationErrorSq ω = fun N ↦ ∑' j : ℕ, if N ≤ j then ω j else 0 := by rfl
@[simp, grind =] theorem swrfTruncationErrorSq_apply (ω : ℕ → ℝ) (N : ℕ) :
    swrfTruncationErrorSq ω N = ∑' j : ℕ, if N ≤ j then ω j else 0 := by rfl

/-- Exact decomposition of a summable weight series into its first $N$ terms plus
`swrfTruncationErrorSq ω N`. -/
theorem swrfTruncationErrorSq_eq_tsum_sub {ω : ℕ → ℝ} (hω : Summable ω) (N : ℕ) :
    swrfTruncationErrorSq ω N = (∑' j : ℕ, ω j) - ∑ j ∈ Finset.range N, ω j := by
  have hfin : HasSum (fun j : ℕ ↦ if j < N then ω j else 0) (∑ j ∈ Finset.range N, ω j) := by
    have hs : HasSum (fun j : ℕ ↦ if j < N then ω j else 0)
        (∑ j ∈ Finset.range N, if j < N then ω j else 0) :=
      hasSum_sum_of_ne_finset_zero fun j hj ↦ by simp [Finset.mem_range.not.mp hj]
    have hsum_eq : (∑ j ∈ Finset.range N, if j < N then ω j else 0) = ∑ j ∈ Finset.range N, ω j :=
      Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj]
    rwa [hsum_eq] at hs
  have hs_ω : HasSum ω (∑' j : ℕ, ω j) := hω.hasSum
  have hsub : HasSum (fun j : ℕ ↦ if N ≤ j then ω j else 0)
      ((∑' j : ℕ, ω j) - ∑ j ∈ Finset.range N, ω j) := by
    refine (hs_ω.sub hfin).congr_fun fun j ↦ ?_
    by_cases hlt : j < N <;> simp [hlt, not_le.mpr, not_lt.mp]
  rw [swrfTruncationErrorSq_apply, hsub.tsum_eq]

/-- Vanishing of the mean-square truncation tail `swrfTruncationErrorSq ω N → 0` as $N \to \infty$
for any summable sequence `ω`. -/
theorem tendsto_swrfTruncationErrorSq_zero {ω : ℕ → ℝ} (hω : Summable ω) :
    Tendsto (swrfTruncationErrorSq ω) atTop (𝓝 0) := by
  have hs_ω : HasSum ω (∑' j : ℕ, ω j) := hω.hasSum
  rw [funext (swrfTruncationErrorSq_eq_tsum_sub hω)]
  simpa only [sub_self] using (tendsto_const_nhds (x := ∑' j : ℕ, ω j)).sub hs_ω.tendsto_sum_nat

/-- **Truncation $L^2$ Mean-Square Theorem**: for summable nonnegative weights $\omega_j \ge 0$,
distinct valid Zernike indices `idx`, and pairwise uncorrelated unit-variance random variables
$\xi_j \in L^2(P)$, the truncated tail over $j \in [N, K)$ has pupil-averaged ensemble mean square
and pathwise Parseval energy equal to $\sum_{j=N}^{K-1} \omega_j$ (and $\sum_{j=N}^{K-1} C_j^2$),
converging to `swrfTruncationErrorSq ω N` as $K \to \infty$. -/
theorem swrf_truncation_l2_mean_square {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ω : ℕ → ℝ} (hω_nn : ∀ j, 0 ≤ ω j) (hω_sum : Summable ω)
    {idx : ℕ → Polynomial.ValidZernikeIndex} (hidx : Function.Injective idx)
    {ξ : ℕ → Ω → ℝ} (hξ_mem : ∀ j, MemLp (ξ j) 2 P) (hξ_sq : ∀ j, ∫ s, (ξ j s) ^ 2 ∂P = 1)
    (hξ_orth : ∀ j k, j ≠ k → ∫ s, ξ j s * ξ k s ∂P = 0) (N : ℕ) :
    (∀ K : ℕ, ∫ x, (∫ s, (∑ j ∈ Finset.Ico N K, swrfModalCoeffGen (ω j) (ξ j s) *
        Polynomial.zernikeDisk (idx j).1.1 (idx j).1.2 x) ^ 2 ∂P)
        ∂Polynomial.zernikeDiskMeasure = ∑ j ∈ Finset.Ico N K, ω j) ∧
    (∀ K : ℕ, ∀ s : Ω, ∫ x, (∑ j ∈ Finset.Ico N K, swrfModalCoeffGen (ω j) (ξ j s) *
        Polynomial.zernikeDisk (idx j).1.1 (idx j).1.2 x) ^ 2 ∂Polynomial.zernikeDiskMeasure =
        ∑ j ∈ Finset.Ico N K, (swrfModalCoeffGen (ω j) (ξ j s)) ^ 2) ∧
    Tendsto (fun K ↦ ∫ x, (∫ s, (∑ j ∈ Finset.Ico N K, swrfModalCoeffGen (ω j) (ξ j s) *
        Polynomial.zernikeDisk (idx j).1.1 (idx j).1.2 x) ^ 2 ∂P) ∂Polynomial.zernikeDiskMeasure)
      atTop (𝓝 (swrfTruncationErrorSq ω N)) := by
  have hmean_sq : ∀ K : ℕ, ∫ x, (∫ s, (∑ j ∈ Finset.Ico N K, swrfModalCoeffGen (ω j) (ξ j s) *
      Polynomial.zernikeDisk (idx j).1.1 (idx j).1.2 x) ^ 2 ∂P) ∂Polynomial.zernikeDiskMeasure =
      ∑ j ∈ Finset.Ico N K, ω j := fun K ↦ by
    have hpt : ∀ x, ∫ s, (∑ j ∈ Finset.Ico N K, swrfModalCoeffGen (ω j) (ξ j s) *
        Polynomial.zernikeDisk (idx j).1.1 (idx j).1.2 x) ^ 2 ∂P =
        ∑ j ∈ Finset.Ico N K, ω j * (Polynomial.zernikeDisk (idx j).1.1 (idx j).1.2 x) ^ 2 :=
      fun x ↦ by
        let a : ℕ → ℝ := fun j ↦
          Real.sqrt (ω j) * Polynomial.zernikeDisk (idx j).1.1 (idx j).1.2 x
        have hrew : (fun s ↦ (∑ j ∈ Finset.Ico N K, swrfModalCoeffGen (ω j) (ξ j s) *
            Polynomial.zernikeDisk (idx j).1.1 (idx j).1.2 x) ^ 2) =
            fun s ↦ (∑ j ∈ Finset.Ico N K, a j * ξ j s) ^ 2 := by
          ext s; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
            dsimp only [a]; rw [swrfModalCoeffGen_apply]; ring
        rw [hrew, integral_sq_finset_sum_uncorrelated (Finset.Ico N K)
          (fun j _ ↦ hξ_mem j) (fun j _ ↦ hξ_sq j) (fun j _ k _ hjk ↦ hξ_orth j k hjk)]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [a]; rw [mul_pow, Real.sq_sqrt (hω_nn j)]
    simp_rw [hpt]; rw [integral_finsetSum _ fun j _ ↦ by
      simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
        (Polynomial.memLp_zernikeDisk ℝ (idx j).1.1 (idx j).1.2).integrable_sq.const_mul (ω j)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_const_mul, integral_zernikeDisk_sq_measure (idx j), mul_one]
  refine ⟨hmean_sq, fun K s ↦ integral_sq_finset_sum_zernike (Finset.Ico N K) hidx
    (fun j ↦ swrfModalCoeffGen (ω j) (ξ j s)), ?_⟩
  have hs_ω : HasSum ω (∑' j : ℕ, ω j) := hω_sum.hasSum
  simp_rw [hmean_sq]; rw [swrfTruncationErrorSq_eq_tsum_sub hω_sum N]
  refine (hs_ω.tendsto_sum_nat.sub tendsto_const_nhds).congr' ?_
  filter_upwards [eventually_ge_atTop N] with K hNK; exact (Finset.sum_Ico_eq_sub ω hNK).symm

/-- **Total Spectral Variance Parseval Identity** (Appendix A): for any nonnegative integrable
power spectral density `psd` on $\mathbb{R}^2$ and coupling constant $\kappa$, the unit-disk
normalized Zernike spectral weights $\omega_k = \kappa^2 \int_{\mathbb{R}^2}
\mathrm{PSD}(\mathbf{f})\,|\pi^{-1}\mathcal{F}\{Z_k\}(\mathbf{f})|^2\,d\mathbf{f}$ are summable over
all valid Zernike indices and sum to $\kappa^2 \int_{\mathbb{R}^2} \mathrm{PSD}(\mathbf{f})
\,d\mathbf{f}$. -/
theorem swrf_total_variance_parseval (κ : ℝ) {psd : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hpsd_nn : ∀ f, 0 ≤ psd f) (hpsd_int : Integrable psd) :
    Summable (fun k : Polynomial.ValidZernikeIndex ↦
        κ ^ 2 * ∫ f : EuclideanSpace ℝ (Fin 2),
          psd f * ‖(Real.pi : ℂ)⁻¹ * zernikeBasisFT k.1.1 k.1.2 1 f‖ ^ 2) ∧
      ∑' k : Polynomial.ValidZernikeIndex,
        κ ^ 2 * ∫ f : EuclideanSpace ℝ (Fin 2),
          psd f * ‖(Real.pi : ℂ)⁻¹ * zernikeBasisFT k.1.1 k.1.2 1 f‖ ^ 2 =
        κ ^ 2 * ∫ f : EuclideanSpace ℝ (Fin 2), psd f := by
  let w : Polynomial.ValidZernikeIndex → EuclideanSpace ℝ (Fin 2) → ℝ := fun k f ↦
    ‖(Real.pi : ℂ)⁻¹ * zernikeBasisFT k.1.1 k.1.2 1 f‖ ^ 2
  have hw_tsum : ∀ f, ∑' k : Polynomial.ValidZernikeIndex, w k f = 1 := fun f ↦ by
    simpa only [w, zernikeBasisFT_apply, inv_one, one_smul] using
      Polynomial.tsum_normSq_fourier_zernikeDisk_eq_one f
  have hw_sum : ∀ f, Summable (fun k ↦ w k f) := fun f ↦ by_contra fun hns ↦ by
    linarith [hw_tsum f, tsum_eq_zero_of_not_summable hns]
  have hw_le_one : ∀ k f, w k f ≤ 1 := fun k f ↦
    ((hw_sum f).le_tsum k fun j _ ↦ sq_nonneg _).trans_eq (hw_tsum f)
  have hw_cont : ∀ k, Continuous (w k) := fun k ↦
    ((continuous_const.mul (continuous_zernikeBasisFT_unit k.1.1 k.1.2)).norm).pow 2
  have hint_k : ∀ k : Polynomial.ValidZernikeIndex, Integrable (fun f ↦ psd f * w k f) := fun k ↦ by
    refine hpsd_int.mono' (hpsd_int.aestronglyMeasurable.mul (hw_cont k).aestronglyMeasurable)
      (ae_of_all _ fun f ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hpsd_nn f) (sq_nonneg _))]
    exact mul_le_of_le_one_right (hpsd_nn f) (hw_le_one k f)
  have htonelli : ∑' k : Polynomial.ValidZernikeIndex,
      ENNReal.ofReal (∫ f, psd f * w k f) = ENNReal.ofReal (∫ f, psd f) := by
    simp_rw [fun k ↦ ofReal_integral_eq_lintegral_ofReal (hint_k k)
      (ae_of_all _ fun f ↦ mul_nonneg (hpsd_nn f) (sq_nonneg _))]
    have hae_k : ∀ k : Polynomial.ValidZernikeIndex,
        AEMeasurable (fun f ↦ ENNReal.ofReal (psd f * w k f)) volume := fun k ↦
      (hpsd_int.aestronglyMeasurable.mul
        (hw_cont k).aestronglyMeasurable).aemeasurable.ennreal_ofReal
    rw [← lintegral_tsum hae_k]
    have hpt : ∀ f, ∑' k : Polynomial.ValidZernikeIndex, ENNReal.ofReal (psd f * w k f) =
        ENNReal.ofReal (psd f) := fun f ↦ by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (hpsd_nn f) (sq_nonneg _))
        ((hw_sum f).mul_left (psd f)), tsum_mul_left, hw_tsum f, mul_one]
    simp_rw [hpt]
    exact (ofReal_integral_eq_lintegral_ofReal hpsd_int (ae_of_all _ hpsd_nn)).symm
  have hne_top : ∑' k : Polynomial.ValidZernikeIndex,
      ENNReal.ofReal (∫ f, psd f * w k f) ≠ ⊤ := by rw [htonelli]; exact ENNReal.ofReal_ne_top
  have htoReal : ∀ k : Polynomial.ValidZernikeIndex,
      (ENNReal.ofReal (∫ f, psd f * w k f)).toReal = ∫ f, psd f * w k f := fun k ↦
    ENNReal.toReal_ofReal (integral_nonneg fun f ↦ mul_nonneg (hpsd_nn f) (sq_nonneg _))
  have hsum0 : Summable (fun k : Polynomial.ValidZernikeIndex ↦ ∫ f, psd f * w k f) :=
    (ENNReal.summable_toReal hne_top).congr htoReal
  have h1 := congrArg ENNReal.toReal htonelli
  rw [ENNReal.toReal_ofReal (integral_nonneg hpsd_nn),
    ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)] at h1
  have htsum0 : ∑' k : Polynomial.ValidZernikeIndex, ∫ f, psd f * w k f = ∫ f, psd f := by
    simpa only [htoReal] using h1
  exact ⟨hsum0.mul_left (κ ^ 2), by rw [tsum_mul_left, htsum0]⟩

/-- **SWRF Truncation Convergence Criterion** (Appendix A): for a summable modal weight sequence
`ω` with positive total variance $\sum_{j=0}^\infty \omega_j > 0$, the relative captured variance
meets threshold $1 - \epsilon^2$ if and only if $\varepsilon_N^2 \le \epsilon^2 \sum_j \omega_j$. -/
theorem swrf_convergence_criterion_iff {ω : ℕ → ℝ} (hω_sum : Summable ω)
    (hω_tot : 0 < ∑' j : ℕ, ω j) (N : ℕ) (ε : ℝ) :
    (∑ j ∈ Finset.range N, ω j) / (∑' j : ℕ, ω j) ≥ 1 - ε ^ 2 ↔
      swrfTruncationErrorSq ω N ≤ ε ^ 2 * ∑' j : ℕ, ω j := by
  rw [ge_iff_le, le_div_iff₀ hω_tot, swrfTruncationErrorSq_eq_tsum_sub hω_sum N]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Existence of a finite truncation order $N_0$ achieving any positive relative accuracy
$\epsilon > 0$ under `swrf_convergence_criterion_iff`. -/
theorem exists_swrf_convergence_order {ω : ℕ → ℝ} (hω_sum : Summable ω)
    (hω_tot : 0 < ∑' j : ℕ, ω j) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (∑ j ∈ Finset.range N, ω j) / (∑' j : ℕ, ω j) ≥ 1 - ε ^ 2 := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((tendsto_swrfTruncationErrorSq_zero
    hω_sum).eventually (Iio_mem_nhds (mul_pos (sq_pos_of_pos hε) hω_tot)))
  exact ⟨N₀, fun N hN ↦ (swrf_convergence_criterion_iff hω_sum hω_tot N ε).mpr (hN₀ N hN).le⟩

end TruncationAndConvergence

/-! ### Section 3: Wavefront Gradient, Trajectory Correspondence & Validity Conditions -/

section GeometricOpticsTrajectory

/-- Paraxial transverse wave-vector deflection
$\Delta\mathbf{k}(\mathbf{x}) = (k_0 / \kappa)\,\nabla\Phi_{\mathrm{pert}}(\mathbf{x})$. -/
def swrfWaveDeflection (k₀ κ : ℝ) (Φ_pert : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := (k₀ / κ) • gradient Φ_pert x
theorem swrfWaveDeflection_def (k₀ κ : ℝ) (Φ_pert : EuclideanSpace ℝ (Fin 2) → ℝ) :
    swrfWaveDeflection k₀ κ Φ_pert = fun x ↦ (k₀ / κ) • gradient Φ_pert x := by rfl
@[simp, grind =] theorem swrfWaveDeflection_apply (k₀ κ : ℝ)
    (Φ_pert : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    swrfWaveDeflection k₀ κ Φ_pert x = (k₀ / κ) • gradient Φ_pert x := by rfl

/-- Three-dimensional perturbed geometric-optics wave vector
$\mathbf{k}(\mathbf{x}) = k_0 \hat{\mathbf{z}} + \frac{k_0}{\kappa}\nabla\Phi_{\mathrm{pert}}
(\mathbf{x})$ in `EuclideanSpace ℝ (Fin 3)`. -/
def swrfWaveVector (k₀ κ : ℝ) (Φ_pert : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(swrfWaveDeflection k₀ κ Φ_pert x) 0, (swrfWaveDeflection k₀ κ Φ_pert x) 1, k₀]
theorem swrfWaveVector_def (k₀ κ : ℝ) (Φ_pert : EuclideanSpace ℝ (Fin 2) → ℝ) :
    swrfWaveVector k₀ κ Φ_pert = fun x ↦
      !₂[(swrfWaveDeflection k₀ κ Φ_pert x) 0, (swrfWaveDeflection k₀ κ Φ_pert x) 1, k₀] := by rfl
@[simp, grind =] theorem swrfWaveVector_apply (k₀ κ : ℝ) (Φ_pert : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : swrfWaveVector k₀ κ Φ_pert x =
      !₂[(swrfWaveDeflection k₀ κ Φ_pert x) 0, (swrfWaveDeflection k₀ κ Φ_pert x) 1, k₀] := by rfl

/-- **Wavefront-Trajectory Decomposition**: $\mathbf{k}(\mathbf{x}) = k_0\hat{\mathbf{z}} +
(\Delta k_x(\mathbf{x}), \Delta k_y(\mathbf{x}), 0)$. -/
theorem swrfWaveVector_decomp (k₀ κ : ℝ) (Φ_pert : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : swrfWaveVector k₀ κ Φ_pert x =
      k₀ • (!₂[(0 : ℝ), 0, 1] : EuclideanSpace ℝ (Fin 3)) +
        !₂[(swrfWaveDeflection k₀ κ Φ_pert x) 0, (swrfWaveDeflection k₀ κ Φ_pert x) 1, 0] := by
  ext i; fin_cases i <;> simp [swrfWaveVector_apply]

/-- **Phase-Field Deflection Correspondence**: for $\kappa \neq 0$ and differentiable field $h$,
`swrfWaveDeflection k₀ κ (swrfPhaseFromField κ h) x = k₀ • gradient h x`. -/
theorem swrfWaveDeflection_phaseFromField {k₀ κ : ℝ} (hκ : κ ≠ 0)
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hh : DifferentiableAt ℝ h x) :
    swrfWaveDeflection k₀ κ (swrfPhaseFromField κ h) x = k₀ • gradient h x := by
  have hphase : swrfPhaseFromField κ h = κ • h := by
    ext y; simp only [swrfPhaseFromField_apply, Pi.smul_apply, smul_eq_mul]
  have hgrad : gradient (swrfPhaseFromField κ h) x = κ • gradient h x := by
    rw [hphase, gradient, fderiv_const_smul hh, map_smul]; rfl
  rw [swrfWaveDeflection_apply, hgrad, smul_smul, div_mul_cancel₀ k₀ hκ]

/-- **Small Perturbation Limit** (Appendix A): when $\kappa \neq 0$,
1. Under $\|\nabla\Phi_{\mathrm{pert}}(\mathbf{x})\| \le \delta|\kappa|$,
   $\|\Delta\mathbf{k}(\mathbf{x})\| \le \delta |k_0|$.
2. Under $\|\nabla\Phi_{\mathrm{pert}}(\mathbf{x})\| \le \delta |k_0| |\kappa|$,
   $\|\Delta\mathbf{k}(\mathbf{x})\| \le \delta |k_0|^2$. -/
theorem norm_swrfWaveDeflection_le {k₀ κ δ : ℝ} (hκ : κ ≠ 0)
    {Φ_pert : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    (‖gradient Φ_pert x‖ ≤ δ * |κ| → ‖swrfWaveDeflection k₀ κ Φ_pert x‖ ≤ δ * |k₀|) ∧
      (‖gradient Φ_pert x‖ ≤ δ * (|k₀| * |κ|) →
        ‖swrfWaveDeflection k₀ κ Φ_pert x‖ ≤ δ * |k₀| ^ 2) := by
  have hκp : 0 < |κ| := abs_pos.mpr hκ
  have hnorm : ‖swrfWaveDeflection k₀ κ Φ_pert x‖ = (|k₀| / |κ|) * ‖gradient Φ_pert x‖ := by
    rw [swrfWaveDeflection_apply, norm_smul, Real.norm_eq_abs, abs_div]
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩ <;> rw [hnorm]
  · exact (mul_le_mul_of_nonneg_left h1 (div_nonneg (abs_nonneg _) hκp.le)).trans_eq
      (by field_simp [hκp.ne'])
  · exact (mul_le_mul_of_nonneg_left h2 (div_nonneg (abs_nonneg _) hκp.le)).trans_eq
      (by field_simp [hκp.ne'])

end GeometricOpticsTrajectory

end Papers.arxiv_2506_16847
end
