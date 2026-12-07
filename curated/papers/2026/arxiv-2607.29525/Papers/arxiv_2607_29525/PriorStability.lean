module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Wolf, Jalal Fadili, Jin Guo, Roy Y.
   He, "Physics Matters in PnP: Recovery Guarantees with the MMSE and NN Denoisers",
   arXiv:2607.29525, https://arxiv.org/abs/2607.29525. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.MinkowskiEmpiricalRate
public import Papers.arxiv_2607_29525.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2607_29525.MMSEProperties
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Stability of the MMSE Denoiser with Respect to the Prior Measure

This module formalizes Section 2 (MMSE optimality and unbiasedness) and Section 4.2 (Theorem 4.4
and Corollary 4.6) of Wolf, Fadili, Guo, and He (arXiv:2607.29525):

1. **MMSE Unbiasedness and Optimality (`eq:difEDmueq`, `eq:mmse`, `eq:mmseoptbnd`)**:
   - `integral_mmseDenoiser_add_noise_eq`: `𝔼[D_μ(U + Υ)] = 𝔼[U]`.
   - `mmseRisk_le_of_measurable`: `R_μ(D_μ) ≤ R_μ(D)` for every measurable denoiser `D` with
     finite risk.
   - `mmseRisk_mmseDenoiser_le_trace` and `mmseRisk_mmseDenoiser_le_lambdaMax_mul_rank`:
     `R_μ(D_μ) ≤ tr(S_tilde) ≤ λ_max(S_tilde) * r`.
2. **Theorem 4.4 (`thm:lipDmmseW2`)**:
   - `thm_lipDmmseW2_claim1`: `‖𝔼[D_μ(U + Υ)] - 𝔼[D_ν(V + Υ)]‖ ≤ W_1(μ, ν)`.
   - `thm_lipDmmseW2_claim2`:
     `|R_μ(D_μ) - R_ν(D_ν)| ≤ 2 √(λ_max(S_tilde) r) (1 + M² / λ_min(S_tilde)) W_2(μ, ν)`.
   - `thm_lipDmmseW2_claim3`: for `p ∈ [1, 2]`,
     `W_p(μ̂_mmse, ν̂_mmse) ≤ 2 √(λ_max(S_tilde) r) + W_p(μ, ν)`.
3. **Corollary 4.6 (`cor:lipDmmseempiricalW2`)**:
   - `cor_lipDmmseempiricalW2_claim1`, `cor_lipDmmseempiricalW2_claim2`, and
     `cor_lipDmmseempiricalW2_claim3`: finite-sample empirical stability bounds in terms of the
     upper Minkowski dimension `measureMinkowskiDim μ` and `diam(X) * N ^ (-1 / s)`.
-/

public section

namespace Papers.arxiv_2607_29525

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace ENNReal NNReal

noncomputable section

/-! ### 1. Basic Noise Measure, MMSE Unbiasedness, and Optimality -/

section MMSEOptimality

/-- The degenerate Gaussian noise measure `N(0, Σ_Υ)` is a probability measure. -/
theorem isProbabilityMeasure_noiseMeasure {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S_tilde : Matrix (Fin r) (Fin r) ℝ) :
    IsProbabilityMeasure (noiseMeasure P S_tilde) := by
  rw [noiseMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (LinearMap.continuous_of_finiteDimensional _).measurable.aemeasurable).mpr inferInstance

/-- The MMSE risk `R(D) = 𝔼[‖D(X + Υ) - X‖²]` is always nonnegative. -/
theorem mmseRisk_nonneg {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S_tilde : Matrix (Fin r) (Fin r) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    0 ≤ mmseRisk P S_tilde μ D := by
  rw [mmseRisk_def]; exact integral_nonneg fun _ ↦ sq_nonneg _

private lemma toEuclideanLin_mul_apply {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin u = A.toEuclideanLin (B.toEuclideanLin u) := by
  have h := Matrix.toLin_mul
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin l) ℝ).toBasis A B
  simpa [Matrix.toEuclideanLin_eq_toLin_orthonormal] using LinearMap.congr_fun h u

private lemma norm_mmseDenoiser_le {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (z : EuclideanSpace ℝ (Fin n)) :
    ‖mmseDenoiser P S_tilde μ z‖ ≤ M := by
  obtain ⟨hXcomp, _, hXbound, hμX⟩ := (supportsInCompact_iff X M μ).mp hX
  have : IsProbabilityMeasure (posteriorMeasure P S_tilde μ z) :=
    isProbabilityMeasure_posteriorMeasure P hS hXcomp hμX z
  rw [mmseDenoiser_eq_integral_posteriorMeasure P hS hXcomp hμX z]
  have haeX : ∀ᵐ x ∂(posteriorMeasure P S_tilde μ z), x ∈ X := by
    rw [posteriorMeasure_def]
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (ae_iff.mpr (by simpa [Set.compl_def] using hμX))
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖)
      (posteriorMeasure P S_tilde μ z) :=
    Integrable.mono' (integrable_const M) continuous_norm.aestronglyMeasurable
      (haeX.mono fun x hx ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hXbound x hx)
  calc ‖∫ x, x ∂(posteriorMeasure P S_tilde μ z)‖
      ≤ ∫ x, ‖x‖ ∂(posteriorMeasure P S_tilde μ z) := norm_integral_le_integral_norm _
    _ ≤ ∫ _x, M ∂(posteriorMeasure P S_tilde μ z) :=
        integral_mono_ae hint (integrable_const M) (haeX.mono fun x hx ↦ hXbound x hx)
    _ = M := by simp

private lemma continuous_mmseDenoiser {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) :
    Continuous (mmseDenoiser P S_tilde μ) :=
  continuous_iff_continuousAt.mpr fun z ↦ (hasFDerivAt_mmseDenoiser (P := P) hS hX z).continuousAt

private lemma ae_mem_subspaceV {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hV : SupportedInV P μ) :
    ∀ᵐ x ∂μ, x ∈ subspaceV P :=
  (ae_iff.mpr Measure.measure_compl_support).mono fun _ hx ↦
    ((supportedInV_iff P μ).mp hV) (subset_convexHull ℝ μ.support hx)

private lemma ae_mem_compact {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hX : SupportsInCompact X M μ) :
    ∀ᵐ x ∂μ, x ∈ X :=
  ae_iff.mpr (by simpa [Set.compl_def] using ((supportsInCompact_iff X M μ).mp hX).2.2.2)

private lemma gaussianPDFReal_sub_eq_const_mul_gaussianKernel {n r : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_tilde : Matrix (Fin r) (Fin r) ℝ}
    (hP : IsOrthonormalCols P) (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin r)) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 S_tilde (z - Pᵀ.toEuclideanLin x) =
      ((2 * Real.pi) ^ (-(r : ℝ) / 2) * S_tilde.det ^ (-(1 : ℝ) / 2)) *
        gaussianKernel P S_tilde (P.toEuclideanLin z - x) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin, sub_zero, gaussianKernel_apply, weightedInner_precisionOp_eq,
    map_sub, toEuclideanLin_transpose_mul_self hP]

private lemma add_toEuclideanLin_of_mem_subspaceV {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    (hP : IsOrthonormalCols P) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ subspaceV P)
    (w : EuclideanSpace ℝ (Fin r)) :
    x + P.toEuclideanLin w = P.toEuclideanLin (w + Pᵀ.toEuclideanLin x) := by
  have hproj : P.toEuclideanLin (Pᵀ.toEuclideanLin x) = x := by
    rw [← toEuclideanLin_mul_apply]
    exact (mem_range_toEuclideanLin_iff_proj hP x).mp ((mem_subspaceV_iff P x).mp hx)
  rw [map_add, hproj, add_comm]

/-- Master change-of-variables and Fubini identity expressing `𝔼[F(X, X + Υ)]` as an iterated
integral over `z ∈ ℝ^r` (with respect to Lebesgue measure) and `x ∈ X` (with respect to `μ`). -/
private lemma integral_add_noise_eq_integral_volume
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ} {S_tilde : Matrix (Fin r) (Fin r) ℝ}
    (hP : IsOrthonormalCols P) (hS : S_tilde.PosDef)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hV : SupportedInV P μ)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → E}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_int : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      F p.1 (p.1 + p.2)) (μ.prod (noiseMeasure P S_tilde))) :
    ∫ p, F p.1 (p.1 + p.2) ∂(μ.prod (noiseMeasure P S_tilde)) =
      ((2 * Real.pi) ^ (-(r : ℝ) / 2) * S_tilde.det ^ (-(1 : ℝ) / 2)) •
        ∫ z : EuclideanSpace ℝ (Fin r),
          (∫ x, gaussianKernel P S_tilde (P.toEuclideanLin z - x) • F x (P.toEuclideanLin z) ∂μ)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin r))) := by
  have : IsProbabilityMeasure (noiseMeasure P S_tilde) := isProbabilityMeasure_noiseMeasure _ _
  let c_S : ℝ := (2 * Real.pi) ^ (-(r : ℝ) / 2) * S_tilde.det ^ (-(1 : ℝ) / 2)
  have hP_meas : Measurable P.toEuclideanLin :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → E :=
    fun x z ↦ (c_S * gaussianKernel P S_tilde (P.toEuclideanLin z - x)) • F x (P.toEuclideanLin z)
  have hG_meas : Measurable (Function.uncurry G) :=
    (measurable_const.mul ((continuous_gaussianKernel P S_tilde).measurable.comp
      ((hP_meas.comp measurable_snd).sub measurable_fst))).smul
      (hF_meas.comp (measurable_fst.prodMk (hP_meas.comp measurable_snd)))
  have hG_shift : ∀ (x : EuclideanSpace ℝ (Fin n)), x ∈ subspaceV P →
      ∀ (w : EuclideanSpace ℝ (Fin r)),
        G x (w + Pᵀ.toEuclideanLin x) =
          TauCeti.Probability.multivariateGaussianPDFReal 0 S_tilde w •
            F x (x + P.toEuclideanLin w) := by
    intro x hx w
    have hpdf := gaussianPDFReal_sub_eq_const_mul_gaussianKernel (S_tilde := S_tilde) hP x
      (w + Pᵀ.toEuclideanLin x)
    rw [add_sub_cancel_right] at hpdf
    dsimp only [G, c_S]
    rw [← hpdf, ← add_toEuclideanLin_of_mem_subspaceV hP hx w]
  have hlint_eq : ∀ (x : EuclideanSpace ℝ (Fin n)), x ∈ subspaceV P →
      ∫⁻ z, ‖G x z‖ₑ ∂(volume : Measure (EuclideanSpace ℝ (Fin r))) =
        ∫⁻ υ, ‖F x (x + υ)‖ₑ ∂(noiseMeasure P S_tilde) := by
    intro x hx
    have hFx_meas : Measurable fun υ ↦ ‖F x (x + υ)‖ₑ :=
      (hF_meas.comp (measurable_const.prodMk (measurable_const.add measurable_id))).eNorm
    rw [← lintegral_add_right_eq_self (fun z ↦ ‖G x z‖ₑ) (Pᵀ.toEuclideanLin x)]
    have hcongr : ∀ w : EuclideanSpace ℝ (Fin r), ‖G x (w + Pᵀ.toEuclideanLin x)‖ₑ =
        TauCeti.Probability.multivariateGaussianPDF 0 S_tilde w *
          ‖F x (x + P.toEuclideanLin w)‖ₑ := fun w ↦ by
      rw [hG_shift x hx w, eNorm_smul,
        Real.eNorm_eq_ofReal (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 S_tilde w),
        TauCeti.Probability.multivariateGaussianPDF_def]
    simp_rw [hcongr]
    change ∫⁻ w, (TauCeti.Probability.multivariateGaussianPDF 0 S_tilde *
        ((fun υ ↦ ‖F x (x + υ)‖ₑ) ∘ P.toEuclideanLin)) w ∂volume = _
    rw [← lintegral_withDensity_eq_lintegral_mul _
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S_tilde) (hFx_meas.comp hP_meas),
      ← TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
      noiseMeasure_def, lintegral_map hFx_meas hP_meas]; rfl
  have hF_prod_int := (integrable_prod_iff hF_int.aestronglyMeasurable).mp hF_int
  have hG_prod_int : Integrable (Function.uncurry G)
      (μ.prod (volume : Measure (EuclideanSpace ℝ (Fin r)))) := by
    rw [integrable_prod_iff hG_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_mem_subspaceV hV, hF_prod_int.1] with x hx hxi
      refine ⟨(hG_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
      dsimp only [Function.uncurry]
      rw [hasFiniteIntegral_iff_eNorm, hlint_eq x hx, ← hasFiniteIntegral_iff_eNorm]
      exact hxi.hasFiniteIntegral
    · refine hF_prod_int.2.congr ?_
      filter_upwards [ae_mem_subspaceV hV, hF_prod_int.1] with x hx hxi
      have hGx_int : Integrable (G x) (volume : Measure (EuclideanSpace ℝ (Fin r))) := by
        refine ⟨(hG_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm, hlint_eq x hx, ← hasFiniteIntegral_iff_eNorm]
        exact hxi.hasFiniteIntegral
      dsimp only [Function.uncurry]
      rw [integral_norm_eq_lintegral_eNorm hxi.aestronglyMeasurable,
        integral_norm_eq_lintegral_eNorm hGx_int.aestronglyMeasurable, hlint_eq x hx]
  have hinner_eq : ∀ᵐ x ∂μ,
      ∫ υ, F x (x + υ) ∂(noiseMeasure P S_tilde) =
        ∫ z, G x z ∂(volume : Measure (EuclideanSpace ℝ (Fin r))) := by
    filter_upwards [ae_mem_subspaceV hV] with x hx
    have hFx_meas : Measurable fun υ ↦ F x (x + υ) :=
      hF_meas.comp (measurable_const.prodMk (measurable_const.add measurable_id))
    rw [noiseMeasure_def, integral_map hP_meas.aemeasurable hFx_meas.aestronglyMeasurable,
      TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
      integral_withDensity_eq_integral_toReal_smul
        (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S_tilde)
        (Filter.Eventually.of_forall fun _ ↦
          TauCeti.Probability.multivariateGaussianPDF_lt_top 0 S_tilde _)]
    simp_rw [TauCeti.Probability.toReal_multivariateGaussianPDF, ← hG_shift x hx]
    exact integral_add_right_eq_self (G x) (Pᵀ.toEuclideanLin x)
  calc ∫ p, F p.1 (p.1 + p.2) ∂(μ.prod (noiseMeasure P S_tilde))
      = ∫ x, (∫ υ, F x (x + υ) ∂(noiseMeasure P S_tilde)) ∂μ := integral_prod _ hF_int
    _ = ∫ x, (∫ z, G x z ∂(volume : Measure (EuclideanSpace ℝ (Fin r)))) ∂μ :=
        integral_congr_ae hinner_eq
    _ = ∫ z, (∫ x, G x z ∂μ) ∂(volume : Measure (EuclideanSpace ℝ (Fin r))) :=
        integral_integral_swap hG_prod_int
    _ = c_S • ∫ z, (∫ x, gaussianKernel P S_tilde (P.toEuclideanLin z - x) •
          F x (P.toEuclideanLin z) ∂μ) ∂(volume : Measure (EuclideanSpace ℝ (Fin r))) := by
        simp_rw [G, mul_smul, integral_smul]

/-- Unbiasedness / tower identity (`eq:difEDmueq`): `𝔼[D_μ(U + Υ)] = 𝔼[U]`. -/
theorem integral_mmseDenoiser_add_noise_eq {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hP : IsOrthonormalCols P) (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hV : SupportedInV P μ) :
    ∫ p, mmseDenoiser P S_tilde μ (p.1 + p.2) ∂(μ.prod (noiseMeasure P S_tilde)) =
      ∫ x, x ∂μ := by
  have : IsProbabilityMeasure (noiseMeasure P S_tilde) := isProbabilityMeasure_noiseMeasure _ _
  obtain ⟨hXcomp, _, hXbound, hμX⟩ := (supportsInCompact_iff X M μ).mp hX
  have hD_cont : Continuous (mmseDenoiser P S_tilde μ) := continuous_mmseDenoiser P hS hX
  have hF1_int : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      mmseDenoiser P S_tilde μ (p.1 + p.2)) (μ.prod (noiseMeasure P S_tilde)) :=
    Integrable.mono' (integrable_const M) (hD_cont.comp continuous_add).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ norm_mmseDenoiser_le P hS hX (p.1 + p.2))
  have hF2_int : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.1)
      (μ.prod (noiseMeasure P S_tilde)) :=
    Integrable.mono' (integrable_const M) continuous_fst.aestronglyMeasurable
      ((Measure.quasiMeasurePreserving_fst.ae (ae_mem_compact hX)).mono
        fun p hp ↦ hXbound p.1 hp)
  have h1 := integral_add_noise_eq_integral_volume hP hS hV
    (F := fun _ y ↦ mmseDenoiser P S_tilde μ y) (hD_cont.measurable.comp measurable_snd) hF1_int
  have h2 := integral_add_noise_eq_integral_volume hP hS hV
    (F := fun x _ ↦ x) measurable_fst hF2_int
  have hinner : ∀ z : EuclideanSpace ℝ (Fin r),
      ∫ x, gaussianKernel P S_tilde (P.toEuclideanLin z - x) •
          mmseDenoiser P S_tilde μ (P.toEuclideanLin z) ∂μ =
        ∫ x, gaussianKernel P S_tilde (P.toEuclideanLin z - x) • x ∂μ := fun z ↦ by
    have hp : marginalDensity P S_tilde μ (P.toEuclideanLin z) ≠ 0 :=
      ne_of_gt (marginalDensity_pos P hS hXcomp hμX (P.toEuclideanLin z))
    rw [integral_smul_const, ← marginalDensity_apply, mmseDenoiser_apply, smul_smul,
      mul_inv_cancel₀ hp, one_smul]
  have hmean : ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), p.1
      ∂(μ.prod (noiseMeasure P S_tilde)) = ∫ x, x ∂μ := by rw [integral_prod _ hF2_int]; simp
  rw [h1, ← hmean, h2]; simp_rw [hinner]

/-- MMSE optimality (`eq:mmse`): `D_μ` minimizes `R(D) = 𝔼[‖D(X + Υ) - X‖²]` over all measurable
denoisers `D` with finite risk. -/
theorem mmseRisk_le_of_measurable {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hP : IsOrthonormalCols P) (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hV : SupportedInV P μ)
    {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hD_meas : Measurable D)
    (hD_int : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖D (p.1 + p.2) - p.1‖ ^ 2) (μ.prod (noiseMeasure P S_tilde))) :
    mmseRisk P S_tilde μ (mmseDenoiser P S_tilde μ) ≤ mmseRisk P S_tilde μ D := by
  have : IsProbabilityMeasure (noiseMeasure P S_tilde) := isProbabilityMeasure_noiseMeasure _ _
  obtain ⟨hXcomp, _, hXbound, hμX⟩ := (supportsInCompact_iff X M μ).mp hX
  set γ := μ.prod (noiseMeasure P S_tilde)
  set Dμ := mmseDenoiser P S_tilde μ
  have hDμ_cont : Continuous Dμ := continuous_mmseDenoiser P hS hX
  have hae_prod : ∀ᵐ p ∂γ, p.1 ∈ X := Measure.quasiMeasurePreserving_fst.ae (ae_mem_compact hX)
  have hDμ_sq_int : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖Dμ (p.1 + p.2) - p.1‖ ^ 2) γ := by
    refine Integrable.mono' (integrable_const ((2 * M) ^ 2))
      (((hDμ_cont.comp continuous_add).sub continuous_fst).norm.pow 2).aestronglyMeasurable
      (hae_prod.mono fun p hp ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖Dμ (p.1 + p.2) - p.1‖ ≤ 2 * M := by
      linarith [norm_sub_le (Dμ (p.1 + p.2)) p.1, norm_mmseDenoiser_le P hS hX (p.1 + p.2),
        hXbound p.1 hp]
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hDDμ_sq_int : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖D (p.1 + p.2) - Dμ (p.1 + p.2)‖ ^ 2) γ := by
    have hmeas : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖D (p.1 + p.2) - Dμ (p.1 + p.2)‖ ^ 2 :=
      ((hD_meas.comp measurable_add).sub (hDμ_cont.measurable.comp measurable_add)).norm.pow_const 2
    refine Integrable.mono' ((hD_int.const_mul 2).add (hDμ_sq_int.const_mul 2))
      hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    have htri : ‖D (p.1 + p.2) - Dμ (p.1 + p.2)‖ ≤
        ‖D (p.1 + p.2) - p.1‖ + ‖Dμ (p.1 + p.2) - p.1‖ := by
      have hsub : D (p.1 + p.2) - Dμ (p.1 + p.2) =
          (D (p.1 + p.2) - p.1) - (Dμ (p.1 + p.2) - p.1) := by abel
      rw [hsub]; exact norm_sub_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖D (p.1 + p.2) - p.1‖ - ‖Dμ (p.1 + p.2) - p.1‖)]
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x y ↦ ⟪D y - Dμ y, Dμ y - x⟫
  have hF_meas : Measurable (Function.uncurry F) :=
    continuous_inner.measurable.comp
      (((hD_meas.comp measurable_snd).sub (hDμ_cont.measurable.comp measurable_snd)).prodMk
        ((hDμ_cont.measurable.comp measurable_snd).sub measurable_fst))
  have hF_int : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      F p.1 (p.1 + p.2)) γ := by
    refine Integrable.mono' (hDDμ_sq_int.add hDμ_sq_int)
      (hF_meas.comp (measurable_fst.prodMk measurable_add)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [F, Pi.add_apply]
    have hcs := abs_real_inner_le_norm (D (p.1 + p.2) - Dμ (p.1 + p.2)) (Dμ (p.1 + p.2) - p.1)
    nlinarith [sq_nonneg (‖D (p.1 + p.2) - Dμ (p.1 + p.2)‖ - ‖Dμ (p.1 + p.2) - p.1‖)]
  have horth : ∫ p, F p.1 (p.1 + p.2) ∂γ = 0 := by
    rw [integral_add_noise_eq_integral_volume hP hS hV hF_meas hF_int]
    have hzero : ∀ z : EuclideanSpace ℝ (Fin r),
        ∫ x, gaussianKernel P S_tilde (P.toEuclideanLin z - x) •
            F x (P.toEuclideanLin z) ∂μ = 0 := fun z ↦ by
      set y := P.toEuclideanLin z
      have hint_x : Integrable (fun x ↦ gaussianKernel P S_tilde (y - x) • x) μ := by
        refine Integrable.mono' (integrable_const M)
          (((continuous_gaussianKernel P S_tilde).comp (continuous_const.sub continuous_id)).smul
            continuous_id).aestronglyMeasurable ((ae_mem_compact hX).mono fun x hx ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt (gaussianKernel_pos P S_tilde _))]
        calc gaussianKernel P S_tilde (y - x) * ‖x‖
            ≤ 1 * M := mul_le_mul (gaussianKernel_le_one P hS _) (hXbound x hx)
              (norm_nonneg _) zero_le_one
          _ = M := one_mul M
      have hint_D : Integrable (fun x ↦ gaussianKernel P S_tilde (y - x) • Dμ y) μ :=
        (integrable_gaussianKernel_sub P hS y).smul_const _
      have hint_sub : Integrable (fun x ↦ gaussianKernel P S_tilde (y - x) • Dμ y -
          gaussianKernel P S_tilde (y - x) • x) μ := hint_D.sub hint_x
      have hterm : ∀ x, gaussianKernel P S_tilde (y - x) • F x y =
          ⟪D y - Dμ y, gaussianKernel P S_tilde (y - x) • Dμ y -
            gaussianKernel P S_tilde (y - x) • x⟫ := fun x ↦ by
        simp only [F, smul_eq_mul, ← smul_sub, inner_smul_right]
      simp_rw [hterm]
      rw [integral_inner hint_sub, integral_sub hint_D hint_x, integral_smul_const,
        ← marginalDensity_apply]
      have hp : marginalDensity P S_tilde μ y ≠ 0 :=
        ne_of_gt (marginalDensity_pos P hS hXcomp hμX y)
      have heq : ∫ x, gaussianKernel P S_tilde (y - x) • x ∂μ =
          marginalDensity P S_tilde μ y • Dμ y := by
        simp only [Dμ, mmseDenoiser_apply, smul_smul, mul_inv_cancel₀ hp, one_smul]
      rw [heq, sub_self, inner_zero_right]
    simp_rw [hzero]; simp
  have hexpand : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ‖D (p.1 + p.2) - p.1‖ ^ 2 =
        (‖D (p.1 + p.2) - Dμ (p.1 + p.2)‖ ^ 2 + ‖Dμ (p.1 + p.2) - p.1‖ ^ 2) +
          2 * F p.1 (p.1 + p.2) := fun p ↦ by
    have hsplit : D (p.1 + p.2) - p.1 =
        (D (p.1 + p.2) - Dμ (p.1 + p.2)) + (Dμ (p.1 + p.2) - p.1) := by abel
    rw [hsplit, norm_add_sq_real]; simp only [F]; ring
  have hsum_int : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖D (p.1 + p.2) - Dμ (p.1 + p.2)‖ ^ 2 + ‖Dμ (p.1 + p.2) - p.1‖ ^ 2) γ :=
    hDDμ_sq_int.add hDμ_sq_int
  rw [mmseRisk_def, mmseRisk_def]
  simp_rw [hexpand]
  rw [integral_add hsum_int (hF_int.const_mul 2), integral_add hDDμ_sq_int hDμ_sq_int,
    integral_const_mul, horth, mul_zero, add_zero]
  linarith [integral_nonneg (μ := γ) fun p ↦ sq_nonneg ‖D (p.1 + p.2) - Dμ (p.1 + p.2)‖]

private lemma integrable_norm_sq_noiseMeasure {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hP : IsOrthonormalCols P) :
    Integrable (fun υ : EuclideanSpace ℝ (Fin n) ↦ ‖υ‖ ^ 2) (noiseMeasure P S_tilde) := by
  have hP_meas : Measurable P.toEuclideanLin :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  rw [noiseMeasure_def, integrable_map_measure (by fun_prop) hP_meas.aemeasurable]
  have hcomp : (fun υ : EuclideanSpace ℝ (Fin n) ↦ ‖υ‖ ^ 2) ∘ P.toEuclideanLin =
      fun w : EuclideanSpace ℝ (Fin r) ↦ ‖w‖ ^ 2 := by
    funext w; exact congrArg (· ^ 2) (norm_toEuclideanLin_of_isOrthonormalCols hP w)
  rw [hcomp]
  exact (IsGaussian.memLp_two_id
    (μ := ProbabilityTheory.multivariateGaussian 0 S_tilde)).norm.integrable_sq

private lemma integral_norm_sq_noiseMeasure {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hP : IsOrthonormalCols P) (hS : S_tilde.PosDef) :
    ∫ υ, ‖υ‖ ^ 2 ∂(noiseMeasure P S_tilde) = Matrix.trace S_tilde := by
  have hP_meas : Measurable P.toEuclideanLin :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  set γ := ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin r)) S_tilde
  rw [noiseMeasure_def, integral_map hP_meas.aemeasurable (by fun_prop)]
  simp_rw [norm_toEuclideanLin_of_isOrthonormalCols hP, EuclideanSpace.real_norm_sq_eq]
  have hcoord_memLp : ∀ i : Fin r, MemLp (fun w : EuclideanSpace ℝ (Fin r) ↦ w i) 2 γ := fun i ↦
    (IsGaussian.memLp_two_id (μ := γ)).norm.mono' (PiLp.continuous_apply 2 _ i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ PiLp.norm_apply_le w i)
  rw [integral_finsetSum _ fun i _ ↦ (hcoord_memLp i).integrable_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvar := variance_eq_sub (hcoord_memLp i)
  have hmean : ∫ w, w i ∂γ = 0 :=
    (TauCeti.Probability.integral_eval_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin r)) S_tilde i).trans rfl
  have hSii : Var[fun w : EuclideanSpace ℝ (Fin r) ↦ w i; γ] = S_tilde i i :=
    ProbabilityTheory.variance_eval_multivariateGaussian hS.posSemidef i
  rw [hSii, hmean, zero_pow two_ne_zero, sub_zero] at hvar
  exact hvar.symm

/-- Trace upper bound on the optimal MMSE risk (`eq:mmseoptbnd`): `R(D_μ) ≤ tr(S_tilde)`. -/
theorem mmseRisk_mmseDenoiser_le_trace {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hP : IsOrthonormalCols P) (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hV : SupportedInV P μ) :
    mmseRisk P S_tilde μ (mmseDenoiser P S_tilde μ) ≤ Matrix.trace S_tilde := by
  have : IsProbabilityMeasure (noiseMeasure P S_tilde) := isProbabilityMeasure_noiseMeasure _ _
  have hint_snd : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖p.2‖ ^ 2) (μ.prod (noiseMeasure P S_tilde)) :=
    (integrable_norm_sq_noiseMeasure (S_tilde := S_tilde) hP).comp_snd μ
  have hfun : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖id (p.1 + p.2) - p.1‖ ^ 2) = fun p ↦ ‖p.2‖ ^ 2 := by funext p; simp
  have hopt := mmseRisk_le_of_measurable hP hS hX hV measurable_id (hfun ▸ hint_snd)
  have hid : mmseRisk P S_tilde μ id = Matrix.trace S_tilde := by
    rw [mmseRisk_def, hfun, integral_prod _ hint_snd]; simp [integral_norm_sq_noiseMeasure hP hS]
  rwa [hid] at hopt

/-- Spectral upper bound on the optimal MMSE risk (`eq:mmseoptbnd`):
`R(D_μ) ≤ λ_max(S_tilde) * r`. -/
theorem mmseRisk_mmseDenoiser_le_lambdaMax_mul_rank {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hP : IsOrthonormalCols P) (hS : S_tilde.PosDef)
    (hr : 0 < r) {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hX : SupportsInCompact X M μ) (hV : SupportedInV P μ) :
    mmseRisk P S_tilde μ (mmseDenoiser P S_tilde μ) ≤ lambdaMax S_tilde * (r : ℝ) :=
  le_trans (mmseRisk_mmseDenoiser_le_trace hP hS hX hV)
    (trace_le_lambdaMax_mul_dim hS.posSemidef hr)

end MMSEOptimality

/-! ### 2. Theorem 4.4 (`thm:lipDmmseW2`): Stability with Respect to the Prior Measure -/

section Theorem4_4

/-- Law `μ̂_mmse` of `D_μ(U + Υ)` for independent `U ~ μ` and `Υ ~ N(0, Σ_Υ)`. -/
def mmsePushforward {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S_tilde : Matrix (Fin r) (Fin r) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (μ.prod (noiseMeasure P S_tilde)).map (fun p ↦ mmseDenoiser P S_tilde μ (p.1 + p.2))

lemma mmsePushforward_def {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S_tilde : Matrix (Fin r) (Fin r) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    mmsePushforward P S_tilde μ =
      (μ.prod (noiseMeasure P S_tilde)).map (fun p ↦ mmseDenoiser P S_tilde μ (p.1 + p.2)) := by
  rw [mmsePushforward]

/-- The denoised output law `μ̂_mmse` is a probability measure. -/
theorem isProbabilityMeasure_mmsePushforward {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) :
    IsProbabilityMeasure (mmsePushforward P S_tilde μ) := by
  have : IsProbabilityMeasure (noiseMeasure P S_tilde) := isProbabilityMeasure_noiseMeasure _ _
  rw [mmsePushforward_def]
  exact (Measure.isProbabilityMeasure_map_iff
    ((continuous_mmseDenoiser P hS hX).comp continuous_add).measurable.aemeasurable).mpr
    inferInstance

private lemma eLpNorm_ennreal_le_const_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ≥0∞} {c p : ℝ≥0∞} (hf : AEStronglyMeasurable f μ)
    (h : ∀ᵐ ω ∂μ, f ω ≤ c) : eLpNorm f p μ ≤ c := by
  by_cases hp0 : p = 0
  · rw [hp0, eLpNorm_exponent_zero hf]; exact zero_le
  · by_cases hpt : p = ⊤
    · rw [hpt, eLpNorm_exponent_top hf]
      exact essSup_le_of_ae_le c (h.mono fun _ hω ↦ by simpa using hω)
    · rw [eLpNorm_eq_eLpNorm' hp0 hpt hf, eLpNorm'_eq_lintegral_eNorm]
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
      calc (∫⁻ ω, ‖f ω‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)
          ≤ (∫⁻ _ω, c ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
            refine ENNReal.rpow_le_rpow (lintegral_mono_ae (h.mono fun ω hω ↦ ?_)) (by positivity)
            exact ENNReal.rpow_le_rpow (by simpa using hω) hp_pos.le
        _ = c := by
            rw [lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul,
              mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

private lemma wassersteinEDist_le_two_mul_of_supportsInCompact {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hXμ : SupportsInCompact X M μ) (hXν : SupportsInCompact X M ν) (p : ℝ≥0∞) :
    TauCeti.wassersteinEDist p μ ν ≤ ENNReal.ofReal (2 * M) := by
  obtain ⟨_, _, hXbound, _⟩ := (supportsInCompact_iff X M μ).mp hXμ
  refine le_trans (TauCeti.wassersteinEDist_le (TauCeti.isCoupling_prod μ ν) p) ?_
  refine eLpNorm_ennreal_le_const_of_ae_le continuous_edist.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mem_compact hXμ),
    Measure.quasiMeasurePreserving_snd.ae (ae_mem_compact hXν)] with z hz1 hz2
  rw [edist_dist, dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal (by
    linarith [norm_sub_le z.1 z.2, hXbound z.1 hz1, hXbound z.2 hz2])

private lemma wassersteinEDist_ne_top_of_supportsInCompact {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hXμ : SupportsInCompact X M μ) (hXν : SupportsInCompact X M ν) (p : ℝ≥0∞) :
    TauCeti.wassersteinEDist p μ ν ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (wassersteinEDist_le_two_mul_of_supportsInCompact hXμ hXν p)

private lemma eLpNorm_two_eq_ofReal_sqrt_integral_sq {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ)) := by
  have hlint : ∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ ω, ‖f ω‖ ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.norm.integrable_sq
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun ω ↦ ?_
    rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm]
  simp only [ENNReal.toReal_ofNat]
  rw [hlint, Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num), one_div]

private lemma eLpNorm_edist_eq_eLpNorm_sub {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {f g : Ω → E} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    (h1 : AEStronglyMeasurable (fun ω ↦ edist (f ω) (g ω)) μ)
    (h2 : AEStronglyMeasurable (fun ω ↦ f ω - g ω) μ) :
    eLpNorm (fun ω ↦ edist (f ω) (g ω)) p μ = eLpNorm (fun ω ↦ f ω - g ω) p μ := by
  rw [eLpNorm_eq_eLpNorm' hp0 hpt h1, eLpNorm_eq_eLpNorm' hp0 hpt h2,
    eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
  congr 1; refine lintegral_congr fun ω ↦ ?_; simp [eDist_eq_eNorm_sub]

/-- **Theorem 4.4(i)** (`thm:lipDmmseW2`, item (i)):
the difference of denoised means is bounded by `W_1(μ, ν)`. -/
theorem thm_lipDmmseW2_claim1 {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hP : IsOrthonormalCols P) (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hXμ : SupportsInCompact X M μ) (hXν : SupportsInCompact X M ν)
    (hVμ : SupportedInV P μ) (hVν : SupportedInV P ν) :
    ‖(∫ p, mmseDenoiser P S_tilde μ (p.1 + p.2) ∂(μ.prod (noiseMeasure P S_tilde))) -
      (∫ p, mmseDenoiser P S_tilde ν (p.1 + p.2) ∂(ν.prod (noiseMeasure P S_tilde)))‖ ≤
      (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  rw [integral_mmseDenoiser_add_noise_eq hP hS hXμ hVμ,
    integral_mmseDenoiser_add_noise_eq hP hS hXν hVν]
  obtain ⟨_, _, hXbound, _⟩ := (supportsInCompact_iff X M μ).mp hXμ
  have hle_enn : ENNReal.ofReal ‖(∫ x, x ∂μ) - (∫ y, y ∂ν)‖ ≤ TauCeti.wassersteinEDist 1 μ ν := by
    refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hint1 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ z.1) π :=
      Integrable.mono' (integrable_const M) continuous_fst.aestronglyMeasurable
        ((hπ.measurePreserving_fst.quasiMeasurePreserving.ae (ae_mem_compact hXμ)).mono
          fun z hz ↦ hXbound z.1 hz)
    have hint2 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ z.2) π :=
      Integrable.mono' (integrable_const M) continuous_snd.aestronglyMeasurable
        ((hπ.measurePreserving_snd.quasiMeasurePreserving.ae (ae_mem_compact hXν)).mono
          fun z hz ↦ hXbound z.2 hz)
    have hint_sub : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖z.1 - z.2‖) π := (hint1.sub hint2).norm
    have hnorm : ‖(∫ x, x ∂μ) - (∫ y, y ∂ν)‖ ≤ ∫ z, ‖z.1 - z.2‖ ∂π := by
      rw [← hπ.integral_comp_fst (f := fun x ↦ x) aestronglyMeasurable_id,
        ← hπ.integral_comp_snd (f := fun y ↦ y) aestronglyMeasurable_id,
        ← integral_sub hint1 hint2]
      exact norm_integral_le_integral_norm _
    calc ENNReal.ofReal ‖(∫ x, x ∂μ) - (∫ y, y ∂ν)‖
        ≤ ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ∂π) := ENNReal.ofReal_le_ofReal hnorm
      _ = ∫⁻ z, ‖z.1 - z.2‖ₑ ∂π := by
          rw [ofReal_integral_eq_lintegral_ofReal hint_sub
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)]
          exact lintegral_congr fun z ↦ ofReal_norm _
      _ = eLpNorm (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            edist z.1 z.2) 1 π := by
          rw [eLpNorm_one_eq_lintegral_eNorm continuous_edist.aestronglyMeasurable]
          refine lintegral_congr fun z ↦ ?_; simp [eDist_eq_eNorm_sub]
  simpa [ENNReal.toReal_ofReal (norm_nonneg _)] using
    ENNReal.toReal_mono (wassersteinEDist_ne_top_of_supportsInCompact hXμ hXν 1) hle_enn

private lemma sqrt_mmseRisk_sub_le_of_lipschitz {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hP : IsOrthonormalCols P) (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M L : ℝ} (hL : 0 ≤ L)
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hXμ : SupportsInCompact X M μ) (hXν : SupportsInCompact X M ν)
    (hVμ : SupportedInV P μ)
    (hLipν : ∀ u v, ‖mmseDenoiser P S_tilde ν u - mmseDenoiser P S_tilde ν v‖ ≤ L * ‖u - v‖) :
    Real.sqrt (mmseRisk P S_tilde μ (mmseDenoiser P S_tilde μ)) -
      Real.sqrt (mmseRisk P S_tilde ν (mmseDenoiser P S_tilde ν)) ≤
      (1 + L) * (TauCeti.wassersteinEDist 2 μ ν).toReal := by
  have : IsProbabilityMeasure (noiseMeasure P S_tilde) := isProbabilityMeasure_noiseMeasure _ _
  obtain ⟨_, _, hXbound, _⟩ := (supportsInCompact_iff X M μ).mp hXμ
  have hne := wassersteinEDist_ne_top_of_supportsInCompact hXμ hXν 2
  obtain ⟨π, hπ, hπ_eq⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    (p := 2) (by norm_num) (by norm_num) μ ν ⟨μ.prod ν, TauCeti.isCoupling_prod μ ν⟩
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  set γ_noise := noiseMeasure P S_tilde; set ρ := π.prod γ_noise
  have hDν_cont : Continuous (mmseDenoiser P S_tilde ν) := continuous_mmseDenoiser P hS hXν
  have hmp1 : MeasurePreserving (Prod.map Prod.fst (id : EuclideanSpace ℝ (Fin n) → _))
      ρ (μ.prod γ_noise) := hπ.measurePreserving_fst.prod (MeasurePreserving.id γ_noise)
  have hmp2 : MeasurePreserving (Prod.map Prod.snd (id : EuclideanSpace ℝ (Fin n) → _))
      ρ (ν.prod γ_noise) := hπ.measurePreserving_snd.prod (MeasurePreserving.id γ_noise)
  let f₁ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) := fun q ↦ mmseDenoiser P S_tilde ν (q.1.1 + q.2) - q.1.1
  let f₂ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) := fun q ↦ mmseDenoiser P S_tilde ν (q.1.2 + q.2) - q.1.2
  let f₃ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) :=
    fun q ↦ mmseDenoiser P S_tilde ν (q.1.1 + q.2) - mmseDenoiser P S_tilde ν (q.1.2 + q.2)
  let f₄ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) := fun q ↦ q.1.2 - q.1.1
  have hmem_fn : ∀ {η : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure η],
      SupportsInCompact X M η →
      MemLp (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        mmseDenoiser P S_tilde ν (p.1 + p.2) - p.1) 2 (η.prod γ_noise) := fun {η} _ hXη ↦ by
    refine (memLp_const (2 * M)).mono'
      ((hDν_cont.comp continuous_add).sub continuous_fst).aestronglyMeasurable
      ((Measure.quasiMeasurePreserving_fst.ae (ae_mem_compact hXη)).mono fun p hp ↦ ?_)
    linarith [norm_sub_le (mmseDenoiser P S_tilde ν (p.1 + p.2)) p.1,
      norm_mmseDenoiser_le P hS hXν (p.1 + p.2), hXbound p.1 hp]
  have hmem1 := hmem_fn hXμ; have hmem2 := hmem_fn hXν
  have hf1_eq : f₁ = (f₂ + f₃) + f₄ := by funext q; simp only [f₁, f₂, f₃, f₄, Pi.add_apply]; abel
  have hf3_meas : AEStronglyMeasurable f₃ ρ :=
    ((hDν_cont.comp ((continuous_fst.comp continuous_fst).add continuous_snd)).sub
      (hDν_cont.comp ((continuous_snd.comp continuous_fst).add continuous_snd)))
        |>.aestronglyMeasurable
  have htri : eLpNorm f₁ 2 ρ ≤ eLpNorm f₂ 2 ρ + eLpNorm f₃ 2 ρ + eLpNorm f₄ 2 ρ := by
    rw [hf1_eq]
    calc eLpNorm ((f₂ + f₃) + f₄) 2 ρ
        ≤ eLpNorm (f₂ + f₃) 2 ρ + eLpNorm f₄ 2 ρ := eLpNorm_add_le (by norm_num)
      _ ≤ eLpNorm f₂ 2 ρ + eLpNorm f₃ 2 ρ + eLpNorm f₄ 2 ρ := by
          gcongr; exact eLpNorm_add_le (by norm_num)
  have he1 : eLpNorm f₁ 2 ρ =
      ENNReal.ofReal (Real.sqrt (mmseRisk P S_tilde μ (mmseDenoiser P S_tilde ν))) := by
    have hcomp := eLpNorm_comp_measurePreserving (p := 2) hmem1.aestronglyMeasurable hmp1
    change eLpNorm f₁ 2 ρ = _ at hcomp
    rw [hcomp, eLpNorm_two_eq_ofReal_sqrt_integral_sq hmem1, mmseRisk_def]
  have he2 : eLpNorm f₂ 2 ρ =
      ENNReal.ofReal (Real.sqrt (mmseRisk P S_tilde ν (mmseDenoiser P S_tilde ν))) := by
    have hcomp := eLpNorm_comp_measurePreserving (p := 2) hmem2.aestronglyMeasurable hmp2
    change eLpNorm f₂ 2 ρ = _ at hcomp
    rw [hcomp, eLpNorm_two_eq_ofReal_sqrt_integral_sq hmem2, mmseRisk_def]
  have he4 : eLpNorm f₄ 2 ρ = TauCeti.wassersteinEDist 2 μ ν := by
    have hcomp := eLpNorm_comp_measurePreserving (p := 2)
      (g := fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ z.2 - z.1)
      (continuous_snd.sub continuous_fst).aestronglyMeasurable
      (MeasureTheory.measurePreserving_fst (μ := π) (ν := γ_noise))
    change eLpNorm f₄ 2 ρ = _ at hcomp
    rw [hcomp, ← hπ_eq, eLpNorm_edist_eq_eLpNorm_sub (by norm_num) (by norm_num)
      continuous_edist.aestronglyMeasurable
      (continuous_fst.sub continuous_snd).aestronglyMeasurable]
    refine eLpNorm_congr_norm_ae (continuous_snd.sub continuous_fst).aestronglyMeasurable
      (continuous_fst.sub continuous_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ norm_sub_rev z.2 z.1)
  have he3 : eLpNorm f₃ 2 ρ ≤ ENNReal.ofReal L * TauCeti.wassersteinEDist 2 μ ν := by
    have hsmul : eLpNorm (L • f₄) 2 ρ = ENNReal.ofReal L * eLpNorm f₄ 2 ρ := by
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hL]
    rw [← he4, ← hsmul]
    refine eLpNorm_mono hf3_meas fun q ↦ ?_
    simp only [f₃, f₄, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hL]
    have hsub : (q.1.1 + q.2) - (q.1.2 + q.2) = q.1.1 - q.1.2 := by abel
    rw [norm_sub_rev q.1.2 q.1.1, ← hsub]
    exact hLipν (q.1.1 + q.2) (q.1.2 + q.2)
  have hopt : Real.sqrt (mmseRisk P S_tilde μ (mmseDenoiser P S_tilde μ)) ≤
      Real.sqrt (mmseRisk P S_tilde μ (mmseDenoiser P S_tilde ν)) :=
    Real.sqrt_le_sqrt (mmseRisk_le_of_measurable hP hS hXμ hVμ hDν_cont.measurable
      hmem1.norm.integrable_sq)
  have hall_enn :
      ENNReal.ofReal (Real.sqrt (mmseRisk P S_tilde μ (mmseDenoiser P S_tilde μ))) ≤
        ENNReal.ofReal (Real.sqrt (mmseRisk P S_tilde ν (mmseDenoiser P S_tilde ν))) +
          ENNReal.ofReal (1 + L) * TauCeti.wassersteinEDist 2 μ ν := by
    calc ENNReal.ofReal (Real.sqrt (mmseRisk P S_tilde μ (mmseDenoiser P S_tilde μ)))
        ≤ ENNReal.ofReal (Real.sqrt (mmseRisk P S_tilde μ (mmseDenoiser P S_tilde ν))) :=
          ENNReal.ofReal_le_ofReal hopt
      _ = eLpNorm f₁ 2 ρ := he1.symm
      _ ≤ eLpNorm f₂ 2 ρ + eLpNorm f₃ 2 ρ + eLpNorm f₄ 2 ρ := htri
      _ ≤ ENNReal.ofReal (Real.sqrt (mmseRisk P S_tilde ν (mmseDenoiser P S_tilde ν))) +
            ENNReal.ofReal L * TauCeti.wassersteinEDist 2 μ ν +
            TauCeti.wassersteinEDist 2 μ ν := by rw [he2, he4]; gcongr
      _ = ENNReal.ofReal (Real.sqrt (mmseRisk P S_tilde ν (mmseDenoiser P S_tilde ν))) +
            ENNReal.ofReal (1 + L) * TauCeti.wassersteinEDist 2 μ ν := by
          rw [add_assoc, ENNReal.ofReal_add zero_le_one hL, ENNReal.ofReal_one, add_mul, one_mul,
            add_comm (TauCeti.wassersteinEDist 2 μ ν)]
  have hall := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne⟩)
    hall_enn
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne),
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith)] at hall
  linarith

/-- **Theorem 4.4(ii)** (`thm:lipDmmseW2`, item (ii)):
Lipschitz stability of the optimal MMSE risk with respect to `W_2(μ, ν)`. -/
theorem thm_lipDmmseW2_claim2 {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hP : IsOrthonormalCols P) (hS : S_tilde.PosDef)
    (hr : 0 < r) {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hXμ : SupportsInCompact X M μ) (hXν : SupportsInCompact X M ν)
    (hVμ : SupportedInV P μ) (hVν : SupportedInV P ν) :
    |mmseRisk P S_tilde μ (mmseDenoiser P S_tilde μ) -
      mmseRisk P S_tilde ν (mmseDenoiser P S_tilde ν)| ≤
      2 * Real.sqrt (lambdaMax S_tilde * (r : ℝ)) * (1 + M ^ 2 / lambdaMin S_tilde) *
        (TauCeti.wassersteinEDist 2 μ ν).toReal := by
  set rμ := mmseRisk P S_tilde μ (mmseDenoiser P S_tilde μ)
  set rν := mmseRisk P S_tilde ν (mmseDenoiser P S_tilde ν)
  have hL : 0 ≤ M ^ 2 / lambdaMin S_tilde :=
    div_nonneg (sq_nonneg M) (le_of_lt (lambdaMin_pos hS hr))
  have h1 := sqrt_mmseRisk_sub_le_of_lipschitz hP hS hL hXμ hXν hVμ
    (fun u v ↦ norm_mmseDenoiser_sub_le hP hS hr hXν u v)
  have h2 := sqrt_mmseRisk_sub_le_of_lipschitz hP hS hL hXν hXμ hVν
    (fun u v ↦ norm_mmseDenoiser_sub_le hP hS hr hXμ u v)
  rw [TauCeti.wassersteinEDist_comm continuous_edist.measurable 2 ν μ] at h2
  have habs : |Real.sqrt rμ - Real.sqrt rν| ≤
      (1 + M ^ 2 / lambdaMin S_tilde) * (TauCeti.wassersteinEDist 2 μ ν).toReal :=
    abs_sub_le_iff.mpr ⟨h1, h2⟩
  have hμ_le := Real.sqrt_le_sqrt (mmseRisk_mmseDenoiser_le_lambdaMax_mul_rank hP hS hr hXμ hVμ)
  have hν_le := Real.sqrt_le_sqrt (mmseRisk_mmseDenoiser_le_lambdaMax_mul_rank hP hS hr hXν hVν)
  have hdiff : rμ - rν = (Real.sqrt rμ + Real.sqrt rν) * (Real.sqrt rμ - Real.sqrt rν) := by
    nlinarith [Real.sq_sqrt (mmseRisk_nonneg P S_tilde μ (mmseDenoiser P S_tilde μ)),
      Real.sq_sqrt (mmseRisk_nonneg P S_tilde ν (mmseDenoiser P S_tilde ν))]
  rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  calc (Real.sqrt rμ + Real.sqrt rν) * |Real.sqrt rμ - Real.sqrt rν|
      ≤ (2 * Real.sqrt (lambdaMax S_tilde * (r : ℝ))) *
          ((1 + M ^ 2 / lambdaMin S_tilde) * (TauCeti.wassersteinEDist 2 μ ν).toReal) :=
        mul_le_mul (by linarith) habs (abs_nonneg _) (by positivity)
    _ = 2 * Real.sqrt (lambdaMax S_tilde * (r : ℝ)) * (1 + M ^ 2 / lambdaMin S_tilde) *
          (TauCeti.wassersteinEDist 2 μ ν).toReal := by ring

private lemma wassersteinEDist_mmsePushforward_self_le_ennreal {n r : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_tilde : Matrix (Fin r) (Fin r) ℝ}
    (hP : IsOrthonormalCols P) (hS : S_tilde.PosDef) (hr : 0 < r)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hV : SupportedInV P μ) :
    TauCeti.wassersteinEDist 2 (mmsePushforward P S_tilde μ) μ ≤
      ENNReal.ofReal (Real.sqrt (lambdaMax S_tilde * (r : ℝ))) := by
  have : IsProbabilityMeasure (noiseMeasure P S_tilde) := isProbabilityMeasure_noiseMeasure _ _
  obtain ⟨_, _, hXbound, _⟩ := (supportsInCompact_iff X M μ).mp hX
  set γ := μ.prod (noiseMeasure P S_tilde)
  have hD_cont : Continuous (mmseDenoiser P S_tilde μ) := continuous_mmseDenoiser P hS hX
  let f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ mmseDenoiser P S_tilde μ (p.1 + p.2)
  have hf_meas : Measurable f := (hD_cont.comp continuous_add).measurable
  let π := γ.map fun p ↦ (f p, p.1)
  have hπ : TauCeti.IsCoupling π (mmsePushforward P S_tilde μ) μ :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable hf_meas.aemeasurable measurable_fst.aemeasurable
      rfl (by rw [← Measure.fst, Measure.fst_prod])
  have hmem : MemLp (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      f p - p.1) 2 γ := by
    have hae : ∀ᵐ p ∂γ, p.1 ∈ X := Measure.quasiMeasurePreserving_fst.ae (ae_mem_compact hX)
    refine (memLp_const (2 * M)).mono'
      ((hD_cont.comp continuous_add).sub continuous_fst).aestronglyMeasurable
      (hae.mono fun p hp ↦ ?_)
    linarith [norm_sub_le (f p) p.1, norm_mmseDenoiser_le P hS hX (p.1 + p.2), hXbound p.1 hp]
  calc TauCeti.wassersteinEDist 2 (mmsePushforward P S_tilde μ) μ
      ≤ eLpNorm (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          edist z.1 z.2) 2 π := TauCeti.wassersteinEDist_le hπ 2
    _ = eLpNorm (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          edist (f p) p.1) 2 γ := by
        rw [eLpNorm_map_measure continuous_edist.aestronglyMeasurable
          (hf_meas.prodMk measurable_fst).aemeasurable]; rfl
    _ = eLpNorm (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          f p - p.1) 2 γ :=
        eLpNorm_edist_eq_eLpNorm_sub (by norm_num) (by norm_num)
          (continuous_edist.measurable.comp (hf_meas.prodMk measurable_fst)).aestronglyMeasurable
          hmem.aestronglyMeasurable
    _ = ENNReal.ofReal (Real.sqrt (mmseRisk P S_tilde μ (mmseDenoiser P S_tilde μ))) := by
        rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq hmem, mmseRisk_def]
    _ ≤ ENNReal.ofReal (Real.sqrt (lambdaMax S_tilde * (r : ℝ))) :=
        ENNReal.ofReal_le_ofReal
          (Real.sqrt_le_sqrt (mmseRisk_mmseDenoiser_le_lambdaMax_mul_rank hP hS hr hX hV))

/-- Wasserstein-2 bound between the denoised output law `μ̂_mmse` and the prior `μ`:
`W_2(μ̂_mmse, μ) ≤ √(λ_max(S_tilde) * r)`. -/
theorem wassersteinEDist_mmsePushforward_self_le {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hP : IsOrthonormalCols P) (hS : S_tilde.PosDef)
    (hr : 0 < r) {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hX : SupportsInCompact X M μ) (hV : SupportedInV P μ) :
    (TauCeti.wassersteinEDist 2 (mmsePushforward P S_tilde μ) μ).toReal ≤
      Real.sqrt (lambdaMax S_tilde * (r : ℝ)) := by
  have hle := wassersteinEDist_mmsePushforward_self_le_ennreal hP hS hr hX hV
  simpa [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- **Theorem 4.4(iii)** (`thm:lipDmmseW2`, item (iii)):
for `p ∈ [1, 2]`, `W_p(μ̂_mmse, ν̂_mmse) ≤ 2 √(λ_max(S_tilde) r) + W_p(μ, ν)`. -/
theorem thm_lipDmmseW2_claim3 {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hP : IsOrthonormalCols P) (hS : S_tilde.PosDef)
    (hr : 0 < r) {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hXμ : SupportsInCompact X M μ) (hXν : SupportsInCompact X M ν)
    (hVμ : SupportedInV P μ) (hVν : SupportedInV P ν)
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (mmsePushforward P S_tilde μ) (mmsePushforward P S_tilde ν)).toReal ≤
      2 * Real.sqrt (lambdaMax S_tilde * (r : ℝ)) +
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal := by
  have : IsProbabilityMeasure (mmsePushforward P S_tilde μ) :=
    isProbabilityMeasure_mmsePushforward P hS hXμ
  have : IsProbabilityMeasure (mmsePushforward P S_tilde ν) :=
    isProbabilityMeasure_mmsePushforward P hS hXν
  have hp1_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
  have hp2_enn : ENNReal.ofReal p ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp2
  have hd : Measurable fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      edist z.1 z.2 := continuous_edist.measurable
  have htri1 := TauCeti.wassersteinEDist_triangle hd hp1_enn
    (mmsePushforward P S_tilde μ) μ (mmsePushforward P S_tilde ν)
  have htri2 := TauCeti.wassersteinEDist_triangle hd hp1_enn μ ν (mmsePushforward P S_tilde ν)
  have hμ_self : TauCeti.wassersteinEDist (ENNReal.ofReal p) (mmsePushforward P S_tilde μ) μ ≤
      ENNReal.ofReal (Real.sqrt (lambdaMax S_tilde * (r : ℝ))) :=
    le_trans (TauCeti.wassersteinEDist_mono_exponent hp2_enn _ _)
      (wassersteinEDist_mmsePushforward_self_le_ennreal hP hS hr hXμ hVμ)
  have hν_self : TauCeti.wassersteinEDist (ENNReal.ofReal p) ν (mmsePushforward P S_tilde ν) ≤
      ENNReal.ofReal (Real.sqrt (lambdaMax S_tilde * (r : ℝ))) := by
    rw [TauCeti.wassersteinEDist_comm hd]
    exact le_trans (TauCeti.wassersteinEDist_mono_exponent hp2_enn _ _)
      (wassersteinEDist_mmsePushforward_self_le_ennreal hP hS hr hXν hVν)
  have hW_ne : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ≠ ⊤ :=
    wassersteinEDist_ne_top_of_supportsInCompact hXμ hXν (ENNReal.ofReal p)
  have hall_enn : TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (mmsePushforward P S_tilde μ) (mmsePushforward P S_tilde ν) ≤
      ENNReal.ofReal (Real.sqrt (lambdaMax S_tilde * (r : ℝ))) +
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν +
          ENNReal.ofReal (Real.sqrt (lambdaMax S_tilde * (r : ℝ)))) := by
    calc _ ≤ _ := htri1
      _ ≤ _ := by gcongr; exact le_trans htri2 (by gcongr)
  have hne_rhs : ENNReal.ofReal (Real.sqrt (lambdaMax S_tilde * (r : ℝ))) +
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν +
        ENNReal.ofReal (Real.sqrt (lambdaMax S_tilde * (r : ℝ)))) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.add_ne_top.mpr ⟨hW_ne, ENNReal.ofReal_ne_top⟩⟩
  have hreal := ENNReal.toReal_mono hne_rhs hall_enn
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.mpr ⟨hW_ne, ENNReal.ofReal_ne_top⟩),
      ENNReal.toReal_add hW_ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hreal
  linarith

end Theorem4_4

/-! ### 3. Corollary 4.6 (`cor:lipDmmseempiricalW2`): Empirical Prior Stability -/

section Corollary4_6

private abbrev empM {n N : ℕ} [Nonempty (Fin N)]
    (xs : Fin N → EuclideanSpace ℝ (Fin n)) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (TauCeti.Probability.empiricalMeasureOfFintype xs : Measure (EuclideanSpace ℝ (Fin n)))

private lemma lt_of_ofReal_le_lt {a s : ℝ} {d : ℝ≥0∞}
    (hlo : ENNReal.ofReal a ≤ d) (hhi : d < ENNReal.ofReal s) : a < s := by
  have hlt : ENNReal.ofReal a < ENNReal.ofReal s := lt_of_le_of_lt hlo hhi
  have hs_pos : 0 < s := by
    by_contra hs; rw [ENNReal.ofReal_of_nonpos (not_lt.mp hs)] at hlt; exact not_lt_zero hlt
  exact (ENNReal.ofReal_lt_ofReal_iff hs_pos).mp hlt

private lemma diam_pos_of_measureMinkowskiDim_pos {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ)
    (hpos : 0 < MeasureTheory.measureMinkowskiDim μ) : 0 < Metric.diam X := by
  obtain ⟨hXcomp, _, _, hμX⟩ := (supportsInCompact_iff X M μ).mp hX
  by_contra hle
  have hdiam0 : Metric.diam X = 0 := le_antisymm (not_lt.mp hle) Metric.diam_nonneg
  obtain ⟨x₀, hx₀⟩ : X.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; simp [h] at hμX
  have hcompl : μ ({x₀} : Set (EuclideanSpace ℝ (Fin n)))ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr fun x hx ↦
      dist_le_zero.mp (hdiam0 ▸ Metric.dist_le_diam_of_mem hXcomp.isBounded hx hx₀)) hμX
  have hμ_dirac : μ = Measure.dirac x₀ := by
    ext s hs; by_cases hx : x₀ ∈ s
    · rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem hx, Pi.one_apply]
      have hsc : μ sᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr
        (Set.singleton_subset_iff.mpr hx)) hcompl
      have hsum := measure_add_measure_compl hs (μ := μ)
      rw [hsc, add_zero, measure_univ] at hsum; exact hsum
    · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem hx]
      exact measure_mono_null (Set.subset_compl_singleton_iff.mpr hx) hcompl
  rw [hμ_dirac, MeasureTheory.measureMinkowskiDim_dirac] at hpos; exact lt_irrefl 0 hpos

private lemma ae_forall_mem_support_pi {n N : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] :
    ∀ᵐ xs ∂(Measure.pi fun _ : Fin N ↦ μ), ∀ j : Fin N, xs j ∈ μ.support := by
  rw [ae_all_iff]; intro j
  rw [ae_iff, show {xs : Fin N → EuclideanSpace ℝ (Fin n) | ¬ xs j ∈ μ.support} =
      Function.eval j ⁻¹' (μ.support)ᶜ from rfl,
    ← Measure.map_apply (measurable_pi_apply j) Measure.isClosed_support.measurableSet.compl,
    (MeasureTheory.measurePreserving_eval _ j).map_eq]
  exact Measure.measure_compl_support

private lemma empM_compl_eq_zero {n N : ℕ} [Nonempty (Fin N)]
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    {xs : Fin N → EuclideanSpace ℝ (Fin n)} (hxs : ∀ j, xs j ∈ S) : empM xs Sᶜ = 0 := by
  rw [empM, TauCeti.Probability.empiricalMeasureOfFintype_apply hS.compl]
  have hzero : ∀ j : Fin N, Sᶜ.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (xs j) = 0 :=
    fun j ↦ Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hxs j)) _
  simp [hzero]

private lemma supportsInCompact_empM {n N : ℕ} [Nonempty (Fin N)]
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hX : SupportsInCompact X M μ) {xs : Fin N → EuclideanSpace ℝ (Fin n)}
    (hxs : ∀ j, xs j ∈ μ.support) : SupportsInCompact X M (empM xs) := by
  obtain ⟨hXcomp, hMpos, hXbound, _⟩ := (supportsInCompact_iff X M μ).mp hX
  exact (supportsInCompact_iff _ _ _).mpr ⟨hXcomp, hMpos, hXbound,
    empM_compl_eq_zero hXcomp.isClosed.measurableSet fun j ↦ hX.support_subset (hxs j)⟩

private lemma supportsInCompact_closedBall_empM {n N : ℕ} [Nonempty (Fin N)]
    {R : ℝ} (hR : 0 < R) {xs : Fin N → EuclideanSpace ℝ (Fin n)} (hxs : ∀ j, ‖xs j‖ ≤ R) :
    SupportsInCompact (Metric.closedBall 0 R) R (empM xs) :=
  (supportsInCompact_iff _ _ _).mpr ⟨isCompact_closedBall 0 R, hR,
    fun x hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx,
    empM_compl_eq_zero (isCompact_closedBall 0 R).isClosed.measurableSet
      fun j ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hxs j⟩

private lemma exists_ball_supportsInCompact_empM {n N : ℕ} [Nonempty (Fin N)]
    (xs : Fin N → EuclideanSpace ℝ (Fin n)) :
    ∃ R > 0, SupportsInCompact (Metric.closedBall 0 R) R (empM xs) := by
  set R := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖xs j‖) + 1
  have hR : 0 < R := by
    have j₀ : Fin N := Classical.arbitrary (Fin N)
    linarith [norm_nonneg (xs j₀), Finset.le_sup' (f := fun j ↦ ‖xs j‖) (Finset.mem_univ j₀)]
  exact ⟨R, hR, supportsInCompact_closedBall_empM hR fun j ↦ by
    linarith [Finset.le_sup' (f := fun j ↦ ‖xs j‖) (Finset.mem_univ j)]⟩

private lemma supportedInV_empM {n r N : ℕ} [Nonempty (Fin N)]
    {P : Matrix (Fin n) (Fin r) ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hV : SupportedInV P μ) {xs : Fin N → EuclideanSpace ℝ (Fin n)}
    (hxs : ∀ j, xs j ∈ μ.support) : SupportedInV P (empM xs) := by
  have hsupp : (empM xs).support ⊆ μ.support := fun y hy ↦ by
    by_contra hy_not
    exact (Measure.notMem_support_iff_exists.mpr ⟨(μ.support)ᶜ,
      Measure.isClosed_support.isOpen_compl.mem_nhds hy_not,
      empM_compl_eq_zero Measure.isClosed_support.measurableSet hxs⟩) hy
  exact (supportedInV_iff _ _).mpr (Set.Subset.trans (convexHull_mono hsupp)
    ((supportedInV_iff P μ).mp hV))

private lemma wassersteinEDist_empM_le_edist {n N : ℕ} [Nonempty (Fin N)]
    {p : ℝ≥0∞} (xs ys : Fin N → EuclideanSpace ℝ (Fin n)) :
    TauCeti.wassersteinEDist p (empM xs) (empM ys) ≤ edist xs ys := by
  set uN : Measure (Fin N) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin N))
  have : IsProbabilityMeasure uN :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hπ : TauCeti.IsCoupling (uN.map fun j ↦ (xs j, ys j)) (empM xs) (empM ys) :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable
      (measurable_of_finite xs).aemeasurable (measurable_of_finite ys).aemeasurable
      (TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn xs).symm
      (TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn ys).symm
  calc TauCeti.wassersteinEDist p (empM xs) (empM ys)
      ≤ eLpNorm (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          edist z.1 z.2) p (uN.map fun j ↦ (xs j, ys j)) := TauCeti.wassersteinEDist_le hπ p
    _ = eLpNorm (fun j : Fin N ↦ edist (xs j) (ys j)) p uN := by
        rw [eLpNorm_map_measure continuous_edist.aestronglyMeasurable
          (measurable_of_finite _).aemeasurable]; rfl
    _ ≤ edist xs ys :=
        eLpNorm_ennreal_le_const_of_ae_le (measurable_of_finite _).aestronglyMeasurable
          (Filter.Eventually.of_forall fun j ↦ edist_le_pi_edist xs ys j)

private lemma continuous_wassersteinEDist_empM {n N : ℕ} [Nonempty (Fin N)]
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) {p : ℝ} (hp1 : 1 ≤ p) :
    Continuous fun xs : Fin N → EuclideanSpace ℝ (Fin n) ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (empM xs)).toReal := by
  obtain ⟨_, hMpos, hXbound, hμX⟩ := (supportsInCompact_iff X M μ).mp hX
  have hp1_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
  have hd : Measurable fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      edist z.1 z.2 := continuous_edist.measurable
  have hne_emp : ∀ xs : Fin N → EuclideanSpace ℝ (Fin n),
      TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (empM xs) ≠ ⊤ := fun xs ↦ by
    obtain ⟨R₀, _, hxsB₀⟩ := exists_ball_supportsInCompact_empM xs
    set R := max M R₀; have hR : 0 < R := lt_of_lt_of_le hMpos (le_max_left M R₀)
    refine wassersteinEDist_ne_top_of_supportsInCompact
      ((supportsInCompact_iff _ _ _).mpr ⟨isCompact_closedBall 0 R, hR,
        fun x hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx,
        measure_mono_null (Set.compl_subset_compl.mpr fun x hx ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact le_trans (hXbound x hx) (le_max_left M R₀)) hμX⟩)
      ((supportsInCompact_iff _ _ _).mpr ⟨isCompact_closedBall 0 R, hR,
        fun x hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx,
        measure_mono_null (Set.compl_subset_compl.mpr
          (Metric.closedBall_subset_closedBall (le_max_right M R₀)))
          ((supportsInCompact_iff _ _ _).mp hxsB₀).2.2.2⟩) _
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun xs ys ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
  have hstep : ∀ a b : Fin N → EuclideanSpace ℝ (Fin n),
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (empM a)).toReal -
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (empM b)).toReal ≤ dist a b := fun a b ↦ by
    have hba := wassersteinEDist_empM_le_edist (p := ENNReal.ofReal p) b a
    rw [edist_comm, edist_dist] at hba
    have hle : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (empM a) ≤
        TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (empM b) + ENNReal.ofReal (dist a b) :=
      le_trans (TauCeti.wassersteinEDist_triangle hd hp1_enn μ (empM b) (empM a)) (by gcongr)
    have hreal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hne_emp b, ENNReal.ofReal_ne_top⟩) hle
    rw [ENNReal.toReal_add (hne_emp b) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal dist_nonneg] at hreal; linarith
  exact ⟨hstep xs ys, by rw [dist_comm]; exact hstep ys xs⟩

private lemma integrable_wassersteinEDist_empM {n N : ℕ} [Nonempty (Fin N)]
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) {p : ℝ} (hp1 : 1 ≤ p) :
    Integrable (fun xs : Fin N → EuclideanSpace ℝ (Fin n) ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (empM xs)).toReal)
      (Measure.pi fun _ : Fin N ↦ μ) := by
  obtain ⟨_, hMpos, _, _⟩ := (supportsInCompact_iff X M μ).mp hX
  refine Integrable.mono' (integrable_const (2 * M))
    (continuous_wassersteinEDist_empM (N := N) hX hp1).aestronglyMeasurable ?_
  filter_upwards [ae_forall_mem_support_pi (N := N) (μ := μ)] with xs hxs
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (wassersteinEDist_le_two_mul_of_supportsInCompact hX (supportsInCompact_empM hX hxs)
      (ENNReal.ofReal p))
  rwa [ENNReal.toReal_ofReal (by linarith)] at hreal

/-- **Corollary 4.6(i)** (`cor:lipDmmseempiricalW2`, item (i)):
expected error of the empirical MMSE denoiser mean under Minkowski dimension `2 ≤ d_M(μ) < s`. -/
theorem cor_lipDmmseempiricalW2_claim1 {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hP : IsOrthonormalCols P) (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hX : SupportsInCompact X M μ) (hV : SupportedInV P μ)
    {s : ℝ} (hdim_lo : ENNReal.ofReal 2 ≤ MeasureTheory.measureMinkowskiDim μ)
    (hdim_hi : MeasureTheory.measureMinkowskiDim μ < ENNReal.ofReal s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (hN : 0 < N),
      have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
      ∫ xs : Fin N → EuclideanSpace ℝ (Fin n),
          ‖(∫ p, mmseDenoiser P S_tilde μ (p.1 + p.2) ∂(μ.prod (noiseMeasure P S_tilde))) -
            (∫ p, mmseDenoiser P S_tilde
                (TauCeti.Probability.empiricalMeasureOfFintype xs :
                  Measure (EuclideanSpace ℝ (Fin n))) (p.1 + p.2)
              ∂((TauCeti.Probability.empiricalMeasureOfFintype xs :
                  Measure (EuclideanSpace ℝ (Fin n))).prod (noiseMeasure P S_tilde)))‖
        ∂(Measure.pi fun _ : Fin N ↦ μ) ≤
        C * Metric.diam X * (N : ℝ) ^ (-(1 / s)) := by
  obtain ⟨hXcomp, _, _, hμX⟩ := (supportsInCompact_iff X M μ).mp hX
  have hD_pos : 0 < Metric.diam X :=
    diam_pos_of_measureMinkowskiDim_pos hX (lt_of_lt_of_le (by norm_num) hdim_lo)
  obtain ⟨C, hC_pos, hrate⟩ :=
    MeasureTheory.exists_const_integral_wassersteinEDist_empiricalMeasureOfFintype_le
      (fun u hu v hv ↦ Metric.dist_le_diam_of_mem hXcomp.isBounded hu hv) hD_pos hμX
      (le_refl (1 : ℝ)) (by simpa using lt_of_ofReal_le_lt hdim_lo hdim_hi) hdim_hi
  refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
  dsimp only; have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩; set PN := Measure.pi fun _ : Fin N ↦ μ
  have hW_int := integrable_wassersteinEDist_empM (N := N) hX (le_refl (1 : ℝ))
  have hae_eq : ∀ᵐ xs ∂PN,
      ‖(∫ x, x ∂μ) - ((Fintype.card (Fin N) : ℝ)⁻¹ • ∑ j : Fin N, xs j)‖ =
      ‖(∫ p, mmseDenoiser P S_tilde μ (p.1 + p.2) ∂(μ.prod (noiseMeasure P S_tilde))) -
        (∫ p, mmseDenoiser P S_tilde (empM xs) (p.1 + p.2)
          ∂((empM xs).prod (noiseMeasure P S_tilde)))‖ := by
    filter_upwards [ae_forall_mem_support_pi (N := N) (μ := μ)] with xs hxs
    rw [integral_mmseDenoiser_add_noise_eq hP hS hX hV,
      integral_mmseDenoiser_add_noise_eq hP hS (supportsInCompact_empM hX hxs)
        (supportedInV_empM hV hxs),
      TauCeti.Probability.integral_empiricalMeasureOfFintype (f := fun y ↦ y)
        continuous_id.stronglyMeasurable]
  have hcont_rhs : Continuous fun xs : Fin N → EuclideanSpace ℝ (Fin n) ↦
      ‖(∫ x, x ∂μ) - ((Fintype.card (Fin N) : ℝ)⁻¹ • ∑ j : Fin N, xs j)‖ := by fun_prop
  have hbound : ∀ᵐ xs ∂PN,
      ‖(∫ p, mmseDenoiser P S_tilde μ (p.1 + p.2) ∂(μ.prod (noiseMeasure P S_tilde))) -
        (∫ p, mmseDenoiser P S_tilde (empM xs) (p.1 + p.2)
          ∂((empM xs).prod (noiseMeasure P S_tilde)))‖ ≤
      (TauCeti.wassersteinEDist (ENNReal.ofReal 1) μ (empM xs)).toReal := by
    filter_upwards [ae_forall_mem_support_pi (N := N) (μ := μ)] with xs hxs
    rw [ENNReal.ofReal_one]
    exact thm_lipDmmseW2_claim1 hP hS hX (supportsInCompact_empM hX hxs) hV
      (supportedInV_empM hV hxs)
  have hf_int : Integrable (fun xs : Fin N → EuclideanSpace ℝ (Fin n) ↦
      ‖(∫ p, mmseDenoiser P S_tilde μ (p.1 + p.2) ∂(μ.prod (noiseMeasure P S_tilde))) -
        (∫ p, mmseDenoiser P S_tilde (empM xs) (p.1 + p.2)
          ∂((empM xs).prod (noiseMeasure P S_tilde)))‖) PN :=
    Integrable.mono' hW_int (hcont_rhs.aestronglyMeasurable.congr hae_eq)
      (hbound.mono fun xs hxs ↦ by rwa [Real.norm_of_nonneg (norm_nonneg _)])
  exact le_trans (integral_mono_ae hf_int hW_int hbound) (hrate N hN)

private lemma continuous_mmseDenoiser_empM_uncurry {n r N : ℕ} [Nonempty (Fin N)]
    (P : Matrix (Fin n) (Fin r) ℝ) (S_tilde : Matrix (Fin r) (Fin r) ℝ) :
    Continuous fun q : (Fin N → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
      mmseDenoiser P S_tilde (empM q.1) q.2 := by
  have hfun : (fun q : (Fin N → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
      mmseDenoiser P S_tilde (empM q.1) q.2) =
      fun q ↦ (∑ i : Fin N, gaussianKernel P S_tilde (q.2 - q.1 i))⁻¹ •
        ∑ i : Fin N, gaussianKernel P S_tilde (q.2 - q.1 i) • q.1 i := by
    funext q; exact mmseDenoiser_empirical P S_tilde q.1 q.2
  rw [hfun]
  have hk_cont : ∀ i : Fin N,
      Continuous fun q : (Fin N → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
        gaussianKernel P S_tilde (q.2 - q.1 i) := fun i ↦
    (continuous_gaussianKernel P S_tilde).comp
      (continuous_snd.sub ((continuous_apply i).comp continuous_fst))
  refine (Continuous.inv₀ (by fun_prop) fun q ↦ ne_of_gt
    (Finset.sum_pos (fun i _ ↦ gaussianKernel_pos P S_tilde _) Finset.univ_nonempty)).smul
    (by fun_prop)

/-- **Corollary 4.6(ii)** (`cor:lipDmmseempiricalW2`, item (ii)):
expected error of the empirical MMSE risk under Minkowski dimension `4 ≤ d_M(μ) < s`. -/
theorem cor_lipDmmseempiricalW2_claim2 {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hP : IsOrthonormalCols P) (hS : S_tilde.PosDef)
    (hr : 0 < r) {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hX : SupportsInCompact X M μ) (hV : SupportedInV P μ)
    {s : ℝ} (hdim_lo : ENNReal.ofReal 4 ≤ MeasureTheory.measureMinkowskiDim μ)
    (hdim_hi : MeasureTheory.measureMinkowskiDim μ < ENNReal.ofReal s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (hN : 0 < N),
      have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
      ∫ xs : Fin N → EuclideanSpace ℝ (Fin n),
          |mmseRisk P S_tilde μ (mmseDenoiser P S_tilde μ) -
            mmseRisk P S_tilde
              (TauCeti.Probability.empiricalMeasureOfFintype xs :
                Measure (EuclideanSpace ℝ (Fin n)))
              (mmseDenoiser P S_tilde
                (TauCeti.Probability.empiricalMeasureOfFintype xs :
                  Measure (EuclideanSpace ℝ (Fin n))))|
        ∂(Measure.pi fun _ : Fin N ↦ μ) ≤
        C * Real.sqrt (lambdaMax S_tilde * (r : ℝ)) * (1 + M ^ 2 / lambdaMin S_tilde) *
          Metric.diam X * (N : ℝ) ^ (-(1 / s)) := by
  have : IsProbabilityMeasure (noiseMeasure P S_tilde) := isProbabilityMeasure_noiseMeasure _ _
  obtain ⟨hXcomp, _, _, hμX⟩ := (supportsInCompact_iff X M μ).mp hX
  have h4_lt_s : 2 * (2 : ℝ) < s := by linarith [lt_of_ofReal_le_lt hdim_lo hdim_hi]
  have hD_pos : 0 < Metric.diam X :=
    diam_pos_of_measureMinkowskiDim_pos hX (lt_of_lt_of_le (by norm_num) hdim_lo)
  obtain ⟨C₀, hC₀_pos, hrate⟩ :=
    MeasureTheory.exists_const_integral_wassersteinEDist_empiricalMeasureOfFintype_le
      (fun u hu v hv ↦ Metric.dist_le_diam_of_mem hXcomp.isBounded hu hv) hD_pos hμX
      (by norm_num : (1 : ℝ) ≤ 2) h4_lt_s hdim_hi
  refine ⟨2 * C₀, by positivity, fun N hN ↦ ?_⟩
  dsimp only; have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  set PN := Measure.pi fun _ : Fin N ↦ μ
  set K_const : ℝ :=
    2 * Real.sqrt (lambdaMax S_tilde * (r : ℝ)) * (1 + M ^ 2 / lambdaMin S_tilde)
  have hK_nn : 0 ≤ K_const :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
      (add_nonneg zero_le_one (div_nonneg (sq_nonneg M) (le_of_lt (lambdaMin_pos hS hr))))
  have hW_int := integrable_wassersteinEDist_empM (N := N) hX (by norm_num : (1 : ℝ) ≤ 2)
  have hrisk_meas : StronglyMeasurable fun xs : Fin N → EuclideanSpace ℝ (Fin n) ↦
      mmseRisk P S_tilde (empM xs) (mmseDenoiser P S_tilde (empM xs)) := by
    have heq : (fun xs : Fin N → EuclideanSpace ℝ (Fin n) ↦
        mmseRisk P S_tilde (empM xs) (mmseDenoiser P S_tilde (empM xs))) =
        fun xs ↦ (Fintype.card (Fin N) : ℝ)⁻¹ * ∑ j : Fin N, ∫ υ,
            ‖mmseDenoiser P S_tilde (empM xs) (xs j + υ) - xs j‖ ^ 2
            ∂(noiseMeasure P S_tilde) := by
      funext xs
      obtain ⟨R, _, hxsB⟩ := exists_ball_supportsInCompact_empM xs
      have hD_cont := continuous_mmseDenoiser P hS hxsB
      have hint_prod : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ‖mmseDenoiser P S_tilde (empM xs) (p.1 + p.2) - p.1‖ ^ 2)
          ((empM xs).prod (noiseMeasure P S_tilde)) := by
        refine Integrable.mono' (integrable_const ((2 * R) ^ 2))
          (((hD_cont.comp continuous_add).sub continuous_fst).norm.pow 2).aestronglyMeasurable
          ((Measure.quasiMeasurePreserving_fst.ae (ae_mem_compact hxsB)).mono fun p hp ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hpR : ‖p.1‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
        exact pow_le_pow_left₀ (norm_nonneg _) (by
          linarith [norm_sub_le (mmseDenoiser P S_tilde (empM xs) (p.1 + p.2)) p.1,
            norm_mmseDenoiser_le P hS hxsB (p.1 + p.2)]) 2
      rw [mmseRisk_def, integral_prod _ hint_prod]
      have hinner_meas : StronglyMeasurable fun x : EuclideanSpace ℝ (Fin n) ↦
          ∫ υ, ‖mmseDenoiser P S_tilde (empM xs) (x + υ) - x‖ ^ 2 ∂(noiseMeasure P S_tilde) :=
        (((hD_cont.comp continuous_add).sub continuous_fst).norm.pow 2).stronglyMeasurable
          |>.integral_prod_right'
      rw [empM, TauCeti.Probability.integral_empiricalMeasureOfFintype (κ := Fin N) hinner_meas,
        smul_eq_mul]
    rw [heq]
    have hsum : StronglyMeasurable fun xs : Fin N → EuclideanSpace ℝ (Fin n) ↦
        ∑ j : Fin N, ∫ υ, ‖mmseDenoiser P S_tilde (empM xs) (xs j + υ) - xs j‖ ^ 2
          ∂(noiseMeasure P S_tilde) :=
      Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (((((continuous_mmseDenoiser_empM_uncurry (N := N) P S_tilde).comp
          (continuous_fst.prodMk (((continuous_apply j).comp continuous_fst).add continuous_snd)))
          |>.sub ((continuous_apply j).comp continuous_fst)).norm).pow 2).stronglyMeasurable
          |>.integral_prod_right' (ν := noiseMeasure P S_tilde)
    exact hsum.const_mul _
  have hbound : ∀ᵐ xs ∂PN,
      |mmseRisk P S_tilde μ (mmseDenoiser P S_tilde μ) -
        mmseRisk P S_tilde (empM xs) (mmseDenoiser P S_tilde (empM xs))| ≤
      K_const * (TauCeti.wassersteinEDist (ENNReal.ofReal 2) μ (empM xs)).toReal := by
    filter_upwards [ae_forall_mem_support_pi (N := N) (μ := μ)] with xs hxs
    rw [ENNReal.ofReal_ofNat]
    exact thm_lipDmmseW2_claim2 hP hS hr hX (supportsInCompact_empM hX hxs) hV
      (supportedInV_empM hV hxs)
  have hf_int : Integrable (fun xs : Fin N → EuclideanSpace ℝ (Fin n) ↦
      |mmseRisk P S_tilde μ (mmseDenoiser P S_tilde μ) -
        mmseRisk P S_tilde (empM xs) (mmseDenoiser P S_tilde (empM xs))|) PN :=
    Integrable.mono' (hW_int.const_mul K_const)
      ((stronglyMeasurable_const.sub hrisk_meas).norm).aestronglyMeasurable
      (hbound.mono fun xs hxs ↦ by rwa [Real.norm_of_nonneg (abs_nonneg _)])
  calc ∫ xs : Fin N → EuclideanSpace ℝ (Fin n),
          |mmseRisk P S_tilde μ (mmseDenoiser P S_tilde μ) -
            mmseRisk P S_tilde (empM xs) (mmseDenoiser P S_tilde (empM xs))| ∂PN
      ≤ ∫ xs : Fin N → EuclideanSpace ℝ (Fin n),
          K_const * (TauCeti.wassersteinEDist (ENNReal.ofReal 2) μ (empM xs)).toReal ∂PN :=
        integral_mono_ae hf_int (hW_int.const_mul K_const) hbound
    _ = K_const * ∫ xs : Fin N → EuclideanSpace ℝ (Fin n),
          (TauCeti.wassersteinEDist (ENNReal.ofReal 2) μ (empM xs)).toReal ∂PN :=
        integral_const_mul _ _
    _ ≤ K_const * (C₀ * Metric.diam X * (N : ℝ) ^ (-(1 / s))) :=
        mul_le_mul_of_nonneg_left (hrate N hN) hK_nn
    _ = (2 * C₀) * Real.sqrt (lambdaMax S_tilde * (r : ℝ)) * (1 + M ^ 2 / lambdaMin S_tilde) *
          Metric.diam X * (N : ℝ) ^ (-(1 / s)) := by simp only [K_const]; ring

private lemma supportsInCompact_mmsePushforward {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    {S : Set (EuclideanSpace ℝ (Fin n))} {B R : ℝ} {ν : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure ν] (hSν : SupportsInCompact S B ν) (hBR : B ≤ R) :
    SupportsInCompact (Metric.closedBall 0 R) R (mmsePushforward P S_tilde ν) := by
  have hR : 0 < R := lt_of_lt_of_le ((supportsInCompact_iff S B ν).mp hSν).2.1 hBR
  refine (supportsInCompact_iff _ _ _).mpr ⟨isCompact_closedBall 0 R, hR,
    fun x hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx, ?_⟩
  have hmeas : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      mmseDenoiser P S_tilde ν (p.1 + p.2) :=
    (continuous_mmseDenoiser P hS hSν).measurable.comp measurable_add
  rw [mmsePushforward_def, Measure.map_apply hmeas
    (isCompact_closedBall 0 R).isClosed.measurableSet.compl]
  have hempty : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      mmseDenoiser P S_tilde ν (q.1 + q.2)) ⁻¹' (Metric.closedBall 0 R)ᶜ = ∅ := by
    ext q; simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
      Set.mem_empty_iff_false, iff_false, not_not]
    exact le_trans (norm_mmseDenoiser_le P hS hSν (q.1 + q.2)) hBR
  rw [hempty, measure_empty]

private lemma tendsto_sum_zero {α ι : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds 0)) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a t ha ih =>
    simpa [Finset.sum_insert ha] using (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_wassersteinEDist_mmsePushforward_empM {n r N : ℕ} [Nonempty (Fin N)]
    (P : Matrix (Fin n) (Fin r) ℝ) {S_tilde : Matrix (Fin r) (Fin r) ℝ}
    (hS : S_tilde.PosDef) {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hX : SupportsInCompact X M μ) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    Continuous fun xs : Fin N → EuclideanSpace ℝ (Fin n) ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (mmsePushforward P S_tilde μ) (mmsePushforward P S_tilde (empM xs))).toReal := by
  have : IsProbabilityMeasure (noiseMeasure P S_tilde) := isProbabilityMeasure_noiseMeasure _ _
  have : IsProbabilityMeasure (mmsePushforward P S_tilde μ) :=
    isProbabilityMeasure_mmsePushforward P hS hX
  have hp1_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
  have hp2_enn : ENNReal.ofReal p ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp2
  have hd : Measurable fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      edist z.1 z.2 := continuous_edist.measurable
  have hprob_emp : ∀ xs : Fin N → EuclideanSpace ℝ (Fin n),
      IsProbabilityMeasure (mmsePushforward P S_tilde (empM xs)) := fun xs ↦ by
    obtain ⟨_, _, hxsB⟩ := exists_ball_supportsInCompact_empM xs
    exact isProbabilityMeasure_mmsePushforward P hS hxsB
  have hne_pf : ∀ xs : Fin N → EuclideanSpace ℝ (Fin n),
      TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (mmsePushforward P S_tilde μ) (mmsePushforward P S_tilde (empM xs)) ≠ ⊤ := fun xs ↦ by
    obtain ⟨R, _, hxsB⟩ := exists_ball_supportsInCompact_empM xs; have := hprob_emp xs
    exact wassersteinEDist_ne_top_of_supportsInCompact
      (supportsInCompact_mmsePushforward P hS hX (le_max_left M R))
      (supportsInCompact_mmsePushforward P hS hxsB (le_max_right M R)) _
  set uN : Measure (Fin N) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin N))
  have : IsProbabilityMeasure uN :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hW_pair_le : ∀ xs ys : Fin N → EuclideanSpace ℝ (Fin n),
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
          (mmsePushforward P S_tilde (empM xs)) (mmsePushforward P S_tilde (empM ys))).toReal ≤
        Real.sqrt ((Fintype.card (Fin N) : ℝ)⁻¹ * ∑ j : Fin N, ∫ υ,
            ‖mmseDenoiser P S_tilde (empM xs) (xs j + υ) -
              mmseDenoiser P S_tilde (empM ys) (ys j + υ)‖ ^ 2
            ∂(noiseMeasure P S_tilde)) := fun xs ys ↦ by
    obtain ⟨Rx, _, hxsB⟩ := exists_ball_supportsInCompact_empM xs
    obtain ⟨Ry, _, hysB⟩ := exists_ball_supportsInCompact_empM ys
    have := hprob_emp xs; have := hprob_emp ys; set γ_u := uN.prod (noiseMeasure P S_tilde)
    let gx : Fin N × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun q ↦ mmseDenoiser P S_tilde (empM xs) (xs q.1 + q.2)
    let gy : Fin N × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun q ↦ mmseDenoiser P S_tilde (empM ys) (ys q.1 + q.2)
    have hgx_meas : Measurable gx := (continuous_mmseDenoiser P hS hxsB).measurable.comp
      (((measurable_of_finite xs).comp measurable_fst).add measurable_snd)
    have hgy_meas : Measurable gy := (continuous_mmseDenoiser P hS hysB).measurable.comp
      (((measurable_of_finite ys).comp measurable_fst).add measurable_snd)
    have hmap_pf : ∀ (zs : Fin N → EuclideanSpace ℝ (Fin n))
        (hD : Continuous (mmseDenoiser P S_tilde (empM zs))),
        γ_u.map (fun q ↦ mmseDenoiser P S_tilde (empM zs) (zs q.1 + q.2)) =
        mmsePushforward P S_tilde (empM zs) := fun zs hD ↦ by
      have hprod_map : (empM zs).prod (noiseMeasure P S_tilde) = γ_u.map (Prod.map zs id) := by
        rw [empM, TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn zs,
          ← Measure.map_id (μ := noiseMeasure P S_tilde)]
        exact Measure.map_prod_map uN (noiseMeasure P S_tilde)
          (measurable_of_finite zs) measurable_id
      have hadd_meas : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          mmseDenoiser P S_tilde (empM zs) (p.1 + p.2) := hD.measurable.comp measurable_add
      rw [mmsePushforward_def, hprod_map,
        Measure.map_map hadd_meas ((measurable_of_finite zs).prodMap measurable_id)]; rfl
    have hπ : TauCeti.IsCoupling (γ_u.map fun q ↦ (gx q, gy q))
        (mmsePushforward P S_tilde (empM xs)) (mmsePushforward P S_tilde (empM ys)) :=
      TauCeti.isCoupling_map_prodMk_of_aemeasurable hgx_meas.aemeasurable hgy_meas.aemeasurable
        (hmap_pf xs (continuous_mmseDenoiser P hS hxsB))
        (hmap_pf ys (continuous_mmseDenoiser P hS hysB))
    have hmem : MemLp (fun q ↦ gx q - gy q) 2 γ_u :=
      (memLp_const (Rx + Ry)).mono' (hgx_meas.sub hgy_meas).aestronglyMeasurable
        (Filter.Eventually.of_forall fun q ↦ le_trans (norm_sub_le _ _)
          (add_le_add (norm_mmseDenoiser_le P hS hxsB _) (norm_mmseDenoiser_le P hS hysB _)))
    have hle_enn : TauCeti.wassersteinEDist (ENNReal.ofReal p)
          (mmsePushforward P S_tilde (empM xs)) (mmsePushforward P S_tilde (empM ys)) ≤
        ENNReal.ofReal (Real.sqrt (∫ q, ‖gx q - gy q‖ ^ 2 ∂γ_u)) := by
      calc TauCeti.wassersteinEDist (ENNReal.ofReal p) _ _
          ≤ TauCeti.wassersteinEDist 2 _ _ := TauCeti.wassersteinEDist_mono_exponent hp2_enn _ _
        _ ≤ eLpNorm (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
              edist z.1 z.2) 2 (γ_u.map fun q ↦ (gx q, gy q)) :=
            TauCeti.wassersteinEDist_le hπ 2
        _ = eLpNorm (fun q ↦ edist (gx q) (gy q)) 2 γ_u := by
            rw [eLpNorm_map_measure continuous_edist.aestronglyMeasurable
              (hgx_meas.prodMk hgy_meas).aemeasurable]; rfl
        _ = eLpNorm (fun q ↦ gx q - gy q) 2 γ_u :=
            eLpNorm_edist_eq_eLpNorm_sub (by norm_num) (by norm_num)
              (hd.comp (hgx_meas.prodMk hgy_meas)).aestronglyMeasurable
              (hgx_meas.sub hgy_meas).aestronglyMeasurable
        _ = ENNReal.ofReal (Real.sqrt (∫ q, ‖gx q - gy q‖ ^ 2 ∂γ_u)) :=
            eLpNorm_two_eq_ofReal_sqrt_integral_sq hmem
    rw [integral_prod _ hmem.norm.integrable_sq,
      TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul] at hle_enn
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    rwa [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hreal
  rw [continuous_iff_continuousAt]; intro xs; rw [Metric.continuousAt_iff]; intro ε hε
  have h_tend : Filter.Tendsto (fun ys : Fin N → EuclideanSpace ℝ (Fin n) ↦
      Real.sqrt ((Fintype.card (Fin N) : ℝ)⁻¹ * ∑ j : Fin N, ∫ υ,
          ‖mmseDenoiser P S_tilde (empM xs) (xs j + υ) -
            mmseDenoiser P S_tilde (empM ys) (ys j + υ)‖ ^ 2
          ∂(noiseMeasure P S_tilde))) (nhds xs) (nhds 0) := by
    rw [show (0 : ℝ) = Real.sqrt ((Fintype.card (Fin N) : ℝ)⁻¹ * 0) by simp]
    refine (Real.continuous_sqrt.tendsto _).comp
      (tendsto_const_nhds.mul (tendsto_sum_zero Finset.univ _ fun j _ ↦ ?_))
    set R := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖xs i‖) + 1
    have hR : 0 < R := by
      linarith [norm_nonneg (xs j), Finset.le_sup' (f := fun i ↦ ‖xs i‖) (Finset.mem_univ j)]
    have hF_meas : ∀ᶠ ys in nhds xs, AEStronglyMeasurable (fun υ : EuclideanSpace ℝ (Fin n) ↦
        ‖mmseDenoiser P S_tilde (empM xs) (xs j + υ) -
          mmseDenoiser P S_tilde (empM ys) (ys j + υ)‖ ^ 2) (noiseMeasure P S_tilde) :=
      Filter.Eventually.of_forall fun ys ↦
        ((((continuous_mmseDenoiser_empM_uncurry (N := N) P S_tilde).comp
          (continuous_const.prodMk (continuous_const.add continuous_id))).sub
          ((continuous_mmseDenoiser_empM_uncurry (N := N) P S_tilde).comp
          (continuous_const.prodMk (continuous_const.add continuous_id)))).norm.pow 2
          |>.aestronglyMeasurable)
    have hF_bound : ∀ᶠ ys in nhds xs, ∀ᵐ υ ∂(noiseMeasure P S_tilde),
        ‖‖mmseDenoiser P S_tilde (empM xs) (xs j + υ) -
          mmseDenoiser P S_tilde (empM ys) (ys j + υ)‖ ^ 2‖ ≤ (2 * R) ^ 2 := by
      filter_upwards [Metric.ball_mem_nhds xs one_pos] with ys hys
      refine Filter.Eventually.of_forall fun υ ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hxsB := supportsInCompact_closedBall_empM (xs := xs) hR fun i ↦ by
        linarith [Finset.le_sup' (f := fun i ↦ ‖xs i‖) (Finset.mem_univ i)]
      have hysB := supportsInCompact_closedBall_empM (xs := ys) hR fun i ↦ by
        have hi : dist (ys i) (xs i) < 1 := lt_of_le_of_lt (dist_le_pi_dist ys xs i) hys
        rw [dist_eq_norm] at hi
        linarith [norm_sub_norm_le (ys i) (xs i),
          Finset.le_sup' (f := fun i ↦ ‖xs i‖) (Finset.mem_univ i)]
      exact pow_le_pow_left₀ (norm_nonneg _) (by
        linarith [norm_sub_le (mmseDenoiser P S_tilde (empM xs) (xs j + υ))
          (mmseDenoiser P S_tilde (empM ys) (ys j + υ)),
          norm_mmseDenoiser_le P hS hxsB (xs j + υ),
          norm_mmseDenoiser_le P hS hysB (ys j + υ)]) 2
    have hF_lim : ∀ᵐ υ ∂(noiseMeasure P S_tilde),
        Filter.Tendsto (fun ys : Fin N → EuclideanSpace ℝ (Fin n) ↦
          ‖mmseDenoiser P S_tilde (empM xs) (xs j + υ) -
            mmseDenoiser P S_tilde (empM ys) (ys j + υ)‖ ^ 2) (nhds xs) (nhds 0) :=
      Filter.Eventually.of_forall fun υ ↦ by
        have hcont : Continuous fun ys : Fin N → EuclideanSpace ℝ (Fin n) ↦
            ‖mmseDenoiser P S_tilde (empM xs) (xs j + υ) -
              mmseDenoiser P S_tilde (empM ys) (ys j + υ)‖ ^ 2 :=
          ((continuous_const.sub ((continuous_mmseDenoiser_empM_uncurry (N := N) P S_tilde).comp
            (continuous_id.prodMk ((continuous_apply j).add continuous_const)))).norm).pow 2
        simpa [sub_self] using hcont.tendsto xs
    simpa using tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (2 * R) ^ 2)
      hF_meas hF_bound (integrable_const _) hF_lim
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp h_tend ε hε
  refine ⟨δ, hδ, fun ys hys ↦ ?_⟩
  have hlt := hball hys
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hlt
  have hdist_le : |(TauCeti.wassersteinEDist (ENNReal.ofReal p) (mmsePushforward P S_tilde μ)
        (mmsePushforward P S_tilde (empM ys))).toReal -
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (mmsePushforward P S_tilde μ)
        (mmsePushforward P S_tilde (empM xs))).toReal| ≤
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (mmsePushforward P S_tilde (empM xs))
        (mmsePushforward P S_tilde (empM ys))).toReal := by
    have := hprob_emp xs; have := hprob_emp ys
    have hne_pair : TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (mmsePushforward P S_tilde (empM xs)) (mmsePushforward P S_tilde (empM ys)) ≠ ⊤ := by
      have htri := TauCeti.wassersteinEDist_triangle hd hp1_enn
        (mmsePushforward P S_tilde (empM xs)) (mmsePushforward P S_tilde μ)
        (mmsePushforward P S_tilde (empM ys))
      rw [TauCeti.wassersteinEDist_comm hd _ _ (mmsePushforward P S_tilde μ)] at htri
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hne_pf xs, hne_pf ys⟩) htri
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · have htri := TauCeti.wassersteinEDist_triangle hd hp1_enn (mmsePushforward P S_tilde μ)
        (mmsePushforward P S_tilde (empM xs)) (mmsePushforward P S_tilde (empM ys))
      have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne_pf xs, hne_pair⟩) htri
      rw [ENNReal.toReal_add (hne_pf xs) hne_pair] at hr; linarith
    · have htri := TauCeti.wassersteinEDist_triangle hd hp1_enn (mmsePushforward P S_tilde μ)
        (mmsePushforward P S_tilde (empM ys)) (mmsePushforward P S_tilde (empM xs))
      rw [TauCeti.wassersteinEDist_comm hd _ (mmsePushforward P S_tilde (empM ys))] at htri
      have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne_pf ys, hne_pair⟩) htri
      rw [ENNReal.toReal_add (hne_pf ys) hne_pair] at hr; linarith
  rw [Real.dist_eq]; exact lt_of_le_of_lt (le_trans hdist_le (hW_pair_le xs ys)) hlt

/-- **Corollary 4.6(iii)** (`cor:lipDmmseempiricalW2`, item (iii)):
expected Wasserstein-`p` error between the denoised output laws `μ̂_mmse` and `μ̂^N_mmse` for
`p ∈ [1, 2]` and `2p ≤ d_M(μ) < s`. -/
theorem cor_lipDmmseempiricalW2_claim3 {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hP : IsOrthonormalCols P) (hS : S_tilde.PosDef)
    (hr : 0 < r) {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hX : SupportsInCompact X M μ) (hV : SupportedInV P μ)
    {p s : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hdim_lo : ENNReal.ofReal (2 * p) ≤ MeasureTheory.measureMinkowskiDim μ)
    (hdim_hi : MeasureTheory.measureMinkowskiDim μ < ENNReal.ofReal s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (hN : 0 < N),
      have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
      ∫ xs : Fin N → EuclideanSpace ℝ (Fin n),
          (TauCeti.wassersteinEDist (ENNReal.ofReal p)
            (mmsePushforward P S_tilde μ)
            (mmsePushforward P S_tilde
              (TauCeti.Probability.empiricalMeasureOfFintype xs :
                Measure (EuclideanSpace ℝ (Fin n))))).toReal
        ∂(Measure.pi fun _ : Fin N ↦ μ) ≤
        2 * Real.sqrt (lambdaMax S_tilde * (r : ℝ)) +
          C * Metric.diam X * (N : ℝ) ^ (-(1 / s)) := by
  obtain ⟨hXcomp, _, _, hμX⟩ := (supportsInCompact_iff X M μ).mp hX
  have hD_pos : 0 < Metric.diam X := diam_pos_of_measureMinkowskiDim_pos hX
    (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by linarith)) hdim_lo)
  obtain ⟨C, hC_pos, hrate⟩ :=
    MeasureTheory.exists_const_integral_wassersteinEDist_empiricalMeasureOfFintype_le
      (fun u hu v hv ↦ Metric.dist_le_diam_of_mem hXcomp.isBounded hu hv) hD_pos hμX hp1
      (lt_of_ofReal_le_lt hdim_lo hdim_hi) hdim_hi
  refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
  dsimp only; have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩; set PN := Measure.pi fun _ : Fin N ↦ μ
  have hW_int := integrable_wassersteinEDist_empM (N := N) hX hp1
  have hbound : ∀ᵐ xs ∂PN, (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (mmsePushforward P S_tilde μ) (mmsePushforward P S_tilde (empM xs))).toReal ≤
      2 * Real.sqrt (lambdaMax S_tilde * (r : ℝ)) +
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (empM xs)).toReal := by
    filter_upwards [ae_forall_mem_support_pi (N := N) (μ := μ)] with xs hxs
    exact thm_lipDmmseW2_claim3 hP hS hr hX (supportsInCompact_empM hX hxs) hV
      (supportedInV_empM hV hxs) hp1 hp2
  have hf_int : Integrable (fun xs : Fin N → EuclideanSpace ℝ (Fin n) ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (mmsePushforward P S_tilde μ) (mmsePushforward P S_tilde (empM xs))).toReal) PN :=
    Integrable.mono' ((integrable_const _).add hW_int)
      (continuous_wassersteinEDist_mmsePushforward_empM (N := N) P hS hX hp1 hp2
        |>.aestronglyMeasurable)
      (hbound.mono fun xs hxs ↦ by rwa [Real.norm_of_nonneg ENNReal.toReal_nonneg])
  calc ∫ xs : Fin N → EuclideanSpace ℝ (Fin n),
          (TauCeti.wassersteinEDist (ENNReal.ofReal p)
            (mmsePushforward P S_tilde μ) (mmsePushforward P S_tilde (empM xs))).toReal ∂PN
      ≤ ∫ xs : Fin N → EuclideanSpace ℝ (Fin n),
          (2 * Real.sqrt (lambdaMax S_tilde * (r : ℝ)) +
            (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (empM xs)).toReal) ∂PN :=
        integral_mono_ae hf_int ((integrable_const _).add hW_int) hbound
    _ = 2 * Real.sqrt (lambdaMax S_tilde * (r : ℝ)) +
          ∫ xs : Fin N → EuclideanSpace ℝ (Fin n),
            (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (empM xs)).toReal ∂PN := by
        rw [integral_add (integrable_const _) hW_int, integral_const, probReal_univ, one_smul]
    _ ≤ 2 * Real.sqrt (lambdaMax S_tilde * (r : ℝ)) +
          C * Metric.diam X * (N : ℝ) ^ (-(1 / s)) := by gcongr; exact hrate N hN

end Corollary4_6

end

end Papers.arxiv_2607_29525

end
