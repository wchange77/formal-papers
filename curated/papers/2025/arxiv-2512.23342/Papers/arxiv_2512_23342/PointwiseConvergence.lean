module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mirza Karamehmedovic, Pierre Marechal, Martin Saebye Caroe, and Lara Baalbaki,
"Multi-resolution deconvolution", arXiv:2512.23342, https://arxiv.org/abs/2512.23342
(Inverse Problems, DOI: https://doi.org/10.1088/1361-6420/ae832b). Original paper copyright (c)
2025-2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Fourier.HausdorffYoungLp
public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Analysis.Fourier.LpSpace
public import Papers.arxiv_2512_23342.Defs
public import Papers.arxiv_2512_23342.WellDefinedness
public import TauCeti.Analysis.Distribution.WaveFrontSet.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Distribution.ComplexPairing
import TauCeti.Analysis.Distribution.Order
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.PositiveDefinite.FourierAtom

/-!
# Remark 1 Specializations and Pointwise Convergence (`Theorem 2`)

Formalization of Remark 1 (`C_c^∞`, `Lᵖ` via Hausdorff–Young, and `𝓔'` via Paley–Wiener–Schwartz
smoothness) and Theorem 2 (`\label{thm:convi}`) of Karamehmedović, Maréchal, Carøe, and Baalbaki
(*Multi-resolution deconvolution*, `arXiv:2512.23342`):

* **Remark 1 (concrete function and distribution classes satisfying Theorem 1)**:
  1. Smooth compactly supported mollifiers `φ ∈ C_c^∞(ℝⁿ)` (`ContDiff ℝ (⊤ : ℕ∞) φ` and
     `HasCompactSupport φ`) belong to `L¹(ℝⁿ) ∩ L²(ℝⁿ)` and satisfy both cases of Theorem 1.
  2. Kernels `γ ∈ Lᵖ(ℝⁿ)` (`1 ≤ p ≤ 2`) have Hausdorff–Young Fourier transform
     `MeasureTheory.fourierTransformLp (Euc n) p hp₂ γ ∈ L^{p'}(ℝⁿ)` (`1/p + 1/p' = 1`), hence
     a.e. strongly measurable and satisfying Case (2) of Theorem 1.
  3. Compactly supported distributions `T ∈ 𝓔'(ℝⁿ)` (`IsCompact (Distribution.dsupport T)`) have
     real-space smooth Fourier symbol `Papers.«arxiv-2512.23342».compactDistribFourier T ∈ C^∞(ℝⁿ)`
     (via smoothness of `Distribution.localFourier`), hence a.e. strongly measurable and satisfying
     Case (2) of Theorem 1.
* **Theorem 2 (`\label{thm:convi}`)**: pointwise convergence `lim_{α ↘ 0} R_{α,β} g (x) = f(x)`
  via dominated convergence (under the sharp support condition `∀ᵐ ξ, γ̂(ξ) = 0 → 𝓕 f ξ = 0` as
  well as `∀ᵐ ξ, γ̂(ξ) ≠ 0`, covering both bounded-`φ̂` / `L¹` admissible mollifiers and
  unbounded `φ̂ ∈ L²` with bounded `γ̂`), together with the explicit error integral bound.

## Main declarations

* `Papers.«arxiv-2512.23342».integrable_and_memLp_two_of_smooth_compactSupport`,
  `Papers.«arxiv-2512.23342».integrable_reconstructIntegrand_of_smooth_compactSupport`,
  `Papers.«arxiv-2512.23342».integrable_reconstructIntegrand_of_lp_kernel`,
  `Papers.«arxiv-2512.23342».contDiff_localFourier_top`,
  `Papers.«arxiv-2512.23342».compactDistribFourier`,
  `Papers.«arxiv-2512.23342».compactDistribFourier_eq_localFourier`,
  `Papers.«arxiv-2512.23342».compactDistribFourier_of_not_isCompact`,
  `Papers.«arxiv-2512.23342».contDiff_compactDistribFourier`,
  `Papers.«arxiv-2512.23342».integrable_reconstructIntegrand_of_compactDistrib`: Remark 1
  specializations for `C_c^∞(ℝⁿ)`, `Lᵖ(ℝⁿ)` (`1 ≤ p ≤ 2`), and `𝓔'(ℝⁿ)`.
* `Papers.«arxiv-2512.23342».tendsto_filter_mul_fourier`,
  `Papers.«arxiv-2512.23342».norm_sub_reconstructOp_le`,
  `Papers.«arxiv-2512.23342».tendsto_reconstructOp_pointwise_of_ker_zero`,
  `Papers.«arxiv-2512.23342».tendsto_reconstructOp_pointwise`,
  `Papers.«arxiv-2512.23342».tendsto_reconstructOp_pointwise_of_integrable`,
  `Papers.«arxiv-2512.23342».tendsto_reconstructOp_pointwise_of_memLp_two`,
  `Papers.«arxiv-2512.23342».tendsto_reconstructOp_pointwise_of_bdd_kernel`,
  `Papers.«arxiv-2512.23342».tendsto_reconstructOp_pointwise_of_integrable_fourier_data`:
  pointwise convergence `lim_{α ↘ 0} R_{α,β} g (x) = f(x)`.

## Source correspondence

* `main.tex`:
  - Remark 1 (special cases of Theorem 1):
    `Papers.«arxiv-2512.23342».integrable_and_memLp_two_of_smooth_compactSupport`,
    `Papers.«arxiv-2512.23342».integrable_reconstructIntegrand_of_smooth_compactSupport`,
    `Papers.«arxiv-2512.23342».integrable_reconstructIntegrand_of_lp_kernel`,
    `Papers.«arxiv-2512.23342».contDiff_localFourier_top`,
    `Papers.«arxiv-2512.23342».compactDistribFourier`,
    `Papers.«arxiv-2512.23342».compactDistribFourier_eq_localFourier`,
    `Papers.«arxiv-2512.23342».compactDistribFourier_of_not_isCompact`,
    `Papers.«arxiv-2512.23342».contDiff_compactDistribFourier`,
    `Papers.«arxiv-2512.23342».integrable_reconstructIntegrand_of_compactDistrib`.
  - Theorem 2 (`\label{thm:convi}`):
    `Papers.«arxiv-2512.23342».tendsto_filter_mul_fourier`,
    `Papers.«arxiv-2512.23342».norm_sub_reconstructOp_le`,
    `Papers.«arxiv-2512.23342».tendsto_reconstructOp_pointwise_of_ker_zero`,
    `Papers.«arxiv-2512.23342».tendsto_reconstructOp_pointwise`,
    `Papers.«arxiv-2512.23342».tendsto_reconstructOp_pointwise_of_integrable`,
    `Papers.«arxiv-2512.23342».tendsto_reconstructOp_pointwise_of_memLp_two`,
    `Papers.«arxiv-2512.23342».tendsto_reconstructOp_pointwise_of_bdd_kernel`,
    `Papers.«arxiv-2512.23342».tendsto_reconstructOp_pointwise_of_integrable_fourier_data`.

## Formalization notes

See `README.md#formalization-notes`, Item 3 (kernel Fourier zeros and Case (2) mollifier
continuity at `0` in Theorem 2) and `Papers/arxiv-2512.23342/ErrataCounterexamples.lean`
(`exists_theorem2_kernel_zeros_counterexample`,
`exists_theorem2_case2_discontinuous_mollifier_counterexample`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Module Real Set TopologicalSpace Topology
open scoped ComplexConjugate Distributions ENNReal FourierTransform RealInnerProductSpace

namespace Papers.arxiv_2512_23342

section Remark1SpecialCases

variable {n : ℕ}

/-- Every smooth compactly supported mollifier `φ ∈ C_c^∞(ℝⁿ)` belongs to `L¹(ℝⁿ) ∩ L²(ℝⁿ)`, and
its classical Fourier transform `𝓕 φ` belongs to `L²(ℝⁿ)`. -/
theorem integrable_and_memLp_two_of_smooth_compactSupport {φ : Euc n → ℂ}
    (hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_comp : HasCompactSupport φ) :
    Integrable φ ∧ MemLp φ 2 volume ∧ MemLp (𝓕 φ) 2 volume := by
  have hφ₁ : Integrable φ :=
    memLp_one_iff_integrable.mp (hφ_smooth.continuous.memLp_of_hasCompactSupport hφ_comp)
  have hφ₂ : MemLp φ 2 volume := hφ_smooth.continuous.memLp_of_hasCompactSupport hφ_comp
  exact ⟨hφ₁, hφ₂, hφ₁.memLp_fourier_two hφ₂⟩

/-- For any smooth compactly supported mollifier `φ ∈ C_c^∞(ℝⁿ)` and any a.e. strongly measurable
kernel symbol `γhat`, the reconstruction integrand of `R_{α,β} g (x)` is integrable on `ℝⁿ` for
all `α > 0` and `β x > 0`. -/
theorem integrable_reconstructIntegrand_of_smooth_compactSupport {γhat φ f g : Euc n → ℂ}
    {α : ℝ} {β : Euc n → ℝ} (x : Euc n) (hα : 0 < α) (hβx : 0 < β x)
    (hγ_meas : AEStronglyMeasurable γhat volume)
    (hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_comp : HasCompactSupport φ)
    (hf₁ : Integrable f) (hf₂ : MemLp f 2 volume)
    (hg_fourier : ∀ᵐ ξ, 𝓕 g ξ = γhat ξ * 𝓕 f ξ) :
    Integrable (reconstructIntegrand γhat (𝓕 φ) α β g x) :=
  integrable_reconstructIntegrand_case2 x hα hβx hγ_meas
    (integrable_and_memLp_two_of_smooth_compactSupport hφ_smooth hφ_comp).2.2
    hf₁ hf₂ hg_fourier

/-- Hausdorff–Young kernel specialization: for any `p ∈ [1, 2]` and any kernel `γ ∈ Lᵖ(ℝⁿ)`,
the Hausdorff–Young Fourier transform `γhat = MeasureTheory.fourierTransformLp (Euc n) p hp₂ γ`
belongs to `L^{p'}(ℝⁿ)` (`1 / p + 1 / p' = 1`), hence is a.e. strongly measurable, so for any
`φhat ∈ L²(ℝⁿ)` the reconstruction integrand of `R_{α,β} g (x)` is integrable on `ℝⁿ`. -/
theorem integrable_reconstructIntegrand_of_lp_kernel {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : p ≤ 2)
    (γ : Lp ℂ p (volume : Measure (Euc n))) {φhat f g : Euc n → ℂ}
    {α : ℝ} {β : Euc n → ℝ} (x : Euc n) (hα : 0 < α) (hβx : 0 < β x)
    (hφ_memLp : MemLp φhat 2 volume)
    (hf₁ : Integrable f) (hf₂ : MemLp f 2 volume)
    (hg_fourier : ∀ᵐ ξ, 𝓕 g ξ =
      (MeasureTheory.fourierTransformLp (Euc n) p hp₂ γ : Euc n → ℂ) ξ * 𝓕 f ξ) :
    Integrable (reconstructIntegrand
      (MeasureTheory.fourierTransformLp (Euc n) p hp₂ γ : Euc n → ℂ) φhat α β g x) :=
  integrable_reconstructIntegrand_case2 x hα hβx
    (Lp.aestronglyMeasurable _) hφ_memLp hf₁ hf₂ hg_fourier

private def derivCutoff (φ : 𝓓((⊤ : Opens (Euc n)), ℂ)) (v : Euc n) :
    𝓓((⊤ : Opens (Euc n)), ℂ) :=
  TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ)
    (((-2 * (Real.pi : ℂ) * Complex.I) •
      (Complex.ofRealCLM.comp (innerSL ℝ v))).contDiff) φ

private lemma derivCutoff_apply (φ : 𝓓((⊤ : Opens (Euc n)), ℂ)) (v x : Euc n) :
    derivCutoff φ v x = (-2 * (Real.pi : ℂ) * Complex.I * (⟪v, x⟫ : ℂ)) * φ x := by
  simp only [derivCutoff, TestFunction.bilinLeftCLM_apply, ContinuousLinearMap.mul_apply',
    smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    innerSL_apply_apply, smul_eq_mul]
  ring

private lemma fderiv_fourierAtom_apply_inl (φ : 𝓓((⊤ : Opens (Euc n)), ℂ)) (η x h : Euc n) :
    fderiv ℝ (fun q : Euc n × Euc n ↦ φ q.2 * TauCeti.fourierAtom q.1 q.2) (η, x) (h, 0) =
      derivCutoff φ h x * TauCeti.fourierAtom η x := by
  set G := fun q : Euc n × Euc n ↦ φ q.2 * TauCeti.fourierAtom q.1 q.2
  have hG : DifferentiableAt ℝ G (η, x) :=
    (((φ.contDiff.comp contDiff_snd).mul TauCeti.contDiff_uncurry_fourierAtom).contDiffAt
      ).differentiableAt (by simp)
  let Lx : Euc n →L[ℝ] ℂ :=
    (-2 * (Real.pi : ℂ) * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ x))
  have hslice_atom : HasFDerivAt (fun w : Euc n ↦ TauCeti.fourierAtom w x)
      ((Complex.exp (Lx η)) • Lx) η := by
    have heq : (fun w : Euc n ↦ TauCeti.fourierAtom w x) = fun w ↦ Complex.exp (Lx w) := by
      ext w
      simp [TauCeti.fourierAtom_apply, Lx, mul_assoc]
    rw [heq]
    exact HasFDerivAt.cexp Lx.hasFDerivAt
  have hslice : HasFDerivAt (fun w : Euc n ↦ φ x * TauCeti.fourierAtom w x)
      (φ x • ((Complex.exp (Lx η)) • Lx)) η :=
    hslice_atom.const_mul (φ x)
  have hcomp := hG.hasFDerivAt.comp η (hasFDerivAt_prodMk_left (𝕜 := ℝ) η x)
  have huniq := hcomp.unique hslice
  have happ : fderiv ℝ G (η, x) (h, 0) = (φ x • ((Complex.exp (Lx η)) • Lx)) h := by
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun M : Euc n →L[ℝ] ℂ ↦ M h) huniq
  rw [happ, derivCutoff_apply]
  have hexp : Complex.exp (Lx η) = TauCeti.fourierAtom η x := by
    simp [TauCeti.fourierAtom_apply, Lx, mul_assoc]
  simp only [smul_apply, smul_eq_mul, hexp]
  simp only [Lx, smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, innerSL_apply_apply, real_inner_comm x h, smul_eq_mul]
  ring

private lemma exists_hasFDerivAt_localFourier (T : 𝓓'((⊤ : Opens (Euc n)), ℂ))
    (φ : 𝓓((⊤ : Opens (Euc n)), ℂ)) (η : Euc n) :
    ∃ L : Euc n →L[ℝ] ℂ, HasFDerivAt (T.localFourier φ) L η ∧
      ∀ v : Euc n, L v = T.localFourier (derivCutoff φ v) η := by
  let L : Euc n →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ T.localFourier (derivCutoff φ v) η
      map_add' := fun v w ↦ by
        have hadd : derivCutoff φ (v + w) = derivCutoff φ v + derivCutoff φ w := by
          ext x
          change derivCutoff φ (v + w) x = derivCutoff φ v x + derivCutoff φ w x
          simp only [derivCutoff_apply, inner_add_left, Complex.ofReal_add]
          ring
        rw [hadd, Distribution.localFourier_add_cutoff]
      map_smul' := fun c v ↦ by
        have hsmul : derivCutoff φ (c • v) = (c : ℂ) • derivCutoff φ v := by
          ext x
          change derivCutoff φ (c • v) x = (c : ℂ) * derivCutoff φ v x
          simp only [derivCutoff_apply, inner_smul_left, RCLike.conj_to_real, Complex.ofReal_mul]
          ring
        rw [hsmul, Distribution.localFourier_smul_cutoff, RingHom.id_apply, Complex.real_smul] }
  refine ⟨L, ?_, fun _ ↦ rfl⟩
  let ρ : ContDiffBump η := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let g : Euc n × Euc n → ℂ := fun q ↦
    (ρ q.1 : ℂ) * (φ q.2 * TauCeti.fourierAtom q.1 q.2)
  have hgs : ContDiff ℝ (⊤ : ℕ∞) g :=
    ((Complex.ofRealCLM.contDiff.comp ρ.contDiff).comp contDiff_fst).mul
      ((φ.contDiff.comp contDiff_snd).mul TauCeti.contDiff_uncurry_fourierAtom)
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro
      ((isCompact_closedBall η ρ.rOut).prod φ.hasCompactSupport.isCompact) fun q hq ↦ ?_
    rw [mem_prod, not_and_or] at hq
    rcases hq with hq | hq
    · rw [mem_closedBall, not_le] at hq
      simp [g, ρ.zero_of_le_dist hq.le]
    · simp [g, image_eq_zero_of_notMem_tsupport hq]
  have hρ1 (w : Euc n) (hw : ‖w - η‖ < 1) : ρ w = 1 :=
    ρ.one_of_mem_closedBall (by rw [mem_closedBall, dist_eq_norm]; exact hw.le)
  let K : Compacts (Euc n) := ⟨tsupport φ, φ.hasCompactSupport.isCompact⟩
  obtain ⟨N, C, hC, hT⟩ := T.exists_norm_complexPairing_le (K := K) (subset_univ _)
  let modφ (w : Euc n) : 𝓓((⊤ : Opens (Euc n)), ℂ) :=
    TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) (TauCeti.contDiff_fourierAtom w) φ
  let moddφ (h : Euc n) : 𝓓((⊤ : Opens (Euc n)), ℂ) :=
    TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ)
      (TauCeti.contDiff_fourierAtom η) (derivCutoff φ h)
  let R (h : Euc n) : 𝓓((⊤ : Opens (Euc n)), ℂ) := modφ (η + h) - modφ η - moddφ h
  have hd' : ∀ᶠ h in 𝓝 (0 : Euc n), ‖h‖ < 1 := by
    filter_upwards [ball_mem_nhds (0 : Euc n) zero_lt_one] with h hh
    exact mem_ball_zero_iff.mp hh
  have hgd (x h : Euc n) :
      fderiv ℝ g (η, x) (h, 0) = derivCutoff φ h x * TauCeti.fourierAtom η x := by
    have hloc : g =ᶠ[𝓝 (η, x)] fun q : Euc n × Euc n ↦ φ q.2 * TauCeti.fourierAtom q.1 q.2 :=
      ((continuous_fst.tendsto (η, x)).eventually (ball_mem_nhds η zero_lt_one)).mono fun q hq ↦ by
        have hq' : ‖q.1 - η‖ < 1 := by rwa [← dist_eq_norm, ← mem_ball]
        simp [g, hρ1 q.1 hq']
    rw [hloc.fderiv_eq, fderiv_fourierAtom_apply_inl]
  have hR (h : Euc n) (hh : ‖h‖ < 1) :
      (R h : Euc n → ℂ) = fun x ↦ g (η + h, x) - g (η, x) - fderiv ℝ g (η, x) (h, 0) := by
    funext x
    have h1 : ‖(η + h) - η‖ < 1 := by simpa using hh
    have h2 : ‖η - η‖ < 1 := by simp
    simp only [R, modφ, moddφ, FunLike.coe_sub, Pi.sub_apply, TestFunction.bilinLeftCLM_apply,
      ContinuousLinearMap.mul_apply', g, hρ1 (η + h) h1, hρ1 η h2, Complex.ofReal_one, one_mul,
      hgd x h]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine (Distribution.isLittleO_apply_of_norm_iteratedFDeriv_le (R := R) hC hT
    (.of_forall fun h ↦ ?_) fun i _ ε hε ↦ ?_).congr_left fun h ↦ ?_
  · refine closure_mono (Function.support_subset_iff'.2 fun x hx ↦ ?_)
    have hφx : φ x = 0 := Function.notMem_support.1 hx
    simp [R, modφ, moddφ, TestFunction.bilinLeftCLM_apply, derivCutoff_apply, hφx]
  · obtain ⟨r, hr, hrem⟩ := hgc.exists_norm_iteratedFDeriv_prod_right_sub_sub_le hgs (i := i)
      (by exact_mod_cast le_top) η hε
    filter_upwards [hd', ball_mem_nhds (0 : Euc n) hr] with h hh1 hhr
    rw [hR h hh1]
    exact hrem h (mem_ball_zero_iff.1 hhr)
  · change T.complexPairing (R h) =
      T.localFourier φ (η + h) - T.localFourier φ η - L h
    have h1 : T.localFourier φ (η + h) = T.complexPairing (modφ (η + h)) :=
      Distribution.localFourier_eq T φ fun x ↦ by
        simp [modφ, TestFunction.bilinLeftCLM_apply, TauCeti.fourierAtom_eq_fourierChar,
          -TauCeti.fourierAtom_apply, mul_comm]
    have h2 : T.localFourier φ η = T.complexPairing (modφ η) :=
      Distribution.localFourier_eq T φ fun x ↦ by
        simp [modφ, TestFunction.bilinLeftCLM_apply, TauCeti.fourierAtom_eq_fourierChar,
          -TauCeti.fourierAtom_apply, mul_comm]
    have h3 : T.localFourier (derivCutoff φ h) η = T.complexPairing (moddφ h) :=
      Distribution.localFourier_eq T (derivCutoff φ h) fun x ↦ by
        simp [moddφ, TestFunction.bilinLeftCLM_apply, TauCeti.fourierAtom_eq_fourierChar,
          -TauCeti.fourierAtom_apply, mul_comm]
    have hL : L h = T.localFourier (derivCutoff φ h) η := rfl
    rw [h1, h2, hL, h3]
    simp only [R, map_sub]

/-- For every complex distribution `T` on `ℝⁿ` and complex test function `φ ∈ 𝓓(ℝⁿ, ℂ)`, the
localized Fourier transform `ξ ↦ T.localFourier φ ξ` is smooth (`C^∞`) on `ℝⁿ`. -/
theorem contDiff_localFourier_top (T : 𝓓'((⊤ : Opens (Euc n)), ℂ))
    (φ : 𝓓((⊤ : Opens (Euc n)), ℂ)) :
    ContDiff ℝ (⊤ : ℕ∞) (T.localFourier φ) := by
  rw [contDiff_infty]
  intro m
  induction m generalizing φ with
  | zero => exact contDiff_zero.mpr (T.continuous_localFourier φ)
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun η ↦ (exists_hasFDerivAt_localFourier T φ η).choose_spec.1.differentiableAt,
      by simp, contDiff_clm_apply_iff.2 fun v ↦ ?_⟩
    have heq : (fun η ↦ fderiv ℝ (T.localFourier φ) η v) = T.localFourier (derivCutoff φ v) := by
      ext η
      obtain ⟨L, hL, hLv⟩ := exists_hasFDerivAt_localFourier T φ η
      rw [hL.fderiv, hLv]
    rw [heq]
    exact ih (derivCutoff φ v)

/-- Real-frequency Fourier transform `γ̂ : ℝⁿ → ℂ` of a compactly supported complex distribution
`T ∈ 𝓔'(ℝⁿ)` (`IsCompact (Distribution.dsupport T)`), defined by pairing `T` with
`χ(x) e^{-2π i ⟪x, ξ⟫}` for a smooth compactly supported cutoff `χ` equal to `1` near
`Distribution.dsupport T` (and `0` when `Distribution.dsupport T` is not compact). -/
def compactDistribFourier (T : 𝓓'((⊤ : Opens (Euc n)), ℂ)) (ξ : Euc n) : ℂ := by
  classical
  exact if h : IsCompact (Distribution.dsupport T) then
    let χ : 𝓓((⊤ : Opens (Euc n)), ℝ) :=
      (TestFunction.exists_eventually_eq_one (n := ⊤) (Ω := (⊤ : Opens (Euc n)))
        h (subset_univ _)).choose
    T.localFourier (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM χ) ξ
  else 0

/-- Cutoff-independence of `compactDistribFourier`: for any compactly supported distribution `T`
and any real test function `χ` equal to `1` on a neighborhood of `Distribution.dsupport T`,
`compactDistribFourier T ξ = T.localFourier (ofRealCLM ∘ χ) ξ`. -/
theorem compactDistribFourier_eq_localFourier {T : 𝓓'((⊤ : Opens (Euc n)), ℂ)}
    (hT : IsCompact (Distribution.dsupport T)) {χ : 𝓓((⊤ : Opens (Euc n)), ℝ)}
    (hχ : ∀ᶠ x in 𝓝ˢ (Distribution.dsupport T), χ x = 1) (ξ : Euc n) :
    compactDistribFourier T ξ =
      T.localFourier (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM χ) ξ := by
  classical
  simp only [compactDistribFourier, hT, ↓reduceDIte]
  let χ₀ : 𝓓((⊤ : Opens (Euc n)), ℝ) :=
    (TestFunction.exists_eventually_eq_one (n := ⊤) (Ω := (⊤ : Opens (Euc n)))
      hT (subset_univ _)).choose
  have hchoose : ∀ᶠ x in 𝓝ˢ (Distribution.dsupport T), χ₀ x = 1 :=
    (TestFunction.exists_eventually_eq_one (n := ⊤) (Ω := (⊤ : Opens (Euc n)))
      hT (subset_univ _)).choose_spec.1
  let φ₀ : 𝓓((⊤ : Opens (Euc n)), ℂ) := TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM χ₀
  let φ₁ : 𝓓((⊤ : Opens (Euc n)), ℂ) := TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM χ
  let ψ₀ : 𝓓((⊤ : Opens (Euc n)), ℂ) :=
    TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) (TauCeti.contDiff_fourierAtom ξ) φ₀
  let ψ₁ : 𝓓((⊤ : Opens (Euc n)), ℂ) :=
    TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) (TauCeti.contDiff_fourierAtom ξ) φ₁
  have hloc0 : T.localFourier φ₀ ξ = T.complexPairing ψ₀ :=
    Distribution.localFourier_eq T φ₀ fun x ↦ by
      simp [ψ₀, TestFunction.bilinLeftCLM_apply, TauCeti.fourierAtom_eq_fourierChar,
        -TauCeti.fourierAtom_apply, mul_comm]
  have hloc1 : T.localFourier φ₁ ξ = T.complexPairing ψ₁ :=
    Distribution.localFourier_eq T φ₁ fun x ↦ by
      simp [ψ₁, TestFunction.bilinLeftCLM_apply, TauCeti.fourierAtom_eq_fourierChar,
        -TauCeti.fourierAtom_apply, mul_comm]
  rw [hloc0, hloc1]
  refine T.complexPairing_eq_of_eventuallyEq ?_
  filter_upwards [hchoose, hχ] with x hx1 hx2
  simp [ψ₀, ψ₁, φ₀, φ₁, TestFunction.bilinLeftCLM_apply, hx1, hx2]

/-- Outside compactly supported distributions, `compactDistribFourier T` vanishes identically. -/
theorem compactDistribFourier_of_not_isCompact {T : 𝓓'((⊤ : Opens (Euc n)), ℂ)}
    (hT : ¬ IsCompact (Distribution.dsupport T)) (ξ : Euc n) :
    compactDistribFourier T ξ = 0 := by
  classical
  simp only [compactDistribFourier, hT, ↓reduceDIte]

/-- Real-space smoothness (`C^∞(ℝⁿ)`) of the Fourier transform of any compactly supported
distribution `T ∈ 𝓔'(ℝⁿ)` (`IsCompact (Distribution.dsupport T)`). -/
theorem contDiff_compactDistribFourier {T : 𝓓'((⊤ : Opens (Euc n)), ℂ)}
    (hT : IsCompact (Distribution.dsupport T)) :
    ContDiff ℝ (⊤ : ℕ∞) (compactDistribFourier T) := by
  obtain ⟨χ, hχ, _⟩ :=
    TestFunction.exists_eventually_eq_one (n := ⊤) (Ω := (⊤ : Opens (Euc n))) hT (subset_univ _)
  have heq : compactDistribFourier T =
      T.localFourier (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM χ) :=
    funext fun ξ ↦ compactDistribFourier_eq_localFourier hT hχ ξ
  rw [heq]
  exact contDiff_localFourier_top T _

/-- Compactly supported distribution specialization: for any `T ∈ 𝓔'(ℝⁿ)`
(`IsCompact (Distribution.dsupport T)`, whose Fourier symbol `compactDistribFourier T` is smooth on
`ℝⁿ`, hence a.e. strongly measurable) and `φhat ∈ L²(ℝⁿ)`, the reconstruction integrand of
`R_{α,β} g (x)` is integrable on `ℝⁿ`. -/
theorem integrable_reconstructIntegrand_of_compactDistrib
    {T : 𝓓'((⊤ : Opens (Euc n)), ℂ)} (hT : IsCompact (Distribution.dsupport T))
    {φhat f g : Euc n → ℂ} {α : ℝ} {β : Euc n → ℝ} (x : Euc n) (hα : 0 < α) (hβx : 0 < β x)
    (hφ_memLp : MemLp φhat 2 volume)
    (hf₁ : Integrable f) (hf₂ : MemLp f 2 volume)
    (hg_fourier : ∀ᵐ ξ, 𝓕 g ξ = compactDistribFourier T ξ * 𝓕 f ξ) :
    Integrable (reconstructIntegrand (compactDistribFourier T) φhat α β g x) :=
  integrable_reconstructIntegrand_case2 x hα hβx
    (contDiff_compactDistribFourier hT).continuous.aestronglyMeasurable
    hφ_memLp hf₁ hf₂ hg_fourier

end Remark1SpecialCases

section PointwiseConvergence

variable {n : ℕ}

private lemma continuous_fourierChar_inner (x : Euc n) :
    Continuous (fun ξ : Euc n ↦ (𝐞 ⟪x, ξ⟫ : ℂ)) :=
  continuous_subtype_val.comp
    (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id))

private lemma aestronglyMeasurable_reconstructIntegrand_of_fourier {γhat φhat f g : Euc n → ℂ}
    {β : Euc n → ℝ} (x : Euc n) (α : ℝ)
    (hf₁ : Integrable f) (hγ_meas : AEStronglyMeasurable γhat volume)
    (hφ_meas : AEStronglyMeasurable φhat volume)
    (hg_fourier : ∀ᵐ ξ, 𝓕 g ξ = γhat ξ * 𝓕 f ξ) :
    AEStronglyMeasurable (reconstructIntegrand γhat φhat α β g x) volume := by
  have h1 : Continuous (fun ξ : Euc n ↦ (𝐞 ⟪x, ξ⟫ : ℂ)) := continuous_fourierChar_inner x
  have hφs : AEStronglyMeasurable (fun ξ : Euc n ↦ φhat ((α * β x) • ξ)) volume := by
    by_cases hne : α * β x = 0
    · simp_rw [hne, zero_smul]
      exact aestronglyMeasurable_const
    · exact hφ_meas.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul volume hne)
  have hsym : AEStronglyMeasurable (deconvSymbol γhat φhat α β x) volume :=
    aestronglyMeasurable_deconvSymbol α β x hγ_meas hφs
  have hgF : AEStronglyMeasurable (𝓕 g) volume :=
    (hγ_meas.mul hf₁.continuous_fourier.aestronglyMeasurable).congr
      (hg_fourier.mono fun _ h ↦ h.symm)
  exact ((h1.aestronglyMeasurable.mul hsym).mul hgF).congr
    (.of_forall fun ξ ↦ (reconstructIntegrand_def _ _ _ _ _ _ _).symm)

private lemma fourierInv_integral_eq {f : Euc n → ℂ} {x : Euc n}
    (hf₁ : Integrable f) (hfF_int : Integrable (𝓕 f)) (hf_cont : ContinuousAt f x) :
    f x = ∫ ξ : Euc n, (𝐞 ⟪x, ξ⟫ : ℂ) * 𝓕 f ξ := by
  rw [(hf₁.fourierInv_fourier_eq hfF_int hf_cont).symm, Real.fourierInv_eq]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [real_inner_comm, Circle.smul_def, smul_eq_mul]

/-- Pointwise limit of the reconstruction multiplier as `α ↘ 0`: for every `ξ` with `γhat ξ ≠ 0`,
if `φhat` is continuous at `0` with `φhat 0 = 1`, then
`(|γhat ξ|² * φhat (α β(x) ξ) * v) / (|γhat ξ|² + |1 - φhat (α β(x) ξ)|²) → v` as `α ↘ 0`. -/
theorem tendsto_filter_mul_fourier {γhat φhat : Euc n → ℂ} {β : Euc n → ℝ}
    (x ξ : Euc n) (hγ : γhat ξ ≠ 0) (hφ_cont : ContinuousAt φhat 0) (hφ0 : φhat 0 = 1)
    (v : ℂ) :
    Tendsto
      (fun α : ℝ ↦
        conj (γhat ξ) * φhat ((α * β x) • ξ) /
          (filterDenom (γhat ξ) (φhat ((α * β x) • ξ)) : ℂ) * (γhat ξ * v))
      (𝓝[>] (0 : ℝ)) (𝓝 v) := by
  have harg : Tendsto (fun α : ℝ ↦ (α * β x) • ξ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : Euc n)) := by
    have h1 : Tendsto (fun α : ℝ ↦ α * β x) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hid : Tendsto (fun α : ℝ ↦ α) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa only [zero_mul] using hid.mul_const (β x)
    simpa only [zero_smul] using h1.smul_const ξ
  have hφ_lim : Tendsto (fun α : ℝ ↦ φhat ((α * β x) • ξ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    rw [← hφ0]
    exact hφ_cont.tendsto.comp harg
  have hden_lim : Tendsto
      (fun α : ℝ ↦ (filterDenom (γhat ξ) (φhat ((α * β x) • ξ)) : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 ((‖γhat ξ‖ ^ 2 : ℝ) : ℂ)) := by
    have hr : Tendsto
        (fun α : ℝ ↦ filterDenom (γhat ξ) (φhat ((α * β x) • ξ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (‖γhat ξ‖ ^ 2)) := by
      simp_rw [filterDenom_def]
      have hsub : Tendsto (fun α : ℝ ↦ ‖(1 : ℂ) - φhat ((α * β x) • ξ)‖ ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hdiff : Tendsto (fun α : ℝ ↦ (1 : ℂ) - φhat ((α * β x) • ξ))
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℂ))).sub hφ_lim
        simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
          (hdiff.norm).pow 2
      simpa only [add_zero] using tendsto_const_nhds.add hsub
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  have hγsq_ne : ((‖γhat ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hγ)).ne'
  have hnum_lim : Tendsto
      (fun α : ℝ ↦ conj (γhat ξ) * φhat ((α * β x) • ξ))
      (𝓝[>] (0 : ℝ)) (𝓝 (conj (γhat ξ))) := by
    simpa only [mul_one] using tendsto_const_nhds.mul hφ_lim
  have hquot : Tendsto
      (fun α : ℝ ↦
        conj (γhat ξ) * φhat ((α * β x) • ξ) /
          (filterDenom (γhat ξ) (φhat ((α * β x) • ξ)) : ℂ) * (γhat ξ * v))
      (𝓝[>] (0 : ℝ)) (𝓝 (conj (γhat ξ) / ((‖γhat ξ‖ ^ 2 : ℝ) : ℂ) * (γhat ξ * v))) :=
    (hnum_lim.div hden_lim hγsq_ne).mul_const (γhat ξ * v)
  have htarget : conj (γhat ξ) / ((‖γhat ξ‖ ^ 2 : ℝ) : ℂ) * (γhat ξ * v) = v := by
    have hmul : conj (γhat ξ) * γhat ξ = ((‖γhat ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc
      conj (γhat ξ) / ((‖γhat ξ‖ ^ 2 : ℝ) : ℂ) * (γhat ξ * v)
          = (conj (γhat ξ) * γhat ξ) / ((‖γhat ξ‖ ^ 2 : ℝ) : ℂ) * v := by ring
      _ = ((‖γhat ξ‖ ^ 2 : ℝ) : ℂ) / ((‖γhat ξ‖ ^ 2 : ℝ) : ℂ) * v := by rw [hmul]
      _ = v := by rw [div_self hγsq_ne, one_mul]
  rwa [htarget] at hquot

/-- Pointwise reconstruction error integral bound: whenever `f x = 𝓕⁻ (𝓕 f) x` (Fourier inversion
at `x`) and `reconstructIntegrand` is integrable,
`‖f x - R_{α,β} g (x)‖ ≤ ∫ ξ, ‖deconvSymbol γhat φhat α β x ξ * 𝓕 g ξ - 𝓕 f ξ‖`. -/
theorem norm_sub_reconstructOp_le {γhat φhat : Euc n → ℂ} {α : ℝ} {β : Euc n → ℝ}
    {f g : Euc n → ℂ} {x : Euc n}
    (hfF_int : Integrable (𝓕 f)) (hinv : f x = 𝓕⁻ (𝓕 f) x)
    (hrec_int : Integrable (reconstructIntegrand γhat φhat α β g x)) :
    ‖f x - reconstructOp γhat φhat α β g x‖ ≤
      ∫ ξ : Euc n, ‖deconvSymbol γhat φhat α β x ξ * 𝓕 g ξ - 𝓕 f ξ‖ := by
  have hF_char_int : Integrable (fun ξ : Euc n ↦ (𝐞 ⟪x, ξ⟫ : ℂ) * 𝓕 f ξ) := by
    refine hfF_int.norm.mono' ?_ (.of_forall fun ξ ↦ ?_)
    · exact (continuous_fourierChar_inner x).aestronglyMeasurable.mul hfF_int.aestronglyMeasurable
    · rw [norm_mul, Circle.norm_coe _, one_mul]
  have hinv_eq : f x = ∫ ξ : Euc n, (𝐞 ⟪x, ξ⟫ : ℂ) * 𝓕 f ξ := by
    rw [hinv, Real.fourierInv_eq]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [real_inner_comm, Circle.smul_def, smul_eq_mul]
  rw [hinv_eq, reconstructOp_def, ← integral_sub hF_char_int hrec_int]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  have hfac : (𝐞 ⟪x, ξ⟫ : ℂ) * 𝓕 f ξ - reconstructIntegrand γhat φhat α β g x ξ =
      -(𝐞 ⟪x, ξ⟫ : ℂ) * (deconvSymbol γhat φhat α β x ξ * 𝓕 g ξ - 𝓕 f ξ) := by
    rw [reconstructIntegrand_def]
    ring
  rw [hfac, norm_mul, norm_neg, Circle.norm_coe _, one_mul]

private lemma ae_tendsto_reconstructIntegrand {γhat φhat : Euc n → ℂ} {β : Euc n → ℝ}
    {f g : Euc n → ℂ} {x : Euc n}
    (hγ_ker : ∀ᵐ ξ, γhat ξ = 0 → 𝓕 f ξ = 0)
    (hφ_cont0 : ContinuousAt φhat 0) (hφ0 : φhat 0 = 1)
    (hg_fourier : ∀ᵐ ξ, 𝓕 g ξ = γhat ξ * 𝓕 f ξ) :
    ∀ᵐ ξ : Euc n,
      Tendsto (fun α : ℝ ↦ reconstructIntegrand γhat φhat α β g x ξ)
        (𝓝[>] (0 : ℝ)) (𝓝 ((𝐞 ⟪x, ξ⟫ : ℂ) * 𝓕 f ξ)) := by
  filter_upwards [hγ_ker, hg_fourier] with ξ hker hξg
  by_cases hγξ : γhat ξ = 0
  · have hf0 : 𝓕 f ξ = 0 := hker hγξ
    simp [reconstructIntegrand_def, deconvSymbol_def, hξg, hγξ, hf0]
  · have hlim := tendsto_filter_mul_fourier (β := β) x ξ hγξ hφ_cont0 hφ0 (𝓕 f ξ)
    have hmul := tendsto_const_nhds (x := (𝐞 ⟪x, ξ⟫ : ℂ)).mul hlim
    refine hmul.congr fun α ↦ ?_
    rw [reconstructIntegrand_def, deconvSymbol_def, hξg]
    ring

/-- Sharp kernel-support pointwise convergence of `R_{α,β} g (x)` as `α ↘ 0`: if `f ∈ L¹(ℝⁿ)`,
`𝓕 f ∈ L¹(ℝⁿ)`, `f` is continuous at `x`, `φhat` is a.e. strongly measurable, bounded on `ℝⁿ`, and
continuous at `0` with `φhat 0 = 1`, `γhat` is a.e. strongly measurable with
`∀ᵐ ξ, γhat ξ = 0 → 𝓕 f ξ = 0`, and `𝓕 g = γhat * 𝓕 f` a.e., then
`lim_{α ↘ 0} R_{α,β} g (x) = f(x)`. -/
theorem tendsto_reconstructOp_pointwise_of_ker_zero {γhat φhat : Euc n → ℂ} {β : Euc n → ℝ}
    {f g : Euc n → ℂ} {x : Euc n}
    (hf₁ : Integrable f) (hfF_int : Integrable (𝓕 f)) (hf_cont : ContinuousAt f x)
    (hγ_meas : AEStronglyMeasurable γhat volume)
    (hγ_ker : ∀ᵐ ξ, γhat ξ = 0 → 𝓕 f ξ = 0)
    (hφ_meas : AEStronglyMeasurable φhat volume)
    (hφ_cont0 : ContinuousAt φhat 0) (hφ0 : φhat 0 = 1)
    {M : ℝ} (hφ_bdd : ∀ ζ : Euc n, ‖φhat ζ‖ ≤ M)
    (hg_fourier : ∀ᵐ ξ, 𝓕 g ξ = γhat ξ * 𝓕 f ξ) :
    Tendsto (fun α : ℝ ↦ reconstructOp γhat φhat α β g x) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
  rw [fourierInv_integral_eq hf₁ hfF_int hf_cont]
  have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg (φhat 0)) (hφ_bdd 0)
  have hbound_int : Integrable (fun ξ : Euc n ↦ M * ‖𝓕 f ξ‖) := hfF_int.norm.const_mul M
  simp_rw [reconstructOp_def]
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ M * ‖𝓕 f ξ‖) ?_ ?_ hbound_int ?_
  · exact .of_forall fun α ↦
      aestronglyMeasurable_reconstructIntegrand_of_fourier x α hf₁ hγ_meas hφ_meas hg_fourier
  · refine Eventually.of_forall fun α ↦ ?_
    filter_upwards [hg_fourier] with ξ hξg
    rw [reconstructIntegrand_def, norm_mul, norm_mul, Circle.norm_coe _, one_mul,
      norm_deconvSymbol, hξg, norm_mul]
    have hratio : ‖γhat ξ‖ ^ 2 / filterDenom (γhat ξ) (φhat ((α * β x) • ξ)) ≤ 1 :=
      norm_sq_div_filterDenom_le_one _ _
    have hφle : ‖φhat ((α * β x) • ξ)‖ ≤ M := hφ_bdd _
    calc
      ‖γhat ξ‖ * ‖φhat ((α * β x) • ξ)‖ / filterDenom (γhat ξ) (φhat ((α * β x) • ξ)) *
          (‖γhat ξ‖ * ‖𝓕 f ξ‖)
          = (‖γhat ξ‖ ^ 2 / filterDenom (γhat ξ) (φhat ((α * β x) • ξ))) *
              ‖φhat ((α * β x) • ξ)‖ * ‖𝓕 f ξ‖ := by ring
      _ ≤ 1 * M * ‖𝓕 f ξ‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact mul_le_mul hratio hφle (norm_nonneg _) zero_le_one
      _ = M * ‖𝓕 f ξ‖ := by ring
  · exact ae_tendsto_reconstructIntegrand hγ_ker hφ_cont0 hφ0 hg_fourier

/-- Pointwise convergence of `R_{α,β} g (x)` as `α ↘ 0`: if `f ∈ L¹(ℝⁿ)`, `𝓕 f ∈ L¹(ℝⁿ)`, `f` is
continuous at `x` (so Fourier inversion `f x = 𝓕⁻(𝓕 f) x` holds), `φhat` is a.e. strongly
measurable, bounded on `ℝⁿ`, and continuous at `0` with `φhat 0 = 1`, `γhat` is a.e. strongly
measurable and a.e. nonzero on `ℝⁿ`, and `𝓕 g = γhat * 𝓕 f` a.e., then
`lim_{α ↘ 0} R_{α,β} g (x) = f(x)`. -/
theorem tendsto_reconstructOp_pointwise {γhat φhat : Euc n → ℂ} {β : Euc n → ℝ}
    {f g : Euc n → ℂ} {x : Euc n}
    (hf₁ : Integrable f) (hfF_int : Integrable (𝓕 f)) (hf_cont : ContinuousAt f x)
    (hγ_meas : AEStronglyMeasurable γhat volume) (hγ_ne : ∀ᵐ ξ, γhat ξ ≠ 0)
    (hφ_meas : AEStronglyMeasurable φhat volume)
    (hφ_cont0 : ContinuousAt φhat 0) (hφ0 : φhat 0 = 1)
    {M : ℝ} (hφ_bdd : ∀ ζ : Euc n, ‖φhat ζ‖ ≤ M)
    (hg_fourier : ∀ᵐ ξ, 𝓕 g ξ = γhat ξ * 𝓕 f ξ) :
    Tendsto (fun α : ℝ ↦ reconstructOp γhat φhat α β g x) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) :=
  tendsto_reconstructOp_pointwise_of_ker_zero hf₁ hfF_int hf_cont hγ_meas
    (hγ_ne.mono fun _ hne h0 ↦ absurd h0 hne) hφ_meas hφ_cont0 hφ0 hφ_bdd hg_fourier

/-- Pointwise convergence specialization when `φ ∈ L¹(ℝⁿ)` is an admissible mollifier
(`IsAdmissibleMollifier φ`), so `𝓕 φ` is automatically continuous, bounded by `∫ ‖φ‖`, and
satisfies `𝓕 φ 0 = 1`. -/
theorem tendsto_reconstructOp_pointwise_of_integrable {γhat : Euc n → ℂ} {φ f g : Euc n → ℂ}
    {β : Euc n → ℝ} {x : Euc n}
    (hφ₁ : Integrable φ) (hφ_adm : IsAdmissibleMollifier φ)
    (hf₁ : Integrable f) (hfF_int : Integrable (𝓕 f)) (hf_cont : ContinuousAt f x)
    (hγ_meas : AEStronglyMeasurable γhat volume) (hγ_ne : ∀ᵐ ξ, γhat ξ ≠ 0)
    (hg_fourier : ∀ᵐ ξ, 𝓕 g ξ = γhat ξ * 𝓕 f ξ) :
    Tendsto (fun α : ℝ ↦ reconstructOp γhat (𝓕 φ) α β g x) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) :=
  tendsto_reconstructOp_pointwise hf₁ hfF_int hf_cont hγ_meas hγ_ne
    hφ₁.continuous_fourier.aestronglyMeasurable hφ₁.continuous_fourier.continuousAt
    hφ_adm.fourier_zero (fun _ ↦ VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _)
    hg_fourier

/-- Pointwise convergence specialization in the `L²` mollifier regime (`φ ∈ L²(ℝⁿ)`) when a
representative `φhat` of the unitary `L²` Fourier transform `𝓕 (hφ₂.toLp φ)` is bounded and
continuous at `0` with `φhat 0 = 1` (requiring no global continuity of `φhat`). -/
theorem tendsto_reconstructOp_pointwise_of_memLp_two {γhat φhat : Euc n → ℂ} {φ f g : Euc n → ℂ}
    {β : Euc n → ℝ} {x : Euc n}
    (hφ₂ : MemLp φ 2 volume)
    (hφ_ae : φhat =ᵐ[volume] (𝓕 (hφ₂.toLp φ) : Lp ℂ 2 volume))
    (hφ_cont0 : ContinuousAt φhat 0) (hφ0 : φhat 0 = 1)
    {M : ℝ} (hφ_bdd : ∀ ζ : Euc n, ‖φhat ζ‖ ≤ M)
    (hf₁ : Integrable f) (hfF_int : Integrable (𝓕 f)) (hf_cont : ContinuousAt f x)
    (hγ_meas : AEStronglyMeasurable γhat volume) (hγ_ne : ∀ᵐ ξ, γhat ξ ≠ 0)
    (hg_fourier : ∀ᵐ ξ, 𝓕 g ξ = γhat ξ * 𝓕 f ξ) :
    Tendsto (fun α : ℝ ↦ reconstructOp γhat φhat α β g x) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) :=
  tendsto_reconstructOp_pointwise hf₁ hfF_int hf_cont hγ_meas hγ_ne
    ((Lp.aestronglyMeasurable _).congr hφ_ae.symm) hφ_cont0 hφ0 hφ_bdd hg_fourier

/-- Pointwise convergence of `R_{α,β} g (x)` as `α ↘ 0` for possibly unbounded mollifier symbols
`φhat` (such as `φ ∈ L²(ℝⁿ)` without `L¹` integrability) when the kernel symbol `γhat` is bounded
(`‖γhat ξ‖ ≤ Mγ`, as holds whenever `γ ∈ L¹(ℝⁿ)`): for every `w ∈ ℂ`,
`‖γhat ξ‖² * ‖w‖ / (‖γhat ξ‖² + ‖1 - w‖²) ≤ max 2 (2 Mγ²)`. -/
theorem tendsto_reconstructOp_pointwise_of_bdd_kernel {γhat φhat : Euc n → ℂ} {β : Euc n → ℝ}
    {f g : Euc n → ℂ} {x : Euc n}
    (hf₁ : Integrable f) (hfF_int : Integrable (𝓕 f)) (hf_cont : ContinuousAt f x)
    (hγ_meas : AEStronglyMeasurable γhat volume)
    (hγ_ker : ∀ᵐ ξ, γhat ξ = 0 → 𝓕 f ξ = 0)
    {Mγ : ℝ} (hγ_bdd : ∀ ξ : Euc n, ‖γhat ξ‖ ≤ Mγ)
    (hφ_meas : AEStronglyMeasurable φhat volume)
    (hφ_cont0 : ContinuousAt φhat 0) (hφ0 : φhat 0 = 1)
    (hg_fourier : ∀ᵐ ξ, 𝓕 g ξ = γhat ξ * 𝓕 f ξ) :
    Tendsto (fun α : ℝ ↦ reconstructOp γhat φhat α β g x) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
  rw [fourierInv_integral_eq hf₁ hfF_int hf_cont]
  let K : ℝ := max 2 (2 * Mγ ^ 2)
  have hbound_int : Integrable (fun ξ : Euc n ↦ K * ‖𝓕 f ξ‖) := hfF_int.norm.const_mul K
  simp_rw [reconstructOp_def]
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ K * ‖𝓕 f ξ‖) ?_ ?_ hbound_int ?_
  · exact .of_forall fun α ↦
      aestronglyMeasurable_reconstructIntegrand_of_fourier x α hf₁ hγ_meas hφ_meas hg_fourier
  · refine Eventually.of_forall fun α ↦ ?_
    filter_upwards [hg_fourier] with ξ hξg
    rw [reconstructIntegrand_def, norm_mul, norm_mul, Circle.norm_coe _, one_mul,
      norm_deconvSymbol, hξg, norm_mul]
    set z := γhat ξ
    set w := φhat ((α * β x) • ξ)
    have hmult_le : ‖z‖ ^ 2 * ‖w‖ / filterDenom z w ≤ K := by
      by_cases hw : ‖w‖ ≤ 2
      · have hratio : ‖z‖ ^ 2 / filterDenom z w ≤ 1 := norm_sq_div_filterDenom_le_one z w
        calc
          ‖z‖ ^ 2 * ‖w‖ / filterDenom z w
              = (‖z‖ ^ 2 / filterDenom z w) * ‖w‖ := by ring
          _ ≤ 1 * 2 := mul_le_mul hratio hw (norm_nonneg _) zero_le_one
          _ = 2 := one_mul 2
          _ ≤ K := le_max_left _ _
      · push Not at hw
        have h1w : ‖w‖ / 2 ≤ ‖(1 : ℂ) - w‖ := by
          have htri : ‖w‖ - ‖(1 : ℂ)‖ ≤ ‖w - 1‖ := norm_sub_norm_le w 1
          rw [norm_one, norm_sub_rev] at htri
          linarith
        have hden_ge : ‖w‖ ^ 2 / 4 ≤ filterDenom z w := by
          rw [filterDenom_def]
          have hsq : (‖w‖ / 2) ^ 2 ≤ ‖(1 : ℂ) - w‖ ^ 2 :=
            pow_le_pow_left₀ (by linarith) h1w 2
          nlinarith [sq_nonneg ‖z‖]
        have hden_pos : 0 < filterDenom z w := lt_of_lt_of_le (by positivity) hden_ge
        have hMγ_nn : 0 ≤ Mγ := le_trans (norm_nonneg (γhat 0)) (hγ_bdd 0)
        have hz2 : ‖z‖ ^ 2 ≤ Mγ ^ 2 := pow_le_pow_left₀ (norm_nonneg z) (hγ_bdd ξ) 2
        have hnum : ‖z‖ ^ 2 * ‖w‖ ≤ (2 * Mγ ^ 2) * filterDenom z w := by
          have hw_sq : ‖w‖ ≤ 2 * (‖w‖ ^ 2 / 4) := by nlinarith
          calc
            ‖z‖ ^ 2 * ‖w‖ ≤ Mγ ^ 2 * ‖w‖ := mul_le_mul_of_nonneg_right hz2 (norm_nonneg w)
            _ ≤ Mγ ^ 2 * (2 * (‖w‖ ^ 2 / 4)) :=
                  mul_le_mul_of_nonneg_left hw_sq (sq_nonneg Mγ)
            _ = (2 * Mγ ^ 2) * (‖w‖ ^ 2 / 4) := by ring
            _ ≤ (2 * Mγ ^ 2) * filterDenom z w :=
                  mul_le_mul_of_nonneg_left hden_ge (by positivity)
        exact (div_le_iff₀ hden_pos).mpr hnum |>.trans (le_max_right _ _)
    calc
      ‖z‖ * ‖w‖ / filterDenom z w * (‖z‖ * ‖𝓕 f ξ‖)
          = (‖z‖ ^ 2 * ‖w‖ / filterDenom z w) * ‖𝓕 f ξ‖ := by ring
      _ ≤ K * ‖𝓕 f ξ‖ := mul_le_mul_of_nonneg_right hmult_le (norm_nonneg _)
  · exact ae_tendsto_reconstructIntegrand hγ_ker hφ_cont0 hφ0 hg_fourier

/-- Pointwise convergence of `R_{α,β} g (x)` as `α ↘ 0` without boundedness of either `φhat` or
`γhat`, assuming `𝓕 f ∈ L¹(ℝⁿ)` and `𝓕 g ∈ L¹(ℝⁿ)`: for every `z, w ∈ ℂ`,
`‖z‖ * ‖w‖ / (‖z‖² + ‖1 - w‖²) * ‖z * v‖ ≤ 2 * ‖v‖ + ‖z * v‖`. -/
theorem tendsto_reconstructOp_pointwise_of_integrable_fourier_data
    {γhat φhat : Euc n → ℂ} {β : Euc n → ℝ} {f g : Euc n → ℂ} {x : Euc n}
    (hf₁ : Integrable f) (hfF_int : Integrable (𝓕 f)) (hf_cont : ContinuousAt f x)
    (hgF_int : Integrable (𝓕 g))
    (hγ_meas : AEStronglyMeasurable γhat volume)
    (hγ_ker : ∀ᵐ ξ, γhat ξ = 0 → 𝓕 f ξ = 0)
    (hφ_meas : AEStronglyMeasurable φhat volume)
    (hφ_cont0 : ContinuousAt φhat 0) (hφ0 : φhat 0 = 1)
    (hg_fourier : ∀ᵐ ξ, 𝓕 g ξ = γhat ξ * 𝓕 f ξ) :
    Tendsto (fun α : ℝ ↦ reconstructOp γhat φhat α β g x) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
  rw [fourierInv_integral_eq hf₁ hfF_int hf_cont]
  have hbound_int : Integrable (fun ξ : Euc n ↦ 2 * ‖𝓕 f ξ‖ + ‖𝓕 g ξ‖) :=
    (hfF_int.norm.const_mul 2).add hgF_int.norm
  simp_rw [reconstructOp_def]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ξ ↦ 2 * ‖𝓕 f ξ‖ + ‖𝓕 g ξ‖) ?_ ?_ hbound_int ?_
  · exact .of_forall fun α ↦
      aestronglyMeasurable_reconstructIntegrand_of_fourier x α hf₁ hγ_meas hφ_meas hg_fourier
  · refine Eventually.of_forall fun α ↦ ?_
    filter_upwards [hg_fourier] with ξ hξg
    rw [reconstructIntegrand_def, norm_mul, norm_mul, Circle.norm_coe _, one_mul,
      norm_deconvSymbol]
    set z := γhat ξ
    set w := φhat ((α * β x) • ξ)
    by_cases hw : ‖w‖ ≤ 2
    · rw [hξg, norm_mul]
      have hratio : ‖z‖ ^ 2 / filterDenom z w ≤ 1 := norm_sq_div_filterDenom_le_one z w
      have hmult : ‖z‖ ^ 2 * ‖w‖ / filterDenom z w ≤ 2 := by
        calc
          ‖z‖ ^ 2 * ‖w‖ / filterDenom z w = (‖z‖ ^ 2 / filterDenom z w) * ‖w‖ := by ring
          _ ≤ 1 * 2 := mul_le_mul hratio hw (norm_nonneg _) zero_le_one
          _ = 2 := one_mul 2
      have h1 : ‖z‖ * ‖w‖ / filterDenom z w * (‖z‖ * ‖𝓕 f ξ‖) ≤ 2 * ‖𝓕 f ξ‖ := by
        calc
          ‖z‖ * ‖w‖ / filterDenom z w * (‖z‖ * ‖𝓕 f ξ‖)
              = (‖z‖ ^ 2 * ‖w‖ / filterDenom z w) * ‖𝓕 f ξ‖ := by ring
          _ ≤ 2 * ‖𝓕 f ξ‖ := mul_le_mul_of_nonneg_right hmult (norm_nonneg _)
      linarith [mul_nonneg (norm_nonneg z) (norm_nonneg (𝓕 f ξ))]
    · push Not at hw
      have h1w : ‖w‖ / 2 ≤ ‖(1 : ℂ) - w‖ := by
        have htri : ‖w‖ - ‖(1 : ℂ)‖ ≤ ‖w - 1‖ := norm_sub_norm_le w 1
        rw [norm_one, norm_sub_rev] at htri
        linarith
      have h1w_pos : 0 < ‖(1 : ℂ) - w‖ := lt_of_lt_of_le (by linarith) h1w
      by_cases hz : z = 0
      · simp only [hz, norm_zero, zero_mul, zero_div]
        positivity
      · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
        have hamgm : 2 * ‖z‖ * ‖(1 : ℂ) - w‖ ≤ filterDenom z w := by
          rw [filterDenom_def]
          nlinarith [sq_nonneg (‖z‖ - ‖(1 : ℂ) - w‖)]
        have hden_pos : 0 < filterDenom z w := lt_of_lt_of_le (by positivity) hamgm
        have hcoef : ‖z‖ * ‖w‖ / filterDenom z w ≤ 1 := by
          rw [div_le_one hden_pos]
          calc
            ‖z‖ * ‖w‖ ≤ ‖z‖ * (2 * ‖(1 : ℂ) - w‖) :=
                  mul_le_mul_of_nonneg_left (by linarith) hz_pos.le
            _ = 2 * ‖z‖ * ‖(1 : ℂ) - w‖ := by ring
            _ ≤ filterDenom z w := hamgm
        calc
          ‖z‖ * ‖w‖ / filterDenom z w * ‖𝓕 g ξ‖ ≤ 1 * ‖𝓕 g ξ‖ :=
                mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
          _ ≤ 2 * ‖𝓕 f ξ‖ + ‖𝓕 g ξ‖ := by linarith [norm_nonneg (𝓕 f ξ)]
  · exact ae_tendsto_reconstructIntegrand hγ_ker hφ_cont0 hφ0 hg_fourier

end PointwiseConvergence

end Papers.arxiv_2512_23342
