module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mirza Karamehmedovic, Pierre Marechal, Martin Saebye Caroe, and Lara Baalbaki,
"Multi-resolution deconvolution", arXiv:2512.23342, https://arxiv.org/abs/2512.23342
(Inverse Problems, DOI: https://doi.org/10.1088/1361-6420/ae832b). Original paper copyright (c)
2025-2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2512_23342.BracketIntegrals
public import Papers.arxiv_2512_23342.Defs
public import Papers.arxiv_2512_23342.PointwiseConvergence
public import Papers.arxiv_2512_23342.Witnesses

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Errata Counterexamples for Multi-Resolution Deconvolution

Compiling counterexamples on genuine function and distribution carriers for all statement
discrepancies documented in `README.md#formalization-notes` for Karamehmedović, Maréchal,
Carøe, and Baalbaki (*Multi-resolution deconvolution*, `arXiv:2512.23342`).

## Main declarations

* `Papers.«arxiv-2512.23342».exists_theorem3_unscaled_noise_counterexample`: concrete
  counterexample on `ℝ¹` using the two-sided exponential `γ` and `φ` (satisfying every standing
  and local hypothesis of Theorem 3, including `γ, φ, δ ∈ L¹ ∩ L²`,
  `a⁻¹ ⟨ξ⟩⁻² ≤ |γ̂(ξ)|`, `|1 - φ̂(ζ)| ≤ (2π)² |ζ|²`, and `‖𝓕 δ ξ‖ ≤ 8 ⟨ξ⟩⁻⁶` with
  `σ = -6 < -1 - 2 - 2`) showing that for `f = 0` and fixed noise `δ = γ ⋆ (γ ⋆ γ)`,
  `R_{α,β}(0 + δ) 0 → 1/4 ≠ 0` as `α ↘ 0`, refuting the unscaled `O((α β(0))^d)` claim.
* `Papers.«arxiv-2512.23342».exists_remark2_negative_weight_counterexample`: concrete
  counterexample showing that `gaussKernel` on `ℝ¹` (`C^∞ ∩ L¹ ∩ L²`) does not lie in
  `A⁻¹(ℝ¹)` under the homogeneous weight `‖ξ‖⁻¹`, refuting the negative-exponent bullets of
  Remark 2 for `s ≤ -n`.
* `Papers.«arxiv-2512.23342».exists_theorem2_kernel_zeros_counterexample`: concrete Schwartz
  kernel `γ ∈ 𝓢(ℝ¹, ℂ) ⊂ C^∞ ∩ L¹ ∩ L²` with `𝓕 γ 0 = 1 ≠ 0` and compactly supported `𝓕 γ`,
  Gaussian `φ = f = gaussKernel`, `β ≡ 1`, and `g = γ ⋆ f`, satisfying all standing and local
  hypotheses of Assumption 1 and Theorems 1–2 yet having `‖R_{α,β} g 0‖ ≤ 1/2 < 1 = ‖f 0‖` for
  all `α ∈ ℝ`, so `R_{α,β} g 0` does not converge to `f 0` as `α ↘ 0`.
* `Papers.«arxiv-2512.23342».exists_theorem2_case2_discontinuous_mollifier_counterexample`:
  concrete Case (2) counterexample on `ℝ¹` with zero-free Gaussian `γ = f = gaussKernel`
  (`∀ ξ, 𝓕 γ ξ ≠ 0`), constant resolution `β ≡ 1`, `g = γ ⋆ f`, and a genuine `L²(ℝ¹)` mollifier
  `φ = 𝓕⁻ ψ` whose `L²` Fourier transform `ψ` is bounded by `1` and satisfies `ψ ζ = 1 ↔ ζ = 0`
  (discontinuous at `0`, taking value `i` on `0 < ‖ζ‖ ≤ 1`), for which `(R_{α,β} g 0).re = 0` for
  every `α > 0` while `f 0 = 1`, so `R_{α,β} g 0` does not converge to `f 0` as `α ↘ 0`.
* `Papers.«arxiv-2512.23342».not_integrable_bracket_rpow_mul_dilated_of_le`,
  `Papers.«arxiv-2512.23342».exists_theorem4_small_decay_counterexample`,
  `Papers.«arxiv-2512.23342».exists_theorem4_signed_profile_counterexample`: divergence of the
  radial integral in the proof of Theorem 4 for `d ≤ n + b`, and non-integrability of
  `deconvSymbol` on genuine carriers `T ∈ 𝓔'(ℝ³)` (the Dirac distribution at `0`, with
  `compactDistribFourier T ≡ 1`) and `φ ∈ L²(ℝ³)` (obtained via `L²` Fourier inversion of the
  continuous radial symbol `ζ ↦ Φ(‖ζ‖)`) both when `0 < d ≤ n` (`n = 3, d = 2` with `0 ≤ Φ`) and
  when `Φ` satisfies only the one-sided bound `Φ(t) ≤ c (1 + t)^(-d)` (`n = 3, b = 1, c = 8,
  d = 5 > n + b`).

## Source correspondence

* `main.tex`:
  - Section 2, Theorem 3 (`\label{thm:pointLp}` erratum witness):
    `Papers.«arxiv-2512.23342».exists_theorem3_unscaled_noise_counterexample`.
  - Section 2, Remark 2 (`\label{rem:xxi}` erratum witness):
    `Papers.«arxiv-2512.23342».exists_remark2_negative_weight_counterexample`.
  - Section 2, Theorem 2 (`\label{thm:convi}` erratum witnesses):
    `Papers.«arxiv-2512.23342».exists_theorem2_kernel_zeros_counterexample`,
    `Papers.«arxiv-2512.23342».exists_theorem2_case2_discontinuous_mollifier_counterexample`.
  - Section 2, Theorem 4 (`\label{thm:stabilo-1}` erratum witnesses):
    `Papers.«arxiv-2512.23342».not_integrable_bracket_rpow_mul_dilated_of_le`,
    `Papers.«arxiv-2512.23342».exists_theorem4_small_decay_counterexample`,
    `Papers.«arxiv-2512.23342».exists_theorem4_signed_profile_counterexample`.

## Formalization notes

See `README.md#formalization-notes`, Items 1–4.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Module Real Set TopologicalSpace Topology
open scoped ComplexConjugate Convolution Distributions ENNReal FourierTransform
  RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2512_23342

section ErrataCounterexamples

private lemma expAbsKernel_conv_self_props :
    let δ₂ : Euc 1 → ℂ := expAbsKernel ⋆[ContinuousLinearMap.mul ℂ ℂ] expAbsKernel
    Integrable δ₂ ∧ Continuous δ₂ ∧ Integrable (𝓕 δ₂) ∧ δ₂ 0 = ((1 / 4 : ℝ) : ℂ) := by
  intro δ₂
  have hδ₂_int : Integrable δ₂ :=
    integrable_expAbsKernel.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ)
      integrable_expAbsKernel
  have hbdd : BddAbove (range fun x : Euc 1 ↦ ‖expAbsKernel x‖) :=
    ⟨1 / 2, by rintro _ ⟨x, rfl⟩; exact norm_expAbsKernel_le x⟩
  have hδ₂_cont : Continuous δ₂ :=
    hbdd.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℂ ℂ)
      integrable_expAbsKernel continuous_expAbsKernel
  have hδ₂_F_int : Integrable (𝓕 δ₂) := by
    have hdom := (integrable_bracket_rpow (n := 1) Nat.zero_lt_one
      (by norm_num : (-4 : ℝ) < -(1 : ℕ))).const_mul (4 : ℝ)
    refine hdom.mono' hδ₂_int.continuous_fourier.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
    rw [fourier_convolution_eq integrable_expAbsKernel integrable_expAbsKernel ξ, norm_mul]
    have h1 := norm_fourier_expAbsKernel_le_two_mul_bracket_rpow ξ
    have hprod := mul_le_mul h1 h1 (norm_nonneg _)
      (mul_nonneg zero_le_two (Real.rpow_nonneg (bracket_nonneg ξ) _))
    have hbr : (bracket ξ) ^ (-2 : ℝ) * (bracket ξ) ^ (-2 : ℝ) = (bracket ξ) ^ (-4 : ℝ) := by
      rw [← Real.rpow_add (bracket_pos ξ)]; norm_num
    exact hprod.trans_eq (by rw [← hbr]; ring)
  have hδ₂_zero : δ₂ 0 = ((1 / 4 : ℝ) : ℂ) := by
    change (expAbsKernel ⋆[ContinuousLinearMap.mul ℂ ℂ] expAbsKernel) 0 = _
    rw [MeasureTheory.convolution_def]
    let hfun : ℝ → ℂ := fun r ↦
      ((1 / 4 : ℝ) : ℂ) * (Complex.exp ((0 : ℝ) * r * Complex.I) * (Real.exp (-(2 * |r|)) : ℂ))
    have hint_eq : ∀ t : Euc 1,
        ContinuousLinearMap.mul ℂ ℂ (expAbsKernel t) (expAbsKernel (0 - t)) = hfun (euc1Iso t) := by
      intro t
      simp only [ContinuousLinearMap.mul_apply', expAbsKernel_def, zero_sub, PiLp.neg_apply,
        abs_neg, hfun, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, euc1Iso_apply]
      have hmul : (Real.exp (-|t 0|) : ℂ) * (Real.exp (-|t 0|) : ℂ) =
          (Real.exp (-(2 * |t 0|)) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
      calc
        ((1 / 2 : ℝ) : ℂ) * (Real.exp (-|t 0|) : ℂ) *
            (((1 / 2 : ℝ) : ℂ) * (Real.exp (-|t 0|) : ℂ))
            = (((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) *
                ((Real.exp (-|t 0|) : ℂ) * (Real.exp (-|t 0|) : ℂ)) := by ring
        _ = ((1 / 4 : ℝ) : ℂ) * (Real.exp (-(2 * |t 0|)) : ℂ) := by
              rw [hmul, ← Complex.ofReal_mul]; norm_num
    simp_rw [hint_eq]
    rw [euc1Iso.measurePreserving.integral_comp
      euc1Iso.toHomeomorph.toMeasurableEquiv.measurableEmbedding hfun]
    dsimp only [hfun]
    rw [integral_const_mul, TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs two_pos 0]
    norm_num
  exact ⟨hδ₂_int, hδ₂_cont, hδ₂_F_int, hδ₂_zero⟩

private lemma expAbsKernel_triple_conv_props :
    let δ₂ : Euc 1 → ℂ := expAbsKernel ⋆[ContinuousLinearMap.mul ℂ ℂ] expAbsKernel
    let δ₃ : Euc 1 → ℂ := expAbsKernel ⋆[ContinuousLinearMap.mul ℂ ℂ] δ₂
    Integrable δ₃ ∧ MemLp δ₃ 2 volume ∧
      (∀ ξ : Euc 1, ‖𝓕 δ₃ ξ‖ ≤ 8 * (bracket ξ) ^ (-6 : ℝ)) := by
  intro δ₂ δ₃
  have hδ₂_int : Integrable δ₂ :=
    integrable_expAbsKernel.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ)
      integrable_expAbsKernel
  have hδ₃_int : Integrable δ₃ :=
    integrable_expAbsKernel.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ) hδ₂_int
  have hδ₃_memLp : MemLp δ₃ 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hδ₃_int.aestronglyMeasurable]
    let B : ℝ := (1 / 2 : ℝ) * ∫ t : Euc 1, ‖δ₂ t‖
    have hbdd : ∀ x : Euc 1, ‖δ₃ x‖ ≤ B := by
      intro x
      change ‖(expAbsKernel ⋆[ContinuousLinearMap.mul ℂ ℂ] δ₂) x‖ ≤ B
      rw [MeasureTheory.convolution_def]
      have hmp : MeasurePreserving (fun t : Euc 1 ↦ x - t) volume volume := by
        simpa only [Function.comp_def, ← sub_eq_add_neg] using
          (measurePreserving_add_left (volume : Measure (Euc 1)) x).comp
            (Measure.measurePreserving_neg volume)
      have hdom : Integrable (fun t : Euc 1 ↦ (1 / 2 : ℝ) * ‖δ₂ (x - t)‖) :=
        (hmp.integrable_comp_of_integrable hδ₂_int).norm.const_mul (1 / 2 : ℝ)
      have h1 := norm_integral_le_integral_norm (μ := volume)
        (fun t : Euc 1 ↦ ContinuousLinearMap.mul ℂ ℂ (expAbsKernel t) (δ₂ (x - t)))
      have h2 : (∫ t : Euc 1, ‖ContinuousLinearMap.mul ℂ ℂ (expAbsKernel t) (δ₂ (x - t))‖) ≤
          ∫ t : Euc 1, (1 / 2 : ℝ) * ‖δ₂ (x - t)‖ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hdom
          (ae_of_all _ fun t ↦ by
            simp only [ContinuousLinearMap.mul_apply', norm_mul]
            exact mul_le_mul_of_nonneg_right (norm_expAbsKernel_le t) (norm_nonneg _))
      have h3 : ∫ t : Euc 1, (1 / 2 : ℝ) * ‖δ₂ (x - t)‖ = B := by
        rw [integral_const_mul]; congr 1
        let e : Euc 1 ≃ₜ Euc 1 :=
          { toFun := fun t ↦ x - t, invFun := fun t ↦ x - t
            left_inv := fun t ↦ sub_sub_cancel x t, right_inv := fun t ↦ sub_sub_cancel x t
            continuous_toFun := continuous_const.sub continuous_id
            continuous_invFun := continuous_const.sub continuous_id }
        exact hmp.integral_comp e.measurableEmbedding (fun t : Euc 1 ↦ ‖δ₂ t‖)
      exact h1.trans (h2.trans_eq h3)
    refine (hδ₃_int.norm.const_mul B).mono' (hδ₃_int.aestronglyMeasurable.norm.pow 2)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hbdd x) (norm_nonneg _)
  refine ⟨hδ₃_int, hδ₃_memLp, fun ξ ↦ ?_⟩
  rw [fourier_convolution_eq integrable_expAbsKernel hδ₂_int ξ,
    fourier_convolution_eq integrable_expAbsKernel integrable_expAbsKernel ξ, norm_mul, norm_mul]
  have h1 := norm_fourier_expAbsKernel_le_two_mul_bracket_rpow ξ
  have hbr_nn : 0 ≤ 2 * (bracket ξ) ^ (-2 : ℝ) :=
    mul_nonneg zero_le_two (Real.rpow_nonneg (bracket_nonneg ξ) _)
  have h2 := mul_le_mul h1 h1 (norm_nonneg _) hbr_nn
  have h3 := mul_le_mul h1 h2 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hbr_nn
  have hbr : (bracket ξ) ^ (-2 : ℝ) * ((bracket ξ) ^ (-2 : ℝ) * (bracket ξ) ^ (-2 : ℝ)) =
      (bracket ξ) ^ (-6 : ℝ) := by
    rw [← Real.rpow_add (bracket_pos ξ), ← Real.rpow_add (bracket_pos ξ)]; norm_num
  exact h3.trans_eq (by rw [← hbr]; ring)

/-- **Counterexample for unscaled additive noise in polynomial convergence rates**:
On `ℝ¹`, take the two-sided exponential kernel `γ = expAbsKernel` (`γ̂(ξ) = (1 + (2π ξ)²)⁻¹`),
mollifier `φ = expAbsKernel`, target `f = 0`, constant resolution `β ≡ 1`, and fixed nonzero noise
`δ = expAbsKernel ⋆ (expAbsKernel ⋆ expAbsKernel)` (`𝓕 δ ξ = (1 + (2π ξ)²)⁻³`).
Every standing regularity, admissibility, and polynomial spectral hypothesis holds:
* `γ, φ, δ ∈ L¹ ∩ L²`, `IsAdmissibleMollifier φ`, `IsBoundedResolution β`,
* `a = 4π² ≥ 1`, `b = 2 > 0`, `a⁻¹ ⟨ξ⟩⁻² ≤ ‖𝓕 γ ξ‖`,
* `c = 4π² > 0`, `d = 2 > 0`, `‖1 - 𝓕 φ ζ‖ ≤ c ‖ζ‖²`,
* `E = 8 > 0`, `σ = -6 < -1 - 2 - 2 = -(n + b + d)`, `‖𝓕 δ ξ‖ ≤ E ⟨ξ⟩⁻⁶`.
Yet `R_{α,β}(0 + δ) 0` converges as `α ↘ 0` to `1 / 4 ≠ 0`, and consequently there exist no
`K, α₀` with `0 < α₀` such that `‖0 - R_{α,β}(0 + δ) 0‖ ≤ K * (α * β 0)^d` for all
`α ∈ (0, α₀)`. -/
theorem exists_theorem3_unscaled_noise_counterexample :
    ∃ (γ φ δ : Euc 1 → ℂ) (β : Euc 1 → ℝ) (a b c d E σ : ℝ),
      1 ≤ a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < E ∧ σ < -(1 : ℝ) - b - d ∧
      Integrable γ ∧ MemLp γ 2 volume ∧
      Integrable φ ∧ MemLp φ 2 volume ∧ IsAdmissibleMollifier φ ∧
      IsBoundedResolution β ∧ Integrable δ ∧ MemLp δ 2 volume ∧
      (∀ ξ : Euc 1, a⁻¹ * (bracket ξ) ^ (-b) ≤ ‖𝓕 γ ξ‖) ∧
      (∀ ζ : Euc 1, ‖(1 : ℂ) - 𝓕 φ ζ‖ ≤ c * ‖ζ‖ ^ d) ∧
      (∀ ξ : Euc 1, ‖𝓕 δ ξ‖ ≤ E * (bracket ξ) ^ σ) ∧
      Tendsto (fun α : ℝ ↦ reconstructOp (𝓕 γ) (𝓕 φ) α β δ 0)
        (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 4 : ℝ) : ℂ)) ∧
      ¬ ∃ K α₀ : ℝ, 0 < α₀ ∧
        ∀ α ∈ Set.Ioo 0 α₀,
          ‖(0 : ℂ) - reconstructOp (𝓕 γ) (𝓕 φ) α β δ 0‖ ≤ K * (α * β 0) ^ d := by
  let δ₂ : Euc 1 → ℂ := expAbsKernel ⋆[ContinuousLinearMap.mul ℂ ℂ] expAbsKernel
  let δ₃ : Euc 1 → ℂ := expAbsKernel ⋆[ContinuousLinearMap.mul ℂ ℂ] δ₂
  obtain ⟨hδ₂_int, hδ₂_cont, hδ₂_F_int, hδ₂_zero⟩ := expAbsKernel_conv_self_props
  obtain ⟨hδ₃_int, hδ₃_memLp, hδ₃_decay⟩ := expAbsKernel_triple_conv_props
  have hlim : Tendsto
      (fun α : ℝ ↦ reconstructOp (𝓕 expAbsKernel) (𝓕 expAbsKernel) α (fun _ ↦ 1) δ₃ 0)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 4 : ℝ) : ℂ)) := by
    have hγ_ne : ∀ᵐ ξ : Euc 1, 𝓕 expAbsKernel ξ ≠ 0 := ae_of_all _ fun ξ ↦ by
      rw [fourier_expAbsKernel]; exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))
    have hg_fourier : ∀ᵐ ξ : Euc 1, 𝓕 δ₃ ξ = 𝓕 expAbsKernel ξ * 𝓕 δ₂ ξ :=
      ae_of_all _ fun ξ ↦ fourier_convolution_eq integrable_expAbsKernel hδ₂_int ξ
    rw [← hδ₂_zero]
    exact tendsto_reconstructOp_pointwise_of_integrable
      integrable_expAbsKernel isAdmissibleMollifier_expAbsKernel hδ₂_int hδ₂_F_int
      hδ₂_cont.continuousAt integrable_expAbsKernel.continuous_fourier.aestronglyMeasurable
      hγ_ne hg_fourier
  have hβ : IsBoundedResolution (fun _ : Euc 1 ↦ (1 : ℝ)) :=
    (isBoundedResolution_iff _).mpr ⟨1, 1, zero_lt_one, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
  refine ⟨expAbsKernel, expAbsKernel, δ₃, fun _ ↦ 1,
    4 * Real.pi ^ 2, 2, 4 * Real.pi ^ 2, 2, 8, -6,
    by nlinarith [Real.two_le_pi], by norm_num, by positivity, by norm_num, by norm_num,
    by norm_num, integrable_expAbsKernel, memLp_two_expAbsKernel,
    integrable_expAbsKernel, memLp_two_expAbsKernel, isAdmissibleMollifier_expAbsKernel,
    hβ, hδ₃_int, hδ₃_memLp,
    fourier_expAbsKernel_lower_bound, norm_one_sub_fourier_expAbsKernel_le, hδ₃_decay, hlim, ?_⟩
  rintro ⟨K, α₀, hα₀, hK⟩
  have hnorm_lim : Tendsto
      (fun α : ℝ ↦ ‖(0 : ℂ) - reconstructOp (𝓕 expAbsKernel) (𝓕 expAbsKernel) α (fun _ ↦ 1) δ₃ 0‖)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / 4 : ℝ)) := by
    simpa only [zero_sub, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)] using
      ((tendsto_const_nhds (x := (0 : ℂ))).sub hlim).norm
  have hrhs_lim : Tendsto (fun α : ℝ ↦ K * (α * 1) ^ (2 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun α : ℝ ↦ α ^ (2 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (2 : ℝ))) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    simpa [mul_one, Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)] using h1.const_mul K
  have hev : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      ‖(0 : ℂ) - reconstructOp (𝓕 expAbsKernel) (𝓕 expAbsKernel) α (fun _ ↦ 1) δ₃ 0‖ ≤
        K * (α * 1) ^ (2 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT hα₀] with α hα using hK α hα
  have hle : (1 / 4 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto hnorm_lim hrhs_lim hev
  norm_num at hle

/-- **Counterexample for negative exponents `s ≤ -n` under the homogeneous weight `‖ξ‖ˢ`**:
On `ℝ¹`, the normalized Gaussian `gaussKernel` is smooth (`ContDiff ℝ (⊤ : ℕ∞)`), integrable, and
square-integrable, yet `¬ MemFourierWeightSpace (-1 : ℝ) (gaussKernel (n := 1))` because
`‖ξ‖⁻¹ * exp(-π ‖ξ‖²)` is not integrable near `ξ = 0`. This refutes negative-exponent inclusions
`H^∞ ⊂ Aˢ` (`s = -1`) and `L² = H⁰ ⊂ A^{-n/2 - ε}` (`n = 1, ε = 1/2`) when `Aˢ` uses the
homogeneous weight `‖ξ‖ˢ` rather than the bracket weight `⟨ξ⟩ˢ`. -/
theorem exists_remark2_negative_weight_counterexample :
    Integrable (gaussKernel (n := 1)) ∧ MemLp (gaussKernel (n := 1)) 2 volume ∧
    ContDiff ℝ (⊤ : ℕ∞) (gaussKernel (n := 1)) ∧
    ¬ MemFourierWeightSpace (-1 : ℝ) (gaussKernel (n := 1)) := by
  refine ⟨integrable_gaussKernel, memLp_two_gaussKernel, contDiff_gaussKernel, fun hmem ↦ ?_⟩
  rw [memFourierWeightSpace_iff] at hmem
  have hcomp : Integrable (fun r : ℝ ↦ ‖euc1Iso.symm r‖ ^ (-1 : ℝ) *
      ‖𝓕 (gaussKernel (n := 1)) (euc1Iso.symm r)‖) :=
    (euc1Iso.symm.measurePreserving.integrable_comp_emb
      euc1Iso.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr hmem
  have hIoo : IntegrableOn (fun r : ℝ ↦ r ^ (-1 : ℝ)) (Ioo (0 : ℝ) 1) volume := by
    refine ((hcomp.integrableOn (s := Ioo (0 : ℝ) 1)).const_mul (Real.exp Real.pi)).mono'
      ((continuousOn_id.rpow_const fun r hr ↦ Or.inl (mem_Ioo.mp hr).1.ne').aestronglyMeasurable
        measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r ⟨hr0, hr1⟩
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _)]
    have hnorm_symm : ‖euc1Iso.symm r‖ = r := by
      rw [LinearIsometryEquiv.norm_map, Real.norm_of_nonneg hr0.le]
    have hF : ‖𝓕 (gaussKernel (n := 1)) (euc1Iso.symm r)‖ = Real.exp (-Real.pi * r ^ 2) := by
      rw [fourier_gaussKernel, gaussKernel_def, hnorm_symm]
      have hre : -(Real.pi : ℂ) * ((r ^ 2 : ℝ) : ℂ) = (((-Real.pi * r ^ 2) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hre, ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hnorm_symm, hF]
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    have hexp_ge : Real.exp (-Real.pi) ≤ Real.exp (-Real.pi * r ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    calc
      r ^ (-1 : ℝ) = Real.exp Real.pi * (r ^ (-1 : ℝ) * Real.exp (-Real.pi)) := by
            rw [mul_comm (r ^ (-1 : ℝ)), ← mul_assoc, ← Real.exp_add, add_neg_cancel,
              Real.exp_zero, one_mul]
      _ ≤ Real.exp Real.pi * (r ^ (-1 : ℝ) * Real.exp (-Real.pi * r ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_ge (Real.rpow_nonneg hr0.le _))
              (Real.exp_pos _).le
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hIoo
  linarith

private lemma conv_gaussKernel_props {n : ℕ} {γ : Euc n → ℂ} (hγ_int : Integrable γ) :
    let g : Euc n → ℂ := γ ⋆[ContinuousLinearMap.mul ℂ ℂ] gaussKernel (n := n)
    Integrable g ∧ MemLp g 2 volume ∧
      ∀ ξ : Euc n, 𝓕 g ξ = 𝓕 γ ξ * 𝓕 (gaussKernel (n := n)) ξ := by
  intro g
  have hg_int : Integrable g :=
    hγ_int.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ) integrable_gaussKernel
  have hg_memLp : MemLp g 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hg_int.aestronglyMeasurable]
    let B : ℝ := ∫ t : Euc n, ‖γ t‖
    have hbdd : ∀ x : Euc n, ‖g x‖ ≤ B := fun x ↦ by
      change ‖(γ ⋆[ContinuousLinearMap.mul ℂ ℂ] gaussKernel (n := n)) x‖ ≤ B
      rw [MeasureTheory.convolution_def]
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hγ_int.norm
          (ae_of_all _ fun t ↦ ?_))
      simp only [ContinuousLinearMap.mul_apply', norm_mul]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (norm_gaussKernel_le_one (x - t)) (norm_nonneg (γ t))
    refine (hg_int.norm.const_mul B).mono' (hg_int.aestronglyMeasurable.norm.pow 2)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hbdd x) (norm_nonneg _)
  exact ⟨hg_int, hg_memLp, fun ξ ↦ fourier_convolution_eq hγ_int integrable_gaussKernel ξ⟩

/-- **Counterexample for kernel Fourier zeros in pointwise deconvolution convergence**:
On `ℝ¹`, let `ψ` be a smooth compactly supported bump on `closedBall 0 (1/4)` equal to `1` near `0`,
let `γ = 𝓕⁻ ψ ∈ 𝓢(ℝ¹, ℂ) ⊂ C^∞ ∩ L¹ ∩ L²` (so `𝓕 γ = ψ` with `𝓕 γ 0 = 1 ≠ 0`), and take
`φ = f = gaussKernel`, `β ≡ 1`, and `g = γ ⋆ f`. All standing bounded-resolution, admissibility,
and integrability hypotheses hold (`γ, φ, f, g ∈ L¹ ∩ L²`, `f ∈ C^∞`, `𝓕 f ∈ L¹`,
`IsAdmissibleMollifier φ`, `IsBoundedResolution β`, `𝓕 γ 0 ≠ 0`), yet `‖R_{α,β} g 0‖ ≤ 1 / 2` for
every `α : ℝ` while `f 0 = 1`, so `R_{α,β} g 0` does not converge to `f 0` as `α ↘ 0`. -/
theorem exists_theorem2_kernel_zeros_counterexample :
    ∃ (γ φ f g : Euc 1 → ℂ) (β : Euc 1 → ℝ),
      IsBoundedResolution β ∧
      IsAdmissibleMollifier φ ∧
      𝓕 γ 0 ≠ 0 ∧
      ContDiff ℝ (⊤ : ℕ∞) γ ∧ Integrable γ ∧ MemLp γ 2 volume ∧
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ Integrable φ ∧ MemLp φ 2 volume ∧
      ContDiff ℝ (⊤ : ℕ∞) f ∧ Integrable f ∧ MemLp f 2 volume ∧ Integrable (𝓕 f) ∧
      Integrable g ∧ MemLp g 2 volume ∧
      (∀ ξ : Euc 1, 𝓕 g ξ = 𝓕 γ ξ * 𝓕 f ξ) ∧
      (∀ α : ℝ, ‖reconstructOp (𝓕 γ) (𝓕 φ) α β g 0‖ ≤ 1 / 2) ∧
      f 0 = 1 ∧
      ¬ Tendsto (fun α : ℝ ↦ reconstructOp (𝓕 γ) (𝓕 φ) α β g 0)
        (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) := by
  let ρ : ContDiffBump (0 : Euc 1) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let ψ : Euc 1 → ℂ := fun ξ ↦ (ρ ξ : ℂ)
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := Complex.ofRealCLM.contDiff.comp ρ.contDiff
  have hψ_comp : HasCompactSupport ψ := ρ.hasCompactSupport.comp_left Complex.ofReal_zero
  let ψS : 𝓢(Euc 1, ℂ) := hψ_comp.toSchwartzMap hψ_smooth
  let γS : 𝓢(Euc 1, ℂ) := 𝓕⁻ ψS
  let γ : Euc 1 → ℂ := (γS : Euc 1 → ℂ)
  have hFγ : 𝓕 γ = ψ := by
    rw [show 𝓕 γ = ((𝓕 γS : 𝓢(Euc 1, ℂ)) : Euc 1 → ℂ) from funext fun _ ↦ rfl,
      FourierTransform.fourier_fourierInv_eq ψS]
    ext ξ; simp [ψS]
  let φ : Euc 1 → ℂ := gaussKernel (n := 1)
  let f : Euc 1 → ℂ := gaussKernel (n := 1)
  let g : Euc 1 → ℂ := γ ⋆[ContinuousLinearMap.mul ℂ ℂ] f
  let β : Euc 1 → ℝ := fun _ ↦ 1
  have hβ : IsBoundedResolution β :=
    (isBoundedResolution_iff β).mpr ⟨1, 1, zero_lt_one, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
  have hγ0 : 𝓕 γ 0 ≠ 0 := by
    rw [hFγ]
    simp [ψ, ρ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))]
  have hfF_int : Integrable (𝓕 f) := by
    rw [show 𝓕 f = gaussKernel (n := 1) from funext fourier_gaussKernel]
    exact integrable_gaussKernel
  obtain ⟨hg_int, hg_memLp, hg_fourier⟩ := conv_gaussKernel_props γS.integrable
  let B₄ : Set (Euc 1) := Metric.closedBall (0 : Euc 1) (1 / 4)
  have hvol_B₄ : (volume B₄).toReal = 1 / 2 := by
    have hpre : B₄ = euc1Iso ⁻¹' Set.Icc (-1 / 4 : ℝ) (1 / 4) := by
      ext ξ
      rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, ← euc1Iso.norm_map,
        Real.norm_eq_abs, Set.mem_Icc, abs_le]
      constructor <;> intro h <;> exact ⟨by linarith [h.1], h.2⟩
    rw [hpre, euc1Iso.measurePreserving.measure_preimage measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hrec_le : ∀ α : ℝ, ‖reconstructOp (𝓕 γ) (𝓕 φ) α β g 0‖ ≤ 1 / 2 := by
    intro α
    rw [reconstructOp_def]
    have hind_int : Integrable (B₄.indicator (fun _ : Euc 1 ↦ (1 : ℝ))) :=
      (continuousOn_const.integrableOn_compact
        (isCompact_closedBall (0 : Euc 1) (1 / 4))).integrable_indicator
        Metric.isClosed_closedBall.measurableSet
    have hle := norm_integral_le_of_norm_le
      (f := reconstructIntegrand (𝓕 γ) (𝓕 φ) α β g 0) hind_int (.of_forall fun ξ ↦ ?_)
    · rw [integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const,
        smul_eq_mul, mul_one, Measure.real, hvol_B₄] at hle
      exact hle
    · rw [reconstructIntegrand_def, hg_fourier ξ]
      by_cases hξ : ξ ∈ B₄
      · rw [Set.indicator_of_mem hξ, norm_mul, norm_mul, Circle.norm_coe _, one_mul,
          norm_deconvSymbol, norm_mul]
        have hr1 := norm_sq_div_filterDenom_le_one (𝓕 γ ξ) (𝓕 φ ((α * β 0) • ξ))
        have hφ1 : ‖𝓕 φ ((α * β 0) • ξ)‖ ≤ 1 := by
          rw [show φ = gaussKernel (n := 1) from rfl, fourier_gaussKernel]
          exact norm_gaussKernel_le_one _
        have hf1 : ‖𝓕 f ξ‖ ≤ 1 := by
          rw [show f = gaussKernel (n := 1) from rfl, fourier_gaussKernel]
          exact norm_gaussKernel_le_one _
        have hmul1 : (‖𝓕 γ ξ‖ ^ 2 / filterDenom (𝓕 γ ξ) (𝓕 φ ((α * β 0) • ξ))) *
            ‖𝓕 φ ((α * β 0) • ξ)‖ ≤ 1 := by
          simpa using mul_le_mul hr1 hφ1 (norm_nonneg _) zero_le_one
        calc
          ‖𝓕 γ ξ‖ * ‖𝓕 φ ((α * β 0) • ξ)‖ / filterDenom (𝓕 γ ξ) (𝓕 φ ((α * β 0) • ξ)) *
              (‖𝓕 γ ξ‖ * ‖𝓕 f ξ‖)
              = (‖𝓕 γ ξ‖ ^ 2 / filterDenom (𝓕 γ ξ) (𝓕 φ ((α * β 0) • ξ))) *
                  ‖𝓕 φ ((α * β 0) • ξ)‖ * ‖𝓕 f ξ‖ := by ring
          _ ≤ 1 := by simpa using mul_le_mul hmul1 hf1 (norm_nonneg _) zero_le_one
      · rw [Set.indicator_of_notMem hξ]
        have hdist : (1 / 4 : ℝ) < dist ξ 0 := by rwa [Metric.mem_closedBall, not_le] at hξ
        simp [deconvSymbol_def, hFγ, ψ, ρ.zero_of_le_dist hdist.le]
  have hf0 : f 0 = 1 := gaussKernel_zero
  refine ⟨γ, φ, f, g, β, hβ, isAdmissibleMollifier_gaussKernel, hγ0,
    γS.smooth ⊤, γS.integrable, γS.memLp 2 volume,
    contDiff_gaussKernel, integrable_gaussKernel, memLp_two_gaussKernel,
    contDiff_gaussKernel, integrable_gaussKernel, memLp_two_gaussKernel, hfF_int,
    hg_int, hg_memLp, hg_fourier, hrec_le, hf0, fun hlim ↦ ?_⟩
  have hnorm_lim : Tendsto
      (fun α : ℝ ↦ ‖reconstructOp (𝓕 γ) (𝓕 φ) α β g 0‖) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    rw [hf0] at hlim; simpa only [norm_one] using hlim.norm
  have hle : (1 : ℝ) ≤ 1 / 2 := le_of_tendsto hnorm_lim (Eventually.of_forall hrec_le)
  norm_num at hle

private lemma exists_memLp_two_fourier_ae_eq {n : ℕ} {ψ : Euc n → ℂ} (hψ₂ : MemLp ψ 2 volume) :
    ∃ (φ : Euc n → ℂ) (hφ₂ : MemLp φ 2 volume),
      ψ =ᵐ[volume] (𝓕 (hφ₂.toLp φ) : Lp ℂ 2 volume) := by
  let φL : Lp ℂ 2 (volume : Measure (Euc n)) := 𝓕⁻ (hψ₂.toLp ψ)
  refine ⟨(φL : Euc n → ℂ), Lp.memLp φL, ?_⟩
  rw [Lp.toLp_coeFn φL (Lp.memLp φL), FourierTransform.fourier_fourierInv_eq]
  exact hψ₂.coeFn_toLp.symm

private lemma ae_eq_comp_smul_of_ae_eq {n : ℕ} {f₁ f₂ : Euc n → ℂ}
    (hf : f₁ =ᵐ[volume] f₂) {t : ℝ} (ht : t ≠ 0) :
    (fun ξ : Euc n ↦ f₁ (t • ξ)) =ᵐ[volume] (fun ξ : Euc n ↦ f₂ (t • ξ)) := by
  have he1 : eLpNorm (f₁ - f₂) 1 volume = 0 :=
    eLpNorm_eq_zero_of_ae_zero (by filter_upwards [hf] with ζ hζ; simp [hζ])
  have he_dil : eLpNorm (fun ξ : Euc n ↦ (f₁ - f₂) (t • ξ)) 1 volume = 0 := by
    have h := Measure.eLpNorm_comp_inv_smul (volume : Measure (Euc n)) (f₁ - f₂)
      (inv_ne_zero ht) 1
    simpa only [inv_inv, he1, mul_zero] using h
  filter_upwards [(eLpNorm_eq_zero_iff one_ne_zero).mp he_dil] with ξ hξ
  exact sub_eq_zero.mp hξ

private def discontinuousFreqProfile (ζ : Euc 1) : ℂ :=
  if ζ = 0 then 1 else if ‖ζ‖ ≤ 1 then Complex.I else 0

private lemma discontinuousFreqProfile_props :
    MemLp discontinuousFreqProfile 2 volume ∧
      (∀ ζ : Euc 1, ‖discontinuousFreqProfile ζ‖ ≤ 1) ∧
      (∀ ζ : Euc 1, discontinuousFreqProfile ζ = 1 ↔ ζ = 0) := by
  have hmeas : Measurable discontinuousFreqProfile :=
    Measurable.ite isClosed_singleton.measurableSet measurable_const
      (Measurable.ite (isClosed_le continuous_norm continuous_const).measurableSet
        measurable_const measurable_const)
  have hbdd : ∀ ζ : Euc 1, ‖discontinuousFreqProfile ζ‖ ≤ 1 := fun ζ ↦ by
    dsimp only [discontinuousFreqProfile]; split_ifs <;> simp
  have hmemLp : MemLp discontinuousFreqProfile 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
    have hdom : Integrable ((Metric.closedBall (0 : Euc 1) 1).indicator (fun _ ↦ (1 : ℝ))) :=
      (continuousOn_const.integrableOn_compact
        (isCompact_closedBall (0 : Euc 1) 1)).integrable_indicator
        Metric.isClosed_closedBall.measurableSet
    refine hdom.mono' (hmeas.aestronglyMeasurable.norm.pow 2) (.of_forall fun ζ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hζ : ζ ∈ Metric.closedBall (0 : Euc 1) 1
    · rw [Set.indicator_of_mem hζ]
      nlinarith [hbdd ζ, norm_nonneg (discontinuousFreqProfile ζ)]
    · rw [Set.indicator_of_notMem hζ]
      have hgt : 1 < ‖ζ‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hζ
      have hne : ζ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hgt; norm_num at hgt
      simp [discontinuousFreqProfile, hne, not_le.mpr hgt]
  refine ⟨hmemLp, hbdd, fun ζ ↦ ?_⟩
  dsimp only [discontinuousFreqProfile]
  by_cases h0 : ζ = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, iff_false]
    split_ifs <;> intro h
    · have hre := congrArg Complex.re h; simp at hre
    · exact zero_ne_one h

private lemma reconstructOp_discontinuousFreqProfile_re_eq_zero {α : ℝ} (hα : 0 < α) :
    let γ : Euc 1 → ℂ := gaussKernel (n := 1)
    let g : Euc 1 → ℂ := γ ⋆[ContinuousLinearMap.mul ℂ ℂ] γ
    (reconstructOp (𝓕 γ) discontinuousFreqProfile α (fun _ ↦ 1) g 0).re = 0 := by
  intro γ g
  obtain ⟨hψ₂, _, _⟩ := discontinuousFreqProfile_props
  obtain ⟨_, _, hg_fourier⟩ := conv_gaussKernel_props (γ := γ) integrable_gaussKernel
  have hint : Integrable
      (reconstructIntegrand (𝓕 γ) discontinuousFreqProfile α (fun _ ↦ 1) g 0) :=
    integrable_reconstructIntegrand_case2 0 hα zero_lt_one
      integrable_gaussKernel.continuous_fourier.aestronglyMeasurable hψ₂
      integrable_gaussKernel memLp_two_gaussKernel (ae_of_all _ hg_fourier)
  have : Nontrivial (Euc 1) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact Nat.zero_lt_one)
  have hne_ae : ∀ᵐ ξ : Euc 1, ξ ≠ 0 := by
    rw [ae_iff]
    simpa only [Classical.not_not, Set.ofPred_eq_eq_singleton] using measure_singleton (0 : Euc 1)
  have hae_zero : ∀ᵐ ξ : Euc 1,
      Complex.reCLM
        (reconstructIntegrand (𝓕 γ) discontinuousFreqProfile α (fun _ ↦ 1) g 0 ξ) = 0 := by
    filter_upwards [hne_ae] with ξ hξ
    have he0 : (𝐞 ⟪(0 : Euc 1), ξ⟫ : ℂ) = 1 := by simp
    rw [Complex.reCLM_apply, reconstructIntegrand_def, he0, one_mul, hg_fourier ξ,
      deconvSymbol_def]
    have hsmul_ne : (α * 1) • ξ ≠ 0 := smul_ne_zero (mul_pos hα zero_lt_one).ne' hξ
    set r : ℝ := Real.exp (-Real.pi * ‖ξ‖ ^ 2)
    have hFγ_real : 𝓕 γ ξ = (r : ℂ) := by
      rw [show γ = gaussKernel (n := 1) from rfl, fourier_gaussKernel, gaussKernel_def,
        Complex.ofReal_exp]
      congr 1; push_cast; ring
    set D : ℝ := filterDenom (𝓕 γ ξ) (discontinuousFreqProfile ((α * 1) • ξ))
    rw [hFγ_real, Complex.conj_ofReal]
    dsimp only [discontinuousFreqProfile]
    simp only [hsmul_ne, ↓reduceIte]
    split_ifs
    · have heq : (r : ℂ) * Complex.I / (D : ℂ) * ((r : ℂ) * (r : ℂ)) =
          ((r * D⁻¹ * (r * r) : ℝ) : ℂ) * Complex.I := by
        rw [div_eq_mul_inv, ← Complex.ofReal_inv]; push_cast; ring
      rw [heq]; simp
    · simp
  rw [reconstructOp_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
  exact integral_eq_zero_of_ae hae_zero

/-- **Counterexample for discontinuous square-integrable mollifier symbols in pointwise
deconvolution**:
On `ℝ¹`, define `ψ(0) = 1`, `ψ(ζ) = i` for `0 < ‖ζ‖ ≤ 1`, and `ψ(ζ) = 0` for `‖ζ‖ > 1`, so
`ψ ∈ L²(ℝ¹)`, `‖ψ ζ‖ ≤ 1` everywhere, and `ψ ζ = 1 ↔ ζ = 0`, and let `φ = 𝓕⁻ ψ ∈ L²(ℝ¹)` be the
square-integrable mollifier whose unitary Fourier transform equals `ψ` almost everywhere. With
zero-free Gaussian kernel and signal `γ = f = gaussKernel` (`∀ ξ, 𝓕 γ ξ ≠ 0`), constant resolution
`β ≡ 1`, and `g = γ ⋆ f`, the reconstruction `(R_{α,β} g 0).re = 0` vanishes for every `α > 0`
whereas `f 0 = 1`, so `R_{α,β} g 0` fails to converge to `f 0` as `α ↘ 0` without continuity of the
mollifier symbol at the origin. -/
theorem exists_theorem2_case2_discontinuous_mollifier_counterexample :
    ∃ (γ φ f g ψ : Euc 1 → ℂ) (β : Euc 1 → ℝ) (hφ₂ : MemLp φ 2 volume),
      IsBoundedResolution β ∧
      ψ =ᵐ[volume] (𝓕 (hφ₂.toLp φ) : Lp ℂ 2 volume) ∧
      (∀ ζ : Euc 1, ‖ψ ζ‖ ≤ 1) ∧
      (∀ ζ : Euc 1, ψ ζ = 1 ↔ ζ = 0) ∧
      𝓕 γ 0 ≠ 0 ∧
      (∀ ξ : Euc 1, 𝓕 γ ξ ≠ 0) ∧
      ContDiff ℝ (⊤ : ℕ∞) γ ∧ Integrable γ ∧ MemLp γ 2 volume ∧
      ContDiff ℝ (⊤ : ℕ∞) f ∧ Integrable f ∧ MemLp f 2 volume ∧ Integrable (𝓕 f) ∧
      Integrable g ∧ MemLp g 2 volume ∧
      (∀ ξ : Euc 1, 𝓕 g ξ = 𝓕 γ ξ * 𝓕 f ξ) ∧
      (∀ α ∈ Set.Ioi (0 : ℝ), (reconstructOp (𝓕 γ) ψ α β g 0).re = 0) ∧
      (∀ α ∈ Set.Ioi (0 : ℝ),
        reconstructOp (𝓕 γ) (𝓕 (hφ₂.toLp φ) : Lp ℂ 2 volume) α β g 0 =
          reconstructOp (𝓕 γ) ψ α β g 0) ∧
      f 0 = 1 ∧
      ¬ Tendsto (fun α : ℝ ↦ reconstructOp (𝓕 γ) ψ α β g 0)
        (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) ∧
      ¬ Tendsto (fun α : ℝ ↦
          reconstructOp (𝓕 γ) (𝓕 (hφ₂.toLp φ) : Lp ℂ 2 volume) α β g 0)
        (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) := by
  obtain ⟨hψ₂, hψ_bdd, hψ_adm⟩ := discontinuousFreqProfile_props
  obtain ⟨φ, hφ₂, hψ_ae⟩ := exists_memLp_two_fourier_ae_eq hψ₂
  let γ : Euc 1 → ℂ := gaussKernel (n := 1)
  let f : Euc 1 → ℂ := gaussKernel (n := 1)
  let g : Euc 1 → ℂ := γ ⋆[ContinuousLinearMap.mul ℂ ℂ] f
  let β : Euc 1 → ℝ := fun _ ↦ 1
  have hβ : IsBoundedResolution β :=
    (isBoundedResolution_iff β).mpr ⟨1, 1, zero_lt_one, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
  have hγ_ne : ∀ ξ : Euc 1, 𝓕 γ ξ ≠ 0 := fun ξ ↦ by
    rw [show γ = gaussKernel (n := 1) from rfl, fourier_gaussKernel, gaussKernel_def]
    exact Complex.exp_ne_zero _
  have hfF_int : Integrable (𝓕 f) := by
    rw [show 𝓕 f = gaussKernel (n := 1) from funext fourier_gaussKernel]
    exact integrable_gaussKernel
  obtain ⟨hg_int, hg_memLp, hg_fourier⟩ := conv_gaussKernel_props (γ := γ) integrable_gaussKernel
  have hre0 : ∀ α ∈ Set.Ioi (0 : ℝ),
      (reconstructOp (𝓕 γ) discontinuousFreqProfile α β g 0).re = 0 :=
    fun _ hα ↦ reconstructOp_discontinuousFreqProfile_re_eq_zero hα
  have hrec_eq : ∀ α ∈ Set.Ioi (0 : ℝ),
      reconstructOp (𝓕 γ) (𝓕 (hφ₂.toLp φ) : Lp ℂ 2 volume) α β g 0 =
        reconstructOp (𝓕 γ) discontinuousFreqProfile α β g 0 := by
    intro α hα
    rw [reconstructOp_def, reconstructOp_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_eq_comp_smul_of_ae_eq hψ_ae.symm (mul_pos hα zero_lt_one).ne'] with ξ hξ
    rw [reconstructIntegrand_def, reconstructIntegrand_def, deconvSymbol_def, deconvSymbol_def]
    dsimp only [β]
    rw [hξ]
  have hf0 : f 0 = 1 := gaussKernel_zero
  have hnot_lim : ¬ Tendsto (fun α : ℝ ↦ reconstructOp (𝓕 γ) discontinuousFreqProfile α β g 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) := by
    intro hlim
    rw [hf0] at hlim
    have hre_one : Tendsto
        (fun α : ℝ ↦ (reconstructOp (𝓕 γ) discontinuousFreqProfile α β g 0).re)
        (𝓝[>] (0 : ℝ)) (𝓝 1) :=
      Complex.continuous_re.continuousAt.tendsto.comp hlim
    have hre_zero : Tendsto
        (fun α : ℝ ↦ (reconstructOp (𝓕 γ) discontinuousFreqProfile α β g 0).re)
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with α hα using (hre0 α hα).symm)
    have : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
    have heq : (1 : ℝ) = 0 := tendsto_nhds_unique hre_one hre_zero
    norm_num at heq
  have hnot_lim_lp : ¬ Tendsto
      (fun α : ℝ ↦ reconstructOp (𝓕 γ) (𝓕 (hφ₂.toLp φ) : Lp ℂ 2 volume) α β g 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) := fun hlim ↦
    hnot_lim (hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with α hα using hrec_eq α hα))
  exact ⟨γ, φ, f, g, discontinuousFreqProfile, β, hφ₂, hβ, hψ_ae, hψ_bdd, hψ_adm,
    hγ_ne 0, hγ_ne, contDiff_gaussKernel, integrable_gaussKernel, memLp_two_gaussKernel,
    contDiff_gaussKernel, integrable_gaussKernel, memLp_two_gaussKernel, hfF_int,
    hg_int, hg_memLp, hg_fourier, hre0, hrec_eq, hf0, hnot_lim, hnot_lim_lp⟩

private lemma not_integrable_bracket_neg_dim {n : ℕ} (hn : 0 < n) :
    ¬ Integrable (fun ξ : Euc n ↦ (bracket ξ) ^ (-(n : ℝ))) := by
  intro hint
  have : Nontrivial (Euc n) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hn)
  have hlt := hint.hasFiniteIntegral
  rw [HasFiniteIntegral] at hlt
  have heq : (fun ξ : Euc n ↦ ‖(bracket ξ) ^ (-(n : ℝ))‖ₑ) =
      fun ξ : Euc n ↦ ENNReal.ofReal ((bracket ξ) ^ (-(n : ℝ))) :=
    funext fun ξ ↦ Real.eNorm_eq_ofReal (Real.rpow_nonneg (bracket_nonneg ξ) _)
  rw [heq] at hlt
  have hmeas_enn : Measurable (fun ξ : Euc n ↦ ENNReal.ofReal ((bracket ξ) ^ (-(n : ℝ)))) :=
    (continuous_bracket.rpow_const fun ξ ↦ Or.inl (bracket_pos ξ).ne').measurable.ennreal_ofReal
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hmeas_enn] at hlt
  have hfin : Module.finrank ℝ (Euc n) = n := finrank_euclideanSpace_fin
  simp_rw [hfin] at hlt
  have hrad_const : ∀ u : Metric.sphere (0 : Euc n) 1,
      (∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal ((bracket (r • (u : Euc n))) ^ (-(n : ℝ)))) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1) * (1 + r) ^ (-(n : ℝ))) := fun u ↦ by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hnorm : ‖r • (u : Euc n)‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere u, mul_one]
    rw [bracket_def, hnorm, ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
  simp_rw [hrad_const] at hlt
  rw [lintegral_const] at hlt
  have hsphere_pos : 0 < (volume : Measure (Euc n)).toSphere Set.univ := by
    rw [TauCeti.toSphere_volume_apply_univ, hfin, ENNReal.ofReal_pos]
    exact div_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))
  have hrad_lt :
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1) * (1 + r) ^ (-(n : ℝ)))) < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_mul hsphere_pos.ne'] at hlt
    exact lt_irrefl _ hlt
  have hIoi1_lt :
      (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (n - 1) * (1 + r) ^ (-(n : ℝ)))) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono_set (Ioi_subset_Ioi zero_le_one)) hrad_lt
  have hrad_int : IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * (1 + r) ^ (-(n : ℝ))) (Ioi (1 : ℝ)) := by
    refine ⟨((continuous_id.pow (n - 1)).continuousOn.mul
      ((continuous_const.add continuous_id).continuousOn.rpow_const fun r hr ↦
        Or.inl (by change 1 + r ≠ 0; linarith [mem_Ioi.mp hr]))).aestronglyMeasurable
      measurableSet_Ioi, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hIoi1_lt
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 ≤ r := le_trans zero_le_one (mem_Ioi.mp hr).le
    rw [Real.eNorm_eq_ofReal (mul_nonneg (pow_nonneg hr0 _) (Real.rpow_nonneg (by linarith) _))]
  have hr_inv : IntegrableOn (fun r : ℝ ↦ r ^ (-1 : ℝ)) (Ioi (1 : ℝ)) := by
    refine (hrad_int.const_mul ((2 : ℝ) ^ (n : ℝ))).mono'
      ((continuousOn_id.rpow_const fun r hr ↦
        Or.inl (lt_trans zero_lt_one (mem_Ioi.mp hr)).ne').aestronglyMeasurable measurableSet_Ioi)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr1 : 1 < r := mem_Ioi.mp hr
    have hr_pos : 0 < r := lt_trans zero_lt_one hr1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _)]
    have hpow_ge : (2 * r) ^ (-(n : ℝ)) ≤ (1 + r) ^ (-(n : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg n))
    have hmul_eq : (2 : ℝ) ^ (n : ℝ) * (r ^ (n - 1) * (2 * r) ^ (-(n : ℝ))) = r ^ (-1 : ℝ) := by
      rw [Real.mul_rpow zero_le_two hr_pos.le, ← Real.rpow_natCast r (n - 1)]
      calc
        (2 : ℝ) ^ (n : ℝ) * (r ^ ((n - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (-(n : ℝ)) * r ^ (-(n : ℝ))))
            = ((2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ))) *
                (r ^ ((n - 1 : ℕ) : ℝ) * r ^ (-(n : ℝ))) := by ring
        _ = 1 * r ^ (((n - 1 : ℕ) : ℝ) + -(n : ℝ)) := by
              rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, ← Real.rpow_add hr_pos]
        _ = r ^ (-1 : ℝ) := by rw [one_mul, Nat.cast_sub hn, Nat.cast_one]; congr 1; ring
    exact hmul_eq.symm.trans_le (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hpow_ge (pow_nonneg hr_pos.le _)) (by positivity))
  rw [integrableOn_Ioi_rpow_iff zero_lt_one] at hr_inv
  linarith

/-- **Divergence of the dilated bracket radial integral when `d ≤ n + b`**:
For every `n ≥ 1`, `b ≥ 0`, `d ≤ n + b`, and `B > 0`, the radial function
`ξ ↦ ⟨ξ⟩^b * (1 + B ‖ξ‖)^(-d)` is not Lebesgue integrable on `ℝⁿ`. -/
theorem not_integrable_bracket_rpow_mul_dilated_of_le {n : ℕ} (hn : 0 < n)
    {b d B : ℝ} (hb : 0 ≤ b) (hd : d ≤ (n : ℝ) + b) (hB : 0 < B) :
    ¬ Integrable (fun ξ : Euc n ↦ (bracket ξ) ^ b * (1 + B * ‖ξ‖) ^ (-d)) := by
  intro hint
  apply not_integrable_bracket_neg_dim hn
  let M : ℝ := max 1 B
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 B)
  by_cases hd0 : d ≤ 0
  · refine hint.mono'
      (continuous_bracket.rpow_const fun ξ ↦ Or.inl (bracket_pos ξ).ne').aestronglyMeasurable
      (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (bracket_nonneg ξ) _)]
    have hle1 : (bracket ξ) ^ (-(n : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg (bracket_nonneg ξ)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (one_le_bracket ξ) (Nat.cast_nonneg n))
    have h1 : 1 ≤ (bracket ξ) ^ b := Real.one_le_rpow (one_le_bracket ξ) hb
    have h2 : 1 ≤ (1 + B * ‖ξ‖) ^ (-d) :=
      Real.one_le_rpow (by linarith [mul_nonneg hB.le (norm_nonneg ξ)]) (neg_nonneg.mpr hd0)
    exact hle1.trans (by nlinarith)
  · push Not at hd0
    refine (hint.const_mul (M ^ d)).mono'
      (continuous_bracket.rpow_const fun ξ ↦ Or.inl (bracket_pos ξ).ne').aestronglyMeasurable
      (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (bracket_nonneg ξ) _)]
    have h1B_le : 1 + B * ‖ξ‖ ≤ M * bracket ξ := by
      rw [bracket_def]
      linarith [le_max_left 1 B, mul_le_mul_of_nonneg_right (le_max_right 1 B) (norm_nonneg ξ)]
    have hpow_ge : (M * bracket ξ) ^ (-d) ≤ (1 + B * ‖ξ‖) ^ (-d) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [mul_nonneg hB.le (norm_nonneg ξ)])
        h1B_le (neg_nonpos.mpr hd0.le)
    have hexp : (bracket ξ) ^ (-(n : ℝ)) ≤ (bracket ξ) ^ (b - d) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_bracket ξ) (by linarith)
    have hprod : (bracket ξ) ^ (b - d) =
        M ^ d * ((bracket ξ) ^ b * (M * bracket ξ) ^ (-d)) := by
      rw [Real.mul_rpow hM_pos.le (bracket_nonneg ξ), sub_eq_add_neg,
        Real.rpow_add (bracket_pos ξ)]
      calc
        (bracket ξ) ^ b * (bracket ξ) ^ (-d)
            = (M ^ d * M ^ (-d)) * ((bracket ξ) ^ b * (bracket ξ) ^ (-d)) := by
              rw [← Real.rpow_add hM_pos, add_neg_cancel, Real.rpow_zero, one_mul]
        _ = M ^ d * ((bracket ξ) ^ b * (M ^ (-d) * (bracket ξ) ^ (-d))) := by ring
    exact hexp.trans (hprod.trans_le (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hpow_ge (Real.rpow_nonneg (bracket_nonneg ξ) _))
      (by positivity)))

private def diracZeroDistrib : 𝓓'((⊤ : Opens (Euc 3)), ℂ) :=
  Distribution.mapCLM Complex.ofRealCLM
    (Distribution.delta (0 : Euc 3) : 𝓓'((⊤ : Opens (Euc 3)), ℝ))

private lemma diracZeroDistrib_props :
    IsCompact (Distribution.dsupport diracZeroDistrib) ∧
      (∀ ξ : Euc 3, compactDistribFourier diracZeroDistrib ξ = 1) ∧
      compactDistribFourier diracZeroDistrib 0 ≠ 0 ∧
      (∀ ξ : Euc 3,
        (1 : ℝ)⁻¹ * (bracket ξ) ^ (-1 : ℝ) ≤ ‖compactDistribFourier diracZeroDistrib ξ‖ ∧
          ‖compactDistribFourier diracZeroDistrib ξ‖ ≤ 1 * (bracket ξ) ^ (1 : ℝ)) := by
  have hT_coe : (diracZeroDistrib : 𝓓((⊤ : Opens (Euc 3)), ℝ) → ℂ) =
      fun φ ↦ Complex.ofRealCLM.toLinearMap.toAddMonoidHom (φ (0 : Euc 3)) := by
    ext φ; simp [diracZeroDistrib, Distribution.mapCLM_apply, Distribution.delta_apply]
  have hsub : Distribution.dsupport diracZeroDistrib ⊆ {(0 : Euc 3)} := by
    rw [hT_coe]
    exact Distribution.dsupport_apply_apply_subset (x := (0 : Euc 3))
      Complex.ofRealCLM.toLinearMap.toAddMonoidHom
  have hT_comp : IsCompact (Distribution.dsupport diracZeroDistrib) :=
    isCompact_singleton.of_isClosed_subset Distribution.isClosed_dsupport hsub
  obtain ⟨χ, hχ0, _⟩ := TestFunction.exists_eventually_eq_one
    (n := ⊤) (Ω := (⊤ : Opens (Euc 3))) (K := {(0 : Euc 3)}) isCompact_singleton (subset_univ _)
  have hχT : ∀ᶠ x in 𝓝ˢ (Distribution.dsupport diracZeroDistrib), χ x = 1 :=
    hχ0.filter_mono (nhdsSet_mono hsub)
  have hχ_zero : χ (0 : Euc 3) = 1 := by
    rw [nhdsSet_singleton] at hχ0
    exact hχ0.self_of_nhds
  have hF : ∀ ξ : Euc 3, compactDistribFourier diracZeroDistrib ξ = 1 := fun ξ ↦ by
    rw [compactDistribFourier_eq_localFourier hT_comp hχT ξ]
    dsimp only [diracZeroDistrib]
    rw [Distribution.localFourier_delta]
    simp [hχ_zero]
  refine ⟨hT_comp, hF, by rw [hF]; exact one_ne_zero, fun ξ ↦ ?_⟩
  rw [hF ξ, norm_one, inv_one, one_mul, one_mul, Real.rpow_neg_one, Real.rpow_one]
  exact ⟨inv_le_one_of_one_le₀ (one_le_bracket ξ), one_le_bracket ξ⟩

private lemma not_integrable_deconvSymbol_of_ae_eq {n : ℕ} {γhat ψ φhat : Euc n → ℂ}
    (h : ψ =ᵐ[volume] φhat) (hnot : ¬ Integrable (deconvSymbol γhat ψ 1 (fun _ ↦ 1) 0)) :
    ¬ Integrable (deconvSymbol γhat φhat 1 (fun _ ↦ 1) 0) := fun hint ↦
  hnot (hint.congr (by filter_upwards [h] with ξ hξ; simp [deconvSymbol_def, hξ]))

/-- **Counterexample for slow radial mollifier decay `0 < d ≤ n` in Schwartz kernel
integrability**:
On `ℝ³` (`n = 3`), let `T ∈ 𝓔'(ℝ³)` be the Dirac distribution at the origin (compactly supported,
with constant Fourier symbol `compactDistribFourier T ≡ 1` satisfying `1⁻¹ ⟨ξ⟩⁻¹ ≤ 1 ≤ 1 ⟨ξ⟩¹` for
`a = 1 ≥ 1, b = 1 > 0`), let `Φ(t) = (1 + |t|)⁻²` (`0 ≤ Φ(t) ≤ (1 + t)⁻²` for `t ≥ 0` with `c = 1`
and `d = 2 ≤ 3 = n`, `Φ ‖ζ‖ = 1 ↔ ζ = 0`), and let `φ ∈ L²(ℝ³)` be the inverse `L²` Fourier
transform of `ζ ↦ (Φ ‖ζ‖ : ℂ)`. Despite satisfying positivity, continuity, admissibility, and
square-integrability of the mollifier, `deconvSymbol` at `α = 1`, `β ≡ 1`, `x = 0` is not Lebesgue
integrable on `ℝ³`, so the Schwartz kernel integral `k_{1,1}(0, 0) = ∫ ξ, p_{1,1}(0, ξ)` fails to
converge absolutely. -/
theorem exists_theorem4_small_decay_counterexample :
    ∃ (T : 𝓓'((⊤ : Opens (Euc 3)), ℂ)) (φ : Euc 3 → ℂ) (Φ : ℝ → ℝ)
      (hφ₂ : MemLp φ 2 volume),
      IsCompact (Distribution.dsupport T) ∧
      compactDistribFourier T 0 ≠ 0 ∧
      (∀ ξ : Euc 3,
        (1 : ℝ)⁻¹ * (bracket ξ) ^ (-1 : ℝ) ≤ ‖compactDistribFourier T ξ‖ ∧
          ‖compactDistribFourier T ξ‖ ≤ 1 * (bracket ξ) ^ (1 : ℝ)) ∧
      Continuous Φ ∧
      (fun ζ : Euc 3 ↦ (Φ ‖ζ‖ : ℂ)) =ᵐ[volume] (𝓕 (hφ₂.toLp φ) : Lp ℂ 2 volume) ∧
      (∀ t ≥ 0, 0 ≤ Φ t ∧ Φ t ≤ 1 * (1 + t) ^ (-2 : ℝ)) ∧
      (∀ ζ : Euc 3, (Φ ‖ζ‖ : ℂ) = 1 ↔ ζ = 0) ∧
      ¬ Integrable
        (deconvSymbol (compactDistribFourier T) (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) 1 (fun _ ↦ 1) 0) ∧
      ¬ Integrable
        (deconvSymbol (compactDistribFourier T)
          (𝓕 (hφ₂.toLp φ) : Lp ℂ 2 volume) 1 (fun _ ↦ 1) 0) := by
  obtain ⟨hT_comp, hTF, hT0, hT_bounds⟩ := diracZeroDistrib_props
  let Φ : ℝ → ℝ := fun t ↦ (1 + |t|) ^ (-2 : ℝ)
  have hΦ_cont : Continuous Φ :=
    (continuous_const.add continuous_abs).rpow_const fun t ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + |t|).ne'
  let ψ : Euc 3 → ℂ := fun ζ ↦ (Φ ‖ζ‖ : ℂ)
  have hψ_cont : Continuous ψ := Complex.continuous_ofReal.comp (hΦ_cont.comp continuous_norm)
  have hψ₂ : MemLp ψ 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hψ_cont.aestronglyMeasurable]
    refine (integrable_bracket_rpow (n := 3) (by norm_num)
      (by norm_num : (-4 : ℝ) < -(3 : ℕ))).mono'
      (hψ_cont.aestronglyMeasurable.norm.pow 2) (.of_forall fun ζ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hn : ‖ψ ζ‖ = (bracket ζ) ^ (-2 : ℝ) := by
      simp only [ψ, Φ, abs_norm, Complex.norm_real, ← bracket_def]
      exact Real.norm_of_nonneg (Real.rpow_nonneg (bracket_nonneg ζ) _)
    rw [hn, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (bracket_nonneg ζ)]; norm_num
  obtain ⟨φ, hφ₂, hψ_ae⟩ := exists_memLp_two_fourier_ae_eq hψ₂
  have hΦ_bounds : ∀ t ≥ 0, 0 ≤ Φ t ∧ Φ t ≤ 1 * (1 + t) ^ (-2 : ℝ) := fun t ht ↦ by
    simp only [Φ, abs_of_nonneg ht, one_mul]
    exact ⟨Real.rpow_nonneg (by linarith) _, le_rfl⟩
  have hΦ_adm : ∀ ζ : Euc 3, (Φ ‖ζ‖ : ℂ) = 1 ↔ ζ = 0 := fun ζ ↦ by
    simp only [Φ, abs_norm]
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    have h1 : (1 + ‖ζ‖) ^ (-2 : ℝ) = 1 := by exact_mod_cast h
    by_contra hne
    have hlt := Real.rpow_lt_rpow_of_neg zero_lt_one
      (show (1 : ℝ) < 1 + ‖ζ‖ by linarith [norm_pos_iff.mpr hne]) (by norm_num : (-2 : ℝ) < 0)
    rw [Real.one_rpow] at hlt; linarith
  have hnot_int : ¬ Integrable
      (deconvSymbol (compactDistribFourier diracZeroDistrib) ψ 1 (fun _ ↦ 1) 0) := by
    intro hint
    apply not_integrable_bracket_neg_dim (n := 3) (by norm_num)
    refine (hint.norm.const_mul 2).mono'
      (continuous_bracket.rpow_const fun ξ ↦ Or.inl (bracket_pos ξ).ne').aestronglyMeasurable
      (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (bracket_nonneg ξ) _), norm_deconvSymbol, hTF ξ,
      norm_one, one_mul, one_mul, one_smul]
    have hψn : ‖ψ ξ‖ = (bracket ξ) ^ (-2 : ℝ) := by
      simp only [ψ, Φ, abs_norm, Complex.norm_real, ← bracket_def]
      exact Real.norm_of_nonneg (Real.rpow_nonneg (bracket_nonneg ξ) _)
    have hle1 : (bracket ξ) ^ (-2 : ℝ) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (one_le_bracket ξ) (by norm_num : (-2 : ℝ) ≤ 0)
    have hnn : 0 ≤ (bracket ξ) ^ (-2 : ℝ) := Real.rpow_nonneg (bracket_nonneg ξ) _
    have hden_le : filterDenom 1 (ψ ξ) ≤ 2 := by
      rw [filterDenom_def, norm_one, one_pow]
      simp only [ψ, Φ, abs_norm, ← bracket_def, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      have habs : |1 - (bracket ξ) ^ (-2 : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg (1 - (bracket ξ) ^ (-2 : ℝ))]
    have hden_pos : 0 < filterDenom 1 (ψ ξ) := by
      rw [filterDenom_def, norm_one]; nlinarith [sq_nonneg ‖(1 : ℂ) - ψ ξ‖]
    have hbr_ge : (bracket ξ) ^ (-3 : ℝ) ≤ (bracket ξ) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_bracket ξ) (by norm_num)
    have hdiv : (bracket ξ) ^ (-3 : ℝ) / 2 ≤ ‖ψ ξ‖ / filterDenom 1 (ψ ξ) := by
      rw [hψn]
      exact (div_le_div_of_nonneg_right hbr_ge zero_le_two).trans
        (div_le_div_of_nonneg_left hnn hden_pos hden_le)
    rw [show (-(3 : ℕ) : ℝ) = (-3 : ℝ) by norm_num]; linarith
  exact ⟨diracZeroDistrib, φ, Φ, hφ₂, hT_comp, hT0, hT_bounds, hΦ_cont, hψ_ae, hΦ_bounds, hΦ_adm,
    hnot_int, not_integrable_deconvSymbol_of_ae_eq hψ_ae hnot_int⟩

/-- **Counterexample for one-sided radial decay `Φ(t) ≤ c (1 + t)^(-d)` in Schwartz kernel
integrability**:
On `ℝ³` (`n = 3`), let `T ∈ 𝓔'(ℝ³)` be the Dirac distribution at the origin (`compactDistribFourier
T ≡ 1` with `b = 1 > 0`), define the continuous signed radial profile
`Φ(t) = (1 - 2 |t|) (1 + |t|)⁻³`, and let `φ ∈ L²(ℝ³)` be the inverse `L²` Fourier transform of
`ζ ↦ (Φ ‖ζ‖ : ℂ)`. Then `Φ` satisfies the one-sided upper bound `Φ(t) ≤ 8 (1 + t)⁻⁵` for all
`t ≥ 0` with `c = 8 > 0` and `d = 5 > 3 + 1 = n + b` as well as `Φ ‖ζ‖ = 1 ↔ ζ = 0`, yet
`deconvSymbol` at `α = 1`, `β ≡ 1`, `x = 0` is not Lebesgue integrable on `ℝ³` (confirming that a
two-sided decay bound `|Φ(t)| ≤ c (1 + t)^(-d)` is essential). -/
theorem exists_theorem4_signed_profile_counterexample :
    ∃ (T : 𝓓'((⊤ : Opens (Euc 3)), ℂ)) (φ : Euc 3 → ℂ) (Φ : ℝ → ℝ)
      (hφ₂ : MemLp φ 2 volume),
      IsCompact (Distribution.dsupport T) ∧
      compactDistribFourier T 0 ≠ 0 ∧
      (∀ ξ : Euc 3,
        (1 : ℝ)⁻¹ * (bracket ξ) ^ (-1 : ℝ) ≤ ‖compactDistribFourier T ξ‖ ∧
          ‖compactDistribFourier T ξ‖ ≤ 1 * (bracket ξ) ^ (1 : ℝ)) ∧
      Continuous Φ ∧
      (fun ζ : Euc 3 ↦ (Φ ‖ζ‖ : ℂ)) =ᵐ[volume] (𝓕 (hφ₂.toLp φ) : Lp ℂ 2 volume) ∧
      (∀ t ≥ 0, Φ t ≤ 8 * (1 + t) ^ (-5 : ℝ)) ∧
      (∀ ζ : Euc 3, (Φ ‖ζ‖ : ℂ) = 1 ↔ ζ = 0) ∧
      ¬ Integrable
        (deconvSymbol (compactDistribFourier T) (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) 1 (fun _ ↦ 1) 0) ∧
      ¬ Integrable
        (deconvSymbol (compactDistribFourier T)
          (𝓕 (hφ₂.toLp φ) : Lp ℂ 2 volume) 1 (fun _ ↦ 1) 0) := by
  obtain ⟨hT_comp, hTF, hT0, hT_bounds⟩ := diracZeroDistrib_props
  let Φ : ℝ → ℝ := fun t ↦ (1 - 2 * |t|) * (1 + |t|) ^ (-3 : ℝ)
  have hΦ_cont : Continuous Φ :=
    (continuous_const.sub (continuous_const.mul continuous_abs)).mul
      ((continuous_const.add continuous_abs).rpow_const fun t ↦
        Or.inl (by positivity : (0 : ℝ) < 1 + |t|).ne')
  let ψ : Euc 3 → ℂ := fun ζ ↦ (Φ ‖ζ‖ : ℂ)
  have hψ_cont : Continuous ψ := Complex.continuous_ofReal.comp (hΦ_cont.comp continuous_norm)
  have hψ_upper : ∀ ζ : Euc 3, ‖ψ ζ‖ ≤ 2 * (bracket ζ) ^ (-2 : ℝ) := fun ζ ↦ by
    simp only [ψ, Φ, abs_norm, ← bracket_def, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (bracket_nonneg ζ) _)]
    have h1 : |1 - 2 * ‖ζ‖| ≤ 2 * bracket ζ := by
      rw [bracket_def]
      exact abs_le.mpr ⟨by linarith [norm_nonneg ζ], by linarith [norm_nonneg ζ]⟩
    calc
      |1 - 2 * ‖ζ‖| * (bracket ζ) ^ (-3 : ℝ)
          ≤ (2 * bracket ζ) * (bracket ζ) ^ (-3 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (bracket_nonneg ζ) _)
      _ = 2 * ((bracket ζ) ^ (1 : ℝ) * (bracket ζ) ^ (-3 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = 2 * (bracket ζ) ^ (-2 : ℝ) := by rw [← Real.rpow_add (bracket_pos ζ)]; norm_num
  have hψ₂ : MemLp ψ 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hψ_cont.aestronglyMeasurable]
    refine ((integrable_bracket_rpow (n := 3) (by norm_num)
      (by norm_num : (-4 : ℝ) < -(3 : ℕ))).const_mul 4).mono'
      (hψ_cont.aestronglyMeasurable.norm.pow 2) (.of_forall fun ζ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hψ_upper ζ) 2).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast ((bracket ζ) ^ (-2 : ℝ)) 2,
      ← Real.rpow_mul (bracket_nonneg ζ)]; norm_num
  obtain ⟨φ, hφ₂, hψ_ae⟩ := exists_memLp_two_fourier_ae_eq hψ₂
  have hΦ_le : ∀ t ≥ 0, Φ t ≤ 8 * (1 + t) ^ (-5 : ℝ) := fun t ht ↦ by
    simp only [Φ, abs_of_nonneg ht]
    by_cases hhalf : 1 / 2 ≤ t
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (Real.rpow_nonneg (by linarith) _)).trans (by positivity)
    · push Not at hhalf
      have h2le : (1 + t) ^ (2 : ℝ) ≤ 8 := by rw [Real.rpow_two]; nlinarith
      calc
        (1 - 2 * t) * (1 + t) ^ (-3 : ℝ)
            ≤ 1 * (1 + t) ^ (-3 : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _)
        _ = (1 + t) ^ (2 : ℝ) * (1 + t) ^ (-5 : ℝ) := by
              rw [one_mul, ← Real.rpow_add (by linarith)]; norm_num
        _ ≤ 8 * (1 + t) ^ (-5 : ℝ) :=
              mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg (by linarith) _)
  have hΦ_adm : ∀ ζ : Euc 3, (Φ ‖ζ‖ : ℂ) = 1 ↔ ζ = 0 := fun ζ ↦ by
    simp only [Φ, abs_norm]
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    have h1 : (1 - 2 * ‖ζ‖) * (1 + ‖ζ‖) ^ (-3 : ℝ) = 1 := by exact_mod_cast h
    have hpos : 0 < (1 + ‖ζ‖) ^ 3 := by positivity
    rw [Real.rpow_neg (by linarith [norm_nonneg ζ]), (by norm_cast : (3 : ℝ) = (3 : ℕ)),
      Real.rpow_natCast] at h1
    have hpoly : 1 - 2 * ‖ζ‖ = (1 + ‖ζ‖) ^ 3 := by
      have := congrArg (· * (1 + ‖ζ‖) ^ 3) h1
      simpa [mul_assoc, inv_mul_cancel₀ hpos.ne'] using this
    exact norm_eq_zero.mp
      (by nlinarith [norm_nonneg ζ, sq_nonneg ‖ζ‖, mul_nonneg (norm_nonneg ζ) (sq_nonneg ‖ζ‖)])
  have hnot_int : ¬ Integrable
      (deconvSymbol (compactDistribFourier diracZeroDistrib) ψ 1 (fun _ ↦ 1) 0) := by
    intro hint
    apply not_integrable_bracket_neg_dim (n := 3) (by norm_num)
    let B₁ : Set (Euc 3) := Metric.closedBall (0 : Euc 3) 1
    have hB₁_int : Integrable (B₁.indicator (fun _ : Euc 3 ↦ (1 : ℝ))) :=
      (continuousOn_const.integrableOn_compact
        (isCompact_closedBall (0 : Euc 3) 1)).integrable_indicator
        Metric.isClosed_closedBall.measurableSet
    refine (hB₁_int.add (hint.norm.const_mul 10)).mono'
      (continuous_bracket.rpow_const fun ξ ↦ Or.inl (bracket_pos ξ).ne').aestronglyMeasurable
      (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (bracket_nonneg ξ) _), Pi.add_apply]
    by_cases hξ : ξ ∈ B₁
    · rw [Set.indicator_of_mem hξ, show (-(3 : ℕ) : ℝ) = (-3 : ℝ) by norm_num]
      have hle1 : (bracket ξ) ^ (-3 : ℝ) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (one_le_bracket ξ) (by norm_num : (-3 : ℝ) ≤ 0)
      linarith [norm_nonneg (deconvSymbol (compactDistribFourier diracZeroDistrib) ψ 1
        (fun _ ↦ 1) 0 ξ)]
    · rw [Set.indicator_of_notMem hξ, zero_add, norm_deconvSymbol, hTF ξ, norm_one, one_mul,
        one_mul, one_smul]
      have hgt1 : 1 < ‖ξ‖ := by simpa [B₁, Metric.mem_closedBall, dist_zero_right] using hξ
      have hψ_le2 : ‖ψ ξ‖ ≤ 2 := by
        have hbr1 : (bracket ξ) ^ (-2 : ℝ) ≤ 1 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (one_le_bracket ξ)
            (by norm_num : (-2 : ℝ) ≤ 0)
        linarith [hψ_upper ξ]
      have hden_le : filterDenom 1 (ψ ξ) ≤ 10 := by
        rw [filterDenom_def, norm_one, one_pow]
        have hsub : ‖(1 : ℂ) - ψ ξ‖ ≤ 3 :=
          (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
        nlinarith [norm_nonneg ((1 : ℂ) - ψ ξ)]
      have hden_pos : 0 < filterDenom 1 (ψ ξ) := by
        rw [filterDenom_def, norm_one]; nlinarith [sq_nonneg ‖(1 : ℂ) - ψ ξ‖]
      have hψ_ge : (bracket ξ) ^ (-3 : ℝ) ≤ ‖ψ ξ‖ := by
        simp only [ψ, Φ, abs_norm, ← bracket_def, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (bracket_nonneg ξ) _)]
        have habs : 1 ≤ |1 - 2 * ‖ξ‖| := by rw [abs_of_neg (by linarith)]; linarith
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right habs (Real.rpow_nonneg (bracket_nonneg ξ) _)
      have hdiv : (bracket ξ) ^ (-3 : ℝ) / 10 ≤ ‖ψ ξ‖ / filterDenom 1 (ψ ξ) :=
        (div_le_div_of_nonneg_right hψ_ge (by norm_num)).trans
          (div_le_div_of_nonneg_left (norm_nonneg _) hden_pos hden_le)
      rw [show (-(3 : ℕ) : ℝ) = (-3 : ℝ) by norm_num]; linarith
  exact ⟨diracZeroDistrib, φ, Φ, hφ₂, hT_comp, hT0, hT_bounds, hΦ_cont, hψ_ae, hΦ_le, hΦ_adm,
    hnot_int, not_integrable_deconvSymbol_of_ae_eq hψ_ae hnot_int⟩

end ErrataCounterexamples

end Papers.arxiv_2512_23342
