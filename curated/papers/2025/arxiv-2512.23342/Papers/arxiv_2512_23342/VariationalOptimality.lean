module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mirza Karamehmedovic, Pierre Marechal, Martin Saebye Caroe, and Lara Baalbaki,
"Multi-resolution deconvolution", arXiv:2512.23342, https://arxiv.org/abs/2512.23342
(Inverse Problems, DOI: https://doi.org/10.1088/1361-6420/ae832b). Original paper copyright (c)
2025-2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Fourier.LpSpace
public import Papers.arxiv_2512_23342.Defs

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Papers.arxiv_2512_23342.WellDefinedness
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Variational Optimality of Constant-Resolution Mollification

Formalization of the constant-resolution variational mollification minimizer property
(`\label{variational-mollif}`) and its unmollified-data variant (`main.tex:261-266, 307-314,
333-351`) of Karamehmedović, Maréchal, Carøe, and Baalbaki (*Multi-resolution deconvolution*,
`arXiv:2512.23342`):

* **Young's `L¹ ⋆ L² → L²` bound & Plancherel convolution product**: for `a ∈ L¹(ℝⁿ)` and
  `v ∈ L²(ℝⁿ)`, the convolution `a ⋆ v` belongs to `L²(ℝⁿ)` with `‖a ⋆ v‖_{L²} ≤ ‖a‖_{L¹} ‖v‖_{L²}`,
  and its unitary `L²` Fourier transform equals `ξ ↦ 𝓕 a ξ * (𝓕 v) ξ` almost everywhere.
* **Explicit `L²` variational minimizers via `𝓕⁻`**: for constant resolution `β > 0`,
  `γ, φ ∈ L¹(ℝⁿ)` with `𝓕 γ 0 ≠ 0` and `IsAdmissibleMollifier φ`, and data `g ∈ L²(ℝⁿ)`, the
  inverse `L²` Fourier transforms `variationalMinimizerLp` (with symbol `p_{1,β}(0, ξ)`) and
  `variationalUnmollifiedMinimizerLp` (with symbol `conj (𝓕 γ ξ) / filterDenom`) are well-defined
  elements of `Lp ℂ 2 volume`.
* **Exact Pythagorean decomposition, global `L²` optimality, and uniqueness**: over all competitors
  `u ∈ L²(ℝⁿ)`, both the mollified-data functional `‖γ ⋆ u - φ_β ⋆ g‖_{L²}² + ‖(I - C_β) u‖_{L²}²`
  and the unmollified-data functional `‖γ ⋆ u - g‖_{L²}² + ‖(I - C_β) u‖_{L²}²` split orthogonally
  around their respective `L²` minimizers `u₀`, yielding `J(u₀) ≤ J(u)` and
  `J(u) ≤ J(u₀) ↔ u =ᵐ[volume] u₀`.
* **Bridge to `reconstructOp`**: when `g ∈ L¹ ∩ L²` and the Fourier-side product
  `ξ ↦ p_{1,β}(0, ξ) * 𝓕 g ξ` is integrable (in particular under `γ ∈ L¹ ∩ L²`, `f ∈ L¹ ∩ L²`, and
  `𝓕 g = 𝓕 γ * 𝓕 f` a.e.), `variationalMinimizerLp` agrees almost everywhere with the pointwise
  Fourier integral `reconstructOp (𝓕 γ) (𝓕 φ) 1 (fun _ ↦ β) g`.

## Main declarations

* `Papers.«arxiv-2512.23342».variational_pointwise_sq_eq`,
  `Papers.«arxiv-2512.23342».variational_pointwise_sq_unmollified_eq`: pointwise complex completion
  of the square for the mollified and unmollified variational objectives.
* `Papers.«arxiv-2512.23342».eLpNorm_two_convolution_le`,
  `Papers.«arxiv-2512.23342».memLp_two_convolution_of_integrable_left`,
  `Papers.«arxiv-2512.23342».fourier_toLp_convolution_ae_eq`: Young's `L¹ ⋆ L² → L²` estimate and
  the `L²` Fourier convolution identity.
* `Papers.«arxiv-2512.23342».memLp_two_deconvSymbol_mul_fourier`,
  `Papers.«arxiv-2512.23342».memLp_two_unmollifiedSymbol_mul_fourier`,
  `Papers.«arxiv-2512.23342».variationalMinimizerLp`,
  `Papers.«arxiv-2512.23342».variationalMinimizerLp_def`,
  `Papers.«arxiv-2512.23342».variationalMinimizerLp_fourier_ae`,
  `Papers.«arxiv-2512.23342».variationalUnmollifiedMinimizerLp`,
  `Papers.«arxiv-2512.23342».variationalUnmollifiedMinimizerLp_def`,
  `Papers.«arxiv-2512.23342».variationalUnmollifiedMinimizerLp_fourier_ae`: explicit `L²`
  minimizers constructed via `𝓕⁻` and their `L²` Fourier characterizations.
* `Papers.«arxiv-2512.23342».variationalFunctional_lp_eq_add`,
  `Papers.«arxiv-2512.23342».variationalFunctional_lp_min`,
  `Papers.«arxiv-2512.23342».variationalFunctional_lp_unique`,
  `Papers.«arxiv-2512.23342».variationalUnmollified_lp_eq_add`,
  `Papers.«arxiv-2512.23342».variationalUnmollified_lp_min`,
  `Papers.«arxiv-2512.23342».variationalUnmollified_lp_unique`: `L²` Pythagorean identities,
  global optimality, and a.e. uniqueness for both variational functionals.
* `Papers.«arxiv-2512.23342».variationalMinimizerLp_ae_eq_reconstructOp_of_integrable`,
  `Papers.«arxiv-2512.23342».variationalMinimizerLp_ae_eq_reconstructOp`: almost-everywhere
  agreement between `variationalMinimizerLp` and `reconstructOp`.

## Source correspondence

* `main.tex`:
  - Section 1 (`\label{variational-mollif}`, `main.tex:261-266, 307-314, 333-351`): all public
    declarations in this module.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Module Real Set Topology
open scoped ComplexConjugate Convolution ENNReal FourierTransform RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2512_23342

section VariationalOptimality

variable {n : ℕ}

/-! ### Pointwise complex completion of the square -/

/-- Pointwise complex completion of the square for the variational mollification functional:
when `filterDenom γhat φhat ≠ 0`, setting `z₀ := conj γhat * φhat / filterDenom * ghat`,
`‖γhat * z - φhat * ghat‖² + ‖(1 - φhat) * z‖²` splits orthogonally into
`filterDenom γhat φhat * ‖z - z₀‖² + ‖γhat * z₀ - φhat * ghat‖² + ‖(1 - φhat) * z₀‖²`. -/
theorem variational_pointwise_sq_eq (γhat φhat ghat z : ℂ)
    (hden : filterDenom γhat φhat ≠ 0) :
    let z₀ := conj γhat * φhat / (filterDenom γhat φhat : ℂ) * ghat
    ‖γhat * z - φhat * ghat‖ ^ 2 + ‖(1 - φhat) * z‖ ^ 2 =
      filterDenom γhat φhat * ‖z - z₀‖ ^ 2 +
        (‖γhat * z₀ - φhat * ghat‖ ^ 2 + ‖(1 - φhat) * z₀‖ ^ 2) := by
  intro z₀
  apply Complex.ofReal_injective
  have hsq (w : ℂ) : (‖w‖ : ℂ) ^ 2 = w * conj w := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hden_eq : (filterDenom γhat φhat : ℂ) =
      γhat * conj γhat + (1 - φhat) * (1 - conj φhat) := by
    rw [filterDenom_def]
    push_cast
    rw [hsq γhat, hsq (1 - φhat), map_sub, map_one]
  push_cast
  simp only [hsq, z₀, map_sub, map_mul, map_div₀, map_one,
    Complex.conj_conj, Complex.conj_ofReal]
  rw [hden_eq]
  have hden_eq' : γhat * conj γhat + (1 - φhat) * (1 - conj φhat) ≠ 0 := by
    rwa [← hden_eq, Complex.ofReal_ne_zero]
  field_simp [hden_eq']
  ring

/-- Pointwise complex completion of the square for the unmollified-data variational functional
`‖γhat * z - ghat‖² + ‖(1 - φhat) * z‖²`, whose unique minimizer is
`z₀ = conj γhat / filterDenom γhat φhat * ghat` (without `φhat` in the numerator). -/
theorem variational_pointwise_sq_unmollified_eq (γhat φhat ghat z : ℂ)
    (hden : filterDenom γhat φhat ≠ 0) :
    let z₀ := conj γhat / (filterDenom γhat φhat : ℂ) * ghat
    ‖γhat * z - ghat‖ ^ 2 + ‖(1 - φhat) * z‖ ^ 2 =
      filterDenom γhat φhat * ‖z - z₀‖ ^ 2 +
        (‖γhat * z₀ - ghat‖ ^ 2 + ‖(1 - φhat) * z₀‖ ^ 2) := by
  intro z₀
  apply Complex.ofReal_injective
  have hsq (w : ℂ) : (‖w‖ : ℂ) ^ 2 = w * conj w := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hden_eq : (filterDenom γhat φhat : ℂ) =
      γhat * conj γhat + (1 - φhat) * (1 - conj φhat) := by
    rw [filterDenom_def]
    push_cast
    rw [hsq γhat, hsq (1 - φhat), map_sub, map_one]
  push_cast
  simp only [hsq, z₀, map_sub, map_mul, map_div₀, map_one,
    Complex.conj_conj, Complex.conj_ofReal]
  rw [hden_eq]
  have hden_eq' : γhat * conj γhat + (1 - φhat) * (1 - conj φhat) ≠ 0 := by
    rwa [← hden_eq, Complex.ofReal_ne_zero]
  field_simp [hden_eq']
  ring

/-! ### Bounded multipliers and `L²` norm-squared helpers -/

private lemma integrable_dilateMollifier {φ : Euc n → ℂ} (hφ₁ : Integrable φ) {β : ℝ}
    (hβ : 0 < β) :
    Integrable (dilateMollifier φ β) := by
  have heq : dilateMollifier φ β = ((β ^ n : ℝ)⁻¹ : ℂ) • (fun x : Euc n ↦ φ (β⁻¹ • x)) := by
    ext x
    rw [dilateMollifier_def, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact (hφ₁.comp_smul (inv_ne_zero hβ.ne')).smul _

private lemma memLp_two_bdd_mul {m w : Euc n → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hm_meas : AEStronglyMeasurable m volume) (hm_bdd : ∀ ξ : Euc n, ‖m ξ‖ ≤ C)
    (hw₂ : MemLp w 2 volume) :
    MemLp (fun ξ : Euc n ↦ m ξ * w ξ) 2 volume ∧
      eLpNorm (fun ξ : Euc n ↦ m ξ * w ξ) 2 volume ≤
        ENNReal.ofReal C * eLpNorm w 2 volume := by
  have hmeas : AEStronglyMeasurable (fun ξ : Euc n ↦ m ξ * w ξ) volume :=
    hm_meas.mul hw₂.aestronglyMeasurable
  have hdom : ∀ ξ : Euc n, ‖m ξ * w ξ‖ ≤ ‖((C : ℂ) • w) ξ‖ := by
    intro ξ
    rw [norm_mul, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (hm_bdd ξ) (norm_nonneg _)
  refine ⟨(hw₂.const_smul (C : ℂ)).mono hmeas (.of_forall hdom), ?_⟩
  calc
    eLpNorm (fun ξ : Euc n ↦ m ξ * w ξ) 2 volume
        ≤ eLpNorm ((C : ℂ) • w) 2 volume := eLpNorm_mono hmeas hdom
    _ = ‖(C : ℂ)‖ₑ * eLpNorm w 2 volume := eLpNorm_const_smul (C : ℂ) w 2 volume
    _ = ENNReal.ofReal C * eLpNorm w 2 volume := by
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hC]

private lemma integral_norm_sq_eq_norm_toLp_sq {w : Euc n → ℂ} (hw₂ : MemLp w 2 volume) :
    ∫ x : Euc n, ‖w x‖ ^ 2 = ‖hw₂.toLp w‖ ^ 2 := by
  have heLp : (eLpNorm w 2 volume) ^ (2 : ℝ) =
      ENNReal.ofReal (∫ x : Euc n, ‖w x‖ ^ 2) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hw₂.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    have hpow : ((∫⁻ x : Euc n, ‖w x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) =
        ∫⁻ x : Euc n, ‖w x‖ₑ ^ (2 : ℝ) := by
      rw [← ENNReal.rpow_mul]
      norm_num
    rw [hpow]
    have hnn : 0 ≤ᵐ[volume] fun x : Euc n ↦ ‖w x‖ ^ 2 := ae_of_all _ fun _ ↦ sq_nonneg _
    have hint : Integrable (fun x : Euc n ↦ ‖w x‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm hw₂.aestronglyMeasurable).mp hw₂
    rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      Real.rpow_two]
  have hnorm : ‖hw₂.toLp w‖ = (eLpNorm w 2 volume).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hw₂.coeFn_toLp]
  have hnn : 0 ≤ ∫ x : Euc n, ‖w x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  calc
    ∫ x : Euc n, ‖w x‖ ^ 2
        = (ENNReal.ofReal (∫ x : Euc n, ‖w x‖ ^ 2)).toReal := (ENNReal.toReal_ofReal hnn).symm
    _ = ((eLpNorm w 2 volume) ^ (2 : ℝ)).toReal := by rw [← heLp]
    _ = ((eLpNorm w 2 volume).toReal) ^ 2 := by
          rw [← ENNReal.toReal_rpow, Real.rpow_two]
    _ = ‖hw₂.toLp w‖ ^ 2 := by rw [hnorm]

private lemma integral_norm_sq_eq_of_fourier_toLp_ae {w W : Euc n → ℂ} (hw₂ : MemLp w 2 volume)
    (hW : (𝓕 (hw₂.toLp w) : Lp ℂ 2 (volume : Measure (Euc n))) =ᵐ[volume] W) :
    Integrable (fun ξ : Euc n ↦ ‖W ξ‖ ^ 2) ∧
      ∫ x : Euc n, ‖w x‖ ^ 2 = ∫ ξ : Euc n, ‖W ξ‖ ^ 2 := by
  set q : Lp ℂ 2 (volume : Measure (Euc n)) := 𝓕 (hw₂.toLp w)
  have hq₂ : MemLp (q : Euc n → ℂ) 2 volume := Lp.memLp q
  have hq_toLp : hq₂.toLp (q : Euc n → ℂ) = q := Lp.ext hq₂.coeFn_toLp
  have hint_q : Integrable (fun ξ : Euc n ↦ ‖(q : Euc n → ℂ) ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hq₂.aestronglyMeasurable).mp hq₂
  have hcongr : (fun ξ : Euc n ↦ ‖(q : Euc n → ℂ) ξ‖ ^ 2) =ᵐ[volume]
      fun ξ : Euc n ↦ ‖W ξ‖ ^ 2 :=
    hW.mono fun ξ hξ ↦ by dsimp only; rw [hξ]
  refine ⟨hint_q.congr hcongr, ?_⟩
  rw [integral_norm_sq_eq_norm_toLp_sq hw₂, ← Lp.norm_fourier_eq (hw₂.toLp w)]
  change ‖q‖ ^ 2 = _
  rw [← hq_toLp, ← integral_norm_sq_eq_norm_toLp_sq hq₂]
  exact integral_congr_ae hcongr

/-! ### Young's `L¹ ⋆ L² → L²` inequality and `L²` Fourier convolution identity -/

private lemma eLpNorm_two_lintegral_enorm_conv_le {a w : Euc n → ℂ}
    (ha₁ : Integrable a) (hw₂ : MemLp w 2 volume) :
    AEMeasurable (fun x : Euc n ↦ ∫⁻ y : Euc n, ‖a (x - y)‖ₑ * ‖w y‖ₑ) volume ∧
      eLpNorm (fun x : Euc n ↦ ∫⁻ y : Euc n, ‖a (x - y)‖ₑ * ‖w y‖ₑ) 2 volume ≤
        eLpNorm a 1 volume * eLpNorm w 2 volume := by
  let k : Euc n → Euc n → ℝ≥0∞ := fun x y ↦ ‖a (x - y)‖ₑ
  have hsub : AEStronglyMeasurable (fun p : Euc n × Euc n ↦ a (p.1 - p.2))
      (volume.prod volume) :=
    ha₁.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_of_right_invariant volume volume)
  have hk : AEMeasurable (Function.uncurry k) (volume.prod volume) := hsub.eNorm
  have hg : AEMeasurable (fun y : Euc n ↦ ‖w y‖ₑ) volume := hw₂.aestronglyMeasurable.eNorm
  have hmeas : AEMeasurable (fun x : Euc n ↦ ∫⁻ y : Euc n, k x y * ‖w y‖ₑ) volume :=
    (hk.mul hg.comp_snd).lintegral_prod_right'
  have hrow : ∀ᵐ x : Euc n, ∫⁻ y : Euc n, k x y ≤ eLpNorm a 1 volume := .of_forall fun x ↦ by
    dsimp only [k]
    rw [lintegral_sub_left_eq_self (fun z : Euc n ↦ ‖a z‖ₑ) x,
      eLpNorm_one_eq_lintegral_eNorm ha₁.aestronglyMeasurable]
  have hcol : ∀ᵐ y : Euc n, ∫⁻ x : Euc n, k x y ≤ eLpNorm a 1 volume := .of_forall fun y ↦ by
    dsimp only [k]
    rw [lintegral_sub_right_eq_self (fun z : Euc n ↦ ‖a z‖ₑ) y,
      eLpNorm_one_eq_lintegral_eNorm ha₁.aestronglyMeasurable]
  refine ⟨hmeas, ?_⟩
  have hschur := TauCeti.eLpNorm_lintegral_mul_le hk hg (p := 2) (by norm_num) hrow hcol
  have hpow : (eLpNorm a 1 volume) ^ (1 - (2 : ℝ≥0∞).toReal⁻¹) *
      (eLpNorm a 1 volume) ^ (2 : ℝ≥0∞).toReal⁻¹ = eLpNorm a 1 volume := by
    simp only [ENNReal.toReal_ofNat]
    have htop : eLpNorm a 1 volume ≠ ∞ := (memLp_one_iff_integrable.mpr ha₁).eLpNorm_lt_top.ne
    rcases eq_or_ne (eLpNorm a 1 volume) 0 with h0 | h0
    · rw [h0]
      norm_num
    · rw [← ENNReal.rpow_add _ _ h0 htop, sub_add_cancel, ENNReal.rpow_one]
  rw [hpow, eLpNorm_eNorm w hw₂.aestronglyMeasurable] at hschur
  exact hschur

/-- Young's `L¹ ⋆ L² → L²` norm bound: for `a ∈ L¹(ℝⁿ)` and `v ∈ L²(ℝⁿ)`,
`eLpNorm (a ⋆ v) 2 volume ≤ eLpNorm a 1 volume * eLpNorm v 2 volume`. -/
theorem eLpNorm_two_convolution_le {a v : Euc n → ℂ} (ha₁ : Integrable a)
    (hv₂ : MemLp v 2 volume) :
    eLpNorm (a ⋆[ContinuousLinearMap.mul ℂ ℂ] v) 2 volume ≤
      eLpNorm a 1 volume * eLpNorm v 2 volume := by
  have hmeas := ha₁.aestronglyMeasurable.convolution (ContinuousLinearMap.mul ℂ ℂ)
    hv₂.aestronglyMeasurable
  have hpt : ∀ x : Euc n,
      ‖(a ⋆[ContinuousLinearMap.mul ℂ ℂ] v) x‖ₑ ≤
        ‖∫⁻ y : Euc n, ‖a (x - y)‖ₑ * ‖v y‖ₑ‖ₑ := by
    intro x
    rw [eNorm_eq_self, MeasureTheory.convolution_mul_swap]
    exact (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y ↦ eNorm_mul _ _)
  exact (eLpNorm_mono_eNorm hmeas hpt).trans (eLpNorm_two_lintegral_enorm_conv_le ha₁ hv₂).2

/-- Young's `L¹ ⋆ L² → L²` membership: if `a ∈ L¹(ℝⁿ)` and `v ∈ L²(ℝⁿ)`, then `a ⋆ v ∈ L²(ℝⁿ)`. -/
theorem memLp_two_convolution_of_integrable_left {a v : Euc n → ℂ} (ha₁ : Integrable a)
    (hv₂ : MemLp v 2 volume) :
    MemLp (a ⋆[ContinuousLinearMap.mul ℂ ℂ] v) 2 volume :=
  memLp_iff.mpr ((eLpNorm_two_convolution_le ha₁ hv₂).trans_lt
    (ENNReal.mul_lt_top (memLp_one_iff_integrable.mpr ha₁).eLpNorm_lt_top hv₂.eLpNorm_lt_top))

private lemma convolution_sub_ae_eq {a v w : Euc n → ℂ} (ha₁ : Integrable a)
    (hv₂ : MemLp v 2 volume) (hw₂ : MemLp w 2 volume) :
    (a ⋆[ContinuousLinearMap.mul ℂ ℂ] v) - (a ⋆[ContinuousLinearMap.mul ℂ ℂ] w) =ᵐ[volume]
      a ⋆[ContinuousLinearMap.mul ℂ ℂ] (v - w) := by
  have hae (u : Euc n → ℂ) (hu₂ : MemLp u 2 volume) :
      ∀ᵐ x : Euc n, ConvolutionExistsAt a u x (ContinuousLinearMap.mul ℂ ℂ) volume := by
    let F : Euc n → ℝ≥0∞ := fun x ↦ ∫⁻ y : Euc n, ‖a (x - y)‖ₑ * ‖u y‖ₑ
    obtain ⟨hF_meas, hF_le⟩ := eLpNorm_two_lintegral_enorm_conv_le ha₁ hu₂
    have hF_lt : eLpNorm F 2 volume < ∞ := hF_le.trans_lt
      (ENNReal.mul_lt_top (memLp_one_iff_integrable.mpr ha₁).eLpNorm_lt_top hu₂.eLpNorm_lt_top)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hF_meas.aestronglyMeasurable] at hF_lt
    simp only [ENNReal.toReal_ofNat, eNorm_eq_self] at hF_lt
    have hint_lt : ∫⁻ x : Euc n, F x ^ (2 : ℝ) ≠ ∞ := by
      intro htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hF_lt
      exact lt_irrefl _ hF_lt
    filter_upwards [ae_lt_top' (hF_meas.pow_const (2 : ℝ)) hint_lt] with x hx
    have hx_lt : F x < ∞ := by
      by_contra hge
      change F x ^ (2 : ℝ) < ∞ at hx
      rw [top_unique (not_lt.mp hge), ENNReal.top_rpow_of_pos (by norm_num)] at hx
      exact lt_irrefl _ hx
    rw [convolutionExistsAt_iff_integrable_swap]
    refine ⟨ha₁.aestronglyMeasurable.convolution_integrand_swap_snd
      (ContinuousLinearMap.mul ℂ ℂ) hu₂.aestronglyMeasurable x, ?_⟩
    simpa only [HasFiniteIntegral, ContinuousLinearMap.mul_apply', eNorm_mul] using hx_lt
  filter_upwards [hae v hv₂, hae w hw₂] with x hxv hxw
  simp only [Pi.sub_apply, MeasureTheory.convolution_mul]
  have hsub : (fun t : Euc n ↦ a t * (v (x - t) - w (x - t))) =
      fun t : Euc n ↦ a t * v (x - t) - a t * w (x - t) := by
    ext t
    exact mul_sub (a t) (v (x - t)) (w (x - t))
  rw [hsub]
  exact (integral_sub hxv hxw).symm

private lemma tendsto_indicator_closedBall_toLp {v : Euc n → ℂ} (hv₂ : MemLp v 2 volume) :
    Tendsto (fun k : ℕ ↦
      (hv₂.indicator (s := closedBall (0 : Euc n) k)
        measurableSet_closedBall.nullMeasurableSet).toLp
        ((closedBall (0 : Euc n) k).indicator v))
      atTop (𝓝 (hv₂.toLp v)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let vk : ℕ → Euc n → ℂ := fun k ↦ (closedBall (0 : Euc n) k).indicator v
  have hvk (k : ℕ) : MemLp (vk k) 2 volume :=
    hv₂.indicator (s := closedBall (0 : Euc n) k) measurableSet_closedBall.nullMeasurableSet
  have hnorm_eq (k : ℕ) :
      ‖(hvk k).toLp (vk k) - hv₂.toLp v‖ =
        Real.sqrt (∫ x : Euc n, ‖vk k x - v x‖ ^ 2) := by
    have hsub : (hvk k).toLp (vk k) - hv₂.toLp v = ((hvk k).sub hv₂).toLp (vk k - v) :=
      (MemLp.toLp_sub (hvk k) hv₂).symm
    rw [hsub, ← Real.sqrt_sq (norm_nonneg _), ← integral_norm_sq_eq_norm_toLp_sq ((hvk k).sub hv₂)]
    rfl
  change Tendsto (fun k : ℕ ↦ ‖(hvk k).toLp (vk k) - hv₂.toLp v‖) atTop (𝓝 0)
  simp_rw [hnorm_eq]
  have hint_lim : Tendsto (fun k : ℕ ↦ ∫ x : Euc n, ‖vk k x - v x‖ ^ 2) atTop (𝓝 0) := by
    have hlim := tendsto_integral_of_dominated_convergence
      (F := fun (k : ℕ) (x : Euc n) ↦ ‖vk k x - v x‖ ^ 2)
      (f := fun _ : Euc n ↦ (0 : ℝ)) (fun x : Euc n ↦ ‖v x‖ ^ 2)
      (fun k ↦ (((hvk k).sub hv₂).aestronglyMeasurable.norm.pow 2))
      ((memLp_two_iff_integrable_sq_norm hv₂.aestronglyMeasurable).mp hv₂)
      (fun k ↦ .of_forall fun x ↦ by
        by_cases hx : x ∈ closedBall (0 : Euc n) k <;> simp [vk, hx])
      (.of_forall fun x ↦ by
        refine tendsto_const_nhds.congr' ?_
        rw [Filter.EventuallyEq, Filter.eventually_atTop]
        refine ⟨⌈‖x‖⌉₊, fun k hk ↦ ?_⟩
        have hx : x ∈ closedBall (0 : Euc n) k := by
          rw [mem_closedBall_zero_iff]
          exact (Nat.le_ceil ‖x‖).trans (Nat.cast_le.mpr hk)
        simp [vk, hx])
    simpa only [integral_zero] using hlim
  simpa only [Function.comp_def, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hint_lim

/-- Plancherel convolution product formula on `L¹ × L²`: for `a ∈ L¹(ℝⁿ)` and `v ∈ L²(ℝⁿ)`, the
unitary `L²` Fourier transform of `a ⋆ v` agrees almost everywhere with `ξ ↦ 𝓕 a ξ * (𝓕 v) ξ`. -/
theorem fourier_toLp_convolution_ae_eq {a v : Euc n → ℂ} (ha₁ : Integrable a)
    (hv₂ : MemLp v 2 volume) :
    (𝓕 ((memLp_two_convolution_of_integrable_left ha₁ hv₂).toLp
        (a ⋆[ContinuousLinearMap.mul ℂ ℂ] v)) : Lp ℂ 2 (volume : Measure (Euc n))) =ᵐ[volume]
      fun ξ ↦ 𝓕 a ξ * (𝓕 (hv₂.toLp v) : Lp ℂ 2 (volume : Measure (Euc n))) ξ := by
  let vk : ℕ → Euc n → ℂ := fun k ↦ (closedBall (0 : Euc n) k).indicator v
  have hvk₂ (k : ℕ) : MemLp (vk k) 2 volume :=
    hv₂.indicator (s := closedBall (0 : Euc n) k) measurableSet_closedBall.nullMeasurableSet
  have hvk₁ (k : ℕ) : Integrable (vk k) volume :=
    memLp_one_iff_integrable.mp ((hvk₂ k).mono_exponent_of_measure_support_ne_top
      (fun x hx ↦ indicator_of_notMem hx v)
      (isCompact_closedBall (0 : Euc n) k).measure_lt_top.ne one_le_two)
  set cLp : Lp ℂ 2 (volume : Measure (Euc n)) :=
    (memLp_two_convolution_of_integrable_left ha₁ hv₂).toLp (a ⋆[ContinuousLinearMap.mul ℂ ℂ] v)
  let cLpk : ℕ → Lp ℂ 2 (volume : Measure (Euc n)) := fun k ↦
    (memLp_two_convolution_of_integrable_left ha₁ (hvk₂ k)).toLp
      (a ⋆[ContinuousLinearMap.mul ℂ ℂ] vk k)
  have hv_lim := tendsto_indicator_closedBall_toLp hv₂
  have hc_lim : Tendsto cLpk atTop (𝓝 cLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa only [mul_zero] using
        ((tendsto_iff_norm_sub_tendsto_zero.mp hv_lim).const_mul (eLpNorm a 1 volume).toReal))
    have hae_sub : (cLpk k - cLp : Lp ℂ 2 (volume : Measure (Euc n))) =ᵐ[volume]
        a ⋆[ContinuousLinearMap.mul ℂ ℂ] (vk k - v) := by
      refine (Lp.coeFn_sub _ _).trans ?_
      refine ((memLp_two_convolution_of_integrable_left ha₁ (hvk₂ k)).coeFn_toLp.sub
        (memLp_two_convolution_of_integrable_left ha₁ hv₂).coeFn_toLp).trans ?_
      exact convolution_sub_ae_eq ha₁ (hvk₂ k) hv₂
    have ha1_ne : eLpNorm a 1 volume ≠ ∞ := (memLp_one_iff_integrable.mpr ha₁).eLpNorm_lt_top.ne
    have hdiff_ne : eLpNorm (vk k - v) 2 volume ≠ ∞ := ((hvk₂ k).sub hv₂).eLpNorm_lt_top.ne
    rw [Lp.norm_def, eLpNorm_congr_ae hae_sub]
    have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ha1_ne hdiff_ne)
      (eLpNorm_two_convolution_le ha₁ ((hvk₂ k).sub hv₂))
    rw [ENNReal.toReal_mul] at hle
    have hv_norm : (eLpNorm (vk k - v) 2 volume).toReal =
        ‖(hvk₂ k).toLp (vk k) - hv₂.toLp v‖ := by
      rw [← MemLp.toLp_sub (hvk₂ k) hv₂, Lp.norm_def,
        eLpNorm_congr_ae ((hvk₂ k).sub hv₂).coeFn_toLp]
    rwa [hv_norm] at hle
  have hF_lim₁ : Tendsto (fun k : ℕ ↦ 𝓕 (cLpk k)) atTop (𝓝 (𝓕 cLp)) :=
    (ContinuousFourier.continuous_fourier.tendsto cLp).comp hc_lim
  let M : ℝ := ∫ x : Euc n, ‖a x‖
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  have ha_bdd : ∀ ξ : Euc n, ‖𝓕 a ξ‖ ≤ M := Real.norm_fourier_le_integral_norm a
  have hm₂ : MemLp
      (fun ξ : Euc n ↦ 𝓕 a ξ * (𝓕 (hv₂.toLp v) : Lp ℂ 2 (volume : Measure (Euc n))) ξ)
      2 volume :=
    (memLp_two_bdd_mul hM_nn ha₁.continuous_fourier.aestronglyMeasurable ha_bdd
      (Lp.memLp _)).1
  set mLp : Lp ℂ 2 (volume : Measure (Euc n)) := hm₂.toLp _
  have hF_lim₂ : Tendsto (fun k : ℕ ↦ 𝓕 (cLpk k)) atTop (𝓝 mLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa only [mul_zero] using
        ((tendsto_iff_norm_sub_tendsto_zero.mp hv_lim).const_mul M))
    have hcF_ae : (𝓕 (cLpk k) : Lp ℂ 2 (volume : Measure (Euc n))) =ᵐ[volume]
        fun ξ : Euc n ↦
          𝓕 a ξ * (𝓕 ((hvk₂ k).toLp (vk k)) : Lp ℂ 2 (volume : Measure (Euc n))) ξ := by
      have h1 := (ha₁.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ)
        (hvk₁ k)).coeFn_fourier_toLp (memLp_two_convolution_of_integrable_left ha₁ (hvk₂ k))
      have h2 := (hvk₁ k).coeFn_fourier_toLp (hvk₂ k)
      filter_upwards [h1, h2] with ξ hξ1 hξ2
      rw [hξ1, Real.fourier_mul_convolution_eq ha₁ (hvk₁ k) ξ, hξ2]
    set qk : Lp ℂ 2 (volume : Measure (Euc n)) := 𝓕 ((hvk₂ k).toLp (vk k)) - 𝓕 (hv₂.toLp v)
    have hae_diff : (𝓕 (cLpk k) - mLp : Lp ℂ 2 (volume : Measure (Euc n))) =ᵐ[volume]
        fun ξ : Euc n ↦ 𝓕 a ξ * (qk : Euc n → ℂ) ξ := by
      filter_upwards [Lp.coeFn_sub (𝓕 (cLpk k)) mLp, hcF_ae, hm₂.coeFn_toLp,
        Lp.coeFn_sub (𝓕 ((hvk₂ k).toLp (vk k))) (𝓕 (hv₂.toLp v))] with ξ h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply, mul_sub]
    have hmul_le := (memLp_two_bdd_mul hM_nn ha₁.continuous_fourier.aestronglyMeasurable
      ha_bdd (Lp.memLp qk)).2
    rw [Lp.norm_def, eLpNorm_congr_ae hae_diff]
    have hle := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top qk)) hmul_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_nn, ← Lp.norm_def] at hle
    have hqk_norm : ‖qk‖ = ‖(hvk₂ k).toLp (vk k) - hv₂.toLp v‖ := by
      change ‖(Lp.fourierTransformₗᵢ (Euc n) ℂ) ((hvk₂ k).toLp (vk k)) -
        (Lp.fourierTransformₗᵢ (Euc n) ℂ) (hv₂.toLp v)‖ = _
      rw [← (Lp.fourierTransformₗᵢ (Euc n) ℂ).map_sub]
      exact (Lp.fourierTransformₗᵢ (Euc n) ℂ).norm_map _
    rwa [hqk_norm] at hle
  have heq : 𝓕 cLp = mLp := tendsto_nhds_unique hF_lim₁ hF_lim₂
  rw [heq]
  exact hm₂.coeFn_toLp

/-! ### Explicit `L²` variational minimizers via `𝓕⁻` -/

/-- For constant resolution `β > 0`, `γ, φ ∈ L¹(ℝⁿ)` with `𝓕 γ 0 ≠ 0` and `IsAdmissibleMollifier φ`,
and data `g ∈ L²(ℝⁿ)`, the mollified Fourier filter product
`ξ ↦ deconvSymbol (𝓕 γ) (𝓕 φ) 1 (fun _ ↦ β) 0 ξ * (𝓕 g) ξ` belongs to `L²(ℝⁿ)`. -/
theorem memLp_two_deconvSymbol_mul_fourier {β : ℝ} (hβ : 0 < β) {γ φ g : Euc n → ℂ}
    (hγ₁ : Integrable γ) (hγ0 : 𝓕 γ 0 ≠ 0) (hφ₁ : Integrable φ)
    (hφ_adm : IsAdmissibleMollifier φ) (hg₂ : MemLp g 2 volume) :
    MemLp (fun ξ : Euc n ↦
      deconvSymbol (𝓕 γ) (𝓕 φ) 1 (fun _ ↦ β) 0 ξ *
        (𝓕 (hg₂.toLp g) : Lp ℂ 2 (volume : Measure (Euc n))) ξ) 2 volume := by
  obtain ⟨m, hm_pos, hm⟩ := exists_filterDenom_pos_lower_bound_of_integrable hγ₁ hγ0 hφ₁ hφ_adm hβ
  let C : ℝ := (1 / Real.sqrt m) * ∫ y : Euc n, ‖φ y‖
  have hC_nn : 0 ≤ C := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hmeas : AEStronglyMeasurable (deconvSymbol (𝓕 γ) (𝓕 φ) 1 (fun _ ↦ β) 0) volume :=
    aestronglyMeasurable_deconvSymbol 1 (fun _ ↦ β) 0 hγ₁.continuous_fourier.aestronglyMeasurable
      (hφ₁.continuous_fourier.comp (continuous_id.const_smul (1 * β))).aestronglyMeasurable
  have hbdd : ∀ ξ : Euc n, ‖deconvSymbol (𝓕 γ) (𝓕 φ) 1 (fun _ ↦ β) 0 ξ‖ ≤ C := by
    intro ξ
    rw [norm_deconvSymbol, one_mul, mul_div_right_comm]
    exact mul_le_mul (norm_div_filterDenom_le hm_pos (hm ξ))
      (Real.norm_fourier_le_integral_norm φ (β • ξ)) (norm_nonneg _) (by positivity)
  exact (memLp_two_bdd_mul hC_nn hmeas hbdd (Lp.memLp _)).1

/-- For constant resolution `β > 0`, `γ, φ ∈ L¹(ℝⁿ)` with `𝓕 γ 0 ≠ 0` and `IsAdmissibleMollifier φ`,
and data `g ∈ L²(ℝⁿ)`, the unmollified Fourier filter product
`ξ ↦ (conj (𝓕 γ ξ) / filterDenom (𝓕 γ ξ) (𝓕 φ (β • ξ))) * (𝓕 g) ξ` belongs to `L²(ℝⁿ)`. -/
theorem memLp_two_unmollifiedSymbol_mul_fourier {β : ℝ} (hβ : 0 < β) {γ φ g : Euc n → ℂ}
    (hγ₁ : Integrable γ) (hγ0 : 𝓕 γ 0 ≠ 0) (hφ₁ : Integrable φ)
    (hφ_adm : IsAdmissibleMollifier φ) (hg₂ : MemLp g 2 volume) :
    MemLp (fun ξ : Euc n ↦
      (conj (𝓕 γ ξ) / (filterDenom (𝓕 γ ξ) (𝓕 φ (β • ξ)) : ℂ)) *
        (𝓕 (hg₂.toLp g) : Lp ℂ 2 (volume : Measure (Euc n))) ξ) 2 volume := by
  obtain ⟨m, hm_pos, hm⟩ := exists_filterDenom_pos_lower_bound_of_integrable hγ₁ hγ0 hφ₁ hφ_adm hβ
  have hC_nn : 0 ≤ 1 / Real.sqrt m := by positivity
  have hmeas : AEStronglyMeasurable
      (fun ξ : Euc n ↦ conj (𝓕 γ ξ) / (filterDenom (𝓕 γ ξ) (𝓕 φ (β • ξ)) : ℂ)) volume := by
    have hnum : Continuous (fun ξ : Euc n ↦ conj (𝓕 γ ξ)) :=
      Complex.continuous_conj.comp hγ₁.continuous_fourier
    have hden : Continuous (fun ξ : Euc n ↦ (filterDenom (𝓕 γ ξ) (𝓕 φ (β • ξ)) : ℂ)) := by
      have hφs : Continuous (fun ξ : Euc n ↦ 𝓕 φ (β • ξ)) :=
        hφ₁.continuous_fourier.comp (continuous_id.const_smul β)
      simpa only [filterDenom_def, Function.comp_def, Pi.add_apply, Pi.pow_apply, Pi.sub_apply]
        using Complex.continuous_ofReal.comp
          ((hγ₁.continuous_fourier.norm.pow 2).add ((continuous_const.sub hφs).norm.pow 2))
    exact (hnum.div hden fun ξ ↦
      Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hm_pos (hm ξ)).ne').aestronglyMeasurable
  have hbdd : ∀ ξ : Euc n,
      ‖conj (𝓕 γ ξ) / (filterDenom (𝓕 γ ξ) (𝓕 φ (β • ξ)) : ℂ)‖ ≤ 1 / Real.sqrt m := by
    intro ξ
    rw [norm_div, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (filterDenom_nonneg _ _)]
    exact norm_div_filterDenom_le hm_pos (hm ξ)
  exact (memLp_two_bdd_mul hC_nn hmeas hbdd (Lp.memLp _)).1

/-- Explicit `L²(ℝⁿ)` minimizer of the constant-resolution variational mollification functional
`v ↦ ‖γ ⋆ v - φ_β ⋆ g‖_{L²}² + ‖(I - C_β) v‖_{L²}²`, defined as the inverse `L²` Fourier transform
`𝓕⁻` of `ξ ↦ deconvSymbol (𝓕 γ) (𝓕 φ) 1 (fun _ ↦ β) 0 ξ * (𝓕 g) ξ`. -/
def variationalMinimizerLp {β : ℝ} (hβ : 0 < β) {γ φ g : Euc n → ℂ}
    (hγ₁ : Integrable γ) (hγ0 : 𝓕 γ 0 ≠ 0) (hφ₁ : Integrable φ)
    (hφ_adm : IsAdmissibleMollifier φ) (hg₂ : MemLp g 2 volume) :
    Lp ℂ 2 (volume : Measure (Euc n)) :=
  𝓕⁻ ((memLp_two_deconvSymbol_mul_fourier hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂).toLp
    (fun ξ : Euc n ↦
      deconvSymbol (𝓕 γ) (𝓕 φ) 1 (fun _ ↦ β) 0 ξ *
        (𝓕 (hg₂.toLp g) : Lp ℂ 2 (volume : Measure (Euc n))) ξ))

/-- Definitional unfolding of `variationalMinimizerLp`. -/
theorem variationalMinimizerLp_def {β : ℝ} (hβ : 0 < β) {γ φ g : Euc n → ℂ}
    (hγ₁ : Integrable γ) (hγ0 : 𝓕 γ 0 ≠ 0) (hφ₁ : Integrable φ)
    (hφ_adm : IsAdmissibleMollifier φ) (hg₂ : MemLp g 2 volume) :
    variationalMinimizerLp hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂ =
      𝓕⁻ ((memLp_two_deconvSymbol_mul_fourier hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂).toLp
        (fun ξ : Euc n ↦
          deconvSymbol (𝓕 γ) (𝓕 φ) 1 (fun _ ↦ β) 0 ξ *
            (𝓕 (hg₂.toLp g) : Lp ℂ 2 (volume : Measure (Euc n))) ξ)) := by
  rfl

/-- Almost-everywhere formula for the `L²` Fourier transform of `variationalMinimizerLp`. -/
theorem variationalMinimizerLp_fourier_ae {β : ℝ} (hβ : 0 < β) {γ φ g : Euc n → ℂ}
    (hγ₁ : Integrable γ) (hγ0 : 𝓕 γ 0 ≠ 0) (hφ₁ : Integrable φ)
    (hφ_adm : IsAdmissibleMollifier φ) (hg₂ : MemLp g 2 volume) :
    (𝓕 (variationalMinimizerLp hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂) :
        Lp ℂ 2 (volume : Measure (Euc n))) =ᵐ[volume]
      fun ξ : Euc n ↦
        deconvSymbol (𝓕 γ) (𝓕 φ) 1 (fun _ ↦ β) 0 ξ *
          (𝓕 (hg₂.toLp g) : Lp ℂ 2 (volume : Measure (Euc n))) ξ := by
  rw [variationalMinimizerLp_def, FourierTransform.fourier_fourierInv_eq]
  exact (memLp_two_deconvSymbol_mul_fourier hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂).coeFn_toLp

/-- Explicit `L²(ℝⁿ)` minimizer of the unmollified-data variational functional
`v ↦ ‖γ ⋆ v - g‖_{L²}² + ‖(I - C_β) v‖_{L²}²`, defined as the inverse `L²` Fourier transform `𝓕⁻`
of `ξ ↦ (conj (𝓕 γ ξ) / filterDenom (𝓕 γ ξ) (𝓕 φ (β • ξ))) * (𝓕 g) ξ`. -/
def variationalUnmollifiedMinimizerLp {β : ℝ} (hβ : 0 < β) {γ φ g : Euc n → ℂ}
    (hγ₁ : Integrable γ) (hγ0 : 𝓕 γ 0 ≠ 0) (hφ₁ : Integrable φ)
    (hφ_adm : IsAdmissibleMollifier φ) (hg₂ : MemLp g 2 volume) :
    Lp ℂ 2 (volume : Measure (Euc n)) :=
  𝓕⁻ ((memLp_two_unmollifiedSymbol_mul_fourier hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂).toLp
    (fun ξ : Euc n ↦
      (conj (𝓕 γ ξ) / (filterDenom (𝓕 γ ξ) (𝓕 φ (β • ξ)) : ℂ)) *
        (𝓕 (hg₂.toLp g) : Lp ℂ 2 (volume : Measure (Euc n))) ξ))

/-- Definitional unfolding of `variationalUnmollifiedMinimizerLp`. -/
theorem variationalUnmollifiedMinimizerLp_def {β : ℝ} (hβ : 0 < β) {γ φ g : Euc n → ℂ}
    (hγ₁ : Integrable γ) (hγ0 : 𝓕 γ 0 ≠ 0) (hφ₁ : Integrable φ)
    (hφ_adm : IsAdmissibleMollifier φ) (hg₂ : MemLp g 2 volume) :
    variationalUnmollifiedMinimizerLp hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂ =
      𝓕⁻ ((memLp_two_unmollifiedSymbol_mul_fourier hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂).toLp
        (fun ξ : Euc n ↦
          (conj (𝓕 γ ξ) / (filterDenom (𝓕 γ ξ) (𝓕 φ (β • ξ)) : ℂ)) *
            (𝓕 (hg₂.toLp g) : Lp ℂ 2 (volume : Measure (Euc n))) ξ)) := by
  rfl

/-- Almost-everywhere formula for the `L²` Fourier transform of
`variationalUnmollifiedMinimizerLp`. -/
theorem variationalUnmollifiedMinimizerLp_fourier_ae {β : ℝ} (hβ : 0 < β) {γ φ g : Euc n → ℂ}
    (hγ₁ : Integrable γ) (hγ0 : 𝓕 γ 0 ≠ 0) (hφ₁ : Integrable φ)
    (hφ_adm : IsAdmissibleMollifier φ) (hg₂ : MemLp g 2 volume) :
    (𝓕 (variationalUnmollifiedMinimizerLp hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂) :
        Lp ℂ 2 (volume : Measure (Euc n))) =ᵐ[volume]
      fun ξ : Euc n ↦
        (conj (𝓕 γ ξ) / (filterDenom (𝓕 γ ξ) (𝓕 φ (β • ξ)) : ℂ)) *
          (𝓕 (hg₂.toLp g) : Lp ℂ 2 (volume : Measure (Euc n))) ξ := by
  rw [variationalUnmollifiedMinimizerLp_def, FourierTransform.fourier_fourierInv_eq]
  exact (memLp_two_unmollifiedSymbol_mul_fourier hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂).coeFn_toLp

/-! ### `L²` variational optimality and uniqueness (mollified and unmollified) -/

private lemma fourier_reg_sq_eq {β : ℝ} (hβ : 0 < β) {φ v : Euc n → ℂ}
    (hφ₁ : Integrable φ) (hv₂ : MemLp v 2 volume) :
    Integrable (fun ξ : Euc n ↦
        ‖(1 - 𝓕 φ (β • ξ)) * (𝓕 (hv₂.toLp v) : Lp ℂ 2 (volume : Measure (Euc n))) ξ‖ ^ 2) ∧
      ∫ x : Euc n, ‖v x - (dilateMollifier φ β ⋆[ContinuousLinearMap.mul ℂ ℂ] v) x‖ ^ 2 =
        ∫ ξ : Euc n,
          ‖(1 - 𝓕 φ (β • ξ)) * (𝓕 (hv₂.toLp v) : Lp ℂ 2 (volume : Measure (Euc n))) ξ‖ ^ 2 := by
  have hφβ₁ : Integrable (dilateMollifier φ β) := integrable_dilateMollifier hφ₁ hβ
  have hc₂ := memLp_two_convolution_of_integrable_left hφβ₁ hv₂
  have hsub₂ : MemLp (v - (dilateMollifier φ β ⋆[ContinuousLinearMap.mul ℂ ℂ] v)) 2 volume :=
    hv₂.sub hc₂
  refine integral_norm_sq_eq_of_fourier_toLp_ae hsub₂ ?_
  have htoLp : hsub₂.toLp (fun x : Euc n ↦
      v x - (dilateMollifier φ β ⋆[ContinuousLinearMap.mul ℂ ℂ] v) x) =
      hv₂.toLp v - hc₂.toLp _ :=
    MemLp.toLp_sub hv₂ hc₂
  rw [htoLp]
  change ((Lp.fourierTransformₗᵢ (Euc n) ℂ) (hv₂.toLp v - hc₂.toLp _) :
    Lp ℂ 2 (volume : Measure (Euc n))) =ᵐ[volume] _
  rw [(Lp.fourierTransformₗᵢ (Euc n) ℂ).map_sub]
  filter_upwards [Lp.coeFn_sub (𝓕 (hv₂.toLp v)) (𝓕 (hc₂.toLp _)),
    fourier_toLp_convolution_ae_eq hφβ₁ hv₂] with ξ h1 h2
  change ((𝓕 (hv₂.toLp v) - 𝓕 (hc₂.toLp _) : Lp ℂ 2 (volume : Measure (Euc n))) : Euc n → ℂ) ξ = _
  rw [h1, Pi.sub_apply, h2, fourier_dilateMollifier φ hβ ξ]
  ring

private lemma fourier_mollified_fid_sq_eq {β : ℝ} (hβ : 0 < β) {γ φ g v : Euc n → ℂ}
    (hγ₁ : Integrable γ) (hφ₁ : Integrable φ) (hg₂ : MemLp g 2 volume)
    (hv₂ : MemLp v 2 volume) :
    Integrable (fun ξ : Euc n ↦
        ‖𝓕 γ ξ * (𝓕 (hv₂.toLp v) : Lp ℂ 2 (volume : Measure (Euc n))) ξ -
          𝓕 φ (β • ξ) * (𝓕 (hg₂.toLp g) : Lp ℂ 2 (volume : Measure (Euc n))) ξ‖ ^ 2) ∧
      ∫ x : Euc n, ‖(γ ⋆[ContinuousLinearMap.mul ℂ ℂ] v) x -
          (dilateMollifier φ β ⋆[ContinuousLinearMap.mul ℂ ℂ] g) x‖ ^ 2 =
        ∫ ξ : Euc n, ‖𝓕 γ ξ * (𝓕 (hv₂.toLp v) : Lp ℂ 2 (volume : Measure (Euc n))) ξ -
          𝓕 φ (β • ξ) * (𝓕 (hg₂.toLp g) : Lp ℂ 2 (volume : Measure (Euc n))) ξ‖ ^ 2 := by
  have hφβ₁ : Integrable (dilateMollifier φ β) := integrable_dilateMollifier hφ₁ hβ
  have hc₁ := memLp_two_convolution_of_integrable_left hγ₁ hv₂
  have hc₂ := memLp_two_convolution_of_integrable_left hφβ₁ hg₂
  have hsub₂ := hc₁.sub hc₂
  refine integral_norm_sq_eq_of_fourier_toLp_ae hsub₂ ?_
  have htoLp : hsub₂.toLp (fun x : Euc n ↦
      (γ ⋆[ContinuousLinearMap.mul ℂ ℂ] v) x -
        (dilateMollifier φ β ⋆[ContinuousLinearMap.mul ℂ ℂ] g) x) =
      hc₁.toLp _ - hc₂.toLp _ :=
    MemLp.toLp_sub hc₁ hc₂
  rw [htoLp]
  change ((Lp.fourierTransformₗᵢ (Euc n) ℂ) (hc₁.toLp _ - hc₂.toLp _) :
    Lp ℂ 2 (volume : Measure (Euc n))) =ᵐ[volume] _
  rw [(Lp.fourierTransformₗᵢ (Euc n) ℂ).map_sub]
  filter_upwards [Lp.coeFn_sub (𝓕 (hc₁.toLp _)) (𝓕 (hc₂.toLp _)),
    fourier_toLp_convolution_ae_eq hγ₁ hv₂,
    fourier_toLp_convolution_ae_eq hφβ₁ hg₂] with ξ h1 h2 h3
  change ((𝓕 (hc₁.toLp _) - 𝓕 (hc₂.toLp _) : Lp ℂ 2 (volume : Measure (Euc n))) : Euc n → ℂ) ξ = _
  rw [h1, Pi.sub_apply, h2, h3, fourier_dilateMollifier φ hβ ξ]

private lemma fourier_unmollified_fid_sq_eq {γ g v : Euc n → ℂ}
    (hγ₁ : Integrable γ) (hg₂ : MemLp g 2 volume) (hv₂ : MemLp v 2 volume) :
    Integrable (fun ξ : Euc n ↦
        ‖𝓕 γ ξ * (𝓕 (hv₂.toLp v) : Lp ℂ 2 (volume : Measure (Euc n))) ξ -
          (𝓕 (hg₂.toLp g) : Lp ℂ 2 (volume : Measure (Euc n))) ξ‖ ^ 2) ∧
      ∫ x : Euc n, ‖(γ ⋆[ContinuousLinearMap.mul ℂ ℂ] v) x - g x‖ ^ 2 =
        ∫ ξ : Euc n, ‖𝓕 γ ξ * (𝓕 (hv₂.toLp v) : Lp ℂ 2 (volume : Measure (Euc n))) ξ -
          (𝓕 (hg₂.toLp g) : Lp ℂ 2 (volume : Measure (Euc n))) ξ‖ ^ 2 := by
  have hc₁ := memLp_two_convolution_of_integrable_left hγ₁ hv₂
  have hsub₂ := hc₁.sub hg₂
  refine integral_norm_sq_eq_of_fourier_toLp_ae hsub₂ ?_
  have htoLp : hsub₂.toLp (fun x : Euc n ↦
      (γ ⋆[ContinuousLinearMap.mul ℂ ℂ] v) x - g x) =
      hc₁.toLp _ - hg₂.toLp g :=
    MemLp.toLp_sub hc₁ hg₂
  rw [htoLp]
  change ((Lp.fourierTransformₗᵢ (Euc n) ℂ) (hc₁.toLp _ - hg₂.toLp g) :
    Lp ℂ 2 (volume : Measure (Euc n))) =ᵐ[volume] _
  rw [(Lp.fourierTransformₗᵢ (Euc n) ℂ).map_sub]
  filter_upwards [Lp.coeFn_sub (𝓕 (hc₁.toLp _)) (𝓕 (hg₂.toLp g)),
    fourier_toLp_convolution_ae_eq hγ₁ hv₂] with ξ h1 h2
  change ((𝓕 (hc₁.toLp _) - 𝓕 (hg₂.toLp g) : Lp ℂ 2 (volume : Measure (Euc n))) : Euc n → ℂ) ξ = _
  rw [h1, Pi.sub_apply, h2]

private lemma integrable_filterDenom_mul_sq {β : ℝ} {γ φ : Euc n → ℂ}
    (hγ₁ : Integrable γ) (hφ₁ : Integrable φ)
    (w₁ w₂ : Lp ℂ 2 (volume : Measure (Euc n))) :
    Integrable (fun ξ : Euc n ↦
      filterDenom (𝓕 γ ξ) (𝓕 φ (β • ξ)) * ‖(w₁ : Euc n → ℂ) ξ - (w₂ : Euc n → ℂ) ξ‖ ^ 2) := by
  have hdiff₂ : MemLp (w₁ - w₂ : Lp ℂ 2 (volume : Measure (Euc n))) 2 volume := Lp.memLp (w₁ - w₂)
  have hsq₀ : Integrable
      (fun ξ : Euc n ↦ ‖(w₁ - w₂ : Lp ℂ 2 (volume : Measure (Euc n))) ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hdiff₂.aestronglyMeasurable).mp hdiff₂
  have hsq : Integrable (fun ξ : Euc n ↦ ‖(w₁ : Euc n → ℂ) ξ - (w₂ : Euc n → ℂ) ξ‖ ^ 2) :=
    hsq₀.congr ((Lp.coeFn_sub w₁ w₂).mono fun ξ hξ ↦ by dsimp only; rw [hξ, Pi.sub_apply])
  let Mγ : ℝ := ∫ x : Euc n, ‖γ x‖
  let Mφ : ℝ := ∫ x : Euc n, ‖φ x‖
  have hden_meas : AEStronglyMeasurable
      (fun ξ : Euc n ↦ filterDenom (𝓕 γ ξ) (𝓕 φ (β • ξ))) volume := by
    have h1 := aestronglyMeasurable_filterDenom 1 (fun _ ↦ β) 0
      hγ₁.continuous_fourier.aestronglyMeasurable
      (hφ₁.continuous_fourier.comp (continuous_id.const_smul (1 * β))).aestronglyMeasurable
    simpa only [one_mul] using h1
  have hmeas := hden_meas.mul hsq.aestronglyMeasurable
  refine (hsq.const_mul (Mγ ^ 2 + (1 + Mφ) ^ 2)).mono' hmeas (.of_forall fun ξ ↦ ?_)
  have hden_le : filterDenom (𝓕 γ ξ) (𝓕 φ (β • ξ)) ≤ Mγ ^ 2 + (1 + Mφ) ^ 2 := by
    rw [filterDenom_def]
    have hγb : ‖𝓕 γ ξ‖ ≤ Mγ := Real.norm_fourier_le_integral_norm γ ξ
    have hφb : ‖(1 : ℂ) - 𝓕 φ (β • ξ)‖ ≤ 1 + Mφ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]
      exact add_le_add le_rfl (Real.norm_fourier_le_integral_norm φ (β • ξ))
    exact add_le_add (sq_le_sq' (by linarith [norm_nonneg (𝓕 γ ξ)]) hγb)
      (sq_le_sq' (by linarith [norm_nonneg ((1 : ℂ) - 𝓕 φ (β • ξ))]) hφb)
  rw [Real.norm_of_nonneg (mul_nonneg (filterDenom_nonneg _ _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right hden_le (sq_nonneg _)

private lemma le_iff_ae_eq_of_pythagorean {β : ℝ} (hβ : 0 < β) {γ φ u : Euc n → ℂ}
    (hγ₁ : Integrable γ) (hγ0 : 𝓕 γ 0 ≠ 0) (hφ₁ : Integrable φ)
    (hφ_adm : IsAdmissibleMollifier φ) (hu₂ : MemLp u 2 volume)
    (u₀ : Lp ℂ 2 (volume : Measure (Euc n))) {Ju Ju₀ : ℝ}
    (heq : Ju = Ju₀ + ∫ ξ : Euc n, filterDenom (𝓕 γ ξ) (𝓕 φ (β • ξ)) *
      ‖(𝓕 (hu₂.toLp u) : Lp ℂ 2 (volume : Measure (Euc n))) ξ -
        (𝓕 u₀ : Lp ℂ 2 (volume : Measure (Euc n))) ξ‖ ^ 2) :
    Ju ≤ Ju₀ ↔ u =ᵐ[volume] (u₀ : Euc n → ℂ) := by
  constructor
  · intro hle
    obtain ⟨m, hm_pos, hm⟩ :=
      exists_filterDenom_pos_lower_bound_of_integrable hγ₁ hγ0 hφ₁ hφ_adm hβ
    have hint := integrable_filterDenom_mul_sq (β := β) hγ₁ hφ₁ (𝓕 (hu₂.toLp u)) (𝓕 u₀)
    have hnn : 0 ≤ ∫ ξ : Euc n, filterDenom (𝓕 γ ξ) (𝓕 φ (β • ξ)) *
        ‖(𝓕 (hu₂.toLp u) : Lp ℂ 2 (volume : Measure (Euc n))) ξ -
          (𝓕 u₀ : Lp ℂ 2 (volume : Measure (Euc n))) ξ‖ ^ 2 :=
      integral_nonneg fun _ ↦ mul_nonneg (filterDenom_nonneg _ _) (sq_nonneg _)
    have hzero : ∫ ξ : Euc n, filterDenom (𝓕 γ ξ) (𝓕 φ (β • ξ)) *
        ‖(𝓕 (hu₂.toLp u) : Lp ℂ 2 (volume : Measure (Euc n))) ξ -
          (𝓕 u₀ : Lp ℂ 2 (volume : Measure (Euc n))) ξ‖ ^ 2 = 0 := by linarith
    have hae_zero := (integral_eq_zero_iff_of_nonneg
      (fun _ ↦ mul_nonneg (filterDenom_nonneg _ _) (sq_nonneg _)) hint).mp hzero
    have hF_eq : (𝓕 (hu₂.toLp u) : Lp ℂ 2 (volume : Measure (Euc n))) = 𝓕 u₀ := by
      apply Lp.ext
      filter_upwards [hae_zero] with ξ hξ
      have hpos : 0 < filterDenom (𝓕 γ ξ) (𝓕 φ (β • ξ)) := lt_of_lt_of_le hm_pos (hm ξ)
      have hsq : ‖(𝓕 (hu₂.toLp u) : Lp ℂ 2 (volume : Measure (Euc n))) ξ -
          (𝓕 u₀ : Lp ℂ 2 (volume : Measure (Euc n))) ξ‖ ^ 2 = 0 :=
        (mul_eq_zero.mp hξ).resolve_left hpos.ne'
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    have hu_eq : hu₂.toLp u = u₀ := by
      calc
        hu₂.toLp u = 𝓕⁻ (𝓕 (hu₂.toLp u)) := (FourierTransform.fourierInv_fourier_eq _).symm
        _ = 𝓕⁻ (𝓕 u₀) := by rw [hF_eq]
        _ = u₀ := FourierTransform.fourierInv_fourier_eq _
    exact hu₂.coeFn_toLp.symm.trans (by rw [hu_eq])
  · intro hae
    have hu_eq : hu₂.toLp u = u₀ := Lp.ext (hu₂.coeFn_toLp.trans hae)
    rw [heq, hu_eq]
    simp

/-- Exact `L²` Pythagorean decomposition for the constant-resolution variational mollification
functional `J(v) = ‖γ ⋆ v - φ_β ⋆ g‖_{L²}² + ‖(I - C_β) v‖_{L²}²` around
`u₀ = variationalMinimizerLp hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂`, valid for all `g, u ∈ L²(ℝⁿ)`. -/
theorem variationalFunctional_lp_eq_add {β : ℝ} (hβ : 0 < β) {γ φ g u : Euc n → ℂ}
    (hγ₁ : Integrable γ) (hγ0 : 𝓕 γ 0 ≠ 0) (hφ₁ : Integrable φ)
    (hφ_adm : IsAdmissibleMollifier φ) (hg₂ : MemLp g 2 volume)
    (hu₂ : MemLp u 2 volume) :
    let u₀ := variationalMinimizerLp hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂
    let φβ := dilateMollifier φ β
    let J := fun v : Euc n → ℂ ↦
      (∫ x : Euc n, ‖(γ ⋆[ContinuousLinearMap.mul ℂ ℂ] v) x -
          (φβ ⋆[ContinuousLinearMap.mul ℂ ℂ] g) x‖ ^ 2) +
        ∫ x : Euc n, ‖v x - (φβ ⋆[ContinuousLinearMap.mul ℂ ℂ] v) x‖ ^ 2
    J u = J u₀ +
      ∫ ξ : Euc n, filterDenom (𝓕 γ ξ) (𝓕 φ (β • ξ)) *
        ‖(𝓕 (hu₂.toLp u) : Lp ℂ 2 (volume : Measure (Euc n))) ξ -
          (𝓕 u₀ : Lp ℂ 2 (volume : Measure (Euc n))) ξ‖ ^ 2 := by
  intro u₀ φβ J
  obtain ⟨m, hm_pos, hm⟩ := exists_filterDenom_pos_lower_bound_of_integrable hγ₁ hγ0 hφ₁ hφ_adm hβ
  have hu₀₂ : MemLp (u₀ : Euc n → ℂ) 2 volume := Lp.memLp u₀
  have hu₀_toLp : hu₀₂.toLp (u₀ : Euc n → ℂ) = u₀ := Lp.ext hu₀₂.coeFn_toLp
  obtain ⟨hfid_u_int, hfid_u_eq⟩ := fourier_mollified_fid_sq_eq hβ hγ₁ hφ₁ hg₂ hu₂
  obtain ⟨hreg_u_int, hreg_u_eq⟩ := fourier_reg_sq_eq hβ hφ₁ hu₂
  obtain ⟨hfid_u₀_int, hfid_u₀_eq⟩ := fourier_mollified_fid_sq_eq hβ hγ₁ hφ₁ hg₂ hu₀₂
  obtain ⟨hreg_u₀_int, hreg_u₀_eq⟩ := fourier_reg_sq_eq hβ hφ₁ hu₀₂
  rw [hu₀_toLp] at hfid_u₀_int hfid_u₀_eq hreg_u₀_int hreg_u₀_eq
  have hJu₀_int : Integrable (fun a : Euc n ↦
      ‖𝓕 γ a * (𝓕 u₀ : Lp ℂ 2 (volume : Measure (Euc n))) a -
        𝓕 φ (β • a) * (𝓕 (hg₂.toLp g) : Lp ℂ 2 (volume : Measure (Euc n))) a‖ ^ 2 +
        ‖(1 - 𝓕 φ (β • a)) * (𝓕 u₀ : Lp ℂ 2 (volume : Measure (Euc n))) a‖ ^ 2) :=
    hfid_u₀_int.add hreg_u₀_int
  have hint_ex := integrable_filterDenom_mul_sq (β := β) hγ₁ hφ₁ (𝓕 (hu₂.toLp u)) (𝓕 u₀)
  dsimp only [J, φβ]
  rw [hfid_u_eq, hreg_u_eq, hfid_u₀_eq, hreg_u₀_eq, ← integral_add hfid_u_int hreg_u_int,
    ← integral_add hfid_u₀_int hreg_u₀_int, ← integral_add hJu₀_int hint_ex]
  refine integral_congr_ae ?_
  filter_upwards [variationalMinimizerLp_fourier_ae hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂] with ξ hu₀ξ
  have hu₀_val : (𝓕 u₀ : Lp ℂ 2 (volume : Measure (Euc n))) ξ =
      conj (𝓕 γ ξ) * 𝓕 φ (β • ξ) /
        (filterDenom (𝓕 γ ξ) (𝓕 φ (β • ξ)) : ℂ) *
          (𝓕 (hg₂.toLp g) : Lp ℂ 2 (volume : Measure (Euc n))) ξ := by
    rw [hu₀ξ, deconvSymbol_def, one_mul]
  rw [hu₀_val]
  have hpt := variational_pointwise_sq_eq (𝓕 γ ξ) (𝓕 φ (β • ξ))
    ((𝓕 (hg₂.toLp g) : Lp ℂ 2 (volume : Measure (Euc n))) ξ)
    ((𝓕 (hu₂.toLp u) : Lp ℂ 2 (volume : Measure (Euc n))) ξ)
    (lt_of_lt_of_le hm_pos (hm ξ)).ne'
  linarith

/-- Global `L²` optimality of `variationalMinimizerLp` for the constant-resolution variational
mollification functional over all competitors `u ∈ L²(ℝⁿ)`. -/
theorem variationalFunctional_lp_min {β : ℝ} (hβ : 0 < β) {γ φ g u : Euc n → ℂ}
    (hγ₁ : Integrable γ) (hγ0 : 𝓕 γ 0 ≠ 0) (hφ₁ : Integrable φ)
    (hφ_adm : IsAdmissibleMollifier φ) (hg₂ : MemLp g 2 volume)
    (hu₂ : MemLp u 2 volume) :
    let u₀ := variationalMinimizerLp hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂
    let φβ := dilateMollifier φ β
    (∫ x : Euc n, ‖(γ ⋆[ContinuousLinearMap.mul ℂ ℂ] u₀) x -
        (φβ ⋆[ContinuousLinearMap.mul ℂ ℂ] g) x‖ ^ 2) +
      (∫ x : Euc n, ‖(u₀ : Euc n → ℂ) x - (φβ ⋆[ContinuousLinearMap.mul ℂ ℂ] u₀) x‖ ^ 2) ≤
    (∫ x : Euc n, ‖(γ ⋆[ContinuousLinearMap.mul ℂ ℂ] u) x -
        (φβ ⋆[ContinuousLinearMap.mul ℂ ℂ] g) x‖ ^ 2) +
      ∫ x : Euc n, ‖u x - (φβ ⋆[ContinuousLinearMap.mul ℂ ℂ] u) x‖ ^ 2 := by
  intro u₀ φβ
  have heq := variationalFunctional_lp_eq_add hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂ hu₂
  dsimp only at heq
  have hnn : 0 ≤ ∫ ξ : Euc n, filterDenom (𝓕 γ ξ) (𝓕 φ (β • ξ)) *
      ‖(𝓕 (hu₂.toLp u) : Lp ℂ 2 (volume : Measure (Euc n))) ξ -
        (𝓕 u₀ : Lp ℂ 2 (volume : Measure (Euc n))) ξ‖ ^ 2 :=
    integral_nonneg fun _ ↦ mul_nonneg (filterDenom_nonneg _ _) (sq_nonneg _)
  dsimp only [φβ, u₀]
  linarith

/-- Exact uniqueness characterization of `variationalMinimizerLp` in `L²(ℝⁿ)`: for every
`u ∈ L²(ℝⁿ)`, `J(u) ≤ J(u₀)` holds if and only if `u =ᵐ[volume] u₀`. -/
theorem variationalFunctional_lp_unique {β : ℝ} (hβ : 0 < β) {γ φ g u : Euc n → ℂ}
    (hγ₁ : Integrable γ) (hγ0 : 𝓕 γ 0 ≠ 0) (hφ₁ : Integrable φ)
    (hφ_adm : IsAdmissibleMollifier φ) (hg₂ : MemLp g 2 volume)
    (hu₂ : MemLp u 2 volume) :
    let u₀ := variationalMinimizerLp hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂
    let φβ := dilateMollifier φ β
    (∫ x : Euc n, ‖(γ ⋆[ContinuousLinearMap.mul ℂ ℂ] u) x -
        (φβ ⋆[ContinuousLinearMap.mul ℂ ℂ] g) x‖ ^ 2) +
      (∫ x : Euc n, ‖u x - (φβ ⋆[ContinuousLinearMap.mul ℂ ℂ] u) x‖ ^ 2) ≤
    (∫ x : Euc n, ‖(γ ⋆[ContinuousLinearMap.mul ℂ ℂ] u₀) x -
        (φβ ⋆[ContinuousLinearMap.mul ℂ ℂ] g) x‖ ^ 2) +
      (∫ x : Euc n, ‖(u₀ : Euc n → ℂ) x - (φβ ⋆[ContinuousLinearMap.mul ℂ ℂ] u₀) x‖ ^ 2) ↔
      u =ᵐ[volume] (u₀ : Euc n → ℂ) := by
  intro u₀ φβ
  exact le_iff_ae_eq_of_pythagorean hβ hγ₁ hγ0 hφ₁ hφ_adm hu₂ u₀
    (variationalFunctional_lp_eq_add hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂ hu₂)

/-- Exact `L²` Pythagorean decomposition for the unmollified-data variational functional
`J_unmoll(v) = ‖γ ⋆ v - g‖_{L²}² + ‖(I - C_β) v‖_{L²}²` around
`u₀ = variationalUnmollifiedMinimizerLp hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂` for all `g, u ∈ L²(ℝⁿ)`. -/
theorem variationalUnmollified_lp_eq_add {β : ℝ} (hβ : 0 < β) {γ φ g u : Euc n → ℂ}
    (hγ₁ : Integrable γ) (hγ0 : 𝓕 γ 0 ≠ 0) (hφ₁ : Integrable φ)
    (hφ_adm : IsAdmissibleMollifier φ) (hg₂ : MemLp g 2 volume)
    (hu₂ : MemLp u 2 volume) :
    let u₀ := variationalUnmollifiedMinimizerLp hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂
    let φβ := dilateMollifier φ β
    let J_unmoll := fun v : Euc n → ℂ ↦
      (∫ x : Euc n, ‖(γ ⋆[ContinuousLinearMap.mul ℂ ℂ] v) x - g x‖ ^ 2) +
        ∫ x : Euc n, ‖v x - (φβ ⋆[ContinuousLinearMap.mul ℂ ℂ] v) x‖ ^ 2
    J_unmoll u = J_unmoll u₀ +
      ∫ ξ : Euc n, filterDenom (𝓕 γ ξ) (𝓕 φ (β • ξ)) *
        ‖(𝓕 (hu₂.toLp u) : Lp ℂ 2 (volume : Measure (Euc n))) ξ -
          (𝓕 u₀ : Lp ℂ 2 (volume : Measure (Euc n))) ξ‖ ^ 2 := by
  intro u₀ φβ J_unmoll
  obtain ⟨m, hm_pos, hm⟩ := exists_filterDenom_pos_lower_bound_of_integrable hγ₁ hγ0 hφ₁ hφ_adm hβ
  have hu₀₂ : MemLp (u₀ : Euc n → ℂ) 2 volume := Lp.memLp u₀
  have hu₀_toLp : hu₀₂.toLp (u₀ : Euc n → ℂ) = u₀ := Lp.ext hu₀₂.coeFn_toLp
  obtain ⟨hfid_u_int, hfid_u_eq⟩ := fourier_unmollified_fid_sq_eq hγ₁ hg₂ hu₂
  obtain ⟨hreg_u_int, hreg_u_eq⟩ := fourier_reg_sq_eq hβ hφ₁ hu₂
  obtain ⟨hfid_u₀_int, hfid_u₀_eq⟩ := fourier_unmollified_fid_sq_eq hγ₁ hg₂ hu₀₂
  obtain ⟨hreg_u₀_int, hreg_u₀_eq⟩ := fourier_reg_sq_eq hβ hφ₁ hu₀₂
  rw [hu₀_toLp] at hfid_u₀_int hfid_u₀_eq hreg_u₀_int hreg_u₀_eq
  have hJu₀_int : Integrable (fun a : Euc n ↦
      ‖𝓕 γ a * (𝓕 u₀ : Lp ℂ 2 (volume : Measure (Euc n))) a -
        (𝓕 (hg₂.toLp g) : Lp ℂ 2 (volume : Measure (Euc n))) a‖ ^ 2 +
        ‖(1 - 𝓕 φ (β • a)) * (𝓕 u₀ : Lp ℂ 2 (volume : Measure (Euc n))) a‖ ^ 2) :=
    hfid_u₀_int.add hreg_u₀_int
  have hint_ex := integrable_filterDenom_mul_sq (β := β) hγ₁ hφ₁ (𝓕 (hu₂.toLp u)) (𝓕 u₀)
  dsimp only [J_unmoll, φβ]
  rw [hfid_u_eq, hreg_u_eq, hfid_u₀_eq, hreg_u₀_eq, ← integral_add hfid_u_int hreg_u_int,
    ← integral_add hfid_u₀_int hreg_u₀_int, ← integral_add hJu₀_int hint_ex]
  refine integral_congr_ae ?_
  filter_upwards [variationalUnmollifiedMinimizerLp_fourier_ae hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂]
    with ξ hu₀ξ
  rw [hu₀ξ]
  have hpt := variational_pointwise_sq_unmollified_eq (𝓕 γ ξ) (𝓕 φ (β • ξ))
    ((𝓕 (hg₂.toLp g) : Lp ℂ 2 (volume : Measure (Euc n))) ξ)
    ((𝓕 (hu₂.toLp u) : Lp ℂ 2 (volume : Measure (Euc n))) ξ)
    (lt_of_lt_of_le hm_pos (hm ξ)).ne'
  linarith

/-- Global `L²` optimality of `variationalUnmollifiedMinimizerLp` for the unmollified-data
variational functional over all competitors `u ∈ L²(ℝⁿ)`. -/
theorem variationalUnmollified_lp_min {β : ℝ} (hβ : 0 < β) {γ φ g u : Euc n → ℂ}
    (hγ₁ : Integrable γ) (hγ0 : 𝓕 γ 0 ≠ 0) (hφ₁ : Integrable φ)
    (hφ_adm : IsAdmissibleMollifier φ) (hg₂ : MemLp g 2 volume)
    (hu₂ : MemLp u 2 volume) :
    let u₀ := variationalUnmollifiedMinimizerLp hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂
    let φβ := dilateMollifier φ β
    (∫ x : Euc n, ‖(γ ⋆[ContinuousLinearMap.mul ℂ ℂ] u₀) x - g x‖ ^ 2) +
      (∫ x : Euc n, ‖(u₀ : Euc n → ℂ) x - (φβ ⋆[ContinuousLinearMap.mul ℂ ℂ] u₀) x‖ ^ 2) ≤
    (∫ x : Euc n, ‖(γ ⋆[ContinuousLinearMap.mul ℂ ℂ] u) x - g x‖ ^ 2) +
      ∫ x : Euc n, ‖u x - (φβ ⋆[ContinuousLinearMap.mul ℂ ℂ] u) x‖ ^ 2 := by
  intro u₀ φβ
  have heq := variationalUnmollified_lp_eq_add hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂ hu₂
  dsimp only at heq
  have hnn : 0 ≤ ∫ ξ : Euc n, filterDenom (𝓕 γ ξ) (𝓕 φ (β • ξ)) *
      ‖(𝓕 (hu₂.toLp u) : Lp ℂ 2 (volume : Measure (Euc n))) ξ -
        (𝓕 u₀ : Lp ℂ 2 (volume : Measure (Euc n))) ξ‖ ^ 2 :=
    integral_nonneg fun _ ↦ mul_nonneg (filterDenom_nonneg _ _) (sq_nonneg _)
  dsimp only [φβ, u₀]
  linarith

/-- Exact uniqueness characterization of `variationalUnmollifiedMinimizerLp` in `L²(ℝⁿ)`: for every
`u ∈ L²(ℝⁿ)`, `J_unmoll(u) ≤ J_unmoll(u₀)` holds if and only if `u =ᵐ[volume] u₀`. -/
theorem variationalUnmollified_lp_unique {β : ℝ} (hβ : 0 < β) {γ φ g u : Euc n → ℂ}
    (hγ₁ : Integrable γ) (hγ0 : 𝓕 γ 0 ≠ 0) (hφ₁ : Integrable φ)
    (hφ_adm : IsAdmissibleMollifier φ) (hg₂ : MemLp g 2 volume)
    (hu₂ : MemLp u 2 volume) :
    let u₀ := variationalUnmollifiedMinimizerLp hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂
    let φβ := dilateMollifier φ β
    (∫ x : Euc n, ‖(γ ⋆[ContinuousLinearMap.mul ℂ ℂ] u) x - g x‖ ^ 2) +
      (∫ x : Euc n, ‖u x - (φβ ⋆[ContinuousLinearMap.mul ℂ ℂ] u) x‖ ^ 2) ≤
    (∫ x : Euc n, ‖(γ ⋆[ContinuousLinearMap.mul ℂ ℂ] u₀) x - g x‖ ^ 2) +
      (∫ x : Euc n, ‖(u₀ : Euc n → ℂ) x - (φβ ⋆[ContinuousLinearMap.mul ℂ ℂ] u₀) x‖ ^ 2) ↔
      u =ᵐ[volume] (u₀ : Euc n → ℂ) := by
  intro u₀ φβ
  exact le_iff_ae_eq_of_pythagorean hβ hγ₁ hγ0 hφ₁ hφ_adm hu₂ u₀
    (variationalUnmollified_lp_eq_add hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂ hu₂)

/-! ### Bridge from `variationalMinimizerLp` to `reconstructOp` -/

/-- When `g ∈ L¹(ℝⁿ) ∩ L²(ℝⁿ)` and the Fourier-side product
`ξ ↦ deconvSymbol (𝓕 γ) (𝓕 φ) 1 (fun _ ↦ β) 0 ξ * 𝓕 g ξ` is integrable on `ℝⁿ`, the `L²`
variational minimizer `variationalMinimizerLp` agrees almost everywhere with the pointwise Fourier
reconstruction formula `reconstructOp (𝓕 γ) (𝓕 φ) 1 (fun _ ↦ β) g`. -/
theorem variationalMinimizerLp_ae_eq_reconstructOp_of_integrable {β : ℝ} (hβ : 0 < β)
    {γ φ g : Euc n → ℂ} (hγ₁ : Integrable γ) (hγ0 : 𝓕 γ 0 ≠ 0)
    (hφ₁ : Integrable φ) (hφ_adm : IsAdmissibleMollifier φ)
    (hg₁ : Integrable g) (hg₂ : MemLp g 2 volume)
    (hint : Integrable
      (fun ξ : Euc n ↦ deconvSymbol (𝓕 γ) (𝓕 φ) 1 (fun _ ↦ β) 0 ξ * 𝓕 g ξ)) :
    (variationalMinimizerLp hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂ : Euc n → ℂ) =ᵐ[volume]
      reconstructOp (𝓕 γ) (𝓕 φ) 1 (fun _ ↦ β) g := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  set u₀ : Lp ℂ 2 (volume : Measure (Euc n)) := variationalMinimizerLp hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂
  let ψ : Euc n → ℂ := fun ξ ↦ deconvSymbol (𝓕 γ) (𝓕 φ) 1 (fun _ ↦ β) 0 ξ * 𝓕 g ξ
  have hψ₁ : MemLp ψ 1 volume := memLp_one_iff_integrable.mpr hint
  set v₁ : Lp ℂ 1 (volume : Measure (Euc n)) := hψ₁.toLp ψ
  have hae_F : (𝓕 u₀ : Lp ℂ 2 (volume : Measure (Euc n))) =ᵐ[volume] (v₁ : Euc n → ℂ) := by
    filter_upwards [variationalMinimizerLp_fourier_ae hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂,
      hg₁.coeFn_fourier_toLp hg₂, hψ₁.coeFn_toLp] with ξ h1 h2 h3
    rw [h1, h2, h3]
  have hdist : 𝓕 (u₀ : 𝓢'(Euc n, ℂ)) = (v₁ : 𝓢'(Euc n, ℂ)) := by
    rw [Lp.fourier_toTemperedDistribution_eq u₀]
    ext θ
    simp only [Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hae_F.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  have hu₀_inv : (u₀ : Euc n → ℂ) =ᵐ[volume] 𝓕⁻ (v₁ : Euc n → ℂ) :=
    Lp.ae_eq_fourierInv_of_fourier_eq hdist
  refine hu₀_inv.trans (.of_forall fun x ↦ ?_)
  rw [Real.fourierInv_congr_ae hψ₁.coeFn_toLp x, Real.fourierInv_eq, reconstructOp_def]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  change 𝐞 ⟪ξ, x⟫ • ψ ξ = reconstructIntegrand (𝓕 γ) (𝓕 φ) 1 (fun _ ↦ β) g x ξ
  rw [Circle.smul_def, smul_eq_mul, real_inner_comm x ξ, reconstructIntegrand_def]
  dsimp only [ψ]
  rw [← mul_assoc, deconvSymbol_def, deconvSymbol_def]

/-- Under `γ ∈ L¹(ℝⁿ) ∩ L²(ℝⁿ)`, `g ∈ L¹(ℝⁿ) ∩ L²(ℝⁿ)`, `f ∈ L¹(ℝⁿ) ∩ L²(ℝⁿ)`, and
`𝓕 g = 𝓕 γ * 𝓕 f` almost everywhere, `variationalMinimizerLp` agrees almost everywhere with the
constant-resolution reconstruction operator `reconstructOp (𝓕 γ) (𝓕 φ) 1 (fun _ ↦ β) g`. -/
theorem variationalMinimizerLp_ae_eq_reconstructOp {β : ℝ} (hβ : 0 < β)
    {γ φ f g : Euc n → ℂ} (hγ₁ : Integrable γ) (hγ₂ : MemLp γ 2 volume) (hγ0 : 𝓕 γ 0 ≠ 0)
    (hφ₁ : Integrable φ) (hφ_adm : IsAdmissibleMollifier φ)
    (hg₁ : Integrable g) (hg₂ : MemLp g 2 volume)
    (hf₁ : Integrable f) (hf₂ : MemLp f 2 volume)
    (hg_fourier : ∀ᵐ ξ : Euc n, 𝓕 g ξ = 𝓕 γ ξ * 𝓕 f ξ) :
    (variationalMinimizerLp hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂ : Euc n → ℂ) =ᵐ[volume]
      reconstructOp (𝓕 γ) (𝓕 φ) 1 (fun _ ↦ β) g := by
  have hint0 := integrable_reconstructIntegrand_case1 (β := fun _ ↦ β) 0 zero_lt_one hβ
    (hγ₁.memLp_fourier_two hγ₂) hφ₁ hφ_adm hf₁ hf₂ hg_fourier
  have hint : Integrable
      (fun ξ : Euc n ↦ deconvSymbol (𝓕 γ) (𝓕 φ) 1 (fun _ ↦ β) 0 ξ * 𝓕 g ξ) := by
    refine hint0.congr (.of_forall fun ξ ↦ ?_)
    simp [reconstructIntegrand_def]
  exact variationalMinimizerLp_ae_eq_reconstructOp_of_integrable hβ hγ₁ hγ0 hφ₁ hφ_adm
    hg₁ hg₂ hint

end VariationalOptimality

end Papers.arxiv_2512_23342
