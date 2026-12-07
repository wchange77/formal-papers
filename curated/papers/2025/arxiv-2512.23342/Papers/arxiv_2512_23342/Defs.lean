module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mirza Karamehmedovic, Pierre Marechal, Martin Saebye Caroe, and Lara Baalbaki,
"Multi-resolution deconvolution", arXiv:2512.23342, https://arxiv.org/abs/2512.23342
(Inverse Problems, DOI: https://doi.org/10.1088/1361-6420/ae832b). Original paper copyright (c)
2025-2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Definitions for Multi-Resolution Deconvolution

Core objects and elementary properties for the variable-resolution variational mollification
framework of Karamehmedović, Maréchal, Carøe, and Baalbaki (*Multi-resolution deconvolution*,
`arXiv:2512.23342`):

* The Japanese-type bracket `⟨ξ⟩ = 1 + ‖ξ‖` (`Papers.«arxiv-2512.23342».bracket`) and the weighted
  Fourier-integrability space `Aˢ(ℝⁿ)` (`Papers.«arxiv-2512.23342».MemFourierWeightSpace`).
* The mollifier dilation `φ_β(x) = β⁻ⁿ φ(x / β)` (`Papers.«arxiv-2512.23342».dilateMollifier`) and
  its Fourier transform `𝓕 (φ_β) ξ = 𝓕 φ (β • ξ)`.
* The variable-resolution deconvolution filter symbol
  `p_{α,β}(x, ξ) = conj (𝓕 γ ξ) * 𝓕 φ (α β(x) ξ) / (‖𝓕 γ ξ‖² + ‖1 - 𝓕 φ (α β(x) ξ)‖²)`
  (`Papers.«arxiv-2512.23342».deconvSymbol`), the reconstruction operator `R_{α,β} g`
  (`Papers.«arxiv-2512.23342».reconstructOp`), and the Schwartz kernel `k_{α,β}(x, y)`
  (`Papers.«arxiv-2512.23342».deconvKernel`).
* The standing hypotheses from Section 2 (`Papers.«arxiv-2512.23342».IsBoundedResolution`,
  `Papers.«arxiv-2512.23342».IsAdmissibleMollifier`).

## Main declarations

* `Papers.«arxiv-2512.23342».bracket`, `Papers.«arxiv-2512.23342».bracket_pos`,
  `Papers.«arxiv-2512.23342».one_le_bracket`, `Papers.«arxiv-2512.23342».norm_le_bracket`:
  the weight `1 + ‖ξ‖` on `EuclideanSpace ℝ (Fin n)`.
* `Papers.«arxiv-2512.23342».MemFourierWeightSpace`: membership in `Aˢ(ℝⁿ)`, i.e.
  `Integrable (fun ξ ↦ ‖ξ‖ ^ s * ‖𝓕 u ξ‖)`.
* `Papers.«arxiv-2512.23342».dilateMollifier`, `Papers.«arxiv-2512.23342».fourier_dilateMollifier`:
  the mollifier dilation `β⁻ⁿ φ(β⁻¹ • x)` and its Fourier transform `𝓕 φ (β • ξ)`.
* `Papers.«arxiv-2512.23342».filterDenom`, `Papers.«arxiv-2512.23342».deconvSymbol`,
  `Papers.«arxiv-2512.23342».reconstructOp`, `Papers.«arxiv-2512.23342».deconvKernel`:
  the filter denominator, symbol, reconstruction operator, and Schwartz kernel.
* `Papers.«arxiv-2512.23342».IsBoundedResolution`,
  `Papers.«arxiv-2512.23342».IsAdmissibleMollifier`: standing assumptions on the spatially
  varying resolution function `β` and the mollifier `φ`.

## Source correspondence

* `main.tex` (Sections 1–2):
  - Section 1 (`\label{section:introduction}`): `Papers.«arxiv-2512.23342».dilateMollifier`,
    `Papers.«arxiv-2512.23342».fourier_dilateMollifier`, `Papers.«arxiv-2512.23342».reconstructOp`.
  - Section 2 (`\label{section:theo}`, Assumption 1, `\label{eqn:falpha}`):
    `Papers.«arxiv-2512.23342».IsBoundedResolution`,
    `Papers.«arxiv-2512.23342».IsAdmissibleMollifier`, `Papers.«arxiv-2512.23342».deconvSymbol`,
    `Papers.«arxiv-2512.23342».reconstructOp`, `Papers.«arxiv-2512.23342».bracket`,
    `Papers.«arxiv-2512.23342».MemFourierWeightSpace`, `Papers.«arxiv-2512.23342».deconvKernel`.
-/

public section

noncomputable section

open Complex MeasureTheory Module Real Set
open scoped ComplexConjugate Convolution ENNReal FourierTransform RealInnerProductSpace

namespace Papers.arxiv_2512_23342

/-- Ambient Euclidean space `ℝⁿ` modeled canonically as `EuclideanSpace ℝ (Fin n)`. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

section Bracket

variable {n : ℕ}

/-- The weight `⟨ξ⟩ = 1 + ‖ξ‖` on `ℝⁿ`. -/
def bracket (ξ : Euc n) : ℝ := 1 + ‖ξ‖

theorem bracket_def (ξ : Euc n) : bracket ξ = 1 + ‖ξ‖ := by rfl

@[simp, grind =]
theorem bracket_zero : bracket (0 : Euc n) = 1 := by
  simp [bracket]

/-- The bracket weight `1 + ‖ξ‖` is at least `1` everywhere. -/
theorem one_le_bracket (ξ : Euc n) : 1 ≤ bracket ξ :=
  le_add_of_nonneg_right (norm_nonneg ξ)

/-- The bracket weight `1 + ‖ξ‖` is strictly positive everywhere. -/
theorem bracket_pos (ξ : Euc n) : 0 < bracket ξ :=
  lt_of_lt_of_le zero_lt_one (one_le_bracket ξ)

/-- The bracket weight `1 + ‖ξ‖` is nonnegative everywhere. -/
theorem bracket_nonneg (ξ : Euc n) : 0 ≤ bracket ξ :=
  (bracket_pos ξ).le

/-- The Euclidean norm `‖ξ‖` is bounded above by `bracket ξ`. -/
theorem norm_le_bracket (ξ : Euc n) : ‖ξ‖ ≤ bracket ξ :=
  le_add_of_nonneg_left zero_le_one

/-- Continuity of `bracket : ℝⁿ → ℝ`. -/
theorem continuous_bracket : Continuous (bracket (n := n)) :=
  continuous_const.add continuous_norm

/-- Borel measurability of `bracket : ℝⁿ → ℝ`. -/
theorem measurable_bracket : Measurable (bracket (n := n)) :=
  continuous_bracket.measurable

/-- Membership in the Fourier-weighted space `Aˢ(ℝⁿ)`: functions `u : ℝⁿ → ℂ` for which
`ξ ↦ ‖ξ‖ ^ s * ‖𝓕 u ξ‖` is integrable on `ℝⁿ`. -/
def MemFourierWeightSpace (s : ℝ) (u : Euc n → ℂ) : Prop :=
  Integrable (fun ξ : Euc n ↦ ‖ξ‖ ^ s * ‖𝓕 u ξ‖)

theorem memFourierWeightSpace_iff (s : ℝ) (u : Euc n → ℂ) :
    MemFourierWeightSpace s u ↔ Integrable (fun ξ : Euc n ↦ ‖ξ‖ ^ s * ‖𝓕 u ξ‖) := by
  rfl

end Bracket

section MollifierDilation

variable {n : ℕ}

/-- The `L¹`-normalized mollifier dilation `φ_β(x) = β⁻ⁿ φ(β⁻¹ • x)` for `β : ℝ`. -/
def dilateMollifier (φ : Euc n → ℂ) (β : ℝ) (x : Euc n) : ℂ :=
  ((β ^ n : ℝ)⁻¹ : ℂ) * φ (β⁻¹ • x)

theorem dilateMollifier_def (φ : Euc n → ℂ) (β : ℝ) (x : Euc n) :
    dilateMollifier φ β x = ((β ^ n : ℝ)⁻¹ : ℂ) * φ (β⁻¹ • x) := by
  rfl

/-- For `β > 0`, the Fourier transform of the dilated mollifier `φ_β` is `ξ ↦ 𝓕 φ (β • ξ)`. -/
theorem fourier_dilateMollifier (φ : Euc n → ℂ) {β : ℝ} (hβ : 0 < β) (ξ : Euc n) :
    𝓕 (dilateMollifier φ β) ξ = 𝓕 φ (β • ξ) := by
  have hβne : β ≠ 0 := hβ.ne'
  have hfun : dilateMollifier φ β = ((β ^ n : ℝ)⁻¹ : ℂ) • (fun x ↦ φ (β⁻¹ • x)) := by
    ext x
    simp [dilateMollifier, smul_eq_mul]
  rw [hfun, Real.fourier_const_smul]
  dsimp only [Pi.smul_apply]
  rw [TauCeti.fourier_comp_smul]
  have hfin : Module.finrank ℝ (Euc n) = n := finrank_euclideanSpace_fin
  rw [hfin, inv_inv, inv_pow, abs_inv, abs_of_pos (pow_pos hβ n), inv_inv]
  rw [Complex.real_smul, smul_eq_mul, ← mul_assoc]
  have hpow : ((β ^ n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero n hβne)
  rw [inv_mul_cancel₀ hpow, one_mul]

end MollifierDilation

section StandingHypotheses

variable {n : ℕ}

/-- Standing assumption on the spatially varying resolution profile `β : ℝⁿ → ℝ`: there exist
constants `0 < c ≤ C` such that `c ≤ β x ≤ C` for all `x ∈ ℝⁿ`. -/
def IsBoundedResolution (β : Euc n → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ x : Euc n, c ≤ β x ∧ β x ≤ C

theorem isBoundedResolution_iff (β : Euc n → ℝ) :
    IsBoundedResolution β ↔ ∃ c C : ℝ, 0 < c ∧ ∀ x : Euc n, c ≤ β x ∧ β x ≤ C := by
  rfl

/-- Every bounded resolution profile is strictly positive at every point. -/
theorem IsBoundedResolution.pos {β : Euc n → ℝ} (hβ : IsBoundedResolution β) (x : Euc n) :
    0 < β x := by
  obtain ⟨c, _, hc, h⟩ := hβ
  exact lt_of_lt_of_le hc (h x).1

/-- The range of a bounded resolution profile is bounded below. -/
theorem IsBoundedResolution.bddBelow {β : Euc n → ℝ} (hβ : IsBoundedResolution β) :
    BddBelow (range β) := by
  obtain ⟨c, _, _, h⟩ := hβ
  exact ⟨c, by rintro _ ⟨x, rfl⟩; exact (h x).1⟩

/-- The range of a bounded resolution profile is bounded above. -/
theorem IsBoundedResolution.bddAbove {β : Euc n → ℝ} (hβ : IsBoundedResolution β) :
    BddAbove (range β) := by
  obtain ⟨_, C, _, h⟩ := hβ
  exact ⟨C, by rintro _ ⟨x, rfl⟩; exact (h x).2⟩

/-- On any nonempty domain `Ω`, the infimum `sInf (β '' Ω)` of a bounded resolution profile is
strictly positive. -/
theorem IsBoundedResolution.cInf_pos {β : Euc n → ℝ} (hβ : IsBoundedResolution β)
    {Ω : Set (Euc n)} (hΩ : Ω.Nonempty) : 0 < sInf (β '' Ω) := by
  obtain ⟨c, _, hc, h⟩ := hβ
  exact lt_of_lt_of_le hc (le_csInf (hΩ.image β) (by rintro _ ⟨x, _, rfl⟩; exact (h x).1))

/-- Standing admissibility assumption on a mollifier `φ : ℝⁿ → ℂ`: its Fourier transform attains
the value `1` if and only if `ξ = 0`. -/
def IsAdmissibleMollifier (φ : Euc n → ℂ) : Prop :=
  ∀ ξ : Euc n, 𝓕 φ ξ = 1 ↔ ξ = 0

theorem isAdmissibleMollifier_iff (φ : Euc n → ℂ) :
    IsAdmissibleMollifier φ ↔ ∀ ξ : Euc n, 𝓕 φ ξ = 1 ↔ ξ = 0 := by
  rfl

/-- An admissible mollifier satisfies `𝓕 φ 0 = 1`. -/
theorem IsAdmissibleMollifier.fourier_zero {φ : Euc n → ℂ} (hφ : IsAdmissibleMollifier φ) :
    𝓕 φ 0 = 1 :=
  (hφ 0).2 rfl

/-- For an admissible mollifier `φ`, `𝓕 φ ξ ≠ 1` whenever `ξ ≠ 0`. -/
theorem IsAdmissibleMollifier.fourier_ne_one {φ : Euc n → ℂ} (hφ : IsAdmissibleMollifier φ)
    {ξ : Euc n} (hξ : ξ ≠ 0) : 𝓕 φ ξ ≠ 1 :=
  fun h ↦ hξ ((hφ ξ).1 h)

end StandingHypotheses

section OperatorDefinitions

variable {n : ℕ}

/-- The nonnegative real denominator `|𝓕 γ ξ|² + |1 - 𝓕 φ (α β(x) ξ)|²` in the variational
mollification filter, written as a function of two complex values `γ̂` and `φ̂`. -/
def filterDenom (γhat φhat : ℂ) : ℝ :=
  ‖γhat‖ ^ 2 + ‖(1 : ℂ) - φhat‖ ^ 2

theorem filterDenom_def (γhat φhat : ℂ) :
    filterDenom γhat φhat = ‖γhat‖ ^ 2 + ‖(1 : ℂ) - φhat‖ ^ 2 := by
  rfl

/-- The variational filter denominator is nonnegative. -/
theorem filterDenom_nonneg (γhat φhat : ℂ) : 0 ≤ filterDenom γhat φhat := by
  unfold filterDenom
  positivity

/-- The squared modulus `‖γhat‖²` is bounded above by `filterDenom γhat φhat`. -/
theorem norm_sq_le_filterDenom (γhat φhat : ℂ) :
    ‖γhat‖ ^ 2 ≤ filterDenom γhat φhat :=
  le_add_of_nonneg_right (sq_nonneg _)

/-- The regularization penalty `‖1 - φhat‖²` is bounded above by `filterDenom γhat φhat`. -/
theorem norm_one_sub_sq_le_filterDenom (γhat φhat : ℂ) :
    ‖(1 : ℂ) - φhat‖ ^ 2 ≤ filterDenom γhat φhat :=
  le_add_of_nonneg_left (sq_nonneg _)

/-- The variable-resolution deconvolution filter symbol
`p_{α,β}(x, ξ) = conj (γ̂(ξ)) * φ̂(α β(x) ξ) / (|γ̂(ξ)|² + |1 - φ̂(α β(x) ξ)|²)`,
parameterized directly by the Fourier transforms `γhat` and `φhat` so that it applies both to
`L¹`/`L²` kernels and to general kernels with a.e. well-defined Fourier transform. -/
def deconvSymbol (γhat φhat : Euc n → ℂ) (α : ℝ) (β : Euc n → ℝ) (x ξ : Euc n) : ℂ :=
  conj (γhat ξ) * φhat ((α * β x) • ξ) /
    (filterDenom (γhat ξ) (φhat ((α * β x) • ξ)) : ℂ)

theorem deconvSymbol_def (γhat φhat : Euc n → ℂ) (α : ℝ) (β : Euc n → ℝ) (x ξ : Euc n) :
    deconvSymbol γhat φhat α β x ξ =
      conj (γhat ξ) * φhat ((α * β x) • ξ) /
        (filterDenom (γhat ξ) (φhat ((α * β x) • ξ)) : ℂ) := by
  rfl

/-- The Fourier-side integrand of the variable-resolution reconstruction operator `R_{α,β} g (x)`:
`ξ ↦ exp (2 π i ⟪x, ξ⟫) * p_{α,β}(x, ξ) * 𝓕 g ξ`. -/
def reconstructIntegrand (γhat φhat : Euc n → ℂ) (α : ℝ) (β : Euc n → ℝ)
    (g : Euc n → ℂ) (x ξ : Euc n) : ℂ :=
  (𝐞 ⟪x, ξ⟫ : ℂ) * deconvSymbol γhat φhat α β x ξ * 𝓕 g ξ

theorem reconstructIntegrand_def (γhat φhat : Euc n → ℂ) (α : ℝ) (β : Euc n → ℝ)
    (g : Euc n → ℂ) (x ξ : Euc n) :
    reconstructIntegrand γhat φhat α β g x ξ =
      (𝐞 ⟪x, ξ⟫ : ℂ) * deconvSymbol γhat φhat α β x ξ * 𝓕 g ξ := by
  rfl

/-- The variable-resolution reconstruction operator
`R_{α,β} g (x) = ∫ ξ, exp (2 π i ⟪x, ξ⟫) * p_{α,β}(x, ξ) * 𝓕 g ξ dξ`. -/
def reconstructOp (γhat φhat : Euc n → ℂ) (α : ℝ) (β : Euc n → ℝ)
    (g : Euc n → ℂ) (x : Euc n) : ℂ :=
  ∫ ξ : Euc n, reconstructIntegrand γhat φhat α β g x ξ

theorem reconstructOp_def (γhat φhat : Euc n → ℂ) (α : ℝ) (β : Euc n → ℝ)
    (g : Euc n → ℂ) (x : Euc n) :
    reconstructOp γhat φhat α β g x =
      ∫ ξ : Euc n, reconstructIntegrand γhat φhat α β g x ξ := by
  rfl

/-- The Schwartz kernel `k_{α,β}(x, y) = ∫ ξ, exp (2 π i ⟪ξ, x - y⟫) * p_{α,β}(x, ξ) dξ`
associated with the reconstruction operator `g ↦ R_{α,β} g`. -/
def deconvKernel (γhat φhat : Euc n → ℂ) (α : ℝ) (β : Euc n → ℝ) (x y : Euc n) : ℂ :=
  ∫ ξ : Euc n, (𝐞 ⟪ξ, x - y⟫ : ℂ) * deconvSymbol γhat φhat α β x ξ

theorem deconvKernel_def (γhat φhat : Euc n → ℂ) (α : ℝ) (β : Euc n → ℝ) (x y : Euc n) :
    deconvKernel γhat φhat α β x y =
      ∫ ξ : Euc n, (𝐞 ⟪ξ, x - y⟫ : ℂ) * deconvSymbol γhat φhat α β x ξ := by
  rfl

/-- Strong a.e. measurability of the frequency-dependent filter denominator. -/
theorem aestronglyMeasurable_filterDenom {γhat φhat : Euc n → ℂ} (α : ℝ) (β : Euc n → ℝ)
    (x : Euc n) (hγ : AEStronglyMeasurable γhat volume)
    (hφ : AEStronglyMeasurable (fun ξ : Euc n ↦ φhat ((α * β x) • ξ)) volume) :
    AEStronglyMeasurable (fun ξ : Euc n ↦ filterDenom (γhat ξ) (φhat ((α * β x) • ξ))) volume :=
  (hγ.norm.pow 2).add ((aestronglyMeasurable_const.sub hφ).norm.pow 2)

/-- Strong a.e. measurability of `ξ ↦ deconvSymbol γhat φhat α β x ξ` when `γhat` and the dilated
mollifier symbol are a.e. strongly measurable. -/
theorem aestronglyMeasurable_deconvSymbol {γhat φhat : Euc n → ℂ} (α : ℝ) (β : Euc n → ℝ)
    (x : Euc n) (hγ : AEStronglyMeasurable γhat volume)
    (hφ : AEStronglyMeasurable (fun ξ : Euc n ↦ φhat ((α * β x) • ξ)) volume) :
    AEStronglyMeasurable (deconvSymbol γhat φhat α β x) volume := by
  have hγ_mk := hγ.aemeasurable
  have hφ_mk := hφ.aemeasurable
  have hm : AEMeasurable (deconvSymbol γhat φhat α β x) volume := by
    unfold deconvSymbol filterDenom
    have hnum := (Complex.conjCLE.continuous.measurable.comp_aemeasurable hγ_mk).mul hφ_mk
    have hden : AEMeasurable
        (fun ξ : Euc n ↦ ((‖γhat ξ‖ ^ 2 + ‖(1 : ℂ) - φhat ((α * β x) • ξ)‖ ^ 2 : ℝ) : ℂ))
        volume :=
      Complex.measurable_ofReal.comp_aemeasurable
        ((hγ_mk.norm.pow_const 2).add ((aemeasurable_const.sub hφ_mk).norm.pow_const 2))
    exact hnum.div hden
  exact hm.aestronglyMeasurable

/-- Joint Borel measurability of `(x, ξ) ↦ deconvSymbol γhat φhat α β x ξ` when `γhat`, `φhat`,
and `β` are measurable. -/
theorem measurable_uncurry_deconvSymbol {γhat φhat : Euc n → ℂ} {β : Euc n → ℝ} (α : ℝ)
    (hγ : Measurable γhat) (hφ : Measurable φhat) (hβ : Measurable β) :
    Measurable (fun p : Euc n × Euc n ↦ deconvSymbol γhat φhat α β p.1 p.2) := by
  unfold deconvSymbol filterDenom
  have harg : Measurable (fun p : Euc n × Euc n ↦ (α * β p.1) • p.2) :=
    (measurable_const.mul (hβ.comp measurable_fst)).smul measurable_snd
  have hφp : Measurable (fun p : Euc n × Euc n ↦ φhat ((α * β p.1) • p.2)) := hφ.comp harg
  have hγp : Measurable (fun p : Euc n × Euc n ↦ γhat p.2) := hγ.comp measurable_snd
  have hnum : Measurable (fun p : Euc n × Euc n ↦ conj (γhat p.2) * φhat ((α * β p.1) • p.2)) :=
    (Complex.conjCLE.continuous.measurable.comp hγp).mul hφp
  have hden : Measurable (fun p : Euc n × Euc n ↦
      ((‖γhat p.2‖ ^ 2 + ‖(1 : ℂ) - φhat ((α * β p.1) • p.2)‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp
      ((hγp.norm.pow_const 2).add ((measurable_const.sub hφp).norm.pow_const 2))
  exact hnum.div hden

/-- Norm formula `‖deconvSymbol γhat φhat α β x ξ‖ = ‖γhat ξ‖ * ‖φhat (α β(x) ξ)‖ / filterDenom`. -/
theorem norm_deconvSymbol (γhat φhat : Euc n → ℂ) (α : ℝ) (β : Euc n → ℝ) (x ξ : Euc n) :
    ‖deconvSymbol γhat φhat α β x ξ‖ =
      ‖γhat ξ‖ * ‖φhat ((α * β x) • ξ)‖ /
        filterDenom (γhat ξ) (φhat ((α * β x) • ξ)) := by
  rw [deconvSymbol_def, norm_div, norm_mul, RCLike.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (filterDenom_nonneg _ _)]

/-- Elementary pointwise bound `|p_{α,β}(x, ξ)| ≤ |φ̂(α β(x) ξ)| / |γ̂(ξ)|` whenever `γ̂(ξ) ≠ 0`. -/
theorem norm_deconvSymbol_le_div_norm (γhat φhat : Euc n → ℂ) (α : ℝ) (β : Euc n → ℝ)
    (x ξ : Euc n) (hγ : γhat ξ ≠ 0) :
    ‖deconvSymbol γhat φhat α β x ξ‖ ≤ ‖φhat ((α * β x) • ξ)‖ / ‖γhat ξ‖ := by
  rw [norm_deconvSymbol]
  have hpos : 0 < ‖γhat ξ‖ := norm_pos_iff.mpr hγ
  have hden : ‖γhat ξ‖ ^ 2 ≤ filterDenom (γhat ξ) (φhat ((α * β x) • ξ)) :=
    norm_sq_le_filterDenom _ _
  have hden_pos : 0 < filterDenom (γhat ξ) (φhat ((α * β x) • ξ)) :=
    lt_of_lt_of_le (sq_pos_of_pos hpos) hden
  rw [div_le_div_iff₀ hden_pos hpos]
  calc
    ‖γhat ξ‖ * ‖φhat ((α * β x) • ξ)‖ * ‖γhat ξ‖
        = ‖φhat ((α * β x) • ξ)‖ * ‖γhat ξ‖ ^ 2 := by ring
    _ ≤ ‖φhat ((α * β x) • ξ)‖ * filterDenom (γhat ξ) (φhat ((α * β x) • ξ)) :=
        mul_le_mul_of_nonneg_left hden (norm_nonneg _)

/-- When `g = γ ⋆ f` with `γ, f ∈ L¹`, its Fourier transform is `𝓕 γ * 𝓕 f`. -/
theorem fourier_convolution_eq {γ f : Euc n → ℂ} (hγ : Integrable γ) (hf : Integrable f)
    (ξ : Euc n) :
    𝓕 (γ ⋆[ContinuousLinearMap.mul ℂ ℂ] f) ξ = 𝓕 γ ξ * 𝓕 f ξ :=
  Real.fourier_mul_convolution_eq hγ hf ξ

/-- Algebraic identity for the pointwise reconstruction error multiplier, yielding the sharp
modulus bound `‖1 - |γ̂|² φ̂ / (|γ̂|² + |1 - φ̂|²)‖ ≤ ‖1 - φ̂‖ * (1 + ‖1 - φ̂‖ / ‖γ̂‖²)`
whenever `γ̂ ≠ 0`. -/
theorem norm_one_sub_filter_le (γhat φhat : ℂ) (hγ : γhat ≠ 0) :
    ‖(1 : ℂ) - ((‖γhat‖ ^ 2 : ℝ) : ℂ) * φhat / (filterDenom γhat φhat : ℂ)‖ ≤
      ‖(1 : ℂ) - φhat‖ * (1 + ‖(1 : ℂ) - φhat‖ / ‖γhat‖ ^ 2) := by
  have hγpos : 0 < ‖γhat‖ := norm_pos_iff.mpr hγ
  have hγsq : 0 < ‖γhat‖ ^ 2 := sq_pos_of_pos hγpos
  have hden : ‖γhat‖ ^ 2 ≤ filterDenom γhat φhat := norm_sq_le_filterDenom γhat φhat
  have hden_pos : 0 < filterDenom γhat φhat := lt_of_lt_of_le hγsq hden
  have hden_ne : (filterDenom γhat φhat : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
  have hid :
      (1 : ℂ) - ((‖γhat‖ ^ 2 : ℝ) : ℂ) * φhat / (filterDenom γhat φhat : ℂ) =
        (((‖γhat‖ ^ 2 : ℝ) : ℂ) * ((1 : ℂ) - φhat) + ((‖(1 : ℂ) - φhat‖ ^ 2 : ℝ) : ℂ)) /
          (filterDenom γhat φhat : ℂ) := by
    field_simp [hden_ne]
    simp [filterDenom]
    ring
  rw [hid, norm_div, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
  have hnum :
      ‖((‖γhat‖ ^ 2 : ℝ) : ℂ) * ((1 : ℂ) - φhat) + ((‖(1 : ℂ) - φhat‖ ^ 2 : ℝ) : ℂ)‖ ≤
        ‖γhat‖ ^ 2 * ‖(1 : ℂ) - φhat‖ + ‖(1 : ℂ) - φhat‖ ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _)]
  calc
    ‖((‖γhat‖ ^ 2 : ℝ) : ℂ) * ((1 : ℂ) - φhat) + ((‖(1 : ℂ) - φhat‖ ^ 2 : ℝ) : ℂ)‖ /
        filterDenom γhat φhat
        ≤ (‖γhat‖ ^ 2 * ‖(1 : ℂ) - φhat‖ + ‖(1 : ℂ) - φhat‖ ^ 2) /
            filterDenom γhat φhat :=
          div_le_div_of_nonneg_right hnum hden_pos.le
    _ ≤ (‖γhat‖ ^ 2 * ‖(1 : ℂ) - φhat‖ + ‖(1 : ℂ) - φhat‖ ^ 2) / ‖γhat‖ ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) hγsq hden
    _ = ‖(1 : ℂ) - φhat‖ * (1 + ‖(1 : ℂ) - φhat‖ / ‖γhat‖ ^ 2) := by
          field_simp [hγsq.ne']

/-- Linearity of `reconstructOp` in the data when both integrands are integrable. -/
theorem reconstructOp_sub {γhat φhat : Euc n → ℂ} {α : ℝ} {β : Euc n → ℝ}
    {g₁ g₂ : Euc n → ℂ} (hg₁ : Integrable g₁) (hg₂ : Integrable g₂) (x : Euc n)
    (hi₁ : Integrable (reconstructIntegrand γhat φhat α β g₁ x))
    (hi₂ : Integrable (reconstructIntegrand γhat φhat α β g₂ x)) :
    reconstructOp γhat φhat α β (g₁ - g₂) x =
      reconstructOp γhat φhat α β g₁ x - reconstructOp γhat φhat α β g₂ x := by
  simp only [reconstructOp_def, ← integral_sub hi₁ hi₂]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [reconstructIntegrand_def, hg₁.fourier_sub hg₂, Pi.sub_apply]
  ring

end OperatorDefinitions

end Papers.arxiv_2512_23342
