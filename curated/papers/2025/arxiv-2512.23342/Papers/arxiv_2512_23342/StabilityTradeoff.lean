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

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Resolution vs. Stability Trade-Off via Schur's Test

Formalization of Theorem 4 (`\label{thm:stabilo-1}`) of Karamehmedović, Maréchal, Carøe, and
Baalbaki (*Multi-resolution deconvolution*, `arXiv:2512.23342`):

Given:
* a radial mollifier symbol `φ̂(ξ) = Φ(‖ξ‖)` satisfying `|Φ(t)| ≤ c (1 + t)^(-d)` for `t ≥ 0`
  with `c > 0` and `d > n + b`,
* a convolution kernel symbol satisfying `a⁻¹ ⟨ξ⟩^(-b) ≤ ‖γ̂(ξ)‖ ≤ a ⟨ξ⟩^b` (`a ≥ 1`, `b > 0`),
* a measurable domain `Ω ⊆ ℝⁿ` of finite positive Lebesgue measure `μ(Ω) < ∞`, and
* a bounded resolution function `β : ℝⁿ → ℝ` with `B := α * inf_{x ∈ Ω} β(x) ∈ (0, 1]`,

the Schwartz kernel
`k_{α,β}(x, y) = ∫ ξ, e^{2π i ⟪ξ, x - y⟫} * p_{α,β}(x, ξ) dξ`
is pointwise well-defined on `Ω × Ω` and satisfies uniform row and column `L¹(Ω)` bounds
`∫_{x ∈ Ω} ‖k_{α,β}(x, y)‖ dx ≤ C * B^(-n - b)` and
`∫_{y ∈ Ω} ‖k_{α,β}(x, y)‖ dy ≤ C * B^(-n - b)`,
where `C = a³ * c * μ(Ω) * (2 π^(n/2) / (Γ(n/2) * (d - n - b)))`.

By Schur's test (`TauCeti.eLpNorm_lintegral_mul_le`), the kernel integral operator
`g ↦ (x ↦ ∫ y in Ω, k_{α,β}(x, y) * g y)` (which represents `R_{α,β} g` for `g` supported on `Ω`
with `g ∈ L¹ ∩ L²` by Fubini's theorem) is bounded on `Lᵖ(Ω)` for every `p ∈ [1, ∞]` with norm
bound:
`‖f_{α,β,1} - f_{α,β,2}‖_{Lᵖ(Ω)} ≤ C * (α inf_{x ∈ Ω} β(x))^(-n - b) * ‖g₁ - g₂‖_{Lᵖ(Ω)}`.

Note on the regularity hypothesis `d > n + b`, two-sided bound `|Φ(t)| ≤ c (1 + t)^(-d)`, and the
Fubini identity:
In Theorem 4 of the paper, the proof writes the radial integral `∫ r^{n-1} (1 + r)^b (1 + B r)^(-d)`
using hypergeometric functions `Γ(d - b - n)` and `Γ(d - n)`, which requires `d > n + b` so the
integral converges, and requires a two-sided decay bound `|Φ(t)| ≤ c (1 + t)^(-d)` rather than a
one-sided upper bound `Φ(t) ≤ c (1 + t)^(-d)`. Our formalization exposes `n + b < d` and
`|Φ(t)| ≤ c (1 + t)^(-d)` explicitly, derives the sharp `O(B^(-n-b))` bound directly without
analytic continuation of `_2F_1`, and proves both the Schur row/column bounds, the `Lᵖ(Ω)` operator
norm bound for all `p ∈ [1, ∞]`, and the Fubini identity relating `reconstructOp` to the Schwartz
kernel integral `∫ y in Ω, k_{α,β}(x, y) * g y` when `g` is supported in `Ω`.

## Main declarations

* `Papers.«arxiv-2512.23342».norm_deconvSymbol_le_of_radial`: pointwise bound
  `‖p_{α,β}(x, ξ)‖ ≤ a³ c ⟨ξ⟩^b (1 + B ‖ξ‖)^(-d)` for `x ∈ Ω`.
* `Papers.«arxiv-2512.23342».norm_deconvKernel_le`: uniform pointwise bound on `‖k_{α,β}(x, y)‖`.
* `Papers.«arxiv-2512.23342».reconstructOp_eq_setIntegral_deconvKernel`: Fubini theorem identifying
  `R_{α,β} g (x)` with `∫ y in Ω, k_{α,β}(x, y) * g y` for `g ∈ L¹(Ω)`.
* `Papers.«arxiv-2512.23342».eLpNorm_kernelOp_sub_le`: **Theorem 4 (`\label{thm:stabilo-1}`)** —
  for all `p ∈ [1, ∞]`, `‖T_k g₁ - T_k g₂‖_{Lᵖ(Ω)} ≤ C * B^(-n-b) * ‖g₁ - g₂‖_{Lᵖ(Ω)}`.
* `Papers.«arxiv-2512.23342».eLpNorm_reconstructOp_sub_le_of_support`,
  `Papers.«arxiv-2512.23342».eLpNorm_reconstructOp_sub_le_cInf`: Theorem 4 stated directly for
  `R_{α,β} g₁ - R_{α,β} g₂` with `B ≤ α β(x)` and with `B = α * sInf (β '' Ω)`.
* `Papers.«arxiv-2512.23342».norm_deconvSymbol_le_of_radial_gt_dim`,
  `Papers.«arxiv-2512.23342».eLpNorm_reconstructOp_sub_le_cInf_of_gt_dim`: sharp `d > n` Theorem 4
  refinement avoiding high-frequency `⟨ξ⟩^b` loss.

## Source correspondence

* `main.tex`:
  - Section 2 (`p_{α,β}`, `k_{α,β}`):
    `Papers.«arxiv-2512.23342».norm_deconvSymbol_le_of_radial`,
    `Papers.«arxiv-2512.23342».norm_deconvSymbol_le_of_radial_gt_dim`,
    `Papers.«arxiv-2512.23342».norm_deconvKernel_le`,
    `Papers.«arxiv-2512.23342».reconstructOp_eq_setIntegral_deconvKernel`.
  - Theorem 4 (`\label{thm:stabilo-1}`): `Papers.«arxiv-2512.23342».eLpNorm_kernelOp_sub_le`,
    `Papers.«arxiv-2512.23342».eLpNorm_reconstructOp_sub_le_of_support`,
    `Papers.«arxiv-2512.23342».eLpNorm_reconstructOp_sub_le_cInf`,
    `Papers.«arxiv-2512.23342».eLpNorm_reconstructOp_sub_le_cInf_of_gt_dim`.

## Formalization notes

See `README.md#formalization-notes`, Item 4 (`d > n` / `d > n + b` and two-sided `|Φ(t)|`
decay in Theorem 4) and `Papers/arxiv-2512.23342/ErrataCounterexamples.lean`.
-/

public section

noncomputable section

open Complex MeasureTheory Module Real Set
open scoped ComplexConjugate ENNReal FourierTransform RealInnerProductSpace

namespace Papers.arxiv_2512_23342

section KernelBounds

variable {n : ℕ}

/-- Pointwise radial symbol bound: if `a ≥ 1`, `c ≥ 0`, `d ≥ 0`, `a⁻¹ ⟨ξ⟩^(-b) ≤ ‖γ̂(ξ)‖`,
`φ̂(ξ) = Φ(‖ξ‖)` with `|Φ(t)| ≤ c (1 + t)^(-d)` for `t ≥ 0`, and `0 < B ≤ α β(x)`, then
`‖p_{α,β}(x, ξ)‖ ≤ a³ c ⟨ξ⟩^b (1 + B ‖ξ‖)^(-d)`.
Since `|γ̂(ξ)| / (|γ̂(ξ)|² + |1 - Φ|²) ≤ 1 / |γ̂(ξ)| ≤ a ⟨ξ⟩^b` and `a ≤ a³` for `a ≥ 1`,
this holds without requiring the upper polynomial bound on `|γ̂(ξ)|`. -/
theorem norm_deconvSymbol_le_of_radial {γhat : Euc n → ℂ} {Φ : ℝ → ℝ} {β : Euc n → ℝ}
    {a b c d α B : ℝ} {x ξ : Euc n}
    (ha : 1 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (hB : 0 < B) (hBx : B ≤ α * β x)
    (hγ_low : a⁻¹ * (bracket ξ) ^ (-b) ≤ ‖γhat ξ‖)
    (hΦ_le : ∀ t ≥ 0, |Φ t| ≤ c * (1 + t) ^ (-d)) :
    ‖deconvSymbol γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β x ξ‖ ≤
      a ^ 3 * c * (bracket ξ) ^ b * (1 + B * ‖ξ‖) ^ (-d) := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hγ_pos : 0 < ‖γhat ξ‖ :=
    lt_of_lt_of_le (mul_pos (inv_pos.mpr ha_pos) (Real.rpow_pos_of_pos (bracket_pos ξ) _)) hγ_low
  have hγ_ne : γhat ξ ≠ 0 := norm_pos_iff.mp hγ_pos
  have hsym := norm_deconvSymbol_le_div_norm γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β x ξ hγ_ne
  have harg_nonneg : 0 ≤ ‖(α * β x) • ξ‖ := norm_nonneg _
  have hΦ_bound : ‖(Φ ‖(α * β x) • ξ‖ : ℂ)‖ ≤ c * (1 + B * ‖ξ‖) ^ (-d) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hnorm_smul : ‖(α * β x) • ξ‖ = (α * β x) * ‖ξ‖ := by
      have hαβ_pos : 0 < α * β x := lt_of_lt_of_le hB hBx
      rw [norm_smul, Real.norm_of_nonneg hαβ_pos.le]
    have h1 : (1 + (α * β x) * ‖ξ‖) ^ (-d) ≤ (1 + B * ‖ξ‖) ^ (-d) := by
      refine Real.rpow_le_rpow_of_nonpos (by linarith [mul_nonneg hB.le (norm_nonneg ξ)]) ?_
        (neg_nonpos.mpr hd)
      linarith [mul_le_mul_of_nonneg_right hBx (norm_nonneg ξ)]
    calc
      |Φ ‖(α * β x) • ξ‖| ≤ c * (1 + ‖(α * β x) • ξ‖) ^ (-d) := hΦ_le _ harg_nonneg
      _ = c * (1 + (α * β x) * ‖ξ‖) ^ (-d) := by rw [hnorm_smul]
      _ ≤ c * (1 + B * ‖ξ‖) ^ (-d) := mul_le_mul_of_nonneg_left h1 hc
  have hinv_le : 1 / ‖γhat ξ‖ ≤ a ^ 3 * (bracket ξ) ^ b := by
    have hlow_pos : 0 < a⁻¹ * (bracket ξ) ^ (-b) :=
      mul_pos (inv_pos.mpr ha_pos) (Real.rpow_pos_of_pos (bracket_pos ξ) _)
    have h1 : 1 / ‖γhat ξ‖ ≤ a * (bracket ξ) ^ b := by
      refine (one_div_le_one_div_of_le hlow_pos hγ_low).trans (le_of_eq ?_)
      rw [Real.rpow_neg (bracket_nonneg ξ)]
      field_simp
    have ha_le : a ≤ a ^ 3 := by
      have ha2 : 1 ≤ a ^ 2 := by nlinarith
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right ha_le (Real.rpow_nonneg (bracket_nonneg ξ) _))
  calc
    ‖deconvSymbol γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β x ξ‖
        ≤ ‖(Φ ‖(α * β x) • ξ‖ : ℂ)‖ * (1 / ‖γhat ξ‖) := by
          rwa [div_eq_mul_one_div] at hsym
    _ ≤ (c * (1 + B * ‖ξ‖) ^ (-d)) * (a ^ 3 * (bracket ξ) ^ b) :=
          mul_le_mul hΦ_bound hinv_le (by positivity) (by positivity)
    _ = a ^ 3 * c * (bracket ξ) ^ b * (1 + B * ‖ξ‖) ^ (-d) := by ring

/-- Measurability of `ξ ↦ deconvSymbol γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β x ξ` when `γhat` and
`Φ` are measurable. -/
theorem aestronglyMeasurable_deconvSymbol_radial {γhat : Euc n → ℂ} {Φ : ℝ → ℝ} {β : Euc n → ℝ}
    {α : ℝ} (hγ_meas : AEStronglyMeasurable γhat volume) (hΦ_meas : Measurable Φ)
    (x : Euc n) :
    AEStronglyMeasurable (deconvSymbol γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β x) volume := by
  have hsmul_meas : Measurable (fun ξ : Euc n ↦ (α * β x) • ξ) :=
    (continuous_id.const_smul (α * β x)).measurable
  have hφ_meas : AEStronglyMeasurable (fun ξ : Euc n ↦ (Φ ‖(α * β x) • ξ‖ : ℂ)) volume :=
    (Complex.measurable_ofReal.comp (hΦ_meas.comp hsmul_meas.norm)).aestronglyMeasurable
  exact aestronglyMeasurable_deconvSymbol α β x hγ_meas hφ_meas

/-- Pointwise bound on the Schwartz kernel `k_{α,β}(x, y)`: when `n ≥ 1`, `a ≥ 1`, `b ≥ 0`,
`c ≥ 0`, `n + b < d`, `0 < B ≤ 1`, `B ≤ α β x`, and `Φ`, `γhat` satisfy the radial/polynomial
hypotheses (`|Φ(t)| ≤ c (1 + t)^(-d)`),
`‖k_{α,β}(x, y)‖ ≤ a³ c * (2 π^(n/2) / (Γ(n/2) (d - n - b))) * B^(-n - b)`
uniformly in `(x, y) ∈ Ω × ℝⁿ`. -/
theorem norm_deconvKernel_le (hn : 0 < n) {γhat : Euc n → ℂ} {Φ : ℝ → ℝ} {β : Euc n → ℝ}
    {a b c d α B : ℝ} {x y : Euc n}
    (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : (n : ℝ) + b < d)
    (hBpos : 0 < B) (hBle : B ≤ 1) (hBx : B ≤ α * β x)
    (hγ_low : ∀ ξ : Euc n, a⁻¹ * (bracket ξ) ^ (-b) ≤ ‖γhat ξ‖)
    (hΦ_le : ∀ t ≥ 0, |Φ t| ≤ c * (1 + t) ^ (-d)) :
    ‖deconvKernel γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β x y‖ ≤
      a ^ 3 * c * (2 * Real.pi ^ ((n : ℝ) / 2) / (Real.Gamma ((n : ℝ) / 2) * (d - (n : ℝ) - b))) *
        B ^ (-(n : ℝ) - b) := by
  have hd0 : 0 ≤ d := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hint_rad := integrable_bracket_rpow_mul_dilated hn hb hd hBpos
  have hdom := hint_rad.const_mul (a ^ 3 * c)
  have hkern_le :
      ‖deconvKernel γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β x y‖ ≤
        ∫ ξ : Euc n, (a ^ 3 * c) * ((bracket ξ) ^ b * (1 + B * ‖ξ‖) ^ (-d)) := by
    rw [deconvKernel_def]
    refine norm_integral_le_of_norm_le hdom (.of_forall fun ξ ↦ ?_)
    rw [norm_mul, Circle.norm_coe _, one_mul]
    have hsym := norm_deconvSymbol_le_of_radial ha hc hd0 hBpos hBx (hγ_low ξ) hΦ_le
    linarith
  rw [integral_const_mul] at hkern_le
  have hrad_le := integral_bracket_rpow_mul_dilated_le hn hb hd hBpos hBle
  have hac_nonneg : 0 ≤ a ^ 3 * c := by positivity
  calc
    ‖deconvKernel γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β x y‖
        ≤ (a ^ 3 * c) * ∫ ξ : Euc n, (bracket ξ) ^ b * (1 + B * ‖ξ‖) ^ (-d) := hkern_le
    _ ≤ (a ^ 3 * c) *
          ((2 * Real.pi ^ ((n : ℝ) / 2) / (Real.Gamma ((n : ℝ) / 2) * (d - (n : ℝ) - b))) *
            B ^ (-(n : ℝ) - b)) :=
          mul_le_mul_of_nonneg_left hrad_le hac_nonneg
    _ = a ^ 3 * c *
          (2 * Real.pi ^ ((n : ℝ) / 2) / (Real.Gamma ((n : ℝ) / 2) * (d - (n : ℝ) - b))) *
          B ^ (-(n : ℝ) - b) := by ring

end KernelBounds

section KernelOperatorAndFubini

variable {n : ℕ}

/-- Measurability of the Fourier-side kernel integrand
`(x, ξ) ↦ p_{α,β}(x, ξ)` as a function on `ℝⁿ × ℝⁿ` when `γhat`, `Φ`, and `β` are measurable. -/
theorem aestronglyMeasurable_uncurry_deconvSymbol_radial {γhat : Euc n → ℂ} {Φ : ℝ → ℝ}
    {β : Euc n → ℝ} {α : ℝ}
    (hγ_meas : Measurable γhat) (hΦ_meas : Measurable Φ) (hβ_meas : Measurable β) :
    Measurable (fun p : Euc n × Euc n ↦
      deconvSymbol γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β p.1 p.2) := by
  simp_rw [deconvSymbol_def, filterDenom_def]
  have harg : Measurable (fun p : Euc n × Euc n ↦ (α * β p.1) • p.2) :=
    (measurable_const.mul (hβ_meas.comp measurable_fst)).smul measurable_snd
  have hφ : Measurable (fun p : Euc n × Euc n ↦ (Φ ‖(α * β p.1) • p.2‖ : ℂ)) :=
    Complex.measurable_ofReal.comp (hΦ_meas.comp harg.norm)
  have hγ : Measurable (fun p : Euc n × Euc n ↦ γhat p.2) := hγ_meas.comp measurable_snd
  have hnum : Measurable (fun p : Euc n × Euc n ↦ conj (γhat p.2) * (Φ ‖(α * β p.1) • p.2‖ : ℂ)) :=
    (Complex.conjCLE.continuous.measurable.comp hγ).mul hφ
  have hden : Measurable (fun p : Euc n × Euc n ↦
      ((‖γhat p.2‖ ^ 2 + ‖(1 : ℂ) - (Φ ‖(α * β p.1) • p.2‖ : ℂ)‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp
      ((hγ.norm.pow_const 2).add ((measurable_const.sub hφ).norm.pow_const 2))
  exact hnum.div hden

/-- Joint measurability of the Schwartz kernel `(x, y) ↦ k_{α,β}(x, y)` on `ℝⁿ × ℝⁿ`. -/
theorem stronglyMeasurable_uncurry_deconvKernel_radial {γhat : Euc n → ℂ} {Φ : ℝ → ℝ}
    {β : Euc n → ℝ} {α : ℝ}
    (hγ_meas : Measurable γhat) (hΦ_meas : Measurable Φ) (hβ_meas : Measurable β) :
    StronglyMeasurable (fun p : Euc n × Euc n ↦
      deconvKernel γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β p.1 p.2) := by
  have hsym := aestronglyMeasurable_uncurry_deconvSymbol_radial hγ_meas hΦ_meas hβ_meas (α := α)
  have he : Measurable (fun q : (Euc n × Euc n) × Euc n ↦
      (𝐞 ⟪q.2, q.1.1 - q.1.2⟫ : ℂ) *
        deconvSymbol γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β q.1.1 q.2) := by
    have h1 : Continuous (fun q : (Euc n × Euc n) × Euc n ↦ (𝐞 ⟪q.2, q.1.1 - q.1.2⟫ : ℂ)) :=
      continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_snd.inner ((continuous_fst.comp continuous_fst).sub
          (continuous_snd.comp continuous_fst))))
    have h2 : Measurable (fun q : (Euc n × Euc n) × Euc n ↦
        deconvSymbol γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β q.1.1 q.2) :=
      hsym.comp (Measurable.prodMk (measurable_fst.comp continuous_fst.measurable) measurable_snd)
    exact h1.measurable.mul h2
  simp_rw [deconvKernel_def]
  exact StronglyMeasurable.integral_prod_right' (ν := volume) he.stronglyMeasurable

/-- **Fubini representation (`R_{α,β} g (x) = ∫ y in Ω, k_{α,β}(x, y) * g y dy`)**:
When `g` is integrable and supported in `Ω`, `x ∈ Ω`, and `ξ ↦ p_{α,β}(x, ξ)` is integrable
(which holds under the radial hypotheses of `norm_deconvKernel_le`), the Fourier-side
reconstruction operator equals the integral operator with Schwartz kernel `k_{α,β}(x, y)`. -/
theorem reconstructOp_eq_setIntegral_deconvKernel {γhat φhat g : Euc n → ℂ} {β : Euc n → ℝ}
    {α : ℝ} {Ω : Set (Euc n)} (hΩ : MeasurableSet Ω) (hg_int : Integrable g)
    (hg_supp : ∀ y ∉ Ω, g y = 0) (x : Euc n)
    (hp_int : Integrable (deconvSymbol γhat φhat α β x)) :
    reconstructOp γhat φhat α β g x =
      ∫ y in Ω, deconvKernel γhat φhat α β x y * g y := by
  have hjoint : Integrable (fun q : Euc n × Euc n ↦
      (𝐞 (⟪x, q.1⟫ - ⟪q.2, q.1⟫) : ℂ) * (deconvSymbol γhat φhat α β x q.1 * g q.2))
      (volume.prod volume) := by
    have hprod : Integrable (fun q : Euc n × Euc n ↦
        deconvSymbol γhat φhat α β x q.1 * g q.2) (volume.prod volume) :=
      hp_int.mul_prod hg_int
    refine hprod.norm.mono' ?_ (.of_forall fun q ↦ ?_)
    · have hcont : Continuous (fun q : Euc n × Euc n ↦
          (𝐞 (⟪x, q.1⟫ - ⟪q.2, q.1⟫) : ℂ)) :=
        continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          ((continuous_const.inner continuous_fst).sub (continuous_snd.inner continuous_fst)))
      exact hcont.aestronglyMeasurable.mul
        ((hp_int.aestronglyMeasurable.comp_fst).mul (hg_int.aestronglyMeasurable.comp_snd))
    · rw [norm_mul, Circle.norm_coe _, one_mul, norm_mul]
  have hfub := integral_prod_symm
    (fun q : Euc n × Euc n ↦
      (𝐞 (⟪x, q.1⟫ - ⟪q.2, q.1⟫) : ℂ) * (deconvSymbol γhat φhat α β x q.1 * g q.2)) hjoint
  have hprod_l :
      (∫ q : Euc n × Euc n,
        (𝐞 (⟪x, q.1⟫ - ⟪q.2, q.1⟫) : ℂ) * (deconvSymbol γhat φhat α β x q.1 * g q.2)) =
      reconstructOp γhat φhat α β g x := by
    change ∫ q : Euc n × Euc n,
        (𝐞 (⟪x, q.1⟫ - ⟪q.2, q.1⟫) : ℂ) * (deconvSymbol γhat φhat α β x q.1 * g q.2)
        ∂(volume.prod volume) = reconstructOp γhat φhat α β g x
    rw [integral_prod _ hjoint, reconstructOp_def]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [reconstructIntegrand_def, Real.fourier_eq]
    have hinner : (fun y : Euc n ↦
        (𝐞 (⟪x, ξ⟫ - ⟪y, ξ⟫) : ℂ) * (deconvSymbol γhat φhat α β x ξ * g y)) =
        fun y : Euc n ↦
          ((𝐞 ⟪x, ξ⟫ : ℂ) * deconvSymbol γhat φhat α β x ξ) * ((𝐞 (-⟪y, ξ⟫) : ℂ) * g y) := by
      ext y
      have hchar : (𝐞 (⟪x, ξ⟫ - ⟪y, ξ⟫) : ℂ) = (𝐞 ⟪x, ξ⟫ : ℂ) * (𝐞 (-⟪y, ξ⟫) : ℂ) := by
        rw [sub_eq_add_neg, AddChar.map_add_eq_mul, Circle.coe_mul]
      rw [hchar]
      ring
    rw [hinner, integral_const_mul]
    congr 1
  have hprod_r :
      (∫ y : Euc n, ∫ ξ : Euc n,
        (𝐞 (⟪x, ξ⟫ - ⟪y, ξ⟫) : ℂ) * (deconvSymbol γhat φhat α β x ξ * g y)) =
      ∫ y in Ω, deconvKernel γhat φhat α β x y * g y := by
    have hinner : ∀ y : Euc n,
        (∫ ξ : Euc n, (𝐞 (⟪x, ξ⟫ - ⟪y, ξ⟫) : ℂ) * (deconvSymbol γhat φhat α β x ξ * g y)) =
        deconvKernel γhat φhat α β x y * g y := by
      intro y
      rw [deconvKernel_def, ← integral_mul_const]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      have hsub : ⟪ξ, x - y⟫ = ⟪x, ξ⟫ - ⟪y, ξ⟫ := by
        rw [inner_sub_right, real_inner_comm ξ x, real_inner_comm ξ y]
      rw [hsub]
      ring
    simp_rw [hinner]
    rw [← integral_indicator hΩ]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Ω
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy, hg_supp y hy]
  rw [← hprod_l]
  exact hfub.trans hprod_r

end KernelOperatorAndFubini

section SchurStability

variable {n : ℕ}

private lemma eLpNorm_kernelOp_sub_le_of_bound {K : Euc n → Euc n → ℂ}
    {Ω : Set (Euc n)} (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤)
    {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hK_joint : StronglyMeasurable (Function.uncurry K))
    (hK_unif : ∀ x ∈ Ω, ∀ y : Euc n, ‖K x y‖ ≤ M)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g₁ g₂ : Euc n → ℂ}
    (hg₁ : MemLp g₁ 1 (volume.restrict Ω))
    (hg₂ : MemLp g₂ 1 (volume.restrict Ω)) :
    eLpNorm (fun x : Euc n ↦ (∫ y in Ω, K x y * g₁ y) - (∫ y in Ω, K x y * g₂ y))
      p (volume.restrict Ω) ≤
      ENNReal.ofReal (M * (volume Ω).toReal) *
        eLpNorm (fun y ↦ g₁ y - g₂ y) p (volume.restrict Ω) := by
  let μΩ : Measure (Euc n) := volume.restrict Ω
  have : IsFiniteMeasure μΩ := ⟨by simp [μΩ, lt_top_iff_ne_top.mpr hΩ_fin]⟩
  let A : ℝ≥0∞ := ENNReal.ofReal (M * (volume Ω).toReal)
  have hK_enorm : AEMeasurable (Function.uncurry (fun x y : Euc n ↦ ‖K x y‖ₑ)) (μΩ.prod μΩ) :=
    hK_joint.measurable.eNorm.aemeasurable
  have hrow : ∀ᵐ x ∂μΩ, ∫⁻ y, ‖K x y‖ₑ ∂μΩ ≤ A := by
    filter_upwards [ae_restrict_mem hΩ_meas] with x hx
    calc
      ∫⁻ y, ‖K x y‖ₑ ∂μΩ
          ≤ ∫⁻ _ : Euc n, ENNReal.ofReal M ∂μΩ := by
            refine lintegral_mono fun y ↦ ?_
            rw [← Real.eNorm_eq_ofReal hM_nonneg, eNorm_le_iff_norm_le,
              Real.norm_of_nonneg hM_nonneg]
            exact hK_unif x hx y
      _ = ENNReal.ofReal M * μΩ Set.univ := by rw [lintegral_const]
      _ = A := by
            rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
              ← ENNReal.ofReal_toReal hΩ_fin, ← ENNReal.ofReal_mul hM_nonneg]
  have hcol : ∀ᵐ y ∂μΩ, ∫⁻ x, ‖K x y‖ₑ ∂μΩ ≤ A := by
    refine ae_of_all _ fun y ↦ ?_
    calc
      ∫⁻ x, ‖K x y‖ₑ ∂μΩ
          ≤ ∫⁻ _ : Euc n, ENNReal.ofReal M ∂μΩ := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem hΩ_meas] with x hx
            rw [← Real.eNorm_eq_ofReal hM_nonneg, eNorm_le_iff_norm_le,
              Real.norm_of_nonneg hM_nonneg]
            exact hK_unif x hx y
      _ = ENNReal.ofReal M * μΩ Set.univ := by rw [lintegral_const]
      _ = A := by
            rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
              ← ENNReal.ofReal_toReal hΩ_fin, ← ENNReal.ofReal_mul hM_nonneg]
  have hg_diff_meas : AEMeasurable (fun y : Euc n ↦ ‖g₁ y - g₂ y‖ₑ) μΩ :=
    (hg₁.aestronglyMeasurable.sub hg₂.aestronglyMeasurable).aemeasurable.eNorm
  have hschur := TauCeti.eLpNorm_lintegral_mul_le hK_enorm hg_diff_meas hp hrow hcol
  have hschur_const : A ^ (1 - p.toReal⁻¹) * A ^ p.toReal⁻¹ = A := by
    rcases eq_or_ne p ∞ with rfl | hp_top
    · simp
    · have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
      have hp_inv1 : p.toReal⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
      rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hp_inv1) (by positivity),
        sub_add_cancel, ENNReal.rpow_one]
  rw [hschur_const] at hschur
  have hK_int (g : Euc n → ℂ) (hg : MemLp g 1 μΩ) {x : Euc n} (hx : x ∈ Ω) :
      Integrable (fun y ↦ K x y * g y) μΩ := by
    have hg_int : Integrable g μΩ := memLp_one_iff_integrable.mp hg
    have hK_meas : AEStronglyMeasurable (fun y ↦ K x y) μΩ :=
      (hK_joint.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    refine (hg_int.norm.const_mul M).mono' (hK_meas.mul hg_int.aestronglyMeasurable)
      (.of_forall fun y ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hK_unif x hx y) (norm_nonneg _)
  have hpt_enorm : ∀ᵐ x ∂μΩ,
      ‖(∫ y in Ω, K x y * g₁ y) - (∫ y in Ω, K x y * g₂ y)‖ₑ ≤
        ∫⁻ y, ‖K x y‖ₑ * ‖g₁ y - g₂ y‖ₑ ∂μΩ := by
    filter_upwards [ae_restrict_mem hΩ_meas] with x hx
    change ‖(∫ y, K x y * g₁ y ∂μΩ) - (∫ y, K x y * g₂ y ∂μΩ)‖ₑ ≤ _
    rw [← integral_sub (hK_int g₁ hg₁ hx) (hK_int g₂ hg₂ hx)]
    have hsub_eq : (fun y ↦ K x y * g₁ y - K x y * g₂ y) = fun y ↦ K x y * (g₁ y - g₂ y) := by
      ext y; ring
    rw [hsub_eq]
    exact (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun _ ↦ eNorm_mul _ _)
  have hint_meas (g : Euc n → ℂ) (hg : MemLp g 1 μΩ) :
      AEStronglyMeasurable (fun x : Euc n ↦ ∫ y in Ω, K x y * g y) μΩ := by
    have hg_mk := hg.aestronglyMeasurable.stronglyMeasurable_mk
    have hae : (fun x : Euc n ↦ ∫ y in Ω, K x y * g y) =
        fun x : Euc n ↦ ∫ y, K x y * hg.aestronglyMeasurable.mk g y ∂μΩ := by
      ext x
      exact integral_congr_ae (hg.aestronglyMeasurable.ae_eq_mk.mono fun y hy ↦ by
        dsimp only; rw [hy])
    rw [hae]
    exact (StronglyMeasurable.integral_prod_right' (ν := μΩ)
      (hK_joint.mul (hg_mk.comp_measurable measurable_snd))).aestronglyMeasurable
  have hmono :
      eLpNorm (fun x : Euc n ↦ (∫ y in Ω, K x y * g₁ y) - (∫ y in Ω, K x y * g₂ y)) p μΩ ≤
        eLpNorm (fun x : Euc n ↦ ∫⁻ y, ‖K x y‖ₑ * ‖g₁ y - g₂ y‖ₑ ∂μΩ) p μΩ :=
    eLpNorm_mono_eNorm_ae ((hint_meas g₁ hg₁).sub (hint_meas g₂ hg₂))
      (hpt_enorm.mono fun x hx ↦ by simpa only [eNorm_eq_self] using hx)
  have hlhs_comm :
      A * eLpNorm (fun y ↦ ‖g₁ y - g₂ y‖ₑ) p μΩ =
        ENNReal.ofReal (M * (volume Ω).toReal) * eLpNorm (fun y ↦ g₁ y - g₂ y) p μΩ := by
    have he : eLpNorm (fun y ↦ ‖g₁ y - g₂ y‖ₑ) p μΩ = eLpNorm (fun y ↦ g₁ y - g₂ y) p μΩ :=
      eLpNorm_eNorm _ (hg₁.aestronglyMeasurable.sub hg₂.aestronglyMeasurable)
    rw [he]
  exact hmono.trans (hschur.trans_eq hlhs_comm)

/-- Uniform Schur `Lᵖ(Ω) → Lᵖ(Ω)` operator norm bound for the Schwartz kernel integral operator:
let `Ω ⊆ ℝⁿ` be a measurable set of finite volume `μ(Ω) < ∞` (`n ≥ 1`), and assume:
* `a ≥ 1`, `b ≥ 0`, `c ≥ 0`, `d > n + b`,
* `α > 0`, `0 < B ≤ 1` with `B ≤ α β(x)` for all `x ∈ Ω` (e.g. `B = α * inf_{x ∈ Ω} β(x)`),
* `γ̂` measurable with `a⁻¹ ⟨ξ⟩^(-b) ≤ ‖γ̂(ξ)‖` for all `ξ ∈ ℝⁿ`,
* `φ̂(ξ) = Φ(‖ξ‖)` with `Φ` measurable and `|Φ(t)| ≤ c (1 + t)^(-d)` for `t ≥ 0`.

Then with
`C_stab := a³ * c * (volume Ω).toReal * (2 π^(n/2) / (Γ(n/2) (d - n - b)))`,
the kernel integral operator `T_{α,β} g (x) := ∫ y in Ω, k_{α,β}(x, y) * g y` satisfies, for every
`p ∈ [1, ∞]` and any `g₁, g₂ ∈ L¹(Ω)`:
`‖T_{α,β} g₁ - T_{α,β} g₂‖_{Lᵖ(Ω)} ≤ C_stab * B^(-n - b) * ‖g₁ - g₂‖_{Lᵖ(Ω)}`.

By `reconstructOp_eq_setIntegral_deconvKernel`, whenever `g₁, g₂` are supported in `Ω`,
`T_{α,β} g_j = R_{α,β} g_j` on `Ω`. -/
theorem eLpNorm_kernelOp_sub_le (hn : 0 < n) {γhat : Euc n → ℂ} {Φ : ℝ → ℝ} {β : Euc n → ℝ}
    {Ω : Set (Euc n)} (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤)
    {a b c d α B : ℝ}
    (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : (n : ℝ) + b < d)
    (hBpos : 0 < B) (hBle : B ≤ 1) (hBx : ∀ x ∈ Ω, B ≤ α * β x)
    (hγ_meas : Measurable γhat)
    (hγ_low : ∀ ξ : Euc n, a⁻¹ * (bracket ξ) ^ (-b) ≤ ‖γhat ξ‖)
    (hΦ_meas : Measurable Φ)
    (hΦ_le : ∀ t ≥ 0, |Φ t| ≤ c * (1 + t) ^ (-d))
    (hβ_meas : Measurable β)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g₁ g₂ : Euc n → ℂ}
    (hg₁ : MemLp g₁ 1 (volume.restrict Ω))
    (hg₂ : MemLp g₂ 1 (volume.restrict Ω)) :
    eLpNorm (fun x : Euc n ↦
        (∫ y in Ω, deconvKernel γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β x y * g₁ y) -
        (∫ y in Ω, deconvKernel γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β x y * g₂ y))
      p (volume.restrict Ω) ≤
      ENNReal.ofReal
        (a ^ 3 * c * (volume Ω).toReal *
          (2 * Real.pi ^ ((n : ℝ) / 2) / (Real.Gamma ((n : ℝ) / 2) * (d - (n : ℝ) - b))) *
          B ^ (-(n : ℝ) - b)) *
        eLpNorm (fun y ↦ g₁ y - g₂ y) p (volume.restrict Ω) := by
  let M : ℝ := a ^ 3 * c *
      (2 * Real.pi ^ ((n : ℝ) / 2) / (Real.Gamma ((n : ℝ) / 2) * (d - (n : ℝ) - b))) *
      B ^ (-(n : ℝ) - b)
  have hM_nonneg : 0 ≤ M := by
    have hn2 : 0 < (n : ℝ) / 2 := by positivity
    have hG : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos hn2
    have hd_pos : 0 < d - (n : ℝ) - b := by linarith
    positivity
  have h := eLpNorm_kernelOp_sub_le_of_bound hΩ_meas hΩ_fin hM_nonneg
    (stronglyMeasurable_uncurry_deconvKernel_radial hγ_meas hΦ_meas hβ_meas)
    (fun x hx y ↦ norm_deconvKernel_le hn ha hb hc hd hBpos hBle (hBx x hx) hγ_low hΦ_le)
    hp hg₁ hg₂
  have hlhs_assoc :
      M * (volume Ω).toReal =
        a ^ 3 * c * (volume Ω).toReal *
          (2 * Real.pi ^ ((n : ℝ) / 2) / (Real.Gamma ((n : ℝ) / 2) * (d - (n : ℝ) - b))) *
          B ^ (-(n : ℝ) - b) := by
    simp only [M]
    ring
  rwa [hlhs_assoc] at h

/-- Direct operator stability bound for `R_{α,β} g₁ - R_{α,β} g₂`: when `g₁, g₂ ∈ L¹(ℝⁿ)` are
supported in a measurable set `Ω` of finite measure, `reconstructOp` agrees everywhere on `Ω` with
the Schwartz kernel integral `∫ y in Ω, k_{α,β}(x, y) * g_j y` and therefore satisfies the uniform
`Lᵖ(Ω)` stability bound for all `p ∈ [1, ∞]`. -/
theorem eLpNorm_reconstructOp_sub_le_of_support (hn : 0 < n) {γhat : Euc n → ℂ}
    {Φ : ℝ → ℝ} {β : Euc n → ℝ}
    {Ω : Set (Euc n)} (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤)
    {a b c d α B : ℝ}
    (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : (n : ℝ) + b < d)
    (hBpos : 0 < B) (hBle : B ≤ 1) (hBx : ∀ x ∈ Ω, B ≤ α * β x)
    (hγ_meas : Measurable γhat)
    (hγ_low : ∀ ξ : Euc n, a⁻¹ * (bracket ξ) ^ (-b) ≤ ‖γhat ξ‖)
    (hΦ_meas : Measurable Φ)
    (hΦ_le : ∀ t ≥ 0, |Φ t| ≤ c * (1 + t) ^ (-d))
    (hβ_meas : Measurable β)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g₁ g₂ : Euc n → ℂ}
    (hg₁_int : Integrable g₁) (hg₂_int : Integrable g₂)
    (hg₁_supp : ∀ y ∉ Ω, g₁ y = 0) (hg₂_supp : ∀ y ∉ Ω, g₂ y = 0) :
    eLpNorm (fun x : Euc n ↦
        reconstructOp γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β g₁ x -
        reconstructOp γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β g₂ x)
      p (volume.restrict Ω) ≤
      ENNReal.ofReal
        (a ^ 3 * c * (volume Ω).toReal *
          (2 * Real.pi ^ ((n : ℝ) / 2) / (Real.Gamma ((n : ℝ) / 2) * (d - (n : ℝ) - b))) *
          B ^ (-(n : ℝ) - b)) *
        eLpNorm (fun y ↦ g₁ y - g₂ y) p (volume.restrict Ω) := by
  have hd0 : 0 ≤ d := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp_int : ∀ x ∈ Ω, Integrable (deconvSymbol γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β x) := by
    intro x hx
    have hdom := (integrable_bracket_rpow_mul_dilated hn hb hd hBpos).const_mul (a ^ 3 * c)
    refine hdom.mono' (aestronglyMeasurable_deconvSymbol_radial hγ_meas.aestronglyMeasurable
      hΦ_meas x) (.of_forall fun ξ ↦ ?_)
    have hsym := norm_deconvSymbol_le_of_radial ha hc hd0 hBpos (hBx x hx) (hγ_low ξ) hΦ_le
    linarith
  have heq_ae :
      (fun x : Euc n ↦
        reconstructOp γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β g₁ x -
        reconstructOp γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β g₂ x) =ᵐ[volume.restrict Ω]
      (fun x : Euc n ↦
        (∫ y in Ω, deconvKernel γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β x y * g₁ y) -
        (∫ y in Ω, deconvKernel γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β x y * g₂ y)) := by
    filter_upwards [ae_restrict_mem hΩ_meas] with x hx
    rw [reconstructOp_eq_setIntegral_deconvKernel hΩ_meas hg₁_int hg₁_supp x (hp_int x hx),
      reconstructOp_eq_setIntegral_deconvKernel hΩ_meas hg₂_int hg₂_supp x (hp_int x hx)]
  rw [eLpNorm_congr_ae heq_ae]
  exact eLpNorm_kernelOp_sub_le hn hΩ_meas hΩ_fin ha hb hc hd hBpos hBle hBx hγ_meas
    hγ_low hΦ_meas hΦ_le hβ_meas hp
    (memLp_one_iff_integrable.mpr hg₁_int.integrableOn)
    (memLp_one_iff_integrable.mpr hg₂_int.integrableOn)

/-- Infimum form of the resolution-versus-stability trade-off: direct specialization of
`eLpNorm_reconstructOp_sub_le_of_support` with `B = α * inf_{x ∈ Ω} β(x)` for a bounded resolution
profile `β` on a nonempty measurable set `Ω` of finite measure whenever `α * sInf (β '' Ω) ≤ 1`. -/
theorem eLpNorm_reconstructOp_sub_le_cInf (hn : 0 < n) {γhat : Euc n → ℂ}
    {Φ : ℝ → ℝ} {β : Euc n → ℝ}
    {Ω : Set (Euc n)} (hΩ_meas : MeasurableSet Ω) (hΩ_ne : Ω.Nonempty) (hΩ_fin : volume Ω ≠ ⊤)
    {a b c d α : ℝ}
    (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : (n : ℝ) + b < d)
    (hα : 0 < α) (hβ_bdd : IsBoundedResolution β) (hβ_meas : Measurable β)
    (hB_le : α * sInf (β '' Ω) ≤ 1)
    (hγ_meas : Measurable γhat)
    (hγ_low : ∀ ξ : Euc n, a⁻¹ * (bracket ξ) ^ (-b) ≤ ‖γhat ξ‖)
    (hΦ_meas : Measurable Φ)
    (hΦ_le : ∀ t ≥ 0, |Φ t| ≤ c * (1 + t) ^ (-d))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g₁ g₂ : Euc n → ℂ}
    (hg₁_int : Integrable g₁) (hg₂_int : Integrable g₂)
    (hg₁_supp : ∀ y ∉ Ω, g₁ y = 0) (hg₂_supp : ∀ y ∉ Ω, g₂ y = 0) :
    eLpNorm (fun x : Euc n ↦
        reconstructOp γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β g₁ x -
        reconstructOp γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β g₂ x)
      p (volume.restrict Ω) ≤
      ENNReal.ofReal
        (a ^ 3 * c * (volume Ω).toReal *
          (2 * Real.pi ^ ((n : ℝ) / 2) / (Real.Gamma ((n : ℝ) / 2) * (d - (n : ℝ) - b))) *
          (α * sInf (β '' Ω)) ^ (-(n : ℝ) - b)) *
        eLpNorm (fun y ↦ g₁ y - g₂ y) p (volume.restrict Ω) := by
  have hinf_pos : 0 < sInf (β '' Ω) := hβ_bdd.cInf_pos hΩ_ne
  have hBpos : 0 < α * sInf (β '' Ω) := mul_pos hα hinf_pos
  have hBdd : BddBelow (β '' Ω) := hβ_bdd.bddBelow.mono (Set.image_subset_range β Ω)
  have hBx : ∀ x ∈ Ω, α * sInf (β '' Ω) ≤ α * β x := fun x hx ↦
    mul_le_mul_of_nonneg_left (csInf_le hBdd ⟨x, hx, rfl⟩) hα.le
  exact eLpNorm_reconstructOp_sub_le_of_support hn hΩ_meas hΩ_fin ha hb hc hd hBpos hB_le hBx
    hγ_meas hγ_low hΦ_meas hΦ_le hβ_meas hp hg₁_int hg₂_int hg₁_supp hg₂_supp

/-- Sharp `d > 0` radial symbol bound avoiding the `⟨ξ⟩^b` loss at high frequencies: splitting
between `{|Φ(α β(x) ‖ξ‖)| ≤ 1/2}` (where `|1 - Φ| ≥ 1/2` gives `|γ̂| / (|γ̂|² + |1 - Φ|²) ≤ 1`)
and `{|Φ(α β(x) ‖ξ‖)| > 1/2}` (where `1 + B ‖ξ‖ ≤ (2 max 1 c)^(1/d)` forces
`⟨ξ⟩ ≤ (2 max 1 c)^(1/d) B⁻¹`) yields
`‖p_{α,β}(x, ξ)‖ ≤ a c ((2 max 1 c)^(1/d))^b B^(-b) (1 + B ‖ξ‖)^(-d)`. -/
theorem norm_deconvSymbol_le_of_radial_gt_dim {γhat : Euc n → ℂ} {Φ : ℝ → ℝ} {β : Euc n → ℝ}
    {a b c d α B : ℝ} {x ξ : Euc n}
    (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d)
    (hBpos : 0 < B) (hBle : B ≤ 1) (hBx : B ≤ α * β x)
    (hγ_low : a⁻¹ * (bracket ξ) ^ (-b) ≤ ‖γhat ξ‖)
    (hΦ_le : ∀ t ≥ 0, |Φ t| ≤ c * (1 + t) ^ (-d)) :
    ‖deconvSymbol γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β x ξ‖ ≤
      a * c * ((2 * max 1 c) ^ (1 / d)) ^ b * B ^ (-b) * (1 + B * ‖ξ‖) ^ (-d) := by
  set M₀ : ℝ := (2 * max 1 c) ^ (1 / d)
  have h2max : (1 : ℝ) ≤ 2 * max 1 c := by linarith [le_max_left (1 : ℝ) c]
  have h1_M₀ : 1 ≤ M₀ := Real.one_le_rpow h2max (by positivity)
  have h1_M₀b : 1 ≤ M₀ ^ b := Real.one_le_rpow h1_M₀ hb
  have h1_Bb : 1 ≤ B ^ (-b) := by
    rw [Real.rpow_neg hBpos.le, one_le_inv₀ (Real.rpow_pos_of_pos hBpos b)]
    exact Real.rpow_le_one hBpos.le hBle hb
  have harg_nn : 0 ≤ ‖(α * β x) • ξ‖ := norm_nonneg _
  have h1B_pos : 0 < 1 + B * ‖ξ‖ := by linarith [mul_nonneg hBpos.le (norm_nonneg ξ)]
  have hΦ_bound : |Φ ‖(α * β x) • ξ‖| ≤ c * (1 + B * ‖ξ‖) ^ (-d) := by
    have hnorm_smul : ‖(α * β x) • ξ‖ = (α * β x) * ‖ξ‖ := by
      have hαβ_pos : 0 < α * β x := lt_of_lt_of_le hBpos hBx
      rw [norm_smul, Real.norm_of_nonneg hαβ_pos.le]
    have h1 : (1 + (α * β x) * ‖ξ‖) ^ (-d) ≤ (1 + B * ‖ξ‖) ^ (-d) := by
      refine Real.rpow_le_rpow_of_nonpos h1B_pos ?_ (neg_nonpos.mpr hd.le)
      linarith [mul_le_mul_of_nonneg_right hBx (norm_nonneg ξ)]
    calc
      |Φ ‖(α * β x) • ξ‖| ≤ c * (1 + ‖(α * β x) • ξ‖) ^ (-d) := hΦ_le _ harg_nn
      _ = c * (1 + (α * β x) * ‖ξ‖) ^ (-d) := by rw [hnorm_smul]
      _ ≤ c * (1 + B * ‖ξ‖) ^ (-d) := mul_le_mul_of_nonneg_left h1 hc
  by_cases hhalf : |Φ ‖(α * β x) • ξ‖| ≤ 1 / 2
  · have h1sub : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - (Φ ‖(α * β x) • ξ‖ : ℂ)‖ := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      linarith [le_abs_self (Φ ‖(α * β x) • ξ‖), le_abs_self (1 - Φ ‖(α * β x) • ξ‖)]
    have hden_ge : ‖γhat ξ‖ ^ 2 + 1 / 4 ≤ filterDenom (γhat ξ) (Φ ‖(α * β x) • ξ‖) := by
      rw [filterDenom_def]
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖(1 : ℂ) - (Φ ‖(α * β x) • ξ‖ : ℂ)‖ ^ 2 :=
        pow_le_pow_left₀ (by norm_num) h1sub 2
      nlinarith
    have hden_pos : 0 < filterDenom (γhat ξ) (Φ ‖(α * β x) • ξ‖) := by
      linarith [sq_nonneg ‖γhat ξ‖]
    have hratio : ‖γhat ξ‖ / filterDenom (γhat ξ) (Φ ‖(α * β x) • ξ‖) ≤ 1 := by
      rw [div_le_one hden_pos]
      nlinarith [sq_nonneg (‖γhat ξ‖ - 1 / 2)]
    have hmult1 : 1 ≤ a * M₀ ^ b * B ^ (-b) := by
      have hm1 : 1 * 1 ≤ a * M₀ ^ b := mul_le_mul ha h1_M₀b zero_le_one (by linarith)
      have hm2 : (1 * 1) * 1 ≤ (a * M₀ ^ b) * B ^ (-b) :=
        mul_le_mul hm1 h1_Bb zero_le_one (by positivity)
      linarith
    rw [norm_deconvSymbol, Complex.norm_real, Real.norm_eq_abs]
    calc
      ‖γhat ξ‖ * |Φ ‖(α * β x) • ξ‖| / filterDenom (γhat ξ) (Φ ‖(α * β x) • ξ‖)
          = (‖γhat ξ‖ / filterDenom (γhat ξ) (Φ ‖(α * β x) • ξ‖)) * |Φ ‖(α * β x) • ξ‖| := by ring
      _ ≤ 1 * (c * (1 + B * ‖ξ‖) ^ (-d)) :=
            mul_le_mul hratio hΦ_bound (abs_nonneg _) zero_le_one
      _ ≤ (a * M₀ ^ b * B ^ (-b)) * (c * (1 + B * ‖ξ‖) ^ (-d)) :=
            mul_le_mul_of_nonneg_right hmult1 (by positivity)
      _ = a * c * M₀ ^ b * B ^ (-b) * (1 + B * ‖ξ‖) ^ (-d) := by ring
  · push Not at hhalf
    have hlt_max : 1 / 2 < (max 1 c) * (1 + B * ‖ξ‖) ^ (-d) :=
      lt_of_lt_of_le hhalf
        (hΦ_bound.trans (mul_le_mul_of_nonneg_right (le_max_right 1 c) (by positivity)))
    have hpow_le : (1 + B * ‖ξ‖) ^ d ≤ 2 * max 1 c := by
      have hmul := mul_lt_mul_of_pos_right hlt_max
        (mul_pos two_pos (Real.rpow_pos_of_pos h1B_pos d))
      have hcancel : (max 1 c) * (1 + B * ‖ξ‖) ^ (-d) * (2 * (1 + B * ‖ξ‖) ^ d) =
          2 * max 1 c := by
        calc
          (max 1 c) * (1 + B * ‖ξ‖) ^ (-d) * (2 * (1 + B * ‖ξ‖) ^ d)
              = 2 * max 1 c * ((1 + B * ‖ξ‖) ^ (-d) * (1 + B * ‖ξ‖) ^ d) := by ring
          _ = 2 * max 1 c * 1 := by
                rw [← Real.rpow_add h1B_pos, neg_add_cancel, Real.rpow_zero]
          _ = 2 * max 1 c := mul_one _
      rw [hcancel] at hmul
      linarith
    have h1B_le : 1 + B * ‖ξ‖ ≤ M₀ := by
      have hr := Real.rpow_le_rpow (z := 1 / d) (Real.rpow_nonneg h1B_pos.le d) hpow_le
        (by positivity)
      rwa [← Real.rpow_mul h1B_pos.le, mul_one_div_cancel hd.ne', Real.rpow_one] at hr
    have hbr_le : bracket ξ ≤ M₀ * B⁻¹ := by
      have hBbr : B * bracket ξ ≤ M₀ := by
        rw [bracket_def]
        linarith
      exact (le_div_iff₀' hBpos).mpr hBbr |>.trans_eq (div_eq_mul_inv M₀ B)
    have hbrb_le : (bracket ξ) ^ b ≤ M₀ ^ b * B ^ (-b) := by
      have hM₀_nn : 0 ≤ M₀ := by linarith
      calc
        (bracket ξ) ^ b ≤ (M₀ * B⁻¹) ^ b := Real.rpow_le_rpow (bracket_nonneg ξ) hbr_le hb
        _ = M₀ ^ b * (B⁻¹) ^ b := Real.mul_rpow hM₀_nn (inv_nonneg.mpr hBpos.le)
        _ = M₀ ^ b * B ^ (-b) := by rw [Real.inv_rpow hBpos.le, Real.rpow_neg hBpos.le]
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
    have hγ_pos : 0 < ‖γhat ξ‖ :=
      lt_of_lt_of_le (mul_pos (inv_pos.mpr ha_pos) (Real.rpow_pos_of_pos (bracket_pos ξ) _)) hγ_low
    have hsym := norm_deconvSymbol_le_div_norm γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β x ξ
      (norm_pos_iff.mp hγ_pos)
    rw [Complex.norm_real, Real.norm_eq_abs, div_eq_mul_one_div] at hsym
    have hinv_le : 1 / ‖γhat ξ‖ ≤ a * (bracket ξ) ^ b := by
      have hlow_pos : 0 < a⁻¹ * (bracket ξ) ^ (-b) :=
        mul_pos (inv_pos.mpr ha_pos) (Real.rpow_pos_of_pos (bracket_pos ξ) _)
      refine (one_div_le_one_div_of_le hlow_pos hγ_low).trans (le_of_eq ?_)
      rw [Real.rpow_neg (bracket_nonneg ξ)]
      field_simp
    calc
      ‖deconvSymbol γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β x ξ‖
          ≤ |Φ ‖(α * β x) • ξ‖| * (1 / ‖γhat ξ‖) := hsym
      _ ≤ (c * (1 + B * ‖ξ‖) ^ (-d)) * (a * (bracket ξ) ^ b) :=
            mul_le_mul hΦ_bound hinv_le (by positivity) (by positivity)
      _ ≤ (c * (1 + B * ‖ξ‖) ^ (-d)) * (a * (M₀ ^ b * B ^ (-b))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hbrb_le ha_pos.le) (by positivity)
      _ = a * c * M₀ ^ b * B ^ (-b) * (1 + B * ‖ξ‖) ^ (-d) := by ring

/-- **Sharp `d > n` resolution-versus-stability trade-off**: the `Lᵖ(Ω)` stability bound holds
across the full sharp decay range `d > n` (without requiring `d > n + b`), with the exact
`O((α inf_{x ∈ Ω} β(x))^(-n-b))` scaling and explicit constant
`a * c * ((2 max 1 c)^(1/d))^b * μ(Ω) * (2 π^(n/2) / (Γ(n/2) (d - n)))`. -/
theorem eLpNorm_reconstructOp_sub_le_cInf_of_gt_dim (hn : 0 < n) {γhat : Euc n → ℂ}
    {Φ : ℝ → ℝ} {β : Euc n → ℝ}
    {Ω : Set (Euc n)} (hΩ_meas : MeasurableSet Ω) (hΩ_ne : Ω.Nonempty) (hΩ_fin : volume Ω ≠ ⊤)
    {a b c d α : ℝ}
    (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : (n : ℝ) < d)
    (hα : 0 < α) (hβ_bdd : IsBoundedResolution β) (hβ_meas : Measurable β)
    (hB_le : α * sInf (β '' Ω) ≤ 1)
    (hγ_meas : Measurable γhat)
    (hγ_low : ∀ ξ : Euc n, a⁻¹ * (bracket ξ) ^ (-b) ≤ ‖γhat ξ‖)
    (hΦ_meas : Measurable Φ)
    (hΦ_le : ∀ t ≥ 0, |Φ t| ≤ c * (1 + t) ^ (-d))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g₁ g₂ : Euc n → ℂ}
    (hg₁_int : Integrable g₁) (hg₂_int : Integrable g₂)
    (hg₁_supp : ∀ y ∉ Ω, g₁ y = 0) (hg₂_supp : ∀ y ∉ Ω, g₂ y = 0) :
    eLpNorm (fun x : Euc n ↦
        reconstructOp γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β g₁ x -
        reconstructOp γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β g₂ x)
      p (volume.restrict Ω) ≤
      ENNReal.ofReal
        (a * c * ((2 * max 1 c) ^ (1 / d)) ^ b * (volume Ω).toReal *
          (2 * Real.pi ^ ((n : ℝ) / 2) / (Real.Gamma ((n : ℝ) / 2) * (d - (n : ℝ)))) *
          (α * sInf (β '' Ω)) ^ (-(n : ℝ) - b)) *
        eLpNorm (fun y ↦ g₁ y - g₂ y) p (volume.restrict Ω) := by
  set B : ℝ := α * sInf (β '' Ω)
  set C₀ : ℝ := a * c * ((2 * max 1 c) ^ (1 / d)) ^ b * B ^ (-b)
  have hBpos : 0 < B := mul_pos hα (hβ_bdd.cInf_pos hΩ_ne)
  have hBdd : BddBelow (β '' Ω) := hβ_bdd.bddBelow.mono (Set.image_subset_range β Ω)
  have hBx : ∀ x ∈ Ω, B ≤ α * β x := fun x hx ↦
    mul_le_mul_of_nonneg_left (csInf_le hBdd ⟨x, hx, rfl⟩) hα.le
  have hd_pos : 0 < d := lt_of_le_of_lt (Nat.cast_nonneg n) hd
  have hd0 : (n : ℝ) + 0 < d := by linarith
  have h2max : (0 : ℝ) ≤ 2 * max 1 c := by linarith [le_max_left (1 : ℝ) c]
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hint_rad := integrable_bracket_rpow_mul_dilated hn le_rfl hd0 hBpos
  have hp_int : ∀ x ∈ Ω, Integrable (deconvSymbol γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β x) := by
    intro x hx
    refine (hint_rad.const_mul C₀).mono'
      (aestronglyMeasurable_deconvSymbol_radial hγ_meas.aestronglyMeasurable hΦ_meas x)
      (.of_forall fun ξ ↦ ?_)
    have hsym := norm_deconvSymbol_le_of_radial_gt_dim ha hb hc hd_pos hBpos hB_le (hBx x hx)
      (hγ_low ξ) hΦ_le
    simpa only [Real.rpow_zero, one_mul, C₀] using hsym
  let M : ℝ := C₀ * (2 * Real.pi ^ ((n : ℝ) / 2) / (Real.Gamma ((n : ℝ) / 2) * (d - (n : ℝ)))) *
      B ^ (-(n : ℝ))
  have hM_nn : 0 ≤ M := by
    have hn2 : 0 < (n : ℝ) / 2 := by positivity
    have hG : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos hn2
    have hdn : 0 < d - (n : ℝ) := by linarith
    positivity
  have hK_unif : ∀ x ∈ Ω, ∀ y : Euc n,
      ‖deconvKernel γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β x y‖ ≤ M := by
    intro x hx y
    have h1 : ‖deconvKernel γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β x y‖ ≤
        ∫ ξ : Euc n, C₀ * ((bracket ξ) ^ (0 : ℝ) * (1 + B * ‖ξ‖) ^ (-d)) := by
      rw [deconvKernel_def]
      refine norm_integral_le_of_norm_le (hint_rad.const_mul C₀) (.of_forall fun ξ ↦ ?_)
      rw [norm_mul, Circle.norm_coe _, one_mul, Real.rpow_zero, one_mul]
      exact norm_deconvSymbol_le_of_radial_gt_dim ha hb hc hd_pos hBpos hB_le (hBx x hx)
        (hγ_low ξ) hΦ_le
    rw [integral_const_mul] at h1
    have hrad := integral_bracket_rpow_mul_dilated_le hn le_rfl hd0 hBpos hB_le
    simp only [sub_zero] at hrad
    exact h1.trans ((mul_le_mul_of_nonneg_left hrad hC₀_nn).trans_eq (by simp only [M]; ring))
  have heq_ae :
      (fun x : Euc n ↦
        reconstructOp γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β g₁ x -
        reconstructOp γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β g₂ x) =ᵐ[volume.restrict Ω]
      (fun x : Euc n ↦
        (∫ y in Ω, deconvKernel γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β x y * g₁ y) -
        (∫ y in Ω, deconvKernel γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) α β x y * g₂ y)) := by
    filter_upwards [ae_restrict_mem hΩ_meas] with x hx
    rw [reconstructOp_eq_setIntegral_deconvKernel hΩ_meas hg₁_int hg₁_supp x (hp_int x hx),
      reconstructOp_eq_setIntegral_deconvKernel hΩ_meas hg₂_int hg₂_supp x (hp_int x hx)]
  rw [eLpNorm_congr_ae heq_ae]
  have h := eLpNorm_kernelOp_sub_le_of_bound hΩ_meas hΩ_fin hM_nn
    (stronglyMeasurable_uncurry_deconvKernel_radial hγ_meas hΦ_meas hβ_meas) hK_unif hp
    (memLp_one_iff_integrable.mpr hg₁_int.integrableOn)
    (memLp_one_iff_integrable.mpr hg₂_int.integrableOn)
  have hBpow : B ^ (-b) * B ^ (-(n : ℝ)) = B ^ (-(n : ℝ) - b) := by
    rw [← Real.rpow_add hBpos]
    congr 1
    ring
  have hM_eq : M * (volume Ω).toReal =
      a * c * ((2 * max 1 c) ^ (1 / d)) ^ b * (volume Ω).toReal *
        (2 * Real.pi ^ ((n : ℝ) / 2) / (Real.Gamma ((n : ℝ) / 2) * (d - (n : ℝ)))) *
        B ^ (-(n : ℝ) - b) := by
    calc
      M * (volume Ω).toReal
          = a * c * ((2 * max 1 c) ^ (1 / d)) ^ b * (volume Ω).toReal *
              (2 * Real.pi ^ ((n : ℝ) / 2) / (Real.Gamma ((n : ℝ) / 2) * (d - (n : ℝ)))) *
              (B ^ (-b) * B ^ (-(n : ℝ))) := by
            simp only [M, C₀]
            ring
      _ = _ := by rw [hBpow]
  rwa [hM_eq] at h

end SchurStability

end Papers.arxiv_2512_23342
