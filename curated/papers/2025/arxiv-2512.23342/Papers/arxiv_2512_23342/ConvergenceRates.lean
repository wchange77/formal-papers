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

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.Continuous

/-!
# Pointwise and `Lᵖ` Convergence Rates for Variable-Resolution Deconvolution

Formalization of Theorem 3 (`\label{thm:pointLp}`) of Karamehmedović, Maréchal, Carøe, and
Baalbaki (*Multi-resolution deconvolution*, `arXiv:2512.23342`), together with the sharp repaired
error decomposition for noisy data.

## Mathematical summary and erratum note

In Theorem 3 (`\label{thm:pointLp}`), given `a ≥ 1`, `b, c, d > 0`, `a⁻¹ ⟨ξ⟩^(-b) ≤ ‖γ̂(ξ)‖`,
`‖1 - φ̂(ξ)‖ ≤ c ‖ξ‖^d`, `f ∈ A^{2(b+d)}(ℝⁿ)` (with `f ∈ L¹`, `𝓕 f ∈ L¹` so that
`⟨ξ⟩^{2(b+d)} ‖𝓕 f‖` is integrable and Fourier inversion holds at `x`), and noisy data `g_δ = g + δ`
with `‖𝓕 δ ξ‖ ≤ E ⟨ξ⟩^σ` for `σ < -n - b - d`:

1. **Noiseless error bound (exact, order `O((α β(x))^d)`)**: for `α ∈ (0, 1]` and `x ∈ ℝⁿ`,
   `‖f x - R_{α,β} g (x)‖ ≤ (α β(x))^d * c * (1 + a² c C_β^d) * ∫ ξ, ⟨ξ⟩^{2(b+d)} * ‖𝓕 f ξ‖`,
   matching the exact noiseless term of the paper's proof.
2. **Noisy error bound (repaired — see `README.md#formalization-notes` Item 1)**:
   In the paper's proof of Theorem 3, the noise integral
   `∫ ξ, (‖φ̂(α β(x) ξ)‖ / ‖γ̂(ξ)‖) * ‖𝓕 δ ξ‖` is bounded using
   `‖φ̂(α β(x) ξ)‖ ≤ c (α β(x))^d ‖ξ‖^d` — conflating `‖φ̂(α β(x) ξ)‖` with
   `‖1 - φ̂(α β(x) ξ)‖` (which vanishes at `ξ = 0`, whereas `φ̂(0) = 1`). For nonzero noise `δ`
   independent of `α`, the noise term converges to `∫ ξ, e^{2π i x ξ} (𝓕 δ ξ / γ̂(ξ)) dξ ≠ 0`
   as `α → 0`, so `‖f x - R_{α,β} (g + δ) x‖` is not `O((α β(x))^d)` unless the noise amplitude `E`
   scales as `E = O(α^d)` (or one tracks the `O(E)` noise floor separately).
   We prove:
   - The **exact sharp noisy bound** (`Papers.«arxiv-2512.23342».norm_sub_reconstructOp_noisy_le`):
     `‖f x - R_{α,β}(g + δ) x‖ ≤`
     `C_bias * (α β x)^d + a (1 + c C_β^d) E (2 π^(n/2) / (Γ(n/2) |n + b + d + σ|))`
     for all `σ < -n - b - d` directly from `‖1 - φ̂(ζ)‖ ≤ c ‖ζ‖^d` (with no boundedness hypothesis
     on `φ̂`), together with `Papers.«arxiv-2512.23342».norm_sub_reconstructOp_noisy_le_of_bdd`
     for `σ < -n - b` when `‖φ̂‖ ≤ M_φ`.
   - The **repaired `O((α β(x))^d)` pointwise & `Lᵖ` rates** when `E ≤ E₀ * α^d` (matching the
     standard noise-level parameter choice `α ~ E^{1/d}`) or in the noiseless case `E = 0`
     (`Papers.«arxiv-2512.23342».norm_sub_reconstructOp_noiseless_le`,
     `Papers.«arxiv-2512.23342».eLpNorm_sub_reconstructOp_noiseless_le`,
     `Papers.«arxiv-2512.23342».norm_sub_reconstructOp_noisy_scaled_le`,
     `Papers.«arxiv-2512.23342».eLpNorm_sub_reconstructOp_noisy_scaled_le`,
     `Papers.«arxiv-2512.23342».norm_sub_reconstructOp_noisy_scaled_le_of_bdd`,
     `Papers.«arxiv-2512.23342».eLpNorm_sub_reconstructOp_noisy_scaled_le_of_bdd`).
   - A **concrete counterexample** in `Papers/arxiv-2512.23342/ErrataCounterexamples.lean` using
     the two-sided exponential kernel `γ(x) = φ(x) = (1/2) exp(-|x|)` (satisfying every hypothesis
     of Theorem 3, including the polynomial lower bound on `|γ̂(ξ)|`) and fixed noise
     `δ = γ ⋆ (γ ⋆ γ)`, showing `R_{α,β}(0 + δ) 0 → 1/4 ≠ 0` as `α ↘ 0`.

## Main declarations

* `Papers.«arxiv-2512.23342».integrable_bracket_rpow_mul_fourier`:
  `f ∈ A⁰ ∩ Aˢ` (`s ≥ 0`) implies `⟨ξ⟩ˢ ‖𝓕 f ξ‖` is integrable.
* `Papers.«arxiv-2512.23342».norm_sub_reconstructOp_noiseless_le`: exact pointwise
  `O((α β(x))^d)` bound for noiseless data (`E = 0`).
* `Papers.«arxiv-2512.23342».norm_sub_reconstructOp_noisy_le`,
  `Papers.«arxiv-2512.23342».norm_sub_reconstructOp_noisy_le_of_bdd`: exact pointwise bounds
  separating the `O((α β(x))^d)` regularization bias from the `O(E)` noise amplification floor.
* `Papers.«arxiv-2512.23342».norm_sub_reconstructOp_noisy_scaled_le`,
  `Papers.«arxiv-2512.23342».norm_sub_reconstructOp_noisy_scaled_le_of_bdd`: pointwise
  `O((α β(x))^d)` convergence rates when the noise level satisfies `E ≤ E₀ * α^d`.
* `Papers.«arxiv-2512.23342».eLpNorm_sub_le_of_pointwise_rate`,
  `Papers.«arxiv-2512.23342».eLpNorm_sub_reconstructOp_noiseless_le`,
  `Papers.«arxiv-2512.23342».eLpNorm_sub_reconstructOp_noisy_scaled_le`,
  `Papers.«arxiv-2512.23342».eLpNorm_sub_reconstructOp_noisy_scaled_le_of_bdd`: `Lᵖ` convergence
  rate bounds for all `p ∈ [1, ∞]` (`‖f - f_{α,β}‖_{Lᵖ} ≤ K * ‖(α β)^d‖_{Lᵖ}`).

## Source correspondence

* `main.tex`:
  - Theorem 3 (`\label{thm:pointLp}`), part (1) (pointwise rate):
    `Papers.«arxiv-2512.23342».norm_sub_reconstructOp_noiseless_le`,
    `Papers.«arxiv-2512.23342».norm_sub_reconstructOp_noisy_le`,
    `Papers.«arxiv-2512.23342».norm_sub_reconstructOp_noisy_scaled_le`,
    `Papers.«arxiv-2512.23342».norm_sub_reconstructOp_noisy_le_of_bdd`,
    `Papers.«arxiv-2512.23342».norm_sub_reconstructOp_noisy_scaled_le_of_bdd`.
  - Theorem 3 (`\label{thm:pointLp}`), part (2) (`Lᵖ` rate):
    `Papers.«arxiv-2512.23342».eLpNorm_sub_le_of_pointwise_rate`,
    `Papers.«arxiv-2512.23342».eLpNorm_sub_reconstructOp_noiseless_le`,
    `Papers.«arxiv-2512.23342».eLpNorm_sub_reconstructOp_noisy_scaled_le`,
    `Papers.«arxiv-2512.23342».eLpNorm_sub_reconstructOp_noisy_scaled_le_of_bdd`.

## Formalization notes

See `README.md#formalization-notes`, Item 1 (Theorem 3 unscaled noise term).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Module Real Set
open scoped ComplexConjugate ENNReal FourierTransform RealInnerProductSpace

namespace Papers.arxiv_2512_23342

section AuxiliaryBounds

variable {n : ℕ}

/-- Elementary inequality `(1 + r)^s ≤ 2^s * (1 + r^s)` for `r ≥ 0` and `s ≥ 0`. -/
theorem one_add_rpow_le {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (1 + r) ^ s ≤ (2 : ℝ) ^ s * (1 + r ^ s) := by
  have hmax : 1 + r ≤ 2 * max 1 r := by
    have h1 : (1 : ℝ) ≤ max 1 r := le_max_left 1 r
    have h2 : r ≤ max 1 r := le_max_right 1 r
    linarith
  have hpow : (1 + r) ^ s ≤ (2 * max 1 r) ^ s :=
    Real.rpow_le_rpow (by linarith) hmax hs
  rw [Real.mul_rpow zero_le_two (le_trans zero_le_one (le_max_left 1 r))] at hpow
  have hmax_pow : (max 1 r) ^ s ≤ 1 + r ^ s := by
    rcases le_total 1 r with h | h
    · rw [max_eq_right h]
      linarith [Real.rpow_nonneg hr s]
    · rw [max_eq_left h, Real.one_rpow]
      linarith [Real.rpow_nonneg hr s]
  exact hpow.trans (mul_le_mul_of_nonneg_left hmax_pow (Real.rpow_nonneg zero_le_two s))

/-- If `f ∈ A⁰(ℝⁿ) ∩ Aˢ(ℝⁿ)` with `s ≥ 0` (i.e. both `‖𝓕 f‖` and `‖ξ‖ˢ ‖𝓕 f‖` are integrable),
then `ξ ↦ ⟨ξ⟩ˢ * ‖𝓕 f ξ‖` is integrable on `ℝⁿ`. -/
theorem integrable_bracket_rpow_mul_fourier {s : ℝ} (hs : 0 ≤ s) {f : Euc n → ℂ}
    (hf0 : MemFourierWeightSpace 0 f) (hfs : MemFourierWeightSpace s f) :
    Integrable (fun ξ : Euc n ↦ (bracket ξ) ^ s * ‖𝓕 f ξ‖) := by
  rw [memFourierWeightSpace_iff] at hf0 hfs
  have h0 : Integrable (fun ξ : Euc n ↦ ‖𝓕 f ξ‖) := by
    simpa only [Real.rpow_zero, one_mul] using hf0
  have hdom : Integrable (fun ξ : Euc n ↦ (2 : ℝ) ^ s * (‖𝓕 f ξ‖ + ‖ξ‖ ^ s * ‖𝓕 f ξ‖)) :=
    (h0.add hfs).const_mul ((2 : ℝ) ^ s)
  have hmeas : AEStronglyMeasurable (fun ξ : Euc n ↦ (bracket ξ) ^ s * ‖𝓕 f ξ‖) volume :=
    (continuous_bracket.rpow_const fun ξ ↦ Or.inl (bracket_pos ξ).ne').aestronglyMeasurable.mul
      h0.aestronglyMeasurable
  refine hdom.mono' hmeas (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (bracket_nonneg ξ) _) (norm_nonneg _))]
  have h1 := one_add_rpow_le (norm_nonneg ξ) hs
  rw [bracket_def]
  calc
    (1 + ‖ξ‖) ^ s * ‖𝓕 f ξ‖
        ≤ ((2 : ℝ) ^ s * (1 + ‖ξ‖ ^ s)) * ‖𝓕 f ξ‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = (2 : ℝ) ^ s * (‖𝓕 f ξ‖ + ‖ξ‖ ^ s * ‖𝓕 f ξ‖) := by ring

/-- Pointwise bound on the noiseless bias integrand: if `a ≥ 1`, `b, c, d > 0`,
`a⁻¹ ⟨ξ⟩^(-b) ≤ ‖γhat ξ‖`, `‖1 - φhat ζ‖ ≤ c ‖ζ‖^d`, `0 < α ≤ 1`, and `0 < β x ≤ C_β`, then the
error multiplier satisfies
`‖1 - |γhat ξ|² φhat (α β x ξ) / denom‖ * ‖v‖ ≤ (α β x)^d * c (1 + a² c C_β^d) ⟨ξ⟩^(2(b+d)) ‖v‖`.
-/
theorem norm_bias_integrand_le {γhat φhat : Euc n → ℂ} {a b c d α Cβ : ℝ} {β : Euc n → ℝ}
    {x ξ : Euc n} (ha : 1 ≤ a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hβx_pos : 0 < β x) (hβx_le : β x ≤ Cβ)
    (hγ_low : a⁻¹ * (bracket ξ) ^ (-b) ≤ ‖γhat ξ‖)
    (hφ_lip : ∀ ζ : Euc n, ‖(1 : ℂ) - φhat ζ‖ ≤ c * ‖ζ‖ ^ d) (v : ℂ) :
    ‖((1 : ℂ) - ((‖γhat ξ‖ ^ 2 : ℝ) : ℂ) * φhat ((α * β x) • ξ) /
        (filterDenom (γhat ξ) (φhat ((α * β x) • ξ)) : ℂ)) * v‖ ≤
      (α * β x) ^ d * (c * (1 + a ^ 2 * c * Cβ ^ d)) *
        (bracket ξ) ^ (2 * (b + d)) * ‖v‖ := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hγ_pos : 0 < ‖γhat ξ‖ :=
    lt_of_lt_of_le (mul_pos (inv_pos.mpr ha_pos) (Real.rpow_pos_of_pos (bracket_pos ξ) _)) hγ_low
  have hγ_ne : γhat ξ ≠ 0 := norm_pos_iff.mp hγ_pos
  have h1 := norm_one_sub_filter_le (γhat ξ) (φhat ((α * β x) • ξ)) hγ_ne
  rw [norm_mul]
  have hαβ_pos : 0 < α * β x := mul_pos hα_pos hβx_pos
  have hαβ_le : α * β x ≤ Cβ := by
    calc
      α * β x ≤ 1 * β x := mul_le_mul_of_nonneg_right hα_le hβx_pos.le
      _ = β x := one_mul _
      _ ≤ Cβ := hβx_le
  have hφ_bound : ‖(1 : ℂ) - φhat ((α * β x) • ξ)‖ ≤ c * (α * β x) ^ d * ‖ξ‖ ^ d := by
    have h := hφ_lip ((α * β x) • ξ)
    rw [norm_smul, Real.norm_of_nonneg hαβ_pos.le,
      Real.mul_rpow hαβ_pos.le (norm_nonneg ξ)] at h
    linarith
  -- Bound `1 / ‖γhat ξ‖² ≤ a² * ⟨ξ⟩^(2b)`.
  have hγ_inv : 1 / ‖γhat ξ‖ ^ 2 ≤ a ^ 2 * (bracket ξ) ^ (2 * b) := by
    have hlow_pos : 0 < a⁻¹ * (bracket ξ) ^ (-b) :=
      mul_pos (inv_pos.mpr ha_pos) (Real.rpow_pos_of_pos (bracket_pos ξ) _)
    have hsq : (a⁻¹ * (bracket ξ) ^ (-b)) ^ 2 ≤ ‖γhat ξ‖ ^ 2 :=
      sq_le_sq' (by linarith) hγ_low
    have hinv_le : 1 / ‖γhat ξ‖ ^ 2 ≤ 1 / (a⁻¹ * (bracket ξ) ^ (-b)) ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hlow_pos) hsq
    refine hinv_le.trans (le_of_eq ?_)
    rw [mul_pow, inv_pow, ← Real.rpow_natCast ((bracket ξ) ^ (-b)) 2,
      ← Real.rpow_mul (bracket_nonneg ξ)]
    have h2b : (-b) * (2 : ℕ) = -(2 * b) := by push_cast; ring
    rw [h2b, Real.rpow_neg (bracket_nonneg ξ)]
    field_simp
  -- Bound `‖ξ‖^d ≤ ⟨ξ⟩^d` and `‖ξ‖^d * ⟨ξ⟩^(2b) ≤ ⟨ξ⟩^(2b + d)`.
  have hξ_d : ‖ξ‖ ^ d ≤ (bracket ξ) ^ d :=
    Real.rpow_le_rpow (norm_nonneg ξ) (norm_le_bracket ξ) hd.le
  have hαβ_d_le : (α * β x) ^ d ≤ Cβ ^ d :=
    Real.rpow_le_rpow hαβ_pos.le hαβ_le hd.le
  have hbr_ge1 : 1 ≤ (bracket ξ) ^ (2 * b + d) :=
    Real.one_le_rpow (one_le_bracket ξ) (by linarith)
  have hterm2 : ‖(1 : ℂ) - φhat ((α * β x) • ξ)‖ / ‖γhat ξ‖ ^ 2 ≤
      a ^ 2 * c * Cβ ^ d * (bracket ξ) ^ (2 * b + d) := by
    rw [div_eq_mul_one_div]
    calc
      ‖(1 : ℂ) - φhat ((α * β x) • ξ)‖ * (1 / ‖γhat ξ‖ ^ 2)
          ≤ (c * (α * β x) ^ d * ‖ξ‖ ^ d) * (a ^ 2 * (bracket ξ) ^ (2 * b)) :=
            mul_le_mul hφ_bound hγ_inv (by positivity) (by positivity)
      _ ≤ (c * Cβ ^ d * (bracket ξ) ^ d) * (a ^ 2 * (bracket ξ) ^ (2 * b)) := by
            have hcC_nonneg : 0 ≤ c * Cβ ^ d :=
              mul_nonneg hc.le (Real.rpow_nonneg (le_trans hβx_pos.le hβx_le) _)
            have ha2_nonneg : 0 ≤ a ^ 2 * (bracket ξ) ^ (2 * b) :=
              mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (bracket_nonneg ξ) _)
            have hleft : c * (α * β x) ^ d * ‖ξ‖ ^ d ≤ c * Cβ ^ d * (bracket ξ) ^ d :=
              mul_le_mul (mul_le_mul_of_nonneg_left hαβ_d_le hc.le) hξ_d
                (Real.rpow_nonneg (norm_nonneg _) _) hcC_nonneg
            exact mul_le_mul hleft le_rfl ha2_nonneg
              (mul_nonneg hcC_nonneg (Real.rpow_nonneg (bracket_nonneg _) _))
      _ = a ^ 2 * c * Cβ ^ d * ((bracket ξ) ^ (2 * b) * (bracket ξ) ^ d) := by ring
      _ = a ^ 2 * c * Cβ ^ d * (bracket ξ) ^ (2 * b + d) := by
            rw [← Real.rpow_add (bracket_pos ξ)]
  have hfac_bound :
      ‖(1 : ℂ) - φhat ((α * β x) • ξ)‖ *
          (1 + ‖(1 : ℂ) - φhat ((α * β x) • ξ)‖ / ‖γhat ξ‖ ^ 2) ≤
        (α * β x) ^ d * (c * (1 + a ^ 2 * c * Cβ ^ d)) * (bracket ξ) ^ (2 * (b + d)) := by
    have hinner : 1 + ‖(1 : ℂ) - φhat ((α * β x) • ξ)‖ / ‖γhat ξ‖ ^ 2 ≤
        (1 + a ^ 2 * c * Cβ ^ d) * (bracket ξ) ^ (2 * b + d) := by
      have hCβ_nonneg : 0 ≤ Cβ := le_trans hβx_pos.le hβx_le
      nlinarith [hterm2, hbr_ge1, show 0 ≤ a ^ 2 * c * Cβ ^ d by positivity]
    calc
      ‖(1 : ℂ) - φhat ((α * β x) • ξ)‖ *
            (1 + ‖(1 : ℂ) - φhat ((α * β x) • ξ)‖ / ‖γhat ξ‖ ^ 2)
          ≤ (c * (α * β x) ^ d * (bracket ξ) ^ d) *
              ((1 + a ^ 2 * c * Cβ ^ d) * (bracket ξ) ^ (2 * b + d)) := by
            have hpre : 0 ≤ c * (α * β x) ^ d :=
              mul_nonneg hc.le (Real.rpow_nonneg hαβ_pos.le _)
            refine mul_le_mul ?_ hinner (by positivity)
              (mul_nonneg hpre (Real.rpow_nonneg (bracket_nonneg _) _))
            exact hφ_bound.trans (mul_le_mul_of_nonneg_left hξ_d hpre)
      _ = (α * β x) ^ d * (c * (1 + a ^ 2 * c * Cβ ^ d)) *
            ((bracket ξ) ^ d * (bracket ξ) ^ (2 * b + d)) := by ring
      _ = (α * β x) ^ d * (c * (1 + a ^ 2 * c * Cβ ^ d)) *
            (bracket ξ) ^ (2 * (b + d)) := by
            rw [← Real.rpow_add (bracket_pos ξ)]
            congr 2
            ring
  exact mul_le_mul_of_nonneg_right (h1.trans hfac_bound) (norm_nonneg v)

end AuxiliaryBounds

section ConvergenceRates

variable {n : ℕ}

private lemma integrable_reconstructIntegrand_of_lip {γhat φhat f g : Euc n → ℂ} {β : Euc n → ℝ}
    {b c d α Cβ : ℝ} {x : Euc n} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hβx_pos : 0 < β x) (hβx_le : β x ≤ Cβ)
    (hγ_meas : AEStronglyMeasurable γhat volume) (hφ_meas : Measurable φhat)
    (hφ_lip : ∀ ζ : Euc n, ‖(1 : ℂ) - φhat ζ‖ ≤ c * ‖ζ‖ ^ d)
    (hf₁ : Integrable f) (hf0 : MemFourierWeightSpace 0 f)
    (hfs : MemFourierWeightSpace (2 * (b + d)) f)
    (hg_fourier : ∀ᵐ ξ, 𝓕 g ξ = γhat ξ * 𝓕 f ξ) :
    Integrable (reconstructIntegrand γhat φhat α β g x) := by
  have hαβ_pos : 0 < α * β x := mul_pos hα_pos hβx_pos
  have hαβ_le : α * β x ≤ Cβ := by
    calc
      α * β x ≤ 1 * β x := mul_le_mul_of_nonneg_right hα_le hβx_pos.le
      _ = β x := one_mul _
      _ ≤ Cβ := hβx_le
  have hCβ_nonneg : 0 ≤ Cβ := le_trans hβx_pos.le hβx_le
  have hint_br : Integrable (fun ξ : Euc n ↦ (bracket ξ) ^ (2 * (b + d)) * ‖𝓕 f ξ‖) :=
    integrable_bracket_rpow_mul_fourier (by linarith) hf0 hfs
  have hdom : Integrable (fun ξ : Euc n ↦
      (1 + c * Cβ ^ d) * ((bracket ξ) ^ (2 * (b + d)) * ‖𝓕 f ξ‖)) :=
    hint_br.const_mul _
  have hmeas : AEStronglyMeasurable (reconstructIntegrand γhat φhat α β g x) volume := by
    have h1 : Continuous (fun ξ : Euc n ↦ (𝐞 ⟪x, ξ⟫ : ℂ)) :=
      continuous_subtype_val.comp
        (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id))
    have hφm : AEStronglyMeasurable (fun ξ : Euc n ↦ φhat ((α * β x) • ξ)) volume :=
      (hφ_meas.comp (continuous_id.const_smul (α * β x)).measurable).aestronglyMeasurable
    have hsym := aestronglyMeasurable_deconvSymbol α β x hγ_meas hφm
    have hgF : AEStronglyMeasurable (𝓕 g) volume :=
      (hγ_meas.mul hf₁.continuous_fourier.aestronglyMeasurable).congr
        (hg_fourier.mono fun _ h ↦ h.symm)
    exact ((h1.aestronglyMeasurable.mul hsym).mul hgF).congr
      (.of_forall fun ξ ↦ (reconstructIntegrand_def _ _ _ _ _ _ _).symm)
  refine hdom.mono' hmeas ?_
  filter_upwards [hg_fourier] with ξ hξg
  rw [reconstructIntegrand_def, norm_mul, norm_mul, Circle.norm_coe _, one_mul,
    norm_deconvSymbol, hξg, norm_mul]
  have hratio : ‖γhat ξ‖ ^ 2 / filterDenom (γhat ξ) (φhat ((α * β x) • ξ)) ≤ 1 := by
    by_cases h0 : filterDenom (γhat ξ) (φhat ((α * β x) • ξ)) = 0
    · rw [h0, div_zero]; exact zero_le_one
    · exact (div_le_one (lt_of_le_of_ne (filterDenom_nonneg _ _) (Ne.symm h0))).mpr
        (norm_sq_le_filterDenom _ _)
  have hφ_norm : ‖φhat ((α * β x) • ξ)‖ ≤ (1 + c * Cβ ^ d) * (bracket ξ) ^ (2 * (b + d)) := by
    have htri : ‖φhat ((α * β x) • ξ)‖ ≤ 1 + ‖(1 : ℂ) - φhat ((α * β x) • ξ)‖ := by
      calc
        ‖φhat ((α * β x) • ξ)‖
            = ‖(1 : ℂ) - ((1 : ℂ) - φhat ((α * β x) • ξ))‖ := by rw [sub_sub_cancel]
        _ ≤ ‖(1 : ℂ)‖ + ‖(1 : ℂ) - φhat ((α * β x) • ξ)‖ := norm_sub_le _ _
        _ = 1 + ‖(1 : ℂ) - φhat ((α * β x) • ξ)‖ := by rw [norm_one]
    have hlip := hφ_lip ((α * β x) • ξ)
    rw [norm_smul, Real.norm_of_nonneg hαβ_pos.le,
      Real.mul_rpow hαβ_pos.le (norm_nonneg ξ)] at hlip
    have hαβd : (α * β x) ^ d ≤ Cβ ^ d := Real.rpow_le_rpow hαβ_pos.le hαβ_le hd.le
    have hξd : ‖ξ‖ ^ d ≤ (bracket ξ) ^ (2 * (b + d)) :=
      (Real.rpow_le_rpow (norm_nonneg ξ) (norm_le_bracket ξ) hd.le).trans
        (Real.rpow_le_rpow_of_exponent_le (one_le_bracket ξ) (by linarith))
    have h1br : (1 : ℝ) ≤ (bracket ξ) ^ (2 * (b + d)) :=
      Real.one_le_rpow (one_le_bracket ξ) (by linarith)
    have hmul_lip : c * ((α * β x) ^ d * ‖ξ‖ ^ d) ≤ c * Cβ ^ d * (bracket ξ) ^ (2 * (b + d)) := by
      calc
        c * ((α * β x) ^ d * ‖ξ‖ ^ d)
            = (c * (α * β x) ^ d) * ‖ξ‖ ^ d := by ring
        _ ≤ (c * Cβ ^ d) * (bracket ξ) ^ (2 * (b + d)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hαβd hc.le) hξd
                (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
        _ = c * Cβ ^ d * (bracket ξ) ^ (2 * (b + d)) := by ring
    nlinarith [htri, hlip, hmul_lip, h1br]
  calc
    ‖γhat ξ‖ * ‖φhat ((α * β x) • ξ)‖ / filterDenom (γhat ξ) (φhat ((α * β x) • ξ)) *
        (‖γhat ξ‖ * ‖𝓕 f ξ‖)
        = (‖γhat ξ‖ ^ 2 / filterDenom (γhat ξ) (φhat ((α * β x) • ξ))) *
            (‖φhat ((α * β x) • ξ)‖ * ‖𝓕 f ξ‖) := by ring
    _ ≤ 1 * (((1 + c * Cβ ^ d) * (bracket ξ) ^ (2 * (b + d))) * ‖𝓕 f ξ‖) := by
          refine mul_le_mul hratio (mul_le_mul_of_nonneg_right hφ_norm (norm_nonneg _))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
    _ = (1 + c * Cβ ^ d) * ((bracket ξ) ^ (2 * (b + d)) * ‖𝓕 f ξ‖) := by ring

private lemma norm_reconstructIntegrand_noise_le {γhat φhat δ : Euc n → ℂ} {β : Euc n → ℝ}
    {a b α Mφ E σ : ℝ} {x ξ : Euc n} (ha : 1 ≤ a) (hMφ : 0 ≤ Mφ)
    (hγ_low : a⁻¹ * (bracket ξ) ^ (-b) ≤ ‖γhat ξ‖)
    (hφ_bdd : ∀ ζ : Euc n, ‖φhat ζ‖ ≤ Mφ)
    (hδ_fourier : ‖𝓕 δ ξ‖ ≤ E * (bracket ξ) ^ σ) :
    ‖reconstructIntegrand γhat φhat α β δ x ξ‖ ≤ (a * Mφ * E) * (bracket ξ) ^ (b + σ) := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  rw [reconstructIntegrand_def, norm_mul, norm_mul, Circle.norm_coe _, one_mul]
  have hγ_pos : 0 < ‖γhat ξ‖ :=
    lt_of_lt_of_le (mul_pos (inv_pos.mpr ha_pos) (Real.rpow_pos_of_pos (bracket_pos ξ) _)) hγ_low
  have hsym_le : ‖deconvSymbol γhat φhat α β x ξ‖ ≤ Mφ * (a * (bracket ξ) ^ b) := by
    have hdiv := norm_deconvSymbol_le_div_norm γhat φhat α β x ξ (norm_pos_iff.mp hγ_pos)
    have hinv : 1 / ‖γhat ξ‖ ≤ a * (bracket ξ) ^ b := by
      have hlow_pos : 0 < a⁻¹ * (bracket ξ) ^ (-b) :=
        mul_pos (inv_pos.mpr ha_pos) (Real.rpow_pos_of_pos (bracket_pos ξ) _)
      have hi := one_div_le_one_div_of_le hlow_pos hγ_low
      refine hi.trans (le_of_eq ?_)
      rw [Real.rpow_neg (bracket_nonneg ξ)]
      field_simp
    calc
      ‖deconvSymbol γhat φhat α β x ξ‖
          ≤ ‖φhat ((α * β x) • ξ)‖ * (1 / ‖γhat ξ‖) := by rwa [div_eq_mul_one_div] at hdiv
      _ ≤ Mφ * (a * (bracket ξ) ^ b) := mul_le_mul (hφ_bdd _) hinv (by positivity) hMφ
  calc
    ‖deconvSymbol γhat φhat α β x ξ‖ * ‖𝓕 δ ξ‖
        ≤ (Mφ * (a * (bracket ξ) ^ b)) * (E * (bracket ξ) ^ σ) :=
          mul_le_mul hsym_le hδ_fourier (norm_nonneg _)
            (mul_nonneg hMφ (mul_nonneg (le_trans zero_le_one ha)
              (Real.rpow_nonneg (bracket_nonneg ξ) _)))
    _ = (a * Mφ * E) * ((bracket ξ) ^ b * (bracket ξ) ^ σ) := by ring
    _ = (a * Mφ * E) * (bracket ξ) ^ (b + σ) := by rw [← Real.rpow_add (bracket_pos ξ)]

private lemma aestronglyMeasurable_reconstructIntegrand_of_integrable {γhat φhat δ : Euc n → ℂ}
    {β : Euc n → ℝ} (α : ℝ) (x : Euc n) (hγ_meas : AEStronglyMeasurable γhat volume)
    (hφ_meas : Measurable φhat) (hδ₁ : Integrable δ) :
    AEStronglyMeasurable (reconstructIntegrand γhat φhat α β δ x) volume := by
  have h1 : Continuous (fun ξ : Euc n ↦ (𝐞 ⟪x, ξ⟫ : ℂ)) :=
    continuous_subtype_val.comp
      (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id))
  have hφm : AEStronglyMeasurable (fun ξ : Euc n ↦ φhat ((α * β x) • ξ)) volume :=
    (hφ_meas.comp (continuous_id.const_smul (α * β x)).measurable).aestronglyMeasurable
  have hsym := aestronglyMeasurable_deconvSymbol α β x hγ_meas hφm
  exact ((h1.aestronglyMeasurable.mul hsym).mul
    hδ₁.continuous_fourier.aestronglyMeasurable).congr
      (.of_forall fun ξ ↦ (reconstructIntegrand_def _ _ _ _ _ _ _).symm)

private lemma integrable_reconstructIntegrand_of_noise (hn : 0 < n) {γhat φhat δ : Euc n → ℂ}
    {β : Euc n → ℝ} {a b α Mφ E σ : ℝ} {x : Euc n}
    (ha : 1 ≤ a) (hMφ : 0 ≤ Mφ) (hσ : σ < -(n : ℝ) - b)
    (hγ_meas : AEStronglyMeasurable γhat volume)
    (hγ_low : ∀ ξ : Euc n, a⁻¹ * (bracket ξ) ^ (-b) ≤ ‖γhat ξ‖)
    (hφ_meas : Measurable φhat) (hφ_bdd : ∀ ζ : Euc n, ‖φhat ζ‖ ≤ Mφ)
    (hδ₁ : Integrable δ) (hδ_fourier : ∀ ξ : Euc n, ‖𝓕 δ ξ‖ ≤ E * (bracket ξ) ^ σ) :
    Integrable (reconstructIntegrand γhat φhat α β δ x) := by
  have hσ_int : b + σ < -(n : ℝ) := by linarith
  have hdom : Integrable (fun ξ : Euc n ↦ (a * Mφ * E) * (bracket ξ) ^ (b + σ)) :=
    (integrable_bracket_rpow hn hσ_int).const_mul _
  exact hdom.mono' (aestronglyMeasurable_reconstructIntegrand_of_integrable α x hγ_meas hφ_meas hδ₁)
    (.of_forall fun ξ ↦
      norm_reconstructIntegrand_noise_le ha hMφ (hγ_low ξ) hφ_bdd (hδ_fourier ξ))

private lemma stronglyMeasurable_reconstructOp {γhat φhat g : Euc n → ℂ} {β : Euc n → ℝ}
    {α : ℝ} (hγ_meas : Measurable γhat) (hφ_meas : Measurable φhat) (hβ_meas : Measurable β)
    (hg₁ : Integrable g) :
    StronglyMeasurable (reconstructOp γhat φhat α β g) := by
  have hsym := measurable_uncurry_deconvSymbol α hγ_meas hφ_meas hβ_meas
  have he : Measurable (fun p : Euc n × Euc n ↦ reconstructIntegrand γhat φhat α β g p.1 p.2) := by
    simp_rw [reconstructIntegrand_def]
    have h1 : Continuous (fun p : Euc n × Euc n ↦ (𝐞 ⟪p.1, p.2⟫ : ℂ)) :=
      continuous_subtype_val.comp
        (Real.continuous_fourierChar.comp (continuous_fst.inner continuous_snd))
    exact (h1.measurable.mul hsym).mul (hg₁.continuous_fourier.measurable.comp measurable_snd)
  have heq : reconstructOp γhat φhat α β g =
      fun x : Euc n ↦ ∫ ξ : Euc n, reconstructIntegrand γhat φhat α β g x ξ :=
    funext (reconstructOp_def γhat φhat α β g)
  rw [heq]
  exact StronglyMeasurable.integral_prod_right' (ν := volume) he.stronglyMeasurable

/-- Noiseless pointwise convergence rate: under the polynomial lower bound
`a⁻¹ ⟨ξ⟩^(-b) ≤ ‖γhat ξ‖` (`a ≥ 1`, `b > 0`), the mollifier approximation bound
`‖1 - φhat ζ‖ ≤ c ‖ζ‖^d` (`c, d > 0`), resolution upper bound `0 < β x ≤ C_β`, target regularity
`f ∈ L¹ ∩ A^{2(b+d)}(ℝⁿ)` continuous at `x`, and exact data `𝓕 g = γhat * 𝓕 f` a.e., for every
`α ∈ (0, 1]` and `x ∈ ℝⁿ`:
`‖f x - R_{α,β} g (x)‖ ≤ (α β x)^d * c * (1 + a² c C_β^d) * ∫ ξ, ⟨ξ⟩^{2(b+d)} * ‖𝓕 f ξ‖`. -/
theorem norm_sub_reconstructOp_noiseless_le {γhat φhat f g : Euc n → ℂ} {β : Euc n → ℝ}
    {a b c d α Cβ : ℝ} {x : Euc n}
    (ha : 1 ≤ a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hβx_pos : 0 < β x) (hβx_le : β x ≤ Cβ)
    (hγ_meas : AEStronglyMeasurable γhat volume)
    (hγ_low : ∀ ξ : Euc n, a⁻¹ * (bracket ξ) ^ (-b) ≤ ‖γhat ξ‖)
    (hφ_meas : Measurable φhat)
    (hφ_lip : ∀ ζ : Euc n, ‖(1 : ℂ) - φhat ζ‖ ≤ c * ‖ζ‖ ^ d)
    (hf₁ : Integrable f) (hfs : MemFourierWeightSpace (2 * (b + d)) f)
    (hf_cont : ContinuousAt f x) (hg_fourier : ∀ᵐ ξ, 𝓕 g ξ = γhat ξ * 𝓕 f ξ) :
    ‖f x - reconstructOp γhat φhat α β g x‖ ≤
      (α * β x) ^ d * (c * (1 + a ^ 2 * c * Cβ ^ d) *
        ∫ ξ : Euc n, (bracket ξ) ^ (2 * (b + d)) * ‖𝓕 f ξ‖) := by
  have hf0 : MemFourierWeightSpace 0 f :=
    memFourierWeightSpace_zero_of_integrable (by linarith) hf₁ hfs
  have hrec_int : Integrable (reconstructIntegrand γhat φhat α β g x) :=
    integrable_reconstructIntegrand_of_lip hb hc hd hα_pos hα_le hβx_pos hβx_le
      hγ_meas hφ_meas hφ_lip hf₁ hf0 hfs hg_fourier
  have hfF_int : Integrable (𝓕 f) := by
    rw [memFourierWeightSpace_iff] at hf0
    have hnorm : Integrable (fun ξ : Euc n ↦ ‖𝓕 f ξ‖) := by
      simpa only [Real.rpow_zero, one_mul] using hf0
    exact hnorm.mono' hf₁.continuous_fourier.aestronglyMeasurable (.of_forall fun _ ↦ le_rfl)
  have hinv : f x = 𝓕⁻ (𝓕 f) x := (hf₁.fourierInv_fourier_eq hfF_int hf_cont).symm
  have hF_char_int : Integrable (fun ξ : Euc n ↦ (𝐞 ⟪x, ξ⟫ : ℂ) * 𝓕 f ξ) := by
    refine hfF_int.norm.mono' ?_ (.of_forall fun ξ ↦ ?_)
    · have h1 : Continuous (fun ξ : Euc n ↦ (𝐞 ⟪x, ξ⟫ : ℂ)) :=
        continuous_subtype_val.comp
          (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id))
      exact h1.aestronglyMeasurable.mul hfF_int.aestronglyMeasurable
    · rw [norm_mul, Circle.norm_coe _, one_mul]
  have hinv_eq : f x = ∫ ξ : Euc n, (𝐞 ⟪x, ξ⟫ : ℂ) * 𝓕 f ξ := by
    rw [hinv, Real.fourierInv_eq]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    have hcomm : ⟪ξ, x⟫ = ⟪x, ξ⟫ := (real_inner_comm ξ x).symm
    change (𝐞 ⟪ξ, x⟫ : ℂ) * 𝓕 f ξ = (𝐞 ⟪x, ξ⟫ : ℂ) * 𝓕 f ξ
    rw [hcomm]
  have hint_br : Integrable (fun ξ : Euc n ↦ (bracket ξ) ^ (2 * (b + d)) * ‖𝓕 f ξ‖) :=
    integrable_bracket_rpow_mul_fourier (by linarith) hf0 hfs
  have hdom : Integrable
      (fun ξ : Euc n ↦
        (α * β x) ^ d * (c * (1 + a ^ 2 * c * Cβ ^ d)) *
          ((bracket ξ) ^ (2 * (b + d)) * ‖𝓕 f ξ‖)) :=
    hint_br.const_mul _
  rw [hinv_eq, reconstructOp_def, ← integral_sub hF_char_int hrec_int]
  have hle :
      ‖∫ ξ : Euc n, ((𝐞 ⟪x, ξ⟫ : ℂ) * 𝓕 f ξ - reconstructIntegrand γhat φhat α β g x ξ)‖ ≤
        ∫ ξ : Euc n,
          (α * β x) ^ d * (c * (1 + a ^ 2 * c * Cβ ^ d)) *
            ((bracket ξ) ^ (2 * (b + d)) * ‖𝓕 f ξ‖) := by
    refine norm_integral_le_of_norm_le hdom ?_
    filter_upwards [hg_fourier] with ξ hξg
    have hmul : conj (γhat ξ) * γhat ξ = ((‖γhat ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hfac :
        (𝐞 ⟪x, ξ⟫ : ℂ) * 𝓕 f ξ - reconstructIntegrand γhat φhat α β g x ξ =
          (𝐞 ⟪x, ξ⟫ : ℂ) *
            (((1 : ℂ) - ((‖γhat ξ‖ ^ 2 : ℝ) : ℂ) * φhat ((α * β x) • ξ) /
              (filterDenom (γhat ξ) (φhat ((α * β x) • ξ)) : ℂ)) * 𝓕 f ξ) := by
      rw [reconstructIntegrand_def, deconvSymbol_def, hξg, ← hmul]
      ring
    rw [hfac, norm_mul, Circle.norm_coe _, one_mul]
    have hbnd := norm_bias_integrand_le ha hb hc hd hα_pos hα_le hβx_pos hβx_le (hγ_low ξ)
      hφ_lip (𝓕 f ξ)
    linarith
  rw [integral_const_mul] at hle
  linarith

/-- Bounded-mollifier noisy pointwise error decomposition: in the presence of additive data noise
`g_δ = g + δ` with `‖𝓕 δ ξ‖ ≤ E ⟨ξ⟩^σ` (`σ < -n - b`, `E ≥ 0`) and bounded mollifier
`‖φhat ζ‖ ≤ M_φ`, for `n ≥ 1`, `α ∈ (0, 1]`, and `x ∈ ℝⁿ`:
`‖f x - R_{α,β} (g + δ) x‖ ≤ (α β x)^d * C_bias + a M_φ E * 2 π^(n/2) / (Γ(n/2) |n + b + σ|)`. -/
theorem norm_sub_reconstructOp_noisy_le_of_bdd (hn : 0 < n) {γhat φhat f g δ : Euc n → ℂ}
    {β : Euc n → ℝ} {a b c d α Cβ Mφ E σ : ℝ} {x : Euc n}
    (ha : 1 ≤ a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hβx_pos : 0 < β x) (hβx_le : β x ≤ Cβ)
    (hMφ : 0 ≤ Mφ) (hE : 0 ≤ E) (hσ : σ < -(n : ℝ) - b)
    (hγ_meas : AEStronglyMeasurable γhat volume)
    (hγ_low : ∀ ξ : Euc n, a⁻¹ * (bracket ξ) ^ (-b) ≤ ‖γhat ξ‖)
    (hφ_meas : Measurable φhat)
    (hφ_lip : ∀ ζ : Euc n, ‖(1 : ℂ) - φhat ζ‖ ≤ c * ‖ζ‖ ^ d)
    (hφ_bdd : ∀ ζ : Euc n, ‖φhat ζ‖ ≤ Mφ)
    (hf₁ : Integrable f) (hfs : MemFourierWeightSpace (2 * (b + d)) f)
    (hf_cont : ContinuousAt f x) (hg₁ : Integrable g) (hδ₁ : Integrable δ)
    (hg_fourier : ∀ᵐ ξ, 𝓕 g ξ = γhat ξ * 𝓕 f ξ)
    (hδ_fourier : ∀ ξ : Euc n, ‖𝓕 δ ξ‖ ≤ E * (bracket ξ) ^ σ) :
    ‖f x - reconstructOp γhat φhat α β (g + δ) x‖ ≤
      (α * β x) ^ d * (c * (1 + a ^ 2 * c * Cβ ^ d) *
        ∫ ξ : Euc n, (bracket ξ) ^ (2 * (b + d)) * ‖𝓕 f ξ‖) +
      a * Mφ * E *
        (2 * Real.pi ^ ((n : ℝ) / 2) / (Real.Gamma ((n : ℝ) / 2) * |b + σ + (n : ℝ)|)) := by
  have hf0 : MemFourierWeightSpace 0 f :=
    memFourierWeightSpace_zero_of_integrable (by linarith) hf₁ hfs
  have hrec_g : Integrable (reconstructIntegrand γhat φhat α β g x) :=
    integrable_reconstructIntegrand_of_lip hb hc hd hα_pos hα_le hβx_pos hβx_le
      hγ_meas hφ_meas hφ_lip hf₁ hf0 hfs hg_fourier
  have hrec_δ : Integrable (reconstructIntegrand γhat φhat α β δ x) :=
    integrable_reconstructIntegrand_of_noise hn ha hMφ hσ hγ_meas hγ_low hφ_meas hφ_bdd hδ₁
      hδ_fourier
  have hadd : reconstructOp γhat φhat α β (g + δ) x =
      reconstructOp γhat φhat α β g x + reconstructOp γhat φhat α β δ x := by
    simp only [reconstructOp_def, ← integral_add hrec_g hrec_δ]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only [reconstructIntegrand_def, hg₁.fourier_add hδ₁, Pi.add_apply]
    ring
  rw [hadd]
  have htri : ‖f x - (reconstructOp γhat φhat α β g x + reconstructOp γhat φhat α β δ x)‖ ≤
      ‖f x - reconstructOp γhat φhat α β g x‖ + ‖reconstructOp γhat φhat α β δ x‖ := by
    have heq : f x - (reconstructOp γhat φhat α β g x + reconstructOp γhat φhat α β δ x) =
        (f x - reconstructOp γhat φhat α β g x) - reconstructOp γhat φhat α β δ x := by ring
    rw [heq]
    exact norm_sub_le _ _
  have hbias := norm_sub_reconstructOp_noiseless_le ha hb hc hd hα_pos hα_le hβx_pos hβx_le
    hγ_meas hγ_low hφ_meas hφ_lip hf₁ hfs hf_cont hg_fourier
  have hσ_int : b + σ < -(n : ℝ) := by linarith
  have hnoise_dom : Integrable (fun ξ : Euc n ↦ (a * Mφ * E) * (bracket ξ) ^ (b + σ)) :=
    (integrable_bracket_rpow hn hσ_int).const_mul _
  have hnoise : ‖reconstructOp γhat φhat α β δ x‖ ≤
      a * Mφ * E *
        (2 * Real.pi ^ ((n : ℝ) / 2) / (Real.Gamma ((n : ℝ) / 2) * |b + σ + (n : ℝ)|)) := by
    have h1 : ‖reconstructOp γhat φhat α β δ x‖ ≤
        ∫ ξ : Euc n, (a * Mφ * E) * (bracket ξ) ^ (b + σ) := by
      rw [reconstructOp_def]
      exact norm_integral_le_of_norm_le hnoise_dom (.of_forall fun ξ ↦
        norm_reconstructIntegrand_noise_le ha hMφ (hγ_low ξ) hφ_bdd (hδ_fourier ξ))
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (integral_bracket_rpow_le hn hσ_int)
      (mul_nonneg (mul_nonneg (le_trans zero_le_one ha) hMφ) hE))
  exact htri.trans (add_le_add hbias hnoise)

private lemma norm_reconstructIntegrand_noise_lip_le {γhat φhat δ : Euc n → ℂ} {β : Euc n → ℝ}
    {a b c d α Cβ E σ : ℝ} {x ξ : Euc n}
    (ha : 1 ≤ a) (hc : 0 < c) (hd : 0 < d)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hβx_pos : 0 < β x) (hβx_le : β x ≤ Cβ)
    (hγ_low : a⁻¹ * (bracket ξ) ^ (-b) ≤ ‖γhat ξ‖)
    (hφ_lip : ∀ ζ : Euc n, ‖(1 : ℂ) - φhat ζ‖ ≤ c * ‖ζ‖ ^ d)
    (hδ_fourier : ‖𝓕 δ ξ‖ ≤ E * (bracket ξ) ^ σ) :
    ‖reconstructIntegrand γhat φhat α β δ x ξ‖ ≤
      (a * (1 + c * Cβ ^ d) * E) * (bracket ξ) ^ (b + d + σ) := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hαβ_pos : 0 < α * β x := mul_pos hα_pos hβx_pos
  have hαβ_le : α * β x ≤ Cβ := by nlinarith
  have hCβ_nn : 0 ≤ Cβ := le_trans hβx_pos.le hβx_le
  have hφ_norm : ‖φhat ((α * β x) • ξ)‖ ≤ (1 + c * Cβ ^ d) * (bracket ξ) ^ d := by
    have htri : ‖φhat ((α * β x) • ξ)‖ ≤ 1 + ‖(1 : ℂ) - φhat ((α * β x) • ξ)‖ := by
      calc
        ‖φhat ((α * β x) • ξ)‖ = ‖(1 : ℂ) - ((1 : ℂ) - φhat ((α * β x) • ξ))‖ := by
          rw [sub_sub_cancel]
        _ ≤ ‖(1 : ℂ)‖ + ‖(1 : ℂ) - φhat ((α * β x) • ξ)‖ := norm_sub_le _ _
        _ = 1 + ‖(1 : ℂ) - φhat ((α * β x) • ξ)‖ := by rw [norm_one]
    have hlip := hφ_lip ((α * β x) • ξ)
    rw [norm_smul, Real.norm_of_nonneg hαβ_pos.le,
      Real.mul_rpow hαβ_pos.le (norm_nonneg ξ)] at hlip
    have hαβd : (α * β x) ^ d ≤ Cβ ^ d := Real.rpow_le_rpow hαβ_pos.le hαβ_le hd.le
    have hξd : ‖ξ‖ ^ d ≤ (bracket ξ) ^ d :=
      Real.rpow_le_rpow (norm_nonneg ξ) (norm_le_bracket ξ) hd.le
    have h1br : (1 : ℝ) ≤ (bracket ξ) ^ d := Real.one_le_rpow (one_le_bracket ξ) hd.le
    have hmul_lip : c * ((α * β x) ^ d * ‖ξ‖ ^ d) ≤ c * Cβ ^ d * (bracket ξ) ^ d := by
      calc
        c * ((α * β x) ^ d * ‖ξ‖ ^ d) = (c * (α * β x) ^ d) * ‖ξ‖ ^ d := by ring
        _ ≤ (c * Cβ ^ d) * (bracket ξ) ^ d :=
              mul_le_mul (mul_le_mul_of_nonneg_left hαβd hc.le) hξd
                (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
        _ = c * Cβ ^ d * (bracket ξ) ^ d := by ring
    nlinarith [htri, hlip, hmul_lip, h1br]
  rw [reconstructIntegrand_def, norm_mul, norm_mul, Circle.norm_coe _, one_mul]
  have hγ_pos : 0 < ‖γhat ξ‖ :=
    lt_of_lt_of_le (mul_pos (inv_pos.mpr ha_pos) (Real.rpow_pos_of_pos (bracket_pos ξ) _)) hγ_low
  have hsym_le : ‖deconvSymbol γhat φhat α β x ξ‖ ≤
      ((1 + c * Cβ ^ d) * (bracket ξ) ^ d) * (a * (bracket ξ) ^ b) := by
    have hdiv := norm_deconvSymbol_le_div_norm γhat φhat α β x ξ (norm_pos_iff.mp hγ_pos)
    have hinv : 1 / ‖γhat ξ‖ ≤ a * (bracket ξ) ^ b := by
      have hlow_pos : 0 < a⁻¹ * (bracket ξ) ^ (-b) :=
        mul_pos (inv_pos.mpr ha_pos) (Real.rpow_pos_of_pos (bracket_pos ξ) _)
      have hi := one_div_le_one_div_of_le hlow_pos hγ_low
      refine hi.trans (le_of_eq ?_)
      rw [Real.rpow_neg (bracket_nonneg ξ)]
      field_simp
    have hbr_pos : 0 < bracket ξ := bracket_pos ξ
    calc
      ‖deconvSymbol γhat φhat α β x ξ‖
          ≤ ‖φhat ((α * β x) • ξ)‖ * (1 / ‖γhat ξ‖) := by rwa [div_eq_mul_one_div] at hdiv
      _ ≤ ((1 + c * Cβ ^ d) * (bracket ξ) ^ d) * (a * (bracket ξ) ^ b) :=
            mul_le_mul hφ_norm hinv (by positivity) (by positivity)
  have hbr_pos : 0 < bracket ξ := bracket_pos ξ
  calc
    ‖deconvSymbol γhat φhat α β x ξ‖ * ‖𝓕 δ ξ‖
        ≤ (((1 + c * Cβ ^ d) * (bracket ξ) ^ d) * (a * (bracket ξ) ^ b)) *
            (E * (bracket ξ) ^ σ) :=
          mul_le_mul hsym_le hδ_fourier (norm_nonneg _) (by positivity)
    _ = (a * (1 + c * Cβ ^ d) * E) *
          ((bracket ξ) ^ b * (bracket ξ) ^ d * (bracket ξ) ^ σ) := by ring
    _ = (a * (1 + c * Cβ ^ d) * E) * (bracket ξ) ^ (b + d + σ) := by
          rw [← Real.rpow_add hbr_pos, ← Real.rpow_add hbr_pos]

/-- Sharp noisy pointwise error decomposition without boundedness of `φhat`: for additive data noise
`g_δ = g + δ` with `‖𝓕 δ ξ‖ ≤ E ⟨ξ⟩^σ` (`σ < -n - b - d`, `E ≥ 0`), `‖1 - φhat ζ‖ ≤ c ‖ζ‖^d`
directly yields `‖φhat ((α β x) • ξ)‖ ≤ (1 + c C_β^d) ⟨ξ⟩^d`, so for `n ≥ 1`, `α ∈ (0, 1]`, and
`x ∈ ℝⁿ`: `‖f x - R_{α,β}(g + δ) x‖ ≤ (α β x)^d * C_bias +`
`a (1 + c C_β^d) E * 2 π^(n/2) / (Γ(n/2) |b + d + σ + n|)`. -/
theorem norm_sub_reconstructOp_noisy_le (hn : 0 < n) {γhat φhat f g δ : Euc n → ℂ}
    {β : Euc n → ℝ} {a b c d α Cβ E σ : ℝ} {x : Euc n}
    (ha : 1 ≤ a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hβx_pos : 0 < β x) (hβx_le : β x ≤ Cβ)
    (hE : 0 ≤ E) (hσ : σ < -(n : ℝ) - b - d)
    (hγ_meas : AEStronglyMeasurable γhat volume)
    (hγ_low : ∀ ξ : Euc n, a⁻¹ * (bracket ξ) ^ (-b) ≤ ‖γhat ξ‖)
    (hφ_meas : Measurable φhat)
    (hφ_lip : ∀ ζ : Euc n, ‖(1 : ℂ) - φhat ζ‖ ≤ c * ‖ζ‖ ^ d)
    (hf₁ : Integrable f) (hfs : MemFourierWeightSpace (2 * (b + d)) f)
    (hf_cont : ContinuousAt f x) (hg₁ : Integrable g) (hδ₁ : Integrable δ)
    (hg_fourier : ∀ᵐ ξ, 𝓕 g ξ = γhat ξ * 𝓕 f ξ)
    (hδ_fourier : ∀ ξ : Euc n, ‖𝓕 δ ξ‖ ≤ E * (bracket ξ) ^ σ) :
    ‖f x - reconstructOp γhat φhat α β (g + δ) x‖ ≤
      (α * β x) ^ d * (c * (1 + a ^ 2 * c * Cβ ^ d) *
        ∫ ξ : Euc n, (bracket ξ) ^ (2 * (b + d)) * ‖𝓕 f ξ‖) +
      a * (1 + c * Cβ ^ d) * E *
        (2 * Real.pi ^ ((n : ℝ) / 2) /
          (Real.Gamma ((n : ℝ) / 2) * |b + d + σ + (n : ℝ)|)) := by
  have hCβ_nn : 0 ≤ Cβ := le_trans hβx_pos.le hβx_le
  have hf0 : MemFourierWeightSpace 0 f :=
    memFourierWeightSpace_zero_of_integrable (by linarith) hf₁ hfs
  have hrec_g : Integrable (reconstructIntegrand γhat φhat α β g x) :=
    integrable_reconstructIntegrand_of_lip hb hc hd hα_pos hα_le hβx_pos hβx_le
      hγ_meas hφ_meas hφ_lip hf₁ hf0 hfs hg_fourier
  have hσ_int : b + d + σ < -(n : ℝ) := by linarith
  have hnoise_dom : Integrable (fun ξ : Euc n ↦
      (a * (1 + c * Cβ ^ d) * E) * (bracket ξ) ^ (b + d + σ)) :=
    (integrable_bracket_rpow hn hσ_int).const_mul _
  have hrec_δ : Integrable (reconstructIntegrand γhat φhat α β δ x) :=
    hnoise_dom.mono'
      (aestronglyMeasurable_reconstructIntegrand_of_integrable α x hγ_meas hφ_meas hδ₁)
      (.of_forall fun ξ ↦
        norm_reconstructIntegrand_noise_lip_le ha hc hd hα_pos hα_le hβx_pos hβx_le
          (hγ_low ξ) hφ_lip (hδ_fourier ξ))
  have hadd : reconstructOp γhat φhat α β (g + δ) x =
      reconstructOp γhat φhat α β g x + reconstructOp γhat φhat α β δ x := by
    simp only [reconstructOp_def, ← integral_add hrec_g hrec_δ]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only [reconstructIntegrand_def, hg₁.fourier_add hδ₁, Pi.add_apply]
    ring
  rw [hadd]
  have htri : ‖f x - (reconstructOp γhat φhat α β g x + reconstructOp γhat φhat α β δ x)‖ ≤
      ‖f x - reconstructOp γhat φhat α β g x‖ + ‖reconstructOp γhat φhat α β δ x‖ := by
    have heq : f x - (reconstructOp γhat φhat α β g x + reconstructOp γhat φhat α β δ x) =
        (f x - reconstructOp γhat φhat α β g x) - reconstructOp γhat φhat α β δ x := by ring
    rw [heq]
    exact norm_sub_le _ _
  have hbias := norm_sub_reconstructOp_noiseless_le ha hb hc hd hα_pos hα_le hβx_pos hβx_le
    hγ_meas hγ_low hφ_meas hφ_lip hf₁ hfs hf_cont hg_fourier
  have hnoise : ‖reconstructOp γhat φhat α β δ x‖ ≤
      a * (1 + c * Cβ ^ d) * E *
        (2 * Real.pi ^ ((n : ℝ) / 2) /
          (Real.Gamma ((n : ℝ) / 2) * |b + d + σ + (n : ℝ)|)) := by
    have h1 : ‖reconstructOp γhat φhat α β δ x‖ ≤
        ∫ ξ : Euc n, (a * (1 + c * Cβ ^ d) * E) * (bracket ξ) ^ (b + d + σ) := by
      rw [reconstructOp_def]
      exact norm_integral_le_of_norm_le hnoise_dom (.of_forall fun ξ ↦
        norm_reconstructIntegrand_noise_lip_le ha hc hd hα_pos hα_le hβx_pos hβx_le
          (hγ_low ξ) hφ_lip (hδ_fourier ξ))
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (integral_bracket_rpow_le hn hσ_int)
      (mul_nonneg (mul_nonneg (le_trans zero_le_one ha) (by positivity)) hE))
  exact htri.trans (add_le_add hbias hnoise)

private lemma nonneg_of_le_mul_rpow_pos {E E₀ α d : ℝ} (hE : 0 ≤ E) (hα : 0 < α)
    (h : E ≤ E₀ * α ^ d) : 0 ≤ E₀ := by
  by_contra hneg
  push Not at hneg
  have h1 : E₀ * α ^ d < 0 := mul_neg_of_neg_of_pos hneg (Real.rpow_pos_of_pos hα d)
  linarith

private lemma rpow_le_mul_rpow_neg {α βx cβ d : ℝ} (hd : 0 < d) (hα : 0 < α)
    (hcβ : 0 < cβ) (hge : cβ ≤ βx) :
    α ^ d ≤ (α * βx) ^ d * cβ ^ (-d) := by
  have h1 : α * cβ ≤ α * βx := mul_le_mul_of_nonneg_left hge hα.le
  have h2 : (α * cβ) ^ d ≤ (α * βx) ^ d :=
    Real.rpow_le_rpow (mul_nonneg hα.le hcβ.le) h1 hd.le
  rw [Real.mul_rpow hα.le hcβ.le] at h2
  calc
    α ^ d = (α ^ d * cβ ^ d) * cβ ^ (-d) := by
          rw [mul_assoc, ← Real.rpow_add hcβ, add_neg_cancel, Real.rpow_zero, mul_one]
    _ ≤ (α * βx) ^ d * cβ ^ (-d) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hcβ.le _)

/-- Bounded-mollifier uniform `O((α β(x))^d)` pointwise convergence rate under scaled noise
(`E ≤ E₀ * α^d`, `σ < -n - b`, `‖φhat ζ‖ ≤ M_φ`). -/
theorem norm_sub_reconstructOp_noisy_scaled_le_of_bdd (hn : 0 < n) {γhat φhat f g δ : Euc n → ℂ}
    {β : Euc n → ℝ} {a b c d α cβ Cβ Mφ E E₀ σ : ℝ} {x : Euc n}
    (ha : 1 ≤ a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hcβ_pos : 0 < cβ)
    (hβx_ge : cβ ≤ β x) (hβx_le : β x ≤ Cβ)
    (hMφ : 0 ≤ Mφ) (hE : 0 ≤ E) (hE_scale : E ≤ E₀ * α ^ d) (hσ : σ < -(n : ℝ) - b)
    (hγ_meas : AEStronglyMeasurable γhat volume)
    (hγ_low : ∀ ξ : Euc n, a⁻¹ * (bracket ξ) ^ (-b) ≤ ‖γhat ξ‖)
    (hφ_meas : Measurable φhat)
    (hφ_lip : ∀ ζ : Euc n, ‖(1 : ℂ) - φhat ζ‖ ≤ c * ‖ζ‖ ^ d)
    (hφ_bdd : ∀ ζ : Euc n, ‖φhat ζ‖ ≤ Mφ)
    (hf₁ : Integrable f) (hfs : MemFourierWeightSpace (2 * (b + d)) f)
    (hf_cont : ContinuousAt f x) (hg₁ : Integrable g) (hδ₁ : Integrable δ)
    (hg_fourier : ∀ᵐ ξ, 𝓕 g ξ = γhat ξ * 𝓕 f ξ)
    (hδ_fourier : ∀ ξ : Euc n, ‖𝓕 δ ξ‖ ≤ E * (bracket ξ) ^ σ) :
    ‖f x - reconstructOp γhat φhat α β (g + δ) x‖ ≤
      (α * β x) ^ d *
        (c * (1 + a ^ 2 * c * Cβ ^ d) *
            (∫ ξ : Euc n, (bracket ξ) ^ (2 * (b + d)) * ‖𝓕 f ξ‖) +
          a * Mφ * E₀ * cβ ^ (-d) *
            (2 * Real.pi ^ ((n : ℝ) / 2) / (Real.Gamma ((n : ℝ) / 2) * |b + σ + (n : ℝ)|))) := by
  have hβx_pos : 0 < β x := lt_of_lt_of_le hcβ_pos hβx_ge
  have hbase := norm_sub_reconstructOp_noisy_le_of_bdd hn ha hb hc hd hα_pos hα_le hβx_pos hβx_le
    hMφ hE hσ hγ_meas hγ_low hφ_meas hφ_lip hφ_bdd hf₁ hfs hf_cont hg₁ hδ₁ hg_fourier hδ_fourier
  have hαd_le := rpow_le_mul_rpow_neg hd hα_pos hcβ_pos hβx_ge
  have hE₀_nonneg := nonneg_of_le_mul_rpow_pos hE hα_pos hE_scale
  have hvol_nonneg : 0 ≤ 2 * Real.pi ^ ((n : ℝ) / 2) /
      (Real.Gamma ((n : ℝ) / 2) * |b + σ + (n : ℝ)|) := by
    have hn2 : 0 < (n : ℝ) / 2 := by positivity
    exact div_nonneg (by positivity)
      (mul_nonneg (Real.Gamma_pos_of_pos hn2).le (abs_nonneg _))
  have hnoise_le :
      a * Mφ * E *
          (2 * Real.pi ^ ((n : ℝ) / 2) / (Real.Gamma ((n : ℝ) / 2) * |b + σ + (n : ℝ)|)) ≤
        (α * β x) ^ d *
          (a * Mφ * E₀ * cβ ^ (-d) *
            (2 * Real.pi ^ ((n : ℝ) / 2) / (Real.Gamma ((n : ℝ) / 2) * |b + σ + (n : ℝ)|))) := by
    have hE_le : E ≤ (α * β x) ^ d * (E₀ * cβ ^ (-d)) :=
      hE_scale.trans (by
        calc
          E₀ * α ^ d ≤ E₀ * ((α * β x) ^ d * cβ ^ (-d)) :=
                mul_le_mul_of_nonneg_left hαd_le hE₀_nonneg
          _ = (α * β x) ^ d * (E₀ * cβ ^ (-d)) := by ring)
    have ha_nonneg : 0 ≤ a := by linarith
    calc
      a * Mφ * E *
            (2 * Real.pi ^ ((n : ℝ) / 2) / (Real.Gamma ((n : ℝ) / 2) * |b + σ + (n : ℝ)|))
          ≤ a * Mφ * ((α * β x) ^ d * (E₀ * cβ ^ (-d))) *
              (2 * Real.pi ^ ((n : ℝ) / 2) / (Real.Gamma ((n : ℝ) / 2) * |b + σ + (n : ℝ)|)) := by
            gcongr
      _ = (α * β x) ^ d *
            (a * Mφ * E₀ * cβ ^ (-d) *
              (2 * Real.pi ^ ((n : ℝ) / 2) / (Real.Gamma ((n : ℝ) / 2) * |b + σ + (n : ℝ)|))) := by
            ring
  calc
    ‖f x - reconstructOp γhat φhat α β (g + δ) x‖
        ≤ (α * β x) ^ d * (c * (1 + a ^ 2 * c * Cβ ^ d) *
            ∫ ξ : Euc n, (bracket ξ) ^ (2 * (b + d)) * ‖𝓕 f ξ‖) +
          a * Mφ * E *
            (2 * Real.pi ^ ((n : ℝ) / 2) / (Real.Gamma ((n : ℝ) / 2) * |b + σ + (n : ℝ)|)) := hbase
    _ ≤ (α * β x) ^ d * (c * (1 + a ^ 2 * c * Cβ ^ d) *
            ∫ ξ : Euc n, (bracket ξ) ^ (2 * (b + d)) * ‖𝓕 f ξ‖) +
          (α * β x) ^ d *
            (a * Mφ * E₀ * cβ ^ (-d) *
              (2 * Real.pi ^ ((n : ℝ) / 2) / (Real.Gamma ((n : ℝ) / 2) * |b + σ + (n : ℝ)|))) :=
          add_le_add le_rfl hnoise_le
    _ = _ := by ring

/-- Uniform `O((α β(x))^d)` pointwise convergence rate under scaled noise without boundedness of
`φhat`: when `c_β ≤ β x ≤ C_β` (`0 < c_β`), `σ < -n - b - d`, and `E ≤ E₀ * α^d`, the total error
satisfies `‖f x - R_{α,β} (g + δ) x‖ ≤ K * (α β x)^d` for all `α ∈ (0, 1]` and `x ∈ ℝⁿ`. -/
theorem norm_sub_reconstructOp_noisy_scaled_le (hn : 0 < n) {γhat φhat f g δ : Euc n → ℂ}
    {β : Euc n → ℝ} {a b c d α cβ Cβ E E₀ σ : ℝ} {x : Euc n}
    (ha : 1 ≤ a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hcβ_pos : 0 < cβ)
    (hβx_ge : cβ ≤ β x) (hβx_le : β x ≤ Cβ)
    (hE : 0 ≤ E) (hE_scale : E ≤ E₀ * α ^ d) (hσ : σ < -(n : ℝ) - b - d)
    (hγ_meas : AEStronglyMeasurable γhat volume)
    (hγ_low : ∀ ξ : Euc n, a⁻¹ * (bracket ξ) ^ (-b) ≤ ‖γhat ξ‖)
    (hφ_meas : Measurable φhat)
    (hφ_lip : ∀ ζ : Euc n, ‖(1 : ℂ) - φhat ζ‖ ≤ c * ‖ζ‖ ^ d)
    (hf₁ : Integrable f) (hfs : MemFourierWeightSpace (2 * (b + d)) f)
    (hf_cont : ContinuousAt f x) (hg₁ : Integrable g) (hδ₁ : Integrable δ)
    (hg_fourier : ∀ᵐ ξ, 𝓕 g ξ = γhat ξ * 𝓕 f ξ)
    (hδ_fourier : ∀ ξ : Euc n, ‖𝓕 δ ξ‖ ≤ E * (bracket ξ) ^ σ) :
    ‖f x - reconstructOp γhat φhat α β (g + δ) x‖ ≤
      (α * β x) ^ d *
        (c * (1 + a ^ 2 * c * Cβ ^ d) *
            (∫ ξ : Euc n, (bracket ξ) ^ (2 * (b + d)) * ‖𝓕 f ξ‖) +
          a * (1 + c * Cβ ^ d) * E₀ * cβ ^ (-d) *
            (2 * Real.pi ^ ((n : ℝ) / 2) /
              (Real.Gamma ((n : ℝ) / 2) * |b + d + σ + (n : ℝ)|))) := by
  have hβx_pos : 0 < β x := lt_of_lt_of_le hcβ_pos hβx_ge
  have hCβ_nn : 0 ≤ Cβ := le_trans hβx_pos.le hβx_le
  have hbase := norm_sub_reconstructOp_noisy_le hn ha hb hc hd hα_pos hα_le hβx_pos hβx_le
    hE hσ hγ_meas hγ_low hφ_meas hφ_lip hf₁ hfs hf_cont hg₁ hδ₁ hg_fourier hδ_fourier
  have hαd_le := rpow_le_mul_rpow_neg hd hα_pos hcβ_pos hβx_ge
  have hE₀_nonneg := nonneg_of_le_mul_rpow_pos hE hα_pos hE_scale
  have hvol_nonneg : 0 ≤ 2 * Real.pi ^ ((n : ℝ) / 2) /
      (Real.Gamma ((n : ℝ) / 2) * |b + d + σ + (n : ℝ)|) := by
    have hn2 : 0 < (n : ℝ) / 2 := by positivity
    exact div_nonneg (by positivity)
      (mul_nonneg (Real.Gamma_pos_of_pos hn2).le (abs_nonneg _))
  have hnoise_le :
      a * (1 + c * Cβ ^ d) * E *
          (2 * Real.pi ^ ((n : ℝ) / 2) /
            (Real.Gamma ((n : ℝ) / 2) * |b + d + σ + (n : ℝ)|)) ≤
        (α * β x) ^ d *
          (a * (1 + c * Cβ ^ d) * E₀ * cβ ^ (-d) *
            (2 * Real.pi ^ ((n : ℝ) / 2) /
              (Real.Gamma ((n : ℝ) / 2) * |b + d + σ + (n : ℝ)|))) := by
    have hE_le : E ≤ (α * β x) ^ d * (E₀ * cβ ^ (-d)) :=
      hE_scale.trans (by
        calc
          E₀ * α ^ d ≤ E₀ * ((α * β x) ^ d * cβ ^ (-d)) :=
                mul_le_mul_of_nonneg_left hαd_le hE₀_nonneg
          _ = (α * β x) ^ d * (E₀ * cβ ^ (-d)) := by ring)
    have ha_nonneg : 0 ≤ a := by linarith
    calc
      a * (1 + c * Cβ ^ d) * E *
            (2 * Real.pi ^ ((n : ℝ) / 2) /
              (Real.Gamma ((n : ℝ) / 2) * |b + d + σ + (n : ℝ)|))
          ≤ a * (1 + c * Cβ ^ d) * ((α * β x) ^ d * (E₀ * cβ ^ (-d))) *
              (2 * Real.pi ^ ((n : ℝ) / 2) /
                (Real.Gamma ((n : ℝ) / 2) * |b + d + σ + (n : ℝ)|)) := by
            gcongr
      _ = (α * β x) ^ d *
            (a * (1 + c * Cβ ^ d) * E₀ * cβ ^ (-d) *
              (2 * Real.pi ^ ((n : ℝ) / 2) /
                (Real.Gamma ((n : ℝ) / 2) * |b + d + σ + (n : ℝ)|))) := by
            ring
  calc
    ‖f x - reconstructOp γhat φhat α β (g + δ) x‖
        ≤ (α * β x) ^ d * (c * (1 + a ^ 2 * c * Cβ ^ d) *
            ∫ ξ : Euc n, (bracket ξ) ^ (2 * (b + d)) * ‖𝓕 f ξ‖) +
          a * (1 + c * Cβ ^ d) * E *
            (2 * Real.pi ^ ((n : ℝ) / 2) /
              (Real.Gamma ((n : ℝ) / 2) * |b + d + σ + (n : ℝ)|)) := hbase
    _ ≤ (α * β x) ^ d * (c * (1 + a ^ 2 * c * Cβ ^ d) *
            ∫ ξ : Euc n, (bracket ξ) ^ (2 * (b + d)) * ‖𝓕 f ξ‖) +
          (α * β x) ^ d *
            (a * (1 + c * Cβ ^ d) * E₀ * cβ ^ (-d) *
              (2 * Real.pi ^ ((n : ℝ) / 2) /
                (Real.Gamma ((n : ℝ) / 2) * |b + d + σ + (n : ℝ)|))) :=
          add_le_add le_rfl hnoise_le
    _ = _ := by ring

/-- Pointwise-to-`Lᵖ` convergence rate transfer (for any `p : ℝ≥0∞` and any measure `μ`):
if `‖f x - f_{α,β}(x)‖ ≤ K * (α β x)^d` for all `x` (with `K ≥ 0`), then
`eLpNorm (f - f_{α,β}) p μ ≤ ENNReal.ofReal K * eLpNorm (fun x ↦ (α * β x) ^ d) p μ`. -/
theorem eLpNorm_sub_le_of_pointwise_rate {α d K : ℝ} {β : Euc n → ℝ}
    {f fRec : Euc n → ℂ} (hK : 0 ≤ K) (p : ℝ≥0∞) (μ : Measure (Euc n))
    (hmeas : AEStronglyMeasurable (fun x ↦ f x - fRec x) μ)
    (hpt : ∀ x : Euc n, ‖f x - fRec x‖ ≤ K * (α * β x) ^ d) :
    eLpNorm (fun x ↦ f x - fRec x) p μ ≤
      ENNReal.ofReal K * eLpNorm (fun x ↦ (α * β x) ^ d) p μ := by
  have h1 : eLpNorm (fun x ↦ f x - fRec x) p μ ≤
      eLpNorm (fun x ↦ K * (α * β x) ^ d) p μ :=
    eLpNorm_mono_real hmeas hpt
  have hsmul : eLpNorm (fun x ↦ K * (α * β x) ^ d) p μ =
      ENNReal.ofReal K * eLpNorm (fun x ↦ (α * β x) ^ d) p μ := by
    have heq : (fun x : Euc n ↦ K * (α * β x) ^ d) = K • (fun x : Euc n ↦ (α * β x) ^ d) := rfl
    rw [heq, eLpNorm_const_smul, Real.eNorm_eq_ofReal hK]
  exact h1.trans_eq hsmul

/-- Noiseless `Lᵖ` convergence rate combining `norm_sub_reconstructOp_noiseless_le` and
`eLpNorm_sub_le_of_pointwise_rate` for every `p : ℝ≥0∞` and measure `μ`. -/
theorem eLpNorm_sub_reconstructOp_noiseless_le {γhat φhat f g : Euc n → ℂ} {β : Euc n → ℝ}
    {a b c d α Cβ : ℝ}
    (ha : 1 ≤ a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hβ_meas : Measurable β) (hβ_pos : ∀ x, 0 < β x) (hβ_le : ∀ x, β x ≤ Cβ)
    (hγ_meas : Measurable γhat)
    (hγ_low : ∀ ξ : Euc n, a⁻¹ * (bracket ξ) ^ (-b) ≤ ‖γhat ξ‖)
    (hφ_meas : Measurable φhat)
    (hφ_lip : ∀ ζ : Euc n, ‖(1 : ℂ) - φhat ζ‖ ≤ c * ‖ζ‖ ^ d)
    (hf₁ : Integrable f) (hfs : MemFourierWeightSpace (2 * (b + d)) f)
    (hf_cont : Continuous f) (hg₁ : Integrable g)
    (hg_fourier : ∀ᵐ ξ, 𝓕 g ξ = γhat ξ * 𝓕 f ξ)
    (p : ℝ≥0∞) (μ : Measure (Euc n)) :
    eLpNorm (fun x ↦ f x - reconstructOp γhat φhat α β g x) p μ ≤
      ENNReal.ofReal (c * (1 + a ^ 2 * c * Cβ ^ d) *
          ∫ ξ : Euc n, (bracket ξ) ^ (2 * (b + d)) * ‖𝓕 f ξ‖) *
        eLpNorm (fun x ↦ (α * β x) ^ d) p μ := by
  have hCβ_nonneg : 0 ≤ Cβ := le_trans (hβ_pos 0).le (hβ_le 0)
  have hK_nonneg : 0 ≤ c * (1 + a ^ 2 * c * Cβ ^ d) *
      ∫ ξ : Euc n, (bracket ξ) ^ (2 * (b + d)) * ‖𝓕 f ξ‖ :=
    mul_nonneg (by positivity)
      (integral_nonneg fun ξ ↦ mul_nonneg (Real.rpow_nonneg (bracket_nonneg ξ) _) (norm_nonneg _))
  have hmeas : AEStronglyMeasurable (fun x ↦ f x - reconstructOp γhat φhat α β g x) μ :=
    (hf_cont.stronglyMeasurable.sub
      (stronglyMeasurable_reconstructOp hγ_meas hφ_meas hβ_meas hg₁)).aestronglyMeasurable
  refine eLpNorm_sub_le_of_pointwise_rate hK_nonneg p μ hmeas fun x ↦ ?_
  have h := norm_sub_reconstructOp_noiseless_le ha hb hc hd hα_pos hα_le (hβ_pos x) (hβ_le x)
    hγ_meas.aestronglyMeasurable hγ_low hφ_meas hφ_lip hf₁ hfs hf_cont.continuousAt hg_fourier
  linarith

/-- Bounded-mollifier `Lᵖ` convergence rate under scaled noise (`E ≤ E₀ * α^d`, `σ < -n - b`,
`‖φhat ζ‖ ≤ M_φ`) for every `p : ℝ≥0∞` and measure `μ`. -/
theorem eLpNorm_sub_reconstructOp_noisy_scaled_le_of_bdd (hn : 0 < n)
    {γhat φhat f g δ : Euc n → ℂ} {β : Euc n → ℝ} {a b c d α cβ Cβ Mφ E E₀ σ : ℝ}
    (ha : 1 ≤ a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hcβ_pos : 0 < cβ)
    (hβ_meas : Measurable β) (hβ_ge : ∀ x, cβ ≤ β x) (hβ_le : ∀ x, β x ≤ Cβ)
    (hMφ : 0 ≤ Mφ) (hE : 0 ≤ E) (hE_scale : E ≤ E₀ * α ^ d) (hσ : σ < -(n : ℝ) - b)
    (hγ_meas : Measurable γhat)
    (hγ_low : ∀ ξ : Euc n, a⁻¹ * (bracket ξ) ^ (-b) ≤ ‖γhat ξ‖)
    (hφ_meas : Measurable φhat)
    (hφ_lip : ∀ ζ : Euc n, ‖(1 : ℂ) - φhat ζ‖ ≤ c * ‖ζ‖ ^ d)
    (hφ_bdd : ∀ ζ : Euc n, ‖φhat ζ‖ ≤ Mφ)
    (hf₁ : Integrable f) (hfs : MemFourierWeightSpace (2 * (b + d)) f)
    (hf_cont : Continuous f) (hg₁ : Integrable g) (hδ₁ : Integrable δ)
    (hg_fourier : ∀ᵐ ξ, 𝓕 g ξ = γhat ξ * 𝓕 f ξ)
    (hδ_fourier : ∀ ξ : Euc n, ‖𝓕 δ ξ‖ ≤ E * (bracket ξ) ^ σ)
    (p : ℝ≥0∞) (μ : Measure (Euc n)) :
    eLpNorm (fun x ↦ f x - reconstructOp γhat φhat α β (g + δ) x) p μ ≤
      ENNReal.ofReal
          (c * (1 + a ^ 2 * c * Cβ ^ d) *
              (∫ ξ : Euc n, (bracket ξ) ^ (2 * (b + d)) * ‖𝓕 f ξ‖) +
            a * Mφ * E₀ * cβ ^ (-d) *
              (2 * Real.pi ^ ((n : ℝ) / 2) / (Real.Gamma ((n : ℝ) / 2) * |b + σ + (n : ℝ)|))) *
        eLpNorm (fun x ↦ (α * β x) ^ d) p μ := by
  have hCβ_nonneg : 0 ≤ Cβ := le_trans (lt_of_lt_of_le hcβ_pos (hβ_ge 0)).le (hβ_le 0)
  have hE₀_nonneg := nonneg_of_le_mul_rpow_pos hE hα_pos hE_scale
  have hvol_nonneg : 0 ≤ 2 * Real.pi ^ ((n : ℝ) / 2) /
      (Real.Gamma ((n : ℝ) / 2) * |b + σ + (n : ℝ)|) := by
    have hn2 : 0 < (n : ℝ) / 2 := by positivity
    exact div_nonneg (by positivity)
      (mul_nonneg (Real.Gamma_pos_of_pos hn2).le (abs_nonneg _))
  have hK_nonneg : 0 ≤ c * (1 + a ^ 2 * c * Cβ ^ d) *
      (∫ ξ : Euc n, (bracket ξ) ^ (2 * (b + d)) * ‖𝓕 f ξ‖) +
      a * Mφ * E₀ * cβ ^ (-d) *
        (2 * Real.pi ^ ((n : ℝ) / 2) / (Real.Gamma ((n : ℝ) / 2) * |b + σ + (n : ℝ)|)) := by
    have h1 : 0 ≤ c * (1 + a ^ 2 * c * Cβ ^ d) *
        ∫ ξ : Euc n, (bracket ξ) ^ (2 * (b + d)) * ‖𝓕 f ξ‖ :=
      mul_nonneg (by positivity)
        (integral_nonneg fun ξ ↦ mul_nonneg (Real.rpow_nonneg (bracket_nonneg ξ) _) (norm_nonneg _))
    have h2 : 0 ≤ a * Mφ * E₀ * cβ ^ (-d) *
        (2 * Real.pi ^ ((n : ℝ) / 2) / (Real.Gamma ((n : ℝ) / 2) * |b + σ + (n : ℝ)|)) := by
      have ha_nonneg : 0 ≤ a := by linarith
      positivity
    linarith
  have hmeas : AEStronglyMeasurable (fun x ↦ f x - reconstructOp γhat φhat α β (g + δ) x) μ :=
    (hf_cont.stronglyMeasurable.sub
      (stronglyMeasurable_reconstructOp hγ_meas hφ_meas hβ_meas (hg₁.add hδ₁))).aestronglyMeasurable
  refine eLpNorm_sub_le_of_pointwise_rate hK_nonneg p μ hmeas fun x ↦ ?_
  have h := norm_sub_reconstructOp_noisy_scaled_le_of_bdd hn ha hb hc hd hα_pos hα_le hcβ_pos
    (hβ_ge x) (hβ_le x) hMφ hE hE_scale hσ hγ_meas.aestronglyMeasurable hγ_low hφ_meas hφ_lip
    hφ_bdd hf₁ hfs hf_cont.continuousAt hg₁ hδ₁ hg_fourier hδ_fourier
  linarith

/-- `Lᵖ` convergence rate under scaled noise (`E ≤ E₀ * α^d`, `σ < -n - b - d`) without boundedness
of `φhat`: the error `f - R_{α,β}(g + δ)` satisfies
`‖f - R_{α,β}(g + δ)‖_{Lᵖ(μ)} ≤ K * ‖(α β)^d‖_{Lᵖ(μ)}` for every `p : ℝ≥0∞` and measure `μ`. -/
theorem eLpNorm_sub_reconstructOp_noisy_scaled_le (hn : 0 < n) {γhat φhat f g δ : Euc n → ℂ}
    {β : Euc n → ℝ} {a b c d α cβ Cβ E E₀ σ : ℝ}
    (ha : 1 ≤ a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hcβ_pos : 0 < cβ)
    (hβ_meas : Measurable β) (hβ_ge : ∀ x, cβ ≤ β x) (hβ_le : ∀ x, β x ≤ Cβ)
    (hE : 0 ≤ E) (hE_scale : E ≤ E₀ * α ^ d) (hσ : σ < -(n : ℝ) - b - d)
    (hγ_meas : Measurable γhat)
    (hγ_low : ∀ ξ : Euc n, a⁻¹ * (bracket ξ) ^ (-b) ≤ ‖γhat ξ‖)
    (hφ_meas : Measurable φhat)
    (hφ_lip : ∀ ζ : Euc n, ‖(1 : ℂ) - φhat ζ‖ ≤ c * ‖ζ‖ ^ d)
    (hf₁ : Integrable f) (hfs : MemFourierWeightSpace (2 * (b + d)) f)
    (hf_cont : Continuous f) (hg₁ : Integrable g) (hδ₁ : Integrable δ)
    (hg_fourier : ∀ᵐ ξ, 𝓕 g ξ = γhat ξ * 𝓕 f ξ)
    (hδ_fourier : ∀ ξ : Euc n, ‖𝓕 δ ξ‖ ≤ E * (bracket ξ) ^ σ)
    (p : ℝ≥0∞) (μ : Measure (Euc n)) :
    eLpNorm (fun x ↦ f x - reconstructOp γhat φhat α β (g + δ) x) p μ ≤
      ENNReal.ofReal
          (c * (1 + a ^ 2 * c * Cβ ^ d) *
              (∫ ξ : Euc n, (bracket ξ) ^ (2 * (b + d)) * ‖𝓕 f ξ‖) +
            a * (1 + c * Cβ ^ d) * E₀ * cβ ^ (-d) *
              (2 * Real.pi ^ ((n : ℝ) / 2) /
                (Real.Gamma ((n : ℝ) / 2) * |b + d + σ + (n : ℝ)|))) *
        eLpNorm (fun x ↦ (α * β x) ^ d) p μ := by
  have hCβ_nonneg : 0 ≤ Cβ := le_trans (lt_of_lt_of_le hcβ_pos (hβ_ge 0)).le (hβ_le 0)
  have hE₀_nonneg := nonneg_of_le_mul_rpow_pos hE hα_pos hE_scale
  have hvol_nonneg : 0 ≤ 2 * Real.pi ^ ((n : ℝ) / 2) /
      (Real.Gamma ((n : ℝ) / 2) * |b + d + σ + (n : ℝ)|) := by
    have hn2 : 0 < (n : ℝ) / 2 := by positivity
    exact div_nonneg (by positivity)
      (mul_nonneg (Real.Gamma_pos_of_pos hn2).le (abs_nonneg _))
  have hK_nonneg : 0 ≤ c * (1 + a ^ 2 * c * Cβ ^ d) *
      (∫ ξ : Euc n, (bracket ξ) ^ (2 * (b + d)) * ‖𝓕 f ξ‖) +
      a * (1 + c * Cβ ^ d) * E₀ * cβ ^ (-d) *
        (2 * Real.pi ^ ((n : ℝ) / 2) /
          (Real.Gamma ((n : ℝ) / 2) * |b + d + σ + (n : ℝ)|)) := by
    have h1 : 0 ≤ c * (1 + a ^ 2 * c * Cβ ^ d) *
        ∫ ξ : Euc n, (bracket ξ) ^ (2 * (b + d)) * ‖𝓕 f ξ‖ :=
      mul_nonneg (by positivity)
        (integral_nonneg fun ξ ↦ mul_nonneg (Real.rpow_nonneg (bracket_nonneg ξ) _) (norm_nonneg _))
    have h2 : 0 ≤ a * (1 + c * Cβ ^ d) * E₀ * cβ ^ (-d) *
        (2 * Real.pi ^ ((n : ℝ) / 2) /
          (Real.Gamma ((n : ℝ) / 2) * |b + d + σ + (n : ℝ)|)) := by
      have ha_nonneg : 0 ≤ a := by linarith
      positivity
    linarith
  have hmeas : AEStronglyMeasurable (fun x ↦ f x - reconstructOp γhat φhat α β (g + δ) x) μ :=
    (hf_cont.stronglyMeasurable.sub
      (stronglyMeasurable_reconstructOp hγ_meas hφ_meas hβ_meas (hg₁.add hδ₁))).aestronglyMeasurable
  refine eLpNorm_sub_le_of_pointwise_rate hK_nonneg p μ hmeas fun x ↦ ?_
  have h := norm_sub_reconstructOp_noisy_scaled_le hn ha hb hc hd hα_pos hα_le hcβ_pos
    (hβ_ge x) (hβ_le x) hE hE_scale hσ hγ_meas.aestronglyMeasurable hγ_low hφ_meas hφ_lip
    hf₁ hfs hf_cont.continuousAt hg₁ hδ₁ hg_fourier hδ_fourier
  linarith

end ConvergenceRates

end Papers.arxiv_2512_23342
