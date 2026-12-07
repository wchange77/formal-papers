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

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Pointwise Well-Definedness of Variable-Resolution Deconvolution (`Theorem 1`)

Formalization of the filter denominator lower bounds and Theorem 1 (`\label{thm:well-definedness}`)
of Karamehmedović, Maréchal, Carøe, and Baalbaki (*Multi-resolution deconvolution*,
`arXiv:2512.23342`):

* **Filter denominator bounds**: under Assumption 1 (`𝓕 φ ξ = 1 ↔ ξ = 0`, `γ̂(0) ≠ 0`, and
  continuity of `γ̂` and `φ̂`, with `φ̂(ξ) → 0` as `‖ξ‖ → ∞`), the denominator
  `|γ̂(ξ)|² + |1 - φ̂(α β(x) ξ)|²` is uniformly bounded away from zero for all `ξ ∈ ℝⁿ`, and
  consequently `|γ̂(ξ)|^j / (|γ̂(ξ)|² + |1 - φ̂(α β(x) ξ)|²) ≤ C_j` for `j = 1, 2`.
* **Theorem 1 (`\label{thm:well-definedness}`)**: pointwise integrability and explicit
  Cauchy–Schwarz norm bounds for `R_{α,β} g (x)` in both regimes:
  1. `γ ∈ L²(ℝⁿ)` and `φ ∈ L¹(ℝⁿ)` (admissible), and
  2. `γ̂` a.e. strongly measurable and `φ ∈ L²(ℝⁿ)`.

## Main declarations

* `Papers.«arxiv-2512.23342».exists_filterDenom_pos_lower_bound`,
  `Papers.«arxiv-2512.23342».exists_filterDenom_pos_lower_bound_of_integrable`: uniform positive
  lower bound on `|γ̂(ξ)|² + |1 - φ̂(t • ξ)|²`.
* `Papers.«arxiv-2512.23342».norm_div_filterDenom_le`,
  `Papers.«arxiv-2512.23342».norm_sq_div_filterDenom_le_one`: the `j = 1` and `j = 2` filter ratio
  bounds.
* `Papers.«arxiv-2512.23342».integrable_reconstructIntegrand_case1`,
  `Papers.«arxiv-2512.23342».integrable_reconstructIntegrand_case1_of_memLp`,
  `Papers.«arxiv-2512.23342».exists_norm_reconstructOp_le_case1`,
  `Papers.«arxiv-2512.23342».exists_norm_reconstructOp_le_case1_of_integrable`: Case (1) (`γ ∈ L²`,
  `φ ∈ L¹`).
* `Papers.«arxiv-2512.23342».integrable_reconstructIntegrand_case2`,
  `Papers.«arxiv-2512.23342».integrable_reconstructIntegrand_case2_of_memLp`,
  `Papers.«arxiv-2512.23342».norm_reconstructOp_le_case2`,
  `Papers.«arxiv-2512.23342».norm_reconstructOp_le_case2_of_memLp`: Case (2) (`γ̂` measurable,
  `φ ∈ L²`).

## Source correspondence

* `main.tex`:
  - Section 2 (`\label{section:theo}`), denominator remark:
    `Papers.«arxiv-2512.23342».exists_filterDenom_pos_lower_bound`,
    `Papers.«arxiv-2512.23342».exists_filterDenom_pos_lower_bound_of_integrable`.
  - Theorem 1 (`\label{thm:well-definedness}`):
    `Papers.«arxiv-2512.23342».norm_sq_div_filterDenom_le_one`,
    `Papers.«arxiv-2512.23342».norm_div_filterDenom_le`,
    `Papers.«arxiv-2512.23342».integrable_reconstructIntegrand_case1`,
    `Papers.«arxiv-2512.23342».integrable_reconstructIntegrand_case1_of_memLp`,
    `Papers.«arxiv-2512.23342».exists_norm_reconstructOp_le_case1`,
    `Papers.«arxiv-2512.23342».exists_norm_reconstructOp_le_case1_of_integrable`,
    `Papers.«arxiv-2512.23342».integrable_reconstructIntegrand_case2`,
    `Papers.«arxiv-2512.23342».integrable_reconstructIntegrand_case2_of_memLp`,
    `Papers.«arxiv-2512.23342».norm_reconstructOp_le_case2`,
    `Papers.«arxiv-2512.23342».norm_reconstructOp_le_case2_of_memLp`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Module Real Set TopologicalSpace Topology
open scoped ComplexConjugate ENNReal FourierTransform RealInnerProductSpace

namespace Papers.arxiv_2512_23342

section DenominatorBounds

variable {n : ℕ}

/-- Uniform positive lower bound on the filter denominator
`|γ̂(ξ)|² + |1 - φ̂(t • ξ)|²` for `t > 0` when `γ̂` is continuous at `0` with `γ̂(0) ≠ 0`, and
`φ̂` is continuous on `ℝⁿ`, vanishes at infinity (`Tendsto φ̂ (cocompact ℝⁿ) (𝓝 0)`), and satisfies
`φ̂(ξ) = 1 ↔ ξ = 0`. -/
theorem exists_filterDenom_pos_lower_bound {γhat φhat : Euc n → ℂ}
    (hγ0 : γhat 0 ≠ 0) (hγ_cont : ContinuousAt γhat 0)
    (hφ_cont : Continuous φhat) (hφ_cocomp : Tendsto φhat (cocompact (Euc n)) (𝓝 0))
    (hφ_adm : ∀ ξ : Euc n, φhat ξ = 1 ↔ ξ = 0) {t : ℝ} (ht : 0 < t) :
    ∃ m > 0, ∀ ξ : Euc n, m ≤ filterDenom (γhat ξ) (φhat (t • ξ)) := by
  have hγpos : 0 < ‖γhat 0‖ := norm_pos_iff.mpr hγ0
  have hball_mem : ∀ᶠ ξ in 𝓝 (0 : Euc n), ‖γhat 0‖ / 2 < ‖γhat ξ‖ := by
    have hcont_norm : ContinuousAt (fun ξ ↦ ‖γhat ξ‖) 0 := hγ_cont.norm
    exact hcont_norm.eventually (Ioi_mem_nhds (half_lt_self hγpos))
  obtain ⟨r, hr_pos, hr_bound⟩ := Metric.eventually_nhds_iff.mp hball_mem
  have hφ_small : ∀ᶠ ζ in cocompact (Euc n), ‖φhat ζ‖ < 1 / 2 := by
    have hnorm : Tendsto (fun ζ : Euc n ↦ ‖φhat ζ‖) (cocompact (Euc n)) (𝓝 0) := by
      simpa only [norm_zero] using hφ_cocomp.norm
    exact hnorm.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨K, hK_comp, hK_out⟩ := Filter.mem_cocompact.mp hφ_small
  obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall (0 : Euc n)
  set R : ℝ := max r (R₀ / t) + 1
  set A : Set (Euc n) := closedBall (0 : Euc n) R \ ball (0 : Euc n) r
  have hA_comp : IsCompact A := (isCompact_closedBall 0 R).diff isOpen_ball
  have hφ_ann_cont : Continuous (fun ξ : Euc n ↦ ‖(1 : ℂ) - φhat (t • ξ)‖ ^ 2) := by
    have ht_cont : Continuous (fun ξ : Euc n ↦ t • ξ) := continuous_id.const_smul t
    exact ((continuous_const.sub (hφ_cont.comp ht_cont)).norm).pow 2
  have hA_pos : ∃ m_ann > 0, ∀ ξ ∈ A, m_ann ≤ ‖(1 : ℂ) - φhat (t • ξ)‖ ^ 2 := by
    by_cases hAne : A.Nonempty
    · obtain ⟨ξ₀, hξ₀A, hξ₀min⟩ := hA_comp.exists_isMinOn hAne hφ_ann_cont.continuousOn
      have hξ₀_ne : ξ₀ ≠ 0 := by
        intro h0
        apply hξ₀A.2
        rw [h0]
        exact mem_ball_self hr_pos
      have htξ₀_ne : t • ξ₀ ≠ 0 := smul_ne_zero ht.ne' hξ₀_ne
      have hne1 : (1 : ℂ) - φhat (t • ξ₀) ≠ 0 := by
        intro hsub
        have heq : φhat (t • ξ₀) = 1 := (sub_eq_zero.mp hsub).symm
        exact htξ₀_ne ((hφ_adm _).mp heq)
      exact ⟨‖(1 : ℂ) - φhat (t • ξ₀)‖ ^ 2, sq_pos_of_pos (norm_pos_iff.mpr hne1),
        fun ξ hξ ↦ hξ₀min hξ⟩
    · exact ⟨1, zero_lt_one, fun ξ hξ ↦ (hAne ⟨ξ, hξ⟩).elim⟩
  obtain ⟨m_ann, hm_ann_pos, hm_ann⟩ := hA_pos
  refine ⟨min ((‖γhat 0‖ / 2) ^ 2) (min m_ann (1 / 4 : ℝ)), by positivity, fun ξ ↦ ?_⟩
  by_cases h1 : ‖ξ‖ < r
  · have hdist : dist ξ 0 < r := by simpa [dist_zero_right] using h1
    have hγξ : ‖γhat 0‖ / 2 < ‖γhat ξ‖ := hr_bound hdist
    calc
      min ((‖γhat 0‖ / 2) ^ 2) (min m_ann (1 / 4 : ℝ))
          ≤ (‖γhat 0‖ / 2) ^ 2 := min_le_left _ _
      _ ≤ ‖γhat ξ‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg (γhat ξ)]) hγξ.le
      _ ≤ filterDenom (γhat ξ) (φhat (t • ξ)) := norm_sq_le_filterDenom _ _
  · push Not at h1
    by_cases h2 : ‖ξ‖ ≤ R
    · have hξA : ξ ∈ A := by
        refine ⟨mem_closedBall_zero_iff.mpr h2, ?_⟩
        rw [mem_ball_zero_iff]
        exact not_lt.mpr h1
      calc
        min ((‖γhat 0‖ / 2) ^ 2) (min m_ann (1 / 4 : ℝ))
            ≤ min m_ann (1 / 4 : ℝ) := min_le_right _ _
        _ ≤ m_ann := min_le_left _ _
        _ ≤ ‖(1 : ℂ) - φhat (t • ξ)‖ ^ 2 := hm_ann ξ hξA
        _ ≤ filterDenom (γhat ξ) (φhat (t • ξ)) := norm_one_sub_sq_le_filterDenom _ _
    · push Not at h2
      have htξ_notK : t • ξ ∉ K := by
        intro hmem
        have hle : ‖t • ξ‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hR₀ hmem)
        rw [norm_smul, Real.norm_of_nonneg ht.le] at hle
        have hξ_le : ‖ξ‖ ≤ R₀ / t := (le_div_iff₀' ht).mpr hle
        have hR_ge : R₀ / t < R := lt_of_le_of_lt (le_max_right _ _) (by linarith)
        linarith
      have hφ_lt : ‖φhat (t • ξ)‖ < 1 / 2 := hK_out htξ_notK
      have hsub_ge : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - φhat (t • ξ)‖ := by
        have hrev : ‖(1 : ℂ)‖ - ‖φhat (t • ξ)‖ ≤ ‖(1 : ℂ) - φhat (t • ξ)‖ :=
          norm_sub_norm_le _ _
        rw [norm_one] at hrev
        linarith
      calc
        min ((‖γhat 0‖ / 2) ^ 2) (min m_ann (1 / 4 : ℝ))
            ≤ min m_ann (1 / 4 : ℝ) := min_le_right _ _
        _ ≤ 1 / 4 := min_le_right _ _
        _ = (1 / 2 : ℝ) ^ 2 := by norm_num
        _ ≤ ‖(1 : ℂ) - φhat (t • ξ)‖ ^ 2 :=
              sq_le_sq' (by linarith [norm_nonneg ((1 : ℂ) - φhat (t • ξ))]) hsub_ge
        _ ≤ filterDenom (γhat ξ) (φhat (t • ξ)) := norm_one_sub_sq_le_filterDenom _ _

/-- Uniform positive lower bound on the filter denominator for integrable kernels and mollifiers
(`γ, φ ∈ L¹`, `𝓕 γ 0 ≠ 0`, `IsAdmissibleMollifier φ`), obtained from
`exists_filterDenom_pos_lower_bound` via the Riemann–Lebesgue lemma. -/
theorem exists_filterDenom_pos_lower_bound_of_integrable {γ φ : Euc n → ℂ}
    (hγ₁ : Integrable γ) (hγ0 : 𝓕 γ 0 ≠ 0)
    (hφ₁ : Integrable φ) (hφ_adm : IsAdmissibleMollifier φ) {t : ℝ} (ht : 0 < t) :
    ∃ m > 0, ∀ ξ : Euc n, m ≤ filterDenom (𝓕 γ ξ) (𝓕 φ (t • ξ)) :=
  exists_filterDenom_pos_lower_bound hγ0 hγ₁.continuous_fourier.continuousAt
    hφ₁.continuous_fourier (tendsto_integral_exp_inner_smul_cocompact φ)
    ((isAdmissibleMollifier_iff φ).mp hφ_adm) ht

/-- Elementary algebraic bound `|γ̂(ξ)|² / (|γ̂(ξ)|² + |1 - φ̂(t • ξ)|²) ≤ 1` with sharp constant
`1`, needing no lower bound on the denominator. -/
theorem norm_sq_div_filterDenom_le_one (γhat φhat : ℂ) :
    ‖γhat‖ ^ 2 / filterDenom γhat φhat ≤ 1 := by
  by_cases h : filterDenom γhat φhat = 0
  · rw [h, div_zero]
    exact zero_le_one
  · have hpos : 0 < filterDenom γhat φhat :=
      lt_of_le_of_ne (filterDenom_nonneg _ _) (Ne.symm h)
    exact (div_le_one hpos).mpr (norm_sq_le_filterDenom _ _)

/-- Elementary bound `|γ̂(ξ)| / (|γ̂(ξ)|² + |1 - φ̂(t • ξ)|²) ≤ 1 / √m` whenever
`0 < m ≤ |γ̂(ξ)|² + |1 - φ̂(t • ξ)|²`. -/
theorem norm_div_filterDenom_le {γhat φhat : ℂ} {m : ℝ} (hm : 0 < m)
    (hden : m ≤ filterDenom γhat φhat) :
    ‖γhat‖ / filterDenom γhat φhat ≤ 1 / Real.sqrt m := by
  have hden_pos : 0 < filterDenom γhat φhat := lt_of_lt_of_le hm hden
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hγ_le : ‖γhat‖ ≤ Real.sqrt (filterDenom γhat φhat) := by
    rw [← Real.sqrt_sq (norm_nonneg γhat)]
    exact Real.sqrt_le_sqrt (norm_sq_le_filterDenom _ _)
  calc
    ‖γhat‖ / filterDenom γhat φhat
        ≤ Real.sqrt (filterDenom γhat φhat) / filterDenom γhat φhat :=
          div_le_div_of_nonneg_right hγ_le hden_pos.le
    _ = 1 / Real.sqrt (filterDenom γhat φhat) := by
          have hsq : Real.sqrt (filterDenom γhat φhat) ^ 2 = filterDenom γhat φhat :=
            Real.sq_sqrt hden_pos.le
          have hsne : Real.sqrt (filterDenom γhat φhat) ≠ 0 :=
            (Real.sqrt_pos.mpr hden_pos).ne'
          field_simp [hsne]
          exact hsq
    _ ≤ 1 / Real.sqrt m :=
          one_div_le_one_div_of_le hsqrt_pos (Real.sqrt_le_sqrt hden)

end DenominatorBounds

section WellDefinedness

variable {n : ℕ}

private lemma continuous_fourierChar_inner (x : Euc n) :
    Continuous (fun ξ : Euc n ↦ (𝐞 ⟪x, ξ⟫ : ℂ)) :=
  continuous_subtype_val.comp
    (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id))

private lemma memLp_two_comp_smul {φhat : Euc n → ℂ} (hφ : MemLp φhat 2 volume) {t : ℝ}
    (ht : t ≠ 0) :
    MemLp (fun ξ : Euc n ↦ φhat (t • ξ)) 2 volume := by
  have h := Measure.eLpNorm_comp_inv_smul (volume : Measure (Euc n)) φhat (inv_ne_zero ht) 2
  simp only [inv_inv] at h
  have hnorm : eLpNorm (fun ξ : Euc n ↦ φhat (t • ξ)) 2 volume < (∞ : ℝ≥0∞) := by
    rw [h]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ.eLpNorm_lt_top
  exact memLp_iff.mpr hnorm

private lemma exists_one_sub_fourier_pos_lower_bound_outside_ball {φ : Euc n → ℂ}
    (hφ₁ : Integrable φ) (hφ_adm : IsAdmissibleMollifier φ) {t : ℝ} (ht : 0 < t) :
    ∃ m > 0, ∀ ξ : Euc n, 1 ≤ ‖ξ‖ → m ≤ ‖(1 : ℂ) - 𝓕 φ (t • ξ)‖ ^ 2 := by
  have hφ_cocomp : Tendsto (𝓕 φ) (cocompact (Euc n)) (𝓝 0) :=
    tendsto_integral_exp_inner_smul_cocompact φ
  have hφ_small : ∀ᶠ ζ in cocompact (Euc n), ‖𝓕 φ ζ‖ < 1 / 2 := by
    have hnorm : Tendsto (fun ζ : Euc n ↦ ‖𝓕 φ ζ‖) (cocompact (Euc n)) (𝓝 0) := by
      simpa only [norm_zero] using hφ_cocomp.norm
    exact hnorm.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨K, hK_comp, hK_out⟩ := Filter.mem_cocompact.mp hφ_small
  obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall (0 : Euc n)
  set R : ℝ := max 1 (R₀ / t) + 1
  set A : Set (Euc n) := closedBall (0 : Euc n) R \ ball (0 : Euc n) 1
  have hA_comp : IsCompact A := (isCompact_closedBall 0 R).diff isOpen_ball
  have hφ_ann_cont : Continuous (fun ξ : Euc n ↦ ‖(1 : ℂ) - 𝓕 φ (t • ξ)‖ ^ 2) :=
    ((continuous_const.sub (hφ₁.continuous_fourier.comp (continuous_id.const_smul t))).norm).pow 2
  have hA_pos : ∃ m_ann > 0, ∀ ξ ∈ A, m_ann ≤ ‖(1 : ℂ) - 𝓕 φ (t • ξ)‖ ^ 2 := by
    by_cases hAne : A.Nonempty
    · obtain ⟨ξ₀, hξ₀A, hξ₀min⟩ := hA_comp.exists_isMinOn hAne hφ_ann_cont.continuousOn
      have hξ₀_ne : ξ₀ ≠ 0 := by
        intro h0
        apply hξ₀A.2
        rw [h0]
        exact mem_ball_self zero_lt_one
      have hne1 : (1 : ℂ) - 𝓕 φ (t • ξ₀) ≠ 0 := by
        intro hsub
        exact hφ_adm.fourier_ne_one (smul_ne_zero ht.ne' hξ₀_ne) (sub_eq_zero.mp hsub).symm
      exact ⟨‖(1 : ℂ) - 𝓕 φ (t • ξ₀)‖ ^ 2, sq_pos_of_pos (norm_pos_iff.mpr hne1),
        fun ξ hξ ↦ hξ₀min hξ⟩
    · exact ⟨1, zero_lt_one, fun ξ hξ ↦ (hAne ⟨ξ, hξ⟩).elim⟩
  obtain ⟨m_ann, hm_ann_pos, hm_ann⟩ := hA_pos
  refine ⟨min m_ann (1 / 4 : ℝ), by positivity, fun ξ hξ1 ↦ ?_⟩
  by_cases h2 : ‖ξ‖ ≤ R
  · have hξA : ξ ∈ A := by
      refine ⟨mem_closedBall_zero_iff.mpr h2, ?_⟩
      rw [mem_ball_zero_iff]
      exact not_lt.mpr hξ1
    exact (min_le_left _ _).trans (hm_ann ξ hξA)
  · push Not at h2
    have htξ_notK : t • ξ ∉ K := by
      intro hmem
      have hle : ‖t • ξ‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hR₀ hmem)
      rw [norm_smul, Real.norm_of_nonneg ht.le] at hle
      have hξ_le : ‖ξ‖ ≤ R₀ / t := (le_div_iff₀' ht).mpr hle
      have hR_ge : R₀ / t < R := lt_of_le_of_lt (le_max_right _ _) (by linarith)
      linarith
    have hφ_lt : ‖𝓕 φ (t • ξ)‖ < 1 / 2 := hK_out htξ_notK
    have hsub_ge : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - 𝓕 φ (t • ξ)‖ := by
      have hrev : ‖(1 : ℂ)‖ - ‖𝓕 φ (t • ξ)‖ ≤ ‖(1 : ℂ) - 𝓕 φ (t • ξ)‖ := norm_sub_norm_le _ _
      rw [norm_one] at hrev
      linarith
    calc
      min m_ann (1 / 4 : ℝ) ≤ 1 / 4 := min_le_right _ _
      _ = (1 / 2 : ℝ) ^ 2 := by norm_num
      _ ≤ ‖(1 : ℂ) - 𝓕 φ (t • ξ)‖ ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg ((1 : ℂ) - 𝓕 φ (t • ξ))]) hsub_ge

private lemma norm_reconstructIntegrand_le_of_eq {γhat φhat : Euc n → ℂ} {α : ℝ} {β : Euc n → ℝ}
    {f g : Euc n → ℂ} {x ξ : Euc n} (hξg : 𝓕 g ξ = γhat ξ * 𝓕 f ξ) :
    ‖reconstructIntegrand γhat φhat α β g x ξ‖ ≤ ‖φhat ((α * β x) • ξ)‖ * ‖𝓕 f ξ‖ := by
  rw [reconstructIntegrand_def, norm_mul, norm_mul, Circle.norm_coe _, one_mul,
    norm_deconvSymbol, hξg, norm_mul]
  have hratio : ‖γhat ξ‖ ^ 2 / filterDenom (γhat ξ) (φhat ((α * β x) • ξ)) ≤ 1 :=
    norm_sq_div_filterDenom_le_one _ _
  calc
    ‖γhat ξ‖ * ‖φhat ((α * β x) • ξ)‖ / filterDenom (γhat ξ) (φhat ((α * β x) • ξ)) *
        (‖γhat ξ‖ * ‖𝓕 f ξ‖)
        = (‖γhat ξ‖ ^ 2 / filterDenom (γhat ξ) (φhat ((α * β x) • ξ))) *
            (‖φhat ((α * β x) • ξ)‖ * ‖𝓕 f ξ‖) := by ring
    _ ≤ 1 * (‖φhat ((α * β x) • ξ)‖ * ‖𝓕 f ξ‖) :=
          mul_le_mul_of_nonneg_right hratio (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖φhat ((α * β x) • ξ)‖ * ‖𝓕 f ξ‖ := one_mul _

/-- If `γ̂ ∈ L²(ℝⁿ)` (e.g. the `L²` Fourier transform of `γ ∈ L²(ℝⁿ)`), `φ ∈ L¹(ℝⁿ)` is an
admissible mollifier (`IsAdmissibleMollifier φ`), `f ∈ L¹ ∩ L²`, `𝓕 g = γ̂ * 𝓕 f` a.e., `α > 0`,
and `β x > 0`, then the reconstruction integrand of `R_{α,β} g (x)` is integrable on `ℝⁿ`. -/
theorem integrable_reconstructIntegrand_case1 {γhat : Euc n → ℂ} {φ f g : Euc n → ℂ}
    {α : ℝ} {β : Euc n → ℝ} (x : Euc n) (hα : 0 < α) (hβx : 0 < β x)
    (hγ_memLp : MemLp γhat 2 volume) (hφ₁ : Integrable φ) (hφ_adm : IsAdmissibleMollifier φ)
    (hf₁ : Integrable f) (hf₂ : MemLp f 2 volume)
    (hg_fourier : ∀ᵐ ξ, 𝓕 g ξ = γhat ξ * 𝓕 f ξ) :
    Integrable (reconstructIntegrand γhat (𝓕 φ) α β g x) := by
  have hφ_cont : Continuous (𝓕 φ) := hφ₁.continuous_fourier
  have hφ_bdd : ∀ ζ : Euc n, ‖𝓕 φ ζ‖ ≤ ∫ y : Euc n, ‖φ y‖ := fun ζ ↦
    VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  have hf_bdd : ∀ ξ : Euc n, ‖𝓕 f ξ‖ ≤ ∫ y : Euc n, ‖f y‖ := fun ξ ↦
    VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  have hmeas : AEStronglyMeasurable (reconstructIntegrand γhat (𝓕 φ) α β g x) volume := by
    have h1 : Continuous (fun ξ : Euc n ↦ (𝐞 ⟪x, ξ⟫ : ℂ)) := continuous_fourierChar_inner x
    have hφs : Continuous (fun ξ : Euc n ↦ 𝓕 φ ((α * β x) • ξ)) :=
      hφ_cont.comp (continuous_id.const_smul (α * β x))
    have hγm : AEStronglyMeasurable γhat volume := hγ_memLp.aestronglyMeasurable
    have hsym : AEStronglyMeasurable (deconvSymbol γhat (𝓕 φ) α β x) volume :=
      aestronglyMeasurable_deconvSymbol α β x hγm hφs.aestronglyMeasurable
    have hgF : AEStronglyMeasurable (𝓕 g) volume :=
      (hγm.mul hf₁.continuous_fourier.aestronglyMeasurable).congr
        (hg_fourier.mono fun _ h ↦ h.symm)
    exact ((h1.aestronglyMeasurable.mul hsym).mul hgF).congr
      (.of_forall fun ξ ↦ (reconstructIntegrand_def _ _ _ _ _ _ _).symm)
  have hball : IntegrableOn (reconstructIntegrand γhat (𝓕 φ) α β g x)
      (closedBall (0 : Euc n) 1) volume := by
    have hconst : IntegrableOn
        (fun _ : Euc n ↦ (∫ y : Euc n, ‖φ y‖) * (∫ y : Euc n, ‖f y‖))
        (closedBall (0 : Euc n) 1) volume :=
      integrableOn_const (isCompact_closedBall (0 : Euc n) 1).measure_lt_top.ne
    refine hconst.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_of_ae hg_fourier] with ξ hξg
    exact (norm_reconstructIntegrand_le_of_eq hξg).trans
      (mul_le_mul (hφ_bdd _) (hf_bdd _) (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _))
  have hout : IntegrableOn (reconstructIntegrand γhat (𝓕 φ) α β g x)
      (closedBall (0 : Euc n) 1)ᶜ volume := by
    obtain ⟨m, hm_pos, hm⟩ :=
      exists_one_sub_fourier_pos_lower_bound_outside_ball hφ₁ hφ_adm (mul_pos hα hβx)
    have hfF : MemLp (𝓕 f) 2 volume := hf₁.memLp_fourier_two hf₂
    have hprod_int : Integrable (fun ξ : Euc n ↦ ‖γhat ξ‖ * ‖𝓕 f ξ‖) :=
      hγ_memLp.norm.integrable_mul hfF.norm
    have hdom : IntegrableOn
        (fun ξ : Euc n ↦ (1 / Real.sqrt m * ∫ y : Euc n, ‖φ y‖) * (‖γhat ξ‖ * ‖𝓕 f ξ‖))
        (closedBall (0 : Euc n) 1)ᶜ volume :=
      (hprod_int.const_mul _).integrableOn
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_of_ae hg_fourier,
      ae_restrict_mem isClosed_closedBall.measurableSet.compl] with ξ hξg hξout
    rw [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le] at hξout
    have hden_ge : m ≤ filterDenom (γhat ξ) (𝓕 φ ((α * β x) • ξ)) :=
      (hm ξ hξout.le).trans (norm_one_sub_sq_le_filterDenom _ _)
    have hratio : ‖γhat ξ‖ / filterDenom (γhat ξ) (𝓕 φ ((α * β x) • ξ)) ≤ 1 / Real.sqrt m :=
      norm_div_filterDenom_le hm_pos hden_ge
    rw [reconstructIntegrand_def, norm_mul, norm_mul, Circle.norm_coe _, one_mul,
      norm_deconvSymbol, hξg, norm_mul]
    calc
      ‖γhat ξ‖ * ‖𝓕 φ ((α * β x) • ξ)‖ / filterDenom (γhat ξ) (𝓕 φ ((α * β x) • ξ)) *
          (‖γhat ξ‖ * ‖𝓕 f ξ‖)
          = (‖γhat ξ‖ / filterDenom (γhat ξ) (𝓕 φ ((α * β x) • ξ))) *
              ‖𝓕 φ ((α * β x) • ξ)‖ * (‖γhat ξ‖ * ‖𝓕 f ξ‖) := by ring
      _ ≤ (1 / Real.sqrt m * ∫ y : Euc n, ‖φ y‖) * (‖γhat ξ‖ * ‖𝓕 f ξ‖) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            exact mul_le_mul hratio (hφ_bdd _) (norm_nonneg _) (by positivity)
  rw [← integrableOn_univ, ← Set.union_compl_self (closedBall (0 : Euc n) 1)]
  exact hball.union hout

/-- Integrability of the reconstruction integrand directly for any `γ ∈ L²(ℝⁿ)` via the unitary
`L²` Plancherel Fourier transform `𝓕 (hγ₂.toLp γ)` and any admissible `φ ∈ L¹(ℝⁿ)`. -/
theorem integrable_reconstructIntegrand_case1_of_memLp {γ φ f g : Euc n → ℂ}
    {α : ℝ} {β : Euc n → ℝ} (x : Euc n) (hα : 0 < α) (hβx : 0 < β x)
    (hγ₂ : MemLp γ 2 volume) (hφ₁ : Integrable φ) (hφ_adm : IsAdmissibleMollifier φ)
    (hf₁ : Integrable f) (hf₂ : MemLp f 2 volume)
    (hg_fourier : ∀ᵐ ξ, 𝓕 g ξ = (𝓕 (hγ₂.toLp γ) : Lp ℂ 2 volume) ξ * 𝓕 f ξ) :
    Integrable (reconstructIntegrand (𝓕 (hγ₂.toLp γ) : Lp ℂ 2 volume) (𝓕 φ) α β g x) :=
  integrable_reconstructIntegrand_case1 x hα hβx (Lp.memLp _) hφ₁ hφ_adm hf₁ hf₂ hg_fourier

/-- Explicit Cauchy–Schwarz norm bound in the `γ̂ ∈ L²`, `φ ∈ L¹` regime: when `γ̂ ∈ L²(ℝⁿ)` is
continuous at `0` with `γ̂(0) ≠ 0`, `φ ∈ L¹(ℝⁿ)` is admissible, `f ∈ L¹ ∩ L²`, and
`𝓕 g = γ̂ * 𝓕 f` a.e., there exists `C₁ > 0` such that
`‖R_{α,β} g (x)‖ ≤ C₁ * (∫ ‖φ‖) * (∫ ‖γhat‖²)^(1/2) * (∫ ‖𝓕 f‖²)^(1/2)`. -/
theorem exists_norm_reconstructOp_le_case1 {γhat : Euc n → ℂ} {φ f g : Euc n → ℂ}
    {α : ℝ} {β : Euc n → ℝ} (x : Euc n) (hα : 0 < α) (hβx : 0 < β x)
    (hγ_memLp : MemLp γhat 2 volume) (hγ0 : γhat 0 ≠ 0) (hγ_cont : ContinuousAt γhat 0)
    (hφ₁ : Integrable φ) (hφ_adm : IsAdmissibleMollifier φ)
    (hf₁ : Integrable f) (hf₂ : MemLp f 2 volume)
    (hg_fourier : ∀ᵐ ξ, 𝓕 g ξ = γhat ξ * 𝓕 f ξ) :
    ∃ C₁ > 0,
      ‖reconstructOp γhat (𝓕 φ) α β g x‖ ≤
        C₁ * (∫ y : Euc n, ‖φ y‖) *
          (∫ ξ : Euc n, ‖γhat ξ‖ ^ 2) ^ (1 / 2 : ℝ) *
          (∫ ξ : Euc n, ‖𝓕 f ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
  obtain ⟨m, hm_pos, hm⟩ :=
    exists_filterDenom_pos_lower_bound hγ0 hγ_cont hφ₁.continuous_fourier
      (tendsto_integral_exp_inner_smul_cocompact φ)
      ((isAdmissibleMollifier_iff φ).mp hφ_adm) (mul_pos hα hβx)
  set C₁ : ℝ := 1 / Real.sqrt m
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨C₁, hC₁_pos, ?_⟩
  have hφ_bdd : ∀ ζ : Euc n, ‖𝓕 φ ζ‖ ≤ ∫ y : Euc n, ‖φ y‖ := fun ζ ↦
    VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  have hfF : MemLp (𝓕 f) 2 volume := hf₁.memLp_fourier_two hf₂
  have hprod_int : Integrable (fun ξ : Euc n ↦ ‖γhat ξ‖ * ‖𝓕 f ξ‖) :=
    hγ_memLp.norm.integrable_mul hfF.norm
  have hdom : Integrable (fun ξ : Euc n ↦ (C₁ * ∫ y : Euc n, ‖φ y‖) * (‖γhat ξ‖ * ‖𝓕 f ξ‖)) :=
    hprod_int.const_mul _
  have hnorm_le : ‖reconstructOp γhat (𝓕 φ) α β g x‖ ≤
      ∫ ξ : Euc n, (C₁ * ∫ y : Euc n, ‖φ y‖) * (‖γhat ξ‖ * ‖𝓕 f ξ‖) := by
    rw [reconstructOp_def]
    refine norm_integral_le_of_norm_le hdom ?_
    filter_upwards [hg_fourier] with ξ hξg
    have hξb : ‖γhat ξ‖ / filterDenom (γhat ξ) (𝓕 φ ((α * β x) • ξ)) ≤ C₁ :=
      norm_div_filterDenom_le hm_pos (hm ξ)
    rw [reconstructIntegrand_def, norm_mul, norm_mul, Circle.norm_coe _, one_mul,
      norm_deconvSymbol, hξg, norm_mul]
    calc
      ‖γhat ξ‖ * ‖𝓕 φ ((α * β x) • ξ)‖ / filterDenom (γhat ξ) (𝓕 φ ((α * β x) • ξ)) *
          (‖γhat ξ‖ * ‖𝓕 f ξ‖)
          = (‖γhat ξ‖ / filterDenom (γhat ξ) (𝓕 φ ((α * β x) • ξ))) *
              ‖𝓕 φ ((α * β x) • ξ)‖ * (‖γhat ξ‖ * ‖𝓕 f ξ‖) := by ring
      _ ≤ C₁ * (∫ y : Euc n, ‖φ y‖) * (‖γhat ξ‖ * ‖𝓕 f ξ‖) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            exact mul_le_mul hξb (hφ_bdd _) (norm_nonneg _) hC₁_pos.le
  have hcs : ∫ ξ : Euc n, ‖γhat ξ‖ * ‖𝓕 f ξ‖ ≤
      (∫ ξ : Euc n, ‖γhat ξ‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∫ ξ : Euc n, ‖𝓕 f ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
    have hpq : Real.HolderConjugate (2 : ℝ) 2 := Real.HolderConjugate.two_two
    have hγ2 : MemLp (fun ξ : Euc n ↦ ‖γhat ξ‖) (ENNReal.ofReal 2) volume := by
      simpa only [ENNReal.ofReal_ofNat] using hγ_memLp.norm
    have hf2 : MemLp (fun ξ : Euc n ↦ ‖𝓕 f ξ‖) (ENNReal.ofReal 2) volume := by
      simpa only [ENNReal.ofReal_ofNat] using hfF.norm
    have h := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (ae_of_all _ fun ξ ↦ norm_nonneg (γhat ξ))
      (ae_of_all _ fun ξ ↦ norm_nonneg (𝓕 f ξ)) hγ2 hf2
    simpa only [Real.rpow_two] using h
  rw [integral_const_mul] at hnorm_le
  have hpref_nonneg : 0 ≤ C₁ * ∫ y : Euc n, ‖φ y‖ :=
    mul_nonneg hC₁_pos.le (integral_nonneg fun _ ↦ norm_nonneg _)
  calc
    ‖reconstructOp γhat (𝓕 φ) α β g x‖
        ≤ (C₁ * ∫ y : Euc n, ‖φ y‖) * ∫ ξ : Euc n, ‖γhat ξ‖ * ‖𝓕 f ξ‖ := hnorm_le
    _ ≤ (C₁ * ∫ y : Euc n, ‖φ y‖) *
          ((∫ ξ : Euc n, ‖γhat ξ‖ ^ 2) ^ (1 / 2 : ℝ) *
            (∫ ξ : Euc n, ‖𝓕 f ξ‖ ^ 2) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hcs hpref_nonneg
    _ = C₁ * (∫ y : Euc n, ‖φ y‖) *
          (∫ ξ : Euc n, ‖γhat ξ‖ ^ 2) ^ (1 / 2 : ℝ) *
          (∫ ξ : Euc n, ‖𝓕 f ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by ring

/-- Cauchy–Schwarz norm bound in the `γ ∈ L¹(ℝⁿ) ∩ L²(ℝⁿ)`, `φ ∈ L¹(ℝⁿ)` regime, discharging
continuity of `𝓕 γ` at `0` directly from `γ ∈ L¹(ℝⁿ)`. -/
theorem exists_norm_reconstructOp_le_case1_of_integrable {γ φ f g : Euc n → ℂ}
    {α : ℝ} {β : Euc n → ℝ} (x : Euc n) (hα : 0 < α) (hβx : 0 < β x)
    (hγ₁ : Integrable γ) (hγ₂ : MemLp γ 2 volume) (hγ0 : 𝓕 γ 0 ≠ 0)
    (hφ₁ : Integrable φ) (hφ_adm : IsAdmissibleMollifier φ)
    (hf₁ : Integrable f) (hf₂ : MemLp f 2 volume)
    (hg_fourier : ∀ᵐ ξ, 𝓕 g ξ = 𝓕 γ ξ * 𝓕 f ξ) :
    ∃ C₁ > 0,
      ‖reconstructOp (𝓕 γ) (𝓕 φ) α β g x‖ ≤
        C₁ * (∫ y : Euc n, ‖φ y‖) *
          (∫ ξ : Euc n, ‖𝓕 γ ξ‖ ^ 2) ^ (1 / 2 : ℝ) *
          (∫ ξ : Euc n, ‖𝓕 f ξ‖ ^ 2) ^ (1 / 2 : ℝ) :=
  exists_norm_reconstructOp_le_case1 x hα hβx (hγ₁.memLp_fourier_two hγ₂) hγ0
    hγ₁.continuous_fourier.continuousAt hφ₁ hφ_adm hf₁ hf₂ hg_fourier

/-- If `γhat` is a.e. strongly measurable on `ℝⁿ`, `φhat ∈ L²(ℝⁿ)` (e.g. `φ ∈ L¹ ∩ L²` or
`φ ∈ L²` via Plancherel), `f ∈ L¹ ∩ L²`, `𝓕 g = γhat * 𝓕 f` a.e., `α > 0`, and `β x > 0`, then the
reconstruction integrand of `R_{α,β} g (x)` is integrable on `ℝⁿ` unconditionally (since
`|γhat ξ|² / denom ≤ 1` always holds). -/
theorem integrable_reconstructIntegrand_case2 {γhat φhat : Euc n → ℂ} {f g : Euc n → ℂ}
    {α : ℝ} {β : Euc n → ℝ} (x : Euc n) (hα : 0 < α) (hβx : 0 < β x)
    (hγ_meas : AEStronglyMeasurable γhat volume)
    (hφ_memLp : MemLp φhat 2 volume)
    (hf₁ : Integrable f) (hf₂ : MemLp f 2 volume)
    (hg_fourier : ∀ᵐ ξ, 𝓕 g ξ = γhat ξ * 𝓕 f ξ) :
    Integrable (reconstructIntegrand γhat φhat α β g x) := by
  have ht : α * β x ≠ 0 := (mul_pos hα hβx).ne'
  have hφ_dil : MemLp (fun ξ : Euc n ↦ φhat ((α * β x) • ξ)) 2 volume :=
    memLp_two_comp_smul hφ_memLp ht
  have hfF : MemLp (𝓕 f) 2 volume := hf₁.memLp_fourier_two hf₂
  have hdom : Integrable (fun ξ : Euc n ↦ ‖φhat ((α * β x) • ξ)‖ * ‖𝓕 f ξ‖) :=
    hφ_dil.norm.integrable_mul hfF.norm
  have hmeas : AEStronglyMeasurable (reconstructIntegrand γhat φhat α β g x) volume := by
    have h1 : Continuous (fun ξ : Euc n ↦ (𝐞 ⟪x, ξ⟫ : ℂ)) := continuous_fourierChar_inner x
    have hφm : AEStronglyMeasurable (fun ξ : Euc n ↦ φhat ((α * β x) • ξ)) volume :=
      hφ_dil.aestronglyMeasurable
    have hsym : AEStronglyMeasurable (deconvSymbol γhat φhat α β x) volume :=
      aestronglyMeasurable_deconvSymbol α β x hγ_meas hφm
    have hgF : AEStronglyMeasurable (𝓕 g) volume :=
      (hγ_meas.mul hf₁.continuous_fourier.aestronglyMeasurable).congr
        (hg_fourier.mono fun _ h ↦ h.symm)
    exact ((h1.aestronglyMeasurable.mul hsym).mul hgF).congr
      (.of_forall fun ξ ↦ (reconstructIntegrand_def _ _ _ _ _ _ _).symm)
  refine hdom.mono' hmeas ?_
  filter_upwards [hg_fourier] with ξ hξg
  exact norm_reconstructIntegrand_le_of_eq hξg

/-- Integrability of the reconstruction integrand directly for any `φ ∈ L²(ℝⁿ)` via the unitary
`L²` Plancherel Fourier transform `𝓕 (hφ₂.toLp φ)`. -/
theorem integrable_reconstructIntegrand_case2_of_memLp {γhat φ f g : Euc n → ℂ}
    {α : ℝ} {β : Euc n → ℝ} (x : Euc n) (hα : 0 < α) (hβx : 0 < β x)
    (hγ_meas : AEStronglyMeasurable γhat volume) (hφ₂ : MemLp φ 2 volume)
    (hf₁ : Integrable f) (hf₂ : MemLp f 2 volume)
    (hg_fourier : ∀ᵐ ξ, 𝓕 g ξ = γhat ξ * 𝓕 f ξ) :
    Integrable (reconstructIntegrand γhat (𝓕 (hφ₂.toLp φ) : Lp ℂ 2 volume) α β g x) :=
  integrable_reconstructIntegrand_case2 x hα hβx hγ_meas (Lp.memLp _) hf₁ hf₂ hg_fourier

/-- Sharp Cauchy–Schwarz bound in the `φhat ∈ L²` regime: for `α > 0`, `β x > 0`, `φhat ∈ L²`, and
`f ∈ L¹ ∩ L²`,
`‖R_{α,β} g (x)‖ ≤ (α β x)^(-n/2) * (∫ ‖φhat‖²)^(1/2) * (∫ ‖𝓕 f‖²)^(1/2)`. -/
theorem norm_reconstructOp_le_case2 {γhat φhat : Euc n → ℂ} {f g : Euc n → ℂ}
    {α : ℝ} {β : Euc n → ℝ} (x : Euc n) (hα : 0 < α) (hβx : 0 < β x)
    (hφ_memLp : MemLp φhat 2 volume)
    (hf₁ : Integrable f) (hf₂ : MemLp f 2 volume)
    (hg_fourier : ∀ᵐ ξ, 𝓕 g ξ = γhat ξ * 𝓕 f ξ) :
    ‖reconstructOp γhat φhat α β g x‖ ≤
      (α * β x) ^ (-(n : ℝ) / 2) *
        (∫ ξ : Euc n, ‖φhat ξ‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∫ ξ : Euc n, ‖𝓕 f ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
  have ht_pos : 0 < α * β x := mul_pos hα hβx
  have hφ_dil : MemLp (fun ξ : Euc n ↦ φhat ((α * β x) • ξ)) 2 volume :=
    memLp_two_comp_smul hφ_memLp ht_pos.ne'
  have hfF : MemLp (𝓕 f) 2 volume := hf₁.memLp_fourier_two hf₂
  have hdom : Integrable (fun ξ : Euc n ↦ ‖φhat ((α * β x) • ξ)‖ * ‖𝓕 f ξ‖) :=
    hφ_dil.norm.integrable_mul hfF.norm
  have hnorm_le : ‖reconstructOp γhat φhat α β g x‖ ≤
      ∫ ξ : Euc n, ‖φhat ((α * β x) • ξ)‖ * ‖𝓕 f ξ‖ := by
    rw [reconstructOp_def]
    refine norm_integral_le_of_norm_le hdom ?_
    filter_upwards [hg_fourier] with ξ hξg
    exact norm_reconstructIntegrand_le_of_eq hξg
  have hcs : ∫ ξ : Euc n, ‖φhat ((α * β x) • ξ)‖ * ‖𝓕 f ξ‖ ≤
      (∫ ξ : Euc n, ‖φhat ((α * β x) • ξ)‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∫ ξ : Euc n, ‖𝓕 f ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
    have hpq : Real.HolderConjugate (2 : ℝ) 2 := Real.HolderConjugate.two_two
    have hφ2 : MemLp (fun ξ : Euc n ↦ ‖φhat ((α * β x) • ξ)‖) (ENNReal.ofReal 2) volume := by
      simpa only [ENNReal.ofReal_ofNat] using hφ_dil.norm
    have hf2 : MemLp (fun ξ : Euc n ↦ ‖𝓕 f ξ‖) (ENNReal.ofReal 2) volume := by
      simpa only [ENNReal.ofReal_ofNat] using hfF.norm
    have h := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (ae_of_all _ fun ξ ↦ norm_nonneg _)
      (ae_of_all _ fun ξ ↦ norm_nonneg _) hφ2 hf2
    simpa only [Real.rpow_two] using h
  have hcov : ∫ ξ : Euc n, ‖φhat ((α * β x) • ξ)‖ ^ 2 =
      (α * β x) ^ (-(n : ℝ)) * ∫ ζ : Euc n, ‖φhat ζ‖ ^ 2 := by
    rw [Measure.integral_comp_smul volume (fun ζ : Euc n ↦ ‖φhat ζ‖ ^ 2) (α * β x)]
    have hfin : Module.finrank ℝ (Euc n) = n := finrank_euclideanSpace_fin
    rw [hfin, abs_inv, abs_of_pos (pow_pos ht_pos n), smul_eq_mul,
      Real.rpow_neg ht_pos.le, Real.rpow_natCast]
  rw [hcov, Real.mul_rpow (Real.rpow_nonneg ht_pos.le _) (integral_nonneg fun _ ↦ sq_nonneg _),
    ← Real.rpow_mul ht_pos.le] at hcs
  have hexp : -(n : ℝ) * (1 / 2 : ℝ) = -(n : ℝ) / 2 := by ring
  rw [hexp] at hcs
  exact hnorm_le.trans hcs

/-- Cauchy–Schwarz norm bound on `R_{α,β} g (x)` directly for `φ ∈ L²(ℝⁿ)` via Plancherel
(`‖𝓕 (hφ₂.toLp φ)‖₂ = ‖φ‖₂`). -/
theorem norm_reconstructOp_le_case2_of_memLp {γhat φ f g : Euc n → ℂ}
    {α : ℝ} {β : Euc n → ℝ} (x : Euc n) (hα : 0 < α) (hβx : 0 < β x)
    (hφ₂ : MemLp φ 2 volume) (hf₁ : Integrable f) (hf₂ : MemLp f 2 volume)
    (hg_fourier : ∀ᵐ ξ, 𝓕 g ξ = (γhat ξ) * 𝓕 f ξ) :
    ‖reconstructOp γhat (𝓕 (hφ₂.toLp φ) : Lp ℂ 2 volume) α β g x‖ ≤
      (α * β x) ^ (-(n : ℝ) / 2) *
        (∫ ξ : Euc n, ‖(𝓕 (hφ₂.toLp φ) : Lp ℂ 2 volume) ξ‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∫ ξ : Euc n, ‖𝓕 f ξ‖ ^ 2) ^ (1 / 2 : ℝ) :=
  norm_reconstructOp_le_case2 x hα hβx (Lp.memLp _) hf₁ hf₂ hg_fourier

end WellDefinedness

end Papers.arxiv_2512_23342
