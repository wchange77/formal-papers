module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Han Huang, Venugopal V. Veeravalli,
   "Finite-Horizon Quickest Change Detection Balancing Latency with False Alarm Probability",
   arXiv:2511.12803 (v1), https://arxiv.org/abs/2511.12803. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2511_12803.ProblemFormulation
public import Papers.arxiv_2511_12803.SubGaussianConcentration

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Generalized Likelihood Ratio and Shiryaev–Roberts Detection for Unknown Sub-Gaussian Laws

This module formalizes, under standard Lean axioms, the generalized likelihood ratio (GLR) and
generalized Shiryaev–Roberts (GSR) statistics, thresholds, stopping times, finite-horizon
false-alarm and latency bounds, and `O(log T)` order-optimality for unknown sub-Gaussian laws.

## Main declarations

* `Papers.«arxiv-2511.12803».glrProfileRatio`, `Papers.«arxiv-2511.12803».glrStat`,
  `Papers.«arxiv-2511.12803».glrThreshold`, `Papers.«arxiv-2511.12803».glrStoppingTime`, and
  `Papers.«arxiv-2511.12803».isStoppingTime_glrStoppingTime` (with `_def`, `_zero`, `_pos`,
  `_mono`, `_le_iff`, and `glrStat_eq_sup_glrSplitStat`): GLR statistic, time-varying threshold
  `β_GLR(n, δ_F)`, and stopping time `τ_GLR`.
* `Papers.«arxiv-2511.12803».gsrStat`, `Papers.«arxiv-2511.12803».gsrThreshold`,
  `Papers.«arxiv-2511.12803».gsrStoppingTime`,
  `Papers.«arxiv-2511.12803».isStoppingTime_gsrStoppingTime`, and
  `Papers.«arxiv-2511.12803».glrStoppingTime_le_gsrStoppingTime` (with `_def`, `_pos`, `_mono`,
  `_le_iff`, and `gsrStat_eq_sum_exp_glrSplitStat`): GSR statistic, threshold `β_GSR(n, δ_F)`,
  stopping time `τ_GSR`, and pointwise dominance `τ_GLR ≤ τ_GSR`.
* `Papers.«arxiv-2511.12803».subGaussianLatencyBound` and
  `Papers.«arxiv-2511.12803».subGaussianLatencyBound_def`: finite-horizon latency upper-bound
  formula.
* `Papers.«arxiv-2511.12803».glr_false_alarm_le_subGaussian`,
  `Papers.«arxiv-2511.12803».gsr_false_alarm_le_subGaussian`,
  `Papers.«arxiv-2511.12803».glr_latency_le_subGaussian`, and
  `Papers.«arxiv-2511.12803».gsr_latency_le_subGaussian`: non-i.i.d. sub-Gaussian false-alarm and
  latency bounds.
* `Papers.«arxiv-2511.12803».glr_false_alarm_le`,
  `Papers.«arxiv-2511.12803».gsr_false_alarm_le`,
  `Papers.«arxiv-2511.12803».glr_latency_le`, and
  `Papers.«arxiv-2511.12803».gsr_latency_le`: canonical density-model false-alarm and latency
  bounds.
* `Papers.«arxiv-2511.12803».glrPreChangeWindow`, `Papers.«arxiv-2511.12803».gsrPreChangeWindow`
  (with `_def`), `Papers.«arxiv-2511.12803».glrThreshold_isBigO_log`,
  `Papers.«arxiv-2511.12803».gsrThreshold_isBigO_log`,
  `Papers.«arxiv-2511.12803».glrPreChangeWindow_isBigO_log`,
  `Papers.«arxiv-2511.12803».gsrPreChangeWindow_isBigO_log`,
  `Papers.«arxiv-2511.12803».eventually_glr_latency_le_preChangeWindow_subGaussian`,
  `Papers.«arxiv-2511.12803».eventually_gsr_latency_le_preChangeWindow_subGaussian`,
  `Papers.«arxiv-2511.12803».corollary_glr_latency_isBigO_log_subGaussian`,
  `Papers.«arxiv-2511.12803».corollary_gsr_latency_isBigO_log_subGaussian`,
  `Papers.«arxiv-2511.12803».eventually_glr_latency_le_preChangeWindow`,
  `Papers.«arxiv-2511.12803».eventually_gsr_latency_le_preChangeWindow`,
  `Papers.«arxiv-2511.12803».corollary_glr_latency_isBigO_log`, and
  `Papers.«arxiv-2511.12803».corollary_gsr_latency_isBigO_log`: logarithmic pre-change windows,
  eventual explicit latency bounds, and `O(log T)` order-optimality.

## Source correspondence
From `main.tex`:
* Section 4.2 (`\label{sec:pre-post-unknown}`, lines 372–429,
  `\label{eq:GLR_stat_pre-post-unknown}`, `\label{eq:lr-kl}`, `\label{eq:GLR_tau-pre-post-unknown}`,
  `\label{eq:GLR_thres-pre-post-unknown}`, `\label{eq:GSR_stat_pre-post-unknown}`,
  `\label{eq:GSR_tau-pre-post-unknown}`, `\label{eq:GSR_thres-pre-post-unknown}`):
  GLR/GSR statistics, thresholds, and stopping times.
* Theorem 3 (`\label{thm:latency_pre-post-unknown}`, `\label{FA_pre-post-unknown}`, `\label{eq:m}`,
  `\label{eq:d}`, lines 433–454) and Appendix D (`\label{sec:thm3}`, `\label{eq:Prop_2_proof}`,
  `\label{eq:glr-ld-1}`, `\label{eq:implication_delay}`, `\label{eq:gsr-fa-1}`,
  `\label{eq:gsr-ld-1}`, lines 861–1141): false-alarm and latency bounds.
* Corollary 1 (`\label{cor:m.d}`, `\label{eq:d_upp_glr}`, lines 459–482) and Remark 2
  (`\label{eq:sample_distr_general}`, lines 484–497): non-i.i.d. and `O(log T)` latency bounds.

## Formalization notes

* Equation (29) (`\label{eq:m}`, `main.tex:443`) states `m ≥ (8 σ² / Δ²) β(T, δ_F)`, which at
  equality makes the denominator `Δ² m - 8 σ² β(T, δ_F)` in Equation (30) (`\label{eq:d}`,
  `main.tex:449`) equal to zero; `glr_latency_le_subGaussian`, `gsr_latency_le_subGaussian`,
  `glr_latency_le`, and `gsr_latency_le` require the strict inequality `(8 σ² / Δ²) β(T, δ_F) < m`
  (as already stated in Appendix D, `main.tex:1010,1109`).
-/

public section

namespace Papers.arxiv_2511_12803

open Asymptotics Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Section 1: GLR and GSR Statistics, Thresholds, and Stopping Times -/

/-- Split-sample Gaussian profile likelihood ratio at split `k` and horizon `n`. -/
noncomputable def glrProfileRatio {Ω : Type*} (σ : ℝ) (X : ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω) : ℝ :=
  ((⨆ μ₀' : ℝ, ∏ i ∈ Finset.Icc 1 k, gaussianDensity σ μ₀' (X i ω)) *
    (⨆ μ₁' : ℝ, ∏ i ∈ Finset.Icc (k + 1) n, gaussianDensity σ μ₁' (X i ω))) /
    (⨆ μ : ℝ, ∏ i ∈ Finset.Icc 1 n, gaussianDensity σ μ (X i ω))

/-- Definitional formula for `glrProfileRatio`. -/
theorem glrProfileRatio_def {Ω : Type*} (σ : ℝ) (X : ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω) :
    glrProfileRatio σ X k n ω = ((⨆ μ₀' : ℝ, ∏ i ∈ Finset.Icc 1 k, gaussianDensity σ μ₀' (X i ω)) *
      (⨆ μ₁' : ℝ, ∏ i ∈ Finset.Icc (k + 1) n, gaussianDensity σ μ₁' (X i ω))) /
      (⨆ μ : ℝ, ∏ i ∈ Finset.Icc 1 n, gaussianDensity σ μ (X i ω)) := by rfl

/-- Generalized likelihood ratio (GLR) statistic `G_n` at time `n` (`0` at `n = 0`). -/
noncomputable def glrStat {Ω : Type*} (σ : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  if h : 1 ≤ n then (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩
    (fun k ↦ Real.log (glrProfileRatio σ X k n ω)) else 0

/-- Definitional formula for `glrStat`. -/
theorem glrStat_def {Ω : Type*} (σ : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    glrStat σ X n ω = if h : 1 ≤ n then (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩
      (fun k ↦ Real.log (glrProfileRatio σ X k n ω)) else 0 := by rfl

/-- At horizon `0`, `glrStat σ X 0 ω` vanishes. -/
@[simp] theorem glrStat_zero {Ω : Type*} (σ : ℝ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    glrStat σ X 0 ω = 0 := by simp [glrStat_def]

/-- Closed-form empirical-mean KL representation of `glrStat` for `0 < σ` and `1 ≤ n`. -/
theorem glrStat_eq_sup_glrSplitStat {Ω : Type*} {σ : ℝ} (hσ : 0 < σ) (X : ℕ → Ω → ℝ) {n : ℕ}
    (hn : 1 ≤ n) (ω : Ω) : glrStat σ X n ω =
      (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
        (fun k ↦ glrSplitStat σ X k n ω) := by
  simp only [glrStat_def, hn, ↓reduceDIte]; refine Finset.sup'_congr _ rfl fun k hk ↦ ?_
  rw [glrProfileRatio_def]
  exact log_glr_split_eq_gaussianKL hσ X (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 ω

private lemma glrSplitStat_le_glrStat {Ω : Type*} {σ : ℝ} (hσ : 0 < σ) (X : ℕ → Ω → ℝ)
    {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (ω : Ω) :
    glrSplitStat σ X k n ω ≤ glrStat σ X n ω := by
  rw [glrStat_eq_sup_glrSplitStat hσ X (hk1.trans hkn) ω]
  exact Finset.le_sup' (fun j ↦ glrSplitStat σ X j n ω) (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)

/-- Time-varying threshold `β_GLR(n, δ_F)` for the GLR test. -/
noncomputable def glrThreshold (n : ℕ) (δ_F : ℝ) : ℝ :=
  6 * Real.log (1 + Real.log (n : ℝ)) +
    (5 / 2 : ℝ) * Real.log (4 * (n : ℝ) ^ (3 / 2 : ℝ) / δ_F) + 11

/-- Definitional formula for `glrThreshold`. -/
theorem glrThreshold_def (n : ℕ) (δ_F : ℝ) : glrThreshold n δ_F =
    6 * Real.log (1 + Real.log (n : ℝ)) +
      (5 / 2 : ℝ) * Real.log (4 * (n : ℝ) ^ (3 / 2 : ℝ) / δ_F) + 11 := by rfl

private lemma five_halves_log_le_glrThreshold {n : ℕ} (hn : 1 ≤ n) (δ_F : ℝ) :
    (5 / 2 : ℝ) * Real.log (4 * (n : ℝ) ^ (3 / 2 : ℝ) / δ_F) ≤ glrThreshold n δ_F := by
  rw [glrThreshold_def]
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + Real.log (n : ℝ))]

/-- For `1 ≤ n` and `0 < δ_F < 1`, `glrThreshold n δ_F` is strictly positive. -/
theorem glrThreshold_pos {n : ℕ} (hn : 1 ≤ n) {δ_F : ℝ} (hδ0 : 0 < δ_F) (hδ1 : δ_F < 1) :
    0 < glrThreshold n δ_F := by
  have hrpow : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  linarith [five_halves_log_le_glrThreshold hn δ_F,
    Real.log_pos (by rw [one_lt_div hδ0]; linarith : 1 < 4 * (n : ℝ) ^ (3 / 2 : ℝ) / δ_F)]

/-- Monotonicity of `glrThreshold n δ_F` in `n` for `1 ≤ n₁ ≤ n₂` and `0 < δ_F`. -/
theorem glrThreshold_mono {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hle : n₁ ≤ n₂) {δ_F : ℝ} (hδ : 0 < δ_F) :
    glrThreshold n₁ δ_F ≤ glrThreshold n₂ δ_F := by
  rw [glrThreshold_def, glrThreshold_def]
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn₁
  have hlog_n := Real.log_le_log hn₁_pos (by exact_mod_cast hle : (n₁ : ℝ) ≤ n₂)
  have hlog1_nn : 0 ≤ Real.log (n₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hn₁)
  have hterm1 : Real.log (1 + Real.log (n₁ : ℝ)) ≤ Real.log (1 + Real.log (n₂ : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hrpow_pos : 0 < (n₁ : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn₁_pos _
  have hrpow_le := Real.rpow_le_rpow hn₁_pos.le (by exact_mod_cast hle : (n₁ : ℝ) ≤ n₂)
    (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hdiv : 4 * (n₁ : ℝ) ^ (3 / 2 : ℝ) / δ_F ≤ 4 * (n₂ : ℝ) ^ (3 / 2 : ℝ) / δ_F :=
    div_le_div_of_nonneg_right (by linarith) hδ.le
  linarith [Real.log_le_log (by positivity) hdiv]

private lemma sInf_crossing_le_iff (P : ℕ → Prop) (T : ℕ) :
    sInf {t : WithTop ℕ | ∃ n : ℕ, 1 ≤ n ∧ t = (n : WithTop ℕ) ∧ P n} ≤ (T : WithTop ℕ) ↔
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ T ∧ P n := by
  have hlt (t : WithTop ℕ) : t ≤ (T : WithTop ℕ) ↔ t < ((T + 1 : ℕ) : WithTop ℕ) := by
    cases t with
    | top => simp
    | coe m =>
      change (m : WithTop ℕ) ≤ (T : WithTop ℕ) ↔ (m : WithTop ℕ) < ((T + 1 : ℕ) : WithTop ℕ)
      norm_cast; omega
  rw [hlt, sInf_lt_iff]
  exact ⟨fun ⟨_, ⟨n, hn1, rfl, hP⟩, hn_lt⟩ ↦ ⟨n, hn1, by norm_cast at hn_lt; omega, hP⟩,
    fun ⟨n, hn1, hnT, hP⟩ ↦ ⟨(n : WithTop ℕ), ⟨n, hn1, rfl, hP⟩, by norm_cast; omega⟩⟩

private lemma le_sInf_crossing_iff (P : ℕ → Prop) (N : ℕ) :
    (N : WithTop ℕ) ≤ sInf {t : WithTop ℕ | ∃ n : ℕ, 1 ≤ n ∧ t = (n : WithTop ℕ) ∧ P n} ↔
      ∀ n : ℕ, 1 ≤ n → n < N → ¬ P n := by
  rw [le_sInf_iff]
  refine ⟨fun h n hn1 hnN hP ↦ ?_, fun h _ ⟨n, hn1, htn, hP⟩ ↦ ?_⟩
  · have hle := h (n : WithTop ℕ) ⟨n, hn1, rfl, hP⟩; norm_cast at hle; omega
  · subst htn; norm_cast; by_contra hlt; exact h n hn1 (by omega) hP

/-- Stopping time `τ_GLR` of the GLR test. -/
noncomputable def glrStoppingTime {Ω : Type*} (σ : ℝ) (X : ℕ → Ω → ℝ) (δ_F : ℝ) (ω : Ω) :
    WithTop ℕ := sInf {t : WithTop ℕ | ∃ n : ℕ, 1 ≤ n ∧ t = (n : WithTop ℕ) ∧
      glrThreshold n δ_F ≤ glrStat σ X n ω}

/-- Definitional formula for `glrStoppingTime`. -/
theorem glrStoppingTime_def {Ω : Type*} (σ : ℝ) (X : ℕ → Ω → ℝ) (δ_F : ℝ) (ω : Ω) :
    glrStoppingTime σ X δ_F ω = sInf {t : WithTop ℕ | ∃ n : ℕ, 1 ≤ n ∧ t = (n : WithTop ℕ) ∧
      glrThreshold n δ_F ≤ glrStat σ X n ω} := by rfl

/-- Characterization of `{glrStoppingTime ≤ T}` via threshold crossing on `1 ≤ n ≤ T`. -/
theorem glrStoppingTime_le_iff {Ω : Type*} (σ : ℝ) (X : ℕ → Ω → ℝ) (δ_F : ℝ) (T : ℕ) (ω : Ω) :
    glrStoppingTime σ X δ_F ω ≤ (T : WithTop ℕ) ↔
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ T ∧ glrThreshold n δ_F ≤ glrStat σ X n ω := by
  rw [glrStoppingTime_def, sInf_crossing_le_iff]

private lemma measurable_empiricalMean_obsFiltration {m k n : ℕ} (hm : 1 ≤ m) (hkn : k ≤ n) :
    Measurable[obsFiltration ℝ n] (empiricalMean (obsCoord (𝓧 := ℝ)) m k) := by
  rw [show empiricalMean (obsCoord (𝓧 := ℝ)) m k =
      fun ω : ℕ → ℝ ↦ (∑ i ∈ Finset.Icc m k, obsCoord i ω) / ((k + 1 - m : ℕ) : ℝ) from
    funext (empiricalMean_def _ m k)]
  exact (Finset.measurable_sum (Finset.Icc m k) fun i hi ↦ measurable_obsCoord_obsFiltration
    (hm.trans (Finset.mem_Icc.mp hi).1) ((Finset.mem_Icc.mp hi).2.trans hkn)).div_const _

private lemma measurable_glrSplitStat_obsFiltration (σ : ℝ) {k n : ℕ} (hkn : k ≤ n) :
    Measurable[obsFiltration ℝ n] (glrSplitStat σ (obsCoord (𝓧 := ℝ)) k n) := by
  rw [show glrSplitStat σ (obsCoord (𝓧 := ℝ)) k n = fun ω : ℕ → ℝ ↦
      (k : ℝ) * ((empiricalMean obsCoord 1 k ω -
        empiricalMean obsCoord 1 n ω) ^ 2 / (2 * σ ^ 2)) +
      ((n - k : ℕ) : ℝ) * ((empiricalMean obsCoord (k + 1) n ω -
        empiricalMean obsCoord 1 n ω) ^ 2 / (2 * σ ^ 2)) by
    ext ω; rw [glrSplitStat_def, gaussianKL_def, gaussianKL_def]]
  have hm1n := measurable_empiricalMean_obsFiltration le_rfl (le_refl n)
  exact ((((measurable_empiricalMean_obsFiltration le_rfl hkn).sub hm1n).pow_const 2).div_const
    _).const_mul _ |>.add (((((measurable_empiricalMean_obsFiltration (Nat.le_add_left 1 k)
      (le_refl n)).sub hm1n).pow_const 2).div_const _).const_mul _)

/-- For `0 < σ`, `glrStoppingTime σ obsCoord δ_F` is adapted to `obsFiltration ℝ`. -/
theorem isStoppingTime_glrStoppingTime {σ : ℝ} (hσ : 0 < σ) (δ_F : ℝ) :
    IsStoppingTime (obsFiltration ℝ) (glrStoppingTime σ (obsCoord (𝓧 := ℝ)) δ_F) := by
  intro T
  change MeasurableSet[obsFiltration ℝ T]
    {ω : ℕ → ℝ | glrStoppingTime σ (obsCoord (𝓧 := ℝ)) δ_F ω ≤ (T : WithTop ℕ)}
  have hset : {ω : ℕ → ℝ | glrStoppingTime σ (obsCoord (𝓧 := ℝ)) δ_F ω ≤ (T : WithTop ℕ)} =
      ⋃ n ∈ Finset.Icc 1 T, ⋃ k ∈ Finset.Icc 1 n,
        {ω : ℕ → ℝ | glrThreshold n δ_F ≤ glrSplitStat σ (obsCoord (𝓧 := ℝ)) k n ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, glrStoppingTime_le_iff, Set.mem_iUnion, Finset.mem_Icc]
    refine ⟨?_, fun ⟨n, ⟨hn1, hnT⟩, k, ⟨hk1, hkn⟩, hle⟩ ↦
      ⟨n, hn1, hnT, hle.trans (glrSplitStat_le_glrStat hσ _ hk1 hkn ω)⟩⟩
    rintro ⟨n, hn1, hnT, hstat⟩; rw [glrStat_eq_sup_glrSplitStat hσ _ hn1 ω] at hstat
    obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩⟩ (fun j ↦ glrSplitStat σ obsCoord j n ω)
    refine ⟨n, ⟨hn1, hnT⟩, k, Finset.mem_Icc.mp hk_mem, ?_⟩
    rw [← hk_eq]; exact hstat
  exact hset ▸ Finset.measurableSet_biUnion (Finset.Icc 1 T) fun n hn ↦
    Finset.measurableSet_biUnion (Finset.Icc 1 n) fun k hk ↦
      (obsFiltration ℝ).mono (Finset.mem_Icc.mp hn).2 _ (measurableSet_Ici.preimage
        (measurable_glrSplitStat_obsFiltration σ (Finset.mem_Icc.mp hk).2))

/-- Generalized Shiryaev–Roberts (GSR) statistic `W_n` at time `n`. -/
noncomputable def gsrStat {Ω : Type*} (σ : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, glrProfileRatio σ X k n ω

/-- Definitional formula for `gsrStat`. -/
theorem gsrStat_def {Ω : Type*} (σ : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    gsrStat σ X n ω = ∑ k ∈ Finset.Icc 1 n, glrProfileRatio σ X k n ω := by rfl

/-- Closed-form exponential empirical-mean KL representation of `gsrStat` for `0 < σ`. -/
theorem gsrStat_eq_sum_exp_glrSplitStat {Ω : Type*} {σ : ℝ} (hσ : 0 < σ) (X : ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) : gsrStat σ X n ω = ∑ k ∈ Finset.Icc 1 n, Real.exp (glrSplitStat σ X k n ω) := by
  rw [gsrStat_def]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [glrProfileRatio_def]
  exact glr_split_ratio_eq_exp_glrSplitStat hσ X
    (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 ω

/-- For `0 < σ` and `1 ≤ n`, `gsrStat σ X n ω` is strictly positive. -/
theorem gsrStat_pos {Ω : Type*} {σ : ℝ} (hσ : 0 < σ) (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (ω : Ω) : 0 < gsrStat σ X n ω := by
  rw [gsrStat_eq_sum_exp_glrSplitStat hσ X n ω]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩

private lemma glrSplitStat_le_log_gsrStat {Ω : Type*} {σ : ℝ} (hσ : 0 < σ) (X : ℕ → Ω → ℝ)
    {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (ω : Ω) :
    glrSplitStat σ X k n ω ≤ Real.log (gsrStat σ X n ω) := by
  rw [← Real.log_exp (glrSplitStat σ X k n ω)]; refine Real.log_le_log (Real.exp_pos _) ?_
  rw [gsrStat_eq_sum_exp_glrSplitStat hσ X n ω]
  exact Finset.single_le_sum (f := fun j ↦ Real.exp (glrSplitStat σ X j n ω))
    (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)

private lemma gsrStat_le_mul_exp_glrStat {Ω : Type*} {σ : ℝ} (hσ : 0 < σ) (X : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : gsrStat σ X n ω ≤ (n : ℝ) * Real.exp (glrStat σ X n ω) := by
  rw [gsrStat_eq_sum_exp_glrSplitStat hσ X n ω]
  refine (Finset.sum_le_sum fun k hk ↦ Real.exp_le_exp.mpr
    (glrSplitStat_le_glrStat hσ X (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 ω)).trans_eq ?_
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

/-- Time-varying threshold `β_GSR(n, δ_F) = β_GLR(n, δ_F) + log n` for the GSR test. -/
noncomputable def gsrThreshold (n : ℕ) (δ_F : ℝ) : ℝ := glrThreshold n δ_F + Real.log (n : ℝ)

/-- Definitional formula for `gsrThreshold`. -/
theorem gsrThreshold_def (n : ℕ) (δ_F : ℝ) :
    gsrThreshold n δ_F = glrThreshold n δ_F + Real.log (n : ℝ) := by rfl

private lemma glrThreshold_le_gsrThreshold {n : ℕ} (hn : 1 ≤ n) (δ_F : ℝ) :
    glrThreshold n δ_F ≤ gsrThreshold n δ_F := by
  rw [gsrThreshold_def]; linarith [Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ))]

private lemma five_halves_log_le_gsrThreshold {n : ℕ} (hn : 1 ≤ n) (δ_F : ℝ) :
    (5 / 2 : ℝ) * Real.log (4 * (n : ℝ) ^ (3 / 2 : ℝ) / δ_F) ≤ gsrThreshold n δ_F :=
  (five_halves_log_le_glrThreshold hn δ_F).trans (glrThreshold_le_gsrThreshold hn δ_F)

/-- For `1 ≤ n` and `0 < δ_F < 1`, `gsrThreshold n δ_F` is strictly positive. -/
theorem gsrThreshold_pos {n : ℕ} (hn : 1 ≤ n) {δ_F : ℝ} (hδ0 : 0 < δ_F) (hδ1 : δ_F < 1) :
    0 < gsrThreshold n δ_F :=
  lt_of_lt_of_le (glrThreshold_pos hn hδ0 hδ1) (glrThreshold_le_gsrThreshold hn δ_F)

/-- Monotonicity of `gsrThreshold n δ_F` in `n` for `1 ≤ n₁ ≤ n₂` and `0 < δ_F`. -/
theorem gsrThreshold_mono {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hle : n₁ ≤ n₂) {δ_F : ℝ} (hδ : 0 < δ_F) :
    gsrThreshold n₁ δ_F ≤ gsrThreshold n₂ δ_F := by
  rw [gsrThreshold_def, gsrThreshold_def]
  exact add_le_add (glrThreshold_mono hn₁ hle hδ)
    (Real.log_le_log (by exact_mod_cast hn₁) (by exact_mod_cast hle))

/-- Stopping time `τ_GSR` of the GSR test. -/
noncomputable def gsrStoppingTime {Ω : Type*} (σ : ℝ) (X : ℕ → Ω → ℝ) (δ_F : ℝ) (ω : Ω) :
    WithTop ℕ := sInf {t : WithTop ℕ | ∃ n : ℕ, 1 ≤ n ∧ t = (n : WithTop ℕ) ∧
      gsrThreshold n δ_F ≤ Real.log (gsrStat σ X n ω)}

/-- Definitional formula for `gsrStoppingTime`. -/
theorem gsrStoppingTime_def {Ω : Type*} (σ : ℝ) (X : ℕ → Ω → ℝ) (δ_F : ℝ) (ω : Ω) :
    gsrStoppingTime σ X δ_F ω = sInf {t : WithTop ℕ | ∃ n : ℕ, 1 ≤ n ∧ t = (n : WithTop ℕ) ∧
      gsrThreshold n δ_F ≤ Real.log (gsrStat σ X n ω)} := by rfl

/-- Characterization of `{gsrStoppingTime ≤ T}` via GSR threshold crossing on `1 ≤ n ≤ T`. -/
theorem gsrStoppingTime_le_iff {Ω : Type*} (σ : ℝ) (X : ℕ → Ω → ℝ) (δ_F : ℝ) (T : ℕ) (ω : Ω) :
    gsrStoppingTime σ X δ_F ω ≤ (T : WithTop ℕ) ↔
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ T ∧ gsrThreshold n δ_F ≤ Real.log (gsrStat σ X n ω) := by
  rw [gsrStoppingTime_def, sInf_crossing_le_iff]

/-- For `0 < σ`, `gsrStoppingTime σ obsCoord δ_F` is adapted to `obsFiltration ℝ`. -/
theorem isStoppingTime_gsrStoppingTime {σ : ℝ} (hσ : 0 < σ) (δ_F : ℝ) :
    IsStoppingTime (obsFiltration ℝ) (gsrStoppingTime σ (obsCoord (𝓧 := ℝ)) δ_F) := by
  intro T
  change MeasurableSet[obsFiltration ℝ T]
    {ω : ℕ → ℝ | gsrStoppingTime σ (obsCoord (𝓧 := ℝ)) δ_F ω ≤ (T : WithTop ℕ)}
  have hset : {ω : ℕ → ℝ | gsrStoppingTime σ (obsCoord (𝓧 := ℝ)) δ_F ω ≤ (T : WithTop ℕ)} =
      ⋃ n ∈ Finset.Icc 1 T,
        {ω : ℕ → ℝ | gsrThreshold n δ_F ≤ Real.log (gsrStat σ (obsCoord (𝓧 := ℝ)) n ω)} := by
    ext ω; simp [gsrStoppingTime_le_iff, and_assoc]
  exact hset ▸ Finset.measurableSet_biUnion (Finset.Icc 1 T) fun n hn ↦ by
    have hm_gsr : Measurable[obsFiltration ℝ n] (gsrStat σ (obsCoord (𝓧 := ℝ)) n) := by
      rw [show gsrStat σ (obsCoord (𝓧 := ℝ)) n =
          fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.Icc 1 n, Real.exp (glrSplitStat σ obsCoord k n ω) from
        funext (gsrStat_eq_sum_exp_glrSplitStat hσ _ n)]
      exact Finset.measurable_sum (Finset.Icc 1 n) fun k hk ↦
        (measurable_glrSplitStat_obsFiltration σ (Finset.mem_Icc.mp hk).2).exp
    exact (obsFiltration ℝ).mono (Finset.mem_Icc.mp hn).2 _
      (measurableSet_Ici.preimage hm_gsr.log)

/-- Pointwise stopping-time dominance `τ_GLR ≤ τ_GSR` for `0 < σ`. -/
theorem glrStoppingTime_le_gsrStoppingTime {Ω : Type*} {σ : ℝ} (hσ : 0 < σ) (X : ℕ → Ω → ℝ)
    (δ_F : ℝ) (ω : Ω) : glrStoppingTime σ X δ_F ω ≤ gsrStoppingTime σ X δ_F ω := by
  rw [glrStoppingTime_def, gsrStoppingTime_def]
  refine sInf_le_sInf fun _ ⟨n, hn1, htn, hgsr⟩ ↦ ⟨n, hn1, htn, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlog_le := (Real.log_le_log (gsrStat_pos hσ X hn1 ω)
    (gsrStat_le_mul_exp_glrStat hσ X n ω)).trans_eq
      (by rw [Real.log_mul hn_pos.ne' (Real.exp_pos _).ne', Real.log_exp])
  rw [gsrThreshold_def] at hgsr; linarith

/-! ### Section 2: Telescoping Series Bound and Finite-Horizon Latency Formula -/

private lemma sum_range_one_div_nat_succ_rpow_three_halves_le (M : ℕ) :
    (∑ k ∈ Finset.range M, 1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ≤ 3 := by
  have hstep {a : ℝ} (ha : 0 < a) :
      1 / (a + 1) ^ (3 / 2 : ℝ) ≤ 2 / Real.sqrt a - 2 / Real.sqrt (a + 1) := by
    have ha1 : 0 < a + 1 := by linarith
    have hsqa := Real.sqrt_pos.mpr ha; have hsqa1 := Real.sqrt_pos.mpr ha1
    rw [show (a + 1) ^ (3 / 2 : ℝ) = (a + 1) * Real.sqrt (a + 1) by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha1, Real.rpow_one,
        ← Real.sqrt_eq_rpow]]
    have hconj : (Real.sqrt (a + 1) - Real.sqrt a) * (Real.sqrt (a + 1) + Real.sqrt a) = 1 := by
      nlinarith [Real.sq_sqrt ha1.le, Real.sq_sqrt ha.le]
    rw [show 2 / Real.sqrt a - 2 / Real.sqrt (a + 1) =
        2 / (Real.sqrt a * Real.sqrt (a + 1) * (Real.sqrt (a + 1) + Real.sqrt a)) by
      rw [div_sub_div _ _ hsqa.ne' hsqa1.ne', div_eq_div_iff (by positivity) (by positivity)]
      linear_combination 2 * Real.sqrt a * Real.sqrt (a + 1) * hconj,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.sqrt_le_sqrt (by linarith : a ≤ a + 1), Real.sq_sqrt ha1.le]
  cases M with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ']; simp only [Nat.zero_add, Nat.cast_one, Real.one_rpow, div_one]
    have hterm : ∑ j ∈ Finset.range N, 1 / ((j + 1 + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤
        ∑ j ∈ Finset.range N,
          (2 / Real.sqrt ((j + 1 : ℕ) : ℝ) - 2 / Real.sqrt ((j + 1 + 1 : ℕ) : ℝ)) :=
      Finset.sum_le_sum fun j _ ↦ by
        rw [show ((j + 1 + 1 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
        exact hstep (by positivity)
    rw [Finset.sum_range_sub' (fun j ↦ 2 / Real.sqrt ((j + 1 : ℕ) : ℝ)) N] at hterm
    simp only [Nat.zero_add, Nat.cast_one, Real.sqrt_one, div_one] at hterm
    linarith [show 0 ≤ 2 / Real.sqrt ((N + 1 : ℕ) : ℝ) by positivity]

private lemma summable_one_div_nat_succ_rpow_three_halves :
    Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) :=
  summable_of_sum_range_le (fun _ ↦ by positivity) sum_range_one_div_nat_succ_rpow_three_halves_le

private lemma tsum_one_div_nat_succ_rpow_three_halves_le :
    (∑' k : ℕ, 1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ≤ 3 :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity)
    sum_range_one_div_nat_succ_rpow_three_halves_le

/-- Finite-horizon latency upper-bound formula for the GLR and GSR procedures. -/
noncomputable def subGaussianLatencyBound (σ Δ β_val δ_F δ_D : ℝ) (m : ℕ) : ℕ :=
  Nat.ceil (max (8 * σ ^ 2 * (m : ℝ) * β_val / (Δ ^ 2 * (m : ℝ) - 8 * σ ^ 2 * β_val))
    (δ_F ^ (2 / 3 : ℝ) / ((2 : ℝ) ^ (16 / 15 : ℝ) * δ_D ^ (4 / 15 : ℝ)) - (m : ℝ)))

/-- Definitional formula for `subGaussianLatencyBound`. -/
theorem subGaussianLatencyBound_def (σ Δ β_val δ_F δ_D : ℝ) (m : ℕ) :
    subGaussianLatencyBound σ Δ β_val δ_F δ_D m =
      Nat.ceil (max (8 * σ ^ 2 * (m : ℝ) * β_val / (Δ ^ 2 * (m : ℝ) - 8 * σ ^ 2 * β_val))
        (δ_F ^ (2 / 3 : ℝ) / ((2 : ℝ) ^ (16 / 15 : ℝ) * δ_D ^ (4 / 15 : ℝ)) - (m : ℝ))) := by rfl

/-! ### Section 3: Non-i.i.d. Sub-Gaussian False Alarm and Latency Bounds -/

/-- Finite-horizon false-alarm bound for `glrStoppingTime` under mutually independent,
possibly non-identically distributed `σ ^ 2`-sub-Gaussian observations around `μ₀`. -/
theorem glr_false_alarm_le_subGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℝ} (hσ : 0 < σ) (μ₀ : ℝ) {δ_F : ℝ} (hδ0 : 0 < δ_F) (hδ1 : δ_F < 1) (T : ℕ)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hsubG : ∀ i, 1 ≤ i → HasSubgaussianMGF (fun ω ↦ X i ω - μ₀) (Real.toNNReal (σ ^ 2)) P) :
    P.real {ω | glrStoppingTime σ X δ_F ω ≤ (T : WithTop ℕ)} ≤ δ_F := by
  let δ₀ : ℝ := δ_F / 4; let δk : ℕ → ℝ := fun j ↦ δ_F / (4 * ((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))
  let E₀ : Set Ω := {ω | ∃ k : ℕ, 1 ≤ k ∧
    (5 / 4 : ℝ) * Real.log (1 / δ₀) + 11 / 2 < mixProcess σ μ₀ X k ω}
  let Ek : ℕ → Set Ω := fun j ↦ {ω | ∃ r : ℕ, 1 ≤ r ∧
    (5 / 4 : ℝ) * Real.log (1 / δk j) + 11 / 2 <
      (r : ℝ) * gaussianKL σ (empiricalMean X (j + 2) (j + 1 + r) ω) μ₀ -
        3 * Real.log (1 + Real.log (r : ℝ))}
  have hsub : {ω | glrStoppingTime σ X δ_F ω ≤ (T : WithTop ℕ)} ⊆ E₀ ∪ ⋃ j : ℕ, Ek j := by
    intro ω hω; rw [Set.mem_ofPred_eq, glrStoppingTime_le_iff] at hω
    obtain ⟨n, hn1, _, hstat⟩ := hω; rw [glrStat_eq_sup_glrSplitStat hσ X hn1 ω] at hstat
    obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_mem_eq_sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩⟩ (fun j ↦ glrSplitStat σ X j n ω)
    rw [hk_max] at hstat; rcases Finset.mem_Icc.mp hk_mem with ⟨hk1, hkn⟩
    have hkn_lt : k < n := lt_of_le_of_ne hkn fun h_eq ↦ by
      subst h_eq; rw [glrSplitStat_self] at hstat
      exact (glrThreshold_pos hk1 hδ0 hδ1).not_ge hstat
    set r : ℕ := n - k; have hr1 : 1 ≤ r := by omega
    have hkl := hstat.trans (glrSplitStat_le_add_gaussianKL σ X hk1 hkn μ₀ ω)
    rw [(Nat.add_sub_of_le hkn).symm, Nat.add_sub_cancel_left] at hkl
    set B : ℝ := 3 * Real.log (1 + Real.log ((k + r : ℕ) : ℝ)) +
      (5 / 4 : ℝ) * Real.log (4 * ((k + r : ℕ) : ℝ) ^ (3 / 2 : ℝ) / δ_F) + 11 / 2
    rw [show glrThreshold (k + r) δ_F = 2 * B by rw [glrThreshold_def]; dsimp [B]; ring] at hkl
    have hlog1 (m : ℕ) (hm1 : 1 ≤ m) (hm_lt : m < k + r) :
        Real.log (1 + Real.log (m : ℝ)) < Real.log (1 + Real.log ((k + r : ℕ) : ℝ)) := by
      have hm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
      have hm_log := Real.log_lt_log (by exact_mod_cast hm1 : (0 : ℝ) < (m : ℝ))
        (by exact_mod_cast hm_lt : (m : ℝ) < ((k + r : ℕ) : ℝ))
      exact Real.log_lt_log (by linarith) (by linarith)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hkr_gt_k : (k : ℝ) < ((k + r : ℕ) : ℝ) := by exact_mod_cast (by omega : k < k + r)
    rcases le_or_gt B ((k : ℝ) * gaussianKL σ (empiricalMean X 1 k ω) μ₀) with hB1 | hB1
    · left; refine ⟨k, hk1, ?_⟩; rw [mixProcess_def]
      have hrpow_gt1 : 1 < ((k + r : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
        Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < k + r)) (by norm_num)
      have hlog_δ : Real.log (1 / δ₀) <
          Real.log (4 * ((k + r : ℕ) : ℝ) ^ (3 / 2 : ℝ) / δ_F) := by
        rw [show 1 / δ₀ = 4 / δ_F by dsimp [δ₀]; ring]
        exact Real.log_lt_log (by positivity) ((div_lt_div_iff_of_pos_right hδ0).mpr (by linarith))
      dsimp only [B] at hB1; linarith [hlog1 k hk1 (by omega)]
    · right; rw [Set.mem_iUnion]; refine ⟨k - 1, r, hr1, ?_⟩
      have hB2 : B ≤ (r : ℝ) * gaussianKL σ (empiricalMean X (k + 1) (k + r) ω) μ₀ := by linarith
      have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel hk1
      rw [show k - 1 + 2 = k + 1 by omega, hk_sub]
      have hrpow_lt := Real.rpow_lt_rpow hk_pos.le hkr_gt_k (by norm_num : 0 < (3 / 2 : ℝ))
      have hlog_δ : Real.log (1 / δk (k - 1)) <
          Real.log (4 * ((k + r : ℕ) : ℝ) ^ (3 / 2 : ℝ) / δ_F) := by
        rw [show 1 / δk (k - 1) = 4 * (k : ℝ) ^ (3 / 2 : ℝ) / δ_F by
          dsimp [δk]; rw [hk_sub, one_div_div]]
        exact Real.log_lt_log (by positivity) ((div_lt_div_iff_of_pos_right hδ0).mpr (by linarith))
      dsimp only [B] at hB2; linarith [hlog1 r hr1 (by omega)]
  have hE₀ : P.real E₀ ≤ δ₀ := measureReal_exists_mixProcess_gt_le hσ
    (by dsimp [δ₀]; positivity) (by dsimp [δ₀]; linarith) hindep hsubG
  have hEk (j : ℕ) : P.real (Ek j) ≤ δk j := by
    have hrpow1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast Nat.succ_pos j) (by norm_num)
    exact measureReal_exists_shifted_mixProcess_gt_le hσ (by dsimp [δk]; positivity)
      (by dsimp [δk]; rw [div_lt_one (by positivity)]; linarith) (j + 1) hindep
      (fun i hi ↦ hsubG i (by omega))
  have hsum_δk : Summable δk :=
    (summable_one_div_nat_succ_rpow_three_halves.mul_left (δ_F / 4)).congr
      fun j ↦ by dsimp [δk]; ring
  have htsum_δk : (∑' j : ℕ, δk j) ≤ 3 * (δ_F / 4) := by
    rw [show δk = fun j : ℕ ↦ (δ_F / 4) * (1 / ((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) by
      ext j; dsimp [δk]; ring, tsum_mul_left]
    nlinarith [tsum_one_div_nat_succ_rpow_three_halves_le]
  have hofR (s : Set Ω) (b : ℝ) (hb : P.real s ≤ b) : P s ≤ ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P s)]; exact ENNReal.ofReal_le_ofReal hb
  have hmeas_le : P {ω | glrStoppingTime σ X δ_F ω ≤ (T : WithTop ℕ)} ≤ ENNReal.ofReal δ_F :=
    calc P {ω | glrStoppingTime σ X δ_F ω ≤ (T : WithTop ℕ)}
        ≤ P E₀ + ∑' j : ℕ, P (Ek j) := (measure_mono hsub).trans
          ((measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_le _)))
      _ ≤ ENNReal.ofReal δ₀ + ∑' j : ℕ, ENNReal.ofReal (δk j) :=
          add_le_add (hofR E₀ δ₀ hE₀) (tsum_le_tsum fun j ↦ hofR (Ek j) (δk j) (hEk j))
      _ = ENNReal.ofReal (δ₀ + ∑' j : ℕ, δk j) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by dsimp [δk]; positivity) hsum_δk,
            ENNReal.ofReal_add (by dsimp [δ₀]; positivity)
              (tsum_nonneg fun j ↦ by dsimp [δk]; positivity)]
      _ ≤ ENNReal.ofReal δ_F := ENNReal.ofReal_le_ofReal (by dsimp [δ₀]; linarith)
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
    (ENNReal.toReal_ofReal hδ0.le)

/-- Finite-horizon false-alarm bound for `gsrStoppingTime` under mutually independent,
possibly non-identically distributed `σ ^ 2`-sub-Gaussian observations around `μ₀`. -/
theorem gsr_false_alarm_le_subGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℝ} (hσ : 0 < σ) (μ₀ : ℝ) {δ_F : ℝ} (hδ0 : 0 < δ_F) (hδ1 : δ_F < 1) (T : ℕ)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hsubG : ∀ i, 1 ≤ i → HasSubgaussianMGF (fun ω ↦ X i ω - μ₀) (Real.toNNReal (σ ^ 2)) P) :
    P.real {ω | gsrStoppingTime σ X δ_F ω ≤ (T : WithTop ℕ)} ≤ δ_F :=
  (measureReal_mono (fun ω hω ↦ (glrStoppingTime_le_gsrStoppingTime hσ X δ_F ω).trans hω)
    (measure_ne_top P _)).trans (glr_false_alarm_le_subGaussian hσ μ₀ hδ0 hδ1 T hindep hsubG)

private theorem latency_le_subGaussian_of_threshold
    {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Measure Ω} [∀ ν, IsProbabilityMeasure (P ν)]
    {σ μ₀ μ₁ δ_F δ_D : ℝ} (hσ : 0 < σ) (hΔ : 0 < changeGap μ₀ μ₁) {T : ℕ} (hT : 1 ≤ T)
    (hδF0 : 0 < δ_F) (hδD0 : 0 < δ_D) (hδD1 : δ_D < 1)
    {β : ℕ → ℝ} (hβ_pos : ∀ n : ℕ, 1 ≤ n → 0 < β n)
    (hβ_mono : ∀ ⦃n₁ n₂ : ℕ⦄, 1 ≤ n₁ → n₁ ≤ n₂ → β n₁ ≤ β n₂)
    (hβ_lb : ∀ n : ℕ, 1 ≤ n → (5 / 2 : ℝ) * Real.log (4 * (n : ℝ) ^ (3 / 2 : ℝ) / δ_F) ≤ β n)
    {τ : Ω → WithTop ℕ} {X : ℕ → Ω → ℝ}
    (hτ_split : ∀ s r : ℕ, 1 ≤ s → 1 ≤ r → ∀ ω : Ω,
      ((s + r + 1 : ℕ) : WithTop ℕ) ≤ τ ω → glrSplitStat σ X s (s + r) ω < β (s + r))
    {m : ℕ} (hm : (8 * σ ^ 2 / changeGap μ₀ μ₁ ^ 2) * β T < (m : ℝ))
    (hindep : ∀ ν, m + 1 ≤ ν → ν ≤ T → iIndepFun X (P ν))
    (hsubG₀ : ∀ ν, m + 1 ≤ ν → ν ≤ T → ∀ i ∈ Finset.Icc 1 (ν - 1),
      HasSubgaussianMGF (fun ω ↦ X i ω - μ₀) (Real.toNNReal (σ ^ 2)) (P ν))
    (hsubG₁ : ∀ ν, m + 1 ≤ ν → ν ≤ T → ∀ i ∈ Finset.Icc ν T,
      HasSubgaussianMGF (fun ω ↦ X i ω - μ₁) (Real.toNNReal (σ ^ 2)) (P ν)) :
    latency P τ T m δ_D ≤ subGaussianLatencyBound σ (changeGap μ₀ μ₁) (β T) δ_F δ_D m := by
  set Δ := changeGap μ₀ μ₁; set ℓ := subGaussianLatencyBound σ Δ (β T) δ_F δ_D m
  by_cases hℓT : T ≤ ℓ
  · exact (latency_le_horizon hT).trans hℓT
  have hβT_pos : 0 < β T := hβ_pos T hT; have hΔ2_pos : 0 < Δ ^ 2 := sq_pos_of_pos hΔ
  have hden_pos : 0 < Δ ^ 2 * (m : ℝ) - 8 * σ ^ 2 * β T := by
    linarith [(div_lt_iff₀' hΔ2_pos).mp
      (show 8 * σ ^ 2 * β T / Δ ^ 2 < (m : ℝ) by rwa [div_mul_eq_mul_div] at hm)]
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_trans (by positivity) hm
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun hm0 ↦ by subst hm0; simp at hm_pos
  have hbranch1_pos :
      0 < 8 * σ ^ 2 * (m : ℝ) * β T / (Δ ^ 2 * (m : ℝ) - 8 * σ ^ 2 * β T) := by positivity
  have hℓ1 : 1 ≤ ℓ := by
    dsimp only [ℓ]; rw [subGaussianLatencyBound_def, Nat.one_le_ceil_iff]
    exact lt_of_lt_of_le hbranch1_pos (le_max_left _ _)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
  have hbranch1_le :
      8 * σ ^ 2 * (m : ℝ) * β T / (Δ ^ 2 * (m : ℝ) - 8 * σ ^ 2 * β T) ≤ (ℓ : ℝ) := by
    dsimp only [ℓ]; rw [subGaussianLatencyBound_def]
    exact (le_max_left _ _).trans (Nat.le_ceil _)
  have hmℓ_ge : δ_F ^ (2 / 3 : ℝ) / ((2 : ℝ) ^ (16 / 15 : ℝ) * δ_D ^ (4 / 15 : ℝ)) ≤
      (m : ℝ) + (ℓ : ℝ) := by
    have h2 : δ_F ^ (2 / 3 : ℝ) / ((2 : ℝ) ^ (16 / 15 : ℝ) * δ_D ^ (4 / 15 : ℝ)) - (m : ℝ) ≤
        (ℓ : ℝ) := by
      dsimp only [ℓ]; rw [subGaussianLatencyBound_def]
      exact (le_max_right _ _).trans (Nat.le_ceil _)
    linarith
  set Q : ℝ := 4 * ((m + ℓ : ℕ) : ℝ) ^ (3 / 2 : ℝ) / δ_F
  set u : ℝ := 2 * σ ^ 2 * ((5 / 2 : ℝ) * Real.log Q)
  have hQ_ge : (2 / δ_D) ^ (2 / 5 : ℝ) ≤ Q := by
    have hpow := Real.rpow_le_rpow (by positivity) hmℓ_ge (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hδF0.le, ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hδD0.le] at hpow
    norm_num at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 4 / δ_F)
    have hlhs : (4 / δ_F) * (δ_F / ((2 : ℝ) ^ (8 / 5 : ℝ) * δ_D ^ (2 / 5 : ℝ))) =
        (2 / δ_D) ^ (2 / 5 : ℝ) := by
      rw [Real.div_rpow zero_le_two hδD0.le, show (4 : ℝ) = (2 : ℝ) ^ (2 / 5 : ℝ) *
        (2 : ℝ) ^ (8 / 5 : ℝ) by rw [← Real.rpow_add two_pos]; norm_num]
      have h1 := hδF0.ne'
      have h2 : (2 : ℝ) ^ (8 / 5 : ℝ) ≠ 0 := by positivity
      have h3 : δ_D ^ (2 / 5 : ℝ) ≠ 0 := by positivity
      field_simp
    rwa [hlhs, show (4 / δ_F) * ((m : ℝ) + (ℓ : ℝ)) ^ (3 / 2 : ℝ) = Q by
      dsimp [Q]; push_cast; ring] at hmul
  have hlog_Q : Real.log (2 / δ_D) ≤ (5 / 2 : ℝ) * Real.log Q := by
    have hlog := Real.log_le_log (by positivity) hQ_ge
    rw [Real.log_rpow (by positivity)] at hlog; linarith
  refine latency_le_of_mem_admissibleDelays ⟨hℓ1, (not_le.mp hℓT).le, fun ν hν_lo hν_hi ↦ ?_⟩
  let s : ℕ := ν - 1
  have hs_ge_m : m ≤ s := by dsimp [s]; omega
  have hs1 : 1 ≤ s := hm1.trans hs_ge_m
  have hsr_add1 : s + ℓ + 1 = ν + ℓ := by dsimp [s]; omega
  have hsr_le_T : s + ℓ ≤ T := by omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  have himp_u : {ω : Ω | ((ν + ℓ : ℕ) : WithTop ℕ) ≤ τ ω} ⊆
      {ω : Ω | u ≤ ((s : ℝ) * (ℓ : ℝ) / ((s : ℝ) + (ℓ : ℝ))) *
        ((empiricalMean X 1 s ω - empiricalMean X (s + 1) (s + ℓ) ω) - (μ₀ - μ₁)) ^ 2} := by
    intro ω hω; rw [Set.mem_ofPred_eq, ← hsr_add1] at hω
    have hsplit_lt := hτ_split s ℓ hs1 hℓ1 ω hω
    have htwo := glrSplitStat_eq_twoSample_sq σ X hs1 (Nat.lt_add_of_pos_right hℓ1) ω
    rw [Nat.add_sub_cancel_left] at htwo
    rw [htwo, show ((s + ℓ : ℕ) : ℝ) = (s : ℝ) + (ℓ : ℝ) by push_cast; rfl] at hsplit_lt
    rw [Set.mem_ofPred_eq]
    set Dhat : ℝ := empiricalMean X 1 s ω - empiricalMean X (s + 1) (s + ℓ) ω
    set w : ℝ := (s : ℝ) * (ℓ : ℝ) / ((s : ℝ) + (ℓ : ℝ))
    have hw_pos : 0 < w := by dsimp [w]; positivity
    have hD1 : w * Dhat ^ 2 < 2 * σ ^ 2 * β (s + ℓ) := by
      rw [show (s : ℝ) * (ℓ : ℝ) / (2 * σ ^ 2 * ((s : ℝ) + (ℓ : ℝ))) * Dhat ^ 2 =
          (w * Dhat ^ 2) / (2 * σ ^ 2) by
        dsimp [w]; have hs_ne := hs_pos.ne'; have hℓ_ne := hℓ_pos.ne'; have hσ_ne := hσ.ne'
        field_simp,
        div_lt_iff₀ (by positivity : 0 < 2 * σ ^ 2)] at hsplit_lt
      linarith
    have hmℓ1 : 1 ≤ m + ℓ := Nat.le_add_right_of_le hm1
    suffices hge : 2 * σ ^ 2 * β (s + ℓ) ≤ w * (Dhat - (μ₀ - μ₁)) ^ 2 from
      (mul_le_mul_of_nonneg_left
        ((hβ_lb (m + ℓ) hmℓ1).trans (hβ_mono hmℓ1 (Nat.add_le_add_right hs_ge_m ℓ)))
        (by positivity : 0 ≤ 2 * σ ^ 2)).trans hge
    by_contra hnot_ge
    have hwΔ_lt : w * Δ ^ 2 < 8 * σ ^ 2 * β T := by
      nlinarith [changeGap_sq μ₀ μ₁, sq_nonneg (2 * Dhat - (μ₀ - μ₁)), not_le.mp hnot_ge,
        hβ_mono (Nat.le_add_right_of_le hs1) hsr_le_T]
    have hinv_le : 1 / w ≤ Δ ^ 2 / (8 * σ ^ 2 * β T) := by
      have h1 : 1 / w = 1 / (s : ℝ) + 1 / (ℓ : ℝ) := by
        dsimp [w]; have hs_ne := hs_pos.ne'; have hr_ne := hℓ_pos.ne'; field_simp; ring
      have h2 : 1 / (m : ℝ) +
          (Δ ^ 2 * (m : ℝ) - 8 * σ ^ 2 * β T) / (8 * σ ^ 2 * (m : ℝ) * β T) =
          Δ ^ 2 / (8 * σ ^ 2 * β T) := by
        have hm_ne := hm_pos.ne'
        have hβ_ne : 8 * σ ^ 2 * β T ≠ 0 := by positivity
        field_simp; ring
      have hdiv_inv : 1 / (ℓ : ℝ) ≤
          (Δ ^ 2 * (m : ℝ) - 8 * σ ^ 2 * β T) / (8 * σ ^ 2 * (m : ℝ) * β T) := by
        simpa [one_div_div] using one_div_le_one_div_of_le hbranch1_pos hbranch1_le
      linarith [one_div_le_one_div_of_le hm_pos (by exact_mod_cast hs_ge_m : (m : ℝ) ≤ s),
        hdiv_inv]
    linarith [(div_le_div_iff₀ hw_pos (by positivity : 0 < 8 * σ ^ 2 * β T)).mp hinv_le]
  have hνT : ν ≤ T := by omega
  have htail := measureReal_twoSample_subGaussian_diff_ge_le hσ u hs1 hℓ1
    (hindep ν hν_lo hνT) (hsubG₀ ν hν_lo hνT)
    (fun i hi ↦ hsubG₁ ν hν_lo hνT i (Finset.mem_Icc.mpr
      ⟨by have := (Finset.mem_Icc.mp hi).1; dsimp [s] at this; omega,
       (Finset.mem_Icc.mp hi).2.trans hsr_le_T⟩))
  have hexp_le : 2 * Real.exp (-u / (2 * σ ^ 2)) ≤ δ_D := by
    have hu_div : -u / (2 * σ ^ 2) = -((5 / 2 : ℝ) * Real.log Q) := by
      dsimp only [u]; have hne : 2 * σ ^ 2 ≠ 0 := by positivity
      field_simp
    rw [hu_div]
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith :
      -((5 / 2 : ℝ) * Real.log Q) ≤ -Real.log (2 / δ_D))) zero_le_two).trans_eq ?_
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div, mul_div_cancel₀ _ two_ne_zero]
  exact ((measureReal_mono himp_u (measure_ne_top (P ν) _)).trans htail).trans hexp_le

/-- Finite-horizon latency upper bound for `glrStoppingTime` under mutually independent,
possibly non-identically distributed `σ ^ 2`-sub-Gaussian pre- and post-change observations. -/
theorem glr_latency_le_subGaussian {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Measure Ω}
    [∀ ν, IsProbabilityMeasure (P ν)] {σ μ₀ μ₁ : ℝ} (hσ : 0 < σ) (hΔ : 0 < changeGap μ₀ μ₁)
    {T : ℕ} (hT : 1 ≤ T) {δ_F δ_D : ℝ} (hδF0 : 0 < δ_F) (hδF1 : δ_F < 1) (hδD0 : 0 < δ_D)
    (hδD1 : δ_D < 1) {m : ℕ} (hm : (8 * σ ^ 2 / changeGap μ₀ μ₁ ^ 2) * glrThreshold T δ_F < m)
    {X : ℕ → Ω → ℝ} (hindep : ∀ ν, m + 1 ≤ ν → ν ≤ T → iIndepFun X (P ν))
    (hsubG₀ : ∀ ν, m + 1 ≤ ν → ν ≤ T → ∀ i ∈ Finset.Icc 1 (ν - 1),
      HasSubgaussianMGF (fun ω ↦ X i ω - μ₀) (Real.toNNReal (σ ^ 2)) (P ν))
    (hsubG₁ : ∀ ν, m + 1 ≤ ν → ν ≤ T → ∀ i ∈ Finset.Icc ν T,
      HasSubgaussianMGF (fun ω ↦ X i ω - μ₁) (Real.toNNReal (σ ^ 2)) (P ν)) :
    latency P (glrStoppingTime σ X δ_F) T m δ_D ≤
      subGaussianLatencyBound σ (changeGap μ₀ μ₁) (glrThreshold T δ_F) δ_F δ_D m := by
  refine latency_le_subGaussian_of_threshold hσ hΔ hT hδF0 hδD0 hδD1
    (fun _ hn ↦ glrThreshold_pos hn hδF0 hδF1) (fun _ _ hn₁ hle ↦ glrThreshold_mono hn₁ hle hδF0)
    (fun _ hn ↦ five_halves_log_le_glrThreshold hn δ_F) (fun s r hs1 _ ω hω ↦ ?_)
    hm hindep hsubG₀ hsubG₁
  rw [glrStoppingTime_def, le_sInf_crossing_iff] at hω
  exact (glrSplitStat_le_glrStat hσ X hs1 (Nat.le_add_right s r) ω).trans_lt
    (not_le.mp (hω (s + r) (Nat.le_add_right_of_le hs1) (Nat.lt_succ_self _)))

/-- Finite-horizon latency upper bound for `gsrStoppingTime` under mutually independent,
possibly non-identically distributed `σ ^ 2`-sub-Gaussian pre- and post-change observations. -/
theorem gsr_latency_le_subGaussian {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Measure Ω}
    [∀ ν, IsProbabilityMeasure (P ν)] {σ μ₀ μ₁ : ℝ} (hσ : 0 < σ) (hΔ : 0 < changeGap μ₀ μ₁)
    {T : ℕ} (hT : 1 ≤ T) {δ_F δ_D : ℝ} (hδF0 : 0 < δ_F) (hδF1 : δ_F < 1) (hδD0 : 0 < δ_D)
    (hδD1 : δ_D < 1) {m : ℕ} (hm : (8 * σ ^ 2 / changeGap μ₀ μ₁ ^ 2) * gsrThreshold T δ_F < m)
    {X : ℕ → Ω → ℝ} (hindep : ∀ ν, m + 1 ≤ ν → ν ≤ T → iIndepFun X (P ν))
    (hsubG₀ : ∀ ν, m + 1 ≤ ν → ν ≤ T → ∀ i ∈ Finset.Icc 1 (ν - 1),
      HasSubgaussianMGF (fun ω ↦ X i ω - μ₀) (Real.toNNReal (σ ^ 2)) (P ν))
    (hsubG₁ : ∀ ν, m + 1 ≤ ν → ν ≤ T → ∀ i ∈ Finset.Icc ν T,
      HasSubgaussianMGF (fun ω ↦ X i ω - μ₁) (Real.toNNReal (σ ^ 2)) (P ν)) :
    latency P (gsrStoppingTime σ X δ_F) T m δ_D ≤
      subGaussianLatencyBound σ (changeGap μ₀ μ₁) (gsrThreshold T δ_F) δ_F δ_D m := by
  refine latency_le_subGaussian_of_threshold hσ hΔ hT hδF0 hδD0 hδD1
    (fun _ hn ↦ gsrThreshold_pos hn hδF0 hδF1) (fun _ _ hn₁ hle ↦ gsrThreshold_mono hn₁ hle hδF0)
    (fun _ hn ↦ five_halves_log_le_gsrThreshold hn δ_F) (fun s r hs1 _ ω hω ↦ ?_)
    hm hindep hsubG₀ hsubG₁
  rw [gsrStoppingTime_def, le_sInf_crossing_iff] at hω
  exact (glrSplitStat_le_log_gsrStat hσ X hs1 (Nat.le_add_right s r) ω).trans_lt
    (not_le.mp (hω (s + r) (Nat.le_add_right_of_le hs1) (Nat.lt_succ_self _)))

/-! ### Section 4: Canonical Density-Model False Alarm and Latency Bounds -/

private lemma hasSubgaussianMGF_obsCoord_of_hasLaw {P : Measure (ℕ → ℝ)} {Q : Measure ℝ}
    {μ : ℝ} {c : ℝ≥0} {i : ℕ} (hlaw : HasLaw (obsCoord (𝓧 := ℝ) i) Q P)
    (hsubG : HasSubgaussianMGF (fun x ↦ x - μ) c Q) :
    HasSubgaussianMGF (fun ω ↦ obsCoord i ω - μ) c P :=
  HasSubgaussianMGF.of_map (X := fun x ↦ x - μ) hlaw.aemeasurable (hlaw.map_eq.symm ▸ hsubG)

private lemma subG₀_probChange {lam : Measure ℝ} {f₀ f₁ : ℝ → ℝ}
    (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁) {μ₀ : ℝ} {c : ℝ≥0}
    (hsubG₀ : HasSubgaussianMGF (fun x ↦ x - μ₀) c (densityMeasure lam f₀)) {ν i : ℕ}
    (hiν : i < ν) : HasSubgaussianMGF (fun ω ↦ obsCoord (𝓧 := ℝ) i ω - μ₀) c
      (probChange lam f₀ f₁ ν) :=
  hasSubgaussianMGF_obsCoord_of_hasLaw (hasLaw_obsCoord_probChange_of_lt hf₀ hf₁ hiν) hsubG₀

private lemma subG₁_probChange {lam : Measure ℝ} {f₀ f₁ : ℝ → ℝ}
    (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁) {μ₁ : ℝ} {c : ℝ≥0}
    (hsubG₁ : HasSubgaussianMGF (fun x ↦ x - μ₁) c (densityMeasure lam f₁)) {ν i : ℕ}
    (hνi : ν ≤ i) : HasSubgaussianMGF (fun ω ↦ obsCoord (𝓧 := ℝ) i ω - μ₁) c
      (probChange lam f₀ f₁ ν) :=
  hasSubgaussianMGF_obsCoord_of_hasLaw (hasLaw_obsCoord_probChange_of_ge hf₀ hf₁ hνi) hsubG₁

/-- False-alarm probability bound `ℙ_∞(τ_GLR ≤ T) ≤ δ_F` on `(ℕ → ℝ, probInfty lam f₀)`. -/
theorem glr_false_alarm_le {lam : Measure ℝ} {f₀ : ℝ → ℝ} (hf₀ : IsPositiveDensity lam f₀)
    {σ μ₀ δ_F : ℝ} (hσ : 0 < σ) (hδF0 : 0 < δ_F) (hδF1 : δ_F < 1)
    (hsubG₀ : HasSubgaussianMGF (fun x ↦ x - μ₀) (Real.toNNReal (σ ^ 2)) (densityMeasure lam f₀))
    (T : ℕ) :
    falseAlarmProb (probInfty lam f₀) (glrStoppingTime σ (obsCoord (𝓧 := ℝ)) δ_F) T ≤ δ_F := by
  have := hf₀.isProbabilityMeasure_probInfty; rw [falseAlarmProb_apply]
  exact glr_false_alarm_le_subGaussian hσ μ₀ hδF0 hδF1 T (iIndepFun_obsCoord_probInfty hf₀)
    (fun i _ ↦ hasSubgaussianMGF_obsCoord_of_hasLaw (hasLaw_obsCoord_probInfty hf₀ i) hsubG₀)

/-- False-alarm probability bound `ℙ_∞(τ_GSR ≤ T) ≤ δ_F` on `(ℕ → ℝ, probInfty lam f₀)`. -/
theorem gsr_false_alarm_le {lam : Measure ℝ} {f₀ : ℝ → ℝ} (hf₀ : IsPositiveDensity lam f₀)
    {σ μ₀ δ_F : ℝ} (hσ : 0 < σ) (hδF0 : 0 < δ_F) (hδF1 : δ_F < 1)
    (hsubG₀ : HasSubgaussianMGF (fun x ↦ x - μ₀) (Real.toNNReal (σ ^ 2)) (densityMeasure lam f₀))
    (T : ℕ) :
    falseAlarmProb (probInfty lam f₀) (gsrStoppingTime σ (obsCoord (𝓧 := ℝ)) δ_F) T ≤ δ_F := by
  have := hf₀.isProbabilityMeasure_probInfty; rw [falseAlarmProb_apply]
  exact gsr_false_alarm_le_subGaussian hσ μ₀ hδF0 hδF1 T (iIndepFun_obsCoord_probInfty hf₀)
    (fun i _ ↦ hasSubgaussianMGF_obsCoord_of_hasLaw (hasLaw_obsCoord_probInfty hf₀ i) hsubG₀)

/-- Finite-horizon latency bound for `glrStoppingTime` on `probChange lam f₀ f₁`. -/
theorem glr_latency_le {lam : Measure ℝ} {f₀ f₁ : ℝ → ℝ} (hf₀ : IsPositiveDensity lam f₀)
    (hf₁ : IsPositiveDensity lam f₁) {σ μ₀ μ₁ : ℝ} (hσ : 0 < σ) (hΔ : 0 < changeGap μ₀ μ₁)
    {T : ℕ} (hT : 1 ≤ T) {δ_F δ_D : ℝ} (hδF0 : 0 < δ_F) (hδF1 : δ_F < 1) (hδD0 : 0 < δ_D)
    (hδD1 : δ_D < 1)
    (hsubG₀ : HasSubgaussianMGF (fun x ↦ x - μ₀) (Real.toNNReal (σ ^ 2)) (densityMeasure lam f₀))
    (hsubG₁ : HasSubgaussianMGF (fun x ↦ x - μ₁) (Real.toNNReal (σ ^ 2)) (densityMeasure lam f₁))
    {m : ℕ} (hm : (8 * σ ^ 2 / changeGap μ₀ μ₁ ^ 2) * glrThreshold T δ_F < (m : ℝ)) :
    latency (probChange lam f₀ f₁) (glrStoppingTime σ (obsCoord (𝓧 := ℝ)) δ_F) T m δ_D ≤
      subGaussianLatencyBound σ (changeGap μ₀ μ₁) (glrThreshold T δ_F) δ_F δ_D m := by
  have := hf₀.isProbabilityMeasure_probChange hf₁
  exact glr_latency_le_subGaussian hσ hΔ hT hδF0 hδF1 hδD0 hδD1 hm
    (fun ν _ _ ↦ iIndepFun_obsCoord_probChange hf₀ hf₁ ν)
    (fun _ _ _ _ h ↦ subG₀_probChange hf₀ hf₁ hsubG₀ (by have := (Finset.mem_Icc.mp h).2; omega))
    (fun _ _ _ _ h ↦ subG₁_probChange hf₀ hf₁ hsubG₁ (Finset.mem_Icc.mp h).1)

/-- Finite-horizon latency bound for `gsrStoppingTime` on `probChange lam f₀ f₁`. -/
theorem gsr_latency_le {lam : Measure ℝ} {f₀ f₁ : ℝ → ℝ} (hf₀ : IsPositiveDensity lam f₀)
    (hf₁ : IsPositiveDensity lam f₁) {σ μ₀ μ₁ : ℝ} (hσ : 0 < σ) (hΔ : 0 < changeGap μ₀ μ₁)
    {T : ℕ} (hT : 1 ≤ T) {δ_F δ_D : ℝ} (hδF0 : 0 < δ_F) (hδF1 : δ_F < 1) (hδD0 : 0 < δ_D)
    (hδD1 : δ_D < 1)
    (hsubG₀ : HasSubgaussianMGF (fun x ↦ x - μ₀) (Real.toNNReal (σ ^ 2)) (densityMeasure lam f₀))
    (hsubG₁ : HasSubgaussianMGF (fun x ↦ x - μ₁) (Real.toNNReal (σ ^ 2)) (densityMeasure lam f₁))
    {m : ℕ} (hm : (8 * σ ^ 2 / changeGap μ₀ μ₁ ^ 2) * gsrThreshold T δ_F < (m : ℝ)) :
    latency (probChange lam f₀ f₁) (gsrStoppingTime σ (obsCoord (𝓧 := ℝ)) δ_F) T m δ_D ≤
      subGaussianLatencyBound σ (changeGap μ₀ μ₁) (gsrThreshold T δ_F) δ_F δ_D m := by
  have := hf₀.isProbabilityMeasure_probChange hf₁
  exact gsr_latency_le_subGaussian hσ hΔ hT hδF0 hδF1 hδD0 hδD1 hm
    (fun ν _ _ ↦ iIndepFun_obsCoord_probChange hf₀ hf₁ ν)
    (fun _ _ _ _ h ↦ subG₀_probChange hf₀ hf₁ hsubG₀ (by have := (Finset.mem_Icc.mp h).2; omega))
    (fun _ _ _ _ h ↦ subG₁_probChange hf₀ hf₁ hsubG₁ (Finset.mem_Icc.mp h).1)

/-! ### Section 5: Pre-Change Window Sizing and `O(log T)` Order-Optimality -/

/-- Canonical logarithmic pre-change window `⌈(16 * σ ^ 2 / Δ ^ 2) * glrThreshold T δ_F⌉`. -/
noncomputable def glrPreChangeWindow (σ Δ : ℝ) (T : ℕ) (δ_F : ℝ) : ℕ :=
  Nat.ceil ((16 * σ ^ 2 / Δ ^ 2) * glrThreshold T δ_F)

/-- Definitional formula for `glrPreChangeWindow`. -/
theorem glrPreChangeWindow_def (σ Δ : ℝ) (T : ℕ) (δ_F : ℝ) :
    glrPreChangeWindow σ Δ T δ_F = Nat.ceil ((16 * σ ^ 2 / Δ ^ 2) * glrThreshold T δ_F) := by rfl

/-- Canonical logarithmic pre-change window `⌈(16 * σ ^ 2 / Δ ^ 2) * gsrThreshold T δ_F⌉`. -/
noncomputable def gsrPreChangeWindow (σ Δ : ℝ) (T : ℕ) (δ_F : ℝ) : ℕ :=
  Nat.ceil ((16 * σ ^ 2 / Δ ^ 2) * gsrThreshold T δ_F)

/-- Definitional formula for `gsrPreChangeWindow`. -/
theorem gsrPreChangeWindow_def (σ Δ : ℝ) (T : ℕ) (δ_F : ℝ) :
    gsrPreChangeWindow σ Δ T δ_F = Nat.ceil ((16 * σ ^ 2 / Δ ^ 2) * gsrThreshold T δ_F) := by rfl

/-- For fixed `δ_F > 0`, `glrThreshold T δ_F = O(log T)` as `T → ∞`. -/
theorem glrThreshold_isBigO_log {δ_F : ℝ} (hδF : 0 < δ_F) :
    (fun T : ℕ ↦ glrThreshold T δ_F) =O[Filter.atTop] (fun T : ℕ ↦ Real.log (T : ℝ)) := by
  let L₂ : ℝ := Real.log (2 : ℝ); have hL₂ : 0 < L₂ := Real.log_pos one_lt_two
  let A : ℝ := (5 / 2 : ℝ) * |Real.log (4 / δ_F)| + 11
  refine IsBigO.of_bound (39 / 4 + A / L₂) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with T hT
  have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlog_ge : L₂ ≤ Real.log (T : ℝ) := Real.log_le_log zero_lt_two hT2
  have hlog_nn : 0 ≤ Real.log (T : ℝ) := hL₂.le.trans hlog_ge
  have hterm1 : |Real.log (1 + Real.log (T : ℝ))| ≤ Real.log (T : ℝ) := by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + Real.log (T : ℝ))]
  have hterm2 : |Real.log (4 * (T : ℝ) ^ (3 / 2 : ℝ) / δ_F)| ≤
      |Real.log (4 / δ_F)| + (3 / 2 : ℝ) * Real.log (T : ℝ) := by
    rw [show 4 * (T : ℝ) ^ (3 / 2 : ℝ) / δ_F = (4 / δ_F) * (T : ℝ) ^ (3 / 2 : ℝ) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_rpow (by linarith)]
    exact (abs_add_le _ _).trans
      (by rw [abs_of_nonneg (by positivity : 0 ≤ (3 / 2 : ℝ) * Real.log (T : ℝ))])
  have hconst_le : A ≤ (A / L₂) * Real.log (T : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_ge (by dsimp [A]; positivity : 0 ≤ A / L₂)
    rwa [div_mul_cancel₀ _ hL₂.ne'] at hmul
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_nn, glrThreshold_def]
  have habs := (abs_add_le _ (11 : ℝ)).trans (add_le_add (abs_add_le
    (6 * Real.log (1 + Real.log (T : ℝ)))
    ((5 / 2 : ℝ) * Real.log (4 * (T : ℝ) ^ (3 / 2 : ℝ) / δ_F))) le_rfl)
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 11)] at habs
  dsimp only [A] at hconst_le ⊢; linarith

/-- For fixed `δ_F > 0`, `gsrThreshold T δ_F = O(log T)` as `T → ∞`. -/
theorem gsrThreshold_isBigO_log {δ_F : ℝ} (hδF : 0 < δ_F) :
    (fun T : ℕ ↦ gsrThreshold T δ_F) =O[Filter.atTop] (fun T : ℕ ↦ Real.log (T : ℝ)) := by
  rw [show (fun T : ℕ ↦ gsrThreshold T δ_F) =
    fun T : ℕ ↦ glrThreshold T δ_F + Real.log (T : ℝ) from funext fun T ↦ gsrThreshold_def T δ_F]
  exact (glrThreshold_isBigO_log hδF).add (isBigO_refl _ _)

private theorem eventually_subGaussianLatencyBound_le_window
    {σ Δ δ_F δ_D : ℝ} (hσ : 0 < σ) (hΔ : 0 < Δ) (hδF0 : 0 < δ_F) (hδF1 : δ_F < 1)
    {β : ℕ → ℝ} (hβ_lb : ∀ n : ℕ, 1 ≤ n →
      (5 / 2 : ℝ) * Real.log (4 * (n : ℝ) ^ (3 / 2 : ℝ) / δ_F) ≤ β n) :
    ∀ᶠ T : ℕ in Filter.atTop,
      (8 * σ ^ 2 / Δ ^ 2) * β T < (Nat.ceil ((16 * σ ^ 2 / Δ ^ 2) * β T) : ℝ) ∧
      subGaussianLatencyBound σ Δ (β T) δ_F δ_D (Nat.ceil ((16 * σ ^ 2 / Δ ^ 2) * β T)) ≤
        Nat.ceil ((16 * σ ^ 2 / Δ ^ 2) * β T) := by
  let C : ℝ := δ_F ^ (2 / 3 : ℝ) / ((2 : ℝ) ^ (16 / 15 : ℝ) * δ_D ^ (4 / 15 : ℝ))
  let κ : ℝ := (16 * σ ^ 2 / Δ ^ 2) * (5 / 2 : ℝ)
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  let K : ℝ := max 0 (C / (2 * κ))
  filter_upwards [Filter.eventually_ge_atTop (max 1 (Nat.ceil (Real.exp K)))] with T hT
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  have hlog_T : K ≤ Real.log (T : ℝ) := (Real.le_log_iff_exp_le hT_pos).mpr
    ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hT))
  have hrpow_ge : (T : ℝ) ≤ (T : ℝ) ^ (3 / 2 : ℝ) := (Real.rpow_one (T : ℝ)).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hT1) (by norm_num))
  have hlog_Q : K ≤ Real.log (4 * (T : ℝ) ^ (3 / 2 : ℝ) / δ_F) :=
    hlog_T.trans (Real.log_le_log hT_pos (by rw [le_div_iff₀ hδF0]; nlinarith))
  have hβ_pos : 0 < β T := by
    have hrpow1 : (1 : ℝ) ≤ (T : ℝ) ^ (3 / 2 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hT1) (by norm_num)
    exact lt_of_lt_of_le
      (mul_pos (by norm_num) (Real.log_pos (by rw [one_lt_div hδF0]; linarith))) (hβ_lb T hT1)
  set m : ℕ := Nat.ceil ((16 * σ ^ 2 / Δ ^ 2) * β T)
  have hm_ge16 : (16 * σ ^ 2 / Δ ^ 2) * β T ≤ (m : ℝ) := Nat.le_ceil _
  refine ⟨(mul_lt_mul_of_pos_right ((div_lt_div_iff_of_pos_right (sq_pos_of_pos hΔ)).mpr
    (by nlinarith [sq_pos_of_pos hσ])) hβ_pos).trans_le hm_ge16, ?_⟩
  rw [subGaussianLatencyBound_def, Nat.ceil_le]; refine max_le ?_ ?_
  · have hΔ2_pos : 0 < Δ ^ 2 := sq_pos_of_pos hΔ
    have h16 : 16 * σ ^ 2 * β T ≤ Δ ^ 2 * (m : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hm_ge16 hΔ2_pos.le
      have hne := hΔ2_pos.ne'
      rwa [show Δ ^ 2 * ((16 * σ ^ 2 / Δ ^ 2) * β T) = 16 * σ ^ 2 * β T by field_simp] at h
    have h8_pos : 0 < 8 * σ ^ 2 * β T := by positivity
    rw [div_le_iff₀ (by linarith)]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
  · have hm_ge_κK : κ * K ≤ (m : ℝ) := (mul_le_mul_of_nonneg_left hlog_Q hκ_pos.le).trans
      (by rw [show κ * Real.log (4 * (T : ℝ) ^ (3 / 2 : ℝ) / δ_F) = (16 * σ ^ 2 / Δ ^ 2) *
            ((5 / 2 : ℝ) * Real.log (4 * (T : ℝ) ^ (3 / 2 : ℝ) / δ_F)) by dsimp [κ]; ring]
          exact (mul_le_mul_of_nonneg_left (hβ_lb T hT1) (by positivity)).trans hm_ge16)
    have hCK := (div_le_iff₀ (by positivity : 0 < 2 * κ)).mp (le_max_right 0 (C / (2 * κ)))
    dsimp only [K] at hm_ge_κK; linarith

private lemma nat_eventually_le_ceil_isBigO_log {f : ℕ → ℕ} {a : ℝ} (ha : 0 ≤ a) {β : ℕ → ℝ}
    (hf : ∀ᶠ T : ℕ in Filter.atTop, f T ≤ Nat.ceil (a * β T))
    (hβ_nn : ∀ᶠ T : ℕ in Filter.atTop, 0 ≤ β T)
    (hβ : β =O[Filter.atTop] (fun T : ℕ ↦ Real.log (T : ℝ))) :
    (fun T : ℕ ↦ (f T : ℝ)) =O[Filter.atTop] (fun T : ℕ ↦ Real.log (T : ℝ)) := by
  obtain ⟨c, hc⟩ := hβ.bound
  let L₂ : ℝ := Real.log (2 : ℝ); have hL₂ : 0 < L₂ := Real.log_pos one_lt_two
  refine IsBigO.of_bound (a * |c| + 1 / L₂) ?_
  filter_upwards [Filter.eventually_ge_atTop 2, hf, hβ_nn, hc] with T hT hfT hnn hbound
  have hlog_ge : L₂ ≤ Real.log (T : ℝ) := Real.log_le_log zero_lt_two (by exact_mod_cast hT)
  have hlog_nn : 0 ≤ Real.log (T : ℝ) := hL₂.le.trans hlog_ge
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs, abs_of_nonneg hlog_nn] at hbound
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg hlog_nn]
  have hf_le : (f T : ℝ) ≤ a * β T + 1 :=
    (show (f T : ℝ) ≤ (Nat.ceil (a * β T) : ℝ) by exact_mod_cast hfT).trans
      (Nat.ceil_lt_add_one (mul_nonneg ha hnn)).le
  have hβ_le := mul_le_mul_of_nonneg_left
    (hbound.trans (mul_le_mul_of_nonneg_right (le_abs_self c) hlog_nn)) ha
  linarith [(by rwa [one_div_mul_eq_div, one_le_div hL₂] : (1 : ℝ) ≤ (1 / L₂) * Real.log (T : ℝ))]

/-- For fixed `0 < δ_F < 1`, `glrPreChangeWindow σ Δ T δ_F` grows as `O(log T)`. -/
theorem glrPreChangeWindow_isBigO_log (σ Δ : ℝ) {δ_F : ℝ} (hδF0 : 0 < δ_F) (hδF1 : δ_F < 1) :
    (fun T : ℕ ↦ (glrPreChangeWindow σ Δ T δ_F : ℝ)) =O[Filter.atTop]
      (fun T : ℕ ↦ Real.log (T : ℝ)) :=
  nat_eventually_le_ceil_isBigO_log (a := 16 * σ ^ 2 / Δ ^ 2) (by positivity)
    (Filter.Eventually.of_forall fun _ ↦ (glrPreChangeWindow_def _ _ _ _).le)
    ((Filter.eventually_ge_atTop 1).mono fun _ hT ↦ (glrThreshold_pos hT hδF0 hδF1).le)
    (glrThreshold_isBigO_log hδF0)

/-- For fixed `0 < δ_F < 1`, `gsrPreChangeWindow σ Δ T δ_F` grows as `O(log T)`. -/
theorem gsrPreChangeWindow_isBigO_log (σ Δ : ℝ) {δ_F : ℝ} (hδF0 : 0 < δ_F) (hδF1 : δ_F < 1) :
    (fun T : ℕ ↦ (gsrPreChangeWindow σ Δ T δ_F : ℝ)) =O[Filter.atTop]
      (fun T : ℕ ↦ Real.log (T : ℝ)) :=
  nat_eventually_le_ceil_isBigO_log (a := 16 * σ ^ 2 / Δ ^ 2) (by positivity)
    (Filter.Eventually.of_forall fun _ ↦ (gsrPreChangeWindow_def _ _ _ _).le)
    ((Filter.eventually_ge_atTop 1).mono fun _ hT ↦ (gsrThreshold_pos hT hδF0 hδF1).le)
    (gsrThreshold_isBigO_log hδF0)

/-- Eventual explicit upper bound `latency ≤ glrPreChangeWindow` in the non-i.i.d. model. -/
theorem eventually_glr_latency_le_preChangeWindow_subGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Measure Ω} [∀ ν, IsProbabilityMeasure (P ν)] {σ μ₀ μ₁ δ_F δ_D : ℝ} (hσ : 0 < σ)
    (hΔ : 0 < changeGap μ₀ μ₁) (hδF0 : 0 < δ_F) (hδF1 : δ_F < 1) (hδD0 : 0 < δ_D)
    (hδD1 : δ_D < 1) {X : ℕ → Ω → ℝ} (hindep : ∀ ν, 1 ≤ ν → iIndepFun X (P ν))
    (hsubG₀ : ∀ ν i, 1 ≤ i → i < ν →
      HasSubgaussianMGF (fun ω ↦ X i ω - μ₀) (Real.toNNReal (σ ^ 2)) (P ν))
    (hsubG₁ : ∀ ν i, 1 ≤ ν → ν ≤ i →
      HasSubgaussianMGF (fun ω ↦ X i ω - μ₁) (Real.toNNReal (σ ^ 2)) (P ν)) :
    ∀ᶠ T : ℕ in Filter.atTop,
      latency P (glrStoppingTime σ X δ_F) T (glrPreChangeWindow σ (changeGap μ₀ μ₁) T δ_F) δ_D ≤
        glrPreChangeWindow σ (changeGap μ₀ μ₁) T δ_F := by
  filter_upwards [Filter.eventually_ge_atTop 1,
    eventually_subGaussianLatencyBound_le_window (δ_D := δ_D) hσ hΔ hδF0 hδF1
      (fun _ hn ↦ five_halves_log_le_glrThreshold hn δ_F)] with T hT ⟨hm, hbound⟩
  rw [← glrPreChangeWindow_def] at hm hbound
  exact (glr_latency_le_subGaussian hσ hΔ hT hδF0 hδF1 hδD0 hδD1 hm
    (fun ν hν_lo _ ↦ hindep ν (by omega))
    (fun ν _ _ i hi ↦ hsubG₀ ν i (Finset.mem_Icc.mp hi).1
      (by have := (Finset.mem_Icc.mp hi).2; omega))
    (fun ν hν_lo _ i hi ↦ hsubG₁ ν i (by omega) (Finset.mem_Icc.mp hi).1)).trans hbound

/-- Eventual explicit upper bound `latency ≤ gsrPreChangeWindow` in the non-i.i.d. model. -/
theorem eventually_gsr_latency_le_preChangeWindow_subGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Measure Ω} [∀ ν, IsProbabilityMeasure (P ν)] {σ μ₀ μ₁ δ_F δ_D : ℝ} (hσ : 0 < σ)
    (hΔ : 0 < changeGap μ₀ μ₁) (hδF0 : 0 < δ_F) (hδF1 : δ_F < 1) (hδD0 : 0 < δ_D)
    (hδD1 : δ_D < 1) {X : ℕ → Ω → ℝ} (hindep : ∀ ν, 1 ≤ ν → iIndepFun X (P ν))
    (hsubG₀ : ∀ ν i, 1 ≤ i → i < ν →
      HasSubgaussianMGF (fun ω ↦ X i ω - μ₀) (Real.toNNReal (σ ^ 2)) (P ν))
    (hsubG₁ : ∀ ν i, 1 ≤ ν → ν ≤ i →
      HasSubgaussianMGF (fun ω ↦ X i ω - μ₁) (Real.toNNReal (σ ^ 2)) (P ν)) :
    ∀ᶠ T : ℕ in Filter.atTop,
      latency P (gsrStoppingTime σ X δ_F) T (gsrPreChangeWindow σ (changeGap μ₀ μ₁) T δ_F) δ_D ≤
        gsrPreChangeWindow σ (changeGap μ₀ μ₁) T δ_F := by
  filter_upwards [Filter.eventually_ge_atTop 1,
    eventually_subGaussianLatencyBound_le_window (δ_D := δ_D) hσ hΔ hδF0 hδF1
      (fun _ hn ↦ five_halves_log_le_gsrThreshold hn δ_F)] with T hT ⟨hm, hbound⟩
  rw [← gsrPreChangeWindow_def] at hm hbound
  exact (gsr_latency_le_subGaussian hσ hΔ hT hδF0 hδF1 hδD0 hδD1 hm
    (fun ν hν_lo _ ↦ hindep ν (by omega))
    (fun ν _ _ i hi ↦ hsubG₀ ν i (Finset.mem_Icc.mp hi).1
      (by have := (Finset.mem_Icc.mp hi).2; omega))
    (fun ν hν_lo _ i hi ↦ hsubG₁ ν i (by omega) (Finset.mem_Icc.mp hi).1)).trans hbound

/-- Asymptotic `O(log T)` latency bound for `glrStoppingTime` in the non-i.i.d. model. -/
theorem corollary_glr_latency_isBigO_log_subGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Measure Ω} [∀ ν, IsProbabilityMeasure (P ν)] {σ μ₀ μ₁ δ_F δ_D : ℝ} (hσ : 0 < σ)
    (hΔ : 0 < changeGap μ₀ μ₁) (hδF0 : 0 < δ_F) (hδF1 : δ_F < 1) (hδD0 : 0 < δ_D)
    (hδD1 : δ_D < 1) {X : ℕ → Ω → ℝ} (hindep : ∀ ν, 1 ≤ ν → iIndepFun X (P ν))
    (hsubG₀ : ∀ ν i, 1 ≤ i → i < ν →
      HasSubgaussianMGF (fun ω ↦ X i ω - μ₀) (Real.toNNReal (σ ^ 2)) (P ν))
    (hsubG₁ : ∀ ν i, 1 ≤ ν → ν ≤ i →
      HasSubgaussianMGF (fun ω ↦ X i ω - μ₁) (Real.toNNReal (σ ^ 2)) (P ν)) :
    (fun T : ℕ ↦ (latency P (glrStoppingTime σ X δ_F) T
        (glrPreChangeWindow σ (changeGap μ₀ μ₁) T δ_F) δ_D : ℝ))
      =O[Filter.atTop] (fun T : ℕ ↦ Real.log (T : ℝ)) :=
  nat_eventually_le_ceil_isBigO_log (a := 16 * σ ^ 2 / changeGap μ₀ μ₁ ^ 2) (by positivity)
    ((eventually_glr_latency_le_preChangeWindow_subGaussian hσ hΔ hδF0 hδF1 hδD0 hδD1 hindep
      hsubG₀ hsubG₁).mono fun T hT ↦ by rwa [glrPreChangeWindow_def] at hT)
    ((Filter.eventually_ge_atTop 1).mono fun _ hT ↦ (glrThreshold_pos hT hδF0 hδF1).le)
    (glrThreshold_isBigO_log hδF0)

/-- Asymptotic `O(log T)` latency bound for `gsrStoppingTime` in the non-i.i.d. model. -/
theorem corollary_gsr_latency_isBigO_log_subGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Measure Ω} [∀ ν, IsProbabilityMeasure (P ν)] {σ μ₀ μ₁ δ_F δ_D : ℝ} (hσ : 0 < σ)
    (hΔ : 0 < changeGap μ₀ μ₁) (hδF0 : 0 < δ_F) (hδF1 : δ_F < 1) (hδD0 : 0 < δ_D)
    (hδD1 : δ_D < 1) {X : ℕ → Ω → ℝ} (hindep : ∀ ν, 1 ≤ ν → iIndepFun X (P ν))
    (hsubG₀ : ∀ ν i, 1 ≤ i → i < ν →
      HasSubgaussianMGF (fun ω ↦ X i ω - μ₀) (Real.toNNReal (σ ^ 2)) (P ν))
    (hsubG₁ : ∀ ν i, 1 ≤ ν → ν ≤ i →
      HasSubgaussianMGF (fun ω ↦ X i ω - μ₁) (Real.toNNReal (σ ^ 2)) (P ν)) :
    (fun T : ℕ ↦ (latency P (gsrStoppingTime σ X δ_F) T
        (gsrPreChangeWindow σ (changeGap μ₀ μ₁) T δ_F) δ_D : ℝ))
      =O[Filter.atTop] (fun T : ℕ ↦ Real.log (T : ℝ)) :=
  nat_eventually_le_ceil_isBigO_log (a := 16 * σ ^ 2 / changeGap μ₀ μ₁ ^ 2) (by positivity)
    ((eventually_gsr_latency_le_preChangeWindow_subGaussian hσ hΔ hδF0 hδF1 hδD0 hδD1 hindep
      hsubG₀ hsubG₁).mono fun T hT ↦ by rwa [gsrPreChangeWindow_def] at hT)
    ((Filter.eventually_ge_atTop 1).mono fun _ hT ↦ (gsrThreshold_pos hT hδF0 hδF1).le)
    (gsrThreshold_isBigO_log hδF0)

/-- Eventual explicit upper bound `latency ≤ glrPreChangeWindow` on `probChange lam f₀ f₁`. -/
theorem eventually_glr_latency_le_preChangeWindow {lam : Measure ℝ} {f₀ f₁ : ℝ → ℝ}
    (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁) {σ μ₀ μ₁ δ_F δ_D : ℝ}
    (hσ : 0 < σ) (hΔ : 0 < changeGap μ₀ μ₁) (hδF0 : 0 < δ_F) (hδF1 : δ_F < 1)
    (hδD0 : 0 < δ_D) (hδD1 : δ_D < 1)
    (hsubG₀ : HasSubgaussianMGF (fun x ↦ x - μ₀) (Real.toNNReal (σ ^ 2)) (densityMeasure lam f₀))
    (hsubG₁ : HasSubgaussianMGF (fun x ↦ x - μ₁) (Real.toNNReal (σ ^ 2)) (densityMeasure lam f₁))
    : ∀ᶠ T : ℕ in Filter.atTop,
      latency (probChange lam f₀ f₁) (glrStoppingTime σ (obsCoord (𝓧 := ℝ)) δ_F) T
        (glrPreChangeWindow σ (changeGap μ₀ μ₁) T δ_F) δ_D ≤
          glrPreChangeWindow σ (changeGap μ₀ μ₁) T δ_F := by
  have := hf₀.isProbabilityMeasure_probChange hf₁
  exact eventually_glr_latency_le_preChangeWindow_subGaussian hσ hΔ hδF0 hδF1 hδD0 hδD1
    (fun ν _ ↦ iIndepFun_obsCoord_probChange hf₀ hf₁ ν)
    (fun _ _ _ h ↦ subG₀_probChange hf₀ hf₁ hsubG₀ h)
    (fun _ _ _ h ↦ subG₁_probChange hf₀ hf₁ hsubG₁ h)

/-- Eventual explicit upper bound `latency ≤ gsrPreChangeWindow` on `probChange lam f₀ f₁`. -/
theorem eventually_gsr_latency_le_preChangeWindow {lam : Measure ℝ} {f₀ f₁ : ℝ → ℝ}
    (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁) {σ μ₀ μ₁ δ_F δ_D : ℝ}
    (hσ : 0 < σ) (hΔ : 0 < changeGap μ₀ μ₁) (hδF0 : 0 < δ_F) (hδF1 : δ_F < 1)
    (hδD0 : 0 < δ_D) (hδD1 : δ_D < 1)
    (hsubG₀ : HasSubgaussianMGF (fun x ↦ x - μ₀) (Real.toNNReal (σ ^ 2)) (densityMeasure lam f₀))
    (hsubG₁ : HasSubgaussianMGF (fun x ↦ x - μ₁) (Real.toNNReal (σ ^ 2)) (densityMeasure lam f₁))
    : ∀ᶠ T : ℕ in Filter.atTop,
      latency (probChange lam f₀ f₁) (gsrStoppingTime σ (obsCoord (𝓧 := ℝ)) δ_F) T
        (gsrPreChangeWindow σ (changeGap μ₀ μ₁) T δ_F) δ_D ≤
          gsrPreChangeWindow σ (changeGap μ₀ μ₁) T δ_F := by
  have := hf₀.isProbabilityMeasure_probChange hf₁
  exact eventually_gsr_latency_le_preChangeWindow_subGaussian hσ hΔ hδF0 hδF1 hδD0 hδD1
    (fun ν _ ↦ iIndepFun_obsCoord_probChange hf₀ hf₁ ν)
    (fun _ _ _ h ↦ subG₀_probChange hf₀ hf₁ hsubG₀ h)
    (fun _ _ _ h ↦ subG₁_probChange hf₀ hf₁ hsubG₁ h)

/-- Asymptotic `O(log T)` order-optimality of the GLR procedure on `probChange lam f₀ f₁`. -/
theorem corollary_glr_latency_isBigO_log {lam : Measure ℝ} {f₀ f₁ : ℝ → ℝ}
    (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁) {σ μ₀ μ₁ δ_F δ_D : ℝ}
    (hσ : 0 < σ) (hΔ : 0 < changeGap μ₀ μ₁) (hδF0 : 0 < δ_F) (hδF1 : δ_F < 1)
    (hδD0 : 0 < δ_D) (hδD1 : δ_D < 1)
    (hsubG₀ : HasSubgaussianMGF (fun x ↦ x - μ₀) (Real.toNNReal (σ ^ 2)) (densityMeasure lam f₀))
    (hsubG₁ : HasSubgaussianMGF (fun x ↦ x - μ₁) (Real.toNNReal (σ ^ 2)) (densityMeasure lam f₁))
    : (fun T : ℕ ↦ (latency (probChange lam f₀ f₁) (glrStoppingTime σ (obsCoord (𝓧 := ℝ)) δ_F) T
        (glrPreChangeWindow σ (changeGap μ₀ μ₁) T δ_F) δ_D : ℝ))
      =O[Filter.atTop] (fun T : ℕ ↦ Real.log (T : ℝ)) := by
  have := hf₀.isProbabilityMeasure_probChange hf₁
  exact corollary_glr_latency_isBigO_log_subGaussian hσ hΔ hδF0 hδF1 hδD0 hδD1
    (fun ν _ ↦ iIndepFun_obsCoord_probChange hf₀ hf₁ ν)
    (fun _ _ _ h ↦ subG₀_probChange hf₀ hf₁ hsubG₀ h)
    (fun _ _ _ h ↦ subG₁_probChange hf₀ hf₁ hsubG₁ h)

/-- Asymptotic `O(log T)` order-optimality of the GSR procedure on `probChange lam f₀ f₁`. -/
theorem corollary_gsr_latency_isBigO_log {lam : Measure ℝ} {f₀ f₁ : ℝ → ℝ}
    (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁) {σ μ₀ μ₁ δ_F δ_D : ℝ}
    (hσ : 0 < σ) (hΔ : 0 < changeGap μ₀ μ₁) (hδF0 : 0 < δ_F) (hδF1 : δ_F < 1)
    (hδD0 : 0 < δ_D) (hδD1 : δ_D < 1)
    (hsubG₀ : HasSubgaussianMGF (fun x ↦ x - μ₀) (Real.toNNReal (σ ^ 2)) (densityMeasure lam f₀))
    (hsubG₁ : HasSubgaussianMGF (fun x ↦ x - μ₁) (Real.toNNReal (σ ^ 2)) (densityMeasure lam f₁))
    : (fun T : ℕ ↦ (latency (probChange lam f₀ f₁) (gsrStoppingTime σ (obsCoord (𝓧 := ℝ)) δ_F) T
        (gsrPreChangeWindow σ (changeGap μ₀ μ₁) T δ_F) δ_D : ℝ))
      =O[Filter.atTop] (fun T : ℕ ↦ Real.log (T : ℝ)) := by
  have := hf₀.isProbabilityMeasure_probChange hf₁
  exact corollary_gsr_latency_isBigO_log_subGaussian hσ hΔ hδF0 hδF1 hδD0 hδD1
    (fun ν _ ↦ iIndepFun_obsCoord_probChange hf₀ hf₁ ν)
    (fun _ _ _ h ↦ subG₀_probChange hf₀ hf₁ hsubG₀ h)
    (fun _ _ _ h ↦ subG₁_probChange hf₀ hf₁ hsubG₁ h)

end Papers.arxiv_2511_12803
