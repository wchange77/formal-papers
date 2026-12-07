module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuelin Yang, Baihe Huang, Yilong Hou, Guido
   Imbens, Michael I. Jordan, "PICPIs: Prediction-Interval-Conditional Prediction Intervals",
   arXiv:2609.25388 (v2), https://arxiv.org/abs/2609.25388. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ConditionalExpectation
public import Papers.arxiv_2609_25388.PopulationValidity
public import Papers.arxiv_2609_25388.PartitionRegularity

/-!
# Finite-Sample Width and Consistency of PICPIs

This module formalizes the main finite-sample width and consistency theorem (Theorem 3.2,
Appendix A) and the logarithmic upper bound (Eq. (7)) of `arXiv:2609.25388v2`:

- **Width guarantee (Theorem 3.2)**: `widthBoundSharp` and `consistency_prediction` prove that for
  `K = max 1 ⌊1 / (4 ε₁)⌋`, `δ, δ₁ > 0`, and `n ≥ (1 / √2) λ⁻¹ log(3 n / δ)`, with probability at
  least `1 - δ` over the calibration sample, `calibrationPopulationBoundary` covers at least
  `1 - δ₁` of the test prediction mass using intervals of width at most
  `widthBoundSharp lam ε δ δ₁ n`.
- **Logarithmic form (Eq. (7))**: `consistency_prediction_log_form` and
  `consistency_prediction_log` derive the explicit
  `896 * log(1 / δ₁) * ((log(n / δ) / (λ n))^(1/3) + ε / δ₁)` bound for `δ, δ₁ ∈ (0, 1 / 2]`.

## Main declarations

- `Papers.arxiv_2609_25388.statMargin`, `Papers.arxiv_2609_25388.consistencyEpsilon`,
  `Papers.arxiv_2609_25388.consistencyGridSize`: discretization and margin parameters.
- `Papers.arxiv_2609_25388.widthBoundSharp`: explicit width bound from the Appendix A proof of
  Theorem 3.2.
- `Papers.arxiv_2609_25388.consistency_prediction`: main finite-sample width guarantee.
- `Papers.arxiv_2609_25388.consistency_prediction_log_form`,
  `Papers.arxiv_2609_25388.consistency_prediction_log`: logarithmic width bound for
  `δ, δ₁ ≤ 1 / 2`.

## Source correspondence

- `sections/4-consistency.tex` &
  `sections/proofs/proofs_4-consistency/proof_thm_consistency_prediction.tex`:
  Theorem 3.2 and Eq. (7).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Finset
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2609_25388

section Consistency

/-- Statistical margin parameter `ε_stat = 2 (2 log(3 n / δ) / (λ n))^(1 / 3)` in
Appendix `\label{proof:thm:consistency-prediction}`. -/
def statMargin (lam δ : ℝ) (n : ℕ) : ℝ :=
  2 * (2 * Real.log (3 * (n : ℝ) / δ) / (lam * (n : ℝ))) ^ (1 / 3 : ℝ)

lemma statMargin_def (lam δ : ℝ) (n : ℕ) :
    statMargin lam δ n = 2 * (2 * Real.log (3 * (n : ℝ) / δ) / (lam * (n : ℝ))) ^ (1 / 3 : ℝ) :=
  rfl

/-- Total target margin `ε₁ = statMargin lam δ n + 4 ε / δ₁` in
Appendix `\label{proof:thm:consistency-prediction}`. -/
def consistencyEpsilon (lam ε δ δ₁ : ℝ) (n : ℕ) : ℝ :=
  statMargin lam δ n + 4 * ε / δ₁

lemma consistencyEpsilon_def (lam ε δ δ₁ : ℝ) (n : ℕ) :
    consistencyEpsilon lam ε δ δ₁ n = statMargin lam δ n + 4 * ε / δ₁ := rfl

/-- Discretization resolution `K = max 1 ⌊1 / (4 ε₁)⌋` in
Appendix `\label{proof:thm:consistency-prediction}`. -/
def consistencyGridSize (lam ε δ δ₁ : ℝ) (n : ℕ) : ℕ :=
  max 1 (Nat.floor (1 / (4 * consistencyEpsilon lam ε δ δ₁ n)))

lemma consistencyGridSize_def (lam ε δ δ₁ : ℝ) (n : ℕ) :
    consistencyGridSize lam ε δ δ₁ n =
      max 1 (Nat.floor (1 / (4 * consistencyEpsilon lam ε δ δ₁ n))) := rfl

/-- Explicit finite-sample interval width upper bound
`56 log(6 / δ₁) (2 (2 log(3 n / δ) / (λ n))^(1/3) + 4 ε / δ₁)` from
Appendix `\label{proof:thm:consistency-prediction}`. -/
def widthBoundSharp (lam ε δ δ₁ : ℝ) (n : ℕ) : ℝ :=
  56 * Real.log (6 / δ₁) * consistencyEpsilon lam ε δ δ₁ n

lemma widthBoundSharp_def (lam ε δ δ₁ : ℝ) (n : ℕ) :
    widthBoundSharp lam ε δ δ₁ n = 56 * Real.log (6 / δ₁) * consistencyEpsilon lam ε δ δ₁ n := rfl

private lemma rpow_one_third_cube {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hx]
  norm_num

private lemma one_le_log_three_mul_div {δ : ℝ} {n : ℕ}
    (hn : 0 < n) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) :
    1 ≤ Real.log (3 * (n : ℝ) / δ) := by
  have h3_le : Real.exp 1 ≤ 3 * (n : ℝ) / δ := by
    have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h3 : (3 : ℝ) ≤ 3 * (n : ℝ) / δ := by
      rw [le_div_iff₀ hδ_pos]
      have h1n : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      nlinarith
    exact h1.trans h3
  have hlog := Real.log_le_log (Real.exp_pos 1) h3_le
  rwa [Real.log_exp] at hlog

private lemma statMargin_pos {lam δ : ℝ} {n : ℕ} (hn : 0 < n) (hlam : 0 < lam)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) :
    0 < statMargin lam δ n := by
  rw [statMargin_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog : 0 < Real.log (3 * (n : ℝ) / δ) := by
    linarith [one_le_log_three_mul_div hn hδ_pos hδ_le]
  have hq : 0 < 2 * Real.log (3 * (n : ℝ) / δ) / (lam * (n : ℝ)) := by positivity
  have hrpow : 0 < (2 * Real.log (3 * (n : ℝ) / δ) / (lam * (n : ℝ))) ^ (1 / 3 : ℝ) :=
    Real.rpow_pos_of_pos hq _
  positivity

private lemma statMargin_cube {lam δ : ℝ} {n : ℕ} (hn : 0 < n) (hlam : 0 < lam)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) :
    (statMargin lam δ n) ^ 3 = 16 * Real.log (3 * (n : ℝ) / δ) / (lam * (n : ℝ)) := by
  have hlog_nn : 0 ≤ Real.log (3 * (n : ℝ) / δ) := by
    linarith [one_le_log_three_mul_div hn hδ_pos hδ_le]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [statMargin_def, mul_pow, rpow_one_third_cube (by positivity)]
  ring

private lemma log_three_mul_le_lam_mul_statMargin_mul_div_two
    {lam δ : ℝ} {n : ℕ} (hn : 0 < n) (hlam : 0 < lam) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (h_sample : (1 / Real.sqrt 2) * lam⁻¹ * Real.log (3 * (n : ℝ) / δ) ≤ n) :
    Real.log (3 * (n : ℝ) / δ) ≤ lam * statMargin lam δ n * (n : ℝ) / 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_nn : 0 ≤ Real.log (3 * (n : ℝ) / δ) := by
    linarith [one_le_log_three_mul_div hn hδ_pos hδ_le]
  have h_lam_n : Real.log (3 * (n : ℝ) / δ) ≤ Real.sqrt 2 * (lam * (n : ℝ)) := by
    have h_mul := mul_le_mul_of_nonneg_left h_sample (mul_nonneg (Real.sqrt_nonneg 2) hlam.le)
    have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    calc Real.log (3 * (n : ℝ) / δ)
      _ = Real.sqrt 2 * lam * ((1 / Real.sqrt 2) * lam⁻¹ * Real.log (3 * (n : ℝ) / δ)) := by
        field_simp [hsqrt2, hlam.ne']
      _ ≤ Real.sqrt 2 * lam * (n : ℝ) := h_mul
      _ = Real.sqrt 2 * (lam * (n : ℝ)) := by ring
  have h_sq : (Real.log (3 * (n : ℝ) / δ)) ^ 2 ≤ 2 * (lam * (n : ℝ)) ^ 2 := by
    calc (Real.log (3 * (n : ℝ) / δ)) ^ 2
      _ ≤ (Real.sqrt 2 * (lam * (n : ℝ))) ^ 2 := pow_le_pow_left₀ hlog_nn h_lam_n 2
      _ = (Real.sqrt 2) ^ 2 * (lam * (n : ℝ)) ^ 2 := by ring
      _ = 2 * (lam * (n : ℝ)) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
  have h_cube : (Real.log (3 * (n : ℝ) / δ)) ^ 3 ≤
      (lam * statMargin lam δ n * (n : ℝ) / 2) ^ 3 := by
    have hpow : (lam * statMargin lam δ n * (n : ℝ) / 2) ^ 3 =
        (lam * (n : ℝ)) ^ 3 * (statMargin lam δ n) ^ 3 / 8 := by ring
    rw [hpow, statMargin_cube hn hlam hδ_pos hδ_le]
    have h_alg : (lam * (n : ℝ)) ^ 3 * (16 * Real.log (3 * (n : ℝ) / δ) / (lam * (n : ℝ))) / 8 =
        2 * (lam * (n : ℝ)) ^ 2 * Real.log (3 * (n : ℝ) / δ) := by
      field_simp [hlam.ne', hn_pos.ne']
      ring
    rw [h_alg]
    calc (Real.log (3 * (n : ℝ) / δ)) ^ 3
      _ = (Real.log (3 * (n : ℝ) / δ)) ^ 2 * Real.log (3 * (n : ℝ) / δ) := by ring
      _ ≤ (2 * (lam * (n : ℝ)) ^ 2) * Real.log (3 * (n : ℝ) / δ) :=
        mul_le_mul_of_nonneg_right h_sq hlog_nn
      _ = 2 * (lam * (n : ℝ)) ^ 2 * Real.log (3 * (n : ℝ) / δ) := by ring
  have h_stat_nn : 0 ≤ statMargin lam δ n := (statMargin_pos hn hlam hδ_pos hδ_le).le
  have hrhs_nn : 0 ≤ lam * statMargin lam δ n * (n : ℝ) / 2 := by positivity
  exact (pow_le_pow_iff_left₀ hlog_nn hrhs_nn (by norm_num : 3 ≠ 0)).mp h_cube

/-- The adaptive discretization grid size `consistencyGridSize` is bounded above by the sample size
`n` whenever `n ≥ 1`, `0 < lam ≤ 1`, `0 ≤ ε`, `0 < δ ≤ 1`, and `0 < δ₁`. -/
lemma consistencyGridSize_le_n
    {lam ε δ δ₁ : ℝ} {n : ℕ} (hn : 0 < n) (hlam : 0 < lam) (hlam_le : lam ≤ 1)
    (hε : 0 ≤ ε) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) (hδ₁ : 0 < δ₁) :
    consistencyGridSize lam ε δ δ₁ n ≤ n := by
  rw [consistencyGridSize_def]
  refine max_le hn ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1n : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hstat_pos : 0 < statMargin lam δ n := statMargin_pos hn hlam hδ_pos hδ_le
  have heps_pos : 0 < consistencyEpsilon lam ε δ δ₁ n := by
    rw [consistencyEpsilon_def]
    have h4 : 0 ≤ 4 * ε / δ₁ := by positivity
    linarith
  have h_le_eps : statMargin lam δ n ≤ consistencyEpsilon lam ε δ δ₁ n := by
    rw [consistencyEpsilon_def]
    have h4 : 0 ≤ 4 * ε / δ₁ := by positivity
    linarith
  have hlog_ge1 : 1 ≤ Real.log (3 * (n : ℝ) / δ) :=
    one_le_log_three_mul_div hn hδ_pos hδ_le
  have h_inv_le : 1 / (4 * consistencyEpsilon lam ε δ δ₁ n) ≤ 1 / (4 * statMargin lam δ n) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h_cube : (1 / (4 * statMargin lam δ n)) ^ 3 ≤ (n : ℝ) ^ 3 := by
    have h_pow_eq : (1 / (4 * statMargin lam δ n)) ^ 3 =
        (lam * (n : ℝ)) / (1024 * Real.log (3 * (n : ℝ) / δ)) := by
      rw [one_div, inv_pow, mul_pow, statMargin_cube hn hlam hδ_pos hδ_le]
      field_simp [hlam.ne', hn_pos.ne']
      ring
    rw [h_pow_eq]
    have h_num : lam * (n : ℝ) ≤ (n : ℝ) := by nlinarith
    have h_den : (1 : ℝ) ≤ 1024 * Real.log (3 * (n : ℝ) / δ) := by linarith
    have h_div : lam * (n : ℝ) / (1024 * Real.log (3 * (n : ℝ) / δ)) ≤ (n : ℝ) / 1 :=
      div_le_div₀ hn_pos.le h_num (by norm_num) h_den
    rw [div_one] at h_div
    have h_n_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left h1n hn_pos.le
        _ = (n : ℝ) ^ 2 := by ring
    have h_n_cube : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
      calc (n : ℝ) ≤ (n : ℝ) ^ 2 := h_n_sq
        _ = (n : ℝ) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_left h1n (sq_nonneg _)
        _ = (n : ℝ) ^ 3 := by ring
    exact h_div.trans h_n_cube
  have h_floor_cube : ((Nat.floor (1 / (4 * consistencyEpsilon lam ε δ δ₁ n)) : ℝ)) ^ 3 ≤
      (n : ℝ) ^ 3 := by
    have h1 : (Nat.floor (1 / (4 * consistencyEpsilon lam ε δ δ₁ n)) : ℝ) ≤
        1 / (4 * statMargin lam δ n) :=
      (Nat.floor_le (by positivity)).trans h_inv_le
    exact (pow_le_pow_left₀ (by positivity) h1 3).trans h_cube
  have h_floor_real : (Nat.floor (1 / (4 * consistencyEpsilon lam ε δ δ₁ n)) : ℝ) ≤ n :=
    (pow_le_pow_iff_left₀ (by positivity) hn_pos.le (by norm_num : 3 ≠ 0)).mp h_floor_cube
  exact_mod_cast h_floor_real

private lemma all_sample_ae_mem_Icc_and_binary
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} {n : ℕ} {p : 𝒳 → ℝ} {X : Ω → 𝒳} {Y : Ω → ℝ}
    {X_sample : Fin n → Ω → 𝒳} {Y_sample : Fin n → Ω → ℝ}
    (hp : Measurable p) (hY_binary : ∀ᵐ ω ∂μ, Y ω = 0 ∨ Y ω = 1)
    (h_ident : ∀ k, IdentDistrib (fun ω ↦ (X_sample k ω, Y_sample k ω))
      (fun ω ↦ (X ω, Y ω)) μ μ)
    (h_ae_pX : ∀ᵐ ω ∂μ, p (X ω) ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂μ,
      (∀ k : Fin n, p (X_sample k ω) ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k : Fin n, Y_sample k ω = 0 ∨ Y_sample k ω = 1) := by
  have h1 : ∀ᵐ ω ∂μ, ∀ k : Fin n, p (X_sample k ω) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ae_all_iff.mpr fun k ↦ ?_
    have hpX_id : IdentDistrib (fun ω ↦ p (X_sample k ω)) (fun ω ↦ p (X ω)) μ μ :=
      ((h_ident k).comp measurable_fst).comp hp
    have h_compl : μ {ω | p (X ω) ∉ Set.Icc (0 : ℝ) 1} = 0 := ae_iff.mp h_ae_pX
    have hm : MeasurableSet ((Set.Icc (0 : ℝ) 1)ᶜ) := measurableSet_Icc.compl
    exact ae_iff.mpr (by simpa [Set.preimage] using (hpX_id.measure_mem_eq hm).trans h_compl)
  have h2 : ∀ᵐ ω ∂μ, ∀ k : Fin n, Y_sample k ω = 0 ∨ Y_sample k ω = 1 := by
    refine ae_all_iff.mpr fun k ↦ ?_
    have hY_id : IdentDistrib (Y_sample k) Y μ μ := (h_ident k).comp measurable_snd
    have h_compl : μ {ω | ¬(Y ω = 0 ∨ Y ω = 1)} = 0 := ae_iff.mp hY_binary
    have hm : MeasurableSet (({0, 1} : Set ℝ)ᶜ) :=
      ((measurableSet_singleton 0).union (measurableSet_singleton 1)).compl
    have h_eq1 : {ω | ¬(Y_sample k ω = 0 ∨ Y_sample k ω = 1)} =
        (Y_sample k) ⁻¹' ({0, 1} : Set ℝ)ᶜ := by
      ext ω; simp [Set.mem_insert_iff, Set.mem_singleton_iff]
    have h_eq2 : {ω | ¬(Y ω = 0 ∨ Y ω = 1)} = Y ⁻¹' ({0, 1} : Set ℝ)ᶜ := by
      ext ω; simp [Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [ae_iff, h_eq1, hY_id.measure_mem_eq hm, ← h_eq2]
    exact h_compl
  filter_upwards [h1, h2] with ω hω1 hω2
  exact ⟨hω1, hω2⟩

private lemma consistency_prediction_K_eq_one
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {p : 𝒳 → ℝ} {X : Ω → 𝒳}
    {X_sample : Fin n → Ω → 𝒳} {Y_sample : Fin n → Ω → ℝ}
    (hp : Measurable p) (hX : Measurable X)
    {lam ε δ δ₁ : ℝ} (hlam_pos : 0 < lam) (hε : 0 ≤ ε)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) (hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ 1)
    (h_ae_pX : ∀ᵐ ω ∂μ, p (X ω) ∈ Set.Icc (0 : ℝ) 1)
    (h_all_ae : ∀ᵐ ω ∂μ,
      (∀ k : Fin n, p (X_sample k ω) ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k : Fin n, Y_sample k ω = 0 ∨ Y_sample k ω = 1))
    (hK_1 : consistencyGridSize lam ε δ δ₁ n = 1) :
    let K := consistencyGridSize lam ε δ δ₁ n
    1 - δ ≤ μ.real {ω | 1 - δ₁ ≤ μ.real {ω' | ∃ ab ∈
      calibrationPopulationBoundary K δ p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω),
        ab.2 - ab.1 ≤ widthBoundSharp lam ε δ δ₁ n ∧ p (X ω') ∈ Set.Icc ab.1 ab.2}} := by
  classical
  intro K
  set covEvent : Set Ω :=
    {ω | 1 - δ₁ ≤ μ.real {ω' | ∃ ab ∈
      calibrationPopulationBoundary K δ p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω),
        ab.2 - ab.1 ≤ widthBoundSharp lam ε δ δ₁ n ∧ p (X ω') ∈ Set.Icc ab.1 ab.2}}
  set ε₁ := consistencyEpsilon lam ε δ δ₁ n
  have h_log6_ge1 : 1 ≤ Real.log (6 / δ₁) := by
    have h6_le : Real.exp 1 ≤ 6 / δ₁ := by
      have h1 : Real.exp 1 ≤ 6 := by linarith [Real.exp_one_lt_d9]
      have h6 : (6 : ℝ) ≤ 6 / δ₁ := by rw [le_div_iff₀ hδ₁_pos]; nlinarith
      exact h1.trans h6
    have hlog := Real.log_le_log (Real.exp_pos 1) h6_le
    rwa [Real.log_exp] at hlog
  have h_width_ge1 : 1 ≤ widthBoundSharp lam ε δ δ₁ n := by
    have h_fl_le1 : Nat.floor (1 / (4 * ε₁)) ≤ 1 := by
      have : max 1 (Nat.floor (1 / (4 * ε₁))) = 1 := hK_1
      omega
    have h_lt2 : 1 / (4 * ε₁) < 2 := by
      have h_nat := Nat.lt_floor_add_one (1 / (4 * ε₁))
      have h_cast : (Nat.floor (1 / (4 * ε₁)) : ℝ) ≤ 1 := by exact_mod_cast h_fl_le1
      linarith
    have hstat_pos : 0 < statMargin lam δ n := statMargin_pos hn hlam_pos hδ_pos hδ_le
    have hε₁_pos : 0 < ε₁ := by
      dsimp [ε₁]; rw [consistencyEpsilon_def]
      have h4 : 0 ≤ 4 * ε / δ₁ := by positivity
      linarith
    have hε₁_gt : 1 / 8 < ε₁ := by rw [div_lt_iff₀ (by positivity)] at h_lt2; linarith
    rw [widthBoundSharp_def]
    nlinarith
  have h_pX_mass : μ.real {ω' | p (X ω') ∈ Set.Icc (0 : ℝ) 1} = 1 := by
    have h_compl : μ ({ω' | p (X ω') ∈ Set.Icc (0 : ℝ) 1}ᶜ) = 0 := ae_iff.mp h_ae_pX
    have h_meas : MeasurableSet {ω' | p (X ω') ∈ Set.Icc (0 : ℝ) 1} :=
      measurableSet_Icc.preimage (hp.comp hX)
    have h_c : μ.real ({ω' | p (X ω') ∈ Set.Icc (0 : ℝ) 1}ᶜ) = 0 := by
      rw [measureReal_def, h_compl, ENNReal.toReal_zero]
    have := measureReal_compl (μ := μ) h_meas
    rw [probReal_univ] at this
    linarith
  have h_good_sub : {ω | (∀ k : Fin n, p (X_sample k ω) ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k : Fin n, Y_sample k ω = 0 ∨ Y_sample k ω = 1)} ⊆ covEvent := by
    intro ω ⟨hω_p, hω_Y⟩
    have h01_grid : ((0 : ℝ), (1 : ℝ)) ∈ gridCandidates K := by
      dsimp only [K]
      rw [hK_1, mem_gridCandidates_iff]
      exact ⟨0, by omega, 1, by omega, by omega, by norm_num⟩
    have h_cnt_eq : empiricalCount p (fun k ↦ X_sample k ω) (Set.Icc (0 : ℝ) 1) = n := by
      apply Nat.cast_injective (R := ℝ)
      rw [empiricalCount_eq_sum_indicator]
      have h_sum : ∑ k : Fin n, (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
          (p (X_sample k ω)) = ∑ _k : Fin n, (1 : ℝ) :=
        Finset.sum_congr rfl fun k _ ↦ Set.indicator_of_mem (hω_p k) _
      rw [h_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h_Y_Icc : ∀ k : Fin n, Y_sample k ω ∈ Set.Icc (0 : ℝ) 1 := by
      intro k; rcases hω_Y k with h0 | h0 <;> simp [h0]
    have h_mean_Icc := empiricalLabelMean_mem_Icc h_Y_Icc
      (I := Set.Icc (0 : ℝ) 1) (by rw [h_cnt_eq]; exact hn)
    have h01_cal : ((0 : ℝ), (1 : ℝ)) ∈ calibrationPopulationBoundary K δ p
        (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω) := by
      rw [mem_calibrationPopulationBoundary_iff, acceptsPopulationBoundary_def]
      refine ⟨h01_grid, by rw [h_cnt_eq]; exact hn, ?_⟩
      simpa using h_mean_Icc
    have h_sub_Icc : {ω' | p (X ω') ∈ Set.Icc (0 : ℝ) 1} ⊆
        {ω' | ∃ ab ∈ calibrationPopulationBoundary K δ p
            (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω),
          ab.2 - ab.1 ≤ widthBoundSharp lam ε δ δ₁ n ∧ p (X ω') ∈ Set.Icc ab.1 ab.2} :=
      fun _ hω' ↦ ⟨(0, 1), h01_cal, by linarith, hω'⟩
    have h_mono := measureReal_mono h_sub_Icc (measure_ne_top μ _)
    rw [h_pX_mass] at h_mono
    change 1 - δ₁ ≤ _
    linarith
  have h_ae_mem : ∀ᵐ ω ∂μ, ω ∈ covEvent := h_all_ae.mono fun _ hω ↦ h_good_sub hω
  have h_compl_null : μ (covEventᶜ) = 0 := ae_iff.mp h_ae_mem
  have h_univ : (Set.univ : Set Ω) ⊆ covEvent ∪ covEventᶜ := fun _ _ ↦ em _
  have h1 : 1 ≤ μ.real covEvent + μ.real (covEventᶜ) := by
    calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
      _ ≤ _ := measureReal_mono h_univ (measure_ne_top μ _)
      _ ≤ _ := measureReal_union_le _ _
  have h0 : μ.real (covEventᶜ) = 0 := by
    rw [measureReal_def, h_compl_null, ENNReal.toReal_zero]
  linarith

private lemma exists_good_subcollection_step1
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {p p_star : 𝒳 → ℝ} {X : Ω → 𝒳} {Y : Ω → ℝ}
    (hp : Measurable p) (hX : Measurable X)
    (hY_meas : MeasurableSet {ω | Y ω = 1})
    (hY_binary : ∀ᵐ ω ∂μ, Y ω = 0 ∨ Y ω = 1)
    (h_tower : μ[Y | MeasurableSpace.comap X ‹_›] =ᵐ[μ] fun ω ↦ p_star (X ω))
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1)
    (h_ae_pX : ∀ᵐ ω ∂μ, p (X ω) ∈ Set.Icc (0 : ℝ) 1)
    {ε δ δ₁ : ℝ} (hε : 0 ≤ ε) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hδ₁_pos : 0 < δ₁)
    (h_err : ∫ ω, |p_star (X ω) - p (X ω)| ∂μ ≤ ε)
    (hK_ge2 : 1 < consistencyGridSize lam ε δ δ₁ n) :
    let K := consistencyGridSize lam ε δ δ₁ n
    let ε_stat := statMargin lam δ n
    let ε₁ := consistencyEpsilon lam ε δ δ₁ n
    ∃ J_set ⊆ gridCandidates K,
      J_set.card ≤ n ∧
      (∀ ab ∈ J_set,
        ab.1 + (if ab.1 = 0 then (0 : ℝ) else ε_stat) ≤
            condOutcomeProb μ p X Y (Set.Icc ab.1 ab.2) ∧
          condOutcomeProb μ p X Y (Set.Icc ab.1 ab.2) ≤
            ab.2 - (if ab.2 = 1 then (0 : ℝ) else ε_stat)) ∧
      (1 - δ₁ ≤ μ.real {ω' | ∃ ab ∈ J_set, p (X ω') ∈ Set.Icc ab.1 ab.2}) ∧
      (∀ ab ∈ J_set, 4 * ε₁ ≤ ab.2 - ab.1 ∧ ab.2 - ab.1 ≤ widthBoundSharp lam ε δ δ₁ n) := by
  intro K ε_stat ε₁
  have hK1 : 1 ≤ K := le_max_left 1 _
  have hstat_pos : 0 < ε_stat := statMargin_pos hn hlam_pos hδ_pos hδ_le
  have hstat_le_eps₁ : ε_stat ≤ ε₁ := by
    dsimp [ε₁]; rw [consistencyEpsilon_def]
    have h4 : 0 ≤ 4 * ε / δ₁ := by positivity
    linarith
  have hε₁_pos : 0 < ε₁ := hstat_pos.trans_le hstat_le_eps₁
  have h_fl_ge2 : 2 ≤ Nat.floor (1 / (4 * ε₁)) := by
    rcases le_or_gt (Nat.floor (1 / (4 * ε₁))) 1 with hle1 | hgt1
    · exfalso; have hK_le1 : K ≤ 1 := max_le le_rfl hle1; omega
    · exact hgt1
  have h2_le_inv : (2 : ℝ) ≤ 1 / (4 * ε₁) :=
    (by exact_mod_cast h_fl_ge2 : (2 : ℝ) ≤ Nat.floor (1 / (4 * ε₁))).trans
      (Nat.floor_le (by positivity))
  have hε₁_le : ε₁ ≤ 1 / 4 := by rw [le_div_iff₀ (by positivity)] at h2_le_inv; linarith
  have hpX_meas : Measurable fun ω ↦ p (X ω) := hp.comp hX
  obtain ⟨L_set, hL_sub_grid, hL_card, hL_disj, hL_pos, hL_mean, hL_cov, hL_len⟩ :=
    exists_partition_bounded_cond_mean hpX_meas h_ae_pX
      hε₁_pos hε₁_le (by positivity : 0 < δ₁ / 2)
  change L_set ⊆ gridCandidates K at hL_sub_grid
  change L_set.card ≤ K at hL_card
  have hK_le_n : K ≤ n := consistencyGridSize_le_n hn hlam_pos hlam_le hε hδ_pos hδ_le hδ₁_pos
  have hL_lt : ∀ ab ∈ L_set, ab.1 < ab.2 := fun ab hab ↦
    (fst_lt_snd_of_mem_gridCandidates hK1 (hL_sub_grid hab)).2.1
  have hY_int : Integrable Y μ := by
    have hY_eq_ind : Y =ᵐ[μ] ({ω | Y ω = 1} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hY_binary] with ω hω
      rcases hω with h0 | h0 <;> simp [h0]
    exact ((integrable_const (1 : ℝ)).indicator hY_meas).congr hY_eq_ind.symm
  have hp_star_int : Integrable (fun ω ↦ p_star (X ω)) μ := integrable_condExp.congr h_tower
  have hp_int : Integrable (fun ω ↦ p (X ω)) μ :=
    Integrable.of_mem_Icc 0 1 hpX_meas.aemeasurable h_ae_pX
  obtain ⟨J_set, hJ_sub_L, hJ_shift, _hJ_disc_mass, hJ_disc_prob⟩ :=
    exists_subcollection_cond_dist_shift hp_star_int hp_int hpX_meas hε
      (by positivity : 0 < δ₁ / 2) h_err hL_lt hL_disj
  refine ⟨J_set, hJ_sub_L.trans hL_sub_grid,
    (Finset.card_le_card hJ_sub_L).trans (hL_card.trans hK_le_n), ?_, ?_, ?_⟩
  · have h_tower_condProb : ∀ ab ∈ J_set,
        condOutcomeMean μ id (fun ω ↦ p (X ω)) (fun ω ↦ p_star (X ω)) (Set.Icc ab.1 ab.2) =
          condOutcomeProb μ p X Y (Set.Icc ab.1 ab.2) := by
      intro ab hab
      set I := Set.Icc ab.1 ab.2
      have hmass_pos : 0 < predMass μ p X I := hL_pos ab (hJ_sub_L hab)
      have hmX : MeasurableSpace.comap X ‹_› ≤ (‹MeasurableSpace Ω› : MeasurableSpace Ω) :=
        hX.comap_le
      have hA_comap : MeasurableSet[MeasurableSpace.comap X ‹_›] {ω | p (X ω) ∈ I} :=
        ⟨p ⁻¹' I, hp measurableSet_Icc, rfl⟩
      have h_setInt : ∫ ω in {ω | p (X ω) ∈ I}, p_star (X ω) ∂μ =
          ∫ ω in {ω | p (X ω) ∈ I}, Y ω ∂μ :=
        (setIntegral_congr_ae (hmX _ hA_comap) (h_tower.symm.mono fun _ hω _ ↦ hω)).trans
          (setIntegral_condExp hmX hY_int hA_comap)
      have h_mul := predMass_mul_condOutcomeMean_eq_setIntegral μ id
        (fun ω ↦ p (X ω)) (fun ω ↦ p_star (X ω)) I
      have h_lhs : predMass μ id (fun ω ↦ p (X ω)) I = predMass μ p X I := rfl
      have h_rhs : ∫ ω in {ω | id (p (X ω)) ∈ I}, p_star (X ω) ∂μ =
          ∫ ω in {ω | p (X ω) ∈ I}, Y ω ∂μ := h_setInt
      rw [h_lhs, h_rhs, ← predMass_mul_condOutcomeMean_eq_setIntegral μ p X Y I,
        condOutcomeMean_eq_condOutcomeProb μ hY_meas hY_binary] at h_mul
      exact mul_left_cancel₀ hmass_pos.ne' h_mul
    intro ab hab
    have h_mean_ab := hL_mean ab (hJ_sub_L hab)
    have h_sh := hJ_shift ab hab
    rw [h_tower_condProb ab hab] at h_sh
    have h_abs := abs_le.mp h_sh
    have h_sh_bound : 2 * ε / (δ₁ / 2) = 4 * ε / δ₁ := by ring
    rw [h_sh_bound] at h_abs
    have h_prob_Icc := condOutcomeProb_mem_unitInterval μ p X Y (Set.Icc ab.1 ab.2)
    have h_eps_eq : ε₁ - 4 * ε / δ₁ = ε_stat := by
      dsimp [ε₁]; rw [consistencyEpsilon_def]; ring
    constructor
    · by_cases ha0 : ab.1 = 0
      · have h_ite : (if ab.1 = 0 then (0 : ℝ) else ε_stat) = 0 := by simp [ha0]
        rw [h_ite, add_zero]; linarith [h_prob_Icc.1, ha0]
      · have h_ite1 : (if ab.1 = 0 then (0 : ℝ) else ε₁) = ε₁ := by simp [ha0]
        have h_ite2 : (if ab.1 = 0 then (0 : ℝ) else ε_stat) = ε_stat := by simp [ha0]
        rw [h_ite1] at h_mean_ab; rw [h_ite2]
        linarith [h_mean_ab.1, h_abs.1, h_eps_eq]
    · by_cases hb1 : ab.2 = 1
      · have h_ite : (if ab.2 = 1 then (0 : ℝ) else ε_stat) = 0 := by simp [hb1]
        rw [h_ite, sub_zero]; linarith [h_prob_Icc.2, hb1]
      · have h_ite1 : (if ab.2 = 1 then (0 : ℝ) else ε₁) = ε₁ := by simp [hb1]
        have h_ite2 : (if ab.2 = 1 then (0 : ℝ) else ε_stat) = ε_stat := by simp [hb1]
        rw [h_ite1] at h_mean_ab; rw [h_ite2]
        linarith [h_mean_ab.2, h_abs.2, h_eps_eq]
  · have h_sub_bad : {ω' | ∀ ab ∈ J_set, p (X ω') ∉ Set.Icc ab.1 ab.2} ⊆
        {ω' | ∀ ab ∈ L_set, p (X ω') ∉ Set.Icc ab.1 ab.2} ∪
          {ω' | ∃ ab ∈ L_set \ J_set, p (X ω') ∈ Set.Icc ab.1 ab.2} := by
      intro ω' hω'
      by_cases hL : ∀ ab ∈ L_set, p (X ω') ∉ Set.Icc ab.1 ab.2
      · exact Or.inl hL
      · right; push Not at hL; rcases hL with ⟨ab, habL, hω'ab⟩
        exact ⟨ab, Finset.mem_sdiff.mpr ⟨habL, fun habJ ↦ hω' ab habJ hω'ab⟩, hω'ab⟩
    have h_bad_le : μ.real {ω' | ∀ ab ∈ J_set, p (X ω') ∉ Set.Icc ab.1 ab.2} ≤ δ₁ := by
      calc μ.real {ω' | ∀ ab ∈ J_set, p (X ω') ∉ Set.Icc ab.1 ab.2}
        _ ≤ μ.real ({ω' | ∀ ab ∈ L_set, p (X ω') ∉ Set.Icc ab.1 ab.2} ∪
              {ω' | ∃ ab ∈ L_set \ J_set, p (X ω') ∈ Set.Icc ab.1 ab.2}) :=
          measureReal_mono h_sub_bad (measure_ne_top μ _)
        _ ≤ μ.real {ω' | ∀ ab ∈ L_set, p (X ω') ∉ Set.Icc ab.1 ab.2} +
              μ.real {ω' | ∃ ab ∈ L_set \ J_set, p (X ω') ∈ Set.Icc ab.1 ab.2} :=
          measureReal_union_le _ _
        _ ≤ δ₁ / 2 + δ₁ / 2 := add_le_add hL_cov hJ_disc_prob
        _ = δ₁ := by ring
    have h_meas_good : MeasurableSet {ω' | ∃ ab ∈ J_set, p (X ω') ∈ Set.Icc ab.1 ab.2} := by
      have h_eq : {ω' | ∃ ab ∈ J_set, p (X ω') ∈ Set.Icc ab.1 ab.2} =
          ⋃ ab ∈ J_set, {ω' | p (X ω') ∈ Set.Icc ab.1 ab.2} := by
        ext ω'; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      rw [h_eq]
      exact MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ ↦
        measurableSet_Icc.preimage hpX_meas
    have h_compl_eq : {ω' | ∃ ab ∈ J_set, p (X ω') ∈ Set.Icc ab.1 ab.2}ᶜ =
        {ω' | ∀ ab ∈ J_set, p (X ω') ∉ Set.Icc ab.1 ab.2} := by
      ext ω'; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and]
    have h_compl := measureReal_compl (μ := μ) h_meas_good
    rw [probReal_univ, h_compl_eq] at h_compl
    linarith
  · intro ab hab
    have h_l := hL_len ab (hJ_sub_L hab)
    refine ⟨h_l.1, h_l.2.trans_eq ?_⟩
    rw [widthBoundSharp_def]
    have h3_eq : (3 : ℝ) / (δ₁ / 2) = 6 / δ₁ := by ring
    rw [h3_eq]; ring

private lemma measureReal_bad_count_le
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n K : ℕ} (hn : 0 < n) (hK1 : 1 ≤ K)
    {p : 𝒳 → ℝ} {X : Ω → 𝒳} {X_sample : Fin n → Ω → 𝒳}
    (hp : Measurable p) (hX : Measurable X)
    (hX_sample_meas : ∀ k, Measurable (X_sample k))
    (hX_indep : iIndepFun (fun k ω ↦ p (X_sample k ω)) μ)
    (hX_ident : ∀ k, IdentDistrib (fun ω ↦ p (X_sample k ω)) (fun ω ↦ p (X ω)) μ μ)
    {lam ε δ δ₁ : ℝ} (hlam_pos : 0 < lam)
    (h_reg : IsLambdaRegular μ (fun ω ↦ p (X ω)) lam)
    (hε : 0 ≤ ε) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) (hδ₁_pos : 0 < δ₁)
    (h_sample : (1 / Real.sqrt 2) * lam⁻¹ * Real.log (3 * (n : ℝ) / δ) ≤ n)
    {J_set : Finset (ℝ × ℝ)} (hJ_sub_grid : J_set ⊆ gridCandidates K)
    (hJ_card : J_set.card ≤ n)
    (hJ_len : ∀ ab ∈ J_set, 4 * consistencyEpsilon lam ε δ δ₁ n ≤ ab.2 - ab.1) :
    let m₀ := 2 * lam * consistencyEpsilon lam ε δ δ₁ n * (n : ℝ)
    μ.real {ω | ∃ ab ∈ J_set,
      (empiricalCount p (fun k ↦ X_sample k ω) (Set.Icc ab.1 ab.2) : ℝ) < m₀} ≤ δ / 3 := by
  intro m₀
  set ε_stat := statMargin lam δ n
  set ε₁ := consistencyEpsilon lam ε δ δ₁ n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hJ_Icc : ∀ ab ∈ J_set, 0 ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ 1 := by
    intro ab hab
    have hb := fst_lt_snd_of_mem_gridCandidates hK1 (hJ_sub_grid hab)
    exact ⟨hb.1, hb.2.1.le, hb.2.2⟩
  have h_chernoff := measureReal_exists_empiricalCount_lt_le (hp.comp hX)
    (fun k ↦ hp.comp (hX_sample_meas k)) hX_indep hX_ident h_reg hlam_pos.le hJ_Icc hJ_len
  have h_m₀_eq : lam * (4 * ε₁) * (n : ℝ) / 2 = m₀ := by dsimp [m₀, ε₁]; ring
  have h_eq : {ω | ∃ ab ∈ J_set,
        (empiricalCount p (fun k ↦ X_sample k ω) (Set.Icc ab.1 ab.2) : ℝ) < m₀} =
      {ω | ∃ ab ∈ J_set,
        (empiricalCount id (fun k ↦ p (X_sample k ω)) (Set.Icc ab.1 ab.2) : ℝ) <
          lam * (4 * ε₁) * (n : ℝ) / 2} := by
    ext ω; simp only [h_m₀_eq]; rfl
  rw [h_eq]
  refine h_chernoff.trans ?_
  have hstat_le : ε_stat ≤ ε₁ := by
    dsimp [ε₁]; rw [consistencyEpsilon_def]
    have h4 : 0 ≤ 4 * ε / δ₁ := by positivity
    linarith
  have h_exp_arg : -lam * (4 * ε₁) * (n : ℝ) / 8 ≤ -Real.log (3 * (n : ℝ) / δ) := by
    have h_low := log_three_mul_le_lam_mul_statMargin_mul_div_two
      hn hlam_pos hδ_pos hδ_le h_sample
    have h1 : lam * ε_stat * (n : ℝ) / 2 ≤ lam * ε₁ * (n : ℝ) / 2 := by gcongr
    linarith
  have h_exp_le : Real.exp (-lam * (4 * ε₁) * (n : ℝ) / 8) ≤ δ / (3 * (n : ℝ)) := by
    calc Real.exp (-lam * (4 * ε₁) * (n : ℝ) / 8)
      _ ≤ Real.exp (-Real.log (3 * (n : ℝ) / δ)) := Real.exp_le_exp.mpr h_exp_arg
      _ = δ / (3 * (n : ℝ)) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  calc (J_set.card : ℝ) * Real.exp (-lam * (4 * ε₁) * (n : ℝ) / 8)
    _ ≤ (n : ℝ) * (δ / (3 * (n : ℝ))) := by gcongr
    _ = δ / 3 := by field_simp [hn_pos.ne']

private lemma measureReal_bad_mean_le
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {p : 𝒳 → ℝ} {X : Ω → 𝒳} {Y : Ω → ℝ}
    {X_sample : Fin n → Ω → 𝒳} {Y_sample : Fin n → Ω → ℝ}
    (hp : Measurable p) (hX : Measurable X)
    (hY_meas : MeasurableSet {ω | Y ω = 1})
    (hY_binary : ∀ᵐ ω ∂μ, Y ω = 0 ∨ Y ω = 1)
    (h_sample_meas : ∀ k, Measurable fun ω ↦ (X_sample k ω, Y_sample k ω))
    (h_indep : iIndepFun (fun k ω ↦ (X_sample k ω, Y_sample k ω)) μ)
    (h_ident : ∀ k, IdentDistrib (fun ω ↦ (X_sample k ω, Y_sample k ω))
      (fun ω ↦ (X ω, Y ω)) μ μ)
    {lam ε δ δ₁ : ℝ} (hlam_pos : 0 < lam)
    (hε : 0 ≤ ε) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) (hδ₁_pos : 0 < δ₁)
    {J_set : Finset (ℝ × ℝ)} (hJ_card : J_set.card ≤ n) :
    let m₀ := 2 * lam * consistencyEpsilon lam ε δ δ₁ n * (n : ℝ)
    let ε_stat := statMargin lam δ n
    μ.real {ω | ∃ ab ∈ J_set,
      m₀ ≤ (empiricalCount p (fun k ↦ X_sample k ω) (Set.Icc ab.1 ab.2) : ℝ) ∧
      ε_stat / 2 < |empiricalLabelMean p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω)
        (Set.Icc ab.1 ab.2) - condOutcomeProb μ p X Y (Set.Icc ab.1 ab.2)|} ≤ 2 * δ / 3 := by
  intro m₀ ε_stat
  set ε₁ := consistencyEpsilon lam ε δ δ₁ n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hstat_pos : 0 < ε_stat := statMargin_pos hn hlam_pos hδ_pos hδ_le
  have hstat_le : ε_stat ≤ ε₁ := by
    dsimp [ε₁]; rw [consistencyEpsilon_def]
    have h4 : 0 ≤ 4 * ε / δ₁ := by positivity
    linarith
  have hm₀_pos : 0 < m₀ := by
    have hε₁_pos : 0 < ε₁ := hstat_pos.trans_le hstat_le
    positivity
  let Y' : Ω → ℝ := fun ω ↦ if Y ω = 1 then 1 else 0
  have hY'_meas : Measurable Y' := Measurable.ite hY_meas measurable_const measurable_const
  have hY'_ae : Y =ᵐ[μ] Y' := by
    filter_upwards [hY_binary] with ω hω
    rcases hω with h0 | h0 <;> simp [Y', h0]
  have hXY'_meas : Measurable fun ω ↦ (X ω, Y' ω) := hX.prodMk hY'_meas
  have hY'_bin : ∀ᵐ ω ∂μ, Y' ω = 0 ∨ Y' ω = 1 :=
    Filter.Eventually.of_forall fun ω ↦ by dsimp [Y']; split_ifs <;> simp
  have hY'_Icc : ∀ᵐ ω ∂μ, Y' ω ∈ Set.Icc (0 : ℝ) 1 :=
    Filter.Eventually.of_forall fun ω ↦ by dsimp [Y']; split_ifs <;> simp
  have h_ident' : ∀ k, IdentDistrib (fun ω ↦ (X_sample k ω, Y_sample k ω))
      (fun ω ↦ (X ω, Y' ω)) μ μ := by
    intro k
    have h_pair_ae : (fun ω ↦ (X ω, Y ω)) =ᵐ[μ] (fun ω ↦ (X ω, Y' ω)) :=
      hY'_ae.mono fun ω hω ↦ Prod.ext rfl hω
    exact ⟨(h_sample_meas k).aemeasurable, hXY'_meas.aemeasurable,
      (h_ident k).map_eq.trans (Measure.map_congr h_pair_ae)⟩
  have h_prob_eq : ∀ ab ∈ J_set,
      condOutcomeProb μ p X Y (Set.Icc ab.1 ab.2) =
        condOutcomeMean μ p X Y' (Set.Icc ab.1 ab.2) := by
    intro ab _
    have hY'_m1 : MeasurableSet {ω | Y' ω = 1} := (measurableSet_singleton 1).preimage hY'_meas
    have h_set_eq : {ω | Y ω = 1} = {ω | Y' ω = 1} := by
      ext ω; simp only [Y', Set.mem_ofPred_eq]; split_ifs with h <;> simp [h]
    have h_cp_eq : condOutcomeProb μ p X Y (Set.Icc ab.1 ab.2) =
        condOutcomeProb μ p X Y' (Set.Icc ab.1 ab.2) := by
      rw [condOutcomeProb_def, condOutcomeProb_def, h_set_eq]
    rw [h_cp_eq, condOutcomeMean_eq_condOutcomeProb μ hY'_m1 hY'_bin]
  have h_sub : {ω | ∃ ab ∈ J_set,
        m₀ ≤ (empiricalCount p (fun k ↦ X_sample k ω) (Set.Icc ab.1 ab.2) : ℝ) ∧
        ε_stat / 2 < |empiricalLabelMean p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω)
          (Set.Icc ab.1 ab.2) - condOutcomeProb μ p X Y (Set.Icc ab.1 ab.2)|} ⊆
      ⋃ ab ∈ J_set, {ω |
        m₀ ≤ (empiricalCount p (fun k ↦ X_sample k ω) (Set.Icc ab.1 ab.2) : ℝ) ∧
        ε_stat / 2 ≤ |empiricalLabelMean p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω)
          (Set.Icc ab.1 ab.2) - condOutcomeMean μ p X Y' (Set.Icc ab.1 ab.2)|} := by
    intro ω ⟨ab, hab, hm_ge, hdev⟩
    rw [Set.mem_iUnion₂]
    refine ⟨ab, hab, hm_ge, ?_⟩
    rw [← h_prob_eq ab hab]
    exact hdev.le
  have h_exp_le : Real.exp (-2 * m₀ * (ε_stat / 2) ^ 2) ≤ δ / (3 * (n : ℝ)) := by
    have h_arg_eq : -2 * m₀ * (ε_stat / 2) ^ 2 = -lam * ε₁ * (n : ℝ) * ε_stat ^ 2 := by
      dsimp [m₀]; ring
    have h_stat_cube_mul : lam * (n : ℝ) * ε_stat ^ 3 = 16 * Real.log (3 * (n : ℝ) / δ) := by
      dsimp [ε_stat]; rw [statMargin_cube hn hlam_pos hδ_pos hδ_le]
      field_simp [hlam_pos.ne', hn_pos.ne']
    have h_log_ge1 : 1 ≤ Real.log (3 * (n : ℝ) / δ) :=
      one_le_log_three_mul_div hn hδ_pos hδ_le
    have h_arg_le : -2 * m₀ * (ε_stat / 2) ^ 2 ≤ -Real.log (3 * (n : ℝ) / δ) := by
      rw [h_arg_eq]
      have h1 : lam * (n : ℝ) * ε_stat ^ 3 ≤ lam * ε₁ * (n : ℝ) * ε_stat ^ 2 := by
        have h_mul : ε_stat ^ 3 ≤ ε₁ * ε_stat ^ 2 := by nlinarith [sq_nonneg ε_stat]
        nlinarith [mul_nonneg hlam_pos.le hn_pos.le]
      linarith
    calc Real.exp (-2 * m₀ * (ε_stat / 2) ^ 2)
      _ ≤ Real.exp (-Real.log (3 * (n : ℝ) / δ)) := Real.exp_le_exp.mpr h_arg_le
      _ = δ / (3 * (n : ℝ)) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  calc μ.real {ω | ∃ ab ∈ J_set,
        m₀ ≤ (empiricalCount p (fun k ↦ X_sample k ω) (Set.Icc ab.1 ab.2) : ℝ) ∧
        ε_stat / 2 < |empiricalLabelMean p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω)
          (Set.Icc ab.1 ab.2) - condOutcomeProb μ p X Y (Set.Icc ab.1 ab.2)|}
    _ ≤ μ.real (⋃ ab ∈ J_set, {ω |
          m₀ ≤ (empiricalCount p (fun k ↦ X_sample k ω) (Set.Icc ab.1 ab.2) : ℝ) ∧
          ε_stat / 2 ≤ |empiricalLabelMean p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω)
            (Set.Icc ab.1 ab.2) - condOutcomeMean μ p X Y' (Set.Icc ab.1 ab.2)|}) :=
      measureReal_mono h_sub (measure_ne_top μ _)
    _ ≤ ∑ ab ∈ J_set, μ.real {ω |
          m₀ ≤ (empiricalCount p (fun k ↦ X_sample k ω) (Set.Icc ab.1 ab.2) : ℝ) ∧
          ε_stat / 2 ≤ |empiricalLabelMean p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω)
            (Set.Icc ab.1 ab.2) - condOutcomeMean μ p X Y' (Set.Icc ab.1 ab.2)|} :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ab ∈ J_set, 2 * Real.exp (-2 * m₀ * (ε_stat / 2) ^ 2) := by
      refine Finset.sum_le_sum fun ab _ ↦ ?_
      exact measureReal_count_ge_and_abs_sub_condOutcomeMean_ge_le hp measurableSet_Icc
        hXY'_meas h_sample_meas h_indep h_ident' hY'_Icc hm₀_pos (by positivity)
    _ ≤ ∑ _ab ∈ J_set, 2 * (δ / (3 * (n : ℝ))) :=
      Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left h_exp_le (by norm_num)
    _ = (J_set.card : ℝ) * (2 * (δ / (3 * (n : ℝ)))) := by simp
    _ ≤ (n : ℝ) * (2 * (δ / (3 * (n : ℝ)))) := by gcongr
    _ = 2 * δ / 3 := by field_simp [hn_pos.ne']

private lemma hoeffdingMargin_le_half_statMargin
    {n K N : ℕ} (hn : 0 < n) (hK1 : 1 ≤ K) (hK_le_n : K ≤ n)
    {lam δ : ℝ} (hlam_pos : 0 < lam) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hN_ge : 2 * lam * statMargin lam δ n * (n : ℝ) ≤ (N : ℝ)) :
    hoeffdingMargin K δ N ≤ statMargin lam δ n / 2 := by
  set ε_stat := statMargin lam δ n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hstat_pos : 0 < ε_stat := statMargin_pos hn hlam_pos hδ_pos hδ_le
  have hN_pos_r : (0 : ℝ) < N :=
    lt_of_lt_of_le (mul_pos (mul_pos (mul_pos (by norm_num) hlam_pos) hstat_pos) hn_pos) hN_ge
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  have hK2_le : (K : ℝ) ^ 2 / δ ≤ (3 * (n : ℝ) / δ) ^ 2 := by
    have hKn : (K : ℝ) ≤ n := Nat.cast_le.mpr hK_le_n
    have h1 : (K : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hK_pos.le hKn 2
    have h2 : (K : ℝ) ^ 2 / δ ≤ (n : ℝ) ^ 2 / δ := div_le_div_of_nonneg_right h1 hδ_pos.le
    have h3 : (n : ℝ) ^ 2 / δ ≤ (3 * (n : ℝ) / δ) ^ 2 := by
      rw [div_pow, mul_pow, le_div_iff₀ (sq_pos_of_pos hδ_pos)]
      have h_eq : (n : ℝ) ^ 2 / δ * δ ^ 2 = (n : ℝ) ^ 2 * δ := by field_simp [hδ_pos.ne']
      rw [h_eq]; nlinarith [sq_nonneg (n : ℝ)]
    exact h2.trans h3
  have h_log_le : Real.log ((K : ℝ) ^ 2 / δ) ≤ 2 * Real.log (3 * (n : ℝ) / δ) := by
    have h1 := Real.log_le_log (by positivity) hK2_le
    rw [Real.log_pow] at h1
    simpa using h1
  have h_log_nn : 0 ≤ Real.log ((K : ℝ) ^ 2 / δ) := by
    refine Real.log_nonneg ((one_le_div hδ_pos).mpr ?_)
    have hK1_r : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK1
    nlinarith
  have h_log3_ge1 : 1 ≤ Real.log (3 * (n : ℝ) / δ) := one_le_log_three_mul_div hn hδ_pos hδ_le
  have h_div1 : 4 * Real.log ((K : ℝ) ^ 2 / δ) / (N : ℝ) ≤
      8 * Real.log (3 * (n : ℝ) / δ) / (2 * lam * ε_stat * (n : ℝ)) := by
    have h_num_le : 4 * Real.log ((K : ℝ) ^ 2 / δ) ≤ 8 * Real.log (3 * (n : ℝ) / δ) := by linarith
    have h_den_pos : 0 < 2 * lam * ε_stat * (n : ℝ) :=
      mul_pos (mul_pos (mul_pos (by norm_num) hlam_pos) hstat_pos) hn_pos
    exact div_le_div₀ (by linarith) h_num_le h_den_pos hN_ge
  have h_eq_rhs : 8 * Real.log (3 * (n : ℝ) / δ) / (2 * lam * ε_stat * (n : ℝ)) =
      (ε_stat / 2) ^ 2 := by
    have hc : lam * (n : ℝ) * ε_stat ^ 3 = 16 * Real.log (3 * (n : ℝ) / δ) := by
      dsimp [ε_stat]; rw [statMargin_cube hn hlam_pos hδ_pos hδ_le]
      field_simp [hlam_pos.ne', hn_pos.ne']
    have h_log_eq : Real.log (3 * (n : ℝ) / δ) = lam * (n : ℝ) * ε_stat ^ 3 / 16 := by linarith
    rw [h_log_eq]
    field_simp [hlam_pos.ne', hn_pos.ne', hstat_pos.ne']
    ring
  have h_sq_le : (hoeffdingMargin K δ N) ^ 2 ≤ (ε_stat / 2) ^ 2 := by
    calc (hoeffdingMargin K δ N) ^ 2
      _ = 4 * Real.log ((K : ℝ) ^ 2 / δ) / (N : ℝ) := by
        rw [hoeffdingMargin_def, mul_pow, Real.sq_sqrt (div_nonneg h_log_nn hN_pos_r.le)]
        ring
      _ ≤ 8 * Real.log (3 * (n : ℝ) / δ) / (2 * lam * ε_stat * (n : ℝ)) := h_div1
      _ = (ε_stat / 2) ^ 2 := h_eq_rhs
  have h_sq_iff : (hoeffdingMargin K δ N) ^ 2 ≤ (ε_stat / 2) ^ 2 ↔
      hoeffdingMargin K δ N ≤ ε_stat / 2 :=
    pow_le_pow_iff_left₀ (hoeffdingMargin_nonneg K δ N) (by positivity) (by norm_num : 2 ≠ 0)
  exact h_sq_iff.mp h_sq_le

/-- Finite-sample width guarantee (`\label{thm:consistency-prediction}`, Appendix
`\label{proof:thm:consistency-prediction}`):
Suppose `(X_sample k, Y_sample k)` (`k : Fin n`) are i.i.d. draws from `(X, Y)` with binary
`{0, 1}`-valued `Y`, `p : 𝒳 → ℝ` is `λ`-regular (`0 < λ`), `p*(X) = 𝔼[Y | X]` satisfies
`𝔼[|p*(X) - p(X)|] ≤ ε` (`0 ≤ ε`), `δ, δ₁ > 0`, and
`n ≥ (1 / √2) * λ⁻¹ * log(3 n / δ)`. Then with probability at least `1 - δ` over the calibration
sample, `calibrationPopulationBoundary` (at resolution `K = consistencyGridSize lam ε δ δ₁ n`)
produces intervals covering at least `1 - δ₁` of the test prediction mass whose lengths are all
bounded by `widthBoundSharp lam ε δ δ₁ n`. -/
theorem consistency_prediction
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n)
    {p p_star : 𝒳 → ℝ} {X : Ω → 𝒳} {Y : Ω → ℝ}
    {X_sample : Fin n → Ω → 𝒳} {Y_sample : Fin n → Ω → ℝ}
    (hp : Measurable p) (hX : Measurable X)
    (hY_meas : MeasurableSet {ω | Y ω = 1})
    (hY_binary : ∀ᵐ ω ∂μ, Y ω = 0 ∨ Y ω = 1)
    (h_tower : μ[Y | MeasurableSpace.comap X ‹_›] =ᵐ[μ] fun ω ↦ p_star (X ω))
    (h_sample_meas : ∀ k, Measurable fun ω ↦ (X_sample k ω, Y_sample k ω))
    (h_indep : iIndepFun (fun k ω ↦ (X_sample k ω, Y_sample k ω)) μ)
    (h_ident : ∀ k, IdentDistrib (fun ω ↦ (X_sample k ω, Y_sample k ω))
      (fun ω ↦ (X ω, Y ω)) μ μ)
    {lam : ℝ} (hlam_pos : 0 < lam) (h_reg : IsLambdaRegular μ (fun ω ↦ p (X ω)) lam)
    {ε δ δ₁ : ℝ} (hε : 0 ≤ ε) (hδ_pos : 0 < δ) (hδ₁_pos : 0 < δ₁)
    (h_err : ∫ ω, |p_star (X ω) - p (X ω)| ∂μ ≤ ε)
    (h_sample : (1 / Real.sqrt 2) * lam⁻¹ * Real.log (3 * (n : ℝ) / δ) ≤ n) :
    let K := consistencyGridSize lam ε δ δ₁ n
    1 - δ ≤ μ.real {ω | 1 - δ₁ ≤ μ.real {ω' | ∃ ab ∈
      calibrationPopulationBoundary K δ p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω),
        ab.2 - ab.1 ≤ widthBoundSharp lam ε δ δ₁ n ∧ p (X ω') ∈ Set.Icc ab.1 ab.2}} := by
  classical
  intro K
  set covEvent : Set Ω :=
    {ω | 1 - δ₁ ≤ μ.real {ω' | ∃ ab ∈
      calibrationPopulationBoundary K δ p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω),
        ab.2 - ab.1 ≤ widthBoundSharp lam ε δ δ₁ n ∧ p (X ω') ∈ Set.Icc ab.1 ab.2}}
  by_cases hδ_gt : 1 < δ
  · have h_nonneg : 0 ≤ μ.real covEvent := measureReal_nonneg; linarith
  push Not at hδ_gt
  have hδ_le : δ ≤ 1 := hδ_gt
  by_cases hδ₁_gt : 1 < δ₁
  · have h_univ : covEvent = Set.univ := by
      ext ω; simp only [covEvent, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have h_nn : 0 ≤ μ.real {ω' | ∃ ab ∈
          calibrationPopulationBoundary K δ p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω),
            ab.2 - ab.1 ≤ widthBoundSharp lam ε δ δ₁ n ∧ p (X ω') ∈ Set.Icc ab.1 ab.2} :=
        measureReal_nonneg
      linarith
    rw [h_univ, probReal_univ]; linarith
  push Not at hδ₁_gt
  have hδ₁_le : δ₁ ≤ 1 := hδ₁_gt
  have h_all_ae := all_sample_ae_mem_Icc_and_binary hp hY_binary h_ident h_reg.ae_mem_Icc
  have hK1 : 1 ≤ K := le_max_left 1 _
  rcases eq_or_lt_of_le hK1 with hK_eq1 | hK_ge2
  · exact consistency_prediction_K_eq_one hn hp hX hlam_pos hε hδ_pos hδ_le hδ₁_pos hδ₁_le
      h_reg.ae_mem_Icc h_all_ae hK_eq1.symm
  · have hlam_le : lam ≤ 1 := h_reg.lam_le_one
    obtain ⟨J_set, hJ_sub_grid, hJ_card_le_n, hJ_condProb, hJ_cov, hJ_len⟩ :=
      exists_good_subcollection_step1 hn hp hX hY_meas hY_binary h_tower hlam_pos hlam_le
        h_reg.ae_mem_Icc hε hδ_pos hδ_le hδ₁_pos h_err hK_ge2
    set ε_stat := statMargin lam δ n
    set ε₁ := consistencyEpsilon lam ε δ δ₁ n
    set m₀ := 2 * lam * ε₁ * (n : ℝ)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hstat_pos : 0 < ε_stat := statMargin_pos hn hlam_pos hδ_pos hδ_le
    have hstat_le : ε_stat ≤ ε₁ := by
      dsimp [ε₁]; rw [consistencyEpsilon_def]
      have h4 : 0 ≤ 4 * ε / δ₁ := by positivity
      linarith
    have hm₀_pos : 0 < m₀ := by have hε₁_pos : 0 < ε₁ := hstat_pos.trans_le hstat_le; positivity
    set B₁ : Set Ω := {ω | ∃ ab ∈ J_set,
      (empiricalCount p (fun k ↦ X_sample k ω) (Set.Icc ab.1 ab.2) : ℝ) < m₀}
    set B₂ : Set Ω := {ω | ∃ ab ∈ J_set,
      m₀ ≤ (empiricalCount p (fun k ↦ X_sample k ω) (Set.Icc ab.1 ab.2) : ℝ) ∧
      ε_stat / 2 < |empiricalLabelMean p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω)
        (Set.Icc ab.1 ab.2) - condOutcomeProb μ p X Y (Set.Icc ab.1 ab.2)|}
    set B_null : Set Ω := {ω | ¬((∀ k : Fin n, p (X_sample k ω) ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k : Fin n, Y_sample k ω = 0 ∨ Y_sample k ω = 1))}
    have hX_sample_meas : ∀ k, Measurable (X_sample k) :=
      fun k ↦ measurable_fst.comp (h_sample_meas k)
    have hpX_indep : iIndepFun (fun k ω ↦ p (X_sample k ω)) μ :=
      (h_indep.comp (fun _ xy ↦ xy.1) (fun _ ↦ measurable_fst)).comp (fun _ ↦ p) (fun _ ↦ hp)
    have hpX_ident : ∀ k, IdentDistrib (fun ω ↦ p (X_sample k ω)) (fun ω ↦ p (X ω)) μ μ :=
      fun k ↦ ((h_ident k).comp measurable_fst).comp hp
    have hB₁_le : μ.real B₁ ≤ δ / 3 :=
      measureReal_bad_count_le hn hK1 hp hX hX_sample_meas hpX_indep hpX_ident hlam_pos h_reg
        hε hδ_pos hδ_le hδ₁_pos h_sample hJ_sub_grid hJ_card_le_n fun ab hab ↦ (hJ_len ab hab).1
    have hB₂_le : μ.real B₂ ≤ 2 * δ / 3 :=
      measureReal_bad_mean_le hn hp hX hY_meas hY_binary h_sample_meas h_indep h_ident hlam_pos
        hε hδ_pos hδ_le hδ₁_pos hJ_card_le_n
    have hB_null : μ.real B_null = 0 := by
      have h0 : μ B_null = 0 := ae_iff.mp h_all_ae
      rw [measureReal_def, h0, ENNReal.toReal_zero]
    have hK_le_n : K ≤ n := consistencyGridSize_le_n hn hlam_pos hlam_le hε hδ_pos hδ_le hδ₁_pos
    have h_good_sub : (B₁ ∪ B₂ ∪ B_null)ᶜ ⊆ covEvent := by
      intro ω hω_good
      simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hω_good
      rcases hω_good with ⟨⟨hω1, hω2⟩, hω_null⟩
      simp only [B_null, Set.mem_ofPred_eq, not_not] at hω_null
      have h_Y_Icc : ∀ k : Fin n, Y_sample k ω ∈ Set.Icc (0 : ℝ) 1 := by
        intro k; rcases hω_null.2 k with h0 | h0 <;> simp [h0]
      have hJ_acc : ∀ ab ∈ J_set, ab ∈ calibrationPopulationBoundary K δ p
          (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω) := by
        intro ab hab
        rw [mem_calibrationPopulationBoundary_iff, acceptsPopulationBoundary_def]
        set N := empiricalCount p (fun k ↦ X_sample k ω) (Set.Icc ab.1 ab.2)
        have hm_ge : m₀ ≤ (N : ℝ) := by by_contra! hlt; exact hω1 ⟨ab, hab, hlt⟩
        have hN_pos : 0 < N := by
          have : (0 : ℝ) < N := hm₀_pos.trans_le hm_ge
          exact_mod_cast this
        have h_dev : |empiricalLabelMean p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω)
            (Set.Icc ab.1 ab.2) - condOutcomeProb μ p X Y (Set.Icc ab.1 ab.2)| ≤ ε_stat / 2 := by
          by_contra! hlt; exact hω2 ⟨ab, hab, hm_ge, hlt⟩
        have hN_ge_stat : 2 * lam * ε_stat * (n : ℝ) ≤ (N : ℝ) := by
          calc 2 * lam * ε_stat * (n : ℝ) ≤ 2 * lam * ε₁ * (n : ℝ) := by gcongr
            _ = m₀ := rfl
            _ ≤ (N : ℝ) := hm_ge
        have h_margin_le : hoeffdingMargin K δ N ≤ ε_stat / 2 :=
          hoeffdingMargin_le_half_statMargin hn hK1 hK_le_n hlam_pos hδ_pos hδ_le hN_ge_stat
        have h_mean_Icc := empiricalLabelMean_mem_Icc h_Y_Icc hN_pos (I := Set.Icc ab.1 ab.2)
        have h_cp := hJ_condProb ab hab
        have h_abs := abs_le.mp h_dev
        refine ⟨hJ_sub_grid hab, hN_pos, ?_, ?_⟩
        · by_cases ha0 : ab.1 = 0
          · have h_ite : (if ab.1 = 0 then (0 : ℝ) else hoeffdingMargin K δ N) = 0 := by
              simp [ha0]
            change ab.1 + (if ab.1 = 0 then (0 : ℝ) else hoeffdingMargin K δ N) ≤ _
            rw [h_ite, add_zero]; linarith [h_mean_Icc.1, ha0]
          · have h_ite1 : (if ab.1 = 0 then (0 : ℝ) else ε_stat) = ε_stat := by simp [ha0]
            have h_ite2 : (if ab.1 = 0 then (0 : ℝ) else hoeffdingMargin K δ N) =
                hoeffdingMargin K δ N := by simp [ha0]
            rw [h_ite1] at h_cp
            change ab.1 + (if ab.1 = 0 then (0 : ℝ) else hoeffdingMargin K δ N) ≤ _
            rw [h_ite2]; linarith [h_cp.1, h_abs.1, h_margin_le]
        · by_cases hb1 : ab.2 = 1
          · have h_ite : (if ab.2 = 1 then (0 : ℝ) else hoeffdingMargin K δ N) = 0 := by
              simp [hb1]
            change _ ≤ ab.2 - (if ab.2 = 1 then (0 : ℝ) else hoeffdingMargin K δ N)
            rw [h_ite, sub_zero]; linarith [h_mean_Icc.2, hb1]
          · have h_ite1 : (if ab.2 = 1 then (0 : ℝ) else ε_stat) = ε_stat := by simp [hb1]
            have h_ite2 : (if ab.2 = 1 then (0 : ℝ) else hoeffdingMargin K δ N) =
                hoeffdingMargin K δ N := by simp [hb1]
            rw [h_ite1] at h_cp
            change _ ≤ ab.2 - (if ab.2 = 1 then (0 : ℝ) else hoeffdingMargin K δ N)
            rw [h_ite2]; linarith [h_cp.2, h_abs.2, h_margin_le]
      have h_sub_cov : {ω' | ∃ ab ∈ J_set, p (X ω') ∈ Set.Icc ab.1 ab.2} ⊆
          {ω' | ∃ ab ∈ calibrationPopulationBoundary K δ p
              (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω),
            ab.2 - ab.1 ≤ widthBoundSharp lam ε δ δ₁ n ∧ p (X ω') ∈ Set.Icc ab.1 ab.2} :=
        fun _ ⟨ab, hab, hω'⟩ ↦ ⟨ab, hJ_acc ab hab, (hJ_len ab hab).2, hω'⟩
      exact hJ_cov.trans (measureReal_mono h_sub_cov (measure_ne_top μ _))
    have h_univ : (Set.univ : Set Ω) ⊆ covEvent ∪ (B₁ ∪ B₂ ∪ B_null) := by
      intro ω _
      by_cases hω : ω ∈ B₁ ∪ B₂ ∪ B_null
      · exact Or.inr hω
      · exact Or.inl (h_good_sub hω)
    have h1 : 1 ≤ μ.real covEvent + μ.real (B₁ ∪ B₂ ∪ B_null) := by
      calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
        _ ≤ _ := measureReal_mono h_univ (measure_ne_top μ _)
        _ ≤ _ := measureReal_union_le _ _
    have hB_tot : μ.real (B₁ ∪ B₂ ∪ B_null) ≤ δ := by
      have h_sum1 : μ.real (B₁ ∪ B₂ ∪ B_null) ≤ μ.real (B₁ ∪ B₂) + μ.real B_null :=
        measureReal_union_le _ _
      have h_sum2 : μ.real (B₁ ∪ B₂) ≤ μ.real B₁ + μ.real B₂ := measureReal_union_le _ _
      have h_bound : μ.real B₁ + μ.real B₂ + μ.real B_null ≤ δ / 3 + 2 * δ / 3 + 0 :=
        add_le_add (add_le_add hB₁_le hB₂_le) hB_null.le
      have h_eq : δ / 3 + 2 * δ / 3 + (0 : ℝ) = δ := by ring
      exact h_sum1.trans ((add_le_add h_sum2 le_rfl).trans (h_bound.trans_eq h_eq))
    exact sub_le_iff_le_add.mpr (h1.trans (add_le_add le_rfl hB_tot))

/-- Logarithmic upper bound matching `\label{eq:width_function}` for `δ, δ₁ ∈ (0, 1 / 2]`:
`widthBoundSharp lam ε δ δ₁ n ≤ 896 * log(1 / δ₁) * ((log(n / δ) / (λ n))^(1/3) + ε / δ₁)`. -/
theorem consistency_prediction_log_form
    {lam ε δ δ₁ : ℝ} {n : ℕ} (hn : 0 < n) (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2) (hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ 1 / 2) :
    widthBoundSharp lam ε δ δ₁ n ≤
      896 * Real.log (1 / δ₁) *
        ((Real.log ((n : ℝ) / δ) / (lam * (n : ℝ))) ^ (1 / 3 : ℝ) + ε / δ₁) := by
  have h1n : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h_n_div_δ : 2 ≤ (n : ℝ) / δ := by rw [le_div_iff₀ hδ_pos]; linarith
  have h_log_n_δ_nn : 0 ≤ Real.log ((n : ℝ) / δ) := Real.log_nonneg (by linarith)
  have h_log3_le : Real.log (3 * (n : ℝ) / δ) ≤ 3 * Real.log ((n : ℝ) / δ) := by
    have h_pow : 3 * (n : ℝ) / δ ≤ ((n : ℝ) / δ) ^ 3 := by
      have h_sq : 3 ≤ ((n : ℝ) / δ) ^ 2 := by nlinarith
      calc 3 * (n : ℝ) / δ = 3 * ((n : ℝ) / δ) := by ring
        _ ≤ ((n : ℝ) / δ) ^ 2 * ((n : ℝ) / δ) :=
          mul_le_mul_of_nonneg_right h_sq (by linarith)
        _ = ((n : ℝ) / δ) ^ 3 := by ring
    have h_l := Real.log_le_log (by positivity) h_pow
    rwa [Real.log_pow] at h_l
  have h_inv_δ₁ : 2 ≤ 1 / δ₁ := by rw [le_div_iff₀ hδ₁_pos]; linarith
  have h_log_δ₁_nn : 0 ≤ Real.log (1 / δ₁) := Real.log_nonneg (by linarith)
  have h_log6_le : Real.log (6 / δ₁) ≤ 4 * Real.log (1 / δ₁) := by
    have h_pow : 6 / δ₁ ≤ (1 / δ₁) ^ 4 := by
      have h_cube : 6 ≤ (1 / δ₁) ^ 3 := by
        calc (6 : ℝ) ≤ 2 ^ 3 := by norm_num
          _ ≤ (1 / δ₁) ^ 3 := pow_le_pow_left₀ (by norm_num) h_inv_δ₁ 3
      calc 6 / δ₁ = 6 * (1 / δ₁) := by ring
        _ ≤ (1 / δ₁) ^ 3 * (1 / δ₁) := mul_le_mul_of_nonneg_right h_cube (by linarith)
        _ = (1 / δ₁) ^ 4 := by ring
    have h_l := Real.log_le_log (by positivity) h_pow
    rwa [Real.log_pow] at h_l
  have h_log3_nn : 0 ≤ Real.log (3 * (n : ℝ) / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ_pos]; nlinarith)
  have h_stat_le : statMargin lam δ n ≤
      4 * (Real.log ((n : ℝ) / δ) / (lam * (n : ℝ))) ^ (1 / 3 : ℝ) := by
    rw [statMargin_def]
    have hq_nn : 0 ≤ Real.log ((n : ℝ) / δ) / (lam * (n : ℝ)) := by positivity
    have h_lhs_nn : 0 ≤ 2 * (2 * Real.log (3 * (n : ℝ) / δ) / (lam * (n : ℝ))) ^ (1 / 3 : ℝ) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)
    have h_rhs_nn : 0 ≤ 4 * (Real.log ((n : ℝ) / δ) / (lam * (n : ℝ))) ^ (1 / 3 : ℝ) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg hq_nn _)
    have h_cube_lhs : (2 * (2 * Real.log (3 * (n : ℝ) / δ) / (lam * (n : ℝ))) ^ (1 / 3 : ℝ)) ^ 3 ≤
        (4 * (Real.log ((n : ℝ) / δ) / (lam * (n : ℝ))) ^ (1 / 3 : ℝ)) ^ 3 := by
      rw [mul_pow, mul_pow, rpow_one_third_cube (by positivity), rpow_one_third_cube hq_nn]
      have h1 : 2 * Real.log (3 * (n : ℝ) / δ) ≤ 6 * Real.log ((n : ℝ) / δ) := by linarith
      have h2 := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ lam * (n : ℝ))
      have h3 : 6 * Real.log ((n : ℝ) / δ) / (lam * (n : ℝ)) =
          6 * (Real.log ((n : ℝ) / δ) / (lam * (n : ℝ))) := by ring
      have h4 : (6 : ℝ) * (Real.log ((n : ℝ) / δ) / (lam * (n : ℝ))) ≤
          8 * (Real.log ((n : ℝ) / δ) / (lam * (n : ℝ))) := by nlinarith
      calc (2 : ℝ) ^ 3 * (2 * Real.log (3 * (n : ℝ) / δ) / (lam * (n : ℝ)))
        _ ≤ (2 : ℝ) ^ 3 * (6 * (Real.log ((n : ℝ) / δ) / (lam * (n : ℝ)))) := by linarith
        _ ≤ (4 : ℝ) ^ 3 * (Real.log ((n : ℝ) / δ) / (lam * (n : ℝ))) := by linarith
    exact (pow_le_pow_iff_left₀ h_lhs_nn h_rhs_nn (by norm_num : 3 ≠ 0)).mp h_cube_lhs
  rw [widthBoundSharp_def, consistencyEpsilon_def]
  have h6_nn : 0 ≤ Real.log (6 / δ₁) := Real.log_nonneg (by rw [le_div_iff₀ hδ₁_pos]; linarith)
  have hst_nn : 0 ≤ statMargin lam δ n := by
    rw [statMargin_def]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)
  have h_eps_nn : 0 ≤ statMargin lam δ n + 4 * ε / δ₁ :=
    add_nonneg hst_nn (div_nonneg (by positivity) hδ₁_pos.le)
  have h_eps_le : statMargin lam δ n + 4 * ε / δ₁ ≤
      4 * ((Real.log ((n : ℝ) / δ) / (lam * (n : ℝ))) ^ (1 / 3 : ℝ) + ε / δ₁) := by
    calc statMargin lam δ n + 4 * ε / δ₁
      _ ≤ 4 * (Real.log ((n : ℝ) / δ) / (lam * (n : ℝ))) ^ (1 / 3 : ℝ) + 4 * ε / δ₁ := by
        gcongr
      _ = 4 * ((Real.log ((n : ℝ) / δ) / (lam * (n : ℝ))) ^ (1 / 3 : ℝ) + ε / δ₁) := by ring
  calc 56 * Real.log (6 / δ₁) * (statMargin lam δ n + 4 * ε / δ₁)
    _ ≤ 56 * (4 * Real.log (1 / δ₁)) *
          (4 * ((Real.log ((n : ℝ) / δ) / (lam * (n : ℝ))) ^ (1 / 3 : ℝ) + ε / δ₁)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h_log6_le (by norm_num)) h_eps_le h_eps_nn
        (by positivity)
    _ = 896 * Real.log (1 / δ₁) *
          ((Real.log ((n : ℝ) / δ) / (lam * (n : ℝ))) ^ (1 / 3 : ℝ) + ε / δ₁) := by ring

/-- Logarithmic-rate corollary of `consistency_prediction` (`\label{thm:consistency-prediction}`,
`\label{eq:width_function}`) for `δ, δ₁ ∈ (0, 1 / 2]` with universal constant `c₀ = 896`. -/
theorem consistency_prediction_log
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n)
    {p p_star : 𝒳 → ℝ} {X : Ω → 𝒳} {Y : Ω → ℝ}
    {X_sample : Fin n → Ω → 𝒳} {Y_sample : Fin n → Ω → ℝ}
    (hp : Measurable p) (hX : Measurable X)
    (hY_meas : MeasurableSet {ω | Y ω = 1})
    (hY_binary : ∀ᵐ ω ∂μ, Y ω = 0 ∨ Y ω = 1)
    (h_tower : μ[Y | MeasurableSpace.comap X ‹_›] =ᵐ[μ] fun ω ↦ p_star (X ω))
    (h_sample_meas : ∀ k, Measurable fun ω ↦ (X_sample k ω, Y_sample k ω))
    (h_indep : iIndepFun (fun k ω ↦ (X_sample k ω, Y_sample k ω)) μ)
    (h_ident : ∀ k, IdentDistrib (fun ω ↦ (X_sample k ω, Y_sample k ω))
      (fun ω ↦ (X ω, Y ω)) μ μ)
    {lam : ℝ} (hlam_pos : 0 < lam) (h_reg : IsLambdaRegular μ (fun ω ↦ p (X ω)) lam)
    {ε δ δ₁ : ℝ} (hε : 0 ≤ ε) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    (hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ 1 / 2)
    (h_err : ∫ ω, |p_star (X ω) - p (X ω)| ∂μ ≤ ε)
    (h_sample : (1 / Real.sqrt 2) * lam⁻¹ * Real.log (3 * (n : ℝ) / δ) ≤ n) :
    let K := consistencyGridSize lam ε δ δ₁ n
    let C_log := 896 * Real.log (1 / δ₁) *
      ((Real.log ((n : ℝ) / δ) / (lam * (n : ℝ))) ^ (1 / 3 : ℝ) + ε / δ₁)
    1 - δ ≤ μ.real {ω | 1 - δ₁ ≤ μ.real {ω' | ∃ ab ∈
      calibrationPopulationBoundary K δ p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω),
        ab.2 - ab.1 ≤ C_log ∧ p (X ω') ∈ Set.Icc ab.1 ab.2}} := by
  intro K C_log
  have h_sharp := consistency_prediction hn hp hX hY_meas hY_binary h_tower h_sample_meas
    h_indep h_ident hlam_pos h_reg hε hδ_pos hδ₁_pos h_err h_sample
  have h_w := consistency_prediction_log_form hn hlam_pos hε hδ_pos hδ_le hδ₁_pos hδ₁_le
  refine h_sharp.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _))
  refine hω.trans (measureReal_mono (fun ω' hω' ↦ ?_) (measure_ne_top μ _))
  rcases hω' with ⟨ab, hab_mem, hab_len, hω'_in⟩
  exact ⟨ab, hab_mem, hab_len.trans h_w, hω'_in⟩

end Consistency

end Papers.arxiv_2609_25388
