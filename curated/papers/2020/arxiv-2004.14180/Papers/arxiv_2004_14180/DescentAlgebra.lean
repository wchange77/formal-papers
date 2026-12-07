module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congliang Chen, Li Shen, Haozhi Huang, Wei
   Liu, "Quantized Adam with Error Feedback", arXiv:2004.14180 (v2),
   https://arxiv.org/abs/2004.14180. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_14180.ErrorFeedback

import Mathlib.Algebra.Order.Field.Basic

/-!
# Weighted Gradient Norms, Lemma 4.3, Lemma 4.11, and Auxiliary-Sequence Unrolling

Shared weighted-norm estimates and potential-unrolling lemmas for "Quantized Adam with Error
Feedback" (`arXiv:2004.14180v2`, `sample-acmsmall.tex`):

- `Papers.arxiv_2004_14180.weightedSqNorm`: coordinatewise weighted norm squared
  `‖x‖_{η̂}^2 = ∑_k η̂_k x_k^2` (Notation 1, `sample-acmsmall.tex:538`).
- `Papers.arxiv_2004_14180.norm_sq_le_weightedSqNorm`, `avg_expected_norm_sq_le`
  (Lemma 4.3, `sample-acmsmall.tex:592-618`), and `avg_expected_multi_norm_sq_le`
  (Lemma 4.11, `sample-acmsmall.tex:1156-1164`).
- `Papers.arxiv_2004_14180.stepRatio`, `prod_stepRatio_le`, and `sum_M_le_of_rec`:
  unrolling of `M_t ≤ stepRatio s t * M_{t-1} + N_t - R_t` (Lemma 4.6,
  `sample-acmsmall.tex:861-879`).
-/

public section

noncomputable section

open MeasureTheory

namespace Papers.arxiv_2004_14180

/-! ### Weighted Gradient Norm and Lemma 4.3 -/

/-- Weighted squared Euclidean norm `‖x‖_η^2 = ∑_k η_k x_k^2` (`sample-acmsmall.tex:538`). -/
@[expose] def weightedSqNorm {d : ℕ} (η : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin d, η k * (x k) ^ 2

theorem weightedSqNorm_def {d : ℕ} (η : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    weightedSqNorm η x = ∑ k : Fin d, η k * (x k) ^ 2 := rfl

theorem weightedSqNorm_nonneg {d : ℕ} {η : Fin d → ℝ} (hη : ∀ k, 0 ≤ η k)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ weightedSqNorm η x :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hη k) (sq_nonneg _)

/-- Pointwise comparison between `‖x‖^2` and `‖x‖_{η̂}^2` (Lemma 4.3,
`sample-acmsmall.tex:603-615`). -/
theorem norm_sq_le_weightedSqNorm {d : ℕ} {ε αt G : ℝ} (hε : 0 < ε) (hα : 0 < αt)
    (vh η : Fin d → ℝ) (hvh_nn : ∀ k, 0 ≤ vh k) (hvh_sum : ∑ k : Fin d, vh k ≤ G ^ 2)
    (hη : ∀ k, η k = αt / Real.sqrt (vh k + ε)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 ≤ Real.sqrt (G ^ 2 + ε * d) / αt * weightedSqNorm η x := by
  rw [EuclideanSpace.real_norm_sq_eq, weightedSqNorm_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hden_pos : 0 < Real.sqrt (vh k + ε) :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (hvh_nn k) hε)
  have hsum_le : vh k + ε ≤ G ^ 2 + ε * d := by
    have hk_le : vh k ≤ ∑ j : Fin d, vh j :=
      Finset.single_le_sum (fun j _ ↦ hvh_nn j) (Finset.mem_univ k)
    have hd1 : (1 : ℝ) ≤ d := by
      have : 0 < d := Fin.pos k
      exact_mod_cast this
    have hεd : ε ≤ ε * d := le_mul_of_one_le_right hε.le hd1
    linarith
  have hsqrt_le : Real.sqrt (vh k + ε) ≤ Real.sqrt (G ^ 2 + ε * d) := Real.sqrt_le_sqrt hsum_le
  have h1_le : 1 ≤ Real.sqrt (G ^ 2 + ε * d) / αt * η k := by
    rw [hη k, div_mul_div_cancel₀ hα.ne', one_le_div hden_pos]
    exact hsqrt_le
  calc (x k) ^ 2 = 1 * (x k) ^ 2 := (one_mul _).symm
    _ ≤ (Real.sqrt (G ^ 2 + ε * d) / αt * η k) * (x k) ^ 2 :=
      mul_le_mul_of_nonneg_right h1_le (sq_nonneg _)
    _ = Real.sqrt (G ^ 2 + ε * d) / αt * (η k * (x k) ^ 2) := by ring

/-- **Lemma 4.3** (`sample-acmsmall.tex:592-618`): expectation form for any `StepSchedule`
when `α / √T ≤ s.alphaSeq T`. -/
theorem avg_expected_norm_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (T : ℕ) (hT : 1 ≤ T) (hαT : cfg.α / Real.sqrt T ≤ s.alphaSeq T)
    (vh η : ℕ → Ω → Fin d → ℝ) (y : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (G : ℝ) (hvh_nn : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ∀ k, 0 ≤ vh t ω k)
    (hvh_sum : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ∑ k : Fin d, vh t ω k ≤ G ^ 2)
    (hη : ∀ t ∈ Finset.Icc 1 T, ∀ ω k, η t ω k = s.alphaSeq t / Real.sqrt (vh t ω k + cfg.ε))
    (hintL : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ ‖y t ω‖ ^ 2) μ)
    (hintR : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ weightedSqNorm (η t ω) (y t ω)) μ) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖y t ω‖ ^ 2 ∂μ ≤
      Real.sqrt (G ^ 2 + cfg.ε * d) / (cfg.α * Real.sqrt T) *
        ∑ t ∈ Finset.Icc 1 T, ∫ ω, weightedSqNorm (η t ω) (y t ω) ∂μ := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hterm : ∀ t ∈ Finset.Icc 1 T,
      ∫ ω, ‖y t ω‖ ^ 2 ∂μ ≤
        Real.sqrt (G ^ 2 + cfg.ε * d) / s.alphaSeq T *
          ∫ ω, weightedSqNorm (η t ω) (y t ω) ∂μ := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
    have hαt_pos : 0 < s.alphaSeq t := s.alphaSeq_pos t ht1
    have hαT_pos : 0 < s.alphaSeq T := s.alphaSeq_pos T hT
    have hcoeff_le : Real.sqrt (G ^ 2 + cfg.ε * d) / s.alphaSeq t ≤
        Real.sqrt (G ^ 2 + cfg.ε * d) / s.alphaSeq T :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hαT_pos (s.alphaSeq_antitone t T ht1 htT)
    have hae : (fun ω ↦ ‖y t ω‖ ^ 2) ≤ᵐ[μ] fun ω ↦
        Real.sqrt (G ^ 2 + cfg.ε * d) / s.alphaSeq T * weightedSqNorm (η t ω) (y t ω) := by
      filter_upwards [hvh_nn t ht, hvh_sum t ht] with ω hnn hsum
      have h1 := norm_sq_le_weightedSqNorm cfg.ε_pos hαt_pos (vh t ω) (η t ω) hnn hsum
        (hη t ht ω) (y t ω)
      have hw_nn : 0 ≤ weightedSqNorm (η t ω) (y t ω) := by
        refine weightedSqNorm_nonneg (fun k ↦ ?_) _
        rw [hη t ht ω k]
        exact div_nonneg hαt_pos.le (Real.sqrt_nonneg _)
      exact h1.trans (mul_le_mul_of_nonneg_right hcoeff_le hw_nn)
    calc ∫ ω, ‖y t ω‖ ^ 2 ∂μ
        ≤ ∫ ω, Real.sqrt (G ^ 2 + cfg.ε * d) / s.alphaSeq T *
            weightedSqNorm (η t ω) (y t ω) ∂μ :=
          integral_mono_ae (hintL t ht) ((hintR t ht).const_mul _) hae
      _ = Real.sqrt (G ^ 2 + cfg.ε * d) / s.alphaSeq T *
            ∫ ω, weightedSqNorm (η t ω) (y t ω) ∂μ := integral_const_mul _ _
  have hsum : ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖y t ω‖ ^ 2 ∂μ ≤
      Real.sqrt (G ^ 2 + cfg.ε * d) / s.alphaSeq T *
        ∑ t ∈ Finset.Icc 1 T, ∫ ω, weightedSqNorm (η t ω) (y t ω) ∂μ := by
    calc ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖y t ω‖ ^ 2 ∂μ
        ≤ ∑ t ∈ Finset.Icc 1 T, Real.sqrt (G ^ 2 + cfg.ε * d) / s.alphaSeq T *
            ∫ ω, weightedSqNorm (η t ω) (y t ω) ∂μ := Finset.sum_le_sum hterm
      _ = Real.sqrt (G ^ 2 + cfg.ε * d) / s.alphaSeq T *
            ∑ t ∈ Finset.Icc 1 T, ∫ ω, weightedSqNorm (η t ω) (y t ω) ∂μ := by
          rw [← Finset.mul_sum]
  have hsum_nn : 0 ≤ ∑ t ∈ Finset.Icc 1 T, ∫ ω, weightedSqNorm (η t ω) (y t ω) ∂μ := by
    refine Finset.sum_nonneg fun t ht ↦ integral_nonneg fun ω ↦ ?_
    refine weightedSqNorm_nonneg (fun k ↦ ?_) _
    rw [hη t ht ω k]
    exact div_nonneg (s.alphaSeq_pos t (Finset.mem_Icc.mp ht).1).le (Real.sqrt_nonneg _)
  have hα_pos_div : 0 < cfg.α / Real.sqrt T := div_pos cfg.α_pos (Real.sqrt_pos.mpr hTpos)
  have hcoeff : (T : ℝ)⁻¹ * (Real.sqrt (G ^ 2 + cfg.ε * d) / s.alphaSeq T) ≤
      Real.sqrt (G ^ 2 + cfg.ε * d) / (cfg.α * Real.sqrt T) := by
    have hdiv : Real.sqrt (G ^ 2 + cfg.ε * d) / s.alphaSeq T ≤
        Real.sqrt (G ^ 2 + cfg.ε * d) / (cfg.α / Real.sqrt T) :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hα_pos_div hαT
    have hmul : (T : ℝ)⁻¹ * (Real.sqrt (G ^ 2 + cfg.ε * d) / (cfg.α / Real.sqrt T)) =
        Real.sqrt (G ^ 2 + cfg.ε * d) / (cfg.α * Real.sqrt T) := by
      have hsqT : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hTpos).ne'
      have hTsq : (T : ℝ) = Real.sqrt T * Real.sqrt T := (Real.mul_self_sqrt hTpos.le).symm
      conv_lhs => lhs; arg 1; rw [hTsq]
      field_simp [hsqT, cfg.α_pos.ne']
    exact (mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hTpos.le)).trans hmul.le
  calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖y t ω‖ ^ 2 ∂μ
      ≤ (T : ℝ)⁻¹ * (Real.sqrt (G ^ 2 + cfg.ε * d) / s.alphaSeq T *
          ∑ t ∈ Finset.Icc 1 T, ∫ ω, weightedSqNorm (η t ω) (y t ω) ∂μ) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hTpos.le)
    _ = ((T : ℝ)⁻¹ * (Real.sqrt (G ^ 2 + cfg.ε * d) / s.alphaSeq T)) *
          ∑ t ∈ Finset.Icc 1 T, ∫ ω, weightedSqNorm (η t ω) (y t ω) ∂μ := by ring
    _ ≤ Real.sqrt (G ^ 2 + cfg.ε * d) / (cfg.α * Real.sqrt T) *
          ∑ t ∈ Finset.Icc 1 T, ∫ ω, weightedSqNorm (η t ω) (y t ω) ∂μ :=
        mul_le_mul_of_nonneg_right hcoeff hsum_nn

/-- Multi-worker stationarity averaging bound (Lemma 4.11, `sample-acmsmall.tex:1156-1164`). -/
theorem avg_expected_multi_norm_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d N : ℕ} (hN : 0 < N) {cfg : AdamSchedule} (s : StepSchedule cfg)
    (T : ℕ) (hT : 1 ≤ T) (hαT : cfg.α / Real.sqrt T ≤ s.alphaSeq T)
    (vh η : Fin N → ℕ → Ω → Fin d → ℝ) (y : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (G : ℝ) (hvh_nn : ∀ i, ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ∀ k, 0 ≤ vh i t ω k)
    (hvh_sum : ∀ i, ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ∑ k : Fin d, vh i t ω k ≤ G ^ 2)
    (hη : ∀ i, ∀ t ∈ Finset.Icc 1 T, ∀ ω k,
      η i t ω k = s.alphaSeq t / Real.sqrt (vh i t ω k + cfg.ε))
    (hintL : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ ‖y t ω‖ ^ 2) μ)
    (hintR : ∀ i, ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ weightedSqNorm (η i t ω) (y t ω)) μ) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖y t ω‖ ^ 2 ∂μ ≤
      Real.sqrt (G ^ 2 + cfg.ε * d) / (cfg.α * Real.sqrt T * N) *
        ∑ i : Fin N, ∑ t ∈ Finset.Icc 1 T, ∫ ω, weightedSqNorm (η i t ω) (y t ω) ∂μ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hworker : ∀ i : Fin N,
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖y t ω‖ ^ 2 ∂μ ≤
        Real.sqrt (G ^ 2 + cfg.ε * d) / (cfg.α * Real.sqrt T) *
          ∑ t ∈ Finset.Icc 1 T, ∫ ω, weightedSqNorm (η i t ω) (y t ω) ∂μ :=
    fun i ↦ avg_expected_norm_sq_le s T hT hαT (vh i) (η i) y G
      (hvh_nn i) (hvh_sum i) (hη i) hintL (hintR i)
  have hsum : (N : ℝ) * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖y t ω‖ ^ 2 ∂μ) ≤
      Real.sqrt (G ^ 2 + cfg.ε * d) / (cfg.α * Real.sqrt T) *
        ∑ i : Fin N, ∑ t ∈ Finset.Icc 1 T, ∫ ω, weightedSqNorm (η i t ω) (y t ω) ∂μ := by
    calc (N : ℝ) * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖y t ω‖ ^ 2 ∂μ)
        = ∑ _i : Fin N, (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖y t ω‖ ^ 2 ∂μ := by
          simp [Finset.sum_const]
      _ ≤ ∑ i : Fin N, Real.sqrt (G ^ 2 + cfg.ε * d) / (cfg.α * Real.sqrt T) *
            ∑ t ∈ Finset.Icc 1 T, ∫ ω, weightedSqNorm (η i t ω) (y t ω) ∂μ :=
          Finset.sum_le_sum fun i _ ↦ hworker i
      _ = Real.sqrt (G ^ 2 + cfg.ε * d) / (cfg.α * Real.sqrt T) *
            ∑ i : Fin N, ∑ t ∈ Finset.Icc 1 T, ∫ ω, weightedSqNorm (η i t ω) (y t ω) ∂μ := by
          rw [← Finset.mul_sum]
  calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖y t ω‖ ^ 2 ∂μ
      = (N : ℝ)⁻¹ * ((N : ℝ) * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖y t ω‖ ^ 2 ∂μ)) := by
        field_simp [hNpos.ne']
    _ ≤ (N : ℝ)⁻¹ * (Real.sqrt (G ^ 2 + cfg.ε * d) / (cfg.α * Real.sqrt T) *
          ∑ i : Fin N, ∑ t ∈ Finset.Icc 1 T, ∫ ω, weightedSqNorm (η i t ω) (y t ω) ∂μ) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)
    _ = Real.sqrt (G ^ 2 + cfg.ε * d) / (cfg.α * Real.sqrt T * N) *
          ∑ i : Fin N, ∑ t ∈ Finset.Icc 1 T, ∫ ω, weightedSqNorm (η i t ω) (y t ω) ∂μ := by
        ring

/-! ### Recursive Potential Unrolling (`sample-acmsmall.tex:861-879`) -/

/-- Step ratio `r_t = β_t * α_t / (√θ_t * α_{t-1})` for `t ≥ 2` and `0` for `t ≤ 1`. -/
@[expose] def stepRatio {cfg : AdamSchedule} (s : StepSchedule cfg) (t : ℕ) : ℝ :=
  if t ≤ 1 then 0 else s.betaSeq t * s.alphaSeq t / (Real.sqrt (s.thetaSeq t) * s.alphaSeq (t - 1))

theorem stepRatio_def {cfg : AdamSchedule} (s : StepSchedule cfg) (t : ℕ) :
    stepRatio s t =
      if t ≤ 1 then 0
      else s.betaSeq t * s.alphaSeq t / (Real.sqrt (s.thetaSeq t) * s.alphaSeq (t - 1)) := rfl

theorem stepRatio_nonneg {cfg : AdamSchedule} (s : StepSchedule cfg) (t : ℕ) :
    0 ≤ stepRatio s t := by
  rw [stepRatio_def]
  split_ifs with ht
  · exact le_rfl
  · have ht1 : 1 ≤ t := by omega
    have htm1 : 1 ≤ t - 1 := by omega
    exact div_nonneg (mul_nonneg (s.betaSeq_nonneg t ht1) (s.alphaSeq_pos t ht1).le)
      (mul_nonneg (Real.sqrt_nonneg _) (s.alphaSeq_pos (t - 1) htm1).le)

theorem prod_stepRatio_le {cfg : AdamSchedule} (s : StepSchedule cfg) {i t : ℕ}
    (hi : 1 ≤ i) (hit : i ≤ t) :
    ∏ j ∈ Finset.Ioc i t, stepRatio s j ≤
      (1 / Real.sqrt cfg.constC1) * (Real.sqrt cfg.gamma) ^ (t - i) := by
  have hprod_eq : ∏ j ∈ Finset.Ioc i t, stepRatio s j =
      (∏ j ∈ Finset.Ioc i t, s.betaSeq j) * (s.alphaSeq t / s.alphaSeq i) /
        Real.sqrt (∏ j ∈ Finset.Ioc i t, s.thetaSeq j) := by
    induction t, hit using Nat.le_induction with
    | base =>
      simp [(s.alphaSeq_pos i hi).ne']
    | succ t hit ih =>
      have hioc : Finset.Ioc i (t + 1) = insert (t + 1) (Finset.Ioc i t) := by
        ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnmem : t + 1 ∉ Finset.Ioc i t := by simp
      rw [hioc, Finset.prod_insert hnmem, Finset.prod_insert hnmem, Finset.prod_insert hnmem, ih]
      have hgt1 : ¬ (t + 1 ≤ 1) := by omega
      have ht1 : 1 ≤ t := hi.trans hit
      have htsucc1 : 1 ≤ t + 1 := by omega
      rw [stepRatio_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hgt1 h)), Nat.add_sub_cancel]
      have hθt : 0 ≤ s.thetaSeq (t + 1) := (s.thetaSeq_pos htsucc1).le
      have hprod_θ : 0 < ∏ j ∈ Finset.Ioc i t, s.thetaSeq j :=
        Finset.prod_pos fun j hj ↦ s.thetaSeq_pos (hi.trans (Finset.mem_Ioc.mp hj).1.le)
      rw [Real.sqrt_mul hθt]
      have hαt : s.alphaSeq t ≠ 0 := (s.alphaSeq_pos t ht1).ne'
      have hαi : s.alphaSeq i ≠ 0 := (s.alphaSeq_pos i hi).ne'
      have hsθt : Real.sqrt (s.thetaSeq (t + 1)) ≠ 0 :=
        (Real.sqrt_pos.mpr (s.thetaSeq_pos htsucc1)).ne'
      have hsprod : Real.sqrt (∏ j ∈ Finset.Ioc i t, s.thetaSeq j) ≠ 0 :=
        (Real.sqrt_pos.mpr hprod_θ).ne'
      field_simp [hαt, hαi, hsθt, hsprod]
  rw [hprod_eq]
  have hβ_nn : 0 ≤ ∏ j ∈ Finset.Ioc i t, s.betaSeq j :=
    Finset.prod_nonneg fun j hj ↦ s.betaSeq_nonneg j (hi.trans (Finset.mem_Ioc.mp hj).1.le)
  have hβ_le : ∏ j ∈ Finset.Ioc i t, s.betaSeq j ≤ cfg.β ^ (t - i) := by
    calc ∏ j ∈ Finset.Ioc i t, s.betaSeq j
        ≤ ∏ _j ∈ Finset.Ioc i t, cfg.β :=
          Finset.prod_le_prod₀
            (fun j hj ↦ s.betaSeq_nonneg j (hi.trans (Finset.mem_Ioc.mp hj).1.le))
            (fun j hj ↦ s.betaSeq_le j (hi.trans (Finset.mem_Ioc.mp hj).1.le))
      _ = cfg.β ^ (t - i) := by rw [Finset.prod_const, Nat.card_Ioc]
  have hα_le : s.alphaSeq t / s.alphaSeq i ≤ 1 :=
    (div_le_one (s.alphaSeq_pos i hi)).mpr (s.alphaSeq_antitone i t hi hit)
  have hα_nn : 0 ≤ s.alphaSeq t / s.alphaSeq i :=
    div_nonneg (s.alphaSeq_pos t (hi.trans hit)).le (s.alphaSeq_pos i hi).le
  have hθ_lo : Real.sqrt cfg.constC1 * (Real.sqrt cfg.θ') ^ (t - i) ≤
      Real.sqrt (∏ j ∈ Finset.Ioc i t, s.thetaSeq j) := by
    have h1 := Real.sqrt_le_sqrt (s.constC1_mul_θ'_pow_le_prod i t hi hit)
    have hpow : Real.sqrt (cfg.θ' ^ (t - i)) = (Real.sqrt cfg.θ') ^ (t - i) := by
      rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _), ← pow_mul, mul_comm (t - i) 2,
        pow_mul, Real.sq_sqrt cfg.θ'_pos.le]
    rw [Real.sqrt_mul cfg.constC1_pos.le, hpow] at h1
    exact h1
  have hlo_pos : 0 < Real.sqrt cfg.constC1 * (Real.sqrt cfg.θ') ^ (t - i) :=
    mul_pos (Real.sqrt_pos.mpr cfg.constC1_pos) (pow_pos (Real.sqrt_pos.mpr cfg.θ'_pos) _)
  calc (∏ j ∈ Finset.Ioc i t, s.betaSeq j) * (s.alphaSeq t / s.alphaSeq i) /
        Real.sqrt (∏ j ∈ Finset.Ioc i t, s.thetaSeq j)
      ≤ (cfg.β ^ (t - i) * 1) / (Real.sqrt cfg.constC1 * (Real.sqrt cfg.θ') ^ (t - i)) :=
        div_le_div₀ (mul_nonneg (pow_nonneg cfg.β_nonneg _) zero_le_one)
          (mul_le_mul hβ_le hα_le hα_nn (pow_nonneg cfg.β_nonneg _)) hlo_pos hθ_lo
    _ = (1 / Real.sqrt cfg.constC1) * (Real.sqrt cfg.gamma) ^ (t - i) := by
        rw [AdamSchedule.gamma_def, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq cfg.β_nonneg, div_pow]
        have hsC1 : Real.sqrt cfg.constC1 ≠ 0 := (Real.sqrt_pos.mpr cfg.constC1_pos).ne'
        have hsθ' : Real.sqrt cfg.θ' ≠ 0 := (Real.sqrt_pos.mpr cfg.θ'_pos).ne'
        field_simp [hsC1, hsθ']

/-- Generic unrolling of `M_t ≤ stepRatio s t * M_{t-1} + N_t - R_t`
(`sample-acmsmall.tex:861-879`). -/
theorem sum_M_le_of_rec {cfg : AdamSchedule} (s : StepSchedule cfg)
    (M N R : ℕ → ℝ) (hM0 : M 0 = 0)
    (hN_nn : ∀ t ≥ 1, 0 ≤ N t) (hR_nn : ∀ t ≥ 1, 0 ≤ R t)
    (hrec : ∀ t ≥ 1, M t ≤ stepRatio s t * M (t - 1) + N t - R t) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, M t ≤
      1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) * ∑ t ∈ Finset.Icc 1 T, N t -
        ∑ t ∈ Finset.Icc 1 T, R t := by
  have hunroll : ∀ t ≥ 1,
      M t + R t ≤ ∑ i ∈ Finset.Icc 1 t, (∏ j ∈ Finset.Ioc i t, stepRatio s j) * N i := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      have h1 := hrec 1 (by omega)
      simp only [Nat.sub_self, hM0, mul_zero, zero_add] at h1
      simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ioc_self, Finset.prod_empty, one_mul]
      linarith
    | succ t ht ih =>
      have hstep := hrec (t + 1) (by omega)
      rw [Nat.add_sub_cancel] at hstep
      have hR : 0 ≤ R t := hR_nn t ht
      have hr : 0 ≤ stepRatio s (t + 1) := stepRatio_nonneg s (t + 1)
      have hM_le : M t ≤ ∑ i ∈ Finset.Icc 1 t, (∏ j ∈ Finset.Ioc i t, stepRatio s j) * N i := by
        linarith
      have hsplit : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnmem : t + 1 ∉ Finset.Icc 1 t := by simp
      rw [hsplit, Finset.sum_insert hnmem, Finset.Ioc_self, Finset.prod_empty, one_mul]
      calc M (t + 1) + R (t + 1)
          ≤ N (t + 1) + stepRatio s (t + 1) * M t := by linarith
        _ ≤ N (t + 1) + stepRatio s (t + 1) *
              ∑ i ∈ Finset.Icc 1 t, (∏ j ∈ Finset.Ioc i t, stepRatio s j) * N i :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hM_le hr)
        _ = N (t + 1) + ∑ i ∈ Finset.Icc 1 t,
              (∏ j ∈ Finset.Ioc i (t + 1), stepRatio s j) * N i := by
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hit : i ≤ t := (Finset.mem_Icc.mp hi).2
            have hioc : Finset.Ioc i (t + 1) = insert (t + 1) (Finset.Ioc i t) := by
              ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
            have hj_nmem : t + 1 ∉ Finset.Ioc i t := by simp
            rw [hioc, Finset.prod_insert hj_nmem]
            ring
  have hpt : ∀ t ∈ Finset.Icc 1 T, M t + R t ≤ (1 / Real.sqrt cfg.constC1) *
      ∑ i ∈ Finset.Icc 1 t, (Real.sqrt cfg.gamma) ^ (t - i) * N i := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    calc M t + R t
        ≤ ∑ i ∈ Finset.Icc 1 t, (∏ j ∈ Finset.Ioc i t, stepRatio s j) * N i := hunroll t ht1
      _ ≤ ∑ i ∈ Finset.Icc 1 t,
            ((1 / Real.sqrt cfg.constC1) * (Real.sqrt cfg.gamma) ^ (t - i)) * N i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi' := Finset.mem_Icc.mp hi
          exact mul_le_mul_of_nonneg_right (prod_stepRatio_le s hi'.1 hi'.2) (hN_nn i hi'.1)
      _ = (1 / Real.sqrt cfg.constC1) *
            ∑ i ∈ Finset.Icc 1 t, (Real.sqrt cfg.gamma) ^ (t - i) * N i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hswap : (∑ t ∈ Finset.Icc 1 T, ∑ i ∈ Finset.Icc 1 t, (Real.sqrt cfg.gamma) ^ (t - i) * N i) =
      ∑ i ∈ Finset.Icc 1 T, N i * ∑ t ∈ Finset.Icc i T, (Real.sqrt cfg.gamma) ^ (t - i) := by
    let P1 := (Finset.Icc 1 T).sigma (fun t ↦ Finset.Icc 1 t)
    let P2 := (Finset.Icc 1 T).sigma (fun i ↦ Finset.Icc i T)
    have h1 : (∑ t ∈ Finset.Icc 1 T, ∑ i ∈ Finset.Icc 1 t, (Real.sqrt cfg.gamma) ^ (t - i) * N i) =
        ∑ p ∈ P1, (Real.sqrt cfg.gamma) ^ (p.1 - p.2) * N p.2 := by rw [Finset.sum_sigma']
    have h2 : (∑ i ∈ Finset.Icc 1 T, N i * ∑ t ∈ Finset.Icc i T, (Real.sqrt cfg.gamma) ^ (t - i)) =
        ∑ p ∈ P2, N p.1 * (Real.sqrt cfg.gamma) ^ (p.2 - p.1) := by
      calc ∑ i ∈ Finset.Icc 1 T, N i * ∑ t ∈ Finset.Icc i T, (Real.sqrt cfg.gamma) ^ (t - i)
          = ∑ i ∈ Finset.Icc 1 T, ∑ t ∈ Finset.Icc i T, N i * (Real.sqrt cfg.gamma) ^ (t - i) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
        _ = ∑ p ∈ P2, N p.1 * (Real.sqrt cfg.gamma) ^ (p.2 - p.1) := by rw [Finset.sum_sigma']
    rw [h1, h2]
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨t, i⟩ hp
      simp only [P1, Finset.mem_sigma, Finset.mem_Icc] at hp
      simp only [P2, Finset.mem_sigma, Finset.mem_Icc]
      exact ⟨⟨hp.2.1, hp.2.2.trans hp.1.2⟩, hp.2.2, hp.1.2⟩
    · intro ⟨t1, i1⟩ _ ⟨t2, i2⟩ _ h; cases h; rfl
    · intro ⟨i, t⟩ hp
      simp only [P2, Finset.mem_sigma, Finset.mem_Icc] at hp
      refine ⟨⟨t, i⟩, ?_, rfl⟩
      simp only [P1, Finset.mem_sigma, Finset.mem_Icc]
      exact ⟨⟨hp.1.1.trans hp.2.1, hp.2.2⟩, hp.1.1, hp.2.1⟩
    · intro _ _; ring
  have hgeom_le : ∀ i ∈ Finset.Icc 1 T,
      ∑ t ∈ Finset.Icc i T, (Real.sqrt cfg.gamma) ^ (t - i) ≤ 1 / (1 - Real.sqrt cfg.gamma) := by
    intro i hi
    have hit : i ≤ T := (Finset.mem_Icc.mp hi).2
    have himg : Finset.Icc i T = (Finset.range (T - i + 1)).image (· + i) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨ht1, ht2⟩; exact ⟨t - i, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega
    rw [himg, Finset.sum_image (fun a _ b _ h ↦ by omega)]
    have hpow : ∑ k ∈ Finset.range (T - i + 1), (Real.sqrt cfg.gamma) ^ (k + i - i) =
        ∑ k ∈ Finset.range (T - i + 1), (Real.sqrt cfg.gamma) ^ k :=
      Finset.sum_congr rfl fun k _ ↦ by simp
    rw [hpow, geom_sum_eq cfg.sqrt_gamma_lt_one.ne]
    have h1mg : 0 < 1 - Real.sqrt cfg.gamma := cfg.one_sub_sqrt_gamma_pos
    have hgp : 0 ≤ (Real.sqrt cfg.gamma) ^ (T - i + 1) := pow_nonneg (Real.sqrt_nonneg _) _
    rw [show (Real.sqrt cfg.gamma) ^ (T - i + 1) - 1 =
        -(1 - (Real.sqrt cfg.gamma) ^ (T - i + 1)) by ring,
      show Real.sqrt cfg.gamma - 1 = -(1 - Real.sqrt cfg.gamma) by ring, neg_div_neg_eq]
    exact div_le_div_of_nonneg_right (by linarith) h1mg.le
  have htotal : ∑ t ∈ Finset.Icc 1 T, (M t + R t) ≤
      1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) * ∑ t ∈ Finset.Icc 1 T, N t := by
    calc ∑ t ∈ Finset.Icc 1 T, (M t + R t)
        ≤ ∑ t ∈ Finset.Icc 1 T, (1 / Real.sqrt cfg.constC1) *
            ∑ i ∈ Finset.Icc 1 t, (Real.sqrt cfg.gamma) ^ (t - i) * N i :=
          Finset.sum_le_sum hpt
      _ = (1 / Real.sqrt cfg.constC1) *
            ∑ t ∈ Finset.Icc 1 T, ∑ i ∈ Finset.Icc 1 t, (Real.sqrt cfg.gamma) ^ (t - i) * N i := by
          rw [← Finset.mul_sum]
      _ = (1 / Real.sqrt cfg.constC1) *
            ∑ i ∈ Finset.Icc 1 T, N i * ∑ t ∈ Finset.Icc i T, (Real.sqrt cfg.gamma) ^ (t - i) := by
          rw [hswap]
      _ ≤ (1 / Real.sqrt cfg.constC1) *
            ∑ i ∈ Finset.Icc 1 T, N i * (1 / (1 - Real.sqrt cfg.gamma)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_)
            (div_nonneg zero_le_one (Real.sqrt_nonneg _))
          exact mul_le_mul_of_nonneg_left (hgeom_le i hi) (hN_nn i (Finset.mem_Icc.mp hi).1)
      _ = 1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) * ∑ t ∈ Finset.Icc 1 T, N t := by
          rw [← Finset.sum_mul]
          field_simp [(Real.sqrt_pos.mpr cfg.constC1_pos).ne', cfg.one_sub_sqrt_gamma_pos.ne']
  rw [Finset.sum_add_distrib] at htotal
  linarith

end Papers.arxiv_2004_14180
