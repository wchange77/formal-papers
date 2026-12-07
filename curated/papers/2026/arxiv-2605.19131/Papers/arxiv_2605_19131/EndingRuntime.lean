module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Becker, Konstantinos Panagiotou,
   "Limit Laws for Consensus Protocols on the Complete Graph", arXiv:2605.19131 (v2),
   https://arxiv.org/abs/2605.19131v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19131.EndingPhase

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Uniform Ending-Phase Runtime Sandwich

This module proves the uniform ending-phase runtime sandwich
from Julian Becker and Konstantinos Panagiotou, *Limit Laws for Consensus Protocols on the Complete
Graph* (`arXiv:2605.19131v2`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_19131.exists_endingPhase_runtime_bounds_uniform`: uniform ending-phase
  runtime sandwich and `Opinion.X` domination across all `n ≥ 3` and `n^{-1/4} ≤ 1 - x ≤ δ₁`.
* `Papers.arxiv_2605_19131.exists_endingPhase_runtime_bounds_x₀`: threshold `x₀ ∈ (1 / 2, 1)`
  formulation matching Lemma 1.13.

## Source correspondence

* Section 1.2 (`\label{lem: lower and upper bound runtime 2}`, `main.tex:516–523`).
* Section 2 (`\label{subsec: runtime 2 proof}`, `main.tex:1015–1100`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_19131

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal NNReal ProbabilityTheory Topology

private lemma log_le_const_mul_rpow_eighth :
    ∃ C > 0, ∀ x : ℝ, 3 ≤ x → Real.log x ≤ C * x ^ (1 / 8 : ℝ) := by
  refine ⟨8, by norm_num, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have h1 : Real.log (x ^ (1 / 8 : ℝ)) ≤ x ^ (1 / 8 : ℝ) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos _)).trans (by linarith)
  rw [Real.log_rpow hx_pos] at h1
  linarith

/-! ### Uniform Ending-Phase Runtime Sandwich -/

private lemma exists_endingPhase_eps_functions {m : ℕ} {β r δ₀ : ℝ}
    (hm2 : 2 ≤ m) (hβ_pos : 0 < β) (hr_nn : 0 ≤ r) (hδ₀_pos : 0 < δ₀) :
    let C_β : ℝ := max |Real.log (β / 2)| |Real.log (2 * β)| / ((m : ℝ) - 1) + 1
    ∃ δ₁ ∈ Ioo (0 : ℝ) (1 / 2), ∃ epsPlus epsMinus : ℝ → ℝ,
      δ₁ ≤ δ₀ ∧ 1 ≤ C_β ∧
      (∀ {y : ℝ}, y ∈ Ioc (0 : ℝ) δ₁ →
        2 * C_β ≤ |Real.log y| ∧ |Real.log y| = -Real.log y ∧
        |Real.log (β + r * y)| / ((m : ℝ) - 1) ≤ C_β - 1 ∧
        |Real.log (β - r * y)| / ((m : ℝ) - 1) ≤ C_β - 1 ∧
        0 < β - r * y ∧ 0 < β + r * y ∧
        Real.logb (m : ℝ)
          (|Real.log y| / (|Real.log y| - Real.log (β + r * y) / ((m : ℝ) - 1))) ≤
            epsPlus (1 - y) ∧
        -epsMinus (1 - y) ≤ Real.logb (m : ℝ)
          (|Real.log y| / (|Real.log y| - Real.log (β - r * y) / ((m : ℝ) - 1)))) ∧
      (∀ x : ℝ, 0 ≤ epsPlus x ∧ epsPlus x ≤ 1 ∧ 0 ≤ epsMinus x ∧ epsMinus x ≤ 1) ∧
      Tendsto epsPlus (𝓝 1) (𝓝 0) ∧
      Tendsto epsMinus (𝓝 1) (𝓝 0) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) hm2
  have hm_sub_pos : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr hm1
  intro C_β
  have hC_β_ge1 : 1 ≤ C_β :=
    le_add_of_nonneg_left (div_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) hm_sub_pos.le)
  let δ₁ : ℝ := min (min δ₀ (1 / 4)) (min (β / (2 * (r + 1))) (Real.exp (-2 * C_β)))
  have hδ₁_pos : 0 < δ₁ := lt_min (lt_min hδ₀_pos (by norm_num))
    (lt_min (by positivity) (Real.exp_pos _))
  have hδ₁_lt_half : δ₁ < 1 / 2 :=
    ((min_le_left _ _).trans (min_le_right _ _) : δ₁ ≤ 1 / 4).trans_lt (by norm_num)
  have hδ₁_le_δ₀ : δ₁ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  classical
  let epsPlus : ℝ → ℝ := fun x ↦
    if x ∈ Ico (1 - δ₁) 1 then
      |Real.logb (m : ℝ) (|Real.log (1 - x)| /
        (|Real.log (1 - x)| - Real.log (β + r * (1 - x)) / ((m : ℝ) - 1)))|
    else 0
  let epsMinus : ℝ → ℝ := fun x ↦
    if x ∈ Ico (1 - δ₁) 1 then
      |Real.logb (m : ℝ)
        ((|Real.log (1 - x)| - Real.log (β - r * (1 - x)) / ((m : ℝ) - 1)) /
          |Real.log (1 - x)|)|
    else 0
  have hy_bounds : ∀ {y : ℝ}, y ∈ Ioc (0 : ℝ) δ₁ →
      2 * C_β ≤ |Real.log y| ∧ |Real.log y| = -Real.log y ∧
      |Real.log (β + r * y)| / ((m : ℝ) - 1) ≤ C_β - 1 ∧
      |Real.log (β - r * y)| / ((m : ℝ) - 1) ≤ C_β - 1 ∧
      0 < β - r * y ∧ 0 < β + r * y := fun {y} hy ↦ by
    have hy_exp : y ≤ Real.exp (-2 * C_β) :=
      hy.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hlog_y : Real.log y ≤ -2 * C_β :=
      (Real.log_le_log hy.1 hy_exp).trans_eq (Real.log_exp _)
    have hlog_neg : Real.log y < 0 := by linarith
    have habs_y : |Real.log y| = -Real.log y := abs_of_neg hlog_neg
    have hry : r * y ≤ β / 2 := by
      have hy_r : y ≤ β / (2 * (r + 1)) :=
        hy.2.trans ((min_le_right _ _).trans (min_le_left _ _))
      calc r * y ≤ r * (β / (2 * (r + 1))) := mul_le_mul_of_nonneg_left hy_r hr_nn
        _ = (r / (r + 1)) * (β / 2) := by field_simp [show r + 1 ≠ 0 by linarith]
        _ ≤ 1 * (β / 2) := mul_le_mul_of_nonneg_right
            ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
        _ = β / 2 := one_mul _
    have hlog_sandwich : ∀ {u : ℝ}, β / 2 ≤ u → u ≤ 2 * β →
        |Real.log u| / ((m : ℝ) - 1) ≤ C_β - 1 := fun {u} hlo hhi ↦ by
      have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hlo
      have hl1 : Real.log (β / 2) ≤ Real.log u := Real.log_le_log (by positivity) hlo
      have hl2 : Real.log u ≤ Real.log (2 * β) := Real.log_le_log hu_pos hhi
      have habs : |Real.log u| ≤ max |Real.log (β / 2)| |Real.log (2 * β)| :=
        abs_le.mpr ⟨by linarith [neg_abs_le (Real.log (β / 2)),
            le_max_left |Real.log (β / 2)| |Real.log (2 * β)|],
          by linarith [le_abs_self (Real.log (2 * β)),
            le_max_right |Real.log (β / 2)| |Real.log (2 * β)|]⟩
      dsimp only [C_β]
      rw [add_sub_cancel_right]
      exact div_le_div_of_nonneg_right habs hm_sub_pos.le
    exact ⟨by linarith, habs_y,
      hlog_sandwich (by linarith [mul_nonneg hr_nn hy.1.le]) (by linarith),
      hlog_sandwich (by linarith) (by linarith [mul_nonneg hr_nn hy.1.le]),
      by linarith, by linarith [mul_nonneg hr_nn hy.1.le]⟩
  have heps_le1 : ∀ x : ℝ, 0 ≤ epsPlus x ∧ epsPlus x ≤ 1 ∧ 0 ≤ epsMinus x ∧ epsMinus x ≤ 1 := by
    intro x
    by_cases hx : x ∈ Ico (1 - δ₁) 1
    · have hy : 1 - x ∈ Ioc (0 : ℝ) δ₁ := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      obtain ⟨h2C, _, hhi_c, hlo_c, _, _⟩ := hy_bounds hy
      set L := |Real.log (1 - x)|
      have hL_pos : 0 < L := by linarith
      set u_hi := Real.log (β + r * (1 - x)) / ((m : ℝ) - 1)
      set u_lo := Real.log (β - r * (1 - x)) / ((m : ℝ) - 1)
      have hu_hi : |u_hi| ≤ L / 2 := by rw [abs_div, abs_of_pos hm_sub_pos]; linarith
      have hu_lo : |u_lo| ≤ L / 2 := by rw [abs_div, abs_of_pos hm_sub_pos]; linarith
      have hlogb_bound : ∀ {q_val : ℝ}, (1 / 2 : ℝ) ≤ q_val → q_val ≤ 2 →
          |Real.logb (m : ℝ) q_val| ≤ 1 := fun {q_val} hq1 hq2 ↦ by
        have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        have hlo : -1 ≤ Real.logb (m : ℝ) q_val := by
          calc (-1 : ℝ) = Real.logb (m : ℝ) ((m : ℝ)⁻¹) := by
                rw [Real.logb_inv, Real.logb_self_eq_one hm1]
            _ ≤ Real.logb (m : ℝ) q_val := Real.logb_le_logb_of_le hm1 (inv_pos.mpr hm_pos)
                ((inv_anti₀ zero_lt_two hm_ge2).trans (by norm_num [one_div] at hq1 ⊢; exact hq1))
        have hhi : Real.logb (m : ℝ) q_val ≤ 1 := by
          calc Real.logb (m : ℝ) q_val ≤ Real.logb (m : ℝ) (m : ℝ) :=
                Real.logb_le_logb_of_le hm1 (by linarith) (hq2.trans hm_ge2)
            _ = 1 := Real.logb_self_eq_one hm1
        exact abs_le.mpr ⟨hlo, hhi⟩
      simp only [epsPlus, epsMinus, hx, ↓reduceIte]
      refine ⟨abs_nonneg _, hlogb_bound ?_ ?_, abs_nonneg _, hlogb_bound ?_ ?_⟩
      · rw [le_div_iff₀ (by linarith [(abs_le.mp hu_hi).2])]; linarith [(abs_le.mp hu_hi).1]
      · rw [div_le_iff₀ (by linarith [(abs_le.mp hu_hi).2])]; linarith [(abs_le.mp hu_hi).2]
      · rw [le_div_iff₀ hL_pos]; linarith [(abs_le.mp hu_lo).2]
      · rw [div_le_iff₀ hL_pos]; linarith [(abs_le.mp hu_lo).1]
    · simp only [epsPlus, epsMinus, hx, ↓reduceIte]; norm_num
  have htend_eps : Tendsto epsPlus (𝓝 1) (𝓝 0) ∧ Tendsto epsMinus (𝓝 1) (𝓝 0) := by
    have hlim_aux : ∀ (g : ℝ → ℝ),
        (∀ x ∈ Ioo (1 - δ₁) 1, 0 ≤ g x ∧
          g x ≤ |Real.logb (m : ℝ) (1 - C_β / |Real.log (1 - x)|)| +
            |Real.logb (m : ℝ) (1 + C_β / |Real.log (1 - x)|)|) →
        (∀ x : ℝ, 1 ≤ x → g x = 0) →
        Tendsto g (𝓝 1) (𝓝 0) := fun g hg_lt hg_ge ↦ by
      have huniv : 𝓝 (1 : ℝ) = 𝓝[<] 1 ⊔ 𝓝[≥] 1 := by
        rw [← nhdsWithin_union, Iio_union_Ici, nhdsWithin_univ]
      rw [huniv, tendsto_sup]
      refine ⟨?_, (tendsto_const_nhds (x := (0 : ℝ))).congr'
        (eventually_nhdsWithin_of_forall fun x hx ↦ (hg_ge x hx).symm)⟩
      have hsub_atTop : Tendsto (fun x : ℝ ↦ |Real.log (1 - x)|) (𝓝[<] 1) atTop := by
        have h1_nhds : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝 0) := by
          have hc : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) - 1)) :=
            (continuous_const.sub continuous_id').tendsto 1
          rw [sub_self] at hc
          exact hc.mono_left nhdsWithin_le_nhds
        have h1 : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1_nhds ?_
          filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1)
          exact sub_pos.mpr hx
        have h2 : Tendsto (fun y : ℝ ↦ -Real.log y) (𝓝[>] 0) atTop :=
          Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
        exact (h2.comp h1).congr' (by
          filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx
          dsimp only [Function.comp_apply]
          exact (abs_of_neg (Real.log_neg (sub_pos.mpr hx.2) (by linarith [hx.1]))).symm)
      have hdiv0 : Tendsto (fun x : ℝ ↦ C_β / |Real.log (1 - x)|) (𝓝[<] 1) (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsub_atTop
      have hlog_sub : Tendsto (fun x : ℝ ↦ |Real.logb (m : ℝ) (1 - C_β / |Real.log (1 - x)|)|)
          (𝓝[<] 1) (𝓝 0) := by
        have hc : ContinuousAt (fun u : ℝ ↦ |Real.logb (m : ℝ) u|) 1 :=
          continuous_abs.continuousAt.comp
            ((Real.continuousAt_log one_ne_zero).div_const _)
        simpa [Function.comp_def, Real.logb_one] using hc.tendsto.comp
          (by simpa using tendsto_const_nhds.sub hdiv0)
      have hlog_add : Tendsto (fun x : ℝ ↦ |Real.logb (m : ℝ) (1 + C_β / |Real.log (1 - x)|)|)
          (𝓝[<] 1) (𝓝 0) := by
        have hc : ContinuousAt (fun u : ℝ ↦ |Real.logb (m : ℝ) u|) 1 :=
          continuous_abs.continuousAt.comp
            ((Real.continuousAt_log one_ne_zero).div_const _)
        simpa [Function.comp_def, Real.logb_one] using hc.tendsto.comp
          (by simpa using tendsto_const_nhds.add hdiv0)
      have hmem : Ioo (1 - δ₁) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by linarith)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hlog_sub.add hlog_add)
        (by filter_upwards [hmem] with x hx; exact (hg_lt x hx).1)
        (by filter_upwards [hmem] with x hx; exact (hg_lt x hx).2)
    constructor
    · refine hlim_aux epsPlus (fun x hx ↦ ?_) (fun x hx ↦ by
        have hnot : x ∉ Ico (1 - δ₁) 1 := fun h ↦ not_lt_of_ge hx h.2
        simp only [epsPlus, hnot, ↓reduceIte])
      have hx_Ico : x ∈ Ico (1 - δ₁) 1 := ⟨hx.1.le, hx.2⟩
      obtain ⟨h2C, _, hhi_c, _, _, _⟩ := hy_bounds ⟨sub_pos.mpr hx.2, by linarith [hx.1]⟩
      set L := |Real.log (1 - x)|
      set u := Real.log (β + r * (1 - x)) / ((m : ℝ) - 1)
      have hL_pos : 0 < L := by linarith
      have hu_abs : |u| ≤ C_β := by rw [abs_div, abs_of_pos hm_sub_pos]; linarith
      have h1sub_pos : 0 < 1 - C_β / L := by rw [sub_pos, div_lt_one hL_pos]; linarith
      have hdenom_pos : 0 < L - u := by linarith [(abs_le.mp hu_abs).2]
      have hinv_eq : |Real.logb (m : ℝ) (L / (L - u))| = |Real.logb (m : ℝ) ((L - u) / L)| := by
        rw [show L / (L - u) = ((L - u) / L)⁻¹ by rw [inv_div], Real.logb_inv, abs_neg]
      have hlu_lo : 1 - C_β / L ≤ (L - u) / L := by
        rw [sub_div, div_self hL_pos.ne']
        linarith [div_le_div_of_nonneg_right (abs_le.mp hu_abs).2 hL_pos.le]
      have hlu_hi : (L - u) / L ≤ 1 + C_β / L := by
        rw [sub_div, div_self hL_pos.ne']
        have : -(u / L) ≤ C_β / L := by
          rw [← neg_div]
          exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hu_abs).1]) hL_pos.le
        linarith
      simp only [epsPlus, hx_Ico, ↓reduceIte]
      refine ⟨abs_nonneg _, ?_⟩
      rw [hinv_eq]
      have hmono_lo := Real.logb_le_logb_of_le hm1 h1sub_pos hlu_lo
      have hmono_hi := Real.logb_le_logb_of_le hm1 (div_pos hdenom_pos hL_pos) hlu_hi
      set a₁ := Real.logb (m : ℝ) (1 - C_β / L)
      set a₂ := Real.logb (m : ℝ) (1 + C_β / L)
      exact abs_le.mpr ⟨by linarith [neg_abs_le a₁, abs_nonneg a₂],
        by linarith [le_abs_self a₂, abs_nonneg a₁]⟩
    · refine hlim_aux epsMinus (fun x hx ↦ ?_) (fun x hx ↦ by
        have hnot : x ∉ Ico (1 - δ₁) 1 := fun h ↦ not_lt_of_ge hx h.2
        simp only [epsMinus, hnot, ↓reduceIte])
      have hx_Ico : x ∈ Ico (1 - δ₁) 1 := ⟨hx.1.le, hx.2⟩
      obtain ⟨h2C, _, _, hlo_c, _, _⟩ := hy_bounds ⟨sub_pos.mpr hx.2, by linarith [hx.1]⟩
      set L := |Real.log (1 - x)|
      set u := Real.log (β - r * (1 - x)) / ((m : ℝ) - 1)
      have hL_pos : 0 < L := by linarith
      have hu_abs : |u| ≤ C_β := by rw [abs_div, abs_of_pos hm_sub_pos]; linarith
      have h1sub_pos : 0 < 1 - C_β / L := by rw [sub_pos, div_lt_one hL_pos]; linarith
      have hdenom_pos : 0 < L - u := by linarith [(abs_le.mp hu_abs).2]
      have hlu_lo : 1 - C_β / L ≤ (L - u) / L := by
        rw [sub_div, div_self hL_pos.ne']
        linarith [div_le_div_of_nonneg_right (abs_le.mp hu_abs).2 hL_pos.le]
      have hlu_hi : (L - u) / L ≤ 1 + C_β / L := by
        rw [sub_div, div_self hL_pos.ne']
        have : -(u / L) ≤ C_β / L := by
          rw [← neg_div]
          exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hu_abs).1]) hL_pos.le
        linarith
      simp only [epsMinus, hx_Ico, ↓reduceIte]
      refine ⟨abs_nonneg _, ?_⟩
      have hmono_lo := Real.logb_le_logb_of_le hm1 h1sub_pos hlu_lo
      have hmono_hi := Real.logb_le_logb_of_le hm1 (div_pos hdenom_pos hL_pos) hlu_hi
      set a₁ := Real.logb (m : ℝ) (1 - C_β / L)
      set a₂ := Real.logb (m : ℝ) (1 + C_β / L)
      exact abs_le.mpr ⟨by linarith [neg_abs_le a₁, abs_nonneg a₂],
        by linarith [le_abs_self a₂, abs_nonneg a₁]⟩
  refine ⟨δ₁, ⟨hδ₁_pos, hδ₁_lt_half⟩, epsPlus, epsMinus, hδ₁_le_δ₀, hC_β_ge1,
    fun {y} hy ↦ ?_, heps_le1, htend_eps.1, htend_eps.2⟩
  obtain ⟨h2C, habs, hhi, hlo, hb1, hb2⟩ := hy_bounds hy
  have hx_mem : 1 - y ∈ Ico (1 - δ₁) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  refine ⟨h2C, habs, hhi, hlo, hb1, hb2, ?_, ?_⟩
  · simp only [epsPlus, hx_mem, ↓reduceIte, sub_sub_cancel]
    exact le_abs_self _
  · simp only [epsMinus, hx_mem, ↓reduceIte, sub_sub_cancel]
    set A_lo := |Real.log y| - Real.log (β - r * y) / ((m : ℝ) - 1)
    rw [show |Real.log y| / A_lo = (A_lo / |Real.log y|)⁻¹ by rw [inv_div],
      Real.logb_inv, neg_le_neg_iff]
    exact le_abs_self _

private lemma endingPhase_deterministic_ku_bound {f : ℝ → ℝ} {m : ℕ} {β r C_β : ℝ}
    (hm2 : 2 ≤ m) {n : ℕ} (hn1 : 1 ≤ n) (hlog_ge1 : 1 ≤ Real.log (n : ℝ))
    {y : ℝ} (hy_pos : 0 < y)
    (h2C : 2 * C_β ≤ |Real.log y|) (habs_y : |Real.log y| = -Real.log y)
    (hhi_c : |Real.log (β + r * y)| / ((m : ℝ) - 1) ≤ C_β - 1)
    (hβ_add_pos : 0 < β + r * y)
    {k_u : ℕ}
    (hit_hi : f^[k_u] y ≤ y ^ (m ^ k_u) * (β + r * y) ^ (((m : ℝ) ^ k_u - 1) / ((m : ℝ) - 1)))
    {θ_n : ℝ} (hθ_pos : 0 < θ_n)
    (hθ_eq : (Real.log (n : ℝ) / (m : ℝ)) * θ_n =
      2 * Real.log (Real.log (n : ℝ)) + C_β + Real.log 2)
    {ep : ℝ}
    (hep_ge : Real.logb (m : ℝ)
      (|Real.log y| / (|Real.log y| - Real.log (β + r * y) / ((m : ℝ) - 1))) ≤ ep)
    (hku_ge : Real.logb (m : ℝ) (Real.log (n : ℝ)) - Real.logb (m : ℝ) |Real.log y| + ep +
      Real.logb (m : ℝ) (1 + 2 * θ_n) - 1 ≤ (k_u : ℝ)) :
    f^[k_u] y * (n : ℝ) ≤ (1 / 2) * (endingCritThreshold m n / Real.log (n : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) hm2
  have hm_sub_pos : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr hm1
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog_ge1
  have hC_ge1 : 1 ≤ C_β := by
    have : 0 ≤ |Real.log (β + r * y)| / ((m : ℝ) - 1) :=
      div_nonneg (abs_nonneg _) hm_sub_pos.le
    linarith
  set L_y : ℝ := |Real.log y|
  have hLy_pos : 0 < L_y := by linarith
  set A_hi : ℝ := L_y - Real.log (β + r * y) / ((m : ℝ) - 1)
  have hA_hi_pos : 0 < A_hi := by
    have : Real.log (β + r * y) / ((m : ℝ) - 1) ≤ C_β - 1 :=
      (div_le_div_of_nonneg_right (le_abs_self _) hm_sub_pos.le).trans hhi_c
    linarith
  have hmpow_ku : (Real.log (n : ℝ) / ((m : ℝ) * L_y)) * (L_y / A_hi) * (1 + 2 * θ_n) ≤
      (m : ℝ) ^ k_u := by
    rw [← Real.rpow_natCast]
    have h1 : Real.logb (m : ℝ) (Real.log (n : ℝ)) - Real.logb (m : ℝ) L_y - 1 +
        Real.logb (m : ℝ) (L_y / A_hi) + Real.logb (m : ℝ) (1 + 2 * θ_n) ≤ (k_u : ℝ) := by
      linarith
    calc (Real.log (n : ℝ) / ((m : ℝ) * L_y)) * (L_y / A_hi) * (1 + 2 * θ_n)
        = (m : ℝ) ^ (Real.logb (m : ℝ) (Real.log (n : ℝ)) - Real.logb (m : ℝ) L_y - 1 +
            Real.logb (m : ℝ) (L_y / A_hi) + Real.logb (m : ℝ) (1 + 2 * θ_n)) := by
          rw [Real.rpow_add hm_pos, Real.rpow_add hm_pos, Real.rpow_sub hm_pos,
            Real.rpow_sub hm_pos, Real.rpow_one,
            Real.rpow_logb hm_pos hm1.ne' hlog_pos,
            Real.rpow_logb hm_pos hm1.ne' hLy_pos,
            Real.rpow_logb hm_pos hm1.ne' (div_pos hLy_pos hA_hi_pos),
            Real.rpow_logb hm_pos hm1.ne' (by linarith)]
          field_simp [hm_pos.ne', hLy_pos.ne']
      _ ≤ (m : ℝ) ^ (k_u : ℝ) := Real.rpow_le_rpow_of_exponent_le hm1.le h1
  have hprod_ge : Real.log (n : ℝ) / (m : ℝ) + 2 * Real.log (Real.log (n : ℝ)) +
      C_β + Real.log 2 ≤ (m : ℝ) ^ k_u * A_hi := by
    have hmA := mul_le_mul_of_nonneg_right hmpow_ku hA_hi_pos.le
    have hsimp : (Real.log (n : ℝ) / ((m : ℝ) * L_y)) * (L_y / A_hi) *
        (1 + 2 * θ_n) * A_hi = (Real.log (n : ℝ) / (m : ℝ)) * (1 + 2 * θ_n) := by
      field_simp [hm_pos.ne', hLy_pos.ne', hA_hi_pos.ne']
    have hθ_nn : 0 ≤ (Real.log (n : ℝ) / (m : ℝ)) * θ_n := by positivity
    linarith
  have hexp_form : y ^ (m ^ k_u) * (β + r * y) ^ (((m : ℝ) ^ k_u - 1) / ((m : ℝ) - 1)) =
      Real.exp (-((m : ℝ) ^ k_u * A_hi) - Real.log (β + r * y) / ((m : ℝ) - 1)) := by
    rw [Real.rpow_def_of_pos hβ_add_pos,
      show y ^ (m ^ k_u) = Real.exp ((m : ℝ) ^ k_u * Real.log y) by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hy_pos, Nat.cast_pow, mul_comm],
      ← Real.exp_add]
    congr 1; dsimp only [A_hi]; rw [habs_y]; field_simp [hm_sub_pos.ne']; ring
  have hub_c : -(Real.log (β + r * y) / ((m : ℝ) - 1)) ≤ C_β := by
    have h1 : -Real.log (β + r * y) / ((m : ℝ) - 1) ≤ C_β - 1 :=
      (div_le_div_of_nonneg_right (neg_le_abs _) hm_sub_pos.le).trans hhi_c
    rw [neg_div] at h1; linarith
  have hfrac : Real.log (n : ℝ) - Real.log (n : ℝ) / (m : ℝ) =
      (((m : ℝ) - 1) / (m : ℝ)) * Real.log (n : ℝ) := by
    field_simp [hm_pos.ne']
  calc f^[k_u] y * (n : ℝ)
      ≤ Real.exp (-((m : ℝ) ^ k_u * A_hi) - Real.log (β + r * y) / ((m : ℝ) - 1)) *
          Real.exp (Real.log (n : ℝ)) := by
        rw [Real.exp_log hnpos]
        exact mul_le_mul_of_nonneg_right (hit_hi.trans_eq hexp_form) hnpos.le
    _ = Real.exp (-((m : ℝ) ^ k_u * A_hi) - Real.log (β + r * y) / ((m : ℝ) - 1) +
          Real.log (n : ℝ)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((((m : ℝ) - 1) / (m : ℝ)) * Real.log (n : ℝ) -
          2 * Real.log (Real.log (n : ℝ)) - Real.log 2) := by
        refine Real.exp_le_exp.mpr ?_; linarith
    _ = (1 / 2) * (endingCritThreshold m n / (Real.log (n : ℝ)) ^ 2) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add,
          endingCritThreshold_def, Real.rpow_def_of_pos hnpos, mul_comm _ (Real.log (n : ℝ)),
          Real.exp_neg, Real.exp_neg, Real.exp_log zero_lt_two,
          show 2 * Real.log (Real.log (n : ℝ)) = Real.log ((Real.log (n : ℝ)) ^ 2) by
            rw [Real.log_pow]; push_cast; rfl,
          Real.exp_log (sq_pos_of_pos hlog_pos)]
        field_simp [hlog_pos.ne']
    _ ≤ (1 / 2) * (endingCritThreshold m n / Real.log (n : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine div_le_div_of_nonneg_left (by rw [endingCritThreshold_def]; positivity)
          hlog_pos ?_
        rw [sq]; exact le_mul_of_one_le_right hlog_pos.le hlog_ge1

private lemma endingPhase_deterministic_kl_bound {f : ℝ → ℝ} {m : ℕ} {β r C_β : ℝ}
    (hm2 : 2 ≤ m) {n : ℕ} (hn1 : 1 ≤ n) (hlog_ge1 : 1 ≤ Real.log (n : ℝ))
    {y : ℝ} (hy_pos : 0 < y)
    (h2C : 2 * C_β ≤ |Real.log y|) (habs_y : |Real.log y| = -Real.log y)
    (hlo_c : |Real.log (β - r * y)| / ((m : ℝ) - 1) ≤ C_β - 1)
    (hβ_sub_pos : 0 < β - r * y)
    {k_l : ℕ} (hit_lo : y ^ (m ^ k_l) * (β - r * y) ^ (((m : ℝ) ^ k_l - 1) / ((m : ℝ) - 1)) ≤
      f^[k_l] y)
    {θ_n : ℝ} (hθ_pos : 0 < θ_n) (hθ_lt : θ_n < 1 / 2)
    (hθ_eq : (Real.log (n : ℝ) / (m : ℝ)) * θ_n =
      2 * Real.log (Real.log (n : ℝ)) + C_β + Real.log 2)
    {em : ℝ}
    (hem_le : -em ≤ Real.logb (m : ℝ)
      (|Real.log y| / (|Real.log y| - Real.log (β - r * y) / ((m : ℝ) - 1))))
    (hkl_le : (k_l : ℝ) ≤ Real.logb (m : ℝ) (Real.log (n : ℝ)) - Real.logb (m : ℝ) |Real.log y| -
      em - Real.logb (m : ℝ) (1 + 2 * θ_n) - 1) :
    2 * (endingCritThreshold m n * Real.log (n : ℝ)) ≤ f^[k_l] y * (n : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) hm2
  have hm_sub_pos : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr hm1
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog_ge1
  have hC_ge1 : 1 ≤ C_β := by
    have : 0 ≤ |Real.log (β - r * y)| / ((m : ℝ) - 1) :=
      div_nonneg (abs_nonneg _) hm_sub_pos.le
    linarith
  set L_y : ℝ := |Real.log y|
  have hLy_pos : 0 < L_y := by linarith
  set A_lo : ℝ := L_y - Real.log (β - r * y) / ((m : ℝ) - 1)
  have hA_lo_pos : 0 < A_lo := by
    have : Real.log (β - r * y) / ((m : ℝ) - 1) ≤ C_β - 1 :=
      (div_le_div_of_nonneg_right (le_abs_self _) hm_sub_pos.le).trans hlo_c
    linarith
  have hinv_theta : (1 + 2 * θ_n)⁻¹ ≤ 1 - θ_n := by
    rw [inv_le_comm₀ (by linarith) (by linarith), inv_le_iff_one_le_mul₀ (by linarith)]
    have hsq : 2 * (θ_n * θ_n) ≤ θ_n := by
      calc 2 * (θ_n * θ_n) = (2 * θ_n) * θ_n := by ring
        _ ≤ 1 * θ_n := mul_le_mul_of_nonneg_right (by linarith) hθ_pos.le
        _ = θ_n := one_mul _
    linarith [show (1 - θ_n) * (1 + 2 * θ_n) = 1 + θ_n - 2 * (θ_n * θ_n) by ring]
  have hmpow_kl : (m : ℝ) ^ k_l ≤
      (Real.log (n : ℝ) / ((m : ℝ) * L_y)) * (L_y / A_lo) * (1 - θ_n) := by
    rw [← Real.rpow_natCast]
    have h1 : (k_l : ℝ) ≤ Real.logb (m : ℝ) (Real.log (n : ℝ)) - Real.logb (m : ℝ) L_y - 1 +
        Real.logb (m : ℝ) (L_y / A_lo) - Real.logb (m : ℝ) (1 + 2 * θ_n) := by linarith
    calc (m : ℝ) ^ (k_l : ℝ)
        ≤ (m : ℝ) ^ (Real.logb (m : ℝ) (Real.log (n : ℝ)) - Real.logb (m : ℝ) L_y - 1 +
            Real.logb (m : ℝ) (L_y / A_lo) - Real.logb (m : ℝ) (1 + 2 * θ_n)) :=
          Real.rpow_le_rpow_of_exponent_le hm1.le h1
      _ = (Real.log (n : ℝ) / ((m : ℝ) * L_y)) * (L_y / A_lo) * (1 + 2 * θ_n)⁻¹ := by
          rw [Real.rpow_sub hm_pos, Real.rpow_add hm_pos, Real.rpow_sub hm_pos,
            Real.rpow_sub hm_pos, Real.rpow_one,
            Real.rpow_logb hm_pos hm1.ne' hlog_pos,
            Real.rpow_logb hm_pos hm1.ne' hLy_pos,
            Real.rpow_logb hm_pos hm1.ne' (div_pos hLy_pos hA_lo_pos),
            Real.rpow_logb hm_pos hm1.ne' (by linarith)]
          field_simp [hm_pos.ne', hLy_pos.ne']
      _ ≤ (Real.log (n : ℝ) / ((m : ℝ) * L_y)) * (L_y / A_lo) * (1 - θ_n) :=
          mul_le_mul_of_nonneg_left hinv_theta (by positivity)
  have hprod_le : (m : ℝ) ^ k_l * A_lo ≤
      Real.log (n : ℝ) / (m : ℝ) - 2 * Real.log (Real.log (n : ℝ)) - C_β - Real.log 2 := by
    have hmA := mul_le_mul_of_nonneg_right hmpow_kl hA_lo_pos.le
    have hsimp : (Real.log (n : ℝ) / ((m : ℝ) * L_y)) * (L_y / A_lo) * (1 - θ_n) * A_lo =
        (Real.log (n : ℝ) / (m : ℝ)) * (1 - θ_n) := by
      field_simp [hm_pos.ne', hLy_pos.ne', hA_lo_pos.ne']
    linarith
  have hexp_form :
      y ^ (m ^ k_l) * (β - r * y) ^ (((m : ℝ) ^ k_l - 1) / ((m : ℝ) - 1)) =
        Real.exp (-((m : ℝ) ^ k_l * A_lo) - Real.log (β - r * y) / ((m : ℝ) - 1)) := by
    rw [Real.rpow_def_of_pos hβ_sub_pos,
      show y ^ (m ^ k_l) = Real.exp ((m : ℝ) ^ k_l * Real.log y) by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hy_pos, Nat.cast_pow, mul_comm],
      ← Real.exp_add]
    congr 1; dsimp only [A_lo]; rw [habs_y]; field_simp [hm_sub_pos.ne']; ring
  have hlb_c : -C_β ≤ -(Real.log (β - r * y) / ((m : ℝ) - 1)) := by
    have h1 : Real.log (β - r * y) / ((m : ℝ) - 1) ≤ C_β - 1 :=
      (div_le_div_of_nonneg_right (le_abs_self _) hm_sub_pos.le).trans hlo_c
    linarith
  have hfrac : Real.log (n : ℝ) - Real.log (n : ℝ) / (m : ℝ) =
      (((m : ℝ) - 1) / (m : ℝ)) * Real.log (n : ℝ) := by
    field_simp [hm_pos.ne']
  calc 2 * (endingCritThreshold m n * Real.log (n : ℝ))
      ≤ 2 * endingCritThreshold m n * (Real.log (n : ℝ)) ^ 2 := by
        have hcrit_nn : 0 ≤ 2 * endingCritThreshold m n := by
          rw [endingCritThreshold_def]; positivity
        rw [← mul_assoc, sq]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hlog_pos.le hlog_ge1) hcrit_nn
    _ = Real.exp ((((m : ℝ) - 1) / (m : ℝ)) * Real.log (n : ℝ) +
          2 * Real.log (Real.log (n : ℝ)) + Real.log 2) := by
        rw [Real.exp_add, Real.exp_add, endingCritThreshold_def,
          Real.rpow_def_of_pos hnpos, mul_comm _ (Real.log (n : ℝ)),
          Real.exp_log zero_lt_two,
          show 2 * Real.log (Real.log (n : ℝ)) = Real.log ((Real.log (n : ℝ)) ^ 2) by
            rw [Real.log_pow]; push_cast; rfl,
          Real.exp_log (sq_pos_of_pos hlog_pos)]
        ring
    _ ≤ Real.exp (-((m : ℝ) ^ k_l * A_lo) - Real.log (β - r * y) / ((m : ℝ) - 1) +
          Real.log (n : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_; linarith
    _ = Real.exp (-((m : ℝ) ^ k_l * A_lo) - Real.log (β - r * y) / ((m : ℝ) - 1)) *
          (n : ℝ) := by rw [Real.exp_add, Real.exp_log hnpos]
    _ ≤ f^[k_l] y * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (hexp_form.symm.trans_le hit_lo) hnpos.le

/-- Uniform ending-phase runtime sandwich (`\label{lem: lower and upper bound runtime 2}`,
`main.tex:516–523, 1040–1095`): there exist `δ₁ ∈ (0, 1 / 2)`, functions `epsPlus, epsMinus : ℝ → ℝ`
tending to `0` at `1`, and deterministic sequences `eta, q : ℕ → ℝ` tending to `0` as `n → ∞` such
that for every `n ≥ 3`, every `x ∈ ℝ` satisfying `n^{-1/4} ≤ 1 - x ≤ δ₁`, and every consensus
process `(X, P)` starting at `x n`, with probability at least `1 - q n`:
1. `dominatingOpinion n X ω = some Opinion.X`,
2. `⌈log_m ln n - log_m |ln(1 - x)| - epsMinus x - eta n⌉ ≤ R_n(x n)`, and
3. `R_n(x n) ≤ ⌈log_m ln n - log_m |ln(1 - x)| + epsPlus x + eta n⌉`. -/
theorem exists_endingPhase_runtime_bounds_uniform {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) :
    ∃ δ₁ ∈ Ioo (0 : ℝ) (1 / 2), ∃ epsPlus epsMinus : ℝ → ℝ, ∃ eta q : ℕ → ℝ,
      Tendsto epsPlus (𝓝 1) (𝓝 0) ∧
      Tendsto epsMinus (𝓝 1) (𝓝 0) ∧
      Tendsto eta atTop (𝓝 0) ∧
      Tendsto q atTop (𝓝 0) ∧
      (∀ x, 0 ≤ epsPlus x ∧ 0 ≤ epsMinus x) ∧
      ∀ {n : ℕ}, 3 ≤ n → ∀ {x : ℝ},
        (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 - x → 1 - x ≤ δ₁ →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω},
          IsConsensusProcess f n (x * (n : ℝ)) X P →
          1 - q n ≤ P.real {ω |
            dominatingOpinion n X ω = some Opinion.X ∧
            ⌈Real.logb (m : ℝ) (Real.log (n : ℝ)) - Real.logb (m : ℝ) |Real.log (1 - x)| -
              epsMinus x - eta n⌉ ≤ (consensusTime n X ω : ℤ) ∧
            (consensusTime n X ω : ℤ) ≤
              ⌈Real.logb (m : ℝ) (Real.log (n : ℝ)) - Real.logb (m : ℝ) |Real.log (1 - x)| +
                epsPlus x + eta n⌉} := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hf.m_pos
  have hm1 : (1 : ℝ) < (m : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) hf.two_le_m
  obtain ⟨δ₀, hδ₀_pos, _, r, hr_nn, hiter⟩ := hf.exists_iterate_monomial_bounds
  let C_β : ℝ := max |Real.log (β / 2)| |Real.log (2 * β)| / ((m : ℝ) - 1) + 1
  obtain ⟨δ₁, ⟨hδ₁_pos, hδ₁_lt_half⟩, epsPlus, epsMinus, hδ₁_le_δ₀, hC_β_ge1, hy_bounds,
    heps_le1, htend_epsP, htend_epsM⟩ :=
    exists_endingPhase_eps_functions hf.two_le_m hf.beta_pos hr_nn hδ₀_pos
  let θ : ℕ → ℝ := fun n ↦
    (m : ℝ) * (2 * Real.log (Real.log (n : ℝ)) + C_β + Real.log 2) / Real.log (n : ℝ)
  let eta : ℕ → ℝ := fun n ↦ if 3 ≤ n then Real.logb (m : ℝ) (1 + 2 * θ n) else 0
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hθ_tend : Tendsto θ atTop (𝓝 0) := by
    have hll_div : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
        atTop (𝓝 0) := by
      have hrpow0 : Tendsto (fun n : ℕ ↦ 2 * (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ)))
          atTop (𝓝 0) := by
        simpa [mul_zero] using
          ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlog_atTop).const_mul 2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow0 ?_ ?_
      · filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn3
        have hn3' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        have hl1 : 1 ≤ Real.log (n : ℝ) := by
          have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (he3.trans hn3')
        exact div_nonneg (Real.log_nonneg hl1) (by linarith)
      · filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn3
        have hn3' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        have hl_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
        have hhalf : Real.log ((Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) ≤
            (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) :=
          (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
        rw [Real.log_rpow hl_pos] at hhalf
        calc Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)
            ≤ (2 * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) / Real.log (n : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hl_pos.le
          _ = 2 * ((Real.log (n : ℝ)) ^ (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ (-(1 : ℝ))) := by
              rw [div_eq_mul_inv, Real.rpow_neg_one]; ring
          _ = 2 * (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ)) := by
              rw [← Real.rpow_add hl_pos]; norm_num
    have hconst_div : Tendsto (fun n : ℕ ↦ (C_β + Real.log 2) / Real.log (n : ℝ))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog_atTop
    have hcomb : Tendsto (fun n : ℕ ↦
        (m : ℝ) * (2 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) +
          (C_β + Real.log 2) / Real.log (n : ℝ))) atTop (𝓝 0) := by
      simpa using ((hll_div.const_mul 2).add hconst_div).const_mul (m : ℝ)
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with n _
    dsimp only [θ]; ring
  have heta_tend : Tendsto eta atTop (𝓝 0) := by
    have hc : ContinuousAt (fun u : ℝ ↦ Real.logb (m : ℝ) u) 1 :=
      (Real.continuousAt_log one_ne_zero).div_const _
    have h1 : Tendsto (fun n : ℕ ↦ Real.logb (m : ℝ) (1 + 2 * θ n)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.logb_one] using hc.tendsto.comp
        (by simpa using tendsto_const_nhds.add (hθ_tend.const_mul 2))
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn3
    simp [eta, hn3]
  obtain ⟨q_conc, hq_conc, hconc_prob⟩ := endingPhase_concentration_uniform hf
  obtain ⟨c_l_thr, hc_l_thr, hthr_zero⟩ := threshold_critical_zero_prob_le hf
  obtain ⟨c_u_thr, hc_u_thr, hthr_pos⟩ := threshold_critical_pos_prob_le hf
  have hcrit_dom : ∀ᶠ n : ℕ in atTop,
      6 * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) ≤ endingCritThreshold m n := by
    obtain ⟨C_lg, hC_lg, hlg_bd⟩ := log_le_const_mul_rpow_eighth
    filter_upwards [eventually_ge_atTop (3 : ℕ),
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
        tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (6 * C_lg))]
      with n hn3 hn_lg
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hn3' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hf.two_le_m
    have hexp_ge : 1 / 2 ≤ ((m : ℝ) - 1) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]; linarith
    have hlog_le : Real.log (n : ℝ) ≤ C_lg * (n : ℝ) ^ (1 / 8 : ℝ) := hlg_bd (n : ℝ) hn3'
    calc 6 * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ)
        ≤ 6 * (n : ℝ) ^ (1 / 4 : ℝ) * (C_lg * (n : ℝ) ^ (1 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = (6 * C_lg) * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)) := by ring
      _ ≤ (n : ℝ) ^ (1 / 8 : ℝ) * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_right hn_lg (by positivity)
      _ = (n : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hnpos, ← Real.rpow_add hnpos]; norm_num
      _ ≤ endingCritThreshold m n := by
          rw [endingCritThreshold_def]
          exact Real.rpow_le_rpow_of_exponent_le hn1 hexp_ge
  obtain ⟨N_end, hN_end⟩ := eventually_atTop.mp <|
    (eventually_ge_atTop (3 : ℕ)).and <|
      (hθ_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and <|
        (heta_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))).and <|
          (((Real.tendsto_log_atTop.comp hlog_atTop).atTop_div_const
            (Real.log_pos hm1)).eventually (eventually_ge_atTop (3 : ℝ))).and <|
            (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
              tendsto_natCast_atTop_atTop).eventually
                (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))).and hcrit_dom
  let q_raw : ℕ → ℝ := fun n ↦
    q_conc n + c_u_thr * ((Real.log (n : ℝ)) ^ m)⁻¹ +
      Real.exp (-c_l_thr * (Real.log (n : ℝ)) ^ m)
  have hq_raw_tend : Tendsto q_raw atTop (𝓝 0) := by
    have hpow_atTop : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ m) atTop atTop :=
      (tendsto_pow_atTop hf.m_pos.ne').comp hlog_atTop
    have ht2 : Tendsto (fun n : ℕ ↦ c_u_thr * ((Real.log (n : ℝ)) ^ m)⁻¹) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_inv_atTop_zero.comp hpow_atTop).const_mul c_u_thr
    have ht3 : Tendsto (fun n : ℕ ↦ Real.exp (-c_l_thr * (Real.log (n : ℝ)) ^ m))
        atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      simpa [Function.comp_def, neg_mul] using
        Filter.tendsto_neg_atTop_atBot.comp (hpow_atTop.const_mul_atTop hc_l_thr)
    simpa [q_raw] using (hq_conc.add ht2).add ht3
  let q : ℕ → ℝ := fun n ↦ if n < N_end then 1 else q_raw n
  have hq_tend : Tendsto q atTop (𝓝 0) := by
    refine hq_raw_tend.congr' ?_
    filter_upwards [eventually_ge_atTop N_end] with n hn
    simp [q, not_lt.mpr hn]
  refine ⟨δ₁, ⟨hδ₁_pos, hδ₁_lt_half⟩, epsPlus, epsMinus, eta, q, htend_epsP, htend_epsM,
    heta_tend, hq_tend, fun x ↦ ⟨(heps_le1 x).1, (heps_le1 x).2.2.1⟩,
    fun {n} hn3_in {x} hy_lo hy_hi {Ω} _ {X P} hX ↦ ?_⟩
  let _ := hX.isProbabilityMeasure
  by_cases hn_lt : n < N_end
  · simp [q, hn_lt, measureReal_nonneg]
  · simp only [q, hn_lt, ↓reduceIte]
    obtain ⟨_, hθ_lt, heta_lt, hlogb_ge3, hn20_lt, hcrit_n⟩ := hN_end n (not_lt.mp hn_lt)
    dsimp only [Function.comp_apply] at hθ_lt heta_lt hlogb_ge3 hn20_lt
    have hn1 : 1 ≤ n := by omega
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hn3' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3_in
    have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
      have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (he3.trans hn3')
    have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog_ge1
    set y : ℝ := 1 - x
    have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_lo
    have hy_Ioc : y ∈ Ioc (0 : ℝ) δ₁ := ⟨hy_pos, hy_hi⟩
    have hx_mem : x ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by linarith [hδ₁_lt_half], by linarith⟩
    have hx₀_Icc : x * (n : ℝ) ∈ Icc (0 : ℝ) (n : ℝ) :=
      ⟨mul_nonneg (by linarith [hx_mem.1]) hnpos.le, mul_le_of_le_one_left hnpos.le hx_mem.2.le⟩
    have hy₀_Icc : (n : ℝ) - x * (n : ℝ) ∈ Icc (0 : ℝ) (n : ℝ) :=
      ⟨by linarith [hx₀_Icc.2], by linarith [hx₀_Icc.1]⟩
    set Y : ℕ → Ω → ℝ := minorityCount n X
    have hY : IsConsensusProcess f n ((n : ℝ) - x * (n : ℝ)) Y P :=
      hX.minorityCount hf.mapsTo hf.symm hn1 hx₀_Icc
    obtain ⟨h2C, habs_y, hhi_c, hlo_c, hβ_sub_pos, hβ_add_pos, hep_ge_y, hem_le_y⟩ :=
      hy_bounds hy_Ioc
    rw [show 1 - y = x by dsimp only [y]; ring] at hep_ge_y hem_le_y
    set L_y : ℝ := |Real.log y|
    have hLy_pos : 0 < L_y := lt_of_lt_of_le (by linarith) h2C
    have hLy_gt1 : 1 < L_y := by linarith [hC_β_ge1]
    have hLy_le_quarter : L_y ≤ (1 / 4) * Real.log (n : ℝ) := by
      have hl : -(1 / 4 : ℝ) * Real.log (n : ℝ) ≤ Real.log y := by
        have h := Real.log_le_log (by positivity) hy_lo
        rwa [Real.log_rpow hnpos] at h
      linarith [habs_y]
    have hθ_pos : 0 < θ n := by
      dsimp only [θ]
      have hll_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hlog_ge1
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      exact div_pos (mul_pos hm_pos (by linarith)) hlog_pos
    have hθ_eq : (Real.log (n : ℝ) / (m : ℝ)) * θ n =
        2 * Real.log (Real.log (n : ℝ)) + C_β + Real.log 2 := by
      dsimp only [θ]; field_simp [hm_pos.ne', hlog_pos.ne']
    have heta_eq : eta n = Real.logb (m : ℝ) (1 + 2 * θ n) := by simp [eta, hn3_in]
    have heta_nn : 0 ≤ eta n := by rw [heta_eq]; exact Real.logb_nonneg hm1 (by linarith)
    set B_u : ℝ := Real.logb (m : ℝ) (Real.log (n : ℝ)) - Real.logb (m : ℝ) L_y +
      epsPlus x + eta n
    set B_l : ℝ := Real.logb (m : ℝ) (Real.log (n : ℝ)) - Real.logb (m : ℝ) L_y -
      epsMinus x - eta n
    have hBu_pos : 0 < B_u := by
      have hlt_logb : Real.logb (m : ℝ) L_y < Real.logb (m : ℝ) (Real.log (n : ℝ)) :=
        Real.logb_lt_logb hm1 hLy_pos (by linarith)
      linarith [(heps_le1 x).1, heta_nn]
    have hBu_ceil_pos : (1 : ℤ) ≤ ⌈B_u⌉ := Int.one_le_ceil_iff.mpr hBu_pos
    set k_u : ℕ := (⌈B_u⌉ - 1).toNat
    have hku_cast : ((k_u + 1 : ℕ) : ℤ) = ⌈B_u⌉ := by omega
    have hku_ge : B_u - 1 ≤ (k_u : ℝ) := by
      have h1 : B_u ≤ (⌈B_u⌉ : ℝ) := Int.le_ceil B_u
      have h2 : (⌈B_u⌉ : ℝ) = (k_u : ℝ) + 1 := by exact_mod_cast hku_cast.symm
      linarith
    have hku_hor : k_u ≤ endingHorizon m n := by
      have hlogb_Ly_pos : 0 < Real.logb (m : ℝ) L_y := Real.logb_pos hm1 hLy_gt1
      have hBu_hi : B_u ≤ Real.logb (m : ℝ) (Real.log (n : ℝ)) + 2 := by
        linarith [(heps_le1 x).2.1, mem_Iio.mp heta_lt]
      have hku_lt : (k_u : ℝ) < 2 * Real.logb (m : ℝ) (Real.log (n : ℝ)) := by
        have h1 : (⌈B_u⌉ : ℝ) < B_u + 1 := Int.ceil_lt_add_one B_u
        have h2 : (⌈B_u⌉ : ℝ) = (k_u : ℝ) + 1 := by exact_mod_cast hku_cast.symm
        have h3 : (3 : ℝ) ≤ Real.logb (m : ℝ) (Real.log (n : ℝ)) := by
          simpa [Real.logb] using hlogb_ge3
        linarith
      rw [endingHorizon_def]
      exact Nat.le_floor hku_lt.le
    have hit_y := (hiter y ⟨hy_pos, hy_hi.trans hδ₁_le_δ₀⟩).2
    have hf_ku : f^[k_u] y * (n : ℝ) ≤ (1 / 2) * (endingCritThreshold m n / Real.log (n : ℝ)) :=
      endingPhase_deterministic_ku_bound hf.two_le_m hn1 hlog_ge1 hy_pos h2C habs_y hhi_c
        hβ_add_pos (hit_y k_u).2 hθ_pos hθ_eq hep_ge_y
        (by dsimp only [B_u] at hku_ge; rwa [heta_eq] at hku_ge)
    set k_l_opt : ℕ := if 2 ≤ ⌈B_l⌉ then (⌈B_l⌉ - 2).toNat else 0
    let E_conc : Set Ω := {ω | ∀ t ≤ endingHorizon m n,
      |Y (0 + t) ω - f^[t] (Y 0 ω / (n : ℝ)) * (n : ℝ)| ≤
        max (Y (0 + t) ω * (n : ℝ) ^ (-(1 / 20 : ℝ))) ((n : ℝ) ^ (1 / 4 : ℝ))}
    let E_pos_bad : Set Ω :=
      {ω | Y k_u ω ≤ endingCritThreshold m n / Real.log (n : ℝ)} ∩ {ω | 0 < Y (k_u + 1) ω}
    let E_zero_bad : Set Ω :=
      {ω | endingCritThreshold m n * Real.log (n : ℝ) ≤ Y k_l_opt ω} ∩
        {ω | Y (k_l_opt + 1) ω = 0}
    let E_ae : Set Ω := {ω |
      Y 0 ω = (n : ℝ) - x * (n : ℝ) ∧
      Y (k_u + 1) ω ∈ Icc (0 : ℝ) (n : ℝ) ∧
      Y (k_l_opt + 1) ω ∈ Icc (0 : ℝ) (n : ℝ) ∧
      (X (k_u + 1) ω = (n : ℝ) → dominatingOpinion n X ω = some Opinion.X) ∧
      (consensusTime n X ω ≤ k_u + 1 ↔ majorityCount n X (k_u + 1) ω = (n : ℝ)) ∧
      (0 < consensusTime n X ω ↔ majorityCount n X 0 ω < (n : ℝ)) ∧
      (k_l_opt + 1 < consensusTime n X ω ↔ majorityCount n X (k_l_opt + 1) ω < (n : ℝ)) ∧
      (∀ t u : ℕ, t ≤ u → X t ω = 0 → X u ω = 0)}
    have hae_univ : E_ae =ᵐ[P] Set.univ := by
      filter_upwards [hY.eval_zero_ae,
        hY.eval_mem_Icc_ae hy₀_Icc (k_u + 1),
        hY.eval_mem_Icc_ae hy₀_Icc (k_l_opt + 1),
        hX.dominatingOpinion_eq_some_X_of_eval_ae hf.mapsTo hf.apply_zero hf.apply_one hn1
          (k_u + 1),
        hX.consensusTime_le_iff_majorityCount_ae hf.mapsTo hf.apply_zero hf.apply_one hn1
          (k_u + 1),
        hX.lt_consensusTime_iff_majorityCount_ae hf.mapsTo hf.apply_zero hf.apply_one hn1 hx₀_Icc 0,
        hX.lt_consensusTime_iff_majorityCount_ae hf.mapsTo hf.apply_zero hf.apply_one hn1 hx₀_Icc
          (k_l_opt + 1),
        hX.absorbing_zero_ae hf.mapsTo hf.apply_zero hn1]
        with ω h1 h2 h3 h4 h5 h6 h7 h8
      exact iff_true_intro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    let E_good : Set Ω := (E_conc ∩ E_pos_badᶜ ∩ E_zero_badᶜ) ∩ E_ae
    have hgood_prob : 1 - q_raw n ≤ P.real E_good := by
      have h1 : 1 - q_conc n ≤ P.real E_conc := hconc_prob hn1 hy₀_Icc hY 0
      have h2 : P.real E_pos_bad ≤ c_u_thr * ((Real.log (n : ℝ)) ^ m)⁻¹ :=
        hthr_pos (by omega) hy₀_Icc hY k_u
      have h3 : P.real E_zero_bad ≤ Real.exp (-c_l_thr * (Real.log (n : ℝ)) ^ m) :=
        hthr_zero (by omega) hy₀_Icc hY k_l_opt
      have hae_good : E_good =ᵐ[P] E_conc ∩ (E_pos_badᶜ ∩ E_zero_badᶜ) := by
        filter_upwards [hae_univ] with ω hω
        simp [E_good, inter_assoc, show ω ∈ E_ae from hω.mpr (mem_univ ω)]
      rw [measureReal_congr hae_good]
      have hcompl_cz : (E_pos_badᶜ ∩ E_zero_badᶜ)ᶜ = E_pos_bad ∪ E_zero_bad := by
        ext ω; simp
      have hle_sum : P.real E_conc ≤
          P.real (E_conc ∩ (E_pos_badᶜ ∩ E_zero_badᶜ)) +
            P.real (E_pos_badᶜ ∩ E_zero_badᶜ)ᶜ := by
        calc P.real E_conc
            ≤ P.real ((E_conc ∩ (E_pos_badᶜ ∩ E_zero_badᶜ)) ∪ (E_pos_badᶜ ∩ E_zero_badᶜ)ᶜ) :=
              measureReal_mono fun ω hω ↦ by
                by_cases hc : ω ∈ E_pos_badᶜ ∩ E_zero_badᶜ
                exacts [Or.inl ⟨hω, hc⟩, Or.inr hc]
          _ ≤ P.real (E_conc ∩ (E_pos_badᶜ ∩ E_zero_badᶜ)) +
                P.real (E_pos_badᶜ ∩ E_zero_badᶜ)ᶜ := measureReal_union_le _ _
      have hub_cz : P.real (E_pos_badᶜ ∩ E_zero_badᶜ)ᶜ ≤ P.real E_pos_bad + P.real E_zero_bad := by
        rw [hcompl_cz]; exact measureReal_union_le _ _
      dsimp only [q_raw]
      linarith
    refine hgood_prob.trans (measureReal_mono fun ω ⟨⟨⟨hconc_ω, hpos_ω⟩, hzero_ω⟩, hae_ω⟩ ↦ ?_)
    obtain ⟨hY0, hYku1_Icc, hYkl1_Icc, hdom_if, hR_le_ku, hR_pos_iff, hR_gt_kl, habs0⟩ := hae_ω
    have hY0_div : Y 0 ω / (n : ℝ) = y := by
      rw [hY0]; dsimp only [y]; field_simp [hnpos.ne']
    have hYku_le : Y k_u ω ≤ endingCritThreshold m n / Real.log (n : ℝ) := by
      have hc_ku := hconc_ω k_u hku_hor
      simp only [Nat.zero_add, hY0_div] at hc_ku
      have hc_hi := (abs_le.mp hc_ku).2
      have hn14_le : (n : ℝ) ^ (1 / 4 : ℝ) ≤
          (1 / 6) * (endingCritThreshold m n / Real.log (n : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hlog_pos]
        linarith
      rcases le_total (Y k_u ω * (n : ℝ) ^ (-(1 / 20 : ℝ))) ((n : ℝ) ^ (1 / 4 : ℝ)) with hmx | hmx
      · rw [max_eq_right hmx] at hc_hi
        have hA_nn : 0 ≤ endingCritThreshold m n / Real.log (n : ℝ) := by
          have hn14_nn : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
          linarith [hn14_nn.trans hn14_le]
        linarith [hc_hi.trans hn14_le, hf_ku, hA_nn]
      · rw [max_eq_left hmx] at hc_hi
        have hYku_nn : 0 ≤ Y k_u ω :=
          nonneg_of_mul_nonneg_left ((by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ)).trans hmx)
            (by positivity)
        have h13 : Y k_u ω * (n : ℝ) ^ (-(1 / 20 : ℝ)) ≤ Y k_u ω * (1 / 3) :=
          mul_le_mul_of_nonneg_left (mem_Iio.mp hn20_lt).le hYku_nn
        linarith [hf_ku]
    have hYku1_zero : Y (k_u + 1) ω = 0 := by
      by_contra hne
      exact hpos_ω ⟨hYku_le, lt_of_le_of_ne hYku1_Icc.1 (Ne.symm hne)⟩
    have hXku1_n : X (k_u + 1) ω = (n : ℝ) := by
      dsimp only [Y] at hYku1_zero; rw [minorityCount_apply] at hYku1_zero; linarith
    have hdom_X : dominatingOpinion n X ω = some Opinion.X := hdom_if hXku1_n
    have hR_upper : (consensusTime n X ω : ℤ) ≤ ⌈B_u⌉ := by
      have hm_n : majorityCount n X (k_u + 1) ω = (n : ℝ) := by
        rw [majorityCount_apply, hXku1_n, sub_self, max_eq_left hnpos.le]
      have hle : consensusTime n X ω ≤ k_u + 1 := hR_le_ku.mpr hm_n
      rw [← hku_cast]; exact_mod_cast hle
    refine ⟨hdom_X, ?_, hR_upper⟩
    by_cases hBl2 : 2 ≤ ⌈B_l⌉
    · have hkl_def : k_l_opt = (⌈B_l⌉ - 2).toNat := by simp only [k_l_opt, hBl2, ↓reduceIte]
      have hkl_cast : ((k_l_opt + 2 : ℕ) : ℤ) = ⌈B_l⌉ := by omega
      have hkl_lt : (k_l_opt : ℝ) < B_l - 1 := by
        have h1 : (⌈B_l⌉ : ℝ) < B_l + 1 := Int.ceil_lt_add_one B_l
        have h2 : (⌈B_l⌉ : ℝ) = (k_l_opt : ℝ) + 2 := by exact_mod_cast hkl_cast.symm
        linarith
      have hBl_le_Bu : B_l ≤ B_u := by
        dsimp only [B_l, B_u]; linarith [(heps_le1 x).1, (heps_le1 x).2.2.1, heta_nn]
      have hkl_le_ku : k_l_opt + 1 ≤ k_u + 1 := by
        have hceil_le : ⌈B_l⌉ ≤ ⌈B_u⌉ := Int.ceil_mono hBl_le_Bu
        omega
      have hkl_hor : k_l_opt ≤ endingHorizon m n := (Nat.le_of_succ_le_succ hkl_le_ku).trans hku_hor
      have hf_kl : 2 * (endingCritThreshold m n * Real.log (n : ℝ)) ≤ f^[k_l_opt] y * (n : ℝ) :=
        endingPhase_deterministic_kl_bound hf.two_le_m hn1 hlog_ge1 hy_pos h2C habs_y hlo_c
          hβ_sub_pos (hit_y k_l_opt).1 hθ_pos (mem_Iio.mp hθ_lt) hθ_eq hem_le_y
          (by dsimp only [B_l] at hkl_lt; rw [heta_eq] at hkl_lt; exact hkl_lt.le)
      have hYkl_ge : endingCritThreshold m n * Real.log (n : ℝ) ≤ Y k_l_opt ω := by
        have hc_kl := hconc_ω k_l_opt hkl_hor
        simp only [Nat.zero_add, hY0_div] at hc_kl
        have hc_lo := (abs_le.mp hc_kl).1
        have hn14_le : (n : ℝ) ^ (1 / 4 : ℝ) ≤
            (1 / 6) * (endingCritThreshold m n * Real.log (n : ℝ)) := by
          have : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) :=
            le_mul_of_one_le_right (by positivity) hlog_ge1
          have hmul : 6 * ((n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ)) ≤
              endingCritThreshold m n * Real.log (n : ℝ) := by
            have := mul_le_mul_of_nonneg_right hcrit_n hlog_pos.le
            have : (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) ≤
                (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) * Real.log (n : ℝ) :=
              le_mul_of_one_le_right (by positivity) hlog_ge1
            linarith
          linarith
        rcases le_total (Y k_l_opt ω * (n : ℝ) ^ (-(1 / 20 : ℝ))) ((n : ℝ) ^ (1 / 4 : ℝ)) with
          hmx | hmx
        · rw [max_eq_right hmx] at hc_lo
          have hB_nn : 0 ≤ endingCritThreshold m n * Real.log (n : ℝ) := by
            have hn14_nn : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
            linarith [hn14_nn.trans hn14_le]
          linarith [(neg_le_neg hn14_le).trans hc_lo, hf_kl, hB_nn]
        · rw [max_eq_left hmx] at hc_lo
          have hYkl_nn : 0 ≤ Y k_l_opt ω :=
            nonneg_of_mul_nonneg_left ((by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ)).trans hmx)
              (by positivity)
          have h13 : Y k_l_opt ω * (n : ℝ) ^ (-(1 / 20 : ℝ)) ≤ Y k_l_opt ω * (1 / 3) :=
            mul_le_mul_of_nonneg_left (mem_Iio.mp hn20_lt).le hYkl_nn
          linarith [hf_kl]
      have hYkl1_ne0 : Y (k_l_opt + 1) ω ≠ 0 := fun h0 ↦ hzero_ω ⟨hYkl_ge, h0⟩
      have hXkl1_lt_n : X (k_l_opt + 1) ω < (n : ℝ) := by
        dsimp only [Y] at hYkl1_ne0 hYkl1_Icc
        rw [minorityCount_apply] at hYkl1_ne0 hYkl1_Icc
        exact lt_of_le_of_ne (by linarith [hYkl1_Icc.1]) (fun hEq ↦ hYkl1_ne0 (by linarith))
      have hXkl1_pos : 0 < X (k_l_opt + 1) ω := by
        have hX_nn : 0 ≤ X (k_l_opt + 1) ω := by
          dsimp only [Y] at hYkl1_Icc; rw [minorityCount_apply] at hYkl1_Icc; linarith [hYkl1_Icc.2]
        refine lt_of_le_of_ne hX_nn fun h0 ↦ ?_
        have h0_ku := habs0 (k_l_opt + 1) (k_u + 1) hkl_le_ku h0.symm
        linarith [hXku1_n]
      have hmaj_lt : majorityCount n X (k_l_opt + 1) ω < (n : ℝ) := by
        rw [majorityCount_apply]; exact max_lt hXkl1_lt_n (by linarith)
      have hgt : k_l_opt + 1 < consensusTime n X ω := hR_gt_kl.mpr hmaj_lt
      rw [← hkl_cast]
      exact_mod_cast (show k_l_opt + 2 ≤ consensusTime n X ω by omega)
    · push Not at hBl2
      rcases le_or_gt ⌈B_l⌉ 0 with hle0 | hgt0
      · exact hle0.trans (Int.natCast_nonneg _)
      · have hceil1 : ⌈B_l⌉ = 1 := by omega
        rw [hceil1]
        have hX0_eq : X 0 ω = x * (n : ℝ) := by
          dsimp only [Y] at hY0; rw [minorityCount_apply] at hY0; linarith
        have hmaj0_lt : majorityCount n X 0 ω < (n : ℝ) := by
          rw [majorityCount_apply, hX0_eq]
          have hhalf_lt : (n : ℝ) - x * (n : ℝ) < (n : ℝ) := by
            have : 0 < x * (n : ℝ) := mul_pos (by linarith [hx_mem.1]) hnpos
            linarith
          exact max_lt (mul_lt_of_lt_one_left hnpos hx_mem.2) hhalf_lt
        have hpos_R : 0 < consensusTime n X ω := hR_pos_iff.mpr hmaj0_lt
        exact_mod_cast (show 1 ≤ consensusTime n X ω by omega)

/-- Threshold `x₀ ∈ (1 / 2, 1)` formulation of Lemma 1.13
(`\label{lem: lower and upper bound runtime 2}`, `main.tex:516–523`): there exist `x₀ ∈ (1 / 2, 1)`,
functions `epsPlus, epsMinus : ℝ → ℝ` tending to `0` at `1`, and uniform sequences
`eta, q : ℕ → ℝ` tending to `0` such that for every `x` with `x₀ < x < 1` and all sufficiently
large `n`, with probability at least `1 - q n`:
1. `dominatingOpinion n X ω = some Opinion.X`,
2. `⌈log_m ln n - log_m |ln(1 - x)| - epsMinus x - eta n⌉ ≤ R_n(x n)`, and
3. `R_n(x n) ≤ ⌈log_m ln n - log_m |ln(1 - x)| + epsPlus x + eta n⌉`. -/
theorem exists_endingPhase_runtime_bounds_x₀ {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) :
    ∃ x₀ ∈ Ioo (1 / 2 : ℝ) 1, ∃ epsPlus epsMinus : ℝ → ℝ, ∃ eta q : ℕ → ℝ,
      Tendsto epsPlus (𝓝 1) (𝓝 0) ∧
      Tendsto epsMinus (𝓝 1) (𝓝 0) ∧
      Tendsto eta atTop (𝓝 0) ∧
      Tendsto q atTop (𝓝 0) ∧
      (∀ x, 0 ≤ epsPlus x ∧ 0 ≤ epsMinus x) ∧
      ∀ {x : ℝ}, x₀ < x → x < 1 →
        ∀ᶠ n : ℕ in atTop,
          ∀ {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω},
            IsConsensusProcess f n (x * (n : ℝ)) X P →
            1 - q n ≤ P.real {ω |
              dominatingOpinion n X ω = some Opinion.X ∧
              ⌈Real.logb (m : ℝ) (Real.log (n : ℝ)) - Real.logb (m : ℝ) |Real.log (1 - x)| -
                epsMinus x - eta n⌉ ≤ (consensusTime n X ω : ℤ) ∧
              (consensusTime n X ω : ℤ) ≤
                ⌈Real.logb (m : ℝ) (Real.log (n : ℝ)) - Real.logb (m : ℝ) |Real.log (1 - x)| +
                  epsPlus x + eta n⌉} := by
  obtain ⟨δ₁, hδ₁, epsPlus, epsMinus, eta, q, hp, hm, heta, hq, heps_nn, hmain⟩ :=
    exists_endingPhase_runtime_bounds_uniform hf
  refine ⟨1 - δ₁, ⟨by linarith [hδ₁.2], by linarith [hδ₁.1]⟩, epsPlus, epsMinus, eta, q,
    hp, hm, heta, hq, heps_nn, fun {x} hx_lo hx_hi ↦ ?_⟩
  have hy_pos : 0 < 1 - x := sub_pos.mpr hx_hi
  have hy_hi : 1 - x ≤ δ₁ := by linarith
  have hpow0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (3 : ℕ),
    hpow0.eventually (Iio_mem_nhds hy_pos)] with n hn3 hpow_lt
  intro Ω _ X P hX
  exact hmain hn3 (mem_Iio.mp hpow_lt).le hy_hi hX

end Papers.arxiv_2605_19131
