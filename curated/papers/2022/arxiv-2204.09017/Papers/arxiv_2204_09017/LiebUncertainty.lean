module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bivek Gupta, Amit K. Verma, "Short time
   quaternion quadratic phase Fourier transform and its uncertainty principles",
   arXiv:2204.09017 (v1), https://arxiv.org/abs/2204.09017. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09017.AmbiguityWigner
public import Papers.arxiv_2204_09017.EntropyQQPFT
public import PaperLib.MeasureTheory.Integral.SharpYoung.Tensor

/-!
# Lieb's Inequality and Essential-Support Uncertainty Principles

This module formalizes Sections 4.2 and 4.3 (Lemma 4.7, Definition 4.4, Theorem 4.8, and
Corollaries 4.8.1–4.8.2) of Bivek Gupta and Amit K. Verma, *Short time quaternion quadratic
phase Fourier transform and its uncertainty principles* (`arXiv:2204.09017v1`). Section 4.4
(Theorem 4.9 and Corollaries 4.9.1–4.9.2) and the Section 4.1 errata counterexamples live in
`Papers.arxiv_2204_09017.ShortTimeEntropy`.

## Main declarations

* `Papers.arxiv_2204_09017.lieb_stqqpft_rpow_integral`,
  `Papers.arxiv_2204_09017.lieb_stqqpft_eLpNorm`: Lieb's `L^q(ℝ² × ℝ²)` inequality for the
  STQQPFT (Lemma 4.7, `\eqref{P5eqn41}`).
* `Papers.arxiv_2204_09017.IsEpsConcentrated`,
  `Papers.arxiv_2204_09017.isEpsConcentrated_iff_integral_compl`: `ε`-concentration on
  measurable phase-space sets (Definition 4.4).
* `Papers.arxiv_2204_09017.lieb_uncertainty_stqqpft_ennreal`,
  `Papers.arxiv_2204_09017.lieb_uncertainty_stqqpft`,
  `Papers.arxiv_2204_09017.support_measure_stqqpft_ge`: Lieb's uncertainty principle and
  `ε = 0` support lower bound for the STQQPFT (Theorem 4.8 and Remark).
* `Papers.arxiv_2204_09017.lieb_uncertainty_qqpaf_ennreal`,
  `Papers.arxiv_2204_09017.lieb_uncertainty_qqpaf`,
  `Papers.arxiv_2204_09017.support_measure_qqpaf_ge`: Lieb's uncertainty principle and
  support lower bound for the QQPAF (Corollary 4.8.1, `\eqref{P5eqn50}`–`\eqref{P5eqn51}`).
* `Papers.arxiv_2204_09017.lieb_uncertainty_qqpwvd_ennreal`,
  `Papers.arxiv_2204_09017.lieb_uncertainty_qqpwvd`,
  `Papers.arxiv_2204_09017.support_measure_qqpwvd_ge`: Lieb's uncertainty principle and
  support lower bound for the QQPWVD (Corollary 4.8.2, `\eqref{P5eqn52}`–`\eqref{P5eqn53}`).

## Source correspondence

Corresponds to `QPQWFT_Bivek_5th_Paper.tex` (`arXiv:2204.09017v1`),
Sections 4.2–4.3:
* Lemma 4.7 (`\label{P5Lemma4.7}`, `\eqref{P5eqn41}`): `lieb_stqqpft_rpow_integral`,
  `lieb_stqqpft_eLpNorm`.
* Definition 4.4 (`\label{P5Defn4.4}`): `IsEpsConcentrated`.
* Theorem 4.8 (`\label{P5Theo4.8}`) & Remark: `lieb_uncertainty_stqqpft_ennreal`,
  `lieb_uncertainty_stqqpft`, `support_measure_stqqpft_ge`.
* Corollary 4.8.1 (`\eqref{P5eqn50}`, `\eqref{P5eqn51}`): `lieb_uncertainty_qqpaf_ennreal`,
  `lieb_uncertainty_qqpaf`, `support_measure_qqpaf_ge`.
* Corollary 4.8.2 (`\eqref{P5eqn52}`, `\eqref{P5eqn53}`): `lieb_uncertainty_qqpwvd_ennreal`,
  `lieb_uncertainty_qqpwvd`, `support_measure_qqpwvd_ge`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped Quaternion ENNReal

namespace Papers.arxiv_2204_09017

/-! ### 1. Lieb's Inequality for STQQPFT (Lemma 4.7) -/

private lemma lieb_beckner_const_eq {p q k r r' : ℝ}
    (hp : 1 < p) (hq : 2 < q) (hpq : p.HolderConjugate q)
    (hk : k = 2 / p) (hr : r = q / p) (hrr' : r.HolderConjugate r') :
    MeasureTheory.becknerYoungConst p ^ 2 *
      MeasureTheory.becknerYoungConst k ^ (4 / p) *
      MeasureTheory.becknerYoungConst r' ^ (2 / p) =
    (2 / q) ^ (2 / q) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := zero_lt_two.trans hq
  have hp_lt_two : p < 2 := by
    have hq_inv : 1 / q < 1 / 2 := one_div_lt_one_div_of_lt zero_lt_two hq
    have hsum : 1 / p + 1 / q = 1 := by simpa only [one_div] using hpq.inv_add_inv_eq_one
    have hp_inv : 1 / 2 < 1 / p := by linarith
    exact (one_div_lt_one_div zero_lt_two hp_pos).1 hp_inv
  have hk_gt_one : 1 < k := by rw [hk]; exact (one_lt_div hp_pos).2 hp_lt_two
  have hr_gt_one : 1 < r := by rw [hr]; exact (one_lt_div hp_pos).2 (hp_lt_two.trans hq)
  set k' : ℝ := k / (k - 1)
  have hkk' : k.HolderConjugate k' := Real.HolderConjugate.conjExponent hk_gt_one
  have hk'_pos : 0 < k' := hkk'.symm.pos
  have hr'_pos : 0 < r' := hrr'.symm.pos
  have hlog_sq : ∀ {s s' : ℝ}, 0 < s → s.HolderConjugate s' →
      Real.log (MeasureTheory.becknerYoungConst s) =
        (1 / 2) * ((1 / s) * Real.log s - (1 / s') * Real.log s') := by
    intro s s' hs hss'
    rw [MeasureTheory.becknerYoungConst_eq_of_holderConjugate hss',
      Real.log_sqrt (div_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hss'.symm.pos.le _)),
      Real.log_div (Real.rpow_pos_of_pos hs _).ne' (Real.rpow_pos_of_pos hss'.symm.pos _).ne',
      Real.log_rpow hs, Real.log_rpow hss'.symm.pos]
    ring
  have hCp := hlog_sq hp_pos hpq
  have hCk := hlog_sq (zero_lt_one.trans hk_gt_one) hkk'
  have hCr' := hlog_sq hr'_pos hrr'.symm
  have h1p1q : 1 / p + 1 / q = 1 := by simpa only [one_div] using hpq.inv_add_inv_eq_one
  have h1k : 1 / k = p / 2 := by rw [hk, one_div_div]
  have h1k' : 1 / k' = (2 - p) / 2 := by
    have hsum : 1 / k + 1 / k' = 1 := by simpa only [one_div] using hkk'.inv_add_inv_eq_one
    linarith [h1k]
  have h1r : 1 / r = p / q := by rw [hr, one_div_div]
  have h1r' : 1 / r' = (q - p) / q := by
    have hsum : 1 / r + 1 / r' = 1 := by simpa only [one_div] using hrr'.inv_add_inv_eq_one
    rw [h1r] at hsum
    field_simp [hq_pos.ne'] at hsum ⊢
    linarith
  have hqp : q - p = p * (q - 2) := by
    have hpq_mul : q + p = p * q := by
      have h1 := h1p1q
      field_simp [hp_pos.ne', hq_pos.ne'] at h1
      linarith
    linarith
  have h2p : 2 - p = p * (q - 2) / q := by
    have h1 := h1p1q
    field_simp [hp_pos.ne', hq_pos.ne'] at h1 ⊢
    linarith
  have hk'_rel : k' = 2 * r' := by
    have h1 : k' * (2 - p) = 2 := by
      have h := h1k'; field_simp [hk'_pos.ne'] at h; linarith
    have h2 : r' * (q - p) = q := by
      have h := h1r'; field_simp [hr'_pos.ne'] at h; linarith
    have h2p_ne : 2 - p ≠ 0 := by linarith
    apply mul_right_cancel₀ h2p_ne
    calc k' * (2 - p) = 2 := h1
      _ = (2 / q) * q := by field_simp [hq_pos.ne']
      _ = (2 / q) * (r' * (q - p)) := by rw [h2]
      _ = (2 / q) * (r' * (p * (q - 2))) := by rw [hqp]
      _ = 2 * r' * (p * (q - 2) / q) := by ring
      _ = 2 * r' * (2 - p) := by rw [← h2p]
  have hlhs_pos : 0 < MeasureTheory.becknerYoungConst p ^ 2 *
      MeasureTheory.becknerYoungConst k ^ (4 / p) *
      MeasureTheory.becknerYoungConst r' ^ (2 / p) := by
    have hp1 := MeasureTheory.becknerYoungConst_pos hp
    have hk1 := MeasureTheory.becknerYoungConst_pos hk_gt_one
    have hr'1 := MeasureTheory.becknerYoungConst_pos hrr'.symm.lt
    positivity
  have hrhs_pos : 0 < (2 / q) ^ (2 / q) := Real.rpow_pos_of_pos (by positivity) _
  refine (Real.log_injOn_pos hlhs_pos hrhs_pos) ?_
  rw [Real.log_mul (mul_pos (pow_pos (MeasureTheory.becknerYoungConst_pos hp) 2)
        (Real.rpow_pos_of_pos (MeasureTheory.becknerYoungConst_pos hk_gt_one) _)).ne'
      (Real.rpow_pos_of_pos (MeasureTheory.becknerYoungConst_pos hrr'.symm.lt) _).ne',
    Real.log_mul (pow_pos (MeasureTheory.becknerYoungConst_pos hp) 2).ne'
      (Real.rpow_pos_of_pos (MeasureTheory.becknerYoungConst_pos hk_gt_one) _).ne',
    Real.log_pow, Real.log_rpow (MeasureTheory.becknerYoungConst_pos hk_gt_one),
    Real.log_rpow (MeasureTheory.becknerYoungConst_pos hrr'.symm.lt),
    Real.log_rpow (by positivity : (0 : ℝ) < 2 / q),
    Real.log_div two_ne_zero hq_pos.ne',
    hCp, hCk, hCr']
  have hlog_k : Real.log k = Real.log 2 - Real.log p := by
    rw [hk, Real.log_div two_ne_zero hp_pos.ne']
  have hlog_r : Real.log r = Real.log q - Real.log p := by
    rw [hr, Real.log_div hq_pos.ne' hp_pos.ne']
  have hlog_k' : Real.log k' = Real.log 2 + Real.log r' := by
    rw [hk'_rel, Real.log_mul two_ne_zero hr'_pos.ne']
  have hpq_mul : q + p = p * q := by
    have h1 := h1p1q
    field_simp [hp_pos.ne', hq_pos.ne'] at h1
    linarith
  rw [h1k, h1k', h1r, h1r', hlog_k, hlog_r, hlog_k', h2p, hqp]
  push_cast
  have hq_minus_2_eq : q - 2 = q * (1 - 2 / q) := by field_simp [hq_pos.ne']
  field_simp [hp_pos.ne', hq_pos.ne']
  linear_combination 4 * Real.log p * hpq_mul

private lemma memLp_mul_star_sub_ofReal {f g : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : MemLp f 2 volume) (hg : IsQuatWindowFun g) (x : EuclideanSpace ℝ (Fin 2))
    {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    MemLp (fun t ↦ f t * star (g (t - x))) (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp₁
  have hf_int : Integrable (fun t ↦ f t * star (g (t - x))) volume :=
    hf.integrable_mul (hg.1.comp_measurePreserving (measurePreserving_sub_right volume x)).star
  have hg_inf : MemLp (fun t ↦ star (g (t - x))) ∞ volume :=
    (hg.2.comp_measurePreserving (measurePreserving_sub_right volume x)).star
  set C : ℝ := (eLpNormEssSup (fun t ↦ star (g (t - x))) volume).toReal
  have hfin : eLpNormEssSup (fun t ↦ star (g (t - x))) volume ≠ ∞ := by
    have h := hg_inf.eLpNorm_ne_top
    rwa [eLpNorm_exponent_top hg_inf.aestronglyMeasurable] at h
  have hf_two : MemLp (fun t ↦ f t * star (g (t - x))) 2 volume := by
    have hae : ∀ᵐ t ∂volume, ‖f t * star (g (t - x))‖ ≤ ‖C • f t‖ := by
      have hae_ess : ∀ᵐ t ∂volume,
          ‖star (g (t - x))‖ₑ ≤ eLpNormEssSup (fun t ↦ star (g (t - x))) volume := by
        rw [eLpNormEssSup_eq_essSup_eNorm]; exact ae_le_essSup
      filter_upwards [hae_ess] with t ht
      have hle : ‖star (g (t - x))‖ ≤ C := by
        have h1 := ENNReal.toReal_mono hfin ht
        rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h1
      rw [norm_mul, mul_comm, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    exact (hf.const_smul C).of_le
      (hf.aestronglyMeasurable.mul hg_inf.aestronglyMeasurable) hae
  have hint : Integrable (fun t : EuclideanSpace ℝ (Fin 2) ↦
      ‖f t * star (g (t - x))‖ ^ p) volume := by
    refine (hf_int.norm.add (hf_two.integrable_norm_pow two_ne_zero)).mono'
      (hf_int.aestronglyMeasurable.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rcases le_total ‖f t * star (g (t - x))‖ 1 with hle | hge
    · have h1 := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hle zero_le_one hp₁
      rw [Real.rpow_one] at h1
      exact h1.trans (le_add_of_nonneg_right (sq_nonneg _))
    · have h2 := Real.rpow_le_rpow_of_exponent_le hge hp₂
      rw [Real.rpow_two] at h2
      exact h2.trans (le_add_of_nonneg_left (norm_nonneg _))
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (ENNReal.ofReal_pos.2 hp_pos).ne' ENNReal.ofReal_ne_top hf_int.aestronglyMeasurable]
  have heq : (fun t : EuclideanSpace ℝ (Fin 2) ↦
      ‖f t * star (g (t - x))‖ₑ ^ (ENNReal.ofReal p).toReal) =
      fun t ↦ ‖‖f t * star (g (t - x))‖ ^ p‖ₑ := by
    funext t
    rw [ENNReal.toReal_ofReal hp_pos.le, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
  rw [heq]
  exact hint.2

private lemma lieb_stqqpft_lintegral_rpow_le (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ} (hg : IsQuatWindowFun g) (hf : MemLp f 2 volume)
    {p q : ℝ} (hq : 2 ≤ q) (hpq : p.HolderConjugate q) :
    (∫⁻ p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ₑ ^ q) ^ (1 / q) ≤
    ENNReal.ofReal ((2 * Real.pi) ^ (1 / q - 1 / p) / |Λ₁.B * Λ₂.B| ^ (1 / q) *
      (2 / q) ^ (2 / q) *
      Real.sqrt (∫ t : EuclideanSpace ℝ (Fin 2), ‖g t‖ ^ 2) *
      Real.sqrt (∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ 2)) := by
  have hB : 0 < |Λ₁.B * Λ₂.B| := abs_pos.2 (mul_ne_zero hB₁ hB₂)
  have hmeas_S : StronglyMeasurable
      (fun p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2) :=
    stronglyMeasurable_stqqpftFun Λ₁ Λ₂ hg.1 hf
  rcases hq.eq_or_lt with rfl | hq_gt
  · have hp2 : p = 2 := by
      have h := hpq.symm.conjExponent_eq
      simp only [Real.conjExponent] at h
      norm_num at h
      exact h.symm
    subst hp2
    have hconst1 : (2 * Real.pi) ^ ((1 : ℝ) / 2 - 1 / 2) = 1 := by simp
    have hconst2 : ((2 : ℝ) / 2) ^ ((2 : ℝ) / 2) = 1 := by simp
    have hS_sq_int := (memLp_stqqpftFun_prod Λ₁ Λ₂ hB₁ hB₂ hg hf).integrable_norm_pow two_ne_zero
    have haesm_sq : AEStronglyMeasurable
        (fun p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ ^ 2) volume :=
      hS_sq_int.aestronglyMeasurable
    have hlint2 : (∫⁻ p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) =
        ENNReal.ofReal ((∫ p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ ^ 2) ^ ((1 : ℝ) / 2)) := by
      have hfin_sq : (∫⁻ a : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          ENNReal.ofReal (‖stqqpftFun Λ₁ Λ₂ g f a.1 a.2‖ ^ 2)) ≠ ⊤ := by
        have haeq : (fun a : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            ENNReal.ofReal (‖stqqpftFun Λ₁ Λ₂ g f a.1 a.2‖ ^ 2)) =
          fun a ↦ ‖‖Function.uncurry (stqqpftFun Λ₁ Λ₂ g f) a‖ ^ 2‖ₑ :=
          funext fun a ↦ (Real.eNorm_of_nonneg (sq_nonneg _)).symm
        rw [haeq]; exact hS_sq_int.2.ne
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) haesm_sq,
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ENNReal.ofReal_toReal hfin_sq]
      congr 1; refine lintegral_congr fun p₀ ↦ ?_
      rw [← ofReal_norm, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _) 2]
    rw [hlint2, hconst1, hconst2, mul_one, ← Real.sqrt_eq_rpow,
      norm_sq_stqqpftFun Λ₁ Λ₂ hB₁ hB₂ hg hf,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_eq_rpow]
    apply le_of_eq; congr 1; ring
  · have hp_pos : 0 < p := hpq.pos
    have hq_pos : 0 < q := hpq.symm.pos
    have h1 : 1 / p + 1 / q = 1 := by simpa only [one_div] using hpq.inv_add_inv_eq_one
    have hq_inv : 1 / q < 1 / 2 := one_div_lt_one_div_of_lt zero_lt_two hq_gt
    have hp_inv : 1 / 2 < 1 / p := by linarith
    have hp_lt_two : p < 2 := (one_div_lt_one_div zero_lt_two hp_pos).1 hp_inv
    have hq_inv_pos : 0 < 1 / q := one_div_pos.2 hq_pos
    have hp_inv_lt : 1 / p < 1 := by linarith
    have hp_gt_one : 1 < p := by
      have hp_inv_lt' : 1 / p < 1 / 1 := by simpa only [one_div_one] using hp_inv_lt
      exact (one_div_lt_one_div hp_pos one_pos).1 hp_inv_lt'
    set C_HY : ℝ := (2 * Real.pi) ^ (1 / q - 1 / p) *
      MeasureTheory.becknerYoungConst p ^ 2 / |Λ₁.B * Λ₂.B| ^ (1 / q)
    have hC_HY_nn : 0 ≤ C_HY := by
      dsimp only [C_HY]
      exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))
        (Real.rpow_nonneg hB.le _)
    have hmeas_enorm : Measurable
        (fun p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ₑ ^ q) :=
      hmeas_S.eNorm.pow_const q
    have hinner_x : ∀ x : EuclideanSpace ℝ (Fin 2),
        ∫⁻ ξ : EuclideanSpace ℝ (Fin 2), ‖stqqpftFun Λ₁ Λ₂ g f x ξ‖ₑ ^ q ≤
          ENNReal.ofReal (C_HY ^ q) *
            (∫⁻ t : EuclideanSpace ℝ (Fin 2),
              ‖f t‖ₑ ^ p * ‖quatReflect g (x - t)‖ₑ ^ p) ^ (q / p) := by
      intro x
      have hf_x : Integrable (fun t ↦ f t * star (g (t - x))) volume :=
        hf.integrable_mul (hg.1.comp_measurePreserving (measurePreserving_sub_right volume x)).star
      have hfp_x : MemLp (fun t ↦ f t * star (g (t - x))) (ENNReal.ofReal p) volume :=
        memLp_mul_star_sub_ofReal hf hg x hp_gt_one.le hp_lt_two.le
      have hhy := rpow_integral_norm_qqpftFun_le Λ₁ Λ₂ hB₁ hB₂ hp_gt_one hp_lt_two.le hpq
        hf_x hfp_x
      have hhy_pow : ∫ ξ : EuclideanSpace ℝ (Fin 2),
          ‖stqqpftFun Λ₁ Λ₂ g f x ξ‖ ^ q ≤
          C_HY ^ q * (∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ p * ‖quatReflect g (x - t)‖ ^ p) ^
            (q / p) := by
        have h1 : (∫ ξ : EuclideanSpace ℝ (Fin 2), ‖stqqpftFun Λ₁ Λ₂ g f x ξ‖ ^ q) ^ (1 / q) ≤
            C_HY * (∫ t : EuclideanSpace ℝ (Fin 2), ‖f t * star (g (t - x))‖ ^ p) ^ (1 / p) := by
          simpa only [stqqpftFun_eq_qqpftFun] using hhy
        have h2 := Real.rpow_le_rpow (Real.rpow_nonneg
            (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _) h1 hq_pos.le
        rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
          one_div_mul_cancel hq_pos.ne', Real.rpow_one,
          Real.mul_rpow hC_HY_nn (Real.rpow_nonneg
            (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _),
          ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
          one_div_mul_eq_div] at h2
        have hfg_pt : (fun t : EuclideanSpace ℝ (Fin 2) ↦ ‖f t * star (g (t - x))‖ ^ p) =
            fun t ↦ ‖f t‖ ^ p * ‖quatReflect g (x - t)‖ ^ p := by
          funext t
          rw [norm_mul, Quaternion.norm_star, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
            quatReflect_apply, neg_sub]
        rwa [hfg_pt] at h2
      have hlhs_eq : ∫⁻ ξ : EuclideanSpace ℝ (Fin 2), ‖stqqpftFun Λ₁ Λ₂ g f x ξ‖ₑ ^ q =
          ENNReal.ofReal (∫ ξ : EuclideanSpace ℝ (Fin 2), ‖stqqpftFun Λ₁ Λ₂ g f x ξ‖ ^ q) := by
        have hcont : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦
            stqqpftFun Λ₁ Λ₂ g f x ξ := by
          simpa only [stqqpftFun_eq_qqpftFun] using continuous_qqpftFun Λ₁ Λ₂ hf_x
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity)
          (hcont.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable,
          ENNReal.ofReal_toReal]
        · refine lintegral_congr fun ξ ↦ ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
        · have hp1_e : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal hp_gt_one.le
          have hp2_e : ENNReal.ofReal p ≤ 2 := by
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
            exact ENNReal.ofReal_le_ofReal hp_lt_two.le
          have hmem_q := eLpNorm_qqpftFun_le Λ₁ Λ₂ hB₁ hB₂ hf_x hp1_e hp2_e
          have hconj_e : (ENNReal.ofReal p).conjExponent = ENNReal.ofReal q := by
            refine ENNReal.HolderConjugate.conjExponent_eq (h := ⟨?_⟩)
            rw [← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_inv_of_pos hq_pos,
              ← ENNReal.ofReal_add (inv_nonneg.2 hp_pos.le) (inv_nonneg.2 hq_pos.le),
              hpq.inv_add_inv_eq_one, ENNReal.ofReal_one]
            simp
          rw [hconj_e] at hmem_q
          have hlt_top : eLpNorm (qqpftFun Λ₁ Λ₂ (fun t ↦ f t * star (g (t - x))))
              (ENNReal.ofReal q) volume < ⊤ :=
            lt_of_le_of_lt hmem_q (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfp_x.eLpNorm_lt_top)
          rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hq_pos).ne'
            ENNReal.ofReal_ne_top (continuous_qqpftFun Λ₁ Λ₂ hf_x).aestronglyMeasurable,
            ENNReal.toReal_ofReal hq_pos.le] at hlt_top
          have heq_lint : (∫⁻ ξ, ENNReal.ofReal (‖stqqpftFun Λ₁ Λ₂ g f x ξ‖ ^ q)) =
              ∫⁻ ξ, ‖qqpftFun Λ₁ Λ₂ (fun t ↦ f t * star (g (t - x))) ξ‖ₑ ^ q := by
            refine lintegral_congr fun ξ ↦ ?_
            rw [stqqpftFun_eq_qqpftFun, ← ofReal_norm,
              ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
          rw [heq_lint]
          exact hlt_top.ne
      have hrhs_eq : ENNReal.ofReal (C_HY ^ q *
          (∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ p * ‖quatReflect g (x - t)‖ ^ p) ^ (q / p)) =
          ENNReal.ofReal (C_HY ^ q) *
            (∫⁻ t : EuclideanSpace ℝ (Fin 2),
              ‖f t‖ₑ ^ p * ‖quatReflect g (x - t)‖ₑ ^ p) ^ (q / p) := by
        have hint_fg : Integrable (fun t : EuclideanSpace ℝ (Fin 2) ↦
            ‖f t‖ ^ p * ‖quatReflect g (x - t)‖ ^ p) volume := by
          have hint := hfp_x.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp_pos).ne'
            ENNReal.ofReal_ne_top
          rw [ENNReal.toReal_ofReal hp_pos.le] at hint
          have hfg_pt : (fun t : EuclideanSpace ℝ (Fin 2) ↦ ‖f t * star (g (t - x))‖ ^ p) =
              fun t ↦ ‖f t‖ ^ p * ‖quatReflect g (x - t)‖ ^ p := by
            funext t
            rw [norm_mul, Quaternion.norm_star, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
              quatReflect_apply, neg_sub]
          rwa [hfg_pt] at hint
        have hfin_fg : (∫⁻ a : EuclideanSpace ℝ (Fin 2),
            ENNReal.ofReal (‖f a‖ ^ p * ‖quatReflect g (x - a)‖ ^ p)) ≠ ⊤ := by
          have haeq : (fun a : EuclideanSpace ℝ (Fin 2) ↦
              ENNReal.ofReal (‖f a‖ ^ p * ‖quatReflect g (x - a)‖ ^ p)) =
            fun a ↦ ‖‖f a‖ ^ p * ‖quatReflect g (x - a)‖ ^ p‖ₑ :=
            funext fun a ↦ (Real.eNorm_of_nonneg (mul_nonneg
              (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))).symm
          rw [haeq]; exact hint_fg.2.ne
        rw [ENNReal.ofReal_mul (p := C_HY ^ q) (Real.rpow_nonneg hC_HY_nn q)]
        conv_lhs =>
          arg 2
          rw [← ENNReal.ofReal_rpow_of_nonneg
            (integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
              (Real.rpow_nonneg (norm_nonneg _) _)) (div_nonneg hq_pos.le hp_pos.le),
            integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity)
              hint_fg.aestronglyMeasurable,
            ENNReal.ofReal_toReal hfin_fg]
        congr 2
        refine lintegral_congr fun t ↦ ?_
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
          ← ofReal_norm, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
      calc ∫⁻ ξ : EuclideanSpace ℝ (Fin 2), ‖stqqpftFun Λ₁ Λ₂ g f x ξ‖ₑ ^ q
          = ENNReal.ofReal (∫ ξ : EuclideanSpace ℝ (Fin 2),
              ‖stqqpftFun Λ₁ Λ₂ g f x ξ‖ ^ q) := hlhs_eq
        _ ≤ ENNReal.ofReal (C_HY ^ q *
              (∫ t : EuclideanSpace ℝ (Fin 2),
                ‖f t‖ ^ p * ‖quatReflect g (x - t)‖ ^ p) ^ (q / p)) :=
            ENNReal.ofReal_le_ofReal hhy_pow
        _ = ENNReal.ofReal (C_HY ^ q) *
              (∫⁻ t : EuclideanSpace ℝ (Fin 2),
                ‖f t‖ₑ ^ p * ‖quatReflect g (x - t)‖ₑ ^ p) ^ (q / p) := hrhs_eq
    set k : ℝ := 2 / p
    set r : ℝ := q / p
    have hk_gt_one : 1 < k := (one_lt_div hp_pos).2 hp_lt_two
    have hr_gt_one : 1 < r := (one_lt_div hp_pos).2 (hp_lt_two.trans hq_gt)
    set r' : ℝ := r / (r - 1)
    have hrr' : r.HolderConjugate r' := Real.HolderConjugate.conjExponent hr_gt_one
    have hpqr : 1 / k + 1 / k = 1 + 1 / r := by
      have hsum := hpq.inv_add_inv_eq_one
      dsimp only [k, r]
      rw [one_div_div, one_div_div]
      field_simp [hp_pos.ne', hq_pos.ne'] at hsum ⊢
      linarith
    let f₀ := hf.aestronglyMeasurable.mk f
    let g₀ := (memLp_quatReflect hg.1).aestronglyMeasurable.mk (quatReflect g)
    have hf_ae : f =ᵐ[volume] f₀ := hf.aestronglyMeasurable.ae_eq_mk
    have hg_ae : quatReflect g =ᵐ[volume] g₀ :=
      (memLp_quatReflect hg.1).aestronglyMeasurable.ae_eq_mk
    have hF_meas : Measurable (fun t : EuclideanSpace ℝ (Fin 2) ↦ ‖f₀ t‖ₑ ^ p) :=
      hf.aestronglyMeasurable.stronglyMeasurable_mk.eNorm.pow_const p
    have hG_meas : Measurable (fun t : EuclideanSpace ℝ (Fin 2) ↦ ‖g₀ t‖ₑ ^ p) :=
      (memLp_quatReflect hg.1).aestronglyMeasurable.stronglyMeasurable_mk.eNorm.pow_const p
    have hyoung := MeasureTheory.lintegral_rpow_conv_le_becknerYoungConst_of_isAddHaarMeasure
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      hk_gt_one hk_gt_one hr_gt_one hrr' hpqr hF_meas hG_meas
    rw [finrank_euclideanSpace, Fintype.card_fin] at hyoung
    have hconv_ae : ∀ x : EuclideanSpace ℝ (Fin 2),
        (∫⁻ t : EuclideanSpace ℝ (Fin 2),
          ‖f t‖ₑ ^ p * ‖quatReflect g (x - t)‖ₑ ^ p) =
        ∫⁻ t : EuclideanSpace ℝ (Fin 2),
          ‖f₀ t‖ₑ ^ p * ‖g₀ (x - t)‖ₑ ^ p := by
      intro x
      refine lintegral_congr_ae ?_
      have hg_sub_ae : (fun t ↦ quatReflect g (x - t)) =ᵐ[volume] fun t ↦ g₀ (x - t) :=
        (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hg_ae
      filter_upwards [hf_ae, hg_sub_ae] with t hft hgt
      rw [hft, hgt]
    have hf_e2 : (∫⁻ t, ‖f₀ t‖ₑ ^ (2 : ℝ)) = ∫⁻ t, ‖f t‖ₑ ^ (2 : ℝ) :=
      lintegral_congr_ae (hf_ae.mono fun t ht ↦ by dsimp only; rw [ht])
    have hg_e2 : (∫⁻ t, ‖g₀ t‖ₑ ^ (2 : ℝ)) = ∫⁻ t, ‖quatReflect g t‖ₑ ^ (2 : ℝ) :=
      lintegral_congr_ae (hg_ae.mono fun t ht ↦ by dsimp only; rw [ht])
    have hpk_two : p * k = 2 := mul_div_cancel₀ 2 hp_pos.ne'
    simp_rw [← ENNReal.rpow_mul, hpk_two, ← hconv_ae, hf_e2, hg_e2] at hyoung
    have hconv_rpow : (∫⁻ x : EuclideanSpace ℝ (Fin 2),
        (∫⁻ t : EuclideanSpace ℝ (Fin 2),
          ‖f t‖ₑ ^ p * ‖quatReflect g (x - t)‖ₑ ^ p) ^ (q / p)) ^ (1 / q) ≤
        ENNReal.ofReal (MeasureTheory.becknerYoungConst k ^ (4 / p) *
          MeasureTheory.becknerYoungConst r' ^ (2 / p)) *
          ENNReal.ofReal (Real.sqrt (∫ t, ‖g t‖ ^ 2)) *
          ENNReal.ofReal (Real.sqrt (∫ t, ‖f t‖ ^ 2)) := by
      have hy1 := ENNReal.rpow_le_rpow hyoung (one_div_nonneg.2 hp_pos.le)
      have hrp : (1 / r) * (1 / p) = 1 / q := by
        dsimp only [r]; field_simp [hp_pos.ne', hq_pos.ne']
      rw [← ENNReal.rpow_mul, hrp] at hy1
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp_pos.le),
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp_pos.le)] at hy1
      have hc_young : (ENNReal.ofReal ((MeasureTheory.becknerYoungConst k *
          MeasureTheory.becknerYoungConst k * MeasureTheory.becknerYoungConst r') ^ 2)) ^
          (1 / p) =
          ENNReal.ofReal (MeasureTheory.becknerYoungConst k ^ (4 / p) *
            MeasureTheory.becknerYoungConst r' ^ (2 / p)) := by
        have hk_nn := (MeasureTheory.becknerYoungConst_pos hk_gt_one).le
        have hr'_nn := (MeasureTheory.becknerYoungConst_pos hrr'.symm.lt).le
        rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (one_div_nonneg.2 hp_pos.le),
          ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          Real.mul_rpow (mul_nonneg hk_nn hk_nn) hr'_nn,
          Real.mul_rpow hk_nn hk_nn,
          ← Real.rpow_add (MeasureTheory.becknerYoungConst_pos hk_gt_one)]
        congr 1; congr 1
        · congr 1; ring
        · congr 1; ring
      have hnorm_l2 : ∀ {h : EuclideanSpace ℝ (Fin 2) → ℍ}, MemLp h 2 volume →
          ((∫⁻ t : EuclideanSpace ℝ (Fin 2), ‖h t‖ₑ ^ (2 : ℝ)) ^ (1 / k)) ^ (1 / p) =
            ENNReal.ofReal (Real.sqrt (∫ t : EuclideanSpace ℝ (Fin 2), ‖h t‖ ^ 2)) := by
        intro h hh
        rw [← ENNReal.rpow_mul]
        have hexp : (1 / k) * (1 / p) = 1 / 2 := by
          dsimp only [k]; field_simp [hp_pos.ne']
        rw [hexp, Real.sqrt_eq_rpow]
        have hint2 := hh.integrable_norm_pow two_ne_zero
        have hfin_sq : (∫⁻ a : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (‖h a‖ ^ 2)) ≠ ⊤ := by
          have haeq : (fun a : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (‖h a‖ ^ 2)) =
              fun a ↦ ‖‖h a‖ ^ 2‖ₑ :=
            funext fun a ↦ (Real.eNorm_of_nonneg (sq_nonneg _)).symm
          rw [haeq]; exact hint2.2.ne
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
          hint2.aestronglyMeasurable,
          ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
          ENNReal.ofReal_toReal hfin_sq]
        congr 1; refine lintegral_congr fun t ↦ ?_
        rw [← ofReal_norm, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _) 2]
      rw [hc_young, hnorm_l2 hf, hnorm_l2 (memLp_quatReflect hg.1),
        integral_norm_sq_quatReflect] at hy1
      calc (∫⁻ x, (∫⁻ t, ‖f t‖ₑ ^ p * ‖quatReflect g (x - t)‖ₑ ^ p) ^ (q / p)) ^ (1 / q)
          ≤ ENNReal.ofReal (MeasureTheory.becknerYoungConst k ^ (4 / p) *
              MeasureTheory.becknerYoungConst r' ^ (2 / p)) *
              ENNReal.ofReal (Real.sqrt (∫ t, ‖f t‖ ^ 2)) *
              ENNReal.ofReal (Real.sqrt (∫ t, ‖g t‖ ^ 2)) := hy1
        _ = ENNReal.ofReal (MeasureTheory.becknerYoungConst k ^ (4 / p) *
              MeasureTheory.becknerYoungConst r' ^ (2 / p)) *
              ENNReal.ofReal (Real.sqrt (∫ t, ‖g t‖ ^ 2)) *
              ENNReal.ofReal (Real.sqrt (∫ t, ‖f t‖ ^ 2)) := by ring
    rw [Measure.volume_eq_prod, lintegral_prod _ hmeas_enorm.aemeasurable]
    have h1 : ∫⁻ x : EuclideanSpace ℝ (Fin 2),
        ∫⁻ ξ : EuclideanSpace ℝ (Fin 2), ‖stqqpftFun Λ₁ Λ₂ g f x ξ‖ₑ ^ q ≤
        ENNReal.ofReal (C_HY ^ q) *
          ∫⁻ x : EuclideanSpace ℝ (Fin 2),
            (∫⁻ t : EuclideanSpace ℝ (Fin 2),
              ‖f t‖ₑ ^ p * ‖quatReflect g (x - t)‖ₑ ^ p) ^ (q / p) := by
      rw [← lintegral_const_mul']
      · exact lintegral_mono hinner_x
      · exact ENNReal.ofReal_ne_top
    have h2 := ENNReal.rpow_le_rpow h1 (one_div_nonneg.2 hq_pos.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq_pos.le),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hC_HY_nn _) (one_div_nonneg.2 hq_pos.le),
      ← Real.rpow_mul hC_HY_nn,
      mul_one_div_cancel hq_pos.ne', Real.rpow_one] at h2
    refine h2.trans ?_
    have h3 := mul_le_mul_of_nonneg_left hconv_rpow (a := ENNReal.ofReal C_HY) zero_le
    refine h3.trans_eq ?_
    have hc_id := lieb_beckner_const_eq hp_gt_one hq_gt hpq rfl rfl hrr'
    have hbk_nn : 0 ≤ MeasureTheory.becknerYoungConst k ^ (4 / p) *
        MeasureTheory.becknerYoungConst r' ^ (2 / p) :=
      mul_nonneg (Real.rpow_nonneg (MeasureTheory.becknerYoungConst_pos hk_gt_one).le _)
        (Real.rpow_nonneg (MeasureTheory.becknerYoungConst_pos hrr'.symm.lt).le _)
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hC_HY_nn,
      ← ENNReal.ofReal_mul (mul_nonneg hC_HY_nn hbk_nn),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC_HY_nn hbk_nn)
        (Real.sqrt_nonneg _))]
    congr 1
    dsimp only [C_HY]
    calc (2 * Real.pi) ^ (1 / q - 1 / p) * MeasureTheory.becknerYoungConst p ^ 2 /
          |Λ₁.B * Λ₂.B| ^ (1 / q) *
          (MeasureTheory.becknerYoungConst k ^ (4 / p) *
            MeasureTheory.becknerYoungConst r' ^ (2 / p)) *
          Real.sqrt (∫ t, ‖g t‖ ^ 2) * Real.sqrt (∫ t, ‖f t‖ ^ 2)
        = (2 * Real.pi) ^ (1 / q - 1 / p) / |Λ₁.B * Λ₂.B| ^ (1 / q) *
            (MeasureTheory.becknerYoungConst p ^ 2 *
              MeasureTheory.becknerYoungConst k ^ (4 / p) *
              MeasureTheory.becknerYoungConst r' ^ (2 / p)) *
            Real.sqrt (∫ t, ‖g t‖ ^ 2) * Real.sqrt (∫ t, ‖f t‖ ^ 2) := by ring
      _ = (2 * Real.pi) ^ (1 / q - 1 / p) / |Λ₁.B * Λ₂.B| ^ (1 / q) *
            (2 / q) ^ (2 / q) *
            Real.sqrt (∫ t, ‖g t‖ ^ 2) * Real.sqrt (∫ t, ‖f t‖ ^ 2) := by rw [hc_id]

/-- **Lemma 4.7 (`eLpNorm` form)**: for `2 ≤ q < ∞` and `1 / p + 1 / q = 1`,
`eLpNorm (fun p₀ ↦ stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2) (ENNReal.ofReal q) volume ≤ ...`. -/
theorem lieb_stqqpft_eLpNorm (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ} (hg : IsQuatWindowFun g) (hf : MemLp f 2 volume)
    {p q : ℝ} (hq : 2 ≤ q) (hpq : p.HolderConjugate q) :
    eLpNorm (fun p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2) (ENNReal.ofReal q) volume ≤
    ENNReal.ofReal ((2 * Real.pi) ^ (1 / q - 1 / p) / |Λ₁.B * Λ₂.B| ^ (1 / q) *
      (2 / q) ^ (2 / q) *
      Real.sqrt (∫ t : EuclideanSpace ℝ (Fin 2), ‖g t‖ ^ 2) *
      Real.sqrt (∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ 2)) := by
  have hq_pos : 0 < q := zero_lt_two.trans_le hq
  have haesm_S : AEStronglyMeasurable
      (fun p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2) volume :=
    (stronglyMeasurable_stqqpftFun Λ₁ Λ₂ hg.1 hf).aestronglyMeasurable
  have hlint := lieb_stqqpft_lintegral_rpow_le Λ₁ Λ₂ hB₁ hB₂ hg hf hq hpq
  have hlt_top : (∫⁻ p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ₑ ^ q) ^ (1 / q) < ⊤ :=
    hlint.trans_lt ENNReal.ofReal_lt_top
  have hint_lt_top : (∫⁻ p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ₑ ^ q) < ⊤ := by
    have h1 := ENNReal.rpow_lt_rpow hlt_top hq_pos
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one,
      ENNReal.top_rpow_of_pos hq_pos] at h1
    exact h1
  have heLp_ne_top : eLpNorm (fun p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2) (ENNReal.ofReal q) volume ≠ ⊤ := by
    rw [← lt_top_iff_ne_top, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.2 hq_pos).ne' ENNReal.ofReal_ne_top haesm_S,
      ENNReal.toReal_ofReal hq_pos.le]
    exact hint_lt_top
  rw [← ENNReal.ofReal_toReal heLp_ne_top,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq_pos).ne' ENNReal.ofReal_ne_top
      haesm_S,
    ENNReal.toReal_ofReal hq_pos.le, ENNReal.ofReal_toReal hlt_top.ne]
  exact hlint

/-- **Lemma 4.7 (Lieb's inequality for STQQPFT, `L^q` integral form)** (`\eqref{P5eqn41}`):
for every quaternion window function `g`, every `f ∈ L²(ℝ², ℍ)`, and every `2 ≤ q < ∞` with
`1 / p + 1 / q = 1`,
`(∫∫ ‖(𝒮^{Λ₁, Λ₂}_{ℍ, g} f)(x, ξ)‖^q dx dξ)^{1/q} ≤`
`((2π)^{1/q - 1/p} / |B₁ B₂|^{1/q}) (2/q)^{2/q} ‖g‖_{L²} ‖f‖_{L²}`. -/
theorem lieb_stqqpft_rpow_integral (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ} (hg : IsQuatWindowFun g) (hf : MemLp f 2 volume)
    {p q : ℝ} (hq : 2 ≤ q) (hpq : p.HolderConjugate q) :
    (∫ p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ ^ q) ^ (1 / q) ≤
    (2 * Real.pi) ^ (1 / q - 1 / p) / |Λ₁.B * Λ₂.B| ^ (1 / q) *
      (2 / q) ^ (2 / q) *
      Real.sqrt (∫ t : EuclideanSpace ℝ (Fin 2), ‖g t‖ ^ 2) *
      Real.sqrt (∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ 2) := by
  have hq_pos : 0 < q := zero_lt_two.trans_le hq
  have hmeas_S := stronglyMeasurable_stqqpftFun Λ₁ Λ₂ hg.1 hf
  have hlint := lieb_stqqpft_lintegral_rpow_le Λ₁ Λ₂ hB₁ hB₂ hg hf hq hpq
  have hmeas_q : AEStronglyMeasurable
      (fun p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ ^ q) volume :=
    (hmeas_S.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable
  have hboch_eq : (∫ p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ ^ q) ^ (1 / q) =
      ((∫⁻ p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ₑ ^ q) ^ (1 / q)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity) hmeas_q,
      ← ENNReal.toReal_rpow]
    congr 2; refine lintegral_congr fun p₀ ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
  rw [hboch_eq]
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
  rwa [ENNReal.toReal_ofReal (by
    have hB : 0 < |Λ₁.B * Λ₂.B| := abs_pos.2 (mul_ne_zero hB₁ hB₂)
    positivity)] at htoReal

/-! ### 2. `ε`-Concentration and Lieb's Uncertainty Principles (Definition 4.4, Theorem 4.8) -/

/-- A function `F : α → ℍ` is **`ε`-concentrated** on a measurable set `Ω` (Definition 4.4) if
`‖χ_{Ωᶜ} F‖_{L²} ≤ ε ‖F‖_{L²}`. -/
def IsEpsConcentrated {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (ε : ℝ) (Ω : Set α) (F : α → ℍ) : Prop :=
  eLpNorm (Ωᶜ.indicator F) 2 μ ≤ ENNReal.ofReal ε * eLpNorm F 2 μ

theorem isEpsConcentrated_iff_integral_compl {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ε : ℝ} (hε : 0 ≤ ε) {Ω : Set α} (hΩ : MeasurableSet Ω)
    {F : α → ℍ} (hF : MemLp F 2 μ) :
    IsEpsConcentrated μ ε Ω F ↔
      ∫ x in Ωᶜ, ‖F x‖ ^ 2 ∂μ ≤ ε ^ 2 * ∫ x, ‖F x‖ ^ 2 ∂μ := by
  have hF_ind : MemLp (Ωᶜ.indicator F) 2 μ := hF.indicator hΩ.compl.nullMeasurableSet
  have heq_lhs : (eLpNorm (Ωᶜ.indicator F) 2 μ).toReal ^ 2 = ∫ x in Ωᶜ, ‖F x‖ ^ 2 ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hF_ind.aestronglyMeasurable]
    norm_num
    rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hF.integrable_norm_pow two_ne_zero).restrict.aestronglyMeasurable,
      ← lintegral_indicator hΩ.compl]
    congr 1; refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ Ωᶜ
    · simp [hx, ← ofReal_norm]
    · simp [hx]
  have heq_rhs : (eLpNorm F 2 μ).toReal ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hF.aestronglyMeasurable]
    norm_num
    rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hF.integrable_norm_pow two_ne_zero).aestronglyMeasurable]
    congr 1; refine lintegral_congr fun x ↦ ?_
    simp [← ofReal_norm]
  constructor
  · intro hconc
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF.eLpNorm_lt_top.ne) hconc
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε] at h1
    have h2 := pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2
    rwa [heq_lhs, mul_pow, heq_rhs] at h2
  · intro hint
    have hsq : (eLpNorm (Ωᶜ.indicator F) 2 μ).toReal ^ 2 ≤
        (ε * (eLpNorm F 2 μ).toReal) ^ 2 := by
      rwa [heq_lhs, mul_pow, heq_rhs]
    have h1 : (eLpNorm (Ωᶜ.indicator F) 2 μ).toReal ≤ ε * (eLpNorm F 2 μ).toReal :=
      abs_le_of_sq_le_sq' hsq (mul_nonneg hε ENNReal.toReal_nonneg) |>.2
    unfold IsEpsConcentrated
    rw [← ENNReal.ofReal_toReal hF_ind.eLpNorm_lt_top.ne,
      ← ENNReal.ofReal_toReal hF.eLpNorm_lt_top.ne,
      ← ENNReal.ofReal_mul hε]
    exact ENNReal.ofReal_le_ofReal h1

theorem isEpsConcentrated_zero_support {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (F : α → ℍ) : IsEpsConcentrated μ 0 (Function.support F) F := by
  have hind : (Function.support F)ᶜ.indicator F = 0 := by
    funext x
    by_cases hx : x ∈ Function.support F
    · simp [hx]
    · simp only [Set.mem_compl_iff, hx, not_false_eq_true, Set.indicator_of_mem, Pi.zero_apply]
      exact Function.notMem_support.1 hx
  simp [IsEpsConcentrated, hind]

private lemma integral_norm_sq_pos_of_not_ae_zero {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : MemLp f 2 volume) (hf_ne : ¬ f =ᵐ[volume] 0) :
    0 < ∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ 2 := by
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) fun hzero ↦ hf_ne ?_
  rw [eq_comm, integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (hf.integrable_norm_pow two_ne_zero)] at hzero
  filter_upwards [hzero] with t ht
  simp only [Pi.zero_apply] at ht ⊢
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 ht)

/-- **Theorem 4.8 (Lieb's uncertainty principle for STQQPFT, `ℝ≥0∞` measure bound)**:
if `g` is a nontrivial QWF, `f ∈ L²(ℝ², ℍ)` is not a.e. zero, `0 ≤ ε < 1`, and `𝒮^{Λ₁, Λ₂}_{ℍ, g} f`
is `ε`-concentrated on a measurable set `Ω ⊆ ℝ² × ℝ²`, then for every `q > 2`,
`volume Ω ≥ ((2π)² / |B₁ B₂|) (1 - ε²)^{q / (q - 2)} (q / 2)^{4 / (q - 2)}`. -/
theorem lieb_uncertainty_stqqpft_ennreal (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hg : IsNontrivialQuatWindowFun g) (hf : MemLp f 2 volume) (hf_ne : ¬ f =ᵐ[volume] 0)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))} (hΩ : MeasurableSet Ω)
    (hconc : IsEpsConcentrated volume ε Ω (fun p ↦ stqqpftFun Λ₁ Λ₂ g f p.1 p.2))
    {q : ℝ} (hq : 2 < q) :
    ENNReal.ofReal ((2 * Real.pi) ^ 2 / |Λ₁.B * Λ₂.B| *
      (1 - ε ^ 2) ^ (q / (q - 2)) * (q / 2) ^ (4 / (q - 2))) ≤ volume Ω := by
  by_cases hΩ_top : volume Ω = ⊤
  · simp [hΩ_top]
  have hB : 0 < |Λ₁.B * Λ₂.B| := abs_pos.2 (mul_ne_zero hB₁ hB₂)
  have hf_pos : 0 < ∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ 2 :=
    integral_norm_sq_pos_of_not_ae_zero hf hf_ne
  have hg_pos : 0 < ∫ t : EuclideanSpace ℝ (Fin 2), ‖g t‖ ^ 2 := hg.2
  have hS_mem : MemLp (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      stqqpftFun Λ₁ Λ₂ g f p.1 p.2) 2 volume :=
    memLp_stqqpftFun_prod Λ₁ Λ₂ hB₁ hB₂ hg.1 hf
  have hS_sq_int := hS_mem.integrable_norm_pow two_ne_zero
  have hS_norm_sq := norm_sq_stqqpftFun Λ₁ Λ₂ hB₁ hB₂ hg.1 hf
  have hcompl := (isEpsConcentrated_iff_integral_compl hε₀ hΩ hS_mem).1 hconc
  have hsplit := integral_add_compl hΩ hS_sq_int
  have hset_ge : (1 - ε ^ 2) *
      ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        ‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ ^ 2 ≤
      ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) in Ω,
        ‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ ^ 2 := by linarith
  -- Hölder on `Ω` with exponents `r' = q / (q - 2)` and `r = q / 2`
  have hq_pos : 0 < q := zero_lt_two.trans hq
  have hq2_pos : 0 < q - 2 := sub_pos.2 hq
  set r : ℝ := q / 2
  set r' : ℝ := q / (q - 2)
  have hr_gt_one : 1 < r := (one_lt_div zero_lt_two).2 hq
  have hrr' : r.HolderConjugate r' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr_gt_one, ?_⟩
    dsimp only [r, r']
    field_simp [hq_pos.ne', hq2_pos.ne']; ring
  have hmeas_S := stronglyMeasurable_stqqpftFun Λ₁ Λ₂ hg.1.1 hf
  let indΩ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    Ω.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hind_meas : Measurable indΩ := measurable_const.indicator hΩ
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hrr'.symm
    hind_meas.aemeasurable (hmeas_S.eNorm.pow_const 2).aemeasurable
  have hholder_lhs : ∫⁻ p, indΩ p * ‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (∫ p in Ω, ‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ ^ 2) := by
    have hfin : (∫⁻ a in Ω, ENNReal.ofReal (‖stqqpftFun Λ₁ Λ₂ g f a.1 a.2‖ ^ 2)) ≠ ⊤ := by
      have hle := setLIntegral_le_lintegral (μ := volume) Ω
        (fun a : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ENNReal.ofReal (‖stqqpftFun Λ₁ Λ₂ g f a.1 a.2‖ ^ 2))
      have hlt : (∫⁻ a : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          ENNReal.ofReal (‖stqqpftFun Λ₁ Λ₂ g f a.1 a.2‖ ^ 2)) < ⊤ := by
        have haeq : (fun a : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            ENNReal.ofReal (‖stqqpftFun Λ₁ Λ₂ g f a.1 a.2‖ ^ 2)) =
          fun a ↦ ‖‖stqqpftFun Λ₁ Λ₂ g f a.1 a.2‖ ^ 2‖ₑ :=
          funext fun a ↦ (Real.eNorm_of_nonneg
            (sq_nonneg (‖stqqpftFun Λ₁ Λ₂ g f a.1 a.2‖))).symm
        rw [haeq]
        exact hS_sq_int.2
      exact (hle.trans_lt hlt).ne
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hS_sq_int.restrict.aestronglyMeasurable,
      ENNReal.ofReal_toReal hfin, ← lintegral_indicator hΩ]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p ∈ Ω
    · simp only [indΩ, Set.indicator_of_mem hp, one_mul,
        ENNReal.ofReal_pow (norm_nonneg _) 2, ← ENNReal.rpow_natCast]
      norm_num
    · simp [indΩ, hp]
  have hholder_rhs1 : (∫⁻ p, indΩ p ^ r') ^ (1 / r') =
      (volume Ω) ^ ((q - 2) / q) := by
    have hind_pow : ∀ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        indΩ p ^ r' = indΩ p := fun p ↦ by
      by_cases hp : p ∈ Ω
      · simp [indΩ, hp]
      · simp [indΩ, hp, ENNReal.zero_rpow_of_pos hrr'.symm.pos]
    simp_rw [hind_pow]
    dsimp only [indΩ]
    rw [lintegral_indicator hΩ, setLIntegral_const, one_mul, one_div_div]
  have hholder_rhs2 : (∫⁻ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      (‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ₑ ^ (2 : ℝ)) ^ r) ^ (1 / r) =
      (∫⁻ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        ‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ₑ ^ q) ^ (2 / q) := by
    have hpow2r : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ₑ ^ (2 : ℝ)) ^ r) =
        fun p ↦ ‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ₑ ^ q :=
      funext fun p ↦ by rw [← ENNReal.rpow_mul]; congr 1; dsimp only [r]; ring
    rw [hpow2r, one_div_div]
  have hholder1 : ENNReal.ofReal (∫ p in Ω, ‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ ^ 2) ≤
      (volume Ω) ^ ((q - 2) / q) *
        ((∫⁻ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          ‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ₑ ^ q) ^ (2 / q)) := by
    calc ENNReal.ofReal (∫ p in Ω, ‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ ^ 2)
        = ∫⁻ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
            indΩ p * ‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ₑ ^ (2 : ℝ) := hholder_lhs.symm
      _ = ∫⁻ a : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
            (indΩ * fun x ↦ ‖Function.uncurry (stqqpftFun Λ₁ Λ₂ g f) x‖ₑ ^ (2 : ℕ)) a :=
          lintegral_congr fun _ ↦ by simp only [Pi.mul_apply, ENNReal.rpow_two]; rfl
      _ ≤ (∫⁻ a : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), indΩ a ^ r') ^ (1 / r') *
            (∫⁻ a : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
              (‖Function.uncurry (stqqpftFun Λ₁ Λ₂ g f) a‖ₑ ^ (2 : ℕ)) ^ r) ^ (1 / r) := hholder
      _ = (volume Ω) ^ ((q - 2) / q) *
            ((∫⁻ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
              ‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ₑ ^ q) ^ (2 / q)) := by
          rw [hholder_rhs1, ← hholder_rhs2]
          simp only [ENNReal.rpow_two]; rfl
  -- Combine with Lieb's inequality (Lemma 4.7)
  set p : ℝ := q / (q - 1)
  have hpq : p.HolderConjugate q :=
    (Real.HolderConjugate.conjExponent (one_lt_two.trans hq)).symm
  have hlieb := lieb_stqqpft_rpow_integral Λ₁ Λ₂ hB₁ hB₂ hg.1 hf hq.le hpq
  have hlieb_sq :
      ((∫⁻ p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ₑ ^ q) ^ (2 / q)).toReal ≤
      ((2 * Real.pi) ^ (1 / q - 1 / p) / |Λ₁.B * Λ₂.B| ^ (1 / q) *
        (2 / q) ^ (2 / q) *
        Real.sqrt (∫ t, ‖g t‖ ^ 2) * Real.sqrt (∫ t, ‖f t‖ ^ 2)) ^ 2 := by
    have h1 := pow_le_pow_left₀
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _) hlieb 2
    rw [← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_eq_div] at h1
    norm_num only [Nat.cast_ofNat] at h1
    refine le_trans ?_ h1
    have hmeas_q : AEStronglyMeasurable
        (fun p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ ^ q) volume :=
      (hmeas_S.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable
    by_cases hint_q : Integrable (fun p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ ^ q) volume
    · have heq :
          ((∫⁻ p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
            ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ₑ ^ q) ^ (2 / q)).toReal =
          (∫ p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
            ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ ^ q) ^ (2 / q) := by
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity) hmeas_q,
          ← ENNReal.toReal_rpow]
        congr 2; refine lintegral_congr fun p₀ ↦ ?_
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le, ofReal_norm]
      rw [heq]
    · have htop : (∫⁻ p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ₑ ^ q) = ⊤ := by
        by_contra hne
        refine hint_q ⟨hmeas_q, ?_⟩
        have haeq : (fun p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            ‖‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ ^ q‖ₑ) =
            fun p₀ ↦ ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ₑ ^ q := by
          ext p₀
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
            ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le, ofReal_norm]
        rw [HasFiniteIntegral, haeq]
        exact lt_top_iff_ne_top.2 hne
      rw [htop, ENNReal.top_rpow_of_pos (div_pos zero_lt_two hq_pos), ENNReal.toReal_top]
      positivity
  have hholder_real : ∫ p₀ in Ω, ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ ^ 2 ≤
      (volume Ω).toReal ^ ((q - 2) / q) *
        ((∫⁻ p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ₑ ^ q) ^ (2 / q)).toReal := by
    have hfin1 : (volume Ω) ^ ((q - 2) / q) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (div_nonneg hq2_pos.le hq_pos.le) hΩ_top
    have hfin2 :
        (∫⁻ p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ₑ ^ q) ^ (2 / q) ≠ ⊤ := by
      have hlint_q := lieb_stqqpft_lintegral_rpow_le Λ₁ Λ₂ hB₁ hB₂ hg.1 hf hq.le hpq
      have hlt :
          (∫⁻ p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
            ‖stqqpftFun Λ₁ Λ₂ g f p₀.1 p₀.2‖ₑ ^ q) ^ (1 / q) < ⊤ :=
        lt_of_le_of_lt hlint_q ENNReal.ofReal_lt_top
      have hlt2 := ENNReal.rpow_lt_rpow hlt zero_lt_two
      rw [← ENNReal.rpow_mul, one_div_mul_eq_div, ENNReal.top_rpow_of_pos zero_lt_two] at hlt2
      exact hlt2.ne
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin1 hfin2) hholder1
    simpa only [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
      ENNReal.toReal_mul, ENNReal.toReal_rpow] using h1
  have h1eps : 0 < 1 - ε ^ 2 := by nlinarith
  have hE_pos : 0 < ∫ t, ‖f t‖ ^ 2 := hf_pos
  have hG_pos : 0 < ∫ t, ‖g t‖ ^ 2 := hg_pos
  have hchain : (1 - ε ^ 2) * (1 / |Λ₁.B * Λ₂.B|) ≤
      (volume Ω).toReal ^ ((q - 2) / q) *
        ((2 * Real.pi) ^ (1 / q - 1 / p) / |Λ₁.B * Λ₂.B| ^ (1 / q) * (2 / q) ^ (2 / q)) ^ 2 := by
    have h1 : (1 - ε ^ 2) * ((1 / |Λ₁.B * Λ₂.B|) * (∫ t, ‖f t‖ ^ 2) * (∫ t, ‖g t‖ ^ 2)) ≤
        (volume Ω).toReal ^ ((q - 2) / q) *
          (((2 * Real.pi) ^ (1 / q - 1 / p) / |Λ₁.B * Λ₂.B| ^ (1 / q) *
            (2 / q) ^ (2 / q)) ^ 2 * (∫ t, ‖g t‖ ^ 2) * (∫ t, ‖f t‖ ^ 2)) := by
      have hsq_g : Real.sqrt (∫ t, ‖g t‖ ^ 2) ^ 2 = ∫ t, ‖g t‖ ^ 2 := Real.sq_sqrt hG_pos.le
      have hsq_f : Real.sqrt (∫ t, ‖f t‖ ^ 2) ^ 2 = ∫ t, ‖f t‖ ^ 2 := Real.sq_sqrt hE_pos.le
      have h2 := mul_le_mul_of_nonneg_left hlieb_sq
        (Real.rpow_nonneg (ENNReal.toReal_nonneg (a := volume Ω)) ((q - 2) / q))
      have h3 := (hset_ge.trans' (by rw [hS_norm_sq])).trans (hholder_real.trans h2)
      refine h3.trans_eq ?_
      calc (volume Ω).toReal ^ ((q - 2) / q) *
            ((2 * Real.pi) ^ (1 / q - 1 / p) / |Λ₁.B * Λ₂.B| ^ (1 / q) *
              (2 / q) ^ (2 / q) * Real.sqrt (∫ t, ‖g t‖ ^ 2) *
              Real.sqrt (∫ t, ‖f t‖ ^ 2)) ^ 2
          = (volume Ω).toReal ^ ((q - 2) / q) *
              (((2 * Real.pi) ^ (1 / q - 1 / p) / |Λ₁.B * Λ₂.B| ^ (1 / q) *
                (2 / q) ^ (2 / q)) ^ 2 *
                Real.sqrt (∫ t, ‖g t‖ ^ 2) ^ 2 * Real.sqrt (∫ t, ‖f t‖ ^ 2) ^ 2) := by ring
        _ = (volume Ω).toReal ^ ((q - 2) / q) *
              (((2 * Real.pi) ^ (1 / q - 1 / p) / |Λ₁.B * Λ₂.B| ^ (1 / q) *
                (2 / q) ^ (2 / q)) ^ 2 * (∫ t, ‖g t‖ ^ 2) * (∫ t, ‖f t‖ ^ 2)) := by
            rw [hsq_g, hsq_f]
    have hprod_pos : 0 < (∫ t, ‖f t‖ ^ 2) * (∫ t, ‖g t‖ ^ 2) := mul_pos hE_pos hG_pos
    apply le_of_mul_le_mul_right _ hprod_pos
    calc (1 - ε ^ 2) * (1 / |Λ₁.B * Λ₂.B|) * ((∫ t, ‖f t‖ ^ 2) * (∫ t, ‖g t‖ ^ 2))
        = (1 - ε ^ 2) * ((1 / |Λ₁.B * Λ₂.B|) * (∫ t, ‖f t‖ ^ 2) * (∫ t, ‖g t‖ ^ 2)) := by ring
      _ ≤ (volume Ω).toReal ^ ((q - 2) / q) *
            (((2 * Real.pi) ^ (1 / q - 1 / p) / |Λ₁.B * Λ₂.B| ^ (1 / q) *
              (2 / q) ^ (2 / q)) ^ 2 * (∫ t, ‖g t‖ ^ 2) * (∫ t, ‖f t‖ ^ 2)) := h1
      _ = (volume Ω).toReal ^ ((q - 2) / q) *
            ((2 * Real.pi) ^ (1 / q - 1 / p) / |Λ₁.B * Λ₂.B| ^ (1 / q) * (2 / q) ^ (2 / q)) ^ 2 *
            ((∫ t, ‖f t‖ ^ 2) * (∫ t, ‖g t‖ ^ 2)) := by ring
  have hvol_pos : 0 < (volume Ω).toReal := by
    by_contra hle
    push Not at hle
    have hzero : (volume Ω).toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
    rw [hzero, Real.zero_rpow (div_ne_zero hq2_pos.ne' hq_pos.ne'), zero_mul] at hchain
    linarith [mul_pos h1eps (one_div_pos.2 hB)]
  -- Divide by the positive constant factor and raise to `q / (q - 2)`
  set K : ℝ := (2 * Real.pi) ^ (1 / q - 1 / p) / |Λ₁.B * Λ₂.B| ^ (1 / q) * (2 / q) ^ (2 / q)
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hdiv : ((1 - ε ^ 2) * (1 / |Λ₁.B * Λ₂.B|)) / K ^ 2 ≤
      (volume Ω).toReal ^ ((q - 2) / q) :=
    (div_le_iff₀ (sq_pos_of_pos hK_pos)).2 hchain
  have hrpow := Real.rpow_le_rpow (div_nonneg (mul_nonneg h1eps.le (one_div_nonneg.2 hB.le))
    (sq_nonneg K)) hdiv (div_nonneg hq_pos.le hq2_pos.le)
  rw [← Real.rpow_mul hvol_pos.le,
    div_mul_div_cancel₀ hq_pos.ne', div_self hq2_pos.ne', Real.rpow_one] at hrpow
  have hconst_id : (((1 - ε ^ 2) * (1 / |Λ₁.B * Λ₂.B|)) / K ^ 2) ^ (q / (q - 2)) =
      (2 * Real.pi) ^ 2 / |Λ₁.B * Λ₂.B| *
        (1 - ε ^ 2) ^ (q / (q - 2)) * (q / 2) ^ (4 / (q - 2)) := by
    have h1p1q : 1 / p + 1 / q = 1 := by simpa only [one_div] using hpq.inv_add_inv_eq_one
    have h_exp_pi : (1 / q - 1 / p) * 2 * (q / (q - 2)) = -2 := by
      have h1 : 1 / q - 1 / p = 2 / q - 1 := by
        linarith [show (2 : ℝ) / q = 1 / q + 1 / q by ring]
      rw [h1]
      field_simp [hq_pos.ne', hq2_pos.ne']; ring
    have h_exp_B : (1 - (2 / q)) * (q / (q - 2)) = 1 := by
      field_simp [hq_pos.ne', hq2_pos.ne']
    have h_base : ((1 - ε ^ 2) * (1 / |Λ₁.B * Λ₂.B|)) / K ^ 2 =
        (1 - ε ^ 2) * ((2 * Real.pi) ^ (-((1 / q - 1 / p) * 2)) *
          |Λ₁.B * Λ₂.B| ^ (-(1 - 2 / q)) * (q / 2) ^ ((4 : ℝ) / q)) := by
      dsimp only [K]
      rw [mul_pow, div_pow,
        ← Real.rpow_two ((2 * Real.pi) ^ (1 / q - 1 / p)),
        ← Real.rpow_mul (by positivity),
        ← Real.rpow_two (|Λ₁.B * Λ₂.B| ^ (1 / q)),
        ← Real.rpow_mul hB.le,
        ← Real.rpow_two ((2 / q) ^ (2 / q)),
        ← Real.rpow_mul (by positivity),
        Real.rpow_neg (by positivity),
        Real.rpow_neg hB.le,
        Real.rpow_sub hB, Real.rpow_one,
        ← inv_div (2 : ℝ) q, Real.inv_rpow (by positivity)]
      have h2q : (1 / q) * 2 = 2 / q := by ring
      have h4q : (2 / q) * 2 = 4 / q := by ring
      rw [h2q, h4q]
      field_simp [hB.ne']
    rw [h_base,
      Real.mul_rpow h1eps.le (by positivity),
      Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hB.le _))
        (Real.rpow_nonneg (by positivity) _),
      Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hB.le _),
      ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul hB.le,
      ← Real.rpow_mul (by positivity),
      neg_mul, h_exp_pi, neg_neg,
      neg_mul, h_exp_B, Real.rpow_neg_one,
      Real.rpow_two]
    have h4q2 : (4 / q) * (q / (q - 2)) = 4 / (q - 2) := by
      field_simp [hq_pos.ne', hq2_pos.ne']
    rw [h4q2]
    ring
  rw [hconst_id] at hrpow
  rw [← ENNReal.ofReal_toReal hΩ_top]
  exact ENNReal.ofReal_le_ofReal hrpow

private lemma toReal_le_of_ofReal_le {x : ℝ} (hx : 0 ≤ x) {v : ℝ≥0∞} (hv : v ≠ ⊤)
    (h : ENNReal.ofReal x ≤ v) : x ≤ v.toReal := by
  have hto := ENNReal.toReal_mono hv h
  rwa [ENNReal.toReal_ofReal hx] at hto

/-- **Theorem 4.8 (Real-valued form for finite-measure sets `Ω`)**. -/
theorem lieb_uncertainty_stqqpft (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hg : IsNontrivialQuatWindowFun g) (hf : MemLp f 2 volume) (hf_ne : ¬ f =ᵐ[volume] 0)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))} (hΩ : MeasurableSet Ω)
    (hΩ_fin : volume Ω ≠ ⊤)
    (hconc : IsEpsConcentrated volume ε Ω (fun p ↦ stqqpftFun Λ₁ Λ₂ g f p.1 p.2))
    {q : ℝ} (hq : 2 < q) :
    (2 * Real.pi) ^ 2 / |Λ₁.B * Λ₂.B| *
      (1 - ε ^ 2) ^ (q / (q - 2)) * (q / 2) ^ (4 / (q - 2)) ≤ (volume Ω).toReal := by
  have hB : 0 < |Λ₁.B * Λ₂.B| := abs_pos.2 (mul_ne_zero hB₁ hB₂)
  have h1 : 0 < 1 - ε ^ 2 := by nlinarith
  exact toReal_le_of_ofReal_le (by positivity) hΩ_fin
    (lieb_uncertainty_stqqpft_ennreal Λ₁ Λ₂ hB₁ hB₂ hg hf hf_ne hε₀ hε₁ hΩ hconc hq)

private lemma tendsto_one_add_rpow_two_div :
    Tendsto (fun t : ℝ ↦ (1 + t) ^ (2 / t)) (𝓝[>] 0) (nhds (Real.exp 2)) := by
  have hderiv : HasDerivAt Real.log (1 : ℝ)⁻¹ 1 := Real.hasDerivAt_log one_ne_zero
  rw [inv_one, hasDerivAt_iff_tendsto_slope] at hderiv
  have hadd : Tendsto (fun t : ℝ ↦ 1 + t) (𝓝[>] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun t : ℝ ↦ (1 : ℝ) + t) (𝓝[>] 0) (nhds (1 + 0)) :=
        tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds.add tendsto_id)
      simpa only [add_zero] using h0
    · exact eventually_nhdsWithin_of_forall fun t ht ↦ by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith [Set.mem_Ioi.1 ht]
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (1 + t)) (𝓝[>] 0) (nhds 1) := by
    have h1 := hderiv.comp hadd
    refine h1.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    have ht0 : t ≠ 0 := (Set.mem_Ioi.1 ht).ne'
    simp [slope, vsub_eq_sub, smul_eq_mul, add_sub_cancel_left]
  have h2slope : Tendsto (fun t : ℝ ↦ (2 / t) * Real.log (1 + t)) (𝓝[>] 0) (nhds 2) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).mul hslope
    rw [mul_one] at h
    refine h.congr' (eventually_nhdsWithin_of_forall fun t _ ↦ ?_)
    ring
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp h2slope
  refine hexp.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
  have ht0 : 0 < t := Set.mem_Ioi.1 ht
  simp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos (by linarith), mul_comm]

/-- **Remark after Theorem 4.8 (`ε = 0` support lower bound for STQQPFT)**:
`|supp(𝒮^{Λ₁, Λ₂}_{ℍ, g} f)| ≥ (2π e)² / |B₁ B₂|`. -/
theorem support_measure_stqqpft_ge (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hg : IsNontrivialQuatWindowFun g) (hf : MemLp f 2 volume) (hf_ne : ¬ f =ᵐ[volume] 0) :
    ENNReal.ofReal ((2 * Real.pi * Real.exp 1) ^ 2 / |Λ₁.B * Λ₂.B|) ≤
      volume (Function.support (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        stqqpftFun Λ₁ Λ₂ g f p.1 p.2)) := by
  set Ω := Function.support (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
    stqqpftFun Λ₁ Λ₂ g f p.1 p.2)
  have hΩ : MeasurableSet Ω :=
    (stronglyMeasurable_stqqpftFun Λ₁ Λ₂ hg.1.1 hf).measurableSet_support
  have hconc := isEpsConcentrated_zero_support volume
    (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      stqqpftFun Λ₁ Λ₂ g f p.1 p.2)
  have hlim_eq : ENNReal.ofReal ((2 * Real.pi * Real.exp 1) ^ 2 / |Λ₁.B * Λ₂.B|) =
      ENNReal.ofReal ((2 * Real.pi) ^ 2 / |Λ₁.B * Λ₂.B| * Real.exp 2) := by
    congr 1
    rw [mul_pow, ← Real.exp_nat_mul]
    norm_num
    ring
  rw [hlim_eq]
  have hlim : Tendsto (fun t : ℝ ↦
      ENNReal.ofReal ((2 * Real.pi) ^ 2 / |Λ₁.B * Λ₂.B| * (1 + t) ^ (2 / t)))
      (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal ((2 * Real.pi) ^ 2 / |Λ₁.B * Λ₂.B| * Real.exp 2))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (2 * Real.pi) ^ 2 / |Λ₁.B * Λ₂.B|)).mul
        tendsto_one_add_rpow_two_div)
  refine le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
  have ht0 : 0 < t := Set.mem_Ioi.1 ht
  have hq : 2 < 2 + 2 * t := by linarith
  have h := lieb_uncertainty_stqqpft_ennreal Λ₁ Λ₂ hB₁ hB₂ hg hf hf_ne
    le_rfl zero_lt_one hΩ hconc hq
  refine h.trans_eq' ?_
  congr 1
  have h1 : 1 - (0 : ℝ) ^ 2 = 1 := by norm_num
  have h2 : (2 + 2 * t) / 2 = 1 + t := by ring
  have h3 : 4 / ((2 + 2 * t) - 2) = 2 / t := by
    have : (2 + 2 * t) - 2 = 2 * t := by ring
    rw [this]; field_simp [ht0.ne']; norm_num
  rw [h1, Real.one_rpow, mul_one, h2, h3]

/-! ### 3. Lieb's Uncertainty Principles for QQPAF and QQPWVD (Corollaries 4.8.1 & 4.8.2) -/

private lemma isEpsConcentrated_qqpaf_iff (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ} (hg : IsQuatWindowFun g) (hf : MemLp f 2 volume)
    {ε : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))} (hΩ : MeasurableSet Ω) :
    IsEpsConcentrated volume ε Ω (fun p ↦ qqpafFun Λ₁ Λ₂ f g p.1 p.2) ↔
      IsEpsConcentrated volume ε (ambiguityPhaseShift Λ₁ Λ₂ '' Ω)
        (fun q ↦ stqqpftFun Λ₁ Λ₂ g f q.1 q.2) := by
  let e := ambiguityPhaseShiftEquiv Λ₁ Λ₂
  have hmp : MeasurePreserving e volume volume := by
    simpa only [e, coe_ambiguityPhaseShiftEquiv] using
      measurePreserving_ambiguityPhaseShift Λ₁ Λ₂
  have hpre_compl : e ⁻¹' (ambiguityPhaseShift Λ₁ Λ₂ '' Ω)ᶜ = Ωᶜ := by
    ext p
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_image, e, coe_ambiguityPhaseShiftEquiv]
    constructor
    · intro h hp
      exact h ⟨p, hp, rfl⟩
    · rintro h ⟨p', hp', heq⟩
      have hp_eq : p' = p := e.injective heq
      exact h (hp_eq ▸ hp')
  have hmeas_S : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        stqqpftFun Λ₁ Λ₂ g f q.1 q.2) volume :=
    (stronglyMeasurable_stqqpftFun Λ₁ Λ₂ hg.1 hf).aestronglyMeasurable
  have hmeas_A : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        qqpafFun Λ₁ Λ₂ f g p.1 p.2) volume :=
    (stronglyMeasurable_qqpafFun Λ₁ Λ₂ hB₁ hB₂ hg hf).aestronglyMeasurable
  have himg_compl : MeasurableSet (ambiguityPhaseShift Λ₁ Λ₂ '' Ω)ᶜ := by
    have himg_eq : ambiguityPhaseShift Λ₁ Λ₂ '' Ω = e.symm ⁻¹' Ω := e.image_eq_preimage_symm Ω
    rw [himg_eq]
    exact (e.symm.measurable hΩ).compl
  have hlhs : eLpNorm (Ωᶜ.indicator (fun p ↦ qqpafFun Λ₁ Λ₂ f g p.1 p.2)) 2 volume =
      eLpNorm ((ambiguityPhaseShift Λ₁ Λ₂ '' Ω)ᶜ.indicator
        (fun q ↦ stqqpftFun Λ₁ Λ₂ g f q.1 q.2)) 2 volume := by
    rw [← eLpNorm_comp_measurePreserving (hmeas_S.indicator himg_compl) hmp]
    refine eLpNorm_congr_norm_ae (hmeas_A.indicator hΩ.compl)
      ((hmeas_S.indicator himg_compl).comp_measurePreserving hmp)
      (ae_of_all _ fun p ↦ ?_)
    change ‖Ωᶜ.indicator (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        qqpafFun Λ₁ Λ₂ f g p.1 p.2) p‖ =
      ‖(ambiguityPhaseShift Λ₁ Λ₂ '' Ω)ᶜ.indicator
        (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          stqqpftFun Λ₁ Λ₂ g f q.1 q.2) (e p)‖
    by_cases hp : p ∈ Ωᶜ
    · have hep : e p ∈ (ambiguityPhaseShift Λ₁ Λ₂ '' Ω)ᶜ := by rwa [← hpre_compl] at hp
      simp only [Set.indicator_of_mem hp, Set.indicator_of_mem hep]
      exact norm_qqpafFun_eq_norm_stqqpftFun Λ₁ Λ₂ hB₁ hB₂ hf hg.1 p.1 p.2
    · have hep : e p ∉ (ambiguityPhaseShift Λ₁ Λ₂ '' Ω)ᶜ := by rwa [← hpre_compl] at hp
      simp [hp, hep]
  have hrhs : eLpNorm (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      qqpafFun Λ₁ Λ₂ f g p.1 p.2) 2 volume =
      eLpNorm (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        stqqpftFun Λ₁ Λ₂ g f q.1 q.2) 2 volume := by
    rw [← eLpNorm_comp_measurePreserving hmeas_S hmp]
    exact eLpNorm_congr_norm_ae hmeas_A (hmeas_S.comp_measurePreserving hmp)
      (ae_of_all _ fun p ↦ norm_qqpafFun_eq_norm_stqqpftFun Λ₁ Λ₂ hB₁ hB₂ hf hg.1 p.1 p.2)
  simp only [IsEpsConcentrated, hlhs, hrhs]

/-- **Corollary 4.8.1 (`\eqref{P5eqn50}`, Lieb's uncertainty principle for QQPAF, `ℝ≥0∞` form)**. -/
theorem lieb_uncertainty_qqpaf_ennreal (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hg : IsNontrivialQuatWindowFun g) (hf : MemLp f 2 volume) (hf_ne : ¬ f =ᵐ[volume] 0)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))} (hΩ : MeasurableSet Ω)
    (hconc : IsEpsConcentrated volume ε Ω (fun p ↦ qqpafFun Λ₁ Λ₂ f g p.1 p.2))
    {q : ℝ} (hq : 2 < q) :
    ENNReal.ofReal ((2 * Real.pi) ^ 2 / |Λ₁.B * Λ₂.B| *
      (1 - ε ^ 2) ^ (q / (q - 2)) * (q / 2) ^ (4 / (q - 2))) ≤ volume Ω := by
  let e := ambiguityPhaseShiftEquiv Λ₁ Λ₂
  have hmp : MeasurePreserving e volume volume := by
    simpa only [e, coe_ambiguityPhaseShiftEquiv] using
      measurePreserving_ambiguityPhaseShift Λ₁ Λ₂
  have himg_eq : ambiguityPhaseShift Λ₁ Λ₂ '' Ω = e.symm ⁻¹' Ω :=
    e.image_eq_preimage_symm Ω
  have himg_meas : MeasurableSet (ambiguityPhaseShift Λ₁ Λ₂ '' Ω) := by
    rw [himg_eq]; exact e.symm.measurable hΩ
  have hconc' := (isEpsConcentrated_qqpaf_iff Λ₁ Λ₂ hB₁ hB₂ hg.1 hf hΩ).1 hconc
  have h := lieb_uncertainty_stqqpft_ennreal Λ₁ Λ₂ hB₁ hB₂ hg hf hf_ne hε₀ hε₁ himg_meas hconc' hq
  have hvol : volume (ambiguityPhaseShift Λ₁ Λ₂ '' Ω) = volume Ω := by
    rw [himg_eq, hmp.symm.measure_preimage hΩ.nullMeasurableSet]
  rwa [hvol] at h

/-- **Corollary 4.8.1 (`\eqref{P5eqn50}`, finite-measure real form for QQPAF)**. -/
theorem lieb_uncertainty_qqpaf (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hg : IsNontrivialQuatWindowFun g) (hf : MemLp f 2 volume) (hf_ne : ¬ f =ᵐ[volume] 0)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))} (hΩ : MeasurableSet Ω)
    (hΩ_fin : volume Ω ≠ ⊤)
    (hconc : IsEpsConcentrated volume ε Ω (fun p ↦ qqpafFun Λ₁ Λ₂ f g p.1 p.2))
    {q : ℝ} (hq : 2 < q) :
    (2 * Real.pi) ^ 2 / |Λ₁.B * Λ₂.B| *
      (1 - ε ^ 2) ^ (q / (q - 2)) * (q / 2) ^ (4 / (q - 2)) ≤ (volume Ω).toReal := by
  have hB : 0 < |Λ₁.B * Λ₂.B| := abs_pos.2 (mul_ne_zero hB₁ hB₂)
  have h1 : 0 < 1 - ε ^ 2 := by nlinarith
  exact toReal_le_of_ofReal_le (by positivity) hΩ_fin
    (lieb_uncertainty_qqpaf_ennreal Λ₁ Λ₂ hB₁ hB₂ hg hf hf_ne hε₀ hε₁ hΩ hconc hq)

/-- **Corollary 4.8.1 (`\eqref{P5eqn51}`, `ε = 0` support lower bound for QQPAF)**:
`|supp(𝒜^{Λ₁, Λ₂}_ℍ(f, g))| ≥ (2π e)² / |B₁ B₂|`. -/
theorem support_measure_qqpaf_ge (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hg : IsNontrivialQuatWindowFun g) (hf : MemLp f 2 volume) (hf_ne : ¬ f =ᵐ[volume] 0) :
    ENNReal.ofReal ((2 * Real.pi * Real.exp 1) ^ 2 / |Λ₁.B * Λ₂.B|) ≤
      volume (Function.support (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        qqpafFun Λ₁ Λ₂ f g p.1 p.2)) := by
  let e := ambiguityPhaseShiftEquiv Λ₁ Λ₂
  have hsupp : Function.support (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      qqpafFun Λ₁ Λ₂ f g p.1 p.2) =
      e ⁻¹' Function.support (fun q ↦ stqqpftFun Λ₁ Λ₂ g f q.1 q.2) := by
    ext p
    simp only [Function.mem_support, Set.mem_preimage, ne_eq]
    rw [← norm_eq_zero, norm_qqpafFun_eq_norm_stqqpftFun Λ₁ Λ₂ hB₁ hB₂ hf hg.1.1 p.1 p.2,
      norm_eq_zero]
    rfl
  have hsupp_S : MeasurableSet (Function.support
      (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        stqqpftFun Λ₁ Λ₂ g f q.1 q.2)) :=
    (stronglyMeasurable_stqqpftFun Λ₁ Λ₂ hg.1.1 hf).measurableSet_support
  have hmp_e : MeasurePreserving e volume volume := by
    simpa only [e, coe_ambiguityPhaseShiftEquiv] using
      measurePreserving_ambiguityPhaseShift Λ₁ Λ₂
  rw [hsupp, hmp_e.measure_preimage hsupp_S.nullMeasurableSet]
  exact support_measure_stqqpft_ge Λ₁ Λ₂ hB₁ hB₂ hg hf hf_ne

private lemma eLpNorm_quarter_volume {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {F : α → ℍ} (haesm : AEStronglyMeasurable F μ)
    (haesm' : AEStronglyMeasurable F ((1 / 4 : ℝ≥0∞) • μ)) :
    eLpNorm F 2 ((1 / 4 : ℝ≥0∞) • μ) = (1 / 4 : ℝ≥0∞) ^ (1 / 2 : ℝ) * eLpNorm F 2 μ := by
  simp only [eLpNorm, OfNat.ofNat_ne_zero, ↓reduceIte, ENNReal.ofNat_ne_top,
    haesm, haesm', eLpNorm', ENNReal.toReal_ofNat, lintegral_smul_measure, smul_eq_mul,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private lemma isEpsConcentrated_qqpwvd_iff (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ} (hg : IsQuatWindowFun g) (hf : MemLp f 2 volume)
    {ε : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))} (hΩ : MeasurableSet Ω) :
    IsEpsConcentrated volume ε Ω (fun p ↦ qqpwvdFun Λ₁ Λ₂ f g p.1 p.2) ↔
      IsEpsConcentrated volume ε (wignerPhaseShift Λ₁ Λ₂ '' Ω)
        (fun q ↦ stqqpftFun Λ₁.wignerScale Λ₂.wignerScale (quatReflect g) f q.1 q.2) := by
  let e := wignerPhaseShiftEquiv Λ₁ Λ₂
  have hmp : MeasurePreserving e volume ((1 / 4 : ℝ≥0∞) • volume) := by
    refine ⟨e.measurable, ?_⟩
    ext s hs
    have hsurj : wignerPhaseShift Λ₁ Λ₂ '' (⇑e ⁻¹' s) = s := e.surjective.image_preimage s
    rw [Measure.map_apply e.measurable hs, smul_apply, smul_eq_mul]
    conv_rhs => rw [← hsurj]
    rw [volume_image_wignerPhaseShift Λ₁ Λ₂ (⇑e ⁻¹' s), ← mul_assoc,
      show (1 / 4 : ℝ≥0∞) * ENNReal.ofReal 4 = 1 by
        rw [show ENNReal.ofReal 4 = 4 by norm_num, one_div,
          ENNReal.inv_mul_cancel (by norm_num) (by norm_num)],
      one_mul]
  have hpre_compl : e ⁻¹' (wignerPhaseShift Λ₁ Λ₂ '' Ω)ᶜ = Ωᶜ := by
    ext p
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_image, e, coe_wignerPhaseShiftEquiv]
    constructor
    · intro h hp; exact h ⟨p, hp, rfl⟩
    · rintro h ⟨p', hp', heq⟩
      have hp_eq : p' = p := e.injective heq
      exact h (hp_eq ▸ hp')
  have heq_norm : ∀ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ‖qqpwvdFun Λ₁ Λ₂ f g p.1 p.2‖ₑ =
        ENNReal.ofReal 4 *
          ‖stqqpftFun Λ₁.wignerScale Λ₂.wignerScale (quatReflect g) f (e p).1 (e p).2‖ₑ := by
    intro p
    rw [← ofReal_norm, ← ofReal_norm,
      norm_qqpwvdFun_eq_four_mul_norm_stqqpftFun Λ₁ Λ₂ hB₁ hB₂ hf hg.1 p.1 p.2,
      ENNReal.ofReal_mul (by norm_num)]
    rfl
  have hmeas_S : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        stqqpftFun Λ₁.wignerScale Λ₂.wignerScale (quatReflect g) f q.1 q.2) volume :=
    (stronglyMeasurable_stqqpftFun Λ₁.wignerScale Λ₂.wignerScale
      hg.reflect.1 hf).aestronglyMeasurable
  have hmeas_S' : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        stqqpftFun Λ₁.wignerScale Λ₂.wignerScale (quatReflect g) f q.1 q.2)
      ((1 / 4 : ℝ≥0∞) • volume) :=
    (stronglyMeasurable_stqqpftFun Λ₁.wignerScale Λ₂.wignerScale
      hg.reflect.1 hf).aestronglyMeasurable
  have hcont_W : StronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        qqpwvdFun Λ₁ Λ₂ f g p.1 p.2) :=
    stronglyMeasurable_qqpwvdFun Λ₁ Λ₂ hB₁ hB₂ hg hf
  have hlhs : eLpNorm (Ωᶜ.indicator (fun p ↦ qqpwvdFun Λ₁ Λ₂ f g p.1 p.2)) 2 volume =
      ENNReal.ofReal 4 * ((1 / 4 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
        eLpNorm ((wignerPhaseShift Λ₁ Λ₂ '' Ω)ᶜ.indicator
          (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            stqqpftFun Λ₁.wignerScale Λ₂.wignerScale (quatReflect g) f q.1 q.2))
          2 volume) := by
    have himg_compl : MeasurableSet (wignerPhaseShift Λ₁ Λ₂ '' Ω)ᶜ := by
      have h1 : wignerPhaseShift Λ₁ Λ₂ '' Ω = e.symm ⁻¹' Ω := e.image_eq_preimage_symm Ω
      rw [h1]; exact (e.symm.measurable hΩ).compl
    have haesm1 : AEStronglyMeasurable
        (Ωᶜ.indicator (fun p ↦ qqpwvdFun Λ₁ Λ₂ f g p.1 p.2)) volume :=
      (hcont_W.indicator hΩ.compl).aestronglyMeasurable
    have haesm2 : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          (4 : ℝ) • ((wignerPhaseShift Λ₁ Λ₂ '' Ω)ᶜ.indicator
            (fun q ↦ stqqpftFun Λ₁.wignerScale Λ₂.wignerScale (quatReflect g) f q.1 q.2)
            (e p))) volume :=
      ((hmeas_S'.indicator himg_compl).comp_measurePreserving hmp).const_smul (4 : ℝ)
    calc eLpNorm (Ωᶜ.indicator (fun p ↦ qqpwvdFun Λ₁ Λ₂ f g p.1 p.2)) 2 volume
        = eLpNorm (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            (4 : ℝ) • ((wignerPhaseShift Λ₁ Λ₂ '' Ω)ᶜ.indicator
              (fun q ↦ stqqpftFun Λ₁.wignerScale Λ₂.wignerScale (quatReflect g) f q.1 q.2)
              (e p))) 2 volume := by
          refine eLpNorm_congr_norm_ae haesm1 haesm2 (ae_of_all _ fun p ↦ ?_)
          by_cases hp : p ∈ Ωᶜ
          · have hep : e p ∈ (wignerPhaseShift Λ₁ Λ₂ '' Ω)ᶜ := by rwa [← hpre_compl] at hp
            rw [Set.indicator_of_mem hp, Set.indicator_of_mem hep, norm_smul,
              norm_qqpwvdFun_eq_four_mul_norm_stqqpftFun Λ₁ Λ₂ hB₁ hB₂ hf hg.1 p.1 p.2,
              Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
            rfl
          · have hep : e p ∉ (wignerPhaseShift Λ₁ Λ₂ '' Ω)ᶜ := by rwa [← hpre_compl] at hp
            simp [hp, hep]
      _ = ENNReal.ofReal 4 * eLpNorm
            (((wignerPhaseShift Λ₁ Λ₂ '' Ω)ᶜ.indicator
              (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
                stqqpftFun Λ₁.wignerScale Λ₂.wignerScale (quatReflect g) f q.1 q.2)) ∘ e)
            2 volume := by
          change eLpNorm ((4 : ℝ) • (((wignerPhaseShift Λ₁ Λ₂ '' Ω)ᶜ.indicator
            (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
              stqqpftFun Λ₁.wignerScale Λ₂.wignerScale (quatReflect g) f q.1 q.2)) ∘ e))
            2 volume = _
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ = ENNReal.ofReal 4 * ((1 / 4 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
            eLpNorm ((wignerPhaseShift Λ₁ Λ₂ '' Ω)ᶜ.indicator
              (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
                stqqpftFun Λ₁.wignerScale Λ₂.wignerScale (quatReflect g) f q.1 q.2))
              2 volume) := by
          rw [eLpNorm_comp_measurePreserving (hmeas_S'.indicator himg_compl) hmp,
            eLpNorm_quarter_volume volume (hmeas_S.indicator himg_compl)
              (hmeas_S'.indicator himg_compl)]
  have hrhs : eLpNorm (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      qqpwvdFun Λ₁ Λ₂ f g p.1 p.2) 2 volume =
      ENNReal.ofReal 4 * ((1 / 4 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
        eLpNorm (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          stqqpftFun Λ₁.wignerScale Λ₂.wignerScale (quatReflect g) f q.1 q.2)
          2 volume) := by
    have haesm2 : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          (4 : ℝ) • stqqpftFun Λ₁.wignerScale Λ₂.wignerScale (quatReflect g) f (e p).1 (e p).2)
        volume :=
      (hmeas_S'.comp_measurePreserving hmp).const_smul (4 : ℝ)
    calc eLpNorm (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            qqpwvdFun Λ₁ Λ₂ f g p.1 p.2) 2 volume
        = eLpNorm (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            (4 : ℝ) • stqqpftFun Λ₁.wignerScale Λ₂.wignerScale (quatReflect g) f (e p).1 (e p).2)
            2 volume := by
          refine eLpNorm_congr_norm_ae hcont_W.aestronglyMeasurable haesm2 (ae_of_all _ fun p ↦ ?_)
          rw [norm_smul,
            norm_qqpwvdFun_eq_four_mul_norm_stqqpftFun Λ₁ Λ₂ hB₁ hB₂ hf hg.1 p.1 p.2,
            Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
          rfl
      _ = ENNReal.ofReal 4 * eLpNorm
            ((fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
              stqqpftFun Λ₁.wignerScale Λ₂.wignerScale (quatReflect g) f q.1 q.2) ∘ e)
            2 volume := by
          change eLpNorm ((4 : ℝ) • ((fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            stqqpftFun Λ₁.wignerScale Λ₂.wignerScale (quatReflect g) f q.1 q.2) ∘ e))
            2 volume = _
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ = ENNReal.ofReal 4 * ((1 / 4 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
            eLpNorm (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
              stqqpftFun Λ₁.wignerScale Λ₂.wignerScale (quatReflect g) f q.1 q.2)
              2 volume) := by
          rw [eLpNorm_comp_measurePreserving hmeas_S' hmp,
            eLpNorm_quarter_volume volume hmeas_S hmeas_S']
  have hc_eq : ENNReal.ofReal 4 * (1 / 4 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 2 := by
    have h4 : ENNReal.ofReal 4 = 4 := by norm_num
    have h4_pow : (4 : ℝ≥0∞) = 2 ^ (2 : ℝ) := by norm_num
    rw [h4, one_div, ENNReal.inv_rpow, h4_pow, ← ENNReal.rpow_mul]
    norm_num
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  simp only [IsEpsConcentrated, hlhs, hrhs, ← mul_assoc, hc_eq]
  rw [mul_comm (ENNReal.ofReal ε) 2, mul_assoc]
  constructor
  · intro h
    have h' := mul_le_mul_of_nonneg_left h (a := (2 : ℝ≥0∞)⁻¹) zero_le
    simpa only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), one_mul] using h'
  · intro h
    exact mul_le_mul_of_nonneg_left h (a := (2 : ℝ≥0∞)) zero_le

/-- **Corollary 4.8.2 (`\eqref{P5eqn52}`, Lieb's uncertainty principle for QQPWVD, `ℝ≥0∞` form)**:
`volume Ω ≥ ((2π)² / (16 |B₁ B₂|)) (1 - ε²)^{q / (q - 2)} (q / 2)^{4 / (q - 2)}`. -/
theorem lieb_uncertainty_qqpwvd_ennreal (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hg : IsNontrivialQuatWindowFun g) (hf : MemLp f 2 volume) (hf_ne : ¬ f =ᵐ[volume] 0)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))} (hΩ : MeasurableSet Ω)
    (hconc : IsEpsConcentrated volume ε Ω (fun p ↦ qqpwvdFun Λ₁ Λ₂ f g p.1 p.2))
    {q : ℝ} (hq : 2 < q) :
    ENNReal.ofReal ((2 * Real.pi) ^ 2 / (16 * |Λ₁.B * Λ₂.B|) *
      (1 - ε ^ 2) ^ (q / (q - 2)) * (q / 2) ^ (4 / (q - 2))) ≤ volume Ω := by
  have hB₁' : Λ₁.wignerScale.B ≠ 0 := by
    rw [QPFTParams.wignerScale_B]; exact mul_ne_zero two_ne_zero hB₁
  have hB₂' : Λ₂.wignerScale.B ≠ 0 := by
    rw [QPFTParams.wignerScale_B]; exact mul_ne_zero two_ne_zero hB₂
  let e := wignerPhaseShiftEquiv Λ₁ Λ₂
  have himg_eq : wignerPhaseShift Λ₁ Λ₂ '' Ω = e.symm ⁻¹' Ω := e.image_eq_preimage_symm Ω
  have himg_meas : MeasurableSet (wignerPhaseShift Λ₁ Λ₂ '' Ω) := by
    rw [himg_eq]; exact e.symm.measurable hΩ
  have hconc' := (isEpsConcentrated_qqpwvd_iff Λ₁ Λ₂ hB₁ hB₂ hg.1 hf hΩ).1 hconc
  have h := lieb_uncertainty_stqqpft_ennreal Λ₁.wignerScale Λ₂.wignerScale hB₁' hB₂'
    hg.reflect hf hf_ne hε₀ hε₁ himg_meas hconc' hq
  rw [volume_image_wignerPhaseShift Λ₁ Λ₂ Ω] at h
  have hB_prod : |Λ₁.wignerScale.B * Λ₂.wignerScale.B| = 4 * |Λ₁.B * Λ₂.B| := by
    rw [QPFTParams.wignerScale_B, QPFTParams.wignerScale_B]
    have h4 : (2 * Λ₁.B) * (2 * Λ₂.B) = 4 * (Λ₁.B * Λ₂.B) := by ring
    rw [h4, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  rw [hB_prod] at h
  have hdiv := mul_le_mul_of_nonneg_left h (zero_le (a := ENNReal.ofReal (1 / 4)))
  conv_rhs at hdiv =>
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
      show (1 / 4 : ℝ) * 4 = 1 by norm_num, ENNReal.ofReal_one, one_mul]
  rw [← ENNReal.ofReal_mul (by norm_num)] at hdiv
  refine hdiv.trans_eq' ?_
  congr 1; ring

/-- **Corollary 4.8.2 (`\eqref{P5eqn52}`, finite-measure real form for QQPWVD)**. -/
theorem lieb_uncertainty_qqpwvd (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hg : IsNontrivialQuatWindowFun g) (hf : MemLp f 2 volume) (hf_ne : ¬ f =ᵐ[volume] 0)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))} (hΩ : MeasurableSet Ω)
    (hΩ_fin : volume Ω ≠ ⊤)
    (hconc : IsEpsConcentrated volume ε Ω (fun p ↦ qqpwvdFun Λ₁ Λ₂ f g p.1 p.2))
    {q : ℝ} (hq : 2 < q) :
    (2 * Real.pi) ^ 2 / (16 * |Λ₁.B * Λ₂.B|) *
      (1 - ε ^ 2) ^ (q / (q - 2)) * (q / 2) ^ (4 / (q - 2)) ≤ (volume Ω).toReal := by
  have hB : 0 < |Λ₁.B * Λ₂.B| := abs_pos.2 (mul_ne_zero hB₁ hB₂)
  have h1 : 0 < 1 - ε ^ 2 := by nlinarith
  exact toReal_le_of_ofReal_le (by positivity) hΩ_fin
    (lieb_uncertainty_qqpwvd_ennreal Λ₁ Λ₂ hB₁ hB₂ hg hf hf_ne hε₀ hε₁ hΩ hconc hq)

/-- **Corollary 4.8.2 (`\eqref{P5eqn53}`, `ε = 0` support lower bound for QQPWVD)**:
`|supp(𝒲^{Λ₁, Λ₂}_ℍ(f, g))| ≥ (π e)² / (4 |B₁ B₂|)`. -/
theorem support_measure_qqpwvd_ge (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hg : IsNontrivialQuatWindowFun g) (hf : MemLp f 2 volume) (hf_ne : ¬ f =ᵐ[volume] 0) :
    ENNReal.ofReal ((Real.pi * Real.exp 1) ^ 2 / (4 * |Λ₁.B * Λ₂.B|)) ≤
      volume (Function.support (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        qqpwvdFun Λ₁ Λ₂ f g p.1 p.2)) := by
  have hB₁' : Λ₁.wignerScale.B ≠ 0 := by
    rw [QPFTParams.wignerScale_B]; exact mul_ne_zero two_ne_zero hB₁
  have hB₂' : Λ₂.wignerScale.B ≠ 0 := by
    rw [QPFTParams.wignerScale_B]; exact mul_ne_zero two_ne_zero hB₂
  let e := wignerPhaseShiftEquiv Λ₁ Λ₂
  set suppW := Function.support (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
    qqpwvdFun Λ₁ Λ₂ f g p.1 p.2)
  set suppS := Function.support (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
    stqqpftFun Λ₁.wignerScale Λ₂.wignerScale (quatReflect g) f q.1 q.2)
  have himg_supp : wignerPhaseShift Λ₁ Λ₂ '' suppW = suppS := by
    ext q
    simp only [suppW, suppS, Function.mem_support, Set.mem_image, ne_eq]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [← norm_eq_zero,
        norm_qqpwvdFun_eq_four_mul_norm_stqqpftFun Λ₁ Λ₂ hB₁ hB₂ hf hg.1.1 p.1 p.2,
        mul_eq_zero] at hp
      push Not at hp
      exact norm_ne_zero_iff.1 hp.2
    · intro hq
      refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
      have heq := e.apply_symm_apply q
      rw [← norm_eq_zero,
        norm_qqpwvdFun_eq_four_mul_norm_stqqpftFun
          Λ₁ Λ₂ hB₁ hB₂ hf hg.1.1 (e.symm q).1 (e.symm q).2,
        mul_eq_zero]
      push Not
      refine ⟨by norm_num, ?_⟩
      change ‖stqqpftFun Λ₁.wignerScale Λ₂.wignerScale (quatReflect g) f
        (e (e.symm q)).1 (e (e.symm q)).2‖ ≠ 0
      rwa [heq, norm_ne_zero_iff]
  have h := support_measure_stqqpft_ge Λ₁.wignerScale Λ₂.wignerScale hB₁' hB₂' hg.reflect hf hf_ne
  change ENNReal.ofReal ((2 * Real.pi * Real.exp 1) ^ 2 /
      |Λ₁.wignerScale.B * Λ₂.wignerScale.B|) ≤ volume suppS at h
  rw [← himg_supp, volume_image_wignerPhaseShift Λ₁ Λ₂ suppW] at h
  have hB_prod : |Λ₁.wignerScale.B * Λ₂.wignerScale.B| = 4 * |Λ₁.B * Λ₂.B| := by
    rw [QPFTParams.wignerScale_B, QPFTParams.wignerScale_B]
    have h4 : (2 * Λ₁.B) * (2 * Λ₂.B) = 4 * (Λ₁.B * Λ₂.B) := by ring
    rw [h4, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  rw [hB_prod] at h
  have hdiv := mul_le_mul_of_nonneg_left h (zero_le (a := ENNReal.ofReal (1 / 4)))
  conv_rhs at hdiv =>
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
      show (1 / 4 : ℝ) * 4 = 1 by norm_num, ENNReal.ofReal_one, one_mul]
  rw [← ENNReal.ofReal_mul (by norm_num)] at hdiv
  refine hdiv.trans_eq' ?_
  congr 1; ring

end Papers.arxiv_2204_09017
