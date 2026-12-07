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

public import Papers.arxiv_2004_14180.DescentAlgebra

import Mathlib.Algebra.Order.Field.Basic

/-!
# Coordinatewise `A_t^1 .. A_t^5` Decomposition and Young Bounds

Pure real-variable coordinate decomposition and pointwise Young inequalities for
`Δ_t - r_t Δ_{t-1} = -(1 - β_t) η̂_t g_t + A_t^1 + A_t^2 + A_t^3 + A_t^4 + A_t^5`
(Lemma 4.6, `sample-acmsmall.tex:696-838`) in "Quantized Adam with Error Feedback"
(`arXiv:2004.14180v2`).

## Main declarations

- `Papers.arxiv_2004_14180.coordTermA1`–`coordTermA5`: scalar definitions matching `A_t^1..A_t^5`.
- `Papers.arxiv_2004_14180.adamCoord_split`: exact rational-and-sqrt algebraic identity.
- `Papers.arxiv_2004_14180.coordTermA1_mul_le_of_pos`, `coordTermA1_eq_zero_of_g_zero`,
  `coordTermA2_mul_le`, `coordTermA3_mul_le`, `coordTermA4_mul_le`, `coordTermA5_mul_le`:
  pointwise Young bounds with weight `(1 - β_t)/10` recovering every term of `constC2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2004_14180

private theorem young_mul_le {a b c : ℝ} (hc : 0 < c) :
    a * b ≤ (c / 2) * a ^ 2 + (1 / (2 * c)) * b ^ 2 := by
  have h2c : 0 < 2 * c := by linarith
  have hmul : 2 * c * (a * b) ≤ c ^ 2 * a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (c * a - b)]
  calc a * b = (2 * c * (a * b)) / (2 * c) := by field_simp [hc.ne']
    _ ≤ (c ^ 2 * a ^ 2 + b ^ 2) / (2 * c) := div_le_div_of_nonneg_right hmul h2c.le
    _ = (c / 2) * a ^ 2 + (1 / (2 * c)) * b ^ 2 := by field_simp [hc.ne']

private theorem sq_div_one_sub_le {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y < 1) :
    x ^ 2 / (1 - x) ≤ y ^ 2 / (1 - y) :=
  div_le_div₀ (sq_nonneg y) (pow_le_pow_left₀ hx0 hxy 2) (sub_pos.mpr hy1)
    (sub_le_sub_left hxy 1)

private theorem affine_sq_div_one_sub_le {K x y : ℝ} (hK : 1 ≤ K) (hx0 : 0 ≤ x)
    (hxy : x ≤ y) (hy1 : y < 1) :
    (x * K + (1 - x)) ^ 2 / (1 - x) ≤ (y * K + (1 - y)) ^ 2 / (1 - y) := by
  have h0x : 0 ≤ x * K + (1 - x) := by
    have : 0 ≤ (K - 1) * x := mul_nonneg (sub_nonneg.mpr hK) hx0
    linarith
  have hle : x * K + (1 - x) ≤ y * K + (1 - y) := by
    have : (K - 1) * x ≤ (K - 1) * y := mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr hK)
    linarith
  exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ h0x hle 2) (sub_pos.mpr hy1)
    (sub_le_sub_left hxy 1)

private theorem one_le_inv_sqrt_const (cfg : AdamSchedule) :
    1 ≤ 1 / Real.sqrt (cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma)) := by
  have hpos : 0 < cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma) :=
    mul_pos (mul_pos cfg.thetaOne_pos cfg.constC1_pos) cfg.one_sub_gamma_pos
  have hle1 : cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma) ≤ 1 := by
    have h1 : cfg.thetaOne * cfg.constC1 ≤ 1 * 1 :=
      mul_le_mul cfg.thetaOne_lt_one.le cfg.constC1_le_one cfg.constC1_pos.le zero_le_one
    have h2 : 1 - cfg.gamma ≤ 1 := sub_le_self 1 cfg.gamma_nonneg
    exact (mul_le_mul h1 h2 cfg.one_sub_gamma_pos.le (by positivity)).trans (by norm_num)
  rw [one_le_div (Real.sqrt_pos.mpr hpos)]
  calc Real.sqrt (cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma)) ≤ Real.sqrt 1 :=
        Real.sqrt_le_sqrt hle1
    _ = 1 := Real.sqrt_one

private theorem sqrt_denom_pos {cfg : AdamSchedule} (s : StepSchedule cfg) {t : ℕ} (ht : 1 ≤ t)
    {x vPrev : ℝ} (hvPrev : 0 ≤ vPrev) :
    0 < Real.sqrt (s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * x ^ 2 + cfg.ε) := by
  have hθ0 : 0 ≤ s.thetaSeq t := (s.thetaSeq_pos ht).le
  have h1mθ : 0 ≤ 1 - s.thetaSeq t := (s.one_sub_thetaSeq_pos ht).le
  exact Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos
    (add_nonneg (mul_nonneg hθ0 hvPrev) (mul_nonneg h1mθ (sq_nonneg _))) cfg.ε_pos)

private theorem sqrt_sv0_pos {cfg : AdamSchedule} (s : StepSchedule cfg) {t : ℕ} (ht : 1 ≤ t)
    {vPrev : ℝ} (hvPrev : 0 ≤ vPrev) :
    0 < Real.sqrt (s.thetaSeq t * vPrev + s.thetaSeq t * cfg.ε) := by
  have hθ0 : 0 < s.thetaSeq t := s.thetaSeq_pos ht
  exact Real.sqrt_pos.mpr
    (add_pos_of_nonneg_of_pos (mul_nonneg hθ0.le hvPrev) (mul_pos hθ0 cfg.ε_pos))

private theorem coord_denom_pos {cfg : AdamSchedule} (s : StepSchedule cfg) {t : ℕ} (ht : 1 ≤ t)
    (g σ : ℝ) {vPrev : ℝ} (hvPrev : 0 ≤ vPrev) :
    0 < 1 - s.thetaSeq t ∧
      0 < Real.sqrt (s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * g ^ 2 + cfg.ε) ∧
      0 < Real.sqrt (s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * σ ^ 2 + cfg.ε) ∧
      0 < Real.sqrt (s.thetaSeq t * vPrev + s.thetaSeq t * cfg.ε) ∧
      0 ≤ s.alphaSeq t / Real.sqrt (s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * σ ^ 2 + cfg.ε) := by
  have hsvh : 0 < Real.sqrt (s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * σ ^ 2 + cfg.ε) :=
    sqrt_denom_pos s ht hvPrev
  exact ⟨s.one_sub_thetaSeq_pos ht, sqrt_denom_pos s ht hvPrev, hsvh, sqrt_sv0_pos s ht hvPrev,
    div_nonneg (s.alphaSeq_pos t ht).le hsvh.le⟩

private theorem adam_sched_pos (cfg : AdamSchedule) (s : StepSchedule cfg) {t : ℕ} (ht : 1 ≤ t) :
    0 ≤ s.betaSeq t ∧ 0 < 1 - s.betaSeq t ∧ 0 < cfg.constC1 ∧ 0 < cfg.thetaOne ∧
      0 < 1 - cfg.gamma ∧ 0 < cfg.α ∧ 0 ≤ cfg.β ∧ 0 < cfg.ε ∧
      0 < Real.sqrt cfg.θ ∧ 0 < 1 - cfg.β :=
  ⟨s.betaSeq_nonneg t ht, s.one_sub_betaSeq_pos ht, cfg.constC1_pos, cfg.thetaOne_pos,
    cfg.one_sub_gamma_pos, cfg.α_pos, cfg.β_nonneg, cfg.ε_pos, Real.sqrt_pos.mpr cfg.θ_pos,
    sub_pos.mpr cfg.β_lt_one⟩

private theorem one_div_sv_sq_le {cfg : AdamSchedule} (s : StepSchedule cfg) {t : ℕ} (ht : 1 ≤ t)
    {g vPrev : ℝ} (hvPrev : 0 ≤ vPrev) :
    1 / (Real.sqrt (s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * g ^ 2 + cfg.ε)) ^ 2 ≤
      1 / cfg.ε := by
  have hθ0 : 0 ≤ s.thetaSeq t := (s.thetaSeq_pos ht).le
  have h1mθ : 0 ≤ 1 - s.thetaSeq t := (s.one_sub_thetaSeq_pos ht).le
  have hnn : 0 ≤ s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * g ^ 2 :=
    add_nonneg (mul_nonneg hθ0 hvPrev) (mul_nonneg h1mθ (sq_nonneg _))
  rw [Real.sq_sqrt (add_nonneg hnn cfg.ε_pos.le)]
  exact one_div_le_one_div_of_le cfg.ε_pos (by linarith)

private theorem eps_div_sv_sq_le {cfg : AdamSchedule} (s : StepSchedule cfg) {t : ℕ} (ht : 1 ≤ t)
    {g vPrev : ℝ} (hvPrev : 0 ≤ vPrev) :
    cfg.ε / (Real.sqrt (s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * g ^ 2 + cfg.ε)) ^ 2 ≤ 1 := by
  have hθ0 : 0 ≤ s.thetaSeq t := (s.thetaSeq_pos ht).le
  have h1mθ : 0 ≤ 1 - s.thetaSeq t := (s.one_sub_thetaSeq_pos ht).le
  have hnn : 0 ≤ s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * g ^ 2 :=
    add_nonneg (mul_nonneg hθ0 hvPrev) (mul_nonneg h1mθ (sq_nonneg _))
  rw [Real.sq_sqrt (add_nonneg hnn cfg.ε_pos.le),
    div_le_one (add_pos_of_nonneg_of_pos hnn cfg.ε_pos)]
  linarith

private theorem sqrt_one_sub_mul_g_le_sv {cfg : AdamSchedule} (s : StepSchedule cfg) {t : ℕ}
    (ht : 1 ≤ t) {g vPrev : ℝ} (hvPrev : 0 ≤ vPrev) :
    Real.sqrt (1 - s.thetaSeq t) * |g| ≤
      Real.sqrt (s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * g ^ 2 + cfg.ε) := by
  have hθ0 : 0 ≤ s.thetaSeq t := (s.thetaSeq_pos ht).le
  have h1mθ : 0 ≤ 1 - s.thetaSeq t := (s.one_sub_thetaSeq_pos ht).le
  have hsq : (1 - s.thetaSeq t) * g ^ 2 ≤
      s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * g ^ 2 + cfg.ε := by
    have : 0 ≤ s.thetaSeq t * vPrev := mul_nonneg hθ0 hvPrev
    linarith [cfg.ε_pos]
  have hr := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_mul h1mθ, Real.sqrt_sq_eq_abs] at hr

private theorem sqrt_one_sub_mul_eps_le_sv {cfg : AdamSchedule} (s : StepSchedule cfg) {t : ℕ}
    (ht : 1 ≤ t) {g vPrev : ℝ} (hvPrev : 0 ≤ vPrev) :
    Real.sqrt (1 - s.thetaSeq t) * Real.sqrt cfg.ε ≤
      Real.sqrt (s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * g ^ 2 + cfg.ε) := by
  have hθ0 : 0 ≤ s.thetaSeq t := (s.thetaSeq_pos ht).le
  have h1mθ : 0 ≤ 1 - s.thetaSeq t := (s.one_sub_thetaSeq_pos ht).le
  have hsq : (1 - s.thetaSeq t) * cfg.ε ≤
      s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * g ^ 2 + cfg.ε := by
    have h1 : 0 ≤ s.thetaSeq t * vPrev := mul_nonneg hθ0 hvPrev
    have h2 : 0 ≤ (1 - s.thetaSeq t) * g ^ 2 := mul_nonneg h1mθ (sq_nonneg _)
    have h3 : (1 - s.thetaSeq t) * cfg.ε ≤ 1 * cfg.ε :=
      mul_le_mul_of_nonneg_right (sub_le_self 1 hθ0) cfg.ε_pos.le
    linarith
  have hr := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_mul h1mθ] at hr

private theorem sqrt_one_sub_mul_se_le_svh {cfg : AdamSchedule} (s : StepSchedule cfg) {t : ℕ}
    (ht : 1 ≤ t) {σ vPrev : ℝ} (hvPrev : 0 ≤ vPrev) :
    Real.sqrt (1 - s.thetaSeq t) * Real.sqrt (σ ^ 2 + cfg.ε) ≤
      Real.sqrt (s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * σ ^ 2 + cfg.ε) := by
  have hθ0 : 0 ≤ s.thetaSeq t := (s.thetaSeq_pos ht).le
  have h1mθ : 0 ≤ 1 - s.thetaSeq t := (s.one_sub_thetaSeq_pos ht).le
  have hsq : (1 - s.thetaSeq t) * (σ ^ 2 + cfg.ε) ≤
      s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * σ ^ 2 + cfg.ε := by
    have h1 : 0 ≤ s.thetaSeq t * vPrev := mul_nonneg hθ0 hvPrev
    have h2 : (1 - s.thetaSeq t) * cfg.ε ≤ 1 * cfg.ε :=
      mul_le_mul_of_nonneg_right (sub_le_self 1 hθ0) cfg.ε_pos.le
    linarith
  have hr := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_mul h1mθ] at hr

private theorem eta_mul_sigma_sq_le {cfg : AdamSchedule} (s : StepSchedule cfg) {t : ℕ}
    (ht : 1 ≤ t) {vPrev σ G : ℝ} (hvPrev : 0 ≤ vPrev) (hσ0 : 0 ≤ σ) (hσG : σ ≤ G) :
    (s.alphaSeq t / Real.sqrt (s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * σ ^ 2 + cfg.ε)) *
        σ ^ 2 ≤ cfg.α * G / Real.sqrt cfg.θ := by
  set vh := s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * σ ^ 2
  have hθ0 : 0 ≤ s.thetaSeq t := (s.thetaSeq_pos ht).le
  have h1mθ : 0 < 1 - s.thetaSeq t := s.one_sub_thetaSeq_pos ht
  have hG0 : 0 ≤ G := hσ0.trans hσG
  rcases eq_or_lt_of_le hσ0 with rfl | hσpos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact div_nonneg (mul_nonneg cfg.α_pos.le hG0) (Real.sqrt_nonneg _)
  have hlo_pos : 0 < Real.sqrt (1 - s.thetaSeq t) * σ :=
    mul_pos (Real.sqrt_pos.mpr h1mθ) hσpos
  have hlo_le : Real.sqrt (1 - s.thetaSeq t) * σ ≤ Real.sqrt (vh + cfg.ε) := by
    have h1 : (1 - s.thetaSeq t) * σ ^ 2 ≤ vh + cfg.ε := by
      have : 0 ≤ s.thetaSeq t * vPrev := mul_nonneg hθ0 hvPrev
      linarith [cfg.ε_pos]
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_mul h1mθ.le, Real.sqrt_sq hσ0] at h2
  calc (s.alphaSeq t / Real.sqrt (vh + cfg.ε)) * σ ^ 2
      ≤ (s.alphaSeq t / (Real.sqrt (1 - s.thetaSeq t) * σ)) * σ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (s.alphaSeq_pos t ht).le hlo_pos hlo_le) (sq_nonneg _)
    _ = (s.alphaSeq t / Real.sqrt (1 - s.thetaSeq t)) * σ := by field_simp [hσpos.ne']
    _ ≤ (cfg.α / Real.sqrt cfg.θ) * G :=
        mul_le_mul (s.alpha_div_sqrt_one_sub_theta_le t ht) hσG hσ0
          (div_nonneg cfg.α_pos.le (Real.sqrt_nonneg _))
    _ = cfg.α * G / Real.sqrt cfg.θ := by ring

private theorem eta_mul_eps_sq_le {cfg : AdamSchedule} (s : StepSchedule cfg) {t : ℕ}
    (ht : 1 ≤ t) {vPrev σ : ℝ} (hvPrev : 0 ≤ vPrev) :
    (s.alphaSeq t / Real.sqrt (s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * σ ^ 2 + cfg.ε)) *
        cfg.ε ^ 2 ≤ (cfg.α / Real.sqrt cfg.θ) * (cfg.ε * Real.sqrt cfg.ε) := by
  set vh := s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * σ ^ 2
  have h1mθ : 0 < 1 - s.thetaSeq t := s.one_sub_thetaSeq_pos ht
  have hlo_pos : 0 < Real.sqrt (1 - s.thetaSeq t) * Real.sqrt cfg.ε :=
    mul_pos (Real.sqrt_pos.mpr h1mθ) (Real.sqrt_pos.mpr cfg.ε_pos)
  have hlo_le := sqrt_one_sub_mul_eps_le_sv s ht hvPrev (g := σ)
  have hsε : Real.sqrt cfg.ε ≠ 0 := (Real.sqrt_pos.mpr cfg.ε_pos).ne'
  have hε_eq : cfg.ε ^ 2 / Real.sqrt cfg.ε = cfg.ε * Real.sqrt cfg.ε := by
    rw [div_eq_iff hsε]
    calc cfg.ε ^ 2 = cfg.ε * cfg.ε := by ring
      _ = cfg.ε * (Real.sqrt cfg.ε * Real.sqrt cfg.ε) := by rw [Real.mul_self_sqrt cfg.ε_pos.le]
      _ = cfg.ε * Real.sqrt cfg.ε * Real.sqrt cfg.ε := by ring
  calc (s.alphaSeq t / Real.sqrt (vh + cfg.ε)) * cfg.ε ^ 2
      ≤ (s.alphaSeq t / (Real.sqrt (1 - s.thetaSeq t) * Real.sqrt cfg.ε)) * cfg.ε ^ 2 :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (s.alphaSeq_pos t ht).le hlo_pos hlo_le) (sq_nonneg _)
    _ = (s.alphaSeq t / Real.sqrt (1 - s.thetaSeq t)) * (cfg.ε ^ 2 / Real.sqrt cfg.ε) := by ring
    _ = (s.alphaSeq t / Real.sqrt (1 - s.thetaSeq t)) * (cfg.ε * Real.sqrt cfg.ε) := by rw [hε_eq]
    _ ≤ (cfg.α / Real.sqrt cfg.θ) * (cfg.ε * Real.sqrt cfg.ε) :=
        mul_le_mul_of_nonneg_right (s.alpha_div_sqrt_one_sub_theta_le t ht)
          (mul_nonneg cfg.ε_pos.le (Real.sqrt_nonneg _))

private theorem eta_mul_sigma_eps_le {cfg : AdamSchedule} (s : StepSchedule cfg) {t : ℕ}
    (ht : 1 ≤ t) {vPrev σ G : ℝ} (hvPrev : 0 ≤ vPrev) (hσG : σ ^ 2 ≤ G ^ 2) :
    (s.alphaSeq t / Real.sqrt (s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * σ ^ 2 + cfg.ε)) *
        (σ ^ 2 + cfg.ε) ≤ cfg.α * Real.sqrt (G ^ 2 + cfg.ε) / Real.sqrt cfg.θ := by
  set vh := s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * σ ^ 2
  have h1mθ : 0 < 1 - s.thetaSeq t := s.one_sub_thetaSeq_pos ht
  have hse_pos : 0 < σ ^ 2 + cfg.ε := add_pos_of_nonneg_of_pos (sq_nonneg _) cfg.ε_pos
  have hlo_pos : 0 < Real.sqrt (1 - s.thetaSeq t) * Real.sqrt (σ ^ 2 + cfg.ε) :=
    mul_pos (Real.sqrt_pos.mpr h1mθ) (Real.sqrt_pos.mpr hse_pos)
  have hlo_le := sqrt_one_sub_mul_se_le_svh s ht hvPrev (σ := σ)
  have hs_ne : Real.sqrt (σ ^ 2 + cfg.ε) ≠ 0 := (Real.sqrt_pos.mpr hse_pos).ne'
  have hsq_div : (σ ^ 2 + cfg.ε) / Real.sqrt (σ ^ 2 + cfg.ε) = Real.sqrt (σ ^ 2 + cfg.ε) := by
    rw [div_eq_iff hs_ne, Real.mul_self_sqrt hse_pos.le]
  calc (s.alphaSeq t / Real.sqrt (vh + cfg.ε)) * (σ ^ 2 + cfg.ε)
      ≤ (s.alphaSeq t / (Real.sqrt (1 - s.thetaSeq t) * Real.sqrt (σ ^ 2 + cfg.ε))) *
          (σ ^ 2 + cfg.ε) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (s.alphaSeq_pos t ht).le hlo_pos hlo_le) hse_pos.le
    _ = (s.alphaSeq t / Real.sqrt (1 - s.thetaSeq t)) *
          ((σ ^ 2 + cfg.ε) / Real.sqrt (σ ^ 2 + cfg.ε)) := by ring
    _ = (s.alphaSeq t / Real.sqrt (1 - s.thetaSeq t)) * Real.sqrt (σ ^ 2 + cfg.ε) := by rw [hsq_div]
    _ ≤ (cfg.α / Real.sqrt cfg.θ) * Real.sqrt (G ^ 2 + cfg.ε) :=
        mul_le_mul (s.alpha_div_sqrt_one_sub_theta_le t ht)
          (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
          (div_nonneg cfg.α_pos.le (Real.sqrt_nonneg _))
    _ = cfg.α * Real.sqrt (G ^ 2 + cfg.ε) / Real.sqrt cfg.θ := by ring

private theorem beta_mPrev_div_sv0_le {cfg : AdamSchedule} (s : StepSchedule cfg) {t : ℕ}
    (ht : 1 ≤ t) {mPrev vPrev : ℝ} (hvPrev : 0 ≤ vPrev)
    (hm_sq : mPrev ^ 2 ≤ vPrev / (cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t))) :
    |s.betaSeq t * mPrev / Real.sqrt (s.thetaSeq t * vPrev + s.thetaSeq t * cfg.ε)| ≤ s.betaSeq t /
      Real.sqrt (cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t)) := by
  have hθ1 : 0 < cfg.thetaOne := cfg.thetaOne_pos
  have hc1 : 0 < cfg.constC1 := cfg.constC1_pos
  have h1mg : 0 < 1 - cfg.gamma := cfg.one_sub_gamma_pos
  have h1mθ : 0 < 1 - s.thetaSeq t := s.one_sub_thetaSeq_pos ht
  have hβ0 : 0 ≤ s.betaSeq t := s.betaSeq_nonneg t ht
  have hden_pos := sqrt_sv0_pos s ht hvPrev
  have hsq : (s.betaSeq t * mPrev / Real.sqrt (s.thetaSeq t * vPrev + s.thetaSeq t * cfg.ε)) ^ 2 ≤
      (s.betaSeq t) ^ 2 / (cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t)) := by
    have hsv0_nn : 0 ≤ s.thetaSeq t * vPrev + s.thetaSeq t * cfg.ε :=
      add_nonneg (mul_nonneg (s.thetaSeq_pos ht).le hvPrev)
        (mul_nonneg (s.thetaSeq_pos ht).le cfg.ε_pos.le)
    rw [div_pow, mul_pow, Real.sq_sqrt hsv0_nn]
    rcases eq_or_lt_of_le hvPrev with rfl | hvpos
    · simp only [zero_div] at hm_sq
      have hm0 : mPrev = 0 := sq_eq_zero_iff.mp (le_antisymm hm_sq (sq_nonneg _))
      simp only [hm0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div]
      positivity
    have hθ_ge : cfg.thetaOne * vPrev ≤ s.thetaSeq t * vPrev + s.thetaSeq t * cfg.ε := by
      have h1 : cfg.thetaOne * vPrev ≤ s.thetaSeq t * vPrev :=
        mul_le_mul_of_nonneg_right (s.thetaSeq_ge_thetaOne t ht) hvPrev
      have h2 : 0 ≤ s.thetaSeq t * cfg.ε := mul_nonneg (s.thetaSeq_pos ht).le cfg.ε_pos.le
      linarith
    calc (s.betaSeq t) ^ 2 * mPrev ^ 2 / (s.thetaSeq t * vPrev + s.thetaSeq t * cfg.ε)
        ≤ (s.betaSeq t) ^ 2 * (vPrev / (cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t))) /
            (cfg.thetaOne * vPrev) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hm_sq (sq_nonneg _)) (mul_pos hθ1 hvpos) hθ_ge
      _ = (s.betaSeq t) ^ 2 /
            (cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t)) := by
          field_simp [hvpos.ne', hθ1.ne', hc1.ne', h1mg.ne', h1mθ.ne']
  have hroot := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hβ0] at hroot
  exact hroot

/-- Scalar coordinatewise error term `A_t^1` (`sample-acmsmall.tex:699`). -/
@[expose] def coordTermA1 {cfg : AdamSchedule} (s : StepSchedule cfg) (t : ℕ)
    (g σ mPrev vPrev : ℝ) : ℝ :=
  let v := s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * g ^ 2
  let vh := s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * σ ^ 2
  let sv := Real.sqrt (v + cfg.ε)
  let svh := Real.sqrt (vh + cfg.ε)
  let sv0 := Real.sqrt (s.thetaSeq t * vPrev + s.thetaSeq t * cfg.ε)
  let η := s.alphaSeq t / svh
  η * g * ((1 - s.thetaSeq t) * g / sv) *
    (s.betaSeq t * mPrev / (sv + sv0) + (1 - s.betaSeq t) * g / (sv + svh))

/-- Scalar coordinatewise error term `A_t^2` (`sample-acmsmall.tex:700`). -/
@[expose] def coordTermA2 {cfg : AdamSchedule} (s : StepSchedule cfg) (t : ℕ)
    (g σ vPrev : ℝ) : ℝ :=
  let v := s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * g ^ 2;
  let vh := s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * σ ^ 2;
  let sv := Real.sqrt (v + cfg.ε);
  let svh := Real.sqrt (vh + cfg.ε);
  let η := s.alphaSeq t / svh;
  -(η * σ * ((1 - s.thetaSeq t) * g / sv) * ((1 - s.betaSeq t) * σ / (sv + svh)))

/-- Scalar coordinatewise error term `A_t^3` (`sample-acmsmall.tex:700`). -/
@[expose] def coordTermA3 {cfg : AdamSchedule} (s : StepSchedule cfg) (t : ℕ)
    (g mPrev vPrev σ : ℝ) : ℝ :=
  let v := s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * g ^ 2
  let vh := s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * σ ^ 2
  let sv := Real.sqrt (v + cfg.ε)
  let svh := Real.sqrt (vh + cfg.ε)
  let sv0 := Real.sqrt (s.thetaSeq t * vPrev + s.thetaSeq t * cfg.ε)
  let η := s.alphaSeq t / svh
  η * cfg.ε * ((1 - s.thetaSeq t) / sv) * (s.betaSeq t * mPrev / (sv + sv0))

/-- Scalar coordinatewise error term `A_t^4` (`sample-acmsmall.tex:701`). -/
@[expose] def coordTermA4 {cfg : AdamSchedule} (s : StepSchedule cfg) (t : ℕ)
    (g σ mPrev vPrev : ℝ) : ℝ :=
  let v := s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * g ^ 2
  let vh := s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * σ ^ 2
  let sv := Real.sqrt (v + cfg.ε)
  let svh := Real.sqrt (vh + cfg.ε)
  let sv0 := Real.sqrt (s.thetaSeq t * vPrev + s.thetaSeq t * cfg.ε)
  let η := s.alphaSeq t / svh
  η * Real.sqrt (σ ^ 2 + cfg.ε) * ((1 - s.thetaSeq t) * g / sv) *
    (s.betaSeq t * mPrev / sv0) *
    (Real.sqrt (1 - s.thetaSeq t) * g / (sv + sv0)) *
    (Real.sqrt (1 - s.thetaSeq t) * Real.sqrt (σ ^ 2 + cfg.ε) / (svh + sv0))

/-- Scalar coordinatewise error term `A_t^5` (`sample-acmsmall.tex:702`). -/
@[expose] def coordTermA5 {cfg : AdamSchedule} (s : StepSchedule cfg) (t : ℕ)
    (g σ mPrev vPrev : ℝ) : ℝ :=
  let v := s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * g ^ 2
  let vh := s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * σ ^ 2
  let sv := Real.sqrt (v + cfg.ε)
  let svh := Real.sqrt (vh + cfg.ε)
  let sv0 := Real.sqrt (s.thetaSeq t * vPrev + s.thetaSeq t * cfg.ε)
  let η := s.alphaSeq t / svh
  η * Real.sqrt (σ ^ 2 + cfg.ε) * ((1 - s.thetaSeq t) * Real.sqrt cfg.ε / sv) *
    (s.betaSeq t * mPrev / sv0) *
    (Real.sqrt (1 - s.thetaSeq t) * Real.sqrt cfg.ε / (sv + sv0)) *
    (Real.sqrt (1 - s.thetaSeq t) * Real.sqrt (σ ^ 2 + cfg.ε) / (svh + sv0))

/-- Exact coordinatewise algebraic identity (`sample-acmsmall.tex:706-711`):
`Δ_t - r_t Δ_{t-1} = -(1 - β_t) η̂_t g_t + A_t^1 + A_t^2 + A_t^3 + A_t^4 + A_t^5`. -/
theorem adamCoord_split {cfg : AdamSchedule} (s : StepSchedule cfg) {t : ℕ} (ht : 1 ≤ t)
    {g σ mPrev vPrev : ℝ} (hvPrev : 0 ≤ vPrev) :
    let v := s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * g ^ 2;
    let vh := s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * σ ^ 2;
    let sv := Real.sqrt (v + cfg.ε);
    let svh := Real.sqrt (vh + cfg.ε);
    let sv0 := Real.sqrt (s.thetaSeq t * vPrev + s.thetaSeq t * cfg.ε);
    let η := s.alphaSeq t / svh;
    -(s.alphaSeq t * (s.betaSeq t * mPrev + (1 - s.betaSeq t) * g) / sv) +
        s.betaSeq t * s.alphaSeq t * mPrev / sv0 =
      -(1 - s.betaSeq t) * η * g +
        coordTermA1 s t g σ mPrev vPrev + coordTermA2 s t g σ vPrev +
        coordTermA3 s t g mPrev vPrev σ + coordTermA4 s t g σ mPrev vPrev +
        coordTermA5 s t g σ mPrev vPrev := by
  intro v vh sv svh sv0 η
  have h1mθ : 0 ≤ 1 - s.thetaSeq t := (s.one_sub_thetaSeq_pos ht).le
  have hsv_pos : 0 < sv := sqrt_denom_pos s ht hvPrev
  have hsvh_pos : 0 < svh := sqrt_denom_pos s ht hvPrev
  have hsv0_pos : 0 < sv0 := sqrt_sv0_pos s ht hvPrev
  have hsv_sq : sv ^ 2 = v + cfg.ε :=
    Real.sq_sqrt (add_nonneg (add_nonneg (mul_nonneg (s.thetaSeq_pos ht).le hvPrev)
      (mul_nonneg h1mθ (sq_nonneg _))) cfg.ε_pos.le)
  have hsvh_sq : svh ^ 2 = vh + cfg.ε :=
    Real.sq_sqrt (add_nonneg (add_nonneg (mul_nonneg (s.thetaSeq_pos ht).le hvPrev)
      (mul_nonneg h1mθ (sq_nonneg _))) cfg.ε_pos.le)
  have hsv0_sq : sv0 ^ 2 = s.thetaSeq t * vPrev + s.thetaSeq t * cfg.ε :=
    Real.sq_sqrt (by have hθ := s.thetaSeq_pos ht; have hε := cfg.ε_pos; positivity)
  have h1mθ_sq : Real.sqrt (1 - s.thetaSeq t) ^ 2 = 1 - s.thetaSeq t := Real.sq_sqrt h1mθ
  have hσε_sq : Real.sqrt (σ ^ 2 + cfg.ε) ^ 2 = σ ^ 2 + cfg.ε :=
    Real.sq_sqrt (add_pos_of_nonneg_of_pos (sq_nonneg _) cfg.ε_pos).le
  have hε_sq : Real.sqrt cfg.ε ^ 2 = cfg.ε := Real.sq_sqrt cfg.ε_pos.le
  have hsplit1 : -(1 - s.betaSeq t) * s.alphaSeq t * g / sv =
      -(1 - s.betaSeq t) * η * g +
        η * g * ((1 - s.thetaSeq t) * g / sv) * ((1 - s.betaSeq t) * g / (sv + svh)) +
        coordTermA2 s t g σ vPrev := by
    change -(1 - s.betaSeq t) * s.alphaSeq t * g / sv =
      -(1 - s.betaSeq t) * (s.alphaSeq t / svh) * g +
        (s.alphaSeq t / svh) * g * ((1 - s.thetaSeq t) * g / sv) *
          ((1 - s.betaSeq t) * g / (sv + svh)) +
        -((s.alphaSeq t / svh) * σ * ((1 - s.thetaSeq t) * g / sv) *
          ((1 - s.betaSeq t) * σ / (sv + svh)))
    field_simp [hsv_pos.ne', hsvh_pos.ne', (add_pos hsv_pos hsvh_pos).ne']
    have hdiff : sv ^ 2 - svh ^ 2 = (1 - s.thetaSeq t) * (g ^ 2 - σ ^ 2) := by
      rw [hsv_sq, hsvh_sq]; simp only [v, vh]; ring
    linear_combination s.alphaSeq t * (1 - s.betaSeq t) * g * hdiff
  have hinv1 : 1 / sv0 - 1 / sv =
      (1 - s.thetaSeq t) * (g ^ 2 + cfg.ε) / (sv * sv0 * (sv + sv0)) := by
    field_simp [hsv_pos.ne', hsv0_pos.ne', (add_pos hsv_pos hsv0_pos).ne']
    have hdiff : sv ^ 2 - sv0 ^ 2 = (1 - s.thetaSeq t) * (g ^ 2 + cfg.ε) := by
      rw [hsv_sq, hsv0_sq]; simp only [v]; ring
    linear_combination hdiff
  have hinv2 : 1 / sv0 - 1 / svh =
      (1 - s.thetaSeq t) * (σ ^ 2 + cfg.ε) / (svh * sv0 * (svh + sv0)) := by
    field_simp [hsvh_pos.ne', hsv0_pos.ne', (add_pos hsvh_pos hsv0_pos).ne']
    have hdiff : svh ^ 2 - sv0 ^ 2 = (1 - s.thetaSeq t) * (σ ^ 2 + cfg.ε) := by
      rw [hsvh_sq, hsv0_sq]; simp only [vh]; ring
    linear_combination hdiff
  have hinv0 : 1 / sv0 = 1 / svh + (1 - s.thetaSeq t) * (σ ^ 2 + cfg.ε) /
      (svh * sv0 * (svh + sv0)) := by linarith
  have hsplit2 : s.betaSeq t * s.alphaSeq t * mPrev * (1 / sv0 - 1 / sv) =
      η * g * ((1 - s.thetaSeq t) * g / sv) * (s.betaSeq t * mPrev / (sv + sv0)) +
        coordTermA3 s t g mPrev vPrev σ + coordTermA4 s t g σ mPrev vPrev +
        coordTermA5 s t g σ mPrev vPrev := by
    rw [hinv1]
    have h45 : coordTermA4 s t g σ mPrev vPrev + coordTermA5 s t g σ mPrev vPrev =
        η * s.betaSeq t * mPrev * (1 - s.thetaSeq t) ^ 2 * (g ^ 2 + cfg.ε) * (σ ^ 2 + cfg.ε) /
          (sv * sv0 * (sv + sv0) * (svh + sv0)) := by
      change (s.alphaSeq t / svh) * Real.sqrt (σ ^ 2 + cfg.ε) * ((1 - s.thetaSeq t) * g / sv) *
          (s.betaSeq t * mPrev / sv0) * (Real.sqrt (1 - s.thetaSeq t) * g / (sv + sv0)) *
          (Real.sqrt (1 - s.thetaSeq t) * Real.sqrt (σ ^ 2 + cfg.ε) / (svh + sv0)) +
          (s.alphaSeq t / svh) * Real.sqrt (σ ^ 2 + cfg.ε) *
          ((1 - s.thetaSeq t) * Real.sqrt cfg.ε / sv) * (s.betaSeq t * mPrev / sv0) *
          (Real.sqrt (1 - s.thetaSeq t) * Real.sqrt cfg.ε / (sv + sv0)) *
          (Real.sqrt (1 - s.thetaSeq t) * Real.sqrt (σ ^ 2 + cfg.ε) / (svh + sv0)) = _
      have ha :
          (s.alphaSeq t / svh) * Real.sqrt (σ ^ 2 + cfg.ε) * ((1 - s.thetaSeq t) * g / sv) *
            (s.betaSeq t * mPrev / sv0) * (Real.sqrt (1 - s.thetaSeq t) * g / (sv + sv0)) *
            (Real.sqrt (1 - s.thetaSeq t) * Real.sqrt (σ ^ 2 + cfg.ε) / (svh + sv0)) +
          (s.alphaSeq t / svh) * Real.sqrt (σ ^ 2 + cfg.ε) *
            ((1 - s.thetaSeq t) * Real.sqrt cfg.ε / sv) * (s.betaSeq t * mPrev / sv0) *
            (Real.sqrt (1 - s.thetaSeq t) * Real.sqrt cfg.ε / (sv + sv0)) *
            (Real.sqrt (1 - s.thetaSeq t) * Real.sqrt (σ ^ 2 + cfg.ε) / (svh + sv0)) =
          (s.alphaSeq t / svh) * s.betaSeq t * mPrev * (1 - s.thetaSeq t) *
            (Real.sqrt (1 - s.thetaSeq t) ^ 2) * (Real.sqrt (σ ^ 2 + cfg.ε) ^ 2) *
            (g ^ 2 + Real.sqrt cfg.ε ^ 2) / (sv * sv0 * (sv + sv0) * (svh + sv0)) := by
        field_simp [hsv_pos.ne', hsvh_pos.ne', hsv0_pos.ne',
          (add_pos hsv_pos hsv0_pos).ne', (add_pos hsvh_pos hsv0_pos).ne']
      rw [ha, h1mθ_sq, hσε_sq, hε_sq]
      ring
    have hA3 : coordTermA3 s t g mPrev vPrev σ =
        (s.alphaSeq t / svh) * cfg.ε * ((1 - s.thetaSeq t) / sv) *
          (s.betaSeq t * mPrev / (sv + sv0)) := rfl
    rw [add_assoc, h45, hA3]
    calc s.betaSeq t * s.alphaSeq t * mPrev *
          ((1 - s.thetaSeq t) * (g ^ 2 + cfg.ε) / (sv * sv0 * (sv + sv0)))
        = s.betaSeq t * s.alphaSeq t * mPrev * (1 - s.thetaSeq t) * (g ^ 2 + cfg.ε) /
            (sv * (sv + sv0)) * (1 / sv0) := by
          field_simp [hsv_pos.ne', hsv0_pos.ne', (add_pos hsv_pos hsv0_pos).ne']
      _ = s.betaSeq t * s.alphaSeq t * mPrev * (1 - s.thetaSeq t) * (g ^ 2 + cfg.ε) /
            (sv * (sv + sv0)) *
            (1 / svh + (1 - s.thetaSeq t) * (σ ^ 2 + cfg.ε) / (svh * sv0 * (svh + sv0))) := by
          rw [hinv0]
      _ = η * g * ((1 - s.thetaSeq t) * g / sv) *
            (s.betaSeq t * mPrev / (sv + sv0)) +
            (s.alphaSeq t / svh) * cfg.ε * ((1 - s.thetaSeq t) / sv) *
              (s.betaSeq t * mPrev / (sv + sv0)) +
            η * s.betaSeq t * mPrev * (1 - s.thetaSeq t) ^ 2 *
              (g ^ 2 + cfg.ε) * (σ ^ 2 + cfg.ε) / (sv * sv0 * (sv + sv0) * (svh + sv0)) := by
          dsimp only [η]
          field_simp [hsv_pos.ne', hsvh_pos.ne', hsv0_pos.ne',
            (add_pos hsv_pos hsv0_pos).ne', (add_pos hsvh_pos hsv0_pos).ne']
  have hA1 : coordTermA1 s t g σ mPrev vPrev =
      η * g * ((1 - s.thetaSeq t) * g / sv) * (s.betaSeq t * mPrev / (sv + sv0)) +
        η * g * ((1 - s.thetaSeq t) * g / sv) * ((1 - s.betaSeq t) * g / (sv + svh)) := by
    change η * g * ((1 - s.thetaSeq t) * g / sv) *
        (s.betaSeq t * mPrev / (sv + sv0) + (1 - s.betaSeq t) * g / (sv + svh)) = _
    ring
  calc -(s.alphaSeq t * (s.betaSeq t * mPrev + (1 - s.betaSeq t) * g) / sv) +
        s.betaSeq t * s.alphaSeq t * mPrev / sv0
      = -(1 - s.betaSeq t) * s.alphaSeq t * g / sv +
          s.betaSeq t * s.alphaSeq t * mPrev * (1 / sv0 - 1 / sv) := by
        field_simp [hsv_pos.ne', hsv0_pos.ne']; ring
    _ = (-(1 - s.betaSeq t) * η * g +
          η * g * ((1 - s.thetaSeq t) * g / sv) * ((1 - s.betaSeq t) * g / (sv + svh)) +
          coordTermA2 s t g σ vPrev) +
          (η * g * ((1 - s.thetaSeq t) * g / sv) * (s.betaSeq t * mPrev / (sv + sv0)) +
            coordTermA3 s t g mPrev vPrev σ + coordTermA4 s t g σ mPrev vPrev +
            coordTermA5 s t g σ mPrev vPrev) := by rw [hsplit1, hsplit2]
    _ = -(1 - s.betaSeq t) * η * g + coordTermA1 s t g σ mPrev vPrev +
          coordTermA2 s t g σ vPrev + coordTermA3 s t g mPrev vPrev σ +
          coordTermA4 s t g σ mPrev vPrev + coordTermA5 s t g σ mPrev vPrev := by
        rw [hA1]; ring

@[simp]
theorem coordTermA1_eq_zero_of_g_zero {cfg : AdamSchedule} (s : StepSchedule cfg) (t : ℕ)
    (σ mPrev vPrev : ℝ) : coordTermA1 s t 0 σ mPrev vPrev = 0 := by
  simp [coordTermA1]

/-- Young bound on `z * coordTermA1` when `0 < σ` (`sample-acmsmall.tex:749-758`). -/
theorem coordTermA1_mul_le_of_pos {cfg : AdamSchedule} (s : StepSchedule cfg) {t : ℕ}
    (ht : 1 ≤ t) {g σ mPrev vPrev G : ℝ} (hvPrev : 0 ≤ vPrev) (hσ_pos : 0 < σ) (hσG : σ ≤ G)
    (hm_sq : mPrev ^ 2 ≤ vPrev / (cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t)))
    (z : ℝ) :
    let vh := s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * σ ^ 2;
    let η := s.alphaSeq t / Real.sqrt (vh + cfg.ε);
    z * coordTermA1 s t g σ mPrev vPrev ≤
      ((1 - s.betaSeq t) / 10) * (η * z ^ 2 * (g ^ 2 / σ ^ 2)) +
        ((5 * cfg.α * G * (1 - cfg.β)) / (2 * cfg.ε * Real.sqrt cfg.θ) *
          (cfg.β / ((1 - cfg.β) * Real.sqrt (cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma))) +
            1) ^ 2) * (1 - s.thetaSeq t) * g ^ 2 := by
  intro vh η
  set v := s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * g ^ 2
  set sv := Real.sqrt (v + cfg.ε)
  set svh := Real.sqrt (vh + cfg.ε)
  set sv0 := Real.sqrt (s.thetaSeq t * vPrev + s.thetaSeq t * cfg.ε)
  set K := 1 / Real.sqrt (cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma))
  have h1mθ : 0 < 1 - s.thetaSeq t := s.one_sub_thetaSeq_pos ht
  have hsv_pos : 0 < sv := sqrt_denom_pos s ht hvPrev
  have hsvh_pos : 0 < svh := sqrt_denom_pos s ht hvPrev
  have hsv0_pos : 0 < sv0 := sqrt_sv0_pos s ht hvPrev
  have hη_nn : 0 ≤ η := div_nonneg (s.alphaSeq_pos t ht).le hsvh_pos.le
  have hm_term : |s.betaSeq t * mPrev / (sv + sv0)| ≤
      s.betaSeq t * K / Real.sqrt (1 - s.thetaSeq t) := by
    rw [abs_div, abs_of_pos (add_pos hsv_pos hsv0_pos)]
    have h1 : |s.betaSeq t * mPrev| / (sv + sv0) ≤ |s.betaSeq t * mPrev| / sv0 :=
      div_le_div_of_nonneg_left (abs_nonneg _) hsv0_pos (by linarith)
    have h2 := beta_mPrev_div_sv0_le s ht hvPrev hm_sq
    rw [abs_div, abs_of_pos hsv0_pos] at h2
    have h3 : s.betaSeq t /
          Real.sqrt (cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t)) =
        s.betaSeq t * K / Real.sqrt (1 - s.thetaSeq t) := by
      have hpos : 0 ≤ cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma) :=
        (mul_pos (mul_pos cfg.thetaOne_pos cfg.constC1_pos) cfg.one_sub_gamma_pos).le
      rw [Real.sqrt_mul hpos]
      simp only [K]; ring
    exact h1.trans (h2.trans h3.le)
  have hg_term : |(1 - s.betaSeq t) * g / (sv + svh)| ≤
      (1 - s.betaSeq t) / Real.sqrt (1 - s.thetaSeq t) := by
    rw [abs_div, abs_of_pos (add_pos hsv_pos hsvh_pos), abs_mul,
      abs_of_nonneg (s.one_sub_betaSeq_pos ht).le]
    rcases eq_or_ne g 0 with rfl | hgne
    · simp only [abs_zero, mul_zero, zero_div]
      exact div_nonneg (s.one_sub_betaSeq_pos ht).le (Real.sqrt_nonneg _)
    have hlo_pos : 0 < Real.sqrt (1 - s.thetaSeq t) * |g| :=
      mul_pos (Real.sqrt_pos.mpr h1mθ) (abs_pos.mpr hgne)
    have hlo_le : Real.sqrt (1 - s.thetaSeq t) * |g| ≤ sv := sqrt_one_sub_mul_g_le_sv s ht hvPrev
    calc (1 - s.betaSeq t) * |g| / (sv + svh)
        ≤ (1 - s.betaSeq t) * |g| / (Real.sqrt (1 - s.thetaSeq t) * |g|) :=
          div_le_div_of_nonneg_left (mul_nonneg (s.one_sub_betaSeq_pos ht).le (abs_nonneg _))
            hlo_pos (hlo_le.trans (by linarith))
      _ = (1 - s.betaSeq t) / Real.sqrt (1 - s.thetaSeq t) := by field_simp [(abs_pos.mpr hgne).ne']
  have hbr : |s.betaSeq t * mPrev / (sv + sv0) + (1 - s.betaSeq t) * g / (sv + svh)| ≤
      (s.betaSeq t * K + (1 - s.betaSeq t)) / Real.sqrt (1 - s.thetaSeq t) := by
    calc |s.betaSeq t * mPrev / (sv + sv0) + (1 - s.betaSeq t) * g / (sv + svh)|
        ≤ |s.betaSeq t * mPrev / (sv + sv0)| + |(1 - s.betaSeq t) * g / (sv + svh)| :=
          abs_add_le _ _
      _ ≤ s.betaSeq t * K / Real.sqrt (1 - s.thetaSeq t) +
            (1 - s.betaSeq t) / Real.sqrt (1 - s.thetaSeq t) := add_le_add hm_term hg_term
      _ = (s.betaSeq t * K + (1 - s.betaSeq t)) / Real.sqrt (1 - s.thetaSeq t) := by ring
  let a := Real.sqrt η * |z| * |g| / σ
  let b := Real.sqrt η * σ * (Real.sqrt (1 - s.thetaSeq t) * |g| / sv) *
    (s.betaSeq t * K + (1 - s.betaSeq t))
  have hfac : z * coordTermA1 s t g σ mPrev vPrev ≤ a * b := by
    have hA1_eq : coordTermA1 s t g σ mPrev vPrev =
        η * g * ((1 - s.thetaSeq t) * g / sv) *
          (s.betaSeq t * mPrev / (sv + sv0) + (1 - s.betaSeq t) * g / (sv + svh)) := rfl
    have habs_eq : |z * coordTermA1 s t g σ mPrev vPrev| =
        |z| * (η * |g| * ((1 - s.thetaSeq t) * |g| / sv) *
          |s.betaSeq t * mPrev / (sv + sv0) + (1 - s.betaSeq t) * g / (sv + svh)|) := by
      rw [hA1_eq]
      simp only [abs_mul, abs_div, abs_of_nonneg hη_nn, abs_of_pos hsv_pos, abs_of_pos h1mθ]
    have hsq_eq : |z| * (η * |g| * ((1 - s.thetaSeq t) * |g| / sv) *
          ((s.betaSeq t * K + (1 - s.betaSeq t)) / Real.sqrt (1 - s.thetaSeq t))) = a * b := by
      have hs1mθ : Real.sqrt (1 - s.thetaSeq t) ≠ 0 := (Real.sqrt_pos.mpr h1mθ).ne'
      have hdiv_sqrt : (1 - s.thetaSeq t) / Real.sqrt (1 - s.thetaSeq t) =
          Real.sqrt (1 - s.thetaSeq t) := by
        rw [div_eq_iff hs1mθ, Real.mul_self_sqrt h1mθ.le]
      have hη_eq : η = Real.sqrt η * Real.sqrt η := (Real.mul_self_sqrt hη_nn).symm
      simp only [a, b]
      calc |z| * (η * |g| * ((1 - s.thetaSeq t) * |g| / sv) *
              ((s.betaSeq t * K + (1 - s.betaSeq t)) / Real.sqrt (1 - s.thetaSeq t)))
          = |z| * η * |g| ^ 2 / sv * (s.betaSeq t * K + (1 - s.betaSeq t)) *
              ((1 - s.thetaSeq t) / Real.sqrt (1 - s.thetaSeq t)) := by ring
        _ = |z| * (Real.sqrt η * Real.sqrt η) * |g| ^ 2 / sv *
              (s.betaSeq t * K + (1 - s.betaSeq t)) * Real.sqrt (1 - s.thetaSeq t) := by
            rw [hdiv_sqrt, ← hη_eq]
        _ = Real.sqrt η * |z| * |g| / σ *
              (Real.sqrt η * σ * (Real.sqrt (1 - s.thetaSeq t) * |g| / sv) *
                (s.betaSeq t * K + (1 - s.betaSeq t))) := by
            field_simp [hσ_pos.ne', hsv_pos.ne']
    calc z * coordTermA1 s t g σ mPrev vPrev
        ≤ |z * coordTermA1 s t g σ mPrev vPrev| := le_abs_self _
      _ = |z| * (η * |g| * ((1 - s.thetaSeq t) * |g| / sv) *
            |s.betaSeq t * mPrev / (sv + sv0) + (1 - s.betaSeq t) * g / (sv + svh)|) := habs_eq
      _ ≤ |z| * (η * |g| * ((1 - s.thetaSeq t) * |g| / sv) *
            ((s.betaSeq t * K + (1 - s.betaSeq t)) / Real.sqrt (1 - s.thetaSeq t))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hbr (by positivity)) (abs_nonneg _)
      _ = a * b := hsq_eq
  have hy := young_mul_le (a := a) (b := b) (c := (1 - s.betaSeq t) / 5)
    (div_pos (s.one_sub_betaSeq_pos ht) (by norm_num))
  have ha_sq : ((1 - s.betaSeq t) / 5 / 2) * a ^ 2 =
      ((1 - s.betaSeq t) / 10) * (η * z ^ 2 * (g ^ 2 / σ ^ 2)) := by
    simp only [a, div_pow, mul_pow, Real.sq_sqrt hη_nn, sq_abs]
    ring
  have hb_eq : 1 / (2 * ((1 - s.betaSeq t) / 5)) * b ^ 2 =
      (5 / 2) * (η * σ ^ 2) * (1 / sv ^ 2) *
        ((s.betaSeq t * K + (1 - s.betaSeq t)) ^ 2 / (1 - s.betaSeq t)) *
        (1 - s.thetaSeq t) * g ^ 2 := by
    simp only [b, mul_pow, div_pow, Real.sq_sqrt hη_nn, Real.sq_sqrt h1mθ.le, sq_abs]
    field_simp [(s.one_sub_betaSeq_pos ht).ne', hsv_pos.ne', h1mθ.ne']
  have hησ := eta_mul_sigma_sq_le s ht hvPrev hσ_pos.le hσG
  have hsv_inv := one_div_sv_sq_le s ht hvPrev (g := g)
  have haff : (s.betaSeq t * K + (1 - s.betaSeq t)) ^ 2 / (1 - s.betaSeq t) ≤
      (1 - cfg.β) * (cfg.β /
        ((1 - cfg.β) * Real.sqrt (cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma))) + 1) ^ 2 := by
    have h1 := affine_sq_div_one_sub_le (one_le_inv_sqrt_const cfg) (s.betaSeq_nonneg t ht)
      (s.betaSeq_le t ht) cfg.β_lt_one
    refine h1.trans_eq ?_
    have h1mb : 1 - cfg.β ≠ 0 := (sub_pos.mpr cfg.β_lt_one).ne'
    field_simp [h1mb]
  have hprod_le : 1 / (2 * ((1 - s.betaSeq t) / 5)) * b ^ 2 ≤
      ((5 * cfg.α * G * (1 - cfg.β)) / (2 * cfg.ε * Real.sqrt cfg.θ) *
        (cfg.β / ((1 - cfg.β) * Real.sqrt (cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma))) +
          1) ^ 2) * (1 - s.thetaSeq t) * g ^ 2 := by
    rw [hb_eq]
    have h1mb_t : 0 < 1 - s.betaSeq t := s.one_sub_betaSeq_pos ht
    have hθ1 : 0 < cfg.thetaOne := cfg.thetaOne_pos
    have hc1 : 0 < cfg.constC1 := cfg.constC1_pos
    have h1mg : 0 < 1 - cfg.gamma := cfg.one_sub_gamma_pos
    have hG0 : 0 ≤ G := hσ_pos.le.trans hσG
    have hε0 : 0 < cfg.ε := cfg.ε_pos
    have hθ0' : 0 < Real.sqrt cfg.θ := Real.sqrt_pos.mpr cfg.θ_pos
    have hstep1 : (5 / 2 : ℝ) * (η * σ ^ 2) * (1 / sv ^ 2) ≤
        (5 / 2 : ℝ) * (cfg.α * G / Real.sqrt cfg.θ) * (1 / cfg.ε) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hησ (by norm_num)) hsv_inv (by positivity)
        (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg cfg.α_pos.le hG0) hθ0'.le))
    have hstep2 := mul_le_mul hstep1 haff (by positivity)
      (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg cfg.α_pos.le hG0) hθ0'.le))
        (one_div_nonneg.mpr hε0.le))
    have hstep3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hstep2 h1mθ.le) (sq_nonneg g)
    refine hstep3.trans_eq ?_
    ring
  linarith [hfac, hy, ha_sq, hprod_le]

/-- Young bound on `z * coordTermA2` (`sample-acmsmall.tex:773-780`). -/
theorem coordTermA2_mul_le {cfg : AdamSchedule} (s : StepSchedule cfg) {t : ℕ} (ht : 1 ≤ t)
    {g σ vPrev G : ℝ} (hvPrev : 0 ≤ vPrev) (hσ0 : 0 ≤ σ) (hσG : σ ≤ G) (z : ℝ) :
    let vh := s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * σ ^ 2;
    let η := s.alphaSeq t / Real.sqrt (vh + cfg.ε);
    z * coordTermA2 s t g σ vPrev ≤
      ((1 - s.betaSeq t) / 10) * (η * z ^ 2) +
        (5 * cfg.α * G / (2 * cfg.ε * Real.sqrt cfg.θ)) * (1 - s.thetaSeq t) * g ^ 2 := by
  intro vh η
  set v := s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * g ^ 2
  set sv := Real.sqrt (v + cfg.ε)
  set svh := Real.sqrt (vh + cfg.ε)
  have h1mθ : 0 < 1 - s.thetaSeq t := s.one_sub_thetaSeq_pos ht
  have hsv_pos : 0 < sv := sqrt_denom_pos s ht hvPrev
  have hsvh_pos : 0 < svh := sqrt_denom_pos s ht hvPrev
  have hη_nn : 0 ≤ η := div_nonneg (s.alphaSeq_pos t ht).le hsvh_pos.le
  have hσ_term : (1 - s.betaSeq t) * σ / (sv + svh) ≤
      (1 - s.betaSeq t) / Real.sqrt (1 - s.thetaSeq t) := by
    rcases eq_or_lt_of_le hσ0 with rfl | hσpos
    · simp only [mul_zero, zero_div]
      exact div_nonneg (s.one_sub_betaSeq_pos ht).le (Real.sqrt_nonneg _)
    have hlo_pos : 0 < Real.sqrt (1 - s.thetaSeq t) * σ :=
      mul_pos (Real.sqrt_pos.mpr h1mθ) hσpos
    have hlo_le : Real.sqrt (1 - s.thetaSeq t) * σ ≤ svh := by
      have h1 := sqrt_one_sub_mul_g_le_sv s ht hvPrev (g := σ)
      rwa [abs_of_nonneg hσ0] at h1
    calc (1 - s.betaSeq t) * σ / (sv + svh)
        ≤ (1 - s.betaSeq t) * σ / (Real.sqrt (1 - s.thetaSeq t) * σ) :=
          div_le_div_of_nonneg_left (mul_nonneg (s.one_sub_betaSeq_pos ht).le hσ0)
            hlo_pos (hlo_le.trans (by linarith))
      _ = (1 - s.betaSeq t) / Real.sqrt (1 - s.thetaSeq t) := by field_simp [hσpos.ne']
  let a := Real.sqrt η * |z|
  let b := Real.sqrt η * σ * (Real.sqrt (1 - s.thetaSeq t) * |g| / sv) * (1 - s.betaSeq t)
  have hfac : z * coordTermA2 s t g σ vPrev ≤ a * b := by
    have hA2_eq : coordTermA2 s t g σ vPrev =
        -(η * σ * ((1 - s.thetaSeq t) * g / sv) * ((1 - s.betaSeq t) * σ / (sv + svh))) := rfl
    have habs_eq : |z * coordTermA2 s t g σ vPrev| =
        |z| * (η * σ * ((1 - s.thetaSeq t) * |g| / sv) *
          ((1 - s.betaSeq t) * σ / (sv + svh))) := by
      rw [hA2_eq]
      simp only [abs_mul, abs_neg, abs_div, abs_of_nonneg hη_nn, abs_of_nonneg hσ0,
        abs_of_pos hsv_pos, abs_of_pos h1mθ, abs_of_nonneg (s.one_sub_betaSeq_pos ht).le,
        abs_of_pos (add_pos hsv_pos hsvh_pos)]
    have hsq_eq : |z| * (η * σ * ((1 - s.thetaSeq t) * |g| / sv) *
          ((1 - s.betaSeq t) / Real.sqrt (1 - s.thetaSeq t))) = a * b := by
      have hs1mθ : Real.sqrt (1 - s.thetaSeq t) ≠ 0 := (Real.sqrt_pos.mpr h1mθ).ne'
      have hdiv_sqrt : (1 - s.thetaSeq t) / Real.sqrt (1 - s.thetaSeq t) =
          Real.sqrt (1 - s.thetaSeq t) := by
        rw [div_eq_iff hs1mθ, Real.mul_self_sqrt h1mθ.le]
      have hη_eq : η = Real.sqrt η * Real.sqrt η := (Real.mul_self_sqrt hη_nn).symm
      simp only [a, b]
      calc |z| * (η * σ * ((1 - s.thetaSeq t) * |g| / sv) *
              ((1 - s.betaSeq t) / Real.sqrt (1 - s.thetaSeq t)))
          = |z| * η * σ * |g| / sv * (1 - s.betaSeq t) *
              ((1 - s.thetaSeq t) / Real.sqrt (1 - s.thetaSeq t)) := by ring
        _ = |z| * (Real.sqrt η * Real.sqrt η) * σ * |g| / sv * (1 - s.betaSeq t) *
              Real.sqrt (1 - s.thetaSeq t) := by
            rw [hdiv_sqrt, ← hη_eq]
        _ = Real.sqrt η * |z| *
              (Real.sqrt η * σ * (Real.sqrt (1 - s.thetaSeq t) * |g| / sv) *
                (1 - s.betaSeq t)) := by
            field_simp [hsv_pos.ne']
    calc z * coordTermA2 s t g σ vPrev
        ≤ |z * coordTermA2 s t g σ vPrev| := le_abs_self _
      _ = |z| * (η * σ * ((1 - s.thetaSeq t) * |g| / sv) *
            ((1 - s.betaSeq t) * σ / (sv + svh))) := habs_eq
      _ ≤ |z| * (η * σ * ((1 - s.thetaSeq t) * |g| / sv) *
            ((1 - s.betaSeq t) / Real.sqrt (1 - s.thetaSeq t))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hσ_term (by positivity)) (abs_nonneg _)
      _ = a * b := hsq_eq
  have hy := young_mul_le (a := a) (b := b) (c := (1 - s.betaSeq t) / 5)
    (div_pos (s.one_sub_betaSeq_pos ht) (by norm_num))
  have ha_sq : ((1 - s.betaSeq t) / 5 / 2) * a ^ 2 = ((1 - s.betaSeq t) / 10) * (η * z ^ 2) := by
    simp only [a, mul_pow, Real.sq_sqrt hη_nn, sq_abs]; ring
  have hb_eq : 1 / (2 * ((1 - s.betaSeq t) / 5)) * b ^ 2 =
      (5 / 2) * (1 - s.betaSeq t) * (η * σ ^ 2) * (1 / sv ^ 2) * (1 - s.thetaSeq t) * g ^ 2 := by
    simp only [b, mul_pow, div_pow, Real.sq_sqrt hη_nn, Real.sq_sqrt h1mθ.le, sq_abs]
    field_simp [(s.one_sub_betaSeq_pos ht).ne', hsv_pos.ne']
  have hησ := eta_mul_sigma_sq_le s ht hvPrev hσ0 hσG
  have hsv_inv := one_div_sv_sq_le s ht hvPrev (g := g)
  have h1mb_le1 : 1 - s.betaSeq t ≤ 1 := sub_le_self 1 (s.betaSeq_nonneg t ht)
  have hprod_le : 1 / (2 * ((1 - s.betaSeq t) / 5)) * b ^ 2 ≤
      (5 * cfg.α * G / (2 * cfg.ε * Real.sqrt cfg.θ)) * (1 - s.thetaSeq t) * g ^ 2 := by
    rw [hb_eq]
    have hG0 : 0 ≤ G := hσ0.trans hσG
    have hε0 : 0 < cfg.ε := cfg.ε_pos
    have hθ0' : 0 < Real.sqrt cfg.θ := Real.sqrt_pos.mpr cfg.θ_pos
    have hstep1 : (5 / 2 : ℝ) * (1 - s.betaSeq t) * (η * σ ^ 2) ≤
        (5 / 2 : ℝ) * 1 * (cfg.α * G / Real.sqrt cfg.θ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1mb_le1 (by norm_num)) hησ
        (mul_nonneg hη_nn (sq_nonneg _)) (by norm_num)
    have hstep2 := mul_le_mul hstep1 hsv_inv (by positivity)
      (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg cfg.α_pos.le hG0) hθ0'.le))
    have hstep3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hstep2 h1mθ.le) (sq_nonneg g)
    refine hstep3.trans_eq ?_
    ring
  linarith [hfac, hy, ha_sq, hprod_le]

/-- Young bound on `z * coordTermA3` (`sample-acmsmall.tex:788-795`). -/
theorem coordTermA3_mul_le {cfg : AdamSchedule} (s : StepSchedule cfg) {t : ℕ} (ht : 1 ≤ t)
    {g mPrev vPrev : ℝ} (hvPrev : 0 ≤ vPrev) (σ : ℝ)
    (hm_sq : mPrev ^ 2 ≤ vPrev / (cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t)))
    (z : ℝ) :
    let vh := s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * σ ^ 2;
    let η := s.alphaSeq t / Real.sqrt (vh + cfg.ε);
    z * coordTermA3 s t g mPrev vPrev σ ≤
      ((1 - s.betaSeq t) / 10) * (η * z ^ 2) +
        ((5 * cfg.β ^ 2 * cfg.α * Real.sqrt cfg.ε) /
          (2 * Real.sqrt cfg.θ * (1 - cfg.β) * cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma))) *
          (1 - s.thetaSeq t) := by
  intro vh η
  set v := s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * g ^ 2
  set sv := Real.sqrt (v + cfg.ε)
  set svh := Real.sqrt (vh + cfg.ε)
  set sv0 := Real.sqrt (s.thetaSeq t * vPrev + s.thetaSeq t * cfg.ε)
  obtain ⟨h1mθ, h2, hsvh_pos, hsv0_pos, h5⟩ := coord_denom_pos s ht g σ hvPrev
  have hsv_pos : 0 < sv := h2
  have hη_nn : 0 ≤ η := h5
  obtain ⟨hβ0, h1mb_t, hc1, hθ1, h1mg, hα0, hβc0, hε0, hθ0', h1mb0⟩ := adam_sched_pos cfg s ht
  have hden_pos : 0 < cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t) :=
    mul_pos (mul_pos (mul_pos hθ1 hc1) h1mg) h1mθ
  have hm_term : |s.betaSeq t * mPrev / (sv + sv0)| ≤ s.betaSeq t /
      Real.sqrt (cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t)) := by
    rw [abs_div, abs_of_pos (add_pos hsv_pos hsv0_pos)]
    have h1 : |s.betaSeq t * mPrev| / (sv + sv0) ≤ |s.betaSeq t * mPrev| / sv0 :=
      div_le_div_of_nonneg_left (abs_nonneg _) hsv0_pos (by linarith)
    have h2 := beta_mPrev_div_sv0_le s ht hvPrev hm_sq
    rw [abs_div, abs_of_pos hsv0_pos] at h2
    exact h1.trans h2
  let a := Real.sqrt η * |z|
  let b := Real.sqrt η * cfg.ε * ((1 - s.thetaSeq t) / sv) *
    (s.betaSeq t / Real.sqrt (cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t)))
  have hfac : z * coordTermA3 s t g mPrev vPrev σ ≤ a * b := by
    have hA3_eq : coordTermA3 s t g mPrev vPrev σ =
        η * cfg.ε * ((1 - s.thetaSeq t) / sv) * (s.betaSeq t * mPrev / (sv + sv0)) := rfl
    have habs_eq : |z * coordTermA3 s t g mPrev vPrev σ| =
        |z| * (η * cfg.ε * ((1 - s.thetaSeq t) / sv) * |s.betaSeq t * mPrev / (sv + sv0)|) := by
      rw [hA3_eq]
      simp only [abs_mul, abs_div, abs_of_nonneg hη_nn, abs_of_pos hε0, abs_of_pos h1mθ,
        abs_of_pos hsv_pos]
    have hsq_eq : |z| * (η * cfg.ε * ((1 - s.thetaSeq t) / sv) *
          (s.betaSeq t /
            Real.sqrt (cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t)))) =
        a * b := by
      have hη_eq : η = Real.sqrt η * Real.sqrt η := (Real.mul_self_sqrt hη_nn).symm
      simp only [a, b]
      calc |z| * (η * cfg.ε * ((1 - s.thetaSeq t) / sv) *
              (s.betaSeq t /
                Real.sqrt (cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t))))
          = |z| * ((Real.sqrt η * Real.sqrt η) * cfg.ε * ((1 - s.thetaSeq t) / sv) *
              (s.betaSeq t /
                Real.sqrt (cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t)))) :=
            by rw [← hη_eq]
        _ = Real.sqrt η * |z| *
              (Real.sqrt η * cfg.ε * ((1 - s.thetaSeq t) / sv) *
                (s.betaSeq t /
                  Real.sqrt (cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma) *
                    (1 - s.thetaSeq t)))) := by
            field_simp [hsv_pos.ne', (Real.sqrt_pos.mpr hden_pos).ne']
    calc z * coordTermA3 s t g mPrev vPrev σ
        ≤ |z * coordTermA3 s t g mPrev vPrev σ| := le_abs_self _
      _ = |z| * (η * cfg.ε * ((1 - s.thetaSeq t) / sv) *
            |s.betaSeq t * mPrev / (sv + sv0)|) := habs_eq
      _ ≤ |z| * (η * cfg.ε * ((1 - s.thetaSeq t) / sv) *
            (s.betaSeq t /
              Real.sqrt (cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t)))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hm_term (by positivity)) (abs_nonneg _)
      _ = a * b := hsq_eq
  have hy := young_mul_le (a := a) (b := b) (c := (1 - s.betaSeq t) / 5)
    (div_pos h1mb_t (by norm_num))
  have ha_sq : ((1 - s.betaSeq t) / 5 / 2) * a ^ 2 = ((1 - s.betaSeq t) / 10) * (η * z ^ 2) := by
    simp only [a, mul_pow, Real.sq_sqrt hη_nn, sq_abs]; ring
  have hb_eq : 1 / (2 * ((1 - s.betaSeq t) / 5)) * b ^ 2 =
      (5 / 2) * (η * cfg.ε ^ 2) * (1 / sv ^ 2) *
        ((s.betaSeq t) ^ 2 / (1 - s.betaSeq t)) /
        (cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma)) * (1 - s.thetaSeq t) := by
    simp only [b, mul_pow, div_pow, Real.sq_sqrt hη_nn, Real.sq_sqrt hden_pos.le]
    field_simp [h1mb_t.ne', hsv_pos.ne', h1mθ.ne', hθ1.ne', hc1.ne', h1mg.ne']
  have hηε := eta_mul_eps_sq_le s ht hvPrev (σ := σ)
  have hsv_inv := one_div_sv_sq_le s ht hvPrev (g := g)
  have hβ_rat := sq_div_one_sub_le hβ0 (s.betaSeq_le t ht) cfg.β_lt_one
  have hc_pos : 0 < cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma) := mul_pos (mul_pos hθ1 hc1) h1mg
  have hprod_le : 1 / (2 * ((1 - s.betaSeq t) / 5)) * b ^ 2 ≤
      ((5 * cfg.β ^ 2 * cfg.α * Real.sqrt cfg.ε) /
        (2 * Real.sqrt cfg.θ * (1 - cfg.β) * cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma))) *
        (1 - s.thetaSeq t) := by
    rw [hb_eq]
    have hstep1 : (5 / 2 : ℝ) * (η * cfg.ε ^ 2) * (1 / sv ^ 2) ≤
        (5 / 2 : ℝ) * ((cfg.α / Real.sqrt cfg.θ) * (cfg.ε * Real.sqrt cfg.ε)) * (1 / cfg.ε) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hηε (by norm_num)) hsv_inv (by positivity)
        (by positivity)
    have hstep2 := mul_le_mul hstep1 hβ_rat (by positivity) (by positivity)
    have hstep3 := div_le_div_of_nonneg_right hstep2 hc_pos.le
    have hstep4 := mul_le_mul_of_nonneg_right hstep3 h1mθ.le
    refine hstep4.trans_eq ?_
    field_simp [hε0.ne', hθ0'.ne', h1mb0.ne', hθ1.ne', hc1.ne', h1mg.ne']
  linarith [hfac, hy, ha_sq, hprod_le]

private theorem coordTerm_aux45_mul_le {cfg : AdamSchedule} (s : StepSchedule cfg) {t : ℕ}
    (ht : 1 ≤ t) {g σ mPrev vPrev G u : ℝ} (hvPrev : 0 ≤ vPrev) (hσG : σ ^ 2 ≤ G ^ 2)
    (hm_sq : mPrev ^ 2 ≤ vPrev / (cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t)))
    (hu_le : Real.sqrt (1 - s.thetaSeq t) * |u| ≤
      Real.sqrt (s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * g ^ 2 + cfg.ε))
    (z : ℝ) :
    let vh := s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * σ ^ 2;
    let η := s.alphaSeq t / Real.sqrt (vh + cfg.ε);
    let sv := Real.sqrt (s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * g ^ 2 + cfg.ε);
    let svh := Real.sqrt (vh + cfg.ε);
    let sv0 := Real.sqrt (s.thetaSeq t * vPrev + s.thetaSeq t * cfg.ε);
    z * (η * Real.sqrt (σ ^ 2 + cfg.ε) * ((1 - s.thetaSeq t) * u / sv) *
        (s.betaSeq t * mPrev / sv0) *
        (Real.sqrt (1 - s.thetaSeq t) * u / (sv + sv0)) *
        (Real.sqrt (1 - s.thetaSeq t) * Real.sqrt (σ ^ 2 + cfg.ε) / (svh + sv0))) ≤
      ((1 - s.betaSeq t) / 10) * (η * z ^ 2) +
        ((5 * cfg.α * Real.sqrt (G ^ 2 + cfg.ε) * cfg.β ^ 2) /
          (2 * (1 - cfg.β) * Real.sqrt cfg.θ * cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma))) *
          (u ^ 2 / sv ^ 2) * (1 - s.thetaSeq t) := by
  intro vh η sv svh sv0
  obtain ⟨h1mθ, hsv_pos, hsvh_pos, hsv0_pos, hη_nn⟩ :
      0 < 1 - s.thetaSeq t ∧ 0 < sv ∧ 0 < svh ∧ 0 < sv0 ∧ 0 ≤ η :=
    coord_denom_pos s ht g σ hvPrev
  obtain ⟨hβ0, h1mb_t, hc1, hθ1, h1mg, hα0, hβc0, _, hθ0', h1mb0⟩ := adam_sched_pos cfg s ht
  have hden_pos : 0 < cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t) :=
    mul_pos (mul_pos (mul_pos hθ1 hc1) h1mg) h1mθ
  have hu_le1 : |Real.sqrt (1 - s.thetaSeq t) * u / (sv + sv0)| ≤ 1 := by
    rw [abs_div, abs_of_pos (add_pos hsv_pos hsv0_pos), abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_one (add_pos hsv_pos hsv0_pos)).mpr (hu_le.trans (by linarith))
  have hσε_le1 : |Real.sqrt (1 - s.thetaSeq t) * Real.sqrt (σ ^ 2 + cfg.ε) / (svh + sv0)| ≤ 1 := by
    rw [abs_div, abs_of_pos (add_pos hsvh_pos hsv0_pos), abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_one (add_pos hsvh_pos hsv0_pos)).mpr
      ((sqrt_one_sub_mul_se_le_svh s ht hvPrev).trans (by linarith))
  have hm_bd : |s.betaSeq t * mPrev / sv0| ≤ s.betaSeq t /
      Real.sqrt (cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t)) :=
    beta_mPrev_div_sv0_le s ht hvPrev hm_sq
  let a := Real.sqrt η * |z|
  let b := Real.sqrt η * Real.sqrt (σ ^ 2 + cfg.ε) * ((1 - s.thetaSeq t) * |u| / sv) *
    (s.betaSeq t / Real.sqrt (cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t)))
  set term := η * Real.sqrt (σ ^ 2 + cfg.ε) * ((1 - s.thetaSeq t) * u / sv) *
    (s.betaSeq t * mPrev / sv0) * (Real.sqrt (1 - s.thetaSeq t) * u / (sv + sv0)) *
    (Real.sqrt (1 - s.thetaSeq t) * Real.sqrt (σ ^ 2 + cfg.ε) / (svh + sv0))
  have hfac : z * term ≤ a * b := by
    have habs_eq : |z * term| =
        |z| * (η * Real.sqrt (σ ^ 2 + cfg.ε) * ((1 - s.thetaSeq t) * |u| / sv) *
          |s.betaSeq t * mPrev / sv0| * |Real.sqrt (1 - s.thetaSeq t) * u / (sv + sv0)| *
          |Real.sqrt (1 - s.thetaSeq t) * Real.sqrt (σ ^ 2 + cfg.ε) / (svh + sv0)|) := by
      simp only [term, abs_mul, abs_div, abs_of_nonneg hη_nn,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos h1mθ, abs_of_pos hsv_pos]
    have hsq_eq : |z| * (η * Real.sqrt (σ ^ 2 + cfg.ε) * ((1 - s.thetaSeq t) * |u| / sv) *
          (s.betaSeq t /
            Real.sqrt (cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t))) *
          1 * 1) = a * b := by
      have hη_eq : η = Real.sqrt η * Real.sqrt η := (Real.mul_self_sqrt hη_nn).symm
      simp only [a, b]
      calc |z| * (η * Real.sqrt (σ ^ 2 + cfg.ε) * ((1 - s.thetaSeq t) * |u| / sv) *
              (s.betaSeq t /
                Real.sqrt (cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t))) *
              1 * 1)
          = |z| * ((Real.sqrt η * Real.sqrt η) * Real.sqrt (σ ^ 2 + cfg.ε) *
              ((1 - s.thetaSeq t) * |u| / sv) *
              (s.betaSeq t /
                Real.sqrt (cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t))) *
              1 * 1) := by rw [← hη_eq]
        _ = Real.sqrt η * |z| *
              (Real.sqrt η * Real.sqrt (σ ^ 2 + cfg.ε) * ((1 - s.thetaSeq t) * |u| / sv) *
                (s.betaSeq t /
                  Real.sqrt (cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma) *
                    (1 - s.thetaSeq t)))) := by
            field_simp [hsv_pos.ne', (Real.sqrt_pos.mpr hden_pos).ne']
    calc z * term
        ≤ |z * term| := le_abs_self _
      _ = |z| * (η * Real.sqrt (σ ^ 2 + cfg.ε) * ((1 - s.thetaSeq t) * |u| / sv) *
            |s.betaSeq t * mPrev / sv0| * |Real.sqrt (1 - s.thetaSeq t) * u / (sv + sv0)| *
            |Real.sqrt (1 - s.thetaSeq t) * Real.sqrt (σ ^ 2 + cfg.ε) / (svh + sv0)|) := habs_eq
      _ ≤ |z| * (η * Real.sqrt (σ ^ 2 + cfg.ε) * ((1 - s.thetaSeq t) * |u| / sv) *
            (s.betaSeq t /
              Real.sqrt (cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t))) *
            1 * 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hA := mul_le_mul_of_nonneg_left hm_bd
            (show 0 ≤ η * Real.sqrt (σ ^ 2 + cfg.ε) * ((1 - s.thetaSeq t) * |u| / sv) by positivity)
          exact mul_le_mul (mul_le_mul hA hu_le1 (abs_nonneg _) (by positivity))
            hσε_le1 (abs_nonneg _) (by positivity)
      _ = a * b := hsq_eq
  have hy := young_mul_le (a := a) (b := b) (c := (1 - s.betaSeq t) / 5)
    (div_pos h1mb_t (by norm_num))
  have ha_sq : ((1 - s.betaSeq t) / 5 / 2) * a ^ 2 = ((1 - s.betaSeq t) / 10) * (η * z ^ 2) := by
    simp only [a, mul_pow, Real.sq_sqrt hη_nn, sq_abs]; ring
  have hb_eq : 1 / (2 * ((1 - s.betaSeq t) / 5)) * b ^ 2 =
      (5 / 2) * (η * (σ ^ 2 + cfg.ε)) *
        ((s.betaSeq t) ^ 2 / (1 - s.betaSeq t)) /
        (cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma)) * (u ^ 2 / sv ^ 2) *
        (1 - s.thetaSeq t) := by
    simp only [b, mul_pow, div_pow, Real.sq_sqrt hη_nn,
      Real.sq_sqrt (add_pos_of_nonneg_of_pos (sq_nonneg _) cfg.ε_pos).le,
      Real.sq_sqrt hden_pos.le, sq_abs]
    field_simp [h1mb_t.ne', hsv_pos.ne', h1mθ.ne', hθ1.ne', hc1.ne', h1mg.ne']
  have hc_pos : 0 < cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma) := mul_pos (mul_pos hθ1 hc1) h1mg
  have hprod_le : 1 / (2 * ((1 - s.betaSeq t) / 5)) * b ^ 2 ≤
      ((5 * cfg.α * Real.sqrt (G ^ 2 + cfg.ε) * cfg.β ^ 2) /
        (2 * (1 - cfg.β) * Real.sqrt cfg.θ * cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma))) *
        (u ^ 2 / sv ^ 2) * (1 - s.thetaSeq t) := by
    rw [hb_eq]
    have hstep1 := mul_le_mul
      (mul_le_mul_of_nonneg_left (eta_mul_sigma_eps_le s ht hvPrev hσG)
        (by norm_num : (0 : ℝ) ≤ 5 / 2))
      (sq_div_one_sub_le hβ0 (s.betaSeq_le t ht) cfg.β_lt_one) (by positivity) (by positivity)
    have hstep2 := div_le_div_of_nonneg_right hstep1 hc_pos.le
    have hstep3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hstep2 (div_nonneg (sq_nonneg u) (sq_nonneg sv))) h1mθ.le
    refine hstep3.trans_eq ?_
    field_simp [hθ0'.ne', h1mb0.ne', hθ1.ne', hc1.ne', h1mg.ne', hsv_pos.ne']
  linarith [hfac, hy, ha_sq, hprod_le]

/-- Young bound on `z * coordTermA4` (`sample-acmsmall.tex:803-809`). -/
theorem coordTermA4_mul_le {cfg : AdamSchedule} (s : StepSchedule cfg) {t : ℕ} (ht : 1 ≤ t)
    {g σ mPrev vPrev G : ℝ} (hvPrev : 0 ≤ vPrev) (hσG : σ ^ 2 ≤ G ^ 2)
    (hm_sq : mPrev ^ 2 ≤ vPrev / (cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t)))
    (z : ℝ) :
    let vh := s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * σ ^ 2;
    let η := s.alphaSeq t / Real.sqrt (vh + cfg.ε);
    z * coordTermA4 s t g σ mPrev vPrev ≤
      ((1 - s.betaSeq t) / 10) * (η * z ^ 2) +
        ((5 * cfg.α * Real.sqrt (G ^ 2 + cfg.ε) * cfg.β ^ 2) /
          (2 * (1 - cfg.β) * Real.sqrt cfg.θ * cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma) *
            cfg.ε)) * (1 - s.thetaSeq t) * g ^ 2 := by
  intro vh η
  have hmain :=
    coordTerm_aux45_mul_le s ht hvPrev hσG hm_sq (sqrt_one_sub_mul_g_le_sv s ht hvPrev (g := g)) z
  obtain ⟨_, _, _, _, _, hα0, hβc0, hε0, hθ0', h1mb0⟩ := adam_sched_pos cfg s ht
  have hc1 := cfg.constC1_pos; have hθ1 := cfg.thetaOne_pos; have h1mg := cfg.one_sub_gamma_pos
  have h1mθ := (s.one_sub_thetaSeq_pos ht).le
  have hu_bd : g ^ 2 / (Real.sqrt (s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * g ^ 2 + cfg.ε)) ^ 2 ≤
      g ^ 2 * (1 / cfg.ε) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (one_div_sv_sq_le s ht hvPrev) (sq_nonneg g)
  have hrhs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu_bd
      (show 0 ≤ (5 * cfg.α * Real.sqrt (G ^ 2 + cfg.ε) * cfg.β ^ 2) /
        (2 * (1 - cfg.β) * Real.sqrt cfg.θ * cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma))
        by positivity)) h1mθ
  have heq : ((5 * cfg.α * Real.sqrt (G ^ 2 + cfg.ε) * cfg.β ^ 2) /
      (2 * (1 - cfg.β) * Real.sqrt cfg.θ * cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma))) *
      (g ^ 2 * (1 / cfg.ε)) * (1 - s.thetaSeq t) =
      ((5 * cfg.α * Real.sqrt (G ^ 2 + cfg.ε) * cfg.β ^ 2) /
        (2 * (1 - cfg.β) * Real.sqrt cfg.θ * cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma) *
          cfg.ε)) * (1 - s.thetaSeq t) * g ^ 2 := by
    field_simp [hθ0'.ne', h1mb0.ne', hθ1.ne', hc1.ne', h1mg.ne', hε0.ne']
  change z * coordTermA4 s t g σ mPrev vPrev ≤ _ at hmain
  linarith [hmain, hrhs, heq]

/-- Young bound on `z * coordTermA5` (`sample-acmsmall.tex:823-830`). -/
theorem coordTermA5_mul_le {cfg : AdamSchedule} (s : StepSchedule cfg) {t : ℕ} (ht : 1 ≤ t)
    {g σ mPrev vPrev G : ℝ} (hvPrev : 0 ≤ vPrev) (hσG : σ ^ 2 ≤ G ^ 2)
    (hm_sq : mPrev ^ 2 ≤ vPrev / (cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t)))
    (z : ℝ) :
    let vh := s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * σ ^ 2;
    let η := s.alphaSeq t / Real.sqrt (vh + cfg.ε);
    z * coordTermA5 s t g σ mPrev vPrev ≤
      ((1 - s.betaSeq t) / 10) * (η * z ^ 2) +
        ((5 * cfg.α * Real.sqrt (G ^ 2 + cfg.ε) * cfg.β ^ 2) /
          (2 * (1 - cfg.β) * Real.sqrt cfg.θ * cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma))) *
          (1 - s.thetaSeq t) := by
  intro vh η
  have hu_le : Real.sqrt (1 - s.thetaSeq t) * |Real.sqrt cfg.ε| ≤
      Real.sqrt (s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * g ^ 2 + cfg.ε) := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact sqrt_one_sub_mul_eps_le_sv s ht hvPrev (g := g)
  have hmain := coordTerm_aux45_mul_le s ht hvPrev hσG hm_sq hu_le z
  obtain ⟨_, _, _, _, _, hα0, hβc0, hε0, hθ0', h1mb0⟩ := adam_sched_pos cfg s ht
  have hc1 := cfg.constC1_pos; have hθ1 := cfg.thetaOne_pos; have h1mg := cfg.one_sub_gamma_pos
  have h1mθ := (s.one_sub_thetaSeq_pos ht).le
  have hu_bd : (Real.sqrt cfg.ε) ^ 2 /
      (Real.sqrt (s.thetaSeq t * vPrev + (1 - s.thetaSeq t) * g ^ 2 + cfg.ε)) ^ 2 ≤ 1 := by
    rw [Real.sq_sqrt hε0.le]
    exact eps_div_sv_sq_le s ht hvPrev (g := g)
  have hrhs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu_bd
      (show 0 ≤ (5 * cfg.α * Real.sqrt (G ^ 2 + cfg.ε) * cfg.β ^ 2) /
        (2 * (1 - cfg.β) * Real.sqrt cfg.θ * cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma))
        by positivity)) h1mθ
  change z * coordTermA5 s t g σ mPrev vPrev ≤ _ at hmain
  linarith [hmain, hrhs]

end Papers.arxiv_2004_14180
