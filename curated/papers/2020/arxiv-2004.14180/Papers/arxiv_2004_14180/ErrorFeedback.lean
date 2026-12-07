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

public import Papers.arxiv_2004_14180.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.Basic

/-!
# Error-Feedback, Moment-Ratio, and Step-Norm Inequalities

Deterministic and algebraic inequalities for "Quantized Adam with Error Feedback"
(`arXiv:2004.14180v2`, `sample-acmsmall.tex`):

- `Papers.arxiv_2004_14180.norm_errorFeedback_le_sum` and `sum_norm_err_mul_norm_delta_le`:
  error-feedback bound Lemma 4.5 (`sample-acmsmall.tex:634-658`).
- `Papers.arxiv_2004_14180.sq_firstMoment_le_secondMoment_div`: coordinatewise Adam moment-ratio
  bound `m_t^2 ≤ v_t / (C_1 (1 - γ) (1 - θ_t))` (Lemma 4.2, `sample-acmsmall.tex:564-590`).
- `Papers.arxiv_2004_14180.norm_firstMoment_le`, `sum_secondMoment_le`,
  `sum_norm_delta_sq_le` (Lemma 4.4), `sum_norm_delta_le` (Lemma 4.7),
  `sum_norm_delta_const_le`, and `sum_norm_multiDeltaHat_sq_le` (Lemma 4.9).
- `Papers.arxiv_2004_14180.sum_multi_err_cross_le` and `expected_multi_err_cross_le`:
  multi-worker error-feedback cross bound (Lemma 4.10, `sample-acmsmall.tex:1129-1154`),
  proved pointwise via `sum_weighted_geom_mul_le` and Cauchy–Schwarz without requiring
  cross-worker independence.

## Source correspondence

- `sample-acmsmall.tex` (arXiv:2004.14180v2) Section 4.1: Lemma 4.2 (`L564-590`), Lemma 4.4
  (`L620-632`), Lemma 4.5 (`L634-658`); Section 4.2: Lemma 4.7 (`L969-983`); Section 4.3:
  Lemma 4.9 (`L1115-1127`), Lemma 4.10 (`L1129-1154`).

## Formalization notes

- The proof of Lemma 4.5 (`sample-acmsmall.tex:642`) indexes `e_t` shifted by one step
  (`e_t = Δ_t + e_{t-1} - Q_g(Δ_t + e_{t-1})`) relative to Algorithm 1 (`L321`, `e_1 = 0`,
  `e_{t+1} = α_t m_t / √(v_t + ε) + e_t - Q_g(...)`); the stated inequality holds cleanly
  for the Algorithm 1 recursion.
-/

public section

noncomputable section

open MeasureTheory

namespace Papers.arxiv_2004_14180

/-! ### Geometric-Series Cross-Sum & Error-Feedback Bounds (Lemma 4.5, Lemma 4.10) -/

/-- Geometric partial-sum bound `∑ k ∈ Finset.Icc 1 n, r ^ k ≤ r / (1 - r)` for `0 ≤ r < 1`. -/
theorem sum_Icc_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, r ^ k ≤ r / (1 - r) := by
  induction n with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty]
    exact div_nonneg hr0 (sub_pos.mpr hr1).le
  | succ n ih =>
    have hgeom : ∑ k ∈ Finset.range n, r ^ k = (1 - r ^ n) / (1 - r) := by
      have hne : r ≠ 1 := hr1.ne
      rw [geom_sum_eq hne]
      have : r ^ n - 1 = -(1 - r ^ n) := by ring
      have : r - 1 = -(1 - r) := by ring
      field_simp [sub_ne_zero.mpr hne.symm]
      ring
    have hshift : ∑ k ∈ Finset.Icc 1 (n + 1), r ^ k = r * ∑ k ∈ Finset.range (n + 1), r ^ k := by
      have himg : Finset.Icc 1 (n + 1) = (Finset.range (n + 1)).image (· + 1) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨hk1, hkn⟩; exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨m, hm, rfl⟩; omega
      rw [himg, Finset.sum_image (fun a _ b _ h ↦ by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [hshift, geom_sum_eq hr1.ne]
    have h1mr : 0 < 1 - r := sub_pos.mpr hr1
    have hpow : 0 ≤ r ^ (n + 1) := pow_nonneg hr0 _
    rw [show r ^ (n + 1) - 1 = -(1 - r ^ (n + 1)) by ring,
      show r - 1 = -(1 - r) by ring, neg_div_neg_eq]
    rw [mul_div_assoc', div_le_div_iff_of_pos_right h1mr]
    nlinarith

/-- Core scalar cross-term inequality: for any `u : ℕ → ℝ` (`0 ≤ u t`) and `0 ≤ r < 1`,
`∑ t ∈ Icc 1 T, (∑ i ∈ Ico 1 t, r ^ (t - i) * u i) * u t ≤ (r / (1 - r)) * ∑ t ∈ Icc 1 T, u t ^ 2`.
-/
theorem sum_weighted_geom_mul_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (u : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (∑ i ∈ Finset.Ico 1 t, r ^ (t - i) * u i) * u t ≤
      (r / (1 - r)) * ∑ t ∈ Finset.Icc 1 T, u t ^ 2 := by
  have h1 : ∀ t ∈ Finset.Icc 1 T,
      (∑ i ∈ Finset.Ico 1 t, r ^ (t - i) * u i) * u t ≤
        ∑ i ∈ Finset.Ico 1 t, r ^ (t - i) * ((u i ^ 2 + u t ^ 2) / 2) := by
    intro t _
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hrpow : 0 ≤ r ^ (t - i) := pow_nonneg hr0 _
    have ham : u i * u t ≤ (u i ^ 2 + u t ^ 2) / 2 := by nlinarith [sq_nonneg (u i - u t)]
    calc r ^ (t - i) * u i * u t = r ^ (t - i) * (u i * u t) := by ring
      _ ≤ r ^ (t - i) * ((u i ^ 2 + u t ^ 2) / 2) := mul_le_mul_of_nonneg_left ham hrpow
  have hsplit : (∑ t ∈ Finset.Icc 1 T,
      ∑ i ∈ Finset.Ico 1 t, r ^ (t - i) * ((u i ^ 2 + u t ^ 2) / 2)) =
      (∑ t ∈ Finset.Icc 1 T, ∑ i ∈ Finset.Ico 1 t, r ^ (t - i) * (u i ^ 2 / 2)) +
      (∑ t ∈ Finset.Icc 1 T, ∑ i ∈ Finset.Ico 1 t, r ^ (t - i) * (u t ^ 2 / 2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hleft : (∑ t ∈ Finset.Icc 1 T, ∑ i ∈ Finset.Ico 1 t, r ^ (t - i) * (u i ^ 2 / 2)) ≤
      (r / (1 - r)) / 2 * ∑ i ∈ Finset.Icc 1 T, u i ^ 2 := by
    have hsigma : (∑ t ∈ Finset.Icc 1 T, ∑ i ∈ Finset.Ico 1 t, r ^ (t - i) * (u i ^ 2 / 2)) =
        ∑ i ∈ Finset.Icc 1 T, (u i ^ 2 / 2) * ∑ t ∈ Finset.Ioc i T, r ^ (t - i) := by
      let P1 := (Finset.Icc 1 T).sigma (fun t ↦ Finset.Ico 1 t)
      let P2 := (Finset.Icc 1 T).sigma (fun i ↦ Finset.Ioc i T)
      have hsum1 : (∑ t ∈ Finset.Icc 1 T, ∑ i ∈ Finset.Ico 1 t, r ^ (t - i) * (u i ^ 2 / 2)) =
          ∑ p ∈ P1, r ^ (p.1 - p.2) * (u p.2 ^ 2 / 2) := by
        rw [Finset.sum_sigma']
      have hsum2 : (∑ i ∈ Finset.Icc 1 T, (u i ^ 2 / 2) * ∑ t ∈ Finset.Ioc i T, r ^ (t - i)) =
          ∑ p ∈ P2, (u p.1 ^ 2 / 2) * r ^ (p.2 - p.1) := by
        calc ∑ i ∈ Finset.Icc 1 T, (u i ^ 2 / 2) * ∑ t ∈ Finset.Ioc i T, r ^ (t - i)
            = ∑ i ∈ Finset.Icc 1 T, ∑ t ∈ Finset.Ioc i T, (u i ^ 2 / 2) * r ^ (t - i) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
          _ = ∑ p ∈ P2, (u p.1 ^ 2 / 2) * r ^ (p.2 - p.1) := by rw [Finset.sum_sigma']
      rw [hsum1, hsum2]
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro ⟨t, i⟩ hp
        simp only [P1, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico] at hp
        simp only [P2, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc]
        exact ⟨⟨hp.2.1, hp.2.2.le.trans hp.1.2⟩, hp.2.2, hp.1.2⟩
      · intro ⟨t1, i1⟩ _ ⟨t2, i2⟩ _ h
        cases h; rfl
      · intro ⟨i, t⟩ hp
        simp only [P2, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc] at hp
        refine ⟨⟨t, i⟩, ?_, rfl⟩
        simp only [P1, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico]
        exact ⟨⟨hp.1.1.trans hp.2.1.le, hp.2.2⟩, hp.1.1, hp.2.1⟩
      · intro p _; ring
    rw [hsigma, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hinner : ∑ t ∈ Finset.Ioc i T, r ^ (t - i) ≤ r / (1 - r) := by
      have himg : Finset.Ioc i T = (Finset.Icc 1 (T - i)).image (· + i) := by
        ext t
        simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_Icc]
        constructor
        · rintro ⟨ht1, ht2⟩; exact ⟨t - i, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩; omega
      rw [himg, Finset.sum_image (fun a _ b _ h ↦ by omega)]
      calc ∑ k ∈ Finset.Icc 1 (T - i), r ^ (k + i - i)
          = ∑ k ∈ Finset.Icc 1 (T - i), r ^ k := Finset.sum_congr rfl fun k _ ↦ by simp
        _ ≤ r / (1 - r) := sum_Icc_pow_le hr0 hr1 (T - i)
    calc (u i ^ 2 / 2) * ∑ t ∈ Finset.Ioc i T, r ^ (t - i)
        ≤ (u i ^ 2 / 2) * (r / (1 - r)) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = (r / (1 - r)) / 2 * u i ^ 2 := by ring
  have hright : (∑ t ∈ Finset.Icc 1 T, ∑ i ∈ Finset.Ico 1 t, r ^ (t - i) * (u t ^ 2 / 2)) ≤
      (r / (1 - r)) / 2 * ∑ t ∈ Finset.Icc 1 T, u t ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [← Finset.sum_mul]
    have hinner : ∑ i ∈ Finset.Ico 1 t, r ^ (t - i) ≤ r / (1 - r) := by
      have himg : Finset.Ico 1 t = (Finset.Icc 1 (t - 1)).image (fun k ↦ t - k) := by
        ext i
        simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_Icc]
        constructor
        · rintro ⟨hi1, hit⟩; exact ⟨t - i, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩; omega
      rw [himg, Finset.sum_image (fun a ha b hb h ↦ by
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega)]
      calc ∑ k ∈ Finset.Icc 1 (t - 1), r ^ (t - (t - k))
          = ∑ k ∈ Finset.Icc 1 (t - 1), r ^ k := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk' := Finset.mem_Icc.mp hk
            have : t - (t - k) = k := by omega
            rw [this]
        _ ≤ r / (1 - r) := sum_Icc_pow_le hr0 hr1 (t - 1)
    calc (∑ i ∈ Finset.Ico 1 t, r ^ (t - i)) * (u t ^ 2 / 2)
        ≤ (r / (1 - r)) * (u t ^ 2 / 2) := mul_le_mul_of_nonneg_right hinner (by positivity)
      _ = (r / (1 - r)) / 2 * u t ^ 2 := by ring
  calc ∑ t ∈ Finset.Icc 1 T, (∑ i ∈ Finset.Ico 1 t, r ^ (t - i) * u i) * u t
      ≤ ∑ t ∈ Finset.Icc 1 T, ∑ i ∈ Finset.Ico 1 t, r ^ (t - i) * ((u i ^ 2 + u t ^ 2) / 2) :=
        Finset.sum_le_sum h1
    _ ≤ (r / (1 - r)) / 2 * (∑ t ∈ Finset.Icc 1 T, u t ^ 2) +
          (r / (1 - r)) / 2 * (∑ t ∈ Finset.Icc 1 T, u t ^ 2) := by
        rw [hsplit]; exact add_le_add hleft hright
    _ = (r / (1 - r)) * ∑ t ∈ Finset.Icc 1 T, u t ^ 2 := by ring

/-- Inductive bound on the error-feedback residual `e t`: when `e 1 = 0` and
`e (t + 1) = Δ t + e t - Q_g (Δ t + e t)` with `Q_g` `δg`-contractive (`δg ≤ 1`),
`‖e t‖ ≤ ∑ i ∈ Finset.Ico 1 t, (1 - δg) ^ (t - i) * ‖Δ i‖` for all `t ≥ 1`. -/
theorem norm_errorFeedback_le_sum {E : Type*} [SeminormedAddCommGroup E]
    {Q_g : E → E} {δg : ℝ} (hQ : IsContractiveQuantizer Q_g δg) (hδ1 : δg ≤ 1)
    (e Δ : ℕ → E) (he1 : e 1 = 0)
    (hrec : ∀ t ≥ 1, e (t + 1) = Δ t + e t - Q_g (Δ t + e t)) (t : ℕ) (ht : 1 ≤ t) :
    ‖e t‖ ≤ ∑ i ∈ Finset.Ico 1 t, (1 - δg) ^ (t - i) * ‖Δ i‖ := by
  induction t, ht using Nat.le_induction with
  | base => simp [he1]
  | succ t ht ih =>
    have h1mδ : 0 ≤ 1 - δg := sub_nonneg.mpr hδ1
    have hstep : ‖e (t + 1)‖ ≤ (1 - δg) * (‖Δ t‖ + ‖e t‖) := by
      rw [hrec t ht]
      exact (hQ.apply (Δ t + e t)).trans
        (mul_le_mul_of_nonneg_left (norm_add_le (Δ t) (e t)) h1mδ)
    have hsplit : Finset.Ico 1 (t + 1) = insert t (Finset.Ico 1 t) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have ht_nmem : t ∉ Finset.Ico 1 t := by simp
    rw [hsplit, Finset.sum_insert ht_nmem]
    calc ‖e (t + 1)‖
        ≤ (1 - δg) * ‖Δ t‖ + (1 - δg) * ‖e t‖ := by linarith
      _ ≤ (1 - δg) ^ (t + 1 - t) * ‖Δ t‖ +
            (1 - δg) * ∑ i ∈ Finset.Ico 1 t, (1 - δg) ^ (t - i) * ‖Δ i‖ := by
          have hpow1 : (1 - δg) ^ (t + 1 - t) = 1 - δg := by
            have : t + 1 - t = 1 := by omega
            rw [this, pow_one]
          rw [hpow1]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ih h1mδ)
      _ = (1 - δg) ^ (t + 1 - t) * ‖Δ t‖ +
            ∑ i ∈ Finset.Ico 1 t, (1 - δg) ^ (t + 1 - i) * ‖Δ i‖ := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hit : i < t := (Finset.mem_Ico.mp hi).2
          have hpow : t + 1 - i = (t - i) + 1 := by omega
          rw [hpow, pow_succ']
          ring

/-- **Lemma 4.5** (`sample-acmsmall.tex:634-658`):
`∑ t ∈ Icc 1 T, ‖e t‖ * ‖Δ t‖ ≤ ((1 - δg) / δg) * ∑ t ∈ Icc 1 T, ‖Δ t‖ ^ 2`. -/
theorem sum_norm_err_mul_norm_delta_le {E : Type*} [SeminormedAddCommGroup E]
    {Q_g : E → E} {δg : ℝ} (hQ : IsContractiveQuantizer Q_g δg) (hδ1 : δg ≤ 1)
    (e Δ : ℕ → E) (he1 : e 1 = 0)
    (hrec : ∀ t ≥ 1, e (t + 1) = Δ t + e t - Q_g (Δ t + e t)) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, ‖e t‖ * ‖Δ t‖ ≤
      ((1 - δg) / δg) * ∑ t ∈ Finset.Icc 1 T, ‖Δ t‖ ^ 2 := by
  have hr0 : 0 ≤ 1 - δg := sub_nonneg.mpr hδ1
  have hr1 : 1 - δg < 1 := sub_lt_self 1 hQ.pos
  have h1 : ∑ t ∈ Finset.Icc 1 T, ‖e t‖ * ‖Δ t‖ ≤
      ∑ t ∈ Finset.Icc 1 T,
        (∑ i ∈ Finset.Ico 1 t, (1 - δg) ^ (t - i) * ‖Δ i‖) * ‖Δ t‖ := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (norm_errorFeedback_le_sum hQ hδ1 e Δ he1 hrec t (Finset.mem_Icc.mp ht).1)
      (norm_nonneg _)
  have h2 := sum_weighted_geom_mul_le hr0 hr1 (fun t ↦ ‖Δ t‖) T
  have hden : 1 - (1 - δg) = δg := by ring
  rw [hden] at h2
  exact h1.trans h2

/-- Multi-worker pointwise error-feedback cross bound (Lemma 4.10,
`sample-acmsmall.tex:1129-1154`):
`(1 / N^2) ∑_{t=1}^T ∑_i ∑_j ‖e_i t‖ * ‖Δ_j t‖ ≤ ((1 - δg) / (δg * N)) ∑_i ∑_{t=1}^T ‖Δ_i t‖^2`,
proved pointwise via `sum_weighted_geom_mul_le` and Cauchy–Schwarz without independence. -/
theorem sum_multi_err_cross_le {E : Type*} [SeminormedAddCommGroup E]
    {Q_g : E → E} {δg : ℝ} (hQ : IsContractiveQuantizer Q_g δg) (hδ1 : δg ≤ 1)
    {N : ℕ} (hN : 0 < N) (e Δ : Fin N → ℕ → E) (he1 : ∀ i, e i 1 = 0)
    (hrec : ∀ i, ∀ t ≥ 1, e i (t + 1) = Δ i t + e i t - Q_g (Δ i t + e i t)) (T : ℕ) :
    ((N : ℝ) ^ 2)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin N, ∑ j : Fin N, ‖e i t‖ * ‖Δ j t‖ ≤
      ((1 - δg) / (δg * N)) * ∑ i : Fin N, ∑ t ∈ Finset.Icc 1 T, ‖Δ i t‖ ^ 2 := by
  let u : ℕ → ℝ := fun t ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖Δ i t‖
  have hr0 : 0 ≤ 1 - δg := sub_nonneg.mpr hδ1
  have hr1 : 1 - δg < 1 := sub_lt_self 1 hQ.pos
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hbound : ((N : ℝ) ^ 2)⁻¹ *
      ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin N, ∑ j : Fin N, ‖e i t‖ * ‖Δ j t‖ ≤
      ∑ t ∈ Finset.Icc 1 T, (∑ k ∈ Finset.Ico 1 t, (1 - δg) ^ (t - k) * u k) * u t := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hsum_ij : (∑ i : Fin N, ∑ j : Fin N, ‖e i t‖ * ‖Δ j t‖) ≤
        (∑ i : Fin N, ∑ k ∈ Finset.Ico 1 t, (1 - δg) ^ (t - k) * ‖Δ i k‖) *
          (∑ j : Fin N, ‖Δ j t‖) := by
      rw [← Finset.sum_mul_sum]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      exact Finset.sum_le_sum fun i _ ↦
        norm_errorFeedback_le_sum hQ hδ1 (e i) (Δ i) (he1 i) (hrec i) t ht1
    calc ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, ‖e i t‖ * ‖Δ j t‖
        ≤ ((N : ℝ) ^ 2)⁻¹ *
            ((∑ i : Fin N, ∑ k ∈ Finset.Ico 1 t, (1 - δg) ^ (t - k) * ‖Δ i k‖) *
              (∑ j : Fin N, ‖Δ j t‖)) :=
          mul_le_mul_of_nonneg_left hsum_ij (by positivity)
      _ = (∑ k ∈ Finset.Ico 1 t, (1 - δg) ^ (t - k) * u k) * u t := by
          have hswap : ∑ i : Fin N, ∑ k ∈ Finset.Ico 1 t, (1 - δg) ^ (t - k) * ‖Δ i k‖ =
              ∑ k ∈ Finset.Ico 1 t, (1 - δg) ^ (t - k) * ∑ i : Fin N, ‖Δ i k‖ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum]
          rw [hswap]
          simp only [u]
          rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hgeom := sum_weighted_geom_mul_le hr0 hr1 u T
  rw [show 1 - (1 - δg) = δg by ring] at hgeom
  have hcs : ∑ t ∈ Finset.Icc 1 T, u t ^ 2 ≤
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ t ∈ Finset.Icc 1 T, ‖Δ i t‖ ^ 2 := by
    have hpt : ∀ t ∈ Finset.Icc 1 T, u t ^ 2 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖Δ i t‖ ^ 2 := by
      intro t _
      simp only [u, mul_pow, inv_pow]
      have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
        (f := fun i ↦ ‖Δ i t‖)
      rw [Finset.card_univ, Fintype.card_fin] at hsq
      calc ((N : ℝ) ^ 2)⁻¹ * (∑ i : Fin N, ‖Δ i t‖) ^ 2
          ≤ ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * ∑ i : Fin N, ‖Δ i t‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (N : ℝ)⁻¹ * ∑ i : Fin N, ‖Δ i t‖ ^ 2 := by
            field_simp [hNpos.ne']
    calc ∑ t ∈ Finset.Icc 1 T, u t ^ 2
        ≤ ∑ t ∈ Finset.Icc 1 T, (N : ℝ)⁻¹ * ∑ i : Fin N, ‖Δ i t‖ ^ 2 :=
          Finset.sum_le_sum hpt
      _ = (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ t ∈ Finset.Icc 1 T, ‖Δ i t‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
  calc ((N : ℝ) ^ 2)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin N, ∑ j : Fin N, ‖e i t‖ * ‖Δ j t‖
      ≤ ∑ t ∈ Finset.Icc 1 T, (∑ k ∈ Finset.Ico 1 t, (1 - δg) ^ (t - k) * u k) * u t := hbound
    _ ≤ ((1 - δg) / δg) * ∑ t ∈ Finset.Icc 1 T, u t ^ 2 := hgeom
    _ ≤ ((1 - δg) / δg) * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ t ∈ Finset.Icc 1 T, ‖Δ i t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (div_nonneg hr0 hQ.pos.le)
    _ = ((1 - δg) / (δg * N)) * ∑ i : Fin N, ∑ t ∈ Finset.Icc 1 T, ‖Δ i t‖ ^ 2 := by
        ring

/-- Expectation form of the multi-worker error-feedback cross bound (Lemma 4.10,
`sample-acmsmall.tex:1132`). -/
theorem expected_multi_err_cross_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Type*} [SeminormedAddCommGroup E]
    {Q_g : E → E} {δg : ℝ} (hQ : IsContractiveQuantizer Q_g δg) (hδ1 : δg ≤ 1)
    {N : ℕ} (hN : 0 < N) (e Δ : Fin N → ℕ → Ω → E)
    (he1 : ∀ i ω, e i 1 ω = 0)
    (hrec : ∀ i, ∀ t ≥ 1, ∀ ω, e i (t + 1) ω = Δ i t ω + e i t ω - Q_g (Δ i t ω + e i t ω))
    (T : ℕ)
    (hintL : Integrable (fun ω ↦ ((N : ℝ) ^ 2)⁻¹ *
      ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin N, ∑ j : Fin N, ‖e i t ω‖ * ‖Δ j t ω‖) μ)
    (hintR : ∀ i : Fin N, Integrable (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, ‖Δ i t ω‖ ^ 2) μ) :
    ∫ ω, ((N : ℝ) ^ 2)⁻¹ *
        ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin N, ∑ j : Fin N, ‖e i t ω‖ * ‖Δ j t ω‖ ∂μ ≤
      ((1 - δg) / (δg * N)) * ∑ i : Fin N, ∫ ω, ∑ t ∈ Finset.Icc 1 T, ‖Δ i t ω‖ ^ 2 ∂μ := by
  have hsum : Integrable (fun ω ↦ ((1 - δg) / (δg * N)) *
      ∑ i : Fin N, ∑ t ∈ Finset.Icc 1 T, ‖Δ i t ω‖ ^ 2) μ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hintR i).const_mul _
  have hmono : ∫ ω, ((N : ℝ) ^ 2)⁻¹ *
        ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin N, ∑ j : Fin N, ‖e i t ω‖ * ‖Δ j t ω‖ ∂μ ≤
      ∫ ω, ((1 - δg) / (δg * N)) *
        ∑ i : Fin N, ∑ t ∈ Finset.Icc 1 T, ‖Δ i t ω‖ ^ 2 ∂μ := by
    refine integral_mono hintL hsum fun ω ↦ ?_
    exact sum_multi_err_cross_le hQ hδ1 hN (fun i t ↦ e i t ω) (fun i t ↦ Δ i t ω)
      (fun i ↦ he1 i ω) (fun i t ht ↦ hrec i t ht ω) T
  rw [integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ (fun i _ ↦ hintR i)] at hmono
  rw [integral_const_mul]
  exact hmono

/-! ### Adam Moment-Ratio Inequality (Lemma 4.2, `sample-acmsmall.tex:564-590`) -/

/-- Exact unrolling of scalar first moment `m_t = ∑_{i=1}^t (∏_{j=i+1}^t β_j)(1 - β_i) g_i`. -/
private theorem firstMoment_unroll (β_seq g : ℕ → ℝ) (m : ℕ → ℝ) (hm0 : m 0 = 0)
    (hm : ∀ t ≥ 1, m t = β_seq t * m (t - 1) + (1 - β_seq t) * g t) (t : ℕ) :
    m t = ∑ i ∈ Finset.Icc 1 t, (∏ j ∈ Finset.Ioc i t, β_seq j) * (1 - β_seq i) * g i := by
  induction t with
  | zero => simp [hm0]
  | succ t ih =>
    have htsucc : t + 1 ≥ 1 := by omega
    rw [hm (t + 1) htsucc, Nat.add_sub_cancel, ih, Finset.mul_sum]
    have hsplit : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnmem : t + 1 ∉ Finset.Icc 1 t := by simp
    rw [hsplit, Finset.sum_insert hnmem, Finset.Ioc_self, Finset.prod_empty, one_mul]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hit : i ≤ t := (Finset.mem_Icc.mp hi).2
    have hioc : Finset.Ioc i (t + 1) = insert (t + 1) (Finset.Ioc i t) := by
      ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hj_nmem : t + 1 ∉ Finset.Ioc i t := by simp
    rw [hioc, Finset.prod_insert hj_nmem]
    ring

/-- Exact unrolling of scalar second moment `v_t = ∑_{i=1}^t (∏_{j=i+1}^t θ_j)(1 - θ_i) g_i^2`. -/
private theorem secondMoment_unroll (θ_seq g : ℕ → ℝ) (v : ℕ → ℝ) (hv0 : v 0 = 0)
    (hv : ∀ t ≥ 1, v t = θ_seq t * v (t - 1) + (1 - θ_seq t) * g t ^ 2) (t : ℕ) :
    v t = ∑ i ∈ Finset.Icc 1 t, (∏ j ∈ Finset.Ioc i t, θ_seq j) * (1 - θ_seq i) * g i ^ 2 := by
  simpa using firstMoment_unroll θ_seq (fun i ↦ g i ^ 2) v hv0 hv t

/-- Nonnegativity of `v_t` along any schedule with `0 ≤ θ_t ≤ 1`. -/
theorem secondMoment_nonneg {cfg : AdamSchedule} (s : StepSchedule cfg) (g v : ℕ → ℝ)
    (hv0 : v 0 = 0) (hv : ∀ t ≥ 1, v t = s.thetaSeq t * v (t - 1) + (1 - s.thetaSeq t) * g t ^ 2)
    (t : ℕ) : 0 ≤ v t := by
  induction t with
  | zero => simp [hv0]
  | succ t ih =>
    rw [hv (t + 1) (by omega), Nat.add_sub_cancel]
    have hθ : 0 ≤ s.thetaSeq (t + 1) := (s.thetaSeq_pos (by omega)).le
    have h1mθ : 0 ≤ 1 - s.thetaSeq (t + 1) := (s.one_sub_thetaSeq_pos (by omega)).le
    positivity

/-- **Lemma 4.2** (`sample-acmsmall.tex:564-590`):
`m_t^2 ≤ v_t / (C_1 (1 - γ) (1 - θ_t))` for all `t ≥ 1` and any `StepSchedule cfg`. -/
theorem sq_firstMoment_le_secondMoment_div {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g m v : ℕ → ℝ) (hm0 : m 0 = 0) (hv0 : v 0 = 0)
    (hm : ∀ t ≥ 1, m t = s.betaSeq t * m (t - 1) + (1 - s.betaSeq t) * g t)
    (hv : ∀ t ≥ 1, v t = s.thetaSeq t * v (t - 1) + (1 - s.thetaSeq t) * g t ^ 2)
    {t : ℕ} (ht : 1 ≤ t) :
    m t ^ 2 ≤ v t / (cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t)) := by
  rw [firstMoment_unroll s.betaSeq g m hm0 hm t, secondMoment_unroll s.thetaSeq g v hv0 hv t]
  have hwt_pos : ∀ i ∈ Finset.Icc 1 t,
      0 < (∏ j ∈ Finset.Ioc i t, s.thetaSeq j) * (1 - s.thetaSeq i) := by
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    refine mul_pos (Finset.prod_pos fun j hj ↦ ?_) (s.one_sub_thetaSeq_pos hi'.1)
    exact s.thetaSeq_pos (hi'.1.trans (Finset.mem_Ioc.mp hj).1.le)
  let a : ℕ → ℝ := fun i ↦
    (∏ j ∈ Finset.Ioc i t, s.betaSeq j) * (1 - s.betaSeq i) /
      Real.sqrt ((∏ j ∈ Finset.Ioc i t, s.thetaSeq j) * (1 - s.thetaSeq i))
  let b : ℕ → ℝ := fun i ↦
    Real.sqrt ((∏ j ∈ Finset.Ioc i t, s.thetaSeq j) * (1 - s.thetaSeq i)) * g i
  have hab : ∀ i ∈ Finset.Icc 1 t,
      (∏ j ∈ Finset.Ioc i t, s.betaSeq j) * (1 - s.betaSeq i) * g i = a i * b i := by
    intro i hi
    have hsq : Real.sqrt ((∏ j ∈ Finset.Ioc i t, s.thetaSeq j) * (1 - s.thetaSeq i)) ≠ 0 :=
      (Real.sqrt_pos.mpr (hwt_pos i hi)).ne'
    simp only [a, b]
    field_simp [hsq]
  have hcs : (∑ i ∈ Finset.Icc 1 t,
        (∏ j ∈ Finset.Ioc i t, s.betaSeq j) * (1 - s.betaSeq i) * g i) ^ 2 ≤
      (∑ i ∈ Finset.Icc 1 t, a i ^ 2) * (∑ i ∈ Finset.Icc 1 t, b i ^ 2) := by
    rw [Finset.sum_congr rfl hab]
    exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 t) a b
  have hb_eq : ∑ i ∈ Finset.Icc 1 t, b i ^ 2 = ∑ i ∈ Finset.Icc 1 t,
      (∏ j ∈ Finset.Ioc i t, s.thetaSeq j) * (1 - s.thetaSeq i) * g i ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [b, mul_pow]
    rw [Real.sq_sqrt (hwt_pos i hi).le]
  have ha_le : ∑ i ∈ Finset.Icc 1 t, a i ^ 2 ≤
      1 / (cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t)) := by
    have hterm : ∀ i ∈ Finset.Icc 1 t,
        a i ^ 2 ≤ cfg.gamma ^ (t - i) / (cfg.constC1 * (1 - s.thetaSeq t)) := by
      intro i hi
      have hi' := Finset.mem_Icc.mp hi
      have hden_pos : 0 < (∏ j ∈ Finset.Ioc i t, s.thetaSeq j) * (1 - s.thetaSeq i) :=
        hwt_pos i hi
      have hsq_eq : a i ^ 2 =
          ((∏ j ∈ Finset.Ioc i t, s.betaSeq j) ^ 2 * (1 - s.betaSeq i) ^ 2) /
            ((∏ j ∈ Finset.Ioc i t, s.thetaSeq j) * (1 - s.thetaSeq i)) := by
        simp only [a, div_pow, mul_pow]
        rw [Real.sq_sqrt hden_pos.le]
      have hnum : (∏ j ∈ Finset.Ioc i t, s.betaSeq j) ^ 2 * (1 - s.betaSeq i) ^ 2 ≤
          (cfg.β ^ 2) ^ (t - i) := by
        have hβprod : 0 ≤ ∏ j ∈ Finset.Ioc i t, s.betaSeq j :=
          Finset.prod_nonneg fun j hj ↦
            s.betaSeq_nonneg j (hi'.1.trans (Finset.mem_Ioc.mp hj).1.le)
        have hβle : ∏ j ∈ Finset.Ioc i t, s.betaSeq j ≤ cfg.β ^ (t - i) := by
          calc ∏ j ∈ Finset.Ioc i t, s.betaSeq j
              ≤ ∏ _j ∈ Finset.Ioc i t, cfg.β :=
                Finset.prod_le_prod₀
                  (fun j hj ↦ s.betaSeq_nonneg j (hi'.1.trans (Finset.mem_Ioc.mp hj).1.le))
                  (fun j hj ↦ s.betaSeq_le j (hi'.1.trans (Finset.mem_Ioc.mp hj).1.le))
            _ = cfg.β ^ (t - i) := by rw [Finset.prod_const, Nat.card_Ioc]
        have hβsq : (∏ j ∈ Finset.Ioc i t, s.betaSeq j) ^ 2 ≤ (cfg.β ^ 2) ^ (t - i) := by
          calc (∏ j ∈ Finset.Ioc i t, s.betaSeq j) ^ 2
              ≤ (cfg.β ^ (t - i)) ^ 2 := pow_le_pow_left₀ hβprod hβle 2
            _ = (cfg.β ^ 2) ^ (t - i) := by ring
        have h1mβ : (1 - s.betaSeq i) ^ 2 ≤ 1 := by
          have h0 : 0 ≤ 1 - s.betaSeq i := (s.one_sub_betaSeq_pos hi'.1).le
          have h1 : 1 - s.betaSeq i ≤ 1 := sub_le_self 1 (s.betaSeq_nonneg i hi'.1)
          nlinarith
        calc (∏ j ∈ Finset.Ioc i t, s.betaSeq j) ^ 2 * (1 - s.betaSeq i) ^ 2
            ≤ (cfg.β ^ 2) ^ (t - i) * 1 :=
              mul_le_mul hβsq h1mβ (sq_nonneg _) (pow_nonneg (sq_nonneg _) _)
          _ = (cfg.β ^ 2) ^ (t - i) := mul_one _
      have hden_lo : cfg.constC1 * cfg.θ' ^ (t - i) * (1 - s.thetaSeq t) ≤
          (∏ j ∈ Finset.Ioc i t, s.thetaSeq j) * (1 - s.thetaSeq i) := by
        have h1 : cfg.constC1 * cfg.θ' ^ (t - i) ≤ ∏ j ∈ Finset.Ioc i t, s.thetaSeq j :=
          s.constC1_mul_θ'_pow_le_prod i t hi'.1 hi'.2
        have h2 : 1 - s.thetaSeq t ≤ 1 - s.thetaSeq i :=
          sub_le_sub_left (s.thetaSeq_mono i t hi'.1 hi'.2) 1
        exact mul_le_mul h1 h2 (s.one_sub_thetaSeq_pos ht).le
          (Finset.prod_nonneg fun j hj ↦
            (s.thetaSeq_pos (hi'.1.trans (Finset.mem_Ioc.mp hj).1.le)).le)
      have hlo_pos : 0 < cfg.constC1 * cfg.θ' ^ (t - i) * (1 - s.thetaSeq t) :=
        mul_pos (mul_pos cfg.constC1_pos (pow_pos cfg.θ'_pos _)) (s.one_sub_thetaSeq_pos ht)
      rw [hsq_eq]
      calc ((∏ j ∈ Finset.Ioc i t, s.betaSeq j) ^ 2 * (1 - s.betaSeq i) ^ 2) /
              ((∏ j ∈ Finset.Ioc i t, s.thetaSeq j) * (1 - s.thetaSeq i))
          ≤ (cfg.β ^ 2) ^ (t - i) / (cfg.constC1 * cfg.θ' ^ (t - i) * (1 - s.thetaSeq t)) :=
            div_le_div₀ (pow_nonneg (sq_nonneg _) _) hnum hlo_pos hden_lo
        _ = cfg.gamma ^ (t - i) / (cfg.constC1 * (1 - s.thetaSeq t)) := by
            rw [AdamSchedule.gamma_def, div_pow]
            field_simp [cfg.θ'_pos.ne', cfg.constC1_pos.ne', (s.one_sub_thetaSeq_pos ht).ne']
    have hsum_geom : ∑ i ∈ Finset.Icc 1 t, cfg.gamma ^ (t - i) ≤ 1 / (1 - cfg.gamma) := by
      have himg : Finset.Icc 1 t = (Finset.range t).image (fun k ↦ t - k) := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨hi1, hit⟩; exact ⟨t - i, by omega, by omega⟩
        · rintro ⟨k, hk, rfl⟩; omega
      rw [himg, Finset.sum_image (fun a ha b hb h ↦ by
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb; omega)]
      have hpow_eq : ∑ k ∈ Finset.range t, cfg.gamma ^ (t - (t - k)) =
          ∑ k ∈ Finset.range t, cfg.gamma ^ k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' := Finset.mem_range.mp hk
        have : t - (t - k) = k := by omega
        rw [this]
      rw [hpow_eq, geom_sum_eq cfg.gamma_lt_one.ne]
      have h1mg : 0 < 1 - cfg.gamma := cfg.one_sub_gamma_pos
      have hgp : 0 ≤ cfg.gamma ^ t := pow_nonneg cfg.gamma_nonneg _
      rw [show cfg.gamma ^ t - 1 = -(1 - cfg.gamma ^ t) by ring,
        show cfg.gamma - 1 = -(1 - cfg.gamma) by ring, neg_div_neg_eq]
      exact div_le_div_of_nonneg_right (by linarith) h1mg.le
    calc ∑ i ∈ Finset.Icc 1 t, a i ^ 2
        ≤ ∑ i ∈ Finset.Icc 1 t, cfg.gamma ^ (t - i) / (cfg.constC1 * (1 - s.thetaSeq t)) :=
          Finset.sum_le_sum hterm
      _ = (∑ i ∈ Finset.Icc 1 t, cfg.gamma ^ (t - i)) / (cfg.constC1 * (1 - s.thetaSeq t)) := by
          rw [← Finset.sum_div]
      _ ≤ (1 / (1 - cfg.gamma)) / (cfg.constC1 * (1 - s.thetaSeq t)) :=
          div_le_div_of_nonneg_right hsum_geom
            (mul_pos cfg.constC1_pos (s.one_sub_thetaSeq_pos ht)).le
      _ = 1 / (cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t)) := by
          rw [div_div]; ring
  have hv_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 t, b i ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [hb_eq] at hcs hv_nn
  calc (∑ i ∈ Finset.Icc 1 t, (∏ j ∈ Finset.Ioc i t, s.betaSeq j) * (1 - s.betaSeq i) * g i) ^ 2
      ≤ (∑ i ∈ Finset.Icc 1 t, a i ^ 2) * ∑ i ∈ Finset.Icc 1 t,
          (∏ j ∈ Finset.Ioc i t, s.thetaSeq j) * (1 - s.thetaSeq i) * g i ^ 2 :=
        hcs
    _ ≤ (1 / (cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t))) * ∑ i ∈ Finset.Icc 1 t,
          (∏ j ∈ Finset.Ioc i t, s.thetaSeq j) * (1 - s.thetaSeq i) * g i ^ 2 :=
        mul_le_mul_of_nonneg_right ha_le hv_nn
    _ = (∑ i ∈ Finset.Icc 1 t,
          (∏ j ∈ Finset.Ioc i t, s.thetaSeq j) * (1 - s.thetaSeq i) * g i ^ 2) /
            (cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t)) := by ring

/-! ### Norm Bounds on `m_t`, `v_t`, and `Δ_t` (Lemmas 4.4, 4.7, 4.9) -/

/-- Boundedness of the momentum vector `‖m_t‖ ≤ G` when `‖g_t‖ ≤ G` (`sample-acmsmall.tex:628`). -/
theorem norm_firstMoment_le {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g m : ℕ → EuclideanSpace ℝ (Fin d)) {G : ℝ} (hG : 0 ≤ G)
    (hm0 : m 0 = 0)
    (hm : ∀ t ≥ 1, m t = s.betaSeq t • m (t - 1) + (1 - s.betaSeq t) • g t)
    {T : ℕ} (hg : ∀ t ∈ Finset.Icc 1 T, ‖g t‖ ≤ G)
    {t : ℕ} (ht : t ≤ T) : ‖m t‖ ≤ G := by
  induction t with
  | zero => simp only [hm0, norm_zero, hG]
  | succ t ih =>
    have ht1 : 1 ≤ t + 1 := by omega
    rw [hm (t + 1) ht1, Nat.add_sub_cancel]
    have hβ0 : 0 ≤ s.betaSeq (t + 1) := s.betaSeq_nonneg (t + 1) ht1
    have h1mβ0 : 0 ≤ 1 - s.betaSeq (t + 1) := (s.one_sub_betaSeq_pos ht1).le
    have hm_prev : ‖m t‖ ≤ G := ih (by omega)
    have hg_cur : ‖g (t + 1)‖ ≤ G := hg (t + 1) (Finset.mem_Icc.mpr ⟨ht1, ht⟩)
    calc ‖s.betaSeq (t + 1) • m t + (1 - s.betaSeq (t + 1)) • g (t + 1)‖
        ≤ ‖s.betaSeq (t + 1) • m t‖ + ‖(1 - s.betaSeq (t + 1)) • g (t + 1)‖ :=
          norm_add_le _ _
      _ = s.betaSeq (t + 1) * ‖m t‖ + (1 - s.betaSeq (t + 1)) * ‖g (t + 1)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ0, Real.norm_of_nonneg h1mβ0]
      _ ≤ s.betaSeq (t + 1) * G + (1 - s.betaSeq (t + 1)) * G :=
          add_le_add (mul_le_mul_of_nonneg_left hm_prev hβ0)
            (mul_le_mul_of_nonneg_left hg_cur h1mβ0)
      _ = G := by ring

/-- Total coordinate sum bound `∑ k, v_t k ≤ G^2` (`sample-acmsmall.tex:603`). -/
theorem sum_secondMoment_le {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (v : ℕ → Fin d → ℝ) {G : ℝ}
    (hv0 : ∀ k, v 0 k = 0)
    (hv : ∀ t ≥ 1, ∀ k, v t k = s.thetaSeq t * v (t - 1) k + (1 - s.thetaSeq t) * (g t k) ^ 2)
    {T : ℕ} (hg : ∀ t ∈ Finset.Icc 1 T, ‖g t‖ ≤ G)
    {t : ℕ} (ht : t ≤ T) : ∑ k : Fin d, v t k ≤ G ^ 2 := by
  induction t with
  | zero =>
    simp only [hv0, Finset.sum_const_zero]
    exact sq_nonneg G
  | succ t ih =>
    have ht1 : 1 ≤ t + 1 := by omega
    have hθ0 : 0 ≤ s.thetaSeq (t + 1) := (s.thetaSeq_pos ht1).le
    have h1mθ0 : 0 ≤ 1 - s.thetaSeq (t + 1) := (s.one_sub_thetaSeq_pos ht1).le
    have hv_prev : ∑ k : Fin d, v t k ≤ G ^ 2 := ih (by omega)
    have hg_sq : ∑ k : Fin d, (g (t + 1) k) ^ 2 ≤ G ^ 2 := by
      rw [← EuclideanSpace.real_norm_sq_eq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hg (t + 1) (Finset.mem_Icc.mpr ⟨ht1, ht⟩)) 2
    calc ∑ k : Fin d, v (t + 1) k
        = ∑ k : Fin d,
            (s.thetaSeq (t + 1) * v t k + (1 - s.thetaSeq (t + 1)) * (g (t + 1) k) ^ 2) := by
          refine Finset.sum_congr rfl fun k _ ↦ by simpa using hv (t + 1) ht1 k
      _ = s.thetaSeq (t + 1) * (∑ k : Fin d, v t k) +
            (1 - s.thetaSeq (t + 1)) * ∑ k : Fin d, (g (t + 1) k) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ s.thetaSeq (t + 1) * G ^ 2 + (1 - s.thetaSeq (t + 1)) * G ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hv_prev hθ0)
            (mul_le_mul_of_nonneg_left hg_sq h1mθ0)
      _ = G ^ 2 := by ring

/-- Pointwise bound on `‖Δ_t‖^2` where `Δ_t = -α_t m_t / √(v_t + ε)` (`sample-acmsmall.tex:628`). -/
theorem norm_delta_sq_le {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (m Δ : ℕ → EuclideanSpace ℝ (Fin d)) (v : ℕ → Fin d → ℝ)
    {G : ℝ} {T : ℕ}
    (hm_bd : ∀ t ∈ Finset.Icc 1 T, ‖m t‖ ≤ G)
    (hv_nn : ∀ t ∈ Finset.Icc 1 T, ∀ k, 0 ≤ v t k)
    (hΔ : ∀ t ∈ Finset.Icc 1 T, ∀ k,
      |Δ t k| = s.alphaSeq t * |m t k| / Real.sqrt (v t k + cfg.ε))
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    ‖Δ t‖ ^ 2 ≤ G ^ 2 * (s.alphaSeq t) ^ 2 / cfg.ε := by
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have hα0 : 0 ≤ s.alphaSeq t := (s.alphaSeq_pos t ht1).le
  have hε : 0 < cfg.ε := cfg.ε_pos
  rw [EuclideanSpace.real_norm_sq_eq]
  have hterm : ∀ k : Fin d, (Δ t k) ^ 2 ≤ (s.alphaSeq t) ^ 2 / cfg.ε * (m t k) ^ 2 := by
    intro k
    rw [← sq_abs (Δ t k), hΔ t ht k, div_pow, mul_pow, sq_abs]
    have hvε : cfg.ε ≤ v t k + cfg.ε := le_add_of_nonneg_left (hv_nn t ht k)
    rw [Real.sq_sqrt (cfg.ε_pos.le.trans hvε)]
    calc (s.alphaSeq t) ^ 2 * (m t k) ^ 2 / (v t k + cfg.ε)
        ≤ (s.alphaSeq t) ^ 2 * (m t k) ^ 2 / cfg.ε :=
          div_le_div_of_nonneg_left (by positivity) cfg.ε_pos hvε
      _ = (s.alphaSeq t) ^ 2 / cfg.ε * (m t k) ^ 2 := by ring
  calc ∑ k : Fin d, (Δ t k) ^ 2
      ≤ ∑ k : Fin d, (s.alphaSeq t) ^ 2 / cfg.ε * (m t k) ^ 2 := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (s.alphaSeq t) ^ 2 / cfg.ε * ∑ k : Fin d, (m t k) ^ 2 := by rw [← Finset.mul_sum]
    _ = (s.alphaSeq t) ^ 2 / cfg.ε * ‖m t‖ ^ 2 := by rw [← EuclideanSpace.real_norm_sq_eq]
    _ ≤ (s.alphaSeq t) ^ 2 / cfg.ε * G ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hm_bd t ht) 2) (by positivity)
    _ = G ^ 2 * (s.alphaSeq t) ^ 2 / cfg.ε := by ring

/-- Pointwise bound on `‖Δ_t‖` (`sample-acmsmall.tex:980`). -/
theorem norm_delta_le {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (m Δ : ℕ → EuclideanSpace ℝ (Fin d)) (v : ℕ → Fin d → ℝ)
    {G : ℝ} (hG : 0 ≤ G) {T : ℕ}
    (hm_bd : ∀ t ∈ Finset.Icc 1 T, ‖m t‖ ≤ G)
    (hv_nn : ∀ t ∈ Finset.Icc 1 T, ∀ k, 0 ≤ v t k)
    (hΔ : ∀ t ∈ Finset.Icc 1 T, ∀ k,
      |Δ t k| = s.alphaSeq t * |m t k| / Real.sqrt (v t k + cfg.ε))
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    ‖Δ t‖ ≤ G * s.alphaSeq t / Real.sqrt cfg.ε := by
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have hsq := Real.sqrt_le_sqrt (norm_delta_sq_le s m Δ v hm_bd hv_nn hΔ ht)
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hG,
    Real.sqrt_sq (s.alphaSeq_pos t ht1).le] at hsq
  exact hsq

/-- **Lemma 4.4** (`sample-acmsmall.tex:620-632`): for `α_t = α / √t`,
`∑_{t=1}^T ‖Δ_t‖^2 ≤ (G^2 / ε) * ∑_{t=1}^T (α^2 / t)`. -/
theorem sum_norm_delta_sq_le {d : ℕ} {cfg : AdamSchedule}
    (m Δ : ℕ → EuclideanSpace ℝ (Fin d)) (v : ℕ → Fin d → ℝ)
    {G : ℝ} (T : ℕ)
    (hm_bd : ∀ t ∈ Finset.Icc 1 T, ‖m t‖ ≤ G)
    (hv_nn : ∀ t ∈ Finset.Icc 1 T, ∀ k, 0 ≤ v t k)
    (hΔ : ∀ t ∈ Finset.Icc 1 T, ∀ k,
      |Δ t k| = cfg.alphaAt t * |m t k| / Real.sqrt (v t k + cfg.ε)) :
    ∑ t ∈ Finset.Icc 1 T, ‖Δ t‖ ^ 2 ≤
      (G ^ 2 / cfg.ε) * ∑ t ∈ Finset.Icc 1 T, cfg.α ^ 2 / (t : ℝ) := by
  let s := cfg.decaySchedule (fun _ ↦ 0) (fun _ _ ↦ le_rfl) (fun _ _ ↦ cfg.β_nonneg)
  calc ∑ t ∈ Finset.Icc 1 T, ‖Δ t‖ ^ 2
      ≤ ∑ t ∈ Finset.Icc 1 T, G ^ 2 * (cfg.alphaAt t) ^ 2 / cfg.ε := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        exact norm_delta_sq_le s m Δ v hm_bd hv_nn hΔ ht
    _ = (G ^ 2 / cfg.ε) * ∑ t ∈ Finset.Icc 1 T, cfg.α ^ 2 / (t : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
        rw [AdamSchedule.alphaAt_def, div_pow, Real.sq_sqrt ht0]
        ring

/-- Elementary telescoping bound `∑_{t=1}^T 1 / √t ≤ 2 √T` (`sample-acmsmall.tex:980`). -/
theorem sum_Icc_inv_sqrt_le (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / Real.sqrt t ≤ 2 * Real.sqrt T := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hsplit : Finset.Icc 1 (T + 1) = insert (T + 1) (Finset.Icc 1 T) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnmem : T + 1 ∉ Finset.Icc 1 T := by simp
    rw [hsplit, Finset.sum_insert hnmem]
    have hT1_pos : (0 : ℝ) < Real.sqrt (T + 1 : ℕ) :=
      Real.sqrt_pos.mpr (by positivity)
    have hT_le : Real.sqrt (T : ℕ) ≤ Real.sqrt (T + 1 : ℕ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ T)
    have hstep : (1 : ℝ) / Real.sqrt (T + 1 : ℕ) ≤
        2 * (Real.sqrt (T + 1 : ℕ) - Real.sqrt (T : ℕ)) := by
      have hsq : Real.sqrt (T + 1 : ℕ) ^ 2 - Real.sqrt (T : ℕ) ^ 2 = 1 := by
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        push_cast; ring
      have hsum_le : Real.sqrt (T + 1 : ℕ) + Real.sqrt (T : ℕ) ≤ 2 * Real.sqrt (T + 1 : ℕ) := by
        linarith
      rw [div_le_iff₀ hT1_pos]
      nlinarith [hsq, hsum_le, hT1_pos]
    push_cast at hstep ⊢
    linarith

/-- **Lemma 4.7** (`sample-acmsmall.tex:969-983`): for `α_t = α / √t`,
`∑_{t=1}^T ‖Δ_t‖ ≤ 2 G α √T / √ε`. -/
theorem sum_norm_delta_le {d : ℕ} {cfg : AdamSchedule}
    (m Δ : ℕ → EuclideanSpace ℝ (Fin d)) (v : ℕ → Fin d → ℝ)
    {G : ℝ} (hG : 0 ≤ G) (T : ℕ)
    (hm_bd : ∀ t ∈ Finset.Icc 1 T, ‖m t‖ ≤ G)
    (hv_nn : ∀ t ∈ Finset.Icc 1 T, ∀ k, 0 ≤ v t k)
    (hΔ : ∀ t ∈ Finset.Icc 1 T, ∀ k,
      |Δ t k| = cfg.alphaAt t * |m t k| / Real.sqrt (v t k + cfg.ε)) :
    ∑ t ∈ Finset.Icc 1 T, ‖Δ t‖ ≤ 2 * G * cfg.α * Real.sqrt T / Real.sqrt cfg.ε := by
  let s := cfg.decaySchedule (fun _ ↦ 0) (fun _ _ ↦ le_rfl) (fun _ _ ↦ cfg.β_nonneg)
  calc ∑ t ∈ Finset.Icc 1 T, ‖Δ t‖
      ≤ ∑ t ∈ Finset.Icc 1 T, G * cfg.alphaAt t / Real.sqrt cfg.ε := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        exact norm_delta_le s m Δ v hG hm_bd hv_nn hΔ ht
    _ = (G * cfg.α / Real.sqrt cfg.ε) * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / Real.sqrt t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [AdamSchedule.alphaAt_def]
        ring
    _ ≤ (G * cfg.α / Real.sqrt cfg.ε) * (2 * Real.sqrt T) := by
        have hα : 0 < cfg.α := cfg.α_pos
        have hε : 0 < cfg.ε := cfg.ε_pos
        exact mul_le_mul_of_nonneg_left (sum_Icc_inv_sqrt_le T) (by positivity)
    _ = 2 * G * cfg.α * Real.sqrt T / Real.sqrt cfg.ε := by ring

/-- Constant-stepsize version of Lemma 4.7 (`sample-acmsmall.tex:1081`): for
`α_t = α / √T`, `∑_{t=1}^T ‖Δ_t‖ ≤ G α √T / √ε`. -/
theorem sum_norm_delta_const_le {d : ℕ} {cfg : AdamSchedule} (T : ℕ) (hT1 : 1 ≤ T)
    (m Δ : ℕ → EuclideanSpace ℝ (Fin d)) (v : ℕ → Fin d → ℝ)
    {G : ℝ} (hG : 0 ≤ G)
    (hm_bd : ∀ t ∈ Finset.Icc 1 T, ‖m t‖ ≤ G)
    (hv_nn : ∀ t ∈ Finset.Icc 1 T, ∀ k, 0 ≤ v t k)
    (hΔ : ∀ t ∈ Finset.Icc 1 T, ∀ k,
      |Δ t k| = (cfg.α / Real.sqrt T) * |m t k| / Real.sqrt (v t k + cfg.ε)) :
    ∑ t ∈ Finset.Icc 1 T, ‖Δ t‖ ≤ G * cfg.α * Real.sqrt T / Real.sqrt cfg.ε := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
  have hsqT : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hTpos).ne'
  have hterm : ∀ t ∈ Finset.Icc 1 T, ‖Δ t‖ ≤ G * (cfg.α / Real.sqrt T) / Real.sqrt cfg.ε := by
    intro t ht
    have hαt : 0 ≤ cfg.α / Real.sqrt T := div_nonneg cfg.α_pos.le (Real.sqrt_nonneg _)
    have hε_pos : 0 < cfg.ε := cfg.ε_pos
    have hsq_le : ‖Δ t‖ ^ 2 ≤ G ^ 2 * (cfg.α / Real.sqrt T) ^ 2 / cfg.ε := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hk : ∀ k : Fin d, (Δ t k) ^ 2 ≤ (cfg.α / Real.sqrt T) ^ 2 / cfg.ε * (m t k) ^ 2 := by
        intro k
        rw [← sq_abs (Δ t k), hΔ t ht k, div_pow, mul_pow, sq_abs]
        have hvε : cfg.ε ≤ v t k + cfg.ε := le_add_of_nonneg_left (hv_nn t ht k)
        rw [Real.sq_sqrt (cfg.ε_pos.le.trans hvε)]
        exact (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)) cfg.ε_pos hvε
          ).trans_eq (by ring)
      calc ∑ k : Fin d, (Δ t k) ^ 2
          ≤ ∑ k : Fin d, (cfg.α / Real.sqrt T) ^ 2 / cfg.ε * (m t k) ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ hk k
        _ = (cfg.α / Real.sqrt T) ^ 2 / cfg.ε * ‖m t‖ ^ 2 := by
            rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
        _ ≤ (cfg.α / Real.sqrt T) ^ 2 / cfg.ε * G ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hm_bd t ht) 2)
              (div_nonneg (sq_nonneg _) hε_pos.le)
        _ = G ^ 2 * (cfg.α / Real.sqrt T) ^ 2 / cfg.ε := by ring
    have hroot := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hG, Real.sqrt_sq hαt] at hroot
  calc ∑ t ∈ Finset.Icc 1 T, ‖Δ t‖
      ≤ ∑ _t ∈ Finset.Icc 1 T, G * (cfg.α / Real.sqrt T) / Real.sqrt cfg.ε :=
        Finset.sum_le_sum hterm
    _ = (T : ℝ) * (G * (cfg.α / Real.sqrt T) / Real.sqrt cfg.ε) := by
        simp [Finset.sum_const, Nat.card_Icc]
    _ = G * cfg.α * Real.sqrt T / Real.sqrt cfg.ε := by
        have hmul : (T : ℝ) / Real.sqrt T = Real.sqrt T := by
          rw [div_eq_iff hsqT, Real.mul_self_sqrt hTpos.le]
        calc (T : ℝ) * (G * (cfg.α / Real.sqrt T) / Real.sqrt cfg.ε)
            = G * cfg.α * ((T : ℝ) / Real.sqrt T) / Real.sqrt cfg.ε := by ring
          _ = G * cfg.α * Real.sqrt T / Real.sqrt cfg.ε := by rw [hmul]

/-- **Lemma 4.9** (`sample-acmsmall.tex:1115-1127`):
`∑_{t=1}^T ‖(1/N) ∑_i Δ_i t‖^2 ≤ (G^2 / ε) * ∑_{t=1}^T (α^2 / t)`. -/
theorem sum_norm_multiDeltaHat_sq_le {d N : ℕ} (hN : 0 < N) {cfg : AdamSchedule}
    (m Δ : Fin N → ℕ → EuclideanSpace ℝ (Fin d)) (v : Fin N → ℕ → Fin d → ℝ)
    {G : ℝ} (T : ℕ)
    (hm_bd : ∀ i, ∀ t ∈ Finset.Icc 1 T, ‖m i t‖ ≤ G)
    (hv_nn : ∀ i, ∀ t ∈ Finset.Icc 1 T, ∀ k, 0 ≤ v i t k)
    (hΔ : ∀ i, ∀ t ∈ Finset.Icc 1 T, ∀ k,
      |Δ i t k| = cfg.alphaAt t * |m i t k| / Real.sqrt (v i t k + cfg.ε)) :
    ∑ t ∈ Finset.Icc 1 T, ‖((N : ℝ)⁻¹) • ∑ i : Fin N, Δ i t‖ ^ 2 ≤
      (G ^ 2 / cfg.ε) * ∑ t ∈ Finset.Icc 1 T, cfg.α ^ 2 / (t : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcs : ∀ t ∈ Finset.Icc 1 T,
      ‖((N : ℝ)⁻¹) • ∑ i : Fin N, Δ i t‖ ^ 2 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖Δ i t‖ ^ 2 := by
    intro t _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le), mul_pow, inv_pow]
    have htri : ‖∑ i : Fin N, Δ i t‖ ≤ ∑ i : Fin N, ‖Δ i t‖ := norm_sum_le _ _
    have hsq1 : ‖∑ i : Fin N, Δ i t‖ ^ 2 ≤ (∑ i : Fin N, ‖Δ i t‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
      (f := fun i ↦ ‖Δ i t‖)
    rw [Finset.card_univ, Fintype.card_fin] at hsq2
    calc ((N : ℝ) ^ 2)⁻¹ * ‖∑ i : Fin N, Δ i t‖ ^ 2
        ≤ ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * ∑ i : Fin N, ‖Δ i t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hsq1.trans hsq2) (by positivity)
      _ = (N : ℝ)⁻¹ * ∑ i : Fin N, ‖Δ i t‖ ^ 2 := by field_simp [hNpos.ne']
  calc ∑ t ∈ Finset.Icc 1 T, ‖((N : ℝ)⁻¹) • ∑ i : Fin N, Δ i t‖ ^ 2
      ≤ ∑ t ∈ Finset.Icc 1 T, (N : ℝ)⁻¹ * ∑ i : Fin N, ‖Δ i t‖ ^ 2 :=
        Finset.sum_le_sum hcs
    _ = (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ t ∈ Finset.Icc 1 T, ‖Δ i t‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (G ^ 2 / cfg.ε) * ∑ t ∈ Finset.Icc 1 T, cfg.α ^ 2 / (t : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le)
        exact Finset.sum_le_sum fun i _ ↦
          sum_norm_delta_sq_le (m i) (Δ i) (v i) T (hm_bd i) (hv_nn i) (hΔ i)
    _ = (G ^ 2 / cfg.ε) * ∑ t ∈ Finset.Icc 1 T, cfg.α ^ 2 / (t : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hNpos.ne']

end Papers.arxiv_2004_14180
