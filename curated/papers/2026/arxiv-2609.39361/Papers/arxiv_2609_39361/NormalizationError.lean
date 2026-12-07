module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Budzinskiy, Marian Gloser,
   Tolunay Yilmaz, Ying Hong Tham, Yuanyi Lin, Wenyi Fang, Fan Wu, Philipp Petersen,
   "LampAttention: Look-Ahead Mixed-Precision FlashAttention for Dedicated Accelerators",
   arXiv:2609.39361 (v1), https://arxiv.org/abs/2609.39361. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import Papers.arxiv_2609_39361.OnlineSoftmax

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Floating-Point $\ell_1$-Normalization Error Bounds and Online Denominator Analysis

This module formalizes Subsection 2.1 of Budzinskiy et al., *LampAttention: Look-Ahead
Mixed-Precision FlashAttention for Dedicated Accelerators* (`arXiv:2609.39361v1`), in Lean with
standard axioms:

1. **Higham $\gamma_k(u)$ comparison bounds (`one_add_pow_sub_one_le_gammaFactor`,
   `one_sub_one_sub_pow_le_gammaFactor`)**: exponential-to-rational bounds $(1 + u)^k - 1 \le
   \gamma_k(u)$ and $1 - (1 - u)^k \le \gamma_k(u)$ for $0 \le u$ and $k u < 1$.
2. **Floating-point $\ell_1$-normalization and online-denominator bounds
   (`abs_flL1Normalize_sub_le`, `abs_flL1Normalize_sub_le_add`, `abs_flOnlineNormalize_sub_le`,
   `fp_norm_triangle_le`, `fp_l1Norm_error_bound_repaired`, `fp_onlineNorm_error_bound`)**:
   componentwise relative rounding bounds for left-to-right summation in $\mathbb{R}^{n+m}$
   incurring $\gamma_{n+m}(u_\eta)$ and for the online denominator $\hat{\alpha} + \sum_{j=1}^m
   \hat{e}_j$ incurring $\gamma_{m+1}(u_\eta)$.
3. **IEEE-754 precision $p = 4$ counterexample (`erratum_first_term_bound_counterexample`)**:
   explicit disproof showing that evaluating $\eta(\mathsf{fl}(\mathbf{z}))$ via general
   left-to-right $(n+m)$-term floating-point summation in precision $p = 4$ ($u_\eta = 2^{-4}$)
   at $n = 6, m = 1$ violates Equation `\eqref{eq:first_term_bound}` when $\gamma_{n+m}(u_\eta)$
   is replaced by $\gamma_{m+1}(u_\eta)$ (`3 / 19 > 16 / 133`).

## Main declarations

- `Papers.«arxiv-2609.39361».one_add_pow_sub_one_le_gammaFactor`,
  `Papers.«arxiv-2609.39361».one_sub_one_sub_pow_le_gammaFactor`.
- `Papers.«arxiv-2609.39361».abs_flL1Normalize_sub_le`,
  `Papers.«arxiv-2609.39361».abs_flL1Normalize_sub_le_add`,
  `Papers.«arxiv-2609.39361».abs_flOnlineNormalize_sub_le`.
- `Papers.«arxiv-2609.39361».fp_norm_triangle_le`,
  `Papers.«arxiv-2609.39361».fp_l1Norm_error_bound_repaired`,
  `Papers.«arxiv-2609.39361».fp_onlineNorm_error_bound`,
  `Papers.«arxiv-2609.39361».erratum_first_term_bound_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2609.39361v1`), Subsection 2.1, Equation
  `\eqref{eq:first_term_bound}`.

## Formalization notes

- **General $\ell_1$-normalization Higham factor (Subsection 2.1, Equation
  `\eqref{eq:first_term_bound}`)**: General left-to-right floating-point $\ell_1$-normalization on
  $\mathbb{R}^{n+m}$ incurs Higham factor $\gamma_{n+m}(u_\eta)$ (`fp_l1Norm_error_bound_repaired`),
  whereas $\gamma_{m+1}(u_\eta)$ (`fp_onlineNorm_error_bound`) requires accumulating the
  denominator online as $\hat{\alpha} + \sum_{j=1}^m \hat{e}_j$. For general $n+m$-term
  summation, the $\gamma_{m+1}(u_\eta)$ bound fails in IEEE-754 precision $p = 4$
  ($u_\eta = 2^{-4}$) at $n = 6, m = 1$ (`erratum_first_term_bound_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2609_39361

/-! ### Higham $\gamma_k(u)$ Exponential-to-Rational Bounds -/

section GammaBounds

private lemma one_add_pow_le_inv_one_sub {k : ℕ} {u : ℝ} (hu : 0 ≤ u) (hku : (k : ℝ) * u < 1) :
    (1 + u) ^ k ≤ 1 / (1 - (k : ℝ) * u) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm_le : (m : ℝ) * u ≤ ((m + 1 : ℕ) : ℝ) * u :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ m)) hu
    have hmu : (m : ℝ) * u < 1 := lt_of_le_of_lt hm_le hku
    have hm_pos : 0 < 1 - (m : ℝ) * u := sub_pos.mpr hmu
    have hs_pos : 0 < 1 - ((m + 1 : ℕ) : ℝ) * u := sub_pos.mpr hku
    have hstep : (1 + u) / (1 - (m : ℝ) * u) ≤ 1 / (1 - ((m + 1 : ℕ) : ℝ) * u) := by
      rw [div_le_div_iff₀ hm_pos hs_pos]
      have hsq : 0 ≤ ((m + 1 : ℕ) : ℝ) * u ^ 2 := by positivity
      push_cast
      nlinarith
    rw [pow_succ]
    calc
      (1 + u) ^ m * (1 + u)
        ≤ (1 / (1 - (m : ℝ) * u)) * (1 + u) :=
          mul_le_mul_of_nonneg_right (ih hmu) (by linarith)
      _ = (1 + u) / (1 - (m : ℝ) * u) := by ring
      _ ≤ 1 / (1 - ((m + 1 : ℕ) : ℝ) * u) := hstep

/-- Exponential-to-rational bound `(1 + u)^k - 1 ≤ gammaFactor k u` for `0 ≤ u` and
`(k : ℝ) * u < 1`. -/
theorem one_add_pow_sub_one_le_gammaFactor {k : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hku : (k : ℝ) * u < 1) : (1 + u) ^ k - 1 ≤ gammaFactor k u := by
  have hpos : 0 < 1 - (k : ℝ) * u := sub_pos.mpr hku
  have hle := one_add_pow_le_inv_one_sub hu hku
  have heq : 1 / (1 - (k : ℝ) * u) - 1 = gammaFactor k u := by
    rw [gammaFactor_def]
    field_simp
    ring
  linarith

private lemma one_sub_mul_le_one_sub_pow {k : ℕ} {u : ℝ} (hu : 0 ≤ u) (hku : (k : ℝ) * u < 1) :
    1 - (k : ℝ) * u ≤ (1 - u) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm_le : (m : ℝ) * u ≤ ((m + 1 : ℕ) : ℝ) * u :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ m)) hu
    have hmu : (m : ℝ) * u < 1 := lt_of_le_of_lt hm_le hku
    have hu1 : u < 1 := by
      have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1.le
    rw [pow_succ]
    have hmul : (1 - (m : ℝ) * u) * (1 - u) ≤ (1 - u) ^ m * (1 - u) :=
      mul_le_mul_of_nonneg_right (ih hmu) h1u
    have hsq : 0 ≤ (m : ℝ) * u ^ 2 := by positivity
    push_cast
    nlinarith

/-- Lower-perturbation bound `1 - (1 - u)^k ≤ gammaFactor k u` for `0 ≤ u` and
`(k : ℝ) * u < 1`. -/
theorem one_sub_one_sub_pow_le_gammaFactor {k : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hku : (k : ℝ) * u < 1) : 1 - (1 - u) ^ k ≤ gammaFactor k u := by
  have hbern := one_sub_mul_le_one_sub_pow hu hku
  have hku_nonneg : 0 ≤ (k : ℝ) * u := mul_nonneg (Nat.cast_nonneg k) hu
  have hdenom_pos : 0 < 1 - (k : ℝ) * u := sub_pos.mpr hku
  have hdenom_le : 1 - (k : ℝ) * u ≤ 1 := sub_le_self 1 hku_nonneg
  have hku_le : (k : ℝ) * u ≤ gammaFactor k u := by
    rw [gammaFactor_def, le_div_iff₀ hdenom_pos]
    exact mul_le_of_le_one_right hku_nonneg hdenom_le
  linarith

end GammaBounds

/-! ### Floating-Point $\ell_1$-Normalization and Online Denominator Bounds -/

section FloatingPointNormalization

private lemma flSum_bounds_of_nonneg {N : ℕ} (hN : 0 < N) {w : Fin N → ℝ}
    (hw : ∀ i, 0 ≤ w i) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    {η : Fin N → ℝ} (hη : ∀ i, |η i| ≤ u) :
    (1 - u) ^ (N - 1) * ∑ i : Fin N, w i ≤ FloatingPoint.flSum w η ∧
      FloatingPoint.flSum w η ≤ (1 + u) ^ (N - 1) * ∑ i : Fin N, w i := by
  induction N with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      rw [FloatingPoint.flSum_succ_succ, Fin.sum_univ_castSucc]
      have hk1 : 0 < k + 1 := Nat.succ_pos k
      have hw_init : ∀ i : Fin (k + 1), 0 ≤ Fin.init w i := fun i ↦ hw i.castSucc
      have hη_init : ∀ i : Fin (k + 1), |Fin.init η i| ≤ u := fun i ↦ hη i.castSucc
      obtain ⟨ih_low, ih_high⟩ := ih hk1 hw_init hη_init
      have hsub_k : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      rw [hsub_k] at ih_low ih_high
      set S : ℝ := ∑ i : Fin (k + 1), w i.castSucc
      set Shat : ℝ := FloatingPoint.flSum (Fin.init w) (Fin.init η)
      set a : ℝ := w (Fin.last (k + 1))
      set e : ℝ := η (Fin.last (k + 1))
      have hS_eq : ∑ i : Fin (k + 1), Fin.init w i = S := rfl
      rw [hS_eq] at ih_low ih_high
      have ha : 0 ≤ a := hw (Fin.last (k + 1))
      have he : |e| ≤ u := hη (Fin.last (k + 1))
      obtain ⟨he_low, he_high⟩ := abs_le.mp he
      have h1u_nonneg : 0 ≤ 1 - u := sub_nonneg.mpr hu1
      have h1u_le : 1 - u ≤ 1 := sub_le_self 1 hu
      have hpow_low : (1 - u) ^ k * a ≤ a :=
        mul_le_of_le_one_left ha (pow_le_one₀ h1u_nonneg h1u_le)
      have hpow_high : a ≤ (1 + u) ^ k * a :=
        le_mul_of_one_le_left ha (one_le_pow₀ (by linarith))
      have hsum_low : (1 - u) ^ k * (S + a) ≤ Shat + a := by linarith
      have hsum_high : Shat + a ≤ (1 + u) ^ k * (S + a) := by linarith
      have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hw i.castSucc
      have hSa_nonneg : 0 ≤ S + a := add_nonneg hS_nonneg ha
      have hShat_a_nonneg : 0 ≤ Shat + a :=
        le_trans (mul_nonneg (pow_nonneg h1u_nonneg k) hSa_nonneg) hsum_low
      have h1e_low : 1 - u ≤ 1 + e := by linarith
      have h1e_high : 1 + e ≤ 1 + u := by linarith
      have hsub : k + 1 + 1 - 1 = k + 1 := Nat.add_sub_cancel (k + 1) 1
      rw [hsub]
      refine ⟨?_, ?_⟩
      · calc
          (1 - u) ^ (k + 1) * (S + a)
            = ((1 - u) ^ k * (S + a)) * (1 - u) := by rw [pow_succ]; ring
          _ ≤ (Shat + a) * (1 + e) :=
              mul_le_mul hsum_low h1e_low h1u_nonneg hShat_a_nonneg
      · calc
          (Shat + a) * (1 + e)
            ≤ ((1 + u) ^ k * (S + a)) * (1 + u) :=
              mul_le_mul hsum_high h1e_high (by linarith) (by positivity)
          _ = (1 + u) ^ (k + 1) * (S + a) := by rw [pow_succ]; ring

private lemma ratio_mul_pert_bounds {N : ℕ} (hN : 0 < N) {S S_hat u δ : ℝ}
    (hS : 0 < S) (hu : 0 ≤ u) (hNu : (N : ℝ) * u < 1)
    (hlow : (1 - u) ^ (N - 1) * S ≤ S_hat)
    (hhigh : S_hat ≤ (1 + u) ^ (N - 1) * S)
    (hδ : |δ| ≤ u) :
    0 < S_hat ∧ |(S / S_hat) * (1 + δ) - 1| ≤ gammaFactor N u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [Nat.succ_sub_one] at hlow hhigh
  have hk_le : (k : ℝ) * u ≤ ((k + 1 : ℕ) : ℝ) * u :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) hu
  have hku : (k : ℝ) * u < 1 := lt_of_le_of_lt hk_le hNu
  have hu1 : u < 1 := by
    have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    nlinarith
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu1
  have h1u_pow_pos : 0 < (1 - u) ^ k := pow_pos h1u_pos k
  have h1pu_pow_pos : 0 < (1 + u) ^ k := pow_pos (by linarith) k
  have hS_hat_pos : 0 < S_hat := lt_of_lt_of_le (mul_pos h1u_pow_pos hS) hlow
  refine ⟨hS_hat_pos, abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · have hratio_le : S / S_hat ≤ 1 / (1 - u) ^ k := by
      rw [div_le_div_iff₀ hS_hat_pos h1u_pow_pos]; linarith
    have h1δ_le : 1 + δ ≤ 1 + u := by linarith [(abs_le.mp hδ).2]
    have hprod_le : (S / S_hat) * (1 + δ) ≤ (1 + u) / (1 - u) ^ k := by
      calc
        (S / S_hat) * (1 + δ)
          ≤ (1 / (1 - u) ^ k) * (1 + u) :=
            mul_le_mul hratio_le h1δ_le (by linarith [(abs_le.mp hδ).1]) (by positivity)
        _ = (1 + u) / (1 - u) ^ k := by ring
    have hs_pos : 0 < 1 - ((k + 1 : ℕ) : ℝ) * u := sub_pos.mpr hNu
    have hbern := one_sub_mul_le_one_sub_pow hu hku
    have hstep : (1 + u) / (1 - u) ^ k ≤ 1 / (1 - ((k + 1 : ℕ) : ℝ) * u) := by
      rw [div_le_div_iff₀ h1u_pow_pos hs_pos]
      have hsq : 0 ≤ ((k + 1 : ℕ) : ℝ) * u ^ 2 := by positivity
      have hpoly : (1 + u) * (1 - ((k + 1 : ℕ) : ℝ) * u) ≤ 1 - (k : ℝ) * u := by
        push_cast; nlinarith
      linarith
    have heq : 1 / (1 - ((k + 1 : ℕ) : ℝ) * u) - 1 = gammaFactor (k + 1) u := by
      rw [gammaFactor_def]; field_simp; ring
    linarith
  · have hratio_ge : 1 / (1 + u) ^ k ≤ S / S_hat := by
      rw [div_le_div_iff₀ h1pu_pow_pos hS_hat_pos]; linarith
    have h1δ_ge : 1 - u ≤ 1 + δ := by linarith [(abs_le.mp hδ).1]
    have hprod_ge : (1 - u) / (1 + u) ^ k ≤ (S / S_hat) * (1 + δ) := by
      calc
        (1 - u) / (1 + u) ^ k
          = (1 / (1 + u) ^ k) * (1 - u) := by ring
        _ ≤ (S / S_hat) * (1 + δ) :=
            mul_le_mul hratio_ge h1δ_ge h1u_pos.le (by positivity)
    have hpow_le := one_add_pow_le_inv_one_sub hu hku
    have hk_pos : 0 < 1 - (k : ℝ) * u := sub_pos.mpr hku
    have hinv_ge : 1 - (k : ℝ) * u ≤ 1 / (1 + u) ^ k := by
      rw [le_div_iff₀ h1pu_pow_pos]
      have hmul := mul_le_mul_of_nonneg_left hpow_le hk_pos.le
      rwa [mul_one_div_cancel hk_pos.ne'] at hmul
    have hstep : 1 - ((k + 1 : ℕ) : ℝ) * u ≤ (1 - u) / (1 + u) ^ k := by
      have hsq : 0 ≤ (k : ℝ) * u ^ 2 := by positivity
      have hpoly : 1 - ((k + 1 : ℕ) : ℝ) * u ≤ (1 - u) * (1 - (k : ℝ) * u) := by
        push_cast; nlinarith
      calc
        1 - ((k + 1 : ℕ) : ℝ) * u
          ≤ (1 - u) * (1 - (k : ℝ) * u) := hpoly
        _ ≤ (1 - u) * (1 / (1 + u) ^ k) := mul_le_mul_of_nonneg_left hinv_ge h1u_pos.le
        _ = (1 - u) / (1 + u) ^ k := by ring
    have hs_pos : 0 < 1 - ((k + 1 : ℕ) : ℝ) * u := sub_pos.mpr hNu
    have hs_le : 1 - ((k + 1 : ℕ) : ℝ) * u ≤ 1 :=
      sub_le_self 1 (mul_nonneg (Nat.cast_nonneg (k + 1)) hu)
    have hnu_nonneg : 0 ≤ ((k + 1 : ℕ) : ℝ) * u := mul_nonneg (Nat.cast_nonneg (k + 1)) hu
    have hgamma_ge : ((k + 1 : ℕ) : ℝ) * u ≤ gammaFactor (k + 1) u := by
      rw [gammaFactor_def, le_div_iff₀ hs_pos]
      exact mul_le_of_le_one_right hnu_nonneg hs_le
    linarith

/-- Forward relative error bound for floating-point $\ell_1$-normalization on positive vectors:
when `0 < N`, `∀ i, 0 < z i`, `0 ≤ u`, `(N : ℝ) * u < 1`, `|ηAdd i| ≤ u`, `|δDiv l| ≤ u`, and
`q l = (z l / FloatingPoint.flSum z ηAdd) * (1 + δDiv l)`, we have
`0 < FloatingPoint.flSum z ηAdd` and
`|q l - l1Normalize z l| ≤ gammaFactor N u * l1Normalize z l`. -/
theorem abs_flL1Normalize_sub_le {N : ℕ} (hN : 0 < N) {z : Fin N → ℝ} (hz : ∀ i, 0 < z i)
    {u : ℝ} (hu : 0 ≤ u) (hNu : (N : ℝ) * u < 1) (ηAdd δDiv q : Fin N → ℝ)
    (hη : ∀ i, |ηAdd i| ≤ u) (hδ : ∀ l, |δDiv l| ≤ u)
    (hq : ∀ l, q l = (z l / FloatingPoint.flSum z ηAdd) * (1 + δDiv l)) :
    0 < FloatingPoint.flSum z ηAdd ∧
      ∀ l, |q l - l1Normalize z l| ≤ gammaFactor N u * l1Normalize z l := by
  have hu1 : u ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  obtain ⟨hlow, hhigh⟩ := flSum_bounds_of_nonneg hN (fun i ↦ (hz i).le) hu hu1 hη
  set S : ℝ := ∑ i : Fin N, z i
  have hS_pos : 0 < S := Finset.sum_pos (fun i _ ↦ hz i) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hS_hat_pos : 0 < FloatingPoint.flSum z ηAdd :=
    (ratio_mul_pert_bounds hN hS_pos hu hNu hlow hhigh (hδ ⟨0, hN⟩)).1
  refine ⟨hS_hat_pos, fun l ↦ ?_⟩
  have hratio := (ratio_mul_pert_bounds hN hS_pos hu hNu hlow hhigh (hδ l)).2
  rw [l1Normalize_eq_div_sum_of_pos hz l, hq l]
  have hp_nonneg : 0 ≤ z l / S := div_nonneg (hz l).le hS_pos.le
  have hdiff : (z l / FloatingPoint.flSum z ηAdd) * (1 + δDiv l) - z l / S =
      ((S / FloatingPoint.flSum z ηAdd) * (1 + δDiv l) - 1) * (z l / S) := by
    have hS_ne : S ≠ 0 := hS_pos.ne'
    have hS_hat_ne : FloatingPoint.flSum z ηAdd ≠ 0 := hS_hat_pos.ne'
    field_simp
  rw [hdiff, abs_mul, abs_of_nonneg hp_nonneg]
  exact mul_le_mul_of_nonneg_right hratio hp_nonneg

/-- Perturbed reference bound for floating-point $\ell_1$-normalization: under the hypotheses of
`abs_flL1Normalize_sub_le` and positivity `∀ i, 0 < z₀ i` of a reference vector `z₀`,
`|q l - l1Normalize z₀ l|` is bounded by
`gammaFactor N u * l1Normalize z₀ l +
(1 + gammaFactor N u) * |l1Normalize z l - l1Normalize z₀ l|`. -/
theorem abs_flL1Normalize_sub_le_add {N : ℕ} (hN : 0 < N) {z z₀ : Fin N → ℝ}
    (hz : ∀ i, 0 < z i) (hz₀ : ∀ i, 0 < z₀ i) {u : ℝ} (hu : 0 ≤ u) (hNu : (N : ℝ) * u < 1)
    (ηAdd δDiv q : Fin N → ℝ) (hη : ∀ i, |ηAdd i| ≤ u) (hδ : ∀ l, |δDiv l| ≤ u)
    (hq : ∀ l, q l = (z l / FloatingPoint.flSum z ηAdd) * (1 + δDiv l)) (l : Fin N) :
    |q l - l1Normalize z₀ l| ≤
      gammaFactor N u * l1Normalize z₀ l +
        (1 + gammaFactor N u) * |l1Normalize z l - l1Normalize z₀ l| := by
  have hbound := (abs_flL1Normalize_sub_le hN hz hu hNu ηAdd δDiv q hη hδ hq).2 l
  have hgamma : 0 ≤ gammaFactor N u := gammaFactor_nonneg hu hNu
  set p : ℝ := l1Normalize z l
  set p₀ : ℝ := l1Normalize z₀ l
  have hp₀ : 0 < p₀ := l1Normalize_pos_of_pos hz₀ l
  have htri : |q l - p₀| ≤ |q l - p| + |p - p₀| := by
    rw [show q l - p₀ = (q l - p) + (p - p₀) by ring]
    exact abs_add_le _ _
  have hp_le : p ≤ p₀ + |p - p₀| := by linarith [le_abs_self (p - p₀)]
  have hmul_le : gammaFactor N u * p ≤ gammaFactor N u * (p₀ + |p - p₀|) :=
    mul_le_mul_of_nonneg_left hp_le hgamma
  nlinarith [hp₀.le]

/-- Two-block online floating-point normalization bound: when an existing block sum
`∑ i : Fin n, z₁ i` is combined with `m` new positive entries `z₂ : Fin m → ℝ` via
`FloatingPoint.flSum` of length `m + 1`, the relative normalization error is bounded by
`gammaFactor (m + 1) u`. -/
theorem abs_flOnlineNormalize_sub_le {n m : ℕ} {z₁ : Fin n → ℝ} {z₂ : Fin m → ℝ}
    (hz₁ : ∀ i, 0 < z₁ i) (hz₂ : ∀ j, 0 < z₂ j) {u : ℝ} (hu : 0 ≤ u)
    (hmu : ((m + 1 : ℕ) : ℝ) * u < 1) (ηAdd : Fin (m + 1) → ℝ) (δDiv q : Fin (n + m) → ℝ)
    (hη : ∀ k, |ηAdd k| ≤ u) (hδ : ∀ l, |δDiv l| ≤ u)
    (hq : ∀ l, q l =
      (Fin.append z₁ z₂ l / FloatingPoint.flSum (Fin.cons (∑ i : Fin n, z₁ i) z₂) ηAdd) *
        (1 + δDiv l))
    (l : Fin (n + m)) :
    |q l - l1Normalize (Fin.append z₁ z₂) l| ≤
      gammaFactor (m + 1) u * l1Normalize (Fin.append z₁ z₂) l := by
  have hu1 : u ≤ 1 := by
    have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    nlinarith
  let w : Fin (m + 1) → ℝ := Fin.cons (∑ i : Fin n, z₁ i) z₂
  have hw : ∀ k, 0 ≤ w k := by
    refine Fin.cases ?_ ?_
    · simpa [w] using Finset.sum_nonneg fun i _ ↦ (hz₁ i).le
    · intro j; simpa [w] using (hz₂ j).le
  obtain ⟨hlow, hhigh⟩ := flSum_bounds_of_nonneg (Nat.succ_pos m) hw hu hu1 hη
  have hsum_eq : ∑ k : Fin (m + 1), w k = ∑ l' : Fin (n + m), Fin.append z₁ z₂ l' := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_add]; simp [w]
  rw [hsum_eq] at hlow hhigh
  set S : ℝ := ∑ l' : Fin (n + m), Fin.append z₁ z₂ l'
  have hz_app : ∀ l' : Fin (n + m), 0 < Fin.append z₁ z₂ l' :=
    Fin.addCases (fun i ↦ by rw [Fin.append_left]; exact hz₁ i)
      (fun j ↦ by rw [Fin.append_right]; exact hz₂ j)
  have hS_pos : 0 < S := Finset.sum_pos (fun l' _ ↦ hz_app l') ⟨l, Finset.mem_univ l⟩
  obtain ⟨hS_hat_pos, hratio⟩ :=
    ratio_mul_pert_bounds (Nat.succ_pos m) hS_pos hu hmu hlow hhigh (hδ l)
  rw [l1Normalize_eq_div_sum_of_pos hz_app l, hq l]
  have hp_nonneg : 0 ≤ Fin.append z₁ z₂ l / S := div_nonneg (hz_app l).le hS_pos.le
  have hdiff :
      (Fin.append z₁ z₂ l / FloatingPoint.flSum w ηAdd) * (1 + δDiv l) -
        Fin.append z₁ z₂ l / S =
      ((S / FloatingPoint.flSum w ηAdd) * (1 + δDiv l) - 1) * (Fin.append z₁ z₂ l / S) := by
    have hS_ne : S ≠ 0 := hS_pos.ne'
    have hS_hat_ne : FloatingPoint.flSum w ηAdd ≠ 0 := hS_hat_pos.ne'
    field_simp
  rw [hdiff, abs_mul, abs_of_nonneg hp_nonneg]
  exact mul_le_mul_of_nonneg_right hratio hp_nonneg

/-- Triangle-inequality decomposition of the floating-point $\ell_1$-normalization error into the
normalization rounding error at `zFl` and the exact normalization perturbation between `zFl` and
`z`. -/
theorem fp_norm_triangle_le {N : ℕ} (z zFl flEtaZ : Fin N → ℝ) (l : Fin N) :
    |flEtaZ l - l1Normalize z l| ≤
      |flEtaZ l - l1Normalize zFl l| + |l1Normalize zFl l - l1Normalize z l| := by
  rw [show flEtaZ l - l1Normalize z l =
    (flEtaZ l - l1Normalize zFl l) + (l1Normalize zFl l - l1Normalize z l) by ring]
  exact abs_add_le _ _

/-- Repaired worst-case floating-point $\ell_1$-normalization error bound for general
left-to-right summation on `Fin (n + m) → ℝ`: incurs `gammaFactor (n + m) u_η`. -/
theorem fp_l1Norm_error_bound_repaired {n m : ℕ} (hnm : 0 < n + m)
    {z zFl : Fin (n + m) → ℝ} (hz : ∀ k, 0 < z k) (hzFl : ∀ k, 0 < zFl k)
    {u_η : ℝ} (hu : 0 ≤ u_η) (hNu : ((n + m : ℕ) : ℝ) * u_η < 1)
    (ηAdd δDiv flEtaZ : Fin (n + m) → ℝ)
    (hη : ∀ k, |ηAdd k| ≤ u_η) (hδ : ∀ k, |δDiv k| ≤ u_η)
    (hq : ∀ k, flEtaZ k = (zFl k / FloatingPoint.flSum zFl ηAdd) * (1 + δDiv k))
    (l : Fin (n + m)) :
    |flEtaZ l - l1Normalize z l| ≤
      gammaFactor (n + m) u_η * l1Normalize z l +
        (1 + gammaFactor (n + m) u_η) * |l1Normalize zFl l - l1Normalize z l| :=
  abs_flL1Normalize_sub_le_add hnm hzFl hz hu hNu ηAdd δDiv flEtaZ hη hδ hq l

/-- Online-denominator floating-point $\ell_1$-normalization error bound: when
`zFl = Fin.append zFl₁ zFl₂` with positive entries and the denominator is summed via
`FloatingPoint.flSum (Fin.cons (∑ i : Fin n, zFl₁ i) zFl₂) ηAdd` of length `m + 1`, the error at
coordinate `l` is bounded using `gammaFactor (m + 1) u_η`. -/
theorem fp_onlineNorm_error_bound {n m : ℕ} {z : Fin (n + m) → ℝ}
    {zFl₁ : Fin n → ℝ} {zFl₂ : Fin m → ℝ}
    (hz : ∀ k, 0 < z k) (hzFl₁ : ∀ i, 0 < zFl₁ i) (hzFl₂ : ∀ j, 0 < zFl₂ j)
    {u_η : ℝ} (hu : 0 ≤ u_η) (hmu : ((m + 1 : ℕ) : ℝ) * u_η < 1)
    (ηAdd : Fin (m + 1) → ℝ) (δDiv flEtaZ : Fin (n + m) → ℝ)
    (hη : ∀ k, |ηAdd k| ≤ u_η) (hδ : ∀ k, |δDiv k| ≤ u_η)
    (hq : ∀ l, flEtaZ l =
      (Fin.append zFl₁ zFl₂ l / FloatingPoint.flSum (Fin.cons (∑ i : Fin n, zFl₁ i) zFl₂) ηAdd) *
        (1 + δDiv l))
    (l : Fin (n + m)) :
    |flEtaZ l - l1Normalize z l| ≤
      gammaFactor (m + 1) u_η * l1Normalize z l +
        (1 + gammaFactor (m + 1) u_η) *
          |l1Normalize (Fin.append zFl₁ zFl₂) l - l1Normalize z l| := by
  let zFl : Fin (n + m) → ℝ := Fin.append zFl₁ zFl₂
  have hbound := abs_flOnlineNormalize_sub_le hzFl₁ hzFl₂ hu hmu ηAdd δDiv flEtaZ hη hδ hq l
  have hgamma : 0 ≤ gammaFactor (m + 1) u_η := gammaFactor_nonneg hu hmu
  set p : ℝ := l1Normalize z l
  set pFl : ℝ := l1Normalize zFl l
  have hp : 0 < p := l1Normalize_pos_of_pos hz l
  have htri : |flEtaZ l - p| ≤ |flEtaZ l - pFl| + |pFl - p| :=
    fp_norm_triangle_le z zFl flEtaZ l
  have hpFl_le : pFl ≤ p + |pFl - p| := by linarith [le_abs_self (pFl - p)]
  have hmul_le : gammaFactor (m + 1) u_η * pFl ≤ gammaFactor (m + 1) u_η * (p + |pFl - p|) :=
    mul_le_mul_of_nonneg_left hpFl_le hgamma
  nlinarith [hp.le]

end FloatingPointNormalization

/-! ### Erratum 1: IEEE-754 Counterexample to $\gamma_{m+1}(u_\eta)$ for General Summation -/

section ErratumOne

private noncomputable def rnSum (p : ℕ) : {N : ℕ} → (Fin N → ℝ) → ℝ
  | 0, _ => 0
  | 1, x => x 0
  | _ + 2, x => FloatingPoint.rnBinade p (rnSum p (Fin.init x) + x (Fin.last _))

private lemma exists_flSum_eq_rnSum (p : ℕ) :
    ∀ {N : ℕ} (x : Fin N → ℝ),
      ∃ η : Fin N → ℝ, (∀ k, |η k| ≤ FloatingPoint.unitRoundoff p) ∧
        rnSum p x = FloatingPoint.flSum x η
  | 0, _ => ⟨0, fun k ↦ Fin.elim0 k, (FloatingPoint.flSum_zero _ _).symm⟩
  | 1, x => ⟨0, fun _ ↦ by simpa using (FloatingPoint.unitRoundoff_pos p).le,
      (FloatingPoint.flSum_one x 0).symm⟩
  | k + 2, x => by
    obtain ⟨η₀, hη₀, hsum₀⟩ := exists_flSum_eq_rnSum p (Fin.init x)
    obtain ⟨δ, hδ, hrn⟩ := (FloatingPoint.isFloatRound_iff _ _ _).mp
      (FloatingPoint.isFloatRound_rnBinade p (rnSum p (Fin.init x) + x (Fin.last (k + 1))))
    refine ⟨Fin.snoc η₀ δ, ?_, ?_⟩
    · intro i
      refine Fin.lastCases (by simpa using hδ) (fun j ↦ by simpa using hη₀ j) i
    · rw [FloatingPoint.flSum_succ_succ, Fin.init_snoc, Fin.snoc_last, ← hsum₀]
      exact hrn

private lemma rnSum_four_absorb :
    ∀ {k : ℕ} (w : Fin (k + 1) → ℝ),
      w 0 = 1 → (∀ i : Fin k, w i.succ = (2 : ℝ) ^ (-5 : ℤ)) → rnSum 4 w = 1
  | 0, w, hw0, _ => hw0
  | m + 1, w, hw0, hsucc => by
    have hinit0 : Fin.init w 0 = 1 := hw0
    have hinitsucc : ∀ i : Fin m, Fin.init w i.succ = (2 : ℝ) ^ (-5 : ℤ) :=
      fun i ↦ hsucc i.castSucc
    have ih := rnSum_four_absorb (Fin.init w) hinit0 hinitsucc
    have hlast : w (Fin.last (m + 1)) = (2 : ℝ) ^ (-5 : ℤ) := by
      simpa using hsucc (Fin.last m)
    change FloatingPoint.rnBinade 4 (rnSum 4 (Fin.init w) + w (Fin.last (m + 1))) = 1
    rw [ih, hlast]
    exact FloatingPoint.rnBinade_one_add_eq_one_of_le (by omega) (by positivity)
      (by rw [FloatingPoint.unitRoundoff_def]; norm_num)

/-- Counterexample demonstrating that replacing $\gamma_{n+m}(u_\eta)$ by $\gamma_{m+1}(u_\eta)$
in general left-to-right floating-point $\ell_1$-normalization fails in IEEE-754 precision $p = 4$
($u_\eta = 2^{-4} = 1/16$) at $n = 6, m = 1$. Every entry of the online softmax vector `z` is an
exact precision-4 binary float (`zFl = z`), yet left-to-right IEEE-754 round-to-nearest-even
summation absorbs all six small entries `2 ^ (-5)` into `1`, yielding error `3 / 19 > 16 / 133`
and refuting the general `(n + m)`-term $\gamma_{m+1}(u_\eta)$ bound. -/
theorem erratum_first_term_bound_counterexample :
    let x : Fin 6 → ℝ := fun i ↦ if i.val = 0 then 0 else -5 * Real.log 2
    let y : Fin 1 → ℝ := fun _ ↦ -5 * Real.log 2
    let μ : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ x
    let ω : ℝ := ∑ i : Fin 6, Real.exp (x i - μ)
    let s : Fin 6 → ℝ := softmaxVec x
    let μHat : ℝ := max μ (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ y)
    let αHat : ℝ := Real.exp (μ - μHat) * ω
    let eHat : Fin 1 → ℝ := fun j ↦ Real.exp (y j - μHat)
    let z : Fin (6 + 1) → ℝ := Fin.append (fun i ↦ αHat * s i) eHat
    let u_η : ℝ := FloatingPoint.unitRoundoff 4
    (∃ (ηAdd : Fin (6 + 1) → ℝ) (flSumZ flEtaZ0 : ℝ),
      (∀ k, FloatingPoint.IsBinaryFloat 4 (z k) ∧ FloatingPoint.rnBinade 4 (z k) = z k) ∧
      (∀ k, |ηAdd k| ≤ u_η) ∧
      flSumZ = FloatingPoint.flSum z ηAdd ∧
      FloatingPoint.IsFloatRound u_η (z 0 / flSumZ) flEtaZ0 ∧
      flEtaZ0 = 1 ∧
      |flEtaZ0 - l1Normalize z 0| = 3 / 19 ∧
      gammaFactor (1 + 1) u_η * l1Normalize z 0 +
        (1 + gammaFactor (1 + 1) u_η) * |l1Normalize z 0 - l1Normalize z 0| = 16 / 133 ∧
      (16 : ℝ) / 133 < 3 / 19) ∧
    ¬ (∀ (ηAdd : Fin (6 + 1) → ℝ) (flSumZ flEtaZ0 : ℝ),
      (∀ k, |ηAdd k| ≤ u_η) →
      flSumZ = FloatingPoint.flSum z ηAdd →
      FloatingPoint.IsFloatRound u_η (z 0 / flSumZ) flEtaZ0 →
      |flEtaZ0 - l1Normalize z 0| ≤
        gammaFactor (1 + 1) u_η * l1Normalize z 0 +
          (1 + gammaFactor (1 + 1) u_η) * |l1Normalize z 0 - l1Normalize z 0|) := by
  intro x y μ ω s μHat αHat eHat z u_η
  have hexp_neg5 : Real.exp (-5 * Real.log 2) = (2 : ℝ) ^ (-5 : ℤ) := by
    rw [show (-5 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (-5 : ℤ)) by
      rw [Real.log_zpow]; norm_num]
    exact Real.exp_log (by positivity)
  have hμ_eq : μ = 0 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · dsimp [x]; split_ifs <;> linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    · have h0 : x ⟨0, by omega⟩ = 0 := by simp [x]
      rw [← h0]; exact Finset.le_sup' x (Finset.mem_univ ⟨0, by omega⟩)
  have hμHat_eq : μHat = 0 := by
    have hy_le : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ y ≤ 0 :=
      Finset.sup'_le _ _ fun j _ ↦ by dsimp [y]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    exact le_antisymm (max_le hμ_eq.le hy_le) (hμ_eq ▸ le_max_left _ _)
  have hω_pos : 0 < ω :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hαHat_eq : αHat = ω := by
    dsimp [αHat]; rw [hμ_eq, hμHat_eq, sub_zero, Real.exp_zero, one_mul]
  have hz_entry : ∀ k : Fin (6 + 1), z k = if k.val = 0 then 1 else (2 : ℝ) ^ (-5 : ℤ) := by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)
    · change Fin.append (fun i ↦ αHat * s i) eHat (Fin.castAdd 1 i) = _
      rw [Fin.append_left]
      have hsi : αHat * s i = Real.exp (x i) := by
        change αHat * softmaxVec x i = Real.exp (x i)
        rw [hαHat_eq, softmaxVec_apply]
        have hω_def : ω = ∑ k : Fin 6, Real.exp (x k) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hμ_eq, sub_zero]
        rw [← hω_def, mul_div_cancel₀ _ hω_pos.ne']
      rw [hsi]; simp only [Fin.val_castAdd]; dsimp [x]
      split_ifs
      · simp
      · exact hexp_neg5
    · change Fin.append (fun i ↦ αHat * s i) eHat (Fin.natAdd 6 j) = _
      rw [Fin.append_right]
      have hj_ne : (Fin.natAdd 6 j).val ≠ 0 := by simp
      rw [ite_eq_right hj_ne]; dsimp [eHat, y]; rw [hμHat_eq, sub_zero, hexp_neg5]
  have hbin : ∀ k, FloatingPoint.IsBinaryFloat 4 (z k) := fun k ↦ by
    rw [hz_entry k]; split_ifs
    · exact FloatingPoint.isBinaryFloat_one (by omega)
    · exact FloatingPoint.isBinaryFloat_zpow_two (by omega) (-5)
  obtain ⟨ηAdd, hηAdd, hrn_fl⟩ := exists_flSum_eq_rnSum 4 z
  have hrn_one : rnSum 4 z = 1 :=
    rnSum_four_absorb z (by simp [hz_entry]) (fun i ↦ by
      have hi : (i.succ : Fin 7).val ≠ 0 := Nat.succ_ne_zero i.val
      rw [hz_entry i.succ, ite_eq_right hi])
  have hflSum_one : FloatingPoint.flSum z ηAdd = 1 := hrn_fl.symm.trans hrn_one
  have hz0 : z 0 = 1 := by simp [hz_entry]
  have hdiv_rnd : FloatingPoint.rnBinade 4 (z 0 / FloatingPoint.flSum z ηAdd) = 1 := by
    rw [hz0, hflSum_one, div_one]; exact FloatingPoint.rnBinade_one (by omega)
  have hsum_z : ∑ k : Fin (6 + 1), z k = 19 / 16 := by
    simp_rw [hz_entry]; rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    norm_num
  have hz_pos : ∀ k : Fin (6 + 1), 0 < z k := fun k ↦ by rw [hz_entry k]; split_ifs <;> positivity
  have hnorm0 : l1Normalize z 0 = 16 / 19 := by
    rw [l1Normalize_eq_div_sum_of_pos hz_pos 0, hz0, hsum_z]; norm_num
  have hgamma : gammaFactor (1 + 1) u_η = 1 / 7 := by
    dsimp [u_η]; rw [gammaFactor_def, FloatingPoint.unitRoundoff_def]; norm_num
  have herr_eq :
      |FloatingPoint.rnBinade 4 (z 0 / FloatingPoint.flSum z ηAdd) - l1Normalize z 0| = 3 / 19 := by
    rw [hdiv_rnd, hnorm0]; norm_num
  have hrhs_eq :
      gammaFactor (1 + 1) u_η * l1Normalize z 0 +
        (1 + gammaFactor (1 + 1) u_η) * |l1Normalize z 0 - l1Normalize z 0| = 16 / 133 := by
    rw [hgamma, hnorm0]; norm_num
  refine ⟨⟨ηAdd, FloatingPoint.flSum z ηAdd,
    FloatingPoint.rnBinade 4 (z 0 / FloatingPoint.flSum z ηAdd),
    fun k ↦ ⟨hbin k, FloatingPoint.rnBinade_eq_self_of_isBinaryFloat (by omega) (hbin k)⟩,
    hηAdd, rfl, FloatingPoint.isFloatRound_rnBinade 4 _, hdiv_rnd, herr_eq, hrhs_eq,
    by norm_num⟩, ?_⟩
  rintro h
  have hle := h ηAdd (FloatingPoint.flSum z ηAdd)
    (FloatingPoint.rnBinade 4 (z 0 / FloatingPoint.flSum z ηAdd))
    hηAdd rfl (FloatingPoint.isFloatRound_rnBinade 4 _)
  linarith

end ErratumOne

end Papers.arxiv_2609_39361
