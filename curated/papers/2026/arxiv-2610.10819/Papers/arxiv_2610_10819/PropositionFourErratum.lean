module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mantas Mikaitis, William Woolfenden,
   "Analysis and Detection of Stagnation in Floating-Point Summation", arXiv:2610.10819v1,
   https://arxiv.org/abs/2610.10819v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2610_10819.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erratum and Repaired Decreasing-Sum Non-Stagnation Bounds

Formalization of the two-part erratum in Proposition 4 of Mikaitis and Woolfenden
(`arXiv:2610.10819`, `main.tex:379-388`, `\label{prp:decsum-nostag}`), together with the sharp
repair and linear corollary under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.10819».prp_decsum_nostag_index_bug_binade`,
  `Papers.«arxiv-2610.10819».prp_decsum_nostag_index_bug_binary32`.
- `Papers.«arxiv-2610.10819».exists_ulp_mul_gt_mul_ulp`,
  `Papers.«arxiv-2610.10819».prp_decsum_nostag_disproof_binade`,
  `Papers.«arxiv-2610.10819».prp_decsum_nostag_disproof_format`,
  `Papers.«arxiv-2610.10819».prp_decsum_nostag_disproof_binary16`,
  `Papers.«arxiv-2610.10819».prp_decsum_nostag_disproof_binary32`,
  `Papers.«arxiv-2610.10819».prp_decsum_nostag_disproof_binary64`.
- `Papers.«arxiv-2610.10819».prp_decsum_nostag_repaired_binade`,
  `Papers.«arxiv-2610.10819».repaired_format_no_overflow`,
  `Papers.«arxiv-2610.10819».prp_decsum_nostag_repaired_format`,
  `Papers.«arxiv-2610.10819».prp_decsum_nostag_linear_binade`,
  `Papers.«arxiv-2610.10819».prp_decsum_nostag_linear_format`,
  `Papers.«arxiv-2610.10819».prp_decsum_nostag_repaired_nonvacuous_format`,
  `Papers.«arxiv-2610.10819».prp_decsum_nostag_repaired_nonvacuous`.

## Source correspondence

- `main.tex` (`arXiv:2610.10819`):
  - Proposition 4 (`\label{prp:decsum-nostag}`, `main.tex:379-388`): counterexamples
    (`prp_decsum_nostag_index_bug_*`, `exists_ulp_mul_gt_mul_ulp`,
    `prp_decsum_nostag_disproof_*`) and repaired bounds (`prp_decsum_nostag_repaired_*`,
    `prp_decsum_nostag_linear_*`).
-/

public section
namespace Papers.arxiv_2610_10819
open FloatingPoint

private lemma two_pow_eq_two_mul_pred {p : ℕ} (hp : 1 ≤ p) : 2 ^ p = 2 * 2 ^ (p - 1) := by
  rw [← pow_succ', Nat.sub_add_cancel hp]
private lemma two_pow_mul_unitRoundoff (p : ℕ) : (2 : ℝ) ^ p * unitRoundoff p = 1 := by
  rw [unitRoundoff_def, ← zpow_natCast, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
private lemma two_pow_pred_mul_zpow_ulp {p : ℕ} (hp : 1 ≤ p) (e : ℤ) :
    (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) = (2 : ℝ) ^ e := by
  rw [← zpow_natCast, Nat.cast_sub hp, Nat.cast_one, ← zpow_add₀ (by norm_num)]; congr 1; ring
private lemma zpow_formatExponent_eq_ulp {fmt : BinaryFormat} {y : ℝ} (hy : y ≠ 0) :
    (2 : ℝ) ^ (formatExponent fmt y + 1 - (fmt.precision : ℤ)) = formatUlp fmt y := by
  rw [formatUlp_eq_two_pow_formatExponent fmt hy, ← zpow_add₀ (by norm_num),
    BinaryFormat.precision_def]; congr 1; push_cast; ring
private lemma binadeUlp_of_bounds (p : ℕ) (e : ℤ) {y : ℝ} (hlo : (2 : ℝ) ^ e ≤ y)
    (hhi : y < (2 : ℝ) ^ (e + 1)) : binadeUlp p y = (2 : ℝ) ^ e * machineEps p := by
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hlo
  rw [binadeUlp_eq_zpow_mul_machineEps p hy0.ne',
    (binadeExponent_eq_iff hy0.ne').mpr (by rw [abs_of_pos hy0]; exact ⟨hlo, hhi⟩)]
private lemma isFiniteBinaryFloat_of_bounds {fmt : BinaryFormat} {x : ℝ}
    (hx : IsBinaryFloat fmt.precision x) (hlo : smallestNormal fmt ≤ |x|)
    (hhi : |x| ≤ largestFinite fmt) : IsFiniteBinaryFloat fmt x :=
  rnBinade_eq_self_of_isBinaryFloat fmt.one_le_precision hx ▸ isFiniteBinaryFloat_rnBinade hlo hhi
private lemma two_sub_mul_machineEps_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j ≤ 2 ^ (p - 1)) : IsBinaryFloat p (2 - (j : ℝ) * machineEps p) := by
  have hpow := two_pow_eq_two_mul_pred hp
  refine (isBinaryFloat_iff p _).mpr (Or.inr ⟨0, ((2 ^ p - j : ℕ) : ℤ),
    by rw [Int.natAbs_natCast]; omega, by rw [Int.natAbs_natCast]; omega, ?_⟩)
  rw [zero_add, ← machineEps_def, Int.cast_natCast, Nat.cast_sub (by omega)]
  push_cast; rw [sub_mul, show (2 : ℝ) ^ p * machineEps p = 2 by
    rw [machineEps_eq_two_mul_unitRoundoff, mul_left_comm, two_pow_mul_unitRoundoff, mul_one]]
private lemma dyadic_machineEps_isBinaryFloat {p : ℕ} (hp : 4 ≤ p) (m d : ℕ) (hm4 : 4 ≤ m)
    (hm8 : m < 8) : IsBinaryFloat p ((m : ℝ) * (2 : ℝ) ^ (-(d : ℤ)) * machineEps p) := by
  have hp3 : 2 ^ (p - 1) = 4 * 2 ^ (p - 3) ∧ 2 ^ p = 8 * 2 ^ (p - 3) := by
    rw [show p - 1 = 2 + (p - 3) by omega, show p = 3 + (p - 3) by omega, pow_add, pow_add]
    norm_num
  refine (isBinaryFloat_iff p _).mpr (Or.inr ⟨3 - (d : ℤ) - (p : ℤ), ((m * 2 ^ (p - 3) : ℕ) : ℤ),
    by rw [Int.natAbs_natCast, hp3.1]; exact Nat.mul_le_mul_right _ hm4,
    by rw [Int.natAbs_natCast, hp3.2]; exact Nat.mul_lt_mul_of_pos_right hm8 (by positivity), ?_⟩)
  push_cast; rw [← zpow_natCast, Nat.cast_sub (by omega), Nat.cast_ofNat, machineEps_def,
    mul_assoc, mul_assoc, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; congr 2; ring
private lemma isBinaryFloat_pos_decomp {p : ℕ} (hp : 1 ≤ p) {e : ℤ} {y : ℝ}
    (hy_flt : IsBinaryFloat p y) (hlo : (2 : ℝ) ^ e ≤ y) (hhi : y < (2 : ℝ) ^ (e + 1)) :
    ∃ m : ℕ, 2 ^ (p - 1) ≤ m ∧ m < 2 ^ p ∧ y = (m : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hlo
  obtain ⟨e', z, hz_lo, hz_hi, hy_eq⟩ := ((isBinaryFloat_iff p y).mp hy_flt).resolve_left hy0.ne'
  have hz_pos : 0 < z := by exact_mod_cast pos_of_mul_pos_left (hy_eq ▸ hy0) (by positivity)
  have hz_nat : (z.natAbs : ℝ) = z := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg hz_pos.le]
  have hlo' : (2 : ℝ) ^ e' ≤ y := hy_eq.symm ▸ hz_nat ▸ (two_pow_pred_mul_zpow_ulp hp e' ▸
    mul_le_mul_of_nonneg_right (by exact_mod_cast hz_lo) (by positivity))
  have hhi' : y < (2 : ℝ) ^ (e' + 1) := hy_eq.symm ▸ hz_nat ▸ ((by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; ring : (2 : ℝ) ^ p *
      (2 : ℝ) ^ (e' + 1 - (p : ℤ)) = (2 : ℝ) ^ (e' + 1)) ▸
    mul_lt_mul_of_pos_right (by exact_mod_cast hz_hi) (by positivity))
  have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (lt_of_le_of_lt hlo' hhi)
  have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (lt_of_le_of_lt hlo hhi')
  obtain rfl : e' = e := by omega
  exact ⟨z.natAbs, hz_lo, hz_hi, by rw [hy_eq, hz_nat]⟩
private lemma strictAnti_prefix_bound {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) (e₀ : ℤ) (x : Fin n → ℝ)
    (hx_flt : ∀ i, IsBinaryFloat p (x i)) (hx_dec : ∀ i j : Fin n, i < j → x j < x i)
    (hx0_lt : x ⟨0, hn⟩ < (2 : ℝ) ^ (e₀ + 1)) {m : ℕ} (hm : m < n)
    (hge : (2 : ℝ) ^ e₀ ≤ x ⟨m, hm⟩) :
    m < 2 ^ (p - 1) ∧ x ⟨m, hm⟩ ≤ 2 * (1 - ((m + 1 : ℕ) : ℝ) * unitRoundoff p) * (2 : ℝ) ^ e₀ := by
  have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (e₀ + 1 - (p : ℤ)) := by positivity
  choose k hk_lo hk_hi hk_eq using fun r : Fin (m + 1) ↦ isBinaryFloat_pos_decomp hp
    (hx_flt ⟨r.1, by omega⟩) ((show r.1 ≤ m by omega).eq_or_lt.elim
      (fun hr ↦ by simpa [Fin.ext_iff, hr] using hge)
      (fun hr ↦ le_trans hge (hx_dec ⟨r.1, by omega⟩ ⟨m, hm⟩ hr).le))
    ((Nat.eq_zero_or_pos r.1).elim (fun hr0 ↦ by simpa [Fin.ext_iff, hr0] using hx0_lt)
      (fun hrp ↦ lt_trans (hx_dec ⟨0, hn⟩ ⟨r.1, by omega⟩ hrp) hx0_lt))
  have hk_dec : ∀ a b : Fin (m + 1), a < b → k b < k a := fun a b hab ↦ by
    have hlt := hx_dec ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hab; rw [hk_eq b, hk_eq a] at hlt
    exact_mod_cast lt_of_mul_lt_mul_right hlt hu_pos.le
  have hk_sum : ∀ r : ℕ, (hr : r < m + 1) → k ⟨r, hr⟩ + r + 1 ≤ 2 ^ p := fun r ↦ by
    induction r with
    | zero => intro hr; have := hk_hi ⟨0, hr⟩; omega
    | succ r ih =>
      intro hr; have := hk_dec ⟨r, by omega⟩ ⟨r + 1, hr⟩ (by simp); have := ih (by omega); omega
  have hsum := hk_sum m (by omega); have hlo := hk_lo ⟨m, by omega⟩
  have hpow := two_pow_eq_two_mul_pred hp; refine ⟨by omega, ?_⟩
  have hpu := two_pow_mul_unitRoundoff p
  have hk_le : (k ⟨m, by omega⟩ : ℝ) ≤ (2 : ℝ) ^ p - ((m + 1 : ℕ) : ℝ) :=
    le_sub_iff_add_le.mpr (by exact_mod_cast hsum)
  have heq_ulp : (2 : ℝ) ^ (e₀ + 1 - (p : ℤ)) = 2 * unitRoundoff p * (2 : ℝ) ^ e₀ := by
    rw [unitRoundoff_def, show e₀ + 1 - (p : ℤ) = 1 + (-(p : ℤ) + e₀) by ring,
      zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_one, mul_assoc]
  have he₀_pos : 0 < (2 : ℝ) ^ e₀ := by positivity
  have hu_nn : 0 ≤ 2 * unitRoundoff p * (2 : ℝ) ^ e₀ :=
    mul_nonneg (mul_nonneg (by norm_num) (unitRoundoff_pos p).le) he₀_pos.le
  calc x ⟨m, hm⟩ = (k ⟨m, by omega⟩ : ℝ) * (2 : ℝ) ^ (e₀ + 1 - (p : ℤ)) := hk_eq ⟨m, by omega⟩
    _ ≤ ((2 : ℝ) ^ p - ((m + 1 : ℕ) : ℝ)) * (2 * unitRoundoff p * (2 : ℝ) ^ e₀) := by
      rw [heq_ulp]; exact mul_le_mul_of_nonneg_right hk_le hu_nn
    _ = 2 * (1 - ((m + 1 : ℕ) : ℝ) * unitRoundoff p) * (2 : ℝ) ^ e₀ := by
      linear_combination 2 * (2 : ℝ) ^ e₀ * hpu
private lemma isBinaryFloat_lt_zpow_bound {p : ℕ} (hp : 1 ≤ p) {e₀ : ℤ} {y : ℝ}
    (hy_flt : IsBinaryFloat p y) (hy_lt : y < (2 : ℝ) ^ e₀) :
    y ≤ (1 - unitRoundoff p) * (2 : ℝ) ^ e₀ := by
  by_cases hge : (2 : ℝ) ^ (e₀ - 1) ≤ y
  · obtain ⟨k, _, hk_hi, heq_y⟩ :=
      isBinaryFloat_pos_decomp hp hy_flt hge (by rw [sub_add_cancel]; exact hy_lt)
    have hk1 : (k : ℝ) ≤ (2 : ℝ) ^ p - 1 := le_sub_iff_add_le.mpr (by exact_mod_cast hk_hi)
    have heq_ulp : (2 : ℝ) ^ (e₀ - (p : ℤ)) = unitRoundoff p * (2 : ℝ) ^ e₀ := by
      rw [unitRoundoff_def, ← zpow_add₀ (by norm_num)]; congr 1; ring
    have hpu := two_pow_mul_unitRoundoff p
    have he₀_pos : 0 < (2 : ℝ) ^ e₀ := by positivity
    have hu_nn : 0 ≤ unitRoundoff p * (2 : ℝ) ^ e₀ :=
      mul_nonneg (unitRoundoff_pos p).le he₀_pos.le
    rw [sub_add_cancel] at heq_y
    calc y = (k : ℝ) * (2 : ℝ) ^ (e₀ - (p : ℤ)) := heq_y
      _ ≤ ((2 : ℝ) ^ p - 1) * (unitRoundoff p * (2 : ℝ) ^ e₀) := by
        rw [heq_ulp]; exact mul_le_mul_of_nonneg_right hk1 hu_nn
      _ = (1 - unitRoundoff p) * (2 : ℝ) ^ e₀ := by
        linear_combination (2 : ℝ) ^ e₀ * hpu
  · have hlt : y < (1 / 2 : ℝ) * (2 : ℝ) ^ e₀ := by
      have h1 := not_le.mp hge
      rw [zpow_sub₀ (by norm_num), zpow_one] at h1
      linarith
    have h2 : (1 / 2 : ℝ) ≤ 1 - unitRoundoff p := by linarith [unitRoundoff_le_half hp]
    exact hlt.le.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
private lemma repaired_length_le {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) (e₀ : ℤ) (x : Fin n → ℝ)
    (hx_flt : ∀ i, IsBinaryFloat p (x i)) (hx_dec : ∀ i j : Fin n, i < j → x j < x i)
    (hx0_lt : x ⟨0, hn⟩ < (2 : ℝ) ^ (e₀ + 1)) (hk2_pow : ∀ k : Fin n, 2 ≤ k.1 →
      (2 : ℝ) ^ (Nat.clog 2 k.1 - 1) * (2 : ℝ) ^ (e₀ + 1 - (p : ℤ)) < x k) :
    n ≤ 2 ^ (p - 1) + 1 := by
  by_contra hgt; push Not at hgt; have : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  have hklast := hk2_pow ⟨2 ^ (p - 1) + 1, by omega⟩ (by dsimp; omega)
  have hpow := two_pow_eq_two_mul_pred hp
  have h1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by omega : 2 ^ (p - 1) + 1 ≤ 2 ^ p)
  have h2 := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by omega : 2 ^ (p - 1) < 2 ^ (p - 1) + 1)
  rw [show Nat.clog 2 (2 ^ (p - 1) + 1) = p by omega, two_pow_pred_mul_zpow_ulp hp e₀] at hklast
  exact absurd (strictAnti_prefix_bound hp hn e₀ x hx_flt hx_dec hx0_lt
    (by omega : 2 ^ (p - 1) + 1 < n) hklast.le).1 (by omega)
private lemma half_binadeUlp_le_clog_mul {p : ℕ} (e₀ : ℤ) {u0 s : ℝ}
    (hulp0 : (2 : ℝ) ^ (e₀ + 1 - (p : ℤ)) = u0) (hs_pos : 0 < s) {k : ℕ} (hk2 : 2 ≤ k)
    (hs_lt : s < 2 * (k : ℝ) * (2 : ℝ) ^ e₀) :
    binadeUlp p s / 2 ≤ (2 : ℝ) ^ (Nat.clog 2 k - 1) * u0 := by
  have hclog : (k : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 k : ℤ) := by
    rw [zpow_natCast]; exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) k
  have hs_pow : s < (2 : ℝ) ^ (e₀ + (Nat.clog 2 k : ℤ) + 1) := by
    rw [show e₀ + (Nat.clog 2 k : ℤ) + 1 = 1 + (Nat.clog 2 k : ℤ) + e₀ by ring,
      zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_one]
    nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) e₀]
  have h1 := zpow_binadeExponent_le_abs hs_pos.ne'; rw [abs_of_pos hs_pos] at h1
  have hexp_le :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (lt_of_le_of_lt h1 hs_pow)
  have hclog_pos : 1 ≤ Nat.clog 2 k := Nat.clog_pos (by norm_num) (by omega)
  rw [binadeUlp_of_ne_zero p hs_pos.ne', ← hulp0, ← zpow_natCast, Nat.cast_sub hclog_pos,
    Nat.cast_one, ← zpow_add₀ (by norm_num), div_eq_mul_inv, ← zpow_neg_one]
  rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
private lemma repaired_partial_sum_bounds {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) (e₀ : ℤ)
    (x : Fin n → ℝ) (hx_flt : ∀ i, IsBinaryFloat p (x i)) (hx_pos : ∀ i, 0 < x i)
    (hx_dec : ∀ i j : Fin n, i < j → x j < x i) (hx0_lt : x ⟨0, hn⟩ < (2 : ℝ) ^ (e₀ + 1))
    (hn_le : n ≤ 2 ^ (p - 1) + 1) (rnd : ℝ → ℝ) (P : ℝ → Prop) (hPx : ∀ i, P (x i))
    (hrnd_mono : Monotone rnd) (h_fix : ∀ a, P a → rnd a = a)
    (hP_step : ∀ {a b : ℝ}, P a → P b → 0 ≤ a → 0 ≤ b →
      (1 + unitRoundoff p) * (a + b) ≤ 2 * (n : ℝ) * (2 : ℝ) ^ e₀ →
      P (rnd (a + b)) ∧ rnd (a + b) ≤ (1 + unitRoundoff p) * (a + b)) :
    (∀ j < min n (2 ^ (p - 1)), P (recursiveSumAux rnd x j) ∧ x ⟨0, hn⟩ ≤ recursiveSumAux rnd x j
      ∧ recursiveSumAux rnd x j < 2 * ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ e₀) ∧
    (∀ k, P (recursiveSumAux rnd x k)) := by
  have hu_pos := unitRoundoff_pos p; have he_pos : (0 : ℝ) < (2 : ℝ) ^ e₀ := by positivity
  have hpu := two_pow_mul_unitRoundoff p
  have h12 : (2 : ℝ) ^ (p - 1) * unitRoundoff p = 1 / 2 := by
    have := hpu; rw [show (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) by
      exact_mod_cast two_pow_eq_two_mul_pred hp] at this; linarith
  have h_ind : ∀ j < min n (2 ^ (p - 1)), P (recursiveSumAux rnd x j) ∧
      x ⟨0, hn⟩ ≤ recursiveSumAux rnd x j ∧
      recursiveSumAux rnd x j < 2 * ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ e₀ := fun j ↦ by
    induction j with
    | zero =>
      intro _; rw [recursiveSumAux_zero, dite_eq_left (by omega : 0 < n)]
      rw [zpow_add₀ (by norm_num), zpow_one, mul_comm ((2 : ℝ) ^ e₀) 2] at hx0_lt
      exact ⟨hPx ⟨0, hn⟩, le_rfl, by simpa using hx0_lt⟩
    | succ j ih =>
      intro hj1; obtain ⟨hPs, hs_ge, hs_lt⟩ := ih (by omega)
      obtain ⟨hn_j1, hp_j1⟩ := lt_min_iff.mp hj1
      have hx_j1_bd : x ⟨j + 1, hn_j1⟩ ≤
          2 * (1 - ((j + 2 : ℕ) : ℝ) * unitRoundoff p) * (2 : ℝ) ^ e₀ := by
        by_cases hge : (2 : ℝ) ^ e₀ ≤ x ⟨j + 1, hn_j1⟩
        · exact (strictAnti_prefix_bound hp hn e₀ x hx_flt hx_dec hx0_lt hn_j1 hge).2
        · have := h12 ▸ mul_le_mul_of_nonneg_right
            (by exact_mod_cast (by omega : j + 2 ≤ 2 ^ (p - 1)) :
              ((j + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (p - 1)) hu_pos.le
          nlinarith [not_le.mp hge]
      let B : ℝ := 2 * ((j + 2 : ℕ) : ℝ) * (2 : ℝ) ^ e₀
      have hsum : recursiveSumAux rnd x j + x ⟨j + 1, hn_j1⟩ < B * (1 - unitRoundoff p) := by
        linarith [show 2 * ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ e₀ + 2 * (1 - ((j + 2 : ℕ) : ℝ) *
          unitRoundoff p) * (2 : ℝ) ^ e₀ = B * (1 - unitRoundoff p) by dsimp [B]; push_cast; ring]
      have hmul_lt : (1 + unitRoundoff p) * (recursiveSumAux rnd x j + x ⟨j + 1, hn_j1⟩) < B := by
        have := mul_lt_mul_of_pos_left hsum (by linarith : 0 < 1 + unitRoundoff p)
        linarith [show 0 ≤ unitRoundoff p ^ 2 * B by positivity, show (1 + unitRoundoff p) *
          (B * (1 - unitRoundoff p)) = B - unitRoundoff p ^ 2 * B by ring]
      obtain ⟨hP_next, hrnd_le⟩ := hP_step hPs (hPx ⟨j + 1, hn_j1⟩)
        (le_trans (hx_pos ⟨0, hn⟩).le hs_ge) (hx_pos _).le (le_trans hmul_lt.le (by
          dsimp [B]; nlinarith [show ((j + 2 : ℕ) : ℝ) ≤ n by exact_mod_cast hn_j1]))
      rw [recursiveSumAux_succ, dite_eq_left hn_j1]
      exact ⟨hP_next, le_trans hs_ge ((h_fix _ hPs).symm.trans_le
        (hrnd_mono (le_add_of_nonneg_right (hx_pos _).le))), lt_of_le_of_lt hrnd_le hmul_lt⟩
  have h_tail : P (recursiveSumAux rnd x (n - 1)) := by
    by_cases hsmall : n - 1 < min n (2 ^ (p - 1))
    · exact (h_ind (n - 1) hsmall).1
    · have h1p : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow; have hpow := two_pow_eq_two_mul_pred hp
      let j : ℕ := 2 ^ (p - 1) - 1; obtain ⟨hPs, hs_ge, hs_lt⟩ := h_ind j (by omega)
      have hn_j1 : j + 1 < n := by omega
      have hx_last_lt : x ⟨j + 1, hn_j1⟩ < (2 : ℝ) ^ e₀ := lt_of_not_ge fun hge ↦
        absurd (strictAnti_prefix_bound hp hn e₀ x hx_flt hx_dec hx0_lt hn_j1 hge).1 (by omega)
      have hx_last := isBinaryFloat_lt_zpow_bound hp (hx_flt ⟨j + 1, hn_j1⟩) hx_last_lt
      have hpow2 : (2 : ℝ) ^ p = 2 * ((j + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 ^ p = 2 * (j + 1))
      have hn_r : 2 * (n : ℝ) = (2 : ℝ) ^ p + 2 := by exact_mod_cast (by omega : 2 * n = 2 ^ p + 2)
      have hsum_le : recursiveSumAux rnd x j + x ⟨j + 1, hn_j1⟩ ≤
          ((2 : ℝ) ^ p + 1 - unitRoundoff p) * (2 : ℝ) ^ e₀ := by
        have h1 : recursiveSumAux rnd x j ≤ (2 : ℝ) ^ p * (2 : ℝ) ^ e₀ := by
          rw [hpow2]; exact hs_lt.le
        linarith
      have hbd : (1 + unitRoundoff p) * (recursiveSumAux rnd x j + x ⟨j + 1, hn_j1⟩) ≤
          2 * (n : ℝ) * (2 : ℝ) ^ e₀ := by
        calc (1 + unitRoundoff p) * (recursiveSumAux rnd x j + x ⟨j + 1, hn_j1⟩)
            ≤ (1 + unitRoundoff p) * (((2 : ℝ) ^ p + 1 - unitRoundoff p) * (2 : ℝ) ^ e₀) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = ((2 : ℝ) ^ p + 2 - unitRoundoff p ^ 2) * (2 : ℝ) ^ e₀ := by
              linear_combination (2 : ℝ) ^ e₀ * hpu
          _ ≤ 2 * (n : ℝ) * (2 : ℝ) ^ e₀ := by
              rw [hn_r]
              exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (unitRoundoff p)]) he_pos.le
      rw [show n - 1 = j + 1 by omega, recursiveSumAux_succ, dite_eq_left hn_j1]
      exact (hP_step hPs (hPx ⟨j + 1, hn_j1⟩)
        (le_trans (hx_pos ⟨0, hn⟩).le hs_ge) (hx_pos _).le hbd).1
  have hconst : ∀ m, n - 1 ≤ m → recursiveSumAux rnd x m = recursiveSumAux rnd x (n - 1) :=
    Nat.le_induction rfl fun m _ ih ↦ by
      rw [recursiveSumAux_succ, dite_eq_right (by omega : ¬(m + 1 < n))]; exact ih
  exact ⟨h_ind, fun k ↦ if hkn : k < n then if hs : k < min n (2 ^ (p - 1)) then (h_ind k hs).1
    else (show k = n - 1 by omega) ▸ h_tail else (hconst k (by omega)) ▸ h_tail⟩
private lemma repaired_format_partial_sums {fmt : BinaryFormat} (hexp : 2 ≤ fmt.expBits) {n : ℕ}
    (hn : 1 ≤ n) (x : Fin n → ℝ) (hx_flt : ∀ i, IsFiniteBinaryFloat fmt (x i))
    (hx_pos : ∀ i, 0 < x i) (hx_dec : ∀ i j : Fin n, i < j → x j < x i) (hk2 : ∀ k : Fin n,
      2 ≤ k.1 → (2 : ℝ) ^ (Nat.clog 2 k.1 - 1) * formatUlp fmt (x ⟨0, hn⟩) < x k)
    (hno_ovf : 2 * (n : ℝ) * (2 : ℝ) ^ formatExponent fmt (x ⟨0, hn⟩) ≤ largestFinite fmt) :
    n ≤ 2 ^ (fmt.precision - 1) + 1 ∧ (∀ j < min n (2 ^ (fmt.precision - 1)),
      IsFiniteBinaryFloat fmt (recursiveSumAux (formatRound fmt) x j) ∧ x ⟨0, hn⟩ ≤
        recursiveSumAux (formatRound fmt) x j ∧ recursiveSumAux (formatRound fmt) x j <
        2 * ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ formatExponent fmt (x ⟨0, hn⟩)) ∧
    (∀ k, IsFiniteBinaryFloat fmt (recursiveSumAux (formatRound fmt) x k)) := by
  let e₀ : ℤ := formatExponent fmt (x ⟨0, hn⟩)
  have hx_bin := fun i ↦ isBinaryFloat_of_isFiniteBinaryFloat (hx_flt i)
  have hx0_lt : x ⟨0, hn⟩ < (2 : ℝ) ^ (e₀ + 1) := by
    by_cases hsub : |x ⟨0, hn⟩| < smallestNormal fmt
    · rw [show e₀ = fmt.minNormalExponent from formatExponent_of_lt_smallestNormal hsub]
      exact (le_abs_self _).trans_lt (hsub.trans ((smallestNormal_def fmt).symm ▸
        zpow_lt_zpow_right₀ (by norm_num) (by omega)))
    · rw [show e₀ = binadeExponent (x ⟨0, hn⟩) from formatExponent_of_smallestNormal_le
        (not_lt.mp hsub)]
      conv_lhs => rw [← abs_of_pos (hx_pos ⟨0, hn⟩)]
      exact abs_lt_zpow_binadeExponent_add_one (hx_pos ⟨0, hn⟩).ne'
  have hulp0 := zpow_formatExponent_eq_ulp (fmt := fmt) (hx_pos ⟨0, hn⟩).ne'
  have hn_le := repaired_length_le fmt.one_le_precision hn e₀ x hx_bin hx_dec hx0_lt
    (fun k hk ↦ by rw [show e₀ = formatExponent fmt (x ⟨0, hn⟩) from rfl, hulp0]; exact hk2 k hk)
  refine ⟨hn_le, repaired_partial_sum_bounds fmt.one_le_precision hn e₀ x hx_bin hx_pos hx_dec
    hx0_lt hn_le (formatRound fmt) (IsFiniteBinaryFloat fmt) hx_flt (formatRound_mono fmt)
    (fun _ ha ↦ formatRound_eq_self_of_isFiniteBinaryFloat ha) fun {a b} ha hb ha0 hb0 hbd ↦ by
      have hr := (isFloatRound_rnBinade fmt.precision (a + b)).abs_le
      rw [abs_of_nonneg (add_nonneg ha0 hb0)] at hr
      exact ⟨isFiniteBinaryFloat_formatRound hexp (le_trans hr (le_trans hbd hno_ovf)),
        formatRound_add_le_one_add_unitRoundoff_mul ha hb ha0 hb0⟩⟩
private lemma not_hasTotalStagnation_of_step_lt {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ)
    (hx_dec : ∀ i j : Fin n, i < j → x j < x i) (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ)
    (h_acc : ∀ i : Fin (n - 1), x ⟨0, hn⟩ ≤ recursiveSumAux rnd x i.1 ∧
      recursiveSumAux rnd x i.1 < rnd (recursiveSumAux rnd x i.1 + x ⟨i.1 + 1, by omega⟩)) :
    ¬ HasTotalStagnation rnd ubits x := by
  rw [hasTotalStagnation_iff_exists]; rintro ⟨i, hstep⟩; rw [isTotalAbsorptionStep_iff] at hstep
  obtain ⟨hge, hlt⟩ := h_acc i
  have := lt_of_lt_of_le (hx_dec ⟨0, hn⟩ ⟨i.1 + 1, by omega⟩ (by simp)) hge
  rcases hstep.2 with h | h <;> linarith
private lemma counterexample_vec_props {p : ℕ} (hp : 4 ≤ p) (c : ℝ) (hc1 : 1 ≤ c) (hc3 : c ≤ 3)
    (hc_bin : IsBinaryFloat p (c * machineEps p)) :
    let u := machineEps p; let x : Fin 4 → ℝ := ![2 - u, 2 - 2 * u, 2 - 3 * u, c * u]
    (∀ i, IsBinaryFloat p (x i)) ∧ (∀ i, 0 < x i) ∧ (∀ i j : Fin 4, i < j → x j < x i) ∧
      binadeUlp p (x 0) = u ∧ u ≤ 1 / 8 := by
  intro u x; have hu_pos : 0 < u := machineEps_pos p; have hp1 : 1 ≤ p := by omega
  have hu_le : u ≤ 1 / 8 := le_trans (machineEps_def p ▸ zpow_le_zpow_right₀ (by norm_num)
    (by omega : 1 - (p : ℤ) ≤ -3)) (by norm_num)
  have hpow4 : 4 ≤ 2 ^ (p - 1) :=
    (by norm_num : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
  have hx_flt : ∀ i, IsBinaryFloat p (x i) := fun i ↦ by
    fin_cases i
    · simpa [x] using two_sub_mul_machineEps_isBinaryFloat hp1 1 le_rfl (by omega)
    · simpa [x] using two_sub_mul_machineEps_isBinaryFloat hp1 2 (by omega) (by omega)
    · simpa [x] using two_sub_mul_machineEps_isBinaryFloat hp1 3 (by omega) (by omega)
    · exact hc_bin
  refine ⟨hx_flt, fun i ↦ by fin_cases i <;> dsimp [x] <;> nlinarith, fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> dsimp [x] <;> nlinarith,
    by rw [binadeUlp_of_bounds p 0 (by dsimp [x]; norm_num; linarith)
      (by dsimp [x]; norm_num; linarith), zpow_zero, one_mul], hu_le⟩
private lemma counterexample_vec_isFinite {fmt : BinaryFormat} (hprec : 4 ≤ fmt.precision)
    (hmin : fmt.minNormalExponent ≤ -(fmt.precision : ℤ) - 1) (hmax : 3 ≤ fmt.maxNormalExponent)
    (c : ℝ) (hc_bin : IsBinaryFloat fmt.precision (c * machineEps fmt.precision)) (hc1 : 1 ≤ c)
    (hc3 : c ≤ 3) : let u := machineEps fmt.precision
    let x : Fin 4 → ℝ := ![2 - u, 2 - 2 * u, 2 - 3 * u, c * u]
    (∀ i, IsFiniteBinaryFloat fmt (x i)) ∧ (∀ i, 0 < x i) ∧ (∀ i j : Fin 4, i < j → x j < x i) ∧
      smallestNormal fmt ≤ |x 0| ∧ formatExponent fmt (x 0) = 0 ∧ formatUlp fmt (x 0) = u ∧
      8 ≤ largestFinite fmt ∧ u ≤ 1 / 8 ∧ smallestNormal fmt ≤ u := by
  intro u x; have hu_pos : 0 < u := machineEps_pos fmt.precision
  obtain ⟨hx_bin, hx_pos, hx_dec, hx0_ulp, hu_le⟩ :=
    counterexample_vec_props hprec c hc1 hc3 hc_bin
  have hsn_le_u : smallestNormal fmt ≤ u := by
    dsimp [u]
    rw [smallestNormal_def, machineEps_def]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h8_lf : 8 ≤ largestFinite fmt := by
    have hfb : 3 ≤ fmt.fracBits := by rw [BinaryFormat.precision_def] at hprec; omega
    have hm : (15 / 8 : ℝ) ≤ 2 - (2 : ℝ) ^ (-(fmt.fracBits : ℤ)) := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : -(fmt.fracBits : ℤ) ≤ -3)
      norm_num at this ⊢; linarith
    rw [largestFinite_def]
    exact le_trans (by norm_num) (mul_le_mul hm ((by norm_num : (8 : ℝ) = (2 : ℝ) ^ (3 : ℤ)) ▸
      zpow_le_zpow_right₀ (by norm_num) hmax) (by norm_num) (by linarith))
  have hx0_norm : smallestNormal fmt ≤ |x 0| := by rw [abs_of_pos (hx_pos 0)]; dsimp [x]; linarith
  have hx0_exp : binadeExponent (x 0) = 0 := (binadeExponent_eq_iff (hx_pos 0).ne').mpr
    (by rw [abs_of_pos (hx_pos 0)]; dsimp [x]; exact ⟨by linarith, by linarith⟩)
  exact ⟨fun i ↦ isFiniteBinaryFloat_of_bounds (hx_bin i)
      (by rw [abs_of_pos (hx_pos i)]; fin_cases i <;> dsimp [x] <;> nlinarith)
      (by rw [abs_of_pos (hx_pos i)]; fin_cases i <;> dsimp [x] <;> nlinarith),
    hx_pos, hx_dec, hx0_norm, by rw [formatExponent_of_smallestNormal_le hx0_norm, hx0_exp],
    by rw [formatUlp_of_smallestNormal_le hx0_norm, hx0_ulp], h8_lf, hu_le, hsn_le_u⟩

/-- Counterexample to the unguarded `k = 2 .. n - 1` index range on the binary grid. -/
theorem prp_decsum_nostag_index_bug_binade {p : ℕ} (hp : 1 ≤ p) :
    ∃ (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ), (∀ i, IsBinaryFloat p (x i)) ∧
      (∀ i, 0 < x i) ∧ (∀ i j : Fin n, i < j → x j < x i) ∧
      (∀ k : Fin n, 2 ≤ k.1 → (k.1 : ℝ) * binadeUlp p (x ⟨0, by omega⟩) / 2 < x k) ∧
      HasTotalStagnation (rnBinade p) (binadePreservedBits p) x := by
  let x : Fin 2 → ℝ := ![1, (2 : ℝ) ^ (-(p : ℤ) - 2)]
  have hlt : (2 : ℝ) ^ (-(p : ℤ) - 2) < binadeUlp p 1 / 2 := by
    rw [binadeUlp_one, machineEps_def, div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ (by norm_num)]
    exact zpow_lt_zpow_right₀ (by norm_num) (by omega)
  have habs := totalAbsorption_binade_of_lt_half_ulp hp (isBinaryFloat_one hp) one_pos
    (by positivity) hlt
  refine ⟨2, le_rfl, x,
    (by intro i; fin_cases i; exacts [isBinaryFloat_one hp, isBinaryFloat_zpow_two hp _]),
    (by intro i; fin_cases i; exacts [one_pos, zpow_pos (by norm_num) _]),
    (by intro i j hij; fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide))
        dsimp [x]; rw [← zpow_zero (2 : ℝ)]; exact zpow_lt_zpow_right₀ (by norm_num) (by omega)),
    fun _ hk ↦ by omega, (hasTotalStagnation_iff_exists _ _ _).mpr ⟨⟨0, by omega⟩,
      (isTotalAbsorptionStep_iff _ _ _ _).mpr ⟨by simpa [recursiveSumAux_zero, x] using habs.1,
        Or.inl (by simpa [recursiveSumAux_zero, x] using habs.2)⟩⟩⟩

/-- Concrete IEEE-754 `binary32` counterexample to the unguarded `k = 2 .. n - 1` index range. -/
theorem prp_decsum_nostag_index_bug_binary32 :
    ∃ (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ), (∀ i, IsFiniteBinaryFloat binary32Format (x i)) ∧
      (∀ i, 0 < x i) ∧ (∀ i j : Fin n, i < j → x j < x i) ∧ (∀ k : Fin n, 2 ≤ k.1 →
        (k.1 : ℝ) * formatUlp binary32Format (x ⟨0, by omega⟩) / 2 < x k) ∧
      HasTotalStagnation (formatRound binary32Format) (formatPreservedBits binary32Format) x := by
  let x : Fin 2 → ℝ := ![1, (2 : ℝ) ^ (-26 : ℤ)]
  have hexp32 : 2 ≤ binary32Format.expBits := by rw [binary32Format_def]; norm_num
  have hnorm1 : smallestNormal binary32Format ≤ (2 : ℝ) ^ (-26 : ℤ) := by
    rw [smallestNormal_def, binary32Format_def, BinaryFormat.minNormalExponent_def]; norm_num
  have hx1 := isFiniteBinaryFloat_of_bounds (isBinaryFloat_zpow_two
    binary32Format.one_le_precision (-26)) (by rwa [abs_of_pos (by positivity)])
    (le_trans (by norm_num) (one_le_largestFinite hexp32))
  have hlt : (2 : ℝ) ^ (-26 : ℤ) < formatUlp binary32Format 1 / 2 := by
    rw [formatUlp_of_smallestNormal_le (by
      rw [smallestNormal_def, binary32Format_params.2.2.1]; norm_num),
      binadeUlp_one, machineEps_def, binary32Format_params.1]; norm_num
  have habs := totalAbsorption_formatPreservedBits_of_lt_half_ulp
    (isFiniteBinaryFloat_one hexp32) one_pos hnorm1 hlt
  refine ⟨2, le_rfl, x, (by intro i; fin_cases i; exacts [isFiniteBinaryFloat_one hexp32, hx1]),
    (by intro i; fin_cases i; exacts [one_pos, zpow_pos (by norm_num) _]),
    (by intro i j hij; fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide))
        dsimp [x]; norm_num), fun _ hk ↦ by omega, (hasTotalStagnation_iff_exists _ _ _).mpr
      ⟨⟨0, by omega⟩, (isTotalAbsorptionStep_iff _ _ _ _).mpr
        ⟨by simpa [recursiveSumAux_zero, x] using habs.1,
         Or.inl (by simpa [recursiveSumAux_zero, x] using habs.2)⟩⟩⟩

/-- Refutation of `ulp(k * x) ≤ k * ulp(x)` at `k = 3` for every precision `p ≥ 2`. -/
theorem exists_ulp_mul_gt_mul_ulp {p : ℕ} (hp : 2 ≤ p) :
    ∃ x : ℝ, IsBinaryFloat p x ∧ 0 < x ∧
      binadeUlp p (3 * x) = 4 * binadeUlp p x ∧ 3 * binadeUlp p x < binadeUlp p (3 * x) := by
  let u : ℝ := machineEps p; let x : ℝ := 2 - u; have hu_pos : 0 < u := machineEps_pos p
  have hu_le : u ≤ 1 / 2 := le_trans (machineEps_def p ▸ zpow_le_zpow_right₀ (by norm_num)
    (by omega : 1 - (p : ℤ) ≤ -1)) (by norm_num)
  have hu_x : binadeUlp p x = u := by
    rw [binadeUlp_of_bounds p 0 (by dsimp [x]; norm_num; linarith)
      (by dsimp [x]; norm_num; linarith), zpow_zero, one_mul]
  have hu_3x : binadeUlp p (3 * x) = 4 * u := by
    rw [binadeUlp_of_bounds p 2 (by dsimp [x]; norm_num; linarith)
      (by dsimp [x]; norm_num; linarith)]; norm_num; rfl
  have hx_bin : IsBinaryFloat p x := by
    simpa [x, u] using
      two_sub_mul_machineEps_isBinaryFloat (p := p) (by omega) 1 le_rfl Nat.one_le_two_pow
  exact ⟨x, hx_bin, by linarith, by rw [hu_x, hu_3x], by rw [hu_x, hu_3x]; linarith⟩

private lemma counterexample2_stagnation_core {p : ℕ} (hp : 4 ≤ p) :
    let u := machineEps p; let x : Fin 4 → ℝ := ![2 - u, 2 - 2 * u, 2 - 3 * u, (7 / 4 : ℝ) * u]
    let s2 := rnBinade p (rnBinade p (x 0 + x 1) + x 2)
    (∀ i, IsBinaryFloat p (x i)) ∧ (∀ i, 0 < x i) ∧ (∀ i j : Fin 4, i < j → x j < x i) ∧
      (∀ k : Fin 4, 1 ≤ k.1 → (k.1 : ℝ) * binadeUlp p (x 0) / 2 < x k) ∧
      rnBinade p (x 0 + x 1) = 4 - 4 * u ∧ (4 ≤ s2 ∧ s2 ≤ 6 - 5 * u) ∧
      x 3 < binadeUlp p s2 / 2 := by
  intro u x s2; have hu_pos : 0 < u := machineEps_pos p; have hp1 : 1 ≤ p := by omega
  have hx3_bin : IsBinaryFloat p ((7 / 4 : ℝ) * u) := by
    simpa [u, show (7 / 4 : ℝ) = (7 : ℝ) * (2 : ℝ) ^ (-(2 : ℕ) : ℤ) by norm_num] using
      dyadic_machineEps_isBinaryFloat hp 7 2 (by norm_num) (by norm_num)
  obtain ⟨hx_flt, hx_pos, hx_dec, hx0_ulp, hu_le⟩ :=
    counterexample_vec_props hp (7 / 4 : ℝ) (by norm_num) (by norm_num) hx3_bin
  have hk_bd : ∀ k : Fin 4, 1 ≤ k.1 → (k.1 : ℝ) * binadeUlp p (x 0) / 2 < x k := fun k hk ↦ by
    rw [hx0_ulp]; fin_cases k <;> dsimp [x] at hk ⊢ <;> first | omega | linarith
  have hs01 : x 0 + x 1 = 4 - 3 * u := by simp [x]; ring
  have hulp01 : binadeUlp p (x 0 + x 1) = 2 * u := by rw [binadeUlp_of_bounds p 1
    (by rw [hs01]; norm_num; linarith) (by rw [hs01]; norm_num; linarith), zpow_one]
  have h2u : (2 : ℝ) ^ p * (2 * u) = 4 := by
    rw [show u = machineEps p from rfl, machineEps_eq_two_mul_unitRoundoff]
    linear_combination 4 * two_pow_mul_unitRoundoff p
  have hrnd1 : rnBinade p (x 0 + x 1) = 4 - 4 * u := by
    have hdiv : (x 0 + x 1) / binadeUlp p (x 0 + x 1) = ((2 ^ p - 2 : ℤ) : ℝ) + 1 / 2 := by
      rw [hulp01, hs01, div_eq_iff (by linarith)]; push_cast; linear_combination -h2u
    have heven : Even ((2 ^ p : ℤ) - 2) := ⟨(2 : ℤ) ^ (p - 1) - 1, by rw [show (2 : ℤ) ^ p =
      2 * (2 : ℤ) ^ (p - 1) by exact_mod_cast two_pow_eq_two_mul_pred hp1]; ring⟩
    rw [rnBinade_of_ne_zero p (by linarith), hdiv, roundEven_add_half_of_even heven, hulp01]
    push_cast; linear_combination h2u
  have hs12 : rnBinade p (x 0 + x 1) + x 2 = 6 - 7 * u := by rw [hrnd1]; simp [x]; ring
  have hs2_lo : 4 ≤ s2 := (by rw [rnBinade_zpow_two hp1 2]; norm_num : (4 : ℝ) =
    rnBinade p ((2 : ℝ) ^ (2 : ℤ))).trans_le (rnBinade_mono hp1 (by rw [hs12]; norm_num; linarith))
  have hs2_hi : s2 ≤ 6 - 5 * u := by
    have herr := (abs_sub_le_iff.mp (abs_rnBinade_sub_le_half_ulp p (6 - 7 * u))).1
    rw [binadeUlp_of_bounds p 2 (by norm_num; linarith) (by norm_num; linarith)] at herr
    norm_num at herr; dsimp [s2]; rw [hs12]; linarith
  exact ⟨hx_flt, hx_pos, hx_dec, hk_bd, hrnd1, ⟨hs2_lo, hs2_hi⟩, by
    rw [binadeUlp_of_bounds p 2 (by norm_num; linarith) (by norm_num; linarith)]
    norm_num [x]; linarith⟩

/-- Counterexample to `x_k > k * ulp(x_0) / 2` across all precisions `p ≥ 4`. -/
theorem prp_decsum_nostag_disproof_binade {p : ℕ} (hp : 4 ≤ p) :
    ∃ x : Fin 4 → ℝ, (∀ i, IsBinaryFloat p (x i)) ∧ (∀ i, 0 < x i) ∧
      (∀ i j : Fin 4, i < j → x j < x i) ∧
      (∀ k : Fin 4, 1 ≤ k.1 → (k.1 : ℝ) * binadeUlp p (x 0) / 2 < x k) ∧
      HasTotalStagnation (rnBinade p) (binadePreservedBits p) x := by
  let u : ℝ := machineEps p; let x : Fin 4 → ℝ := ![2 - u, 2 - 2 * u, 2 - 3 * u, (7 / 4 : ℝ) * u]
  obtain ⟨hx_flt, hx_pos, hx_dec, hk_bd, _, ⟨hs2_lo, _⟩, hlt3⟩ :=
    counterexample2_stagnation_core hp
  have hs2_eq : recursiveSumAux (rnBinade p) x 2 = rnBinade p (rnBinade p (x 0 + x 1) + x 2) := by
    simp [recursiveSumAux_succ, recursiveSumAux_zero]
  have hs2_flt := isBinaryFloat_recursiveSumAux (by omega) x hx_flt 2; rw [hs2_eq] at hs2_flt
  have habs := totalAbsorption_binade_of_lt_half_ulp (by omega) hs2_flt (by linarith)
    (hx_pos 3) hlt3
  refine ⟨x, hx_flt, hx_pos, hx_dec, hk_bd, (hasTotalStagnation_iff_exists _ _ _).mpr ?_⟩
  refine ⟨⟨2, by omega⟩, (isTotalAbsorptionStep_iff _ _ _ _).mpr ?_⟩
  exact ⟨by rw [hs2_eq, show x ⟨3, by omega⟩ = x 3 from rfl]; exact habs.1,
    Or.inl (by rw [hs2_eq, show x ⟨3, by omega⟩ = x 3 from rfl]; exact habs.2)⟩

/-- Finite-format counterexample of length four showing total stagnation without overflow for every
IEEE-754 format satisfying `2 ≤ expBits`, `4 ≤ precision`, and the exponent bounds. -/
theorem prp_decsum_nostag_disproof_format {fmt : BinaryFormat} (hexp : 2 ≤ fmt.expBits)
    (hprec : 4 ≤ fmt.precision) (hmin : fmt.minNormalExponent ≤ -(fmt.precision : ℤ) - 1)
    (hmax : 3 ≤ fmt.maxNormalExponent) : ∃ x : Fin 4 → ℝ, (∀ i, IsFiniteBinaryFloat fmt (x i)) ∧
      (∀ i, 0 < x i) ∧ (∀ i j : Fin 4, i < j → x j < x i) ∧
      (∀ k : Fin 4, 1 ≤ k.1 → (k.1 : ℝ) * formatUlp fmt (x 0) / 2 < x k) ∧
      (∀ k, IsFiniteBinaryFloat fmt (recursiveSumAux (formatRound fmt) x k)) ∧
      HasTotalStagnation (formatRound fmt) (formatPreservedBits fmt) x := by
  let u : ℝ := machineEps fmt.precision
  let x : Fin 4 → ℝ := ![2 - u, 2 - 2 * u, 2 - 3 * u, (7 / 4 : ℝ) * u]
  obtain ⟨hx_bin, _, _, hk_bin, hrnd1, ⟨hs2_lo, hs2_hi⟩, hlt3⟩ :=
    counterexample2_stagnation_core hprec
  obtain ⟨hx_flt, hx_pos, hx_dec, hx0_norm, _, _, h8_lf, hu_le, hsn_le_u⟩ :=
    counterexample_vec_isFinite hprec hmin hmax (7 / 4 : ℝ) (hx_bin 3) (by norm_num) (by norm_num)
  have hu_pos : 0 < u := machineEps_pos fmt.precision
  have hs1_def : recursiveSumAux (formatRound fmt) x 1 = formatRound fmt (x 0 + x 1) := by
    simp [recursiveSumAux_succ, recursiveSumAux_zero]
  have hs1_eq : recursiveSumAux (formatRound fmt) x 1 = 4 - 4 * u := hs1_def.trans <|
    (formatRound_of_smallestNormal_le (le_trans (by dsimp [x]; linarith)
      (le_abs_self _))).trans hrnd1
  have hs1_flt := hs1_def ▸ isFiniteBinaryFloat_formatRound hexp
    (by rw [hrnd1, abs_of_pos (by linarith)]; linarith)
  have hs2_def : recursiveSumAux (formatRound fmt) x 2 =
      formatRound fmt (recursiveSumAux (formatRound fmt) x 1 + x 2) := by
    rw [recursiveSumAux_succ, dite_eq_left (by omega : 1 + 1 < 4)]; rfl
  have hs2_eq : recursiveSumAux (formatRound fmt) x 2 =
      rnBinade fmt.precision (rnBinade fmt.precision (x 0 + x 1) + x 2) := hs2_def.trans <|
    (formatRound_of_smallestNormal_le (le_trans (by rw [hs1_eq]; dsimp [x]; linarith)
      (le_abs_self _))).trans (by rw [hs1_eq, ← hrnd1])
  have hs2_flt := hs2_def ▸ isFiniteBinaryFloat_formatRound hexp
    (by rw [hs1_eq, ← hrnd1, abs_of_pos (by linarith)]; linarith)
  have habs := totalAbsorption_formatPreservedBits_of_lt_half_ulp hs2_flt
    (by rw [hs2_eq]; linarith) (show smallestNormal fmt ≤ (7 / 4 : ℝ) * u by linarith) (by
      rw [formatUlp_of_smallestNormal_le (le_trans (by rw [hs2_eq]; linarith) (le_abs_self _)),
        hs2_eq]; exact hlt3)
  have hge3 : ∀ k, 3 ≤ k →
      recursiveSumAux (formatRound fmt) x k = recursiveSumAux (formatRound fmt) x 2 :=
    Nat.le_induction
      (by rw [recursiveSumAux_succ, dite_eq_left (by omega : 2 + 1 < 4)]; exact habs.2)
      fun m _ ih ↦ by rw [recursiveSumAux_succ, dite_eq_right (by omega : ¬(m + 1 < 4))]; exact ih
  refine ⟨x, hx_flt, hx_pos, hx_dec,
    fun k hk ↦ by rw [formatUlp_of_smallestNormal_le hx0_norm]; exact hk_bin k hk,
    fun k ↦ match k with
      | 0 => by rw [recursiveSumAux_zero, dite_eq_left (by omega : 0 < 4)]; exact hx_flt 0
      | 1 => hs1_flt | 2 => hs2_flt | m + 3 => hge3 (m + 3) (by omega) ▸ hs2_flt,
    (hasTotalStagnation_iff_exists _ _ _).mpr
      ⟨⟨2, by omega⟩, (isTotalAbsorptionStep_iff _ _ _ _).mpr
        ⟨by rw [show x ⟨2 + 1, by omega⟩ = (7 / 4 : ℝ) * u from rfl]; exact habs.1,
         Or.inl (by rw [show x ⟨2 + 1, by omega⟩ = (7 / 4 : ℝ) * u from rfl]; exact habs.2)⟩⟩⟩

/-- Specialization of `prp_decsum_nostag_disproof_format` to IEEE-754 `binary16`. -/
theorem prp_decsum_nostag_disproof_binary16 :
    ∃ x : Fin 4 → ℝ, (∀ i, IsFiniteBinaryFloat binary16Format (x i)) ∧ (∀ i, 0 < x i) ∧
      (∀ i j : Fin 4, i < j → x j < x i) ∧
      (∀ k : Fin 4, 1 ≤ k.1 → (k.1 : ℝ) * formatUlp binary16Format (x 0) / 2 < x k) ∧
      (∀ k, IsFiniteBinaryFloat binary16Format (recursiveSumAux (formatRound binary16Format) x k)) ∧
      HasTotalStagnation (formatRound binary16Format) (formatPreservedBits binary16Format) x :=
  prp_decsum_nostag_disproof_format (by rw [binary16Format_def]; norm_num)
    (by have := binary16Format_params; omega) (by have := binary16Format_params; omega)
    (by have := binary16Format_params; omega)

/-- Specialization of `prp_decsum_nostag_disproof_format` to IEEE-754 `binary32`. -/
theorem prp_decsum_nostag_disproof_binary32 :
    ∃ x : Fin 4 → ℝ, (∀ i, IsFiniteBinaryFloat binary32Format (x i)) ∧ (∀ i, 0 < x i) ∧
      (∀ i j : Fin 4, i < j → x j < x i) ∧
      (∀ k : Fin 4, 1 ≤ k.1 → (k.1 : ℝ) * formatUlp binary32Format (x 0) / 2 < x k) ∧
      (∀ k, IsFiniteBinaryFloat binary32Format (recursiveSumAux (formatRound binary32Format) x k)) ∧
      HasTotalStagnation (formatRound binary32Format) (formatPreservedBits binary32Format) x :=
  prp_decsum_nostag_disproof_format (by rw [binary32Format_def]; norm_num)
    (by have := binary32Format_params; omega) (by have := binary32Format_params; omega)
    (by have := binary32Format_params; omega)

/-- Specialization of `prp_decsum_nostag_disproof_format` to IEEE-754 `binary64`. -/
theorem prp_decsum_nostag_disproof_binary64 :
    ∃ x : Fin 4 → ℝ, (∀ i, IsFiniteBinaryFloat binary64Format (x i)) ∧ (∀ i, 0 < x i) ∧
      (∀ i j : Fin 4, i < j → x j < x i) ∧
      (∀ k : Fin 4, 1 ≤ k.1 → (k.1 : ℝ) * formatUlp binary64Format (x 0) / 2 < x k) ∧
      (∀ k, IsFiniteBinaryFloat binary64Format (recursiveSumAux (formatRound binary64Format) x k)) ∧
      HasTotalStagnation (formatRound binary64Format) (formatPreservedBits binary64Format) x :=
  prp_decsum_nostag_disproof_format (by rw [binary64Format_def]; norm_num)
    (by have := binary64Format_params; omega) (by have := binary64Format_params; omega)
    (by have := binary64Format_params; omega)

/-- Sharp repaired non-stagnation criterion on the unbounded precision-`p` binary grid (`1 ≤ p`). -/
theorem prp_decsum_nostag_repaired_binade {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) (x : Fin n → ℝ)
    (hx_flt : ∀ i, IsBinaryFloat p (x i)) (hx_pos : ∀ i, 0 < x i)
    (hx_dec : ∀ i j : Fin n, i < j → x j < x i)
    (hk1 : ∀ h1 : 1 < n, binadeUlp p (x ⟨0, hn⟩) / 2 < x ⟨1, h1⟩) (hk2 : ∀ k : Fin n, 2 ≤ k.1 →
      (2 : ℝ) ^ (Nat.clog 2 k.1 - 1) * binadeUlp p (x ⟨0, hn⟩) < x k) :
    ¬ HasTotalStagnation (rnBinade p) (binadePreservedBits p) x := by
  let e₀ : ℤ := binadeExponent (x ⟨0, hn⟩)
  have hx0_lt : x ⟨0, hn⟩ < (2 : ℝ) ^ (e₀ + 1) := (abs_of_pos (hx_pos ⟨0, hn⟩)) ▸
    abs_lt_zpow_binadeExponent_add_one (hx_pos ⟨0, hn⟩).ne'
  have hulp0 := (binadeUlp_of_ne_zero p (hx_pos ⟨0, hn⟩).ne').symm
  have hn_le := repaired_length_le hp hn e₀ x hx_flt hx_dec hx0_lt
    (fun k hk ↦ by rw [show e₀ = binadeExponent (x ⟨0, hn⟩) from rfl, hulp0]; exact hk2 k hk)
  obtain ⟨h_ind, _⟩ := repaired_partial_sum_bounds hp hn e₀ x hx_flt hx_pos hx_dec hx0_lt
    hn_le (rnBinade p) (IsBinaryFloat p) hx_flt (rnBinade_mono hp)
    (fun _ ha ↦ rnBinade_eq_self_of_isBinaryFloat hp ha) fun {a b} _ _ ha0 hb0 _ ↦
      ⟨isBinaryFloat_rnBinade hp _, by
        calc rnBinade p (a + b) ≤ |rnBinade p (a + b)| := le_abs_self _
          _ ≤ (1 + unitRoundoff p) * |a + b| := (isFloatRound_rnBinade p (a + b)).abs_le
          _ = (1 + unitRoundoff p) * (a + b) := by rw [abs_of_nonneg (add_nonneg ha0 hb0)]⟩
  refine not_hasTotalStagnation_of_step_lt hn x hx_dec
    (rnBinade p) (binadePreservedBits p) fun i ↦ ?_
  obtain ⟨hs_flt, hs_ge, hs_lt⟩ := h_ind i.1 (by omega : i.1 < min n (2 ^ (p - 1)))
  have hs_pos : 0 < recursiveSumAux (rnBinade p) x i.1 := lt_of_lt_of_le (hx_pos ⟨0, hn⟩) hs_ge
  refine ⟨hs_ge, lt_rnBinade_add_of_half_ulp_lt hp hs_flt hs_pos ?_⟩
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · simpa [hi0, show 0 < n by omega] using hk1 (by omega)
  · exact lt_of_le_of_lt (half_binadeUlp_le_clog_mul e₀ hulp0 hs_pos (by omega) hs_lt)
      (hk2 ⟨i.1 + 1, by omega⟩ (by dsimp; omega))

/-- Zero-overflow guarantee for the sharp repaired non-stagnation criterion in format `fmt`. -/
theorem repaired_format_no_overflow {fmt : BinaryFormat} (hexp : 2 ≤ fmt.expBits) {n : ℕ}
    (hn : 1 ≤ n) (x : Fin n → ℝ) (hx_flt : ∀ i, IsFiniteBinaryFloat fmt (x i))
    (hx_pos : ∀ i, 0 < x i) (hx_dec : ∀ i j : Fin n, i < j → x j < x i) (hk2 : ∀ k : Fin n,
      2 ≤ k.1 → (2 : ℝ) ^ (Nat.clog 2 k.1 - 1) * formatUlp fmt (x ⟨0, hn⟩) < x k)
    (hno_ovf : 2 * (n : ℝ) * (2 : ℝ) ^ formatExponent fmt (x ⟨0, hn⟩) ≤ largestFinite fmt) :
    ∀ k : ℕ, IsFiniteBinaryFloat fmt (recursiveSumAux (formatRound fmt) x k) :=
  (repaired_format_partial_sums hexp hn x hx_flt hx_pos hx_dec hk2 hno_ovf).2.2

/-- Sharp repaired non-stagnation criterion in any finite IEEE-754 format `fmt` (`2 ≤ fmt.expBits`)
under the no-overflow bound `2 * n * 2 ^ formatExponent fmt (x 0) ≤ largestFinite fmt`. -/
theorem prp_decsum_nostag_repaired_format {fmt : BinaryFormat} (hexp : 2 ≤ fmt.expBits) {n : ℕ}
    (hn : 1 ≤ n) (x : Fin n → ℝ) (hx_flt : ∀ i, IsFiniteBinaryFloat fmt (x i))
    (hx_pos : ∀ i, 0 < x i) (hx_dec : ∀ i j : Fin n, i < j → x j < x i)
    (hk1 : ∀ h1 : 1 < n, formatUlp fmt (x ⟨0, hn⟩) / 2 < x ⟨1, h1⟩) (hk2 : ∀ k : Fin n,
      2 ≤ k.1 → (2 : ℝ) ^ (Nat.clog 2 k.1 - 1) * formatUlp fmt (x ⟨0, hn⟩) < x k)
    (hno_ovf : 2 * (n : ℝ) * (2 : ℝ) ^ formatExponent fmt (x ⟨0, hn⟩) ≤ largestFinite fmt) :
    ¬ HasTotalStagnation (formatRound fmt) (formatPreservedBits fmt) x := by
  let e₀ : ℤ := formatExponent fmt (x ⟨0, hn⟩)
  have hulp0 := zpow_formatExponent_eq_ulp (fmt := fmt) (hx_pos ⟨0, hn⟩).ne'
  obtain ⟨hn_le, h_ind, _⟩ :=
    repaired_format_partial_sums hexp hn x hx_flt hx_pos hx_dec hk2 hno_ovf
  refine not_hasTotalStagnation_of_step_lt hn x hx_dec (formatRound fmt) (formatPreservedBits fmt)
    fun i ↦ ?_
  obtain ⟨hs_flt, hs_ge, hs_lt⟩ := h_ind i.1 (by omega : i.1 < min n (2 ^ (fmt.precision - 1)))
  have hs_pos : 0 < recursiveSumAux (formatRound fmt) x i.1 := lt_of_lt_of_le (hx_pos ⟨0, hn⟩) hs_ge
  refine ⟨hs_ge, lt_formatRound_add_of_half_ulp_lt hs_flt hs_pos ?_⟩
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · simpa [hi0, show 0 < n by omega] using hk1 (by omega)
  · by_cases hs_sub : |recursiveSumAux (formatRound fmt) x i.1| < smallestNormal fmt
    · rw [formatUlp_of_lt_smallestNormal hs_pos.ne' hs_sub]
      have hsn_x := smallestSubnormal_le_abs_of_isFiniteBinaryFloat (hx_flt ⟨i.1 + 1, by omega⟩)
        (hx_pos ⟨i.1 + 1, by omega⟩).ne'
      rw [abs_of_pos (hx_pos ⟨i.1 + 1, by omega⟩)] at hsn_x; linarith [smallestSubnormal_pos fmt]
    · rw [formatUlp_of_smallestNormal_le (not_lt.mp hs_sub)]
      exact lt_of_le_of_lt (half_binadeUlp_le_clog_mul e₀ hulp0 hs_pos (by omega) hs_lt)
        (hk2 ⟨i.1 + 1, by omega⟩ (by dsimp; omega))

/-- Linear repaired non-stagnation corollary on the unbounded binary grid (`1 ≤ p`). -/
theorem prp_decsum_nostag_linear_binade {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) (x : Fin n → ℝ)
    (hx_flt : ∀ i, IsBinaryFloat p (x i)) (hx_pos : ∀ i, 0 < x i)
    (hx_dec : ∀ i j : Fin n, i < j → x j < x i)
    (hk1 : ∀ h1 : 1 < n, binadeUlp p (x ⟨0, hn⟩) / 2 < x ⟨1, h1⟩)
    (hk2 : ∀ k : Fin n, 2 ≤ k.1 → (k.1 : ℝ) * binadeUlp p (x ⟨0, hn⟩) < x k) :
    ¬ HasTotalStagnation (rnBinade p) (binadePreservedBits p) x :=
  prp_decsum_nostag_repaired_binade hp hn x hx_flt hx_pos hx_dec hk1 fun k hk ↦ lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (by
      have hclog : 2 ^ (Nat.clog 2 k.1 - 1) ≤ k.1 :=
        (Nat.pow_pred_clog_lt_self (b := 2) (by omega : 1 < k.1)).le
      exact_mod_cast hclog) (binadeUlp_pos p (hx_pos ⟨0, hn⟩).ne').le) (hk2 k hk)

/-- Linear repaired non-stagnation corollary in any finite IEEE-754 format `fmt`. -/
theorem prp_decsum_nostag_linear_format {fmt : BinaryFormat} (hexp : 2 ≤ fmt.expBits) {n : ℕ}
    (hn : 1 ≤ n) (x : Fin n → ℝ) (hx_flt : ∀ i, IsFiniteBinaryFloat fmt (x i))
    (hx_pos : ∀ i, 0 < x i) (hx_dec : ∀ i j : Fin n, i < j → x j < x i)
    (hk1 : ∀ h1 : 1 < n, formatUlp fmt (x ⟨0, hn⟩) / 2 < x ⟨1, h1⟩)
    (hk2 : ∀ k : Fin n, 2 ≤ k.1 → (k.1 : ℝ) * formatUlp fmt (x ⟨0, hn⟩) < x k)
    (hno_ovf : 2 * (n : ℝ) * (2 : ℝ) ^ formatExponent fmt (x ⟨0, hn⟩) ≤ largestFinite fmt) :
    ¬ HasTotalStagnation (formatRound fmt) (formatPreservedBits fmt) x :=
  prp_decsum_nostag_repaired_format hexp hn x hx_flt hx_pos hx_dec hk1 (fun k hk ↦ lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (by
      have hclog : 2 ^ (Nat.clog 2 k.1 - 1) ≤ k.1 :=
        (Nat.pow_pred_clog_lt_self (b := 2) (by omega : 1 < k.1)).le
      exact_mod_cast hclog) (formatUlp_pos fmt (hx_pos ⟨0, hn⟩).ne').le) (hk2 k hk)) hno_ovf

/-- Generic length-four non-vacuity and sharpness witness in any IEEE-754 format satisfying
`2 ≤ expBits`, `4 ≤ precision`, and the exponent bounds. -/
theorem prp_decsum_nostag_repaired_nonvacuous_format {fmt : BinaryFormat} (hexp : 2 ≤ fmt.expBits)
    (hprec : 4 ≤ fmt.precision) (hmin : fmt.minNormalExponent ≤ -(fmt.precision : ℤ) - 1)
    (hmax : 3 ≤ fmt.maxNormalExponent) : ∃ x : Fin 4 → ℝ, (∀ i, IsFiniteBinaryFloat fmt (x i)) ∧
      (∀ i, 0 < x i) ∧ (∀ i j : Fin 4, i < j → x j < x i) ∧ formatUlp fmt (x 0) / 2 < x 1 ∧
      (∀ k : Fin 4, 2 ≤ k.1 → (2 : ℝ) ^ (Nat.clog 2 k.1 - 1) * formatUlp fmt (x 0) < x k) ∧
      2 * (4 : ℝ) * (2 : ℝ) ^ formatExponent fmt (x 0) ≤ largestFinite fmt ∧
      ¬ HasTotalStagnation (formatRound fmt) (formatPreservedBits fmt) x := by
  let u : ℝ := machineEps fmt.precision
  let x : Fin 4 → ℝ := ![2 - u, 2 - 2 * u, 2 - 3 * u, (5 / 2 : ℝ) * u]
  have hc_bin : IsBinaryFloat fmt.precision ((5 / 2 : ℝ) * u) := by
    simpa [u, show (5 / 2 : ℝ) = (5 : ℝ) * (2 : ℝ) ^ (-(1 : ℕ) : ℤ) by norm_num] using
      dyadic_machineEps_isBinaryFloat hprec 5 1 (by norm_num) (by norm_num)
  obtain ⟨hx_flt, hx_pos, hx_dec, _, hx0_fexp, hx0_ulp, h8_lf, hu_le, _⟩ :=
    counterexample_vec_isFinite hprec hmin hmax (5 / 2 : ℝ) hc_bin (by norm_num) (by norm_num)
  have hu_pos : 0 < u := machineEps_pos fmt.precision
  have hk1 : formatUlp fmt (x 0) / 2 < x 1 := by rw [hx0_ulp]; simp [x]; linarith
  have hk2 : ∀ k : Fin 4, 2 ≤ k.1 →
      (2 : ℝ) ^ (Nat.clog 2 k.1 - 1) * formatUlp fmt (x 0) < x k := fun k hk ↦ by
    rw [hx0_ulp]; fin_cases k <;> (try (dsimp at hk; omega)) <;>
      simp [x, show Nat.clog 2 2 - 1 = 0 by decide, show Nat.clog 2 3 - 1 = 1 by decide] <;>
      linarith
  have hno_ovf : 2 * (4 : ℝ) * (2 : ℝ) ^ formatExponent fmt (x 0) ≤ largestFinite fmt := by
    rw [hx0_fexp, zpow_zero]; linarith
  exact ⟨x, hx_flt, hx_pos, hx_dec, hk1, hk2, hno_ovf, prp_decsum_nostag_repaired_format
    hexp (by omega) x hx_flt hx_pos hx_dec (fun _ ↦ hk1) hk2 hno_ovf⟩

/-- Non-vacuity witness for the sharp repaired criterion in `binary16` and `binary32`. -/
theorem prp_decsum_nostag_repaired_nonvacuous :
    (∃ x : Fin 4 → ℝ, (∀ i, IsFiniteBinaryFloat binary16Format (x i)) ∧ (∀ i, 0 < x i) ∧
      (∀ i j : Fin 4, i < j → x j < x i) ∧ formatUlp binary16Format (x 0) / 2 < x 1 ∧
      (∀ k : Fin 4, 2 ≤ k.1 →
        (2 : ℝ) ^ (Nat.clog 2 k.1 - 1) * formatUlp binary16Format (x 0) < x k) ∧
      2 * (4 : ℝ) * (2 : ℝ) ^ formatExponent binary16Format (x 0) ≤ largestFinite binary16Format ∧
      ¬ HasTotalStagnation (formatRound binary16Format) (formatPreservedBits binary16Format) x) ∧
    (∃ x : Fin 4 → ℝ, (∀ i, IsFiniteBinaryFloat binary32Format (x i)) ∧ (∀ i, 0 < x i) ∧
      (∀ i j : Fin 4, i < j → x j < x i) ∧ formatUlp binary32Format (x 0) / 2 < x 1 ∧
      (∀ k : Fin 4, 2 ≤ k.1 →
        (2 : ℝ) ^ (Nat.clog 2 k.1 - 1) * formatUlp binary32Format (x 0) < x k) ∧
      2 * (4 : ℝ) * (2 : ℝ) ^ formatExponent binary32Format (x 0) ≤ largestFinite binary32Format ∧
      ¬ HasTotalStagnation (formatRound binary32Format) (formatPreservedBits binary32Format) x) :=
  ⟨prp_decsum_nostag_repaired_nonvacuous_format (by rw [binary16Format_def]; norm_num)
    (by have := binary16Format_params; omega) (by have := binary16Format_params; omega)
    (by have := binary16Format_params; omega),
   prp_decsum_nostag_repaired_nonvacuous_format (by rw [binary32Format_def]; norm_num)
    (by have := binary32Format_params; omega) (by have := binary32Format_params; omega)
    (by have := binary32Format_params; omega)⟩

end Papers.arxiv_2610_10819
