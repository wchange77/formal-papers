module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix G. Jones, Gideon Simpson, "Iterate
   Averaging, the Kalman Filter, and 3DVAR for Linear Inverse Problem", arXiv:2110.03045,
   https://arxiv.org/abs/2110.03045. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Filter Rational Functions, Cutoff Functions, and Series Estimates

Rational filter polynomials $r_{n,\alpha}(\lambda) = (\alpha / (\alpha + \lambda))^n$ and
$q_{n,\alpha}(\lambda) = \lambda^{-1}(1 - r_{n,\alpha}(\lambda))$ arising from Tikhonov--Phillips
regularization, together with their sharp weighted power bounds, spectral cutoff functions
$g_\alpha(\lambda) = \lambda^{-1}\mathbf{1}_{[\alpha,\infty)}(\lambda)$, and discrete $p$-series
sum/tail estimates.

## Main declarations

* `Papers.arxiv_2110_03045.rFilter`, `Papers.arxiv_2110_03045.qFilter`:
  rational spectral filter functions $r_{n,\alpha}(\lambda)$ and $q_{n,\alpha}(\lambda)$
  (extended continuously to $\lambda = 0$ by $q_{n,\alpha}(0) = n/\alpha$).
* `Papers.arxiv_2110_03045.sum_rFilter_eq_mul_qFilter`,
  `Papers.arxiv_2110_03045.qFilter_eq_div`: geometric sum relation
  $\sum_{k=1}^m r_{k,\alpha}(\lambda) = \alpha q_{m,\alpha}(\lambda)$ and rational form for
  $\lambda \ne 0$.
* `Papers.arxiv_2110_03045.rFilter_pos`, `Papers.arxiv_2110_03045.rFilter_le_div`,
  `Papers.arxiv_2110_03045.rFilter_le_one`,
  `Papers.arxiv_2110_03045.rpow_mul_rFilter_le_of_le`,
  `Papers.arxiv_2110_03045.rpow_mul_rFilter_le_of_gt`: sharp decay and weighted power estimates
  for $r_{n,\alpha}(\lambda)$.
* `Papers.arxiv_2110_03045.rpow_mul_qFilter_le_of_le_one`,
  `Papers.arxiv_2110_03045.rpow_mul_qFilter_le_of_one_lt`,
  `Papers.arxiv_2110_03045.rpow_mul_qFilter_le_rpow_sub_one`: sharp weighted power estimates
  for $q_{n,\alpha}(\lambda)$.
* `Papers.arxiv_2110_03045.spectralCutoff`: spectral cutoff regularization function
  $g_\alpha(\lambda) = \lambda^{-1}\mathbf{1}_{[\alpha,\infty)}(\lambda)$.
* `Papers.arxiv_2110_03045.sum_natCast_rpow_le`,
  `Papers.arxiv_2110_03045.sum_natCast_inv_le`,
  `Papers.arxiv_2110_03045.tsum_natCast_rpow_le`: discrete power-sum and tail estimates used in
  simultaneous diagonalization and minimax rate proofs.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.03045`):
* `\eqref{e:rdef}`, `\eqref{e:qdef}`, `\eqref{e:rqrelation}`: `rFilter`, `qFilter`,
  `sum_rFilter_eq_mul_qFilter`, `qFilter_eq_div`.
* `\label{l:rbounds}` (Lemma 2.1): `rFilter_pos`, `rFilter_le_div`, `rFilter_le_one`,
  `rpow_mul_rFilter_le_of_le`, `rpow_mul_rFilter_le_of_gt`.
* `\label{l:qbounds}` (Lemma 2.2): `rpow_mul_qFilter_le_of_le_one`,
  `rpow_mul_qFilter_le_of_one_lt`, `rpow_mul_qFilter_le_rpow_sub_one`.
* Section 4.3:
  `spectralCutoff`, `sum_natCast_rpow_le`, `sum_natCast_inv_le`, `tsum_natCast_rpow_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2110_03045

/-! ### Rational Spectral Filter Functions -/

section RationalFilters

/-- The Tikhonov-related rational filter polynomial
$r_{n,\alpha}(\lambda) = (\alpha / (\alpha + \lambda))^n$. -/
noncomputable def rFilter (n : ℕ) (α lam : ℝ) : ℝ :=
  (α / (α + lam)) ^ n

/-- Definitional unfolding of `rFilter`. -/
theorem rFilter_def (n : ℕ) (α lam : ℝ) :
    rFilter n α lam = (α / (α + lam)) ^ n := rfl

/-- At `n = 0`, `rFilter 0 α lam = 1`. -/
@[simp]
theorem rFilter_zero (α lam : ℝ) : rFilter 0 α lam = 1 := by
  simp [rFilter]

/-- Step recurrence `rFilter (n + 1) α lam = (α / (α + lam)) * rFilter n α lam`. -/
theorem rFilter_succ (n : ℕ) (α lam : ℝ) :
    rFilter (n + 1) α lam = (α / (α + lam)) * rFilter n α lam := by
  rw [rFilter, pow_succ', rFilter]

/-- At `lam = 0` and `α ≠ 0`, `rFilter n α 0 = 1`. -/
@[simp]
theorem rFilter_at_zero (n : ℕ) {α : ℝ} (hα : α ≠ 0) : rFilter n α 0 = 1 := by
  simp [rFilter, div_self hα]

/-- Positivity of `rFilter n α lam` for `α > 0` and `lam ≥ 0`. -/
theorem rFilter_pos (n : ℕ) {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) :
    0 < rFilter n α lam := by
  rw [rFilter]
  positivity

/-- Nonnegativity of `rFilter n α lam` for `0 ≤ α` and `0 ≤ lam`. -/
theorem rFilter_nonneg (n : ℕ) {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam) :
    0 ≤ rFilter n α lam := by
  rw [rFilter]
  positivity

/-- Upper bound `rFilter n α lam ≤ 1` for `0 < α` and `0 ≤ lam`. -/
theorem rFilter_le_one (n : ℕ) {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) :
    rFilter n α lam ≤ 1 := by
  rw [rFilter]
  exact pow_le_one₀ (by positivity) ((div_le_one (by linarith)).mpr (by linarith))

/-- Bernoulli-type rational decay bound `rFilter n α lam ≤ α / (α + n * lam)` for `α > 0`
and `lam ≥ 0`. -/
theorem rFilter_le_div (n : ℕ) {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) :
    rFilter n α lam ≤ α / (α + n * lam) := by
  have hden : 0 < α + n * lam := by positivity
  have hbern : 1 + (n : ℝ) * (lam / α) ≤ (1 + lam / α) ^ n :=
    one_add_mul_le_pow (by linarith [div_nonneg hlam hα.le]) n
  have h1 : (α + n * lam) / α ≤ ((α + lam) / α) ^ n := by
    have heq1 : (α + n * lam) / α = 1 + (n : ℝ) * (lam / α) := by
      field_simp [hα.ne']
    have heq2 : (α + lam) / α = 1 + lam / α := by
      field_simp [hα.ne']
    rw [heq1, heq2]
    exact hbern
  have hpos : 0 < (α + n * lam) / α := div_pos hden hα
  have hinv := inv_anti₀ hpos h1
  rw [inv_div, ← inv_pow, inv_div] at hinv
  exact hinv

/-- Weighted power bound for `rFilter` in the regime `0 ≤ p ≤ n`. -/
theorem rpow_mul_rFilter_le_of_le (n : ℕ) {α lam p : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam)
    (hp0 : 0 ≤ p) (hpn : p ≤ n) :
    lam ^ p * rFilter n α lam ≤ (α * p / n) ^ p := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp [rFilter_le_one n hα hlam]
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · rw [Real.zero_rpow hp_pos.ne', zero_mul]
    exact Real.rpow_nonneg (by positivity) p
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le hp_pos hpn
  rcases eq_or_lt_of_le hpn with rfl | hpn_lt
  · have hsimp : α * (n : ℝ) / (n : ℝ) = α := mul_div_cancel_right₀ α hn_pos.ne'
    have hfrac_le : (lam / (α + lam)) ^ n ≤ 1 :=
      pow_le_one₀ (div_nonneg hlam (by linarith)) ((div_le_one (by linarith)).mpr (by linarith))
    rw [hsimp, Real.rpow_natCast, rFilter, ← mul_pow,
      show lam * (α / (α + lam)) = α * (lam / (α + lam)) by ring, mul_pow]
    exact (mul_le_of_le_one_right (pow_nonneg hα.le n) hfrac_le).trans_eq
      (Real.rpow_natCast α n).symm
  · set w₁ : ℝ := p / n
    set w₂ : ℝ := ((n : ℝ) - p) / n
    have hw₁ : 0 ≤ w₁ := div_nonneg hp0 hn_pos.le
    have hw₂ : 0 ≤ w₂ := div_nonneg (sub_nonneg.mpr hpn) hn_pos.le
    have hw12 : w₁ + w₂ = 1 := by
      dsimp only [w₁, w₂]
      rw [← add_div, add_sub_cancel, div_self hn_pos.ne']
    set z : ℝ := (n : ℝ) * lam / (α * p)
    have hz : 0 ≤ z := by positivity
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hz zero_le_one hw12
    rw [Real.one_rpow, mul_one, mul_one] at hamgm
    have harith : w₁ * z + w₂ ≤ (α + lam) / α := by
      have hid : w₁ * z + w₂ = lam / α + 1 - p / n := by
        dsimp only [w₁, w₂, z]
        field_simp [hn_pos.ne', hα.ne', hp_pos.ne']
        ring
      have hdiv : (α + lam) / α = 1 + lam / α := by field_simp [hα.ne']
      rw [hid, hdiv]
      linarith [div_nonneg hp0 hn_pos.le]
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hz w₁) (hamgm.trans harith) n
    rw [← Real.rpow_natCast (z ^ w₁), ← Real.rpow_mul hz] at hpow
    have hw₁n : w₁ * (n : ℝ) = p := div_mul_cancel₀ p hn_pos.ne'
    rw [hw₁n] at hpow
    have hz_split : z = lam * (α * p / n)⁻¹ := by
      dsimp only [z]
      field_simp [hn_pos.ne', hα.ne', hp_pos.ne']
    rw [hz_split, Real.mul_rpow hlam (inv_nonneg.mpr (by positivity)),
      Real.inv_rpow (by positivity)] at hpow
    have hbase_pos : 0 < (α * p / n) ^ p := Real.rpow_pos_of_pos (by positivity) p
    have hr_pos : 0 < rFilter n α lam := rFilter_pos n hα hlam
    have hpow' : lam ^ p * ((α * p / n) ^ p)⁻¹ ≤ (rFilter n α lam)⁻¹ := by
      rw [rFilter, ← inv_pow, inv_div]
      exact hpow
    calc
      lam ^ p * rFilter n α lam
          = (lam ^ p * ((α * p / n) ^ p)⁻¹) * ((α * p / n) ^ p * rFilter n α lam) := by
            field_simp [hbase_pos.ne']
      _ ≤ (rFilter n α lam)⁻¹ * ((α * p / n) ^ p * rFilter n α lam) :=
            mul_le_mul_of_nonneg_right hpow' (by positivity)
      _ = (α * p / n) ^ p := by field_simp [hr_pos.ne']

/-- Weighted power bound for `rFilter` in the regime `p > n`. -/
theorem rpow_mul_rFilter_le_of_gt (n : ℕ) {α lam Λ p : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam)
    (hlamΛ : lam ≤ Λ) (hnp : (n : ℝ) < p) :
    lam ^ p * rFilter n α lam ≤ α ^ n * Λ ^ (p - n) := by
  have hp_pos : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg n) hnp
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · rw [Real.zero_rpow hp_pos.ne', zero_mul]
    exact mul_nonneg (pow_nonneg hα.le n) (Real.rpow_nonneg (hlam.trans hlamΛ) _)
  have hsplit : lam ^ p = lam ^ (p - n) * lam ^ n := by
    rw [← Real.rpow_natCast lam n, ← Real.rpow_add hlam_pos, sub_add_cancel]
  rw [hsplit, mul_assoc, rFilter, ← mul_pow,
    show lam * (α / (α + lam)) = α * (lam / (α + lam)) by ring, mul_pow]
  have hfrac : (lam / (α + lam)) ^ n ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
  have hrpow : lam ^ (p - n) ≤ Λ ^ (p - n) :=
    Real.rpow_le_rpow hlam hlamΛ (sub_nonneg.mpr hnp.le)
  calc
    lam ^ (p - n) * (α ^ n * (lam / (α + lam)) ^ n)
        ≤ lam ^ (p - n) * (α ^ n * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfrac (pow_nonneg hα.le n))
            (Real.rpow_nonneg hlam _)
    _ = α ^ n * lam ^ (p - n) := by ring
    _ ≤ α ^ n * Λ ^ (p - n) := mul_le_mul_of_nonneg_left hrpow (pow_nonneg hα.le n)

/-- The cumulative Tikhonov filter function
$q_{n,\alpha}(\lambda) = \alpha^{-1} \sum_{k=1}^n r_{k,\alpha}(\lambda)$, which equals
$\lambda^{-1}(1 - r_{n,\alpha}(\lambda))$ for $\lambda \ne 0$ and $n/\alpha$ at $\lambda = 0$. -/
noncomputable def qFilter (n : ℕ) (α lam : ℝ) : ℝ :=
  (∑ k ∈ Finset.range n, rFilter (k + 1) α lam) / α

/-- Definitional unfolding of `qFilter`. -/
theorem qFilter_def (n : ℕ) (α lam : ℝ) :
    qFilter n α lam = (∑ k ∈ Finset.range n, rFilter (k + 1) α lam) / α := rfl

/-- Geometric sum identity $\sum_{k=1}^n r_{k,\alpha}(\lambda) = \alpha q_{n,\alpha}(\lambda)$. -/
theorem sum_rFilter_eq_mul_qFilter (n : ℕ) {α : ℝ} (hα : α ≠ 0) (lam : ℝ) :
    (∑ k ∈ Finset.range n, rFilter (k + 1) α lam) = α * qFilter n α lam := by
  rw [qFilter, mul_div_cancel₀ _ hα]

/-- At `n = 0`, `qFilter 0 α lam = 0`. -/
@[simp]
theorem qFilter_zero (α lam : ℝ) : qFilter 0 α lam = 0 := by
  simp [qFilter]

/-- At `lam = 0` and `α ≠ 0`, `qFilter n α 0 = n / α`. -/
@[simp]
theorem qFilter_at_zero (n : ℕ) {α : ℝ} (hα : α ≠ 0) : qFilter n α 0 = n / α := by
  simp [qFilter, rFilter_at_zero _ hα]

/-- Rational identity `qFilter n α lam = lam⁻¹ * (1 - rFilter n α lam)` for `lam ≠ 0`, `α > 0`,
and `0 ≤ lam`. -/
theorem qFilter_eq_div (n : ℕ) {α lam : ℝ} (hα : 0 < α) (hlam_pos : 0 < lam) :
    qFilter n α lam = lam⁻¹ * (1 - rFilter n α lam) := by
  have haden : α + lam ≠ 0 := by linarith
  have hsum :
      lam * ∑ k ∈ Finset.range n, rFilter (k + 1) α lam = α * (1 - rFilter n α lam) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, rFilter_succ, rFilter]
      field_simp [haden]
      ring
  rw [qFilter]
  field_simp [hα.ne', hlam_pos.ne']
  linarith

/-- Positivity of `qFilter n α lam` for `1 ≤ n`, `α > 0`, and `0 ≤ lam`. -/
theorem qFilter_pos {n : ℕ} (hn : 1 ≤ n) {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) :
    0 < qFilter n α lam := by
  rw [qFilter]
  refine div_pos (Finset.sum_pos (fun k _ ↦ rFilter_pos (k + 1) hα hlam) ?_) hα
  exact ⟨0, Finset.mem_range.mpr (by omega)⟩

/-- Nonnegativity of `qFilter n α lam` for `α > 0` and `0 ≤ lam`. -/
theorem qFilter_nonneg (n : ℕ) {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) :
    0 ≤ qFilter n α lam := by
  rw [qFilter]
  exact div_nonneg (Finset.sum_nonneg fun k _ ↦ rFilter_nonneg (k + 1) hα.le hlam) hα.le

/-- Upper bound `qFilter n α lam ≤ n / α` for `α > 0` and `0 ≤ lam`. -/
theorem qFilter_le_div (n : ℕ) {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) :
    qFilter n α lam ≤ n / α := by
  rw [qFilter]
  refine div_le_div_of_nonneg_right ?_ hα.le
  calc
    ∑ k ∈ Finset.range n, rFilter (k + 1) α lam
        ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ rFilter_le_one (k + 1) hα hlam
    _ = n := by simp

/-- Upper bound `lam * qFilter n α lam ≤ 1` for `α > 0` and `0 ≤ lam`. -/
theorem mul_qFilter_le_one (n : ℕ) {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) :
    lam * qFilter n α lam ≤ 1 := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp
  rw [qFilter_eq_div n hα hlam_pos, ← mul_assoc, mul_inv_cancel₀ hlam_pos.ne', one_mul]
  linarith [rFilter_nonneg n hα.le hlam]

/-- Weighted power bound for `qFilter` in the regime `0 ≤ p ≤ 1` (Lemma 2.2, first branch). -/
theorem rpow_mul_qFilter_le_of_le_one (n : ℕ) {α lam p : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    lam ^ p * qFilter n α lam ≤ (n / α) ^ (1 - p) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [Real.rpow_nonneg]
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simpa using qFilter_le_div n hα hlam
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
  · simpa using mul_qFilter_le_one n hα hlam
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · rw [Real.zero_rpow hp_pos.ne', zero_mul]
    exact Real.rpow_nonneg (by positivity) _
  have hq_pos : 0 < qFilter n α lam := qFilter_pos hn_pos hα hlam
  have hsplit :
      lam ^ p * qFilter n α lam =
        (lam * qFilter n α lam) ^ p * (qFilter n α lam) ^ (1 - p) := by
    rw [Real.mul_rpow hlam hq_pos.le, mul_assoc, ← Real.rpow_add hq_pos, add_sub_cancel,
      Real.rpow_one]
  rw [hsplit]
  have h1 : (lam * qFilter n α lam) ^ p ≤ 1 := by
    simpa using Real.rpow_le_rpow (mul_nonneg hlam hq_pos.le) (mul_qFilter_le_one n hα hlam) hp0
  have h2 : (qFilter n α lam) ^ (1 - p) ≤ (n / α) ^ (1 - p) :=
    Real.rpow_le_rpow hq_pos.le (qFilter_le_div n hα hlam) (sub_nonneg.mpr hp1)
  calc
    (lam * qFilter n α lam) ^ p * (qFilter n α lam) ^ (1 - p)
        ≤ 1 * (n / α) ^ (1 - p) :=
          mul_le_mul h1 h2 (Real.rpow_nonneg hq_pos.le _) zero_le_one
    _ = (n / α) ^ (1 - p) := one_mul _

/-- Weighted power bound for `qFilter` in the regime `p > 1` on `[0, Λ]` (Lemma 2.2,
second branch). -/
theorem rpow_mul_qFilter_le_of_one_lt (n : ℕ) {α lam Λ p : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam)
    (hlamΛ : lam ≤ Λ) (hp1 : 1 < p) :
    lam ^ p * qFilter n α lam ≤ Λ ^ (p - 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · rw [Real.zero_rpow hp0.ne', zero_mul]
    exact Real.rpow_nonneg (hlam.trans hlamΛ) _
  have hsplit : lam ^ p = lam ^ (p - 1) * lam := by
    nth_rw 3 [← Real.rpow_one lam]
    rw [← Real.rpow_add hlam_pos, sub_add_cancel]
  rw [hsplit, mul_assoc]
  calc
    lam ^ (p - 1) * (lam * qFilter n α lam)
        ≤ lam ^ (p - 1) * 1 :=
          mul_le_mul_of_nonneg_left (mul_qFilter_le_one n hα hlam) (Real.rpow_nonneg hlam _)
    _ = lam ^ (p - 1) := mul_one _
    _ ≤ Λ ^ (p - 1) := Real.rpow_le_rpow hlam hlamΛ (sub_nonneg.mpr hp1.le)

/-- Pointwise bound `lam ^ p * qFilter n α lam ≤ lam ^ (p - 1)` for `lam > 0` (Lemma 2.2,
second inequality). -/
theorem rpow_mul_qFilter_le_rpow_sub_one (n : ℕ) {α lam : ℝ} (p : ℝ) (hα : 0 < α)
    (hlam_pos : 0 < lam) :
    lam ^ p * qFilter n α lam ≤ lam ^ (p - 1) := by
  have hsplit : lam ^ p = lam ^ (p - 1) * lam := by
    nth_rw 3 [← Real.rpow_one lam]
    rw [← Real.rpow_add hlam_pos, sub_add_cancel]
  rw [hsplit, mul_assoc]
  calc
    lam ^ (p - 1) * (lam * qFilter n α lam)
        ≤ lam ^ (p - 1) * 1 :=
          mul_le_mul_of_nonneg_left (mul_qFilter_le_one n hα hlam_pos.le)
            (Real.rpow_nonneg hlam_pos.le _)
    _ = lam ^ (p - 1) := mul_one _

end RationalFilters

/-! ### Spectral Cutoff Regularization Function -/

section SpectralCutoff

/-- The spectral cutoff filter
$g_\alpha(\lambda) = \lambda^{-1}\mathbf{1}_{[\alpha,\infty)}(\lambda)$
used in batch minimax analysis. -/
noncomputable def spectralCutoff (α lam : ℝ) : ℝ :=
  if α ≤ lam then lam⁻¹ else 0

/-- Definitional unfolding of `spectralCutoff`. -/
theorem spectralCutoff_def (α lam : ℝ) :
    spectralCutoff α lam = if α ≤ lam then lam⁻¹ else 0 := rfl

/-- Evaluation of `spectralCutoff` above the threshold `α ≤ lam`. -/
@[simp]
theorem spectralCutoff_of_le {α lam : ℝ} (h : α ≤ lam) :
    spectralCutoff α lam = lam⁻¹ := by
  simp [spectralCutoff, h]

/-- Evaluation of `spectralCutoff` below the threshold `lam < α`. -/
@[simp]
theorem spectralCutoff_of_lt {α lam : ℝ} (h : lam < α) :
    spectralCutoff α lam = 0 := by
  simp [spectralCutoff, not_le.mpr h]

/-- Nonnegativity of `spectralCutoff α lam` for `0 ≤ α`. -/
theorem spectralCutoff_nonneg {α : ℝ} (hα : 0 ≤ α) (lam : ℝ) :
    0 ≤ spectralCutoff α lam := by
  rw [spectralCutoff]
  split_ifs with h
  · exact inv_nonneg.mpr (hα.trans h)
  · exact le_rfl

/-- Bias multiplier identity `(spectralCutoff α lam * lam - 1) ^ 2 = if α ≤ lam then 0 else 1`
for `0 < α`. -/
theorem spectralCutoff_mul_self_sub_one_sq {α : ℝ} (hα : 0 < α) (lam : ℝ) :
    (spectralCutoff α lam * lam - 1) ^ 2 = if α ≤ lam then 0 else 1 := by
  rw [spectralCutoff]
  split_ifs with h
  · have hlam : lam ≠ 0 := (lt_of_lt_of_le hα h).ne'
    rw [inv_mul_cancel₀ hlam, sub_self, sq, zero_mul]
  · simp

/-- Variance multiplier identity `spectralCutoff α lam ^ 2 * lam = if α ≤ lam then lam⁻¹ else 0`
for `0 < α`. -/
theorem spectralCutoff_sq_mul_self {α : ℝ} (hα : 0 < α) (lam : ℝ) :
    spectralCutoff α lam ^ 2 * lam = if α ≤ lam then lam⁻¹ else 0 := by
  rw [spectralCutoff]
  split_ifs with h
  · have hlam : lam ≠ 0 := (lt_of_lt_of_le hα h).ne'
    field_simp [hlam]
  · simp

end SpectralCutoff

/-! ### Discrete Power-Series Sum and Tail Bounds -/

section SeriesBounds

/-- Integral-comparison upper bound for partial sums of `k ^ r` when `r > -1`:
`∑ k ∈ Finset.range M, ((k + 1 : ℝ)) ^ r ≤ ((M + 1 : ℝ)) ^ (r + 1) / (r + 1)`. -/
theorem sum_natCast_rpow_le (M : ℕ) {r : ℝ} (hr : -1 < r) :
    (∑ k ∈ Finset.range M, ((k + 1 : ℝ)) ^ r) ≤ ((M + 1 : ℝ)) ^ (r + 1) / (r + 1) := by
  have hr1 : 0 < r + 1 := by linarith
  by_cases hr0 : 0 ≤ r
  · have hmono : MonotoneOn (fun x : ℝ ↦ (x + 1) ^ r) (Icc (0 : ℝ) (0 + (M : ℕ))) := by
      intro x hx y hy hxy
      exact Real.rpow_le_rpow (by linarith [hx.1]) (by linarith) hr0
    have hsum := MonotoneOn.sum_le_integral (x₀ := (0 : ℝ)) (a := M) hmono
    rw [zero_add] at hsum
    have hint :
        (∫ x in (0 : ℝ)..(M : ℝ), (x + 1) ^ r) =
          (((M : ℝ) + 1) ^ (r + 1) - 1) / (r + 1) := by
      have hcomp := intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ u ^ r) (1 : ℝ)
        (a := (0 : ℝ)) (b := (M : ℝ))
      rw [zero_add] at hcomp
      rw [hcomp, integral_rpow (Or.inl hr)]
      simp
    have hsub : (((M : ℝ) + 1) ^ (r + 1) - 1) / (r + 1) ≤ ((M + 1 : ℝ)) ^ (r + 1) / (r + 1) :=
      div_le_div_of_nonneg_right (by linarith) hr1.le
    have hsum' :
        (∑ k ∈ Finset.range M, ((k + 1 : ℝ)) ^ r) ≤ ∫ x in (0 : ℝ)..(M : ℝ), (x + 1) ^ r := by
      simpa using hsum
    exact hsum'.trans (hint.le.trans hsub)
  · push Not at hr0
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp [hr1.le]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_add, Real.one_rpow, add_comm]
    have hanti : AntitoneOn (fun x : ℝ ↦ (x + 1) ^ r) (Icc (0 : ℝ) (0 + (m : ℕ))) := by
      intro x hx y hy hxy
      exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) (by linarith) hr0.le
    have hsum := AntitoneOn.sum_le_integral (x₀ := (0 : ℝ)) (a := m) hanti
    rw [zero_add] at hsum
    have hint :
        (∫ x in (0 : ℝ)..(m : ℝ), (x + 1) ^ r) =
          (((m : ℝ) + 1) ^ (r + 1) - 1) / (r + 1) := by
      have hcomp := intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ u ^ r) (1 : ℝ)
        (a := (0 : ℝ)) (b := (m : ℝ))
      rw [zero_add] at hcomp
      rw [hcomp, integral_rpow (Or.inl hr)]
      simp
    have hsum_m :
        (∑ i ∈ Finset.range m, (((i + 1 : ℕ) : ℝ) + 1) ^ r) ≤
          ∫ x in (0 : ℝ)..(m : ℝ), (x + 1) ^ r := by
      simpa using hsum
    have hshift :
        (∑ k ∈ Finset.range m, ((k + 1 + 1 : ℝ)) ^ r) =
          ∑ i ∈ Finset.range m, (((i + 1 : ℕ) : ℝ) + 1) ^ r := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      ring
    rw [← hshift]
    have hcomb :
        1 + (((m : ℝ) + 1) ^ (r + 1) - 1) / (r + 1) ≤
          (((m + 1 : ℕ) : ℝ) + 1) ^ (r + 1) / (r + 1) := by
      have h1 : 1 + (((m : ℝ) + 1) ^ (r + 1) - 1) / (r + 1) ≤
          ((m : ℝ) + 1) ^ (r + 1) / (r + 1) := by
        rw [one_add_div hr1.ne']
        exact div_le_div_of_nonneg_right (by linarith) hr1.le
      have h2 :
          ((m : ℝ) + 1) ^ (r + 1) / (r + 1) ≤
            (((m + 1 : ℕ) : ℝ) + 1) ^ (r + 1) / (r + 1) := by
        push_cast
        exact div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (by positivity) (by linarith) hr1.le) hr1.le
      exact h1.trans h2
    linarith [hsum_m.trans hint.le]

/-- Harmonic partial sum upper bound:
`∑ k ∈ Finset.range M, ((k + 1 : ℝ))⁻¹ ≤ 1 + Real.log (max 1 M)`. -/
theorem sum_natCast_inv_le (M : ℕ) :
    (∑ k ∈ Finset.range M, ((k + 1 : ℝ))⁻¹) ≤ 1 + Real.log (max 1 M) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  rw [Finset.sum_range_succ', Nat.cast_zero, zero_add, inv_one, add_comm]
  have hanti : AntitoneOn (fun x : ℝ ↦ (x + 1)⁻¹) (Icc (0 : ℝ) (0 + (m : ℕ))) := by
    intro x hx y hy hxy
    exact inv_anti₀ (by linarith [hx.1]) (by linarith)
  have hsum := AntitoneOn.sum_le_integral (x₀ := (0 : ℝ)) (a := m) hanti
  rw [zero_add] at hsum
  have hint : (∫ x in (0 : ℝ)..(m : ℝ), (x + 1)⁻¹) = Real.log ((m : ℝ) + 1) := by
    have hcomp := intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ u⁻¹) (1 : ℝ)
      (a := (0 : ℝ)) (b := (m : ℝ))
    rw [zero_add] at hcomp
    rw [hcomp, integral_inv_of_pos zero_lt_one (by positivity), div_one]
  have hmax : max (1 : ℝ) ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_one]
    exact max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) m])
  rw [hmax]
  have hsum_m :
      (∑ i ∈ Finset.range m, (((i + 1 : ℕ) : ℝ) + 1)⁻¹) ≤ ∫ x in (0 : ℝ)..(m : ℝ), (x + 1)⁻¹ := by
    simpa using hsum
  have hsum' : (∑ i ∈ Finset.range m, (((i + 1 : ℕ) : ℝ) + 1)⁻¹) ≤ Real.log ((m : ℝ) + 1) :=
    hsum_m.trans hint.le
  have hshift :
      (∑ k ∈ Finset.range m, ((k + 1 + 1 : ℝ))⁻¹) =
        ∑ i ∈ Finset.range m, (((i + 1 : ℕ) : ℝ) + 1)⁻¹ := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring
  rw [← hshift]
  linarith

/-- Convergent $p$-series bound via integral comparison: for `κ > 0`,
`∑' i : ℕ, ((i + 1 : ℝ)) ^ (-1 - κ) ≤ 1 + κ⁻¹`. -/
theorem tsum_natCast_rpow_le {κ : ℝ} (hκ : 0 < κ) :
    (∑' i : ℕ, ((i + 1 : ℝ)) ^ (-1 - κ)) ≤ 1 + κ⁻¹ := by
  have hanti : AntitoneOn (fun x : ℝ ↦ (x + 1) ^ (-1 - κ)) (Ici 0) := by
    intro x hx y hy hxy
    have hx1 : (0 : ℝ) < x + 1 := by linarith [show (0 : ℝ) ≤ x from hx]
    exact Real.rpow_le_rpow_of_nonpos hx1 (by linarith) (by linarith)
  have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (-1 - κ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hint : IntegrableOn (fun x : ℝ ↦ (x + 1) ^ (-1 - κ)) (Ioi 0) := by
    rw [← MeasureTheory.integrable_indicator_iff measurableSet_Ioi]
    have h1_ind : Integrable ((Ioi (1 : ℝ)).indicator (fun u : ℝ ↦ u ^ (-1 - κ))) :=
      (MeasureTheory.integrable_indicator_iff measurableSet_Ioi).2 h1
    have hshift_int := h1_ind.comp_add_right 1
    refine hshift_int.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : 0 < x
    · have hx1 : 1 < x + 1 := by linarith
      simp [Set.mem_Ioi.mpr hx, Set.mem_Ioi.mpr hx1]
    · have hx1 : ¬ 1 < x + 1 := by linarith
      simp [hx, hx1]
  have hs_shift : Summable (fun n : ℕ ↦ ((n + 1 : ℝ)) ^ (-1 - κ)) := by
    have hs1 := (Real.summable_nat_rpow_inv (p := 1 + κ)).mpr (by linarith)
    have hs2 : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (1 + κ))⁻¹) :=
      (summable_nat_add_iff 1).mpr hs1
    refine hs2.congr fun n ↦ ?_
    push_cast
    rw [← Real.rpow_neg (by positivity)]
    congr 1
    ring
  rw [hs_shift.tsum_eq_zero_add, Nat.cast_zero, zero_add, Real.one_rpow]
  have hcomp := AntitoneOn.tsum_add_one_le_integral hanti hint
    (fun x hx ↦ Real.rpow_nonneg (by linarith [show (0 : ℝ) < x from hx]) _)
  have hint_eq :
      (∫ x in Ioi (0 : ℝ), (x + 1) ^ (-1 - κ)) = ∫ u in Ioi (1 : ℝ), u ^ (-1 - κ) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_add_right_eq_self
        (fun u : ℝ ↦ (Ioi (1 : ℝ)).indicator (fun z : ℝ ↦ z ^ (-1 - κ)) u) 1]
    congr 1
    ext x
    by_cases hx : 0 < x
    · have hx1 : 1 < x + 1 := by linarith
      simp [Set.mem_Ioi.mpr hx, Set.mem_Ioi.mpr hx1]
    · have hx1 : ¬ 1 < x + 1 := by linarith
      simp [hx, hx1]
  have hint_val : (∫ x in Ioi (0 : ℝ), (x + 1) ^ (-1 - κ)) = κ⁻¹ := by
    rw [hint_eq, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
    have hden : (-1 - κ) + 1 = -κ := by ring
    rw [hden]
    field_simp [hκ.ne']
  have htail :
      (∑' n : ℕ, ((n + 1 + 1 : ℝ)) ^ (-1 - κ)) ≤ ∫ x in Ioi (0 : ℝ), (x + 1) ^ (-1 - κ) := by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hcomp
  linarith [htail.trans hint_val.le]

end SeriesBounds

end Papers.arxiv_2110_03045
