/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Béguinot, Yi Liu, Olivier Rioul, Wei
   Cheng, Sylvain Guilley, "Maximal Leakage of Masked Implementations Using Mrs. Gerber's Lemma
   for Min-Entropy", arXiv:2305.06276 (v1), https://arxiv.org/abs/2305.06276. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2305_06276.Defs

import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2305_06276.Majorization

/-!
# Section 4: Mrs. Gerber's Lemma for Min-Entropy in Any Finite Abelian Group

This module formalizes Section 4.1 (Theorem 6 and its Remark) and Section 4.2 (Theorem 7,
together with Appendix B's inductive proof) of Béguinot, Liu, Rioul, Cheng, and Guilley
(`arXiv:2305.06276v1`).

All results are proved under standard Lean axioms on top of the canonical shared carriers `PMF`,
`MeasureTheory.Measure`, `MeasureTheory.Measure.prod`, and `MeasureTheory.Measure.pi`.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory

namespace Papers.arxiv_2305_06276

/-! ### 1. Analytic Properties of `gerberBound` -/

section GerberAnalytic

/-- Symmetry of the Mrs. Gerber bound $G(p, q) = G(q, p)$. -/
theorem gerberBound_comm (p q : ℝ) : gerberBound p q = gerberBound q p := by
  rw [gerberBound_def, gerberBound_def]; dsimp only; rw [max_comm ⌊p⁻¹⌋₊ ⌊q⁻¹⌋₊]
  split_ifs with h1 h2 h2
  · ring
  · exact (h2 ⟨h1.2.2.1, h1.2.2.2, h1.1, h1.2.1⟩).elim
  · exact (h1 ⟨h2.2.2.1, h2.2.2.2, h2.1, h2.2.1⟩).elim
  · exact min_comm p q

/-- Centered identity for the bilinear branch of `gerberBound` (`main.tex:415`). -/
theorem gerberBound_affine_eq_centered (k : ℕ) (p q : ℝ) :
    (k : ℝ) * p * q + (1 - (k : ℝ) * p) * (1 - (k : ℝ) * q) =
      ((k : ℝ) + 1)⁻¹ +
        ((k : ℝ) / ((k : ℝ) + 1)) * (((k : ℝ) + 1) * p - 1) * (((k : ℝ) + 1) * q - 1) := by
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk1]; ring

private lemma floor_inv_bounds {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    1 ≤ ⌊x⁻¹⌋₊ ∧ ((⌊x⁻¹⌋₊ : ℝ) + 1)⁻¹ < x ∧ x ≤ (⌊x⁻¹⌋₊ : ℝ)⁻¹ := by
  have hk1 : 1 ≤ ⌊x⁻¹⌋₊ := Nat.floor_pos.mpr ((one_le_inv₀ hx0).mpr hx1)
  have hkpos : (0 : ℝ) < (⌊x⁻¹⌋₊ : ℝ) := Nat.cast_pos.mpr (by omega)
  exact ⟨hk1, (inv_lt_comm₀ (by positivity) hx0).mpr (Nat.lt_floor_add_one x⁻¹),
    (le_inv_comm₀ hx0 hkpos).mpr (Nat.floor_le (inv_nonneg.mpr hx0.le))⟩

private lemma mul_le_one_of_le_inv {a x : ℝ} (ha : 0 < a) (h : x ≤ a⁻¹) : a * x ≤ 1 := by
  simpa [mul_inv_cancel₀ ha.ne'] using mul_le_mul_of_nonneg_left h ha.le

private lemma one_le_mul_of_inv_le {a x : ℝ} (ha : 0 < a) (h : a⁻¹ ≤ x) : 1 ≤ a * x := by
  simpa [mul_inv_cancel₀ ha.ne'] using mul_le_mul_of_nonneg_left h ha.le

private lemma nat_pos_of_pos_le_inv {k : ℕ} {q : ℝ} (hq : 0 < q) (hk_hi : q ≤ (k : ℝ)⁻¹) :
    1 ≤ k := by
  by_contra h; have hk0 : k = 0 := by omega
  subst hk0; simp at hk_hi; linarith

private lemma min_affine_cases {k : ℕ} {p q : ℝ}
    (hq : 0 < q) (hk_lo : ((k : ℝ) + 1)⁻¹ ≤ q) (hk_hi : q ≤ (k : ℝ)⁻¹) :
    let A : ℝ := (1 - (k : ℝ) * q) + (k : ℝ) * (((k : ℝ) + 1) * q - 1) * p
    (p ≤ ((k : ℝ) + 1)⁻¹ → min p (min A q) = p) ∧
    (((k : ℝ) + 1)⁻¹ ≤ p ∧ p ≤ (k : ℝ)⁻¹ → min p (min A q) = A) ∧
    ((k : ℝ)⁻¹ ≤ p → min p (min A q) = q) := by
  have hk1 : 1 ≤ k := nat_pos_of_pos_le_inv hq hk_hi
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hkq_le := mul_le_one_of_le_inv hkpos hk_hi
  have hk1q_ge := one_le_mul_of_inv_le hk1pos hk_lo
  dsimp only; set A : ℝ := (1 - (k : ℝ) * q) + (k : ℝ) * (((k : ℝ) + 1) * q - 1) * p
  have hAp : A - p = (1 - (k : ℝ) * q) * (1 - ((k : ℝ) + 1) * p) := by simp only [A]; ring
  have hqA : q - A = (((k : ℝ) + 1) * q - 1) * (1 - (k : ℝ) * p) := by simp only [A]; ring
  refine ⟨fun hp ↦ ?_, fun ⟨hp_lo, hp_hi⟩ ↦ ?_, fun hp ↦ ?_⟩
  · have := mul_le_one_of_le_inv hk1pos hp
    rw [min_eq_left (le_min (by nlinarith) (hp.trans hk_lo))]
  · have := one_le_mul_of_inv_le hk1pos hp_lo; have := mul_le_one_of_le_inv hkpos hp_hi
    rw [min_eq_left (by nlinarith : A ≤ q), min_eq_right (by nlinarith : A ≤ p)]
  · have := one_le_mul_of_inv_le hkpos hp
    rw [min_eq_right (by nlinarith : q ≤ A), min_eq_right (hk_hi.trans hp)]

/-- **Exact 3-affine minimum representation of `gerberBound`** (`main.tex:479-491`). -/
theorem gerberBound_eq_min_affine {k : ℕ} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hk_lo : ((k : ℝ) + 1)⁻¹ ≤ q) (hk_hi : q ≤ (k : ℝ)⁻¹) :
    gerberBound p q =
      min p (min ((1 - (k : ℝ) * q) + (k : ℝ) * (((k : ℝ) + 1) * q - 1) * p) q) := by
  have hk1 : 1 ≤ k := nat_pos_of_pos_le_inv hq hk_hi
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  obtain ⟨hcases_lo, hcases_mid, hcases_hi⟩ := min_affine_cases hq hk_lo hk_hi
  set A : ℝ := (1 - (k : ℝ) * q) + (k : ℝ) * (((k : ℝ) + 1) * q - 1) * p
  rw [gerberBound_def]; dsimp only; set k₁ : ℕ := ⌊p⁻¹⌋₊; set k₂ : ℕ := ⌊q⁻¹⌋₊
  rcases hk_lo.eq_or_lt with hq_eq | hq_gt
  · have hAq : A = q := by simp only [A, ← hq_eq]; field_simp [hk1pos.ne']; ring
    rw [hAq, min_self]
    have hk₂_eq : k₂ = k + 1 := by
      change ⌊q⁻¹⌋₊ = k + 1; rw [← hq_eq, inv_inv]; exact_mod_cast Nat.floor_natCast (k + 1)
    split_ifs with hcond
    · have hm_ge : k + 1 ≤ max k₁ k₂ := hk₂_eq ▸ le_max_right k₁ k₂
      have hm_le : max k₁ k₂ ≤ k + 1 := by
        have hmpos : (0 : ℝ) < ((max k₁ k₂ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 : ((max k₁ k₂ : ℕ) : ℝ) ≤ q⁻¹ := (le_inv_comm₀ hq hmpos).mp hcond.2.2.2
        rw [← hq_eq, inv_inv] at h1; exact_mod_cast h1
      have hmax : max k₁ k₂ = k + 1 := le_antisymm hm_le hm_ge
      rw [hmax] at hcond ⊢
      have hq_mul : ((k + 1 : ℕ) : ℝ) * q = 1 := by
        rw [← hq_eq]; push_cast; exact mul_inv_cancel₀ hk1pos.ne'
      rw [min_eq_left (by simpa [hq_eq] using hcond.2.1 : p ≤ q)]
      linear_combination (p - (1 - ((k + 1 : ℕ) : ℝ) * p)) * hq_mul
    · rfl
  · have hk₂_eq : k₂ = k := by
      change ⌊q⁻¹⌋₊ = k; rw [Nat.floor_eq_iff (inv_nonneg.mpr hq.le)]
      exact ⟨(le_inv_comm₀ hq hkpos).mp hk_hi, (inv_lt_comm₀ hk1pos hq).mp hq_gt⟩
    rcases le_or_gt p ((k : ℝ) + 1)⁻¹ with hp_lo | hp_gt
    · rw [hcases_lo hp_lo]
      have hk₁_ge : k + 1 ≤ k₁ :=
        Nat.le_floor (by push_cast; exact (le_inv_comm₀ hp hk1pos).mp hp_lo)
      have hmax : max k₁ k₂ = k₁ := max_eq_left (by omega)
      have hq_gt' : (k₁ : ℝ)⁻¹ < q :=
        lt_of_le_of_lt (inv_anti₀ hk1pos (by exact_mod_cast hk₁_ge)) hq_gt
      rw [hmax, ite_eq_right_iff.mpr fun hc ↦ (not_lt_of_ge hc.2.2.2 hq_gt').elim,
        min_eq_left (hp_lo.trans hk_lo)]
    · rcases le_or_gt p (k : ℝ)⁻¹ with hp_hi | hp_big
      · rw [hcases_mid ⟨hp_gt.le, hp_hi⟩]
        have hk₁_eq : k₁ = k := by
          change ⌊p⁻¹⌋₊ = k; rw [Nat.floor_eq_iff (inv_nonneg.mpr hp.le)]
          exact ⟨(le_inv_comm₀ hp hkpos).mp hp_hi, (inv_lt_comm₀ hk1pos hp).mp hp_gt⟩
        have hmax : max k₁ k₂ = k := by rw [hk₁_eq, hk₂_eq, max_self]
        rw [hmax, ite_eq_left_iff.mpr fun hc ↦ (hc ⟨hp_gt.le, hp_hi, hk_lo, hk_hi⟩).elim]
        simp only [A]; ring
      · rw [hcases_hi hp_big.le]
        have hk₁_lt : k₁ < k := by
          change ⌊p⁻¹⌋₊ < k; rw [Nat.floor_lt (inv_nonneg.mpr hp.le)]
          exact (inv_lt_comm₀ hkpos hp).mp hp_big
        have hmax : max k₁ k₂ = k := by rw [hk₂_eq, max_eq_right hk₁_lt.le]
        rw [hmax, ite_eq_right_iff.mpr fun hc ↦ (not_lt_of_ge hc.2.1 hp_big).elim,
          min_eq_right (hk_hi.trans hp_big.le)]

/-- Evaluation of `gerberBound` when both arguments lie in $[(k+1)^{-1}, k^{-1}]$. -/
theorem gerberBound_eq_of_mem_Icc {k : ℕ} {p q : ℝ} (hk : 1 ≤ k)
    (hp_lo : ((k : ℝ) + 1)⁻¹ ≤ p) (hp_hi : p ≤ (k : ℝ)⁻¹)
    (hq_lo : ((k : ℝ) + 1)⁻¹ ≤ q) (hq_hi : q ≤ (k : ℝ)⁻¹) :
    gerberBound p q = (k : ℝ) * p * q + (1 - (k : ℝ) * p) * (1 - (k : ℝ) * q) := by
  have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hp : 0 < p := lt_of_lt_of_le (inv_pos.mpr hk1pos) hp_lo
  have hq : 0 < q := lt_of_lt_of_le (inv_pos.mpr hk1pos) hq_lo
  rw [gerberBound_eq_min_affine hp hq hq_lo hq_hi,
    (min_affine_cases hq hq_lo hq_hi).2.1 ⟨hp_lo, hp_hi⟩]; ring

/-- Upper bound by the affine middle branch whenever $q \in [(k+1)^{-1}, k^{-1}]$. -/
theorem gerberBound_le_affine {k : ℕ} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hk_lo : ((k : ℝ) + 1)⁻¹ ≤ q) (hk_hi : q ≤ (k : ℝ)⁻¹) :
    gerberBound p q ≤ (1 - (k : ℝ) * q) + (k : ℝ) * (((k : ℝ) + 1) * q - 1) * p := by
  rw [gerberBound_eq_min_affine hp hq hk_lo hk_hi]
  exact (min_le_right _ _).trans (min_le_left _ _)

/-- `gerberBound p q ≤ min p q` for $p > 0$ and $q \in (0, 1]$. -/
theorem gerberBound_le_min {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    gerberBound p q ≤ min p q := by
  obtain ⟨_, hk_lo, hk_hi⟩ := floor_inv_bounds hq0 hq1
  rw [gerberBound_eq_min_affine hp0 hq0 hk_lo.le hk_hi]
  exact le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _))

/-- `gerberBound p q ≤ p` when $p > 0$ and $q \in (0, 1]$. -/
theorem gerberBound_le_left {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    gerberBound p q ≤ p := (gerberBound_le_min hp0 hq0 hq1).trans (min_le_left _ _)

/-- `gerberBound p q ≤ q` when $p > 0$ and $q \in (0, 1]$. -/
theorem gerberBound_le_right {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    gerberBound p q ≤ q := (gerberBound_le_min hp0 hq0 hq1).trans (min_le_right _ _)

/-- Monotonicity of `gerberBound` in its first argument. -/
theorem gerberBound_mono_left {p₁ p₂ q : ℝ} (hp₁ : 0 < p₁) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hle : p₁ ≤ p₂) : gerberBound p₁ q ≤ gerberBound p₂ q := by
  obtain ⟨_, hk_lo, hk_hi⟩ := floor_inv_bounds hq0 hq1
  have h1 := one_le_mul_of_inv_le (by positivity : (0 : ℝ) < (⌊q⁻¹⌋₊ : ℝ) + 1) hk_lo.le
  have hslope : 0 ≤ (⌊q⁻¹⌋₊ : ℝ) * (((⌊q⁻¹⌋₊ : ℝ) + 1) * q - 1) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h1)
  rw [gerberBound_eq_min_affine hp₁ hq0 hk_lo.le hk_hi,
    gerberBound_eq_min_affine (lt_of_lt_of_le hp₁ hle) hq0 hk_lo.le hk_hi]
  refine min_le_min hle (min_le_min ?_ le_rfl)
  exact add_le_add_right (mul_le_mul_of_nonneg_left hle hslope) _

/-- Monotonicity of `gerberBound` in its second argument. -/
theorem gerberBound_mono_right {p q₁ q₂ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hq₁ : 0 < q₁)
    (hle : q₁ ≤ q₂) : gerberBound p q₁ ≤ gerberBound p q₂ := by
  rw [gerberBound_comm p q₁, gerberBound_comm p q₂]; exact gerberBound_mono_left hq₁ hp0 hp1 hle

/-- **Remark after Theorem 6** (`main.tex:414-417`): $p, q \in [(k+1)^{-1}, k^{-1}]$ implies
$G(p, q) \in [(k+1)^{-1}, k^{-1}]$. -/
theorem gerberBound_mem_Icc {k : ℕ} {p q : ℝ} (hk : 1 ≤ k)
    (hp_lo : ((k : ℝ) + 1)⁻¹ ≤ p) (hp_hi : p ≤ (k : ℝ)⁻¹)
    (hq_lo : ((k : ℝ) + 1)⁻¹ ≤ q) (hq_hi : q ≤ (k : ℝ)⁻¹) :
    ((k : ℝ) + 1)⁻¹ ≤ gerberBound p q ∧ gerberBound p q ≤ (k : ℝ)⁻¹ := by
  have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hp0 : 0 < p := lt_of_lt_of_le (inv_pos.mpr hk1pos) hp_lo
  have hq0 : 0 < q := lt_of_lt_of_le (inv_pos.mpr hk1pos) hq_lo
  have hq1 : q ≤ 1 := hq_hi.trans (inv_le_one_of_one_le₀ (by exact_mod_cast hk))
  refine ⟨?_, (gerberBound_le_right hp0 hq0 hq1).trans hq_hi⟩
  rw [gerberBound_eq_of_mem_Icc hk hp_lo hp_hi hq_lo hq_hi, gerberBound_affine_eq_centered]
  have := sub_nonneg.mpr (one_le_mul_of_inv_le hk1pos hp_lo)
  have := sub_nonneg.mpr (one_le_mul_of_inv_le hk1pos hq_lo)
  have : 0 ≤ ((k : ℝ) / ((k : ℝ) + 1)) * (((k : ℝ) + 1) * p - 1) * (((k : ℝ) + 1) * q - 1) := by
    positivity
  linarith

/-- Entropy-interval form of the Remark after Theorem 6 (`main.tex:414-417`). -/
theorem gerberBound_log_mem_Icc {k : ℕ} {p q : ℝ} (hk : 1 ≤ k)
    (hp_lo : ((k : ℝ) + 1)⁻¹ ≤ p) (hp_hi : p ≤ (k : ℝ)⁻¹)
    (hq_lo : ((k : ℝ) + 1)⁻¹ ≤ q) (hq_hi : q ≤ (k : ℝ)⁻¹) :
    Real.log (k : ℝ) ≤ -Real.log (gerberBound p q) ∧
      -Real.log (gerberBound p q) ≤ Real.log ((k : ℝ) + 1) := by
  have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  obtain ⟨hlo, hhi⟩ := gerberBound_mem_Icc hk hp_lo hp_hi hq_lo hq_hi
  have hgpos : 0 < gerberBound p q := lt_of_lt_of_le (inv_pos.mpr hk1pos) hlo
  exact ⟨by rw [le_neg, ← Real.log_inv]; exact Real.log_le_log hgpos hhi,
    by rw [neg_le, ← Real.log_inv]; exact Real.log_le_log (inv_pos.mpr hk1pos) hlo⟩

/-- Positivity of `gerberBound` for $p > 0$ and $q \in (0, 1]$. -/
theorem gerberBound_pos {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    0 < gerberBound p q := by
  obtain ⟨hk1, hk_lo, hk_hi⟩ := floor_inv_bounds hq0 hq1
  set k : ℕ := ⌊q⁻¹⌋₊
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [gerberBound_eq_min_affine hp0 hq0 hk_lo.le hk_hi]; refine lt_min hp0 (lt_min ?_ hq0)
  have := mul_le_one_of_le_inv hkpos hk_hi
  have hb := mul_lt_mul_of_pos_left hk_lo hk1pos; rw [mul_inv_cancel₀ hk1pos.ne'] at hb
  have : 0 < (k : ℝ) * (((k : ℝ) + 1) * q - 1) * p := by
    have : 0 < ((k : ℝ) + 1) * q - 1 := by linarith
    positivity
  linarith

/-- Upper bound `gerberBound p q ≤ 1` for $p > 0$ and $q \in (0, 1]$. -/
theorem gerberBound_le_one {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    gerberBound p q ≤ 1 := (gerberBound_le_right hp0 hq0 hq1).trans hq1

private lemma integrable_gerberBound_left {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] {f : Y → ℝ} (hf : Measurable f) (hf0 : ∀ y, 0 < f y)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) : Integrable (fun y ↦ gerberBound (f y) q) μ := by
  obtain ⟨_, hk_lo, hk_hi⟩ := floor_inv_bounds hq0 hq1
  have hmeas : Measurable fun y ↦ gerberBound (f y) q := by
    have heq : (fun y ↦ gerberBound (f y) q) = fun y ↦ min (f y)
        (min ((1 - (⌊q⁻¹⌋₊ : ℝ) * q) + (⌊q⁻¹⌋₊ : ℝ) * (((⌊q⁻¹⌋₊ : ℝ) + 1) * q - 1) * f y) q) := by
      ext y; exact gerberBound_eq_min_affine (hf0 y) hq0 hk_lo.le hk_hi
    rw [heq]; exact hf.min ((measurable_const.add (measurable_const.mul hf)).min measurable_const)
  exact Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (gerberBound_pos (hf0 y) hq0 hq1)]
    exact gerberBound_le_one (hf0 y) hq0 hq1)

/-- **Jensen's inequality for `gerberBound` in its first argument** (`main.tex:478-492`). -/
theorem integral_gerberBound_le_left {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] {f : Y → ℝ} (hf : Measurable f)
    (hf_mem : ∀ y, f y ∈ Set.Ioc 0 1) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∫ y, gerberBound (f y) q ∂μ ≤ gerberBound (∫ y, f y ∂μ) q := by
  obtain ⟨_, hk_lo, hk_hi⟩ := floor_inv_bounds hq0 hq1
  set k : ℕ := ⌊q⁻¹⌋₊; set c : ℝ := 1 - (k : ℝ) * q; set s : ℝ := (k : ℝ) * (((k : ℝ) + 1) * q - 1)
  have hf_int : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (hf_mem y).1]; exact (hf_mem y).2)
  have hg_int := integrable_gerberBound_left μ hf (fun y ↦ (hf_mem y).1) hq0 hq1
  have hsupp : Function.support f = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦ (hf_mem y).1.ne'
  have hint_pos : 0 < ∫ y, f y ∂μ := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun y ↦ (hf_mem y).1.le) hf_int,
      hsupp, measure_univ]; exact zero_lt_one
  rw [gerberBound_eq_min_affine hint_pos hq0 hk_lo.le hk_hi]
  refine le_min (integral_mono hg_int hf_int fun y ↦ gerberBound_le_left (hf_mem y).1 hq0 hq1)
    (le_min ?_ ?_)
  · calc ∫ y, gerberBound (f y) q ∂μ ≤ ∫ y, (c + s * f y) ∂μ :=
          integral_mono hg_int ((integrable_const c).add (hf_int.const_mul s))
            fun y ↦ gerberBound_le_affine (hf_mem y).1 hq0 hk_lo.le hk_hi
      _ = c + s * ∫ y, f y ∂μ := by
          rw [integral_add (integrable_const c) (hf_int.const_mul s),
            integral_const, integral_const_mul]; simp
  · exact (integral_mono hg_int (integrable_const q) fun _ ↦
      gerberBound_le_right (hf_mem _).1 hq0 hq1).trans_eq (by simp)

/-- **Jensen's inequality for `gerberBound` in its second argument** (`main.tex:478-492`). -/
theorem integral_gerberBound_le_right {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {g : Y → ℝ} (hg : Measurable g) (hg_mem : ∀ y, g y ∈ Set.Ioc 0 1) :
    ∫ y, gerberBound p (g y) ∂μ ≤ gerberBound p (∫ y, g y ∂μ) := by
  simp_rw [gerberBound_comm p]; exact integral_gerberBound_le_left μ hg hg_mem hp0 hp1

end GerberAnalytic

/-! ### 2. Measurability and MAP-Probability Helpers -/

section MapSuccessHelpers

variable {X Y : Type*} [Fintype X] [Nonempty X] [MeasurableSpace Y]

/-- Measurability of $y \mapsto \max_x \mathbb{P}_{X|Y}(x|y)$ from coordinate measurability. -/
theorem measurable_maxProb {post : Y → PMF X}
    (hpost : ∀ x : X, Measurable fun y ↦ (post y x).toReal) :
    Measurable fun y ↦ maxProb (post y) := by
  have heq : (fun y ↦ maxProb (post y)) =
      Finset.univ.sup' Finset.univ_nonempty (fun x y ↦ (post y x).toReal) := by
    ext y; simp [maxProb_def]
  rw [heq]; exact Finset.measurable_sup' Finset.univ_nonempty fun x _ ↦ hpost x

/-- Coordinate measurability of pointwise group convolution on a product space. -/
theorem measurable_pmfConv_toReal {G Y₀ Y₁ : Type*} [AddCommGroup G] [Finite G]
    [MeasurableSpace Y₀] [MeasurableSpace Y₁] {post₀ : Y₀ → PMF G} {post₁ : Y₁ → PMF G}
    (hpost₀ : ∀ g : G, Measurable fun y ↦ (post₀ y g).toReal)
    (hpost₁ : ∀ g : G, Measurable fun y ↦ (post₁ y g).toReal) (g : G) :
    Measurable fun y : Y₀ × Y₁ ↦ (pmfConv (post₀ y.1) (post₁ y.2) g).toReal := by
  have := Fintype.ofFinite G
  have heq : (fun y : Y₀ × Y₁ ↦ (pmfConv (post₀ y.1) (post₁ y.2) g).toReal) =
      fun y : Y₀ × Y₁ ↦ ∑ i : G, (post₀ y.1 (g + i)).toReal * (post₁ y.2 (-i)).toReal := by
    ext y; exact pmfConv_toReal (post₀ y.1) (post₁ y.2) g
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    ((hpost₀ (g + i)).comp measurable_fst).mul ((hpost₁ (-i)).comp measurable_snd)

/-- Integrability of $y \mapsto \max_x \mathbb{P}_{X|Y}(x|y)$ on a probability space. -/
theorem integrable_maxProb (μ : Measure Y) [IsProbabilityMeasure μ] {post : Y → PMF X}
    (hpost : ∀ x : X, Measurable fun y ↦ (post y x).toReal) :
    Integrable (fun y ↦ maxProb (post y)) μ :=
  Integrable.of_bound (measurable_maxProb hpost).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (maxProb_pos (post y))]; exact maxProb_le_one (post y))

/-- Lower bound $|X|^{-1} \le \mathbb{P}_s(X|Y)$. -/
theorem inv_card_le_mapSuccessProb (μ : Measure Y) [IsProbabilityMeasure μ] {post : Y → PMF X}
    (hpost : ∀ x : X, Measurable fun y ↦ (post y x).toReal) :
    ((Fintype.card X : ℝ))⁻¹ ≤ mapSuccessProb μ post := by
  rw [mapSuccessProb_def]
  calc ((Fintype.card X : ℝ))⁻¹ = ∫ _y, ((Fintype.card X : ℝ))⁻¹ ∂μ := by simp
    _ ≤ ∫ y, maxProb (post y) ∂μ :=
        integral_mono (integrable_const _) (integrable_maxProb μ hpost)
          fun _ ↦ inv_card_le_maxProb _

/-- Positivity $\mathbb{P}_s(X|Y) > 0$. -/
theorem mapSuccessProb_pos (μ : Measure Y) [IsProbabilityMeasure μ] {post : Y → PMF X}
    (hpost : ∀ x : X, Measurable fun y ↦ (post y x).toReal) : 0 < mapSuccessProb μ post :=
  lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (inv_card_le_mapSuccessProb μ hpost)

/-- Upper bound $\mathbb{P}_s(X|Y) \le 1$. -/
theorem mapSuccessProb_le_one (μ : Measure Y) [IsProbabilityMeasure μ] {post : Y → PMF X}
    (hpost : ∀ x : X, Measurable fun y ↦ (post y x).toReal) : mapSuccessProb μ post ≤ 1 := by
  rw [mapSuccessProb_def]
  calc ∫ y, maxProb (post y) ∂μ ≤ ∫ _y, (1 : ℝ) ∂μ :=
        integral_mono (integrable_maxProb μ hpost) (integrable_const _) fun _ ↦ maxProb_le_one _
    _ = 1 := by simp

/-- Identity $\exp(-H_\infty(X|Y)) = \mathbb{P}_s(X|Y)$. -/
theorem exp_neg_condMinEntropy (μ : Measure Y) [IsProbabilityMeasure μ] {post : Y → PMF X}
    (hpost : ∀ x : X, Measurable fun y ↦ (post y x).toReal) :
    Real.exp (-condMinEntropy μ post) = mapSuccessProb μ post := by
  rw [condMinEntropy_def, neg_neg, Real.exp_log (mapSuccessProb_pos μ hpost)]

end MapSuccessHelpers

/-! ### 3. Theorem 6: Mrs. Gerber's Lemma for Min-Entropy in Any Finite Abelian Group -/

section Theorem6

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Theorem 6 (Unconditional Case, `maxProb` form)** (`eq-uncondcase`, `main.tex:467-475`). -/
theorem maxProb_pmfConv_le_gerberBound (p q : PMF G) :
    maxProb (pmfConv p q) ≤ gerberBound (maxProb p) (maxProb q) := by
  let M : ℕ := Fintype.card G; have hM : 1 ≤ M := Fintype.card_pos
  let e : Fin M ≃ G := (Fintype.equivFin G).symm
  let vp : Fin M → ℝ := pmfToVec e p; let vq : Fin M → ℝ := pmfToVec e q
  let ep : Fin M → ℝ := extremalPmfVec M (maxProb p) ⌊(maxProb p)⁻¹⌋₊
  let eq : Fin M → ℝ := extremalPmfVec M (maxProb q) ⌊(maxProb q)⁻¹⌋₊
  have hmaj_p : TauCeti.MajorizedBy vp ep := by
    simpa only [decSort_zero_eq_maxProb e p] using
      lemma4_majorization_upper hM (pmfToVec_mem_probSimplex e p)
  have hmaj_q : TauCeti.MajorizedBy vq eq := by
    simpa only [decSort_zero_eq_maxProb e q] using
      lemma4_majorization_upper hM (pmfToVec_mem_probSimplex e q)
  have hep_anti : Antitone ep := extremalPmfVec_antitone
    (one_sub_floor_inv_mul_nonneg (maxProb_pos p)) (one_sub_floor_inv_mul_lt (maxProb_pos p)).le
  have heq_anti : Antitone eq := extremalPmfVec_antitone
    (one_sub_floor_inv_mul_nonneg (maxProb_pos q)) (one_sub_floor_inv_mul_lt (maxProb_pos q)).le
  rw [maxProb_def]; refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
  calc (pmfConv p q x).toReal ≤ ∑ i : Fin M, TauCeti.decSort vp i * TauCeti.decSort vq i :=
        pmfConv_toReal_le_sum_decSort e p q x
    _ ≤ ∑ i : Fin M, TauCeti.decSort vp i * TauCeti.decSort eq i :=
        sum_mul_decSort_le_of_majorizedBy (TauCeti.decSort_antitone vp) hmaj_q
    _ = ∑ i : Fin M, eq i * TauCeti.decSort vp i := by
        rw [TauCeti.decSort_eq_self_of_antitone heq_anti]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ ≤ ∑ i : Fin M, eq i * TauCeti.decSort ep i :=
        sum_mul_decSort_le_of_majorizedBy heq_anti hmaj_p
    _ = ∑ i : Fin M, ep i * eq i := by
        rw [TauCeti.decSort_eq_self_of_antitone hep_anti]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = gerberBound (maxProb p) (maxProb q) := sum_extremalPmfVec_mul_extremalPmfVec hM
          (inv_card_le_maxProb p) (maxProb_le_one p) (inv_card_le_maxProb q) (maxProb_le_one q)

/-- **Theorem 6 (Unconditional Case)** (`eq-uncondcase`, `main.tex:467-475`). -/
theorem thm6_gerber_minEntropy_uncond (p q : PMF G) :
    Real.exp (-minEntropy (pmfConv p q)) ≤
      gerberBound (Real.exp (-minEntropy p)) (Real.exp (-minEntropy q)) := by
  simpa only [exp_neg_minEntropy] using maxProb_pmfConv_le_gerberBound p q

/-- **Theorem 6 (Conditional Case, `mapSuccessProb` form)** (`eq-condcase`, `main.tex:400-413`). -/
theorem mapSuccessProb_pmfConv_le_gerberBound
    {Y₀ Y₁ : Type*} [MeasurableSpace Y₀] [MeasurableSpace Y₁] (μ₀ : Measure Y₀) (μ₁ : Measure Y₁)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] (post₀ : Y₀ → PMF G) (post₁ : Y₁ → PMF G)
    (hpost₀ : ∀ g : G, Measurable fun y ↦ (post₀ y g).toReal)
    (hpost₁ : ∀ g : G, Measurable fun y ↦ (post₁ y g).toReal) :
    mapSuccessProb (μ₀.prod μ₁) (fun y ↦ pmfConv (post₀ y.1) (post₁ y.2)) ≤
      gerberBound (mapSuccessProb μ₀ post₀) (mapSuccessProb μ₁ post₁) := by
  have hconv_meas := measurable_pmfConv_toReal hpost₀ hpost₁
  have hprod_int := integrable_maxProb (μ₀.prod μ₁) hconv_meas
  have hq0 := mapSuccessProb_pos μ₁ hpost₁; have hq1 := mapSuccessProb_le_one μ₁ hpost₁
  have hm0 := measurable_maxProb hpost₀; have hm1 := measurable_maxProb hpost₁
  have hinner : ∀ y₀ : Y₀, ∫ y₁, maxProb (pmfConv (post₀ y₀) (post₁ y₁)) ∂μ₁ ≤
      gerberBound (maxProb (post₀ y₀)) (mapSuccessProb μ₁ post₁) := fun y₀ ↦ by
    have hslice_int : Integrable (fun y₁ ↦ maxProb (pmfConv (post₀ y₀) (post₁ y₁))) μ₁ :=
      integrable_maxProb μ₁ fun g ↦
        (hconv_meas g).comp ((measurable_const (a := y₀)).prodMk measurable_id)
    have hgb_int : Integrable
        (fun y₁ ↦ gerberBound (maxProb (post₀ y₀)) (maxProb (post₁ y₁))) μ₁ := by
      simp_rw [gerberBound_comm (maxProb (post₀ y₀))]
      exact integrable_gerberBound_left μ₁ hm1 (fun _ ↦ maxProb_pos _)
        (maxProb_pos _) (maxProb_le_one _)
    calc ∫ y₁, maxProb (pmfConv (post₀ y₀) (post₁ y₁)) ∂μ₁
        ≤ ∫ y₁, gerberBound (maxProb (post₀ y₀)) (maxProb (post₁ y₁)) ∂μ₁ :=
          integral_mono hslice_int hgb_int fun _ ↦ maxProb_pmfConv_le_gerberBound _ _
      _ ≤ gerberBound (maxProb (post₀ y₀)) (∫ y₁, maxProb (post₁ y₁) ∂μ₁) :=
          integral_gerberBound_le_right μ₁ (maxProb_pos _) (maxProb_le_one _) hm1
            fun _ ↦ ⟨maxProb_pos _, maxProb_le_one _⟩
      _ = gerberBound (maxProb (post₀ y₀)) (mapSuccessProb μ₁ post₁) := by rw [← mapSuccessProb_def]
  calc mapSuccessProb (μ₀.prod μ₁) (fun y ↦ pmfConv (post₀ y.1) (post₁ y.2))
      = ∫ y₀, ∫ y₁, maxProb (pmfConv (post₀ y₀) (post₁ y₁)) ∂μ₁ ∂μ₀ := by
        rw [mapSuccessProb_def, integral_prod _ hprod_int]
    _ ≤ ∫ y₀, gerberBound (maxProb (post₀ y₀)) (mapSuccessProb μ₁ post₁) ∂μ₀ :=
        integral_mono hprod_int.integral_prod_left
          (integrable_gerberBound_left μ₀ hm0 (fun _ ↦ maxProb_pos _) hq0 hq1) hinner
    _ ≤ gerberBound (∫ y₀, maxProb (post₀ y₀) ∂μ₀) (mapSuccessProb μ₁ post₁) :=
        integral_gerberBound_le_left μ₀ hm0 (fun _ ↦ ⟨maxProb_pos _, maxProb_le_one _⟩) hq0 hq1
    _ = gerberBound (mapSuccessProb μ₀ post₀) (mapSuccessProb μ₁ post₁) := by
        rw [← mapSuccessProb_def]

/-- **Theorem 6 (Mrs. Gerber's Lemma for Min-Entropy in Any Finite Abelian Group)**
(`thm:gerber-infty`, `eq-condcase`, `main.tex:400-413`). -/
theorem thm6_gerber_minEntropy_cond
    {Y₀ Y₁ : Type*} [MeasurableSpace Y₀] [MeasurableSpace Y₁]
    (μ₀ : Measure Y₀) (μ₁ : Measure Y₁) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (post₀ : Y₀ → PMF G) (post₁ : Y₁ → PMF G)
    (hpost₀ : ∀ g : G, Measurable fun y ↦ (post₀ y g).toReal)
    (hpost₁ : ∀ g : G, Measurable fun y ↦ (post₁ y g).toReal) :
    Real.exp (-condMinEntropy (μ₀.prod μ₁) (fun y ↦ pmfConv (post₀ y.1) (post₁ y.2))) ≤
      gerberBound (Real.exp (-condMinEntropy μ₀ post₀)) (Real.exp (-condMinEntropy μ₁ post₁)) := by
  rw [exp_neg_condMinEntropy (μ₀.prod μ₁) (measurable_pmfConv_toReal hpost₀ hpost₁),
    exp_neg_condMinEntropy μ₀ hpost₀, exp_neg_condMinEntropy μ₁ hpost₁]
  exact mapSuccessProb_pmfConv_le_gerberBound μ₀ μ₁ post₀ post₁ hpost₀ hpost₁

private noncomputable def pmfOfSimplex (e : Fin (Fintype.card G) ≃ G)
    (v : Fin (Fintype.card G) → ℝ) (hv : v ∈ probSimplex (Fintype.card G)) : PMF G :=
  PMF.ofFintype (fun g ↦ ENNReal.ofReal (v (e.symm g))) <| by
    rw [mem_probSimplex_iff] at hv
    rw [← ENNReal.ofReal_sum_of_nonneg (fun g _ ↦ hv.1 (e.symm g)),
      Equiv.sum_comp e.symm v, hv.2, ENNReal.ofReal_one]

omit [AddCommGroup G] in
private lemma pmfOfSimplex_toReal (e : Fin (Fintype.card G) ≃ G) (v : Fin (Fintype.card G) → ℝ)
    (hv : v ∈ probSimplex (Fintype.card G)) (g : G) :
    (pmfOfSimplex e v hv g).toReal = v (e.symm g) := by
  rw [pmfOfSimplex, PMF.ofFintype_apply, ENNReal.toReal_ofReal ((mem_probSimplex_iff.mp hv).1 _)]

private lemma maxProb_pmfOfSimplex_extremal (e : Fin (Fintype.card G) ≃ G) {p : ℝ}
    (hp_lo : (Fintype.card G : ℝ)⁻¹ ≤ p) (hp_hi : p ≤ 1) :
    maxProb (pmfOfSimplex e (extremalPmfVec (Fintype.card G) p ⌊p⁻¹⌋₊)
      (extremalPmfVec_mem_probSimplex Fintype.card_pos hp_lo)) = p := by
  have hp0 : 0 < p := lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) hp_lo
  have hanti : Antitone (extremalPmfVec (Fintype.card G) p ⌊p⁻¹⌋₊) :=
    extremalPmfVec_antitone (one_sub_floor_inv_mul_nonneg hp0) (one_sub_floor_inv_mul_lt hp0).le
  have hk1 : 1 ≤ ⌊p⁻¹⌋₊ := (floor_inv_bounds hp0 hp_hi).1
  have h0 : extremalPmfVec (Fintype.card G) p ⌊p⁻¹⌋₊ ⟨0, Fintype.card_pos⟩ = p := by
    simp [extremalPmfVec_apply, show 0 < ⌊p⁻¹⌋₊ by omega]
  apply le_antisymm
  · rw [maxProb_def]; refine Finset.sup'_le Finset.univ_nonempty _ fun g _ ↦ ?_
    rw [pmfOfSimplex_toReal]
    have hle := hanti (show (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card G)) ≤ e.symm g from
      Fin.le_def.mpr (Nat.zero_le _))
    rwa [h0] at hle
  · have h := le_maxProb (pmfOfSimplex e (extremalPmfVec (Fintype.card G) p ⌊p⁻¹⌋₊)
      (extremalPmfVec_mem_probSimplex Fintype.card_pos hp_lo)) (e ⟨0, Fintype.card_pos⟩)
    rwa [pmfOfSimplex_toReal, Equiv.symm_apply_apply, h0] at h

/-- **Optimality / Tightness of Theorem 6** (`main.tex:402`). -/
theorem thm6_gerber_minEntropy_tight
    {p q : ℝ} (hp_lo : (Fintype.card G : ℝ)⁻¹ ≤ p) (hp_hi : p ≤ 1)
    (hq_lo : (Fintype.card G : ℝ)⁻¹ ≤ q) (hq_hi : q ≤ 1) :
    ∃ P Q : PMF G,
      maxProb P = p ∧ maxProb Q = q ∧ maxProb (pmfConv P Q) = gerberBound p q := by
  let e : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
  let vp := extremalPmfVec (Fintype.card G) p ⌊p⁻¹⌋₊
  let vq := extremalPmfVec (Fintype.card G) q ⌊q⁻¹⌋₊
  let P := pmfOfSimplex e vp (extremalPmfVec_mem_probSimplex Fintype.card_pos hp_lo)
  let Q := pmfOfSimplex (e.trans (Equiv.neg G)) vq
    (extremalPmfVec_mem_probSimplex Fintype.card_pos hq_lo)
  have hP : maxProb P = p := maxProb_pmfOfSimplex_extremal e hp_lo hp_hi
  have hQ : maxProb Q = q := maxProb_pmfOfSimplex_extremal (e.trans (Equiv.neg G)) hq_lo hq_hi
  refine ⟨P, Q, hP, hQ, le_antisymm (by simpa [hP, hQ] using maxProb_pmfConv_le_gerberBound P Q) ?_⟩
  calc gerberBound p q = ∑ i : Fin (Fintype.card G), vp i * vq i :=
        (sum_extremalPmfVec_mul_extremalPmfVec Fintype.card_pos hp_lo hp_hi hq_lo hq_hi).symm
    _ = ∑ i : Fin (Fintype.card G), (P (0 + e i)).toReal * (Q (-e i)).toReal :=
        Finset.sum_congr rfl fun _ _ ↦ by simp [P, Q, pmfOfSimplex_toReal]
    _ = ∑ g : G, (P (0 + g)).toReal * (Q (-g)).toReal :=
        Equiv.sum_comp e (fun g ↦ (P (0 + g)).toReal * (Q (-g)).toReal)
    _ = (pmfConv P Q 0).toReal := (pmfConv_toReal P Q 0).symm
    _ ≤ maxProb (pmfConv P Q) := le_maxProb (pmfConv P Q) 0

end Theorem6

/-! ### 4. Theorem 7: Extension to $d + 1$ Summands -/

section Theorem7

/-- Base-case evaluation of `extendedBoundVal` at $r = 0$. -/
theorem extendedBoundVal_zero (k : ℕ) (p : Fin 1 → ℝ) : extendedBoundVal k 0 p = p 0 := by
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [extendedBoundVal_def, pow_zero, Fin.prod_univ_one]; field_simp [hk1]; ring

/-- Inductive recurrence for `extendedBoundVal`. -/
theorem extendedBoundVal_succ (k d : ℕ) (p : Fin (d + 2) → ℝ) :
    extendedBoundVal k (d + 1) p =
      (k : ℝ) * p (Fin.last (d + 1)) * extendedBoundVal k d (fun i ↦ p i.castSucc) +
        (1 - (k : ℝ) * p (Fin.last (d + 1))) *
          (1 - (k : ℝ) * extendedBoundVal k d (fun i ↦ p i.castSucc)) := by
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [gerberBound_affine_eq_centered, extendedBoundVal_def, extendedBoundVal_def,
    Fin.prod_univ_castSucc]
  set P : ℝ := ∏ i : Fin (d + 1), (((k : ℝ) + 1) * p i.castSucc - 1)
  have hinner : ((k : ℝ) + 1) *
      (((k : ℝ) + 1)⁻¹ + (k : ℝ) ^ d / ((k : ℝ) + 1) * P) - 1 = (k : ℝ) ^ d * P := by
    field_simp [hk1]; ring
  rw [hinner]; ring

/-- Closure of $[(k+1)^{-1}, k^{-1}]$ under `extendedBoundVal`. -/
theorem extendedBoundVal_mem_Icc {k : ℕ} (hk : 1 ≤ k) :
    ∀ {r : ℕ} {p : Fin (r + 1) → ℝ}, (∀ i, ((k : ℝ) + 1)⁻¹ ≤ p i ∧ p i ≤ (k : ℝ)⁻¹) →
      ((k : ℝ) + 1)⁻¹ ≤ extendedBoundVal k r p ∧ extendedBoundVal k r p ≤ (k : ℝ)⁻¹
  | 0, p, hp => by rw [extendedBoundVal_zero]; exact hp 0
  | d + 1, p, hp => by
    have hih := extendedBoundVal_mem_Icc hk (r := d) (fun i ↦ hp i.castSucc)
    have hlast := hp (Fin.last (d + 1))
    rw [extendedBoundVal_succ, ← gerberBound_eq_of_mem_Icc hk hlast.1 hlast.2 hih.1 hih.2]
    exact gerberBound_mem_Icc hk hlast.1 hlast.2 hih.1 hih.2

/-- Positivity of `extendedBoundVal` when all entries lie in $[(k+1)^{-1}, k^{-1}]$. -/
theorem extendedBoundVal_pos {k r : ℕ} {p : Fin (r + 1) → ℝ} (hk : 1 ≤ k)
    (hp : ∀ i, ((k : ℝ) + 1)⁻¹ ≤ p i ∧ p i ≤ (k : ℝ)⁻¹) : 0 < extendedBoundVal k r p :=
  lt_of_lt_of_le (inv_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1))
    (extendedBoundVal_mem_Icc hk hp).1

private lemma pmfConv_pure_zero {G : Type*} [AddCommGroup G] (p : PMF G) :
    pmfConv p (PMF.pure 0) = p := by simp only [pmfConv_def, PMF.pure_map, add_zero, PMF.bind_pure]

private lemma pmfConvFin_eq_fold {G : Type*} [AddCommGroup G]
    [Std.Commutative (pmfConv (G := G))] [Std.Associative (pmfConv (G := G))] :
    ∀ {d : ℕ} (ps : Fin (d + 1) → PMF G), pmfConvFin ps = Finset.univ.fold pmfConv (PMF.pure 0) ps
  | 0, ps => by
    rw [pmfConvFin_zero, show (Finset.univ : Finset (Fin 1)) = {0} by ext i; simp [Fin.eq_zero i],
      Finset.fold_singleton, pmfConv_pure_zero]
  | d + 1, ps => by
    have huniv : (Finset.univ : Finset (Fin (d + 2))) =
        insert (Fin.last (d + 1)) (Finset.univ.map Fin.castSuccEmb) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map,
        Fin.castSuccEmb_apply, true_and, true_iff]
      exact Fin.lastCases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) i
    rw [pmfConvFin_succ, pmfConvFin_eq_fold (fun i ↦ ps i.castSucc), huniv,
      Finset.fold_insert (by simp), Finset.fold_map, pmfConv_comm]; rfl

/-- Permutation invariance of iterated group convolution `pmfConvFin`. -/
theorem pmfConvFin_comp_perm {G : Type*} [AddCommGroup G] {d : ℕ}
    (ps : Fin (d + 1) → PMF G) (σ : Equiv.Perm (Fin (d + 1))) :
    pmfConvFin (ps ∘ σ) = pmfConvFin ps := by
  have : Std.Commutative (pmfConv (G := G)) := ⟨pmfConv_comm⟩
  have : Std.Associative (pmfConv (G := G)) := ⟨pmfConv_assoc⟩
  rw [pmfConvFin_eq_fold, pmfConvFin_eq_fold]
  have hmap : Finset.univ.map σ.toEmbedding = (Finset.univ : Finset (Fin (d + 1))) := by ext i; simp
  conv_rhs => rw [← hmap, Finset.fold_map]
  rfl

/-- Coordinate measurability of `pmfConvFin` on a product measurable space. -/
theorem measurable_pmfConvFin_toReal {G : Type*} [AddCommGroup G] [Finite G] :
    ∀ {d : ℕ} {Y : Fin (d + 1) → Type*} [∀ i, MeasurableSpace (Y i)] {post : ∀ i, Y i → PMF G},
      (∀ i g, Measurable fun y ↦ (post i y g).toReal) →
      ∀ g : G, Measurable fun y : ∀ i, Y i ↦ (pmfConvFin (fun i ↦ post i (y i)) g).toReal
  | 0, Y, _, post, hpost, g => by
    have heq : (fun y : ∀ i : Fin 1, Y i ↦ (pmfConvFin (fun i ↦ post i (y i)) g).toReal) =
        fun y ↦ (post 0 (y 0) g).toReal := by ext y; rw [pmfConvFin_zero]
    rw [heq]; exact (hpost 0 g).comp (measurable_pi_apply 0)
  | d + 1, Y, _, post, hpost, g => by
    have hinit := measurable_pmfConvFin_toReal (d := d) (post := fun i ↦ post i.castSucc)
      (fun i ↦ hpost i.castSucc)
    have heq : (fun y : ∀ i : Fin (d + 2), Y i ↦ (pmfConvFin (fun i ↦ post i (y i)) g).toReal) =
        (fun z : (∀ i : Fin (d + 1), Y i.castSucc) × Y (Fin.last (d + 1)) ↦
          (pmfConv (pmfConvFin (fun i ↦ post i.castSucc (z.1 i)))
            (post (Fin.last (d + 1)) z.2) g).toReal) ∘
        (fun y : ∀ i : Fin (d + 2), Y i ↦
          (fun i : Fin (d + 1) ↦ y i.castSucc, y (Fin.last (d + 1)))) := by
      ext y; simp only [Function.comp_apply, pmfConvFin_succ]
    rw [heq]
    exact (measurable_pmfConv_toReal hinit (hpost (Fin.last (d + 1))) g).comp
      ((measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc).prodMk
        (measurable_pi_apply (Fin.last (d + 1))))

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Permutation invariance of MAP success probability of `pmfConvFin` (WLOG ordering in Thm 7). -/
theorem mapSuccessProb_pmfConvFin_comp_perm {d : ℕ}
    {Y : Fin (d + 1) → Type*} [∀ i, MeasurableSpace (Y i)] (μ : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (μ i)] (post : ∀ i, Y i → PMF G) (σ : Equiv.Perm (Fin (d + 1))) :
    mapSuccessProb (Measure.pi fun i ↦ μ (σ i)) (fun y ↦ pmfConvFin fun i ↦ post (σ i) (y i)) =
      mapSuccessProb (Measure.pi μ) (fun y ↦ pmfConvFin fun i ↦ post i (y i)) := by
  rw [mapSuccessProb_def, mapSuccessProb_def,
    ← (MeasureTheory.measurePreserving_piCongrLeft μ σ).integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; congr 1
  rw [← pmfConvFin_comp_perm (fun i ↦ post i (MeasurableEquiv.piCongrLeft Y σ y i)) σ]
  congr 1; ext i; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_apply]

private lemma mapSuccessProb_pmfConvFin_congr {m n : ℕ}
    {Y : Fin m → Type*} [∀ i, MeasurableSpace (Y i)] (μ : ∀ i, Measure (Y i))
    (post : ∀ i, Y i → PMF G) {f g : Fin (n + 1) → Fin m} (h : f = g) :
    mapSuccessProb (Measure.pi fun i ↦ μ (f i)) (fun y ↦ pmfConvFin fun i ↦ post (f i) (y i)) =
      mapSuccessProb (Measure.pi fun i ↦ μ (g i))
        (fun y ↦ pmfConvFin fun i ↦ post (g i) (y i)) := by subst h; rfl

private lemma mapSuccessProb_pmfConvFin_succ_eq {d : ℕ}
    {Y : Fin (d + 2) → Type*} [∀ i, MeasurableSpace (Y i)] (μ : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (μ i)] (post : ∀ i, Y i → PMF G) :
    mapSuccessProb (Measure.pi μ) (fun y ↦ pmfConvFin fun i ↦ post i (y i)) =
      mapSuccessProb ((μ (Fin.last (d + 1))).prod
          (Measure.pi fun i : Fin (d + 1) ↦ μ ((Fin.last (d + 1)).succAbove i)))
        (fun z ↦ pmfConv (post (Fin.last (d + 1)) z.1)
          (pmfConvFin fun i : Fin (d + 1) ↦ post ((Fin.last (d + 1)).succAbove i) (z.2 i))) := by
  rw [mapSuccessProb_def, mapSuccessProb_def,
    ← (MeasureTheory.measurePreserving_piFinSuccAbove μ (Fin.last (d + 1))).integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [MeasurableEquiv.piFinSuccAbove_apply]; congr 1
  rw [pmfConvFin_succ, pmfConv_comm]
  exact congrArg (pmfConv (post (Fin.last (d + 1)) (y (Fin.last (d + 1)))))
    (congrArg pmfConvFin (funext fun i ↦
      congrArg (fun j ↦ post j (y j)) (congrFun Fin.succAbove_last.symm i)))

/-- Dropping trailing shares $r + 1, \ldots, d$ cannot decrease MAP success probability. -/
theorem mapSuccessProb_pmfConvFin_le_prefix :
    ∀ {d r : ℕ} (hr : r ≤ d) {Y : Fin (d + 1) → Type*} [∀ i, MeasurableSpace (Y i)]
      (μ : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (μ i)] (post : ∀ i, Y i → PMF G),
      (∀ i g, Measurable fun y ↦ (post i y g).toReal) →
      mapSuccessProb (Measure.pi μ) (fun y ↦ pmfConvFin fun i ↦ post i (y i)) ≤
        mapSuccessProb (Measure.pi fun i : Fin (r + 1) ↦ μ ⟨i.val, by omega⟩)
          (fun y ↦ pmfConvFin fun i : Fin (r + 1) ↦ post ⟨i.val, by omega⟩ (y i))
  | d, r, hr, Y, _, μ, _, post, hpost => by
    rcases hr.eq_or_lt with rfl | hlt
    · exact le_rfl
    · cases d with
      | zero => omega
      | succ m =>
        have hstep : mapSuccessProb (Measure.pi μ) (fun y ↦ pmfConvFin fun i ↦ post i (y i)) ≤
            mapSuccessProb (Measure.pi fun i : Fin (m + 1) ↦ μ i.castSucc)
              (fun y ↦ pmfConvFin fun i : Fin (m + 1) ↦ post i.castSucc (y i)) := by
          rw [mapSuccessProb_pmfConvFin_succ_eq]
          have hm := measurable_pmfConvFin_toReal (d := m)
            (post := fun i ↦ post ((Fin.last (m + 1)).succAbove i))
            (fun i ↦ hpost ((Fin.last (m + 1)).succAbove i))
          exact ((mapSuccessProb_pmfConv_le_gerberBound _ _ _ _ (hpost (Fin.last (m + 1))) hm).trans
            (gerberBound_le_right (mapSuccessProb_pos _ (hpost (Fin.last (m + 1))))
              (mapSuccessProb_pos _ hm) (mapSuccessProb_le_one _ hm))).trans_eq
            (mapSuccessProb_pmfConvFin_congr μ post Fin.succAbove_last)
        exact hstep.trans (mapSuccessProb_pmfConvFin_le_prefix (d := m) (r := r) (by omega)
          (fun i ↦ μ i.castSucc) (fun i ↦ post i.castSucc) (fun i ↦ hpost i.castSucc))

/-- **Theorem 7 (All-Shares-in-Interval Form)** (`thm:extended-gerber-infty`, `main.tex:499`). -/
theorem thm7_extended_gerber_cond_of_le_inv {k : ℕ} (hk : 1 ≤ k) :
    ∀ {d : ℕ} {Y : Fin (d + 1) → Type*} [∀ i, MeasurableSpace (Y i)]
      (μ : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (μ i)] (post : ∀ i, Y i → PMF G),
      (∀ i g, Measurable fun y ↦ (post i y g).toReal) →
      (∀ i : Fin (d + 1), ((k : ℝ) + 1)⁻¹ ≤ mapSuccessProb (μ i) (post i) ∧
          mapSuccessProb (μ i) (post i) ≤ (k : ℝ)⁻¹) →
      mapSuccessProb (Measure.pi μ) (fun y ↦ pmfConvFin fun i ↦ post i (y i)) ≤
        extendedBoundVal k d (fun i ↦ mapSuccessProb (μ i) (post i))
  | 0, Y, _, μ, _, post, _, _ => by
    rw [extendedBoundVal_zero, mapSuccessProb_def, mapSuccessProb_def]
    change ∫ y, maxProb (pmfConvFin fun i ↦ post i (y i)) ∂Measure.pi μ ≤
      ∫ y, maxProb (post (default : Fin 1) y) ∂μ (default : Fin 1)
    rw [← (MeasureTheory.measurePreserving_piUnique (ι := Fin 1) μ).integral_comp']
    exact le_of_eq (integral_congr_ae <| Filter.Eventually.of_forall fun _ ↦ by simp)
  | d + 1, Y, _, μ, _, post, hpost, hp => by
    set p : Fin (d + 2) → ℝ := fun i ↦ mapSuccessProb (μ i) (post i)
    have hm := measurable_pmfConvFin_toReal (d := d)
      (post := fun i ↦ post ((Fin.last (d + 1)).succAbove i))
      (fun i ↦ hpost ((Fin.last (d + 1)).succAbove i))
    have hih := thm7_extended_gerber_cond_of_le_inv hk (d := d)
      (fun i ↦ μ ((Fin.last (d + 1)).succAbove i)) (fun i ↦ post ((Fin.last (d + 1)).succAbove i))
      (fun i ↦ hpost ((Fin.last (d + 1)).succAbove i)) (fun i ↦ hp ((Fin.last (d + 1)).succAbove i))
    have hp_eq : (fun i : Fin (d + 1) ↦ mapSuccessProb (μ ((Fin.last (d + 1)).succAbove i))
        (post ((Fin.last (d + 1)).succAbove i))) = fun i ↦ p i.castSucc :=
      funext fun i ↦ congrArg p (congrFun Fin.succAbove_last i)
    rw [hp_eq] at hih
    have hB := extendedBoundVal_mem_Icc hk (p := fun i ↦ p i.castSucc) (fun i ↦ hp i.castSucc)
    have hlast := hp (Fin.last (d + 1))
    rw [mapSuccessProb_pmfConvFin_succ_eq]
    calc mapSuccessProb _ _ ≤ gerberBound (p (Fin.last (d + 1)))
            (mapSuccessProb (Measure.pi fun i ↦ μ ((Fin.last (d + 1)).succAbove i))
              (fun y ↦ pmfConvFin fun i ↦ post ((Fin.last (d + 1)).succAbove i) (y i))) :=
          mapSuccessProb_pmfConv_le_gerberBound _ _ _ _ (hpost (Fin.last (d + 1))) hm
      _ ≤ gerberBound (p (Fin.last (d + 1))) (extendedBoundVal k d (fun i ↦ p i.castSucc)) :=
          gerberBound_mono_right (mapSuccessProb_pos _ (hpost (Fin.last (d + 1))))
            (mapSuccessProb_le_one _ (hpost (Fin.last (d + 1)))) (mapSuccessProb_pos _ hm) hih
      _ = extendedBoundVal k (d + 1) p := by
          rw [gerberBound_eq_of_mem_Icc hk hlast.1 hlast.2 hB.1 hB.2, extendedBoundVal_succ]

/-- **Theorem 7 (Direct `mapSuccessProb` Form)** (`thm:extended-gerber-infty`, `main.tex:499`). -/
theorem thm7_extended_gerber_cond_exp {d : ℕ}
    {Y : Fin (d + 1) → Type*} [∀ i, MeasurableSpace (Y i)] (μ : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (μ i)] (post : ∀ i, Y i → PMF G)
    (hpost : ∀ i g, Measurable fun y ↦ (post i y g).toReal)
    (hmono : Monotone fun i ↦ mapSuccessProb (μ i) (post i)) (r : Fin (d + 1))
    (hr : mapSuccessProb (μ r) (post r) ≤ (⌊(mapSuccessProb (μ 0) (post 0))⁻¹⌋₊ : ℝ)⁻¹) :
    mapSuccessProb (Measure.pi μ) (fun y ↦ pmfConvFin fun i ↦ post i (y i)) ≤
      extendedBoundVal ⌊(mapSuccessProb (μ 0) (post 0))⁻¹⌋₊ r.val
        (fun i : Fin (r.val + 1) ↦
          mapSuccessProb (μ ⟨i.val, by omega⟩) (post ⟨i.val, by omega⟩)) := by
  set p : Fin (d + 1) → ℝ := fun i ↦ mapSuccessProb (μ i) (post i); set k : ℕ := ⌊(p 0)⁻¹⌋₊
  obtain ⟨hk1, hk_lo, _⟩ := floor_inv_bounds (mapSuccessProb_pos (μ 0) (hpost 0))
    (mapSuccessProb_le_one (μ 0) (hpost 0))
  have hprefix := mapSuccessProb_pmfConvFin_le_prefix (r := r.val) (Nat.le_of_lt_succ r.isLt)
    μ post hpost
  have hp_in : ∀ i : Fin (r.val + 1),
      ((k : ℝ) + 1)⁻¹ ≤ p ⟨i.val, by omega⟩ ∧ p ⟨i.val, by omega⟩ ≤ (k : ℝ)⁻¹ := fun i ↦
    ⟨hk_lo.le.trans (hmono (Fin.le_def.mpr (Nat.zero_le _))),
      (hmono (Fin.le_def.mpr (Nat.le_of_lt_succ i.isLt))).trans hr⟩
  exact hprefix.trans (thm7_extended_gerber_cond_of_le_inv hk1
    (fun i : Fin (r.val + 1) ↦ μ ⟨i.val, by omega⟩)
    (fun i : Fin (r.val + 1) ↦ post ⟨i.val, by omega⟩) (fun i ↦ hpost ⟨i.val, by omega⟩) hp_in)

/-- **Theorem 7 (Extension to $d + 1$ Summands)** (`thm:extended-gerber-infty`, `main.tex:499-505`,
`appendix.tex:99-119`). -/
theorem thm7_extended_gerber_cond {d : ℕ}
    {Y : Fin (d + 1) → Type*} [∀ i, MeasurableSpace (Y i)] (μ : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (μ i)] (post : ∀ i, Y i → PMF G)
    (hpost : ∀ i g, Measurable fun y ↦ (post i y g).toReal)
    (hmono : Monotone fun i ↦ Real.exp (-condMinEntropy (μ i) (post i))) :
    let p : Fin (d + 1) → ℝ := fun i ↦ Real.exp (-condMinEntropy (μ i) (post i))
    let k : ℕ := ⌊(p 0)⁻¹⌋₊
    ∃ r : Fin (d + 1),
      (∀ i : Fin (d + 1), p i ≤ (k : ℝ)⁻¹ ↔ i ≤ r) ∧
      -Real.log (extendedBoundVal k r.val (fun i : Fin (r.val + 1) ↦ p ⟨i.val, by omega⟩)) ≤
        condMinEntropy (Measure.pi μ) (fun y ↦ pmfConvFin fun i ↦ post i (y i)) := by
  dsimp only; simp_rw [exp_neg_condMinEntropy (μ _) (hpost _)] at hmono ⊢
  set p : Fin (d + 1) → ℝ := fun i ↦ mapSuccessProb (μ i) (post i); set k : ℕ := ⌊(p 0)⁻¹⌋₊
  set S : Finset (Fin (d + 1)) := Finset.univ.filter (fun i ↦ p i ≤ (k : ℝ)⁻¹)
  obtain ⟨_, _, hk_hi⟩ := floor_inv_bounds (mapSuccessProb_pos (μ 0) (hpost 0))
    (mapSuccessProb_le_one (μ 0) (hpost 0))
  have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hk_hi⟩⟩
  set r : Fin (d + 1) := S.max' hSne
  have hr_le : p r ≤ (k : ℝ)⁻¹ := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  refine ⟨r, fun i ↦ ⟨fun hi ↦ Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩),
      fun hir ↦ (hmono hir).trans hr_le⟩, ?_⟩
  rw [condMinEntropy_def, neg_le_neg_iff]
  exact Real.log_le_log (mapSuccessProb_pos (Measure.pi μ) (measurable_pmfConvFin_toReal hpost))
    (thm7_extended_gerber_cond_exp μ post hpost hmono r hr_le)

/-- **Theorem 7 (Unconditional All-Shares-in-Interval Form)**. -/
theorem thm7_extended_gerber_uncond_of_le_inv {k d : ℕ} (hk : 1 ≤ k) (ps : Fin (d + 1) → PMF G)
    (hp : ∀ i : Fin (d + 1), ((k : ℝ) + 1)⁻¹ ≤ maxProb (ps i) ∧ maxProb (ps i) ≤ (k : ℝ)⁻¹) :
    maxProb (pmfConvFin ps) ≤ extendedBoundVal k d (fun i ↦ maxProb (ps i)) := by
  have h := thm7_extended_gerber_cond_of_le_inv hk (Y := fun _ : Fin (d + 1) ↦ Unit)
    (fun _ ↦ Measure.dirac ()) (fun i _ ↦ ps i) (fun _ _ ↦ measurable_const)
    (by simpa [mapSuccessProb_def] using hp)
  simpa [mapSuccessProb_def] using h

end Theorem7

end Papers.arxiv_2305_06276
