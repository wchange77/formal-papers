module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Becker, Holger Hermanns, "Stability
   Checking of Markov Jump Linear Systems via Probabilistic Temporal Logic (Extended Version)",
   arXiv:2606.24880, https://arxiv.org/abs/2606.24880. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotics and Linear Independence of Jordan Cesàro Basis Sequences

This module establishes the scalar analytic backbone for Section 4 of `arXiv:2606.24880`: the
asymptotic expansions and linear independence of the Cesàro means
`(k + 1)⁻¹ ∑_{i=0}^k choose(i, d) λ^{i - d}` arising from the `d`-th superdiagonal of powers of a
complex Jordan block `J_m(λ)^i`.

## Main definitions

* `Papers.arxiv_2606_24880.IsDivergingJordanPair`: predicate `1 < ‖λ‖ ∨ (‖λ‖ = 1 ∧ 1 ≤ d)`.
* `Papers.arxiv_2606_24880.jordanPartialSum`: partial sum `∑_{i=0}^k choose(i, d) λ^{i - d}`.
* `Papers.arxiv_2606_24880.jordanCesaro`: Cesàro mean `(k + 1)⁻¹ · jordanPartialSum λ d k`.

## Main results

* `Papers.arxiv_2606_24880.vanish_of_tendsto_sum_unit_circle`: distinct unit-circle exponentials
  are linearly independent modulo `o(1)`.
* `Papers.arxiv_2606_24880.tendsto_jordanCesaro_asymptotic_gt_one`,
  `Papers.arxiv_2606_24880.tendsto_jordanCesaro_asymptotic_unit_circle`,
  `Papers.arxiv_2606_24880.tendsto_jordanCesaro_asymptotic_one`: exact leading asymptotics.
* `Papers.arxiv_2606_24880.jordanCesaro_linear_independence`: no nontrivial linear combination
  of diverging Jordan Cesàro sequences can converge.
-/

public section

namespace Papers.arxiv_2606_24880

open Filter Topology

/-- Predicate identifying eigenvalue/superdiagonal pairs `(λ, d)` whose Jordan Cesàro sequence
diverges: either `‖λ‖ > 1` (any `d ≥ 0`) or `‖λ‖ = 1` with `d ≥ 1`. -/
def IsDivergingJordanPair (lam : ℂ) (d : ℕ) : Prop :=
  1 < ‖lam‖ ∨ (‖lam‖ = 1 ∧ 1 ≤ d)

/-- Characterization of `IsDivergingJordanPair`. -/
theorem isDivergingJordanPair_iff (lam : ℂ) (d : ℕ) :
    IsDivergingJordanPair lam d ↔ 1 < ‖lam‖ ∨ (‖lam‖ = 1 ∧ 1 ≤ d) := by
  unfold IsDivergingJordanPair; rfl

/-- Partial sum `∑_{i=0}^k choose(i, d) λ^{i - d}` arising from the `d`-th superdiagonal of
`J_m(λ)^i`. -/
def jordanPartialSum (lam : ℂ) (d k : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (k + 1), (Nat.choose i d : ℂ) * lam ^ (i - d)

/-- Cesàro mean `(k + 1)⁻¹ ∑_{i=0}^k choose(i, d) λ^{i - d}` of the `d`-th superdiagonal of
`J_m(λ)^i`. -/
noncomputable def jordanCesaro (lam : ℂ) (d k : ℕ) : ℂ :=
  ((k + 1 : ℂ)⁻¹) * jordanPartialSum lam d k

/-- Expanded sum formula for `jordanCesaro`. -/
theorem jordanCesaro_eq (lam : ℂ) (d k : ℕ) :
    jordanCesaro lam d k =
      ((k + 1 : ℂ)⁻¹) * ∑ i ∈ Finset.range (k + 1), (Nat.choose i d : ℂ) * lam ^ (i - d) := by
  unfold jordanCesaro jordanPartialSum; rfl

private theorem tendsto_finset_sum_complex {α : Type*} (s : Finset α) {f : α → ℕ → ℂ}
    {l : α → ℂ} (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (l a))) :
    Tendsto (fun k ↦ ∑ a ∈ s, f a k) atTop (𝓝 (∑ a ∈ s, l a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem tendsto_finset_prod_real {α : Type*} (s : Finset α) {f : α → ℕ → ℝ}
    {l : α → ℝ} (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (l a))) :
    Tendsto (fun k ↦ ∏ a ∈ s, f a k) atTop (𝓝 (∏ a ∈ s, l a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem tendsto_ofReal_zero {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun k ↦ (f k : ℂ)) atTop (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto 0).comp hf
  rw [Complex.ofReal_zero] at h
  exact h

private theorem tendsto_ofReal_one {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 1)) :
    Tendsto (fun k ↦ (f k : ℂ)) atTop (𝓝 1) := by
  have h := (Complex.continuous_ofReal.tendsto 1).comp hf
  rw [Complex.ofReal_one] at h
  exact h

private theorem tendsto_cesaro_geom_zero {z : ℂ} (hz1 : ‖z‖ ≤ 1) (hzne : z ≠ 1) :
    Tendsto (fun N : ℕ ↦ ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, z ^ k) atTop (𝓝 0) := by
  have hnorm : ∀ N : ℕ, 1 ≤ N →
      ‖((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, z ^ k‖ ≤ (2 / ‖z - 1‖) * (N : ℝ)⁻¹ := by
    intro N hN
    rw [geom_sum_eq hzne, norm_mul, norm_inv, norm_div, Complex.norm_natCast]
    have hnum : ‖z ^ N - 1‖ ≤ 2 := by
      calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖z‖ ^ N + 1 := by rw [norm_pow, norm_one]
        _ ≤ 1 ^ N + 1 := by grw [hz1]
        _ = 2 := by ring
    have hden : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzne)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    calc (N : ℝ)⁻¹ * (‖z ^ N - 1‖ / ‖z - 1‖)
        ≤ (N : ℝ)⁻¹ * (2 / ‖z - 1‖) := by gcongr
      _ = (2 / ‖z - 1‖) * (N : ℝ)⁻¹ := mul_comm _ _
  have hlim : Tendsto (fun N : ℕ ↦ (2 / ‖z - 1‖) * (N : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 / ‖z - 1‖)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact hnorm N hN

/-- Distinct complex numbers on the unit circle are linearly independent modulo sequences tending
to `0`: if `∑_{u ∈ S} c u * u ^ k → 0` with `‖u‖ = 1` for all `u ∈ S`, then `c u = 0` for all
`u ∈ S`. -/
theorem vanish_of_tendsto_sum_unit_circle (S : Finset ℂ) (hunit : ∀ u ∈ S, ‖u‖ = 1)
    (c : ℂ → ℂ) (hlim : Tendsto (fun k : ℕ ↦ ∑ u ∈ S, c u * u ^ k) atTop (𝓝 0)) :
    ∀ u ∈ S, c u = 0 := by
  intro u₀ hu₀
  have hu₀_norm : ‖u₀‖ = 1 := hunit u₀ hu₀
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ by simp [h] at hu₀_norm
  have hrot : Tendsto (fun k : ℕ ↦ u₀⁻¹ ^ k * ∑ u ∈ S, c u * u ^ k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero] at hlim ⊢
    refine hlim.congr fun k ↦ ?_
    rw [norm_mul, norm_pow, norm_inv, hu₀_norm, inv_one, one_pow, one_mul]
  have hces := Filter.Tendsto.cesaro_smul hrot
  have hces' : Tendsto (fun N : ℕ ↦
      ∑ u ∈ S, c u * (((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, (u * u₀⁻¹) ^ k)) atTop (𝓝 0) := by
    refine hces.congr fun N ↦ ?_
    rw [Complex.real_smul]
    simp only [Complex.ofReal_inv, Complex.ofReal_natCast, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow]
    ring
  have hterm : ∀ u ∈ S, Tendsto
      (fun N : ℕ ↦ c u * (((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, (u * u₀⁻¹) ^ k))
      atTop (𝓝 (if u = u₀ then c u₀ else 0)) := by
    intro u hu
    by_cases heq : u = u₀
    · subst heq
      simp only [↓reduceIte, mul_inv_cancel₀ hu₀_ne, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with N hN
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      rw [inv_mul_cancel₀ hNc, mul_one]
    · simp only [heq, ↓reduceIte]
      have hz1 : ‖u * u₀⁻¹‖ ≤ 1 := by
        rw [norm_mul, norm_inv, hunit u hu, hu₀_norm, inv_one, mul_one]
      have hzne : u * u₀⁻¹ ≠ 1 := fun h ↦ by
        apply heq
        calc u = u * u₀⁻¹ * u₀ := by rw [mul_assoc, inv_mul_cancel₀ hu₀_ne, mul_one]
          _ = 1 * u₀ := by rw [h]
          _ = u₀ := one_mul u₀
      simpa using (tendsto_cesaro_geom_zero hz1 hzne).const_mul (c u)
  have hsumLim := tendsto_finset_sum_complex S hterm
  have hval : ∑ u ∈ S, (if u = u₀ then c u₀ else 0) = c u₀ := by simp [hu₀]
  rw [hval] at hsumLim
  exact tendsto_nhds_unique hsumLim hces'

/-- `jordanCesaro 1 0 k = 1` for all `k`. -/
@[simp]
theorem jordanCesaro_one_zero (k : ℕ) : jordanCesaro 1 0 k = 1 := by
  unfold jordanCesaro jordanPartialSum
  simp only [Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, Nat.cast_add]
  have hne : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  exact inv_mul_cancel₀ hne

/-- Hockey-stick identity for `jordanPartialSum 1 d k`. -/
theorem jordanPartialSum_one (d k : ℕ) :
    jordanPartialSum 1 d k = (Nat.choose (k + 1) (d + 1) : ℂ) := by
  unfold jordanPartialSum
  induction k with
  | zero =>
    cases d with
    | zero => simp
    | succ d' => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < d' + 2)]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, one_pow, mul_one, ← Nat.cast_add, add_comm,
      ← Nat.choose_succ_succ]

/-- For `‖λ‖ = 1` and `λ ≠ 1`, the `0`-th diagonal Cesàro mean converges to `0`. -/
theorem tendsto_jordanCesaro_zero_of_norm_eq_one_ne_one {lam : ℂ} (h1 : ‖lam‖ = 1)
    (hne : lam ≠ 1) : Tendsto (jordanCesaro lam 0) atTop (𝓝 0) := by
  have h0 := tendsto_cesaro_geom_zero h1.le hne
  have hshift := h0.comp (tendsto_add_atTop_nat 1)
  refine hshift.congr fun k ↦ ?_
  unfold jordanCesaro jordanPartialSum
  simp

/-- For `‖λ‖ < 1`, every Jordan Cesàro sequence converges to `0`. -/
theorem tendsto_jordanCesaro_zero_of_norm_lt_one {lam : ℂ} (hlam : ‖lam‖ < 1) (d : ℕ) :
    Tendsto (jordanCesaro lam d) atTop (𝓝 0) := by
  have hterm : Tendsto (fun i : ℕ ↦ (Nat.choose i d : ℂ) * lam ^ (i - d)) atTop (𝓝 0) := by
    by_cases h0 : lam = 0
    · subst h0
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop d] with i hi
      have hpos : i - d ≠ 0 := Nat.sub_ne_zero_of_lt hi
      simp [zero_pow hpos]
    · have hnorm_pos : 0 < ‖lam‖ := norm_pos_iff.mpr h0
      have hdom : Tendsto (fun i : ℕ ↦ (‖lam‖ ^ d)⁻¹ * ((i : ℝ) ^ d * ‖lam‖ ^ i))
          atTop (𝓝 0) := by
        simpa using (tendsto_pow_const_mul_const_pow_of_lt_one d hnorm_pos.le hlam).const_mul
          (‖lam‖ ^ d)⁻¹
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
      filter_upwards [eventually_ge_atTop d] with i hi
      rw [norm_mul, Complex.norm_natCast, norm_pow]
      have hch : (Nat.choose i d : ℝ) ≤ (i : ℝ) ^ d := by
        exact_mod_cast Nat.choose_le_pow i d
      have hpow : ‖lam‖ ^ (i - d) = (‖lam‖ ^ d)⁻¹ * ‖lam‖ ^ i := by
        have hne : ‖lam‖ ^ d ≠ 0 := pow_ne_zero d hnorm_pos.ne'
        symm
        rw [inv_mul_eq_iff_eq_mul₀ hne, ← pow_add, Nat.add_sub_of_le hi]
      rw [hpow]
      calc (Nat.choose i d : ℝ) * ((‖lam‖ ^ d)⁻¹ * ‖lam‖ ^ i)
          ≤ (i : ℝ) ^ d * ((‖lam‖ ^ d)⁻¹ * ‖lam‖ ^ i) := by gcongr
        _ = (‖lam‖ ^ d)⁻¹ * ((i : ℝ) ^ d * ‖lam‖ ^ i) := by ring
  have hces := (Filter.Tendsto.cesaro_smul hterm).comp (tendsto_add_atTop_nat 1)
  refine hces.congr fun k ↦ ?_
  unfold jordanCesaro jordanPartialSum
  simp only [Function.comp_apply, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Nat.cast_add, Nat.cast_one]

/-- Exact Pascal recursion for Jordan partial sums:
`(λ - 1) · S_{d+1}(k+1) = choose(k+1, d+1) · λ^{k+1-d} - S_d(k)`. -/
theorem mul_sub_one_jordanPartialSum_succ (lam : ℂ) (d k : ℕ) :
    (lam - 1) * jordanPartialSum lam (d + 1) (k + 1) =
      (Nat.choose (k + 1) (d + 1) : ℂ) * lam ^ (k + 1 - d) - jordanPartialSum lam d k := by
  induction k with
  | zero =>
    unfold jordanPartialSum
    cases d with
    | zero => simp [Finset.sum_range_succ]
    | succ d' =>
      have hc0 : Nat.choose 0 (d' + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hc1 : Nat.choose 1 (d' + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hc2 : Nat.choose 0 (d' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [Finset.sum_range_succ, hc0, hc1, hc2]
  | succ k ih =>
    have hL : jordanPartialSum lam (d + 1) (k + 2) =
        jordanPartialSum lam (d + 1) (k + 1) +
          (Nat.choose (k + 2) (d + 1) : ℂ) * lam ^ (k + 1 - d) := by
      unfold jordanPartialSum
      rw [Finset.sum_range_succ]
      simp [Nat.succ_sub_succ]
    have hR : jordanPartialSum lam d (k + 1) =
        jordanPartialSum lam d k + (Nat.choose (k + 1) d : ℂ) * lam ^ (k + 1 - d) := by
      unfold jordanPartialSum
      rw [Finset.sum_range_succ]
    rw [hL, mul_add, ih, hR]
    by_cases hkd : d ≤ k + 1
    · have hpow : lam ^ (k + 2 - d) = lam * lam ^ (k + 1 - d) := by
        have hsub : k + 2 - d = (k + 1 - d) + 1 := by omega
        rw [hsub, pow_succ']
      rw [hpow, Nat.choose_succ_succ (k + 1) d, Nat.cast_add]
      ring
    · have hc1 : Nat.choose (k + 1) (d + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hc2 : Nat.choose (k + 2) (d + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hc3 : Nat.choose (k + 1) d = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hc1, hc2, hc3]

private theorem tendsto_choose_mul_factorial_div_pow (d : ℕ) :
    Tendsto (fun k : ℕ ↦ (Nat.choose k d : ℝ) * (d.factorial : ℝ) / (k : ℝ) ^ d)
      atTop (𝓝 1) := by
  have hprod : ∀ k : ℕ, d ≤ k →
      (Nat.choose k d : ℝ) * (d.factorial : ℝ) / (k : ℝ) ^ d =
        ∏ j ∈ Finset.range d, (1 - (j : ℝ) / (k : ℝ)) := by
    intro k hk
    have hdesc : (Nat.descFactorial k d : ℝ) = (Nat.choose k d : ℝ) * (d.factorial : ℝ) := by
      have h : (Nat.descFactorial k d : ℝ) = (d.factorial : ℝ) * (Nat.choose k d : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose k d
      linarith
    rw [← hdesc]
    clear hdesc
    induction d generalizing k with
    | zero => simp
    | succ d' ih =>
      have hk' : d' ≤ k := Nat.le_of_succ_le hk
      rw [Nat.descFactorial_succ, Finset.prod_range_succ, pow_succ, Nat.cast_mul]
      have hkpos : (k : ℝ) ≠ 0 := by
        have : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ d') hk
        exact Nat.cast_ne_zero.mpr this.ne'
      have hsub : ((k - d' : ℕ) : ℝ) / (k : ℝ) = 1 - (d' : ℝ) / (k : ℝ) := by
        rw [Nat.cast_sub hk', sub_div, div_self hkpos]
      rw [← hsub, ← ih k hk']
      ring
  have hlim : Tendsto (fun k : ℕ ↦ ∏ j ∈ Finset.range d, (1 - (j : ℝ) / (k : ℝ)))
      atTop (𝓝 1) := by
    have h1 : (1 : ℝ) = ∏ _j ∈ Finset.range d, (1 : ℝ) := by simp
    rw [h1]
    refine tendsto_finset_prod_real (Finset.range d) fun j _ ↦ ?_
    have hj : Tendsto (fun k : ℕ ↦ (j : ℝ) / (k : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (j : ℝ)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hj
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop d] with k hk
  exact (hprod k hk).symm

private theorem tendsto_nat_div_succ :
    Tendsto (fun k : ℕ ↦ (k : ℝ) / (k + 1 : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - ((k + 1 : ℝ)⁻¹)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by simp)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  refine h1.congr fun k ↦ ?_
  have hne : (k + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hne]
  ring

private theorem tendsto_pow_succ_div_pow (d : ℕ) :
    Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ) ^ d) / ((k : ℝ) ^ d)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k : ℕ ↦ (1 + (k : ℝ)⁻¹) ^ d) atTop (𝓝 1) := by
    have hinv : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).pow d
  refine h1.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with k hk
  have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [← div_pow, add_div, div_self hkne, one_div]

/-- Leading asymptotic of `jordanCesaro lam d k` for `1 < ‖lam‖`:
`jordanCesaro lam d k / (‖lam‖^(k+1) * k^d / ((k+1) * d!))`
is asymptotic to `(lam / ‖lam‖)^(k+1) / (lam^d (lam - 1))`. -/
theorem tendsto_jordanCesaro_asymptotic_gt_one {lam : ℂ} (hlam : 1 < ‖lam‖) (d : ℕ) :
    Tendsto (fun k : ℕ ↦
      jordanCesaro lam d k /
        (((‖lam‖ ^ (k + 1) * (k : ℝ) ^ d / ((k + 1 : ℝ) * (d.factorial : ℝ)) : ℝ) : ℂ)) -
      (lam / (‖lam‖ : ℂ)) ^ (k + 1) * (lam ^ d * (lam - 1))⁻¹) atTop (𝓝 0) := by
  have hRpos : 0 < ‖lam‖ := lt_trans zero_lt_one hlam
  have hlam_ne : lam ≠ 0 := norm_pos_iff.mp hRpos
  have hsub_ne : lam - 1 ≠ 0 := by
    intro h
    have heq : lam = 1 := sub_eq_zero.mp h
    rw [heq, norm_one] at hlam
    exact lt_irrefl 1 hlam
  have hne1 : lam ≠ 1 := sub_ne_zero.mp hsub_ne
  induction d with
  | zero =>
    have hdecay : Tendsto (fun k : ℕ ↦ ((‖lam‖ : ℂ) ^ (k + 1) * (lam - 1))⁻¹) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hinv1 : ‖lam‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
      have hpow : Tendsto (fun k : ℕ ↦ ‖lam - 1‖⁻¹ * (‖lam‖⁻¹) ^ (k + 1)) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hRpos.le) hinv1).comp
          (tendsto_add_atTop_nat 1)).const_mul ‖lam - 1‖⁻¹
      refine hpow.congr fun k ↦ ?_
      rw [norm_inv, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hRpos.le,
        mul_inv, inv_pow, mul_comm]
    have hneg : Tendsto (fun k : ℕ ↦ -((‖lam‖ : ℂ) ^ (k + 1) * (lam - 1))⁻¹) atTop (𝓝 0) := by
      simpa using hdecay.neg
    refine hneg.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with k _
    unfold jordanCesaro jordanPartialSum
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, mul_one, pow_zero,
      Nat.factorial_zero, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_natCast, geom_sum_eq hne1]
    have hkn : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hRn : ((‖lam‖ : ℂ) ^ (k + 1)) ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hRpos.ne')
    rw [div_pow]
    field_simp [hkn, hRn, hsub_ne]
    ring
  | succ d ih =>
    have hshift : Tendsto (fun k : ℕ ↦
        jordanCesaro lam (d + 1) (k + 1) /
          (((‖lam‖ ^ (k + 2) * ((k + 1 : ℕ) : ℝ) ^ (d + 1) /
            (((k + 1 : ℕ) + 1 : ℝ) * ((d + 1).factorial : ℝ)) : ℝ) : ℂ)) -
        (lam / (‖lam‖ : ℂ)) ^ (k + 2) * (lam ^ (d + 1) * (lam - 1))⁻¹) atTop (𝓝 0) := by
      have hch : Tendsto (fun k : ℕ ↦
          (((Nat.choose (k + 1) (d + 1) : ℝ) * ((d + 1).factorial : ℝ) /
              ((k + 1 : ℕ) : ℝ) ^ (d + 1) - 1 : ℝ) : ℂ) *
            ((lam / (‖lam‖ : ℂ)) ^ (k + 2) * (lam ^ (d + 1) * (lam - 1))⁻¹)) atTop (𝓝 0) := by
        have hc0 : Tendsto (fun k : ℕ ↦
            (Nat.choose (k + 1) (d + 1) : ℝ) * ((d + 1).factorial : ℝ) /
              ((k + 1 : ℕ) : ℝ) ^ (d + 1) - 1) atTop (𝓝 0) := by
          simpa using ((tendsto_choose_mul_factorial_div_pow (d + 1)).comp
            (tendsto_add_atTop_nat 1)).sub_const 1
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hbd : Tendsto (fun k : ℕ ↦
            |(Nat.choose (k + 1) (d + 1) : ℝ) * ((d + 1).factorial : ℝ) /
              ((k + 1 : ℕ) : ℝ) ^ (d + 1) - 1| * ‖(lam ^ (d + 1) * (lam - 1))⁻¹‖)
            atTop (𝓝 0) := by
          simpa [Real.norm_eq_abs] using hc0.norm.mul_const ‖(lam ^ (d + 1) * (lam - 1))⁻¹‖
        refine hbd.congr fun k ↦ ?_
        have hunit : ‖lam / (‖lam‖ : ℂ)‖ = 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hRpos.le, div_self hRpos.ne']
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hunit, one_pow,
          one_mul]
      have hprev_bd : Tendsto (fun k : ℕ ↦
          jordanCesaro lam d k /
            (((‖lam‖ ^ (k + 1) * (k : ℝ) ^ d / ((k + 1 : ℝ) * (d.factorial : ℝ)) : ℝ) : ℂ)) *
          (((((d + 1 : ℝ) / (‖lam‖ * (k + 1 : ℝ))) *
              (((k : ℝ) / (k + 1 : ℝ)) ^ d) : ℝ) : ℂ) *
            (lam - 1)⁻¹)) atTop (𝓝 0) := by
        have hscale : Tendsto (fun k : ℕ ↦
            ((((d + 1 : ℝ) / (‖lam‖ * (k + 1 : ℝ))) *
              (((k : ℝ) / (k + 1 : ℝ)) ^ d) : ℝ) : ℂ) *
              (lam - 1)⁻¹) atTop (𝓝 0) := by
          have hr1 : Tendsto (fun k : ℕ ↦ (d + 1 : ℝ) / (‖lam‖ * (k + 1 : ℝ))) atTop (𝓝 0) := by
            have hinv : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp
                ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
                  simp)
            simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
              hinv.const_mul ((d + 1 : ℝ) / ‖lam‖)
          have hr2 : Tendsto (fun k : ℕ ↦ ((k : ℝ) / (k + 1 : ℝ)) ^ d) atTop (𝓝 1) := by
            simpa using tendsto_nat_div_succ.pow d
          have hr : Tendsto (fun k : ℕ ↦
              ((d + 1 : ℝ) / (‖lam‖ * (k + 1 : ℝ))) * (((k : ℝ) / (k + 1 : ℝ)) ^ d))
              atTop (𝓝 0) := by
            simpa using hr1.mul hr2
          have hC := tendsto_ofReal_zero hr
          have hm := hC.mul_const (lam - 1)⁻¹
          rw [zero_mul] at hm
          exact hm
        have hbd_ih : Tendsto (fun k : ℕ ↦
            (jordanCesaro lam d k /
              (((‖lam‖ ^ (k + 1) * (k : ℝ) ^ d / ((k + 1 : ℝ) * (d.factorial : ℝ)) : ℝ) : ℂ)) -
            (lam / (‖lam‖ : ℂ)) ^ (k + 1) * (lam ^ d * (lam - 1))⁻¹) *
            (((((d + 1 : ℝ) / (‖lam‖ * (k + 1 : ℝ))) *
              (((k : ℝ) / (k + 1 : ℝ)) ^ d) : ℝ) : ℂ) *
              (lam - 1)⁻¹)) atTop (𝓝 0) := by
          have hm := ih.mul hscale
          rw [mul_zero] at hm
          exact hm
        have hbd_main : Tendsto (fun k : ℕ ↦
            ((lam / (‖lam‖ : ℂ)) ^ (k + 1) * (lam ^ d * (lam - 1))⁻¹) *
            (((((d + 1 : ℝ) / (‖lam‖ * (k + 1 : ℝ))) *
              (((k : ℝ) / (k + 1 : ℝ)) ^ d) : ℝ) : ℂ) *
              (lam - 1)⁻¹)) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero] at hscale ⊢
          have hunit : ‖lam / (‖lam‖ : ℂ)‖ = 1 := by
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hRpos.le, div_self hRpos.ne']
          have hm := hscale.const_mul ‖(lam ^ d * (lam - 1))⁻¹‖
          rw [mul_zero] at hm
          refine hm.congr fun k ↦ ?_
          symm
          rw [norm_mul, norm_mul, norm_pow, hunit, one_pow, one_mul]
        have hadd := hbd_ih.add hbd_main
        rw [add_zero] at hadd
        refine hadd.congr fun k ↦ ?_
        ring
      have hdiff := hch.sub hprev_bd
      rw [sub_zero] at hdiff
      refine hdiff.congr' ?_
      filter_upwards [eventually_ge_atTop (d + 1)] with k hk
      have hrec := mul_sub_one_jordanPartialSum_succ lam d k
      have hS : jordanPartialSum lam (d + 1) (k + 1) =
          ((Nat.choose (k + 1) (d + 1) : ℂ) * lam ^ (k + 1 - d) - jordanPartialSum lam d k) /
            (lam - 1) :=
        eq_div_of_mul_eq hsub_ne (by rw [mul_comm]; exact hrec)
      have hlam_pow : lam ^ (k + 1 - d) = lam ^ (k + 2) * (lam ^ (d + 1))⁻¹ := by
        have hne : lam ^ (d + 1) ≠ 0 := pow_ne_zero _ hlam_ne
        rw [eq_mul_inv_iff_mul_eq₀ hne, ← pow_add]
        congr 1; omega
      unfold jordanCesaro
      rw [hS, hlam_pow]
      have hkpos : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hk2 : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
      have hRne : (‖lam‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRpos.ne'
      have hlamd : lam ^ (d + 1) ≠ 0 := pow_ne_zero _ hlam_ne
      have hdfac : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      have hkd_ne : ((k : ℂ) ^ d) ≠ 0 := pow_ne_zero d hkpos
      have hk1d_ne : (((k : ℂ) + 1) ^ (d + 1)) ≠ 0 := pow_ne_zero _ hk1
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub,
        Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast, div_pow]
      have hk11 : (k : ℂ) + 1 + 1 = (k : ℂ) + 2 := by ring
      rw [hk11]
      have hRpow : (‖lam‖ : ℂ) ^ (k + 2) ≠ 0 := pow_ne_zero _ hRne
      have hRpow1 : (‖lam‖ : ℂ) ^ (k + 1) ≠ 0 := pow_ne_zero _ hRne
      have hRstep : (‖lam‖ : ℂ) ^ (k + 2) = (‖lam‖ : ℂ) ^ (k + 1) * (‖lam‖ : ℂ) := by
        rw [pow_succ]
      have hd1ne : ((d : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
      have hk1d0_ne : ((k : ℂ) + 1) ^ d ≠ 0 := pow_ne_zero d hk1
      field_simp [hkpos, hk1, hk2, hRne, hlamd, hdfac, hkd_ne, hk1d_ne, hk1d0_ne, hRpow, hRpow1,
        hsub_ne, hd1ne]
      rw [hRstep, pow_succ ((k : ℂ) + 1) d]
      ring
    exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- Leading asymptotic of `jordanCesaro lam (d + 1) k` for `‖lam‖ = 1, lam ≠ 1`:
`jordanCesaro lam (d + 1) k / (k^d / (d + 1)!) - lam^(k+1) / (lam^(d+1) (lam - 1)) → 0`. -/
theorem tendsto_jordanCesaro_asymptotic_unit_circle {lam : ℂ} (h1 : ‖lam‖ = 1) (hne : lam ≠ 1)
    (d : ℕ) :
    Tendsto (fun k : ℕ ↦
      jordanCesaro lam (d + 1) k /
        ((((k : ℝ) ^ d / ((d + 1).factorial : ℝ) : ℝ) : ℂ)) -
      lam ^ (k + 1) * (lam ^ (d + 1) * (lam - 1))⁻¹) atTop (𝓝 0) := by
  have hlam_ne : lam ≠ 0 := fun h ↦ by simp [h] at h1
  have hsub_ne : lam - 1 ≠ 0 := sub_ne_zero.mpr hne
  induction d with
  | zero =>
    have hshift : Tendsto (fun k : ℕ ↦
        jordanCesaro lam 1 (k + 1) /
          ((((((k + 1 : ℕ) : ℝ) ^ 0 / ((0 + 1).factorial : ℝ)) : ℝ) : ℂ)) -
        lam ^ (k + 2) * (lam ^ 1 * (lam - 1))⁻¹) atTop (𝓝 0) := by
      have h1_term : Tendsto (fun k : ℕ ↦
          ((((k + 1 : ℝ) / (k + 2 : ℝ) - 1 : ℝ) : ℂ)) * (lam ^ (k + 1) * (lam - 1)⁻¹))
          atTop (𝓝 0) := by
        have hr : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ) / (k + 2 : ℝ) - 1) atTop (𝓝 0) := by
          have hs : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ) / (k + 2 : ℝ)) atTop (𝓝 1) := by
            refine (tendsto_nat_div_succ.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ ?_
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
          simpa using hs.sub_const 1
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hbd : Tendsto (fun k : ℕ ↦ |(k + 1 : ℝ) / (k + 2 : ℝ) - 1| * ‖(lam - 1)⁻¹‖)
            atTop (𝓝 0) := by
          simpa [Real.norm_eq_abs] using hr.norm.mul_const ‖(lam - 1)⁻¹‖
        refine hbd.congr fun k ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, h1, one_pow,
          one_mul]
      have h2_term : Tendsto (fun k : ℕ ↦
          jordanCesaro lam 0 k * (((k + 1 : ℝ) / (k + 2 : ℝ) : ℝ) : ℂ) * (lam - 1)⁻¹)
          atTop (𝓝 0) := by
        have hc0 := tendsto_jordanCesaro_zero_of_norm_eq_one_ne_one h1 hne
        have hs : Tendsto (fun k : ℕ ↦ (((k + 1 : ℝ) / (k + 2 : ℝ) : ℝ) : ℂ)) atTop (𝓝 1) := by
          have hr : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ) / (k + 2 : ℝ)) atTop (𝓝 1) := by
            refine (tendsto_nat_div_succ.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ ?_
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
          exact tendsto_ofReal_one hr
        have hm := (hc0.mul hs).mul_const (lam - 1)⁻¹
        simp only [zero_mul] at hm
        exact hm
      have hdiff := h1_term.sub h2_term
      rw [sub_zero] at hdiff
      refine hdiff.congr fun k ↦ ?_
      have hrec := mul_sub_one_jordanPartialSum_succ lam 0 k
      have hS : jordanPartialSum lam 1 (k + 1) =
          ((Nat.choose (k + 1) 1 : ℂ) * lam ^ (k + 1) - jordanPartialSum lam 0 k) / (lam - 1) :=
        eq_div_of_mul_eq hsub_ne (by rw [mul_comm]; simpa using hrec)
      unfold jordanCesaro
      rw [hS]
      have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hk2 : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
      simp only [pow_zero, Nat.cast_one, Complex.ofReal_one,
        Nat.choose_one_right, Nat.cast_add, Complex.ofReal_div, Complex.ofReal_sub,
        Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_ofNat, pow_one]
      have hk11 : (k : ℂ) + 1 + 1 = (k : ℂ) + 2 := by ring
      rw [hk11]
      have hpow2 : lam ^ (k + 2) = lam ^ (k + 1) * lam := pow_succ lam (k + 1)
      field_simp [hk1, hk2, hsub_ne, hlam_ne]
      rw [hpow2]
      ring
    exact (tendsto_add_atTop_iff_nat 1).mp hshift
  | succ d ih =>
    have hshift : Tendsto (fun k : ℕ ↦
        jordanCesaro lam (d + 2) (k + 1) /
          ((((((k + 1 : ℕ) : ℝ) ^ (d + 1) / ((d + 2).factorial : ℝ)) : ℝ) : ℂ)) -
        lam ^ (k + 2) * (lam ^ (d + 2) * (lam - 1))⁻¹) atTop (𝓝 0) := by
      have hch : Tendsto (fun k : ℕ ↦
          ((((Nat.choose (k + 1) (d + 2) : ℝ) * ((d + 2).factorial : ℝ) /
              ((k + 1 : ℕ) : ℝ) ^ (d + 2)) * ((k + 1 : ℝ) / (k + 2 : ℝ)) - 1 : ℝ) : ℂ) *
            (lam ^ (k + 2) * (lam ^ (d + 2) * (lam - 1))⁻¹)) atTop (𝓝 0) := by
        have hr : Tendsto (fun k : ℕ ↦
            ((Nat.choose (k + 1) (d + 2) : ℝ) * ((d + 2).factorial : ℝ) /
              ((k + 1 : ℕ) : ℝ) ^ (d + 2)) * ((k + 1 : ℝ) / (k + 2 : ℝ)) - 1) atTop (𝓝 0) := by
          have hc := (tendsto_choose_mul_factorial_div_pow (d + 2)).comp (tendsto_add_atTop_nat 1)
          have hs : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ) / (k + 2 : ℝ)) atTop (𝓝 1) := by
            refine (tendsto_nat_div_succ.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ ?_
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
          simpa using (hc.mul hs).sub_const 1
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hbd : Tendsto (fun k : ℕ ↦
            |((Nat.choose (k + 1) (d + 2) : ℝ) * ((d + 2).factorial : ℝ) /
              ((k + 1 : ℕ) : ℝ) ^ (d + 2)) * ((k + 1 : ℝ) / (k + 2 : ℝ)) - 1| *
              ‖(lam ^ (d + 2) * (lam - 1))⁻¹‖) atTop (𝓝 0) := by
          simpa [Real.norm_eq_abs] using hr.norm.mul_const ‖(lam ^ (d + 2) * (lam - 1))⁻¹‖
        refine hbd.congr fun k ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, h1, one_pow,
          one_mul]
      have hprev : Tendsto (fun k : ℕ ↦
          jordanCesaro lam (d + 1) k /
            ((((k : ℝ) ^ d / ((d + 1).factorial : ℝ) : ℝ) : ℂ)) *
          (((((d + 2 : ℝ) / (k + 2 : ℝ)) * (((k : ℝ) / (k + 1 : ℝ)) ^ d) : ℝ) : ℂ) *
            (lam - 1)⁻¹)) atTop (𝓝 0) := by
        have hscale : Tendsto (fun k : ℕ ↦
            ((((d + 2 : ℝ) / (k + 2 : ℝ)) * (((k : ℝ) / (k + 1 : ℝ)) ^ d) : ℝ) : ℂ) *
              (lam - 1)⁻¹) atTop (𝓝 0) := by
          have hr1 : Tendsto (fun k : ℕ ↦ (d + 2 : ℝ) / (k + 2 : ℝ)) atTop (𝓝 0) := by
            have hinv : Tendsto (fun k : ℕ ↦ ((k + 2 : ℝ)⁻¹)) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp
                ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)).congr fun k ↦ by
                  simp)
            simpa [div_eq_mul_inv] using hinv.const_mul (d + 2 : ℝ)
          have hr2 : Tendsto (fun k : ℕ ↦ ((k : ℝ) / (k + 1 : ℝ)) ^ d) atTop (𝓝 1) := by
            simpa using tendsto_nat_div_succ.pow d
          have hr : Tendsto (fun k : ℕ ↦
              ((d + 2 : ℝ) / (k + 2 : ℝ)) * (((k : ℝ) / (k + 1 : ℝ)) ^ d)) atTop (𝓝 0) := by
            simpa using hr1.mul hr2
          have hm := (tendsto_ofReal_zero hr).mul_const (lam - 1)⁻¹
          rw [zero_mul] at hm
          exact hm
        have hbd_ih : Tendsto (fun k : ℕ ↦
            (jordanCesaro lam (d + 1) k /
              ((((k : ℝ) ^ d / ((d + 1).factorial : ℝ) : ℝ) : ℂ)) -
            lam ^ (k + 1) * (lam ^ (d + 1) * (lam - 1))⁻¹) *
            (((((d + 2 : ℝ) / (k + 2 : ℝ)) * (((k : ℝ) / (k + 1 : ℝ)) ^ d) : ℝ) : ℂ) *
              (lam - 1)⁻¹)) atTop (𝓝 0) := by
          have hm := ih.mul hscale
          rw [mul_zero] at hm
          exact hm
        have hbd_main : Tendsto (fun k : ℕ ↦
            (lam ^ (k + 1) * (lam ^ (d + 1) * (lam - 1))⁻¹) *
            (((((d + 2 : ℝ) / (k + 2 : ℝ)) * (((k : ℝ) / (k + 1 : ℝ)) ^ d) : ℝ) : ℂ) *
              (lam - 1)⁻¹)) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero] at hscale ⊢
          have hm := hscale.const_mul ‖(lam ^ (d + 1) * (lam - 1))⁻¹‖
          rw [mul_zero] at hm
          refine hm.congr fun k ↦ ?_
          symm
          rw [norm_mul, norm_mul, norm_pow, h1, one_pow, one_mul]
        have hadd := hbd_ih.add hbd_main
        rw [add_zero] at hadd
        refine hadd.congr fun k ↦ ?_
        ring
      have hdiff := hch.sub hprev
      rw [sub_zero] at hdiff
      refine hdiff.congr' ?_
      filter_upwards [eventually_ge_atTop (d + 2)] with k hk
      have hrec := mul_sub_one_jordanPartialSum_succ lam (d + 1) k
      have hS : jordanPartialSum lam (d + 2) (k + 1) =
          ((Nat.choose (k + 1) (d + 2) : ℂ) * lam ^ (k + 1 - (d + 1)) -
            jordanPartialSum lam (d + 1) k) / (lam - 1) :=
        eq_div_of_mul_eq hsub_ne (by rw [mul_comm]; exact hrec)
      have hlam_pow : lam ^ (k + 1 - (d + 1)) = lam ^ (k + 2) * (lam ^ (d + 2))⁻¹ := by
        have hne : lam ^ (d + 2) ≠ 0 := pow_ne_zero _ hlam_ne
        rw [eq_mul_inv_iff_mul_eq₀ hne, ← pow_add]
        congr 1; omega
      unfold jordanCesaro
      rw [hS, hlam_pow]
      have hkpos : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hk2 : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
      have hlamd : lam ^ (d + 2) ≠ 0 := pow_ne_zero _ hlam_ne
      have hdfac : ((d + 1).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + 1))
      have hkd_ne : ((k : ℂ) ^ d) ≠ 0 := pow_ne_zero d hkpos
      have hk1d_ne : (((k : ℂ) + 1) ^ (d + 1)) ≠ 0 := pow_ne_zero _ hk1
      have hd2ne : ((d : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d + 1)
      simp only [Nat.factorial_succ (d + 1), Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub,
        Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_ofNat,
        div_pow]
      have hk11 : (k : ℂ) + 1 + 1 = (k : ℂ) + 2 := by ring
      have hd11 : (d : ℂ) + 1 + 1 = (d : ℂ) + 2 := by ring
      have hk1d0_ne : ((k : ℂ) + 1) ^ d ≠ 0 := pow_ne_zero d hk1
      rw [hk11, hd11]
      field_simp [hkpos, hk1, hk2, hlamd, hdfac, hkd_ne, hk1d_ne, hk1d0_ne, hsub_ne, hd2ne]
      have hpow_k1 : ((k : ℂ) + 1) ^ (d + 2) = ((k : ℂ) + 1) ^ (d + 1) * ((k : ℂ) + 1) :=
        pow_succ _ _
      rw [hpow_k1]
      ring
    exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- Leading asymptotic of `jordanCesaro 1 d k`:
`jordanCesaro 1 d k / (k^d / (d + 1)!) → 1`. -/
theorem tendsto_jordanCesaro_asymptotic_one (d : ℕ) :
    Tendsto (fun k : ℕ ↦
      jordanCesaro 1 d k / ((((k : ℝ) ^ d / ((d + 1).factorial : ℝ) : ℝ) : ℂ))) atTop (𝓝 1) := by
  have hreal : Tendsto (fun k : ℕ ↦
      ((Nat.choose (k + 1) (d + 1) : ℝ) * ((d + 1).factorial : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (d + 1)) *
        (((k + 1 : ℝ) ^ d) / ((k : ℝ) ^ d))) atTop (𝓝 1) := by
    have h1 := (tendsto_choose_mul_factorial_div_pow (d + 1)).comp (tendsto_add_atTop_nat 1)
    simpa using h1.mul (tendsto_pow_succ_div_pow d)
  have hC := tendsto_ofReal_one hreal
  refine hC.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with k hk
  unfold jordanCesaro
  rw [jordanPartialSum_one]
  have hkpos : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hdfac : ((d + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hkd : (k : ℂ) ^ d ≠ 0 := pow_ne_zero d hkpos
  have hk1d : ((k : ℂ) + 1) ^ (d + 1) ≠ 0 := pow_ne_zero _ hk1
  simp only [Nat.cast_add, Nat.cast_one, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_add, Complex.ofReal_one]
  field_simp [hkpos, hk1, hdfac, hkd, hk1d]
  rw [pow_succ ((k : ℂ) + 1) d]
  ring

private theorem tendsto_pow_div_exp {r R : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) (d : ℕ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ d * (r / R) ^ k) atTop (𝓝 0) := by
  have hRpos : 0 < R := lt_of_le_of_lt hr0 hrR
  exact tendsto_pow_const_mul_const_pow_of_lt_one d (div_nonneg hr0 hRpos.le)
    ((div_lt_one hRpos).mpr hrR)

/-- **Linear independence of diverging Jordan Cesàro sequences**:
if a finite linear combination of `jordanCesaro λ d` over diverging pairs `(λ, d)` converges to
some limit `L`, then every coefficient vanishes and `L = 0`. -/
theorem jordanCesaro_linear_independence (S : Finset (ℂ × ℕ))
    (hdiv : ∀ p ∈ S, IsDivergingJordanPair p.1 p.2) (c : ℂ × ℕ → ℂ) {L : ℂ}
    (hlim : Tendsto (fun k : ℕ ↦ ∑ p ∈ S, c p * jordanCesaro p.1 p.2 k) atTop (𝓝 L)) :
    (∀ p ∈ S, c p = 0) ∧ L = 0 := by
  classical
  let T : Finset (ℂ × ℕ) := S.filter fun p ↦ c p ≠ 0
  have hT_empty : T = ∅ := by
    by_contra hne
    have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    have hsumT : Tendsto (fun k : ℕ ↦ ∑ p ∈ T, c p * jordanCesaro p.1 p.2 k) atTop (𝓝 L) := by
      refine hlim.congr fun k ↦ ?_
      symm
      refine Finset.sum_subset (Finset.filter_subset _ S) fun p hp hnot ↦ ?_
      have hcp : c p = 0 := by
        by_contra hnz
        exact hnot (Finset.mem_filter.mpr ⟨hp, hnz⟩)
      simp [hcp]
    let R : ℝ := T.sup' hTne fun p ↦ ‖p.1‖
    have hRge1 : 1 ≤ R := by
      obtain ⟨p₀, hp₀⟩ := hTne
      have hp₀S : p₀ ∈ S := (Finset.mem_filter.mp hp₀).1
      have h1 : 1 ≤ ‖p₀.1‖ := by
        rcases hdiv p₀ hp₀S with hgt | ⟨heq, _⟩
        · exact hgt.le
        · exact heq.symm.le
      exact le_trans h1 (Finset.le_sup' (f := fun p : ℂ × ℕ ↦ ‖p.1‖) hp₀)
    by_cases hRgt : 1 < R
    · -- Case 1: maximal modulus `R > 1`.
      let T_R : Finset (ℂ × ℕ) := T.filter fun p ↦ ‖p.1‖ = R
      have hTR_ne : T_R.Nonempty := by
        obtain ⟨p₀, hp₀T, hp₀eq⟩ := Finset.exists_mem_eq_sup' hTne (fun p : ℂ × ℕ ↦ ‖p.1‖)
        exact ⟨p₀, Finset.mem_filter.mpr ⟨hp₀T, hp₀eq.symm⟩⟩
      let D : ℕ := T_R.sup' hTR_ne fun p ↦ p.2
      let scale : ℕ → ℝ := fun k ↦ R ^ (k + 1) * (k : ℝ) ^ D / ((k + 1 : ℝ) * (D.factorial : ℝ))
      have hscale_top : Tendsto scale atTop atTop := by
        have hinv : Tendsto (fun k : ℕ ↦ (scale k)⁻¹) atTop (𝓝 0) := by
          have h1 : Tendsto (fun k : ℕ ↦
              ((D.factorial : ℝ) / R) * (((k : ℝ) ^ 1 * (1 / R) ^ k) + (1 / R) ^ k))
              atTop (𝓝 0) := by
            have ha := tendsto_pow_div_exp (r := 1) (R := R) zero_le_one hRgt 1
            have hb : Tendsto (fun k : ℕ ↦ (1 / R) ^ k) atTop (𝓝 0) :=
              tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
                ((div_lt_one (by linarith)).mpr hRgt)
            simpa using (ha.add hb).const_mul ((D.factorial : ℝ) / R)
          refine squeeze_zero' (Eventually.of_forall fun k ↦ by dsimp [scale]; positivity) ?_ h1
          filter_upwards [eventually_ge_atTop 1] with k hk
          dsimp [scale]
          have hkd : (1 : ℝ) ≤ (k : ℝ) ^ D := one_le_pow₀ (by exact_mod_cast hk)
          have hRpos : 0 < R := by linarith
          rw [inv_div]
          have hle1 : ((k + 1 : ℝ) * (D.factorial : ℝ)) / (R ^ (k + 1) * (k : ℝ) ^ D) ≤
              ((k + 1 : ℝ) * (D.factorial : ℝ)) / (R ^ (k + 1) * 1) := by
            gcongr
          refine hle1.trans (le_of_eq ?_)
          rw [mul_one, pow_succ', one_div, inv_pow]
          field_simp [hRpos.ne', (pow_ne_zero k hRpos.ne')]
        rw [Filter.tendsto_atTop]
        intro M
        have hpos : 0 < (max M 1)⁻¹ :=
          inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right M 1))
        filter_upwards [hinv.eventually (gt_mem_nhds hpos), eventually_ge_atTop 1] with k hk1 hk2
        have hsk_pos : 0 < scale k := by dsimp [scale]; positivity
        have hle : max M 1 ≤ scale k :=
          ((inv_lt_inv₀ hsk_pos (lt_of_lt_of_le zero_lt_one (le_max_right M 1))).mp hk1).le
        exact le_trans (le_max_left M 1) hle
      have hdivL : Tendsto (fun k : ℕ ↦ (∑ p ∈ T, c p * jordanCesaro p.1 p.2 k) / (scale k : ℂ))
          atTop (𝓝 0) := by
        have hinv0 : Tendsto (fun k : ℕ ↦ ((scale k : ℂ))⁻¹) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have h0 : Tendsto (fun k : ℕ ↦ (scale k)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp hscale_top
          refine h0.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with k hk
          have hsk : 0 ≤ scale k := by dsimp [scale]; positivity
          rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hsk]
        simpa [div_eq_mul_inv] using hsumT.mul hinv0
      let U : Finset ℂ := (T_R.filter fun p ↦ p.2 = D).image Prod.fst
      have hU_ne : U.Nonempty := by
        obtain ⟨p₀, hp₀TR, hp₀eq⟩ := Finset.exists_mem_eq_sup' hTR_ne (fun p : ℂ × ℕ ↦ p.2)
        exact ⟨p₀.1, Finset.mem_image.mpr ⟨p₀, Finset.mem_filter.mpr ⟨hp₀TR, hp₀eq.symm⟩, rfl⟩⟩
      let S_unit : Finset ℂ := U.image fun lam ↦ lam / (R : ℂ)
      let coeff : ℂ → ℂ := fun u ↦
        c (u * (R : ℂ), D) * (u * (R : ℂ) / (R : ℂ)) * ((u * (R : ℂ)) ^ D * (u * (R : ℂ) - 1))⁻¹
      have hRpos : 0 < R := by linarith
      have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRpos.ne'
      have hterm_lim : ∀ p ∈ T, Tendsto (fun k : ℕ ↦
          c p * jordanCesaro p.1 p.2 k / (scale k : ℂ) -
            if ‖p.1‖ = R ∧ p.2 = D then
              c p * ((p.1 / (R : ℂ)) ^ (k + 1) * (p.1 ^ D * (p.1 - 1))⁻¹)
            else 0) atTop (𝓝 0) := by
        intro p hpT
        have hpS : p ∈ S := (Finset.mem_filter.mp hpT).1
        have hp_le : ‖p.1‖ ≤ R := Finset.le_sup' (f := fun q : ℂ × ℕ ↦ ‖q.1‖) hpT
        by_cases hlead : ‖p.1‖ = R ∧ p.2 = D
        · simp only [hlead, and_self, ↓reduceIte]
          have hgt : 1 < ‖p.1‖ := hlead.1.symm ▸ hRgt
          have hasym := tendsto_jordanCesaro_asymptotic_gt_one hgt p.2
          have hmul := hasym.const_mul (c p)
          rw [mul_zero] at hmul
          refine hmul.congr fun k ↦ ?_
          rw [hlead.1, hlead.2]
          dsimp [scale]
          ring
        · simp only [hlead, ↓reduceIte, sub_zero]
          have hratio : Tendsto (fun k : ℕ ↦ jordanCesaro p.1 p.2 k / (scale k : ℂ))
              atTop (𝓝 0) := by
            by_cases hpgt : 1 < ‖p.1‖
            · have hasym := tendsto_jordanCesaro_asymptotic_gt_one hpgt p.2
              let ps : ℕ → ℝ := fun k ↦
                ‖p.1‖ ^ (k + 1) * (k : ℝ) ^ p.2 / ((k + 1 : ℝ) * (p.2.factorial : ℝ))
              have hps_ratio : Tendsto (fun k : ℕ ↦ ps k / scale k) atTop (𝓝 0) := by
                by_cases hnorm_eq : ‖p.1‖ = R
                · have hd_lt : p.2 < D := by
                    have hpTR : p ∈ T_R := Finset.mem_filter.mpr ⟨hpT, hnorm_eq⟩
                    have hle : p.2 ≤ D := Finset.le_sup' (f := fun q : ℂ × ℕ ↦ q.2) hpTR
                    exact lt_of_le_of_ne hle fun heq ↦ hlead ⟨hnorm_eq, heq⟩
                  have hinv : Tendsto (fun k : ℕ ↦
                      ((D.factorial : ℝ) / (p.2.factorial : ℝ)) * ((k : ℝ) ^ (D - p.2))⁻¹)
                      atTop (𝓝 0) := by
                    have hpos : 0 < D - p.2 := Nat.sub_pos_of_lt hd_lt
                    have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ (D - p.2))⁻¹) atTop (𝓝 0) := by
                      have h := (tendsto_inv_atTop_zero.comp
                        (tendsto_natCast_atTop_atTop (R := ℝ))).pow (D - p.2)
                      rw [zero_pow hpos.ne'] at h
                      exact h.congr fun k ↦ inv_pow (k : ℝ) (D - p.2)
                    simpa using h0.const_mul ((D.factorial : ℝ) / (p.2.factorial : ℝ))
                  refine hinv.congr' ?_
                  filter_upwards [eventually_ge_atTop 1] with k hk
                  dsimp [ps, scale]
                  rw [hnorm_eq]
                  have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
                  have hRpow : R ^ (k + 1) ≠ 0 := pow_ne_zero _ hRpos.ne'
                  have hdf : (D.factorial : ℝ) ≠ 0 :=
                    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
                  have hpf : (p.2.factorial : ℝ) ≠ 0 :=
                    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
                  have hpow_split : (k : ℝ) ^ D = (k : ℝ) ^ p.2 * (k : ℝ) ^ (D - p.2) := by
                    rw [← pow_add, Nat.add_sub_of_le hd_lt.le]
                  field_simp [hkpos, hk1, hRpow, hdf, hpf, pow_ne_zero p.2 hkpos,
                    pow_ne_zero D hkpos, pow_ne_zero (D - p.2) hkpos]
                  rw [hpow_split]
                  ring
                · have hlt : ‖p.1‖ < R := lt_of_le_of_ne hp_le hnorm_eq
                  have hpow0 : Tendsto (fun k : ℕ ↦
                      ((D.factorial : ℝ) / (p.2.factorial : ℝ) * (‖p.1‖ / R)) *
                        ((k : ℝ) ^ p.2 * (‖p.1‖ / R) ^ k)) atTop (𝓝 0) := by
                    simpa using (tendsto_pow_div_exp (norm_nonneg p.1) hlt p.2).const_mul _
                  refine squeeze_zero'
                    (Eventually.of_forall fun k ↦ by dsimp [ps, scale]; positivity) ?_ hpow0
                  filter_upwards [eventually_ge_atTop 1] with k hk
                  dsimp [ps, scale]
                  have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
                  have hRpow : R ^ (k + 1) ≠ 0 := pow_ne_zero _ hRpos.ne'
                  have hkd : (1 : ℝ) ≤ (k : ℝ) ^ D := one_le_pow₀ (by exact_mod_cast hk)
                  have hpf : (p.2.factorial : ℝ) ≠ 0 :=
                    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
                  have hsimp :
                      (‖p.1‖ ^ (k + 1) * (k : ℝ) ^ p.2 / ((k + 1 : ℝ) * (p.2.factorial : ℝ))) /
                        (R ^ (k + 1) * (k : ℝ) ^ D / ((k + 1 : ℝ) * (D.factorial : ℝ))) =
                      ((D.factorial : ℝ) / (p.2.factorial : ℝ) * (‖p.1‖ / R)) *
                        ((k : ℝ) ^ p.2 * (‖p.1‖ / R) ^ k) / ((k : ℝ) ^ D) := by
                    rw [pow_succ', pow_succ', div_pow]
                    field_simp [hk1, hRpow, hpf, hRpos.ne', pow_ne_zero D hkpos]
                  rw [hsimp]
                  exact div_le_self (by positivity) hkd
              have hC := tendsto_ofReal_zero hps_ratio
              have h1 : Tendsto (fun k : ℕ ↦
                  (jordanCesaro p.1 p.2 k / (ps k : ℂ) -
                    (p.1 / (‖p.1‖ : ℂ)) ^ (k + 1) * (p.1 ^ p.2 * (p.1 - 1))⁻¹) *
                  ((ps k / scale k : ℝ) : ℂ)) atTop (𝓝 0) := by
                have hm := hasym.mul hC
                rw [mul_zero] at hm
                exact hm
              have h2 : Tendsto (fun k : ℕ ↦
                  ((p.1 / (‖p.1‖ : ℂ)) ^ (k + 1) * (p.1 ^ p.2 * (p.1 - 1))⁻¹) *
                  ((ps k / scale k : ℝ) : ℂ)) atTop (𝓝 0) := by
                rw [tendsto_zero_iff_norm_tendsto_zero] at hC ⊢
                have hppos : 0 < ‖p.1‖ := lt_trans zero_lt_one hpgt
                have hunit : ‖p.1 / (‖p.1‖ : ℂ)‖ = 1 := by
                  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hppos.le, div_self hppos.ne']
                have hm := hC.const_mul ‖(p.1 ^ p.2 * (p.1 - 1))⁻¹‖
                rw [mul_zero] at hm
                refine hm.congr fun k ↦ ?_
                symm
                rw [norm_mul, norm_mul, norm_pow, hunit, one_pow, one_mul]
              have hadd := h1.add h2
              rw [add_zero] at hadd
              refine hadd.congr' ?_
              filter_upwards [eventually_ge_atTop 1] with k hk
              have hps_ne : (ps k : ℂ) ≠ 0 := by
                have hppos : 0 < ‖p.1‖ := lt_trans zero_lt_one hpgt
                have : 0 < ps k := by dsimp [ps]; positivity
                exact Complex.ofReal_ne_zero.mpr this.ne'
              change (jordanCesaro p.1 p.2 k / (ps k : ℂ) -
                  (p.1 / (‖p.1‖ : ℂ)) ^ (k + 1) * (p.1 ^ p.2 * (p.1 - 1))⁻¹) *
                ((ps k / scale k : ℝ) : ℂ) +
                ((p.1 / (‖p.1‖ : ℂ)) ^ (k + 1) * (p.1 ^ p.2 * (p.1 - 1))⁻¹) *
                ((ps k / scale k : ℝ) : ℂ) = jordanCesaro p.1 p.2 k / (scale k : ℂ)
              rw [sub_mul, sub_add_cancel, Complex.ofReal_div (ps k) (scale k),
                div_mul_div_cancel₀ hps_ne]
            · -- `‖p.1‖ = 1`, `1 ≤ p.2`
              have hpeq : ‖p.1‖ = 1 ∧ 1 ≤ p.2 := (hdiv p hpS).resolve_left hpgt
              have hbound_ces : ∃ C > 0, ∀ k : ℕ, 1 ≤ k →
                  ‖jordanCesaro p.1 p.2 k‖ ≤ C * (k : ℝ) ^ p.2 := by
                refine ⟨1, zero_lt_one, fun k hk ↦ ?_⟩
                unfold jordanCesaro jordanPartialSum
                have hknorm : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
                  rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
                    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
                rw [norm_mul, norm_inv, hknorm]
                calc ((k + 1 : ℝ)⁻¹) *
                        ‖∑ i ∈ Finset.range (k + 1), (Nat.choose i p.2 : ℂ) * p.1 ^ (i - p.2)‖
                    ≤ ((k + 1 : ℝ)⁻¹) * ∑ i ∈ Finset.range (k + 1),
                        ‖(Nat.choose i p.2 : ℂ) * p.1 ^ (i - p.2)‖ := by
                      gcongr; exact norm_sum_le _ _
                  _ ≤ ((k + 1 : ℝ)⁻¹) * ∑ _i ∈ Finset.range (k + 1), (k : ℝ) ^ p.2 := by
                      gcongr with i hi
                      rw [norm_mul, Complex.norm_natCast, norm_pow, hpeq.1, one_pow, mul_one]
                      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                      have h1 : (Nat.choose i p.2 : ℝ) ≤ (i : ℝ) ^ p.2 := by
                        exact_mod_cast Nat.choose_le_pow i p.2
                      exact h1.trans
                        (pow_le_pow_left₀ (Nat.cast_nonneg i) (Nat.cast_le.mpr hik) p.2)
                  _ = (k : ℝ) ^ p.2 := by
                      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
                        Nat.cast_one, inv_mul_cancel_left₀ (by positivity)]
                  _ = 1 * (k : ℝ) ^ p.2 := (one_mul _).symm
              obtain ⟨C, hC, hbd⟩ := hbound_ces
              rw [tendsto_zero_iff_norm_tendsto_zero]
              have hdom : Tendsto (fun k : ℕ ↦
                  (C * (D.factorial : ℝ) / R) *
                    ((k : ℝ) ^ (p.2 + 1) * (1 / R) ^ k + (k : ℝ) ^ p.2 * (1 / R) ^ k))
                  atTop (𝓝 0) := by
                have ha := tendsto_pow_div_exp (r := 1) (R := R) zero_le_one hRgt (p.2 + 1)
                have hb := tendsto_pow_div_exp (r := 1) (R := R) zero_le_one hRgt p.2
                simpa using (ha.add hb).const_mul (C * (D.factorial : ℝ) / R)
              refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
              filter_upwards [eventually_ge_atTop 1] with k hk
              rw [norm_div, Complex.norm_real]
              have hsk : 0 < scale k := by dsimp [scale]; positivity
              rw [Real.norm_of_nonneg hsk.le]
              have hkd : (1 : ℝ) ≤ (k : ℝ) ^ D := one_le_pow₀ (by exact_mod_cast hk)
              calc ‖jordanCesaro p.1 p.2 k‖ / scale k
                  ≤ (C * (k : ℝ) ^ p.2) /
                      (R ^ (k + 1) * 1 / ((k + 1 : ℝ) * (D.factorial : ℝ))) := by
                    gcongr
                    · exact hbd k hk
                    · dsimp [scale]; gcongr
                _ = (C * (D.factorial : ℝ) / R) *
                      ((k : ℝ) ^ (p.2 + 1) * (1 / R) ^ k + (k : ℝ) ^ p.2 * (1 / R) ^ k) := by
                    rw [mul_one, pow_succ', pow_succ, one_div, inv_pow]
                    field_simp [hRpos.ne', pow_ne_zero k hRpos.ne']
          have hm := hratio.const_mul (c p)
          rw [mul_zero] at hm
          exact hm.congr fun k ↦ (mul_div_assoc _ _ _).symm
      have hdiff := tendsto_finset_sum_complex T hterm_lim
      simp only [Finset.sum_const_zero, Finset.sum_sub_distrib, ← Finset.sum_div] at hdiff
      have hlead_lim : Tendsto (fun k : ℕ ↦
          ∑ p ∈ T, if ‖p.1‖ = R ∧ p.2 = D then
            c p * ((p.1 / (R : ℂ)) ^ (k + 1) * (p.1 ^ D * (p.1 - 1))⁻¹)
          else 0) atTop (𝓝 0) := by
        simpa using hdivL.sub hdiff
      have hunit_lim : Tendsto (fun k : ℕ ↦ ∑ u ∈ S_unit, coeff u * u ^ k) atTop (𝓝 0) := by
        refine hlead_lim.congr fun k ↦ ?_
        rw [← Finset.sum_filter]
        have hflt : T.filter (fun p ↦ ‖p.1‖ = R ∧ p.2 = D) = T_R.filter (fun p ↦ p.2 = D) := by
          ext p; simp [T_R, and_assoc]
        rw [hflt]
        refine Finset.sum_bij (fun p _ ↦ p.1 / (R : ℂ)) ?_ ?_ ?_ ?_
        · intro p hp
          exact Finset.mem_image.mpr ⟨p.1, Finset.mem_image.mpr ⟨p, hp, rfl⟩, rfl⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          have hd1 : p₁.2 = D := (Finset.mem_filter.mp hp₁).2
          have hd2 : p₂.2 = D := (Finset.mem_filter.mp hp₂).2
          have h1 : p₁.1 = p₂.1 := by
            have := congrArg (· * (R : ℂ)) heq
            simpa [div_mul_cancel₀ _ hRne] using this
          exact Prod.ext h1 (hd1.trans hd2.symm)
        · intro u hu
          rcases Finset.mem_image.mp hu with ⟨lam, hlamU, rfl⟩
          rcases Finset.mem_image.mp hlamU with ⟨p, hp, rfl⟩
          exact ⟨p, hp, rfl⟩
        · intro p hp
          have hd : p.2 = D := (Finset.mem_filter.mp hp).2
          have hmulR : p.1 / (R : ℂ) * (R : ℂ) = p.1 := div_mul_cancel₀ _ hRne
          dsimp [coeff]
          rw [hmulR, pow_succ']
          have hpair : (p.1, D) = p := Prod.ext rfl hd.symm
          rw [hpair]
          ring
      have hU_unit : ∀ u ∈ S_unit, ‖u‖ = 1 := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨lam, hlamU, rfl⟩
        rcases Finset.mem_image.mp hlamU with ⟨p, hp, rfl⟩
        have hnorm : ‖p.1‖ = R := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hRpos.le, hnorm, div_self hRpos.ne']
      have hall0 := vanish_of_tendsto_sum_unit_circle S_unit hU_unit coeff hunit_lim
      obtain ⟨lam₀, hlam₀U⟩ := hU_ne
      rcases Finset.mem_image.mp hlam₀U with ⟨p₀, hp₀, rfl⟩
      have hu₀ : p₀.1 / (R : ℂ) ∈ S_unit := Finset.mem_image.mpr ⟨p₀.1, hlam₀U, rfl⟩
      have hc0 := hall0 (p₀.1 / (R : ℂ)) hu₀
      have hmulR : p₀.1 / (R : ℂ) * (R : ℂ) = p₀.1 := div_mul_cancel₀ _ hRne
      have hd₀ : p₀.2 = D := (Finset.mem_filter.mp hp₀).2
      have hnorm₀ : ‖p₀.1‖ = R := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₀).1).2
      have hp₀_ne0 : p₀.1 ≠ 0 := norm_pos_iff.mp (hnorm₀.symm ▸ hRpos)
      have hp₀_ne1 : p₀.1 - 1 ≠ 0 := fun h ↦ by
        have heq : p₀.1 = 1 := sub_eq_zero.mp h
        rw [heq, norm_one] at hnorm₀
        linarith
      dsimp [coeff] at hc0
      rw [hmulR, show (p₀.1, D) = p₀ from Prod.ext rfl hd₀.symm] at hc0
      have hfactor : p₀.1 / (R : ℂ) ≠ 0 := div_ne_zero hp₀_ne0 hRne
      have hinv_ne : (p₀.1 ^ D * (p₀.1 - 1))⁻¹ ≠ 0 :=
        inv_ne_zero (mul_ne_zero (pow_ne_zero D hp₀_ne0) hp₀_ne1)
      have hcp₀ : c p₀ = 0 := by
        rcases mul_eq_zero.mp hc0 with h1 | h2
        · rcases mul_eq_zero.mp h1 with h1a | h1b
          · exact h1a
          · exact absurd h1b hfactor
        · exact absurd h2 hinv_ne
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₀).1).1).2 hcp₀
    · -- Case 2: all `p ∈ T` have `‖p.1‖ = 1` and `1 ≤ p.2`.
      have hReq1 : R = 1 := le_antisymm (not_lt.mp hRgt) hRge1
      have hT_unit : ∀ p ∈ T, ‖p.1‖ = 1 ∧ 1 ≤ p.2 := by
        intro p hpT
        have hpS : p ∈ S := (Finset.mem_filter.mp hpT).1
        have hle : ‖p.1‖ ≤ 1 := hReq1 ▸ Finset.le_sup' (f := fun q : ℂ × ℕ ↦ ‖q.1‖) hpT
        exact (hdiv p hpS).resolve_left (not_lt.mpr hle)
      let effDeg : ℂ × ℕ → ℕ := fun p ↦ if p.1 = 1 then p.2 else p.2 - 1
      let M : ℕ := T.sup' hTne effDeg
      by_cases hMpos : 1 ≤ M
      · -- Subcase 2a: `M ≥ 1`, divide by `k^M / (M + 1)!`
        let scale : ℕ → ℝ := fun k ↦ (k : ℝ) ^ M / ((M + 1).factorial : ℝ)
        have hdivL : Tendsto (fun k : ℕ ↦ (∑ p ∈ T, c p * jordanCesaro p.1 p.2 k) / (scale k : ℂ))
            atTop (𝓝 0) := by
          have hinv0 : Tendsto (fun k : ℕ ↦ ((scale k : ℂ))⁻¹) atTop (𝓝 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            have h0 : Tendsto (fun k : ℕ ↦ ((M + 1).factorial : ℝ) * ((k : ℝ) ^ M)⁻¹)
                atTop (𝓝 0) := by
              have hp0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ M)⁻¹) atTop (𝓝 0) := by
                have h := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).pow M
                rw [zero_pow (Nat.ne_of_gt hMpos)] at h
                exact h.congr fun k ↦ inv_pow (k : ℝ) M
              simpa using hp0.const_mul ((M + 1).factorial : ℝ)
            refine h0.congr' ?_
            filter_upwards [eventually_ge_atTop 1] with k hk
            have hsk : 0 ≤ scale k := by dsimp [scale]; positivity
            rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hsk]
            dsimp [scale]
            rw [inv_div, div_eq_mul_inv]
          simpa [div_eq_mul_inv] using hsumT.mul hinv0
        have hterm_lim : ∀ p ∈ T, Tendsto (fun k : ℕ ↦
            c p * jordanCesaro p.1 p.2 k / (scale k : ℂ) -
              if effDeg p = M then
                if p.1 = 1 then c p
                else c p * (p.1 ^ (k + 1) * (p.1 ^ (M + 1) * (p.1 - 1))⁻¹)
              else 0) atTop (𝓝 0) := by
          intro p hpT
          have hpu := hT_unit p hpT
          have hleM : effDeg p ≤ M := Finset.le_sup' (f := effDeg) hpT
          by_cases h1 : p.1 = 1
          · have heff : effDeg p = p.2 := by simp [effDeg, h1]
            by_cases heqM : effDeg p = M
            · simp only [heqM, ↓reduceIte, h1]
              have hp2 : p.2 = M := heff.symm.trans heqM
              have hasym := tendsto_jordanCesaro_asymptotic_one M
              have hsub := (hasym.sub_const 1).const_mul (c p)
              rw [sub_self, mul_zero] at hsub
              refine hsub.congr fun k ↦ ?_
              rw [hp2]
              dsimp [scale]
              ring
            · simp only [heqM, ↓reduceIte, sub_zero]
              have hlt : p.2 < M := lt_of_le_of_ne (heff ▸ hleM) (heff ▸ heqM)
              have hasym := tendsto_jordanCesaro_asymptotic_one p.2
              have hratio : Tendsto (fun k : ℕ ↦
                  ((((M + 1).factorial : ℝ) / ((p.2 + 1).factorial : ℝ) *
                    ((k : ℝ) ^ (M - p.2))⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
                have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ (M - p.2))⁻¹) atTop (𝓝 0) := by
                  have h := (tendsto_inv_atTop_zero.comp
                    (tendsto_natCast_atTop_atTop (R := ℝ))).pow (M - p.2)
                  rw [zero_pow (Nat.sub_ne_zero_of_lt hlt)] at h
                  exact h.congr fun k ↦ inv_pow (k : ℝ) (M - p.2)
                have hr : Tendsto (fun k : ℕ ↦
                    ((M + 1).factorial : ℝ) / ((p.2 + 1).factorial : ℝ) *
                      ((k : ℝ) ^ (M - p.2))⁻¹) atTop (𝓝 0) := by
                  simpa using h0.const_mul (((M + 1).factorial : ℝ) / ((p.2 + 1).factorial : ℝ))
                exact tendsto_ofReal_zero hr
              have hmul := (hasym.mul hratio).const_mul (c p)
              simp only [mul_zero] at hmul
              refine hmul.congr' ?_
              filter_upwards [eventually_ge_atTop 1] with k hk
              rw [h1]
              dsimp [scale]
              have hkpos : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hpf : ((p.2 + 1).factorial : ℂ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              have hmf : ((M + 1).factorial : ℂ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              have hpow : (k : ℂ) ^ M = (k : ℂ) ^ p.2 * (k : ℂ) ^ (M - p.2) := by
                rw [← pow_add, Nat.add_sub_of_le hlt.le]
              simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv,
                Complex.ofReal_pow, Complex.ofReal_natCast]
              field_simp [hkpos, hpf, hmf, pow_ne_zero p.2 hkpos, pow_ne_zero M hkpos,
                pow_ne_zero (M - p.2) hkpos]
              rw [hpow]
              ring
          · have hp2_pos : 1 ≤ p.2 := hpu.2
            obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le' hp2_pos
            have heff : effDeg p = d' := by simp [effDeg, h1, hd']
            by_cases heqM : effDeg p = M
            · simp only [heqM, ↓reduceIte, h1]
              have hdM : d' = M := heff.symm.trans heqM
              have hp2 : p.2 = M + 1 := hdM ▸ hd'
              have hasym := tendsto_jordanCesaro_asymptotic_unit_circle hpu.1 h1 M
              have hmul := hasym.const_mul (c p)
              rw [mul_zero] at hmul
              refine hmul.congr fun k ↦ ?_
              rw [hp2]
              dsimp [scale]
              ring
            · simp only [heqM, ↓reduceIte, sub_zero]
              have hlt : d' < M := lt_of_le_of_ne (heff ▸ hleM) (heff ▸ heqM)
              have hasym := tendsto_jordanCesaro_asymptotic_unit_circle hpu.1 h1 d'
              have hratio : Tendsto (fun k : ℕ ↦
                  ((((M + 1).factorial : ℝ) / ((d' + 1).factorial : ℝ) *
                    ((k : ℝ) ^ (M - d'))⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
                have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ (M - d'))⁻¹) atTop (𝓝 0) := by
                  have h := (tendsto_inv_atTop_zero.comp
                    (tendsto_natCast_atTop_atTop (R := ℝ))).pow (M - d')
                  rw [zero_pow (Nat.sub_ne_zero_of_lt hlt)] at h
                  exact h.congr fun k ↦ inv_pow (k : ℝ) (M - d')
                have hr : Tendsto (fun k : ℕ ↦
                    ((M + 1).factorial : ℝ) / ((d' + 1).factorial : ℝ) *
                      ((k : ℝ) ^ (M - d'))⁻¹) atTop (𝓝 0) := by
                  simpa using h0.const_mul (((M + 1).factorial : ℝ) / ((d' + 1).factorial : ℝ))
                exact tendsto_ofReal_zero hr
              have h1t : Tendsto (fun k : ℕ ↦
                  (jordanCesaro p.1 (d' + 1) k /
                    ((((k : ℝ) ^ d' / ((d' + 1).factorial : ℝ) : ℝ) : ℂ)) -
                    p.1 ^ (k + 1) * (p.1 ^ (d' + 1) * (p.1 - 1))⁻¹) *
                  ((((M + 1).factorial : ℝ) / ((d' + 1).factorial : ℝ) *
                    ((k : ℝ) ^ (M - d'))⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
                have hm := hasym.mul hratio
                rw [mul_zero] at hm
                exact hm
              have h2t : Tendsto (fun k : ℕ ↦
                  (p.1 ^ (k + 1) * (p.1 ^ (d' + 1) * (p.1 - 1))⁻¹) *
                  ((((M + 1).factorial : ℝ) / ((d' + 1).factorial : ℝ) *
                    ((k : ℝ) ^ (M - d'))⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
                rw [tendsto_zero_iff_norm_tendsto_zero] at hratio ⊢
                have hm := hratio.const_mul ‖(p.1 ^ (d' + 1) * (p.1 - 1))⁻¹‖
                rw [mul_zero] at hm
                refine hm.congr fun k ↦ ?_
                rw [norm_mul, norm_mul, norm_pow, hpu.1, one_pow, one_mul]
              have hcomb := (h1t.add h2t).const_mul (c p)
              simp only [add_zero, mul_zero] at hcomb
              refine hcomb.congr' ?_
              filter_upwards [eventually_ge_atTop 1] with k hk
              rw [hd']
              dsimp [scale]
              have hkpos : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hdf : ((d' + 1).factorial : ℂ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              have hmf : ((M + 1).factorial : ℂ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              have hpow : (k : ℂ) ^ M = (k : ℂ) ^ d' * (k : ℂ) ^ (M - d') := by
                rw [← pow_add, Nat.add_sub_of_le hlt.le]
              simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv,
                Complex.ofReal_pow, Complex.ofReal_natCast]
              field_simp [hkpos, hdf, hmf, pow_ne_zero d' hkpos, pow_ne_zero M hkpos,
                pow_ne_zero (M - d') hkpos]
              rw [hpow]
              ring
        have hdiff := tendsto_finset_sum_complex T hterm_lim
        simp only [Finset.sum_const_zero, Finset.sum_sub_distrib, ← Finset.sum_div] at hdiff
        have hlead : Tendsto (fun k : ℕ ↦
            ∑ p ∈ T, if effDeg p = M then
              if p.1 = 1 then c p
              else c p * (p.1 ^ (k + 1) * (p.1 ^ (M + 1) * (p.1 - 1))⁻¹)
            else 0) atTop (𝓝 0) := by
          simpa using hdivL.sub hdiff
        let T_M : Finset (ℂ × ℕ) := T.filter fun p ↦ effDeg p = M
        have hTM_ne : T_M.Nonempty := by
          obtain ⟨p₀, hp₀T, hp₀eq⟩ := Finset.exists_mem_eq_sup' hTne effDeg
          exact ⟨p₀, Finset.mem_filter.mpr ⟨hp₀T, hp₀eq.symm⟩⟩
        let U : Finset ℂ := T_M.image Prod.fst
        let coeff : ℂ → ℂ := fun u ↦
          if u = 1 then c (1, M) else c (u, M + 1) * u * (u ^ (M + 1) * (u - 1))⁻¹
        have hU_unit : ∀ u ∈ U, ‖u‖ = 1 := by
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
          exact (hT_unit p (Finset.mem_filter.mp hp).1).1
        have hunit_lim : Tendsto (fun k : ℕ ↦ ∑ u ∈ U, coeff u * u ^ k) atTop (𝓝 0) := by
          refine hlead.congr fun k ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
          · intro p hp; exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            have h1 : effDeg p₁ = M := (Finset.mem_filter.mp hp₁).2
            have h2 : effDeg p₂ = M := (Finset.mem_filter.mp hp₂).2
            have hge1 := (hT_unit p₁ (Finset.mem_filter.mp hp₁).1).2
            have hge2 := (hT_unit p₂ (Finset.mem_filter.mp hp₂).1).2
            refine Prod.ext heq ?_
            dsimp [effDeg] at h1 h2
            rw [heq] at h1
            split_ifs at h1 h2 <;> omega
          · intro u hu
            rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
            exact ⟨p, hp, rfl⟩
          · intro p hp
            have heff : effDeg p = M := (Finset.mem_filter.mp hp).2
            have hge := (hT_unit p (Finset.mem_filter.mp hp).1).2
            dsimp [coeff, effDeg] at heff ⊢
            split_ifs at heff ⊢ with h1
            · have hp2 : p.2 = M := heff
              have hpair : (1, M) = p := Prod.ext h1.symm hp2.symm
              simp [hpair, h1]
            · have hp2 : p.2 = M + 1 := by omega
              have hpair : (p.1, M + 1) = p := Prod.ext rfl hp2.symm
              rw [hpair, pow_succ']
              ring
        have hall0 := vanish_of_tendsto_sum_unit_circle U hU_unit coeff hunit_lim
        obtain ⟨p₀, hp₀⟩ := hTM_ne
        have hc0 := hall0 p₀.1 (Finset.mem_image.mpr ⟨p₀, hp₀, rfl⟩)
        have heff := (Finset.mem_filter.mp hp₀).2
        have hpu := hT_unit p₀ (Finset.mem_filter.mp hp₀).1
        dsimp [coeff, effDeg] at hc0 heff
        split_ifs at hc0 heff with h1
        · have hpair : (1, M) = p₀ := Prod.ext h1.symm heff.symm
          rw [hpair] at hc0
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp₀).1).2 hc0
        · have hp2 : p₀.2 = M + 1 := by omega
          have hpair : (p₀.1, M + 1) = p₀ := Prod.ext rfl hp2.symm
          rw [hpair] at hc0
          have hp₀_ne0 : p₀.1 ≠ 0 := fun h ↦ by simp [h] at hpu
          have hsub_ne : p₀.1 - 1 ≠ 0 := sub_ne_zero.mpr h1
          have hinv_ne : (p₀.1 ^ (M + 1) * (p₀.1 - 1))⁻¹ ≠ 0 :=
            inv_ne_zero (mul_ne_zero (pow_ne_zero _ hp₀_ne0) hsub_ne)
          have hcp₀ : c p₀ = 0 := by
            rcases mul_eq_zero.mp hc0 with h1a | h1b
            · exact (mul_eq_zero.mp h1a).resolve_right hp₀_ne0
            · exact absurd h1b hinv_ne
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp₀).1).2 hcp₀
      · -- Subcase 2b: `M = 0`, so every `p ∈ T` has `p.1 ≠ 1`, `‖p.1‖ = 1`, `p.2 = 1`.
        have hM0 : M = 0 := Nat.eq_zero_of_not_pos hMpos
        have hT_all : ∀ p ∈ T, p.1 ≠ 1 ∧ ‖p.1‖ = 1 ∧ p.2 = 1 := by
          intro p hpT
          have hpu := hT_unit p hpT
          have hle : effDeg p ≤ 0 := hM0 ▸ Finset.le_sup' (f := effDeg) hpT
          dsimp [effDeg] at hle
          by_cases h1 : p.1 = 1
          · simp [h1] at hle; omega
          · simp [h1] at hle; exact ⟨h1, hpu.1, by omega⟩
        have hterm_lim : ∀ p ∈ T, Tendsto (fun k : ℕ ↦
            c p * jordanCesaro p.1 p.2 k -
              c p * (p.1 ^ (k + 1) * (p.1 * (p.1 - 1))⁻¹)) atTop (𝓝 0) := by
          intro p hpT
          obtain ⟨hne1, hnorm1, hp2⟩ := hT_all p hpT
          have hasym := tendsto_jordanCesaro_asymptotic_unit_circle hnorm1 hne1 0
          have hmul := hasym.const_mul (c p)
          rw [mul_zero] at hmul
          refine hmul.congr fun k ↦ ?_
          rw [hp2]
          simp only [Nat.zero_add, pow_zero, Nat.factorial_one, Nat.cast_one, div_one,
            Complex.ofReal_one, pow_one]
          ring
        have hdiff := tendsto_finset_sum_complex T hterm_lim
        simp only [Finset.sum_const_zero, Finset.sum_sub_distrib] at hdiff
        have hlead : Tendsto (fun k : ℕ ↦
            (-L) + ∑ p ∈ T, c p * (p.1 ^ (k + 1) * (p.1 * (p.1 - 1))⁻¹)) atTop (𝓝 0) := by
          have h1 := (hsumT.sub hdiff).sub_const L
          simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h1
        let U : Finset ℂ := insert 1 (T.image Prod.fst)
        let coeff : ℂ → ℂ := fun u ↦ if u = 1 then -L else c (u, 1) * (u - 1)⁻¹
        have hU_unit : ∀ u ∈ U, ‖u‖ = 1 := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact norm_one
          · rcases Finset.mem_image.mp hu' with ⟨p, hp, rfl⟩
            exact (hT_all p hp).2.1
        have h1_notMem : (1 : ℂ) ∉ T.image Prod.fst := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨p, hp, heq⟩
          exact (hT_all p hp).1 heq
        have hunit_lim : Tendsto (fun k : ℕ ↦ ∑ u ∈ U, coeff u * u ^ k) atTop (𝓝 0) := by
          refine hlead.congr fun k ↦ ?_
          rw [Finset.sum_insert h1_notMem]
          have hc1 : coeff 1 * (1 : ℂ) ^ k = -L := by simp [coeff]
          rw [hc1]
          congr 1
          refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
          · intro p hp; exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            exact Prod.ext heq ((hT_all p₁ hp₁).2.2.trans (hT_all p₂ hp₂).2.2.symm)
          · intro u hu
            rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
            exact ⟨p, hp, rfl⟩
          · intro p hp
            obtain ⟨hne1, hnorm1, hp2⟩ := hT_all p hp
            have hp0 : p.1 ≠ 0 := fun h ↦ by simp [h] at hnorm1
            have hpair : (p.1, 1) = p := Prod.ext rfl hp2.symm
            simp only [coeff, hne1, ↓reduceIte, hpair, pow_succ', mul_inv]
            field_simp [hp0, sub_ne_zero.mpr hne1]
        have hall0 := vanish_of_tendsto_sum_unit_circle U hU_unit coeff hunit_lim
        obtain ⟨p₀, hp₀⟩ := hTne
        have hc0 := hall0 p₀.1 (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p₀, hp₀, rfl⟩))
        obtain ⟨hne1, _, hp2⟩ := hT_all p₀ hp₀
        have hpair : (p₀.1, 1) = p₀ := Prod.ext rfl hp2.symm
        simp only [coeff, hne1, ↓reduceIte, hpair] at hc0
        have hcp₀ : c p₀ = 0 :=
          (mul_eq_zero.mp hc0).resolve_right (inv_ne_zero (sub_ne_zero.mpr hne1))
        exact (Finset.mem_filter.mp hp₀).2 hcp₀
  have hall_zero : ∀ p ∈ S, c p = 0 := by
    intro p hp
    by_contra hnz
    have hmem : p ∈ T := Finset.mem_filter.mpr ⟨hp, hnz⟩
    rw [hT_empty] at hmem
    exact Finset.notMem_empty p hmem
  refine ⟨hall_zero, ?_⟩
  have hzero : Tendsto (fun k : ℕ ↦ ∑ p ∈ S, c p * jordanCesaro p.1 p.2 k) atTop (𝓝 0) := by
    have hEq : (fun k : ℕ ↦ ∑ p ∈ S, c p * jordanCesaro p.1 p.2 k) = fun _ ↦ 0 := by
      funext k
      exact Finset.sum_eq_zero fun p hp ↦ by rw [hall_zero p hp, zero_mul]
    rw [hEq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim hzero

end Papers.arxiv_2606_24880
