module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Chung-Yiu Yau, Hoi-To Wai,
   "Multi-agent Performative Prediction with Greedy Deployment and Consensus Seeking Agents",
   arXiv:2209.03811 (v1), https://arxiv.org/abs/2209.03811. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Auxiliary Scalar Step-Size Recurrences (`arXiv:2209.03811v1`, Appendix E)

Scalar step-size recurrence inequalities `Lemma 6` (`main.tex:1172-1177`) and `Lemma 7`
(`main.tex:1197-1202`), together with the two-phase exact-contraction unrolling lemma
`stepSizeGeomSum_exact_le` used in `Theorem 1` (`main.tex:467, 480`), from Appendix E of Qiang Li,
Chung-Yiu Yau, and Hoi-To Wai, *Multi-agent Performative Prediction with Greedy Deployment and
Consensus Seeking Agents* (`arXiv:2209.03811v1`, 2022-09-08).

## Main declarations

* `Papers.arxiv_2209_03811.stepSizeProdSum_le_p1`: exact `Lemma 6` (`main.tex:1172`) for exponent
  `p = 1` under `γ 1 ≤ 2 / a` (also giving nonnegativity of the partial sums).
* `Papers.arxiv_2209_03811.stepSizeProdSum_le_linearRatio`: repaired `Lemma 6` (`main.tex:1172`)
  for all `p ≥ 1` under `γ 1 ≤ 1 / a` and `(γ j)^p ≤ (1 + (a / 2) * γ (j + 1)) * (γ (j + 1))^p`.
* `Papers.arxiv_2209_03811.stepSizeProdSum_le_unit`: literal-ratio `Lemma 6` (`main.tex:1172`)
  under the repaired step-size cap `γ 1 ≤ min 1 (1 / a)`.
* `Papers.arxiv_2209_03811.stepSizeGeomSum_le`: `Lemma 7` (`main.tex:1197`) for geometric decay
  `(1 - ρ / 2)` with `0 < ρ ≤ 1`.
* `Papers.arxiv_2209_03811.stepSizeGeomSum_exact_le`: two-phase exact-contraction unrolling
  for `(1 - ρ + γ (k + 1) ^ 2 * c₃ / ρ)` under the literal ratio `γ j ≤ (1 + ρ / (4 - 2 * ρ)) *
  γ (j + 1)`.

## Source correspondence

* Appendix E (`main.tex:1171-1217`): `Lemma 6` and `Lemma 7`.
-/

public section

open Finset

namespace Papers.arxiv_2209_03811

section StepSizeAux

/-- **Lemma 6 (`main.tex:1172-1177`, `p = 1`)**: if `a > 0`, `γ : ℕ → ℝ` is nonnegative and
non-increasing on `j ≥ 1` with `γ 1 ≤ 2 / a` and `γ j ≤ (1 + (a / 2) * γ (j + 1)) * γ (j + 1)`
for all `j ≥ 1`, then for every `t ≥ 1`,
`0 ≤ ∑ j ∈ Finset.Icc 1 t, γ j ^ 2 * ∏ l ∈ Finset.Icc (j + 1) t, (1 - γ l * a) ≤ (2 / a) * γ t`. -/
theorem stepSizeProdSum_le_p1 {a : ℝ} (ha : 0 < a) {γ : ℕ → ℝ}
    (hγ_nn : ∀ j ≥ 1, 0 ≤ γ j) (hγ_anti : ∀ j ≥ 1, γ (j + 1) ≤ γ j)
    (hγ1 : γ 1 ≤ 2 / a) (hratio : ∀ j ≥ 1, γ j ≤ (1 + (a / 2) * γ (j + 1)) * γ (j + 1))
    {t : ℕ} (ht : 1 ≤ t) :
    0 ≤ ∑ j ∈ Finset.Icc 1 t, γ j ^ 2 * ∏ l ∈ Finset.Icc (j + 1) t, (1 - γ l * a) ∧
      ∑ j ∈ Finset.Icc 1 t, γ j ^ 2 * ∏ l ∈ Finset.Icc (j + 1) t, (1 - γ l * a) ≤
        (2 / a) * γ t := by
  let S : ℕ → ℝ := fun k ↦
    ∑ j ∈ Finset.Icc 1 k, γ j ^ 2 * ∏ l ∈ Finset.Icc (j + 1) k, (1 - γ l * a)
  change 0 ≤ S t ∧ S t ≤ (2 / a) * γ t
  have hγ_le_first : ∀ k ≥ 1, γ k ≤ γ 1 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact (hγ_anti (m + 1) (by omega)).trans (ih (by omega))
  have hS_succ : ∀ k ≥ 1, S (k + 1) = (1 - γ (k + 1) * a) * S k + γ (k + 1) ^ 2 := by
    intro k hk
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    dsimp [S]
    rw [hsplit, Finset.sum_insert hnotmem, Finset.Icc_eq_empty (by omega), Finset.prod_empty,
      mul_one, add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k := (Finset.mem_Icc.mp hj).2
    have hIcc_ins : Finset.Icc (j + 1) (k + 1) = insert (k + 1) (Finset.Icc (j + 1) k) := by
      ext l
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem' : k + 1 ∉ Finset.Icc (j + 1) k := by simp
    rw [hIcc_ins, Finset.prod_insert hnotmem']
    ring
  induction t, ht using Nat.le_induction with
  | base =>
    dsimp [S]
    simp only [Finset.Icc_self, Finset.sum_singleton,
      Finset.Icc_eq_empty_of_lt (by omega : 1 < 2), Finset.prod_empty, mul_one]
    have h0 := hγ_nn 1 le_rfl
    refine ⟨sq_nonneg (γ 1), ?_⟩
    rw [sq]
    exact mul_le_mul_of_nonneg_right hγ1 h0
  | succ k hk ih =>
    obtain ⟨ih_nn, ih_ub⟩ := ih
    rw [hS_succ k hk]
    have hk_nn := hγ_nn k hk
    have hk1_nn := hγ_nn (k + 1) (by omega)
    have hk_le : γ k ≤ 2 / a := (hγ_le_first k hk).trans hγ1
    have hk1_le : γ (k + 1) ≤ 2 / a := (hγ_le_first (k + 1) (by omega)).trans hγ1
    by_cases hsign : γ (k + 1) ≤ 1 / a
    · have hfac_nn : 0 ≤ 1 - γ (k + 1) * a := by
        have := mul_le_mul_of_nonneg_right hsign ha.le
        rw [one_div_mul_cancel ha.ne'] at this
        linarith
      refine ⟨add_nonneg (mul_nonneg hfac_nn ih_nn) (sq_nonneg _), ?_⟩
      have h1 : (1 - γ (k + 1) * a) * S k + γ (k + 1) ^ 2 ≤
          (1 - γ (k + 1) * a) * ((2 / a) * γ k) + γ (k + 1) ^ 2 := by
        gcongr
      have h2 : (1 - γ (k + 1) * a) * ((2 / a) * γ k) + γ (k + 1) ^ 2 ≤
          (1 - γ (k + 1) * a) * ((2 / a) * ((1 + (a / 2) * γ (k + 1)) * γ (k + 1))) +
            γ (k + 1) ^ 2 := by
        have hpos2a : 0 ≤ (1 - γ (k + 1) * a) * (2 / a) :=
          mul_nonneg hfac_nn (div_nonneg zero_le_two ha.le)
        have := mul_le_mul_of_nonneg_left (hratio k hk) hpos2a
        linarith
      have halg : (1 - γ (k + 1) * a) * ((2 / a) * ((1 + (a / 2) * γ (k + 1)) * γ (k + 1))) +
            γ (k + 1) ^ 2 =
          (2 / a) * γ (k + 1) * (1 - (a ^ 2 / 2) * γ (k + 1) ^ 2) := by
        field_simp [ha.ne']
        ring
      have hsub_le : (2 / a) * γ (k + 1) * (1 - (a ^ 2 / 2) * γ (k + 1) ^ 2) ≤
          (2 / a) * γ (k + 1) := by
        have hsq_nn : 0 ≤ (a ^ 2 / 2) * γ (k + 1) ^ 2 := by positivity
        have hprod_nn : 0 ≤ (2 / a) * γ (k + 1) := by positivity
        nlinarith
      linarith
    · push Not at hsign
      have hfac_neg : 1 - γ (k + 1) * a ≤ 0 := by
        have := mul_le_mul_of_nonneg_right hsign.le ha.le
        rw [one_div_mul_cancel ha.ne'] at this
        linarith
      have hlow : 0 ≤ (1 - γ (k + 1) * a) * S k + γ (k + 1) ^ 2 := by
        have h1 : (1 - γ (k + 1) * a) * ((2 / a) * γ k) + γ (k + 1) ^ 2 ≤
            (1 - γ (k + 1) * a) * S k + γ (k + 1) ^ 2 := by
          have := mul_le_mul_of_nonpos_left ih_ub hfac_neg
          linarith
        have h2 : (1 - γ (k + 1) * a) * ((2 / a) * (2 / a)) + γ (k + 1) ^ 2 ≤
            (1 - γ (k + 1) * a) * ((2 / a) * γ k) + γ (k + 1) ^ 2 := by
          have hmul : (2 / a) * γ k ≤ (2 / a) * (2 / a) :=
            mul_le_mul_of_nonneg_left hk_le (div_nonneg zero_le_two ha.le)
          have := mul_le_mul_of_nonpos_left hmul hfac_neg
          linarith
        have halg : (1 - γ (k + 1) * a) * ((2 / a) * (2 / a)) + γ (k + 1) ^ 2 =
            (2 / a - γ (k + 1)) ^ 2 := by
          field_simp [ha.ne']
          ring
        linarith [sq_nonneg (2 / a - γ (k + 1))]
      refine ⟨hlow, ?_⟩
      have h1 : (1 - γ (k + 1) * a) * S k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hfac_neg ih_nn
      have h2 : γ (k + 1) ^ 2 ≤ (2 / a) * γ (k + 1) := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hk1_le hk1_nn
      linarith

/-- **Repaired Lemma 6 (`main.tex:1172-1177`, general `p ≥ 1`)**: if `a > 0`, `1 ≤ p`, `γ : ℕ → ℝ`
is nonnegative and non-increasing on `j ≥ 1` with `γ 1 ≤ 1 / a` and
`γ j ^ p ≤ (1 + (a / 2) * γ (j + 1)) * γ (j + 1) ^ p` for all `j ≥ 1`, then for all `t ≥ 1`,
`∑ j ∈ Icc 1 t, γ j ^ (p + 1) * ∏ l ∈ Icc (j + 1) t, (1 - γ l * a) ≤ (2 / a) * γ t ^ p`. -/
theorem stepSizeProdSum_le_linearRatio {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : 1 ≤ p) {γ : ℕ → ℝ}
    (hγ_nn : ∀ j ≥ 1, 0 ≤ γ j) (hγ_anti : ∀ j ≥ 1, γ (j + 1) ≤ γ j)
    (hγ1 : γ 1 ≤ 1 / a)
    (hratio : ∀ j ≥ 1, γ j ^ p ≤ (1 + (a / 2) * γ (j + 1)) * γ (j + 1) ^ p)
    {t : ℕ} (ht : 1 ≤ t) :
    ∑ j ∈ Finset.Icc 1 t, γ j ^ (p + 1) * ∏ l ∈ Finset.Icc (j + 1) t, (1 - γ l * a) ≤
      (2 / a) * γ t ^ p := by
  let S : ℕ → ℝ := fun k ↦
    ∑ j ∈ Finset.Icc 1 k, γ j ^ (p + 1) * ∏ l ∈ Finset.Icc (j + 1) k, (1 - γ l * a)
  change S t ≤ (2 / a) * γ t ^ p
  have hγ_le_first : ∀ k ≥ 1, γ k ≤ γ 1 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact (hγ_anti (m + 1) (by omega)).trans (ih (by omega))
  have hS_succ : ∀ k ≥ 1, S (k + 1) = (1 - γ (k + 1) * a) * S k + γ (k + 1) ^ (p + 1) := by
    intro k hk
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    dsimp [S]
    rw [hsplit, Finset.sum_insert hnotmem, Finset.Icc_eq_empty (by omega), Finset.prod_empty,
      mul_one, add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k := (Finset.mem_Icc.mp hj).2
    have hIcc_ins : Finset.Icc (j + 1) (k + 1) = insert (k + 1) (Finset.Icc (j + 1) k) := by
      ext l
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem' : k + 1 ∉ Finset.Icc (j + 1) k := by simp
    rw [hIcc_ins, Finset.prod_insert hnotmem']
    ring
  induction t, ht using Nat.le_induction with
  | base =>
    dsimp [S]
    simp only [Finset.Icc_self, Finset.sum_singleton,
      Finset.Icc_eq_empty_of_lt (by omega : 1 < 2), Finset.prod_empty, mul_one]
    have h0 := hγ_nn 1 le_rfl
    have h2a : γ 1 ≤ 2 / a := hγ1.trans (by
      rw [one_div, div_eq_mul_inv]
      exact le_mul_of_one_le_left (inv_nonneg.mpr ha.le) one_le_two)
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right h2a (pow_nonneg h0 p)
  | succ k hk ih =>
    rw [hS_succ k hk]
    have hk1_nn := hγ_nn (k + 1) (by omega)
    have hk1_le : γ (k + 1) ≤ 1 / a := (hγ_le_first (k + 1) (by omega)).trans hγ1
    have hfac_nn : 0 ≤ 1 - γ (k + 1) * a := by
      have := mul_le_mul_of_nonneg_right hk1_le ha.le
      rw [one_div_mul_cancel ha.ne'] at this
      linarith
    have h1 : (1 - γ (k + 1) * a) * S k + γ (k + 1) ^ (p + 1) ≤
        (1 - γ (k + 1) * a) * ((2 / a) * γ k ^ p) + γ (k + 1) ^ (p + 1) := by
      gcongr
    have h2 : (1 - γ (k + 1) * a) * ((2 / a) * γ k ^ p) + γ (k + 1) ^ (p + 1) ≤
        (1 - γ (k + 1) * a) * ((2 / a) * ((1 + (a / 2) * γ (k + 1)) * γ (k + 1) ^ p)) +
          γ (k + 1) ^ (p + 1) := by
      have hpos2a : 0 ≤ (1 - γ (k + 1) * a) * (2 / a) :=
        mul_nonneg hfac_nn (div_nonneg zero_le_two ha.le)
      have := mul_le_mul_of_nonneg_left (hratio k hk) hpos2a
      linarith
    have hp_ne : p ≠ 0 := by omega
    have halg : (1 - γ (k + 1) * a) * ((2 / a) * ((1 + (a / 2) * γ (k + 1)) * γ (k + 1) ^ p)) +
          γ (k + 1) ^ (p + 1) =
        (2 / a) * γ (k + 1) ^ p * (1 - (a ^ 2 / 2) * γ (k + 1) ^ 2) := by
      rw [pow_succ']
      field_simp [ha.ne']
      ring
    have hsub_le : (2 / a) * γ (k + 1) ^ p * (1 - (a ^ 2 / 2) * γ (k + 1) ^ 2) ≤
        (2 / a) * γ (k + 1) ^ p := by
      have hsq_nn : 0 ≤ (a ^ 2 / 2) * γ (k + 1) ^ 2 := by positivity
      have hprod_nn : 0 ≤ (2 / a) * γ (k + 1) ^ p :=
        mul_nonneg (div_nonneg zero_le_two ha.le) (pow_nonneg hk1_nn p)
      nlinarith
    linarith

/-- **Repaired Lemma 6 (`main.tex:1172-1177`, literal ratio under `γ 1 ≤ min 1 (1 / a)`)**:
when `γ 1 ≤ min 1 (1 / a)`, the paper's `p`-power step-size ratio condition
`γ j ^ p ≤ (1 + (a / 2) * γ (j + 1) ^ p) * γ (j + 1) ^ p` suffices for
`stepSizeProdSum_le_linearRatio`. -/
theorem stepSizeProdSum_le_unit {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : 1 ≤ p) {γ : ℕ → ℝ}
    (hγ_nn : ∀ j ≥ 1, 0 ≤ γ j) (hγ_anti : ∀ j ≥ 1, γ (j + 1) ≤ γ j)
    (hγ1_one : γ 1 ≤ 1) (hγ1_a : γ 1 ≤ 1 / a)
    (hratio : ∀ j ≥ 1, γ j ^ p ≤ (1 + (a / 2) * γ (j + 1) ^ p) * γ (j + 1) ^ p)
    {t : ℕ} (ht : 1 ≤ t) :
    ∑ j ∈ Finset.Icc 1 t, γ j ^ (p + 1) * ∏ l ∈ Finset.Icc (j + 1) t, (1 - γ l * a) ≤
      (2 / a) * γ t ^ p := by
  have hγ_le_first : ∀ k ≥ 1, γ k ≤ γ 1 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact (hγ_anti (m + 1) (by omega)).trans (ih (by omega))
  refine stepSizeProdSum_le_linearRatio ha hp hγ_nn hγ_anti hγ1_a (fun j hj ↦ ?_) ht
  have hj1_nn : 0 ≤ γ (j + 1) := hγ_nn (j + 1) (by omega)
  have hj1_le1 : γ (j + 1) ≤ 1 := (hγ_le_first (j + 1) (by omega)).trans hγ1_one
  have hpow_le : γ (j + 1) ^ p ≤ γ (j + 1) := pow_le_of_le_one hj1_nn hj1_le1 (by omega)
  have hlin : (1 + (a / 2) * γ (j + 1) ^ p) * γ (j + 1) ^ p ≤
      (1 + (a / 2) * γ (j + 1)) * γ (j + 1) ^ p := by
    gcongr
  exact (hratio j hj).trans hlin

/-- **Lemma 7 (`main.tex:1197-1202`)**: if `0 < ρ ≤ 1`, `γ : ℕ → ℝ` is nonnegative on `j ≥ 1`, and
`γ j ^ p ≤ (1 + ρ / (4 - 2 * ρ)) * γ (j + 1) ^ p` for all `j ≥ 1`, then for every `t : ℕ`,
`∑ i ∈ Finset.Icc 1 (t + 1), (1 - ρ / 2) ^ (t + 1 - i) * γ i ^ p ≤ (4 / ρ) * γ (t + 1) ^ p`. -/
theorem stepSizeGeomSum_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (p : ℕ) {γ : ℕ → ℝ}
    (hγ_nn : ∀ j ≥ 1, 0 ≤ γ j)
    (hratio : ∀ j ≥ 1, γ j ^ p ≤ (1 + ρ / (4 - 2 * ρ)) * γ (j + 1) ^ p) (t : ℕ) :
    ∑ i ∈ Finset.Icc 1 (t + 1), (1 - ρ / 2) ^ (t + 1 - i) * γ i ^ p ≤
      (4 / ρ) * γ (t + 1) ^ p := by
  have h2ρ_ne : 2 - ρ ≠ 0 := by linarith
  have hden_pos : 0 < 4 - 2 * ρ := by linarith
  have h1ρ_nn : 0 ≤ 1 - ρ / 2 := by linarith
  have hstep_id : (1 - ρ / 2) * (1 + ρ / (4 - 2 * ρ)) = 1 - ρ / 4 := by
    have h1 : 1 - ρ / 2 = (2 - ρ) / 2 := by ring
    have h2 : 1 + ρ / (4 - 2 * ρ) = (4 - ρ) / (4 - 2 * ρ) := by
      rw [one_add_div hden_pos.ne']
      congr 1
      ring
    rw [h1, h2, div_mul_div_comm]
    have hden_eq : 2 * (4 - 2 * ρ) = (2 - ρ) * 4 := by ring
    rw [hden_eq, mul_comm (2 - ρ) 4, mul_comm (2 - ρ) (4 - ρ), mul_div_mul_right _ _ h2ρ_ne]
    ring
  induction t with
  | zero =>
    simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul]
    have h1le : 1 ≤ 4 / ρ := by
      rw [one_le_div hρ0]
      linarith
    have hpow_nn : 0 ≤ γ 1 ^ p := pow_nonneg (hγ_nn 1 le_rfl) p
    nlinarith
  | succ t ih =>
    have hsplit : Finset.Icc 1 (t + 1 + 1) = insert (t + 2) (Finset.Icc 1 (t + 1)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : t + 2 ∉ Finset.Icc 1 (t + 1) := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have hhead : (1 - ρ / 2) ^ (t + 1 + 1 - (t + 2)) * γ (t + 2) ^ p = γ (t + 2) ^ p := by
      rw [show t + 1 + 1 - (t + 2) = 0 by omega, pow_zero, one_mul]
    have htail :
        ∑ i ∈ Finset.Icc 1 (t + 1), (1 - ρ / 2) ^ (t + 1 + 1 - i) * γ i ^ p =
          (1 - ρ / 2) * ∑ i ∈ Finset.Icc 1 (t + 1), (1 - ρ / 2) ^ (t + 1 - i) * γ i ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ t + 1 := (Finset.mem_Icc.mp hi).2
      rw [show t + 1 + 1 - i = (t + 1 - i) + 1 by omega, pow_succ']
      ring
    rw [hhead, htail]
    have hih_scaled :
        (1 - ρ / 2) * ∑ i ∈ Finset.Icc 1 (t + 1), (1 - ρ / 2) ^ (t + 1 - i) * γ i ^ p ≤
          (1 - ρ / 2) * ((4 / ρ) * γ (t + 1) ^ p) :=
      mul_le_mul_of_nonneg_left ih h1ρ_nn
    have hratio_t := hratio (t + 1) (by omega)
    have hscale :
        (1 - ρ / 2) * ((4 / ρ) * γ (t + 1) ^ p) ≤
          (1 - ρ / 2) * ((4 / ρ) * ((1 + ρ / (4 - 2 * ρ)) * γ (t + 2) ^ p)) := by
      gcongr
    have halg : (1 - ρ / 2) * ((4 / ρ) * ((1 + ρ / (4 - 2 * ρ)) * γ (t + 2) ^ p)) +
          γ (t + 2) ^ p =
        (4 / ρ) * γ (t + 2) ^ p := by
      calc (1 - ρ / 2) * ((4 / ρ) * ((1 + ρ / (4 - 2 * ρ)) * γ (t + 2) ^ p)) + γ (t + 2) ^ p
          = ((1 - ρ / 2) * (1 + ρ / (4 - 2 * ρ))) * (4 / ρ) * γ (t + 2) ^ p +
              γ (t + 2) ^ p := by ring
        _ = (1 - ρ / 4) * (4 / ρ) * γ (t + 2) ^ p + γ (t + 2) ^ p := by rw [hstep_id]
        _ = (4 / ρ) * γ (t + 2) ^ p := by
            field_simp [hρ0.ne']
            ring
    linarith

/-- Two-phase exact-contraction unrolling for consensus error under the literal step-size ratio
condition `γ j ≤ (1 + ρ / (4 - 2 * ρ)) * γ (j + 1)` (`main.tex:467`): tracking the exact one-step
contraction factor `1 - ρ + γ (k + 1) ^ 2 * c₃ / ρ` (where `c₃ * γ 1 ^ 2 / ρ ≤ ρ / 2`) yields
`u (t + 1) ≤ (1 - ρ / 2) ^ (t + 1) * u 0 + (4 / ρ) * C * γ (t + 1) ^ 2` without squaring the
ratio bound. -/
theorem stepSizeGeomSum_exact_le {ρ c₃ C : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hc₃ : 0 ≤ c₃) (hC : 0 ≤ C) {γ u : ℕ → ℝ}
    (hγ_nn : ∀ j ≥ 1, 0 ≤ γ j) (hγ_anti : ∀ j ≥ 1, γ (j + 1) ≤ γ j)
    (hγ1_c3 : c₃ * γ 1 ^ 2 / ρ ≤ ρ / 2)
    (hratio : ∀ j ≥ 1, γ j ≤ (1 + ρ / (4 - 2 * ρ)) * γ (j + 1))
    (hu0 : 0 ≤ u 0)
    (hu_step : ∀ k : ℕ,
      u (k + 1) ≤ (1 - ρ + γ (k + 1) ^ 2 * c₃ / ρ) * u k + C * γ (k + 1) ^ 2)
    (t : ℕ) :
    u (t + 1) ≤ (1 - ρ / 2) ^ (t + 1) * u 0 + (4 / ρ) * C * γ (t + 1) ^ 2 := by
  let a : ℕ → ℝ := fun k ↦ 1 - ρ + γ k ^ 2 * c₃ / ρ
  let S : ℕ → ℝ := Nat.rec 0 (fun k s ↦ a (k + 1) * s + γ (k + 1) ^ 2)
  have hγ_le_first : ∀ k ≥ 1, γ k ≤ γ 1 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact (hγ_anti (m + 1) (by omega)).trans (ih (by omega))
  have ha_nn : ∀ k ≥ 1, 0 ≤ a k := fun k _ ↦ by
    dsimp [a]
    have h1 : 0 ≤ 1 - ρ := by linarith only [hρ1]
    have h2 : 0 ≤ γ k ^ 2 * c₃ / ρ := by positivity
    linarith only [h1, h2]
  have ha_le : ∀ k ≥ 1, a k ≤ 1 - ρ / 2 := fun k hk ↦ by
    dsimp [a]
    have hsq : γ k ^ 2 ≤ γ 1 ^ 2 := pow_le_pow_left₀ (hγ_nn k hk) (hγ_le_first k hk) 2
    have h1 : γ k ^ 2 * c₃ / ρ ≤ c₃ * γ 1 ^ 2 / ρ := by
      have hmul := mul_le_mul_of_nonneg_right hsq hc₃
      have hdiv := div_le_div_of_nonneg_right hmul hρ0.le
      exact hdiv.trans_eq (by ring)
    linarith only [h1, hγ1_c3]
  have h1ρ2_nn : 0 ≤ 1 - ρ / 2 := by linarith only [hρ1]
  have hS_nn : ∀ k : ℕ, 0 ≤ S k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      change 0 ≤ a (k + 1) * S k + γ (k + 1) ^ 2
      exact add_nonneg (mul_nonneg (ha_nn (k + 1) (by omega)) ih) (sq_nonneg _)
  have hu_unroll : ∀ k : ℕ, u k ≤ (1 - ρ / 2) ^ k * u 0 + C * S k := by
    intro k
    induction k with
    | zero =>
      change u 0 ≤ (1 - ρ / 2) ^ 0 * u 0 + C * 0
      simp only [pow_zero, one_mul, mul_zero, add_zero, le_refl]
    | succ k ih =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hstep := hu_step k
      have ha_k := ha_nn (k + 1) hk1
      have ha_ub := ha_le (k + 1) hk1
      have h1 : a (k + 1) * u k ≤ a (k + 1) * ((1 - ρ / 2) ^ k * u 0 + C * S k) :=
        mul_le_mul_of_nonneg_left ih ha_k
      have h2 : a (k + 1) * ((1 - ρ / 2) ^ k * u 0) ≤ (1 - ρ / 2) ^ (k + 1) * u 0 := by
        rw [pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_right ha_ub (mul_nonneg (pow_nonneg h1ρ2_nn k) hu0)
      have hS_eq : S (k + 1) = a (k + 1) * S k + γ (k + 1) ^ 2 := rfl
      rw [hS_eq]
      linarith only [hstep, h1, h2]
  have hS_global : ∀ k : ℕ, S k ≤ (2 / ρ) * γ 1 ^ 2 := by
    intro k
    induction k with
    | zero =>
      change (0 : ℝ) ≤ (2 / ρ) * γ 1 ^ 2
      positivity
    | succ k ih =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hS_eq : S (k + 1) = a (k + 1) * S k + γ (k + 1) ^ 2 := rfl
      have h1 : a (k + 1) * S k ≤ (1 - ρ / 2) * ((2 / ρ) * γ 1 ^ 2) :=
        mul_le_mul (ha_le (k + 1) hk1) ih (hS_nn k) h1ρ2_nn
      have h2 : γ (k + 1) ^ 2 ≤ γ 1 ^ 2 :=
        pow_le_pow_left₀ (hγ_nn (k + 1) hk1) (hγ_le_first (k + 1) hk1) 2
      have hid : (1 - ρ / 2) * ((2 / ρ) * γ 1 ^ 2) + γ 1 ^ 2 = (2 / ρ) * γ 1 ^ 2 := by
        field_simp [hρ0.ne']; ring
      linarith only [hS_eq, h1, h2, hid]
  have hphase_alg : (1 - 3 * ρ / 4) * (1 + ρ / (4 - 2 * ρ)) ^ 2 ≤ 1 - ρ / 4 := by
    have h42 : 0 < 4 - 2 * ρ := by linarith only [hρ1]
    have h41 : 0 < 4 - ρ := by linarith only [hρ1]
    have h1 : 1 + ρ / (4 - 2 * ρ) = (4 - ρ) / (4 - 2 * ρ) := by
      rw [one_add_div h42.ne']
      congr 1; ring
    rw [h1, div_pow, mul_div_assoc', div_le_iff₀ (sq_pos_of_pos h42)]
    have hid : (1 - 3 * ρ / 4) * (4 - ρ) ^ 2 =
        (4 - ρ) * ((4 - 2 * ρ) ^ 2 - ρ ^ 2) / 4 := by ring
    have hsq_nn : 0 ≤ (4 - ρ) * ρ ^ 2 := mul_nonneg h41.le (sq_nonneg ρ)
    nlinarith only [hid, hsq_nn]
  have hS_tight : ∀ k ≥ 1, S k ≤ (4 / ρ) * γ k ^ 2 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have hS1 : S 1 = γ 1 ^ 2 := by
        change a 1 * 0 + γ 1 ^ 2 = γ 1 ^ 2
        ring
      have h14 : 1 ≤ 4 / ρ := by
        rw [one_le_div hρ0]
        linarith only [hρ1]
      rw [hS1]
      nlinarith only [h14, sq_nonneg (γ 1)]
    | succ k hk ih =>
      have hk1 : 1 ≤ k + 1 := by omega
      rcases le_or_gt (γ 1 ^ 2) (2 * γ (k + 1) ^ 2) with hlarge | hsmall
      · have hg := hS_global (k + 1)
        have h1 : (2 / ρ) * γ 1 ^ 2 ≤ (2 / ρ) * (2 * γ (k + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hlarge (by positivity)
        have hid : (2 / ρ) * (2 * γ (k + 1) ^ 2) = (4 / ρ) * γ (k + 1) ^ 2 := by ring
        linarith only [hg, h1, hid]
      · have hhalf : γ (k + 1) ^ 2 ≤ (1 / 2 : ℝ) * γ 1 ^ 2 := by linarith only [hsmall]
        have ha_tight : a (k + 1) ≤ 1 - 3 * ρ / 4 := by
          dsimp [a]
          have h1 : γ (k + 1) ^ 2 * c₃ / ρ ≤ (1 / 2 : ℝ) * (c₃ * γ 1 ^ 2 / ρ) := by
            have hm := mul_le_mul_of_nonneg_right hhalf hc₃
            have hd := div_le_div_of_nonneg_right hm hρ0.le
            exact hd.trans_eq (by ring)
          linarith only [h1, hγ1_c3]
        have h42 : 0 < 4 - 2 * ρ := by linarith only [hρ1]
        have hr_nn : 0 ≤ 1 + ρ / (4 - 2 * ρ) := by positivity
        have hsq_ratio : γ k ^ 2 ≤ (1 + ρ / (4 - 2 * ρ)) ^ 2 * γ (k + 1) ^ 2 := by
          have h1 := pow_le_pow_left₀ (hγ_nn k hk) (hratio k hk) 2
          rwa [mul_pow] at h1
        have h34_nn : 0 ≤ 1 - 3 * ρ / 4 := by linarith only [hρ1]
        have hS_eq : S (k + 1) = a (k + 1) * S k + γ (k + 1) ^ 2 := rfl
        have hstep1 : a (k + 1) * S k ≤ (1 - 3 * ρ / 4) * ((4 / ρ) * γ k ^ 2) :=
          mul_le_mul ha_tight ih (hS_nn k) h34_nn
        have hstep2 : (1 - 3 * ρ / 4) * ((4 / ρ) * γ k ^ 2) ≤
            (1 - 3 * ρ / 4) * ((4 / ρ) * ((1 + ρ / (4 - 2 * ρ)) ^ 2 * γ (k + 1) ^ 2)) := by
          have hc : 0 ≤ (1 - 3 * ρ / 4) * (4 / ρ) := by positivity
          have hm := mul_le_mul_of_nonneg_left hsq_ratio hc
          linarith only [hm]
        have hstep3 : (1 - 3 * ρ / 4) * ((4 / ρ) * ((1 + ρ / (4 - 2 * ρ)) ^ 2 *
              γ (k + 1) ^ 2)) ≤
            (1 - ρ / 4) * (4 / ρ) * γ (k + 1) ^ 2 := by
          have hm := mul_le_mul_of_nonneg_right hphase_alg
            (by positivity : 0 ≤ (4 / ρ) * γ (k + 1) ^ 2)
          linarith only [hm]
        have hid : (1 - ρ / 4) * (4 / ρ) * γ (k + 1) ^ 2 + γ (k + 1) ^ 2 =
            (4 / ρ) * γ (k + 1) ^ 2 := by
          field_simp [hρ0.ne']; ring
        linarith only [hS_eq, hstep1, hstep2, hstep3, hid]
  have hu := hu_unroll (t + 1)
  have hS := mul_le_mul_of_nonneg_left (hS_tight (t + 1) (by omega)) hC
  linarith only [hu, hS]

end StepSizeAux

end Papers.arxiv_2209_03811
