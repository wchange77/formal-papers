

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Terry Lyons, Andrew D. McLeod, "Higher
   Order Lipschitz Sandwich Theorems", arXiv:2404.06849, https://arxiv.org/abs/2404.06849.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06849.LipschitzNesting
public import Papers.arxiv_2404_06849.PointwiseEstimates
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Local Lipschitz Bounds II for Stein–Whitney Jets

This module establishes the second local Lipschitz estimate on intersections
`Ω = Γ ∩ Metric.closedBall (z : V) δ` for lower exponents `θ ∈ (q, q + 1]` with `q < n` and
`n < ρ`, obtained by iteratively combining local same-order estimates (`PointwiseEstimates`) with
lower-order Lipschitz nesting (`LipschitzNesting`).

Neither completeness of `V` or `W` nor closedness of `Γ` is required, and all unused ambient
hypotheses are omitted.

## Main declarations

- `SteinJet.localBoundSeq`: recursive upper-bound sequence `E_{n - s}` with `@[simp, grind =]`
  equations `localBoundSeq_zero` and `localBoundSeq_succ`, lower bound `le_localBoundSeq`,
  nonnegativity `localBoundSeq_nonneg`, and zero-basepoint closed form `localBoundSeq_zero_r0`.
- `SteinJet.localBoundGeom`: geometric-sum sequence `\mathbf{X}_t(\delta)` with
  `localBoundGeom_def`, `localBoundGeom_zero`, exact recurrence `localBoundGeom_succ`,
  `localBoundGeom_nonneg`, `le_localBoundGeom_of_pos`, and `localBoundGeom_le_geom`.
- `SteinJet.localBoundCalE`: closed-form small-radius bound `\mathcal{E}` with
  `localBoundCalE_def` and `localBoundCalE_nonneg`.
- `SteinJet.localBoundDeltaStar`: positive radius threshold `δ_* ≤ 1` depending only on
  `(A, r₀, ρ, n)` with `localBoundDeltaStar_def`, `localBoundDeltaStar_pos`,
  `localBoundDeltaStar_le_one`, `localBoundDeltaStar_spec`, `localBoundSeq_eq_calE`, and
  `localBoundSeq_sub_eq_localBoundCalE`.
- `SteinJet.isSteinLip_trunc_restrict_closedBall_step`,
  `SteinJet.steinLipNorm_trunc_restrict_closedBall_le_localBoundSeq`: inductive integer-order
  local bounds `‖F_{[n - (s + 1)]}‖_{Lip(n - s, Ω, W)} ≤ E_{n - s}` for `s < n`.
- `SteinJet.isSteinLip_trunc_restrict_closedBall_of_le`,
  `SteinJet.steinLipNorm_trunc_restrict_closedBall_le_localBoundSeq_final`: general lower-order
  local Lipschitz bound on `Ω` for `θ ∈ (q, q + 1]`, `q < n`, and `δ ∈ [0, 1]`.
- `SteinJet.steinLipNorm_trunc_restrict_closedBall_le_of_zero`: explicit specialization when all
  derivatives up to order `n` vanish at `z` (`r₀ = 0`).
- `SteinJet.steinLipNorm_trunc_restrict_closedBall_le_calE`: explicit small-radius specialization
  when `0 < r₀ < A` and `δ ∈ [0, localBoundDeltaStar A r₀ ρ n]`.

## Source correspondence

- `main.tex`, Section 7 (lines 4458–5380):
  - `\label{lip_k_ball_control_Es_statement}`: `SteinJet.localBoundSeq`,
    `SteinJet.localBoundSeq_zero`, `SteinJet.localBoundSeq_succ`.
  - `\label{lip_k_ball_norm_control_r0>0_bX_t_statement}`: `SteinJet.localBoundGeom`,
    `SteinJet.localBoundGeom_zero`, `SteinJet.localBoundGeom_succ`.
  - `\label{lip_k_ball_norm_cal_e_def}`: `SteinJet.localBoundCalE`.
  - `\label{lip_k_ball_control_claim_1}`: `SteinJet.le_localBoundSeq`.
  - `\label{lip_k_ball_control_claim_2}`: `SteinJet.isSteinLip_trunc_restrict_closedBall_step`,
    `SteinJet.steinLipNorm_trunc_restrict_closedBall_le_localBoundSeq`.
  - `\label{lip_k_func_ext_lemma_gen_eta}`, `\label{lip_k_ext_gen_eta_lemma_eta_lip_bound}`:
    `SteinJet.isSteinLip_trunc_restrict_closedBall_of_le`,
    `SteinJet.steinLipNorm_trunc_restrict_closedBall_le_localBoundSeq_final`.
  - `\label{lip_k_ball_control_r0=0_conc}`:
    `SteinJet.steinLipNorm_trunc_restrict_closedBall_le_of_zero`.
  - `\label{lip_k_ball_control_de<de_star_conds}`, `\label{lip_k_ball_control_r0>0_E_n-t}`,
    `\label{lip_k_ball_control_r0>0_conc}`: `SteinJet.localBoundDeltaStar`,
    `SteinJet.localBoundSeq_eq_calE`, `SteinJet.steinLipNorm_trunc_restrict_closedBall_le_calE`.

-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2404_06849

namespace SteinJet

section LocalBoundSequences

/-- Recursive upper-bound sequence `E_{n - s}` controlling the `Lip(n - s, Ω, W)` norm of the
truncated jet `F_{[n - (s + 1)]}` on `Ω = Γ ∩ closedBall z δ`. -/
noncomputable def localBoundSeq (A r₀ ρ : ℝ) (n : ℕ) (δ : ℝ) : ℕ → ℝ
  | 0 => (1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2)) *
      max ((2 * δ) ^ ((ρ - (n : ℝ)) / 2) * A)
        (min A (δ ^ (ρ - (n : ℝ)) * A + r₀ * Real.exp δ))
  | s + 1 => (1 + Real.sqrt (2 * δ)) *
      max (Real.sqrt (2 * δ) * localBoundSeq A r₀ ρ n δ s)
        (min (localBoundSeq A r₀ ρ n δ s)
          (δ * localBoundSeq A r₀ ρ n δ s + r₀ * Real.exp δ))

@[simp, grind =]
theorem localBoundSeq_zero (A r₀ ρ : ℝ) (n : ℕ) (δ : ℝ) :
    localBoundSeq A r₀ ρ n δ 0 =
      (1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2)) *
        max ((2 * δ) ^ ((ρ - (n : ℝ)) / 2) * A)
          (min A (δ ^ (ρ - (n : ℝ)) * A + r₀ * Real.exp δ)) := rfl

@[simp, grind =]
theorem localBoundSeq_succ (A r₀ ρ : ℝ) (n : ℕ) (δ : ℝ) (s : ℕ) :
    localBoundSeq A r₀ ρ n δ (s + 1) =
      (1 + Real.sqrt (2 * δ)) *
        max (Real.sqrt (2 * δ) * localBoundSeq A r₀ ρ n δ s)
          (min (localBoundSeq A r₀ ρ n δ s)
            (δ * localBoundSeq A r₀ ρ n δ s + r₀ * Real.exp δ)) := rfl

/-- Lower bound `r₀ ≤ localBoundSeq A r₀ ρ n δ s` for `0 ≤ r₀ ≤ A` and `0 ≤ δ`. -/
theorem le_localBoundSeq {A r₀ : ℝ} (ρ : ℝ) (n : ℕ) {δ : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₀A : r₀ ≤ A) (hδ : 0 ≤ δ) (s : ℕ) :
    r₀ ≤ localBoundSeq A r₀ ρ n δ s := by
  have hA : 0 ≤ A := hr₀.trans hr₀A
  have hexp : 1 ≤ Real.exp δ := Real.one_le_exp hδ
  have hr₀_exp : r₀ ≤ r₀ * Real.exp δ := by nlinarith
  induction s with
  | zero =>
    rw [localBoundSeq_zero]
    have hpow : 0 ≤ (2 * δ) ^ ((ρ - (n : ℝ)) / 2) := Real.rpow_nonneg (by linarith) _
    have hpow_δ : 0 ≤ δ ^ (ρ - (n : ℝ)) * A := mul_nonneg (Real.rpow_nonneg hδ _) hA
    have hmin : r₀ ≤ min A (δ ^ (ρ - (n : ℝ)) * A + r₀ * Real.exp δ) :=
      le_min hr₀A (by linarith)
    have hmax : r₀ ≤ max ((2 * δ) ^ ((ρ - (n : ℝ)) / 2) * A)
        (min A (δ ^ (ρ - (n : ℝ)) * A + r₀ * Real.exp δ)) :=
      hmin.trans (le_max_right _ _)
    nlinarith
  | succ s ih =>
    rw [localBoundSeq_succ]
    have hE : 0 ≤ localBoundSeq A r₀ ρ n δ s := hr₀.trans ih
    have hsqrt : 0 ≤ Real.sqrt (2 * δ) := Real.sqrt_nonneg _
    have hmin : r₀ ≤ min (localBoundSeq A r₀ ρ n δ s)
        (δ * localBoundSeq A r₀ ρ n δ s + r₀ * Real.exp δ) :=
      le_min ih (by nlinarith)
    have hmax : r₀ ≤ max (Real.sqrt (2 * δ) * localBoundSeq A r₀ ρ n δ s)
        (min (localBoundSeq A r₀ ρ n δ s)
          (δ * localBoundSeq A r₀ ρ n δ s + r₀ * Real.exp δ)) :=
      hmin.trans (le_max_right _ _)
    nlinarith

/-- Nonnegativity of `SteinJet.localBoundSeq` for `0 ≤ A` and `0 ≤ δ`. -/
theorem localBoundSeq_nonneg {A : ℝ} (r₀ ρ : ℝ) (n : ℕ) {δ : ℝ}
    (hA : 0 ≤ A) (hδ : 0 ≤ δ) (s : ℕ) :
    0 ≤ localBoundSeq A r₀ ρ n δ s := by
  induction s with
  | zero =>
    rw [localBoundSeq_zero]
    have hpow : 0 ≤ (2 * δ) ^ ((ρ - (n : ℝ)) / 2) := Real.rpow_nonneg (by linarith) _
    exact mul_nonneg (by linarith) (le_max_of_le_left (mul_nonneg hpow hA))
  | succ s ih =>
    rw [localBoundSeq_succ]
    have hsqrt : 0 ≤ Real.sqrt (2 * δ) := Real.sqrt_nonneg _
    exact mul_nonneg (by linarith) (le_max_of_le_left (mul_nonneg hsqrt ih))

/-- Geometric-sum term `\mathbf{X}_t(\delta)` appearing in the closed-form evaluation of
`SteinJet.localBoundSeq` for small radii when `0 < r₀ < A`. -/
noncomputable def localBoundGeom (r₀ δ : ℝ) (t : ℕ) : ℝ :=
  (1 + Real.sqrt (2 * δ)) * r₀ * Real.exp δ *
    ∑ j ∈ Finset.range t, δ ^ j * (1 + Real.sqrt (2 * δ)) ^ j

/-- Definitional unfolding of `SteinJet.localBoundGeom`. -/
theorem localBoundGeom_def (r₀ δ : ℝ) (t : ℕ) :
    localBoundGeom r₀ δ t =
      (1 + Real.sqrt (2 * δ)) * r₀ * Real.exp δ *
        ∑ j ∈ Finset.range t, δ ^ j * (1 + Real.sqrt (2 * δ)) ^ j := rfl

@[simp, grind =]
theorem localBoundGeom_zero (r₀ δ : ℝ) : localBoundGeom r₀ δ 0 = 0 := by
  simp [localBoundGeom_def]

/-- Exact one-step recurrence for `SteinJet.localBoundGeom`. -/
theorem localBoundGeom_succ (r₀ δ : ℝ) (t : ℕ) :
    localBoundGeom r₀ δ (t + 1) =
      (1 + Real.sqrt (2 * δ)) * (r₀ * Real.exp δ + δ * localBoundGeom r₀ δ t) := by
  rw [localBoundGeom_def, localBoundGeom_def, Finset.sum_range_succ']
  simp only [pow_zero, mul_one, pow_succ]
  have hsum :
      ∑ k ∈ Finset.range t, (δ ^ k * δ) * ((1 + Real.sqrt (2 * δ)) ^ k * (1 + Real.sqrt (2 * δ))) =
        δ * (1 + Real.sqrt (2 * δ)) *
          ∑ k ∈ Finset.range t, δ ^ k * (1 + Real.sqrt (2 * δ)) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]
  ring

/-- Nonnegativity of `SteinJet.localBoundGeom` for `0 ≤ r₀` and `0 ≤ δ`. -/
theorem localBoundGeom_nonneg {r₀ δ : ℝ} (hr₀ : 0 ≤ r₀) (hδ : 0 ≤ δ) (t : ℕ) :
    0 ≤ localBoundGeom r₀ δ t := by
  rw [localBoundGeom_def]
  have hsqrt : 0 ≤ Real.sqrt (2 * δ) := Real.sqrt_nonneg _
  refine mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hr₀) (Real.exp_pos δ).le) ?_
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hδ j) (pow_nonneg (by linarith) j)

/-- Lower bound `(1 + √(2δ)) * r₀ * exp δ ≤ localBoundGeom r₀ δ t` for `1 ≤ t`, `0 ≤ r₀`, and
`0 ≤ δ`. -/
theorem le_localBoundGeom_of_pos {r₀ δ : ℝ} (hr₀ : 0 ≤ r₀) (hδ : 0 ≤ δ) {t : ℕ} (ht : 1 ≤ t) :
    (1 + Real.sqrt (2 * δ)) * r₀ * Real.exp δ ≤ localBoundGeom r₀ δ t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [localBoundGeom_succ]
  have hgeom : 0 ≤ localBoundGeom r₀ δ m := localBoundGeom_nonneg hr₀ hδ m
  have hterm : 0 ≤ δ * localBoundGeom r₀ δ m := mul_nonneg hδ hgeom
  have hfac : 0 ≤ 1 + Real.sqrt (2 * δ) := by linarith [Real.sqrt_nonneg (2 * δ)]
  nlinarith

/-- Geometric-series upper bound on `SteinJet.localBoundGeom` when `0 ≤ r₀`, `0 ≤ δ`, and
`2 * δ < 1`. -/
theorem localBoundGeom_le_geom {r₀ δ : ℝ} (hr₀ : 0 ≤ r₀) (hδ : 0 ≤ δ) (h2δ : 2 * δ < 1) (t : ℕ) :
    localBoundGeom r₀ δ t ≤
      (1 + Real.sqrt (2 * δ)) * r₀ * Real.exp δ * ((1 - (2 * δ) ^ t) / (1 - 2 * δ)) := by
  rw [localBoundGeom_def]
  have hsqrt_nonneg : 0 ≤ Real.sqrt (2 * δ) := Real.sqrt_nonneg _
  have hsqrt_lt : Real.sqrt (2 * δ) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; linarith
  have hfac : 0 ≤ (1 + Real.sqrt (2 * δ)) * r₀ * Real.exp δ :=
    mul_nonneg (mul_nonneg (by linarith) hr₀) (Real.exp_pos δ).le
  refine mul_le_mul_of_nonneg_left ?_ hfac
  have hsum :
      ∑ j ∈ Finset.range t, δ ^ j * (1 + Real.sqrt (2 * δ)) ^ j ≤
        ∑ j ∈ Finset.range t, (2 * δ) ^ j := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hδ (by linarith)) (by nlinarith) j
  refine hsum.trans_eq ?_
  have hne : (2 * δ : ℝ) ≠ 1 := ne_of_lt h2δ
  rw [geom_sum_eq hne]
  have hne' : (1 - 2 * δ : ℝ) ≠ 0 := by linarith
  field_simp [sub_ne_zero.mpr hne, hne']
  ring

/-- Closed-form small-radius bound `\mathcal{E}` for `localBoundSeq A r₀ ρ n δ (n - (q + 1))` when
`0 < r₀ < A` and `δ ∈ [0, localBoundDeltaStar A r₀ ρ n]`. -/
noncomputable def localBoundCalE (A r₀ ρ : ℝ) (n q : ℕ) (δ : ℝ) : ℝ :=
  (1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2)) * (1 + Real.sqrt (2 * δ)) ^ (n - (q + 1)) *
      (δ ^ (ρ - ((q : ℝ) + 1)) * A + r₀ * δ ^ (n - (q + 1)) * Real.exp δ) +
    localBoundGeom r₀ δ (n - (q + 1))

/-- Definitional unfolding of `SteinJet.localBoundCalE`. -/
theorem localBoundCalE_def (A r₀ ρ : ℝ) (n q : ℕ) (δ : ℝ) :
    localBoundCalE A r₀ ρ n q δ =
      (1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2)) * (1 + Real.sqrt (2 * δ)) ^ (n - (q + 1)) *
          (δ ^ (ρ - ((q : ℝ) + 1)) * A + r₀ * δ ^ (n - (q + 1)) * Real.exp δ) +
        localBoundGeom r₀ δ (n - (q + 1)) := rfl

/-- Nonnegativity of `SteinJet.localBoundCalE` for `0 ≤ A`, `0 ≤ r₀`, and `0 ≤ δ`. -/
theorem localBoundCalE_nonneg {A r₀ : ℝ} (ρ : ℝ) (n q : ℕ) {δ : ℝ}
    (hA : 0 ≤ A) (hr₀ : 0 ≤ r₀) (hδ : 0 ≤ δ) :
    0 ≤ localBoundCalE A r₀ ρ n q δ := by
  rw [localBoundCalE_def]
  have h1 : 0 ≤ 1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2) := by
    linarith [Real.rpow_nonneg (show 0 ≤ 2 * δ by linarith) ((ρ - (n : ℝ)) / 2)]
  have h2 : 0 ≤ (1 + Real.sqrt (2 * δ)) ^ (n - (q + 1)) :=
    pow_nonneg (by linarith [Real.sqrt_nonneg (2 * δ)]) _
  have h3 : 0 ≤ δ ^ (ρ - ((q : ℝ) + 1)) * A + r₀ * δ ^ (n - (q + 1)) * Real.exp δ :=
    add_nonneg (mul_nonneg (Real.rpow_nonneg hδ _) hA)
      (mul_nonneg (mul_nonneg hr₀ (pow_nonneg hδ _)) (Real.exp_pos δ).le)
  exact add_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) (localBoundGeom_nonneg hr₀ hδ _)

/-- Exact closed form of `SteinJet.localBoundSeq` at `r₀ = 0` for `0 ≤ A`, `(n : ℝ) < ρ`, and
`δ ∈ Set.Icc (0 : ℝ) 1`. -/
theorem localBoundSeq_zero_r0 {A ρ δ : ℝ} {n : ℕ}
    (hA : 0 ≤ A) (hρ : (n : ℝ) < ρ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (s : ℕ) :
    localBoundSeq A 0 ρ n δ s =
      (1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2)) * (1 + Real.sqrt (2 * δ)) ^ s *
        (2 * δ) ^ ((ρ - (n : ℝ) + (s : ℝ)) / 2) * A := by
  have hρn : 0 < ρ - (n : ℝ) := sub_pos.mpr hρ
  induction s with
  | zero =>
    rw [localBoundSeq_zero, zero_mul, add_zero, Nat.cast_zero, add_zero, pow_zero, mul_one]
    have hpow_le_one : δ ^ (ρ - (n : ℝ)) ≤ 1 := Real.rpow_le_one hδ.1 hδ.2 hρn.le
    have hmin : min A (δ ^ (ρ - (n : ℝ)) * A) = δ ^ (ρ - (n : ℝ)) * A :=
      min_eq_right (by nlinarith)
    have hpow_le_half : δ ^ (ρ - (n : ℝ)) ≤ (2 * δ) ^ ((ρ - (n : ℝ)) / 2) := by
      calc
        δ ^ (ρ - (n : ℝ)) ≤ δ ^ ((ρ - (n : ℝ)) / 2) :=
          Real.rpow_le_rpow_of_exponent_ge' hδ.1 hδ.2 (by linarith) (by linarith)
        _ ≤ (2 * δ) ^ ((ρ - (n : ℝ)) / 2) :=
          Real.rpow_le_rpow hδ.1 (by linarith [hδ.1]) (by linarith)
    have hmax : max ((2 * δ) ^ ((ρ - (n : ℝ)) / 2) * A) (δ ^ (ρ - (n : ℝ)) * A) =
        (2 * δ) ^ ((ρ - (n : ℝ)) / 2) * A :=
      max_eq_left (mul_le_mul_of_nonneg_right hpow_le_half hA)
    rw [hmin, hmax]
    ring
  | succ s ih =>
    rw [localBoundSeq_succ, zero_mul, add_zero]
    have hE : 0 ≤ localBoundSeq A 0 ρ n δ s := localBoundSeq_nonneg 0 ρ n hA hδ.1 s
    have hmin : min (localBoundSeq A 0 ρ n δ s) (δ * localBoundSeq A 0 ρ n δ s) =
        δ * localBoundSeq A 0 ρ n δ s := min_eq_right (by nlinarith [hδ.2])
    have hδ_le_sqrt : δ ≤ Real.sqrt (2 * δ) := by
      have hsq : δ ^ 2 ≤ 2 * δ := by nlinarith [hδ.1, hδ.2]
      calc
        δ = Real.sqrt (δ ^ 2) := (Real.sqrt_sq hδ.1).symm
        _ ≤ Real.sqrt (2 * δ) := Real.sqrt_le_sqrt hsq
    have hmax : max (Real.sqrt (2 * δ) * localBoundSeq A 0 ρ n δ s)
        (δ * localBoundSeq A 0 ρ n δ s) =
        Real.sqrt (2 * δ) * localBoundSeq A 0 ρ n δ s :=
      max_eq_left (mul_le_mul_of_nonneg_right hδ_le_sqrt hE)
    rw [hmin, hmax, ih]
    have hrpow :
        Real.sqrt (2 * δ) * (2 * δ) ^ ((ρ - (n : ℝ) + (s : ℝ)) / 2) =
          (2 * δ) ^ ((ρ - (n : ℝ) + ((s + 1 : ℕ) : ℝ)) / 2) := by
      rcases eq_or_lt_of_le hδ.1 with rfl | hδ_pos
      · have hpos2 : 0 < (ρ - (n : ℝ) + ((s + 1 : ℕ) : ℝ)) / 2 := by positivity
        rw [mul_zero, Real.sqrt_zero, zero_mul, Real.zero_rpow hpos2.ne']
      · rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]
        congr 1; push_cast; ring
    calc
      (1 + Real.sqrt (2 * δ)) *
          (Real.sqrt (2 * δ) *
            ((1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2)) * (1 + Real.sqrt (2 * δ)) ^ s *
              (2 * δ) ^ ((ρ - (n : ℝ) + (s : ℝ)) / 2) * A))
        = (1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2)) *
            ((1 + Real.sqrt (2 * δ)) ^ s * (1 + Real.sqrt (2 * δ))) *
            (Real.sqrt (2 * δ) * (2 * δ) ^ ((ρ - (n : ℝ) + (s : ℝ)) / 2)) * A := by ring
      _ = (1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2)) * (1 + Real.sqrt (2 * δ)) ^ (s + 1) *
            (2 * δ) ^ ((ρ - (n : ℝ) + ((s + 1 : ℕ) : ℝ)) / 2) * A := by
          rw [← pow_succ, hrpow]

end LocalBoundSequences

section LocalBoundDeltaStar

/-- Positive radius threshold `δ_* ≤ 1` depending only on `(A, r₀, ρ, n)` such that every
`δ ∈ Set.Icc (0 : ℝ) δ_*` satisfies conditions `(I)`–`(V)` for the closed-form evaluation of
`SteinJet.localBoundSeq` when `0 < r₀ < A` and `ρ ∈ Set.Ioc (n : ℝ) ((n : ℝ) + 1)`. Returns `0`
if no such radius exists. -/
noncomputable def localBoundDeltaStar (A r₀ ρ : ℝ) (n : ℕ) : ℝ :=
  @dite ℝ (∃ δ_star : ℝ, 0 < δ_star ∧ δ_star ≤ 1 ∧
    ∀ δ ∈ Set.Icc (0 : ℝ) δ_star,
      max (1 + Real.sqrt (2 * δ)) (1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2)) < 2 ∧
      r₀ * Real.exp δ ≤ A * (1 - δ ^ (ρ - (n : ℝ))) ∧
      (2 * δ) ^ ((ρ - (n : ℝ)) / 2) * A ≤ δ ^ (ρ - (n : ℝ)) * A + r₀ * Real.exp δ ∧
      2 * Real.sqrt (2 * δ) * (δ ^ (ρ - (n : ℝ)) * A + r₀ * Real.exp δ) ≤ r₀ * Real.exp δ ∧
      Real.sqrt (2 * δ) * ((2 : ℝ) ^ n * (δ ^ (ρ - (n : ℝ)) * A + r₀ * δ * Real.exp δ) +
        2 * r₀ * Real.exp δ * ((1 - (2 * δ) ^ n) / (1 - 2 * δ))) ≤ r₀ * Real.exp δ)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose h)
    (fun _ ↦ 0)

/-- Definitional unfolding of `SteinJet.localBoundDeltaStar`. -/
theorem localBoundDeltaStar_def (A r₀ ρ : ℝ) (n : ℕ) :
    localBoundDeltaStar A r₀ ρ n =
      @dite ℝ (∃ δ_star : ℝ, 0 < δ_star ∧ δ_star ≤ 1 ∧
        ∀ δ ∈ Set.Icc (0 : ℝ) δ_star,
          max (1 + Real.sqrt (2 * δ)) (1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2)) < 2 ∧
          r₀ * Real.exp δ ≤ A * (1 - δ ^ (ρ - (n : ℝ))) ∧
          (2 * δ) ^ ((ρ - (n : ℝ)) / 2) * A ≤ δ ^ (ρ - (n : ℝ)) * A + r₀ * Real.exp δ ∧
          2 * Real.sqrt (2 * δ) * (δ ^ (ρ - (n : ℝ)) * A + r₀ * Real.exp δ) ≤ r₀ * Real.exp δ ∧
          Real.sqrt (2 * δ) * ((2 : ℝ) ^ n * (δ ^ (ρ - (n : ℝ)) * A + r₀ * δ * Real.exp δ) +
            2 * r₀ * Real.exp δ * ((1 - (2 * δ) ^ n) / (1 - 2 * δ))) ≤ r₀ * Real.exp δ)
        (Classical.propDecidable _)
        (fun h ↦ Classical.choose h)
        (fun _ ↦ 0) := rfl

private lemma exists_localBoundDeltaStar_aux {A r₀ ρ : ℝ} {n : ℕ}
    (hr₀ : 0 < r₀) (hr₀A : r₀ < A) (hρ : (n : ℝ) < ρ) :
    ∃ δ_star : ℝ, 0 < δ_star ∧ δ_star ≤ 1 ∧
      ∀ δ ∈ Set.Icc (0 : ℝ) δ_star,
        max (1 + Real.sqrt (2 * δ)) (1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2)) < 2 ∧
        r₀ * Real.exp δ ≤ A * (1 - δ ^ (ρ - (n : ℝ))) ∧
        (2 * δ) ^ ((ρ - (n : ℝ)) / 2) * A ≤ δ ^ (ρ - (n : ℝ)) * A + r₀ * Real.exp δ ∧
        2 * Real.sqrt (2 * δ) * (δ ^ (ρ - (n : ℝ)) * A + r₀ * Real.exp δ) ≤ r₀ * Real.exp δ ∧
        Real.sqrt (2 * δ) * ((2 : ℝ) ^ n * (δ ^ (ρ - (n : ℝ)) * A + r₀ * δ * Real.exp δ) +
          2 * r₀ * Real.exp δ * ((1 - (2 * δ) ^ n) / (1 - 2 * δ))) ≤ r₀ * Real.exp δ := by
  have hρn : 0 < ρ - (n : ℝ) := sub_pos.mpr hρ
  have hhalf : 0 < (ρ - (n : ℝ)) / 2 := half_pos hρn
  have hc_sqrt : ContinuousAt (fun δ : ℝ ↦ Real.sqrt (2 * δ)) 0 :=
    (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousAt
  have hc_rpow : ContinuousAt (fun δ : ℝ ↦ δ ^ (ρ - (n : ℝ))) 0 :=
    (Real.continuous_rpow_const hρn.le).continuousAt
  have hc_rpow2 : ContinuousAt (fun δ : ℝ ↦ (2 * δ) ^ ((ρ - (n : ℝ)) / 2)) 0 :=
    ((Real.continuous_rpow_const hhalf.le).comp (continuous_const.mul continuous_id)).continuousAt
  have hc_exp : ContinuousAt Real.exp 0 := Real.continuous_exp.continuousAt
  let g₁ : ℝ → ℝ := fun δ ↦ max (1 + Real.sqrt (2 * δ)) (1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2))
  let g₂ : ℝ → ℝ := fun δ ↦ r₀ * Real.exp δ - A * (1 - δ ^ (ρ - (n : ℝ)))
  let g₃ : ℝ → ℝ := fun δ ↦
    (2 * δ) ^ ((ρ - (n : ℝ)) / 2) * A - (δ ^ (ρ - (n : ℝ)) * A + r₀ * Real.exp δ)
  let g₄ : ℝ → ℝ := fun δ ↦
    2 * Real.sqrt (2 * δ) * (δ ^ (ρ - (n : ℝ)) * A + r₀ * Real.exp δ) - r₀ * Real.exp δ
  let g₅ : ℝ → ℝ := fun δ ↦
    Real.sqrt (2 * δ) * ((2 : ℝ) ^ n * (δ ^ (ρ - (n : ℝ)) * A + r₀ * δ * Real.exp δ) +
      2 * r₀ * Real.exp δ * ((1 - (2 * δ) ^ n) / (1 - 2 * δ))) - r₀ * Real.exp δ
  have hg₁_cont : ContinuousAt g₁ 0 :=
    (continuousAt_const.add hc_sqrt).max (continuousAt_const.add hc_rpow2)
  have hg₂_cont : ContinuousAt g₂ 0 :=
    (continuousAt_const.mul hc_exp).sub (continuousAt_const.mul (continuousAt_const.sub hc_rpow))
  have hg₃_cont : ContinuousAt g₃ 0 :=
    (hc_rpow2.mul continuousAt_const).sub
      ((hc_rpow.mul continuousAt_const).add (continuousAt_const.mul hc_exp))
  have hg₄_cont : ContinuousAt g₄ 0 :=
    ((continuousAt_const.mul hc_sqrt).mul
      ((hc_rpow.mul continuousAt_const).add (continuousAt_const.mul hc_exp))).sub
        (continuousAt_const.mul hc_exp)
  have hg₅_cont : ContinuousAt g₅ 0 := by
    have hc_den : ContinuousAt (fun δ : ℝ ↦ 1 - 2 * δ) 0 :=
      continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
    have hc_num : ContinuousAt (fun δ : ℝ ↦ 1 - (2 * δ) ^ n) 0 :=
      continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).pow n)
    have hc_frac : ContinuousAt (fun δ : ℝ ↦ (1 - (2 * δ) ^ n) / (1 - 2 * δ)) 0 :=
      hc_num.div hc_den (by norm_num)
    exact (hc_sqrt.mul ((continuousAt_const.mul
      ((hc_rpow.mul continuousAt_const).add
        ((continuousAt_const.mul continuousAt_id).mul hc_exp))).add
      ((continuousAt_const.mul hc_exp).mul hc_frac))).sub (continuousAt_const.mul hc_exp)
  have hg₁_0 : g₁ 0 < 2 := by
    simp [g₁, Real.zero_rpow hhalf.ne']
  have hg₂_0 : g₂ 0 < 0 := by
    simp only [g₂, Real.exp_zero, mul_one, Real.zero_rpow hρn.ne', sub_zero]
    linarith
  have hg₃_0 : g₃ 0 < 0 := by
    simp only [g₃, mul_zero, Real.zero_rpow hhalf.ne', zero_mul, Real.zero_rpow hρn.ne',
      zero_add, Real.exp_zero, mul_one, zero_sub]
    linarith
  have hg₄_0 : g₄ 0 < 0 := by
    simp only [g₄, mul_zero, Real.sqrt_zero, zero_mul, Real.exp_zero, mul_one, zero_sub]
    linarith
  have hg₅_0 : g₅ 0 < 0 := by
    simp only [g₅, mul_zero, Real.sqrt_zero, zero_mul, Real.exp_zero, mul_one, zero_sub]
    linarith
  have hev : ∀ᶠ δ in nhds (0 : ℝ), g₁ δ < 2 ∧ g₂ δ < 0 ∧ g₃ δ < 0 ∧ g₄ δ < 0 ∧ g₅ δ < 0 :=
    (hg₁_cont.eventually (Iio_mem_nhds hg₁_0)).and
      ((hg₂_cont.eventually (Iio_mem_nhds hg₂_0)).and
        ((hg₃_cont.eventually (Iio_mem_nhds hg₃_0)).and
          ((hg₄_cont.eventually (Iio_mem_nhds hg₄_0)).and
            (hg₅_cont.eventually (Iio_mem_nhds hg₅_0)))))
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
  let δ_star : ℝ := min 1 (r / 2)
  refine ⟨δ_star, lt_min zero_lt_one (half_pos hr_pos), min_le_left _ _, fun δ hδ ↦ ?_⟩
  have hdist : dist δ 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ.1]
    exact lt_of_le_of_lt (hδ.2.trans (min_le_right _ _)) (half_lt_self hr_pos)
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr hdist
  exact ⟨h1, sub_nonpos.mp h2.le, sub_nonpos.mp h3.le, sub_nonpos.mp h4.le, sub_nonpos.mp h5.le⟩

/-- Positivity `0 < localBoundDeltaStar A r₀ ρ n` for `0 < r₀ < A` and `(n : ℝ) < ρ`. -/
theorem localBoundDeltaStar_pos {A r₀ ρ : ℝ} {n : ℕ}
    (hr₀ : 0 < r₀) (hr₀A : r₀ < A) (hρ : (n : ℝ) < ρ) :
    0 < localBoundDeltaStar A r₀ ρ n := by
  have hex := exists_localBoundDeltaStar_aux hr₀ hr₀A hρ
  rw [localBoundDeltaStar_def, dite_eq_left hex]
  exact (Classical.choose_spec hex).1

/-- Upper bound `localBoundDeltaStar A r₀ ρ n ≤ 1` for `0 < r₀ < A` and `(n : ℝ) < ρ`. -/
theorem localBoundDeltaStar_le_one {A r₀ ρ : ℝ} {n : ℕ}
    (hr₀ : 0 < r₀) (hr₀A : r₀ < A) (hρ : (n : ℝ) < ρ) :
    localBoundDeltaStar A r₀ ρ n ≤ 1 := by
  have hex := exists_localBoundDeltaStar_aux hr₀ hr₀A hρ
  rw [localBoundDeltaStar_def, dite_eq_left hex]
  exact (Classical.choose_spec hex).2.1

/-- Specification of `SteinJet.localBoundDeltaStar`: every `δ ∈ Set.Icc 0 (localBoundDeltaStar ...)`
satisfies conditions `(I)`–`(V)` for `0 < r₀ < A` and `(n : ℝ) < ρ`. -/
theorem localBoundDeltaStar_spec {A r₀ ρ δ : ℝ} {n : ℕ}
    (hr₀ : 0 < r₀) (hr₀A : r₀ < A) (hρ : (n : ℝ) < ρ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) (localBoundDeltaStar A r₀ ρ n)) :
    max (1 + Real.sqrt (2 * δ)) (1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2)) < 2 ∧
    r₀ * Real.exp δ ≤ A * (1 - δ ^ (ρ - (n : ℝ))) ∧
    (2 * δ) ^ ((ρ - (n : ℝ)) / 2) * A ≤ δ ^ (ρ - (n : ℝ)) * A + r₀ * Real.exp δ ∧
    2 * Real.sqrt (2 * δ) * (δ ^ (ρ - (n : ℝ)) * A + r₀ * Real.exp δ) ≤ r₀ * Real.exp δ ∧
    Real.sqrt (2 * δ) * ((2 : ℝ) ^ n * (δ ^ (ρ - (n : ℝ)) * A + r₀ * δ * Real.exp δ) +
      2 * r₀ * Real.exp δ * ((1 - (2 * δ) ^ n) / (1 - 2 * δ))) ≤ r₀ * Real.exp δ := by
  have hex := exists_localBoundDeltaStar_aux hr₀ hr₀A hρ
  rw [localBoundDeltaStar_def, dite_eq_left hex] at hδ
  exact (Classical.choose_spec hex).2.2 δ hδ

private lemma one_le_one_sub_mul_one_add_rpow {δ α : ℝ}
    (hδ : 0 ≤ δ) (h2δ : 2 * δ < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    1 ≤ (1 - δ) * (1 + (2 * δ) ^ α) := by
  have hpow_le : (2 * δ) ^ α ≤ 1 := Real.rpow_le_one (by linarith) h2δ.le hα0.le
  have h2δ_le_pow : 2 * δ ≤ (2 * δ) ^ α := by
    rcases eq_or_lt_of_le hδ with rfl | hδ_pos
    · simp [Real.zero_rpow hα0.ne']
    · calc
        2 * δ = (2 * δ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (2 * δ) ^ α := Real.rpow_le_rpow_of_exponent_ge' (by linarith) h2δ.le hα0.le hα1
  nlinarith

private lemma one_le_one_sub_mul_one_add_sqrt {δ : ℝ} (hδ : 0 ≤ δ) (h2δ : 2 * δ < 1) :
    1 ≤ (1 - δ) * (1 + Real.sqrt (2 * δ)) := by
  have h := one_le_one_sub_mul_one_add_rpow hδ h2δ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
  rwa [← Real.sqrt_eq_rpow] at h

private lemma localBoundSeq_min_le_self {A r₀ ρ δ : ℝ} {n t : ℕ}
    (hr₀ : 0 < r₀) (hA : 0 < A) (hδ0 : 0 ≤ δ) (h2δ_lt : 2 * δ < 1)
    (hhalf_pos : 0 < (ρ - (n : ℝ)) / 2) (hhalf_le : (ρ - (n : ℝ)) / 2 ≤ 1)
    (hE_eq : localBoundSeq A r₀ ρ n δ t =
      (1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2)) * (1 + Real.sqrt (2 * δ)) ^ t *
          (δ ^ (ρ - (n : ℝ) + (t : ℝ)) * A + r₀ * δ ^ t * Real.exp δ) +
        localBoundGeom r₀ δ t) :
    δ * localBoundSeq A r₀ ρ n δ t + r₀ * Real.exp δ ≤ localBoundSeq A r₀ ρ n δ t := by
  set E : ℝ := localBoundSeq A r₀ ρ n δ t
  suffices h1 : r₀ * Real.exp δ ≤ (1 - δ) * E by linarith
  rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht_pos
  · have hE_ge : (1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2)) * (r₀ * Real.exp δ) ≤ E := by
      rw [hE_eq, localBoundGeom_zero, add_zero, pow_zero, pow_zero, mul_one, mul_one,
        Nat.cast_zero, add_zero]
      have h1 : 0 ≤ 1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2) := by
        linarith [Real.rpow_nonneg (show 0 ≤ 2 * δ by linarith) ((ρ - (n : ℝ)) / 2)]
      have h2 : 0 ≤ δ ^ (ρ - (n : ℝ)) * A := mul_nonneg (Real.rpow_nonneg hδ0 _) hA.le
      nlinarith
    have hfac := one_le_one_sub_mul_one_add_rpow hδ0 h2δ_lt hhalf_pos hhalf_le
    calc
      r₀ * Real.exp δ = 1 * (r₀ * Real.exp δ) := (one_mul _).symm
      _ ≤ ((1 - δ) * (1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2))) * (r₀ * Real.exp δ) :=
          mul_le_mul_of_nonneg_right hfac (mul_nonneg hr₀.le (Real.exp_pos δ).le)
      _ = (1 - δ) * ((1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2)) * (r₀ * Real.exp δ)) := by ring
      _ ≤ (1 - δ) * E := mul_le_mul_of_nonneg_left hE_ge (by linarith)
  · have hE_ge : (1 + Real.sqrt (2 * δ)) * (r₀ * Real.exp δ) ≤ E := by
      rw [hE_eq]
      have hpow_nn : 0 ≤ (2 * δ) ^ ((ρ - (n : ℝ)) / 2) :=
        Real.rpow_nonneg (by linarith) _
      have hfirst_nonneg :
          0 ≤ (1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2)) * (1 + Real.sqrt (2 * δ)) ^ t *
            (δ ^ (ρ - (n : ℝ) + (t : ℝ)) * A + r₀ * δ ^ t * Real.exp δ) :=
        mul_nonneg
          (mul_nonneg (by linarith) (pow_nonneg (by linarith [Real.sqrt_nonneg (2 * δ)]) t))
          (add_nonneg (mul_nonneg (Real.rpow_nonneg hδ0 _) hA.le)
            (mul_nonneg (mul_nonneg hr₀.le (pow_nonneg hδ0 t)) (Real.exp_pos δ).le))
      have hgeom := le_localBoundGeom_of_pos hr₀.le hδ0 ht_pos
      linarith
    have hfac := one_le_one_sub_mul_one_add_sqrt hδ0 h2δ_lt
    calc
      r₀ * Real.exp δ = 1 * (r₀ * Real.exp δ) := (one_mul _).symm
      _ ≤ ((1 - δ) * (1 + Real.sqrt (2 * δ))) * (r₀ * Real.exp δ) :=
          mul_le_mul_of_nonneg_right hfac (mul_nonneg hr₀.le (Real.exp_pos δ).le)
      _ = (1 - δ) * ((1 + Real.sqrt (2 * δ)) * (r₀ * Real.exp δ)) := by ring
      _ ≤ (1 - δ) * E := mul_le_mul_of_nonneg_left hE_ge (by linarith)

private lemma localBoundSeq_sqrt_le_add {A r₀ ρ δ : ℝ} {n t : ℕ}
    (hr₀ : 0 < r₀) (hA : 0 < A) (hδ0 : 0 ≤ δ) (h2δ_lt : 2 * δ < 1)
    (hρn : 0 < ρ - (n : ℝ)) (ht_lt : t + 1 < n)
    (hsqrt_lt : Real.sqrt (2 * δ) < 1) (hpow_lt : (2 * δ) ^ ((ρ - (n : ℝ)) / 2) < 1)
    (hIV : 2 * Real.sqrt (2 * δ) * (δ ^ (ρ - (n : ℝ)) * A + r₀ * Real.exp δ) ≤ r₀ * Real.exp δ)
    (hV : Real.sqrt (2 * δ) * ((2 : ℝ) ^ n * (δ ^ (ρ - (n : ℝ)) * A + r₀ * δ * Real.exp δ) +
        2 * r₀ * Real.exp δ * ((1 - (2 * δ) ^ n) / (1 - 2 * δ))) ≤ r₀ * Real.exp δ)
    (hE_eq : localBoundSeq A r₀ ρ n δ t =
      (1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2)) * (1 + Real.sqrt (2 * δ)) ^ t *
          (δ ^ (ρ - (n : ℝ) + (t : ℝ)) * A + r₀ * δ ^ t * Real.exp δ) +
        localBoundGeom r₀ δ t) :
    Real.sqrt (2 * δ) * localBoundSeq A r₀ ρ n δ t ≤
      δ * localBoundSeq A r₀ ρ n δ t + r₀ * Real.exp δ := by
  set E : ℝ := localBoundSeq A r₀ ρ n δ t
  have hE_nonneg : 0 ≤ E := localBoundSeq_nonneg r₀ ρ n hA.le hδ0 t
  have hδ_lt_one : δ < 1 := by linarith
  suffices h1 : Real.sqrt (2 * δ) * E ≤ r₀ * Real.exp δ by nlinarith
  rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht_pos
  · rw [hE_eq, localBoundGeom_zero, add_zero, pow_zero, pow_zero, mul_one, mul_one,
      Nat.cast_zero, add_zero]
    have hterm_nonneg : 0 ≤ δ ^ (ρ - (n : ℝ)) * A + r₀ * Real.exp δ :=
      add_nonneg (mul_nonneg (Real.rpow_nonneg hδ0 _) hA.le)
        (mul_nonneg hr₀.le (Real.exp_pos δ).le)
    calc
      Real.sqrt (2 * δ) *
          ((1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2)) * (δ ^ (ρ - (n : ℝ)) * A + r₀ * Real.exp δ))
        ≤ Real.sqrt (2 * δ) * (2 * (δ ^ (ρ - (n : ℝ)) * A + r₀ * Real.exp δ)) := by
          gcongr; linarith
      _ = 2 * Real.sqrt (2 * δ) * (δ ^ (ρ - (n : ℝ)) * A + r₀ * Real.exp δ) := by ring
      _ ≤ r₀ * Real.exp δ := hIV
  · rw [hE_eq]
    have hfac1 : (1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2)) * (1 + Real.sqrt (2 * δ)) ^ t ≤
        (2 : ℝ) ^ n := by
      have hle_pow : (1 + Real.sqrt (2 * δ)) ^ t ≤ (2 : ℝ) ^ t :=
        pow_le_pow_left₀ (by linarith [Real.sqrt_nonneg (2 * δ)]) (by linarith) t
      have hpow_mono : (2 : ℝ) ^ (t + 1) ≤ (2 : ℝ) ^ n :=
        pow_le_pow_right₀ (by norm_num) ht_lt.le
      calc
        (1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2)) * (1 + Real.sqrt (2 * δ)) ^ t
          ≤ 2 * (2 : ℝ) ^ t := by
            have hnonneg : 0 ≤ (1 + Real.sqrt (2 * δ)) ^ t :=
              pow_nonneg (by linarith [Real.sqrt_nonneg (2 * δ)]) t
            nlinarith
        _ = (2 : ℝ) ^ (t + 1) := by rw [pow_succ]; ring
        _ ≤ (2 : ℝ) ^ n := hpow_mono
    have hrpow_le : δ ^ (ρ - (n : ℝ) + (t : ℝ)) ≤ δ ^ (ρ - (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge' hδ0 hδ_lt_one.le hρn.le
        (by linarith [Nat.cast_nonneg (α := ℝ) t])
    have hpow_t_le : δ ^ t ≤ δ := by
      simpa only [pow_one] using pow_le_pow_of_le_one hδ0 hδ_lt_one.le ht_pos
    have hfirst :
        (1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2)) * (1 + Real.sqrt (2 * δ)) ^ t *
            (δ ^ (ρ - (n : ℝ) + (t : ℝ)) * A + r₀ * δ ^ t * Real.exp δ) ≤
          (2 : ℝ) ^ n * (δ ^ (ρ - (n : ℝ)) * A + r₀ * δ * Real.exp δ) := by
      have hinner :
          δ ^ (ρ - (n : ℝ) + (t : ℝ)) * A + r₀ * δ ^ t * Real.exp δ ≤
            δ ^ (ρ - (n : ℝ)) * A + r₀ * δ * Real.exp δ := by
        have := Real.exp_pos δ
        gcongr
      have hinner_nonneg :
          0 ≤ δ ^ (ρ - (n : ℝ) + (t : ℝ)) * A + r₀ * δ ^ t * Real.exp δ :=
        add_nonneg (mul_nonneg (Real.rpow_nonneg hδ0 _) hA.le)
          (mul_nonneg (mul_nonneg hr₀.le (pow_nonneg hδ0 t)) (Real.exp_pos δ).le)
      exact mul_le_mul hfac1 hinner hinner_nonneg (by positivity)
    have hsecond :
        localBoundGeom r₀ δ t ≤
          2 * r₀ * Real.exp δ * ((1 - (2 * δ) ^ n) / (1 - 2 * δ)) := by
      have hgeom := localBoundGeom_le_geom hr₀.le hδ0 h2δ_lt t
      have hpow_mono : (2 * δ) ^ n ≤ (2 * δ) ^ t :=
        pow_le_pow_of_le_one (by linarith) h2δ_lt.le (by omega)
      have hfrac_le : (1 - (2 * δ) ^ t) / (1 - 2 * δ) ≤ (1 - (2 * δ) ^ n) / (1 - 2 * δ) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      have hfrac_nonneg : 0 ≤ (1 - (2 * δ) ^ t) / (1 - 2 * δ) := by
        have hle1 : (2 * δ) ^ t ≤ 1 := pow_le_one₀ (by linarith) h2δ_lt.le
        exact div_nonneg (by linarith) (by linarith)
      refine hgeom.trans ?_
      have hexp_pos : 0 ≤ r₀ * Real.exp δ := mul_nonneg hr₀.le (Real.exp_pos δ).le
      calc
        (1 + Real.sqrt (2 * δ)) * r₀ * Real.exp δ * ((1 - (2 * δ) ^ t) / (1 - 2 * δ))
          ≤ (2 * r₀ * Real.exp δ) * ((1 - (2 * δ) ^ t) / (1 - 2 * δ)) := by
            refine mul_le_mul_of_nonneg_right ?_ hfrac_nonneg
            nlinarith
        _ ≤ 2 * r₀ * Real.exp δ * ((1 - (2 * δ) ^ n) / (1 - 2 * δ)) :=
            mul_le_mul_of_nonneg_left hfrac_le (by linarith)
    exact (mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (Real.sqrt_nonneg _)).trans hV

/-- Exact closed-form evaluation of `SteinJet.localBoundSeq` for all `t < n` and all
`δ ∈ Set.Icc (0 : ℝ) (localBoundDeltaStar A r₀ ρ n)` when `0 < r₀ < A` and
`ρ ∈ Set.Ioc (n : ℝ) ((n : ℝ) + 1)`. -/
theorem localBoundSeq_eq_calE {A r₀ ρ δ : ℝ} {n : ℕ}
    (hr₀ : 0 < r₀) (hr₀A : r₀ < A) (hρ : ρ ∈ Set.Ioc (n : ℝ) ((n : ℝ) + 1))
    (hδ : δ ∈ Set.Icc (0 : ℝ) (localBoundDeltaStar A r₀ ρ n)) {t : ℕ} (ht : t < n) :
    localBoundSeq A r₀ ρ n δ t =
      (1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2)) * (1 + Real.sqrt (2 * δ)) ^ t *
          (δ ^ (ρ - (n : ℝ) + (t : ℝ)) * A + r₀ * δ ^ t * Real.exp δ) +
        localBoundGeom r₀ δ t := by
  have hA : 0 < A := hr₀.trans hr₀A
  have hρn : 0 < ρ - (n : ℝ) := sub_pos.mpr hρ.1
  have hhalf_pos : 0 < (ρ - (n : ℝ)) / 2 := half_pos hρn
  have hhalf_le : (ρ - (n : ℝ)) / 2 ≤ 1 := by linarith [hρ.2]
  obtain ⟨hI, hII, hIII, hIV, hV⟩ := localBoundDeltaStar_spec hr₀ hr₀A hρ.1 hδ
  have hsqrt_lt : Real.sqrt (2 * δ) < 1 := by
    have := (le_max_left _ _).trans_lt hI; linarith
  have hpow_lt : (2 * δ) ^ ((ρ - (n : ℝ)) / 2) < 1 := by
    have := (le_max_right _ _).trans_lt hI; linarith
  have h2δ_lt : 2 * δ < 1 := by
    have hsq : (Real.sqrt (2 * δ)) ^ 2 < 1 ^ 2 := by nlinarith [Real.sqrt_nonneg (2 * δ)]
    rwa [Real.sq_sqrt (by linarith [hδ.1]), one_pow] at hsq
  induction t with
  | zero =>
    rw [localBoundSeq_zero, localBoundGeom_zero, add_zero, pow_zero, pow_zero, mul_one, mul_one,
      Nat.cast_zero, add_zero]
    have hmin : min A (δ ^ (ρ - (n : ℝ)) * A + r₀ * Real.exp δ) =
        δ ^ (ρ - (n : ℝ)) * A + r₀ * Real.exp δ := min_eq_right (by linarith)
    have hmax : max ((2 * δ) ^ ((ρ - (n : ℝ)) / 2) * A)
        (δ ^ (ρ - (n : ℝ)) * A + r₀ * Real.exp δ) =
        δ ^ (ρ - (n : ℝ)) * A + r₀ * Real.exp δ := max_eq_right hIII
    rw [hmin, hmax]
  | succ t ih =>
    have hE_eq := ih (Nat.lt_of_succ_lt ht)
    have hmin_le := localBoundSeq_min_le_self hr₀ hA hδ.1 h2δ_lt hhalf_pos hhalf_le hE_eq
    have hmax_le :=
      localBoundSeq_sqrt_le_add hr₀ hA hδ.1 h2δ_lt hρn ht hsqrt_lt hpow_lt hIV hV hE_eq
    rw [localBoundSeq_succ, min_eq_right hmin_le, max_eq_right hmax_le, hE_eq, localBoundGeom_succ]
    have hδ_rpow : δ * δ ^ (ρ - (n : ℝ) + (t : ℝ)) = δ ^ (ρ - (n : ℝ) + ((t + 1 : ℕ) : ℝ)) := by
      rcases eq_or_lt_of_le hδ.1 with rfl | hδ_pos
      · have hpos2 : 0 < ρ - (n : ℝ) + ((t + 1 : ℕ) : ℝ) := by positivity
        rw [zero_mul, Real.zero_rpow hpos2.ne']
      · calc
          δ * δ ^ (ρ - (n : ℝ) + (t : ℝ))
            = δ ^ (1 : ℝ) * δ ^ (ρ - (n : ℝ) + (t : ℝ)) := by rw [Real.rpow_one]
          _ = δ ^ (1 + (ρ - (n : ℝ) + (t : ℝ))) := (Real.rpow_add hδ_pos _ _).symm
          _ = δ ^ (ρ - (n : ℝ) + ((t + 1 : ℕ) : ℝ)) := by congr 1; push_cast; ring
    calc
      (1 + Real.sqrt (2 * δ)) *
          (δ * ((1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2)) * (1 + Real.sqrt (2 * δ)) ^ t *
                (δ ^ (ρ - (n : ℝ) + (t : ℝ)) * A + r₀ * δ ^ t * Real.exp δ) +
              localBoundGeom r₀ δ t) + r₀ * Real.exp δ)
        = (1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2)) *
            ((1 + Real.sqrt (2 * δ)) ^ t * (1 + Real.sqrt (2 * δ))) *
            ((δ * δ ^ (ρ - (n : ℝ) + (t : ℝ))) * A + r₀ * (δ ^ t * δ) * Real.exp δ) +
          (1 + Real.sqrt (2 * δ)) * (r₀ * Real.exp δ + δ * localBoundGeom r₀ δ t) := by ring
      _ = (1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2)) * (1 + Real.sqrt (2 * δ)) ^ (t + 1) *
            (δ ^ (ρ - (n : ℝ) + ((t + 1 : ℕ) : ℝ)) * A + r₀ * δ ^ (t + 1) * Real.exp δ) +
          (1 + Real.sqrt (2 * δ)) * (r₀ * Real.exp δ + δ * localBoundGeom r₀ δ t) := by
          rw [← pow_succ, ← pow_succ, hδ_rpow]

/-- Identification `localBoundSeq A r₀ ρ n δ (n - (q + 1)) = localBoundCalE A r₀ ρ n q δ` for
`q < n` and `δ ∈ Set.Icc (0 : ℝ) (localBoundDeltaStar A r₀ ρ n)`. -/
theorem localBoundSeq_sub_eq_localBoundCalE {A r₀ ρ δ : ℝ} {n q : ℕ}
    (hqn : q < n) (hr₀ : 0 < r₀) (hr₀A : r₀ < A) (hρ : ρ ∈ Set.Ioc (n : ℝ) ((n : ℝ) + 1))
    (hδ : δ ∈ Set.Icc (0 : ℝ) (localBoundDeltaStar A r₀ ρ n)) :
    localBoundSeq A r₀ ρ n δ (n - (q + 1)) = localBoundCalE A r₀ ρ n q δ := by
  have ht : n - (q + 1) < n := by omega
  rw [localBoundSeq_eq_calE hr₀ hr₀A hρ hδ ht, localBoundCalE_def]
  have hexp : ρ - (n : ℝ) + ((n - (q + 1) : ℕ) : ℝ) = ρ - ((q : ℝ) + 1) := by
    rw [Nat.cast_sub hqn]
    push_cast
    ring
  rw [hexp]

end LocalBoundDeltaStar

section NestingHelper

private lemma nestingConstC1_inter_closedBall_le {V : Type*} [PseudoMetricSpace V] {Γ : Set V}
    {m q : ℕ} (hqm : q + 1 = m) {ξ δ : ℝ} (hξ : 0 < ξ) (hδ : 0 ≤ δ) (z : V) :
    nestingConstC1 ((m : ℝ) + ξ) (m : ℝ) m q (Γ ∩ Metric.closedBall z δ) ≤
      1 + (2 * δ) ^ ξ := by
  have hΩ_bdd : Bornology.IsBounded (Γ ∩ Metric.closedBall z δ) :=
    Metric.isBounded_closedBall.subset Set.inter_subset_right
  have hdiam : Metric.diam (Γ ∩ Metric.closedBall z δ) ≤ 2 * δ :=
    (Metric.diam_mono Set.inter_subset_right Metric.isBounded_closedBall).trans
      (Metric.diam_closedBall hδ)
  rw [nestingConstC1_of_isBounded hΩ_bdd, hqm, Finset.Icc_self, Finset.sum_singleton,
    add_sub_cancel_left, sub_self, Real.rpow_zero]
  have hdiff : m - q = 1 := by omega
  rw [hdiff, Nat.factorial_one, Nat.cast_one, div_one]
  have hpow : Metric.diam (Γ ∩ Metric.closedBall z δ) ^ ξ ≤ (2 * δ) ^ ξ :=
    Real.rpow_le_rpow Metric.diam_nonneg hdiam hξ.le
  have hpow_nonneg : 0 ≤ (2 * δ) ^ ξ := Real.rpow_nonneg (by linarith) _
  exact max_le (by linarith) ((min_le_right _ _).trans (by linarith))

end NestingHelper

section LocalLipschitzBounds

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {Γ : Set V} {n : ℕ}

private lemma restrict_inter_closedBall_self {m : ℕ} (z : V) (δ : ℝ)
    (G : SteinJet ν (Γ ∩ Metric.closedBall z δ) W m) :
    (G.restrict (Set.inter_subset_left (s := Γ ∩ Metric.closedBall z δ)
      (t := Metric.closedBall z δ))).restrict
        (show Γ ∩ Metric.closedBall z δ ⊆
            (Γ ∩ Metric.closedBall z δ) ∩ Metric.closedBall z δ from fun _ hx ↦ ⟨hx, hx.2⟩) =
      G := by
  refine ext_deriv fun l _ x ↦ ?_
  rw [deriv_restrict, deriv_restrict]

private theorem isSteinLip_and_norm_trunc_restrict_closedBall_le_localBoundSeq_aux
    {hν : TensorPower.IsAdmissibleNorm ν} {ρ A r₀ δ : ℝ} (hρ : (n : ℝ) < ρ)
    {F : SteinJet ν Γ W n} (hF : F.IsSteinLip hν ρ) (hFA : F.steinLipNorm hν ρ ≤ A)
    (z : Γ) (hr₀ : ∀ j ≤ n, ‖F.deriv j z‖ ≤ r₀) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    ∀ s : ℕ, ∀ m : ℕ, (hsm : m + s + 1 = n) →
      ((F.restrict (Set.inter_subset_left (s := Γ) (t := Metric.closedBall (z : V) δ))).trunc
        (show m ≤ n by omega)).IsSteinLip hν ((n : ℝ) - (s : ℝ)) ∧
      ((F.restrict (Set.inter_subset_left (s := Γ) (t := Metric.closedBall (z : V) δ))).trunc
        (show m ≤ n by omega)).steinLipNorm hν ((n : ℝ) - (s : ℝ)) ≤
          localBoundSeq A r₀ ρ n δ s := by
  let Ω : Set V := Γ ∩ Metric.closedBall (z : V) δ
  let F_Ω : SteinJet ν Ω W n := F.restrict Set.inter_subset_left
  let z_Ω : Ω := ⟨(z : V), z.2, Metric.mem_closedBall_self hδ.1⟩
  intro s
  induction s with
  | zero =>
    intro m hsm
    have hm_succ : m + 1 = n := by omega
    have hm_lt : m < n := by omega
    have hξ_pos : 0 < (ρ - (n : ℝ)) / 2 := half_pos (sub_pos.mpr hρ)
    let θ₀ : ℝ := (n : ℝ) + (ρ - (n : ℝ)) / 2
    have hθ₀ : θ₀ ∈ Set.Ioo (n : ℝ) ρ := ⟨by dsimp [θ₀]; linarith, by dsimp [θ₀]; linarith⟩
    have hF_Ω_lip : F_Ω.IsSteinLip hν θ₀ := isSteinLip_restrict_closedBall hθ₀ hF (z : V) δ
    have hF_Ω_norm : F_Ω.steinLipNorm hν θ₀ ≤
        max ((2 * δ) ^ (ρ - θ₀) * A) (min A (A * δ ^ (ρ - (n : ℝ)) + r₀ * Real.exp δ)) :=
      steinLipNorm_restrict_closedBall_le hθ₀ hF hFA z hr₀ hδ
    have hm_cast : (m : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hm_succ
    have hn_Ioc : (n : ℝ) ∈ Set.Ioc (m : ℝ) ((m : ℝ) + 1) := by
      rw [hm_cast]; exact ⟨by linarith, le_rfl⟩
    have hn_lt_θ₀ : (n : ℝ) < θ₀ := hθ₀.1
    have hlip := isSteinLip_trunc_of_Ioc hm_lt hn_lt_θ₀ hn_Ioc hF_Ω_lip
    have hnorm := steinLipNorm_trunc_le_nestingConstC1 hm_lt hn_lt_θ₀ hn_Ioc hF_Ω_lip
    have hC1 : nestingConstC1 θ₀ (n : ℝ) n m Ω ≤ 1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2) :=
      nestingConstC1_inter_closedBall_le hm_succ hξ_pos hδ.1 (z : V)
    have hC1_nonneg : 0 ≤ 1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2) := by
      linarith [Real.rpow_nonneg (show 0 ≤ 2 * δ by linarith [hδ.1]) ((ρ - (n : ℝ)) / 2)]
    rw [Nat.cast_zero, sub_zero]
    refine ⟨hlip, ?_⟩
    rw [localBoundSeq_zero]
    have hsub_eq : ρ - θ₀ = (ρ - (n : ℝ)) / 2 := by dsimp [θ₀]; ring
    rw [hsub_eq, mul_comm A (δ ^ (ρ - (n : ℝ)))] at hF_Ω_norm
    exact hnorm.trans (mul_le_mul hC1 hF_Ω_norm (F_Ω.steinLipNorm_nonneg hν θ₀) hC1_nonneg)
  | succ s ih =>
    intro m hsm
    obtain ⟨hG_lip, hG_norm⟩ := ih (m + 1) (by omega)
    let G : SteinJet ν Ω W (m + 1) := F_Ω.trunc (show m + 1 ≤ n by omega)
    have hm1_cast : (n : ℝ) - (s : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by
      have : (m + 1) + s + 1 = n := by omega
      have hcast : (((m + 1) + s + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast this
      push_cast at hcast ⊢
      linarith
    rw [hm1_cast] at hG_lip hG_norm
    have hθ_Ioo : ((m + 1 : ℕ) : ℝ) + 1 / 2 ∈
        Set.Ioo ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) + 1) := by
      constructor <;> linarith
    have hr₀_G : ∀ j ≤ m + 1, ‖G.deriv j z_Ω‖ ≤ r₀ := fun j hj ↦ by
      rw [deriv_trunc _ _ hj, deriv_restrict]
      exact hr₀ j (hj.trans (by omega))
    let hΩ_sub : Ω ⊆ Ω ∩ Metric.closedBall (z_Ω : V) δ := fun _ hx ↦ ⟨hx, hx.2⟩
    have hG_half_sub_lip :=
      isSteinLip_restrict_closedBall hθ_Ioo hG_lip (z_Ω : V) δ
    have hG_half_sub_norm :=
      steinLipNorm_restrict_closedBall_le hθ_Ioo hG_lip hG_norm z_Ω hr₀_G hδ
    have hG_eq : (G.restrict (Set.inter_subset_left (s := Ω)
        (t := Metric.closedBall (z_Ω : V) δ))).restrict hΩ_sub = G :=
      restrict_inter_closedBall_self (z : V) δ G
    have hG_half_lip : G.IsSteinLip hν (((m + 1 : ℕ) : ℝ) + 1 / 2) := by
      rw [← hG_eq]; exact hG_half_sub_lip.restrict hΩ_sub
    have hG_half_norm : G.steinLipNorm hν (((m + 1 : ℕ) : ℝ) + 1 / 2) ≤
        max (Real.sqrt (2 * δ) * localBoundSeq A r₀ ρ n δ s)
          (min (localBoundSeq A r₀ ρ n δ s)
            (δ * localBoundSeq A r₀ ρ n δ s + r₀ * Real.exp δ)) := by
      have hres := steinLipNorm_restrict_le hG_half_sub_lip hΩ_sub
      rw [hG_eq] at hres
      refine hres.trans (hG_half_sub_norm.trans_eq ?_)
      have hexp1 : (((m + 1 : ℕ) : ℝ) + 1) - (((m + 1 : ℕ) : ℝ) + 1 / 2) = 1 / 2 := by ring
      have hexp2 : (((m + 1 : ℕ) : ℝ) + 1) - ((m + 1 : ℕ) : ℝ) = 1 := by ring
      rw [hexp1, hexp2, ← Real.sqrt_eq_rpow, Real.rpow_one,
        mul_comm (localBoundSeq A r₀ ρ n δ s) δ]
    have hm_lt : m < m + 1 := Nat.lt_succ_self m
    have hm_ord_lt : ((m + 1 : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 / 2 := by linarith
    have hm_Ioc : ((m + 1 : ℕ) : ℝ) ∈ Set.Ioc (m : ℝ) ((m : ℝ) + 1) := by
      rw [Nat.cast_add, Nat.cast_one]; exact ⟨by linarith, le_rfl⟩
    have hlip_step := isSteinLip_trunc_of_Ioc hm_lt hm_ord_lt hm_Ioc hG_half_lip
    have hnorm_step := steinLipNorm_trunc_le_nestingConstC1 hm_lt hm_ord_lt hm_Ioc hG_half_lip
    have hC1 : nestingConstC1 (((m + 1 : ℕ) : ℝ) + 1 / 2) ((m + 1 : ℕ) : ℝ) (m + 1) m Ω ≤
        1 + Real.sqrt (2 * δ) := by
      have h := nestingConstC1_inter_closedBall_le (Γ := Γ) (m := m + 1) (q := m) rfl
        (by norm_num : (0 : ℝ) < 1 / 2) hδ.1 (z : V)
      rwa [← Real.sqrt_eq_rpow] at h
    have hns_eq : (n : ℝ) - ((s + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by
      have hcast : ((m + (s + 1) + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hsm
      push_cast at hcast ⊢
      linarith
    rw [hns_eq]
    have htrunc_eq : G.trunc hm_lt.le = F_Ω.trunc (show m ≤ n by omega) := by
      dsimp only [G]; rw [trunc_trunc]
    rw [htrunc_eq] at hlip_step hnorm_step
    refine ⟨hlip_step, ?_⟩
    rw [localBoundSeq_succ]
    have hfac_nonneg : 0 ≤ 1 + Real.sqrt (2 * δ) := by linarith [Real.sqrt_nonneg (2 * δ)]
    exact hnorm_step.trans
      (mul_le_mul hC1 hG_half_norm (G.steinLipNorm_nonneg hν _) hfac_nonneg)

/-- Local lower-order Lipschitz membership on `Γ ∩ Metric.closedBall z δ` for any `q < n`,
`(n : ℝ) < ρ`, `θ ∈ Set.Ioc (q : ℝ) ((q : ℝ) + 1)`, and `F ∈ Lip(ρ, Γ, W)`. -/
theorem isSteinLip_trunc_restrict_closedBall_of_le {hν : TensorPower.IsAdmissibleNorm ν}
    {q : ℕ} (hqn : q < n) {ρ θ : ℝ} (hρ : (n : ℝ) < ρ)
    (hθ : θ ∈ Set.Ioc (q : ℝ) ((q : ℝ) + 1))
    {F : SteinJet ν Γ W n} (hF : F.IsSteinLip hν ρ) (z : V) (δ : ℝ) :
    ((F.restrict (Set.inter_subset_left (s := Γ) (t := Metric.closedBall z δ))).trunc
      hqn.le).IsSteinLip hν θ := by
  have hθρ : θ < ρ := by
    have hqn_real : (q : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hqn
    linarith [hθ.2]
  exact isSteinLip_trunc hqn.le hθρ hθ (hF.restrict Set.inter_subset_left)

/-- Local Lipschitz membership at intermediate integer exponents: for `(n : ℝ) < ρ`,
`F ∈ Lip(ρ, Γ, W)`, `z : V`, `δ : ℝ`, and `s < n`, the truncated restriction
`((F.restrict Set.inter_subset_left).trunc _)` lies in `Lip(n - s, Γ ∩ closedBall z δ, W)`. -/
theorem isSteinLip_trunc_restrict_closedBall_step {hν : TensorPower.IsAdmissibleNorm ν}
    {ρ : ℝ} (hρ : (n : ℝ) < ρ) {F : SteinJet ν Γ W n} (hF : F.IsSteinLip hν ρ)
    (z : V) (δ : ℝ) {s : ℕ} (hs : s < n) :
    ((F.restrict (Set.inter_subset_left (s := Γ) (t := Metric.closedBall z δ))).trunc
      (show n - (s + 1) ≤ n by omega)).IsSteinLip hν ((n : ℝ) - (s : ℝ)) := by
  have hlt : n - (s + 1) < n := by omega
  have hord : (n : ℝ) - (s : ℝ) = ((n - (s + 1) : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hs]; push_cast; ring
  have hIoc : (n : ℝ) - (s : ℝ) ∈
      Set.Ioc ((n - (s + 1) : ℕ) : ℝ) (((n - (s + 1) : ℕ) : ℝ) + 1) := by
    rw [hord]; exact ⟨by linarith, le_rfl⟩
  exact isSteinLip_trunc_restrict_closedBall_of_le hlt hρ hIoc hF z δ

/-- Inductive local Lipschitz norm bound at intermediate integer exponents: for `(n : ℝ) < ρ`,
`F ∈ Lip(ρ, Γ, W)` with norm at most `A` and derivatives at `z : Γ` bounded by `r₀`,
`δ ∈ Set.Icc (0 : ℝ) 1`, and `s < n`,
`‖F_{[n - (s + 1)]}‖_{Lip(n - s, Γ ∩ closedBall z δ, W)} ≤ localBoundSeq A r₀ ρ n δ s`. -/
theorem steinLipNorm_trunc_restrict_closedBall_le_localBoundSeq
    {hν : TensorPower.IsAdmissibleNorm ν} {ρ A r₀ δ : ℝ} (hρ : (n : ℝ) < ρ)
    {F : SteinJet ν Γ W n} (hF : F.IsSteinLip hν ρ) (hFA : F.steinLipNorm hν ρ ≤ A)
    (z : Γ) (hr₀ : ∀ j ≤ n, ‖F.deriv j z‖ ≤ r₀) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    {s : ℕ} (hs : s < n) :
    ((F.restrict (Set.inter_subset_left (s := Γ) (t := Metric.closedBall (z : V) δ))).trunc
      (show n - (s + 1) ≤ n by omega)).steinLipNorm hν ((n : ℝ) - (s : ℝ)) ≤
      localBoundSeq A r₀ ρ n δ s :=
  (isSteinLip_and_norm_trunc_restrict_closedBall_le_localBoundSeq_aux hρ hF hFA z hr₀ hδ s
    (n - (s + 1)) (by omega)).2

/-- General local lower-order Lipschitz norm bound: for `q < n`, `(n : ℝ) < ρ`,
`θ ∈ Set.Ioc (q : ℝ) ((q : ℝ) + 1)`, `F ∈ Lip(ρ, Γ, W)` with norm at most `A` and derivatives at
`z : Γ` bounded by `r₀`, and `δ ∈ Set.Icc (0 : ℝ) 1`, the `Lip(θ, Γ ∩ closedBall z δ, W)` norm of
`F_{[q]}` is bounded in terms of `E := localBoundSeq A r₀ ρ n δ (n - (q + 1))`. -/
theorem steinLipNorm_trunc_restrict_closedBall_le_localBoundSeq_final
    {hν : TensorPower.IsAdmissibleNorm ν} {q : ℕ} (hqn : q < n) {ρ θ A r₀ δ : ℝ}
    (hρ : (n : ℝ) < ρ) (hθ : θ ∈ Set.Ioc (q : ℝ) ((q : ℝ) + 1))
    {F : SteinJet ν Γ W n} (hF : F.IsSteinLip hν ρ) (hFA : F.steinLipNorm hν ρ ≤ A)
    (z : Γ) (hr₀ : ∀ j ≤ n, ‖F.deriv j z‖ ≤ r₀) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    let E : ℝ := localBoundSeq A r₀ ρ n δ (n - (q + 1))
    ((F.restrict (Set.inter_subset_left (s := Γ) (t := Metric.closedBall (z : V) δ))).trunc
      hqn.le).steinLipNorm hν θ ≤
      max ((2 * δ) ^ ((q : ℝ) + 1 - θ) * E) (min E (δ * E + r₀ * Real.exp δ)) := by
  intro E
  obtain ⟨hG_lip, hG_norm⟩ :=
    isSteinLip_and_norm_trunc_restrict_closedBall_le_localBoundSeq_aux hρ hF hFA z hr₀ hδ
      (n - (q + 1)) q (by omega)
  have hord : (n : ℝ) - ((n - (q + 1) : ℕ) : ℝ) = (q : ℝ) + 1 := by
    rw [Nat.cast_sub hqn]; push_cast; ring
  rw [hord] at hG_lip hG_norm
  rcases eq_or_lt_of_le hθ.2 with rfl | hθlt
  · rw [sub_self, Real.rpow_zero, one_mul]
    exact hG_norm.trans (le_max_left _ _)
  · let Ω : Set V := Γ ∩ Metric.closedBall (z : V) δ
    let G : SteinJet ν Ω W q := (F.restrict Set.inter_subset_left).trunc hqn.le
    let z_Ω : Ω := ⟨(z : V), z.2, Metric.mem_closedBall_self hδ.1⟩
    let hΩ_sub : Ω ⊆ Ω ∩ Metric.closedBall (z_Ω : V) δ := fun _ hx ↦ ⟨hx, hx.2⟩
    have hr₀_G : ∀ j ≤ q, ‖G.deriv j z_Ω‖ ≤ r₀ := fun j hj ↦ by
      rw [deriv_trunc _ _ hj, deriv_restrict]
      exact hr₀ j (hj.trans hqn.le)
    have hθ_Ioo : θ ∈ Set.Ioo (q : ℝ) ((q : ℝ) + 1) := ⟨hθ.1, hθlt⟩
    have hsub_lip := isSteinLip_restrict_closedBall hθ_Ioo hG_lip (z_Ω : V) δ
    have hsub_norm := steinLipNorm_restrict_closedBall_le hθ_Ioo hG_lip hG_norm z_Ω hr₀_G hδ
    have hG_eq : (G.restrict (Set.inter_subset_left (s := Ω)
        (t := Metric.closedBall (z_Ω : V) δ))).restrict hΩ_sub = G :=
      restrict_inter_closedBall_self (z : V) δ G
    have hres := steinLipNorm_restrict_le hsub_lip hΩ_sub
    rw [hG_eq] at hres
    refine hres.trans (hsub_norm.trans_eq ?_)
    rw [add_sub_cancel_left, Real.rpow_one, mul_comm E δ]

/-- Vanishing-basepoint specialization (`r₀ = 0`): when all derivatives `F.deriv j z` for `j ≤ n`
vanish, the local `Lip(θ, Γ ∩ closedBall z δ, W)` norm of `F_{[q]}` satisfies the explicit power
bound. -/
theorem steinLipNorm_trunc_restrict_closedBall_le_of_zero
    {hν : TensorPower.IsAdmissibleNorm ν} {q : ℕ} (hqn : q < n) {ρ θ A δ : ℝ}
    (hρ : (n : ℝ) < ρ) (hθ : θ ∈ Set.Ioc (q : ℝ) ((q : ℝ) + 1))
    {F : SteinJet ν Γ W n} (hF : F.IsSteinLip hν ρ) (hFA : F.steinLipNorm hν ρ ≤ A)
    (z : Γ) (hz0 : ∀ j ≤ n, F.deriv j z = 0) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    ((F.restrict (Set.inter_subset_left (s := Γ) (t := Metric.closedBall (z : V) δ))).trunc
      hqn.le).steinLipNorm hν θ ≤
      (1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2)) * (1 + Real.sqrt (2 * δ)) ^ (n - (q + 1)) *
        (2 * δ) ^ ((ρ - θ) / 2 + ((q : ℝ) + 1 - θ) / 2) * A := by
  have hA : 0 ≤ A := (F.steinLipNorm_nonneg hν ρ).trans hFA
  have hr₀ : ∀ j ≤ n, ‖F.deriv j z‖ ≤ (0 : ℝ) := fun j hj ↦ by rw [hz0 j hj, norm_zero]
  have hbase :=
    steinLipNorm_trunc_restrict_closedBall_le_localBoundSeq_final hqn hρ hθ hF hFA z hr₀ hδ
  dsimp only at hbase
  set E : ℝ := localBoundSeq A 0 ρ n δ (n - (q + 1))
  have hE_nonneg : 0 ≤ E := localBoundSeq_nonneg 0 ρ n hA hδ.1 _
  have hE_eq : E = (1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2)) * (1 + Real.sqrt (2 * δ)) ^ (n - (q + 1)) *
      (2 * δ) ^ ((ρ - ((q : ℝ) + 1)) / 2) * A := by
    have h := localBoundSeq_zero_r0 hA hρ hδ (n - (q + 1))
    have hexp : (ρ - (n : ℝ) + ((n - (q + 1) : ℕ) : ℝ)) / 2 = (ρ - ((q : ℝ) + 1)) / 2 := by
      rw [Nat.cast_sub hqn]; push_cast; ring
    rwa [hexp] at h
  have hδ_le_pow : δ ≤ (2 * δ) ^ ((q : ℝ) + 1 - θ) := by
    rcases eq_or_lt_of_le hδ.1 with rfl | hδ_pos
    · exact Real.rpow_nonneg (by norm_num) _
    · rcases eq_or_lt_of_le hθ.2 with rfl | hθlt
      · rw [sub_self, Real.rpow_zero]; exact hδ.2
      · calc
          δ = δ ^ (1 : ℝ) := (Real.rpow_one δ).symm
          _ ≤ δ ^ ((q : ℝ) + 1 - θ) :=
              Real.rpow_le_rpow_of_exponent_ge' hδ.1 hδ.2 (by linarith) (by linarith [hθ.1])
          _ ≤ (2 * δ) ^ ((q : ℝ) + 1 - θ) :=
              Real.rpow_le_rpow hδ.1 (by linarith) (by linarith)
  have hmax : max ((2 * δ) ^ ((q : ℝ) + 1 - θ) * E) (min E (δ * E + 0 * Real.exp δ)) =
      (2 * δ) ^ ((q : ℝ) + 1 - θ) * E := by
    rw [zero_mul, add_zero, min_eq_right (by nlinarith [hδ.2])]
    exact max_eq_left (mul_le_mul_of_nonneg_right hδ_le_pow hE_nonneg)
  rw [hmax, hE_eq] at hbase
  refine hbase.trans_eq ?_
  have hrpow : (2 * δ) ^ ((q : ℝ) + 1 - θ) * (2 * δ) ^ ((ρ - ((q : ℝ) + 1)) / 2) =
      (2 * δ) ^ ((ρ - θ) / 2 + ((q : ℝ) + 1 - θ) / 2) := by
    rcases eq_or_lt_of_le hδ.1 with rfl | hδ_pos
    · have hqn_real : (q : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hqn
      have hpos1 : 0 < (ρ - ((q : ℝ) + 1)) / 2 := by linarith
      have hpos2 : 0 < (ρ - θ) / 2 + ((q : ℝ) + 1 - θ) / 2 := by linarith [hθ.2]
      simp [Real.zero_rpow hpos1.ne', Real.zero_rpow hpos2.ne']
    · rw [← Real.rpow_add (by linarith)]
      congr 1; ring
  calc
    (2 * δ) ^ ((q : ℝ) + 1 - θ) *
        ((1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2)) * (1 + Real.sqrt (2 * δ)) ^ (n - (q + 1)) *
          (2 * δ) ^ ((ρ - ((q : ℝ) + 1)) / 2) * A)
      = (1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2)) * (1 + Real.sqrt (2 * δ)) ^ (n - (q + 1)) *
          ((2 * δ) ^ ((q : ℝ) + 1 - θ) * (2 * δ) ^ ((ρ - ((q : ℝ) + 1)) / 2)) * A := by ring
    _ = (1 + (2 * δ) ^ ((ρ - (n : ℝ)) / 2)) * (1 + Real.sqrt (2 * δ)) ^ (n - (q + 1)) *
          (2 * δ) ^ ((ρ - θ) / 2 + ((q : ℝ) + 1 - θ) / 2) * A := by rw [hrpow]

/-- Small-radius closed-form specialization (`0 < r₀ < A`): for `q < n`,
`ρ ∈ Set.Ioc (n : ℝ) ((n : ℝ) + 1)`, `θ ∈ Set.Ioc (q : ℝ) ((q : ℝ) + 1)`, and
`δ ∈ Set.Icc (0 : ℝ) (localBoundDeltaStar A r₀ ρ n)`, the local `Lip(θ, Γ ∩ closedBall z δ, W)`
norm of `F_{[q]}` is controlled by `E := localBoundCalE A r₀ ρ n q δ`. -/
theorem steinLipNorm_trunc_restrict_closedBall_le_calE
    {hν : TensorPower.IsAdmissibleNorm ν} {q : ℕ} (hqn : q < n) {ρ θ A r₀ δ : ℝ}
    (hr₀ : 0 < r₀) (hr₀A : r₀ < A) (hρ : ρ ∈ Set.Ioc (n : ℝ) ((n : ℝ) + 1))
    (hθ : θ ∈ Set.Ioc (q : ℝ) ((q : ℝ) + 1))
    {F : SteinJet ν Γ W n} (hF : F.IsSteinLip hν ρ) (hFA : F.steinLipNorm hν ρ ≤ A)
    (z : Γ) (hr₀_F : ∀ j ≤ n, ‖F.deriv j z‖ ≤ r₀)
    (hδ : δ ∈ Set.Icc (0 : ℝ) (localBoundDeltaStar A r₀ ρ n)) :
    let E : ℝ := localBoundCalE A r₀ ρ n q δ
    ((F.restrict (Set.inter_subset_left (s := Γ) (t := Metric.closedBall (z : V) δ))).trunc
      hqn.le).steinLipNorm hν θ ≤
      max ((2 * δ) ^ ((q : ℝ) + 1 - θ) * E) (min E (δ * E + r₀ * Real.exp δ)) := by
  have hδ1 : δ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hδ.1, hδ.2.trans (localBoundDeltaStar_le_one hr₀ hr₀A hρ.1)⟩
  have hbase :=
    steinLipNorm_trunc_restrict_closedBall_le_localBoundSeq_final hqn hρ.1 hθ hF hFA z hr₀_F hδ1
  dsimp only at hbase ⊢
  rwa [localBoundSeq_sub_eq_localBoundCalE hqn hr₀ hr₀A hρ hδ] at hbase

end LocalLipschitzBounds

end SteinJet

end Papers.arxiv_2404_06849
