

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

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Papers.arxiv_2404_06849.SteinLip

/-!
# Remainder Term Estimates for Stein–Whitney Jets

This module establishes pointwise remainder term estimates for `Lip(ρ, Γ, W)` Stein–Whitney jets
at lower regularity exponents `θ ∈ (0, ρ)`, handling both bounded and unbounded subsets `Γ : Set V`
faithfully via the extended diameter `Metric.ediam Γ`.

## Main declarations

- `SteinJet.remConstG`: infimum constant `G(ρ, θ, n, l, Γ)` for the same-order regime
  `θ ∈ (n, ρ)`, with `_def`, nonnegativity, upper-bound (`remConstG_le_of_lt_ediam`), and
  `remConstG_le_one_add_exp`.
- `SteinJet.remConstH`: infimum constant `H(ρ, θ, n, q, l, Γ)` for the lower-order regime
  `θ ∈ (q, q + 1]` with `q < n`, with `_def`, nonnegativity, upper-bound
  (`remConstH_le_of_lt_ediam`), and `remConstH_le_one_add_exp`.
- `SteinJet.norm_taylorRemainder_div_rpow_le_remConstG`,
  `SteinJet.norm_taylorRemainder_div_rpow_le_min_diam_remConstG`: same-order remainder estimates
  for arbitrary and bounded `Γ`.
- `SteinJet.norm_taylorRemainder_trunc_div_rpow_le_remConstH`,
  `SteinJet.norm_taylorRemainder_trunc_div_rpow_le_min_diam_remConstH`: lower-order altered
  remainder estimates for arbitrary and bounded `Γ`.

## Source correspondence

- `main.tex`, Section 5 (`\label{lip_k_functions}`, lines
  2655–3185):
  - `\label{lip_k_remainder_bound_case_one_W_def_state}`: `SteinJet.remConstG`.
  - `\label{lip_k_remain_bds_case_two_H_def_state}`: `SteinJet.remConstH`.
  - `\label{lip_k_remainder_terms_pointwise_ests}`, `\label{lip_k_remainder_bound_case_one}`:
    `SteinJet.norm_taylorRemainder_div_rpow_le_remConstG`,
    `SteinJet.norm_taylorRemainder_div_rpow_le_min_diam_remConstG`.
  - `\label{lip_k_remainder_terms_pointwise_ests}`, `\label{lip_k_remainder_bound_alt_remainders}`,
    `\label{lip_k_remainder_bound_case_two}`:
    `SteinJet.norm_taylorRemainder_trunc_div_rpow_le_remConstH`,
    `SteinJet.norm_taylorRemainder_trunc_div_rpow_le_min_diam_remConstH`.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2404_06849

section RemainderEstimates

namespace SteinJet

section Constants

variable {V : Type*} [PseudoEMetricSpace V]

/-! ### Remainder Constants `remConstG` and `remConstH` -/

/-- The infimum constant `G(ρ, θ, n, l, Γ)` governing same-order remainder estimates for
`θ ∈ (n, ρ)` and `l ≤ n`, parametrized over all `r > 0` with `ENNReal.ofReal r < Metric.ediam Γ`
so that both bounded and unbounded subsets `Γ : Set V` are handled uniformly. -/
noncomputable def remConstG (ρ θ : ℝ) (n l : ℕ) (Γ : Set V) : ℝ :=
  sInf { c : ℝ | ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < Metric.ediam Γ ∧
    c = max (r ^ (ρ - θ))
      (r ^ (-(θ - (l : ℝ))) * (1 + ∑ s ∈ Finset.range (n - l + 1), r ^ s / (s.factorial : ℝ))) }

/-- Definitional unfolding of `SteinJet.remConstG`. -/
theorem remConstG_def (ρ θ : ℝ) (n l : ℕ) (Γ : Set V) :
    remConstG ρ θ n l Γ =
      sInf { c : ℝ | ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < Metric.ediam Γ ∧
        c = max (r ^ (ρ - θ))
          (r ^ (-(θ - (l : ℝ))) *
            (1 + ∑ s ∈ Finset.range (n - l + 1), r ^ s / (s.factorial : ℝ))) } := rfl

/-- The infimum constant `H(ρ, θ, n, q, l, Γ)` governing lower-order altered remainder estimates for
`θ ∈ (q, q + 1]`, `q < n`, and `l ≤ q`, parametrized over all `r > 0` with
`ENNReal.ofReal r < Metric.ediam Γ`. -/
noncomputable def remConstH (ρ θ : ℝ) (n q l : ℕ) (Γ : Set V) : ℝ :=
  sInf { c : ℝ | ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < Metric.ediam Γ ∧
    c = max (r ^ (ρ - θ) + ∑ i ∈ Finset.Icc (q + 1) n, r ^ ((i : ℝ) - θ) / ((i - l).factorial : ℝ))
      (r ^ (-(θ - (l : ℝ))) * (1 + ∑ s ∈ Finset.range (q - l + 1), r ^ s / (s.factorial : ℝ))) }

/-- Definitional unfolding of `SteinJet.remConstH`. -/
theorem remConstH_def (ρ θ : ℝ) (n q l : ℕ) (Γ : Set V) :
    remConstH ρ θ n q l Γ =
      sInf { c : ℝ | ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < Metric.ediam Γ ∧
        c = max
          (r ^ (ρ - θ) + ∑ i ∈ Finset.Icc (q + 1) n, r ^ ((i : ℝ) - θ) / ((i - l).factorial : ℝ))
          (r ^ (-(θ - (l : ℝ))) *
            (1 + ∑ s ∈ Finset.range (q - l + 1), r ^ s / (s.factorial : ℝ))) } := rfl

private lemma remConstG_set_nonneg (ρ θ : ℝ) (n l : ℕ) (Γ : Set V) :
    ∀ c ∈ { c : ℝ | ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < Metric.ediam Γ ∧
      c = max (r ^ (ρ - θ))
        (r ^ (-(θ - (l : ℝ))) *
          (1 + ∑ s ∈ Finset.range (n - l + 1), r ^ s / (s.factorial : ℝ))) }, 0 ≤ c := by
  rintro _ ⟨r, hr, _, rfl⟩
  exact le_max_of_le_left (Real.rpow_nonneg hr.le _)

private lemma remConstH_set_nonneg (ρ θ : ℝ) (n q l : ℕ) (Γ : Set V) :
    ∀ c ∈ { c : ℝ | ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < Metric.ediam Γ ∧
      c = max
        (r ^ (ρ - θ) + ∑ i ∈ Finset.Icc (q + 1) n, r ^ ((i : ℝ) - θ) / ((i - l).factorial : ℝ))
        (r ^ (-(θ - (l : ℝ))) *
          (1 + ∑ s ∈ Finset.range (q - l + 1), r ^ s / (s.factorial : ℝ))) }, 0 ≤ c := by
  rintro _ ⟨r, hr, _, rfl⟩
  refine le_max_of_le_left (add_nonneg (Real.rpow_nonneg hr.le _) (Finset.sum_nonneg fun i _ ↦ ?_))
  exact div_nonneg (Real.rpow_nonneg hr.le _) (Nat.cast_nonneg _)

/-- `SteinJet.remConstG` is unconditionally nonnegative. -/
theorem remConstG_nonneg (ρ θ : ℝ) (n l : ℕ) (Γ : Set V) : 0 ≤ remConstG ρ θ n l Γ := by
  rw [remConstG_def]
  exact Real.sInf_nonneg (remConstG_set_nonneg ρ θ n l Γ)

/-- `SteinJet.remConstH` is unconditionally nonnegative. -/
theorem remConstH_nonneg (ρ θ : ℝ) (n q l : ℕ) (Γ : Set V) : 0 ≤ remConstH ρ θ n q l Γ := by
  rw [remConstH_def]
  exact Real.sInf_nonneg (remConstH_set_nonneg ρ θ n q l Γ)

/-- Upper bound for `remConstG` at any admissible radius `r > 0` with
`ENNReal.ofReal r < Metric.ediam Γ`. -/
theorem remConstG_le_of_lt_ediam {ρ θ : ℝ} {n l : ℕ} {Γ : Set V} {r : ℝ} (hr : 0 < r)
    (hrΓ : ENNReal.ofReal r < Metric.ediam Γ) :
    remConstG ρ θ n l Γ ≤ max (r ^ (ρ - θ))
      (r ^ (-(θ - (l : ℝ))) *
        (1 + ∑ s ∈ Finset.range (n - l + 1), r ^ s / (s.factorial : ℝ))) := by
  rw [remConstG_def]
  exact csInf_le ⟨0, remConstG_set_nonneg ρ θ n l Γ⟩ ⟨r, hr, hrΓ, rfl⟩

/-- Upper bound for `remConstH` at any admissible radius `r > 0` with
`ENNReal.ofReal r < Metric.ediam Γ`. -/
theorem remConstH_le_of_lt_ediam {ρ θ : ℝ} {n q l : ℕ} {Γ : Set V} {r : ℝ} (hr : 0 < r)
    (hrΓ : ENNReal.ofReal r < Metric.ediam Γ) :
    remConstH ρ θ n q l Γ ≤ max
      (r ^ (ρ - θ) + ∑ i ∈ Finset.Icc (q + 1) n, r ^ ((i : ℝ) - θ) / ((i - l).factorial : ℝ))
      (r ^ (-(θ - (l : ℝ))) *
        (1 + ∑ s ∈ Finset.range (q - l + 1), r ^ s / (s.factorial : ℝ))) := by
  rw [remConstH_def]
  exact csInf_le ⟨0, remConstH_set_nonneg ρ θ n q l Γ⟩ ⟨r, hr, hrΓ, rfl⟩

/-- When `1 < Metric.ediam Γ`, `remConstG ρ θ n l Γ ≤ 1 + Real.exp 1`. -/
theorem remConstG_le_one_add_exp {ρ θ : ℝ} {n l : ℕ} {Γ : Set V} (hΓ : 1 < Metric.ediam Γ) :
    remConstG ρ θ n l Γ ≤ 1 + Real.exp 1 := by
  have h1 : ENNReal.ofReal 1 < Metric.ediam Γ := by simpa using hΓ
  refine (remConstG_le_of_lt_ediam zero_lt_one h1).trans ?_
  simp only [Real.one_rpow, one_pow, one_mul]
  refine max_le (by linarith [Real.exp_pos 1]) ?_
  have hexp := Real.sum_le_exp_of_nonneg zero_le_one (n - l + 1)
  simp only [one_pow] at hexp
  linarith

/-- When `1 < Metric.ediam Γ` and `l ≤ q`, `remConstH ρ θ n q l Γ ≤ 1 + Real.exp 1`. -/
theorem remConstH_le_one_add_exp {ρ θ : ℝ} {n q l : ℕ} (hlq : l ≤ q) {Γ : Set V}
    (hΓ : 1 < Metric.ediam Γ) :
    remConstH ρ θ n q l Γ ≤ 1 + Real.exp 1 := by
  have h1 : ENNReal.ofReal 1 < Metric.ediam Γ := by simpa using hΓ
  refine (remConstH_le_of_lt_ediam zero_lt_one h1).trans ?_
  simp only [Real.one_rpow, one_pow, one_mul]
  refine max_le ?_ ?_
  · have hsum_le : ∑ i ∈ Finset.Icc (q + 1) n, (1 : ℝ) / ((i - l).factorial : ℝ) ≤ Real.exp 1 := by
      have h1 : ∑ i ∈ Finset.Icc (q + 1) n, (1 : ℝ) / ((i - l).factorial : ℝ) ≤
          ∑ i ∈ Finset.Icc (q + 1) n, (1 : ℝ) / ((i - q).factorial : ℝ) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hle : i - q ≤ i - l := Nat.sub_le_sub_left hlq i
        have hfac : ((i - q).factorial : ℝ) ≤ ((i - l).factorial : ℝ) :=
          Nat.cast_le.mpr (Nat.factorial_le hle)
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) hfac
      have h2 : ∑ i ∈ Finset.Icc (q + 1) n, (1 : ℝ) / ((i - q).factorial : ℝ) =
          ∑ k ∈ Finset.Icc 1 (n - q), (1 : ℝ) / (k.factorial : ℝ) := by
        refine Finset.sum_nbij (fun i ↦ i - q) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
        · intro i₁ hi₁ i₂ hi₂ heq
          simp only [Finset.mem_coe, Finset.mem_Icc] at hi₁ hi₂
          dsimp only at heq; omega
        · intro k hk
          simp only [Finset.mem_coe, Finset.mem_Icc] at hk
          exact ⟨k + q, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
        · intro _ _; rfl
      have h3 : ∑ k ∈ Finset.Icc 1 (n - q), (1 : ℝ) / (k.factorial : ℝ) ≤
          ∑ k ∈ Finset.range (n - q + 1), (1 : ℝ) ^ k / (k.factorial : ℝ) := by
        simp only [one_pow]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ by positivity)
        rw [Finset.mem_Icc] at hk
        exact Finset.mem_range.mpr (by omega)
      exact (h1.trans_eq h2).trans (h3.trans (Real.sum_le_exp_of_nonneg zero_le_one (n - q + 1)))
    linarith
  · have hexp := Real.sum_le_exp_of_nonneg zero_le_one (q - l + 1)
    simp only [one_pow] at hexp
    linarith

end Constants

/-! ### Internal Helpers -/

section Helpers

variable {V : Type*} [NormedAddCommGroup V]

private lemma exists_radius_of_ne {Γ : Set V} {x y : Γ} (hxy : x ≠ y) :
    ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < Metric.ediam Γ := by
  have hd_pos : 0 < dist (y : V) (x : V) := dist_pos.mpr fun h ↦ hxy (Subtype.ext h.symm)
  have hd_le : ENNReal.ofReal (dist (y : V) (x : V)) ≤ Metric.ediam Γ := by
    rw [← edist_dist]
    exact Metric.edist_le_ediam_of_mem y.2 x.2
  refine ⟨dist (y : V) (x : V) / 2, half_pos hd_pos, ?_⟩
  exact (ENNReal.ofReal_lt_ofReal_iff hd_pos).mpr (half_lt_self hd_pos) |>.trans_le hd_le

private lemma norm_sub_le_diam {Γ : Set V} (hΓ : Bornology.IsBounded Γ) (x y : Γ) :
    ‖(y : V) - (x : V)‖ ≤ Metric.diam Γ := by
  rw [← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem hΓ y.2 x.2

end Helpers

section MainEstimates

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private lemma one_add_sum_div_factorial_le_scale
    {m l : ℕ} (hl : l ≤ m) {θ d r : ℝ} (hθm : (m : ℝ) < θ) (hr : 0 < r) (hdist : r < d) :
    1 + ∑ s ∈ Finset.range (m - l + 1), d ^ s / (s.factorial : ℝ) ≤
      (r ^ (-(θ - (l : ℝ))) *
        (1 + ∑ s ∈ Finset.range (m - l + 1), r ^ s / (s.factorial : ℝ))) * d ^ (θ - (l : ℝ)) := by
  have hd_pos : 0 < d := hr.trans hdist
  have hθl_pos : 0 < θ - (l : ℝ) := by
    have : (l : ℝ) ≤ m := Nat.cast_le.mpr hl
    linarith
  have h1 : (1 : ℝ) ≤ r ^ (-(θ - (l : ℝ))) * d ^ (θ - (l : ℝ)) := by
    have hpow : r ^ (θ - (l : ℝ)) ≤ d ^ (θ - (l : ℝ)) :=
      Real.rpow_le_rpow hr.le hdist.le hθl_pos.le
    calc
      (1 : ℝ) = r ^ (-(θ - (l : ℝ))) * r ^ (θ - (l : ℝ)) := by
        rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
      _ ≤ r ^ (-(θ - (l : ℝ))) * d ^ (θ - (l : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hr.le _)
  have h2 : ∑ s ∈ Finset.range (m - l + 1), d ^ s / (s.factorial : ℝ) ≤
      ∑ s ∈ Finset.range (m - l + 1),
        r ^ (-(θ - (l : ℝ))) * (r ^ s / (s.factorial : ℝ)) * d ^ (θ - (l : ℝ)) := by
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hs_le : (s : ℝ) ≤ (m : ℝ) - (l : ℝ) := by
      have hsm : s ≤ m - l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have h1' : (s : ℝ) ≤ ((m - l : ℕ) : ℝ) := Nat.cast_le.mpr hsm
      rwa [Nat.cast_sub hl] at h1'
    have hexp : (s : ℝ) - (θ - (l : ℝ)) ≤ 0 := by linarith
    have hpow_neg : d ^ ((s : ℝ) - (θ - (l : ℝ))) ≤ r ^ ((s : ℝ) - (θ - (l : ℝ))) :=
      Real.rpow_le_rpow_of_nonpos hr hdist.le hexp
    have hds : d ^ s = d ^ ((s : ℝ) - (θ - (l : ℝ))) * d ^ (θ - (l : ℝ)) := by
      rw [← Real.rpow_natCast d s, ← Real.rpow_add hd_pos, sub_add_cancel]
    have hrs : r ^ ((s : ℝ) - (θ - (l : ℝ))) = r ^ (-(θ - (l : ℝ))) * r ^ s := by
      rw [← Real.rpow_natCast r s, ← Real.rpow_add hr, neg_add_eq_sub]
    calc
      d ^ s / (s.factorial : ℝ)
        = d ^ ((s : ℝ) - (θ - (l : ℝ))) * d ^ (θ - (l : ℝ)) / (s.factorial : ℝ) := by rw [hds]
      _ ≤ r ^ ((s : ℝ) - (θ - (l : ℝ))) * d ^ (θ - (l : ℝ)) / (s.factorial : ℝ) := by gcongr
      _ = r ^ (-(θ - (l : ℝ))) * (r ^ s / (s.factorial : ℝ)) * d ^ (θ - (l : ℝ)) := by
          rw [hrs]; ring
  calc
    1 + ∑ s ∈ Finset.range (m - l + 1), d ^ s / (s.factorial : ℝ)
      ≤ r ^ (-(θ - (l : ℝ))) * d ^ (θ - (l : ℝ)) +
        ∑ s ∈ Finset.range (m - l + 1),
          r ^ (-(θ - (l : ℝ))) * (r ^ s / (s.factorial : ℝ)) * d ^ (θ - (l : ℝ)) :=
        add_le_add h1 h2
    _ = (r ^ (-(θ - (l : ℝ))) *
        (1 + ∑ s ∈ Finset.range (m - l + 1), r ^ s / (s.factorial : ℝ))) * d ^ (θ - (l : ℝ)) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]; ring

private lemma norm_taylorRemainder_of_deriv_bound_large_dist
    {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {hν : TensorPower.IsAdmissibleNorm ν}
    {Γ : Set V} {m : ℕ} {θ M : ℝ} (hM : 0 ≤ M)
    {φ : SteinJet ν Γ W m} (hderiv : ∀ j ≤ m, ∀ z : Γ, ‖φ.deriv j z‖ ≤ M)
    {l : ℕ} (hl : l ≤ m) (hθm : (m : ℝ) < θ) {x y : Γ} {r : ℝ} (hr : 0 < r)
    (hdist : r < ‖(y : V) - (x : V)‖) :
    ‖φ.taylorRemainder hν l x y‖ ≤
      (r ^ (-(θ - (l : ℝ))) *
        (1 + ∑ s ∈ Finset.range (m - l + 1), r ^ s / (s.factorial : ℝ))) *
        M * ‖(y : V) - (x : V)‖ ^ (θ - (l : ℝ)) := by
  set d := ‖(y : V) - (x : V)‖
  have hd_pos : 0 < d := hr.trans hdist
  have hC0 : 0 ≤ (r ^ (-(θ - (l : ℝ))) *
      (1 + ∑ s ∈ Finset.range (m - l + 1), r ^ s / (s.factorial : ℝ))) *
      M * d ^ (θ - (l : ℝ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _)
      (add_nonneg zero_le_one (Finset.sum_nonneg fun s _ ↦
        div_nonneg (pow_nonneg hr.le s) (Nat.cast_nonneg _)))) hM) (Real.rpow_nonneg hd_pos.le _)
  refine (TensorPower.SymmetricCLM.norm_le_iff _ hC0).mpr fun v ↦ ?_
  rw [evalTensor_taylorRemainder]
  have htri : ‖(φ.deriv l y).evalTensor v -
      ∑ s ∈ Finset.range (m - l + 1), ((s.factorial : ℝ)⁻¹) •
        (φ.deriv (l + s) x).evalTensor
          (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V) v
            (TensorPower.tprodPow ℝ s ((y : V) - (x : V))))‖ ≤
      M * (1 + ∑ s ∈ Finset.range (m - l + 1), d ^ s / (s.factorial : ℝ)) * ν l v := by
    refine (norm_sub_le _ _).trans ((add_le_add le_rfl (norm_sum_le _ _)).trans ?_)
    have hfirst : ‖(φ.deriv l y).evalTensor v‖ ≤ M * ν l v :=
      ((φ.deriv l y).norm_evalTensor_le v).trans
        (mul_le_mul_of_nonneg_right (hderiv l hl y) (apply_nonneg (ν l) v))
    have hsum : ∑ s ∈ Finset.range (m - l + 1),
        ‖((s.factorial : ℝ)⁻¹) • (φ.deriv (l + s) x).evalTensor
          (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V) v
            (TensorPower.tprodPow ℝ s ((y : V) - (x : V))))‖ ≤
        ∑ s ∈ Finset.range (m - l + 1), M * (d ^ s / (s.factorial : ℝ)) * ν l v := by
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hls : l + s ≤ m := by have := Finset.mem_range.mp hs; omega
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hle := (φ.deriv (l + s) x).norm_evalTensor_le
        (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V) v
          (TensorPower.tprodPow ℝ s ((y : V) - (x : V))))
      rw [hν.mul_eq, hν.tprodPow_eq] at hle
      have hle' := hle.trans (mul_le_mul_of_nonneg_right
        (hderiv (l + s) hls x)
        (mul_nonneg (apply_nonneg (ν l) v) (pow_nonneg hd_pos.le s)))
      calc
        ((s.factorial : ℝ)⁻¹) * ‖(φ.deriv (l + s) x).evalTensor _‖
          ≤ ((s.factorial : ℝ)⁻¹) * (M * (ν l v * d ^ s)) :=
            mul_le_mul_of_nonneg_left hle' (by positivity)
        _ = M * (d ^ s / (s.factorial : ℝ)) * ν l v := by rw [div_eq_mul_inv]; ring
    calc
      ‖(φ.deriv l y).evalTensor v‖ + ∑ s ∈ Finset.range (m - l + 1), _
        ≤ M * ν l v + ∑ s ∈ Finset.range (m - l + 1), M * (d ^ s / (s.factorial : ℝ)) * ν l v :=
          add_le_add hfirst hsum
      _ = M * (1 + ∑ s ∈ Finset.range (m - l + 1), d ^ s / (s.factorial : ℝ)) * ν l v := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
  have hscale := one_add_sum_div_factorial_le_scale hl hθm hr hdist
  calc
    ‖(φ.deriv l y).evalTensor v - _‖
      ≤ M * (1 + ∑ s ∈ Finset.range (m - l + 1), d ^ s / (s.factorial : ℝ)) * ν l v := htri
    _ ≤ M * ((r ^ (-(θ - (l : ℝ))) *
          (1 + ∑ s ∈ Finset.range (m - l + 1), r ^ s / (s.factorial : ℝ))) * d ^ (θ - (l : ℝ))) *
          ν l v := by
        have := apply_nonneg (ν l) v
        gcongr
    _ = (r ^ (-(θ - (l : ℝ))) *
          (1 + ∑ s ∈ Finset.range (m - l + 1), r ^ s / (s.factorial : ℝ))) *
          M * d ^ (θ - (l : ℝ)) * ν l v := by ring

/-! ### Case 1: Same-Order Remainder Estimates (`θ ∈ (n, ρ)`) -/

/-- Pointwise same-order remainder estimate (unbounded-safe): for `ψ ∈ Lip(ρ, Γ, W)` of order `n`,
`θ ∈ (n, ρ)`, `l ≤ n`, and distinct `x, y : Γ`,
`‖R^ψ_l(x, y)‖ / ‖y - x‖ ^ (θ - l) ≤ remConstG ρ θ n l Γ * ‖ψ‖`. -/
theorem norm_taylorRemainder_div_rpow_le_remConstG
    {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {hν : TensorPower.IsAdmissibleNorm ν}
    {Γ : Set V} {n : ℕ} {ρ θ : ℝ} (hθ : θ ∈ Set.Ioo (n : ℝ) ρ)
    {ψ : SteinJet ν Γ W n} (hψ : ψ.IsSteinLip hν ρ)
    {l : ℕ} (hl : l ≤ n) {x y : Γ} (hxy : x ≠ y) :
    ‖ψ.taylorRemainder hν l x y‖ / ‖(y : V) - (x : V)‖ ^ (θ - (l : ℝ)) ≤
      remConstG ρ θ n l Γ * ψ.steinLipNorm hν ρ := by
  set M := ψ.steinLipNorm hν ρ
  have hM : 0 ≤ M := ψ.steinLipNorm_nonneg hν ρ
  set d := ‖(y : V) - (x : V)‖
  have hd_pos : 0 < d := norm_sub_pos_iff.mpr fun h ↦ hxy (Subtype.ext h.symm)
  have hpow_pos : 0 < d ^ (θ - (l : ℝ)) := Real.rpow_pos_of_pos hd_pos _
  by_cases hM0 : M = 0
  · have hψ0 : ψ = 0 := (steinLipNorm_eq_zero_iff hψ).mp hM0
    subst hψ0
    simp [M, hM0]
  · have hM_pos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
    rw [← div_le_iff₀ hM_pos, remConstG_def]
    obtain ⟨r₀, hr₀, hr₀Γ⟩ := exists_radius_of_ne hxy
    refine le_csInf ⟨_, r₀, hr₀, hr₀Γ, rfl⟩ ?_
    rintro _ ⟨r, hr, _, rfl⟩
    rw [div_le_iff₀ hM_pos, div_le_iff₀ hpow_pos]
    by_cases hle : d ≤ r
    · have hrem := norm_taylorRemainder_le_steinLipNorm hψ hl x y
      have hsplit : d ^ (ρ - (l : ℝ)) = d ^ (ρ - θ) * d ^ (θ - (l : ℝ)) := by
        rw [← Real.rpow_add hd_pos, sub_add_sub_cancel]
      have hdr : d ^ (ρ - θ) ≤ r ^ (ρ - θ) :=
        Real.rpow_le_rpow hd_pos.le hle (sub_pos.mpr hθ.2).le
      calc
        ‖ψ.taylorRemainder hν l x y‖
          ≤ M * d ^ (ρ - (l : ℝ)) := hrem
        _ = d ^ (ρ - θ) * M * d ^ (θ - (l : ℝ)) := by rw [hsplit]; ring
        _ ≤ r ^ (ρ - θ) * M * d ^ (θ - (l : ℝ)) := by gcongr
        _ ≤ max (r ^ (ρ - θ))
              (r ^ (-(θ - (l : ℝ))) *
                (1 + ∑ s ∈ Finset.range (n - l + 1), r ^ s / (s.factorial : ℝ))) *
              M * d ^ (θ - (l : ℝ)) := by gcongr; exact le_max_left _ _
    · push Not at hle
      have hbig := norm_taylorRemainder_of_deriv_bound_large_dist (hν := hν) hM
        (fun j hj z ↦ norm_deriv_le_steinLipNorm hψ hj z) hl hθ.1 hr hle
      calc
        ‖ψ.taylorRemainder hν l x y‖
          ≤ (r ^ (-(θ - (l : ℝ))) *
              (1 + ∑ s ∈ Finset.range (n - l + 1), r ^ s / (s.factorial : ℝ))) *
              M * d ^ (θ - (l : ℝ)) := hbig
        _ ≤ max (r ^ (ρ - θ))
              (r ^ (-(θ - (l : ℝ))) *
                (1 + ∑ s ∈ Finset.range (n - l + 1), r ^ s / (s.factorial : ℝ))) *
              M * d ^ (θ - (l : ℝ)) := by gcongr; exact le_max_right _ _

/-- Pointwise same-order remainder estimate on a bounded set `Γ`: for `ψ ∈ Lip(ρ, Γ, W)` of order
`n`, `θ ∈ (n, ρ)`, `l ≤ n`, and distinct `x, y : Γ`,
`‖R^ψ_l(x, y)‖ / ‖y - x‖ ^ (θ - l) ≤ min (Metric.diam Γ ^ (ρ - θ)) (remConstG ρ θ n l Γ) * ‖ψ‖`. -/
theorem norm_taylorRemainder_div_rpow_le_min_diam_remConstG
    {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {hν : TensorPower.IsAdmissibleNorm ν}
    {Γ : Set V} (hΓ : Bornology.IsBounded Γ) {n : ℕ} {ρ θ : ℝ} (hθ : θ ∈ Set.Ioo (n : ℝ) ρ)
    {ψ : SteinJet ν Γ W n} (hψ : ψ.IsSteinLip hν ρ)
    {l : ℕ} (hl : l ≤ n) {x y : Γ} (hxy : x ≠ y) :
    ‖ψ.taylorRemainder hν l x y‖ / ‖(y : V) - (x : V)‖ ^ (θ - (l : ℝ)) ≤
      min (Metric.diam Γ ^ (ρ - θ)) (remConstG ρ θ n l Γ) * ψ.steinLipNorm hν ρ := by
  rw [min_mul_of_nonneg _ _ (ψ.steinLipNorm_nonneg hν ρ)]
  refine le_min ?_ (norm_taylorRemainder_div_rpow_le_remConstG hθ hψ hl hxy)
  set d := ‖(y : V) - (x : V)‖
  have hd_pos : 0 < d := norm_sub_pos_iff.mpr fun h ↦ hxy (Subtype.ext h.symm)
  have hpow_pos : 0 < d ^ (θ - (l : ℝ)) := Real.rpow_pos_of_pos hd_pos _
  rw [div_le_iff₀ hpow_pos]
  have hrem := norm_taylorRemainder_le_steinLipNorm hψ hl x y
  have hsplit : d ^ (ρ - (l : ℝ)) = d ^ (ρ - θ) * d ^ (θ - (l : ℝ)) := by
    rw [← Real.rpow_add hd_pos, sub_add_sub_cancel]
  have hdiam : d ^ (ρ - θ) ≤ Metric.diam Γ ^ (ρ - θ) :=
    Real.rpow_le_rpow hd_pos.le (norm_sub_le_diam hΓ x y) (sub_pos.mpr hθ.2).le
  have hM := ψ.steinLipNorm_nonneg hν ρ
  calc
    ‖ψ.taylorRemainder hν l x y‖
      ≤ ψ.steinLipNorm hν ρ * d ^ (ρ - (l : ℝ)) := hrem
    _ = d ^ (ρ - θ) * ψ.steinLipNorm hν ρ * d ^ (θ - (l : ℝ)) := by rw [hsplit]; ring
    _ ≤ Metric.diam Γ ^ (ρ - θ) * ψ.steinLipNorm hν ρ * d ^ (θ - (l : ℝ)) := by gcongr

/-! ### Case 2: Lower-Order Altered Remainder Estimates (`θ ∈ (q, q + 1]`, `q < n`) -/

private lemma norm_taylorRemainder_trunc_small_dist_le
    {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {hν : TensorPower.IsAdmissibleNorm ν}
    {Γ : Set V} {n q : ℕ} (hqn : q < n) {ρ θ : ℝ}
    {ψ : SteinJet ν Γ W n} (hψ : ψ.IsSteinLip hν ρ)
    {l : ℕ} (hl : l ≤ q) {x y : Γ} (hxy : x ≠ y) :
    ‖(ψ.trunc hqn.le).taylorRemainder hν l x y‖ ≤
      (‖(y : V) - (x : V)‖ ^ (ρ - θ) +
        ∑ i ∈ Finset.Icc (q + 1) n,
          ‖(y : V) - (x : V)‖ ^ ((i : ℝ) - θ) / ((i - l).factorial : ℝ)) *
        ψ.steinLipNorm hν ρ * ‖(y : V) - (x : V)‖ ^ (θ - (l : ℝ)) := by
  set M := ψ.steinLipNorm hν ρ
  have hM : 0 ≤ M := ψ.steinLipNorm_nonneg hν ρ
  set d := ‖(y : V) - (x : V)‖
  have hd_pos : 0 < d := norm_sub_pos_iff.mpr fun h ↦ hxy (Subtype.ext h.symm)
  have hC0 : 0 ≤ (d ^ (ρ - θ) +
      ∑ i ∈ Finset.Icc (q + 1) n, d ^ ((i : ℝ) - θ) / ((i - l).factorial : ℝ)) *
      M * d ^ (θ - (l : ℝ)) :=
    mul_nonneg (mul_nonneg (add_nonneg (Real.rpow_nonneg hd_pos.le _)
      (Finset.sum_nonneg fun i _ ↦
        div_nonneg (Real.rpow_nonneg hd_pos.le _) (Nat.cast_nonneg _))) hM)
      (Real.rpow_nonneg hd_pos.le _)
  refine (TensorPower.SymmetricCLM.norm_le_iff _ hC0).mpr fun v ↦ ?_
  rw [evalTensor_taylorRemainder_trunc hν hqn.le ψ hl x y v]
  have htri : ‖(ψ.taylorRemainder hν l x y).evalTensor v +
      ∑ s ∈ Finset.Ico (q - l + 1) (n - l + 1), ((s.factorial : ℝ)⁻¹) •
        (ψ.deriv (l + s) x).evalTensor
          (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V) v
            (TensorPower.tprodPow ℝ s ((y : V) - (x : V))))‖ ≤
      (d ^ (ρ - (l : ℝ)) +
        ∑ s ∈ Finset.Ico (q - l + 1) (n - l + 1), d ^ s / (s.factorial : ℝ)) * M * ν l v := by
    refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_sum_le _ _)).trans ?_)
    have hfirst : ‖(ψ.taylorRemainder hν l x y).evalTensor v‖ ≤
        d ^ (ρ - (l : ℝ)) * M * ν l v := by
      have h1 := (ψ.taylorRemainder hν l x y).norm_evalTensor_le v
      have h2 := norm_taylorRemainder_le_steinLipNorm hψ (hl.trans hqn.le) x y
      calc
        ‖(ψ.taylorRemainder hν l x y).evalTensor v‖
          ≤ ‖ψ.taylorRemainder hν l x y‖ * ν l v := h1
        _ ≤ (M * d ^ (ρ - (l : ℝ))) * ν l v :=
            mul_le_mul_of_nonneg_right h2 (apply_nonneg (ν l) v)
        _ = d ^ (ρ - (l : ℝ)) * M * ν l v := by ring
    have hsum : ∑ s ∈ Finset.Ico (q - l + 1) (n - l + 1),
        ‖((s.factorial : ℝ)⁻¹) • (ψ.deriv (l + s) x).evalTensor
          (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V) v
            (TensorPower.tprodPow ℝ s ((y : V) - (x : V))))‖ ≤
        ∑ s ∈ Finset.Ico (q - l + 1) (n - l + 1), (d ^ s / (s.factorial : ℝ)) * M * ν l v := by
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hls : l + s ≤ n := by have := (Finset.mem_Ico.mp hs).2; omega
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hle := (ψ.deriv (l + s) x).norm_evalTensor_le
        (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V) v
          (TensorPower.tprodPow ℝ s ((y : V) - (x : V))))
      rw [hν.mul_eq, hν.tprodPow_eq] at hle
      have hle' := hle.trans (mul_le_mul_of_nonneg_right
        (norm_deriv_le_steinLipNorm hψ hls x)
        (mul_nonneg (apply_nonneg (ν l) v) (pow_nonneg hd_pos.le s)))
      calc
        ((s.factorial : ℝ)⁻¹) * ‖(ψ.deriv (l + s) x).evalTensor _‖
          ≤ ((s.factorial : ℝ)⁻¹) * (M * (ν l v * d ^ s)) :=
            mul_le_mul_of_nonneg_left hle' (by positivity)
        _ = (d ^ s / (s.factorial : ℝ)) * M * ν l v := by rw [div_eq_mul_inv]; ring
    calc
      ‖(ψ.taylorRemainder hν l x y).evalTensor v‖ + _
        ≤ d ^ (ρ - (l : ℝ)) * M * ν l v +
          ∑ s ∈ Finset.Ico (q - l + 1) (n - l + 1), (d ^ s / (s.factorial : ℝ)) * M * ν l v :=
          add_le_add hfirst hsum
      _ = (d ^ (ρ - (l : ℝ)) +
          ∑ s ∈ Finset.Ico (q - l + 1) (n - l + 1), d ^ s / (s.factorial : ℝ)) * M * ν l v := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
  have hreindex : d ^ (ρ - (l : ℝ)) +
      ∑ s ∈ Finset.Ico (q - l + 1) (n - l + 1), d ^ s / (s.factorial : ℝ) =
      (d ^ (ρ - θ) +
        ∑ i ∈ Finset.Icc (q + 1) n, d ^ ((i : ℝ) - θ) / ((i - l).factorial : ℝ)) *
        d ^ (θ - (l : ℝ)) := by
    have hfirst : d ^ (ρ - (l : ℝ)) = d ^ (ρ - θ) * d ^ (θ - (l : ℝ)) := by
      rw [← Real.rpow_add hd_pos, sub_add_sub_cancel]
    have hsum_eq : ∑ s ∈ Finset.Ico (q - l + 1) (n - l + 1), d ^ s / (s.factorial : ℝ) =
        ∑ i ∈ Finset.Icc (q + 1) n,
          (d ^ ((i : ℝ) - θ) / ((i - l).factorial : ℝ)) * d ^ (θ - (l : ℝ)) := by
      refine Finset.sum_nbij (fun s ↦ l + s) ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_Ico, Finset.mem_Icc] at hs ⊢; omega
      · intro s₁ _ s₂ _ heq; dsimp only at heq; omega
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_Icc] at hi
        exact ⟨i - l, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro s _
        rw [Nat.add_sub_cancel_left]
        have hpow : d ^ s = d ^ (((l + s : ℕ) : ℝ) - θ) * d ^ (θ - (l : ℝ)) := by
          rw [← Real.rpow_add hd_pos, sub_add_sub_cancel, Nat.cast_add, add_sub_cancel_left,
            Real.rpow_natCast]
        rw [hpow, div_mul_eq_mul_div]
    rw [hfirst, hsum_eq, ← Finset.sum_mul, add_mul]
  refine htri.trans_eq ?_
  rw [hreindex]
  ring

private lemma norm_taylorRemainder_trunc_large_dist_le
    {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {hν : TensorPower.IsAdmissibleNorm ν}
    {Γ : Set V} {n q : ℕ} (hqn : q < n) {ρ θ : ℝ} (hθq : (q : ℝ) < θ)
    {ψ : SteinJet ν Γ W n} (hψ : ψ.IsSteinLip hν ρ)
    {l : ℕ} (hl : l ≤ q) {x y : Γ} {r : ℝ} (hr : 0 < r) (hdist : r < ‖(y : V) - (x : V)‖) :
    ‖(ψ.trunc hqn.le).taylorRemainder hν l x y‖ ≤
      (r ^ (-(θ - (l : ℝ))) *
        (1 + ∑ s ∈ Finset.range (q - l + 1), r ^ s / (s.factorial : ℝ))) *
        ψ.steinLipNorm hν ρ * ‖(y : V) - (x : V)‖ ^ (θ - (l : ℝ)) :=
  norm_taylorRemainder_of_deriv_bound_large_dist (ψ.steinLipNorm_nonneg hν ρ)
    (fun j hj z ↦ by
      rw [deriv_trunc hqn.le ψ hj z]
      exact norm_deriv_le_steinLipNorm hψ (hj.trans hqn.le) z)
    hl hθq hr hdist

/-- Pointwise lower-order altered remainder estimate (unbounded-safe): for `ψ ∈ Lip(ρ, Γ, W)` of
order `n`, `q < n`, `θ ∈ (q, q + 1]`, `θ < ρ`, `l ≤ q`, and distinct `x, y : Γ`,
`‖R^{ψ_{[q]}}_l(x, y)‖ / ‖y - x‖ ^ (θ - l) ≤ remConstH ρ θ n q l Γ * ‖ψ‖`. -/
theorem norm_taylorRemainder_trunc_div_rpow_le_remConstH
    {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {hν : TensorPower.IsAdmissibleNorm ν}
    {Γ : Set V} {n q : ℕ} (hqn : q < n) {ρ θ : ℝ} (hθρ : θ < ρ)
    (hθ : θ ∈ Set.Ioc (q : ℝ) ((q : ℝ) + 1))
    {ψ : SteinJet ν Γ W n} (hψ : ψ.IsSteinLip hν ρ)
    {l : ℕ} (hl : l ≤ q) {x y : Γ} (hxy : x ≠ y) :
    ‖(ψ.trunc hqn.le).taylorRemainder hν l x y‖ / ‖(y : V) - (x : V)‖ ^ (θ - (l : ℝ)) ≤
      remConstH ρ θ n q l Γ * ψ.steinLipNorm hν ρ := by
  set M := ψ.steinLipNorm hν ρ
  have hM : 0 ≤ M := ψ.steinLipNorm_nonneg hν ρ
  set d := ‖(y : V) - (x : V)‖
  have hd_pos : 0 < d := norm_sub_pos_iff.mpr fun h ↦ hxy (Subtype.ext h.symm)
  have hpow_pos : 0 < d ^ (θ - (l : ℝ)) := Real.rpow_pos_of_pos hd_pos _
  by_cases hM0 : M = 0
  · have hψ0 : ψ = 0 := (steinLipNorm_eq_zero_iff hψ).mp hM0
    subst hψ0
    have htr0 : (0 : SteinJet ν Γ W n).trunc hqn.le = 0 := rfl
    simp [htr0, M, hM0]
  · have hM_pos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
    rw [← div_le_iff₀ hM_pos, remConstH_def]
    obtain ⟨r₀, hr₀, hr₀Γ⟩ := exists_radius_of_ne hxy
    refine le_csInf ⟨_, r₀, hr₀, hr₀Γ, rfl⟩ ?_
    rintro _ ⟨r, hr, _, rfl⟩
    rw [div_le_iff₀ hM_pos, div_le_iff₀ hpow_pos]
    by_cases hle : d ≤ r
    · have hsmall := norm_taylorRemainder_trunc_small_dist_le hqn (θ := θ) hψ hl hxy
      have hdr : d ^ (ρ - θ) ≤ r ^ (ρ - θ) :=
        Real.rpow_le_rpow hd_pos.le hle (sub_pos.mpr hθρ).le
      have hsum_le : ∑ i ∈ Finset.Icc (q + 1) n, d ^ ((i : ℝ) - θ) / ((i - l).factorial : ℝ) ≤
          ∑ i ∈ Finset.Icc (q + 1) n, r ^ ((i : ℝ) - θ) / ((i - l).factorial : ℝ) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_ge : ((q : ℝ) + 1) ≤ (i : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp hi).1
        have hexp : 0 ≤ (i : ℝ) - θ := by linarith [hθ.2]
        have hpow : d ^ ((i : ℝ) - θ) ≤ r ^ ((i : ℝ) - θ) :=
          Real.rpow_le_rpow hd_pos.le hle hexp
        exact div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
      calc
        ‖(ψ.trunc hqn.le).taylorRemainder hν l x y‖
          ≤ (d ^ (ρ - θ) +
              ∑ i ∈ Finset.Icc (q + 1) n, d ^ ((i : ℝ) - θ) / ((i - l).factorial : ℝ)) *
              M * d ^ (θ - (l : ℝ)) := hsmall
        _ ≤ (r ^ (ρ - θ) +
              ∑ i ∈ Finset.Icc (q + 1) n, r ^ ((i : ℝ) - θ) / ((i - l).factorial : ℝ)) *
              M * d ^ (θ - (l : ℝ)) := by gcongr
        _ ≤ max (r ^ (ρ - θ) +
              ∑ i ∈ Finset.Icc (q + 1) n, r ^ ((i : ℝ) - θ) / ((i - l).factorial : ℝ))
              (r ^ (-(θ - (l : ℝ))) *
                (1 + ∑ s ∈ Finset.range (q - l + 1), r ^ s / (s.factorial : ℝ))) *
              M * d ^ (θ - (l : ℝ)) := by gcongr; exact le_max_left _ _
    · push Not at hle
      have hbig := norm_taylorRemainder_trunc_large_dist_le hqn hθ.1 hψ hl hr hle
      calc
        ‖(ψ.trunc hqn.le).taylorRemainder hν l x y‖
          ≤ (r ^ (-(θ - (l : ℝ))) *
              (1 + ∑ s ∈ Finset.range (q - l + 1), r ^ s / (s.factorial : ℝ))) *
              M * d ^ (θ - (l : ℝ)) := hbig
        _ ≤ max (r ^ (ρ - θ) +
              ∑ i ∈ Finset.Icc (q + 1) n, r ^ ((i : ℝ) - θ) / ((i - l).factorial : ℝ))
              (r ^ (-(θ - (l : ℝ))) *
                (1 + ∑ s ∈ Finset.range (q - l + 1), r ^ s / (s.factorial : ℝ))) *
              M * d ^ (θ - (l : ℝ)) := by gcongr; exact le_max_right _ _

/-- Pointwise lower-order altered remainder estimate on a bounded set `Γ`: for `ψ ∈ Lip(ρ, Γ, W)`
of order `n`, `q < n`, `θ ∈ (q, q + 1]`, `θ < ρ`, `l ≤ q`, and distinct `x, y : Γ`,
`‖R^{ψ_{[q]}}_l(x, y)‖ / ‖y - x‖ ^ (θ - l) ≤
  min (diam Γ ^ (ρ - θ) + ∑ i ∈ Icc (q + 1) n, diam Γ ^ (i - θ) / (i - l)!)
      (remConstH ρ θ n q l Γ) * ‖ψ‖`. -/
theorem norm_taylorRemainder_trunc_div_rpow_le_min_diam_remConstH
    {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {hν : TensorPower.IsAdmissibleNorm ν}
    {Γ : Set V} (hΓ : Bornology.IsBounded Γ) {n q : ℕ} (hqn : q < n) {ρ θ : ℝ} (hθρ : θ < ρ)
    (hθ : θ ∈ Set.Ioc (q : ℝ) ((q : ℝ) + 1))
    {ψ : SteinJet ν Γ W n} (hψ : ψ.IsSteinLip hν ρ)
    {l : ℕ} (hl : l ≤ q) {x y : Γ} (hxy : x ≠ y) :
    ‖(ψ.trunc hqn.le).taylorRemainder hν l x y‖ / ‖(y : V) - (x : V)‖ ^ (θ - (l : ℝ)) ≤
      min (Metric.diam Γ ^ (ρ - θ) +
        ∑ i ∈ Finset.Icc (q + 1) n, Metric.diam Γ ^ ((i : ℝ) - θ) / ((i - l).factorial : ℝ))
        (remConstH ρ θ n q l Γ) * ψ.steinLipNorm hν ρ := by
  rw [min_mul_of_nonneg _ _ (ψ.steinLipNorm_nonneg hν ρ)]
  refine le_min ?_ (norm_taylorRemainder_trunc_div_rpow_le_remConstH hqn hθρ hθ hψ hl hxy)
  set d := ‖(y : V) - (x : V)‖
  have hd_pos : 0 < d := norm_sub_pos_iff.mpr fun h ↦ hxy (Subtype.ext h.symm)
  have hpow_pos : 0 < d ^ (θ - (l : ℝ)) := Real.rpow_pos_of_pos hd_pos _
  rw [div_le_iff₀ hpow_pos]
  have hsmall := norm_taylorRemainder_trunc_small_dist_le hqn (θ := θ) hψ hl hxy
  have hdiam_le : d ≤ Metric.diam Γ := norm_sub_le_diam hΓ x y
  have hdr : d ^ (ρ - θ) ≤ Metric.diam Γ ^ (ρ - θ) :=
    Real.rpow_le_rpow hd_pos.le hdiam_le (sub_pos.mpr hθρ).le
  have hsum_le : ∑ i ∈ Finset.Icc (q + 1) n, d ^ ((i : ℝ) - θ) / ((i - l).factorial : ℝ) ≤
      ∑ i ∈ Finset.Icc (q + 1) n, Metric.diam Γ ^ ((i : ℝ) - θ) / ((i - l).factorial : ℝ) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_ge : ((q : ℝ) + 1) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
    have hexp : 0 ≤ (i : ℝ) - θ := by linarith [hθ.2]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hd_pos.le hdiam_le hexp) (Nat.cast_nonneg _)
  have hM := ψ.steinLipNorm_nonneg hν ρ
  calc
    ‖(ψ.trunc hqn.le).taylorRemainder hν l x y‖
      ≤ (d ^ (ρ - θ) +
          ∑ i ∈ Finset.Icc (q + 1) n, d ^ ((i : ℝ) - θ) / ((i - l).factorial : ℝ)) *
          ψ.steinLipNorm hν ρ * d ^ (θ - (l : ℝ)) := hsmall
    _ ≤ (Metric.diam Γ ^ (ρ - θ) +
          ∑ i ∈ Finset.Icc (q + 1) n, Metric.diam Γ ^ ((i : ℝ) - θ) / ((i - l).factorial : ℝ)) *
          ψ.steinLipNorm hν ρ * d ^ (θ - (l : ℝ)) := by gcongr

end MainEstimates

end SteinJet

end RemainderEstimates

end Papers.arxiv_2404_06849
