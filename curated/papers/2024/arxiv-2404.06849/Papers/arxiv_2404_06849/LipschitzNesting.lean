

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

public import Papers.arxiv_2404_06849.RemainderEstimates

/-!
# Nested Embedding Property for Stein–Whitney $\mathrm{Lip}(\gamma, \Gamma, W)$ Spaces

This module establishes the Lipschitz nesting lemma (`Lip(ρ, Γ, W) ⊆ Lip(θ, Γ, W)` via jet
truncation for `0 < θ < ρ`) with explicit diameter-dependent constants `nestingConstSameOrder`,
`nestingConstC1`, and `nestingConstC2`, the universal `(1 + exp 1)` norm bound, and sharpness
examples attaining equality in both regimes.

## Main declarations

- `SteinJet.nestingConstSameOrder`, `SteinJet.nestingConstC1`, `SteinJet.nestingConstC2`:
  geometry-aware nesting constants handling both bounded and unbounded subsets `Γ : Set V`, with
  `_def` and `@[simp]` simplification lemmas for bounded and unbounded `Γ`.
- `SteinJet.isSteinLip_of_Ioo`, `SteinJet.steinLipNorm_le_nestingConstSameOrder`: Claim 1
  (same-order nesting for `θ ∈ (n, ρ)`).
- `SteinJet.isSteinLip_trunc_of_Ioc`, `SteinJet.steinLipNorm_trunc_le_nestingConstC1`: Claim 2
  (direct lower-order nesting for `θ ∈ (q, q + 1]`, `q < n`).
- `SteinJet.steinLipNorm_trunc_le_nestingConstC2`: inductive one-step lower-order nesting bound.
- `SteinJet.isSteinLip_trunc`, `SteinJet.steinLipNorm_trunc_le_min_C1_C2`,
  `SteinJet.steinLipNorm_trunc_le_one_add_exp`: full Lipschitz Nesting Lemma and universal
  `(1 + Real.exp 1)` bound.
- `SteinJet.nesting_sameOrder_sharp_example`, `SteinJet.nesting_lowerOrder_sharp_example`:
  explicit sharpness examples attaining equality in both nesting inequalities.

## Source correspondence

- `main.tex`, Section 6 (`\label{nested_embed_sec}`, lines
  3214–4083):
  - `\label{lip_k_nested_claim_1}`, `\label{lip_k_nested_norm_est_0}`:
    `SteinJet.isSteinLip_of_Ioo`, `SteinJet.steinLipNorm_le_nestingConstSameOrder`.
  - `\label{lip_k_nested_claim_2}`, `\label{lip_k_nested_C1}`:
    `SteinJet.isSteinLip_trunc_of_Ioc`, `SteinJet.steinLipNorm_trunc_le_nestingConstC1`.
  - `\label{lip_k_nested_C2}`, `\label{lip_k_nested_lip_k-r_norm_bound}`,
    `\label{lip_k_nested_lip_q+1_norm_bound}`: `SteinJet.steinLipNorm_trunc_le_nestingConstC2`.
  - `\label{lip_k_spaces_nested_lemma}`, `\label{lip_k_nested_norm_est}`,
    `\label{lip_k_nested_norm_est_weak}`: `SteinJet.isSteinLip_trunc`,
    `SteinJet.steinLipNorm_trunc_le_min_C1_C2`, `SteinJet.steinLipNorm_trunc_le_one_add_exp`.
  - `\label{lip_k_nested_equal_one_example}`: `SteinJet.nesting_sameOrder_sharp_example`.
  - `\label{lip_k_nested_equal_two_example}`: `SteinJet.nesting_lowerOrder_sharp_example`.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2404_06849

section LipschitzNesting

namespace SteinJet

section Constants

variable {V : Type*} [PseudoMetricSpace V]

/-! ### Nesting Constants -/

/-- Same-order nesting constant `max 1 (min (1 + exp 1) (diam Γ ^ (ρ - θ)))` when `Γ` is bounded,
and `1 + exp 1` when `Γ` is unbounded. -/
noncomputable def nestingConstSameOrder (ρ θ : ℝ) (Γ : Set V) : ℝ :=
  @ite ℝ (Bornology.IsBounded Γ) (Classical.propDecidable _)
    (max 1 (min (1 + Real.exp 1) (Metric.diam Γ ^ (ρ - θ))))
    (1 + Real.exp 1)

/-- Definitional unfolding of `SteinJet.nestingConstSameOrder`. -/
theorem nestingConstSameOrder_def (ρ θ : ℝ) (Γ : Set V) :
    nestingConstSameOrder ρ θ Γ =
      @ite ℝ (Bornology.IsBounded Γ) (Classical.propDecidable _)
        (max 1 (min (1 + Real.exp 1) (Metric.diam Γ ^ (ρ - θ))))
        (1 + Real.exp 1) := rfl

@[simp, grind =]
theorem nestingConstSameOrder_of_isBounded {ρ θ : ℝ} {Γ : Set V} (hΓ : Bornology.IsBounded Γ) :
    nestingConstSameOrder ρ θ Γ = max 1 (min (1 + Real.exp 1) (Metric.diam Γ ^ (ρ - θ))) := by
  rw [nestingConstSameOrder_def]; exact ite_eq_left hΓ

@[simp, grind =]
theorem nestingConstSameOrder_of_not_isBounded {ρ θ : ℝ} {Γ : Set V}
    (hΓ : ¬ Bornology.IsBounded Γ) :
    nestingConstSameOrder ρ θ Γ = 1 + Real.exp 1 := by
  rw [nestingConstSameOrder_def]; exact ite_eq_right hΓ

/-- `SteinJet.nestingConstSameOrder` is always at least `1`. -/
theorem one_le_nestingConstSameOrder (ρ θ : ℝ) (Γ : Set V) :
    1 ≤ nestingConstSameOrder ρ θ Γ := by
  by_cases hΓ : Bornology.IsBounded Γ
  · rw [nestingConstSameOrder_of_isBounded hΓ]; exact le_max_left _ _
  · rw [nestingConstSameOrder_of_not_isBounded hΓ]; linarith [Real.exp_pos 1]

/-- `SteinJet.nestingConstSameOrder` is always at most `1 + Real.exp 1`. -/
theorem nestingConstSameOrder_le_one_add_exp (ρ θ : ℝ) (Γ : Set V) :
    nestingConstSameOrder ρ θ Γ ≤ 1 + Real.exp 1 := by
  by_cases hΓ : Bornology.IsBounded Γ
  · rw [nestingConstSameOrder_of_isBounded hΓ]
    exact max_le (by linarith [Real.exp_pos 1]) (min_le_left _ _)
  · rw [nestingConstSameOrder_of_not_isBounded hΓ]

/-- Direct lower-order nesting constant `C₁` for `θ ∈ (q, q + 1]` and `q < n`, returning
`1 + exp 1` when `Γ` is unbounded. -/
noncomputable def nestingConstC1 (ρ θ : ℝ) (n q : ℕ) (Γ : Set V) : ℝ :=
  @ite ℝ (Bornology.IsBounded Γ) (Classical.propDecidable _)
    (max 1 (min (1 + Real.exp 1)
      (Metric.diam Γ ^ (ρ - θ) +
        ∑ j ∈ Finset.Icc (q + 1) n, Metric.diam Γ ^ ((j : ℝ) - θ) / ((j - q).factorial : ℝ))))
    (1 + Real.exp 1)

/-- Definitional unfolding of `SteinJet.nestingConstC1`. -/
theorem nestingConstC1_def (ρ θ : ℝ) (n q : ℕ) (Γ : Set V) :
    nestingConstC1 ρ θ n q Γ =
      @ite ℝ (Bornology.IsBounded Γ) (Classical.propDecidable _)
        (max 1 (min (1 + Real.exp 1)
          (Metric.diam Γ ^ (ρ - θ) +
            ∑ j ∈ Finset.Icc (q + 1) n,
              Metric.diam Γ ^ ((j : ℝ) - θ) / ((j - q).factorial : ℝ))))
        (1 + Real.exp 1) := rfl

@[simp, grind =]
theorem nestingConstC1_of_isBounded {ρ θ : ℝ} {n q : ℕ} {Γ : Set V} (hΓ : Bornology.IsBounded Γ) :
    nestingConstC1 ρ θ n q Γ =
      max 1 (min (1 + Real.exp 1)
        (Metric.diam Γ ^ (ρ - θ) +
          ∑ j ∈ Finset.Icc (q + 1) n,
            Metric.diam Γ ^ ((j : ℝ) - θ) / ((j - q).factorial : ℝ))) := by
  rw [nestingConstC1_def]; exact ite_eq_left hΓ

@[simp, grind =]
theorem nestingConstC1_of_not_isBounded {ρ θ : ℝ} {n q : ℕ} {Γ : Set V}
    (hΓ : ¬ Bornology.IsBounded Γ) :
    nestingConstC1 ρ θ n q Γ = 1 + Real.exp 1 := by
  rw [nestingConstC1_def]; exact ite_eq_right hΓ

/-- `SteinJet.nestingConstC1` is always at least `1`. -/
theorem one_le_nestingConstC1 (ρ θ : ℝ) (n q : ℕ) (Γ : Set V) :
    1 ≤ nestingConstC1 ρ θ n q Γ := by
  by_cases hΓ : Bornology.IsBounded Γ
  · rw [nestingConstC1_of_isBounded hΓ]; exact le_max_left _ _
  · rw [nestingConstC1_of_not_isBounded hΓ]; linarith [Real.exp_pos 1]

/-- `SteinJet.nestingConstC1` is always at most `1 + Real.exp 1`. -/
theorem nestingConstC1_le_one_add_exp (ρ θ : ℝ) (n q : ℕ) (Γ : Set V) :
    nestingConstC1 ρ θ n q Γ ≤ 1 + Real.exp 1 := by
  by_cases hΓ : Bornology.IsBounded Γ
  · rw [nestingConstC1_of_isBounded hΓ]
    exact max_le (by linarith [Real.exp_pos 1]) (min_le_left _ _)
  · rw [nestingConstC1_of_not_isBounded hΓ]

/-- Inductive lower-order nesting constant `C₂` for `θ ∈ (q, q + 1]` and `q < n`, handling both
bounded and unbounded subsets `Γ : Set V`. -/
noncomputable def nestingConstC2 (ρ θ : ℝ) (n q : ℕ) (Γ : Set V) : ℝ :=
  @ite ℝ (Bornology.IsBounded Γ) (Classical.propDecidable _)
    (max 1 (min (1 + Real.exp 1) (Metric.diam Γ ^ ((q : ℝ) + 1 - θ))) *
      (1 + min (Real.exp 1) (Metric.diam Γ ^ (ρ - (n : ℝ)))) *
      (1 + min (Real.exp 1) (Metric.diam Γ)) ^ (n - (q + 1)))
    ((@ite ℝ (θ = (q : ℝ) + 1) (Classical.propDecidable _) 1 (1 + Real.exp 1)) *
      (1 + Real.exp 1) ^ (n - q))

/-- Definitional unfolding of `SteinJet.nestingConstC2`. -/
theorem nestingConstC2_def (ρ θ : ℝ) (n q : ℕ) (Γ : Set V) :
    nestingConstC2 ρ θ n q Γ =
      @ite ℝ (Bornology.IsBounded Γ) (Classical.propDecidable _)
        (max 1 (min (1 + Real.exp 1) (Metric.diam Γ ^ ((q : ℝ) + 1 - θ))) *
          (1 + min (Real.exp 1) (Metric.diam Γ ^ (ρ - (n : ℝ)))) *
          (1 + min (Real.exp 1) (Metric.diam Γ)) ^ (n - (q + 1)))
        ((@ite ℝ (θ = (q : ℝ) + 1) (Classical.propDecidable _) 1 (1 + Real.exp 1)) *
          (1 + Real.exp 1) ^ (n - q)) := rfl

@[simp, grind =]
theorem nestingConstC2_of_isBounded {ρ θ : ℝ} {n q : ℕ} {Γ : Set V} (hΓ : Bornology.IsBounded Γ) :
    nestingConstC2 ρ θ n q Γ =
      max 1 (min (1 + Real.exp 1) (Metric.diam Γ ^ ((q : ℝ) + 1 - θ))) *
        (1 + min (Real.exp 1) (Metric.diam Γ ^ (ρ - (n : ℝ)))) *
        (1 + min (Real.exp 1) (Metric.diam Γ)) ^ (n - (q + 1)) := by
  rw [nestingConstC2_def]; exact ite_eq_left hΓ

@[simp, grind =]
theorem nestingConstC2_of_not_isBounded {ρ θ : ℝ} {n q : ℕ} {Γ : Set V}
    (hΓ : ¬ Bornology.IsBounded Γ) :
    nestingConstC2 ρ θ n q Γ =
      (@ite ℝ (θ = (q : ℝ) + 1) (Classical.propDecidable _) 1 (1 + Real.exp 1)) *
        (1 + Real.exp 1) ^ (n - q) := by
  rw [nestingConstC2_def]; exact ite_eq_right hΓ

/-! ### Internal Diameter Helpers -/

private lemma one_lt_ediam_of_not_isBounded {Γ : Set V} (hΓ : ¬ Bornology.IsBounded Γ) :
    1 < Metric.ediam Γ := by
  rw [Metric.ediam_of_unbounded hΓ]
  exact ENNReal.one_lt_top

private lemma one_lt_ediam_of_one_lt_diam {Γ : Set V} (hΓ : Bornology.IsBounded Γ)
    (h1 : 1 < Metric.diam Γ) : 1 < Metric.ediam Γ := by
  have hne : Metric.ediam Γ ≠ ⊤ := hΓ.ediam_ne_top
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal hne]
  exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans h1)).mpr h1

private lemma sum_Icc_one_div_factorial_le_exp (n q : ℕ) :
    ∑ j ∈ Finset.Icc (q + 1) n, (1 : ℝ) / ((j - q).factorial : ℝ) ≤ Real.exp 1 := by
  have hshift : ∑ j ∈ Finset.Icc (q + 1) n, (1 : ℝ) / ((j - q).factorial : ℝ) =
      ∑ k ∈ Finset.Icc 1 (n - q), (1 : ℝ) / (k.factorial : ℝ) := by
    refine Finset.sum_nbij (fun j ↦ j - q) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
      dsimp only at heq; omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk
      exact ⟨k + q, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
    · intro _ _; rfl
  rw [hshift]
  have hsub : ∑ k ∈ Finset.Icc 1 (n - q), (1 : ℝ) / (k.factorial : ℝ) ≤
      ∑ k ∈ Finset.range (n - q + 1), (1 : ℝ) ^ k / (k.factorial : ℝ) := by
    simp only [one_pow]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ by positivity)
    rw [Finset.mem_Icc] at hk
    exact Finset.mem_range.mpr (by omega)
  exact hsub.trans (Real.sum_le_exp_of_nonneg zero_le_one (n - q + 1))

private lemma nestingConstC1_pred_eq_bounded {ρ : ℝ} {n : ℕ} (hn : 1 ≤ n) {Γ : Set V}
    (hΓ : Bornology.IsBounded Γ) :
    nestingConstC1 ρ (n : ℝ) n (n - 1) Γ =
      1 + min (Real.exp 1) (Metric.diam Γ ^ (ρ - (n : ℝ))) := by
  rw [nestingConstC1_of_isBounded hΓ]
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [hsub, Finset.Icc_self, Finset.sum_singleton, sub_self, Real.rpow_zero]
  have hdiff : n - (n - 1) = 1 := by omega
  rw [hdiff, Nat.factorial_one, Nat.cast_one, div_one, add_comm (Metric.diam Γ ^ (ρ - (n : ℝ))) 1]
  have hmin : min (1 + Real.exp 1) (1 + Metric.diam Γ ^ (ρ - (n : ℝ))) =
      1 + min (Real.exp 1) (Metric.diam Γ ^ (ρ - (n : ℝ))) := (add_min 1 _ _).symm
  rw [hmin, max_eq_right]
  have : 0 ≤ min (Real.exp 1) (Metric.diam Γ ^ (ρ - (n : ℝ))) :=
    le_min (Real.exp_pos 1).le (Real.rpow_nonneg Metric.diam_nonneg _)
  linarith

end Constants

section MainNesting

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-! ### Claim 1: Same-Order Nesting (`θ ∈ (n, ρ)`) -/

private theorem isSteinLipWith_of_Ioo
    {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {hν : TensorPower.IsAdmissibleNorm ν}
    {Γ : Set V} {n : ℕ} {ρ θ : ℝ} (hθ : θ ∈ Set.Ioo (n : ℝ) ρ)
    {ψ : SteinJet ν Γ W n} (hψ : ψ.IsSteinLip hν ρ) :
    ψ.IsSteinLipWith hν θ (nestingConstSameOrder ρ θ Γ * ψ.steinLipNorm hν ρ) := by
  have hC1 : 1 ≤ nestingConstSameOrder ρ θ Γ := one_le_nestingConstSameOrder ρ θ Γ
  have hM : 0 ≤ ψ.steinLipNorm hν ρ := ψ.steinLipNorm_nonneg hν ρ
  refine ⟨mul_nonneg (zero_le_one.trans hC1) hM, fun l hl x ↦ ?_, fun l hl x y ↦ ?_⟩
  · calc
      ‖ψ.deriv l x‖ ≤ ψ.steinLipNorm hν ρ := norm_deriv_le_steinLipNorm hψ hl x
      _ = 1 * ψ.steinLipNorm hν ρ := (one_mul _).symm
      _ ≤ nestingConstSameOrder ρ θ Γ * ψ.steinLipNorm hν ρ :=
          mul_le_mul_of_nonneg_right hC1 hM
  · by_cases hxy : x = y
    · subst hxy
      rw [taylorRemainder_self, norm_zero]
      exact mul_nonneg (mul_nonneg (zero_le_one.trans hC1) hM) (Real.rpow_nonneg (norm_nonneg _) _)
    · have hd_pos : 0 < ‖(y : V) - (x : V)‖ := norm_sub_pos_iff.mpr fun h ↦ hxy (Subtype.ext h.symm)
      have hpow_pos : 0 < ‖(y : V) - (x : V)‖ ^ (θ - (l : ℝ)) := Real.rpow_pos_of_pos hd_pos _
      rw [← div_le_iff₀ hpow_pos]
      by_cases hΓ : Bornology.IsBounded Γ
      · rw [nestingConstSameOrder_of_isBounded hΓ]
        have hrem := norm_taylorRemainder_div_rpow_le_min_diam_remConstG hΓ hθ hψ hl hxy
        have hmin_le : min (Metric.diam Γ ^ (ρ - θ)) (remConstG ρ θ n l Γ) ≤
            min (1 + Real.exp 1) (Metric.diam Γ ^ (ρ - θ)) := by
          refine le_min ?_ (min_le_left _ _)
          by_cases hd1 : Metric.diam Γ ≤ 1
          · refine (min_le_left _ _).trans ?_
            have hpow : Metric.diam Γ ^ (ρ - θ) ≤ 1 :=
              Real.rpow_le_one Metric.diam_nonneg hd1 (sub_pos.mpr hθ.2).le
            linarith [Real.exp_pos 1]
          · push Not at hd1
            exact (min_le_right _ _).trans
              (remConstG_le_one_add_exp (one_lt_ediam_of_one_lt_diam hΓ hd1))
        exact hrem.trans (mul_le_mul_of_nonneg_right (hmin_le.trans (le_max_right _ _)) hM)
      · rw [nestingConstSameOrder_of_not_isBounded hΓ]
        have hrem := norm_taylorRemainder_div_rpow_le_remConstG hθ hψ hl hxy
        exact hrem.trans (mul_le_mul_of_nonneg_right
          (remConstG_le_one_add_exp (one_lt_ediam_of_not_isBounded hΓ)) hM)

/-- Same-order nesting membership (Claim 1): if `ψ ∈ Lip(ρ, Γ, W)` of order `n` and `θ ∈ (n, ρ)`,
then `ψ ∈ Lip(θ, Γ, W)`. -/
theorem isSteinLip_of_Ioo
    {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {hν : TensorPower.IsAdmissibleNorm ν}
    {Γ : Set V} {n : ℕ} {ρ θ : ℝ} (hθ : θ ∈ Set.Ioo (n : ℝ) ρ)
    {ψ : SteinJet ν Γ W n} (hψ : ψ.IsSteinLip hν ρ) :
    ψ.IsSteinLip hν θ :=
  ⟨nestingConstSameOrder ρ θ Γ * ψ.steinLipNorm hν ρ, isSteinLipWith_of_Ioo hθ hψ⟩

/-- Same-order nesting norm estimate (Claim 1): for `ψ ∈ Lip(ρ, Γ, W)` of order `n` and
`θ ∈ (n, ρ)`, `‖ψ‖_{Lip(θ)} ≤ nestingConstSameOrder ρ θ Γ * ‖ψ‖_{Lip(ρ)}`. -/
theorem steinLipNorm_le_nestingConstSameOrder
    {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {hν : TensorPower.IsAdmissibleNorm ν}
    {Γ : Set V} {n : ℕ} {ρ θ : ℝ} (hθ : θ ∈ Set.Ioo (n : ℝ) ρ)
    {ψ : SteinJet ν Γ W n} (hψ : ψ.IsSteinLip hν ρ) :
    ψ.steinLipNorm hν θ ≤ nestingConstSameOrder ρ θ Γ * ψ.steinLipNorm hν ρ :=
  (steinLipNorm_le_iff (isSteinLip_of_Ioo hθ hψ)).mpr (isSteinLipWith_of_Ioo hθ hψ)

/-! ### Claim 2: Direct Lower-Order Nesting (`θ ∈ (q, q + 1]`, `q < n`) -/

private theorem isSteinLipWith_trunc_of_Ioc
    {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {hν : TensorPower.IsAdmissibleNorm ν}
    {Γ : Set V} {n q : ℕ} (hqn : q < n) {ρ θ : ℝ} (hθρ : θ < ρ)
    (hθ : θ ∈ Set.Ioc (q : ℝ) ((q : ℝ) + 1))
    {ψ : SteinJet ν Γ W n} (hψ : ψ.IsSteinLip hν ρ) :
    (ψ.trunc hqn.le).IsSteinLipWith hν θ (nestingConstC1 ρ θ n q Γ * ψ.steinLipNorm hν ρ) := by
  have hC1 : 1 ≤ nestingConstC1 ρ θ n q Γ := one_le_nestingConstC1 ρ θ n q Γ
  have hM : 0 ≤ ψ.steinLipNorm hν ρ := ψ.steinLipNorm_nonneg hν ρ
  refine ⟨mul_nonneg (zero_le_one.trans hC1) hM, fun l hl x ↦ ?_, fun l hl x y ↦ ?_⟩
  · rw [deriv_trunc hqn.le ψ hl x]
    calc
      ‖ψ.deriv l x‖ ≤ ψ.steinLipNorm hν ρ := norm_deriv_le_steinLipNorm hψ (hl.trans hqn.le) x
      _ = 1 * ψ.steinLipNorm hν ρ := (one_mul _).symm
      _ ≤ nestingConstC1 ρ θ n q Γ * ψ.steinLipNorm hν ρ :=
          mul_le_mul_of_nonneg_right hC1 hM
  · by_cases hxy : x = y
    · subst hxy
      rw [taylorRemainder_self, norm_zero]
      exact mul_nonneg (mul_nonneg (zero_le_one.trans hC1) hM) (Real.rpow_nonneg (norm_nonneg _) _)
    · have hd_pos : 0 < ‖(y : V) - (x : V)‖ := norm_sub_pos_iff.mpr fun h ↦ hxy (Subtype.ext h.symm)
      have hpow_pos : 0 < ‖(y : V) - (x : V)‖ ^ (θ - (l : ℝ)) := Real.rpow_pos_of_pos hd_pos _
      rw [← div_le_iff₀ hpow_pos]
      by_cases hΓ : Bornology.IsBounded Γ
      · rw [nestingConstC1_of_isBounded hΓ]
        have hrem :=
          norm_taylorRemainder_trunc_div_rpow_le_min_diam_remConstH hΓ hqn hθρ hθ hψ hl hxy
        have hsum_mono :
            ∑ i ∈ Finset.Icc (q + 1) n,
              Metric.diam Γ ^ ((i : ℝ) - θ) / ((i - l).factorial : ℝ) ≤
            ∑ i ∈ Finset.Icc (q + 1) n,
              Metric.diam Γ ^ ((i : ℝ) - θ) / ((i - q).factorial : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hfac : ((i - q).factorial : ℝ) ≤ ((i - l).factorial : ℝ) :=
            Nat.cast_le.mpr (Nat.factorial_le (Nat.sub_le_sub_left hl i))
          exact div_le_div_of_nonneg_left (Real.rpow_nonneg Metric.diam_nonneg _)
            (by positivity) hfac
        have hmin_le :
            min (Metric.diam Γ ^ (ρ - θ) +
                ∑ i ∈ Finset.Icc (q + 1) n,
                  Metric.diam Γ ^ ((i : ℝ) - θ) / ((i - l).factorial : ℝ))
              (remConstH ρ θ n q l Γ) ≤
            min (1 + Real.exp 1)
              (Metric.diam Γ ^ (ρ - θ) +
                ∑ j ∈ Finset.Icc (q + 1) n,
                  Metric.diam Γ ^ ((j : ℝ) - θ) / ((j - q).factorial : ℝ)) := by
          refine le_min ?_ ((min_le_left _ _).trans (add_le_add le_rfl hsum_mono))
          by_cases hd1 : Metric.diam Γ ≤ 1
          · refine ((min_le_left _ _).trans (add_le_add le_rfl hsum_mono)).trans ?_
            have h1 : Metric.diam Γ ^ (ρ - θ) ≤ 1 :=
              Real.rpow_le_one Metric.diam_nonneg hd1 (sub_pos.mpr hθρ).le
            have h2 : ∑ j ∈ Finset.Icc (q + 1) n,
                Metric.diam Γ ^ ((j : ℝ) - θ) / ((j - q).factorial : ℝ) ≤
                ∑ j ∈ Finset.Icc (q + 1) n, (1 : ℝ) / ((j - q).factorial : ℝ) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hj_ge : ((q : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
              have hexp : 0 ≤ (j : ℝ) - θ := by linarith [hθ.2]
              exact div_le_div_of_nonneg_right
                (Real.rpow_le_one Metric.diam_nonneg hd1 hexp) (Nat.cast_nonneg _)
            have h3 := sum_Icc_one_div_factorial_le_exp n q
            linarith
          · push Not at hd1
            exact (min_le_right _ _).trans
              (remConstH_le_one_add_exp hl (one_lt_ediam_of_one_lt_diam hΓ hd1))
        exact hrem.trans (mul_le_mul_of_nonneg_right (hmin_le.trans (le_max_right _ _)) hM)
      · rw [nestingConstC1_of_not_isBounded hΓ]
        have hrem := norm_taylorRemainder_trunc_div_rpow_le_remConstH hqn hθρ hθ hψ hl hxy
        exact hrem.trans (mul_le_mul_of_nonneg_right
          (remConstH_le_one_add_exp hl (one_lt_ediam_of_not_isBounded hΓ)) hM)

/-- Direct lower-order nesting membership (Claim 2): for `ψ ∈ Lip(ρ, Γ, W)` of order `n`, `q < n`,
`θ < ρ`, and `θ ∈ (q, q + 1]`, `ψ.trunc hqn.le ∈ Lip(θ, Γ, W)`. -/
theorem isSteinLip_trunc_of_Ioc
    {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {hν : TensorPower.IsAdmissibleNorm ν}
    {Γ : Set V} {n q : ℕ} (hqn : q < n) {ρ θ : ℝ} (hθρ : θ < ρ)
    (hθ : θ ∈ Set.Ioc (q : ℝ) ((q : ℝ) + 1))
    {ψ : SteinJet ν Γ W n} (hψ : ψ.IsSteinLip hν ρ) :
    (ψ.trunc hqn.le).IsSteinLip hν θ :=
  ⟨nestingConstC1 ρ θ n q Γ * ψ.steinLipNorm hν ρ, isSteinLipWith_trunc_of_Ioc hqn hθρ hθ hψ⟩

/-- Direct lower-order nesting norm estimate (Claim 2): for `ψ ∈ Lip(ρ, Γ, W)` of order `n`,
`q < n`, `θ < ρ`, and `θ ∈ (q, q + 1]`,
`‖ψ.trunc hqn.le‖_{Lip(θ)} ≤ nestingConstC1 ρ θ n q Γ * ‖ψ‖_{Lip(ρ)}`. -/
theorem steinLipNorm_trunc_le_nestingConstC1
    {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {hν : TensorPower.IsAdmissibleNorm ν}
    {Γ : Set V} {n q : ℕ} (hqn : q < n) {ρ θ : ℝ} (hθρ : θ < ρ)
    (hθ : θ ∈ Set.Ioc (q : ℝ) ((q : ℝ) + 1))
    {ψ : SteinJet ν Γ W n} (hψ : ψ.IsSteinLip hν ρ) :
    (ψ.trunc hqn.le).steinLipNorm hν θ ≤ nestingConstC1 ρ θ n q Γ * ψ.steinLipNorm hν ρ :=
  (steinLipNorm_le_iff (isSteinLip_trunc_of_Ioc hqn hθρ hθ hψ)).mpr
    (isSteinLipWith_trunc_of_Ioc hqn hθρ hθ hψ)

/-! ### Inductive Lower-Order Nesting (`C₂`) -/

private lemma steinLipNorm_trunc_step_le
    {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {hν : TensorPower.IsAdmissibleNorm ν}
    {Γ : Set V} {n : ℕ} {ρ : ℝ} (hnρ : (n : ℝ) < ρ)
    {ψ : SteinJet ν Γ W n} (hψ : ψ.IsSteinLip hν ρ) :
    ∀ r : ℕ, ∀ (q : ℕ), (hq : q + r + 1 = n) →
      (ψ.trunc (show q ≤ n by omega)).IsSteinLip hν ((q : ℝ) + 1) ∧
      (ψ.trunc (show q ≤ n by omega)).steinLipNorm hν ((q : ℝ) + 1) ≤
        (@ite ℝ (Bornology.IsBounded Γ) (Classical.propDecidable _)
          ((1 + min (Real.exp 1) (Metric.diam Γ ^ (ρ - (n : ℝ)))) *
            (1 + min (Real.exp 1) (Metric.diam Γ)) ^ r)
          ((1 + Real.exp 1) ^ (r + 1))) * ψ.steinLipNorm hν ρ := by
  intro r
  induction r with
  | zero =>
    intro q hq
    have hlt : q < n := by omega
    have hq1 : ((q : ℝ) + 1) = (n : ℝ) := by exact_mod_cast hq
    have hIoc : ((q : ℝ) + 1) ∈ Set.Ioc (q : ℝ) ((q : ℝ) + 1) := by
      constructor <;> linarith
    have hq1_lt_ρ : (q : ℝ) + 1 < ρ := by linarith
    have hlip := isSteinLip_trunc_of_Ioc hlt hq1_lt_ρ hIoc hψ
    have hnorm := steinLipNorm_trunc_le_nestingConstC1 hlt hq1_lt_ρ hIoc hψ
    refine ⟨hlip, ?_⟩
    have hq_eq : q = n - 1 := by omega
    by_cases hΓ : Bornology.IsBounded Γ
    · rw [ite_eq_left hΓ, pow_zero, mul_one]
      have hC : nestingConstC1 ρ ((q : ℝ) + 1) n q Γ =
          1 + min (Real.exp 1) (Metric.diam Γ ^ (ρ - (n : ℝ))) := by
        rw [hq1, hq_eq]
        exact nestingConstC1_pred_eq_bounded (by omega) hΓ
      rwa [hC] at hnorm
    · rw [ite_eq_right hΓ, zero_add, pow_one]
      rwa [nestingConstC1_of_not_isBounded hΓ] at hnorm
  | succ r ih =>
    intro q hq
    obtain ⟨hlip_prev, hnorm_prev⟩ := ih (q + 1) (by omega)
    have hlt : q < q + 1 := Nat.lt_succ_self q
    have hord_lt : (q : ℝ) + 1 < ((q + 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]; linarith
    have hIoc : ((q : ℝ) + 1) ∈ Set.Ioc (q : ℝ) ((q : ℝ) + 1) := by
      constructor <;> linarith
    have hlip_step := isSteinLip_trunc_of_Ioc hlt hord_lt hIoc hlip_prev
    have hnorm_step := steinLipNorm_trunc_le_nestingConstC1 hlt hord_lt hIoc hlip_prev
    rw [trunc_trunc] at hlip_step hnorm_step
    refine ⟨hlip_step, ?_⟩
    by_cases hΓ : Bornology.IsBounded Γ
    · rw [ite_eq_left hΓ] at hnorm_prev ⊢
      have hC : nestingConstC1 (((q + 1 : ℕ) : ℝ) + 1) ((q : ℝ) + 1) (q + 1) q Γ =
          1 + min (Real.exp 1) (Metric.diam Γ) := by
        have h1 : nestingConstC1 (((q + 1 : ℕ) : ℝ) + 1) ((q + 1 : ℕ) : ℝ) (q + 1)
            ((q + 1) - 1) Γ =
            1 + min (Real.exp 1) (Metric.diam Γ ^ ((((q + 1 : ℕ) : ℝ) + 1) - ((q + 1 : ℕ) : ℝ))) :=
          nestingConstC1_pred_eq_bounded (Nat.succ_pos q) hΓ
        simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
          Real.rpow_one] using h1
      rw [hC] at hnorm_step
      have hfac_nonneg : 0 ≤ 1 + min (Real.exp 1) (Metric.diam Γ) := by
        have := le_min (Real.exp_pos 1).le (Metric.diam_nonneg (s := Γ))
        linarith
      calc
        (ψ.trunc _).steinLipNorm hν ((q : ℝ) + 1)
          ≤ (1 + min (Real.exp 1) (Metric.diam Γ)) *
              (ψ.trunc _).steinLipNorm hν (((q + 1 : ℕ) : ℝ) + 1) := hnorm_step
        _ ≤ (1 + min (Real.exp 1) (Metric.diam Γ)) *
              ((1 + min (Real.exp 1) (Metric.diam Γ ^ (ρ - (n : ℝ)))) *
                (1 + min (Real.exp 1) (Metric.diam Γ)) ^ r * ψ.steinLipNorm hν ρ) :=
            mul_le_mul_of_nonneg_left hnorm_prev hfac_nonneg
        _ = (1 + min (Real.exp 1) (Metric.diam Γ ^ (ρ - (n : ℝ)))) *
              (1 + min (Real.exp 1) (Metric.diam Γ)) ^ (r + 1) * ψ.steinLipNorm hν ρ := by
            rw [pow_succ]; ring
    · rw [ite_eq_right hΓ] at hnorm_prev ⊢
      rw [nestingConstC1_of_not_isBounded hΓ] at hnorm_step
      have hfac_nonneg : 0 ≤ 1 + Real.exp 1 := by linarith [Real.exp_pos 1]
      calc
        (ψ.trunc _).steinLipNorm hν ((q : ℝ) + 1)
          ≤ (1 + Real.exp 1) * (ψ.trunc _).steinLipNorm hν (((q + 1 : ℕ) : ℝ) + 1) := hnorm_step
        _ ≤ (1 + Real.exp 1) * ((1 + Real.exp 1) ^ (r + 1) * ψ.steinLipNorm hν ρ) :=
            mul_le_mul_of_nonneg_left hnorm_prev hfac_nonneg
        _ = (1 + Real.exp 1) ^ (r + 1 + 1) * ψ.steinLipNorm hν ρ := by rw [pow_succ]; ring

/-- Inductive lower-order nesting norm estimate (`C₂`): for `ψ ∈ Lip(ρ, Γ, W)` of order `n`,
`n < ρ`, `q < n`, and `θ ∈ (q, q + 1]`,
`‖ψ.trunc hqn.le‖_{Lip(θ)} ≤ nestingConstC2 ρ θ n q Γ * ‖ψ‖_{Lip(ρ)}`. -/
theorem steinLipNorm_trunc_le_nestingConstC2
    {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {hν : TensorPower.IsAdmissibleNorm ν}
    {Γ : Set V} {n q : ℕ} (hqn : q < n) {ρ θ : ℝ} (hnρ : (n : ℝ) < ρ)
    (hθ : θ ∈ Set.Ioc (q : ℝ) ((q : ℝ) + 1))
    {ψ : SteinJet ν Γ W n} (hψ : ψ.IsSteinLip hν ρ) :
    (ψ.trunc hqn.le).steinLipNorm hν θ ≤ nestingConstC2 ρ θ n q Γ * ψ.steinLipNorm hν ρ := by
  obtain ⟨hlip_q1, hnorm_q1⟩ :=
    steinLipNorm_trunc_step_le hnρ hψ (n - (q + 1)) q (by omega)
  have hexp : n - (q + 1) + 1 = n - q := by omega
  rcases eq_or_lt_of_le hθ.2 with rfl | hθlt
  · by_cases hΓ : Bornology.IsBounded Γ
    · rw [nestingConstC2_of_isBounded hΓ, sub_self, Real.rpow_zero]
      have hmax1 : max 1 (min (1 + Real.exp 1) (1 : ℝ)) = 1 := by
        rw [min_eq_right (by linarith [Real.exp_pos 1]), max_self]
      rw [hmax1, one_mul]
      rwa [ite_eq_left hΓ] at hnorm_q1
    · rw [nestingConstC2_of_not_isBounded hΓ, ite_eq_left rfl, one_mul]
      rw [ite_eq_right hΓ, hexp] at hnorm_q1
      exact hnorm_q1
  · have hsame := steinLipNorm_le_nestingConstSameOrder (⟨hθ.1, hθlt⟩ : θ ∈ Set.Ioo (q : ℝ) _)
      hlip_q1
    have hC0 : 0 ≤ nestingConstSameOrder ((q : ℝ) + 1) θ Γ :=
      zero_le_one.trans (one_le_nestingConstSameOrder _ _ _)
    calc
      (ψ.trunc hqn.le).steinLipNorm hν θ
        ≤ nestingConstSameOrder ((q : ℝ) + 1) θ Γ *
            (ψ.trunc hqn.le).steinLipNorm hν ((q : ℝ) + 1) := hsame
      _ ≤ nestingConstSameOrder ((q : ℝ) + 1) θ Γ *
            ((@ite ℝ (Bornology.IsBounded Γ) (Classical.propDecidable _)
              ((1 + min (Real.exp 1) (Metric.diam Γ ^ (ρ - (n : ℝ)))) *
                (1 + min (Real.exp 1) (Metric.diam Γ)) ^ (n - (q + 1)))
              ((1 + Real.exp 1) ^ (n - (q + 1) + 1))) * ψ.steinLipNorm hν ρ) :=
          mul_le_mul_of_nonneg_left hnorm_q1 hC0
      _ = nestingConstC2 ρ θ n q Γ * ψ.steinLipNorm hν ρ := by
          by_cases hΓ : Bornology.IsBounded Γ
          · rw [ite_eq_left hΓ, nestingConstSameOrder_of_isBounded hΓ,
              nestingConstC2_of_isBounded hΓ]
            ring
          · rw [ite_eq_right hΓ, hexp, nestingConstSameOrder_of_not_isBounded hΓ,
              nestingConstC2_of_not_isBounded hΓ, ite_eq_right hθlt.ne]
            ring

/-! ### Full Lipschitz Nesting Lemma -/

/-- Full Lipschitz nesting membership: if `ψ ∈ Lip(ρ, Γ, W)` of order `n`, `q ≤ n`, `θ < ρ`,
and `θ ∈ (q, q + 1]`, then `ψ.trunc hq ∈ Lip(θ, Γ, W)`. -/
theorem isSteinLip_trunc
    {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {hν : TensorPower.IsAdmissibleNorm ν}
    {Γ : Set V} {n q : ℕ} (hq : q ≤ n) {ρ θ : ℝ} (hθρ : θ < ρ)
    (hθ : θ ∈ Set.Ioc (q : ℝ) ((q : ℝ) + 1))
    {ψ : SteinJet ν Γ W n} (hψ : ψ.IsSteinLip hν ρ) :
    (ψ.trunc hq).IsSteinLip hν θ := by
  rcases eq_or_lt_of_le hq with rfl | hqn
  · rw [trunc_rfl]
    exact isSteinLip_of_Ioo ⟨hθ.1, hθρ⟩ hψ
  · exact isSteinLip_trunc_of_Ioc hqn hθρ hθ hψ

/-- Full lower-order Lipschitz nesting norm bound: for `ψ ∈ Lip(ρ, Γ, W)` of order `n`, `n < ρ`,
`q < n`, `θ < ρ`, and `θ ∈ (q, q + 1]`,
`‖ψ.trunc hqn.le‖_{Lip(θ)} ≤ min (nestingConstC1 ρ θ n q Γ) (nestingConstC2 ρ θ n q Γ) * ‖ψ‖`. -/
theorem steinLipNorm_trunc_le_min_C1_C2
    {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {hν : TensorPower.IsAdmissibleNorm ν}
    {Γ : Set V} {n q : ℕ} (hqn : q < n) {ρ θ : ℝ} (hnρ : (n : ℝ) < ρ) (hθρ : θ < ρ)
    (hθ : θ ∈ Set.Ioc (q : ℝ) ((q : ℝ) + 1))
    {ψ : SteinJet ν Γ W n} (hψ : ψ.IsSteinLip hν ρ) :
    (ψ.trunc hqn.le).steinLipNorm hν θ ≤
      min (nestingConstC1 ρ θ n q Γ) (nestingConstC2 ρ θ n q Γ) * ψ.steinLipNorm hν ρ := by
  rw [min_mul_of_nonneg _ _ (ψ.steinLipNorm_nonneg hν ρ)]
  exact le_min (steinLipNorm_trunc_le_nestingConstC1 hqn hθρ hθ hψ)
    (steinLipNorm_trunc_le_nestingConstC2 hqn hnρ hθ hψ)

/-- Universal `(1 + exp 1)` Lipschitz nesting norm estimate: for any `q ≤ n`, `θ ∈ (q, q + 1]`,
`θ < ρ`, and `ψ ∈ Lip(ρ, Γ, W)`,
`‖ψ.trunc hq‖_{Lip(θ)} ≤ (1 + Real.exp 1) * ‖ψ‖_{Lip(ρ)}`. -/
theorem steinLipNorm_trunc_le_one_add_exp
    {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {hν : TensorPower.IsAdmissibleNorm ν}
    {Γ : Set V} {n q : ℕ} (hq : q ≤ n) {ρ θ : ℝ} (hθρ : θ < ρ)
    (hθ : θ ∈ Set.Ioc (q : ℝ) ((q : ℝ) + 1))
    {ψ : SteinJet ν Γ W n} (hψ : ψ.IsSteinLip hν ρ) :
    (ψ.trunc hq).steinLipNorm hν θ ≤ (1 + Real.exp 1) * ψ.steinLipNorm hν ρ := by
  have hM := ψ.steinLipNorm_nonneg hν ρ
  rcases eq_or_lt_of_le hq with rfl | hqn
  · rw [trunc_rfl]
    exact (steinLipNorm_le_nestingConstSameOrder ⟨hθ.1, hθρ⟩ hψ).trans
      (mul_le_mul_of_nonneg_right (nestingConstSameOrder_le_one_add_exp ρ θ Γ) hM)
  · exact (steinLipNorm_trunc_le_nestingConstC1 hqn hθρ hθ hψ).trans
      (mul_le_mul_of_nonneg_right (nestingConstC1_le_one_add_exp ρ θ n q Γ) hM)

end MainNesting

/-! ### Sharpness Examples -/

section SharpnessExamples

private lemma constantBaseRingEquiv_symm_eq_smul (l : ℕ) (r : ℝ) :
    (PiTensorProduct.constantBaseRingEquiv (Fin l) ℝ).symm r =
      r • TensorPower.tprodPow ℝ l (1 : ℝ) := by
  rw [PiTensorProduct.constantBaseRingEquiv_symm, Algebra.algebraMap_eq_smul_one]
  rfl

private lemma tprodPow_zero_eq_gOne (x : ℝ) :
    TensorPower.tprodPow ℝ 0 x = GradedMonoid.GOne.one (A := fun n ↦ ⨂[ℝ]^n ℝ) := by
  rw [TensorPower.tprodPow_def, TensorPower.gOne_def]
  congr 1; exact Subsingleton.elim _ _

private lemma gMul_tprodPow_zero (j : ℕ) (v : ⨂[ℝ]^j ℝ) (y : ℝ) :
    GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n ℝ) v (TensorPower.tprodPow ℝ 0 y) =
      TensorPower.cast ℝ ℝ (add_zero j).symm v := by
  rw [tprodPow_zero_eq_gOne]
  apply (TensorPower.cast ℝ ℝ (add_zero j)).injective
  rw [TensorPower.mul_one, TensorPower.cast_cast, TensorPower.cast_refl, LinearEquiv.refl_apply]

private lemma tprodPow_one_eq_smul (t : ℝ) :
    TensorPower.tprodPow ℝ 1 t = t • TensorPower.tprodPow ℝ 1 (1 : ℝ) := by
  apply (PiTensorProduct.subsingletonEquiv (R := ℝ) (s := fun _ : Fin 1 ↦ ℝ) 0).injective
  simp [TensorPower.tprodPow_def]

private lemma norm_taylorRemainder_one_ofRealCoeffs
    {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n ℝ)} (hν : TensorPower.IsAdmissibleNorm ν)
    {Γ : Set ℝ} (c : Fin 2 → Γ → ℝ) (x y : Γ) :
    ‖(ofRealCoeffs hν c).taylorRemainder hν 1 x y‖ = ‖c 1 y - c 1 x‖ := by
  have heq : (ofRealCoeffs hν c).taylorRemainder hν 1 x y =
      TensorPower.SymmetricCLM.ofRealScalar hν 1 (c 1 y - c 1 x) := by
    ext v
    obtain ⟨r, rfl⟩ := (PiTensorProduct.constantBaseRingEquiv (Fin 1) ℝ).symm.surjective v
    rw [constantBaseRingEquiv_symm_eq_smul, TensorPower.SymmetricCLM.evalTensor_tensor_smul,
      TensorPower.SymmetricCLM.evalTensor_tensor_smul, evalTensor_taylorRemainder, Nat.sub_self,
      Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      gMul_tprodPow_zero, (ofRealCoeffs hν c).evalTensor_deriv_cast (add_zero 1).symm x,
      evalTensor_deriv_ofRealCoeffs hν c (le_refl 1),
      evalTensor_deriv_ofRealCoeffs hν c (le_refl 1),
      TensorPower.SymmetricCLM.evalTensor_ofRealScalar_tprodPow]
    simp [smul_eq_mul]
  rw [heq]
  exact (TensorPower.SymmetricCLM.ofRealScalar hν 1).norm_map _

private lemma norm_taylorRemainder_zero_ofRealCoeffs
    {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n ℝ)} (hν : TensorPower.IsAdmissibleNorm ν)
    {Γ : Set ℝ} (c : Fin 2 → Γ → ℝ) (x y : Γ) :
    ‖(ofRealCoeffs hν c).taylorRemainder hν 0 x y‖ =
      ‖c 0 y - (c 0 x + ((y : ℝ) - (x : ℝ)) * c 1 x)‖ := by
  rw [← norm_evalZero_sub_proposalPoly hν, evalZero_ofRealCoeffs, proposalPoly_def,
    Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Nat.factorial_one]
  rw [tprodPow_zero_eq_gOne, ← tprodPow_zero_eq_gOne (1 : ℝ), tprodPow_one_eq_smul,
    TensorPower.SymmetricCLM.evalTensor_tensor_smul,
    evalTensor_deriv_ofRealCoeffs hν c (Nat.zero_le 1),
    evalTensor_deriv_ofRealCoeffs hν c (le_refl 1)]
  simp [smul_eq_mul]

/-- Sharpness example for the same-order nesting inequality: on `Γ = [-1, 1] ⊂ ℝ`, the `1`-jet
`ψ(x) = (x^2, 2x)` belongs to `Lip(2, Γ, ℝ)` with `‖ψ‖_{Lip(2)} = 2`, belongs to `Lip(3/2, Γ, ℝ)`
with `‖ψ‖_{Lip(3/2)} = 2 * √2`, and attains equality
`‖ψ‖_{Lip(3/2)} = nestingConstSameOrder 2 (3/2) Γ * ‖ψ‖_{Lip(2)}`. -/
theorem nesting_sameOrder_sharp_example :
    let Γ : Set ℝ := Set.Icc (-1) 1
    let hν := TensorPower.isAdmissibleNorm_projectiveSeminorm ℝ
    ∃ ψ : SteinJet (TensorPower.projectiveSeminorm ℝ) Γ ℝ 1,
      ψ.IsSteinLip hν 2 ∧ ψ.IsSteinLip hν (3 / 2 : ℝ) ∧
      ψ.steinLipNorm hν 2 = 2 ∧
      ψ.steinLipNorm hν (3 / 2 : ℝ) = 2 * Real.sqrt 2 ∧
      nestingConstSameOrder 2 (3 / 2 : ℝ) Γ = Real.sqrt 2 ∧
      ψ.steinLipNorm hν (3 / 2 : ℝ) =
        nestingConstSameOrder 2 (3 / 2 : ℝ) Γ * ψ.steinLipNorm hν 2 := by
  intro Γ hν
  let c : Fin 2 → Γ → ℝ
    | ⟨0, _⟩, x => (x : ℝ) ^ 2
    | ⟨1, _⟩, x => 2 * (x : ℝ)
  let ψ : SteinJet (TensorPower.projectiveSeminorm ℝ) Γ ℝ 1 := ofRealCoeffs hν c
  have hdiam : Metric.diam Γ = 2 := by
    rw [Real.diam_Icc (by norm_num : (-1 : ℝ) ≤ 1)]; norm_num
  have hΓ_bdd : Bornology.IsBounded Γ := Metric.isBounded_Icc (-1) 1
  have hconst : nestingConstSameOrder 2 (3 / 2 : ℝ) Γ = Real.sqrt 2 := by
    rw [nestingConstSameOrder_of_isBounded hΓ_bdd, hdiam]
    have hpow : (2 : ℝ) ^ ((2 : ℝ) - 3 / 2) = Real.sqrt 2 := by
      rw [show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    rw [hpow]
    have h1 : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have h2 : Real.sqrt 2 ≤ 1 + Real.exp 1 := by
      have hsq : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      linarith
    rw [min_eq_right h2, max_eq_right h1]
  have hrem0 : ∀ x y : Γ, ‖ψ.taylorRemainder hν 0 x y‖ = ‖(y : ℝ) - (x : ℝ)‖ ^ 2 := fun x y ↦ by
    rw [norm_taylorRemainder_zero_ofRealCoeffs hν c x y]
    have halg : (y : ℝ) ^ 2 - ((x : ℝ) ^ 2 + ((y : ℝ) - (x : ℝ)) * (2 * (x : ℝ))) =
        ((y : ℝ) - (x : ℝ)) ^ 2 := by ring
    change ‖(y : ℝ) ^ 2 - ((x : ℝ) ^ 2 + ((y : ℝ) - (x : ℝ)) * (2 * (x : ℝ)))‖ = _
    rw [halg, norm_pow]
  have hrem1 : ∀ x y : Γ, ‖ψ.taylorRemainder hν 1 x y‖ = 2 * ‖(y : ℝ) - (x : ℝ)‖ := fun x y ↦ by
    rw [norm_taylorRemainder_one_ofRealCoeffs hν c x y]
    change ‖2 * (y : ℝ) - 2 * (x : ℝ)‖ = _
    rw [show 2 * (y : ℝ) - 2 * (x : ℝ) = 2 * ((y : ℝ) - (x : ℝ)) by ring, norm_mul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hwith2 : ψ.IsSteinLipWith hν 2 2 := by
    refine ⟨by norm_num, fun l hl x ↦ ?_, fun l hl x y ↦ ?_⟩
    · have habs : |(x : ℝ)| ≤ 1 := abs_le.mpr x.2
      interval_cases l
      · rw [norm_deriv_ofRealCoeffs hν c (Nat.zero_le 1)]
        change ‖(x : ℝ) ^ 2‖ ≤ 2
        rw [norm_pow, Real.norm_eq_abs]
        have hsq : |(x : ℝ)| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (x : ℝ)]
        linarith
      · rw [norm_deriv_ofRealCoeffs hν c (le_refl 1)]
        change ‖2 * (x : ℝ)‖ ≤ 2
        rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.norm_eq_abs]
        linarith
    · interval_cases l
      · rw [hrem0, Nat.cast_zero, sub_zero, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
        have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
        rw [← h2]
        nlinarith [sq_nonneg ‖(y : ℝ) - (x : ℝ)‖]
      · rw [hrem1, Nat.cast_one, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  have hlip2 : ψ.IsSteinLip hν 2 := ⟨2, hwith2⟩
  have hnorm2 : ψ.steinLipNorm hν 2 = 2 := by
    refine le_antisymm ((steinLipNorm_le_iff hlip2).mpr hwith2) ?_
    have h1 := norm_deriv_le_steinLipNorm hlip2 (le_refl 1) ⟨1, by norm_num [Γ]⟩
    rw [norm_deriv_ofRealCoeffs hν c (le_refl 1)] at h1
    simpa [c] using h1
  have hlip32 : ψ.IsSteinLip hν (3 / 2 : ℝ) :=
    isSteinLip_of_Ioo (n := 1) (by norm_num : (3 / 2 : ℝ) ∈ Set.Ioo ((1 : ℕ) : ℝ) 2) hlip2
  have hnorm32_le : ψ.steinLipNorm hν (3 / 2 : ℝ) ≤ 2 * Real.sqrt 2 := by
    have h := steinLipNorm_le_nestingConstSameOrder (n := 1)
      (by norm_num : (3 / 2 : ℝ) ∈ Set.Ioo ((1 : ℕ) : ℝ) 2) hlip2
    rw [hconst, hnorm2] at h
    linarith
  have hnorm32_ge : 2 * Real.sqrt 2 ≤ ψ.steinLipNorm hν (3 / 2 : ℝ) := by
    let xm : Γ := ⟨-1, by norm_num [Γ]⟩
    let xp : Γ := ⟨1, by norm_num [Γ]⟩
    have h := norm_taylorRemainder_le_steinLipNorm hlip32 (le_refl 1) xm xp
    rw [hrem1 xm xp] at h
    have hd : ‖(xp : ℝ) - (xm : ℝ)‖ = 2 := by
      simp [xp, xm]; norm_num
    rw [hd, Nat.cast_one, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h
    have hsq_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have hnorm32 : ψ.steinLipNorm hν (3 / 2 : ℝ) = 2 * Real.sqrt 2 :=
    le_antisymm hnorm32_le hnorm32_ge
  refine ⟨ψ, hlip2, hlip32, hnorm2, hnorm32, hconst, ?_⟩
  rw [hnorm32, hconst, hnorm2]; ring

/-- Sharpness example for the lower-order nesting inequality: on `Γ = {0, 1} ⊂ ℝ` with `A > 0`,
the `1`-jet with `ψ^{(0)}(0) = -A`, `ψ^{(0)}(1) = A`, and `ψ^{(1)} ≡ A` belongs to `Lip(2, Γ, ℝ)`
with `‖ψ‖_{Lip(2)} = A`, its truncation belongs to `Lip(1, Γ, ℝ)` with `‖ψ_{[0]}‖_{Lip(1)} = 2 * A`,
and attains equality `‖ψ_{[0]}‖_{Lip(1)} = min C₁ C₂ * ‖ψ‖_{Lip(2)}`. -/
theorem nesting_lowerOrder_sharp_example {A : ℝ} (hA : 0 < A) :
    let Γ : Set ℝ := {0, 1}
    let hν := TensorPower.isAdmissibleNorm_projectiveSeminorm ℝ
    ∃ ψ : SteinJet (TensorPower.projectiveSeminorm ℝ) Γ ℝ 1,
      ψ.IsSteinLip hν 2 ∧ (ψ.trunc (Nat.zero_le 1)).IsSteinLip hν 1 ∧
      ψ.steinLipNorm hν 2 = A ∧
      (ψ.trunc (Nat.zero_le 1)).steinLipNorm hν 1 = 2 * A ∧
      nestingConstC1 2 1 1 0 Γ = 2 ∧
      nestingConstC2 2 1 1 0 Γ = 2 ∧
      (ψ.trunc (Nat.zero_le 1)).steinLipNorm hν 1 =
        min (nestingConstC1 2 1 1 0 Γ) (nestingConstC2 2 1 1 0 Γ) * ψ.steinLipNorm hν 2 := by
  classical
  intro Γ hν
  let c : Fin 2 → Γ → ℝ
    | ⟨0, _⟩, x => if (x : ℝ) = 0 then -A else A
    | ⟨1, _⟩, _ => A
  let ψ : SteinJet (TensorPower.projectiveSeminorm ℝ) Γ ℝ 1 := ofRealCoeffs hν c
  have hΓ_bdd : Bornology.IsBounded Γ := Set.Finite.isBounded (by simp [Γ])
  have hdiam : Metric.diam Γ = 1 := by
    refine le_antisymm ?_ ?_
    · refine Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦ ?_
      simp only [Γ, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
    · have h := Metric.dist_le_diam_of_mem hΓ_bdd
        (show (0 : ℝ) ∈ Γ by simp [Γ]) (show (1 : ℝ) ∈ Γ by simp [Γ])
      simpa using h
  have hC1 : nestingConstC1 2 1 1 0 Γ = 2 := by
    rw [nestingConstC1_of_isBounded hΓ_bdd, hdiam]
    simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.sub_zero, Nat.factorial_one,
      Nat.cast_one, div_one, Real.one_rpow]
    have hle : (2 : ℝ) ≤ 1 + Real.exp 1 := by linarith [Real.one_le_exp zero_le_one]
    rw [show (1 : ℝ) + 1 = 2 by norm_num, min_eq_right hle, max_eq_right (by norm_num)]
  have hC2 : nestingConstC2 2 1 1 0 Γ = 2 := by
    rw [nestingConstC2_of_isBounded hΓ_bdd, hdiam]
    simp only [Nat.cast_zero, zero_add, sub_self, Real.rpow_zero, Nat.cast_one, Real.one_rpow,
      Nat.sub_self, pow_zero, mul_one]
    have h1 : (1 : ℝ) ≤ 1 + Real.exp 1 := by linarith [Real.exp_pos 1]
    have h2 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    rw [min_eq_right h1, max_self, one_mul, min_eq_right h2]
    norm_num
  have hwith2 : ψ.IsSteinLipWith hν 2 A := by
    refine ⟨hA.le, fun l hl x ↦ ?_, fun l hl x y ↦ ?_⟩
    · interval_cases l
      · rw [norm_deriv_ofRealCoeffs hν c (Nat.zero_le 1)]
        change ‖if (x : ℝ) = 0 then -A else A‖ ≤ A
        split_ifs <;> simp [Real.norm_eq_abs, abs_of_pos hA]
      · rw [norm_deriv_ofRealCoeffs hν c (le_refl 1)]
        change ‖A‖ ≤ A
        simp [Real.norm_eq_abs, abs_of_pos hA]
    · interval_cases l
      · rw [norm_taylorRemainder_zero_ofRealCoeffs hν c x y, Nat.cast_zero, sub_zero]
        have hx := x.2; have hy := y.2
        simp only [Γ, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1
        · change ‖(if (y : ℝ) = 0 then -A else A) -
            ((if (x : ℝ) = 0 then -A else A) + ((y : ℝ) - (x : ℝ)) * A)‖ ≤ _
          rw [hx0, hy0]; norm_num
        · change ‖(if (y : ℝ) = 0 then -A else A) -
            ((if (x : ℝ) = 0 then -A else A) + ((y : ℝ) - (x : ℝ)) * A)‖ ≤ _
          rw [hx0, hy1]
          have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
          simp only [↓reduceIte, h1, sub_zero, one_mul, show A - (-A + A) = A by ring,
            norm_one, Real.one_rpow, mul_one, Real.norm_eq_abs, abs_of_pos hA, le_refl]
        · change ‖(if (y : ℝ) = 0 then -A else A) -
            ((if (x : ℝ) = 0 then -A else A) + ((y : ℝ) - (x : ℝ)) * A)‖ ≤ _
          rw [hx1, hy0]
          have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
          simp only [↓reduceIte, h1, zero_sub, neg_one_mul, show -A - (A + -A) = -A by ring,
            norm_neg, norm_one, Real.one_rpow, mul_one, Real.norm_eq_abs, abs_of_pos hA, le_refl]
        · change ‖(if (y : ℝ) = 0 then -A else A) -
            ((if (x : ℝ) = 0 then -A else A) + ((y : ℝ) - (x : ℝ)) * A)‖ ≤ _
          rw [hx1, hy1]; norm_num
      · rw [norm_taylorRemainder_one_ofRealCoeffs hν c x y]
        change ‖A - A‖ ≤ _
        rw [sub_self, norm_zero]
        exact mul_nonneg hA.le (Real.rpow_nonneg (norm_nonneg _) _)
  have hlip2 : ψ.IsSteinLip hν 2 := ⟨A, hwith2⟩
  have hnorm2 : ψ.steinLipNorm hν 2 = A := by
    refine le_antisymm ((steinLipNorm_le_iff hlip2).mpr hwith2) ?_
    have h1 := norm_deriv_le_steinLipNorm hlip2 (le_refl 1) ⟨0, by simp [Γ]⟩
    rw [norm_deriv_ofRealCoeffs hν c (le_refl 1)] at h1
    simpa [c, Real.norm_eq_abs, abs_of_pos hA] using h1
  have hlip1 : (ψ.trunc (Nat.zero_le 1)).IsSteinLip hν 1 :=
    isSteinLip_trunc_of_Ioc (n := 1) (q := 0) Nat.zero_lt_one (by norm_num)
      (by norm_num : (1 : ℝ) ∈ Set.Ioc ((0 : ℕ) : ℝ) ((0 : ℕ) + 1)) hlip2
  have hnorm1_le : (ψ.trunc (Nat.zero_le 1)).steinLipNorm hν 1 ≤ 2 * A := by
    have h := steinLipNorm_trunc_le_min_C1_C2 (n := 1) (q := 0) Nat.zero_lt_one
      (by norm_num : ((1 : ℕ) : ℝ) < 2) (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (1 : ℝ) ∈ Set.Ioc ((0 : ℕ) : ℝ) ((0 : ℕ) + 1)) hlip2
    rw [hC1, hC2, min_self, hnorm2] at h
    exact h
  have hnorm1_ge : 2 * A ≤ (ψ.trunc (Nat.zero_le 1)).steinLipNorm hν 1 := by
    let x0 : Γ := ⟨0, by simp [Γ]⟩
    let x1 : Γ := ⟨1, by simp [Γ]⟩
    have h := norm_taylorRemainder_le_steinLipNorm hlip1 (le_refl 0) x0 x1
    rw [← norm_evalZero_sub_proposalPoly hν, evalZero_trunc, proposalPoly_def, Finset.range_one,
      Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      tprodPow_zero_eq_gOne, ← evalZero_def, evalZero_trunc, evalZero_ofRealCoeffs,
      evalZero_ofRealCoeffs] at h
    have hd : ‖(x1 : ℝ) - (x0 : ℝ)‖ = 1 := by simp [x1, x0]
    rw [hd, Nat.cast_zero, sub_zero, Real.one_rpow, mul_one] at h
    have hdiff : c 0 x1 - c 0 x0 = 2 * A := by
      change (if (1 : ℝ) = 0 then -A else A) - (if (0 : ℝ) = 0 then -A else A) = 2 * A
      simp [one_ne_zero]; ring
    rw [hdiff, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 2 * A)] at h
    exact h
  have hnorm1 : (ψ.trunc (Nat.zero_le 1)).steinLipNorm hν 1 = 2 * A :=
    le_antisymm hnorm1_le hnorm1_ge
  refine ⟨ψ, hlip2, hlip1, hnorm2, hnorm1, hC1, hC2, ?_⟩
  rw [hnorm1, hC1, hC2, min_self, hnorm2]

end SharpnessExamples

end SteinJet

end LipschitzNesting

end Papers.arxiv_2404_06849
