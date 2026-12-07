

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

public import Papers.arxiv_2404_06849.LocalLipschitzBounds

/-!
# Single-Point Lipschitz Sandwich Theorem for Stein–Whitney Jets

This module defines the universal radius threshold `SteinJet.singlePointDelta0` and proves the
Single-Point Lipschitz Sandwich Theorem for Stein–Whitney `Lip(γ, S, W)` jets on arbitrary
subsets `S : Set V`, together with its existential form and its zero-jet specialization (`φ = 0`).

Neither completeness of `V` or `W` nor closedness of `S` is required, and `0 < ε` and
`0 < K₁ + K₂` are deduced directly from `0 ≤ ε₀ < min (K₁ + K₂) ε`; all unused ambient
hypotheses are omitted.

## Main declarations

- `SteinJet.singlePointDelta0`: universal radius threshold `δ₀ = δ₀(ε, ε₀, K₀, γ, η, k, q) ∈ (0, 1]`
  independent of `V`, `W`, `ν`, `S`, `p`, `ψ`, and `φ`, with `singlePointDelta0_def`,
  `singlePointDelta0_pos`, `singlePointDelta0_le_one`, `singlePointDelta0_spec_of_lt`, and
  `singlePointDelta0_spec_of_le`.
- `SteinJet.single_point_lipschitz_sandwich_of_delta0`: explicit-radius form of the Single-Point
  Lipschitz Sandwich Theorem bounding `‖(ψ - φ)_{[q]}‖_{Lip(η, S ∩ closedBall p δ₀, W)} ≤ ε` at
  `δ₀ = singlePointDelta0 ε ε₀ (K₁ + K₂) γ η k q`.
- `SteinJet.single_point_lipschitz_sandwich`: existential quantifier-ordered form of the
  Single-Point Lipschitz Sandwich Theorem.
- `SteinJet.single_point_lipschitz_sandwich_zero_right`: single-jet specialization at `φ = 0`.

## Source correspondence

- `main.tex`, Section 3 (lines 1650–1727) and Section 9
  (lines 5537–6100):
  - `\label{lip_k_ball_estimates_easy_proof_de0_def}`,
    `\label{lip_k_ball_estimates_easy_proof_de0_def_B}`,
    `\label{lip_k_ball_estimates_thm_de0}`: `SteinJet.singlePointDelta0`,
    `SteinJet.singlePointDelta0_pos`, `SteinJet.singlePointDelta0_le_one`,
    `SteinJet.singlePointDelta0_spec_of_lt`, `SteinJet.singlePointDelta0_spec_of_le`.
  - `\label{lip_k_ball_estimates_thm}`, `\label{lip_k_sing_point_cover_thm_conc}`:
    `SteinJet.single_point_lipschitz_sandwich_of_delta0`,
    `SteinJet.single_point_lipschitz_sandwich`.
  - `\label{single_point_lip_sand_thm_alt_phrasing_rmk}`:
    `SteinJet.single_point_lipschitz_sandwich_zero_right`.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2404_06849

namespace SteinJet

section SinglePointDelta0

/-- Universal radius threshold `δ₀ = δ₀(ε, ε₀, K₀, γ, η, k, q)` for the Single-Point Lipschitz
Sandwich Theorem. When `(k : ℝ) < η`, it equals the supremum of `θ ∈ (0, 1]` satisfying the
same-order local Lipschitz bounds; when `η ≤ (k : ℝ)`, it chooses a radius `δ ∈ (0, 1]` bounded by
`localBoundDeltaStar K₀ ε₀ γ k` (when `0 < ε₀`) and satisfying conditions `(A)`–`(E)`. -/
noncomputable def singlePointDelta0 (ε ε₀ K₀ γ η : ℝ) (k q : ℕ) : ℝ :=
  @ite ℝ ((k : ℝ) < η) (Classical.propDecidable _)
    (sSup { θ : ℝ | θ ∈ Set.Ioc (0 : ℝ) 1 ∧
      K₀ * (2 * θ) ^ (γ - η) ≤ min K₀ ε ∧
      K₀ * θ ^ (γ - (k : ℝ)) + ε₀ * Real.exp θ ≤ min K₀ ε })
    (@dite ℝ (∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      (0 < ε₀ → δ ≤ localBoundDeltaStar K₀ ε₀ γ k) ∧
      max (1 + (2 * δ) ^ ((γ - (k : ℝ)) / 2)) (1 + Real.sqrt (2 * δ)) < 2 ∧
      (2 * δ) ^ ((γ - η) / 2 + ((q : ℝ) + 1 - η) / 2) ≤ ε / ((2 : ℝ) ^ (k - q) * K₀) ∧
      (1 + (2 * δ) ^ ((γ - (k : ℝ)) / 2)) * (δ ^ (γ - (k : ℝ)) * K₀ + ε₀ * Real.exp δ) ≤ ε ∧
      (2 : ℝ) ^ (k - q) * (δ ^ (γ - (k : ℝ)) * K₀ + ε₀ * δ * Real.exp δ) +
        (1 + Real.sqrt (2 * δ)) / (1 - 2 * δ) * (ε₀ * Real.exp δ) ≤ ε ∧
      ε₀ * Real.exp δ ≤ (1 - δ) * ε)
      (Classical.propDecidable _)
      (fun h ↦ Classical.choose h)
      (fun _ ↦ 0))

/-- Definitional unfolding of `SteinJet.singlePointDelta0`. -/
theorem singlePointDelta0_def (ε ε₀ K₀ γ η : ℝ) (k q : ℕ) :
    singlePointDelta0 ε ε₀ K₀ γ η k q =
      @ite ℝ ((k : ℝ) < η) (Classical.propDecidable _)
        (sSup { θ : ℝ | θ ∈ Set.Ioc (0 : ℝ) 1 ∧
          K₀ * (2 * θ) ^ (γ - η) ≤ min K₀ ε ∧
          K₀ * θ ^ (γ - (k : ℝ)) + ε₀ * Real.exp θ ≤ min K₀ ε })
        (@dite ℝ (∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
          (0 < ε₀ → δ ≤ localBoundDeltaStar K₀ ε₀ γ k) ∧
          max (1 + (2 * δ) ^ ((γ - (k : ℝ)) / 2)) (1 + Real.sqrt (2 * δ)) < 2 ∧
          (2 * δ) ^ ((γ - η) / 2 + ((q : ℝ) + 1 - η) / 2) ≤ ε / ((2 : ℝ) ^ (k - q) * K₀) ∧
          (1 + (2 * δ) ^ ((γ - (k : ℝ)) / 2)) * (δ ^ (γ - (k : ℝ)) * K₀ + ε₀ * Real.exp δ) ≤ ε ∧
          (2 : ℝ) ^ (k - q) * (δ ^ (γ - (k : ℝ)) * K₀ + ε₀ * δ * Real.exp δ) +
            (1 + Real.sqrt (2 * δ)) / (1 - 2 * δ) * (ε₀ * Real.exp δ) ≤ ε ∧
          ε₀ * Real.exp δ ≤ (1 - δ) * ε)
          (Classical.propDecidable _)
          (fun h ↦ Classical.choose h)
          (fun _ ↦ 0)) := rfl

private lemma singlePointDelta0_case1_nonempty {ε ε₀ K₀ γ η : ℝ} {k : ℕ}
    (hkγ : (k : ℝ) < γ) (hηγ : η < γ) (hε₀_nonneg : 0 ≤ ε₀) (hε₀ : ε₀ < min K₀ ε) :
    { θ : ℝ | θ ∈ Set.Ioc (0 : ℝ) 1 ∧
      K₀ * (2 * θ) ^ (γ - η) ≤ min K₀ ε ∧
      K₀ * θ ^ (γ - (k : ℝ)) + ε₀ * Real.exp θ ≤ min K₀ ε }.Nonempty := by
  have hγη : 0 < γ - η := sub_pos.mpr hηγ
  have hγk : 0 < γ - (k : ℝ) := sub_pos.mpr hkγ
  have hmin_pos : 0 < min K₀ ε := hε₀_nonneg.trans_lt hε₀
  let f₁ : ℝ → ℝ := fun θ ↦ K₀ * (2 * θ) ^ (γ - η)
  let f₂ : ℝ → ℝ := fun θ ↦ K₀ * θ ^ (γ - (k : ℝ)) + ε₀ * Real.exp θ
  have hf₁ : ContinuousAt f₁ 0 :=
    (continuous_const.mul ((Real.continuous_rpow_const hγη.le).comp
      (continuous_const.mul continuous_id))).continuousAt
  have hf₂ : ContinuousAt f₂ 0 :=
    ((continuous_const.mul (Real.continuous_rpow_const hγk.le)).add
      (continuous_const.mul Real.continuous_exp)).continuousAt
  have hf₁_0 : f₁ 0 < min K₀ ε := by
    simpa only [f₁, mul_zero, Real.zero_rpow hγη.ne', mul_zero] using hmin_pos
  have hf₂_0 : f₂ 0 < min K₀ ε := by
    simpa only [f₂, Real.zero_rpow hγk.ne', mul_zero, zero_add, Real.exp_zero, mul_one] using hε₀
  have hev : ∀ᶠ θ in nhds (0 : ℝ), f₁ θ < min K₀ ε ∧ f₂ θ < min K₀ ε :=
    (hf₁.eventually (Iio_mem_nhds hf₁_0)).and (hf₂.eventually (Iio_mem_nhds hf₂_0))
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
  let θ₀ : ℝ := min 1 (r / 2)
  have hθ₀_pos : 0 < θ₀ := lt_min zero_lt_one (half_pos hr_pos)
  have hdist : dist θ₀ 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hθ₀_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos)
  obtain ⟨h1, h2⟩ := hr hdist
  exact ⟨θ₀, ⟨hθ₀_pos, min_le_left _ _⟩, h1.le, h2.le⟩

private lemma singlePointDelta0_case1_bddAbove {ε ε₀ K₀ γ η : ℝ} {k : ℕ} :
    BddAbove { θ : ℝ | θ ∈ Set.Ioc (0 : ℝ) 1 ∧
      K₀ * (2 * θ) ^ (γ - η) ≤ min K₀ ε ∧
      K₀ * θ ^ (γ - (k : ℝ)) + ε₀ * Real.exp θ ≤ min K₀ ε } :=
  ⟨1, fun _ hθ ↦ hθ.1.2⟩

private lemma singlePointDelta0_case2_exists {ε ε₀ K₀ γ η : ℝ} {k q : ℕ}
    (hkγ : (k : ℝ) < γ) (hη_le : η ≤ (q : ℝ) + 1) (hηγ : η < γ)
    (hε₀_nonneg : 0 ≤ ε₀) (hε₀ : ε₀ < min K₀ ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      (0 < ε₀ → δ ≤ localBoundDeltaStar K₀ ε₀ γ k) ∧
      max (1 + (2 * δ) ^ ((γ - (k : ℝ)) / 2)) (1 + Real.sqrt (2 * δ)) < 2 ∧
      (2 * δ) ^ ((γ - η) / 2 + ((q : ℝ) + 1 - η) / 2) ≤ ε / ((2 : ℝ) ^ (k - q) * K₀) ∧
      (1 + (2 * δ) ^ ((γ - (k : ℝ)) / 2)) * (δ ^ (γ - (k : ℝ)) * K₀ + ε₀ * Real.exp δ) ≤ ε ∧
      (2 : ℝ) ^ (k - q) * (δ ^ (γ - (k : ℝ)) * K₀ + ε₀ * δ * Real.exp δ) +
        (1 + Real.sqrt (2 * δ)) / (1 - 2 * δ) * (ε₀ * Real.exp δ) ≤ ε ∧
      ε₀ * Real.exp δ ≤ (1 - δ) * ε := by
  have hK₀ : 0 < K₀ := hε₀_nonneg.trans_lt (hε₀.trans_le (min_le_left _ _))
  have hε : 0 < ε := hε₀_nonneg.trans_lt (hε₀.trans_le (min_le_right _ _))
  have hε₀_lt_ε : ε₀ < ε := hε₀.trans_le (min_le_right _ _)
  have hγk : 0 < γ - (k : ℝ) := sub_pos.mpr hkγ
  have hhalf : 0 < (γ - (k : ℝ)) / 2 := half_pos hγk
  have hexpB : 0 < (γ - η) / 2 + ((q : ℝ) + 1 - η) / 2 := by linarith
  have hc_sqrt : ContinuousAt (fun δ : ℝ ↦ Real.sqrt (2 * δ)) 0 :=
    (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousAt
  have hc_rpow : ContinuousAt (fun δ : ℝ ↦ δ ^ (γ - (k : ℝ))) 0 :=
    (Real.continuous_rpow_const hγk.le).continuousAt
  have hc_rpow2 : ContinuousAt (fun δ : ℝ ↦ (2 * δ) ^ ((γ - (k : ℝ)) / 2)) 0 :=
    ((Real.continuous_rpow_const hhalf.le).comp (continuous_const.mul continuous_id)).continuousAt
  have hc_rpowB : ContinuousAt (fun δ : ℝ ↦ (2 * δ) ^ ((γ - η) / 2 + ((q : ℝ) + 1 - η) / 2)) 0 :=
    ((Real.continuous_rpow_const hexpB.le).comp (continuous_const.mul continuous_id)).continuousAt
  have hc_exp : ContinuousAt Real.exp 0 := Real.continuous_exp.continuousAt
  let gA : ℝ → ℝ := fun δ ↦ max (1 + (2 * δ) ^ ((γ - (k : ℝ)) / 2)) (1 + Real.sqrt (2 * δ))
  let gB : ℝ → ℝ := fun δ ↦ (2 * δ) ^ ((γ - η) / 2 + ((q : ℝ) + 1 - η) / 2)
  let gC : ℝ → ℝ := fun δ ↦
    (1 + (2 * δ) ^ ((γ - (k : ℝ)) / 2)) * (δ ^ (γ - (k : ℝ)) * K₀ + ε₀ * Real.exp δ)
  let gD : ℝ → ℝ := fun δ ↦
    (2 : ℝ) ^ (k - q) * (δ ^ (γ - (k : ℝ)) * K₀ + ε₀ * δ * Real.exp δ) +
      (1 + Real.sqrt (2 * δ)) / (1 - 2 * δ) * (ε₀ * Real.exp δ)
  let gE : ℝ → ℝ := fun δ ↦ ε₀ * Real.exp δ - (1 - δ) * ε
  have hgA_cont : ContinuousAt gA 0 :=
    (continuousAt_const.add hc_rpow2).max (continuousAt_const.add hc_sqrt)
  have hgC_cont : ContinuousAt gC 0 :=
    (continuousAt_const.add hc_rpow2).mul
      ((hc_rpow.mul continuousAt_const).add (continuousAt_const.mul hc_exp))
  have hgD_cont : ContinuousAt gD 0 := by
    have hc_den : ContinuousAt (fun δ : ℝ ↦ 1 - 2 * δ) 0 :=
      continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
    have hc_frac : ContinuousAt (fun δ : ℝ ↦ (1 + Real.sqrt (2 * δ)) / (1 - 2 * δ)) 0 :=
      (continuousAt_const.add hc_sqrt).div hc_den (by norm_num)
    exact (continuousAt_const.mul ((hc_rpow.mul continuousAt_const).add
      ((continuousAt_const.mul continuousAt_id).mul hc_exp))).add
      (hc_frac.mul (continuousAt_const.mul hc_exp))
  have hgE_cont : ContinuousAt gE 0 :=
    (continuousAt_const.mul hc_exp).sub
      ((continuousAt_const.sub continuousAt_id).mul continuousAt_const)
  have hgA_0 : gA 0 < 2 := by simp [gA, Real.zero_rpow hhalf.ne']
  have hgB_0 : gB 0 < ε / ((2 : ℝ) ^ (k - q) * K₀) := by
    simp only [gB, mul_zero, Real.zero_rpow hexpB.ne']
    exact div_pos hε (mul_pos (by positivity) hK₀)
  have hgC_0 : gC 0 < ε := by
    simp only [gC, mul_zero, Real.zero_rpow hhalf.ne', add_zero, Real.zero_rpow hγk.ne', zero_mul,
      zero_add, Real.exp_zero, mul_one, one_mul]
    exact hε₀_lt_ε
  have hgD_0 : gD 0 < ε := by
    simp only [gD, Real.zero_rpow hγk.ne', zero_mul, mul_zero, add_zero, zero_add, Real.sqrt_zero,
      sub_zero, div_one, Real.exp_zero, mul_one, one_mul]
    exact hε₀_lt_ε
  have hgE_0 : gE 0 < 0 := by
    simp only [gE, Real.exp_zero, mul_one, sub_zero, one_mul]
    linarith
  have hev : ∀ᶠ δ in nhds (0 : ℝ),
      gA δ < 2 ∧ gB δ < ε / ((2 : ℝ) ^ (k - q) * K₀) ∧ gC δ < ε ∧ gD δ < ε ∧ gE δ < 0 :=
    (hgA_cont.eventually (Iio_mem_nhds hgA_0)).and
      ((hc_rpowB.eventually (Iio_mem_nhds hgB_0)).and
        ((hgC_cont.eventually (Iio_mem_nhds hgC_0)).and
          ((hgD_cont.eventually (Iio_mem_nhds hgD_0)).and
            (hgE_cont.eventually (Iio_mem_nhds hgE_0)))))
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
  let δ_cap : ℝ := if 0 < ε₀ then min 1 (localBoundDeltaStar K₀ ε₀ γ k) else 1
  have hδ_cap_pos : 0 < δ_cap := by
    dsimp only [δ_cap]
    split_ifs with hε₀_pos
    · exact lt_min zero_lt_one
        (localBoundDeltaStar_pos hε₀_pos (hε₀.trans_le (min_le_left _ _)) hkγ)
    · exact zero_lt_one
  have hδ_cap_le_one : δ_cap ≤ 1 := by
    dsimp only [δ_cap]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  let δ : ℝ := min δ_cap (r / 2)
  have hδ_pos : 0 < δ := lt_min hδ_cap_pos (half_pos hr_pos)
  have hdist : dist δ 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos)
  obtain ⟨hA, hB, hC, hD, hE⟩ := hr hdist
  refine ⟨δ, hδ_pos, (min_le_left _ _).trans hδ_cap_le_one, fun hε₀_pos ↦ ?_,
    hA, hB.le, hC.le, hD.le, sub_nonpos.mp hE.le⟩
  have hcap : δ_cap = min 1 (localBoundDeltaStar K₀ ε₀ γ k) := ite_eq_left hε₀_pos
  exact (min_le_left _ _).trans (hcap ▸ min_le_right _ _)

/-- Positivity `0 < singlePointDelta0 ε ε₀ K₀ γ η k q` whenever `k < γ`, `η ≤ q + 1`, `η < γ`,
and `0 ≤ ε₀ < min K₀ ε`. -/
theorem singlePointDelta0_pos {ε ε₀ K₀ γ η : ℝ} {k q : ℕ}
    (hkγ : (k : ℝ) < γ) (hη_le : η ≤ (q : ℝ) + 1) (hηγ : η < γ)
    (hε₀_nonneg : 0 ≤ ε₀) (hε₀ : ε₀ < min K₀ ε) :
    0 < singlePointDelta0 ε ε₀ K₀ γ η k q := by
  by_cases hkη : (k : ℝ) < η
  · rw [singlePointDelta0_def, ite_eq_left hkη]
    obtain ⟨θ₀, hθ₀⟩ := singlePointDelta0_case1_nonempty hkγ hηγ hε₀_nonneg hε₀
    exact hθ₀.1.1.trans_le (le_csSup singlePointDelta0_case1_bddAbove hθ₀)
  · rw [singlePointDelta0_def, ite_eq_right hkη]
    have hex := singlePointDelta0_case2_exists hkγ hη_le hηγ hε₀_nonneg hε₀
    rw [dite_eq_left hex]
    exact (Classical.choose_spec hex).1

/-- Upper bound `singlePointDelta0 ε ε₀ K₀ γ η k q ≤ 1` whenever `k < γ`, `η ≤ q + 1`, `η < γ`,
and `0 ≤ ε₀ < min K₀ ε`. -/
theorem singlePointDelta0_le_one {ε ε₀ K₀ γ η : ℝ} {k q : ℕ}
    (hkγ : (k : ℝ) < γ) (hη_le : η ≤ (q : ℝ) + 1) (hηγ : η < γ)
    (hε₀_nonneg : 0 ≤ ε₀) (hε₀ : ε₀ < min K₀ ε) :
    singlePointDelta0 ε ε₀ K₀ γ η k q ≤ 1 := by
  by_cases hkη : (k : ℝ) < η
  · rw [singlePointDelta0_def, ite_eq_left hkη]
    exact csSup_le (singlePointDelta0_case1_nonempty hkγ hηγ hε₀_nonneg hε₀) fun _ hθ ↦ hθ.1.2
  · rw [singlePointDelta0_def, ite_eq_right hkη]
    have hex := singlePointDelta0_case2_exists hkγ hη_le hηγ hε₀_nonneg hε₀
    rw [dite_eq_left hex]
    exact (Classical.choose_spec hex).2.1

/-- Same-order specification of `SteinJet.singlePointDelta0`: when `(k : ℝ) < η < γ` and
`0 ≤ ε₀ < min K₀ ε`, `δ₀ = singlePointDelta0 ε ε₀ K₀ γ η k q` satisfies conditions `(I)` and
`(II)`. -/
theorem singlePointDelta0_spec_of_lt {ε ε₀ K₀ γ η : ℝ} {k q : ℕ}
    (hkγ : (k : ℝ) < γ) (hηγ : η < γ) (hε₀_nonneg : 0 ≤ ε₀) (hε₀ : ε₀ < min K₀ ε)
    (hkη : (k : ℝ) < η) :
    let δ₀ : ℝ := singlePointDelta0 ε ε₀ K₀ γ η k q
    K₀ * (2 * δ₀) ^ (γ - η) ≤ min K₀ ε ∧
      K₀ * δ₀ ^ (γ - (k : ℝ)) + ε₀ * Real.exp δ₀ ≤ min K₀ ε := by
  intro δ₀
  have hδ₀ : δ₀ = sSup { θ : ℝ | θ ∈ Set.Ioc (0 : ℝ) 1 ∧
      K₀ * (2 * θ) ^ (γ - η) ≤ min K₀ ε ∧
      K₀ * θ ^ (γ - (k : ℝ)) + ε₀ * Real.exp θ ≤ min K₀ ε } := by
    dsimp only [δ₀]; rw [singlePointDelta0_def, ite_eq_left hkη]
  rw [hδ₀]
  have hγη : 0 < γ - η := sub_pos.mpr hηγ
  have hγk : 0 < γ - (k : ℝ) := sub_pos.mpr hkγ
  let f₁ : ℝ → ℝ := fun θ ↦ K₀ * (2 * θ) ^ (γ - η)
  let f₂ : ℝ → ℝ := fun θ ↦ K₀ * θ ^ (γ - (k : ℝ)) + ε₀ * Real.exp θ
  have hf₁ : Continuous f₁ :=
    continuous_const.mul ((Real.continuous_rpow_const hγη.le).comp
      (continuous_const.mul continuous_id))
  have hf₂ : Continuous f₂ :=
    (continuous_const.mul (Real.continuous_rpow_const hγk.le)).add
      (continuous_const.mul Real.continuous_exp)
  have hmem := csSup_mem_closure (singlePointDelta0_case1_nonempty hkγ hηγ hε₀_nonneg hε₀)
    singlePointDelta0_case1_bddAbove
  have hclosed : IsClosed { θ : ℝ | f₁ θ ≤ min K₀ ε ∧ f₂ θ ≤ min K₀ ε } :=
    (isClosed_le hf₁ continuous_const).inter (isClosed_le hf₂ continuous_const)
  have hsub : { θ : ℝ | θ ∈ Set.Ioc (0 : ℝ) 1 ∧
      K₀ * (2 * θ) ^ (γ - η) ≤ min K₀ ε ∧
      K₀ * θ ^ (γ - (k : ℝ)) + ε₀ * Real.exp θ ≤ min K₀ ε } ⊆
      { θ : ℝ | f₁ θ ≤ min K₀ ε ∧ f₂ θ ≤ min K₀ ε } := fun _ hθ ↦ hθ.2
  exact (hclosed.closure_subset_iff.mpr hsub) hmem

/-- Lower-order specification of `SteinJet.singlePointDelta0`: when `η ≤ (k : ℝ)`, `k < γ`,
`η ≤ q + 1`, `η < γ`, and `0 ≤ ε₀ < min K₀ ε`, `δ₀ = singlePointDelta0 ε ε₀ K₀ γ η k q` satisfies
`0 < ε₀ → δ₀ ≤ localBoundDeltaStar K₀ ε₀ γ k` and conditions `(A)`–`(E)`. -/
theorem singlePointDelta0_spec_of_le {ε ε₀ K₀ γ η : ℝ} {k q : ℕ}
    (hkγ : (k : ℝ) < γ) (hη_le : η ≤ (q : ℝ) + 1) (hηγ : η < γ)
    (hε₀_nonneg : 0 ≤ ε₀) (hε₀ : ε₀ < min K₀ ε) (hηk : η ≤ (k : ℝ)) :
    let δ₀ : ℝ := singlePointDelta0 ε ε₀ K₀ γ η k q
    (0 < ε₀ → δ₀ ≤ localBoundDeltaStar K₀ ε₀ γ k) ∧
      max (1 + (2 * δ₀) ^ ((γ - (k : ℝ)) / 2)) (1 + Real.sqrt (2 * δ₀)) < 2 ∧
      (2 * δ₀) ^ ((γ - η) / 2 + ((q : ℝ) + 1 - η) / 2) ≤ ε / ((2 : ℝ) ^ (k - q) * K₀) ∧
      (1 + (2 * δ₀) ^ ((γ - (k : ℝ)) / 2)) * (δ₀ ^ (γ - (k : ℝ)) * K₀ + ε₀ * Real.exp δ₀) ≤ ε ∧
      (2 : ℝ) ^ (k - q) * (δ₀ ^ (γ - (k : ℝ)) * K₀ + ε₀ * δ₀ * Real.exp δ₀) +
        (1 + Real.sqrt (2 * δ₀)) / (1 - 2 * δ₀) * (ε₀ * Real.exp δ₀) ≤ ε ∧
      ε₀ * Real.exp δ₀ ≤ (1 - δ₀) * ε := by
  intro δ₀
  have hnot : ¬ (k : ℝ) < η := not_lt.mpr hηk
  have hex := singlePointDelta0_case2_exists hkγ hη_le hηγ hε₀_nonneg hε₀
  have hδ₀ : δ₀ = Classical.choose hex := by
    dsimp only [δ₀]; rw [singlePointDelta0_def, ite_eq_right hnot, dite_eq_left hex]
  rw [hδ₀]
  exact (Classical.choose_spec hex).2.2

end SinglePointDelta0

section SinglePointSandwich

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)}

/-- **Single-Point Lipschitz Sandwich Theorem (explicit-radius form)**: for `γ ∈ (k, k + 1]`,
`η ∈ (q, q + 1]`, `η < γ`, and `0 ≤ ε₀ < min (K₁ + K₂) ε`, let
`δ₀ = singlePointDelta0 ε ε₀ (K₁ + K₂) γ η k q`. For any `p : S` and `ψ, φ ∈ Lip(γ, S, W)` with
norms bounded by `K₁` and `K₂` whose derivatives up to order `k` are `ε₀`-close at `p`, the
truncated difference `(ψ - φ)_{[q]}` belongs to `Lip(η, S ∩ closedBall p δ₀, W)` with norm at
most `ε`. -/
theorem single_point_lipschitz_sandwich_of_delta0
    {hν : TensorPower.IsAdmissibleNorm ν}
    {S : Set V} {k q : ℕ} {ε ε₀ K₁ K₂ γ η : ℝ}
    (hγ : γ ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1))
    (hη : η ∈ Set.Ioc (q : ℝ) ((q : ℝ) + 1))
    (hηγ : η < γ)
    (hε₀_nonneg : 0 ≤ ε₀) (hε₀ : ε₀ < min (K₁ + K₂) ε)
    (p : S) {ψ φ : SteinJet ν S W k}
    (hψ : ψ.IsSteinLip hν γ) (hφ : φ.IsSteinLip hν γ)
    (hψK : ψ.steinLipNorm hν γ ≤ K₁) (hφK : φ.steinLipNorm hν γ ≤ K₂)
    (hclose : ∀ l ≤ k, ‖ψ.deriv l p - φ.deriv l p‖ ≤ ε₀) :
    let hqk : q ≤ k :=
      Nat.lt_succ_iff.mp (Nat.cast_lt.mp
        ((hη.1.trans (hηγ.trans_le hγ.2)).trans_eq (Nat.cast_succ k).symm))
    let hsub : S ∩ Metric.closedBall (p : V)
        (singlePointDelta0 ε ε₀ (K₁ + K₂) γ η k q) ⊆ S := Set.inter_subset_left
    (((ψ - φ).trunc hqk).restrict hsub).IsSteinLip hν η ∧
      (((ψ - φ).trunc hqk).restrict hsub).steinLipNorm hν η ≤ ε := by
  intro hqk hsub
  let K₀ : ℝ := K₁ + K₂
  let δ₀ : ℝ := singlePointDelta0 ε ε₀ K₀ γ η k q
  have hK₀_pos : 0 < K₀ := hε₀_nonneg.trans_lt (hε₀.trans_le (min_le_left _ _))
  have hδ₀_pos : 0 < δ₀ := singlePointDelta0_pos hγ.1 hη.2 hηγ hε₀_nonneg hε₀
  have hδ₀_le_one : δ₀ ≤ 1 := singlePointDelta0_le_one hγ.1 hη.2 hηγ hε₀_nonneg hε₀
  let F : SteinJet ν S W k := ψ - φ
  have hF : F.IsSteinLip hν γ := hψ.sub hφ
  have hFK : F.steinLipNorm hν γ ≤ K₀ :=
    (steinLipNorm_sub_le hψ hφ).trans (add_le_add hψK hφK)
  have hFp : ∀ l ≤ k, ‖F.deriv l p‖ ≤ ε₀ := fun l hl ↦ by
    simpa only [F, deriv_sub] using hclose l hl
  by_cases hkη : (k : ℝ) < η
  · have hq_eq : q = k := by
      have hk_le_q : k ≤ q := by
        have hlt : (k : ℝ) < ((q + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_succ]; exact hkη.trans_le hη.2
        exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)
      exact le_antisymm hqk hk_le_q
    subst hq_eq
    have hη_Ioo : η ∈ Set.Ioo (q : ℝ) γ := ⟨hkη, hηγ⟩
    obtain ⟨hI, hII⟩ := singlePointDelta0_spec_of_lt (q := q) hγ.1 hηγ hε₀_nonneg hε₀ hkη
    rw [trunc_rfl]
    refine ⟨isSteinLip_restrict_closedBall hη_Ioo hF (p : V) δ₀, ?_⟩
    have hbound := steinLipNorm_restrict_closedBall_le hη_Ioo hF hFK p hFp ⟨hδ₀_pos.le, hδ₀_le_one⟩
    refine hbound.trans (max_le ?_ ?_)
    · rw [mul_comm]
      exact hI.trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (hII.trans (min_le_right _ _))
  · have hηk : η ≤ (k : ℝ) := not_lt.mp hkη
    have hqk_lt : q < k := Nat.cast_lt.mp (hη.1.trans_le hηk)
    rw [restrict_trunc]
    refine ⟨isSteinLip_trunc_restrict_closedBall_of_le hqk_lt hγ.1 hη hF (p : V) δ₀, ?_⟩
    obtain ⟨hδ_star, hA, hB, hC, hD, _⟩ :=
      singlePointDelta0_spec_of_le hγ.1 hη.2 hηγ hε₀_nonneg hε₀ hηk
    have hpow_lt : (2 * δ₀) ^ ((γ - (k : ℝ)) / 2) < 1 := by
      have := (le_max_left _ _).trans_lt hA; linarith
    have hsqrt_lt : Real.sqrt (2 * δ₀) < 1 := by
      have := (le_max_right _ _).trans_lt hA; linarith
    have h2δ₀_lt : 2 * δ₀ < 1 := by
      have hsq : (Real.sqrt (2 * δ₀)) ^ 2 < 1 ^ 2 := by nlinarith [Real.sqrt_nonneg (2 * δ₀)]
      rwa [Real.sq_sqrt (by linarith), one_pow] at hsq
    have hfac_prod :
        (1 + (2 * δ₀) ^ ((γ - (k : ℝ)) / 2)) * (1 + Real.sqrt (2 * δ₀)) ^ (k - (q + 1)) ≤
          (2 : ℝ) ^ (k - q) := by
      have h1 : 1 + (2 * δ₀) ^ ((γ - (k : ℝ)) / 2) ≤ 2 := by linarith
      have h2 : (1 + Real.sqrt (2 * δ₀)) ^ (k - (q + 1)) ≤ (2 : ℝ) ^ (k - (q + 1)) :=
        pow_le_pow_left₀ (by linarith [Real.sqrt_nonneg (2 * δ₀)]) (by linarith) _
      have hexp : k - (q + 1) + 1 = k - q := by omega
      calc
        (1 + (2 * δ₀) ^ ((γ - (k : ℝ)) / 2)) * (1 + Real.sqrt (2 * δ₀)) ^ (k - (q + 1))
          ≤ 2 * (2 : ℝ) ^ (k - (q + 1)) := by
            have hnonneg : 0 ≤ (1 + Real.sqrt (2 * δ₀)) ^ (k - (q + 1)) :=
              pow_nonneg (by linarith [Real.sqrt_nonneg (2 * δ₀)]) _
            nlinarith
        _ = (2 : ℝ) ^ (k - (q + 1) + 1) := by rw [pow_succ]; ring
        _ = (2 : ℝ) ^ (k - q) := by rw [hexp]
    rcases eq_or_lt_of_le hε₀_nonneg with hε₀_eq | hε₀_pos
    · have hz0 : ∀ j ≤ k, F.deriv j p = 0 := fun j hj ↦ by
        have hnorm : ‖F.deriv j p‖ = 0 := le_antisymm (hε₀_eq ▸ hFp j hj) (norm_nonneg _)
        ext v
        have hv := (F.deriv j p).norm_evalTensor_le v
        rw [hnorm, zero_mul] at hv
        rw [TensorPower.SymmetricCLM.evalTensor_zero]
        exact norm_eq_zero.mp (le_antisymm hv (norm_nonneg _))
      have hbound := steinLipNorm_trunc_restrict_closedBall_le_of_zero hqk_lt hγ.1 hη hF hFK p hz0
        ⟨hδ₀_pos.le, hδ₀_le_one⟩
      refine hbound.trans ?_
      have hpow_nonneg : 0 ≤ (2 * δ₀) ^ ((γ - η) / 2 + ((q : ℝ) + 1 - η) / 2) :=
        Real.rpow_nonneg (by linarith) _
      have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ (k - q) * K₀ := mul_pos (by positivity) hK₀_pos
      calc
        (1 + (2 * δ₀) ^ ((γ - (k : ℝ)) / 2)) * (1 + Real.sqrt (2 * δ₀)) ^ (k - (q + 1)) *
            (2 * δ₀) ^ ((γ - η) / 2 + ((q : ℝ) + 1 - η) / 2) * K₀
          ≤ (2 : ℝ) ^ (k - q) * (2 * δ₀) ^ ((γ - η) / 2 + ((q : ℝ) + 1 - η) / 2) * K₀ := by
            gcongr
        _ ≤ (2 : ℝ) ^ (k - q) * (ε / ((2 : ℝ) ^ (k - q) * K₀)) * K₀ := by
            gcongr
        _ = ε := by field_simp [h2K_pos.ne']
    · have hbound := steinLipNorm_trunc_restrict_closedBall_le_calE hqk_lt hε₀_pos
        (hε₀.trans_le (min_le_left _ _)) hγ hη hF hFK p hFp ⟨hδ₀_pos.le, hδ_star hε₀_pos⟩
      dsimp only at hbound
      set E : ℝ := localBoundCalE K₀ ε₀ γ k q δ₀
      have hE_nonneg : 0 ≤ E := localBoundCalE_nonneg γ k q hK₀_pos.le hε₀_pos.le hδ₀_pos.le
      have hE_le : E ≤ ε := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hqk_lt) with hkq | hkq
        · have hsub0 : k - (q + 1) = 0 := by omega
          have hkq_cast : ((q : ℝ) + 1) = (k : ℝ) := by exact_mod_cast hkq
          simp only [E, localBoundCalE_def, hsub0, pow_zero, mul_one, localBoundGeom_zero, add_zero,
            hkq_cast]
          exact hC
        · dsimp only [E]
          rw [localBoundCalE_def]
          have hpos_diff : 1 ≤ k - (q + 1) := by omega
          have hrpow_le : δ₀ ^ (γ - ((q : ℝ) + 1)) ≤ δ₀ ^ (γ - (k : ℝ)) := by
            have hq1_le_k : (q : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkq.le
            exact Real.rpow_le_rpow_of_exponent_ge' hδ₀_pos.le hδ₀_le_one (sub_pos.mpr hγ.1).le
              (by linarith)
          have hpow_le : δ₀ ^ (k - (q + 1)) ≤ δ₀ := by
            simpa only [pow_one] using pow_le_pow_of_le_one hδ₀_pos.le hδ₀_le_one hpos_diff
          have hfirst :
              (1 + (2 * δ₀) ^ ((γ - (k : ℝ)) / 2)) * (1 + Real.sqrt (2 * δ₀)) ^ (k - (q + 1)) *
                  (δ₀ ^ (γ - ((q : ℝ) + 1)) * K₀ + ε₀ * δ₀ ^ (k - (q + 1)) * Real.exp δ₀) ≤
                (2 : ℝ) ^ (k - q) * (δ₀ ^ (γ - (k : ℝ)) * K₀ + ε₀ * δ₀ * Real.exp δ₀) := by
            have hinner :
                δ₀ ^ (γ - ((q : ℝ) + 1)) * K₀ + ε₀ * δ₀ ^ (k - (q + 1)) * Real.exp δ₀ ≤
                  δ₀ ^ (γ - (k : ℝ)) * K₀ + ε₀ * δ₀ * Real.exp δ₀ := by
              have := Real.exp_pos δ₀
              gcongr
            have hinner_nonneg :
                0 ≤ δ₀ ^ (γ - ((q : ℝ) + 1)) * K₀ + ε₀ * δ₀ ^ (k - (q + 1)) * Real.exp δ₀ :=
              add_nonneg (mul_nonneg (Real.rpow_nonneg hδ₀_pos.le _) hK₀_pos.le)
                (mul_nonneg (mul_nonneg hε₀_pos.le (pow_nonneg hδ₀_pos.le _)) (Real.exp_pos δ₀).le)
            exact mul_le_mul hfac_prod hinner hinner_nonneg (by positivity)
          have hsecond :
              localBoundGeom ε₀ δ₀ (k - (q + 1)) ≤
                (1 + Real.sqrt (2 * δ₀)) / (1 - 2 * δ₀) * (ε₀ * Real.exp δ₀) := by
            have hgeom := localBoundGeom_le_geom hε₀_pos.le hδ₀_pos.le h2δ₀_lt (k - (q + 1))
            have hfrac_le : (1 - (2 * δ₀) ^ (k - (q + 1))) / (1 - 2 * δ₀) ≤ 1 / (1 - 2 * δ₀) := by
              have hpow_nn : 0 ≤ (2 * δ₀) ^ (k - (q + 1)) := pow_nonneg (by linarith) _
              exact div_le_div_of_nonneg_right (by linarith) (by linarith)
            have hfac_nn : 0 ≤ (1 + Real.sqrt (2 * δ₀)) * ε₀ * Real.exp δ₀ :=
              mul_nonneg (mul_nonneg (by linarith [Real.sqrt_nonneg (2 * δ₀)]) hε₀_pos.le)
                (Real.exp_pos δ₀).le
            refine hgeom.trans ((mul_le_mul_of_nonneg_left hfrac_le hfac_nn).trans_eq ?_)
            ring
          exact (add_le_add hfirst hsecond).trans hD
      refine hbound.trans (max_le ?_ ((min_le_left _ _).trans hE_le))
      have hpow_le_one : (2 * δ₀) ^ ((q : ℝ) + 1 - η) ≤ 1 :=
        Real.rpow_le_one (by linarith) h2δ₀_lt.le (sub_nonneg.mpr hη.2)
      calc
        (2 * δ₀) ^ ((q : ℝ) + 1 - η) * E ≤ 1 * E := mul_le_mul_of_nonneg_right hpow_le_one hE_nonneg
        _ = E := one_mul E
        _ ≤ ε := hE_le

/-- **Single-Point Lipschitz Sandwich Theorem (existential form)**: for `γ ∈ (k, k + 1]`,
`η ∈ (q, q + 1]`, `η < γ`, and `0 ≤ ε₀ < min (K₁ + K₂) ε`, there exists a universal radius
`δ₀ > 0` such that for any subset `S : Set V`, any basepoint `p : S`, and any `ψ, φ ∈ Lip(γ, S, W)`
with norms bounded by `K₁`, `K₂` whose derivatives up to order `k` are `ε₀`-close at `p`, the
truncated difference `(ψ - φ)_{[q]}` belongs to `Lip(η, S ∩ closedBall p δ₀, W)` with norm at
most `ε`. -/
theorem single_point_lipschitz_sandwich
    {hν : TensorPower.IsAdmissibleNorm ν}
    {k q : ℕ} {ε ε₀ K₁ K₂ γ η : ℝ}
    (hγ : γ ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1))
    (hη : η ∈ Set.Ioc (q : ℝ) ((q : ℝ) + 1))
    (hηγ : η < γ)
    (hε₀_nonneg : 0 ≤ ε₀) (hε₀ : ε₀ < min (K₁ + K₂) ε) :
    ∃ δ₀ > 0, ∀ (S : Set V) (p : S) (ψ φ : SteinJet ν S W k),
      ψ.IsSteinLip hν γ → φ.IsSteinLip hν γ →
      ψ.steinLipNorm hν γ ≤ K₁ → φ.steinLipNorm hν γ ≤ K₂ →
      (∀ l ≤ k, ‖ψ.deriv l p - φ.deriv l p‖ ≤ ε₀) →
      let hqk : q ≤ k :=
        Nat.lt_succ_iff.mp (Nat.cast_lt.mp
          ((hη.1.trans (hηγ.trans_le hγ.2)).trans_eq (Nat.cast_succ k).symm))
      let hsub : S ∩ Metric.closedBall (p : V) δ₀ ⊆ S := Set.inter_subset_left
      (((ψ - φ).trunc hqk).restrict hsub).IsSteinLip hν η ∧
        (((ψ - φ).trunc hqk).restrict hsub).steinLipNorm hν η ≤ ε :=
  ⟨singlePointDelta0 ε ε₀ (K₁ + K₂) γ η k q,
    singlePointDelta0_pos hγ.1 hη.2 hηγ hε₀_nonneg hε₀,
    fun _ p _ _ hψ hφ hψK hφK hclose ↦
      single_point_lipschitz_sandwich_of_delta0 hγ hη hηγ hε₀_nonneg hε₀ p hψ hφ hψK hφK hclose⟩

/-- Single-jet specialization (`φ = 0`) of `SteinJet.single_point_lipschitz_sandwich_of_delta0`. -/
theorem single_point_lipschitz_sandwich_zero_right
    {hν : TensorPower.IsAdmissibleNorm ν}
    {S : Set V} {k q : ℕ} {ε ε₀ K₁ γ η : ℝ}
    (hγ : γ ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1))
    (hη : η ∈ Set.Ioc (q : ℝ) ((q : ℝ) + 1))
    (hηγ : η < γ)
    (hε₀_nonneg : 0 ≤ ε₀) (hε₀ : ε₀ < min K₁ ε)
    (p : S) {ψ : SteinJet ν S W k}
    (hψ : ψ.IsSteinLip hν γ) (hψK : ψ.steinLipNorm hν γ ≤ K₁)
    (hclose : ∀ l ≤ k, ‖ψ.deriv l p‖ ≤ ε₀) :
    let hqk : q ≤ k :=
      Nat.lt_succ_iff.mp (Nat.cast_lt.mp
        ((hη.1.trans (hηγ.trans_le hγ.2)).trans_eq (Nat.cast_succ k).symm))
    let hsub : S ∩ Metric.closedBall (p : V)
        (singlePointDelta0 ε ε₀ K₁ γ η k q) ⊆ S := Set.inter_subset_left
    ((ψ.trunc hqk).restrict hsub).IsSteinLip hν η ∧
      ((ψ.trunc hqk).restrict hsub).steinLipNorm hν η ≤ ε := by
  have h := single_point_lipschitz_sandwich_of_delta0 (φ := (0 : SteinJet ν S W k)) (K₂ := 0)
    hγ hη hηγ hε₀_nonneg (by rwa [add_zero]) p hψ (isSteinLip_zero hν γ) hψK
    (by rw [steinLipNorm_zero]) (fun l hl ↦ by simpa only [deriv_zero, sub_zero] using hclose l hl)
  dsimp only at h ⊢
  rwa [add_zero, sub_zero] at h

end SinglePointSandwich

end SteinJet

end Papers.arxiv_2404_06849
