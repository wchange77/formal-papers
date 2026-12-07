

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

public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Papers.arxiv_2404_06849.PointwiseEstimates

/-!
# Pointwise Lipschitz Sandwich Theorem and Compact-Set Covering Corollary

This module defines the covering-radius threshold `SteinJet.pointwiseDelta0` and proves the
Pointwise Lipschitz Sandwich Theorem for Stein–Whitney `Lip(γ, S, W)` jets on arbitrary subsets
`S : Set V`, together with its self-cover and zero-jet specializations and its compact-set finite
sampling corollary stated directly via Mathlib's `Metric.coveringNumber` and `Metric.minimalCover`.

Neither completeness of `V` or `W` nor closedness of `S` is required in the cover theorem, and
only `(l : ℝ) < γ` (rather than `γ ∈ (k, k + 1]`) is used.

## Main declarations

- `SteinJet.pointwiseDelta0`: supremum radius
  `sSup { θ : ℝ | 0 < θ ∧ K₀ * θ ^ (γ - l) + ε₀ * exp θ ≤ min K₀ ε }`, with
  `pointwiseDelta0_def`, `pointwiseDelta0_pos`, `pointwiseDelta0_le_one`, `pointwiseDelta0_spec`,
  `pointwiseDelta0_anti`, `pointwiseDelta0_antitone`, and closed-form witness
  `pointwiseDelta0_zero`.
- `SteinJet.pointwise_lipschitz_sandwich`: Pointwise Lipschitz Sandwich Theorem bounding
  `‖ψ.deriv s x - φ.deriv s x‖ ≤ ε` for all `s ≤ l` and `x : S` from `ε₀`-closeness on a
  `pointwiseDelta0`-cover `B ⊆ S`.
- `SteinJet.pointwise_lipschitz_sandwich_self`: self-cover specialization `B = S`.
- `SteinJet.pointwise_lipschitz_sandwich_zero_right`: single-jet specialization with `φ = 0`.
- `SteinJet.pointwise_lipschitz_sandwich_compact`: compact-set corollary yielding finiteness of
  `Metric.coveringNumber δ₀_nn S` and an optimal finite sampling subset `S_fin ⊆ S` of cardinality
  `(Metric.coveringNumber δ₀_nn S).toNat`.
- `SteinJet.pointwise_lipschitz_sandwich_compact_zero_right`: single-jet specialization of the
  compact-set corollary with `φ = 0`.

## Source correspondence

- `main.tex`, Section 3 (lines 1754–1906) and Section 8
  (lines 5411–5521):
  - `\label{lip_k_cover_C0_de0_spec}`, `\label{lip_k_ext_C0_thm_de0_def}`,
    `\label{lip_k_C0_thm_de0_prop}`: `SteinJet.pointwiseDelta0`, `SteinJet.pointwiseDelta0_pos`,
    `SteinJet.pointwiseDelta0_le_one`, `SteinJet.pointwiseDelta0_spec`.
  - `\label{lip_k_point_sand_thm_deltas_rmk}`: `SteinJet.pointwiseDelta0_le_one`,
    `SteinJet.pointwiseDelta0_anti`, `SteinJet.pointwiseDelta0_antitone`.
  - `\label{lip_k_cover_C0_thm}`, `\label{lip_k_cover_C0_conc}`:
    `SteinJet.pointwise_lipschitz_sandwich`.
  - `\label{rmk:trivial_case_B=Sigma_pt_wise}`: `SteinJet.pointwise_lipschitz_sandwich_self`.
  - `\label{pointwise_lip_sand_thm_alt_phrasing_rmk}`:
    `SteinJet.pointwise_lipschitz_sandwich_zero_right`.
- `main.tex`, Section 4 (lines 2300–2384, 2550–2635):
  - `\label{lip_k_finite_subset_C0_corollary}`, `\label{lip_k_finite_subset_C0_corollary_conc}`:
    `SteinJet.pointwise_lipschitz_sandwich_compact`.
  - `\label{rmk:pointwise_corollary_one_func_zero}`:
    `SteinJet.pointwise_lipschitz_sandwich_compact_zero_right`.
-/

@[expose] public section

open scoped NNReal TensorProduct

namespace Papers.arxiv_2404_06849

namespace SteinJet

section PointwiseDelta0

/-- Threshold covering radius
`δ₀ = sSup { θ > 0 | K₀ * θ ^ (γ - l) + ε₀ * exp θ ≤ min K₀ ε }`
appearing in the Pointwise Lipschitz Sandwich Theorem. -/
noncomputable def pointwiseDelta0 (ε ε₀ K₀ γ : ℝ) (l : ℕ) : ℝ :=
  sSup { θ : ℝ | 0 < θ ∧ K₀ * θ ^ (γ - (l : ℝ)) + ε₀ * Real.exp θ ≤ min K₀ ε }

/-- Definitional unfolding of `SteinJet.pointwiseDelta0`. -/
theorem pointwiseDelta0_def (ε ε₀ K₀ γ : ℝ) (l : ℕ) :
    pointwiseDelta0 ε ε₀ K₀ γ l =
      sSup { θ : ℝ | 0 < θ ∧ K₀ * θ ^ (γ - (l : ℝ)) + ε₀ * Real.exp θ ≤ min K₀ ε } := rfl

private lemma pointwiseDelta0_mem_le_one {ε ε₀ K₀ γ : ℝ} {l : ℕ}
    (hε₀_nonneg : 0 ≤ ε₀) (hε₀_lt : ε₀ < min K₀ ε) (hlγ : (l : ℝ) < γ)
    {θ : ℝ} (hθ : 0 < θ ∧ K₀ * θ ^ (γ - (l : ℝ)) + ε₀ * Real.exp θ ≤ min K₀ ε) :
    θ ≤ 1 := by
  have hK₀ : 0 < K₀ := hε₀_nonneg.trans_lt (hε₀_lt.trans_le (min_le_left _ _))
  have hexp : 0 ≤ ε₀ * Real.exp θ := mul_nonneg hε₀_nonneg (Real.exp_pos θ).le
  have hmul : K₀ * θ ^ (γ - (l : ℝ)) ≤ K₀ := by
    linarith [hθ.2, min_le_left K₀ ε]
  have hpow : θ ^ (γ - (l : ℝ)) ≤ 1 := by
    have := (mul_le_iff_le_one_right hK₀).mp hmul
    exact this
  by_contra hgt
  push Not at hgt
  exact absurd (Real.one_lt_rpow hgt (sub_pos.mpr hlγ)) (not_lt.mpr hpow)

private lemma pointwiseDelta0_set_nonempty {ε ε₀ K₀ γ : ℝ} {l : ℕ}
    (hε₀_lt : ε₀ < min K₀ ε) (hlγ : (l : ℝ) < γ) :
    { θ : ℝ | 0 < θ ∧ K₀ * θ ^ (γ - (l : ℝ)) + ε₀ * Real.exp θ ≤ min K₀ ε }.Nonempty := by
  let f : ℝ → ℝ := fun θ ↦ K₀ * θ ^ (γ - (l : ℝ)) + ε₀ * Real.exp θ
  have hf_cont : Continuous f :=
    (continuous_const.mul (Real.continuous_rpow_const (sub_pos.mpr hlγ).le)).add
      (continuous_const.mul Real.continuous_exp)
  have hf0 : f 0 = ε₀ := by
    simp [f, Real.zero_rpow (sub_pos.mpr hlγ).ne']
  have hnhds := (hf_cont.tendsto 0).eventually (Iio_mem_nhds (hf0.symm ▸ hε₀_lt))
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hnhds
  refine ⟨r / 2, half_pos hr_pos, (hr ?_).le⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]
  linarith

private lemma pointwiseDelta0_set_bddAbove {ε ε₀ K₀ γ : ℝ} {l : ℕ}
    (hε₀_nonneg : 0 ≤ ε₀) (hε₀_lt : ε₀ < min K₀ ε) (hlγ : (l : ℝ) < γ) :
    BddAbove { θ : ℝ | 0 < θ ∧ K₀ * θ ^ (γ - (l : ℝ)) + ε₀ * Real.exp θ ≤ min K₀ ε } :=
  ⟨1, fun _ hθ ↦ pointwiseDelta0_mem_le_one hε₀_nonneg hε₀_lt hlγ hθ⟩

/-- Positivity `0 < pointwiseDelta0 ε ε₀ K₀ γ l` whenever `0 ≤ ε₀ < min K₀ ε` and `l < γ`. -/
theorem pointwiseDelta0_pos {ε ε₀ K₀ γ : ℝ} {l : ℕ}
    (hε₀_nonneg : 0 ≤ ε₀) (hε₀_lt : ε₀ < min K₀ ε) (hlγ : (l : ℝ) < γ) :
    0 < pointwiseDelta0 ε ε₀ K₀ γ l := by
  obtain ⟨θ₀, hθ₀⟩ := pointwiseDelta0_set_nonempty hε₀_lt hlγ
  exact hθ₀.1.trans_le (le_csSup (pointwiseDelta0_set_bddAbove hε₀_nonneg hε₀_lt hlγ) hθ₀)

/-- Upper bound `pointwiseDelta0 ε ε₀ K₀ γ l ≤ 1` whenever `0 ≤ ε₀ < min K₀ ε` and `l < γ`. -/
theorem pointwiseDelta0_le_one {ε ε₀ K₀ γ : ℝ} {l : ℕ}
    (hε₀_nonneg : 0 ≤ ε₀) (hε₀_lt : ε₀ < min K₀ ε) (hlγ : (l : ℝ) < γ) :
    pointwiseDelta0 ε ε₀ K₀ γ l ≤ 1 :=
  csSup_le (pointwiseDelta0_set_nonempty hε₀_lt hlγ)
    (fun _ hθ ↦ pointwiseDelta0_mem_le_one hε₀_nonneg hε₀_lt hlγ hθ)

/-- The supremum `δ₀ = pointwiseDelta0 ε ε₀ K₀ γ l` satisfies the defining inequality
`K₀ * δ₀ ^ (γ - l) + ε₀ * exp δ₀ ≤ min K₀ ε`. -/
theorem pointwiseDelta0_spec {ε ε₀ K₀ γ : ℝ} {l : ℕ}
    (hε₀_nonneg : 0 ≤ ε₀) (hε₀_lt : ε₀ < min K₀ ε) (hlγ : (l : ℝ) < γ) :
    K₀ * pointwiseDelta0 ε ε₀ K₀ γ l ^ (γ - (l : ℝ)) +
        ε₀ * Real.exp (pointwiseDelta0 ε ε₀ K₀ γ l) ≤ min K₀ ε := by
  let f : ℝ → ℝ := fun θ ↦ K₀ * θ ^ (γ - (l : ℝ)) + ε₀ * Real.exp θ
  have hf_cont : Continuous f :=
    (continuous_const.mul (Real.continuous_rpow_const (sub_pos.mpr hlγ).le)).add
      (continuous_const.mul Real.continuous_exp)
  have hmem := csSup_mem_closure (pointwiseDelta0_set_nonempty hε₀_lt hlγ)
    (pointwiseDelta0_set_bddAbove hε₀_nonneg hε₀_lt hlγ)
  have hclosed : IsClosed { θ : ℝ | f θ ≤ min K₀ ε } := isClosed_le hf_cont continuous_const
  have hsub : { θ : ℝ | 0 < θ ∧ K₀ * θ ^ (γ - (l : ℝ)) + ε₀ * Real.exp θ ≤ min K₀ ε } ⊆
      { θ : ℝ | f θ ≤ min K₀ ε } := fun _ hθ ↦ hθ.2
  exact (hclosed.closure_subset_iff.mpr hsub) hmem

/-- Pointwise antitonicity of `SteinJet.pointwiseDelta0` in the derivative order `l`: for
`l₁ ≤ l₂ < γ` and `0 ≤ ε₀ < min K₀ ε`,
`pointwiseDelta0 ε ε₀ K₀ γ l₂ ≤ pointwiseDelta0 ε ε₀ K₀ γ l₁`. -/
theorem pointwiseDelta0_anti {ε ε₀ K₀ γ : ℝ} {l₁ l₂ : ℕ}
    (hε₀_nonneg : 0 ≤ ε₀) (hε₀_lt : ε₀ < min K₀ ε) (hl₁₂ : l₁ ≤ l₂) (hl₂γ : (l₂ : ℝ) < γ) :
    pointwiseDelta0 ε ε₀ K₀ γ l₂ ≤ pointwiseDelta0 ε ε₀ K₀ γ l₁ := by
  have hl₁γ : (l₁ : ℝ) < γ := lt_of_le_of_lt (Nat.cast_le.mpr hl₁₂) hl₂γ
  have hK₀ : 0 < K₀ := hε₀_nonneg.trans_lt (hε₀_lt.trans_le (min_le_left _ _))
  refine csSup_le_csSup (pointwiseDelta0_set_bddAbove hε₀_nonneg hε₀_lt hl₁γ)
    (pointwiseDelta0_set_nonempty hε₀_lt hl₂γ) fun θ hθ ↦ ⟨hθ.1, ?_⟩
  have hθ_le_one : θ ≤ 1 := pointwiseDelta0_mem_le_one hε₀_nonneg hε₀_lt hl₂γ hθ
  have hpow : θ ^ (γ - (l₁ : ℝ)) ≤ θ ^ (γ - (l₂ : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge' hθ.1.le hθ_le_one (sub_pos.mpr hl₂γ).le
      (by have : (l₁ : ℝ) ≤ l₂ := Nat.cast_le.mpr hl₁₂; linarith)
  exact (add_le_add (mul_le_mul_of_nonneg_left hpow hK₀.le) le_rfl).trans hθ.2

/-- Antitonicity of `l ↦ pointwiseDelta0 ε ε₀ K₀ γ l` on `Set.Iic k` for `(k : ℝ) < γ` and
`0 ≤ ε₀ < min K₀ ε`. -/
theorem pointwiseDelta0_antitone {ε ε₀ K₀ γ : ℝ} {k : ℕ}
    (hε₀_nonneg : 0 ≤ ε₀) (hε₀_lt : ε₀ < min K₀ ε) (hkγ : (k : ℝ) < γ) :
    AntitoneOn (pointwiseDelta0 ε ε₀ K₀ γ) (Set.Iic k) :=
  fun _ _ _ hl₂ hle ↦
    pointwiseDelta0_anti hε₀_nonneg hε₀_lt hle (lt_of_le_of_lt (Nat.cast_le.mpr hl₂) hkγ)

/-- Closed-form evaluation of `SteinJet.pointwiseDelta0` at `ε₀ = 0`: for `0 < K₀`, `0 < ε`, and
`(l : ℝ) < γ`, `pointwiseDelta0 ε 0 K₀ γ l = (min K₀ ε / K₀) ^ (1 / (γ - l))`. -/
theorem pointwiseDelta0_zero {ε K₀ γ : ℝ} {l : ℕ}
    (hK₀ : 0 < K₀) (hε : 0 < ε) (hlγ : (l : ℝ) < γ) :
    pointwiseDelta0 ε 0 K₀ γ l = (min K₀ ε / K₀) ^ (1 / (γ - (l : ℝ))) := by
  have hp : 0 < γ - (l : ℝ) := sub_pos.mpr hlγ
  have hc : 0 < min K₀ ε / K₀ := div_pos (lt_min hK₀ hε) hK₀
  let θ₀ : ℝ := (min K₀ ε / K₀) ^ (1 / (γ - (l : ℝ)))
  have hθ₀_pos : 0 < θ₀ := Real.rpow_pos_of_pos hc _
  have hθ₀_pow : θ₀ ^ (γ - (l : ℝ)) = min K₀ ε / K₀ := by
    dsimp only [θ₀]
    rw [← Real.rpow_mul hc.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  refine IsGreatest.csSup_eq ⟨⟨hθ₀_pos, ?_⟩, fun θ hθ ↦ ?_⟩
  · rw [zero_mul, add_zero, hθ₀_pow, mul_div_cancel₀ _ hK₀.ne']
  · have hle : θ ^ (γ - (l : ℝ)) ≤ min K₀ ε / K₀ := by
      rw [le_div_iff₀' hK₀]
      linarith [hθ.2]
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hθ.1.le _) hle (one_div_nonneg.mpr hp.le)
    rwa [← Real.rpow_mul hθ.1.le, mul_one_div_cancel hp.ne', Real.rpow_one] at hr

end PointwiseDelta0

section SandwichTheorems

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)}

/-- **Pointwise Lipschitz Sandwich Theorem**: if `ψ, φ ∈ Lip(γ, S, W)` satisfy norm bounds `K₁`,
`K₂` and their derivatives up to order `k` are `ε₀`-close on a `δ₀`-cover `B ⊆ S` where
`δ₀ = pointwiseDelta0 ε ε₀ (K₁ + K₂) γ l`, then `‖ψ.deriv s x - φ.deriv s x‖ ≤ ε` for every
`s ≤ l` and `x : S`. -/
theorem pointwise_lipschitz_sandwich {hν : TensorPower.IsAdmissibleNorm ν}
    {S B : Set V} {k l : ℕ} (hl : l ≤ k)
    {ε ε₀ K₁ K₂ γ : ℝ} (hlγ : (l : ℝ) < γ)
    (hε₀_nonneg : 0 ≤ ε₀) (hε₀_lt : ε₀ < min (K₁ + K₂) ε)
    (hBS : B ⊆ S)
    (hcover : S ⊆ ⋃ x ∈ B, Metric.closedBall x (pointwiseDelta0 ε ε₀ (K₁ + K₂) γ l))
    {ψ φ : SteinJet ν S W k}
    (hψ : ψ.IsSteinLip hν γ) (hφ : φ.IsSteinLip hν γ)
    (hψK : ψ.steinLipNorm hν γ ≤ K₁) (hφK : φ.steinLipNorm hν γ ≤ K₂)
    (hclose : ∀ j ≤ k, ∀ x : S, (x : V) ∈ B → ‖ψ.deriv j x - φ.deriv j x‖ ≤ ε₀) :
    ∀ s ≤ l, ∀ x : S, ‖ψ.deriv s x - φ.deriv s x‖ ≤ ε := by
  let δ₀ : ℝ := pointwiseDelta0 ε ε₀ (K₁ + K₂) γ l
  have hδ₀_pos : 0 < δ₀ := pointwiseDelta0_pos hε₀_nonneg hε₀_lt hlγ
  have hδ₀_le_one : δ₀ ≤ 1 := pointwiseDelta0_le_one hε₀_nonneg hε₀_lt hlγ
  have hδ₀_spec : (K₁ + K₂) * δ₀ ^ (γ - (l : ℝ)) + ε₀ * Real.exp δ₀ ≤ min (K₁ + K₂) ε :=
    pointwiseDelta0_spec hε₀_nonneg hε₀_lt hlγ
  let F : SteinJet ν S W k := ψ - φ
  have hF : F.IsSteinLip hν γ := hψ.sub hφ
  have hFA : F.steinLipNorm hν γ ≤ K₁ + K₂ :=
    (steinLipNorm_sub_le hψ hφ).trans (add_le_add hψK hφK)
  have hK₀ : 0 ≤ K₁ + K₂ := (F.steinLipNorm_nonneg hν γ).trans hFA
  intro s hs x
  obtain ⟨z, hzB, hxz⟩ := Set.mem_iUnion₂.mp (hcover x.2)
  have hdist : dist (x : V) z ≤ δ₀ := Metric.mem_closedBall.mp hxz
  let p : S := ⟨z, hBS hzB⟩
  have hr₀ : ∀ j ≤ k, ‖F.deriv j p‖ ≤ ε₀ := fun j hj ↦ by
    simpa only [F, deriv_sub] using hclose j hj p hzB
  have hsγ : (s : ℝ) ≤ γ := (Nat.cast_le.mpr hs).trans hlγ.le
  have hpow : δ₀ ^ (γ - (s : ℝ)) ≤ δ₀ ^ (γ - (l : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge' hδ₀_pos.le hδ₀_le_one (sub_pos.mpr hlγ).le
      (by have : (s : ℝ) ≤ l := Nat.cast_le.mpr hs; linarith)
  have hbound := norm_deriv_le_exp_of_dist_le hF hFA p hr₀ (hs.trans hl) hsγ hdist
  calc
    ‖ψ.deriv s x - φ.deriv s x‖ = ‖F.deriv s x‖ := by rw [deriv_sub]
    _ ≤ min (K₁ + K₂) ((K₁ + K₂) * δ₀ ^ (γ - (s : ℝ)) + ε₀ * Real.exp δ₀) := hbound
    _ ≤ (K₁ + K₂) * δ₀ ^ (γ - (s : ℝ)) + ε₀ * Real.exp δ₀ := min_le_right _ _
    _ ≤ (K₁ + K₂) * δ₀ ^ (γ - (l : ℝ)) + ε₀ * Real.exp δ₀ :=
        add_le_add (mul_le_mul_of_nonneg_left hpow hK₀) le_rfl
    _ ≤ min (K₁ + K₂) ε := hδ₀_spec
    _ ≤ ε := min_le_right _ _

/-- Trivial self-cover specialization (`B = S`) of `SteinJet.pointwise_lipschitz_sandwich`. -/
theorem pointwise_lipschitz_sandwich_self {hν : TensorPower.IsAdmissibleNorm ν}
    {S : Set V} {k l : ℕ} (hl : l ≤ k)
    {ε ε₀ K₁ K₂ γ : ℝ} (hlγ : (l : ℝ) < γ)
    (hε₀_nonneg : 0 ≤ ε₀) (hε₀_lt : ε₀ < min (K₁ + K₂) ε)
    {ψ φ : SteinJet ν S W k}
    (hψ : ψ.IsSteinLip hν γ) (hφ : φ.IsSteinLip hν γ)
    (hψK : ψ.steinLipNorm hν γ ≤ K₁) (hφK : φ.steinLipNorm hν γ ≤ K₂)
    (hclose : ∀ j ≤ k, ∀ x : S, ‖ψ.deriv j x - φ.deriv j x‖ ≤ ε₀) :
    ∀ s ≤ l, ∀ x : S, ‖ψ.deriv s x - φ.deriv s x‖ ≤ ε :=
  pointwise_lipschitz_sandwich hl hlγ hε₀_nonneg hε₀_lt Set.Subset.rfl
    (fun x hx ↦ Set.mem_iUnion₂.mpr ⟨x, hx,
      Metric.mem_closedBall_self (pointwiseDelta0_pos hε₀_nonneg hε₀_lt hlγ).le⟩)
    hψ hφ hψK hφK (fun j hj x _ ↦ hclose j hj x)

/-- Single-jet (`φ = 0`) specialization of `SteinJet.pointwise_lipschitz_sandwich`. -/
theorem pointwise_lipschitz_sandwich_zero_right {hν : TensorPower.IsAdmissibleNorm ν}
    {S B : Set V} {k l : ℕ} (hl : l ≤ k)
    {ε ε₀ K₁ γ : ℝ} (hlγ : (l : ℝ) < γ)
    (hε₀_nonneg : 0 ≤ ε₀) (hε₀_lt : ε₀ < min K₁ ε)
    (hBS : B ⊆ S)
    (hcover : S ⊆ ⋃ x ∈ B, Metric.closedBall x (pointwiseDelta0 ε ε₀ K₁ γ l))
    {ψ : SteinJet ν S W k} (hψ : ψ.IsSteinLip hν γ) (hψK : ψ.steinLipNorm hν γ ≤ K₁)
    (hclose : ∀ j ≤ k, ∀ x : S, (x : V) ∈ B → ‖ψ.deriv j x‖ ≤ ε₀) :
    ∀ s ≤ l, ∀ x : S, ‖ψ.deriv s x‖ ≤ ε := by
  have h := pointwise_lipschitz_sandwich (φ := (0 : SteinJet ν S W k)) (K₂ := 0)
    hl hlγ hε₀_nonneg (by rwa [add_zero]) hBS (by rwa [add_zero])
    hψ (isSteinLip_zero hν γ) hψK (by rw [steinLipNorm_zero])
    (fun j hj x hx ↦ by simpa only [deriv_zero, sub_zero] using hclose j hj x hx)
  intro s hs x
  simpa only [deriv_zero, sub_zero] using h s hs x

/-- Compact-set finite sampling corollary of `SteinJet.pointwise_lipschitz_sandwich`: for a
compact subset `S : Set V`, the internal `δ₀`-covering number `Metric.coveringNumber δ₀_nn S` is
finite and there exists a finite subset `S_fin ⊆ S` of exact cardinality
`(Metric.coveringNumber δ₀_nn S).toNat` such that `ε₀`-closeness of derivatives up to order `k` on
`S_fin` implies uniform `ε`-closeness of derivatives up to order `l` on all of `S`, simultaneously
for all pairs of `Lip(γ, S, W)` jets with norm bounds `K₁`, `K₂`. -/
theorem pointwise_lipschitz_sandwich_compact {hν : TensorPower.IsAdmissibleNorm ν}
    {S : Set V} (hS : IsCompact S) {k l : ℕ} (hl : l ≤ k)
    {ε ε₀ K₁ K₂ γ : ℝ} (hlγ : (l : ℝ) < γ)
    (hε₀_nonneg : 0 ≤ ε₀) (hε₀_lt : ε₀ < min (K₁ + K₂) ε) :
    let δ₀_nn : ℝ≥0 :=
      ⟨pointwiseDelta0 ε ε₀ (K₁ + K₂) γ l, (pointwiseDelta0_pos hε₀_nonneg hε₀_lt hlγ).le⟩
    Metric.coveringNumber δ₀_nn S ≠ ⊤ ∧
      ∃ S_fin : Finset V,
        (S_fin : Set V) ⊆ S ∧
        S_fin.card = (Metric.coveringNumber δ₀_nn S).toNat ∧
        ∀ (ψ φ : SteinJet ν S W k),
          ψ.IsSteinLip hν γ → φ.IsSteinLip hν γ →
          ψ.steinLipNorm hν γ ≤ K₁ → φ.steinLipNorm hν γ ≤ K₂ →
          (∀ i ≤ k, ∀ z : S, (z : V) ∈ S_fin → ‖ψ.deriv i z - φ.deriv i z‖ ≤ ε₀) →
          ∀ s ≤ l, ∀ x : S, ‖ψ.deriv s x - φ.deriv s x‖ ≤ ε := by
  intro δ₀_nn
  have hδ₀_pos : 0 < pointwiseDelta0 ε ε₀ (K₁ + K₂) γ l :=
    pointwiseDelta0_pos hε₀_nonneg hε₀_lt hlγ
  have hδ₀_ne : δ₀_nn ≠ 0 := by
    intro h0
    have hval : pointwiseDelta0 ε ε₀ (K₁ + K₂) γ l = 0 := congrArg NNReal.toReal h0
    exact hδ₀_pos.ne' hval
  have hcov_ne_top : Metric.coveringNumber δ₀_nn S ≠ ⊤ := by
    obtain ⟨C, hC_sub, hC_fin, hC_cov⟩ := Metric.exists_finite_isCover_of_isCompact hδ₀_ne hS
    have hlt : Metric.coveringNumber δ₀_nn S < ⊤ :=
      (hC_cov.coveringNumber_le_encard hC_sub).trans_lt (Set.encard_lt_top_iff.mpr hC_fin)
    exact hlt.ne
  have hmin_fin : (Metric.minimalCover δ₀_nn S).Finite := Metric.finite_minimalCover
  let S_fin : Finset V := hmin_fin.toFinset
  have hS_coe : (S_fin : Set V) = Metric.minimalCover δ₀_nn S := hmin_fin.coe_toFinset
  have hS_sub : (S_fin : Set V) ⊆ S := hS_coe.symm ▸ Metric.minimalCover_subset
  have hS_card : S_fin.card = (Metric.coveringNumber δ₀_nn S).toNat := by
    rw [← Metric.encard_minimalCover hcov_ne_top, ← hS_coe, Set.encard_coe_eq_coe_finsetCard,
      ENat.toNat_natCast]
  have hS_cover : S ⊆ ⋃ x ∈ (S_fin : Set V),
      Metric.closedBall x (pointwiseDelta0 ε ε₀ (K₁ + K₂) γ l) := by
    rw [hS_coe]
    exact Metric.isCover_iff_subset_iUnion_closedBall.mp (Metric.isCover_minimalCover hcov_ne_top)
  refine ⟨hcov_ne_top, S_fin, hS_sub, hS_card, fun ψ φ hψ hφ hψK hφK hclose ↦ ?_⟩
  exact pointwise_lipschitz_sandwich hl hlγ hε₀_nonneg hε₀_lt hS_sub hS_cover hψ hφ hψK hφK
    (fun j hj x hx ↦ hclose j hj x (Finset.mem_coe.mp hx))

/-- Single-jet (`φ = 0`) specialization of `SteinJet.pointwise_lipschitz_sandwich_compact`. -/
theorem pointwise_lipschitz_sandwich_compact_zero_right {hν : TensorPower.IsAdmissibleNorm ν}
    {S : Set V} (hS : IsCompact S) {k l : ℕ} (hl : l ≤ k)
    {ε ε₀ K₁ γ : ℝ} (hlγ : (l : ℝ) < γ)
    (hε₀_nonneg : 0 ≤ ε₀) (hε₀_lt : ε₀ < min K₁ ε) :
    let δ₀_nn : ℝ≥0 :=
      ⟨pointwiseDelta0 ε ε₀ K₁ γ l, (pointwiseDelta0_pos hε₀_nonneg hε₀_lt hlγ).le⟩
    Metric.coveringNumber δ₀_nn S ≠ ⊤ ∧
      ∃ S_fin : Finset V,
        (S_fin : Set V) ⊆ S ∧
        S_fin.card = (Metric.coveringNumber δ₀_nn S).toNat ∧
        ∀ (ψ : SteinJet ν S W k),
          ψ.IsSteinLip hν γ → ψ.steinLipNorm hν γ ≤ K₁ →
          (∀ i ≤ k, ∀ z : S, (z : V) ∈ S_fin → ‖ψ.deriv i z‖ ≤ ε₀) →
          ∀ s ≤ l, ∀ x : S, ‖ψ.deriv s x‖ ≤ ε := by
  intro δ₀_nn
  have h := pointwise_lipschitz_sandwich_compact (hν := hν) (W := W) (K₂ := 0)
    hS hl hlγ hε₀_nonneg (by rwa [add_zero])
  have hδ : (⟨pointwiseDelta0 ε ε₀ (K₁ + 0) γ l,
      (pointwiseDelta0_pos hε₀_nonneg (by rwa [add_zero]) hlγ).le⟩ : ℝ≥0) = δ₀_nn := by
    ext; simp [δ₀_nn]
  rw [hδ] at h
  obtain ⟨hcov_ne_top, S_fin, hS_sub, hS_card, hS_prop⟩ := h
  refine ⟨hcov_ne_top, S_fin, hS_sub, hS_card, fun ψ hψ hψK hclose s hs x ↦ ?_⟩
  simpa only [deriv_zero, sub_zero] using
    hS_prop ψ 0 hψ (isSteinLip_zero hν γ) hψK (by rw [steinLipNorm_zero])
      (fun i hi z hz ↦ by simpa only [deriv_zero, sub_zero] using hclose i hi z hz) s hs x

end SandwichTheorems

end SteinJet

end Papers.arxiv_2404_06849
