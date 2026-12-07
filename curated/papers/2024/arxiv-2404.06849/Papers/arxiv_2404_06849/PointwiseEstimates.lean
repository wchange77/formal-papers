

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
# Pointwise Growth Estimates and Local Lipschitz Bounds I for Stein–Whitney Jets

This module establishes pointwise Taylor-remainder and derivative growth bounds for Stein–Whitney
`Lip(ρ, Γ, W)` jets relative to a basepoint, and derives the first local `Lip(θ, Ω, W)` norm bound
on intersections `Ω = Γ ∩ Metric.closedBall z δ` for exponents `θ ∈ (n, ρ)` and radii `δ ∈ [0, 1]`.

Neither result requires completeness of `V` or `W`, nor closedness of `Γ`, nor `ρ ≤ n + 1`; all
unused ambient hypotheses are omitted.

## Main declarations

- `SteinJet.growthTailSum`: tail polynomial `∑ j ∈ Finset.Icc (q + 1 - l) (n - l), d ^ j / j!`,
  with `growthTailSum_def`, `growthTailSum_self`, `growthTailSum_nonneg`, and
  `growthTailSum_eq_sum_Ico`.
- `SteinJet.norm_taylorRemainder_le_dist_add`: remainder splitting bound
  `‖F.taylorRemainder hν l x y‖ ≤ A * (dist x p + dist y p) ^ (ρ - θ) * ‖y - x‖ ^ (θ - l)`.
- `SteinJet.norm_deriv_le_growth_bound`: pointwise derivative bound relative to a basepoint `p : Γ`
  where `‖F.deriv s p‖ ≤ r₀` for all `s ≤ q`.
- `SteinJet.norm_deriv_le_exp_of_dist_le`: exponential specialization of
  `norm_deriv_le_growth_bound` at `q = n` for points within distance `δ` of `p`.
- `SteinJet.isSteinLip_restrict_closedBall`, `SteinJet.isSteinLipWith_restrict_closedBall`,
  `SteinJet.steinLipNorm_restrict_closedBall_le`: local `Lip(θ, Γ ∩ closedBall z δ, W)` regularity
  and norm bound for `θ ∈ Set.Ioo (n : ℝ) ρ` and `δ ∈ Set.Icc 0 1`.

## Source correspondence

- `main.tex`, Section 7 (lines 4093–4445):
  - `\label{lip_k_growth_rate_C0_S_def}`: `SteinJet.growthTailSum`, `SteinJet.growthTailSum_self`.
  - `\label{lip_k_growth_rates_lemma}`, `\label{lip_k_growth_rate_remainder_conc}`:
    `SteinJet.norm_taylorRemainder_le_dist_add`.
  - `\label{lip_k_growth_rates_lemma}`, `\label{lip_k_growth_rate_conc}`:
    `SteinJet.norm_deriv_le_growth_bound`.
  - `\label{lip_k_lip_norm_ball_bound_lemma}`, `\label{lip_k_lip_norm_ball_bound_lemma_conc}`:
    `SteinJet.isSteinLip_restrict_closedBall`, `SteinJet.isSteinLipWith_restrict_closedBall`,
    `SteinJet.steinLipNorm_restrict_closedBall_le`.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2404_06849

namespace SteinJet

section GrowthTailSum

/-- Tail sum `∑_{j = q + 1 - l}^{n - l} d ^ j / j!` appearing in pointwise derivative growth
estimates for a jet of order `n` whose derivatives up to order `q` are controlled at a basepoint.
For `l ≤ n` and `q = n`, the summation interval is empty and the sum equals `0`. -/
noncomputable def growthTailSum (n q l : ℕ) (d : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc (q + 1 - l) (n - l), d ^ j / (j.factorial : ℝ)

/-- Definitional unfolding of `SteinJet.growthTailSum`. -/
theorem growthTailSum_def (n q l : ℕ) (d : ℝ) :
    growthTailSum n q l d =
      ∑ j ∈ Finset.Icc (q + 1 - l) (n - l), d ^ j / (j.factorial : ℝ) := rfl

@[simp, grind =]
theorem growthTailSum_self {n l : ℕ} (hl : l ≤ n) (d : ℝ) :
    growthTailSum n n l d = 0 := by
  rw [growthTailSum_def, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Nonnegativity of `SteinJet.growthTailSum` for `0 ≤ d`. -/
theorem growthTailSum_nonneg (n q l : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ growthTailSum n q l d :=
  Finset.sum_nonneg fun j _ ↦ div_nonneg (pow_nonneg hd j) (Nat.cast_nonneg _)

/-- Rewriting `SteinJet.growthTailSum` as a half-open interval sum when `l ≤ q`. -/
theorem growthTailSum_eq_sum_Ico (n : ℕ) {q l : ℕ} (hl : l ≤ q) (d : ℝ) :
    growthTailSum n q l d =
      ∑ j ∈ Finset.Ico (q - l + 1) (n - l + 1), d ^ j / (j.factorial : ℝ) := by
  rw [growthTailSum_def]
  congr 1; ext j
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  omega

end GrowthTailSum

section PointwiseEstimates

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {Γ : Set V} {n : ℕ}

/-- Pointwise remainder estimate splitting `‖y - x‖ ^ (ρ - l)` at an intermediate exponent
`θ ∈ Set.Ioo (n : ℝ) ρ` and bounding `‖y - x‖ ^ (ρ - θ)` via the triangle inequality through `p`.
-/
theorem norm_taylorRemainder_le_dist_add {hν : TensorPower.IsAdmissibleNorm ν}
    {ρ θ A : ℝ} (hθ : θ ∈ Set.Ioo (n : ℝ) ρ)
    {F : SteinJet ν Γ W n} (hF : F.IsSteinLip hν ρ)
    (hFA : F.steinLipNorm hν ρ ≤ A) (p : V) {l : ℕ} (hl : l ≤ n) (x y : Γ) :
    ‖F.taylorRemainder hν l x y‖ ≤
      A * (dist (x : V) p + dist (y : V) p) ^ (ρ - θ) * ‖(y : V) - (x : V)‖ ^ (θ - (l : ℝ)) := by
  have hA : 0 ≤ A := (F.steinLipNorm_nonneg hν ρ).trans hFA
  have hρθ : 0 < ρ - θ := sub_pos.mpr hθ.2
  have hθl : 0 < θ - (l : ℝ) := sub_pos.mpr (lt_of_le_of_lt (Nat.cast_le.mpr hl) hθ.1)
  have hsplit : ‖(y : V) - (x : V)‖ ^ (ρ - (l : ℝ)) =
      ‖(y : V) - (x : V)‖ ^ (ρ - θ) * ‖(y : V) - (x : V)‖ ^ (θ - (l : ℝ)) := by
    by_cases hxy : ‖(y : V) - (x : V)‖ = 0
    · rw [hxy, Real.zero_rpow (by linarith), Real.zero_rpow hρθ.ne', zero_mul]
    · rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy))]
      congr 1; ring
  have htri : ‖(y : V) - (x : V)‖ ≤ dist (x : V) p + dist (y : V) p := by
    rw [← dist_eq_norm, dist_comm (x : V) p, add_comm]
    exact dist_triangle (y : V) p (x : V)
  calc
    ‖F.taylorRemainder hν l x y‖
      ≤ F.steinLipNorm hν ρ * ‖(y : V) - (x : V)‖ ^ (ρ - (l : ℝ)) :=
        norm_taylorRemainder_le_steinLipNorm hF hl x y
    _ ≤ A * ‖(y : V) - (x : V)‖ ^ (ρ - (l : ℝ)) :=
        mul_le_mul_of_nonneg_right hFA (Real.rpow_nonneg (norm_nonneg _) _)
    _ = A * ‖(y : V) - (x : V)‖ ^ (ρ - θ) * ‖(y : V) - (x : V)‖ ^ (θ - (l : ℝ)) := by
        rw [hsplit, mul_assoc]
    _ ≤ A * (dist (x : V) p + dist (y : V) p) ^ (ρ - θ) *
          ‖(y : V) - (x : V)‖ ^ (θ - (l : ℝ)) := by
        have hpow := Real.rpow_le_rpow (norm_nonneg _) htri hρθ.le
        have hnonneg : 0 ≤ ‖(y : V) - (x : V)‖ ^ (θ - (l : ℝ)) :=
          Real.rpow_nonneg (norm_nonneg _) _
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hA) hnonneg

/-- Pointwise derivative growth bound for a `Lip(ρ, Γ, W)` jet `F` at `x : Γ`, controlled by the
global `Lip(ρ, Γ, W)` bound `A` and local derivative bounds `‖F.deriv s p‖ ≤ r₀` for `s ≤ q` at a
basepoint `p : Γ`. -/
theorem norm_deriv_le_growth_bound {hν : TensorPower.IsAdmissibleNorm ν}
    {ρ A r₀ : ℝ} {F : SteinJet ν Γ W n} (hF : F.IsSteinLip hν ρ)
    (hFA : F.steinLipNorm hν ρ ≤ A) (p : Γ) {q : ℕ} (hq : q ≤ n)
    (hr₀ : ∀ s ≤ q, ‖F.deriv s p‖ ≤ r₀) {l : ℕ} (hl : l ≤ q) (x : Γ) :
    ‖F.deriv l x‖ ≤
      min A (A * (dist (x : V) (p : V) ^ (ρ - (l : ℝ)) +
          growthTailSum n q l (dist (x : V) (p : V))) +
        r₀ * ∑ j ∈ Finset.range (q - l + 1),
          dist (x : V) (p : V) ^ j / (j.factorial : ℝ)) := by
  have hl_n : l ≤ n := hl.trans hq
  have hA : 0 ≤ A := (F.steinLipNorm_nonneg hν ρ).trans hFA
  have hr₀_nonneg : 0 ≤ r₀ := (norm_nonneg (F.deriv 0 p)).trans (hr₀ 0 (Nat.zero_le q))
  refine le_min ((norm_deriv_le_steinLipNorm hF hl_n x).trans hFA) ?_
  let d : ℝ := dist (x : V) (p : V)
  have hd : 0 ≤ d := dist_nonneg
  let M : ℝ := A * (d ^ (ρ - (l : ℝ)) + growthTailSum n q l d) +
    r₀ * ∑ j ∈ Finset.range (q - l + 1), d ^ j / (j.factorial : ℝ)
  have hM : 0 ≤ M := by
    refine add_nonneg (mul_nonneg hA (add_nonneg (Real.rpow_nonneg hd _)
      (growthTailSum_nonneg n q l hd))) (mul_nonneg hr₀_nonneg ?_)
    exact Finset.sum_nonneg fun j _ ↦ div_nonneg (pow_nonneg hd j) (Nat.cast_nonneg _)
  refine (TensorPower.SymmetricCLM.norm_le_iff (F.deriv l x) hM).mpr fun v ↦ ?_
  have hdecomp : (F.deriv l x).evalTensor v =
      (F.taylorRemainder hν l p x).evalTensor v +
        ∑ s ∈ Finset.range (n - l + 1), ((s.factorial : ℝ)⁻¹) •
          (F.deriv (l + s) p).evalTensor
            (GradedMonoid.GMul.mul (A := fun m ↦ ⨂[ℝ]^m V) v
              (TensorPower.tprodPow ℝ s ((x : V) - (p : V)))) := by
    rw [evalTensor_taylorRemainder]; abel
  have hterm (s : ℕ) :
      ‖((s.factorial : ℝ)⁻¹) • (F.deriv (l + s) p).evalTensor
          (GradedMonoid.GMul.mul (A := fun m ↦ ⨂[ℝ]^m V) v
            (TensorPower.tprodPow ℝ s ((x : V) - (p : V))))‖ ≤
        ‖F.deriv (l + s) p‖ * (d ^ s / (s.factorial : ℝ)) * ν l v := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hle := (F.deriv (l + s) p).norm_evalTensor_le
      (GradedMonoid.GMul.mul (A := fun m ↦ ⨂[ℝ]^m V) v
        (TensorPower.tprodPow ℝ s ((x : V) - (p : V))))
    rw [hν.mul_eq, hν.tprodPow_eq, ← dist_eq_norm] at hle
    calc
      (s.factorial : ℝ)⁻¹ * ‖(F.deriv (l + s) p).evalTensor _‖
        ≤ (s.factorial : ℝ)⁻¹ * (‖F.deriv (l + s) p‖ * (ν l v * d ^ s)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ‖F.deriv (l + s) p‖ * (d ^ s / (s.factorial : ℝ)) * ν l v := by
          rw [div_eq_mul_inv]; ring
  have hrem : ‖(F.taylorRemainder hν l p x).evalTensor v‖ ≤ A * d ^ (ρ - (l : ℝ)) * ν l v := by
    calc
      ‖(F.taylorRemainder hν l p x).evalTensor v‖
        ≤ ‖F.taylorRemainder hν l p x‖ * ν l v := (F.taylorRemainder hν l p x).norm_evalTensor_le v
      _ ≤ (F.steinLipNorm hν ρ * ‖(x : V) - (p : V)‖ ^ (ρ - (l : ℝ))) * ν l v :=
          mul_le_mul_of_nonneg_right (norm_taylorRemainder_le_steinLipNorm hF hl_n p x)
            (apply_nonneg (ν l) v)
      _ ≤ (A * d ^ (ρ - (l : ℝ))) * ν l v := by
          rw [← dist_eq_norm]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hFA (Real.rpow_nonneg hd _)) (apply_nonneg (ν l) v)
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun s ↦ ‖F.deriv (l + s) p‖ * (d ^ s / (s.factorial : ℝ)) * ν l v)
    (show q - l + 1 ≤ n - l + 1 by omega)
  have hhead :
      ∑ s ∈ Finset.range (q - l + 1),
          ‖F.deriv (l + s) p‖ * (d ^ s / (s.factorial : ℝ)) * ν l v ≤
        r₀ * (∑ s ∈ Finset.range (q - l + 1), d ^ s / (s.factorial : ℝ)) * ν l v := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hls : l + s ≤ q := by have := Finset.mem_range.mp hs; omega
    have hcoeff : 0 ≤ d ^ s / (s.factorial : ℝ) := div_nonneg (pow_nonneg hd s) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hr₀ (l + s) hls) hcoeff)
      (apply_nonneg (ν l) v)
  have htail :
      ∑ s ∈ Finset.Ico (q - l + 1) (n - l + 1),
          ‖F.deriv (l + s) p‖ * (d ^ s / (s.factorial : ℝ)) * ν l v ≤
        A * growthTailSum n q l d * ν l v := by
    rw [growthTailSum_eq_sum_Ico n hl, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hls : l + s ≤ n := by have := (Finset.mem_Ico.mp hs).2; omega
    have hcoeff : 0 ≤ d ^ s / (s.factorial : ℝ) := div_nonneg (pow_nonneg hd s) (Nat.cast_nonneg _)
    have hleA : ‖F.deriv (l + s) p‖ ≤ A := (norm_deriv_le_steinLipNorm hF hls p).trans hFA
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hleA hcoeff) (apply_nonneg (ν l) v)
  rw [hdecomp]
  calc
    ‖(F.taylorRemainder hν l p x).evalTensor v +
        ∑ s ∈ Finset.range (n - l + 1), ((s.factorial : ℝ)⁻¹) •
          (F.deriv (l + s) p).evalTensor
            (GradedMonoid.GMul.mul (A := fun m ↦ ⨂[ℝ]^m V) v
              (TensorPower.tprodPow ℝ s ((x : V) - (p : V))))‖
      ≤ ‖(F.taylorRemainder hν l p x).evalTensor v‖ +
          ∑ s ∈ Finset.range (n - l + 1),
            ‖((s.factorial : ℝ)⁻¹) • (F.deriv (l + s) p).evalTensor
              (GradedMonoid.GMul.mul (A := fun m ↦ ⨂[ℝ]^m V) v
                (TensorPower.tprodPow ℝ s ((x : V) - (p : V))))‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ A * d ^ (ρ - (l : ℝ)) * ν l v +
          ∑ s ∈ Finset.range (n - l + 1),
            ‖F.deriv (l + s) p‖ * (d ^ s / (s.factorial : ℝ)) * ν l v :=
        add_le_add hrem (Finset.sum_le_sum fun s _ ↦ hterm s)
    _ ≤ A * d ^ (ρ - (l : ℝ)) * ν l v +
          (r₀ * (∑ s ∈ Finset.range (q - l + 1), d ^ s / (s.factorial : ℝ)) * ν l v +
            A * growthTailSum n q l d * ν l v) := by
        rw [← hsplit]; exact add_le_add le_rfl (add_le_add hhead htail)
    _ = M * ν l v := by dsimp only [M]; ring

/-- Exponential specialization of `SteinJet.norm_deriv_le_growth_bound` at `q = n` for points `x`
within distance `δ` of a basepoint `p : Γ`. -/
theorem norm_deriv_le_exp_of_dist_le {hν : TensorPower.IsAdmissibleNorm ν}
    {ρ A r₀ δ : ℝ} {F : SteinJet ν Γ W n} (hF : F.IsSteinLip hν ρ)
    (hFA : F.steinLipNorm hν ρ ≤ A) (p : Γ)
    (hr₀ : ∀ j ≤ n, ‖F.deriv j p‖ ≤ r₀) {l : ℕ} (hl : l ≤ n) (hlρ : (l : ℝ) ≤ ρ)
    {x : Γ} (hdist : dist (x : V) (p : V) ≤ δ) :
    ‖F.deriv l x‖ ≤ min A (A * δ ^ (ρ - (l : ℝ)) + r₀ * Real.exp δ) := by
  have hA : 0 ≤ A := (F.steinLipNorm_nonneg hν ρ).trans hFA
  have hr₀_nonneg : 0 ≤ r₀ := (norm_nonneg (F.deriv 0 p)).trans (hr₀ 0 (Nat.zero_le n))
  have hδ : 0 ≤ δ := dist_nonneg.trans hdist
  have hbase := norm_deriv_le_growth_bound hF hFA p le_rfl hr₀ hl x
  rw [growthTailSum_self hl, add_zero] at hbase
  refine hbase.trans (min_le_min le_rfl (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hdist (sub_nonneg.mpr hlρ)) hA
  · refine mul_le_mul_of_nonneg_left ?_ hr₀_nonneg
    calc
      ∑ j ∈ Finset.range (n - l + 1), dist (x : V) (p : V) ^ j / (j.factorial : ℝ)
        ≤ ∑ j ∈ Finset.range (n - l + 1), δ ^ j / (j.factorial : ℝ) :=
          Finset.sum_le_sum fun j _ ↦
            div_le_div_of_nonneg_right (pow_le_pow_left₀ dist_nonneg hdist j) (Nat.cast_nonneg _)
      _ ≤ Real.exp δ := Real.sum_le_exp_of_nonneg hδ (n - l + 1)

/-- Local Lipschitz regularity on `Γ ∩ Metric.closedBall z δ` at any lower exponent
`θ ∈ Set.Ioo (n : ℝ) ρ`. -/
theorem isSteinLip_restrict_closedBall {hν : TensorPower.IsAdmissibleNorm ν}
    {ρ θ : ℝ} (hθ : θ ∈ Set.Ioo (n : ℝ) ρ)
    {F : SteinJet ν Γ W n} (hF : F.IsSteinLip hν ρ) (z : V) (δ : ℝ) :
    (F.restrict (Set.inter_subset_left (s := Γ) (t := Metric.closedBall z δ))).IsSteinLip hν θ := by
  rw [isSteinLip_iff]
  by_cases hδ : 0 ≤ δ
  · let A : ℝ := F.steinLipNorm hν ρ
    have hA : 0 ≤ A := F.steinLipNorm_nonneg hν ρ
    refine ⟨max A ((2 * δ) ^ (ρ - θ) * A), (isSteinLipWith_iff ..).mpr ⟨le_max_of_le_left hA,
      fun l hl x ↦ ?_, fun l hl x y ↦ ?_⟩⟩
    · rw [deriv_restrict]
      exact (norm_deriv_le_steinLipNorm hF hl ⟨x.1, x.2.1⟩).trans (le_max_left _ _)
    · rw [taylorRemainder_restrict]
      have hx : dist (x : V) z ≤ δ := Metric.mem_closedBall.mp x.2.2
      have hy : dist (y : V) z ≤ δ := Metric.mem_closedBall.mp y.2.2
      have hpow : (dist (x : V) z + dist (y : V) z) ^ (ρ - θ) ≤ (2 * δ) ^ (ρ - θ) :=
        Real.rpow_le_rpow (add_nonneg dist_nonneg dist_nonneg) (by linarith) (sub_pos.mpr hθ.2).le
      calc
        ‖F.taylorRemainder hν l ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩‖
          ≤ A * (dist (x : V) z + dist (y : V) z) ^ (ρ - θ) *
              ‖(y : V) - (x : V)‖ ^ (θ - (l : ℝ)) :=
            norm_taylorRemainder_le_dist_add hθ hF le_rfl z hl ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩
        _ ≤ ((2 * δ) ^ (ρ - θ) * A) * ‖(y : V) - (x : V)‖ ^ (θ - (l : ℝ)) := by
            rw [mul_comm ((2 * δ) ^ (ρ - θ)) A]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hA)
              (Real.rpow_nonneg (norm_nonneg _) _)
        _ ≤ max A ((2 * δ) ^ (ρ - θ) * A) * ‖(y : V) - (x : V)‖ ^ (θ - (l : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)
  · refine ⟨0, (isSteinLipWith_iff ..).mpr ⟨le_rfl, fun _ _ x ↦ ?_, fun _ _ x _ ↦ ?_⟩⟩
    · exact absurd (dist_nonneg.trans (Metric.mem_closedBall.mp x.2.2)) hδ
    · exact absurd (dist_nonneg.trans (Metric.mem_closedBall.mp x.2.2)) hδ

/-- Local `IsSteinLipWith` bound on `Γ ∩ Metric.closedBall (z : V) δ` for `θ ∈ Set.Ioo (n : ℝ) ρ`
and `δ ∈ Set.Icc (0 : ℝ) 1`. -/
theorem isSteinLipWith_restrict_closedBall {hν : TensorPower.IsAdmissibleNorm ν}
    {ρ θ A r₀ δ : ℝ} (hθ : θ ∈ Set.Ioo (n : ℝ) ρ)
    {F : SteinJet ν Γ W n} (hF : F.IsSteinLip hν ρ) (hFA : F.steinLipNorm hν ρ ≤ A)
    (z : Γ) (hr₀ : ∀ j ≤ n, ‖F.deriv j z‖ ≤ r₀) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    (F.restrict (Set.inter_subset_left (s := Γ) (t := Metric.closedBall (z : V) δ))).IsSteinLipWith
      hν θ (max ((2 * δ) ^ (ρ - θ) * A) (min A (A * δ ^ (ρ - (n : ℝ)) + r₀ * Real.exp δ))) := by
  have hA : 0 ≤ A := (F.steinLipNorm_nonneg hν ρ).trans hFA
  have hρn : (n : ℝ) < ρ := hθ.1.trans hθ.2
  rw [isSteinLipWith_iff]
  refine ⟨le_max_of_le_left (mul_nonneg (Real.rpow_nonneg (by linarith [hδ.1]) _) hA),
    fun l hl x ↦ ?_, fun l hl x y ↦ ?_⟩
  · rw [deriv_restrict]
    have hx : dist (x : V) (z : V) ≤ δ := Metric.mem_closedBall.mp x.2.2
    have hlρ : (l : ℝ) ≤ ρ := (Nat.cast_le.mpr hl).trans hρn.le
    have hpow : δ ^ (ρ - (l : ℝ)) ≤ δ ^ (ρ - (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge' hδ.1 hδ.2 (sub_pos.mpr hρn).le
        (by have : (l : ℝ) ≤ n := Nat.cast_le.mpr hl; linarith)
    refine (norm_deriv_le_exp_of_dist_le hF hFA z hr₀ hl hlρ hx).trans ?_
    exact (min_le_min le_rfl (add_le_add (mul_le_mul_of_nonneg_left hpow hA) le_rfl)).trans
      (le_max_right _ _)
  · rw [taylorRemainder_restrict]
    have hx : dist (x : V) (z : V) ≤ δ := Metric.mem_closedBall.mp x.2.2
    have hy : dist (y : V) (z : V) ≤ δ := Metric.mem_closedBall.mp y.2.2
    have hpow : (dist (x : V) (z : V) + dist (y : V) (z : V)) ^ (ρ - θ) ≤ (2 * δ) ^ (ρ - θ) :=
      Real.rpow_le_rpow (add_nonneg dist_nonneg dist_nonneg) (by linarith) (sub_pos.mpr hθ.2).le
    calc
      ‖F.taylorRemainder hν l ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩‖
        ≤ A * (dist (x : V) (z : V) + dist (y : V) (z : V)) ^ (ρ - θ) *
            ‖(y : V) - (x : V)‖ ^ (θ - (l : ℝ)) :=
          norm_taylorRemainder_le_dist_add hθ hF hFA (z : V) hl ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩
      _ ≤ ((2 * δ) ^ (ρ - θ) * A) * ‖(y : V) - (x : V)‖ ^ (θ - (l : ℝ)) := by
          rw [mul_comm ((2 * δ) ^ (ρ - θ)) A]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hA)
            (Real.rpow_nonneg (norm_nonneg _) _)
      _ ≤ max ((2 * δ) ^ (ρ - θ) * A) (min A (A * δ ^ (ρ - (n : ℝ)) + r₀ * Real.exp δ)) *
            ‖(y : V) - (x : V)‖ ^ (θ - (l : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)

/-- Local `Lip(θ, Γ ∩ Metric.closedBall (z : V) δ, W)` norm bound for `θ ∈ Set.Ioo (n : ℝ) ρ` and
`δ ∈ Set.Icc (0 : ℝ) 1`. -/
theorem steinLipNorm_restrict_closedBall_le {hν : TensorPower.IsAdmissibleNorm ν}
    {ρ θ A r₀ δ : ℝ} (hθ : θ ∈ Set.Ioo (n : ℝ) ρ)
    {F : SteinJet ν Γ W n} (hF : F.IsSteinLip hν ρ) (hFA : F.steinLipNorm hν ρ ≤ A)
    (z : Γ) (hr₀ : ∀ j ≤ n, ‖F.deriv j z‖ ≤ r₀) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    (F.restrict (Set.inter_subset_left (s := Γ) (t := Metric.closedBall (z : V) δ))).steinLipNorm
      hν θ ≤
      max ((2 * δ) ^ (ρ - θ) * A) (min A (A * δ ^ (ρ - (n : ℝ)) + r₀ * Real.exp δ)) :=
  (steinLipNorm_le_iff (isSteinLip_restrict_closedBall hθ hF (z : V) δ)).mpr
    (isSteinLipWith_restrict_closedBall hθ hF hFA z hr₀ hδ)

end PointwiseEstimates

end SteinJet

end Papers.arxiv_2404_06849
