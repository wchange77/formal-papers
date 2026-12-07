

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
# Local-to-Global Patching for Stein–Whitney $\mathrm{Lip}(\eta, S, W)$ Jets

This module formalizes the Section 10 local-to-global patching lemma for Stein–Whitney jets:
given a covering subset `B ⊆ S` with `S ⊆ ⋃ z ∈ B, Metric.closedBall z δ₀` (`0 < δ₀ ≤ 1`),
pointwise derivative bounds `‖G.deriv l z‖ ≤ ε₀` on `B`, and local
`Lip(η, S ∩ Metric.closedBall z (2 * δ₀), W)` norm bounds `≤ patchingTheta * ε` around each
`z ∈ B`, the jet `G` satisfies the global `Lip(η, S, W)` bound `≤ ε`.

The patching theorem is proved for an arbitrary `q`-jet `G : SteinJet ν S W q` under the minimal
exponent hypothesis `(q : ℝ) < η` (neither `η ≤ q + 1`, nor completeness of `V` or `W`, nor
closedness of `S` is needed), and is then specialized directly to truncated `k`-jets `F.trunc hqk`.

## Main declarations

- `SteinJet.patchingTheta`: canonical patching factor `1 / (2 * (1 + Real.exp 1))`, with
  `patchingTheta_def`, `patchingTheta_pos`, `patchingTheta_lt_one`, and
  `patchingTheta_mul_one_add_exp`.
- `SteinJet.patchingEps0`: canonical pointwise tolerance
  `min patchingTheta (δ₀ ^ η / (Real.exp δ₀ * (1 + Real.exp δ₀))) * (ε / 2)`, with
  `patchingEps0_def`, `patchingEps0_pos`, `patchingEps0_le_half_theta_mul`, and
  `patchingEps0_mul_factor_le_half`.
- `SteinJet.isSteinLipWith_of_local_cover`, `SteinJet.isSteinLip_of_local_cover`,
  `SteinJet.steinLipNorm_le_of_local_cover`: general local-to-global patching theorem for any
  `q`-jet `G : SteinJet ν S W q`.
- `SteinJet.steinLipNorm_trunc_le_of_local_cover`: direct specialization to a truncated `k`-jet
  `F.trunc hqk` (`q ≤ k`).

## Source correspondence

- `main.tex`, Section 10 (lines 6233–6788):
  - Line 6233: `SteinJet.patchingTheta`, `SteinJet.patchingTheta_mul_one_add_exp`.
  - `\label{lip_k_cover_thm_ep0_def}` (lines 6269–6277): `SteinJet.patchingEps0`,
    `SteinJet.patchingEps0_pos`, `SteinJet.patchingEps0_le_half_theta_mul`,
    `SteinJet.patchingEps0_mul_factor_le_half`.
  - Claim `\label{lip_k_cover_thm_claim}`, `\label{lip_k_cover_thm_claim_conc}` (lines 6328–6788):
    `SteinJet.isSteinLipWith_of_local_cover`, `SteinJet.isSteinLip_of_local_cover`,
    `SteinJet.steinLipNorm_le_of_local_cover`, `SteinJet.steinLipNorm_trunc_le_of_local_cover`.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2404_06849

namespace SteinJet

section PatchingConstants

/-! ### Patching constants -/

/-- Canonical local-to-global patching factor `θ = 1 / (2 * (1 + Real.exp 1))`. -/
noncomputable def patchingTheta : ℝ :=
  1 / (2 * (1 + Real.exp 1))

/-- Definitional unfolding of `SteinJet.patchingTheta`. -/
theorem patchingTheta_def : patchingTheta = 1 / (2 * (1 + Real.exp 1)) := rfl

/-- Positivity `0 < SteinJet.patchingTheta`. -/
theorem patchingTheta_pos : 0 < patchingTheta := by
  rw [patchingTheta_def]
  have : 0 < Real.exp 1 := Real.exp_pos 1
  positivity

/-- Upper bound `SteinJet.patchingTheta < 1`. -/
theorem patchingTheta_lt_one : patchingTheta < 1 := by
  rw [patchingTheta_def, div_lt_one (by linarith [Real.exp_pos 1])]
  linarith [Real.one_le_exp zero_le_one]

/-- Cancellation identity `SteinJet.patchingTheta * (1 + Real.exp 1) = 1 / 2`. -/
@[simp, grind =]
theorem patchingTheta_mul_one_add_exp :
    patchingTheta * (1 + Real.exp 1) = 1 / 2 := by
  rw [patchingTheta_def]
  have hne : (1 : ℝ) + Real.exp 1 ≠ 0 := by linarith [Real.exp_pos 1]
  field_simp [hne]

/-- Canonical pointwise tolerance
`ε₀(ε, δ₀, η) = min patchingTheta (δ₀ ^ η / (Real.exp δ₀ * (1 + Real.exp δ₀))) * (ε / 2)`
for local-to-global patching of Stein–Whitney jets. -/
noncomputable def patchingEps0 (ε δ₀ η : ℝ) : ℝ :=
  min patchingTheta (δ₀ ^ η / (Real.exp δ₀ * (1 + Real.exp δ₀))) * (ε / 2)

/-- Definitional unfolding of `SteinJet.patchingEps0`. -/
theorem patchingEps0_def (ε δ₀ η : ℝ) :
    patchingEps0 ε δ₀ η =
      min patchingTheta (δ₀ ^ η / (Real.exp δ₀ * (1 + Real.exp δ₀))) * (ε / 2) := rfl

/-- Positivity `0 < SteinJet.patchingEps0 ε δ₀ η` whenever `0 < ε` and `0 < δ₀`. -/
theorem patchingEps0_pos {ε δ₀ η : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ₀) :
    0 < patchingEps0 ε δ₀ η := by
  rw [patchingEps0_def]
  have h1 : 0 < patchingTheta := patchingTheta_pos
  have h2 : 0 < δ₀ ^ η / (Real.exp δ₀ * (1 + Real.exp δ₀)) :=
    div_pos (Real.rpow_pos_of_pos hδ₀ η) (mul_pos (Real.exp_pos δ₀) (by linarith [Real.exp_pos δ₀]))
  exact mul_pos (lt_min h1 h2) (half_pos hε)

/-- Upper bound `SteinJet.patchingEps0 ε δ₀ η ≤ patchingTheta / 2 * ε` for `0 ≤ ε`. -/
theorem patchingEps0_le_half_theta_mul {ε : ℝ} (hε : 0 ≤ ε) (δ₀ η : ℝ) :
    patchingEps0 ε δ₀ η ≤ patchingTheta / 2 * ε := by
  rw [patchingEps0_def]
  calc
    min patchingTheta (δ₀ ^ η / (Real.exp δ₀ * (1 + Real.exp δ₀))) * (ε / 2)
      ≤ patchingTheta * (ε / 2) := mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
    _ = patchingTheta / 2 * ε := by ring

/-- Factor cancellation bound
`SteinJet.patchingEps0 ε δ₀ η * (Real.exp δ₀ * (1 + Real.exp δ₀) / δ₀ ^ η) ≤ ε / 2`
for `0 < ε` and `0 < δ₀`. -/
theorem patchingEps0_mul_factor_le_half {ε δ₀ η : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ₀) :
    patchingEps0 ε δ₀ η * (Real.exp δ₀ * (1 + Real.exp δ₀) / δ₀ ^ η) ≤ ε / 2 := by
  rw [patchingEps0_def]
  have hpow_pos : 0 < δ₀ ^ η := Real.rpow_pos_of_pos hδ₀ η
  have hexp_pos : 0 < Real.exp δ₀ * (1 + Real.exp δ₀) :=
    mul_pos (Real.exp_pos δ₀) (by linarith [Real.exp_pos δ₀])
  have hfac_nonneg : 0 ≤ Real.exp δ₀ * (1 + Real.exp δ₀) / δ₀ ^ η :=
    div_nonneg hexp_pos.le hpow_pos.le
  calc
    min patchingTheta (δ₀ ^ η / (Real.exp δ₀ * (1 + Real.exp δ₀))) * (ε / 2) *
        (Real.exp δ₀ * (1 + Real.exp δ₀) / δ₀ ^ η)
      ≤ (δ₀ ^ η / (Real.exp δ₀ * (1 + Real.exp δ₀))) * (ε / 2) *
          (Real.exp δ₀ * (1 + Real.exp δ₀) / δ₀ ^ η) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (half_pos hε).le) hfac_nonneg
    _ = ε / 2 := by
        field_simp [hpow_pos.ne', hexp_pos.ne']

end PatchingConstants

section LocalToGlobalPatching

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {S B : Set V}

/-- Pointwise derivative evaluation bound for a jet `G` at a point `x : S` within distance `δ₀` of
a basepoint `z : S` where all derivatives of `G` have norm at most `ε₀` and `G` has local
`Lip(η, S ∩ closedBall z (2 * δ₀), W)` norm at most `patchingTheta * ε`. -/
private lemma norm_evalTensor_deriv_le_of_mem_closedBall {hν : TensorPower.IsAdmissibleNorm ν}
    {q : ℕ} {ε ε₀ δ₀ η : ℝ} (hε : 0 < ε) (hδ₀_pos : 0 < δ₀) (hη : (q : ℝ) < η)
    (hε₀_nonneg : 0 ≤ ε₀)
    {G : SteinJet ν S W q} {z x : S}
    (hx_ball : (x : V) ∈ Metric.closedBall (z : V) δ₀)
    (hz_pt : ∀ m ≤ q, ‖G.deriv m z‖ ≤ ε₀)
    (hz_loc :
      (G.restrict
        (Set.inter_subset_left (s := S) (t := Metric.closedBall (z : V) (2 * δ₀)))).IsSteinLip
        hν η)
    (hz_loc_norm :
      (G.restrict
        (Set.inter_subset_left (s := S) (t := Metric.closedBall (z : V) (2 * δ₀)))).steinLipNorm
        hν η ≤ patchingTheta * ε)
    {m : ℕ} (hm : m ≤ q) (u : ⨂[ℝ]^m V) :
    ‖(G.deriv m x).evalTensor u‖ ≤
      (patchingTheta * ε * δ₀ ^ (η - (m : ℝ)) + ε₀ * Real.exp δ₀) * ν m u := by
  have hdxz : dist (x : V) (z : V) ≤ δ₀ := Metric.mem_closedBall.mp hx_ball
  have hnorm_xz : ‖(x : V) - (z : V)‖ ≤ δ₀ := by rwa [← dist_eq_norm]
  have hηm : 0 < η - (m : ℝ) := sub_pos.mpr (lt_of_le_of_lt (Nat.cast_le.mpr hm) hη)
  let T : Set V := S ∩ Metric.closedBall (z : V) (2 * δ₀)
  let zT : T := ⟨z.1, z.2, Metric.mem_closedBall_self (by linarith)⟩
  let xT : T := ⟨x.1, x.2, Metric.mem_closedBall.mpr (by linarith)⟩
  have hdecomp : (G.deriv m x).evalTensor u =
      (G.taylorRemainder hν m z x).evalTensor u +
        ∑ j ∈ Finset.range (q - m + 1), ((j.factorial : ℝ)⁻¹) •
          (G.deriv (m + j) z).evalTensor
            (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V) u
              (TensorPower.tprodPow ℝ j ((x : V) - (z : V)))) := by
    rw [evalTensor_taylorRemainder]; abel
  have hrem : ‖(G.taylorRemainder hν m z x).evalTensor u‖ ≤
      patchingTheta * ε * δ₀ ^ (η - (m : ℝ)) * ν m u := by
    have hloc_rem := norm_taylorRemainder_le_steinLipNorm hz_loc hm zT xT
    rw [taylorRemainder_restrict] at hloc_rem
    have hrem_norm : ‖G.taylorRemainder hν m z x‖ ≤ patchingTheta * ε * δ₀ ^ (η - (m : ℝ)) :=
      calc
        ‖G.taylorRemainder hν m z x‖
          ≤ (G.restrict (Set.inter_subset_left (s := S)
              (t := Metric.closedBall (z : V) (2 * δ₀)))).steinLipNorm hν η *
              ‖(x : V) - (z : V)‖ ^ (η - (m : ℝ)) := hloc_rem
        _ ≤ (patchingTheta * ε) * ‖(x : V) - (z : V)‖ ^ (η - (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hz_loc_norm (Real.rpow_nonneg (norm_nonneg _) _)
        _ ≤ (patchingTheta * ε) * δ₀ ^ (η - (m : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg _) hnorm_xz hηm.le)
              (mul_nonneg patchingTheta_pos.le hε.le)
    exact ((G.taylorRemainder hν m z x).norm_evalTensor_le u).trans
      (mul_le_mul_of_nonneg_right hrem_norm (apply_nonneg (ν m) u))
  have hsum :
      ‖∑ j ∈ Finset.range (q - m + 1), ((j.factorial : ℝ)⁻¹) •
          (G.deriv (m + j) z).evalTensor
            (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V) u
              (TensorPower.tprodPow ℝ j ((x : V) - (z : V))))‖ ≤
        ε₀ * Real.exp δ₀ * ν m u := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ j ∈ Finset.range (q - m + 1),
          ‖((j.factorial : ℝ)⁻¹) • (G.deriv (m + j) z).evalTensor
            (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V) u
              (TensorPower.tprodPow ℝ j ((x : V) - (z : V))))‖
        ≤ ∑ j ∈ Finset.range (q - m + 1),
            ε₀ * (δ₀ ^ j / (j.factorial : ℝ)) * ν m u := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hmj : m + j ≤ q := by have := Finset.mem_range.mp hj; omega
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hle := (G.deriv (m + j) z).norm_evalTensor_le
            (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V) u
              (TensorPower.tprodPow ℝ j ((x : V) - (z : V))))
          rw [hν.mul_eq, hν.tprodPow_eq] at hle
          have hpow : ‖(x : V) - (z : V)‖ ^ j ≤ δ₀ ^ j :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_xz j
          calc
            (j.factorial : ℝ)⁻¹ * ‖(G.deriv (m + j) z).evalTensor _‖
              ≤ (j.factorial : ℝ)⁻¹ * (‖G.deriv (m + j) z‖ * (ν m u * ‖(x : V) - (z : V)‖ ^ j)) :=
                mul_le_mul_of_nonneg_left hle (by positivity)
            _ ≤ (j.factorial : ℝ)⁻¹ * (ε₀ * (ν m u * δ₀ ^ j)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact mul_le_mul (hz_pt (m + j) hmj)
                  (mul_le_mul_of_nonneg_left hpow (apply_nonneg (ν m) u))
                  (mul_nonneg (apply_nonneg (ν m) u) (pow_nonneg (norm_nonneg _) _)) hε₀_nonneg
            _ = ε₀ * (δ₀ ^ j / (j.factorial : ℝ)) * ν m u := by rw [div_eq_mul_inv]; ring
      _ = ε₀ * (∑ j ∈ Finset.range (q - m + 1), δ₀ ^ j / (j.factorial : ℝ)) * ν m u := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ ε₀ * Real.exp δ₀ * ν m u := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hδ₀_pos.le _) hε₀_nonneg)
            (apply_nonneg (ν m) u)
  rw [hdecomp]
  exact (norm_add_le _ _).trans ((add_le_add hrem hsum).trans_eq (by ring))

/-- Bound on the Taylor-polynomial sum centered at `p` in the separated regime `δ₀ ≤ ‖w - p‖`. -/
private lemma norm_sum_deriv_le_of_separated {hν : TensorPower.IsAdmissibleNorm ν}
    {q : ℕ} {ε ε₀ δ₀ η : ℝ} (hε : 0 < ε) (hδ₀_pos : 0 < δ₀) (hη : (q : ℝ) < η)
    (hε₀_nonneg : 0 ≤ ε₀)
    {G : SteinJet ν S W q} {z_i p w : S}
    (hp_ball : (p : V) ∈ Metric.closedBall (z_i : V) δ₀)
    (hsep : δ₀ ≤ ‖(w : V) - (p : V)‖)
    (hzi_pt : ∀ m ≤ q, ‖G.deriv m z_i‖ ≤ ε₀)
    (hzi_loc :
      (G.restrict
        (Set.inter_subset_left (s := S) (t := Metric.closedBall (z_i : V) (2 * δ₀)))).IsSteinLip
        hν η)
    (hzi_loc_norm :
      (G.restrict
        (Set.inter_subset_left (s := S) (t := Metric.closedBall (z_i : V) (2 * δ₀)))).steinLipNorm
        hν η ≤ patchingTheta * ε)
    {l : ℕ} (hl : l ≤ q) (v : ⨂[ℝ]^l V) :
    ‖∑ s ∈ Finset.range (q - l + 1), ((s.factorial : ℝ)⁻¹) •
        (G.deriv (l + s) p).evalTensor
          (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V) v
            (TensorPower.tprodPow ℝ s ((w : V) - (p : V))))‖ ≤
      (∑ s ∈ Finset.range (q - l + 1),
        ((s.factorial : ℝ)⁻¹) *
          (ε₀ * Real.exp δ₀ * δ₀ ^ (-(η - (l : ℝ) - (s : ℝ))) + patchingTheta * ε)) *
        ‖(w : V) - (p : V)‖ ^ (η - (l : ℝ)) * ν l v := by
  have hwp_pos : 0 < ‖(w : V) - (p : V)‖ := lt_of_lt_of_le hδ₀_pos hsep
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  have hls : l + s ≤ q := by have := Finset.mem_range.mp hs; omega
  have hηls : 0 < η - ((l + s : ℕ) : ℝ) :=
    sub_pos.mpr (lt_of_le_of_lt (Nat.cast_le.mpr hls) hη)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  let v' : ⨂[ℝ]^(l + s) V :=
    GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V) v
      (TensorPower.tprodPow ℝ s ((w : V) - (p : V)))
  have hvp_norm : ν (l + s) v' = ν l v * ‖(w : V) - (p : V)‖ ^ s := by
    simp only [v', hν.mul_eq, hν.tprodPow_eq]
  have hderiv_p : ‖(G.deriv (l + s) p).evalTensor v'‖ ≤
      (patchingTheta * ε * δ₀ ^ (η - ((l + s : ℕ) : ℝ)) + ε₀ * Real.exp δ₀) *
        (ν l v * ‖(w : V) - (p : V)‖ ^ s) := by
    simpa only [hvp_norm] using
      norm_evalTensor_deriv_le_of_mem_closedBall hε hδ₀_pos hη hε₀_nonneg hp_ball hzi_pt hzi_loc
        hzi_loc_norm hls v'
  have hscale : 1 ≤ ‖(w : V) - (p : V)‖ ^ (η - ((l + s : ℕ) : ℝ)) *
      δ₀ ^ (-(η - ((l + s : ℕ) : ℝ))) := by
    have h1 : δ₀ ^ (η - ((l + s : ℕ) : ℝ)) ≤ ‖(w : V) - (p : V)‖ ^ (η - ((l + s : ℕ) : ℝ)) :=
      Real.rpow_le_rpow hδ₀_pos.le hsep hηls.le
    have h2 := mul_le_mul_of_nonneg_right h1
      (Real.rpow_nonneg hδ₀_pos.le (-(η - ((l + s : ℕ) : ℝ))))
    rwa [← Real.rpow_add hδ₀_pos, add_neg_cancel, Real.rpow_zero] at h2
  have hpow_comb : ‖(w : V) - (p : V)‖ ^ s * ‖(w : V) - (p : V)‖ ^ (η - ((l + s : ℕ) : ℝ)) =
      ‖(w : V) - (p : V)‖ ^ (η - (l : ℝ)) := by
    rw [← Real.rpow_natCast ‖(w : V) - (p : V)‖ s, ← Real.rpow_add hwp_pos]
    congr 1; push_cast; ring
  have hδ_cancel : δ₀ ^ (η - ((l + s : ℕ) : ℝ)) * δ₀ ^ (-(η - ((l + s : ℕ) : ℝ))) = 1 := by
    rw [← Real.rpow_add hδ₀_pos, add_neg_cancel, Real.rpow_zero]
  have hexp_eq : -(η - ((l + s : ℕ) : ℝ)) = -(η - (l : ℝ) - (s : ℝ)) := by push_cast; ring
  have hnonneg_c : 0 ≤ patchingTheta * ε * δ₀ ^ (η - ((l + s : ℕ) : ℝ)) + ε₀ * Real.exp δ₀ :=
    add_nonneg
      (mul_nonneg (mul_nonneg patchingTheta_pos.le hε.le) (Real.rpow_nonneg hδ₀_pos.le _))
      (mul_nonneg hε₀_nonneg (Real.exp_pos δ₀).le)
  calc
    (s.factorial : ℝ)⁻¹ * ‖(G.deriv (l + s) p).evalTensor v'‖
      ≤ (s.factorial : ℝ)⁻¹ *
          ((patchingTheta * ε * δ₀ ^ (η - ((l + s : ℕ) : ℝ)) + ε₀ * Real.exp δ₀) *
            (ν l v * ‖(w : V) - (p : V)‖ ^ s)) :=
        mul_le_mul_of_nonneg_left hderiv_p (by positivity)
    _ ≤ (s.factorial : ℝ)⁻¹ *
          ((patchingTheta * ε * δ₀ ^ (η - ((l + s : ℕ) : ℝ)) + ε₀ * Real.exp δ₀) *
            (ν l v * ‖(w : V) - (p : V)‖ ^ s)) *
          (‖(w : V) - (p : V)‖ ^ (η - ((l + s : ℕ) : ℝ)) *
            δ₀ ^ (-(η - ((l + s : ℕ) : ℝ)))) :=
        le_mul_of_one_le_right
          (mul_nonneg (by positivity) (mul_nonneg hnonneg_c
            (mul_nonneg (apply_nonneg (ν l) v) (pow_nonneg (norm_nonneg _) _))))
          hscale
    _ = (s.factorial : ℝ)⁻¹ *
          (ε₀ * Real.exp δ₀ * δ₀ ^ (-(η - ((l + s : ℕ) : ℝ))) +
            patchingTheta * ε *
              (δ₀ ^ (η - ((l + s : ℕ) : ℝ)) * δ₀ ^ (-(η - ((l + s : ℕ) : ℝ))))) *
          (‖(w : V) - (p : V)‖ ^ s * ‖(w : V) - (p : V)‖ ^ (η - ((l + s : ℕ) : ℝ))) *
          ν l v := by ring
    _ = (s.factorial : ℝ)⁻¹ *
          (ε₀ * Real.exp δ₀ * δ₀ ^ (-(η - (l : ℝ) - (s : ℝ))) + patchingTheta * ε) *
          ‖(w : V) - (p : V)‖ ^ (η - (l : ℝ)) * ν l v := by
        rw [hδ_cancel, mul_one, hpow_comb, hexp_eq]

/-- Remainder bound in the separated case `δ₀ ≤ ‖w - p‖` for the local-to-global patching theorem.
-/
private lemma norm_taylorRemainder_le_of_separated {hν : TensorPower.IsAdmissibleNorm ν}
    {q : ℕ} {ε ε₀ δ₀ η : ℝ} (hε : 0 < ε) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1)
    (hη : (q : ℝ) < η) (hε₀_nonneg : 0 ≤ ε₀) (hε₀_le : ε₀ ≤ patchingEps0 ε δ₀ η)
    {G : SteinJet ν S W q} {z_i z_j p w : S}
    (hp_ball : (p : V) ∈ Metric.closedBall (z_i : V) δ₀)
    (hw_ball : (w : V) ∈ Metric.closedBall (z_j : V) δ₀)
    (hsep : δ₀ ≤ ‖(w : V) - (p : V)‖)
    (hzi_pt : ∀ m ≤ q, ‖G.deriv m z_i‖ ≤ ε₀)
    (hzj_pt : ∀ m ≤ q, ‖G.deriv m z_j‖ ≤ ε₀)
    (hzi_loc :
      (G.restrict
        (Set.inter_subset_left (s := S) (t := Metric.closedBall (z_i : V) (2 * δ₀)))).IsSteinLip
        hν η)
    (hzj_loc :
      (G.restrict
        (Set.inter_subset_left (s := S) (t := Metric.closedBall (z_j : V) (2 * δ₀)))).IsSteinLip
        hν η)
    (hzi_loc_norm :
      (G.restrict
        (Set.inter_subset_left (s := S) (t := Metric.closedBall (z_i : V) (2 * δ₀)))).steinLipNorm
        hν η ≤ patchingTheta * ε)
    (hzj_loc_norm :
      (G.restrict
        (Set.inter_subset_left (s := S) (t := Metric.closedBall (z_j : V) (2 * δ₀)))).steinLipNorm
        hν η ≤ patchingTheta * ε)
    {l : ℕ} (hl : l ≤ q) :
    ‖G.taylorRemainder hν l p w‖ ≤ ε * ‖(w : V) - (p : V)‖ ^ (η - (l : ℝ)) := by
  have hηl : 0 < η - (l : ℝ) := sub_pos.mpr (lt_of_le_of_lt (Nat.cast_le.mpr hl) hη)
  have hM_nonneg : 0 ≤ ε * ‖(w : V) - (p : V)‖ ^ (η - (l : ℝ)) :=
    mul_nonneg hε.le (Real.rpow_nonneg (norm_nonneg _) _)
  refine (TensorPower.SymmetricCLM.norm_le_iff (G.taylorRemainder hν l p w) hM_nonneg).mpr
    fun v ↦ ?_
  rw [evalTensor_taylorRemainder]
  have hw_term : ‖(G.deriv l w).evalTensor v‖ ≤
      (patchingTheta * ε * δ₀ ^ (η - (l : ℝ)) + ε₀ * Real.exp δ₀) * ν l v :=
    norm_evalTensor_deriv_le_of_mem_closedBall hε hδ₀_pos hη hε₀_nonneg hw_ball hzj_pt hzj_loc
      hzj_loc_norm hl v
  have hp_sum := norm_sum_deriv_le_of_separated hε hδ₀_pos hη hε₀_nonneg hp_ball hsep hzi_pt
    hzi_loc hzi_loc_norm hl v
  have hterm1 : patchingTheta * ε * δ₀ ^ (η - (l : ℝ)) ≤
      patchingTheta * ε * ‖(w : V) - (p : V)‖ ^ (η - (l : ℝ)) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ₀_pos.le hsep hηl.le)
      (mul_nonneg patchingTheta_pos.le hε.le)
  have hterm2 : ε₀ * Real.exp δ₀ ≤
      ε₀ * δ₀ ^ (-(η - (l : ℝ))) * Real.exp δ₀ * ‖(w : V) - (p : V)‖ ^ (η - (l : ℝ)) := by
    have h1 : 1 ≤ δ₀ ^ (-(η - (l : ℝ))) * ‖(w : V) - (p : V)‖ ^ (η - (l : ℝ)) := by
      have hle := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ₀_pos.le hsep hηl.le)
        (Real.rpow_nonneg hδ₀_pos.le (-(η - (l : ℝ))))
      rwa [← Real.rpow_add hδ₀_pos, neg_add_cancel, Real.rpow_zero] at hle
    calc
      ε₀ * Real.exp δ₀
        ≤ (ε₀ * Real.exp δ₀) * (δ₀ ^ (-(η - (l : ℝ))) * ‖(w : V) - (p : V)‖ ^ (η - (l : ℝ))) :=
          le_mul_of_one_le_right (mul_nonneg hε₀_nonneg (Real.exp_pos δ₀).le) h1
      _ = ε₀ * δ₀ ^ (-(η - (l : ℝ))) * Real.exp δ₀ * ‖(w : V) - (p : V)‖ ^ (η - (l : ℝ)) := by
          ring
  have hsum_split :
      ∑ s ∈ Finset.range (q - l + 1),
          ((s.factorial : ℝ)⁻¹) *
            (ε₀ * Real.exp δ₀ * δ₀ ^ (-(η - (l : ℝ) - (s : ℝ))) + patchingTheta * ε) =
        ε₀ * Real.exp δ₀ * δ₀ ^ (-(η - (l : ℝ))) *
          (∑ s ∈ Finset.range (q - l + 1), δ₀ ^ s / (s.factorial : ℝ)) +
        patchingTheta * ε * (∑ s ∈ Finset.range (q - l + 1), (1 : ℝ) ^ s / (s.factorial : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hδ_split : δ₀ ^ (-(η - (l : ℝ) - (s : ℝ))) = δ₀ ^ (-(η - (l : ℝ))) * δ₀ ^ s := by
      rw [← Real.rpow_natCast δ₀ s, ← Real.rpow_add hδ₀_pos]
      congr 1; ring
    rw [hδ_split, one_pow, div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hterm34 :
      ∑ s ∈ Finset.range (q - l + 1),
          ((s.factorial : ℝ)⁻¹) *
            (ε₀ * Real.exp δ₀ * δ₀ ^ (-(η - (l : ℝ) - (s : ℝ))) + patchingTheta * ε) ≤
        ε₀ * Real.exp δ₀ * δ₀ ^ (-(η - (l : ℝ))) * Real.exp δ₀ +
          patchingTheta * ε * Real.exp 1 := by
    rw [hsum_split]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hδ₀_pos.le _)
        (mul_nonneg (mul_nonneg hε₀_nonneg (Real.exp_pos δ₀).le)
          (Real.rpow_nonneg hδ₀_pos.le _)))
      (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg zero_le_one _)
        (mul_nonneg patchingTheta_pos.le hε.le))
  have hδ_mono : δ₀ ^ (-(η - (l : ℝ))) ≤ δ₀ ^ (-η) :=
    Real.rpow_le_rpow_of_exponent_ge hδ₀_pos hδ₀_le (by linarith [Nat.cast_nonneg (α := ℝ) l])
  have hcoeff_le :
      patchingTheta * ε * (1 + Real.exp 1) +
        ε₀ * δ₀ ^ (-(η - (l : ℝ))) * Real.exp δ₀ * (1 + Real.exp δ₀) ≤ ε := by
    have htheta : patchingTheta * ε * (1 + Real.exp 1) = ε / 2 := by
      rw [mul_right_comm, patchingTheta_mul_one_add_exp]; ring
    have hexp_nonneg : 0 ≤ Real.exp δ₀ * (1 + Real.exp δ₀) :=
      mul_nonneg (Real.exp_pos δ₀).le (by linarith [Real.exp_pos δ₀])
    have heps0_term :
        ε₀ * δ₀ ^ (-(η - (l : ℝ))) * Real.exp δ₀ * (1 + Real.exp δ₀) ≤ ε / 2 := by
      calc
        ε₀ * δ₀ ^ (-(η - (l : ℝ))) * Real.exp δ₀ * (1 + Real.exp δ₀)
          = ε₀ * (δ₀ ^ (-(η - (l : ℝ))) * (Real.exp δ₀ * (1 + Real.exp δ₀))) := by ring
        _ ≤ ε₀ * (δ₀ ^ (-η) * (Real.exp δ₀ * (1 + Real.exp δ₀))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ_mono hexp_nonneg) hε₀_nonneg
        _ = ε₀ * (Real.exp δ₀ * (1 + Real.exp δ₀) / δ₀ ^ η) := by
            rw [Real.rpow_neg hδ₀_pos.le, div_eq_mul_inv, mul_comm (δ₀ ^ η)⁻¹]
        _ ≤ patchingEps0 ε δ₀ η * (Real.exp δ₀ * (1 + Real.exp δ₀) / δ₀ ^ η) :=
            mul_le_mul_of_nonneg_right hε₀_le
              (div_nonneg hexp_nonneg (Real.rpow_pos_of_pos hδ₀_pos η).le)
        _ ≤ ε / 2 := patchingEps0_mul_factor_le_half hε hδ₀_pos
    linarith
  have htri := (norm_sub_le _ _).trans (add_le_add hw_term hp_sum)
  calc
    ‖(G.deriv l w).evalTensor v -
        ∑ s ∈ Finset.range (q - l + 1), ((s.factorial : ℝ)⁻¹) •
          (G.deriv (l + s) p).evalTensor
            (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V) v
              (TensorPower.tprodPow ℝ s ((w : V) - (p : V))))‖
      ≤ (patchingTheta * ε * δ₀ ^ (η - (l : ℝ)) + ε₀ * Real.exp δ₀) * ν l v +
          (∑ s ∈ Finset.range (q - l + 1),
            ((s.factorial : ℝ)⁻¹) *
              (ε₀ * Real.exp δ₀ * δ₀ ^ (-(η - (l : ℝ) - (s : ℝ))) + patchingTheta * ε)) *
            ‖(w : V) - (p : V)‖ ^ (η - (l : ℝ)) * ν l v := htri
    _ ≤ (patchingTheta * ε * ‖(w : V) - (p : V)‖ ^ (η - (l : ℝ)) +
          ε₀ * δ₀ ^ (-(η - (l : ℝ))) * Real.exp δ₀ * ‖(w : V) - (p : V)‖ ^ (η - (l : ℝ))) *
            ν l v +
          (ε₀ * Real.exp δ₀ * δ₀ ^ (-(η - (l : ℝ))) * Real.exp δ₀ +
            patchingTheta * ε * Real.exp 1) *
            ‖(w : V) - (p : V)‖ ^ (η - (l : ℝ)) * ν l v := by
        refine add_le_add
          (mul_le_mul_of_nonneg_right (add_le_add hterm1 hterm2) (apply_nonneg (ν l) v))
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hterm34 (Real.rpow_nonneg (norm_nonneg _) _))
            (apply_nonneg (ν l) v))
    _ = (patchingTheta * ε * (1 + Real.exp 1) +
          ε₀ * δ₀ ^ (-(η - (l : ℝ))) * Real.exp δ₀ * (1 + Real.exp δ₀)) *
          ‖(w : V) - (p : V)‖ ^ (η - (l : ℝ)) * ν l v := by ring
    _ ≤ ε * ‖(w : V) - (p : V)‖ ^ (η - (l : ℝ)) * ν l v := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoeff_le (Real.rpow_nonneg (norm_nonneg _) _))
          (apply_nonneg (ν l) v)

/-- **Local-to-global patching (`IsSteinLipWith`)**: if `B ⊆ S` is a `δ₀`-cover of `S`
(`0 < δ₀ ≤ 1`), `G : SteinJet ν S W q` has all derivatives bounded by `ε₀ ≤ patchingEps0 ε δ₀ η`
on `B`, and each local restriction of `G` to `S ∩ Metric.closedBall z (2 * δ₀)` (`z ∈ B`) lies in
`Lip(η, S ∩ closedBall z (2 * δ₀), W)` with norm at most `patchingTheta * ε` (where `q < η`),
then `G.IsSteinLipWith hν η ε`. -/
theorem isSteinLipWith_of_local_cover {hν : TensorPower.IsAdmissibleNorm ν} {q : ℕ}
    {ε ε₀ δ₀ η : ℝ} (hε : 0 < ε) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1) (hη : (q : ℝ) < η)
    (hε₀_nonneg : 0 ≤ ε₀) (hε₀_le : ε₀ ≤ patchingEps0 ε δ₀ η)
    (hB_sub : B ⊆ S) (hB_cover : S ⊆ ⋃ z ∈ B, Metric.closedBall z δ₀)
    {G : SteinJet ν S W q}
    (hG_pt : ∀ l ≤ q, ∀ z : S, (z : V) ∈ B → ‖G.deriv l z‖ ≤ ε₀)
    (hG_loc : ∀ z ∈ B,
      (G.restrict (Set.inter_subset_left (s := S) (t := Metric.closedBall z (2 * δ₀)))).IsSteinLip
        hν η)
    (hG_loc_norm : ∀ z ∈ B,
      (G.restrict (Set.inter_subset_left (s := S) (t := Metric.closedBall z (2 * δ₀)))).steinLipNorm
        hν η ≤ patchingTheta * ε) :
    G.IsSteinLipWith hν η ε := by
  have hθ_lt : patchingTheta * ε ≤ ε :=
    mul_le_of_le_one_left hε.le patchingTheta_lt_one.le
  rw [isSteinLipWith_iff]
  refine ⟨hε.le, fun l hl p ↦ ?_, fun l hl p w ↦ ?_⟩
  · obtain ⟨z, hzB, hpz⟩ := Set.mem_iUnion₂.mp (hB_cover p.2)
    have hp2 : (p : V) ∈ Metric.closedBall z (2 * δ₀) :=
      Metric.mem_closedBall.mpr (by linarith [Metric.mem_closedBall.mp hpz])
    let pT : (S ∩ Metric.closedBall z (2 * δ₀) : Set V) := ⟨p.1, p.2, hp2⟩
    have h1 := norm_deriv_le_steinLipNorm (hG_loc z hzB) hl pT
    rw [deriv_restrict] at h1
    exact (h1.trans (hG_loc_norm z hzB)).trans hθ_lt
  · by_cases hsame :
        ∃ z ∈ B, (p : V) ∈ Metric.closedBall z (2 * δ₀) ∧ (w : V) ∈ Metric.closedBall z (2 * δ₀)
    · obtain ⟨z, hzB, hp2, hw2⟩ := hsame
      let pT : (S ∩ Metric.closedBall z (2 * δ₀) : Set V) := ⟨p.1, p.2, hp2⟩
      let wT : (S ∩ Metric.closedBall z (2 * δ₀) : Set V) := ⟨w.1, w.2, hw2⟩
      have h1 := norm_taylorRemainder_le_steinLipNorm (hG_loc z hzB) hl pT wT
      rw [taylorRemainder_restrict] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right ((hG_loc_norm z hzB).trans hθ_lt)
        (Real.rpow_nonneg (norm_nonneg _) _))
    · obtain ⟨z_i, hziB, hpzi⟩ := Set.mem_iUnion₂.mp (hB_cover p.2)
      obtain ⟨z_j, hzjB, hwzj⟩ := Set.mem_iUnion₂.mp (hB_cover w.2)
      have hpzi2 : (p : V) ∈ Metric.closedBall z_i (2 * δ₀) :=
        Metric.mem_closedBall.mpr (by linarith [Metric.mem_closedBall.mp hpzi])
      have hwzi2 : (w : V) ∉ Metric.closedBall z_i (2 * δ₀) := fun hw2 ↦
        hsame ⟨z_i, hziB, hpzi2, hw2⟩
      have hsep : δ₀ ≤ ‖(w : V) - (p : V)‖ := by
        have hgt : 2 * δ₀ < dist (w : V) z_i :=
          not_le.mp (by simpa [Metric.mem_closedBall] using hwzi2)
        have htri : dist (w : V) z_i ≤ dist (w : V) (p : V) + dist (p : V) z_i :=
          dist_triangle (w : V) (p : V) z_i
        have hdp : dist (p : V) z_i ≤ δ₀ := Metric.mem_closedBall.mp hpzi
        rw [dist_eq_norm (w : V) (p : V)] at htri
        linarith
      let ziS : S := ⟨z_i, hB_sub hziB⟩
      let zjS : S := ⟨z_j, hB_sub hzjB⟩
      exact norm_taylorRemainder_le_of_separated hε hδ₀_pos hδ₀_le hη hε₀_nonneg hε₀_le
        hpzi hwzj hsep
        (fun m hm ↦ hG_pt m hm ziS hziB) (fun m hm ↦ hG_pt m hm zjS hzjB)
        (hG_loc z_i hziB) (hG_loc z_j hzjB) (hG_loc_norm z_i hziB) (hG_loc_norm z_j hzjB) hl

/-- **Local-to-global patching (`IsSteinLip`)**: under the local cover hypotheses of
`SteinJet.isSteinLipWith_of_local_cover`, `G` belongs to `Lip(η, S, W)`. -/
theorem isSteinLip_of_local_cover {hν : TensorPower.IsAdmissibleNorm ν} {q : ℕ}
    {ε ε₀ δ₀ η : ℝ} (hε : 0 < ε) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1) (hη : (q : ℝ) < η)
    (hε₀_nonneg : 0 ≤ ε₀) (hε₀_le : ε₀ ≤ patchingEps0 ε δ₀ η)
    (hB_sub : B ⊆ S) (hB_cover : S ⊆ ⋃ z ∈ B, Metric.closedBall z δ₀)
    {G : SteinJet ν S W q}
    (hG_pt : ∀ l ≤ q, ∀ z : S, (z : V) ∈ B → ‖G.deriv l z‖ ≤ ε₀)
    (hG_loc : ∀ z ∈ B,
      (G.restrict (Set.inter_subset_left (s := S) (t := Metric.closedBall z (2 * δ₀)))).IsSteinLip
        hν η)
    (hG_loc_norm : ∀ z ∈ B,
      (G.restrict (Set.inter_subset_left (s := S) (t := Metric.closedBall z (2 * δ₀)))).steinLipNorm
        hν η ≤ patchingTheta * ε) :
    G.IsSteinLip hν η :=
  ⟨ε, isSteinLipWith_of_local_cover hε hδ₀_pos hδ₀_le hη hε₀_nonneg hε₀_le hB_sub hB_cover
    hG_pt hG_loc hG_loc_norm⟩

/-- **Local-to-global patching (`steinLipNorm`)**: under the local cover hypotheses of
`SteinJet.isSteinLipWith_of_local_cover`, `G.steinLipNorm hν η ≤ ε`. -/
theorem steinLipNorm_le_of_local_cover {hν : TensorPower.IsAdmissibleNorm ν} {q : ℕ}
    {ε ε₀ δ₀ η : ℝ} (hε : 0 < ε) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1) (hη : (q : ℝ) < η)
    (hε₀_nonneg : 0 ≤ ε₀) (hε₀_le : ε₀ ≤ patchingEps0 ε δ₀ η)
    (hB_sub : B ⊆ S) (hB_cover : S ⊆ ⋃ z ∈ B, Metric.closedBall z δ₀)
    {G : SteinJet ν S W q}
    (hG_pt : ∀ l ≤ q, ∀ z : S, (z : V) ∈ B → ‖G.deriv l z‖ ≤ ε₀)
    (hG_loc : ∀ z ∈ B,
      (G.restrict (Set.inter_subset_left (s := S) (t := Metric.closedBall z (2 * δ₀)))).IsSteinLip
        hν η)
    (hG_loc_norm : ∀ z ∈ B,
      (G.restrict (Set.inter_subset_left (s := S) (t := Metric.closedBall z (2 * δ₀)))).steinLipNorm
        hν η ≤ patchingTheta * ε) :
    G.steinLipNorm hν η ≤ ε :=
  (steinLipNorm_le_iff (isSteinLip_of_local_cover hε hδ₀_pos hδ₀_le hη hε₀_nonneg hε₀_le
    hB_sub hB_cover hG_pt hG_loc hG_loc_norm)).mpr
    (isSteinLipWith_of_local_cover hε hδ₀_pos hδ₀_le hη hε₀_nonneg hε₀_le hB_sub hB_cover
      hG_pt hG_loc hG_loc_norm)

/-- **Local-to-global patching for truncated `k`-jets**: for a `k`-jet `F : SteinJet ν S W k` and
truncation order `q ≤ k` with `(q : ℝ) < η`, if all derivatives of `F` up to order `k` are bounded
by `ε₀ ≤ patchingEps0 ε δ₀ η` on a `δ₀`-cover `B ⊆ S` (`0 < δ₀ ≤ 1`) and each local restriction of
`F.trunc hqk` to `S ∩ Metric.closedBall z (2 * δ₀)` (`z ∈ B`) lies in
`Lip(η, S ∩ closedBall z (2 * δ₀), W)` with norm at most `patchingTheta * ε`, then
`F.trunc hqk` belongs to `Lip(η, S, W)` with `steinLipNorm hν η ≤ ε`. -/
theorem steinLipNorm_trunc_le_of_local_cover {hν : TensorPower.IsAdmissibleNorm ν} {k q : ℕ}
    (hqk : q ≤ k) {ε ε₀ δ₀ η : ℝ} (hε : 0 < ε) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1)
    (hη : (q : ℝ) < η) (hε₀_nonneg : 0 ≤ ε₀) (hε₀_le : ε₀ ≤ patchingEps0 ε δ₀ η)
    (hB_sub : B ⊆ S) (hB_cover : S ⊆ ⋃ z ∈ B, Metric.closedBall z δ₀)
    {F : SteinJet ν S W k}
    (hF_pt : ∀ l ≤ k, ∀ z : S, (z : V) ∈ B → ‖F.deriv l z‖ ≤ ε₀)
    (hF_loc : ∀ z ∈ B,
      ((F.trunc hqk).restrict
        (Set.inter_subset_left (s := S) (t := Metric.closedBall z (2 * δ₀)))).IsSteinLip hν η)
    (hF_loc_norm : ∀ z ∈ B,
      ((F.trunc hqk).restrict
        (Set.inter_subset_left (s := S) (t := Metric.closedBall z (2 * δ₀)))).steinLipNorm hν η ≤
        patchingTheta * ε) :
    (F.trunc hqk).IsSteinLip hν η ∧ (F.trunc hqk).steinLipNorm hν η ≤ ε := by
  have hG_pt : ∀ l ≤ q, ∀ z : S, (z : V) ∈ B → ‖(F.trunc hqk).deriv l z‖ ≤ ε₀ :=
    fun l hl z hzB ↦ by
      rw [deriv_trunc hqk F hl]
      exact hF_pt l (hl.trans hqk) z hzB
  exact ⟨isSteinLip_of_local_cover hε hδ₀_pos hδ₀_le hη hε₀_nonneg hε₀_le hB_sub hB_cover
      hG_pt hF_loc hF_loc_norm,
    steinLipNorm_le_of_local_cover hε hδ₀_pos hδ₀_le hη hε₀_nonneg hε₀_le hB_sub hB_cover
      hG_pt hF_loc hF_loc_norm⟩

end LocalToGlobalPatching

end SteinJet

end Papers.arxiv_2404_06849
