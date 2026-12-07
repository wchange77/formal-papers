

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
# Stein–Whitney Jets: Classical Hölder Variation and Witnesses

This module proves the tensor-power telescoping difference estimate, the full 4-term algebraic
decomposition and classical Hölder variation bounds for Stein–Whitney proposal polynomials, and
positive/negative witnesses for `SteinJet.IsSteinLip` on `[0, 1] : Set ℝ`.

All core definitions (`TensorPower.SymmetricCLM`, `SteinJet`, `SteinJet.taylorRemainder`,
`SteinJet.proposalPoly`, `SteinJet.IsSteinLipWith`, `SteinJet.IsSteinLip`, `SteinJet.steinLipNorm`,
`SteinLipSpace`, `SteinJet.continuous_evalZero`, `SteinJet.hasFDerivAt_of_mem_interior`) are
publicly re-exported via `Papers.«arxiv-2404.06849».SteinLip`.

## Main declarations

- `TensorPower.norm_tprodPow_sub_tprodPow_le`: telescoping tensor-power difference estimate
  `ν s (u^{⊗ s} - v^{⊗ s}) ≤ s * max ‖u‖ ‖v‖ ^ (s - 1) * ‖u - v‖`.
- `SteinJet.norm_proposalPoly_sub_right_le`, `SteinJet.proposalPoly_sub_left_eq`,
  `SteinJet.norm_evalZero_sub_le`, `SteinJet.norm_sum_taylorRemainder_proposal_le`,
  `SteinJet.norm_sum_double_deriv_proposal_le`, `SteinJet.norm_sum_deriv_tprodPow_sub_le`,
  `SteinJet.norm_proposalPoly_sub_left_le`, `SteinJet.norm_proposalPoly_sub_le`:
  classical joint Hölder variation estimates for proposal polynomials.
- `SteinJet.exists_nontrivial_isSteinLip`, `SteinJet.exists_not_isSteinLip`: positive and negative
  witnesses on `Set.Icc (0 : ℝ) 1` (`k = 1`, `γ = 3 / 2`).

## Source correspondence

- `main.tex`, Section 2 Part B (lines 1183–1342):
  - `\label{evalpoint_vary_bd}`: `SteinJet.norm_proposalPoly_sub_right_le`.
  - `\label{basepoint_vary_bd_A}`: `SteinJet.proposalPoly_sub_left_eq`.
  - `\label{term_one_basepoint_vary}`: `SteinJet.norm_evalZero_sub_le`.
  - `\label{term_two_basepoint_vary}`: `SteinJet.norm_sum_taylorRemainder_proposal_le`.
  - `\label{term_three_basepoint_vary}`: `SteinJet.norm_sum_double_deriv_proposal_le`.
  - `\label{term_four_basepoint_vary}`: `SteinJet.norm_sum_deriv_tprodPow_sub_le`.
  - `\label{basepoint_vary_bd}`: `SteinJet.norm_proposalPoly_sub_left_le`.
  - `\label{classical_holder_bd}`: `SteinJet.norm_proposalPoly_sub_le`.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2404_06849

section Helpers

private lemma tprodPow_zero_eq_gOne {V : Type*} [AddCommMonoid V] [Module ℝ V] (x : V) :
    TensorPower.tprodPow ℝ 0 x = GradedMonoid.GOne.one (A := fun n ↦ ⨂[ℝ]^n V) := by
  rw [TensorPower.tprodPow_def, TensorPower.gOne_def]
  congr 1; exact Subsingleton.elim _ _

private lemma gMul_tprodPow_zero {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (j : ℕ) (v : ⨂[ℝ]^j V) (y : V) :
    GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V) v (TensorPower.tprodPow ℝ 0 y) =
      TensorPower.cast ℝ V (add_zero j).symm v := by
  rw [tprodPow_zero_eq_gOne]
  apply (TensorPower.cast ℝ V (add_zero j)).injective
  rw [TensorPower.mul_one, TensorPower.cast_cast, TensorPower.cast_refl, LinearEquiv.refl_apply]

private lemma constantBaseRingEquiv_symm_eq_smul (l : ℕ) (r : ℝ) :
    (PiTensorProduct.constantBaseRingEquiv (Fin l) ℝ).symm r =
      r • TensorPower.tprodPow ℝ l (1 : ℝ) := by
  rw [PiTensorProduct.constantBaseRingEquiv_symm, Algebra.algebraMap_eq_smul_one]
  rfl

private lemma sum_Ico_one_pow_div_factorial_le (r : ℝ) (hr : 0 ≤ r) (n : ℕ) (hn : 1 ≤ n) :
    ∑ s ∈ Finset.Ico 1 n, ((s.factorial : ℝ)⁻¹) * r ^ s ≤ Real.exp r - 1 := by
  have hsplit := Finset.sum_range_add_sum_Ico (fun s : ℕ ↦ r ^ s / (s.factorial : ℝ)) hn
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one] at hsplit
  have hle := Real.sum_le_exp_of_nonneg hr n
  have hshift : ∑ s ∈ Finset.Ico 1 n, ((s.factorial : ℝ)⁻¹) * r ^ s =
      ∑ s ∈ Finset.Ico 1 n, r ^ s / (s.factorial : ℝ) :=
    Finset.sum_congr rfl fun s _ ↦ by rw [div_eq_mul_inv, mul_comm]
  rw [hshift]
  linarith

private lemma sum_range_mul_pow_le_exp (r : ℝ) (hr : 0 ≤ r) (k : ℕ) :
    ∑ s ∈ Finset.range (k + 1), ((s.factorial : ℝ)⁻¹) * (s : ℝ) * r ^ (s - 1) ≤ Real.exp r := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  have hshift : ∑ i ∈ Finset.range k,
      (((i + 1).factorial : ℝ)⁻¹) * ((i + 1 : ℕ) : ℝ) * r ^ ((i + 1) - 1) =
      ∑ i ∈ Finset.range k, r ^ i / (i.factorial : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel, mul_inv]
    have hi : ((i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    field_simp [hi]
  rw [hshift]
  exact Real.sum_le_exp_of_nonneg hr k

private lemma sum_Ico_one_mul_pow_le_exp (r : ℝ) (hr : 0 ≤ r) (k : ℕ) :
    ∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹) * (s : ℝ) * r ^ (s - 1) ≤ Real.exp r := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (fun s hs ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2) fun s _ _ ↦ ?_).trans
    (sum_range_mul_pow_le_exp r hr k)
  exact mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (pow_nonneg hr _)

end Helpers

/-! ### Classical Hölder variation of proposal polynomials -/

section ClassicalHolder

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

namespace TensorPower

/-- Algebraic tensor-power telescoping difference bound for an admissible norm family `ν`:
`ν s (u^{⊗ s} - v^{⊗ s}) ≤ s * max ‖u‖ ‖v‖ ^ (s - 1) * ‖u - v‖`. -/
theorem norm_tprodPow_sub_tprodPow_le {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)}
    (hν : IsAdmissibleNorm ν) (s : ℕ) (u v : V) :
    ν s (_root_.TensorPower.tprodPow ℝ s u - _root_.TensorPower.tprodPow ℝ s v) ≤
      (s : ℝ) * max ‖u‖ ‖v‖ ^ (s - 1) * ‖u - v‖ := by
  induction s with
  | zero =>
    rw [tprodPow_zero_eq_gOne u, tprodPow_zero_eq_gOne v, sub_self, map_zero, Nat.cast_zero,
      zero_mul, zero_mul]
  | succ s ih =>
    have hsplit (x : V) : _root_.TensorPower.tprodPow ℝ (s + 1) x =
        GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V)
          (_root_.TensorPower.tprodPow ℝ s x) (_root_.TensorPower.tprodPow ℝ 1 x) := by
      rw [_root_.TensorPower.tprodPow_def, _root_.TensorPower.tprodPow_def,
        _root_.TensorPower.tprodPow_def, _root_.TensorPower.tprod_mul_tprod]
      congr 1; ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · change x = Fin.append (fun _ ↦ x) (fun _ ↦ x) (Fin.natAdd s 0); rw [Fin.append_right]
      · change x = Fin.append (fun _ ↦ x) (fun _ ↦ x) (Fin.castAdd 1 j); rw [Fin.append_left]
    have hdiff1 : _root_.TensorPower.tprodPow ℝ 1 u - _root_.TensorPower.tprodPow ℝ 1 v =
        _root_.TensorPower.tprodPow ℝ 1 (u - v) := by
      apply (PiTensorProduct.subsingletonEquiv (R := ℝ) (s := fun _ : Fin 1 ↦ V) 0).injective
      simp [_root_.TensorPower.tprodPow_def]
    have hdecomp :
        _root_.TensorPower.tprodPow ℝ (s + 1) u - _root_.TensorPower.tprodPow ℝ (s + 1) v =
        GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V)
          (_root_.TensorPower.tprodPow ℝ s u - _root_.TensorPower.tprodPow ℝ s v)
          (_root_.TensorPower.tprodPow ℝ 1 u) +
        GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V)
          (_root_.TensorPower.tprodPow ℝ s v) (_root_.TensorPower.tprodPow ℝ 1 (u - v)) := by
      rw [hsplit u, hsplit v, ← hdiff1]
      simp_rw [_root_.TensorPower.gMul_eq_coe_linearMap]
      simp only [map_sub, LinearMap.sub_apply]
      abel
    rw [hdecomp]
    refine (map_add_le_add (ν (s + 1)) _ _).trans ?_
    rw [hν.mul_eq, hν.mul_eq, hν.tprodPow_eq, hν.tprodPow_eq, hν.tprodPow_eq, pow_one, pow_one]
    let m := max ‖u‖ ‖v‖
    have h1 : ν s (_root_.TensorPower.tprodPow ℝ s u - _root_.TensorPower.tprodPow ℝ s v) * ‖u‖ ≤
        (s : ℝ) * m ^ s * ‖u - v‖ := by
      cases s with
      | zero =>
        have h0 :
            ν 0 (_root_.TensorPower.tprodPow ℝ 0 u -
              _root_.TensorPower.tprodPow ℝ 0 v) = 0 := by
          rw [tprodPow_zero_eq_gOne u, tprodPow_zero_eq_gOne v, sub_self, map_zero]
        simp [h0]
      | succ s' =>
        calc
          ν (s' + 1) (_root_.TensorPower.tprodPow ℝ (s' + 1) u -
              _root_.TensorPower.tprodPow ℝ (s' + 1) v) * ‖u‖
            ≤ ((s' + 1 : ℕ) * m ^ s' * ‖u - v‖) * m :=
              mul_le_mul ih (le_max_left ‖u‖ ‖v‖) (norm_nonneg u) (by positivity)
          _ = (s' + 1 : ℕ) * m ^ (s' + 1) * ‖u - v‖ := by rw [pow_succ]; ring
    have h2 : ‖v‖ ^ s * ‖u - v‖ ≤ m ^ s * ‖u - v‖ := by
      have : ‖v‖ ≤ m := le_max_right _ _; gcongr
    calc
      ν s (_root_.TensorPower.tprodPow ℝ s u - _root_.TensorPower.tprodPow ℝ s v) * ‖u‖ +
          ‖v‖ ^ s * ‖u - v‖
        ≤ (s : ℝ) * m ^ s * ‖u - v‖ + m ^ s * ‖u - v‖ := add_le_add h1 h2
      _ = ((s + 1 : ℕ) : ℝ) * m ^ ((s + 1) - 1) * ‖u - v‖ := by
          rw [Nat.cast_succ, Nat.add_sub_cancel]; ring

end TensorPower

namespace SteinJet

variable {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {S : Set V} {k : ℕ}

/-- Evaluation-point variation bound for proposal polynomials:
`‖Ψ_x(y) - Ψ_x(z)‖ ≤ exp(r₁) * ‖ψ‖ * ‖y - z‖`, where `r₁ = max ‖x - z‖ ‖x - y‖`. -/
theorem norm_proposalPoly_sub_right_le {hν : TensorPower.IsAdmissibleNorm ν}
    {γ : ℝ} {ψ : SteinJet ν S W k} (hψ : ψ.IsSteinLip hν γ) (x : S) (y z : V) :
    ‖ψ.proposalPoly x y - ψ.proposalPoly x z‖ ≤
      Real.exp (max ‖(x : V) - z‖ ‖(x : V) - y‖) * ψ.steinLipNorm hν γ * ‖y - z‖ := by
  let r₁ := max ‖(x : V) - z‖ ‖(x : V) - y‖
  have hr₁_eq : max ‖y - (x : V)‖ ‖z - (x : V)‖ = r₁ := by
    rw [norm_sub_rev y (x : V), norm_sub_rev z (x : V), max_comm]
  have hsub : ψ.proposalPoly x y - ψ.proposalPoly x z =
      ∑ s ∈ Finset.range (k + 1), ((s.factorial : ℝ)⁻¹) •
        (ψ.deriv s x).evalTensor
          (TensorPower.tprodPow ℝ s (y - (x : V)) - TensorPower.tprodPow ℝ s (z - (x : V))) := by
    rw [proposalPoly_def, proposalPoly_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [TensorPower.SymmetricCLM.evalTensor_tensor_sub, smul_sub]
  rw [hsub]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ s ∈ Finset.range (k + 1),
        ‖((s.factorial : ℝ)⁻¹) • (ψ.deriv s x).evalTensor
          (TensorPower.tprodPow ℝ s (y - (x : V)) - TensorPower.tprodPow ℝ s (z - (x : V)))‖
      ≤ ∑ s ∈ Finset.range (k + 1),
          ((s.factorial : ℝ)⁻¹) * (ψ.steinLipNorm hν γ *
            ((s : ℝ) * r₁ ^ (s - 1) * ‖y - z‖)) := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hs_le : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        have h1 : ‖(ψ.deriv s x).evalTensor
            (TensorPower.tprodPow ℝ s (y - (x : V)) - TensorPower.tprodPow ℝ s (z - (x : V)))‖ ≤
            ‖ψ.deriv s x‖ * ((s : ℝ) * r₁ ^ (s - 1) * ‖y - z‖) := by
          refine ((ψ.deriv s x).norm_evalTensor_le _).trans ?_
          rw [← hr₁_eq, show y - z = (y - (x : V)) - (z - (x : V)) by abel]
          exact mul_le_mul_of_nonneg_left
            (TensorPower.norm_tprodPow_sub_tprodPow_le hν s _ _) (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left
          (h1.trans (mul_le_mul_of_nonneg_right (norm_deriv_le_steinLipNorm hψ hs_le x)
            (by positivity))) (by positivity)
    _ = (∑ s ∈ Finset.range (k + 1), ((s.factorial : ℝ)⁻¹) * (s : ℝ) * r₁ ^ (s - 1)) *
          ψ.steinLipNorm hν γ * ‖y - z‖ := by
        simp_rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    _ ≤ Real.exp r₁ * ψ.steinLipNorm hν γ * ‖y - z‖ := by
        have := sum_range_mul_pow_le_exp r₁ (le_max_of_le_left (norm_nonneg _)) k
        have := ψ.steinLipNorm_nonneg hν γ
        gcongr

/-- Exact 4-term algebraic decomposition of `Ψ_x(z) - Ψ_w(z)` for any `x, w : S` and `z : V`. -/
theorem proposalPoly_sub_left_eq (hν : TensorPower.IsAdmissibleNorm ν)
    (ψ : SteinJet ν S W k) (x w : S) (z : V) :
    ψ.proposalPoly x z - ψ.proposalPoly w z =
      (ψ.evalZero x - ψ.evalZero w) +
      (∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹) •
        (ψ.taylorRemainder hν s w x).evalTensor (TensorPower.tprodPow ℝ s (z - (x : V)))) +
      (∑ s ∈ Finset.Ico 1 (k + 1), ∑ j ∈ Finset.Ico 1 (k - s + 1),
        (((s.factorial : ℝ)⁻¹) * ((j.factorial : ℝ)⁻¹)) •
          (ψ.deriv (s + j) w).evalTensor
            (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V)
              (TensorPower.tprodPow ℝ s (z - (x : V)))
              (TensorPower.tprodPow ℝ j ((x : V) - (w : V))))) +
      (∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹) •
        (ψ.deriv s w).evalTensor
          (TensorPower.tprodPow ℝ s (z - (x : V)) - TensorPower.tprodPow ℝ s (z - (w : V)))) := by
  have hsplit (p : S) : ψ.proposalPoly p z = ψ.evalZero p +
      ∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹) •
        (ψ.deriv s p).evalTensor (TensorPower.tprodPow ℝ s (z - (p : V))) := by
    rw [proposalPoly_def, evalZero_def]
    have hs := Finset.sum_range_add_sum_Ico
      (fun s ↦ ((s.factorial : ℝ)⁻¹) •
        (ψ.deriv s p).evalTensor (TensorPower.tprodPow ℝ s (z - (p : V))))
      (show 1 ≤ k + 1 by omega)
    rw [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one,
      one_smul, tprodPow_zero_eq_gOne] at hs
    exact hs.symm
  have hrem_expand :
      ∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹) •
        (ψ.taylorRemainder hν s w x).evalTensor (TensorPower.tprodPow ℝ s (z - (x : V))) =
      ∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹) •
        (ψ.deriv s x).evalTensor (TensorPower.tprodPow ℝ s (z - (x : V))) -
      ∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹) •
        (ψ.deriv s w).evalTensor (TensorPower.tprodPow ℝ s (z - (x : V))) -
      ∑ s ∈ Finset.Ico 1 (k + 1), ∑ j ∈ Finset.Ico 1 (k - s + 1),
        (((s.factorial : ℝ)⁻¹) * ((j.factorial : ℝ)⁻¹)) •
          (ψ.deriv (s + j) w).evalTensor
            (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V)
              (TensorPower.tprodPow ℝ s (z - (x : V)))
              (TensorPower.tprodPow ℝ j ((x : V) - (w : V)))) := by
    simp only [evalTensor_taylorRemainder, smul_sub, Finset.sum_sub_distrib]
    have hinner :
        ∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹) •
          ∑ j ∈ Finset.range (k - s + 1), ((j.factorial : ℝ)⁻¹) •
            (ψ.deriv (s + j) w).evalTensor
              (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V)
                (TensorPower.tprodPow ℝ s (z - (x : V)))
                (TensorPower.tprodPow ℝ j ((x : V) - (w : V)))) =
        ∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹) •
          (ψ.deriv s w).evalTensor (TensorPower.tprodPow ℝ s (z - (x : V))) +
        ∑ s ∈ Finset.Ico 1 (k + 1), ∑ j ∈ Finset.Ico 1 (k - s + 1),
          (((s.factorial : ℝ)⁻¹) * ((j.factorial : ℝ)⁻¹)) •
            (ψ.deriv (s + j) w).evalTensor
              (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V)
                (TensorPower.tprodPow ℝ s (z - (x : V)))
                (TensorPower.tprodPow ℝ j ((x : V) - (w : V)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsplit_j := Finset.sum_range_add_sum_Ico
        (fun j ↦ ((j.factorial : ℝ)⁻¹) • (ψ.deriv (s + j) w).evalTensor
          (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V)
            (TensorPower.tprodPow ℝ s (z - (x : V)))
            (TensorPower.tprodPow ℝ j ((x : V) - (w : V)))))
        (show 1 ≤ k - s + 1 by omega)
      rw [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one,
        one_smul, gMul_tprodPow_zero, ψ.evalTensor_deriv_cast (add_zero s).symm w] at hsplit_j
      rw [← hsplit_j, smul_add, Finset.smul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _
    rw [hinner]; abel
  have h4 :
      ∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹) •
        (ψ.deriv s w).evalTensor
          (TensorPower.tprodPow ℝ s (z - (x : V)) - TensorPower.tprodPow ℝ s (z - (w : V))) =
      ∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹) •
        (ψ.deriv s w).evalTensor (TensorPower.tprodPow ℝ s (z - (x : V))) -
      ∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹) •
        (ψ.deriv s w).evalTensor (TensorPower.tprodPow ℝ s (z - (w : V))) := by
    simp only [TensorPower.SymmetricCLM.evalTensor_tensor_sub, smul_sub, Finset.sum_sub_distrib]
  rw [hsplit x, hsplit w, hrem_expand, h4]; abel

/-- First-term basepoint variation bound: for `x, w : S` with `‖x - w‖ ≤ 1` and `γ > 1`,
`‖ψ.evalZero x - ψ.evalZero w‖ ≤ exp 1 * ‖ψ‖ * ‖w - x‖`. -/
theorem norm_evalZero_sub_le {hν : TensorPower.IsAdmissibleNorm ν}
    {γ : ℝ} (hγ : 1 < γ) {ψ : SteinJet ν S W k} (hψ : ψ.IsSteinLip hν γ)
    {x w : S} (hxw : ‖(x : V) - (w : V)‖ ≤ 1) :
    ‖ψ.evalZero x - ψ.evalZero w‖ ≤ Real.exp 1 * ψ.steinLipNorm hν γ * ‖(w : V) - (x : V)‖ := by
  have hdecomp : ψ.evalZero x - ψ.evalZero w =
      (ψ.taylorRemainder hν 0 w x).evalTensor
        (GradedMonoid.GOne.one (A := fun n ↦ ⨂[ℝ]^n V)) +
      ∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹) •
        (ψ.deriv s w).evalTensor (TensorPower.tprodPow ℝ s ((x : V) - (w : V))) := by
    rw [evalTensor_taylorRemainder_zero_gOne hν, proposalPoly_def]
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun s ↦ ((s.factorial : ℝ)⁻¹) •
        (ψ.deriv s w).evalTensor (TensorPower.tprodPow ℝ s ((x : V) - (w : V))))
      (show 1 ≤ k + 1 by omega)
    rw [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one,
      one_smul, tprodPow_zero_eq_gOne, ← evalZero_def] at hsplit
    rw [← hsplit]; abel
  have hrem_norm : ‖(ψ.taylorRemainder hν 0 w x).evalTensor
      (GradedMonoid.GOne.one (A := fun n ↦ ⨂[ℝ]^n V))‖ ≤
      ψ.steinLipNorm hν γ * ‖(w : V) - (x : V)‖ := by
    have h1 := norm_taylorRemainder_le_steinLipNorm hψ (Nat.zero_le k) w x
    have h2 : ‖(ψ.taylorRemainder hν 0 w x).evalTensor
        (GradedMonoid.GOne.one (A := fun n ↦ ⨂[ℝ]^n V))‖ = ‖ψ.taylorRemainder hν 0 w x‖ :=
      (TensorPower.SymmetricCLM.levelZeroLinearIsometryEquiv hν).norm_map
        (ψ.taylorRemainder hν 0 w x)
    have hrpow : ‖(x : V) - (w : V)‖ ^ γ ≤ ‖(w : V) - (x : V)‖ := by
      calc
        ‖(x : V) - (w : V)‖ ^ γ ≤ ‖(x : V) - (w : V)‖ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hxw zero_le_one hγ.le
        _ = ‖(w : V) - (x : V)‖ := by rw [Real.rpow_one, norm_sub_rev]
    rw [Nat.cast_zero, sub_zero, ← h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hrpow (ψ.steinLipNorm_nonneg hν γ))
  have hsum_norm :
      ‖∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹) •
        (ψ.deriv s w).evalTensor (TensorPower.tprodPow ℝ s ((x : V) - (w : V)))‖ ≤
      (ψ.steinLipNorm hν γ * ∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹)) *
        ‖(w : V) - (x : V)‖ := by
    simpa only [pow_one, norm_sub_rev] using norm_sum_Ico_deriv_tprodPow_le hψ 1 w hxw
  have hsum_exp : (1 : ℝ) + ∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹) ≤ Real.exp 1 := by
    have := sum_Ico_one_pow_div_factorial_le 1 zero_le_one (k + 1) (by omega)
    simp only [one_pow, mul_one] at this; linarith
  rw [hdecomp]
  calc
    ‖(ψ.taylorRemainder hν 0 w x).evalTensor
        (GradedMonoid.GOne.one (A := fun n ↦ ⨂[ℝ]^n V)) +
      ∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹) •
        (ψ.deriv s w).evalTensor (TensorPower.tprodPow ℝ s ((x : V) - (w : V)))‖
      ≤ _ := norm_add_le _ _
    _ ≤ ψ.steinLipNorm hν γ * ‖(w : V) - (x : V)‖ +
          (ψ.steinLipNorm hν γ * ∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹)) *
            ‖(w : V) - (x : V)‖ := add_le_add hrem_norm hsum_norm
    _ = ((1 : ℝ) + ∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹)) *
          ψ.steinLipNorm hν γ * ‖(w : V) - (x : V)‖ := by ring
    _ ≤ Real.exp 1 * ψ.steinLipNorm hν γ * ‖(w : V) - (x : V)‖ := by
        have := ψ.steinLipNorm_nonneg hν γ; gcongr

/-- Second-term basepoint variation bound: for `1 ≤ k`, `γ ∈ Set.Ioc (k : ℝ) (k + 1)`, and
`x, w : S` with `‖w - x‖ ≤ 1`,
`∑ s ∈ Finset.Ico 1 (k + 1), (s!)⁻¹ * ‖R^ψ_s(w, x)[(z - x)^{⊗ s}]‖ ≤
  (exp ‖z - x‖ - 1) * ‖ψ‖ * ‖w - x‖ ^ (γ - k)`. -/
theorem norm_sum_taylorRemainder_proposal_le {hν : TensorPower.IsAdmissibleNorm ν}
    (hk : 1 ≤ k) {γ : ℝ} (hγ : γ ∈ Set.Ioc (k : ℝ) (k + 1))
    {ψ : SteinJet ν S W k} (hψ : ψ.IsSteinLip hν γ)
    {x w : S} (hxw : ‖(x : V) - (w : V)‖ ≤ 1) (z : V) :
    ∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹) *
        ‖(ψ.taylorRemainder hν s w x).evalTensor (TensorPower.tprodPow ℝ s (z - (x : V)))‖ ≤
      (Real.exp ‖z - (x : V)‖ - 1) * ψ.steinLipNorm hν γ *
        ‖(w : V) - (x : V)‖ ^ (γ - (k : ℝ)) := by
  have hwx : ‖(w : V) - (x : V)‖ ≤ 1 := by rwa [norm_sub_rev]
  have h1 : ∀ s ∈ Finset.Ico 1 (k + 1),
      ((s.factorial : ℝ)⁻¹) *
        ‖(ψ.taylorRemainder hν s w x).evalTensor (TensorPower.tprodPow ℝ s (z - (x : V)))‖ ≤
      ((s.factorial : ℝ)⁻¹) * ‖z - (x : V)‖ ^ s *
        (ψ.steinLipNorm hν γ * ‖(w : V) - (x : V)‖ ^ (γ - (k : ℝ))) := fun s hs ↦ by
    have hs_le : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hs).2
    have hrem := norm_taylorRemainder_le_steinLipNorm hψ hs_le w x
    rw [norm_sub_rev (x : V) (w : V)] at hrem
    have hpow : ‖(w : V) - (x : V)‖ ^ (γ - (s : ℝ)) ≤ ‖(w : V) - (x : V)‖ ^ (γ - (k : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hwx (sub_pos.mpr hγ.1).le
        (by have : (s : ℝ) ≤ k := Nat.cast_le.mpr hs_le; linarith)
    calc
      ((s.factorial : ℝ)⁻¹) *
          ‖(ψ.taylorRemainder hν s w x).evalTensor (TensorPower.tprodPow ℝ s (z - (x : V)))‖
        ≤ ((s.factorial : ℝ)⁻¹) * (‖ψ.taylorRemainder hν s w x‖ * ‖z - (x : V)‖ ^ s) := by
          have hle := (ψ.taylorRemainder hν s w x).norm_evalTensor_le
            (TensorPower.tprodPow ℝ s (z - (x : V)))
          rw [hν.tprodPow_eq] at hle
          exact mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ ((s.factorial : ℝ)⁻¹) *
            ((ψ.steinLipNorm hν γ * ‖(w : V) - (x : V)‖ ^ (γ - (s : ℝ))) * ‖z - (x : V)‖ ^ s) := by
          gcongr
      _ ≤ ((s.factorial : ℝ)⁻¹) *
            ((ψ.steinLipNorm hν γ * ‖(w : V) - (x : V)‖ ^ (γ - (k : ℝ))) * ‖z - (x : V)‖ ^ s) := by
          have := ψ.steinLipNorm_nonneg hν γ; gcongr
      _ = ((s.factorial : ℝ)⁻¹) * ‖z - (x : V)‖ ^ s *
            (ψ.steinLipNorm hν γ * ‖(w : V) - (x : V)‖ ^ (γ - (k : ℝ))) := by ring
  calc
    ∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹) *
        ‖(ψ.taylorRemainder hν s w x).evalTensor (TensorPower.tprodPow ℝ s (z - (x : V)))‖
      ≤ (∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹) * ‖z - (x : V)‖ ^ s) *
          (ψ.steinLipNorm hν γ * ‖(w : V) - (x : V)‖ ^ (γ - (k : ℝ))) := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum h1
    _ ≤ (Real.exp ‖z - (x : V)‖ - 1) * ψ.steinLipNorm hν γ *
          ‖(w : V) - (x : V)‖ ^ (γ - (k : ℝ)) := by
        have hexp := sum_Ico_one_pow_div_factorial_le ‖z - (x : V)‖ (norm_nonneg _) (k + 1)
          (by omega)
        have hnonneg : 0 ≤ ψ.steinLipNorm hν γ * ‖(w : V) - (x : V)‖ ^ (γ - (k : ℝ)) :=
          mul_nonneg (ψ.steinLipNorm_nonneg hν γ) (Real.rpow_nonneg (norm_nonneg _) _)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hexp hnonneg

/-- Third-term basepoint variation bound: for `x, w : S` with `‖x - w‖ ≤ 1`,
`∑ s ∈ Finset.Ico 1 (k + 1), ∑ j ∈ Finset.Ico 1 (k - s + 1), ((s!)⁻¹ * (j!)⁻¹) *
  ‖ψ^{(s+j)}(w)[(z - x)^{⊗ s} ⊗ (x - w)^{⊗ j}]‖ ≤
    (exp ‖z - x‖ - 1) * (exp 1 - 1) * ‖ψ‖ * ‖x - w‖`. -/
theorem norm_sum_double_deriv_proposal_le {hν : TensorPower.IsAdmissibleNorm ν}
    {γ : ℝ} {ψ : SteinJet ν S W k} (hψ : ψ.IsSteinLip hν γ)
    {x w : S} (hxw : ‖(x : V) - (w : V)‖ ≤ 1) (z : V) :
    ∑ s ∈ Finset.Ico 1 (k + 1), ∑ j ∈ Finset.Ico 1 (k - s + 1),
        (((s.factorial : ℝ)⁻¹) * ((j.factorial : ℝ)⁻¹)) *
          ‖(ψ.deriv (s + j) w).evalTensor
            (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V)
              (TensorPower.tprodPow ℝ s (z - (x : V)))
              (TensorPower.tprodPow ℝ j ((x : V) - (w : V))))‖ ≤
      (Real.exp ‖z - (x : V)‖ - 1) * (Real.exp 1 - 1) * ψ.steinLipNorm hν γ *
        ‖(x : V) - (w : V)‖ := by
  have hexp1 : ∀ s : ℕ, ∑ j ∈ Finset.Ico 1 (k - s + 1), ((j.factorial : ℝ)⁻¹) ≤ Real.exp 1 - 1 :=
    fun s ↦ by simpa using sum_Ico_one_pow_div_factorial_le 1 zero_le_one (k - s + 1) (by omega)
  have hinner : ∀ s ∈ Finset.Ico 1 (k + 1),
      ∑ j ∈ Finset.Ico 1 (k - s + 1),
        (((s.factorial : ℝ)⁻¹) * ((j.factorial : ℝ)⁻¹)) *
          ‖(ψ.deriv (s + j) w).evalTensor
            (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V)
              (TensorPower.tprodPow ℝ s (z - (x : V)))
              (TensorPower.tprodPow ℝ j ((x : V) - (w : V))))‖ ≤
      ((s.factorial : ℝ)⁻¹) * ‖z - (x : V)‖ ^ s *
        ((Real.exp 1 - 1) * ψ.steinLipNorm hν γ * ‖(x : V) - (w : V)‖) := fun s hs ↦ by
    have h1 : ∀ j ∈ Finset.Ico 1 (k - s + 1),
        (((s.factorial : ℝ)⁻¹) * ((j.factorial : ℝ)⁻¹)) *
          ‖(ψ.deriv (s + j) w).evalTensor
            (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V)
              (TensorPower.tprodPow ℝ s (z - (x : V)))
              (TensorPower.tprodPow ℝ j ((x : V) - (w : V))))‖ ≤
        ((j.factorial : ℝ)⁻¹) *
          (((s.factorial : ℝ)⁻¹) * ‖z - (x : V)‖ ^ s * ψ.steinLipNorm hν γ *
            ‖(x : V) - (w : V)‖) := fun j hj ↦ by
      have hsj : s + j ≤ k := by
        have := (Finset.mem_Ico.mp hs).2; have := (Finset.mem_Ico.mp hj).2; omega
      have hpow : ‖(x : V) - (w : V)‖ ^ j ≤ ‖(x : V) - (w : V)‖ := by
        simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg _) hxw (Finset.mem_Ico.mp hj).1
      calc
        (((s.factorial : ℝ)⁻¹) * ((j.factorial : ℝ)⁻¹)) *
            ‖(ψ.deriv (s + j) w).evalTensor
              (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V)
                (TensorPower.tprodPow ℝ s (z - (x : V)))
                (TensorPower.tprodPow ℝ j ((x : V) - (w : V))))‖
          ≤ (((s.factorial : ℝ)⁻¹) * ((j.factorial : ℝ)⁻¹)) *
              (‖ψ.deriv (s + j) w‖ * (‖z - (x : V)‖ ^ s * ‖(x : V) - (w : V)‖ ^ j)) := by
            have hle := (ψ.deriv (s + j) w).norm_evalTensor_le
              (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V)
                (TensorPower.tprodPow ℝ s (z - (x : V)))
                (TensorPower.tprodPow ℝ j ((x : V) - (w : V))))
            rw [hν.mul_eq, hν.tprodPow_eq, hν.tprodPow_eq] at hle
            exact mul_le_mul_of_nonneg_left hle (by positivity)
        _ ≤ (((s.factorial : ℝ)⁻¹) * ((j.factorial : ℝ)⁻¹)) *
              (ψ.steinLipNorm hν γ * (‖z - (x : V)‖ ^ s * ‖(x : V) - (w : V)‖)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul (norm_deriv_le_steinLipNorm hψ hsj w)
              (mul_le_mul_of_nonneg_left hpow (pow_nonneg (norm_nonneg _) _))
              (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))
              (ψ.steinLipNorm_nonneg hν γ)) (by positivity)
        _ = ((j.factorial : ℝ)⁻¹) *
              (((s.factorial : ℝ)⁻¹) * ‖z - (x : V)‖ ^ s * ψ.steinLipNorm hν γ *
                ‖(x : V) - (w : V)‖) := by ring
    calc
      ∑ j ∈ Finset.Ico 1 (k - s + 1), _
        ≤ (∑ j ∈ Finset.Ico 1 (k - s + 1), ((j.factorial : ℝ)⁻¹)) *
            (((s.factorial : ℝ)⁻¹) * ‖z - (x : V)‖ ^ s * ψ.steinLipNorm hν γ *
              ‖(x : V) - (w : V)‖) := by rw [Finset.sum_mul]; exact Finset.sum_le_sum h1
      _ ≤ (Real.exp 1 - 1) * (((s.factorial : ℝ)⁻¹) * ‖z - (x : V)‖ ^ s *
            ψ.steinLipNorm hν γ * ‖(x : V) - (w : V)‖) := by
          have := ψ.steinLipNorm_nonneg hν γ
          have : 0 ≤ ((s.factorial : ℝ)⁻¹) * ‖z - (x : V)‖ ^ s * ψ.steinLipNorm hν γ *
              ‖(x : V) - (w : V)‖ := by positivity
          gcongr; exact hexp1 s
      _ = ((s.factorial : ℝ)⁻¹) * ‖z - (x : V)‖ ^ s *
            ((Real.exp 1 - 1) * ψ.steinLipNorm hν γ * ‖(x : V) - (w : V)‖) := by ring
  have hexp1_nonneg : 0 ≤ Real.exp 1 - 1 := by linarith [Real.one_le_exp zero_le_one]
  calc
    ∑ s ∈ Finset.Ico 1 (k + 1), ∑ j ∈ Finset.Ico 1 (k - s + 1), _
      ≤ (∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹) * ‖z - (x : V)‖ ^ s) *
          ((Real.exp 1 - 1) * ψ.steinLipNorm hν γ * ‖(x : V) - (w : V)‖) := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum hinner
    _ ≤ (Real.exp ‖z - (x : V)‖ - 1) * (Real.exp 1 - 1) * ψ.steinLipNorm hν γ *
          ‖(x : V) - (w : V)‖ := by
        have hexpz := sum_Ico_one_pow_div_factorial_le ‖z - (x : V)‖ (norm_nonneg _) (k + 1)
          (by omega)
        have hnonneg : 0 ≤ (Real.exp 1 - 1) * ψ.steinLipNorm hν γ * ‖(x : V) - (w : V)‖ :=
          mul_nonneg (mul_nonneg hexp1_nonneg (ψ.steinLipNorm_nonneg hν γ)) (norm_nonneg _)
        exact (mul_le_mul_of_nonneg_right hexpz hnonneg).trans_eq (by ring)

/-- Fourth-term basepoint variation bound: for `x, w : S` and `z : V` with
`r₂ = max ‖z - w‖ ‖z - x‖`,
`∑ s ∈ Finset.Ico 1 (k + 1), (s!)⁻¹ * ‖ψ^{(s)}(w)[(z - x)^{⊗ s} - (z - w)^{⊗ s}]‖ ≤
  exp r₂ * ‖ψ‖ * ‖x - w‖`. -/
theorem norm_sum_deriv_tprodPow_sub_le {hν : TensorPower.IsAdmissibleNorm ν}
    {γ : ℝ} {ψ : SteinJet ν S W k} (hψ : ψ.IsSteinLip hν γ) (x w : S) (z : V) :
    ∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹) *
        ‖(ψ.deriv s w).evalTensor
          (TensorPower.tprodPow ℝ s (z - (x : V)) - TensorPower.tprodPow ℝ s (z - (w : V)))‖ ≤
      Real.exp (max ‖z - (w : V)‖ ‖z - (x : V)‖) * ψ.steinLipNorm hν γ * ‖(x : V) - (w : V)‖ := by
  let r₂ := max ‖z - (w : V)‖ ‖z - (x : V)‖
  have hr₂_eq : max ‖z - (x : V)‖ ‖z - (w : V)‖ = r₂ := max_comm _ _
  have hdiff : ‖(z - (x : V)) - (z - (w : V))‖ = ‖(x : V) - (w : V)‖ := by
    rw [show (z - (x : V)) - (z - (w : V)) = -((x : V) - (w : V)) by abel, norm_neg]
  calc
    ∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹) *
        ‖(ψ.deriv s w).evalTensor
          (TensorPower.tprodPow ℝ s (z - (x : V)) - TensorPower.tprodPow ℝ s (z - (w : V)))‖
      ≤ (∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹) * (s : ℝ) * r₂ ^ (s - 1)) *
          ψ.steinLipNorm hν γ * ‖(x : V) - (w : V)‖ := by
        simp_rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hs_le : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hs).2
        have h1 : ‖(ψ.deriv s w).evalTensor
            (TensorPower.tprodPow ℝ s (z - (x : V)) - TensorPower.tprodPow ℝ s (z - (w : V)))‖ ≤
            ‖ψ.deriv s w‖ * ((s : ℝ) * r₂ ^ (s - 1) * ‖(x : V) - (w : V)‖) := by
          refine ((ψ.deriv s w).norm_evalTensor_le _).trans ?_
          rw [← hr₂_eq, ← hdiff]
          exact mul_le_mul_of_nonneg_left
            (TensorPower.norm_tprodPow_sub_tprodPow_le hν s _ _) (norm_nonneg _)
        calc
          ((s.factorial : ℝ)⁻¹) * ‖(ψ.deriv s w).evalTensor _‖
            ≤ ((s.factorial : ℝ)⁻¹) * (ψ.steinLipNorm hν γ *
                ((s : ℝ) * r₂ ^ (s - 1) * ‖(x : V) - (w : V)‖)) :=
              mul_le_mul_of_nonneg_left
                (h1.trans (mul_le_mul_of_nonneg_right (norm_deriv_le_steinLipNorm hψ hs_le w)
                  (by positivity))) (by positivity)
          _ = ((s.factorial : ℝ)⁻¹) * (s : ℝ) * r₂ ^ (s - 1) *
                ψ.steinLipNorm hν γ * ‖(x : V) - (w : V)‖ := by ring
    _ ≤ Real.exp r₂ * ψ.steinLipNorm hν γ * ‖(x : V) - (w : V)‖ := by
        have := sum_Ico_one_mul_pow_le_exp r₂ (le_max_of_le_left (norm_nonneg _)) k
        have := ψ.steinLipNorm_nonneg hν γ
        gcongr

/-- Basepoint variation bound for proposal polynomials: for `1 ≤ k`, `γ ∈ Set.Ioc (k : ℝ) (k + 1)`,
and `x, w : S` with `‖x - w‖ ≤ 1`,
`‖Ψ_x(z) - Ψ_w(z)‖ ≤ (exp r₂ + exp (1 + ‖z - x‖)) * ‖ψ‖ * ‖x - w‖ ^ (γ - k)`,
where `r₂ = max ‖z - w‖ ‖z - x‖`. -/
theorem norm_proposalPoly_sub_left_le {hν : TensorPower.IsAdmissibleNorm ν}
    (hk : 1 ≤ k) {γ : ℝ} (hγ : γ ∈ Set.Ioc (k : ℝ) (k + 1))
    {ψ : SteinJet ν S W k} (hψ : ψ.IsSteinLip hν γ)
    {x w : S} (hxw : ‖(x : V) - (w : V)‖ ≤ 1) (z : V) :
    ‖ψ.proposalPoly x z - ψ.proposalPoly w z‖ ≤
      (Real.exp (max ‖z - (w : V)‖ ‖z - (x : V)‖) + Real.exp (1 + ‖z - (x : V)‖)) *
        ψ.steinLipNorm hν γ * ‖(x : V) - (w : V)‖ ^ (γ - (k : ℝ)) := by
  have h1_lt_γ : (1 : ℝ) < γ := lt_of_le_of_lt (by exact_mod_cast hk) hγ.1
  have hpow_le : ‖(x : V) - (w : V)‖ ≤ ‖(x : V) - (w : V)‖ ^ (γ - (k : ℝ)) := by
    have hp := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hxw (sub_pos.mpr hγ.1).le
      (show γ - (k : ℝ) ≤ 1 by linarith [hγ.2])
    simpa only [Real.rpow_one] using hp
  have hM := ψ.steinLipNorm_nonneg hν γ
  have ht1 : ‖ψ.evalZero x - ψ.evalZero w‖ ≤
      Real.exp 1 * ψ.steinLipNorm hν γ * ‖(x : V) - (w : V)‖ ^ (γ - (k : ℝ)) := by
    have h := norm_evalZero_sub_le h1_lt_γ hψ hxw
    rw [norm_sub_rev (w : V) (x : V)] at h
    exact h.trans (mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (Real.exp_pos 1).le hM))
  have ht2 : ‖∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹) •
        (ψ.taylorRemainder hν s w x).evalTensor (TensorPower.tprodPow ℝ s (z - (x : V)))‖ ≤
      (Real.exp ‖z - (x : V)‖ - 1) * ψ.steinLipNorm hν γ *
        ‖(x : V) - (w : V)‖ ^ (γ - (k : ℝ)) := by
    refine (norm_sum_le _ _).trans ?_
    have h := norm_sum_taylorRemainder_proposal_le hk hγ hψ hxw z
    rw [norm_sub_rev (w : V) (x : V)] at h
    exact (Finset.sum_le_sum fun s _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]).trans h
  have ht3 : ‖∑ s ∈ Finset.Ico 1 (k + 1), ∑ j ∈ Finset.Ico 1 (k - s + 1),
        (((s.factorial : ℝ)⁻¹) * ((j.factorial : ℝ)⁻¹)) •
          (ψ.deriv (s + j) w).evalTensor
            (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V)
              (TensorPower.tprodPow ℝ s (z - (x : V)))
              (TensorPower.tprodPow ℝ j ((x : V) - (w : V))))‖ ≤
      (Real.exp ‖z - (x : V)‖ - 1) * (Real.exp 1 - 1) * ψ.steinLipNorm hν γ *
        ‖(x : V) - (w : V)‖ ^ (γ - (k : ℝ)) := by
    have hnonneg : 0 ≤ (Real.exp ‖z - (x : V)‖ - 1) * (Real.exp 1 - 1) * ψ.steinLipNorm hν γ :=
      mul_nonneg (mul_nonneg (by linarith [Real.one_le_exp (norm_nonneg (z - (x : V)))])
        (by linarith [Real.one_le_exp zero_le_one])) hM
    refine (norm_sum_le _ _).trans ?_
    refine ((Finset.sum_le_sum fun s _ ↦ norm_sum_le _ _).trans ?_).trans
      ((norm_sum_double_deriv_proposal_le hψ hxw z).trans
        (mul_le_mul_of_nonneg_left hpow_le hnonneg))
    exact Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun j _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have ht4 : ‖∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹) •
        (ψ.deriv s w).evalTensor
          (TensorPower.tprodPow ℝ s (z - (x : V)) - TensorPower.tprodPow ℝ s (z - (w : V)))‖ ≤
      Real.exp (max ‖z - (w : V)‖ ‖z - (x : V)‖) * ψ.steinLipNorm hν γ *
        ‖(x : V) - (w : V)‖ ^ (γ - (k : ℝ)) := by
    refine (norm_sum_le _ _).trans ?_
    refine ((Finset.sum_le_sum fun s _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]).trans
      (norm_sum_deriv_tprodPow_sub_le hψ x w z)).trans
      (mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (Real.exp_pos _).le hM))
  rw [ψ.proposalPoly_sub_left_eq hν x w z]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans ?_
  calc
    ‖ψ.evalZero x - ψ.evalZero w‖ +
        ‖∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹) •
          (ψ.taylorRemainder hν s w x).evalTensor (TensorPower.tprodPow ℝ s (z - (x : V)))‖ +
        ‖∑ s ∈ Finset.Ico 1 (k + 1), ∑ j ∈ Finset.Ico 1 (k - s + 1),
          (((s.factorial : ℝ)⁻¹) * ((j.factorial : ℝ)⁻¹)) •
            (ψ.deriv (s + j) w).evalTensor
              (GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V)
                (TensorPower.tprodPow ℝ s (z - (x : V)))
                (TensorPower.tprodPow ℝ j ((x : V) - (w : V))))‖ +
        ‖∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹) •
          (ψ.deriv s w).evalTensor
            (TensorPower.tprodPow ℝ s (z - (x : V)) - TensorPower.tprodPow ℝ s (z - (w : V)))‖
      ≤ Real.exp 1 * ψ.steinLipNorm hν γ * ‖(x : V) - (w : V)‖ ^ (γ - (k : ℝ)) +
          (Real.exp ‖z - (x : V)‖ - 1) * ψ.steinLipNorm hν γ *
            ‖(x : V) - (w : V)‖ ^ (γ - (k : ℝ)) +
          (Real.exp ‖z - (x : V)‖ - 1) * (Real.exp 1 - 1) * ψ.steinLipNorm hν γ *
            ‖(x : V) - (w : V)‖ ^ (γ - (k : ℝ)) +
          Real.exp (max ‖z - (w : V)‖ ‖z - (x : V)‖) * ψ.steinLipNorm hν γ *
            ‖(x : V) - (w : V)‖ ^ (γ - (k : ℝ)) :=
        add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4
    _ = (Real.exp (max ‖z - (w : V)‖ ‖z - (x : V)‖) + Real.exp 1 * Real.exp ‖z - (x : V)‖) *
          ψ.steinLipNorm hν γ * ‖(x : V) - (w : V)‖ ^ (γ - (k : ℝ)) := by ring
    _ = _ := by rw [← Real.exp_add 1 ‖z - (x : V)‖]

/-- Classical joint Hölder variation bound for proposal polynomials: for `1 ≤ k`,
`γ ∈ Set.Ioc (k : ℝ) (k + 1)`, `x, w : S` with `‖x - w‖ ≤ 1`, and `y, z : V`,
`‖Ψ_x(y) - Ψ_w(z)‖ ≤ ‖ψ‖ * (exp r₁ * ‖y - z‖ + (exp r₂ + exp (1 + ‖z - x‖)) * ‖x - w‖ ^ (γ - k))`,
where `r₁ = max ‖x - z‖ ‖x - y‖` and `r₂ = max ‖z - w‖ ‖z - x‖`. -/
theorem norm_proposalPoly_sub_le {hν : TensorPower.IsAdmissibleNorm ν}
    (hk : 1 ≤ k) {γ : ℝ} (hγ : γ ∈ Set.Ioc (k : ℝ) (k + 1))
    {ψ : SteinJet ν S W k} (hψ : ψ.IsSteinLip hν γ)
    {x w : S} (hxw : ‖(x : V) - (w : V)‖ ≤ 1) (y z : V) :
    ‖ψ.proposalPoly x y - ψ.proposalPoly w z‖ ≤
      ψ.steinLipNorm hν γ *
        (Real.exp (max ‖(x : V) - z‖ ‖(x : V) - y‖) * ‖y - z‖ +
          (Real.exp (max ‖z - (w : V)‖ ‖z - (x : V)‖) + Real.exp (1 + ‖z - (x : V)‖)) *
            ‖(x : V) - (w : V)‖ ^ (γ - (k : ℝ))) := by
  rw [show ψ.proposalPoly x y - ψ.proposalPoly w z =
    (ψ.proposalPoly x y - ψ.proposalPoly x z) + (ψ.proposalPoly x z - ψ.proposalPoly w z) by abel]
  refine (norm_add_le _ _).trans ?_
  calc
    ‖ψ.proposalPoly x y - ψ.proposalPoly x z‖ + ‖ψ.proposalPoly x z - ψ.proposalPoly w z‖
      ≤ Real.exp (max ‖(x : V) - z‖ ‖(x : V) - y‖) * ψ.steinLipNorm hν γ * ‖y - z‖ +
          (Real.exp (max ‖z - (w : V)‖ ‖z - (x : V)‖) + Real.exp (1 + ‖z - (x : V)‖)) *
            ψ.steinLipNorm hν γ * ‖(x : V) - (w : V)‖ ^ (γ - (k : ℝ)) :=
        add_le_add (norm_proposalPoly_sub_right_le hψ x y z)
          (norm_proposalPoly_sub_left_le hk hγ hψ hxw z)
    _ = _ := by ring

end SteinJet

end ClassicalHolder

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

namespace SteinJet

/-- Positive non-vacuity witness on `[0, 1] : Set ℝ` (`k = 1`, `γ = 3 / 2`): the jet representing
`t ↦ t` (`ψ^{(0)}(t) = t`, `ψ^{(1)}(t) = 1`) satisfies `IsSteinLip` with `steinLipNorm = 1`. -/
theorem exists_nontrivial_isSteinLip :
    let S : Set ℝ := Set.Icc 0 1
    let hν := TensorPower.isAdmissibleNorm_projectiveSeminorm ℝ
    ∃ ψ : SteinJet (TensorPower.projectiveSeminorm ℝ) S ℝ 1,
      ψ ≠ 0 ∧ ψ.IsSteinLip hν (3 / 2 : ℝ) ∧ 0 < ψ.steinLipNorm hν (3 / 2 : ℝ) := by
  intro S hν
  let c : Fin 2 → S → ℝ
    | ⟨0, _⟩, x => (x : ℝ)
    | ⟨1, _⟩, _ => 1
  let ψ : SteinJet (TensorPower.projectiveSeminorm ℝ) S ℝ 1 := ofRealCoeffs hν c
  have hψ0 : ψ ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun φ : SteinJet _ S ℝ 1 ↦ φ.evalZero ⟨1, by norm_num [S]⟩) h
    simp [ψ, c] at h1
  have hwith : ψ.IsSteinLipWith hν (3 / 2 : ℝ) 1 := by
    refine ⟨zero_le_one, fun l hl x ↦ ?_, fun l hl x y ↦ ?_⟩
    · interval_cases l
      · rw [← norm_evalZero hν]
        simpa [ψ, c, Real.norm_eq_abs, abs_of_nonneg x.2.1] using x.2.2
      · simp only [ψ, norm_deriv_ofRealCoeffs hν c (le_refl 1), c, norm_one, le_refl]
    · interval_cases l
      · have hrem : ψ.taylorRemainder hν 0 x y = 0 := by
          ext v
          obtain ⟨r, rfl⟩ := (PiTensorProduct.constantBaseRingEquiv (Fin 0) ℝ).symm.surjective v
          rw [constantBaseRingEquiv_symm_eq_smul, TensorPower.SymmetricCLM.evalTensor_tensor_smul,
            TensorPower.SymmetricCLM.evalTensor_zero, tprodPow_zero_eq_gOne,
            evalTensor_taylorRemainder_zero_gOne, evalZero_ofRealCoeffs, proposalPoly_def,
            Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
          have h1 : TensorPower.tprodPow ℝ 1 ((y : ℝ) - (x : ℝ)) =
              ((y : ℝ) - (x : ℝ)) • TensorPower.tprodPow ℝ 1 (1 : ℝ) := by
            apply (PiTensorProduct.subsingletonEquiv (R := ℝ) (s := fun _ : Fin 1 ↦ ℝ) 0).injective
            simp [TensorPower.tprodPow_def]
          rw [tprodPow_zero_eq_gOne, h1, TensorPower.SymmetricCLM.evalTensor_tensor_smul,
            ← tprodPow_zero_eq_gOne (1 : ℝ)]
          simp only [ψ, evalTensor_deriv_ofRealCoeffs hν c (Nat.zero_le 1),
            evalTensor_deriv_ofRealCoeffs hν c (le_refl 1), Nat.factorial_zero, Nat.cast_one,
            inv_one, Nat.factorial_one, one_pow, smul_eq_mul, mul_one, c]
          ring_nf
        rw [hrem, norm_zero]; positivity
      · have hrem : ψ.taylorRemainder hν 1 x y = 0 := by
          ext v
          obtain ⟨r, rfl⟩ := (PiTensorProduct.constantBaseRingEquiv (Fin 1) ℝ).symm.surjective v
          rw [constantBaseRingEquiv_symm_eq_smul, TensorPower.SymmetricCLM.evalTensor_tensor_smul,
            TensorPower.SymmetricCLM.evalTensor_zero, evalTensor_taylorRemainder,
            Nat.sub_self, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one,
            inv_one, one_smul, gMul_tprodPow_zero, ψ.evalTensor_deriv_cast (add_zero 1).symm x]
          simp only [ψ, evalTensor_deriv_ofRealCoeffs hν c (le_refl 1), one_pow, one_smul, c,
            sub_self, smul_zero]
        rw [hrem, norm_zero]; positivity
  have hψ_lip : ψ.IsSteinLip hν (3 / 2 : ℝ) := ⟨1, hwith⟩
  refine ⟨ψ, hψ0, hψ_lip, ?_⟩
  have h1 : 1 ≤ ψ.steinLipNorm hν (3 / 2 : ℝ) := by
    simpa [ψ, c] using norm_evalZero_le_steinLipNorm hψ_lip ⟨1, by norm_num [S]⟩
  linarith

/-- Negative non-tautology witness on `[0, 1] : Set ℝ` (`k = 1`, `γ = 3 / 2`): the jet with
`ψ^{(0)} = 0` and `ψ^{(1)} = 1` fails `IsSteinLip` because `R^ψ_0(0, y) = -y` violates
`|-y| ≤ M * |y| ^ (3 / 2)` as `y → 0⁺`. -/
theorem exists_not_isSteinLip :
    let S : Set ℝ := Set.Icc 0 1
    let hν := TensorPower.isAdmissibleNorm_projectiveSeminorm ℝ
    ∃ ψ : SteinJet (TensorPower.projectiveSeminorm ℝ) S ℝ 1,
      ¬ ψ.IsSteinLip hν (3 / 2 : ℝ) := by
  intro S hν
  let c : Fin 2 → S → ℝ
    | ⟨0, _⟩, _ => 0
    | ⟨1, _⟩, _ => 1
  let ψ : SteinJet (TensorPower.projectiveSeminorm ℝ) S ℝ 1 := ofRealCoeffs hν c
  refine ⟨ψ, fun ⟨M, hM⟩ ↦ ?_⟩
  have hM0 : 0 ≤ M := hM.1
  let t : ℝ := min 1 (1 / (2 * (M + 1)) ^ 2)
  have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
  let x₀ : S := ⟨0, by norm_num [S]⟩
  let y₀ : S := ⟨t, ht_pos.le, min_le_left _ _⟩
  have hrem := hM.2.2 0 (Nat.zero_le 1) x₀ y₀
  rw [← norm_evalZero_sub_proposalPoly hν, Nat.cast_zero, sub_zero] at hrem
  have hval : ‖ψ.evalZero y₀ - ψ.proposalPoly x₀ (y₀ : ℝ)‖ = t := by
    have hprop : ψ.proposalPoly x₀ (y₀ : ℝ) = t := by
      rw [proposalPoly_def, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Nat.factorial_one]
      have h1 : TensorPower.tprodPow ℝ 1 t = t • TensorPower.tprodPow ℝ 1 (1 : ℝ) := by
        apply (PiTensorProduct.subsingletonEquiv (R := ℝ) (s := fun _ : Fin 1 ↦ ℝ) 0).injective
        simp [TensorPower.tprodPow_def]
      rw [show (y₀ : ℝ) - (x₀ : ℝ) = t by simp [y₀, x₀], tprodPow_zero_eq_gOne,
        ← tprodPow_zero_eq_gOne (1 : ℝ), h1, TensorPower.SymmetricCLM.evalTensor_tensor_smul]
      simp only [ψ, evalTensor_deriv_ofRealCoeffs hν c (Nat.zero_le 1),
        evalTensor_deriv_ofRealCoeffs hν c (le_refl 1), one_pow, c, smul_eq_mul, mul_one, mul_zero,
        _root_.zero_add]
    rw [evalZero_ofRealCoeffs, hprop]
    simp [c, Real.norm_eq_abs, abs_of_pos ht_pos]
  rw [hval] at hrem
  have hnorm_y : ‖(y₀ : ℝ)‖ = t := by simp [y₀, Real.norm_eq_abs, abs_of_pos ht_pos]
  rw [hnorm_y] at hrem
  have hsqrt_t : Real.sqrt t ≤ 1 / (2 * (M + 1)) := by
    calc
      Real.sqrt t ≤ Real.sqrt (1 / (2 * (M + 1)) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
      _ = 1 / (2 * (M + 1)) := by
          rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by linarith)]
  have hrpow : t ^ (3 / 2 : ℝ) = t * Real.sqrt t := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [sub_zero, hrpow] at hrem
  have hbad : M * (t * Real.sqrt t) ≤ (M / (2 * (M + 1))) * t := by
    calc
      M * (t * Real.sqrt t) = (M * Real.sqrt t) * t := by ring
      _ ≤ (M * (1 / (2 * (M + 1)))) * t := by gcongr
      _ = (M / (2 * (M + 1))) * t := by ring
  have hhalf : M / (2 * (M + 1)) < 1 := by rw [div_lt_one (by linarith)]; linarith
  nlinarith

end SteinJet

end Witnesses

end Papers.arxiv_2404_06849
