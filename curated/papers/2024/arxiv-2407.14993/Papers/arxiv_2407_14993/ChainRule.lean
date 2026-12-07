module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, Maximilian Siebel, "Lower
   Bounds for Nonparametric Estimation of Ordinary Differential Equations", arXiv:2407.14993 (v1),
   https://arxiv.org/abs/2407.14993v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14993.FaaDiBruno

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Landau–Kolmogorov Derivative Interpolation and Chain-Rule Remainder Bounds

This module proves the quantitative chain-rule smoothness and remainder bound (`Lemma C.2`) for
the inverse-composed derivative `s(x) = g'(g⁻¹(x))` of localized
bump perturbations `g(x) = x + L * r^(β + 1) * K((x - z) / r)` (`arXiv:2407.14993v1`).

1. **Finite-difference Landau–Kolmogorov derivative interpolation**: bounds intermediate iterated
   derivatives `iteratedDeriv m φ` and their `α`-Hölder seminorms in terms of `sup |φ|` and the
   top `α`-Hölder seminorm of `iteratedDeriv ℓ φ`.
2. **Weighted Leibniz and inverse-composition bounds**: inductively tracks the multi-scale growth
   rates `M₀^m * E^m` and `M₀^m * E^(m + α)` across products, reciprocals `1 / s`, and right
   compositions with `globalSmoothInv g`.
3. **Chain-rule remainder bound (`Lemma C.2`)**: `chain_remainder_mem_holderClassScalar` proves
   that `s(x) = g'(g⁻¹(x))` belongs to
   `holderClassScalar 1 β (fun k ↦ if k = 0 then C else C * L * r^(β - k)) (C * L * LK)` with a
   constant `C > 0` depending only on `g₀, r₀, ℓ, Ckern` (uniform in `L > 0` and `LK > 0`).

## Main declarations

* `chain_remainder_mem_holderClassScalar`: exact `holderClassScalar 1 β` membership for the
  inverse-composed derivative `s(x) = g'(g⁻¹(x))` of a localized bump perturbation.

## Source correspondence

* `\label{lmm:chain:remainder}` (`sec_app_stubble.tex`, lines 144–168) —
  `chain_remainder_mem_holderClassScalar`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_14993

noncomputable section

open scoped ContDiff NNReal Topology

/-! ### Landau–Kolmogorov 1D derivative interpolation and weighted Leibniz bounds -/

private def fwdDiff : ℕ → ℝ → (ℝ → ℝ) → ℝ → ℝ
  | 0, _, φ, x => φ x
  | m + 1, h, φ, x => fwdDiff m h φ (x + h) - fwdDiff m h φ x

private lemma abs_fwdDiff_le (m : ℕ) {h M₀ : ℝ} {φ : ℝ → ℝ} (h0 : ∀ x, |φ x| ≤ M₀) (x : ℝ) :
    |fwdDiff m h φ x| ≤ (2 : ℝ) ^ m * M₀ := by
  induction m generalizing x with
  | zero => simpa [fwdDiff] using h0 x
  | succ m ih =>
    exact (abs_sub _ _).trans ((add_le_add (ih (x + h)) (ih x)).trans_eq (by ring))

private lemma contDiff_fwdDiff (m : ℕ) (h : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fwdDiff m h φ) := by
  induction m with
  | zero => exact hφ
  | succ m ih => exact (ih.comp (contDiff_id.add contDiff_const)).sub ih

private lemma deriv_fwdDiff (m : ℕ) (h : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    deriv (fwdDiff m h φ) = fwdDiff m h (deriv φ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext x
    have hd : Differentiable ℝ (fwdDiff m h φ) := (contDiff_fwdDiff m h hφ).differentiable (by simp)
    have h1 : HasDerivAt (fun y ↦ fwdDiff m h φ (y + h)) (deriv (fwdDiff m h φ) (x + h)) x := by
      have hc := (hd (x + h)).hasDerivAt.comp x ((hasDerivAt_id x).add_const h)
      simpa [Function.comp_def] using hc
    exact ((h1.sub (hd x).hasDerivAt).deriv.trans (by rw [ih]; rfl))

private lemma exists_iteratedDeriv_eq_fwdDiff_div_pow (m : ℕ) {h : ℝ} (hh : 0 < h)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : ℝ) :
    ∃ ξ ∈ Set.Icc x (x + (m : ℝ) * h), iteratedDeriv m φ ξ = fwdDiff m h φ x / h ^ m := by
  induction m generalizing φ x with
  | zero => exact ⟨x, ⟨le_rfl, by simp⟩, by simp [fwdDiff]⟩
  | succ m ih =>
    have hd : Differentiable ℝ (fwdDiff m h φ) := (contDiff_fwdDiff m h hφ).differentiable (by simp)
    obtain ⟨η, hη, hslope⟩ := exists_deriv_eq_slope (fwdDiff m h φ) (lt_add_of_pos_right x hh)
      hd.continuous.continuousOn hd.differentiableOn
    rw [show x + h - x = h by ring, deriv_fwdDiff m h hφ] at hslope
    obtain ⟨ξ, hξ, hξ_eq⟩ := ih (hφ.deriv' (n := ∞)) η
    refine ⟨ξ, ⟨by linarith [hη.1, hξ.1], by push_cast; linarith [hη.2, hξ.2]⟩, ?_⟩
    rw [iteratedDeriv_succ', hξ_eq, hslope, div_div, ← pow_succ']
    rfl

private lemma rpow_div_step_pow {M₀ M d : ℝ} (hM₀ : 0 < M₀) (hM : 0 < M) (m : ℕ) :
    M₀ / ((M₀ / M) ^ (1 / d)) ^ m = M₀ ^ (1 - (m : ℝ) / d) * M ^ ((m : ℝ) / d) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hM₀.le hM.le), one_div_mul_eq_div,
    Real.div_rpow hM₀.le hM.le, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, inv_inv,
    ← Real.rpow_neg hM₀.le]
  calc M₀ * (M ^ ((m : ℝ) / d) * M₀ ^ (-((m : ℝ) / d)))
      = (M₀ ^ (1 : ℝ) * M₀ ^ (-((m : ℝ) / d))) * M ^ ((m : ℝ) / d) := by rw [Real.rpow_one]; ring
    _ = M₀ ^ (1 - (m : ℝ) / d) * M ^ ((m : ℝ) / d) := by rw [← Real.rpow_add hM₀, sub_eq_add_neg]

private lemma abs_iteratedDeriv_le_of_holder_top {ℓ : ℕ} {α M₀ M : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hM₀ : 0 < M₀) (hM : 0 < M)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ x, |φ x| ≤ M₀)
    (htop : ∀ u v, |iteratedDeriv ℓ φ u - iteratedDeriv ℓ φ v| ≤ M * |u - v| ^ α) :
    ∀ m ≤ ℓ, ∀ x, |iteratedDeriv m φ x| ≤
      ((2 : ℝ) ^ (ℓ + 1) * ((ℓ : ℝ) + 1) ^ ℓ) *
        M₀ ^ (1 - (m : ℝ) / ((ℓ : ℝ) + α)) * M ^ ((m : ℝ) / ((ℓ : ℝ) + α)) := by
  have hden_pos : 0 < (ℓ : ℝ) + α := by positivity
  let h : ℝ := (M₀ / M) ^ (1 / ((ℓ : ℝ) + α))
  have hh_pos : 0 < h := Real.rpow_pos_of_pos (div_pos hM₀ hM) _
  have htop_bound : ∀ z : ℝ, |iteratedDeriv ℓ φ z| ≤
      ((2 : ℝ) ^ ℓ + ((ℓ : ℝ) + 1)) *
        M₀ ^ (1 - (ℓ : ℝ) / ((ℓ : ℝ) + α)) * M ^ ((ℓ : ℝ) / ((ℓ : ℝ) + α)) := fun z ↦ by
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_iteratedDeriv_eq_fwdDiff_div_pow ℓ hh_pos hφ z
    have hdist : |z - ξ| ≤ (ℓ : ℝ) * h := by
      rw [abs_of_nonpos (by linarith [hξ.1])]; linarith [hξ.1, hξ.2]
    have hℓpow : (ℓ : ℝ) ^ α ≤ (ℓ : ℝ) + 1 := by
      rcases eq_or_lt_of_le (Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ) with hℓ0 | hℓpos
      · rw [← hℓ0, Real.zero_rpow hα0.ne']; linarith
      · exact (Real.rpow_le_rpow hℓpos.le (by linarith) hα0.le).trans
          ((Real.rpow_le_rpow_of_exponent_le (by linarith) hα1).trans_eq (Real.rpow_one _))
    have hdiff : |iteratedDeriv ℓ φ z - iteratedDeriv ℓ φ ξ| ≤ ((ℓ : ℝ) + 1) * (M * h ^ α) := by
      have h1 := (htop z ξ).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) hdist hα0.le) hM.le)
      rw [Real.mul_rpow (Nat.cast_nonneg ℓ) hh_pos.le] at h1
      exact h1.trans ((by ring : M * ((ℓ : ℝ) ^ α * h ^ α) = (ℓ : ℝ) ^ α * (M * h ^ α)).le.trans
        (mul_le_mul_of_nonneg_right hℓpow (mul_nonneg hM.le (Real.rpow_nonneg hh_pos.le α))))
    have hξ_abs : |iteratedDeriv ℓ φ ξ| ≤ (2 : ℝ) ^ ℓ * (M₀ / h ^ ℓ) := by
      rw [hξ_eq, abs_div, abs_of_pos (pow_pos hh_pos ℓ), ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (abs_fwdDiff_le ℓ h0 z) (pow_pos hh_pos ℓ).le
    have hpow_mul : M * h ^ α =
        M₀ ^ (1 - (ℓ : ℝ) / ((ℓ : ℝ) + α)) * M ^ ((ℓ : ℝ) / ((ℓ : ℝ) + α)) := by
      have hhα : h ^ α = M₀ ^ (α / ((ℓ : ℝ) + α)) * M ^ (-(α / ((ℓ : ℝ) + α))) := by
        rw [← Real.rpow_mul (div_nonneg hM₀.le hM.le), one_div_mul_eq_div,
          Real.div_rpow hM₀.le hM.le, div_eq_mul_inv, ← Real.rpow_neg hM.le]
      calc M * h ^ α = M₀ ^ (α / ((ℓ : ℝ) + α)) *
              (M ^ (1 : ℝ) * M ^ (-(α / ((ℓ : ℝ) + α)))) := by
            rw [hhα, Real.rpow_one]; ring
        _ = M₀ ^ (1 - (ℓ : ℝ) / ((ℓ : ℝ) + α)) * M ^ ((ℓ : ℝ) / ((ℓ : ℝ) + α)) := by
            rw [← Real.rpow_add hM,
              show (1 : ℝ) + -(α / ((ℓ : ℝ) + α)) = (ℓ : ℝ) / ((ℓ : ℝ) + α) by field_simp; ring,
              show α / ((ℓ : ℝ) + α) = 1 - (ℓ : ℝ) / ((ℓ : ℝ) + α) by field_simp; ring]
    calc |iteratedDeriv ℓ φ z|
        ≤ |iteratedDeriv ℓ φ z - iteratedDeriv ℓ φ ξ| + |iteratedDeriv ℓ φ ξ| := by
          simpa using abs_add_le (iteratedDeriv ℓ φ z - iteratedDeriv ℓ φ ξ) (iteratedDeriv ℓ φ ξ)
      _ ≤ ((ℓ : ℝ) + 1) * (M * h ^ α) + (2 : ℝ) ^ ℓ * (M₀ / h ^ ℓ) := add_le_add hdiff hξ_abs
      _ = ((2 : ℝ) ^ ℓ + ((ℓ : ℝ) + 1)) *
            M₀ ^ (1 - (ℓ : ℝ) / ((ℓ : ℝ) + α)) * M ^ ((ℓ : ℝ) / ((ℓ : ℝ) + α)) := by
          rw [hpow_mul, rpow_div_step_pow hM₀ hM ℓ]; ring
  have hstep : ∀ d ≤ ℓ, ∀ z : ℝ, |iteratedDeriv (ℓ - d) φ z| ≤
      ((2 : ℝ) ^ ℓ + ((ℓ : ℝ) + 1)) * ((ℓ : ℝ) + 1) ^ d *
        M₀ ^ (1 - ((ℓ - d : ℕ) : ℝ) / ((ℓ : ℝ) + α)) *
        M ^ (((ℓ - d : ℕ) : ℝ) / ((ℓ : ℝ) + α)) := by
    intro d hd
    induction d with
    | zero => intro z; simpa using htop_bound z
    | succ d ih =>
      have ihd := ih (Nat.le_of_succ_le hd)
      intro z
      let m := ℓ - (d + 1)
      have hm1 : m + 1 = ℓ - d := by omega
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_iteratedDeriv_eq_fwdDiff_div_pow m hh_pos hφ z
      have hdist : |z - ξ| ≤ (m : ℝ) * h := by
        rw [abs_of_nonpos (by linarith [hξ.1])]; linarith [hξ.1, hξ.2]
      have hlip : |iteratedDeriv m φ z - iteratedDeriv m φ ξ| ≤
          (((2 : ℝ) ^ ℓ + ((ℓ : ℝ) + 1)) * ((ℓ : ℝ) + 1) ^ d *
            M₀ ^ (1 - ((m + 1 : ℕ) : ℝ) / ((ℓ : ℝ) + α)) *
            M ^ (((m + 1 : ℕ) : ℝ) / ((ℓ : ℝ) + α))) * |z - ξ| := by
        have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun w _ ↦ (hφ.differentiable_iteratedDeriv m (by exact_mod_cast WithTop.coe_lt_top m)) w)
          (fun w _ ↦ by
            rw [← norm_deriv_eq_norm_fderiv, ← iteratedDeriv_succ, Real.norm_eq_abs]
            exact (hm1.symm ▸ ihd w))
          (Set.mem_univ ξ) (Set.mem_univ z)
        simpa [Real.norm_eq_abs] using hmvt
      have hξ_abs : |iteratedDeriv m φ ξ| ≤ (2 : ℝ) ^ m * (M₀ / h ^ m) := by
        rw [hξ_eq, abs_div, abs_of_pos (pow_pos hh_pos m), ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (abs_fwdDiff_le m h0 z) (pow_pos hh_pos m).le
      have hpow_step :
          M₀ ^ (1 - ((m + 1 : ℕ) : ℝ) / ((ℓ : ℝ) + α)) *
            M ^ (((m + 1 : ℕ) : ℝ) / ((ℓ : ℝ) + α)) * h =
          M₀ ^ (1 - (m : ℝ) / ((ℓ : ℝ) + α)) * M ^ ((m : ℝ) / ((ℓ : ℝ) + α)) := by
        have hh1 : h = M₀ ^ (1 / ((ℓ : ℝ) + α)) * M ^ (-(1 / ((ℓ : ℝ) + α))) := by
          dsimp [h]; rw [Real.div_rpow hM₀.le hM.le, div_eq_mul_inv, ← Real.rpow_neg hM.le]
        calc M₀ ^ (1 - ((m + 1 : ℕ) : ℝ) / ((ℓ : ℝ) + α)) *
              M ^ (((m + 1 : ℕ) : ℝ) / ((ℓ : ℝ) + α)) * h
            = (M₀ ^ (1 - ((m + 1 : ℕ) : ℝ) / ((ℓ : ℝ) + α)) * M₀ ^ (1 / ((ℓ : ℝ) + α))) *
              (M ^ (((m + 1 : ℕ) : ℝ) / ((ℓ : ℝ) + α)) * M ^ (-(1 / ((ℓ : ℝ) + α)))) := by
              rw [hh1]; ring
          _ = M₀ ^ (1 - (m : ℝ) / ((ℓ : ℝ) + α)) * M ^ ((m : ℝ) / ((ℓ : ℝ) + α)) := by
              rw [← Real.rpow_add hM₀, ← Real.rpow_add hM,
                show 1 - ((m + 1 : ℕ) : ℝ) / ((ℓ : ℝ) + α) + 1 / ((ℓ : ℝ) + α) =
                  1 - (m : ℝ) / ((ℓ : ℝ) + α) by push_cast; field_simp; ring,
                show ((m + 1 : ℕ) : ℝ) / ((ℓ : ℝ) + α) + -(1 / ((ℓ : ℝ) + α)) =
                  (m : ℝ) / ((ℓ : ℝ) + α) by push_cast; field_simp; ring]
      let W : ℝ := M₀ ^ (1 - (m : ℝ) / ((ℓ : ℝ) + α)) * M ^ ((m : ℝ) / ((ℓ : ℝ) + α))
      have hW_pos : 0 < W := mul_pos (Real.rpow_pos_of_pos hM₀ _) (Real.rpow_pos_of_pos hM _)
      have hm_le : (m : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (show m ≤ ℓ by omega)
      have h2m_le : (2 : ℝ) ^ m ≤ ((2 : ℝ) ^ ℓ + ((ℓ : ℝ) + 1)) * ((ℓ : ℝ) + 1) ^ d := by
        have h2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ ℓ + ((ℓ : ℝ) + 1) := by
          linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show m ≤ ℓ by omega),
            Nat.cast_nonneg (α := ℝ) ℓ]
        have h1d : (1 : ℝ) ≤ ((ℓ : ℝ) + 1) ^ d :=
          one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) ℓ])
        simpa using mul_le_mul h2 h1d zero_le_one (by positivity)
      have hdiff_W : |iteratedDeriv m φ z - iteratedDeriv m φ ξ| ≤
          (((2 : ℝ) ^ ℓ + ((ℓ : ℝ) + 1)) * ((ℓ : ℝ) + 1) ^ d * (ℓ : ℝ)) * W := by
        have hC_nn : 0 ≤ ((2 : ℝ) ^ ℓ + ((ℓ : ℝ) + 1)) * ((ℓ : ℝ) + 1) ^ d *
            M₀ ^ (1 - ((m + 1 : ℕ) : ℝ) / ((ℓ : ℝ) + α)) *
            M ^ (((m + 1 : ℕ) : ℝ) / ((ℓ : ℝ) + α)) := by positivity
        refine (hlip.trans (mul_le_mul_of_nonneg_left hdist hC_nn)).trans ?_
        calc _ ≤ (((2 : ℝ) ^ ℓ + ((ℓ : ℝ) + 1)) * ((ℓ : ℝ) + 1) ^ d *
                  M₀ ^ (1 - ((m + 1 : ℕ) : ℝ) / ((ℓ : ℝ) + α)) *
                  M ^ (((m + 1 : ℕ) : ℝ) / ((ℓ : ℝ) + α))) * ((ℓ : ℝ) * h) := by gcongr
          _ = (((2 : ℝ) ^ ℓ + ((ℓ : ℝ) + 1)) * ((ℓ : ℝ) + 1) ^ d * (ℓ : ℝ)) * W := by
              dsimp [W]; linear_combination
                ((2 : ℝ) ^ ℓ + ((ℓ : ℝ) + 1)) * ((ℓ : ℝ) + 1) ^ d * (ℓ : ℝ) * hpow_step
      have hξ_W : |iteratedDeriv m φ ξ| ≤
          (((2 : ℝ) ^ ℓ + ((ℓ : ℝ) + 1)) * ((ℓ : ℝ) + 1) ^ d) * W := by
        rw [rpow_div_step_pow hM₀ hM m] at hξ_abs
        exact hξ_abs.trans (mul_le_mul_of_nonneg_right h2m_le hW_pos.le)
      calc |iteratedDeriv m φ z|
          ≤ |iteratedDeriv m φ z - iteratedDeriv m φ ξ| + |iteratedDeriv m φ ξ| := by
            simpa using abs_add_le (iteratedDeriv m φ z - iteratedDeriv m φ ξ) (iteratedDeriv m φ ξ)
        _ ≤ (((2 : ℝ) ^ ℓ + ((ℓ : ℝ) + 1)) * ((ℓ : ℝ) + 1) ^ d * (ℓ : ℝ)) * W +
              (((2 : ℝ) ^ ℓ + ((ℓ : ℝ) + 1)) * ((ℓ : ℝ) + 1) ^ d) * W :=
            add_le_add hdiff_W hξ_W
        _ = ((2 : ℝ) ^ ℓ + ((ℓ : ℝ) + 1)) * ((ℓ : ℝ) + 1) ^ (d + 1) *
              M₀ ^ (1 - ((ℓ - (d + 1) : ℕ) : ℝ) / ((ℓ : ℝ) + α)) *
              M ^ (((ℓ - (d + 1) : ℕ) : ℝ) / ((ℓ : ℝ) + α)) := by
            rw [pow_succ]; dsimp [W, m]; ring
  intro m hm x
  have h1 := hstep (ℓ - m) (Nat.sub_le ℓ m) x
  rw [Nat.sub_sub_self hm] at h1
  refine h1.trans ?_
  have hconst : ((2 : ℝ) ^ ℓ + ((ℓ : ℝ) + 1)) * ((ℓ : ℝ) + 1) ^ (ℓ - m) ≤
      (2 : ℝ) ^ (ℓ + 1) * ((ℓ : ℝ) + 1) ^ ℓ := by
    have hpow1 : ((ℓ : ℝ) + 1) ^ (ℓ - m) ≤ ((ℓ : ℝ) + 1) ^ ℓ :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) ℓ]) (Nat.sub_le ℓ m)
    have hlin_le : ∀ n : ℕ, (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := fun n ↦ by
      induction n with
      | zero => norm_num
      | succ n ihn =>
        push_cast; rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]
    exact mul_le_mul (by rw [pow_succ]; linarith [hlin_le ℓ]) hpow1 (by positivity) (by positivity)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hconst (by positivity)

private lemma abs_iteratedDeriv_sub_le_of_holder_top {ℓ : ℕ} {α M₀ M : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hM₀ : 0 < M₀) (hM : 0 < M)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ x, |φ x| ≤ M₀)
    (htop : ∀ u v, |iteratedDeriv ℓ φ u - iteratedDeriv ℓ φ v| ≤ M * |u - v| ^ α) :
    ∀ m ≤ ℓ, ∀ u v, |iteratedDeriv m φ u - iteratedDeriv m φ v| ≤
      (2 * (2 : ℝ) ^ (ℓ + 1) * ((ℓ : ℝ) + 1) ^ ℓ) *
        M₀ ^ (1 - ((m : ℝ) + α) / ((ℓ : ℝ) + α)) *
        M ^ (((m : ℝ) + α) / ((ℓ : ℝ) + α)) * |u - v| ^ α := by
  intro m hm u v
  let K : ℝ := (2 : ℝ) ^ (ℓ + 1) * ((ℓ : ℝ) + 1) ^ ℓ
  have hK_pos : 0 < K := by positivity
  rcases eq_or_lt_of_le hm with rfl | hlt
  · rw [div_self (by positivity), sub_self, Real.rpow_zero, Real.rpow_one, mul_one]
    have hK1 : (1 : ℝ) ≤ K := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]))
    have h2K : M * |u - v| ^ α ≤ (2 * K) * M * |u - v| ^ α := by
      nlinarith [mul_nonneg hM.le (Real.rpow_nonneg (abs_nonneg (u - v)) α)]
    exact (htop u v).trans (h2K.trans_eq (by dsimp [K]; ring))
  · have hm_pt := abs_iteratedDeriv_le_of_holder_top hα0 hα1 hM₀ hM hφ h0 htop m hm
    have hm1_pt := abs_iteratedDeriv_le_of_holder_top hα0 hα1 hM₀ hM hφ h0 htop (m + 1)
      (Nat.succ_le_of_lt hlt)
    let A : ℝ := M₀ ^ (1 - (m : ℝ) / ((ℓ : ℝ) + α)) * M ^ ((m : ℝ) / ((ℓ : ℝ) + α))
    let B : ℝ := M₀ ^ (1 - ((m + 1 : ℕ) : ℝ) / ((ℓ : ℝ) + α)) *
      M ^ (((m + 1 : ℕ) : ℝ) / ((ℓ : ℝ) + α))
    have hA_pos : 0 < A := mul_pos (Real.rpow_pos_of_pos hM₀ _) (Real.rpow_pos_of_pos hM _)
    have hB_pos : 0 < B := mul_pos (Real.rpow_pos_of_pos hM₀ _) (Real.rpow_pos_of_pos hM _)
    have hlip : |iteratedDeriv m φ u - iteratedDeriv m φ v| ≤ (K * B) * |u - v| := by
      have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le (C := K * B)
        (fun z _ ↦ (hφ.differentiable_iteratedDeriv m (by exact_mod_cast WithTop.coe_lt_top m)) z)
        (fun z _ ↦ by
          rw [← norm_deriv_eq_norm_fderiv, ← iteratedDeriv_succ, Real.norm_eq_abs]
          exact (hm1_pt z).trans_eq (by dsimp [K, B]; ring))
        (Set.mem_univ v) (Set.mem_univ u)
      simpa [Real.norm_eq_abs] using hmvt
    have hsum : |iteratedDeriv m φ u - iteratedDeriv m φ v| ≤ 2 * K * A := by
      have hu : |iteratedDeriv m φ u| ≤ K * A := (hm_pt u).trans_eq (by dsimp [K, A]; ring)
      have hv : |iteratedDeriv m φ v| ≤ K * A := (hm_pt v).trans_eq (by dsimp [K, A]; ring)
      exact (abs_sub _ _).trans ((add_le_add hu hv).trans_eq (by ring))
    have hAB_rpow : A ^ (1 - α) * B ^ α =
        M₀ ^ (1 - ((m : ℝ) + α) / ((ℓ : ℝ) + α)) * M ^ (((m : ℝ) + α) / ((ℓ : ℝ) + α)) := by
      have hA_eq : A ^ (1 - α) = M₀ ^ ((1 - (m : ℝ) / ((ℓ : ℝ) + α)) * (1 - α)) *
          M ^ (((m : ℝ) / ((ℓ : ℝ) + α)) * (1 - α)) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hM₀.le _) (Real.rpow_nonneg hM.le _),
          ← Real.rpow_mul hM₀.le, ← Real.rpow_mul hM.le]
      have hB_eq : B ^ α = M₀ ^ ((1 - ((m + 1 : ℕ) : ℝ) / ((ℓ : ℝ) + α)) * α) *
          M ^ ((((m + 1 : ℕ) : ℝ) / ((ℓ : ℝ) + α)) * α) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hM₀.le _) (Real.rpow_nonneg hM.le _),
          ← Real.rpow_mul hM₀.le, ← Real.rpow_mul hM.le]
      have hden_ne : (ℓ : ℝ) + α ≠ 0 := (by positivity : 0 < (ℓ : ℝ) + α).ne'
      calc A ^ (1 - α) * B ^ α
          = (M₀ ^ ((1 - (m : ℝ) / ((ℓ : ℝ) + α)) * (1 - α)) *
              M₀ ^ ((1 - ((m + 1 : ℕ) : ℝ) / ((ℓ : ℝ) + α)) * α)) *
            (M ^ (((m : ℝ) / ((ℓ : ℝ) + α)) * (1 - α)) *
              M ^ ((((m + 1 : ℕ) : ℝ) / ((ℓ : ℝ) + α)) * α)) := by rw [hA_eq, hB_eq]; ring
        _ = M₀ ^ (1 - ((m : ℝ) + α) / ((ℓ : ℝ) + α)) *
              M ^ (((m : ℝ) + α) / ((ℓ : ℝ) + α)) := by
            rw [← Real.rpow_add hM₀, ← Real.rpow_add hM,
              show (1 - (m : ℝ) / ((ℓ : ℝ) + α)) * (1 - α) +
                (1 - ((m + 1 : ℕ) : ℝ) / ((ℓ : ℝ) + α)) * α =
                1 - ((m : ℝ) + α) / ((ℓ : ℝ) + α) by push_cast; field_simp; ring,
              show ((m : ℝ) / ((ℓ : ℝ) + α)) * (1 - α) +
                (((m + 1 : ℕ) : ℝ) / ((ℓ : ℝ) + α)) * α =
                ((m : ℝ) + α) / ((ℓ : ℝ) + α) by push_cast; field_simp; ring]
    by_cases huv : |u - v| ≤ A / B
    · rcases eq_or_lt_of_le (abs_nonneg (u - v)) with h0_uv | hpos_uv
      · rw [← h0_uv, sub_eq_zero.mp (abs_eq_zero.mp h0_uv.symm), sub_self, abs_zero,
          Real.zero_rpow hα0.ne', mul_zero]
      · have hpow_uv : |u - v| ^ (1 - α) ≤ (A / B) ^ (1 - α) :=
          Real.rpow_le_rpow hpos_uv.le huv (sub_nonneg.mpr hα1)
        have hsplit_uv : |u - v| = |u - v| ^ (1 - α) * |u - v| ^ α := by
          rw [← Real.rpow_add hpos_uv, sub_add_cancel, Real.rpow_one]
        have hB_mul : B * (A / B) ^ (1 - α) = A ^ (1 - α) * B ^ α := by
          rw [Real.div_rpow hA_pos.le hB_pos.le, div_eq_mul_inv, ← Real.rpow_neg hB_pos.le]
          calc B * (A ^ (1 - α) * B ^ (-(1 - α)))
              = A ^ (1 - α) * (B ^ (1 : ℝ) * B ^ (-(1 - α))) := by rw [Real.rpow_one]; ring
            _ = A ^ (1 - α) * B ^ α := by rw [← Real.rpow_add hB_pos]; ring_nf
        have hstep_le : |iteratedDeriv m φ u - iteratedDeriv m φ v| ≤
            2 * K * (A ^ (1 - α) * B ^ α) * |u - v| ^ α := by
          calc |iteratedDeriv m φ u - iteratedDeriv m φ v|
              ≤ K * B * (|u - v| ^ (1 - α) * |u - v| ^ α) := by
                rw [← hsplit_uv]; simpa [mul_assoc] using hlip
            _ ≤ K * B * ((A / B) ^ (1 - α) * |u - v| ^ α) := by gcongr
            _ = K * (A ^ (1 - α) * B ^ α) * |u - v| ^ α := by rw [← hB_mul]; ring
            _ ≤ 2 * K * (A ^ (1 - α) * B ^ α) * |u - v| ^ α := by
                nlinarith [mul_nonneg
                  (mul_nonneg hK_pos.le (by positivity : 0 ≤ A ^ (1 - α) * B ^ α))
                  (Real.rpow_nonneg hpos_uv.le α)]
        exact hstep_le.trans_eq (by rw [hAB_rpow]; dsimp [K]; ring)
    · have hpow_uv : (A / B) ^ α ≤ |u - v| ^ α :=
        Real.rpow_le_rpow (div_nonneg hA_pos.le hB_pos.le) (not_le.mp huv).le hα0.le
      have hA_eq : A = A ^ (1 - α) * B ^ α * (A / B) ^ α := by
        rw [Real.div_rpow hA_pos.le hB_pos.le, div_eq_mul_inv, ← Real.rpow_neg hB_pos.le]
        calc A = (A ^ (1 - α) * A ^ α) * (B ^ α * B ^ (-α)) := by
              rw [← Real.rpow_add hA_pos, sub_add_cancel, Real.rpow_one, ← Real.rpow_add hB_pos,
                add_neg_cancel, Real.rpow_zero, mul_one]
          _ = A ^ (1 - α) * B ^ α * (A ^ α * B ^ (-α)) := by ring
      have hstep_le : |iteratedDeriv m φ u - iteratedDeriv m φ v| ≤
          2 * K * (A ^ (1 - α) * B ^ α) * |u - v| ^ α := by
        calc |iteratedDeriv m φ u - iteratedDeriv m φ v| ≤ 2 * K * A := hsum
          _ = 2 * K * (A ^ (1 - α) * B ^ α * (A / B) ^ α) := by rw [← hA_eq]
          _ = 2 * K * (A ^ (1 - α) * B ^ α) * (A / B) ^ α := by ring
          _ ≤ 2 * K * (A ^ (1 - α) * B ^ α) * |u - v| ^ α := by gcongr
      exact hstep_le.trans_eq (by rw [hAB_rpow]; dsimp [K]; ring)

private lemma weighted_leibniz_pointwise {N : ℕ} {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ ∞ f₁)
    (hf₂ : ContDiff ℝ ∞ f₂) {C₁ C₂ M₀ E : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (_ : 1 ≤ M₀) (hE : 0 < E)
    (hb₁ : ∀ m ≤ N, ∀ x, |iteratedDeriv m f₁ x| ≤ C₁ * M₀ ^ m * E ^ m)
    (hb₂ : ∀ m ≤ N, ∀ x, |iteratedDeriv m f₂ x| ≤ C₂ * M₀ ^ m * E ^ m) :
    ∀ m ≤ N, ∀ x, |iteratedDeriv m (f₁ * f₂) x| ≤
      ((2 : ℝ) ^ N * C₁ * C₂) * M₀ ^ m * E ^ m := by
  intro m hm x
  have hM₀_nn : 0 ≤ M₀ := by linarith
  rw [iteratedDeriv_mul (hf₁.contDiffAt.of_le (by simp)) (hf₂.contDiffAt.of_le (by simp))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ Finset.range (m + 1),
        |(m.choose i : ℝ) * iteratedDeriv i f₁ x * iteratedDeriv (m - i) f₂ x|
      ≤ ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * (C₁ * C₂ * M₀ ^ m * E ^ m) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (α := ℝ) _)
        calc |iteratedDeriv i f₁ x| * |iteratedDeriv (m - i) f₂ x|
            ≤ (C₁ * M₀ ^ i * E ^ i) * (C₂ * M₀ ^ (m - i) * E ^ (m - i)) :=
              mul_le_mul (hb₁ i (hi_le.trans hm) x) (hb₂ (m - i) ((Nat.sub_le m i).trans hm) x)
                (abs_nonneg _) (by positivity)
          _ = C₁ * C₂ * (M₀ ^ i * M₀ ^ (m - i)) * (E ^ i * E ^ (m - i)) := by ring
          _ = C₁ * C₂ * M₀ ^ m * E ^ m := by rw [← pow_add, ← pow_add, Nat.add_sub_of_le hi_le]
    _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * (C₁ * C₂ * M₀ ^ m * E ^ m) := by
        rw [Finset.sum_mul]
    _ = (2 : ℝ) ^ m * (C₁ * C₂ * M₀ ^ m * E ^ m) := by
        rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ ((2 : ℝ) ^ N * C₁ * C₂) * M₀ ^ m * E ^ m := by
        have h2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hm
        have hnn : 0 ≤ C₁ * C₂ * M₀ ^ m * E ^ m := by positivity
        nlinarith

private lemma weighted_leibniz_holder {N : ℕ} {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ ∞ f₁)
    (hf₂ : ContDiff ℝ ∞ f₂) {C₁ C₂ D₁ D₂ M₀ E α : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (_ : 1 ≤ M₀) (hE : 0 < E)
    (hb₁ : ∀ m ≤ N, ∀ x, |iteratedDeriv m f₁ x| ≤ C₁ * M₀ ^ m * E ^ m)
    (hb₂ : ∀ m ≤ N, ∀ x, |iteratedDeriv m f₂ x| ≤ C₂ * M₀ ^ m * E ^ m)
    (hh₁ : ∀ m ≤ N, ∀ u v,
      |iteratedDeriv m f₁ u - iteratedDeriv m f₁ v| ≤
        D₁ * M₀ ^ m * E ^ ((m : ℝ) + α) * |u - v| ^ α)
    (hh₂ : ∀ m ≤ N, ∀ u v,
      |iteratedDeriv m f₂ u - iteratedDeriv m f₂ v| ≤
        D₂ * M₀ ^ m * E ^ ((m : ℝ) + α) * |u - v| ^ α) :
    ∀ m ≤ N, ∀ u v, |iteratedDeriv m (f₁ * f₂) u - iteratedDeriv m (f₁ * f₂) v| ≤
      ((2 : ℝ) ^ N * (D₁ * C₂ + C₁ * D₂)) * M₀ ^ m * E ^ ((m : ℝ) + α) * |u - v| ^ α := by
  intro m hm u v
  have hM₀_nn : 0 ≤ M₀ := by linarith
  rw [iteratedDeriv_mul (hf₁.contDiffAt.of_le (by simp)) (hf₂.contDiffAt.of_le (by simp)),
    iteratedDeriv_mul (hf₁.contDiffAt.of_le (by simp)) (hf₂.contDiffAt.of_le (by simp)),
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ Finset.range (m + 1),
        |(m.choose i : ℝ) * iteratedDeriv i f₁ u * iteratedDeriv (m - i) f₂ u -
          (m.choose i : ℝ) * iteratedDeriv i f₁ v * iteratedDeriv (m - i) f₂ v|
      ≤ ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * ((D₁ * C₂ + C₁ * D₂) * M₀ ^ m * E ^ ((m : ℝ) + α) * |u - v| ^ α) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hdecomp :
            (m.choose i : ℝ) * iteratedDeriv i f₁ u * iteratedDeriv (m - i) f₂ u -
              (m.choose i : ℝ) * iteratedDeriv i f₁ v * iteratedDeriv (m - i) f₂ v =
            (m.choose i : ℝ) *
              ((iteratedDeriv i f₁ u - iteratedDeriv i f₁ v) * iteratedDeriv (m - i) f₂ u +
                iteratedDeriv i f₁ v *
                  (iteratedDeriv (m - i) f₂ u - iteratedDeriv (m - i) f₂ v)) := by ring
        rw [hdecomp, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (Nat.cast_nonneg (α := ℝ) _)
        rw [abs_mul, abs_mul]
        have hE1 : E ^ ((i : ℝ) + α) * E ^ (m - i) = E ^ ((m : ℝ) + α) := by
          rw [← Real.rpow_natCast E (m - i), ← Real.rpow_add hE]
          congr 1; rw [Nat.cast_sub hi_le]; ring
        have hE2 : E ^ i * E ^ (((m - i : ℕ) : ℝ) + α) = E ^ ((m : ℝ) + α) := by
          rw [← Real.rpow_natCast E i, ← Real.rpow_add hE]
          congr 1; rw [Nat.cast_sub hi_le]; ring
        have ht1 : |iteratedDeriv i f₁ u - iteratedDeriv i f₁ v| * |iteratedDeriv (m - i) f₂ u| ≤
            D₁ * C₂ * M₀ ^ m * E ^ ((m : ℝ) + α) * |u - v| ^ α := by
          calc |iteratedDeriv i f₁ u - iteratedDeriv i f₁ v| * |iteratedDeriv (m - i) f₂ u|
              ≤ (D₁ * M₀ ^ i * E ^ ((i : ℝ) + α) * |u - v| ^ α) *
                  (C₂ * M₀ ^ (m - i) * E ^ (m - i)) :=
                mul_le_mul (hh₁ i (hi_le.trans hm) u v) (hb₂ (m - i) ((Nat.sub_le m i).trans hm) u)
                  (abs_nonneg _) (by positivity)
            _ = D₁ * C₂ * (M₀ ^ i * M₀ ^ (m - i)) *
                  (E ^ ((i : ℝ) + α) * E ^ (m - i)) * |u - v| ^ α := by ring
            _ = D₁ * C₂ * M₀ ^ m * E ^ ((m : ℝ) + α) * |u - v| ^ α := by
                rw [← pow_add, Nat.add_sub_of_le hi_le, hE1]
        have ht2 :
            |iteratedDeriv i f₁ v| * |iteratedDeriv (m - i) f₂ u - iteratedDeriv (m - i) f₂ v| ≤
              C₁ * D₂ * M₀ ^ m * E ^ ((m : ℝ) + α) * |u - v| ^ α := by
          calc |iteratedDeriv i f₁ v| * |iteratedDeriv (m - i) f₂ u - iteratedDeriv (m - i) f₂ v|
              ≤ (C₁ * M₀ ^ i * E ^ i) *
                  (D₂ * M₀ ^ (m - i) * E ^ (((m - i : ℕ) : ℝ) + α) * |u - v| ^ α) :=
                mul_le_mul (hb₁ i (hi_le.trans hm) v)
                  (hh₂ (m - i) ((Nat.sub_le m i).trans hm) u v) (abs_nonneg _) (by positivity)
            _ = C₁ * D₂ * (M₀ ^ i * M₀ ^ (m - i)) *
                  (E ^ i * E ^ (((m - i : ℕ) : ℝ) + α)) * |u - v| ^ α := by ring
            _ = C₁ * D₂ * M₀ ^ m * E ^ ((m : ℝ) + α) * |u - v| ^ α := by
                rw [← pow_add, Nat.add_sub_of_le hi_le, hE2]
        linarith
    _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) *
          ((D₁ * C₂ + C₁ * D₂) * M₀ ^ m * E ^ ((m : ℝ) + α) * |u - v| ^ α) := by
        rw [Finset.sum_mul]
    _ = (2 : ℝ) ^ m * ((D₁ * C₂ + C₁ * D₂) * M₀ ^ m * E ^ ((m : ℝ) + α) * |u - v| ^ α) := by
        rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ ((2 : ℝ) ^ N * (D₁ * C₂ + C₁ * D₂)) * M₀ ^ m * E ^ ((m : ℝ) + α) * |u - v| ^ α := by
        have h2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hm
        have hnn : 0 ≤ (D₁ * C₂ + C₁ * D₂) * M₀ ^ m * E ^ ((m : ℝ) + α) * |u - v| ^ α :=
          mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) α)
        nlinarith

private lemma inv_s_bounds {g₀ : ℝ} (hg₀ : 1 ≤ g₀) (N : ℕ) :
    ∃ A_inv B_inv : ℝ, 0 < A_inv ∧ 0 < B_inv ∧
      ∀ {s : ℝ → ℝ}, ContDiff ℝ ∞ s → (∀ x, g₀⁻¹ ≤ s x) →
        ∀ {M₀ E : ℝ}, 1 ≤ M₀ → 0 < E →
          ∀ {Cs : ℝ}, 1 ≤ Cs →
            (∀ m, 1 ≤ m → m ≤ N → ∀ x, |iteratedDeriv m s x| ≤ Cs * M₀ ^ m * E ^ m) →
            (∀ m ≤ N, ∀ x,
              |iteratedDeriv m (fun y ↦ (s y)⁻¹) x| ≤ A_inv * Cs ^ m * M₀ ^ m * E ^ m) ∧
            (∀ {α Ds : ℝ}, 0 < α → α ≤ 1 → 1 ≤ Ds →
              (∀ m ≤ N, ∀ u v,
                |iteratedDeriv m s u - iteratedDeriv m s v| ≤
                  Ds * M₀ ^ m * E ^ ((m : ℝ) + α) * |u - v| ^ α) →
              ∀ m ≤ N, ∀ u v,
                |iteratedDeriv m (fun y ↦ (s y)⁻¹) u - iteratedDeriv m (fun y ↦ (s y)⁻¹) v| ≤
                  B_inv * Cs ^ m * Ds * M₀ ^ m * E ^ ((m : ℝ) + α) * |u - v| ^ α) := by
  have hg₀_pos : 0 < g₀ := lt_of_lt_of_le zero_lt_one hg₀
  induction N with
  | zero =>
    refine ⟨g₀, g₀ ^ 2, hg₀_pos, by positivity, ?_⟩
    intro s _ hs_ge M₀ E _ _ Cs _ _
    have hs_pos : ∀ x, 0 < s x := fun x ↦ lt_of_lt_of_le (inv_pos.mpr hg₀_pos) (hs_ge x)
    have hs_inv_le : ∀ x, |(s x)⁻¹| ≤ g₀ := fun x ↦ by
      rw [abs_of_pos (inv_pos.mpr (hs_pos x))]; exact inv_le_of_inv_le₀ hg₀_pos (hs_ge x)
    refine ⟨fun m hm x ↦ by obtain rfl := Nat.eq_zero_of_le_zero hm; simpa using hs_inv_le x, ?_⟩
    intro α Ds _ _ hDs hhs m hm u v
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    simp only [iteratedDeriv_zero, pow_zero, mul_one, Nat.cast_zero, zero_add]
    have hdiff : (s u)⁻¹ - (s v)⁻¹ = (s v - s u) * (s u)⁻¹ * (s v)⁻¹ := by
      field_simp [(hs_pos u).ne', (hs_pos v).ne']
    have hDs_nn : 0 ≤ Ds * E ^ α * |u - v| ^ α :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) α)
    calc |(s u)⁻¹ - (s v)⁻¹| = |s u - s v| * |(s u)⁻¹| * |(s v)⁻¹| := by
          rw [hdiff, abs_mul, abs_mul, abs_sub_comm]
      _ ≤ (Ds * E ^ α * |u - v| ^ α) * g₀ * g₀ := by
          have h0 := hhs 0 le_rfl u v
          simp only [iteratedDeriv_zero, pow_zero, mul_one, Nat.cast_zero, zero_add] at h0
          exact mul_le_mul (mul_le_mul h0 (hs_inv_le u) (abs_nonneg _) hDs_nn)
            (hs_inv_le v) (by positivity) (by positivity)
      _ = g₀ ^ 2 * Ds * E ^ α * |u - v| ^ α := by ring
  | succ k ih =>
    rcases ih with ⟨Ak, Bk, hAk, hBk, hih⟩
    let A_next : ℝ := max g₀ ((2 : ℝ) ^ (2 * k) * Ak ^ 2)
    let B_next : ℝ := max (g₀ ^ 2) ((2 : ℝ) ^ (2 * k) * (2 * Ak * Bk + Ak ^ 2))
    refine ⟨A_next, B_next, lt_of_lt_of_le hg₀_pos (le_max_left _ _),
      lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
    intro s hs_cd hs_ge M₀ E hM₀ hE Cs hCs hbs
    have hs_pos : ∀ x, 0 < s x := fun x ↦ lt_of_lt_of_le (inv_pos.mpr hg₀_pos) (hs_ge x)
    have hs_inv_le : ∀ x, |(s x)⁻¹| ≤ g₀ := fun x ↦ by
      rw [abs_of_pos (inv_pos.mpr (hs_pos x))]; exact inv_le_of_inv_le₀ hg₀_pos (hs_ge x)
    let q : ℝ → ℝ := fun y ↦ (s y)⁻¹
    have hq_cd : ContDiff ℝ ∞ q := hs_cd.inv fun x ↦ (hs_pos x).ne'
    have hderiv_q : deriv q = -(q * q * deriv s) := by
      ext y
      have hd : HasDerivAt q (-deriv s y / s y ^ 2) y :=
        (hs_cd.differentiable (by simp) y).hasDerivAt.inv (hs_pos y).ne'
      change deriv q y = -(q y * q y * deriv s y)
      rw [hd.deriv]; dsimp [q]; field_simp [(hs_pos y).ne']
    rcases hih hs_cd hs_ge hM₀ hE hCs
      (fun m hm1 hmk x ↦ hbs m hm1 (hmk.trans (Nat.le_succ k)) x) with ⟨hq_pt, hq_hol_fn⟩
    have hq_pt' : ∀ m ≤ k, ∀ x, |iteratedDeriv m q x| ≤ Ak * (Cs * M₀) ^ m * E ^ m := fun m hm x ↦
      (hq_pt m hm x).trans_eq (by rw [mul_pow]; ring)
    have hCM₀ : 1 ≤ Cs * M₀ := one_le_mul_of_one_le_of_one_le hCs hM₀
    have hqq_pt := weighted_leibniz_pointwise hq_cd hq_cd hAk.le hAk.le hCM₀ hE hq_pt' hq_pt'
    have hds_cd : ContDiff ℝ ∞ (deriv s) := hs_cd.deriv' (n := ∞)
    have hds_pt : ∀ m ≤ k, ∀ x, |iteratedDeriv m (deriv s) x| ≤
        (Cs * M₀ * E) * (Cs * M₀) ^ m * E ^ m := fun m hm x ↦ by
      rw [← iteratedDeriv_succ']
      have hCs_pow : Cs ≤ Cs * Cs ^ m := by
        simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ hCs (n := m)) (by linarith)
      exact (hbs (m + 1) (Nat.succ_pos m) (Nat.succ_le_succ hm) x).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCs_pow (by positivity))
          (by positivity)).trans_eq (by rw [pow_succ, pow_succ, mul_pow]; ring))
    have hprod_pt := weighted_leibniz_pointwise (hq_cd.mul hq_cd) hds_cd
      (by positivity) (by positivity) hCM₀ hE hqq_pt hds_pt
    refine ⟨?_, ?_⟩
    · intro m hm x
      cases m with
      | zero =>
        simp only [iteratedDeriv_zero, pow_zero, mul_one]
        exact (hs_inv_le x).trans (le_max_left _ _)
      | succ m =>
        rw [iteratedDeriv_succ', hderiv_q, iteratedDeriv_neg, abs_neg]
        have hp := hprod_pt m (Nat.le_of_succ_le_succ hm) x
        have h2k : (2 : ℝ) ^ k * ((2 : ℝ) ^ k * Ak * Ak) = (2 : ℝ) ^ (2 * k) * Ak ^ 2 := by
          rw [two_mul, pow_add]; ring
        refine (hp.trans_eq ?_).trans
          ((mul_le_mul_of_nonneg_right (le_max_right _ _)
            (by positivity : 0 ≤ Cs ^ (m + 1) * M₀ ^ (m + 1) * E ^ (m + 1))).trans_eq (by ring))
        rw [mul_pow, pow_succ, pow_succ, pow_succ]
        linear_combination (Cs * Cs ^ m * M₀ * M₀ ^ m * E * E ^ m) * h2k
    · intro α Ds hα0 hα1 hDs hhs m hm u v
      have hq_hol := hq_hol_fn hα0 hα1 hDs
        (fun m' hm' u' v' ↦ hhs m' (hm'.trans (Nat.le_succ k)) u' v')
      have hq_hol' : ∀ m' ≤ k, ∀ u' v', |iteratedDeriv m' q u' - iteratedDeriv m' q v'| ≤
          (Bk * Ds) * (Cs * M₀) ^ m' * E ^ ((m' : ℝ) + α) * |u' - v'| ^ α := fun m' hm' u' v' ↦
        (hq_hol m' hm' u' v').trans_eq (by rw [mul_pow]; ring)
      have hqq_hol := weighted_leibniz_holder hq_cd hq_cd hAk.le hAk.le
        (by positivity) (by positivity) hCM₀ hE hq_pt' hq_pt' hq_hol' hq_hol'
      have hds_hol : ∀ m' ≤ k, ∀ u' v',
          |iteratedDeriv m' (deriv s) u' - iteratedDeriv m' (deriv s) v'| ≤
            (Cs * Ds * M₀ * E) * (Cs * M₀) ^ m' * E ^ ((m' : ℝ) + α) * |u' - v'| ^ α :=
        fun m' hm' u' v' ↦ by
          rw [← iteratedDeriv_succ' (n := m')]
          have hh := hhs (m' + 1) (Nat.succ_le_succ hm') u' v'
          have hE_eq : E ^ (((m' + 1 : ℕ) : ℝ) + α) = E * E ^ ((m' : ℝ) + α) := by
            have he : (((m' + 1 : ℕ) : ℝ) + α) = (1 : ℝ) + ((m' : ℝ) + α) := by push_cast; ring
            rw [he, Real.rpow_add hE, Real.rpow_one]
          rw [hE_eq, pow_succ'] at hh
          have hCs_pow : (1 : ℝ) ≤ Cs * Cs ^ m' :=
            one_le_mul_of_one_le_of_one_le hCs (one_le_pow₀ hCs)
          exact (hh.trans (by
            simpa using mul_le_mul_of_nonneg_right hCs_pow
              (mul_nonneg (by positivity : 0 ≤ Ds * (M₀ * M₀ ^ m') * (E * E ^ ((m' : ℝ) + α)))
                (Real.rpow_nonneg (abs_nonneg (u' - v')) α)))).trans_eq (by rw [mul_pow]; ring)
      have hprod_hol := weighted_leibniz_holder (hq_cd.mul hq_cd) hds_cd
        (by positivity) (by positivity) (by positivity) (by positivity)
        hCM₀ hE hqq_pt hds_pt hqq_hol hds_hol
      cases m with
      | zero =>
        simp only [iteratedDeriv_zero, pow_zero, mul_one, Nat.cast_zero, zero_add]
        have hdiff : (s u)⁻¹ - (s v)⁻¹ = (s v - s u) * (s u)⁻¹ * (s v)⁻¹ := by
          field_simp [(hs_pos u).ne', (hs_pos v).ne']
        have hDs_nn : 0 ≤ Ds * E ^ α * |u - v| ^ α :=
          mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) α)
        have h0' : |(s u)⁻¹ - (s v)⁻¹| ≤ g₀ ^ 2 * (Ds * E ^ α * |u - v| ^ α) := by
          rw [hdiff, abs_mul, abs_mul, abs_sub_comm]
          have hh0 := hhs 0 (Nat.zero_le _) u v
          simp only [iteratedDeriv_zero, pow_zero, mul_one, Nat.cast_zero, zero_add] at hh0
          exact (mul_le_mul (mul_le_mul hh0 (hs_inv_le u) (abs_nonneg _) hDs_nn)
            (hs_inv_le v) (by positivity) (by positivity)).trans_eq (by ring)
        exact (h0'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hDs_nn)).trans_eq (by ring)
      | succ m =>
        rw [iteratedDeriv_succ', hderiv_q, iteratedDeriv_neg, iteratedDeriv_neg,
          neg_sub_neg, abs_sub_comm]
        have hp := hprod_hol m (Nat.le_of_succ_le_succ hm) u v
        have hE_eq : E * E ^ ((m : ℝ) + α) = E ^ (((m + 1 : ℕ) : ℝ) + α) := by
          calc E * E ^ ((m : ℝ) + α) = E ^ (1 : ℝ) * E ^ ((m : ℝ) + α) := by rw [Real.rpow_one]
            _ = E ^ ((1 : ℝ) + ((m : ℝ) + α)) := (Real.rpow_add hE _ _).symm
            _ = E ^ (((m + 1 : ℕ) : ℝ) + α) := by congr 1; push_cast; ring
        have h2k : (2 : ℝ) ^ k *
            (((2 : ℝ) ^ k * (Bk * Ds * Ak + Ak * (Bk * Ds))) * (Cs * M₀ * E) +
              ((2 : ℝ) ^ k * Ak * Ak) * (Cs * Ds * M₀ * E)) =
            ((2 : ℝ) ^ (2 * k) * (2 * Ak * Bk + Ak ^ 2) * Cs) * Ds * M₀ * E := by
          rw [two_mul, pow_add]; ring
        refine (hp.trans_eq ?_).trans
          ((mul_le_mul_of_nonneg_right (le_max_right _ _)
            (mul_nonneg (by positivity : 0 ≤ Cs ^ (m + 1) * Ds * M₀ ^ (m + 1) *
                E ^ (((m + 1 : ℕ) : ℝ) + α))
              (Real.rpow_nonneg (abs_nonneg _) α))).trans_eq (by ring))
        rw [h2k, mul_pow, pow_succ, pow_succ, ← hE_eq]; ring

private lemma comp_gInv_bounds {k : ℕ} {g₀ Cs Ds : ℝ} (hg₀ : 1 ≤ g₀)
    (hCs : 1 ≤ Cs) (hDs : 1 ≤ Ds) :
    ∃ C_comp D_comp : ℝ, 1 ≤ C_comp ∧ 1 ≤ D_comp ∧
      ∀ {φ g : ℝ → ℝ}, ContDiff ℝ ∞ φ → ContDiff ℝ ∞ g →
        (∀ x, g₀⁻¹ ≤ deriv g x ∧ deriv g x ≤ g₀) →
        let gInv := globalSmoothInv g
        let s := fun x ↦ deriv g (gInv x)
        ∀ {M₀ E : ℝ}, 1 ≤ M₀ → 0 < E →
          (∀ m, 1 ≤ m → m < k → ∀ x, |iteratedDeriv m s x| ≤ Cs * M₀ ^ m * E ^ m) →
          ∀ {Cφ : ℝ}, 1 ≤ Cφ →
            (∀ m ≤ k, ∀ x, |iteratedDeriv m φ x| ≤ Cφ * M₀ ^ m * E ^ m) →
            (∀ m ≤ k, ∀ x, |iteratedDeriv m (φ ∘ gInv) x| ≤ C_comp * Cφ * M₀ ^ m * E ^ m) ∧
            (∀ {α Dφ : ℝ}, 0 < α → α ≤ 1 → 1 ≤ Dφ →
              (∀ m < k, ∀ u v, |iteratedDeriv m s u - iteratedDeriv m s v| ≤
                Ds * M₀ ^ m * E ^ ((m : ℝ) + α) * |u - v| ^ α) →
              (∀ m ≤ k, ∀ u v, |iteratedDeriv m φ u - iteratedDeriv m φ v| ≤
                Dφ * M₀ ^ m * E ^ ((m : ℝ) + α) * |u - v| ^ α) →
              ∀ m ≤ k, ∀ u v,
                |iteratedDeriv m (φ ∘ gInv) u - iteratedDeriv m (φ ∘ gInv) v| ≤
                  D_comp * (Cφ + Dφ) * M₀ ^ m * E ^ ((m : ℝ) + α) * |u - v| ^ α) := by
  have hg₀_pos : 0 < g₀ := lt_of_lt_of_le zero_lt_one hg₀
  induction k with
  | zero =>
    refine ⟨1, g₀, le_rfl, hg₀, ?_⟩
    intro φ g _ hg_cd hg_bounds gInv _ M₀ E _ _ _ Cφ hCφ hbφ
    have hg_diff : Differentiable ℝ g := hg_cd.differentiable (by simp)
    refine ⟨fun m hm x ↦ by obtain rfl := Nat.eq_zero_of_le_zero hm; simpa using hbφ 0 le_rfl _, ?_⟩
    intro α Dφ hα0 hα1 hDφ _ hhφ m hm u v
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    simp only [iteratedDeriv_zero, pow_zero, mul_one, Nat.cast_zero, zero_add]
    have hlip := abs_globalSmoothInv_sub_le hg_diff (inv_pos.mpr hg₀_pos)
      (fun x ↦ (hg_bounds x).1) u v
    rw [one_div, inv_inv] at hlip
    have hg₀α : g₀ ^ α ≤ g₀ :=
      (Real.rpow_le_rpow_of_exponent_le hg₀ hα1).trans_eq (Real.rpow_one g₀)
    have h0 := hhφ 0 le_rfl (gInv u) (gInv v)
    simp only [iteratedDeriv_zero, pow_zero, mul_one, Nat.cast_zero, zero_add] at h0
    calc |φ (gInv u) - φ (gInv v)|
        ≤ Dφ * E ^ α * (g₀ * |u - v|) ^ α :=
          h0.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg _) hlip hα0.le) (by positivity))
      _ = g₀ ^ α * Dφ * E ^ α * |u - v| ^ α := by
          rw [Real.mul_rpow hg₀_pos.le (abs_nonneg _)]; ring
      _ ≤ g₀ * (Cφ + Dφ) * E ^ α * |u - v| ^ α := by
          have h1 : g₀ ^ α * Dφ ≤ g₀ * (Cφ + Dφ) :=
            mul_le_mul hg₀α (by linarith) (by positivity) hg₀_pos.le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity))
            (Real.rpow_nonneg (abs_nonneg _) α)
  | succ j ih =>
    rcases ih with ⟨Cj, Dj, hCj1, hDj1, hih⟩
    obtain ⟨A_inv, B_inv, hA_inv, hB_inv, hinv⟩ := inv_s_bounds hg₀ j
    let C_next : ℝ := max 1 ((2 : ℝ) ^ j * (A_inv * Cs ^ j) * Cj)
    let D_next : ℝ := max g₀
      ((2 : ℝ) ^ j * ((B_inv * Cs ^ j * Ds) * Cj + (A_inv * Cs ^ j) * (2 * Dj)))
    refine ⟨C_next, D_next, le_max_left _ _, le_max_of_le_left hg₀, ?_⟩
    intro φ g hφ_cd hg_cd hg_bounds gInv s M₀ E hM₀ hE hbs Cφ hCφ hbφ
    have hg_diff : Differentiable ℝ g := hg_cd.differentiable (by simp)
    have hc₁ : 0 < g₀⁻¹ := inv_pos.mpr hg₀_pos
    have hgInv_cd : ContDiff ℝ ∞ gInv :=
      contDiff_globalSmoothInv hg_cd hc₁ (fun x ↦ (hg_bounds x).1)
    have hs_cd : ContDiff ℝ ∞ s := (hg_cd.deriv' (n := ∞)).comp hgInv_cd
    have hs_ge : ∀ x, g₀⁻¹ ≤ s x := fun x ↦ (hg_bounds (gInv x)).1
    rcases hinv hs_cd hs_ge hM₀ hE hCs
      (fun m hm1 hmj x ↦ hbs m hm1 (Nat.lt_succ_of_le hmj) x) with ⟨hq_pt, hq_hol_fn⟩
    have hq_pt' : ∀ m ≤ j, ∀ x,
        |iteratedDeriv m (fun y ↦ (s y)⁻¹) x| ≤ (A_inv * Cs ^ j) * M₀ ^ m * E ^ m := fun m hm x ↦
      (hq_pt m hm x).trans (by
        have hc : Cs ^ m ≤ Cs ^ j := pow_le_pow_right₀ hCs hm
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hA_inv.le) (by positivity))
          (by positivity))
    let ψ₁ : ℝ → ℝ := fun x ↦ (M₀ * E)⁻¹ * deriv φ x
    have hψ₁_cd : ContDiff ℝ ∞ ψ₁ := contDiff_const.mul (hφ_cd.deriv' (n := ∞))
    have hbψ₁ : ∀ m ≤ j, ∀ x, |iteratedDeriv m ψ₁ x| ≤ Cφ * M₀ ^ m * E ^ m := fun m hm x ↦ by
      change |iteratedDeriv m (fun z ↦ (M₀ * E)⁻¹ * deriv φ z) x| ≤ _
      rw [iteratedDeriv_const_mul_field, ← iteratedDeriv_succ' (n := m), abs_mul,
        abs_of_pos (inv_pos.mpr (by positivity))]
      have hb := hbφ (m + 1) (Nat.succ_le_succ hm) x
      refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
      rw [pow_succ, pow_succ]; field_simp [(by positivity : M₀ ≠ 0), hE.ne']
    rcases hih hψ₁_cd hg_cd hg_bounds hM₀ hE
      (fun m hm1 hmj x ↦ hbs m hm1 (Nat.lt_succ_of_lt hmj) x) hCφ hbψ₁ with ⟨hc_pt, hc_hol_fn⟩
    have hderiv_comp : deriv (φ ∘ gInv) = (M₀ * E) • ((fun y ↦ (s y)⁻¹) * (ψ₁ ∘ gInv)) := by
      ext y
      have hd1 : HasDerivAt (φ ∘ gInv) (deriv φ (gInv y) * deriv gInv y) y :=
        ((hφ_cd.differentiable (by simp) (gInv y)).hasDerivAt).comp y
          (hgInv_cd.differentiable (by simp) y).hasDerivAt
      rw [hd1.deriv, deriv_globalSmoothInv hg_diff hc₁ (fun x ↦ (hg_bounds x).1) y]
      simp only [Pi.smul_apply, Pi.mul_apply, Function.comp_apply, smul_eq_mul, s, ψ₁, gInv]
      field_simp [(by positivity : M₀ ≠ 0), hE.ne']
    have hprod_pt := weighted_leibniz_pointwise
      (hs_cd.inv fun x ↦ (lt_of_lt_of_le hc₁ (hs_ge x)).ne')
      (hψ₁_cd.comp hgInv_cd) (by positivity) (by positivity) hM₀ hE hq_pt' hc_pt
    refine ⟨?_, ?_⟩
    · intro m hm x
      cases m with
      | zero =>
        simp only [iteratedDeriv_zero, Function.comp_apply, pow_zero, mul_one]
        have h1 : (1 : ℝ) ≤ C_next := le_max_left _ _
        exact (hbφ 0 (Nat.zero_le _) (gInv x)).trans
          (by simpa using mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Cφ))
      | succ m =>
        rw [iteratedDeriv_succ', hderiv_comp, iteratedDeriv_const_smul_field, smul_eq_mul,
          abs_mul, abs_of_pos (by positivity)]
        have hp := hprod_pt m (Nat.le_of_succ_le_succ hm) x
        calc M₀ * E * |iteratedDeriv m ((fun y ↦ (s y)⁻¹) * (ψ₁ ∘ gInv)) x|
            ≤ M₀ * E * (((2 : ℝ) ^ j * (A_inv * Cs ^ j) * (Cj * Cφ)) * M₀ ^ m * E ^ m) :=
              mul_le_mul_of_nonneg_left hp (by positivity)
          _ = ((2 : ℝ) ^ j * (A_inv * Cs ^ j) * Cj) * (Cφ * M₀ ^ (m + 1) * E ^ (m + 1)) := by
              rw [pow_succ, pow_succ]; ring
          _ ≤ C_next * Cφ * M₀ ^ (m + 1) * E ^ (m + 1) :=
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans_eq (by ring)
    · intro α Dφ hα0 hα1 hDφ hhs hhφ m hm u v
      have hq_hol := hq_hol_fn hα0 hα1 hDs
        (fun m' hm' u' v' ↦ hhs m' (Nat.lt_succ_of_le hm') u' v')
      have hq_hol' : ∀ m' ≤ j, ∀ u' v',
          |iteratedDeriv m' (fun y ↦ (s y)⁻¹) u' - iteratedDeriv m' (fun y ↦ (s y)⁻¹) v'| ≤
            (B_inv * Cs ^ j * Ds) * M₀ ^ m' * E ^ ((m' : ℝ) + α) * |u' - v'| ^ α :=
        fun m' hm' u' v' ↦ (hq_hol m' hm' u' v').trans (by
          have hc : Cs ^ m' ≤ Cs ^ j := pow_le_pow_right₀ hCs hm'
          have h1 : B_inv * Cs ^ m' * Ds ≤ B_inv * Cs ^ j * Ds :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hB_inv.le) (by linarith)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity))
              (by positivity)) (Real.rpow_nonneg (abs_nonneg _) α))
      have hhψ₁ : ∀ m' ≤ j, ∀ u' v', |iteratedDeriv m' ψ₁ u' - iteratedDeriv m' ψ₁ v'| ≤
          Dφ * M₀ ^ m' * E ^ ((m' : ℝ) + α) * |u' - v'| ^ α := fun m' hm' u' v' ↦ by
        change |iteratedDeriv m' (fun z ↦ (M₀ * E)⁻¹ * deriv φ z) u' -
          iteratedDeriv m' (fun z ↦ (M₀ * E)⁻¹ * deriv φ z) v'| ≤ _
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, ← mul_sub,
          ← iteratedDeriv_succ' (n := m'), abs_mul,
          abs_of_pos (inv_pos.mpr (by positivity))]
        have hh := hhφ (m' + 1) (Nat.succ_le_succ hm') u' v'
        have hE_eq : E ^ (((m' + 1 : ℕ) : ℝ) + α) = E * E ^ ((m' : ℝ) + α) := by
          have he : (((m' + 1 : ℕ) : ℝ) + α) = (1 : ℝ) + ((m' : ℝ) + α) := by push_cast; ring
          rw [he, Real.rpow_add hE, Real.rpow_one]
        rw [hE_eq, pow_succ'] at hh
        refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
        field_simp [(by positivity : M₀ ≠ 0), hE.ne']
      have hc_hol := hc_hol_fn hα0 hα1 hDφ
        (fun m' hm' u' v' ↦ hhs m' (Nat.lt_succ_of_lt hm') u' v') hhψ₁
      have hprod_hol := weighted_leibniz_holder
        (hs_cd.inv fun x ↦ (lt_of_lt_of_le hc₁ (hs_ge x)).ne')
        (hψ₁_cd.comp hgInv_cd) (by positivity) (by positivity) (by positivity) (by positivity)
        hM₀ hE hq_pt' hc_pt hq_hol' hc_hol
      cases m with
      | zero =>
        simp only [iteratedDeriv_zero, Function.comp_apply, pow_zero, mul_one, Nat.cast_zero,
          zero_add]
        have hlip := abs_globalSmoothInv_sub_le hg_diff hc₁ (fun x ↦ (hg_bounds x).1) u v
        rw [one_div, inv_inv] at hlip
        have hg₀α : g₀ ^ α ≤ g₀ :=
          (Real.rpow_le_rpow_of_exponent_le hg₀ hα1).trans_eq (Real.rpow_one g₀)
        have h0 := hhφ 0 (Nat.zero_le _) (gInv u) (gInv v)
        simp only [iteratedDeriv_zero, pow_zero, mul_one, Nat.cast_zero, zero_add] at h0
        calc |φ (gInv u) - φ (gInv v)|
            ≤ Dφ * E ^ α * (g₀ * |u - v|) ^ α :=
              h0.trans (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (abs_nonneg _) hlip hα0.le) (by positivity))
          _ = g₀ ^ α * Dφ * (E ^ α * |u - v| ^ α) := by
              rw [Real.mul_rpow hg₀_pos.le (abs_nonneg _)]; ring
          _ ≤ D_next * (Cφ + Dφ) * E ^ α * |u - v| ^ α := by
              have h1 : g₀ ^ α * Dφ ≤ D_next * (Cφ + Dφ) :=
                mul_le_mul (hg₀α.trans (le_max_left _ _)) (by linarith) (by positivity)
                  (lt_of_lt_of_le hg₀_pos (le_max_left _ _)).le
              exact (mul_le_mul_of_nonneg_right h1
                (mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) α))).trans_eq (by ring)
      | succ m =>
        rw [iteratedDeriv_succ', hderiv_comp, iteratedDeriv_const_smul_field,
          iteratedDeriv_const_smul_field, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
          abs_of_pos (by positivity)]
        have hp := hprod_hol m (Nat.le_of_succ_le_succ hm) u v
        have hE_eq : E * E ^ ((m : ℝ) + α) = E ^ (((m + 1 : ℕ) : ℝ) + α) := by
          calc E * E ^ ((m : ℝ) + α) = E ^ (1 : ℝ) * E ^ ((m : ℝ) + α) := by rw [Real.rpow_one]
            _ = E ^ ((1 : ℝ) + ((m : ℝ) + α)) := (Real.rpow_add hE _ _).symm
            _ = E ^ (((m + 1 : ℕ) : ℝ) + α) := by congr 1; push_cast; ring
        have hcoef_le :
            (2 : ℝ) ^ j * ((B_inv * Cs ^ j * Ds) * (Cj * Cφ) +
              (A_inv * Cs ^ j) * (Dj * (Cφ + Dφ))) ≤
            D_next * (Cφ + Dφ) := by
          have t1 : (B_inv * Cs ^ j * Ds) * (Cj * Cφ) ≤
              (B_inv * Cs ^ j * Ds * Cj) * (Cφ + Dφ) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have t2 : (A_inv * Cs ^ j) * (Dj * (Cφ + Dφ)) ≤
              (A_inv * Cs ^ j * (2 * Dj)) * (Cφ + Dφ) := by
            have hd2 : Dj ≤ 2 * Dj := by linarith
            have hc2 : Dj * (Cφ + Dφ) ≤ (2 * Dj) * (Cφ + Dφ) :=
              mul_le_mul_of_nonneg_right hd2 (by positivity)
            exact (mul_le_mul_of_nonneg_left hc2 (by positivity)).trans_eq (by ring)
          have h3 : (2 : ℝ) ^ j * ((B_inv * Cs ^ j * Ds) * (Cj * Cφ) +
              (A_inv * Cs ^ j) * (Dj * (Cφ + Dφ))) ≤
              ((2 : ℝ) ^ j * ((B_inv * Cs ^ j * Ds) * Cj + (A_inv * Cs ^ j) * (2 * Dj))) *
                (Cφ + Dφ) :=
            (mul_le_mul_of_nonneg_left (add_le_add t1 t2) (by positivity)).trans_eq (by ring)
          exact h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        calc M₀ * E * |iteratedDeriv m ((fun y ↦ (s y)⁻¹) * (ψ₁ ∘ gInv)) u -
              iteratedDeriv m ((fun y ↦ (s y)⁻¹) * (ψ₁ ∘ gInv)) v|
            ≤ M₀ * E * (((2 : ℝ) ^ j * ((B_inv * Cs ^ j * Ds) * (Cj * Cφ) +
                (A_inv * Cs ^ j) * (Dj * (Cφ + Dφ)))) *
                M₀ ^ m * E ^ ((m : ℝ) + α) * |u - v| ^ α) :=
              mul_le_mul_of_nonneg_left hp (by positivity)
          _ = ((2 : ℝ) ^ j * ((B_inv * Cs ^ j * Ds) * (Cj * Cφ) +
                (A_inv * Cs ^ j) * (Dj * (Cφ + Dφ)))) *
                (M₀ ^ (m + 1) * E ^ (((m + 1 : ℕ) : ℝ) + α) * |u - v| ^ α) := by
              rw [pow_succ, ← hE_eq]; ring
          _ ≤ D_next * (Cφ + Dφ) * M₀ ^ (m + 1) *
                E ^ (((m + 1 : ℕ) : ℝ) + α) * |u - v| ^ α :=
              (mul_le_mul_of_nonneg_right hcoef_le
                (mul_nonneg (by positivity)
                  (Real.rpow_nonneg (abs_nonneg _) α))).trans_eq (by ring)

private lemma deriv_gInv_bounds {g₀ K_LK : ℝ} (hg₀ : 1 ≤ g₀) (hKLK1 : 1 ≤ K_LK) (n : ℕ) :
    ∃ Cs Ds : ℝ, 1 ≤ Cs ∧ 1 ≤ Ds ∧
      ∀ {ψ g : ℝ → ℝ}, ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ g →
        (∀ x, deriv g x = 1 + ψ x) →
        (∀ x, g₀⁻¹ ≤ deriv g x ∧ deriv g x ≤ g₀) →
        let gInv := globalSmoothInv g
        let s := fun x ↦ deriv g (gInv x)
        ∀ {M₀ E : ℝ}, 1 ≤ M₀ → 0 < E →
          (∀ m ≤ n, ∀ x, |iteratedDeriv m ψ x| ≤ K_LK * M₀ ^ m * E ^ m) →
          (∀ m, 1 ≤ m → m ≤ n → ∀ x, |iteratedDeriv m s x| ≤ Cs * M₀ ^ m * E ^ m) ∧
          (∀ {α : ℝ}, 0 < α → α ≤ 1 →
            (∀ m ≤ n, ∀ u v, |iteratedDeriv m ψ u - iteratedDeriv m ψ v| ≤
              K_LK * M₀ ^ m * E ^ ((m : ℝ) + α) * |u - v| ^ α) →
            ∀ m ≤ n, ∀ u v, |iteratedDeriv m s u - iteratedDeriv m s v| ≤
              Ds * M₀ ^ m * E ^ ((m : ℝ) + α) * |u - v| ^ α) := by
  induction n with
  | zero =>
    obtain ⟨_, D₀, _, hD₀, hcomp₀⟩ := comp_gInv_bounds (k := 0) hg₀ le_rfl le_rfl
    refine ⟨1, D₀ * (2 * K_LK), le_rfl, one_le_mul_of_one_le_of_one_le hD₀ (by linarith), ?_⟩
    intro ψ g hψ_cd hg_cd hdg hg_bounds gInv s M₀ E hM₀ hE hbψ
    rcases hcomp₀ hψ_cd hg_cd hg_bounds hM₀ hE
      (fun _ _ hm ↦ (Nat.not_lt_zero _ hm).elim) hKLK1 hbψ with ⟨_, hhol_fn⟩
    refine ⟨fun _ hm1 hm0 ↦ (Nat.not_lt_zero _ (hm1.trans hm0)).elim,
      fun hα0 hα1 hhψ m hm u v ↦ ?_⟩
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    have hs_eq : ∀ y, s y = 1 + (ψ ∘ gInv) y := fun y ↦ hdg (gInv y)
    simp only [iteratedDeriv_zero, hs_eq, add_sub_add_left_eq_sub]
    simpa [two_mul, mul_assoc] using
      hhol_fn hα0 hα1 hKLK1 (fun _ hm' ↦ (Nat.not_lt_zero _ hm').elim) hhψ 0 le_rfl u v
  | succ k ih =>
    rcases ih with ⟨Ck, Dk, hCk, hDk, hih⟩
    obtain ⟨C_comp, D_comp, _, _, hcomp⟩ := comp_gInv_bounds (k := k + 1) hg₀ hCk hDk
    refine ⟨max Ck (C_comp * K_LK), max Dk (D_comp * (2 * K_LK)),
      le_max_of_le_left hCk, le_max_of_le_left hDk, ?_⟩
    intro ψ g hψ_cd hg_cd hdg hg_bounds gInv s M₀ E hM₀ hE hbψ
    rcases hih hψ_cd hg_cd hdg hg_bounds hM₀ hE
      (fun m hm x ↦ hbψ m (hm.trans (Nat.le_succ k)) x) with ⟨hs_pt_k, hs_hol_k_fn⟩
    rcases hcomp hψ_cd hg_cd hg_bounds hM₀ hE
      (fun m hm1 hlt x ↦ hs_pt_k m hm1 (Nat.lt_succ_iff.mp hlt) x)
      hKLK1 hbψ with ⟨hpt_c, hhol_c_fn⟩
    have hs_fun : s = fun y ↦ 1 + (ψ ∘ gInv) y := funext fun y ↦ hdg (gInv y)
    refine ⟨?_, ?_⟩
    · intro m hm1 hm x
      rw [hs_fun, iteratedDeriv_const_add hm1]
      exact (hpt_c m hm x).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))
    · intro α hα0 hα1 hhψ m hm u v
      have hs_hol_k := hs_hol_k_fn hα0 hα1
        (fun m' hm' u' v' ↦ hhψ m' (hm'.trans (Nat.le_succ k)) u' v')
      have hhol_c := hhol_c_fn hα0 hα1 hKLK1
        (fun m' hlt u' v' ↦ hs_hol_k m' (Nat.lt_succ_iff.mp hlt) u' v') hhψ
      rcases eq_or_ne m 0 with rfl | hm0
      · exact (hs_hol_k 0 (Nat.zero_le k) u v).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))
            (Real.rpow_nonneg (abs_nonneg _) α))
      · rw [hs_fun, iteratedDeriv_const_add (Nat.pos_of_ne_zero hm0),
          iteratedDeriv_const_add (Nat.pos_of_ne_zero hm0)]
        have hh1 : D_comp * (K_LK + K_LK) = D_comp * (2 * K_LK) := by ring
        rw [hh1] at hhol_c
        exact (hhol_c m hm u v).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))
            (Real.rpow_nonneg (abs_nonneg _) α))

private lemma deriv_bump_perturbation {β L r z : ℝ} {K : ℝ → ℝ} (hK_cd : ContDiff ℝ ∞ K)
    (hr_pos : 0 < r) (x : ℝ) :
    deriv (fun y ↦ y + L * r ^ (β + 1) * K ((y - z) / r)) x =
      1 + L * r ^ β * deriv K ((x - z) / r) := by
  have haff : HasDerivAt (fun y ↦ (y - z) / r) r⁻¹ x := by
    simpa [div_eq_inv_mul] using ((hasDerivAt_id x).sub_const z).div_const r
  have hK_at : HasDerivAt (fun y ↦ K ((y - z) / r)) (deriv K ((x - z) / r) * r⁻¹) x :=
    ((hK_cd.differentiable (by simp) _).hasDerivAt).comp x haff
  have hg_at : HasDerivAt (fun y ↦ y + L * r ^ (β + 1) * K ((y - z) / r))
      (1 + L * r ^ (β + 1) * (deriv K ((x - z) / r) * r⁻¹)) x :=
    (hasDerivAt_id x).add (hK_at.const_mul (L * r ^ (β + 1)))
  rw [hg_at.deriv]
  have hrβ : r ^ (β + 1) * r⁻¹ = r ^ β := by
    rw [Real.rpow_add hr_pos, Real.rpow_one, mul_assoc, mul_inv_cancel₀ hr_pos.ne', mul_one]
  linear_combination L * deriv K ((x - z) / r) * hrβ

private lemma iteratedDeriv_scaled_deriv_kernel {β L r z : ℝ} {K : ℝ → ℝ}
    (hK_cd : ContDiff ℝ ∞ K) (hr_pos : 0 < r) (m : ℕ) (x : ℝ) :
    iteratedDeriv m (fun y ↦ L * r ^ β * deriv K ((y - z) / r)) x =
      L * r ^ (β - (m : ℝ)) * iteratedDeriv (m + 1) K ((x - z) / r) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, funext ih]
    have haff : HasDerivAt (fun y ↦ (y - z) / r) r⁻¹ x := by
      simpa [div_eq_inv_mul] using ((hasDerivAt_id x).sub_const z).div_const r
    have hdK : HasDerivAt (fun y ↦ iteratedDeriv (m + 1) K ((y - z) / r))
        (iteratedDeriv (m + 2) K ((x - z) / r) * r⁻¹) x := by
      have hd := ((hK_cd.differentiable_iteratedDeriv (m + 1)
        (by exact_mod_cast WithTop.coe_lt_top (m + 1)) _).hasDerivAt).comp x haff
      rwa [← iteratedDeriv_succ] at hd
    rw [(hdK.const_mul (L * r ^ (β - (m : ℝ)))).deriv]
    have hr_pow : r ^ (β - (m : ℝ)) * r⁻¹ = r ^ (β - ((m + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hr_pos]; congr 1; push_cast; ring
    calc L * r ^ (β - (m : ℝ)) * (iteratedDeriv (m + 2) K ((x - z) / r) * r⁻¹)
        = L * (r ^ (β - (m : ℝ)) * r⁻¹) * iteratedDeriv (m + 2) K ((x - z) / r) := by ring
      _ = L * r ^ (β - ((m + 1 : ℕ) : ℝ)) * iteratedDeriv (m + 2) K ((x - z) / r) := by
          rw [hr_pow]

private lemma strictFloorNat_add_one {β : ℝ} (hβ_pos : 0 < β) :
    strictFloorNat (β + 1) = strictFloorNat β + 1 := by
  rw [strictFloorNat_def, strictFloorNat_def, strictFloor_def,
    strictFloor_def, Int.ceil_add_one]
  have hge : (1 : ℤ) ≤ ⌈β⌉ := Int.one_le_ceil_iff.mpr hβ_pos
  omega

/-- **Lemma C.2**: exact smoothness and remainder bound for
`s(x) = g'(g⁻¹(x))` where `g(x) = x + L * r^(β + 1) * K((x - z) / r)`, with constant `C > 0`
depending only on `g₀, r₀, ℓ, Ckern` (and holding uniformly for all `L > 0` and `LK > 0`). -/
theorem chain_remainder_mem_holderClassScalar {β g₀ r₀ Ckern : ℝ}
    (hβ : 1 ≤ β) (hg₀ : 1 ≤ g₀) (_ : 0 < r₀) (hCkern : 0 ≤ Ckern) :
    let ℓ := strictFloorNat β
    ∃ C > 0, ∀ {K : ℝ → ℝ} {LK : ℝ},
      (∀ x, 0 ≤ K x) →
      ContDiff ℝ ∞ K →
      0 < LK →
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ K (x.ofLp 0)) ∈ holderSeminormClass 1 (β + 1) LK →
      (∀ k ≤ ℓ + 1, ∀ x, |iteratedDeriv k K x| ≤ Ckern) →
      ∀ (z : ℝ) {L r : ℝ},
        0 < L →
        r ∈ Set.Ioc 0 r₀ →
        let g : ℝ → ℝ := fun x ↦ x + L * r ^ (β + 1) * K ((x - z) / r)
        (∀ x, g₀⁻¹ ≤ deriv g x ∧ deriv g x ≤ g₀) →
        let s : ℝ → ℝ := fun x ↦ deriv g (globalSmoothInv g x)
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ s (x.ofLp 0)) ∈
          holderClassScalar 1 β
            (fun k ↦ if k = 0 then C else C * L * r ^ (β - (k.1 : ℝ)))
            (C * L * LK) := by
  intro ℓ
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hg₀_pos : 0 < g₀ := lt_of_lt_of_le zero_lt_one hg₀
  let M₀_val : ℝ := g₀ + 1
  have hM₀_ge1 : 1 ≤ M₀_val := by linarith
  let K_base : ℝ := 2 * (2 : ℝ) ^ (ℓ + 1) * ((ℓ : ℝ) + 1) ^ ℓ
  let K_LK : ℝ := K_base * M₀_val
  have hKLK1 : 1 ≤ K_LK := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ℓ + 1) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ ((ℓ : ℝ) + 1) ^ ℓ :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) ℓ])
    have h3 : (1 : ℝ) ≤ K_base := by
      dsimp [K_base]; linarith [one_le_mul_of_one_le_of_one_le h1 h2]
    exact one_le_mul_of_one_le_of_one_le h3 hM₀_ge1
  choose Cs_seq Ds_seq hCs_seq1 hDs_seq1 hs_seq using deriv_gInv_bounds hg₀ hKLK1
  have hne_range : (Finset.range (ℓ + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos ℓ)⟩
  let Cs_max : ℝ := (Finset.range (ℓ + 1)).sup' hne_range Cs_seq
  let Ds_all : ℝ := Ds_seq ℓ
  let C_final : ℝ := max g₀ ((Cs_max + Ds_all) * M₀_val ^ (ℓ + 1) * (Ckern + 1))
  refine ⟨C_final, lt_of_lt_of_le hg₀_pos (le_max_left _ _), ?_⟩
  intro K LK _ hK_cd hLK hK_semi hK_deriv z L r hL hr g hg_bounds s
  have hr_pos : 0 < r := hr.1
  have hg_cd : ContDiff ℝ ∞ g :=
    contDiff_id.add (contDiff_const.mul
      (hK_cd.comp ((contDiff_id.sub contDiff_const).div_const r)))
  have hgInv_cd : ContDiff ℝ ∞ (globalSmoothInv g) :=
    contDiff_globalSmoothInv hg_cd (inv_pos.mpr hg₀_pos) (fun x ↦ (hg_bounds x).1)
  have hs_cd : ContDiff ℝ ∞ s := (hg_cd.deriv' (n := ∞)).comp hgInv_cd
  let ψ : ℝ → ℝ := fun x ↦ L * r ^ β * deriv K ((x - z) / r)
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    contDiff_const.mul
      ((hK_cd.deriv' (n := ∞)).comp ((contDiff_id.sub contDiff_const).div_const r))
  have hdg : ∀ x, deriv g x = 1 + ψ x := deriv_bump_perturbation hK_cd hr_pos
  have hψ_bound0 : ∀ x, |ψ x| ≤ M₀_val := fun x ↦ by
    have h := hg_bounds x
    have hpx : ψ x = deriv g x - 1 := by linarith [hdg x]
    have hd_pos : 0 < deriv g x := lt_of_lt_of_le (inv_pos.mpr hg₀_pos) h.1
    rw [hpx]
    exact (abs_sub _ _).trans (by rw [abs_of_pos hd_pos, abs_one]; dsimp [M₀_val]; linarith [h.2])
  have hψ_iter : ∀ m x,
      iteratedDeriv m ψ x = L * r ^ (β - (m : ℝ)) * iteratedDeriv (m + 1) K ((x - z) / r) :=
    iteratedDeriv_scaled_deriv_kernel hK_cd hr_pos
  let α : ℝ := β - (ℓ : ℝ)
  have hα0 : 0 < α := sub_strictFloorNat_pos hβ_pos
  have hα1 : α ≤ 1 := sub_strictFloorNat_le_one hβ_pos
  have hM₀_rpow_le : ∀ {e : ℝ}, 0 ≤ e → ∀ m : ℕ, M₀_val ^ (1 - e) ≤ M₀_val * M₀_val ^ m :=
    fun {e} he m ↦ by
      calc M₀_val ^ (1 - e)
          ≤ M₀_val ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM₀_ge1 (by linarith)
        _ = M₀_val * 1 := by rw [Real.rpow_one, mul_one]
        _ ≤ M₀_val * M₀_val ^ m :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hM₀_ge1) (by positivity)
  refine mem_holderClassScalar_oneDim_of_iteratedDeriv hβ_pos (hs_cd.of_le (by simp)) ?_ ?_
  · intro ⟨k, hk_lt⟩ x
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Fin.zero_eta, ↓reduceIte, iteratedDeriv_zero]
      rw [abs_of_pos (lt_of_lt_of_le (inv_pos.mpr hg₀_pos) (hg_bounds (globalSmoothInv g x)).1)]
      exact (hg_bounds (globalSmoothInv g x)).2.trans (le_max_left _ _)
    · have hk_fin : (⟨k, hk_lt⟩ : Fin (ℓ + 1)) ≠ 0 := fun h ↦ hk0 (congrArg Fin.val h)
      simp only [hk_fin, ↓reduceIte]
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hk_le : k ≤ ℓ := Nat.lt_succ_iff.mp hk_lt
      let Mk : ℝ := (Ckern + 1) * L * r ^ (β - (k : ℝ))
      have hMk_pos : 0 < Mk := mul_pos (mul_pos (by positivity) hL) (Real.rpow_pos_of_pos hr_pos _)
      let Ek : ℝ := Mk ^ (1 / (k : ℝ))
      have hEk_pos : 0 < Ek := Real.rpow_pos_of_pos hMk_pos _
      have hk_pos_r : 0 < (k : ℝ) := by exact_mod_cast hk1
      have hψ_lip_km1 : ∀ u v, |iteratedDeriv (k - 1) ψ u - iteratedDeriv (k - 1) ψ v| ≤
          Mk * |u - v| ^ (1 : ℝ) := fun u v ↦ by
        rw [Real.rpow_one]
        have hψ_cdk : ContDiff ℝ k ψ := hψ_cd.of_le (by simp)
        have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le (C := Mk)
          (fun w _ ↦ (hψ_cdk.differentiable_iteratedDeriv (k - 1)
            (by exact_mod_cast Nat.sub_lt hk1 zero_lt_one)) w)
          (fun w _ ↦ by
            rw [← norm_deriv_eq_norm_fderiv, ← iteratedDeriv_succ, Nat.sub_add_cancel hk1,
              Real.norm_eq_abs, hψ_iter k w, abs_mul,
              abs_of_pos (mul_pos hL (Real.rpow_pos_of_pos hr_pos _))]
            have hKd := hK_deriv (k + 1) (Nat.succ_le_succ hk_le) ((w - z) / r)
            have hle1 : |iteratedDeriv (k + 1) K ((w - z) / r)| ≤ Ckern + 1 := by linarith
            exact (mul_le_mul_of_nonneg_left hle1 (by positivity)).trans_eq (by dsimp [Mk]; ring))
          (Set.mem_univ v) (Set.mem_univ u)
        simpa [Real.norm_eq_abs] using hmvt
      have hkm1_add : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
        rw [Nat.cast_sub hk1, Nat.cast_one, sub_add_cancel]
      have hEk_pow_k : Ek ^ k = Mk := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hMk_pos.le, one_div_mul_cancel hk_pos_r.ne',
          Real.rpow_one]
      have hbψ_k : ∀ m ≤ k, ∀ w, |iteratedDeriv m ψ w| ≤ K_LK * M₀_val ^ m * Ek ^ m := by
        intro m hm w
        rcases eq_or_lt_of_le hm with rfl | hlt_m
        · rw [hψ_iter m w, abs_mul, abs_of_pos (mul_pos hL (Real.rpow_pos_of_pos hr_pos _)),
            hEk_pow_k]
          have hKd := hK_deriv (m + 1) (Nat.succ_le_succ hk_le) ((w - z) / r)
          have h1 : 1 ≤ K_LK * M₀_val ^ m :=
            one_le_mul_of_one_le_of_one_le hKLK1 (one_le_pow₀ hM₀_ge1)
          have hle1 : L * r ^ (β - (m : ℝ)) * |iteratedDeriv (m + 1) K ((w - z) / r)| ≤ Mk :=
            (mul_le_mul_of_nonneg_left (by linarith : _ ≤ Ckern + 1)
              (by positivity)).trans_eq (by dsimp [Mk]; ring)
          exact hle1.trans (by simpa using mul_le_mul_of_nonneg_right h1 hMk_pos.le)
        · have hm_km1 : m ≤ k - 1 := Nat.le_sub_one_of_lt hlt_m
          have hpt := abs_iteratedDeriv_le_of_holder_top zero_lt_one le_rfl
            (by positivity) hMk_pos hψ_cd hψ_bound0 hψ_lip_km1 m hm_km1 w
          rw [hkm1_add] at hpt
          have hK_le : (2 : ℝ) ^ (k - 1 + 1) * (k : ℝ) ^ (k - 1) ≤ K_base := by
            rw [Nat.sub_add_cancel hk1]
            have p1 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (ℓ + 1) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have p2 : (k : ℝ) ^ (k - 1) ≤ ((ℓ : ℝ) + 1) ^ ℓ :=
              (pow_le_pow_left₀ (Nat.cast_nonneg k)
                (by exact_mod_cast Nat.le_succ_of_le hk_le) _).trans
                (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) ℓ]) (by omega))
            have p3 := mul_le_mul p1 p2 (by positivity) (by positivity)
            dsimp [K_base]
            linarith [show 0 ≤ (2 : ℝ) ^ (ℓ + 1) * ((ℓ : ℝ) + 1) ^ ℓ by positivity]
          have hEk_eq : Mk ^ ((m : ℝ) / (k : ℝ)) = Ek ^ m := by
            rw [← Real.rpow_natCast Ek, ← Real.rpow_mul hMk_pos.le, one_div_mul_eq_div]
          rw [hEk_eq] at hpt
          exact (hpt.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul hK_le (hM₀_rpow_le (div_nonneg (Nat.cast_nonneg m) hk_pos_r.le) m)
              (by positivity) (by positivity)) (by positivity))).trans_eq
            (by dsimp [K_LK]; ring)
      have hs_k := (hs_seq k hψ_cd hg_cd hdg hg_bounds hM₀_ge1 hEk_pos hbψ_k).1 k hk1 le_rfl x
      rw [hEk_pow_k] at hs_k
      have hCs_le : Cs_seq k ≤ Cs_max := Finset.le_sup' Cs_seq (Finset.mem_range.mpr hk_lt)
      have hCs_nn : 0 ≤ Cs_max :=
        (zero_le_one.trans (hCs_seq1 0)).trans
          (Finset.le_sup' Cs_seq (Finset.mem_range.mpr (Nat.succ_pos ℓ)))
      have hDs_nn : 0 ≤ Ds_all := by linarith [hDs_seq1 ℓ]
      have hM₀_pow_le : M₀_val ^ k ≤ M₀_val ^ (ℓ + 1) :=
        pow_le_pow_right₀ hM₀_ge1 (Nat.le_succ_of_le hk_le)
      have hcoef : Cs_seq k * M₀_val ^ k * (Ckern + 1) ≤ C_final := by
        have h1 : Cs_seq k * M₀_val ^ k ≤ (Cs_max + Ds_all) * M₀_val ^ (ℓ + 1) :=
          mul_le_mul (by linarith) hM₀_pow_le (by positivity) (by linarith)
        exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_max_right _ _)
      have hs_k' : |iteratedDeriv k s x| ≤
          (Cs_seq k * M₀_val ^ k * (Ckern + 1)) * (L * r ^ (β - (k : ℝ))) :=
        hs_k.trans_eq (by dsimp [Mk]; ring)
      exact (hs_k'.trans (mul_le_mul_of_nonneg_right hcoef
        (mul_nonneg hL.le (Real.rpow_nonneg hr_pos.le _)))).trans_eq (by ring)
  · intro u v
    have hψ_holder_top : ∀ u' v' : ℝ,
        |iteratedDeriv ℓ ψ u' - iteratedDeriv ℓ ψ v'| ≤ (L * LK) * |u' - v'| ^ α := fun u' v' ↦ by
      rw [hψ_iter ℓ u', hψ_iter ℓ v', ← mul_sub, abs_mul,
        abs_of_pos (mul_pos hL (Real.rpow_pos_of_pos hr_pos _))]
      have hK_hol := abs_iteratedDeriv_sub_le_of_mem_holderSeminormClass_oneDim
        (by positivity : 0 < β + 1) (hK_cd.of_le (by simp)) hK_semi ((u' - z) / r) ((v' - z) / r)
      have hfl : strictFloorNat (β + 1) = ℓ + 1 := strictFloorNat_add_one hβ_pos
      rw [hfl] at hK_hol
      have hexp_eq : β + 1 - ((ℓ + 1 : ℕ) : ℝ) = α := by push_cast; dsimp [α]; ring
      rw [hexp_eq, show (u' - z) / r - (v' - z) / r = (u' - v') / r by ring,
        abs_div, abs_of_pos hr_pos, Real.div_rpow (abs_nonneg _) hr_pos.le] at hK_hol
      have hrα : r ^ α ≠ 0 := (Real.rpow_pos_of_pos hr_pos α).ne'
      exact (mul_le_mul_of_nonneg_left hK_hol (by positivity)).trans_eq
        (by dsimp [α]; field_simp [hrα])
    let Mβ : ℝ := L * LK
    have hMβ_pos : 0 < Mβ := mul_pos hL hLK
    have hden_eq : (ℓ : ℝ) + α = β := by dsimp [α]; ring
    let Eβ : ℝ := Mβ ^ (1 / β)
    have hEβ_pos : 0 < Eβ := Real.rpow_pos_of_pos hMβ_pos _
    have hbψ_ℓ : ∀ m ≤ ℓ, ∀ w, |iteratedDeriv m ψ w| ≤ K_LK * M₀_val ^ m * Eβ ^ m := by
      intro m hm w
      have hpt := abs_iteratedDeriv_le_of_holder_top hα0 hα1
        (by positivity) hMβ_pos hψ_cd hψ_bound0 hψ_holder_top m hm w
      rw [hden_eq, show Mβ ^ ((m : ℝ) / β) = Eβ ^ m by
        rw [← Real.rpow_natCast Eβ, ← Real.rpow_mul hMβ_pos.le, one_div_mul_eq_div]] at hpt
      have hK_le : (2 : ℝ) ^ (ℓ + 1) * ((ℓ : ℝ) + 1) ^ ℓ ≤ K_base := by
        dsimp [K_base]; linarith [show 0 ≤ (2 : ℝ) ^ (ℓ + 1) * ((ℓ : ℝ) + 1) ^ ℓ by positivity]
      exact (hpt.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul hK_le (hM₀_rpow_le (div_nonneg (Nat.cast_nonneg m) hβ_pos.le) m)
          (by positivity) (by positivity)) (by positivity))).trans_eq (by dsimp [K_LK]; ring)
    have hhψ_ℓ : ∀ m ≤ ℓ, ∀ u' v', |iteratedDeriv m ψ u' - iteratedDeriv m ψ v'| ≤
        K_LK * M₀_val ^ m * Eβ ^ ((m : ℝ) + α) * |u' - v'| ^ α := by
      intro m hm u' v'
      have hhol := abs_iteratedDeriv_sub_le_of_holder_top hα0 hα1
        (by positivity) hMβ_pos hψ_cd hψ_bound0 hψ_holder_top m hm u' v'
      rw [hden_eq, show Mβ ^ (((m : ℝ) + α) / β) = Eβ ^ ((m : ℝ) + α) by
        rw [← Real.rpow_mul hMβ_pos.le, one_div_mul_eq_div]] at hhol
      exact (hhol.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (hM₀_rpow_le (div_nonneg (by positivity) hβ_pos.le) m) (by positivity))
          (by positivity)) (Real.rpow_nonneg (abs_nonneg _) α))).trans_eq (by dsimp [K_LK]; ring)
    have hs_hol := (hs_seq ℓ hψ_cd hg_cd hdg hg_bounds hM₀_ge1 hEβ_pos hbψ_ℓ).2
      hα0 hα1 hhψ_ℓ ℓ le_rfl u v
    have hEβ_top : Eβ ^ ((ℓ : ℝ) + α) = L * LK := by
      rw [hden_eq, ← Real.rpow_mul hMβ_pos.le, one_div_mul_cancel hβ_pos.ne', Real.rpow_one]
    rw [hEβ_top] at hs_hol
    have hCs_nn : 0 ≤ Cs_max :=
      (zero_le_one.trans (hCs_seq1 0)).trans
        (Finset.le_sup' Cs_seq (Finset.mem_range.mpr (Nat.succ_pos ℓ)))
    have hcoef : Ds_all * M₀_val ^ ℓ ≤ C_final := by
      have hDs_ge1 : 1 ≤ Ds_all := hDs_seq1 ℓ
      have h1 : Ds_all * M₀_val ^ ℓ ≤ (Cs_max + Ds_all) * M₀_val ^ (ℓ + 1) :=
        mul_le_mul (by linarith) (pow_le_pow_right₀ hM₀_ge1 (Nat.le_succ ℓ))
          (by positivity) (by linarith)
      have h2 : (Cs_max + Ds_all) * M₀_val ^ (ℓ + 1) ≤
          (Cs_max + Ds_all) * M₀_val ^ (ℓ + 1) * (Ckern + 1) := by
        simpa using mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ Ckern + 1)
          (mul_nonneg (by linarith) (by positivity))
      exact (h1.trans h2).trans (le_max_right _ _)
    exact ((hs_hol.trans_eq (by dsimp [Ds_all]; ring)).trans
      (mul_le_mul_of_nonneg_right hcoef
        (mul_nonneg hMβ_pos.le (Real.rpow_nonneg (abs_nonneg _) α)))).trans_eq (by dsimp [α]; ring)


end

end Papers.arxiv_2407_14993

end
