module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Ene, Ta Duy Nguyen, Adrian Vladu,
   "Improved $\ell_{p}$ Regression via Iteratively Reweighted Least Squares", arXiv:2510.01729
   (v1), https://arxiv.org/abs/2510.01729. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01729.HighPrecisionCore

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# High-Precision $\ell_p$ IRLS Algorithm: Invariant, Convergence, and Witness

This module builds on `Papers.arxiv_2510_01729.HighPrecisionCore` to establish the full
potential-gap invariant (Lemma E.2), the `n = 1` exactness lemma, the
$\log(1/\varepsilon)$ convergence guarantee of Algorithm 3 (Theorem 1.2), and a
concrete `Fin 3` witness for Ene–Nguyen–Vladu (`arXiv:2510.01729v1`).

## Main declarations

- **Full invariant**: `high_prec_invariant`.
- **Main theorem and special cases**: `highPrec_n_one_optimal`, `thm_high_precision`,
  `thm_high_precision_of_two_le`.
- **Non-vacuity witness**: `highPrec_fin3_witness`.

## Source correspondence

- `omitted-proofs.tex:429-438, 738-807` (Lemma E.2):
  `high_prec_invariant`.
- `intro.tex:148-158`, `omitted-proofs.tex:442-457` (Theorem 1.2):
  `thm_high_precision`, `thm_high_precision_of_two_le`.
- Note on `omitted-proofs.tex:444`: omits the factor `16p` on the right-hand side before
  concluding `‖x^{(t)}‖_p^p ≤ (1 + ε) ‖x*‖_p^p`; the invariant `‖x‖_p^p - OPT^p ≤ 16 p M` and
  stopping condition `M < ε / (16 p (1 + ε)) * ‖x‖_p^p` yield `(1 + ε) OPT^p` cleanly.
-/

public section

namespace Papers.arxiv_2510_01729

open Finset Real
open scoped BigOperators Matrix

/-! ### 1. Inductive Potential-Gap Invariant (`lem:high-prec-invariant`) -/

section Invariant

variable {d n : ℕ}

/-- Inductive potential-gap invariant for `highPrecStep` (Lemma E.2,
`omitted-proofs.tex:429-438, 738-807`): whenever `A *ᵥ x = b`, `0 < M`, `‖x‖_p^p - OPT^p ≤ 16 p M`,
and `0 < schurAugmentedDenom A (highPrecGrad p x) (fun _ ↦ 1)`, `(x', M') = highPrecStep A p x M`
satisfies `A *ᵥ x' = b`, `0 < M'`, `‖x'‖_p^p - OPT^p ≤ 16 p M'`, and either `M' = M / 2` with
`x' = x` (Case 1) or `M' = M` with `M / (2^9 * κ) ≤ ‖x‖_p^p - OPT^p` and contraction by
`(1 - 1 / (2^13 * p * κ))` (Case 2). -/
theorem high_prec_invariant {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {p M : ℝ} (hp : 2 ≤ p) (hM : 0 < M) {x : Fin n → ℝ} (hx : A *ᵥ x = b)
    (hinv : lpNormVec p x ^ p - lpMinVal A b p ^ p ≤ 16 * p * M)
    (hden : 0 < Matrix.schurAugmentedDenom A (highPrecGrad p x) (fun _ ↦ 1)) :
    let next := highPrecStep A p x M
    let κ := highPrecKappa n p
    A *ᵥ next.1 = b ∧ 0 < next.2 ∧
      lpNormVec p next.1 ^ p - lpMinVal A b p ^ p ≤ 16 * p * next.2 ∧
      ((next.1 = x ∧ next.2 = M / 2) ∨
        (next.2 = M ∧ M / (2 ^ 9 * κ) ≤ lpNormVec p x ^ p - lpMinVal A b p ^ p ∧
          lpNormVec p next.1 ^ p - lpMinVal A b p ^ p ≤
            (1 - 1 / (2 ^ 13 * p * κ)) * (lpNormVec p x ^ p - lpMinVal A b p ^ p))) := by
  intro next κ
  have hp0 : 0 < p := by linarith
  have hp_half : 1 ≤ p / 2 := by linarith
  have hn : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    subst hn_eq
    have hz : Matrix.schurAugmentedDenom A (highPrecGrad p x) (fun _ ↦ 1) = 0 := by
      simp [Matrix.schurAugmentedDenom_def]
    linarith
  let g := highPrecGrad p x
  let R := highPrecWeights p x
  let A_aug := highPrecAugMatrix A g
  let b_aug := highPrecAugRhs d M
  let θ := highPrecTheta p M R
  let M_sub := highPrecResTarget n p M
  have hθ_nn : ∀ i, 0 ≤ θ i := highPrecTheta_nonneg hM.le (highPrecWeights_nonneg p x)
  have hM_sub : 0 < M_sub := highPrecResTarget_pos n hp hM
  have hb_aug : ∃ Δ : Fin n → ℝ, A_aug *ᵥ Δ = b_aug :=
    (exists_mulVec_highPrecAugMatrix_iff A g hM.ne').mpr hden
  have hguar :=
    (residual_solver_guarantee hn (A := A_aug) (b := b_aug) hp_half hθ_nn hM_sub hb_aug).2.2
  have hκ1 : 1 ≤ κ := one_le_highPrecKappa n hp
  have hκ0 : 0 < κ := by linarith
  have hb : ∃ v : Fin n → ℝ, A *ᵥ v = b := ⟨x, hx⟩
  have case1_of_reg : 2 * M ^ (2 / p) ≤ regLpMinVal A_aug b_aug (p / 2) θ →
      A *ᵥ x = b ∧ 0 < M / 2 ∧ lpNormVec p x ^ p - lpMinVal A b p ^ p ≤ 16 * p * (M / 2) ∧
        ((x = x ∧ M / 2 = M / 2) ∨
          (M / 2 = M ∧ M / (2 ^ 9 * κ) ≤ lpNormVec p x ^ p - lpMinVal A b p ^ p ∧
            lpNormVec p x ^ p - lpMinVal A b p ^ p ≤
              (1 - 1 / (2 ^ 13 * p * κ)) * (lpNormVec p x ^ p - lpMinVal A b p ^ p))) := fun hreg ↦
    ⟨hx, by linarith, (highPrec_case1_bound hp hM hx hb hreg).2, Or.inl ⟨rfl, rfl⟩⟩
  have hnext_eq : next = match runResidualSolver A_aug b_aug (p / 2) θ M_sub
      (residualMaxSteps n (p / 2)) with
      | .primal ΔSub =>
        if R ⬝ᵥ vecSq ΔSub < 2 * M then (x - (1 / (64 * p * κ)) • ΔSub, M) else (x, M / 2)
      | .dual _ => (x, M / 2)
      | .incomplete => (x, M / 2) := by
    dsimp only [next]; rw [highPrecStep_def]; simp only [hden.ne', ↓reduceIte]; rfl
  rw [hnext_eq]
  cases hres : runResidualSolver A_aug b_aug (p / 2) θ M_sub (residualMaxSteps n (p / 2)) with
  | incomplete =>
    rw [hres] at hguar
    exact False.elim hguar
  | dual rOut =>
    rw [hres] at hguar
    have hreg : 2 * M ^ (2 / p) ≤ regLpMinVal A_aug b_aug (p / 2) θ := by
      have hMsub_sq : M_sub ^ 2 / (2 * κ) = 2 * M ^ (2 / p) := by
        dsimp [M_sub]
        rw [highPrecResTarget_def, show highPrecKappa n p = κ from rfl, mul_pow, mul_pow,
          Real.sq_sqrt hκ0.le,
          show (M ^ (1 / p)) ^ 2 = (M ^ (1 / p)) ^ (2 : ℝ) from (Real.rpow_two _).symm,
          ← Real.rpow_mul hM.le, show (1 / p) * 2 = 2 / p by ring]
        field_simp [hκ0.ne']
      rw [← hMsub_sq]
      simpa only [← highPrecKappa_def n p] using hguar.2.2.2
    exact case1_of_reg hreg
  | primal ΔSub =>
    rw [hres] at hguar
    obtain ⟨hΔ_feas, hΔ_norm, hΔ_l2⟩ := hguar
    dsimp only
    by_cases hquad : R ⬝ᵥ vecSq ΔSub < 2 * M
    · rw [ite_eq_left hquad]
      have hnorm_p : lpNormVec p ΔSub ≤ 2 * M_sub := by
        simpa only [show 2 * (p / 2) = p by ring] using hΔ_norm
      obtain ⟨hx', _, hgap_lb, hcontract⟩ :=
        highPrec_case2_bound hp hM hx hinv hΔ_feas hnorm_p hquad
      have hgap_nn := lpNormVec_pow_sub_lpMinVal_nonneg hp0 hx
      have hrate_le : 1 - 1 / (2 ^ 13 * p * κ) ≤ 1 := sub_le_self _ (by positivity)
      have hinv' : lpNormVec p (x - (1 / (64 * p * κ)) • ΔSub) ^ p - lpMinVal A b p ^ p ≤
          16 * p * M :=
        hcontract.trans ((mul_le_of_le_one_left hgap_nn hrate_le).trans hinv)
      exact ⟨hx', hM, hinv', Or.inr ⟨rfl, hgap_lb, hcontract⟩⟩
    · rw [ite_eq_right hquad]
      have hge : 2 * M ≤ R ⬝ᵥ vecSq ΔSub := le_of_not_gt hquad
      have hreg : 2 * M ^ (2 / p) ≤ regLpMinVal A_aug b_aug (p / 2) θ := by
        have hθ_eq : θ ⬝ᵥ vecSq ΔSub = M ^ ((2 - p) / p) * (R ⬝ᵥ vecSq ΔSub) := by
          simp only [θ, dotProduct, highPrecTheta_apply, Finset.mul_sum, mul_assoc]
        have hmul : 2 * M ^ (2 / p) ≤ θ ⬝ᵥ vecSq ΔSub := by
          rw [hθ_eq]
          have h1 := mul_le_mul_of_nonneg_left hge (Real.rpow_nonneg hM.le ((2 - p) / p))
          have hident : M ^ ((2 - p) / p) * (2 * M) = 2 * M ^ (2 / p) := by
            calc M ^ ((2 - p) / p) * (2 * M)
                = 2 * (M ^ ((2 - p) / p) * M ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
              _ = 2 * M ^ ((2 - p) / p + 1) := by rw [← Real.rpow_add hM]
              _ = 2 * M ^ (2 / p) := by congr 2; field_simp [hp0.ne']; ring
          exact hident ▸ h1
        exact hmul.trans hΔ_l2
      exact case1_of_reg hreg

end Invariant

/-! ### 2. Main Convergence Theorem (`thm:high-precision`) and `Fin 3` Witness -/

section MainTheoremAndWitness

variable {d n : ℕ}

/-- When `n = 1`, `initL2Sol A b` already achieves `lpNormVec p (initL2Sol A b) = lpMinVal A b p`
and (for `b ≠ 0`) `Matrix.schurAugmentedDenom A (highPrecGrad p (initL2Sol A b)) (fun _ ↦ 1) = 0`.
-/
theorem highPrec_n_one_optimal {A : Matrix (Fin d) (Fin 1) ℝ} {b : Fin d → ℝ}
    {p : ℝ} (hb : ∃ x : Fin 1 → ℝ, A *ᵥ x = b) :
    lpNormVec p (initL2Sol A b) = lpMinVal A b p ∧
      (b ≠ 0 → Matrix.schurAugmentedDenom A (highPrecGrad p (initL2Sol A b)) (fun _ ↦ 1) = 0) := by
  obtain ⟨hx0_feas, _⟩ := mulVec_initL2Sol hb
  have hker_zero : A ≠ 0 → ∀ Δ : Fin 1 → ℝ, A *ᵥ Δ = 0 → Δ = 0 := by
    intro hA0 Δ hΔ
    have hex : ∃ i : Fin d, A i 0 ≠ 0 := by
      by_contra hnot
      push Not at hnot
      exact hA0 (Matrix.ext fun i j ↦ by fin_cases j; exact hnot i)
    obtain ⟨i₀, hi₀⟩ := hex
    have hi := congrFun hΔ i₀
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.zero_apply] at hi
    ext j; fin_cases j
    exact (mul_eq_zero.mp hi).resolve_left hi₀
  have hmin : lpNormVec p (initL2Sol A b) = lpMinVal A b p := by
    by_cases hA0 : A = 0
    · have ⟨x, hx⟩ := hb
      have hb0 : b = 0 := by rw [← hx, hA0, Matrix.zero_mulVec]
      have hx0_norm : lpNormVec 2 (initL2Sol A b) ≤ lpNormVec 2 0 :=
        (mulVec_initL2Sol hb).2 0 (by rw [hA0, Matrix.zero_mulVec, hb0])
      have hx0_zero : initL2Sol A b = 0 := (lpNormVec_eq_zero_iff 2 _).mp
        (le_antisymm (by simpa using hx0_norm) (lpNormVec_nonneg 2 _))
      rw [hx0_zero, lpNormVec_zero]
      have h0_feas : A *ᵥ (0 : Fin 1 → ℝ) = b := by rw [hA0, Matrix.zero_mulVec, hb0]
      have h0_le : lpMinVal A b p ≤ 0 := by
        simpa only [lpNormVec_zero] using lpMinVal_le p h0_feas
      exact (le_antisymm h0_le (lpMinVal_nonneg A b p)).symm
    · refine le_antisymm ?_ (lpMinVal_le p hx0_feas)
      rw [lpMinVal_def]
      refine le_csInf ⟨_, initL2Sol A b, hx0_feas, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have hdiff : A *ᵥ (y - initL2Sol A b) = 0 := by
        rw [Matrix.mulVec_sub, hy, hx0_feas, sub_self]
      rw [sub_eq_zero.mp (hker_zero hA0 _ hdiff)]
  refine ⟨hmin, fun hb0 ↦ ?_⟩
  have hA0 : A ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := hb
    rw [Matrix.zero_mulVec] at hx
    exact hb0 hx.symm
  rw [Matrix.schurAugmentedDenom_eq_zero_iff (fun _ ↦ zero_lt_one)]
  intro Δ hΔ
  rw [hker_zero hA0 Δ hΔ, dotProduct_zero]

private lemma log_two_ge_two_thirds : (2 / 3 : ℝ) ≤ Real.log 2 := by
  have hb := Real.exp_bound (x := 2 / 3) (by norm_num) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.factorial_succ, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_succ] at hb
  have hle := (abs_le.mp hb).2
  norm_num at hle
  exact (Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith)

private lemma highPrec_stop_guarantee {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {p ε M : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) {x : Fin n → ℝ}
    (hinv : lpNormVec p x ^ p - lpMinVal A b p ^ p ≤ 16 * p * M)
    (hstop : highPrecStop p ε x M) :
    lpNormVec p x ≤ (1 + ε) * lpMinVal A b p := by
  have hp0 : 0 < p := by linarith
  have h1ε : 0 < 1 + ε := by linarith
  rw [highPrecStop_def] at hstop
  have h16p : 16 * p * M < (ε / (1 + ε)) * lpNormVec p x ^ p := by
    have hmul := mul_lt_mul_of_pos_left hstop (by linarith : 0 < 16 * p)
    have hid : 16 * p * (ε / (16 * p * (1 + ε)) * lpNormVec p x ^ p) =
        (ε / (1 + ε)) * lpNormVec p x ^ p := by field_simp [hp0.ne', h1ε.ne']
    exact hmul.trans_eq hid
  have hgap : lpNormVec p x ^ p - lpMinVal A b p ^ p ≤ (ε / (1 + ε)) * lpNormVec p x ^ p :=
    hinv.trans h16p.le
  have hpow_le : lpNormVec p x ^ p ≤ (1 + ε) * lpMinVal A b p ^ p := by
    have h1 : (1 / (1 + ε)) * lpNormVec p x ^ p ≤ lpMinVal A b p ^ p := by
      have hid : lpNormVec p x ^ p - (ε / (1 + ε)) * lpNormVec p x ^ p =
          (1 / (1 + ε)) * lpNormVec p x ^ p := by field_simp [h1ε.ne']; ring
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 h1ε.le
    rwa [← mul_assoc, mul_one_div_cancel h1ε.ne', one_mul] at h2
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (lpNormVec_nonneg p x) _) hpow_le
    (one_div_pos.mpr hp0).le
  rw [← Real.rpow_mul (lpNormVec_nonneg p x), mul_one_div_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow h1ε.le (Real.rpow_nonneg (lpMinVal_nonneg A b p) _),
    ← Real.rpow_mul (lpMinVal_nonneg A b p), mul_one_div_cancel hp0.ne', Real.rpow_one] at hroot
  have hε_rpow : (1 + ε) ^ (1 / p) ≤ 1 + ε :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + ε)
      (div_le_one_of_le₀ (by linarith) hp0.le)).trans_eq (Real.rpow_one _)
  exact hroot.trans (mul_le_mul_of_nonneg_right hε_rpow (lpMinVal_nonneg A b p))

private lemma highPrec_loop_correct {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {p ε M₀ gap₀ : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (hM₀ : 0 < M₀)
    (hOPT : 0 < lpMinVal A b p) {K₁ K₂ : ℕ}
    (hK₁ : M₀ / 2 ^ K₁ < (ε / (16 * p * (1 + ε))) * lpMinVal A b p ^ p)
    (hK₂ : (1 - 1 / (2 ^ 13 * p * highPrecKappa n p)) ^ K₂ * gap₀ <
      (ε / (2 ^ 13 * p * (1 + ε) * highPrecKappa n p)) * lpMinVal A b p ^ p) :
    ∀ fuel : ℕ, ∀ x : Fin n → ℝ, ∀ M : ℝ, ∀ sub0 k₁ k₂ : ℕ,
      k₁ ≤ K₁ → k₂ ≤ K₂ → (K₁ - k₁) + (K₂ - k₂) < fuel →
      A *ᵥ x = b → M = M₀ / 2 ^ k₁ →
      lpNormVec p x ^ p - lpMinVal A b p ^ p ≤
        (1 - 1 / (2 ^ 13 * p * highPrecKappa n p)) ^ k₂ * gap₀ →
      lpNormVec p x ^ p - lpMinVal A b p ^ p ≤ 16 * p * M →
      let res := highPrecLoop A p ε fuel x M sub0
      A *ᵥ res.1 = b ∧ lpNormVec p res.1 ≤ (1 + ε) * lpMinVal A b p ∧
        res.2.2 ≤ sub0 + (K₁ - k₁) + (K₂ - k₂) := by
  have hp0 : 0 < p := by linarith
  have hκ1 : 1 ≤ highPrecKappa n p := one_le_highPrecKappa n hp
  have hκ0 : 0 < highPrecKappa n p := by linarith
  have hOPTp : 0 < lpMinVal A b p ^ p := Real.rpow_pos_of_pos hOPT _
  have h1ε : 0 < 1 + ε := by linarith
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ hlt; omega
  | succ m ih =>
    intro x M sub0 k₁ k₂ hk₁ hk₂ hlt hx hM_eq hgap_le hinv
    rw [highPrecLoop_succ]
    by_cases hstop : highPrecStop p ε x M
    · rw [ite_eq_left hstop]; dsimp only
      exact ⟨hx, highPrec_stop_guarantee hp hε hinv hstop, by omega⟩
    · rw [ite_eq_right hstop]
      by_cases hden : Matrix.schurAugmentedDenom A (highPrecGrad p x) (fun _ ↦ 1) = 0
      · rw [ite_eq_left hden]; dsimp only
        have heq := lpNormVec_eq_lpMinVal_of_schur_zero hp hx hden
        exact ⟨hx, by rw [heq]; exact le_mul_of_one_le_left hOPT.le (by linarith), by omega⟩
      · rw [ite_eq_right hden]
        have hden_pos : 0 < Matrix.schurAugmentedDenom A (highPrecGrad p x) (fun _ ↦ 1) :=
          lt_of_le_of_ne (Matrix.schurAugmentedDenom_nonneg (fun _ ↦ zero_lt_one)) (Ne.symm hden)
        have hM_pos : 0 < M := hM_eq ▸ div_pos hM₀ (pow_pos (by norm_num) k₁)
        obtain ⟨hx', hM', hinv', hcases⟩ := high_prec_invariant hp hM_pos hx hinv hden_pos
        rcases hcases with ⟨hx_eq, hM_half⟩ | ⟨hM_stay, hgap_lb, hcontract⟩
        · have hk₁_lt : k₁ < K₁ := by
            refine lt_of_le_of_ne hk₁ ?_
            rintro rfl
            have hM_lt : M < (ε / (16 * p * (1 + ε))) * lpMinVal A b p ^ p := hM_eq ▸ hK₁
            have hopt_le : lpMinVal A b p ^ p ≤ lpNormVec p x ^ p :=
              Real.rpow_le_rpow hOPT.le (lpMinVal_le p hx) hp0.le
            have hmul := mul_le_mul_of_nonneg_left hopt_le
              (by positivity : 0 ≤ ε / (16 * p * (1 + ε)))
            exact hstop ((highPrecStop_def _ _ _ _).mpr (lt_of_lt_of_le hM_lt hmul))
          have hM_next : (highPrecStep A p x M).2 = M₀ / 2 ^ (k₁ + 1) := by
            rw [hM_half, hM_eq, pow_succ]; ring
          have hgap_next : lpNormVec p (highPrecStep A p x M).1 ^ p - lpMinVal A b p ^ p ≤
              (1 - 1 / (2 ^ 13 * p * highPrecKappa n p)) ^ k₂ * gap₀ := by
            simpa only [hx_eq] using hgap_le
          have hrec := ih (highPrecStep A p x M).1 (highPrecStep A p x M).2 (sub0 + 1) (k₁ + 1) k₂
            hk₁_lt hk₂ (by omega) hx' hM_next hgap_next hinv'
          exact ⟨hrec.1, hrec.2.1, by dsimp only; omega⟩
        · have hk₂_lt : k₂ < K₂ := by
            refine lt_of_le_of_ne hk₂ ?_
            rintro rfl
            rw [highPrecStop_def, not_lt] at hstop
            have hopt_le : lpMinVal A b p ^ p ≤ lpNormVec p x ^ p :=
              Real.rpow_le_rpow hOPT.le (lpMinVal_le p hx) hp0.le
            have hM_ge : (ε / (16 * p * (1 + ε))) * lpMinVal A b p ^ p ≤ M :=
              (mul_le_mul_of_nonneg_left hopt_le
                (by positivity : 0 ≤ ε / (16 * p * (1 + ε)))).trans hstop
            have hdiv_ge : (ε / (2 ^ 13 * p * (1 + ε) * highPrecKappa n p)) * lpMinVal A b p ^ p ≤
                M / (2 ^ 9 * highPrecKappa n p) := by
              have h1 := div_le_div_of_nonneg_right hM_ge
                (by positivity : 0 ≤ 2 ^ 9 * highPrecKappa n p)
              have hid : (ε / (16 * p * (1 + ε))) * lpMinVal A b p ^ p /
                  (2 ^ 9 * highPrecKappa n p) =
                  (ε / (2 ^ 13 * p * (1 + ε) * highPrecKappa n p)) * lpMinVal A b p ^ p := by
                field_simp [hp0.ne', h1ε.ne', hκ0.ne']; ring
              rw [← hid]; exact h1
            linarith
          have hM_next : (highPrecStep A p x M).2 = M₀ / 2 ^ k₁ := hM_stay.trans hM_eq
          have hrate_nn : 0 ≤ 1 - 1 / (2 ^ 13 * p * highPrecKappa n p) :=
            sub_nonneg.mpr (div_le_one_of_le₀ (by nlinarith) (by positivity))
          have hgap_next : lpNormVec p (highPrecStep A p x M).1 ^ p - lpMinVal A b p ^ p ≤
              (1 - 1 / (2 ^ 13 * p * highPrecKappa n p)) ^ (k₂ + 1) * gap₀ := by
            calc lpNormVec p (highPrecStep A p x M).1 ^ p - lpMinVal A b p ^ p
                ≤ (1 - 1 / (2 ^ 13 * p * highPrecKappa n p)) *
                    (lpNormVec p x ^ p - lpMinVal A b p ^ p) := hcontract
              _ ≤ (1 - 1 / (2 ^ 13 * p * highPrecKappa n p)) *
                    ((1 - 1 / (2 ^ 13 * p * highPrecKappa n p)) ^ k₂ * gap₀) :=
                  mul_le_mul_of_nonneg_left hgap_le hrate_nn
              _ = (1 - 1 / (2 ^ 13 * p * highPrecKappa n p)) ^ (k₂ + 1) * gap₀ := by ring
          have hrec := ih (highPrecStep A p x M).1 (highPrecStep A p x M).2 (sub0 + 1) k₁ (k₂ + 1)
            hk₁ hk₂_lt (by omega) hx' hM_next hgap_next hinv'
          exact ⟨hrec.1, hrec.2.1, by dsimp only; omega⟩

private lemma highPrec_k1_bound {p L_n L_r R₁ : ℝ} (hp : 2 ≤ p)
    (hlog2_pos : 0 < Real.log 2) (hL_n_ge : 2 / 3 ≤ L_n) (hL_n_le : L_n ≤ L_r)
    (hlog2_le : Real.log 2 ≤ L_r) (hR₁_ge : 1 ≤ R₁)
    (hlog_R₁ : Real.log R₁ ≤ Real.log 2 + L_r + (p / 2) * L_n) :
    ((Nat.floor (Real.log R₁ / Real.log 2) + 1 : ℕ) : ℝ) ≤
      3 * p ^ 2 * L_n * L_r + 1 := by
  have hp0 : 0 < p := by linarith only [hp]
  have hL_r_nn : 0 ≤ L_r := by linarith only [hL_n_ge, hL_n_le]
  have hLn_mul : (p / 2) * L_n ≤ (p / 2) * L_r := mul_le_mul_of_nonneg_left hL_n_le (by positivity)
  have h2Lr : 2 * L_r ≤ p * L_r := mul_le_mul_of_nonneg_right hp hL_r_nn
  have hpLr_nn : 0 ≤ p * L_r := mul_nonneg hp0.le hL_r_nn
  have hlog_ub : Real.log R₁ ≤ 2 * p * L_r := by
    linarith only [hlog_R₁, hlog2_le, hLn_mul, h2Lr, hpLr_nn]
  have h3_log2 : 2 * p * L_r ≤ 3 * p * L_r * Real.log 2 := by
    have hmul := mul_le_mul_of_nonneg_left log_two_ge_two_thirds hpLr_nn
    linarith only [hmul]
  have hdiv_le : Real.log R₁ / Real.log 2 ≤ 3 * p * L_r :=
    (div_le_iff₀ hlog2_pos).mpr (hlog_ub.trans h3_log2)
  have hpLn_ge : 1 ≤ p * L_n := by
    have hmul := mul_le_mul hp hL_n_ge (by norm_num) hp0.le
    linarith only [hmul]
  have h3p : 3 * p * L_r ≤ 3 * p ^ 2 * L_n * L_r := by
    have hmul := mul_le_mul_of_nonneg_left hpLn_ge (by positivity : 0 ≤ 3 * p * L_r)
    calc 3 * p * L_r = 3 * p * L_r * 1 := by ring
      _ ≤ 3 * p * L_r * (p * L_n) := hmul
      _ = 3 * p ^ 2 * L_n * L_r := by ring
  have hfl : (Nat.floor (Real.log R₁ / Real.log 2) : ℝ) ≤ Real.log R₁ / Real.log 2 :=
    Nat.floor_le (div_nonneg (Real.log_nonneg hR₁_ge) hlog2_pos.le)
  push_cast; linarith only [hfl, hdiv_le, h3p]

private lemma highPrec_k2_bound {p A_n A_r κ R₂ : ℝ} (hp : 2 ≤ p)
    (hAn : 2 ≤ A_n) (hAn_Ar : A_n ≤ A_r) (hκ_nn : 0 ≤ κ)
    (hκ_le : κ ≤ (3 / 2 : ℝ) * Real.log A_n) (hR₂_ge : 1 ≤ R₂)
    (hR₂_ub : R₂ ≤ A_n ^ (p / 2) * 2 ^ 16 * p * A_r * Real.log A_n) :
    (Nat.ceil ((2 ^ 13 * p * κ) * Real.log R₂) : ℝ) ≤
      135168 * p ^ 2 * Real.log A_n * Real.log A_r + 1 := by
  have hp0 : 0 < p := by linarith only [hp]
  have hAn_pos : 0 < A_n := by linarith only [hAn]
  have hAr_ge : 2 ≤ A_r := by linarith only [hAn, hAn_Ar]
  have hAr_pos : 0 < A_r := by linarith only [hAr_ge]
  let L_n : ℝ := Real.log A_n
  let L_r : ℝ := Real.log A_r
  have hLn_ge : 2 / 3 ≤ L_n := log_two_ge_two_thirds.trans (Real.log_le_log (by norm_num) hAn)
  have hLr_ge : 2 / 3 ≤ L_r := log_two_ge_two_thirds.trans (Real.log_le_log (by norm_num) hAr_ge)
  have hLn_le : L_n ≤ L_r := Real.log_le_log hAn_pos hAn_Ar
  have hLn_pos : 0 < L_n := by linarith only [hLn_ge]
  have hLr_nn : 0 ≤ L_r := by linarith only [hLr_ge]
  have hlog2_le : Real.log 2 ≤ L_r := Real.log_le_log (by norm_num) hAr_ge
  have h1 : Real.log R₂ ≤
      (p / 2) * L_n + 16 * Real.log 2 + Real.log p + L_r + Real.log L_n := by
    have hlog_le := Real.log_le_log (by linarith only [hR₂_ge]) hR₂_ub
    have hpow_ne : A_n ^ (p / 2) ≠ 0 := (Real.rpow_pos_of_pos hAn_pos _).ne'
    have h2_ne : (2 : ℝ) ^ 16 ≠ 0 := by norm_num
    rw [Real.log_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hpow_ne h2_ne) hp0.ne') hAr_pos.ne')
        hLn_pos.ne',
      Real.log_mul (mul_ne_zero (mul_ne_zero hpow_ne h2_ne) hp0.ne') hAr_pos.ne',
      Real.log_mul (mul_ne_zero hpow_ne h2_ne) hp0.ne',
      Real.log_mul hpow_ne h2_ne, Real.log_rpow hAn_pos,
      show (2 : ℝ) ^ 16 = (2 : ℝ) ^ (16 : ℕ) by norm_num, Real.log_pow] at hlog_le
    push_cast at hlog_le; exact hlog_le
  have hterm1 : (p / 2) * L_n ≤ (1 / 2 : ℝ) * p * L_r := by
    have hmul := mul_le_mul_of_nonneg_left hLn_le (by positivity : 0 ≤ p / 2)
    linarith only [hmul]
  have h16_p : 16 * Real.log 2 ≤ 8 * p * L_r := by
    have hmul := mul_le_mul_of_nonneg_right hp hLr_nn
    linarith only [hlog2_le, hmul]
  have hlog_p : Real.log p ≤ (3 / 2 : ℝ) * p * L_r := by
    have hp_log : Real.log p ≤ p := (Real.log_le_sub_one_of_pos hp0).trans (by linarith only)
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith only [hLr_ge] : 1 ≤ (3 / 2 : ℝ) * L_r) hp0.le
    linarith only [hp_log, hmul]
  have hLr_p : L_r ≤ (1 / 2 : ℝ) * p * L_r := by
    have hmul := mul_le_mul_of_nonneg_right hp hLr_nn
    linarith only [hmul]
  have hlogLn_p : Real.log L_n ≤ (1 / 2 : ℝ) * p * L_r := by
    have hlog_Ln : Real.log L_n ≤ L_r :=
      ((Real.log_le_sub_one_of_pos hLn_pos).trans (by linarith only)).trans hLn_le
    linarith only [hlog_Ln, hLr_p]
  have hlog_le : Real.log R₂ ≤ 11 * p * L_r := by
    linarith only [h1, hterm1, h16_p, hlog_p, hLr_p, hlogLn_p]
  have hmul_le : (2 ^ 13 * p * κ) * Real.log R₂ ≤ 135168 * p ^ 2 * L_n * L_r := by
    have hκ_le' : κ ≤ (3 / 2 : ℝ) * L_n := hκ_le
    have h1 : 2 ^ 13 * p * κ ≤ 2 ^ 13 * p * ((3 / 2 : ℝ) * L_n) :=
      mul_le_mul_of_nonneg_left hκ_le' (by positivity)
    have hprod := mul_le_mul h1 hlog_le (Real.log_nonneg hR₂_ge) (by positivity)
    have hid : 2 ^ 13 * p * ((3 / 2 : ℝ) * L_n) * (11 * p * L_r) =
        135168 * p ^ 2 * L_n * L_r := by ring
    exact hprod.trans_eq hid
  have hceil_lt := Nat.ceil_lt_add_one (mul_nonneg (by positivity) (Real.log_nonneg hR₂_ge) :
    0 ≤ (2 ^ 13 * p * κ) * Real.log R₂)
  linarith only [hceil_lt, hmul_le]

/-- **Theorem 1.2 (`intro.tex:148-158`,**
**`omitted-proofs.tex:442-457`)**: for any `p ≥ 2`, `0 < ε ≤ 1`, and feasible `A *ᵥ x = b`,
`runHighPrec A b p ε` returns `(x, subproblems)` with `A *ᵥ x = b`, `‖x‖_p ≤ (1 + ε) * lpMinVal`,
and `subproblems ≤ highPrecConst * p ^ 2 * log(max 2 n) * log(max 2 (n / ε))`, while each
subproblem makes at most `residualMaxSteps n (p / 2)` calls to solve a rank-1 augmented weighted
least-squares linear system (or its equivalent Schur-complement form `highPrec_schur_solve_eq`). -/
theorem thm_high_precision {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b) :
    let res := runHighPrec A b p ε
    A *ᵥ res.1 = b ∧
      lpNormVec p res.1 ≤ (1 + ε) * lpMinVal A b p ∧
      (res.2 : ℝ) ≤ highPrecConst * p ^ 2 * Real.log (max 2 (n : ℝ)) *
        Real.log (max 2 ((n : ℝ) / ε)) ∧
      (0 < n →
        (residualMaxSteps n (p / 2) : ℝ) ≤
          (9 + 24 * highPrecKappa n p) * (n : ℝ) ^ ((p - 2) / (3 * p - 2)) ∧
        (residualMaxSteps n (p / 2) : ℝ) ≤
          9 * (n : ℝ) ^ ((p - 2) / (3 * p - 2)) + 8 * log₂ (2 * (n : ℝ)) + 2) := by
  intro res
  have hp0 : 0 < p := by linarith
  have h1ε : 0 < 1 + ε := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A_n : ℝ := max 2 (n : ℝ)
  let A_r : ℝ := max 2 ((n : ℝ) / ε)
  have hAn_ge : 2 ≤ A_n := le_max_left _ _
  have hAn_pos : 0 < A_n := by linarith
  have hAr_ge : 2 ≤ A_r := le_max_left _ _
  have hAr_pos : 0 < A_r := by linarith
  have hAn_le_Ar : A_n ≤ A_r := max_le_max_left 2 (le_div_self (Nat.cast_nonneg n) hε hε1)
  let L_n : ℝ := Real.log A_n
  let L_r : ℝ := Real.log A_r
  have hL_n_ge : 2 / 3 ≤ L_n := log_two_ge_two_thirds.trans (Real.log_le_log (by norm_num) hAn_ge)
  have hL_r_ge : 2 / 3 ≤ L_r := log_two_ge_two_thirds.trans (Real.log_le_log (by norm_num) hAr_ge)
  have hL_n_le : L_n ≤ L_r := Real.log_le_log hAn_pos hAn_le_Ar
  have hstep_bounds : 0 < n →
      (residualMaxSteps n (p / 2) : ℝ) ≤
        (9 + 24 * highPrecKappa n p) * (n : ℝ) ^ ((p - 2) / (3 * p - 2)) ∧
      (residualMaxSteps n (p / 2) : ℝ) ≤
        9 * (n : ℝ) ^ ((p - 2) / (3 * p - 2)) + 8 * log₂ (2 * (n : ℝ)) + 2 := fun hn ↦
    ⟨(highPrec_residualMaxSteps_le_fixed_p hn hp).1, highPrec_residualMaxSteps_le_uniform hn hp⟩
  by_cases hb0 : b = 0
  · have hres_eq : res = (0, 0) := by dsimp [res]; rw [runHighPrec_def, ite_eq_left hb0]
    rw [hres_eq]
    refine ⟨by rw [Matrix.mulVec_zero, hb0], ?_, ?_, hstep_bounds⟩
    · rw [lpNormVec_zero]; exact mul_nonneg h1ε.le (lpMinVal_nonneg A b p)
    · rw [Nat.cast_zero, highPrecConst_def]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg p)) (by linarith))
        (by linarith)
  · have hn : 0 < n := by
      by_contra hn0
      have hn_eq : n = 0 := by omega
      subst hn_eq
      obtain ⟨x, hx⟩ := hb
      have hx0 : x = 0 := funext fun i ↦ Fin.elim0 i
      rw [hx0, Matrix.mulVec_zero] at hx
      exact hb0 hx.symm
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < n := by linarith
    obtain ⟨hx0_feas, _⟩ := mulVec_initL2Sol hb
    let x₀ := initL2Sol A b
    let M₀ := lpNormVec p x₀ ^ p / (16 * p)
    have hx₀_ne : x₀ ≠ 0 := fun hz ↦ by
      dsimp [x₀] at hz
      exact hb0 (hx0_feas.symm.trans (by rw [hz, Matrix.mulVec_zero]))
    have hx₀_pos : 0 < lpNormVec p x₀ := (lpNormVec_pos_iff p x₀).mpr hx₀_ne
    have hM₀_pos : 0 < M₀ := div_pos (Real.rpow_pos_of_pos hx₀_pos _) (by linarith)
    obtain ⟨xStar, hxStar_feas, _, hxStar_val⟩ := exists_isMinOn_lpNormVec hp0 hb
    have hxStar_ne : xStar ≠ 0 :=
      fun hz ↦ hb0 (hxStar_feas.symm.trans (by rw [hz, Matrix.mulVec_zero]))
    have hOPT_pos : 0 < lpMinVal A b p := hxStar_val ▸ (lpNormVec_pos_iff p xStar).mpr hxStar_ne
    have hOPTp_pos : 0 < lpMinVal A b p ^ p := Real.rpow_pos_of_pos hOPT_pos _
    have hx₀_OPT_ratio : lpNormVec p x₀ ^ p / lpMinVal A b p ^ p ≤ A_n ^ (p / 2) := by
      have h2_le := lpNormVec_le_lpNormVec_two hp x₀
      have hrange := (init_norm_range hp hb).1
      have hnp_pos : 0 < (n : ℝ) ^ (1 / 2 - 1 / p) := Real.rpow_pos_of_pos hn_pos _
      have hx₀_le : lpNormVec p x₀ ≤ (n : ℝ) ^ (1 / 2 - 1 / p) * lpMinVal A b p := by
        have hdiv := (div_le_iff₀ hnp_pos).mp hrange
        linarith
      have hpow := Real.rpow_le_rpow (lpNormVec_nonneg p x₀) hx₀_le hp0.le
      rw [Real.mul_rpow hnp_pos.le (lpMinVal_nonneg A b p), ← Real.rpow_mul hn_pos.le,
        show (1 / 2 - 1 / p) * p = p / 2 - 1 by field_simp [hp0.ne'],
        ← div_le_iff₀ hOPTp_pos] at hpow
      have hn_rpow : (n : ℝ) ^ (p / 2 - 1) ≤ (n : ℝ) ^ (p / 2) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      have hmax_rpow : (n : ℝ) ^ (p / 2) ≤ A_n ^ (p / 2) :=
        Real.rpow_le_rpow hn_pos.le (le_max_right _ _) (by positivity)
      exact hpow.trans (hn_rpow.trans hmax_rpow)
    have hε_ratio : (1 + ε) / ε ≤ 2 * A_r := by
      have h1 : (1 + ε) / ε ≤ 2 / ε := div_le_div_of_nonneg_right (by linarith) hε.le
      have h2 : 2 / ε ≤ 2 * ((n : ℝ) / ε) := by
        rw [show 2 / ε = 2 * (1 / ε) by ring]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hn1 hε.le) (by norm_num)
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))
    let R₁ : ℝ := ((1 + ε) / ε) * (lpNormVec p x₀ ^ p / lpMinVal A b p ^ p)
    have hR₁_ge : 1 ≤ R₁ := by
      have hratio_ge : 1 ≤ lpNormVec p x₀ ^ p / lpMinVal A b p ^ p :=
        (one_le_div hOPTp_pos).mpr (Real.rpow_le_rpow hOPT_pos.le (lpMinVal_le p hx0_feas) hp0.le)
      exact one_le_mul_of_one_le_of_one_le ((one_le_div hε).mpr (by linarith)) hratio_ge
    let K₁ : ℕ := Nat.floor (Real.log R₁ / Real.log 2) + 1
    have hK₁_lt : M₀ / 2 ^ K₁ < (ε / (16 * p * (1 + ε))) * lpMinVal A b p ^ p := by
      have hfl : Real.log R₁ / Real.log 2 < (K₁ : ℝ) := by
        dsimp [K₁]; push_cast; exact Nat.lt_floor_add_one _
      have hlog_lt : Real.log R₁ < (K₁ : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2_pos).mp hfl
      have h2pow : R₁ < (2 : ℝ) ^ K₁ := by
        rw [← Real.exp_log (by linarith : 0 < R₁), ← Real.rpow_natCast (2 : ℝ) K₁,
          Real.rpow_def_of_pos (by norm_num), mul_comm]
        exact Real.exp_lt_exp.mpr hlog_lt
      rw [div_lt_iff₀ (pow_pos (by norm_num) K₁)]
      have hm := mul_lt_mul_of_pos_left h2pow
        (by positivity : 0 < (ε / (16 * p * (1 + ε))) * lpMinVal A b p ^ p)
      have hid : (ε / (16 * p * (1 + ε))) * lpMinVal A b p ^ p * R₁ = M₀ := by
        dsimp [R₁, M₀]; field_simp [hp0.ne', h1ε.ne', hε.ne', hOPTp_pos.ne']
      linarith only [hm, hid]
    have hK₁_ub : (K₁ : ℝ) ≤ 3 * p ^ 2 * L_n * L_r + 1 := by
      have hR₁_ub : R₁ ≤ 2 * A_r * A_n ^ (p / 2) := by
        dsimp [R₁]
        exact mul_le_mul hε_ratio hx₀_OPT_ratio
          (div_nonneg (Real.rpow_nonneg hx₀_pos.le _) hOPTp_pos.le) (by positivity)
      have hlog_R₁ : Real.log R₁ ≤ Real.log 2 + L_r + (p / 2) * L_n := by
        have h1 := Real.log_le_log (by linarith) hR₁_ub
        rwa [Real.log_mul (mul_pos (by norm_num) hAr_pos).ne'
            (Real.rpow_pos_of_pos hAn_pos _).ne',
          Real.log_mul (by norm_num) hAr_pos.ne', Real.log_rpow hAn_pos] at h1
      exact highPrec_k1_bound hp hlog2_pos hL_n_ge hL_n_le
        (Real.log_le_log (by norm_num) hAr_ge) hR₁_ge hlog_R₁
    let κ := highPrecKappa n p
    have hκ1 : 1 ≤ κ := one_le_highPrecKappa n hp
    have hκ0 : 0 < κ := by linarith
    have hκ_le : κ ≤ (3 / 2 : ℝ) * L_n := by
      have hlog₂_le : κ ≤ log₂ A_n := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with hn1_eq | hn2
        · have hn_eq : n = 1 := by omega
          subst hn_eq
          have hsm1 : smallPRegime 1 (p / 2) := by rw [smallPRegime_def]; exact Or.inl (by omega)
          have hκ_eq1 : κ = 1 := by
            dsimp [κ]; rw [highPrecKappa_def, residualKappa_def, ite_eq_left hsm1]
          rw [hκ_eq1, show A_n = 2 by dsimp [A_n]; norm_num, log₂_def, div_self hlog2_pos.ne']
        · have hn2' : 2 ≤ n := by omega
          rw [show A_n = (n : ℝ) from max_eq_right (by exact_mod_cast hn2')]
          exact highPrecKappa_le_log₂ hn2' hp
      rw [log₂_def, le_div_iff₀ hlog2_pos] at hlog₂_le
      have hmul := mul_le_mul_of_nonneg_left log_two_ge_two_thirds hκ0.le
      have hlog₂_le' : κ * Real.log 2 ≤ L_n := hlog₂_le
      linarith only [hlog₂_le', hmul]
    let gap₀ := lpNormVec p x₀ ^ p - lpMinVal A b p ^ p
    let ε_ir : ℝ := (ε / (2 ^ 14 * p * (1 + ε) * κ)) * lpMinVal A b p ^ p
    have hε_ir_pos : 0 < ε_ir := mul_pos (div_pos hε (by positivity)) hOPTp_pos
    let K₂ : ℕ := Nat.ceil ((2 ^ 13 * p * κ) * Real.log (max 1 (gap₀ / ε_ir)))
    have hK₂_lt : (1 - 1 / (2 ^ 13 * p * κ)) ^ K₂ * gap₀ <
        (ε / (2 ^ 13 * p * (1 + ε) * κ)) * lpMinVal A b p ^ p := by
      have hη_le : (1 : ℝ) ≤ 2 ^ 13 * p * κ := by nlinarith only [hp, hκ1]
      have hir := Optimization.iterRefinement_iter_count_le (η := 1) (κ := 2 ^ 13 * p * κ)
        (ε := ε_ir) (Δ₀ := gap₀) (T := K₂) zero_lt_one hη_le hε_ir_pos (by rw [div_one])
      have hε_lt : ε_ir < (ε / (2 ^ 13 * p * (1 + ε) * κ)) * lpMinVal A b p ^ p := by
        have hpos2 : 0 < (ε / (2 ^ 13 * p * (1 + ε) * κ)) * lpMinVal A b p ^ p := by positivity
        have hid : ε_ir =
            (1 / 2) * ((ε / (2 ^ 13 * p * (1 + ε) * κ)) * lpMinVal A b p ^ p) := by
          dsimp [ε_ir]; field_simp [hp0.ne', h1ε.ne', hκ0.ne']
        linarith only [hid, hpos2]
      exact hir.trans_lt hε_lt
    have hK₂_ub : (K₂ : ℝ) ≤ 135168 * p ^ 2 * L_n * L_r + 1 := by
      have hgap_div_le : gap₀ / ε_ir ≤ A_n ^ (p / 2) * 2 ^ 16 * p * A_r * L_n := by
        have hgap_le : gap₀ ≤ lpNormVec p x₀ ^ p := by dsimp [gap₀]; linarith only [hOPTp_pos]
        have h1 : gap₀ / ε_ir ≤ lpNormVec p x₀ ^ p / ε_ir :=
          div_le_div_of_nonneg_right hgap_le hε_ir_pos.le
        have h2 : lpNormVec p x₀ ^ p / ε_ir =
            (lpNormVec p x₀ ^ p / lpMinVal A b p ^ p) * (2 ^ 14 * p) * ((1 + ε) / ε) * κ := by
          dsimp [ε_ir]; field_simp [hp0.ne', h1ε.ne', hκ0.ne', hε.ne', hOPTp_pos.ne']
        have ha : (lpNormVec p x₀ ^ p / lpMinVal A b p ^ p) * (2 ^ 14 * p) ≤
            A_n ^ (p / 2) * (2 ^ 14 * p) :=
          mul_le_mul_of_nonneg_right hx₀_OPT_ratio (by positivity)
        have hc := mul_le_mul (mul_le_mul ha hε_ratio (by positivity) (by positivity))
          hκ_le hκ0.le (by positivity)
        have hid : A_n ^ (p / 2) * (2 ^ 14 * p) * (2 * A_r) * ((3 / 2 : ℝ) * L_n) ≤
            A_n ^ (p / 2) * 2 ^ 16 * p * A_r * L_n := by
          have hnn : 0 ≤ A_n ^ (p / 2) * p * A_r * L_n := by positivity
          linarith only [hnn]
        exact h1.trans (h2 ▸ hc.trans hid)
      have hRHS_ge : 1 ≤ A_n ^ (p / 2) * 2 ^ 16 * p * A_r * L_n := by
        have h1 : 1 ≤ A_n ^ (p / 2) * (2 ^ 16 * p) := one_le_mul_of_one_le_of_one_le
          (Real.one_le_rpow (by linarith) (by positivity)) (by linarith only [hp])
        have h2 : (4 / 3 : ℝ) ≤ A_r * L_n := by
          have hmul := mul_le_mul hAr_ge hL_n_ge (by norm_num) (by positivity)
          linarith only [hmul]
        calc (1 : ℝ) ≤ 1 * (4 / 3 : ℝ) := by norm_num
          _ ≤ (A_n ^ (p / 2) * (2 ^ 16 * p)) * (A_r * L_n) :=
              mul_le_mul h1 h2 (by norm_num) (by positivity)
          _ = A_n ^ (p / 2) * 2 ^ 16 * p * A_r * L_n := by ring
      exact highPrec_k2_bound hp hAn_ge hAn_le_Ar hκ0.le hκ_le (le_max_left _ _)
        (max_le hRHS_ge hgap_div_le)
    have hprod_ge : (16 / 9 : ℝ) ≤ p ^ 2 * L_n * L_r := by
      have h4 : (4 : ℝ) ≤ p ^ 2 := by
        have hmul := mul_le_mul hp hp (by norm_num) hp0.le; linarith only [hmul]
      have hLnLr : 4 / 9 ≤ L_n * L_r := by
        have hmul := mul_le_mul hL_n_ge hL_r_ge (by norm_num) (by linarith only [hL_n_ge])
        linarith only [hmul]
      have hmul := mul_le_mul h4 hLnLr (by norm_num) (sq_nonneg p); linarith only [hmul]
    have hbudget_le : K₁ + K₂ + 1 ≤ highPrecBudget n p ε := by
      have hsum_real : (K₁ : ℝ) + (K₂ : ℝ) + 1 ≤ highPrecConst * p ^ 2 * L_n * L_r := by
        rw [highPrecConst_def]; linarith only [hK₁_ub, hK₂_ub, hprod_ge]
      dsimp only [L_n, L_r, A_n, A_r] at hsum_real
      rw [highPrecBudget_def]
      exact_mod_cast (show ((K₁ + K₂ + 1 : ℕ) : ℝ) ≤
        (Nat.ceil (highPrecConst * p ^ 2 * Real.log (max 2 (n : ℝ)) *
          Real.log (max 2 ((n : ℝ) / ε))) : ℝ) from by
        push_cast; exact hsum_real.trans (Nat.le_ceil _))
    have hres_eq : res =
        ((highPrecLoop A p ε (highPrecBudget n p ε) x₀ M₀ 0).1,
         (highPrecLoop A p ε (highPrecBudget n p ε) x₀ M₀ 0).2.2) := by
      dsimp [res]; rw [runHighPrec_def, ite_eq_right hb0]
    have hloop := highPrec_loop_correct hp hε hM₀_pos hOPT_pos hK₁_lt hK₂_lt
      (highPrecBudget n p ε) x₀ M₀ 0 0 0 (Nat.zero_le K₁) (Nat.zero_le K₂)
      (by omega) hx0_feas (by simp) (by simp [gap₀]) (highPrec_init_invariant hp)
    rw [hres_eq]
    refine ⟨hloop.1, hloop.2.1, ?_, hstep_bounds⟩
    have hcnt_nat : (highPrecLoop A p ε (highPrecBudget n p ε) x₀ M₀ 0).2.2 ≤ K₁ + K₂ := by
      simpa only [Nat.zero_add, Nat.sub_zero] using hloop.2.2
    have hcnt_le : ((highPrecLoop A p ε (highPrecBudget n p ε) x₀ M₀ 0).2.2 : ℝ) ≤
        (K₁ : ℝ) + (K₂ : ℝ) := by exact_mod_cast hcnt_nat
    have hbound : ((highPrecLoop A p ε (highPrecBudget n p ε) x₀ M₀ 0).2.2 : ℝ) ≤
        highPrecConst * p ^ 2 * L_n * L_r := by
      rw [highPrecConst_def]; linarith only [hcnt_le, hK₁_ub, hK₂_ub, hprod_ge]
    exact hbound

/-- Simplified statement of Theorem 1.2 for `2 ≤ n` and `0 < ε ≤ 1 / 2` where
`max 2 n = n` and `max 2 (n / ε) = n / ε`. -/
theorem thm_high_precision_of_two_le {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    (hn : 2 ≤ n) {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b) :
    let res := runHighPrec A b p ε
    A *ᵥ res.1 = b ∧
      lpNormVec p res.1 ≤ (1 + ε) * lpMinVal A b p ∧
      (res.2 : ℝ) ≤ highPrecConst * p ^ 2 * Real.log (n : ℝ) * Real.log ((n : ℝ) / ε) ∧
      (residualMaxSteps n (p / 2) : ℝ) ≤
        (if p = 2 then 1 else (9 + 24 * (p / (p - 2))) * (n : ℝ) ^ ((p - 2) / (3 * p - 2))) ∧
      (residualMaxSteps n (p / 2) : ℝ) ≤
        9 * (n : ℝ) ^ ((p - 2) / (3 * p - 2)) + 8 * log₂ (2 * (n : ℝ)) + 2 := by
  have hn0 : 0 < n := by omega
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnr2 : 2 ≤ (n : ℝ) / ε := by rw [le_div_iff₀ hε]; nlinarith
  have hmain := thm_high_precision hp hε (by linarith) hb
  rw [max_eq_right hn2, max_eq_right hnr2] at hmain
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.1,
    (highPrec_residualMaxSteps_le_fixed_p hn0 hp).2, (hmain.2.2.2 hn0).2⟩

/-- Concrete `Fin 3` non-vacuity witness (`A = ![![1, 1, 2]]`, `b = ![6]`, `p = 4`, `ε = 1 / 2`):
verifies `initL2Sol A b = ![1, 1, 2]`, strict positivity `schurAugmentedDenom A g (fun _ ↦ 1) = 12`,
the single-step invariant `high_prec_invariant`, and the convergence guarantee
`thm_high_precision_of_two_le`. -/
theorem highPrec_fin3_witness :
    let A : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 1, 2]]
    let b : Fin 1 → ℝ := ![6]
    let p : ℝ := 4
    let ε : ℝ := 1 / 2
    let x₀ := initL2Sol A b
    let g := highPrecGrad p x₀
    let M₀ := lpNormVec p x₀ ^ p / (16 * p)
    let res := runHighPrec A b p ε
    x₀ = ![1, 1, 2] ∧
      Matrix.schurAugmentedDenom A g (fun _ ↦ 1) = 12 ∧
      0 < Matrix.schurAugmentedDenom A g (fun _ ↦ 1) ∧
      0 < M₀ ∧
      A *ᵥ (highPrecStep A p x₀ M₀).1 = b ∧
      A *ᵥ res.1 = b ∧
      lpNormVec p res.1 ≤ (1 + ε) * lpMinVal A b p ∧
      (res.2 : ℝ) ≤ highPrecConst * p ^ 2 * Real.log (3 : ℝ) * Real.log ((3 : ℝ) / ε) := by
  intro A b p ε x₀ g M₀ res
  have hx₀_feas : A *ᵥ (![1, 1, 2] : Fin 3 → ℝ) = b := by
    ext i; fin_cases i; simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  have hb : ∃ x : Fin 3 → ℝ, A *ᵥ x = b := ⟨![1, 1, 2], hx₀_feas⟩
  have hgram : A * Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℝ)) * Aᵀ = Matrix.of ![![6]] := by
    ext i j; fin_cases i; fin_cases j
    simp only [A, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_three]
    norm_num
  have hunit : IsUnit (A * Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℝ)) * Aᵀ) := by
    rw [hgram, Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]; norm_num
  have hgram_inv : (A * Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℝ)) * Aᵀ)⁻¹ =
      Matrix.of ![![(1 / 6 : ℝ)]] := by
    rw [hgram]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hx₀_eq : x₀ = ![1, 1, 2] := by
    dsimp [x₀]; rw [initL2Sol_def, energyMinimizer_def]; simp only [inv_one]
    rw [Matrix.weightedMinNormSolPinv_eq_weightedMinNormSol hunit b, Matrix.weightedMinNormSol_def,
      hgram_inv]
    ext i; fin_cases i <;> simp [A, b, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hg_eq : g = ![1, 1, 8] := by
    dsimp [g]; rw [hx₀_eq]; ext i; fin_cases i <;> simp [highPrecGrad_apply, p]; norm_num
  have hAg : A *ᵥ (Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℝ)) *ᵥ g) = ![18] := by
    ext i; fin_cases i; simp [A, hg_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  have hdir : Matrix.schurAugmentedDir A g (fun _ ↦ 1) = ![-2, -2, 2] := by
    rw [Matrix.schurAugmentedDir_def, Matrix.IsUnit.pinv_eq_inv hunit, hgram_inv, hAg]
    ext i; fin_cases i <;> simp [A, hg_eq, Matrix.mulVec, dotProduct, Matrix.one_apply] <;> norm_num
  have hden : Matrix.schurAugmentedDenom A g (fun _ ↦ 1) = 12 := by
    rw [Matrix.schurAugmentedDenom_def, hdir, hg_eq, dotProduct, Fin.sum_univ_three]; norm_num
  have hden_pos : 0 < Matrix.schurAugmentedDenom A g (fun _ ↦ 1) := by linarith
  have hM₀_pos : 0 < M₀ := by
    dsimp [M₀]; rw [hx₀_eq, lpNormVec_rpow_eq_sum (by norm_num : (0 : ℝ) < p), Fin.sum_univ_three]
    norm_num [p]
  have hstep := high_prec_invariant (p := p) (by norm_num : (2 : ℝ) ≤ p) hM₀_pos
    (mulVec_initL2Sol hb).1 (highPrec_init_invariant (by norm_num : (2 : ℝ) ≤ p)) hden_pos
  have hthm := thm_high_precision_of_two_le (by norm_num : 2 ≤ 3) (by norm_num : (2 : ℝ) ≤ p)
    (by norm_num : (0 : ℝ) < ε) (by norm_num : ε ≤ 1 / 2) hb
  exact ⟨hx₀_eq, hden, hden_pos, hM₀_pos, hstep.1, hthm.1, hthm.2.1, by simpa using hthm.2.2.1⟩

end MainTheoremAndWitness

end Papers.arxiv_2510_01729
