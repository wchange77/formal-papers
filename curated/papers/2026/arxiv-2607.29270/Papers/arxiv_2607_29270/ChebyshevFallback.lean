module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Salman Ahmadi-Asl, Valentin Leplat, and Mohammad S. Alkousa, "Iterative Methods for Computing
the Moore--Penrose Inverse of Split-Quaternion Matrices with Applications", arXiv:2607.29270,
https://arxiv.org/abs/2607.29270. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.ChebyshevSmoother
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2607_29270.RealNewtonSchulz

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Chebyshev Inverse Polynomial Comparison, Gram Condition Squaring, and Neumann Baseline

Formalizes the Chebyshev inverse polynomial comparison (`rem:LS-versus-Chebyshev`,
`eq:Chebyshev-inverse-bound`), full-column-rank Gram condition-number squaring
$\kappa_2(M^T M) = \kappa_2(M)^2$, and truncated Neumann polynomial baseline $p_d^{\mathrm{Neu}}$
of Section 4.5 and Example 6.4 of Ahmadi-Asl, Leplat, and Alkousa (`arXiv:2607.29270`).

## Main declarations

- `Papers.arxiv_2607_29270.chebyshevInvPoly`, `chebyshevInvPoly_def`,
  `X_mul_chebyshevInvPoly`, `natDegree_chebyshevInvPoly_le`,
  `abs_one_sub_mul_chebyshevInvPoly_le`, `abs_one_sub_mul_chebyshevInvPoly_one`,
  `chebyshev_contraction_factor_of_cond`: Chebyshev inverse polynomial on `[a, 1]`, uniform
  minimax residual bound, endpoint sharpness at `t = 1`, and condition-number contraction factor.
- `Papers.arxiv_2607_29270.normalized_gram_eigenvalues_mem_Icc`,
  `cond_transpose_mul_self_eq_sq`: eigenvalue localization
  $\sigma(B) \subseteq [\kappa_2(M)^{-2}, 1]$ and Gram condition-number squaring
  $\kappa_2(M^T M) = \kappa_2(M)^2$.
- `Papers.arxiv_2607_29270.neumannInvPoly`, `neumannInvPoly_def`,
  `natDegree_neumannInvPoly_le`, `one_sub_X_mul_neumannInvPoly`,
  `abs_one_sub_mul_neumannInvPoly_le`: truncated Neumann polynomial, residual factorization, and
  uniform bound on `[a, 1]`.

## Source correspondence

- `\label{rem:LS-versus-Chebyshev}`, `\label{eq:Chebyshev-inverse-bound}`
  (`main_split_Q_for_proofreading.tex`): `chebyshevInvPoly`, `chebyshevInvPoly_def`,
  `X_mul_chebyshevInvPoly`, `natDegree_chebyshevInvPoly_le`, `abs_one_sub_mul_chebyshevInvPoly_le`,
  `abs_one_sub_mul_chebyshevInvPoly_one`, `chebyshev_contraction_factor_of_cond`,
  `normalized_gram_eigenvalues_mem_Icc`.
- Section 4.5 (Cost and implementation, `main_split_Q_for_proofreading.tex`):
  `cond_transpose_mul_self_eq_sq`.
- Example 6.4 (`main_split_Q_for_proofreading.tex`): `neumannInvPoly`, `neumannInvPoly_def`,
  `natDegree_neumannInvPoly_le`, `one_sub_X_mul_neumannInvPoly`,
  `abs_one_sub_mul_neumannInvPoly_le`.

## Formalization Notes

None.
-/

public section

open Matrix

namespace Papers.arxiv_2607_29270

/-! ### 1. Chebyshev inverse polynomial and minimax residual bound -/

section ChebyshevInverse

private lemma chebyshev_T_add_two_nat (k : ℕ) :
    Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
      2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) -
        Polynomial.Chebyshev.T ℝ k := by
  simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, add_assoc] using
    Polynomial.Chebyshev.T_add_two ℝ k

/-- Closed-form Chebyshev evaluation at `(z + z⁻¹) / 2` for `z ≠ 0`:
`T_k((z + z⁻¹) / 2) = (z ^ k + (z⁻¹) ^ k) / 2`. -/
private lemma chebyshev_T_eval_half_add_inv {z : ℝ} (hz : z ≠ 0) :
    ∀ k : ℕ, (Polynomial.Chebyshev.T ℝ k).eval ((z + z⁻¹) / 2) = (z ^ k + (z⁻¹) ^ k) / 2
  | 0 => by norm_num
  | 1 => by simp
  | k + 2 => by
    rw [chebyshev_T_add_two_nat]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    rw [chebyshev_T_eval_half_add_inv hz (k + 1), chebyshev_T_eval_half_add_inv hz k]
    simp only [inv_pow]; field_simp [hz]; ring

/-- Closed-form Chebyshev evaluation at `-1`: `T_k(-1) = (-1) ^ k`. -/
private lemma chebyshev_T_eval_neg_one :
    ∀ k : ℕ, (Polynomial.Chebyshev.T ℝ k).eval (-1) = (-1 : ℝ) ^ k
  | 0 => by norm_num
  | 1 => by simp
  | k + 2 => by
    rw [chebyshev_T_add_two_nat]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    rw [chebyshev_T_eval_neg_one (k + 1), chebyshev_T_eval_neg_one k]; ring

/-- Identity expressing `((Chebyshev.T ℝ (d + 1)).eval ((1 + a) / (1 - a)))⁻¹` in terms of the
contraction factor `ϑ = (1 - Real.sqrt a) / (1 + Real.sqrt a)` for `0 < a < 1`. -/
private lemma inv_chebyshev_T_eval_ratio_eq (d : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    let ϑ : ℝ := (1 - Real.sqrt a) / (1 + Real.sqrt a)
    ((Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)).eval ((1 + a) / (1 - a)))⁻¹ =
      2 * ϑ ^ (d + 1) / (1 + ϑ ^ (2 * (d + 1))) := by
  dsimp only
  set ϑ : ℝ := (1 - Real.sqrt a) / (1 + Real.sqrt a)
  have hsqrt_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hsqrt_lt : Real.sqrt a < 1 := by rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact ha1
  have hϑ_pos : 0 < ϑ := div_pos (sub_pos.mpr hsqrt_lt) (by linarith)
  have hratio : (1 + a) / (1 - a) = (ϑ + ϑ⁻¹) / 2 := by
    have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha0.le
    dsimp only [ϑ]; rw [inv_div]
    field_simp [sub_ne_zero.mpr ha1.ne', show 1 + Real.sqrt a ≠ 0 by linarith,
      sub_ne_zero.mpr hsqrt_lt.ne']
    linear_combination (-4 * a + 4) * hsq - 4 * (1 - a) * hsq - 4 * hsq
  rw [hratio, chebyshev_T_eval_half_add_inv hϑ_pos.ne' (d + 1), inv_div]
  have hϑd : ϑ ^ (d + 1) ≠ 0 := pow_ne_zero _ hϑ_pos.ne'
  rw [inv_pow, div_eq_div_iff (by positivity) (by positivity),
    show ϑ ^ (2 * (d + 1)) = ϑ ^ (d + 1) * ϑ ^ (d + 1) by rw [two_mul, pow_add]]
  field_simp [hϑd]; ring

/-- The degree-`d` Chebyshev inverse approximation polynomial on `[a, 1]`, defined via
`Polynomial.divX` of `1 - Polynomial.chebyshevResidualPoly (d + 1) a 1`. -/
noncomputable def chebyshevInvPoly (d : ℕ) (a : ℝ) : Polynomial ℝ :=
  (1 - Polynomial.chebyshevResidualPoly (d + 1) a 1).divX

/-- Definitional expansion of `chebyshevInvPoly`. -/
theorem chebyshevInvPoly_def (d : ℕ) (a : ℝ) :
    chebyshevInvPoly d a = (1 - Polynomial.chebyshevResidualPoly (d + 1) a 1).divX := by rfl

/-- Exact residual identity `X * chebyshevInvPoly d a = 1 - chebyshevResidualPoly (d + 1) a 1`
for `0 < a < 1`. -/
theorem X_mul_chebyshevInvPoly (d : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Polynomial.X * chebyshevInvPoly d a = 1 - Polynomial.chebyshevResidualPoly (d + 1) a 1 := by
  rw [chebyshevInvPoly_def]
  set r := 1 - Polynomial.chebyshevResidualPoly (d + 1) a 1
  have hr0 : r.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.chebyshevResidualPoly_eval_zero (Nat.succ_pos d) ha0 ha1, sub_self]
  have hdiv := Polynomial.X_mul_divX_add r
  rwa [hr0, map_zero, add_zero] at hdiv

private lemma one_sub_mul_chebyshevInvPoly_eval (d : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (t : ℝ) :
    1 - t * (chebyshevInvPoly d a).eval t =
      (Polynomial.chebyshevResidualPoly (d + 1) a 1).eval t := by
  have h := congrArg (Polynomial.eval t) (X_mul_chebyshevInvPoly d ha0 ha1)
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_one] at h
  linarith

/-- Degree bound `(chebyshevInvPoly d a).natDegree ≤ d` for `0 < a < 1`. -/
theorem natDegree_chebyshevInvPoly_le (d : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (chebyshevInvPoly d a).natDegree ≤ d := by
  have hmul := X_mul_chebyshevInvPoly d ha0 ha1
  by_cases hp0 : chebyshevInvPoly d a = 0
  · simp [hp0]
  · have hdeg_rhs : (1 - Polynomial.chebyshevResidualPoly (d + 1) a 1).natDegree ≤ d + 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      rw [Polynomial.natDegree_chebyshevResidualPoly (Nat.succ_pos d) ha0 ha1]
    have hdeg_lhs : (Polynomial.X * chebyshevInvPoly d a).natDegree =
        (chebyshevInvPoly d a).natDegree + 1 := by
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hp0, Polynomial.natDegree_X, add_comm]
    rw [hmul] at hdeg_lhs; omega

/-- Uniform Chebyshev inverse residual bound (`eq:Chebyshev-inverse-bound`): for `0 < a < 1`,
with `ϑ = (1 - Real.sqrt a) / (1 + Real.sqrt a)`, every `t ∈ [a, 1]` satisfies
`|1 - t * (chebyshevInvPoly d a).eval t| ≤ 2 * ϑ ^ (d + 1) / (1 + ϑ ^ (2 * (d + 1)))` and
`≤ 2 * ϑ ^ (d + 1)`. -/
theorem abs_one_sub_mul_chebyshevInvPoly_le (d : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {t : ℝ} (ht : t ∈ Set.Icc a 1) :
    let ϑ : ℝ := (1 - Real.sqrt a) / (1 + Real.sqrt a)
    |1 - t * (chebyshevInvPoly d a).eval t| ≤
        2 * ϑ ^ (d + 1) / (1 + ϑ ^ (2 * (d + 1))) ∧
      2 * ϑ ^ (d + 1) / (1 + ϑ ^ (2 * (d + 1))) ≤ 2 * ϑ ^ (d + 1) := by
  dsimp only
  set ϑ : ℝ := (1 - Real.sqrt a) / (1 + Real.sqrt a)
  have hinv_T := inv_chebyshev_T_eval_ratio_eq d ha0 ha1
  dsimp only at hinv_T
  have hle1 : |1 - t * (chebyshevInvPoly d a).eval t| ≤
      2 * ϑ ^ (d + 1) / (1 + ϑ ^ (2 * (d + 1))) := by
    rw [one_sub_mul_chebyshevInvPoly_eval d ha0 ha1 t, ← hinv_T]
    exact Polynomial.abs_eval_chebyshevResidualPoly_le (Nat.succ_pos d) ha0 ha1 ht
  have hϑ_nn : 0 ≤ ϑ := by
    have hsqrt_lt : Real.sqrt a ≤ 1 := by rw [Real.sqrt_le_one]; exact ha1.le
    exact div_nonneg (sub_nonneg.mpr hsqrt_lt) (by positivity)
  have hle2 : 2 * ϑ ^ (d + 1) / (1 + ϑ ^ (2 * (d + 1))) ≤ 2 * ϑ ^ (d + 1) :=
    div_le_self (by positivity) (by linarith [pow_nonneg hϑ_nn (2 * (d + 1))])
  exact ⟨hle1, hle2⟩

/-- Sharpness of the Chebyshev inverse residual bound at the right endpoint `t = 1`:
`|1 - 1 * (chebyshevInvPoly d a).eval 1| = 2 * ϑ ^ (d + 1) / (1 + ϑ ^ (2 * (d + 1)))`. -/
theorem abs_one_sub_mul_chebyshevInvPoly_one (d : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    let ϑ : ℝ := (1 - Real.sqrt a) / (1 + Real.sqrt a)
    |1 - 1 * (chebyshevInvPoly d a).eval 1| =
      2 * ϑ ^ (d + 1) / (1 + ϑ ^ (2 * (d + 1))) := by
  dsimp only
  have hsub : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.ne'
  have hT_pos : 0 < (Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)).eval ((1 + a) / (1 - a)) :=
    lt_trans zero_lt_one (Polynomial.one_lt_chebyshev_T_eval_ratio (Nat.succ_pos d) ha0 ha1)
  have harg : (1 + a - 2 * 1) / (1 - a) = -1 := by field_simp [hsub]; ring
  have hT_neg1 : |(Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)).eval (-1)| = 1 := by
    rw [chebyshev_T_eval_neg_one (d + 1), abs_pow, abs_neg, abs_one, one_pow]
  rw [one_sub_mul_chebyshevInvPoly_eval d ha0 ha1 1,
    Polynomial.chebyshevResidualPoly_eval (d + 1) ha1.ne 1, harg, abs_mul,
    abs_of_pos (inv_pos.mpr hT_pos), hT_neg1, mul_one]
  exact inv_chebyshev_T_eval_ratio_eq d ha0 ha1

/-- Condition-number specialization of the Chebyshev contraction factor:
for `1 < κ` and `a = κ⁻¹ ^ 2`, `(1 - Real.sqrt a) / (1 + Real.sqrt a) = (κ - 1) / (κ + 1)`. -/
theorem chebyshev_contraction_factor_of_cond {κ : ℝ} (hκ : 1 < κ) :
    let a : ℝ := κ⁻¹ ^ 2
    (1 - Real.sqrt a) / (1 + Real.sqrt a) = (κ - 1) / (κ + 1) := by
  dsimp only
  have hκ0 : 0 < κ := lt_trans zero_lt_one hκ
  rw [Real.sqrt_sq (inv_nonneg.mpr hκ0.le)]
  field_simp [hκ0.ne']

end ChebyshevInverse

/-! ### 2. Normalized Gram spectrum and condition-number squaring -/

section GramCondition

/-- In the full-column-rank case `M.rank = Fintype.card q`, the right singular vector matrix
`V : Matrix q (Fin M.rank) ℝ` of a thin SVD satisfies `V * Vᵀ = 1`. -/
private lemma right_orth_of_rank_eq_card {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    {M : Matrix p q ℝ} {U : Matrix p (Fin M.rank) ℝ} {V : Matrix q (Fin M.rank) ℝ}
    {σ : Fin M.rank → ℝ} (hS : IsThinSVD M U V σ) (hfull : M.rank = Fintype.card q) :
    V * Vᵀ = 1 := by
  have hcard : Fintype.card q = Fintype.card (Fin M.rank) := by rw [Fintype.card_fin, hfull]
  let e : q ≃ Fin M.rank := Fintype.equivOfCardEq hcard
  let W : Matrix q q ℝ := V.submatrix id e
  have hW_orth : Wᵀ * W = 1 := by
    ext a b
    have h := congrFun (congrFun hS.V_orth (e a)) (e b)
    simpa [W, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      e.injective.eq_iff] using h
  have hW_right : W * Wᵀ = 1 := mul_eq_one_comm.mp hW_orth
  ext a b
  have h := congrFun (congrFun hW_right a) b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, W] at h
  simpa only [Matrix.mul_apply, Matrix.transpose_apply] using
    (Equiv.sum_comp e fun k ↦ V a k * V b k).symm.trans h

/-- For a full-column-rank matrix `M : Matrix p q ℝ` with thin SVD `IsThinSVD M U V σ`
(`0 < M.rank`), every eigenvalue of the normalized Gram matrix
`B = (Matrix.l2OpNorm M ^ 2)⁻¹ • (Mᵀ * M)` lies in `[κ⁻², 1]`, where `κ = σ_max / σ_min`. -/
theorem normalized_gram_eigenvalues_mem_Icc {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] {M : Matrix p q ℝ} {U : Matrix p (Fin M.rank) ℝ}
    {V : Matrix q (Fin M.rank) ℝ} {σ : Fin M.rank → ℝ} (hS : IsThinSVD M U V σ)
    (hr : 0 < M.rank) (hfull : M.rank = Fintype.card q) :
    let σ_max : ℝ := σ ⟨0, hr⟩
    let σ_min : ℝ := σ ⟨M.rank - 1, Nat.sub_lt hr Nat.one_pos⟩
    let κ : ℝ := σ_max / σ_min
    let B : Matrix q q ℝ := (Matrix.l2OpNorm M ^ 2)⁻¹ • (Mᵀ * M)
    have hB : B.IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]
      simp [B, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul]
    ∀ i : q, hB.eigenvalues i ∈ Set.Icc (κ⁻¹ ^ 2) 1 := by
  intro σ_max σ_min κ B hB i
  have hσ_max_pos : 0 < σ_max := hS.sigma_pos ⟨0, hr⟩
  have hσ_min_pos : 0 < σ_min := hS.sigma_pos ⟨M.rank - 1, Nat.sub_lt hr Nat.one_pos⟩
  have hOp : Matrix.l2OpNorm M = σ_max := hS.l2OpNorm_eq hr
  have hV_sq : V * Vᵀ = 1 := right_orth_of_rank_eq_card hS hfull
  have hB_diag : B = V * Matrix.diagonal (fun j ↦ (σ j / σ_max) ^ 2) * Vᵀ := by
    have hB_eq : B = (σ_max ^ 2)⁻¹ • (Mᵀ * M) := by dsimp only [B]; rw [hOp]
    rw [hB_eq, hS.transpose_mul_self_eq, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← Matrix.diagonal_smul]
    congr 2; apply congrArg Matrix.diagonal; funext j
    simp only [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, mul_pow, inv_pow]
  set lam : ℝ := hB.eigenvalues i
  set v : q → ℝ := (hB.eigenvectorBasis i).ofLp
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hnorm := hB.eigenvectorBasis.norm_eq_one i
    rw [show hB.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hnorm
    norm_num at hnorm
  set w : Fin M.rank → ℝ := Vᵀ *ᵥ v
  have hw_ne : w ≠ 0 := fun hw0 ↦ hv_ne <| by
    have : v = V *ᵥ w := by rw [Matrix.mulVec_mulVec, hV_sq, Matrix.one_mulVec]
    rw [this, hw0, Matrix.mulVec_zero]
  have hdiag_w : Matrix.diagonal (fun j ↦ (σ j / σ_max) ^ 2) *ᵥ w = lam • w := by
    calc Matrix.diagonal (fun j ↦ (σ j / σ_max) ^ 2) *ᵥ w
        = (Vᵀ * V) *ᵥ (Matrix.diagonal (fun j ↦ (σ j / σ_max) ^ 2) *ᵥ (Vᵀ *ᵥ v)) := by
          rw [hS.V_orth, Matrix.one_mulVec]
      _ = Vᵀ *ᵥ (B *ᵥ v) := by rw [hB_diag]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Vᵀ *ᵥ (lam • v) := by rw [hB.mulVec_eigenvectorBasis i]
      _ = lam • w := Matrix.mulVec_smul _ _ _
  obtain ⟨j, hj⟩ : ∃ j : Fin M.rank, w j ≠ 0 := Function.ne_iff.mp hw_ne
  have hlam_eq : lam = (σ j / σ_max) ^ 2 := by
    have hcomp := congrFun hdiag_w j
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hcomp
    exact (mul_right_cancel₀ hj hcomp).symm
  rw [Set.mem_Icc, hlam_eq]
  refine ⟨?_, ?_⟩
  · rw [inv_div]
    exact pow_le_pow_left₀ (div_nonneg hσ_min_pos.le hσ_max_pos.le)
      (div_le_div_of_nonneg_right (hS.sigma_antitone (Nat.le_sub_one_of_lt j.isLt))
        hσ_max_pos.le) 2
  · have hpow := pow_le_pow_left₀ (div_nonneg (hS.sigma_pos j).le hσ_max_pos.le)
      ((div_le_one hσ_max_pos).mpr (hS.sigma_antitone (Nat.zero_le _))) 2
    simpa only [one_pow] using hpow

/-- Product formula `(V * diagonal a * Vᵀ) * (V * diagonal b * Vᵀ) = V * diagonal (a * b) * Vᵀ`
when `Vᵀ * V = 1`. -/
private lemma v_diag_v_transpose_mul {q r : Type*} [Fintype q] [Fintype r] [DecidableEq r]
    {V : Matrix q r ℝ} (hV : Vᵀ * V = 1) (a b : r → ℝ) :
    (V * Matrix.diagonal a * Vᵀ) * (V * Matrix.diagonal b * Vᵀ) =
      V * Matrix.diagonal (fun i ↦ a i * b i) * Vᵀ := by
  calc (V * Matrix.diagonal a * Vᵀ) * (V * Matrix.diagonal b * Vᵀ)
      = V * Matrix.diagonal a * (Vᵀ * V) * Matrix.diagonal b * Vᵀ := by simp only [Matrix.mul_assoc]
    _ = V * (Matrix.diagonal a * Matrix.diagonal b) * Vᵀ := by
        rw [hV, Matrix.mul_one, Matrix.mul_assoc]; simp only [Matrix.mul_assoc]
    _ = V * Matrix.diagonal (fun i ↦ a i * b i) * Vᵀ := by rw [Matrix.diagonal_mul_diagonal]

private lemma pi_norm_antitone_nonneg {k : ℕ} (hk : 0 < k) {f : Fin k → ℝ}
    (hf_nn : ∀ i, 0 ≤ f i) (hf_anti : Antitone f) : ‖f‖ = f ⟨0, hk⟩ := by
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (hf_nn _)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn _)]
    exact hf_anti (Nat.zero_le _)
  · have hle := norm_le_pi_norm f ⟨0, hk⟩
    rwa [Real.norm_eq_abs, abs_of_nonneg (hf_nn _)] at hle

/-- Condition-number squaring for the Gram matrix `Mᵀ * M` in the full-column-rank regime:
$\kappa_2(M^T M) = \kappa_2(M)^2$. -/
theorem cond_transpose_mul_self_eq_sq {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    [DecidableEq q] {M : Matrix p q ℝ} {U : Matrix p (Fin M.rank) ℝ}
    {V : Matrix q (Fin M.rank) ℝ} {σ : Fin M.rank → ℝ} (hS : IsThinSVD M U V σ)
    (hr : 0 < M.rank) (hfull : M.rank = Fintype.card q) :
    Matrix.l2OpNorm (Mᵀ * M) * Matrix.l2OpNorm (Mᵀ * M).pinv =
      (Matrix.l2OpNorm M * Matrix.l2OpNorm M.pinv) ^ 2 := by
  let last : Fin M.rank := ⟨M.rank - 1, Nat.sub_lt hr Nat.one_pos⟩
  have hV_sq : V * Vᵀ = 1 := right_orth_of_rank_eq_card hS hfull
  have hpinv_gram : (Mᵀ * M).pinv = V * Matrix.diagonal (fun i ↦ (σ i ^ 2)⁻¹) * Vᵀ := by
    symm
    rw [Matrix.eq_pinv_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
    set G : Matrix q q ℝ := V * Matrix.diagonal (fun i ↦ (σ i ^ 2)⁻¹) * Vᵀ
    have hAG : (Mᵀ * M) * G = 1 := by
      rw [hS.transpose_mul_self_eq, v_diag_v_transpose_mul hS.V_orth]
      have h1 : (fun i ↦ σ i ^ 2 * (σ i ^ 2)⁻¹) = fun _ ↦ (1 : ℝ) :=
        funext fun i ↦ mul_inv_cancel₀ (pow_ne_zero 2 (hS.sigma_pos i).ne')
      rw [h1, Matrix.diagonal_one, Matrix.mul_one, hV_sq]
    have hGA : G * (Mᵀ * M) = 1 := by
      rw [hS.transpose_mul_self_eq, v_diag_v_transpose_mul hS.V_orth]
      have h1 : (fun i ↦ (σ i ^ 2)⁻¹ * σ i ^ 2) = fun _ ↦ (1 : ℝ) :=
        funext fun i ↦ inv_mul_cancel₀ (pow_ne_zero 2 (hS.sigma_pos i).ne')
      rw [h1, Matrix.diagonal_one, Matrix.mul_one, hV_sq]
    exact ⟨by rw [hAG, Matrix.one_mul], by rw [hGA, Matrix.one_mul],
      by rw [hAG]; exact Matrix.isHermitian_one, by rw [hGA]; exact Matrix.isHermitian_one⟩
  have hnorm_gram : Matrix.l2OpNorm (Mᵀ * M) = σ ⟨0, hr⟩ ^ 2 := by
    rw [hS.transpose_mul_self_eq, hS.l2OpNorm_V_mul_diag_mul_V_transpose]
    exact pi_norm_antitone_nonneg hr (fun _ ↦ sq_nonneg _) fun i j hij ↦
      pow_le_pow_left₀ (hS.sigma_pos j).le (hS.sigma_antitone hij) 2
  have hnorm_gram_pinv : Matrix.l2OpNorm (Mᵀ * M).pinv = (σ last ^ 2)⁻¹ := by
    rw [hpinv_gram, hS.l2OpNorm_V_mul_diag_mul_V_transpose]
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (sq_nonneg _))).mpr fun i ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
      exact inv_anti₀ (sq_pos_of_pos (hS.sigma_pos last)) (pow_le_pow_left₀
        (hS.sigma_pos last).le (hS.sigma_antitone (Nat.le_sub_one_of_lt i.isLt)) 2)
    · have hle := norm_le_pi_norm (fun i ↦ (σ i ^ 2)⁻¹) last
      rwa [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))] at hle
  rw [hnorm_gram, hnorm_gram_pinv, hS.l2OpNorm_eq hr, hS.l2OpNorm_pinv_eq hr, mul_pow, inv_pow]

end GramCondition

/-! ### 3. Truncated Neumann inverse polynomial baseline (Example 6.4) -/

section NeumannBaseline

/-- Degree-`d` truncated Neumann inverse polynomial
$p_d^{\mathrm{Neu}}(t) = \sum_{\ell=0}^d (1 - t)^\ell$. -/
noncomputable def neumannInvPoly (d : ℕ) : Polynomial ℝ :=
  ∑ l ∈ Finset.range (d + 1), (1 - Polynomial.X) ^ l

/-- Definitional expansion of `neumannInvPoly`. -/
theorem neumannInvPoly_def (d : ℕ) :
    neumannInvPoly d = ∑ l ∈ Finset.range (d + 1), (1 - Polynomial.X) ^ l := by rfl

/-- Degree bound `(neumannInvPoly d).natDegree ≤ d`. -/
theorem natDegree_neumannInvPoly_le (d : ℕ) : (neumannInvPoly d).natDegree ≤ d := by
  rw [neumannInvPoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l hl ↦ ?_
  have hl_le : l ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have h1X : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  exact (Polynomial.natDegree_pow_le).trans ((Nat.mul_le_mul_left l h1X).trans (by omega))

/-- Exact residual factorization `1 - X * neumannInvPoly d = (1 - X) ^ (d + 1)`. -/
theorem one_sub_X_mul_neumannInvPoly (d : ℕ) :
    1 - Polynomial.X * neumannInvPoly d = (1 - Polynomial.X) ^ (d + 1) := by
  induction d with
  | zero => rw [neumannInvPoly_def]; simp
  | succ d ih =>
    rw [neumannInvPoly_def, Finset.sum_range_succ, mul_add]
    rw [neumannInvPoly_def] at ih
    linear_combination ih

/-- Uniform residual bound for the truncated Neumann inverse polynomial on `[a, 1]`
(`0 < a < 1`): `|1 - t * (neumannInvPoly d).eval t| ≤ (1 - a) ^ (d + 1)`. -/
theorem abs_one_sub_mul_neumannInvPoly_le (d : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {t : ℝ} (ht : t ∈ Set.Icc a 1) :
    |1 - t * (neumannInvPoly d).eval t| ≤ (1 - a) ^ (d + 1) := by
  have : 0 < t := lt_of_lt_of_le ha0 ht.1
  have : 0 < 1 - a := sub_pos.mpr ha1
  have hres : 1 - t * (neumannInvPoly d).eval t = (1 - t) ^ (d + 1) := by
    have h := congrArg (Polynomial.eval t) (one_sub_X_mul_neumannInvPoly d)
    simpa only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_pow] using h
  rw [hres, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _)]
  exact pow_le_pow_left₀ (sub_nonneg.mpr ht.2) (sub_le_sub_left ht.1 1) (d + 1)

end NeumannBaseline

end Papers.arxiv_2607_29270
