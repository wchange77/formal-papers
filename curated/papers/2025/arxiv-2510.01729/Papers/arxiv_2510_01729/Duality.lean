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

public import Papers.arxiv_2510_01729.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Primal-Dual Formulations and Product / Logarithm Helpers for $\ell_p$ IRLS

This module proves weak and strong duality for both unregularized $\ell_{2p}$ regression and the
regularized $\ell_{2p} + \ell_2$ subproblem of Ene–Nguyen–Vladu (`arXiv:2510.01729v1`), together
with the concave product lower bound (Lemma F.1) and base-2 logarithm /
Bernoulli estimates.

## Main declarations

- **Primal-dual formulations**: `weak_duality_lp`, `strong_duality_lp`, `weak_duality_reg_lp`,
  `strong_duality_reg_lp`.
- **Product lower bound and Bernoulli/base-2 log helpers**: `prod_lb_formal`, `log₂`, `log₂_def`,
  `one_le_log₂`, `rpow_inv_le_two_of_log₂_le`, `half_le_one_sub_inv_two_mul_rpow`.

## Source correspondence

- `low-precision.tex`, `high-precision.tex`, and `omitted-proofs.tex` (`arXiv:2510.01729v1`):
  - `low-precision.tex:113-116`: `weak_duality_lp`, `strong_duality_lp`.
  - `high-precision.tex:167-169`: `weak_duality_reg_lp`, `strong_duality_reg_lp`.
  - `omitted-proofs.tex:519`: `rpow_inv_le_two_of_log₂_le`.
  - `omitted-proofs.tex:619, 662`: `half_le_one_sub_inv_two_mul_rpow`.
  - `omitted-proofs.tex:811-837` (Lemma F.1): `prod_lb_formal`.
-/

public section

namespace Papers.arxiv_2510_01729

open Filter Finset Real Set Topology
open scoped BigOperators Matrix

/-! ### 1. Primal-Dual Formulations (`low-precision.tex` and `high-precision.tex`) -/

section PrimalDual

variable {d n : ℕ}

/-- Weak duality for unregularized `ℓ_{2p}` regression (`low-precision.tex:114`):
for `1 < p`, `q = p / (p - 1)`, `0 ≤ r`, and `r ≠ 0`,
`E(r) / ‖r‖_q ≤ min_{Ax=b} ‖x‖_{2p} ^ 2`. -/
theorem weak_duality_lp {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {p : ℝ} (hp : 1 < p) {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) (hr_ne : r ≠ 0)
    (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b) :
    energy A b r / lpNormVec (p / (p - 1)) r ≤ lpMinVal A b (2 * p) ^ 2 := by
  have hp0 : 0 < p := by linarith
  have h2p : 0 < 2 * p := by positivity
  have hq_pos : 0 < lpNormVec (p / (p - 1)) r := (lpNormVec_pos_iff _ r).mpr hr_ne
  obtain ⟨xStar, hxStar_feas, _, hxStar_val⟩ := exists_isMinOn_lpNormVec h2p hb
  rw [← hxStar_val, div_le_iff₀ hq_pos]
  have he : energy A b r ≤ r ⬝ᵥ vecSq xStar := by
    simpa only [dotProduct, vecSq_apply] using energy_le_of_mulVec_eq hr hxStar_feas
  have hhold := dotProduct_le_lpNormVec_mul (p := p) hp (vecSq xStar) r
  have hmul : lpNormVec p (vecSq xStar) * lpNormVec (p / (p - 1)) r =
      lpNormVec (2 * p) xStar ^ 2 * lpNormVec (p / (p - 1)) r := by
    rw [lpNormVec_sq_eq hp0]
  have hdot : r ⬝ᵥ vecSq xStar = vecSq xStar ⬝ᵥ r := dotProduct_comm r (vecSq xStar)
  linarith [he, hhold, hmul, hdot]

private lemma deriv_abs_rpow_eq {p : ℝ} (hp : 2 ≤ p) (a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ p) (p * |a| ^ (p - 2) * a) a := by
  rcases lt_trichotomy a 0 with hneg | rfl | hpos
  · have hfg : (fun t : ℝ ↦ |t| ^ p) =ᶠ[𝓝 a] (fun t : ℝ ↦ (-t) ^ p) := by
      filter_upwards [eventually_lt_nhds hneg] with t ht
      rw [abs_of_neg ht]
    have hderiv : HasDerivAt (fun t : ℝ ↦ (-t) ^ p) (p * (-a) ^ (p - 1) * (-1)) a := by
      have h1 := ((hasDerivAt_id a).neg).rpow_const (p := p) (Or.inl (neg_pos.mpr hneg).ne')
      simpa [id] using h1
    refine hderiv.congr_of_eventuallyEq hfg |>.congr_deriv ?_
    rw [abs_of_neg hneg]
    have hpos_neg : 0 < -a := neg_pos.mpr hneg
    have hsub : p - 1 = (p - 2) + 1 := by ring
    rw [hsub, Real.rpow_add hpos_neg, Real.rpow_one]
    ring
  · have hzero_o : (fun t : ℝ ↦ |0 + t| ^ p - |0| ^ p - t • (0 : ℝ)) =o[𝓝 0] id := by
      have hp_ne : p ≠ 0 := by linarith
      simp only [zero_add, abs_zero, Real.zero_rpow hp_ne, smul_zero, sub_zero]
      refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min one_pos hc)] with t ht
      simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, id_eq] at ht ⊢
      have ht1 : |t| < 1 := ht.trans_le (min_le_left _ _)
      have htc : |t| < c := ht.trans_le (min_le_right _ _)
      rw [abs_of_nonneg (rpow_nonneg (abs_nonneg t) _)]
      rcases eq_or_lt_of_le (abs_nonneg t) with ht0 | ht_pos
      · have h0 : t = 0 := abs_eq_zero.mp ht0.symm
        simp [h0, hp_ne]
      · have h1 : |t| ^ p ≤ |t| ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge ht_pos ht1.le hp
        have h2 : |t| ^ (2 : ℝ) = |t| * |t| := by rw [Real.rpow_two, sq]
        calc |t| ^ p ≤ |t| * |t| := h1.trans_eq h2
          _ ≤ c * |t| := mul_le_mul_of_nonneg_right htc.le (abs_nonneg t)
    simpa [mul_zero] using (hasDerivAt_iff_isLittleO_nhds_zero.mpr hzero_o)
  · have hfg : (fun t : ℝ ↦ |t| ^ p) =ᶠ[𝓝 a] (fun t : ℝ ↦ t ^ p) := by
      filter_upwards [eventually_gt_nhds hpos] with t ht
      rw [abs_of_pos ht]
    have hderiv : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * a ^ (p - 1)) a := by
      simpa using (hasDerivAt_id a).rpow_const (Or.inl hpos.ne')
    refine hderiv.congr_of_eventuallyEq hfg |>.congr_deriv ?_
    rw [abs_of_pos hpos]
    have hsub : p - 1 = (p - 2) + 1 := by ring
    rw [hsub, Real.rpow_add hpos, Real.rpow_one]
    ring

private lemma kkt_orthogonality_of_isMinOn {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {p : ℝ} (hp : 1 < p) {θ : Fin n → ℝ} {xStar : Fin n → ℝ}
    (hxStar : ∀ x : Fin n → ℝ, A *ᵥ x = b →
      lpNormVec p (vecSq xStar) + θ ⬝ᵥ vecSq xStar ≤ lpNormVec p (vecSq x) + θ ⬝ᵥ vecSq x)
    (hxStar_feas : A *ᵥ xStar = b) (hxStar_ne : xStar ≠ 0) :
    ∀ h : Fin n → ℝ, A *ᵥ h = 0 →
      ∑ i : Fin n, (lpNormVec (2 * p) xStar ^ (2 - 2 * p) *
        |xStar i| ^ (2 * p - 2) + θ i) * xStar i * h i = 0 := by
  have hp0 : 0 < p := by linarith
  have h2p_ge : 2 ≤ 2 * p := by linarith
  have hS_pos : 0 < ∑ i : Fin n, |xStar i| ^ (2 * p) := by
    rw [← lpNormVec_rpow_eq_sum (by positivity)]
    exact Real.rpow_pos_of_pos ((lpNormVec_pos_iff _ xStar).mpr hxStar_ne) _
  intro h hh
  let Φ : ℝ → ℝ := fun t ↦
    (∑ i : Fin n, |xStar i + t * h i| ^ (2 * p)) ^ (1 / p) +
      ∑ i : Fin n, θ i * (xStar i + t * h i) ^ 2
  have hmin0 : IsLocalMin Φ 0 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hfeas : A *ᵥ (xStar + t • h) = b := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hh, smul_zero, add_zero, hxStar_feas]
    have hle := hxStar (xStar + t • h) hfeas
    rw [← lpNormVec_sq_eq hp0, ← lpNormVec_sq_eq hp0] at hle
    have heq_t : ∀ u : Fin n → ℝ, lpNormVec (2 * p) u ^ 2 + θ ⬝ᵥ vecSq u =
        (∑ i : Fin n, |u i| ^ (2 * p)) ^ (1 / p) + ∑ i : Fin n, θ i * u i ^ 2 := by
      intro u
      rw [lpNormVec_eq_sum (by positivity), ← Real.rpow_two,
        ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ rpow_nonneg (abs_nonneg _) _)]
      simp only [dotProduct, vecSq_apply, mul_comm, one_div]
      congr 2
      field_simp [hp0.ne']
    rw [heq_t xStar, heq_t (xStar + t • h)] at hle
    simpa only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero] using hle
  have hsum_deriv : HasDerivAt (fun t : ℝ ↦ ∑ i : Fin n, |xStar i + t * h i| ^ (2 * p))
      (∑ i : Fin n, (2 * p) * |xStar i| ^ (2 * p - 2) * xStar i * h i) 0 := by
    have hterm : ∀ i : Fin n, HasDerivAt (fun t : ℝ ↦ |xStar i + t * h i| ^ (2 * p))
        ((2 * p) * |xStar i| ^ (2 * p - 2) * xStar i * h i) 0 := by
      intro i
      have haff : HasDerivAt (fun t : ℝ ↦ xStar i + t * h i) (h i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h i)).const_add (xStar i)
      have houter : HasDerivAt (fun t : ℝ ↦ |t| ^ (2 * p))
          (2 * p * |xStar i| ^ (2 * p - 2) * xStar i) (xStar i + 0 * h i) := by
        simpa only [zero_mul, add_zero] using deriv_abs_rpow_eq h2p_ge (xStar i)
      have hcomp := houter.comp (0 : ℝ) haff
      exact hcomp.congr_deriv (by ring)
    exact HasDerivAt.fun_sum fun i _ ↦ hterm i
  have hrpow_deriv : HasDerivAt
      (fun t : ℝ ↦ (∑ i : Fin n, |xStar i + t * h i| ^ (2 * p)) ^ (1 / p))
      ((1 / p) * (∑ i : Fin n, |xStar i| ^ (2 * p)) ^ (1 / p - 1) *
        ∑ i : Fin n, (2 * p) * |xStar i| ^ (2 * p - 2) * xStar i * h i) 0 := by
    have h0_pos : (∑ i : Fin n, |xStar i + 0 * h i| ^ (2 * p)) ≠ 0 := by
      simpa only [zero_mul, add_zero] using hS_pos.ne'
    exact (hsum_deriv.rpow_const (Or.inl h0_pos)).congr_deriv (by
      simp only [zero_mul, add_zero]
      ring)
  have hθ_deriv : HasDerivAt (fun t : ℝ ↦ ∑ i : Fin n, θ i * (xStar i + t * h i) ^ 2)
      (∑ i : Fin n, 2 * θ i * xStar i * h i) 0 := by
    have htermθ : ∀ i : Fin n, HasDerivAt (fun t : ℝ ↦ θ i * (xStar i + t * h i) ^ 2)
        (2 * θ i * xStar i * h i) 0 := by
      intro i
      have haff : HasDerivAt (fun t : ℝ ↦ xStar i + t * h i) (h i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h i)).const_add (xStar i)
      have hsq : HasDerivAt (fun t : ℝ ↦ (xStar i + t * h i) ^ 2) (2 * xStar i * h i) 0 := by
        refine (haff.pow 2).congr_deriv ?_
        simp only [zero_mul, add_zero, Nat.cast_ofNat]
        ring
      exact (hsq.const_mul (θ i)).congr_deriv (by ring)
    exact HasDerivAt.fun_sum fun i _ ↦ htermθ i
  have hΦ_deriv : HasDerivAt Φ
      ((1 / p) * (∑ i : Fin n, |xStar i| ^ (2 * p)) ^ (1 / p - 1) *
        (∑ i : Fin n, (2 * p) * |xStar i| ^ (2 * p - 2) * xStar i * h i) +
        ∑ i : Fin n, 2 * θ i * xStar i * h i) 0 :=
    hrpow_deriv.fun_add hθ_deriv
  have hzero := IsLocalMin.hasDerivAt_eq_zero hmin0 hΦ_deriv
  have hcoeff : (1 / p) * (∑ i : Fin n, |xStar i| ^ (2 * p)) ^ (1 / p - 1) * (2 * p) =
      2 * lpNormVec (2 * p) xStar ^ (2 - 2 * p) := by
    rw [← lpNormVec_rpow_eq_sum (by positivity) xStar,
      ← Real.rpow_mul (lpNormVec_nonneg (2 * p) xStar)]
    have hexp : 2 * p * (1 / p - 1) = 2 - 2 * p := by field_simp [hp0.ne']
    rw [hexp]
    field_simp [hp0.ne']
  have hsim : (1 / p) * (∑ i : Fin n, |xStar i| ^ (2 * p)) ^ (1 / p - 1) *
      ∑ i : Fin n, (2 * p) * |xStar i| ^ (2 * p - 2) * xStar i * h i =
      2 * ∑ i : Fin n, (lpNormVec (2 * p) xStar ^ (2 - 2 * p) *
        |xStar i| ^ (2 * p - 2)) * xStar i * h i := by
    have hfactor : ∑ i : Fin n, (2 * p) * |xStar i| ^ (2 * p - 2) * xStar i * h i =
        (2 * p) * ∑ i : Fin n, |xStar i| ^ (2 * p - 2) * xStar i * h i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hfactor, ← mul_assoc, hcoeff, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsim] at hzero
  have h2 : 2 * ∑ i : Fin n, (lpNormVec (2 * p) xStar ^ (2 - 2 * p) *
      |xStar i| ^ (2 * p - 2) + θ i) * xStar i * h i = 0 := by
    calc 2 * ∑ i : Fin n, (lpNormVec (2 * p) xStar ^ (2 - 2 * p) *
            |xStar i| ^ (2 * p - 2) + θ i) * xStar i * h i
        = (2 * ∑ i : Fin n, (lpNormVec (2 * p) xStar ^ (2 - 2 * p) *
            |xStar i| ^ (2 * p - 2)) * xStar i * h i) +
            ∑ i : Fin n, 2 * θ i * xStar i * h i := by
          rw [Finset.mul_sum]
          conv_rhs => rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = 0 := hzero
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Strong duality for unregularized `ℓ_{2p}` regression (`low-precision.tex:114`):
for `1 < p`, `q = p / (p - 1)`, `∃ x, A *ᵥ x = b`, there exists `r ≥ 0` with `‖r‖_q ≤ 1`
such that `E(r) = min_{Ax=b} ‖x‖_{2p} ^ 2`. -/
theorem strong_duality_lp {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {p : ℝ} (hp : 1 < p) (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b) :
    ∃ r : Fin n → ℝ, (∀ i, 0 ≤ r i) ∧ lpNormVec (p / (p - 1)) r ≤ 1 ∧
      energy A b r = lpMinVal A b (2 * p) ^ 2 := by
  have hp0 : 0 < p := by linarith
  obtain ⟨xStar, hxStar_feas, hxStar_min, hxStar_val⟩ :=
    exists_isMinOn_lpNormVec (p := 2 * p) (by positivity) hb
  rcases eq_or_ne xStar 0 with rfl | hx_ne
  · refine ⟨0, fun _ ↦ le_rfl, by simp, ?_⟩
    rw [energy_zero_weights, ← hxStar_val, lpNormVec_zero]
    norm_num
  · let q := p / (p - 1)
    have hq_pos : 0 < q := div_pos hp0 (by linarith)
    let normX := lpNormVec (2 * p) xStar
    have hnormX_pos : 0 < normX := (lpNormVec_pos_iff (2 * p) xStar).mpr hx_ne
    let r : Fin n → ℝ := fun i ↦ normX ^ (2 - 2 * p) * |xStar i| ^ (2 * p - 2)
    have hr_nonneg : ∀ i, 0 ≤ r i := fun i ↦
      mul_nonneg (rpow_nonneg hnormX_pos.le _) (rpow_nonneg (abs_nonneg _) _)
    have hr_q : lpNormVec q r = 1 := by
      rw [lpNormVec_eq_sum hq_pos]
      have hq_exp : q * (2 * p - 2) = 2 * p := by
        have hp1 : p - 1 ≠ 0 := by linarith
        simp only [q]
        field_simp [hp1]
      have hq_norm : q * (2 - 2 * p) = -(2 * p) := by
        have hp1 : p - 1 ≠ 0 := by linarith
        simp only [q]
        field_simp [hp1]
        ring
      have hsum : ∑ i : Fin n, |r i| ^ q = 1 := by
        have hterm : ∀ i : Fin n, |r i| ^ q = normX ^ (-(2 * p)) * |xStar i| ^ (2 * p) := by
          intro i
          rw [abs_of_nonneg (hr_nonneg i), Real.mul_rpow (rpow_nonneg hnormX_pos.le _)
            (rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul hnormX_pos.le,
            ← Real.rpow_mul (abs_nonneg _), mul_comm (2 - 2 * p) q, mul_comm (2 * p - 2) q,
            hq_norm, hq_exp]
        rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum,
          ← lpNormVec_rpow_eq_sum (p := 2 * p) (by positivity) xStar]
        change normX ^ (-(2 * p)) * normX ^ (2 * p) = 1
        rw [← Real.rpow_add hnormX_pos, neg_add_cancel, Real.rpow_zero]
      rw [hsum, Real.one_rpow]
    have hx_min_obj : ∀ x : Fin n → ℝ, A *ᵥ x = b →
        lpNormVec p (vecSq xStar) + (0 : Fin n → ℝ) ⬝ᵥ vecSq xStar ≤
          lpNormVec p (vecSq x) + (0 : Fin n → ℝ) ⬝ᵥ vecSq x := by
      intro x hx
      simp only [zero_dotProduct, add_zero, ← lpNormVec_sq_eq hp0]
      exact pow_le_pow_left₀ (lpNormVec_nonneg _ _) (hxStar_min x hx) 2
    have hkkt := kkt_orthogonality_of_isMinOn hp hx_min_obj hxStar_feas hx_ne
    have henergy_eq : energy A b r = ∑ i : Fin n, r i * xStar i ^ 2 := by
      refine le_antisymm (energy_le_of_mulVec_eq hr_nonneg hxStar_feas) ?_
      rw [energy_def, Matrix.weightedMinEnergy_def]
      refine le_csInf ⟨_, xStar, hxStar_feas, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      have hdiff : A *ᵥ (x - xStar) = 0 := by rw [Matrix.mulVec_sub, hx, hxStar_feas, sub_self]
      have horth := hkkt (x - xStar) hdiff
      have hsq_expand : ∑ i : Fin n, r i * x i ^ 2 =
          (∑ i : Fin n, r i * xStar i ^ 2) +
            2 * ∑ i : Fin n, r i * xStar i * (x i - xStar i) +
            ∑ i : Fin n, r i * (x i - xStar i) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have horth_zero : ∑ i : Fin n, r i * xStar i * (x i - xStar i) = 0 := by
        simpa [r] using horth
      have hquad_nonneg : 0 ≤ ∑ i : Fin n, r i * (x i - xStar i) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hr_nonneg i) (sq_nonneg _)
      linarith
    have heval : ∑ i : Fin n, r i * xStar i ^ 2 = normX ^ 2 := by
      have hterm : ∀ i : Fin n, r i * xStar i ^ 2 = normX ^ (2 - 2 * p) * |xStar i| ^ (2 * p) := by
        intro i
        rcases eq_or_ne (xStar i) 0 with h0 | hne
        · simp [r, h0, (by linarith : 2 * p ≠ 0)]
        · rw [← sq_abs (xStar i), ← Real.rpow_two]
          dsimp [r]
          rw [mul_assoc, ← Real.rpow_add (abs_pos.mpr hne)]
          congr 2
          ring
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum,
        ← lpNormVec_rpow_eq_sum (p := 2 * p) (by positivity) xStar]
      change normX ^ (2 - 2 * p) * normX ^ (2 * p) = normX ^ 2
      have h2 : (2 - 2 * p) + 2 * p = 2 := by ring
      rw [← Real.rpow_add hnormX_pos, h2, Real.rpow_two]
    have hval_sq : normX ^ 2 = lpMinVal A b (2 * p) ^ 2 := by
      dsimp only [normX]
      rw [hxStar_val]
    exact ⟨r, hr_nonneg, hr_q.le, henergy_eq.trans (heval.trans hval_sq)⟩

/-- Weak duality for regularized `ℓ_{2p} + ℓ₂` regression (`high-precision.tex:168`):
for `1 ≤ p`, `0 ≤ r`, `0 ≤ θ`, and `‖r‖_q ≤ 1` (with `q = ⊤` when `p = 1`),
`E(r + θ) ≤ min_{Ax=b} (‖x^2‖_p + ⟨θ, x^2⟩)`. -/
theorem weak_duality_reg_lp {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {p : ℝ} (hp : 1 ≤ p) {r θ : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) (hθ : ∀ i, 0 ≤ θ i)
    (hr_norm : if p = 1 then lpInfNormVec r ≤ 1 else lpNormVec (p / (p - 1)) r ≤ 1)
    (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b) :
    energy A b (r + θ) ≤ regLpMinVal A b p θ := by
  have hp0 : 0 < p := by linarith
  obtain ⟨xStar, hxStar_feas, _, hxStar_val⟩ := exists_isMinOn_regLpObj hp0 hθ hb
  rw [← hxStar_val, regLpObj_def]
  have he : energy A b (r + θ) ≤ (r + θ) ⬝ᵥ vecSq xStar := by
    refine (energy_le_of_mulVec_eq (fun i ↦ add_nonneg (hr i) (hθ i)) hxStar_feas).trans_eq ?_
    simp only [dotProduct, Pi.add_apply, vecSq_apply]
  have hsplit : (r + θ) ⬝ᵥ vecSq xStar = vecSq xStar ⬝ᵥ r + θ ⬝ᵥ vecSq xStar := by
    rw [add_dotProduct, dotProduct_comm r (vecSq xStar)]
  have hhold : vecSq xStar ⬝ᵥ r ≤ lpNormVec p (vecSq xStar) := by
    split_ifs at hr_norm with hp1
    · subst hp1
      have h := dotProduct_le_lpNormVec_one_mul_inf (vecSq xStar) r
      exact h.trans (mul_le_of_le_one_right (lpNormVec_nonneg 1 _) hr_norm)
    · have hp_gt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
      have h := dotProduct_le_lpNormVec_mul hp_gt (vecSq xStar) r
      exact h.trans (mul_le_of_le_one_right (lpNormVec_nonneg p _) hr_norm)
  linarith [he, hsplit, hhold]

/-- Strong duality for regularized `ℓ_{2p} + ℓ₂` regression (`high-precision.tex:168`):
for `1 < p`, `0 ≤ θ`, `∃ x, A *ᵥ x = b`, there exists `r ≥ 0` with `‖r‖_q ≤ 1` such that
`E(r + θ) = min_{Ax=b} (‖x^2‖_p + ⟨θ, x^2⟩)`. -/
theorem strong_duality_reg_lp {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {p : ℝ} (hp : 1 < p) {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b) :
    ∃ r : Fin n → ℝ, (∀ i, 0 ≤ r i) ∧ lpNormVec (p / (p - 1)) r ≤ 1 ∧
      energy A b (r + θ) = regLpMinVal A b p θ := by
  have hp0 : 0 < p := by linarith
  obtain ⟨xStar, hxStar_feas, hxStar_min, hxStar_val⟩ := exists_isMinOn_regLpObj hp0 hθ hb
  rcases eq_or_ne xStar 0 with rfl | hx_ne
  · refine ⟨0, fun _ ↦ le_rfl, by simp, ?_⟩
    have hb0 : b = 0 := by simpa only [Matrix.mulVec_zero] using hxStar_feas.symm
    subst hb0
    have hsq0 : vecSq (0 : Fin n → ℝ) = 0 := by ext i; simp
    rw [zero_add, energy_zero_rhs _ hθ, ← hxStar_val, regLpObj_def, hsq0, lpNormVec_zero,
      dotProduct_zero, add_zero]
  · let q := p / (p - 1)
    have hq_pos : 0 < q := div_pos hp0 (by linarith)
    let normX := lpNormVec (2 * p) xStar
    have hnormX_pos : 0 < normX := (lpNormVec_pos_iff (2 * p) xStar).mpr hx_ne
    let r : Fin n → ℝ := fun i ↦ normX ^ (2 - 2 * p) * |xStar i| ^ (2 * p - 2)
    have hr_nonneg : ∀ i, 0 ≤ r i := fun i ↦
      mul_nonneg (rpow_nonneg hnormX_pos.le _) (rpow_nonneg (abs_nonneg _) _)
    have hr_q : lpNormVec q r = 1 := by
      rw [lpNormVec_eq_sum hq_pos]
      have hq_exp : q * (2 * p - 2) = 2 * p := by
        have hp1 : p - 1 ≠ 0 := by linarith
        simp only [q]
        field_simp [hp1]
      have hq_norm : q * (2 - 2 * p) = -(2 * p) := by
        have hp1 : p - 1 ≠ 0 := by linarith
        simp only [q]
        field_simp [hp1]
        ring
      have hsum : ∑ i : Fin n, |r i| ^ q = 1 := by
        have hterm : ∀ i : Fin n, |r i| ^ q = normX ^ (-(2 * p)) * |xStar i| ^ (2 * p) := by
          intro i
          rw [abs_of_nonneg (hr_nonneg i), Real.mul_rpow (rpow_nonneg hnormX_pos.le _)
            (rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul hnormX_pos.le,
            ← Real.rpow_mul (abs_nonneg _), mul_comm (2 - 2 * p) q, mul_comm (2 * p - 2) q,
            hq_norm, hq_exp]
        rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum,
          ← lpNormVec_rpow_eq_sum (p := 2 * p) (by positivity) xStar]
        change normX ^ (-(2 * p)) * normX ^ (2 * p) = 1
        rw [← Real.rpow_add hnormX_pos, neg_add_cancel, Real.rpow_zero]
      rw [hsum, Real.one_rpow]
    have hx_min_obj : ∀ x : Fin n → ℝ, A *ᵥ x = b →
        lpNormVec p (vecSq xStar) + θ ⬝ᵥ vecSq xStar ≤
          lpNormVec p (vecSq x) + θ ⬝ᵥ vecSq x :=
      fun x hx ↦ by simpa only [regLpObj_def] using hxStar_min x hx
    have hkkt := kkt_orthogonality_of_isMinOn hp hx_min_obj hxStar_feas hx_ne
    have henergy_eq : energy A b (r + θ) = ∑ i : Fin n, (r i + θ i) * xStar i ^ 2 := by
      refine le_antisymm ?_ ?_
      · refine (energy_le_of_mulVec_eq (fun i ↦ add_nonneg (hr_nonneg i) (hθ i))
          hxStar_feas).trans_eq ?_
        rfl
      rw [energy_def, Matrix.weightedMinEnergy_def]
      refine le_csInf ⟨_, xStar, hxStar_feas, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      simp only [Pi.add_apply]
      have hdiff : A *ᵥ (x - xStar) = 0 := by rw [Matrix.mulVec_sub, hx, hxStar_feas, sub_self]
      have horth := hkkt (x - xStar) hdiff
      have hsq_expand : ∑ i : Fin n, (r i + θ i) * x i ^ 2 =
          (∑ i : Fin n, (r i + θ i) * xStar i ^ 2) +
            2 * ∑ i : Fin n, (r i + θ i) * xStar i * (x i - xStar i) +
            ∑ i : Fin n, (r i + θ i) * (x i - xStar i) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have horth_zero : ∑ i : Fin n, (r i + θ i) * xStar i * (x i - xStar i) = 0 := by
        simpa [r] using horth
      have hquad_nonneg : 0 ≤ ∑ i : Fin n, (r i + θ i) * (x i - xStar i) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (add_nonneg (hr_nonneg i) (hθ i)) (sq_nonneg _)
      linarith
    have heval : ∑ i : Fin n, (r i + θ i) * xStar i ^ 2 = regLpObj p θ xStar := by
      have h1 : ∑ i : Fin n, r i * xStar i ^ 2 = normX ^ 2 := by
        have hterm : ∀ i : Fin n, r i * xStar i ^ 2 =
            normX ^ (2 - 2 * p) * |xStar i| ^ (2 * p) := by
          intro i
          rcases eq_or_ne (xStar i) 0 with h0 | hne
          · simp [r, h0, (by linarith : 2 * p ≠ 0)]
          · rw [← sq_abs (xStar i), ← Real.rpow_two]
            dsimp [r]
            rw [mul_assoc, ← Real.rpow_add (abs_pos.mpr hne)]
            congr 2
            ring
        rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum,
          ← lpNormVec_rpow_eq_sum (p := 2 * p) (by positivity) xStar]
        change normX ^ (2 - 2 * p) * normX ^ (2 * p) = normX ^ 2
        have h2 : (2 - 2 * p) + 2 * p = 2 := by ring
        rw [← Real.rpow_add hnormX_pos, h2, Real.rpow_two]
      rw [regLpObj_def, ← lpNormVec_sq_eq hp0, ← h1]
      simp only [dotProduct, vecSq_apply, add_mul, Finset.sum_add_distrib]
    exact ⟨r, hr_nonneg, hr_q.le, henergy_eq.trans (heval.trans hxStar_val)⟩

end PrimalDual

/-! ### 2. Lower Bound Lemma and Base-2 Logarithm / Bernoulli Helpers -/

section ProductAndLogHelpers

/-- Concave product lower bound (Lemma F.1, `omitted-proofs.tex:811-837`).
If `1 + ε ≤ β i ≤ S` for all `i ∈ s`, `0 ≤ ε`, `0 < r`, and `K ≤ ∑ i ∈ s, (β i) ^ (1 / r)`,
then `min (S ^ (K / S ^ (1 / r))) ((1 + ε) ^ (K / (1 + ε) ^ (1 / r))) ≤ ∏ i ∈ s, β i`.
(Holds for every `r > 0`, generalizing `r ≥ 2`.) -/
theorem prod_lb_formal {ι : Type*} (s : Finset ι) {β : ι → ℝ} {ε S K r : ℝ}
    (hε : 0 ≤ ε) (hS : 1 + ε ≤ S) (hr : 0 < r)
    (hβ : ∀ i ∈ s, 1 + ε ≤ β i ∧ β i ≤ S) (hK_nn : 0 ≤ K)
    (hK : K ≤ ∑ i ∈ s, β i ^ (1 / r)) :
    min (S ^ (K / S ^ (1 / r))) ((1 + ε) ^ (K / (1 + ε) ^ (1 / r))) ≤ ∏ i ∈ s, β i := by
  let a : ℝ := (1 + ε) ^ (1 / r)
  let b : ℝ := S ^ (1 / r)
  have h1ε_pos : 0 < 1 + ε := by linarith
  have hS_pos : 0 < S := lt_of_lt_of_le h1ε_pos hS
  have ha_pos : 0 < a := Real.rpow_pos_of_pos h1ε_pos _
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hS_pos _
  have hab : a ≤ b := Real.rpow_le_rpow h1ε_pos.le hS (one_div_pos.mpr hr).le
  have ha_ge : 1 ≤ a := Real.one_le_rpow (by linarith) (one_div_pos.mpr hr).le
  let m : ℝ := min (Real.log a / a) (Real.log b / b)
  have hm_nonneg : 0 ≤ m :=
    le_min (div_nonneg (Real.log_nonneg ha_ge) ha_pos.le)
      (div_nonneg (Real.log_nonneg (ha_ge.trans hab)) hb_pos.le)
  have hlog_item : ∀ i ∈ s, m * (β i ^ (1 / r)) ≤ Real.log (β i) / r := by
    intro i hi
    obtain ⟨hi_lo, hi_hi⟩ := hβ i hi
    let y : ℝ := β i ^ (1 / r)
    have hy_pos : 0 < y := Real.rpow_pos_of_pos (lt_of_lt_of_le h1ε_pos hi_lo) _
    have hy_lo : a ≤ y := Real.rpow_le_rpow h1ε_pos.le hi_lo (one_div_pos.mpr hr).le
    have hy_hi : y ≤ b := Real.rpow_le_rpow (lt_of_lt_of_le h1ε_pos hi_lo).le hi_hi
      (one_div_pos.mpr hr).le
    have hy_log : Real.log y = Real.log (β i) / r := by
      rw [show y = β i ^ (1 / r) from rfl, Real.log_rpow (lt_of_lt_of_le h1ε_pos hi_lo)]
      ring
    rw [← hy_log]
    rcases eq_or_lt_of_le hab with h_eq | h_lt
    · have hy_eq : β i ^ (1 / r) = a := le_antisymm (hy_hi.trans h_eq.symm.le) hy_lo
      dsimp only [y]
      rw [hy_eq]
      have hm_le : m ≤ Real.log a / a := min_le_left _ _
      exact (mul_le_mul_of_nonneg_right hm_le ha_pos.le).trans_eq
        (div_mul_cancel₀ _ ha_pos.ne')
    · let t : ℝ := (y - a) / (b - a)
      have hba : 0 < b - a := sub_pos.mpr h_lt
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy_lo) hba.le
      have ht1 : t ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right hy_hi a)
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      have hy_comb : (1 - t) * a + t * b = y := by
        dsimp [t]
        field_simp [hba.ne']
        ring
      have hconc := strictConcaveOn_log_Ioi.concaveOn.2 ha_pos hb_pos h1t ht0 (by ring)
      simp only [smul_eq_mul, hy_comb] at hconc
      have hma : m * ((1 - t) * a) ≤ (1 - t) * Real.log a := by
        have hm_le : m ≤ Real.log a / a := min_le_left _ _
        calc m * ((1 - t) * a) = (1 - t) * (m * a) := by ring
          _ ≤ (1 - t) * Real.log a := by
            refine mul_le_mul_of_nonneg_left ?_ h1t
            exact (mul_le_mul_of_nonneg_right hm_le ha_pos.le).trans_eq
              (div_mul_cancel₀ _ ha_pos.ne')
      have hmb : m * (t * b) ≤ t * Real.log b := by
        have hm_le : m ≤ Real.log b / b := min_le_right _ _
        calc m * (t * b) = t * (m * b) := by ring
          _ ≤ t * Real.log b := by
            refine mul_le_mul_of_nonneg_left ?_ ht0
            exact (mul_le_mul_of_nonneg_right hm_le hb_pos.le).trans_eq
              (div_mul_cancel₀ _ hb_pos.ne')
      calc m * y = m * ((1 - t) * a) + m * (t * b) := by rw [← hy_comb]; ring
        _ ≤ (1 - t) * Real.log a + t * Real.log b := add_le_add hma hmb
        _ ≤ Real.log y := hconc
  have hprod_pos : ∀ i ∈ s, β i ≠ 0 := fun i hi ↦ (lt_of_lt_of_le h1ε_pos (hβ i hi).1).ne'
  have hsum_log : r * m * K ≤ Real.log (∏ i ∈ s, β i) := by
    rw [Real.log_prod hprod_pos]
    calc r * m * K ≤ r * m * ∑ i ∈ s, β i ^ (1 / r) :=
          mul_le_mul_of_nonneg_left hK (mul_nonneg hr.le hm_nonneg)
      _ = r * ∑ i ∈ s, m * (β i ^ (1 / r)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ ≤ r * ∑ i ∈ s, Real.log (β i) / r :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hlog_item) hr.le
      _ = ∑ i ∈ s, Real.log (β i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          field_simp [hr.ne']
  have hexp_le : Real.exp (r * m * K) ≤ ∏ i ∈ s, β i := by
    have hpos_prod : 0 < ∏ i ∈ s, β i :=
      Finset.prod_pos fun i hi ↦ lt_of_lt_of_le h1ε_pos (hβ i hi).1
    rw [← Real.exp_log hpos_prod]
    exact Real.exp_le_exp.mpr hsum_log
  have hm_case : r * m * K = min (K / b * Real.log S) (K / a * Real.log (1 + ε)) := by
    have hlog_a : Real.log a = Real.log (1 + ε) / r := by
      rw [show a = (1 + ε) ^ (1 / r) from rfl, Real.log_rpow h1ε_pos]; ring
    have hlog_b : Real.log b = Real.log S / r := by
      rw [show b = S ^ (1 / r) from rfl, Real.log_rpow hS_pos]; ring
    have hmin_eq : r * m = min (Real.log S / b) (Real.log (1 + ε) / a) := by
      rw [mul_min_of_nonneg _ _ hr.le]
      have h1 : r * (Real.log a / a) = Real.log (1 + ε) / a := by
        rw [hlog_a]; field_simp [hr.ne']
      have h2 : r * (Real.log b / b) = Real.log S / b := by
        rw [hlog_b]; field_simp [hr.ne']
      rw [h1, h2, min_comm]
    rw [hmin_eq, min_mul_of_nonneg _ _ hK_nn]
    congr 1 <;> ring
  rw [hm_case] at hexp_le
  have hexp_min : min (Real.exp (K / b * Real.log S))
      (Real.exp (K / a * Real.log (1 + ε))) ≤ Real.exp (min (K / b * Real.log S)
        (K / a * Real.log (1 + ε))) := by
    rcases le_total (K / b * Real.log S) (K / a * Real.log (1 + ε)) with h | h
    · simp [min_eq_left h]
    · simp [min_eq_right h]
  have h1 : S ^ (K / b) = Real.exp (K / b * Real.log S) := by
    rw [Real.rpow_def_of_pos hS_pos, mul_comm]
  have h2 : (1 + ε) ^ (K / a) = Real.exp (K / a * Real.log (1 + ε)) := by
    rw [Real.rpow_def_of_pos h1ε_pos, mul_comm]
  rw [h1, h2]
  exact hexp_min.trans hexp_le

/-- Base-2 logarithm `Real.log x / Real.log 2` (`high-precision.tex`, `omitted-proofs.tex`). -/
noncomputable def log₂ (x : ℝ) : ℝ := Real.log x / Real.log 2

/-- Definitional formula for `log₂`. -/
theorem log₂_def (x : ℝ) : log₂ x = Real.log x / Real.log 2 := by rfl

/-- `log₂ n ≥ 1` for `2 ≤ n : ℕ`. -/
theorem one_le_log₂ {n : ℕ} (hn : 2 ≤ n) : 1 ≤ log₂ (n : ℝ) := by
  rw [log₂_def, one_le_div (Real.log_pos (by norm_num))]
  exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)

/-- For `1 ≤ n : ℕ` and `log₂ n ≤ q` (with `0 < q`), `n ^ (1 / q) ≤ 2`
(`omitted-proofs.tex:519`). -/
theorem rpow_inv_le_two_of_log₂_le {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 0 < q)
    (hlog : log₂ (n : ℝ) ≤ q) : (n : ℝ) ^ (1 / q) ≤ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← Real.exp_log hn_pos, ← Real.exp_mul, ← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  refine Real.exp_le_exp.mpr ?_
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.log (n : ℝ) ≤ q * Real.log 2 := by
    rwa [log₂_def, div_le_iff₀ hlog2_pos] at hlog
  calc Real.log (n : ℝ) * (1 / q) = Real.log (n : ℝ) / q := by ring
    _ ≤ Real.log 2 := (div_le_iff₀ hq).mpr (by linarith)

/-- Bernoulli bound `1 / 2 ≤ ((2 * q - 1) / (2 * q)) ^ q` and
`(2 * q / (2 * q - 1)) ^ q ≤ 2` for `1 ≤ q` (`omitted-proofs.tex:619, 662`). -/
theorem half_le_one_sub_inv_two_mul_rpow {q : ℝ} (hq : 1 ≤ q) :
    (1 / 2 : ℝ) ≤ ((2 * q - 1) / (2 * q)) ^ q ∧ (2 * q / (2 * q - 1)) ^ q ≤ 2 := by
  have hq0 : 0 < q := by linarith
  have h2q : 0 < 2 * q := by linarith
  have h2q1 : 0 < 2 * q - 1 := by linarith
  have h_eq : (2 * q - 1) / (2 * q) = 1 + (-(1 / (2 * q))) := by
    field_simp [h2q.ne']
    ring
  have h_ge_neg1 : -1 ≤ -(1 / (2 * q)) := by
    rw [neg_le_neg_iff]
    exact (div_le_one h2q).mpr (by linarith)
  have hbern := one_add_mul_self_le_rpow_one_add h_ge_neg1 hq
  have hrhs : 1 + q * (-(1 / (2 * q))) = 1 / 2 := by
    field_simp [hq0.ne']
    ring
  rw [← h_eq, hrhs] at hbern
  refine ⟨hbern, ?_⟩
  have hinv_base : 2 * q / (2 * q - 1) = ((2 * q - 1) / (2 * q))⁻¹ := by
    rw [inv_div]
  rw [hinv_base, Real.inv_rpow (div_nonneg h2q1.le h2q.le)]
  have hpos : 0 < ((2 * q - 1) / (2 * q)) ^ q := Real.rpow_pos_of_pos (div_pos h2q1 h2q) _
  exact (inv_le_iff_one_le_mul₀' hpos).mpr (by linarith)

end ProductAndLogHelpers

end Papers.arxiv_2510_01729
