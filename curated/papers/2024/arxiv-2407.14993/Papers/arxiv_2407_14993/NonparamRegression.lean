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

public import Papers.arxiv_2407_14993.DirDerivBump
public import Papers.arxiv_2407_14993.Kernels
public import Papers.arxiv_2407_14993.MasterTheorem

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Probability.Moments.Variance

/-!
# Classical Nonparametric Regression Lower Bounds

This module applies the abstract master theorem (`MasterTheorem.lean`) and directional-derivative
bump setup (`DirDerivBump.lean`) to classical nonparametric regression on `[0, R]^d`
(`arXiv:2407.14993v1`, Appendix B.3 `\label{sec:nonparamreg}`): given design locations
`x_1, …, x_n ∈ ℝ^d`, unknown `f⋆ ∈ Σ^{d → 1}(β; L_0, …, L_ℓ, L_β)`, and independent noise
observations `Y_i = f⋆(x_i) + ε_i`, we establish minimax tail lower bounds for estimating `D^s_v f⋆`
(`s < β`, `v ∈ 𝔻_d^s`) in pointwise, supremum, and normalized `L^p([0, R]^d)` losses, together
with Corollary B.10 and genuine-carrier counterexamples for two documented source discrepancies.

## Main declarations

- `regression_pointwise_lower_bound`, `regression_sup_lower_bound`, `regression_lp_lower_bound`:
  Theorem B.9 (i)–(iii) minimax lower bounds for directional derivative estimation.
- `regression_simple_lower_bound`: Corollary B.10 large-sample minimax lower bounds.
- `not_regression_pointwise_without_k_zero`, `not_regression_sup_of_printed_conds`:
  genuine-carrier counterexamples refuting omission of `k = 0` in `r_max` and the inverted
  noise/radius and `log(A_2 n)` exponents in Theorem B.9(ii).

## Formalization Notes

1. In Theorem B.9 (`sec_app_master.tex`, eq. (587)), `r_max` is written over `k ∈ ⟦1, ℓ⟧` instead
   of `k ∈ ⟦0, ℓ⟧` (whereas line 669 of the proof invokes Lemma A.8's `r_max` over `⟦0, ℓ⟧`).
   Omitting `k = 0` fails when `L_0` is small (`not_regression_pointwise_without_k_zero`).
2. In Theorem B.9(ii) (`sec_app_master.tex`, lines 614 and 624), line 614 inherits the inverted
   4th-power factor `C_noise^4 R^{4(2β+d)}` from Theorem B.6(ii) instead of
   `C_noise^{-4} R^{-4(2β+d)}`, and line 624 writes `n ≥ c_β C_cvrsc^2 L_β^4 R^{-2d}` (`n ≥ A_2^2`)
   instead of bounding `log(A_2 n) ∈ [(1/2) log n, 2 log n]` via
   `n ≥ c_{d,β} max(C_cvrsc L_β^2 R^{-d}, C_cvrsc^{-2} L_β^{-4} R^{2d})`
   (`not_regression_sup_of_printed_conds`).
-/

public section

namespace Papers.arxiv_2407_14993

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

/-! ### 1. Minimax regression lower bounds (Theorem B.9) -/

private lemma reg_pt_hthresh {d s n : ℕ} {β c_sup_min K₀ Lβ Cnoise Ccvrsc R : ℝ}
    {v : Fin s → EuclideanSpace ℝ (Fin d)} (hβ : 0 < β) (hK₀_one : 1 ≤ K₀)
    (hLβ : 0 < Lβ) (hCnoise : 0 < Cnoise) (hR : 0 < R) (hCcvrsc : 0 < Ccvrsc) (hn : 0 < n)
    (hsup_g : Lβ * c_sup_min ≤ supNorm (regBumpG β Lβ v))
    (hK₀_eq : K₀ = 2 * (2 : ℝ) ^ d * (regM0 β) ^ 2) :
    ((1 / 2 : ℝ) * c_sup_min * K₀⁻¹) * Lβ *
      (Cnoise * Ccvrsc * R ^ (-(d : ℝ)) * Lβ ^ 2) ^ (-((β - (s : ℝ)) / (2 * β + (d : ℝ)))) *
      (n : ℝ) ^ (-((β - (s : ℝ)) / (2 * β + (d : ℝ)))) ≤
      (1 / 2 : ℝ) * supNorm (regBumpG β Lβ v) *
        (2 * Cnoise * regAn d n β Ccvrsc Lβ R) ^ (-((β - (s : ℝ)) / (2 * β + (d : ℝ)))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hK₀_pos : 0 < K₀ := zero_lt_one.trans_le hK₀_one
  have := regM0_pos β
  rw [show 2 * Cnoise * regAn d n β Ccvrsc Lβ R =
      K₀ * (Cnoise * Ccvrsc * R ^ (-(d : ℝ)) * Lβ ^ 2) * (n : ℝ) by
      rw [regAn_def, hK₀_eq]; ring,
    Real.mul_rpow (by positivity) hn_pos.le]
  conv_rhs => rw [Real.mul_rpow (by positivity) (by positivity)]
  have hfull := mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left hsup_g (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (inv_le_rpow_neg_ratio (d := d) (s := s) hK₀_one hβ) (inv_nonneg.mpr hK₀_pos.le)
    (mul_nonneg (by norm_num) (supNorm_nonneg _))) (by positivity :
    0 ≤ (Cnoise * Ccvrsc * R ^ (-(d : ℝ)) * Lβ ^ 2) ^ (-((β - (s : ℝ)) / (2 * β + (d : ℝ)))) *
      (n : ℝ) ^ (-((β - (s : ℝ)) / (2 * β + (d : ℝ)))))
  calc _ = (1 / 2 : ℝ) * (Lβ * c_sup_min) * K₀⁻¹ *
        ((Cnoise * Ccvrsc * R ^ (-(d : ℝ)) * Lβ ^ 2) ^ (-((β - (s : ℝ)) / (2 * β + (d : ℝ)))) *
          (n : ℝ) ^ (-((β - (s : ℝ)) / (2 * β + (d : ℝ))))) := by ring
    _ ≤ _ := by convert hfull using 1; ring

/-- **Theorem B.9(i)**: minimax pointwise lower bound for
estimating the `s`-th directional derivative `D^s_v f⋆(x₀)` (`x₀ ∈ [0, R]^d`) from noisy regression
observations on `Σ^{d → 1}(β; L_0, …, L_ℓ, L_β)`, with `r_max` ranging over `k ∈ ⟦0, ℓ⟧`. -/
theorem regression_pointwise_lower_bound {β : ℝ} (hβ : 0 < β) :
    ∃ c_β : ℝ, 0 < c_β ∧ ∀ {d : ℕ}, 0 < d →
      ∃ c_rmax c_n c_rate : ℝ, 0 < c_rmax ∧ 0 < c_n ∧ 0 < c_rate ∧
        ∀ {s : ℕ}, (s : ℝ) < β → ∀ {n : ℕ}, 0 < n →
          ∀ {v : Fin s → EuclideanSpace ℝ (Fin d)}, v ∈ UnitDirections d s →
          ∀ {L : Fin (strictFloorNat β + 1) → ℝ}, (∀ k, 0 < L k) →
          ∀ {Lβ R Cnoise Ccvrsc : ℝ}, 0 < Lβ →
          ∀ {x : Fin n → EuclideanSpace ℝ (Fin d)}
            {P : Measure (EuclideanSpace ℝ (Fin 1))} [IsProbabilityMeasure P],
          HasNoiseKLBound P Cnoise → HasCoverScaled R x Ccvrsc →
          let C := c_rate * Lβ *
            (Cnoise * Ccvrsc * R ^ (-(d : ℝ)) * Lβ ^ 2) ^ (-((β - (s : ℝ)) / (2 * β + (d : ℝ))))
          let rmax := c_rmax * Finset.univ.inf' Finset.univ_nonempty
            (fun k : Fin (strictFloorNat β + 1) ↦ (L k / Lβ) ^ (1 / (β - (k.1 : ℝ))))
          c_β * Cnoise * Lβ ^ 2 ≤ (Ccvrsc * R ^ (-(d : ℝ)) * (n : ℝ)) ^ (2 * β / (d : ℝ)) →
          c_n * Cnoise⁻¹ * Ccvrsc⁻¹ * Lβ ^ (-2 : ℝ) *
              max (R ^ (-2 * β)) (R ^ (d : ℝ) * rmax ^ (-(2 * β + (d : ℝ)))) ≤ (n : ℝ) →
          ∀ x₀ ∈ scaledCube d R, (1 / 4 : ℝ) ≤ ⨅ gHat :
              (Fin n → EuclideanSpace ℝ (Fin 1)) →
                (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 1)),
            ⨆ f : holderClassScalar d β L Lβ, (obsLaw (regObs x f.1) P).real
              {y | ENNReal.ofReal (C * (n : ℝ) ^ (-((β - (s : ℝ)) / (2 * β + (d : ℝ))))) ≤
                pointwiseLoss x₀ (gHat y) (dirDerivVec v f.1)} := by
  refine ⟨2 * (2 : ℝ) ^ (-(2 * β)) * (regM0 β) ^ 2, by have := regM0_pos β; positivity,
    fun {d} hd ↦ ?_⟩
  obtain ⟨c_sup_min, hc_sup_pos, hc_sup_le⟩ := exists_uniform_supNorm_bumpProto_of_lt hd hβ
  let K₀ : ℝ := 2 * (2 : ℝ) ^ d * (regM0 β) ^ 2
  have hK₀_one : 1 ≤ K₀ := by
    dsimp [K₀]; nlinarith [one_le_regM0 β, show (1 : ℝ) ≤ (2 : ℝ) ^ d from one_le_pow₀ one_le_two]
  have hK₀_pos : 0 < K₀ := zero_lt_one.trans_le hK₀_one
  refine ⟨regCrmax β, (2 : ℝ) ^ (2 * β + (d : ℝ)) / K₀, (1 / 2 : ℝ) * c_sup_min * K₀⁻¹,
    regCrmax_pos β, by positivity, by positivity,
    fun {s} hs {n} hn {v} hv {L} hL {Lβ R Cnoise Ccvrsc} hLβ {x P} _ hNoise hCover
      hcond1 hcond2 x₀ hx₀ ↦ ?_⟩
  have hCnoise := hNoise.pos; have hR := hCover.R_pos; have hCcvrsc := hCover.Ccvrsc_pos
  have hr_lo : 2 * Cnoise * regAn d n β Ccvrsc Lβ R ≤
      (regRhoMinus d n R Ccvrsc) ^ (-(2 * β + (d : ℝ))) :=
    reg_hr_lo_helper hd hn zero_le_two (by simpa [mul_assoc] using hcond1) hCnoise hR hCcvrsc hLβ
  have hcond2' : (2 : ℝ) ^ (2 * β + (d : ℝ)) / K₀ * Cnoise⁻¹ * Ccvrsc⁻¹ * Lβ ^ (-2 : ℝ) *
      max (R ^ (-2 * β)) (R ^ (d : ℝ) * (regRmax β L Lβ) ^ (-(2 * β + (d : ℝ)))) ≤ (n : ℝ) :=
    hcond2
  have hr_hi : (regRhoPlus β R L Lβ) ^ (-(2 * β + (d : ℝ))) ≤
      2 * Cnoise * regAn d n β Ccvrsc Lβ R :=
    (rhoPlus_rpow_neg_gamma_le hβ hR (regRmax_pos hL hLβ)).trans
      ((reg_hr_hi_helper hK₀_pos (by positivity) hcond2' hCnoise hR hCcvrsc hLβ).trans_eq (by
        rw [regAn_def]; dsimp [K₀]; ring))
  have hsup_g : Lβ * c_sup_min ≤ supNorm (regBumpG β Lβ v) := by
    change Lβ * c_sup_min ≤ supNorm (Lβ • dirDerivVec v (bumpProto d β))
    rw [supNorm_const_smul, abs_of_pos hLβ]
    exact mul_le_mul_of_nonneg_left (hc_sup_le hs v hv) hLβ.le
  have hthresh := reg_pt_hthresh (d := d) (s := s) hβ hK₀_one hLβ hCnoise hR hCcvrsc hn hsup_g rfl
  have : Nonempty (holderClassScalar d β L Lβ) := ⟨⟨0, regZero_mem hβ hLβ hL⟩⟩
  exact minimax_mono_threshold (fun f : holderClassScalar d β L Lβ ↦ obsLaw (regObs x f.1) P)
    (fun gHat y f ↦ pointwiseLoss x₀ (gHat y) (dirDerivVec v f.1)) hthresh
    (reg_pt_master hd hn hβ hLβ hL v hNoise hCover hr_lo hr_hi hx₀)

private lemma reg_sup_log_bounds {d n : ℕ} {β R Ccvrsc Lβ c₄ : ℝ} (hc₄_one : 1 ≤ c₄)
    (hc₄_eq : c₄ = (2 : ℝ) ^ d * (regM0 β) ^ 2) (hn2 : 2 ≤ n) (hR : 0 < R) (hCcvrsc : 0 < Ccvrsc)
    (hLβ : 0 < Lβ) (hlogn_pos : 0 < Real.log (n : ℝ))
    (hcond4 : c₄ * max (Ccvrsc * Lβ ^ 2 * R ^ (-(d : ℝ)))
      (Ccvrsc⁻¹ ^ 2 * Lβ⁻¹ ^ 4 * R ^ (2 * (d : ℝ))) ≤ (n : ℝ)) :
    0 < Real.log (regAn d n β Ccvrsc Lβ R) ∧
      (Real.log (regAn d n β Ccvrsc Lβ R))⁻¹ ≤ 2 * (Real.log (n : ℝ))⁻¹ ∧
      (1 / 2 : ℝ) * (Real.log (n : ℝ))⁻¹ ≤ (Real.log (regAn d n β Ccvrsc Lβ R))⁻¹ := by
  have hc₄_pos : 0 < c₄ := zero_lt_one.trans_le hc₄_one
  let A₂ : ℝ := c₄ * (Ccvrsc * Lβ ^ 2 * R ^ (-(d : ℝ)))
  have hA₂_pos : 0 < A₂ := by dsimp [A₂]; positivity
  have han_eq : regAn d n β Ccvrsc Lβ R = A₂ * (n : ℝ) := by
    rw [regAn_def]; dsimp [A₂]; rw [hc₄_eq]; ring
  have hA₂_inv_le_n : A₂⁻¹ ^ 2 ≤ (n : ℝ) := by
    have hc4_inv : c₄⁻¹ ^ 2 ≤ c₄ := by
      have h1 : c₄⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc₄_one
      nlinarith [inv_nonneg.mpr hc₄_pos.le]
    have hinv_eq : A₂⁻¹ ^ 2 = c₄⁻¹ ^ 2 * (Ccvrsc⁻¹ ^ 2 * Lβ⁻¹ ^ 4 * R ^ (2 * (d : ℝ))) := by
      have hRd2 : (R ^ (-(d : ℝ)))⁻¹ ^ 2 = R ^ (2 * (d : ℝ)) := by
        rw [Real.rpow_neg hR.le, inv_inv, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hR.le]
        congr 1; push_cast; ring
      have hL4 : (Lβ ^ 2)⁻¹ ^ 2 = Lβ⁻¹ ^ 4 := by rw [inv_pow, inv_pow, ← pow_mul]
      dsimp [A₂]
      calc (c₄ * (Ccvrsc * Lβ ^ 2 * R ^ (-(d : ℝ))))⁻¹ ^ 2
          = c₄⁻¹ ^ 2 * (Ccvrsc⁻¹ ^ 2 * (Lβ ^ 2)⁻¹ ^ 2 * (R ^ (-(d : ℝ)))⁻¹ ^ 2) := by
            rw [mul_inv, mul_inv, mul_inv, mul_pow, mul_pow, mul_pow]
        _ = _ := by rw [hRd2, hL4]
    rw [hinv_eq]
    exact (mul_le_mul hc4_inv (le_max_right _ _) (by positivity) hc₄_pos.le).trans hcond4
  obtain ⟨hlog_lo, hlog_hi⟩ := log_mul_mem_Icc hA₂_pos hn2
    ((mul_le_mul_of_nonneg_left (le_max_left _ _) hc₄_pos.le).trans hcond4) hA₂_inv_le_n
  rw [← han_eq] at hlog_lo hlog_hi
  have hloga_pos : 0 < Real.log (regAn d n β Ccvrsc Lβ R) := (half_pos hlogn_pos).trans_le hlog_lo
  refine ⟨hloga_pos, ?_, ?_⟩
  · have := inv_anti₀ (half_pos hlogn_pos) hlog_lo
    rwa [div_eq_mul_inv, mul_inv, inv_inv, mul_comm] at this
  · have := inv_anti₀ hloga_pos hlog_hi; rwa [mul_inv, ← one_div] at this

private lemma reg_sup_ha_max {d n : ℕ} (hd : 0 < d) {β R Cnoise Ccvrsc Lβ c₄ : ℝ} (hβ : 0 < β)
    (hc₄_pos : 0 < c₄) (hc₄_eq : c₄ = (2 : ℝ) ^ d * (regM0 β) ^ 2)
    (hCnoise : 0 < Cnoise) (hR : 0 < R) (hCcvrsc : 0 < Ccvrsc) (hLβ : 0 < Lβ)
    (hcond1 : (max 2 (((d : ℝ) * (4 : ℝ) ^ (2 * β + (d : ℝ)) /
        (12 * (2 * β + (d : ℝ)))) ^ 4) / c₄) *
      max 1 (Cnoise⁻¹ ^ 4 * R ^ (-4 * (2 * β + (d : ℝ)))) *
      Ccvrsc⁻¹ * Lβ ^ (-2 : ℝ) * R ^ (d : ℝ) ≤ (n : ℝ)) :
    max 2 (((d : ℝ) / (12 * (2 * β + (d : ℝ)) * Cnoise *
        ((R / 4) ^ d) ^ ((2 * β + (d : ℝ)) / (d : ℝ)))) ^ 4) ≤
      regAn d n β Ccvrsc Lβ R := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set γ : ℝ := 2 * β + (d : ℝ); have hγ : 0 < γ := by dsimp [γ]; positivity
  set c_pack_pow : ℝ := ((d : ℝ) * (4 : ℝ) ^ γ / (12 * γ)) ^ 4
  have hterm2 : ((d : ℝ) / (12 * γ * Cnoise * ((R / 4) ^ d) ^ (γ / (d : ℝ)))) ^ 4 =
      c_pack_pow * (Cnoise⁻¹ ^ 4 * R ^ (-4 * γ)) := by
    have hpack_pow : ((R / 4) ^ d) ^ (γ / (d : ℝ)) = (4 : ℝ) ^ (-γ) * R ^ γ := by
      rw [← Real.rpow_natCast (R / 4) d, ← Real.rpow_mul (by positivity),
        show (d : ℝ) * (γ / (d : ℝ)) = γ by field_simp [hd_pos.ne'],
        div_eq_mul_inv, Real.mul_rpow hR.le (by norm_num), Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num)]; ring
    have hR_pow4 : (R ^ γ)⁻¹ ^ 4 = R ^ (-4 * γ) := by
      rw [← Real.rpow_neg hR.le, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hR.le]
      congr 1; push_cast; ring
    rw [hpack_pow]
    have h4_eq : ((4 : ℝ) ^ (-γ))⁻¹ = (4 : ℝ) ^ γ := by rw [Real.rpow_neg (by positivity), inv_inv]
    have hsub_eq : (d : ℝ) / (12 * γ * Cnoise * ((4 : ℝ) ^ (-γ) * R ^ γ)) =
        ((d : ℝ) * (4 : ℝ) ^ γ / (12 * γ)) * (Cnoise⁻¹ * (R ^ γ)⁻¹) := by
      rw [← h4_eq]; field_simp [hγ.ne', hCnoise.ne', (Real.rpow_pos_of_pos hR γ).ne',
        (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 4) (-γ)).ne']
    rw [hsub_eq, mul_pow, mul_pow, hR_pow4]
  rw [hterm2]
  have hmax_left : (2 : ℝ) ≤ max 2 c_pack_pow * max 1 (Cnoise⁻¹ ^ 4 * R ^ (-4 * γ)) := by
    have h1 : (2 : ℝ) * 1 ≤ max 2 c_pack_pow * max 1 (Cnoise⁻¹ ^ 4 * R ^ (-4 * γ)) :=
      mul_le_mul (le_max_left 2 c_pack_pow) (le_max_left 1 _) zero_le_one (by positivity)
    simpa using h1
  have hmax_le : max 2 (c_pack_pow * (Cnoise⁻¹ ^ 4 * R ^ (-4 * γ))) ≤
      max 2 c_pack_pow * max 1 (Cnoise⁻¹ ^ 4 * R ^ (-4 * γ)) :=
    max_le hmax_left
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (by positivity) (by positivity))
  refine hmax_le.trans ?_
  have hmul := mul_le_mul_of_nonneg_left hcond1
    (by positivity : 0 ≤ c₄ * Ccvrsc * Lβ ^ 2 * R ^ (-(d : ℝ)))
  have hRd_c : R ^ (-(d : ℝ)) * R ^ (d : ℝ) = 1 := by
    rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]
  have hsimp : (c₄ * Ccvrsc * Lβ ^ 2 * R ^ (-(d : ℝ))) *
      ((max 2 c_pack_pow / c₄) * max 1 (Cnoise⁻¹ ^ 4 * R ^ (-4 * γ)) *
        Ccvrsc⁻¹ * Lβ ^ (-2 : ℝ) * R ^ (d : ℝ)) =
      max 2 c_pack_pow * max 1 (Cnoise⁻¹ ^ 4 * R ^ (-4 * γ)) := by
    calc _ = (c₄ / c₄) * (Ccvrsc * Ccvrsc⁻¹) * (Lβ ^ (-2 : ℝ) * Lβ ^ 2) *
        (R ^ (-(d : ℝ)) * R ^ (d : ℝ)) *
        (max 2 c_pack_pow * max 1 (Cnoise⁻¹ ^ 4 * R ^ (-4 * γ))) := by ring
      _ = _ := by rw [div_self hc₄_pos.ne', mul_inv_cancel₀ hCcvrsc.ne',
          rpow_neg_two_mul_sq hLβ, hRd_c]; ring
  have han_eq : regAn d n β Ccvrsc Lβ R =
      (c₄ * Ccvrsc * Lβ ^ 2 * R ^ (-(d : ℝ))) * (n : ℝ) := by
    rw [regAn_def, hc₄_eq]
  rw [han_eq]; linarith [hmul, hsimp]

private lemma reg_sup_hr_lo {d n : ℕ} (hd : 0 < d) (hn : 0 < n) {β R Cnoise Ccvrsc Lβ : ℝ}
    (hβ : 0 < β) (hCnoise : 0 < Cnoise) (hR : 0 < R) (hCcvrsc : 0 < Ccvrsc) (hLβ : 0 < Lβ)
    (hlogn_pos : 0 < Real.log (n : ℝ))
    (hinv_le : (Real.log (regAn d n β Ccvrsc Lβ R))⁻¹ ≤ 2 * (Real.log (n : ℝ))⁻¹)
    (hcond2 : (24 * (2 * β + (d : ℝ)) / (d : ℝ) * (2 : ℝ) ^ (-(2 * β)) * (regM0 β) ^ 2) *
      Cnoise * Lβ ^ 2 ≤ (Ccvrsc * R ^ (-(d : ℝ)) * (n : ℝ)) ^ (2 * β / (d : ℝ)) *
        Real.log (n : ℝ)) :
    (12 * (2 * β + (d : ℝ)) * Cnoise / (d : ℝ)) * regAn d n β Ccvrsc Lβ R *
        (Real.log (regAn d n β Ccvrsc Lβ R))⁻¹ ≤
      (regRhoMinus d n R Ccvrsc) ^ (-(2 * β + (d : ℝ))) := by
  have := regM0_pos β
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ha_pos : 0 < regAn d n β Ccvrsc Lβ R := regAn_pos hn hCcvrsc hLβ hR
  rw [rhoMinus_rpow_neg_gamma hd hn hR hCcvrsc]
  have h2c : (2 : ℝ) ^ (2 * β) * (2 : ℝ) ^ (-(2 * β)) = 1 := by
    rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
  calc (12 * (2 * β + (d : ℝ)) * Cnoise / (d : ℝ)) * regAn d n β Ccvrsc Lβ R *
        (Real.log (regAn d n β Ccvrsc Lβ R))⁻¹
      ≤ (12 * (2 * β + (d : ℝ)) * Cnoise / (d : ℝ)) * regAn d n β Ccvrsc Lβ R *
          (2 * (Real.log (n : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = (2 : ℝ) ^ (2 * β) * ((24 * (2 * β + (d : ℝ)) / (d : ℝ) * (2 : ℝ) ^ (-(2 * β)) *
          (regM0 β) ^ 2) * Cnoise * Lβ ^ 2 * (Real.log (n : ℝ))⁻¹) *
          ((2 : ℝ) ^ d * Ccvrsc * R ^ (-(d : ℝ)) * (n : ℝ)) := by
        rw [regAn_def]
        linear_combination (24 * (2 * β + (d : ℝ)) / (d : ℝ) * (regM0 β) ^ 2 * Cnoise * Lβ ^ 2 *
          (Real.log (n : ℝ))⁻¹ * ((2 : ℝ) ^ d * Ccvrsc * R ^ (-(d : ℝ)) * (n : ℝ))) * h2c.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((div_le_iff₀ hlogn_pos).mpr hcond2) (by positivity)) (by positivity)

private lemma reg_sup_hr_hi {d n : ℕ} (hd : 0 < d) (hn : 0 < n) {β R Cnoise Ccvrsc Lβ rmax c₄ : ℝ}
    (hβ : 0 < β) (hc₄_eq : c₄ = (2 : ℝ) ^ d * (regM0 β) ^ 2) (hrmax_pos : 0 < rmax)
    (hCnoise : 0 < Cnoise) (hR : 0 < R) (hCcvrsc : 0 < Ccvrsc) (hLβ : 0 < Lβ)
    (hinv_ge : (1 / 2 : ℝ) * (Real.log (n : ℝ))⁻¹ ≤ (Real.log (regAn d n β Ccvrsc Lβ R))⁻¹)
    (hcond3 : ((2 : ℝ) ^ (2 * β + (d : ℝ)) / (6 * (2 * β + (d : ℝ)) / (d : ℝ) * c₄)) *
        Cnoise⁻¹ * Ccvrsc⁻¹ * Lβ ^ (-2 : ℝ) *
        max (R ^ (-2 * β)) (R ^ (d : ℝ) * rmax ^ (-(2 * β + (d : ℝ)))) ≤
        (n : ℝ) * (Real.log (n : ℝ))⁻¹) :
    (min (R / 2) rmax) ^ (-(2 * β + (d : ℝ))) ≤
      (12 * (2 * β + (d : ℝ)) * Cnoise / (d : ℝ)) * regAn d n β Ccvrsc Lβ R *
        (Real.log (regAn d n β Ccvrsc Lβ R))⁻¹ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set γ : ℝ := 2 * β + (d : ℝ); have hγ : 0 < γ := by dsimp [γ]; positivity
  have := regM0_pos β
  have hc₄_pos : 0 < c₄ := by rw [hc₄_eq]; positivity
  have ha_pos : 0 < regAn d n β Ccvrsc Lβ R := regAn_pos hn hCcvrsc hLβ hR
  refine (rhoPlus_rpow_neg_gamma_le hβ hR hrmax_pos).trans ?_
  have hmul := mul_le_mul_of_nonneg_left hcond3
    (by positivity : 0 ≤ (6 * γ / (d : ℝ) * c₄) * Cnoise * Ccvrsc * Lβ ^ 2 * R ^ (-(d : ℝ)))
  have hden : (6 * γ / (d : ℝ) * c₄) ≠ 0 := by positivity
  have hsimp : ((6 * γ / (d : ℝ) * c₄) * Cnoise * Ccvrsc * Lβ ^ 2 * R ^ (-(d : ℝ))) *
      (((2 : ℝ) ^ γ / (6 * γ / (d : ℝ) * c₄)) * Cnoise⁻¹ * Ccvrsc⁻¹ * Lβ ^ (-2 : ℝ) *
        max (R ^ (-2 * β)) (R ^ (d : ℝ) * rmax ^ (-γ))) =
      (2 : ℝ) ^ γ * R ^ (-(d : ℝ)) * max (R ^ (-2 * β)) (R ^ (d : ℝ) * rmax ^ (-γ)) := by
    calc _ = ((6 * γ / (d : ℝ) * c₄) / (6 * γ / (d : ℝ) * c₄)) * (Cnoise * Cnoise⁻¹) *
        (Ccvrsc * Ccvrsc⁻¹) * (Lβ ^ (-2 : ℝ) * Lβ ^ 2) *
        ((2 : ℝ) ^ γ * R ^ (-(d : ℝ)) * max (R ^ (-2 * β)) (R ^ (d : ℝ) * rmax ^ (-γ))) := by ring
      _ = _ := by rw [div_self hden, mul_inv_cancel₀ hCnoise.ne', mul_inv_cancel₀ hCcvrsc.ne',
          rpow_neg_two_mul_sq hLβ]; ring
  have hstep1 : (2 : ℝ) ^ γ * R ^ (-(d : ℝ)) * max (R ^ (-2 * β)) (R ^ (d : ℝ) * rmax ^ (-γ)) ≤
      (12 * γ * Cnoise / (d : ℝ)) * regAn d n β Ccvrsc Lβ R *
        ((1 / 2 : ℝ) * (Real.log (n : ℝ))⁻¹) := by
    have hrhs : ((6 * γ / (d : ℝ) * c₄) * Cnoise * Ccvrsc * Lβ ^ 2 * R ^ (-(d : ℝ))) *
        ((n : ℝ) * (Real.log (n : ℝ))⁻¹) =
        (12 * γ * Cnoise / (d : ℝ)) * regAn d n β Ccvrsc Lβ R *
          ((1 / 2 : ℝ) * (Real.log (n : ℝ))⁻¹) := by
      rw [regAn_def, hc₄_eq]; ring
    linarith [hmul, hsimp, hrhs]
  exact hstep1.trans (mul_le_mul_of_nonneg_left hinv_ge (by positivity))

private lemma reg_sup_hthresh {d s n : ℕ} {β c_sup_min c₄ K_sup Lβ Cnoise Ccvrsc R : ℝ}
    {v : Fin s → EuclideanSpace ℝ (Fin d)} (hd : 0 < d) (hs : (s : ℝ) < β)
    (hβ : 0 < β) (hn : 0 < n) (hc₄_eq : c₄ = (2 : ℝ) ^ d * (regM0 β) ^ 2)
    (hK_eq : K_sup = max 1 (24 * (2 * β + (d : ℝ)) / (d : ℝ) * c₄))
    (hLβ : 0 < Lβ) (hCnoise : 0 < Cnoise) (hR : 0 < R) (hCcvrsc : 0 < Ccvrsc)
    (hlogn_pos : 0 < Real.log (n : ℝ)) (_hn_pos : 0 < (n : ℝ))
    (hloga_pos : 0 < Real.log (regAn d n β Ccvrsc Lβ R))
    (hinv_le : (Real.log (regAn d n β Ccvrsc Lβ R))⁻¹ ≤ 2 * (Real.log (n : ℝ))⁻¹)
    (hsup_g : Lβ * c_sup_min ≤ supNorm (regBumpG β Lβ v)) :
    ((1 / 2 : ℝ) * c_sup_min * K_sup⁻¹) * Lβ *
        (Cnoise * Ccvrsc * R ^ (-(d : ℝ)) * Lβ ^ 2) ^ (-((β - (s : ℝ)) / (2 * β + (d : ℝ)))) *
        ((n : ℝ) / Real.log (n : ℝ)) ^ (-((β - (s : ℝ)) / (2 * β + (d : ℝ)))) ≤
      (1 / 2 : ℝ) * supNorm (regBumpG β Lβ v) *
        ((12 * (2 * β + (d : ℝ)) * Cnoise / (d : ℝ)) * regAn d n β Ccvrsc Lβ R *
          (Real.log (regAn d n β Ccvrsc Lβ R))⁻¹) ^ (-((β - (s : ℝ)) / (2 * β + (d : ℝ)))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set γ : ℝ := 2 * β + (d : ℝ); set ζ : ℝ := β - (s : ℝ)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have := regM0_pos β
  have hc₄_pos : 0 < c₄ := by rw [hc₄_eq]; positivity
  have ha_pos : 0 < regAn d n β Ccvrsc Lβ R := regAn_pos hn hCcvrsc hLβ hR
  have hK1 : 1 ≤ K_sup := hK_eq ▸ le_max_left _ _
  have hK_pos : 0 < K_sup := zero_lt_one.trans_le hK1
  have hB_le : (12 * γ * Cnoise / (d : ℝ)) * regAn d n β Ccvrsc Lβ R *
        (Real.log (regAn d n β Ccvrsc Lβ R))⁻¹ ≤
      K_sup * (Cnoise * Ccvrsc * R ^ (-(d : ℝ)) * Lβ ^ 2) * ((n : ℝ) / Real.log (n : ℝ)) :=
    (mul_le_mul_of_nonneg_left hinv_le (by positivity)).trans (by
      rw [show (12 * γ * Cnoise / (d : ℝ)) * regAn d n β Ccvrsc Lβ R *
          (2 * (Real.log (n : ℝ))⁻¹) =
        (24 * γ / (d : ℝ) * c₄) * (Cnoise * Ccvrsc * R ^ (-(d : ℝ)) * Lβ ^ 2) *
          ((n : ℝ) / Real.log (n : ℝ)) by rw [regAn_def, hc₄_eq]; ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hK_eq ▸ le_max_right _ _)
        (by positivity)) (by positivity))
  have hB_pos : 0 < (12 * γ * Cnoise / (d : ℝ)) * regAn d n β Ccvrsc Lβ R *
      (Real.log (regAn d n β Ccvrsc Lβ R))⁻¹ := by positivity
  have hB_rpow : K_sup⁻¹ * (Cnoise * Ccvrsc * R ^ (-(d : ℝ)) * Lβ ^ 2) ^ (-(ζ / γ)) *
      ((n : ℝ) / Real.log (n : ℝ)) ^ (-(ζ / γ)) ≤
      ((12 * γ * Cnoise / (d : ℝ)) * regAn d n β Ccvrsc Lβ R *
        (Real.log (regAn d n β Ccvrsc Lβ R))⁻¹) ^ (-(ζ / γ)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos hB_pos hB_le
      (neg_nonpos.mpr (div_nonneg (sub_pos.mpr hs).le hγ.le))
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)] at h1
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (inv_le_rpow_neg_ratio (d := d) (s := s) hK1 hβ) (by positivity))
      (by positivity)).trans h1
  have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hsup_g (by norm_num : (0 : ℝ) ≤ 1 / 2))
    hB_rpow (by positivity) (mul_nonneg (by norm_num) (supNorm_nonneg _))
  calc ((1 / 2 : ℝ) * c_sup_min * K_sup⁻¹) * Lβ *
        (Cnoise * Ccvrsc * R ^ (-(d : ℝ)) * Lβ ^ 2) ^ (-(ζ / γ)) *
        ((n : ℝ) / Real.log (n : ℝ)) ^ (-(ζ / γ))
      = (1 / 2 : ℝ) * (Lβ * c_sup_min) * (K_sup⁻¹ *
          (Cnoise * Ccvrsc * R ^ (-(d : ℝ)) * Lβ ^ 2) ^ (-(ζ / γ)) *
          ((n : ℝ) / Real.log (n : ℝ)) ^ (-(ζ / γ))) := by ring
    _ ≤ _ := hprod

/-- **Theorem B.9(ii)**: minimax supremum-loss lower bound on
`[0, R]^d` for estimating `D^s_v f⋆`, with repaired `C_noise^{-4} R^{-4(2β+d)}` and
`max(C_cvrsc L_β^2 R^{-d}, C_cvrsc^{-2} L_β^{-4} R^{2d})` sample-size conditions. -/
theorem regression_sup_lower_bound {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β) :
    ∃ c_rmax c₁ c₂ c₃ c₄ c_rate : ℝ,
      0 < c_rmax ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧ 0 < c_rate ∧
      ∀ {s : ℕ}, (s : ℝ) < β → ∀ {n : ℕ}, 0 < n →
        ∀ {v : Fin s → EuclideanSpace ℝ (Fin d)}, v ∈ UnitDirections d s →
        ∀ {L : Fin (strictFloorNat β + 1) → ℝ}, (∀ k, 0 < L k) →
        ∀ {Lβ R Cnoise Ccvrsc : ℝ}, 0 < Lβ →
        ∀ {x : Fin n → EuclideanSpace ℝ (Fin d)}
          {P : Measure (EuclideanSpace ℝ (Fin 1))} [IsProbabilityMeasure P],
        HasNoiseKLBound P Cnoise → HasCoverScaled R x Ccvrsc →
        let C := c_rate * Lβ *
          (Cnoise * Ccvrsc * R ^ (-(d : ℝ)) * Lβ ^ 2) ^ (-((β - (s : ℝ)) / (2 * β + (d : ℝ))))
        let rmax := c_rmax * Finset.univ.inf' Finset.univ_nonempty
          (fun k : Fin (strictFloorNat β + 1) ↦ (L k / Lβ) ^ (1 / (β - (k.1 : ℝ))))
        c₁ * max 1 (Cnoise⁻¹ ^ 4 * R ^ (-4 * (2 * β + (d : ℝ)))) *
            Ccvrsc⁻¹ * Lβ ^ (-2 : ℝ) * R ^ (d : ℝ) ≤ (n : ℝ) →
        c₂ * Cnoise * Lβ ^ 2 ≤
            (Ccvrsc * R ^ (-(d : ℝ)) * (n : ℝ)) ^ (2 * β / (d : ℝ)) * Real.log (n : ℝ) →
        c₃ * Cnoise⁻¹ * Ccvrsc⁻¹ * Lβ ^ (-2 : ℝ) *
            max (R ^ (-2 * β)) (R ^ (d : ℝ) * rmax ^ (-(2 * β + (d : ℝ)))) ≤
            (n : ℝ) * (Real.log (n : ℝ))⁻¹ →
        c₄ * max (Ccvrsc * Lβ ^ 2 * R ^ (-(d : ℝ)))
            (Ccvrsc⁻¹ ^ 2 * Lβ⁻¹ ^ 4 * R ^ (2 * (d : ℝ))) ≤ (n : ℝ) →
        (1 / 4 : ℝ) ≤
          ⨅ gHat : (Fin n → EuclideanSpace ℝ (Fin 1)) →
              (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 1)),
            ⨆ f : holderClassScalar d β L Lβ,
              (obsLaw (regObs x f.1) P).real
                {y | ENNReal.ofReal
                    (C * ((n : ℝ) / Real.log (n : ℝ)) ^ (-((β - (s : ℝ)) / (2 * β + (d : ℝ))))) ≤
                  supLoss (scaledCube d R) (gHat y) (dirDerivVec v f.1)} := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let γ : ℝ := 2 * β + (d : ℝ); have hγ : 0 < γ := by dsimp [γ]; positivity
  let c₄ : ℝ := (2 : ℝ) ^ d * (regM0 β) ^ 2
  have hc₄_one : 1 ≤ c₄ := by
    dsimp [c₄]; nlinarith [one_le_regM0 β, show (1 : ℝ) ≤ (2 : ℝ) ^ d from one_le_pow₀ one_le_two]
  have hc₄_pos : 0 < c₄ := zero_lt_one.trans_le hc₄_one
  let c_pack_pow : ℝ := ((d : ℝ) * (4 : ℝ) ^ γ / (12 * γ)) ^ 4
  let c₁ : ℝ := max 2 c_pack_pow / c₄
  let c₂ : ℝ := 24 * γ / (d : ℝ) * (2 : ℝ) ^ (-(2 * β)) * (regM0 β) ^ 2
  let c₃ : ℝ := (2 : ℝ) ^ γ / (6 * γ / (d : ℝ) * c₄)
  obtain ⟨c_sup_min, hc_sup_pos, hc_sup_le⟩ := exists_uniform_supNorm_bumpProto_of_lt hd hβ
  let K_sup : ℝ := max 1 (24 * γ / (d : ℝ) * c₄)
  refine ⟨regCrmax β, c₁, c₂, c₃, c₄, (1 / 2 : ℝ) * c_sup_min * K_sup⁻¹,
    regCrmax_pos β, by positivity, by have := regM0_pos β; positivity, by positivity, hc₄_pos,
    by positivity, fun {s} hs {n} hn {v} hv {L} hL {Lβ R Cnoise Ccvrsc} hLβ {x P} _ hNoise hCover
      hcond1 hcond2 hcond3 hcond4 ↦ ?_⟩
  have hCnoise := hNoise.pos; have hR := hCover.R_pos; have hCcvrsc := hCover.Ccvrsc_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := pos_of_mul_pos_right
    ((by have := regM0_pos β; dsimp [c₂]; positivity : 0 < c₂ * Cnoise * Lβ ^ 2).trans_le hcond2)
    (by positivity)
  have hn2 : 2 ≤ n := by
    by_contra hlt; have hn1 : n = 1 := by omega
    subst hn1; simp at hlogn_pos
  obtain ⟨hloga_pos, hinv_le, hinv_ge⟩ :=
    reg_sup_log_bounds hc₄_one rfl hn2 hR hCcvrsc hLβ hlogn_pos hcond4
  have ha_max := reg_sup_ha_max hd hβ hc₄_pos rfl hCnoise hR hCcvrsc hLβ hcond1
  have hr_lo := reg_sup_hr_lo hd hn hβ hCnoise hR hCcvrsc hLβ hlogn_pos hinv_le hcond2
  have hcond3' : ((2 : ℝ) ^ (2 * β + (d : ℝ)) / (6 * (2 * β + (d : ℝ)) / (d : ℝ) * c₄)) *
      Cnoise⁻¹ * Ccvrsc⁻¹ * Lβ ^ (-2 : ℝ) *
      max (R ^ (-2 * β)) (R ^ (d : ℝ) * (regRmax β L Lβ) ^ (-(2 * β + (d : ℝ)))) ≤
      (n : ℝ) * (Real.log (n : ℝ))⁻¹ := hcond3
  have hr_hi := reg_sup_hr_hi hd hn hβ rfl (regRmax_pos hL hLβ) hCnoise hR hCcvrsc hLβ hinv_ge
    hcond3'
  have hsup_g : Lβ * c_sup_min ≤ supNorm (regBumpG β Lβ v) := by
    change Lβ * c_sup_min ≤ supNorm (Lβ • dirDerivVec v (bumpProto d β))
    rw [supNorm_const_smul, abs_of_pos hLβ]
    exact mul_le_mul_of_nonneg_left (hc_sup_le hs v hv) hLβ.le
  have hthresh := reg_sup_hthresh hd hs hβ hn rfl rfl hLβ hCnoise hR hCcvrsc hlogn_pos hn_pos
    hloga_pos hinv_le hsup_g
  have : Nonempty (holderClassScalar d β L Lβ) := ⟨⟨0, regZero_mem hβ hLβ hL⟩⟩
  exact minimax_mono_threshold (fun f : holderClassScalar d β L Lβ ↦ obsLaw (regObs x f.1) P)
    (fun gHat y f ↦ supLoss (scaledCube d R) (gHat y) (dirDerivVec v f.1)) hthresh
    (reg_sup_master hd hn hβ hLβ hL v hNoise hCover ha_max hr_lo hr_hi)

private lemma reg_lp_ha_pack {d n : ℕ} (hd : 0 < d) {β R Cnoise Ccvrsc Lβ rmax K₃₆ c_pack_hi : ℝ}
    (hβ : 0 < β) (hK₃₆_pos : 0 < K₃₆) (hK₃₆_eq : K₃₆ = 36 * (2 : ℝ) ^ d * (regM0 β) ^ 2)
    (hc_pack_eq : c_pack_hi = max ((2 : ℝ) ^ (2 * β + (d : ℝ)))
      ((8 : ℝ) ^ ((2 * β + (d : ℝ)) / (d : ℝ)) * (4 : ℝ) ^ (2 * β + (d : ℝ))))
    (hrmax_pos : 0 < rmax) (hCnoise : 0 < Cnoise) (hR : 0 < R) (hCcvrsc : 0 < Ccvrsc) (hLβ : 0 < Lβ)
    (hcond2 : (c_pack_hi / K₃₆) * Cnoise⁻¹ * Ccvrsc⁻¹ * Lβ ^ (-2 : ℝ) *
      max (R ^ (-2 * β)) (R ^ (d : ℝ) * rmax ^ (-(2 * β + (d : ℝ)))) ≤ (n : ℝ)) :
    (min (R / 2) rmax) ^ (-(2 * β + (d : ℝ))) ≤ 36 * Cnoise * regAn d n β Ccvrsc Lβ R ∧
      ((1 / 8 : ℝ) * (R / 4) ^ d) ^ (-((2 * β + (d : ℝ)) / (d : ℝ))) ≤
        36 * Cnoise * regAn d n β Ccvrsc Lβ R := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set γ : ℝ := 2 * β + (d : ℝ); have hγ : 0 < γ := by dsimp [γ]; positivity
  have := regM0_pos β
  have hc_pack_nn : 0 ≤ c_pack_hi := by rw [hc_pack_eq]; positivity
  have hbase_hi : c_pack_hi * R ^ (-(d : ℝ)) *
      max (R ^ (-2 * β)) (R ^ (d : ℝ) * rmax ^ (-γ)) ≤ 36 * Cnoise * regAn d n β Ccvrsc Lβ R :=
    (reg_hr_hi_helper hK₃₆_pos hc_pack_nn hcond2 hCnoise hR hCcvrsc hLβ).trans_eq
      (by rw [regAn_def, hK₃₆_eq]; ring)
  refine ⟨(rhoPlus_rpow_neg_gamma_le hβ hR hrmax_pos).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hc_pack_eq ▸ le_max_left _ _)
        (by positivity)) (by positivity)).trans hbase_hi), ?_⟩
  have hR4 : ((R / 4) ^ d) ^ (-(γ / (d : ℝ))) = (4 : ℝ) ^ γ * R ^ (-(d : ℝ)) * R ^ (-2 * β) := by
    have h1 : ((R / 4) ^ d) ^ (-(γ / (d : ℝ))) = (R / 4)⁻¹ ^ γ := by
      rw [← Real.rpow_natCast (R / 4) d, ← Real.rpow_mul (by positivity),
        show (d : ℝ) * -(γ / (d : ℝ)) = -γ by field_simp [hd_pos.ne'],
        Real.rpow_neg (by positivity), Real.inv_rpow (by positivity)]
    have h2 : (R / 4)⁻¹ = 4 * R⁻¹ := by field_simp [hR.ne']
    have hR_neg : R⁻¹ ^ γ = R ^ (-(d : ℝ)) * R ^ (-2 * β) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_mul hR.le, neg_one_mul,
        show -γ = -(d : ℝ) + -2 * β by dsimp [γ]; ring, Real.rpow_add hR]
    rw [h1, h2, Real.mul_rpow (by norm_num) (by positivity), hR_neg]; ring
  have heq_pack : ((1 / 8 : ℝ) * (R / 4) ^ d) ^ (-(γ / (d : ℝ))) =
      ((8 : ℝ) ^ (γ / (d : ℝ)) * (4 : ℝ) ^ γ) * R ^ (-(d : ℝ)) * R ^ (-2 * β) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), hR4,
      show (1 / 8 : ℝ) ^ (-(γ / (d : ℝ))) = (8 : ℝ) ^ (γ / (d : ℝ)) by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]]; ring
  rw [heq_pack]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (hc_pack_eq ▸ le_max_right _ _) (by positivity))
    (le_max_left _ _) (by positivity) (by positivity)).trans hbase_hi

private lemma reg_lp_hthresh {d s n : ℕ} {β p c_lp_min K₃₆ Lβ Cnoise Ccvrsc R : ℝ}
    {v : Fin s → EuclideanSpace ℝ (Fin d)} (hβ : 0 < β) (hK₃₆_one : 1 ≤ K₃₆)
    (hK₃₆_eq : K₃₆ = 36 * (2 : ℝ) ^ d * (regM0 β) ^ 2)
    (hLβ : 0 < Lβ) (hCnoise : 0 < Cnoise) (hR : 0 < R) (hCcvrsc : 0 < Ccvrsc) (hn : 0 < n)
    (hlp_g : Lβ * c_lp_min ≤ lpNorm (regBumpG β Lβ v) (ENNReal.ofReal p) volume)
    (_hc_lp_pos : 0 < c_lp_min) :
    R ^ ((d : ℝ) / p) *
        (((2 : ℝ) ^ (-1 - 3 / p) * (4 : ℝ) ^ (-((d : ℝ) / p)) * c_lp_min * K₃₆⁻¹) * Lβ *
          (Cnoise * Ccvrsc * R ^ (-(d : ℝ)) * Lβ ^ 2) ^ (-((β - (s : ℝ)) / (2 * β + (d : ℝ)))) *
          (n : ℝ) ^ (-((β - (s : ℝ)) / (2 * β + (d : ℝ))))) ≤
      (2 : ℝ) ^ (-1 - 3 / p) * ((R / 4) ^ d) ^ (1 / p) *
        lpNorm (regBumpG β Lβ v) (ENNReal.ofReal p) volume *
        (36 * Cnoise * regAn d n β Ccvrsc Lβ R) ^ (-((β - (s : ℝ)) / (2 * β + (d : ℝ)))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hK₃₆_pos : 0 < K₃₆ := zero_lt_one.trans_le hK₃₆_one
  have := regM0_pos β
  have hpack_p : ((R / 4) ^ d) ^ (1 / p) = R ^ ((d : ℝ) / p) * (4 : ℝ) ^ (-((d : ℝ) / p)) := by
    rw [← Real.rpow_natCast (R / 4) d, ← Real.rpow_mul (by positivity),
      show (d : ℝ) * (1 / p) = (d : ℝ) / p by ring, div_eq_mul_inv,
      Real.mul_rpow hR.le (by norm_num), Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num)]
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul hlp_g (inv_le_rpow_neg_ratio (d := d) (s := s) hK₃₆_one hβ)
      (inv_nonneg.mpr hK₃₆_pos.le) lpNorm_nonneg)
    (by positivity : 0 ≤ (2 : ℝ) ^ (-1 - 3 / p) * R ^ ((d : ℝ) / p) * (4 : ℝ) ^ (-((d : ℝ) / p))))
    (by positivity :
      0 ≤ (Cnoise * Ccvrsc * R ^ (-(d : ℝ)) * Lβ ^ 2) ^ (-((β - (s : ℝ)) / (2 * β + (d : ℝ)))) *
        (n : ℝ) ^ (-((β - (s : ℝ)) / (2 * β + (d : ℝ)))))
  rw [hpack_p, show 36 * Cnoise * regAn d n β Ccvrsc Lβ R =
      (K₃₆ * (Cnoise * Ccvrsc * R ^ (-(d : ℝ)) * Lβ ^ 2)) * (n : ℝ) by
      rw [regAn_def, hK₃₆_eq]; ring,
    Real.mul_rpow (by positivity) hn_pos.le, Real.mul_rpow hK₃₆_pos.le (by positivity)]
  calc _ ≤ ((2 : ℝ) ^ (-1 - 3 / p) * R ^ ((d : ℝ) / p) * (4 : ℝ) ^ (-((d : ℝ) / p))) *
          (lpNorm (regBumpG β Lβ v) (ENNReal.ofReal p) volume *
            K₃₆ ^ (-((β - (s : ℝ)) / (2 * β + (d : ℝ))))) *
          ((Cnoise * Ccvrsc * R ^ (-(d : ℝ)) * Lβ ^ 2) ^ (-((β - (s : ℝ)) / (2 * β + (d : ℝ)))) *
            (n : ℝ) ^ (-((β - (s : ℝ)) / (2 * β + (d : ℝ))))) :=
        (le_of_eq (by ring)).trans h1
    _ = _ := by ring

/-- **Theorem B.9(iii)**: minimax normalized `L^p([0, R]^d)` lower
bound (`1 ≤ p`) for estimating `D^s_v f⋆` from noisy regression observations. -/
theorem regression_lp_lower_bound {β : ℝ} (hβ : 0 < β) :
    ∃ c_β : ℝ, 0 < c_β ∧ ∀ {d : ℕ}, 0 < d →
      ∃ c_rmax c_n : ℝ, 0 < c_rmax ∧ 0 < c_n ∧ ∀ {p : ℝ}, 1 ≤ p →
        ∃ c_rate : ℝ, 0 < c_rate ∧
          ∀ {s : ℕ}, (s : ℝ) < β → ∀ {n : ℕ}, 0 < n →
            ∀ {v : Fin s → EuclideanSpace ℝ (Fin d)}, v ∈ UnitDirections d s →
            ∀ {L : Fin (strictFloorNat β + 1) → ℝ}, (∀ k, 0 < L k) →
            ∀ {Lβ R Cnoise Ccvrsc : ℝ}, 0 < Lβ →
            ∀ {x : Fin n → EuclideanSpace ℝ (Fin d)}
              {P : Measure (EuclideanSpace ℝ (Fin 1))} [IsProbabilityMeasure P],
            HasNoiseKLBound P Cnoise → HasCoverScaled R x Ccvrsc →
            let C := c_rate * Lβ *
              (Cnoise * Ccvrsc * R ^ (-(d : ℝ)) * Lβ ^ 2) ^ (-((β - (s : ℝ)) / (2 * β + (d : ℝ))))
            let rmax := c_rmax * Finset.univ.inf' Finset.univ_nonempty
              (fun k : Fin (strictFloorNat β + 1) ↦ (L k / Lβ) ^ (1 / (β - (k.1 : ℝ))))
            c_β * Cnoise * Lβ ^ 2 ≤ (Ccvrsc * R ^ (-(d : ℝ)) * (n : ℝ)) ^ (2 * β / (d : ℝ)) →
            c_n * Cnoise⁻¹ * Ccvrsc⁻¹ * Lβ ^ (-2 : ℝ) *
                max (R ^ (-2 * β)) (R ^ (d : ℝ) * rmax ^ (-(2 * β + (d : ℝ)))) ≤ (n : ℝ) →
            (1 / 4 : ℝ) ≤ ⨅ gHat :
                (Fin n → EuclideanSpace ℝ (Fin 1)) →
                  (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 1)),
              ⨆ f : holderClassScalar d β L Lβ, (obsLaw (regObs x f.1) P).real
                {y | ENNReal.ofReal (C * (n : ℝ) ^ (-((β - (s : ℝ)) / (2 * β + (d : ℝ))))) ≤
                  ENNReal.ofReal (R ^ (-((d : ℝ) / p))) *
                    euclideanLpLoss (scaledCube d R) p (gHat y) (dirDerivVec v f.1)} := by
  refine ⟨36 * (2 : ℝ) ^ (-(2 * β)) * (regM0 β) ^ 2, by have := regM0_pos β; positivity,
    fun {d} hd ↦ ?_⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let γ : ℝ := 2 * β + (d : ℝ); have hγ : 0 < γ := by dsimp [γ]; positivity
  let K₃₆ : ℝ := 36 * (2 : ℝ) ^ d * (regM0 β) ^ 2
  have hK₃₆_one : 1 ≤ K₃₆ := by
    dsimp [K₃₆]; nlinarith [one_le_regM0 β, show (1 : ℝ) ≤ (2 : ℝ) ^ d from one_le_pow₀ one_le_two]
  have hK₃₆_pos : 0 < K₃₆ := zero_lt_one.trans_le hK₃₆_one
  let c_pack_hi : ℝ := max ((2 : ℝ) ^ γ) ((8 : ℝ) ^ (γ / (d : ℝ)) * (4 : ℝ) ^ γ)
  refine ⟨regCrmax β, c_pack_hi / K₃₆, regCrmax_pos β, by positivity, fun {p} hp ↦ ?_⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨c_lp_min, hc_lp_pos, hc_lp_le⟩ := exists_uniform_lpNorm_bumpProto_of_lt hd hβ hp
  let c_rate : ℝ := (2 : ℝ) ^ (-1 - 3 / p) * (4 : ℝ) ^ (-((d : ℝ) / p)) * c_lp_min * K₃₆⁻¹
  refine ⟨c_rate, by positivity,
    fun {s} hs {n} hn {v} hv {L} hL {Lβ R Cnoise Ccvrsc} hLβ {x P} _ hNoise hCover
      hcond1 hcond2 ↦ ?_⟩
  have hCnoise := hNoise.pos; have hR := hCover.R_pos; have hCcvrsc := hCover.Ccvrsc_pos
  have hr_lo : 36 * Cnoise * regAn d n β Ccvrsc Lβ R ≤
      (regRhoMinus d n R Ccvrsc) ^ (-γ) :=
    reg_hr_lo_helper hd hn (by norm_num) (by simpa [mul_assoc] using hcond1) hCnoise hR hCcvrsc hLβ
  have hcond2' : (c_pack_hi / K₃₆) * Cnoise⁻¹ * Ccvrsc⁻¹ * Lβ ^ (-2 : ℝ) *
      max (R ^ (-2 * β)) (R ^ (d : ℝ) * (regRmax β L Lβ) ^ (-(2 * β + (d : ℝ)))) ≤ (n : ℝ) := hcond2
  obtain ⟨hr_hi, ha_pack⟩ := reg_lp_ha_pack hd hβ hK₃₆_pos rfl rfl (regRmax_pos hL hLβ)
    hCnoise hR hCcvrsc hLβ hcond2'
  have hlp_g : Lβ * c_lp_min ≤ lpNorm (regBumpG β Lβ v) (ENNReal.ofReal p) volume := by
    change Lβ * c_lp_min ≤ lpNorm (Lβ • dirDerivVec v (bumpProto d β)) (ENNReal.ofReal p) volume
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, abs_of_pos hLβ]
    exact mul_le_mul_of_nonneg_left (hc_lp_le hs v hv) hLβ.le
  have hthresh := reg_lp_hthresh (s := s) (n := n) hβ hK₃₆_one rfl hLβ hCnoise hR hCcvrsc hn hlp_g
    hc_lp_pos
  have : Nonempty (holderClassScalar d β L Lβ) := ⟨⟨0, regZero_mem hβ hLβ hL⟩⟩
  have hmaster := reg_lp_master hd hn hβ hp hLβ hL v hNoise hCover hr_lo hr_hi ha_pack
  have ht_le : c_rate * Lβ * (Cnoise * Ccvrsc * R ^ (-(d : ℝ)) * Lβ ^ 2) ^
        (-((β - (s : ℝ)) / (2 * β + (d : ℝ)))) *
      (n : ℝ) ^ (-((β - (s : ℝ)) / (2 * β + (d : ℝ)))) ≤
    R ^ (-((d : ℝ) / p)) * ((2 : ℝ) ^ (-1 - 3 / p) * ((R / 4) ^ d) ^ (1 / p) *
      lpNorm (regBumpG β Lβ v) (ENNReal.ofReal p) volume *
      (36 * Cnoise * regAn d n β Ccvrsc Lβ R) ^ (-((β - (s : ℝ)) / (2 * β + (d : ℝ))))) := by
    have hsc := mul_le_mul_of_nonneg_left hthresh (Real.rpow_nonneg hR.le (-((d : ℝ) / p)))
    rwa [← mul_assoc, ← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero, one_mul] at hsc
  have hscaled := reg_minimax_scale_prob
    (fun f : holderClassScalar d β L Lβ ↦ obsLaw (regObs x f.1) P)
    (fun gHat y f ↦ euclideanLpLoss (scaledCube d R) p (gHat y) (dirDerivVec v f.1))
    (Real.rpow_nonneg hR.le _) ht_le hmaster
  simpa [← mul_assoc] using hscaled

/-! ### 4. Large-sample summary corollary (Corollary B.10) -/

/-- **Corollary B.10**: for `0 < d`, `0 < β`, `1 ≤ p`, and
positive `Lβ`, `Cnoise`, `Ccvrsc`, there exists `C > 0` (independent of `L`, `R`, `s`, `v`, `n`,
`x`, `P`) such that for every `L > 0` and `R > 0`, there exists `n₀ > 0` (independent of `s`, `v`,
`n`, `x`, `P`) above which all three minimax bounds (pointwise, supremum, and normalized `L^p`)
hold simultaneously with probability at least `1 / 4`. -/
theorem regression_simple_lower_bound {d : ℕ} (hd : 0 < d) {β p Lβ Cnoise Ccvrsc : ℝ}
    (hβ : 0 < β) (hp : 1 ≤ p) (hLβ : 0 < Lβ) (hCnoise : 0 < Cnoise) (hCcvrsc : 0 < Ccvrsc) :
    ∃ C : ℝ, 0 < C ∧
      ∀ L : Fin (strictFloorNat β + 1) → ℝ, (∀ k, 0 < L k) → ∀ R : ℝ, 0 < R →
        ∃ n₀ : ℕ, 0 < n₀ ∧
          ∀ {n : ℕ}, n₀ ≤ n → ∀ {s : ℕ}, (s : ℝ) < β →
            ∀ {v : Fin s → EuclideanSpace ℝ (Fin d)}, v ∈ UnitDirections d s →
            ∀ {x : Fin n → EuclideanSpace ℝ (Fin d)}
              {P : Measure (EuclideanSpace ℝ (Fin 1))} [IsProbabilityMeasure P],
            HasNoiseKLBound P Cnoise → HasCoverScaled R x Ccvrsc →
            (∀ x₀ ∈ scaledCube d R,
              (1 / 4 : ℝ) ≤
                ⨅ gHat : (Fin n → EuclideanSpace ℝ (Fin 1)) →
                    (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 1)),
                  ⨆ f : holderClassScalar d β L Lβ,
                    (obsLaw (regObs x f.1) P).real
                      {y | ENNReal.ofReal ((R ^ d / (n : ℝ)) ^
                            ((β - (s : ℝ)) / (2 * β + (d : ℝ)))) ≤
                        ENNReal.ofReal C * pointwiseLoss x₀ (gHat y) (dirDerivVec v f.1)}) ∧
            ((1 / 4 : ℝ) ≤
              ⨅ gHat : (Fin n → EuclideanSpace ℝ (Fin 1)) →
                  (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 1)),
                ⨆ f : holderClassScalar d β L Lβ,
                  (obsLaw (regObs x f.1) P).real
                    {y | ENNReal.ofReal ((R ^ d * Real.log (n : ℝ) / (n : ℝ)) ^
                          ((β - (s : ℝ)) / (2 * β + (d : ℝ)))) ≤
                      ENNReal.ofReal C *
                        supLoss (scaledCube d R) (gHat y) (dirDerivVec v f.1)}) ∧
            ((1 / 4 : ℝ) ≤
              ⨅ gHat : (Fin n → EuclideanSpace ℝ (Fin 1)) →
                  (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 1)),
                ⨆ f : holderClassScalar d β L Lβ,
                  (obsLaw (regObs x f.1) P).real
                    {y | ENNReal.ofReal ((R ^ d / (n : ℝ)) ^
                          ((β - (s : ℝ)) / (2 * β + (d : ℝ)))) ≤
                      ENNReal.ofReal (C * R ^ (-((d : ℝ) / p))) *
                        euclideanLpLoss (scaledCube d R) p (gHat y) (dirDerivVec v f.1)}) := by
  obtain ⟨c_β_pt, hc_β_pt, hpt_d⟩ := regression_pointwise_lower_bound hβ
  obtain ⟨c_rmax_pt, c_n_pt, c_rate_pt, hc_rmax_pt, hc_n_pt, hc_rate_pt, hpt⟩ := hpt_d hd
  obtain ⟨c_rmax_sup, c₁_sup, c₂_sup, c₃_sup, c₄_sup, c_rate_sup,
    hc_rmax_sup, hc₁_sup, hc₂_sup, hc₃_sup, hc₄_sup, hc_rate_sup, hsup⟩ :=
    regression_sup_lower_bound hd hβ
  obtain ⟨c_β_lp, hc_β_lp, hlp_d⟩ := regression_lp_lower_bound hβ
  obtain ⟨c_rmax_lp, c_n_lp, hc_rmax_lp, hc_n_lp, hlp_p⟩ := hlp_d hd
  obtain ⟨c_rate_lp, hc_rate_lp, hlp⟩ := hlp_p hp
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set γ : ℝ := 2 * β + (d : ℝ); have hγ : 0 < γ := by dsimp [γ]; positivity
  let c_min : ℝ := min c_rate_pt (min c_rate_sup c_rate_lp)
  have hc_min : 0 < c_min := lt_min hc_rate_pt (lt_min hc_rate_sup hc_rate_lp)
  let B₀ : ℝ := Cnoise * Ccvrsc * Lβ ^ 2; have hB₀ : 0 < B₀ := by dsimp [B₀]; positivity
  let B₀_max : ℝ := max 1 B₀
  have hB₀_max_pos : 0 < B₀_max := lt_of_lt_of_le zero_lt_one (le_max_left 1 B₀)
  let C : ℝ := (c_min * Lβ)⁻¹ * B₀_max
  have hC_pos : 0 < C := mul_pos (inv_pos.mpr (mul_pos hc_min hLβ)) hB₀_max_pos
  refine ⟨C, hC_pos, fun L hL R hR ↦ ?_⟩
  let r_inf : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun k : Fin (strictFloorNat β + 1) ↦ (L k / Lβ) ^ (1 / (β - (k.1 : ℝ))))
  have hr_inf : 0 < r_inf := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦
    Real.rpow_pos_of_pos (div_pos (hL k) hLβ) _
  let M_pow : ℝ := max (c_β_pt * Cnoise * Lβ ^ 2)
    (max (c_β_lp * Cnoise * Lβ ^ 2) (c₂_sup * Cnoise * Lβ ^ 2))
  let N_pow : ℝ := R ^ d * Ccvrsc⁻¹ * M_pow ^ ((d : ℝ) / (2 * β))
  let rmax_min : ℝ := min c_rmax_pt (min c_rmax_sup c_rmax_lp) * r_inf
  have hrmax_min : 0 < rmax_min :=
    mul_pos (lt_min hc_rmax_pt (lt_min hc_rmax_sup hc_rmax_lp)) hr_inf
  let M_lin : ℝ := max
    (max c_n_pt c_n_lp * Cnoise⁻¹ * Ccvrsc⁻¹ * Lβ ^ (-2 : ℝ) *
      max (R ^ (-2 * β)) (R ^ (d : ℝ) * rmax_min ^ (-γ)))
    (max
      (c₁_sup * max 1 (Cnoise⁻¹ ^ 4 * R ^ (-4 * γ)) * Ccvrsc⁻¹ * Lβ ^ (-2 : ℝ) * R ^ (d : ℝ))
      (c₄_sup * max (Ccvrsc * Lβ ^ 2 * R ^ (-(d : ℝ)))
        (Ccvrsc⁻¹ ^ 2 * Lβ⁻¹ ^ 4 * R ^ (2 * (d : ℝ)))))
  let M_log : ℝ := c₃_sup * Cnoise⁻¹ * Ccvrsc⁻¹ * Lβ ^ (-2 : ℝ) *
    max (R ^ (-2 * β)) (R ^ (d : ℝ) * rmax_min ^ (-γ))
  let N_real : ℝ := max (Real.exp 1) (max N_pow (max M_lin (4 * M_log ^ 2)))
  let n₀ : ℕ := ⌈N_real⌉₊
  have hn₀_pos : 0 < n₀ := by
    have hpos : (0 : ℝ) < (n₀ : ℝ) :=
      (Real.exp_pos 1).trans_le ((le_max_left _ _).trans (Nat.le_ceil N_real))
    exact Nat.cast_pos.mp hpos
  refine ⟨n₀, hn₀_pos, fun {n} hn {s} hs {v} hv {x P} _ hNoise hCover ↦ ?_⟩
  have hn_pos : 0 < n := hn₀_pos.trans_le hn
  have hn_real : N_real ≤ (n : ℝ) := (Nat.le_ceil N_real).trans (by exact_mod_cast hn)
  have hexp_le : Real.exp 1 ≤ (n : ℝ) := (le_max_left _ _).trans hn_real
  have hlog_gt1 : 1 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexp_le
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog_gt1
  have hpow_ge : M_pow ≤ (Ccvrsc * R ^ (-(d : ℝ)) * (n : ℝ)) ^ (2 * β / (d : ℝ)) := by
    have h1 : M_pow ^ ((d : ℝ) / (2 * β)) ≤ Ccvrsc * R ^ (-(d : ℝ)) * (n : ℝ) := by
      have hN : N_pow ≤ (n : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hn_real
      have hR_c : R ^ (-(d : ℝ)) * R ^ d = 1 := by
        rw [← Real.rpow_natCast R d, ← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]
      have := mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ Ccvrsc * R ^ (-(d : ℝ)))
      dsimp [N_pow] at this
      calc M_pow ^ ((d : ℝ) / (2 * β))
          = (Ccvrsc * Ccvrsc⁻¹) * (R ^ (-(d : ℝ)) * R ^ d) * M_pow ^ ((d : ℝ) / (2 * β)) := by
            rw [mul_inv_cancel₀ hCcvrsc.ne', hR_c]; ring
        _ ≤ _ := by linarith
    have hM_pos : 0 < M_pow := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hM_pos.le _) h1
      (by positivity : 0 ≤ 2 * β / (d : ℝ))
    rwa [← Real.rpow_mul hM_pos.le,
      show (d : ℝ) / (2 * β) * (2 * β / (d : ℝ)) = 1 by field_simp [hd_pos.ne', hβ.ne'],
      Real.rpow_one] at h2
  have hlin_ge : M_lin ≤ (n : ℝ) :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn_real
  have hlog_ratio_ge : M_log ≤ (n : ℝ) * (Real.log (n : ℝ))⁻¹ := by
    have h4 : 4 * M_log ^ 2 ≤ (n : ℝ) :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn_real
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
    have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have h2 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt hn_nn]
      linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
    have hle_rt : 2 * M_log ≤ Real.sqrt (n : ℝ) :=
      (abs_le_of_sq_le_sq' (by rw [Real.sq_sqrt hn_nn]; linarith) hsqrt_pos.le).2
    have hM_le : M_log ≤ (n : ℝ) * (2 * Real.sqrt (n : ℝ))⁻¹ := by
      have hdiv : (n : ℝ) * (2 * Real.sqrt (n : ℝ))⁻¹ = Real.sqrt (n : ℝ) / 2 := by
        have hsq := Real.sq_sqrt hn_nn
        field_simp [hsqrt_pos.ne']; linarith
      linarith
    exact hM_le.trans (mul_le_mul_of_nonneg_left (inv_anti₀ hlog_pos hlog_le) hn_nn)
  have hrmax_anti : ∀ {c : ℝ}, min c_rmax_pt (min c_rmax_sup c_rmax_lp) ≤ c →
      (c * r_inf) ^ (-γ) ≤ rmax_min ^ (-γ) := fun hc ↦
    Real.rpow_le_rpow_of_nonpos hrmax_min (mul_le_mul_of_nonneg_right hc hr_inf.le)
      (neg_nonpos.mpr hγ.le)
  set ζ : ℝ := β - (s : ℝ)
  have hC_factor : ∀ {c_r : ℝ}, c_min ≤ c_r → ∀ {q_n : ℝ}, 0 < q_n →
      (R ^ d * q_n⁻¹) ^ (ζ / γ) ≤
        C * (c_r * Lβ * (Cnoise * Ccvrsc * R ^ (-(d : ℝ)) * Lβ ^ 2) ^ (-(ζ / γ)) *
          q_n ^ (-(ζ / γ))) := by
    intro c_r hc_r q_n hq_n
    have hB_rpow : B₀_max⁻¹ ≤ B₀ ^ (-(ζ / γ)) :=
      (inv_le_rpow_neg_ratio (d := d) (s := s) (le_max_left _ _) hβ).trans
        (Real.rpow_le_rpow_of_nonpos hB₀ (le_max_right 1 B₀) (neg_nonpos.mpr (by positivity)))
    have hR_pow : (R ^ (-(d : ℝ))) ^ (-(ζ / γ)) * q_n ^ (-(ζ / γ)) = (R ^ d * q_n⁻¹) ^ (ζ / γ) := by
      rw [← Real.rpow_mul hR.le, show -(d : ℝ) * -(ζ / γ) = (d : ℝ) * (ζ / γ) by ring,
        Real.rpow_mul hR.le, Real.rpow_natCast,
        show q_n ^ (-(ζ / γ)) = (q_n⁻¹) ^ (ζ / γ) by
          rw [Real.inv_rpow hq_n.le, Real.rpow_neg hq_n.le],
        ← Real.mul_rpow (by positivity) (by positivity)]
    rw [show Cnoise * Ccvrsc * R ^ (-(d : ℝ)) * Lβ ^ 2 = B₀ * R ^ (-(d : ℝ)) by dsimp [B₀]; ring,
      Real.mul_rpow hB₀.le (by positivity)]
    have hC1 : C * (c_min * Lβ * B₀_max⁻¹) = 1 := by
      dsimp [C]; field_simp [hc_min.ne', hLβ.ne', hB₀_max_pos.ne']
    calc (R ^ d * q_n⁻¹) ^ (ζ / γ)
        = (C * (c_min * Lβ * B₀_max⁻¹)) * (R ^ d * q_n⁻¹) ^ (ζ / γ) := by rw [hC1, one_mul]
      _ ≤ (C * (c_r * Lβ * B₀ ^ (-(ζ / γ)))) * (R ^ d * q_n⁻¹) ^ (ζ / γ) := by
          have hc_r_pos : 0 < c_r := hc_min.trans_le hc_r
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul_of_nonneg_right hc_r hLβ.le) hB_rpow
              (inv_nonneg.mpr hB₀_max_pos.le) (mul_nonneg hc_r_pos.le hLβ.le)) hC_pos.le)
            (Real.rpow_nonneg (mul_nonneg (pow_nonneg hR.le d) (inv_nonneg.mpr hq_n.le)) _)
      _ = _ := by rw [← hR_pow]; ring
  have hθ₀ : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ holderClassScalar d β L Lβ :=
    const_mem_holderClassScalar (c := (0 : ℝ)) hβ (by rw [abs_zero]; exact (hL 0).le)
      (fun k ↦ (hL k).le) hLβ.le
  have : Nonempty (holderClassScalar d β L Lβ) := ⟨⟨0, hθ₀⟩⟩
  refine ⟨fun x₀ hx₀ ↦ ?_, ?_, ?_⟩
  · refine reg_minimax_scale_prob
      (fun f : holderClassScalar d β L Lβ ↦ obsLaw (regObs x f.1) P)
      (fun gHat y f ↦ pointwiseLoss x₀ (gHat y) (dirDerivVec v f.1)) hC_pos.le
      (t := (R ^ d / (n : ℝ)) ^ (ζ / γ))
      (by
        have hcf := hC_factor (min_le_left _ _) (Nat.cast_pos.mpr hn_pos)
        rwa [← div_eq_mul_inv] at hcf)
      (hpt hs hn_pos hv hL hLβ hNoise hCover ((le_max_left _ _).trans hpow_ge) ?_ x₀ hx₀)
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))
      (by positivity)) (max_le_max le_rfl (mul_le_mul_of_nonneg_left
        (hrmax_anti (min_le_left _ _)) (by positivity))) (by positivity) (by positivity)).trans
      ((le_max_left _ _).trans hlin_ge)
  · refine reg_minimax_scale_prob
      (fun f : holderClassScalar d β L Lβ ↦ obsLaw (regObs x f.1) P)
      (fun gHat y f ↦ supLoss (scaledCube d R) (gHat y) (dirDerivVec v f.1)) hC_pos.le
      (t := (R ^ d * Real.log (n : ℝ) / (n : ℝ)) ^ (ζ / γ))
      (by
        have hcf := hC_factor ((min_le_right _ _).trans (min_le_left _ _))
          (div_pos (Nat.cast_pos.mpr hn_pos) hlog_pos)
        rwa [inv_div, ← mul_div_assoc] at hcf)
      (hsup hs hn_pos hv hL hLβ hNoise hCover
        (((le_max_left _ _).trans (le_max_right _ _)).trans hlin_ge)
        (by calc c₂_sup * Cnoise * Lβ ^ 2 ≤ M_pow := (le_max_right _ _).trans (le_max_right _ _)
              _ ≤ (Ccvrsc * R ^ (-(d : ℝ)) * (n : ℝ)) ^ (2 * β / (d : ℝ)) * 1 := by linarith
              _ ≤ _ := mul_le_mul_of_nonneg_left hlog_gt1 (by positivity))
        ((mul_le_mul_of_nonneg_left (max_le_max le_rfl (mul_le_mul_of_nonneg_left
          (hrmax_anti ((min_le_right _ _).trans (min_le_left _ _))) (by positivity)))
          (by positivity)).trans hlog_ratio_ge)
        (((le_max_right _ _).trans (le_max_right _ _)).trans hlin_ge))
  · have hres := reg_minimax_scale_prob
      (fun f : holderClassScalar d β L Lβ ↦ obsLaw (regObs x f.1) P)
      (fun gHat y f ↦ ENNReal.ofReal (R ^ (-((d : ℝ) / p))) *
        euclideanLpLoss (scaledCube d R) p (gHat y) (dirDerivVec v f.1)) hC_pos.le
      (t := (R ^ d / (n : ℝ)) ^ (ζ / γ))
      (by
        have hcf := hC_factor ((min_le_right _ _).trans (min_le_right _ _))
          (Nat.cast_pos.mpr hn_pos)
        rw [← div_eq_mul_inv] at hcf; exact hcf)
      (hlp hs hn_pos hv hL hLβ hNoise hCover
        (((le_max_left _ _).trans (le_max_right _ _)).trans hpow_ge) ?_)
    · refine hres.trans_eq ?_
      congr 1; funext gHat; congr 1; funext f; congr 1; ext y
      change (ENNReal.ofReal ((R ^ d / (n : ℝ)) ^ (ζ / γ)) ≤ ENNReal.ofReal C * _) ↔
        (ENNReal.ofReal ((R ^ d / (n : ℝ)) ^ (ζ / γ)) ≤
          ENNReal.ofReal (C * R ^ (-((d : ℝ) / p))) * _)
      rw [← mul_assoc, ENNReal.ofReal_mul hC_pos.le]
    · exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))
        (by positivity)) (max_le_max le_rfl (mul_le_mul_of_nonneg_left
          (hrmax_anti ((min_le_right _ _).trans (min_le_right _ _))) (by positivity)))
        (by positivity) (by positivity)).trans ((le_max_left _ _).trans hlin_ge)

/-! ### 5. Counterexamples for documented Theorem B.9 discrepancies -/

/-- **Counterexample to omitting `k = 0` from `r_max` in Theorem B.9**: with `d = 1`, `β = 1`,
`s = 0` (`ℓ = strictFloorNat 1 = 0`, so `{1, …, ℓ} = ∅` drops the `L_0` constraint), `R = 1`,
standard Gaussian noise `N(0, 1)` (`Cnoise = 1 / 2`), and the 1D grid `scaledGrid1D n 1`
(`HasCoverScaled 1 _ 4`), for any positive constants `c_β, c_n, c_rate > 0` there exist `n > 0`
and `L_0 > 0` satisfying both `n`-conditions (with `r_max` omitted) while the zero estimator
`gHat = 0` achieves deterministic error `≤ L_0 < C n^{-1/3}` and hence minimax tail probability
`0 < 1 / 4`. -/
theorem not_regression_pointwise_without_k_zero :
    ¬ (∃ c_β c_n c_rate : ℝ, 0 < c_β ∧ 0 < c_n ∧ 0 < c_rate ∧
      ∀ {n : ℕ}, 0 < n → ∀ {L : Fin (strictFloorNat 1 + 1) → ℝ}, (∀ k, 0 < L k) →
        ∀ {Lβ R Cnoise Ccvrsc : ℝ}, 0 < Lβ →
        ∀ {x : Fin n → EuclideanSpace ℝ (Fin 1)}
          {P : Measure (EuclideanSpace ℝ (Fin 1))} [IsProbabilityMeasure P],
        HasNoiseKLBound P Cnoise → HasCoverScaled R x Ccvrsc →
        let C := c_rate * Lβ * (Cnoise * Ccvrsc * R ^ (-(1 : ℝ)) * Lβ ^ 2) ^ (-(1 / 3 : ℝ))
        c_β * Cnoise * Lβ ^ 2 ≤ (Ccvrsc * R ^ (-(1 : ℝ)) * (n : ℝ)) ^ (2 : ℝ) →
        c_n * Cnoise⁻¹ * Ccvrsc⁻¹ * Lβ ^ (-2 : ℝ) * R ^ (-2 : ℝ) ≤ (n : ℝ) →
        ∀ x₀ ∈ scaledCube 1 R,
          (1 / 4 : ℝ) ≤
            ⨅ gHat : (Fin n → EuclideanSpace ℝ (Fin 1)) →
                (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
              ⨆ f : holderClassScalar 1 1 L Lβ,
                (obsLaw (regObs x f.1) P).real
                  {y | ENNReal.ofReal (C * (n : ℝ) ^ (-(1 / 3 : ℝ))) ≤
                    pointwiseLoss x₀ (gHat y) (dirDerivVec Fin.elim0 f.1)}) := by
  rintro ⟨c_β, c_n, c_rate, hc_β, hc_n, hc_rate, hthm⟩
  let n : ℕ := max 1 (max ⌈Real.sqrt (c_β / 2) / 4⌉₊ ⌈c_n / 2⌉₊)
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  let C : ℝ := c_rate * 1 * ((1 / 2 : ℝ) * 4 * (1 : ℝ) ^ (-(1 : ℝ)) * 1 ^ 2) ^ (-(1 / 3 : ℝ))
  have hC : 0 < C := by dsimp [C]; positivity
  let thresh : ℝ := C * (n : ℝ) ^ (-(1 / 3 : ℝ))
  have hthresh : 0 < thresh := mul_pos hC (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
  let L : Fin (strictFloorNat 1 + 1) → ℝ := fun _ ↦ thresh / 2
  have hL : ∀ k, 0 < L k := fun _ ↦ half_pos hthresh
  have hcond1 : c_β * (1 / 2 : ℝ) * 1 ^ 2 ≤ (4 * (1 : ℝ) ^ (-(1 : ℝ)) * (n : ℝ)) ^ (2 : ℝ) := by
    have hn1 : Real.sqrt (c_β / 2) / 4 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _))
    have h4n : Real.sqrt (c_β / 2) ≤ 4 * (n : ℝ) := by linarith
    have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (c_β / 2)]) h4n
    rw [Real.sq_sqrt (by positivity)] at hsq
    rw [Real.one_rpow, mul_one, Real.rpow_two]; linarith
  have hcond2 : c_n * (1 / 2 : ℝ)⁻¹ * (4 : ℝ)⁻¹ * (1 : ℝ) ^ (-2 : ℝ) * (1 : ℝ) ^ (-2 : ℝ) ≤
      (n : ℝ) := by
    have hn2 : c_n / 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))
    simpa [Real.one_rpow] using (by linarith : c_n * 2 * 4⁻¹ ≤ (n : ℝ))
  have hbound := hthm hn hL zero_lt_one (hasNoiseKLBound_multivariateGaussian_one 1)
    (hasCoverScaled_scaledGrid1D hn zero_lt_one) hcond1 hcond2 0 (by simp)
  have hθ₀ : (0 : EuclideanSpace ℝ (Fin 1) → ℝ) ∈ holderClassScalar 1 1 L 1 :=
    const_mem_holderClassScalar (c := (0 : ℝ)) zero_lt_one (by rw [abs_zero]; exact (hL 0).le)
      (fun k ↦ (hL k).le) zero_le_one
  have : Nonempty (holderClassScalar 1 1 L 1) := ⟨⟨0, hθ₀⟩⟩
  have hbdd : BddBelow (Set.range fun gHat : (Fin n → EuclideanSpace ℝ (Fin 1)) →
      (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) ↦
      ⨆ f : holderClassScalar 1 1 L 1, (obsLaw (regObs (scaledGrid1D n 1) f.1)
        (multivariateGaussian 0 1)).real {y | ENNReal.ofReal thresh ≤
          pointwiseLoss 0 (gHat y) (dirDerivVec Fin.elim0 f.1)}) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact Real.iSup_nonneg fun _ ↦ measureReal_nonneg⟩
  have hzero : (⨆ f : holderClassScalar 1 1 L 1, (obsLaw (regObs (scaledGrid1D n 1) f.1)
      (multivariateGaussian 0 1)).real {y | ENNReal.ofReal thresh ≤
        pointwiseLoss 0 (0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
          (dirDerivVec Fin.elim0 f.1)}) ≤ 0 := by
    refine ciSup_le fun f ↦ ?_
    have hf0 : |f.1 0| ≤ thresh / 2 := by
      have hj := (mem_holderClassScalar_iff.mp f.2).2 0
      rw [Fin.val_zero, Nat.cast_zero, mem_holderSeminormClass_zero_iff] at hj
      exact hj 0
    have hempty : {y : Fin n → EuclideanSpace ℝ (Fin 1) | ENNReal.ofReal thresh ≤
        pointwiseLoss 0 (0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
          (dirDerivVec Fin.elim0 f.1)} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
        pointwiseLoss_eq_ofReal_norm, Pi.zero_apply, zero_sub, norm_neg, norm_dirDerivVec,
        iteratedDirDeriv_def, iteratedFDeriv_zero_apply]
      exact (ENNReal.ofReal_lt_ofReal_iff hthresh).mpr (by linarith)
    rw [hempty, measureReal_empty]
  linarith [hbound.trans ((ciInf_le hbdd (fun _ ↦ 0)).trans hzero)]

private lemma eval_regObs_gaussian_law {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 1))
    (f : EuclideanSpace ℝ (Fin 1) → ℝ) (i : Fin n) :
    MeasurePreserving (fun y : Fin n → EuclideanSpace ℝ (Fin 1) ↦ (y i).ofLp 0)
      (obsLaw (regObs x f) (multivariateGaussian 0 1)) (gaussianReal (f (x i)) 1) := by
  rw [obsLaw_def]
  have h1 := measurePreserving_eval (fun k : Fin n ↦
    shiftMeasure (regObs x f k) (multivariateGaussian 0 1)) i
  have h2 : MeasurePreserving (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0)
      (shiftMeasure (regObs x f i) (multivariateGaussian 0 1)) (gaussianReal (f (x i)) 1) := by
    rw [shiftMeasure_multivariateGaussian, add_zero]
    convert measurePreserving_eval_multivariateGaussian (μ := regObs x f i)
      (S := (1 : Matrix (Fin 1) (Fin 1) ℝ)) Matrix.PosDef.one.posSemidef (i := (0 : Fin 1))
      using 2 <;> simp [regObs_apply]
  exact h2.comp h1

private lemma hist_bin_sup_tail_le {K m : ℕ} (hK : 0 < K) (hm : 0 < m)
    {ε α₀ c₃ : ℝ} (hε : 0 < ε) (hα₀ : 0 < α₀) (_hc₃ : 0 < c₃)
    (hK_inv : (K : ℝ)⁻¹ ≤ α₀ / 3)
    (_hε_sq : ε ^ 2 = c₃ / 2 * Real.log ((K * m : ℕ) : ℝ) / ((K * m : ℕ) : ℝ))
    (ht_le : 3 * (K : ℝ) / Real.sqrt ((K * m : ℕ) : ℝ) ≤ α₀ * ε / 3)
    (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    (hf_lip : ∀ x₁ x₂ : EuclideanSpace ℝ (Fin 1), |f x₁ - f x₂| ≤ ε * ‖x₁ - x₂‖) :
    let n := K * m
    let binOf (w : EuclideanSpace ℝ (Fin 1)) : Fin K :=
      ⟨min (K - 1) ⌊(K : ℝ) * w.ofLp 0⌋₊,
        Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hK zero_lt_one)⟩
    let idx (b : Fin K) (j : Fin m) : Fin n :=
      ⟨b.1 * m + j.1, by
        have : b.1 * m + j.1 < (b.1 + 1) * m := by nlinarith [j.2]
        exact this.trans_le (Nat.mul_le_mul_right m (Nat.succ_le_of_lt b.2))⟩
    let Z (b : Fin K) (y : Fin n → EuclideanSpace ℝ (Fin 1)) : ℝ :=
      (m : ℝ)⁻¹ * ∑ j : Fin m, (y (idx b j)).ofLp 0
    let gHat (y : Fin n → EuclideanSpace ℝ (Fin 1)) (w : EuclideanSpace ℝ (Fin 1)) :
        EuclideanSpace ℝ (Fin 1) :=
      scalarToFin1 (Z (binOf w) y)
    (obsLaw (regObs (scaledGrid1D n 1) f) (multivariateGaussian 0 1)).real
      {y | ENNReal.ofReal (α₀ * ε) ≤
        supLoss (scaledCube 1 1) (gHat y) (dirDerivVec Fin.elim0 f)} ≤ 1 / 9 := by
  intro n binOf idx Z gHat
  let μ := obsLaw (regObs (scaledGrid1D n 1) f) (multivariateGaussian 0 1)
  have hK_real : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hm_pos' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn : 0 < n := Nat.mul_pos hK hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_eq : (n : ℝ) = (K : ℝ) * (m : ℝ) := by dsimp [n]; push_cast; ring
  let μBin (b : Fin K) : ℝ := (m : ℝ)⁻¹ * ∑ j : Fin m, f (scaledGrid1D n 1 (idx b j))
  have hbias : ∀ w ∈ scaledCube 1 1, |μBin (binOf w) - f w| ≤ α₀ * ε / 3 := by
    intro w hw
    have hw0 := (mem_scaledCube_iff.mp hw) 0
    set b := binOf w
    have hdist_j : ∀ j : Fin m, ‖scaledGrid1D n 1 (idx b j) - w‖ ≤ (K : ℝ)⁻¹ := by
      intro j
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, PiLp.sub_apply, scaledGrid1D_ofLp, mul_one,
        Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      have hx_lo : (b.1 : ℝ) / (K : ℝ) ≤ ((idx b j).1 : ℝ) / (n : ℝ) := by
        dsimp [idx]; rw [hn_eq, div_le_div_iff₀ hK_real (by positivity)]
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j.1]
      have hx_hi : ((idx b j).1 : ℝ) / (n : ℝ) ≤ ((b.1 : ℝ) + 1) / (K : ℝ) := by
        dsimp [idx]; rw [hn_eq, div_le_div_iff₀ (by positivity) hK_real]
        have : (j.1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast j.2.le
        push_cast; nlinarith
      have hw_lo : (b.1 : ℝ) / (K : ℝ) ≤ w.ofLp 0 := by
        rw [div_le_iff₀ hK_real]
        have hle_fl : b.1 ≤ ⌊(K : ℝ) * w.ofLp 0⌋₊ := min_le_right _ _
        exact ((by exact_mod_cast hle_fl : (b.1 : ℝ) ≤ (⌊(K : ℝ) * w.ofLp 0⌋₊ : ℝ)).trans
          (Nat.floor_le (mul_nonneg hK_real.le hw0.1))).trans_eq (mul_comm _ _)
      have hw_hi : w.ofLp 0 ≤ ((b.1 : ℝ) + 1) / (K : ℝ) := by
        rw [le_div_iff₀ hK_real]
        by_cases hlt : ⌊(K : ℝ) * w.ofLp 0⌋₊ < K - 1
        · have hb_eq : b.1 = ⌊(K : ℝ) * w.ofLp 0⌋₊ := min_eq_right hlt.le
          rw [hb_eq]; linarith [Nat.lt_floor_add_one ((K : ℝ) * w.ofLp 0)]
        · have hb_eq : b.1 = K - 1 := min_eq_left (not_lt.mp hlt)
          have hk1 : ((b.1 : ℝ) + 1) = (K : ℝ) := by
            rw [hb_eq]; exact_mod_cast Nat.sub_add_cancel hK
          rw [hk1]; nlinarith [hw0.2]
      have hbin_len : ((b.1 : ℝ) + 1) / (K : ℝ) - (b.1 : ℝ) / (K : ℝ) = (K : ℝ)⁻¹ := by
        field_simp [hK_real.ne']; ring
      rw [abs_le]; constructor <;> linarith
    have havg : |μBin b - f w| ≤
        (m : ℝ)⁻¹ * ∑ j : Fin m, |f (scaledGrid1D n 1 (idx b j)) - f w| := by
      have hrew : μBin b - f w =
          (m : ℝ)⁻¹ * ∑ j : Fin m, (f (scaledGrid1D n 1 (idx b j)) - f w) := by
        dsimp [μBin]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hm_pos'.ne']
      rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hm_pos')]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hm_pos'.le)
    have hterm : ∑ j : Fin m, |f (scaledGrid1D n 1 (idx b j)) - f w| ≤
        (m : ℝ) * (ε * (K : ℝ)⁻¹) := by
      calc _ ≤ ∑ _j : Fin m, ε * (K : ℝ)⁻¹ := Finset.sum_le_sum fun j _ ↦
            (hf_lip _ _).trans (mul_le_mul_of_nonneg_left (hdist_j j) hε.le)
        _ = (m : ℝ) * (ε * (K : ℝ)⁻¹) := by simp
    calc |μBin b - f w|
        ≤ (m : ℝ)⁻¹ * ((m : ℝ) * (ε * (K : ℝ)⁻¹)) :=
          havg.trans (mul_le_mul_of_nonneg_left hterm (by positivity))
      _ = ε * (K : ℝ)⁻¹ := inv_mul_cancel_left₀ hm_pos'.ne' _
      _ ≤ ε * (α₀ / 3) := mul_le_mul_of_nonneg_left hK_inv hε.le
      _ = α₀ * ε / 3 := by ring
  let t : ℝ := 3 * (K : ℝ) / Real.sqrt (n : ℝ)
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hsub : {y | ENNReal.ofReal (α₀ * ε) ≤
      supLoss (scaledCube 1 1) (gHat y) (dirDerivVec Fin.elim0 f)} ⊆
      ⋃ b : Fin K, {y | t ≤ |Z b y - μBin b|} := by
    intro y hy; by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have hsup_lt : supLoss (scaledCube 1 1) (gHat y) (dirDerivVec Fin.elim0 f) ≤
        ENNReal.ofReal (2 / 3 * (α₀ * ε)) := by
      rw [supLoss_def]; refine iSup₂_le fun w hw ↦ ?_
      rw [edist_dist, dist_eq_norm, dirDerivVec_def, iteratedDirDeriv_def,
        iteratedFDeriv_zero_apply]
      dsimp only [gHat]; rw [← scalarToFin1_sub, norm_scalarToFin1]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := abs_sub_le (Z (binOf w) y) (μBin (binOf w)) (f w)
      linarith [hnot (binOf w), hbias w hw, ht_le]
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hy.trans hsup_lt)
    linarith [mul_pos hα₀ hε]
  have hcheb : ∀ b : Fin K,
      μ {y | t ≤ |Z b y - μBin b|} ≤ ENNReal.ofReal (1 / (9 * (K : ℝ))) := by
    intro b
    let Xj : Fin m → (Fin n → EuclideanSpace ℝ (Fin 1)) → ℝ :=
      fun j y ↦ (m : ℝ)⁻¹ * (y (idx b j)).ofLp 0
    have hcoord : ∀ j : Fin m, MeasurePreserving (fun y ↦ (y (idx b j)).ofLp 0) μ
        (gaussianReal (f (scaledGrid1D n 1 (idx b j))) 1) := fun j ↦
      eval_regObs_gaussian_law (scaledGrid1D n 1) f (idx b j)
    have hmem_coord : ∀ j : Fin m, MemLp (fun y ↦ (y (idx b j)).ofLp 0) 2 μ := fun j ↦ by
      simpa using (memLp_id_gaussianReal (2 : ℝ≥0)).comp_measurePreserving (hcoord j)
    have hmem_Xj : ∀ j : Fin m, MemLp (Xj j) 2 μ := fun j ↦ (hmem_coord j).const_mul _
    have hZ_eq : Z b = ∑ j : Fin m, Xj j := by ext y; simp [Z, Xj, Finset.mul_sum]
    have hmem_Z : MemLp (Z b) 2 μ := by
      rw [hZ_eq]; exact memLp_finsetSum' _ fun j _ ↦ hmem_Xj j
    have hint_Z : ∫ y, Z b y ∂μ = μBin b := by
      rw [hZ_eq, show (fun y ↦ (∑ j : Fin m, Xj j) y) = fun y ↦ ∑ j : Fin m, Xj j y by ext; simp,
        integral_finsetSum _ fun j _ ↦ (hmem_Xj j).integrable one_le_two]
      simp only [Xj, integral_const_mul, ← Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc ∫ y, (y (idx b j)).ofLp 0 ∂μ
          = ∫ x : ℝ, x ∂(Measure.map (fun y ↦ (y (idx b j)).ofLp 0) μ) :=
            (integral_map (hcoord j).measurable.aemeasurable aestronglyMeasurable_id).symm
        _ = ∫ x : ℝ, x ∂gaussianReal (f (scaledGrid1D n 1 (idx b j))) 1 := by
            rw [(hcoord j).map_eq]
        _ = f (scaledGrid1D n 1 (idx b j)) := integral_id_gaussianReal
    have hindep :
        Set.Pairwise (↑(Finset.univ : Finset (Fin m))) fun j₁ j₂ ↦ Xj j₁ ⟂ᵢ[μ] Xj j₂ := by
      intro j₁ _ j₂ _ hne
      have hinj : idx b j₁ ≠ idx b j₂ := fun heq ↦ hne (Fin.ext (by
        have := congrArg Fin.val heq; dsimp [idx] at this; omega))
      have hmeas : ∀ _k : Fin n, AEMeasurable
          (fun w : EuclideanSpace ℝ (Fin 1) ↦ (m : ℝ)⁻¹ * w.ofLp 0)
          (shiftMeasure (regObs (scaledGrid1D n 1) f _k) (multivariateGaussian 0 1)) :=
        fun _ ↦ (continuous_const.mul
          (EuclideanSpace.proj (0 : Fin 1)).continuous).measurable.aemeasurable
      have hi := iIndepFun_pi hmeas
      simpa [μ, obsLaw_def, Xj] using hi.indepFun hinj
    have hvar_Z : Var[Z b; μ] = (m : ℝ)⁻¹ := by
      rw [hZ_eq, IndepFun.variance_sum (fun j _ ↦ hmem_Xj j) hindep]
      have hvar_j : ∀ j : Fin m, Var[Xj j; μ] = (m : ℝ)⁻¹ ^ 2 := fun j ↦ by
        have hvm := variance_map (X := (id : ℝ → ℝ)) (μ := μ)
          (Y := fun y ↦ (y (idx b j)).ofLp 0)
          measurable_id.aemeasurable (hcoord j).measurable.aemeasurable
        rw [(hcoord j).map_eq, variance_id_gaussianReal] at hvm
        rw [show Xj j = fun y ↦ (m : ℝ)⁻¹ * (y (idx b j)).ofLp 0 from rfl, variance_const_mul]
        change (m : ℝ)⁻¹ ^ 2 * Var[id ∘ fun y ↦ (y (idx b j)).ofLp 0; μ] = (m : ℝ)⁻¹ ^ 2
        rw [← hvm]; simp
      simp only [hvar_j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_pos'.ne']
    have hcheb0 := meas_ge_le_variance_div_sq hmem_Z ht_pos
    rw [hint_Z, hvar_Z] at hcheb0
    refine hcheb0.trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp [t]; rw [div_pow, Real.sq_sqrt hn_pos.le, hn_eq]
    exact le_of_eq (by field_simp [hK_real.ne', hm_pos'.ne']; ring)
  have htot : μ {y | ENNReal.ofReal (α₀ * ε) ≤
      supLoss (scaledCube 1 1) (gHat y) (dirDerivVec Fin.elim0 f)} ≤
      ENNReal.ofReal (1 / 9) := by
    calc μ _ ≤ μ (⋃ b : Fin K, {y | t ≤ |Z b y - μBin b|}) := measure_mono hsub
      _ ≤ ∑ b : Fin K, μ {y | t ≤ |Z b y - μBin b|} := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _b : Fin K, ENNReal.ofReal (1 / (9 * (K : ℝ))) := Finset.sum_le_sum fun b _ ↦ hcheb b
      _ = ENNReal.ofReal ((K : ℝ) * (1 / (9 * (K : ℝ)))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (1 / 9) := by congr 1; field_simp [hK_real.ne']
  rw [measureReal_def]
  change (μ {y | ENNReal.ofReal (α₀ * ε) ≤
    supLoss (scaledCube 1 1) (gHat y) (dirDerivVec Fin.elim0 f)}).toReal ≤ 1 / 9
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htot).trans_eq
    (ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 9))

private lemma not_reg_sup_eps_le_crmax {n : ℕ} {c_rmax c₃ ε : ℝ} (hc_rmax : 0 < c_rmax)
    (hc₃ : 0 < c₃) (_hε_pos : 0 < ε) (hn_pos : 0 < (n : ℝ)) (hlog_pos : 0 < Real.log (n : ℝ))
    (hlog_ge12 : 12 ≤ Real.log (n : ℝ)) (hlog_c : c₃ / 2 * (c_rmax⁻¹ ^ 3 + 1) ≤ Real.log (n : ℝ))
    (hε_sq : ε ^ 2 = c₃ / 2 * Real.log (n : ℝ) / (n : ℝ)) : ε ≤ c_rmax := by
  have hlog_sq : Real.log (n : ℝ) / (n : ℝ) ≤ (Real.log (n : ℝ))⁻¹ := by
    rw [div_le_iff₀ hn_pos, inv_mul_eq_div, le_div_iff₀ hlog_pos]
    have h4 := Real.sum_le_exp_of_nonneg hlog_pos.le 4
    rw [Real.exp_log hn_pos] at h4
    have hterm : (Real.log (n : ℝ)) ^ 3 / (Nat.factorial 3 : ℝ) ≤
        ∑ i ∈ Finset.range 4, (fun i ↦ (Real.log (n : ℝ)) ^ i / (Nat.factorial i : ℝ)) i :=
      Finset.single_le_sum (f := fun i ↦ (Real.log (n : ℝ)) ^ i / (Nat.factorial i : ℝ))
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by omega))
    have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac3] at hterm
    have hcube : Real.log (n : ℝ) ^ 2 ≤ (Real.log (n : ℝ)) ^ 3 / 6 := by nlinarith only [hlog_ge12]
    rw [← sq]; exact hcube.trans (hterm.trans h4)
  have h2 : c₃ / 2 * Real.log (n : ℝ) / (n : ℝ) ≤ c₃ / 2 * (Real.log (n : ℝ))⁻¹ := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hlog_sq (by positivity)
  have h3 : c₃ / 2 * (Real.log (n : ℝ))⁻¹ ≤ c_rmax ^ 2 := by
    rw [mul_inv_le_iff₀ hlog_pos]
    have hpow : c_rmax ^ 2 * c_rmax⁻¹ ^ 3 = c_rmax⁻¹ := by field_simp [hc_rmax.ne']
    have h5 : c₃ / 2 * (c_rmax ^ 2 + c_rmax⁻¹) = c_rmax ^ 2 * (c₃ / 2 * (c_rmax⁻¹ ^ 3 + 1)) := by
      calc c₃ / 2 * (c_rmax ^ 2 + c_rmax⁻¹)
          = c₃ / 2 * (c_rmax ^ 2 + c_rmax ^ 2 * c_rmax⁻¹ ^ 3) := by rw [hpow]
        _ = c_rmax ^ 2 * (c₃ / 2 * (c_rmax⁻¹ ^ 3 + 1)) := by ring
    have h6 : 1 ≤ c_rmax ^ 2 + c_rmax⁻¹ := by
      rcases le_or_gt 1 c_rmax with hle | hlt
      · have hsq : 1 ≤ c_rmax ^ 2 := by nlinarith only [hle]
        linarith only [hsq, inv_pos.mpr hc_rmax]
      · have hinv : 1 < c_rmax⁻¹ := one_lt_inv_iff₀.mpr ⟨hc_rmax, hlt⟩
        linarith only [hinv, sq_nonneg c_rmax]
    have h7 : c_rmax ^ 2 * (c₃ / 2 * (c_rmax⁻¹ ^ 3 + 1)) ≤ c_rmax ^ 2 * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_c (sq_nonneg c_rmax)
    exact (le_of_eq (mul_one (c₃ / 2)).symm).trans
      ((mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ c₃ / 2)).trans (h5.symm ▸ h7))
  exact (abs_le_of_sq_le_sq' (by linarith only [hε_sq, h2, h3]) hc_rmax.le).2

private lemma not_reg_sup_conds {n : ℕ} {c_rmax c₁ c₂ c₃ c₄ ε : ℝ}
    (hc_rmax : 0 < c_rmax) (_hc₁ : 0 < c₁) (_hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (_hc₄ : 0 < c₄)
    (hε_pos : 0 < ε) (hn_pos : 0 < (n : ℝ)) (hlog_pos : 0 < Real.log (n : ℝ))
    (hlog_ge12 : 12 ≤ Real.log (n : ℝ)) (hn13 : 13 ≤ (n : ℝ))
    (hlog1 : c₁ * max 1 ((1 / 2 : ℝ) ^ 4) / (2 * c₃) ≤ Real.log (n : ℝ))
    (hlog_c : c₃ / 2 * (c_rmax⁻¹ ^ 3 + 1) ≤ Real.log (n : ℝ))
    (hlog2 : c₂ / 32 ≤ Real.log (n : ℝ)) (hlog4 : 16 * c₄ ≤ Real.log (n : ℝ))
    (hε_sq : ε ^ 2 = c₃ / 2 * Real.log (n : ℝ) / (n : ℝ)) :
    c₁ * max 1 ((1 / 2 : ℝ) ^ 4 * (1 : ℝ) ^ (12 : ℝ)) * (4 : ℝ)⁻¹ * ε ^ (-2 : ℝ) * 1 ≤
        (n : ℝ) ∧
      c₂ * (1 / 2 : ℝ) * ε ^ 2 ≤
        (4 * (1 : ℝ) ^ (-(1 : ℝ)) * (n : ℝ)) ^ (2 : ℝ) * Real.log (n : ℝ) ∧
      c₃ * (1 / 2 : ℝ)⁻¹ * (4 : ℝ)⁻¹ * ε ^ (-2 : ℝ) *
        max ((1 : ℝ) ^ (-2 : ℝ)) ((1 : ℝ) * (c_rmax * (1 / ε)) ^ (-3 : ℝ)) ≤
        (n : ℝ) * (Real.log (n : ℝ))⁻¹ ∧
      c₄ * (4 : ℝ) ^ 2 * ε ^ 4 * (1 : ℝ) ^ (-2 : ℝ) ≤ (n : ℝ) := by
  have hn_ge_log : Real.log (n : ℝ) ≤ (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
  have hcs : c₃ / 2 ≤ Real.log (n : ℝ) := by
    nlinarith [pow_nonneg (inv_nonneg.mpr hc_rmax.le) 3]
  have hε_inv2 : ε ^ (-2 : ℝ) = 2 * (n : ℝ) / (c₃ * Real.log (n : ℝ)) := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hε_pos.le, Real.rpow_natCast, hε_sq]
    field_simp [hc₃.ne', hlog_pos.ne', hn_pos.ne']
  have hrmax_ge1 : 1 ≤ c_rmax * (1 / ε) := by
    rw [one_div, le_mul_inv_iff₀ hε_pos, one_mul]
    exact not_reg_sup_eps_le_crmax hc_rmax hc₃ hε_pos hn_pos hlog_pos hlog_ge12 hlog_c hε_sq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.one_rpow, mul_one, mul_one, hε_inv2]
    have h1 := (div_le_iff₀ (by positivity : 0 < 2 * c₃)).mp hlog1
    have h2 : c₁ * max 1 ((1 / 2 : ℝ) ^ 4) * 4⁻¹ * (2 * (n : ℝ) / (c₃ * Real.log (n : ℝ))) =
        (c₁ * max 1 ((1 / 2 : ℝ) ^ 4) / (2 * c₃ * Real.log (n : ℝ))) * (n : ℝ) := by
      field_simp [hc₃.ne', hlog_pos.ne']; ring
    rw [h2]; exact mul_le_of_le_one_left hn_pos.le ((div_le_one (by positivity)).mpr (by linarith))
  · rw [Real.one_rpow, mul_one, Real.rpow_two, hε_sq]
    have hdiv : c₃ / 2 * Real.log (n : ℝ) / (n : ℝ) ≤ Real.log (n : ℝ) := by
      rw [div_le_iff₀ hn_pos]
      calc c₃ / 2 * Real.log (n : ℝ)
          ≤ Real.log (n : ℝ) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hcs hlog_pos.le
        _ ≤ Real.log (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hn_ge_log hlog_pos.le
    have hmul : c₂ / 2 * (c₃ / 2 * Real.log (n : ℝ) / (n : ℝ)) ≤ c₂ / 2 * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_left hdiv (by positivity)
    have h2n : c₂ / 2 * Real.log (n : ℝ) ≤ 16 * (n : ℝ) ^ 2 * Real.log (n : ℝ) := by
      have hn12 : 12 ≤ (n : ℝ) := hlog_ge12.trans hn_ge_log
      have hsq : c₂ / 2 ≤ 16 * (n : ℝ) ^ 2 := by
        have hc2 : c₂ / 2 ≤ 16 * Real.log (n : ℝ) := by linarith only [hlog2]
        have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn12]
        exact hc2.trans (mul_le_mul_of_nonneg_left (hn_ge_log.trans hn_le_sq) (by norm_num))
      exact mul_le_mul_of_nonneg_right hsq hlog_pos.le
    calc c₂ * (1 / 2 : ℝ) * (c₃ / 2 * Real.log (n : ℝ) / (n : ℝ))
        = c₂ / 2 * (c₃ / 2 * Real.log (n : ℝ) / (n : ℝ)) := by ring
      _ ≤ c₂ / 2 * Real.log (n : ℝ) := hmul
      _ ≤ 16 * (n : ℝ) ^ 2 * Real.log (n : ℝ) := h2n
      _ = (4 * (n : ℝ)) ^ 2 * Real.log (n : ℝ) := by ring
  · have hmax1 : max ((1 : ℝ) ^ (-2 : ℝ)) ((1 : ℝ) * (c_rmax * (1 / ε)) ^ (-3 : ℝ)) = 1 := by
      rw [Real.one_rpow, one_mul, max_eq_left]
      exact Real.rpow_le_one_of_one_le_of_nonpos hrmax_ge1 (by norm_num)
    rw [hmax1, mul_one, hε_inv2]
    exact le_of_eq (by field_simp [hc₃.ne', hlog_pos.ne']; ring)
  · have hε4 : ε ^ 4 ≤ (Real.log (n : ℝ)) ^ 4 / (n : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hε_sq]
      have hle : c₃ / 2 * Real.log (n : ℝ) / (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 / (n : ℝ) := by
        gcongr; nlinarith only [hcs, hlog_pos]
      exact (pow_le_pow_left₀ (by positivity) hle 2).trans_eq (by ring)
    have hlog_pow5 : (Real.log (n : ℝ)) ^ 5 ≤ (n : ℝ) ^ 3 := by
      have h5 : (Real.log (n : ℝ)) ^ 5 / 120 ≤ (n : ℝ) := by
        have hsum := Real.sum_le_exp_of_nonneg hlog_pos.le 6
        rw [Real.exp_log hn_pos] at hsum
        have hterm : (Real.log (n : ℝ)) ^ 5 / (Nat.factorial 5 : ℝ) ≤
            ∑ i ∈ Finset.range 6, (fun i ↦ (Real.log (n : ℝ)) ^ i / (Nat.factorial i : ℝ)) i :=
          Finset.single_le_sum (f := fun i ↦ (Real.log (n : ℝ)) ^ i / (Nat.factorial i : ℝ))
            (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by omega))
        have h120 : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
        linarith only [hterm, hsum, h120]
      have hn120 : (120 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn13]
      nlinarith only [h5, hn120, hn_pos]
    rw [Real.one_rpow, mul_one]
    have h1 : c₄ * 4 ^ 2 * ε ^ 4 ≤ Real.log (n : ℝ) * ((Real.log (n : ℝ)) ^ 4 / (n : ℝ) ^ 2) :=
      mul_le_mul (by linarith) hε4 (by positivity) hlog_pos.le
    rw [show Real.log (n : ℝ) * ((Real.log (n : ℝ)) ^ 4 / (n : ℝ) ^ 2) =
      (Real.log (n : ℝ)) ^ 5 / (n : ℝ) ^ 2 by ring] at h1
    exact h1.trans ((div_le_iff₀ (sq_pos_of_pos hn_pos)).mpr (by linarith))

/-- **Counterexample to the printed Theorem B.9(ii) sample-size conditions**: with `d = 1`, `β = 1`,
`s = 0`, `R = 1`, standard Gaussian noise `N(0, 1)` (`Cnoise = 1 / 2`), 1D regular grid
`scaledGrid1D n 1` (`HasCoverScaled 1 _ 4`), and `L_0 = 1`, the printed conditions (lines 614, 616,
620, 624 of `sec_app_master.tex`) allow arbitrarily small `Lβ = ε > 0` with
`n ≈ (c₃ / 2) ε^{-2} log n`. At that scale every `f ∈ Σ(1; 1, ε)` is `ε`-Lipschitz on `[0, 1]`, so a
`K`-bin histogram estimator achieves worst-case sup-loss tail probability `≤ 1 / 9 < 1 / 4` at the
printed threshold `C (n / log n)^{-1/3} = α₀ ε`, refuting the printed `≥ 1 / 4` bound. -/
theorem not_regression_sup_of_printed_conds :
    ¬ (∃ c_rmax c₁ c₂ c₃ c₄ c_rate : ℝ,
      0 < c_rmax ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧ 0 < c_rate ∧
      ∀ {n : ℕ}, 0 < n → ∀ {L : Fin (strictFloorNat 1 + 1) → ℝ}, (∀ k, 0 < L k) →
        ∀ {Lβ R Cnoise Ccvrsc : ℝ}, 0 < Lβ →
        ∀ {x : Fin n → EuclideanSpace ℝ (Fin 1)}
          {P : Measure (EuclideanSpace ℝ (Fin 1))} [IsProbabilityMeasure P],
        HasNoiseKLBound P Cnoise → HasCoverScaled R x Ccvrsc →
        let C := c_rate * Lβ * (Cnoise * Ccvrsc * R ^ (-(1 : ℝ)) * Lβ ^ 2) ^ (-(1 / 3 : ℝ))
        let rmax := c_rmax * (L 0 / Lβ)
        c₁ * max 1 (Cnoise ^ 4 * R ^ (12 : ℝ)) * Ccvrsc⁻¹ * Lβ ^ (-2 : ℝ) * R ≤ (n : ℝ) →
        c₂ * Cnoise * Lβ ^ 2 ≤ (Ccvrsc * R ^ (-(1 : ℝ)) * (n : ℝ)) ^ (2 : ℝ) * Real.log (n : ℝ) →
        c₃ * Cnoise⁻¹ * Ccvrsc⁻¹ * Lβ ^ (-2 : ℝ) * max (R ^ (-2 : ℝ)) (R * rmax ^ (-3 : ℝ)) ≤
            (n : ℝ) * (Real.log (n : ℝ))⁻¹ →
        c₄ * Ccvrsc ^ 2 * Lβ ^ 4 * R ^ (-2 : ℝ) ≤ (n : ℝ) →
        (1 / 4 : ℝ) ≤
          ⨅ gHat : (Fin n → EuclideanSpace ℝ (Fin 1)) →
              (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
            ⨆ f : holderClassScalar 1 1 L Lβ,
              (obsLaw (regObs x f.1) P).real
                {y | ENNReal.ofReal (C * ((n : ℝ) / Real.log (n : ℝ)) ^ (-(1 / 3 : ℝ))) ≤
                  supLoss (scaledCube 1 R) (gHat y) (dirDerivVec Fin.elim0 f.1)}) := by
  rintro ⟨c_rmax, c₁, c₂, c₃, c₄, c_rate, hc_rmax, hc₁, hc₂, hc₃, hc₄, hc_rate, hthm⟩
  let α₀ : ℝ := c_rate * c₃ ^ (-(1 / 3 : ℝ))
  have hα₀ : 0 < α₀ := by dsimp [α₀]; positivity
  obtain ⟨K, hK_pos, hK_inv⟩ : ∃ K : ℕ, 0 < K ∧ (K : ℝ)⁻¹ ≤ α₀ / 3 := by
    refine ⟨⌈3 / α₀⌉₊ + 1, Nat.succ_pos _, ?_⟩
    rw [inv_le_comm₀ (by positivity) (by positivity)]
    simpa [one_div] using (Nat.le_ceil (3 / α₀)).trans (by exact_mod_cast Nat.le_succ _)
  let M_log : ℝ := max 12 (max (c₁ * max 1 ((1 / 2 : ℝ) ^ 4) / (2 * c₃))
    (max (c₃ / 2 * (c_rmax⁻¹ ^ 3 + 1)) (max (81 * (K : ℝ) ^ 2 / (α₀ ^ 2 * (c₃ / 2)))
      (max (c₂ / 32) (16 * c₄)))))
  have hM12 : 12 ≤ M_log := le_max_left _ _
  have hM1 : c₁ * max 1 ((1 / 2 : ℝ) ^ 4) / (2 * c₃) ≤ M_log :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hMc : c₃ / 2 * (c_rmax⁻¹ ^ 3 + 1) ≤ M_log :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hMt : 81 * (K : ℝ) ^ 2 / (α₀ ^ 2 * (c₃ / 2)) ≤ M_log :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hM2 : c₂ / 32 ≤ M_log :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hM4 : 16 * c₄ ≤ M_log :=
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  obtain ⟨m, hm_pos, hm_exp⟩ : ∃ m : ℕ, 0 < m ∧ Real.exp M_log ≤ (m : ℝ) :=
    ⟨⌈Real.exp M_log⌉₊ + 1, Nat.succ_pos _, (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)⟩
  let n : ℕ := K * m
  have hn : 0 < n := Nat.mul_pos hK_pos hm_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_exp : Real.exp M_log ≤ (n : ℝ) :=
    hm_exp.trans (by exact_mod_cast Nat.le_mul_of_pos_left m hK_pos)
  have hlog_ge : M_log ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp M_log]; exact Real.log_le_log (Real.exp_pos _) hn_exp
  have hlog_ge12 : 12 ≤ Real.log (n : ℝ) := hM12.trans hlog_ge
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hn13 : 13 ≤ (n : ℝ) := by linarith only [Real.add_one_le_exp M_log, hM12, hn_exp]
  obtain ⟨ε, hε_pos, hε_sq⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ^ 2 = c₃ / 2 * Real.log (n : ℝ) / (n : ℝ) :=
    ⟨Real.sqrt (c₃ / 2 * Real.log (n : ℝ) / (n : ℝ)),
      Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  obtain ⟨hcond1, hcond2, hcond3, hcond4⟩ := not_reg_sup_conds hc_rmax hc₁ hc₂ hc₃ hc₄ hε_pos hn_pos
    hlog_pos hlog_ge12 hn13 (hM1.trans hlog_ge) (hMc.trans hlog_ge) (hM2.trans hlog_ge)
    (hM4.trans hlog_ge) hε_sq
  have hbound := hthm hn (fun _ ↦ zero_lt_one) hε_pos (hasNoiseKLBound_multivariateGaussian_one 1)
    (hasCoverScaled_scaledGrid1D hn zero_lt_one) hcond1 hcond2 hcond3 hcond4
  have hthresh_eq :
      (c_rate * ε * ((1 / 2 : ℝ) * 4 * (1 : ℝ) ^ (-(1 : ℝ)) * ε ^ 2) ^ (-(1 / 3 : ℝ))) *
      ((n : ℝ) / Real.log (n : ℝ)) ^ (-(1 / 3 : ℝ)) = α₀ * ε := by
    have hprod : ((1 / 2 : ℝ) * 4 * (1 : ℝ) ^ (-(1 : ℝ)) * ε ^ 2) *
        ((n : ℝ) / Real.log (n : ℝ)) = c₃ := by
      rw [Real.one_rpow, mul_one, hε_sq]; field_simp [hlog_pos.ne', hn_pos.ne']; norm_num
    rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity), hprod]; dsimp [α₀]; ring
  rw [hthresh_eq] at hbound
  let binOf (w : EuclideanSpace ℝ (Fin 1)) : Fin K :=
    ⟨min (K - 1) ⌊(K : ℝ) * w.ofLp 0⌋₊,
      Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hK_pos zero_lt_one)⟩
  let idx (b : Fin K) (j : Fin m) : Fin n :=
    ⟨b.1 * m + j.1, by
      have : b.1 * m + j.1 < (b.1 + 1) * m := by nlinarith [j.2]
      exact this.trans_le (Nat.mul_le_mul_right m (Nat.succ_le_of_lt b.2))⟩
  let Z (b : Fin K) (y : Fin n → EuclideanSpace ℝ (Fin 1)) : ℝ :=
    (m : ℝ)⁻¹ * ∑ j : Fin m, (y (idx b j)).ofLp 0
  let gHat : (Fin n → EuclideanSpace ℝ (Fin 1)) →
      (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) :=
    fun y w ↦ scalarToFin1 (Z (binOf w) y)
  let L : Fin (strictFloorNat 1 + 1) → ℝ := fun _ ↦ 1
  have hθ₀ : (0 : EuclideanSpace ℝ (Fin 1) → ℝ) ∈ holderClassScalar 1 1 L ε :=
    const_mem_holderClassScalar (c := (0 : ℝ)) zero_lt_one (by rw [abs_zero]; exact zero_le_one)
      (fun _ ↦ zero_le_one) hε_pos.le
  have : Nonempty (holderClassScalar 1 1 L ε) := ⟨⟨0, hθ₀⟩⟩
  have hbdd_inf : BddBelow (Set.range fun g' : (Fin n → EuclideanSpace ℝ (Fin 1)) →
      (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) ↦
      ⨆ f : holderClassScalar 1 1 L ε, (obsLaw (regObs (scaledGrid1D n 1) f.1)
        (multivariateGaussian 0 1)).real {y | ENNReal.ofReal (α₀ * ε) ≤
          supLoss (scaledCube 1 1) (g' y) (dirDerivVec Fin.elim0 f.1)}) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact Real.iSup_nonneg fun _ ↦ measureReal_nonneg⟩
  have ht_le : 3 * (K : ℝ) / Real.sqrt (n : ℝ) ≤ α₀ * ε / 3 := by
    have hlog_t := hMt.trans hlog_ge
    have hsq : (3 * (K : ℝ) / Real.sqrt (n : ℝ)) ^ 2 ≤ (α₀ * ε / 3) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hn_pos.le, mul_pow, div_pow, mul_pow, hε_sq]
      have h1 := (div_le_iff₀ (by positivity : 0 < α₀ ^ 2 * (c₃ / 2))).mp hlog_t
      have h9 : (α₀ ^ 2 * (c₃ / 2 * Real.log (n : ℝ) / (n : ℝ))) / 3 ^ 2 =
          (Real.log (n : ℝ) * (α₀ ^ 2 * (c₃ / 2))) / (9 * (n : ℝ)) := by ring
      rw [h9, div_le_div_iff₀ hn_pos (by positivity)]
      calc 3 ^ 2 * (K : ℝ) ^ 2 * (9 * (n : ℝ))
          = (n : ℝ) * (81 * (K : ℝ) ^ 2) := by ring
        _ ≤ (n : ℝ) * (Real.log (n : ℝ) * (α₀ ^ 2 * (c₃ / 2))) := by gcongr
        _ = Real.log (n : ℝ) * (α₀ ^ 2 * (c₃ / 2)) * (n : ℝ) := by ring
    exact (abs_le_of_sq_le_sq' (by linarith) (by positivity)).2
  have hsup_le : (⨆ f : holderClassScalar 1 1 L ε, (obsLaw (regObs (scaledGrid1D n 1) f.1)
      (multivariateGaussian 0 1)).real {y | ENNReal.ofReal (α₀ * ε) ≤
        supLoss (scaledCube 1 1) (gHat y) (dirDerivVec Fin.elim0 f.1)}) ≤ 1 / 9 :=
    ciSup_le fun f ↦ hist_bin_sup_tail_le hK_pos hm_pos hε_pos hα₀ hc₃ hK_inv hε_sq ht_le f.1
      fun x₁ x₂ ↦ by
        simpa using (mem_holderSeminormClass_of_mem_Ioc ⟨zero_lt_one, le_rfl⟩).mp
          (mem_holderClassScalar_iff.mp f.2).1 x₁ x₂
  linarith [hbound.trans ((ciInf_le hbdd_inf gHat).trans hsup_le)]

end

end Papers.arxiv_2407_14993
