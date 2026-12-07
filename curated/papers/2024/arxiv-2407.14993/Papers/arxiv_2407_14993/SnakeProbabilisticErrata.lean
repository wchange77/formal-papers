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

public import Papers.arxiv_2407_14993.SnakeSchedule

import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Errata Counterexamples for Probabilistic Lower Bounds in the Snake Model

Formalizes under standard Lean axioms genuine-carrier counterexamples refuting the two un-repaired
statements of Theorem D.3(ii)–(iii) in `arXiv:2407.14993v1` (`sec_app_snake.tex`, lines 162–228):

1. **`not_snake_probabilistic_details_sup_of_printed_conds`**: under the printed supremum-loss
   rate condition `c_1 * max C₀⁻¹ C₀ * max 1 (Cnoise ^ 4) ≤ M_rate` (Theorem D.3(ii),
   `sec_app_snake.tex`, line 209), taking `d = 2, β = 1`, isotropic covariance Gaussian noise
   `multivariateGaussian 0 (v • 1)` with `v → ∞` (`Cnoise = (2 * v)⁻¹ ≤ 1`), uniform midpoint
   schedule (`Ccvrtm = 2`), `δ = 1`, `L _ = 1`, `Lβ = (max 1 c_rmax)⁻¹`, and `M_rate ≍ v` makes
   `Cnoise * C₀ * M_rate` bounded while `M_rate / log M_rate → 0` relative to `Cnoise⁻¹ * C₀⁻¹`,
   driving the printed lower-bound threshold above `√2` whereas the zero estimator has `supLoss`
   at most `√2` on every `θ ∈ snakeParamClass 2 1 L Lβ 1 Tsum`.
2. **`not_snake_probabilistic_details_lp_without_Lbeta`**: under the printed $L^p$ constant
   `C₁ = c_lp * (Cnoise * C₀) ^ (-(β / γ))` omitting the leading `Lβ` factor (Theorem D.3(iii),
   `sec_app_snake.tex`, line 221), scaling `L _ = ε`, `Lβ = ε / max 1 c_rmax`, and
   `Tsum = K_T / ε` with fixed large `n` and `P = multivariateGaussian 0 1` leaves `C₀ * M_rate`
   and all printed side conditions invariant as `ε → 0⁺`, keeping the printed threshold fixed
   positive while the zero estimator achieves `euclideanLpLoss (unitCube 2) 2 0 θ.f ≤ √2 * ε`.

## Source correspondence

* Theorem D.3(ii) (`\label{thm:snake:probabilistic:details}`, `sec_app_snake.tex`, lines 162–211)
  — refuted by `not_snake_probabilistic_details_sup_of_printed_conds`.
* Theorem D.3(iii) (`\label{thm:snake:probabilistic:details}`, `sec_app_snake.tex`, lines 213–228)
  — refuted by `not_snake_probabilistic_details_lp_without_Lbeta`.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical discussion and repaired versions in
`SnakeProbabilistic.lean`.
-/

public section

namespace Papers.arxiv_2407_14993

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal BigOperators Topology

private lemma hasNoiseKLBound_smul_one {d : ℕ} {v : ℝ} (hv : 0 < v) :
    HasNoiseKLBound (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (v • 1))
      (1 / (2 * v)) := by
  refine hasNoiseKLBound_multivariateGaussian (Matrix.PosDef.one.smul hv) hv fun x ↦ ?_
  have hlin : Matrix.toEuclideanLin (v • (1 : Matrix (Fin d) (Fin d) ℝ)) x = v • x := by
    ext i
    change (Matrix.toLpLin 2 2 (v • (1 : Matrix (Fin d) (Fin d) ℝ)) x).ofLp i = (v • x).ofLp i
    rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  rw [hlin, real_inner_smul_right, real_inner_self_eq_norm_sq]

private lemma supLoss_zero_le_of_mem_snakeParamClass {d : ℕ} {β : ℝ}
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ δ Tsum : ℝ} (hL0 : 0 ≤ L 0)
    {θ : TrajectoryFamily d} (hθ : θ ∈ snakeParamClass d β L Lβ δ Tsum) :
    supLoss (unitCube d) (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) θ.f ≤
      ENNReal.ofReal (Real.sqrt d * L 0) := by
  have hf_vec : θ.f ∈ holderClassVec d d β L Lβ :=
    (odeSmoothClass_def d β L Lβ) ▸ (mem_snakeParamClass_iff.mp hθ).2.1
  rw [supLoss_def]
  refine iSup₂_le fun x _ ↦ ?_
  rw [edist_dist, Pi.zero_apply, dist_zero_left]
  exact ENNReal.ofReal_le_ofReal (norm_le_of_mem_holderClassVec hL0 hf_vec x)

private lemma lpLoss_zero_two_le_of_mem_snakeParamClass {d : ℕ} {β : ℝ} (hβ : 1 ≤ β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ δ Tsum : ℝ}
    (hL : ∀ k, 0 ≤ L k) (hLβ : 0 ≤ Lβ)
    {θ : TrajectoryFamily d} (hθ : θ ∈ snakeParamClass d β L Lβ δ Tsum) :
    euclideanLpLoss (unitCube d) 2
        (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) θ.f ≤
      ENNReal.ofReal (Real.sqrt d * L 0) := by
  have hf_vec : θ.f ∈ holderClassVec d d β L Lβ :=
    (odeSmoothClass_def d β L Lβ) ▸ (mem_snakeParamClass_iff.mp hθ).2.1
  have hcont : Continuous (fun x ↦ (0 : EuclideanSpace ℝ (Fin d)) - θ.f x) :=
    continuous_const.sub (continuous_of_mem_holderClassVec hβ hL hLβ hf_vec)
  have hbound : ∀ x, ‖(0 : EuclideanSpace ℝ (Fin d)) - θ.f x‖ ≤ Real.sqrt d * L 0 := fun x ↦ by
    rw [zero_sub, norm_neg]; exact norm_le_of_mem_holderClassVec (hL 0) hf_vec x
  rw [euclideanLpLoss_def]
  refine (eLpNorm_le_of_ae_bound hcont.aestronglyMeasurable
    (ae_of_all _ hbound)).trans_eq ?_
  rw [Measure.restrict_apply_univ, volume_unitCube d, ENNReal.one_rpow, one_mul]

/-- **Genuine-carrier counterexample to the printed conditions of Theorem D.3(ii)**: on `d = 2`,
`β = 1`, uniform midpoint schedule (`Ccvrtm = 2`), and scaled Gaussian noise
`multivariateGaussian 0 (v • 1)` (`Cnoise = (2 * v)⁻¹`), no positive constants
`c_rmax, c_Tsum, c_lo, c_hi, c_1, c_sup` ensure the `1 / 4` minimax supremum-loss lower bound under
the printed condition `c_1 * max C₀⁻¹ C₀ * max 1 (Cnoise ^ 4) ≤ M_rate`. -/
theorem not_snake_probabilistic_details_sup_of_printed_conds :
    ¬ ∃ c_rmax > (0 : ℝ), ∃ c_Tsum > (0 : ℝ), ∃ c_lo > (0 : ℝ), ∃ c_hi > (0 : ℝ),
      ∃ c_1 > (0 : ℝ), ∃ c_sup > (0 : ℝ),
        ∀ {n : ℕ}, 0 < n → ∀ {L : Fin (strictFloorNat (1 : ℝ) + 1) → ℝ}
          {Lβ Cnoise Ccvrtm δ Tsum : ℝ},
          0 < Lβ → (∀ k, c_rmax * Lβ ≤ L k) → 0 < δ → δ ≤ Real.sqrt 2 →
          c_Tsum * δ ^ (-((2 - 1 : ℕ) : ℝ)) * (L 0)⁻¹ ≤ Tsum →
          ∀ {nObs : ∀ {m : ℕ}, (Fin m → ℝ) → Fin m → ℕ}
            {t : ∀ {m : ℕ}, (T : Fin m → ℝ) → (j : Fin m) → Fin (nObs T j) → ℝ}
            {P : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure P],
            HasNoiseKLBound P Cnoise → HasSnakeSchedule n Tsum Ccvrtm nObs t →
            let C₀ : ℝ := Ccvrtm * Lβ ^ 2 * (L 0)⁻¹ ^ 3
            let M_rate : ℝ := Tsum⁻¹ * δ ^ (-((2 - 1 : ℕ) : ℝ)) * (n : ℝ)
            let γ : ℝ := 2 * ((1 : ℝ) + 1) + (2 : ℝ)
            c_lo * Cnoise * C₀ * δ ^ (-((2 - 1 : ℕ) : ℝ)) ≤
              (Ccvrtm / L 0) ^ γ * ((n : ℝ) / Tsum) ^ (2 * (1 : ℝ) + (2 : ℝ) + 1) →
            c_hi * Cnoise⁻¹ * C₀⁻¹ ≤ M_rate →
            c_1 * max C₀⁻¹ C₀ * max 1 (Cnoise ^ 4) ≤ M_rate →
            let C₁ : ℝ := c_sup * Lβ * (Cnoise * C₀) ^ (-((1 : ℝ) / γ))
            (1 / 4 : ℝ) ≤
              ⨅ fHat : (Fin n → EuclideanSpace ℝ (Fin 2)) →
                  (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
                ⨆ θ : snakeParamClass 2 1 L Lβ δ Tsum,
                  (obsLaw (snakeObs n nObs t θ.1) P).real
                    {y | ENNReal.ofReal
                        (C₁ * (M_rate / Real.log M_rate) ^ (-((1 : ℝ) / γ))) ≤
                      supLoss (unitCube 2) (fHat y) θ.1.f} := by
  rintro ⟨c_rmax, hc_rmax, c_Tsum, hc_Tsum, c_lo, hc_lo, c_hi, hc_hi, c_1, hc_1, c_sup, hc_sup,
    hclaim⟩
  have hd : 2 ≤ 2 := le_rfl
  have hβ : (1 : ℝ) ≤ 1 := le_rfl
  let L : Fin (strictFloorNat (1 : ℝ) + 1) → ℝ := fun _ ↦ 1
  let Lβ : ℝ := (max 1 c_rmax)⁻¹
  have hLβ_pos : 0 < Lβ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hL_ge : ∀ k, c_rmax * Lβ ≤ L k := fun _ ↦ by
    dsimp [L, Lβ]; rw [← div_eq_mul_inv, div_le_one (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
    exact le_max_right _ _
  let δ : ℝ := 1
  have hδ_pos : 0 < δ := zero_lt_one
  have hδ_sq : δ ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  let Tsum : ℝ := max (snakeC_Tsum hd hβ) (max 1 c_Tsum)
  have hTsum_ge1 : 1 ≤ Tsum := (le_max_left _ _).trans (le_max_right _ _)
  have hTsum_pos : 0 < Tsum := zero_lt_one.trans_le hTsum_ge1
  have hTsum_c : c_Tsum * δ ^ (-((2 - 1 : ℕ) : ℝ)) * (L 0)⁻¹ ≤ Tsum := by
    simp only [δ, L, one_rpow, inv_one, mul_one]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hTsum_cov : snakeC_Tsum hd hβ * δ ^ (-((2 - 1 : ℕ) : ℝ)) * (L 0)⁻¹ ≤ Tsum := by
    simp only [δ, L, one_rpow, inv_one, mul_one]
    exact le_max_left _ _
  let C₀ : ℝ := 2 * Lβ ^ 2 * (L 0)⁻¹ ^ 3
  have hC₀_eq : C₀ = 2 * Lβ ^ 2 := by simp [C₀, L]
  have hC₀_pos : 0 < C₀ := by rw [hC₀_eq]; positivity
  let K_v : ℝ := max 1 c_hi
  have hKv_ge1 : 1 ≤ K_v := le_max_left _ _
  have hKv_pos : 0 < K_v := zero_lt_one.trans_le hKv_ge1
  let logNeed : ℝ := (K_v + C₀) * ((2 * Real.sqrt 2) / (c_sup * Lβ)) ^ 6
  let M_need : ℝ := max 2 (max (c_lo * C₀) (max (c_1 * max C₀⁻¹ C₀) (Real.exp logNeed)))
  have hM_need_ge2 : 2 ≤ M_need := le_max_left _ _
  let v : ℝ := max 1 (M_need * C₀ / (2 * K_v))
  have hv_ge1 : 1 ≤ v := le_max_left _ _
  have hv_pos : 0 < v := zero_lt_one.trans_le hv_ge1
  let Cnoise : ℝ := 1 / (2 * v)
  have hCnoise_pos : 0 < Cnoise := by positivity
  have hCnoise_le1 : Cnoise ≤ 1 := by
    dsimp [Cnoise]; rw [div_le_one (by positivity)]; linarith
  let n : ℕ := ⌈2 * v * K_v * C₀⁻¹ * Tsum⌉₊
  have hn_base_pos : 0 < 2 * v * K_v * C₀⁻¹ * Tsum := by positivity
  have hn_pos : 0 < n := Nat.ceil_pos.mpr hn_base_pos
  let M_rate : ℝ := Tsum⁻¹ * δ ^ (-((2 - 1 : ℕ) : ℝ)) * (n : ℝ)
  have hM_eq : M_rate = (n : ℝ) / Tsum := by simp [M_rate, δ, div_eq_mul_inv]; ring
  have hM_ge_base : 2 * v * K_v * C₀⁻¹ ≤ M_rate := by
    rw [hM_eq, le_div_iff₀ hTsum_pos]; exact Nat.le_ceil _
  have hM_ge_need : M_need ≤ M_rate := by
    have h1 : M_need * C₀ / (2 * K_v) ≤ v := le_max_right _ _
    have h2 : M_need ≤ 2 * v * K_v * C₀⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * K_v * C₀⁻¹)
      have hlhs : 2 * K_v * C₀⁻¹ * (M_need * C₀ / (2 * K_v)) = M_need := by
        field_simp [hKv_pos.ne', hC₀_pos.ne']
      linarith [show 2 * K_v * C₀⁻¹ * v = 2 * v * K_v * C₀⁻¹ by ring]
    exact h2.trans hM_ge_base
  have hM_ge2 : 2 ≤ M_rate := hM_need_ge2.trans hM_ge_need
  have hM_pos : 0 < M_rate := by linarith
  have hcond_lo : c_lo * Cnoise * C₀ * δ ^ (-((2 - 1 : ℕ) : ℝ)) ≤
      (2 / L 0) ^ (2 * ((1 : ℝ) + 1) + (2 : ℝ)) *
        ((n : ℝ) / Tsum) ^ (2 * (1 : ℝ) + (2 : ℝ) + 1) := by
    have h1 : c_lo * Cnoise * C₀ * δ ^ (-((2 - 1 : ℕ) : ℝ)) ≤ c_lo * C₀ := by
      simp only [δ, one_rpow, mul_one]
      exact (by ring : c_lo * Cnoise * C₀ = (c_lo * C₀) * Cnoise).trans_le
        (mul_le_of_le_one_right (by positivity) hCnoise_le1)
    have h2 : c_lo * C₀ ≤ M_rate := ((le_max_left _ _).trans (le_max_right _ _)).trans hM_ge_need
    have h3 : M_rate ≤ M_rate ^ (2 * (1 : ℝ) + (2 : ℝ) + 1) := by
      rw [show 2 * (1 : ℝ) + (2 : ℝ) + 1 = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact le_self_pow₀ (by linarith) (by omega)
    have h4 : (1 : ℝ) ≤ (2 / L 0) ^ (2 * ((1 : ℝ) + 1) + (2 : ℝ)) := by
      rw [show L 0 = 1 from rfl, div_one,
        show 2 * ((1 : ℝ) + 1) + (2 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [← hM_eq]
    calc c_lo * Cnoise * C₀ * δ ^ (-((2 - 1 : ℕ) : ℝ)) ≤ M_rate := h1.trans h2
      _ ≤ M_rate ^ (2 * (1 : ℝ) + (2 : ℝ) + 1) := h3
      _ = 1 * M_rate ^ (2 * (1 : ℝ) + (2 : ℝ) + 1) := (one_mul _).symm
      _ ≤ (2 / L 0) ^ (2 * ((1 : ℝ) + 1) + (2 : ℝ)) * M_rate ^ (2 * (1 : ℝ) + (2 : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
  have hcond_hi : c_hi * Cnoise⁻¹ * C₀⁻¹ ≤ M_rate := by
    have h1 : c_hi * Cnoise⁻¹ * C₀⁻¹ ≤ 2 * v * K_v * C₀⁻¹ := by
      rw [show Cnoise⁻¹ = 2 * v by simp [Cnoise]]
      calc c_hi * (2 * v) * C₀⁻¹ = 2 * v * c_hi * C₀⁻¹ := by ring
        _ ≤ 2 * v * K_v * C₀⁻¹ := by gcongr; exact le_max_right _ _
    exact h1.trans hM_ge_base
  have hcond_209 : c_1 * max C₀⁻¹ C₀ * max 1 (Cnoise ^ 4) ≤ M_rate := by
    have hmax1 : max 1 (Cnoise ^ 4) = 1 :=
      max_eq_left (pow_le_one₀ hCnoise_pos.le hCnoise_le1)
    rw [hmax1, mul_one]
    exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hM_ge_need
  let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (v • 1)
  have hge := hclaim (n := n) hn_pos (L := L) (Lβ := Lβ) (Cnoise := Cnoise) (Ccvrtm := 2)
    (δ := δ) (Tsum := Tsum) hLβ_pos hL_ge hδ_pos hδ_sq hTsum_c
    (nObs := fun {m} ↦ uniformSnakeNObs n Tsum) (t := fun {m} ↦ uniformSnakeTime n Tsum)
    (P := P) (hasNoiseKLBound_smul_one hv_pos)
    (hasSnakeSchedule_uniformSnakeSchedule hn_pos hTsum_pos)
    hcond_lo hcond_hi hcond_209
  dsimp only at hge
  let γ : ℝ := 2 * ((1 : ℝ) + 1) + (2 : ℝ)
  have hγ_eq : γ = 6 := by dsimp [γ]; norm_num
  let thresh : ℝ := c_sup * Lβ * (Cnoise * C₀) ^ (-((1 : ℝ) / γ)) *
    (M_rate / Real.log M_rate) ^ (-((1 : ℝ) / γ))
  have hlogM_ge : logNeed ≤ Real.log M_rate := by
    rw [← Real.log_exp logNeed]
    exact Real.log_le_log (Real.exp_pos _)
      (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hM_ge_need)
  have hlogM_pos : 0 < Real.log M_rate := Real.log_pos (by linarith)
  have hM_lt : M_rate < 2 * v * K_v * C₀⁻¹ + Tsum⁻¹ := by
    have hceil := Nat.ceil_lt_add_one hn_base_pos.le
    rw [hM_eq, div_lt_iff₀ hTsum_pos]
    calc (n : ℝ) < 2 * v * K_v * C₀⁻¹ * Tsum + 1 := hceil
      _ = (2 * v * K_v * C₀⁻¹ + Tsum⁻¹) * Tsum := by
          rw [add_mul, inv_mul_cancel₀ hTsum_pos.ne']
  have hCnoise_C₀_M : Cnoise * C₀ * M_rate ≤ K_v + C₀ := by
    have hmul := mul_le_mul_of_nonneg_left hM_lt.le (by positivity : 0 ≤ Cnoise * C₀)
    have hrhs1 : Cnoise * C₀ * (2 * v * K_v * C₀⁻¹ + Tsum⁻¹) = K_v + C₀ * (Cnoise * Tsum⁻¹) := by
      dsimp [Cnoise]; field_simp [hv_pos.ne', hC₀_pos.ne', hTsum_pos.ne']
    have hCT1 : Cnoise * Tsum⁻¹ ≤ 1 :=
      (mul_le_of_le_one_left (inv_nonneg.mpr hTsum_pos.le) hCnoise_le1).trans
        ((inv_le_one₀ hTsum_pos).mpr hTsum_ge1)
    linarith [mul_le_of_le_one_right hC₀_pos.le hCT1]
  have hthresh_gt : Real.sqrt 2 < thresh := by
    have hprod_le : Cnoise * C₀ * (M_rate / Real.log M_rate) ≤ (K_v + C₀) / Real.log M_rate := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hCnoise_C₀_M hlogM_pos.le
    have hrpow := Real.rpow_le_rpow_of_nonpos
      (mul_pos (mul_pos hCnoise_pos hC₀_pos) (div_pos hM_pos hlogM_pos))
      hprod_le (by dsimp [γ]; norm_num : -((1 : ℝ) / γ) ≤ 0)
    have hthresh_ge : c_sup * Lβ * ((K_v + C₀) / Real.log M_rate) ^ (-((1 : ℝ) / 6)) ≤ thresh := by
      have hfactor : (Cnoise * C₀) ^ (-((1 : ℝ) / γ)) *
          (M_rate / Real.log M_rate) ^ (-((1 : ℝ) / γ)) =
          (Cnoise * C₀ * (M_rate / Real.log M_rate)) ^ (-((1 : ℝ) / γ)) :=
        (Real.mul_rpow (by positivity) (div_pos hM_pos hlogM_pos).le).symm
      calc c_sup * Lβ * ((K_v + C₀) / Real.log M_rate) ^ (-((1 : ℝ) / 6))
          ≤ c_sup * Lβ * (Cnoise * C₀ * (M_rate / Real.log M_rate)) ^ (-((1 : ℝ) / γ)) := by
            rw [← hγ_eq]; exact mul_le_mul_of_nonneg_left hrpow (by positivity)
        _ = thresh := by dsimp [thresh]; rw [mul_assoc (c_sup * Lβ), hfactor]
    have hlog_div : ((2 * Real.sqrt 2) / (c_sup * Lβ)) ^ 6 ≤ Real.log M_rate / (K_v + C₀) :=
      (le_div_iff₀ (by positivity : 0 < K_v + C₀)).mpr (by simpa [logNeed, mul_comm] using hlogM_ge)
    have hrpow_div : (2 * Real.sqrt 2) / (c_sup * Lβ) ≤
        ((K_v + C₀) / Real.log M_rate) ^ (-((1 : ℝ) / 6)) := by
      have hr := Real.rpow_le_rpow (by positivity) hlog_div (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity),
        show (6 : ℕ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
      rw [← inv_div (Real.log M_rate) (K_v + C₀), Real.inv_rpow (by positivity),
        Real.rpow_neg (by positivity), inv_inv]
      exact hr
    have h2sq_le :
        2 * Real.sqrt 2 ≤ c_sup * Lβ * ((K_v + C₀) / Real.log M_rate) ^ (-((1 : ℝ) / 6)) :=
      (by field_simp [hc_sup.ne', hLβ_pos.ne'] :
        2 * Real.sqrt 2 = c_sup * Lβ * ((2 * Real.sqrt 2) / (c_sup * Lβ))).trans_le
        (mul_le_mul_of_nonneg_left hrpow_div (by positivity))
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hθ_ne : (snakeParamClass 2 1 L Lβ δ Tsum).Nonempty :=
    exists_snakeParamClass_null hd hβ (fun _ ↦ zero_lt_one) hLβ_pos hδ_pos hδ_sq hTsum_cov
  have : Nonempty (snakeParamClass 2 1 L Lβ δ Tsum) := hθ_ne.to_subtype
  have hbdd : BddBelow (Set.range fun fHat : (Fin n → EuclideanSpace ℝ (Fin 2)) →
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ↦
      ⨆ θ : snakeParamClass 2 1 L Lβ δ Tsum,
        (obsLaw (snakeObs n (fun {m} ↦ uniformSnakeNObs n Tsum)
          (fun {m} ↦ uniformSnakeTime n Tsum) θ.1) P).real
          {y | ENNReal.ofReal thresh ≤ supLoss (unitCube 2) (fHat y) θ.1.f}) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact Real.iSup_nonneg fun _ ↦ measureReal_nonneg⟩
  have hzero_le : (⨆ θ : snakeParamClass 2 1 L Lβ δ Tsum,
      (obsLaw (snakeObs n (fun {m} ↦ uniformSnakeNObs n Tsum)
        (fun {m} ↦ uniformSnakeTime n Tsum) θ.1) P).real
        {y | ENNReal.ofReal thresh ≤ supLoss (unitCube 2) 0 θ.1.f}) = 0 := by
    have hsup0 : ∀ θ : snakeParamClass 2 1 L Lβ δ Tsum,
        {y : Fin n → EuclideanSpace ℝ (Fin 2) |
          ENNReal.ofReal thresh ≤ supLoss (unitCube 2) 0 θ.1.f} = ∅ := fun θ ↦ by
      ext y; simp only [Set.mem_empty_iff_false, iff_false]
      change ¬ (ENNReal.ofReal thresh ≤ _); rw [not_le]
      have h1 : supLoss (unitCube 2) 0 θ.1.f ≤ ENNReal.ofReal (Real.sqrt 2) := by
        simpa [L] using supLoss_zero_le_of_mem_snakeParamClass (L := L) zero_le_one θ.2
      exact h1.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hthresh_gt)
    simp_rw [hsup0, measureReal_empty, ciSup_const]
  have hge_zero := hge.trans (ciInf_le hbdd fun _ ↦ 0)
  dsimp only at hge_zero
  change (1 / 4 : ℝ) ≤ ⨆ θ : snakeParamClass 2 1 L Lβ δ Tsum, _ at hge_zero
  rw [hzero_le] at hge_zero
  norm_num at hge_zero

/-- **Genuine-carrier counterexample to the printed `C₁` of Theorem D.3(iii)**: omitting the
leading `Lβ` factor from `C₁ = c_lp * (Cnoise * C₀) ^ (-(β / γ))` fails already on `d = 2`,
`β = 1`, `p = 2`, `P = multivariateGaussian 0 1` (`Cnoise = 1 / 2`), and uniform midpoint schedule
(`Ccvrtm = 2`) by scaling `L _ = ε`, `Lβ = ε / max 1 c_rmax`, and `Tsum = K_T / ε` with fixed large
`n` as `ε → 0⁺`. -/
theorem not_snake_probabilistic_details_lp_without_Lbeta :
    ¬ ∃ c_rmax > (0 : ℝ), ∃ c_Tsum > (0 : ℝ), ∃ c_lo > (0 : ℝ), ∃ c_hi > (0 : ℝ),
      ∃ c_lp_hi > (0 : ℝ), ∃ c_lp > (0 : ℝ),
        ∀ {n : ℕ}, 0 < n → ∀ {L : Fin (strictFloorNat (1 : ℝ) + 1) → ℝ}
          {Lβ Cnoise Ccvrtm δ Tsum : ℝ},
          0 < Lβ → (∀ k, c_rmax * Lβ ≤ L k) → 0 < δ → δ ≤ Real.sqrt 2 →
          c_Tsum * δ ^ (-((2 - 1 : ℕ) : ℝ)) * (L 0)⁻¹ ≤ Tsum →
          ∀ {nObs : ∀ {m : ℕ}, (Fin m → ℝ) → Fin m → ℕ}
            {t : ∀ {m : ℕ}, (T : Fin m → ℝ) → (j : Fin m) → Fin (nObs T j) → ℝ}
            {P : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure P],
            HasNoiseKLBound P Cnoise → HasSnakeSchedule n Tsum Ccvrtm nObs t →
            let C₀ : ℝ := Ccvrtm * Lβ ^ 2 * (L 0)⁻¹ ^ 3
            let M_rate : ℝ := Tsum⁻¹ * δ ^ (-((2 - 1 : ℕ) : ℝ)) * (n : ℝ)
            let γ : ℝ := 2 * ((1 : ℝ) + 1) + (2 : ℝ)
            c_lo * Cnoise * C₀ * δ ^ (-((2 - 1 : ℕ) : ℝ)) ≤
              (Ccvrtm / L 0) ^ γ * ((n : ℝ) / Tsum) ^ (2 * (1 : ℝ) + (2 : ℝ) + 1) →
            c_hi * Cnoise⁻¹ * C₀⁻¹ ≤ M_rate →
            c_lp_hi * C₀⁻¹ ≤ M_rate →
            let C₁ : ℝ := c_lp * (Cnoise * C₀) ^ (-((1 : ℝ) / γ))
            (1 / 4 : ℝ) ≤
              ⨅ fHat : (Fin n → EuclideanSpace ℝ (Fin 2)) →
                  (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
                ⨆ θ : snakeParamClass 2 1 L Lβ δ Tsum,
                  (obsLaw (snakeObs n nObs t θ.1) P).real
                    {y | ENNReal.ofReal (C₁ * M_rate ^ (-((1 : ℝ) / γ))) ≤
                      euclideanLpLoss (unitCube 2) 2 (fHat y) θ.1.f} := by
  rintro ⟨c_rmax, hc_rmax, c_Tsum, hc_Tsum, c_lo, hc_lo, c_hi, hc_hi, c_lp_hi, hc_lp_hi,
    c_lp, hc_lp, hclaim⟩
  have hd : 2 ≤ 2 := le_rfl
  have hβ : (1 : ℝ) ≤ 1 := le_rfl
  let K_rmax : ℝ := max 1 c_rmax
  have hKrmax_pos : 0 < K_rmax := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K_T : ℝ := max (snakeC_Tsum hd hβ) (max 1 c_Tsum)
  have hKT_ge1 : 1 ≤ K_T := (le_max_left _ _).trans (le_max_right _ _)
  have hKT_pos : 0 < K_T := zero_lt_one.trans_le hKT_ge1
  let K₀ : ℝ := 2 / K_rmax ^ 2
  have hK₀_pos : 0 < K₀ := by positivity
  let n_need : ℝ := max K_T (max (2 * c_hi * K_T / K₀)
    (max (c_lp_hi * K_T / K₀) (c_lo * K₀ * K_T)))
  have hn_need_pos : 0 < n_need := lt_of_lt_of_le hKT_pos (le_max_left _ _)
  let n : ℕ := ⌈n_need⌉₊
  have hn_pos : 0 < n := Nat.ceil_pos.mpr hn_need_pos
  have hn_ge : n_need ≤ (n : ℝ) := Nat.le_ceil n_need
  let thresh : ℝ := c_lp * ((1 / 2 : ℝ) * K₀ * K_T⁻¹ * (n : ℝ)) ^ (-((1 : ℝ) / 6))
  have hthresh_pos : 0 < thresh := by positivity
  let ε : ℝ := thresh / (2 * Real.sqrt 2)
  have hε_pos : 0 < ε := by positivity
  let L : Fin (strictFloorNat (1 : ℝ) + 1) → ℝ := fun _ ↦ ε
  let Lβ : ℝ := ε / K_rmax
  have hLβ_pos : 0 < Lβ := div_pos hε_pos hKrmax_pos
  have hL_ge : ∀ k, c_rmax * Lβ ≤ L k := fun _ ↦ by
    dsimp [L, Lβ]
    calc c_rmax * (ε / K_rmax) = (c_rmax / K_rmax) * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right ((div_le_one hKrmax_pos).mpr (le_max_right _ _))
          hε_pos.le
      _ = ε := one_mul ε
  let δ : ℝ := 1
  have hδ_pos : 0 < δ := zero_lt_one
  have hδ_sq : δ ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  let Tsum : ℝ := K_T * ε⁻¹
  have hTsum_pos : 0 < Tsum := by positivity
  have hTsum_c : c_Tsum * δ ^ (-((2 - 1 : ℕ) : ℝ)) * (L 0)⁻¹ ≤ Tsum := by
    simp only [δ, L, one_rpow, mul_one, Tsum]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (inv_nonneg.mpr hε_pos.le)
  have hTsum_cov : snakeC_Tsum hd hβ * δ ^ (-((2 - 1 : ℕ) : ℝ)) * (L 0)⁻¹ ≤ Tsum := by
    simp only [δ, L, one_rpow, mul_one, Tsum]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hε_pos.le)
  let C₀ : ℝ := 2 * Lβ ^ 2 * (L 0)⁻¹ ^ 3
  have hC₀_eq : C₀ = K₀ * ε⁻¹ := by
    dsimp [C₀, Lβ, L, K₀]; field_simp [hε_pos.ne', hKrmax_pos.ne']
  let M_rate : ℝ := Tsum⁻¹ * δ ^ (-((2 - 1 : ℕ) : ℝ)) * (n : ℝ)
  have hM_eq : M_rate = K_T⁻¹ * ε * (n : ℝ) := by
    dsimp [M_rate, Tsum, δ]; rw [one_rpow, mul_one, mul_inv, inv_inv]
  have hC₀M_eq : C₀ * M_rate = K₀ * K_T⁻¹ * (n : ℝ) := by
    rw [hC₀_eq, hM_eq]; field_simp [hε_pos.ne']
  have hcond_hi : c_hi * ((1 / 2 : ℝ))⁻¹ * C₀⁻¹ ≤ M_rate := by
    have h1 : 2 * c_hi * K_T / K₀ ≤ (n : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hn_ge
    have h2 : c_hi * 2 ≤ C₀ * M_rate := by
      rw [hC₀M_eq]
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ K₀ * K_T⁻¹)
      have hl : K₀ * K_T⁻¹ * (2 * c_hi * K_T / K₀) = c_hi * 2 := by
        field_simp [hK₀_pos.ne', hKT_pos.ne']
      linarith
    have hC₀_pos : 0 < C₀ := by rw [hC₀_eq]; positivity
    calc c_hi * (1 / 2 : ℝ)⁻¹ * C₀⁻¹ = (c_hi * 2) * C₀⁻¹ := by norm_num
      _ ≤ (C₀ * M_rate) * C₀⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_pos.mpr hC₀_pos).le
      _ = M_rate := by field_simp [hC₀_pos.ne']
  have hcond_lp_hi : c_lp_hi * C₀⁻¹ ≤ M_rate := by
    have hC₀_pos : 0 < C₀ := by rw [hC₀_eq]; positivity
    have h1 : c_lp_hi * K_T / K₀ ≤ (n : ℝ) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn_ge
    have h2 : c_lp_hi ≤ C₀ * M_rate := by
      rw [hC₀M_eq]
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ K₀ * K_T⁻¹)
      have hl : K₀ * K_T⁻¹ * (c_lp_hi * K_T / K₀) = c_lp_hi := by
        field_simp [hK₀_pos.ne', hKT_pos.ne']
      linarith
    calc c_lp_hi * C₀⁻¹
        ≤ (C₀ * M_rate) * C₀⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_pos.mpr hC₀_pos).le
      _ = M_rate := by field_simp [hC₀_pos.ne']
  have hcond_lo : c_lo * (1 / 2 : ℝ) * C₀ * δ ^ (-((2 - 1 : ℕ) : ℝ)) ≤
      (2 / L 0) ^ (2 * ((1 : ℝ) + 1) + (2 : ℝ)) *
        ((n : ℝ) / Tsum) ^ (2 * (1 : ℝ) + (2 : ℝ) + 1) := by
    have h1 : c_lo * K₀ * K_T ≤ (n : ℝ) :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn_ge
    have hn_KT : 1 ≤ (n : ℝ) / K_T := (one_le_div hKT_pos).mpr ((le_max_left _ _).trans hn_ge)
    have hpow5 : (n : ℝ) / K_T ≤ ((n : ℝ) / K_T) ^ 5 :=
      le_self_pow₀ hn_KT (by norm_num)
    have hcmp : c_lo * (1 / 2 : ℝ) * K₀ ≤ 64 * ((n : ℝ) / K_T) ^ 5 := by
      have hdiv : c_lo * K₀ ≤ (n : ℝ) / K_T := (le_div_iff₀ hKT_pos).mpr h1
      have hnn1 : 0 ≤ c_lo * K₀ := (mul_pos hc_lo hK₀_pos).le
      have hnn2 : 0 ≤ ((n : ℝ) / K_T) ^ 5 := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcmp (inv_pos.mpr hε_pos).le
    have hlhs : (c_lo * (1 / 2 : ℝ) * K₀) * ε⁻¹ =
        c_lo * (1 / 2 : ℝ) * C₀ * δ ^ (-((2 - 1 : ℕ) : ℝ)) := by
      rw [hC₀_eq]; simp only [δ, one_rpow, mul_one]; ring
    have hrhs : 64 * ((n : ℝ) / K_T) ^ 5 * ε⁻¹ =
        (2 / L 0) ^ (2 * ((1 : ℝ) + 1) + (2 : ℝ)) *
          ((n : ℝ) / Tsum) ^ (2 * (1 : ℝ) + (2 : ℝ) + 1) := by
      rw [show 2 * ((1 : ℝ) + 1) + (2 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
        show 2 * (1 : ℝ) + (2 : ℝ) + 1 = ((5 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast]
      dsimp [L, Tsum]; field_simp [hε_pos.ne', hKT_pos.ne']; ring
    linarith
  let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hge := hclaim (n := n) hn_pos (L := L) (Lβ := Lβ) (Cnoise := 1 / 2) (Ccvrtm := 2)
    (δ := δ) (Tsum := Tsum) hLβ_pos hL_ge hδ_pos hδ_sq hTsum_c
    (nObs := fun {m} ↦ uniformSnakeNObs n Tsum) (t := fun {m} ↦ uniformSnakeTime n Tsum)
    (P := P) (hasNoiseKLBound_multivariateGaussian_one 2)
    (hasSnakeSchedule_uniformSnakeSchedule hn_pos hTsum_pos)
    hcond_lo (by simpa [C₀, M_rate] using hcond_hi) hcond_lp_hi
  dsimp only at hge
  have hthresh_eq : c_lp * ((1 / 2 : ℝ) * C₀) ^ (-((1 : ℝ) / (2 * ((1 : ℝ) + 1) + (2 : ℝ)))) *
      M_rate ^ (-((1 : ℝ) / (2 * ((1 : ℝ) + 1) + (2 : ℝ)))) = thresh := by
    have hexp : (2 * ((1 : ℝ) + 1) + (2 : ℝ)) = 6 := by norm_num
    rw [hexp, mul_assoc c_lp, ← Real.mul_rpow (by rw [hC₀_eq]; positivity)
      (by rw [hM_eq]; positivity)]
    dsimp [thresh]; congr 2; rw [mul_assoc (1 / 2 : ℝ) C₀ M_rate, hC₀M_eq]; ring
  rw [hthresh_eq] at hge
  have hθ_ne : (snakeParamClass 2 1 L Lβ δ Tsum).Nonempty :=
    exists_snakeParamClass_null hd hβ (fun _ ↦ hε_pos) hLβ_pos hδ_pos hδ_sq hTsum_cov
  have : Nonempty (snakeParamClass 2 1 L Lβ δ Tsum) := hθ_ne.to_subtype
  have hbdd : BddBelow (Set.range fun fHat : (Fin n → EuclideanSpace ℝ (Fin 2)) →
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ↦
      ⨆ θ : snakeParamClass 2 1 L Lβ δ Tsum,
        (obsLaw (snakeObs n (fun {m} ↦ uniformSnakeNObs n Tsum)
          (fun {m} ↦ uniformSnakeTime n Tsum) θ.1) P).real
          {y | ENNReal.ofReal thresh ≤ euclideanLpLoss (unitCube 2) 2 (fHat y) θ.1.f}) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact Real.iSup_nonneg fun _ ↦ measureReal_nonneg⟩
  have hlt_thresh : Real.sqrt 2 * L 0 < thresh := by
    dsimp [L, ε]
    have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have heq : Real.sqrt 2 * (thresh / (2 * Real.sqrt 2)) = thresh / 2 := by
      field_simp [hsq2.ne']
    linarith
  have hzero_le : (⨆ θ : snakeParamClass 2 1 L Lβ δ Tsum,
      (obsLaw (snakeObs n (fun {m} ↦ uniformSnakeNObs n Tsum)
        (fun {m} ↦ uniformSnakeTime n Tsum) θ.1) P).real
        {y | ENNReal.ofReal thresh ≤ euclideanLpLoss (unitCube 2) 2 0 θ.1.f}) = 0 := by
    have hsup0 : ∀ θ : snakeParamClass 2 1 L Lβ δ Tsum,
        {y : Fin n → EuclideanSpace ℝ (Fin 2) |
          ENNReal.ofReal thresh ≤ euclideanLpLoss (unitCube 2) 2 0 θ.1.f} = ∅ := fun θ ↦ by
      ext y; simp only [Set.mem_empty_iff_false, iff_false]
      change ¬ (ENNReal.ofReal thresh ≤ _); rw [not_le]
      have h1 := lpLoss_zero_two_le_of_mem_snakeParamClass (le_refl 1) (fun _ ↦ hε_pos.le)
        hLβ_pos.le θ.2
      exact h1.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hthresh_pos).mpr hlt_thresh)
    simp_rw [hsup0, measureReal_empty, ciSup_const]
  have hge_zero := hge.trans (ciInf_le hbdd fun _ ↦ 0)
  dsimp only at hge_zero
  change (1 / 4 : ℝ) ≤ ⨆ θ : snakeParamClass 2 1 L Lβ δ Tsum, _ at hge_zero
  rw [hzero_le] at hge_zero
  norm_num at hge_zero

end

end Papers.arxiv_2407_14993

end
