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

public import Papers.arxiv_2407_14993.SnakeProbabilistic
public import Papers.arxiv_2407_14993.StubbleCombined

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Combined Expected Squared-Error Lower Bounds in the Snake Model

This module formalizes under standard Lean axioms the combined expected squared-error minimax
lower bounds in the snake model (`arXiv:2407.14993v1`, Section 4.4):

1. **`combine_prob_det_expectation_sq_target`**: target-mapped combination helper lifting
   probabilistic (`≥ 1 / 4`) and deterministic (`≥ 1 / 2`) tail bounds to expected squared error
   over measurable estimator classes.
2. **`snake_combined`** (**Corollary 4.11**): combined expected
   squared-error minimax lower bounds in the snake model for pointwise, supremum, and
   $L^2([0, 1]^d)$ losses under condition `\eqref{eq:snake:condition}`.
3. **`snake_rate_compare_iff`** and **`snake_rate_optimal_cover_compare_iff`**
   (**Remark 4.12(iii)**): exact parameter-balancing equivalences characterizing when the
   deterministic error term dominates.
4. **`snake_combined_nice`** (**Corollary 4.13**, repaired with
   `ENNReal.ofReal C *` on the LHS) and **`not_snake_combined_nice_rhs_const`**: sample-size-only
   rate bounds and a genuine-carrier counterexample showing no `C > 0` satisfies both Corollary 4.11
   and the printed Corollary 4.13 inequality placing `C` on the RHS.
5. **`snake_joint_nonvacuity`**: explicit joint non-vacuity witness on `d = 2, β = 1` with
   `multivariateGaussian 0 1` noise and the uniform midpoint schedule.

## Source correspondence

* Corollary 4.11 (`\label{cor:snake:combined}`, `sec_snake.tex`,
  lines 382–407) — `snake_combined`.
* Remark 4.12(iii) (`sec_snake.tex`, lines 432–445) — `snake_rate_compare_iff`,
  `snake_rate_optimal_cover_compare_iff`.
* Corollary 4.13 (`\label{cor:snake:combined:nice}`, `sec_snake.tex`, lines 470–522) —
  `snake_combined_nice` (repaired), `not_snake_combined_nice_rhs_const`.

## Formalization Notes

In `sec_snake.tex` (lines 474–486), Corollary 4.13 places the constant `C` on the right-hand side
(`≥ C n^{-...}`) in the setting of Corollary 4.11 rather than on the left-hand side
(`C inf sup E[...] ≥ n^{-...}`). On `d = 2, β = 1` with fixed small smoothness constants
`L _ = L_β = ε = (32 K_T)⁻¹`, standard Gaussian noise `N(0, I_2)`, and uniform midpoint schedule,
the zero estimator achieves pointwise expected squared error at most `2 ε^2`, refuting every
`C > 0` (`not_snake_combined_nice_rhs_const`). Moving `C` to the left-hand side repairs
Corollary 4.13 (`snake_combined_nice`).
-/

public section

namespace Papers.arxiv_2407_14993

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal BigOperators Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev VF (d : ℕ) := Euc d → Euc d

/-! ### 1. Target-mapped squared-error combination helper -/

/-- Target-mapped version of `combine_prob_det_expectation_sq`: lifts a probabilistic tail lower
bound `1 / 4` (with constant `C_prob` multiplying `ρ`) and a deterministic tail lower bound `1 / 2`
at threshold `r_det / 2` into a combined expected squared-error lower bound with constant
`C ≥ 4 * C_prob^2 + 8 * C_det^2`. -/
lemma combine_prob_det_expectation_sq_target {Obs Est Param : Type*} [MeasurableSpace Obs]
    {Θ : Set Param} {P : Param → Measure Obs} (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ))
    (fTarget : Param → Est) {ρ : Est → Est → ℝ≥0∞} {Estim : Set (Obs → Est)}
    (hEstim : Estim.Nonempty)
    (hmeas : ∀ fHat ∈ Estim, ∀ θ ∈ Θ, AEMeasurable (fun y ↦ ρ (fHat y) (fTarget θ)) (P θ))
    {C_prob C_det C r_prob r_det r_goal : ℝ} (hC_prob : 0 < C_prob) (hC_det : 0 < C_det)
    (hr_prob : 0 ≤ r_prob) (hr_det : 0 ≤ r_det) (hr_goal : 0 ≤ r_goal)
    (hgoal_le : r_goal ≤ C_det * r_det) (hC_ge : 4 * C_prob ^ 2 + 8 * C_det ^ 2 ≤ C)
    (hprob : (1 / 4 : ℝ) ≤ ⨅ fHat : Obs → Est, ⨆ θ : Θ,
      (P θ.1).real {y | ENNReal.ofReal r_prob ≤ ENNReal.ofReal C_prob * ρ (fHat y) (fTarget θ.1)})
    (hdet : (1 / 2 : ℝ) ≤ ⨅ fHat : Obs → Est, ⨆ θ : Θ,
      (P θ.1).real {y | ENNReal.ofReal (r_det / 2) ≤ ρ (fHat y) (fTarget θ.1)}) :
    ENNReal.ofReal (r_prob ^ 2 + r_goal ^ 2) ≤
      ENNReal.ofReal C * ⨅ fHat : Estim, ⨆ θ : Θ,
        ∫⁻ y, ρ (fHat.1 y) (fTarget θ.1) ^ (2 : ℝ) ∂(P θ.1) := by
  have : Nonempty (Obs → Est) := ⟨hEstim.some⟩
  have : Nonempty Estim := hEstim.to_subtype
  have hprob_est : (1 / 4 : ℝ) ≤ ⨅ fHat : Estim, ⨆ θ : Θ,
      (P θ.1).real {y | ENNReal.ofReal (r_prob / C_prob) ≤ ρ (fHat.1 y) (fTarget θ.1)} := by
    have hb : BddBelow (Set.range fun g : Obs → Est ↦ ⨆ θ : Θ,
        (P θ.1).real {y | ENNReal.ofReal r_prob ≤ ENNReal.ofReal C_prob * ρ (g y) (fTarget θ.1)}) :=
      ⟨0, by rintro _ ⟨_, rfl⟩; exact Real.iSup_nonneg fun _ ↦ measureReal_nonneg⟩
    refine le_ciInf fun fHat ↦ (hprob.trans (ciInf_le hb fHat.1)).trans ?_
    by_cases hΘ : Nonempty Θ
    · refine ciSup_le fun θ ↦ ?_; have := hP θ.1 θ.2
      have hb2 : BddAbove (Set.range fun θ' : Θ ↦
          (P θ'.1).real {y | ENNReal.ofReal (r_prob / C_prob) ≤ ρ (fHat.1 y) (fTarget θ'.1)}) :=
        ⟨1, by rintro _ ⟨θ', rfl⟩; have := hP θ'.1 θ'.2
               exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
      exact (measureReal_mono fun y hy ↦ ofReal_div_le_of_mul_le hC_prob hy).trans (le_ciSup hb2 θ)
    · have : IsEmpty Θ := not_nonempty_iff.mp hΘ; simp
  have hdet_est : (1 / 2 : ℝ) ≤ ⨅ fHat : Estim, ⨆ θ : Θ,
      (P θ.1).real {y | ENNReal.ofReal (r_det / 2) ≤ ρ (fHat.1 y) (fTarget θ.1)} := by
    have hb : BddBelow (Set.range fun g : Obs → Est ↦ ⨆ θ : Θ,
        (P θ.1).real {y | ENNReal.ofReal (r_det / 2) ≤ ρ (g y) (fTarget θ.1)}) :=
      ⟨0, by rintro _ ⟨_, rfl⟩; exact Real.iSup_nonneg fun _ ↦ measureReal_nonneg⟩
    exact le_ciInf fun fHat ↦ hdet.trans (ciInf_le hb fHat.1)
  set Risk : ℝ≥0∞ :=
    ⨅ fHat : Estim, ⨆ θ : Θ, ∫⁻ y, ρ (fHat.1 y) (fTarget θ.1) ^ (2 : ℝ) ∂(P θ.1)
  have he1 := reduction_to_expectation_sq hP fTarget (div_nonneg hr_prob hC_prob.le) (by norm_num)
    hEstim hmeas hprob_est
  have he2 := reduction_to_expectation_sq hP fTarget (div_nonneg hr_det zero_le_two) (by norm_num)
    hEstim hmeas hdet_est
  have hm1 : ENNReal.ofReal (r_prob ^ 2) ≤ ENNReal.ofReal (4 * C_prob ^ 2) * Risk := by
    have h := mul_le_mul_right he1 (ENNReal.ofReal (4 * C_prob ^ 2))
    rwa [← ENNReal.ofReal_mul (by positivity), show 4 * C_prob ^ 2 * (1 / 4 * (r_prob / C_prob) ^ 2)
      = r_prob ^ 2 by field_simp [hC_prob.ne']] at h
  have hm2 : ENNReal.ofReal (r_goal ^ 2) ≤ ENNReal.ofReal (8 * C_det ^ 2) * Risk := by
    have h := mul_le_mul_right he2 (ENNReal.ofReal (8 * C_det ^ 2))
    rw [← ENNReal.ofReal_mul (by positivity)] at h
    exact (ENNReal.ofReal_le_ofReal
      ((pow_le_pow_left₀ hr_goal hgoal_le 2).trans_eq (by ring))).trans h
  rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact (add_le_add hm1 hm2).trans ((by rw [← add_mul, ← ENNReal.ofReal_add (by positivity)
    (by positivity)] : _ = ENNReal.ofReal (4 * C_prob ^ 2 + 8 * C_det ^ 2) * Risk).trans_le
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC_ge) Risk))

/-! ### 2. Combined snake lower bounds (Corollary 4.11, Remark 4.12(iii), Corollary 4.13) -/

/-- **Corollary 4.11**: combined expected squared-error minimax
lower bounds in the snake model for pointwise, supremum, and $L^2([0, 1]^d)$ losses. -/
theorem snake_combined {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ Cnoise Ccvrtm : ℝ}
    (hL : ∀ k, 0 < L k) (hLβ : 0 < Lβ) :
    ∃ C > (0 : ℝ),
      ∀ {n : ℕ}, 0 < n → ∀ {δ Tsum : ℝ}, 0 < δ → 0 < Tsum →
        ∀ {nObs : ∀ {m : ℕ}, (Fin m → ℝ) → Fin m → ℕ}
          {t : ∀ {m : ℕ}, (T : Fin m → ℝ) → (j : Fin m) → Fin (nObs T j) → ℝ}
          {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P],
          HasNoiseKLBound P Cnoise → HasSnakeSchedule n Tsum Ccvrtm nObs t →
          C * max ((Tsum / (n : ℝ)) ^ (2 * β + (d : ℝ) + 1)) Tsum⁻¹ ≤ δ ^ (d - 1) →
          δ ^ (d - 1) ≤ C⁻¹ * min 1 ((n : ℝ) / Tsum) →
          (∀ x₀ ∈ unitCube d,
            ENNReal.ofReal (δ ^ (2 * β) +
              (δ ^ (-((d - 1 : ℕ) : ℝ)) * (n : ℝ) * Tsum⁻¹) ^
                (-(2 * β / (2 * (β + 1) + (d : ℝ))))) ≤
              ENNReal.ofReal C * ⨅ fHat : PointwiseEstimator n d x₀,
                ⨆ θ : snakeParamClass d β L Lβ δ Tsum,
                  ∫⁻ y, pointwiseLoss x₀ (fHat.1 y) θ.1.f ^ (2 : ℝ)
                    ∂(obsLaw (snakeObs n nObs t θ.1) P)) ∧
          (ENNReal.ofReal (δ ^ (2 * β) +
            ((δ ^ (-((d - 1 : ℕ) : ℝ)) * (n : ℝ) * Tsum⁻¹) /
              Real.log (δ ^ (-((d - 1 : ℕ) : ℝ)) * (n : ℝ) * Tsum⁻¹)) ^
                (-(2 * β / (2 * (β + 1) + (d : ℝ))))) ≤
            ENNReal.ofReal C * ⨅ fHat : SupEstimator n d (unitCube d),
              ⨆ θ : snakeParamClass d β L Lβ δ Tsum,
                ∫⁻ y, supLoss (unitCube d) (fHat.1 y) θ.1.f ^ (2 : ℝ)
                  ∂(obsLaw (snakeObs n nObs t θ.1) P)) ∧
          (ENNReal.ofReal (δ ^ (2 * β) +
            (δ ^ (-((d - 1 : ℕ) : ℝ)) * (n : ℝ) * Tsum⁻¹) ^
              (-(2 * β / (2 * (β + 1) + (d : ℝ))))) ≤
            ENNReal.ofReal C * ⨅ fHat : JointMeasurableEstimator n d,
              ⨆ θ : snakeParamClass d β L Lβ δ Tsum,
                ∫⁻ y, euclideanLpLoss (unitCube d) 2 (fHat.1 y) θ.1.f ^ (2 : ℝ)
                  ∂(obsLaw (snakeObs n nObs t θ.1) P)) := by
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  let γ : ℝ := 2 * (β + 1) + (d : ℝ); have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  obtain ⟨C_prob, hC_prob, hprob_all⟩ :=
    snake_probabilistic (Cnoise := Cnoise) (Ccvrtm := Ccvrtm) hd hβ hL hLβ one_le_two
  obtain ⟨C_det, hC_det, hdet_all⟩ := snake_deterministic hd hβ hL hLβ one_le_two
  let C : ℝ := max (Real.exp 1)
    (max C_prob (max (C_det ^ (d - 1)) (max C_det (4 * C_prob ^ 2 + 8 * C_det ^ 2))))
  have hC_pos : 0 < C := lt_of_lt_of_le (Real.exp_pos 1) (le_max_left _ _)
  have hCprob_le : C_prob ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCdet_pow_le : C_det ^ (d - 1) ≤ C :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCdet_le : C_det ≤ C :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hC_comb : 4 * C_prob ^ 2 + 8 * C_det ^ 2 ≤ C :=
    (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨C, hC_pos, fun {n} hn {δ Tsum} hδ hTsum {nObs t P} _ hNoise hSched hc1 hc2 ↦ ?_⟩
  have hprob_c1 : C_prob * max ((Tsum / (n : ℝ)) ^ (2 * β + (d : ℝ) + 1)) Tsum⁻¹ ≤ δ ^ (d - 1) :=
    (mul_le_mul_of_nonneg_right hCprob_le (by positivity)).trans hc1
  have hprob_c2 : δ ^ (d - 1) ≤ C_prob⁻¹ * min 1 ((n : ℝ) / Tsum) :=
    hc2.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hC_prob hCprob_le) (by positivity))
  obtain ⟨hprob_pt, hprob_sup, hprob_lp⟩ :=
    hprob_all hn hδ hTsum hNoise hSched hprob_c1 hprob_c2
  have hδ_det : δ ∈ Set.Ioc 0 C_det⁻¹ := by
    refine ⟨hδ, ?_⟩
    have hpow_le : δ ^ (d - 1) ≤ (C_det⁻¹) ^ (d - 1) := by
      rw [inv_pow]
      exact (hc2.trans (mul_le_of_le_one_right (inv_nonneg.mpr hC_pos.le) (min_le_left _ _))).trans
        (inv_anti₀ (pow_pos hC_det _) hCdet_pow_le)
    by_contra hgt; push Not at hgt
    exact absurd (pow_lt_pow_left₀ hgt (inv_pos.mpr hC_det).le (by omega : d - 1 ≠ 0))
      (not_lt.mpr hpow_le)
  have hTsum_det : C_det * Tsum⁻¹ ≤ δ ^ (d - 1) :=
    ((mul_le_mul_of_nonneg_right hCdet_le (inv_pos.mpr hTsum).le).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hC_pos.le)).trans hc1
  let M_rate : ℝ := δ ^ (-((d - 1 : ℕ) : ℝ)) * (n : ℝ) * Tsum⁻¹
  have hM_swap : δ ^ (-((d - 1 : ℕ) : ℝ)) * Tsum⁻¹ * (n : ℝ) = M_rate := by dsimp [M_rate]; ring
  have hM_ge_C : C ≤ M_rate := by
    have h1 : δ ^ (d - 1) ≤ C⁻¹ * ((n : ℝ) / Tsum) :=
      hc2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (inv_nonneg.mpr hC_pos.le))
    have h2 : C * δ ^ (d - 1) ≤ (n : ℝ) / Tsum := by
      have hm := mul_le_mul_of_nonneg_left h1 hC_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul] at hm
    have hδp : 0 < δ ^ (d - 1) := pow_pos hδ _
    calc C = (C * δ ^ (d - 1)) * (δ ^ (d - 1))⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hδp.ne', mul_one]
      _ ≤ ((n : ℝ) / Tsum) * (δ ^ (d - 1))⁻¹ := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = M_rate := by
          dsimp [M_rate]; rw [← Real.rpow_natCast δ (d - 1), ← Real.rpow_neg hδ.le, div_eq_mul_inv]
          ring
  have hM_ge_e : Real.exp 1 ≤ M_rate := (le_max_left _ _).trans hM_ge_C
  have hM_pos : 0 < M_rate := (Real.exp_pos 1).trans_le hM_ge_e
  have hlogM_pos : 0 < Real.log M_rate :=
    Real.log_pos (lt_of_lt_of_le (by linarith [Real.add_one_le_exp (1 : ℝ)]) hM_ge_e)
  have hcont_smooth : ∀ θ ∈ snakeParamClass d β L Lβ δ Tsum, ContinuousOn θ.f (unitCube d) :=
    fun θ hθ ↦ (continuous_of_mem_holderClassVec hβ (fun k ↦ (hL k).le) hLβ.le
      (by rw [← odeSmoothClass_def]; exact (mem_snakeParamClass_iff.mp hθ).2.1)).continuousOn
  have hsq_rpow : ∀ {w : ℝ}, 0 ≤ w → (w ^ (-(β / γ))) ^ 2 = w ^ (-(2 * β / γ)) := fun {w} hw ↦ by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hw]; congr 1; push_cast; ring
  have hsq_δ : (δ ^ β) ^ 2 = δ ^ (2 * β) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hδ.le]; congr 1; push_cast; ring
  have hobs_eq : ∀ {m : ℕ} {f₀ f₁ : VF d} {xInit : Fin m → Euc d} {T : Fin m → ℝ},
      (∀ (j : Fin m) (s : ℝ), odeFlow f₀ (xInit j) s = odeFlow f₁ (xInit j) s) →
      ∀ k : Fin n,
        snakeObs n nObs t ⟨m, f₀, xInit, T⟩ k = snakeObs n nObs t ⟨m, f₁, xInit, T⟩ k :=
    fun hfl k ↦ snakeObs_congr_of_flow (t := t) hfl k
  obtain ⟨m_z, xInit_z, T_z, f₀_z, f₁_z, hθ₀_z, hθ₁_z, hfl_z, hpt_z, hlp_z⟩ :=
    hdet_all 0 (mem_unitCube_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩) δ hδ_det hTsum hTsum_det
  refine ⟨fun x₀ hx₀ ↦ ?_, ?_, ?_⟩
  · obtain ⟨m, xInit, T, f₀, f₁, hθ₀, hθ₁, hfl, hpt_x₀, _⟩ :=
      hdet_all x₀ hx₀ δ hδ_det hTsum hTsum_det
    have hp := hprob_pt x₀ hx₀; rw [hM_swap] at hp
    have hc := combine_prob_det_expectation_sq_target
      (P := fun θ : TrajectoryFamily d ↦ obsLaw (snakeObs n nObs t θ) P)
      (fun _ _ ↦ instIsProbabilityMeasureObsLaw _ P) (fun θ : TrajectoryFamily d ↦ θ.f)
      ⟨0, mem_pointwiseEstimator_iff.mpr measurable_const⟩
      (fun _ hfHat _ _ ↦
        (measurable_pointwiseLoss x₀ _ _ (mem_pointwiseEstimator_iff.mp hfHat)).aemeasurable)
      hC_prob hC_det (by positivity) (norm_nonneg _) (Real.rpow_nonneg hδ.le β) hpt_x₀ hC_comb hp
      (master_deterministic_pointwise (fTarget := fun θ : TrajectoryFamily d ↦ θ.f)
        (P := P) hθ₀ hθ₁ (hobs_eq hfl) x₀)
    rwa [add_comm, hsq_rpow hM_pos.le, hsq_δ] at hc
  · have hsup_sep : ENNReal.ofReal (δ ^ β / C_det) ≤ supLoss (unitCube d) f₀_z f₁_z := by
      refine (ENNReal.ofReal_le_ofReal ((div_le_iff₀' hC_det).mpr hpt_z)).trans ?_
      rw [← dist_eq_norm, ← edist_dist, supLoss_def]
      exact le_biSup (fun x ↦ edist (f₀_z x) (f₁_z x))
        (mem_unitCube_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩)
    have hp := hprob_sup; rw [hM_swap] at hp
    have hc := combine_prob_det_expectation_sq_target
      (P := fun θ : TrajectoryFamily d ↦ obsLaw (snakeObs n nObs t θ) P)
      (fun _ _ ↦ instIsProbabilityMeasureObsLaw _ P) (fun θ : TrajectoryFamily d ↦ θ.f)
      ⟨0, zero_mem_supEstimator n d (unitCube d)⟩
      (fun _ hfHat θ hθ ↦
        ((mem_supEstimator_iff.mp hfHat) θ.f (hcont_smooth θ hθ)).aemeasurable)
      hC_prob hC_det (by positivity) (by positivity) (Real.rpow_nonneg hδ.le β)
      (mul_div_cancel₀ _ hC_det.ne').ge hC_comb hp
      (master_deterministic_sup (fTarget := fun θ : TrajectoryFamily d ↦ θ.f)
        (P := P) hθ₀_z hθ₁_z (hobs_eq hfl_z) (by positivity) hsup_sep)
    rwa [add_comm, hsq_rpow (div_pos hM_pos hlogM_pos).le, hsq_δ] at hc
  · have hp := hprob_lp; rw [hM_swap] at hp
    have hc := combine_prob_det_expectation_sq_target
      (P := fun θ : TrajectoryFamily d ↦ obsLaw (snakeObs n nObs t θ) P)
      (fun _ _ ↦ instIsProbabilityMeasureObsLaw _ P) (fun θ : TrajectoryFamily d ↦ θ.f)
      ⟨0, mem_jointMeasurableEstimator_iff.mpr measurable_const⟩
      (fun _ hfHat θ hθ ↦
        (measurable_euclideanLpLoss_of_continuousOn (measurableSet_unitCube d) two_pos
          (hcont_smooth θ hθ) (mem_jointMeasurableEstimator_iff.mp hfHat)).aemeasurable)
      hC_prob hC_det (by positivity) (by positivity) (Real.rpow_nonneg hδ.le β)
      (mul_div_cancel₀ _ hC_det.ne').ge hC_comb hp
      (master_deterministic_lp (fTarget := fun θ : TrajectoryFamily d ↦ θ.f)
        (P := P) hθ₀_z hθ₁_z (hobs_eq hfl_z) one_le_two (by positivity)
        (ofReal_div_le_of_mul_le hC_det hlp_z))
    rwa [add_comm, hsq_rpow hM_pos.le, hsq_δ] at hc

/-- **Remark 4.12(iii)** (first balancing equivalence, `sec_snake.tex`, lines 432–440):
the probabilistic snake rate is bounded above by `δ ^ (2 * β)` if and only if
`((n : ℝ) / Tsum) ^ (-(1 / (2 * (β + 1) + 1))) ≤ δ`. -/
theorem snake_rate_compare_iff {d n : ℕ} (hd : 2 ≤ d) (hn : 0 < n) {β δ Tsum : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hTsum : 0 < Tsum) :
    (δ ^ (-((d - 1 : ℕ) : ℝ)) * (n : ℝ) * Tsum⁻¹) ^ (-(2 * β / (2 * (β + 1) + (d : ℝ)))) ≤
        δ ^ (2 * β) ↔
      ((n : ℝ) / Tsum) ^ (-(1 / (2 * (β + 1) + 1))) ≤ δ := by
  let γ : ℝ := 2 * (β + 1) + (d : ℝ); have hγ : 0 < γ := by dsimp [γ]; positivity
  let Γ₁ : ℝ := 2 * (β + 1) + 1; have hΓ₁ : 0 < Γ₁ := by dsimp [Γ₁]; positivity
  have hd_eq : γ = Γ₁ + ((d - 1 : ℕ) : ℝ) := by
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    dsimp [γ, Γ₁]; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hB_pos : 0 < δ ^ (-((d - 1 : ℕ) : ℝ)) * (n : ℝ) * Tsum⁻¹ := by positivity
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hB_pos _) (Real.rpow_pos_of_pos hδ _),
    ← Real.log_le_log_iff (Real.rpow_pos_of_pos (div_pos hn_pos hTsum) _) hδ,
    Real.log_rpow hB_pos, Real.log_rpow hδ (2 * β), Real.log_rpow (div_pos hn_pos hTsum),
    Real.log_mul (mul_pos (Real.rpow_pos_of_pos hδ _) hn_pos).ne' (inv_pos.mpr hTsum).ne',
    Real.log_mul (Real.rpow_pos_of_pos hδ _).ne' hn_pos.ne',
    Real.log_rpow hδ (-((d - 1 : ℕ) : ℝ)), Real.log_inv, Real.log_div hn_pos.ne' hTsum.ne']
  change -(2 * β / γ) * (-((d - 1 : ℕ) : ℝ) * Real.log δ + Real.log (n : ℝ) + -Real.log Tsum) ≤
      2 * β * Real.log δ ↔
    -(1 / Γ₁) * (Real.log (n : ℝ) - Real.log Tsum) ≤ Real.log δ
  have hdiv_lhs : -(1 / Γ₁) * (Real.log (n : ℝ) - Real.log Tsum) =
      (-(Real.log (n : ℝ) - Real.log Tsum)) / Γ₁ := by ring
  constructor <;> intro h
  · have hm := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ γ / (2 * β))
    have hl : γ / (2 * β) * (-(2 * β / γ) * (-((d - 1 : ℕ) : ℝ) * Real.log δ +
        Real.log (n : ℝ) + -Real.log Tsum)) =
        ((d - 1 : ℕ) : ℝ) * Real.log δ - (Real.log (n : ℝ) - Real.log Tsum) := by
      field_simp [hβ.ne', hγ.ne']; ring
    have hr : γ / (2 * β) * (2 * β * Real.log δ) =
        (Γ₁ + ((d - 1 : ℕ) : ℝ)) * Real.log δ := by
      rw [← hd_eq]; field_simp [hβ.ne']
    rw [hl, hr] at hm
    rw [hdiv_lhs, div_le_iff₀ hΓ₁]
    linarith
  · have hΓ₁_le : -(Real.log (n : ℝ) - Real.log Tsum) ≤ Real.log δ * Γ₁ := by
      rwa [hdiv_lhs, div_le_iff₀ hΓ₁] at h
    have hγ_le : -(-((d - 1 : ℕ) : ℝ) * Real.log δ + Real.log (n : ℝ) + -Real.log Tsum) ≤
        γ * Real.log δ := by
      rw [hd_eq]; linarith
    have hm := mul_le_mul_of_nonneg_left hγ_le (by positivity : 0 ≤ 2 * β / γ)
    linarith [show 2 * β / γ * -(-((d - 1 : ℕ) : ℝ) * Real.log δ + Real.log (n : ℝ) +
        -Real.log Tsum) = -(2 * β / γ) * (-((d - 1 : ℕ) : ℝ) * Real.log δ +
        Real.log (n : ℝ) + -Real.log Tsum) by ring,
      show 2 * β / γ * (γ * Real.log δ) = 2 * β * Real.log δ by field_simp [hγ.ne']]

/-- **Remark 4.12(iii)** (optimal-covering specialization, `sec_snake.tex`, lines 441–445): when
`Tsum⁻¹ = δ ^ (d - 1)`, the balancing condition `((n : ℝ) / Tsum) ^ (-(1 / (2 * (β + 1) + 1))) ≤ δ`
is equivalent to `(n : ℝ) ^ (-(1 / (2 * (β + 1) + d))) ≤ δ`. -/
theorem snake_rate_optimal_cover_compare_iff {d n : ℕ} (hd : 2 ≤ d) (hn : 0 < n) {β δ Tsum : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hTsum : Tsum⁻¹ = δ ^ (d - 1)) :
    ((n : ℝ) / Tsum) ^ (-(1 / (2 * (β + 1) + 1))) ≤ δ ↔
      (n : ℝ) ^ (-(1 / (2 * (β + 1) + (d : ℝ)))) ≤ δ := by
  let γ : ℝ := 2 * (β + 1) + (d : ℝ); have hγ : 0 < γ := by dsimp [γ]; positivity
  let Γ₁ : ℝ := 2 * (β + 1) + 1; have hΓ₁ : 0 < Γ₁ := by dsimp [Γ₁]; positivity
  have hd_eq : γ = Γ₁ + ((d - 1 : ℕ) : ℝ) := by
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    dsimp [γ, Γ₁]; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv_eq : (n : ℝ) / Tsum = (n : ℝ) * δ ^ (d - 1) := by rw [div_eq_mul_inv, hTsum]
  rw [hdiv_eq, ← Real.log_le_log_iff (Real.rpow_pos_of_pos (by positivity) _) hδ,
    ← Real.log_le_log_iff (Real.rpow_pos_of_pos hn_pos _) hδ,
    Real.log_rpow (by positivity), Real.log_rpow hn_pos,
    Real.log_mul hn_pos.ne' (pow_pos hδ _).ne', Real.log_pow]
  change -(1 / Γ₁) * (Real.log (n : ℝ) + ((d - 1 : ℕ) : ℝ) * Real.log δ) ≤ Real.log δ ↔
    -(1 / γ) * Real.log (n : ℝ) ≤ Real.log δ
  have hdiv_lhs : -(1 / Γ₁) * (Real.log (n : ℝ) + ((d - 1 : ℕ) : ℝ) * Real.log δ) =
      (-(Real.log (n : ℝ) + ((d - 1 : ℕ) : ℝ) * Real.log δ)) / Γ₁ := by ring
  have hdiv_rhs : -(1 / γ) * Real.log (n : ℝ) = (-Real.log (n : ℝ)) / γ := by ring
  rw [hdiv_lhs, hdiv_rhs, div_le_iff₀ hΓ₁, div_le_iff₀ hγ]
  constructor <;> intro h <;> rw [hd_eq] at * <;> linarith

/-- **Corollary 4.13** (`\label{cor:snake:combined:nice}`, repaired with `ENNReal.ofReal C *` on
LHS): sample-size-only expected squared-error minimax lower bounds in the snake model for
pointwise, supremum, and $L^2([0, 1]^d)$ losses. -/
theorem snake_combined_nice {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ Cnoise Ccvrtm : ℝ}
    (hL : ∀ k, 0 < L k) (hLβ : 0 < Lβ) :
    ∃ C > (0 : ℝ),
      ∀ {n : ℕ}, 0 < n → ∀ {δ Tsum : ℝ}, 0 < δ → 0 < Tsum →
        ∀ {nObs : ∀ {m : ℕ}, (Fin m → ℝ) → Fin m → ℕ}
          {t : ∀ {m : ℕ}, (T : Fin m → ℝ) → (j : Fin m) → Fin (nObs T j) → ℝ}
          {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P],
          HasNoiseKLBound P Cnoise → HasSnakeSchedule n Tsum Ccvrtm nObs t →
          C * max ((Tsum / (n : ℝ)) ^ (2 * β + (d : ℝ) + 1)) Tsum⁻¹ ≤ δ ^ (d - 1) →
          δ ^ (d - 1) ≤ C⁻¹ * min 1 ((n : ℝ) / Tsum) →
          (∀ x₀ ∈ unitCube d,
            ENNReal.ofReal ((n : ℝ) ^ (-(2 * β / (2 * (β + 1) + (d : ℝ))))) ≤
              ENNReal.ofReal C * ⨅ fHat : PointwiseEstimator n d x₀,
                ⨆ θ : snakeParamClass d β L Lβ δ Tsum,
                  ∫⁻ y, pointwiseLoss x₀ (fHat.1 y) θ.1.f ^ (2 : ℝ)
                    ∂(obsLaw (snakeObs n nObs t θ.1) P)) ∧
          (ENNReal.ofReal (((n : ℝ) / Real.log (n : ℝ)) ^
              (-(2 * β / (2 * (β + 1) + (d : ℝ))))) ≤
            ENNReal.ofReal C * ⨅ fHat : SupEstimator n d (unitCube d),
              ⨆ θ : snakeParamClass d β L Lβ δ Tsum,
                ∫⁻ y, supLoss (unitCube d) (fHat.1 y) θ.1.f ^ (2 : ℝ)
                  ∂(obsLaw (snakeObs n nObs t θ.1) P)) ∧
          (ENNReal.ofReal ((n : ℝ) ^ (-(2 * β / (2 * (β + 1) + (d : ℝ))))) ≤
            ENNReal.ofReal C * ⨅ fHat : JointMeasurableEstimator n d,
              ⨆ θ : snakeParamClass d β L Lβ δ Tsum,
                ∫⁻ y, euclideanLpLoss (unitCube d) 2 (fHat.1 y) θ.1.f ^ (2 : ℝ)
                  ∂(obsLaw (snakeObs n nObs t θ.1) P)) := by
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  let γ : ℝ := 2 * (β + 1) + (d : ℝ); have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  obtain ⟨C₀, hC₀, hcomb⟩ := snake_combined (Cnoise := Cnoise) (Ccvrtm := Ccvrtm) hd hβ hL hLβ
  let C : ℝ := max (Real.exp 1) C₀
  have hC_pos : 0 < C := lt_of_lt_of_le (Real.exp_pos 1) (le_max_left _ _)
  have hC_ge1 : (1 : ℝ) ≤ C :=
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) ≤ Real.exp 1).trans (le_max_left _ _)
  have hC₀_le : C₀ ≤ C := le_max_right _ _
  refine ⟨C, hC_pos, fun {n} hn {δ Tsum} hδ hTsum {nObs t P} _ hNoise hSched hc1 hc2 ↦ ?_⟩
  have hcomb_c1 : C₀ * max ((Tsum / (n : ℝ)) ^ (2 * β + (d : ℝ) + 1)) Tsum⁻¹ ≤ δ ^ (d - 1) :=
    (mul_le_mul_of_nonneg_right hC₀_le (by positivity)).trans hc1
  have hcomb_c2 : δ ^ (d - 1) ≤ C₀⁻¹ * min 1 ((n : ℝ) / Tsum) :=
    hc2.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hC₀ hC₀_le) (by positivity))
  obtain ⟨hpt_c, hsup_c, hlp_c⟩ := hcomb hn hδ hTsum hNoise hSched hcomb_c1 hcomb_c2
  let M_rate : ℝ := δ ^ (-((d - 1 : ℕ) : ℝ)) * (n : ℝ) * Tsum⁻¹
  have hδp : 0 < δ ^ (d - 1) := pow_pos hδ _
  have hδ_neg : δ ^ (-((d - 1 : ℕ) : ℝ)) = (δ ^ (d - 1))⁻¹ := by
    rw [← Real.rpow_natCast δ (d - 1), ← Real.rpow_neg hδ.le]
  have hM_ge_C : C ≤ M_rate := by
    have h1 : δ ^ (d - 1) ≤ C⁻¹ * ((n : ℝ) / Tsum) :=
      hc2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (inv_nonneg.mpr hC_pos.le))
    have h2 : C * δ ^ (d - 1) ≤ (n : ℝ) / Tsum := by
      have hm := mul_le_mul_of_nonneg_left h1 hC_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul] at hm
    calc C = (C * δ ^ (d - 1)) * (δ ^ (d - 1))⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hδp.ne', mul_one]
      _ ≤ ((n : ℝ) / Tsum) * (δ ^ (d - 1))⁻¹ := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = M_rate := by dsimp [M_rate]; rw [hδ_neg, div_eq_mul_inv]; ring
  have hM_le_n : M_rate ≤ (n : ℝ) := by
    have hT_inv : Tsum⁻¹ ≤ δ ^ (d - 1) :=
      (le_mul_of_one_le_left (inv_pos.mpr hTsum).le hC_ge1).trans
        ((mul_le_mul_of_nonneg_left (le_max_right _ _) hC_pos.le).trans hc1)
    have hmul := mul_le_mul_of_nonneg_left hT_inv
      (mul_pos (Real.rpow_pos_of_pos hδ (-((d - 1 : ℕ) : ℝ))) (Nat.cast_pos.mpr hn)).le
    refine hmul.trans_eq ?_
    rw [hδ_neg]; field_simp [hδp.ne']
  have hM_ge_e : Real.exp 1 ≤ M_rate := (le_max_left _ _).trans hM_ge_C
  have hM_pos : 0 < M_rate := (Real.exp_pos 1).trans_le hM_ge_e
  have hlogM_pos : 0 < Real.log M_rate :=
    Real.log_pos (lt_of_lt_of_le (by linarith [Real.add_one_le_exp (1 : ℝ)]) hM_ge_e)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    hlogM_pos.trans_le (Real.log_le_log hM_pos hM_le_n)
  have hn_pow_le : (n : ℝ) ^ (-(2 * β / γ)) ≤ δ ^ (2 * β) + M_rate ^ (-(2 * β / γ)) :=
    (Real.rpow_le_rpow_of_nonpos hM_pos hM_le_n (neg_nonpos.mpr (by positivity))).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg hδ.le _))
  have hsup_pow_le : ((n : ℝ) / Real.log (n : ℝ)) ^ (-(2 * β / γ)) ≤
      δ ^ (2 * β) + (M_rate / Real.log M_rate) ^ (-(2 * β / γ)) :=
    (Real.rpow_le_rpow_of_nonpos (div_pos hM_pos hlogM_pos)
      (div_log_mono_on_exp_one hM_ge_e hM_le_n) (neg_nonpos.mpr (by positivity))).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg hδ.le _))
  refine ⟨fun x₀ hx₀ ↦ ?_, ?_, ?_⟩
  · exact (ENNReal.ofReal_le_ofReal hn_pow_le).trans
      ((hpt_c x₀ hx₀).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC₀_le) _))
  · exact (ENNReal.ofReal_le_ofReal hsup_pow_le).trans
      (hsup_c.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC₀_le) _))
  · exact (ENNReal.ofReal_le_ofReal hn_pow_le).trans
      (hlp_c.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC₀_le) _))

/-! ### 3. Refutation of RHS constant in printed Corollary 4.13 and joint non-vacuity -/

private lemma pointwise_zero_expectation_le {n : ℕ}
    {L : Fin (strictFloorNat (1 : ℝ) + 1) → ℝ} {Lβ δ Tsum : ℝ} (hL0 : 0 ≤ L 0)
    (hθ_ne : (snakeParamClass 2 1 L Lβ δ Tsum).Nonempty)
    (nObs : ∀ {m : ℕ}, (Fin m → ℝ) → Fin m → ℕ)
    (t : ∀ {m : ℕ}, (T : Fin m → ℝ) → (j : Fin m) → Fin (nObs T j) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure P] :
    (⨅ fHat : PointwiseEstimator n 2 0,
      ⨆ θ : snakeParamClass 2 1 L Lβ δ Tsum,
        ∫⁻ y, pointwiseLoss 0 (fHat.1 y) θ.1.f ^ (2 : ℝ)
          ∂(obsLaw (snakeObs n nObs t θ.1) P)) ≤ ENNReal.ofReal (2 * L 0 ^ 2) := by
  have : Nonempty (snakeParamClass 2 1 L Lβ δ Tsum) := hθ_ne.to_subtype
  let fZero : PointwiseEstimator n 2 0 := ⟨0, mem_pointwiseEstimator_iff.mpr measurable_const⟩
  refine ciInf_le_of_le (OrderBot.bddBelow _) fZero (ciSup_le fun θ ↦ ?_)
  have hf_vec : θ.1.f ∈ holderClassVec 2 2 1 L Lβ :=
    (odeSmoothClass_def 2 1 L Lβ) ▸ (mem_snakeParamClass_iff.mp θ.2).2.1
  have hnorm : ‖(0 : VF 2) 0 - θ.1.f 0‖ ≤ Real.sqrt 2 * L 0 := by
    rw [Pi.zero_apply, zero_sub, norm_neg]
    exact norm_le_of_mem_holderClassVec hL0 hf_vec 0
  have hpt : ∀ y : Fin n → Euc 2,
      pointwiseLoss 0 (fZero.1 y) θ.1.f ^ (2 : ℝ) ≤
        ENNReal.ofReal (2 * L 0 ^ 2) := fun _ ↦ by
    change pointwiseLoss 0 (0 : VF 2) θ.1.f ^ (2 : ℝ) ≤ _
    rw [pointwiseLoss_eq_ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
      Real.rpow_two]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rwa [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  have hprob := instIsProbabilityMeasureObsLaw (snakeObs n nObs t θ.1) P
  exact (lintegral_mono hpt).trans_eq (by rw [lintegral_const, hprob.measure_univ, mul_one])

/-- **Genuine-carrier counterexample to printed Corollary 4.13** (`sec_snake.tex`, lines 474–486):
no constant `C > 0` can satisfy both Corollary 4.11's pointwise bound and printed Corollary 4.13's
RHS-constant pointwise bound (`ENNReal.ofReal (C * n ^ (-1/3)) ≤ Risk_pt`) on `d = 2, β = 1` with
fixed small smoothness bounds `L _ = Lβ = (32 K_T)⁻¹`, `P = multivariateGaussian 0 1`, and the
uniform midpoint schedule (`Ccvrtm = 2`). -/
theorem not_snake_combined_nice_rhs_const :
    let K_T : ℝ := max 1 (snakeC_Tsum (by omega : 2 ≤ 2) (by norm_num : (1 : ℝ) ≤ 1))
    let ε : ℝ := (32 * K_T)⁻¹
    let L : Fin (strictFloorNat (1 : ℝ) + 1) → ℝ := fun _ ↦ ε
    let Lβ : ℝ := ε
    let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1
    ¬ ∃ C > (0 : ℝ),
      ∀ {n : ℕ}, 0 < n → ∀ {δ Tsum : ℝ}, 0 < δ → 0 < Tsum →
        ∀ {nObs : ∀ {m : ℕ}, (Fin m → ℝ) → Fin m → ℕ}
          {t : ∀ {m : ℕ}, (T : Fin m → ℝ) → (j : Fin m) → Fin (nObs T j) → ℝ},
          HasSnakeSchedule n Tsum 2 nObs t →
          C * max ((Tsum / (n : ℝ)) ^ (2 * (1 : ℝ) + (2 : ℝ) + 1)) Tsum⁻¹ ≤ δ ^ (2 - 1) →
          δ ^ (2 - 1) ≤ C⁻¹ * min 1 ((n : ℝ) / Tsum) →
          let M_rate : ℝ := δ ^ (-((2 - 1 : ℕ) : ℝ)) * (n : ℝ) * Tsum⁻¹
          (ENNReal.ofReal (δ ^ (2 * (1 : ℝ)) +
              M_rate ^ (-(2 * (1 : ℝ) / (2 * ((1 : ℝ) + 1) + (2 : ℝ))))) ≤
            ENNReal.ofReal C * ⨅ fHat : PointwiseEstimator n 2 0,
              ⨆ θ : snakeParamClass 2 1 L Lβ δ Tsum,
                ∫⁻ y, pointwiseLoss 0 (fHat.1 y) θ.1.f ^ (2 : ℝ)
                  ∂(obsLaw (snakeObs n nObs t θ.1) P)) ∧
          (ENNReal.ofReal (C * (n : ℝ) ^ (-(2 * (1 : ℝ) / (2 * ((1 : ℝ) + 1) + (2 : ℝ))))) ≤
            ⨅ fHat : PointwiseEstimator n 2 0,
              ⨆ θ : snakeParamClass 2 1 L Lβ δ Tsum,
                ∫⁻ y, pointwiseLoss 0 (fHat.1 y) θ.1.f ^ (2 : ℝ)
                  ∂(obsLaw (snakeObs n nObs t θ.1) P)) := by
  intro K_T ε L Lβ P
  have hd : 2 ≤ 2 := le_rfl
  have hβ : (1 : ℝ) ≤ 1 := le_rfl
  have hKT_ge1 : 1 ≤ K_T := le_max_left _ _
  have hKT_cov : snakeC_Tsum hd hβ ≤ K_T := le_max_right _ _
  have hKT_pos : 0 < K_T := zero_lt_one.trans_le hKT_ge1
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le : ε ≤ 1 / 32 := by
    dsimp [ε]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 32) (by nlinarith)).trans_eq (by norm_num)
  rintro ⟨C, hC_pos, hclaim⟩
  rcases lt_or_ge C 1 with hC_lt1 | hC_ge1
  · let δ : ℝ := 1
    let Tsum : ℝ := max (snakeC_Tsum hd hβ * ε⁻¹) 1
    have hTsum_ge1 : 1 ≤ Tsum := le_max_right _ _
    have hTsum_pos : 0 < Tsum := zero_lt_one.trans_le hTsum_ge1
    let n : ℕ := ⌈Tsum⌉₊
    have hn_pos : 0 < n := Nat.ceil_pos.mpr hTsum_pos
    have hn_ge : Tsum ≤ (n : ℝ) := Nat.le_ceil Tsum
    have hT_inv : Tsum⁻¹ ≤ 1 := (inv_le_one₀ hTsum_pos).mpr hTsum_ge1
    have hTn : Tsum / (n : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hn_pos)).mpr hn_ge
    have hmax_le1 : max ((Tsum / (n : ℝ)) ^ (2 * (1 : ℝ) + (2 : ℝ) + 1)) Tsum⁻¹ ≤ 1 := by
      refine max_le ?_ hT_inv
      rw [show 2 * (1 : ℝ) + (2 : ℝ) + 1 = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_one₀ (by positivity) hTn
    have hc1 : C * max ((Tsum / (n : ℝ)) ^ (2 * (1 : ℝ) + (2 : ℝ) + 1)) Tsum⁻¹ ≤ δ ^ (2 - 1) := by
      simpa [δ] using (mul_le_of_le_one_right hC_pos.le hmax_le1).trans hC_lt1.le
    have hc2 : δ ^ (2 - 1) ≤ C⁻¹ * min 1 ((n : ℝ) / Tsum) := by
      rw [min_eq_left ((one_le_div hTsum_pos).mpr hn_ge), mul_one]
      simpa [δ] using (one_le_inv₀ hC_pos).mpr hC_lt1.le
    have hθ_ne : (snakeParamClass 2 1 L Lβ δ Tsum).Nonempty := by
      refine exists_snakeParamClass_null hd hβ (fun _ ↦ hε_pos) hε_pos zero_lt_one
        (Real.one_le_sqrt.mpr (by norm_num)) ?_
      simp only [δ, L, one_rpow, mul_one]; exact le_max_left _ _
    have hbound := (hclaim hn_pos zero_lt_one hTsum_pos
      (hasSnakeSchedule_uniformSnakeSchedule hn_pos hTsum_pos) hc1 hc2).1
    have hzero := pointwise_zero_expectation_le (n := n) (L := L) hε_pos.le hθ_ne
      (fun {m} ↦ uniformSnakeNObs n Tsum) (fun {m} ↦ uniformSnakeTime n Tsum) P
    have hcomb_le := hbound.trans (mul_le_mul_right hzero (ENNReal.ofReal C))
    rw [← ENNReal.ofReal_mul hC_pos.le] at hcomb_le
    have h1_lt : (1 : ℝ) < δ ^ (2 * (1 : ℝ)) +
        (δ ^ (-((2 - 1 : ℕ) : ℝ)) * (n : ℝ) * Tsum⁻¹) ^
          (-(2 * (1 : ℝ) / (2 * ((1 : ℝ) + 1) + (2 : ℝ)))) := by
      have hpos_term : 0 < (δ ^ (-((2 - 1 : ℕ) : ℝ)) * (n : ℝ) * Tsum⁻¹) ^
          (-(2 * (1 : ℝ) / (2 * ((1 : ℝ) + 1) + (2 : ℝ)))) :=
        Real.rpow_pos_of_pos (by positivity) _
      simpa [δ] using hpos_term
    have hrhs_lt : C * (2 * L 0 ^ 2) < 1 := by
      have h2ε : 2 * L 0 ^ 2 ≤ 1 := by
        dsimp [L]; nlinarith [hε_pos, hε_le]
      nlinarith
    exact absurd ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb_le)
      (not_le.mpr (hrhs_lt.trans h1_lt))
  · let δ : ℝ := C⁻¹
    have hδ_pos : 0 < δ := inv_pos.mpr hC_pos
    have hδ_le1 : δ ≤ 1 := (inv_le_one₀ hC_pos).mpr hC_ge1
    let Tsum : ℝ := C ^ 2 * K_T * ε⁻¹
    have hTsum_pos : 0 < Tsum := by positivity
    let n : ℕ := ⌈C ^ 3 * K_T * ε⁻¹⌉₊
    have hn_base_pos : 0 < C ^ 3 * K_T * ε⁻¹ := by positivity
    have hn_pos : 0 < n := Nat.ceil_pos.mpr hn_base_pos
    have hn_ge : C ^ 3 * K_T * ε⁻¹ ≤ (n : ℝ) := Nat.le_ceil _
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hTsum_le_n : Tsum ≤ (n : ℝ) :=
      (by nlinarith : C ^ 2 * K_T * ε⁻¹ ≤ C ^ 3 * K_T * ε⁻¹).trans hn_ge
    have hc1 : C * max ((Tsum / (n : ℝ)) ^ (2 * (1 : ℝ) + (2 : ℝ) + 1)) Tsum⁻¹ ≤ δ ^ (2 - 1) := by
      rw [pow_one]
      refine (le_div_iff₀' hC_pos).mp (max_le ?_ ?_)
      · have hTn_le : Tsum / (n : ℝ) ≤ δ := by
          rw [div_le_iff₀ hn_pos_r]
          calc Tsum = (C ^ 3 * K_T * ε⁻¹) * C⁻¹ := by dsimp [Tsum]; field_simp [hC_pos.ne']
            _ ≤ (n : ℝ) * δ := mul_le_mul_of_nonneg_right hn_ge hδ_pos.le
            _ = δ * (n : ℝ) := mul_comm _ _
        rw [show 2 * (1 : ℝ) + (2 : ℝ) + 1 = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hδ5 : δ ^ 5 ≤ δ / C := by
          have h3 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ_pos.le hδ_le1
          calc δ ^ 5 = (δ * δ) * δ ^ 3 := by ring
            _ ≤ (δ * δ) * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = δ / C := by dsimp [δ]; field_simp [hC_pos.ne']
        exact (pow_le_pow_left₀ (by positivity) hTn_le 5).trans hδ5
      · have hKε : K_T⁻¹ * ε ≤ 1 := by
          have : K_T⁻¹ ≤ 1 := (inv_le_one₀ hKT_pos).mpr hKT_ge1
          nlinarith [hε_pos, hε_le]
        calc Tsum⁻¹ = (δ / C) * (K_T⁻¹ * ε) := by
              dsimp [Tsum, δ]; field_simp [hC_pos.ne', hKT_pos.ne', hε_pos.ne']
          _ ≤ (δ / C) * 1 := mul_le_mul_of_nonneg_left hKε (by positivity)
          _ = δ / C := mul_one _
    have hc2 : δ ^ (2 - 1) ≤ C⁻¹ * min 1 ((n : ℝ) / Tsum) := by
      rw [pow_one, min_eq_left ((one_le_div hTsum_pos).mpr hTsum_le_n), mul_one]
    have hθ_ne : (snakeParamClass 2 1 L Lβ δ Tsum).Nonempty := by
      refine exists_snakeParamClass_null hd hβ (fun _ ↦ hε_pos) hε_pos hδ_pos
        (hδ_le1.trans (Real.one_le_sqrt.mpr (by norm_num))) ?_
      have hδ_neg : δ ^ (-((2 - 1 : ℕ) : ℝ)) = C := by
        simp only [Nat.reduceSub, Nat.cast_one, Real.rpow_neg_one, δ, inv_inv]
      rw [hδ_neg]; dsimp [L, Tsum]
      calc snakeC_Tsum hd hβ * C * ε⁻¹ ≤ K_T * C * ε⁻¹ := by gcongr
        _ = C * (K_T * ε⁻¹) := by ring
        _ ≤ C ^ 2 * (K_T * ε⁻¹) := by nlinarith [show 0 ≤ K_T * ε⁻¹ by positivity]
        _ = C ^ 2 * K_T * ε⁻¹ := by ring
    have hbound := (hclaim hn_pos hδ_pos hTsum_pos
      (hasSnakeSchedule_uniformSnakeSchedule hn_pos hTsum_pos) hc1 hc2).2
    have hzero := pointwise_zero_expectation_le (n := n) (L := L) hε_pos.le hθ_ne
      (fun {m} ↦ uniformSnakeNObs n Tsum) (fun {m} ↦ uniformSnakeTime n Tsum) P
    have hcomb_le := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hbound.trans hzero)
    have hn_lt : (n : ℝ) < 2 * C ^ 3 * K_T * ε⁻¹ := by
      have hceil := Nat.ceil_lt_add_one hn_base_pos.le
      have h1_le : 1 ≤ C ^ 3 * K_T * ε⁻¹ := by
        have hC3 : 1 ≤ C ^ 3 := one_le_pow₀ hC_ge1
        have hε_inv1 : 1 ≤ ε⁻¹ := by dsimp [ε]; rw [inv_inv]; linarith
        nlinarith [mul_le_mul hC3 hKT_ge1 zero_le_one (by positivity)]
      linarith
    have hcube_lt :
        (2 * ε ^ 2) ^ 3 < (C * (n : ℝ) ^ (-(2 * (1 : ℝ) / (2 * ((1 : ℝ) + 1) + (2 : ℝ))))) ^ 3 := by
      have hrhs_cube : (C * (n : ℝ) ^ (-(2 * (1 : ℝ) / (2 * ((1 : ℝ) + 1) + (2 : ℝ))))) ^ 3 =
          C ^ 3 * (n : ℝ)⁻¹ := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) 3, ← Real.rpow_mul hn_pos_r.le,
          show -(2 * (1 : ℝ) / (2 * ((1 : ℝ) + 1) + (2 : ℝ))) * ((3 : ℕ) : ℝ) = -1 by norm_num,
          Real.rpow_neg_one]
      rw [hrhs_cube, lt_mul_inv_iff₀ hn_pos_r]
      have h16_lt : 16 * K_T * ε ^ 5 < 1 := by
        have hprod : 16 * K_T * ε = 1 / 2 := by
          dsimp [ε]; field_simp [hKT_pos.ne']; norm_num
        have hε4 : ε ^ 4 ≤ 1 := pow_le_one₀ hε_pos.le (hε_le.trans (by norm_num))
        calc 16 * K_T * ε ^ 5 = (16 * K_T * ε) * ε ^ 4 := by ring
          _ = (1 / 2 : ℝ) * ε ^ 4 := by rw [hprod]
          _ ≤ 1 / 2 := by linarith
          _ < 1 := by norm_num
      calc (2 * ε ^ 2) ^ 3 * (n : ℝ) < (2 * ε ^ 2) ^ 3 * (2 * C ^ 3 * K_T * ε⁻¹) :=
            mul_lt_mul_of_pos_left hn_lt (by positivity : (0 : ℝ) < (2 * ε ^ 2) ^ 3)
        _ = C ^ 3 * (16 * K_T * ε ^ 5) := by field_simp [hε_pos.ne']; ring
        _ < C ^ 3 * 1 := mul_lt_mul_of_pos_left h16_lt (by positivity)
        _ = C ^ 3 := mul_one _
    have hlt_rhs : 2 * L 0 ^ 2 < C * (n : ℝ) ^ (-(2 * (1 : ℝ) / (2 * ((1 : ℝ) + 1) + (2 : ℝ)))) :=
      lt_of_pow_lt_pow_left₀ 3 (by positivity) hcube_lt
    linarith

/-- **Joint non-vacuity witness for the snake model**: for any `C ≥ 1` on `d = 2, β = 1`,
`L _ = 1`, `Lβ = 1 / 6`, `P = multivariateGaussian 0 1`, and the uniform midpoint schedule
(`Ccvrtm = 2`), explicit parameters `(n, δ, Tsum)` satisfy `HasNoiseKLBound`, `HasSnakeSchedule`,
`\eqref{eq:snake:condition}`, `Real.exp 1 ≤ n`, and `(snakeParamClass 2 1 L Lβ δ Tsum).Nonempty`. -/
theorem snake_joint_nonvacuity {C : ℝ} (hC : 1 ≤ C) :
    let L : Fin (strictFloorNat (1 : ℝ) + 1) → ℝ := fun _ ↦ 1
    let Lβ : ℝ := 1 / 6
    let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1
    let K_T : ℝ := max 1 (snakeC_Tsum (by omega : 2 ≤ 2) (by norm_num : (1 : ℝ) ≤ 1))
    let δ : ℝ := C⁻¹
    let Tsum : ℝ := C ^ 2 * K_T
    let n : ℕ := ⌈max (Real.exp 1) (C ^ 3 * K_T)⌉₊
    0 < n ∧ 0 < δ ∧ 0 < Tsum ∧ (∀ k, 0 < L k) ∧ 0 < Lβ ∧
      HasNoiseKLBound P (1 / 2) ∧
      HasSnakeSchedule n Tsum 2 (uniformSnakeNObs n Tsum) (uniformSnakeTime n Tsum) ∧
      C * max ((Tsum / (n : ℝ)) ^ (2 * (1 : ℝ) + (2 : ℝ) + 1)) Tsum⁻¹ ≤ δ ^ (2 - 1) ∧
      δ ^ (2 - 1) ≤ C⁻¹ * min 1 ((n : ℝ) / Tsum) ∧
      Real.exp 1 ≤ (n : ℝ) ∧
      (snakeParamClass 2 1 L Lβ δ Tsum).Nonempty := by
  intro L Lβ P K_T δ Tsum n
  have hd : 2 ≤ 2 := le_rfl
  have hβ : (1 : ℝ) ≤ 1 := le_rfl
  have hC_pos : 0 < C := zero_lt_one.trans_le hC
  have hδ_pos : 0 < δ := inv_pos.mpr hC_pos
  have hδ_le1 : δ ≤ 1 := (inv_le_one₀ hC_pos).mpr hC
  have hKT_ge1 : 1 ≤ K_T := le_max_left _ _
  have hKT_pos : 0 < K_T := zero_lt_one.trans_le hKT_ge1
  have hTsum_pos : 0 < Tsum := by positivity
  have hn_pos : 0 < n := Nat.ceil_pos.mpr (lt_of_lt_of_le (Real.exp_pos 1) (le_max_left _ _))
  have hn_ge : max (Real.exp 1) (C ^ 3 * K_T) ≤ (n : ℝ) := Nat.le_ceil _
  have hn_C3 : C ^ 3 * K_T ≤ (n : ℝ) := (le_max_right _ _).trans hn_ge
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hTsum_le_n : Tsum ≤ (n : ℝ) :=
    (by nlinarith : C ^ 2 * K_T ≤ C ^ 3 * K_T).trans hn_C3
  refine ⟨hn_pos, hδ_pos, hTsum_pos, fun _ ↦ zero_lt_one, by norm_num,
    hasNoiseKLBound_multivariateGaussian_one 2,
    hasSnakeSchedule_uniformSnakeSchedule hn_pos hTsum_pos, ?_, ?_,
    (le_max_left _ _).trans hn_ge, ?_⟩
  · rw [pow_one]
    refine (le_div_iff₀' hC_pos).mp (max_le ?_ ?_)
    · have hTn_le : Tsum / (n : ℝ) ≤ δ := by
        rw [div_le_iff₀ hn_pos_r]
        calc Tsum = (C ^ 3 * K_T) * C⁻¹ := by dsimp [Tsum]; field_simp [hC_pos.ne']
          _ ≤ (n : ℝ) * δ := mul_le_mul_of_nonneg_right hn_C3 hδ_pos.le
          _ = δ * (n : ℝ) := mul_comm _ _
      rw [show 2 * (1 : ℝ) + (2 : ℝ) + 1 = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hδ5 : δ ^ 5 ≤ δ / C := by
        have h3 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ_pos.le hδ_le1
        calc δ ^ 5 = (δ * δ) * δ ^ 3 := by ring
          _ ≤ (δ * δ) * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = δ / C := by dsimp [δ]; field_simp [hC_pos.ne']
      exact (pow_le_pow_left₀ (by positivity) hTn_le 5).trans hδ5
    · calc Tsum⁻¹ = (δ / C) * K_T⁻¹ := by dsimp [Tsum, δ]; field_simp [hC_pos.ne', hKT_pos.ne']
        _ ≤ (δ / C) * 1 :=
          mul_le_mul_of_nonneg_left ((inv_le_one₀ hKT_pos).mpr hKT_ge1) (by positivity)
        _ = δ / C := mul_one _
  · rw [pow_one, min_eq_left ((one_le_div hTsum_pos).mpr hTsum_le_n), mul_one]
  · refine exists_snakeParamClass_null hd hβ (fun _ ↦ zero_lt_one) (by norm_num) hδ_pos
      (hδ_le1.trans (Real.one_le_sqrt.mpr (by norm_num))) ?_
    have hδ_neg : δ ^ (-((2 - 1 : ℕ) : ℝ)) = C := by
      simp only [Nat.reduceSub, Nat.cast_one, Real.rpow_neg_one, δ, inv_inv]
    rw [hδ_neg]; dsimp [L, Tsum]; simp only [inv_one, mul_one]
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hC_pos.le).trans
      (by nlinarith [show 0 ≤ K_T from hKT_pos.le])

end

end Papers.arxiv_2407_14993

end
