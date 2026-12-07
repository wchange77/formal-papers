module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ling Peng, Xiaohui Liu, Heng Lian,
   "Functional Adaptive Huber Linear Regression", arXiv:2409.11053,
   https://arxiv.org/abs/2409.11053, DOI: https://doi.org/10.1137/24m171125x. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11053.MainTheoremPart1
public import Papers.arxiv_2409_11053.MainTheoremPart2
public import Papers.arxiv_2409_11053.Errata

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Functional Adaptive Huber Linear Regression: Joint Non-Vacuity Witness

Constructs a concrete finite-sample joint non-vacuity witness on the infinite-dimensional
Hilbert space $H = \ell^2(\mathbb{N}, \mathbb{R})$ with product measure
`Measure.pi (fun _ : Fin n ↦ flrWitnessMeasure)`, nonzero eigenfunction target
`f₀ = flrWitnessBasis 0 ≠ 0`, and explicit scalings `lam = n ^ (-1 / 4)`, `γ = n ^ (1 / 4)`
jointly satisfying every hypothesis and conclusion of `thm_mainflr_part1_finite` and
`thm_mainflr_part2_finite`.

## Main declarations

* `Papers.arxiv_2409_11053.flr_witness_mainflr_part1_and_part2_joint_nonvacuous`:
  joint finite-sample non-vacuity theorem for Theorem 1 Part 1 and Part 2 on `flrWitnessMeasure`.

## Source correspondence

From `manuscript.tex` (`arXiv:2409.11053`, ):
* Joint finite-sample non-vacuity check:
  `flr_witness_mainflr_part1_and_part2_joint_nonvacuous`.
-/

public section

namespace Papers.arxiv_2409_11053

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace lp NNReal Topology ProbabilityTheory

/-! ### Joint finite-sample non-vacuity witness on `flrWitnessMeasure` -/

section JointNonVacuity

/-- Local Borel measurable space on $\ell^2(\mathbb{N}, \mathbb{R})$ for the joint witness. -/
noncomputable local instance instMeasurableSpaceL2NatRC : MeasurableSpace ℓ^2(ℕ, ℝ) :=
  borel ℓ^2(ℕ, ℝ)

/-- Local `BorelSpace` instance matching `instMeasurableSpaceL2NatRC`. -/
local instance instBorelSpaceL2NatRC : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩

/-- Local separability instance on $\ell^2(\mathbb{N}, \mathbb{R})$. -/
noncomputable local instance instSeparableSpaceL2NatRC :
    TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) :=
  lp.separableSpace (by norm_num)

private lemma tendsto_natCast_rpow_neg_mul_log_div_pow_zero {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-a) * Real.log ((n : ℝ) / δ) ^ k) atTop (𝓝 0) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simpa only [pow_zero, mul_one, Function.comp_def] using
      (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    let q : ℝ := a / (2 * k)
    have hq : 0 < q := by positivity
    have h_ev : ∀ᶠ x : ℝ in atTop, ‖x ^ (-a) * Real.log (x / δ) ^ k‖ ≤ 2 ^ k * x ^ (-a / 2) := by
      filter_upwards [(isLittleO_log_rpow_atTop hq).bound zero_lt_one,
        (tendsto_rpow_atTop hq).eventually_ge_atTop |Real.log δ|,
        eventually_ge_atTop (1 : ℝ)] with x hlog hcon hx1
      have hx0 : 0 < x := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _), abs_pow]
      have hlog_le : |Real.log (x / δ)| ≤ 2 * x ^ q := by
        rw [Real.log_div hx0.ne' hδ.ne']
        have h1 : |Real.log x| ≤ x ^ q := by
          simpa only [one_mul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 q)] using hlog
        linarith [abs_sub (Real.log x) (Real.log δ)]
      have hpow_le : |Real.log (x / δ)| ^ k ≤ 2 ^ k * x ^ (a / 2) := by
        refine (pow_le_pow_left₀ (abs_nonneg _) hlog_le k).trans_eq ?_
        rw [mul_pow, ← Real.rpow_natCast (x ^ q) k, ← Real.rpow_mul hx0.le]
        congr 2; dsimp only [q]; field_simp [hk_pos.ne']
      refine (mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hx0.le _)).trans_eq ?_
      rw [show x ^ (-a) * (2 ^ k * x ^ (a / 2)) = 2 ^ k * (x ^ (-a) * x ^ (a / 2)) by ring,
        ← Real.rpow_add hx0, show -a + a / 2 = -a / 2 by ring]
    have hzero := (tendsto_rpow_neg_atTop (by positivity : 0 < a / 2)).const_mul ((2 : ℝ) ^ k)
    rw [mul_zero, show -(a / 2) = -a / 2 by ring] at hzero
    exact (squeeze_zero_norm' h_ev hzero).comp tendsto_natCast_atTop_atTop

private lemma witness_rate_eventually {C₁ C₂ eps₁ eps₂ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (heps₁ : 0 < eps₁) (heps₂ : 0 < eps₂) :
    let Γ := flrWitnessCov
    ∃ n : ℕ, 2 ≤ n ∧
      2 * (4 * flrMomentBound 2 1) ^ ((1 + flrCheckKappa 2)⁻¹) ≤ (n : ℝ) ^ (1 / 4 : ℝ) ∧
      C₁ * flrRate Γ n ((n : ℝ) ^ (-1 / 4 : ℝ)) ((n : ℝ) ^ (1 / 4 : ℝ)) 2 1 (1 / 2) ≤
        (n : ℝ) ^ (1 / 4 : ℝ) ∧
      Γ.effectiveDimension ((n : ℝ) ^ (-1 / 4 : ℝ)) /
        ((n : ℝ) * (n : ℝ) ^ (-1 / 4 : ℝ)) ≤ eps₁ ∧
      C₂ * flrRate Γ n ((n : ℝ) ^ (-1 / 4 : ℝ)) ((n : ℝ) ^ (1 / 4 : ℝ)) 2 1 (1 / 2) *
        Real.log ((n : ℝ) / (1 / 2)) ≤ (n : ℝ) ^ (1 / 4 : ℝ) ∧
      (n : ℝ) ^ (1 / 4 : ℝ) ≤ 1 * (n : ℝ) ^ ((1 + (2 : ℝ))⁻¹) ∧
      Γ.effectiveDimension ((n : ℝ) ^ (-1 / 4 : ℝ)) /
        ((n : ℝ) * (n : ℝ) ^ (-1 / 4 : ℝ)) * Real.log ((n : ℝ) / (1 / 2)) ^ 2 ≤ eps₂ := by
  intro Γ
  have hC_Γ := flrWitness_standing_assumptions.2.2.2.2.2.2.2.2.1
  have htr_nn : 0 ≤ Γ.operatorTrace :=
    ((isFLRAssumpC_def Γ 1 Γ.operatorTrace).mp hC_Γ).2.2.1.le
  let C_w : ℝ := Real.sqrt Γ.operatorTrace + 2
  have h_mom : ∀ᶠ n : ℕ in atTop,
      2 * (4 * flrMomentBound 2 1) ^ ((1 + flrCheckKappa 2)⁻¹) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have h_tz (k : ℕ) := tendsto_natCast_rpow_neg_mul_log_div_pow_zero (a := 1 / 2) (δ := 1 / 2)
    (by norm_num) (by norm_num) k
  have ht1' := (h_tz 0).const_mul (C₁ * C_w); rw [mul_zero] at ht1'
  have he1' := (h_tz 0).const_mul Γ.operatorTrace; rw [mul_zero] at he1'
  have ht2' := (h_tz 1).const_mul (C₂ * C_w); rw [mul_zero] at ht2'
  have he2' := (h_tz 2).const_mul Γ.operatorTrace; rw [mul_zero] at he2'
  obtain ⟨n, h_all⟩ := eventually_atTop.mp <| (eventually_ge_atTop 2).and <| h_mom.and <|
    (ht1'.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).and <|
    (he1'.eventually (gt_mem_nhds heps₁)).and <|
    (ht2'.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).and
    (he2'.eventually (gt_mem_nhds heps₂))
  obtain ⟨hn2, hmom, ht1, he1, ht2, he2⟩ := h_all n le_rfl
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < n := by positivity
  let lam : ℝ := (n : ℝ) ^ (-1 / 4 : ℝ); let γ : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos hn_pos _
  have hN_le : Γ.effectiveDimension lam ≤ Γ.operatorTrace * lam ^ (-(1 : ℝ)) :=
    ((isFLRAssumpC_def Γ 1 Γ.operatorTrace).mp hC_Γ).2.2.2 lam (Real.rpow_pos_of_pos hn_pos _)
  have h_eff_bd : Γ.effectiveDimension lam / ((n : ℝ) * lam) ≤
      Γ.operatorTrace * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hlam_sq : lam ^ (-(1 : ℝ)) / ((n : ℝ) * lam) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      dsimp only [lam]
      rw [Real.rpow_neg_one, div_eq_mul_inv, mul_inv, mul_comm (n : ℝ)⁻¹ _, ← mul_assoc,
        ← Real.rpow_neg hn_pos.le, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos,
        ← Real.rpow_add hn_pos]; congr 1; norm_num
    exact (div_le_div_of_nonneg_right hN_le (by positivity)).trans_eq (by rw [← hlam_sq]; ring)
  have h_ω_bd : flrRate Γ n lam γ 2 1 (1 / 2) ≤ C_w * (n : ℝ) ^ (-1 / 4 : ℝ) := by
    rw [flrRate_def, flrCheckKappa_of_one_le (by norm_num), flrCheckR_of_le (by norm_num),
      flrMomentBound_def, Real.one_rpow, sub_self, Real.rpow_zero,
      show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
    simp only [one_mul, mul_one]
    have hs1 : Real.sqrt (Γ.effectiveDimension lam / (n : ℝ)) ≤
        Real.sqrt Γ.operatorTrace * (n : ℝ) ^ (-1 / 4 : ℝ) := by
      have heff1 : Γ.effectiveDimension lam ≤ Γ.operatorTrace * (n : ℝ) ^ (1 / 4 : ℝ) :=
        hN_le.trans_eq (by dsimp only [lam]; rw [Real.rpow_neg_one,
          ← Real.rpow_neg hn_pos.le]; congr 2; norm_num)
      have h2 : (n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ) ≤ ((n : ℝ) ^ (-1 / 4 : ℝ)) ^ 2 := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos,
          ← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      have h_in : Γ.effectiveDimension lam / (n : ℝ) ≤
          Γ.operatorTrace * ((n : ℝ) ^ (-1 / 4 : ℝ)) ^ 2 :=
        (div_le_div_of_nonneg_right heff1 hn_pos.le).trans
          ((by ring : Γ.operatorTrace * (n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ) =
            Γ.operatorTrace * ((n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ))).le.trans
            (mul_le_mul_of_nonneg_left h2 htr_nn))
      exact (Real.sqrt_le_sqrt h_in).trans_eq <| by
        rw [Real.sqrt_mul htr_nn, Real.sqrt_sq (Real.rpow_nonneg hn_pos.le _)]
    have hs3 : γ ^ (-(1 : ℝ)) = (n : ℝ) ^ (-1 / 4 : ℝ) := by
      dsimp only [γ]; rw [Real.rpow_neg_one, ← Real.rpow_neg hn_pos.le]; congr 1; norm_num
    rw [hs3]; dsimp only [lam] at hs1 ⊢; dsimp only [C_w]; linarith
  have hrp_sum : (n : ℝ) ^ (-(1 / 2 : ℝ)) * γ = (n : ℝ) ^ (-1 / 4 : ℝ) := by
    dsimp only [γ]; rw [← Real.rpow_add hn_pos]; congr 1; norm_num
  have h_p1_rate : C₁ * flrRate Γ n lam γ 2 1 (1 / 2) ≤ γ := by
    have hlt1 : C₁ * C_w * (n : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
      simpa only [pow_zero, mul_one, mul_assoc] using ht1
    exact ((mul_le_mul_of_nonneg_left h_ω_bd hC₁.le).trans_eq (by rw [← hrp_sum]; ring)).trans
      ((mul_le_mul_of_nonneg_right hlt1.le hγ_pos.le).trans_eq (one_mul γ))
  have h_p2_rate : C₂ * flrRate Γ n lam γ 2 1 (1 / 2) * Real.log ((n : ℝ) / (1 / 2)) ≤ γ := by
    have hL_nn : 0 ≤ Real.log ((n : ℝ) / (1 / 2)) :=
      Real.log_nonneg ((one_le_div (by norm_num)).mpr (by linarith))
    have hlt2 : C₂ * C_w * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log ((n : ℝ) / (1 / 2))) < 1 := by
      simpa only [pow_one, mul_assoc] using ht2
    exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_ω_bd hC₂.le) hL_nn).trans_eq
      (by rw [← hrp_sum]; ring)).trans
      ((mul_le_mul_of_nonneg_right hlt2.le hγ_pos.le).trans_eq (one_mul γ))
  refine ⟨n, hn2, hmom, h_p1_rate,
    h_eff_bd.trans (by simpa only [pow_zero, mul_one] using he1.le), h_p2_rate, ?_, ?_⟩
  · rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  · exact (mul_le_mul_of_nonneg_right h_eff_bd (sq_nonneg _)).trans
      ((by ring : Γ.operatorTrace * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log ((n : ℝ) / (1 / 2)) ^ 2 =
        Γ.operatorTrace * ((n : ℝ) ^ (-(1 / 2 : ℝ)) *
          Real.log ((n : ℝ) / (1 / 2)) ^ 2)).le.trans he2.le)

/-- **Joint finite-sample non-vacuity witness for Theorem 1 Part 1 and Part 2**:
on the infinite-dimensional Hilbert space $H = \ell^2(\mathbb{N}, \mathbb{R})$ with product
measure `Measure.pi (fun _ : Fin n ↦ flrWitnessMeasure)`, nonzero eigenfunction target
`f₀ = flrWitnessBasis 0 ≠ 0`, `r = 1 / 2`, `κ = 2`, `v_κ = 1`, `K = 1`, `C_A = 3 ^ (1 / 4)`,
`δ = 1 / 2`, `lam = (n : ℝ) ^ (-1 / 4 : ℝ)`, and `γ = (n : ℝ) ^ (1 / 4 : ℝ)`, there exists a
finite sample size `n ≥ 2` jointly satisfying EVERY hypothesis AND both conclusions of
`thm_mainflr_part1_finite` and `thm_mainflr_part2_finite`. -/
theorem flr_witness_mainflr_part1_and_part2_joint_nonvacuous :
    let H := ℓ^2(ℕ, ℝ)
    let P₀ : Measure (H × ℝ) := flrWitnessMeasure
    let Γ : H →L[ℝ] H := centeredCovarianceOperator (P₀.map Prod.fst)
    let f₀ : H := flrWitnessBasis 0
    let C_A : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 4); let r : ℝ := 1 / 2; let C_B : ℝ := 1
    let κ : ℝ := 2; let v_κ : ℝ := 1; let K : ℝ≥0 := 1; let C_hi : ℝ := 1; let δ : ℝ := 1 / 2
    ¬ FiniteDimensional ℝ H ∧ f₀ ≠ 0 ∧ IsProbabilityMeasure P₀ ∧
      IsFLRAssumpA P₀ Prod.fst C_A ∧ IsFLRAssumpB Γ f₀ r C_B ∧
      IsFLRAssumpD P₀ Prod.fst Prod.snd κ v_κ ∧
      IsFLRAssumpE P₀ Prod.fst flrWitnessBasis flrWitnessEig K ∧ 0 < δ ∧ δ < 1 ∧
      ∃ n : ℕ, 2 ≤ n ∧
        let P_n : Measure (Fin n → H × ℝ) := Measure.pi (fun _ : Fin n ↦ P₀)
        let X_n : Fin n → (Fin n → H × ℝ) → H := fun i ω ↦ (ω i).1
        let ε_n : Fin n → (Fin n → H × ℝ) → ℝ := fun i ω ↦ (ω i).2
        let y_n : Fin n → (Fin n → H × ℝ) → ℝ := fun i ω ↦ ⟪f₀, (ω i).1⟫_ℝ + (ω i).2
        let lam : ℝ := (n : ℝ) ^ (-1 / 4 : ℝ); let γ : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
        let ω_n := flrRate Γ n lam γ κ v_κ r
        let C₁ := flrMainPart1Const C_A C_B r ‖Γ‖ δ
        let R₂ := flrMainPart2Upper C_A C_B K κ v_κ C_hi r ‖Γ‖ Γ.operatorTrace
          (∑' j, flrWitnessEig j ^ 2) * ω_n * Real.log ((n : ℝ) / δ)
        0 < lam ∧ 0 < γ ∧ IsProbabilityMeasure P_n ∧ IsFLRSample P_n X_n ε_n y_n f₀ ∧
          (∀ i : Fin n, P_n.map (fun ω ↦ (X_n i ω, ε_n i ω)) =
            P₀.map (fun ω₀ ↦ (ω₀.1, ω₀.2))) ∧
          2 * (4 * flrMomentBound κ v_κ) ^ ((1 + flrCheckKappa κ)⁻¹) ≤ γ ∧ C₁ * ω_n ≤ γ ∧
          Γ.effectiveDimension lam / ((n : ℝ) * lam) ≤
            flrMainPart1Eps C_A ‖Γ‖ Γ.operatorTrace δ ∧
          flrMainPart2Const C_A C_B K κ v_κ C_hi r ‖Γ‖ Γ.operatorTrace
            (∑' j, flrWitnessEig j ^ 2) * ω_n * Real.log ((n : ℝ) / δ) ≤ γ ∧
          γ ≤ C_hi * (n : ℝ) ^ ((1 + κ)⁻¹) ∧
          Γ.effectiveDimension lam / ((n : ℝ) * lam) * Real.log ((n : ℝ) / δ) ^ 2 ≤
            flrMainPart2Eps C_A K ‖Γ‖ Γ.operatorTrace (∑' j, flrWitnessEig j ^ 2) ∧
          (1 - δ ≤ P_n.real {ω |
              ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H))
                (flrHuberEstimator γ lam X_n y_n ω - f₀)‖ ≤ C₁ * ω_n} ∧
            P_n.real {ω |
              C₁ * ω_n < ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H))
                (flrHuberEstimator γ lam X_n y_n ω - f₀)‖} < δ) ∧
          (1 - δ ≤ P_n.real {ω |
              ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H))
                (flrHuberEstimator γ lam X_n y_n ω - f₀)‖ ≤ R₂} ∧
            P_n.real {ω |
              R₂ < ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H))
                (flrHuberEstimator γ lam X_n y_n ω - f₀)‖} < δ) := by
  intro H P₀ Γ f₀ C_A r C_B κ v_κ K C_hi δ
  obtain ⟨hnot_fd, hP₀, _, _, hcov, hA, _, hB_b0, _, hD, hE⟩ := flrWitness_standing_assumptions
  have : IsProbabilityMeasure P₀ := hP₀
  obtain ⟨hf₀_ne, hB_eig⟩ := hB_b0 r (by norm_num)
  have heig0 : flrWitnessEig 0 ^ (-r) = C_B := by rw [flrWitnessEig_def]; norm_num [C_B]
  have hB : IsFLRAssumpB Γ f₀ r C_B := by
    dsimp only [Γ, P₀, f₀]; rw [hcov]; exact heig0 ▸ hB_eig
  let C₁ : ℝ := flrMainPart1Const C_A C_B r ‖Γ‖ δ
  let C₂ : ℝ := flrMainPart2Const C_A C_B K κ v_κ C_hi r ‖Γ‖ Γ.operatorTrace
    (∑' j, flrWitnessEig j ^ 2)
  let eps₁ : ℝ := flrMainPart1Eps C_A ‖Γ‖ Γ.operatorTrace δ
  let eps₂ : ℝ := flrMainPart2Eps C_A K ‖Γ‖ Γ.operatorTrace (∑' j, flrWitnessEig j ^ 2)
  obtain ⟨n, hn2, hmom, hp1_r, hp1_e, hp2_r, hgam_hi, hp2_e⟩ :=
    witness_rate_eventually (C₁ := C₁) (C₂ := C₂) (eps₁ := eps₁) (eps₂ := eps₂)
      (flrMainPart1Const_pos (by positivity : 0 < C_A) C_B r ‖Γ‖ δ)
      (flrMainPart2Const_pos ..)
      (flrMainPart1Eps_pos (by positivity : 0 < C_A) ‖Γ‖ Γ.operatorTrace (by norm_num : 0 < δ))
      (flrMainPart2Eps_pos ..)
  have hΓ_eq : Γ = flrWitnessCov := hcov
  rw [← hΓ_eq] at hp1_r hp1_e hp2_r hp2_e
  let P_n : Measure (Fin n → H × ℝ) := Measure.pi (fun _ : Fin n ↦ P₀)
  let X_n : Fin n → (Fin n → H × ℝ) → H := fun i ω ↦ (ω i).1
  let ε_n : Fin n → (Fin n → H × ℝ) → ℝ := fun i ω ↦ (ω i).2
  let y_n : Fin n → (Fin n → H × ℝ) → ℝ := fun i ω ↦ ⟪f₀, (ω i).1⟫_ℝ + (ω i).2
  let lam : ℝ := (n : ℝ) ^ (-1 / 4 : ℝ); let γ : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
  have hPn_prob : IsProbabilityMeasure P_n := inferInstance
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hn_pos _
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos hn_pos _
  have hmap : ∀ i : Fin n,
      P_n.map (fun ω ↦ (X_n i ω, ε_n i ω)) = P₀.map (fun ω₀ ↦ (ω₀.1, ω₀.2)) := fun i ↦ by
    have h1 : P_n.map (fun ω ↦ (X_n i ω, ε_n i ω)) = P₀ := by
      simpa only [X_n, ε_n, Prod.eta] using
        (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P₀) i).map_eq
    have h2 : P₀.map (fun ω₀ : H × ℝ ↦ (ω₀.1, ω₀.2)) = P₀ := by
      rw [show (fun ω₀ : H × ℝ ↦ (ω₀.1, ω₀.2)) = id from funext fun _ ↦ rfl, Measure.map_id]
    rw [h1, h2]
  have hS : IsFLRSample P_n X_n ε_n y_n f₀ := by
    refine ⟨fun _ ↦ rfl, ?_, fun i ↦ measurable_fst.comp (measurable_pi_apply i),
      fun i ↦ measurable_snd.comp (measurable_pi_apply i), fun i j ↦ by rw [hmap i, hmap j]⟩
    simpa only [X_n, ε_n, Prod.eta, id_eq] using
      ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n ↦ P₀)
        (fun i ↦ measurable_id.aemeasurable)
  exact ⟨hnot_fd, hf₀_ne, hP₀, hA, hB, hD, hE, by norm_num, by norm_num, n, hn2, hlam_pos,
    hγ_pos, hPn_prob, hS, hmap, hmom, hp1_r, hp1_e, hp2_r, hgam_hi, hp2_e,
    thm_mainflr_part1_finite hA hB hD hS hmap (by omega) hlam_pos (by norm_num) hmom hp1_r hp1_e,
    thm_mainflr_part2_finite hA hB hD hE hS hmap hn2 hlam_pos (by norm_num) (by norm_num) hmom
      hp2_r hgam_hi hp2_e⟩

end JointNonVacuity

end Papers.arxiv_2409_11053
