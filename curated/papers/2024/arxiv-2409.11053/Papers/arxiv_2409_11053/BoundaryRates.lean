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

public import Papers.arxiv_2409_11053.RateChoices

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Functional Adaptive Huber Linear Regression: Boundary `(0, 1)` Rates

Formalizes the boundary `(r, κ) = (0, 1)` regime of  in `arXiv:2409.11053`
(`manuscript.tex`, line 210):

* `flrOpt_boundary_r0_k1_effDim_const`: at `(r, κ) = (0, 1)`, the polynomial effective-dimension
  ratio `C_C * λ_n ^ (-β - 1) / n` equals the strictly positive constant `C_C * c_lam ^ (-β - 1)`
  rather than tending to zero.
* `thm_mainflr_part1_boundary_r0_k1`: when `c_lam` meets the explicit finite-sample coercivity
  threshold, Part 1 holds with convergence-in-probability rate `O_p(n ^ (-(1 / (2 + 2 * β))))` in
  the `(Γ + λ_n I)^{1/2}` and `Γ^{1/2}` norms and `O_p(1)` in `L²`.
* `thm_mainflr_part2_boundary_r0_k1_log`: inflating `λ_n` by
  `Real.log ((n : ℝ) / δ) ^ (2 / (β + 1))` restores all Part 2 finite-sample hypotheses for every
  `δ ∈ (0, 1)` with exponential-tail rate
  `n ^ (-(1 / (2 + 2 * β))) * Real.log (n / δ) ^ (1 + 1 / (β + 1))`.

## Source correspondence & errata

From `manuscript.tex` (`arXiv:2409.11053`):
*  (line 210, `(r, κ) = (0, 1)` boundary):
  `flrOpt_boundary_r0_k1_effDim_const`, `thm_mainflr_part1_boundary_r0_k1`,
  `thm_mainflr_part2_boundary_r0_k1_log`.
See `Papers/arxiv_2409_11053/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2409_11053

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology ProbabilityTheory

/-! ### Boundary `(r, κ) = (0, 1)` plateau and logarithmic-inflation rates -/

section BoundaryRates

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

/-- **Boundary `(r, κ) = (0, 1)` effective-dimension plateau**:
with fixed `c_lam > 0` at `r = 0, κ = 1`, `C_C * (flrOptLam c_lam 0 1 β n) ^ (-β - 1) / n`
equals the positive constant `C_C * c_lam ^ (-β - 1)` for all `1 ≤ n`. -/
theorem flrOpt_boundary_r0_k1_effDim_const {c_lam C_C β : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hclam : 0 < c_lam) (hβ : 0 < β) :
    C_C * (flrOptLam c_lam 0 1 β n) ^ (-β - 1) / (n : ℝ) = C_C * c_lam ^ (-β - 1) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hβ1 : β + 1 ≠ 0 := by linarith
  have hexp : flrOptLamExp 0 1 β = 1 / (β + 1) := by
    rw [flrOptLamExp_of_le (by norm_num) le_rfl β]; field_simp [hβ1]; ring
  rw [flrOptLam_def, hexp, Real.mul_rpow hclam.le (Real.rpow_nonneg hn_pos.le _),
    ← Real.rpow_mul hn_pos.le, show -(1 / (β + 1)) * (-β - 1) = 1 by field_simp [hβ1]; ring,
    Real.rpow_one]
  field_simp [hn_pos.ne']

private lemma rpow_neg_sub_one_le_of_lb {C_C eps β c_lam : ℝ}
    (hCC : 0 < C_C) (heps : 0 < eps) (hβ : 0 < β) (hlb : (C_C / eps) ^ ((β + 1)⁻¹) ≤ c_lam) :
    0 < c_lam ∧ C_C * c_lam ^ (-β - 1) ≤ eps := by
  have hβ1 : 0 < β + 1 := by linarith
  have hclam : 0 < c_lam := lt_of_lt_of_le (Real.rpow_pos_of_pos (div_pos hCC heps) _) hlb
  have hpow : C_C / eps ≤ c_lam ^ (β + 1) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (div_pos hCC heps).le _) hlb hβ1.le
    rwa [← Real.rpow_mul (div_pos hCC heps).le, inv_mul_cancel₀ hβ1.ne', Real.rpow_one] at h1
  refine ⟨hclam, ?_⟩
  rw [show (-β - 1 : ℝ) = -(β + 1) by ring, Real.rpow_neg hclam.le, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hclam _)).mpr
    ((div_le_iff₀ heps).mp hpow |>.trans_eq (mul_comm _ _))

/-- **Boundary `(r, κ) = (0, 1)` theorem for Part 1**:
for any `δ ∈ (0, 1)`, choosing
`c_lam ≥ (C_C / flrMainPart1Eps C_A ‖Γ‖ Γ.operatorTrace δ) ^ ((β + 1)⁻¹)` satisfies all
finite-sample hypotheses of `thm_mainflr_part1_assumpC_finite` eventually in `n`, yielding rate
`O(n ^ (-(1 / (2 + 2 * β))))` in `(Γ + λ_n I)^{1/2}` and `Γ^{1/2}` norms and `O(1)` in `L²`. -/
theorem thm_mainflr_part1_boundary_r0_k1 {Ω₀ H : Type*} [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (P_n : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P_n n)]
    {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ} {C_A C_B β C_C v_κ c_lam c_gam δ : ℝ} {f₀ : H}
    (X_n : ∀ n, Fin n → Ωs n → H) (ε_n y_n : ∀ n, Fin n → Ωs n → ℝ)
    (hA : IsFLRAssumpA P₀ X₀ C_A)
    (hB : IsFLRAssumpB (centeredCovarianceOperator (P₀.map X₀)) f₀ 0 C_B)
    (hC : IsFLRAssumpC (centeredCovarianceOperator (P₀.map X₀)) β C_C)
    (hD : IsFLRAssumpD P₀ X₀ ε₀ 1 v_κ)
    (hS : ∀ᶠ n in atTop, IsFLRSample (P_n n) (X_n n) (ε_n n) (y_n n) f₀)
    (hmap : ∀ᶠ n in atTop, ∀ i : Fin n,
      (P_n n).map (fun ω ↦ (X_n n i ω, ε_n n i ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀)))
    (hδ₀ : 0 < δ) (_hδ₁ : δ < 1) (hcgam : 0 < c_gam)
    (hclam_lb : (C_C / flrMainPart1Eps C_A ‖centeredCovarianceOperator (P₀.map X₀)‖
      (centeredCovarianceOperator (P₀.map X₀)).operatorTrace δ) ^ ((β + 1)⁻¹) ≤ c_lam) :
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    let lam := flrOptLam c_lam 0 1 β; let γ := flrOptGamma c_gam 0 1 β
    (∀ᶠ n in atTop,
      0 < n ∧ 0 < lam n ∧
      2 * (4 * flrMomentBound 1 v_κ) ^ ((1 + flrCheckKappa 1)⁻¹) ≤ γ n ∧
      flrMainPart1Const C_A C_B 0 ‖Γ‖ δ *
        (Real.sqrt (flrMomentBound 1 v_κ * γ n ^ (1 - flrCheckKappa 1) *
            (C_C * lam n ^ (-β)) / n) +
          lam n ^ (flrCheckR 0 + 1 / 2) +
          flrMomentBound 1 v_κ * γ n ^ (-flrCheckKappa 1)) ≤ γ n ∧
      C_C * lam n ^ (-β - 1) / n ≤ flrMainPart1Eps C_A ‖Γ‖ Γ.operatorTrace δ) ∧
    ∃ C > 0, ∀ᶠ n in atTop,
      let fhat := flrHuberEstimator (γ n) (lam n) (X_n n) (y_n n)
      1 - δ ≤ (P_n n).real {ω |
          ‖CFC.sqrt (Γ + lam n • (1 : H →L[ℝ] H)) (fhat ω - f₀)‖ ≤
            C * (n : ℝ) ^ (-(1 / (2 + 2 * β))) ∧
          ‖CFC.sqrt Γ (fhat ω - f₀)‖ ≤ C * (n : ℝ) ^ (-(1 / (2 + 2 * β))) ∧
          ‖fhat ω - f₀‖ ≤ C} ∧
        (P_n n).real {ω |
          C * (n : ℝ) ^ (-(1 / (2 + 2 * β))) <
            ‖CFC.sqrt (Γ + lam n • (1 : H →L[ℝ] H)) (fhat ω - f₀)‖ ∨
          C * (n : ℝ) ^ (-(1 / (2 + 2 * β))) < ‖CFC.sqrt Γ (fhat ω - f₀)‖ ∨
          C < ‖fhat ω - f₀‖} < δ := by
  intro Γ lam γ
  obtain ⟨hβ, _, hCC, _⟩ := (isFLRAssumpC_def Γ β C_C).mp hC
  obtain ⟨_, hv, _⟩ := (isFLRAssumpD_def P₀ X₀ ε₀ 1 v_κ).mp hD
  obtain ⟨hclam, heff_c⟩ := rpow_neg_sub_one_le_of_lb hCC
    (flrMainPart1Eps_pos hA.1 ‖Γ‖ Γ.operatorTrace hδ₀) hβ hclam_lb
  have h_mom : ∀ᶠ n in atTop,
      2 * (4 * flrMomentBound 1 v_κ) ^ ((1 + flrCheckKappa 1)⁻¹) ≤ γ n :=
    (Tendsto.const_mul_atTop hcgam ((tendsto_rpow_atTop
      (flrOptGammaExp_pos le_rfl zero_le_one hβ.le)).comp
        tendsto_natCast_atTop_atTop)).eventually_ge_atTop _
  let C_rate : ℝ := Real.sqrt (flrMomentBound 1 v_κ * c_gam ^ (1 - flrCheckKappa 1) *
    C_C * c_lam ^ (-β)) + c_lam ^ (flrCheckR 0 + 1 / 2) +
    flrMomentBound 1 v_κ * c_gam ^ (-flrCheckKappa 1)
  let C₁ : ℝ := flrMainPart1Const C_A C_B 0 ‖Γ‖ δ
  have hC₁_pos : 0 < C₁ := flrMainPart1Const_pos hA.1 C_B 0 ‖Γ‖ δ
  have h_rate_div := tendsto_opt_rate_div_gamma_log (c_lam := c_lam) (c_gam := c_gam) (C_C := C_C)
    (v_κ := v_κ) (r := 0) (κ := 1) (β := β) le_rfl zero_lt_one hβ hclam hcgam hCC hv one_pos 0
  simp only [pow_zero, mul_one] at h_rate_div
  have h_div_ev := h_rate_div.eventually (gt_mem_nhds (inv_pos.mpr hC₁_pos))
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1, h_mom, h_div_ev] with n hn1 hmomn hdivn
    have hγ_pos : 0 < γ n := flrOptGamma_pos hcgam 0 1 β hn1
    have hlt := mul_lt_mul_of_pos_left ((div_lt_iff₀ hγ_pos).mp hdivn) hC₁_pos
    rw [← mul_assoc C₁ C₁⁻¹ (γ n), mul_inv_cancel₀ hC₁_pos.ne', one_mul] at hlt
    exact ⟨hn1, flrOptLam_pos hclam 0 1 β hn1, hmomn, hlt.le,
      (flrOpt_boundary_r0_k1_effDim_const hn1 hclam hβ).le.trans heff_c⟩
  let C_fin : ℝ := max (Real.sqrt 2 * C₁ * C_rate) (Real.sqrt 2 * C₁ * (C_rate / Real.sqrt c_lam))
  have h_rate_exp : flrOptRateExp 0 1 β = 1 / (2 + 2 * β) := by
    rw [flrOptRateExp_of_le (by norm_num) le_rfl β]; ring
  have h_l2_exp : flrOptL2Exp 0 1 β = 0 := by
    rw [flrOptL2Exp_of_le (by norm_num) le_rfl β]; ring
  refine ⟨C_fin, lt_of_lt_of_le (mul_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hC₁_pos)
    (opt_c_rate_pos hclam hcgam hv)) (le_max_left _ _), ?_⟩
  filter_upwards [eventually_ge_atTop 1, h_mom, h_div_ev, hS, hmap]
    with n hn1 hmomn hdivn hSn hmapn
  have hstep := part1_assumpC_unified_step hA hB hC hD hSn hmapn hn1 hclam hcgam hδ₀ hmomn hdivn
    ((flrOpt_boundary_r0_k1_effDim_const hn1 hclam hβ).le.trans heff_c)
  rw [h_rate_exp, h_l2_exp, neg_zero, Real.rpow_zero] at hstep
  simpa only [mul_one] using hstep

private lemma boundary_r0_k1_log_gt {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    1 / 2 < Real.log ((n : ℝ) / δ) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hexp4 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    rw [← inv_le_inv₀ (by norm_num) (Real.exp_pos _), ← Real.exp_neg]
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  have hhalf : (1 : ℝ) / 2 < Real.log 2 := (Real.lt_log_iff_exp_lt two_pos).mpr <| by
    rw [show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 4 : ℝ)]
  exact hhalf.trans (Real.log_lt_log two_pos ((lt_div_iff₀ hδ₀).mpr (by nlinarith)))

private lemma boundary_r0_k1_log_algebra {c_lam c_gam C_C β v_κ δ : ℝ}
    (hβ : 0 < β) (hclam : 0 < c_lam) (hcgam : 0 < c_gam) (hCC : 0 < C_C) (hv' : 0 ≤ v_κ)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {n : ℕ} (hn2 : 2 ≤ n) :
    let v' := flrMomentBound 1 v_κ
    let lam := flrOptLam c_lam 0 1 β n * Real.log ((n : ℝ) / δ) ^ (2 / (β + 1))
    let γ := flrOptGamma c_gam 0 1 β n
    let C_inf := 2 * Real.sqrt (v' * C_C * c_lam ^ (-β)) + Real.sqrt c_lam +
      2 ^ (1 / (β + 1)) * (v' / c_gam)
    C_C * lam ^ (-β - 1) / (n : ℝ) * Real.log ((n : ℝ) / δ) ^ 2 = C_C * c_lam ^ (-β - 1) ∧
      (Real.sqrt (v' * γ ^ (1 - flrCheckKappa 1) * (C_C * lam ^ (-β)) / n) +
        lam ^ (flrCheckR 0 + 1 / 2) + v' * γ ^ (-flrCheckKappa 1)) * Real.log ((n : ℝ) / δ) ≤
        C_inf * (n : ℝ) ^ (-(1 / (2 + 2 * β))) * Real.log ((n : ℝ) / δ) ^ (1 + 1 / (β + 1)) ∧
      Real.sqrt lam = Real.sqrt c_lam * (n : ℝ) ^ (-(1 / (2 + 2 * β))) *
        Real.log ((n : ℝ) / δ) ^ (1 / (β + 1)) := by
  intro v' lam γ C_inf
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hβ1_pos : 0 < β + 1 := by linarith
  have hL_gt : 1 / 2 < Real.log ((n : ℝ) / δ) := boundary_r0_k1_log_gt hn2 hδ₀ hδ₁
  have hL_pos : 0 < Real.log ((n : ℝ) / δ) := by linarith
  have h2L : (1 : ℝ) ≤ 2 * Real.log ((n : ℝ) / δ) := by linarith
  have hlamExp : flrOptLamExp 0 1 β = 1 / (β + 1) := by
    rw [flrOptLamExp_of_le (by norm_num) le_rfl β]; field_simp [hβ1_pos.ne']; ring
  have hgamExp : flrOptGammaExp 0 1 β = 1 / (2 + 2 * β) := by
    rw [flrOptGammaExp_of_le (by norm_num) le_rfl β]; ring
  have h_eff : C_C * lam ^ (-β - 1) / (n : ℝ) * Real.log ((n : ℝ) / δ) ^ 2 =
      C_C * c_lam ^ (-β - 1) := by
    have hL2 : (Real.log ((n : ℝ) / δ) ^ (2 / (β + 1))) ^ (-β - 1) *
        Real.log ((n : ℝ) / δ) ^ 2 = 1 := by
      rw [← Real.rpow_mul hL_pos.le,
        show (2 / (β + 1)) * (-β - 1) = -2 by field_simp [hβ1_pos.ne']; ring,
        Real.rpow_neg hL_pos.le, ← Real.rpow_natCast (Real.log ((n : ℝ) / δ)) 2, Nat.cast_ofNat]
      exact inv_mul_cancel₀ (Real.rpow_pos_of_pos hL_pos 2).ne'
    dsimp only [lam]
    rw [Real.mul_rpow (flrOptLam_pos hclam 0 1 β hn1).le (Real.rpow_nonneg hL_pos.le _),
      show C_C * (flrOptLam c_lam 0 1 β n ^ (-β - 1) *
          (Real.log ((n : ℝ) / δ) ^ (2 / (β + 1))) ^ (-β - 1)) / (n : ℝ) *
        Real.log ((n : ℝ) / δ) ^ 2 = (C_C * flrOptLam c_lam 0 1 β n ^ (-β - 1) / (n : ℝ)) *
        ((Real.log ((n : ℝ) / δ) ^ (2 / (β + 1))) ^ (-β - 1) *
          Real.log ((n : ℝ) / δ) ^ 2) by ring, hL2, mul_one]
    exact flrOpt_boundary_r0_k1_effDim_const hn1 hclam hβ
  have ht1 : Real.sqrt (v' * γ ^ (1 - flrCheckKappa 1) * (C_C * lam ^ (-β)) / n) *
      Real.log ((n : ℝ) / δ) ≤
      2 * Real.sqrt (v' * C_C * c_lam ^ (-β)) * (n : ℝ) ^ (-(1 / (2 + 2 * β))) *
        Real.log ((n : ℝ) / δ) ^ (1 + 1 / (β + 1)) := by
    have hn_div : (n : ℝ) ^ (-(1 / (β + 1)) * (-β)) / (n : ℝ) =
        (n : ℝ) ^ (-(1 / (2 + 2 * β)) * 2) := by
      rw [div_eq_mul_inv ((n : ℝ) ^ _), ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
      congr 1; field_simp [hβ1_pos.ne']; ring
    have hlam_pow : lam ^ (-β) / (n : ℝ) = c_lam ^ (-β) *
        ((n : ℝ) ^ (-(1 / (2 + 2 * β))) * Real.log ((n : ℝ) / δ) ^ (-(β / (β + 1)))) ^ 2 := by
      dsimp only [lam]
      rw [Real.mul_rpow (flrOptLam_pos hclam 0 1 β hn1).le (Real.rpow_nonneg hL_pos.le _),
        flrOptLam_def, hlamExp, Real.mul_rpow hclam.le (Real.rpow_nonneg hn_pos.le _),
        ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hL_pos.le, mul_pow,
        ← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_natCast (Real.log ((n : ℝ) / δ) ^ _) 2, ← Real.rpow_mul hL_pos.le,
        Nat.cast_ofNat, show c_lam ^ (-β) * (n : ℝ) ^ (-(1 / (β + 1)) * -β) *
            Real.log ((n : ℝ) / δ) ^ (2 / (β + 1) * -β) / (n : ℝ) =
          c_lam ^ (-β) * ((n : ℝ) ^ (-(1 / (β + 1)) * -β) / (n : ℝ)) *
            Real.log ((n : ℝ) / δ) ^ (2 / (β + 1) * -β) by ring,
        hn_div, show (2 / (β + 1)) * (-β) = -(β / (β + 1)) * 2 by ring]
      ring
    have h_eq : Real.sqrt (v' * γ ^ (1 - flrCheckKappa 1) * (C_C * lam ^ (-β)) / n) *
        Real.log ((n : ℝ) / δ) =
        Real.sqrt (v' * C_C * c_lam ^ (-β)) * (n : ℝ) ^ (-(1 / (2 + 2 * β))) *
          Real.log ((n : ℝ) / δ) ^ (1 / (β + 1)) := by
      rw [flrCheckKappa_of_le_one le_rfl, sub_self, Real.rpow_zero, mul_one, mul_div_assoc,
        mul_div_assoc C_C, hlam_pow,
        show v' * (C_C * (c_lam ^ (-β) * ((n : ℝ) ^ (-(1 / (2 + 2 * β))) *
          Real.log ((n : ℝ) / δ) ^ (-(β / (β + 1)))) ^ 2)) =
          (v' * C_C * c_lam ^ (-β)) * ((n : ℝ) ^ (-(1 / (2 + 2 * β))) *
          Real.log ((n : ℝ) / δ) ^ (-(β / (β + 1)))) ^ 2 by ring,
        Real.sqrt_mul (mul_nonneg (mul_nonneg (flrMomentBound_nonneg hv') hCC.le)
          (Real.rpow_nonneg hclam.le _)),
        Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hL_pos.le _)),
        mul_assoc (Real.sqrt _), mul_assoc ((n : ℝ) ^ _), ← Real.rpow_add_one hL_pos.ne',
        show -(β / (β + 1)) + 1 = 1 / (β + 1) by field_simp [hβ1_pos.ne']; ring]
      ring
    rw [h_eq, show (1 + 1 / (β + 1) : ℝ) = 1 / (β + 1) + 1 by ring, Real.rpow_add_one hL_pos.ne']
    exact (le_mul_of_one_le_right (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (Real.rpow_nonneg hn_pos.le _)) (Real.rpow_nonneg hL_pos.le _)) h2L).trans_eq (by ring)
  have ht2 : lam ^ (flrCheckR 0 + 1 / 2) * Real.log ((n : ℝ) / δ) =
      Real.sqrt c_lam * (n : ℝ) ^ (-(1 / (2 + 2 * β))) *
        Real.log ((n : ℝ) / δ) ^ (1 + 1 / (β + 1)) := by
    rw [flrCheckR_of_le (by norm_num), zero_add]; dsimp only [lam]
    rw [flrOptLam_def, hlamExp, Real.mul_rpow (mul_nonneg hclam.le
      (Real.rpow_nonneg hn_pos.le _)) (Real.rpow_nonneg hL_pos.le _),
      Real.mul_rpow hclam.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_mul hL_pos.le, Real.sqrt_eq_rpow,
      show -(1 / (β + 1)) * (1 / 2 : ℝ) = -(1 / (2 + 2 * β)) by field_simp [hβ1_pos.ne']; ring,
      show (2 / (β + 1)) * (1 / 2 : ℝ) = 1 / (β + 1) by ring,
      show (1 + 1 / (β + 1) : ℝ) = 1 / (β + 1) + 1 by ring, Real.rpow_add_one hL_pos.ne']
    ring
  have ht3 : v' * γ ^ (-flrCheckKappa 1) * Real.log ((n : ℝ) / δ) ≤
      2 ^ (1 / (β + 1)) * (v' / c_gam) * (n : ℝ) ^ (-(1 / (2 + 2 * β))) *
        Real.log ((n : ℝ) / δ) ^ (1 + 1 / (β + 1)) := by
    rw [flrCheckKappa_of_le_one le_rfl]
    have h1_rp : (1 : ℝ) ≤ 2 ^ (1 / (β + 1)) * Real.log ((n : ℝ) / δ) ^ (1 / (β + 1)) := by
      rw [← Real.mul_rpow zero_le_two hL_pos.le]; exact Real.one_le_rpow h2L (by positivity)
    have hnn : 0 ≤ v' * γ ^ (-1 : ℝ) * Real.log ((n : ℝ) / δ) := mul_nonneg (mul_nonneg
      (flrMomentBound_nonneg hv') (Real.rpow_nonneg (flrOptGamma_pos hcgam 0 1 β hn1).le _))
      hL_pos.le
    refine (le_mul_of_one_le_right hnn h1_rp).trans_eq ?_
    dsimp only [γ]
    rw [flrOptGamma_def, hgamExp, Real.rpow_neg_one, mul_inv, ← Real.rpow_neg hn_pos.le,
      show (1 + 1 / (β + 1) : ℝ) = 1 / (β + 1) + 1 by ring, Real.rpow_add_one hL_pos.ne',
      div_eq_mul_inv v' c_gam]
    ring
  have hsqrt_lam : Real.sqrt lam = Real.sqrt c_lam * (n : ℝ) ^ (-(1 / (2 + 2 * β))) *
      Real.log ((n : ℝ) / δ) ^ (1 / (β + 1)) := by
    dsimp only [lam]
    rw [Real.sqrt_mul (flrOptLam_pos hclam 0 1 β hn1).le, flrOptLam_def, hlamExp,
      Real.sqrt_mul hclam.le, Real.sqrt_eq_rpow ((n : ℝ) ^ _),
      Real.sqrt_eq_rpow (Real.log ((n : ℝ) / δ) ^ _), ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_mul hL_pos.le,
      show -(1 / (β + 1)) * (1 / 2 : ℝ) = -(1 / (2 + 2 * β)) by field_simp [hβ1_pos.ne']; ring,
      show (2 / (β + 1)) * (1 / 2 : ℝ) = 1 / (β + 1) by ring]
  exact ⟨h_eff, by dsimp only [C_inf]; linarith, hsqrt_lam⟩

private lemma boundary_r0_k1_log_tendsto {c_lam c_gam C_C β v_κ δ : ℝ}
    (hβ : 0 < β) (hclam : 0 < c_lam) (hcgam : 0 < c_gam) (hCC : 0 < C_C) (hv' : 0 ≤ v_κ)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    let v' := flrMomentBound 1 v_κ
    let lam : ℕ → ℝ := fun n ↦ flrOptLam c_lam 0 1 β n * Real.log ((n : ℝ) / δ) ^ (2 / (β + 1))
    let γ : ℕ → ℝ := flrOptGamma c_gam 0 1 β
    Tendsto (fun n : ℕ ↦
      (Real.sqrt (v' * γ n ^ (1 - flrCheckKappa 1) * (C_C * lam n ^ (-β)) / n) +
        lam n ^ (flrCheckR 0 + 1 / 2) + v' * γ n ^ (-flrCheckKappa 1)) *
        Real.log ((n : ℝ) / δ) / γ n) atTop (𝓝 0) := by
  intro v' lam γ
  let C_inf := 2 * Real.sqrt (v' * C_C * c_lam ^ (-β)) + Real.sqrt c_lam +
    2 ^ (1 / (β + 1)) * (v' / c_gam)
  have hβ1_pos : 0 < β + 1 := by linarith
  have hgamExp : flrOptGammaExp 0 1 β = 1 / (2 + 2 * β) := by
    rw [flrOptGammaExp_of_le (by norm_num) le_rfl β]; ring
  have hC_inf_nn : 0 ≤ C_inf := add_nonneg (add_nonneg (by positivity) (Real.sqrt_nonneg _))
    (mul_nonneg (Real.rpow_nonneg zero_le_two _) (div_nonneg (flrMomentBound_nonneg hv') hcgam.le))
  have h_dom : ∀ᶠ n : ℕ in atTop,
      ‖(Real.sqrt (v' * γ n ^ (1 - flrCheckKappa 1) * (C_C * lam n ^ (-β)) / n) +
        lam n ^ (flrCheckR 0 + 1 / 2) + v' * γ n ^ (-flrCheckKappa 1)) *
        Real.log ((n : ℝ) / δ) / γ n‖ ≤
        (4 * (C_inf / c_gam)) * ((n : ℝ) ^ (-(1 / (1 + β))) * Real.log ((n : ℝ) / δ) ^ 2) := by
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hn_pos : (0 : ℝ) < n := by positivity
    have hγ_pos : 0 < γ n := flrOptGamma_pos hcgam 0 1 β (by omega)
    have hL_gt : 1 / 2 < Real.log ((n : ℝ) / δ) := boundary_r0_k1_log_gt hn2 hδ₀ hδ₁
    have hL_pos : 0 < Real.log ((n : ℝ) / δ) := by linarith
    have hω_bd := (boundary_r0_k1_log_algebra hβ hclam hcgam hCC hv' hδ₀ hδ₁ hn2).2.1
    have hL_bound :
        Real.log ((n : ℝ) / δ) ^ (1 + 1 / (β + 1)) ≤ 4 * Real.log ((n : ℝ) / δ) ^ 2 := by
      rcases le_or_gt 1 (Real.log ((n : ℝ) / δ)) with h1 | hlt1
      · have hle : Real.log ((n : ℝ) / δ) ^ (1 + 1 / (β + 1)) ≤ Real.log ((n : ℝ) / δ) ^ 2 := by
          rw [← Real.rpow_natCast (Real.log ((n : ℝ) / δ)) 2, Nat.cast_ofNat]
          exact Real.rpow_le_rpow_of_exponent_le h1
            (by linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ β + 1) hβ1_pos.le])
        linarith [sq_nonneg (Real.log ((n : ℝ) / δ))]
      · have h1 : Real.log ((n : ℝ) / δ) ^ (1 + 1 / (β + 1)) ≤ 1 :=
          Real.rpow_le_one hL_pos.le hlt1.le (by positivity)
        nlinarith [hL_gt]
    have h1 : 0 ≤ v' * γ n ^ (-flrCheckKappa 1) :=
      mul_nonneg (flrMomentBound_nonneg hv') (Real.rpow_nonneg hγ_pos.le _)
    have h2 : 0 ≤ lam n ^ (flrCheckR 0 + 1 / 2) := Real.rpow_nonneg
      (mul_nonneg (flrOptLam_pos hclam 0 1 β (by omega)).le (Real.rpow_nonneg hL_pos.le _)) _
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg
      (add_nonneg (add_nonneg (Real.sqrt_nonneg _) h2) h1) hL_pos.le) hγ_pos.le)]
    have hγ_eq : γ n = c_gam * (n : ℝ) ^ (1 / (2 + 2 * β)) := by
      dsimp only [γ]; rw [flrOptGamma_def, hgamExp]
    have hnp : (n : ℝ) ^ (-(1 / (2 + 2 * β))) / (n : ℝ) ^ (1 / (2 + 2 * β)) =
        (n : ℝ) ^ (-(1 / (1 + β))) := by
      rw [← Real.rpow_sub hn_pos]; congr 1; field_simp [hβ1_pos.ne']; ring
    refine ((div_le_div_of_nonneg_right hω_bd hγ_pos.le).trans_eq ?_).trans
      ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hL_bound (Real.rpow_nonneg hn_pos.le _))
        (div_nonneg hC_inf_nn hcgam.le)).trans_eq (by ring))
    rw [hγ_eq, mul_div_mul_comm, ← hnp]; ring
  have h0 := (tendsto_natCast_rpow_neg_mul_log_div_pow_zero
    (by positivity : 0 < 1 / (1 + β)) hδ₀ 2).const_mul (4 * (C_inf / c_gam))
  rw [mul_zero] at h0
  exact squeeze_zero_norm' h_dom h0

/-- **Boundary `(r, κ) = (0, 1)` logarithmic-inflation theorem for Part 2**:
at `(r, κ) = (0, 1)`, inflating `flrOptLam c_lam 0 1 β n` by
`(Real.log (n / δ)) ^ (2 / (β + 1))` (with `c_lam ≥ (C_C / flrMainPart2Eps ...) ^ ((β + 1)⁻¹)`)
makes all finite-sample hypotheses of `thm_mainflr_part2_assumpC_finite` hold eventually for any
`δ ∈ (0, 1)`, yielding exponential-tail convergence rate
`n ^ (-1 / (2 + 2 * β)) * (Real.log (n / δ)) ^ (1 + 1 / (β + 1))` (and `O(log (n / δ))` in `L²`).
-/
theorem thm_mainflr_part2_boundary_r0_k1_log {Ω₀ H : Type*} [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (P_n : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P_n n)]
    {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ} {C_A C_B β C_C v_κ c_lam c_gam : ℝ} {f₀ : H}
    {e : HilbertBasis ℕ ℝ H} {s : ℕ → ℝ} {K : ℝ≥0}
    (X_n : ∀ n, Fin n → Ωs n → H) (ε_n y_n : ∀ n, Fin n → Ωs n → ℝ)
    (hA : IsFLRAssumpA P₀ X₀ C_A)
    (hB : IsFLRAssumpB (centeredCovarianceOperator (P₀.map X₀)) f₀ 0 C_B)
    (hC : IsFLRAssumpC (centeredCovarianceOperator (P₀.map X₀)) β C_C)
    (hD : IsFLRAssumpD P₀ X₀ ε₀ 1 v_κ) (hE : IsFLRAssumpE P₀ X₀ e s K)
    (hS : ∀ᶠ n in atTop, IsFLRSample (P_n n) (X_n n) (ε_n n) (y_n n) f₀)
    (hmap : ∀ᶠ n in atTop, ∀ i : Fin n,
      (P_n n).map (fun ω ↦ (X_n n i ω, ε_n n i ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀)))
    (hcgam : 0 < c_gam)
    (hclam_lb : (C_C / flrMainPart2Eps C_A K ‖centeredCovarianceOperator (P₀.map X₀)‖
      (centeredCovarianceOperator (P₀.map X₀)).operatorTrace (∑' j, s j ^ 2)) ^ ((β + 1)⁻¹) ≤
      c_lam) :
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    let γ := flrOptGamma c_gam 0 1 β
    ∃ C_lo > 0, ∀ δ : ℝ, 0 < δ → δ < 1 →
      let lam : ℕ → ℝ := fun n ↦ flrOptLam c_lam 0 1 β n * Real.log ((n : ℝ) / δ) ^ (2 / (β + 1))
      (∀ᶠ n in atTop,
        2 ≤ n ∧ 0 < lam n ∧
        2 * (4 * flrMomentBound 1 v_κ) ^ ((1 + flrCheckKappa 1)⁻¹) ≤ γ n ∧
        flrMainPart2Const C_A C_B K 1 v_κ c_gam 0 ‖Γ‖ Γ.operatorTrace (∑' j, s j ^ 2) *
          (Real.sqrt (flrMomentBound 1 v_κ * γ n ^ (1 - flrCheckKappa 1) *
              (C_C * lam n ^ (-β)) / n) +
            lam n ^ (flrCheckR 0 + 1 / 2) +
            flrMomentBound 1 v_κ * γ n ^ (-flrCheckKappa 1)) * Real.log ((n : ℝ) / δ) ≤ γ n ∧
        γ n ≤ c_gam * (n : ℝ) ^ ((1 + (1 : ℝ))⁻¹) ∧
        C_C * lam n ^ (-β - 1) / (n : ℝ) * Real.log ((n : ℝ) / δ) ^ 2 ≤
          flrMainPart2Eps C_A K ‖Γ‖ Γ.operatorTrace (∑' j, s j ^ 2)) ∧
      (∀ᶠ n in atTop,
        let fhat := flrHuberEstimator (γ n) (lam n) (X_n n) (y_n n)
        1 - δ ≤ (P_n n).real {ω |
            ‖CFC.sqrt (Γ + lam n • (1 : H →L[ℝ] H)) (fhat ω - f₀)‖ ≤
              C_lo * (n : ℝ) ^ (-(1 / (2 + 2 * β))) *
                Real.log ((n : ℝ) / δ) ^ (1 + 1 / (β + 1)) ∧
            ‖CFC.sqrt Γ (fhat ω - f₀)‖ ≤
              C_lo * (n : ℝ) ^ (-(1 / (2 + 2 * β))) *
                Real.log ((n : ℝ) / δ) ^ (1 + 1 / (β + 1)) ∧
            ‖fhat ω - f₀‖ ≤ C_lo * Real.log ((n : ℝ) / δ)} ∧
          (P_n n).real {ω |
            C_lo * (n : ℝ) ^ (-(1 / (2 + 2 * β))) *
                Real.log ((n : ℝ) / δ) ^ (1 + 1 / (β + 1)) <
              ‖CFC.sqrt (Γ + lam n • (1 : H →L[ℝ] H)) (fhat ω - f₀)‖ ∨
            C_lo * (n : ℝ) ^ (-(1 / (2 + 2 * β))) *
                Real.log ((n : ℝ) / δ) ^ (1 + 1 / (β + 1)) <
              ‖CFC.sqrt Γ (fhat ω - f₀)‖ ∨
            C_lo * Real.log ((n : ℝ) / δ) < ‖fhat ω - f₀‖} < δ) := by
  intro Γ γ
  obtain ⟨hβ, _, hCC, _⟩ := (isFLRAssumpC_def Γ β C_C).mp hC
  obtain ⟨_, hv, _⟩ := (isFLRAssumpD_def P₀ X₀ ε₀ 1 v_κ).mp hD
  let U₂ := flrMainPart2Upper C_A C_B K 1 v_κ c_gam 0 ‖Γ‖ Γ.operatorTrace (∑' j, s j ^ 2)
  have hU₂_pos : 0 < U₂ := flrMainPart2Upper_pos ..
  obtain ⟨hclam, heff_c⟩ := rpow_neg_sub_one_le_of_lb hCC (flrMainPart2Eps_pos ..) hβ hclam_lb
  let v' := flrMomentBound 1 v_κ
  let C_inf : ℝ := 2 * Real.sqrt (v' * C_C * c_lam ^ (-β)) + Real.sqrt c_lam +
    2 ^ (1 / (β + 1)) * (v' / c_gam)
  have hC_inf_pos : 0 < C_inf := by
    have h2 : 0 < Real.sqrt c_lam := Real.sqrt_pos.mpr hclam
    have h3 : 0 ≤ 2 ^ (1 / (β + 1)) * (v' / c_gam) := mul_nonneg (Real.rpow_nonneg zero_le_two _)
      (div_nonneg (flrMomentBound_nonneg hv.le) hcgam.le)
    linarith [Real.sqrt_nonneg (v' * C_C * c_lam ^ (-β))]
  let C_lo : ℝ := max (Real.sqrt 2 * U₂ * C_inf) (Real.sqrt 2 * U₂ * (C_inf / Real.sqrt c_lam))
  refine ⟨C_lo, lt_of_lt_of_le (mul_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hU₂_pos)
    hC_inf_pos) (le_max_left _ _), fun δ hδ₀ hδ₁ ↦ ?_⟩
  let lam : ℕ → ℝ := fun n ↦ flrOptLam c_lam 0 1 β n * Real.log ((n : ℝ) / δ) ^ (2 / (β + 1))
  have h_rate_log := boundary_r0_k1_log_tendsto (C_C := C_C) (c_lam := c_lam) (c_gam := c_gam)
    (v_κ := v_κ) hβ hclam hcgam hCC hv.le hδ₀ hδ₁
  have h_mom : ∀ᶠ n in atTop, 2 * (4 * v') ^ ((1 + flrCheckKappa 1)⁻¹) ≤ γ n :=
    (Tendsto.const_mul_atTop hcgam ((tendsto_rpow_atTop
      (flrOptGammaExp_pos le_rfl zero_le_one hβ.le)).comp
        tendsto_natCast_atTop_atTop)).eventually_ge_atTop _
  have h_gam_hi : ∀ᶠ n in atTop, γ n ≤ c_gam * (n : ℝ) ^ ((1 + (1 : ℝ))⁻¹) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only [γ]; rw [flrOptGamma_def, flrOptGammaExp_of_le (by norm_num) le_rfl β]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ?_)
      hcgam.le
    rw [show (2 * (0 : ℝ) + 1) / ((2 * 0 + 1) * (1 + 1) + 2 * β * 1) = (2 + 2 * β)⁻¹ by ring]
    exact inv_anti₀ (by norm_num) (by linarith)
  have h_div_ev := h_rate_log.eventually (gt_mem_nhds (inv_pos.mpr hU₂_pos))
  have hU₂_eq : U₂ = flrMainPart2Const C_A C_B K 1 v_κ c_gam 0 ‖Γ‖ Γ.operatorTrace
      (∑' j, s j ^ 2) := (flrMainPart2Const_def ..).symm
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 2, h_mom, h_div_ev, h_gam_hi] with n hn2 hmomn hdivn hgamn
    have hL_pos : 0 < Real.log ((n : ℝ) / δ) := by linarith [boundary_r0_k1_log_gt hn2 hδ₀ hδ₁]
    have hγ_pos : 0 < γ n := flrOptGamma_pos hcgam 0 1 β (by omega)
    have hlt := mul_lt_mul_of_pos_left ((div_lt_iff₀ hγ_pos).mp hdivn) hU₂_pos
    rw [← mul_assoc U₂ U₂⁻¹ (γ n), mul_inv_cancel₀ hU₂_pos.ne', one_mul, hU₂_eq,
      ← mul_assoc] at hlt
    exact ⟨hn2, mul_pos (flrOptLam_pos hclam 0 1 β (by omega)) (Real.rpow_pos_of_pos hL_pos _),
      hmomn, hlt.le, hgamn,
      (boundary_r0_k1_log_algebra hβ hclam hcgam hCC hv.le hδ₀ hδ₁ hn2).1.le.trans heff_c⟩
  filter_upwards [eventually_ge_atTop 2, h_mom, h_div_ev, h_gam_hi, hS, hmap]
    with n hn2 hmomn hdivn hgamn hSn hmapn
  have hL_pos : 0 < Real.log ((n : ℝ) / δ) := by linarith [boundary_r0_k1_log_gt hn2 hδ₀ hδ₁]
  have hγ_pos : 0 < γ n := flrOptGamma_pos hcgam 0 1 β (by omega)
  have hlamn : 0 < lam n := mul_pos (flrOptLam_pos hclam 0 1 β (by omega))
    (Real.rpow_pos_of_pos hL_pos _)
  have hlo_n : flrMainPart2Const C_A C_B K 1 v_κ c_gam 0 ‖Γ‖ Γ.operatorTrace (∑' j, s j ^ 2) *
      (Real.sqrt (v' * γ n ^ (1 - flrCheckKappa 1) * (C_C * lam n ^ (-β)) / n) +
        lam n ^ (flrCheckR 0 + 1 / 2) + v' * γ n ^ (-flrCheckKappa 1)) *
      Real.log ((n : ℝ) / δ) ≤ γ n := by
    have hlt := mul_lt_mul_of_pos_left ((div_lt_iff₀ hγ_pos).mp hdivn) hU₂_pos
    rw [← mul_assoc U₂ U₂⁻¹ (γ n), mul_inv_cancel₀ hU₂_pos.ne', one_mul, hU₂_eq,
      ← mul_assoc] at hlt
    exact hlt.le
  obtain ⟨heff_eq, hbd, hsqrt_lam⟩ :=
    boundary_r0_k1_log_algebra hβ hclam hcgam hCC hv.le hδ₀ hδ₁ hn2
  obtain ⟨hle, hlt⟩ := thm_mainflr_part2_assumpC_finite hA hB hC hD hE hSn hmapn hn2 hlamn hδ₀ hδ₁
    hmomn hlo_n hgamn (heff_eq.le.trans heff_c)
  have hn_pos : (0 : ℝ) < n := by positivity
  have h1 : 0 ≤ v' * γ n ^ (-flrCheckKappa 1) :=
    mul_nonneg (flrMomentBound_nonneg hv.le) (Real.rpow_nonneg hγ_pos.le _)
  have h2 : 0 ≤ lam n ^ (flrCheckR 0 + 1 / 2) := Real.rpow_nonneg hlamn.le _
  refine unified_prob_bounds (centeredCovarianceOperator_nonneg P₀ X₀) hlamn (mul_nonneg
    (mul_nonneg hU₂_pos.le (add_nonneg (add_nonneg (Real.sqrt_nonneg _) h2) h1)) hL_pos.le)
    ?_ ?_ hle hlt
  · rw [mul_assoc U₂]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbd hU₂_pos.le)
      (Real.sqrt_nonneg 2)).trans ((by ring : Real.sqrt 2 * (U₂ * (C_inf *
        (n : ℝ) ^ (-(1 / (2 + 2 * β))) * Real.log ((n : ℝ) / δ) ^ (1 + 1 / (β + 1)))) =
      (Real.sqrt 2 * U₂ * C_inf) * (n : ℝ) ^ (-(1 / (2 + 2 * β))) *
        Real.log ((n : ℝ) / δ) ^ (1 + 1 / (β + 1))).le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn_pos.le _))
      (Real.rpow_nonneg hL_pos.le _)))
  · have h_div_eq : U₂ * (C_inf * (n : ℝ) ^ (-(1 / (2 + 2 * β))) *
          Real.log ((n : ℝ) / δ) ^ (1 + 1 / (β + 1))) / Real.sqrt (lam n) =
        U₂ * (C_inf / Real.sqrt c_lam) * Real.log ((n : ℝ) / δ) := by
      rw [hsqrt_lam, show (1 + 1 / (β + 1) : ℝ) = 1 / (β + 1) + 1 by ring,
        Real.rpow_add_one hL_pos.ne']
      have hn_ne : (n : ℝ) ^ (-(1 / (2 + 2 * β))) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      have hLp_ne : Real.log ((n : ℝ) / δ) ^ (1 / (β + 1)) ≠ 0 :=
        (Real.rpow_pos_of_pos hL_pos _).ne'
      field_simp [hn_ne, hLp_ne, (Real.sqrt_pos.mpr hclam).ne']
    have h_num_le : U₂ * _ * Real.log ((n : ℝ) / δ) ≤ _ :=
      (mul_assoc U₂ _ _).symm ▸ mul_le_mul_of_nonneg_left hbd hU₂_pos.le
    exact (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right h_num_le
      (Real.sqrt_nonneg _)).trans_eq h_div_eq) (Real.sqrt_nonneg 2)).trans
      ((by ring : Real.sqrt 2 * (U₂ * (C_inf / Real.sqrt c_lam) * Real.log ((n : ℝ) / δ)) =
        (Real.sqrt 2 * U₂ * (C_inf / Real.sqrt c_lam)) * Real.log ((n : ℝ) / δ)).le.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hL_pos.le))

end BoundaryRates

end Papers.arxiv_2409_11053
