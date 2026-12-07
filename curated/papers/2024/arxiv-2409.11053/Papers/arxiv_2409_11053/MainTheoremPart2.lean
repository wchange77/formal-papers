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

public import Papers.arxiv_2409_11053.Step2Coercivity

import Papers.arxiv_2409_11053.CovarianceConc
import PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt
import PaperLib.Probability.Concentration.SubGamma
import PaperLib.Probability.Concentration.HansonWright.Basic

/-!
# Functional Adaptive Huber Linear Regression: Theorem 1 Part 2 (Exponential Tail Bound)

Formalizes Part 2 of Theorem 1 of `arXiv:2409.11053`: explicit-constant and
existential-constant finite-sample exponential tail bounds for $\|(\Gamma + \lambda I)^{1/2}
(\hat{f} - f_0)\|$, unified prediction and $L^2$ bounds (`thm_mainflr_part2_pred_l2`),
logarithmic separation (`flr_log_div_le_mul_log_inv`, `thm_mainflr_part2_log_inv_delta`), and the
Assumption (C) polynomial effective-dimension form (`thm_mainflr_part2_assumpC_finite`).

## Source correspondence & errata

From `manuscript.tex` (`arXiv:2409.11053`): lines 125, 196–206
( Part 2), lines 212, 225–233, 381–386. Theorem 1 Part 2 in
`manuscript.tex:203-206` leaves the lower-bound constant in $\gamma \ge C \omega_n \log(n/\delta)$
implicit and states Assumption (E) via an uncentered quadratic MGF bound; `thm_mainflr_part2_finite`
and `thm_mainflr_part2` use `IsFLRAssumpE`, `flrCheckKappa`, `flrCheckR`, `flrMomentBound`, and
explicit constants `flrMainPart2Upper`, `flrMainPart2Const`, `flrMainPart2Eps` (`Errata.lean`).
-/

public section

open Filter MeasureTheory ProbabilityTheory ProbabilityTheory.AdaptiveHuber Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2409_11053

/-! ### 1. Explicit constants and effective-dimension threshold -/

section Part2Parameters

/-- Explicit upper-bound constant for Theorem 1 Part 2. -/
@[expose] noncomputable def flrMainPart2Upper
    (C_A C_B K κ v_κ C_hi r opNormΓ trΓ _sumSq : ℝ) : ℝ :=
  let b_reg := 4 * (max C_B 0 * max 1 (opNormΓ ^ (r - 1 / 2)))
  let b_cov := 2 * Real.sqrt 2 +
    Real.sqrt (2 * (4 * (max trΓ 0 / max opNormΓ 0) + 768 * (max K 0) ^ 2 + 12 * max K 0))
  let b_noise := 24 * Real.sqrt (2 * max K 0) * (max C_hi 0) ^ ((1 + flrCheckKappa κ) / 2) *
    (Real.sqrt (flrMomentBound κ v_κ))⁻¹ + 4 * Real.sqrt (6 * (max K 0 + 1))
  2 * (8192 * (max C_A 1) ^ 6 / 27) * (b_reg + b_cov + b_noise + 1)

/-- Definitional formula for `flrMainPart2Upper`. -/
theorem flrMainPart2Upper_def (C_A C_B K κ v_κ C_hi r opNormΓ trΓ sumSq : ℝ) :
    flrMainPart2Upper C_A C_B K κ v_κ C_hi r opNormΓ trΓ sumSq =
      2 * (8192 * (max C_A 1) ^ 6 / 27) *
        (4 * (max C_B 0 * max 1 (opNormΓ ^ (r - 1 / 2))) +
          (2 * Real.sqrt 2 + Real.sqrt (2 * (4 * (max trΓ 0 / max opNormΓ 0) +
            768 * (max K 0) ^ 2 + 12 * max K 0))) +
          (24 * Real.sqrt (2 * max K 0) * (max C_hi 0) ^ ((1 + flrCheckKappa κ) / 2) *
            (Real.sqrt (flrMomentBound κ v_κ))⁻¹ +
            4 * Real.sqrt (6 * (max K 0 + 1))) + 1) := rfl

/-- Strict positivity of `flrMainPart2Upper`. -/
theorem flrMainPart2Upper_pos (C_A C_B K κ v_κ C_hi r opNormΓ trΓ sumSq : ℝ) :
    0 < flrMainPart2Upper C_A C_B K κ v_κ C_hi r opNormΓ trΓ sumSq := by
  rw [flrMainPart2Upper_def]
  have h1 : 0 ≤ max C_B 0 * max 1 (opNormΓ ^ (r - 1 / 2)) :=
    mul_nonneg (le_max_right _ _) (zero_le_one.trans (le_max_left _ _))
  have hCA : (1 : ℝ) ≤ max C_A 1 := le_max_right _ _
  positivity

/-- Explicit lower-threshold constant for `γ ≥ C * ω_n * log (n / δ)` in Theorem 1 Part 2. -/
@[expose] noncomputable def flrMainPart2Const
    (C_A C_B K κ v_κ C_hi r opNormΓ trΓ sumSq : ℝ) : ℝ :=
  flrMainPart2Upper C_A C_B K κ v_κ C_hi r opNormΓ trΓ sumSq

/-- Definitional formula for `flrMainPart2Const`. -/
theorem flrMainPart2Const_def (C_A C_B K κ v_κ C_hi r opNormΓ trΓ sumSq : ℝ) :
    flrMainPart2Const C_A C_B K κ v_κ C_hi r opNormΓ trΓ sumSq =
      flrMainPart2Upper C_A C_B K κ v_κ C_hi r opNormΓ trΓ sumSq := rfl

/-- Strict positivity of `flrMainPart2Const`. -/
theorem flrMainPart2Const_pos (C_A C_B K κ v_κ C_hi r opNormΓ trΓ sumSq : ℝ) :
    0 < flrMainPart2Const C_A C_B K κ v_κ C_hi r opNormΓ trΓ sumSq :=
  flrMainPart2Upper_pos ..

/-- Explicit positive smallness threshold `flrMainPart2Eps` for
`Γ.effectiveDimension lam / (n * lam) * (log (n / δ)) ^ 2`. -/
@[expose] noncomputable def flrMainPart2Eps (C_A K opNormΓ trΓ sumSq : ℝ) : ℝ :=
  let covC := 12 * (max 0 trΓ / max 0 sumSq + 2 + 1280 * K ^ 2 +
      20 * max 0 K * (1 + Real.sqrt sumSq)) + 4 * C_A ^ 2 * Real.sqrt trΓ + 1
  min (flrStep2MassartEps C_A opNormΓ / 4)
    (1 / (covC * (12 * Real.sqrt ((2 * max sumSq 1 + 3) * max opNormΓ 1) + 5)) ^ 2)

/-- Definitional formula for `flrMainPart2Eps`. -/
theorem flrMainPart2Eps_def (C_A K opNormΓ trΓ sumSq : ℝ) :
    flrMainPart2Eps C_A K opNormΓ trΓ sumSq =
      min (flrStep2MassartEps C_A opNormΓ / 4)
        (1 / ((12 * (max 0 trΓ / max 0 sumSq + 2 + 1280 * K ^ 2 +
            20 * max 0 K * (1 + Real.sqrt sumSq)) +
          4 * C_A ^ 2 * Real.sqrt trΓ + 1) *
          (12 * Real.sqrt ((2 * max sumSq 1 + 3) * max opNormΓ 1) + 5)) ^ 2) := rfl

/-- Strict positivity of `flrMainPart2Eps`. -/
theorem flrMainPart2Eps_pos (C_A K opNormΓ trΓ sumSq : ℝ) :
    0 < flrMainPart2Eps C_A K opNormΓ trΓ sumSq := by
  rw [flrMainPart2Eps_def]
  have h1 : 0 < flrStep2MassartEps C_A opNormΓ / 4 :=
    div_pos (flrStep2MassartEps_pos C_A opNormΓ) (by norm_num)
  have : 0 ≤ max 0 trΓ / max 0 sumSq := div_nonneg (le_max_left _ _) (le_max_left _ _)
  have : 0 ≤ max 0 K := le_max_left _ _
  have hcov : 0 < 12 * (max 0 trΓ / max 0 sumSq + 2 + 1280 * K ^ 2 +
      20 * max 0 K * (1 + Real.sqrt sumSq)) + 4 * C_A ^ 2 * Real.sqrt trΓ + 1 := by positivity
  have hfac : 0 < 12 * Real.sqrt ((2 * max sumSq 1 + 3) * max opNormΓ 1) + 5 := by positivity
  exact lt_min h1 (by positivity)

/-- Upper bound `flrMainPart2Eps ≤ 1`. -/
theorem flrMainPart2Eps_le_one (C_A K opNormΓ trΓ sumSq : ℝ) :
    flrMainPart2Eps C_A K opNormΓ trΓ sumSq ≤ 1 :=
  (flrMainPart2Eps_def .. ▸ min_le_left _ _).trans
    (by linarith [flrStep2MassartEps_le_one C_A opNormΓ])

end Part2Parameters

/-! ### 2. Log bounds, Yurinsky noise bound, and Regime A / Regime B covariance helpers -/

section Helpers

private lemma half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  have hexp4 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    rw [← inv_le_inv₀ (by norm_num) (Real.exp_pos _), ← Real.exp_neg]
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  exact (Real.lt_log_iff_exp_lt two_pos).mpr <| by
    rw [show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 4 : ℝ)]

private lemma log_part2_bounds {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    let L := Real.log ((n : ℝ) / δ)
    (1 : ℝ) / 2 < L ∧ Real.log ((n : ℝ) / (δ / 2)) ≤ 2 * L ∧
      Real.log ((n : ℝ) / (δ / 4)) ≤ 3 * L ∧ Real.log (2 / (δ / 4)) ≤ 3 * L ∧
      Real.sqrt (Real.log (2 / (δ / 4))) ≤ Real.sqrt 6 * L ∧
      Real.sqrt L ≤ Real.sqrt 2 * L := by
  intro L
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_div : (2 : ℝ) ≤ (n : ℝ) / δ := (le_div_iff₀ hδ₀).mpr (by nlinarith)
  have hhalf : (1 : ℝ) / 2 < L :=
    half_lt_log_two.trans (Real.log_lt_log two_pos ((lt_div_iff₀ hδ₀).mpr (by nlinarith)))
  have h_log {x : ℝ} {k : ℕ} (hx : 0 < x) (hle : x ≤ ((n : ℝ) / δ) ^ k) : Real.log x ≤ k * L :=
    (Real.log_le_log hx hle).trans_eq (Real.log_pow _ _)
  have h2_pow : (n : ℝ) / (δ / 2) ≤ ((n : ℝ) / δ) ^ 2 := by
    rw [show (n : ℝ) / (δ / 2) = 2 * ((n : ℝ) / δ) by ring, sq]
    exact mul_le_mul_of_nonneg_right hn_div (by positivity)
  have h4_pow : (n : ℝ) / (δ / 4) ≤ ((n : ℝ) / δ) ^ 3 := by
    rw [show (n : ℝ) / (δ / 4) = 4 * ((n : ℝ) / δ) by ring,
      show ((n : ℝ) / δ) ^ 3 = ((n : ℝ) / δ) ^ 2 * ((n : ℝ) / δ) by ring]
    have h4_sq : (4 : ℝ) ≤ ((n : ℝ) / δ) ^ 2 := by nlinarith [hn_div]
    exact mul_le_mul_of_nonneg_right h4_sq (by positivity)
  have hlog8 := h_log (by positivity : (0 : ℝ) < 2 / (δ / 4))
    ((div_le_div_of_nonneg_right hn2 (by positivity)).trans h4_pow)
  have hsqrt {c a : ℝ} (hc : 0 ≤ c) (ha : a ≤ c * L ^ 2) : Real.sqrt a ≤ Real.sqrt c * L :=
    (Real.sqrt_le_sqrt ha).trans_eq <| by rw [Real.sqrt_mul hc, Real.sqrt_sq (by linarith)]
  exact ⟨hhalf, (h_log (by positivity) h2_pow).trans_eq (by norm_num),
    (h_log (by positivity) h4_pow).trans_eq (by norm_num), hlog8.trans_eq (by norm_num),
    hsqrt (by norm_num) (by norm_num at hlog8; nlinarith), hsqrt zero_le_two (by nlinarith)⟩

private lemma yurinsky_noise_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Γ : H →L[ℝ] H) {n : ℕ} (hn : 2 ≤ n)
    {K : ℝ≥0} {κ v_κ C_hi r lam γ δ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ) (hκ : 0 < κ)
    (hv : 0 < v_κ) (hChi : 0 < C_hi) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hγ_hi : γ ≤ C_hi * (n : ℝ) ^ ((1 + κ)⁻¹)) :
    let κ' := flrCheckKappa κ; let v' := flrMomentBound κ v_κ
    let N := Γ.effectiveDimension lam; let ω_n := flrRate Γ n lam γ κ v_κ r
    let L := Real.log ((n : ℝ) / δ)
    2 * (4 * γ * Real.sqrt (2 * (K : ℝ) * N)) / n * Real.log (2 / (δ / 4)) +
      Real.sqrt (2 * Real.sqrt (8 * ((K : ℝ) + 1) * v' * γ ^ (1 - κ') * N) ^ 2 / n *
        Real.log (2 / (δ / 4))) ≤
      (24 * Real.sqrt (2 * (K : ℝ)) * C_hi ^ ((1 + κ') / 2) * (Real.sqrt v')⁻¹ +
        4 * Real.sqrt (6 * ((K : ℝ) + 1))) * ω_n * L := by
  intro κ' v' N ω_n L
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hN_nn := Γ.effectiveDimension_nonneg lam
  have hv'_pos := flrMomentBound_pos (κ := κ) hv; have hκ'_pos := flrCheckKappa_pos hκ
  have hκ'_le : κ' ≤ κ := min_le_left κ 1
  have hγ_hi' : γ ≤ C_hi * (n : ℝ) ^ ((1 + κ')⁻¹) := hγ_hi.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn1 (inv_anti₀ (by linarith) (by linarith))) hChi.le)
  have h_half_n : γ ^ ((1 + κ') / 2) / Real.sqrt n ≤ C_hi ^ ((1 + κ') / 2) := by
    refine (div_le_iff₀ (Real.sqrt_pos.mpr hn_pos)).mpr ?_
    have h1 := Real.rpow_le_rpow hγ.le hγ_hi' (by positivity : 0 ≤ (1 + κ') / 2)
    rwa [Real.mul_rpow hChi.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le,
      show (1 + κ')⁻¹ * ((1 + κ') / 2) = 1 / 2 by field_simp [(by linarith : 1 + κ' ≠ 0)],
      ← Real.sqrt_eq_rpow] at h1
  have hω_sqrt := sqrt_effDim_le_flrRate (κ := κ) Γ n r hlam.le hγ.le hv.le
  have hω_nn := (Real.sqrt_nonneg _).trans hω_sqrt
  have hγ_split : γ = γ ^ ((1 + κ') / 2) * Real.sqrt (γ ^ (1 - κ')) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hγ.le, ← Real.rpow_add hγ,
      show (1 + κ') / 2 + (1 - κ') * (1 / 2) = 1 by ring, Real.rpow_one]
  have h_rate_eq : γ * Real.sqrt N / n =
      (γ ^ ((1 + κ') / 2) / Real.sqrt n) * (Real.sqrt v')⁻¹ *
        Real.sqrt (v' * γ ^ (1 - κ') * N / n) := by
    dsimp only [v']
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul hv'_pos.le]
    field_simp [(Real.sqrt_pos.mpr hv'_pos).ne', (Real.sqrt_pos.mpr hn_pos).ne']
    rw [Real.sq_sqrt hn_pos.le]; nth_rw 1 [hγ_split]; ring
  obtain ⟨_, _, _, hlog8, hsqrt8, _⟩ := log_part2_bounds hn hδ₀ hδ₁
  have hlog_nn : 0 ≤ Real.log (2 / (δ / 4)) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith))
  have h_base : γ * Real.sqrt N / n ≤ C_hi ^ ((1 + κ') / 2) * (Real.sqrt v')⁻¹ * ω_n :=
    h_rate_eq ▸ mul_le_mul (mul_le_mul_of_nonneg_right h_half_n (by positivity)) hω_sqrt
      (Real.sqrt_nonneg _) (by positivity)
  have h_t1 : 2 * (4 * γ * Real.sqrt (2 * (K : ℝ) * N)) / n * Real.log (2 / (δ / 4)) ≤
      24 * Real.sqrt (2 * (K : ℝ)) * C_hi ^ ((1 + κ') / 2) * (Real.sqrt v')⁻¹ * ω_n * L := by
    rw [show 2 * (4 * γ * Real.sqrt (2 * (K : ℝ) * N)) / n =
        8 * Real.sqrt (2 * (K : ℝ)) * (γ * Real.sqrt N / n) by
      rw [Real.sqrt_mul (by positivity)]; ring]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h_base (by positivity)) hlog8 hlog_nn
      (by positivity)).trans_eq (by ring)
  have h_t2 : Real.sqrt (2 * Real.sqrt (8 * ((K : ℝ) + 1) * v' * γ ^ (1 - κ') * N) ^ 2 / n *
        Real.log (2 / (δ / 4))) ≤ 4 * Real.sqrt (6 * ((K : ℝ) + 1)) * ω_n * L := by
    rw [show 2 * Real.sqrt (8 * ((K : ℝ) + 1) * v' * γ ^ (1 - κ') * N) ^ 2 / n *
        Real.log (2 / (δ / 4)) = 4 ^ 2 * ((K : ℝ) + 1) * (v' * γ ^ (1 - κ') * N / n) *
          Real.log (2 / (δ / 4)) by rw [Real.sq_sqrt (by positivity)]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
    calc 4 * Real.sqrt ((K : ℝ) + 1) * Real.sqrt (v' * γ ^ (1 - κ') * N / n) *
          Real.sqrt (Real.log (2 / (δ / 4)))
        ≤ 4 * Real.sqrt ((K : ℝ) + 1) * ω_n * (Real.sqrt 6 * L) := by gcongr
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]; ring
  linarith

private lemma isHilbertSchmidt_of_traceClass_pos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    {Γ : H →L[ℝ] H} (hΓ : 0 ≤ Γ)
    (hΓ_tc : Γ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule) :
    Γ.IsHilbertSchmidt := by
  obtain ⟨ι, e, s, _, hs_nn, hs_sum, heig, _, _⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_traceClass_pos hΓ hΓ_tc
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top Γ e,
    ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_) (hs_sum.mul_left (∑' k, s k))
  rw [heig j, norm_smul, Real.norm_of_nonneg (hs_nn j), e.orthonormal.1 j, mul_one, sq, mul_comm]
  exact mul_le_mul_of_nonneg_right (hs_sum.le_tsum j fun k _ ↦ hs_nn k) (hs_nn j)

private lemma opNorm_pos_of_assumpE {Ω₀ H : Type*} [MeasurableSpace Ω₀] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    [BorelSpace H] {P₀ : Measure Ω₀} {X₀ : Ω₀ → H} {e : HilbertBasis ℕ ℝ H} {s : ℕ → ℝ}
    {K : ℝ≥0} (hE : IsFLRAssumpE P₀ X₀ e s K) :
    0 < ‖centeredCovarianceOperator (P₀.map X₀)‖ := by
  have h0 := ContinuousLinearMap.le_opNorm (centeredCovarianceOperator (P₀.map X₀)) (e 0)
  rw [hE.2.2.2.1 0, norm_smul, Real.norm_of_nonneg (hE.2.1 0).le, e.orthonormal.1 0, mul_one,
    mul_one] at h0
  exact (hE.2.1 0).trans_le h0

private lemma regimeA_cov_opNorm_le {Ω H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    (Γ : H →L[ℝ] H) (hΓ_nn : 0 ≤ Γ) (hΓ_hs : Γ.IsHilbertSchmidt)
    (hΓ_tc : Γ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    {C_A lam δ : ℝ} {n : ℕ} {s : ℕ → ℝ} {K : ℝ≥0} (hn : 2 ≤ n) (hlam : 0 < lam)
    (hlt : lam < ‖Γ‖) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (heps : Γ.effectiveDimension lam / ((n : ℝ) * lam) * Real.log ((n : ℝ) / δ) ^ 2 ≤
      flrMainPart2Eps C_A K ‖Γ‖ Γ.operatorTrace (∑' j, s j ^ 2))
    (X : Fin n → Ω → H) (ω : Ω)
    (hcov : ((ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))).comp
        (Γ - flrSampleCov X ω)).hilbertSchmidtNorm ≤
      flrCovExpConst C_A K Γ.operatorTrace (∑' j, s j ^ 2) *
        (Real.sqrt (flrCovTailM1 s n (δ / 4) * flrCovTailM2 Γ n lam (δ / 4)) / n +
          Real.sqrt (Γ.effectiveDimension lam / n)) * Real.log (n / (δ / 4)) +
      flrCovExpConst C_A K Γ.operatorTrace (∑' j, s j ^ 2) *
        Real.sqrt (Γ.effectiveDimension lam * (δ / 4) / n)) :
    let T := ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))
    Real.sqrt ‖T.comp ((flrSampleCov X ω).comp T)‖ ≤ Real.sqrt 2 := by
  intro T
  have heff_half := flr_half_lt_effectiveDimension_of_lt_opNorm hΓ_nn hΓ_tc hlam hlt
  let L := Real.log ((n : ℝ) / δ); let N := Γ.effectiveDimension lam
  let S := max (∑' j, s j ^ 2) 1; let G := max ‖Γ‖ 1
  let covC := flrCovExpConst C_A K Γ.operatorTrace (∑' j, s j ^ 2)
  let θ := N / ((n : ℝ) * lam) * L ^ 2
  obtain ⟨hhalf, _, hlog4, _, _, _⟩ := log_part2_bounds hn hδ₀ hδ₁
  have hL_nn : 0 ≤ L := by linarith
  have hN_nn := Γ.effectiveDimension_nonneg lam
  have hn_pos : (0 : ℝ) < n := by positivity
  have hθ_nn : 0 ≤ θ := by positivity
  have hθ_le_sqrt : θ ≤ Real.sqrt θ := by
    have : θ ≤ 1 := heps.trans (flrMainPart2Eps_le_one ..)
    simpa [Real.sqrt_sq hθ_nn] using Real.sqrt_le_sqrt (by nlinarith : θ ^ 2 ≤ θ)
  have h1_2L : (1 : ℝ) ≤ 2 * L := by linarith
  have h1_2N : (1 : ℝ) ≤ 2 * N := by linarith
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog4_nn : 0 ≤ Real.log (n / (δ / 4)) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith))
  have hM1 : flrCovTailM1 s n (δ / 4) ≤ (2 * S + 3) * L := by
    rw [flrCovTailM1_def]; nlinarith [le_max_left (∑' j, s j ^ 2) 1, hlog4, h1_2L,
      show (0 : ℝ) ≤ S from by positivity]
  have hM2 : flrCovTailM2 Γ n lam (δ / 4) ≤ 8 * N * L := by
    rw [flrCovTailM2_def]; nlinarith [hlog4, h1_2L, h1_2N]
  have h_p1 : Real.sqrt (flrCovTailM1 s n (δ / 4) * flrCovTailM2 Γ n lam (δ / 4)) / n *
        Real.log (n / (δ / 4)) / Real.sqrt lam ≤ 12 * Real.sqrt ((2 * S + 3) * G) * θ := by
    have hM1_nn : 0 ≤ flrCovTailM1 s n (δ / 4) := by
      rw [flrCovTailM1_def]; exact add_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) hlog4_nn
    have hM2_nn : 0 ≤ flrCovTailM2 Γ n lam (δ / 4) := by
      rw [flrCovTailM2_def]; exact add_nonneg hN_nn hlog4_nn
    have h_num : flrCovTailM1 s n (δ / 4) * flrCovTailM2 Γ n lam (δ / 4) / lam ≤
        (4 * Real.sqrt ((2 * S + 3) * G) * (N * L / lam)) ^ 2 :=
      calc flrCovTailM1 s n (δ / 4) * flrCovTailM2 Γ n lam (δ / 4) / lam
          ≤ (2 * S + 3) * L * (8 * N * L) / lam := by gcongr
        _ = 8 * (2 * S + 3) * (lam * (N * L ^ 2 / lam ^ 2)) := by field_simp [hlam.ne']
        _ ≤ 8 * (2 * S + 3) * (G * (2 * N * (N * L ^ 2 / lam ^ 2))) := by
            have h1 : lam ≤ G := hlt.le.trans (le_max_left _ _)
            have h2 := le_mul_of_one_le_left (by positivity : 0 ≤ N * L ^ 2 / lam ^ 2) h1_2N
            gcongr
        _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have h_sd : Real.sqrt (flrCovTailM1 s n (δ / 4) * flrCovTailM2 Γ n lam (δ / 4)) /
          Real.sqrt lam ≤ 4 * Real.sqrt ((2 * S + 3) * G) * (N * L / lam) := by
      rw [← Real.sqrt_div (mul_nonneg hM1_nn hM2_nn)]
      exact (Real.sqrt_le_sqrt h_num).trans_eq (Real.sqrt_sq (by positivity))
    calc Real.sqrt (flrCovTailM1 s n (δ / 4) * flrCovTailM2 Γ n lam (δ / 4)) / n *
          Real.log (n / (δ / 4)) / Real.sqrt lam
        = (Real.sqrt (flrCovTailM1 s n (δ / 4) * flrCovTailM2 Γ n lam (δ / 4)) / Real.sqrt lam) *
            (Real.log (n / (δ / 4)) / n) := by ring
      _ ≤ (4 * Real.sqrt ((2 * S + 3) * G) * (N * L / lam)) * (3 * L / n) := by gcongr
      _ = _ := by dsimp only [θ]; ring
  have h_p2 : Real.sqrt (N / n) * Real.log (n / (δ / 4)) / Real.sqrt lam ≤ 3 * Real.sqrt θ := by
    rw [show Real.sqrt (N / n) * Real.log (n / (δ / 4)) / Real.sqrt lam =
        Real.sqrt (N / ((n : ℝ) * lam)) * Real.log (n / (δ / 4)) by
      rw [Real.sqrt_div hN_nn, Real.sqrt_div hN_nn, Real.sqrt_mul hn_pos.le]; ring]
    exact (mul_le_mul_of_nonneg_left hlog4 (Real.sqrt_nonneg _)).trans_eq (by
      rw [show 3 * L = 3 * Real.sqrt (L ^ 2) by rw [Real.sqrt_sq hL_nn],
        ← mul_assoc, mul_comm (Real.sqrt _), mul_assoc, ← Real.sqrt_mul (by positivity)])
  have h_p3 : Real.sqrt (N * (δ / 4) / n) / Real.sqrt lam ≤ 2 * Real.sqrt θ := by
    rw [← Real.sqrt_div (by positivity)]
    have h_le : N * (δ / 4) / n / lam ≤ 2 ^ 2 * θ := by
      dsimp only [θ]
      calc N * (δ / 4) / n / lam = N / ((n : ℝ) * lam) * (δ / 4) := by ring
        _ ≤ N / ((n : ℝ) * lam) * (4 * L ^ 2) := by
            gcongr; nlinarith [hhalf, hδ₁]
        _ = 2 ^ 2 * (N / ((n : ℝ) * lam) * L ^ 2) := by ring
    exact (Real.sqrt_le_sqrt h_le).trans_eq <| by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq zero_le_two]
  have hcovC_pos : 0 < covC := flrCovExpConst_pos ..
  have h_div_le : (T.comp (Γ - flrSampleCov X ω)).hilbertSchmidtNorm / Real.sqrt lam ≤ 1 := by
    have h_sqrt_eps : covC * (12 * Real.sqrt ((2 * S + 3) * G) + 5) * Real.sqrt θ ≤ 1 := by
      have h_le : θ ≤ 1 / (covC * (12 * Real.sqrt ((2 * S + 3) * G) + 5)) ^ 2 := by
        refine heps.trans ?_
        dsimp only [covC, S, G]
        rw [flrMainPart2Eps_def, ← flrCovExpConst_def]
        exact min_le_right _ _
      have h1 := Real.sqrt_le_sqrt h_le
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)] at h1
      exact (le_div_iff₀' (by positivity)).mp h1
    have h_p1' := h_p1.trans (mul_le_mul_of_nonneg_left hθ_le_sqrt (by positivity))
    calc (T.comp (Γ - flrSampleCov X ω)).hilbertSchmidtNorm / Real.sqrt lam
        ≤ covC * (Real.sqrt (flrCovTailM1 s n (δ / 4) * flrCovTailM2 Γ n lam (δ / 4)) / n *
              Real.log (n / (δ / 4)) / Real.sqrt lam +
            Real.sqrt (N / n) * Real.log (n / (δ / 4)) / Real.sqrt lam) +
          covC * (Real.sqrt (N * (δ / 4) / n) / Real.sqrt lam) :=
          (div_le_div_of_nonneg_right hcov (Real.sqrt_nonneg lam)).trans_eq (by ring)
      _ ≤ covC * (12 * Real.sqrt ((2 * S + 3) * G) * Real.sqrt θ + 3 * Real.sqrt θ) +
            covC * (2 * Real.sqrt θ) := by gcongr
      _ = covC * (12 * Real.sqrt ((2 * S + 3) * G) + 5) * Real.sqrt θ := by ring
      _ ≤ 1 := h_sqrt_eps
  have hneg : (T.comp (flrSampleCov X ω - Γ)).hilbertSchmidtNorm =
      (T.comp (Γ - flrSampleCov X ω)).hilbertSchmidtNorm := by
    let Shs := TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt (T.comp (Γ - flrSampleCov X ω))
      (ContinuousLinearMap.isHilbertSchmidt_invSqrt_add_smul_comp lam
        (hΓ_hs.sub (isHilbertSchmidt_flrSampleCov X ω)))
    have hS : (-Shs).toContinuousLinearMap = T.comp (flrSampleCov X ω - Γ) := by
      rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_neg,
        TauCeti.HilbertSchmidtOp.toContinuousLinearMap_ofIsHilbertSchmidt]; ext v
      simp [sub_eq_add_neg]
    rw [← hS, ← TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm (-Shs), norm_neg,
      TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm,
      TauCeti.HilbertSchmidtOp.toContinuousLinearMap_ofIsHilbertSchmidt]
  have hop := opNorm_invSqrt_sampleCov_invSqrt_le hΓ_nn hΓ_hs hlam X ω
  rw [hneg] at hop
  exact Real.sqrt_le_sqrt (hop.trans (by linarith [h_div_le]))

private lemma opNorm_invSqrt_sampleCov_invSqrt_le_avg {Ω H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (Γ : H →L[ℝ] H) (lam : ℝ) {n : ℕ}
    (X : Fin n → Ω → H) (ω : Ω) :
    let T := ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))
    ‖T.comp ((flrSampleCov X ω).comp T)‖ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖T (X i ω)‖ ^ 2 := by
  intro T
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    fun v ↦ ?_
  have hsa_T := (ContinuousLinearMap.isSelfAdjoint_invSqrt (Γ + lam • (1 : H →L[ℝ] H))).isSymmetric
  have heq : (T.comp ((flrSampleCov X ω).comp T)) v =
      (n : ℝ)⁻¹ • ∑ i : Fin n, ⟪T (X i ω), v⟫_ℝ • T (X i ω) := by
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, flrSampleCov_apply,
      map_smul, map_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ContinuousLinearMap.coe_coe, hsa_T (X i ω) v, ContinuousLinearMap.coe_coe]
  rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (inv_nonneg.mpr (Nat.cast_nonneg n))
  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, sq]
  exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (T (X i ω)) v)
    (norm_nonneg (T (X i ω)))).trans_eq (by ring)

private lemma tail_invSqrt_norm_sq_le' {Ω₀ H : Type*} [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {X₀ : Ω₀ → H} {C_A lam u : ℝ} {e : HilbertBasis ℕ ℝ H} {s : ℕ → ℝ} {K : ℝ≥0}
    (hA : IsFLRAssumpA P₀ X₀ C_A) (hE : IsFLRAssumpE P₀ X₀ e s K) (hlam : 0 < lam) (hu : 0 ≤ u) :
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    P₀.real {ω₀ | Γ.effectiveDimension lam +
        Real.sqrt (512 * (K : ℝ) ^ 2 * Γ.effectiveDimension lam * u) + 4 * (K : ℝ) * u <
        ‖ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H)) (X₀ ω₀)‖ ^ 2} ≤
      Real.exp (-u) := by
  intro Γ
  have hΓ_nn := centeredCovarianceOperator_nonneg P₀ X₀; have hs_pos := hE.2.1
  let w : ℕ → ℝ := fun k ↦ s k / (s k + lam)
  have hw_nn (k : ℕ) : 0 ≤ w k := div_nonneg (hs_pos k).le (by linarith [hs_pos k])
  have hw_le1 (k : ℕ) : w k ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith [hs_pos k])
  have hw_sum : Summable w := Summable.of_nonneg_of_le hw_nn
    (fun k ↦ div_le_div_of_nonneg_left (hs_pos k).le hlam (by linarith [hs_pos k]))
    (hE.2.2.1.div_const lam)
  have h_eff : ∑' k, w k = Γ.effectiveDimension lam :=
    (ContinuousLinearMap.effectiveDimension_eq_tsum hΓ_nn hA.traceClass_cov hlam e s
      hE.2.2.2.1).symm
  have hw_sq_sum : Summable (fun k ↦ w k ^ 2) := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun k ↦ by nlinarith [hw_nn k, hw_le1 k]) hw_sum
  have hw_sq_le : ∑' k, w k ^ 2 ≤ Γ.effectiveDimension lam :=
    (hw_sq_sum.tsum_le_tsum (fun k ↦ by nlinarith [hw_nn k, hw_le1 k]) hw_sum).trans_eq h_eff
  have heq (ω₀ : Ω₀) : ‖ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H)) (X₀ ω₀)‖ ^ 2 =
      ∑' k, w k * (⟪X₀ ω₀, e k⟫_ℝ ^ 2 / s k) := by
    rw [ContinuousLinearMap.norm_sq_invSqrt_eq_tsum hΓ_nn hlam e s hE.2.2.2.1]
    exact tsum_congr fun k ↦ by dsimp only [w]; field_simp [(hs_pos k).ne']
  have hcoord_sg (k : ℕ) :
      HasTwoSidedSubGammaMGF (fun ω₀ ↦ ⟪X₀ ω₀, e k⟫_ℝ ^ 2 / s k - 1) (256 * K ^ 2) (4 * K) P₀ := by
    have hcov : ∫ ω', ⟪X₀ ω', e k⟫_ℝ ^ 2 ∂P₀ = s k := by
      have hid := inner_centeredCovarianceOperator_map_eq_integral hA.memLp_two hA.2.2.1 (e k) (e k)
      rw [hE.2.2.2.1 k, real_inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1 k,
        one_pow, mul_one] at hid
      exact (integral_congr_ae (ae_of_all P₀ fun ω₀ ↦ sq _)).trans hid.symm
    have hint_eq : ∫ ω', (⟪X₀ ω', e k⟫_ℝ / Real.sqrt (s k)) ^ 2 ∂P₀ = 1 := by
      rw [show (fun ω' ↦ (⟪X₀ ω', e k⟫_ℝ / Real.sqrt (s k)) ^ 2) = fun ω' ↦ (s k)⁻¹ *
            ⟪X₀ ω', e k⟫_ℝ ^ 2 from funext fun ω' ↦ by rw [div_pow, Real.sq_sqrt (hs_pos k).le,
            div_eq_inv_mul], integral_const_mul, hcov, inv_mul_cancel₀ (hs_pos k).ne']
    exact (hasTwoSidedSubGammaMGF_sq_sub_integral_of_hasSubgaussianMGF (hE.2.2.2.2.2 k)).congr
      (.of_forall fun ω₀ ↦ by dsimp only; rw [hint_eq, div_pow, Real.sq_sqrt (hs_pos k).le])
  let N := Γ.effectiveDimension lam
  let q : ℝ := N + Real.sqrt (512 * (K : ℝ) ^ 2 * N * u) + 4 * (K : ℝ) * u
  let S : ℕ → Ω₀ → ℝ := fun M ω₀ ↦ ∑ k ∈ Finset.range M, w k * (⟪X₀ ω₀, e k⟫_ℝ ^ 2 / s k)
  have h_partial (M : ℕ) : P₀.real {ω₀ | q < S M ω₀} ≤ Real.exp (-u) := by
    have hsum_sg := HasTwoSidedSubGammaMGF.sum_of_iIndepFun
      (hE.2.2.2.2.1.comp (fun k r ↦ w k * (r ^ 2 / s k - 1)) fun k ↦ by fun_prop)
      (s := Finset.range M) fun k _ ↦ (hcoord_sg k).const_mul (w k)
    let v_bd : ℝ≥0 := ⟨256 * (K : ℝ) ^ 2 * N, mul_nonneg (by positivity)
      (Γ.effectiveDimension_nonneg lam)⟩
    let c_bd : ℝ≥0 := ⟨4 * (K : ℝ), by positivity⟩
    have hv_le : (∑ k ∈ Finset.range M, ‖w k‖₊ ^ 2 * (256 * K ^ 2)) ≤ v_bd := by
      rw [← NNReal.coe_le_coe]; push_cast
      rw [show (∑ k ∈ Finset.range M, ‖w k‖ ^ 2 * (256 * (K : ℝ) ^ 2)) =
          256 * (K : ℝ) ^ 2 * ∑ k ∈ Finset.range M, w k ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [Real.norm_of_nonneg (hw_nn _), mul_comm]]
      exact mul_le_mul_of_nonneg_left
        ((hw_sq_sum.sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans hw_sq_le) (by positivity)
    have hc_le : ((Finset.range M).sup fun k ↦ ‖w k‖₊ * (4 * K)) ≤ c_bd :=
      Finset.sup_le fun k _ ↦ by
        rw [← NNReal.coe_le_coe]; push_cast; rw [Real.norm_of_nonneg (hw_nn k)]
        exact (mul_le_mul_of_nonneg_right (hw_le1 k) (by positivity)).trans_eq (one_mul _)
    have htail := ((hsum_sg.mono hv_le hc_le).right).measureReal_gt_quantile_le hu
    have hm_le : (∑ k ∈ Finset.range M, w k) ≤ N :=
      (hw_sum.sum_le_tsum _ fun _ _ ↦ hw_nn _).trans h_eff.le
    refine (measureReal_mono (fun ω₀ hω₀ ↦ ?_) (measure_ne_top P₀ _)).trans htail
    simp only [Set.mem_ofPred_eq] at hω₀ ⊢
    rw [show (∑ k ∈ Finset.range M, ((fun r ↦ w k * (r ^ 2 / s k - 1)) ∘
        fun ω ↦ ⟪X₀ ω, e k⟫_ℝ) ω₀) = S M ω₀ - ∑ k ∈ Finset.range M, w k by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [Function.comp_apply]; ring]
    have hv' : (v_bd : ℝ) = 256 * (K : ℝ) ^ 2 * N := rfl
    have hc' : (c_bd : ℝ) = 4 * (K : ℝ) := rfl
    rw [hv', hc', show 2 * (256 * (K : ℝ) ^ 2 * N) * u = 512 * (K : ℝ) ^ 2 * N * u by ring]
    linarith
  have heq_set : {ω₀ | q < ‖ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H)) (X₀ ω₀)‖ ^ 2} =
      ⋃ M : ℕ, {ω₀ | q < S M ω₀} := by
    ext ω₀; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, heq ω₀]
    have hmem : Memℓp (e.repr (X₀ ω₀)) 2 := (e.repr (X₀ ω₀)).2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at hmem
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs] at hmem
    have hinner := hmem.congr fun k ↦ by
      rw [Real.rpow_two, sq_abs, e.repr_apply_apply, real_inner_comm]
    have hterm_nn (k : ℕ) : 0 ≤ w k * (⟪X₀ ω₀, e k⟫_ℝ ^ 2 / s k) :=
      mul_nonneg (hw_nn k) (div_nonneg (sq_nonneg _) (hs_pos k).le)
    have hsum_x : Summable (fun k : ℕ ↦ w k * (⟪X₀ ω₀, e k⟫_ℝ ^ 2 / s k)) :=
      Summable.of_nonneg_of_le hterm_nn (fun k ↦ by
        have hw_r : w k ≤ lam⁻¹ * s k := by
          dsimp only [w]; rw [div_eq_mul_inv, mul_comm]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ hlam (by linarith [hs_pos k])) (hs_pos k).le
        exact (mul_le_mul_of_nonneg_right hw_r (div_nonneg (sq_nonneg _) (hs_pos k).le)).trans_eq
          (by field_simp [(hs_pos k).ne'])) (hinner.mul_left lam⁻¹)
    exact ⟨fun hlt ↦ (hsum_x.hasSum.tendsto_sum_nat.eventually (Ioi_mem_nhds hlt)).exists,
      fun ⟨M, hM⟩ ↦ hM.trans_le (hsum_x.sum_le_tsum _ fun _ _ ↦ hterm_nn _)⟩
  have hmono : Monotone (fun M : ℕ ↦ {ω₀ | q < S M ω₀}) := fun _ _ hmn _ hω₀ ↦
    lt_of_lt_of_le hω₀ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
      fun k _ _ ↦ mul_nonneg (hw_nn k) (div_nonneg (sq_nonneg _) (hs_pos k).le))
  rw [heq_set, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _) (le_of_tendsto
    (MeasureTheory.tendsto_measure_iUnion_atTop (μ := P₀) hmono)
    (Filter.Eventually.of_forall fun M ↦
      (ENNReal.ofReal_toReal (measure_ne_top P₀ _)).symm.trans_le
        (ENNReal.ofReal_le_ofReal (by simpa only [measureReal_def] using h_partial M))))

private lemma regimeB_opNorm_tail {Ω₀ Ω H : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {P : Measure Ω} {n : ℕ} {X₀ : Ω₀ → H} {X : Fin n → Ω → H}
    {C_A lam δ : ℝ} {e : HilbertBasis ℕ ℝ H} {s : ℕ → ℝ} {K : ℝ≥0}
    (hA : IsFLRAssumpA P₀ X₀ C_A) (hE : IsFLRAssumpE P₀ X₀ e s K) (hn : 2 ≤ n)
    (hlam : 0 < lam) (hle : ‖centeredCovarianceOperator (P₀.map X₀)‖ ≤ lam)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, P.map (X i) = P₀.map X₀) :
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    let T := ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))
    let q_bad := ⋃ i : Fin n, {ω | Γ.effectiveDimension lam +
        Real.sqrt (512 * (K : ℝ) ^ 2 * Γ.effectiveDimension lam * Real.log (4 * n / δ)) +
        4 * (K : ℝ) * Real.log (4 * n / δ) < ‖T (X i ω)‖ ^ 2}
    P.real q_bad ≤ δ / 4 ∧
      ∀ ω ∉ q_bad, Real.sqrt ‖T.comp ((flrSampleCov X ω).comp T)‖ ≤
        Real.sqrt (2 * (4 * (Γ.operatorTrace / ‖Γ‖) + 768 * (K : ℝ) ^ 2 + 12 * (K : ℝ))) *
          Real.log ((n : ℝ) / δ) := by
  intro Γ T q_bad
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let u : ℝ := Real.log (4 * n / δ)
  have hu_pos : 0 < u := Real.log_pos ((one_lt_div hδ₀).mpr (by linarith))
  let thresh : ℝ := Γ.effectiveDimension lam +
    Real.sqrt (512 * (K : ℝ) ^ 2 * Γ.effectiveDimension lam * u) + 4 * (K : ℝ) * u
  have h_union : P.real q_bad ≤ δ / 4 := by
    have h_i (i : Fin n) : P.real {ω | thresh < ‖T (X i ω)‖ ^ 2} ≤ δ / (4 * n) := by
      let S_set : Set H := {x : H | thresh < ‖T x‖ ^ 2}
      have hSm : MeasurableSet S_set :=
        measurableSet_lt measurable_const (T.continuous.norm.pow 2).measurable
      have hset : P (X i ⁻¹' S_set) = P₀ (X₀ ⁻¹' S_set) := by
        rw [← Measure.map_apply (hX_meas i) hSm, hX_law i,
          Measure.map_apply_of_aemeasurable hA.2.1.aestronglyMeasurable.aemeasurable hSm]
      rw [measureReal_def, show P {ω | thresh < ‖T (X i ω)‖ ^ 2} = P (X i ⁻¹' S_set) from rfl,
        hset, ← measureReal_def]
      exact (tail_invSqrt_norm_sq_le' hA hE hlam hu_pos.le).trans_eq
        (by dsimp only [u]; rw [Real.exp_neg, Real.exp_log (by positivity), inv_div])
    exact (measureReal_iUnion_fintype_le _).trans <| (Finset.sum_le_sum fun i _ ↦ h_i i).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul];
          field_simp [hn_pos.ne'])
  refine ⟨h_union, fun ω hω ↦ ?_⟩
  have hall : ∀ i : Fin n, ‖T (X i ω)‖ ^ 2 ≤ thresh := fun i ↦ by
    by_contra hlt; push Not at hlt; exact hω (Set.mem_iUnion.mpr ⟨i, hlt⟩)
  have hΓ_norm_pos : 0 < ‖Γ‖ := opNorm_pos_of_assumpE hE
  have htr_nn : 0 ≤ Γ.operatorTrace :=
    (operatorTrace_centeredCovarianceOperator_map_eq_tsum hA.memLp_two hA.2.2.1 e s
      hE.2.2.2.1).1.symm ▸ tsum_nonneg fun j ↦ (hE.2.1 j).le
  have hN_nn := Γ.effectiveDimension_nonneg lam
  have hN_le : Γ.effectiveDimension lam ≤ Γ.operatorTrace / ‖Γ‖ :=
    (ContinuousLinearMap.effectiveDimension_le_operatorTrace_div
      (centeredCovarianceOperator_nonneg P₀ X₀) hA.traceClass_cov hlam).trans
      (div_le_div_of_nonneg_left htr_nn hΓ_norm_pos hle)
  obtain ⟨hhalf, _, hlog4, _, _, hsqrtL⟩ := log_part2_bounds hn hδ₀ hδ₁
  let L := Real.log ((n : ℝ) / δ)
  let c := 4 * (Γ.operatorTrace / ‖Γ‖) + 768 * (K : ℝ) ^ 2 + 12 * (K : ℝ)
  have hu_3L : u ≤ 3 * L := by
    dsimp only [u]; simpa only [show (n : ℝ) / (δ / 4) = 4 * n / δ by ring] using hlog4
  have h_amgm : Real.sqrt (512 * (K : ℝ) ^ 2 * Γ.effectiveDimension lam * u) ≤
      Γ.effectiveDimension lam + 256 * (K : ℝ) ^ 2 * u := Real.sqrt_le_iff.mpr
    ⟨add_nonneg hN_nn (by positivity), by nlinarith [sq_nonneg (Γ.effectiveDimension lam -
      256 * (K : ℝ) ^ 2 * u)]⟩
  have h_avg : ‖T.comp ((flrSampleCov X ω).comp T)‖ ≤ thresh :=
    (opNorm_invSqrt_sampleCov_invSqrt_le_avg Γ lam X ω).trans <|
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hall i) (by positivity)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hn_pos.ne', one_mul])
  have h_op_le : ‖T.comp ((flrSampleCov X ω).comp T)‖ ≤ c * L := by
    have h1_2L : (1 : ℝ) ≤ 2 * L := by linarith
    have htr_div_nn : 0 ≤ Γ.operatorTrace / ‖Γ‖ := div_nonneg htr_nn hΓ_norm_pos.le
    calc ‖T.comp ((flrSampleCov X ω).comp T)‖
        ≤ 2 * Γ.effectiveDimension lam + (256 * (K : ℝ) ^ 2 + 4 * (K : ℝ)) * u := by
          dsimp only [thresh] at h_avg; linarith [h_avg, h_amgm]
      _ ≤ 2 * (Γ.operatorTrace / ‖Γ‖) * (2 * L) + (256 * (K : ℝ) ^ 2 + 4 * (K : ℝ)) * (3 * L) := by
          have h1 := le_mul_of_one_le_right (mul_nonneg two_pos.le htr_div_nn) h1_2L
          linarith [show 2 * Γ.effectiveDimension lam ≤ 2 * (Γ.operatorTrace / ‖Γ‖) by gcongr,
            show (256 * (K : ℝ) ^ 2 + 4 * (K : ℝ)) * u ≤
              (256 * (K : ℝ) ^ 2 + 4 * (K : ℝ)) * (3 * L) by gcongr]
      _ = c * L := by dsimp only [c]; ring
  have hc_nn : 0 ≤ c := by
    dsimp only [c]; exact add_nonneg (add_nonneg (mul_nonneg (by norm_num)
      (div_nonneg htr_nn hΓ_norm_pos.le)) (by positivity)) (by positivity)
  calc Real.sqrt ‖T.comp ((flrSampleCov X ω).comp T)‖
      ≤ Real.sqrt (c * L) := Real.sqrt_le_sqrt h_op_le
    _ = Real.sqrt c * Real.sqrt L := Real.sqrt_mul hc_nn L
    _ ≤ Real.sqrt c * (Real.sqrt 2 * L) := by gcongr
    _ = Real.sqrt (2 * c) * L := by rw [Real.sqrt_mul zero_le_two]; ring

private lemma measureReal_setOf_le_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) (q : ℝ) :
    P.real {ω | q < f ω} = 1 - P.real {ω | f ω ≤ q} := by
  have hm : MeasurableSet {ω | f ω ≤ q} := hf measurableSet_Iic
  have hc : {ω | f ω ≤ q}ᶜ = {ω | q < f ω} := by ext ω; exact not_le (a := f ω) (b := q)
  simpa only [hc, probReal_univ] using measureReal_compl₀ (μ := P) hm.nullMeasurableSet

private lemma measureReal_setOf_lt_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) (q : ℝ) :
    P.real {ω | q ≤ f ω} = 1 - P.real {ω | f ω < q} := by
  have hm : MeasurableSet {ω | f ω < q} := hf measurableSet_Iio
  have hc : {ω | f ω < q}ᶜ = {ω | q ≤ f ω} := by ext ω; exact not_lt (a := f ω) (b := q)
  simpa only [hc, probReal_univ] using measureReal_compl₀ (μ := P) hm.nullMeasurableSet

end Helpers

/-! ### 3. Theorem 1 Part 2 (`thm:mainflr`) finite-sample and asymptotic statements -/

section MainTheorems

variable {Ω₀ Ω H : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [BorelSpace H] in
private lemma sample_marginal_X_eq {P₀ : Measure Ω₀}
    {P : Measure Ω} {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ} {κ v_κ : ℝ}
    {n : ℕ} {X : Fin n → Ω → H} {ε : Fin n → Ω → ℝ}
    (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ) (hX : ∀ i, Measurable (X i)) (hε : ∀ i, Measurable (ε i))
    (hmap : ∀ i : Fin n, P.map (fun ω ↦ (X i ω, ε i ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀))) :
    ∀ i : Fin n, P.map (X i) = P₀.map X₀ := fun i ↦ by
  rcases (isFLRAssumpD_def P₀ X₀ ε₀ κ v_κ).mp hD with ⟨_, _, hX₀, hint₀, _⟩
  have hf₀ := hX₀.aemeasurable.prodMk hint₀.aestronglyMeasurable.aemeasurable
  rw [show P.map (X i) = (P.map (fun ω ↦ (X i ω, ε i ω))).map Prod.fst from
      (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        ((hX i).aemeasurable.prodMk (hε i).aemeasurable)).symm,
    hmap i, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hf₀]
  rfl

omit [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
private lemma part2_contraction (Γ : H →L[ℝ] H) {n : ℕ} {K : ℝ≥0}
    {C_A C_B κ v_κ C_hi r lam γ δ sumSq lhs_val cov_rt noise_norm : ℝ}
    (hn : 2 ≤ n) (hlam : 0 < lam) (hγ_pos : 0 < γ) (hv_pos : 0 < v_κ)
    (hChi : 0 < C_hi) (hCA1 : 1 ≤ C_A) (hCB_pos : 0 < C_B) (hΓ_pos : 0 < ‖Γ‖)
    (htr_nn : 0 ≤ Γ.operatorTrace) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hstep2 : ((27 / 8192 : ℝ) / C_A ^ 6) *
      (flrMainPart2Upper C_A C_B K κ v_κ C_hi r ‖Γ‖ Γ.operatorTrace sumSq *
        flrRate Γ n lam γ κ v_κ r * Real.log ((n : ℝ) / δ)) ^ 2 ≤ lhs_val)
    (hstep3 : |lhs_val| ≤
      (2 * (C_B * max 1 (‖Γ‖ ^ (r - 1 / 2))) * lam ^ (flrCheckR r + 1 / 2) +
        flrMomentBound κ v_κ * γ ^ (-flrCheckKappa κ) * cov_rt + noise_norm) *
      (flrMainPart2Upper C_A C_B K κ v_κ C_hi r ‖Γ‖ Γ.operatorTrace sumSq *
        flrRate Γ n lam γ κ v_κ r * Real.log ((n : ℝ) / δ)))
    (hcov_nn : 0 ≤ cov_rt)
    (hcov : cov_rt ≤ (2 * Real.sqrt 2 + Real.sqrt (2 * (4 * (Γ.operatorTrace / ‖Γ‖) +
      768 * (K : ℝ) ^ 2 + 12 * (K : ℝ)))) * Real.log ((n : ℝ) / δ))
    (hnoise : noise_norm ≤ (24 * Real.sqrt (2 * (K : ℝ)) * C_hi ^ ((1 + flrCheckKappa κ) / 2) *
        (Real.sqrt (flrMomentBound κ v_κ))⁻¹ + 4 * Real.sqrt (6 * ((K : ℝ) + 1))) *
      flrRate Γ n lam γ κ v_κ r * Real.log ((n : ℝ) / δ)) :
    False := by
  let L := Real.log ((n : ℝ) / δ); let ω_n := flrRate Γ n lam γ κ v_κ r
  let R := flrMainPart2Upper C_A C_B K κ v_κ C_hi r ‖Γ‖ Γ.operatorTrace sumSq * ω_n * L
  let b := 4 * (max C_B 0 * max 1 (‖Γ‖ ^ (r - 1 / 2))) +
    (2 * Real.sqrt 2 + Real.sqrt (2 * (4 * (max Γ.operatorTrace 0 / max ‖Γ‖ 0) +
      768 * (max (K : ℝ) 0) ^ 2 + 12 * max (K : ℝ) 0))) +
    (24 * Real.sqrt (2 * max (K : ℝ) 0) * (max C_hi 0) ^ ((1 + flrCheckKappa κ) / 2) *
      (Real.sqrt (flrMomentBound κ v_κ))⁻¹ + 4 * Real.sqrt (6 * (max (K : ℝ) 0 + 1)))
  obtain ⟨hhalf, _⟩ := log_part2_bounds hn hδ₀ hδ₁
  have hL_pos : 0 < L := by linarith
  have h1_2L : (1 : ℝ) ≤ 2 * L := by linarith
  have hω_pos : 0 < ω_n := flrRate_pos Γ n r hlam hγ_pos.le hv_pos.le
  have hR_pos : 0 < R := mul_pos (mul_pos (flrMainPart2Upper_pos ..) hω_pos) hL_pos
  have h1_reg : 2 * (C_B * max 1 (‖Γ‖ ^ (r - 1 / 2))) * lam ^ (flrCheckR r + 1 / 2) ≤
      4 * (max C_B 0 * max 1 (‖Γ‖ ^ (r - 1 / 2))) * ω_n * L := by
    rw [max_eq_left hCB_pos.le]
    have hlam_le := (lam_rpow_le_flrRate Γ n r hγ_pos.le hv_pos.le (lam := lam) (κ := κ)).trans
      (le_mul_of_one_le_right hω_pos.le h1_2L)
    exact (mul_le_mul_of_nonneg_left hlam_le (by positivity)).trans_eq (by ring)
  have h2_cov : flrMomentBound κ v_κ * γ ^ (-flrCheckKappa κ) * cov_rt ≤
      (2 * Real.sqrt 2 + Real.sqrt (2 * (4 * (Γ.operatorTrace / max ‖Γ‖ 0) +
        768 * (K : ℝ) ^ 2 + 12 * (K : ℝ)))) * ω_n * L := by
    rw [max_eq_left hΓ_pos.le]
    exact (mul_le_mul (huberBias_le_flrRate Γ n r hlam.le (γ := γ) (κ := κ) (v := v_κ))
      hcov hcov_nn hω_pos.le).trans_eq (by ring)
  have hsum_rhs : 2 * (C_B * max 1 (‖Γ‖ ^ (r - 1 / 2))) * lam ^ (flrCheckR r + 1 / 2) +
      flrMomentBound κ v_κ * γ ^ (-flrCheckKappa κ) * cov_rt + noise_norm ≤ b * ω_n * L := by
    dsimp only [b]; rw [max_eq_left htr_nn, max_eq_left (NNReal.coe_nonneg K), max_eq_left hChi.le]
    linarith [h1_reg, h2_cov, hnoise]
  have h_upper : lhs_val ≤ b * ω_n * L * R :=
    (le_abs_self _).trans (hstep3.trans (mul_le_mul_of_nonneg_right hsum_rhs hR_pos.le))
  have h_lhs_eq : ((27 / 8192 : ℝ) / C_A ^ 6) * R ^ 2 = 2 * (b + 1) * ω_n * L * R := by
    dsimp only [R, b]; rw [flrMainPart2Upper_def, max_eq_left hCA1]
    have hCA_ne : C_A ≠ 0 := by linarith
    field_simp [hCA_ne]
  have hb_nn : 0 ≤ b := by dsimp only [b]; positivity
  nlinarith [mul_pos (mul_pos hω_pos hL_pos) hR_pos]

/-- **Theorem 1, Part 2 (explicit-constant finite-sample bound)**:
under Assumptions (A), (B), (D), and (E), for `2 ≤ n`, `0 < lam`, `0 < δ < 1`,
`2 * (4 * v̌) ^ ((1 + κ̌)⁻¹) ≤ γ`, `flrMainPart2Const ... * ω_n * log (n / δ) ≤ γ`,
`γ ≤ C_hi * n ^ ((1 + κ)⁻¹)`, and
`Γ.effectiveDimension lam / (n * lam) * (log (n / δ)) ^ 2 ≤ flrMainPart2Eps ...`,
the bound `‖(Γ + lam • 1)^{1/2}(fhat - f₀)‖ ≤ flrMainPart2Upper ... * ω_n * log (n / δ)`
holds with probability at least `1 - δ` (and its complement has probability strictly `< δ`). -/
theorem thm_mainflr_part2_finite {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ}
    {X : Fin n → Ω → H} {ε y : Fin n → Ω → ℝ} {f₀ : H}
    {C_A C_B κ v_κ C_hi r lam γ δ : ℝ} {e : HilbertBasis ℕ ℝ H} {s : ℕ → ℝ} {K : ℝ≥0}
    (hA : IsFLRAssumpA P₀ X₀ C_A)
    (hB : IsFLRAssumpB (centeredCovarianceOperator (P₀.map X₀)) f₀ r C_B)
    (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ) (hE : IsFLRAssumpE P₀ X₀ e s K)
    (hS : IsFLRSample P X ε y f₀)
    (hmap : ∀ i : Fin n, P.map (fun ω ↦ (X i ω, ε i ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀)))
    (hn : 2 ≤ n) (hlam : 0 < lam) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hγ_min : 2 * (4 * flrMomentBound κ v_κ) ^ ((1 + flrCheckKappa κ)⁻¹) ≤ γ)
    (hγ_lo : flrMainPart2Const C_A C_B K κ v_κ C_hi r
        ‖centeredCovarianceOperator (P₀.map X₀)‖
        (centeredCovarianceOperator (P₀.map X₀)).operatorTrace (∑' j, s j ^ 2) *
      flrRate (centeredCovarianceOperator (P₀.map X₀)) n lam γ κ v_κ r *
        Real.log ((n : ℝ) / δ) ≤ γ)
    (hγ_hi : γ ≤ C_hi * (n : ℝ) ^ ((1 + κ)⁻¹))
    (heps : (centeredCovarianceOperator (P₀.map X₀)).effectiveDimension lam / ((n : ℝ) * lam) *
        Real.log ((n : ℝ) / δ) ^ 2 ≤
      flrMainPart2Eps C_A K ‖centeredCovarianceOperator (P₀.map X₀)‖
        (centeredCovarianceOperator (P₀.map X₀)).operatorTrace (∑' j, s j ^ 2)) :
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    let R := flrMainPart2Upper C_A C_B K κ v_κ C_hi r ‖Γ‖ Γ.operatorTrace (∑' j, s j ^ 2) *
      flrRate Γ n lam γ κ v_κ r * Real.log ((n : ℝ) / δ)
    1 - δ ≤ P.real {ω | ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H))
        (flrHuberEstimator γ lam X y ω - f₀)‖ ≤ R} ∧
      P.real {ω | R < ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H))
        (flrHuberEstimator γ lam X y ω - f₀)‖} < δ := by
  intro Γ R
  have hn_pos : 0 < n := by omega
  have hκ_pos : 0 < κ := ((isFLRAssumpD_def P₀ X₀ ε₀ κ v_κ).mp hD).1
  have hv_pos : 0 < v_κ := ((isFLRAssumpD_def P₀ X₀ ε₀ κ v_κ).mp hD).2.1
  have hγ_pos : 0 < γ := lt_of_lt_of_le (mul_pos two_pos
    (Real.rpow_pos_of_pos (mul_pos (by norm_num) (flrMomentBound_pos hv_pos)) _)) hγ_min
  have hChi : 0 < C_hi := by
    have hn_rp : 0 < (n : ℝ) ^ ((1 + κ)⁻¹) := Real.rpow_pos_of_pos (by positivity) _
    by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonpos_of_nonneg hle hn_rp.le]
  have hΓ_nn := centeredCovarianceOperator_nonneg P₀ X₀
  have hΓ_hs := isHilbertSchmidt_of_traceClass_pos hΓ_nn hA.traceClass_cov
  have hΓ_pos : 0 < ‖Γ‖ := opNorm_pos_of_assumpE hE
  have hCA1 : 1 ≤ C_A := one_le_assumpA_const_of_opNorm_pos hA hΓ_pos
  have htr_nn : 0 ≤ Γ.operatorTrace :=
    (operatorTrace_centeredCovarianceOperator_map_eq_tsum hA.memLp_two hA.2.2.1 e s
      hE.2.2.2.1).1.symm ▸ tsum_nonneg fun j ↦ (hE.2.1 j).le
  have hCB_pos : 0 < C_B := ((isFLRAssumpB_def Γ f₀ r C_B).mp hB).2.1
  obtain ⟨hhalf, hlog2, _, _, _, _⟩ := log_part2_bounds hn hδ₀ hδ₁
  have hR_pos : 0 < R := mul_pos (mul_pos (flrMainPart2Upper_pos ..)
    (flrRate_pos Γ n r hlam hγ_pos.le hv_pos.le)) (by linarith)
  have hR_le_γ : R ≤ γ := by simpa only [R, ← flrMainPart2Const_def] using hγ_lo
  have hX_meas := hS.2.2.1; have hε_meas := hS.2.2.2.1; have hindep := hS.2.1
  have hy_meas : ∀ i : Fin n, Measurable (y i) := fun i ↦ by
    rw [hS.1 i]
    exact (continuous_const.inner continuous_id).measurable.comp (hX_meas i) |>.add (hε_meas i)
  have hnorm_meas : Measurable (fun ω ↦ ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H))
      (flrHuberEstimator γ lam X y ω - f₀)‖) :=
    continuous_norm.measurable.comp <|
      (CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H))).continuous.measurable.comp <|
        (measurable_flrHuberEstimator hγ_pos.le hlam hX_meas hy_meas).sub_const f₀
  let T := ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))
  let L := Real.log ((n : ℝ) / δ)
  let σ_B := Real.sqrt (8 * ((K : ℝ) + 1) * flrMomentBound κ v_κ *
    γ ^ (1 - flrCheckKappa κ) * Γ.effectiveDimension lam)
  let L_B := 4 * γ * Real.sqrt (2 * (K : ℝ) * Γ.effectiveDimension lam)
  let q_noise : ℝ := 2 * L_B / n * Real.log (2 / (δ / 4)) +
    Real.sqrt (2 * σ_B ^ 2 / n * Real.log (2 / (δ / 4)))
  let B_noise : Set Ω := {ω | q_noise ≤
    ‖T ((n : ℝ)⁻¹ • ∑ i : Fin n, flrNoiseResidual P γ (X i) (ε i) ω • X i ω)‖}
  have h_yur := lem_ep_yurinsky hA hD hE hn_pos hlam hγ_pos (by positivity : 0 < δ / 4)
    (by linarith) hX_meas hε_meas hindep hmap
  have hB_noise_tail : P.real B_noise ≤ δ / 4 := by
    have hη_meas (i : Fin n) : Measurable (flrNoiseResidual P γ (X i) (ε i)) := by
      rw [show flrNoiseResidual P γ (X i) (ε i) = fun ω ↦ huberDeriv γ (ε i ω) -
          P[fun ω' ↦ huberDeriv γ (ε i ω') | MeasurableSpace.comap (X i) inferInstance] ω from
        funext fun ω ↦ flrNoiseResidual_def P γ (X i) (ε i) ω]
      exact ((lipschitzWith_huberDeriv γ).continuous.measurable.comp (hε_meas i)).sub
        (stronglyMeasurable_condExp.measurable.mono (hX_meas i).comap_le le_rfl)
    have hS_meas : Measurable (fun ω ↦
        ‖T ((n : ℝ)⁻¹ • ∑ i : Fin n, flrNoiseResidual P γ (X i) (ε i) ω • X i ω)‖) :=
      continuous_norm.measurable.comp <| T.continuous.measurable.comp <|
        (Finset.measurable_sum Finset.univ fun i _ ↦
          (hη_meas i).smul (hX_meas i)).const_smul ((n : ℝ)⁻¹)
    have hc : P.real B_noise = 1 - P.real {ω |
        ‖T ((n : ℝ)⁻¹ • ∑ i : Fin n, flrNoiseResidual P γ (X i) (ε i) ω • X i ω)‖ < q_noise} :=
      measureReal_setOf_lt_ge hS_meas q_noise
    change 1 - δ / 4 ≤ P.real {ω | _ < q_noise} at h_yur
    linarith
  let η (i : Fin n) (ω : Ω) : ℝ := huberDeriv γ (ε i ω) -
    P[fun ω' ↦ huberDeriv γ (ε i ω') | MeasurableSpace.comap (X i) inferInstance] ω
  have hstep3 := flr_step3_upper hΓ_nn hlam hγ_pos hS hB hD hmap
  let B_step3 : Set Ω := {ω | ¬ ∀ u : H,
    |-(2 * lam) * ⟪f₀, u⟫_ℝ +
        (n : ℝ)⁻¹ * ∑ i : Fin n, huberDeriv γ (ε i ω) * ⟪X i ω, u⟫_ℝ| ≤
      (2 * (C_B * max 1 (‖Γ‖ ^ (r - 1 / 2))) * lam ^ (flrCheckR r + 1 / 2) +
        flrMomentBound κ v_κ * γ ^ (-flrCheckKappa κ) *
          Real.sqrt ‖T.comp ((flrSampleCov X ω).comp T)‖ +
        ‖T ((n : ℝ)⁻¹ • ∑ i : Fin n, η i ω • X i ω)‖) *
        ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) u‖}
  have hB_step3_zero : P.real B_step3 = 0 := by
    rw [measureReal_def, ae_iff.mp hstep3, ENNReal.toReal_zero]
  have h_noise_rhs := yurinsky_noise_bound Γ hn hlam hγ_pos hκ_pos hv_pos hChi hδ₀ hδ₁ hγ_hi
    (K := K) (r := r)
  have hL_nn : 0 ≤ L := by linarith [hhalf]
  have h1_2L : (1 : ℝ) ≤ 2 * L := by linarith
  have h_contra (ω : Ω) (hω : R < ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H))
      (flrHuberEstimator γ lam X y ω - f₀)‖) (hnoise_g : ω ∉ B_noise)
      (hstep3_g : ω ∉ B_step3)
      (hstep2 : ((27 / 8192 : ℝ) / C_A ^ 6) * R ^ 2 ≤ -(2 * lam) * ⟪f₀,
          flrContractPt Γ lam (flrHuberEstimator γ lam X y ω) f₀ R - f₀⟫_ℝ +
        (n : ℝ)⁻¹ * ∑ i : Fin n, huberDeriv γ (ε i ω) *
          ⟪X i ω, flrContractPt Γ lam (flrHuberEstimator γ lam X y ω) f₀ R - f₀⟫_ℝ)
      (hcov_rt : Real.sqrt ‖T.comp ((flrSampleCov X ω).comp T)‖ ≤
        (2 * Real.sqrt 2 + Real.sqrt (2 * (4 * (Γ.operatorTrace / ‖Γ‖) +
          768 * (K : ℝ) ^ 2 + 12 * (K : ℝ)))) * L) : False := by
    simp only [B_noise, B_step3, Set.mem_ofPred_eq, not_le, not_not] at hnoise_g hstep3_g
    have h_step3_u := hstep3_g (flrContractPt Γ lam (flrHuberEstimator γ lam X y ω) f₀ R - f₀)
    rw [norm_cfcSqrt_flrContractPt_sub_eq Γ lam (flrHuberEstimator γ lam X y ω) f₀ hR_pos
      hω.le] at h_step3_u
    exact part2_contraction Γ hn hlam hγ_pos hv_pos hChi hCA1 hCB_pos hΓ_pos htr_nn hδ₀ hδ₁
      hstep2 h_step3_u (Real.sqrt_nonneg _) hcov_rt
      (by simpa only [flrNoiseResidual_def] using hnoise_g.le.trans h_noise_rhs)
  have hbad_lt_34 : ∃ B_cov_emp : Set Ω, P.real B_cov_emp ≤ δ / 2 ∧
      {ω | R < ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H))
          (flrHuberEstimator γ lam X y ω - f₀)‖} ⊆ B_noise ∪ B_step3 ∪ B_cov_emp := by
    by_cases hlt : lam < ‖Γ‖
    · obtain ⟨D, hDc, hDne, hDsub, hDense⟩ := exists_countable_dense_cfcSqrt_ball Γ lam R hR_pos.le
      let μ₀ : Measure (H × ℝ) := P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀))
      let ℱ : Set (H × ℝ → ℝ) := (flrEmpProcTest γ (4 * C_A ^ 2 * R)) '' D
      let thresh : ℝ := (1 / 2 : ℝ) * ((27 / 4096 : ℝ) / C_A ^ 6) * min R γ * R
      let B_emp : Set Ω := {ω | thresh < empiricalSupDiscrepancy μ₀ ℱ (fun i ↦ (X i ω, ε i ω))}
      have h_mass_eps : Γ.effectiveDimension lam / ((n : ℝ) * lam) *
          Real.log ((n : ℝ) / (δ / 2)) ^ 2 ≤ flrStep2MassartEps C_A ‖Γ‖ := by
        have hlog_nn : 0 ≤ Real.log ((n : ℝ) / (δ / 2)) :=
          Real.log_nonneg ((one_le_div (by positivity)).mpr
            (by linarith [show (2 : ℝ) ≤ n from by exact_mod_cast hn]))
        have hlog2_sq : Real.log ((n : ℝ) / (δ / 2)) ^ 2 ≤ 4 * L ^ 2 :=
          (pow_le_pow_left₀ hlog_nn hlog2 2).trans_eq (by dsimp only [L]; ring)
        have h1 : Γ.effectiveDimension lam / ((n : ℝ) * lam) *
            Real.log ((n : ℝ) / (δ / 2)) ^ 2 ≤
            4 * (Γ.effectiveDimension lam / ((n : ℝ) * lam) * L ^ 2) :=
          (mul_le_mul_of_nonneg_left hlog2_sq
            (div_nonneg (Γ.effectiveDimension_nonneg lam) (by positivity))).trans_eq (by ring)
        have h2 : flrMainPart2Eps C_A K ‖Γ‖ Γ.operatorTrace (∑' j, s j ^ 2) ≤
            flrStep2MassartEps C_A ‖Γ‖ / 4 := by rw [flrMainPart2Eps_def]; exact min_le_left _ _
        linarith
      have h_mass := flr_step2_emp_proc_massart hA hD hn hlam hlt hγ_pos hR_pos
        (by positivity : 0 < δ / 2) (by linarith) h_mass_eps hX_meas hε_meas hindep hmap
        hDc hDne hDsub
      have hB_emp_tail : P.real B_emp ≤ δ / 4 := by
        have hdisc_meas : Measurable (fun ω ↦
            empiricalSupDiscrepancy μ₀ ℱ (fun i ↦ (X i ω, ε i ω))) :=
          (measurable_empiricalSupDiscrepancy μ₀ (hDc.image _)
            (fun _ ⟨_, _, h⟩ ↦ h ▸ measurable_flrEmpProcTest hγ_pos.le (by positivity) _)).comp
            (measurable_pi_iff.mpr fun i ↦ (hX_meas i).prodMk (hε_meas i))
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        have hd_le : (δ / 2) / n ≤ δ / 4 := by
          rw [div_div]; exact div_le_div_of_nonneg_left hδ₀.le (by norm_num) (by linarith)
        have hc : P.real B_emp = 1 - P.real {ω |
            empiricalSupDiscrepancy μ₀ ℱ (fun i ↦ (X i ω, ε i ω)) ≤ thresh} :=
          measureReal_setOf_le_gt hdisc_meas thresh
        change 1 - (δ / 2) / n ≤ P.real {ω | _ ≤ thresh} at h_mass
        linarith
      let covC := flrCovExpConst C_A K Γ.operatorTrace (∑' j, s j ^ 2)
      let cov_rhs : ℝ := covC * (Real.sqrt (flrCovTailM1 s n (δ / 4) *
          flrCovTailM2 Γ n lam (δ / 4)) / n + Real.sqrt (Γ.effectiveDimension lam / n)) *
          Real.log (n / (δ / 4)) + covC * Real.sqrt (Γ.effectiveDimension lam * (δ / 4) / n)
      let B_cov : Set Ω := {ω | cov_rhs < (T.comp (Γ - flrSampleCov X ω)).hilbertSchmidtNorm}
      have h_cov := prp_ttn_exp_explicit hn_pos hA hE hX_meas
        (hindep.comp (fun _ p ↦ p.1) fun _ ↦ measurable_fst)
        (sample_marginal_X_eq hD hX_meas hε_meas hmap) hlam (by positivity : 0 < δ / 4)
        (by linarith)
      have hB_cov_tail : P.real B_cov ≤ δ / 4 := by
        let _ : MeasurableSpace (TauCeti.HilbertSchmidtOp ℝ H H) := borel _
        have _ : BorelSpace (TauCeti.HilbertSchmidtOp ℝ H H) := ⟨rfl⟩
        let S_hs : H → TauCeti.HilbertSchmidtOp ℝ H H :=
          fun x ↦ TauCeti.HilbertSchmidtOp.postComp T (TauCeti.HilbertSchmidtOp.rankOne x x)
        let G_hs : TauCeti.HilbertSchmidtOp ℝ H H :=
          TauCeti.HilbertSchmidtOp.postComp T (TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt Γ hΓ_hs)
        have hZ_eq (ω : Ω) : (T.comp (Γ - flrSampleCov X ω)).hilbertSchmidtNorm =
            ‖G_hs - (n : ℝ)⁻¹ • ∑ i : Fin n, S_hs (X i ω)‖ := by
          rw [TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm]; congr 1
          rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
            TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
            TauCeti.HilbertSchmidtOp.toContinuousLinearMap_postComp,
            TauCeti.HilbertSchmidtOp.toContinuousLinearMap_ofIsHilbertSchmidt]
          ext v
          have hsum_clm : (∑ i : Fin n, S_hs (X i ω)).toContinuousLinearMap =
              ∑ i : Fin n, (S_hs (X i ω)).toContinuousLinearMap := by
            simpa only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply] using
              map_sum (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
                ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H H))
                (fun i ↦ S_hs (X i ω)) Finset.univ
          rw [hsum_clm]; dsimp only [S_hs]
          simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, sub_apply, smul_apply,
            sum_apply, map_sub, map_smul, map_sum, flrSampleCov_apply,
            TauCeti.HilbertSchmidtOp.toContinuousLinearMap_postComp,
            TauCeti.HilbertSchmidtOp.toContinuousLinearMap_rankOne,
            ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
        have hS_cont : Continuous S_hs := (TauCeti.HilbertSchmidtOp.postComp T).continuous.comp
          (TauCeti.HilbertSchmidtOp.continuous_rankOne.comp (continuous_id.prodMk continuous_id))
        have hZ_meas : Measurable (fun ω ↦ (T.comp (Γ - flrSampleCov X ω)).hilbertSchmidtNorm) := by
          rw [show (fun ω ↦ (T.comp (Γ - flrSampleCov X ω)).hilbertSchmidtNorm) =
              fun ω ↦ ‖G_hs - (n : ℝ)⁻¹ • ∑ i : Fin n, S_hs (X i ω)‖ from funext hZ_eq]
          exact continuous_norm.measurable.comp <|
            (continuous_const.sub continuous_id).measurable.comp
              ((Finset.measurable_sum Finset.univ fun i _ ↦
                hS_cont.measurable.comp (hX_meas i)).const_smul ((n : ℝ)⁻¹))
        have hc : P.real B_cov = 1 - P.real {ω |
            (T.comp (Γ - flrSampleCov X ω)).hilbertSchmidtNorm ≤ cov_rhs} :=
          measureReal_setOf_le_gt hZ_meas cov_rhs
        change 1 - δ / 4 ≤ P.real {ω | _ ≤ cov_rhs} at h_cov
        linarith
      refine ⟨B_cov ∪ B_emp, (measureReal_union_le _ _).trans (by linarith), fun ω hω ↦ ?_⟩
      by_contra hnot; simp only [Set.mem_union, not_or] at hnot
      rcases hnot with ⟨⟨hnoise_g, hstep3_g⟩, ⟨hcov_g, hemp_g⟩⟩
      simp only [B_cov, B_emp, Set.mem_ofPred_eq, not_lt] at hcov_g hemp_g
      have hstep2 := flr_step2_empirical_coercivity hA hD hlam hR_pos hγ_min hDense ω
        (fun i ↦ by rw [hS.1 i]) hω.le (Or.inr hemp_g)
      rw [min_eq_left hR_le_γ, mul_assoc, ← sq] at hstep2
      exact h_contra ω hω hnoise_g hstep3_g hstep2 <|
        (regimeA_cov_opNorm_le Γ hΓ_nn hΓ_hs hA.traceClass_cov hn hlam hlt hδ₀ hδ₁
          heps X ω hcov_g).trans <|
          (calc Real.sqrt 2 = Real.sqrt 2 * 1 := (mul_one _).symm
            _ ≤ Real.sqrt 2 * (2 * L) := mul_le_mul_of_nonneg_left h1_2L (Real.sqrt_nonneg _)
            _ = 2 * Real.sqrt 2 * L := by ring).trans
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hL_nn)
    · push Not at hlt
      obtain ⟨hq_tail, hq_good⟩ := regimeB_opNorm_tail hA hE hn hlam hlt hδ₀ hδ₁ hX_meas
        (sample_marginal_X_eq hD hX_meas hε_meas hmap)
      let q_bad := ⋃ i : Fin n, {ω | Γ.effectiveDimension lam +
          Real.sqrt (512 * (K : ℝ) ^ 2 * Γ.effectiveDimension lam * Real.log (4 * n / δ)) +
          4 * (K : ℝ) * Real.log (4 * n / δ) < ‖T (X i ω)‖ ^ 2}
      refine ⟨q_bad, hq_tail.trans (by linarith), fun ω hω ↦ ?_⟩
      by_contra hnot; simp only [Set.mem_union, not_or] at hnot
      rcases hnot with ⟨⟨hnoise_g, hstep3_g⟩, hq_g⟩
      have hR2 := flr_step2_coercivity_of_opNorm_le Γ hΓ_nn hlam hγ_pos.le hR_pos hlt
        X ε y f₀ ω (fun i ↦ by rw [hS.1 i]) hω.le
      have hc_le_1 : (27 / 8192 : ℝ) / C_A ^ 6 ≤ 1 := by
        have : (1 : ℝ) ≤ C_A ^ 6 := one_le_pow₀ hCA1; rw [div_le_one (by positivity)]; linarith
      exact h_contra ω hω hnoise_g hstep3_g
        ((mul_le_of_le_one_left (sq_nonneg R) hc_le_1).trans hR2)
        ((hq_good ω hq_g).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (by positivity)) hL_nn))
  obtain ⟨B_cov_emp, hB_ce_tail, hsub⟩ := hbad_lt_34
  have hbad_le : P.real {ω | R < ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H))
      (flrHuberEstimator γ lam X y ω - f₀)‖} ≤ 3 * δ / 4 :=
    calc P.real {ω | R < ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H))
          (flrHuberEstimator γ lam X y ω - f₀)‖}
        ≤ P.real (B_noise ∪ B_step3 ∪ B_cov_emp) := measureReal_mono hsub (measure_ne_top P _)
      _ ≤ (P.real B_noise + P.real B_step3) + P.real B_cov_emp :=
          (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
      _ ≤ 3 * δ / 4 := by linarith [hB_noise_tail, hB_step3_zero, hB_ce_tail]
  have hc := measureReal_setOf_le_gt (P := P) hnorm_meas R
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 1, Part 2 (existential-constant form, lines 203–206)**:
for every `C_hi > 0`, there exist `C_lo > 0` and `eps > 0` such that for all `2 ≤ n`, `0 < lam`,
`0 < δ < 1` satisfying `2 * (4 * v̌) ^ ((1 + κ̌)⁻¹) ≤ γ`,
`C_lo * ω_n * log (n / δ) ≤ γ ≤ C_hi * n ^ ((1 + κ)⁻¹)`, and
`Γ.effectiveDimension lam / (n * lam) * (log (n / δ)) ^ 2 ≤ eps`, the estimator satisfies
`‖(Γ + lam • 1)^{1/2}(fhat - f₀)‖ ≤ C_lo * ω_n * log (n / δ)` with probability at least `1 - δ`
(and the complement has probability strictly `< δ`). -/
theorem thm_mainflr_part2 {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ} {f₀ : H} {C_A C_B κ v_κ r : ℝ}
    {e : HilbertBasis ℕ ℝ H} {s : ℕ → ℝ} {K : ℝ≥0}
    (hA : IsFLRAssumpA P₀ X₀ C_A)
    (hB : IsFLRAssumpB (centeredCovarianceOperator (P₀.map X₀)) f₀ r C_B)
    (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ) (hE : IsFLRAssumpE P₀ X₀ e s K)
    {C_hi : ℝ} (_hChi : 0 < C_hi) :
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    ∃ C_lo > 0, ∃ eps > 0,
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
        {n : ℕ} {X : Fin n → Ω' → H} {ε y : Fin n → Ω' → ℝ} {lam γ δ : ℝ},
        2 ≤ n → 0 < lam → 0 < δ → δ < 1 →
        IsFLRSample P X ε y f₀ →
        (∀ i : Fin n, P.map (fun ω ↦ (X i ω, ε i ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀))) →
        2 * (4 * flrMomentBound κ v_κ) ^ ((1 + flrCheckKappa κ)⁻¹) ≤ γ →
        C_lo * flrRate Γ n lam γ κ v_κ r * Real.log ((n : ℝ) / δ) ≤ γ →
        γ ≤ C_hi * (n : ℝ) ^ ((1 + κ)⁻¹) →
        Γ.effectiveDimension lam / ((n : ℝ) * lam) * Real.log ((n : ℝ) / δ) ^ 2 ≤ eps →
        1 - δ ≤ P.real {ω | ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H))
            (flrHuberEstimator γ lam X y ω - f₀)‖ ≤
          C_lo * flrRate Γ n lam γ κ v_κ r * Real.log ((n : ℝ) / δ)} ∧
          P.real {ω | C_lo * flrRate Γ n lam γ κ v_κ r * Real.log ((n : ℝ) / δ) <
            ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H))
              (flrHuberEstimator γ lam X y ω - f₀)‖} < δ := by
  intro Γ
  exact ⟨flrMainPart2Upper C_A C_B K κ v_κ C_hi r ‖Γ‖ Γ.operatorTrace (∑' j, s j ^ 2),
    flrMainPart2Upper_pos .., flrMainPart2Eps C_A K ‖Γ‖ Γ.operatorTrace (∑' j, s j ^ 2),
    flrMainPart2Eps_pos .., fun hn hlam hδ₀ hδ₁ hS hmap hγ_min hγ_lo hγ_hi heps ↦
      thm_mainflr_part2_finite hA hB hD hE hS hmap hn hlam hδ₀ hδ₁ hγ_min
        (by simpa only [flrMainPart2Const_def] using hγ_lo) hγ_hi heps⟩

/-- **Unified prediction error and $L^2$ error finite-sample exponential tail bounds**:
from `thm_mainflr_part2_finite` and `norm_cfcSqrt_add_smul_equiv`, with probability at least
`1 - δ`, both `‖Γ^{1/2}(fhat - f₀)‖ ≤ √2 * R` and `‖fhat - f₀‖ ≤ √2 * (R / √lam)`. -/
theorem thm_mainflr_part2_pred_l2 {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ}
    {X : Fin n → Ω → H} {ε y : Fin n → Ω → ℝ} {f₀ : H}
    {C_A C_B κ v_κ C_hi r lam γ δ : ℝ} {e : HilbertBasis ℕ ℝ H} {s : ℕ → ℝ} {K : ℝ≥0}
    (hA : IsFLRAssumpA P₀ X₀ C_A)
    (hB : IsFLRAssumpB (centeredCovarianceOperator (P₀.map X₀)) f₀ r C_B)
    (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ) (hE : IsFLRAssumpE P₀ X₀ e s K)
    (hS : IsFLRSample P X ε y f₀)
    (hmap : ∀ i : Fin n, P.map (fun ω ↦ (X i ω, ε i ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀)))
    (hn : 2 ≤ n) (hlam : 0 < lam) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hγ_min : 2 * (4 * flrMomentBound κ v_κ) ^ ((1 + flrCheckKappa κ)⁻¹) ≤ γ)
    (hγ_lo : flrMainPart2Const C_A C_B K κ v_κ C_hi r
        ‖centeredCovarianceOperator (P₀.map X₀)‖
        (centeredCovarianceOperator (P₀.map X₀)).operatorTrace (∑' j, s j ^ 2) *
      flrRate (centeredCovarianceOperator (P₀.map X₀)) n lam γ κ v_κ r *
        Real.log ((n : ℝ) / δ) ≤ γ)
    (hγ_hi : γ ≤ C_hi * (n : ℝ) ^ ((1 + κ)⁻¹))
    (heps : (centeredCovarianceOperator (P₀.map X₀)).effectiveDimension lam / ((n : ℝ) * lam) *
        Real.log ((n : ℝ) / δ) ^ 2 ≤
      flrMainPart2Eps C_A K ‖centeredCovarianceOperator (P₀.map X₀)‖
        (centeredCovarianceOperator (P₀.map X₀)).operatorTrace (∑' j, s j ^ 2)) :
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    let R := flrMainPart2Upper C_A C_B K κ v_κ C_hi r ‖Γ‖ Γ.operatorTrace (∑' j, s j ^ 2) *
      flrRate Γ n lam γ κ v_κ r * Real.log ((n : ℝ) / δ)
    1 - δ ≤ P.real {ω | ‖CFC.sqrt Γ (flrHuberEstimator γ lam X y ω - f₀)‖ ≤ Real.sqrt 2 * R ∧
        ‖flrHuberEstimator γ lam X y ω - f₀‖ ≤ Real.sqrt 2 * (R / Real.sqrt lam)} ∧
      P.real {ω | Real.sqrt 2 * R < ‖CFC.sqrt Γ (flrHuberEstimator γ lam X y ω - f₀)‖ ∨
        Real.sqrt 2 * (R / Real.sqrt lam) < ‖flrHuberEstimator γ lam X y ω - f₀‖} < δ := by
  intro Γ R
  obtain ⟨h_main, h_bad⟩ := thm_mainflr_part2_finite hA hB hD hE hS hmap hn hlam hδ₀ hδ₁
    hγ_min hγ_lo hγ_hi heps
  have hΓ_nn := centeredCovarianceOperator_nonneg P₀ X₀
  have hsqrt_lam : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have himp (ω : Ω) (hω : ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H))
      (flrHuberEstimator γ lam X y ω - f₀)‖ ≤ R) :
      ‖CFC.sqrt Γ (flrHuberEstimator γ lam X y ω - f₀)‖ ≤ Real.sqrt 2 * R ∧
        ‖flrHuberEstimator γ lam X y ω - f₀‖ ≤ Real.sqrt 2 * (R / Real.sqrt lam) := by
    have hsum : ‖CFC.sqrt Γ (flrHuberEstimator γ lam X y ω - f₀)‖ +
        Real.sqrt lam * ‖flrHuberEstimator γ lam X y ω - f₀‖ ≤ Real.sqrt 2 * R :=
      (norm_cfcSqrt_add_smul_equiv hΓ_nn hlam.le _).1.trans
        (mul_le_mul_of_nonneg_left hω (Real.sqrt_nonneg _))
    have h2 : Real.sqrt lam * ‖flrHuberEstimator γ lam X y ω - f₀‖ ≤ Real.sqrt 2 * R := by
      linarith [norm_nonneg (CFC.sqrt Γ (flrHuberEstimator γ lam X y ω - f₀))]
    exact ⟨by linarith [mul_nonneg hsqrt_lam.le (norm_nonneg (flrHuberEstimator γ lam X y ω - f₀))],
      ((le_div_iff₀' hsqrt_lam).mpr h2).trans_eq (by ring)⟩
  refine ⟨h_main.trans (measureReal_mono himp (measure_ne_top P _)),
    (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans_lt h_bad⟩
  by_contra hle; have := himp ω (not_lt.mp hle); rcases hω with h1 | h2 <;> linarith

/-- Sharp logarithmic separation inequality (`manuscript.tex:125, 212`):
for `2 ≤ n` and `0 < δ ≤ 1 / 2`,
`Real.log (n / δ) ≤ 2 * (Real.log 2)⁻¹ * Real.log n * Real.log (1 / δ)`
(equality holds at `n = 2`, `δ = 1 / 2`). -/
theorem flr_log_div_le_mul_log_inv {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ)
    (hδ_half : δ ≤ 1 / 2) :
    Real.log ((n : ℝ) / δ) ≤ 2 * (Real.log 2)⁻¹ * Real.log (n : ℝ) * Real.log (1 / δ) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogn : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log two_pos hn2
  have hlogd : Real.log 2 ≤ Real.log (1 / δ) :=
    Real.log_le_log two_pos ((le_div_iff₀ hδ₀).mpr (by linarith))
  have h1_d : 1 ≤ (Real.log 2)⁻¹ * Real.log (1 / δ) :=
    (inv_mul_cancel₀ hlog2_pos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left hlogd (inv_nonneg.mpr hlog2_pos.le))
  have h1_n : 1 ≤ (Real.log 2)⁻¹ * Real.log (n : ℝ) :=
    (inv_mul_cancel₀ hlog2_pos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left hlogn (inv_nonneg.mpr hlog2_pos.le))
  have h_eq : Real.log ((n : ℝ) / δ) = Real.log (n : ℝ) + Real.log (1 / δ) := by
    rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h1_d (hlog2_pos.le.trans hlogn),
    mul_le_mul_of_nonneg_right h1_n (hlog2_pos.le.trans hlogd)]

/-- **Separated `log n * log (1 / δ)` form of Theorem 1 Part 2** (`manuscript.tex:125, 212`):
for `2 ≤ n` and `0 < δ ≤ 1 / 2`, `‖(Γ + lam • 1)^{1/2}(fhat - f₀)‖` is bounded by
`2 * (Real.log 2)⁻¹ * flrMainPart2Upper ... * ω_n * Real.log n * Real.log (1 / δ)` with
probability at least `1 - δ`. -/
theorem thm_mainflr_part2_log_inv_delta {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ}
    {X : Fin n → Ω → H} {ε y : Fin n → Ω → ℝ} {f₀ : H}
    {C_A C_B κ v_κ C_hi r lam γ δ : ℝ} {e : HilbertBasis ℕ ℝ H} {s : ℕ → ℝ} {K : ℝ≥0}
    (hA : IsFLRAssumpA P₀ X₀ C_A)
    (hB : IsFLRAssumpB (centeredCovarianceOperator (P₀.map X₀)) f₀ r C_B)
    (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ) (hE : IsFLRAssumpE P₀ X₀ e s K)
    (hS : IsFLRSample P X ε y f₀)
    (hmap : ∀ i : Fin n, P.map (fun ω ↦ (X i ω, ε i ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀)))
    (hn : 2 ≤ n) (hlam : 0 < lam) (hδ₀ : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hγ_min : 2 * (4 * flrMomentBound κ v_κ) ^ ((1 + flrCheckKappa κ)⁻¹) ≤ γ)
    (hγ_lo : flrMainPart2Const C_A C_B K κ v_κ C_hi r
        ‖centeredCovarianceOperator (P₀.map X₀)‖
        (centeredCovarianceOperator (P₀.map X₀)).operatorTrace (∑' j, s j ^ 2) *
      flrRate (centeredCovarianceOperator (P₀.map X₀)) n lam γ κ v_κ r *
        Real.log ((n : ℝ) / δ) ≤ γ)
    (hγ_hi : γ ≤ C_hi * (n : ℝ) ^ ((1 + κ)⁻¹))
    (heps : (centeredCovarianceOperator (P₀.map X₀)).effectiveDimension lam / ((n : ℝ) * lam) *
        Real.log ((n : ℝ) / δ) ^ 2 ≤
      flrMainPart2Eps C_A K ‖centeredCovarianceOperator (P₀.map X₀)‖
        (centeredCovarianceOperator (P₀.map X₀)).operatorTrace (∑' j, s j ^ 2)) :
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    let R_inv := 2 * (Real.log 2)⁻¹ *
      flrMainPart2Upper C_A C_B K κ v_κ C_hi r ‖Γ‖ Γ.operatorTrace (∑' j, s j ^ 2) *
      flrRate Γ n lam γ κ v_κ r * Real.log (n : ℝ) * Real.log (1 / δ)
    1 - δ ≤ P.real {ω | ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H))
        (flrHuberEstimator γ lam X y ω - f₀)‖ ≤ R_inv} ∧
      P.real {ω | R_inv < ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H))
        (flrHuberEstimator γ lam X y ω - f₀)‖} < δ := by
  intro Γ R_inv
  obtain ⟨h_main, h_bad⟩ := thm_mainflr_part2_finite hA hB hD hE hS hmap hn hlam hδ₀
    (by linarith) hγ_min hγ_lo hγ_hi heps
  have hv_pos : 0 < v_κ := ((isFLRAssumpD_def P₀ X₀ ε₀ κ v_κ).mp hD).2.1
  have hγ_pos : 0 < γ := lt_of_lt_of_le (mul_pos two_pos
    (Real.rpow_pos_of_pos (mul_pos (by norm_num) (flrMomentBound_pos hv_pos)) _)) hγ_min
  have hR_le : flrMainPart2Upper C_A C_B K κ v_κ C_hi r ‖Γ‖ Γ.operatorTrace (∑' j, s j ^ 2) *
      flrRate Γ n lam γ κ v_κ r * Real.log ((n : ℝ) / δ) ≤ R_inv :=
    (mul_le_mul_of_nonneg_left (flr_log_div_le_mul_log_inv hn hδ₀ hδ_half)
      (mul_nonneg (flrMainPart2Upper_pos ..).le
        (flrRate_nonneg Γ n lam γ κ v_κ r hlam.le hγ_pos.le hv_pos.le))).trans_eq
      (by dsimp only [R_inv]; ring)
  exact ⟨h_main.trans (measureReal_mono (fun _ hω ↦ hω.trans hR_le) (measure_ne_top P _)),
    (measureReal_mono (fun _ hω ↦ hR_le.trans_lt hω) (measure_ne_top P _)).trans_lt h_bad⟩

/-- **Assumption (C) polynomial effective-dimension form of Theorem 1 Part 2**:
actively uses `IsFLRAssumpC Γ β C_C` (`Γ.effectiveDimension lam ≤ C_C * lam ^ (-β)`) to bound
both the effective-dimension condition and the rate `ω_n` by their `C_C * lam ^ (-β)`
simplifications. -/
theorem thm_mainflr_part2_assumpC_finite {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ}
    {X : Fin n → Ω → H} {ε y : Fin n → Ω → ℝ} {f₀ : H}
    {C_A C_B C_C β κ v_κ C_hi r lam γ δ : ℝ} {e : HilbertBasis ℕ ℝ H}
    {s : ℕ → ℝ} {K : ℝ≥0}
    (hA : IsFLRAssumpA P₀ X₀ C_A)
    (hB : IsFLRAssumpB (centeredCovarianceOperator (P₀.map X₀)) f₀ r C_B)
    (hC : IsFLRAssumpC (centeredCovarianceOperator (P₀.map X₀)) β C_C)
    (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ) (hE : IsFLRAssumpE P₀ X₀ e s K)
    (hS : IsFLRSample P X ε y f₀)
    (hmap : ∀ i : Fin n, P.map (fun ω ↦ (X i ω, ε i ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀)))
    (hn : 2 ≤ n) (hlam : 0 < lam) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hγ_min : 2 * (4 * flrMomentBound κ v_κ) ^ ((1 + flrCheckKappa κ)⁻¹) ≤ γ)
    (hγ_lo : flrMainPart2Const C_A C_B K κ v_κ C_hi r
        ‖centeredCovarianceOperator (P₀.map X₀)‖
        (centeredCovarianceOperator (P₀.map X₀)).operatorTrace (∑' j, s j ^ 2) *
      (Real.sqrt (flrMomentBound κ v_κ * γ ^ (1 - flrCheckKappa κ) *
          (C_C * lam ^ (-β)) / n) +
        lam ^ (flrCheckR r + 1 / 2) + flrMomentBound κ v_κ * γ ^ (-flrCheckKappa κ)) *
      Real.log ((n : ℝ) / δ) ≤ γ)
    (hγ_hi : γ ≤ C_hi * (n : ℝ) ^ ((1 + κ)⁻¹))
    (heps : C_C * lam ^ (-β - 1) / (n : ℝ) * Real.log ((n : ℝ) / δ) ^ 2 ≤
      flrMainPart2Eps C_A K ‖centeredCovarianceOperator (P₀.map X₀)‖
        (centeredCovarianceOperator (P₀.map X₀)).operatorTrace (∑' j, s j ^ 2)) :
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    let ω_n_C := Real.sqrt (flrMomentBound κ v_κ * γ ^ (1 - flrCheckKappa κ) *
        (C_C * lam ^ (-β)) / n) +
      lam ^ (flrCheckR r + 1 / 2) + flrMomentBound κ v_κ * γ ^ (-flrCheckKappa κ)
    let R_C := flrMainPart2Upper C_A C_B K κ v_κ C_hi r ‖Γ‖ Γ.operatorTrace (∑' j, s j ^ 2) *
      ω_n_C * Real.log ((n : ℝ) / δ)
    1 - δ ≤ P.real {ω | ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H))
        (flrHuberEstimator γ lam X y ω - f₀)‖ ≤ R_C} ∧
      P.real {ω | R_C < ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H))
        (flrHuberEstimator γ lam X y ω - f₀)‖} < δ := by
  intro Γ ω_n_C R_C
  have hv_pos : 0 < v_κ := ((isFLRAssumpD_def P₀ X₀ ε₀ κ v_κ).mp hD).2.1
  have hγ_pos : 0 < γ := lt_of_lt_of_le (mul_pos two_pos
    (Real.rpow_pos_of_pos (mul_pos (by norm_num) (flrMomentBound_pos hv_pos)) _)) hγ_min
  have hN_le : Γ.effectiveDimension lam ≤ C_C * lam ^ (-β) :=
    ((isFLRAssumpC_def Γ β C_C).mp hC).2.2.2 lam hlam
  have hω_le : flrRate Γ n lam γ κ v_κ r ≤ ω_n_C := by
    rw [flrRate_def]; dsimp only [ω_n_C]
    have hsqrt : Real.sqrt (flrMomentBound κ v_κ * γ ^ (1 - flrCheckKappa κ) *
          Γ.effectiveDimension lam / n) ≤
        Real.sqrt (flrMomentBound κ v_κ * γ ^ (1 - flrCheckKappa κ) *
          (C_C * lam ^ (-β)) / n) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN_le
        (mul_nonneg (flrMomentBound_nonneg hv_pos.le) (Real.rpow_nonneg hγ_pos.le _)))
        (Nat.cast_nonneg n))
    linarith
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) / δ) := by
    obtain ⟨hhalf, _⟩ := log_part2_bounds hn hδ₀ hδ₁; linarith
  have hγ_lo' : flrMainPart2Const C_A C_B K κ v_κ C_hi r ‖Γ‖ Γ.operatorTrace (∑' j, s j ^ 2) *
      flrRate Γ n lam γ κ v_κ r * Real.log ((n : ℝ) / δ) ≤ γ :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hω_le
      (flrMainPart2Const_pos ..).le) hlog_nn).trans hγ_lo
  have heps' : Γ.effectiveDimension lam / ((n : ℝ) * lam) * Real.log ((n : ℝ) / δ) ^ 2 ≤
      flrMainPart2Eps C_A K ‖Γ‖ Γ.operatorTrace (∑' j, s j ^ 2) := by
    have h_div : Γ.effectiveDimension lam / ((n : ℝ) * lam) ≤ C_C * lam ^ (-β - 1) / (n : ℝ) := by
      rw [show C_C * lam ^ (-β - 1) / (n : ℝ) = (C_C * lam ^ (-β)) / ((n : ℝ) * lam) by
        rw [show (-β - 1 : ℝ) = -β + (-1 : ℝ) by ring, Real.rpow_add hlam, Real.rpow_neg_one]; ring]
      exact div_le_div_of_nonneg_right hN_le (by positivity)
    exact (mul_le_mul_of_nonneg_right h_div (sq_nonneg _)).trans heps
  obtain ⟨h_main, h_bad⟩ := thm_mainflr_part2_finite hA hB hD hE hS hmap hn hlam hδ₀ hδ₁
    hγ_min hγ_lo' hγ_hi heps'
  have hR_le : flrMainPart2Upper C_A C_B K κ v_κ C_hi r ‖Γ‖ Γ.operatorTrace (∑' j, s j ^ 2) *
      flrRate Γ n lam γ κ v_κ r * Real.log ((n : ℝ) / δ) ≤ R_C :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hω_le
      (flrMainPart2Upper_pos ..).le) hlog_nn
  exact ⟨h_main.trans (measureReal_mono (fun _ hω ↦ hω.trans hR_le) (measure_ne_top P _)),
    (measureReal_mono (fun _ hω ↦ hR_le.trans_lt hω) (measure_ne_top P _)).trans_lt h_bad⟩

end MainTheorems

end Papers.arxiv_2409_11053
