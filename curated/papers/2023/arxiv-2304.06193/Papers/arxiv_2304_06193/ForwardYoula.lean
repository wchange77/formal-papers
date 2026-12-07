module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas H. Barbara, Ruigang Wang, Ian R.
   Manchester, "Learning Over Contracting and Lipschitz Closed-Loops for Partially-Observed
   Nonlinear Systems (Extended Version)", arXiv:2304.06193 (v1),
   https://arxiv.org/abs/2304.06193. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06193.ClosedLoopTrajectories
public import Papers.arxiv_2304_06193.ExpConvergence

/-!
# Theorem 1: Forward Nonlinear Youla Parameterization (`arXiv:2304.06193v1`)

This module formalizes **Theorem 1 (`thm:forward`, Section III-C)** and its two-part proof from
the Appendix (`proof.tex` lines 121–179) of `arXiv:2304.06193v1` under standard Lean axioms:
* `clInnovation_and_clYoulaOutput_isBounded`: Under a bounded reference input `r`, the closed-loop
  innovation signal `ỹ` and Youla output `ũ` are bounded (via Lemma 4).
* `youlaClosedLoop_isContractingWithTransients`: Under Assumptions A1–A4 and a contracting Youla
  parameter `𝒬` with Lipschitz maps `f_q, h_q`, `youlaClosedLoopSystem G Kb Q` is contracting
  with transients (`IsContractingWithTransients`, Definition 2) for **all** reference sequences
  `r ∈ ℓ_{2e}^m` (without requiring `IsBoundedSignal r`), using the unbounded block-contraction
  cascade theorems `lem_exp_convergence_right_unbounded` and `lem_exp_convergence_single_unbounded`.
* `youlaClosedLoop_isLipschitzSystem`: Under Assumptions A1–A4 and a Lipschitz Youla parameter `𝒬`,
  `youlaClosedLoopSystem G Kb Q` is Lipschitz with transients (`IsLipschitzSystem`, Definition 3).
* `thm_forward`: **Theorem 1 (`thm:forward`)** combining both guarantees.
-/

public section

namespace Papers.arxiv_2304_06193

/-! ## Boundedness of Closed-Loop Innovations and Youla Outputs under Bounded Reference -/

/-- Along any closed-loop trajectory under a bounded reference `r`, the innovation signal `ỹ` and
the Youla output signal `ũ` are bounded (via exponential decay of `ỹ` and Lemma 4 applied to `𝒬`).
-/
theorem clInnovation_and_clYoulaOutput_isBounded {n m p q : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (Q : YoulaParameter m p q)
    (hA2 : AssumptionA2 G Kb) (hA3 : AssumptionA3 Kb) (hA4 : AssumptionA4 G Kb)
    (hQ_contr : IsContracting Q.toSystem) (hQ_maps : Q.IsLipschitzMaps)
    (x_bar₀ : Euc (n + n + q)) {r : Signal m} (hr : IsBoundedSignal r) :
    IsBoundedSignal (clInnovation G Kb Q x_bar₀ r) ∧
    IsBoundedSignal (clYoulaOutput G Kb Q x_bar₀ r) := by
  obtain ⟨γ_c, β_O, α_O, hγ_c_pos, hβ_O_pos, hα_O₀, hα_O₁, h_innov_single, _⟩ :=
    innovation_exponential_convergence G Kb Q hA2 hA3 hA4
  have hy_bound : IsBoundedSignal (clInnovation G Kb Q x_bar₀ r) := by
    rw [isBoundedSignal_def]
    refine ⟨γ_c * β_O * ‖vecSnd (vecFst x_bar₀)‖ + 1, by positivity, fun t => ?_⟩
    have hpow_le : α_O ^ t ≤ 1 := pow_le_one₀ hα_O₀ (le_of_lt hα_O₁)
    have h1 := h_innov_single x_bar₀ r t
    have h2 : γ_c * β_O * α_O ^ t * ‖vecSnd (vecFst x_bar₀)‖ ≤
        γ_c * β_O * 1 * ‖vecSnd (vecFst x_bar₀)‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (norm_nonneg _)
    linarith
  obtain ⟨hf_q, hh_q⟩ := youlaParameter_toSystem_isLipschitzMaps Q hQ_maps
  have hry_bound : IsBoundedSignal (vecPairSignal r (clInnovation G Kb Q x_bar₀ r)) := by
    obtain ⟨M_r, hMr_pos, hr_le⟩ := (isBoundedSignal_def _).mp hr
    obtain ⟨M_y, hMy_pos, hy_le⟩ := (isBoundedSignal_def _).mp hy_bound
    refine (isBoundedSignal_def _).mpr ⟨M_r + M_y, by positivity, fun t => ?_⟩
    rw [vecPairSignal_apply]
    exact le_trans (norm_vecPair_le_add _ _) (add_le_add (hr_le t) (hy_le t))
  have hq_bound : IsBoundedSignal
      (Q.toSystem.stateTraj (vecSnd x_bar₀)
        (vecPairSignal r (clInnovation G Kb Q x_bar₀ r))) :=
    lem_bounded_states hQ_contr hf_q (vecSnd x_bar₀) hry_bound
  refine ⟨hy_bound, ?_⟩
  obtain ⟨M_q, hMq_pos, hq_le⟩ := (isBoundedSignal_def _).mp hq_bound
  obtain ⟨M_ry, hMry_pos, hry_le⟩ := (isBoundedSignal_def _).mp hry_bound
  obtain ⟨L_hq, hLhq_w⟩ := (isLipschitzMap_def _).mp hh_q
  have hLhq_pos : 0 < L_hq := ((isLipschitzMapWith_def _ _).mp hLhq_w).1
  refine (isBoundedSignal_def _).mpr
    ⟨L_hq * (M_q + M_ry) + ‖Q.toSystem.h 0 0‖ + 1, by positivity, fun t => ?_⟩
  rw [clYoulaOutput_eq_toSystem_outputTraj, System.outputTraj_apply]
  let qt := Q.toSystem.stateTraj (vecSnd x_bar₀)
    (vecPairSignal r (clInnovation G Kb Q x_bar₀ r)) t
  let ryt := vecPairSignal r (clInnovation G Kb Q x_bar₀ r) t
  have h1 := norm_map2_sub_le_add hLhq_w qt 0 ryt 0
  simp only [sub_zero] at h1
  have h2 : ‖Q.toSystem.h qt ryt‖ ≤
      ‖Q.toSystem.h qt ryt - Q.toSystem.h 0 0‖ + ‖Q.toSystem.h 0 0‖ := by
    simpa only [sub_add_cancel] using norm_add_le (Q.toSystem.h qt ryt - Q.toSystem.h 0 0)
      (Q.toSystem.h 0 0)
  nlinarith [hq_le t, hry_le t]

/-! ## Proof of Contraction with Transients (`proof.tex` lines 135–157) -/

/-- **Proof of Contraction in Theorem 1 (`thm:forward`, `proof.tex` lines 135–157)**:
Suppose Assumptions A1–A4 hold and the Youla parameter `𝒬` is contracting with Lipschitz maps
`f_q, h_q`. Then the closed-loop system `youlaClosedLoopSystem G Kb Q` is contracting with
transients (Definition 2) for all reference inputs `r ∈ ℓ_{2e}^m`, with an explicit overshoot
function `β_CL : ℝ^{n+n+q} × ℝ^{n+n+q} → ℝ` depending only on the initial conditions. -/
theorem youlaClosedLoop_isContractingWithTransients {n m p q : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (Q : YoulaParameter m p q)
    (hA1 : AssumptionA1 G Kb) (hA2 : AssumptionA2 G Kb)
    (hA3 : AssumptionA3 Kb) (hA4 : AssumptionA4 G Kb)
    (hQ_contr : IsContracting Q.toSystem) (hQ_maps : Q.IsLipschitzMaps) :
    IsContractingWithTransients (youlaClosedLoopSystem G Kb Q) := by
  rw [assumptionA1_def] at hA1
  obtain ⟨γ_c, β_O, α_O, hγ_c_pos, hβ_O_pos, hα_O₀, hα_O₁, _, h_innov_diff⟩ :=
    innovation_exponential_convergence G Kb Q hA2 hA3 hA4
  obtain ⟨hf_q, hh_q⟩ := youlaParameter_toSystem_isLipschitzMaps Q hQ_maps
  obtain ⟨hf_base, hh_base⟩ := baseClosedLoopSystem_isLipschitzMaps G Kb hA4
  obtain ⟨σ_Q1, σ_Q2, β_Q1, β_Q2, hσ_Q1₀, hσ_Q1₁, hσ_Q2₀, hσ_Q2₁, hβ_Q_nn, hQ_conv⟩ :=
    lem_exp_convergence_right_unbounded hQ_contr hf_q hh_q hα_O₀ hα_O₁
  obtain ⟨σ_B1, _, β_B1, _, hσ_B1₀, hσ_B1₁, _, _, hβ_B_nn, hB_conv⟩ :=
    lem_exp_convergence_single_unbounded hA1.1 hf_base hh_base hσ_Q2₀ hσ_Q2₁
  let α_CL : ℝ := max σ_B1 σ_Q1
  have hα_CL₀ : 0 ≤ α_CL := le_trans hσ_B1₀ (le_max_left _ _)
  have hα_CL₁ : α_CL < 1 := max_lt hσ_B1₁ hσ_Q1₁
  let b_y : Euc (n + n + q) × Euc (n + n + q) → ℝ := fun p =>
    γ_c * (β_O * (‖vecSnd (vecFst p.1)‖ + ‖vecSnd (vecFst p.2)‖)) + 1
  have hb_y_pos : ∀ p, 0 < b_y p := fun p => by dsimp [b_y]; positivity
  let b_u : Euc (n + n + q) × Euc (n + n + q) → ℝ := fun p =>
    β_Q2 (vecSnd p.1, vecSnd p.2) (b_y p) + 1
  have hb_u_pos : ∀ p, 0 < b_u p := fun p => by
    have hnn := (hβ_Q_nn (vecSnd p.1) (vecSnd p.2) (b_y p) (hb_y_pos p)).2
    dsimp [b_u]; linarith
  let β_CL : Euc (n + n + q) × Euc (n + n + q) → ℝ := fun p =>
    β_B1 (vecFst p.1, vecFst p.2) (b_u p) + β_Q1 (vecSnd p.1, vecSnd p.2) (b_y p)
  have hβ_CL_nn : ∀ x_bar₀₁ x_bar₀₂ : Euc (n + n + q), 0 ≤ β_CL (x_bar₀₁, x_bar₀₂) := by
    intro x_bar₀₁ x_bar₀₂
    have h1 := (hβ_B_nn (vecFst x_bar₀₁) (vecFst x_bar₀₂)
      (b_u (x_bar₀₁, x_bar₀₂)) (hb_u_pos _)).1
    have h2 := (hβ_Q_nn (vecSnd x_bar₀₁) (vecSnd x_bar₀₂)
      (b_y (x_bar₀₁, x_bar₀₂)) (hb_y_pos _)).1
    exact add_nonneg h1 h2
  rw [isContractingWithTransients_def]
  refine ⟨α_CL, (isContractingWithTransientsAt_def _ _).mpr
    ⟨hα_CL₀, hα_CL₁, β_CL, hβ_CL_nn, fun r x_bar₀₁ x_bar₀₂ t => ?_⟩⟩
  let p : Euc (n + n + q) × Euc (n + n + q) := (x_bar₀₁, x_bar₀₂)
  have hy_diff : ∀ s : ℕ,
      ‖clInnovation G Kb Q x_bar₀₁ r s - clInnovation G Kb Q x_bar₀₂ r s‖ ≤
        b_y p * α_O ^ s := fun s => by
    calc ‖clInnovation G Kb Q x_bar₀₁ r s - clInnovation G Kb Q x_bar₀₂ r s‖
        ≤ γ_c * (β_O * (‖vecSnd (vecFst x_bar₀₁)‖ + ‖vecSnd (vecFst x_bar₀₂)‖)) * α_O ^ s :=
          h_innov_diff x_bar₀₁ x_bar₀₂ r r s
      _ ≤ b_y p * α_O ^ s :=
          mul_le_mul_of_nonneg_right (by dsimp [b_y, p]; linarith) (pow_nonneg hα_O₀ s)
  have hQ_traj := fun s =>
    hQ_conv r _ _ (b_y p) (hb_y_pos p) hy_diff (vecSnd x_bar₀₁) (vecSnd x_bar₀₂) s
  have hq_diff :
      ‖clYoulaState G Kb Q x_bar₀₁ r t - clYoulaState G Kb Q x_bar₀₂ r t‖ ≤
        β_Q1 (vecSnd p.1, vecSnd p.2) (b_y p) * σ_Q1 ^ t := by
    rw [clYoulaState_eq_toSystem_stateTraj, clYoulaState_eq_toSystem_stateTraj]
    exact (hQ_traj t).1
  have hu_diff : ∀ s : ℕ,
      ‖(r + clYoulaOutput G Kb Q x_bar₀₁ r) s -
        (r + clYoulaOutput G Kb Q x_bar₀₂ r) s‖ ≤ b_u p * σ_Q2 ^ s := fun s => by
    have hsub : (r + clYoulaOutput G Kb Q x_bar₀₁ r) s -
        (r + clYoulaOutput G Kb Q x_bar₀₂ r) s =
        clYoulaOutput G Kb Q x_bar₀₁ r s - clYoulaOutput G Kb Q x_bar₀₂ r s := by
      simp [Pi.add_apply]
    rw [hsub, clYoulaOutput_eq_toSystem_outputTraj, clYoulaOutput_eq_toSystem_outputTraj]
    exact le_trans (hQ_traj s).2
      (mul_le_mul_of_nonneg_right (by dsimp [b_u, p]; linarith) (pow_nonneg hσ_Q2₀ s))
  have hB_traj :=
    hB_conv _ _ (b_u p) (hb_u_pos p) hu_diff (vecFst x_bar₀₁) (vecFst x_bar₀₂) t
  have hs_diff : ‖clBaseState G Kb Q x_bar₀₁ r t - clBaseState G Kb Q x_bar₀₂ r t‖ ≤
      β_B1 (vecFst p.1, vecFst p.2) (b_u p) * σ_B1 ^ t := by
    rw [clBaseState_eq_baseClosedLoop_stateTraj, clBaseState_eq_baseClosedLoop_stateTraj]
    exact hB_traj.1
  let xb₁ := (youlaClosedLoopSystem G Kb Q).stateTraj x_bar₀₁ r t
  let xb₂ := (youlaClosedLoopSystem G Kb Q).stateTraj x_bar₀₂ r t
  have hdecomp : xb₁ - xb₂ =
      vecPair (clBaseState G Kb Q x_bar₀₁ r t - clBaseState G Kb Q x_bar₀₂ r t)
              (clYoulaState G Kb Q x_bar₀₁ r t - clYoulaState G Kb Q x_bar₀₂ r t) := by
    rw [clBaseState_apply, clBaseState_apply, clYoulaState_apply, clYoulaState_apply,
      vecPair_sub, vecPair_vecFst_vecSnd, vecPair_vecFst_vecSnd]
  have hpow_B : σ_B1 ^ t ≤ α_CL ^ t := pow_le_pow_left₀ hσ_B1₀ (le_max_left _ _) t
  have hpow_Q : σ_Q1 ^ t ≤ α_CL ^ t := pow_le_pow_left₀ hσ_Q1₀ (le_max_right _ _) t
  have hβ_B1_nn := (hβ_B_nn (vecFst x_bar₀₁) (vecFst x_bar₀₂) (b_u p) (hb_u_pos p)).1
  have hβ_Q1_nn := (hβ_Q_nn (vecSnd x_bar₀₁) (vecSnd x_bar₀₂) (b_y p) (hb_y_pos p)).1
  calc ‖xb₁ - xb₂‖
      ≤ ‖clBaseState G Kb Q x_bar₀₁ r t - clBaseState G Kb Q x_bar₀₂ r t‖ +
        ‖clYoulaState G Kb Q x_bar₀₁ r t - clYoulaState G Kb Q x_bar₀₂ r t‖ := by
        rw [hdecomp]; exact norm_vecPair_le_add _ _
    _ ≤ β_B1 (vecFst p.1, vecFst p.2) (b_u p) * σ_B1 ^ t +
          β_Q1 (vecSnd p.1, vecSnd p.2) (b_y p) * σ_Q1 ^ t := add_le_add hs_diff hq_diff
    _ ≤ β_B1 (vecFst p.1, vecFst p.2) (b_u p) * α_CL ^ t +
          β_Q1 (vecSnd p.1, vecSnd p.2) (b_y p) * α_CL ^ t :=
        add_le_add (mul_le_mul_of_nonneg_left hpow_B hβ_B1_nn)
          (mul_le_mul_of_nonneg_left hpow_Q hβ_Q1_nn)
    _ = β_CL (x_bar₀₁, x_bar₀₂) * α_CL ^ t := by dsimp [β_CL, p]; ring

/-! ## Proof of Lipschitz with Transients (`proof.tex` lines 159–179) -/

/-- **Proof of Lipschitz in Theorem 1 (`thm:forward`, `proof.tex` lines 159–179)**:
Suppose Assumptions A1–A4 hold and the Youla parameter `𝒬` is Lipschitz. Then the closed-loop
system `youlaClosedLoopSystem G Kb Q` is Lipschitz with transients (Definition 3). -/
theorem youlaClosedLoop_isLipschitzSystem {n m p q : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (Q : YoulaParameter m p q)
    (hA1 : AssumptionA1 G Kb) (hA2 : AssumptionA2 G Kb)
    (hA3 : AssumptionA3 Kb) (hA4 : AssumptionA4 G Kb)
    (hQ_lip : IsLipschitzSystem Q.toSystem) :
    IsLipschitzSystem (youlaClosedLoopSystem G Kb Q) := by
  rw [assumptionA1_def] at hA1
  obtain ⟨γ_c, β_O, α_O, hγ_c_pos, hβ_O_pos, hα_O₀, hα_O₁, h_innov_single, _⟩ :=
    innovation_exponential_convergence G Kb Q hA2 hA3 hA4
  obtain ⟨γ_B, hγ_B_w⟩ := (isLipschitzSystem_def _).mp hA1.2
  obtain ⟨hγ_B_pos, κ₁, hκ₁_nonneg, hB_lip⟩ := (isLipschitzSystemWith_def _ _).mp hγ_B_w
  obtain ⟨γ_Q, hγ_Q_w⟩ := (isLipschitzSystem_def _).mp hQ_lip
  obtain ⟨hγ_Q_pos, κ₂, hκ₂_nonneg, hQ_lip_bound⟩ := (isLipschitzSystemWith_def _ _).mp hγ_Q_w
  let Γ_err : Euc n → ℝ := fun x_tilde₀ =>
    (β_O * ‖x_tilde₀‖) / Real.sqrt (1 - α_O ^ 2)
  have hΓ_nonneg : ∀ x_tilde₀ : Euc n, 0 ≤ Γ_err x_tilde₀ := fun x_tilde₀ => by
    dsimp [Γ_err]; positivity
  have h_innov_trunc : ∀ (x_bar₀ : Euc (n + n + q)) (r : Signal m) (N : ℕ),
      truncNorm (clInnovation G Kb Q x_bar₀ r) N ≤
        γ_c * Γ_err (vecSnd (vecFst x_bar₀)) := fun x_bar₀ r N => by
    have hdecay : ∀ t : ℕ,
        ‖clInnovation G Kb Q x_bar₀ r t‖ ≤
          (γ_c * β_O * ‖vecSnd (vecFst x_bar₀)‖) * α_O ^ t := fun t => by
      calc ‖clInnovation G Kb Q x_bar₀ r t‖
          ≤ γ_c * β_O * α_O ^ t * ‖vecSnd (vecFst x_bar₀)‖ := h_innov_single x_bar₀ r t
        _ = (γ_c * β_O * ‖vecSnd (vecFst x_bar₀)‖) * α_O ^ t := by ring
    calc truncNorm (clInnovation G Kb Q x_bar₀ r) N
        ≤ (γ_c * β_O * ‖vecSnd (vecFst x_bar₀)‖) / Real.sqrt (1 - α_O ^ 2) :=
          truncNorm_le_of_exp_decay (by positivity) hα_O₀ hα_O₁ hdecay N
      _ = γ_c * Γ_err (vecSnd (vecFst x_bar₀)) := by dsimp [Γ_err]; ring
  let γ_bar : ℝ := γ_B + (γ_B + 1) * γ_Q
  let γ_tilde : ℝ := (γ_B + 1) * γ_Q * γ_c
  let κ₃ : Euc (n + n + q) × Euc (n + n + q) → ℝ := fun p =>
    κ₁ (vecFst p.1, vecFst p.2) + (γ_B + 1) * κ₂ (vecSnd p.1, vecSnd p.2)
  let κ₄ : Euc (n + n + q) × Euc (n + n + q) → ℝ := fun p =>
    γ_tilde * (Γ_err (vecSnd (vecFst p.1)) + Γ_err (vecSnd (vecFst p.2))) + κ₃ p
  have hκ₄_nonneg : ∀ x_bar₀₁ x_bar₀₂ : Euc (n + n + q), 0 ≤ κ₄ (x_bar₀₁, x_bar₀₂) := by
    intro x_bar₀₁ x_bar₀₂
    have h1 := hκ₁_nonneg (vecFst x_bar₀₁) (vecFst x_bar₀₂)
    have h2 := hκ₂_nonneg (vecSnd x_bar₀₁) (vecSnd x_bar₀₂)
    have h3 := hΓ_nonneg (vecSnd (vecFst x_bar₀₁))
    have h4 := hΓ_nonneg (vecSnd (vecFst x_bar₀₂))
    dsimp [κ₄, κ₃, γ_tilde]; positivity
  refine (isLipschitzSystem_def _).mpr ⟨γ_bar, (isLipschitzSystemWith_def _ _).mpr
    ⟨by dsimp [γ_bar]; positivity, κ₄, hκ₄_nonneg, fun r₁ r₂ x_bar₀₁ x_bar₀₂ N => ?_⟩⟩
  let u_tilde₁ := clYoulaOutput G Kb Q x_bar₀₁ r₁
  let u_tilde₂ := clYoulaOutput G Kb Q x_bar₀₂ r₂
  let y_tilde₁ := clInnovation G Kb Q x_bar₀₁ r₁
  let y_tilde₂ := clInnovation G Kb Q x_bar₀₂ r₂
  let zb₁ := (baseClosedLoopSystem G Kb).outputTraj (vecFst x_bar₀₁) (r₁ + u_tilde₁)
  let zb₂ := (baseClosedLoopSystem G Kb).outputTraj (vecFst x_bar₀₂) (r₂ + u_tilde₂)
  let z₁ := (youlaClosedLoopSystem G Kb Q).outputTraj x_bar₀₁ r₁
  let z₂ := (youlaClosedLoopSystem G Kb Q).outputTraj x_bar₀₂ r₂
  have hzb_bound : truncNorm (zb₁ - zb₂) N ≤
      γ_B * truncNorm (r₁ - r₂) N + γ_B * truncNorm (u_tilde₁ - u_tilde₂) N +
        κ₁ (vecFst x_bar₀₁, vecFst x_bar₀₂) := by
    have h1 := hB_lip (r₁ + u_tilde₁) (r₂ + u_tilde₂) (vecFst x_bar₀₁) (vecFst x_bar₀₂) N
    have h2 : (r₁ + u_tilde₁) - (r₂ + u_tilde₂) = (r₁ - r₂) + (u_tilde₁ - u_tilde₂) := by
      funext t; simp [Pi.add_apply, Pi.sub_apply]; abel
    have h3 : truncNorm ((r₁ + u_tilde₁) - (r₂ + u_tilde₂)) N ≤
        truncNorm (r₁ - r₂) N + truncNorm (u_tilde₁ - u_tilde₂) N := by
      rw [h2]; exact truncNorm_add_le _ _ N
    calc truncNorm (zb₁ - zb₂) N
        ≤ γ_B * truncNorm ((r₁ + u_tilde₁) - (r₂ + u_tilde₂)) N +
            κ₁ (vecFst x_bar₀₁, vecFst x_bar₀₂) := h1
      _ ≤ γ_B * (truncNorm (r₁ - r₂) N + truncNorm (u_tilde₁ - u_tilde₂) N) +
            κ₁ (vecFst x_bar₀₁, vecFst x_bar₀₂) :=
          add_le_add (mul_le_mul_of_nonneg_left h3 (le_of_lt hγ_B_pos)) le_rfl
      _ = γ_B * truncNorm (r₁ - r₂) N + γ_B * truncNorm (u_tilde₁ - u_tilde₂) N +
            κ₁ (vecFst x_bar₀₁, vecFst x_bar₀₂) := by ring
  have hz_bound : truncNorm (z₁ - z₂) N ≤
      truncNorm (zb₁ - zb₂) N + truncNorm (u_tilde₁ - u_tilde₂) N := by
    have hdecomp : z₁ - z₂ =
        (zb₁ - zb₂) + (fun t => vecPair (0 : Euc n) ((u_tilde₁ - u_tilde₂) t)) := by
      funext t
      dsimp only [z₁, z₂, zb₁, zb₂, u_tilde₁, u_tilde₂, Pi.add_apply, Pi.sub_apply]
      rw [youlaClosedLoop_outputTraj_eq G Kb Q x_bar₀₁ r₁ t,
        youlaClosedLoop_outputTraj_eq G Kb Q x_bar₀₂ r₂ t,
        show vecPair (0 : Euc n)
            (clYoulaOutput G Kb Q x_bar₀₁ r₁ t - clYoulaOutput G Kb Q x_bar₀₂ r₂ t) =
          vecPair 0 (clYoulaOutput G Kb Q x_bar₀₁ r₁ t) -
            vecPair 0 (clYoulaOutput G Kb Q x_bar₀₂ r₂ t) by
          rw [← vecPair_sub, sub_zero]]
      abel
    rw [hdecomp]
    calc truncNorm ((zb₁ - zb₂) + (fun t => vecPair (0 : Euc n) ((u_tilde₁ - u_tilde₂) t))) N
        ≤ truncNorm (zb₁ - zb₂) N +
            truncNorm (fun t => vecPair (0 : Euc n) ((u_tilde₁ - u_tilde₂) t)) N :=
          truncNorm_add_le _ _ N
      _ = truncNorm (zb₁ - zb₂) N + truncNorm (u_tilde₁ - u_tilde₂) N := by
          rw [truncNorm_vecPair_zero_left]
  have hu_bound : truncNorm (u_tilde₁ - u_tilde₂) N ≤
      γ_Q * truncNorm (r₁ - r₂) N + γ_Q * truncNorm (y_tilde₁ - y_tilde₂) N +
        κ₂ (vecSnd x_bar₀₁, vecSnd x_bar₀₂) := by
    have hveceq : u_tilde₁ - u_tilde₂ =
        Q.toSystem.outputTraj (vecSnd x_bar₀₁) (vecPairSignal r₁ y_tilde₁) -
        Q.toSystem.outputTraj (vecSnd x_bar₀₂) (vecPairSignal r₂ y_tilde₂) := by
      funext t
      dsimp only [u_tilde₁, u_tilde₂, y_tilde₁, y_tilde₂, Pi.sub_apply]
      rw [clYoulaOutput_eq_toSystem_outputTraj, clYoulaOutput_eq_toSystem_outputTraj]
    rw [hveceq]
    have h1 := hQ_lip_bound (vecPairSignal r₁ y_tilde₁) (vecPairSignal r₂ y_tilde₂)
      (vecSnd x_bar₀₁) (vecSnd x_bar₀₂) N
    have h2 : vecPairSignal r₁ y_tilde₁ - vecPairSignal r₂ y_tilde₂ =
        vecPairSignal (r₁ - r₂) (y_tilde₁ - y_tilde₂) := by
      funext t
      simp only [Pi.sub_apply, vecPairSignal_apply, vecPair_sub]
    have h3 : truncNorm (vecPairSignal r₁ y_tilde₁ - vecPairSignal r₂ y_tilde₂) N ≤
        truncNorm (r₁ - r₂) N + truncNorm (y_tilde₁ - y_tilde₂) N := by
      rw [h2]; exact truncNorm_vecPairSignal_le_add _ _ N
    calc truncNorm
          (Q.toSystem.outputTraj (vecSnd x_bar₀₁) (vecPairSignal r₁ y_tilde₁) -
           Q.toSystem.outputTraj (vecSnd x_bar₀₂) (vecPairSignal r₂ y_tilde₂)) N
        ≤ γ_Q * truncNorm (vecPairSignal r₁ y_tilde₁ - vecPairSignal r₂ y_tilde₂) N +
            κ₂ (vecSnd x_bar₀₁, vecSnd x_bar₀₂) := h1
      _ ≤ γ_Q * (truncNorm (r₁ - r₂) N + truncNorm (y_tilde₁ - y_tilde₂) N) +
            κ₂ (vecSnd x_bar₀₁, vecSnd x_bar₀₂) :=
          add_le_add (mul_le_mul_of_nonneg_left h3 (le_of_lt hγ_Q_pos)) le_rfl
      _ = γ_Q * truncNorm (r₁ - r₂) N + γ_Q * truncNorm (y_tilde₁ - y_tilde₂) N +
            κ₂ (vecSnd x_bar₀₁, vecSnd x_bar₀₂) := by ring
  have hy_bound : truncNorm (y_tilde₁ - y_tilde₂) N ≤
      γ_c * (Γ_err (vecSnd (vecFst x_bar₀₁)) + Γ_err (vecSnd (vecFst x_bar₀₂))) := by
    have htri : truncNorm (y_tilde₁ - y_tilde₂) N ≤
        truncNorm y_tilde₁ N + truncNorm y_tilde₂ N := by
      have h1 := truncNorm_sub_triangle y_tilde₁ 0 y_tilde₂ N
      rw [sub_zero, zero_sub, truncNorm_neg] at h1
      exact h1
    calc truncNorm (y_tilde₁ - y_tilde₂) N
        ≤ truncNorm y_tilde₁ N + truncNorm y_tilde₂ N := htri
      _ ≤ γ_c * Γ_err (vecSnd (vecFst x_bar₀₁)) + γ_c * Γ_err (vecSnd (vecFst x_bar₀₂)) :=
          add_le_add (h_innov_trunc x_bar₀₁ r₁ N) (h_innov_trunc x_bar₀₂ r₂ N)
      _ = γ_c * (Γ_err (vecSnd (vecFst x_bar₀₁)) + Γ_err (vecSnd (vecFst x_bar₀₂))) := by ring
  change truncNorm (z₁ - z₂) N ≤ γ_bar * truncNorm (r₁ - r₂) N + κ₄ (x_bar₀₁, x_bar₀₂)
  have hu_scaled : (γ_B + 1) * truncNorm (u_tilde₁ - u_tilde₂) N ≤
      (γ_B + 1) * (γ_Q * truncNorm (r₁ - r₂) N + γ_Q * truncNorm (y_tilde₁ - y_tilde₂) N +
        κ₂ (vecSnd x_bar₀₁, vecSnd x_bar₀₂)) :=
    mul_le_mul_of_nonneg_left hu_bound (by linarith)
  have hy_scaled : (γ_B + 1) * γ_Q * truncNorm (y_tilde₁ - y_tilde₂) N ≤
      (γ_B + 1) * γ_Q *
        (γ_c * (Γ_err (vecSnd (vecFst x_bar₀₁)) + Γ_err (vecSnd (vecFst x_bar₀₂)))) :=
    mul_le_mul_of_nonneg_left hy_bound (by positivity)
  dsimp [γ_bar, κ₄, κ₃, γ_tilde]
  linarith

/-! ## Main Statement of Theorem 1 (`thm:forward`, Section III-C) -/

/-- **Theorem 1 (`thm:forward`, Section III-C)**:
Suppose that Assumptions A1 to A4 hold and the Youla parameter `𝒬` is contracting and Lipschitz
(with Lipschitz continuous maps `f_q, h_q`). Then the closed-loop system `𝒢_CL` of `𝒢` in
`eqn:system-G` and `𝒦_𝒬` in `eqn:base-ctrl`–`eqn:youla-param` is contracting *with transients*
and the map `r ↦ z` is Lipschitz. -/
theorem thm_forward {n m p q : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (Q : YoulaParameter m p q)
    (hA1 : AssumptionA1 G Kb) (hA2 : AssumptionA2 G Kb)
    (hA3 : AssumptionA3 Kb) (hA4 : AssumptionA4 G Kb)
    (hQ_contr : IsContracting Q.toSystem) (hQ_lip : IsLipschitzSystem Q.toSystem)
    (hQ_maps : Q.IsLipschitzMaps) :
    IsContractingWithTransients (youlaClosedLoopSystem G Kb Q) ∧
    IsLipschitzSystem (youlaClosedLoopSystem G Kb Q) :=
  ⟨youlaClosedLoop_isContractingWithTransients G Kb Q hA1 hA2 hA3 hA4 hQ_contr hQ_maps,
   youlaClosedLoop_isLipschitzSystem G Kb Q hA1 hA2 hA3 hA4 hQ_lip⟩

/-! ## Remark 1 (`main.tex` lines 286–288): State Boundedness under Bounded Disturbances -/

private theorem observerSystem_f_isLipschitz {n m p : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (hA4 : AssumptionA4 G Kb) :
    IsLipschitzMap (fun xuy : Euc n × Euc (m + p) => Kb.observerSystem.f xuy.1 xuy.2) := by
  obtain ⟨L_fo, hLfo_w⟩ := (isLipschitzMap_def _).mp ((assumptionA4_def _ _).mp hA4).2.2.1
  obtain ⟨hLfo_p, hLfo⟩ := (isLipschitzMapWith_def _ _).mp hLfo_w
  refine (isLipschitzMap_def _).mpr ⟨L_fo, (isLipschitzMapWith_def _ _).mpr ⟨hLfo_p, ?_⟩⟩
  intro a b
  rw [BaseController.observerSystem_f, BaseController.observerSystem_f]
  have h1 := hLfo (a.1, vecFst a.2, vecSnd a.2) (b.1, vecFst b.2, vecSnd b.2)
  have hnorm : ‖((a.1, vecFst a.2, vecSnd a.2) : Euc n × Euc m × Euc p) -
      (b.1, vecFst b.2, vecSnd b.2)‖ ≤ ‖a - b‖ := by
    change max ‖a.1 - b.1‖ (max ‖vecFst a.2 - vecFst b.2‖ ‖vecSnd a.2 - vecSnd b.2‖) ≤
      max ‖a.1 - b.1‖ ‖a.2 - b.2‖
    refine max_le_max_left _ (max_le ?_ ?_)
    · rw [← vecFst_sub]; exact norm_vecFst_le _
    · rw [← vecSnd_sub]; exact norm_vecSnd_le _
  exact le_trans h1 (mul_le_mul_of_nonneg_left hnorm hLfo_p.le)

/-- **Remark 1 (`main.tex` lines 286–288)**:
Even under non-zero additive process and measurement disturbances `d_x, d_y`, if the reference `r`
and disturbances `d_x, d_y` are bounded, then under Assumptions A1–A4 and a contracting Youla
parameter `𝒬` with Lipschitz maps `f_q, h_q`, the state trajectory `(x_t, x̂_t, q_t)` of the
disturbed Youla closed-loop system `youlaDisturbedClosedLoopSystem G Kb Q` remains uniformly
bounded for all `t ∈ ℕ` (even though contraction is no longer guaranteed, as shown in Example 1).
-/
theorem youlaDisturbedClosedLoop_states_bounded {n m p q : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (Q : YoulaParameter m p q)
    (hA1 : AssumptionA1 G Kb) (hA2 : AssumptionA2 G Kb)
    (hA3 : AssumptionA3 Kb) (hA4 : AssumptionA4 G Kb)
    (hQ_contr : IsContracting Q.toSystem) (hQ_maps : Q.IsLipschitzMaps)
    (s₀ : Euc (n + n + q))
    {r : Signal m} {d_x : Signal n} {d_y : Signal p}
    (hr : IsBoundedSignal r) (hdx : IsBoundedSignal d_x) (hdy : IsBoundedSignal d_y) :
    IsBoundedSignal
      ((youlaDisturbedClosedLoopSystem G Kb Q).stateTraj s₀ (vecTripleSignal r d_x d_y)) := by
  obtain ⟨M_r, hMr_p, hr_le⟩ := (isBoundedSignal_def _).mp hr
  obtain ⟨M_dx, hMdx_p, hdx_le⟩ := (isBoundedSignal_def _).mp hdx
  obtain ⟨M_dy, hMdy_p, hdy_le⟩ := (isBoundedSignal_def _).mp hdy
  obtain ⟨hf_q, hh_q⟩ := youlaParameter_toSystem_isLipschitzMaps Q hQ_maps
  obtain ⟨hf_base, _⟩ := baseClosedLoopSystem_isLipschitzMaps G Kb hA4
  have hf_obs := observerSystem_f_isLipschitz G Kb hA4
  obtain ⟨L_c, hLc_w⟩ := (isLipschitzMap_def _).mp ((assumptionA4_def _ _).mp hA4).2.1
  obtain ⟨hLc_p, hLc⟩ := (isLipschitzMapWith_def _ _).mp hLc_w
  obtain ⟨L_fo, hLfo_w⟩ := (isLipschitzMap_def _).mp ((assumptionA4_def _ _).mp hA4).2.2.1
  obtain ⟨hLfo_p, hLfo⟩ := (isLipschitzMapWith_def _ _).mp hLfo_w
  obtain ⟨L_hq, hLhq_w⟩ := (isLipschitzMap_def _).mp hh_q
  have hLhq_p : 0 < L_hq := ((isLipschitzMapWith_def _ _).mp hLhq_w).1
  let w : Signal (m + n + p) := vecTripleSignal r d_x d_y
  let st : Signal (n + n + q) := (youlaDisturbedClosedLoopSystem G Kb Q).stateTraj s₀ w
  let x : Signal n := fun t => vecFst (vecFst (st t))
  let x_hat : Signal n := fun t => vecSnd (vecFst (st t))
  let q_st : Signal q := fun t => vecSnd (st t)
  let y_tilde : Signal p := fun t => G.c (x t) + d_y t - G.c (x_hat t)
  let u_tilde : Signal m := fun t => Q.h_q (q_st t) (r t) (y_tilde t)
  let u_bar : Signal m := fun t => Kb.k (x_hat t) + u_tilde t + r t
  have hx_succ (t : ℕ) : x (t + 1) = G.f (x t) (u_bar t) + d_x t := by
    dsimp only [x, x_hat, q_st, y_tilde, u_tilde, u_bar, st]
    rw [System.stateTraj_succ, youlaDisturbedClosedLoopSystem_f]
    simp [w]
  have hxhat_succ (t : ℕ) : x_hat (t + 1) = Kb.f_o (x_hat t) (u_bar t) (G.c (x t) + d_y t) := by
    dsimp only [x, x_hat, q_st, y_tilde, u_tilde, u_bar, st]
    rw [System.stateTraj_succ, youlaDisturbedClosedLoopSystem_f]
    simp [w]
  have hq_succ (t : ℕ) : q_st (t + 1) = Q.f_q (q_st t) (r t) (y_tilde t) := by
    dsimp only [x, x_hat, q_st, y_tilde, st]
    rw [System.stateTraj_succ, youlaDisturbedClosedLoopSystem_f]
    simp [w]
  -- Step 1: Observer error `x - x_hat` is bounded via `lem_perturbed_bounded_diff` on `Kb.observer`
  let u₁_obs : Signal (m + p) := fun t => vecPair (u_bar t) (G.c (x t))
  let u₂_obs : Signal (m + p) := fun t => vecPair (u_bar t) (G.c (x t) + d_y t)
  have hxhat_traj (t : ℕ) :
      Kb.observerSystem.stateTraj (vecSnd (vecFst s₀)) u₂_obs t = x_hat t := by
    induction t with
    | zero => simp [x_hat, st]
    | succ t ih =>
      rw [System.stateTraj_succ, ih, BaseController.observerSystem_f, hxhat_succ]
      simp [u₂_obs]
  have herr_bdd : IsBoundedSignal (x - x_hat) := by
    have hdiff := lem_perturbed_bounded_diff ((assumptionA3_def _).mp hA3).1 hf_obs
      x (vecSnd (vecFst s₀)) u₁_obs u₂_obs hMdx_p.le hMdy_p.le
      (fun t => by
        rw [hx_succ t, BaseController.observerSystem_f]
        simp only [u₁_obs, vecFst_vecPair, vecSnd_vecPair,
          ← ((assumptionA2_def _ _).mp hA2) (x t) (u_bar t), add_sub_cancel_left]
        exact hdx_le t)
      (fun t => by
        dsimp only [u₁_obs, u₂_obs]
        rw [norm_vecPair_sub_same_left, show G.c (x t) - (G.c (x t) + d_y t) = -d_y t by abel,
          norm_neg]
        exact hdy_le t)
    rwa [show x - Kb.observerSystem.stateTraj (vecSnd (vecFst s₀)) u₂_obs = x - x_hat from by
      funext t; simp [hxhat_traj t]] at hdiff
  obtain ⟨M_err, hMerr_p, herr_le⟩ := (isBoundedSignal_def _).mp herr_bdd
  -- Step 2: Innovation `y_tilde`, Youla state `q_st`, and Youla output `u_tilde` are bounded
  have hyt_le (t : ℕ) : ‖y_tilde t‖ ≤ L_c * M_err + M_dy := by
    have h1 : y_tilde t = (G.c (x t) - G.c (x_hat t)) + d_y t := by dsimp [y_tilde]; abel
    rw [h1]
    have h2 : ‖G.c (x t) - G.c (x_hat t)‖ ≤ L_c * M_err :=
      le_trans (hLc (x t) (x_hat t)) (mul_le_mul_of_nonneg_left (herr_le t) hLc_p.le)
    linarith [norm_add_le (G.c (x t) - G.c (x_hat t)) (d_y t), hdy_le t]
  have hry_bdd : IsBoundedSignal (vecPairSignal r y_tilde) := by
    refine (isBoundedSignal_def _).mpr ⟨M_r + (L_c * M_err + M_dy), by positivity, fun t => ?_⟩
    rw [vecPairSignal_apply]
    exact le_trans (norm_vecPair_le_add _ _) (add_le_add (hr_le t) (hyt_le t))
  have hq_traj (t : ℕ) :
      Q.toSystem.stateTraj (vecSnd s₀) (vecPairSignal r y_tilde) t = q_st t := by
    induction t with
    | zero => simp [q_st, st]
    | succ t ih =>
      rw [System.stateTraj_succ, ih, YoulaParameter.toSystem_f, hq_succ]
      simp
  have hq_bdd : IsBoundedSignal q_st := by
    have h := lem_bounded_states hQ_contr hf_q (vecSnd s₀) hry_bdd
    rwa [show Q.toSystem.stateTraj (vecSnd s₀) (vecPairSignal r y_tilde) = q_st from by
      funext t; exact hq_traj t] at h
  obtain ⟨M_q, hMq_p, hq_le⟩ := (isBoundedSignal_def _).mp hq_bdd
  obtain ⟨M_ry, hMry_p, hry_le⟩ := (isBoundedSignal_def _).mp hry_bdd
  have hut_bdd : IsBoundedSignal u_tilde := by
    refine (isBoundedSignal_def _).mpr
      ⟨L_hq * (M_q + M_ry) + ‖Q.toSystem.h 0 0‖ + 1, by positivity, fun t => ?_⟩
    have h1 := norm_map2_sub_le_add hLhq_w (q_st t) 0 (vecPair (r t) (y_tilde t)) 0
    simp only [sub_zero] at h1
    have hut_eq : u_tilde t = Q.toSystem.h (q_st t) (vecPair (r t) (y_tilde t)) := by
      simp [u_tilde]
    have h2 : ‖u_tilde t‖ ≤ ‖Q.toSystem.h (q_st t) (vecPair (r t) (y_tilde t)) - Q.toSystem.h 0 0‖ +
        ‖Q.toSystem.h 0 0‖ := by
      rw [hut_eq]
      simpa only [sub_add_cancel] using norm_add_le
        (Q.toSystem.h (q_st t) (vecPair (r t) (y_tilde t)) - Q.toSystem.h 0 0) (Q.toSystem.h 0 0)
    have h3 : ‖vecPair (r t) (y_tilde t)‖ ≤ M_ry := by
      simpa [vecPairSignal_apply] using hry_le t
    nlinarith [hq_le t, h3]
  obtain ⟨M_ut, hMut_p, hut_le⟩ := (isBoundedSignal_def _).mp hut_bdd
  -- Step 3: Base state `s_err = (x, x - x_hat)` is bounded via `baseClosedLoopSystem`
  let s_err : Signal (n + n) := fun t => vecPair (x t) (x t - x_hat t)
  let u_eff : Signal m := fun t => r t + u_tilde t
  have hueff_bdd : IsBoundedSignal u_eff := by
    refine (isBoundedSignal_def _).mpr ⟨M_r + M_ut, by positivity, fun t => ?_⟩
    exact le_trans (norm_add_le (r t) (u_tilde t)) (add_le_add (hr_le t) (hut_le t))
  have hbase_diff_bdd :
      IsBoundedSignal (s_err - (baseClosedLoopSystem G Kb).stateTraj (s_err 0) u_eff) := by
    refine lem_perturbed_bounded_diff ((assumptionA1_def _ _).mp hA1).1 hf_base
      s_err (s_err 0) u_eff u_eff (by positivity : 0 ≤ 2 * M_dx + L_fo * M_dy) le_rfl
      (fun t => ?_) (fun t => by simp)
    have hub_eq : Kb.k (x_hat t) + u_eff t = u_bar t := by dsimp [u_eff, u_bar]; abel
    have hbase_f : (baseClosedLoopSystem G Kb).f (s_err t) (u_eff t) =
        vecPair (G.f (x t) (u_bar t))
          (G.f (x t) (u_bar t) - Kb.f_o (x_hat t) (u_bar t) (G.c (x t))) := by
      rw [baseClosedLoopSystem_f]
      simp only [s_err, vecFst_vecPair, vecSnd_vecPair, sub_sub_cancel, hub_eq]
    have hdiff_eq : s_err (t + 1) - (baseClosedLoopSystem G Kb).f (s_err t) (u_eff t) =
        vecPair (d_x t)
          (d_x t - (Kb.f_o (x_hat t) (u_bar t) (G.c (x t) + d_y t) -
            Kb.f_o (x_hat t) (u_bar t) (G.c (x t)))) := by
      rw [hbase_f]
      dsimp only [s_err]
      rw [← vecPair_sub, hx_succ t, hxhat_succ t]
      congr 1 <;> abel
    rw [hdiff_eq]
    have hfo_dy : ‖Kb.f_o (x_hat t) (u_bar t) (G.c (x t) + d_y t) -
        Kb.f_o (x_hat t) (u_bar t) (G.c (x t))‖ ≤ L_fo * M_dy := by
      have h1 := hLfo (x_hat t, u_bar t, G.c (x t) + d_y t) (x_hat t, u_bar t, G.c (x t))
      have hnorm : ‖((x_hat t, u_bar t, G.c (x t) + d_y t) : Euc n × Euc m × Euc p) -
          (x_hat t, u_bar t, G.c (x t))‖ = ‖d_y t‖ := by
        change max ‖x_hat t - x_hat t‖
          (max ‖u_bar t - u_bar t‖ ‖(G.c (x t) + d_y t) - G.c (x t)‖) = ‖d_y t‖
        simp
      rw [hnorm] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left (hdy_le t) hLfo_p.le)
    refine le_trans (norm_vecPair_le_add _ _) ?_
    have h2 := norm_sub_le (d_x t)
      (Kb.f_o (x_hat t) (u_bar t) (G.c (x t) + d_y t) - Kb.f_o (x_hat t) (u_bar t) (G.c (x t)))
    linarith [hdx_le t]
  have hbase_nom_bdd :
      IsBoundedSignal ((baseClosedLoopSystem G Kb).stateTraj (s_err 0) u_eff) :=
    lem_bounded_states ((assumptionA1_def _ _).mp hA1).1 hf_base (s_err 0) hueff_bdd
  obtain ⟨M_bd, hMbd_p, hbd_le⟩ := (isBoundedSignal_def _).mp hbase_diff_bdd
  obtain ⟨M_bn, hMbn_p, hbn_le⟩ := (isBoundedSignal_def _).mp hbase_nom_bdd
  -- Step 4: Combine bounds on `x`, `x_hat = x - (x - x_hat)`, and `q_st`
  refine (isBoundedSignal_def _).mpr
    ⟨2 * (M_bd + M_bn) + M_err + M_q, by positivity, fun t => ?_⟩
  change ‖st t‖ ≤ _
  have hserr_t : ‖s_err t‖ ≤ M_bd + M_bn := by
    have h1 : s_err t = (s_err - (baseClosedLoopSystem G Kb).stateTraj (s_err 0) u_eff) t +
        (baseClosedLoopSystem G Kb).stateTraj (s_err 0) u_eff t := by simp
    rw [h1]
    exact le_trans (norm_add_le _ _) (add_le_add (hbd_le t) (hbn_le t))
  have hx_t : ‖x t‖ ≤ M_bd + M_bn := by
    have : x t = vecFst (s_err t) := by simp [s_err]
    rw [this]; exact le_trans (norm_vecFst_le _) hserr_t
  have hxhat_t : ‖x_hat t‖ ≤ M_bd + M_bn + M_err := by
    have : x_hat t = x t - (x - x_hat) t := by simp
    rw [this]
    exact le_trans (norm_sub_le _ _) (add_le_add hx_t (herr_le t))
  have hst_decomp : st t = vecPair (vecPair (x t) (x_hat t)) (q_st t) := by
    simp [x, x_hat, q_st]
  rw [hst_decomp]
  have h1 := norm_vecPair_le_add (vecPair (x t) (x_hat t)) (q_st t)
  have h2 := norm_vecPair_le_add (x t) (x_hat t)
  linarith [hq_le t]

end Papers.arxiv_2304_06193
