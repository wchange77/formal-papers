module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jindi Zhong, Ziyuan Guo, Hongxia Wang,
   Huanshui Zhang, "An Efficient Algorithm for Learning-Based Visual Localization",
   arXiv:2511.04232, https://arxiv.org/abs/2511.04232v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04232.AlgorithmEquivalence
public import Papers.arxiv_2511_04232.CurvatureAndCoercivity
public import Papers.arxiv_2511_04232.Defs
public import Papers.arxiv_2511_04232.StochasticTrajectory

import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Diag-OCP Non-Asymptotic Convergence Guarantees

Formalizes the non-asymptotic convergence theorems for Diag-OCP in Section 4.3 and Appendix A.7
of *An Efficient Algorithm for Learning-Based Visual Localization* (`arXiv:2511.04232v1`) inside
`Papers.arxiv_2511_04232` under standard Lean axioms, building on `Defs`, `AlgorithmEquivalence`,
`CurvatureAndCoercivity`, and `StochasticTrajectory`.

## Main declarations

- **Unfolding equations & coefficient comparison**:
  `diagOcpBoundedResidual_def`, `diagOcpErrorCoeff_def`, `diagOcpNoiseCoeff_def`,
  `diagOcpErrorCoeff_benchmark_lt`.
- **Non-asymptotic convergence theorems**:
  `diagOcp_pathwise_grad_sum_le`, `diagOcp_bounded_grad_telescoping_bound`,
  `diagOcp_min_grad_norm_sq_neighborhood_bound`, `diagOcp_min_grad_norm_sq_inv_T_rate`.
-/

public section

namespace Papers.arxiv_2511_04232

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

section ConvergenceTheorems

variable {d : ℕ}

/-! ### Unfolding equations and coefficient bounds -/

/-- Defining equation for `diagOcpBoundedResidual`. -/
theorem diagOcpBoundedResidual_def (L μ α β₁ H_grad H_g σ_g : ℝ) (T : ℕ) :
    diagOcpBoundedResidual L μ α β₁ H_grad H_g σ_g T =
      let ρ := 1 - α * μ
      let c1 := (β₁ / (1 - β₁)) * H_grad * (2 * μ⁻¹) * (H_g / (1 - β₁))
      let c2 := (1 - β₁)⁻¹ * (2 * σ_g * H_grad / μ)
      let c3 := (1 - β₁)⁻¹ ^ 2 * L * (β₁ / (1 - β₁)) * μ⁻¹ ^ 2 * H_g * H_grad
      let c4 := L * ((1 / ((1 - β₁) ^ 2 * μ)) ^ 2 + (β₁ / ((1 - β₁) ^ 2 * μ)) ^ 2) * H_g ^ 2
      (T : ℝ) * (c2 + 4 * c3 + 4 * c4) + (c1 * (1 - ρ)⁻¹ + c1 * (T : ℝ)) := rfl

/-- Defining equation for `diagOcpErrorCoeff`. -/
theorem diagOcpErrorCoeff_def (L μ β₁ : ℝ) :
    diagOcpErrorCoeff L μ β₁ =
      let cz := β₁ / ((1 - β₁) * μ)
      let c3 := (L * β₁) / ((1 - β₁) ^ 2 * μ ^ 2)
      cz + c3 / 2 +
        (4 / (1 - β₁)) * (L / ((1 - β₁) ^ 2 * μ ^ 2) + cz + 4 * L * cz ^ 2 + c3 / 2) := rfl

/-- Defining equation for `diagOcpNoiseCoeff`. -/
theorem diagOcpNoiseCoeff_def (L μ G_d α β₁ : ℝ) :
    diagOcpNoiseCoeff L μ G_d α β₁ =
      let cz := β₁ / ((1 - β₁) * μ)
      let c3 := (L * β₁) / ((1 - β₁) ^ 2 * μ ^ 2)
      let γ := (α * μ) / G_d
      1 / ((1 - β₁) ^ 2 * μ ^ 2 * γ) + L / (4 * (1 - β₁) ^ 2 * μ ^ 2) +
        (4 / (1 - β₁)) * (L / ((1 - β₁) ^ 2 * μ ^ 2) + cz + 4 * L * cz ^ 2 + c3 / 2) := rfl

/-- Numerical sanity verification of curvature-momentum dominance on the concrete `Fin 2` regime
`L = 1, μ = 32, G_d = 32, α = 1 / 64, β₁ = 1 / 1000`. -/
theorem diagOcpErrorCoeff_benchmark_lt :
    diagOcpErrorCoeff 1 32 (1 / 1000) < (3 / 4 : ℝ) * (((1 / 64 : ℝ) * 32) / 32) := by
  rw [diagOcpErrorCoeff_def]; norm_num

/-! ### Private algebraic, measurability, and per-step descent helpers -/

private lemma step_size_le_inv_Gd [NeZero d] {Ω : Type*} [Nonempty Ω] {μ G_d α : ℝ}
    (hG : 0 < G_d) (hα_le : α ≤ μ / (2 * G_d ^ 2))
    {H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hH_lo : ∀ j ω, 1 ≤ j → (H j ω - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hH_hi : ∀ j ω, 1 ≤ j → (G_d • (1 : Matrix (Fin d) (Fin d) ℝ) - H j ω).PosSemidef) :
    α ≤ 1 / G_d := by
  have h0 : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  have ω₀ : Ω := Classical.arbitrary Ω
  have h1 := (hH_lo 1 ω₀ le_rfl).diag_nonneg (i := h0)
  have h2 := (hH_hi 1 ω₀ le_rfl).diag_nonneg (i := h0)
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one] at h1 h2
  have hμG : μ ≤ G_d := by linarith
  calc
    α ≤ μ / (2 * G_d ^ 2) := hα_le
    _ ≤ G_d / (2 * G_d ^ 2) := by gcongr
    _ = 1 / (2 * G_d) := by field_simp [hG.ne']
    _ ≤ 1 / G_d := by gcongr; linarith

private lemma diagOcpGamma_smul_sub_norm_le {μ G_d α : ℝ} (hμ : 0 < μ) (hG : 0 < G_d)
    (hα₀ : 0 < α) (hαG : α ≤ 1 / G_d) {D_hat_prev D_hat_curr : Matrix (Fin d) (Fin d) ℝ}
    (hlo_p : (D_hat_prev - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hhi_p : (G_d • (1 : Matrix (Fin d) (Fin d) ℝ) - D_hat_prev).PosSemidef)
    (hlo_c : (D_hat_curr - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hhi_c : (G_d • (1 : Matrix (Fin d) (Fin d) ℝ) - D_hat_curr).PosSemidef)
    {β₁ : ℝ} (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) {k : ℕ} (hk : 1 ≤ k) :
    ‖diagOcpGamma (α • 1) D_hat_prev (k - 1) -
        ((1 - β₁ ^ (k - 1)) / (1 - β₁ ^ k)) • diagOcpGamma (α • 1) D_hat_curr k‖ ≤
      2 * μ⁻¹ := by
  have h1m_k1 : 0 ≤ 1 - β₁ ^ (k - 1) := sub_nonneg.mpr (pow_le_one₀ hβ₁₀ hβ₁₁.le)
  have h1m_k : 0 < 1 - β₁ ^ k := one_sub_pow_pos hβ₁₀ hβ₁₁ hk
  have hratio_le : (1 - β₁ ^ (k - 1)) / (1 - β₁ ^ k) ≤ 1 := by
    rw [div_le_one h1m_k]
    have hpow : β₁ ^ k ≤ β₁ ^ (k - 1) := by
      rw [show k = (k - 1) + 1 by omega, pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hβ₁₀ _) hβ₁₁.le
    linarith
  have hGp := norm_diagOcpGamma_smul_le hμ hG hα₀ hαG hlo_p hhi_p (k - 1)
  have hGc := norm_diagOcpGamma_smul_le hμ hG hα₀ hαG hlo_c hhi_c k
  have hsm : ‖((1 - β₁ ^ (k - 1)) / (1 - β₁ ^ k)) • diagOcpGamma (α • 1) D_hat_curr k‖ =
      ((1 - β₁ ^ (k - 1)) / (1 - β₁ ^ k)) * ‖diagOcpGamma (α • 1) D_hat_curr k‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg h1m_k1 h1m_k.le)]
  calc
    ‖diagOcpGamma (α • 1) D_hat_prev (k - 1) -
        ((1 - β₁ ^ (k - 1)) / (1 - β₁ ^ k)) • diagOcpGamma (α • 1) D_hat_curr k‖
      ≤ ‖diagOcpGamma (α • 1) D_hat_prev (k - 1)‖ +
          ((1 - β₁ ^ (k - 1)) / (1 - β₁ ^ k)) * ‖diagOcpGamma (α • 1) D_hat_curr k‖ := by
        rw [← hsm]; exact norm_sub_le _ _
    _ ≤ μ⁻¹ + 1 * μ⁻¹ := add_le_add hGp (mul_le_mul hratio_le hGc (norm_nonneg _) zero_le_one)
    _ = 2 * μ⁻¹ := by ring

private lemma min_le_avg_finset {T : ℕ} (hT : 1 ≤ T) (a : ℕ → ℝ) :
    (T : ℝ) * (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT) a ≤
      ∑ k ∈ Finset.Icc 1 T, a k := by
  have h1 : ∑ _k ∈ Finset.Icc 1 T, (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT) a ≤
      ∑ k ∈ Finset.Icc 1 T, a k :=
    Finset.sum_le_sum fun k hk ↦ Finset.inf'_le a hk
  rwa [Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul] at h1

private lemma tel_sum_Icc {T : ℕ} (hT : 1 ≤ T) (u : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 T, (u k - u (k + 1)) = u 1 - u (T + 1) := by
  induction T with
  | zero => omega
  | succ T' ih =>
    rcases eq_or_lt_of_le (Nat.zero_le T') with rfl | hpos
    · simp
    · have hIcc : Finset.Icc 1 (T' + 1) = insert (T' + 1) (Finset.Icc 1 T') := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih hpos]; ring

private lemma one_sub_pow_ge_one_sub' {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {k : ℕ} (hk : 1 ≤ k) :
    1 - β ≤ 1 - β ^ k := by
  have : β ^ k ≤ β := by simpa using pow_le_pow_of_le_one hβ₀ hβ₁.le hk
  linarith

private lemma young_ineq_weighted {a b w : ℝ} (hw : 0 < w) :
    a * b ≤ (w / 2) * a ^ 2 + (1 / (2 * w)) * b ^ 2 := by
  have h : 0 ≤ (w * a - b) ^ 2 := sq_nonneg _
  have h1 : a * b * (2 * w) ≤ w ^ 2 * a ^ 2 + b ^ 2 := by nlinarith
  have h2 : a * b ≤ (w ^ 2 * a ^ 2 + b ^ 2) / (2 * w) := (le_div_iff₀ (by positivity)).mpr h1
  exact h2.trans_eq (by field_simp [hw.ne'])

private lemma sm_clean_bound {M : Matrix (Fin d) (Fin d) ℝ} {L μ β₁ β₂ : ℝ}
    (hL : 0 ≤ L) (hμ : 0 < μ) (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1)
    (x_init : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (H : ℕ → Matrix (Fin d) (Fin d) ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hnorm : ∀ j, 1 ≤ j → j ≤ k → ‖1 - M * diagOcpSecondMomentHat β₂ H j‖ < 1)
    (hGamma_norm : ∀ j, 1 ≤ j → j ≤ k → ‖diagOcpGamma M (diagOcpSecondMomentHat β₂ H j) j‖ ≤ μ⁻¹) :
    (L / 2) * ‖diagOcpAux β₁ (diagOcpTraj M β₁ β₂ x_init g H) (k + 1) -
        diagOcpAux β₁ (diagOcpTraj M β₁ β₂ x_init g H) k‖ ^ 2 ≤
      (L / ((1 - β₁) ^ 2 * μ ^ 2)) * ‖diagOcpFirstMomentHat β₁ g k‖ ^ 2 +
        (L * (β₁ / ((1 - β₁) * μ)) ^ 2) * ‖diagOcpFirstMomentHat β₁ g (k - 1)‖ ^ 2 := by
  have h1m_pos : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁
  set D_hat := diagOcpSecondMomentHat β₂ H
  set m_hat := diagOcpFirstMomentHat β₁ g
  have hdiff := diagOcpAux_succ_sub hβ₁₁.ne x_init g H hk hnorm
  have h1 : ‖-((1 - β₁)⁻¹) • Matrix.toEuclideanLin (diagOcpGamma M (D_hat k) k) (m_hat k)‖ ≤
      ((1 - β₁)⁻¹ * μ⁻¹) * ‖m_hat k‖ := by
    rw [norm_smul, Real.norm_of_nonpos (by linarith [inv_pos.mpr h1m_pos]), neg_neg]
    have hop := (ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) (diagOcpGamma M (D_hat k) k)) (m_hat k)).trans
      (mul_le_mul_of_nonneg_right (hGamma_norm k hk le_rfl) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left hop (inv_nonneg.mpr h1m_pos.le)).trans_eq (by ring)
  have h2 : ‖(β₁ / (1 - β₁)) •
      Matrix.toEuclideanLin (diagOcpGamma M (D_hat (k - 1)) (k - 1)) (m_hat (k - 1))‖ ≤
      (β₁ / ((1 - β₁) * μ)) * ‖m_hat (k - 1)‖ := by
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero => simp [m_hat]
      | succ m =>
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hβ₁₀ h1m_pos.le)]
        have hop := (ContinuousLinearMap.le_opNorm
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) (diagOcpGamma M (D_hat (m + 1)) (m + 1)))
          (m_hat (m + 1))).trans (mul_le_mul_of_nonneg_right
            (hGamma_norm (m + 1) (Nat.succ_pos m) (by omega)) (norm_nonneg _))
        have hmul := mul_le_mul_of_nonneg_left hop (div_nonneg hβ₁₀ h1m_pos.le)
        refine hmul.trans_eq ?_
        rw [show m + 2 - 1 = m + 1 by omega]
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  have htri : ‖diagOcpAux β₁ (diagOcpTraj M β₁ β₂ x_init g H) (k + 1) -
      diagOcpAux β₁ (diagOcpTraj M β₁ β₂ x_init g H) k‖ ≤
      ((1 - β₁)⁻¹ * μ⁻¹) * ‖m_hat k‖ + (β₁ / ((1 - β₁) * μ)) * ‖m_hat (k - 1)‖ := by
    rw [hdiff]; exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hsq : ‖diagOcpAux β₁ (diagOcpTraj M β₁ β₂ x_init g H) (k + 1) -
      diagOcpAux β₁ (diagOcpTraj M β₁ β₂ x_init g H) k‖ ^ 2 ≤
      2 * ((1 - β₁)⁻¹ * μ⁻¹) ^ 2 * ‖m_hat k‖ ^ 2 +
        2 * (β₁ / ((1 - β₁) * μ)) ^ 2 * ‖m_hat (k - 1)‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) htri 2
    set A := ((1 - β₁)⁻¹ * μ⁻¹) * ‖m_hat k‖
    set B := (β₁ / ((1 - β₁) * μ)) * ‖m_hat (k - 1)‖
    have hAB : (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by nlinarith [sq_nonneg (A - B)]
    exact (hpow.trans hAB).trans_eq (by dsimp only [A, B]; ring)
  refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq ?_
  field_simp [h1m_pos.ne', hμ.ne']

private lemma norm_toEuclideanLin_apply_le (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin A v‖ ≤ ‖A‖ * ‖v‖ := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.le_opNorm
    ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A) v

private lemma res1_quad_bound {M D_prev D_curr : Matrix (Fin d) (Fin d) ℝ}
    {L μ G_d α β₁ : ℝ} (hμ : 0 < μ) (hG : 0 < G_d)
    (hα₀ : 0 < α) (hαG : α ≤ 1 / G_d) (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1)
    (hM : M = α • 1)
    (hlo_p : (D_prev - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hhi_p : (G_d • (1 : Matrix (Fin d) (Fin d) ℝ) - D_prev).PosSemidef)
    (hlo_c : (D_curr - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hhi_c : (G_d • (1 : Matrix (Fin d) (Fin d) ℝ) - D_curr).PosSemidef)
    (grad_z grad_x m_prev : EuclideanSpace ℝ (Fin d)) {k : ℕ} (_hk2 : 2 ≤ k)
    (hgz : ‖grad_z‖ ≤ ‖grad_x‖ + L * (β₁ / ((1 - β₁) * μ)) * ‖m_prev‖) :
    let cz := β₁ / ((1 - β₁) * μ)
    diagOcpRes1 M β₁ grad_z D_prev D_curr m_prev k ≤
      cz * ‖grad_x‖ ^ 2 + (cz + 2 * L * cz ^ 2) * ‖m_prev‖ ^ 2 := by
  dsimp only
  subst hM
  set cz := β₁ / ((1 - β₁) * μ)
  have hcz_nn : 0 ≤ cz := by have := sub_pos.mpr hβ₁₁; positivity
  have h1m_pos : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁
  rw [diagOcpRes1_def]
  have hA_norm := diagOcpGamma_smul_sub_norm_le hμ hG hα₀ hαG hlo_p hhi_p hlo_c hhi_c
    hβ₁₀ hβ₁₁ (by omega : 1 ≤ k)
  have hop := (norm_toEuclideanLin_apply_le _ m_prev).trans
    (mul_le_mul_of_nonneg_right hA_norm (norm_nonneg _))
  have hcs := (le_abs_self _).trans
    ((abs_real_inner_le_norm grad_z _).trans (mul_le_mul_of_nonneg_left hop (norm_nonneg _)))
  have h1 := (mul_le_mul_of_nonneg_left hcs (div_nonneg hβ₁₀ h1m_pos.le)).trans_eq
    (show (β₁ / (1 - β₁)) * (‖grad_z‖ * (2 * μ⁻¹ * ‖m_prev‖)) =
      2 * cz * ‖grad_z‖ * ‖m_prev‖ by dsimp only [cz]; field_simp [h1m_pos.ne', hμ.ne'])
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hgz (by positivity : 0 ≤ 2 * cz)) (norm_nonneg m_prev)
  have h2_eq : 2 * cz * (‖grad_x‖ + L * cz * ‖m_prev‖) * ‖m_prev‖ =
      2 * cz * ‖grad_x‖ * ‖m_prev‖ + 2 * L * cz ^ 2 * ‖m_prev‖ ^ 2 := by ring
  have hyoung : 2 * cz * ‖grad_x‖ * ‖m_prev‖ ≤ cz * ‖grad_x‖ ^ 2 + cz * ‖m_prev‖ ^ 2 := by
    nlinarith [sq_nonneg (‖grad_x‖ - ‖m_prev‖), hcz_nn]
  linarith

private lemma res2_quad_bound {M D_curr : Matrix (Fin d) (Fin d) ℝ}
    {L μ γ β₁ : ℝ} (hL : 0 ≤ L) (hμ : 0 < μ) (hγ_pos : 0 < γ) (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1)
    (grad_z grad_x m_prev ζ_k : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk1 : 1 ≤ k)
    (hG_norm : ‖diagOcpGamma M D_curr k‖ ≤ μ⁻¹)
    (hgz : ‖grad_z‖ ≤ ‖grad_x‖ + L * (β₁ / ((1 - β₁) * μ)) * ‖m_prev‖) :
    let cz := β₁ / ((1 - β₁) * μ)
    diagOcpRes2 M β₁ grad_z D_curr ζ_k k ≤
      (γ / 4) * ‖grad_x‖ ^ 2 +
        (1 / ((1 - β₁) ^ 2 * μ ^ 2 * γ) + L / (4 * (1 - β₁) ^ 2 * μ ^ 2)) * ‖ζ_k‖ ^ 2 +
        (L * cz ^ 2) * ‖m_prev‖ ^ 2 := by
  dsimp only
  set cz := β₁ / ((1 - β₁) * μ)
  have h1m_pos : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁
  have h1mk_pos : 0 < 1 - β₁ ^ k := one_sub_pow_pos hβ₁₀ hβ₁₁ hk1
  rw [diagOcpRes2_def]
  have hop := (norm_toEuclideanLin_apply_le _ ζ_k).trans
    (mul_le_mul_of_nonneg_right hG_norm (norm_nonneg _))
  have hinv_le := inv_anti₀ h1m_pos (one_sub_pow_ge_one_sub' hβ₁₀ hβ₁₁ hk1)
  have hbd1 : -(1 - β₁ ^ k)⁻¹ * ⟪grad_z, Matrix.toEuclideanLin (diagOcpGamma M D_curr k) ζ_k⟫ ≤
      ((1 - β₁)⁻¹ * μ⁻¹) * ‖grad_z‖ * ‖ζ_k‖ := by
    have h1 : -(1 - β₁ ^ k)⁻¹ * ⟪grad_z, Matrix.toEuclideanLin (diagOcpGamma M D_curr k) ζ_k⟫ ≤
        (1 - β₁ ^ k)⁻¹ * |⟪grad_z, Matrix.toEuclideanLin (diagOcpGamma M D_curr k) ζ_k⟫| := by
      have := neg_le_abs ⟪grad_z, Matrix.toEuclideanLin (diagOcpGamma M D_curr k) ζ_k⟫
      nlinarith [inv_nonneg.mpr h1mk_pos.le]
    have hcs : |⟪grad_z, Matrix.toEuclideanLin (diagOcpGamma M D_curr k) ζ_k⟫| ≤
        ‖grad_z‖ * (μ⁻¹ * ‖ζ_k‖) :=
      (abs_real_inner_le_norm grad_z _).trans (mul_le_mul_of_nonneg_left hop (norm_nonneg _))
    have h2 := mul_le_mul hinv_le hcs (abs_nonneg _) (inv_nonneg.mpr h1m_pos.le)
    linarith
  have hbd2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hgz (by positivity : 0 ≤ (1 - β₁)⁻¹ * μ⁻¹)) (norm_nonneg ζ_k)
  have hbd2_eq : ((1 - β₁)⁻¹ * μ⁻¹) * (‖grad_x‖ + L * cz * ‖m_prev‖) * ‖ζ_k‖ =
      ‖grad_x‖ * ((1 - β₁)⁻¹ * μ⁻¹ * ‖ζ_k‖) +
        L * ((cz * ‖m_prev‖) * ((1 - β₁)⁻¹ * μ⁻¹ * ‖ζ_k‖)) := by ring
  have hyoung_x : ‖grad_x‖ * ((1 - β₁)⁻¹ * μ⁻¹ * ‖ζ_k‖) ≤
      (γ / 4) * ‖grad_x‖ ^ 2 + (1 / ((1 - β₁) ^ 2 * μ ^ 2 * γ)) * ‖ζ_k‖ ^ 2 := by
    have h := young_ineq_weighted (a := ‖grad_x‖) (b := (1 - β₁)⁻¹ * μ⁻¹ * ‖ζ_k‖)
      (w := γ / 2) (by positivity)
    refine h.trans_eq ?_
    field_simp [h1m_pos.ne', hμ.ne', hγ_pos.ne']
    ring
  have hyoung_m : L * ((cz * ‖m_prev‖) * ((1 - β₁)⁻¹ * μ⁻¹ * ‖ζ_k‖)) ≤
      (L * cz ^ 2) * ‖m_prev‖ ^ 2 + (L / (4 * (1 - β₁) ^ 2 * μ ^ 2)) * ‖ζ_k‖ ^ 2 := by
    have h := young_ineq_weighted (a := cz * ‖m_prev‖) (b := (1 - β₁)⁻¹ * μ⁻¹ * ‖ζ_k‖)
      (w := 2) zero_lt_two
    have hLmul := mul_le_mul_of_nonneg_left h hL
    refine hLmul.trans_eq ?_
    field_simp [h1m_pos.ne', hμ.ne']
    ring
  linarith

private lemma res3_quad_bound {M D_curr : Matrix (Fin d) (Fin d) ℝ}
    {L μ β₁ : ℝ} (hL : 0 ≤ L) (hμ : 0 < μ) (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1)
    (grad_z grad_x m_prev : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk1 : 1 ≤ k)
    (hG_norm : ‖diagOcpGamma M D_curr k‖ ≤ μ⁻¹)
    (hgdiff : ‖grad_z - grad_x‖ ≤ L * (β₁ / ((1 - β₁) * μ)) * ‖m_prev‖) :
    let c3 := (L * β₁) / ((1 - β₁) ^ 2 * μ ^ 2)
    diagOcpRes3 M β₁ grad_z grad_x D_curr k ≤
      (c3 / 2) * ‖grad_x‖ ^ 2 + (c3 / 2) * ‖m_prev‖ ^ 2 := by
  dsimp only
  set cz := β₁ / ((1 - β₁) * μ)
  set c3 := (L * β₁) / ((1 - β₁) ^ 2 * μ ^ 2)
  have hc3_nn : 0 ≤ c3 := by have := sub_pos.mpr hβ₁₁; positivity
  have h1m_pos : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁
  have h1mk_pos : 0 < 1 - β₁ ^ k := one_sub_pow_pos hβ₁₀ hβ₁₁ hk1
  rw [diagOcpRes3_def]
  have hop := (norm_toEuclideanLin_apply_le _ grad_x).trans
    (mul_le_mul_of_nonneg_right hG_norm (norm_nonneg _))
  have hinv_le := inv_anti₀ h1m_pos (one_sub_pow_ge_one_sub' hβ₁₀ hβ₁₁ hk1)
  have h1 : -(1 - β₁ ^ k)⁻¹ *
        ⟪grad_z - grad_x, Matrix.toEuclideanLin (diagOcpGamma M D_curr k) grad_x⟫ ≤
      (1 - β₁ ^ k)⁻¹ * |⟪grad_z - grad_x,
        Matrix.toEuclideanLin (diagOcpGamma M D_curr k) grad_x⟫| := by
    have := neg_le_abs ⟪grad_z - grad_x, Matrix.toEuclideanLin (diagOcpGamma M D_curr k) grad_x⟫
    nlinarith [inv_nonneg.mpr h1mk_pos.le]
  have h2 := h1.trans (mul_le_mul hinv_le ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul hgdiff hop (norm_nonneg _) (by positivity))) (abs_nonneg _)
    (inv_nonneg.mpr h1m_pos.le))
  have hc3_eq : (1 - β₁)⁻¹ * (L * cz * ‖m_prev‖ * (μ⁻¹ * ‖grad_x‖)) =
      c3 * ‖m_prev‖ * ‖grad_x‖ := by
    dsimp only [c3, cz]; field_simp [h1m_pos.ne', hμ.ne']
  have hyoung : c3 * ‖m_prev‖ * ‖grad_x‖ ≤
      (c3 / 2) * ‖grad_x‖ ^ 2 + (c3 / 2) * ‖m_prev‖ ^ 2 := by
    nlinarith [sq_nonneg (‖grad_x‖ - ‖m_prev‖), hc3_nn]
  linarith

private lemma aux_grad_diff_bounds {M : Matrix (Fin d) (Fin d) ℝ} {L μ β₁ β₂ : ℝ}
    (hL : 0 ≤ L) (_hμ : 0 < μ) (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hlip : ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (x_init : EuclideanSpace ℝ (Fin d)) (gω : ℕ → EuclideanSpace ℝ (Fin d))
    (Hω : ℕ → Matrix (Fin d) (Fin d) ℝ) {k : ℕ} (hk1 : 1 ≤ k)
    (hnorm : ∀ j, 1 ≤ j → ‖1 - M * diagOcpSecondMomentHat β₂ Hω j‖ < 1)
    (hGamma_norm : ∀ j, 1 ≤ j → ‖diagOcpGamma M (diagOcpSecondMomentHat β₂ Hω j) j‖ ≤ μ⁻¹) :
    let xω := diagOcpTraj M β₁ β₂ x_init gω Hω
    let zω := diagOcpAux β₁ xω
    let m_hatω := diagOcpFirstMomentHat β₁ gω
    let cz := β₁ / ((1 - β₁) * μ)
    ‖gradient f (zω k) - gradient f (xω k)‖ ≤ L * cz * ‖m_hatω (k - 1)‖ ∧
      ‖gradient f (zω k)‖ ≤ ‖gradient f (xω k)‖ + L * cz * ‖m_hatω (k - 1)‖ := by
  dsimp only
  set xω := diagOcpTraj M β₁ β₂ x_init gω Hω
  set zω := diagOcpAux β₁ xω
  set D_hatω := diagOcpSecondMomentHat β₂ Hω
  set m_hatω := diagOcpFirstMomentHat β₁ gω
  set cz : ℝ := β₁ / ((1 - β₁) * μ)
  have h1m_pos : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁
  have hz_diff_norm : ‖zω k - xω k‖ ≤ cz * ‖m_hatω (k - 1)‖ := by
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero =>
        simp only [zω, xω, Nat.sub_self, m_hatω, diagOcpFirstMomentHat_zero, norm_zero, mul_zero]
        rw [diagOcpAux_one, diagOcpTraj_one, sub_self, norm_zero]
      | succ m =>
        have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
        have hx_diff : xω (m + 2) - xω (m + 1) =
            -Matrix.toEuclideanLin (diagOcpGamma M (D_hatω (m + 1)) (m + 1))
              (m_hatω (m + 1)) := by
          change diagOcpTraj M β₁ β₂ x_init gω Hω (m + 2) -
              diagOcpTraj M β₁ β₂ x_init gω Hω (m + 1) = _
          rw [diagOcpTraj_succ_succ, sub_sub_cancel_left,
            diagOcpDir_eq_diagOcpGamma (hnorm (m + 1) hm1)]
        have hz_eq : zω (m + 2) - xω (m + 2) =
            (β₁ / (1 - β₁)) • (xω (m + 2) - xω (m + 1)) := by
          rw [show zω (m + 2) = xω (m + 2) + (β₁ / (1 - β₁)) • (xω (m + 2) - xω (m + 1)) from
            diagOcpAux_apply β₁ xω (m + 2)]; abel
        rw [hz_eq, hx_diff, norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg hβ₁₀ h1m_pos.le)]
        have hop := (ContinuousLinearMap.le_opNorm
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)
            (diagOcpGamma M (D_hatω (m + 1)) (m + 1))) (m_hatω (m + 1))).trans
          (mul_le_mul_of_nonneg_right (hGamma_norm (m + 1) hm1) (norm_nonneg _))
        have hmul := mul_le_mul_of_nonneg_left hop (div_nonneg hβ₁₀ h1m_pos.le)
        refine hmul.trans_eq ?_
        rw [show m + 2 - 1 = m + 1 by omega]
        dsimp only [cz]; rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  have hgdiff : ‖gradient f (zω k) - gradient f (xω k)‖ ≤ L * cz * ‖m_hatω (k - 1)‖ :=
    (hlip (zω k) (xω k)).trans ((mul_le_mul_of_nonneg_left hz_diff_norm hL).trans_eq (by ring))
  have hgz : ‖gradient f (zω k)‖ ≤ ‖gradient f (xω k)‖ + L * cz * ‖m_hatω (k - 1)‖ := by
    have ht := norm_add_le (gradient f (zω k) - gradient f (xω k)) (gradient f (xω k))
    rw [sub_add_cancel] at ht
    linarith
  exact ⟨hgdiff, hgz⟩

private lemma per_step_descent_ineq [NeZero d] {L μ G_d α β₁ β₂ : ℝ} (hL : 0 ≤ L) (hμ : 0 < μ)
    (hG : 0 < G_d) (hα₀ : 0 < α) (hαG : α ≤ 1 / G_d) (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hlip : ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hdesc : ∀ x y : EuclideanSpace ℝ (Fin d),
      f y ≤ f x + ⟪gradient f x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    (x_init : EuclideanSpace ℝ (Fin d)) (gω : ℕ → EuclideanSpace ℝ (Fin d))
    (Hω : ℕ → Matrix (Fin d) (Fin d) ℝ) (ζ_k : EuclideanSpace ℝ (Fin d))
    (hD_lo : ∀ j, 1 ≤ j →
      (diagOcpSecondMomentHat β₂ Hω j - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hD_hi : ∀ j, 1 ≤ j →
      (G_d • (1 : Matrix (Fin d) (Fin d) ℝ) - diagOcpSecondMomentHat β₂ Hω j).PosSemidef)
    {k : ℕ} (hk1 : 1 ≤ k)
    (hg_k : gω k = stochasticGrad (gradient f (diagOcpTraj (α • 1) β₁ β₂ x_init gω Hω k)) ζ_k)
    (hnorm : ∀ j, 1 ≤ j → ‖1 - (α • 1) * diagOcpSecondMomentHat β₂ Hω j‖ < 1)
    (hGamma_norm : ∀ j, 1 ≤ j →
      ‖diagOcpGamma (α • 1) (diagOcpSecondMomentHat β₂ Hω j) j‖ ≤ μ⁻¹) :
    let M : Matrix (Fin d) (Fin d) ℝ := α • 1
    let xω := diagOcpTraj M β₁ β₂ x_init gω Hω
    let zω := diagOcpAux β₁ xω
    let m_hatω := diagOcpFirstMomentHat β₁ gω
    let γ := (α * μ) / G_d
    let cz := β₁ / ((1 - β₁) * μ)
    let c3 := (L * β₁) / ((1 - β₁) ^ 2 * μ ^ 2)
    let C_m := L / ((1 - β₁) ^ 2 * μ ^ 2) + cz + 4 * L * cz ^ 2 + c3 / 2
    f (zω (k + 1)) - f (zω k) ≤
      -((3 / 4 : ℝ) * γ) * ‖gradient f (xω k)‖ ^ 2 +
        (cz + c3 / 2) * ‖gradient f (xω k)‖ ^ 2 +
        (1 / ((1 - β₁) ^ 2 * μ ^ 2 * γ) + L / (4 * (1 - β₁) ^ 2 * μ ^ 2)) * ‖ζ_k‖ ^ 2 +
        C_m * (‖m_hatω k‖ ^ 2 + ‖m_hatω (k - 1)‖ ^ 2) := by
  dsimp only
  set M : Matrix (Fin d) (Fin d) ℝ := α • 1
  set xω := diagOcpTraj M β₁ β₂ x_init gω Hω
  set zω := diagOcpAux β₁ xω
  set D_hatω := diagOcpSecondMomentHat β₂ Hω
  set m_hatω := diagOcpFirstMomentHat β₁ gω
  set γ : ℝ := (α * μ) / G_d
  set cz : ℝ := β₁ / ((1 - β₁) * μ)
  set c3 : ℝ := (L * β₁) / ((1 - β₁) ^ 2 * μ ^ 2)
  set C_m : ℝ := L / ((1 - β₁) ^ 2 * μ ^ 2) + cz + 4 * L * cz ^ 2 + c3 / 2
  have hγ_pos : 0 < γ := div_pos (mul_pos hα₀ hμ) hG
  have hcz_nn : 0 ≤ cz := by have := sub_pos.mpr hβ₁₁; positivity
  have hc3_nn : 0 ≤ c3 := by have := sub_pos.mpr hβ₁₁; positivity
  have hsm := hdesc (zω k) (zω (k + 1))
  have hinner_eq := inner_grad_diagOcpAux_sub_eq hβ₁₀ hβ₁₁ x_init
    (gradient f (zω k)) (gradient f (xω k)) ζ_k gω Hω hk1 hg_k (fun j hj1 _ ↦ hnorm j hj1)
  have hinner_val : ⟪gradient f (zω k), zω (k + 1) - zω k⟫ =
      -(1 - β₁ ^ k)⁻¹ * ⟪gradient f (xω k),
          Matrix.toEuclideanLin (diagOcpGamma M (D_hatω k) k) (gradient f (xω k))⟫ +
        (diagOcpRes1 M β₁ (gradient f (zω k)) (D_hatω (k - 1)) (D_hatω k) (m_hatω (k - 1)) k +
          diagOcpRes2 M β₁ (gradient f (zω k)) (D_hatω k) ζ_k k +
          diagOcpRes3 M β₁ (gradient f (zω k)) (gradient f (xω k)) (D_hatω k) k) := by
    simpa [zω, xω, D_hatω, m_hatω] using hinner_eq
  have h1mk_pos : 0 < 1 - β₁ ^ k := one_sub_pow_pos hβ₁₀ hβ₁₁ hk1
  have h1mk_le : 1 - β₁ ^ k ≤ 1 := by linarith [pow_nonneg hβ₁₀ k]
  have hcoerc := (inner_diagOcpGamma_smul_ge hμ hG hα₀ hαG (hD_lo k hk1) (hD_hi k hk1)
    k (gradient f (xω k))).2.2
  have hmain : -(1 - β₁ ^ k)⁻¹ *
        ⟪gradient f (xω k), Matrix.toEuclideanLin (diagOcpGamma M (D_hatω k) k)
          (gradient f (xω k))⟫ ≤ -γ * ‖gradient f (xω k)‖ ^ 2 := by
    have h1 : γ * ‖gradient f (xω k)‖ ^ 2 ≤ (1 - β₁ ^ k)⁻¹ *
        ⟪gradient f (xω k), Matrix.toEuclideanLin (diagOcpGamma M (D_hatω k) k)
          (gradient f (xω k))⟫ :=
      (one_mul _).symm.trans_le (mul_le_mul ((one_le_inv₀ h1mk_pos).mpr h1mk_le) hcoerc
        (mul_nonneg hγ_pos.le (sq_nonneg _)) (inv_nonneg.mpr h1mk_pos.le))
    linarith
  obtain ⟨hgdiff, hgrad_z_bd⟩ := aux_grad_diff_bounds hL hμ hβ₁₀ hβ₁₁ hlip x_init gω Hω hk1
    hnorm hGamma_norm
  have hr1 : diagOcpRes1 M β₁ (gradient f (zω k)) (D_hatω (k - 1)) (D_hatω k)
        (m_hatω (k - 1)) k ≤
      cz * ‖gradient f (xω k)‖ ^ 2 + (cz + 2 * L * cz ^ 2) * ‖m_hatω (k - 1)‖ ^ 2 := by
    rcases lt_or_ge k 2 with hk_lt | hk2
    · have hk_eq : k = 1 := by omega
      subst hk_eq
      simp only [diagOcpRes1_def, Nat.sub_self, m_hatω, diagOcpFirstMomentHat_zero, map_zero,
        inner_zero_right, mul_zero]; positivity
    · exact res1_quad_bound hμ hG hα₀ hαG hβ₁₀ hβ₁₁ rfl (hD_lo (k - 1) (by omega))
        (hD_hi (k - 1) (by omega)) (hD_lo k hk1) (hD_hi k hk1) (gradient f (zω k))
        (gradient f (xω k)) (m_hatω (k - 1)) hk2 hgrad_z_bd
  have hr2 := res2_quad_bound hL hμ hγ_pos hβ₁₀ hβ₁₁ (gradient f (zω k)) (gradient f (xω k))
    (m_hatω (k - 1)) ζ_k hk1 (hGamma_norm k hk1) hgrad_z_bd
  have hr3 := res3_quad_bound hL hμ hβ₁₀ hβ₁₁ (gradient f (zω k)) (gradient f (xω k))
    (m_hatω (k - 1)) hk1 (hGamma_norm k hk1) hgdiff
  have hsm_clean := sm_clean_bound hL hμ hβ₁₀ hβ₁₁ x_init gω Hω hk1 (fun j hj1 _ ↦ hnorm j hj1)
    (fun j hj1 _ ↦ hGamma_norm j hj1)
  have hm1_bd : (L / ((1 - β₁) ^ 2 * μ ^ 2)) * ‖m_hatω k‖ ^ 2 ≤ C_m * ‖m_hatω k‖ ^ 2 :=
    mul_le_mul_of_nonneg_right
      (by have := sub_pos.mpr hβ₁₁; dsimp only [C_m]; linarith [show 0 ≤
        cz + 4 * L * cz ^ 2 + c3 / 2 by positivity])
      (sq_nonneg _)
  have hm2_bd : (cz + 4 * L * cz ^ 2 + c3 / 2) * ‖m_hatω (k - 1)‖ ^ 2 ≤
      C_m * ‖m_hatω (k - 1)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right
      (by have := sub_pos.mpr hβ₁₁; dsimp only [C_m]; linarith [show 0 ≤
        L / ((1 - β₁) ^ 2 * μ ^ 2) by positivity])
      (sq_nonneg _)
  linarith

private lemma measurable_matrix_smul_local {Ω : Type*} [MeasurableSpace Ω] (c : ℝ)
    {A : Ω → Matrix (Fin d) (Fin d) ℝ} (hA : Measurable A) :
    Measurable (fun ω ↦ c • A ω) := by
  rw [Matrix.measurable_iff]
  intro i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact measurable_const.mul ((Matrix.measurable_apply (i := i) (j := j)).comp hA)

private lemma measurable_matrix_sub_local {Ω : Type*} [MeasurableSpace Ω]
    {A B : Ω → Matrix (Fin d) (Fin d) ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun ω ↦ A ω - B ω) := by
  rw [Matrix.measurable_iff]
  intro i j
  exact ((Matrix.measurable_apply (i := i) (j := j)).comp hA).sub
    ((Matrix.measurable_apply (i := i) (j := j)).comp hB)

private lemma measurable_diagOcpSecondMomentHat_local {Ω : Type*} [MeasurableSpace Ω] (β₂ : ℝ)
    {H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} (hH : ∀ j, Measurable (H j)) (j : ℕ) :
    Measurable (fun ω ↦ diagOcpSecondMomentHat β₂ (fun i ↦ H i ω) j) := by
  cases j with
  | zero =>
    have hz0 : (fun ω ↦ diagOcpSecondMomentHat β₂ (fun i ↦ H i ω) 0) = fun _ ↦ 0 :=
      funext fun ω ↦ diagOcpSecondMomentHat_zero β₂ _
    rw [hz0]; exact measurable_const
  | succ j' =>
    have hsec : ∀ k, Measurable (fun ω ↦ diagOcpSecondMoment β₂ (fun i ↦ H i ω) k) := fun k ↦ by
      induction k with
      | zero =>
        have hs0 : (fun ω ↦ diagOcpSecondMoment β₂ (fun i ↦ H i ω) 0) = fun _ ↦ 0 :=
          funext fun ω ↦ diagOcpSecondMoment_zero β₂ _
        rw [hs0]; exact measurable_const
      | succ k' ih =>
        simp only [diagOcpSecondMoment_succ]
        exact (measurable_matrix_smul_local β₂ ih).add
          (measurable_matrix_smul_local (1 - β₂) (hH (k' + 1)))
    simp only [diagOcpSecondMomentHat_succ]
    exact measurable_matrix_smul_local _ (hsec (j' + 1))

private lemma measurable_gamma_mul_vec_local {Ω : Type*} [MeasurableSpace Ω]
    (M : Matrix (Fin d) (Fin d) ℝ) {D : Ω → Matrix (Fin d) (Fin d) ℝ}
    {v : Ω → EuclideanSpace ℝ (Fin d)} (hD : Measurable D) (hv : Measurable v) (k : ℕ) :
    Measurable (fun ω ↦ Matrix.toEuclideanLin (diagOcpGamma M (D ω) k) (v ω)) := by
  have hGamma_meas : Measurable (fun ω ↦ diagOcpGamma M (D ω) k) := by
    simp only [diagOcpGamma_def]
    exact (measurable_matrix_sub_local measurable_const
      ((measurable_matrix_sub_local measurable_const (measurable_const.mul hD)).pow_const
        (k + 1))).mul hD.inv
  change Measurable (fun ω ↦ WithLp.toLp 2 (diagOcpGamma M (D ω) k *ᵥ WithLp.ofLp (v ω)))
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ ↦
    ((Matrix.measurable_apply (i := i) (j := j)).comp hGamma_meas).mul
      ((measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 _).comp hv))

/-! ### Pathwise and expected convergence theorems -/

/-- **Pathwise gradient-sum descent bound**: for every sample path and horizon `T ≥ 1`, under
`L`-smoothness of `f`, `f_* ≤ f`, `0 < μ`, `0 < G_d`, `0 < α ≤ μ / (2 G_d^2)`, `β₁, β₂ ∈ [0, 1)`,
and `μ I ⪯ H_j(ω) ⪯ G_d I`,
`((3 / 4) * ((α * μ) / G_d) - diagOcpErrorCoeff L μ β₁) ∑_{k=1}^T ‖∇f(x_k(ω))‖^2 ≤
  f(x_init) - f_* + diagOcpNoiseCoeff L μ G_d α β₁ ∑_{k=1}^T ‖ζ_k(ω)‖^2`. -/
theorem diagOcp_pathwise_grad_sum_le [NeZero d] {Ω : Type*}
    {L f_star μ G_d α β₁ β₂ : ℝ} (hL : 0 ≤ L) (hμ : 0 < μ) (hG : 0 < G_d)
    (hα₀ : 0 < α) (hα_le : α ≤ μ / (2 * G_d ^ 2))
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f)
    (hlip : ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hlow : ∀ x, f_star ≤ f x)
    (x_init : EuclideanSpace ℝ (Fin d))
    (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hH_lo : ∀ j ω, 1 ≤ j → (H j ω - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hH_hi : ∀ j ω, 1 ≤ j → (G_d • (1 : Matrix (Fin d) (Fin d) ℝ) - H j ω).PosSemidef)
    {T : ℕ} (hT : 1 ≤ T) (ω : Ω) :
    let M := α • (1 : Matrix (Fin d) (Fin d) ℝ)
    let x := diagOcpStochasticIter M β₁ β₂ f x_init ζ H
    let γ := (α * μ) / G_d
    ((3 / 4 : ℝ) * γ - diagOcpErrorCoeff L μ β₁) *
        ∑ k ∈ Finset.Icc 1 T, ‖gradient f (x k ω)‖ ^ 2 ≤
      (f x_init - f_star) +
        diagOcpNoiseCoeff L μ G_d α β₁ * ∑ k ∈ Finset.Icc 1 T, ‖ζ k ω‖ ^ 2 := by
  dsimp only
  obtain ⟨_, _, hdesc⟩ := smooth_descent_of_lipschitz_gradient hL hf hlip
  have : Nonempty Ω := ⟨ω⟩
  set M : Matrix (Fin d) (Fin d) ℝ := α • 1
  set gω : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ diagOcpStochasticGrad M β₁ β₂ f x_init ζ H j ω
  set Hω : ℕ → Matrix (Fin d) (Fin d) ℝ := fun j ↦ H j ω
  set xω := diagOcpTraj M β₁ β₂ x_init gω Hω
  set zω := diagOcpAux β₁ xω
  set D_hatω := diagOcpSecondMomentHat β₂ Hω
  set m_hatω := diagOcpFirstMomentHat β₁ gω
  have hx_eq : ∀ j, diagOcpStochasticIter M β₁ β₂ f x_init ζ H j ω = xω j :=
    fun j ↦ diagOcpStochasticIter_eq_diagOcpTraj M β₁ β₂ f x_init ζ H j ω
  have hD_lo : ∀ j, 1 ≤ j → (D_hatω j - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    fun j hj ↦ posSemidef_diagOcpSecondMomentHat_sub hβ₂₀ hβ₂₁ Hω hj fun i hi _ ↦ hH_lo i ω hi
  have hD_hi : ∀ j, 1 ≤ j → (G_d • (1 : Matrix (Fin d) (Fin d) ℝ) - D_hatω j).PosSemidef :=
    fun j hj ↦ posSemidef_sub_diagOcpSecondMomentHat hβ₂₀ hβ₂₁ Hω hj fun i hi _ ↦ hH_hi i ω hi
  have hαG : α ≤ 1 / G_d := step_size_le_inv_Gd hG hα_le hH_lo hH_hi
  have hnorm : ∀ j, 1 ≤ j → ‖1 - M * D_hatω j‖ < 1 := fun j hj ↦
    (norm_one_sub_smul_secondMomentHat_le hμ hG hα₀ hαG (hD_lo j hj) (hD_hi j hj)).1.trans_lt
      (norm_one_sub_smul_secondMomentHat_le hμ hG hα₀ hαG (hD_lo j hj) (hD_hi j hj)).2
  have hGamma_norm : ∀ j, 1 ≤ j → ‖diagOcpGamma M (D_hatω j) j‖ ≤ μ⁻¹ :=
    fun j hj ↦ norm_diagOcpGamma_smul_le hμ hG hα₀ hαG (hD_lo j hj) (hD_hi j hj) j
  set γ : ℝ := (α * μ) / G_d
  set cz : ℝ := β₁ / ((1 - β₁) * μ)
  set c3 : ℝ := (L * β₁) / ((1 - β₁) ^ 2 * μ ^ 2)
  set C_m : ℝ := L / ((1 - β₁) ^ 2 * μ ^ 2) + cz + 4 * L * cz ^ 2 + c3 / 2
  have h1m_pos : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁
  have hCm_nn : 0 ≤ C_m := by positivity
  have hper_step : ∀ k ∈ Finset.Icc 1 T,
      f (zω (k + 1)) - f (zω k) ≤
        -((3 / 4 : ℝ) * γ) * ‖gradient f (xω k)‖ ^ 2 +
          (cz + c3 / 2) * ‖gradient f (xω k)‖ ^ 2 +
          (1 / ((1 - β₁) ^ 2 * μ ^ 2 * γ) + L / (4 * (1 - β₁) ^ 2 * μ ^ 2)) * ‖ζ k ω‖ ^ 2 +
          C_m * (‖m_hatω k‖ ^ 2 + ‖m_hatω (k - 1)‖ ^ 2) := fun k hk ↦
    per_step_descent_ineq hL hμ hG hα₀ hαG hβ₁₀ hβ₁₁ hlip hdesc x_init gω Hω (ζ k ω)
      hD_lo hD_hi (Finset.mem_Icc.mp hk).1
      (by rw [show gω k = diagOcpStochasticGrad M β₁ β₂ f x_init ζ H k ω from rfl,
        diagOcpStochasticGrad_eq_stochasticGrad, hx_eq])
      (fun j hj1 ↦ hnorm j hj1) (fun j hj1 ↦ hGamma_norm j hj1)
  have hz1 : zω 1 = x_init := diagOcpAux_one M β₁ β₂ x_init gω Hω
  have hlow_tel : f_star - f x_init ≤ ∑ k ∈ Finset.Icc 1 T, (f (zω (k + 1)) - f (zω k)) := by
    have htel := tel_sum_Icc hT (fun k ↦ f (zω k))
    have hr : ∑ k ∈ Finset.Icc 1 T, (f (zω (k + 1)) - f (zω k)) = f (zω (T + 1)) - f (zω 1) := by
      have hneg := congrArg Neg.neg htel
      simp only [← Finset.sum_neg_distrib] at hneg
      simpa using hneg
    rw [hr, hz1]; linarith [hlow (zω (T + 1))]
  have hsum_step : ∑ k ∈ Finset.Icc 1 T, (f (zω (k + 1)) - f (zω k)) ≤
      -((3 / 4 : ℝ) * γ - (cz + c3 / 2)) * ∑ k ∈ Finset.Icc 1 T, ‖gradient f (xω k)‖ ^ 2 +
        (1 / ((1 - β₁) ^ 2 * μ ^ 2 * γ) + L / (4 * (1 - β₁) ^ 2 * μ ^ 2)) *
          ∑ k ∈ Finset.Icc 1 T, ‖ζ k ω‖ ^ 2 +
        C_m * (∑ k ∈ Finset.Icc 1 T, ‖m_hatω k‖ ^ 2 +
          ∑ k ∈ Finset.Icc 1 T, ‖m_hatω (k - 1)‖ ^ 2) := by
    have h1 := Finset.sum_le_sum hper_step
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    exact h1.trans_eq (by ring)
  have hm_sum1 := sum_norm_diagOcpFirstMomentHat_sq_le hβ₁₀ hβ₁₁ gω T
  have hm_sum2 := sum_norm_diagOcpFirstMomentHat_pred_sq_le hβ₁₀ hβ₁₁ gω T
  have hg_sq_sum : ∑ j ∈ Finset.Icc 1 T, ‖gω j‖ ^ 2 ≤
      2 * ∑ j ∈ Finset.Icc 1 T, ‖gradient f (xω j)‖ ^ 2 +
        2 * ∑ j ∈ Finset.Icc 1 T, ‖ζ j ω‖ ^ 2 := by
    have hpt : ∀ j ∈ Finset.Icc 1 T,
        ‖gω j‖ ^ 2 ≤ 2 * ‖gradient f (xω j)‖ ^ 2 + 2 * ‖ζ j ω‖ ^ 2 := fun j _ ↦ by
      have htri : ‖gω j‖ ≤ ‖gradient f (xω j)‖ + ‖ζ j ω‖ := by
        simpa [gω, diagOcpStochasticGrad_def, hx_eq] using
          norm_add_le (gradient f (xω j)) (ζ j ω)
      nlinarith [sq_nonneg (‖gradient f (xω j)‖ - ‖ζ j ω‖), norm_nonneg (gω j)]
    have h1 := Finset.sum_le_sum hpt
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    exact h1
  have hm_tot : C_m * (∑ k ∈ Finset.Icc 1 T, ‖m_hatω k‖ ^ 2 +
        ∑ k ∈ Finset.Icc 1 T, ‖m_hatω (k - 1)‖ ^ 2) ≤
      (4 * C_m / (1 - β₁)) * ∑ j ∈ Finset.Icc 1 T, ‖gradient f (xω j)‖ ^ 2 +
        (4 * C_m / (1 - β₁)) * ∑ j ∈ Finset.Icc 1 T, ‖ζ j ω‖ ^ 2 := by
    have h1 : ∑ k ∈ Finset.Icc 1 T, ‖m_hatω k‖ ^ 2 +
          ∑ k ∈ Finset.Icc 1 T, ‖m_hatω (k - 1)‖ ^ 2 ≤
        (2 * (1 - β₁)⁻¹) * ∑ j ∈ Finset.Icc 1 T, ‖gω j‖ ^ 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_left hg_sq_sum (by positivity))) hCm_nn
    exact h2.trans_eq (by field_simp [h1m_pos.ne']; ring)
  have herr_eq : diagOcpErrorCoeff L μ β₁ = cz + c3 / 2 + 4 * C_m / (1 - β₁) := by
    rw [diagOcpErrorCoeff_def]; dsimp only [cz, c3, C_m]; ring
  have hnoise_eq : diagOcpNoiseCoeff L μ G_d α β₁ =
      1 / ((1 - β₁) ^ 2 * μ ^ 2 * γ) + L / (4 * (1 - β₁) ^ 2 * μ ^ 2) + 4 * C_m / (1 - β₁) := by
    rw [diagOcpNoiseCoeff_def]; dsimp only [cz, c3, C_m, γ]; ring
  have hcongr :
      ∑ k ∈ Finset.Icc 1 T,
          ‖gradient f (diagOcpStochasticIter M β₁ β₂ f x_init ζ H k ω)‖ ^ 2 =
        ∑ k ∈ Finset.Icc 1 T, ‖gradient f (xω k)‖ ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hx_eq]
  rw [hcongr, herr_eq, hnoise_eq]
  linarith

private lemma bounded_sm_step_le {M : Matrix (Fin d) (Fin d) ℝ}
    {L ρ μ β₁ β₂ H_g : ℝ} (hL : 0 ≤ L) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hμ : 0 < μ)
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hHg : 0 ≤ H_g)
    (x_init : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (H : ℕ → Matrix (Fin d) (Fin d) ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hnorm : ∀ j, 1 ≤ j → j ≤ k → ‖1 - M * diagOcpSecondMomentHat β₂ H j‖ < 1)
    (hA : ∀ j, 1 ≤ j → j ≤ k → ‖1 - M * diagOcpSecondMomentHat β₂ H j‖ ≤ ρ)
    (hD : ∀ j, 1 ≤ j → j ≤ k → ‖(diagOcpSecondMomentHat β₂ H j)⁻¹‖ ≤ μ⁻¹)
    (hg : ∀ j, 1 ≤ j → j ≤ k → ‖g j‖ ≤ H_g) :
    (L / 2) * ‖diagOcpAux β₁ (diagOcpTraj M β₁ β₂ x_init g H) (k + 1) -
        diagOcpAux β₁ (diagOcpTraj M β₁ β₂ x_init g H) k‖ ^ 2 ≤
      4 * (L * ((1 / ((1 - β₁) ^ 2 * μ)) ^ 2 + (β₁ / ((1 - β₁) ^ 2 * μ)) ^ 2) * H_g ^ 2) := by
  have h1m_pos : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁
  rcases lt_or_ge k 2 with hk_lt | hk2
  · have hk_eq : k = 1 := by omega
    subst hk_eq
    have hdiff := diagOcpAux_succ_sub hβ₁₁.ne x_init g H le_rfl hnorm
    have hm1 := norm_diagOcpFirstMomentHat_le_div hβ₁₀ hβ₁₁ hHg g le_rfl hg
    have hG1 : ‖diagOcpGamma M (diagOcpSecondMomentHat β₂ H 1) 1‖ ≤ 2 * μ⁻¹ := by
      have h := norm_diagOcpGamma_le (hA 1 le_rfl le_rfl) (hD 1 le_rfl le_rfl) 1
      have hρ2 : ρ ^ (1 + 1) ≤ 1 := pow_le_one₀ hρ₀ hρ₁.le
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hμ.le))
    have hnorm_diff : ‖diagOcpAux β₁ (diagOcpTraj M β₁ β₂ x_init g H) 2 -
        diagOcpAux β₁ (diagOcpTraj M β₁ β₂ x_init g H) 1‖ ≤
        (1 - β₁)⁻¹ * (2 * μ⁻¹) * (H_g / (1 - β₁)) := by
      have h0 : (β₁ / (1 - β₁)) • Matrix.toEuclideanLin
          (diagOcpGamma M (diagOcpSecondMomentHat β₂ H 0) 0)
          (diagOcpFirstMomentHat β₁ g 0) = 0 := by simp
      rw [hdiff, h0, add_zero, norm_smul, Real.norm_of_nonpos (by linarith [inv_pos.mpr h1m_pos]),
        neg_neg]
      exact (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hG1 hm1 (norm_nonneg _) (by positivity)))
        (inv_nonneg.mpr h1m_pos.le)).trans_eq (by ring)
    have hcalc : (L / 2) * ((1 - β₁)⁻¹ * (2 * μ⁻¹) * (H_g / (1 - β₁))) ^ 2 =
        2 * (L * (1 / ((1 - β₁) ^ 2 * μ)) ^ 2 * H_g ^ 2) := by
      field_simp [h1m_pos.ne', hμ.ne']
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_diff 2)
      (by positivity : 0 ≤ L / 2)
    rw [hcalc] at hsq
    have hnn1 : 0 ≤ L * (1 / ((1 - β₁) ^ 2 * μ)) ^ 2 * H_g ^ 2 := by positivity
    have hnn2 : 0 ≤ L * (β₁ / ((1 - β₁) ^ 2 * μ)) ^ 2 * H_g ^ 2 := by positivity
    linarith
  · have hraw := norm_diagOcpAux_sub_sq_le hβ₁₀ hβ₁₁ hρ₀ hμ hHg x_init g H hk2 hnorm hA hD hg
    have hk1' : 1 ≤ k - 1 := by omega
    have hden1 : (1 - β₁) ^ 2 * μ ≤ (1 - β₁) * (1 - β₁ ^ k) * μ := by
      have := mul_le_mul_of_nonneg_left (one_sub_pow_ge_one_sub' hβ₁₀ hβ₁₁ hk) h1m_pos.le
      nlinarith [hμ.le]
    have hden2 : (1 - β₁) ^ 2 * μ ≤ (1 - β₁) * (1 - β₁ ^ (k - 1)) * μ := by
      have := mul_le_mul_of_nonneg_left (one_sub_pow_ge_one_sub' hβ₁₀ hβ₁₁ hk1') h1m_pos.le
      nlinarith [hμ.le]
    have hnum1 : (1 + ρ ^ (k + 1)) * H_g ≤ 2 * H_g :=
      mul_le_mul_of_nonneg_right (by linarith [pow_le_one₀ hρ₀ hρ₁.le (n := k + 1)]) hHg
    have hA_le : ((1 + ρ ^ (k + 1)) * H_g) / ((1 - β₁) * (1 - β₁ ^ k) * μ) ≤
        2 * (H_g / ((1 - β₁) ^ 2 * μ)) :=
      (div_le_div₀ (by positivity) hnum1 (by positivity : 0 < (1 - β₁) ^ 2 * μ) hden1).trans_eq
        (by ring)
    have hnum2 : β₁ * (1 + ρ ^ k) * H_g ≤ 2 * (β₁ * H_g) := by
      have h1 : 1 + ρ ^ k ≤ 2 := by linarith [pow_le_one₀ hρ₀ hρ₁.le (n := k)]
      linarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hβ₁₀ hHg)]
    have hB_le : (β₁ * (1 + ρ ^ k) * H_g) / ((1 - β₁) * (1 - β₁ ^ (k - 1)) * μ) ≤
        2 * (β₁ * H_g / ((1 - β₁) ^ 2 * μ)) :=
      (div_le_div₀ (by positivity) hnum2 (by positivity : 0 < (1 - β₁) ^ 2 * μ) hden2).trans_eq
        (by ring)
    have hA_nn : 0 ≤ ((1 + ρ ^ (k + 1)) * H_g) / ((1 - β₁) * (1 - β₁ ^ k) * μ) := by
      have h1 : 0 < 1 - β₁ ^ k := one_sub_pow_pos hβ₁₀ hβ₁₁ hk
      positivity
    have hB_nn : 0 ≤ (β₁ * (1 + ρ ^ k) * H_g) / ((1 - β₁) * (1 - β₁ ^ (k - 1)) * μ) := by
      have h1 : 0 < 1 - β₁ ^ (k - 1) := one_sub_pow_pos hβ₁₀ hβ₁₁ hk1'
      positivity
    have hsqA : (((1 + ρ ^ (k + 1)) * H_g) / ((1 - β₁) * (1 - β₁ ^ k) * μ)) ^ 2 ≤
        4 * (H_g / ((1 - β₁) ^ 2 * μ)) ^ 2 :=
      (pow_le_pow_left₀ hA_nn hA_le 2).trans_eq (by ring)
    have hsqB : ((β₁ * (1 + ρ ^ k) * H_g) / ((1 - β₁) * (1 - β₁ ^ (k - 1)) * μ)) ^ 2 ≤
        4 * (β₁ * H_g / ((1 - β₁) ^ 2 * μ)) ^ 2 :=
      (pow_le_pow_left₀ hB_nn hB_le 2).trans_eq (by ring)
    exact ((mul_le_mul_of_nonneg_left hraw (by positivity)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsqA zero_le_two)
        (mul_le_mul_of_nonneg_left hsqB zero_le_two)) (by positivity))).trans_eq (by ring)

/-- **Non-asymptotic bounded-gradient telescoping bound**: under `L`-smooth `f ≥ f_*`
with scalar learning rate `0 < α ≤ μ / (2 G_d^2)`, `β₁, β₂ ∈ [0, 1)`, bounded gradients
(`‖∇f(x)‖ ≤ H_grad`, `‖g_j(ω)‖ ≤ H_g`), bounded noise variance (`𝔼[‖ζ_k‖^2] ≤ σ_g^2`), and
clipped Hessian bounds `μ I ⪯ H_j(ω) ⪯ G_d I`,
`min_{k ∈ [1, T]} 𝔼[‖∇f(x_k)‖^2] ≤ ((f(x_init) - f_*) + R_T) / (((α * μ) / G_d) * T)`. -/
theorem diagOcp_bounded_grad_telescoping_bound [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {L f_star μ G_d α β₁ β₂ H_grad H_g σ_g : ℝ}
    (hL : 0 ≤ L) (hμ : 0 < μ) (hG : 0 < G_d)
    (hα₀ : 0 < α) (hα_le : α ≤ μ / (2 * G_d ^ 2))
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hHgrad : 0 ≤ H_grad) (hHg : 0 ≤ H_g) (hσ : 0 ≤ σ_g)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f)
    (hlip : ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hlow : ∀ x, f_star ≤ f x) (hgrad_bd : ∀ x, ‖gradient f x‖ ≤ H_grad)
    (x_init : EuclideanSpace ℝ (Fin d))
    (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hζ : ∀ j, Measurable (ζ j)) (hH : ∀ j, Measurable (H j))
    (hg_bd : ∀ j ω, 1 ≤ j → ‖diagOcpStochasticGrad (α • 1) β₁ β₂ f x_init ζ H j ω‖ ≤ H_g)
    (hζ_var : ∀ k, 1 ≤ k → ∫ ω, ‖ζ k ω‖ ^ 2 ∂P ≤ σ_g ^ 2)
    (hζ_sq : ∀ k, Integrable (fun ω ↦ ‖ζ k ω‖ ^ 2) P)
    (hH_lo : ∀ j ω, 1 ≤ j → (H j ω - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hH_hi : ∀ j ω, 1 ≤ j → (G_d • (1 : Matrix (Fin d) (Fin d) ℝ) - H j ω).PosSemidef)
    {T : ℕ} (hT : 1 ≤ T) :
    let M := α • (1 : Matrix (Fin d) (Fin d) ℝ)
    let x := diagOcpStochasticIter M β₁ β₂ f x_init ζ H
    let γ := (α * μ) / G_d
    (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
        (fun k ↦ ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂P) ≤
      (f x_init - f_star + diagOcpBoundedResidual L μ α β₁ H_grad H_g σ_g T) / (γ * T) := by
  dsimp only
  obtain ⟨_, _, hdesc⟩ := smooth_descent_of_lipschitz_gradient hL hf hlip
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  set M : Matrix (Fin d) (Fin d) ℝ := α • 1
  set x := diagOcpStochasticIter M β₁ β₂ f x_init ζ H
  set g := diagOcpStochasticGrad M β₁ β₂ f x_init ζ H
  set z := fun j ω ↦ diagOcpAux β₁ (fun i ↦ x i ω) j
  set D_hat := fun j ω ↦ diagOcpSecondMomentHat β₂ (fun i ↦ H i ω) j
  set m_hat := fun j ω ↦ diagOcpFirstMomentHat β₁ (fun i ↦ g i ω) j
  have hαG : α ≤ 1 / G_d := step_size_le_inv_Gd hG hα_le hH_lo hH_hi
  have hD_lo : ∀ j ω, 1 ≤ j → (D_hat j ω - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    fun j ω hj ↦ posSemidef_diagOcpSecondMomentHat_sub hβ₂₀ hβ₂₁ (fun i ↦ H i ω) hj
      fun i hi _ ↦ hH_lo i ω hi
  have hD_hi : ∀ j ω, 1 ≤ j → (G_d • (1 : Matrix (Fin d) (Fin d) ℝ) - D_hat j ω).PosSemidef :=
    fun j ω hj ↦ posSemidef_sub_diagOcpSecondMomentHat hβ₂₀ hβ₂₁ (fun i ↦ H i ω) hj
      fun i hi _ ↦ hH_hi i ω hi
  set ρ : ℝ := 1 - α * μ
  have hcontr : ∀ j ω, 1 ≤ j → ‖1 - M * D_hat j ω‖ ≤ ρ ∧ ρ < 1 := fun j ω hj ↦
    norm_one_sub_smul_secondMomentHat_le hμ hG hα₀ hαG (hD_lo j ω hj) (hD_hi j ω hj)
  have hρ₀ : 0 ≤ ρ := (norm_nonneg _).trans (hcontr 1 (Classical.arbitrary Ω) le_rfl).1
  have hρ₁ : ρ < 1 := (hcontr 1 (Classical.arbitrary Ω) le_rfl).2
  have hDinv : ∀ j ω, 1 ≤ j → ‖(D_hat j ω)⁻¹‖ ≤ μ⁻¹ :=
    fun j ω hj ↦ norm_diagOcpSecondMomentHat_inv_le hμ hβ₂₀ hβ₂₁ (fun i ↦ H i ω) hj
      fun i hi _ ↦ hH_lo i ω hi
  have hfz_int : ∀ k, Integrable (fun ω ↦ f (z k ω)) P := fun k ↦
    integrable_comp_diagOcpAux_of_bounded_stochasticGrad hL hμ hρ₁ hβ₁₀ hβ₁₁ hHg hf hlip
      x_init hζ hH (fun j ω hj ↦ (hcontr j ω hj).1) hDinv hg_bd k
  have hgrad_sq_int : ∀ k, Integrable (fun ω ↦ ‖gradient f (x k ω)‖ ^ 2) P := fun k ↦
    integrable_norm_gradient_diagOcpStochasticIter_sq M β₁ β₂ hgrad_bd x_init hζ hH k
  set γ : ℝ := (α * μ) / G_d
  have hγ_pos : 0 < γ := div_pos (mul_pos hα₀ hμ) hG
  have h1m_pos : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁
  have hx_meas : ∀ j, Measurable (x j) :=
    fun j ↦ measurable_diagOcpStochasticIter M β₁ β₂ f x_init hζ hH j
  have hz_meas : ∀ j, Measurable (z j) := fun j ↦ by
    rw [show z j = fun ω ↦ x j ω + (β₁ / (1 - β₁)) • (x j ω - x (j - 1) ω) from
      funext fun ω ↦ diagOcpAux_apply β₁ (fun i ↦ x i ω) j]
    exact (hx_meas j).add (((hx_meas j).sub (hx_meas (j - 1))).const_smul (β₁ / (1 - β₁)))
  have hD_meas : ∀ j, Measurable (D_hat j) :=
    fun j ↦ measurable_diagOcpSecondMomentHat_local β₂ hH j
  have hstep_int : ∀ k ∈ Finset.Icc 1 T,
      γ * ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂P ≤
        (∫ ω, f (z k ω) ∂P - ∫ ω, f (z (k + 1) ω) ∂P) +
          ((β₁ / (1 - β₁)) * H_grad * (2 * (1 + ρ ^ k) * μ⁻¹) * (H_g / (1 - β₁)) +
            (1 - β₁)⁻¹ * (2 * σ_g * H_grad / μ) +
            4 * ((1 - β₁)⁻¹ ^ 2 * L * (β₁ / (1 - β₁)) * μ⁻¹ ^ 2 * H_g * H_grad) +
            4 * (L * ((1 / ((1 - β₁) ^ 2 * μ)) ^ 2 +
              (β₁ / ((1 - β₁) ^ 2 * μ)) ^ 2) * H_g ^ 2)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have h1mk_pos : 0 < 1 - β₁ ^ k := one_sub_pow_pos hβ₁₀ hβ₁₁ hk1
    have h1mk_le : 1 - β₁ ^ k ≤ 1 := by linarith [pow_nonneg hβ₁₀ k]
    have hr2_meas : Measurable (fun ω ↦ diagOcpRes2 M β₁ (gradient f (z k ω)) (D_hat k ω)
        (ζ k ω) k) := by
      simp only [diagOcpRes2_def]
      exact measurable_const.mul
        (Measurable.inner ((TauCeti.measurable_gradient f).comp (hz_meas k))
          (measurable_gamma_mul_vec_local M (hD_meas k) (hζ k) k))
    obtain ⟨hr2_abs_int, hr2_exp⟩ := integral_abs_diagOcpRes2_le hβ₁₀ hβ₁₁ hρ₀ hρ₁ hμ hHgrad hσ
      hk1 (fun ω ↦ hgrad_bd (z k ω)) (fun ω ↦ (hcontr k ω hk1).1) (fun ω ↦ hDinv k ω hk1)
      (hζ k) hr2_meas (hζ_var k hk1) (hζ_sq k)
    set R1_bd := (β₁ / (1 - β₁)) * H_grad * (2 * (1 + ρ ^ k) * μ⁻¹) * (H_g / (1 - β₁))
    set R3_bd := 4 * ((1 - β₁)⁻¹ ^ 2 * L * (β₁ / (1 - β₁)) * μ⁻¹ ^ 2 * H_g * H_grad)
    set Sm_bd := 4 * (L * ((1 / ((1 - β₁) ^ 2 * μ)) ^ 2 + (β₁ / ((1 - β₁) ^ 2 * μ)) ^ 2) *
      H_g ^ 2)
    have hpt : ∀ ω, γ * ‖gradient f (x k ω)‖ ^ 2 ≤
        (f (z k ω) - f (z (k + 1) ω)) +
          (R1_bd + |diagOcpRes2 M β₁ (gradient f (z k ω)) (D_hat k ω) (ζ k ω) k| +
            R3_bd + Sm_bd) := fun ω ↦ by
      have hsm := hdesc (z k ω) (z (k + 1) ω)
      have hx_traj : ∀ j, x j ω =
          diagOcpTraj M β₁ β₂ x_init (fun i ↦ g i ω) (fun i ↦ H i ω) j :=
        fun j ↦ diagOcpStochasticIter_eq_diagOcpTraj M β₁ β₂ f x_init ζ H j ω
      have hinner_eq := inner_grad_diagOcpAux_sub_eq hβ₁₀ hβ₁₁ x_init
        (gradient f (z k ω)) (gradient f (x k ω)) (ζ k ω) (fun i ↦ g i ω) (fun i ↦ H i ω) hk1
        (diagOcpStochasticGrad_eq_stochasticGrad M β₁ β₂ f x_init ζ H k ω)
        (fun j hj1 _ ↦ (hcontr j ω hj1).1.trans_lt hρ₁)
      have hcoerc := (inner_diagOcpGamma_smul_ge hμ hG hα₀ hαG (hD_lo k ω hk1) (hD_hi k ω hk1)
        k (gradient f (x k ω))).2.2
      have hmain : -(1 - β₁ ^ k)⁻¹ *
            ⟪gradient f (x k ω), Matrix.toEuclideanLin (diagOcpGamma M (D_hat k ω) k)
              (gradient f (x k ω))⟫ ≤ -γ * ‖gradient f (x k ω)‖ ^ 2 := by
        have h1 : γ * ‖gradient f (x k ω)‖ ^ 2 ≤ (1 - β₁ ^ k)⁻¹ *
            ⟪gradient f (x k ω), Matrix.toEuclideanLin (diagOcpGamma M (D_hat k ω) k)
              (gradient f (x k ω))⟫ :=
          (one_mul _).symm.trans_le (mul_le_mul ((one_le_inv₀ h1mk_pos).mpr h1mk_le) hcoerc
            (mul_nonneg hγ_pos.le (sq_nonneg _)) (inv_nonneg.mpr h1mk_pos.le))
        linarith
      have hr1_le : diagOcpRes1 M β₁ (gradient f (z k ω)) (D_hat (k - 1) ω) (D_hat k ω)
          (m_hat (k - 1) ω) k ≤ R1_bd := by
        rcases lt_or_ge k 2 with hk_lt | hk2
        · have hk_eq : k = 1 := by omega
          subst hk_eq
          simp only [diagOcpRes1_def, Nat.sub_self, m_hat, diagOcpFirstMomentHat_zero, map_zero,
            inner_zero_right, mul_zero]; dsimp only [R1_bd]; positivity
        · exact (le_abs_self _).trans (abs_diagOcpRes1_le hβ₁₀ hβ₁₁ hρ₀ hρ₁ hμ hHgrad hHg
            (gradient f (z k ω)) (fun i ↦ g i ω) hk2 (hgrad_bd _)
            (hcontr (k - 1) ω (by omega)).1 (hDinv (k - 1) ω (by omega)) (hcontr k ω hk1).1
            (hDinv k ω hk1) (fun j hj1 _ ↦ hg_bd j ω hj1))
      have hr3_le : diagOcpRes3 M β₁ (gradient f (z k ω)) (gradient f (x k ω))
          (D_hat k ω) k ≤ R3_bd := by
        rcases lt_or_ge k 2 with hk_lt | hk2
        · have hk_eq : k = 1 := by omega
          subst hk_eq
          have hz1 : z 1 ω = x_init := by simp [z, x]
          have hx1 : x 1 ω = x_init := diagOcpStochasticIter_one M β₁ β₂ f x_init ζ H ω
          rw [diagOcpRes3_apply, hz1, hx1, sub_self, inner_zero_left, mul_zero]
          dsimp only [R3_bd]; positivity
        · have hz_eq : z k ω - x k ω = -(β₁ / (1 - β₁)) •
              Matrix.toEuclideanLin (diagOcpGamma M (D_hat (k - 1) ω) (k - 1))
                (m_hat (k - 1) ω) := by
            obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
            have hstep : x (m + 2) ω - x (m + 1) ω =
                -Matrix.toEuclideanLin (diagOcpGamma M (D_hat (m + 1) ω) (m + 1))
                  (m_hat (m + 1) ω) := by
              rw [hx_traj (m + 2), hx_traj (m + 1), diagOcpTraj_succ_succ, sub_sub_cancel_left,
                diagOcpDir_eq_diagOcpGamma ((hcontr (m + 1) ω (Nat.succ_pos m)).1.trans_lt hρ₁)]
            rw [show z (m + 2) ω = x (m + 2) ω + (β₁ / (1 - β₁)) • (x (m + 2) ω - x (m + 1) ω)
              from diagOcpAux_apply β₁ (fun i ↦ x i ω) (m + 2), add_sub_cancel_left, hstep,
              smul_neg, neg_smul]; rfl
          have hraw := abs_diagOcpRes3_le hL hβ₁₀ hβ₁₁ hρ₀ hμ hHgrad hHg (gradient f (z k ω))
            (gradient f (x k ω)) (fun i ↦ g i ω) (z k ω) (x k ω) hk2 hz_eq (hlip _ _)
            (hgrad_bd _) (hcontr (k - 1) ω (by omega)).1 (hDinv (k - 1) ω (by omega))
            (hcontr k ω hk1).1 (hDinv k ω hk1) (fun j hj1 _ ↦ hg_bd j ω hj1)
          have hpow1 : 1 + ρ ^ k ≤ 2 := by linarith [pow_le_one₀ hρ₀ hρ₁.le (n := k)]
          have hpow2 : 1 + ρ ^ (k + 1) ≤ 2 := by linarith [pow_le_one₀ hρ₀ hρ₁.le (n := k + 1)]
          have hstep1 : (1 + ρ ^ k) * (1 + ρ ^ (k + 1)) ≤ 4 := by
            nlinarith [pow_nonneg hρ₀ k, pow_nonneg hρ₀ (k + 1)]
          have hbd_raw : (1 - β₁)⁻¹ ^ 2 * L * (β₁ / (1 - β₁)) * (1 + ρ ^ k) * (1 + ρ ^ (k + 1)) *
                μ⁻¹ ^ 2 * H_g * H_grad ≤ R3_bd := by
            dsimp only [R3_bd]
            have hnn1 : 0 ≤ (1 - β₁)⁻¹ ^ 2 * L * (β₁ / (1 - β₁)) := by positivity
            have hnn2 : 0 ≤ μ⁻¹ ^ 2 * H_g * H_grad := by positivity
            calc
              (1 - β₁)⁻¹ ^ 2 * L * (β₁ / (1 - β₁)) * (1 + ρ ^ k) * (1 + ρ ^ (k + 1)) *
                  μ⁻¹ ^ 2 * H_g * H_grad
                = ((1 - β₁)⁻¹ ^ 2 * L * (β₁ / (1 - β₁))) * ((1 + ρ ^ k) * (1 + ρ ^ (k + 1))) *
                    (μ⁻¹ ^ 2 * H_g * H_grad) := by ring
              _ ≤ ((1 - β₁)⁻¹ ^ 2 * L * (β₁ / (1 - β₁))) * 4 * (μ⁻¹ ^ 2 * H_g * H_grad) := by
                  gcongr
              _ = 4 * ((1 - β₁)⁻¹ ^ 2 * L * (β₁ / (1 - β₁)) * μ⁻¹ ^ 2 * H_g * H_grad) := by ring
          exact (le_abs_self _).trans (hraw.trans hbd_raw)
      have hsm_le : (L / 2) * ‖z (k + 1) ω - z k ω‖ ^ 2 ≤ Sm_bd := by
        have hz_k : z k ω = diagOcpAux β₁ (diagOcpTraj M β₁ β₂ x_init
            (fun i ↦ g i ω) (fun i ↦ H i ω)) k := by simp only [z, diagOcpAux_def, hx_traj]
        have hz_k1 : z (k + 1) ω = diagOcpAux β₁ (diagOcpTraj M β₁ β₂ x_init
            (fun i ↦ g i ω) (fun i ↦ H i ω)) (k + 1) := by simp only [z, diagOcpAux_def, hx_traj]
        rw [hz_k, hz_k1]
        exact bounded_sm_step_le hL hρ₀ hρ₁ hμ hβ₁₀ hβ₁₁ hHg x_init (fun i ↦ g i ω)
          (fun i ↦ H i ω) hk1 (fun j hj1 _ ↦ (hcontr j ω hj1).1.trans_lt hρ₁)
          (fun j hj1 _ ↦ (hcontr j ω hj1).1) (fun j hj1 _ ↦ hDinv j ω hj1)
          (fun j hj1 _ ↦ hg_bd j ω hj1)
      have hr2_le : diagOcpRes2 M β₁ (gradient f (z k ω)) (D_hat k ω) (ζ k ω) k ≤
          |diagOcpRes2 M β₁ (gradient f (z k ω)) (D_hat k ω) (ζ k ω) k| := le_abs_self _
      have hinner_val : ⟪gradient f (z k ω), z (k + 1) ω - z k ω⟫ =
          -(1 - β₁ ^ k)⁻¹ * ⟪gradient f (x k ω),
              Matrix.toEuclideanLin (diagOcpGamma M (D_hat k ω) k) (gradient f (x k ω))⟫ +
            (diagOcpRes1 M β₁ (gradient f (z k ω)) (D_hat (k - 1) ω) (D_hat k ω)
              (m_hat (k - 1) ω) k +
              diagOcpRes2 M β₁ (gradient f (z k ω)) (D_hat k ω) (ζ k ω) k +
              diagOcpRes3 M β₁ (gradient f (z k ω)) (gradient f (x k ω)) (D_hat k ω) k) := by
        simpa [z, x, hx_traj, D_hat, m_hat] using hinner_eq
      linarith
    have hi1 := hfz_int k
    have hi2 := hfz_int (k + 1)
    have hi3 : Integrable (fun _ : Ω ↦ R1_bd) P := integrable_const R1_bd
    have hi4 := hr2_abs_int
    have hi5 : Integrable (fun _ : Ω ↦ R3_bd) P := integrable_const R3_bd
    have hi6 : Integrable (fun _ : Ω ↦ Sm_bd) P := integrable_const Sm_bd
    have hdom_rhs : Integrable (fun ω ↦ (f (z k ω) - f (z (k + 1) ω)) +
        (R1_bd + |diagOcpRes2 M β₁ (gradient f (z k ω)) (D_hat k ω) (ζ k ω) k| +
          R3_bd + Sm_bd)) P :=
      (hi1.sub hi2).add (((hi3.add hi4).add hi5).add hi6)
    have hint_mono := integral_mono ((hgrad_sq_int k).const_mul γ) hdom_rhs hpt
    have hlhs_k : ∫ ω, γ * ‖gradient f (x k ω)‖ ^ 2 ∂P = γ * ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂P :=
      integral_const_mul γ _
    have ha1 : ∫ ω, (f (z k ω) - f (z (k + 1) ω)) +
          (R1_bd + |diagOcpRes2 M β₁ (gradient f (z k ω)) (D_hat k ω) (ζ k ω) k| +
            R3_bd + Sm_bd) ∂P =
        (∫ ω, f (z k ω) - f (z (k + 1) ω) ∂P) +
          ∫ ω, R1_bd + |diagOcpRes2 M β₁ (gradient f (z k ω)) (D_hat k ω) (ζ k ω) k| +
            R3_bd + Sm_bd ∂P :=
      integral_add (hi1.sub hi2) (((hi3.add hi4).add hi5).add hi6)
    have hs1 : ∫ ω, f (z k ω) - f (z (k + 1) ω) ∂P =
        ∫ ω, f (z k ω) ∂P - ∫ ω, f (z (k + 1) ω) ∂P := integral_sub hi1 hi2
    have ha2 : ∫ ω, R1_bd + |diagOcpRes2 M β₁ (gradient f (z k ω)) (D_hat k ω) (ζ k ω) k| +
          R3_bd + Sm_bd ∂P =
        (∫ ω, R1_bd + |diagOcpRes2 M β₁ (gradient f (z k ω)) (D_hat k ω) (ζ k ω) k| +
          R3_bd ∂P) + ∫ _ω : Ω, Sm_bd ∂P :=
      integral_add ((hi3.add hi4).add hi5) hi6
    have ha3 : ∫ ω, R1_bd + |diagOcpRes2 M β₁ (gradient f (z k ω)) (D_hat k ω) (ζ k ω) k| +
          R3_bd ∂P =
        (∫ ω, R1_bd + |diagOcpRes2 M β₁ (gradient f (z k ω)) (D_hat k ω) (ζ k ω) k| ∂P) +
          ∫ _ω : Ω, R3_bd ∂P :=
      integral_add (hi3.add hi4) hi5
    have ha4 : ∫ ω, R1_bd + |diagOcpRes2 M β₁ (gradient f (z k ω)) (D_hat k ω) (ζ k ω) k| ∂P =
        (∫ _ω : Ω, R1_bd ∂P) +
          ∫ ω, |diagOcpRes2 M β₁ (gradient f (z k ω)) (D_hat k ω) (ζ k ω) k| ∂P :=
      integral_add hi3 hi4
    have hcon_r1 : ∫ _ω : Ω, R1_bd ∂P = R1_bd := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hcon_r3 : ∫ _ω : Ω, R3_bd ∂P = R3_bd := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hcon_sm : ∫ _ω : Ω, Sm_bd ∂P = Sm_bd := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith [hint_mono, hlhs_k, ha1, hs1, ha2, ha3, ha4, hcon_r1, hcon_r3, hcon_sm, hr2_exp]
  have hsum_steps : γ * ∑ k ∈ Finset.Icc 1 T, ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂P ≤
      (f x_init - f_star) + diagOcpBoundedResidual L μ α β₁ H_grad H_g σ_g T := by
    have hsum1 := Finset.sum_le_sum hstep_int
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum1
    have htel_exp := tel_sum_Icc hT (fun k ↦ ∫ ω, f (z k ω) ∂P)
    have hz1_int : ∫ ω, f (z 1 ω) ∂P = f x_init := by
      have hz1_eq : (fun ω ↦ f (z 1 ω)) = fun _ ↦ f x_init := funext fun ω ↦ by
        simp [z, x]
      rw [hz1_eq, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hzT_low : f_star ≤ ∫ ω, f (z (T + 1) ω) ∂P := by
      have hconst := integral_mono (integrable_const f_star) (hfz_int (T + 1))
        (fun ω ↦ hlow (z (T + 1) ω))
      rwa [integral_const, probReal_univ, smul_eq_mul, one_mul] at hconst
    set c1 := (β₁ / (1 - β₁)) * H_grad * (2 * μ⁻¹) * (H_g / (1 - β₁))
    set c2 := (1 - β₁)⁻¹ * (2 * σ_g * H_grad / μ)
    set c3 := (1 - β₁)⁻¹ ^ 2 * L * (β₁ / (1 - β₁)) * μ⁻¹ ^ 2 * H_g * H_grad
    set c4 := L * ((1 / ((1 - β₁) ^ 2 * μ)) ^ 2 + (β₁ / ((1 - β₁) ^ 2 * μ)) ^ 2) * H_g ^ 2
    have hgeom_sum : ∑ k ∈ Finset.Icc 1 T, ρ ^ k ≤ (1 - ρ)⁻¹ := by
      have h1 : ∑ k ∈ Finset.Icc 1 T, ρ ^ k ≤ ∑ k ∈ Finset.Icc 1 T, ρ ^ (k - 1) :=
        Finset.sum_le_sum fun k hk ↦ by
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          rw [show k = (k - 1) + 1 by omega, pow_succ]
          exact mul_le_of_le_one_right (pow_nonneg hρ₀ _) hρ₁.le
      have hbij : ∑ k ∈ Finset.Icc 1 T, ρ ^ (k - 1) = ∑ m ∈ Finset.range T, ρ ^ m := by
        refine Finset.sum_bij (fun k _ ↦ k - 1) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
          (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
        · simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
        · simp only [Finset.mem_Icc] at hk₁ hk₂; omega
        · simp only [Finset.mem_range] at hm
          exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      rw [hbij] at h1
      have hmul := geom_sum_mul ρ T
      have hle1 : (∑ i ∈ Finset.range T, ρ ^ i) * (1 - ρ) ≤ 1 := by
        linarith [pow_nonneg hρ₀ T]
      exact h1.trans ((le_div_iff₀ (sub_pos.mpr hρ₁)).mpr hle1 |>.trans_eq (by rw [one_div]))
    have hc1_nn : 0 ≤ c1 := by positivity
    have hr1_sum : ∑ k ∈ Finset.Icc 1 T,
          (β₁ / (1 - β₁)) * H_grad * (2 * (1 + ρ ^ k) * μ⁻¹) * (H_g / (1 - β₁)) ≤
        c1 * (1 - ρ)⁻¹ + c1 * (T : ℝ) := by
      have hrewrite : ∀ k ∈ Finset.Icc 1 T,
          (β₁ / (1 - β₁)) * H_grad * (2 * (1 + ρ ^ k) * μ⁻¹) * (H_g / (1 - β₁)) =
            c1 * ρ ^ k + c1 := fun k _ ↦ by dsimp only [c1]; ring
      rw [Finset.sum_congr rfl hrewrite, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul,
        mul_comm (T : ℝ) c1]
      exact add_le_add (mul_le_mul_of_nonneg_left hgeom_sum hc1_nn) le_rfl
    have hconst_sum : ∑ _k ∈ Finset.Icc 1 T, (c2 + 4 * c3 + 4 * c4) =
        (T : ℝ) * (c2 + 4 * c3 + 4 * c4) := by
      rw [Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul]
    have hr_bound : ∑ k ∈ Finset.Icc 1 T,
          ((β₁ / (1 - β₁)) * H_grad * (2 * (1 + ρ ^ k) * μ⁻¹) * (H_g / (1 - β₁)) + c2 +
            4 * c3 + 4 * c4) ≤
        diagOcpBoundedResidual L μ α β₁ H_grad H_g σ_g T := by
      have hrw : ∀ k ∈ Finset.Icc 1 T,
          (β₁ / (1 - β₁)) * H_grad * (2 * (1 + ρ ^ k) * μ⁻¹) * (H_g / (1 - β₁)) + c2 +
            4 * c3 + 4 * c4 =
            (β₁ / (1 - β₁)) * H_grad * (2 * (1 + ρ ^ k) * μ⁻¹) * (H_g / (1 - β₁)) +
              (c2 + 4 * c3 + 4 * c4) := fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hrw, Finset.sum_add_distrib, hconst_sum, diagOcpBoundedResidual_def]
      dsimp only [ρ, c1, c2, c3, c4] at hr1_sum ⊢
      linarith
    have htel_le : ∑ k ∈ Finset.Icc 1 T, (∫ ω, f (z k ω) ∂P - ∫ ω, f (z (k + 1) ω) ∂P) ≤
        f x_init - f_star := by rw [htel_exp, hz1_int]; linarith
    exact hsum1.trans (add_le_add htel_le (by simpa only [add_assoc] using hr_bound))
  have hγT_pos : 0 < γ * T := mul_pos hγ_pos (Nat.cast_pos.mpr hT)
  have hfinal := (mul_le_mul_of_nonneg_left
    (min_le_avg_finset hT (fun k ↦ ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂P)) hγ_pos.le).trans hsum_steps
  rw [← mul_assoc, mul_comm γ (T : ℝ)] at hfinal
  exact (le_div_iff₀ hγT_pos).mpr (by linarith)

private lemma expected_grad_sum_le_of_pathwise [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {L f_star μ G_d α β₁ β₂ : ℝ} (hL : 0 ≤ L) (hμ : 0 < μ) (hG : 0 < G_d)
    (hα₀ : 0 < α) (hα_le : α ≤ μ / (2 * G_d ^ 2))
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f)
    (hlip : ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hlow : ∀ x, f_star ≤ f x)
    (x_init : EuclideanSpace ℝ (Fin d))
    (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hζ : ∀ j, Measurable (ζ j)) (hH : ∀ j, Measurable (H j))
    (hζ_sq : ∀ k, Integrable (fun ω ↦ ‖ζ k ω‖ ^ 2) P)
    (hH_lo : ∀ j ω, 1 ≤ j → (H j ω - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hH_hi : ∀ j ω, 1 ≤ j → (G_d • (1 : Matrix (Fin d) (Fin d) ℝ) - H j ω).PosSemidef)
    (hdom : diagOcpErrorCoeff L μ β₁ < (3 / 4 : ℝ) * ((α * μ) / G_d))
    {T : ℕ} (hT : 1 ≤ T) :
    let M := α • (1 : Matrix (Fin d) (Fin d) ℝ)
    let x := diagOcpStochasticIter M β₁ β₂ f x_init ζ H
    let c_desc := (3 / 4 : ℝ) * ((α * μ) / G_d) - diagOcpErrorCoeff L μ β₁
    c_desc * ((T : ℝ) * (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
        (fun k ↦ ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂P)) ≤
      (f x_init - f_star) +
        diagOcpNoiseCoeff L μ G_d α β₁ * ∑ k ∈ Finset.Icc 1 T, ∫ ω, ‖ζ k ω‖ ^ 2 ∂P := by
  dsimp only
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  set M : Matrix (Fin d) (Fin d) ℝ := α • 1
  set x := diagOcpStochasticIter M β₁ β₂ f x_init ζ H
  set c_desc := (3 / 4 : ℝ) * ((α * μ) / G_d) - diagOcpErrorCoeff L μ β₁
  have hc_pos : 0 ≤ c_desc := (sub_pos.mpr hdom).le
  have hαG : α ≤ 1 / G_d := step_size_le_inv_Gd hG hα_le hH_lo hH_hi
  have hcontr : ∀ j ω, 1 ≤ j →
      ‖1 - M * diagOcpSecondMomentHat β₂ (fun i ↦ H i ω) j‖ ≤ 1 - α * μ := fun j ω hj ↦
    (norm_one_sub_smul_secondMomentHat_le hμ hG hα₀ hαG
      (posSemidef_diagOcpSecondMomentHat_sub hβ₂₀ hβ₂₁ (fun i ↦ H i ω) hj
        fun i hi _ ↦ hH_lo i ω hi)
      (posSemidef_sub_diagOcpSecondMomentHat hβ₂₀ hβ₂₁ (fun i ↦ H i ω) hj
        fun i hi _ ↦ hH_hi i ω hi)).1
  have hDinv : ∀ j ω, 1 ≤ j →
      ‖(diagOcpSecondMomentHat β₂ (fun i ↦ H i ω) j)⁻¹‖ ≤ μ⁻¹ := fun j ω hj ↦
    norm_diagOcpSecondMomentHat_inv_le hμ hβ₂₀ hβ₂₁ (fun i ↦ H i ω) hj fun i hi _ ↦ hH_lo i ω hi
  have hgrad_int : ∀ k, Integrable (fun ω ↦ ‖gradient f (x k ω)‖ ^ 2) P := fun k ↦
    (integrable_norm_gradient_diagOcpStochasticIter_sq_of_sq_integrable hL hμ
      (by linarith [mul_pos hα₀ hμ]) hβ₁₀ hβ₁₁ hf hlip x_init hζ hH hζ_sq hcontr hDinv k).2.1
  have hint_exp := integral_mono
    ((integrable_finsetSum _ fun k _ ↦ hgrad_int k).const_mul c_desc)
    ((integrable_const _).add ((integrable_finsetSum _ fun k _ ↦ hζ_sq k).const_mul _))
    fun ω ↦ diagOcp_pathwise_grad_sum_le hL hμ hG hα₀ hα_le hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hf hlip hlow
      x_init ζ H hH_lo hH_hi hT ω
  have hlhs_eq : ∫ ω, c_desc * ∑ k ∈ Finset.Icc 1 T, ‖gradient f (x k ω)‖ ^ 2 ∂P =
      c_desc * ∑ k ∈ Finset.Icc 1 T, ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂P := by
    rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hgrad_int k]
  have hrhs_eq : ∫ ω, ((f x_init - f_star) +
        diagOcpNoiseCoeff L μ G_d α β₁ * ∑ k ∈ Finset.Icc 1 T, ‖ζ k ω‖ ^ 2) ∂P =
      (f x_init - f_star) +
        diagOcpNoiseCoeff L μ G_d α β₁ * ∑ k ∈ Finset.Icc 1 T, ∫ ω, ‖ζ k ω‖ ^ 2 ∂P := by
    rw [integral_add (integrable_const _) ((integrable_finsetSum _ fun k _ ↦ hζ_sq k).const_mul _),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, integral_finsetSum _ fun k _ ↦ hζ_sq k]
  change ∫ ω, c_desc * ∑ k ∈ Finset.Icc 1 T, ‖gradient f (x k ω)‖ ^ 2 ∂P ≤
    ∫ ω, ((f x_init - f_star) +
      diagOcpNoiseCoeff L μ G_d α β₁ * ∑ k ∈ Finset.Icc 1 T, ‖ζ k ω‖ ^ 2) ∂P at hint_exp
  rw [hlhs_eq, hrhs_eq] at hint_exp
  exact (mul_le_mul_of_nonneg_left
    (min_le_avg_finset hT (fun k ↦ ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂P)) hc_pos).trans hint_exp

/-- **Sharp non-asymptotic neighborhood bound (`O(1 / T) + O(σ_g^2)`)**: without bounded true or
stochastic gradients, for `L`-smooth `f ≥ f_*`, `0 < μ`, `0 < G_d`,
`0 < α ≤ μ / (2 G_d^2)`, `β₁, β₂ ∈ [0, 1)`, `𝔼[‖ζ_k‖^2] ≤ σ_g^2`, `μ I ⪯ H_j ⪯ G_d I`, and
curvature-momentum dominance `diagOcpErrorCoeff L μ β₁ < (3 / 4) * ((α * μ) / G_d)`,
`min_{k ∈ [1, T]} 𝔼[‖∇f(x_k)‖^2] ≤ (f(x_init) - f_*) / (c_desc * T) +
  (diagOcpNoiseCoeff L μ G_d α β₁ / c_desc) * σ_g^2`. -/
theorem diagOcp_min_grad_norm_sq_neighborhood_bound [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {L f_star μ G_d α β₁ β₂ σ_g : ℝ}
    (hL : 0 ≤ L) (hμ : 0 < μ) (hG : 0 < G_d)
    (hα₀ : 0 < α) (hα_le : α ≤ μ / (2 * G_d ^ 2))
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f)
    (hlip : ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hlow : ∀ x, f_star ≤ f x)
    (x_init : EuclideanSpace ℝ (Fin d))
    (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hζ : ∀ j, Measurable (ζ j)) (hH : ∀ j, Measurable (H j))
    (hζ_var : ∀ k, 1 ≤ k → ∫ ω, ‖ζ k ω‖ ^ 2 ∂P ≤ σ_g ^ 2)
    (hζ_sq : ∀ k, Integrable (fun ω ↦ ‖ζ k ω‖ ^ 2) P)
    (hH_lo : ∀ j ω, 1 ≤ j → (H j ω - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hH_hi : ∀ j ω, 1 ≤ j → (G_d • (1 : Matrix (Fin d) (Fin d) ℝ) - H j ω).PosSemidef)
    (hdom : diagOcpErrorCoeff L μ β₁ < (3 / 4 : ℝ) * ((α * μ) / G_d))
    {T : ℕ} (hT : 1 ≤ T) :
    let M := α • (1 : Matrix (Fin d) (Fin d) ℝ)
    let x := diagOcpStochasticIter M β₁ β₂ f x_init ζ H
    let c_desc := (3 / 4 : ℝ) * ((α * μ) / G_d) - diagOcpErrorCoeff L μ β₁
    (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
        (fun k ↦ ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂P) ≤
      (f x_init - f_star) / (c_desc * T) +
        (diagOcpNoiseCoeff L μ G_d α β₁ / c_desc) * σ_g ^ 2 := by
  dsimp only
  set c_desc := (3 / 4 : ℝ) * ((α * μ) / G_d) - diagOcpErrorCoeff L μ β₁
  have hc_pos : 0 < c_desc := sub_pos.mpr hdom
  have hnoise_nn : 0 ≤ diagOcpNoiseCoeff L μ G_d α β₁ := by
    rw [diagOcpNoiseCoeff_def]
    have : 0 < (α * μ) / G_d := div_pos (mul_pos hα₀ hμ) hG
    have : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁
    positivity
  have hζ_sum_le : ∑ k ∈ Finset.Icc 1 T, ∫ ω, ‖ζ k ω‖ ^ 2 ∂P ≤ (T : ℝ) * σ_g ^ 2 := by
    have h1 := Finset.sum_le_sum fun k (hk : k ∈ Finset.Icc 1 T) ↦
      hζ_var k (Finset.mem_Icc.mp hk).1
    rwa [Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul] at h1
  have hcomb := (expected_grad_sum_le_of_pathwise hL hμ hG hα₀ hα_le hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hf hlip
    hlow x_init ζ H hζ hH hζ_sq hH_lo hH_hi hdom hT).trans (add_le_add
      (le_refl (f x_init - f_star)) (mul_le_mul_of_nonneg_left hζ_sum_le hnoise_nn))
  have hdiv : (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
        (fun k ↦ ∫ ω, ‖gradient f (diagOcpStochasticIter (α • 1) β₁ β₂ f x_init ζ H k ω)‖ ^ 2 ∂P) ≤
      ((f x_init - f_star) + diagOcpNoiseCoeff L μ G_d α β₁ * ((T : ℝ) * σ_g ^ 2)) /
        (c_desc * (T : ℝ)) := by
    rw [le_div_iff₀ (mul_pos hc_pos (Nat.cast_pos.mpr hT))]
    have hre : (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
          (fun k ↦ ∫ ω, ‖gradient f (diagOcpStochasticIter (α • 1) β₁ β₂ f x_init ζ H k ω)‖ ^ 2
            ∂P) * (c_desc * (T : ℝ)) =
        c_desc * ((T : ℝ) * (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
          (fun k ↦ ∫ ω, ‖gradient f (diagOcpStochasticIter (α • 1) β₁ β₂ f x_init ζ H k ω)‖ ^ 2
            ∂P)) := by ring
    exact hre.le.trans hcomb
  refine hdiv.trans_eq ?_
  field_simp [hc_pos.ne', (Nat.cast_pos.mpr hT).ne']

/-- **Sharp Repaired Convergence Rate (`O(1 / T)`)**: for `L`-smooth `f ≥ f_*`,
`0 < μ`, `0 < G_d`, `0 < α ≤ μ / (2 G_d^2)`, `β₁, β₂ ∈ [0, 1)`, `μ I ⪯ H_j ⪯ G_d I`,
curvature-momentum dominance `diagOcpErrorCoeff L μ β₁ < (3 / 4) * ((α * μ) / G_d)`, and
summable gradient-noise variance `∑_{k=1}^T 𝔼[‖ζ_k‖^2] ≤ S_ζ`, there exists `C > 0` such that
`min_{k ∈ [1, T]} 𝔼[‖∇f(x_k)‖^2] ≤ C / T` for every `T ≥ 1`. -/
theorem diagOcp_min_grad_norm_sq_inv_T_rate [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {L f_star μ G_d α β₁ β₂ S_ζ : ℝ}
    (hL : 0 ≤ L) (hμ : 0 < μ) (hG : 0 < G_d)
    (hα₀ : 0 < α) (hα_le : α ≤ μ / (2 * G_d ^ 2))
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1) (hS : 0 ≤ S_ζ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f)
    (hlip : ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hlow : ∀ x, f_star ≤ f x)
    (x_init : EuclideanSpace ℝ (Fin d))
    (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hζ : ∀ j, Measurable (ζ j)) (hH : ∀ j, Measurable (H j))
    (hζ_sum : ∀ T : ℕ, 1 ≤ T → ∑ k ∈ Finset.Icc 1 T, ∫ ω, ‖ζ k ω‖ ^ 2 ∂P ≤ S_ζ)
    (hζ_sq : ∀ k, Integrable (fun ω ↦ ‖ζ k ω‖ ^ 2) P)
    (hH_lo : ∀ j ω, 1 ≤ j → (H j ω - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hH_hi : ∀ j ω, 1 ≤ j → (G_d • (1 : Matrix (Fin d) (Fin d) ℝ) - H j ω).PosSemidef)
    (hdom : diagOcpErrorCoeff L μ β₁ < (3 / 4 : ℝ) * ((α * μ) / G_d)) :
    ∃ C > 0, ∀ (T : ℕ) (hT : 1 ≤ T),
      (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
        (fun k ↦ ∫ ω, ‖gradient f (diagOcpStochasticIter (α • 1) β₁ β₂ f x_init ζ H k ω)‖ ^ 2 ∂P) ≤
        C / (T : ℝ) := by
  set c_desc := (3 / 4 : ℝ) * ((α * μ) / G_d) - diagOcpErrorCoeff L μ β₁
  have hc_pos : 0 < c_desc := sub_pos.mpr hdom
  have hnoise_nn : 0 ≤ diagOcpNoiseCoeff L μ G_d α β₁ := by
    rw [diagOcpNoiseCoeff_def]
    have : 0 < (α * μ) / G_d := div_pos (mul_pos hα₀ hμ) hG
    have : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁
    positivity
  set num := (f x_init - f_star) + diagOcpNoiseCoeff L μ G_d α β₁ * S_ζ + 1
  have hnum_pos : 0 < num := by
    linarith [sub_nonneg.mpr (hlow x_init), mul_nonneg hnoise_nn hS]
  refine ⟨num / c_desc, div_pos hnum_pos hc_pos, fun T hT ↦ ?_⟩
  have hcomb := (expected_grad_sum_le_of_pathwise hL hμ hG hα₀ hα_le hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hf hlip
    hlow x_init ζ H hζ hH hζ_sq hH_lo hH_hi hdom hT).trans (add_le_add
      (le_refl (f x_init - f_star)) (mul_le_mul_of_nonneg_left (hζ_sum T hT) hnoise_nn))
  have hle_num : c_desc * ((T : ℝ) * (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
      (fun k ↦ ∫ ω, ‖gradient f (diagOcpStochasticIter (α • 1) β₁ β₂ f x_init ζ H k ω)‖ ^ 2 ∂P)) ≤
      num := hcomb.trans (by dsimp only [num]; linarith)
  rw [le_div_iff₀ (Nat.cast_pos.mpr hT), le_div_iff₀ hc_pos]
  linarith

end ConvergenceTheorems

end Papers.arxiv_2511_04232
