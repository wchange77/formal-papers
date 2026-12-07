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
# Diag-OCP Unbiased-Noise Non-Asymptotic Convergence Guarantees

Formalizes the sharpened `(A3)` unbiased-noise convergence bounds and `O(1 / T)` rate guarantees
for Diag-OCP in Section 4.3 and Appendix A.7 of *An Efficient Algorithm for Learning-Based Visual
Localization* (`arXiv:2511.04232v1`) inside `Papers.arxiv_2511_04232` under standard Lean
axioms, deriving `𝔼[⟪∇f(x_k), Γ_k ζ_k⟫] = 0` from `(A3)` conditional unbiasedness of `ζ_k`
given the historical filtration `diagOcpHistorySigma` up to `k - 1` joined with the Hessian history
`H_1, ..., H_k`.

## Main declarations

- **Coefficient unfolding & comparison**: `diagOcpUnbiasedNoiseCoeff_def`,
  `diagOcpUnbiasedNoiseCoeff_le_noiseCoeff`, `diagOcpUnbiasedNoiseCoeff_le_noiseCoeff_of_dom`.
- **Unbiased-noise convergence theorems**: `diagOcp_expected_grad_sum_le_of_unbiased`,
  `diagOcp_min_grad_norm_sq_unbiased_inv_T_rate`.
-/

public section

namespace Papers.arxiv_2511_04232

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

section UnbiasedConvergenceTheorems

variable {d : ℕ}

/-! ### Unbiased noise coefficient unfolding and comparisons -/

/-- Defining equation for `diagOcpUnbiasedNoiseCoeff`. -/
theorem diagOcpUnbiasedNoiseCoeff_def (L μ β₁ : ℝ) :
    diagOcpUnbiasedNoiseCoeff L μ β₁ =
      let cz := β₁ / ((1 - β₁) * μ)
      let c3 := (L * β₁) / ((1 - β₁) ^ 2 * μ ^ 2)
      L / (2 * (1 - β₁) ^ 2 * μ ^ 2) +
        (4 / (1 - β₁)) * (L / ((1 - β₁) ^ 2 * μ ^ 2) + cz + 4 * L * cz ^ 2 + c3 / 2) := rfl

/-- Under the step-smoothness guard `L * ((α * μ) / G_d) ≤ 4`, the unbiased noise-amplification
coefficient is bounded above by the pathwise noise-amplification coefficient. -/
theorem diagOcpUnbiasedNoiseCoeff_le_noiseCoeff {L μ G_d α β₁ : ℝ}
    (hμ : 0 < μ) (hG : 0 < G_d) (hα : 0 < α)
    (hβ₁₁ : β₁ < 1) (hLγ : L * ((α * μ) / G_d) ≤ 4) :
    diagOcpUnbiasedNoiseCoeff L μ β₁ ≤ diagOcpNoiseCoeff L μ G_d α β₁ := by
  rw [diagOcpUnbiasedNoiseCoeff_def]
  change _ ≤ let cz := β₁ / ((1 - β₁) * μ); let c3 := (L * β₁) / ((1 - β₁) ^ 2 * μ ^ 2)
    let γ := (α * μ) / G_d
    1 / ((1 - β₁) ^ 2 * μ ^ 2 * γ) + L / (4 * (1 - β₁) ^ 2 * μ ^ 2) +
      (4 / (1 - β₁)) * (L / ((1 - β₁) ^ 2 * μ ^ 2) + cz + 4 * L * cz ^ 2 + c3 / 2)
  have h1m : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁
  have hγ : 0 < (α * μ) / G_d := div_pos (mul_pos hα hμ) hG
  have heq : 1 / ((1 - β₁) ^ 2 * μ ^ 2 * ((α * μ) / G_d)) +
        L / (4 * (1 - β₁) ^ 2 * μ ^ 2) - L / (2 * (1 - β₁) ^ 2 * μ ^ 2) =
      (4 - L * ((α * μ) / G_d)) / (4 * (1 - β₁) ^ 2 * μ ^ 2 * ((α * μ) / G_d)) := by
    field_simp [h1m.ne', hμ.ne', hγ.ne']; ring
  linarith [div_nonneg (sub_nonneg.mpr hLγ)
    (by positivity : 0 ≤ 4 * (1 - β₁) ^ 2 * μ ^ 2 * ((α * μ) / G_d))]

/-- In the convergence dominance regime `diagOcpErrorCoeff L μ β₁ < (3 / 4) * ((α * μ) / G_d)`
with `μ ≤ G_d` and `α ≤ 1 / G_d`, the unbiased noise coefficient is bounded above by the pathwise
noise coefficient automatically. -/
theorem diagOcpUnbiasedNoiseCoeff_le_noiseCoeff_of_dom {L μ G_d α β₁ : ℝ}
    (hL : 0 ≤ L) (hμ : 0 < μ) (hG : 0 < G_d) (hα₀ : 0 < α)
    (hμG : μ ≤ G_d) (hαG : α ≤ 1 / G_d) (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1)
    (hdom : diagOcpErrorCoeff L μ β₁ < (3 / 4 : ℝ) * ((α * μ) / G_d)) :
    diagOcpUnbiasedNoiseCoeff L μ β₁ ≤ diagOcpNoiseCoeff L μ G_d α β₁ := by
  have h1m_pos : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁
  have herr_lo : 4 * L / μ ^ 2 ≤ diagOcpErrorCoeff L μ β₁ := by
    change 4 * L / μ ^ 2 ≤ let cz := β₁ / ((1 - β₁) * μ)
      let c3 := (L * β₁) / ((1 - β₁) ^ 2 * μ ^ 2)
      cz + c3 / 2 +
        (4 / (1 - β₁)) * (L / ((1 - β₁) ^ 2 * μ ^ 2) + cz + 4 * L * cz ^ 2 + c3 / 2)
    dsimp only
    have h1 : 4 * L / μ ^ 2 ≤ (4 / (1 - β₁)) * (L / ((1 - β₁) ^ 2 * μ ^ 2)) := by
      have hp : (1 - β₁) ^ 3 ≤ 1 := pow_le_one₀ (n := 3) h1m_pos.le (by linarith)
      exact (div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * L) (by positivity)
        (mul_le_of_le_one_left (sq_nonneg μ) hp)).trans_eq (by field_simp [h1m_pos.ne', hμ.ne'])
    have h2 : 0 ≤ β₁ / ((1 - β₁) * μ) + (L * β₁) / ((1 - β₁) ^ 2 * μ ^ 2) / 2 +
        (4 / (1 - β₁)) * (β₁ / ((1 - β₁) * μ) + 4 * L * (β₁ / ((1 - β₁) * μ)) ^ 2 +
          (L * β₁) / ((1 - β₁) ^ 2 * μ ^ 2) / 2) := by positivity
    linarith
  set γ : ℝ := (α * μ) / G_d; have hγ_pos : 0 < γ := div_pos (mul_pos hα₀ hμ) hG
  have hγμ_le : γ * μ ≤ 1 := by
    dsimp only [γ]
    calc (α * μ / G_d) * μ ≤ ((1 / G_d) * μ / G_d) * G_d := by gcongr
      _ = μ / G_d := by field_simp [hG.ne']
      _ ≤ 1 := (div_le_one hG).mpr hμG
  have hL_lt : L < (3 / 16 : ℝ) * γ * μ ^ 2 := by
    linarith [(div_lt_iff₀ (sq_pos_of_pos hμ)).mp (herr_lo.trans_lt hdom)]
  have hLγ_le : L * γ ≤ 4 := by
    have h1 : L * γ ≤ (3 / 16 : ℝ) * (γ * μ) ^ 2 :=
      (mul_le_mul_of_nonneg_right hL_lt.le hγ_pos.le).trans_eq (by ring)
    nlinarith [sq_nonneg (γ * μ - 1), mul_nonneg hγ_pos.le hμ.le]
  exact diagOcpUnbiasedNoiseCoeff_le_noiseCoeff hμ hG hα₀ hβ₁₁ hLγ_le
/-! ### Private algebraic, measurability, and per-step descent helpers -/
private lemma step_size_le_inv_Gd [NeZero d] {Ω : Type*} [Nonempty Ω] {μ G_d α : ℝ}
    (hG : 0 < G_d) (hα_le : α ≤ μ / (2 * G_d ^ 2)) {H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hH_lo : ∀ j ω, 1 ≤ j → (H j ω - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hH_hi : ∀ j ω, 1 ≤ j → (G_d • (1 : Matrix (Fin d) (Fin d) ℝ) - H j ω).PosSemidef) :
    α ≤ 1 / G_d := by
  let i0 : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  have h1 := (hH_lo 1 (Classical.arbitrary Ω) le_rfl).diag_nonneg (i := i0)
  have h2 := (hH_hi 1 (Classical.arbitrary Ω) le_rfl).diag_nonneg (i := i0)
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one] at h1 h2
  calc α ≤ μ / (2 * G_d ^ 2) := hα_le
    _ ≤ G_d / (2 * G_d ^ 2) := by gcongr; linarith
    _ = 1 / (2 * G_d) := by field_simp [hG.ne']
    _ ≤ 1 / G_d := by gcongr; linarith

private lemma min_le_avg_finset {T : ℕ} (hT : 1 ≤ T) (a : ℕ → ℝ) :
    (T : ℝ) * (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT) a ≤
      ∑ k ∈ Finset.Icc 1 T, a k := by
  have h1 := Finset.sum_le_sum
    (f := fun _ ↦ (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT) a)
    (g := a) fun k hk ↦ Finset.inf'_le a hk
  rwa [Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul] at h1
private lemma norm_toEuclideanLin_apply_le (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ‖Matrix.toEuclideanLin A v‖ ≤ ‖A‖ * ‖v‖ := by
  simpa [Matrix.l2_opNorm_def] using
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap A).le_opNorm v
private lemma res2_res3_unbiased_bound {M D_curr : Matrix (Fin d) (Fin d) ℝ}
    {L μ β₁ : ℝ} (hL : 0 ≤ L) (hμ : 0 < μ) (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1)
    (grad_z grad_x m_prev ζ_k : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk1 : 1 ≤ k)
    (hG_norm : ‖diagOcpGamma M D_curr k‖ ≤ μ⁻¹)
    (hgdiff : ‖grad_z - grad_x‖ ≤ L * (β₁ / ((1 - β₁) * μ)) * ‖m_prev‖) :
    let cz := β₁ / ((1 - β₁) * μ); let c3 := (L * β₁) / ((1 - β₁) ^ 2 * μ ^ 2)
    diagOcpRes2 M β₁ grad_z D_curr ζ_k k + diagOcpRes3 M β₁ grad_z grad_x D_curr k ≤
      -(1 - β₁ ^ k)⁻¹ * ⟪grad_x, Matrix.toEuclideanLin (diagOcpGamma M D_curr k) ζ_k⟫ +
        (c3 / 2) * ‖grad_x‖ ^ 2 + (L / (2 * (1 - β₁) ^ 2 * μ ^ 2)) * ‖ζ_k‖ ^ 2 +
        (L / 2 * cz ^ 2 + c3 / 2) * ‖m_prev‖ ^ 2 := by
  dsimp only; set cz := β₁ / ((1 - β₁) * μ); set c3 := (L * β₁) / ((1 - β₁) ^ 2 * μ ^ 2)
  have h1m_pos : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁; have hc3_nn : 0 ≤ c3 := by positivity
  have h1mk_pos : 0 < 1 - β₁ ^ k := one_sub_pow_pos hβ₁₀ hβ₁₁ hk1
  have hinv_le := inv_anti₀ h1m_pos (show 1 - β₁ ≤ 1 - β₁ ^ k by
    linarith [show β₁ ^ k ≤ β₁ by simpa using pow_le_pow_of_le_one hβ₁₀ hβ₁₁.le hk1])
  set vζ := Matrix.toEuclideanLin (diagOcpGamma M D_curr k) ζ_k
  set vx := Matrix.toEuclideanLin (diagOcpGamma M D_curr k) grad_x
  have hopζ := (norm_toEuclideanLin_apply_le _ ζ_k).trans (mul_le_mul_of_nonneg_right hG_norm
    (norm_nonneg _))
  have hopx := (norm_toEuclideanLin_apply_le _ grad_x).trans (mul_le_mul_of_nonneg_right hG_norm
    (norm_nonneg _))
  have hsplit : diagOcpRes2 M β₁ grad_z D_curr ζ_k k =
      -(1 - β₁ ^ k)⁻¹ * ⟪grad_x, vζ⟫ - (1 - β₁ ^ k)⁻¹ * ⟪grad_z - grad_x, vζ⟫ := by
    rw [diagOcpRes2_def]; dsimp only
    rw [show ⟪grad_z, vζ⟫ = ⟪grad_x, vζ⟫ + ⟪grad_z - grad_x, vζ⟫ by
      rw [← inner_add_left, add_sub_cancel]]; ring
  have h1ζ : -(1 - β₁ ^ k)⁻¹ * ⟪grad_z - grad_x, vζ⟫ ≤
      (1 - β₁ ^ k)⁻¹ * |⟪grad_z - grad_x, vζ⟫| := by
    nlinarith [neg_le_abs ⟪grad_z - grad_x, vζ⟫, inv_nonneg.mpr h1mk_pos.le]
  have hbdζ := (h1ζ.trans (mul_le_mul hinv_le ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul hgdiff hopζ (norm_nonneg _) (by positivity))) (abs_nonneg _)
    (inv_nonneg.mpr h1m_pos.le))).trans_eq (show (1 - β₁)⁻¹ * (L * cz * ‖m_prev‖ * (μ⁻¹ * ‖ζ_k‖)) =
      (1 - β₁)⁻¹ * (L * cz * ‖m_prev‖) * (μ⁻¹ * ‖ζ_k‖) by ring)
  have hmul := mul_le_mul_of_nonneg_left
    (show 2 * ((cz * ‖m_prev‖) * ((1 - β₁)⁻¹ * μ⁻¹ * ‖ζ_k‖)) ≤
        (cz * ‖m_prev‖) ^ 2 + ((1 - β₁)⁻¹ * μ⁻¹ * ‖ζ_k‖) ^ 2 by
      nlinarith [sq_nonneg (cz * ‖m_prev‖ - (1 - β₁)⁻¹ * μ⁻¹ * ‖ζ_k‖)])
    (by positivity : 0 ≤ L / 2)
  have heq1 : (L / 2) * (2 * ((cz * ‖m_prev‖) * ((1 - β₁)⁻¹ * μ⁻¹ * ‖ζ_k‖))) =
      (1 - β₁)⁻¹ * (L * cz * ‖m_prev‖) * (μ⁻¹ * ‖ζ_k‖) := by ring
  have heq2 : (L / 2) * ((cz * ‖m_prev‖) ^ 2 + ((1 - β₁)⁻¹ * μ⁻¹ * ‖ζ_k‖) ^ 2) =
      (L / 2 * cz ^ 2) * ‖m_prev‖ ^ 2 + (L / (2 * (1 - β₁) ^ 2 * μ ^ 2)) * ‖ζ_k‖ ^ 2 := by
    field_simp [h1m_pos.ne', hμ.ne']
  rw [diagOcpRes3_def]
  have h1x : -(1 - β₁ ^ k)⁻¹ * ⟪grad_z - grad_x, vx⟫ ≤
      (1 - β₁ ^ k)⁻¹ * |⟪grad_z - grad_x, vx⟫| := by
    nlinarith [neg_le_abs ⟪grad_z - grad_x, vx⟫, inv_nonneg.mpr h1mk_pos.le]
  have h2x := (h1x.trans (mul_le_mul hinv_le ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul hgdiff hopx (norm_nonneg _) (by positivity))) (abs_nonneg _)
    (inv_nonneg.mpr h1m_pos.le))).trans_eq
    (show (1 - β₁)⁻¹ * (L * cz * ‖m_prev‖ * (μ⁻¹ * ‖grad_x‖)) = c3 * ‖m_prev‖ * ‖grad_x‖ by
      dsimp only [c3, cz]; field_simp [h1m_pos.ne', hμ.ne'])
  have hyoung : c3 * ‖m_prev‖ * ‖grad_x‖ ≤ (c3 / 2) * ‖grad_x‖ ^ 2 + (c3 / 2) * ‖m_prev‖ ^ 2 := by
    nlinarith [sq_nonneg (‖grad_x‖ - ‖m_prev‖), hc3_nn]
  linarith

private lemma per_step_unbiased_descent_ineq [NeZero d] {L μ G_d α β₁ β₂ : ℝ}
    (hL : 0 ≤ L) (hμ : 0 < μ) (hG : 0 < G_d) (hα₀ : 0 < α) (hαG : α ≤ 1 / G_d)
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) {f : EuclideanSpace ℝ (Fin d) → ℝ}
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
    (hGamma_norm : ∀ j, 1 ≤ j → ‖diagOcpGamma (α • 1) (diagOcpSecondMomentHat β₂ Hω j) j‖ ≤ μ⁻¹) :
    let M : Matrix (Fin d) (Fin d) ℝ := α • 1; let xω := diagOcpTraj M β₁ β₂ x_init gω Hω
    let zω := diagOcpAux β₁ xω; let m_hatω := diagOcpFirstMomentHat β₁ gω
    let γ := (α * μ) / G_d; let cz := β₁ / ((1 - β₁) * μ)
    let c3 := (L * β₁) / ((1 - β₁) ^ 2 * μ ^ 2)
    let C_m := L / ((1 - β₁) ^ 2 * μ ^ 2) + cz + 4 * L * cz ^ 2 + c3 / 2
    f (zω (k + 1)) - f (zω k) ≤
      -γ * ‖gradient f (xω k)‖ ^ 2 + (cz + c3 / 2) * ‖gradient f (xω k)‖ ^ 2 +
        -(1 - β₁ ^ k)⁻¹ * ⟪gradient f (xω k),
          Matrix.toEuclideanLin (diagOcpGamma M (diagOcpSecondMomentHat β₂ Hω k) k) ζ_k⟫ +
        (L / (2 * (1 - β₁) ^ 2 * μ ^ 2)) * ‖ζ_k‖ ^ 2 +
        C_m * (‖m_hatω k‖ ^ 2 + ‖m_hatω (k - 1)‖ ^ 2) := by
  dsimp only; set M : Matrix (Fin d) (Fin d) ℝ := α • 1; set xω := diagOcpTraj M β₁ β₂ x_init gω Hω
  set zω := diagOcpAux β₁ xω; set D_hatω := diagOcpSecondMomentHat β₂ Hω
  set m_hatω := diagOcpFirstMomentHat β₁ gω; set γ : ℝ := (α * μ) / G_d
  set cz : ℝ := β₁ / ((1 - β₁) * μ); set c3 : ℝ := (L * β₁) / ((1 - β₁) ^ 2 * μ ^ 2)
  set C_m : ℝ := L / ((1 - β₁) ^ 2 * μ ^ 2) + cz + 4 * L * cz ^ 2 + c3 / 2
  have hγ_pos : 0 < γ := div_pos (mul_pos hα₀ hμ) hG; have h1m_pos : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁
  have hcz_nn : 0 ≤ cz := by positivity
  have hsm := hdesc (zω k) (zω (k + 1))
  have hinner_val : ⟪gradient f (zω k), zω (k + 1) - zω k⟫ =
      -(1 - β₁ ^ k)⁻¹ * ⟪gradient f (xω k),
          Matrix.toEuclideanLin (diagOcpGamma M (D_hatω k) k) (gradient f (xω k))⟫ +
        (diagOcpRes1 M β₁ (gradient f (zω k)) (D_hatω (k - 1)) (D_hatω k) (m_hatω (k - 1)) k +
          diagOcpRes2 M β₁ (gradient f (zω k)) (D_hatω k) ζ_k k +
          diagOcpRes3 M β₁ (gradient f (zω k)) (gradient f (xω k)) (D_hatω k) k) := by
    have h := inner_grad_diagOcpAux_sub_eq hβ₁₀ hβ₁₁ x_init
      (gradient f (zω k)) (gradient f (xω k)) ζ_k gω Hω hk1 hg_k (fun j hj1 _ ↦ hnorm j hj1)
    rw [diagOcpRes_def] at h; simpa [zω, xω, D_hatω, m_hatω] using h
  have h1mk_pos : 0 < 1 - β₁ ^ k := one_sub_pow_pos hβ₁₀ hβ₁₁ hk1
  have hcoerc := (inner_diagOcpGamma_smul_ge hμ hG hα₀ hαG (hD_lo k hk1) (hD_hi k hk1)
    k (gradient f (xω k))).2.2
  have hmain : -(1 - β₁ ^ k)⁻¹ * ⟪gradient f (xω k),
        Matrix.toEuclideanLin (diagOcpGamma M (D_hatω k) k) (gradient f (xω k))⟫ ≤
      -γ * ‖gradient f (xω k)‖ ^ 2 := by
    linarith [(one_mul _).symm.trans_le (mul_le_mul ((one_le_inv₀ h1mk_pos).mpr
      (by linarith [pow_nonneg hβ₁₀ k])) hcoerc (mul_nonneg hγ_pos.le (sq_nonneg _))
      (inv_nonneg.mpr h1mk_pos.le))]
  have hz_diff_norm : ‖zω k - xω k‖ ≤ cz * ‖m_hatω (k - 1)‖ := by
    rcases k with _ | _ | m
    · omega
    · simp only [zω, xω, Nat.sub_self, m_hatω, diagOcpFirstMomentHat_zero, norm_zero, mul_zero]
      rw [diagOcpAux_one, diagOcpTraj_one, sub_self, norm_zero]
    · have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have hx_diff : xω (m + 2) - xω (m + 1) =
          -Matrix.toEuclideanLin (diagOcpGamma M (D_hatω (m + 1)) (m + 1)) (m_hatω (m + 1)) := by
        change diagOcpTraj M β₁ β₂ x_init gω Hω (m + 2) - diagOcpTraj M β₁ β₂ x_init gω Hω (m + 1) =
          _
        rw [diagOcpTraj_succ_succ, sub_sub_cancel_left,
          diagOcpDir_eq_diagOcpGamma (hnorm (m + 1) hm1)]
      have hz_eq : zω (m + 2) - xω (m + 2) = (β₁ / (1 - β₁)) • (xω (m + 2) - xω (m + 1)) := by
        rw [show zω (m + 2) = xω (m + 2) + (β₁ / (1 - β₁)) • (xω (m + 2) - xω (m + 1)) from
          diagOcpAux_apply β₁ xω (m + 2)]; abel
      rw [hz_eq, hx_diff, norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg hβ₁₀ h1m_pos.le)]
      refine (mul_le_mul_of_nonneg_left ((norm_toEuclideanLin_apply_le _ (m_hatω (m + 1))).trans
        (mul_le_mul_of_nonneg_right (hGamma_norm (m + 1) hm1) (norm_nonneg _)))
        (div_nonneg hβ₁₀ h1m_pos.le)).trans_eq ?_
      rw [show m + 2 - 1 = m + 1 by omega]; dsimp only [cz]
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  have hgdiff : ‖gradient f (zω k) - gradient f (xω k)‖ ≤ L * cz * ‖m_hatω (k - 1)‖ := by
    rw [mul_assoc]; exact (hlip (zω k) (xω k)).trans (mul_le_mul_of_nonneg_left hz_diff_norm hL)
  have hgrad_z_bd : ‖gradient f (zω k)‖ ≤ ‖gradient f (xω k)‖ + L * cz * ‖m_hatω (k - 1)‖ := by
    have ht := norm_add_le (gradient f (zω k) - gradient f (xω k)) (gradient f (xω k))
    rw [sub_add_cancel] at ht; linarith
  have hr1 : diagOcpRes1 M β₁ (gradient f (zω k)) (D_hatω (k - 1)) (D_hatω k) (m_hatω (k - 1)) k ≤
      cz * ‖gradient f (xω k)‖ ^ 2 + (cz + 2 * L * cz ^ 2) * ‖m_hatω (k - 1)‖ ^ 2 := by
    rcases lt_or_ge k 2 with hk_lt | hk2
    · obtain rfl : k = 1 := by omega
      simp only [diagOcpRes1_def, Nat.sub_self, m_hatω, diagOcpFirstMomentHat_zero, map_zero,
        inner_zero_right, mul_zero]; positivity
    · have h1m_k1 : 0 ≤ 1 - β₁ ^ (k - 1) := sub_nonneg.mpr (pow_le_one₀ hβ₁₀ hβ₁₁.le)
      have hratio_le : (1 - β₁ ^ (k - 1)) / (1 - β₁ ^ k) ≤ 1 := by
        rw [div_le_one h1mk_pos]
        linarith [show β₁ ^ k ≤ β₁ ^ (k - 1) by
          rw [show k = (k - 1) + 1 by omega, pow_succ]
          exact mul_le_of_le_one_right (pow_nonneg hβ₁₀ _) hβ₁₁.le]
      have hA_norm : ‖diagOcpGamma (α • 1) (D_hatω (k - 1)) (k - 1) -
          ((1 - β₁ ^ (k - 1)) / (1 - β₁ ^ k)) • diagOcpGamma (α • 1) (D_hatω k) k‖ ≤
            2 * μ⁻¹ := by
        calc _ ≤ ‖diagOcpGamma (α • 1) (D_hatω (k - 1)) (k - 1)‖ +
              ‖((1 - β₁ ^ (k - 1)) / (1 - β₁ ^ k)) • diagOcpGamma (α • 1) (D_hatω k) k‖ :=
            norm_sub_le _ _
          _ ≤ μ⁻¹ + 1 * μ⁻¹ := by
              rw [norm_smul, Real.norm_of_nonneg (div_nonneg h1m_k1 h1mk_pos.le)]
              exact add_le_add (hGamma_norm (k - 1) (by omega))
                (mul_le_mul hratio_le (hGamma_norm k hk1) (norm_nonneg _) zero_le_one)
          _ = 2 * μ⁻¹ := by ring
      rw [diagOcpRes1_def]; dsimp only [M]
      have hop := (norm_toEuclideanLin_apply_le _ (m_hatω (k - 1))).trans
        (mul_le_mul_of_nonneg_right hA_norm (norm_nonneg _))
      have h1 := (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        ((abs_real_inner_le_norm (gradient f (zω k)) _).trans
          (mul_le_mul_of_nonneg_left hop (norm_nonneg _))))
        (div_nonneg hβ₁₀ h1m_pos.le)).trans_eq
        (show (β₁ / (1 - β₁)) * (‖gradient f (zω k)‖ * (2 * μ⁻¹ * ‖m_hatω (k - 1)‖)) =
          2 * cz * ‖gradient f (zω k)‖ * ‖m_hatω (k - 1)‖ by
            dsimp only [cz]; field_simp [h1m_pos.ne', hμ.ne'])
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hgrad_z_bd (by positivity : 0 ≤ 2 * cz))
        (norm_nonneg (m_hatω (k - 1)))
      have hyoung : 2 * cz * ‖gradient f (xω k)‖ * ‖m_hatω (k - 1)‖ ≤
          cz * ‖gradient f (xω k)‖ ^ 2 + cz * ‖m_hatω (k - 1)‖ ^ 2 := by
        nlinarith [sq_nonneg (‖gradient f (xω k)‖ - ‖m_hatω (k - 1)‖), hcz_nn]
      linarith
  have hr23 := res2_res3_unbiased_bound hL hμ hβ₁₀ hβ₁₁ (gradient f (zω k)) (gradient f (xω k))
    (m_hatω (k - 1)) ζ_k hk1 (hGamma_norm k hk1) hgdiff
  have hsm_clean : (L / 2) * ‖zω (k + 1) - zω k‖ ^ 2 ≤
      (L / ((1 - β₁) ^ 2 * μ ^ 2)) * ‖m_hatω k‖ ^ 2 +
        (L * (β₁ / ((1 - β₁) * μ)) ^ 2) * ‖m_hatω (k - 1)‖ ^ 2 := by
    have h1 : ‖-((1 - β₁)⁻¹) • Matrix.toEuclideanLin (diagOcpGamma M (D_hatω k) k) (m_hatω k)‖ ≤
        ((1 - β₁)⁻¹ * μ⁻¹) * ‖m_hatω k‖ := by
      rw [norm_smul, Real.norm_of_nonpos (by linarith [inv_pos.mpr h1m_pos]), neg_neg]
      exact (mul_le_mul_of_nonneg_left ((norm_toEuclideanLin_apply_le _ (m_hatω k)).trans
        (mul_le_mul_of_nonneg_right (hGamma_norm k hk1) (norm_nonneg _)))
        (inv_nonneg.mpr h1m_pos.le)).trans_eq (by ring)
    have h2 : ‖(β₁ / (1 - β₁)) •
        Matrix.toEuclideanLin (diagOcpGamma M (D_hatω (k - 1)) (k - 1)) (m_hatω (k - 1))‖ ≤
        (β₁ / ((1 - β₁) * μ)) * ‖m_hatω (k - 1)‖ := by
      rcases k with _ | _ | m
      · omega
      · simp [m_hatω]
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hβ₁₀ h1m_pos.le)]
        refine (mul_le_mul_of_nonneg_left ((norm_toEuclideanLin_apply_le _ (m_hatω (m + 1))).trans
          (mul_le_mul_of_nonneg_right (hGamma_norm (m + 1) (Nat.succ_pos m)) (norm_nonneg _)))
          (div_nonneg hβ₁₀ h1m_pos.le)).trans_eq ?_
        rw [show m + 2 - 1 = m + 1 by omega, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    have htri : ‖zω (k + 1) - zω k‖ ≤
        ((1 - β₁)⁻¹ * μ⁻¹) * ‖m_hatω k‖ + (β₁ / ((1 - β₁) * μ)) * ‖m_hatω (k - 1)‖ := by
      rw [show zω (k + 1) - zω k =
        diagOcpAux β₁ (diagOcpTraj M β₁ β₂ x_init gω Hω) (k + 1) -
          diagOcpAux β₁ (diagOcpTraj M β₁ β₂ x_init gω Hω) k from rfl,
        diagOcpAux_succ_sub hβ₁₁.ne x_init gω Hω hk1 (fun j hj1 _ ↦ hnorm j hj1)]
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    set A := ((1 - β₁)⁻¹ * μ⁻¹) * ‖m_hatω k‖; set B := (β₁ / ((1 - β₁) * μ)) * ‖m_hatω (k - 1)‖
    refine (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
      (show (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 by nlinarith [sq_nonneg (A - B)]))
      (by positivity)).trans_eq ?_
    dsimp only [A, B]; field_simp [h1m_pos.ne', hμ.ne']
  have hm1_bd : (L / ((1 - β₁) ^ 2 * μ ^ 2)) * ‖m_hatω k‖ ^ 2 ≤ C_m * ‖m_hatω k‖ ^ 2 :=
    mul_le_mul_of_nonneg_right
      (by dsimp only [C_m]; linarith [show 0 ≤ cz + 4 * L * cz ^ 2 + c3 / 2 by positivity])
      (sq_nonneg _)
  have hm2_bd : (cz + (7 / 2 : ℝ) * L * cz ^ 2 + c3 / 2) * ‖m_hatω (k - 1)‖ ^ 2 ≤
      C_m * ‖m_hatω (k - 1)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by dsimp only [C_m]; linarith
      [show 0 ≤ L / ((1 - β₁) ^ 2 * μ ^ 2) by positivity, show 0 ≤ L * cz ^ 2 by positivity])
      (sq_nonneg _)
  linarith

private lemma pathwise_unbiased_grad_sum_le [NeZero d] {Ω : Type*}
    {L f_star μ G_d α β₁ β₂ : ℝ} (hL : 0 ≤ L) (hμ : 0 < μ) (hG : 0 < G_d)
    (hα₀ : 0 < α) (hα_le : α ≤ μ / (2 * G_d ^ 2))
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f)
    (hlip : ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hlow : ∀ x, f_star ≤ f x) (x_init : EuclideanSpace ℝ (Fin d))
    (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hH_lo : ∀ j ω, 1 ≤ j → (H j ω - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hH_hi : ∀ j ω, 1 ≤ j → (G_d • (1 : Matrix (Fin d) (Fin d) ℝ) - H j ω).PosSemidef)
    {T : ℕ} (hT : 1 ≤ T) (ω : Ω) :
    let M := α • (1 : Matrix (Fin d) (Fin d) ℝ); let x := diagOcpStochasticIter M β₁ β₂ f x_init ζ H
    let D_hat := fun k ω ↦ diagOcpSecondMomentHat β₂ (fun i ↦ H i ω) k; let γ := (α * μ) / G_d
    (γ - diagOcpErrorCoeff L μ β₁) * ∑ k ∈ Finset.Icc 1 T, ‖gradient f (x k ω)‖ ^ 2 ≤
      (f x_init - f_star) + diagOcpUnbiasedNoiseCoeff L μ β₁ * ∑ k ∈ Finset.Icc 1 T, ‖ζ k ω‖ ^ 2 +
        ∑ k ∈ Finset.Icc 1 T, -(1 - β₁ ^ k)⁻¹ *
          ⟪gradient f (x k ω), Matrix.toEuclideanLin (diagOcpGamma M (D_hat k ω) k) (ζ k ω)⟫ := by
  dsimp only; obtain ⟨_, _, hdesc⟩ := smooth_descent_of_lipschitz_gradient hL hf hlip
  have : Nonempty Ω := ⟨ω⟩; set M : Matrix (Fin d) (Fin d) ℝ := α • 1
  set gω : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦ diagOcpStochasticGrad M β₁ β₂ f x_init ζ H j ω
  set Hω : ℕ → Matrix (Fin d) (Fin d) ℝ := fun j ↦ H j ω
  set xω := diagOcpTraj M β₁ β₂ x_init gω Hω; set zω := diagOcpAux β₁ xω
  set D_hatω := diagOcpSecondMomentHat β₂ Hω; set m_hatω := diagOcpFirstMomentHat β₁ gω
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
  set γ : ℝ := (α * μ) / G_d; set cz : ℝ := β₁ / ((1 - β₁) * μ)
  set c3 : ℝ := (L * β₁) / ((1 - β₁) ^ 2 * μ ^ 2)
  set C_m : ℝ := L / ((1 - β₁) ^ 2 * μ ^ 2) + cz + 4 * L * cz ^ 2 + c3 / 2
  have h1m_pos : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁; have hCm_nn : 0 ≤ C_m := by positivity
  have hper_step : ∀ k ∈ Finset.Icc 1 T, f (zω (k + 1)) - f (zω k) ≤
      -γ * ‖gradient f (xω k)‖ ^ 2 + (cz + c3 / 2) * ‖gradient f (xω k)‖ ^ 2 +
        -(1 - β₁ ^ k)⁻¹ * ⟪gradient f (xω k),
          Matrix.toEuclideanLin (diagOcpGamma M (D_hatω k) k) (ζ k ω)⟫ +
        (L / (2 * (1 - β₁) ^ 2 * μ ^ 2)) * ‖ζ k ω‖ ^ 2 +
        C_m * (‖m_hatω k‖ ^ 2 + ‖m_hatω (k - 1)‖ ^ 2) :=
    fun k hk ↦ per_step_unbiased_descent_ineq hL hμ hG hα₀ hαG hβ₁₀ hβ₁₁ hlip hdesc x_init gω Hω
      (ζ k ω) hD_lo hD_hi (Finset.mem_Icc.mp hk).1
      (by rw [show gω k = diagOcpStochasticGrad M β₁ β₂ f x_init ζ H k ω from rfl,
        diagOcpStochasticGrad_eq_stochasticGrad, hx_eq])
      (fun j hj1 ↦ hnorm j hj1) (fun j hj1 ↦ hGamma_norm j hj1)
  have hlow_tel : f_star - f x_init ≤ ∑ k ∈ Finset.Icc 1 T, (f (zω (k + 1)) - f (zω k)) := by
    have htel : ∀ n, 1 ≤ n →
        ∑ k ∈ Finset.Icc 1 n, (f (zω k) - f (zω (k + 1))) = f (zω 1) - f (zω (n + 1)) := by
      intro n
      induction n with
      | zero => intro h; contradiction
      | succ m ih =>
        intro hm
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hp
        · simp
        · rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp), ih hp]; ring
    have hneg := congrArg Neg.neg (htel T hT); simp only [← Finset.sum_neg_distrib, neg_sub] at hneg
    rw [show ∑ k ∈ Finset.Icc 1 T, (f (zω (k + 1)) - f (zω k)) = f (zω (T + 1)) - f (zω 1) by
      simpa using hneg, show zω 1 = x_init from diagOcpAux_one M β₁ β₂ x_init gω Hω]
    linarith [hlow (zω (T + 1))]
  have hsum_step : ∑ k ∈ Finset.Icc 1 T, (f (zω (k + 1)) - f (zω k)) ≤
      -(γ - (cz + c3 / 2)) * ∑ k ∈ Finset.Icc 1 T, ‖gradient f (xω k)‖ ^ 2 +
        ∑ k ∈ Finset.Icc 1 T, -(1 - β₁ ^ k)⁻¹ *
          ⟪gradient f (xω k), Matrix.toEuclideanLin (diagOcpGamma M (D_hatω k) k) (ζ k ω)⟫ +
        (L / (2 * (1 - β₁) ^ 2 * μ ^ 2)) * ∑ k ∈ Finset.Icc 1 T, ‖ζ k ω‖ ^ 2 +
        C_m * (∑ k ∈ Finset.Icc 1 T, ‖m_hatω k‖ ^ 2 +
          ∑ k ∈ Finset.Icc 1 T, ‖m_hatω (k - 1)‖ ^ 2) := by
    have h1 := Finset.sum_le_sum hper_step
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1; exact h1.trans_eq (by ring)
  have hm_sum1 := sum_norm_diagOcpFirstMomentHat_sq_le hβ₁₀ hβ₁₁ gω T
  have hm_sum2 := sum_norm_diagOcpFirstMomentHat_pred_sq_le hβ₁₀ hβ₁₁ gω T
  have hg_sq_sum : ∑ j ∈ Finset.Icc 1 T, ‖gω j‖ ^ 2 ≤
      2 * ∑ j ∈ Finset.Icc 1 T, ‖gradient f (xω j)‖ ^ 2 +
        2 * ∑ j ∈ Finset.Icc 1 T, ‖ζ j ω‖ ^ 2 := by
    have h1 := Finset.sum_le_sum (s := Finset.Icc 1 T) fun j _ ↦ show
        ‖gω j‖ ^ 2 ≤ 2 * ‖gradient f (xω j)‖ ^ 2 + 2 * ‖ζ j ω‖ ^ 2 by
      have htri : ‖gω j‖ ≤ ‖gradient f (xω j)‖ + ‖ζ j ω‖ := by
        simpa [gω, diagOcpStochasticGrad_def, hx_eq] using norm_add_le (gradient f (xω j)) (ζ j ω)
      nlinarith [sq_nonneg (‖gradient f (xω j)‖ - ‖ζ j ω‖), norm_nonneg (gω j)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1; exact h1
  have hm_tot : C_m * (∑ k ∈ Finset.Icc 1 T, ‖m_hatω k‖ ^ 2 +
      ∑ k ∈ Finset.Icc 1 T, ‖m_hatω (k - 1)‖ ^ 2) ≤
      (4 * C_m / (1 - β₁)) * ∑ j ∈ Finset.Icc 1 T, ‖gradient f (xω j)‖ ^ 2 +
        (4 * C_m / (1 - β₁)) * ∑ j ∈ Finset.Icc 1 T, ‖ζ j ω‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left ((show ∑ k ∈ Finset.Icc 1 T, ‖m_hatω k‖ ^ 2 +
      ∑ k ∈ Finset.Icc 1 T, ‖m_hatω (k - 1)‖ ^ 2 ≤
        (2 * (1 - β₁)⁻¹) * ∑ j ∈ Finset.Icc 1 T, ‖gω j‖ ^ 2
      by linarith).trans (mul_le_mul_of_nonneg_left hg_sq_sum (by positivity))) hCm_nn).trans_eq
      (by field_simp [h1m_pos.ne']; ring)
  have herr_eq : diagOcpErrorCoeff L μ β₁ = cz + c3 / 2 + 4 * C_m / (1 - β₁) := by
    change (let cz := β₁ / ((1 - β₁) * μ); let c3 := (L * β₁) / ((1 - β₁) ^ 2 * μ ^ 2)
      cz + c3 / 2 +
        (4 / (1 - β₁)) * (L / ((1 - β₁) ^ 2 * μ ^ 2) + cz + 4 * L * cz ^ 2 + c3 / 2)) = _
    dsimp only [cz, c3, C_m]; ring
  have hnoise_eq : diagOcpUnbiasedNoiseCoeff L μ β₁ =
      L / (2 * (1 - β₁) ^ 2 * μ ^ 2) + 4 * C_m / (1 - β₁) := by
    rw [diagOcpUnbiasedNoiseCoeff_def]; dsimp only [cz, c3, C_m]; ring
  simp_rw [hx_eq]; rw [herr_eq, hnoise_eq]; linarith

private lemma measurable_diagOcpGamma_prefix {Ω : Type*} [MeasurableSpace Ω]
    (M : Matrix (Fin d) (Fin d) ℝ) (β₂ : ℝ) (H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    {k : ℕ} (hk : 1 ≤ k) (hH : ∀ j, 1 ≤ j → j ≤ k → Measurable (H j)) :
    Measurable (fun ω ↦ diagOcpGamma M (diagOcpSecondMomentHat β₂ (fun i ↦ H i ω) k) k) := by
  have hsmul : ∀ c {A : Ω → Matrix (Fin d) (Fin d) ℝ}, Measurable A →
      Measurable (fun ω ↦ c • A ω) := fun c {A} hA ↦ Matrix.measurable_iff.mpr fun i j ↦
    (measurable_const.mul ((Matrix.measurable_apply (i := i) (j := j)).comp hA) :
      Measurable (fun ω ↦ c * A ω i j))
  have hsub : ∀ {A B : Ω → Matrix (Fin d) (Fin d) ℝ}, Measurable A → Measurable B →
      Measurable (fun ω ↦ A ω - B ω) := fun {A B} hA hB ↦ Matrix.measurable_iff.mpr fun i j ↦
    ((Matrix.measurable_apply (i := i) (j := j)).comp hA).sub
      ((Matrix.measurable_apply (i := i) (j := j)).comp hB)
  have hsec : ∀ n, n ≤ k → Measurable (fun ω ↦ diagOcpSecondMoment β₂ (fun i ↦ H i ω) n) := by
    intro n hn; induction n with
    | zero =>
      rw [show (fun ω ↦ diagOcpSecondMoment β₂ (fun i ↦ H i ω) 0) = fun _ ↦ 0 from
        funext fun ω ↦ diagOcpSecondMoment_zero β₂ _]
      exact measurable_const
    | succ n' ih =>
      simp only [diagOcpSecondMoment_succ]
      exact (hsmul β₂ (ih (Nat.le_of_succ_le hn))).add
        (hsmul (1 - β₂) (hH (n' + 1) (Nat.succ_pos n') hn))
  have hD_meas : Measurable (fun ω ↦ diagOcpSecondMomentHat β₂ (fun i ↦ H i ω) k) := by
    rcases k with _ | k'; · omega
    simp only [diagOcpSecondMomentHat_succ]; exact hsmul _ (hsec (k' + 1) le_rfl)
  simp only [diagOcpGamma_def]
  exact (hsub measurable_const
    ((hsub measurable_const (measurable_const.mul hD_meas)).pow_const (k + 1))).mul hD_meas.inv

private lemma norm_matrix_entry_le_l2_opNorm (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    ‖A i j‖ ≤ ‖A‖ := by
  classical
  let ej : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have hej_sq : ‖ej‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [ej, Pi.single_apply]
  have hej : ‖ej‖ = 1 := by nlinarith [norm_nonneg ej]
  have h1 : ‖A i j‖ = ‖(Matrix.toEuclideanLin A ej).ofLp i‖ := by
    change ‖A i j‖ = ‖(A *ᵥ Pi.single j (1 : ℝ)) i‖
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [h1]
  exact (PiLp.norm_apply_le _ i).trans
    ((norm_toEuclideanLin_apply_le A ej).trans (by rw [hej, mul_one]))

private lemma inner_toEuclideanLin_eq_sum (u : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, Matrix.toEuclideanLin A v⟫ =
      ∑ i : Fin d, ∑ j : Fin d, (u.ofLp i * A i j) * v.ofLp j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  change (∑ i : Fin d, (A *ᵥ v.ofLp) i * u.ofLp i) = _
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma stronglyMeasurable_grad_mul_gamma {Ω : Type*} [MeasurableSpace Ω]
    (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_init : EuclideanSpace ℝ (Fin d)) (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hx_m : Measurable (diagOcpStochasticIter M β₁ β₂ f x_init ζ H k))
    (hH_m : ∀ j, 1 ≤ j → j ≤ k → Measurable (H j)) (i j : Fin d) :
    StronglyMeasurable (fun ω ↦
      (gradient f (diagOcpStochasticIter M β₁ β₂ f x_init ζ H k ω)).ofLp i *
        diagOcpGamma M (diagOcpSecondMomentHat β₂ (fun r ↦ H r ω) k) k i j) :=
  (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
      ((TauCeti.measurable_gradient f).comp hx_m)).mul
    ((Matrix.measurable_apply (i := i) (j := j)).comp
      (measurable_diagOcpGamma_prefix M β₂ H hk hH_m))).stronglyMeasurable

private lemma integral_inner_grad_gamma_eq_zero_of_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ α β₁ β₂ : ℝ} (hμ : 0 < μ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (x_init : EuclideanSpace ℝ (Fin d))
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {k : ℕ} (hk : 1 ≤ k)
    (hζ_int : Integrable (ζ k) P)
    (hζj_mΩ : ∀ j : Fin d, Measurable[mΩ] (fun ω ↦ (ζ k ω).ofLp j))
    (hζ_sq : Integrable (fun ω ↦ ‖ζ k ω‖ ^ 2) P)
    (hgrad_sq : Integrable
      (fun ω ↦ ‖gradient f (diagOcpStochasticIter (α • 1) β₁ β₂ f x_init ζ H k ω)‖ ^ 2) P)
    (hGamma_bd : ∀ ω,
      ‖diagOcpGamma (α • 1) (diagOcpSecondMomentHat β₂ (fun i ↦ H i ω) k) k‖ ≤ μ⁻¹)
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (h1 : diagOcpHistorySigma (α • 1) β₁ β₂ f x_init ζ H (k - 1) ≤ m)
    (h2 : (⨆ j ∈ Finset.Icc 1 k, MeasurableSpace.comap (H j) inferInstance) ≤ m)
    (hζ_cond : P[ζ k | m] =ᵐ[P] 0) :
    ∫ ω, ⟪gradient f (diagOcpStochasticIter (α • 1) β₁ β₂ f x_init ζ H k ω),
      Matrix.toEuclideanLin
        (diagOcpGamma (α • 1) (diagOcpSecondMomentHat β₂ (fun i ↦ H i ω) k) k)
        (ζ k ω)⟫ ∂P = 0 := by
  let M : Matrix (Fin d) (Fin d) ℝ := α • 1
  let x := diagOcpStochasticIter M β₁ β₂ f x_init ζ H
  let D_hat := fun ω ↦ diagOcpSecondMomentHat β₂ (fun i ↦ H i ω) k
  have hx_hist : Measurable[diagOcpHistorySigma M β₁ β₂ f x_init ζ H (k - 1)] (x k) := by
    simpa [Nat.sub_add_cancel hk] using
      measurable_diagOcpStochasticIter_succ_historySigma M β₁ β₂ f x_init ζ H (k - 1)
  have hx_m : Measurable[m] (x k) := hx_hist.mono h1 le_rfl
  have hH_m : ∀ j, 1 ≤ j → j ≤ k → Measurable[m] (H j) := fun j hj1 hjk ↦
    (@comap_measurable Ω (Matrix (Fin d) (Fin d) ℝ) inferInstance (H j)).mono
      ((le_iSup₂_of_le j (Finset.mem_Icc.mpr ⟨hj1, hjk⟩) le_rfl).trans h2) le_rfl
  let a : Fin d → Fin d → Ω → ℝ :=
    fun i j ω ↦ (gradient f (x k ω)).ofLp i * diagOcpGamma M (D_hat ω) k i j
  have ha_sm : ∀ i j, StronglyMeasurable[m] (a i j) := fun i j ↦
    @stronglyMeasurable_grad_mul_gamma d Ω m M β₁ β₂ f x_init ζ H k hk hx_m hH_m i j
  have hζj_int : ∀ j : Fin d, Integrable (fun ω ↦ (ζ k ω).ofLp j) P :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hζ_int
  have hζj_cond : ∀ j : Fin d, P[fun ω ↦ (ζ k ω).ofLp j | m] =ᵐ[P] 0 := fun j ↦ by
    refine ((ContinuousLinearMap.comp_condExp_comm (m := m) hζ_int
      (EuclideanSpace.proj (𝕜 := ℝ) j)).symm).trans ?_
    filter_upwards [hζ_cond] with ω hω
    change (EuclideanSpace.proj (𝕜 := ℝ) j) (P[ζ k | m] ω) = 0; simp [hω]
  have haζ_int : ∀ i j : Fin d, Integrable (fun ω ↦ a i j ω * (ζ k ω).ofLp j) P := fun i j ↦ by
    have ha_mΩ : Measurable[mΩ] (a i j) := (ha_sm i j).measurable.mono hm le_rfl
    have haζ_mΩ : Measurable[mΩ] (fun ω ↦ a i j ω * (ζ k ω).ofLp j) :=
      ha_mΩ.mul (hζj_mΩ j)
    refine (((hgrad_sq.add hζ_sq).const_mul (μ⁻¹ / 2)).mono'
      haζ_mΩ.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_))
    have hgi : ‖(gradient f (x k ω)).ofLp i‖ ≤ ‖gradient f (x k ω)‖ := PiLp.norm_apply_le _ i
    have hGij : ‖diagOcpGamma M (D_hat ω) k i j‖ ≤ μ⁻¹ :=
      (norm_matrix_entry_le_l2_opNorm (diagOcpGamma M (D_hat ω) k) i j).trans (hGamma_bd ω)
    have hζj : ‖(ζ k ω).ofLp j‖ ≤ ‖ζ k ω‖ := PiLp.norm_apply_le _ j
    have hmul : ‖a i j ω * (ζ k ω).ofLp j‖ ≤ μ⁻¹ * (‖gradient f (x k ω)‖ * ‖ζ k ω‖) := by
      calc ‖a i j ω * (ζ k ω).ofLp j‖
          = ‖(gradient f (x k ω)).ofLp i‖ * ‖diagOcpGamma M (D_hat ω) k i j‖ *
              ‖(ζ k ω).ofLp j‖ := by simp only [a, norm_mul]
        _ ≤ ‖gradient f (x k ω)‖ * μ⁻¹ * ‖ζ k ω‖ := by gcongr
        _ = μ⁻¹ * (‖gradient f (x k ω)‖ * ‖ζ k ω‖) := by ring
    have h2 : ‖gradient f (x k ω)‖ * ‖ζ k ω‖ ≤
        (‖gradient f (x k ω)‖ ^ 2 + ‖ζ k ω‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖gradient f (x k ω)‖ - ‖ζ k ω‖)]
    exact hmul.trans ((mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hμ.le)).trans_eq
      (by dsimp only [Pi.add_apply]; ring))
  have hterm_zero : ∀ i j : Fin d, ∫ ω, a i j ω * (ζ k ω).ofLp j ∂P = 0 := fun i j ↦ by
    have hcond : P[fun ω ↦ a i j ω * (ζ k ω).ofLp j | m] =ᵐ[P] 0 := by
      refine (condExp_mul_of_stronglyMeasurable_left (ha_sm i j)
        (haζ_int i j) (hζj_int j)).trans ?_
      filter_upwards [hζj_cond j] with ω hω
      change a i j ω * P[fun ω ↦ (ζ k ω).ofLp j | m] ω = 0; simp [hω]
    rw [← integral_condExp hm]; refine (integral_congr_ae hcond).trans ?_; simp
  have hfun_eq : (fun ω ↦ ⟪gradient f (x k ω), Matrix.toEuclideanLin (diagOcpGamma M (D_hat ω) k)
      (ζ k ω)⟫) = fun ω ↦ ∑ i : Fin d, ∑ j : Fin d, a i j ω * (ζ k ω).ofLp j :=
    funext fun ω ↦ inner_toEuclideanLin_eq_sum _ _ _
  rw [hfun_eq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ haζ_int i j]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [integral_finsetSum _ fun j _ ↦ haζ_int i j]
    exact Finset.sum_eq_zero fun j _ ↦ hterm_zero i j

private lemma integral_inner_grad_gamma_eq_zero_of_condExp_eq_zero
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ α β₁ β₂ : ℝ} (hμ : 0 < μ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (x_init : EuclideanSpace ℝ (Fin d))
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hζ : ∀ j, Measurable (ζ j)) (hH : ∀ j, Measurable (H j))
    {k : ℕ} (hk : 1 ≤ k)
    (hζ_sq : Integrable (fun ω ↦ ‖ζ k ω‖ ^ 2) P)
    (hgrad_sq : Integrable
      (fun ω ↦ ‖gradient f (diagOcpStochasticIter (α • 1) β₁ β₂ f x_init ζ H k ω)‖ ^ 2) P)
    (hGamma_bd : ∀ ω,
      ‖diagOcpGamma (α • 1) (diagOcpSecondMomentHat β₂ (fun i ↦ H i ω) k) k‖ ≤ μ⁻¹)
    (hζ_cond : P[ζ k | diagOcpHistorySigma (α • 1) β₁ β₂ f x_init ζ H (k - 1) ⊔
      ⨆ j ∈ Finset.Icc 1 k, MeasurableSpace.comap (H j) inferInstance] =ᵐ[P] 0) :
    ∫ ω, ⟪gradient f (diagOcpStochasticIter (α • 1) β₁ β₂ f x_init ζ H k ω),
      Matrix.toEuclideanLin
        (diagOcpGamma (α • 1) (diagOcpSecondMomentHat β₂ (fun i ↦ H i ω) k) k)
        (ζ k ω)⟫ ∂P = 0 := by
  have hζ_int : Integrable (ζ k) P :=
    ((integrable_const (1 : ℝ)).add hζ_sq).mono' (hζ k).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖ζ k ω‖ - 1)])
  have hζj_mΩ : ∀ j : Fin d, Measurable (fun ω ↦ (ζ k ω).ofLp j) := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp (hζ k)
  exact integral_inner_grad_gamma_eq_zero_of_le hμ x_init hk hζ_int hζj_mΩ hζ_sq hgrad_sq
    hGamma_bd
    (diagOcpHistorySigma (α • 1) β₁ β₂ f x_init ζ H (k - 1) ⊔
      ⨆ j ∈ Finset.Icc 1 k, MeasurableSpace.comap (H j) inferInstance)
    (sup_le (diagOcpHistorySigma_le (α • 1) β₁ β₂ f x_init hζ hH (k - 1))
      (iSup₂_le fun j _ ↦ (hH j).comap_le))
    le_sup_left le_sup_right hζ_cond

/-! ### Sharpened `(A3)` unbiased-noise convergence theorems -/
/-- **Sharpened expected gradient-sum bound under `(A3)` unbiasedness**: when `ζ_k` has zero
conditional expectation given the historical `σ`-algebra `diagOcpHistorySigma` up to `k - 1`
joined with the Hessian history `H_1, ..., H_k` for all `k ≥ 1`, the descent threshold improves
from `(3 / 4) * ((α * μ) / G_d)` to `(α * μ) / G_d`, and the noise coefficient reduces from
`diagOcpNoiseCoeff L μ G_d α β₁` to `diagOcpUnbiasedNoiseCoeff L μ β₁`. -/
theorem diagOcp_expected_grad_sum_le_of_unbiased [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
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
    (hζ_cond : ∀ k, 1 ≤ k →
      P[ζ k | diagOcpHistorySigma (α • 1) β₁ β₂ f x_init ζ H (k - 1) ⊔
        ⨆ j ∈ Finset.Icc 1 k, MeasurableSpace.comap (H j) inferInstance] =ᵐ[P] 0)
    (hdom : diagOcpErrorCoeff L μ β₁ < (α * μ) / G_d)
    {T : ℕ} (hT : 1 ≤ T) :
    let M := α • (1 : Matrix (Fin d) (Fin d) ℝ)
    let x := diagOcpStochasticIter M β₁ β₂ f x_init ζ H
    let c_desc := (α * μ) / G_d - diagOcpErrorCoeff L μ β₁
    c_desc * ((T : ℝ) * (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
        (fun k ↦ ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂P)) ≤
      (f x_init - f_star) +
        diagOcpUnbiasedNoiseCoeff L μ β₁ * ∑ k ∈ Finset.Icc 1 T, ∫ ω, ‖ζ k ω‖ ^ 2 ∂P := by
  dsimp only; have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  set M : Matrix (Fin d) (Fin d) ℝ := α • 1; set x := diagOcpStochasticIter M β₁ β₂ f x_init ζ H
  set D_hat := fun k ω ↦ diagOcpSecondMomentHat β₂ (fun i ↦ H i ω) k
  set c_desc := (α * μ) / G_d - diagOcpErrorCoeff L μ β₁
  have hc_pos : 0 ≤ c_desc := (sub_pos.mpr hdom).le
  have hαG : α ≤ 1 / G_d := step_size_le_inv_Gd hG hα_le hH_lo hH_hi
  have hcontr : ∀ j ω, 1 ≤ j → ‖1 - M * D_hat j ω‖ ≤ 1 - α * μ := fun j ω hj ↦
    (norm_one_sub_smul_secondMomentHat_le hμ hG hα₀ hαG
      (posSemidef_diagOcpSecondMomentHat_sub hβ₂₀ hβ₂₁ (fun i ↦ H i ω) hj fun i hi _ ↦ hH_lo i ω hi)
      (posSemidef_sub_diagOcpSecondMomentHat hβ₂₀ hβ₂₁ (fun i ↦ H i ω) hj
        fun i hi _ ↦ hH_hi i ω hi)).1
  have hDinv : ∀ j ω, 1 ≤ j → ‖(D_hat j ω)⁻¹‖ ≤ μ⁻¹ := fun j ω hj ↦
    norm_diagOcpSecondMomentHat_inv_le hμ hβ₂₀ hβ₂₁ (fun i ↦ H i ω) hj fun i hi _ ↦ hH_lo i ω hi
  have hgrad_int : ∀ k, Integrable (fun ω ↦ ‖gradient f (x k ω)‖ ^ 2) P := fun k ↦
    (integrable_norm_gradient_diagOcpStochasticIter_sq_of_sq_integrable hL hμ
      (by linarith [mul_pos hα₀ hμ]) hβ₁₀ hβ₁₁ hf hlip x_init hζ hH hζ_sq hcontr hDinv k).2.1
  have hGamma_bd : ∀ k, 1 ≤ k → ∀ ω, ‖diagOcpGamma M (D_hat k ω) k‖ ≤ μ⁻¹ := fun k hk ω ↦
    norm_diagOcpGamma_smul_le hμ hG hα₀ hαG
      (posSemidef_diagOcpSecondMomentHat_sub hβ₂₀ hβ₂₁
        (fun i ↦ H i ω) hk fun i hi _ ↦ hH_lo i ω hi)
      (posSemidef_sub_diagOcpSecondMomentHat hβ₂₀ hβ₂₁
        (fun i ↦ H i ω) hk fun i hi _ ↦ hH_hi i ω hi) k
  have hcross_int : ∀ k, 1 ≤ k → Integrable (fun ω ↦ -(1 - β₁ ^ k)⁻¹ *
      ⟪gradient f (x k ω), Matrix.toEuclideanLin (diagOcpGamma M (D_hat k ω) k) (ζ k ω)⟫) P := by
    intro k hk
    have hGamma_meas : Measurable (fun ω ↦ diagOcpGamma M (D_hat k ω) k) :=
      measurable_diagOcpGamma_prefix M β₂ H hk fun j _ _ ↦ hH j
    have hgv : Measurable
        (fun ω ↦ Matrix.toEuclideanLin (diagOcpGamma M (D_hat k ω) k) (ζ k ω)) := by
      change Measurable
        (fun ω ↦ WithLp.toLp 2 (diagOcpGamma M (D_hat k ω) k *ᵥ WithLp.ofLp (ζ k ω)))
      refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun j _ ↦ ((Matrix.measurable_apply (i := i) (j := j)).comp
        hGamma_meas).mul ((measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 _).comp (hζ k)))
    have hmeas : Measurable (fun ω ↦ -(1 - β₁ ^ k)⁻¹ *
        ⟪gradient f (x k ω), Matrix.toEuclideanLin (diagOcpGamma M (D_hat k ω) k) (ζ k ω)⟫) :=
      measurable_const.mul (Measurable.inner ((TauCeti.measurable_gradient f).comp
        (measurable_diagOcpStochasticIter M β₁ β₂ f x_init hζ hH k)) hgv)
    refine (((hgrad_int k).add (hζ_sq k)).const_mul ((1 - β₁ ^ k)⁻¹ * μ⁻¹ / 2)).mono'
      hmeas.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
    have h1mk_nn : 0 ≤ (1 - β₁ ^ k)⁻¹ := inv_nonneg.mpr (one_sub_pow_pos hβ₁₀ hβ₁₁ hk).le
    have hop := (norm_toEuclideanLin_apply_le _ (ζ k ω)).trans
      (mul_le_mul_of_nonneg_right (hGamma_bd k hk ω) (norm_nonneg _))
    have hcs := (abs_real_inner_le_norm (gradient f (x k ω))
      (Matrix.toEuclideanLin (diagOcpGamma M (D_hat k ω) k) (ζ k ω))).trans
      (mul_le_mul_of_nonneg_left hop (norm_nonneg _))
    have h2 : ‖gradient f (x k ω)‖ * ‖ζ k ω‖ ≤ (‖gradient f (x k ω)‖ ^ 2 + ‖ζ k ω‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖gradient f (x k ω)‖ - ‖ζ k ω‖)]
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg h1mk_nn]
    exact ((mul_le_mul_of_nonneg_left hcs h1mk_nn).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left h2 (mul_nonneg h1mk_nn (inv_nonneg.mpr hμ.le))).trans_eq
        (by dsimp only [Pi.add_apply]; ring))
  have hsum_cross_int : Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 T, -(1 - β₁ ^ k)⁻¹ *
      ⟪gradient f (x k ω), Matrix.toEuclideanLin (diagOcpGamma M (D_hat k ω) k) (ζ k ω)⟫) P :=
    integrable_finsetSum _ fun k hk ↦ hcross_int k (Finset.mem_Icc.mp hk).1
  have hi_noise : Integrable (fun ω ↦
      diagOcpUnbiasedNoiseCoeff L μ β₁ * ∑ k ∈ Finset.Icc 1 T, ‖ζ k ω‖ ^ 2) P :=
    (integrable_finsetSum _ fun k _ ↦ hζ_sq k).const_mul _
  have hint_exp := integral_mono ((integrable_finsetSum _ fun k _ ↦ hgrad_int k).const_mul c_desc)
    (((integrable_const _).add hi_noise).add hsum_cross_int) fun ω ↦
      pathwise_unbiased_grad_sum_le hL hμ hG hα₀ hα_le hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hf hlip hlow
        x_init ζ H hH_lo hH_hi hT ω
  have hcross_zero : ∫ ω, ∑ k ∈ Finset.Icc 1 T, -(1 - β₁ ^ k)⁻¹ *
      ⟪gradient f (x k ω), Matrix.toEuclideanLin (diagOcpGamma M (D_hat k ω) k) (ζ k ω)⟫ ∂P =
        0 := by
    rw [integral_finsetSum _ fun k hk ↦ hcross_int k (Finset.mem_Icc.mp hk).1]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hzero := integral_inner_grad_gamma_eq_zero_of_condExp_eq_zero hμ x_init hζ hH hk1
      (hζ_sq k) (hgrad_int k) (hGamma_bd k hk1) (hζ_cond k hk1)
    rw [integral_const_mul, hzero, mul_zero]
  have hint_bd : c_desc * ∑ k ∈ Finset.Icc 1 T, ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂P ≤
      (f x_init - f_star) +
        diagOcpUnbiasedNoiseCoeff L μ β₁ * ∑ k ∈ Finset.Icc 1 T, ∫ ω, ‖ζ k ω‖ ^ 2 ∂P := by
    have ha1 := integral_add ((integrable_const (f x_init - f_star)).add hi_noise) hsum_cross_int
    have ha2 := integral_add (integrable_const (f x_init - f_star)) hi_noise
    have hs1 := integral_finsetSum (Finset.Icc 1 T) (fun k _ ↦ hζ_sq k)
    have hs2 := integral_finsetSum (Finset.Icc 1 T) (fun k _ ↦ hgrad_int k)
    simp only [Pi.add_apply] at hint_exp ha1
    rw [ha1, ha2, integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      integral_const_mul, hs1, hs2, hcross_zero, add_zero] at hint_exp
    exact hint_exp
  exact (mul_le_mul_of_nonneg_left
    (min_le_avg_finset hT (fun k ↦ ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂P)) hc_pos).trans hint_bd

/-- **Sharpened `O(1 / T)` convergence rate under `(A3)` unbiasedness**: assuming `(A3)`
conditional unbiasedness of `ζ_k` given the historical `σ`-algebra `diagOcpHistorySigma` up to
`k - 1` joined with `H_1, ..., H_k`, `diagOcpErrorCoeff L μ β₁ < (α * μ) / G_d`, and summable
gradient-noise variance `∑_{k=1}^T 𝔼[‖ζ_k‖^2] ≤ S_ζ`, there exists `C > 0` such that
`min_{k ∈ [1, T]} 𝔼[‖∇f(x_k)‖^2] ≤ C / T` for every `T ≥ 1`. -/
theorem diagOcp_min_grad_norm_sq_unbiased_inv_T_rate [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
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
    (hζ_cond : ∀ k, 1 ≤ k →
      P[ζ k | diagOcpHistorySigma (α • 1) β₁ β₂ f x_init ζ H (k - 1) ⊔
        ⨆ j ∈ Finset.Icc 1 k, MeasurableSpace.comap (H j) inferInstance] =ᵐ[P] 0)
    (hdom : diagOcpErrorCoeff L μ β₁ < (α * μ) / G_d) :
    ∃ C > 0, ∀ (T : ℕ) (hT : 1 ≤ T),
      (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
        (fun k ↦ ∫ ω, ‖gradient f (diagOcpStochasticIter (α • 1) β₁ β₂ f x_init ζ H k ω)‖ ^ 2 ∂P) ≤
        C / (T : ℝ) := by
  set c_desc := (α * μ) / G_d - diagOcpErrorCoeff L μ β₁
  have hc_pos : 0 < c_desc := sub_pos.mpr hdom
  have hnoise_nn : 0 ≤ diagOcpUnbiasedNoiseCoeff L μ β₁ := by
    rw [diagOcpUnbiasedNoiseCoeff_def]; have : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁; positivity
  set num := (f x_init - f_star) + diagOcpUnbiasedNoiseCoeff L μ β₁ * S_ζ + 1
  have hnum_pos : 0 < num := by linarith [sub_nonneg.mpr (hlow x_init), mul_nonneg hnoise_nn hS]
  refine ⟨num / c_desc, div_pos hnum_pos hc_pos, fun T hT ↦ ?_⟩
  have hle_num := ((diagOcp_expected_grad_sum_le_of_unbiased hL hμ hG hα₀ hα_le hβ₁₀ hβ₁₁ hβ₂₀
    hβ₂₁ hf hlip hlow x_init ζ H hζ hH hζ_sq hH_lo hH_hi hζ_cond hdom hT).trans (add_le_add
      (le_refl (f x_init - f_star)) (mul_le_mul_of_nonneg_left (hζ_sum T hT) hnoise_nn))).trans
    (show (f x_init - f_star) + diagOcpUnbiasedNoiseCoeff L μ β₁ * S_ζ ≤ num by
      dsimp only [num]; linarith)
  rw [le_div_iff₀ (Nat.cast_pos.mpr hT), le_div_iff₀ hc_pos]; linarith
end UnbiasedConvergenceTheorems
end Papers.arxiv_2511_04232
