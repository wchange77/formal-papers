module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Tsiamis, Aren Karapetyan,
   Yueshan Li, Efe C. Balta, John Lygeros, "Predictive Linear Online Tracking for Unknown
   Targets", arXiv:2402.10036 (v1), https://arxiv.org/abs/2402.10036. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10036.Autoregressive
public import Papers.arxiv_2402_10036.LQTProperties
public import Papers.arxiv_2402_10036.PredictionRegret

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Dynamic Regret of PLOT and Hyperparameter Tuning (`arXiv:2402.10036v1`, Section 4 & Appendix E)

Formalization of the regret decomposition (`\eqref{app_eq:regret_decomposition}`), Truncation
Lemma E.1, Prediction Lemma E.2, Geometric-Series Lemma E.3, Dynamic Regret Theorem 4.1
(`plot_dynamic_regret_le*`), Hyperparameter Tuning Corollary 4.2 (`plot_tuned_regret_*`), and a
joint intended-domain non-vacuity witness (`plot_main_theorems_jointly_inhabited`) in
`Papers.arxiv_2402_10036` under standard Lean axioms (`arXiv:2402.10036v1`, Section 4 &
Appendix E; see `README.md#formalization-notes` for repaired constants and corner-step
bounds).
-/

public section
noncomputable section

namespace Papers.arxiv_2402_10036

open Matrix
open scoped Matrix.Norms.L2Operator

/-! ### 1. Euclidean Norm, Quadratic Form, and Regret Decomposition -/

section RegretDecomposition
private lemma euclidNorm_add_le {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    euclidNorm (x + y) ≤ euclidNorm x + euclidNorm y := by
  rw [euclidNorm_def, euclidNorm_def, euclidNorm_def, WithLp.toLp_add]; exact norm_add_le _ _
private lemma euclidNorm_sub_le {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    euclidNorm (x - y) ≤ euclidNorm x + euclidNorm y := by
  rw [euclidNorm_def, euclidNorm_def, euclidNorm_def, WithLp.toLp_sub]; exact norm_sub_le _ _
private lemma euclidNorm_sum_le {α ι : Type*} [Fintype ι] (s : Finset α) (f : α → ι → ℝ) :
    euclidNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, euclidNorm (f i) := by
  classical
  induction s using Finset.induction_on with | empty => simp | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (euclidNorm_add_le _ _).trans (add_le_add le_rfl ih)
private lemma quadForm_sub_le_two_mul {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (a b : ι → ℝ) :
    quadForm M (a - b) ≤ 2 * quadForm M a + 2 * quadForm M b := by
  have hnn : 0 ≤ quadForm M (a + b) := quadForm_nonneg_of_posSemidef hM (a + b)
  have hpar : quadForm M (a + b) + quadForm M (a - b) = 2 * quadForm M a + 2 * quadForm M b := by
    simp only [quadForm_def, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct,
      dotProduct_add, dotProduct_sub]; ring
  linarith
/-- Decomposition of the non-causal optimal feedforward `optimalFeedforward` into the
$W$-step truncated feedforward on true targets plus `truncationResidual`
(`\eqref{app_eq:regret_decomposition}`). -/
theorem optimalFeedforward_eq_truncated_add_residual {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (X : Matrix n n ℝ) (W T : ℕ) (r : ℤ → n → ℝ) (t : ℕ) :
    optimalFeedforward A B R X T r t = truncatedFeedforward A B R X W T t
      (fun j ↦ r ((t : ℤ) + (j : ℤ))) + truncationResidual A B R X W T r t := by
  rw [optimalFeedforward_def, truncatedFeedforward_def, truncationResidual_def]
  set f : ℕ → m → ℝ := fun i ↦
    lqtFeedforwardGain A B R X (i - t) *ᵥ (A *ᵥ r (i : ℤ) - r ((i : ℤ) + 1))
  have htrunc : (∑ j ∈ Finset.range (min W (T - t)), lqtFeedforwardGain A B R X j *ᵥ
      (A *ᵥ r ((t : ℤ) + (j : ℤ)) - r ((t : ℤ) + ((j + 1 : ℕ) : ℤ)))) =
      ∑ i ∈ Finset.Ico t (t + min W (T - t)), f i := by
    rw [Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left]
    exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [f]; rw [add_tsub_cancel_left, Nat.cast_add, Nat.cast_add, Nat.cast_one,
        add_assoc]
  rw [htrunc]; rcases le_or_gt T t with hTt | htT
  · simp [Nat.sub_eq_zero_of_le hTt, Finset.Ico_eq_empty_of_le (by omega : T ≤ t + W), hTt]
  · rw [← Finset.sum_Ico_consecutive f (Nat.le_add_right t (min W (T - t))) (by omega)]
    rcases le_or_gt (t + W) T with htW | hWt
    · rw [show min W (T - t) = W by omega]
    · simp [show min W (T - t) = T - t by omega, show t + (T - t) = T by omega, hWt.le]
/-- At or beyond $t + W \ge T$, the truncation residual vanishes identically. -/
theorem truncationResidual_eq_zero {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (W T : ℕ) (r : ℤ → n → ℝ) {t : ℕ} (ht : T ≤ t + W) :
    truncationResidual A B R X W T r t = 0 := by
  rw [truncationResidual_def, Finset.Ico_eq_empty_of_le ht, Finset.sum_empty]
/-- At the horizon endpoint $t = T$, `truncationResidual` vanishes identically. -/
@[simp] theorem truncationResidual_at_horizon {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (X : Matrix n n ℝ) (W T : ℕ) (r : ℤ → n → ℝ) :
    truncationResidual A B R X W T r T = 0 :=
  truncationResidual_eq_zero A B R X W T r (Nat.le_add_right T W)
/-- Regret decomposition (`\eqref{app_eq:regret_decomposition}`) of `plotPolicy` into
prediction error and truncation error. -/
theorem plotPolicy_regret_decomp {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {X : Matrix n n ℝ} (hR : R.PosDef) (hX : X.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R X = X) (γ ε M : ℝ) (p W T : ℕ)
    (S_init : ∀ k : Fin W, Fin (k.1 + 1) → Matrix n (Fin p × n) ℝ) (x₀ : n → ℝ)
    (r : ℤ → n → ℝ) : dynamicRegret A B Q R X T x₀ r (plotPolicy A B R X γ ε M p W T S_init) ≤
      2 * ∑ t ∈ Finset.range T, quadForm (Matrix.lqrControlHessian B R X) (plotFeedforward A B R X
          γ ε M p W T S_init r t - truncatedFeedforward A B R X W T t
          (fun j ↦ r ((t : ℤ) + (j : ℤ)))) +
        2 * ∑ t ∈ Finset.range T, quadForm (Matrix.lqrControlHessian B R X)
          (truncationResidual A B R X W T r t) := by
  rw [plotPolicy_dynamicRegret_eq hR hX hdare, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [optimalFeedforward_eq_truncated_add_residual A B R X W T r t, ← sub_sub]
  exact quadForm_sub_le_two_mul (Matrix.posDef_lqrControlHessian B hR hX).posSemidef _ _
end RegretDecomposition

/-! ### 2. Lemma E.1: Truncation Error Bound -/

section TruncationTerm
private lemma geom_sum_range_le_inv {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    ∑ i ∈ Finset.range N, ρ ^ i ≤ (1 - ρ)⁻¹ := by
  rw [← one_div, le_div_iff₀ (sub_pos.mpr hρ1), geom_sum_mul_neg]; linarith [pow_nonneg hρ0 N]
/-- **Lemma E.1**: upper bound on the truncation error
term under general exponential gain decay `‖K_k‖ ≤ c₀ * ρ ^ k`. -/
theorem control_truncation_term_le {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ} {X : Matrix n n ℝ}
    {c₀ ρ D_r : ℝ} {p W T : ℕ} {r : ℤ → n → ℝ} (hc0 : 0 ≤ c₀) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hK : ∀ k : ℕ, ‖lqtFeedforwardGain A B R X k‖ ≤ c₀ * ρ ^ k)
    (hr : HasBoundedTarget D_r p T r) :
    2 * ∑ t ∈ Finset.range T, quadForm (Matrix.lqrControlHessian B R X)
        (truncationResidual A B R X W T r t) ≤
      plotAlpha1 A B R X c₀ D_r * (ρ ^ (2 * W) / (1 - ρ) ^ 2) * (T : ℝ) := by
  obtain ⟨hDr, hr_bd⟩ := hasBoundedTarget_iff.mp hr
  set H := Matrix.lqrControlHessian B R X; have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  rw [Finset.mul_sum]; refine (Finset.sum_le_sum fun t _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm (T : ℝ)])
  have hnorm_res : euclidNorm (truncationResidual A B R X W T r t) ≤
      c₀ * (‖A‖ + 1) * D_r * (ρ ^ W / (1 - ρ)) := by
    rw [truncationResidual_def]; refine (euclidNorm_sum_le _ _).trans ?_
    have hsummand : ∀ i ∈ Finset.Ico (t + W) T, euclidNorm (lqtFeedforwardGain A B R X (i - t) *ᵥ
        (A *ᵥ r (i : ℤ) - r ((i : ℤ) + 1))) ≤ c₀ * (‖A‖ + 1) * D_r * ρ ^ (i - t) := by
      intro i hi; rw [Finset.mem_Ico] at hi
      have hri := hr_bd (i : ℤ) (by omega) (by omega)
      have hri1 := hr_bd ((i : ℤ) + 1) (by omega) (by omega)
      have hA := (euclidNorm_mulVec_le A (r (i : ℤ))).trans
        (mul_le_mul_of_nonneg_left hri (norm_nonneg A))
      have hdiff : euclidNorm (A *ᵥ r (i : ℤ) - r ((i : ℤ) + 1)) ≤ (‖A‖ + 1) * D_r :=
        (euclidNorm_sub_le _ _).trans (by linarith)
      exact ((euclidNorm_mulVec_le _ _).trans (mul_le_mul (hK (i - t)) hdiff (euclidNorm_nonneg _)
        (mul_nonneg hc0 (pow_nonneg hρ0 _)))).trans_eq (by ring)
    have hsum_rho : ∑ i ∈ Finset.Ico (t + W) T, ρ ^ (i - t) ≤ ρ ^ W / (1 - ρ) := by
      rcases le_or_gt T (t + W) with hTW | htW
      · rw [Finset.Ico_eq_empty_of_le hTW, Finset.sum_empty]
        exact div_nonneg (pow_nonneg hρ0 W) h1ρ.le
      · rw [Finset.sum_Ico_eq_sum_range, show (∑ j ∈ Finset.range (T - (t + W)),
            ρ ^ (t + W + j - t)) = ρ ^ W * ∑ j ∈ Finset.range (T - (t + W)), ρ ^ j from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
            rw [show t + W + j - t = W + j by omega, pow_add], div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (geom_sum_range_le_inv hρ0 hρ1 _) (pow_nonneg hρ0 W)
    exact (Finset.sum_le_sum hsummand).trans ((Finset.mul_sum _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_left hsum_rho (by positivity)))
  refine (mul_le_mul_of_nonneg_left ((quadForm_le_opNorm_mul_euclidNorm_sq H _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (euclidNorm_nonneg _) hnorm_res 2)
      (norm_nonneg H))) (by norm_num)).trans_eq ?_
  rw [plotAlpha1_def, mul_pow, mul_pow, mul_pow, div_pow, ← pow_mul, mul_comm W 2]; ring
/-- Extended `Finset.range (T + 1)` variant of Lemma E.1 matching
`\eqref{app_eq:regret_decomposition}`. -/
theorem control_truncation_term_range_succ_le {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    {X : Matrix n n ℝ} {c₀ ρ D_r : ℝ} {p W T : ℕ} {r : ℤ → n → ℝ} (hc0 : 0 ≤ c₀)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hK : ∀ k : ℕ, ‖lqtFeedforwardGain A B R X k‖ ≤ c₀ * ρ ^ k)
    (hr : HasBoundedTarget D_r p T r) :
    2 * ∑ t ∈ Finset.range (T + 1), quadForm (Matrix.lqrControlHessian B R X)
        (truncationResidual A B R X W T r t) ≤
      plotAlpha1 A B R X c₀ D_r * (ρ ^ (2 * W) / (1 - ρ) ^ 2) * (T : ℝ) := by
  rw [Finset.sum_range_succ, truncationResidual_at_horizon, quadForm_def, Matrix.mulVec_zero,
    dotProduct_zero, add_zero]; exact control_truncation_term_le hc0 hρ0 hρ1 hK hr
/-- **Lemma E.1** specialized to `IsWellPosedLQT` and `Matrix.IsStabilizingDARE` via `propC0`
and `propRho`. -/
theorem control_truncation_term_le_wellPosed {n m : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] [Fintype m] [DecidableEq m] [Nonempty m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {X : Matrix n n ℝ} (hwp : IsWellPosedLQT A B Q R)
    (hX : Matrix.IsStabilizingDARE A B Q R X) {D_r : ℝ} {p W T : ℕ} {r : ℤ → n → ℝ}
    (hr : HasBoundedTarget D_r p T r) :
    2 * ∑ t ∈ Finset.range T, quadForm (Matrix.lqrControlHessian B R X)
        (truncationResidual A B R X W T r t) ≤
      plotAlpha1 A B R X (propC0 B hwp.posDef_R.isHermitian hX.1.isHermitian) D_r *
        (propRho hwp.posDef_Q.isHermitian hX.1.isHermitian ^ (2 * W) /
          (1 - propRho hwp.posDef_Q.isHermitian hX.1.isHermitian) ^ 2) * (T : ℝ) :=
  control_truncation_term_le (propC0_nonneg hwp hX) (propRho_mem_Ico hwp hX).1
    (propRho_mem_Ico hwp hX).2 (lqtFeedforwardGain_opNorm_le hwp hX) hr
end TruncationTerm

/-! ### 3. Lemma E.2: Prediction Term Bound -/

section PredictionTerm
private lemma summation_by_parts_feedforward {n m : Type*} [Fintype n]
    (K : ℕ → Matrix m n ℝ) (A : Matrix n n ℝ) (e : ℕ → n → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), K j *ᵥ (A *ᵥ e j - e (j + 1)) =
      K 0 *ᵥ (A *ᵥ e 0) + (∑ j ∈ Finset.range N, (K (j + 1) * A - K j) *ᵥ e (j + 1)) -
        K N *ᵥ e (N + 1) := by
  induction N with | zero => simp [Matrix.mulVec_sub] | succ N ih =>
    rw [Finset.sum_range_succ _ (N + 1), ih, Finset.sum_range_succ _ N]
    simp only [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.sub_mulVec]
    set S := ∑ j ∈ Finset.range N, (K (j + 1) * A - K j) *ᵥ e (j + 1)
    set t1 := (K (N + 1) * A) *ᵥ e (N + 1); set t2 := K (N + 1) *ᵥ e (N + 1 + 1); abel
private lemma plotPredictedTarget_succ_eq {n : Type*} [Fintype n] [DecidableEq n]
    (γ ε M : ℝ) (p W T : ℕ) (S_init : ∀ k : Fin W, Fin (k.1 + 1) → Matrix n (Fin p × n) ℝ)
    (r : ℤ → n → ℝ) (t : ℕ) (i : Fin W) (ht : t + (i.1 + 1) ≤ T) :
    plotPredictedTarget γ ε M p W T S_init r t (i.1 + 1) = rlsMultiEst γ ε M p (i.1 + 1)
      (Nat.succ_pos i.1) (S_init i) r (t + 1) *ᵥ arRegressor p r (t : ℤ) := by
  rw [plotPredictedTarget_def, dite_eq_right_of_eq_false (eq_false (Nat.succ_ne_zero i.1)),
    dite_eq_left_of_eq_true (eq_true ⟨i.isLt, ht⟩)]; dsimp only
  have hk : ∀ a : Fin W, a = i → rlsMultiEst γ ε M p (a.1 + 1) (Nat.succ_pos a.1) (S_init a) r
      (t + 1) = rlsMultiEst γ ε M p (i.1 + 1) (Nat.succ_pos i.1) (S_init i) r (t + 1) := by
    rintro a rfl; rfl
  rw [hk ⟨i.1 + 1 - 1, _⟩ (Fin.ext (Nat.add_sub_cancel i.1 1))]
/-- **Lemma E.2**: upper bound on the control
prediction error term in terms of the weighted sum of multi-step RLS prediction errors. -/
theorem control_prediction_term_le {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ} {X : Matrix n n ℝ}
    {c₀ ρ : ℝ} (hc0 : 0 ≤ c₀) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hK : ∀ k : ℕ, ‖lqtFeedforwardGain A B R X k‖ ≤ c₀ * ρ ^ k)
    (hL : ∀ k : ℕ, ‖lqtFeedforwardGain A B R X (k + 1) * A -
      lqtFeedforwardGain A B R X k‖ ≤ c₀ * ρ ^ k) (γ ε M : ℝ) (p W T : ℕ)
    (S_init : ∀ k : Fin W, Fin (k.1 + 1) → Matrix n (Fin p × n) ℝ) (r : ℤ → n → ℝ) :
    2 * ∑ t ∈ Finset.range T, quadForm (Matrix.lqrControlHessian B R X)
        (plotFeedforward A B R X γ ε M p W T S_init r t -
          truncatedFeedforward A B R X W T t (fun j ↦ r ((t : ℤ) + (j : ℤ)))) ≤
      (2 * c₀ ^ 2 * ‖Matrix.lqrControlHessian B R X‖ * effectiveHorizon ρ W) *
        ∑ i : Fin W, ρ ^ (i : ℕ) *
          rlsMultiPredError γ ε M p (i.1 + 1) (Nat.succ_pos i.1) T (S_init i) r := by
  set H := Matrix.lqrControlHessian B R X; set K := lqtFeedforwardGain A B R X
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hW_eff_ge : ∀ N ≤ W, ∑ j ∈ Finset.range N, ρ ^ j ≤ effectiveHorizon ρ W := fun N hNW ↦ by
    rw [effectiveHorizon_def]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNW) (fun _ _ _ ↦
      pow_nonneg hρ0 _)).trans (le_min (geom_sum_range_le_inv hρ0 hρ1 W)
      ((Finset.sum_le_sum fun _ _ ↦ pow_le_one₀ hρ0 hρ1.le).trans_eq (by simp)))
  have hW_eff_nn : 0 ≤ effectiveHorizon ρ W := by
    rw [effectiveHorizon_def]; exact le_min (inv_nonneg.mpr h1ρ.le) (Nat.cast_nonneg W)
  let e : ℕ → ℕ → n → ℝ := fun t j ↦
    plotPredictedTarget γ ε M p W T S_init r t j - r ((t : ℤ) + (j : ℤ))
  have he0 : ∀ t : ℕ, e t 0 = 0 := fun t ↦ by
    simp only [e, plotPredictedTarget_def, ↓reduceDIte, Nat.cast_zero, add_zero, sub_self]
  have hstep : ∀ t ∈ Finset.range T, 2 * quadForm H (plotFeedforward A B R X γ ε M p W T S_init
      r t - truncatedFeedforward A B R X W T t (fun j ↦ r ((t : ℤ) + (j : ℤ)))) ≤
      (2 * c₀ ^ 2 * ‖H‖ * effectiveHorizon ρ W) *
        ∑ j ∈ Finset.range (min W (T - t)), ρ ^ j * euclidNorm (e t (j + 1)) ^ 2 := fun t _ ↦ by
    set M_t := min W (T - t)
    have hdiff_eq : plotFeedforward A B R X γ ε M p W T S_init r t -
        truncatedFeedforward A B R X W T t (fun j ↦ r ((t : ℤ) + (j : ℤ))) =
        ∑ j ∈ Finset.range M_t, K j *ᵥ (A *ᵥ e t j - e t (j + 1)) := by
      rw [plotFeedforward_def, truncatedFeedforward_def, truncatedFeedforward_def,
        ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [e, K]; rw [← Matrix.mulVec_sub (K j), Matrix.mulVec_sub A]; congr 1; abel
    have hnorm_le : euclidNorm (∑ j ∈ Finset.range M_t, K j *ᵥ (A *ᵥ e t j - e t (j + 1))) ≤
        c₀ * ∑ j ∈ Finset.range M_t, ρ ^ j * euclidNorm (e t (j + 1)) := by
      cases M_t with | zero => simp | succ N =>
        rw [summation_by_parts_feedforward K A (e t) N, he0 t, Matrix.mulVec_zero,
          Matrix.mulVec_zero, zero_add]
        refine ((euclidNorm_sub_le _ _).trans (add_le_add ((euclidNorm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ ↦ (euclidNorm_mulVec_le _ _).trans
            (mul_le_mul_of_nonneg_right (hL j) (euclidNorm_nonneg _))))
          ((euclidNorm_mulVec_le _ _).trans
            (mul_le_mul_of_nonneg_right (hK N) (euclidNorm_nonneg _))))).trans_eq ?_
        rw [Finset.mul_sum, Finset.sum_range_succ]; simp only [mul_assoc]
    have hcs : (∑ j ∈ Finset.range M_t, ρ ^ j * euclidNorm (e t (j + 1))) ^ 2 ≤
        (∑ j ∈ Finset.range M_t, ρ ^ j) *
          (∑ j ∈ Finset.range M_t, ρ ^ j * euclidNorm (e t (j + 1)) ^ 2) := by
      rw [show (∑ j ∈ Finset.range M_t, ρ ^ j * euclidNorm (e t (j + 1))) =
          ∑ j ∈ Finset.range M_t,
            Real.sqrt (ρ ^ j) * (Real.sqrt (ρ ^ j) * euclidNorm (e t (j + 1))) from
        Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (pow_nonneg hρ0 j)]]
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_; congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (pow_nonneg hρ0 j)
      · exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (pow_nonneg hρ0 j)]
    have hprod_le : (c₀ * ∑ j ∈ Finset.range M_t, ρ ^ j * euclidNorm (e t (j + 1))) ^ 2 ≤
        c₀ ^ 2 * effectiveHorizon ρ W *
          ∑ j ∈ Finset.range M_t, ρ ^ j * euclidNorm (e t (j + 1)) ^ 2 := by
      rw [mul_pow]; exact ((mul_le_mul_of_nonneg_left hcs (pow_nonneg hc0 2)).trans_eq
        (mul_assoc _ _ _).symm).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hW_eff_ge M_t (Nat.min_le_left _ _)) (pow_nonneg hc0 2))
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hρ0 j) (sq_nonneg _)))
    rw [hdiff_eq]
    exact (mul_le_mul_of_nonneg_left ((quadForm_le_opNorm_mul_euclidNorm_sq H _).trans
      (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (euclidNorm_nonneg _) hnorm_le 2).trans
        hprod_le) (norm_nonneg H))) (by norm_num)).trans_eq (by ring)
  have hsum_swap : (∑ t ∈ Finset.range T, ∑ j ∈ Finset.range (min W (T - t)),
      ρ ^ j * euclidNorm (e t (j + 1)) ^ 2) ≤ ∑ i : Fin W, ρ ^ (i : ℕ) *
        rlsMultiPredError γ ε M p (i.1 + 1) (Nat.succ_pos i.1) T (S_init i) r := by
    have hinner : ∀ t ∈ Finset.range T, (∑ j ∈ Finset.range (min W (T - t)), ρ ^ j *
        euclidNorm (e t (j + 1)) ^ 2) = ∑ i : Fin W, if t + (i.1 + 1) ≤ T then
          ρ ^ (i : ℕ) * euclidNorm (e t (i.1 + 1)) ^ 2 else 0 := fun t ht ↦ by
      rw [Finset.mem_range] at ht; rw [Fin.sum_univ_eq_sum_range (fun j ↦ if t + (j + 1) ≤ T then
        ρ ^ j * euclidNorm (e t (j + 1)) ^ 2 else 0), ← Finset.sum_filter]
      exact Finset.sum_congr (by ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega)
        (fun _ _ ↦ rfl)
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ0 (i : ℕ)); rw [rlsMultiPredError_def]
    have hsub : (∑ t ∈ (Finset.range T).filter (fun t ↦ t + (i.1 + 1) ≤ T),
          euclidNorm (e t (i.1 + 1)) ^ 2) =
        ∑ s ∈ ((Finset.range T).filter (fun t ↦ t + (i.1 + 1) ≤ T)).map
          ⟨Nat.succ, Nat.succ_injective⟩,
          euclidNorm (rlsMultiEst γ ε M p (i.1 + 1) (Nat.succ_pos i.1) (S_init i) r s *ᵥ
            arRegressor p r (((i.1 + 1 - 1 + s : ℕ) : ℤ) - ((i.1 + 1 : ℕ) : ℤ)) -
            r ((i.1 + 1 - 1 + s : ℕ) : ℤ)) ^ 2 := by
      rw [Finset.sum_map]; refine Finset.sum_congr rfl fun t ht ↦ ?_
      dsimp only [e, Function.Embedding.coeFn_mk]
      rw [Nat.succ_eq_add_one,
        plotPredictedTarget_succ_eq γ ε M p W T S_init r t i (Finset.mem_filter.mp ht).2,
        show (((i.1 + 1 - 1 + (t + 1) : ℕ) : ℤ) - ((i.1 + 1 : ℕ) : ℤ)) = (t : ℤ) by omega,
        show ((i.1 + 1 - 1 + (t + 1) : ℕ) : ℤ) = (t : ℤ) + ((i.1 + 1 : ℕ) : ℤ) by omega]
    rw [hsub]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs ↦ ?_) (fun _ _ _ ↦ sq_nonneg _)
    rcases Finset.mem_map.mp hs with ⟨t, ht, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢; dsimp; omega
  rw [Finset.mul_sum]; exact (Finset.sum_le_sum hstep).trans ((Finset.mul_sum _ _ _).symm.trans_le
    (mul_le_mul_of_nonneg_left hsum_swap (by positivity)))
end PredictionTerm

/-! ### 4. Lemma E.3: Geometric Series Identities and Upper Bounds -/

section GeometricSeries
/-- First-order weighted geometric sum $S_1(\rho, N) = \sum_{i=1}^N i \rho^{i-1}$. -/
def geomSum1 (ρ : ℝ) (N : ℕ) : ℝ := ∑ i ∈ Finset.Icc 1 N, (i : ℝ) * ρ ^ (i - 1)
/-- Definitional unfolding of `geomSum1`. -/
theorem geomSum1_def (ρ : ℝ) (N : ℕ) :
    geomSum1 ρ N = ∑ i ∈ Finset.Icc 1 N, (i : ℝ) * ρ ^ (i - 1) := by rfl
/-- Second-order weighted geometric sum $S_2(\rho, N) = \sum_{i=1}^N i^2 \rho^{i-1}$. -/
def geomSum2 (ρ : ℝ) (N : ℕ) : ℝ := ∑ i ∈ Finset.Icc 1 N, (i : ℝ) ^ 2 * ρ ^ (i - 1)
/-- Definitional unfolding of `geomSum2`. -/
theorem geomSum2_def (ρ : ℝ) (N : ℕ) :
    geomSum2 ρ N = ∑ i ∈ Finset.Icc 1 N, (i : ℝ) ^ 2 * ρ ^ (i - 1) := by rfl
/-- Exact closed-form identity for `geomSum1 ρ N`. -/
theorem geomSum1_eq {ρ : ℝ} (hρ : ρ ≠ 1) (N : ℕ) :
    geomSum1 ρ N = (-(N + 1 : ℝ) * ρ ^ N * (1 - ρ) + (1 - ρ ^ (N + 1))) / (1 - ρ) ^ 2 := by
  refine (eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr hρ.symm))).mpr ?_
  induction N with | zero => simp [geomSum1_def] | succ N ih =>
    rw [geomSum1_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), ← geomSum1_def, add_mul,
      ih, Nat.add_sub_cancel]; push_cast; ring
/-- Exact closed-form identity for `geomSum2 ρ N`. -/
theorem geomSum2_eq {ρ : ℝ} (hρ : ρ ≠ 1) (N : ℕ) :
    geomSum2 ρ N =
      (1 + ρ - ((N + 1 : ℝ) ^ 2) * ρ ^ N + (2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) - 1) * ρ ^ (N + 1) -
        (N : ℝ) ^ 2 * ρ ^ (N + 2)) / (1 - ρ) ^ 3 := by
  refine (eq_div_iff (pow_ne_zero 3 (sub_ne_zero.mpr hρ.symm))).mpr ?_
  induction N with | zero => simp [geomSum2_def] | succ N ih =>
    rw [geomSum2_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), ← geomSum2_def, add_mul,
      ih, Nat.add_sub_cancel]; push_cast; ring
/-- Zeroth-order geometric sum upper bound $\sum_{i=0}^{N-1} \rho^i \le \tilde{W}$. -/
theorem geomSum0_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    ∑ i ∈ Finset.range N, ρ ^ i ≤ effectiveHorizon ρ N := by
  rw [effectiveHorizon_def]; exact le_min (geom_sum_range_le_inv hρ0 hρ1 N)
    ((Finset.sum_le_sum fun _ _ ↦ pow_le_one₀ hρ0 hρ1.le).trans_eq (by simp))
/-- First-order geometric sum bound `geomSum1 ρ N ≤ min (1 / (1 - ρ) ^ 2) (N ^ 2)`. -/
theorem geomSum1_le_min {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    geomSum1 ρ N ≤ min (1 / (1 - ρ) ^ 2) ((N : ℝ) ^ 2) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1; refine le_min ?_ ?_
  · rw [geomSum1_eq hρ1.ne N]; refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    rw [show -(N + 1 : ℝ) * ρ ^ N * (1 - ρ) + (1 - ρ ^ (N + 1)) =
      1 - (N : ℝ) * ρ ^ N * (1 - ρ) - ρ ^ N by rw [pow_succ]; ring]
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hρ0 N)) h1ρ.le,
      pow_nonneg hρ0 N]
  · rw [geomSum1_def]; refine (Finset.sum_le_sum (g := fun _ ↦ (N : ℝ)) fun i hi ↦ ?_).trans_eq
      (by simp [Nat.card_Icc, sq])
    exact (mul_le_mul (Nat.cast_le.mpr (Finset.mem_Icc.mp hi).2) (pow_le_one₀ hρ0 hρ1.le)
      (pow_nonneg hρ0 _) (Nat.cast_nonneg N)).trans_eq (mul_one _)
/-- First-order geometric sum upper bound `geomSum1 ρ N ≤ effectiveHorizon ρ N ^ 2`. -/
theorem geomSum1_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    geomSum1 ρ N ≤ effectiveHorizon ρ N ^ 2 := by
  rw [effectiveHorizon_def]; rcases le_total ((1 - ρ)⁻¹) (N : ℝ) with h | h
  · simpa [min_eq_left h, one_div, inv_pow] using
      (geomSum1_le_min hρ0 hρ1 N).trans (min_le_left _ _)
  · simpa [min_eq_right h] using (geomSum1_le_min hρ0 hρ1 N).trans (min_le_right _ _)
/-- First-order geometric sum bound `geomSum1 ρ N ≤ max (1 / (1 - ρ) ^ 2) (N ^ 2)`. -/
theorem geomSum1_le_max {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    geomSum1 ρ N ≤ max (1 / (1 - ρ) ^ 2) ((N : ℝ) ^ 2) :=
  (geomSum1_le_min hρ0 hρ1 N).trans min_le_max
/-- Second-order geometric sum bound `geomSum2 ρ N ≤ min (2 / (1 - ρ) ^ 3) (N ^ 3)`. -/
theorem geomSum2_le_min {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    geomSum2 ρ N ≤ min (2 / (1 - ρ) ^ 3) ((N : ℝ) ^ 3) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1; refine le_min ?_ ?_
  · rw [geomSum2_eq hρ1.ne N]; refine div_le_div_of_nonneg_right ?_ (pow_nonneg h1ρ.le 3)
    rw [show 1 + ρ - ((N + 1 : ℝ) ^ 2) * ρ ^ N + (2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) - 1) *
        ρ ^ (N + 1) - (N : ℝ) ^ 2 * ρ ^ (N + 2) = 1 + ρ - (N : ℝ) ^ 2 * ρ ^ N * (1 - ρ) ^ 2 -
        2 * (N : ℝ) * ρ ^ N * (1 - ρ) - ρ ^ N - ρ ^ (N + 1) by
      rw [pow_succ _ (N + 1), pow_succ _ N]; ring]
    have ht1 : 0 ≤ (N : ℝ) ^ 2 * ρ ^ N * (1 - ρ) ^ 2 := by positivity
    have ht2 : 0 ≤ 2 * (N : ℝ) * ρ ^ N * (1 - ρ) := by positivity
    nlinarith [pow_nonneg hρ0 N, pow_nonneg hρ0 (N + 1)]
  · rw [geomSum2_def]; refine (Finset.sum_le_sum (g := fun _ ↦ (N : ℝ) ^ 2) fun i hi ↦
      ?_).trans_eq (by simp [Nat.card_Icc]; ring)
    exact (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg i)
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hi).2) 2) (pow_le_one₀ hρ0 hρ1.le)
      (pow_nonneg hρ0 _) (sq_nonneg _)).trans_eq (mul_one _)
/-- Second-order geometric sum upper bound `geomSum2 ρ N ≤ 2 * effectiveHorizon ρ N ^ 3`. -/
theorem geomSum2_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    geomSum2 ρ N ≤ 2 * effectiveHorizon ρ N ^ 3 := by
  rw [effectiveHorizon_def]; rcases le_total ((1 - ρ)⁻¹) (N : ℝ) with h | h
  · simpa [min_eq_left h, div_eq_mul_inv, inv_pow] using
      (geomSum2_le_min hρ0 hρ1 N).trans (min_le_left _ _)
  · rw [min_eq_right h]; exact (geomSum2_le_min hρ0 hρ1 N).trans ((min_le_right _ _).trans
      (by linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) N) 3]))
/-- Second-order geometric sum bound `geomSum2 ρ N ≤ max (2 / (1 - ρ) ^ 3) (N ^ 3)`. -/
theorem geomSum2_le_max {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    geomSum2 ρ N ≤ max (2 / (1 - ρ) ^ 3) ((N : ℝ) ^ 3) :=
  (geomSum2_le_min hρ0 hρ1 N).trans min_le_max
end GeometricSeries

/-! ### 5. Theorem 4.1: Dynamic Regret Bound of PLOT -/

section MainTheorem
private lemma fin_sum_range_eq {W : ℕ} (f : ℕ → ℝ) :
    (∑ i : Fin W, f (i : ℕ)) = ∑ j ∈ Finset.range W, f j := Fin.sum_univ_eq_sum_range f W
private lemma fin_sum_Icc_eq {W : ℕ} (f : ℕ → ℝ) :
    (∑ i : Fin W, f (i.1 + 1)) = ∑ k ∈ Finset.Icc 1 W, f k := by
  rw [fin_sum_range_eq (fun j ↦ f (j + 1))]
  exact Finset.sum_nbij (· + 1)
    (fun j hj ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega)
    (fun _ _ _ _ h ↦ Nat.succ_injective h)
    (fun k hk ↦ ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr
      (by simp only [Finset.mem_coe, Finset.mem_Icc] at hk; omega)),
      by simp only [Finset.mem_coe, Finset.mem_Icc] at hk; dsimp; omega⟩) (fun _ _ ↦ rfl)
/-- Sharp $\gamma$-independent-numerator version of **Theorem 4.1**,
retaining `plotAlpha2Const` and `(1 - γ)⁻¹` directly as needed for hyperparameter tuning. -/
theorem plot_dynamic_regret_le_const {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {X : Matrix n n ℝ} (hR : R.PosDef) (hX : X.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R X = X) {c₀ ρ : ℝ} (hc0 : 0 ≤ c₀) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hK : ∀ k : ℕ, ‖lqtFeedforwardGain A B R X k‖ ≤ c₀ * ρ ^ k)
    (hL : ∀ k : ℕ, ‖lqtFeedforwardGain A B R X (k + 1) * A -
      lqtFeedforwardGain A B R X k‖ ≤ c₀ * ρ ^ k)
    {γ ε M D_r : ℝ} {p W T : ℕ} {x₀ : n → ℝ} {r : ℤ → n → ℝ} {S : ℕ → Matrix n (Fin p × n) ℝ}
    {S_init : ∀ k : Fin W, Fin (k.1 + 1) → Matrix n (Fin p × n) ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hε : 0 < ε) (hr : HasBoundedTarget D_r p T r)
    (hS : HasBoundedMultiStep p M T S) (hreal : IsFullARTrajectory p T S r)
    (hinit : ∀ (k : Fin W) (i : Fin (k.1 + 1)), S_init k i ∈ boundedOpBall M) :
    dynamicRegret A B Q R X T x₀ r (plotPolicy A B R X γ ε M p W T S_init) ≤
      plotAlpha1 A B R X c₀ D_r * ρ ^ (2 * W) * (1 - ρ)⁻¹ ^ 2 * (T : ℝ) +
        plotAlpha2Const B R X p M ε D_r c₀ * effectiveHorizon ρ W ^ 4 *
          dynamicsPathLength T S * (1 - γ)⁻¹ -
        plotAlpha3 B R X p M D_r c₀ * effectiveHorizon ρ W ^ 2 * ((T : ℝ) + 1) * Real.log γ -
        plotAlpha4 B R X p M D_r c₀ * effectiveHorizon ρ W ^ 3 * Real.log (1 - γ) +
        plotAlpha5Repaired B R X p M ε D_r γ c₀ * effectiveHorizon ρ W ^ 3 := by
  set d := Fintype.card n; set H := Matrix.lqrControlHessian B R X
  set W_eff := effectiveHorizon ρ W; set V_T := dynamicsPathLength T S
  obtain ⟨hM, _⟩ := hasBoundedMultiStep_iff.mp hS
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1; have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hW_nn : 0 ≤ W_eff := by dsimp only [W_eff]; rw [effectiveHorizon_def]; positivity
  have hV_nn : 0 ≤ V_T := by
    dsimp [V_T]; rw [dynamicsPathLength_def]; exact Finset.sum_nonneg fun _ _ ↦ frobNorm_nonneg _
  have hb1_nn : 0 ≤ rlsBeta1Const d p M ε D_r := by rw [rlsBeta1Const_def]; positivity
  have hb2_nn : 0 ≤ rlsBeta2 d p M D_r := by rw [rlsBeta2_def]; positivity
  have hb3_nn : 0 ≤ rlsBeta3 d p M D_r := by rw [rlsBeta3_def]; exact hb2_nn
  have hlogε : 0 ≤ Real.log ((ε + (p : ℝ) * D_r ^ 2) / ε) :=
    Real.log_nonneg ((one_le_div hε).mpr (by nlinarith [sq_nonneg D_r]))
  have hb4_nn : 0 ≤ rlsBeta4Repaired d p M ε D_r γ := by rw [rlsBeta4Repaired_def]; positivity
  have hlogγ : 0 ≤ Real.log (1 / γ) := (Real.log_pos (one_lt_one_div hγ0 hγ1)).le
  have hlog1γ : 0 ≤ Real.log (1 / (1 - γ)) := (Real.log_pos (one_lt_one_div h1γ (by linarith))).le
  have hdecomp := plotPolicy_regret_decomp hR hX hdare γ ε M p W T S_init x₀ r
  have htrunc := control_truncation_term_le (W := W) hc0 hρ0 hρ1 hK hr
  have hpred := control_prediction_term_le hc0 hρ0 hρ1 hK hL γ ε M p W T S_init r
  have hpred_inner : ∑ i : Fin W, ρ ^ (i : ℕ) *
      rlsMultiPredError γ ε M p (i.1 + 1) (Nat.succ_pos i.1) T (S_init i) r ≤
      (2 * rlsBeta1Const d p M ε D_r / (1 - γ)) * Real.sqrt (p : ℝ) * max M 1 ^ 2 * V_T *
          (2 * W_eff ^ 3) + rlsBeta2 d p M D_r * ((T : ℝ) + 1) * Real.log (1 / γ) * W_eff +
        rlsBeta3 d p M D_r * Real.log (1 / (1 - γ)) * W_eff ^ 2 +
        rlsBeta4Repaired d p M ε D_r γ * W_eff ^ 2 := by
    have hterm : ∀ i : Fin W, ρ ^ (i : ℕ) *
        rlsMultiPredError γ ε M p (i.1 + 1) (Nat.succ_pos i.1) T (S_init i) r ≤
        ((2 * rlsBeta1Const d p M ε D_r / (1 - γ)) * Real.sqrt (p : ℝ) * max M 1 ^ 2 * V_T) *
            ((i.1 + 1 : ℝ) ^ 2 * ρ ^ (i : ℕ)) +
          (rlsBeta2 d p M D_r * ((T : ℝ) + 1) * Real.log (1 / γ)) * ρ ^ (i : ℕ) +
          (rlsBeta3 d p M D_r * Real.log (1 / (1 - γ))) * ((i.1 + 1 : ℝ) * ρ ^ (i : ℕ)) +
          rlsBeta4Repaired d p M ε D_r γ * ((i.1 + 1 : ℝ) * ρ ^ (i : ℕ)) := fun i ↦ by
      have har :=
        ar_prediction_regret_le_const (Nat.succ_pos i.1) hγ0 hγ1 hε hr hS hreal (hinit i)
      have hpert : multiStepPathLengthFrob p (i.1 + 1) T S ≤
          Real.sqrt (p : ℝ) * (i.1 + 1 : ℝ) ^ 2 * max M 1 ^ 2 * V_T := by
        simpa [Nat.cast_add, Nat.cast_one] using multiStepPathLengthFrob_le hS (i.1 + 1)
      have har2 : rlsMultiPredError γ ε M p (i.1 + 1) (Nat.succ_pos i.1) T (S_init i) r ≤
          (2 * rlsBeta1Const d p M ε D_r / (1 - γ)) *
              (Real.sqrt (p : ℝ) * (i.1 + 1 : ℝ) ^ 2 * max M 1 ^ 2 * V_T) +
            rlsBeta2 d p M D_r * ((T : ℝ) + 1) * Real.log (1 / γ) +
            (i.1 + 1 : ℝ) * rlsBeta3 d p M D_r * Real.log (1 / (1 - γ)) +
            (i.1 + 1 : ℝ) * rlsBeta4Repaired d p M ε D_r γ := by
        refine har.trans ?_; dsimp only [d]; push_cast; gcongr
      exact (mul_le_mul_of_nonneg_left har2 (pow_nonneg hρ0 (i : ℕ))).trans_eq (by ring)
    have hg0 : (∑ i : Fin W, ρ ^ (i : ℕ)) ≤ W_eff := by
      rw [fin_sum_range_eq (fun j ↦ ρ ^ j)]; exact geomSum0_le hρ0 hρ1 W
    have hg1 : (∑ i : Fin W, (i.1 + 1 : ℝ) * ρ ^ (i : ℕ)) ≤ W_eff ^ 2 := by
      simpa only [geomSum1_def, ← fin_sum_Icc_eq (fun k ↦ (k : ℝ) * ρ ^ (k - 1)),
        Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using geomSum1_le hρ0 hρ1 W
    have hg2 : (∑ i : Fin W, (i.1 + 1 : ℝ) ^ 2 * ρ ^ (i : ℕ)) ≤ 2 * W_eff ^ 3 := by
      simpa only [geomSum2_def, ← fin_sum_Icc_eq (fun k ↦ (k : ℝ) ^ 2 * ρ ^ (k - 1)),
        Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using geomSum2_le hρ0 hρ1 W
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; gcongr
  have hmul_pred :=
    mul_le_mul_of_nonneg_left hpred_inner (by positivity : 0 ≤ 2 * c₀ ^ 2 * ‖H‖ * W_eff)
  refine (show dynamicRegret A B Q R X T x₀ r (plotPolicy A B R X γ ε M p W T S_init) ≤
      plotAlpha1 A B R X c₀ D_r * (ρ ^ (2 * W) / (1 - ρ) ^ 2) * (T : ℝ) +
        (2 * c₀ ^ 2 * ‖H‖ * W_eff) * ((2 * rlsBeta1Const d p M ε D_r / (1 - γ)) *
            Real.sqrt (p : ℝ) * max M 1 ^ 2 * V_T * (2 * W_eff ^ 3) +
          rlsBeta2 d p M D_r * ((T : ℝ) + 1) * Real.log (1 / γ) * W_eff +
          rlsBeta3 d p M D_r * Real.log (1 / (1 - γ)) * W_eff ^ 2 +
          rlsBeta4Repaired d p M ε D_r γ * W_eff ^ 2) by linarith).trans_eq ?_
  rw [plotAlpha2Const_def, plotAlpha3_def, plotAlpha4_def, plotAlpha5Repaired_def, one_div,
    Real.log_inv, one_div (1 - γ), Real.log_inv, div_eq_mul_inv, inv_pow,
    div_eq_mul_inv (2 * rlsBeta1Const _ _ _ _ _)]; ring
/-- **Theorem 4.1**: full dynamic regret bound of `plotPolicy` in terms of
`plotAlpha1`, `plotAlpha2Repaired`, `plotAlpha3`, `plotAlpha4`, and `plotAlpha5Repaired`. -/
theorem plot_dynamic_regret_le {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {X : Matrix n n ℝ} (hR : R.PosDef) (hX : X.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R X = X) {c₀ ρ : ℝ} (hc0 : 0 ≤ c₀) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hK : ∀ k : ℕ, ‖lqtFeedforwardGain A B R X k‖ ≤ c₀ * ρ ^ k)
    (hL : ∀ k : ℕ, ‖lqtFeedforwardGain A B R X (k + 1) * A -
      lqtFeedforwardGain A B R X k‖ ≤ c₀ * ρ ^ k)
    {γ ε M D_r : ℝ} {p W T : ℕ} {x₀ : n → ℝ} {r : ℤ → n → ℝ} {S : ℕ → Matrix n (Fin p × n) ℝ}
    {S_init : ∀ k : Fin W, Fin (k.1 + 1) → Matrix n (Fin p × n) ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hε : 0 < ε) (hr : HasBoundedTarget D_r p T r)
    (hS : HasBoundedMultiStep p M T S) (hreal : IsFullARTrajectory p T S r)
    (hinit : ∀ (k : Fin W) (i : Fin (k.1 + 1)), S_init k i ∈ boundedOpBall M) :
    dynamicRegret A B Q R X T x₀ r (plotPolicy A B R X γ ε M p W T S_init) ≤
      plotAlpha1 A B R X c₀ D_r * ρ ^ (2 * W) * (1 - ρ)⁻¹ ^ 2 * (T : ℝ) +
        plotAlpha2Repaired B R X p M ε D_r γ c₀ * effectiveHorizon ρ W ^ 4 *
          dynamicsPathLength T S * (1 - γ)⁻¹ -
        plotAlpha3 B R X p M D_r c₀ * effectiveHorizon ρ W ^ 2 * ((T : ℝ) + 1) * Real.log γ -
        plotAlpha4 B R X p M D_r c₀ * effectiveHorizon ρ W ^ 3 * Real.log (1 - γ) +
        plotAlpha5Repaired B R X p M ε D_r γ c₀ * effectiveHorizon ρ W ^ 3 := by
  obtain ⟨hM, _⟩ := hasBoundedMultiStep_iff.mp hS; have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hW_nn : 0 ≤ effectiveHorizon ρ W := by
    rw [effectiveHorizon_def]
    exact le_min (inv_nonneg.mpr (sub_pos.mpr hρ1).le) (Nat.cast_nonneg W)
  have hV_nn : 0 ≤ dynamicsPathLength T S := by
    rw [dynamicsPathLength_def]; exact Finset.sum_nonneg fun _ _ ↦ frobNorm_nonneg _
  have hb_le : rlsBeta1Const (Fintype.card n) p M ε D_r ≤
      rlsBeta1 (Fintype.card n) p M ε D_r γ := by
    rw [rlsBeta1Const_def, rlsBeta1_def, ← mul_div_assoc]
    exact le_div_self (by positivity) h1γ (by linarith)
  have ha2_le : plotAlpha2Const B R X p M ε D_r c₀ ≤ plotAlpha2Repaired B R X p M ε D_r γ c₀ := by
    rw [plotAlpha2Const_def, plotAlpha2Repaired_def]; gcongr
  exact (plot_dynamic_regret_le_const (x₀ := x₀) hR hX hdare hc0 hρ0 hρ1 hK hL hγ0 hγ1 hε hr hS
    hreal hinit).trans (by gcongr)
/-- **Theorem 4.1** specialized to `IsWellPosedLQT` and `Matrix.IsStabilizingDARE` using
`propC0` and `propRho` (without manual gain-decay binders). -/
theorem plot_dynamic_regret_le_wellPosed {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m] [Nonempty m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {X : Matrix n n ℝ} (hwp : IsWellPosedLQT A B Q R)
    (hX : Matrix.IsStabilizingDARE A B Q R X) {γ ε M D_r : ℝ} {p W T : ℕ} {x₀ : n → ℝ}
    {r : ℤ → n → ℝ} {S : ℕ → Matrix n (Fin p × n) ℝ}
    {S_init : ∀ k : Fin W, Fin (k.1 + 1) → Matrix n (Fin p × n) ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε : 0 < ε) (hr : HasBoundedTarget D_r p T r)
    (hS : HasBoundedMultiStep p M T S) (hreal : IsFullARTrajectory p T S r)
    (hinit : ∀ (k : Fin W) (i : Fin (k.1 + 1)), S_init k i ∈ boundedOpBall M) :
    let c₀ := propC0 B hwp.posDef_R.isHermitian hX.1.isHermitian
    let ρ := propRho hwp.posDef_Q.isHermitian hX.1.isHermitian
    dynamicRegret A B Q R X T x₀ r (plotPolicy A B R X γ ε M p W T S_init) ≤
      plotAlpha1 A B R X c₀ D_r * ρ ^ (2 * W) * (1 - ρ)⁻¹ ^ 2 * (T : ℝ) +
        plotAlpha2Repaired B R X p M ε D_r γ c₀ * effectiveHorizon ρ W ^ 4 *
          dynamicsPathLength T S * (1 - γ)⁻¹ -
        plotAlpha3 B R X p M D_r c₀ * effectiveHorizon ρ W ^ 2 * ((T : ℝ) + 1) * Real.log γ -
        plotAlpha4 B R X p M D_r c₀ * effectiveHorizon ρ W ^ 3 * Real.log (1 - γ) +
        plotAlpha5Repaired B R X p M ε D_r γ c₀ * effectiveHorizon ρ W ^ 3 :=
  plot_dynamic_regret_le hwp.posDef_R hX.1 hX.2.1 (propC0_nonneg hwp hX)
    (propRho_mem_Ico hwp hX).1 (propRho_mem_Ico hwp hX).2 (lqtFeedforwardGain_opNorm_le hwp hX)
    (lqtShiftedGain_opNorm_le hwp hX) hγ0 hγ1 hε hr hS hreal hinit
/-- **Theorem 4.1** under `IsRelaxedWellPosedLQT`: yields a unique stabilizing DARE solution
$X$ and uniform system-dependent decay constants $(c_0, \rho)$ for the PLOT regret bound. -/
theorem plot_dynamic_regret_le_relaxedWellPosed {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} (hrwp : IsRelaxedWellPosedLQT A B Q R) :
    ∃ X : Matrix n n ℝ, Matrix.IsStabilizingDARE A B Q R X ∧
      (∀ Y : Matrix n n ℝ, Matrix.IsStabilizingDARE A B Q R Y → Y = X) ∧
      ∃ c₀ > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ (γ ε M D_r : ℝ) (p W T : ℕ) (x₀ : n → ℝ) (r : ℤ → n → ℝ)
          (S : ℕ → Matrix n (Fin p × n) ℝ)
          (S_init : ∀ k : Fin W, Fin (k.1 + 1) → Matrix n (Fin p × n) ℝ),
          0 < γ → γ < 1 → 0 < ε → HasBoundedTarget D_r p T r → HasBoundedMultiStep p M T S →
          IsFullARTrajectory p T S r →
          (∀ (k : Fin W) (i : Fin (k.1 + 1)), S_init k i ∈ boundedOpBall M) →
          dynamicRegret A B Q R X T x₀ r (plotPolicy A B R X γ ε M p W T S_init) ≤
            plotAlpha1 A B R X c₀ D_r * ρ ^ (2 * W) * (1 - ρ)⁻¹ ^ 2 * (T : ℝ) +
              plotAlpha2Repaired B R X p M ε D_r γ c₀ * effectiveHorizon ρ W ^ 4 *
                dynamicsPathLength T S * (1 - γ)⁻¹ -
              plotAlpha3 B R X p M D_r c₀ * effectiveHorizon ρ W ^ 2 *
                ((T : ℝ) + 1) * Real.log γ -
              plotAlpha4 B R X p M D_r c₀ * effectiveHorizon ρ W ^ 3 * Real.log (1 - γ) +
              plotAlpha5Repaired B R X p M ε D_r γ c₀ * effectiveHorizon ρ W ^ 3 := by
  obtain ⟨X, hX, huniq, _, c₀, hc₀, ρ, hρ, hdecay⟩ :=
    exists_lqtGain_exp_decay_of_relaxedWellPosed hrwp
  refine ⟨X, hX, huniq, c₀, hc₀, ρ, hρ, fun γ ε M D_r p W T x₀ r S S_init hγ0 hγ1 hε hr hS hreal
    hinit ↦ plot_dynamic_regret_le (isRelaxedWellPosedLQT_iff.mp hrwp).2.2.2 hX.1 hX.2.1 hc₀.le
      hρ.1.le hρ.2 (fun t ↦ (hdecay t).1) (fun t ↦ (hdecay t).2) hγ0 hγ1 hε hr hS hreal hinit⟩
end MainTheorem

/-! ### 6. Corollary 4.2: Hyperparameter Tuning -/

section TuningCorollary
private lemma frobNorm_matrix_le_sqrt_row_mul_opNorm {n β : Type*} [Fintype n] [Fintype β]
    [DecidableEq β] (C : Matrix n β ℝ) : frobNorm C ≤ Real.sqrt (Fintype.card n : ℝ) * ‖C‖ := by
  classical
  have hop : ‖Cᵀ‖ = ‖C‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose C
  rw [← frobNorm_transpose, frobNorm_def, ← hop]
  exact Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm Cᵀ
/-- Total-variation bound `dynamicsPathLength T S ≤ 2 * √(card n) * M * T` under
`HasBoundedMultiStep p M T S`. -/
theorem dynamicsPathLength_le {n : Type*} [Fintype n] [DecidableEq n] {p T : ℕ} {M : ℝ}
    {S : ℕ → Matrix n (Fin p × n) ℝ} (hS : HasBoundedMultiStep p M T S) :
    dynamicsPathLength T S ≤ 2 * Real.sqrt (Fintype.card n : ℝ) * M * (T : ℝ) := by
  obtain ⟨hM, hS_bd⟩ := hasBoundedMultiStep_iff.mp hS; rw [dynamicsPathLength_def]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [show ∀ t : ℕ, S (t + 1) - S t = 0 from fun _ ↦ by ext _ j; exact Fin.elim0 j.1,
      frobNorm_zero, Finset.sum_const_zero]; positivity
  · refine (Finset.sum_le_sum fun t ht ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm (T : ℝ)])
    rw [Finset.mem_range] at ht
    have hS1 : ‖S (t + 1)‖ ≤ M := by
      simpa [multiStepMatrix_one hp S (t : ℤ)] using
        mem_boundedOpBall_iff.mp (hS_bd (t : ℤ) (by omega) (by omega) 1 le_rfl (by omega))
    have hS0 : ‖S t‖ ≤ M := by
      simpa [multiStepMatrix_one hp S ((t : ℤ) - 1)] using
        mem_boundedOpBall_iff.mp (hS_bd ((t : ℤ) - 1) (by omega) (by omega) 1 le_rfl (by omega))
    exact (frobNorm_matrix_le_sqrt_row_mul_opNorm _).trans ((mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans ((add_le_add hS1 hS0).trans_eq (two_mul M).symm))
      (Real.sqrt_nonneg _)).trans_eq (by ring))
/-- Tuned prediction horizon $W = \lceil -\log T / (2 \log \rho) \rceil$ for $\rho \in (0, 1)$,
defaulting to $1$ at $\rho = 0$. -/
def tunedHorizon (ρ : ℝ) (T : ℕ) : ℕ :=
  if ρ = 0 then 1 else Nat.ceil (-Real.log (T : ℝ) / (2 * Real.log ρ))
/-- Definitional unfolding of `tunedHorizon`. -/
theorem tunedHorizon_def (ρ : ℝ) (T : ℕ) : tunedHorizon ρ T =
    if ρ = 0 then 1 else Nat.ceil (-Real.log (T : ℝ) / (2 * Real.log ρ)) := by rfl
/-- For $\rho > 0$, `tunedHorizon ρ T` equals $\lceil -\log T / (2 \log \rho) \rceil$. -/
@[simp] theorem tunedHorizon_of_pos {ρ : ℝ} (hρ : 0 < ρ) (T : ℕ) :
    tunedHorizon ρ T = Nat.ceil (-Real.log (T : ℝ) / (2 * Real.log ρ)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hρ.ne'
/-- Tuned forgetting factor $\gamma = 1 - \sqrt{\frac{\max\{V_T, \log^2 T / T\}}{4 \sqrt{n} M T}}$
(`\label{corollary}`, incorporating the $\sqrt{n}$ rank factor from `dynamicsPathLength_le`). -/
def tunedForgettingFactor (n_dim : ℕ) (M V_T : ℝ) (T : ℕ) : ℝ :=
  1 - Real.sqrt (max V_T (Real.log (T : ℝ) ^ 2 / (T : ℝ)) /
    (4 * Real.sqrt (n_dim : ℝ) * M * (T : ℝ)))
/-- Definitional unfolding of `tunedForgettingFactor`. -/
theorem tunedForgettingFactor_def (n_dim : ℕ) (M V_T : ℝ) (T : ℕ) :
    tunedForgettingFactor n_dim M V_T T = 1 - Real.sqrt (max V_T
      (Real.log (T : ℝ) ^ 2 / (T : ℝ)) / (4 * Real.sqrt (n_dim : ℝ) * M * (T : ℝ))) := by rfl
private lemma one_lt_log_of_three_le {T : ℕ} (hT : 3 ≤ T) : 1 < Real.log (T : ℝ) := by
  have h3 : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  exact (Real.lt_log_iff_exp_lt (by positivity)).mpr (Real.exp_one_lt_d9.trans_le (by linarith))
private lemma tunedHorizon_pow_mul_le_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {T : ℕ}
    (hT : 1 ≤ T) : ρ ^ (2 * tunedHorizon ρ T) * (T : ℝ) ≤ 1 := by
  rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
  · simp [tunedHorizon_def]
  · rw [tunedHorizon_of_pos hρ_pos]; set W := Nat.ceil (-Real.log (T : ℝ) / (2 * Real.log ρ))
    have hlogρ : Real.log ρ < 0 := Real.log_neg hρ_pos hρ1
    have hmul : (W : ℝ) * (2 * Real.log ρ) ≤ -Real.log (T : ℝ) := by
      have := mul_le_mul_of_nonpos_right
        (Nat.le_ceil (-Real.log (T : ℝ) / (2 * Real.log ρ))) (by linarith : 2 * Real.log ρ ≤ 0)
      rwa [div_mul_cancel₀ _ (by linarith)] at this
    have hT_pos : (0 : ℝ) < (T : ℝ) := (by positivity)
    have hlog : Real.log (ρ ^ (2 * W) * (T : ℝ)) ≤ 0 := by
      rw [Real.log_mul (pow_pos hρ_pos _).ne' hT_pos.ne', Real.log_pow, Nat.cast_mul,
        Nat.cast_ofNat]; linarith
    exact ((Real.log_le_iff_le_exp (mul_pos (pow_pos hρ_pos _) hT_pos)).mp hlog).trans_eq
      Real.exp_zero
/-- **Corollary 4.2**: explicit non-asymptotic
$\max\{O(\sqrt{T V_T}), O(\log T)\}$ dynamic regret bound for PLOT under `tunedHorizon` and
`tunedForgettingFactor`. -/
theorem plot_tuned_regret_bound {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {X : Matrix n n ℝ} (hR : R.PosDef) (hX : X.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R X = X) {c₀ ρ : ℝ} (hc0 : 0 ≤ c₀) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hK : ∀ k : ℕ, ‖lqtFeedforwardGain A B R X k‖ ≤ c₀ * ρ ^ k)
    (hL : ∀ k : ℕ, ‖lqtFeedforwardGain A B R X (k + 1) * A -
      lqtFeedforwardGain A B R X k‖ ≤ c₀ * ρ ^ k) {ε M D_r : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (p : ℕ) : ∃ C > 0, ∀ (T : ℕ), 3 ≤ T →
      Real.log (T : ℝ) ^ 2 ≤ 2 * Real.sqrt (Fintype.card n : ℝ) * M * (T : ℝ) ^ 2 →
      ∀ (x₀ : n → ℝ) (r : ℤ → n → ℝ) (S : ℕ → Matrix n (Fin p × n) ℝ)
        (S_init : ∀ k : Fin (tunedHorizon ρ T), Fin (k.1 + 1) → Matrix n (Fin p × n) ℝ),
        HasBoundedTarget D_r p T r → HasBoundedMultiStep p M T S → IsFullARTrajectory p T S r →
        (∀ (k : Fin (tunedHorizon ρ T)) (i : Fin (k.1 + 1)), S_init k i ∈ boundedOpBall M) →
        dynamicRegret A B Q R X T x₀ r (plotPolicy A B R X (tunedForgettingFactor
          (Fintype.card n) M (dynamicsPathLength T S) T) ε M p (tunedHorizon ρ T) T S_init) ≤
          C * max (Real.sqrt ((T : ℝ) * dynamicsPathLength T S)) (Real.log (T : ℝ)) := by
  set d := Fintype.card n; have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1; set W_max := (1 - ρ)⁻¹
  have hW_max_nn : 0 ≤ W_max := inv_nonneg.mpr h1ρ.le; set γ_min : ℝ := 1 - 1 / Real.sqrt 2
  have hγ_min_pos : 0 < γ_min := by
    dsimp [γ_min]; rw [sub_pos, div_lt_one (by positivity)]
    exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  set sM := Real.sqrt (d : ℝ) * M; have hsM_pos : 0 < sM := by dsimp [sM]; positivity
  have ha1 : 0 ≤ plotAlpha1 A B R X c₀ D_r := by rw [plotAlpha1_def]; positivity
  have ha2 : 0 ≤ plotAlpha2Const B R X p M ε D_r c₀ := by
    rw [plotAlpha2Const_def, rlsBeta1Const_def]; positivity
  have ha3 : 0 ≤ plotAlpha3 B R X p M D_r c₀ := by rw [plotAlpha3_def, rlsBeta2_def]; positivity
  have ha4 : 0 ≤ plotAlpha4 B R X p M D_r c₀ := by
    rw [plotAlpha4_def, rlsBeta3_def, rlsBeta2_def]; positivity
  have hlogε : 0 ≤ Real.log ((ε + (p : ℝ) * D_r ^ 2) / ε) :=
    Real.log_nonneg ((one_le_div hε).mpr (by nlinarith [sq_nonneg D_r]))
  have ha5_1 : 0 ≤ plotAlpha5Repaired B R X p M ε D_r 1 c₀ := by
    rw [plotAlpha5Repaired_def, rlsBeta4Repaired_def, rlsBeta2_def]; positivity
  set C₁ := plotAlpha1 A B R X c₀ D_r * W_max ^ 2
  set C₂ := plotAlpha2Const B R X p M ε D_r c₀ * W_max ^ 4 * (2 * Real.sqrt sM)
  set C₃ := plotAlpha3 B R X p M D_r c₀ * W_max ^ 2 * (2 / (3 * γ_min * Real.sqrt sM))
  set C₄ := plotAlpha4 B R X p M D_r c₀ * W_max ^ 3 *
    ((1 / 2 : ℝ) * max 0 (Real.log (4 * sM)) + 1)
  set C₅ := plotAlpha5Repaired B R X p M ε D_r 1 c₀ * W_max ^ 3
  set C := C₁ + C₂ + C₃ + C₄ + C₅ + 1
  have hC_nn : 0 ≤ C₁ + C₂ + C₃ + C₄ + C₅ := by dsimp [C₁, C₂, C₃, C₄, C₅]; positivity
  refine ⟨C, by linarith, fun T hT hT_large x₀ r S S_init hr hS hreal hinit ↦ ?_⟩
  set V_T := dynamicsPathLength T S; let W := tunedHorizon ρ T; set W_eff := effectiveHorizon ρ W
  set γ := tunedForgettingFactor d M V_T T; set A_T := max V_T (Real.log (T : ℝ) ^ 2 / (T : ℝ))
  set B_T := 4 * sM * (T : ℝ); set U := max (Real.sqrt ((T : ℝ) * V_T)) (Real.log (T : ℝ))
  have hT_pos : (0 : ℝ) < (T : ℝ) := (by positivity); have hlogT := one_lt_log_of_three_le hT
  have hU_ge1 : 1 ≤ U := hlogT.le.trans (le_max_right _ _)
  have hV_nn : 0 ≤ V_T := by
    dsimp [V_T]; rw [dynamicsPathLength_def]; exact Finset.sum_nonneg fun _ _ ↦ frobNorm_nonneg _
  have hA_pos : 0 < A_T :=
    (div_pos (sq_pos_of_pos (zero_lt_one.trans hlogT)) hT_pos).trans_le (le_max_right _ _)
  have hB_pos : 0 < B_T := (by positivity)
  have hA_le : A_T ≤ (1 / 2 : ℝ) * B_T := (max_le (dynamicsPathLength_le hS)
    ((div_le_iff₀ hT_pos).mpr (hT_large.trans_eq (by dsimp [d, B_T, sM]; ring)))).trans_eq
    (by dsimp [B_T]; ring)
  have hδ_eq : 1 - γ = Real.sqrt (A_T / B_T) := by
    dsimp [γ, A_T, B_T, sM]; rw [tunedForgettingFactor_def, mul_assoc 4]; ring
  have hδ_pos : 0 < 1 - γ := by rw [hδ_eq]; exact Real.sqrt_pos.mpr (div_pos hA_pos hB_pos)
  have hδ_le : 1 - γ ≤ 1 / Real.sqrt 2 := by
    rw [hδ_eq, show (1 : ℝ) / Real.sqrt 2 = Real.sqrt (1 / 2) by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
    exact Real.sqrt_le_sqrt ((div_le_iff₀ hB_pos).mpr (by linarith only [hA_le]))
  have hγ0 : 0 < γ := hγ_min_pos.trans_le (by dsimp [γ_min]; linarith only [hδ_le])
  have hγ1 : γ < 1 := sub_pos.mp hδ_pos
  have hU_eq : Real.sqrt ((T : ℝ) * A_T) = U := by
    rw [show (T : ℝ) * A_T = max ((T : ℝ) * V_T) (Real.log (T : ℝ) ^ 2) by
        rw [mul_max_of_nonneg _ _ hT_pos.le, mul_div_cancel₀ _ hT_pos.ne'],
      Real.sqrt_monotone.map_max, Real.sqrt_sq (zero_le_one.trans hlogT.le)]
  have h4sqrt : Real.sqrt (4 * sM) = 2 * Real.sqrt sM := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hWeff : W_eff ≤ W_max := by dsimp [W_eff]; rw [effectiveHorizon_def]; exact min_le_left _ _
  have hWeff_nn : 0 ≤ W_eff := by
    dsimp [W_eff]; rw [effectiveHorizon_def]; exact le_min hW_max_nn (Nat.cast_nonneg _)
  have hreg := plot_dynamic_regret_le_const (x₀ := x₀) hR hX hdare hc0 hρ0 hρ1 hK hL hγ0 hγ1
    hε hr hS hreal hinit
  have ht1 : plotAlpha1 A B R X c₀ D_r * ρ ^ (2 * W) * (1 - ρ)⁻¹ ^ 2 * (T : ℝ) ≤ C₁ * U := by
    rw [show plotAlpha1 A B R X c₀ D_r * ρ ^ (2 * W) * (1 - ρ)⁻¹ ^ 2 * (T : ℝ) =
      C₁ * (ρ ^ (2 * W) * (T : ℝ)) by dsimp [C₁, W_max]; ring]
    exact mul_le_mul_of_nonneg_left ((tunedHorizon_pow_mul_le_one hρ0 hρ1
      (by omega : 1 ≤ T)).trans hU_ge1) (by dsimp [C₁]; positivity)
  have ht2 : plotAlpha2Const B R X p M ε D_r c₀ * W_eff ^ 4 * V_T * (1 - γ)⁻¹ ≤ C₂ * U := by
    have hV_div : V_T * (1 - γ)⁻¹ ≤ 2 * Real.sqrt sM * U := by
      rw [← div_eq_mul_inv]; refine (div_le_div_of_nonneg_right
        (le_max_left V_T (Real.log (T : ℝ) ^ 2 / (T : ℝ))) hδ_pos.le).trans ?_
      have hid : A_T / Real.sqrt (A_T / B_T) = Real.sqrt (A_T * B_T) := by
        rw [Real.sqrt_div hA_pos.le, div_div_eq_mul_div, Real.sqrt_mul hA_pos.le,
          div_eq_iff (Real.sqrt_pos.mpr hA_pos).ne', mul_assoc, mul_comm (Real.sqrt B_T),
          ← mul_assoc (Real.sqrt A_T), Real.mul_self_sqrt hA_pos.le]
      change A_T / (1 - γ) ≤ _; rw [hδ_eq, hid, show A_T * B_T = (4 * sM) * ((T : ℝ) * A_T) by
        dsimp [B_T]; ring, Real.sqrt_mul (by positivity), h4sqrt, hU_eq]
    rw [mul_assoc _ V_T]; exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hWeff_nn hWeff 4) ha2) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hV_div (by positivity))).trans_eq (by dsimp [C₂]; ring)
  have ht3 : -plotAlpha3 B R X p M D_r c₀ * W_eff ^ 2 * ((T : ℝ) + 1) * Real.log γ ≤ C₃ * U := by
    have hneg_log : -Real.log γ ≤ (1 - γ) / γ := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hγ0); rw [Real.log_inv] at h1
      linarith only [h1, show γ⁻¹ - 1 = (1 - γ) / γ by field_simp [hγ0.ne']]
    have hTδ : (T : ℝ) * (1 - γ) = U / (2 * Real.sqrt sM) := by
      rw [hδ_eq, ← hU_eq]; conv_lhs => rw [← Real.sqrt_sq hT_pos.le]
      rw [← Real.sqrt_mul (sq_nonneg _), show (T : ℝ) ^ 2 * (A_T / B_T) = ((T : ℝ) * A_T) /
        (4 * sM) by dsimp [B_T]; field_simp [hT_pos.ne'], Real.sqrt_div (by positivity), h4sqrt]
    have hT_log : ((T : ℝ) + 1) * (-Real.log γ) ≤ (2 / (3 * γ_min * Real.sqrt sM)) * U :=
      ((mul_le_mul (by linarith only [show (3 : ℝ) ≤ (T : ℝ) from by exact_mod_cast hT] :
          (T : ℝ) + 1 ≤ (4 / 3 : ℝ) * (T : ℝ)) hneg_log
        (neg_nonneg.mpr (Real.log_neg hγ0 hγ1).le) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hδ_pos.le hγ_min_pos
          (by dsimp [γ_min]; linarith only [hδ_le])) (by positivity))).trans_eq (by
          rw [show ((4 / 3 : ℝ) * (T : ℝ)) * ((1 - γ) / γ_min) =
            (4 / 3 : ℝ) * ((T : ℝ) * (1 - γ)) / γ_min by ring, hTδ]; field_simp; ring)
    rw [show -plotAlpha3 B R X p M D_r c₀ * W_eff ^ 2 * ((T : ℝ) + 1) * Real.log γ =
      plotAlpha3 B R X p M D_r c₀ * W_eff ^ 2 * (((T : ℝ) + 1) * (-Real.log γ)) by ring]
    exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hWeff_nn
      hWeff 2) ha3) (mul_nonneg (by positivity) (neg_nonneg.mpr (Real.log_neg hγ0 hγ1).le))).trans
      (mul_le_mul_of_nonneg_left hT_log (by positivity))).trans_eq (by dsimp [C₃]; ring)
  have ht4 : -plotAlpha4 B R X p M D_r c₀ * W_eff ^ 3 * Real.log (1 - γ) ≤ C₄ * U := by
    have hB_div_A : B_T / A_T ≤ 4 * sM * (T : ℝ) ^ 2 := by
      have hA_invT : 1 / (T : ℝ) ≤ A_T := (div_le_div_of_nonneg_right
        (by nlinarith only [hlogT]) hT_pos.le).trans (le_max_right _ _)
      rw [div_le_iff₀ hA_pos]
      have h := mul_le_mul_of_nonneg_left hA_invT (by positivity : 0 ≤ 4 * sM * (T : ℝ) ^ 2)
      rwa [show 4 * sM * (T : ℝ) ^ 2 * (1 / (T : ℝ)) = B_T by
        dsimp [B_T]; field_simp [hT_pos.ne']] at h
    have hlog_δ : -Real.log (1 - γ) ≤
        ((1 / 2 : ℝ) * max 0 (Real.log (4 * sM)) + 1) * Real.log (T : ℝ) := by
      rw [hδ_eq, Real.sqrt_eq_rpow, Real.log_rpow (div_pos hA_pos hB_pos), ← mul_neg,
        ← Real.log_inv, inv_div]
      have hbd : Real.log (B_T / A_T) ≤ Real.log (4 * sM) + 2 * Real.log (T : ℝ) :=
        (Real.log_le_log (div_pos hB_pos hA_pos) hB_div_A).trans_eq (by
          rw [Real.log_mul (by positivity) (pow_pos hT_pos 2).ne', Real.log_pow, Nat.cast_ofNat])
      have hm0 : Real.log (4 * sM) ≤ max 0 (Real.log (4 * sM)) * Real.log (T : ℝ) :=
        (le_max_right 0 _).trans (le_mul_of_one_le_right (le_max_left 0 _) hlogT.le)
      linarith only [hbd, hm0]
    rw [show -plotAlpha4 B R X p M D_r c₀ * W_eff ^ 3 * Real.log (1 - γ) =
      plotAlpha4 B R X p M D_r c₀ * W_eff ^ 3 * (-Real.log (1 - γ)) by ring]
    exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hWeff_nn
      hWeff 3) ha4) (neg_nonneg.mpr (Real.log_neg hδ_pos (sub_lt_self 1 hγ0)).le)).trans
      (mul_le_mul_of_nonneg_left (hlog_δ.trans (mul_le_mul_of_nonneg_left (le_max_right _ _)
        (by positivity))) (by positivity))).trans_eq (by dsimp [C₄]; ring)
  have ht5 : plotAlpha5Repaired B R X p M ε D_r γ c₀ * W_eff ^ 3 ≤ C₅ * U := by
    have ha5_le : plotAlpha5Repaired B R X p M ε D_r γ c₀ ≤
        plotAlpha5Repaired B R X p M ε D_r 1 c₀ := by
      rw [plotAlpha5Repaired_def, plotAlpha5Repaired_def, rlsBeta4Repaired_def,
        rlsBeta4Repaired_def]; gcongr
    exact (mul_le_mul ha5_le (pow_le_pow_left₀ hWeff_nn hWeff 3) (pow_nonneg hWeff_nn 3)
      ha5_1).trans (le_mul_of_one_le_right (mul_nonneg ha5_1 (pow_nonneg hW_max_nn 3)) hU_ge1)
  have hsum : plotAlpha1 A B R X c₀ D_r * ρ ^ (2 * W) * (1 - ρ)⁻¹ ^ 2 * (T : ℝ) +
        plotAlpha2Const B R X p M ε D_r c₀ * W_eff ^ 4 * V_T * (1 - γ)⁻¹ -
        plotAlpha3 B R X p M D_r c₀ * W_eff ^ 2 * ((T : ℝ) + 1) * Real.log γ -
        plotAlpha4 B R X p M D_r c₀ * W_eff ^ 3 * Real.log (1 - γ) +
        plotAlpha5Repaired B R X p M ε D_r γ c₀ * W_eff ^ 3 ≤ (C₁ + C₂ + C₃ + C₄ + C₅) * U := by
    linarith only [ht1, ht2, ht3, ht4, ht5]
  exact (hreg.trans hsum).trans (mul_le_mul_of_nonneg_right (by linarith only)
    (zero_le_one.trans hU_ge1))
/-- Asymptotic form of **Corollary 4.2**: removes the explicit
`log T ^ 2 ≤ 2 √n M T ^ 2` side condition for all `T ≥ T₀`. -/
theorem plot_tuned_regret_asymptotic {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {X : Matrix n n ℝ} (hR : R.PosDef) (hX : X.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R X = X) {c₀ ρ : ℝ} (hc0 : 0 ≤ c₀) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hK : ∀ k : ℕ, ‖lqtFeedforwardGain A B R X k‖ ≤ c₀ * ρ ^ k)
    (hL : ∀ k : ℕ, ‖lqtFeedforwardGain A B R X (k + 1) * A -
      lqtFeedforwardGain A B R X k‖ ≤ c₀ * ρ ^ k) {ε M D_r : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (p : ℕ) : ∃ C > 0, ∃ T₀ : ℕ, ∀ (T : ℕ), T₀ ≤ T →
      ∀ (x₀ : n → ℝ) (r : ℤ → n → ℝ) (S : ℕ → Matrix n (Fin p × n) ℝ)
        (S_init : ∀ k : Fin (tunedHorizon ρ T), Fin (k.1 + 1) → Matrix n (Fin p × n) ℝ),
        HasBoundedTarget D_r p T r → HasBoundedMultiStep p M T S → IsFullARTrajectory p T S r →
        (∀ (k : Fin (tunedHorizon ρ T)) (i : Fin (k.1 + 1)), S_init k i ∈ boundedOpBall M) →
        dynamicRegret A B Q R X T x₀ r (plotPolicy A B R X (tunedForgettingFactor
          (Fintype.card n) M (dynamicsPathLength T S) T) ε M p (tunedHorizon ρ T) T S_init) ≤
          C * max (Real.sqrt ((T : ℝ) * dynamicsPathLength T S)) (Real.log (T : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ :=
    plot_tuned_regret_bound hR hX hdare hc0 hρ0 hρ1 hK hL hε hM p (D_r := D_r)
  refine ⟨C, hC, max 3 (Nat.ceil (2 / (Real.sqrt (Fintype.card n : ℝ) * M))), fun T hT ↦ ?_⟩
  have hT3 : 3 ≤ T := (le_max_left _ _).trans hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := (by positivity)
  have h4 : 2 ≤ Real.sqrt (Fintype.card n : ℝ) * M * (T : ℝ) := by
    rw [mul_comm _ (T : ℝ), ← div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr
      (Nat.cast_pos.mpr Fintype.card_pos)) hM)]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 3 _).trans hT)
  have hlog_sqrt : Real.log (T : ℝ) ≤ 2 * Real.sqrt (T : ℝ) := by
    have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hT_pos)
    conv_lhs => rw [show (T : ℝ) = Real.sqrt (T : ℝ) ^ 2 from (Real.sq_sqrt hT_pos.le).symm]
    rw [Real.log_pow, Nat.cast_ofNat]; linarith
  have hlog_sq : Real.log (T : ℝ) ^ 2 ≤ 4 * (T : ℝ) :=
    (pow_le_pow_left₀ (zero_lt_one.trans (one_lt_log_of_three_le hT3)).le hlog_sqrt 2).trans_eq
      (show (2 * Real.sqrt (T : ℝ)) ^ 2 = 4 * (T : ℝ) by
        rw [mul_pow, Real.sq_sqrt hT_pos.le]; ring)
  exact hbd T hT3 (hlog_sq.trans (by nlinarith))
/-- **Corollary 4.2** specialized to `IsWellPosedLQT` and `Matrix.IsStabilizingDARE` using
`propC0` and `propRho`. -/
theorem plot_tuned_regret_bound_wellPosed {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m] [Nonempty m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {X : Matrix n n ℝ} (hwp : IsWellPosedLQT A B Q R)
    (hX : Matrix.IsStabilizingDARE A B Q R X) {ε M D_r : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (p : ℕ) : let ρ := propRho hwp.posDef_Q.isHermitian hX.1.isHermitian
    ∃ C > 0, ∃ T₀ : ℕ, ∀ (T : ℕ), T₀ ≤ T →
      ∀ (x₀ : n → ℝ) (r : ℤ → n → ℝ) (S : ℕ → Matrix n (Fin p × n) ℝ)
        (S_init : ∀ k : Fin (tunedHorizon ρ T), Fin (k.1 + 1) → Matrix n (Fin p × n) ℝ),
        HasBoundedTarget D_r p T r → HasBoundedMultiStep p M T S → IsFullARTrajectory p T S r →
        (∀ (k : Fin (tunedHorizon ρ T)) (i : Fin (k.1 + 1)), S_init k i ∈ boundedOpBall M) →
        dynamicRegret A B Q R X T x₀ r (plotPolicy A B R X (tunedForgettingFactor
          (Fintype.card n) M (dynamicsPathLength T S) T) ε M p (tunedHorizon ρ T) T S_init) ≤
          C * max (Real.sqrt ((T : ℝ) * dynamicsPathLength T S)) (Real.log (T : ℝ)) :=
  plot_tuned_regret_asymptotic hwp.posDef_R hX.1 hX.2.1 (propC0_nonneg hwp hX)
    (propRho_mem_Ico hwp hX).1 (propRho_mem_Ico hwp hX).2
    (lqtFeedforwardGain_opNorm_le hwp hX) (lqtShiftedGain_opNorm_le hwp hX) hε hM p
end TuningCorollary

/-! ### 7. Joint Intended-Domain Non-Vacuity Witness -/

section JointNonVacuity
/-- **Joint Non-Vacuity Witness** on a 4-dimensional stabilizable LTI system
(`A = I₄`, `B = I₄`, `Q = (4/3) I₄`, `R = I₄`, `X = 2 I₄`, `ρ = 1 / √3 ∈ (0, 1)`)
tracking the quarter-turn circular AR(1) target `circularTarget` (`V_T = 0`, `L_T ≥ T > 0`):
all hypotheses of Theorem 4.1 and Corollary 4.2 hold jointly on this dynamical object. -/
theorem plot_main_theorems_jointly_inhabited :
    let A : Matrix (Fin 4) (Fin 4) ℝ := 1; let B : Matrix (Fin 4) (Fin 4) ℝ := 1
    let Q : Matrix (Fin 4) (Fin 4) ℝ := (4 / 3 : ℝ) • 1; let R : Matrix (Fin 4) (Fin 4) ℝ := 1
    let X : Matrix (Fin 4) (Fin 4) ℝ := (2 : ℝ) • 1; let r₀ : Fin 4 → ℝ := ![0, 0, 1, 0]
    let S_const := circularMatrixAR1 1 (Real.pi / 2)
    let r := circularTarget 1 (Real.pi / 2) r₀
    ∃ (hwp : IsWellPosedLQT A B Q R) (hX : Matrix.IsStabilizingDARE A B Q R X),
      0 < propRho hwp.posDef_Q.isHermitian hX.1.isHermitian ∧
      propRho hwp.posDef_Q.isHermitian hX.1.isHermitian < 1 ∧
      (∀ T : ℕ, HasBoundedTarget 4 1 T r ∧ HasBoundedMultiStep 1 4 T (fun _ ↦ S_const) ∧
        IsFullARTrajectory 1 T (fun _ ↦ S_const) r ∧
        dynamicsPathLength T (fun _ ↦ S_const) = 0 ∧ (T : ℝ) ≤ targetPathLength T r) ∧
      (∀ (T W : ℕ) (S_init : ∀ k : Fin W, Fin (k.1 + 1) → Matrix (Fin 4) (Fin 1 × Fin 4) ℝ),
        (∀ k i, S_init k i = 0) →
        dynamicRegret A B Q R X T 0 r (plotPolicy A B R X (1 / 2) 1 4 1 W T S_init) ≤
          plotAlpha1 A B R X (propC0 B hwp.posDef_R.isHermitian hX.1.isHermitian) 4 *
              propRho hwp.posDef_Q.isHermitian hX.1.isHermitian ^ (2 * W) *
              (1 - propRho hwp.posDef_Q.isHermitian hX.1.isHermitian)⁻¹ ^ 2 * (T : ℝ) -
            plotAlpha3 B R X 1 4 4 (propC0 B hwp.posDef_R.isHermitian hX.1.isHermitian) *
              effectiveHorizon (propRho hwp.posDef_Q.isHermitian hX.1.isHermitian) W ^ 2 *
              ((T : ℝ) + 1) * Real.log (1 / 2) -
            plotAlpha4 B R X 1 4 4 (propC0 B hwp.posDef_R.isHermitian hX.1.isHermitian) *
              effectiveHorizon (propRho hwp.posDef_Q.isHermitian hX.1.isHermitian) W ^ 3 *
              Real.log (1 - 1 / 2) +
            plotAlpha5Repaired B R X 1 4 1 4 (1 / 2)
              (propC0 B hwp.posDef_R.isHermitian hX.1.isHermitian) *
              effectiveHorizon (propRho hwp.posDef_Q.isHermitian hX.1.isHermitian) W ^ 3) ∧
      (∃ C > 0, ∃ T₀ : ℕ, ∀ (T : ℕ), T₀ ≤ T →
        let ρ := propRho hwp.posDef_Q.isHermitian hX.1.isHermitian
        let γ := tunedForgettingFactor (Fintype.card (Fin 4)) 4
          (dynamicsPathLength T (fun _ ↦ S_const)) T
        let S_init : ∀ k : Fin (tunedHorizon ρ T),
          Fin (k.1 + 1) → Matrix (Fin 4) (Fin 1 × Fin 4) ℝ := fun _ _ ↦ 0
        dynamicRegret A B Q R X T 0 r (plotPolicy A B R X γ 1 4 1 (tunedHorizon ρ T) T S_init) ≤
          C * Real.log (T : ℝ)) := by
  intro A B Q R X r₀ S_const r
  have hwp : IsWellPosedLQT A B Q R := (isWellPosedLQT_iff).mpr ⟨Matrix.isStabilizable_iff.mpr
    ⟨1, by simpa [A, B] using Matrix.isSchurStable_zero⟩, Matrix.PosDef.one.smul (by norm_num),
    Matrix.PosDef.one⟩
  have hHess : Matrix.lqrControlHessian B R X = (3 : ℝ) • 1 := by
    rw [Matrix.lqrControlHessian_def]; simp only [B, R, X, transpose_one, mul_one, one_mul]
    ext i j; simp [Matrix.one_apply]; split_ifs <;> norm_num
  have hHess_inv : (Matrix.lqrControlHessian B R X)⁻¹ = (1 / 3 : ℝ) • 1 := by
    rw [hHess]; exact Matrix.inv_eq_right_inv (by rw [smul_mul_smul_comm, mul_one]; norm_num)
  have hGain : Matrix.lqrGain A B R X = (2 / 3 : ℝ) • 1 := by
    rw [Matrix.lqrGain_def, hHess_inv]
    simp only [B, A, X, transpose_one, one_mul, smul_mul_smul_comm, mul_one]; norm_num
  have hAcl : A - B * Matrix.lqrGain A B R X = (1 / 3 : ℝ) • 1 := by
    rw [hGain]; simp only [A, B, Matrix.one_mul]; ext i j
    simp [Matrix.one_apply]; split_ifs <;> norm_num
  have hDare : Matrix.riccatiStep A B Q R X = X := by
    rw [Matrix.riccatiStep_def, hHess_inv]; simp only [A, B, Q, X, transpose_one, mul_one,
      one_mul, smul_mul_smul_comm]; ext i j; simp [Matrix.one_apply]; split_ifs <;> norm_num
  have hX : Matrix.IsStabilizingDARE A B Q R X := Matrix.isStabilizingDARE_iff.mpr
    ⟨(Matrix.PosDef.one.smul (by norm_num)).posSemidef, hDare,
      by rw [hAcl]; exact Matrix.isSchurStable_smul_one (by norm_num)⟩
  set ρ := propRho hwp.posDef_Q.isHermitian hX.1.isHermitian
  have hρ_pos : 0 < ρ := by
    rw [propRho_pos_iff hwp hX]; set e₀ : Fin 4 → ℝ := ![1, 0, 0, 0]
    have he₀ : euclidNorm e₀ ^ 2 = 1 := by
      rw [euclidNorm_sq, dotProduct, Fin.sum_univ_four]; simp [e₀]
    have hq : ∀ c : ℝ, quadForm (c • (1 : Matrix (Fin 4) (Fin 4) ℝ)) e₀ = c := fun c ↦ by
      rw [quadForm_def, dotProduct, Fin.sum_univ_four]
      simp [e₀, mulVec, dotProduct, Fin.sum_univ_four]
    have h1 := minEigenvalue_mul_euclidNorm_sq_le_quadForm hwp.posDef_Q.isHermitian e₀
    have h2 := quadForm_le_maxEigenvalue_mul_euclidNorm_sq hX.1.isHermitian e₀
    dsimp only [Q] at h1; dsimp only [X] at h2; rw [he₀, mul_one, hq] at h1 h2; linarith
  have hr₀_norm : euclidNorm r₀ = 1 := (sq_eq_sq₀ (euclidNorm_nonneg _) zero_le_one).mp
    (by rw [euclidNorm_sq, dotProduct, Fin.sum_univ_four]; simp [r₀])
  have hcirc : ∀ T : ℕ, HasBoundedTarget 4 1 T r ∧ HasBoundedMultiStep 1 4 T (fun _ ↦ S_const) ∧
      IsFullARTrajectory 1 T (fun _ ↦ S_const) r ∧ dynamicsPathLength T (fun _ ↦ S_const) = 0 ∧
      (T : ℝ) ≤ targetPathLength T r := fun T ↦ by
    have hq := circularTarget_quarterTurn_bounded (by norm_num : (0 : ℝ) < 1)
      (by simp [r₀] : 0 < r₀ 2 ^ 2 + r₀ 3 ^ 2) T; dsimp only at hq
    rw [show 2 * (1 + 1 : ℝ) * euclidNorm r₀ = 4 by rw [hr₀_norm]; norm_num,
      show 1 * Real.sqrt (r₀ 2 ^ 2 + r₀ 3 ^ 2) = 1 by simp [r₀],
      show (2 * (1 + 1 : ℝ)) = 4 by norm_num] at hq
    exact ⟨hq.2.1, hq.2.2.1, hq.1, hq.2.2.2.1, by simpa only [one_mul] using hq.2.2.2.2.2⟩
  have hinit0 : ∀ {W : ℕ}
      (S_init : ∀ k : Fin W, Fin (k.1 + 1) → Matrix (Fin 4) (Fin 1 × Fin 4) ℝ),
      (∀ k i, S_init k i = 0) → ∀ k i, S_init k i ∈ boundedOpBall (4 : ℝ) :=
    fun S_init hz k i ↦ by rw [hz k i, mem_boundedOpBall_iff, norm_zero]; norm_num
  obtain ⟨C, hC, T₀, hT_bd⟩ := plot_tuned_regret_bound_wellPosed hwp hX (ε := 1) (M := 4)
    (D_r := 4) zero_lt_one (by norm_num) 1
  refine ⟨hwp, hX, hρ_pos, (propRho_mem_Ico hwp hX).2, hcirc, fun T W S_init hz ↦ ?_, C, hC,
    max T₀ 3, fun T hT ↦ ?_⟩
  · obtain ⟨hBT, hBMS, hAR, hVT0, _⟩ := hcirc T
    have hb := plot_dynamic_regret_le_wellPosed (x₀ := 0) hwp hX (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) zero_lt_one hBT hBMS hAR (hinit0 S_init hz)
    dsimp only at hb; rwa [hVT0, mul_zero, zero_mul, add_zero] at hb
  · obtain ⟨hBT, hBMS, hAR, hVT0, _⟩ := hcirc T
    have hb := hT_bd T ((le_max_left _ _).trans hT) 0 r (fun _ ↦ S_const) (fun _ _ ↦ 0)
      hBT hBMS hAR (hinit0 _ fun _ _ ↦ rfl)
    dsimp only; rw [hVT0]; rwa [hVT0, mul_zero, Real.sqrt_zero, max_eq_right
      (zero_lt_one.trans (one_lt_log_of_three_le ((le_max_right _ _).trans hT))).le] at hb
end JointNonVacuity

end Papers.arxiv_2402_10036

end
