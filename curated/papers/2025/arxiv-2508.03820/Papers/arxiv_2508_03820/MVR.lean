/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sokolov, Abdurakhmon Sadiev, Yury
   Demidovich, Fawaz S Al-Qahtani, Peter Richtárik, "Bernoulli-LoRA: A Theoretical Framework for
   Randomized Low-Rank Adaptation", arXiv:2508.03820 (v1), https://arxiv.org/abs/2508.03820.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03820.GD

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Bernoulli-LoRA-MVR: Momentum Variance Reduction

Formalizes Section 7 and Appendix C.3 (`\label{apx:B-LoRA-MVR}`) of
`arXiv_p-lora.tex` (`arXiv:2508.03820v1`):

- **MVR estimator update (`mvrGradUpdate`)**: `∇f_ξ(wNext) + (1 - b) • (gPrev - ∇f_ξ(wPrev))`
  (`\label{eq:est_mvr}`).
- **Variance-reduction error recursion (`\label{lem:aux_lem_mvr}`)**: pointwise
  (`mvr_est_error_pointwise`), filtered conditional (`mvr_est_error_condExp_ae_le`), and
  unconditional (`mvr_est_error_le`) recursions under `BoundedVariance` and per-sample
  `L`-smoothness, plus inductive `L²` stability (`matMemLpTwo_mvr_iter`).
- **Smooth non-convex convergence (`\label{th:B_LoRA_MVR}`)**: Lyapunov descent with
  `Φ_t = f(W^t) - f^* + (γ λ_max^p / (2 b (2 - b))) ‖G^t - ∇f(W^t)‖^2`, proving both the
  sharper Appendix C.3 rate (`mvr_non_cvx`, denominator `b (2 - b) T`) and the Main Theorem
  corollary (`mvr_non_cvx_main`, denominator `b T`).
- **Polyak–Łojasiewicz linear convergence (`\label{th:B-LORA-MVR-PL}`)**: formalized in
  `Papers.«arxiv-2508.03820».MVRPL`.

## Source correspondence

Corresponds to Lemma `\label{lem:aux_lem_mvr}` and Theorem `\label{th:B_LoRA_MVR}`
(`arXiv_p-lora.tex`, lines 411–419 and 1513–1673).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2508_03820

section BernoulliLoraMVR

open scoped Matrix.Norms.Frobenius

private lemma one_sub_mul_sub_quad_nonneg_mvr {x K : ℝ} (hx : 0 ≤ x) (hK : 0 ≤ K)
    (h : x * (1 + √K) ≤ 1) : 0 ≤ 1 - x - K * x ^ 2 := by
  have hsq : K * x ^ 2 = (√K * x) * (√K * x) := by
    calc
      K * x ^ 2 = (√K * √K) * x ^ 2 := by rw [Real.mul_self_sqrt hK]
      _ = (√K * x) * (√K * x) := by ring
  have hs1 : √K * x ≤ 1 := by nlinarith [Real.sqrt_nonneg K]
  have hmul : (√K * x) * (√K * x) ≤ 1 * (√K * x) :=
    mul_le_mul_of_nonneg_right hs1 (mul_nonneg (Real.sqrt_nonneg K) hx)
  linarith

private lemma step_lyapunov_coeff_nonneg_mvr {γ L C : ℝ} (hγ : 0 < γ) (hL : 0 < L) (hC : 0 ≤ C)
    (hγ_le : γ ≤ 1 / (L * (1 + √(2 * C)))) :
    0 ≤ 1 / (2 * γ) - L / 2 - C * γ * L ^ 2 := by
  have hden : 0 < L * (1 + √(2 * C)) := mul_pos hL (by positivity)
  have hx : γ * L * (1 + √(2 * C)) ≤ 1 := by
    have h1 := (le_div_iff₀ hden).mp hγ_le
    linarith
  have h0 := one_sub_mul_sub_quad_nonneg_mvr (mul_nonneg hγ.le hL.le) (by positivity : 0 ≤ 2 * C) hx
  have halg : 1 / (2 * γ) - L / 2 - C * γ * L ^ 2 =
      (1 - γ * L - 2 * C * (γ * L) ^ 2) / (2 * γ) := by
    field_simp [hγ.ne']
  rw [halg]
  exact div_nonneg h0 (by positivity)

private lemma matMinEig_congr_mvr {d : ℕ} [NeZero d] {H₁ H₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (heq : H₁ = H₂) :
    matMinEig H₁ h₁ = matMinEig H₂ h₂ := by
  subst heq; rfl

theorem matMaxEig_congr_mvr {d : ℕ} [NeZero d] {H₁ H₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (heq : H₁ = H₂) :
    matMaxEig H₁ h₁ = matMaxEig H₂ h₂ := by
  subst heq; rfl

theorem lambdaMinP_congr_mvr {m n : ℕ} [NeZero m] [NeZero n] (p : ℝ)
    {HB₁ HB₂ : Matrix (Fin m) (Fin m) ℝ} (hB₁ : HB₁.IsHermitian) (hB₂ : HB₂.IsHermitian)
    {HA₁ HA₂ : Matrix (Fin n) (Fin n) ℝ} (hA₁ : HA₁.IsHermitian) (hA₂ : HA₂.IsHermitian)
    (heqB : HB₁ = HB₂) (heqA : HA₁ = HA₂) :
    lambdaMinP p HB₁ hB₁ HA₁ hA₁ = lambdaMinP p HB₂ hB₂ HA₂ hA₂ := by
  rw [lambdaMinP_def, lambdaMinP_def, matMinEig_congr_mvr hB₁ hB₂ heqB,
    matMinEig_congr_mvr hA₁ hA₂ heqA]

theorem lambdaMaxP_congr_mvr {m n : ℕ} [NeZero m] [NeZero n] (p : ℝ)
    {HB₁ HB₂ : Matrix (Fin m) (Fin m) ℝ} (hB₁ : HB₁.IsHermitian) (hB₂ : HB₂.IsHermitian)
    {HA₁ HA₂ : Matrix (Fin n) (Fin n) ℝ} (hA₁ : HA₁.IsHermitian) (hA₂ : HA₂.IsHermitian)
    (heqB : HB₁ = HB₂) (heqA : HA₁ = HA₂) :
    lambdaMaxP p HB₁ hB₁ HA₁ hA₁ = lambdaMaxP p HB₂ hB₂ HA₂ hA₂ := by
  rw [lambdaMaxP_def, lambdaMaxP_def, matMaxEig_congr_mvr hB₁ hB₂ heqB,
    matMaxEig_congr_mvr hA₁ hA₂ heqA]

theorem lambdaMaxP_nonneg_of_proj_mvr {m n r : ℕ} [NeZero m] [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Ω → Bool} (hc : Measurable c)
    {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B)
    {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : P.map c = bernoulliBoolMeasure p hp0 hp1)
    (hcB : IndepFun c B P) (hcA : IndepFun c A P)
    (hHB : (matIntegral (fun ω ↦ leftProj (B ω)) P).IsHermitian)
    (hHA : (matIntegral (fun ω ↦ rightProj (A ω)) P).IsHermitian) :
    0 ≤ lambdaMaxP p (matIntegral (fun ω ↦ leftProj (B ω)) P) hHB
      (matIntegral (fun ω ↦ rightProj (A ω)) P) hHA := by
  let E0 : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  have hnn : 0 ≤ ∫ ω, ‖projEstimator (c ω) (B ω) (A ω) E0‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hup := integral_norm_sq_projEstimator_le_lambdaMaxP_mul_norm_sq hc hB hA hp0 hp1 hpc
    hcB hcA hHB hHA E0
  have hE0_sq : ‖E0‖ ^ 2 = 1 := by
    rw [frobenius_norm_sq_eq_sum]
    have hrow : ∀ i : Fin m, (∑ j : Fin n, E0 i j ^ 2) = if i = 0 then 1 else 0 := by
      intro i; by_cases hi : i = 0 <;> simp [E0, hi]
    simp [hrow]
  have h1_pos : (0 : ℝ) < ‖E0‖ ^ 2 := by rw [hE0_sq]; exact zero_lt_one
  exact nonneg_of_mul_nonneg_left (hnn.trans hup) h1_pos

/-- Momentum Variance Reduction (`MVR`) gradient estimator update rule (`\label{eq:est_mvr}`):
`gradXi ξ wNext + (1 - b) • (gPrev - gradXi ξ wPrev)`. -/
def mvrGradUpdate {m n : ℕ} {Ξ : Type*}
    (gradXi : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : ℝ) (gPrev wPrev wNext : Matrix (Fin m) (Fin n) ℝ) (ξ : Ξ) :
    Matrix (Fin m) (Fin n) ℝ :=
  gradXi ξ wNext + (1 - b) • (gPrev - gradXi ξ wPrev)

theorem mvrGradUpdate_def {m n : ℕ} {Ξ : Type*}
    (gradXi : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : ℝ) (gPrev wPrev wNext : Matrix (Fin m) (Fin n) ℝ) (ξ : Ξ) :
    mvrGradUpdate gradXi b gPrev wPrev wNext ξ =
      gradXi ξ wNext + (1 - b) • (gPrev - gradXi ξ wPrev) :=
  rfl

theorem norm_mvrGradUpdate_le {m n : ℕ} {Ξ : Type*}
    {gradXi : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (b : ℝ) (gPrev wPrev wNext : Matrix (Fin m) (Fin n) ℝ) (ξ : Ξ) :
    ‖mvrGradUpdate gradXi b gPrev wPrev wNext ξ‖ ≤
      ‖gradXi ξ wNext‖ + |1 - b| * ‖gPrev - gradXi ξ wPrev‖ := by
  rw [mvrGradUpdate_def]
  have h1 := norm_add_le (gradXi ξ wNext) ((1 - b) • (gPrev - gradXi ξ wPrev))
  have h2 : ‖(1 - b) • (gPrev - gradXi ξ wPrev)‖ = |1 - b| * ‖gPrev - gradXi ξ wPrev‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  linarith

private lemma memLp_comp_of_map_mvr {Ω β E : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} {Y : Ω → β} (hY : Measurable Y) {f : β → E} [NormedAddCommGroup E]
    (hf : MemLp f 2 (P.map Y)) : MemLp (fun ω ↦ f (Y ω)) 2 P :=
  (memLp_map_measure_iff hf.aestronglyMeasurable hY.aemeasurable).mp hf

theorem measurable_mvrGradUpdate {m n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {gradXi : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hgradXi_m : Measurable (Function.uncurry gradXi)) (b : ℝ) :
    Measurable (fun z : (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ×
      Matrix (Fin m) (Fin n) ℝ) × Ξ ↦
      mvrGradUpdate gradXi b z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  let S := (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ×
    Matrix (Fin m) (Fin n) ℝ) × Ξ
  have hg : Measurable (fun z : S ↦ z.1.1) := measurable_fst.comp measurable_fst
  have hwPrev : Measurable (fun z : S ↦ z.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hwNext : Measurable (fun z : S ↦ z.1.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hnext : Measurable (fun z : S ↦ gradXi z.2 z.1.2.2) :=
    hgradXi_m.comp (measurable_snd.prodMk hwNext)
  have hprev : Measurable (fun z : S ↦ gradXi z.2 z.1.2.1) :=
    hgradXi_m.comp (measurable_snd.prodMk hwPrev)
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  have h1 := (Matrix.measurable_apply (i := i) (j := j)).comp hnext
  have h2 := (Matrix.measurable_apply (i := i) (j := j)).comp hg
  have h3 := (Matrix.measurable_apply (i := i) (j := j)).comp hprev
  exact h1.add (measurable_const.mul (h2.sub h3))

private lemma matMemLpTwo_gradXi_comp {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {m n : ℕ} {L σ : ℝ}
    {fXi : Ξ → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradXi : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmoothXi : ∀ x : Ξ, TauCeti.HasLipschitzGrad L (fXi x) (gradXi x))
    (hgradXi_m : Measurable (Function.uncurry gradXi))
    {W : Ω → Matrix (Fin m) (Fin n) ℝ} (hWm : Measurable W) (hW_lp : MatMemLpTwo W P)
    {ξ : Ω → Ξ} (hξ : Measurable ξ)
    (hbv : BoundedVariance (P.map ξ) grad σ gradXi) :
    MatMemLpTwo (fun ω ↦ gradXi (ξ ω) (W ω)) P := by
  rw [matMemLpTwo_iff_memLp_matToEucl]
  have hW_e := matMemLpTwo_iff_memLp_matToEucl.mp hW_lp
  have h0_map : MemLp (fun x ↦ matToEucl m n (gradXi x 0)) 2 (P.map ξ) :=
    matMemLpTwo_iff_memLp_matToEucl.mp (hbv.2 0).1
  have h0_e : MemLp (fun ω ↦ matToEucl m n (gradXi (ξ ω) 0)) 2 P :=
    memLp_comp_of_map_mvr hξ h0_map
  have hdom : MemLp (fun ω ↦ ‖matToEucl m n (gradXi (ξ ω) 0)‖ + L * ‖matToEucl m n (W ω)‖)
      2 P :=
    h0_e.norm.add (hW_e.norm.const_mul L)
  have hm_e : Measurable (fun ω ↦ matToEucl m n (gradXi (ξ ω) (W ω))) :=
    (measurable_matToEucl m n).comp (hgradXi_m.comp (hξ.prodMk hWm))
  refine hdom.mono hm_e.stronglyMeasurable.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
  have hL0 : 0 ≤ L := (hsmoothXi (ξ ω)).nonneg
  rw [norm_matToEucl, Real.norm_of_nonneg (add_nonneg (norm_nonneg _)
    (mul_nonneg hL0 (norm_nonneg _))), norm_matToEucl, norm_matToEucl]
  have hsub : gradXi (ξ ω) (W ω) =
      (gradXi (ξ ω) (W ω) - gradXi (ξ ω) 0) + gradXi (ξ ω) 0 := by abel
  calc
    ‖gradXi (ξ ω) (W ω)‖ = ‖(gradXi (ξ ω) (W ω) - gradXi (ξ ω) 0) + gradXi (ξ ω) 0‖ := by
        rw [← hsub]
    _ ≤ ‖gradXi (ξ ω) (W ω) - gradXi (ξ ω) 0‖ + ‖gradXi (ξ ω) 0‖ := norm_add_le _ _
    _ ≤ L * ‖W ω - 0‖ + ‖gradXi (ξ ω) 0‖ := by
        gcongr; exact (hsmoothXi (ξ ω)).lipschitz (W ω) 0
    _ = ‖gradXi (ξ ω) 0‖ + L * ‖W ω‖ := by rw [sub_zero]; ring

theorem matMemLpTwo_mvrGradUpdate_step {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ω} {m n : ℕ} {L σ : ℝ}
    {fXi : Ξ → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradXi : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmoothXi : ∀ x : Ξ, TauCeti.HasLipschitzGrad L (fXi x) (gradXi x))
    (hgradXi_m : Measurable (Function.uncurry gradXi))
    {gPrev wPrev wNext : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hwPrev_m : Measurable wPrev) (hwNext_m : Measurable wNext)
    (hgPrev : MatMemLpTwo gPrev P) (hwPrev : MatMemLpTwo wPrev P) (hwNext : MatMemLpTwo wNext P)
    {ξ : Ω → Ξ} (hξ : Measurable ξ) (hbv : BoundedVariance (P.map ξ) grad σ gradXi)
    (b : ℝ) {gNext : Ω → Matrix (Fin m) (Fin n) ℝ} (hgNext_m : Measurable gNext)
    (hgNext_eq : ∀ ω, gNext ω = mvrGradUpdate gradXi b (gPrev ω) (wPrev ω) (wNext ω) (ξ ω)) :
    MatMemLpTwo gNext P := by
  rw [matMemLpTwo_iff_memLp_matToEucl]
  have h1 := matMemLpTwo_gradXi_comp hsmoothXi hgradXi_m hwNext_m hwNext hξ hbv
  have h2 := matMemLpTwo_gradXi_comp hsmoothXi hgradXi_m hwPrev_m hwPrev hξ hbv
  have hdiff_lp : MatMemLpTwo (fun ω ↦ gPrev ω - gradXi (ξ ω) (wPrev ω)) P := fun i j ↦
    (hgPrev i j).sub (h2 i j)
  have h1_e := (matMemLpTwo_iff_memLp_matToEucl.mp h1).norm
  have hd_e := (matMemLpTwo_iff_memLp_matToEucl.mp hdiff_lp).norm.const_mul |1 - b|
  have hdom : MemLp (fun ω ↦ ‖matToEucl m n (gradXi (ξ ω) (wNext ω))‖ +
      |1 - b| * ‖matToEucl m n (gPrev ω - gradXi (ξ ω) (wPrev ω))‖) 2 P :=
    h1_e.add hd_e
  have hae : AEStronglyMeasurable (fun ω ↦ matToEucl m n (gNext ω)) P :=
    ((measurable_matToEucl m n).comp hgNext_m).stronglyMeasurable.aestronglyMeasurable
  refine hdom.mono hae (ae_of_all P fun ω ↦ ?_)
  rw [norm_matToEucl, Real.norm_of_nonneg (add_nonneg (norm_nonneg _)
    (mul_nonneg (abs_nonneg _) (norm_nonneg _))), norm_matToEucl, norm_matToEucl, hgNext_eq ω]
  exact norm_mvrGradUpdate_le b (gPrev ω) (wPrev ω) (wNext ω) (ξ ω)

/-- Pointwise expectation bound for one `MVR` gradient estimator update step
(`\label{lem:aux_lem_mvr}`). -/
theorem mvr_est_error_pointwise {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {m n : ℕ} {L σ : ℝ}
    {fXi : Ξ → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradXi : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmoothXi : ∀ x : Ξ, TauCeti.HasLipschitzGrad L (fXi x) (gradXi x))
    (hgradXi_m : Measurable (Function.uncurry gradXi))
    {ξ : Ω → Ξ} (hξ : Measurable ξ)
    (hbv : BoundedVariance (P.map ξ) grad σ gradXi)
    (b : ℝ) (gPrev wPrev wNext : Matrix (Fin m) (Fin n) ℝ) :
    ∫ ω, ‖mvrGradUpdate gradXi b gPrev wPrev wNext (ξ ω) - grad wNext‖ ^ 2 ∂P ≤
      (1 - b) ^ 2 * ‖gPrev - grad wPrev‖ ^ 2 +
        2 * (1 - b) ^ 2 * L ^ 2 * ‖wNext - wPrev‖ ^ 2 + 2 * b ^ 2 * σ ^ 2 := by
  let D : Measure Ξ := P.map ξ
  have hD_prob : IsProbabilityMeasure D :=
    (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).mpr inferInstance
  let φ : Ξ → ℝ := fun x ↦ ‖mvrGradUpdate gradXi b gPrev wPrev wNext x - grad wNext‖ ^ 2
  have hupd_x : Measurable (fun x : Ξ ↦ mvrGradUpdate gradXi b gPrev wPrev wNext x) :=
    (measurable_mvrGradUpdate hgradXi_m b).comp
      ((measurable_const (a := (gPrev, wPrev, wNext))).prodMk measurable_id)
  have hφ_m : Measurable φ := by
    have hcomp : φ = fun x ↦ ‖matToEucl m n
        (mvrGradUpdate gradXi b gPrev wPrev wNext x - grad wNext)‖ ^ 2 := by
      funext x; rw [norm_matToEucl]
    rw [hcomp]
    refine (continuous_norm.pow 2).measurable.comp ((measurable_matToEucl m n).comp ?_)
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    exact ((Matrix.measurable_apply (i := i) (j := j)).comp hupd_x).sub measurable_const
  have hmap_int : ∫ ω, φ (ξ ω) ∂P = ∫ x, φ x ∂D :=
    (integral_map hξ.aemeasurable hφ_m.stronglyMeasurable.aestronglyMeasurable).symm
  change ∫ ω, φ (ξ ω) ∂P ≤ _
  rw [hmap_int]
  have hnext_lp : MatMemLpTwo (fun x ↦ gradXi x wNext) D := (hbv.2 wNext).1
  have hprev_lp : MatMemLpTwo (fun x ↦ gradXi x wPrev) D := (hbv.2 wPrev).1
  have hnext_bar : matIntegral (fun x ↦ gradXi x wNext) D = grad wNext := (hbv.2 wNext).2.1
  have hprev_bar : matIntegral (fun x ↦ gradXi x wPrev) D = grad wPrev := (hbv.2 wPrev).2.1
  have hnext_var : ∫ x, ‖gradXi x wNext - grad wNext‖ ^ 2 ∂D ≤ σ ^ 2 := (hbv.2 wNext).2.2
  let u : Matrix (Fin m) (Fin n) ℝ := (1 - b) • (gPrev - grad wPrev)
  let v₁ : Ξ → Matrix (Fin m) (Fin n) ℝ := fun x ↦ b • (gradXi x wNext - grad wNext)
  let Z : Ξ → Matrix (Fin m) (Fin n) ℝ := fun x ↦ gradXi x wNext - gradXi x wPrev
  let zBar : Matrix (Fin m) (Fin n) ℝ := grad wNext - grad wPrev
  let v₂ : Ξ → Matrix (Fin m) (Fin n) ℝ := fun x ↦ (1 - b) • (Z x - zBar)
  let Y : Ξ → Matrix (Fin m) (Fin n) ℝ := fun x ↦ v₁ x + v₂ x
  have hsplit : ∀ x : Ξ, mvrGradUpdate gradXi b gPrev wPrev wNext x - grad wNext = u + Y x := by
    intro x
    ext i j
    simp only [mvrGradUpdate_def, Y, v₁, v₂, Z, zBar, u, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  have hv1_lp : MatMemLpTwo v₁ D := fun i j ↦
    ((hnext_lp i j).sub (memLp_const _)).const_mul b
  have hZ_lp : MatMemLpTwo Z D := fun i j ↦ (hnext_lp i j).sub (hprev_lp i j)
  have hv2_lp : MatMemLpTwo v₂ D := fun i j ↦
    ((hZ_lp i j).sub (memLp_const _)).const_mul (1 - b)
  have hY_lp : MatMemLpTwo Y D := fun i j ↦ (hv1_lp i j).add (hv2_lp i j)
  have hZ_int : MatIntegrable Z D := hZ_lp.matIntegrable
  have hY_int : MatIntegrable Y D := hY_lp.matIntegrable
  have hZ_bar : matIntegral Z D = zBar := by
    ext i j
    rw [matIntegral_apply]
    have hi : ∫ x, (gradXi x wNext i j - gradXi x wPrev i j) ∂D =
        (∫ x, gradXi x wNext i j ∂D) - ∫ x, gradXi x wPrev i j ∂D :=
      integral_sub ((hnext_lp.matIntegrable) i j) ((hprev_lp.matIntegrable) i j)
    change ∫ x, (gradXi x wNext i j - gradXi x wPrev i j) ∂D = zBar i j
    rw [hi]
    have hn : ∫ x, gradXi x wNext i j ∂D = grad wNext i j := congrFun (congrFun hnext_bar i) j
    have hp : ∫ x, gradXi x wPrev i j ∂D = grad wPrev i j := congrFun (congrFun hprev_bar i) j
    rw [hn, hp]; rfl
  have hY_bar : matIntegral Y D = 0 := by
    ext i j
    rw [matIntegral_apply, Matrix.zero_apply]
    have h1 := hv1_lp.matIntegrable i j
    have h2 := hv2_lp.matIntegrable i j
    have hadd : ∫ x, Y x i j ∂D = (∫ x, v₁ x i j ∂D) + ∫ x, v₂ x i j ∂D := integral_add h1 h2
    have hv1_0 : ∫ x, v₁ x i j ∂D = 0 := by
      change ∫ x, b * (gradXi x wNext i j - grad wNext i j) ∂D = 0
      rw [integral_const_mul, integral_sub (hnext_lp.matIntegrable i j) (integrable_const _),
        integral_const, probReal_univ, one_smul]
      have hn : ∫ x, gradXi x wNext i j ∂D = grad wNext i j := congrFun (congrFun hnext_bar i) j
      rw [hn, sub_self, mul_zero]
    have hv2_0 : ∫ x, v₂ x i j ∂D = 0 := by
      change ∫ x, (1 - b) * (Z x i j - zBar i j) ∂D = 0
      rw [integral_const_mul, integral_sub (hZ_int i j) (integrable_const _),
        integral_const, probReal_univ, one_smul]
      have hz : ∫ x, Z x i j ∂D = zBar i j := congrFun (congrFun hZ_bar i) j
      rw [hz, sub_self, mul_zero]
    rw [hadd, hv1_0, hv2_0, add_zero]
  have hexp : ∀ x : Ξ, φ x = ‖u‖ ^ 2 + 2 * ⟪u, Y x⟫_ℝ + ‖Y x‖ ^ 2 := fun x ↦ by
    dsimp only [φ]
    rw [hsplit x, norm_add_sq_real]
  simp_rw [hexp]
  have hi1 : Integrable (fun _ : Ξ ↦ ‖u‖ ^ 2) D := integrable_const _
  have hi2 : Integrable (fun x : Ξ ↦ 2 * ⟪u, Y x⟫_ℝ) D := by
    have hcomp : (fun x : Ξ ↦ ⟪u, Y x⟫_ℝ) =
        fun x ↦ (innerSL ℝ (matToEucl m n u)) (matToEucl m n (Y x)) :=
      funext fun x ↦ (inner_matToEucl u (Y x)).symm
    have hinn : Integrable (fun x : Ξ ↦ ⟪u, Y x⟫_ℝ) D := by
      rw [hcomp]
      exact (innerSL ℝ (matToEucl m n u)).integrable_comp
        (matIntegrable_iff_integrable_matToEucl.mp hY_int)
    exact hinn.const_mul 2
  have hi3 : Integrable (fun x : Ξ ↦ ‖Y x‖ ^ 2) D := MatMemLpTwo.integrable_norm_sq hY_lp
  have h1 : ∫ x, (‖u‖ ^ 2 + 2 * ⟪u, Y x⟫_ℝ + ‖Y x‖ ^ 2) ∂D =
      (∫ x, (‖u‖ ^ 2 + 2 * ⟪u, Y x⟫_ℝ) ∂D) + ∫ x, ‖Y x‖ ^ 2 ∂D :=
    integral_add (hi1.add hi2) hi3
  have h2 : ∫ x, (‖u‖ ^ 2 + 2 * ⟪u, Y x⟫_ℝ) ∂D =
      (∫ _ : Ξ, ‖u‖ ^ 2 ∂D) + ∫ x, 2 * ⟪u, Y x⟫_ℝ ∂D :=
    integral_add hi1 hi2
  rw [h1, h2, integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_inner_left_matIntegral u hY_int, hY_bar, inner_zero_right, mul_zero, add_zero]
  have hu_sq : ‖u‖ ^ 2 = (1 - b) ^ 2 * ‖gPrev - grad wPrev‖ ^ 2 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hv1_int : Integrable (fun x : Ξ ↦ ‖v₁ x‖ ^ 2) D := MatMemLpTwo.integrable_norm_sq hv1_lp
  have hv2_int : Integrable (fun x : Ξ ↦ ‖v₂ x‖ ^ 2) D := MatMemLpTwo.integrable_norm_sq hv2_lp
  have hY_pt : ∀ x : Ξ, ‖Y x‖ ^ 2 ≤ 2 * ‖v₁ x‖ ^ 2 + 2 * ‖v₂ x‖ ^ 2 := fun x ↦ by
    dsimp only [Y]
    have hadd := norm_add_sq_real (v₁ x) (v₂ x)
    have hsub := norm_sub_sq_real (v₁ x) (v₂ x)
    linarith [sq_nonneg ‖v₁ x - v₂ x‖]
  have hY_int_le : ∫ x, ‖Y x‖ ^ 2 ∂D ≤ 2 * (∫ x, ‖v₁ x‖ ^ 2 ∂D) + 2 * (∫ x, ‖v₂ x‖ ^ 2 ∂D) := by
    have hsum_int : Integrable (fun x : Ξ ↦ 2 * ‖v₁ x‖ ^ 2 + 2 * ‖v₂ x‖ ^ 2) D :=
      (hv1_int.const_mul 2).add (hv2_int.const_mul 2)
    have hm := integral_mono hi3 hsum_int hY_pt
    rw [integral_add (hv1_int.const_mul 2) (hv2_int.const_mul 2), integral_const_mul,
      integral_const_mul] at hm
    exact hm
  have hv1_le : ∫ x, ‖v₁ x‖ ^ 2 ∂D ≤ b ^ 2 * σ ^ 2 := by
    have h_eq : (fun x : Ξ ↦ ‖v₁ x‖ ^ 2) = fun x ↦ b ^ 2 * ‖gradXi x wNext - grad wNext‖ ^ 2 := by
      funext x; dsimp only [v₁]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [h_eq, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hnext_var (sq_nonneg b)
  have hv2_le : ∫ x, ‖v₂ x‖ ^ 2 ∂D ≤ (1 - b) ^ 2 * L ^ 2 * ‖wNext - wPrev‖ ^ 2 := by
    have h_eq : (fun x : Ξ ↦ ‖v₂ x‖ ^ 2) = fun x ↦ (1 - b) ^ 2 * ‖Z x - zBar‖ ^ 2 := by
      funext x; dsimp only [v₂]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [h_eq, integral_const_mul]
    have hZ_var_le : ∫ x, ‖Z x - zBar‖ ^ 2 ∂D ≤ L ^ 2 * ‖wNext - wPrev‖ ^ 2 := by
      have hexpZ : ∀ x : Ξ, ‖Z x - zBar‖ ^ 2 = ‖Z x‖ ^ 2 - 2 * ⟪zBar, Z x⟫_ℝ + ‖zBar‖ ^ 2 :=
        fun x ↦ by
          rw [real_inner_comm]
          exact norm_sub_sq_real (Z x) zBar
      have hZi1 : Integrable (fun x : Ξ ↦ ‖Z x‖ ^ 2) D := MatMemLpTwo.integrable_norm_sq hZ_lp
      have hZi2 : Integrable (fun x : Ξ ↦ 2 * ⟪zBar, Z x⟫_ℝ) D := by
        have hcomp : (fun x : Ξ ↦ ⟪zBar, Z x⟫_ℝ) =
            fun x ↦ (innerSL ℝ (matToEucl m n zBar)) (matToEucl m n (Z x)) :=
          funext fun x ↦ (inner_matToEucl zBar (Z x)).symm
        have hinn : Integrable (fun x : Ξ ↦ ⟪zBar, Z x⟫_ℝ) D := by
          rw [hcomp]
          exact (innerSL ℝ (matToEucl m n zBar)).integrable_comp
            (matIntegrable_iff_integrable_matToEucl.mp hZ_int)
        exact hinn.const_mul 2
      have hZi3 : Integrable (fun _ : Ξ ↦ ‖zBar‖ ^ 2) D := integrable_const _
      have hZ1 : ∫ x, (‖Z x‖ ^ 2 - 2 * ⟪zBar, Z x⟫_ℝ + ‖zBar‖ ^ 2) ∂D =
          (∫ x, (‖Z x‖ ^ 2 - 2 * ⟪zBar, Z x⟫_ℝ) ∂D) + ∫ _ : Ξ, ‖zBar‖ ^ 2 ∂D :=
        integral_add (hZi1.sub hZi2) hZi3
      have hZ2 : ∫ x, (‖Z x‖ ^ 2 - 2 * ⟪zBar, Z x⟫_ℝ) ∂D =
          (∫ x, ‖Z x‖ ^ 2 ∂D) - ∫ x, 2 * ⟪zBar, Z x⟫_ℝ ∂D :=
        integral_sub hZi1 hZi2
      have hZ_id : ∫ x, ‖Z x - zBar‖ ^ 2 ∂D = (∫ x, ‖Z x‖ ^ 2 ∂D) - ‖zBar‖ ^ 2 := by
        simp_rw [hexpZ]
        rw [hZ1, hZ2, integral_const, probReal_univ, one_smul, integral_const_mul,
          integral_inner_left_matIntegral zBar hZ_int, hZ_bar, real_inner_self_eq_norm_sq]
        ring
      have hZ_lip : ∫ x, ‖Z x‖ ^ 2 ∂D ≤ L ^ 2 * ‖wNext - wPrev‖ ^ 2 := by
        have hm := integral_mono hZi1 (integrable_const _) fun x ↦ by
          have hlip := (hsmoothXi x).lipschitz wNext wPrev
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
          rwa [mul_pow] at hsq
        rwa [integral_const, probReal_univ, one_smul] at hm
      linarith [sq_nonneg ‖zBar‖]
    have hmul := mul_le_mul_of_nonneg_left hZ_var_le (sq_nonneg (1 - b))
    linarith
  linarith

/-- Filtered conditional expectation bound for one `MVR` gradient update step. -/
theorem mvr_est_error_condExp_ae_le {Ω Ξ : Type*} {m𝒢 m₀ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (hm𝒢 : m𝒢 ≤ m₀)
    {m n : ℕ} {L σ : ℝ}
    {fXi : Ξ → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradXi : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad)
    (hsmoothXi : ∀ x : Ξ, TauCeti.HasLipschitzGrad L (fXi x) (gradXi x))
    (hgradXi_m : Measurable (Function.uncurry gradXi))
    {gPrev wPrev wNext : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hgPrev_m : Measurable[m𝒢] gPrev) (hwPrev_m : Measurable[m𝒢] wPrev)
    (hwNext_m : Measurable[m𝒢] wNext)
    (hgPrev_lp : MatMemLpTwo gPrev P) (hwPrev_lp : MatMemLpTwo wPrev P)
    (hwNext_lp : MatMemLpTwo wNext P)
    {ξ : Ω → Ξ} (hξ : Measurable ξ)
    (hbv : BoundedVariance (P.map ξ) grad σ gradXi)
    (hind : Indep (MeasurableSpace.comap ξ inferInstance) m𝒢 P) (b : ℝ) :
    P[fun ω ↦ ‖mvrGradUpdate gradXi b (gPrev ω) (wPrev ω) (wNext ω) (ξ ω) -
        grad (wNext ω)‖ ^ 2 | m𝒢] ≤ᵐ[P]
      fun ω ↦ (1 - b) ^ 2 * ‖gPrev ω - grad (wPrev ω)‖ ^ 2 +
        2 * (1 - b) ^ 2 * L ^ 2 * ‖wNext ω - wPrev ω‖ ^ 2 + 2 * b ^ 2 * σ ^ 2 := by
  let X : Ω → Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ×
      Matrix (Fin m) (Fin n) ℝ := fun ω ↦ (gPrev ω, wPrev ω, wNext ω)
  have hX : Measurable[m𝒢] X := hgPrev_m.prodMk (hwPrev_m.prodMk hwNext_m)
  let S := (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ×
    Matrix (Fin m) (Fin n) ℝ) × Ξ
  let φ : S → ℝ := fun z ↦ ‖mvrGradUpdate gradXi b z.1.1 z.1.2.1 z.1.2.2 z.2 - grad z.1.2.2‖ ^ 2
  have hupd_m := measurable_mvrGradUpdate hgradXi_m b
  have hgrad_m := (measurable_of_hasLipschitzGrad hsmooth).2
  have hφ_m : Measurable φ := by
    have hcomp : φ = fun z ↦ ‖matToEucl m n
        (mvrGradUpdate gradXi b z.1.1 z.1.2.1 z.1.2.2 z.2 - grad z.1.2.2)‖ ^ 2 := by
      funext z; rw [norm_matToEucl]
    rw [hcomp]
    have hwNext_z : Measurable (fun z : S ↦ z.1.2.2) :=
      measurable_snd.comp (measurable_snd.comp measurable_fst)
    refine (continuous_norm.pow 2).measurable.comp ((measurable_matToEucl m n).comp ?_)
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    exact ((Matrix.measurable_apply (i := i) (j := j)).comp hupd_m).sub
      ((Matrix.measurable_apply (i := i) (j := j)).comp (hgrad_m.comp hwNext_z))
  let gNext : Ω → Matrix (Fin m) (Fin n) ℝ := fun ω ↦
    mvrGradUpdate gradXi b (gPrev ω) (wPrev ω) (wNext ω) (ξ ω)
  have hgNext_m : Measurable gNext :=
    hupd_m.comp (((hX.mono hm𝒢 le_rfl)).prodMk hξ)
  have hwPrev_m0 : Measurable wPrev := hwPrev_m.mono hm𝒢 le_rfl
  have hwNext_m0 : Measurable wNext := hwNext_m.mono hm𝒢 le_rfl
  have hgNext_lp : MatMemLpTwo gNext P :=
    matMemLpTwo_mvrGradUpdate_step hsmoothXi hgradXi_m hwPrev_m0 hwNext_m0
      hgPrev_lp hwPrev_lp hwNext_lp hξ hbv b hgNext_m (fun _ ↦ rfl)
  have hgradNext_lp : MatMemLpTwo (fun ω ↦ grad (wNext ω)) P := by
    have hgrad_comp := (measurable_of_hasLipschitzGrad hsmooth).2.comp hwNext_m0
    rw [matMemLpTwo_iff_memLp_matToEucl]
    have hw_e := (matMemLpTwo_iff_memLp_matToEucl.mp hwNext_lp).norm.const_mul L
    have hdom : MemLp (fun ω ↦ ‖grad 0‖ + L * ‖matToEucl m n (wNext ω)‖) 2 P :=
      (memLp_const ‖grad 0‖).add hw_e
    have hm_e : Measurable (fun ω ↦ matToEucl m n (grad (wNext ω))) :=
      (measurable_matToEucl m n).comp hgrad_comp
    refine hdom.mono hm_e.stronglyMeasurable.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
    have hL0 := hsmooth.nonneg
    rw [norm_matToEucl, Real.norm_of_nonneg (add_nonneg (norm_nonneg _)
      (mul_nonneg hL0 (norm_nonneg _))), norm_matToEucl]
    have hsub : grad (wNext ω) = (grad (wNext ω) - grad 0) + grad 0 := by abel
    calc
      ‖grad (wNext ω)‖ = ‖(grad (wNext ω) - grad 0) + grad 0‖ := by rw [← hsub]
      _ ≤ ‖grad (wNext ω) - grad 0‖ + ‖grad 0‖ := norm_add_le _ _
      _ ≤ L * ‖wNext ω - 0‖ + ‖grad 0‖ := by gcongr; exact hsmooth.lipschitz (wNext ω) 0
      _ = ‖grad 0‖ + L * ‖wNext ω‖ := by rw [sub_zero]; ring
  have hint : Integrable (fun ω ↦ φ (X ω, ξ ω)) P :=
    MatMemLpTwo.integrable_norm_sq (fun i j ↦ (hgNext_lp i j).sub (hgradNext_lp i j))
  exact condExp_comp_ae_le_of_indep hm𝒢 hX hξ hind hφ_m.stronglyMeasurable hint fun x ↦ by
    have hpt := mvr_est_error_pointwise hsmoothXi hgradXi_m measurable_id
      (by simpa only [Measure.map_id] using hbv) b x.1 x.2.1 x.2.2
    simpa only [id_eq] using hpt

/-- Lemma `\label{lem:aux_lem_mvr}`: unconditional `MVR` gradient estimator error recursion. -/
theorem mvr_est_error_le {Ω Ξ : Type*} {m𝒢 m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (hm𝒢 : m𝒢 ≤ m₀)
    {m n : ℕ} {L σ : ℝ}
    {fXi : Ξ → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradXi : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad)
    (hsmoothXi : ∀ x : Ξ, TauCeti.HasLipschitzGrad L (fXi x) (gradXi x))
    (hgradXi_m : Measurable (Function.uncurry gradXi))
    {gPrev wPrev wNext : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hgPrev_m : Measurable[m𝒢] gPrev) (hwPrev_m : Measurable[m𝒢] wPrev)
    (hwNext_m : Measurable[m𝒢] wNext)
    (hgPrev_lp : MatMemLpTwo gPrev P) (hwPrev_lp : MatMemLpTwo wPrev P)
    (hwNext_lp : MatMemLpTwo wNext P)
    {ξ : Ω → Ξ} (hξ : Measurable ξ)
    (hbv : BoundedVariance (P.map ξ) grad σ gradXi)
    (hind : Indep (MeasurableSpace.comap ξ inferInstance) m𝒢 P) (b : ℝ) :
    ∫ ω, ‖mvrGradUpdate gradXi b (gPrev ω) (wPrev ω) (wNext ω) (ξ ω) -
        grad (wNext ω)‖ ^ 2 ∂P ≤
      (1 - b) ^ 2 * ∫ ω, ‖gPrev ω - grad (wPrev ω)‖ ^ 2 ∂P +
        2 * (1 - b) ^ 2 * L ^ 2 * ∫ ω, ‖wNext ω - wPrev ω‖ ^ 2 ∂P + 2 * b ^ 2 * σ ^ 2 := by
  have hae := mvr_est_error_condExp_ae_le hm𝒢 hsmooth hsmoothXi hgradXi_m hgPrev_m hwPrev_m
    hwNext_m hgPrev_lp hwPrev_lp hwNext_lp hξ hbv hind b
  have hgradPrev_lp : MatMemLpTwo (fun ω ↦ grad (wPrev ω)) P := by
    have hgrad_comp := (measurable_of_hasLipschitzGrad hsmooth).2.comp (hwPrev_m.mono hm𝒢 le_rfl)
    rw [matMemLpTwo_iff_memLp_matToEucl]
    have hw_e := (matMemLpTwo_iff_memLp_matToEucl.mp hwPrev_lp).norm.const_mul L
    have hdom : MemLp (fun ω ↦ ‖grad 0‖ + L * ‖matToEucl m n (wPrev ω)‖) 2 P :=
      (memLp_const ‖grad 0‖).add hw_e
    have hm_e : Measurable (fun ω ↦ matToEucl m n (grad (wPrev ω))) :=
      (measurable_matToEucl m n).comp hgrad_comp
    refine hdom.mono hm_e.stronglyMeasurable.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
    have hL0 := hsmooth.nonneg
    rw [norm_matToEucl, Real.norm_of_nonneg (add_nonneg (norm_nonneg _)
      (mul_nonneg hL0 (norm_nonneg _))), norm_matToEucl]
    have hsub : grad (wPrev ω) = (grad (wPrev ω) - grad 0) + grad 0 := by abel
    calc
      ‖grad (wPrev ω)‖ = ‖(grad (wPrev ω) - grad 0) + grad 0‖ := by rw [← hsub]
      _ ≤ ‖grad (wPrev ω) - grad 0‖ + ‖grad 0‖ := norm_add_le _ _
      _ ≤ L * ‖wPrev ω - 0‖ + ‖grad 0‖ := by gcongr; exact hsmooth.lipschitz (wPrev ω) 0
      _ = ‖grad 0‖ + L * ‖wPrev ω‖ := by rw [sub_zero]; ring
  have hdiffG_sq : Integrable (fun ω ↦ ‖gPrev ω - grad (wPrev ω)‖ ^ 2) P :=
    MatMemLpTwo.integrable_norm_sq (fun i j ↦ (hgPrev_lp i j).sub (hgradPrev_lp i j))
  have hdiffW_sq : Integrable (fun ω ↦ ‖wNext ω - wPrev ω‖ ^ 2) P :=
    MatMemLpTwo.integrable_norm_sq (fun i j ↦ (hwNext_lp i j).sub (hwPrev_lp i j))
  have hi1 : Integrable (fun ω ↦ (1 - b) ^ 2 * ‖gPrev ω - grad (wPrev ω)‖ ^ 2 +
      2 * (1 - b) ^ 2 * L ^ 2 * ‖wNext ω - wPrev ω‖ ^ 2) P :=
    (hdiffG_sq.const_mul ((1 - b) ^ 2)).add (hdiffW_sq.const_mul (2 * (1 - b) ^ 2 * L ^ 2))
  have hrhs_int : Integrable (fun ω ↦ (1 - b) ^ 2 * ‖gPrev ω - grad (wPrev ω)‖ ^ 2 +
      2 * (1 - b) ^ 2 * L ^ 2 * ‖wNext ω - wPrev ω‖ ^ 2 + 2 * b ^ 2 * σ ^ 2) P :=
    hi1.add (integrable_const (2 * b ^ 2 * σ ^ 2))
  have hmono := integral_mono_ae integrable_condExp hrhs_int hae
  rw [integral_condExp hm𝒢, integral_add hi1 (integrable_const _),
    integral_add (hdiffG_sq.const_mul ((1 - b) ^ 2))
      (hdiffW_sq.const_mul (2 * (1 - b) ^ 2 * L ^ 2)),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul] at hmono
  exact hmono

/-- Inductive `L²` stability along `Bernoulli-LoRA-MVR` trajectories. -/
theorem matMemLpTwo_mvr_iter {m n r : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ]
    {mℱ m𝒢 : ℕ → MeasurableSpace Ω} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    (hmℱ_le : ∀ t, mℱ t ≤ m𝒢 t) (hm𝒢 : ∀ t, m𝒢 t ≤ m₀)
    {L σ γ b : ℝ}
    {fXi : Ξ → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradXi : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmoothXi : ∀ x : Ξ, TauCeti.HasLipschitzGrad L (fXi x) (gradXi x))
    (hgradXi_m : Measurable (Function.uncurry gradXi))
    {W G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hWm : ∀ t, Measurable[mℱ t] (W t)) (hGm : ∀ t, Measurable[mℱ t] (G t))
    (hW0_lp : MatMemLpTwo (W 0) P) (hG0_lp : MatMemLpTwo (G 0) P)
    {c : ℕ → Ω → Bool} (hc : ∀ t, Measurable (c t))
    {B : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ} (hB : ∀ t, Measurable (B t))
    {A : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ} (hA : ∀ t, Measurable (A t))
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ t, Measurable (ξ t))
    (hbv : ∀ t, BoundedVariance (P.map (ξ t)) grad σ gradXi)
    (hWstep : ∀ t ω,
      W (t + 1) ω = bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω) (G t ω))
    (hGstep : ∀ t ω, G (t + 1) ω =
      mvrGradUpdate gradXi b (G t ω) (W t ω) (W (t + 1) ω) (ξ t ω)) :
    ∀ t : ℕ, MatMemLpTwo (W t) P ∧ MatMemLpTwo (G t) P := by
  intro t
  induction t with
  | zero => exact ⟨hW0_lp, hG0_lp⟩
  | succ t ih =>
    have hW_next : MatMemLpTwo (W (t + 1)) P := by
      have hfn : W (t + 1) =
          fun ω ↦ bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω) (G t ω) :=
        funext (hWstep t)
      rw [hfn]
      exact matMemLpTwo_bernoulliLoraStep γ ih.1 (hc t) (hB t) (hA t) ih.2
    have hmW_prev : Measurable (W t) := (hWm t).mono ((hmℱ_le t).trans (hm𝒢 t)) le_rfl
    have hmW_next : Measurable (W (t + 1)) := (hWm (t + 1)).mono ((hmℱ_le (t + 1)).trans
      (hm𝒢 (t + 1))) le_rfl
    have hmG_next : Measurable (G (t + 1)) :=
      (hGm (t + 1)).mono ((hmℱ_le (t + 1)).trans (hm𝒢 (t + 1))) le_rfl
    have hG_next : MatMemLpTwo (G (t + 1)) P :=
      matMemLpTwo_mvrGradUpdate_step hsmoothXi hgradXi_m hmW_prev hmW_next
        ih.2 ih.1 hW_next (hξ t) (hbv t) b hmG_next (hGstep t)
    exact ⟨hW_next, hG_next⟩

/-- Smooth non-convex convergence rate for `Bernoulli-LoRA-MVR` (`\label{th:B_LoRA_MVR}`,
Appendix C.3 line 1643 sharper bound with denominator `b * (2 - b) * T`). -/
theorem mvr_non_cvx {m n r : ℕ} [NeZero m] [NeZero n]
    {Ω Ξ : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {mℱ m𝒢 : ℕ → MeasurableSpace Ω} (hmℱ_le : ∀ t, mℱ t ≤ m𝒢 t) (hm𝒢 : ∀ t, m𝒢 t ≤ m₀)
    {L fStar σ γ p b : ℝ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {fXi : Ξ → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradXi : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad)
    (hsmoothXi : ∀ x : Ξ, TauCeti.HasLipschitzGrad L (fXi x) (gradXi x))
    (hgradXi_m : Measurable (Function.uncurry gradXi))
    (hlow : ∀ W, fStar ≤ f W) (hL : 0 < L) (hγ : 0 < γ)
    {W G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hWm : ∀ t, Measurable[mℱ t] (W t)) (hGm : ∀ t, Measurable[mℱ t] (G t))
    (hWsucc_m : ∀ t, Measurable[m𝒢 t] (W (t + 1)))
    (hW0_lp : MatMemLpTwo (W 0) P) (hG0_lp : MatMemLpTwo (G 0) P)
    {c : ℕ → Ω → Bool} (hc : ∀ t, Measurable (c t))
    {B : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ} (hB : ∀ t, Measurable (B t))
    {A : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ} (hA : ∀ t, Measurable (A t))
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : ∀ t, P.map (c t) = bernoulliBoolMeasure p hp0 hp1)
    (hcB : ∀ t, IndepFun (c t) (B t) P) (hcA : ∀ t, IndepFun (c t) (A t) P)
    (hind_sketch : ∀ t, Indep (MeasurableSpace.comap (fun ω ↦ (c t ω, B t ω, A t ω)) inferInstance)
      (mℱ t) P)
    {HbarB : Matrix (Fin m) (Fin m) ℝ} (hHB : HbarB.IsHermitian)
    {HbarA : Matrix (Fin n) (Fin n) ℝ} (hHA : HbarA.IsHermitian)
    (hHB_eq : ∀ t, matIntegral (fun ω ↦ leftProj (B t ω)) P = HbarB)
    (hHA_eq : ∀ t, matIntegral (fun ω ↦ rightProj (A t ω)) P = HbarA)
    (hb0 : 0 < b) (hb1 : b ≤ 1)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ t, Measurable (ξ t))
    (hbv : ∀ t, BoundedVariance (P.map (ξ t)) grad σ gradXi)
    (hind_mvr : ∀ t, Indep (MeasurableSpace.comap (ξ t) inferInstance) (m𝒢 t) P)
    (hWstep : ∀ t ω,
      W (t + 1) ω = bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω) (G t ω))
    (hGstep : ∀ t ω, G (t + 1) ω =
      mvrGradUpdate gradXi b (G t ω) (W t ω) (W (t + 1) ω) (ξ t ω))
    {T : ℕ} (hT : 0 < T) (hlam : 0 < lambdaMinP p HbarB hHB HbarA hHA)
    (hγ_le : γ ≤ 1 / (L * (1 + √(2 * lambdaMaxP p HbarB hHB HbarA hHA * (1 - b) ^ 2 / b)))) :
    ∫ x : ℕ × Ω, ‖grad (W x.1 x.2)‖ ^ 2 ∂((uniformIndexMeasure T).prod P) ≤
      2 * (∫ ω, (f (W 0 ω) - fStar) ∂P) /
          (γ * lambdaMinP p HbarB hHB HbarA hHA * T) +
        (∫ ω, ‖G 0 ω - grad (W 0 ω)‖ ^ 2 ∂P) / (b * (2 - b) * T) *
          (lambdaMaxP p HbarB hHB HbarA hHA / lambdaMinP p HbarB hHB HbarA hHA) +
        (2 * b * σ ^ 2 / (2 - b)) *
          (lambdaMaxP p HbarB hHB HbarA hHA / lambdaMinP p HbarB hHB HbarA hHA) := by
  let lamMin := lambdaMinP p HbarB hHB HbarA hHA
  let lamMax := lambdaMaxP p HbarB hHB HbarA hHA
  have h2b_pos : 0 < 2 - b := by linarith
  have h2b_ge1 : 1 ≤ 2 - b := by linarith
  have hlamMax_nn : 0 ≤ lamMax :=
    lambdaMaxP_nonneg_of_proj_mvr (hc 0) (hB 0) (hA 0) hp0 hp1 (hpc 0) (hcB 0) (hcA 0)
      ((hHB_eq 0).symm ▸ hHB) ((hHA_eq 0).symm ▸ hHA)
      |>.trans_eq (lambdaMaxP_congr_mvr p _ hHB _ hHA (hHB_eq 0) (hHA_eq 0))
  have hWG := matMemLpTwo_mvr_iter hmℱ_le hm𝒢 hsmoothXi hgradXi_m hWm hGm hW0_lp hG0_lp
    hc hB hA hξ hbv hWstep hGstep
  let Φ : ℕ → ℝ := fun t ↦ (∫ ω, (f (W t ω) - fStar) ∂P) +
    (γ * lamMax / (2 * b * (2 - b))) * ∫ ω, ‖G t ω - grad (W t ω)‖ ^ 2 ∂P
  have hcoeff_sq : 0 ≤ 1 / (2 * γ) - L / 2 -
      ((1 - b) ^ 2 * lamMax / (b * (2 - b))) * γ * L ^ 2 := by
    have hC0 : 0 ≤ (1 - b) ^ 2 * lamMax / (b * (2 - b)) :=
      div_nonneg (mul_nonneg (sq_nonneg _) hlamMax_nn) (mul_pos hb0 h2b_pos).le
    have hrad_le : 2 * ((1 - b) ^ 2 * lamMax / (b * (2 - b))) ≤
        2 * lamMax * (1 - b) ^ 2 / b := by
      have halg1 : 2 * ((1 - b) ^ 2 * lamMax / (b * (2 - b))) =
          (2 * lamMax * (1 - b) ^ 2) * (b * (2 - b))⁻¹ := by ring
      have halg2 : 2 * lamMax * (1 - b) ^ 2 / b = (2 * lamMax * (1 - b) ^ 2) * b⁻¹ := by ring
      rw [halg1, halg2]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ hb0 ?_) (by positivity)
      calc
        b = b * 1 := (mul_one b).symm
        _ ≤ b * (2 - b) := mul_le_mul_of_nonneg_left h2b_ge1 hb0.le
    have hden_le : L * (1 + √(2 * ((1 - b) ^ 2 * lamMax / (b * (2 - b))))) ≤
        L * (1 + √(2 * lamMax * (1 - b) ^ 2 / b)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (Real.sqrt_le_sqrt hrad_le) 1) hL.le
    have hden_pos : 0 < L * (1 + √(2 * ((1 - b) ^ 2 * lamMax / (b * (2 - b))))) := by
      positivity
    exact step_lyapunov_coeff_nonneg_mvr hγ hL hC0
      (hγ_le.trans (one_div_le_one_div_of_le hden_pos hden_le))
  have hstep_lyap : ∀ t : ℕ,
      (γ * lamMin / 2) * ∫ ω, ‖grad (W t ω)‖ ^ 2 ∂P ≤
        Φ t - Φ (t + 1) + γ * lamMax * b * σ ^ 2 / (2 - b) := fun t ↦ by
    have hHBt : (matIntegral (fun ω ↦ leftProj (B t ω)) P).IsHermitian :=
      (hHB_eq t).symm ▸ hHB
    have hHAt : (matIntegral (fun ω ↦ rightProj (A t ω)) P).IsHermitian :=
      (hHA_eq t).symm ▸ hHA
    have hdesc := integral_bernoulliLora_descent_le ((hmℱ_le t).trans (hm𝒢 t)) hsmooth hlow hγ
      (hWm t) (hGm t) (hWG t).1 (hWG t).2 (hc t) (hB t) (hA t) hp0 hp1 (hpc t)
      (hcB t) (hcA t) (hind_sketch t) hHBt hHAt
    have hWfn_int :
        (∫ ω, (f (W (t + 1) ω) - fStar) ∂P) =
          ∫ ω, (f (bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω) (G t ω)) - fStar) ∂P :=
      integral_congr_ae (ae_of_all P fun ω ↦ by dsimp only; rw [hWstep t ω])
    have hWdiff_int :
        (∫ ω, ‖W (t + 1) ω - W t ω‖ ^ 2 ∂P) =
          ∫ ω, ‖bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω) (G t ω) - W t ω‖ ^ 2 ∂P :=
      integral_congr_ae (ae_of_all P fun ω ↦ by dsimp only; rw [hWstep t ω])
    have hmin_eq : lambdaMinP p (matIntegral (fun ω ↦ leftProj (B t ω)) P) hHBt
        (matIntegral (fun ω ↦ rightProj (A t ω)) P) hHAt = lamMin :=
      lambdaMinP_congr_mvr p hHBt hHB hHAt hHA (hHB_eq t) (hHA_eq t)
    have hmax_eq : lambdaMaxP p (matIntegral (fun ω ↦ leftProj (B t ω)) P) hHBt
        (matIntegral (fun ω ↦ rightProj (A t ω)) P) hHAt = lamMax :=
      lambdaMaxP_congr_mvr p hHBt hHB hHAt hHA (hHB_eq t) (hHA_eq t)
    rw [← hWfn_int, ← hWdiff_int, hmin_eq, hmax_eq] at hdesc
    have herr := mvr_est_error_le (hm𝒢 t) hsmooth hsmoothXi hgradXi_m
      ((hGm t).mono (hmℱ_le t) le_rfl) ((hWm t).mono (hmℱ_le t) le_rfl) (hWsucc_m t)
      (hWG t).2 (hWG t).1 (hWG (t + 1)).1 (hξ t) (hbv t) (hind_mvr t) b
    have hGfn_int :
        (∫ ω, ‖G (t + 1) ω - grad (W (t + 1) ω)‖ ^ 2 ∂P) =
          ∫ ω, ‖mvrGradUpdate gradXi b (G t ω) (W t ω) (W (t + 1) ω) (ξ t ω) -
            grad (W (t + 1) ω)‖ ^ 2 ∂P :=
      integral_congr_ae (ae_of_all P fun ω ↦ by dsimp only; rw [hGstep t ω])
    rw [← hGfn_int] at herr
    have hc_mul_nn : 0 ≤ γ * lamMax / (2 * b * (2 - b)) :=
      div_nonneg (mul_nonneg hγ.le hlamMax_nn) (by positivity)
    have herr_mul := mul_le_mul_of_nonneg_left herr hc_mul_nn
    have hG_comb : γ * lamMax / 2 + γ * lamMax / (2 * b * (2 - b)) * (1 - b) ^ 2 =
        γ * lamMax / (2 * b * (2 - b)) := by
      field_simp [hb0.ne', h2b_pos.ne']; ring
    have hW_comb : γ * lamMax / (2 * b * (2 - b)) * (2 * (1 - b) ^ 2 * L ^ 2) =
        ((1 - b) ^ 2 * lamMax / (b * (2 - b))) * γ * L ^ 2 := by
      field_simp [hb0.ne', h2b_pos.ne']
    have hS_comb : γ * lamMax / (2 * b * (2 - b)) * (2 * b ^ 2 * σ ^ 2) =
        γ * lamMax * b * σ ^ 2 / (2 - b) := by
      field_simp [hb0.ne', h2b_pos.ne']
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, hW_comb, hS_comb] at herr_mul
    have hW_nn : 0 ≤ ∫ ω, ‖W (t + 1) ω - W t ω‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hdrop := mul_nonneg hcoeff_sq hW_nn
    dsimp only [Φ] at *
    have hG_add : γ * lamMax / 2 * ∫ ω, ‖G t ω - grad (W t ω)‖ ^ 2 ∂P +
        γ * lamMax / (2 * b * (2 - b)) * (1 - b) ^ 2 *
          ∫ ω, ‖G t ω - grad (W t ω)‖ ^ 2 ∂P =
        γ * lamMax / (2 * b * (2 - b)) * ∫ ω, ‖G t ω - grad (W t ω)‖ ^ 2 ∂P := by
      rw [← add_mul, hG_comb]
    have hW_sub : -((1 / (2 * γ) - L / 2) * ∫ ω, ‖W (t + 1) ω - W t ω‖ ^ 2 ∂P) +
        ((1 - b) ^ 2 * lamMax / (b * (2 - b)) * γ * L ^ 2) *
          ∫ ω, ‖W (t + 1) ω - W t ω‖ ^ 2 ∂P =
        -((1 / (2 * γ) - L / 2 - (1 - b) ^ 2 * lamMax / (b * (2 - b)) * γ * L ^ 2) *
          ∫ ω, ‖W (t + 1) ω - W t ω‖ ^ 2 ∂P) := by
      ring
    linarith
  have htel_all : ∀ M : ℕ, (γ * lamMin / 2) * ∑ t ∈ Finset.range M, ∫ ω, ‖grad (W t ω)‖ ^ 2 ∂P ≤
      Φ 0 - Φ M + (M : ℝ) * (γ * lamMax * b * σ ^ 2 / (2 - b)) := fun M ↦ by
    induction M with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, mul_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith [ih, hstep_lyap K]
  have htel := htel_all T
  have hΦT_nn : 0 ≤ Φ T := by
    refine add_nonneg (integral_nonneg fun ω ↦ sub_nonneg.mpr (hlow (W T ω)))
      (mul_nonneg (div_nonneg (mul_nonneg hγ.le hlamMax_nn) (by positivity))
        (integral_nonneg fun _ ↦ sq_nonneg _))
  have hsum_le : (γ * lamMin / 2) * ∑ t ∈ Finset.range T, ∫ ω, ‖grad (W t ω)‖ ^ 2 ∂P ≤
      Φ 0 + (T : ℝ) * (γ * lamMax * b * σ ^ 2 / (2 - b)) := by
    linarith
  have hgrad_m : ∀ t : ℕ, Measurable (fun ω ↦ ‖grad (W t ω)‖ ^ 2) := fun t ↦ by
    have hcomp : (fun ω ↦ ‖grad (W t ω)‖ ^ 2) = fun ω ↦ ‖matToEucl m n (grad (W t ω))‖ ^ 2 := by
      funext ω; rw [norm_matToEucl]
    rw [hcomp]
    exact (continuous_norm.pow 2).measurable.comp ((measurable_matToEucl m n).comp
      ((measurable_of_hasLipschitzGrad hsmooth).2.comp
        ((hWm t).mono ((hmℱ_le t).trans (hm𝒢 t)) le_rfl)))
  have hgrad_int : ∀ t : ℕ, Integrable (fun ω ↦ ‖grad (W t ω)‖ ^ 2) P := fun t ↦
    (integrable_sub_of_hasLipschitzGrad hsmooth hlow (hWG t).1).2.integrable_norm_sq
  rw [integral_prod_uniformIndexMeasure T hgrad_m hgrad_int]
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hden : 0 < γ * lamMin * T := by positivity
  have halg1 : ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖grad (W t ω)‖ ^ 2 ∂P) *
        (γ * lamMin * T) =
      2 * ((γ * lamMin / 2) * ∑ t ∈ Finset.range T, ∫ ω, ‖grad (W t ω)‖ ^ 2 ∂P) := by
    field_simp [hTpos.ne']
  have havg_le : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖grad (W t ω)‖ ^ 2 ∂P ≤
      2 * (Φ 0 + (T : ℝ) * (γ * lamMax * b * σ ^ 2 / (2 - b))) / (γ * lamMin * T) := by
    rw [le_div_iff₀ hden]
    linarith
  have hsplit : 2 * (Φ 0 + (T : ℝ) * (γ * lamMax * b * σ ^ 2 / (2 - b))) / (γ * lamMin * T) =
      2 * (∫ ω, (f (W 0 ω) - fStar) ∂P) / (γ * lamMin * T) +
        (∫ ω, ‖G 0 ω - grad (W 0 ω)‖ ^ 2 ∂P) / (b * (2 - b) * T) * (lamMax / lamMin) +
        (2 * b * σ ^ 2 / (2 - b)) * (lamMax / lamMin) := by
    dsimp only [Φ]
    field_simp [hγ.ne', hlam.ne', hTpos.ne', hb0.ne', h2b_pos.ne']
  linarith

/-- Smooth non-convex convergence rate for `Bernoulli-LoRA-MVR` matching Main Theorem
`\label{th:B_LoRA_MVR}` (line 416, denominator `b * T`). -/
theorem mvr_non_cvx_main {m n r : ℕ} [NeZero m] [NeZero n]
    {Ω Ξ : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {mℱ m𝒢 : ℕ → MeasurableSpace Ω} (hmℱ_le : ∀ t, mℱ t ≤ m𝒢 t) (hm𝒢 : ∀ t, m𝒢 t ≤ m₀)
    {L fStar σ γ p b : ℝ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {fXi : Ξ → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradXi : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad)
    (hsmoothXi : ∀ x : Ξ, TauCeti.HasLipschitzGrad L (fXi x) (gradXi x))
    (hgradXi_m : Measurable (Function.uncurry gradXi))
    (hlow : ∀ W, fStar ≤ f W) (hL : 0 < L) (hγ : 0 < γ)
    {W G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hWm : ∀ t, Measurable[mℱ t] (W t)) (hGm : ∀ t, Measurable[mℱ t] (G t))
    (hWsucc_m : ∀ t, Measurable[m𝒢 t] (W (t + 1)))
    (hW0_lp : MatMemLpTwo (W 0) P) (hG0_lp : MatMemLpTwo (G 0) P)
    {c : ℕ → Ω → Bool} (hc : ∀ t, Measurable (c t))
    {B : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ} (hB : ∀ t, Measurable (B t))
    {A : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ} (hA : ∀ t, Measurable (A t))
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : ∀ t, P.map (c t) = bernoulliBoolMeasure p hp0 hp1)
    (hcB : ∀ t, IndepFun (c t) (B t) P) (hcA : ∀ t, IndepFun (c t) (A t) P)
    (hind_sketch : ∀ t, Indep (MeasurableSpace.comap (fun ω ↦ (c t ω, B t ω, A t ω)) inferInstance)
      (mℱ t) P)
    {HbarB : Matrix (Fin m) (Fin m) ℝ} (hHB : HbarB.IsHermitian)
    {HbarA : Matrix (Fin n) (Fin n) ℝ} (hHA : HbarA.IsHermitian)
    (hHB_eq : ∀ t, matIntegral (fun ω ↦ leftProj (B t ω)) P = HbarB)
    (hHA_eq : ∀ t, matIntegral (fun ω ↦ rightProj (A t ω)) P = HbarA)
    (hb0 : 0 < b) (hb1 : b ≤ 1)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ t, Measurable (ξ t))
    (hbv : ∀ t, BoundedVariance (P.map (ξ t)) grad σ gradXi)
    (hind_mvr : ∀ t, Indep (MeasurableSpace.comap (ξ t) inferInstance) (m𝒢 t) P)
    (hWstep : ∀ t ω,
      W (t + 1) ω = bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω) (G t ω))
    (hGstep : ∀ t ω, G (t + 1) ω =
      mvrGradUpdate gradXi b (G t ω) (W t ω) (W (t + 1) ω) (ξ t ω))
    {T : ℕ} (hT : 0 < T) (hlam : 0 < lambdaMinP p HbarB hHB HbarA hHA)
    (hγ_le : γ ≤ 1 / (L * (1 + √(2 * lambdaMaxP p HbarB hHB HbarA hHA * (1 - b) ^ 2 / b)))) :
    ∫ x : ℕ × Ω, ‖grad (W x.1 x.2)‖ ^ 2 ∂((uniformIndexMeasure T).prod P) ≤
      2 * (∫ ω, (f (W 0 ω) - fStar) ∂P) /
          (γ * lambdaMinP p HbarB hHB HbarA hHA * T) +
        ((∫ ω, ‖G 0 ω - grad (W 0 ω)‖ ^ 2 ∂P) / (b * T) + 2 * b * σ ^ 2 / (2 - b)) *
          (lambdaMaxP p HbarB hHB HbarA hHA / lambdaMinP p HbarB hHB HbarA hHA) := by
  have hmain := mvr_non_cvx hmℱ_le hm𝒢 hsmooth hsmoothXi hgradXi_m hlow hL hγ hWm hGm hWsucc_m
    hW0_lp hG0_lp hc hB hA hp0 hp1 hpc hcB hcA hind_sketch hHB hHA hHB_eq hHA_eq hb0 hb1
    hξ hbv hind_mvr hWstep hGstep hT hlam hγ_le
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h2b_ge1 : 1 ≤ 2 - b := by linarith
  have hG_nn : 0 ≤ ∫ ω, ‖G 0 ω - grad (W 0 ω)‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hlamMax_nn : 0 ≤ lambdaMaxP p HbarB hHB HbarA hHA :=
    lambdaMaxP_nonneg_of_proj_mvr (hc 0) (hB 0) (hA 0) hp0 hp1 (hpc 0) (hcB 0) (hcA 0)
      ((hHB_eq 0).symm ▸ hHB) ((hHA_eq 0).symm ▸ hHA)
      |>.trans_eq (lambdaMaxP_congr_mvr p _ hHB _ hHA (hHB_eq 0) (hHA_eq 0))
  have hdiv_le :
      (∫ ω, ‖G 0 ω - grad (W 0 ω)‖ ^ 2 ∂P) / (b * (2 - b) * T) ≤
        (∫ ω, ‖G 0 ω - grad (W 0 ω)‖ ^ 2 ∂P) / (b * T) := by
    have hden_le : b * T ≤ b * (2 - b) * T := by
      calc
        b * T = b * 1 * T := by ring
        _ ≤ b * (2 - b) * T :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2b_ge1 hb0.le) hTpos.le
    exact div_le_div_of_nonneg_left hG_nn (mul_pos hb0 hTpos) hden_le
  have hmul_le := mul_le_mul_of_nonneg_right hdiv_le (div_nonneg hlamMax_nn hlam.le)
  linarith

end BernoulliLoraMVR

end Papers.arxiv_2508_03820
