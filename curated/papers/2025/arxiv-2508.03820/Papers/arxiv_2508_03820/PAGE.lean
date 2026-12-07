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

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Bernoulli-LoRA-PAGE: Probabilistic Gradient Estimator Variance Reduction

Formalizes Section 7 and Appendix C.4 (`\label{apx:B-LoRA-PAGE}`) of
`arXiv_p-lora.tex` (`arXiv:2508.03820v1`):

- **Finite-sum objective & gradient (`finiteSumObj`, `finiteSumGrad`)**: average of `N` `L`-smooth
  matrix functions and `L`-smoothness preservation via `hasLipschitzGrad_finset_avg`.
- **PAGE estimator error recursion (`\label{lem:aux_lem_page}`)**: conditional expectation bound
  (`page_est_error_le`) and inductive `L²` stability (`matMemLpTwo_page_iter`).
- **Smooth non-convex convergence (`\label{th:B_LoRA_PAGE}`)**: Lyapunov descent
  `Φ_t = f(W^t) - f^* + (γ λ_max^p / (2q)) ‖G^t - ∇f(W^t)‖^2`, establishing the repaired bound
  `2 Δ^0 / (γ λ_min^p T) + (𝔊^0 / (q T)) * (λ_max^p / λ_min^p)` (`page_non_cvx`), which matches
  Main Theorem `\label{th:B_LoRA_PAGE}` (line 426) and Table 1 (line 152) and repairs the factor
  `q` typo in Appendix C.4 (line 1788).
- **Polyak–Łojasiewicz linear convergence (`\label{th:B-LORA-PAGE-PL}`)**: Lyapunov contraction
  with `Φ_t = f(W^t) - f^* + (γ λ_max^p / q) ‖G^t - ∇f(W^t)‖^2` (`page_pl`).

## Source correspondence

Corresponds to Lemma `\label{lem:aux_lem_page}`, Theorem `\label{th:B_LoRA_PAGE}`, and
Theorem `\label{th:B-LORA-PAGE-PL}` (`arXiv_p-lora.tex`,
lines 422–429 and 1723–1851).

## Formalization notes

Appendix C.4 (line 1788) prints `q * 𝔊^0 / T * (λ_max^p / λ_min^p)` in place of
`𝔊^0 / (q * T) * (λ_max^p / λ_min^p)`. See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2508_03820

section FiniteSumHelpers

open scoped Matrix.Norms.Frobenius

/-- Finite-sum objective `(N : ℝ)⁻¹ * ∑ i : Fin N, fLoc i W` (`\label{eq:problem-finite-sum}`). -/
def finiteSumObj {m n N : ℕ} (fLoc : Fin N → Matrix (Fin m) (Fin n) ℝ → ℝ)
    (W : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, fLoc i W

theorem finiteSumObj_def {m n N : ℕ} (fLoc : Fin N → Matrix (Fin m) (Fin n) ℝ → ℝ)
    (W : Matrix (Fin m) (Fin n) ℝ) :
    finiteSumObj fLoc W = (N : ℝ)⁻¹ * ∑ i : Fin N, fLoc i W :=
  rfl

/-- Finite-sum gradient `(N : ℝ)⁻¹ • ∑ i : Fin N, gradLoc i W`. -/
def finiteSumGrad {m n N : ℕ}
    (gradLoc : Fin N → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, gradLoc i W

theorem finiteSumGrad_def {m n N : ℕ}
    (gradLoc : Fin N → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin m) (Fin n) ℝ) :
    finiteSumGrad gradLoc W = (N : ℝ)⁻¹ • ∑ i : Fin N, gradLoc i W :=
  rfl

private lemma hasLipschitzGrad_congr_grad_fin {m n : ℕ} {L : ℝ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g₁ g₂ : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (h : TauCeti.HasLipschitzGrad L f g₁) (heq : ∀ W V, ⟪g₁ W, V⟫_ℝ = ⟪g₂ W, V⟫_ℝ) :
    TauCeti.HasLipschitzGrad L f g₂ :=
  (funext fun W ↦ ext_inner_right ℝ fun V ↦ heq W V) ▸ h

/-- Average of `N` `L`-smooth matrix functions is `L`-smooth with gradient `finiteSumGrad`. -/
theorem hasLipschitzGrad_finiteSum {m n N : ℕ} [NeZero N] {L : ℝ}
    {fLoc : Fin N → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Fin N → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (fLoc i) (gradLoc i)) :
    TauCeti.HasLipschitzGrad L (finiteSumObj fLoc) (finiteSumGrad gradLoc) :=
  hasLipschitzGrad_congr_grad_fin (hasLipschitzGrad_finset_avg hsmooth) fun W V ↦ by
    rw [real_inner_smul_left, finiteSumGrad_def, Matrix.frobenius_inner_smul_left, conj_trivial]

end FiniteSumHelpers

section BernoulliLoraPAGE

open scoped Matrix.Norms.Frobenius

private lemma one_sub_mul_sub_quad_nonneg {x K : ℝ} (hx : 0 ≤ x) (hK : 0 ≤ K)
    (h : x * (1 + √K) ≤ 1) : 0 ≤ 1 - x - K * x ^ 2 := by
  have hsq : K * x ^ 2 = (√K * x) * (√K * x) := by
    calc
      K * x ^ 2 = (√K * √K) * x ^ 2 := by rw [Real.mul_self_sqrt hK]
      _ = (√K * x) * (√K * x) := by ring
  have hs1 : √K * x ≤ 1 := by nlinarith [Real.sqrt_nonneg K]
  have hmul : (√K * x) * (√K * x) ≤ 1 * (√K * x) :=
    mul_le_mul_of_nonneg_right hs1 (mul_nonneg (Real.sqrt_nonneg K) hx)
  linarith

private lemma step_lyapunov_coeff_nonneg {γ L C : ℝ} (hγ : 0 < γ) (hL : 0 < L) (hC : 0 ≤ C)
    (hγ_le : γ ≤ 1 / (L * (1 + √(2 * C)))) :
    0 ≤ 1 / (2 * γ) - L / 2 - C * γ * L ^ 2 := by
  have hden : 0 < L * (1 + √(2 * C)) := mul_pos hL (by positivity)
  have hx : γ * L * (1 + √(2 * C)) ≤ 1 := by
    have h1 := (le_div_iff₀ hden).mp hγ_le
    linarith
  have h0 := one_sub_mul_sub_quad_nonneg (mul_nonneg hγ.le hL.le) (by positivity : 0 ≤ 2 * C) hx
  have halg : 1 / (2 * γ) - L / 2 - C * γ * L ^ 2 =
      (1 - γ * L - 2 * C * (γ * L) ^ 2) / (2 * γ) := by
    field_simp [hγ.ne']
  rw [halg]
  exact div_nonneg h0 (by positivity)

private lemma matMinEig_congr {d : ℕ} [NeZero d] {H₁ H₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (heq : H₁ = H₂) :
    matMinEig H₁ h₁ = matMinEig H₂ h₂ := by
  subst heq; rfl

private lemma matMaxEig_congr {d : ℕ} [NeZero d] {H₁ H₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (heq : H₁ = H₂) :
    matMaxEig H₁ h₁ = matMaxEig H₂ h₂ := by
  subst heq; rfl

private lemma lambdaMinP_congr {m n : ℕ} [NeZero m] [NeZero n] (p : ℝ)
    {HB₁ HB₂ : Matrix (Fin m) (Fin m) ℝ} (hB₁ : HB₁.IsHermitian) (hB₂ : HB₂.IsHermitian)
    {HA₁ HA₂ : Matrix (Fin n) (Fin n) ℝ} (hA₁ : HA₁.IsHermitian) (hA₂ : HA₂.IsHermitian)
    (heqB : HB₁ = HB₂) (heqA : HA₁ = HA₂) :
    lambdaMinP p HB₁ hB₁ HA₁ hA₁ = lambdaMinP p HB₂ hB₂ HA₂ hA₂ := by
  rw [lambdaMinP_def, lambdaMinP_def, matMinEig_congr hB₁ hB₂ heqB,
    matMinEig_congr hA₁ hA₂ heqA]

private lemma lambdaMaxP_congr {m n : ℕ} [NeZero m] [NeZero n] (p : ℝ)
    {HB₁ HB₂ : Matrix (Fin m) (Fin m) ℝ} (hB₁ : HB₁.IsHermitian) (hB₂ : HB₂.IsHermitian)
    {HA₁ HA₂ : Matrix (Fin n) (Fin n) ℝ} (hA₁ : HA₁.IsHermitian) (hA₂ : HA₂.IsHermitian)
    (heqB : HB₁ = HB₂) (heqA : HA₁ = HA₂) :
    lambdaMaxP p HB₁ hB₁ HA₁ hA₁ = lambdaMaxP p HB₂ hB₂ HA₂ hA₂ := by
  rw [lambdaMaxP_def, lambdaMaxP_def, matMaxEig_congr hB₁ hB₂ heqB,
    matMaxEig_congr hA₁ hA₂ heqA]

private lemma lambdaMaxP_nonneg_of_proj {m n r : ℕ} [NeZero m] [NeZero n]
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

private lemma memLp_two_gradLoc_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m n : ℕ} {L : ℝ}
    {fLoc : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L fLoc gradLoc)
    {W : Ω → Matrix (Fin m) (Fin n) ℝ} (hW : MatMemLpTwo W P) :
    MatMemLpTwo (fun ω ↦ gradLoc (W ω)) P := by
  rw [matMemLpTwo_iff_memLp_matToEucl]
  let gE : EuclideanSpace ℝ (Fin m × Fin n) → EuclideanSpace ℝ (Fin m × Fin n) :=
    matToEucl m n ∘ gradLoc ∘ (matToEucl m n).symm
  let wE : Ω → EuclideanSpace ℝ (Fin m × Fin n) := fun ω ↦ matToEucl m n (W ω)
  have hwE : MemLp wE 2 P := matMemLpTwo_iff_memLp_matToEucl.mp hW
  have hgE_cont : Continuous gE := by
    refine Metric.continuous_iff.mpr fun x ε hε ↦ ?_
    refine ⟨ε / (L + 1), div_pos hε (by linarith [hsmooth.nonneg]), fun y hy ↦ ?_⟩
    rw [dist_eq_norm]
    dsimp only [gE, Function.comp_apply]
    rw [← map_sub, norm_matToEucl]
    have hlip := hsmooth.lipschitz ((matToEucl m n).symm y) ((matToEucl m n).symm x)
    have hxy : ‖(matToEucl m n).symm y - (matToEucl m n).symm x‖ = ‖y - x‖ := by
      rw [← norm_matToEucl, map_sub, (matToEucl m n).apply_symm_apply,
        (matToEucl m n).apply_symm_apply]
    rw [hxy] at hlip
    have hL1 : 0 < L + 1 := by linarith [hsmooth.nonneg]
    calc
      ‖gradLoc ((matToEucl m n).symm y) - gradLoc ((matToEucl m n).symm x)‖
          ≤ L * ‖y - x‖ := hlip
      _ ≤ (L + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy hL1
      _ = ε := mul_div_cancel₀ _ hL1.ne'
  have hcomp : (fun ω ↦ matToEucl m n (gradLoc (W ω))) = fun ω ↦ gE (wE ω) := by
    funext ω; simp [gE, wE]
  rw [hcomp]
  have hg_meas : AEStronglyMeasurable (fun ω ↦ gE (wE ω)) P :=
    hgE_cont.comp_aestronglyMeasurable hwE.aestronglyMeasurable
  have hdom : MemLp (fun ω ↦ ‖gradLoc 0‖ + L * ‖wE ω‖) 2 P :=
    (memLp_const ‖gradLoc 0‖).add (hwE.norm.const_mul L)
  refine hdom.mono hg_meas (ae_of_all P fun ω ↦ ?_)
  have hng : ‖gE (wE ω)‖ = ‖gradLoc (W ω)‖ := by simp [gE, wE, norm_matToEucl]
  have hL0 : 0 ≤ L := hsmooth.nonneg
  rw [hng, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hL0 (norm_nonneg _)))]
  calc
    ‖gradLoc (W ω)‖ = ‖(gradLoc (W ω) - gradLoc 0) + gradLoc 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖gradLoc (W ω) - gradLoc 0‖ + ‖gradLoc 0‖ := norm_add_le _ _
    _ ≤ L * ‖W ω - 0‖ + ‖gradLoc 0‖ := by gcongr; exact hsmooth.lipschitz (W ω) 0
    _ = ‖gradLoc 0‖ + L * ‖wE ω‖ := by rw [sub_zero, ← norm_matToEucl]; ring

/-- Uniform counting-normalized measure on `Fin N` (probability measure when `[NeZero N]`). -/
def uniformFinMeasure (N : ℕ) : Measure (Fin N) :=
  (N : ℝ≥0∞)⁻¹ • Measure.count

theorem uniformFinMeasure_def (N : ℕ) :
    uniformFinMeasure N = (N : ℝ≥0∞)⁻¹ • Measure.count :=
  rfl

/-- Probability measure instance for `uniformFinMeasure N` when `[NeZero N]`. -/
instance isProbabilityMeasure_uniformFinMeasure (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (uniformFinMeasure N) := by
  refine ⟨?_⟩
  have hcast : ((N : ℕ∞) : ℝ≥0∞) = (N : ℝ≥0∞) := by simp
  rw [uniformFinMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, hcast,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N)) (ENNReal.natCast_ne_top N)]

theorem integrable_uniformFinMeasure {N : ℕ} [NeZero N] {E : Type*} [NormedAddCommGroup E]
    (v : Fin N → E) : Integrable v (uniformFinMeasure N) :=
  Integrable.of_finite

theorem integral_uniformFinMeasure {N : ℕ} [NeZero N] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (v : Fin N → E) :
    ∫ i : Fin N, v i ∂(uniformFinMeasure N) = (N : ℝ)⁻¹ • ∑ i : Fin N, v i := by
  rw [integral_fintype (integrable_uniformFinMeasure v), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hr : (uniformFinMeasure N).real {i} = (N : ℝ)⁻¹ := by
    rw [measureReal_def, uniformFinMeasure_def, smul_apply, smul_eq_mul,
      Measure.count_singleton, mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [hr]

theorem integral_uniformFinMeasure_real {N : ℕ} [NeZero N] (g : Fin N → ℝ) :
    ∫ i : Fin N, g i ∂(uniformFinMeasure N) = (N : ℝ)⁻¹ * ∑ i : Fin N, g i := by
  simpa only [smul_eq_mul] using integral_uniformFinMeasure g

/-- Finite-sum variance-reduction bound in any real inner product space:
`∑ i : Fin N, ‖v i - (N : ℝ)⁻¹ • ∑ j : Fin N, v j‖ ^ 2 ≤ ∑ i : Fin N, ‖v i‖ ^ 2`. -/
theorem fin_avg_centered_norm_sq_le {N : ℕ} [NeZero N] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : Fin N → E) :
    ∑ i : Fin N, ‖v i - (N : ℝ)⁻¹ • ∑ j : Fin N, v j‖ ^ 2 ≤ ∑ i : Fin N, ‖v i‖ ^ 2 := by
  let vBar : E := (N : ℝ)⁻¹ • ∑ j : Fin N, v j
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsum_v : ∑ i : Fin N, v i = (N : ℝ) • vBar := by
    dsimp only [vBar]
    rw [smul_smul, mul_inv_cancel₀ hN0, one_smul]
  have hexp : ∑ i : Fin N, ‖v i - vBar‖ ^ 2 =
      ∑ i : Fin N, (‖v i‖ ^ 2 - 2 * ⟪v i, vBar⟫_ℝ + ‖vBar‖ ^ 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact norm_sub_sq_real (v i) vBar
  have hcross : ∑ i : Fin N, (2 * ⟪v i, vBar⟫_ℝ) = 2 * (N : ℝ) * ‖vBar‖ ^ 2 := by
    rw [← Finset.mul_sum, ← sum_inner, hsum_v, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have hid : ∑ i : Fin N, ‖v i - vBar‖ ^ 2 =
      (∑ i : Fin N, ‖v i‖ ^ 2) - (N : ℝ) * ‖vBar‖ ^ 2 := by
    rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, hcross, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    ring
  have hnn : 0 ≤ (N : ℝ) * ‖vBar‖ ^ 2 := mul_nonneg (Nat.cast_nonneg N) (sq_nonneg _)
  linarith

/-- PAGE gradient update rule (`\label{eq:est_page}`). -/
def pageGradUpdate {m n N : ℕ}
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (gradLoc : Fin N → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (gPrev wPrev wNext : Matrix (Fin m) (Fin n) ℝ) (s : Bool) (i : Fin N) :
    Matrix (Fin m) (Fin n) ℝ :=
  if s then grad wNext else gPrev + (gradLoc i wNext - gradLoc i wPrev)

theorem pageGradUpdate_def {m n N : ℕ}
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (gradLoc : Fin N → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (gPrev wPrev wNext : Matrix (Fin m) (Fin n) ℝ) (s : Bool) (i : Fin N) :
    pageGradUpdate grad gradLoc gPrev wPrev wNext s i =
      if s then grad wNext else gPrev + (gradLoc i wNext - gradLoc i wPrev) :=
  rfl

@[simp]
theorem pageGradUpdate_true {m n N : ℕ}
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (gradLoc : Fin N → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (gPrev wPrev wNext : Matrix (Fin m) (Fin n) ℝ) (i : Fin N) :
    pageGradUpdate grad gradLoc gPrev wPrev wNext true i = grad wNext :=
  rfl

@[simp]
theorem pageGradUpdate_false {m n N : ℕ}
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (gradLoc : Fin N → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (gPrev wPrev wNext : Matrix (Fin m) (Fin n) ℝ) (i : Fin N) :
    pageGradUpdate grad gradLoc gPrev wPrev wNext false i =
      gPrev + (gradLoc i wNext - gradLoc i wPrev) :=
  rfl

theorem norm_pageGradUpdate_le {m n N : ℕ} {L : ℝ}
    {fLoc : Fin N → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {gradLoc : Fin N → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmoothLoc : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (fLoc i) (gradLoc i))
    (gPrev wPrev wNext : Matrix (Fin m) (Fin n) ℝ) (s : Bool) (i : Fin N) :
    ‖pageGradUpdate grad gradLoc gPrev wPrev wNext s i‖ ≤
      ‖grad wNext‖ + ‖gPrev‖ + L * ‖wNext - wPrev‖ := by
  have hL : 0 ≤ L := (hsmoothLoc i).nonneg
  cases s
  · simp only [pageGradUpdate_false]
    have h1 := norm_add_le gPrev (gradLoc i wNext - gradLoc i wPrev)
    have h2 := (hsmoothLoc i).lipschitz wNext wPrev
    linarith [norm_nonneg (grad wNext)]
  · simp only [pageGradUpdate_true]
    have h2 : 0 ≤ ‖gPrev‖ := norm_nonneg _
    have h3 : 0 ≤ L * ‖wNext - wPrev‖ := mul_nonneg hL (norm_nonneg _)
    linarith

private lemma memLp_two_pageGradUpdate_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m n N : ℕ} [NeZero N] {L : ℝ}
    {fLoc : Fin N → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Fin N → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmoothLoc : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (fLoc i) (gradLoc i))
    {gPrev wPrev wNext : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hgPrev : MatMemLpTwo gPrev P) (hwPrev : MatMemLpTwo wPrev P) (hwNext : MatMemLpTwo wNext P)
    {gNext : Ω → Matrix (Fin m) (Fin n) ℝ} (hgNext_m : Measurable gNext)
    {s : Ω → Bool} {idx : Ω → Fin N}
    (hgNext_eq : ∀ ω, gNext ω =
      pageGradUpdate (finiteSumGrad gradLoc) gradLoc (gPrev ω) (wPrev ω) (wNext ω)
        (s ω) (idx ω)) :
    MatMemLpTwo gNext P := by
  rw [matMemLpTwo_iff_memLp_matToEucl]
  have hs_sum : TauCeti.HasLipschitzGrad L (finiteSumObj fLoc) (finiteSumGrad gradLoc) :=
    hasLipschitzGrad_finiteSum hsmoothLoc
  have hgrad_lp := memLp_two_gradLoc_comp hs_sum hwNext
  have hgN_lp := matMemLpTwo_iff_memLp_matToEucl.mp hgrad_lp
  have hgP_lp := matMemLpTwo_iff_memLp_matToEucl.mp hgPrev
  have hw_diff_lp : MatMemLpTwo (fun ω ↦ wNext ω - wPrev ω) P := fun i j ↦
    (hwNext i j).sub (hwPrev i j)
  have hwD_lp := matMemLpTwo_iff_memLp_matToEucl.mp hw_diff_lp
  have hdom : MemLp (fun ω ↦ ‖matToEucl m n (finiteSumGrad gradLoc (wNext ω))‖ +
      ‖matToEucl m n (gPrev ω)‖ + L * ‖matToEucl m n (wNext ω - wPrev ω)‖) 2 P :=
    (hgN_lp.norm.add hgP_lp.norm).add (hwD_lp.norm.const_mul L)
  have hae : AEStronglyMeasurable (fun ω ↦ matToEucl m n (gNext ω)) P :=
    ((measurable_matToEucl m n).comp hgNext_m).stronglyMeasurable.aestronglyMeasurable
  refine hdom.mono hae (ae_of_all P fun ω ↦ ?_)
  have hL : 0 ≤ L := (hsmoothLoc 0).nonneg
  have hnn : 0 ≤ ‖matToEucl m n (finiteSumGrad gradLoc (wNext ω))‖ +
      ‖matToEucl m n (gPrev ω)‖ + L * ‖matToEucl m n (wNext ω - wPrev ω)‖ := by
    have h1 := norm_nonneg (matToEucl m n (finiteSumGrad gradLoc (wNext ω)))
    have h2 := norm_nonneg (matToEucl m n (gPrev ω))
    have h3 := mul_nonneg hL (norm_nonneg (matToEucl m n (wNext ω - wPrev ω)))
    linarith
  rw [norm_matToEucl, Real.norm_of_nonneg hnn, norm_matToEucl, norm_matToEucl, norm_matToEucl,
    hgNext_eq ω]
  exact norm_pageGradUpdate_le hsmoothLoc (gPrev ω) (wPrev ω) (wNext ω) (s ω) (idx ω)

/-- Pointwise expectation bound for one `PAGE` gradient update step. -/
theorem page_est_error_pointwise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m n N : ℕ} [NeZero N] {L : ℝ}
    {fLoc : Fin N → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Fin N → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmoothLoc : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (fLoc i) (gradLoc i))
    {s : Ω → Bool} (hs : Measurable s) {idx : Ω → Fin N} (hidx : Measurable idx)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hps : P.map s = bernoulliBoolMeasure q hq0 hq1)
    (hidx_unif : P.map idx = uniformFinMeasure N) (hs_idx : IndepFun s idx P)
    (gPrev wPrev wNext : Matrix (Fin m) (Fin n) ℝ) :
    ∫ ω, ‖pageGradUpdate (finiteSumGrad gradLoc) gradLoc gPrev wPrev wNext (s ω) (idx ω) -
        finiteSumGrad gradLoc wNext‖ ^ 2 ∂P ≤
      (1 - q) * ‖gPrev - finiteSumGrad gradLoc wPrev‖ ^ 2 +
        (1 - q) * L ^ 2 * ‖wNext - wPrev‖ ^ 2 := by
  let grad := finiteSumGrad gradLoc
  let Y : Ω → Bool × Fin N := fun ω ↦ (s ω, idx ω)
  have hY : Measurable Y := hs.prodMk hidx
  have hY_map : P.map Y = (bernoulliBoolMeasure q hq0 hq1).prod (uniformFinMeasure N) := by
    rw [← hps, ← hidx_unif]
    exact (indepFun_iff_map_prod_eq_prod_map_map hs.aemeasurable hidx.aemeasurable).mp hs_idx
  let φ : Bool × Fin N → ℝ := fun z ↦
    ‖pageGradUpdate grad gradLoc gPrev wPrev wNext z.1 z.2 - grad wNext‖ ^ 2
  have hφ_m : Measurable φ := measurable_of_countable φ
  have hmap_int : ∫ ω, φ (Y ω) ∂P =
      ∫ z : Bool × Fin N, φ z ∂((bernoulliBoolMeasure q hq0 hq1).prod (uniformFinMeasure N)) := by
    rw [← hY_map]
    exact (integral_map hY.aemeasurable hφ_m.stronglyMeasurable.aestronglyMeasurable).symm
  have hφ_int_prod : Integrable φ
      ((bernoulliBoolMeasure q hq0 hq1).prod (uniformFinMeasure N)) := by
    have hsm : StronglyMeasurable φ := hφ_m.stronglyMeasurable
    have hfin : ∃ C : ℝ, ∀ z : Bool × Fin N, ‖φ z‖ ≤ C := by
      refine ⟨∑ z : Bool × Fin N, ‖φ z‖, fun z ↦ ?_⟩
      exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ z)
    rcases hfin with ⟨C, hC⟩
    exact Integrable.of_bound hsm.aestronglyMeasurable C (ae_of_all _ hC)
  have hprod :
      ∫ z : Bool × Fin N, φ z ∂((bernoulliBoolMeasure q hq0 hq1).prod (uniformFinMeasure N)) =
        q * (∫ i : Fin N, φ (true, i) ∂(uniformFinMeasure N)) +
          (1 - q) * (∫ i : Fin N, φ (false, i) ∂(uniformFinMeasure N)) := by
    rw [integral_prod φ hφ_int_prod, integral_bernoulliBoolMeasure]
    simp [smul_eq_mul]
  have htrue : ∫ i : Fin N, φ (true, i) ∂(uniformFinMeasure N) = 0 := by
    simp [φ, pageGradUpdate_true]
  let u : Matrix (Fin m) (Fin n) ℝ := gPrev - grad wPrev
  let d : Fin N → Matrix (Fin m) (Fin n) ℝ := fun i ↦ gradLoc i wNext - gradLoc i wPrev
  let dBar : Matrix (Fin m) (Fin n) ℝ := grad wNext - grad wPrev
  have hdBar_eq : dBar = (N : ℝ)⁻¹ • ∑ i : Fin N, d i := by
    dsimp only [dBar, grad, finiteSumGrad, d]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
  have hfalse : ∫ i : Fin N, φ (false, i) ∂(uniformFinMeasure N) ≤
      ‖u‖ ^ 2 + L ^ 2 * ‖wNext - wPrev‖ ^ 2 := by
    have hexp : ∀ i : Fin N, φ (false, i) =
        ‖u‖ ^ 2 + 2 * ⟪u, d i - dBar⟫_ℝ + ‖d i - dBar‖ ^ 2 := fun i ↦ by
      have heq : pageGradUpdate grad gradLoc gPrev wPrev wNext false i - grad wNext =
          u + (d i - dBar) := by
        simp only [pageGradUpdate_false, u, d, dBar]
        abel
      dsimp only [φ]
      rw [heq, norm_add_sq_real]
    simp_rw [hexp]
    have hi1 : Integrable (fun _ : Fin N ↦ ‖u‖ ^ 2) (uniformFinMeasure N) :=
      integrable_uniformFinMeasure _
    have hi2 : Integrable (fun i : Fin N ↦ 2 * ⟪u, d i - dBar⟫_ℝ) (uniformFinMeasure N) :=
      integrable_uniformFinMeasure _
    have hi3 : Integrable (fun i : Fin N ↦ ‖d i - dBar‖ ^ 2) (uniformFinMeasure N) :=
      integrable_uniformFinMeasure _
    have h1 : ∫ i : Fin N, (‖u‖ ^ 2 + 2 * ⟪u, d i - dBar⟫_ℝ + ‖d i - dBar‖ ^ 2)
          ∂(uniformFinMeasure N) =
        (∫ i : Fin N, (‖u‖ ^ 2 + 2 * ⟪u, d i - dBar⟫_ℝ) ∂(uniformFinMeasure N)) +
          ∫ i : Fin N, ‖d i - dBar‖ ^ 2 ∂(uniformFinMeasure N) :=
      integral_add (hi1.add hi2) hi3
    have h2 : ∫ i : Fin N, (‖u‖ ^ 2 + 2 * ⟪u, d i - dBar⟫_ℝ) ∂(uniformFinMeasure N) =
        (∫ _ : Fin N, ‖u‖ ^ 2 ∂(uniformFinMeasure N)) +
          ∫ i : Fin N, 2 * ⟪u, d i - dBar⟫_ℝ ∂(uniformFinMeasure N) :=
      integral_add hi1 hi2
    rw [h1, h2, integral_const, probReal_univ, one_smul, integral_const_mul]
    have hcross : ∫ i : Fin N, ⟪u, d i - dBar⟫_ℝ ∂(uniformFinMeasure N) = 0 := by
      have hm_int : MatIntegrable (fun i : Fin N ↦ d i - dBar) (uniformFinMeasure N) :=
        fun _ _ ↦ integrable_uniformFinMeasure _
      have hmat0 : matIntegral (fun i : Fin N ↦ d i - dBar) (uniformFinMeasure N) = 0 := by
        ext r c
        rw [matIntegral_apply, integral_uniformFinMeasure_real]
        simp only [Matrix.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, hdBar_eq, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
          Matrix.zero_apply]
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
        field_simp [hN0]; ring
      rw [integral_inner_left_matIntegral u hm_int, hmat0, inner_zero_right]
    have hvar : ∫ i : Fin N, ‖d i - dBar‖ ^ 2 ∂(uniformFinMeasure N) ≤
        L ^ 2 * ‖wNext - wPrev‖ ^ 2 := by
      rw [integral_uniformFinMeasure_real (fun i ↦ ‖d i - dBar‖ ^ 2), hdBar_eq]
      have hcen : ∑ i : Fin N, ‖d i - (N : ℝ)⁻¹ • ∑ j : Fin N, d j‖ ^ 2 ≤
          ∑ i : Fin N, ‖d i‖ ^ 2 := by
        have hE := fin_avg_centered_norm_sq_le (fun i ↦ matToEucl m n (d i))
        simpa only [← map_sum, ← map_smul, ← map_sub, norm_matToEucl] using hE
      calc
        (N : ℝ)⁻¹ * ∑ i : Fin N, ‖d i - (N : ℝ)⁻¹ • ∑ j : Fin N, d j‖ ^ 2
            ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖d i‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hcen (by positivity)
        _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, L ^ 2 * ‖wNext - wPrev‖ ^ 2 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
              have hlip := (hsmoothLoc i).lipschitz wNext wPrev
              have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
              rwa [mul_pow] at hsq
        _ = L ^ 2 * ‖wNext - wPrev‖ ^ 2 := by
              have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ hN0, one_mul]
    linarith
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  change ∫ ω, φ (Y ω) ∂P ≤ _
  rw [hmap_int, hprod, htrue, mul_zero, zero_add]
  have hmul := mul_le_mul_of_nonneg_left hfalse h1q
  dsimp only [u] at hmul
  linarith

private lemma measurable_pageGradUpdate {m n N : ℕ} [NeZero N] {L : ℝ}
    {fLoc : Fin N → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Fin N → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmoothLoc : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (fLoc i) (gradLoc i)) :
    Measurable (fun z : (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ×
      Matrix (Fin m) (Fin n) ℝ) × (Bool × Fin N) ↦
      pageGradUpdate (finiteSumGrad gradLoc) gradLoc z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2) := by
  let S := (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ×
    Matrix (Fin m) (Fin n) ℝ) × (Bool × Fin N)
  have hsum_m : Measurable (finiteSumGrad gradLoc) :=
    (measurable_of_hasLipschitzGrad (hasLipschitzGrad_finiteSum hsmoothLoc)).2
  have hgrad_idx : Measurable (fun z : S ↦ gradLoc z.2.2 z.1.2.2) := by
    refine measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ ?_
    have heq : (fun z : S ↦ gradLoc z.2.2 z.1.2.2 a b) =
        fun z : S ↦ ∑ i : Fin N, if z.2.2 = i then gradLoc i z.1.2.2 a b else 0 := by
      funext z; simp
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hm_i : Measurable (fun z : S ↦ gradLoc i z.1.2.2 a b) :=
      (Matrix.measurable_apply (i := a) (j := b)).comp
        ((measurable_of_hasLipschitzGrad (hsmoothLoc i)).2.comp measurable_fst.snd.snd)
    exact Measurable.ite (measurableSet_eq_fun measurable_snd.snd measurable_const)
      hm_i measurable_const
  have hgrad_prev : Measurable (fun z : S ↦ gradLoc z.2.2 z.1.2.1) := by
    refine measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ ?_
    have heq : (fun z : S ↦ gradLoc z.2.2 z.1.2.1 a b) =
        fun z : S ↦ ∑ i : Fin N, if z.2.2 = i then gradLoc i z.1.2.1 a b else 0 := by
      funext z; simp
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hm_i : Measurable (fun z : S ↦ gradLoc i z.1.2.1 a b) :=
      (Matrix.measurable_apply (i := a) (j := b)).comp
        ((measurable_of_hasLipschitzGrad (hsmoothLoc i)).2.comp measurable_fst.snd.fst)
    exact Measurable.ite (measurableSet_eq_fun measurable_snd.snd measurable_const)
      hm_i measurable_const
  have hbranchT : Measurable (fun z : S ↦ finiteSumGrad gradLoc z.1.2.2) :=
    hsum_m.comp measurable_fst.snd.snd
  have hbranchF : Measurable (fun z : S ↦
      z.1.1 + (gradLoc z.2.2 z.1.2.2 - gradLoc z.2.2 z.1.2.1)) := by
    refine measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ ?_
    exact ((Matrix.measurable_apply (i := a) (j := b)).comp measurable_fst.fst).add
      (((Matrix.measurable_apply (i := a) (j := b)).comp hgrad_idx).sub
        ((Matrix.measurable_apply (i := a) (j := b)).comp hgrad_prev))
  exact Measurable.ite (measurableSet_eq_fun measurable_snd.fst measurable_const)
    hbranchT hbranchF

/-- Filtered conditional expectation bound for one `PAGE` gradient update step. -/
theorem page_est_error_condExp_ae_le {Ω : Type*} {m𝒢 m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (hm𝒢 : m𝒢 ≤ m₀)
    {m n N : ℕ} [NeZero N] {L : ℝ}
    {fLoc : Fin N → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Fin N → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmoothLoc : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (fLoc i) (gradLoc i))
    {gPrev wPrev wNext : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hgPrev_m : Measurable[m𝒢] gPrev) (hwPrev_m : Measurable[m𝒢] wPrev)
    (hwNext_m : Measurable[m𝒢] wNext)
    (hgPrev_lp : MatMemLpTwo gPrev P) (hwPrev_lp : MatMemLpTwo wPrev P)
    (hwNext_lp : MatMemLpTwo wNext P)
    {s : Ω → Bool} (hs : Measurable s) {idx : Ω → Fin N} (hidx : Measurable idx)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hps : P.map s = bernoulliBoolMeasure q hq0 hq1)
    (hidx_unif : P.map idx = uniformFinMeasure N) (hs_idx : IndepFun s idx P)
    (hind : Indep (MeasurableSpace.comap (fun ω ↦ (s ω, idx ω)) inferInstance) m𝒢 P) :
    P[fun ω ↦ ‖pageGradUpdate (finiteSumGrad gradLoc) gradLoc (gPrev ω) (wPrev ω) (wNext ω)
        (s ω) (idx ω) - finiteSumGrad gradLoc (wNext ω)‖ ^ 2 | m𝒢] ≤ᵐ[P]
      fun ω ↦ (1 - q) * ‖gPrev ω - finiteSumGrad gradLoc (wPrev ω)‖ ^ 2 +
        (1 - q) * L ^ 2 * ‖wNext ω - wPrev ω‖ ^ 2 := by
  let grad := finiteSumGrad gradLoc
  let X : Ω → Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ×
      Matrix (Fin m) (Fin n) ℝ := fun ω ↦ (gPrev ω, wPrev ω, wNext ω)
  let Y : Ω → Bool × Fin N := fun ω ↦ (s ω, idx ω)
  have hX : Measurable[m𝒢] X := hgPrev_m.prodMk (hwPrev_m.prodMk hwNext_m)
  have hY : Measurable Y := hs.prodMk hidx
  let S := (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ×
    Matrix (Fin m) (Fin n) ℝ) × (Bool × Fin N)
  let φ : S → ℝ := fun z ↦
    ‖pageGradUpdate grad gradLoc z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2 - grad z.1.2.2‖ ^ 2
  have hsum_m : Measurable grad :=
    (measurable_of_hasLipschitzGrad (hasLipschitzGrad_finiteSum hsmoothLoc)).2
  have hupd_m := measurable_pageGradUpdate hsmoothLoc
  have hφ_m : Measurable φ := by
    have hcomp : φ = fun z ↦ ‖matToEucl m n
        (pageGradUpdate grad gradLoc z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2 - grad z.1.2.2)‖ ^ 2 := by
      funext z; rw [norm_matToEucl]
    rw [hcomp]
    refine (continuous_norm.pow 2).measurable.comp ((measurable_matToEucl m n).comp ?_)
    refine measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ ?_
    exact ((Matrix.measurable_apply (i := a) (j := b)).comp hupd_m).sub
      ((Matrix.measurable_apply (i := a) (j := b)).comp (hsum_m.comp measurable_fst.snd.snd))
  let gNext : Ω → Matrix (Fin m) (Fin n) ℝ := fun ω ↦
    pageGradUpdate grad gradLoc (gPrev ω) (wPrev ω) (wNext ω) (s ω) (idx ω)
  have hgNext_m : Measurable gNext :=
    hupd_m.comp (((hX.mono hm𝒢 le_rfl)).prodMk hY)
  have hgNext_lp : MatMemLpTwo gNext P :=
    memLp_two_pageGradUpdate_step hsmoothLoc hgPrev_lp hwPrev_lp hwNext_lp hgNext_m
      (fun _ ↦ rfl)
  have hgradNext_lp : MatMemLpTwo (fun ω ↦ grad (wNext ω)) P :=
    memLp_two_gradLoc_comp (hasLipschitzGrad_finiteSum hsmoothLoc) hwNext_lp
  have hint : Integrable (fun ω ↦ φ (X ω, Y ω)) P :=
    MatMemLpTwo.integrable_norm_sq (fun i j ↦ (hgNext_lp i j).sub (hgradNext_lp i j))
  have hmap_s : (P.map Y).map Prod.fst = bernoulliBoolMeasure q hq0 hq1 := by
    rw [Measure.map_map measurable_fst hY]; exact hps
  have hmap_idx : (P.map Y).map Prod.snd = uniformFinMeasure N := by
    rw [Measure.map_map measurable_snd hY]; exact hidx_unif
  have hmap_indep : IndepFun (Prod.fst : Bool × Fin N → Bool) Prod.snd (P.map Y) := by
    have hm12 : Measurable (fun z : Bool × Fin N ↦ (z.1, z.2)) :=
      measurable_fst.prodMk measurable_snd
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, Measure.map_map hm12 hY, Measure.map_map measurable_fst hY,
      Measure.map_map measurable_snd hY]
    exact (indepFun_iff_map_prod_eq_prod_map_map hs.aemeasurable hidx.aemeasurable).mp hs_idx
  exact condExp_comp_ae_le_of_indep hm𝒢 hX hY hind hφ_m.stronglyMeasurable hint fun x ↦
    page_est_error_pointwise hsmoothLoc measurable_fst measurable_snd hq0 hq1 hmap_s hmap_idx
      hmap_indep x.1 x.2.1 x.2.2

/-- Lemma `\label{lem:aux_lem_page}`: unconditional `PAGE` gradient estimator variance
recursion. -/
theorem page_est_error_le {Ω : Type*} {m𝒢 m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (hm𝒢 : m𝒢 ≤ m₀)
    {m n N : ℕ} [NeZero N] {L : ℝ}
    {fLoc : Fin N → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Fin N → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmoothLoc : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (fLoc i) (gradLoc i))
    {gPrev wPrev wNext : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hgPrev_m : Measurable[m𝒢] gPrev) (hwPrev_m : Measurable[m𝒢] wPrev)
    (hwNext_m : Measurable[m𝒢] wNext)
    (hgPrev_lp : MatMemLpTwo gPrev P) (hwPrev_lp : MatMemLpTwo wPrev P)
    (hwNext_lp : MatMemLpTwo wNext P)
    {s : Ω → Bool} (hs : Measurable s) {idx : Ω → Fin N} (hidx : Measurable idx)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hps : P.map s = bernoulliBoolMeasure q hq0 hq1)
    (hidx_unif : P.map idx = uniformFinMeasure N) (hs_idx : IndepFun s idx P)
    (hind : Indep (MeasurableSpace.comap (fun ω ↦ (s ω, idx ω)) inferInstance) m𝒢 P) :
    ∫ ω, ‖pageGradUpdate (finiteSumGrad gradLoc) gradLoc (gPrev ω) (wPrev ω) (wNext ω)
        (s ω) (idx ω) - finiteSumGrad gradLoc (wNext ω)‖ ^ 2 ∂P ≤
      (1 - q) * ∫ ω, ‖gPrev ω - finiteSumGrad gradLoc (wPrev ω)‖ ^ 2 ∂P +
        (1 - q) * L ^ 2 * ∫ ω, ‖wNext ω - wPrev ω‖ ^ 2 ∂P := by
  have hae := page_est_error_condExp_ae_le hm𝒢 hsmoothLoc hgPrev_m hwPrev_m hwNext_m
    hgPrev_lp hwPrev_lp hwNext_lp hs hidx hq0 hq1 hps hidx_unif hs_idx hind
  have hs_sum := hasLipschitzGrad_finiteSum hsmoothLoc
  have hgradPrev_lp := memLp_two_gradLoc_comp hs_sum hwPrev_lp
  have hdiffG_sq : Integrable (fun ω ↦ ‖gPrev ω - finiteSumGrad gradLoc (wPrev ω)‖ ^ 2) P :=
    MatMemLpTwo.integrable_norm_sq (fun i j ↦ (hgPrev_lp i j).sub (hgradPrev_lp i j))
  have hdiffW_sq : Integrable (fun ω ↦ ‖wNext ω - wPrev ω‖ ^ 2) P :=
    MatMemLpTwo.integrable_norm_sq (fun i j ↦ (hwNext_lp i j).sub (hwPrev_lp i j))
  have hrhs_int : Integrable (fun ω ↦
      (1 - q) * ‖gPrev ω - finiteSumGrad gradLoc (wPrev ω)‖ ^ 2 +
        (1 - q) * L ^ 2 * ‖wNext ω - wPrev ω‖ ^ 2) P :=
    (hdiffG_sq.const_mul (1 - q)).add (hdiffW_sq.const_mul ((1 - q) * L ^ 2))
  have hmono := integral_mono_ae integrable_condExp hrhs_int hae
  rw [integral_condExp hm𝒢, integral_add (hdiffG_sq.const_mul (1 - q))
    (hdiffW_sq.const_mul ((1 - q) * L ^ 2)), integral_const_mul, integral_const_mul] at hmono
  exact hmono

/-- Inductive `L²` stability along `Bernoulli-LoRA-PAGE` trajectories. -/
theorem matMemLpTwo_page_iter {m n r N : ℕ} [NeZero N] {Ω : Type*}
    {mℱ m𝒢 : ℕ → MeasurableSpace Ω} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    [IsProbabilityMeasure P] (hmℱ_le : ∀ t, mℱ t ≤ m𝒢 t) (hm𝒢 : ∀ t, m𝒢 t ≤ m₀)
    {L γ : ℝ} {fLoc : Fin N → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Fin N → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmoothLoc : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (fLoc i) (gradLoc i))
    {W G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hGm : ∀ t, Measurable[mℱ t] (G t))
    (hW0_lp : MatMemLpTwo (W 0) P) (hG0_lp : MatMemLpTwo (G 0) P)
    {c : ℕ → Ω → Bool} (hc : ∀ t, Measurable (c t))
    {B : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ} (hB : ∀ t, Measurable (B t))
    {A : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ} (hA : ∀ t, Measurable (A t))
    {s : ℕ → Ω → Bool} {idx : ℕ → Ω → Fin N}
    (hWstep : ∀ t ω,
      W (t + 1) ω = bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω) (G t ω))
    (hGstep : ∀ t ω, G (t + 1) ω =
      pageGradUpdate (finiteSumGrad gradLoc) gradLoc (G t ω) (W t ω) (W (t + 1) ω)
        (s t ω) (idx t ω)) :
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
    have hG_next_m : Measurable (G (t + 1)) :=
      (hGm (t + 1)).mono ((hmℱ_le (t + 1)).trans (hm𝒢 (t + 1))) le_rfl
    have hG_next : MatMemLpTwo (G (t + 1)) P :=
      memLp_two_pageGradUpdate_step hsmoothLoc ih.2 ih.1 hW_next hG_next_m (hGstep t)
    exact ⟨hW_next, hG_next⟩

/-- Smooth non-convex convergence rate for `Bernoulli-LoRA-PAGE` (`\label{th:B_LoRA_PAGE}`).
Formalizes the Lyapunov telescoping bound matching Main Theorem `\label{th:B_LoRA_PAGE}` (line 426)
and Table 1 (line 152), repairing the factor-`q` typo in Appendix C.4 (line 1788). -/
theorem page_non_cvx {m n r N : ℕ} [NeZero m] [NeZero n] [NeZero N]
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {mℱ m𝒢 : ℕ → MeasurableSpace Ω} (hmℱ_le : ∀ t, mℱ t ≤ m𝒢 t) (hm𝒢 : ∀ t, m𝒢 t ≤ m₀)
    {L fStar γ p q : ℝ}
    {fLoc : Fin N → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Fin N → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmoothLoc : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (fLoc i) (gradLoc i))
    (hlow : ∀ W, fStar ≤ finiteSumObj fLoc W)
    (hL : 0 < L) (hγ : 0 < γ)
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
    {s : ℕ → Ω → Bool} (hs : ∀ t, Measurable (s t))
    {idx : ℕ → Ω → Fin N} (hidx : ∀ t, Measurable (idx t))
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hps : ∀ t, P.map (s t) = bernoulliBoolMeasure q hq0.le hq1)
    (hidx_unif : ∀ t, P.map (idx t) = uniformFinMeasure N)
    (hs_idx : ∀ t, IndepFun (s t) (idx t) P)
    (hind_page : ∀ t, Indep (MeasurableSpace.comap (fun ω ↦ (s t ω, idx t ω)) inferInstance)
      (m𝒢 t) P)
    (hWstep : ∀ t ω,
      W (t + 1) ω = bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω) (G t ω))
    (hGstep : ∀ t ω, G (t + 1) ω =
      pageGradUpdate (finiteSumGrad gradLoc) gradLoc (G t ω) (W t ω) (W (t + 1) ω)
        (s t ω) (idx t ω))
    {T : ℕ} (hT : 0 < T) (hlam : 0 < lambdaMinP p HbarB hHB HbarA hHA)
    (hγ_le : γ ≤ 1 / (L * (1 + √(((1 - q) / q) * lambdaMaxP p HbarB hHB HbarA hHA)))) :
    ∫ x : ℕ × Ω, ‖finiteSumGrad gradLoc (W x.1 x.2)‖ ^ 2
        ∂((uniformIndexMeasure T).prod P) ≤
      2 * (∫ ω, (finiteSumObj fLoc (W 0 ω) - fStar) ∂P) /
          (γ * lambdaMinP p HbarB hHB HbarA hHA * T) +
        (∫ ω, ‖G 0 ω - finiteSumGrad gradLoc (W 0 ω)‖ ^ 2 ∂P) / (q * T) *
          (lambdaMaxP p HbarB hHB HbarA hHA / lambdaMinP p HbarB hHB HbarA hHA) := by
  let f := finiteSumObj fLoc
  let grad := finiteSumGrad gradLoc
  have hsmooth := hasLipschitzGrad_finiteSum hsmoothLoc
  let lamMin := lambdaMinP p HbarB hHB HbarA hHA
  let lamMax := lambdaMaxP p HbarB hHB HbarA hHA
  have hlamMax_nn : 0 ≤ lamMax :=
    lambdaMaxP_nonneg_of_proj (hc 0) (hB 0) (hA 0) hp0 hp1 (hpc 0) (hcB 0) (hcA 0)
      ((hHB_eq 0).symm ▸ hHB) ((hHA_eq 0).symm ▸ hHA)
      |>.trans_eq (lambdaMaxP_congr p _ hHB _ hHA (hHB_eq 0) (hHA_eq 0))
  have hWG := matMemLpTwo_page_iter hmℱ_le hm𝒢 hsmoothLoc hGm hW0_lp hG0_lp hc hB hA
    hWstep hGstep
  let Φ : ℕ → ℝ := fun t ↦ (∫ ω, (f (W t ω) - fStar) ∂P) +
    (γ * lamMax / (2 * q)) * ∫ ω, ‖G t ω - grad (W t ω)‖ ^ 2 ∂P
  have hcoeff_sq : 0 ≤ 1 / (2 * γ) - L / 2 -
      ((1 - q) * lamMax / (2 * q)) * γ * L ^ 2 := by
    have hC0 : 0 ≤ (1 - q) * lamMax / (2 * q) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hq1) hlamMax_nn) (by positivity)
    have h2C : 2 * ((1 - q) * lamMax / (2 * q)) = ((1 - q) / q) * lamMax := by
      field_simp [hq0.ne']
    refine step_lyapunov_coeff_nonneg hγ hL hC0 ?_
    rwa [h2C]
  have hstep_lyap : ∀ t : ℕ,
      (γ * lamMin / 2) * ∫ ω, ‖grad (W t ω)‖ ^ 2 ∂P ≤ Φ t - Φ (t + 1) := fun t ↦ by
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
      lambdaMinP_congr p hHBt hHB hHAt hHA (hHB_eq t) (hHA_eq t)
    have hmax_eq : lambdaMaxP p (matIntegral (fun ω ↦ leftProj (B t ω)) P) hHBt
        (matIntegral (fun ω ↦ rightProj (A t ω)) P) hHAt = lamMax :=
      lambdaMaxP_congr p hHBt hHB hHAt hHA (hHB_eq t) (hHA_eq t)
    rw [← hWfn_int, ← hWdiff_int, hmin_eq, hmax_eq] at hdesc
    have herr := page_est_error_le (hm𝒢 t) hsmoothLoc
      ((hGm t).mono (hmℱ_le t) le_rfl) ((hWm t).mono (hmℱ_le t) le_rfl) (hWsucc_m t)
      (hWG t).2 (hWG t).1 (hWG (t + 1)).1 (hs t) (hidx t) hq0.le hq1 (hps t) (hidx_unif t)
      (hs_idx t) (hind_page t)
    have hGfn_int :
        (∫ ω, ‖G (t + 1) ω - grad (W (t + 1) ω)‖ ^ 2 ∂P) =
          ∫ ω, ‖pageGradUpdate grad gradLoc (G t ω) (W t ω) (W (t + 1) ω) (s t ω) (idx t ω) -
            grad (W (t + 1) ω)‖ ^ 2 ∂P :=
      integral_congr_ae (ae_of_all P fun ω ↦ by dsimp only; rw [hGstep t ω])
    rw [← hGfn_int] at herr
    have herr_mul := mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ γ * lamMax / (2 * q))
    have hG_comb : γ * lamMax / 2 + γ * lamMax / (2 * q) * (1 - q) = γ * lamMax / (2 * q) := by
      field_simp [hq0.ne']; ring
    have hW_comb : γ * lamMax / (2 * q) * ((1 - q) * L ^ 2) =
        ((1 - q) * lamMax / (2 * q)) * γ * L ^ 2 := by
      ring
    rw [mul_add, ← mul_assoc, ← mul_assoc, hW_comb] at herr_mul
    have hW_nn : 0 ≤ ∫ ω, ‖W (t + 1) ω - W t ω‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hdrop := mul_nonneg hcoeff_sq hW_nn
    dsimp only [Φ, f, grad] at *
    have hG_add : γ * lamMax / 2 * ∫ ω, ‖G t ω - finiteSumGrad gradLoc (W t ω)‖ ^ 2 ∂P +
        γ * lamMax / (2 * q) * (1 - q) *
          ∫ ω, ‖G t ω - finiteSumGrad gradLoc (W t ω)‖ ^ 2 ∂P =
        γ * lamMax / (2 * q) * ∫ ω, ‖G t ω - finiteSumGrad gradLoc (W t ω)‖ ^ 2 ∂P := by
      rw [← add_mul, hG_comb]
    have hW_sub : -((1 / (2 * γ) - L / 2) * ∫ ω, ‖W (t + 1) ω - W t ω‖ ^ 2 ∂P) +
        ((1 - q) * lamMax / (2 * q) * γ * L ^ 2) * ∫ ω, ‖W (t + 1) ω - W t ω‖ ^ 2 ∂P =
        -((1 / (2 * γ) - L / 2 - (1 - q) * lamMax / (2 * q) * γ * L ^ 2) *
          ∫ ω, ‖W (t + 1) ω - W t ω‖ ^ 2 ∂P) := by
      ring
    linarith
  have htel_all : ∀ M : ℕ, (γ * lamMin / 2) * ∑ t ∈ Finset.range M, ∫ ω, ‖grad (W t ω)‖ ^ 2 ∂P ≤
      Φ 0 - Φ M := fun M ↦ by
    induction M with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith [ih, hstep_lyap K]
  have htel := htel_all T
  have hΦT_nn : 0 ≤ Φ T := by
    refine add_nonneg (integral_nonneg fun ω ↦ sub_nonneg.mpr (hlow (W T ω)))
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hsum_le : (γ * lamMin / 2) * ∑ t ∈ Finset.range T, ∫ ω, ‖grad (W t ω)‖ ^ 2 ∂P ≤ Φ 0 := by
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
      2 * Φ 0 / (γ * lamMin * T) := by
    rw [le_div_iff₀ hden]
    linarith
  have hΦ0_split : 2 * Φ 0 / (γ * lamMin * T) =
      2 * (∫ ω, (f (W 0 ω) - fStar) ∂P) / (γ * lamMin * T) +
        2 * (γ * lamMax / (2 * q) * ∫ ω, ‖G 0 ω - grad (W 0 ω)‖ ^ 2 ∂P) / (γ * lamMin * T) := by
    dsimp only [Φ]
    rw [mul_add, add_div]
  have hΦ0_term2 :
      2 * (γ * lamMax / (2 * q) * ∫ ω, ‖G 0 ω - grad (W 0 ω)‖ ^ 2 ∂P) / (γ * lamMin * T) =
        (∫ ω, ‖G 0 ω - grad (W 0 ω)‖ ^ 2 ∂P) / (q * T) * (lamMax / lamMin) := by
    field_simp [hγ.ne', hlam.ne', hTpos.ne', hq0.ne']
  linarith

/-- Polyak–Łojasiewicz linear convergence for `Bernoulli-LoRA-PAGE`
(`\label{th:B-LORA-PAGE-PL}`). -/
theorem page_pl {m n r N : ℕ} [NeZero m] [NeZero n] [NeZero N]
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {mℱ m𝒢 : ℕ → MeasurableSpace Ω} (hmℱ_le : ∀ t, mℱ t ≤ m𝒢 t) (hm𝒢 : ∀ t, m𝒢 t ≤ m₀)
    {L μ fStar γ p q : ℝ}
    {fLoc : Fin N → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Fin N → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmoothLoc : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (fLoc i) (gradLoc i))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (finiteSumObj fLoc) (finiteSumGrad gradLoc))
    (hL : 0 < L) (hγ : 0 < γ)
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
    {s : ℕ → Ω → Bool} (hs : ∀ t, Measurable (s t))
    {idx : ℕ → Ω → Fin N} (hidx : ∀ t, Measurable (idx t))
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hps : ∀ t, P.map (s t) = bernoulliBoolMeasure q hq0.le hq1)
    (hidx_unif : ∀ t, P.map (idx t) = uniformFinMeasure N)
    (hs_idx : ∀ t, IndepFun (s t) (idx t) P)
    (hind_page : ∀ t, Indep (MeasurableSpace.comap (fun ω ↦ (s t ω, idx t ω)) inferInstance)
      (m𝒢 t) P)
    (hWstep : ∀ t ω,
      W (t + 1) ω = bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω) (G t ω))
    (hGstep : ∀ t ω, G (t + 1) ω =
      pageGradUpdate (finiteSumGrad gradLoc) gradLoc (G t ω) (W t ω) (W (t + 1) ω)
        (s t ω) (idx t ω))
    (hlam : 0 < lambdaMinP p HbarB hHB HbarA hHA)
    (hγ_le : γ ≤ min
      (1 / (L * (1 + 2 * √(((1 - q) / q) * lambdaMaxP p HbarB hHB HbarA hHA))))
      (q / (2 * μ * lambdaMinP p HbarB hHB HbarA hHA)))
    (T : ℕ) :
    ∫ ω, (finiteSumObj fLoc (W T ω) - fStar) ∂P ≤
      (1 - γ * μ * lambdaMinP p HbarB hHB HbarA hHA) ^ T *
        ((∫ ω, (finiteSumObj fLoc (W 0 ω) - fStar) ∂P) +
          (γ * lambdaMaxP p HbarB hHB HbarA hHA / q) *
            ∫ ω, ‖G 0 ω - finiteSumGrad gradLoc (W 0 ω)‖ ^ 2 ∂P) := by
  let f := finiteSumObj fLoc
  let grad := finiteSumGrad gradLoc
  have hsmooth := hasLipschitzGrad_finiteSum hsmoothLoc
  have hμ : 0 < μ := hpl.pos
  let lamMin := lambdaMinP p HbarB hHB HbarA hHA
  let lamMax := lambdaMaxP p HbarB hHB HbarA hHA
  have hlamMax_nn : 0 ≤ lamMax :=
    lambdaMaxP_nonneg_of_proj (hc 0) (hB 0) (hA 0) hp0 hp1 (hpc 0) (hcB 0) (hcA 0)
      ((hHB_eq 0).symm ▸ hHB) ((hHA_eq 0).symm ▸ hHA)
      |>.trans_eq (lambdaMaxP_congr p _ hHB _ hHA (hHB_eq 0) (hHA_eq 0))
  have hγ1 := hγ_le.trans (min_le_left _ _)
  have hγ2 := hγ_le.trans (min_le_right _ _)
  have hcoeff_sq : 0 ≤ 1 / (2 * γ) - L / 2 - ((1 - q) * lamMax / q) * γ * L ^ 2 := by
    have hC0 : 0 ≤ (1 - q) * lamMax / q :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hq1) hlamMax_nn) hq0.le
    have h2C : 2 * ((1 - q) * lamMax / q) = 2 * (((1 - q) / q) * lamMax) := by ring
    have hsqrt2 : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hr_nn : 0 ≤ ((1 - q) / q) * lamMax :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr hq1) hq0.le) hlamMax_nn
    have hsqrt_le : √(2 * (((1 - q) / q) * lamMax)) ≤ 2 * √(((1 - q) / q) * lamMax) := by
      rw [Real.sqrt_mul zero_le_two]
      exact mul_le_mul_of_nonneg_right hsqrt2 (Real.sqrt_nonneg _)
    have hden_le : L * (1 + √(2 * ((1 - q) * lamMax / q))) ≤
        L * (1 + 2 * √(((1 - q) / q) * lamMax)) := by
      rw [h2C]
      exact mul_le_mul_of_nonneg_left (by linarith) hL.le
    have hden_pos : 0 < L * (1 + √(2 * ((1 - q) * lamMax / q))) := by positivity
    exact step_lyapunov_coeff_nonneg hγ hL hC0
      (hγ1.trans (one_div_le_one_div_of_le hden_pos hden_le))
  have hWG := matMemLpTwo_page_iter hmℱ_le hm𝒢 hsmoothLoc hGm hW0_lp hG0_lp hc hB hA
    hWstep hGstep
  let Φ : ℕ → ℝ := fun t ↦ (∫ ω, (f (W t ω) - fStar) ∂P) +
    (γ * lamMax / q) * ∫ ω, ‖G t ω - grad (W t ω)‖ ^ 2 ∂P
  have hγμ_le : γ * μ * lamMin ≤ q / 2 := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * μ * lamMin)).mp hγ2
    linarith
  have hstep_contr : ∀ t : ℕ, Φ (t + 1) ≤ (1 - γ * μ * lamMin) * Φ t := fun t ↦ by
    have hHBt : (matIntegral (fun ω ↦ leftProj (B t ω)) P).IsHermitian :=
      (hHB_eq t).symm ▸ hHB
    have hHAt : (matIntegral (fun ω ↦ rightProj (A t ω)) P).IsHermitian :=
      (hHA_eq t).symm ▸ hHA
    have hdesc := integral_bernoulliLora_descent_le ((hmℱ_le t).trans (hm𝒢 t)) hsmooth
      hpl.le_apply hγ (hWm t) (hGm t) (hWG t).1 (hWG t).2 (hc t) (hB t) (hA t) hp0 hp1
      (hpc t) (hcB t) (hcA t) (hind_sketch t) hHBt hHAt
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
      lambdaMinP_congr p hHBt hHB hHAt hHA (hHB_eq t) (hHA_eq t)
    have hmax_eq : lambdaMaxP p (matIntegral (fun ω ↦ leftProj (B t ω)) P) hHBt
        (matIntegral (fun ω ↦ rightProj (A t ω)) P) hHAt = lamMax :=
      lambdaMaxP_congr p hHBt hHB hHAt hHA (hHB_eq t) (hHA_eq t)
    rw [← hWfn_int, ← hWdiff_int, hmin_eq, hmax_eq] at hdesc
    have herr := page_est_error_le (hm𝒢 t) hsmoothLoc
      ((hGm t).mono (hmℱ_le t) le_rfl) ((hWm t).mono (hmℱ_le t) le_rfl) (hWsucc_m t)
      (hWG t).2 (hWG t).1 (hWG (t + 1)).1 (hs t) (hidx t) hq0.le hq1 (hps t) (hidx_unif t)
      (hs_idx t) (hind_page t)
    have hGfn_int :
        (∫ ω, ‖G (t + 1) ω - grad (W (t + 1) ω)‖ ^ 2 ∂P) =
          ∫ ω, ‖pageGradUpdate grad gradLoc (G t ω) (W t ω) (W (t + 1) ω) (s t ω) (idx t ω) -
            grad (W (t + 1) ω)‖ ^ 2 ∂P :=
      integral_congr_ae (ae_of_all P fun ω ↦ by dsimp only; rw [hGstep t ω])
    rw [← hGfn_int] at herr
    have herr_mul := mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ γ * lamMax / q)
    have hfg := integrable_sub_of_hasLipschitzGrad hsmooth hpl.le_apply (hWG t).1
    have hpl_int : 2 * μ * ∫ ω, (f (W t ω) - fStar) ∂P ≤ ∫ ω, ‖grad (W t ω)‖ ^ 2 ∂P := by
      rw [← integral_const_mul]
      exact integral_mono (hfg.1.const_mul _) hfg.2.integrable_norm_sq
        fun ω ↦ hpl.two_mul_sub_le_norm_sq (W t ω)
    have hpl_mul := mul_le_mul_of_nonneg_left hpl_int (by positivity : 0 ≤ γ * lamMin / 2)
    have hpl_alg : γ * lamMin / 2 * (2 * μ * ∫ ω, f (W t ω) - fStar ∂P) =
        γ * μ * lamMin * ∫ ω, f (W t ω) - fStar ∂P := by
      ring
    rw [hpl_alg] at hpl_mul
    have hG_comb : γ * lamMax / 2 + γ * lamMax / q * (1 - q) =
        (1 - q / 2) * (γ * lamMax / q) := by
      field_simp [hq0.ne']; ring
    have hG_nn : 0 ≤ (γ * lamMax / q) * ∫ ω, ‖G t ω - grad (W t ω)‖ ^ 2 ∂P :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hq_contr : (1 - q / 2) * ((γ * lamMax / q) * ∫ ω, ‖G t ω - grad (W t ω)‖ ^ 2 ∂P) ≤
        (1 - γ * μ * lamMin) * ((γ * lamMax / q) * ∫ ω, ‖G t ω - grad (W t ω)‖ ^ 2 ∂P) :=
      mul_le_mul_of_nonneg_right (by linarith) hG_nn
    have hW_comb : γ * lamMax / q * ((1 - q) * L ^ 2) =
        ((1 - q) * lamMax / q) * γ * L ^ 2 := by
      ring
    rw [mul_add, ← mul_assoc, ← mul_assoc, hW_comb] at herr_mul
    have hW_nn : 0 ≤ ∫ ω, ‖W (t + 1) ω - W t ω‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hdrop := mul_nonneg hcoeff_sq hW_nn
    dsimp only [Φ, f, grad] at *
    have hG_add : γ * lamMax / 2 * ∫ ω, ‖G t ω - finiteSumGrad gradLoc (W t ω)‖ ^ 2 ∂P +
        γ * lamMax / q * (1 - q) *
          ∫ ω, ‖G t ω - finiteSumGrad gradLoc (W t ω)‖ ^ 2 ∂P =
        (1 - q / 2) * ((γ * lamMax / q) *
          ∫ ω, ‖G t ω - finiteSumGrad gradLoc (W t ω)‖ ^ 2 ∂P) := by
      rw [← mul_assoc (1 - q / 2), ← add_mul, hG_comb]
    have hF_sub : ∫ ω, finiteSumObj fLoc (W t ω) - fStar ∂P -
        γ * μ * lamMin * ∫ ω, finiteSumObj fLoc (W t ω) - fStar ∂P =
        (1 - γ * μ * lamMin) * ∫ ω, finiteSumObj fLoc (W t ω) - fStar ∂P := by
      ring
    have hW_sub : -((1 / (2 * γ) - L / 2) * ∫ ω, ‖W (t + 1) ω - W t ω‖ ^ 2 ∂P) +
        ((1 - q) * lamMax / q * γ * L ^ 2) * ∫ ω, ‖W (t + 1) ω - W t ω‖ ^ 2 ∂P =
        -((1 / (2 * γ) - L / 2 - (1 - q) * lamMax / q * γ * L ^ 2) *
          ∫ ω, ‖W (t + 1) ω - W t ω‖ ^ 2 ∂P) := by
      ring
    have hrhs_fact : (1 - γ * μ * lamMin) *
          (∫ ω, finiteSumObj fLoc (W t ω) - fStar ∂P +
            γ * lamMax / q * ∫ ω, ‖G t ω - finiteSumGrad gradLoc (W t ω)‖ ^ 2 ∂P) =
        (1 - γ * μ * lamMin) * ∫ ω, finiteSumObj fLoc (W t ω) - fStar ∂P +
          (1 - γ * μ * lamMin) * (γ * lamMax / q *
            ∫ ω, ‖G t ω - finiteSumGrad gradLoc (W t ω)‖ ^ 2 ∂P) := by
      ring
    linarith
  have h1sub : 0 ≤ 1 - γ * μ * lamMin := by linarith
  have hΦ_pow : Φ T ≤ (1 - γ * μ * lamMin) ^ T * Φ 0 := by
    induction T with
    | zero => simp
    | succ t ih =>
      calc
        Φ (t + 1) ≤ (1 - γ * μ * lamMin) * Φ t := hstep_contr t
        _ ≤ (1 - γ * μ * lamMin) * ((1 - γ * μ * lamMin) ^ t * Φ 0) :=
            mul_le_mul_of_nonneg_left ih h1sub
        _ = (1 - γ * μ * lamMin) ^ (t + 1) * Φ 0 := by rw [pow_succ']; ring
  have hG_T_nn : 0 ≤ (γ * lamMax / q) * ∫ ω, ‖G T ω - grad (W T ω)‖ ^ 2 ∂P :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  dsimp only [Φ] at hΦ_pow
  linarith

end BernoulliLoraPAGE

end Papers.arxiv_2508_03820
