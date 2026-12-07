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

public import Papers.arxiv_2508_03820.QGD

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Fed-Bernoulli-LoRA-MARINA: Federated Compressed Variance Reduction

Formalizes Section 7 and Appendix D.2 (`\label{apx:B-LoRA-MARINA}`) of
`arXiv_p-lora.tex` (`arXiv:2508.03820v1`):

- **MARINA gradient estimator (`marinaLocalGradUpdate`, `marinaGradUpdate`, `marinaServerStep`)**:
  local compressed gradient-difference step (`\label{eq:est_marina_1}`) and client average
  (`\label{eq:est_marina_2}`).
- **Variance-reduction error recursion (`\label{lem:aux_lem_marina}`)**: pointwise
  (`marina_est_error_pointwise`), filtered conditional (`marina_est_error_condExp_ae_le`), and
  unconditional (`marina_est_error_le`) recursions under multi-worker
  `Optimization.IsUnbiasedCompressor`, plus inductive `L²` stability (`matMemLpTwo_marina_iter`).
- **Smooth non-convex convergence (`\label{th:B_LoRA_MARINA}`)**: Lyapunov descent
  `Φ_t = f(W^t) - f^* + (γ λ_max^p / (2q)) ‖G^t - ∇f(W^t)‖^2`, proving `marina_non_cvx`.
- **Polyak–Łojasiewicz linear convergence (`\label{th:B-LORA-MARINA-PL}`)**: Lyapunov contraction
  with `Φ_t = f(W^t) - f^* + (γ λ_max^p / q) ‖G^t - ∇f(W^t)‖^2`, proving `marina_pl`.

## Source correspondence

Corresponds to Lemma `\label{lem:aux_lem_marina}`, Theorem `\label{th:B_LoRA_MARINA}`, and
Theorem `\label{th:B-LORA-MARINA-PL}` (`arXiv_p-lora.tex`,
lines 443–450 and 1976–2110).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2508_03820

section BernoulliLoraMARINA

open scoped Matrix.Norms.Frobenius

private lemma one_sub_mul_sub_quad_nonneg_marina {x K : ℝ} (hx : 0 ≤ x) (hK : 0 ≤ K)
    (h : x * (1 + √K) ≤ 1) : 0 ≤ 1 - x - K * x ^ 2 := by
  have hsq : K * x ^ 2 = (√K * x) * (√K * x) := by
    calc
      K * x ^ 2 = (√K * √K) * x ^ 2 := by rw [Real.mul_self_sqrt hK]
      _ = (√K * x) * (√K * x) := by ring
  have hs1 : √K * x ≤ 1 := by nlinarith [Real.sqrt_nonneg K]
  have hmul : (√K * x) * (√K * x) ≤ 1 * (√K * x) :=
    mul_le_mul_of_nonneg_right hs1 (mul_nonneg (Real.sqrt_nonneg K) hx)
  linarith

private lemma step_lyapunov_coeff_nonneg_marina {γ L C : ℝ} (hγ : 0 < γ) (hL : 0 < L)
    (hC : 0 ≤ C) (hγ_le : γ ≤ 1 / (L * (1 + √(2 * C)))) :
    0 ≤ 1 / (2 * γ) - L / 2 - C * γ * L ^ 2 := by
  have hden : 0 < L * (1 + √(2 * C)) := mul_pos hL (by positivity)
  have hx : γ * L * (1 + √(2 * C)) ≤ 1 := by
    have h1 := (le_div_iff₀ hden).mp hγ_le
    linarith
  have h0 := one_sub_mul_sub_quad_nonneg_marina (mul_nonneg hγ.le hL.le)
    (by positivity : 0 ≤ 2 * C) hx
  have halg : 1 / (2 * γ) - L / 2 - C * γ * L ^ 2 =
      (1 - γ * L - 2 * C * (γ * L) ^ 2) / (2 * γ) := by
    field_simp [hγ.ne']
  rw [halg]
  exact div_nonneg h0 (by positivity)

private lemma matMinEig_congr_marina {d : ℕ} [NeZero d] {H₁ H₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (heq : H₁ = H₂) :
    matMinEig H₁ h₁ = matMinEig H₂ h₂ := by
  subst heq; rfl

private lemma matMaxEig_congr_marina {d : ℕ} [NeZero d] {H₁ H₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (heq : H₁ = H₂) :
    matMaxEig H₁ h₁ = matMaxEig H₂ h₂ := by
  subst heq; rfl

private lemma lambdaMinP_congr_marina {m n : ℕ} [NeZero m] [NeZero n] (p : ℝ)
    {HB₁ HB₂ : Matrix (Fin m) (Fin m) ℝ} (hB₁ : HB₁.IsHermitian) (hB₂ : HB₂.IsHermitian)
    {HA₁ HA₂ : Matrix (Fin n) (Fin n) ℝ} (hA₁ : HA₁.IsHermitian) (hA₂ : HA₂.IsHermitian)
    (heqB : HB₁ = HB₂) (heqA : HA₁ = HA₂) :
    lambdaMinP p HB₁ hB₁ HA₁ hA₁ = lambdaMinP p HB₂ hB₂ HA₂ hA₂ := by
  rw [lambdaMinP_def, lambdaMinP_def, matMinEig_congr_marina hB₁ hB₂ heqB,
    matMinEig_congr_marina hA₁ hA₂ heqA]

private lemma lambdaMaxP_congr_marina {m n : ℕ} [NeZero m] [NeZero n] (p : ℝ)
    {HB₁ HB₂ : Matrix (Fin m) (Fin m) ℝ} (hB₁ : HB₁.IsHermitian) (hB₂ : HB₂.IsHermitian)
    {HA₁ HA₂ : Matrix (Fin n) (Fin n) ℝ} (hA₁ : HA₁.IsHermitian) (hA₂ : HA₂.IsHermitian)
    (heqB : HB₁ = HB₂) (heqA : HA₁ = HA₂) :
    lambdaMaxP p HB₁ hB₁ HA₁ hA₁ = lambdaMaxP p HB₂ hB₂ HA₂ hA₂ := by
  rw [lambdaMaxP_def, lambdaMaxP_def, matMaxEig_congr_marina hB₁ hB₂ heqB,
    matMaxEig_congr_marina hA₁ hA₂ heqA]

private lemma lambdaMaxP_nonneg_of_proj_marina {m n r : ℕ} [NeZero m] [NeZero n]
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

private lemma memLp_two_gradLoc_comp_marina {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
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

/-- Local client MARINA gradient estimator update rule (`\label{eq:est_marina_1}`). -/
def marinaLocalGradUpdate {m n : ℕ} {Ξ : Type*}
    (gradLoc : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (Q : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (gLocPrev wPrev wNext : Matrix (Fin m) (Fin n) ℝ) (s : Bool) (ξ : Ξ) :
    Matrix (Fin m) (Fin n) ℝ :=
  if s then gradLoc wNext else gLocPrev + Q ξ (gradLoc wNext - gradLoc wPrev)

theorem marinaLocalGradUpdate_def {m n : ℕ} {Ξ : Type*}
    (gradLoc : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (Q : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (gLocPrev wPrev wNext : Matrix (Fin m) (Fin n) ℝ) (s : Bool) (ξ : Ξ) :
    marinaLocalGradUpdate gradLoc Q gLocPrev wPrev wNext s ξ =
      if s then gradLoc wNext else gLocPrev + Q ξ (gradLoc wNext - gradLoc wPrev) :=
  rfl

/-- Server-averaged MARINA gradient estimator update (`\label{eq:est_marina_2}`). -/
def marinaGradUpdate {m n M : ℕ} {Ξ : Type*}
    (gradLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (Q : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (gLocPrev : Fin M → Matrix (Fin m) (Fin n) ℝ)
    (wPrev wNext : Matrix (Fin m) (Fin n) ℝ) (s : Bool) (ξ : Fin M → Ξ) :
    Matrix (Fin m) (Fin n) ℝ :=
  (M : ℝ)⁻¹ • ∑ l : Fin M,
    marinaLocalGradUpdate (gradLoc l) (Q l) (gLocPrev l) wPrev wNext s (ξ l)

theorem marinaGradUpdate_def {m n M : ℕ} {Ξ : Type*}
    (gradLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (Q : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (gLocPrev : Fin M → Matrix (Fin m) (Fin n) ℝ)
    (wPrev wNext : Matrix (Fin m) (Fin n) ℝ) (s : Bool) (ξ : Fin M → Ξ) :
    marinaGradUpdate gradLoc Q gLocPrev wPrev wNext s ξ =
      (M : ℝ)⁻¹ • ∑ l : Fin M,
        marinaLocalGradUpdate (gradLoc l) (Q l) (gLocPrev l) wPrev wNext s (ξ l) :=
  rfl

/-- Equivalent server-level MARINA gradient estimator step depending only on `gPrev` and
`(s, ξ)`. -/
def marinaServerStep {m n M : ℕ} {Ξ : Type*}
    (gradLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (Q : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (gPrev wPrev wNext : Matrix (Fin m) (Fin n) ℝ) (s : Bool) (ξ : Fin M → Ξ) :
    Matrix (Fin m) (Fin n) ℝ :=
  if s then finiteSumGrad gradLoc wNext
  else gPrev + (M : ℝ)⁻¹ • ∑ l : Fin M, Q l (ξ l) (gradLoc l wNext - gradLoc l wPrev)

theorem marinaServerStep_def {m n M : ℕ} {Ξ : Type*}
    (gradLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (Q : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (gPrev wPrev wNext : Matrix (Fin m) (Fin n) ℝ) (s : Bool) (ξ : Fin M → Ξ) :
    marinaServerStep gradLoc Q gPrev wPrev wNext s ξ =
      if s then finiteSumGrad gradLoc wNext
      else gPrev + (M : ℝ)⁻¹ • ∑ l : Fin M, Q l (ξ l) (gradLoc l wNext - gradLoc l wPrev) :=
  rfl

@[simp]
theorem marinaServerStep_true {m n M : ℕ} {Ξ : Type*}
    (gradLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (Q : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (gPrev wPrev wNext : Matrix (Fin m) (Fin n) ℝ) (ξ : Fin M → Ξ) :
    marinaServerStep gradLoc Q gPrev wPrev wNext true ξ = finiteSumGrad gradLoc wNext :=
  rfl

@[simp]
theorem marinaServerStep_false {m n M : ℕ} {Ξ : Type*}
    (gradLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (Q : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (gPrev wPrev wNext : Matrix (Fin m) (Fin n) ℝ) (ξ : Fin M → Ξ) :
    marinaServerStep gradLoc Q gPrev wPrev wNext false ξ =
      gPrev + (M : ℝ)⁻¹ • ∑ l : Fin M, Q l (ξ l) (gradLoc l wNext - gradLoc l wPrev) :=
  rfl

theorem marinaGradUpdate_eq_marinaServerStep {m n M : ℕ} {Ξ : Type*}
    (gradLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (Q : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (gLocPrev : Fin M → Matrix (Fin m) (Fin n) ℝ)
    (wPrev wNext : Matrix (Fin m) (Fin n) ℝ) (s : Bool) (ξ : Fin M → Ξ) :
    marinaGradUpdate gradLoc Q gLocPrev wPrev wNext s ξ =
      marinaServerStep gradLoc Q ((M : ℝ)⁻¹ • ∑ l : Fin M, gLocPrev l) wPrev wNext s ξ := by
  cases s
  · ext i j
    simp only [marinaGradUpdate_def, marinaLocalGradUpdate_def, marinaServerStep_false,
      ↓reduceIte, Bool.false_eq_true, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul, Finset.sum_add_distrib]
    ring
  · simp [marinaGradUpdate_def, marinaLocalGradUpdate_def, marinaServerStep_true,
      finiteSumGrad_def]

private lemma matMemLpTwo_unbiased_comp {Ω Ξ : Type*} {m𝒢 m₀ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (hm𝒢 : m𝒢 ≤ m₀)
    {m n : ℕ} {ωv : ℝ} {u : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hu_m : Measurable[m𝒢] u) (hu_lp : MatMemLpTwo u P)
    {η : Ω → Ξ} (hη : Measurable η)
    (hind : Indep (MeasurableSpace.comap η inferInstance) m𝒢 P)
    {Q : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hQ_m : Measurable (Function.uncurry Q))
    (hQ : Optimization.IsUnbiasedCompressor (matToEuclOp Q) (P.map η) ωv) :
    MatMemLpTwo (fun a ↦ Q (η a) (u a)) P := by
  have hu_amb : Measurable u := hu_m.mono hm𝒢 le_rfl
  have : IsProbabilityMeasure (P.map u) :=
    (Measure.isProbabilityMeasure_map_iff hu_amb.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map η) :=
    (Measure.isProbabilityMeasure_map_iff hη.aemeasurable).mpr inferInstance
  have hind_uη : IndepFun u η P := (indep_of_indep_of_le_right hind hu_m.comap_le).symm
  have hprod_map : P.map (fun a ↦ (u a, η a)) = (P.map u).prod (P.map η) :=
    (indepFun_iff_map_prod_eq_prod_map_map hu_amb.aemeasurable hη.aemeasurable).mp hind_uη
  have hmat_lp : MemLp (matToEucl m n) 2 (P.map u) :=
    (memLp_map_measure_iff ((measurable_matToEucl m n).stronglyMeasurable.aestronglyMeasurable)
      hu_amb.aemeasurable).mpr (matMemLpTwo_iff_memLp_matToEucl.mp hu_lp)
  have hQ_sm : StronglyMeasurable (Function.uncurry (matToEuclOp Q)) := by
    have hm : Measurable (Function.uncurry (matToEuclOp Q)) := by
      change Measurable (fun z : Ξ × EuclideanSpace ℝ (Fin m × Fin n) ↦
        matToEucl m n (Q z.1 ((matToEucl m n).symm z.2)))
      exact (measurable_matToEucl m n).comp
        (hQ_m.comp (measurable_fst.prodMk ((measurable_matToEucl_symm m n).comp measurable_snd)))
    exact hm.stronglyMeasurable
  have hprod_lp := hQ.memLp_prod_comp hQ_sm hmat_lp
  have hprod_eq : (fun p : Matrix (Fin m) (Fin n) ℝ × Ξ ↦
        matToEuclOp Q p.2 (matToEucl m n p.1)) =
      fun p ↦ matToEucl m n (Q p.2 p.1) := by
    funext p; rw [matToEuclOp_apply]
  rw [hprod_eq, ← hprod_map] at hprod_lp
  have hp_lp : MemLp (fun a ↦ matToEucl m n (Q (η a) (u a))) 2 P :=
    (memLp_map_measure_iff hprod_lp.aestronglyMeasurable
      (hu_amb.prodMk hη).aemeasurable).mp hprod_lp
  exact matMemLpTwo_iff_memLp_matToEucl.mpr hp_lp

private lemma measurable_marinaServerStep {m n M : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {L : ℝ}
    {fLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmoothLoc : ∀ l : Fin M, TauCeti.HasLipschitzGrad L (fLoc l) (gradLoc l))
    {Q : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hQ_m : ∀ l : Fin M, Measurable (Function.uncurry (Q l))) :
    Measurable (fun z : (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ×
      Matrix (Fin m) (Fin n) ℝ) × (Bool × (Fin M → Ξ)) ↦
      marinaServerStep gradLoc Q z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2) := by
  let S := (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ×
    Matrix (Fin m) (Fin n) ℝ) × (Bool × (Fin M → Ξ))
  have hbranchT : Measurable (fun z : S ↦ finiteSumGrad gradLoc z.1.2.2) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    change Measurable (fun z : S ↦ ((M : ℝ)⁻¹ • ∑ l : Fin M, gradLoc l z.1.2.2) i j)
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ ↦ ?_)
    exact (Matrix.measurable_apply (i := i) (j := j)).comp
      ((measurable_of_hasLipschitzGrad (hsmoothLoc l)).2.comp measurable_fst.snd.snd)
  have hbranchF : Measurable (fun z : S ↦
      z.1.1 + (M : ℝ)⁻¹ • ∑ l : Fin M,
        Q l (z.2.2 l) (gradLoc l z.1.2.2 - gradLoc l z.1.2.1)) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_fst.fst).add
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ ↦ ?_))
    have hgl : Measurable (gradLoc l) := (measurable_of_hasLipschitzGrad (hsmoothLoc l)).2
    have hdiff : Measurable (fun z : S ↦ gradLoc l z.1.2.2 - gradLoc l z.1.2.1) := by
      refine measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ ?_
      exact ((Matrix.measurable_apply (i := a) (j := b)).comp
          (hgl.comp measurable_fst.snd.snd)).sub
        ((Matrix.measurable_apply (i := a) (j := b)).comp (hgl.comp measurable_fst.snd.fst))
    have hpair : Measurable (fun z : S ↦ (z.2.2 l, gradLoc l z.1.2.2 - gradLoc l z.1.2.1)) :=
      ((measurable_pi_apply l).comp measurable_snd.snd).prodMk hdiff
    exact (Matrix.measurable_apply (i := i) (j := j)).comp ((hQ_m l).comp hpair)
  exact Measurable.ite (measurableSet_eq_fun measurable_snd.fst measurable_const)
    hbranchT hbranchF

private lemma matMemLpTwo_marinaServerStep {Ω Ξ : Type*} {m𝒢 m₀ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (hm𝒢 : m𝒢 ≤ m₀)
    {m n M : ℕ} {L ωv : ℝ}
    {fLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmoothLoc : ∀ l : Fin M, TauCeti.HasLipschitzGrad L (fLoc l) (gradLoc l))
    {gPrev wPrev wNext : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hwPrev_m : Measurable[m𝒢] wPrev) (hwNext_m : Measurable[m𝒢] wNext)
    (hgPrev_lp : MatMemLpTwo gPrev P) (hwPrev_lp : MatMemLpTwo wPrev P)
    (hwNext_lp : MatMemLpTwo wNext P)
    {s : Ω → Bool} {ξ : Ω → (Fin M → Ξ)} (hξ : Measurable ξ)
    {μ : Fin M → Measure Ξ} [∀ l, IsProbabilityMeasure (μ l)]
    (hξ_pi : P.map ξ = Measure.pi μ)
    (hind_ξ : Indep (MeasurableSpace.comap ξ inferInstance) m𝒢 P)
    {Q : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hQ_m : ∀ l : Fin M, Measurable (Function.uncurry (Q l)))
    (hQ : ∀ l : Fin M, Optimization.IsUnbiasedCompressor (matToEuclOp (Q l)) (μ l) ωv)
    {gNext : Ω → Matrix (Fin m) (Fin n) ℝ} (hgNext_m : Measurable gNext)
    (hgNext_eq : ∀ ω, gNext ω =
      marinaServerStep gradLoc Q (gPrev ω) (wPrev ω) (wNext ω) (s ω) (ξ ω)) :
    MatMemLpTwo gNext P := by
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · have h0 : ∀ ω, gNext ω = finiteSumGrad gradLoc (wNext ω) ∨ gNext ω = gPrev ω := fun ω ↦ by
      rw [hgNext_eq ω]
      cases s ω <;> simp [marinaServerStep]
    intro i j
    have hae : AEStronglyMeasurable (fun ω ↦ gNext ω i j) P :=
      ((Matrix.measurable_apply (i := i) (j := j)).comp hgNext_m).stronglyMeasurable
        |>.aestronglyMeasurable
    have hdom : MemLp (fun ω ↦ ‖(0 : Matrix (Fin m) (Fin n) ℝ) i j‖ + ‖gPrev ω i j‖) 2 P :=
      (memLp_const _).add (hgPrev_lp i j).norm
    refine hdom.mono hae (ae_of_all P fun ω ↦ ?_)
    have hnn : 0 ≤ ‖(0 : Matrix (Fin m) (Fin n) ℝ) i j‖ + ‖gPrev ω i j‖ :=
      add_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    rcases h0 ω with h | h
    · rw [h]; simp [finiteSumGrad_def]
    · rw [h]; linarith [norm_nonneg ((0 : Matrix (Fin m) (Fin n) ℝ) i j)]
  · have : NeZero M := ⟨hMpos.ne'⟩
    rw [matMemLpTwo_iff_memLp_matToEucl]
    have hs_sum := hasLipschitzGrad_finiteSum hsmoothLoc
    have hgrad_lp := memLp_two_gradLoc_comp_marina hs_sum hwNext_lp
    have hterm_lp : ∀ l : Fin M,
        MatMemLpTwo (fun ω ↦ Q l (ξ ω l) (gradLoc l (wNext ω) - gradLoc l (wPrev ω))) P :=
      fun l ↦ by
        have hgl : Measurable (gradLoc l) := (measurable_of_hasLipschitzGrad (hsmoothLoc l)).2
        have hsub_mat : Measurable
            (fun p : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ↦
              gradLoc l p.1 - gradLoc l p.2) := by
          refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
          exact ((Matrix.measurable_apply (i := i) (j := j)).comp (hgl.comp measurable_fst)).sub
            ((Matrix.measurable_apply (i := i) (j := j)).comp (hgl.comp measurable_snd))
        have hd_m : Measurable[m𝒢] (fun ω ↦ gradLoc l (wNext ω) - gradLoc l (wPrev ω)) :=
          hsub_mat.comp (hwNext_m.prodMk hwPrev_m)
        have hn_lp := memLp_two_gradLoc_comp_marina (hsmoothLoc l) hwNext_lp
        have hp_lp := memLp_two_gradLoc_comp_marina (hsmoothLoc l) hwPrev_lp
        have hd_lp : MatMemLpTwo (fun ω ↦ gradLoc l (wNext ω) - gradLoc l (wPrev ω)) P :=
          fun i j ↦ (hn_lp i j).sub (hp_lp i j)
        have hξ_l : Measurable (fun ω ↦ ξ ω l) := (measurable_pi_apply l).comp hξ
        have hmap_l : P.map (fun ω ↦ ξ ω l) = μ l := by
          have hcomp : (fun ω ↦ ξ ω l) = Function.eval l ∘ ξ := rfl
          rw [hcomp, ← Measure.map_map (measurable_pi_apply l) hξ, hξ_pi,
            (measurePreserving_eval μ l).map_eq]
        have hind_l : Indep (MeasurableSpace.comap (fun ω ↦ ξ ω l) inferInstance) m𝒢 P := by
          refine indep_of_indep_of_le_left hind_ξ ?_
          change MeasurableSpace.comap (Function.eval l ∘ ξ) inferInstance ≤ _
          rw [← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono (measurable_pi_apply l).comap_le
        exact matMemLpTwo_unbiased_comp hm𝒢 hd_m hd_lp hξ_l hind_l (hQ_m l)
          (hmap_l.symm ▸ hQ l)
    have hfalse_lp : MatMemLpTwo (fun ω ↦
        gPrev ω + (M : ℝ)⁻¹ • ∑ l : Fin M,
          Q l (ξ ω l) (gradLoc l (wNext ω) - gradLoc l (wPrev ω))) P := fun i j ↦ by
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      exact (hgPrev_lp i j).add
        ((memLp_finsetSum Finset.univ fun l _ ↦ hterm_lp l i j).const_mul (M : ℝ)⁻¹)
    have hT_e := (matMemLpTwo_iff_memLp_matToEucl.mp hgrad_lp).norm
    have hF_e := (matMemLpTwo_iff_memLp_matToEucl.mp hfalse_lp).norm
    have hdom : MemLp (fun ω ↦ ‖matToEucl m n (finiteSumGrad gradLoc (wNext ω))‖ +
        ‖matToEucl m n (gPrev ω + (M : ℝ)⁻¹ • ∑ l : Fin M,
          Q l (ξ ω l) (gradLoc l (wNext ω) - gradLoc l (wPrev ω)))‖) 2 P :=
      hT_e.add hF_e
    have hae : AEStronglyMeasurable (fun ω ↦ matToEucl m n (gNext ω)) P :=
      ((measurable_matToEucl m n).comp hgNext_m).stronglyMeasurable.aestronglyMeasurable
    refine hdom.mono hae (ae_of_all P fun ω ↦ ?_)
    have hnn : 0 ≤ ‖matToEucl m n (finiteSumGrad gradLoc (wNext ω))‖ +
        ‖matToEucl m n (gPrev ω + (M : ℝ)⁻¹ • ∑ l : Fin M,
          Q l (ξ ω l) (gradLoc l (wNext ω) - gradLoc l (wPrev ω)))‖ :=
      add_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [norm_matToEucl, Real.norm_of_nonneg hnn, norm_matToEucl, norm_matToEucl, hgNext_eq ω]
    cases s ω
    · simp only [marinaServerStep_false]
      linarith [norm_nonneg (finiteSumGrad gradLoc (wNext ω))]
    · simp only [marinaServerStep_true]
      linarith [norm_nonneg (gPrev ω + (M : ℝ)⁻¹ • ∑ l : Fin M,
        Q l (ξ ω l) (gradLoc l (wNext ω) - gradLoc l (wPrev ω)))]

/-- Pointwise expectation bound for one `MARINA` gradient estimator update step
(`\label{lem:aux_lem_marina}`). -/
theorem marina_est_error_pointwise {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {m n M : ℕ} [NeZero M] {L ωv q : ℝ}
    {fLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmoothLoc : ∀ l : Fin M, TauCeti.HasLipschitzGrad L (fLoc l) (gradLoc l))
    {s : Ω → Bool} (hs : Measurable s) {ξ : Ω → (Fin M → Ξ)} (hξ : Measurable ξ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hps : P.map s = bernoulliBoolMeasure q hq0 hq1)
    {μ : Fin M → Measure Ξ} [∀ l, IsProbabilityMeasure (μ l)]
    (hξ_pi : P.map ξ = Measure.pi μ) (hs_ξ : IndepFun s ξ P)
    {Q : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hQ_m : ∀ l : Fin M, Measurable (Function.uncurry (Q l)))
    (hQ : ∀ l : Fin M, Optimization.IsUnbiasedCompressor (matToEuclOp (Q l)) (μ l) ωv)
    (gPrev wPrev wNext : Matrix (Fin m) (Fin n) ℝ) :
    ∫ ω', ‖marinaServerStep gradLoc Q gPrev wPrev wNext (s ω') (ξ ω') -
        finiteSumGrad gradLoc wNext‖ ^ 2 ∂P ≤
      (1 - q) * ‖gPrev - finiteSumGrad gradLoc wPrev‖ ^ 2 +
        (1 - q) * (ωv * L ^ 2 / M) * ‖wNext - wPrev‖ ^ 2 := by
  let grad := finiteSumGrad gradLoc
  let P_w : Measure (Fin M → Ξ) := Measure.pi μ
  let Y : Ω → Bool × (Fin M → Ξ) := fun ω' ↦ (s ω', ξ ω')
  have hY : Measurable Y := hs.prodMk hξ
  have hY_map : P.map Y = (bernoulliBoolMeasure q hq0 hq1).prod P_w := by
    have hp := (indepFun_iff_map_prod_eq_prod_map_map hs.aemeasurable hξ.aemeasurable).mp hs_ξ
    rw [hps, hξ_pi] at hp
    exact hp
  let d : Fin M → Matrix (Fin m) (Fin n) ℝ := fun l ↦ gradLoc l wNext - gradLoc l wPrev
  let φ : Bool × (Fin M → Ξ) → ℝ := fun z ↦
    ‖marinaServerStep gradLoc Q gPrev wPrev wNext z.1 z.2 - grad wNext‖ ^ 2
  have hstep_m : Measurable (fun z : Bool × (Fin M → Ξ) ↦
      marinaServerStep gradLoc Q gPrev wPrev wNext z.1 z.2) :=
    (measurable_marinaServerStep hsmoothLoc hQ_m).comp
      ((measurable_const (a := (gPrev, wPrev, wNext))).prodMk measurable_id)
  have hφ_m : Measurable φ := by
    have hcomp : φ = fun z ↦ ‖matToEucl m n
        (marinaServerStep gradLoc Q gPrev wPrev wNext z.1 z.2 - grad wNext)‖ ^ 2 := by
      funext z; rw [norm_matToEucl]
    rw [hcomp]
    refine (continuous_norm.pow 2).measurable.comp ((measurable_matToEucl m n).comp ?_)
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    exact ((Matrix.measurable_apply (i := i) (j := j)).comp hstep_m).sub measurable_const
  have hmap_int : ∫ ω', φ (Y ω') ∂P =
      ∫ z : Bool × (Fin M → Ξ), φ z ∂((bernoulliBoolMeasure q hq0 hq1).prod P_w) := by
    rw [← hY_map]
    exact (integral_map hY.aemeasurable hφ_m.stronglyMeasurable.aestronglyMeasurable).symm
  have hfalse_lp : MatMemLpTwo (fun x : Fin M → Ξ ↦
      marinaServerStep gradLoc Q gPrev wPrev wNext false x - grad wNext) P_w := by
    have havg_lp := matMemLpTwo_pi_avg_unbiased hQ d
    intro i j
    have heq : (fun x : Fin M → Ξ ↦
          (marinaServerStep gradLoc Q gPrev wPrev wNext false x - grad wNext) i j) =
        fun x ↦ gPrev i j + ((M : ℝ)⁻¹ • ∑ l : Fin M, Q l (x l) (d l)) i j -
          grad wNext i j := by
      funext x
      simp [marinaServerStep_false, d]
    rw [heq]
    exact ((memLp_const _).add (havg_lp i j)).sub (memLp_const _)
  have hslice_int : ∀ b : Bool, Integrable (fun x : Fin M → Ξ ↦ φ (b, x)) P_w := fun b ↦ by
    cases b
    · exact hfalse_lp.integrable_norm_sq
    · have h0 : (fun x : Fin M → Ξ ↦ φ (true, x)) = fun _ ↦ 0 := by
        funext x; dsimp only [φ, grad]; simp
      rw [h0]
      exact integrable_zero _ _ _
  have hφ_int_prod : Integrable φ ((bernoulliBoolMeasure q hq0 hq1).prod P_w) := by
    refine (integrable_prod_iff hφ_m.stronglyMeasurable.aestronglyMeasurable).mpr
      ⟨ae_of_all _ hslice_int, ?_⟩
    exact Integrable.of_finite
  have hprod : ∫ z : Bool × (Fin M → Ξ), φ z ∂((bernoulliBoolMeasure q hq0 hq1).prod P_w) =
      q * (∫ x : Fin M → Ξ, φ (true, x) ∂P_w) +
        (1 - q) * (∫ x : Fin M → Ξ, φ (false, x) ∂P_w) := by
    rw [integral_prod φ hφ_int_prod, integral_bernoulliBoolMeasure]
    simp [smul_eq_mul]
  have htrue : ∫ x : Fin M → Ξ, φ (true, x) ∂P_w = 0 := by
    dsimp only [φ, grad]; simp
  let u : Matrix (Fin m) (Fin n) ℝ := gPrev - grad wPrev
  let dBar : Matrix (Fin m) (Fin n) ℝ := (M : ℝ)⁻¹ • ∑ l : Fin M, d l
  let err : (Fin M → Ξ) → Matrix (Fin m) (Fin n) ℝ :=
    fun x ↦ (M : ℝ)⁻¹ • ∑ l : Fin M, Q l (x l) (d l) - dBar
  have hdBar_eq : dBar = grad wNext - grad wPrev := by
    dsimp only [dBar, grad, d]
    rw [finiteSumGrad_def, finiteSumGrad_def, Finset.sum_sub_distrib, smul_sub]
  have hfalse : ∫ x : Fin M → Ξ, φ (false, x) ∂P_w ≤
      ‖u‖ ^ 2 + (ωv * L ^ 2 / M) * ‖wNext - wPrev‖ ^ 2 := by
    have herr_split : ∀ x : Fin M → Ξ,
        marinaServerStep gradLoc Q gPrev wPrev wNext false x - grad wNext = u + err x := by
      intro x
      rw [marinaServerStep_false]
      have hbar_sub : grad wNext = grad wPrev + dBar := by rw [hdBar_eq]; abel
      rw [hbar_sub]
      dsimp only [u, err]
      abel
    have hexp : ∀ x : Fin M → Ξ, φ (false, x) = ‖u‖ ^ 2 + 2 * ⟪u, err x⟫_ℝ + ‖err x‖ ^ 2 :=
      fun x ↦ by
        dsimp only [φ]
        rw [herr_split x, norm_add_sq_real]
    have herr_lp : MatMemLpTwo err P_w := by
      have havg_lp := matMemLpTwo_pi_avg_unbiased hQ d
      intro i j
      exact (havg_lp i j).sub (memLp_const _)
    have herr_int : MatIntegrable err P_w := herr_lp.matIntegrable
    have herr_bar0 : matIntegral err P_w = 0 := by
      have havg_bar := matIntegral_pi_avg_unbiased hQ d
      have havg_lp := matMemLpTwo_pi_avg_unbiased hQ d
      ext i j
      rw [matIntegral_apply, Matrix.zero_apply]
      have hi : ∫ x : Fin M → Ξ, ((M : ℝ)⁻¹ • ∑ l : Fin M, Q l (x l) (d l) - dBar) i j ∂P_w =
          (∫ x, ((M : ℝ)⁻¹ • ∑ l : Fin M, Q l (x l) (d l)) i j ∂P_w) -
            ∫ _ : Fin M → Ξ, dBar i j ∂P_w :=
        integral_sub (havg_lp.matIntegrable i j) (integrable_const _)
      have hq : ∫ x : Fin M → Ξ, ((M : ℝ)⁻¹ • ∑ l : Fin M, Q l (x l) (d l)) i j ∂P_w =
          dBar i j :=
        congrFun (congrFun havg_bar i) j
      change ∫ x : Fin M → Ξ, ((M : ℝ)⁻¹ • ∑ l : Fin M, Q l (x l) (d l) - dBar) i j ∂P_w = 0
      rw [hi, hq, integral_const, probReal_univ, one_smul, sub_self]
    have hi1 : Integrable (fun _ : Fin M → Ξ ↦ ‖u‖ ^ 2) P_w := integrable_const _
    have hi2 : Integrable (fun x : Fin M → Ξ ↦ 2 * ⟪u, err x⟫_ℝ) P_w := by
      have hcomp : (fun x : Fin M → Ξ ↦ ⟪u, err x⟫_ℝ) =
          fun x ↦ (innerSL ℝ (matToEucl m n u)) (matToEucl m n (err x)) :=
        funext fun x ↦ (inner_matToEucl u (err x)).symm
      have hinn : Integrable (fun x : Fin M → Ξ ↦ ⟪u, err x⟫_ℝ) P_w := by
        rw [hcomp]
        exact (innerSL ℝ (matToEucl m n u)).integrable_comp
          (matIntegrable_iff_integrable_matToEucl.mp herr_int)
      exact hinn.const_mul 2
    have hi3 : Integrable (fun x : Fin M → Ξ ↦ ‖err x‖ ^ 2) P_w := herr_lp.integrable_norm_sq
    simp_rw [hexp]
    have hs1 : ∫ x : Fin M → Ξ, (‖u‖ ^ 2 + 2 * ⟪u, err x⟫_ℝ + ‖err x‖ ^ 2) ∂P_w =
        (∫ x : Fin M → Ξ, (‖u‖ ^ 2 + 2 * ⟪u, err x⟫_ℝ) ∂P_w) +
          ∫ x : Fin M → Ξ, ‖err x‖ ^ 2 ∂P_w :=
      integral_add (hi1.add hi2) hi3
    have hs2 : ∫ x : Fin M → Ξ, (‖u‖ ^ 2 + 2 * ⟪u, err x⟫_ℝ) ∂P_w =
        (∫ _ : Fin M → Ξ, ‖u‖ ^ 2 ∂P_w) + ∫ x : Fin M → Ξ, 2 * ⟪u, err x⟫_ℝ ∂P_w :=
      integral_add hi1 hi2
    rw [hs1, hs2, integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_inner_left_matIntegral u herr_int, herr_bar0, inner_zero_right, mul_zero,
      add_zero]
    have hvar_err : ∫ x : Fin M → Ξ, ‖err x‖ ^ 2 ∂P_w ≤
        (ωv / (M : ℝ) ^ 2) * ∑ l : Fin M, ‖d l‖ ^ 2 := by
      have heq : (fun x : Fin M → Ξ ↦ ‖err x‖ ^ 2) =
          fun x ↦ ‖(M : ℝ)⁻¹ • ∑ l : Fin M, (Q l (x l) (d l) - d l)‖ ^ 2 := by
        funext x
        have herr_x : err x = (M : ℝ)⁻¹ • ∑ l : Fin M, (Q l (x l) (d l) - d l) := by
          dsimp only [err, dBar]
          rw [← smul_sub, ← Finset.sum_sub_distrib]
        rw [herr_x]
      rw [heq]
      exact integral_pi_avg_unbiased_norm_sub_sq_le hQ d
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
    have hsum_d : ∑ l : Fin M, ‖d l‖ ^ 2 ≤ (M : ℝ) * L ^ 2 * ‖wNext - wPrev‖ ^ 2 := by
      calc
        ∑ l : Fin M, ‖d l‖ ^ 2
            ≤ ∑ _l : Fin M, L ^ 2 * ‖wNext - wPrev‖ ^ 2 := by
              refine Finset.sum_le_sum fun l _ ↦ ?_
              have hlip := (hsmoothLoc l).lipschitz wNext wPrev
              have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
              rwa [mul_pow] at hsq
        _ = (M : ℝ) * L ^ 2 * ‖wNext - wPrev‖ ^ 2 := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    have hω_mul : (ωv / (M : ℝ) ^ 2) * ∑ l : Fin M, ‖d l‖ ^ 2 ≤
        (ωv * L ^ 2 / M) * ‖wNext - wPrev‖ ^ 2 := by
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · have h0 : ∀ V : Matrix (Fin 0) (Fin n) ℝ, V = 0 := fun V ↦ Subsingleton.elim V 0
        simp [h0 (wNext - wPrev), fun l ↦ h0 (d l)]
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · have h0 : ∀ V : Matrix (Fin m) (Fin 0) ℝ, V = 0 := fun V ↦ Subsingleton.elim V 0
        simp [h0 (wNext - wPrev), fun l ↦ h0 (d l)]
      have : NeZero m := ⟨hm0.ne'⟩
      have : NeZero n := ⟨hn0.ne'⟩
      have : Nontrivial (EuclideanSpace ℝ (Fin m × Fin n)) := by
        refine ⟨⟨PiLp.single 2 ((0 : Fin m), (0 : Fin n)) (1 : ℝ), 0, fun h ↦ ?_⟩⟩
        have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin m × Fin n) ↦ x.ofLp (0, 0)) h
        simp at h0
      have hω : 0 ≤ ωv := (hQ 0).nonneg
      calc
        (ωv / (M : ℝ) ^ 2) * ∑ l : Fin M, ‖d l‖ ^ 2
            ≤ (ωv / (M : ℝ) ^ 2) * ((M : ℝ) * L ^ 2 * ‖wNext - wPrev‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_d (by positivity)
        _ = (ωv * L ^ 2 / M) * ‖wNext - wPrev‖ ^ 2 := by
              field_simp [hMpos.ne']
    linarith
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  change ∫ ω', φ (Y ω') ∂P ≤ _
  rw [hmap_int, hprod, htrue, mul_zero, zero_add]
  have hmul := mul_le_mul_of_nonneg_left hfalse h1q
  dsimp only [u] at hmul
  linarith

/-- Filtered conditional expectation bound for one `MARINA` gradient update step. -/
theorem marina_est_error_condExp_ae_le {Ω Ξ : Type*} {m𝒢 m₀ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (hm𝒢 : m𝒢 ≤ m₀)
    {m n M : ℕ} [NeZero M] {L ωv q : ℝ}
    {fLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmoothLoc : ∀ l : Fin M, TauCeti.HasLipschitzGrad L (fLoc l) (gradLoc l))
    {gPrev wPrev wNext : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hgPrev_m : Measurable[m𝒢] gPrev) (hwPrev_m : Measurable[m𝒢] wPrev)
    (hwNext_m : Measurable[m𝒢] wNext)
    (hgPrev_lp : MatMemLpTwo gPrev P) (hwPrev_lp : MatMemLpTwo wPrev P)
    (hwNext_lp : MatMemLpTwo wNext P)
    {s : Ω → Bool} (hs : Measurable s) {ξ : Ω → (Fin M → Ξ)} (hξ : Measurable ξ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hps : P.map s = bernoulliBoolMeasure q hq0 hq1)
    {μ : Fin M → Measure Ξ} [∀ l, IsProbabilityMeasure (μ l)]
    (hξ_pi : P.map ξ = Measure.pi μ) (hs_ξ : IndepFun s ξ P)
    {Q : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hQ_m : ∀ l : Fin M, Measurable (Function.uncurry (Q l)))
    (hQ : ∀ l : Fin M, Optimization.IsUnbiasedCompressor (matToEuclOp (Q l)) (μ l) ωv)
    (hind : Indep (MeasurableSpace.comap (fun ω' ↦ (s ω', ξ ω')) inferInstance) m𝒢 P) :
    P[fun ω' ↦ ‖marinaServerStep gradLoc Q (gPrev ω') (wPrev ω') (wNext ω')
        (s ω') (ξ ω') - finiteSumGrad gradLoc (wNext ω')‖ ^ 2 | m𝒢] ≤ᵐ[P]
      fun ω' ↦ (1 - q) * ‖gPrev ω' - finiteSumGrad gradLoc (wPrev ω')‖ ^ 2 +
        (1 - q) * (ωv * L ^ 2 / M) * ‖wNext ω' - wPrev ω'‖ ^ 2 := by
  let grad := finiteSumGrad gradLoc
  let X : Ω → Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ×
      Matrix (Fin m) (Fin n) ℝ := fun ω' ↦ (gPrev ω', wPrev ω', wNext ω')
  let Y : Ω → Bool × (Fin M → Ξ) := fun ω' ↦ (s ω', ξ ω')
  have hX : Measurable[m𝒢] X := hgPrev_m.prodMk (hwPrev_m.prodMk hwNext_m)
  have hY : Measurable Y := hs.prodMk hξ
  let S := (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ×
    Matrix (Fin m) (Fin n) ℝ) × (Bool × (Fin M → Ξ))
  let φ : S → ℝ := fun z ↦
    ‖marinaServerStep gradLoc Q z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2 - grad z.1.2.2‖ ^ 2
  have hsum_m : Measurable grad :=
    (measurable_of_hasLipschitzGrad (hasLipschitzGrad_finiteSum hsmoothLoc)).2
  have hupd_m := measurable_marinaServerStep hsmoothLoc hQ_m
  have hφ_m : Measurable φ := by
    have hcomp : φ = fun z ↦ ‖matToEucl m n
        (marinaServerStep gradLoc Q z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2 - grad z.1.2.2)‖ ^ 2 := by
      funext z; rw [norm_matToEucl]
    rw [hcomp]
    refine (continuous_norm.pow 2).measurable.comp ((measurable_matToEucl m n).comp ?_)
    refine measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ ?_
    exact ((Matrix.measurable_apply (i := a) (j := b)).comp hupd_m).sub
      ((Matrix.measurable_apply (i := a) (j := b)).comp (hsum_m.comp measurable_fst.snd.snd))
  let gNext : Ω → Matrix (Fin m) (Fin n) ℝ := fun ω' ↦
    marinaServerStep gradLoc Q (gPrev ω') (wPrev ω') (wNext ω') (s ω') (ξ ω')
  have hgNext_m : Measurable gNext := hupd_m.comp (((hX.mono hm𝒢 le_rfl)).prodMk hY)
  have hind_ξ : Indep (MeasurableSpace.comap ξ inferInstance) m𝒢 P := by
    refine indep_of_indep_of_le_left hind ?_
    change MeasurableSpace.comap (Prod.snd ∘ fun ω' ↦ (s ω', ξ ω')) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_snd.comap_le
  have hgNext_lp : MatMemLpTwo gNext P :=
    matMemLpTwo_marinaServerStep hm𝒢 hsmoothLoc hwPrev_m hwNext_m hgPrev_lp hwPrev_lp hwNext_lp
      hξ hξ_pi hind_ξ hQ_m hQ hgNext_m (fun _ ↦ rfl)
  have hgradNext_lp : MatMemLpTwo (fun ω' ↦ grad (wNext ω')) P :=
    memLp_two_gradLoc_comp_marina (hasLipschitzGrad_finiteSum hsmoothLoc) hwNext_lp
  have hint : Integrable (fun ω' ↦ φ (X ω', Y ω')) P :=
    MatMemLpTwo.integrable_norm_sq (fun i j ↦ (hgNext_lp i j).sub (hgradNext_lp i j))
  have hmap_s : (P.map Y).map Prod.fst = bernoulliBoolMeasure q hq0 hq1 := by
    rw [Measure.map_map measurable_fst hY]; exact hps
  have hmap_ξ : (P.map Y).map Prod.snd = Measure.pi μ := by
    rw [Measure.map_map measurable_snd hY]; exact hξ_pi
  have hmap_indep : IndepFun (Prod.fst : Bool × (Fin M → Ξ) → Bool) Prod.snd (P.map Y) := by
    have hm12 : Measurable (fun z : Bool × (Fin M → Ξ) ↦ (z.1, z.2)) :=
      measurable_fst.prodMk measurable_snd
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, Measure.map_map hm12 hY, Measure.map_map measurable_fst hY,
      Measure.map_map measurable_snd hY]
    exact (indepFun_iff_map_prod_eq_prod_map_map hs.aemeasurable hξ.aemeasurable).mp hs_ξ
  exact condExp_comp_ae_le_of_indep hm𝒢 hX hY hind hφ_m.stronglyMeasurable hint fun x ↦
    marina_est_error_pointwise hsmoothLoc measurable_fst measurable_snd hq0 hq1 hmap_s hmap_ξ
      hmap_indep hQ_m hQ x.1 x.2.1 x.2.2

/-- Lemma `\label{lem:aux_lem_marina}`: unconditional `MARINA` gradient estimator variance
recursion. -/
theorem marina_est_error_le {Ω Ξ : Type*} {m𝒢 m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (hm𝒢 : m𝒢 ≤ m₀)
    {m n M : ℕ} [NeZero M] {L ωv q : ℝ}
    {fLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmoothLoc : ∀ l : Fin M, TauCeti.HasLipschitzGrad L (fLoc l) (gradLoc l))
    {gPrev wPrev wNext : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hgPrev_m : Measurable[m𝒢] gPrev) (hwPrev_m : Measurable[m𝒢] wPrev)
    (hwNext_m : Measurable[m𝒢] wNext)
    (hgPrev_lp : MatMemLpTwo gPrev P) (hwPrev_lp : MatMemLpTwo wPrev P)
    (hwNext_lp : MatMemLpTwo wNext P)
    {s : Ω → Bool} (hs : Measurable s) {ξ : Ω → (Fin M → Ξ)} (hξ : Measurable ξ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hps : P.map s = bernoulliBoolMeasure q hq0 hq1)
    {μ : Fin M → Measure Ξ} [∀ l, IsProbabilityMeasure (μ l)]
    (hξ_pi : P.map ξ = Measure.pi μ) (hs_ξ : IndepFun s ξ P)
    {Q : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hQ_m : ∀ l : Fin M, Measurable (Function.uncurry (Q l)))
    (hQ : ∀ l : Fin M, Optimization.IsUnbiasedCompressor (matToEuclOp (Q l)) (μ l) ωv)
    (hind : Indep (MeasurableSpace.comap (fun ω' ↦ (s ω', ξ ω')) inferInstance) m𝒢 P) :
    ∫ ω', ‖marinaServerStep gradLoc Q (gPrev ω') (wPrev ω') (wNext ω') (s ω') (ξ ω') -
        finiteSumGrad gradLoc (wNext ω')‖ ^ 2 ∂P ≤
      (1 - q) * ∫ ω', ‖gPrev ω' - finiteSumGrad gradLoc (wPrev ω')‖ ^ 2 ∂P +
        (1 - q) * (ωv * L ^ 2 / M) * ∫ ω', ‖wNext ω' - wPrev ω'‖ ^ 2 ∂P := by
  have hae := marina_est_error_condExp_ae_le hm𝒢 hsmoothLoc hgPrev_m hwPrev_m hwNext_m
    hgPrev_lp hwPrev_lp hwNext_lp hs hξ hq0 hq1 hps hξ_pi hs_ξ hQ_m hQ hind
  have hs_sum := hasLipschitzGrad_finiteSum hsmoothLoc
  have hgradPrev_lp := memLp_two_gradLoc_comp_marina hs_sum hwPrev_lp
  have hdiffG_sq : Integrable (fun ω' ↦ ‖gPrev ω' - finiteSumGrad gradLoc (wPrev ω')‖ ^ 2) P :=
    MatMemLpTwo.integrable_norm_sq (fun i j ↦ (hgPrev_lp i j).sub (hgradPrev_lp i j))
  have hdiffW_sq : Integrable (fun ω' ↦ ‖wNext ω' - wPrev ω'‖ ^ 2) P :=
    MatMemLpTwo.integrable_norm_sq (fun i j ↦ (hwNext_lp i j).sub (hwPrev_lp i j))
  have hrhs_int : Integrable (fun ω' ↦
      (1 - q) * ‖gPrev ω' - finiteSumGrad gradLoc (wPrev ω')‖ ^ 2 +
        (1 - q) * (ωv * L ^ 2 / M) * ‖wNext ω' - wPrev ω'‖ ^ 2) P :=
    (hdiffG_sq.const_mul (1 - q)).add (hdiffW_sq.const_mul ((1 - q) * (ωv * L ^ 2 / M)))
  have hmono := integral_mono_ae integrable_condExp hrhs_int hae
  rw [integral_condExp hm𝒢, integral_add (hdiffG_sq.const_mul (1 - q))
    (hdiffW_sq.const_mul ((1 - q) * (ωv * L ^ 2 / M))), integral_const_mul,
    integral_const_mul] at hmono
  exact hmono

private lemma marina_G_succ_eq_serverStep {m n M : ℕ} {Ω Ξ : Type*}
    {gradLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {Q : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {W G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ}
    {G_loc : ℕ → Fin M → Ω → Matrix (Fin m) (Fin n) ℝ}
    {s : ℕ → Ω → Bool} {ξ : ℕ → Ω → (Fin M → Ξ)}
    (hG_avg : ∀ t ω', G t ω' = (M : ℝ)⁻¹ • ∑ l : Fin M, G_loc t l ω')
    (hG_loc_step : ∀ t (l : Fin M) ω', G_loc (t + 1) l ω' =
      marinaLocalGradUpdate (gradLoc l) (Q l) (G_loc t l ω') (W t ω') (W (t + 1) ω')
        (s t ω') (ξ t ω' l))
    (t : ℕ) (ω' : Ω) :
    G (t + 1) ω' =
      marinaServerStep gradLoc Q (G t ω') (W t ω') (W (t + 1) ω') (s t ω') (ξ t ω') := by
  rw [hG_avg (t + 1) ω']
  simp only [hG_loc_step t]
  have hgu : (M : ℝ)⁻¹ • ∑ l : Fin M, marinaLocalGradUpdate (gradLoc l) (Q l)
        (G_loc t l ω') (W t ω') (W (t + 1) ω') (s t ω') (ξ t ω' l) =
      marinaGradUpdate gradLoc Q (fun l ↦ G_loc t l ω') (W t ω') (W (t + 1) ω')
        (s t ω') (ξ t ω') := rfl
  rw [hgu, marinaGradUpdate_eq_marinaServerStep, ← hG_avg t ω']

/-- Inductive `L²` stability along `Fed-Bernoulli-LoRA-MARINA` trajectories. -/
theorem matMemLpTwo_marina_iter {m n r M : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ]
    {mℱ m𝒢 : ℕ → MeasurableSpace Ω} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    [IsProbabilityMeasure P] (hmℱ_le : ∀ t, mℱ t ≤ m𝒢 t) (hm𝒢 : ∀ t, m𝒢 t ≤ m₀)
    {L ωv γ : ℝ} {fLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmoothLoc : ∀ l : Fin M, TauCeti.HasLipschitzGrad L (fLoc l) (gradLoc l))
    {W G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ}
    {G_loc : ℕ → Fin M → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hWm : ∀ t, Measurable[mℱ t] (W t)) (hGm : ∀ t, Measurable[mℱ t] (G t))
    (hWsucc_m : ∀ t, Measurable[m𝒢 t] (W (t + 1)))
    (hW0_lp : MatMemLpTwo (W 0) P) (hG0_lp : MatMemLpTwo (G 0) P)
    {c : ℕ → Ω → Bool} (hc : ∀ t, Measurable (c t))
    {B : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ} (hB : ∀ t, Measurable (B t))
    {A : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ} (hA : ∀ t, Measurable (A t))
    {s : ℕ → Ω → Bool} {ξ : ℕ → Ω → (Fin M → Ξ)} (hξ : ∀ t, Measurable (ξ t))
    {μ : ℕ → Fin M → Measure Ξ} [∀ t l, IsProbabilityMeasure (μ t l)]
    (hξ_pi : ∀ t, P.map (ξ t) = Measure.pi (μ t))
    (hind_ξ : ∀ t, Indep (MeasurableSpace.comap (ξ t) inferInstance) (m𝒢 t) P)
    {Q : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hQ_m : ∀ l : Fin M, Measurable (Function.uncurry (Q l)))
    (hQ : ∀ t (l : Fin M), Optimization.IsUnbiasedCompressor (matToEuclOp (Q l)) (μ t l) ωv)
    (hWstep : ∀ t ω',
      W (t + 1) ω' = bernoulliLoraStep γ (W t ω') (c t ω') (B t ω') (A t ω') (G t ω'))
    (hG_avg : ∀ t ω', G t ω' = (M : ℝ)⁻¹ • ∑ l : Fin M, G_loc t l ω')
    (hG_loc_step : ∀ t (l : Fin M) ω', G_loc (t + 1) l ω' =
      marinaLocalGradUpdate (gradLoc l) (Q l) (G_loc t l ω') (W t ω') (W (t + 1) ω')
        (s t ω') (ξ t ω' l)) :
    ∀ t : ℕ, MatMemLpTwo (W t) P ∧ MatMemLpTwo (G t) P := by
  intro t
  induction t with
  | zero => exact ⟨hW0_lp, hG0_lp⟩
  | succ t ih =>
    have hW_next : MatMemLpTwo (W (t + 1)) P := by
      have hfn : W (t + 1) =
          fun ω' ↦ bernoulliLoraStep γ (W t ω') (c t ω') (B t ω') (A t ω') (G t ω') :=
        funext (hWstep t)
      rw [hfn]
      exact matMemLpTwo_bernoulliLoraStep γ ih.1 (hc t) (hB t) (hA t) ih.2
    have hG_next_m : Measurable (G (t + 1)) :=
      (hGm (t + 1)).mono ((hmℱ_le (t + 1)).trans (hm𝒢 (t + 1))) le_rfl
    have hG_next : MatMemLpTwo (G (t + 1)) P :=
      matMemLpTwo_marinaServerStep (hm𝒢 t) hsmoothLoc
        ((hWm t).mono (hmℱ_le t) le_rfl) (hWsucc_m t)
        ih.2 ih.1 hW_next (hξ t) (hξ_pi t) (hind_ξ t) hQ_m (hQ t) hG_next_m
        (marina_G_succ_eq_serverStep hG_avg hG_loc_step t)
    exact ⟨hW_next, hG_next⟩

/-- Smooth non-convex convergence rate for `Fed-Bernoulli-LoRA-MARINA`
(`\label{th:B_LoRA_MARINA}`). -/
theorem marina_non_cvx {m n r M : ℕ} [NeZero m] [NeZero n] [NeZero M]
    {Ω Ξ : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {mℱ m𝒢 : ℕ → MeasurableSpace Ω} (hmℱ_le : ∀ t, mℱ t ≤ m𝒢 t) (hm𝒢 : ∀ t, m𝒢 t ≤ m₀)
    {L fStar γ p q ωv : ℝ}
    {fLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmoothLoc : ∀ l : Fin M, TauCeti.HasLipschitzGrad L (fLoc l) (gradLoc l))
    (hlow : ∀ W, fStar ≤ finiteSumObj fLoc W)
    (hL : 0 < L) (hγ : 0 < γ)
    {W G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ}
    {G_loc : ℕ → Fin M → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hWm : ∀ t, Measurable[mℱ t] (W t)) (hGm : ∀ t, Measurable[mℱ t] (G t))
    (hWsucc_m : ∀ t, Measurable[m𝒢 t] (W (t + 1)))
    (hW0_lp : MatMemLpTwo (W 0) P) (hG0_lp : MatMemLpTwo (G 0) P)
    {c : ℕ → Ω → Bool} (hc : ∀ t, Measurable (c t))
    {B : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ} (hB : ∀ t, Measurable (B t))
    {A : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ} (hA : ∀ t, Measurable (A t))
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : ∀ t, P.map (c t) = bernoulliBoolMeasure p hp0 hp1)
    (hcB : ∀ t, IndepFun (c t) (B t) P) (hcA : ∀ t, IndepFun (c t) (A t) P)
    (hind_sketch : ∀ t, Indep (MeasurableSpace.comap (fun ω' ↦ (c t ω', B t ω', A t ω'))
      inferInstance) (mℱ t) P)
    {HbarB : Matrix (Fin m) (Fin m) ℝ} (hHB : HbarB.IsHermitian)
    {HbarA : Matrix (Fin n) (Fin n) ℝ} (hHA : HbarA.IsHermitian)
    (hHB_eq : ∀ t, matIntegral (fun ω' ↦ leftProj (B t ω')) P = HbarB)
    (hHA_eq : ∀ t, matIntegral (fun ω' ↦ rightProj (A t ω')) P = HbarA)
    {s : ℕ → Ω → Bool} (hs : ∀ t, Measurable (s t))
    {ξ : ℕ → Ω → (Fin M → Ξ)} (hξ : ∀ t, Measurable (ξ t))
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hps : ∀ t, P.map (s t) = bernoulliBoolMeasure q hq0.le hq1)
    {μ : ℕ → Fin M → Measure Ξ} [∀ t l, IsProbabilityMeasure (μ t l)]
    (hξ_pi : ∀ t, P.map (ξ t) = Measure.pi (μ t)) (hs_ξ : ∀ t, IndepFun (s t) (ξ t) P)
    {Q : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hQ_m : ∀ l : Fin M, Measurable (Function.uncurry (Q l)))
    (hQ : ∀ t (l : Fin M), Optimization.IsUnbiasedCompressor (matToEuclOp (Q l)) (μ t l) ωv)
    (hind_marina : ∀ t, Indep (MeasurableSpace.comap (fun ω' ↦ (s t ω', ξ t ω')) inferInstance)
      (m𝒢 t) P)
    (hWstep : ∀ t ω',
      W (t + 1) ω' = bernoulliLoraStep γ (W t ω') (c t ω') (B t ω') (A t ω') (G t ω'))
    (hG_avg : ∀ t ω', G t ω' = (M : ℝ)⁻¹ • ∑ l : Fin M, G_loc t l ω')
    (hG_loc_step : ∀ t (l : Fin M) ω', G_loc (t + 1) l ω' =
      marinaLocalGradUpdate (gradLoc l) (Q l) (G_loc t l ω') (W t ω') (W (t + 1) ω')
        (s t ω') (ξ t ω' l))
    {T : ℕ} (hT : 0 < T) (hlam : 0 < lambdaMinP p HbarB hHB HbarA hHA)
    (hγ_le : γ ≤ 1 / (L * (1 + √(lambdaMaxP p HbarB hHB HbarA hHA *
      ((1 - q) / q) * (ωv / M))))) :
    ∫ x : ℕ × Ω, ‖finiteSumGrad gradLoc (W x.1 x.2)‖ ^ 2
        ∂((uniformIndexMeasure T).prod P) ≤
      2 * (∫ ω', (finiteSumObj fLoc (W 0 ω') - fStar) ∂P) /
          (γ * lambdaMinP p HbarB hHB HbarA hHA * T) +
        (∫ ω', ‖G 0 ω' - finiteSumGrad gradLoc (W 0 ω')‖ ^ 2 ∂P) / (q * T) *
          (lambdaMaxP p HbarB hHB HbarA hHA / lambdaMinP p HbarB hHB HbarA hHA) := by
  let f := finiteSumObj fLoc
  let grad := finiteSumGrad gradLoc
  have hsmooth := hasLipschitzGrad_finiteSum hsmoothLoc
  let lamMin := lambdaMinP p HbarB hHB HbarA hHA
  let lamMax := lambdaMaxP p HbarB hHB HbarA hHA
  have : Nontrivial (EuclideanSpace ℝ (Fin m × Fin n)) := by
    refine ⟨⟨PiLp.single 2 ((0 : Fin m), (0 : Fin n)) (1 : ℝ), 0, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin m × Fin n) ↦ x.ofLp (0, 0)) h
    simp at h0
  have hω : 0 ≤ ωv := (hQ 0 0).nonneg
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hlamMax_nn : 0 ≤ lamMax :=
    lambdaMaxP_nonneg_of_proj_marina (hc 0) (hB 0) (hA 0) hp0 hp1 (hpc 0) (hcB 0) (hcA 0)
      ((hHB_eq 0).symm ▸ hHB) ((hHA_eq 0).symm ▸ hHA)
      |>.trans_eq (lambdaMaxP_congr_marina p _ hHB _ hHA (hHB_eq 0) (hHA_eq 0))
  have hind_ξ : ∀ t, Indep (MeasurableSpace.comap (ξ t) inferInstance) (m𝒢 t) P := fun t ↦ by
    refine indep_of_indep_of_le_left (hind_marina t) ?_
    change MeasurableSpace.comap (Prod.snd ∘ fun ω' ↦ (s t ω', ξ t ω')) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_snd.comap_le
  have hWG := matMemLpTwo_marina_iter hmℱ_le hm𝒢 hsmoothLoc hWm hGm hWsucc_m hW0_lp hG0_lp
    hc hB hA hξ hξ_pi hind_ξ hQ_m hQ hWstep hG_avg hG_loc_step
  have hG_step := marina_G_succ_eq_serverStep hG_avg hG_loc_step
  let Φ : ℕ → ℝ := fun t ↦ (∫ ω', (f (W t ω') - fStar) ∂P) +
    (γ * lamMax / (2 * q)) * ∫ ω', ‖G t ω' - grad (W t ω')‖ ^ 2 ∂P
  have hcoeff_sq : 0 ≤ 1 / (2 * γ) - L / 2 -
      ((1 - q) * ωv * lamMax / (2 * q * M)) * γ * L ^ 2 := by
    have hC0 : 0 ≤ (1 - q) * ωv * lamMax / (2 * q * M) := by
      exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1) hω) hlamMax_nn)
        (by positivity)
    have h2C : 2 * ((1 - q) * ωv * lamMax / (2 * q * M)) =
        lamMax * ((1 - q) / q) * (ωv / M) := by
      field_simp [hq0.ne', hMpos.ne']
    refine step_lyapunov_coeff_nonneg_marina hγ hL hC0 ?_
    rwa [h2C]
  have hstep_lyap : ∀ t : ℕ,
      (γ * lamMin / 2) * ∫ ω', ‖grad (W t ω')‖ ^ 2 ∂P ≤ Φ t - Φ (t + 1) := fun t ↦ by
    have hHBt : (matIntegral (fun ω' ↦ leftProj (B t ω')) P).IsHermitian :=
      (hHB_eq t).symm ▸ hHB
    have hHAt : (matIntegral (fun ω' ↦ rightProj (A t ω')) P).IsHermitian :=
      (hHA_eq t).symm ▸ hHA
    have hdesc := integral_bernoulliLora_descent_le ((hmℱ_le t).trans (hm𝒢 t)) hsmooth hlow hγ
      (hWm t) (hGm t) (hWG t).1 (hWG t).2 (hc t) (hB t) (hA t) hp0 hp1 (hpc t)
      (hcB t) (hcA t) (hind_sketch t) hHBt hHAt
    have hWfn_int :
        (∫ ω', (f (W (t + 1) ω') - fStar) ∂P) =
          ∫ ω', (f (bernoulliLoraStep γ (W t ω') (c t ω') (B t ω') (A t ω')
            (G t ω')) - fStar) ∂P :=
      integral_congr_ae (ae_of_all P fun ω' ↦ by dsimp only; rw [hWstep t ω'])
    have hWdiff_int :
        (∫ ω', ‖W (t + 1) ω' - W t ω'‖ ^ 2 ∂P) =
          ∫ ω', ‖bernoulliLoraStep γ (W t ω') (c t ω') (B t ω') (A t ω') (G t ω') -
            W t ω'‖ ^ 2 ∂P :=
      integral_congr_ae (ae_of_all P fun ω' ↦ by dsimp only; rw [hWstep t ω'])
    have hmin_eq : lambdaMinP p (matIntegral (fun ω' ↦ leftProj (B t ω')) P) hHBt
        (matIntegral (fun ω' ↦ rightProj (A t ω')) P) hHAt = lamMin :=
      lambdaMinP_congr_marina p hHBt hHB hHAt hHA (hHB_eq t) (hHA_eq t)
    have hmax_eq : lambdaMaxP p (matIntegral (fun ω' ↦ leftProj (B t ω')) P) hHBt
        (matIntegral (fun ω' ↦ rightProj (A t ω')) P) hHAt = lamMax :=
      lambdaMaxP_congr_marina p hHBt hHB hHAt hHA (hHB_eq t) (hHA_eq t)
    rw [← hWfn_int, ← hWdiff_int, hmin_eq, hmax_eq] at hdesc
    have herr := marina_est_error_le (hm𝒢 t) hsmoothLoc
      ((hGm t).mono (hmℱ_le t) le_rfl) ((hWm t).mono (hmℱ_le t) le_rfl) (hWsucc_m t)
      (hWG t).2 (hWG t).1 (hWG (t + 1)).1 (hs t) (hξ t) hq0.le hq1 (hps t)
      (hξ_pi t) (hs_ξ t) hQ_m (hQ t) (hind_marina t)
    have hGfn_int :
        (∫ ω', ‖G (t + 1) ω' - grad (W (t + 1) ω')‖ ^ 2 ∂P) =
          ∫ ω', ‖marinaServerStep gradLoc Q (G t ω') (W t ω') (W (t + 1) ω')
            (s t ω') (ξ t ω') - grad (W (t + 1) ω')‖ ^ 2 ∂P :=
      integral_congr_ae (ae_of_all P fun ω' ↦ by dsimp only; rw [hG_step t ω'])
    rw [← hGfn_int] at herr
    have herr_mul := mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ γ * lamMax / (2 * q))
    have hG_comb : γ * lamMax / 2 + γ * lamMax / (2 * q) * (1 - q) = γ * lamMax / (2 * q) := by
      field_simp [hq0.ne']; ring
    have hW_comb : γ * lamMax / (2 * q) * ((1 - q) * (ωv * L ^ 2 / M)) =
        ((1 - q) * ωv * lamMax / (2 * q * M)) * γ * L ^ 2 := by
      field_simp [hq0.ne', hMpos.ne']
    rw [mul_add, ← mul_assoc, ← mul_assoc, hW_comb] at herr_mul
    have hW_nn : 0 ≤ ∫ ω', ‖W (t + 1) ω' - W t ω'‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hdrop := mul_nonneg hcoeff_sq hW_nn
    dsimp only [Φ, f, grad] at *
    have hG_add : γ * lamMax / 2 * ∫ ω', ‖G t ω' - finiteSumGrad gradLoc (W t ω')‖ ^ 2 ∂P +
        γ * lamMax / (2 * q) * (1 - q) *
          ∫ ω', ‖G t ω' - finiteSumGrad gradLoc (W t ω')‖ ^ 2 ∂P =
        γ * lamMax / (2 * q) * ∫ ω', ‖G t ω' - finiteSumGrad gradLoc (W t ω')‖ ^ 2 ∂P := by
      rw [← add_mul, hG_comb]
    have hW_sub : -((1 / (2 * γ) - L / 2) * ∫ ω', ‖W (t + 1) ω' - W t ω'‖ ^ 2 ∂P) +
        ((1 - q) * ωv * lamMax / (2 * q * M) * γ * L ^ 2) *
          ∫ ω', ‖W (t + 1) ω' - W t ω'‖ ^ 2 ∂P =
        -((1 / (2 * γ) - L / 2 - (1 - q) * ωv * lamMax / (2 * q * M) * γ * L ^ 2) *
          ∫ ω', ‖W (t + 1) ω' - W t ω'‖ ^ 2 ∂P) := by
      ring
    linarith
  have htel_all : ∀ K : ℕ, (γ * lamMin / 2) * ∑ t ∈ Finset.range K, ∫ ω', ‖grad (W t ω')‖ ^ 2 ∂P ≤
      Φ 0 - Φ K := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith [ih, hstep_lyap K]
  have htel := htel_all T
  have hΦT_nn : 0 ≤ Φ T := by
    refine add_nonneg (integral_nonneg fun ω' ↦ sub_nonneg.mpr (hlow (W T ω')))
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hsum_le : (γ * lamMin / 2) * ∑ t ∈ Finset.range T, ∫ ω', ‖grad (W t ω')‖ ^ 2 ∂P ≤ Φ 0 :=
    by linarith
  have hgrad_m : ∀ t : ℕ, Measurable (fun ω' ↦ ‖grad (W t ω')‖ ^ 2) := fun t ↦ by
    have hcomp : (fun ω' ↦ ‖grad (W t ω')‖ ^ 2) =
        fun ω' ↦ ‖matToEucl m n (grad (W t ω'))‖ ^ 2 := by
      funext ω'; rw [norm_matToEucl]
    rw [hcomp]
    exact (continuous_norm.pow 2).measurable.comp ((measurable_matToEucl m n).comp
      ((measurable_of_hasLipschitzGrad hsmooth).2.comp
        ((hWm t).mono ((hmℱ_le t).trans (hm𝒢 t)) le_rfl)))
  have hgrad_int : ∀ t : ℕ, Integrable (fun ω' ↦ ‖grad (W t ω')‖ ^ 2) P := fun t ↦
    (integrable_sub_of_hasLipschitzGrad hsmooth hlow (hWG t).1).2.integrable_norm_sq
  rw [integral_prod_uniformIndexMeasure T hgrad_m hgrad_int]
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hden : 0 < γ * lamMin * T := by positivity
  have halg1 : ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω', ‖grad (W t ω')‖ ^ 2 ∂P) *
        (γ * lamMin * T) =
      2 * ((γ * lamMin / 2) * ∑ t ∈ Finset.range T, ∫ ω', ‖grad (W t ω')‖ ^ 2 ∂P) := by
    field_simp [hTpos.ne']
  have havg_le : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω', ‖grad (W t ω')‖ ^ 2 ∂P ≤
      2 * Φ 0 / (γ * lamMin * T) := by
    rw [le_div_iff₀ hden]
    linarith
  have hΦ0_split : 2 * Φ 0 / (γ * lamMin * T) =
      2 * (∫ ω', (f (W 0 ω') - fStar) ∂P) / (γ * lamMin * T) +
        2 * (γ * lamMax / (2 * q) * ∫ ω', ‖G 0 ω' - grad (W 0 ω')‖ ^ 2 ∂P) /
          (γ * lamMin * T) := by
    dsimp only [Φ]
    rw [mul_add, add_div]
  have hΦ0_term2 :
      2 * (γ * lamMax / (2 * q) * ∫ ω', ‖G 0 ω' - grad (W 0 ω')‖ ^ 2 ∂P) / (γ * lamMin * T) =
        (∫ ω', ‖G 0 ω' - grad (W 0 ω')‖ ^ 2 ∂P) / (q * T) * (lamMax / lamMin) := by
    field_simp [hγ.ne', hlam.ne', hTpos.ne', hq0.ne']
  linarith

/-- Polyak–Łojasiewicz linear convergence for `Fed-Bernoulli-LoRA-MARINA`
(`\label{th:B-LORA-MARINA-PL}`). -/
theorem marina_pl {m n r M : ℕ} [NeZero m] [NeZero n] [NeZero M]
    {Ω Ξ : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {mℱ m𝒢 : ℕ → MeasurableSpace Ω} (hmℱ_le : ∀ t, mℱ t ≤ m𝒢 t) (hm𝒢 : ∀ t, m𝒢 t ≤ m₀)
    {L μf fStar γ p q ωv : ℝ}
    {fLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmoothLoc : ∀ l : Fin M, TauCeti.HasLipschitzGrad L (fLoc l) (gradLoc l))
    (hpl : TauCeti.IsPolyakLojasiewicz μf fStar (finiteSumObj fLoc) (finiteSumGrad gradLoc))
    (hL : 0 < L) (hγ : 0 < γ)
    {W G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ}
    {G_loc : ℕ → Fin M → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hWm : ∀ t, Measurable[mℱ t] (W t)) (hGm : ∀ t, Measurable[mℱ t] (G t))
    (hWsucc_m : ∀ t, Measurable[m𝒢 t] (W (t + 1)))
    (hW0_lp : MatMemLpTwo (W 0) P) (hG0_lp : MatMemLpTwo (G 0) P)
    {c : ℕ → Ω → Bool} (hc : ∀ t, Measurable (c t))
    {B : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ} (hB : ∀ t, Measurable (B t))
    {A : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ} (hA : ∀ t, Measurable (A t))
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : ∀ t, P.map (c t) = bernoulliBoolMeasure p hp0 hp1)
    (hcB : ∀ t, IndepFun (c t) (B t) P) (hcA : ∀ t, IndepFun (c t) (A t) P)
    (hind_sketch : ∀ t, Indep (MeasurableSpace.comap (fun ω' ↦ (c t ω', B t ω', A t ω'))
      inferInstance) (mℱ t) P)
    {HbarB : Matrix (Fin m) (Fin m) ℝ} (hHB : HbarB.IsHermitian)
    {HbarA : Matrix (Fin n) (Fin n) ℝ} (hHA : HbarA.IsHermitian)
    (hHB_eq : ∀ t, matIntegral (fun ω' ↦ leftProj (B t ω')) P = HbarB)
    (hHA_eq : ∀ t, matIntegral (fun ω' ↦ rightProj (A t ω')) P = HbarA)
    {s : ℕ → Ω → Bool} (hs : ∀ t, Measurable (s t))
    {ξ : ℕ → Ω → (Fin M → Ξ)} (hξ : ∀ t, Measurable (ξ t))
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hps : ∀ t, P.map (s t) = bernoulliBoolMeasure q hq0.le hq1)
    {μ : ℕ → Fin M → Measure Ξ} [∀ t l, IsProbabilityMeasure (μ t l)]
    (hξ_pi : ∀ t, P.map (ξ t) = Measure.pi (μ t)) (hs_ξ : ∀ t, IndepFun (s t) (ξ t) P)
    {Q : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hQ_m : ∀ l : Fin M, Measurable (Function.uncurry (Q l)))
    (hQ : ∀ t (l : Fin M), Optimization.IsUnbiasedCompressor (matToEuclOp (Q l)) (μ t l) ωv)
    (hind_marina : ∀ t, Indep (MeasurableSpace.comap (fun ω' ↦ (s t ω', ξ t ω')) inferInstance)
      (m𝒢 t) P)
    (hWstep : ∀ t ω',
      W (t + 1) ω' = bernoulliLoraStep γ (W t ω') (c t ω') (B t ω') (A t ω') (G t ω'))
    (hG_avg : ∀ t ω', G t ω' = (M : ℝ)⁻¹ • ∑ l : Fin M, G_loc t l ω')
    (hG_loc_step : ∀ t (l : Fin M) ω', G_loc (t + 1) l ω' =
      marinaLocalGradUpdate (gradLoc l) (Q l) (G_loc t l ω') (W t ω') (W (t + 1) ω')
        (s t ω') (ξ t ω' l))
    (hlam : 0 < lambdaMinP p HbarB hHB HbarA hHA)
    (hγ_le : γ ≤ min
      (1 / (L * (1 + √(2 * lambdaMaxP p HbarB hHB HbarA hHA * ((1 - q) / q) * (ωv / M)))))
      (q / (2 * μf * lambdaMinP p HbarB hHB HbarA hHA)))
    (T : ℕ) :
    ∫ ω', (finiteSumObj fLoc (W T ω') - fStar) ∂P ≤
      (1 - γ * μf * lambdaMinP p HbarB hHB HbarA hHA) ^ T *
        ((∫ ω', (finiteSumObj fLoc (W 0 ω') - fStar) ∂P) +
          (γ * lambdaMaxP p HbarB hHB HbarA hHA / q) *
            ∫ ω', ‖G 0 ω' - finiteSumGrad gradLoc (W 0 ω')‖ ^ 2 ∂P) := by
  let f := finiteSumObj fLoc
  let grad := finiteSumGrad gradLoc
  have hsmooth := hasLipschitzGrad_finiteSum hsmoothLoc
  have hμ : 0 < μf := hpl.pos
  let lamMin := lambdaMinP p HbarB hHB HbarA hHA
  let lamMax := lambdaMaxP p HbarB hHB HbarA hHA
  have : Nontrivial (EuclideanSpace ℝ (Fin m × Fin n)) := by
    refine ⟨⟨PiLp.single 2 ((0 : Fin m), (0 : Fin n)) (1 : ℝ), 0, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin m × Fin n) ↦ x.ofLp (0, 0)) h
    simp at h0
  have hω : 0 ≤ ωv := (hQ 0 0).nonneg
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hlamMax_nn : 0 ≤ lamMax :=
    lambdaMaxP_nonneg_of_proj_marina (hc 0) (hB 0) (hA 0) hp0 hp1 (hpc 0) (hcB 0) (hcA 0)
      ((hHB_eq 0).symm ▸ hHB) ((hHA_eq 0).symm ▸ hHA)
      |>.trans_eq (lambdaMaxP_congr_marina p _ hHB _ hHA (hHB_eq 0) (hHA_eq 0))
  have hγ1 := hγ_le.trans (min_le_left _ _)
  have hγ2 := hγ_le.trans (min_le_right _ _)
  have hcoeff_sq : 0 ≤ 1 / (2 * γ) - L / 2 - ((1 - q) * ωv * lamMax / (q * M)) * γ * L ^ 2 := by
    have hC0 : 0 ≤ (1 - q) * ωv * lamMax / (q * M) :=
      div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1) hω) hlamMax_nn) (by positivity)
    have h2C : 2 * ((1 - q) * ωv * lamMax / (q * M)) =
        2 * lamMax * ((1 - q) / q) * (ωv / M) := by
      field_simp [hq0.ne', hMpos.ne']
    refine step_lyapunov_coeff_nonneg_marina hγ hL hC0 ?_
    rwa [h2C]
  have hind_ξ : ∀ t, Indep (MeasurableSpace.comap (ξ t) inferInstance) (m𝒢 t) P := fun t ↦ by
    refine indep_of_indep_of_le_left (hind_marina t) ?_
    change MeasurableSpace.comap (Prod.snd ∘ fun ω' ↦ (s t ω', ξ t ω')) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_snd.comap_le
  have hWG := matMemLpTwo_marina_iter hmℱ_le hm𝒢 hsmoothLoc hWm hGm hWsucc_m hW0_lp hG0_lp
    hc hB hA hξ hξ_pi hind_ξ hQ_m hQ hWstep hG_avg hG_loc_step
  have hG_step := marina_G_succ_eq_serverStep hG_avg hG_loc_step
  let Φ : ℕ → ℝ := fun t ↦ (∫ ω', (f (W t ω') - fStar) ∂P) +
    (γ * lamMax / q) * ∫ ω', ‖G t ω' - grad (W t ω')‖ ^ 2 ∂P
  have hγμ_le : γ * μf * lamMin ≤ q / 2 := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * μf * lamMin)).mp hγ2
    linarith
  have hstep_contr : ∀ t : ℕ, Φ (t + 1) ≤ (1 - γ * μf * lamMin) * Φ t := fun t ↦ by
    have hHBt : (matIntegral (fun ω' ↦ leftProj (B t ω')) P).IsHermitian :=
      (hHB_eq t).symm ▸ hHB
    have hHAt : (matIntegral (fun ω' ↦ rightProj (A t ω')) P).IsHermitian :=
      (hHA_eq t).symm ▸ hHA
    have hdesc := integral_bernoulliLora_descent_le ((hmℱ_le t).trans (hm𝒢 t)) hsmooth
      hpl.le_apply hγ (hWm t) (hGm t) (hWG t).1 (hWG t).2 (hc t) (hB t) (hA t) hp0 hp1
      (hpc t) (hcB t) (hcA t) (hind_sketch t) hHBt hHAt
    have hWfn_int :
        (∫ ω', (f (W (t + 1) ω') - fStar) ∂P) =
          ∫ ω', (f (bernoulliLoraStep γ (W t ω') (c t ω') (B t ω') (A t ω')
            (G t ω')) - fStar) ∂P :=
      integral_congr_ae (ae_of_all P fun ω' ↦ by dsimp only; rw [hWstep t ω'])
    have hWdiff_int :
        (∫ ω', ‖W (t + 1) ω' - W t ω'‖ ^ 2 ∂P) =
          ∫ ω', ‖bernoulliLoraStep γ (W t ω') (c t ω') (B t ω') (A t ω') (G t ω') -
            W t ω'‖ ^ 2 ∂P :=
      integral_congr_ae (ae_of_all P fun ω' ↦ by dsimp only; rw [hWstep t ω'])
    have hmin_eq : lambdaMinP p (matIntegral (fun ω' ↦ leftProj (B t ω')) P) hHBt
        (matIntegral (fun ω' ↦ rightProj (A t ω')) P) hHAt = lamMin :=
      lambdaMinP_congr_marina p hHBt hHB hHAt hHA (hHB_eq t) (hHA_eq t)
    have hmax_eq : lambdaMaxP p (matIntegral (fun ω' ↦ leftProj (B t ω')) P) hHBt
        (matIntegral (fun ω' ↦ rightProj (A t ω')) P) hHAt = lamMax :=
      lambdaMaxP_congr_marina p hHBt hHB hHAt hHA (hHB_eq t) (hHA_eq t)
    rw [← hWfn_int, ← hWdiff_int, hmin_eq, hmax_eq] at hdesc
    have herr := marina_est_error_le (hm𝒢 t) hsmoothLoc
      ((hGm t).mono (hmℱ_le t) le_rfl) ((hWm t).mono (hmℱ_le t) le_rfl) (hWsucc_m t)
      (hWG t).2 (hWG t).1 (hWG (t + 1)).1 (hs t) (hξ t) hq0.le hq1 (hps t)
      (hξ_pi t) (hs_ξ t) hQ_m (hQ t) (hind_marina t)
    have hGfn_int :
        (∫ ω', ‖G (t + 1) ω' - grad (W (t + 1) ω')‖ ^ 2 ∂P) =
          ∫ ω', ‖marinaServerStep gradLoc Q (G t ω') (W t ω') (W (t + 1) ω')
            (s t ω') (ξ t ω') - grad (W (t + 1) ω')‖ ^ 2 ∂P :=
      integral_congr_ae (ae_of_all P fun ω' ↦ by dsimp only; rw [hG_step t ω'])
    rw [← hGfn_int] at herr
    have herr_mul := mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ γ * lamMax / q)
    have hfg := integrable_sub_of_hasLipschitzGrad hsmooth hpl.le_apply (hWG t).1
    have hpl_int : 2 * μf * ∫ ω', (f (W t ω') - fStar) ∂P ≤ ∫ ω', ‖grad (W t ω')‖ ^ 2 ∂P := by
      rw [← integral_const_mul]
      exact integral_mono (hfg.1.const_mul _) hfg.2.integrable_norm_sq
        fun ω' ↦ hpl.two_mul_sub_le_norm_sq (W t ω')
    have hpl_mul := mul_le_mul_of_nonneg_left hpl_int (by positivity : 0 ≤ γ * lamMin / 2)
    have hpl_alg : γ * lamMin / 2 * (2 * μf * ∫ ω', f (W t ω') - fStar ∂P) =
        γ * μf * lamMin * ∫ ω', f (W t ω') - fStar ∂P := by
      ring
    rw [hpl_alg] at hpl_mul
    have hG_comb : γ * lamMax / 2 + γ * lamMax / q * (1 - q) =
        (1 - q / 2) * (γ * lamMax / q) := by
      field_simp [hq0.ne']; ring
    have hG_nn : 0 ≤ (γ * lamMax / q) * ∫ ω', ‖G t ω' - grad (W t ω')‖ ^ 2 ∂P :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hq_contr : (1 - q / 2) * ((γ * lamMax / q) * ∫ ω', ‖G t ω' - grad (W t ω')‖ ^ 2 ∂P) ≤
        (1 - γ * μf * lamMin) * ((γ * lamMax / q) * ∫ ω', ‖G t ω' - grad (W t ω')‖ ^ 2 ∂P) :=
      mul_le_mul_of_nonneg_right (by linarith) hG_nn
    have hW_comb : γ * lamMax / q * ((1 - q) * (ωv * L ^ 2 / M)) =
        ((1 - q) * ωv * lamMax / (q * M)) * γ * L ^ 2 := by
      field_simp [hq0.ne', hMpos.ne']
    rw [mul_add, ← mul_assoc, ← mul_assoc, hW_comb] at herr_mul
    have hW_nn : 0 ≤ ∫ ω', ‖W (t + 1) ω' - W t ω'‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hdrop := mul_nonneg hcoeff_sq hW_nn
    dsimp only [Φ, f, grad] at *
    have hG_add : γ * lamMax / 2 * ∫ ω', ‖G t ω' - finiteSumGrad gradLoc (W t ω')‖ ^ 2 ∂P +
        γ * lamMax / q * (1 - q) *
          ∫ ω', ‖G t ω' - finiteSumGrad gradLoc (W t ω')‖ ^ 2 ∂P =
        (1 - q / 2) * ((γ * lamMax / q) *
          ∫ ω', ‖G t ω' - finiteSumGrad gradLoc (W t ω')‖ ^ 2 ∂P) := by
      rw [← mul_assoc (1 - q / 2), ← add_mul, hG_comb]
    have hF_sub : ∫ ω', finiteSumObj fLoc (W t ω') - fStar ∂P -
        γ * μf * lamMin * ∫ ω', finiteSumObj fLoc (W t ω') - fStar ∂P =
        (1 - γ * μf * lamMin) * ∫ ω', finiteSumObj fLoc (W t ω') - fStar ∂P := by
      ring
    have hW_sub : -((1 / (2 * γ) - L / 2) * ∫ ω', ‖W (t + 1) ω' - W t ω'‖ ^ 2 ∂P) +
        ((1 - q) * ωv * lamMax / (q * M) * γ * L ^ 2) *
          ∫ ω', ‖W (t + 1) ω' - W t ω'‖ ^ 2 ∂P =
        -((1 / (2 * γ) - L / 2 - (1 - q) * ωv * lamMax / (q * M) * γ * L ^ 2) *
          ∫ ω', ‖W (t + 1) ω' - W t ω'‖ ^ 2 ∂P) := by
      ring
    have hrhs_fact : (1 - γ * μf * lamMin) *
          (∫ ω', finiteSumObj fLoc (W t ω') - fStar ∂P +
            γ * lamMax / q * ∫ ω', ‖G t ω' - finiteSumGrad gradLoc (W t ω')‖ ^ 2 ∂P) =
        (1 - γ * μf * lamMin) * ∫ ω', finiteSumObj fLoc (W t ω') - fStar ∂P +
          (1 - γ * μf * lamMin) * (γ * lamMax / q *
            ∫ ω', ‖G t ω' - finiteSumGrad gradLoc (W t ω')‖ ^ 2 ∂P) := by
      ring
    linarith
  have h1sub : 0 ≤ 1 - γ * μf * lamMin := by linarith
  have hpow : Φ T ≤ (1 - γ * μf * lamMin) ^ T * Φ 0 := by
    induction T with
    | zero => simp
    | succ K ih =>
      rw [pow_succ', mul_assoc]
      exact (hstep_contr K).trans (mul_le_mul_of_nonneg_left ih h1sub)
  have hG_T_nn : 0 ≤ (γ * lamMax / q) * ∫ ω', ‖G T ω' - grad (W T ω')‖ ^ 2 ∂P :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  dsimp only [Φ] at hpow
  linarith

end BernoulliLoraMARINA

end Papers.arxiv_2508_03820
