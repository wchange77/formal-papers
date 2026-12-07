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

public import PaperLib.Optimization.Compression.Cocoercive
public import PaperLib.Optimization.Compression.Contractive
public import Papers.arxiv_2508_03820.QGD

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Fed-Bernoulli-LoRA-EF21: Distributed Error Feedback

Formalizes Section 7 and Appendix D.3 (`\label{apx:B-LoRA-EF21}`) of
`arXiv_p-lora.tex` (`arXiv:2508.03820v1`):

- **Contractive matrix compressor bridge (`isDetContractiveCompressor_matToEuclOp_iff`,
  `isContractiveCompressor_matToEuclOp_iff`)**: connects matrix contractive compressors
  (`\label{def:contractive_compressor}`, `\label{eq:contractive_compression}`) to canonical
  `Optimization.IsDetContractiveCompressor` and `Optimization.IsContractiveCompressor` via
  `matToEuclOp`, and lifts $L^2$ stability via `IsContractiveCompressor.memLp_prod_comp`.
- **EF21 local estimator update (`ef21LocalGradUpdate`)**:
  `gLocPrev + C ξ (gradLoc wNext - gLocPrev)` (`\label{eq:est_ef21_1}`–`\label{eq:est_ef21_2}`).
- **Error-feedback recursion (`\label{lem:aux_lemma_ef21}`)**: pointwise
  (`ef21_est_error_pointwise`), filtered conditional (`ef21_est_error_condExp_ae_le`),
  unconditional per-client (`ef21_est_error_le`), and client-averaged (`ef21_avg_est_error_le`)
  bounds, plus inductive `L²` stability (`matMemLpTwo_ef21_iter`).
- **Smooth non-convex convergence (`\label{th:B_LoRA_EF21}`)**: Lyapunov descent with
  `Φ_t = f(W^t) - f^* + (γ λ_max^p / (2 (1 - √(1 - β)))) Ĝ^t`, proving both the sharper
  Appendix D.3 bound (`ef21_non_cvx`) and the Main Theorem `2 / β` bound (`ef21_non_cvx_main`).
- **Polyak–Łojasiewicz linear convergence (`\label{th:B-LORA-EF21-PL}`)**: Lyapunov contraction
  `ef21_pl` with the repaired stepsize bound
  `(1 - √(1 - β)) / (2 μ λ_min^p)` (fixing the `+` sign typo `(1 + √(1 - β)) / (2 μ λ_min^p)`
  in Appendix D.3 lines 2225 and 2245).

## Source correspondence

Corresponds to Definition `\label{def:contractive_compressor}`, Lemma `\label{lem:aux_lemma_ef21}`,
Theorem `\label{th:B_LoRA_EF21}`, and Theorem `\label{th:B-LORA-EF21-PL}`
(`arXiv_p-lora.tex`, lines 453–459 and 2113–2253).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2508_03820

section ContractiveMatrixCompressors

open scoped Matrix.Norms.Frobenius

/-- Characterization of deterministic contractive matrix compressors via
`Optimization.IsDetContractiveCompressor (fun x ↦ matToEucl m n (C ((matToEucl m n).symm x)))`. -/
theorem isDetContractiveCompressor_matToEuclOp_iff {m n : ℕ}
    (C : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (β : ℝ) :
    Optimization.IsDetContractiveCompressor
        (fun x ↦ matToEucl m n (C ((matToEucl m n).symm x))) β ↔
      ∀ W : Matrix (Fin m) (Fin n) ℝ, ‖C W - W‖ ^ 2 ≤ (1 - β) * ‖W‖ ^ 2 := by
  constructor
  · intro hC W
    have h := hC.apply (matToEucl m n W)
    rw [(matToEucl m n).symm_apply_apply, ← map_sub, norm_matToEucl, norm_matToEucl] at h
    exact h
  · intro hC u
    have h := hC ((matToEucl m n).symm u)
    have hsub : matToEucl m n (C ((matToEucl m n).symm u)) - u =
        matToEucl m n (C ((matToEucl m n).symm u) - (matToEucl m n).symm u) := by
      rw [map_sub, (matToEucl m n).apply_symm_apply]
    have hnu : ‖(matToEucl m n).symm u‖ = ‖u‖ := by
      rw [← norm_matToEucl, (matToEucl m n).apply_symm_apply]
    rw [hnu] at h
    rwa [hsub, norm_matToEucl]

/-- Characterization of `Optimization.IsContractiveCompressor (matToEuclOp C) μ β` in terms of
entrywise `L²` and Frobenius squared-error contraction (`\label{def:contractive_compressor}`). -/
theorem isContractiveCompressor_matToEuclOp_iff {Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} {m n : ℕ}
    (C : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (β : ℝ) :
    Optimization.IsContractiveCompressor (matToEuclOp C) μ β ↔
      ∀ W : Matrix (Fin m) (Fin n) ℝ,
        MatMemLpTwo (fun ξ ↦ C ξ W) μ ∧
        ∫ ξ, ‖C ξ W - W‖ ^ 2 ∂μ ≤ (1 - β) * ‖W‖ ^ 2 := by
  constructor
  · intro hC W
    have hmem : MatMemLpTwo (fun ξ ↦ C ξ W) μ := by
      rw [matMemLpTwo_iff_memLp_matToEucl]
      simpa only [matToEuclOp_apply] using hC.memLp_apply (matToEucl m n W)
    have hvar : ∫ ξ, ‖C ξ W - W‖ ^ 2 ∂μ ≤ (1 - β) * ‖W‖ ^ 2 := by
      have heq : (fun ξ ↦ ‖C ξ W - W‖ ^ 2) =
          fun ξ ↦ ‖matToEuclOp C ξ (matToEucl m n W) - matToEucl m n W‖ ^ 2 := by
        funext ξ
        rw [matToEuclOp_apply, ← map_sub, norm_matToEucl]
      rw [heq, ← norm_matToEucl W]
      exact hC.integral_norm_sub_sq_le (matToEucl m n W)
    exact ⟨hmem, hvar⟩
  · intro hC
    refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
    · have hmem := (hC ((matToEucl m n).symm u)).1
      simpa only [matToEuclOp_def, matMemLpTwo_iff_memLp_matToEucl] using hmem
    · have hvar := (hC ((matToEucl m n).symm u)).2
      have heq : (fun ξ ↦ ‖matToEuclOp C ξ u - u‖ ^ 2) =
          fun ξ ↦ ‖C ξ ((matToEucl m n).symm u) - (matToEucl m n).symm u‖ ^ 2 := by
        funext ξ
        rw [matToEuclOp_def]
        have h1 : matToEucl m n (C ξ ((matToEucl m n).symm u)) - u =
            matToEucl m n (C ξ ((matToEucl m n).symm u) - (matToEucl m n).symm u) := by
          rw [map_sub, (matToEucl m n).apply_symm_apply]
        rw [h1, norm_matToEucl]
      have hnu : ‖(matToEucl m n).symm u‖ = ‖u‖ := by
        rw [← norm_matToEucl, (matToEucl m n).apply_symm_apply]
      rw [hnu] at hvar
      rwa [heq]

end ContractiveMatrixCompressors

section BernoulliLoraEF21

open scoped Matrix.Norms.Frobenius

private lemma one_sub_mul_sub_quad_nonneg_ef21 {x K : ℝ} (hx : 0 ≤ x) (hK : 0 ≤ K)
    (h : x * (1 + √K) ≤ 1) : 0 ≤ 1 - x - K * x ^ 2 := by
  have hsq : K * x ^ 2 = (√K * x) * (√K * x) := by
    calc
      K * x ^ 2 = (√K * √K) * x ^ 2 := by rw [Real.mul_self_sqrt hK]
      _ = (√K * x) * (√K * x) := by ring
  have hs1 : √K * x ≤ 1 := by nlinarith [Real.sqrt_nonneg K]
  have hmul : (√K * x) * (√K * x) ≤ 1 * (√K * x) :=
    mul_le_mul_of_nonneg_right hs1 (mul_nonneg (Real.sqrt_nonneg K) hx)
  linarith

private lemma step_lyapunov_coeff_nonneg_ef21 {γ L C : ℝ} (hγ : 0 < γ) (hL : 0 < L)
    (hC : 0 ≤ C) (hγ_le : γ ≤ 1 / (L * (1 + √(2 * C)))) :
    0 ≤ 1 / (2 * γ) - L / 2 - C * γ * L ^ 2 := by
  have hden : 0 < L * (1 + √(2 * C)) := mul_pos hL (by positivity)
  have hx : γ * L * (1 + √(2 * C)) ≤ 1 := by
    have h1 := (le_div_iff₀ hden).mp hγ_le
    linarith
  have h0 := one_sub_mul_sub_quad_nonneg_ef21 (mul_nonneg hγ.le hL.le)
    (by positivity : 0 ≤ 2 * C) hx
  have halg : 1 / (2 * γ) - L / 2 - C * γ * L ^ 2 =
      (1 - γ * L - 2 * C * (γ * L) ^ 2) / (2 * γ) := by
    field_simp [hγ.ne']
  rw [halg]
  exact div_nonneg h0 (by positivity)

private lemma matMinEig_congr_ef21 {d : ℕ} [NeZero d] {H₁ H₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (heq : H₁ = H₂) :
    matMinEig H₁ h₁ = matMinEig H₂ h₂ := by
  subst heq; rfl

private lemma matMaxEig_congr_ef21 {d : ℕ} [NeZero d] {H₁ H₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (heq : H₁ = H₂) :
    matMaxEig H₁ h₁ = matMaxEig H₂ h₂ := by
  subst heq; rfl

private lemma lambdaMinP_congr_ef21 {m n : ℕ} [NeZero m] [NeZero n] (p : ℝ)
    {HB₁ HB₂ : Matrix (Fin m) (Fin m) ℝ} (hB₁ : HB₁.IsHermitian) (hB₂ : HB₂.IsHermitian)
    {HA₁ HA₂ : Matrix (Fin n) (Fin n) ℝ} (hA₁ : HA₁.IsHermitian) (hA₂ : HA₂.IsHermitian)
    (heqB : HB₁ = HB₂) (heqA : HA₁ = HA₂) :
    lambdaMinP p HB₁ hB₁ HA₁ hA₁ = lambdaMinP p HB₂ hB₂ HA₂ hA₂ := by
  rw [lambdaMinP_def, lambdaMinP_def, matMinEig_congr_ef21 hB₁ hB₂ heqB,
    matMinEig_congr_ef21 hA₁ hA₂ heqA]

private lemma lambdaMaxP_congr_ef21 {m n : ℕ} [NeZero m] [NeZero n] (p : ℝ)
    {HB₁ HB₂ : Matrix (Fin m) (Fin m) ℝ} (hB₁ : HB₁.IsHermitian) (hB₂ : HB₂.IsHermitian)
    {HA₁ HA₂ : Matrix (Fin n) (Fin n) ℝ} (hA₁ : HA₁.IsHermitian) (hA₂ : HA₂.IsHermitian)
    (heqB : HB₁ = HB₂) (heqA : HA₁ = HA₂) :
    lambdaMaxP p HB₁ hB₁ HA₁ hA₁ = lambdaMaxP p HB₂ hB₂ HA₂ hA₂ := by
  rw [lambdaMaxP_def, lambdaMaxP_def, matMaxEig_congr_ef21 hB₁ hB₂ heqB,
    matMaxEig_congr_ef21 hA₁ hA₂ heqA]

private lemma lambdaMaxP_nonneg_of_proj_ef21 {m n r : ℕ} [NeZero m] [NeZero n]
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

private lemma memLp_two_gradLoc_comp_ef21 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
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

private lemma norm_add_sq_le_young_ef21 {E : Type*} [NormedAddCommGroup E]
    {θ : ℝ} (hθ : 0 < θ) (U V : E) :
    ‖U + V‖ ^ 2 ≤ (1 + θ) * ‖U‖ ^ 2 + (1 + θ⁻¹) * ‖V‖ ^ 2 := by
  have hsq : ‖U + V‖ ^ 2 ≤ (‖U‖ + ‖V‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le U V) 2
  have hdiff : 0 ≤ θ * ((1 + θ) * ‖U‖ ^ 2 + (1 + θ⁻¹) * ‖V‖ ^ 2 - (‖U‖ + ‖V‖) ^ 2) := by
    calc
      θ * ((1 + θ) * ‖U‖ ^ 2 + (1 + θ⁻¹) * ‖V‖ ^ 2 - (‖U‖ + ‖V‖) ^ 2)
          = (θ * ‖U‖ - ‖V‖) ^ 2 + (θ * θ⁻¹ - 1) * ‖V‖ ^ 2 := by ring
      _ = (θ * ‖U‖ - ‖V‖) ^ 2 := by rw [mul_inv_cancel₀ hθ.ne']; ring
      _ ≥ 0 := sq_nonneg _
  linarith [nonneg_of_mul_nonneg_right hdiff hθ]

private lemma one_sub_sqrt_one_sub_pos_ef21 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    0 < 1 - √(1 - β) := by
  have hlt : √(1 - β) < 1 := by
    have h1 : (1 : ℝ) = √(1 : ℝ) := Real.sqrt_one.symm
    rw [h1]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  exact sub_pos.mpr hlt

private lemma one_sub_sqrt_one_sub_le_one_ef21 {β : ℝ} :
    1 - √(1 - β) ≤ 1 := by
  linarith [Real.sqrt_nonneg (1 - β)]

private lemma norm_avg_sub_grad_sq_le_ef21 {m n M : ℕ}
    (gLoc : Fin M → Matrix (Fin m) (Fin n) ℝ)
    (gradLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin m) (Fin n) ℝ) :
    ‖(M : ℝ)⁻¹ • ∑ l : Fin M, gLoc l - finiteSumGrad gradLoc W‖ ^ 2 ≤
      (M : ℝ)⁻¹ * ∑ l : Fin M, ‖gLoc l - gradLoc l W‖ ^ 2 := by
  have heq : (M : ℝ)⁻¹ • ∑ l : Fin M, gLoc l - finiteSumGrad gradLoc W =
      (M : ℝ)⁻¹ • ∑ l : Fin M, (gLoc l - gradLoc l W) := by
    rw [finiteSumGrad_def, ← smul_sub, ← Finset.sum_sub_distrib]
  rw [heq]
  have hE := norm_finset_avg_sq_le Finset.univ
    (fun l : Fin M ↦ matToEucl m n (gLoc l - gradLoc l W))
  simpa only [Finset.card_univ, Fintype.card_fin, ← map_sum, ← map_smul, norm_matToEucl] using hE

/-- Local client EF21 gradient estimator update (`\label{eq:est_ef21_1}`):
`gLocPrev + C ξ (gradLoc wNext - gLocPrev)`. -/
def ef21LocalGradUpdate {m n : ℕ} {Ξ : Type*}
    (gradLoc : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (C : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (gLocPrev wNext : Matrix (Fin m) (Fin n) ℝ) (ξ : Ξ) :
    Matrix (Fin m) (Fin n) ℝ :=
  gLocPrev + C ξ (gradLoc wNext - gLocPrev)

theorem ef21LocalGradUpdate_def {m n : ℕ} {Ξ : Type*}
    (gradLoc : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (C : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (gLocPrev wNext : Matrix (Fin m) (Fin n) ℝ) (ξ : Ξ) :
    ef21LocalGradUpdate gradLoc C gLocPrev wNext ξ =
      gLocPrev + C ξ (gradLoc wNext - gLocPrev) :=
  rfl

private lemma measurable_ef21LocalGradUpdate {m n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {L : ℝ}
    {fLoc : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L fLoc gradLoc)
    {C : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hC_m : Measurable (Function.uncurry C)) :
    Measurable (fun z : (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ) × Ξ ↦
      ef21LocalGradUpdate gradLoc C z.1.1 z.1.2 z.2) := by
  let S := (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ) × Ξ
  have hgl : Measurable gradLoc := (measurable_of_hasLipschitzGrad hsmooth).2
  have hdiff : Measurable (fun z : S ↦ gradLoc z.1.2 - z.1.1) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    exact ((Matrix.measurable_apply (i := i) (j := j)).comp (hgl.comp measurable_fst.snd)).sub
      ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_fst.fst)
  have hcomp : Measurable (fun z : S ↦ C z.2 (gradLoc z.1.2 - z.1.1)) :=
    hC_m.comp (measurable_snd.prodMk hdiff)
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  exact ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_fst.fst).add
    ((Matrix.measurable_apply (i := i) (j := j)).comp hcomp)

private lemma matMemLpTwo_contractive_comp {Ω Ξ : Type*} {m𝒢 m₀ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (hm𝒢 : m𝒢 ≤ m₀)
    {m n : ℕ} {β : ℝ} {u : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hu_m : Measurable[m𝒢] u) (hu_lp : MatMemLpTwo u P)
    {η : Ω → Ξ} (hη : Measurable η)
    (hind : Indep (MeasurableSpace.comap η inferInstance) m𝒢 P)
    {C : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hC_m : Measurable (Function.uncurry C))
    (hC : Optimization.IsContractiveCompressor (matToEuclOp C) (P.map η) β) :
    MatMemLpTwo (fun a ↦ C (η a) (u a)) P := by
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
  have hC_sm : StronglyMeasurable (Function.uncurry (matToEuclOp C)) := by
    have hm : Measurable (Function.uncurry (matToEuclOp C)) := by
      change Measurable (fun z : Ξ × EuclideanSpace ℝ (Fin m × Fin n) ↦
        matToEucl m n (C z.1 ((matToEucl m n).symm z.2)))
      exact (measurable_matToEucl m n).comp
        (hC_m.comp (measurable_fst.prodMk ((measurable_matToEucl_symm m n).comp measurable_snd)))
    exact hm.stronglyMeasurable
  have hprod_lp := hC.memLp_prod_comp hC_sm hmat_lp
  have hprod_eq : (fun p : Matrix (Fin m) (Fin n) ℝ × Ξ ↦
        matToEuclOp C p.2 (matToEucl m n p.1)) =
      fun p ↦ matToEucl m n (C p.2 p.1) := by
    funext p; rw [matToEuclOp_apply]
  rw [hprod_eq, ← hprod_map] at hprod_lp
  have hp_lp : MemLp (fun a ↦ matToEucl m n (C (η a) (u a))) 2 P :=
    (memLp_map_measure_iff hprod_lp.aestronglyMeasurable
      (hu_amb.prodMk hη).aemeasurable).mp hprod_lp
  exact matMemLpTwo_iff_memLp_matToEucl.mpr hp_lp

private lemma matMemLpTwo_ef21LocalGradUpdate_step {Ω Ξ : Type*} {m𝒢 m₀ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (hm𝒢 : m𝒢 ≤ m₀)
    {m n : ℕ} {L β : ℝ}
    {fLoc : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L fLoc gradLoc)
    {gLocPrev wNext : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hgPrev_m : Measurable[m𝒢] gLocPrev) (hwNext_m : Measurable[m𝒢] wNext)
    (hgPrev_lp : MatMemLpTwo gLocPrev P) (hwNext_lp : MatMemLpTwo wNext P)
    {η : Ω → Ξ} (hη : Measurable η)
    (hind : Indep (MeasurableSpace.comap η inferInstance) m𝒢 P)
    {C : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hC_m : Measurable (Function.uncurry C))
    (hC : Optimization.IsContractiveCompressor (matToEuclOp C) (P.map η) β)
    {gLocNext : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hgNext_eq : ∀ ω, gLocNext ω = ef21LocalGradUpdate gradLoc C (gLocPrev ω) (wNext ω) (η ω)) :
    MatMemLpTwo gLocNext P := by
  have hgl : Measurable gradLoc := (measurable_of_hasLipschitzGrad hsmooth).2
  have hsub_mat : Measurable
      (fun p : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ↦ gradLoc p.1 - p.2) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    exact ((Matrix.measurable_apply (i := i) (j := j)).comp (hgl.comp measurable_fst)).sub
      ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_snd)
  have hd_m : Measurable[m𝒢] (fun ω ↦ gradLoc (wNext ω) - gLocPrev ω) :=
    hsub_mat.comp (hwNext_m.prodMk hgPrev_m)
  have hgrad_lp := memLp_two_gradLoc_comp_ef21 hsmooth hwNext_lp
  have hd_lp : MatMemLpTwo (fun ω ↦ gradLoc (wNext ω) - gLocPrev ω) P := fun i j ↦
    (hgrad_lp i j).sub (hgPrev_lp i j)
  have hcomp_lp := matMemLpTwo_contractive_comp hm𝒢 hd_m hd_lp hη hind hC_m hC
  intro i j
  have heq : (fun ω ↦ gLocNext ω i j) =
      fun ω ↦ gLocPrev ω i j + C (η ω) (gradLoc (wNext ω) - gLocPrev ω) i j := by
    funext ω; rw [hgNext_eq ω, ef21LocalGradUpdate_def, Matrix.add_apply]
  rw [heq]
  exact (hgPrev_lp i j).add (hcomp_lp i j)

/-- Pointwise expectation bound for one `EF21` client update (`\label{lem:aux_lemma_ef21}`). -/
theorem ef21_est_error_pointwise {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {m n : ℕ} {L β : ℝ}
    {fLoc : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L fLoc gradLoc)
    {η : Ω → Ξ} (hη : Measurable η)
    {μ : Measure Ξ} (hη_map : P.map η = μ)
    {C : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hC : Optimization.IsContractiveCompressor (matToEuclOp C) μ β)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (gLocPrev wPrev wNext : Matrix (Fin m) (Fin n) ℝ) :
    ∫ ω', ‖ef21LocalGradUpdate gradLoc C gLocPrev wNext (η ω') - gradLoc wNext‖ ^ 2 ∂P ≤
      √(1 - β) * ‖gLocPrev - gradLoc wPrev‖ ^ 2 +
        ((1 - β) * L ^ 2 / (1 - √(1 - β))) * ‖wNext - wPrev‖ ^ 2 := by
  let v : Matrix (Fin m) (Fin n) ℝ := gradLoc wNext - gLocPrev
  have hcongr : (fun ω' ↦ ‖ef21LocalGradUpdate gradLoc C gLocPrev wNext (η ω') -
        gradLoc wNext‖ ^ 2) =
      fun ω' ↦ ‖C (η ω') v - v‖ ^ 2 := by
    funext ω'
    congr 1
    congr 1
    dsimp only [ef21LocalGradUpdate, v]
    abel
  subst hη_map
  have : IsProbabilityMeasure (P.map η) :=
    (Measure.isProbabilityMeasure_map_iff hη.aemeasurable).mpr inferInstance
  have hmem := ((isContractiveCompressor_matToEuclOp_iff C β).mp hC v).1
  have hcontr : ∫ ω', ‖C (η ω') v - v‖ ^ 2 ∂P ≤ (1 - β) * ‖v‖ ^ 2 := by
    have hae_m : AEStronglyMeasurable (fun y : Ξ ↦ ‖C y v - v‖ ^ 2) (P.map η) := by
      have hsub_lp : MatMemLpTwo (fun y : Ξ ↦ C y v - v) (P.map η) := fun i j ↦
        (hmem i j).sub (memLp_const _)
      have heq : (fun y : Ξ ↦ ‖C y v - v‖ ^ 2) =
          fun y ↦ ‖matToEucl m n (C y v - v)‖ ^ 2 := by
        funext y; rw [norm_matToEucl]
      rw [heq]
      exact ((matMemLpTwo_iff_memLp_matToEucl.mp hsub_lp).aestronglyMeasurable.norm.pow 2)
    have him := (integral_map hη.aemeasurable hae_m).symm
    have hbind := ((isContractiveCompressor_matToEuclOp_iff C β).mp hC v).2
    change ∫ ω', ‖C (η ω') v - v‖ ^ 2 ∂P = ∫ y : Ξ, ‖C y v - v‖ ^ 2 ∂(P.map η) at him
    rw [him]
    exact hbind
  rw [hcongr]
  rcases eq_or_lt_of_le hβ1 with rfl | hβlt
  · simp only [sub_self, zero_mul, Real.sqrt_zero, sub_zero, div_one, add_zero] at hcontr ⊢
    exact hcontr
  · have h1β : 0 < 1 - β := sub_pos.mpr hβlt
    have hs_pos : 0 < √(1 - β) := Real.sqrt_pos.mpr h1β
    have hs_lt : √(1 - β) < 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt h1β.le (by linarith : 1 - β < 1)
    have h1s_pos : 0 < 1 - √(1 - β) := sub_pos.mpr hs_lt
    let θ : ℝ := (√(1 - β))⁻¹ - 1
    have hθ : 0 < θ := by
      dsimp only [θ]
      exact sub_pos.mpr ((one_lt_inv₀ hs_pos).mpr hs_lt)
    have hsplit : v = (gradLoc wPrev - gLocPrev) + (gradLoc wNext - gradLoc wPrev) := by
      dsimp only [v]; abel
    have hyoung : ‖v‖ ^ 2 ≤ (1 + θ) * ‖gLocPrev - gradLoc wPrev‖ ^ 2 +
        (1 + θ⁻¹) * ‖gradLoc wNext - gradLoc wPrev‖ ^ 2 := by
      have h := norm_add_sq_le_young_ef21 hθ (gradLoc wPrev - gLocPrev)
        (gradLoc wNext - gradLoc wPrev)
      rw [← hsplit, norm_sub_rev (gradLoc wPrev) gLocPrev] at h
      exact h
    have hlip : ‖gradLoc wNext - gradLoc wPrev‖ ^ 2 ≤ L ^ 2 * ‖wNext - wPrev‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hsmooth.lipschitz wNext wPrev) 2
      rwa [mul_pow] at hsq
    have hmul_lip : (1 + θ⁻¹) * ‖gradLoc wNext - gradLoc wPrev‖ ^ 2 ≤
        (1 + θ⁻¹) * (L ^ 2 * ‖wNext - wPrev‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hlip (by positivity)
    have hcoeff1 : (1 - β) * (1 + θ) = √(1 - β) := by
      have h1 : 1 + θ = (√(1 - β))⁻¹ := by dsimp only [θ]; ring
      rw [h1]
      field_simp [hs_pos.ne']
      exact (Real.sq_sqrt h1β.le).symm
    have hcoeff2 : (1 - β) * (1 + θ⁻¹) = (1 - β) / (1 - √(1 - β)) := by
      have hθ_eq : θ = (1 - √(1 - β)) / √(1 - β) := by
        dsimp only [θ]; field_simp [hs_pos.ne']
      have h1θ : 1 + θ⁻¹ = 1 / (1 - √(1 - β)) := by
        rw [hθ_eq, inv_div]
        field_simp [h1s_pos.ne']
        ring
      rw [h1θ]
      ring
    calc
      ∫ ω', ‖C (η ω') v - v‖ ^ 2 ∂P ≤ (1 - β) * ‖v‖ ^ 2 := hcontr
      _ ≤ (1 - β) * ((1 + θ) * ‖gLocPrev - gradLoc wPrev‖ ^ 2 +
            (1 + θ⁻¹) * (L ^ 2 * ‖wNext - wPrev‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) h1β.le
      _ = ((1 - β) * (1 + θ)) * ‖gLocPrev - gradLoc wPrev‖ ^ 2 +
            (((1 - β) * (1 + θ⁻¹)) * L ^ 2) * ‖wNext - wPrev‖ ^ 2 := by ring
      _ = √(1 - β) * ‖gLocPrev - gradLoc wPrev‖ ^ 2 +
            ((1 - β) * L ^ 2 / (1 - √(1 - β))) * ‖wNext - wPrev‖ ^ 2 := by
            rw [hcoeff1, hcoeff2]; ring

/-- Filtered conditional expectation bound for one `EF21` client update step. -/
theorem ef21_est_error_condExp_ae_le {Ω Ξ : Type*} {m𝒢 m₀ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (hm𝒢 : m𝒢 ≤ m₀)
    {m n : ℕ} {L β : ℝ}
    {fLoc : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L fLoc gradLoc)
    {gLocPrev wPrev wNext : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hgPrev_m : Measurable[m𝒢] gLocPrev) (hwPrev_m : Measurable[m𝒢] wPrev)
    (hwNext_m : Measurable[m𝒢] wNext)
    (hgPrev_lp : MatMemLpTwo gLocPrev P) (hwNext_lp : MatMemLpTwo wNext P)
    {η : Ω → Ξ} (hη : Measurable η) {μ : Measure Ξ} (hη_map : P.map η = μ)
    {C : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hC_m : Measurable (Function.uncurry C))
    (hC : Optimization.IsContractiveCompressor (matToEuclOp C) μ β)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hind : Indep (MeasurableSpace.comap η inferInstance) m𝒢 P) :
    P[fun ω' ↦ ‖ef21LocalGradUpdate gradLoc C (gLocPrev ω') (wNext ω') (η ω') -
        gradLoc (wNext ω')‖ ^ 2 | m𝒢] ≤ᵐ[P]
      fun ω' ↦ √(1 - β) * ‖gLocPrev ω' - gradLoc (wPrev ω')‖ ^ 2 +
        ((1 - β) * L ^ 2 / (1 - √(1 - β))) * ‖wNext ω' - wPrev ω'‖ ^ 2 := by
  let X : Ω → Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ×
      Matrix (Fin m) (Fin n) ℝ := fun ω' ↦ (gLocPrev ω', wPrev ω', wNext ω')
  have hX : Measurable[m𝒢] X := hgPrev_m.prodMk (hwPrev_m.prodMk hwNext_m)
  let S := (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ×
    Matrix (Fin m) (Fin n) ℝ) × Ξ
  let φ : S → ℝ := fun z ↦
    ‖ef21LocalGradUpdate gradLoc C z.1.1 z.1.2.2 z.2 - gradLoc z.1.2.2‖ ^ 2
  have hgl : Measurable gradLoc := (measurable_of_hasLipschitzGrad hsmooth).2
  have hupd_m := measurable_ef21LocalGradUpdate hsmooth hC_m
  have hφ_m : Measurable φ := by
    have hcomp : φ = fun z ↦ ‖matToEucl m n
        (ef21LocalGradUpdate gradLoc C z.1.1 z.1.2.2 z.2 - gradLoc z.1.2.2)‖ ^ 2 := by
      funext z; rw [norm_matToEucl]
    rw [hcomp]
    refine (continuous_norm.pow 2).measurable.comp ((measurable_matToEucl m n).comp ?_)
    have h1 : Measurable (fun z : S ↦ ef21LocalGradUpdate gradLoc C z.1.1 z.1.2.2 z.2) :=
      hupd_m.comp ((measurable_fst.fst.prodMk measurable_fst.snd.snd).prodMk measurable_snd)
    have h2 : Measurable (fun z : S ↦ gradLoc z.1.2.2) := hgl.comp measurable_fst.snd.snd
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    exact ((Matrix.measurable_apply (i := i) (j := j)).comp h1).sub
      ((Matrix.measurable_apply (i := i) (j := j)).comp h2)
  let gLocNext : Ω → Matrix (Fin m) (Fin n) ℝ := fun ω' ↦
    ef21LocalGradUpdate gradLoc C (gLocPrev ω') (wNext ω') (η ω')
  have hgNext_lp : MatMemLpTwo gLocNext P :=
    matMemLpTwo_ef21LocalGradUpdate_step hm𝒢 hsmooth hgPrev_m hwNext_m hgPrev_lp hwNext_lp
      hη hind hC_m (hη_map.symm ▸ hC) (fun _ ↦ rfl)
  have hgradNext_lp : MatMemLpTwo (fun ω' ↦ gradLoc (wNext ω')) P :=
    memLp_two_gradLoc_comp_ef21 hsmooth hwNext_lp
  have hint : Integrable (fun ω' ↦ φ (X ω', η ω')) P :=
    MatMemLpTwo.integrable_norm_sq (fun i j ↦ (hgNext_lp i j).sub (hgradNext_lp i j))
  have : IsProbabilityMeasure (P.map η) :=
    (Measure.isProbabilityMeasure_map_iff hη.aemeasurable).mpr inferInstance
  exact condExp_comp_ae_le_of_indep hm𝒢 hX hη hind hφ_m.stronglyMeasurable hint fun x ↦
    ef21_est_error_pointwise (P := P.map η) hsmooth measurable_id
      (Measure.map_id.trans hη_map) hC hβ0 hβ1 x.1 x.2.1 x.2.2

/-- Per-client unconditional `EF21` error recursion (`\label{lem:aux_lemma_ef21}`). -/
theorem ef21_est_error_le {Ω Ξ : Type*} {m𝒢 m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (hm𝒢 : m𝒢 ≤ m₀)
    {m n : ℕ} {L β : ℝ}
    {fLoc : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L fLoc gradLoc)
    {gLocPrev wPrev wNext : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hgPrev_m : Measurable[m𝒢] gLocPrev) (hwPrev_m : Measurable[m𝒢] wPrev)
    (hwNext_m : Measurable[m𝒢] wNext)
    (hgPrev_lp : MatMemLpTwo gLocPrev P) (hwPrev_lp : MatMemLpTwo wPrev P)
    (hwNext_lp : MatMemLpTwo wNext P)
    {η : Ω → Ξ} (hη : Measurable η) {μ : Measure Ξ} (hη_map : P.map η = μ)
    {C : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hC_m : Measurable (Function.uncurry C))
    (hC : Optimization.IsContractiveCompressor (matToEuclOp C) μ β)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hind : Indep (MeasurableSpace.comap η inferInstance) m𝒢 P) :
    ∫ ω', ‖ef21LocalGradUpdate gradLoc C (gLocPrev ω') (wNext ω') (η ω') -
        gradLoc (wNext ω')‖ ^ 2 ∂P ≤
      √(1 - β) * ∫ ω', ‖gLocPrev ω' - gradLoc (wPrev ω')‖ ^ 2 ∂P +
        ((1 - β) * L ^ 2 / (1 - √(1 - β))) * ∫ ω', ‖wNext ω' - wPrev ω'‖ ^ 2 ∂P := by
  have hae := ef21_est_error_condExp_ae_le hm𝒢 hsmooth hgPrev_m hwPrev_m hwNext_m
    hgPrev_lp hwNext_lp hη hη_map hC_m hC hβ0 hβ1 hind
  have hgradPrev_lp := memLp_two_gradLoc_comp_ef21 hsmooth hwPrev_lp
  have hdiffG_sq : Integrable (fun ω' ↦ ‖gLocPrev ω' - gradLoc (wPrev ω')‖ ^ 2) P :=
    MatMemLpTwo.integrable_norm_sq (fun i j ↦ (hgPrev_lp i j).sub (hgradPrev_lp i j))
  have hdiffW_sq : Integrable (fun ω' ↦ ‖wNext ω' - wPrev ω'‖ ^ 2) P :=
    MatMemLpTwo.integrable_norm_sq (fun i j ↦ (hwNext_lp i j).sub (hwPrev_lp i j))
  have hrhs_int : Integrable (fun ω' ↦
      √(1 - β) * ‖gLocPrev ω' - gradLoc (wPrev ω')‖ ^ 2 +
        ((1 - β) * L ^ 2 / (1 - √(1 - β))) * ‖wNext ω' - wPrev ω'‖ ^ 2) P :=
    (hdiffG_sq.const_mul _).add (hdiffW_sq.const_mul _)
  have hmono := integral_mono_ae integrable_condExp hrhs_int hae
  rw [integral_condExp hm𝒢, integral_add (hdiffG_sq.const_mul _) (hdiffW_sq.const_mul _),
    integral_const_mul, integral_const_mul] at hmono
  exact hmono

/-- Lemma `\label{lem:aux_lemma_ef21}`: client-averaged `EF21` gradient estimator error
recursion across `M` clients. -/
theorem ef21_avg_est_error_le {Ω Ξ : Type*} {m𝒢 m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (hm𝒢 : m𝒢 ≤ m₀)
    {m n M : ℕ} [NeZero M] {L β : ℝ}
    {fLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmoothLoc : ∀ l : Fin M, TauCeti.HasLipschitzGrad L (fLoc l) (gradLoc l))
    {gLocPrev : Fin M → Ω → Matrix (Fin m) (Fin n) ℝ}
    {wPrev wNext : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hgPrev_m : ∀ l : Fin M, Measurable[m𝒢] (gLocPrev l))
    (hwPrev_m : Measurable[m𝒢] wPrev) (hwNext_m : Measurable[m𝒢] wNext)
    (hgPrev_lp : ∀ l : Fin M, MatMemLpTwo (gLocPrev l) P)
    (hwPrev_lp : MatMemLpTwo wPrev P) (hwNext_lp : MatMemLpTwo wNext P)
    {ξ : Ω → (Fin M → Ξ)} (hξ : Measurable ξ)
    {μ : Fin M → Measure Ξ} (hξ_map : ∀ l : Fin M, P.map (fun ω' ↦ ξ ω' l) = μ l)
    {C : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hC_m : ∀ l : Fin M, Measurable (Function.uncurry (C l)))
    (hC : ∀ l : Fin M, Optimization.IsContractiveCompressor (matToEuclOp (C l)) (μ l) β)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hind : ∀ l : Fin M,
      Indep (MeasurableSpace.comap (fun ω' ↦ ξ ω' l) inferInstance) m𝒢 P) :
    (M : ℝ)⁻¹ * ∑ l : Fin M,
        ∫ ω', ‖ef21LocalGradUpdate (gradLoc l) (C l) (gLocPrev l ω') (wNext ω') (ξ ω' l) -
          gradLoc l (wNext ω')‖ ^ 2 ∂P ≤
      √(1 - β) * ((M : ℝ)⁻¹ * ∑ l : Fin M,
          ∫ ω', ‖gLocPrev l ω' - gradLoc l (wPrev ω')‖ ^ 2 ∂P) +
        ((1 - β) * L ^ 2 / (1 - √(1 - β))) * ∫ ω', ‖wNext ω' - wPrev ω'‖ ^ 2 ∂P := by
  have hsum : ∑ l : Fin M,
        ∫ ω', ‖ef21LocalGradUpdate (gradLoc l) (C l) (gLocPrev l ω') (wNext ω') (ξ ω' l) -
          gradLoc l (wNext ω')‖ ^ 2 ∂P ≤
      √(1 - β) * (∑ l : Fin M, ∫ ω', ‖gLocPrev l ω' - gradLoc l (wPrev ω')‖ ^ 2 ∂P) +
        (M : ℝ) * (((1 - β) * L ^ 2 / (1 - √(1 - β))) *
          ∫ ω', ‖wNext ω' - wPrev ω'‖ ^ 2 ∂P) := by
    calc
      ∑ l : Fin M,
          ∫ ω', ‖ef21LocalGradUpdate (gradLoc l) (C l) (gLocPrev l ω') (wNext ω') (ξ ω' l) -
            gradLoc l (wNext ω')‖ ^ 2 ∂P
          ≤ ∑ l : Fin M, (√(1 - β) * ∫ ω', ‖gLocPrev l ω' - gradLoc l (wPrev ω')‖ ^ 2 ∂P +
              ((1 - β) * L ^ 2 / (1 - √(1 - β))) *
                ∫ ω', ‖wNext ω' - wPrev ω'‖ ^ 2 ∂P) :=
            Finset.sum_le_sum fun l _ ↦
              ef21_est_error_le hm𝒢 (hsmoothLoc l) (hgPrev_m l) hwPrev_m hwNext_m (hgPrev_lp l)
                hwPrev_lp hwNext_lp ((measurable_pi_apply l).comp hξ) (hξ_map l) (hC_m l) (hC l)
                hβ0 hβ1 (hind l)
      _ = √(1 - β) * (∑ l : Fin M, ∫ ω', ‖gLocPrev l ω' - gradLoc l (wPrev ω')‖ ^ 2 ∂P) +
            (M : ℝ) * (((1 - β) * L ^ 2 / (1 - √(1 - β))) *
              ∫ ω', ‖wNext ω' - wPrev ω'‖ ^ 2 ∂P) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
              nsmul_eq_mul]
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (M : ℝ)⁻¹)
  have halg : (M : ℝ)⁻¹ * (√(1 - β) *
        (∑ l : Fin M, ∫ ω', ‖gLocPrev l ω' - gradLoc l (wPrev ω')‖ ^ 2 ∂P) +
      (M : ℝ) * (((1 - β) * L ^ 2 / (1 - √(1 - β))) *
        ∫ ω', ‖wNext ω' - wPrev ω'‖ ^ 2 ∂P)) =
      √(1 - β) * ((M : ℝ)⁻¹ * ∑ l : Fin M,
          ∫ ω', ‖gLocPrev l ω' - gradLoc l (wPrev ω')‖ ^ 2 ∂P) +
        ((1 - β) * L ^ 2 / (1 - √(1 - β))) * ∫ ω', ‖wNext ω' - wPrev ω'‖ ^ 2 ∂P := by
    field_simp [hMpos.ne']
  linarith

/-- Inductive `L²` stability along `Fed-Bernoulli-LoRA-EF21` trajectories. -/
theorem matMemLpTwo_ef21_iter {m n r M : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ]
    {mℱ m𝒢 : ℕ → MeasurableSpace Ω} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    [IsProbabilityMeasure P] (hmℱ_le : ∀ t, mℱ t ≤ m𝒢 t) (hm𝒢 : ∀ t, m𝒢 t ≤ m₀)
    {L β γ : ℝ} {fLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmoothLoc : ∀ l : Fin M, TauCeti.HasLipschitzGrad L (fLoc l) (gradLoc l))
    {W G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ}
    {G_loc : ℕ → Fin M → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hGLoc_m : ∀ t (l : Fin M), Measurable[mℱ t] (G_loc t l))
    (hWsucc_m : ∀ t, Measurable[m𝒢 t] (W (t + 1)))
    (hW0_lp : MatMemLpTwo (W 0) P) (hG0_lp : ∀ l : Fin M, MatMemLpTwo (G_loc 0 l) P)
    {c : ℕ → Ω → Bool} (hc : ∀ t, Measurable (c t))
    {B : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ} (hB : ∀ t, Measurable (B t))
    {A : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ} (hA : ∀ t, Measurable (A t))
    {ξ : ℕ → Ω → (Fin M → Ξ)} (hξ : ∀ t, Measurable (ξ t))
    {μ : ℕ → Fin M → Measure Ξ}
    (hξ_map : ∀ t (l : Fin M), P.map (fun ω' ↦ ξ t ω' l) = μ t l)
    (hind_ef21 : ∀ t (l : Fin M),
      Indep (MeasurableSpace.comap (fun ω' ↦ ξ t ω' l) inferInstance) (m𝒢 t) P)
    {C : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hC_m : ∀ l : Fin M, Measurable (Function.uncurry (C l)))
    (hC : ∀ t (l : Fin M), Optimization.IsContractiveCompressor (matToEuclOp (C l)) (μ t l) β)
    (hWstep : ∀ t ω',
      W (t + 1) ω' = bernoulliLoraStep γ (W t ω') (c t ω') (B t ω') (A t ω') (G t ω'))
    (hG_avg : ∀ t ω', G t ω' = (M : ℝ)⁻¹ • ∑ l : Fin M, G_loc t l ω')
    (hG_loc_step : ∀ t (l : Fin M) ω', G_loc (t + 1) l ω' =
      ef21LocalGradUpdate (gradLoc l) (C l) (G_loc t l ω') (W (t + 1) ω') (ξ t ω' l)) :
    ∀ t : ℕ, MatMemLpTwo (W t) P ∧ (∀ l : Fin M, MatMemLpTwo (G_loc t l) P) ∧
      MatMemLpTwo (G t) P := by
  have havg_lp : ∀ {g : Fin M → Ω → Matrix (Fin m) (Fin n) ℝ}
      {gBar : Ω → Matrix (Fin m) (Fin n) ℝ},
      (∀ l : Fin M, MatMemLpTwo (g l) P) → (∀ ω', gBar ω' = (M : ℝ)⁻¹ • ∑ l : Fin M, g l ω') →
      MatMemLpTwo gBar P := by
    intro g gBar hg havg i j
    have heq : (fun ω' ↦ gBar ω' i j) = fun ω' ↦ (M : ℝ)⁻¹ * ∑ l : Fin M, g l ω' i j := by
      funext ω'; simp [havg ω', Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [heq]
    exact (memLp_finsetSum Finset.univ fun l _ ↦ hg l i j).const_mul (M : ℝ)⁻¹
  have hmain : ∀ t : ℕ, MatMemLpTwo (W t) P ∧ ∀ l : Fin M, MatMemLpTwo (G_loc t l) P := by
    intro t
    induction t with
    | zero => exact ⟨hW0_lp, hG0_lp⟩
    | succ t ih =>
      have hG_lp : MatMemLpTwo (G t) P := havg_lp ih.2 (hG_avg t)
      have hW_next : MatMemLpTwo (W (t + 1)) P := by
        have hfn : W (t + 1) =
            fun ω' ↦ bernoulliLoraStep γ (W t ω') (c t ω') (B t ω') (A t ω') (G t ω') :=
          funext (hWstep t)
        rw [hfn]
        exact matMemLpTwo_bernoulliLoraStep γ ih.1 (hc t) (hB t) (hA t) hG_lp
      have hGLoc_next : ∀ l : Fin M, MatMemLpTwo (G_loc (t + 1) l) P := fun l ↦
        matMemLpTwo_ef21LocalGradUpdate_step (hm𝒢 t) (hsmoothLoc l)
          ((hGLoc_m t l).mono (hmℱ_le t) le_rfl) (hWsucc_m t) (ih.2 l) hW_next
          ((measurable_pi_apply l).comp (hξ t)) (hind_ef21 t l) (hC_m l)
          ((hξ_map t l).symm ▸ hC t l) (hG_loc_step t l)
      exact ⟨hW_next, hGLoc_next⟩
  intro t
  exact ⟨(hmain t).1, (hmain t).2, havg_lp (hmain t).2 (hG_avg t)⟩

private lemma measurable_avg_ef21 {Ω : Type*} {m₀ : MeasurableSpace Ω} {m n M : ℕ}
    (gLoc : Fin M → Ω → Matrix (Fin m) (Fin n) ℝ)
    (g : Ω → Matrix (Fin m) (Fin n) ℝ)
    (hgm : ∀ l : Fin M, Measurable[m₀] (gLoc l))
    (havg : ∀ ω', g ω' = (M : ℝ)⁻¹ • ∑ l : Fin M, gLoc l ω') :
    Measurable[m₀] g := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  have heq : (fun ω' ↦ g ω' i j) = fun ω' ↦ (M : ℝ)⁻¹ * ∑ l : Fin M, gLoc l ω' i j := by
    funext ω'; simp [havg ω', Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [heq]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ ↦
    (Matrix.measurable_apply (i := i) (j := j)).comp (hgm l))

/-- Sharper Appendix D.3 smooth non-convex convergence rate for `Fed-Bernoulli-LoRA-EF21`
(`\label{th:B_LoRA_EF21}`). -/
theorem ef21_non_cvx {m n r M : ℕ} [NeZero m] [NeZero n] [NeZero M]
    {Ω Ξ : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {mℱ m𝒢 : ℕ → MeasurableSpace Ω} (hmℱ_le : ∀ t, mℱ t ≤ m𝒢 t) (hm𝒢 : ∀ t, m𝒢 t ≤ m₀)
    {L fStar γ p β : ℝ}
    {fLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmoothLoc : ∀ l : Fin M, TauCeti.HasLipschitzGrad L (fLoc l) (gradLoc l))
    (hlow : ∀ W, fStar ≤ finiteSumObj fLoc W)
    (hL : 0 < L) (hγ : 0 < γ)
    {W G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ}
    {G_loc : ℕ → Fin M → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hWm : ∀ t, Measurable[mℱ t] (W t))
    (hGLoc_m : ∀ t (l : Fin M), Measurable[mℱ t] (G_loc t l))
    (hWsucc_m : ∀ t, Measurable[m𝒢 t] (W (t + 1)))
    (hW0_lp : MatMemLpTwo (W 0) P) (hG0_lp : ∀ l : Fin M, MatMemLpTwo (G_loc 0 l) P)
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
    {ξ : ℕ → Ω → (Fin M → Ξ)} (hξ : ∀ t, Measurable (ξ t))
    {μ : ℕ → Fin M → Measure Ξ}
    (hξ_map : ∀ t (l : Fin M), P.map (fun ω' ↦ ξ t ω' l) = μ t l)
    (hind_ef21 : ∀ t (l : Fin M),
      Indep (MeasurableSpace.comap (fun ω' ↦ ξ t ω' l) inferInstance) (m𝒢 t) P)
    {C : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hC_m : ∀ l : Fin M, Measurable (Function.uncurry (C l)))
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hC : ∀ t (l : Fin M), Optimization.IsContractiveCompressor (matToEuclOp (C l)) (μ t l) β)
    (hWstep : ∀ t ω',
      W (t + 1) ω' = bernoulliLoraStep γ (W t ω') (c t ω') (B t ω') (A t ω') (G t ω'))
    (hG_avg : ∀ t ω', G t ω' = (M : ℝ)⁻¹ • ∑ l : Fin M, G_loc t l ω')
    (hG_loc_step : ∀ t (l : Fin M) ω', G_loc (t + 1) l ω' =
      ef21LocalGradUpdate (gradLoc l) (C l) (G_loc t l ω') (W (t + 1) ω') (ξ t ω' l))
    {T : ℕ} (hT : 0 < T) (hlam : 0 < lambdaMinP p HbarB hHB HbarA hHA)
    (hγ_le : γ ≤ 1 / (L * (1 + √(lambdaMaxP p HbarB hHB HbarA hHA * (1 - β)) /
      (1 - √(1 - β))))) :
    let G0_hat := (M : ℝ)⁻¹ * ∑ l : Fin M, ∫ ω', ‖G_loc 0 l ω' - gradLoc l (W 0 ω')‖ ^ 2 ∂P
    ∫ x : ℕ × Ω, ‖finiteSumGrad gradLoc (W x.1 x.2)‖ ^ 2
        ∂((uniformIndexMeasure T).prod P) ≤
      2 * (∫ ω', (finiteSumObj fLoc (W 0 ω') - fStar) ∂P) /
          (γ * lambdaMinP p HbarB hHB HbarA hHA * T) +
        (G0_hat / ((1 - √(1 - β)) * T)) *
          (lambdaMaxP p HbarB hHB HbarA hHA / lambdaMinP p HbarB hHB HbarA hHA) := by
  let f := finiteSumObj fLoc
  let grad := finiteSumGrad gradLoc
  have hsmooth := hasLipschitzGrad_finiteSum hsmoothLoc
  let lamMin := lambdaMinP p HbarB hHB HbarA hHA
  let lamMax := lambdaMaxP p HbarB hHB HbarA hHA
  have hlamMax_nn : 0 ≤ lamMax :=
    lambdaMaxP_nonneg_of_proj_ef21 (hc 0) (hB 0) (hA 0) hp0 hp1 (hpc 0) (hcB 0) (hcA 0)
      ((hHB_eq 0).symm ▸ hHB) ((hHA_eq 0).symm ▸ hHA)
      |>.trans_eq (lambdaMaxP_congr_ef21 p _ hHB _ hHA (hHB_eq 0) (hHA_eq 0))
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  have h1s_pos : 0 < 1 - √(1 - β) := one_sub_sqrt_one_sub_pos_ef21 hβ0 hβ1
  have hGm : ∀ t, Measurable[mℱ t] (G t) := fun t ↦
    measurable_avg_ef21 (G_loc t) (G t) (hGLoc_m t) (hG_avg t)
  have hWG := matMemLpTwo_ef21_iter hmℱ_le hm𝒢 hsmoothLoc hGLoc_m hWsucc_m hW0_lp hG0_lp
    hc hB hA hξ hξ_map hind_ef21 hC_m hC hWstep hG_avg hG_loc_step
  let G_hat : ℕ → ℝ := fun t ↦
    (M : ℝ)⁻¹ * ∑ l : Fin M, ∫ ω', ‖G_loc t l ω' - gradLoc l (W t ω')‖ ^ 2 ∂P
  let Φ : ℕ → ℝ := fun t ↦ (∫ ω', (f (W t ω') - fStar) ∂P) +
    (γ * lamMax / (2 * (1 - √(1 - β)))) * G_hat t
  have hcoeff_sq : 0 ≤ 1 / (2 * γ) - L / 2 -
      (lamMax * (1 - β) / (2 * (1 - √(1 - β)) ^ 2)) * γ * L ^ 2 := by
    have hC0 : 0 ≤ lamMax * (1 - β) / (2 * (1 - √(1 - β)) ^ 2) := by positivity
    have h2C : 2 * (lamMax * (1 - β) / (2 * (1 - √(1 - β)) ^ 2)) =
        (lamMax * (1 - β)) / (1 - √(1 - β)) ^ 2 := by
      field_simp [h1s_pos.ne']
    have hsqrt_eq : √(2 * (lamMax * (1 - β) / (2 * (1 - √(1 - β)) ^ 2))) =
        √(lamMax * (1 - β)) / (1 - √(1 - β)) := by
      rw [h2C, Real.sqrt_div (mul_nonneg hlamMax_nn h1β), Real.sqrt_sq h1s_pos.le]
    refine step_lyapunov_coeff_nonneg_ef21 hγ hL hC0 ?_
    rwa [hsqrt_eq]
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hstep_lyap : ∀ t : ℕ,
      (γ * lamMin / 2) * ∫ ω', ‖grad (W t ω')‖ ^ 2 ∂P ≤ Φ t - Φ (t + 1) := fun t ↦ by
    have hHBt : (matIntegral (fun ω' ↦ leftProj (B t ω')) P).IsHermitian :=
      (hHB_eq t).symm ▸ hHB
    have hHAt : (matIntegral (fun ω' ↦ rightProj (A t ω')) P).IsHermitian :=
      (hHA_eq t).symm ▸ hHA
    have hdesc := integral_bernoulliLora_descent_le ((hmℱ_le t).trans (hm𝒢 t)) hsmooth hlow hγ
      (hWm t) (hGm t) (hWG t).1 (hWG t).2.2 (hc t) (hB t) (hA t) hp0 hp1 (hpc t)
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
      lambdaMinP_congr_ef21 p hHBt hHB hHAt hHA (hHB_eq t) (hHA_eq t)
    have hmax_eq : lambdaMaxP p (matIntegral (fun ω' ↦ leftProj (B t ω')) P) hHBt
        (matIntegral (fun ω' ↦ rightProj (A t ω')) P) hHAt = lamMax :=
      lambdaMaxP_congr_ef21 p hHBt hHB hHAt hHA (hHB_eq t) (hHA_eq t)
    rw [← hWfn_int, ← hWdiff_int, hmin_eq, hmax_eq] at hdesc
    have hG_err_le : ∫ ω', ‖G t ω' - grad (W t ω')‖ ^ 2 ∂P ≤ G_hat t := by
      have hG_diff_int : Integrable (fun ω' ↦ ‖G t ω' - grad (W t ω')‖ ^ 2) P :=
        MatMemLpTwo.integrable_norm_sq
          (fun i j ↦ ((hWG t).2.2 i j).sub ((memLp_two_gradLoc_comp_ef21 hsmooth (hWG t).1) i j))
      have hloc_int : ∀ l : Fin M,
          Integrable (fun ω' ↦ ‖G_loc t l ω' - gradLoc l (W t ω')‖ ^ 2) P := fun l ↦
        MatMemLpTwo.integrable_norm_sq (fun i j ↦
          ((hWG t).2.1 l i j).sub ((memLp_two_gradLoc_comp_ef21 (hsmoothLoc l) (hWG t).1) i j))
      have hsum_int : Integrable (fun ω' ↦ (M : ℝ)⁻¹ * ∑ l : Fin M,
          ‖G_loc t l ω' - gradLoc l (W t ω')‖ ^ 2) P :=
        (integrable_finsetSum _ fun l _ ↦ hloc_int l).const_mul (M : ℝ)⁻¹
      have hpt := integral_mono hG_diff_int hsum_int fun ω' ↦ by
        rw [hG_avg t ω']
        exact norm_avg_sub_grad_sq_le_ef21 (fun l ↦ G_loc t l ω') gradLoc (W t ω')
      rwa [integral_const_mul, integral_finsetSum _ fun l _ ↦ hloc_int l] at hpt
    have herr := ef21_avg_est_error_le (hm𝒢 t) hsmoothLoc
      (fun l ↦ (hGLoc_m t l).mono (hmℱ_le t) le_rfl)
      ((hWm t).mono (hmℱ_le t) le_rfl) (hWsucc_m t)
      (hWG t).2.1 (hWG t).1 (hWG (t + 1)).1 (hξ t) (hξ_map t) hC_m (hC t) hβ0 hβ1
      (hind_ef21 t)
    have hGnext_eq : G_hat (t + 1) = (M : ℝ)⁻¹ * ∑ l : Fin M,
        ∫ ω', ‖ef21LocalGradUpdate (gradLoc l) (C l) (G_loc t l ω') (W (t + 1) ω')
          (ξ t ω' l) - gradLoc l (W (t + 1) ω')‖ ^ 2 ∂P := by
      dsimp only [G_hat]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      exact integral_congr_ae (ae_of_all P fun ω' ↦ by dsimp only; rw [hG_loc_step t l ω'])
    rw [← hGnext_eq] at herr
    have herr_mul := mul_le_mul_of_nonneg_left herr
      (by positivity : 0 ≤ γ * lamMax / (2 * (1 - √(1 - β))))
    have hG_err_mul := mul_le_mul_of_nonneg_left hG_err_le (by positivity : 0 ≤ γ * lamMax / 2)
    have hG_comb : γ * lamMax / 2 + γ * lamMax / (2 * (1 - √(1 - β))) * √(1 - β) =
        γ * lamMax / (2 * (1 - √(1 - β))) := by
      field_simp [h1s_pos.ne']; ring
    have hW_comb : γ * lamMax / (2 * (1 - √(1 - β))) * ((1 - β) * L ^ 2 / (1 - √(1 - β))) =
        (lamMax * (1 - β) / (2 * (1 - √(1 - β)) ^ 2)) * γ * L ^ 2 := by
      field_simp [h1s_pos.ne']
    rw [mul_add, ← mul_assoc (γ * lamMax / (2 * (1 - √(1 - β)))) √(1 - β),
      ← mul_assoc (γ * lamMax / (2 * (1 - √(1 - β)))) ((1 - β) * L ^ 2 / (1 - √(1 - β))),
      hW_comb] at herr_mul
    have hW_nn : 0 ≤ ∫ ω', ‖W (t + 1) ω' - W t ω'‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hdrop := mul_nonneg hcoeff_sq hW_nn
    dsimp only [Φ, G_hat, f, grad] at *
    have hG_add : γ * lamMax / 2 * ((M : ℝ)⁻¹ * ∑ l : Fin M,
            ∫ ω', ‖G_loc t l ω' - gradLoc l (W t ω')‖ ^ 2 ∂P) +
          γ * lamMax / (2 * (1 - √(1 - β))) * √(1 - β) * ((M : ℝ)⁻¹ * ∑ l : Fin M,
            ∫ ω', ‖G_loc t l ω' - gradLoc l (W t ω')‖ ^ 2 ∂P) =
        γ * lamMax / (2 * (1 - √(1 - β))) * ((M : ℝ)⁻¹ * ∑ l : Fin M,
            ∫ ω', ‖G_loc t l ω' - gradLoc l (W t ω')‖ ^ 2 ∂P) := by
      rw [← add_mul, hG_comb]
    have hW_sub : -((1 / (2 * γ) - L / 2) * ∫ ω', ‖W (t + 1) ω' - W t ω'‖ ^ 2 ∂P) +
        (lamMax * (1 - β) / (2 * (1 - √(1 - β)) ^ 2) * γ * L ^ 2) *
          ∫ ω', ‖W (t + 1) ω' - W t ω'‖ ^ 2 ∂P =
        -((1 / (2 * γ) - L / 2 - lamMax * (1 - β) / (2 * (1 - √(1 - β)) ^ 2) * γ * L ^ 2) *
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
      (mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)))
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
        2 * (γ * lamMax / (2 * (1 - √(1 - β))) * G_hat 0) / (γ * lamMin * T) := by
    dsimp only [Φ]
    rw [mul_add, add_div]
  have hΦ0_term2 :
      2 * (γ * lamMax / (2 * (1 - √(1 - β))) * G_hat 0) / (γ * lamMin * T) =
        (G_hat 0 / ((1 - √(1 - β)) * T)) * (lamMax / lamMin) := by
    field_simp [hγ.ne', hlam.ne', hTpos.ne', h1s_pos.ne']
  linarith

/-- Main Theorem `\label{th:B_LoRA_EF21}` (line 453) corollary with `2 / β` variance factor. -/
theorem ef21_non_cvx_main {m n r M : ℕ} [NeZero m] [NeZero n] [NeZero M]
    {Ω Ξ : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {mℱ m𝒢 : ℕ → MeasurableSpace Ω} (hmℱ_le : ∀ t, mℱ t ≤ m𝒢 t) (hm𝒢 : ∀ t, m𝒢 t ≤ m₀)
    {L fStar γ p β : ℝ}
    {fLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmoothLoc : ∀ l : Fin M, TauCeti.HasLipschitzGrad L (fLoc l) (gradLoc l))
    (hlow : ∀ W, fStar ≤ finiteSumObj fLoc W)
    (hL : 0 < L) (hγ : 0 < γ)
    {W G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ}
    {G_loc : ℕ → Fin M → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hWm : ∀ t, Measurable[mℱ t] (W t))
    (hGLoc_m : ∀ t (l : Fin M), Measurable[mℱ t] (G_loc t l))
    (hWsucc_m : ∀ t, Measurable[m𝒢 t] (W (t + 1)))
    (hW0_lp : MatMemLpTwo (W 0) P) (hG0_lp : ∀ l : Fin M, MatMemLpTwo (G_loc 0 l) P)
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
    {ξ : ℕ → Ω → (Fin M → Ξ)} (hξ : ∀ t, Measurable (ξ t))
    {μ : ℕ → Fin M → Measure Ξ}
    (hξ_map : ∀ t (l : Fin M), P.map (fun ω' ↦ ξ t ω' l) = μ t l)
    (hind_ef21 : ∀ t (l : Fin M),
      Indep (MeasurableSpace.comap (fun ω' ↦ ξ t ω' l) inferInstance) (m𝒢 t) P)
    {C : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hC_m : ∀ l : Fin M, Measurable (Function.uncurry (C l)))
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hC : ∀ t (l : Fin M), Optimization.IsContractiveCompressor (matToEuclOp (C l)) (μ t l) β)
    (hWstep : ∀ t ω',
      W (t + 1) ω' = bernoulliLoraStep γ (W t ω') (c t ω') (B t ω') (A t ω') (G t ω'))
    (hG_avg : ∀ t ω', G t ω' = (M : ℝ)⁻¹ • ∑ l : Fin M, G_loc t l ω')
    (hG_loc_step : ∀ t (l : Fin M) ω', G_loc (t + 1) l ω' =
      ef21LocalGradUpdate (gradLoc l) (C l) (G_loc t l ω') (W (t + 1) ω') (ξ t ω' l))
    {T : ℕ} (hT : 0 < T) (hlam : 0 < lambdaMinP p HbarB hHB HbarA hHA)
    (hγ_le : γ ≤ 1 / (L * (1 + √(lambdaMaxP p HbarB hHB HbarA hHA * (1 - β)) /
      (1 - √(1 - β))))) :
    let G0_hat := (M : ℝ)⁻¹ * ∑ l : Fin M, ∫ ω', ‖G_loc 0 l ω' - gradLoc l (W 0 ω')‖ ^ 2 ∂P
    ∫ x : ℕ × Ω, ‖finiteSumGrad gradLoc (W x.1 x.2)‖ ^ 2
        ∂((uniformIndexMeasure T).prod P) ≤
      2 * (∫ ω', (finiteSumObj fLoc (W 0 ω') - fStar) ∂P) /
          (γ * lambdaMinP p HbarB hHB HbarA hHA * T) +
        (2 * G0_hat / (β * T)) *
          (lambdaMaxP p HbarB hHB HbarA hHA / lambdaMinP p HbarB hHB HbarA hHA) := by
  have hmain := ef21_non_cvx hmℱ_le hm𝒢 hsmoothLoc hlow hL hγ hWm hGLoc_m hWsucc_m hW0_lp
    hG0_lp hc hB hA hp0 hp1 hpc hcB hcA hind_sketch hHB hHA hHB_eq hHA_eq hξ hξ_map hind_ef21
    hC_m hβ0 hβ1 hC hWstep hG_avg hG_loc_step hT hlam hγ_le
  have h1s_pos : 0 < 1 - √(1 - β) := one_sub_sqrt_one_sub_pos_ef21 hβ0 hβ1
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  have hs_le : √(1 - β) ≤ 1 := by
    refine Real.sqrt_le_one.mpr ?_
    linarith
  have hprod_eq : (1 + √(1 - β)) * (1 - √(1 - β)) = β := by
    have hsq := Real.mul_self_sqrt h1β
    linarith
  have hβ_le : β / 2 ≤ 1 - √(1 - β) := by nlinarith
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hG0_nn : 0 ≤ (M : ℝ)⁻¹ * ∑ l : Fin M,
      ∫ ω', ‖G_loc 0 l ω' - gradLoc l (W 0 ω')‖ ^ 2 ∂P :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have hlamMax_nn : 0 ≤ lambdaMaxP p HbarB hHB HbarA hHA :=
    hlam.le.trans (lambdaMinP_le_lambdaMaxP hp0 hp1 hHB hHA)
  have hdiv_le : ((M : ℝ)⁻¹ * ∑ l : Fin M,
        ∫ ω', ‖G_loc 0 l ω' - gradLoc l (W 0 ω')‖ ^ 2 ∂P) / ((1 - √(1 - β)) * T) ≤
      2 * ((M : ℝ)⁻¹ * ∑ l : Fin M,
        ∫ ω', ‖G_loc 0 l ω' - gradLoc l (W 0 ω')‖ ^ 2 ∂P) / (β * T) := by
    have hinv_le : ((1 - √(1 - β)) * T)⁻¹ ≤ (β * T / 2)⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith)
    have hmul := mul_le_mul_of_nonneg_left hinv_le hG0_nn
    have hlhs : ((M : ℝ)⁻¹ * ∑ l : Fin M,
          ∫ ω', ‖G_loc 0 l ω' - gradLoc l (W 0 ω')‖ ^ 2 ∂P) * ((1 - √(1 - β)) * T)⁻¹ =
        ((M : ℝ)⁻¹ * ∑ l : Fin M,
          ∫ ω', ‖G_loc 0 l ω' - gradLoc l (W 0 ω')‖ ^ 2 ∂P) / ((1 - √(1 - β)) * T) :=
      div_eq_mul_inv _ _ |>.symm
    have hrhs : ((M : ℝ)⁻¹ * ∑ l : Fin M,
          ∫ ω', ‖G_loc 0 l ω' - gradLoc l (W 0 ω')‖ ^ 2 ∂P) * (β * T / 2)⁻¹ =
        2 * ((M : ℝ)⁻¹ * ∑ l : Fin M,
          ∫ ω', ‖G_loc 0 l ω' - gradLoc l (W 0 ω')‖ ^ 2 ∂P) / (β * T) := by
      field_simp [hβ0.ne', hTpos.ne']
    linarith
  have hterm_le := mul_le_mul_of_nonneg_right hdiv_le (div_nonneg hlamMax_nn hlam.le)
  exact hmain.trans (add_le_add_right hterm_le _)

/-- Polyak–Łojasiewicz linear convergence for `Fed-Bernoulli-LoRA-EF21`
(`\label{th:B-LORA-EF21-PL}`), with the repaired `(1 - √(1 - β)) / (2 μ λ_min^p)` upper
stepsize bound. -/
theorem ef21_pl {m n r M : ℕ} [NeZero m] [NeZero n] [NeZero M]
    {Ω Ξ : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {mℱ m𝒢 : ℕ → MeasurableSpace Ω} (hmℱ_le : ∀ t, mℱ t ≤ m𝒢 t) (hm𝒢 : ∀ t, m𝒢 t ≤ m₀)
    {L μf fStar γ p β : ℝ}
    {fLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmoothLoc : ∀ l : Fin M, TauCeti.HasLipschitzGrad L (fLoc l) (gradLoc l))
    (hpl : TauCeti.IsPolyakLojasiewicz μf fStar (finiteSumObj fLoc) (finiteSumGrad gradLoc))
    (hL : 0 < L) (hγ : 0 < γ)
    {W G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ}
    {G_loc : ℕ → Fin M → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hWm : ∀ t, Measurable[mℱ t] (W t))
    (hGLoc_m : ∀ t (l : Fin M), Measurable[mℱ t] (G_loc t l))
    (hWsucc_m : ∀ t, Measurable[m𝒢 t] (W (t + 1)))
    (hW0_lp : MatMemLpTwo (W 0) P) (hG0_lp : ∀ l : Fin M, MatMemLpTwo (G_loc 0 l) P)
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
    {ξ : ℕ → Ω → (Fin M → Ξ)} (hξ : ∀ t, Measurable (ξ t))
    {μ : ℕ → Fin M → Measure Ξ}
    (hξ_map : ∀ t (l : Fin M), P.map (fun ω' ↦ ξ t ω' l) = μ t l)
    (hind_ef21 : ∀ t (l : Fin M),
      Indep (MeasurableSpace.comap (fun ω' ↦ ξ t ω' l) inferInstance) (m𝒢 t) P)
    {C : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hC_m : ∀ l : Fin M, Measurable (Function.uncurry (C l)))
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hC : ∀ t (l : Fin M), Optimization.IsContractiveCompressor (matToEuclOp (C l)) (μ t l) β)
    (hWstep : ∀ t ω',
      W (t + 1) ω' = bernoulliLoraStep γ (W t ω') (c t ω') (B t ω') (A t ω') (G t ω'))
    (hG_avg : ∀ t ω', G t ω' = (M : ℝ)⁻¹ • ∑ l : Fin M, G_loc t l ω')
    (hG_loc_step : ∀ t (l : Fin M) ω', G_loc (t + 1) l ω' =
      ef21LocalGradUpdate (gradLoc l) (C l) (G_loc t l ω') (W (t + 1) ω') (ξ t ω' l))
    (hlam : 0 < lambdaMinP p HbarB hHB HbarA hHA)
    (hγ_le : γ ≤ min
      (1 / (L * (1 + √(2 * lambdaMaxP p HbarB hHB HbarA hHA * (1 - β)) / (1 - √(1 - β)))))
      ((1 - √(1 - β)) / (2 * μf * lambdaMinP p HbarB hHB HbarA hHA)))
    (T : ℕ) :
    let G0_hat := (M : ℝ)⁻¹ * ∑ l : Fin M, ∫ ω', ‖G_loc 0 l ω' - gradLoc l (W 0 ω')‖ ^ 2 ∂P
    ∫ ω', (finiteSumObj fLoc (W T ω') - fStar) ∂P ≤
      (1 - γ * μf * lambdaMinP p HbarB hHB HbarA hHA) ^ T *
        ((∫ ω', (finiteSumObj fLoc (W 0 ω') - fStar) ∂P) +
          (γ * lambdaMaxP p HbarB hHB HbarA hHA / (1 - √(1 - β))) * G0_hat) := by
  let f := finiteSumObj fLoc
  let grad := finiteSumGrad gradLoc
  have hsmooth := hasLipschitzGrad_finiteSum hsmoothLoc
  have hμ : 0 < μf := hpl.pos
  let lamMin := lambdaMinP p HbarB hHB HbarA hHA
  let lamMax := lambdaMaxP p HbarB hHB HbarA hHA
  have hlamMax_nn : 0 ≤ lamMax :=
    lambdaMaxP_nonneg_of_proj_ef21 (hc 0) (hB 0) (hA 0) hp0 hp1 (hpc 0) (hcB 0) (hcA 0)
      ((hHB_eq 0).symm ▸ hHB) ((hHA_eq 0).symm ▸ hHA)
      |>.trans_eq (lambdaMaxP_congr_ef21 p _ hHB _ hHA (hHB_eq 0) (hHA_eq 0))
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  have h1s_pos : 0 < 1 - √(1 - β) := one_sub_sqrt_one_sub_pos_ef21 hβ0 hβ1
  have h1s_le : 1 - √(1 - β) ≤ 1 := one_sub_sqrt_one_sub_le_one_ef21
  have hγ1 := hγ_le.trans (min_le_left _ _)
  have hγ2 := hγ_le.trans (min_le_right _ _)
  have hcoeff_sq : 0 ≤ 1 / (2 * γ) - L / 2 -
      (lamMax * (1 - β) / (1 - √(1 - β)) ^ 2) * γ * L ^ 2 := by
    have hC0 : 0 ≤ lamMax * (1 - β) / (1 - √(1 - β)) ^ 2 := by positivity
    have h2C : 2 * (lamMax * (1 - β) / (1 - √(1 - β)) ^ 2) =
        (2 * lamMax * (1 - β)) / (1 - √(1 - β)) ^ 2 := by ring
    have hsqrt_eq : √(2 * (lamMax * (1 - β) / (1 - √(1 - β)) ^ 2)) =
        √(2 * lamMax * (1 - β)) / (1 - √(1 - β)) := by
      rw [h2C, Real.sqrt_div (mul_nonneg (by positivity) h1β), Real.sqrt_sq h1s_pos.le]
    refine step_lyapunov_coeff_nonneg_ef21 hγ hL hC0 ?_
    rwa [hsqrt_eq]
  have hGm : ∀ t, Measurable[mℱ t] (G t) := fun t ↦
    measurable_avg_ef21 (G_loc t) (G t) (hGLoc_m t) (hG_avg t)
  have hWG := matMemLpTwo_ef21_iter hmℱ_le hm𝒢 hsmoothLoc hGLoc_m hWsucc_m hW0_lp hG0_lp
    hc hB hA hξ hξ_map hind_ef21 hC_m hC hWstep hG_avg hG_loc_step
  let G_hat : ℕ → ℝ := fun t ↦
    (M : ℝ)⁻¹ * ∑ l : Fin M, ∫ ω', ‖G_loc t l ω' - gradLoc l (W t ω')‖ ^ 2 ∂P
  let Φ : ℕ → ℝ := fun t ↦ (∫ ω', (f (W t ω') - fStar) ∂P) +
    (γ * lamMax / (1 - √(1 - β))) * G_hat t
  have hγμ_le : γ * μf * lamMin ≤ (1 - √(1 - β)) / 2 := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * μf * lamMin)).mp hγ2
    linarith
  have hcontr_coeff : (1 + √(1 - β)) / 2 ≤ 1 - γ * μf * lamMin := by linarith
  have h1sub : 0 ≤ 1 - γ * μf * lamMin := by
    have hpos : 0 < (1 + √(1 - β)) / 2 := by positivity
    linarith
  have hstep_contr : ∀ t : ℕ, Φ (t + 1) ≤ (1 - γ * μf * lamMin) * Φ t := fun t ↦ by
    have hHBt : (matIntegral (fun ω' ↦ leftProj (B t ω')) P).IsHermitian :=
      (hHB_eq t).symm ▸ hHB
    have hHAt : (matIntegral (fun ω' ↦ rightProj (A t ω')) P).IsHermitian :=
      (hHA_eq t).symm ▸ hHA
    have hdesc := integral_bernoulliLora_descent_le ((hmℱ_le t).trans (hm𝒢 t)) hsmooth
      hpl.le_apply hγ (hWm t) (hGm t) (hWG t).1 (hWG t).2.2 (hc t) (hB t) (hA t) hp0 hp1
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
      lambdaMinP_congr_ef21 p hHBt hHB hHAt hHA (hHB_eq t) (hHA_eq t)
    have hmax_eq : lambdaMaxP p (matIntegral (fun ω' ↦ leftProj (B t ω')) P) hHBt
        (matIntegral (fun ω' ↦ rightProj (A t ω')) P) hHAt = lamMax :=
      lambdaMaxP_congr_ef21 p hHBt hHB hHAt hHA (hHB_eq t) (hHA_eq t)
    rw [← hWfn_int, ← hWdiff_int, hmin_eq, hmax_eq] at hdesc
    have hG_err_le : ∫ ω', ‖G t ω' - grad (W t ω')‖ ^ 2 ∂P ≤ G_hat t := by
      have hG_diff_int : Integrable (fun ω' ↦ ‖G t ω' - grad (W t ω')‖ ^ 2) P :=
        MatMemLpTwo.integrable_norm_sq
          (fun i j ↦ ((hWG t).2.2 i j).sub ((memLp_two_gradLoc_comp_ef21 hsmooth (hWG t).1) i j))
      have hloc_int : ∀ l : Fin M,
          Integrable (fun ω' ↦ ‖G_loc t l ω' - gradLoc l (W t ω')‖ ^ 2) P := fun l ↦
        MatMemLpTwo.integrable_norm_sq (fun i j ↦
          ((hWG t).2.1 l i j).sub ((memLp_two_gradLoc_comp_ef21 (hsmoothLoc l) (hWG t).1) i j))
      have hsum_int : Integrable (fun ω' ↦ (M : ℝ)⁻¹ * ∑ l : Fin M,
          ‖G_loc t l ω' - gradLoc l (W t ω')‖ ^ 2) P :=
        (integrable_finsetSum _ fun l _ ↦ hloc_int l).const_mul (M : ℝ)⁻¹
      have hpt := integral_mono hG_diff_int hsum_int fun ω' ↦ by
        rw [hG_avg t ω']
        exact norm_avg_sub_grad_sq_le_ef21 (fun l ↦ G_loc t l ω') gradLoc (W t ω')
      rwa [integral_const_mul, integral_finsetSum _ fun l _ ↦ hloc_int l] at hpt
    have herr := ef21_avg_est_error_le (hm𝒢 t) hsmoothLoc
      (fun l ↦ (hGLoc_m t l).mono (hmℱ_le t) le_rfl)
      ((hWm t).mono (hmℱ_le t) le_rfl) (hWsucc_m t)
      (hWG t).2.1 (hWG t).1 (hWG (t + 1)).1 (hξ t) (hξ_map t) hC_m (hC t) hβ0 hβ1
      (hind_ef21 t)
    have hGnext_eq : G_hat (t + 1) = (M : ℝ)⁻¹ * ∑ l : Fin M,
        ∫ ω', ‖ef21LocalGradUpdate (gradLoc l) (C l) (G_loc t l ω') (W (t + 1) ω')
          (ξ t ω' l) - gradLoc l (W (t + 1) ω')‖ ^ 2 ∂P := by
      dsimp only [G_hat]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      exact integral_congr_ae (ae_of_all P fun ω' ↦ by dsimp only; rw [hG_loc_step t l ω'])
    rw [← hGnext_eq] at herr
    have herr_mul := mul_le_mul_of_nonneg_left herr
      (by positivity : 0 ≤ γ * lamMax / (1 - √(1 - β)))
    have hG_err_mul := mul_le_mul_of_nonneg_left hG_err_le (by positivity : 0 ≤ γ * lamMax / 2)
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
    have hG_comb : γ * lamMax / 2 + γ * lamMax / (1 - √(1 - β)) * √(1 - β) =
        ((1 + √(1 - β)) / 2) * (γ * lamMax / (1 - √(1 - β))) := by
      field_simp [h1s_pos.ne']; ring
    have hG_nn : 0 ≤ (γ * lamMax / (1 - √(1 - β))) * G_hat t :=
      mul_nonneg (by positivity)
        (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))
    have hβ_contr : ((1 + √(1 - β)) / 2) * ((γ * lamMax / (1 - √(1 - β))) * G_hat t) ≤
        (1 - γ * μf * lamMin) * ((γ * lamMax / (1 - √(1 - β))) * G_hat t) :=
      mul_le_mul_of_nonneg_right hcontr_coeff hG_nn
    have hW_comb : γ * lamMax / (1 - √(1 - β)) * ((1 - β) * L ^ 2 / (1 - √(1 - β))) =
        (lamMax * (1 - β) / (1 - √(1 - β)) ^ 2) * γ * L ^ 2 := by
      field_simp [h1s_pos.ne']
    rw [mul_add, ← mul_assoc (γ * lamMax / (1 - √(1 - β))) √(1 - β),
      ← mul_assoc (γ * lamMax / (1 - √(1 - β))) ((1 - β) * L ^ 2 / (1 - √(1 - β))),
      hW_comb] at herr_mul
    have hW_nn : 0 ≤ ∫ ω', ‖W (t + 1) ω' - W t ω'‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hdrop := mul_nonneg hcoeff_sq hW_nn
    dsimp only [Φ, G_hat, f, grad] at *
    have hG_add : γ * lamMax / 2 * ((M : ℝ)⁻¹ * ∑ l : Fin M,
            ∫ ω', ‖G_loc t l ω' - gradLoc l (W t ω')‖ ^ 2 ∂P) +
          γ * lamMax / (1 - √(1 - β)) * √(1 - β) * ((M : ℝ)⁻¹ * ∑ l : Fin M,
            ∫ ω', ‖G_loc t l ω' - gradLoc l (W t ω')‖ ^ 2 ∂P) =
        ((1 + √(1 - β)) / 2) * ((γ * lamMax / (1 - √(1 - β))) *
          ((M : ℝ)⁻¹ * ∑ l : Fin M,
            ∫ ω', ‖G_loc t l ω' - gradLoc l (W t ω')‖ ^ 2 ∂P)) := by
      rw [← mul_assoc ((1 + √(1 - β)) / 2), ← add_mul, hG_comb]
    have hF_sub : ∫ ω', finiteSumObj fLoc (W t ω') - fStar ∂P -
        γ * μf * lamMin * ∫ ω', finiteSumObj fLoc (W t ω') - fStar ∂P =
        (1 - γ * μf * lamMin) * ∫ ω', finiteSumObj fLoc (W t ω') - fStar ∂P := by
      ring
    have hW_sub : -((1 / (2 * γ) - L / 2) * ∫ ω', ‖W (t + 1) ω' - W t ω'‖ ^ 2 ∂P) +
        (lamMax * (1 - β) / (1 - √(1 - β)) ^ 2 * γ * L ^ 2) *
          ∫ ω', ‖W (t + 1) ω' - W t ω'‖ ^ 2 ∂P =
        -((1 / (2 * γ) - L / 2 - lamMax * (1 - β) / (1 - √(1 - β)) ^ 2 * γ * L ^ 2) *
          ∫ ω', ‖W (t + 1) ω' - W t ω'‖ ^ 2 ∂P) := by
      ring
    have hrhs_fact : (1 - γ * μf * lamMin) *
          (∫ ω', finiteSumObj fLoc (W t ω') - fStar ∂P +
            γ * lamMax / (1 - √(1 - β)) * ((M : ℝ)⁻¹ * ∑ l : Fin M,
              ∫ ω', ‖G_loc t l ω' - gradLoc l (W t ω')‖ ^ 2 ∂P)) =
        (1 - γ * μf * lamMin) * ∫ ω', finiteSumObj fLoc (W t ω') - fStar ∂P +
          (1 - γ * μf * lamMin) * (γ * lamMax / (1 - √(1 - β)) * ((M : ℝ)⁻¹ * ∑ l : Fin M,
            ∫ ω', ‖G_loc t l ω' - gradLoc l (W t ω')‖ ^ 2 ∂P)) := by
      ring
    linarith
  have hΦ_pow : Φ T ≤ (1 - γ * μf * lamMin) ^ T * Φ 0 := by
    induction T with
    | zero => simp
    | succ t ih =>
      calc
        Φ (t + 1) ≤ (1 - γ * μf * lamMin) * Φ t := hstep_contr t
        _ ≤ (1 - γ * μf * lamMin) * ((1 - γ * μf * lamMin) ^ t * Φ 0) :=
            mul_le_mul_of_nonneg_left ih h1sub
        _ = (1 - γ * μf * lamMin) ^ (t + 1) * Φ 0 := by rw [pow_succ']; ring
  have hG_T_nn : 0 ≤ (γ * lamMax / (1 - √(1 - β))) * G_hat T :=
    mul_nonneg (by positivity)
      (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))
  dsimp only [Φ, G_hat] at hΦ_pow
  linarith

end BernoulliLoraEF21

end Papers.arxiv_2508_03820
