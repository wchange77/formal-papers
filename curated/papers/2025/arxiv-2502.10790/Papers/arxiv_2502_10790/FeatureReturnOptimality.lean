module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann Ollivier, "Which Features are Best for
   Successor Features?", arXiv:2502.10790 (v1), https://arxiv.org/abs/2502.10790. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10790.SuccessorFeatures
public import Papers.arxiv_2502_10790.DeterministicOptimal
public import Papers.arxiv_2502_10790.ErrataCounterexamples

import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Expected Regularized Return and Optimal Features Across Reward Models

Section 5 and Section 6 (`L880-953`, `L1408-1582`) of Yann Ollivier, *Which Features are Best for
Successor Features?* (`arXiv:2502.10790v1`):

1. **Expected regularized return (`thm:featurereturn`)**: for the Gaussian
   (`gaussianRewardMeasure`), goal-reaching (`goalRewardMeasure`), and scattered
   (`scatteredRewardMeasure`, assuming finite third moment $\mathbb{E}_{p_w}[|w|^3] < \infty$)
   reward models, the $O(1/T^2)$ asymptotic expansion of
   $\mathbb{E}_r[G^{\hat\pi}_r] - \mathbb{E}_r[G^{\pi_0}_r]$ with repaired factor
   $1 / (2 T (1 - \gamma))$ and general linear-independence reduction.
2. **Optimal features (`cor:optfeatures`)**: top-$d$ eigenvectors of
   $\mathrm{diag}(\rho)^{-1}\mathcal{A}_{\pi_0}$ (`optimalKernelFeatures`) maximize the leading
   expected regularized return gain over all $L^2(\rho)$-orthonormal $d$-frames and all
   $d$-dimensional linearly independent feature spans across all three reward models, and
   `optimalKernelFeatures` for `d = 1` attains the extremal Rayleigh quotient.
3. **Joint non-vacuity witnesses**: simultaneous inhabitation of all joint hypotheses on the
   uniform ergodic MDP `(unifP, unifPi, unifRho)` and the deterministic non-reversible ergodic MDP
   `(nonrevKernel, nonrevPolicy)` under all three reward models.

## Source correspondence

Corresponds to `whylowfreq.tex`, Section 5 (`thm:featurereturn` at
`L887-927`, `cor:optfeatures` at `L936-952`) and Proofs (`L1408-1582`), proved under standard Lean
axioms.

## Formalization Notes

In `whylowfreq.tex` lines 906-907 and 914-919 (`thm:featurereturn`), the leading coefficient is
printed as $1/(T(1-\gamma))$ rather than $1/(2T(1-\gamma))$, and the scattered-reward $O(1/T^2)$
remainder requires finite absolute third moment $\mathbb{E}_{p_w}[|w|^3] < \infty$. See
`README.md#formalization-notes` and `Papers/arxiv_2502_10790/ErrataCounterexamples.lean`.
-/

public section

open Asymptotics Filter Finset InformationTheory Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2502_10790

section FeatureReturnAlgebra

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]

private lemma advNormSq_sub_rsfQHat_eq_trace_sub {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (ρ : S × A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀) {d : ℕ}
    (Φ : Matrix (S × A) (Fin d) ℝ) (r : S → A → ℝ) :
    advNormSq ρ π₀ (qValue P r γ π₀) -
        advNormSq ρ π₀ (rsfQHat P ρ γ π₀ Φ r - qValue P r γ π₀) =
      ∑ i : S × A, ∑ j : S × A,
        (advantageKernel P ρ γ π₀ -
          ((1 : Matrix (S × A) (S × A) ℝ) - l2RhoProjector ρ Φ)ᵀ *
            advantageKernel P ρ γ π₀ * (1 - l2RhoProjector ρ Φ)) i j *
          (Function.uncurry r i * Function.uncurry r j) := by
  let rv := Function.uncurry r
  let AK := advantageKernel P ρ γ π₀
  let QPi := (1 : Matrix (S × A) (S × A) ℝ) - l2RhoProjector ρ Φ
  have h1 : advNormSq ρ π₀ (qValue P r γ π₀) = rv ⬝ᵥ (AK *ᵥ rv) := by
    rw [advNormSq_qValue hP ρ r hγ₀ hγ₁ hπ₀,
      ← advantageKernel_quadratic_eq_l2RhoNormSq hP ρ hγ₀ hγ₁ hπ₀ r]
  have hneg : (l2RhoProjector ρ Φ - 1) *ᵥ rv = -(QPi *ᵥ rv) := by
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, neg_sub]
  have h2 : advNormSq ρ π₀ (rsfQHat P ρ γ π₀ Φ r - qValue P r γ π₀) =
      rv ⬝ᵥ ((QPiᵀ * AK * QPi) *ᵥ rv) := by
    rw [rsfQHat_sub_qValue_eq hP ρ hγ₀ hγ₁ hπ₀ Φ r, advNormSq_qValue hP ρ _ hγ₀ hγ₁ hπ₀,
      ← advantageKernel_quadratic_eq_l2RhoNormSq hP ρ hγ₀ hγ₁ hπ₀ _, Function.uncurry_curry,
      hneg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    calc (QPi *ᵥ rv) ⬝ᵥ (AK *ᵥ (QPi *ᵥ rv))
        = (rv ᵥ* QPiᵀ) ⬝ᵥ (AK *ᵥ (QPi *ᵥ rv)) := by
          rw [← Matrix.vecMul_transpose]
      _ = rv ⬝ᵥ (QPiᵀ *ᵥ (AK *ᵥ (QPi *ᵥ rv))) := by
          rw [← Matrix.dotProduct_mulVec]
      _ = rv ⬝ᵥ ((QPiᵀ * AK * QPi) *ᵥ rv) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h1, h2, ← dotProduct_sub, ← Matrix.sub_mulVec]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    dsimp only [rv, AK, QPi]; ring

private lemma expected_advNormSq_diff_of_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {ρ : S × A → ℝ}
    (hρ : ∀ sa, 0 < ρ sa) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π₀ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) {d : ℕ} {Φ : Matrix (S × A) (Fin d) ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j))
    (eval : Ω → S × A → ℝ) (c₁ c₂ : ℝ)
    (hint : ∀ i j : S × A, Integrable (fun ω ↦ eval ω i * eval ω j) μ)
    (hmom : ∀ i j : S × A, ∫ ω, eval ω i * eval ω j ∂μ = c₁ * diagRhoInv ρ i j + c₂) :
    Integrable (fun ω ↦ advNormSq ρ π₀ (qValue P (Function.curry (eval ω)) γ π₀) -
        advNormSq ρ π₀ (rsfQHat P ρ γ π₀ Φ (Function.curry (eval ω)) -
          qValue P (Function.curry (eval ω)) γ π₀)) μ ∧
      ∫ ω, (advNormSq ρ π₀ (qValue P (Function.curry (eval ω)) γ π₀) -
        advNormSq ρ π₀ (rsfQHat P ρ γ π₀ Φ (Function.curry (eval ω)) -
          qValue P (Function.curry (eval ω)) γ π₀)) ∂μ =
      c₁ * (advantageKernel P ρ γ π₀ * l2RhoProjector ρ Φ * diagRhoInv ρ).trace -
        c₂ * (constFeatureProj ρ Φ ⬝ᵥ (advantageKernel P ρ γ π₀ *ᵥ constFeatureProj ρ Φ)) := by
  let AK := advantageKernel P ρ γ π₀
  let PMat := l2RhoProjector ρ Φ
  let QPi := (1 : Matrix (S × A) (S × A) ℝ) - PMat
  let M : Matrix (S × A) (S × A) ℝ := AK - QPiᵀ * AK * QPi
  have hcongr : (fun ω : Ω ↦ advNormSq ρ π₀ (qValue P (Function.curry (eval ω)) γ π₀) -
        advNormSq ρ π₀ (rsfQHat P ρ γ π₀ Φ (Function.curry (eval ω)) -
          qValue P (Function.curry (eval ω)) γ π₀)) =
      fun ω ↦ ∑ i : S × A, ∑ j : S × A, M i j * (eval ω i * eval ω j) := by
    ext ω
    simpa [Function.uncurry_curry, M, AK, QPi, PMat] using
      advNormSq_sub_rsfQHat_eq_trace_sub hP ρ hγ₀ hγ₁ hπ₀ Φ (Function.curry (eval ω))
  have hint_inner : ∀ i : S × A,
      Integrable (fun ω ↦ ∑ j : S × A, M i j * (eval ω i * eval ω j)) μ := fun i ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul (M i j)
  have hint_tot : Integrable (fun ω ↦ ∑ i : S × A, ∑ j : S × A,
      M i j * (eval ω i * eval ω j)) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_inner i
  refine ⟨hcongr ▸ hint_tot, ?_⟩
  rw [hcongr, integral_finsetSum Finset.univ fun i _ ↦ hint_inner i]
  have hsum_eval : ∑ i : S × A, ∫ ω, ∑ j : S × A, M i j * (eval ω i * eval ω j) ∂μ =
      ∑ i : S × A, ∑ j : S × A, M i j * (c₁ * diagRhoInv ρ j i + c₂) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul (M i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, hmom i j, show diagRhoInv ρ i j = diagRhoInv ρ j i by
      by_cases hij : i = j
      · subst hij; rfl
      · simp [diagRhoInv_apply, hij, Ne.symm hij]]
  rw [hsum_eval]
  have hsplit : ∑ i : S × A, ∑ j : S × A, M i j * (c₁ * diagRhoInv ρ j i + c₂) =
      c₁ * (M * diagRhoInv ρ).trace + c₂ * ((1 : S × A → ℝ) ⬝ᵥ (M *ᵥ (1 : S × A → ℝ))) := by
    have h1 : ∑ i : S × A, ∑ j : S × A, M i j * diagRhoInv ρ j i = (M * diagRhoInv ρ).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    have h2 : ∑ i : S × A, ∑ j : S × A, M i j = (1 : S × A → ℝ) ⬝ᵥ (M *ᵥ (1 : S × A → ℝ)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.one_apply, one_mul, mul_one]
    calc ∑ i : S × A, ∑ j : S × A, M i j * (c₁ * diagRhoInv ρ j i + c₂)
        = ∑ i : S × A, ∑ j : S × A, (c₁ * (M i j * diagRhoInv ρ j i) + c₂ * M i j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = c₁ * (∑ i : S × A, ∑ j : S × A, M i j * diagRhoInv ρ j i) +
            c₂ * (∑ i : S × A, ∑ j : S × A, M i j) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = c₁ * (M * diagRhoInv ρ).trace +
            c₂ * ((1 : S × A → ℝ) ⬝ᵥ (M *ᵥ (1 : S × A → ℝ))) := by rw [h1, h2]
  have htr_eq : (M * diagRhoInv ρ).trace = (AK * PMat * diagRhoInv ρ).trace := by
    have hproj := one_sub_l2RhoProjector_diagRhoInv_mul_transpose hρ hli
    calc (M * diagRhoInv ρ).trace
        = ((AK - QPiᵀ * AK * QPi) * diagRhoInv ρ).trace := rfl
      _ = (AK * diagRhoInv ρ).trace - (QPiᵀ * AK * QPi * diagRhoInv ρ).trace := by
          rw [Matrix.sub_mul, Matrix.trace_sub]
      _ = (AK * diagRhoInv ρ).trace - (AK * (QPi * diagRhoInv ρ * QPiᵀ)).trace := by
          congr 1
          calc (QPiᵀ * AK * QPi * diagRhoInv ρ).trace
              = (QPiᵀ * (AK * (QPi * diagRhoInv ρ))).trace := by simp only [Matrix.mul_assoc]
            _ = (AK * (QPi * diagRhoInv ρ) * QPiᵀ).trace := Matrix.trace_mul_comm _ _
            _ = (AK * (QPi * diagRhoInv ρ * QPiᵀ)).trace := by simp only [Matrix.mul_assoc]
      _ = (AK * diagRhoInv ρ).trace - (AK * (QPi * diagRhoInv ρ)).trace := by rw [hproj]
      _ = (AK * (diagRhoInv ρ - QPi * diagRhoInv ρ)).trace := by
          rw [← Matrix.trace_sub, ← Matrix.mul_sub]
      _ = (AK * PMat * diagRhoInv ρ).trace := by
          congr 1; dsimp only [QPi]
          rw [Matrix.sub_mul, Matrix.one_mul, sub_sub_cancel, Matrix.mul_assoc]
  have hconst_eq : (1 : S × A → ℝ) ⬝ᵥ (M *ᵥ (1 : S × A → ℝ)) =
      -(constFeatureProj ρ Φ ⬝ᵥ (AK *ᵥ constFeatureProj ρ Φ)) := by
    have hAK1 : AK *ᵥ (1 : S × A → ℝ) = 0 := advantageKernel_mulVec_one hP ρ hγ₀ hγ₁ hπ₀
    have h1AK : (1 : S × A → ℝ) ᵥ* AK = 0 := vecMul_one_advantageKernel hP ρ hγ₀ hγ₁ hπ₀
    have hQPi1 : QPi *ᵥ (1 : S × A → ℝ) = 1 - constFeatureProj ρ Φ := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, constFeatureProj_def]
    calc (1 : S × A → ℝ) ⬝ᵥ (M *ᵥ (1 : S × A → ℝ))
        = (1 : S × A → ℝ) ⬝ᵥ (AK *ᵥ (1 : S × A → ℝ)) -
            (1 : S × A → ℝ) ⬝ᵥ ((QPiᵀ * AK * QPi) *ᵥ (1 : S × A → ℝ)) := by
          dsimp only [M]; rw [Matrix.sub_mulVec, dotProduct_sub]
      _ = -((QPi *ᵥ (1 : S × A → ℝ)) ⬝ᵥ (AK *ᵥ (QPi *ᵥ (1 : S × A → ℝ)))) := by
          rw [hAK1, dotProduct_zero, zero_sub, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = -((1 - constFeatureProj ρ Φ) ⬝ᵥ (AK *ᵥ (1 - constFeatureProj ρ Φ))) := by rw [hQPi1]
      _ = -(constFeatureProj ρ Φ ⬝ᵥ (AK *ᵥ constFeatureProj ρ Φ)) := by
          rw [Matrix.mulVec_sub, hAK1, zero_sub, dotProduct_neg, Matrix.dotProduct_mulVec,
            sub_vecMul, h1AK, zero_sub, neg_dotProduct, neg_neg, Matrix.dotProduct_mulVec]
  rw [hsplit, htr_eq, hconst_eq, mul_neg, ← sub_eq_add_neg]

omit [DecidableEq S] [DecidableEq A] in
private lemma integrable_regularizedReturn_ref {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {π₀ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) {ρ : S × A → ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (T : ℝ)
    (eval : Ω → S × A → ℝ) (hint : ∀ sa, Integrable (fun ω ↦ eval ω sa) μ) :
    Integrable (fun ω ↦ regularizedReturn P ρ π₀ γ T (Function.curry (eval ω)) π₀) μ := by
  classical
  have hrew : (fun ω ↦ regularizedReturn P ρ π₀ γ T (Function.curry (eval ω)) π₀) =
      fun ω ↦ ∑ s : S, stationaryStateMarginal ρ s *
        ((1 - γ • mdpPolicyTransitionMatrix P π₀)⁻¹ *ᵥ
          mdpPolicyCost (Function.curry (eval ω)) π₀) s := by
    ext ω
    rw [regularizedReturn_ref]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    have hM := isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ₀
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_smul_of_isStochasticMatrix hM (by rwa [abs_of_nonneg hγ₀]))
    have hbell : (1 - γ • mdpPolicyTransitionMatrix P π₀) *ᵥ
        valueFunction P (Function.curry (eval ω)) γ π₀ =
        mdpPolicyCost (Function.curry (eval ω)) π₀ := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      ext u
      have hu := congr_fun
        (mdpPolicyBellmanOp_mdpPolicyValue hP (Function.curry (eval ω)) hγ₀ hγ₁ hπ₀) u
      rw [← valueFunction_def] at hu
      simp only [mdpPolicyBellmanOp_apply, Matrix.mulVec, dotProduct, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul] at hu ⊢
      linarith
    have hinv : valueFunction P (Function.curry (eval ω)) γ π₀ =
        (1 - γ • mdpPolicyTransitionMatrix P π₀)⁻¹ *ᵥ
          mdpPolicyCost (Function.curry (eval ω)) π₀ := by
      rw [← hbell, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    rw [hinv]
  rw [hrew]
  refine integrable_finsetSum Finset.univ fun s _ ↦ Integrable.const_mul ?_ _
  let R := (1 - γ • mdpPolicyTransitionMatrix P π₀)⁻¹
  have hsum : (fun ω ↦ (R *ᵥ mdpPolicyCost (Function.curry (eval ω)) π₀) s) =
      fun ω ↦ ∑ s' : S, R s s' * ∑ a' : A, eval ω (s', a') * π₀ s' a' := by
    ext ω; simp [Matrix.mulVec, dotProduct, mdpPolicyCost_apply]
  rw [hsum]
  exact integrable_finsetSum Finset.univ fun s' _ ↦
    (integrable_finsetSum Finset.univ fun a' _ ↦
      (hint (s', a')).mul_const (π₀ s' a')).const_mul (R s s')

private lemma norm_rsfQHat_le {P : S → A → S → ℝ} (ρ : S × A → ℝ) (γ : ℝ)
    (π₀ : Matrix S A ℝ) {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) :
    ∃ K ≥ 0, ∀ r : S × A → ℝ,
      ‖rsfQHat P ρ γ π₀ Φ (Function.curry r)‖ ≤ K * ‖r‖ := by
  let SMat := successorFeatureMap P γ π₀ Φ * (featureGram ρ Φ)⁻¹ * Φᵀ * diagRho ρ
  let K : ℝ := ∑ sa : S × A, ∑ sa' : S × A, |SMat sa sa'|
  refine ⟨K, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun r ↦ ?_⟩
  have hlin : rsfQHat P ρ γ π₀ Φ (Function.curry r) = SMat *ᵥ r := by
    rw [rsfQHat_def, rsfWeight_def, Function.uncurry_curry]
    simp only [SMat, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hlin]
  exact (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg r))).mpr fun sa ↦ by
    rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
    calc |∑ sa' : S × A, SMat sa sa' * r sa'|
        ≤ ∑ sa' : S × A, |SMat sa sa'| * ‖r‖ := (Finset.abs_sum_le_sum_abs _ _).trans <|
          Finset.sum_le_sum fun sa' _ ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (Real.norm_eq_abs (r sa') ▸ norm_le_pi_norm r sa') (abs_nonneg _)
      _ = (∑ sa' : S × A, |SMat sa sa'|) * ‖r‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ K * ‖r‖ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun x ↦ ∑ sa' : S × A, |SMat x sa'|)
            (fun x _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ sa))
          (norm_nonneg r)

private lemma continuous_rsfPolicy_sub_ref {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (ρ : S × A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π₀ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) (T : ℝ) :
    Continuous fun r : S × A → ℝ ↦
      regularizedReturn P ρ π₀ γ T (Function.curry r)
        (rsfPolicy P ρ γ T π₀ Φ (Function.curry r)) -
      regularizedReturn P ρ π₀ γ T (Function.curry r) π₀ := by
  have hq : Continuous fun r : S × A → ℝ ↦ rsfQHat P ρ γ π₀ Φ (Function.curry r) := by
    let SMat := successorFeatureMap P γ π₀ Φ * (featureGram ρ Φ)⁻¹ * Φᵀ * diagRho ρ
    have hlin : (fun r : S × A → ℝ ↦ rsfQHat P ρ γ π₀ Φ (Function.curry r)) =
        fun r ↦ SMat *ᵥ r := by
      ext r sa
      rw [rsfQHat_def, rsfWeight_def, Function.uncurry_curry]
      simp only [SMat, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hlin, continuous_pi_iff]
    intro sa
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum Finset.univ fun sa' _ ↦
      continuous_const.mul (continuous_apply sa')
  have hpi : Continuous fun r : S × A → ℝ ↦ rsfPolicy P ρ γ T π₀ Φ (Function.curry r) := by
    refine continuous_matrix fun s a ↦ ?_
    have happly : (fun r : S × A → ℝ ↦ rsfPolicy P ρ γ T π₀ Φ (Function.curry r) s a) =
        fun r ↦ π₀ s a * Real.exp (rsfQHat P ρ γ π₀ Φ (Function.curry r) (s, a) / T) /
          ∑ b : A, π₀ s b * Real.exp (rsfQHat P ρ γ π₀ Φ (Function.curry r) (s, b) / T) := by
      ext r
      rw [rsfPolicy_apply, boltzmannPolicy_apply, boltzmannPartition_apply]
    rw [happly]
    have hnum : Continuous fun r : S × A → ℝ ↦
        π₀ s a * Real.exp (rsfQHat P ρ γ π₀ Φ (Function.curry r) (s, a) / T) :=
      continuous_const.mul
        (Real.continuous_exp.comp (((continuous_apply (s, a)).comp hq).div_const T))
    have hden : Continuous fun r : S × A → ℝ ↦
        ∑ b : A, π₀ s b * Real.exp (rsfQHat P ρ γ π₀ Φ (Function.curry r) (s, b) / T) :=
      continuous_finsetSum Finset.univ fun b _ ↦
        continuous_const.mul
          (Real.continuous_exp.comp (((continuous_apply (s, b)).comp hq).div_const T))
    exact hnum.div hden fun r ↦ by
      simpa only [← boltzmannPartition_apply] using
        (boltzmannPartition_pos hπ₀ T (rsfQHat P ρ γ π₀ Φ (Function.curry r)) s).ne'
  have hkl : ∀ s : S, Continuous fun r : S × A → ℝ ↦
      klPenalty π₀ T (rsfPolicy P ρ γ T π₀ Φ (Function.curry r)) s := fun s ↦ by
    simp only [klPenalty_apply, discreteKLDiv_def]
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun a _ ↦ ?_)
    have hpi_sa : Continuous fun r : S × A → ℝ ↦
        rsfPolicy P ρ γ T π₀ Φ (Function.curry r) s a :=
      (continuous_apply a).comp ((continuous_apply s).comp hpi)
    by_cases h0 : π₀ s a = 0
    · have hzero : (fun r : S × A → ℝ ↦
          if rsfPolicy P ρ γ T π₀ Φ (Function.curry r) s a = 0 then 0
          else rsfPolicy P ρ γ T π₀ Φ (Function.curry r) s a *
            Real.log (rsfPolicy P ρ γ T π₀ Φ (Function.curry r) s a / π₀ s a)) = 0 := by
        ext r
        have hr0 : rsfPolicy P ρ γ T π₀ Φ (Function.curry r) s a = 0 := by
          rw [rsfPolicy_apply, boltzmannPolicy_apply, h0, zero_mul, zero_div]
        exact ite_eq_left_iff.mpr fun hne ↦ absurd hr0 hne
      rw [hzero]
      exact continuous_const
    · have hp_pos : ∀ r : S × A → ℝ,
          0 < rsfPolicy P ρ γ T π₀ Φ (Function.curry r) s a := fun r ↦ by
        rw [rsfPolicy_apply]
        exact boltzmannPolicy_pos hπ₀ T _ (lt_of_le_of_ne (hπ₀.nonneg s a) (Ne.symm h0))
      have hpos_eq : (fun r : S × A → ℝ ↦
            if rsfPolicy P ρ γ T π₀ Φ (Function.curry r) s a = 0 then 0
            else rsfPolicy P ρ γ T π₀ Φ (Function.curry r) s a *
              Real.log (rsfPolicy P ρ γ T π₀ Φ (Function.curry r) s a / π₀ s a)) =
          fun r ↦ rsfPolicy P ρ γ T π₀ Φ (Function.curry r) s a *
            Real.log (rsfPolicy P ρ γ T π₀ Φ (Function.curry r) s a / π₀ s a) := by
        ext r; exact ite_eq_right_iff.mpr fun h ↦ absurd h (hp_pos r).ne'
      rw [hpos_eq]
      exact hpi_sa.mul ((hpi_sa.div_const (π₀ s a)).log fun r ↦ div_ne_zero (hp_pos r).ne' h0)
  have hval : ∀ (πf : (S × A → ℝ) → Matrix S A ℝ),
      Continuous πf → (∀ r, IsStochasticMatrix (πf r)) →
      ∀ (rf : (S × A → ℝ) → S → A → ℝ), (∀ s a, Continuous fun r ↦ rf r s a) →
      Continuous fun r : S × A → ℝ ↦
        ∑ s : S, stationaryStateMarginal ρ s * valueFunction P (rf r) γ (πf r) s := by
    intro πf hπf hπf_st rf hrf
    have hM_cont : Continuous fun r : S × A → ℝ ↦
        1 - γ • mdpPolicyTransitionMatrix P (πf r) := by
      have hP_cont : Continuous fun r : S × A → ℝ ↦ mdpPolicyTransitionMatrix P (πf r) :=
        continuous_matrix fun s s' ↦ by
          simp only [mdpPolicyTransitionMatrix_apply]
          exact continuous_finsetSum Finset.univ fun a _ ↦
            continuous_const.mul ((continuous_apply a).comp ((continuous_apply s).comp hπf))
      exact continuous_const.sub (hP_cont.const_smul γ)
    have hdet_nz : ∀ r, IsUnit (1 - γ • mdpPolicyTransitionMatrix P (πf r)).det := fun r ↦
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_isStochasticMatrix
        (isStochasticMatrix_mdpPolicyTransitionMatrix hP (hπf_st r))
        (by rwa [abs_of_nonneg hγ₀]))
    have hinv_cont : Continuous fun r : S × A → ℝ ↦
        (1 - γ • mdpPolicyTransitionMatrix P (πf r))⁻¹ := by
      have hdet_cont : Continuous fun r : S × A → ℝ ↦
          (1 - γ • mdpPolicyTransitionMatrix P (πf r)).det := hM_cont.matrix_det
      have hadj_cont : Continuous fun r : S × A → ℝ ↦
          (1 - γ • mdpPolicyTransitionMatrix P (πf r)).adjugate := hM_cont.matrix_adjugate
      have hsmul : (fun r : S × A → ℝ ↦ (1 - γ • mdpPolicyTransitionMatrix P (πf r))⁻¹) =
          fun r ↦ (1 - γ • mdpPolicyTransitionMatrix P (πf r)).det⁻¹ •
            (1 - γ • mdpPolicyTransitionMatrix P (πf r)).adjugate := by
        ext r s s'
        have h := congrFun (congrFun (Matrix.inv_def (1 - γ • mdpPolicyTransitionMatrix P (πf r)))
          s) s'
        rw [Ring.inverse_eq_inv] at h
        exact h
      rw [hsmul]
      exact (hdet_cont.inv₀ fun r ↦ (hdet_nz r).ne_zero).smul hadj_cont
    have hv_eq : (fun r : S × A → ℝ ↦
          ∑ s : S, stationaryStateMarginal ρ s * valueFunction P (rf r) γ (πf r) s) =
        fun r ↦ ∑ s : S, stationaryStateMarginal ρ s *
          ((1 - γ • mdpPolicyTransitionMatrix P (πf r))⁻¹ *ᵥ mdpPolicyCost (rf r) (πf r)) s := by
      ext r
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      congr 1
      have hbell : (1 - γ • mdpPolicyTransitionMatrix P (πf r)) *ᵥ
          valueFunction P (rf r) γ (πf r) = mdpPolicyCost (rf r) (πf r) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
        ext u
        have hu := congr_fun
          (mdpPolicyBellmanOp_mdpPolicyValue hP (rf r) hγ₀ hγ₁ (hπf_st r)) u
        rw [← valueFunction_def] at hu
        simp only [mdpPolicyBellmanOp_apply, Matrix.mulVec, dotProduct, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul] at hu ⊢
        linarith
      have hinv : valueFunction P (rf r) γ (πf r) =
          (1 - γ • mdpPolicyTransitionMatrix P (πf r))⁻¹ *ᵥ mdpPolicyCost (rf r) (πf r) := by
        rw [← hbell, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hdet_nz r),
          Matrix.one_mulVec]
      rw [hinv]
    rw [hv_eq]
    refine continuous_finsetSum Finset.univ fun s _ ↦ continuous_const.mul ?_
    simp only [Matrix.mulVec, dotProduct, mdpPolicyCost_apply]
    refine continuous_finsetSum Finset.univ fun s' _ ↦ ?_
    have hR_ss' : Continuous fun r : S × A → ℝ ↦
        (1 - γ • mdpPolicyTransitionMatrix P (πf r))⁻¹ s s' :=
      (continuous_apply s').comp ((continuous_apply s).comp hinv_cont)
    refine hR_ss'.mul (continuous_finsetSum Finset.univ fun a' _ ↦ ?_)
    exact (hrf s' a').mul ((continuous_apply a').comp ((continuous_apply s').comp hπf))
  have h1 := hval (fun r ↦ rsfPolicy P ρ γ T π₀ Φ (Function.curry r)) hpi
    (fun r ↦ isStochasticMatrix_rsfPolicy P ρ γ T hπ₀ Φ (Function.curry r))
    (fun r ↦ regularizedReward π₀ T (Function.curry r)
      (rsfPolicy P ρ γ T π₀ Φ (Function.curry r)))
    fun s a ↦ by
      simp only [regularizedReward_apply]
      exact (continuous_apply (s, a)).sub (hkl s)
  have h2 := hval (fun _ ↦ π₀) continuous_const (fun _ ↦ hπ₀)
    (fun r ↦ regularizedReward π₀ T (Function.curry r) π₀)
    fun s a ↦ by
      simp only [regularizedReward_apply]
      exact (continuous_apply (s, a)).sub continuous_const
  have hsub := h1.sub h2
  change Continuous fun r : S × A → ℝ ↦
    (∑ s : S, stationaryStateMarginal ρ s *
      valueFunction P (regularizedReward π₀ T (Function.curry r)
        (rsfPolicy P ρ γ T π₀ Φ (Function.curry r))) γ
        (rsfPolicy P ρ γ T π₀ Φ (Function.curry r)) s) -
    (∑ s : S, stationaryStateMarginal ρ s *
      valueFunction P (regularizedReward π₀ T (Function.curry r) π₀) γ π₀ s) at hsub
  simpa only [regularizedReturn_def] using hsub

private lemma expected_regularizedReturn_rsfPolicy_isBigO_of_moments {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω}
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {π₀ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) {ρ : S × A → ℝ} (hρ_prob : IsProbDist ρ)
    (hρ_pos : ∀ sa, 0 < ρ sa) (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {d : ℕ} {Φ : Matrix (S × A) (Fin d) ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j))
    (eval : Ω → S × A → ℝ) (heval_meas : AEStronglyMeasurable eval μ)
    (hint_eval : ∀ sa, Integrable (fun ω ↦ eval ω sa) μ)
    (hint_sq : Integrable (fun ω ↦ ‖eval ω‖ ^ 2) μ)
    (hint_cube : Integrable (fun ω ↦ ‖eval ω‖ ^ 3) μ)
    (c₁ c₂ : ℝ)
    (hint_prod : ∀ i j : S × A, Integrable (fun ω ↦ eval ω i * eval ω j) μ)
    (hmom : ∀ i j : S × A, ∫ ω, eval ω i * eval ω j ∂μ = c₁ * diagRhoInv ρ i j + c₂) :
    (fun T : ℝ ↦
      (∫ ω, regularizedReturn P ρ π₀ γ T (Function.curry (eval ω))
          (rsfPolicy P ρ γ T π₀ Φ (Function.curry (eval ω))) ∂μ) -
        ((∫ ω, regularizedReturn P ρ π₀ γ T (Function.curry (eval ω)) π₀ ∂μ) +
          (1 / (2 * T * (1 - γ))) *
            (c₁ * (advantageKernel P ρ γ π₀ * l2RhoProjector ρ Φ * diagRhoInv ρ).trace -
              c₂ * (constFeatureProj ρ Φ ⬝ᵥ
                (advantageKernel P ρ γ π₀ *ᵥ constFeatureProj ρ Φ)))))
      =O[atTop] (fun T : ℝ ↦ 1 / T ^ 2) := by
  obtain ⟨C₃, hC₃, hrem⟩ :=
    abs_regularizedReturn_boltzmannPolicy_sub_le hP hπ₀ hρ_prob hstat hγ₀ hγ₁
  obtain ⟨C₂, hC₂, hdiff_bd⟩ := abs_regularizedReturn_boltzmannPolicy_diff_le hP hπ₀ hρ_prob hγ₀ hγ₁
  obtain ⟨K, hK, hq_norm⟩ := norm_rsfQHat_le (P := P) ρ γ π₀ Φ
  obtain ⟨hint_adv, hint_adv_eq⟩ := expected_advNormSq_diff_of_moments hP hρ_pos hγ₀ hγ₁ hπ₀ hli
    eval c₁ c₂ hint_prod hmom
  let Mrem : ℝ := C₃ * (K ^ 3 + K ^ 2) * ∫ ω, ‖eval ω‖ ^ 3 ∂μ
  refine isBigO_inv_sq_of_bound Mrem fun T hT ↦ ?_
  have hint_ref : Integrable
      (fun ω ↦ regularizedReturn P ρ π₀ γ T (Function.curry (eval ω)) π₀) μ :=
    integrable_regularizedReturn_ref hP hπ₀ hγ₀ hγ₁ T eval hint_eval
  have hmeas_diff : AEStronglyMeasurable (fun ω ↦
      regularizedReturn P ρ π₀ γ T (Function.curry (eval ω))
        (rsfPolicy P ρ γ T π₀ Φ (Function.curry (eval ω))) -
      regularizedReturn P ρ π₀ γ T (Function.curry (eval ω)) π₀) μ :=
    (continuous_rsfPolicy_sub_ref hP ρ hγ₀ hγ₁ hπ₀ Φ T).comp_aestronglyMeasurable heval_meas
  have hint_diff : Integrable (fun ω ↦
      regularizedReturn P ρ π₀ γ T (Function.curry (eval ω))
        (rsfPolicy P ρ γ T π₀ Φ (Function.curry (eval ω))) -
      regularizedReturn P ρ π₀ γ T (Function.curry (eval ω)) π₀) μ := by
    refine ((hint_sq.const_mul (C₂ * (K ^ 2 + K))).div_const T).mono' hmeas_diff
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hbd := hdiff_bd T hT (Function.curry (eval ω))
      (rsfQHat P ρ γ π₀ Φ (Function.curry (eval ω)))
    rw [← rsfPolicy_def, Function.uncurry_curry] at hbd
    have hq := hq_norm (eval ω)
    have hnr : 0 ≤ ‖eval ω‖ := norm_nonneg _
    have hnum : ‖rsfQHat P ρ γ π₀ Φ (Function.curry (eval ω))‖ ^ 2 +
        ‖rsfQHat P ρ γ π₀ Φ (Function.curry (eval ω))‖ * ‖eval ω‖ ≤
        (K ^ 2 + K) * ‖eval ω‖ ^ 2 := by
      have hsq : ‖rsfQHat P ρ γ π₀ Φ (Function.curry (eval ω))‖ ^ 2 ≤ (K * ‖eval ω‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hq 2
      nlinarith [mul_le_mul_of_nonneg_right hq hnr]
    rw [Real.norm_eq_abs]
    refine hbd.trans ?_
    have hle : C₂ * (‖rsfQHat P ρ γ π₀ Φ (Function.curry (eval ω))‖ ^ 2 +
          ‖rsfQHat P ρ γ π₀ Φ (Function.curry (eval ω))‖ * ‖eval ω‖) / T ≤
        C₂ * (K ^ 2 + K) * ‖eval ω‖ ^ 2 / T := by
      refine div_le_div_of_nonneg_right (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnum hC₂) hT.le
    simpa [div_eq_mul_inv, mul_assoc] using hle
  have hint_rsf : Integrable (fun ω ↦
      regularizedReturn P ρ π₀ γ T (Function.curry (eval ω))
        (rsfPolicy P ρ γ T π₀ Φ (Function.curry (eval ω)))) μ := by
    have hsum := hint_diff.add hint_ref
    refine hsum.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply]; ring
  let α : ℝ := 1 / (2 * T * (1 - γ))
  have hint_err : Integrable (fun ω ↦
      (regularizedReturn P ρ π₀ γ T (Function.curry (eval ω))
        (rsfPolicy P ρ γ T π₀ Φ (Function.curry (eval ω))) -
       regularizedReturn P ρ π₀ γ T (Function.curry (eval ω)) π₀) -
      α * (advNormSq ρ π₀ (qValue P (Function.curry (eval ω)) γ π₀) -
        advNormSq ρ π₀ (rsfQHat P ρ γ π₀ Φ (Function.curry (eval ω)) -
          qValue P (Function.curry (eval ω)) γ π₀))) μ :=
    hint_diff.sub (hint_adv.const_mul α)
  have herr_eq : (∫ ω, regularizedReturn P ρ π₀ γ T (Function.curry (eval ω))
        (rsfPolicy P ρ γ T π₀ Φ (Function.curry (eval ω))) ∂μ) -
      ((∫ ω, regularizedReturn P ρ π₀ γ T (Function.curry (eval ω)) π₀ ∂μ) +
        α * (c₁ * (advantageKernel P ρ γ π₀ * l2RhoProjector ρ Φ * diagRhoInv ρ).trace -
          c₂ * (constFeatureProj ρ Φ ⬝ᵥ
            (advantageKernel P ρ γ π₀ *ᵥ constFeatureProj ρ Φ)))) =
      ∫ ω, ((regularizedReturn P ρ π₀ γ T (Function.curry (eval ω))
          (rsfPolicy P ρ γ T π₀ Φ (Function.curry (eval ω))) -
        regularizedReturn P ρ π₀ γ T (Function.curry (eval ω)) π₀) -
        α * (advNormSq ρ π₀ (qValue P (Function.curry (eval ω)) γ π₀) -
          advNormSq ρ π₀ (rsfQHat P ρ γ π₀ Φ (Function.curry (eval ω)) -
            qValue P (Function.curry (eval ω)) γ π₀))) ∂μ := by
    rw [integral_sub hint_diff (hint_adv.const_mul α), integral_sub hint_rsf hint_ref,
      integral_const_mul, hint_adv_eq]
    ring
  rw [herr_eq]
  refine (abs_integral_le_integral_abs).trans ?_
  have hpt : ∀ ω : Ω,
      |regularizedReturn P ρ π₀ γ T (Function.curry (eval ω))
          (rsfPolicy P ρ γ T π₀ Φ (Function.curry (eval ω))) -
        regularizedReturn P ρ π₀ γ T (Function.curry (eval ω)) π₀ -
        α * (advNormSq ρ π₀ (qValue P (Function.curry (eval ω)) γ π₀) -
          advNormSq ρ π₀ (rsfQHat P ρ γ π₀ Φ (Function.curry (eval ω)) -
            qValue P (Function.curry (eval ω)) γ π₀))| ≤
      C₃ * (K ^ 3 + K ^ 2) * ‖eval ω‖ ^ 3 / T ^ 2 := fun ω ↦ by
    have hbd := hrem T hT (Function.curry (eval ω))
      (rsfQHat P ρ γ π₀ Φ (Function.curry (eval ω)))
    rw [← rsfPolicy_def, Function.uncurry_curry] at hbd
    have hrew : regularizedReturn P ρ π₀ γ T (Function.curry (eval ω))
          (rsfPolicy P ρ γ T π₀ Φ (Function.curry (eval ω))) -
        regularizedReturn P ρ π₀ γ T (Function.curry (eval ω)) π₀ -
        α * (advNormSq ρ π₀ (qValue P (Function.curry (eval ω)) γ π₀) -
          advNormSq ρ π₀ (rsfQHat P ρ γ π₀ Φ (Function.curry (eval ω)) -
            qValue P (Function.curry (eval ω)) γ π₀)) =
        regularizedReturn P ρ π₀ γ T (Function.curry (eval ω))
          (rsfPolicy P ρ γ T π₀ Φ (Function.curry (eval ω))) -
        (regularizedReturn P ρ π₀ γ T (Function.curry (eval ω)) π₀ +
          (1 / (2 * T * (1 - γ))) *
            (advNormSq ρ π₀ (qValue P (Function.curry (eval ω)) γ π₀) -
              advNormSq ρ π₀ (rsfQHat P ρ γ π₀ Φ (Function.curry (eval ω)) -
                qValue P (Function.curry (eval ω)) γ π₀))) := by
      dsimp only [α]; ring
    rw [hrew]
    refine hbd.trans ?_
    have hq := hq_norm (eval ω)
    have hnr : 0 ≤ ‖eval ω‖ := norm_nonneg _
    have hq3 : ‖rsfQHat P ρ γ π₀ Φ (Function.curry (eval ω))‖ ^ 3 ≤ K ^ 3 * ‖eval ω‖ ^ 3 := by
      calc ‖rsfQHat P ρ γ π₀ Φ (Function.curry (eval ω))‖ ^ 3
          ≤ (K * ‖eval ω‖) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hq 3
        _ = K ^ 3 * ‖eval ω‖ ^ 3 := by ring
    have hq2 : ‖rsfQHat P ρ γ π₀ Φ (Function.curry (eval ω))‖ ^ 2 * ‖eval ω‖ ≤
        K ^ 2 * ‖eval ω‖ ^ 3 := by
      calc ‖rsfQHat P ρ γ π₀ Φ (Function.curry (eval ω))‖ ^ 2 * ‖eval ω‖
          ≤ (K * ‖eval ω‖) ^ 2 * ‖eval ω‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hq 2) hnr
        _ = K ^ 2 * ‖eval ω‖ ^ 3 := by ring
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg T)
    calc C₃ * (‖rsfQHat P ρ γ π₀ Φ (Function.curry (eval ω))‖ ^ 3 +
          ‖rsfQHat P ρ γ π₀ Φ (Function.curry (eval ω))‖ ^ 2 * ‖eval ω‖)
        ≤ C₃ * (K ^ 3 * ‖eval ω‖ ^ 3 + K ^ 2 * ‖eval ω‖ ^ 3) :=
          mul_le_mul_of_nonneg_left (add_le_add hq3 hq2) hC₃
      _ = C₃ * (K ^ 3 + K ^ 2) * ‖eval ω‖ ^ 3 := by ring
  calc ∫ ω, |regularizedReturn P ρ π₀ γ T (Function.curry (eval ω))
          (rsfPolicy P ρ γ T π₀ Φ (Function.curry (eval ω))) -
        regularizedReturn P ρ π₀ γ T (Function.curry (eval ω)) π₀ -
        α * (advNormSq ρ π₀ (qValue P (Function.curry (eval ω)) γ π₀) -
          advNormSq ρ π₀ (rsfQHat P ρ γ π₀ Φ (Function.curry (eval ω)) -
            qValue P (Function.curry (eval ω)) γ π₀))| ∂μ
      ≤ ∫ ω, (C₃ * (K ^ 3 + K ^ 2) * ‖eval ω‖ ^ 3 / T ^ 2) ∂μ :=
        integral_mono hint_err.abs ((hint_cube.const_mul _).div_const (T ^ 2)) hpt
    _ = Mrem / T ^ 2 := by
        rw [integral_div, integral_const_mul]

end FeatureReturnAlgebra

section TheoremFeatureReturn

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]

private lemma aemeasurable_coe_euclideanSpace (ρ : S × A → ℝ) :
    AEStronglyMeasurable (fun r : EuclideanSpace ℝ (S × A) ↦ (r : S × A → ℝ))
      (gaussianRewardMeasure ρ) := by
  have hcont : Continuous (fun r : EuclideanSpace ℝ (S × A) ↦ (r : S × A → ℝ)) := by
    rw [continuous_pi_iff]
    intro sa
    exact (EuclideanSpace.proj (𝕜 := ℝ) sa).continuous
  exact hcont.aestronglyMeasurable

/-- **Theorem (`thm:featurereturn`), Gaussian reward model, general linearly independent
features**: for linearly independent features `Φ`, the expected regularized return of `rsfPolicy`
under `gaussianRewardMeasure ρ` satisfies
`E[G^{π̂}_r] = E[G^{π₀}_r] + (1 / (2 * T * (1 - γ))) * Tr(A_{π₀} * Π * diag(ρ)⁻¹) + O(1 / T²)`. -/
theorem gaussianReward_expected_regularizedReturn_rsfPolicy_isBigO_of_linearIndependent
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {π₀ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) {ρ : S × A → ℝ} (hρ_prob : IsProbDist ρ)
    (hρ_pos : ∀ sa, 0 < ρ sa) (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {d : ℕ} {Φ : Matrix (S × A) (Fin d) ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j)) :
    (fun T : ℝ ↦
      (∫ r : EuclideanSpace ℝ (S × A),
        regularizedReturn P ρ π₀ γ T (Function.curry (r : S × A → ℝ))
          (rsfPolicy P ρ γ T π₀ Φ (Function.curry (r : S × A → ℝ)))
        ∂(gaussianRewardMeasure ρ)) -
      ((∫ r : EuclideanSpace ℝ (S × A),
        regularizedReturn P ρ π₀ γ T (Function.curry (r : S × A → ℝ)) π₀
        ∂(gaussianRewardMeasure ρ)) +
        (1 / (2 * T * (1 - γ))) *
          (advantageKernel P ρ γ π₀ * l2RhoProjector ρ Φ * diagRhoInv ρ).trace))
      =O[atTop] (fun T : ℝ ↦ 1 / T ^ 2) := by
  have h := expected_regularizedReturn_rsfPolicy_isBigO_of_moments
    (μ := gaussianRewardMeasure ρ) hP hπ₀ hρ_prob hρ_pos hstat hγ₀ hγ₁ hli
    (fun r : EuclideanSpace ℝ (S × A) ↦ (r : S × A → ℝ))
    (aemeasurable_coe_euclideanSpace ρ)
    (fun sa ↦ integrable_eval_gaussianRewardMeasure ρ sa)
    (integrable_norm_sq_gaussianRewardMeasure ρ)
    (integrable_norm_cube_gaussianRewardMeasure ρ) 1 0
    (fun i j ↦ integrable_mul_eval_gaussianRewardMeasure ρ i j)
    (fun i j ↦ by rw [one_mul, add_zero]; exact gaussianReward_secondMoment_apply hρ_pos i j)
  simpa only [one_mul, zero_mul, sub_zero] using h

/-- **Theorem (`thm:featurereturn`), Gaussian reward model, `L²(ρ)`-orthonormal features**:
for `L²(ρ)`-orthonormal features `Φ`, the expected regularized return of `rsfPolicy` under
`gaussianRewardMeasure ρ` satisfies
`E[G^{π̂}_r] = E[G^{π₀}_r] + (1 / (2 * T * (1 - γ))) * Tr(Φᵀ * A_{π₀} * Φ) + O(1 / T²)`. -/
theorem gaussianReward_expected_regularizedReturn_rsfPolicy_isBigO
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {π₀ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) {ρ : S × A → ℝ} (hρ_prob : IsProbDist ρ)
    (hρ_pos : ∀ sa, 0 < ρ sa) (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {d : ℕ} {Φ : Matrix (S × A) (Fin d) ℝ}
    (hΦ : IsL2RhoOrthonormal ρ Φ) :
    (fun T : ℝ ↦
      (∫ r : EuclideanSpace ℝ (S × A),
        regularizedReturn P ρ π₀ γ T (Function.curry (r : S × A → ℝ))
          (rsfPolicy P ρ γ T π₀ Φ (Function.curry (r : S × A → ℝ)))
        ∂(gaussianRewardMeasure ρ)) -
      ((∫ r : EuclideanSpace ℝ (S × A),
        regularizedReturn P ρ π₀ γ T (Function.curry (r : S × A → ℝ)) π₀
        ∂(gaussianRewardMeasure ρ)) +
        (1 / (2 * T * (1 - γ))) *
          (Φᵀ * advantageKernel P ρ γ π₀ * Φ).trace))
      =O[atTop] (fun T : ℝ ↦ 1 / T ^ 2) := by
  have h := gaussianReward_expected_regularizedReturn_rsfPolicy_isBigO_of_linearIndependent
    hP hπ₀ hρ_prob hρ_pos hstat hγ₀ hγ₁ (linearIndependent_of_isL2RhoOrthonormal hΦ)
  rwa [trace_mul_l2RhoProjector_diagRhoInv hρ_pos hΦ] at h

/-- **Theorem (`thm:featurereturn`), goal-reaching reward model, general linearly independent
features**: for linearly independent features `Φ`, the expected regularized return of `rsfPolicy`
under `goalRewardMeasure ρ` satisfies
`E[G^{π̂}_r] = E[G^{π₀}_r] + (1 / (2 * T * (1 - γ))) * Tr(A_{π₀} * Π * diag(ρ)⁻¹) + O(1 / T²)`. -/
theorem goalReward_expected_regularizedReturn_rsfPolicy_isBigO_of_linearIndependent
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {π₀ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) {ρ : S × A → ℝ} (hρ_prob : IsProbDist ρ)
    (hρ_pos : ∀ sa, 0 < ρ sa) (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {d : ℕ} {Φ : Matrix (S × A) (Fin d) ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j)) :
    (fun T : ℝ ↦
      (∫ r : S × A → ℝ,
        regularizedReturn P ρ π₀ γ T (Function.curry r)
          (rsfPolicy P ρ γ T π₀ Φ (Function.curry r))
        ∂(goalRewardMeasure ρ)) -
      ((∫ r : S × A → ℝ,
        regularizedReturn P ρ π₀ γ T (Function.curry r) π₀
        ∂(goalRewardMeasure ρ)) +
        (1 / (2 * T * (1 - γ))) *
          (advantageKernel P ρ γ π₀ * l2RhoProjector ρ Φ * diagRhoInv ρ).trace))
      =O[atTop] (fun T : ℝ ↦ 1 / T ^ 2) := by
  have h := expected_regularizedReturn_rsfPolicy_isBigO_of_moments
    (μ := goalRewardMeasure ρ) hP hπ₀ hρ_prob hρ_pos hstat hγ₀ hγ₁ hli
    (fun r : S × A → ℝ ↦ r) continuous_id.aestronglyMeasurable
    (fun sa ↦ integrable_goalRewardMeasure ρ _)
    (integrable_goalRewardMeasure ρ _)
    (integrable_goalRewardMeasure ρ _) 1 0
    (fun _ _ ↦ integrable_goalRewardMeasure ρ _)
    (fun i j ↦ by rw [one_mul, add_zero]; exact goalReward_secondMoment_apply hρ_pos i j)
  simpa only [one_mul, zero_mul, sub_zero] using h

/-- **Theorem (`thm:featurereturn`), goal-reaching reward model, `L²(ρ)`-orthonormal features**:
for `L²(ρ)`-orthonormal features `Φ`, the expected regularized return of `rsfPolicy` under
`goalRewardMeasure ρ` satisfies
`E[G^{π̂}_r] = E[G^{π₀}_r] + (1 / (2 * T * (1 - γ))) * Tr(Φᵀ * A_{π₀} * Φ) + O(1 / T²)`. -/
theorem goalReward_expected_regularizedReturn_rsfPolicy_isBigO
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {π₀ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) {ρ : S × A → ℝ} (hρ_prob : IsProbDist ρ)
    (hρ_pos : ∀ sa, 0 < ρ sa) (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {d : ℕ} {Φ : Matrix (S × A) (Fin d) ℝ}
    (hΦ : IsL2RhoOrthonormal ρ Φ) :
    (fun T : ℝ ↦
      (∫ r : S × A → ℝ,
        regularizedReturn P ρ π₀ γ T (Function.curry r)
          (rsfPolicy P ρ γ T π₀ Φ (Function.curry r))
        ∂(goalRewardMeasure ρ)) -
      ((∫ r : S × A → ℝ,
        regularizedReturn P ρ π₀ γ T (Function.curry r) π₀
        ∂(goalRewardMeasure ρ)) +
        (1 / (2 * T * (1 - γ))) *
          (Φᵀ * advantageKernel P ρ γ π₀ * Φ).trace))
      =O[atTop] (fun T : ℝ ↦ 1 / T ^ 2) := by
  have h := goalReward_expected_regularizedReturn_rsfPolicy_isBigO_of_linearIndependent
    hP hπ₀ hρ_prob hρ_pos hstat hγ₀ hγ₁ (linearIndependent_of_isL2RhoOrthonormal hΦ)
  rwa [trace_mul_l2RhoProjector_diagRhoInv hρ_pos hΦ] at h

private lemma integrable_sq_of_integrable_abs_cube {pw : Measure ℝ} [IsProbabilityMeasure pw]
    (hpw3 : Integrable (fun w : ℝ ↦ |w| ^ 3) pw) :
    Integrable (fun w : ℝ ↦ w ^ 2) pw := by
  refine ((integrable_const (1 : ℝ)).add hpw3).mono' (aestronglyMeasurable_id.pow 2)
    (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg w)]
  dsimp only [Pi.add_apply]
  have hle : |w| ^ 2 ≤ 1 + |w| ^ 3 := by
    nlinarith [sq_nonneg |w|, abs_nonneg w, sq_nonneg (|w| - 1)]
  simpa [sq_abs] using hle

omit [DecidableEq S] [DecidableEq A] in
private lemma integrable_eval_of_integrable_norm_sq_pi {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (hμ : IsProbabilityMeasure μ) (eval : Ω → S × A → ℝ)
    (hmeas : ∀ sa : S × A, AEStronglyMeasurable (fun ω ↦ eval ω sa) μ)
    (hnorm2 : Integrable (fun ω ↦ ‖eval ω‖ ^ 2) μ) (sa : S × A) :
    Integrable (fun ω ↦ eval ω sa) μ := by
  refine ((integrable_const (1 : ℝ)).add hnorm2).mono' (hmeas sa)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hle : ‖eval ω sa‖ ≤ ‖eval ω‖ := norm_le_pi_norm (eval ω) sa
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖eval ω‖ - 1), norm_nonneg (eval ω sa)]

/-- **Theorem (`thm:featurereturn`), scattered reward model, general linearly independent
features**: assuming finite absolute third weight moment `Integrable (fun w ↦ |w| ^ 3) pw`,
the expected regularized return of `rsfPolicy` under `scatteredRewardMeasure ρ κ pw` satisfies
`E[G^{π̂}_r] = E[G^{π₀}_r] + (1 / (2 * T * (1 - γ))) * (κ (μ² + σ²) Tr(A_{π₀} Π diag(ρ)⁻¹) -
(κ μ)² ϕ_cstᵀ A_{π₀} ϕ_cst) + O(1 / T²)`. -/
theorem scatteredReward_expected_regularizedReturn_rsfPolicy_isBigO_of_linearIndependent
    [MeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace S] [DiscreteMeasurableSpace A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {π₀ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) {ρ : S × A → ℝ} (hρ_prob : IsProbDist ρ)
    (hρ_pos : ∀ sa, 0 < ρ sa) (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (κ : ℝ≥0) {pw : Measure ℝ} [IsProbabilityMeasure pw]
    (hpw3 : Integrable (fun w : ℝ ↦ |w| ^ 3) pw) {d : ℕ} {Φ : Matrix (S × A) (Fin d) ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j)) :
    (fun T : ℝ ↦
      (∫ r : S × A → ℝ,
        regularizedReturn P ρ π₀ γ T (Function.curry r)
          (rsfPolicy P ρ γ T π₀ Φ (Function.curry r))
        ∂(scatteredRewardMeasure ρ κ pw)) -
      ((∫ r : S × A → ℝ,
        regularizedReturn P ρ π₀ γ T (Function.curry r) π₀
        ∂(scatteredRewardMeasure ρ κ pw)) +
        (1 / (2 * T * (1 - γ))) *
          ((κ : ℝ) * (weightMean pw ^ 2 + weightVar pw) *
            (advantageKernel P ρ γ π₀ * l2RhoProjector ρ Φ * diagRhoInv ρ).trace -
          ((κ : ℝ) * weightMean pw) ^ 2 *
            (constFeatureProj ρ Φ ⬝ᵥ
              (advantageKernel P ρ γ π₀ *ᵥ constFeatureProj ρ Φ)))))
      =O[atTop] (fun T : ℝ ↦ 1 / T ^ 2) := by
  have hpw2 : Integrable (fun w : ℝ ↦ w ^ 2) pw := integrable_sq_of_integrable_abs_cube hpw3
  have hnorm2 : Integrable (fun r : S × A → ℝ ↦ ‖r‖ ^ 2) (scatteredRewardMeasure ρ κ pw) :=
    integrable_norm_sq_scatteredRewardMeasure hρ_prob κ hpw2
  have hnorm3 : Integrable (fun r : S × A → ℝ ↦ ‖r‖ ^ 3) (scatteredRewardMeasure ρ κ pw) :=
    integrable_norm_cube_scatteredRewardMeasure hρ_prob κ hpw3
  exact expected_regularizedReturn_rsfPolicy_isBigO_of_moments
    (μ := scatteredRewardMeasure ρ κ pw) hP hπ₀ hρ_prob hρ_pos hstat hγ₀ hγ₁ hli
    (fun r : S × A → ℝ ↦ r) continuous_id.aestronglyMeasurable
    (fun sa ↦ integrable_eval_of_integrable_norm_sq_pi
      (isProbabilityMeasure_scatteredRewardMeasure hρ_prob κ pw) (fun r ↦ r)
      (fun x ↦ (continuous_apply x).aestronglyMeasurable) hnorm2 sa)
    hnorm2 hnorm3 ((κ : ℝ) * (weightMean pw ^ 2 + weightVar pw)) (((κ : ℝ) * weightMean pw) ^ 2)
    (fun i j ↦ integrable_mul_eval_scatteredRewardMeasure hρ_prob κ hpw2 i j)
    (fun i j ↦ scatteredReward_secondMoment_apply hρ_prob hρ_pos κ hpw2 i j)

/-- **Theorem (`thm:featurereturn`), scattered reward model, `L²(ρ)`-orthonormal features**:
assuming finite absolute third weight moment `Integrable (fun w ↦ |w| ^ 3) pw`, the expected
regularized return of `rsfPolicy` under `scatteredRewardMeasure ρ κ pw` satisfies
`E[G^{π̂}_r] = E[G^{π₀}_r] + (1 / (2 * T * (1 - γ))) * (κ (μ² + σ²) Tr(Φᵀ A_{π₀} Φ) -
(κ μ)² ϕ_cstᵀ A_{π₀} ϕ_cst) + O(1 / T²)`. -/
theorem scatteredReward_expected_regularizedReturn_rsfPolicy_isBigO
    [MeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace S] [DiscreteMeasurableSpace A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {π₀ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) {ρ : S × A → ℝ} (hρ_prob : IsProbDist ρ)
    (hρ_pos : ∀ sa, 0 < ρ sa) (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (κ : ℝ≥0) {pw : Measure ℝ} [IsProbabilityMeasure pw]
    (hpw3 : Integrable (fun w : ℝ ↦ |w| ^ 3) pw) {d : ℕ} {Φ : Matrix (S × A) (Fin d) ℝ}
    (hΦ : IsL2RhoOrthonormal ρ Φ) :
    (fun T : ℝ ↦
      (∫ r : S × A → ℝ,
        regularizedReturn P ρ π₀ γ T (Function.curry r)
          (rsfPolicy P ρ γ T π₀ Φ (Function.curry r))
        ∂(scatteredRewardMeasure ρ κ pw)) -
      ((∫ r : S × A → ℝ,
        regularizedReturn P ρ π₀ γ T (Function.curry r) π₀
        ∂(scatteredRewardMeasure ρ κ pw)) +
        (1 / (2 * T * (1 - γ))) *
          ((κ : ℝ) * (weightMean pw ^ 2 + weightVar pw) *
            (Φᵀ * advantageKernel P ρ γ π₀ * Φ).trace -
          ((κ : ℝ) * weightMean pw) ^ 2 *
            (constFeatureProj ρ Φ ⬝ᵥ
              (advantageKernel P ρ γ π₀ *ᵥ constFeatureProj ρ Φ)))))
      =O[atTop] (fun T : ℝ ↦ 1 / T ^ 2) := by
  have h := scatteredReward_expected_regularizedReturn_rsfPolicy_isBigO_of_linearIndependent
    hP hπ₀ hρ_prob hρ_pos hstat hγ₀ hγ₁ κ hpw3 (linearIndependent_of_isL2RhoOrthonormal hΦ)
  rwa [trace_mul_l2RhoProjector_diagRhoInv hρ_pos hΦ] at h

end TheoremFeatureReturn

section CorollaryOptimalFeatures

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]

private lemma tendsto_scaled_expected_gain_of_isBigO {g₁ g₂ : ℝ → ℝ} (γ L : ℝ)
    (hbig : (fun T : ℝ ↦ g₁ T - (g₂ T + (1 / (2 * T * (1 - γ))) * L)) =O[atTop]
      (fun T : ℝ ↦ 1 / T ^ 2)) :
    Tendsto (fun T : ℝ ↦ T * (g₁ T - g₂ T)) atTop (nhds (L / (2 * (1 - γ)))) := by
  let L0 := L / (2 * (1 - γ))
  have hL_big : (fun T : ℝ ↦ (g₁ T - g₂ T) - L0 / T) =O[atTop] (fun T : ℝ ↦ 1 / T ^ 2) := by
    have heq : (fun T : ℝ ↦ (g₁ T - g₂ T) - L0 / T) =
        fun T : ℝ ↦ g₁ T - (g₂ T + (1 / (2 * T * (1 - γ))) * L) := by
      ext T; dsimp only [L0]; rw [sub_add_eq_sub_sub, div_div, div_eq_mul_inv, div_eq_mul_inv,
        one_mul, mul_comm L]
      congr 2; ring
    rw [heq]; exact hbig
  rw [isBigO_iff] at hL_big
  obtain ⟨C, hC⟩ := hL_big
  have hzero : Tendsto (fun T : ℝ ↦ T * ((g₁ T - g₂ T) - L0 / T)) atTop (nhds 0) := by
    have hev : ∀ᶠ T in atTop, |T * ((g₁ T - g₂ T) - L0 / T)| ≤ |C| / T := by
      filter_upwards [hC, Filter.eventually_gt_atTop (0 : ℝ)] with T hCT hT
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (one_div_nonneg.mpr (sq_nonneg T))] at hCT
      rw [abs_mul, abs_of_pos hT]
      calc T * |(g₁ T - g₂ T) - L0 / T| ≤ T * (C * (1 / T ^ 2)) :=
            mul_le_mul_of_nonneg_left hCT hT.le
        _ ≤ T * (|C| * (1 / T ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) hT.le
        _ = |C| / T := by field_simp [hT.ne']
    have hinv : Tendsto (fun T : ℝ ↦ |C| / T) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hneg_inv : Tendsto (fun T : ℝ ↦ -(|C| / T)) atTop (nhds 0) := by
      simpa using hinv.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg_inv hinv
      (Filter.Eventually.mono hev fun T hT ↦ by linarith [(abs_le.mp hT).1])
      (Filter.Eventually.mono hev fun T hT ↦ (abs_le.mp hT).2)
  have heq : ∀ᶠ T in atTop, L0 + T * ((g₁ T - g₂ T) - L0 / T) = T * (g₁ T - g₂ T) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    field_simp [hT.ne']; ring
  simpa using (tendsto_const_nhds.add hzero).congr' heq

/-- **Corollary (`cor:optfeatures`), Gaussian model (`L²(ρ)`-orthonormal & general linearly
independent features)**: the leading `(1 / (2 * T * (1 - γ)))` expected regularized return gain of
`Φ` under `gaussianRewardMeasure ρ` is maximized over all `d`-dimensional linearly independent
feature matrices by `optimalKernelFeatures` (`Φ*`), attaining
`∑_{i < d} λ_i(diag(ρ)⁻¹ A_{π₀}) / (2 * (1 - γ))`. -/
theorem gaussianReward_optimalKernelFeatures_maximizes_expected_return_gain
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {π₀ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) {ρ : S × A → ℝ} (hρ_prob : IsProbDist ρ)
    (hρ_pos : ∀ sa, 0 < ρ sa) (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {d : ℕ} {Φ : Matrix (S × A) (Fin d) ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j)) :
    let hd : d ≤ Fintype.card (S × A) := (by
      have := hli.fintype_card_le_finrank
      rwa [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at this)
    let hK := isHermitian_advantageKernel P ρ γ π₀
    let ΦStar := optimalKernelFeatures ρ hK hd
    let L := (∑ i : Fin d, kernelEigenvalues ρ hK (Fin.castLE hd i)) / (2 * (1 - γ))
    (Tendsto (fun T : ℝ ↦ T *
      ((∫ r : EuclideanSpace ℝ (S × A),
        regularizedReturn P ρ π₀ γ T (Function.curry (r : S × A → ℝ))
          (rsfPolicy P ρ γ T π₀ Φ (Function.curry (r : S × A → ℝ)))
        ∂(gaussianRewardMeasure ρ)) -
       (∫ r : EuclideanSpace ℝ (S × A),
        regularizedReturn P ρ π₀ γ T (Function.curry (r : S × A → ℝ)) π₀
        ∂(gaussianRewardMeasure ρ)))) atTop
      (nhds ((advantageKernel P ρ γ π₀ * l2RhoProjector ρ Φ * diagRhoInv ρ).trace /
        (2 * (1 - γ))))) ∧
    (Tendsto (fun T : ℝ ↦ T *
      ((∫ r : EuclideanSpace ℝ (S × A),
        regularizedReturn P ρ π₀ γ T (Function.curry (r : S × A → ℝ))
          (rsfPolicy P ρ γ T π₀ ΦStar (Function.curry (r : S × A → ℝ)))
        ∂(gaussianRewardMeasure ρ)) -
       (∫ r : EuclideanSpace ℝ (S × A),
        regularizedReturn P ρ π₀ γ T (Function.curry (r : S × A → ℝ)) π₀
        ∂(gaussianRewardMeasure ρ)))) atTop (nhds L)) ∧
    ((advantageKernel P ρ γ π₀ * l2RhoProjector ρ Φ * diagRhoInv ρ).trace / (2 * (1 - γ)) ≤ L) := by
  intro hd hK ΦStar L
  obtain ⟨Φ₀, _, _, _, hΦ₀, hP₀⟩ := exists_isL2RhoOrthonormal_basis hρ_pos hli
  have hbig_Φ := gaussianReward_expected_regularizedReturn_rsfPolicy_isBigO_of_linearIndependent
    hP hπ₀ hρ_prob hρ_pos hstat hγ₀ hγ₁ hli
  have hbig_Star := gaussianReward_expected_regularizedReturn_rsfPolicy_isBigO
    hP hπ₀ hρ_prob hρ_pos hstat hγ₀ hγ₁ (isL2RhoOrthonormal_optimalKernelFeatures hρ_pos hK hd)
  have h1γ : 0 < 2 * (1 - γ) := by linarith
  have hL_Φ := tendsto_scaled_expected_gain_of_isBigO γ
    (advantageKernel P ρ γ π₀ * l2RhoProjector ρ Φ * diagRhoInv ρ).trace hbig_Φ
  have hL_Star : Tendsto (fun T : ℝ ↦ T *
      ((∫ r : EuclideanSpace ℝ (S × A),
        regularizedReturn P ρ π₀ γ T (Function.curry (r : S × A → ℝ))
          (rsfPolicy P ρ γ T π₀ ΦStar (Function.curry (r : S × A → ℝ)))
        ∂(gaussianRewardMeasure ρ)) -
       (∫ r : EuclideanSpace ℝ (S × A),
        regularizedReturn P ρ π₀ γ T (Function.curry (r : S × A → ℝ)) π₀
        ∂(gaussianRewardMeasure ρ)))) atTop (nhds L) := by
    rw [show L = (ΦStarᵀ * advantageKernel P ρ γ π₀ * ΦStar).trace / (2 * (1 - γ)) by
      dsimp only [L, ΦStar]; rw [trace_optimalKernelFeatures_eq_sum hρ_pos hK hd]]
    exact tendsto_scaled_expected_gain_of_isBigO γ
      (ΦStarᵀ * advantageKernel P ρ γ π₀ * ΦStar).trace hbig_Star
  have hmax : (advantageKernel P ρ γ π₀ * l2RhoProjector ρ Φ * diagRhoInv ρ).trace / (2 * (1 - γ)) ≤
      L := by
    rw [← hP₀, trace_mul_l2RhoProjector_diagRhoInv hρ_pos hΦ₀]
    refine div_le_div_of_nonneg_right ?_ h1γ.le
    simpa only [show ∀ hd' : d ≤ Fintype.card (S × A),
        ∑ i : Fin d, kernelEigenvalues ρ hK (Fin.castLE hd' i) =
          ∑ i : Fin d, kernelEigenvalues ρ hK (Fin.castLE hd i) from fun _ ↦ rfl] using
      trace_orthonormal_quad_le_sum_kernelEigenvalues hρ_pos hK hΦ₀
  exact ⟨hL_Φ, hL_Star, hmax⟩

/-- **Corollary (`cor:optfeatures`), goal-reaching model**: the leading `(1 / (2 * T * (1 - γ)))`
expected regularized return gain of `Φ` under `goalRewardMeasure ρ` is maximized over all
`d`-dimensional linearly independent feature matrices by `optimalKernelFeatures` (`Φ*`), attaining
`∑_{i < d} λ_i(diag(ρ)⁻¹ A_{π₀}) / (2 * (1 - γ))`. -/
theorem goalReward_optimalKernelFeatures_maximizes_expected_return_gain
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {π₀ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) {ρ : S × A → ℝ} (hρ_prob : IsProbDist ρ)
    (hρ_pos : ∀ sa, 0 < ρ sa) (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {d : ℕ} {Φ : Matrix (S × A) (Fin d) ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j)) :
    let hd : d ≤ Fintype.card (S × A) := (by
      have := hli.fintype_card_le_finrank
      rwa [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at this)
    let hK := isHermitian_advantageKernel P ρ γ π₀
    let ΦStar := optimalKernelFeatures ρ hK hd
    let L := (∑ i : Fin d, kernelEigenvalues ρ hK (Fin.castLE hd i)) / (2 * (1 - γ))
    (Tendsto (fun T : ℝ ↦ T *
      ((∫ r : S × A → ℝ,
        regularizedReturn P ρ π₀ γ T (Function.curry r)
          (rsfPolicy P ρ γ T π₀ Φ (Function.curry r))
        ∂(goalRewardMeasure ρ)) -
       (∫ r : S × A → ℝ,
        regularizedReturn P ρ π₀ γ T (Function.curry r) π₀
        ∂(goalRewardMeasure ρ)))) atTop
      (nhds ((advantageKernel P ρ γ π₀ * l2RhoProjector ρ Φ * diagRhoInv ρ).trace /
        (2 * (1 - γ))))) ∧
    (Tendsto (fun T : ℝ ↦ T *
      ((∫ r : S × A → ℝ,
        regularizedReturn P ρ π₀ γ T (Function.curry r)
          (rsfPolicy P ρ γ T π₀ ΦStar (Function.curry r))
        ∂(goalRewardMeasure ρ)) -
       (∫ r : S × A → ℝ,
        regularizedReturn P ρ π₀ γ T (Function.curry r) π₀
        ∂(goalRewardMeasure ρ)))) atTop (nhds L)) ∧
    ((advantageKernel P ρ γ π₀ * l2RhoProjector ρ Φ * diagRhoInv ρ).trace / (2 * (1 - γ)) ≤ L) := by
  intro hd hK ΦStar L
  obtain ⟨Φ₀, _, _, _, hΦ₀, hP₀⟩ := exists_isL2RhoOrthonormal_basis hρ_pos hli
  have hbig_Φ := goalReward_expected_regularizedReturn_rsfPolicy_isBigO_of_linearIndependent
    hP hπ₀ hρ_prob hρ_pos hstat hγ₀ hγ₁ hli
  have hbig_Star := goalReward_expected_regularizedReturn_rsfPolicy_isBigO
    hP hπ₀ hρ_prob hρ_pos hstat hγ₀ hγ₁ (isL2RhoOrthonormal_optimalKernelFeatures hρ_pos hK hd)
  have h1γ : 0 < 2 * (1 - γ) := by linarith
  have hL_Φ := tendsto_scaled_expected_gain_of_isBigO γ
    (advantageKernel P ρ γ π₀ * l2RhoProjector ρ Φ * diagRhoInv ρ).trace hbig_Φ
  have hL_Star : Tendsto (fun T : ℝ ↦ T *
      ((∫ r : S × A → ℝ,
        regularizedReturn P ρ π₀ γ T (Function.curry r)
          (rsfPolicy P ρ γ T π₀ ΦStar (Function.curry r))
        ∂(goalRewardMeasure ρ)) -
       (∫ r : S × A → ℝ,
        regularizedReturn P ρ π₀ γ T (Function.curry r) π₀
        ∂(goalRewardMeasure ρ)))) atTop (nhds L) := by
    rw [show L = (ΦStarᵀ * advantageKernel P ρ γ π₀ * ΦStar).trace / (2 * (1 - γ)) by
      dsimp only [L, ΦStar]; rw [trace_optimalKernelFeatures_eq_sum hρ_pos hK hd]]
    exact tendsto_scaled_expected_gain_of_isBigO γ
      (ΦStarᵀ * advantageKernel P ρ γ π₀ * ΦStar).trace hbig_Star
  have hmax : (advantageKernel P ρ γ π₀ * l2RhoProjector ρ Φ * diagRhoInv ρ).trace / (2 * (1 - γ)) ≤
      L := by
    rw [← hP₀, trace_mul_l2RhoProjector_diagRhoInv hρ_pos hΦ₀]
    refine div_le_div_of_nonneg_right ?_ h1γ.le
    simpa only [show ∀ hd' : d ≤ Fintype.card (S × A),
        ∑ i : Fin d, kernelEigenvalues ρ hK (Fin.castLE hd' i) =
          ∑ i : Fin d, kernelEigenvalues ρ hK (Fin.castLE hd i) from fun _ ↦ rfl] using
      trace_orthonormal_quad_le_sum_kernelEigenvalues hρ_pos hK hΦ₀
  exact ⟨hL_Φ, hL_Star, hmax⟩

/-- **Corollary (`cor:optfeatures`), scattered reward model**: under finite third moment
`Integrable (fun w ↦ |w| ^ 3) pw`, the extra penalty `- (κ μ)² ϕ_cstᵀ A_{π₀} ϕ_cst` vanishes
on `optimalKernelFeatures` (`Φ*`), so `Φ*` simultaneously maximizes the leading
`(1 / (2 * T * (1 - γ)))` expected regularized return gain over all `d`-dimensional linearly
independent feature matrices `Φ`, attaining
`κ (μ² + σ²) (∑_{i < d} λ_i(diag(ρ)⁻¹ A_{π₀})) / (2 * (1 - γ))`. -/
theorem scatteredReward_optimalKernelFeatures_maximizes_expected_return_gain
    [MeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace S] [DiscreteMeasurableSpace A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {π₀ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) {ρ : S × A → ℝ} (hρ_prob : IsProbDist ρ)
    (hρ_pos : ∀ sa, 0 < ρ sa) (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (κ : ℝ≥0) {pw : Measure ℝ} [IsProbabilityMeasure pw]
    (hpw3 : Integrable (fun w : ℝ ↦ |w| ^ 3) pw) {d : ℕ} {Φ : Matrix (S × A) (Fin d) ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j)) :
    let hd : d ≤ Fintype.card (S × A) := (by
      have := hli.fintype_card_le_finrank
      rwa [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at this)
    let hK := isHermitian_advantageKernel P ρ γ π₀
    let ΦStar := optimalKernelFeatures ρ hK hd
    let a : ℝ := (κ : ℝ) * (weightMean pw ^ 2 + weightVar pw)
    let b : ℝ := ((κ : ℝ) * weightMean pw) ^ 2
    let L_Φ := (a * (advantageKernel P ρ γ π₀ * l2RhoProjector ρ Φ * diagRhoInv ρ).trace -
      b * (constFeatureProj ρ Φ ⬝ᵥ
        (advantageKernel P ρ γ π₀ *ᵥ constFeatureProj ρ Φ))) / (2 * (1 - γ))
    let L_Star := (a * ∑ i : Fin d, kernelEigenvalues ρ hK (Fin.castLE hd i)) / (2 * (1 - γ))
    (Tendsto (fun T : ℝ ↦ T *
      ((∫ r : S × A → ℝ,
        regularizedReturn P ρ π₀ γ T (Function.curry r)
          (rsfPolicy P ρ γ T π₀ Φ (Function.curry r))
        ∂(scatteredRewardMeasure ρ κ pw)) -
       (∫ r : S × A → ℝ,
        regularizedReturn P ρ π₀ γ T (Function.curry r) π₀
        ∂(scatteredRewardMeasure ρ κ pw)))) atTop (nhds L_Φ)) ∧
    (Tendsto (fun T : ℝ ↦ T *
      ((∫ r : S × A → ℝ,
        regularizedReturn P ρ π₀ γ T (Function.curry r)
          (rsfPolicy P ρ γ T π₀ ΦStar (Function.curry r))
        ∂(scatteredRewardMeasure ρ κ pw)) -
       (∫ r : S × A → ℝ,
        regularizedReturn P ρ π₀ γ T (Function.curry r) π₀
        ∂(scatteredRewardMeasure ρ κ pw)))) atTop (nhds L_Star)) ∧
    (L_Φ ≤ L_Star) := by
  intro hd hK ΦStar a b L_Φ L_Star
  obtain ⟨Φ₀, _, _, _, hΦ₀, hP₀⟩ := exists_isL2RhoOrthonormal_basis hρ_pos hli
  have hbig_Φ := scatteredReward_expected_regularizedReturn_rsfPolicy_isBigO_of_linearIndependent
    hP hπ₀ hρ_prob hρ_pos hstat hγ₀ hγ₁ κ hpw3 hli
  have hbig_Star := scatteredReward_expected_regularizedReturn_rsfPolicy_isBigO
    hP hπ₀ hρ_prob hρ_pos hstat hγ₀ hγ₁ κ hpw3
    (isL2RhoOrthonormal_optimalKernelFeatures hρ_pos hK hd)
  have h1γ : 0 < 2 * (1 - γ) := by linarith
  have hL_Φ := tendsto_scaled_expected_gain_of_isBigO γ
    (a * (advantageKernel P ρ γ π₀ * l2RhoProjector ρ Φ * diagRhoInv ρ).trace -
      b * (constFeatureProj ρ Φ ⬝ᵥ
        (advantageKernel P ρ γ π₀ *ᵥ constFeatureProj ρ Φ))) hbig_Φ
  have hL_Star : Tendsto (fun T : ℝ ↦ T *
      ((∫ r : S × A → ℝ,
        regularizedReturn P ρ π₀ γ T (Function.curry r)
          (rsfPolicy P ρ γ T π₀ ΦStar (Function.curry r))
        ∂(scatteredRewardMeasure ρ κ pw)) -
       (∫ r : S × A → ℝ,
        regularizedReturn P ρ π₀ γ T (Function.curry r) π₀
        ∂(scatteredRewardMeasure ρ κ pw)))) atTop (nhds L_Star) := by
    have hpsd := posSemidef_advantageKernel P hρ_prob.nonneg γ π₀
    have heq : a * (ΦStarᵀ * advantageKernel P ρ γ π₀ * ΦStar).trace -
        b * (constFeatureProj ρ ΦStar ⬝ᵥ
          (advantageKernel P ρ γ π₀ *ᵥ constFeatureProj ρ ΦStar)) =
        a * ∑ i : Fin d, kernelEigenvalues ρ hK (Fin.castLE hd i) :=
      scattered_objective_optimalKernelFeatures_eq hρ_pos hpsd
        (advantageKernel_mulVec_one hP ρ hγ₀ hγ₁ hπ₀) a b hd
    rw [show L_Star = (a * (ΦStarᵀ * advantageKernel P ρ γ π₀ * ΦStar).trace -
        b * (constFeatureProj ρ ΦStar ⬝ᵥ
          (advantageKernel P ρ γ π₀ *ᵥ constFeatureProj ρ ΦStar))) / (2 * (1 - γ)) by
      dsimp only [L_Star, ΦStar]; rw [heq]]
    exact tendsto_scaled_expected_gain_of_isBigO γ
      (a * (ΦStarᵀ * advantageKernel P ρ γ π₀ * ΦStar).trace -
        b * (constFeatureProj ρ ΦStar ⬝ᵥ
          (advantageKernel P ρ γ π₀ *ᵥ constFeatureProj ρ ΦStar))) hbig_Star
  have hconst_eq : constFeatureProj ρ Φ = constFeatureProj ρ Φ₀ := by
    rw [constFeatureProj_def, constFeatureProj_def, hP₀]
  have hmax : L_Φ ≤ L_Star := by
    dsimp only [L_Φ, L_Star]
    rw [← hP₀, trace_mul_l2RhoProjector_diagRhoInv hρ_pos hΦ₀, hconst_eq]
    refine div_le_div_of_nonneg_right ?_ h1γ.le
    have hpsd := posSemidef_advantageKernel P hρ_prob.nonneg γ π₀
    have ha : 0 ≤ a := mul_nonneg (NNReal.coe_nonneg κ)
      (add_nonneg (sq_nonneg _) (weightVar_nonneg pw))
    have hb : 0 ≤ b := sq_nonneg _
    simpa only [show ∀ hd' : d ≤ Fintype.card (S × A),
        ∑ i : Fin d, kernelEigenvalues ρ hK (Fin.castLE hd' i) =
          ∑ i : Fin d, kernelEigenvalues ρ hK (Fin.castLE hd i) from fun _ ↦ rfl] using
      scattered_objective_le_sum_kernelEigenvalues hρ_pos hpsd ha hb hΦ₀
  exact ⟨hL_Φ, hL_Star, hmax⟩

/-- **Corollary (`cor:optfeatures`), Rayleigh quotient optimality**: for every nonzero reward
`x : S × A → ℝ`, `(xᵀ A_{π₀} x) / ‖x‖²_{L²(ρ)} ≤ λ₀(diag(ρ)⁻¹ A_{π₀})`, and equality is
attained by `v sa = optimalKernelFeatures ρ hK hd sa 0`. -/
theorem rayleigh_optimalKernelFeatures_advantageKernel [Nonempty S] [Nonempty A]
    {P : S → A → S → ℝ} {ρ : S × A → ℝ} (hρ_pos : ∀ sa, 0 < ρ sa)
    (γ : ℝ) (π₀ : Matrix S A ℝ) :
    let hK := isHermitian_advantageKernel P ρ γ π₀
    let topEig := kernelEigenvalues ρ hK ⟨0, Fintype.card_pos⟩
    let v : S × A → ℝ := fun sa ↦ optimalKernelFeatures ρ hK Fintype.card_pos sa 0
    (∀ x : S × A → ℝ, x ≠ 0 →
      (x ⬝ᵥ (advantageKernel P ρ γ π₀ *ᵥ x)) / l2RhoNormSq ρ x ≤ topEig) ∧
      (v ≠ 0 ∧ l2RhoNormSq ρ v = 1 ∧
        (v ⬝ᵥ (advantageKernel P ρ γ π₀ *ᵥ v)) / l2RhoNormSq ρ v = topEig) := by
  intro hK topEig v
  refine ⟨fun x hx ↦ rayleigh_le_top_kernelEigenvalue hρ_pos hK hx, ?_⟩
  have horth := isL2RhoOrthonormal_optimalKernelFeatures hρ_pos hK Fintype.card_pos
  have hv_norm : l2RhoNormSq ρ v = 1 := by
    have h00 := (isL2RhoOrthonormal_iff_l2RhoInner ρ
      (optimalKernelFeatures ρ hK Fintype.card_pos)).mp horth 0 0
    rw [l2RhoNormSq_def]
    simpa [l2RhoInner_def, v, sq, mul_assoc] using h00
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    rw [h0, (l2RhoNormSq_eq_zero_iff hρ_pos).mpr rfl] at hv_norm
    norm_num at hv_norm
  have htr := trace_optimalKernelFeatures_eq_sum hρ_pos hK Fintype.card_pos
  rw [Matrix.trace, Fin.sum_univ_one, Fin.sum_univ_one] at htr
  refine ⟨hv_ne, hv_norm, ?_⟩
  rw [hv_norm, div_one]
  change (((optimalKernelFeatures ρ hK Fintype.card_pos)ᵀ * advantageKernel P ρ γ π₀ *
      optimalKernelFeatures ρ hK Fintype.card_pos) 0 0) = topEig at htr
  rw [← htr]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
    Finset.sum_mul, v]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- **Corollary (`cor:optfeatures`), sequential Rayleigh extremal directions**: for any
`k : Fin d`, on the `L²(ρ)`-orthogonal complement of the first `k` optimal kernel features
`Φ* = optimalKernelFeatures ρ hK hd`, the Rayleigh quotient `(xᵀ A_{π₀} x) / ‖x‖²_{L²(ρ)}` is at
most `λ_k(diag(ρ)⁻¹ A_{π₀})`, and this supremum is attained by column `k` of `Φ*`. -/
theorem rayleigh_kth_optimalKernelFeatures_advantageKernel
    {P : S → A → S → ℝ} {ρ : S × A → ℝ} (hρ_pos : ∀ sa, 0 < ρ sa)
    (γ : ℝ) (π₀ : Matrix S A ℝ) {d : ℕ} (hd : d ≤ Fintype.card (S × A)) (k : Fin d) :
    let hK := isHermitian_advantageKernel P ρ γ π₀
    let ΦStar := optimalKernelFeatures ρ hK hd
    let col : Fin d → (S × A → ℝ) := fun j sa ↦ ΦStar sa j
    let kthEig := kernelEigenvalues ρ hK (Fin.castLE hd k)
    (∀ x : S × A → ℝ, x ≠ 0 → (∀ j : Fin d, j < k → l2RhoInner ρ (col j) x = 0) →
      (x ⬝ᵥ (advantageKernel P ρ γ π₀ *ᵥ x)) / l2RhoNormSq ρ x ≤ kthEig) ∧
      (col k ≠ 0 ∧ l2RhoNormSq ρ (col k) = 1 ∧
        (∀ j : Fin d, j < k → l2RhoInner ρ (col j) (col k) = 0) ∧
        (col k ⬝ᵥ (advantageKernel P ρ γ π₀ *ᵥ col k)) / l2RhoNormSq ρ (col k) = kthEig) := by
  intro hK ΦStar col kthEig
  have : Nonempty S := ⟨(k.pos.trans_le hd |> Fintype.card_pos_iff.mp).some.1⟩
  have : Nonempty A := ⟨(k.pos.trans_le hd |> Fintype.card_pos_iff.mp).some.2⟩
  let N := Fintype.card (S × A)
  let ΦFull := optimalKernelFeatures ρ hK (le_rfl : N ≤ N)
  have horth_full := (isL2RhoOrthonormal_iff_l2RhoInner ρ ΦFull).mp
    (isL2RhoOrthonormal_optimalKernelFeatures hρ_pos hK le_rfl)
  have hcol_full : ∀ j : Fin d, col j = fun sa ↦ ΦFull sa (Fin.castLE hd j) := fun j ↦ by
    ext sa
    simp [col, ΦStar, ΦFull, optimalKernelFeatures_apply]
  have heig_full : ∀ m : Fin N,
      advantageKernel P ρ γ π₀ *ᵥ (fun sa ↦ ΦFull sa m) =
        kernelEigenvalues ρ hK m • (diagRho ρ *ᵥ fun sa ↦ ΦFull sa m) := fun m ↦ by
    have h1 := diagRhoInv_mul_optimalKernelFeatures_col hρ_pos hK le_rfl m
    rw [show Fin.castLE (le_rfl : N ≤ N) m = m from Fin.ext rfl] at h1
    calc advantageKernel P ρ γ π₀ *ᵥ (fun sa ↦ ΦFull sa m)
        = (diagRho ρ * diagRhoInv ρ * advantageKernel P ρ γ π₀) *ᵥ (fun sa ↦ ΦFull sa m) := by
            rw [diagRho_mul_diagRhoInv fun sa ↦ (hρ_pos sa).ne', Matrix.one_mul]
      _ = diagRho ρ *ᵥ ((diagRhoInv ρ * advantageKernel P ρ γ π₀) *ᵥ
            (fun sa ↦ ΦFull sa m)) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      _ = kernelEigenvalues ρ hK m • (diagRho ρ *ᵥ fun sa ↦ ΦFull sa m) := by
            rw [h1, Matrix.mulVec_smul]
  have hmax : ∀ x : S × A → ℝ, x ≠ 0 → (∀ j : Fin d, j < k → l2RhoInner ρ (col j) x = 0) →
      (x ⬝ᵥ (advantageKernel P ρ γ π₀ *ᵥ x)) / l2RhoNormSq ρ x ≤ kthEig := by
    intro x hx hperp
    have hnorm_pos : 0 < l2RhoNormSq ρ x := lt_of_le_of_ne
      (l2RhoNormSq_nonneg (fun sa ↦ (hρ_pos sa).le) x)
      (Ne.symm ((l2RhoNormSq_eq_zero_iff hρ_pos).not.mpr hx))
    have hbw : Orthonormal ℝ (fun m : Fin N ↦
        WithLp.toLp 2 (diagRhoSqrt ρ *ᵥ fun sa ↦ ΦFull sa m) :
        Fin N → EuclideanSpace ℝ (S × A)) := by
      rw [orthonormal_iff_ite]; intro m₁ m₂
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
        Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, diagRhoSqrt_transpose,
        Matrix.vecMul_vecMul, diagRhoSqrt_mul_diagRhoSqrt fun sa ↦ (hρ_pos sa).le,
        ← Matrix.dotProduct_mulVec, ← l2RhoInner_eq_dotProduct_diagRho_mulVec]
      exact horth_full m₁ m₂
    let b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (S × A)) := OrthonormalBasis.mk hbw
      (hbw.linearIndependent.span_eq_top_of_card_eq_finrank
        (by rw [finrank_euclideanSpace, Fintype.card_fin])).ge
    let y : EuclideanSpace ℝ (S × A) := WithLp.toLp 2 (diagRhoSqrt ρ *ᵥ x)
    have hy_repr : x = ∑ m : Fin N, inner ℝ (b m) y • (fun sa ↦ ΦFull sa m) := by
      have hsq : diagRhoSqrt ρ *ᵥ x =
          diagRhoSqrt ρ *ᵥ ∑ m : Fin N, inner ℝ (b m) y • (fun sa ↦ ΦFull sa m) := by
        calc diagRhoSqrt ρ *ᵥ x = WithLp.ofLp y := rfl
          _ = WithLp.ofLp (∑ m : Fin N, inner ℝ (b m) y • b m) := by
              rw [b.sum_repr' y]
          _ = ∑ m : Fin N, inner ℝ (b m) y • WithLp.ofLp (b m) := by
              ext sa; simp
          _ = ∑ m : Fin N, inner ℝ (b m) y • (diagRhoSqrt ρ *ᵥ fun sa ↦ ΦFull sa m) := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [OrthonormalBasis.coe_mk]
          _ = diagRhoSqrt ρ *ᵥ ∑ m : Fin N, inner ℝ (b m) y • (fun sa ↦ ΦFull sa m) := by
              ext sa; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
                smul_eq_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring
      have hinv := congrArg (fun v ↦ diagRhoInvSqrt ρ *ᵥ v) hsq
      simpa only [Matrix.mulVec_mulVec, diagRhoInvSqrt_mul_diagRhoSqrt hρ_pos,
        Matrix.one_mulVec] using hinv
    have hc_eq : ∀ m : Fin N, inner ℝ (b m) y = l2RhoInner ρ (fun sa ↦ ΦFull sa m) x := by
      intro m
      rw [OrthonormalBasis.coe_mk, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct_comm]
      change (diagRhoSqrt ρ *ᵥ fun sa ↦ ΦFull sa m) ⬝ᵥ (diagRhoSqrt ρ *ᵥ x) = _
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, diagRhoSqrt_transpose,
        Matrix.vecMul_vecMul, diagRhoSqrt_mul_diagRhoSqrt fun sa ↦ (hρ_pos sa).le,
        ← Matrix.dotProduct_mulVec, ← l2RhoInner_eq_dotProduct_diagRho_mulVec]
    have hcoeff_zero : ∀ m : Fin N, (m : ℕ) < (k : ℕ) → inner ℝ (b m) y = 0 := fun m hm ↦ by
      rw [hc_eq m]
      let j : Fin d := ⟨m.1, hm.trans k.isLt⟩
      have hj : j < k := Fin.mk_lt_mk.mpr hm
      simpa [hcol_full j, Fin.castLE] using hperp j hj
    have hnorm_sum : l2RhoNormSq ρ x = ∑ m : Fin N, (inner ℝ (b m) y) ^ 2 := by
      have hn : ‖y‖ ^ 2 = l2RhoNormSq ρ x := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        change (diagRhoSqrt ρ *ᵥ x) ⬝ᵥ (diagRhoSqrt ρ *ᵥ x) = _
        rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, diagRhoSqrt_transpose,
          Matrix.vecMul_vecMul, diagRhoSqrt_mul_diagRhoSqrt fun sa ↦ (hρ_pos sa).le,
          ← Matrix.dotProduct_mulVec, ← l2RhoInner_eq_dotProduct_diagRho_mulVec,
          l2RhoInner_def, l2RhoNormSq_def]
        refine Finset.sum_congr rfl fun sa _ ↦ by ring
      rw [← hn]
      have hb_sum := b.sum_sq_norm_inner_right y
      simp only [Real.norm_eq_abs, sq_abs] at hb_sum
      exact hb_sum.symm
    have hquad_sum : x ⬝ᵥ (advantageKernel P ρ γ π₀ *ᵥ x) =
        ∑ m : Fin N, kernelEigenvalues ρ hK m * (inner ℝ (b m) y) ^ 2 := by
      have hAx : advantageKernel P ρ γ π₀ *ᵥ x =
          ∑ m : Fin N, (inner ℝ (b m) y * kernelEigenvalues ρ hK m) •
            (diagRho ρ *ᵥ fun sa ↦ ΦFull sa m) := by
        nth_rw 1 [hy_repr]
        simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, heig_full, smul_smul]
      rw [hAx, dotProduct_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [dotProduct_smul, smul_eq_mul, ← l2RhoInner_eq_dotProduct_diagRho_mulVec,
        l2RhoInner_comm, ← hc_eq m]
      ring
    have hle_sum : x ⬝ᵥ (advantageKernel P ρ γ π₀ *ᵥ x) ≤ kthEig * l2RhoNormSq ρ x := by
      rw [hquad_sum, hnorm_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      by_cases hm : (m : ℕ) < (k : ℕ)
      · simp [hcoeff_zero m hm]
      · have hle_idx : Fin.castLE hd k ≤ m := Fin.mk_le_mk.mpr (Nat.le_of_not_lt hm)
        exact mul_le_mul_of_nonneg_right (kernelEigenvalues_antitone ρ hK hle_idx) (sq_nonneg _)
    exact (div_le_iff₀ hnorm_pos).mpr hle_sum
  have hk_norm : l2RhoNormSq ρ (col k) = 1 := by
    rw [hcol_full k, l2RhoNormSq_def]
    simpa [l2RhoInner_def, sq, mul_assoc] using horth_full (Fin.castLE hd k) (Fin.castLE hd k)
  have hk_ne : col k ≠ 0 := fun h0 ↦ by
    rw [h0, (l2RhoNormSq_eq_zero_iff hρ_pos).mpr rfl] at hk_norm
    norm_num at hk_norm
  have hk_perp : ∀ j : Fin d, j < k → l2RhoInner ρ (col j) (col k) = 0 := fun j hj ↦ by
    rw [hcol_full j, hcol_full k, horth_full]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.castLE_injective hd |>.ne hj.ne)
  have hk_quad : col k ⬝ᵥ (advantageKernel P ρ γ π₀ *ᵥ col k) = kthEig := by
    rw [hcol_full k, heig_full, dotProduct_smul, smul_eq_mul,
      ← l2RhoInner_eq_dotProduct_diagRho_mulVec, horth_full,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
  refine ⟨hmax, hk_ne, hk_norm, hk_perp, ?_⟩
  rw [hk_quad, hk_norm, div_one]

end CorollaryOptimalFeatures

section NonVacuityWitness

/-- **Joint non-vacuity witness**: on the finite two-state, two-action uniform ergodic MDP
`(unifP, unifPi, unifRho)` at `γ = 1/2` with feature `actionFeature`, and on the deterministic
non-reversible three-state ergodic MDP `(nonrevKernel, nonrevPolicy)`, ALL standing hypotheses of
`thm:featurereturn` and `cor:optfeatures` (transition kernel, stochastic policy, positive stationary
probability distribution, irreducibility, deterministic property, third-moment integrability of
`Measure.dirac 1`, and linear independence / `L²(ρ)`-orthonormality of features) hold
simultaneously, with positive advantage trace `1` on `actionFeature`. -/
theorem joint_nonvacuity_witness_uniform_and_nonrev :
    IsMDPTransitionKernel unifP ∧ IsStochasticMatrix unifPi ∧ IsProbDist unifRho ∧
      (∀ sa, 0 < unifRho sa) ∧ IsStationaryMeasure (stateActionTransition unifP unifPi) unifRho ∧
      IsL2RhoOrthonormal unifRho actionFeature ∧
      (actionFeatureᵀ * advantageKernel unifP unifRho (1 / 2 : ℝ) unifPi * actionFeature).trace =
        1 ∧
      Integrable (fun w : ℝ ↦ |w| ^ 3) (Measure.dirac (1 : ℝ)) ∧
      IsMDPTransitionKernel nonrevKernel ∧ IsDeterministicMDP nonrevKernel ∧
      IsStochasticMatrix nonrevPolicy ∧
      (stateActionTransition nonrevKernel nonrevPolicy).IsIrreducible :=
  ⟨isMDPTransitionKernel_unifP, isStochasticMatrix_unifPi, isProbDist_unifRho, unifRho_pos,
    by rw [← stationaryDist_unifP]; exact isStationaryMeasure_stationaryDist _ _ _,
    isL2RhoOrthonormal_actionFeature, trace_actionFeature_advantageKernel,
    integrable_dirac (by simp), isMDPTransitionKernel_nonrevKernel,
    isDeterministicMDP_nonrevKernel, isStochasticMatrix_nonrevPolicy,
    isIrreducible_nonrevTransition⟩

end NonVacuityWitness

end Papers.arxiv_2502_10790
