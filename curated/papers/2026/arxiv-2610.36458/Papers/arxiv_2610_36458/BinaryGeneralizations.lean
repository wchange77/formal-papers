module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renaud Gaucher, Ephraim Linder, Adam Smith,
   Jonathan Ullman, Lydia Zakynthinou, "A Simple Presentation of Robust Membership Inference
   Attacks", arXiv:2610.36458 (v1), https://arxiv.org/abs/2610.36458v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36458.BinaryGoodSet

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Generalizations to Beta--Bernoulli Priors (`arXiv:2610.36458v1`)

This module formalizes the two Beta--Bernoulli prior generalizations of robust binary membership
inference from Section `\label{sec:bin-generalizations}` of Gaucher, Linder, Smith, Ullman, and
Zakynthinou (`arXiv:2610.36458v1`), together with an intended-domain empirical-mean estimator
witnessing joint non-vacuity of the accuracy assumption, under standard Lean axioms.

## Main declarations

- **Prior standard deviation**: `binaryPriorSigma`, `binaryPriorSigma_pos`, `binaryPriorSigma_sq`,
  `binaryPriorSigma_sq_eq_variance`.
- **Accuracy approaching $1/2$ (`thm:binary-membership-large-alpha`)**: `binaryLargeAlphaGoodSet`,
  `measurableSet_binaryLargeAlphaGoodSet`, `binary_membership_large_alpha`.
- **Concentrated prior (`thm:binary-membership-concentrated-prior`)**: `binaryConcentratedGoodSet`,
  `measurableSet_binaryConcentratedGoodSet`, `binary_membership_concentrated_prior`.
- **Intended-domain non-vacuity**: `binaryEmpiricalMeanEstimator`,
  `isMarkovKernel_binaryEmpiricalMeanEstimator`, `binaryAccuracy_empiricalMean`.

## Source correspondence

From `arxiv-sub-2026-10-26.tex` (`arXiv:2610.36458v1`), Section
`\label{sec:bin-generalizations}`:

- Definition `\label{def:binary-setup-beta-prior}`: `betaPriorMeasure`, `binaryJointMeasure`, and
  `binaryAccuracy` (defined in `BinaryModel` for general $\kappa > 0$), instantiated on
  `binaryEmpiricalMeanEstimator` via `binaryAccuracy_empiricalMean`.
- Variance display $\sigma_\kappa^2 = \frac{1}{4(2\kappa+1)}$: `binaryPriorSigma`,
  `binaryPriorSigma_sq`, `binaryPriorSigma_sq_eq_variance`.
- `\label{thm:binary-membership-large-alpha}`: `binaryLargeAlphaGoodSet`,
  `binary_membership_large_alpha`.
- `\label{thm:binary-membership-concentrated-prior}`: `binaryConcentratedGoodSet`,
  `binary_membership_concentrated_prior`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36458

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace NNReal ENNReal Topology

/-! ### Prior standard deviation $\sigma_\kappa$ -/

section PriorSigma

/-- Prior coordinate standard deviation $\sigma_\kappa = \frac{1}{2\sqrt{2\kappa + 1}}$ of
$\mathrm{Beta}(\kappa, \kappa)$ (`sec:bin-generalizations`). -/
@[expose] noncomputable def binaryPriorSigma (κ : ℝ) : ℝ := 1 / (2 * √(2 * κ + 1))

/-- Unfolding formula for `binaryPriorSigma`. -/
lemma binaryPriorSigma_def (κ : ℝ) : binaryPriorSigma κ = 1 / (2 * √(2 * κ + 1)) := rfl

/-- Positivity of `binaryPriorSigma κ` for $\kappa \ge 0$. -/
lemma binaryPriorSigma_pos {κ : ℝ} (hκ : 0 ≤ κ) : 0 < binaryPriorSigma κ := by
  rw [binaryPriorSigma_def]
  exact div_pos one_pos (mul_pos two_pos (Real.sqrt_pos.mpr (by linarith)))

/-- Algebraic identity $\sigma_\kappa^2 = \frac{1}{4(2\kappa + 1)}$ for $\kappa \ge 0$. -/
lemma binaryPriorSigma_sq {κ : ℝ} (hκ : 0 ≤ κ) :
    (binaryPriorSigma κ) ^ 2 = 1 / (4 * (2 * κ + 1)) := by
  rw [binaryPriorSigma_def, div_pow, one_pow, mul_pow, Real.sq_sqrt (by linarith)]
  congr 1; ring

/-- For $\kappa > 0$, the variance of $\mathrm{Beta}(\kappa, \kappa)$ equals
`(binaryPriorSigma κ) ^ 2` (`sec:bin-generalizations`). -/
theorem binaryPriorSigma_sq_eq_variance {κ : ℝ} (hκ : 0 < κ) :
    Var[id; betaMeasure κ κ] = (binaryPriorSigma κ) ^ 2 := by
  rw [TauCeti.Probability.variance_id_betaMeasure hκ hκ, binaryPriorSigma_sq hκ.le]
  have h1 : 2 * κ + 1 ≠ 0 := by positivity
  field_simp [hκ.ne', h1]; ring

end PriorSigma

/-! ### Shared helpers for threshold tests, covariance tails, and Paley--Zygmund extraction -/

section SharedHelpers

private lemma memberTest_eq_one_iff (τ s : ℝ) : memberTest τ s = 1 ↔ τ ≤ s := by
  refine ⟨fun h ↦ ?_, memberTest_of_le⟩
  by_contra hlt; rw [memberTest_of_gt (not_le.mp hlt)] at h; norm_num at h

private lemma le_max_zero_iff_of_pos {τ s : ℝ} (hτ : 0 < τ) : τ ≤ max s 0 ↔ τ ≤ s := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.trans (le_max_left s 0)⟩
  rcases le_total s 0 with hs | hs
  · rw [max_eq_right hs] at h; exact absurd h (not_le.mpr hτ)
  · rwa [max_eq_left hs] at h

private lemma one_half_lt_log_one_div {β : ℝ} (hβ0 : 0 < β) (hβ_lt : β < 1 / 2) :
    1 / 2 < Real.log (1 / β) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact hlog2.trans_lt (Real.log_lt_log (by norm_num) ((lt_one_div (by norm_num) hβ0).mpr hβ_lt))

private lemma binary_false_positive_le {d : ℕ} (hd : 0 < d) {α β : ℝ} (hα0 : 0 < α)
    (hβ0 : 0 < β) (hβ_lt : β < 1 / 2) (p a : EuclideanSpace ℝ (Fin d))
    (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) :
    (bernoulliVecMeasure p).real
        {z | memberTest (binaryThreshold α d β) (score α p a (boolVec z)) = 1} ≤ β := by
  let τ := binaryThreshold α d β
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlog_pos : 0 < Real.log (1 / β) :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans (one_half_lt_log_one_div hβ0 hβ_lt)
  rw [show {z : Fin d → Bool | memberTest τ (score α p a (boolVec z)) = 1} =
      {z | τ ≤ score α p a (boolVec z)} by ext z; exact memberTest_eq_one_iff τ _]
  refine (binary_out_tail_le hd hα0 (binaryThreshold_nonneg hα0.le d β) hp a).trans_eq ?_
  have harg : -2 * τ ^ 2 / (α ^ 2 * d) = -Real.log (1 / β) := by
    dsimp only [τ]; rw [binaryThreshold_def, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [hα0.ne', hd_pos.ne']
  rw [harg, Real.exp_neg, one_div, Real.exp_log (inv_pos.mpr hβ0), inv_inv]

private lemma binaryJointMeasure_empCov_compl_le {n d : ℕ} (hn : 0 < n) (hnd : n ≤ d)
    (hd1024 : (1024 : ℝ) ≤ (d : ℝ) + 1) {κ : ℝ} (hκ : 0 < κ)
    (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel A] :
    (binaryJointMeasure n d κ A).real
        {q | ‖(empCov q.1.1 (fun i ↦ boolVec (q.1.2 i))).toEuclideanLin.toContinuousLinearMap‖ ≤
          binaryCovConst * d / n}ᶜ ≤ 1 / 512 := by
  let _ := isProbabilityMeasure_betaPriorMeasure d hκ
  let S₄ : Set (EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) :=
    {w | binaryCovConst * d / n <
      ‖(empCov w.1 (fun i ↦ boolVec (w.2 i))).toEuclideanLin.toContinuousLinearMap‖}
  have hS₄ : MeasurableSet S₄ :=
    measurableSet_lt (measurable_const (a := binaryCovConst * d / n))
      (measurable_empCov_boolVec_opNorm_fst n d)
  have hae_ev : ∀ᵐ p ∂betaPriorMeasure d κ,
      (binarySampleKernel n d p) (Prod.mk p ⁻¹' S₄) ≤ ENNReal.ofReal (2 * Real.exp (-d)) := by
    filter_upwards [ae_mem_Icc_betaPriorMeasure d hκ] with p hp
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (binary_empCov_opNorm_tail_le_const hn hnd p hp)
  have hpre : {q : (EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) ×
      EuclideanSpace ℝ (Fin d) |
        ‖(empCov q.1.1 (fun i ↦ boolVec (q.1.2 i))).toEuclideanLin.toContinuousLinearMap‖ ≤
          binaryCovConst * d / n}ᶜ = Prod.fst ⁻¹' S₄ := by
    ext q; simp only [S₄, Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, not_le]
  have henn :
      binaryJointMeasure n d κ A (Prod.fst ⁻¹' S₄) ≤ ENNReal.ofReal (2 * Real.exp (-d)) := by
    rw [← Measure.map_apply measurable_fst hS₄, ← Measure.fst,
      map_fst_binaryJointMeasure n d hκ A, Measure.compProd_apply hS₄]
    exact (lintegral_mono_ae hae_ev).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  have hreal : (binaryJointMeasure n d κ A).real (Prod.fst ⁻¹' S₄) ≤ 2 * Real.exp (-d) := by
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
    rwa [← measureReal_def, ENNReal.toReal_ofReal (by positivity)] at hto
  have hexp_d : (1024 : ℝ) ≤ Real.exp d := hd1024.trans (Real.add_one_le_exp d)
  rw [hpre]
  calc (binaryJointMeasure n d κ A).real (Prod.fst ⁻¹' S₄)
      ≤ 2 / Real.exp d := by rwa [Real.exp_neg, ← div_eq_mul_inv] at hreal
    _ ≤ 2 / 1024 := by gcongr
    _ = 1 / 512 := by norm_num

private lemma binaryJointMeasure_real_preimage_snd {n d : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel A]
    (S : Set (Fin n → (Fin d → Bool))) :
    (binaryJointMeasure n d κ A).real ((fun q ↦ q.1.2) ⁻¹' S) =
      (binaryMeanMarginal n d κ).real S := by
  rw [← map_fst_snd_binaryJointMeasure n d hκ A, measureReal_def, measureReal_def,
    Measure.map_apply measurable_fst.snd MeasurableSet.of_discrete]

private lemma compl_setOf_and5_subset {Ω : Type*} {P₁ P₂ P₃ P₄ P₅ : Ω → Prop} :
    {q | P₁ q ∧ P₂ q ∧ P₃ q ∧ P₄ q ∧ P₅ q}ᶜ ⊆
      {q | P₁ q}ᶜ ∪ {q | P₂ q}ᶜ ∪ ({q | P₁ q} ∩ {q | P₃ q}ᶜ) ∪
        {q | P₄ q}ᶜ ∪ {q | P₅ q}ᶜ := by
  intro q hq
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq] at hq ⊢
  tauto

private lemma compl_setOf_and6_subset {Ω : Type*} {P₁ P₂ P₃ P₄ P₅ P₆ : Ω → Prop} :
    {q | P₁ q ∧ P₂ q ∧ P₃ q ∧ P₄ q ∧ P₅ q ∧ P₆ q}ᶜ ⊆
      {q | P₁ q}ᶜ ∪ {q | P₂ q}ᶜ ∪ {q | P₃ q}ᶜ ∪
        ({q | P₁ q} ∩ {q | P₃ q} ∩ {q | P₄ q}ᶜ) ∪ {q | P₅ q}ᶜ ∪ {q | P₆ q}ᶜ := by
  intro q hq
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq] at hq ⊢
  tauto

private lemma binary_accepted_card_ge {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {α β C₀ m q : ℝ} (hα : 0 < α) (hC₀ : 0 < C₀) (hm : 0 < m) (hq : 0 < q)
    (hτ_pos : 0 < binaryThreshold α d β) (hτ_le : binaryThreshold α d β ≤ m / 2)
    (hq_le : q ≤ m ^ 2 / (4 * (C₀ * α ^ 2 * d ^ 2 / n)))
    {p a : EuclideanSpace ℝ (Fin d)} {x : Fin n → (Fin d → Bool)}
    (hB1 : ‖a - p‖ ≤ α * √d)
    (hB4 : ‖(empCov p (fun i ↦ boolVec (x i))).toEuclideanLin.toContinuousLinearMap‖ ≤ C₀ * d / n)
    (hscore : m ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, score α p a (boolVec (x i))) :
    max (1 : ℝ) (min (q * (n : ℝ)) (n : ℝ)) ≤
      ((Finset.univ.filter fun i : Fin n ↦
        memberTest (binaryThreshold α d β) (score α p a (boolVec (x i))) = 1).card : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let s : Fin n → ℝ := fun i ↦ max (score α p a (boolVec (x i))) 0
  have hmean_pos : m ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, s i :=
    hscore.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ le_max_left _ 0)
      (inv_nonneg.mpr hn_pos.le))
  have hM₂ : (n : ℝ)⁻¹ * ∑ i : Fin n, s i ^ 2 ≤ C₀ * α ^ 2 * d ^ 2 / n := by
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, s i ^ 2
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪a - p, boolVec (x i) - p⟫_ℝ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
            dsimp only [s]; rw [score_eq_inner_of_norm_le hB1]
            exact (pow_le_pow_left₀ (le_max_right _ _)
              (max_le (le_abs_self _) (abs_nonneg _)) 2).trans_eq (sq_abs _))
            (inv_nonneg.mpr hn_pos.le)
      _ ≤ ‖a - p‖ ^ 2 *
            ‖(empCov p (fun i ↦ boolVec (x i))).toEuclideanLin.toContinuousLinearMap‖ :=
          avg_inner_sq_le_norm_sq_mul_opNorm p (fun i ↦ boolVec (x i)) (a - p)
      _ ≤ (α * √d) ^ 2 * (C₀ * d / n) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hB1 2) hB4 (norm_nonneg _) (sq_nonneg _)
      _ = C₀ * α ^ 2 * d ^ 2 / n := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
  have hM₂_pos : 0 < C₀ * α ^ 2 * d ^ 2 / n :=
    div_pos (mul_pos (mul_pos hC₀ (sq_pos_of_pos hα)) (sq_pos_of_pos hd_pos)) hn_pos
  have hcard := card_ge_max_one_min_of_paleyZygmund hn s hm hτ_le hmean_pos hM₂ hM₂_pos hq hq_le
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ binaryThreshold α d β ≤ s i) =
      Finset.univ.filter fun i : Fin n ↦
        memberTest (binaryThreshold α d β) (score α p a (boolVec (x i))) = 1 := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, s]
    exact (le_max_zero_iff_of_pos hτ_pos).trans (memberTest_eq_one_iff _ _).symm
  rwa [hfilt] at hcard

end SharedHelpers

/-! ### Accuracy approaching $1/2$ (`thm:binary-membership-large-alpha`) -/

section LargeAlpha

/-- Good realization set for the large-error Beta--Bernoulli regime $\alpha \in [1/8, 1/2)$ with
$\kappa = (1 - 2\alpha) / 4$ (`thm:binary-membership-large-alpha`). -/
@[expose] noncomputable def binaryLargeAlphaGoodSet (n d : ℕ) (α C₀ : ℝ) :
    Set ((EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) × EuclideanSpace ℝ (Fin d)) :=
  let κ := (1 - 2 * α) / 4
  let δ := 1 - 2 * α
  let Mη := κ / (2 * (2 * κ + 1) * (2 * κ + n))
  let Mr := κ ^ 2 / (n * (2 * κ + 1) * (2 * κ + n))
  {q | ‖q.2 - q.1.1‖ ≤ α * √d ∧
    (1 - δ / 8) * (d * Mη) ≤ ‖q.1.1 - binaryPosteriorMean κ q.1.2‖ ^ 2 ∧
    ⟪q.2 - binaryPosteriorMean κ q.1.2, q.1.1 - binaryPosteriorMean κ q.1.2⟫_ℝ ≤
      8 * √((d : ℝ) / n) ∧
    ‖(empCov q.1.1 (fun i ↦ boolVec (q.1.2 i))).toEuclideanLin.toContinuousLinearMap‖ ≤
      C₀ * d / n ∧
    ‖sampleMean (fun i ↦ boolVec (q.1.2 i)) - binaryPosteriorMean κ q.1.2‖ ^ 2 ≤
      (1 + δ / 4) * (d * Mr)}

/-- Unfolding formula for `binaryLargeAlphaGoodSet`. -/
lemma binaryLargeAlphaGoodSet_def (n d : ℕ) (α C₀ : ℝ) :
    binaryLargeAlphaGoodSet n d α C₀ =
      let κ := (1 - 2 * α) / 4
      let δ := 1 - 2 * α
      let Mη := κ / (2 * (2 * κ + 1) * (2 * κ + n))
      let Mr := κ ^ 2 / (n * (2 * κ + 1) * (2 * κ + n))
      {q | ‖q.2 - q.1.1‖ ≤ α * √d ∧
        (1 - δ / 8) * (d * Mη) ≤ ‖q.1.1 - binaryPosteriorMean κ q.1.2‖ ^ 2 ∧
        ⟪q.2 - binaryPosteriorMean κ q.1.2, q.1.1 - binaryPosteriorMean κ q.1.2⟫_ℝ ≤
          8 * √((d : ℝ) / n) ∧
        ‖(empCov q.1.1 (fun i ↦ boolVec (q.1.2 i))).toEuclideanLin.toContinuousLinearMap‖ ≤
          C₀ * d / n ∧
        ‖sampleMean (fun i ↦ boolVec (q.1.2 i)) - binaryPosteriorMean κ q.1.2‖ ^ 2 ≤
          (1 + δ / 4) * (d * Mr)} := rfl

/-- Measurability of `binaryLargeAlphaGoodSet n d α C₀`. -/
lemma measurableSet_binaryLargeAlphaGoodSet (n d : ℕ) (α C₀ : ℝ) :
    MeasurableSet (binaryLargeAlphaGoodSet n d α C₀) := by
  let κ := (1 - 2 * α) / 4; let δ := 1 - 2 * α
  let Mη := κ / (2 * (2 * κ + 1) * (2 * κ + n))
  let Mr := κ ^ 2 / (n * (2 * κ + 1) * (2 * κ + n))
  have hm_pm : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) ×
      EuclideanSpace ℝ (Fin d) ↦ binaryPosteriorMean κ q.1.2) :=
    (measurable_binaryPosteriorMean κ).comp measurable_fst.snd
  have hm_res : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) ×
      EuclideanSpace ℝ (Fin d) ↦
        ‖sampleMean (fun i ↦ boolVec (q.1.2 i)) - binaryPosteriorMean κ q.1.2‖ ^ 2) :=
    (Measurable.of_discrete (f := fun x : Fin n → (Fin d → Bool) ↦
      ‖sampleMean (fun i ↦ boolVec (x i)) - binaryPosteriorMean κ x‖ ^ 2)).comp measurable_fst.snd
  rw [binaryLargeAlphaGoodSet_def]
  dsimp only
  rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_and, Set.ofPred_and]
  exact (measurableSet_le (measurable_snd.sub measurable_fst.fst).norm
      (measurable_const (a := α * √d))).inter
    ((measurableSet_le (measurable_const (a := (1 - δ / 8) * (d * Mη)))
      ((measurable_fst.fst.sub hm_pm).norm.pow_const 2)).inter
    ((measurableSet_le ((continuous_inner (𝕜 := ℝ)).measurable.comp
        ((measurable_snd.sub hm_pm).prodMk (measurable_fst.fst.sub hm_pm)))
      (measurable_const (a := 8 * √((d : ℝ) / n)))).inter
    ((measurableSet_le ((measurable_empCov_boolVec_opNorm_fst n d).comp measurable_fst)
      (measurable_const (a := C₀ * d / n))).inter
    (measurableSet_le hm_res (measurable_const (a := (1 + δ / 4) * (d * Mr)))))))

private lemma binaryLargeAlphaGoodSet_prob_ge {n d : ℕ} (hn : 0 < n) {α : ℝ}
    (hα_ge : 1 / 8 ≤ α) (hα_lt : α < 1 / 2) (hd_δ4 : 5000000 * (n : ℝ) ^ 2 ≤ d * (1 - 2 * α) ^ 4)
    (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel A]
    (hAcc : binaryAccuracy n d α ((1 - 2 * α) / 4) A) :
    (1 / 2 : ℝ) ≤ (binaryJointMeasure n d ((1 - 2 * α) / 4) A).real
      (binaryLargeAlphaGoodSet n d α binaryCovConst) := by
  let δ : ℝ := 1 - 2 * α; let κ : ℝ := (1 - 2 * α) / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hδ_le : δ ≤ 3 / 4 := by dsimp only [δ]; linarith
  have hδ1 : δ ≤ 1 := hδ_le.trans (by norm_num)
  have hκ : 0 < κ := by dsimp only [κ]; linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hδ4_3 : δ ^ 4 ≤ δ ^ 3 := by
    rw [pow_succ δ 3]; exact mul_le_of_le_one_right (pow_nonneg hδ_pos.le 3) hδ1
  have hδ3_2 : δ ^ 3 ≤ δ ^ 2 := by
    rw [pow_succ δ 2]; exact mul_le_of_le_one_right (sq_nonneg δ) hδ1
  have hd_ge : 5000000 * (n : ℝ) ≤ d := by
    calc 5000000 * (n : ℝ) ≤ 5000000 * (n : ℝ) ^ 2 := by nlinarith
      _ ≤ d * δ ^ 4 := hd_δ4
      _ ≤ d * 1 := mul_le_mul_of_nonneg_left
          (hδ4_3.trans (hδ3_2.trans (pow_le_one₀ hδ_pos.le hδ1))) (Nat.cast_nonneg d)
      _ = d := mul_one _
  have hd_pos : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) hd_ge
  have hnd : n ≤ d := by exact_mod_cast (by linarith : (n : ℝ) ≤ d)
  let _ := isProbabilityMeasure_binaryJointMeasure n d hκ A
  let Mη : ℝ := κ / (2 * (2 * κ + 1) * (2 * κ + n))
  let Mr : ℝ := κ ^ 2 / (n * (2 * κ + 1) * (2 * κ + n))
  have hMη_pos : 0 < Mη := by dsimp only [Mη]; positivity
  have hMr_pos : 0 < Mr := by dsimp only [Mr]; positivity
  let Ω := (EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) × EuclideanSpace ℝ (Fin d)
  let B₁ : Set Ω := {q | ‖q.2 - q.1.1‖ ≤ α * √d}
  let B₂ : Set Ω := {q | (1 - δ / 8) * (d * Mη) ≤ ‖q.1.1 - binaryPosteriorMean κ q.1.2‖ ^ 2}
  let B₃ : Set Ω := {q | ⟪q.2 - binaryPosteriorMean κ q.1.2,
      q.1.1 - binaryPosteriorMean κ q.1.2⟫_ℝ ≤ 8 * √((d : ℝ) / n)}
  let B₄ : Set Ω := {q |
    ‖(empCov q.1.1 (fun i ↦ boolVec (q.1.2 i))).toEuclideanLin.toContinuousLinearMap‖ ≤
      binaryCovConst * d / n}
  let B₅ : Set Ω := {q |
    ‖sampleMean (fun i ↦ boolVec (q.1.2 i)) - binaryPosteriorMean κ q.1.2‖ ^ 2 ≤
      (1 + δ / 4) * (d * Mr)}
  have hB₁_c : (binaryJointMeasure n d κ A).real B₁ᶜ ≤ 1 / 3 := by
    rw [probReal_compl_eq_one_sub (show MeasurableSet B₁ from
      measurableSet_le (measurable_snd.sub measurable_fst.fst).norm
        (measurable_const (a := α * √d)))]
    linarith [(binaryAccuracy_iff n d α κ A).mp hAcc]
  have hB₂_c : (binaryJointMeasure n d κ A).real B₂ᶜ ≤ 1 / 100 := by
    let t₂ : ℝ := (δ / 8) * (d * Mη); have ht₂ : 0 < t₂ := by dsimp only [t₂]; positivity
    have hsub₂ : B₂ᶜ ⊆ {q | t₂ ≤ |‖q.1.1 - binaryPosteriorMean κ q.1.2‖ ^ 2 - d * Mη|} := by
      intro q hq; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, B₂] at hq
      rw [Set.mem_ofPred_eq, abs_sub_comm]
      exact (by dsimp only [t₂]; linarith :
        t₂ ≤ d * Mη - ‖q.1.1 - binaryPosteriorMean κ q.1.2‖ ^ 2).trans (le_abs_self _)
    refine (measureReal_mono hsub₂ (measure_ne_top _ _)).trans
      ((binaryJointMeasure_real_norm_sq_sub_posteriorMean_dev_le hκ A ht₂).trans ?_)
    have h1 : 2 * κ + 1 ≤ 2 := by dsimp only [κ]; linarith
    have h2 : (2 * κ + n) / (2 * κ + n + 3) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hd_δ3 : (5000000 : ℝ) ≤ d * δ ^ 3 :=
      (by nlinarith : (5000000 : ℝ) ≤ 5000000 * (n : ℝ) ^ 2).trans
        (hd_δ4.trans (mul_le_mul_of_nonneg_left hδ4_3 hd_pos.le))
    calc d * (3 / (2 * κ + n + 3) * Mη) / t₂ ^ 2
        = 1536 * (2 * κ + 1) * ((2 * κ + n) / (2 * κ + n + 3)) / (d * δ ^ 3) := by
          dsimp only [t₂, Mη]; rw [← show 4 * κ = δ by dsimp only [κ, δ]; ring]
          have ⟨h2k1, h2kn, h2kn3⟩ : 2 * κ + 1 ≠ 0 ∧ 2 * κ + n ≠ 0 ∧ 2 * κ + n + 3 ≠ 0 :=
            ⟨by positivity, by positivity, by positivity⟩
          field_simp [hd_pos.ne', hκ.ne', h2k1, h2kn, h2kn3]; ring
      _ ≤ 1536 * 2 * 1 / 5000000 := div_le_div₀ (by norm_num)
          (by nlinarith [show 0 ≤ (2 * κ + n) / (2 * κ + n + 3) by positivity]) (by norm_num) hd_δ3
      _ ≤ 1 / 100 := by norm_num
  have hB₁₃_c : (binaryJointMeasure n d κ A).real (B₁ ∩ B₃ᶜ) ≤ 9 / 1024 := by
    let R : ℝ := (3 / 2 : ℝ) * √d; let t₃ : ℝ := 8 * √((d : ℝ) / n)
    have ht₃ : 0 < t₃ := by dsimp only [t₃]; positivity
    have hae : ∀ᵐ q ∂binaryJointMeasure n d κ A, q ∈ B₁ ∩ B₃ᶜ →
        q ∈ {q : Ω | ‖q.2 - binaryPosteriorMean κ q.1.2‖ ≤ R ∧
          t₃ < ⟪q.2 - binaryPosteriorMean κ q.1.2, q.1.1 - binaryPosteriorMean κ q.1.2⟫_ℝ} := by
      filter_upwards [ae_mem_Icc_binaryJointMeasure hκ A] with q hq ⟨hq1, hq3⟩
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, B₁, B₃] at hq1 hq3
      have hdiff : ‖q.1.1 - binaryPosteriorMean κ q.1.2‖ ≤ √d :=
        (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ((norm_sq_le_of_coord_abs_le
          fun j ↦ abs_sub_le_one_of_mem_Icc (hq j) (binaryPosteriorMean_mem_Icc hκ
            q.1.2 j)).trans_eq (by simp [Real.sq_sqrt (Nat.cast_nonneg d)]))
      have htri := (norm_sub_le_norm_sub_add_norm_sub q.2 q.1.1 (binaryPosteriorMean κ q.1.2)).trans
        (add_le_add hq1 hdiff)
      have hαd : α * √d ≤ (1 / 2 : ℝ) * √d :=
        mul_le_mul_of_nonneg_right hα_lt.le (Real.sqrt_nonneg _)
      exact ⟨by dsimp only [R]; linarith, hq3⟩
    refine ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae)).trans
      (binaryJointMeasure_real_inner_posterior_gt_le hκ A ht₃)).trans ?_
    rw [show R ^ 2 / (4 * (2 * κ + n + 1) * t₃ ^ 2) =
        (9 / 1024) * ((n : ℝ) / (2 * κ + n + 1)) by
      dsimp only [R, t₃]; rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d),
        Real.sq_sqrt (by positivity)]
      have h2kn1 : 2 * κ + n + 1 ≠ 0 := by positivity
      field_simp [hd_pos.ne', hn_pos.ne', h2kn1]; ring]
    exact mul_le_of_le_one_right (by norm_num) ((div_le_one (by positivity)).mpr (by linarith))
  have hB₄_c : (binaryJointMeasure n d κ A).real B₄ᶜ ≤ 1 / 512 :=
    binaryJointMeasure_empCov_compl_le hn hnd (by nlinarith) hκ A
  have hB₅_c : (binaryJointMeasure n d κ A).real B₅ᶜ ≤ 1 / 100 := by
    let t₅ : ℝ := (δ / 4) * (d * Mr); have ht₅ : 0 < t₅ := by dsimp only [t₅]; positivity
    let S₅ : Set (Fin n → (Fin d → Bool)) :=
      {x | t₅ ≤ |‖sampleMean (fun i ↦ boolVec (x i)) - binaryPosteriorMean κ x‖ ^ 2 - d * Mr|}
    have hsub₅ : B₅ᶜ ⊆ (fun q : Ω ↦ q.1.2) ⁻¹' S₅ := by
      intro q hq; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, B₅] at hq
      rw [Set.mem_preimage, Set.mem_ofPred_eq]
      exact (by dsimp only [t₅]; linarith :
        t₅ ≤ ‖sampleMean (fun i ↦ boolVec (q.1.2 i)) - binaryPosteriorMean κ q.1.2‖ ^ 2 -
          d * Mr).trans (le_abs_self _)
    have hd_δ2 : (5000000 : ℝ) ≤ d * δ ^ 2 :=
      (by nlinarith : (5000000 : ℝ) ≤ 5000000 * (n : ℝ) ^ 2).trans
        (hd_δ4.trans (mul_le_mul_of_nonneg_left (hδ4_3.trans hδ3_2) hd_pos.le))
    refine (measureReal_mono hsub₅ (measure_ne_top _ _)).trans
      ((binaryJointMeasure_real_preimage_snd hκ A S₅).le.trans
      ((binaryMeanMarginal_real_norm_sq_sampleMean_sub_posteriorMean_dev_le hn hκ ht₅).trans ?_))
    rw [show d * (56 * Mr ^ 2) / t₅ ^ 2 = 896 / (d * δ ^ 2) by
      dsimp only [t₅]; field_simp [hd_pos.ne', hδ_pos.ne', hMr_pos.ne']; ring]
    exact (div_le_div₀ (by norm_num) le_rfl (by norm_num) hd_δ2).trans (by norm_num)
  have hcomp_sub : (binaryLargeAlphaGoodSet n d α binaryCovConst)ᶜ ⊆
      B₁ᶜ ∪ B₂ᶜ ∪ (B₁ ∩ B₃ᶜ) ∪ B₄ᶜ ∪ B₅ᶜ := by
    rw [binaryLargeAlphaGoodSet_def]; exact compl_setOf_and5_subset
  have hcompl_le := (measureReal_mono hcomp_sub (measure_ne_top (binaryJointMeasure n d κ A)
    _)).trans ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
        le_rfl)) le_rfl))
  rw [probReal_compl_eq_one_sub (measurableSet_binaryLargeAlphaGoodSet n d α binaryCovConst)]
    at hcompl_le
  change (1 / 2 : ℝ) ≤ (binaryJointMeasure n d κ A).real
    (binaryLargeAlphaGoodSet n d α binaryCovConst)
  linarith

private lemma binaryLargeAlphaGoodSet_score_ge {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {α : ℝ}
    (hα_ge : 1 / 8 ≤ α) (hα_lt : α < 1 / 2)
    (hd_δ4 : 5000000 * (n : ℝ) ^ 2 ≤ d * (1 - 2 * α) ^ 4)
    {p a : EuclideanSpace ℝ (Fin d)} {x : Fin n → (Fin d → Bool)} {C₀ : ℝ}
    (hq : ((p, x), a) ∈ binaryLargeAlphaGoodSet n d α C₀) :
    (1 / 256) * (1 - 2 * α) ^ 2 * d / n ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, score α p a (boolVec (x i)) := by
  rw [binaryLargeAlphaGoodSet_def] at hq
  obtain ⟨hB1, hB2, hB3, _, hB5⟩ := hq
  let δ : ℝ := 1 - 2 * α; let κ : ℝ := (1 - 2 * α) / 4
  let Mη : ℝ := κ / (2 * (2 * κ + 1) * (2 * κ + n))
  let Mr : ℝ := κ ^ 2 / (n * (2 * κ + 1) * (2 * κ + n))
  let r := sampleMean (fun i ↦ boolVec (x i)) - binaryPosteriorMean κ x
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hδ_le : δ ≤ 3 / 4 := by dsimp only [δ]; linarith
  have hκ : 0 < κ := by dsimp only [κ]; linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hMη_pos : 0 < Mη := by dsimp only [Mη]; positivity
  have hMr_eq : Mr = Mη ^ 2 * (4 * (2 * κ + 1) * (2 * κ + n) / n) := by
    dsimp only [Mr, Mη]
    have ⟨h2k1, h2kn⟩ : 2 * κ + 1 ≠ 0 ∧ 2 * κ + n ≠ 0 := ⟨by positivity, by positivity⟩
    field_simp [hn_pos.ne', h2k1, h2kn]; ring
  have hratio : α ^ 2 * (4 * (2 * κ + 1) * (2 * κ + n) / n) ≤ (1 - δ / 2) ^ 2 := by
    have hrew : α ^ 2 * (4 * (2 * κ + 1) * (2 * κ + n) / n) =
        (1 - δ) ^ 2 * (1 + δ / 2) * (1 + δ / (2 * n)) := by
      dsimp only [δ, κ]; field_simp [hn_pos.ne']; ring
    have hstep1 : 1 + δ / (2 * n) ≤ 1 + δ / 2 := by
      linarith [div_le_div_of_nonneg_left hδ_pos.le (by norm_num : (0 : ℝ) < 2) (by linarith :
        (2 : ℝ) ≤ 2 * n)]
    have hstep2 : (1 - δ) * (1 + δ / 2) ≤ 1 - δ / 2 := by nlinarith [sq_nonneg δ]
    calc α ^ 2 * (4 * (2 * κ + 1) * (2 * κ + n) / n)
        = (1 - δ) ^ 2 * (1 + δ / 2) * (1 + δ / (2 * n)) := hrew
      _ ≤ (1 - δ) ^ 2 * (1 + δ / 2) * (1 + δ / 2) :=
          mul_le_mul_of_nonneg_left hstep1 (mul_nonneg (sq_nonneg _) (by positivity))
      _ = ((1 - δ) * (1 + δ / 2)) ^ 2 := by ring
      _ ≤ (1 - δ / 2) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) hstep2 2
  have hpoly : (1 + δ / 4) * (1 - δ / 2) ^ 2 ≤ (1 - 3 * δ / 8) ^ 2 := by
    nlinarith [sq_nonneg δ, mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr hδ_le)]
  have hprod_sq : (‖a - p‖ * ‖r‖) ^ 2 ≤ ((1 - 3 * δ / 8) * (d * Mη)) ^ 2 := by
    have hap_sq : ‖a - p‖ ^ 2 ≤ α ^ 2 * d :=
      (pow_le_pow_left₀ (norm_nonneg _) hB1 2).trans_eq
        (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)])
    calc (‖a - p‖ * ‖r‖) ^ 2 = ‖a - p‖ ^ 2 * ‖r‖ ^ 2 := mul_pow _ _ 2
      _ ≤ (α ^ 2 * d) * ((1 + δ / 4) * (d * Mr)) :=
          mul_le_mul hap_sq hB5 (sq_nonneg _) (by positivity)
      _ = (d * Mη) ^ 2 * ((1 + δ / 4) * (α ^ 2 * (4 * (2 * κ + 1) * (2 * κ + n) / n))) := by
          rw [hMr_eq]; ring
      _ ≤ (d * Mη) ^ 2 * ((1 + δ / 4) * (1 - δ / 2) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio (by positivity))
            (sq_nonneg _)
      _ ≤ (d * Mη) ^ 2 * (1 - 3 * δ / 8) ^ 2 := mul_le_mul_of_nonneg_left hpoly (sq_nonneg _)
      _ = ((1 - 3 * δ / 8) * (d * Mη)) ^ 2 := by ring
  have hprod_le : ‖a - p‖ * ‖r‖ ≤ (1 - 3 * δ / 8) * (d * Mη) :=
    (sq_le_sq₀ (by positivity) (mul_nonneg (by linarith) (by positivity))).mp hprod_sq
  have hinner_ge : -((1 - 3 * δ / 8) * (d * Mη)) ≤ ⟪a - p, r⟫_ℝ := by
    linarith [(abs_le.mp ((abs_real_inner_le_norm (a - p) r).trans hprod_le)).1]
  have hMη_lb : δ / (32 * n) ≤ Mη := by
    have hden_ub : 2 * (2 * κ + 1) * (2 * κ + n) ≤ 8 * n := by
      have h1 : 2 * κ + 1 ≤ 2 := by dsimp only [κ]; linarith
      have h2 : 2 * κ + n ≤ 2 * n := by dsimp only [κ]; linarith
      exact (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
        (by positivity) (by norm_num)).trans_eq (by ring)
    calc δ / (32 * n) = κ / (8 * n) := by dsimp only [κ, δ]; ring
      _ ≤ κ / (2 * (2 * κ + 1) * (2 * κ + n)) :=
          div_le_div_of_nonneg_left hκ.le (by positivity) hden_ub
  have hB3_ub : 8 * √((d : ℝ) / n) ≤ δ ^ 2 * d / (256 * n) := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h419 : 4194304 * (n : ℝ) ≤ d * δ ^ 4 :=
      (by nlinarith : 4194304 * (n : ℝ) ≤ 5000000 * (n : ℝ) ^ 2).trans hd_δ4
    have hmul := mul_le_mul_of_nonneg_right h419
      (by positivity : 0 ≤ (d : ℝ) / (65536 * (n : ℝ) ^ 2))
    exact (hmul.trans_eq' (by field_simp [hn_pos.ne']; ring)).trans_eq
      (by field_simp [hn_pos.ne']; ring)
  rw [binary_in_score_decomp (κ := κ) hn p a hB1 x]
  have hcomb2 : δ ^ 2 * d / (128 * n) ≤ (δ / 4) * (d * Mη) := by
    calc δ ^ 2 * d / (128 * n) = (δ / 4) * (d * (δ / (32 * n))) := by ring
      _ ≤ (δ / 4) * (d * Mη) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMη_lb hd_pos.le) (by positivity)
  have hB2' : (1 - δ / 8) * (d * Mη) ≤ ‖p - binaryPosteriorMean κ x‖ ^ 2 := hB2
  have hB3' : ⟪a - binaryPosteriorMean κ x, p - binaryPosteriorMean κ x⟫_ℝ ≤
      8 * √((d : ℝ) / n) := hB3
  have hlin1 : (1 - δ / 8) * (d * Mη) - (1 - 3 * δ / 8) * (d * Mη) = (δ / 4) * (d * Mη) := by ring
  have hlin2 : δ ^ 2 * d / (128 * n) - δ ^ 2 * d / (256 * n) = (1 / 256) * δ ^ 2 * d / n := by ring
  dsimp only [δ, κ, Mη, r] at hB2' hB3' hinner_ge hcomb2 hB3_ub hlin1 hlin2 ⊢
  linarith

/-- **Robust binary membership inference for error approaching $1/2$**
(`thm:binary-membership-large-alpha`): for universal constants $c, C > 0$, any $n > 0$,
$\alpha \in [1/8, 1/2)$, $\beta \in (0, 1/2)$, prior parameter $\kappa = (1 - 2\alpha) / 4$, and
$d \ge \frac{C}{(1 - 2\alpha)^4} n^2 \log(1/\beta)$, the threshold test $\phi_\beta$ has
false-positive rate at most $\beta$, `binaryLargeAlphaGoodSet` has probability at least $c$, and
every realization in `binaryLargeAlphaGoodSet` accepts at least
$\max(1, \min(c(1 - 2\alpha)^4 / \alpha^2, n))$ dataset members. -/
theorem binary_membership_large_alpha :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n d : ℕ), 0 < n → ∀ α : ℝ, 1 / 8 ≤ α → α < 1 / 2 →
        ∀ β : ℝ, 0 < β → β < 1 / 2 →
          C / (1 - 2 * α) ^ 4 * (n ^ 2 * Real.log (1 / β)) ≤ d →
          (∀ p a : EuclideanSpace ℝ (Fin d), (∀ j, p j ∈ Set.Icc (0 : ℝ) 1) →
            (bernoulliVecMeasure p).real
                {z | memberTest (binaryThreshold α d β) (score α p a (boolVec z)) = 1} ≤ β) ∧
          ∀ (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d)))
            [IsMarkovKernel A], binaryAccuracy n d α ((1 - 2 * α) / 4) A →
              c ≤ (binaryJointMeasure n d ((1 - 2 * α) / 4) A).real
                (binaryLargeAlphaGoodSet n d α binaryCovConst) ∧
              ∀ p x a, ((p, x), a) ∈ binaryLargeAlphaGoodSet n d α binaryCovConst →
                max (1 : ℝ) (min (c * (1 - 2 * α) ^ 4 / α ^ 2) (n : ℝ)) ≤
                  ((Finset.univ.filter fun i : Fin n ↦
                    memberTest (binaryThreshold α d β)
                      (score α p a (boolVec (x i))) = 1).card : ℝ) := by
  let c : ℝ := 1 / 4000000; let C : ℝ := 10000000
  refine ⟨c, C, by norm_num [c], by norm_num [C], ?_⟩
  intro n d hn α hα_ge hα_lt β hβ0 hβ_lt hCd
  let δ : ℝ := 1 - 2 * α
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hδ1 : δ ≤ 1 := by dsimp only [δ]; linarith
  have hα_pos : 0 < α := lt_of_lt_of_le (by norm_num) hα_ge
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_gt : 1 / 2 < Real.log (1 / β) := one_half_lt_log_one_div hβ0 hβ_lt
  have hlog_pos : 0 < Real.log (1 / β) := (by norm_num : (0 : ℝ) < 1 / 2).trans hlog_gt
  have hd_δ4 : 5000000 * (n : ℝ) ^ 2 ≤ d * δ ^ 4 := by
    have hmul := mul_le_mul_of_nonneg_right hCd (pow_nonneg hδ_pos.le 4)
    dsimp only [δ] at hmul ⊢
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ (pow_ne_zero 4 hδ_pos.ne')] at hmul
    exact (by dsimp only [C]; nlinarith [sq_nonneg (n : ℝ)] :
      5000000 * (n : ℝ) ^ 2 ≤ C * ((n : ℝ) ^ 2 * Real.log (1 / β))).trans hmul
  have hd_pos : (0 : ℝ) < d := by
    have h1 : (0 : ℝ) < 5000000 * (n : ℝ) ^ 2 := by positivity
    have h2 := hd_δ4.trans (mul_le_mul_of_nonneg_left (pow_le_one₀ hδ_pos.le hδ1)
      (Nat.cast_nonneg d))
    linarith
  have hd : 0 < d := Nat.cast_pos.mp hd_pos
  have hτ_pos : 0 < binaryThreshold α d β := by
    rw [binaryThreshold_def]; exact mul_pos hα_pos (Real.sqrt_pos.mpr (by positivity))
  refine ⟨fun p a hp ↦ binary_false_positive_le hd hα_pos hβ0 hβ_lt p a hp, fun A _ hAcc ↦ ?_⟩
  refine ⟨(by norm_num [c] : c ≤ 1 / 2).trans
    (binaryLargeAlphaGoodSet_prob_ge hn hα_ge hα_lt hd_δ4 A hAcc), fun p x a hq ↦ ?_⟩
  have hscore := binaryLargeAlphaGoodSet_score_ge hn hd hα_ge hα_lt hd_δ4 hq
  rw [binaryLargeAlphaGoodSet_def] at hq
  obtain ⟨hB1, _, _, hB4, _⟩ := hq
  let m : ℝ := (1 / 256) * δ ^ 2 * d / n
  have hm_pos : 0 < m := by dsimp only [m]; positivity
  have hτ_le : binaryThreshold α d β ≤ m / 2 := by
    refine (sq_le_sq₀ hτ_pos.le (by positivity)).mp ?_
    rw [binaryThreshold_def, mul_pow, Real.sq_sqrt (by positivity)]
    have h1 : α ^ 2 * ((d : ℝ) / 2 * Real.log (1 / β)) ≤ (1 / 8) * d * Real.log (1 / β) := by
      nlinarith [show α ^ 2 ≤ 1 / 4 by nlinarith, mul_nonneg hd_pos.le hlog_pos.le]
    have hdim : 32768 / δ ^ 4 * (n ^ 2 * Real.log (1 / β)) ≤ d :=
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num [C])
        (pow_nonneg hδ_pos.le 4)) (by positivity)).trans hCd
    have hscale := mul_le_mul_of_nonneg_left hdim
      (by positivity : 0 ≤ δ ^ 4 * (d : ℝ) / (262144 * (n : ℝ) ^ 2))
    exact h1.trans ((hscale.trans_eq' (by field_simp [hδ_pos.ne', hn_pos.ne']; ring)).trans_eq
      (by dsimp only [m]; field_simp [hn_pos.ne']; ring))
  let q : ℝ := c * δ ^ 4 / (α ^ 2 * n)
  have hq_le : q ≤ m ^ 2 / (4 * (binaryCovConst * α ^ 2 * d ^ 2 / n)) := by
    rw [show m ^ 2 / (4 * (binaryCovConst * α ^ 2 * d ^ 2 / n)) =
        (1 / 3145728) * δ ^ 4 / (α ^ 2 * n) by
      rw [binaryCovConst_def]; dsimp only [m]
      field_simp [hα_pos.ne', hd_pos.ne', hn_pos.ne']; ring]
    dsimp only [q, c]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hδ_pos.le 4)) (by positivity)
  have hcard := binary_accepted_card_ge hn hd hα_pos (by rw [binaryCovConst_def]; norm_num)
    hm_pos (by dsimp only [q, c]; positivity) hτ_pos hτ_le hq_le hB1 hB4 hscore
  rwa [show q * (n : ℝ) = c * (1 - 2 * α) ^ 4 / α ^ 2 by
    dsimp only [q, δ]; field_simp [hn_pos.ne']] at hcard

end LargeAlpha

/-! ### Concentrated Beta prior (`thm:binary-membership-concentrated-prior`) -/

section ConcentratedPrior

private noncomputable def halfVec (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)

private lemma halfVec_apply (d : ℕ) (j : Fin d) : halfVec d j = 1 / 2 := rfl

private lemma sampleMean_sub_eq_posterior_add_halfVec {n d : ℕ} (hn : 0 < n) {κ : ℝ}
    (hκ : 0 < κ) (p : EuclideanSpace ℝ (Fin d)) (x : Fin n → (Fin d → Bool)) :
    sampleMean (fun i ↦ boolVec (x i)) - p =
      -((2 * κ + n) / n) • (p - binaryPosteriorMean κ x) + (2 * κ / n) • (p - halfVec d) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hden : 2 * κ + n ≠ 0 := by positivity
  ext j
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    sampleMean_boolVec_apply, binaryPosteriorMean_apply, halfVec_apply]
  field_simp [hn_ne, hden]; ring

private lemma binary_in_score_decomp_concentrated {n d : ℕ} (hn : 0 < n) {α κ : ℝ}
    (hκ : 0 < κ) (p a : EuclideanSpace ℝ (Fin d)) (ha : ‖a - p‖ ≤ α * √d)
    (x : Fin n → (Fin d → Bool)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, score α p a (boolVec (x i)) =
      ((2 * κ + n) / n) * ‖p - binaryPosteriorMean κ x‖ ^ 2 -
        ((2 * κ + n) / n) * ⟪a - binaryPosteriorMean κ x, p - binaryPosteriorMean κ x⟫_ℝ +
        (2 * κ / n) * ⟪a - p, p - halfVec d⟫_ℝ := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have havg : (n : ℝ)⁻¹ • ∑ i : Fin n, (boolVec (x i) - p) =
      sampleMean (fun i ↦ boolVec (x i)) - p := by
    rw [Finset.sum_sub_distrib, smul_sub, ← sampleMean_def, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, show (n : ℕ) • p = (n : ℝ) • p from by ext j; simp, smul_smul,
      inv_mul_cancel₀ hn_ne, one_smul]
  let m := binaryPosteriorMean κ x
  have h1 : (n : ℝ)⁻¹ * ∑ i : Fin n, score α p a (boolVec (x i)) =
      ⟪a - p, sampleMean (fun i ↦ boolVec (x i)) - p⟫_ℝ := by
    simp_rw [score_eq_inner_of_norm_le ha, ← inner_sum, ← real_inner_smul_right, havg]
  rw [h1, sampleMean_sub_eq_posterior_add_halfVec hn hκ p x, inner_add_right,
    real_inner_smul_right, real_inner_smul_right,
    show ⟪a - p, p - m⟫_ℝ = ⟪a - m, p - m⟫_ℝ - ‖p - m‖ ^ 2 by
      rw [show a - p = (a - m) - (p - m) by abel, inner_sub_left, real_inner_self_eq_norm_sq]]
  dsimp only [m]
  ring

private lemma map_fst_fst_binaryJointMeasure (n d : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel A] :
    (binaryJointMeasure n d κ A).map (fun q ↦ q.1.1) = betaPriorMeasure d κ := by
  let _ := isProbabilityMeasure_betaPriorMeasure d hκ
  change (binaryJointMeasure n d κ A).map (Prod.fst ∘ Prod.fst) = betaPriorMeasure d κ
  rw [← Measure.map_map measurable_fst measurable_fst]
  change (binaryJointMeasure n d κ A).fst.fst = betaPriorMeasure d κ
  rw [map_fst_binaryJointMeasure n d hκ A, Measure.fst_compProd]

private lemma binaryJointMeasure_real_preimage_fst {n d : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel A]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) :
    (binaryJointMeasure n d κ A).real ((fun q ↦ q.1.1) ⁻¹' S) =
      (betaPriorMeasure d κ).real S := by
  rw [← map_fst_fst_binaryJointMeasure n d hκ A, measureReal_def, measureReal_def,
    Measure.map_apply measurable_fst.fst hS]

private lemma betaPriorMeasure_real_norm_sq_sub_halfVec_gt_le {d : ℕ} (hd : 0 < d)
    {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) :
    (betaPriorMeasure d κ).real
        {p | (1 + δ / 2) * (d * (binaryPriorSigma κ) ^ 2) < ‖p - halfVec d‖ ^ 2} ≤
      12 / (δ ^ 2 * d) := by
  let _ := isProbabilityMeasureBeta hκ hκ; let _ := isProbabilityMeasure_betaPriorMeasure d hκ
  let σ := binaryPriorSigma κ; have hσ : 0 < σ := binaryPriorSigma_pos hκ.le
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let g : ℝ → ℝ := fun t ↦ (t - 1 / 2) ^ 2
  have hg_meas : Measurable g :=
    (measurable_id.sub (measurable_const (a := (1 / 2 : ℝ)))).pow_const 2
  have hid_mean : ∫ t : ℝ, id t ∂betaMeasure κ κ = 1 / 2 := by
    change ∫ t : ℝ, t ∂betaMeasure κ κ = 1 / 2
    rw [TauCeti.Probability.integral_id_betaMeasure hκ hκ]; field_simp [hκ.ne']; ring
  have hg_int_eq : ∫ t : ℝ, g t ∂betaMeasure κ κ = σ ^ 2 := by
    have hvar := variance_eq_integral (X := (id : ℝ → ℝ)) (μ := betaMeasure κ κ)
      aestronglyMeasurable_id.aemeasurable
    rw [hid_mean] at hvar; exact hvar.symm.trans (binaryPriorSigma_sq_eq_variance hκ)
  have hg_sq_le : ∫ t : ℝ, (g t) ^ 2 ∂betaMeasure κ κ ≤ 3 * σ ^ 4 := by
    rw [show (fun t : ℝ ↦ (g t) ^ 2) = fun t ↦ (t - 1 / 2) ^ 4 by ext t; dsimp only [g]; ring,
      betaMeasure_symm_central_fourth_moment_eq hκ, show σ ^ 4 = (σ ^ 2) ^ 2 by ring,
      binaryPriorSigma_sq hκ.le]
    have h2k : 2 * κ + 1 ≠ 0 := by positivity
    calc 3 / (16 * (2 * κ + 1) * (2 * κ + 3))
        ≤ 3 / (16 * (2 * κ + 1) * (2 * κ + 1)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ = 3 * (1 / (4 * (2 * κ + 1))) ^ 2 := by field_simp [h2k]; ring
  let ν : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ betaMeasure κ κ
  let Z : Fin d → (Fin d → ℝ) → ℝ := fun j q ↦ g (q j)
  have hZ_indep : iIndepFun Z ν :=
    iIndepFun_pi (X := fun _ ↦ g) (μ := fun _ : Fin d ↦ betaMeasure κ κ)
      fun _ ↦ hg_meas.aemeasurable
  have hZ_mem (j : Fin d) : MemLp (Z j) 2 ν :=
    MemLp.of_bound (hg_meas.comp (measurable_pi_apply j)).aestronglyMeasurable 1 (by
      filter_upwards [(measurePreserving_eval (fun _ : Fin d ↦ betaMeasure κ κ)
        j).quasiMeasurePreserving.ae (TauCeti.Probability.ae_mem_Icc_betaMeasure κ κ)] with q hq
      have hq' : q j ∈ Set.Icc (0 : ℝ) 1 := by simpa using hq
      dsimp only [Z, g]; rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]
      exact abs_sub_le_one_of_mem_Icc hq' ⟨by norm_num, by norm_num⟩)
  have hZ_mean (j : Fin d) : ∫ q, Z j q ∂ν = σ ^ 2 := by
    dsimp only [Z]; rw [← integral_map (measurable_pi_apply j).aemeasurable
      hg_meas.aestronglyMeasurable,
      (measurePreserving_eval (fun _ : Fin d ↦ betaMeasure κ κ) j).map_eq, hg_int_eq]
  have hZ_sq (j : Fin d) : ∫ q, (Z j q) ^ 2 ∂ν ≤ 3 * σ ^ 4 := by
    change ∫ q, (g ^ 2) (q j) ∂ν ≤ 3 * σ ^ 4
    rw [← integral_map (measurable_pi_apply j).aemeasurable
      (hg_meas.pow_const 2).aestronglyMeasurable,
      (measurePreserving_eval (fun _ : Fin d ↦ betaMeasure κ κ) j).map_eq]
    exact hg_sq_le
  let X : EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ ‖p - halfVec d‖ ^ 2
  have hX_meas : Measurable X :=
    (measurable_id.sub (measurable_const (a := halfVec d))).norm.pow_const 2
  have hX_comp : X ∘ WithLp.toLp 2 = ∑ j : Fin d, Z j := by
    ext q; simp [X, Z, g, halfVec_apply, EuclideanSpace.norm_sq_eq, PiLp.sub_apply,
      Real.norm_eq_abs]
  have hX_mem : MemLp X 2 (betaPriorMeasure d κ) :=
    memLp_norm_sq_sub_of_ae_coord_le_one measurable_id (measurable_const (a := halfVec d)) (by
      filter_upwards [ae_mem_Icc_betaPriorMeasure d hκ] with p hp j
      exact abs_sub_le_one_of_mem_Icc (hp j) ⟨by norm_num [halfVec_apply],
        by norm_num [halfVec_apply]⟩)
  have hX_mean : ∫ p, X p ∂betaPriorMeasure d κ = d * σ ^ 2 := by
    rw [betaPriorMeasure_def, integral_map (WithLp.measurable_toLp 2 _).aemeasurable
      hX_meas.aestronglyMeasurable]
    change ∫ q, (X ∘ WithLp.toLp 2) q ∂ν = d * σ ^ 2
    rw [hX_comp]; simp only [Finset.sum_apply]
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hZ_mem j).integrable one_le_two,
      Finset.sum_congr rfl fun j _ ↦ hZ_mean j]; simp
  have hX_var : Var[X; betaPriorMeasure d κ] ≤ d * (3 * σ ^ 4) := by
    rw [betaPriorMeasure_def, variance_map hX_meas.aemeasurable
      (WithLp.measurable_toLp 2 _).aemeasurable, hX_comp]
    exact variance_sum_le_of_integral_sq_le hZ_indep hZ_mem hZ_sq
  let t₅ : ℝ := (δ / 2) * (d * σ ^ 2); have ht₅ : 0 < t₅ := by dsimp only [t₅]; positivity
  have hsub : {p | (1 + δ / 2) * (d * σ ^ 2) < X p} ⊆ {p | t₅ ≤ |X p - d * σ ^ 2|} := by
    intro p hp; rw [Set.mem_ofPred_eq] at hp ⊢
    exact (by dsimp only [t₅]; linarith : t₅ ≤ X p - d * σ ^ 2).trans (le_abs_self _)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((real_abs_sub_integral_ge_le_of_var_le hX_mem hX_mean hX_var ht₅).trans_eq ?_)
  dsimp only [t₅]; field_simp [hd_pos.ne', hδ.ne', hσ.ne']; ring

/-- Good realization set for the concentrated Beta--Bernoulli regime $\kappa \ge 1$ and
$0 < \alpha < \sigma_\kappa$ (`thm:binary-membership-concentrated-prior`). -/
@[expose] noncomputable def binaryConcentratedGoodSet (n d : ℕ) (α κ C₀ : ℝ) :
    Set ((EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) × EuclideanSpace ℝ (Fin d)) :=
  let σ := binaryPriorSigma κ
  let δ := 1 - α / σ
  let Mη := κ / (2 * (2 * κ + 1) * (2 * κ + n))
  {q | ‖q.2 - q.1.1‖ ≤ α * √d ∧
    (1 - δ / 4) * (d * Mη) ≤ ‖q.1.1 - binaryPosteriorMean κ q.1.2‖ ^ 2 ∧
    ‖q.1.1 - binaryPosteriorMean κ q.1.2‖ ^ 2 ≤ 4 * d * σ ^ 2 ∧
    ((2 * κ + n) / n) * ⟪q.2 - binaryPosteriorMean κ q.1.2,
      q.1.1 - binaryPosteriorMean κ q.1.2⟫_ℝ ≤ 8 * √((d : ℝ) / n) ∧
    ‖(empCov q.1.1 (fun i ↦ boolVec (q.1.2 i))).toEuclideanLin.toContinuousLinearMap‖ ≤
      C₀ * d / n ∧
    ‖q.1.1 - WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ))‖ ^ 2 ≤ (1 + δ / 2) * (d * σ ^ 2)}

/-- Unfolding formula for `binaryConcentratedGoodSet`. -/
lemma binaryConcentratedGoodSet_def (n d : ℕ) (α κ C₀ : ℝ) :
    binaryConcentratedGoodSet n d α κ C₀ =
      let σ := binaryPriorSigma κ
      let δ := 1 - α / σ
      let Mη := κ / (2 * (2 * κ + 1) * (2 * κ + n))
      {q | ‖q.2 - q.1.1‖ ≤ α * √d ∧
        (1 - δ / 4) * (d * Mη) ≤ ‖q.1.1 - binaryPosteriorMean κ q.1.2‖ ^ 2 ∧
        ‖q.1.1 - binaryPosteriorMean κ q.1.2‖ ^ 2 ≤ 4 * d * σ ^ 2 ∧
        ((2 * κ + n) / n) * ⟪q.2 - binaryPosteriorMean κ q.1.2,
          q.1.1 - binaryPosteriorMean κ q.1.2⟫_ℝ ≤ 8 * √((d : ℝ) / n) ∧
        ‖(empCov q.1.1 (fun i ↦ boolVec (q.1.2 i))).toEuclideanLin.toContinuousLinearMap‖ ≤
          C₀ * d / n ∧
        ‖q.1.1 - WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ))‖ ^ 2 ≤
          (1 + δ / 2) * (d * σ ^ 2)} := rfl

/-- Measurability of `binaryConcentratedGoodSet n d α κ C₀`. -/
lemma measurableSet_binaryConcentratedGoodSet (n d : ℕ) (α κ C₀ : ℝ) :
    MeasurableSet (binaryConcentratedGoodSet n d α κ C₀) := by
  let σ := binaryPriorSigma κ; let δ := 1 - α / σ
  let Mη := κ / (2 * (2 * κ + 1) * (2 * κ + n))
  have hm_pm : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) ×
      EuclideanSpace ℝ (Fin d) ↦ binaryPosteriorMean κ q.1.2) :=
    (measurable_binaryPosteriorMean κ).comp measurable_fst.snd
  have hm_eta : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) ×
      EuclideanSpace ℝ (Fin d) ↦ ‖q.1.1 - binaryPosteriorMean κ q.1.2‖ ^ 2) :=
    (measurable_fst.fst.sub hm_pm).norm.pow_const 2
  have hm_in : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) ×
      EuclideanSpace ℝ (Fin d) ↦ ((2 * κ + n) / n) *
        ⟪q.2 - binaryPosteriorMean κ q.1.2, q.1.1 - binaryPosteriorMean κ q.1.2⟫_ℝ) :=
    (measurable_const (a := (2 * κ + n) / (n : ℝ))).mul
      ((continuous_inner (𝕜 := ℝ)).measurable.comp
        ((measurable_snd.sub hm_pm).prodMk (measurable_fst.fst.sub hm_pm)))
  have hm_p5 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) ×
      EuclideanSpace ℝ (Fin d) ↦ ‖q.1.1 - halfVec d‖ ^ 2) :=
    (measurable_fst.fst.sub (measurable_const (a := halfVec d))).norm.pow_const 2
  rw [binaryConcentratedGoodSet_def]
  dsimp only
  rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_and, Set.ofPred_and, Set.ofPred_and]
  exact (measurableSet_le (measurable_snd.sub measurable_fst.fst).norm
      (measurable_const (a := α * √d))).inter
    ((measurableSet_le (measurable_const (a := (1 - δ / 4) * (d * Mη))) hm_eta).inter
    ((measurableSet_le hm_eta (measurable_const (a := 4 * d * σ ^ 2))).inter
    ((measurableSet_le hm_in (measurable_const (a := 8 * √((d : ℝ) / n)))).inter
    ((measurableSet_le ((measurable_empCov_boolVec_opNorm_fst n d).comp measurable_fst)
      (measurable_const (a := C₀ * d / n))).inter
    (measurableSet_le hm_p5 (measurable_const (a := (1 + δ / 2) * (d * σ ^ 2))))))))

private lemma binaryConcentratedGoodSet_prob_ge {n d : ℕ} (hn : 0 < n) {κ α : ℝ}
    (hκ1 : 1 ≤ κ) (hα0 : 0 < α) (hα_lt : α < binaryPriorSigma κ)
    (hd_δ2 : 1000000 * (n : ℝ) ≤ d * (1 - α / binaryPriorSigma κ) ^ 2)
    (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel A]
    (hAcc : binaryAccuracy n d α κ A) :
    (1 / 2 : ℝ) ≤ (binaryJointMeasure n d κ A).real
      (binaryConcentratedGoodSet n d α κ binaryCovConst) := by
  let σ := binaryPriorSigma κ; let δ := 1 - α / σ
  have hκ : 0 < κ := lt_of_lt_of_le one_pos hκ1
  have hσ_pos : 0 < σ := binaryPriorSigma_pos hκ.le
  have ht_pos : 0 < α / σ := div_pos hα0 hσ_pos
  have hδ_pos : 0 < δ := sub_pos.mpr ((div_lt_one hσ_pos).mpr hα_lt)
  have hδ2_le1 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ_pos.le (by dsimp only [δ]; linarith)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd_ge_Cn : 1000000 * (n : ℝ) ≤ d :=
    hd_δ2.trans ((mul_le_mul_of_nonneg_left hδ2_le1 (Nat.cast_nonneg d)).trans_eq (mul_one _))
  have hd_pos : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) hd_ge_Cn
  have hd : 0 < d := Nat.cast_pos.mp hd_pos
  have hnd : n ≤ d := by exact_mod_cast (by linarith : (n : ℝ) ≤ d)
  let _ := isProbabilityMeasure_binaryJointMeasure n d hκ A
  let Mη : ℝ := κ / (2 * (2 * κ + 1) * (2 * κ + n))
  have hMη_pos : 0 < Mη := by dsimp only [Mη]; positivity
  have hMη_le_σ : Mη ≤ σ ^ 2 := by
    have hMη_eq : Mη = (2 * κ / (2 * κ + n)) * σ ^ 2 := by
      dsimp only [Mη, σ]; rw [binaryPriorSigma_sq hκ.le]
      have ⟨h2k1, h2kn⟩ : 2 * κ + 1 ≠ 0 ∧ 2 * κ + n ≠ 0 := ⟨by positivity, by positivity⟩
      field_simp [h2k1, h2kn]; ring
    rw [hMη_eq]
    exact mul_le_of_le_one_left (sq_nonneg σ) ((div_le_one (by positivity)).mpr (by linarith))
  let Ω := (EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) × EuclideanSpace ℝ (Fin d)
  let B₁ : Set Ω := {q | ‖q.2 - q.1.1‖ ≤ α * √d}
  let B₂l : Set Ω := {q | (1 - δ / 4) * (d * Mη) ≤ ‖q.1.1 - binaryPosteriorMean κ q.1.2‖ ^ 2}
  let B₂u : Set Ω := {q | ‖q.1.1 - binaryPosteriorMean κ q.1.2‖ ^ 2 ≤ 4 * d * σ ^ 2}
  let B₃ : Set Ω := {q | ((2 * κ + n) / n) *
      ⟪q.2 - binaryPosteriorMean κ q.1.2, q.1.1 - binaryPosteriorMean κ q.1.2⟫_ℝ ≤
      8 * √((d : ℝ) / n)}
  let B₄ : Set Ω := {q |
    ‖(empCov q.1.1 (fun i ↦ boolVec (q.1.2 i))).toEuclideanLin.toContinuousLinearMap‖ ≤
      binaryCovConst * d / n}
  let B₅ : Set Ω := {q | ‖q.1.1 - halfVec d‖ ^ 2 ≤ (1 + δ / 2) * (d * σ ^ 2)}
  have hrat1 : (2 * κ + 1) / κ ≤ 3 := (div_le_iff₀ hκ).mpr (by linarith)
  have hrat2 : (2 * κ + n) / (2 * κ + n + 3) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hB₁_c : (binaryJointMeasure n d κ A).real B₁ᶜ ≤ 1 / 3 := by
    rw [probReal_compl_eq_one_sub (show MeasurableSet B₁ from
      measurableSet_le (measurable_snd.sub measurable_fst.fst).norm
        (measurable_const (a := α * √d)))]
    linarith [(binaryAccuracy_iff n d α κ A).mp hAcc]
  have hB₂l_c : (binaryJointMeasure n d κ A).real B₂lᶜ ≤ 1 / 100 := by
    let t₂ : ℝ := (δ / 4) * (d * Mη); have ht₂ : 0 < t₂ := by dsimp only [t₂]; positivity
    have hsub : B₂lᶜ ⊆ {q | t₂ ≤ |‖q.1.1 - binaryPosteriorMean κ q.1.2‖ ^ 2 - d * Mη|} := by
      intro q hq; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, B₂l] at hq
      rw [Set.mem_ofPred_eq, abs_sub_comm]
      exact (by dsimp only [t₂]; linarith :
        t₂ ≤ d * Mη - ‖q.1.1 - binaryPosteriorMean κ q.1.2‖ ^ 2).trans (le_abs_self _)
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((binaryJointMeasure_real_norm_sq_sub_posteriorMean_dev_le hκ A ht₂).trans ?_)
    calc d * (3 / (2 * κ + n + 3) * Mη) / t₂ ^ 2
        = 96 * ((2 * κ + 1) / κ) * ((2 * κ + n) / (2 * κ + n + 3)) / (d * δ ^ 2) := by
          dsimp only [t₂, Mη]
          have ⟨h2k1, h2kn, h2kn3⟩ : 2 * κ + 1 ≠ 0 ∧ 2 * κ + n ≠ 0 ∧ 2 * κ + n + 3 ≠ 0 :=
            ⟨by positivity, by positivity, by positivity⟩
          field_simp [hd_pos.ne', hδ_pos.ne', hκ.ne', h2k1, h2kn, h2kn3]; ring
      _ ≤ 96 * 3 * 1 / 1000000 := div_le_div₀ (by norm_num)
          (by nlinarith [show 0 ≤ (2 * κ + n) / (2 * κ + n + 3) by positivity])
          (by norm_num) (by linarith)
      _ ≤ 1 / 100 := by norm_num
  have hB₂u_c : (binaryJointMeasure n d κ A).real B₂uᶜ ≤ 1 / 100 := by
    let tu : ℝ := 3 * (d * Mη); have htu : 0 < tu := by dsimp only [tu]; positivity
    have hsub : B₂uᶜ ⊆ {q | tu ≤ |‖q.1.1 - binaryPosteriorMean κ q.1.2‖ ^ 2 - d * Mη|} := by
      intro q hq; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, B₂u] at hq
      rw [Set.mem_ofPred_eq]
      have hdM := mul_le_mul_of_nonneg_left hMη_le_σ hd_pos.le
      exact (by dsimp only [tu]; linarith :
        tu ≤ ‖q.1.1 - binaryPosteriorMean κ q.1.2‖ ^ 2 - d * Mη).trans (le_abs_self _)
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((binaryJointMeasure_real_norm_sq_sub_posteriorMean_dev_le hκ A htu).trans ?_)
    calc d * (3 / (2 * κ + n + 3) * Mη) / tu ^ 2
        = (2 / 3) * ((2 * κ + 1) / κ) * ((2 * κ + n) / (2 * κ + n + 3)) / d := by
          dsimp only [tu, Mη]
          have ⟨h2k1, h2kn, h2kn3⟩ : 2 * κ + 1 ≠ 0 ∧ 2 * κ + n ≠ 0 ∧ 2 * κ + n + 3 ≠ 0 :=
            ⟨by positivity, by positivity, by positivity⟩
          field_simp [hd_pos.ne', hκ.ne', h2k1, h2kn, h2kn3]
      _ ≤ (2 / 3) * 3 * 1 / 1000000 := div_le_div₀ (by norm_num)
          (by nlinarith [show 0 ≤ (2 * κ + n) / (2 * κ + n + 3) by positivity])
          (by norm_num) (by linarith)
      _ ≤ 1 / 100 := by norm_num
  have hB₁₂₃_c : (binaryJointMeasure n d κ A).real (B₁ ∩ B₂u ∩ B₃ᶜ) ≤ 9 / 1024 := by
    let R : ℝ := 3 * σ * √d; let t' : ℝ := (n / (2 * κ + n)) * (8 * √((d : ℝ) / n))
    have ht' : 0 < t' := by dsimp only [t']; positivity
    have hsub : B₁ ∩ B₂u ∩ B₃ᶜ ⊆ {q : Ω | ‖q.2 - binaryPosteriorMean κ q.1.2‖ ≤ R ∧
        t' < ⟪q.2 - binaryPosteriorMean κ q.1.2, q.1.1 - binaryPosteriorMean κ q.1.2⟫_ℝ} := by
      rintro q ⟨⟨hq1, hq2u⟩, hq3⟩
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, B₁, B₂u, B₃] at hq1 hq2u hq3
      have hη_le : ‖q.1.1 - binaryPosteriorMean κ q.1.2‖ ≤ 2 * σ * √d :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hq2u.trans_eq (by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring))
      have htri := (norm_sub_le_norm_sub_add_norm_sub q.2 q.1.1 (binaryPosteriorMean κ q.1.2)).trans
        (add_le_add hq1 hη_le)
      have hα_le_σ : α * √d ≤ σ * √d := mul_le_mul_of_nonneg_right hα_lt.le (Real.sqrt_nonneg _)
      have ht'_lt : t' < ⟪q.2 - binaryPosteriorMean κ q.1.2,
          q.1.1 - binaryPosteriorMean κ q.1.2⟫_ℝ := by
        have hmul := mul_lt_mul_of_pos_left hq3 (by positivity : 0 < (n : ℝ) / (2 * κ + n))
        have h2kn : 2 * κ + n ≠ 0 := by positivity
        exact hmul.trans_eq (by field_simp [hn_pos.ne', h2kn])
      exact ⟨by dsimp only [R]; linarith, ht'_lt⟩
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((binaryJointMeasure_real_inner_posterior_gt_le hκ A ht').trans ?_)
    have hnum_le : (2 * κ + n) ^ 2 ≤ n * (2 * κ + 1) * (2 * κ + n + 1) := by
      calc (2 * κ + n) ^ 2 = (2 * κ + n) * (2 * κ + n) := sq _
        _ ≤ (n * (2 * κ + 1)) * (2 * κ + n + 1) :=
            mul_le_mul (by nlinarith) (by linarith) (by positivity) (by positivity)
        _ = n * (2 * κ + 1) * (2 * κ + n + 1) := by ring
    rw [show R ^ 2 / (4 * (2 * κ + n + 1) * t' ^ 2) =
        (9 / 1024) * ((2 * κ + n) ^ 2 / (n * (2 * κ + 1) * (2 * κ + n + 1))) by
      dsimp only [R, t', σ]; rw [mul_pow, mul_pow, mul_pow, mul_pow, binaryPriorSigma_sq hκ.le,
        Real.sq_sqrt (Nat.cast_nonneg d), Real.sq_sqrt (by positivity)]
      have ⟨h2k1, h2kn, h2kn1⟩ : 2 * κ + 1 ≠ 0 ∧ 2 * κ + n ≠ 0 ∧ 2 * κ + n + 1 ≠ 0 :=
        ⟨by positivity, by positivity, by positivity⟩
      field_simp [hd_pos.ne', hn_pos.ne', h2k1, h2kn, h2kn1]; ring]
    exact mul_le_of_le_one_right (by norm_num) ((div_le_one (by positivity)).mpr hnum_le)
  have hB₄_c : (binaryJointMeasure n d κ A).real B₄ᶜ ≤ 1 / 512 :=
    binaryJointMeasure_empCov_compl_le hn hnd (by nlinarith) hκ A
  have hB₅_c : (binaryJointMeasure n d κ A).real B₅ᶜ ≤ 1 / 100 := by
    let S₅ : Set (EuclideanSpace ℝ (Fin d)) :=
      {p | (1 + δ / 2) * (d * σ ^ 2) < ‖p - halfVec d‖ ^ 2}
    have hS₅ : MeasurableSet S₅ :=
      measurableSet_lt (measurable_const (a := (1 + δ / 2) * (d * σ ^ 2)))
        ((measurable_id.sub (measurable_const (a := halfVec d))).norm.pow_const 2)
    have hpre : B₅ᶜ = (fun q : Ω ↦ q.1.1) ⁻¹' S₅ := by
      ext q; simp only [B₅, S₅, Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, not_le]
    rw [hpre, binaryJointMeasure_real_preimage_fst hκ A hS₅]
    exact (betaPriorMeasure_real_norm_sq_sub_halfVec_gt_le hd hκ hδ_pos).trans
      ((div_le_div₀ (by norm_num) le_rfl (by norm_num) (by linarith : (1000000 : ℝ) ≤ δ ^ 2 *
        d)).trans (by norm_num))
  have hcomp_sub : (binaryConcentratedGoodSet n d α κ binaryCovConst)ᶜ ⊆
      B₁ᶜ ∪ B₂lᶜ ∪ B₂uᶜ ∪ (B₁ ∩ B₂u ∩ B₃ᶜ) ∪ B₄ᶜ ∪ B₅ᶜ := by
    rw [binaryConcentratedGoodSet_def]; exact compl_setOf_and6_subset
  have hcompl_le := (measureReal_mono hcomp_sub (measure_ne_top (binaryJointMeasure n d κ A)
    _)).trans ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
        (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl))
  rw [probReal_compl_eq_one_sub
    (measurableSet_binaryConcentratedGoodSet n d α κ binaryCovConst)] at hcompl_le
  linarith

private lemma binaryConcentratedGoodSet_score_ge {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {κ α C₀ : ℝ}
    (hκ1 : 1 ≤ κ) (hα0 : 0 < α) (hα_lt : α < binaryPriorSigma κ)
    (hd_δ2 : 1000000 * (n : ℝ) ≤ d * (1 - α / binaryPriorSigma κ) ^ 2)
    {p a : EuclideanSpace ℝ (Fin d)} {x : Fin n → (Fin d → Bool)}
    (hq : ((p, x), a) ∈ binaryConcentratedGoodSet n d α κ C₀) :
    (1 / 24) * (1 - α / binaryPriorSigma κ) * d / n ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, score α p a (boolVec (x i)) := by
  rw [binaryConcentratedGoodSet_def] at hq
  obtain ⟨hB1, hB2l, _, hB3, _, hB5⟩ := hq
  let σ := binaryPriorSigma κ; let δ := 1 - α / σ
  have hκ : 0 < κ := lt_of_lt_of_le one_pos hκ1
  have hσ_pos : 0 < σ := binaryPriorSigma_pos hκ.le
  have hδ_pos : 0 < δ := sub_pos.mpr ((div_lt_one hσ_pos).mpr hα_lt)
  have hδ_le1 : δ ≤ 1 := by dsimp only [δ]; linarith [div_pos hα0 hσ_pos]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hB5' : ‖p - halfVec d‖ ^ 2 ≤ (1 + δ / 2) * (d * σ ^ 2) := hB5
  have hα_eq : α = (1 - δ) * σ := by dsimp only [δ]; field_simp [hσ_pos.ne']; ring
  have hpoly : (1 - δ) ^ 2 * (1 + δ / 2) ≤ (1 - 3 * δ / 4) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg δ) (by linarith : 0 ≤ 9 - 8 * δ)]
  have hprod_sq : (‖a - p‖ * ‖p - halfVec d‖) ^ 2 ≤ ((1 - 3 * δ / 4) * (d * σ ^ 2)) ^ 2 := by
    have hap_sq : ‖a - p‖ ^ 2 ≤ (1 - δ) ^ 2 * (d * σ ^ 2) :=
      (pow_le_pow_left₀ (norm_nonneg _) hB1 2).trans_eq
        (by rw [hα_eq, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring)
    calc (‖a - p‖ * ‖p - halfVec d‖) ^ 2 = ‖a - p‖ ^ 2 * ‖p - halfVec d‖ ^ 2 := mul_pow _ _ 2
      _ ≤ ((1 - δ) ^ 2 * (d * σ ^ 2)) * ((1 + δ / 2) * (d * σ ^ 2)) :=
          mul_le_mul hap_sq hB5' (sq_nonneg _) (by positivity)
      _ = (d * σ ^ 2) ^ 2 * ((1 - δ) ^ 2 * (1 + δ / 2)) := by ring
      _ ≤ (d * σ ^ 2) ^ 2 * (1 - 3 * δ / 4) ^ 2 := mul_le_mul_of_nonneg_left hpoly (sq_nonneg _)
      _ = ((1 - 3 * δ / 4) * (d * σ ^ 2)) ^ 2 := by ring
  have hprod_le : ‖a - p‖ * ‖p - halfVec d‖ ≤ (1 - 3 * δ / 4) * (d * σ ^ 2) :=
    (sq_le_sq₀ (by positivity) (mul_nonneg (by linarith) (by positivity))).mp hprod_sq
  have hinner_ge : -((1 - 3 * δ / 4) * ((2 * κ / n) * (d * σ ^ 2))) ≤
      (2 * κ / n) * ⟪a - p, p - halfVec d⟫_ℝ := by
    have h1 : -((1 - 3 * δ / 4) * (d * σ ^ 2)) ≤ ⟪a - p, p - halfVec d⟫_ℝ := by
      linarith [(abs_le.mp ((abs_real_inner_le_norm (a - p) (p - halfVec d)).trans hprod_le)).1]
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * κ / (n : ℝ))]
  have hterm1 : (1 - δ / 4) * ((2 * κ / n) * (d * σ ^ 2)) ≤
      ((2 * κ + n) / n) * ‖p - binaryPosteriorMean κ x‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hB2l (by positivity : 0 ≤ (2 * κ + n) / (n : ℝ))
    refine hmul.trans_eq' ?_
    dsimp only [σ]; rw [binaryPriorSigma_sq hκ.le]
    have ⟨h2k1, h2kn⟩ : 2 * κ + 1 ≠ 0 ∧ 2 * κ + n ≠ 0 := ⟨by positivity, by positivity⟩
    field_simp [hn_pos.ne', h2k1, h2kn]; ring
  have hκ_σ : (1 / 12 : ℝ) * δ * d / n ≤ (δ / 2) * ((2 * κ / n) * (d * σ ^ 2)) := by
    dsimp only [σ]; rw [binaryPriorSigma_sq hκ.le]
    have hrat : (1 / 3 : ℝ) ≤ κ / (2 * κ + 1) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    calc (1 / 12 : ℝ) * δ * d / n = (δ * d / (4 * n)) * (1 / 3) := by ring
      _ ≤ (δ * d / (4 * n)) * (κ / (2 * κ + 1)) :=
          mul_le_mul_of_nonneg_left hrat (by positivity)
      _ = (δ / 2) * ((2 * κ / n) * (d * (1 / (4 * (2 * κ + 1))))) := by
          have h2k1 : 2 * κ + 1 ≠ 0 := by positivity
          field_simp [hn_pos.ne', h2k1]
  have hB3_ub : 8 * √((d : ℝ) / n) ≤ (1 / 24) * δ * d / n := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h36 : 36864 * (n : ℝ) ≤ d * δ ^ 2 := (by linarith : 36864 * (n : ℝ) ≤ 1000000 * n).trans
      hd_δ2
    have hmul := mul_le_mul_of_nonneg_right h36
      (by positivity : 0 ≤ (d : ℝ) / (576 * (n : ℝ) ^ 2))
    exact (hmul.trans_eq' (by field_simp [hn_pos.ne']; ring)).trans_eq
      (by field_simp [hn_pos.ne']; ring)
  rw [binary_in_score_decomp_concentrated hn hκ p a hB1 x]
  have hB3' : ((2 * κ + n) / n) *
      ⟪a - binaryPosteriorMean κ x, p - binaryPosteriorMean κ x⟫_ℝ ≤ 8 * √((d : ℝ) / n) := hB3
  have hlin1 : (1 - δ / 4) * ((2 * κ / n) * (d * σ ^ 2)) -
      (1 - 3 * δ / 4) * ((2 * κ / n) * (d * σ ^ 2)) =
      (δ / 2) * ((2 * κ / n) * (d * σ ^ 2)) := by ring
  have hlin2 : (1 / 12 : ℝ) * δ * d / n - (1 / 24) * δ * d / n = (1 / 24) * δ * d / n := by ring
  dsimp only [σ, δ] at hB3' hterm1 hinner_ge hκ_σ hB3_ub hlin1 hlin2 ⊢
  linarith

/-- **Robust binary membership inference with a concentrated Beta prior**
(`thm:binary-membership-concentrated-prior`): for universal constants $c, C > 0$, any $n > 0$,
$\kappa \ge 1$, $0 < \alpha < \sigma_\kappa$, $\beta \in (0, 1/2)$, $t = \alpha / \sigma_\kappa$,
and $d \ge \frac{C}{(1 - t)^2}(n + \alpha^2 n^2 \log(1/\beta))$, the threshold test $\phi_\beta$
has false-positive rate at most $\beta$, `binaryConcentratedGoodSet` has probability at least $c$,
and every realization in `binaryConcentratedGoodSet` accepts at least
$\max(1, \min(c(1 - t)^2 / \alpha^2, n))$ dataset members. -/
theorem binary_membership_concentrated_prior :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n d : ℕ), 0 < n → ∀ κ : ℝ, 1 ≤ κ →
        ∀ α : ℝ, 0 < α → α < binaryPriorSigma κ →
          ∀ β : ℝ, 0 < β → β < 1 / 2 →
            let t := α / binaryPriorSigma κ
            C / (1 - t) ^ 2 * (n + α ^ 2 * n ^ 2 * Real.log (1 / β)) ≤ d →
            (∀ p a : EuclideanSpace ℝ (Fin d), (∀ j, p j ∈ Set.Icc (0 : ℝ) 1) →
              (bernoulliVecMeasure p).real
                  {z | memberTest (binaryThreshold α d β) (score α p a (boolVec z)) = 1} ≤ β) ∧
            ∀ (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d)))
              [IsMarkovKernel A], binaryAccuracy n d α κ A →
                c ≤ (binaryJointMeasure n d κ A).real
                  (binaryConcentratedGoodSet n d α κ binaryCovConst) ∧
                ∀ p x a, ((p, x), a) ∈ binaryConcentratedGoodSet n d α κ binaryCovConst →
                  max (1 : ℝ) (min (c * (1 - t) ^ 2 / α ^ 2) (n : ℝ)) ≤
                    ((Finset.univ.filter fun i : Fin n ↦
                      memberTest (binaryThreshold α d β)
                        (score α p a (boolVec (x i))) = 1).card : ℝ) := by
  let c : ℝ := 1 / 30000; let C : ℝ := 1000000
  refine ⟨c, C, by norm_num [c], by norm_num [C], ?_⟩
  intro n d hn κ hκ1 α hα0 hα_lt β hβ0 hβ_lt t hCd
  let δ := 1 - t
  have hκ : 0 < κ := lt_of_lt_of_le one_pos hκ1
  have hσ_pos : 0 < binaryPriorSigma κ := binaryPriorSigma_pos hκ.le
  have ht_pos : 0 < t := div_pos hα0 hσ_pos
  have hδ_pos : 0 < δ := sub_pos.mpr ((div_lt_one hσ_pos).mpr hα_lt)
  have hδ2_le1 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ_pos.le (by dsimp only [δ]; linarith)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_pos : 0 < Real.log (1 / β) :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans (one_half_lt_log_one_div hβ0 hβ_lt)
  have hd_δ2 : 1000000 * (n : ℝ) ≤ d * δ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hCd (sq_nonneg δ)
    dsimp only [δ] at hmul ⊢
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ (pow_ne_zero 2 hδ_pos.ne')] at hmul
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (by norm_num [C])).trans hmul
  have hd_pos : (0 : ℝ) < d := by
    have h1 : (0 : ℝ) < 1000000 * (n : ℝ) := by positivity
    have h2 := hd_δ2.trans (mul_le_mul_of_nonneg_left hδ2_le1 (Nat.cast_nonneg d))
    linarith
  have hd : 0 < d := Nat.cast_pos.mp hd_pos
  have hτ_pos : 0 < binaryThreshold α d β := by
    rw [binaryThreshold_def]; exact mul_pos hα0 (Real.sqrt_pos.mpr (by positivity))
  refine ⟨fun p a hp ↦ binary_false_positive_le hd hα0 hβ0 hβ_lt p a hp, fun A _ hAcc ↦ ?_⟩
  refine ⟨(by norm_num [c] : c ≤ 1 / 2).trans
    (binaryConcentratedGoodSet_prob_ge hn hκ1 hα0 hα_lt hd_δ2 A hAcc), fun p x a hq ↦ ?_⟩
  have hscore := binaryConcentratedGoodSet_score_ge hn hd hκ1 hα0 hα_lt hd_δ2 hq
  rw [binaryConcentratedGoodSet_def] at hq
  obtain ⟨hB1, _, _, _, hB4, _⟩ := hq
  let m : ℝ := (1 / 24) * δ * d / n
  have hm_pos : 0 < m := by dsimp only [m]; positivity
  have hτ_le : binaryThreshold α d β ≤ m / 2 := by
    refine (sq_le_sq₀ hτ_pos.le (by positivity)).mp ?_
    rw [binaryThreshold_def, mul_pow, Real.sq_sqrt (by positivity)]
    have hdim : 1152 / δ ^ 2 * (α ^ 2 * n ^ 2 * Real.log (1 / β)) ≤ d :=
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num [C]) (sq_nonneg δ))
        (by positivity)).trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hn_pos.le)
          (div_nonneg (by norm_num [C]) (sq_nonneg δ))).trans hCd)
    have hscale := mul_le_mul_of_nonneg_left hdim
      (by positivity : 0 ≤ δ ^ 2 * (d : ℝ) / (2304 * (n : ℝ) ^ 2))
    exact (hscale.trans_eq' (by field_simp [hδ_pos.ne', hn_pos.ne']; ring)).trans_eq
      (by dsimp only [m]; field_simp [hn_pos.ne']; ring)
  let q : ℝ := c * δ ^ 2 / (α ^ 2 * n)
  have hq_le : q ≤ m ^ 2 / (4 * (binaryCovConst * α ^ 2 * d ^ 2 / n)) := by
    rw [show m ^ 2 / (4 * (binaryCovConst * α ^ 2 * d ^ 2 / n)) =
        (1 / 27648) * δ ^ 2 / (α ^ 2 * n) by
      rw [binaryCovConst_def]; dsimp only [m]
      field_simp [hα0.ne', hd_pos.ne', hn_pos.ne']; ring]
    dsimp only [q, c]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg δ)) (by positivity)
  have hcard := binary_accepted_card_ge hn hd hα0 (by rw [binaryCovConst_def]; norm_num)
    hm_pos (by dsimp only [q, c]; positivity) hτ_pos hτ_le hq_le hB1 hB4 hscore
  rwa [show q * (n : ℝ) = c * (1 - t) ^ 2 / α ^ 2 by
    dsimp only [q, δ]; field_simp [hn_pos.ne']] at hcard

end ConcentratedPrior

/-! ### Intended-domain non-vacuity via the empirical mean estimator -/

section EmpiricalMeanNonVacuity

/-- Deterministic empirical-mean estimator $x \mapsto \frac{1}{n}\sum_{i=1}^n x_i$ on binary
datasets (`def:binary-setup-beta-prior`). -/
@[expose] noncomputable def binaryEmpiricalMeanEstimator (n d : ℕ) :
    Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d)) :=
  Kernel.deterministic (fun x ↦ sampleMean fun i ↦ boolVec (x i)) Measurable.of_discrete

/-- Unfolding formula for `binaryEmpiricalMeanEstimator`. -/
lemma binaryEmpiricalMeanEstimator_def (n d : ℕ) :
    binaryEmpiricalMeanEstimator n d =
      Kernel.deterministic (fun x ↦ sampleMean fun i ↦ boolVec (x i)) Measurable.of_discrete := rfl

/-- Pointwise evaluation of `binaryEmpiricalMeanEstimator`. -/
@[simp, grind =] lemma binaryEmpiricalMeanEstimator_apply (n d : ℕ)
    (x : Fin n → (Fin d → Bool)) :
    binaryEmpiricalMeanEstimator n d x = Measure.dirac (sampleMean fun i ↦ boolVec (x i)) :=
  Kernel.deterministic_apply Measurable.of_discrete x

/-- `binaryEmpiricalMeanEstimator n d` is a Markov kernel. -/
instance isMarkovKernel_binaryEmpiricalMeanEstimator (n d : ℕ) :
    IsMarkovKernel (binaryEmpiricalMeanEstimator n d) := by
  rw [binaryEmpiricalMeanEstimator_def]; infer_instance

private lemma integral_sampleMean_sub_sq_le {n d : ℕ} (hn : 0 < n)
    {p : EuclideanSpace ℝ (Fin d)} (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (j : Fin d) :
    ∫ x, (sampleMean (fun i ↦ boolVec (x i)) j - p j) ^ 2 ∂binarySampleKernel n d p ≤
      1 / (4 * n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let ν₀ : Fin d → Measure Bool :=
    fun k ↦ bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (p k))
  let μ : Measure (Fin d → Bool) := bernoulliVecMeasure p
  let ν : Measure (Fin n → (Fin d → Bool)) := Measure.pi fun _ : Fin n ↦ μ
  change ∫ x, (sampleMean (fun i ↦ boolVec (x i)) j - p j) ^ 2 ∂ν ≤ 1 / (4 * n)
  let g₀ : Bool → ℝ := fun b ↦ (if b = true then 1 else 0) - p j
  let h₁ : (Fin d → Bool) → ℝ := fun z ↦ g₀ (z j)
  let Y : Fin n → (Fin n → (Fin d → Bool)) → ℝ := fun i x ↦ h₁ (x i)
  have hY_indep : iIndepFun Y ν :=
    iIndepFun_pi (X := fun _ ↦ h₁) (μ := fun _ : Fin n ↦ μ) fun _ ↦
      Measurable.of_discrete.aemeasurable
  have hY_mem (i : Fin n) : MemLp (Y i) 2 ν :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      dsimp only [Y, h₁, g₀]; rw [Real.norm_eq_abs]
      cases x i j <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact abs_sub_le_one_of_mem_Icc ⟨le_rfl, zero_le_one⟩ (hp j)
      · exact abs_sub_le_one_of_mem_Icc ⟨zero_le_one, le_rfl⟩ (hp j))
  have hmp2 := measurePreserving_eval ν₀ j
  have hY_mean (i : Fin n) : ∫ x, Y i x ∂ν = 0 := by
    have hmp1 := measurePreserving_eval (fun _ : Fin n ↦ μ) i
    dsimp only [Y]
    rw [← integral_map (measurable_pi_apply i).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable,
      hmp1.map_eq, show μ = Measure.pi ν₀ from rfl]
    dsimp only [h₁]
    rw [← integral_map (f := g₀) (φ := fun z : Fin d → Bool ↦ z j)
        (measurable_pi_apply j).aemeasurable Measurable.of_discrete.aestronglyMeasurable,
      hmp2.map_eq, integral_bernoulliMeasure,
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (hp j))]
    simp only [g₀, smul_eq_mul, Bool.false_eq_true, ↓reduceIte]; ring
  have hY_var (i : Fin n) : Var[Y i; ν] ≤ 1 / 4 := by
    let g₂ : Bool → ℝ := fun b ↦ (g₀ b) ^ 2
    let h₂ : (Fin d → Bool) → ℝ := fun z ↦ g₂ (z j)
    have hmp1 := measurePreserving_eval (fun _ : Fin n ↦ μ) i
    rw [variance_eq_integral (hY_mem i).aemeasurable, hY_mean i]
    simp only [sub_zero]; change ∫ x, h₂ (x i) ∂ν ≤ 1 / 4
    rw [← integral_map (measurable_pi_apply i).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable,
      hmp1.map_eq, show μ = Measure.pi ν₀ from rfl]
    dsimp only [h₂]
    rw [← integral_map (f := g₂) (φ := fun z : Fin d → Bool ↦ z j)
        (measurable_pi_apply j).aemeasurable Measurable.of_discrete.aestronglyMeasurable,
      hmp2.map_eq, integral_bernoulliMeasure,
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (hp j))]
    simp only [g₂, g₀, smul_eq_mul, Bool.false_eq_true, ↓reduceIte]
    nlinarith [sq_nonneg (p j - 1 / 2)]
  have hsum_mean : ∫ x, (∑ i : Fin n, Y i x) ∂ν = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hY_mem i).integrable one_le_two,
      Finset.sum_congr rfl fun i _ ↦ hY_mean i, Finset.sum_const_zero]
  have hsum_sq : ∫ x, (∑ i : Fin n, Y i x) ^ 2 ∂ν ≤ n * (1 / 4) := by
    have hveq := variance_eq_integral (X := ∑ i : Fin n, Y i) (μ := ν)
      Measurable.of_discrete.aemeasurable
    simp only [Finset.sum_apply] at hveq; rw [hsum_mean] at hveq
    simp only [sub_zero] at hveq
    rw [← hveq, IndepFun.variance_sum (fun i _ ↦ hY_mem i)
      (fun _ _ _ _ hij ↦ hY_indep.indepFun hij)]
    exact (Finset.sum_le_sum fun i _ ↦ hY_var i).trans_eq (by simp)
  have hrew (x : Fin n → (Fin d → Bool)) :
      (sampleMean (fun i ↦ boolVec (x i)) j - p j) ^ 2 =
        (n : ℝ)⁻¹ ^ 2 * (∑ i : Fin n, Y i x) ^ 2 := by
    rw [sampleMean_apply]
    have hdiff : (n : ℝ)⁻¹ * (∑ i : Fin n, boolVec (x i) j) - p j =
        (n : ℝ)⁻¹ * ∑ i : Fin n, Y i x := by
      dsimp only [Y, h₁, g₀]; simp_rw [← boolVec_apply]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hn_pos.ne']
    rw [hdiff, mul_pow]
  simp_rw [hrew]; rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)).trans_eq (by field_simp [hn_pos.ne'])

/-- Intended-domain non-vacuity of `binaryAccuracy` (`def:binary-setup-beta-prior`): whenever
$n > 0$, $\kappa > 0$, $\alpha > 0$, and $\alpha^2 n \ge 3 / 4$, the empirical mean estimator
`binaryEmpiricalMeanEstimator n d` satisfies $\Pr(\|\bar{X} - P\| \le \alpha\sqrt{d}) \ge 2 / 3$
for every dimension $d \in \mathbb{N}$. -/
theorem binaryAccuracy_empiricalMean {n : ℕ} (hn : 0 < n) (d : ℕ) {α κ : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hαn : 3 / 4 ≤ α ^ 2 * n) :
    binaryAccuracy n d α κ (binaryEmpiricalMeanEstimator n d) := by
  let A := binaryEmpiricalMeanEstimator n d
  let _ := isProbabilityMeasure_betaPriorMeasure d hκ
  let _ := isProbabilityMeasure_binaryJointMeasure n d hκ A
  rw [binaryAccuracy_iff]
  rcases eq_or_ne d 0 with rfl | hd0
  · rw [show {q : (EuclideanSpace ℝ (Fin 0) × (Fin n → (Fin 0 → Bool))) ×
        EuclideanSpace ℝ (Fin 0) | ‖q.2 - q.1.1‖ ≤ α * √(0 : ℕ)} = Set.univ by
      ext q; simp [Subsingleton.elim (q.2 - q.1.1) 0], probReal_univ]; norm_num
  · have hd : 0 < d := Nat.pos_of_ne_zero hd0
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let B₁ : Set ((EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) ×
        EuclideanSpace ℝ (Fin d)) := {q | ‖q.2 - q.1.1‖ ≤ α * √d}
    have hB₁_meas : MeasurableSet B₁ :=
      measurableSet_le (measurable_snd.sub measurable_fst.fst).norm
        (measurable_const (a := α * √d))
    change (2 / 3 : ℝ) ≤ (binaryJointMeasure n d κ A).real B₁
    suffices hcompl : (binaryJointMeasure n d κ A).real B₁ᶜ ≤ 1 / 3 by
      linarith [probReal_compl_eq_one_sub (μ := binaryJointMeasure n d κ A) hB₁_meas]
    let S : Set (EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) :=
      {w | α * √d < ‖sampleMean (fun i ↦ boolVec (w.2 i)) - w.1‖}
    have hS_meas : MeasurableSet S :=
      measurableSet_lt (measurable_const (a := α * √d))
        (((Measurable.of_discrete (f := fun x : Fin n → (Fin d → Bool) ↦
          sampleMean (fun i ↦ boolVec (x i)))).comp measurable_snd).sub measurable_fst).norm
    have hjoint_eq : binaryJointMeasure n d κ A B₁ᶜ =
        (betaPriorMeasure d κ ⊗ₘ binarySampleKernel n d) S := by
      rw [binaryJointMeasure_def n d κ A, Measure.compProd_apply hB₁_meas.compl,
        ← lintegral_indicator_one hS_meas]
      refine lintegral_congr fun w ↦ ?_
      dsimp only [A]
      rw [Kernel.comap_apply, binaryEmpiricalMeanEstimator_apply,
        Measure.dirac_apply' _ (measurable_prodMk_left hB₁_meas.compl)]
      by_cases hw : α * √d < ‖sampleMean (fun i ↦ boolVec (w.2 i)) - w.1‖ <;> simp [B₁, S, hw]
    have hpt : ∀ᵐ p ∂betaPriorMeasure d κ,
        (binarySampleKernel n d p) (Prod.mk p ⁻¹' S) ≤ ENNReal.ofReal (1 / 3) := by
      filter_upwards [ae_mem_Icc_betaPriorMeasure d hκ] with p hp
      let T : Set (Fin n → (Fin d → Bool)) :=
        {x | α ^ 2 * d ≤ ‖sampleMean (fun i ↦ boolVec (x i)) - p‖ ^ 2}
      have hsub : Prod.mk p ⁻¹' S ⊆ T := fun x hx ↦ by
        rw [Set.mem_preimage, Set.mem_ofPred_eq] at hx; rw [Set.mem_ofPred_eq]
        exact (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)] :
          α ^ 2 * d = (α * √d) ^ 2).trans_le (pow_le_pow_left₀ (by positivity) hx.le 2)
      have hint_norm : ∫ x, ‖sampleMean (fun i ↦ boolVec (x i)) - p‖ ^ 2
          ∂binarySampleKernel n d p ≤ d / (4 * n) := by
        simp_rw [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
        exact (Finset.sum_le_sum fun j _ ↦ integral_sampleMean_sub_sq_le hn hp j).trans_eq
          (by simp [div_eq_mul_inv, mul_comm])
      have hmarkov : (α ^ 2 * d) * (binarySampleKernel n d p).real T ≤
          ∫ x, ‖sampleMean (fun i ↦ boolVec (x i)) - p‖ ^ 2 ∂binarySampleKernel n d p := by
        rw [← integral_indicator_one MeasurableSet.of_discrete, ← integral_const_mul]
        refine integral_mono Integrable.of_finite Integrable.of_finite fun x ↦ ?_
        by_cases hx : x ∈ T
        · simp only [Set.indicator_of_mem hx, Pi.one_apply, mul_one]; exact hx
        · simp only [Set.indicator_of_notMem hx, mul_zero]; exact sq_nonneg _
      have hT_le : (binarySampleKernel n d p).real T ≤ 1 / 3 := by
        have h1 : (binarySampleKernel n d p).real T ≤ (d / (4 * n)) / (α ^ 2 * d) :=
          (le_div_iff₀ (by positivity)).mpr ((mul_comm _ _).trans_le (hmarkov.trans hint_norm))
        have h2 : (d / (4 * n)) / (α ^ 2 * d) = 1 / (4 * (α ^ 2 * n)) := by
          field_simp [hd_pos.ne', hn_pos.ne', hα.ne']
        have h3 : 1 / (4 * (α ^ 2 * n)) ≤ (1 : ℝ) / 3 :=
          div_le_div₀ zero_le_one le_rfl (by norm_num) (by linarith)
        exact h1.trans (h2.le.trans h3)
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal ((measureReal_mono hsub (measure_ne_top _ _)).trans hT_le)
    have henn : binaryJointMeasure n d κ A B₁ᶜ ≤ ENNReal.ofReal (1 / 3) := by
      rw [hjoint_eq, Measure.compProd_apply hS_meas]
      exact (lintegral_mono_ae hpt).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
    rwa [← measureReal_def, ENNReal.toReal_ofReal (by norm_num)] at hto

end EmpiricalMeanNonVacuity

end Papers.arxiv_2610_36458
