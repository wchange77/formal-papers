module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linfeng Ye, Shayan Mohajer Hamidi, Renhao
   Tan, En-Hui Yang, "Bayes Conditional Distribution Estimation for Knowledge Distillation Based
   on Conditional Mutual Information", arXiv:2401.08732 (v1), https://arxiv.org/abs/2401.08732v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2401_08732.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Population Risk, Bayes Conditional Probability Distribution, and Empirical KD Identities

Population classification risk disintegration, Bayes optimality of the Bayes conditional
probability distribution (BCPD) $P_X^*$, the Yang–Ye classification error-rate upper bound,
unbiasedness of one-hot label vectors, empirical risk under dataset measures, maximum
log-likelihood equivalence, knowledge distillation (KD) cross-entropy and KL decompositions, and
zero-shot omitted-class target preservation for `arXiv:2401.08732v1`, formalized under standard
Lean axioms.

## Main results

* `expectedRisk_eq_integral_condKernel`, `expectedRisk_eq_integral_bcpd_dotProduct`: disintegration
  of population classification risk via `Measure.condKernel` and inner product against `bcpd ρ`.
* `crossEntropyRisk_eq_neg_integral_bcpd_dotProduct`,
  `crossEntropyRisk_eq_integral_simplexCrossEntropy`, `crossEntropyRisk_eq_entropy_add_kl`,
  `crossEntropyRisk_bcpd_le`, `crossEntropyRisk_eq_bcpd_iff`: population cross-entropy risk
  identities, nonnegativity, KL excess-risk decomposition, and unique $\rho_X$-a.e. optimality.
* `errorRate_le_inv_log_two_mul_crossEntropyRisk`, `errorRate_le_card_mul_crossEntropyRisk`,
  `errorRate_argmaxPredictor_tempSoftmax_le`: sharp $(\log 2)^{-1}$ error-rate bound, the
  $C \cdot R(f, \mathrm{H})$ upper bound, and unconditional specialization to `tempSoftmax`.
* `integral_condKernel_single_weights`, `integral_single_weights_eq_integral_bcpd`,
  `crossEntropyRisk_empDatasetMeasure`, `crossEntropyRisk_empDatasetMeasure_of_measurable`:
  conditional/marginal unbiasedness of one-hot vectors and realization of `empCrossEntropyRisk`
  under `empDatasetMeasure`.
* `empCrossEntropyRisk_eq_neg_empLogLikelihood`, `empCrossEntropyRisk_le_iff_empLogLikelihood_ge`,
  `empLogLikelihood_eq_zero_iff`, `empKDRisk_eq_avg_simplexCrossEntropy`,
  `empKDRisk_of_eq_single`, `empKDRisk_eq_avg_entropy_add_kl`, `empKDRisk_eq_self_iff`,
  `kdCombinedLoss_eq_mul_avg_mixture_crossEntropy`,
  `zeroShot_omitted_class_single_zero_and_tempSoftmax_pos`, `zeroShotExampleBCPD`: empirical MLL
  equivalence and saturation characterization, KD KL decomposition, combined loss mixture
  identity, and zero-shot target preservation.

## Source correspondence

In `main.tex` (`arXiv:2401.08732v1`):
* Section 3.2 (`\label{eq:risk}`, `main.tex:161-191`): population disintegration, BCPD
  optimality, Yang–Ye upper bound, one-hot unbiasedness, and `empDatasetMeasure`.
* Section 3.3 (`\label{eq:LLloss}`, `main.tex:194-205`), Appendix A.6
  (`\label{eq:emp-tar}`, `main.tex:714-719`), and Appendix A.8.2 (`\label{eq:KDOnjective}`,
  `main.tex:834-837`): empirical MLL equivalence and zero-loss characterization, KD risk, KL
  decomposition, and combined student loss.
* Section 5.2 (`main.tex:523-526`) and Appendix A.11.3 (`main.tex:1000-1002`): zero-shot omitted
  classes and the concrete $[0.30, 0.68, 0.02]$ three-class witness.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08732

open Convexity InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

private lemma measurable_weights_eval {𝒳 L : Type*} [MeasurableSpace 𝒳] [Finite L]
    [MeasurableSpace L] [MeasurableSingletonClass L] {f : 𝒳 → StdSimplex ℝ L}
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) :
    Measurable fun z : 𝒳 × L ↦ (f z.1).weights z.2 := by
  cases nonempty_fintype L
  have heq : (fun z : 𝒳 × L ↦ (f z.1).weights z.2) = fun z : 𝒳 × L ↦
      ∑ c : L, (Prod.snd ⁻¹' ({c} : Set L)).indicator (fun w : 𝒳 × L ↦ (f w.1).weights c) z := by
    ext z; classical
    rw [Finset.sum_eq_single z.2]
    · simp
    · intro c _ hcz; simp [Ne.symm hcz]
    · intro hz; exact absurd (Finset.mem_univ z.2) hz
  rw [heq]
  exact Finset.measurable_sum _ fun c _ ↦
    ((hf c).comp measurable_fst).indicator (measurable_snd (measurableSet_singleton c))

section PopulationDisintegration

/-- Disintegration of population classification risk via `Measure.condKernel`. -/
theorem expectedRisk_eq_integral_condKernel {𝒳 L : Type*} [MeasurableSpace 𝒳] [MeasurableSpace L]
    [StandardBorelSpace L] [Nonempty L] (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ]
    {ℓ : L → StdSimplex ℝ L → ℝ} {f : 𝒳 → StdSimplex ℝ L}
    (hint : Integrable (fun z : 𝒳 × L ↦ ℓ z.2 (f z.1)) ρ) :
    expectedRisk ρ ℓ f = ∫ x, (∫ y, ℓ y (f x) ∂ρ.condKernel x) ∂ρ.fst := by
  rw [expectedRisk_def]
  have hdis : ρ.fst ⊗ₘ ρ.condKernel = ρ := ρ.disintegrate ρ.condKernel
  conv_lhs => rw [← hdis]
  exact Measure.integral_compProd (hdis.symm ▸ hint)

/-- Conditional expectation over finite `L` wrt `ρ.condKernel x` as a dot product with `bcpd ρ x`.
-/
theorem integral_condKernel_eq_bcpd_dotProduct {𝒳 L : Type*} [MeasurableSpace 𝒳] [Fintype L]
    [MeasurableSpace L] [MeasurableSingletonClass L] [StandardBorelSpace L] [Nonempty L]
    (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] (x : 𝒳) (g : L → ℝ) :
    (∫ y, g y ∂ρ.condKernel x) = ((bcpd ρ x).weights ⬝ᵥ g) := by
  rw [integral_fintype Integrable.of_finite]; simp [dotProduct, smul_eq_mul]

/-- Inner-product representation $R(f, \ell) = \mathbb{E}_X[(P_X^*)^\top \cdot
\boldsymbol{\ell}(P_X)]$. -/
theorem expectedRisk_eq_integral_bcpd_dotProduct {𝒳 L : Type*} [MeasurableSpace 𝒳] [Fintype L]
    [MeasurableSpace L] [MeasurableSingletonClass L] [StandardBorelSpace L] [Nonempty L]
    (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] {ℓ : L → StdSimplex ℝ L → ℝ}
    {f : 𝒳 → StdSimplex ℝ L} (hint : Integrable (fun z : 𝒳 × L ↦ ℓ z.2 (f z.1)) ρ) :
    expectedRisk ρ ℓ f = ∫ x, ((bcpd ρ x).weights ⬝ᵥ fun y ↦ ℓ y (f x)) ∂ρ.fst := by
  rw [expectedRisk_eq_integral_condKernel ρ hint]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    integral_condKernel_eq_bcpd_dotProduct ρ x fun y ↦ ℓ y (f x))

end PopulationDisintegration

section PopulationCrossEntropyAndOptimality

/-- Pointwise cross-entropy loss $-\log(P[y])$ is nonnegative for every $P \in \Delta^L$. -/
theorem crossEntropyLoss_nonneg {L : Type*} (y : L) (p : StdSimplex ℝ L) :
    0 ≤ crossEntropyLoss y p := by
  rw [crossEntropyLoss_apply]
  by_cases hp : p.weights y = 0
  · simp [hp]
  · linarith [Real.log_nonpos (lt_of_le_of_ne (p.weights_nonneg y) (Ne.symm hp)).le
      (p.weights_apply_le_one y)]

/-- Population cross-entropy risk $R(f, \mathrm{H})$ is always nonnegative. -/
theorem crossEntropyRisk_nonneg {𝒳 L : Type*} [MeasurableSpace 𝒳] [MeasurableSpace L]
    (ρ : Measure (𝒳 × L)) (f : 𝒳 → StdSimplex ℝ L) : 0 ≤ crossEntropyRisk ρ f := by
  rw [crossEntropyRisk_def, expectedRisk_def]
  exact integral_nonneg fun z ↦ crossEntropyLoss_nonneg z.2 (f z.1)

private lemma negMulLog_le_one_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.negMulLog u ≤ 1 := by
  by_cases hu0 : u = 0
  · simp [hu0]
  · have hpos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 hpos)) hpos.le
    have hsimp : u * (u⁻¹ - 1) = 1 - u := by field_simp [hpos.ne']
    rw [Real.log_inv, mul_neg, hsimp] at hmul; rw [Real.negMulLog]; linarith

private lemma simplexEntropy_le_card {L : Type*} [Fintype L] (p : StdSimplex ℝ L) :
    simplexEntropy p ≤ Fintype.card L := by
  rw [simplexEntropy_def]
  exact (Finset.sum_le_sum fun c _ ↦ negMulLog_le_one_of_nonneg (p.weights_nonneg c)).trans
    (by simp)

section FiniteBCPD

variable {𝒳 L : Type*} [MeasurableSpace 𝒳] [Fintype L] [MeasurableSpace L]
  [MeasurableSingletonClass L] [StandardBorelSpace L] [Nonempty L]

/-- Population cross-entropy risk equals $\mathbb{E}_X[H(P_X^*, P_X)]$. -/
theorem crossEntropyRisk_eq_integral_simplexCrossEntropy (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ]
    {f : 𝒳 → StdSimplex ℝ L} (hint : Integrable (fun z : 𝒳 × L ↦ crossEntropyLoss z.2 (f z.1)) ρ) :
    crossEntropyRisk ρ f = ∫ x, simplexCrossEntropy (bcpd ρ x) (f x) ∂ρ.fst := by
  rw [crossEntropyRisk_def, expectedRisk_eq_integral_bcpd_dotProduct ρ hint]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    simp [simplexCrossEntropy_def, dotProduct])

/-- Inner-product representation $R(f, \mathrm{H}) = -\mathbb{E}_X[(P_X^*)^\top \cdot \log(P_X)]$.
-/
theorem crossEntropyRisk_eq_neg_integral_bcpd_dotProduct (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ]
    {f : 𝒳 → StdSimplex ℝ L} (hint : Integrable (fun z : 𝒳 × L ↦ crossEntropyLoss z.2 (f z.1)) ρ) :
    crossEntropyRisk ρ f =
      -∫ x, ((bcpd ρ x).weights ⬝ᵥ fun y ↦ Real.log ((f x).weights y)) ∂ρ.fst := by
  rw [crossEntropyRisk_eq_integral_simplexCrossEntropy ρ hint, ← integral_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    simplexCrossEntropy_eq_neg_dotProduct (bcpd ρ x) (f x))

private lemma measurable_weights_bcpd (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] (c : L) :
    Measurable fun x : 𝒳 ↦ (bcpd ρ x).weights c := by
  simpa [weights_bcpd_apply, Measure.real] using
    (Kernel.measurable_coe ρ.condKernel (measurableSet_singleton c)).ennreal_toReal

private lemma integrable_simplexEntropy_bcpd (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] :
    Integrable (fun x : 𝒳 ↦ simplexEntropy (bcpd ρ x)) ρ.fst := by
  have hm : Measurable fun x : 𝒳 ↦ simplexEntropy (bcpd ρ x) := by
    simp only [simplexEntropy_def]
    exact Finset.measurable_sum _ fun c _ ↦
      Real.continuous_negMulLog.measurable.comp (measurable_weights_bcpd ρ c)
  refine Integrable.of_bound hm.aestronglyMeasurable (Fintype.card L : ℝ)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (simplexEntropy_nonneg (bcpd ρ x))]; exact simplexEntropy_le_card _

/-- Pointwise cross-entropy loss of `bcpd ρ` is integrable wrt any finite joint measure `ρ`. -/
theorem integrable_crossEntropyLoss_bcpd (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] :
    Integrable (fun z : 𝒳 × L ↦ crossEntropyLoss z.2 (bcpd ρ z.1)) ρ := by
  have hmeas : Measurable fun z : 𝒳 × L ↦ crossEntropyLoss z.2 (bcpd ρ z.1) := by
    simp only [crossEntropyLoss_apply]
    exact (Real.measurable_log.comp (measurable_weights_eval (measurable_weights_bcpd ρ))).neg
  refine ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun z : 𝒳 × L ↦ crossEntropyLoss_nonneg z.2 (bcpd ρ z.1))).2 ?_⟩
  have hl : (∫⁻ z, ENNReal.ofReal (crossEntropyLoss z.2 (bcpd ρ z.1)) ∂ρ) =
      ∫⁻ z, ENNReal.ofReal (crossEntropyLoss z.2 (bcpd ρ z.1)) ∂(ρ.fst ⊗ₘ ρ.condKernel) := by
    congr 1; exact (ρ.disintegrate ρ.condKernel).symm
  rw [hl, Measure.lintegral_compProd hmeas.ennreal_ofReal]
  have hbound : ∀ x : 𝒳,
      (∫⁻ y, ENNReal.ofReal (crossEntropyLoss y (bcpd ρ x)) ∂ρ.condKernel x) ≤
        (Fintype.card L : ℝ≥0∞) := fun x ↦ by
    rw [lintegral_fintype]
    refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ≥0∞)) fun c _ ↦ ?_).trans (by simp)
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _),
      ← ENNReal.ofReal_mul (crossEntropyLoss_nonneg c (bcpd ρ x))]
    have heq : crossEntropyLoss c (bcpd ρ x) * (ρ.condKernel x {c}).toReal =
        Real.negMulLog ((bcpd ρ x).weights c) := by
      rw [crossEntropyLoss_apply, weights_bcpd_apply, Measure.real, Real.negMulLog]; ring
    rw [heq, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (negMulLog_le_one_of_nonneg ((bcpd ρ x).weights_nonneg c))
  exact (lintegral_mono hbound).trans_lt <| by
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (ENNReal.natCast_ne_top _).lt_top (measure_lt_top _ _)

/-- Population cross-entropy risk of `bcpd ρ` equals $\mathbb{E}_X[H(P_X^*)]$. -/
theorem crossEntropyRisk_bcpd (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] :
    crossEntropyRisk ρ (bcpd ρ) = ∫ x, simplexEntropy (bcpd ρ x) ∂ρ.fst := by
  rw [crossEntropyRisk_eq_integral_simplexCrossEntropy ρ (integrable_crossEntropyLoss_bcpd ρ)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ simplexCrossEntropy_self (bcpd ρ x))

private lemma integrable_simplexKLDiv_bcpd (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ]
    {f : 𝒳 → StdSimplex ℝ L} (hint : Integrable (fun z : 𝒳 × L ↦ crossEntropyLoss z.2 (f z.1)) ρ)
    (hsupp : ∀ᵐ x ∂ρ.fst, ∀ c : L, (f x).weights c = 0 → (bcpd ρ x).weights c = 0) :
    Integrable (fun x : 𝒳 ↦ simplexKLDiv (bcpd ρ x) (f x)) ρ.fst := by
  have hdis : ρ.fst ⊗ₘ ρ.condKernel = ρ := ρ.disintegrate ρ.condKernel
  have h1 : Integrable (fun x : 𝒳 ↦ ∫ y : L, crossEntropyLoss y (f x) ∂ρ.condKernel x) ρ.fst :=
    (hdis.symm ▸ hint).integral_compProd
  have hint_ce : Integrable (fun x : 𝒳 ↦ simplexCrossEntropy (bcpd ρ x) (f x)) ρ.fst :=
    h1.congr (Filter.Eventually.of_forall fun x ↦ by
      change (∫ y : L, crossEntropyLoss y (f x) ∂ρ.condKernel x) =
        simplexCrossEntropy (bcpd ρ x) (f x)
      rw [integral_condKernel_eq_bcpd_dotProduct]; simp [simplexCrossEntropy_def, dotProduct])
  refine (hint_ce.sub (integrable_simplexEntropy_bcpd ρ)).congr ?_
  filter_upwards [hsupp] with x hx
  dsimp only [Pi.sub_apply]; rw [simplexCrossEntropy_eq_add_simplexKLDiv hx, add_sub_cancel_left]

/-- Excess-risk decomposition $R(f, \mathrm{H}) = \mathbb{E}_X[H(P_X^*)] +
\mathbb{E}_X[\mathrm{KL}(P_X^* \Vert P_X)]$. -/
theorem crossEntropyRisk_eq_entropy_add_kl (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ]
    {f : 𝒳 → StdSimplex ℝ L} (hint : Integrable (fun z : 𝒳 × L ↦ crossEntropyLoss z.2 (f z.1)) ρ)
    (hsupp : ∀ᵐ x ∂ρ.fst, ∀ c : L, (f x).weights c = 0 → (bcpd ρ x).weights c = 0) :
    crossEntropyRisk ρ f =
      (∫ x, simplexEntropy (bcpd ρ x) ∂ρ.fst) + ∫ x, simplexKLDiv (bcpd ρ x) (f x) ∂ρ.fst := by
  rw [crossEntropyRisk_eq_integral_simplexCrossEntropy ρ hint,
    ← integral_add (integrable_simplexEntropy_bcpd ρ) (integrable_simplexKLDiv_bcpd ρ hint hsupp)]
  refine integral_congr_ae ?_
  filter_upwards [hsupp] with x hx using simplexCrossEntropy_eq_add_simplexKLDiv hx

/-- Bayes optimality of `bcpd ρ`: $R(P^*, \mathrm{H}) \le R(f, \mathrm{H})$. -/
theorem crossEntropyRisk_bcpd_le (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] {f : 𝒳 → StdSimplex ℝ L}
    (hint : Integrable (fun z : 𝒳 × L ↦ crossEntropyLoss z.2 (f z.1)) ρ)
    (hsupp : ∀ᵐ x ∂ρ.fst, ∀ c : L, (f x).weights c = 0 → (bcpd ρ x).weights c = 0) :
    crossEntropyRisk ρ (bcpd ρ) ≤ crossEntropyRisk ρ f := by
  rw [crossEntropyRisk_bcpd ρ, crossEntropyRisk_eq_entropy_add_kl ρ hint hsupp]
  have hkl : 0 ≤ ∫ x, simplexKLDiv (bcpd ρ x) (f x) ∂ρ.fst := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hsupp] with x hx using simplexKLDiv_nonneg hx
  linarith

/-- Almost-everywhere uniqueness of `bcpd ρ` minimizing cross-entropy risk. -/
theorem crossEntropyRisk_eq_bcpd_iff (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ]
    {f : 𝒳 → StdSimplex ℝ L} (hint : Integrable (fun z : 𝒳 × L ↦ crossEntropyLoss z.2 (f z.1)) ρ)
    (hsupp : ∀ᵐ x ∂ρ.fst, ∀ c : L, (f x).weights c = 0 → (bcpd ρ x).weights c = 0) :
    crossEntropyRisk ρ f = crossEntropyRisk ρ (bcpd ρ) ↔ f =ᵐ[ρ.fst] bcpd ρ := by
  rw [crossEntropyRisk_eq_entropy_add_kl ρ hint hsupp, crossEntropyRisk_bcpd ρ]
  have hnn : 0 ≤ᵐ[ρ.fst] fun x : 𝒳 ↦ simplexKLDiv (bcpd ρ x) (f x) := by
    filter_upwards [hsupp] with x hx using simplexKLDiv_nonneg hx
  have h_add : (∫ x, simplexEntropy (bcpd ρ x) ∂ρ.fst) +
      (∫ x, simplexKLDiv (bcpd ρ x) (f x) ∂ρ.fst) = ∫ x, simplexEntropy (bcpd ρ x) ∂ρ.fst ↔
      (∫ x, simplexKLDiv (bcpd ρ x) (f x) ∂ρ.fst) = 0 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [h_add, integral_eq_zero_iff_of_nonneg_ae hnn (integrable_simplexKLDiv_bcpd ρ hint hsupp)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, hsupp] with x hx hx_supp using ((simplexKLDiv_eq_zero_iff hx_supp).1 hx).symm
  · filter_upwards [h] with x hx; simp [hx]

end FiniteBCPD

end PopulationCrossEntropyAndOptimality

section ErrorRateAndYangYeBound

/-- If an argmax predictor $\tilde{y}(x)$ misclassifies $y$, then $2 P_x[y] \le 1$. -/
theorem two_mul_weights_le_one_of_isArgmaxPredictor {𝒳 L : Type*} {f : 𝒳 → StdSimplex ℝ L}
    {yTilde : 𝒳 → L} (hpred : IsArgmaxPredictor f yTilde) {x : 𝒳} {y : L} (hy : yTilde x ≠ y) :
    2 * (f x).weights y ≤ 1 := by
  classical
  have hmax := (isArgmaxPredictor_iff f yTilde).1 hpred x y
  let S : Finset L := {y, yTilde x} ∪ (f x).weights.support
  have hpair : (f x).weights y + (f x).weights (yTilde x) ≤ 1 := calc
    (f x).weights y + (f x).weights (yTilde x)
      = ∑ c ∈ ({y, yTilde x} : Finset L), (f x).weights c := (Finset.sum_pair hy.symm).symm
    _ ≤ ∑ c ∈ S, (f x).weights c := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        fun c _ _ ↦ (f x).weights_nonneg c
    _ = (f x).weights.sum fun _ v ↦ v :=
      (Finsupp.sum_of_support_subset (f x).weights Finset.subset_union_right
        (fun _ v ↦ v) (by simp)).symm
    _ = 1 := (f x).total
  linarith

/-- At any misclassified pair $(x, y)$ with $P_x[y] > 0$, pointwise cross-entropy loss is at least
$\log 2$. -/
theorem log_two_le_crossEntropyLoss_of_isArgmaxPredictor {𝒳 L : Type*} {f : 𝒳 → StdSimplex ℝ L}
    {yTilde : 𝒳 → L} (hpred : IsArgmaxPredictor f yTilde) {x : 𝒳} {y : L} (hy : yTilde x ≠ y)
    (hpos : 0 < (f x).weights y) : Real.log 2 ≤ crossEntropyLoss y (f x) := by
  have hlog := Real.log_le_log (mul_pos zero_lt_two hpos)
    (two_mul_weights_le_one_of_isArgmaxPredictor hpred hy)
  rw [Real.log_mul two_ne_zero hpos.ne', Real.log_one] at hlog
  rw [crossEntropyLoss_apply]; linarith

section MeasurableErrorRate

variable {𝒳 L : Type*} [MeasurableSpace 𝒳] [MeasurableSpace L]

/-- Classification error rate is nonnegative. -/
theorem errorRate_nonneg (ρ : Measure (𝒳 × L)) (yTilde : 𝒳 → L) : 0 ≤ errorRate ρ yTilde := by
  rw [errorRate_def]; exact measureReal_nonneg

/-- Classification error rate under a probability measure is at most $1$. -/
theorem errorRate_le_one (ρ : Measure (𝒳 × L)) [IsProbabilityMeasure ρ] (yTilde : 𝒳 → L) :
    errorRate ρ yTilde ≤ 1 := by
  rw [errorRate_def]; exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Error rate and accuracy sum to $1$. -/
theorem errorRate_add_accuracy (ρ : Measure (𝒳 × L)) (yTilde : 𝒳 → L) :
    errorRate ρ yTilde + accuracy ρ yTilde = 1 := by simp [accuracy_def]

/-- Classification accuracy under a probability measure is nonnegative. -/
theorem accuracy_nonneg (ρ : Measure (𝒳 × L)) [IsProbabilityMeasure ρ] (yTilde : 𝒳 → L) :
    0 ≤ accuracy ρ yTilde := by rw [accuracy_def]; linarith [errorRate_le_one ρ yTilde]

/-- Classification accuracy is at most $1$. -/
theorem accuracy_le_one (ρ : Measure (𝒳 × L)) (yTilde : 𝒳 → L) : accuracy ρ yTilde ≤ 1 := by
  rw [accuracy_def]; linarith [errorRate_nonneg ρ yTilde]

/-- Sharp Markov upper bound $\epsilon \le (\log 2)^{-1} R(f, \mathrm{H})$. -/
theorem errorRate_le_inv_log_two_mul_crossEntropyRisk (ρ : Measure (𝒳 × L)) [IsProbabilityMeasure ρ]
    {f : 𝒳 → StdSimplex ℝ L} {yTilde : 𝒳 → L} (hpred : IsArgmaxPredictor f yTilde)
    (hint : Integrable (fun z : 𝒳 × L ↦ crossEntropyLoss z.2 (f z.1)) ρ)
    (hpos : ∀ᵐ z ∂ρ, 0 < (f z.1).weights z.2) :
    errorRate ρ yTilde ≤ (Real.log 2)⁻¹ * crossEntropyRisk ρ f := by
  let S : Set (𝒳 × L) := {z | Real.log 2 ≤ crossEntropyLoss z.2 (f z.1)}
  let N₀ : Set (𝒳 × L) := {z | ¬ 0 < (f z.1).weights z.2}
  have hsub : {z : 𝒳 × L | yTilde z.1 ≠ z.2} ⊆ S ∪ N₀ := fun z hz ↦
    if hw : 0 < (f z.1).weights z.2 then
      Or.inl (log_two_le_crossEntropyLoss_of_isArgmaxPredictor hpred hz hw)
    else Or.inr hw
  have hmeas_le : ρ {z : 𝒳 × L | yTilde z.1 ≠ z.2} ≤ ρ S :=
    (measure_mono hsub).trans ((measure_union_le S N₀).trans_eq (by rw [ae_iff.1 hpos, add_zero]))
  have hreal_le : errorRate ρ yTilde ≤ ρ.real S := by
    rw [errorRate_def, Measure.real, Measure.real]
    exact ENNReal.toReal_mono (measure_ne_top ρ S) hmeas_le
  have hmarkov : Real.log 2 * ρ.real S ≤ crossEntropyRisk ρ f := by
    rw [crossEntropyRisk_def, expectedRisk_def]
    exact mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun z : 𝒳 × L ↦ crossEntropyLoss_nonneg z.2 (f z.1))
      hint (Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact (le_inv_mul_iff₀ hlog2).2 ((mul_le_mul_of_nonneg_left hreal_le hlog2.le).trans hmarkov)

/-- Yang–Ye upper bound $\epsilon \le C \cdot R(f, \mathrm{H})$ for $C$-class classification. -/
theorem errorRate_le_card_mul_crossEntropyRisk [Fintype L] (ρ : Measure (𝒳 × L))
    [IsProbabilityMeasure ρ] {f : 𝒳 → StdSimplex ℝ L} {yTilde : 𝒳 → L}
    (hpred : IsArgmaxPredictor f yTilde)
    (hint : Integrable (fun z : 𝒳 × L ↦ crossEntropyLoss z.2 (f z.1)) ρ)
    (hpos : ∀ᵐ z ∂ρ, 0 < (f z.1).weights z.2) :
    errorRate ρ yTilde ≤ (Fintype.card L : ℝ) * crossEntropyRisk ρ f := by
  by_cases hc : Fintype.card L ≤ 1
  · have : Subsingleton L := Fintype.card_le_one_iff_subsingleton.1 hc
    have hempty : {z : 𝒳 × L | yTilde z.1 ≠ z.2} = ∅ := by
      ext z; simp [Subsingleton.elim (yTilde z.1) z.2]
    rw [errorRate_def, hempty, measureReal_empty]
    exact mul_nonneg (Nat.cast_nonneg _) (crossEntropyRisk_nonneg ρ f)
  · have hc2 : (2 : ℝ) ≤ (Fintype.card L : ℝ) := by
      exact_mod_cast (show 2 ≤ Fintype.card L by omega)
    have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hinv_le : (Real.log 2)⁻¹ ≤ (Fintype.card L : ℝ) :=
      ((inv_le_comm₀ hlog2_pos zero_lt_two).2 (by linarith [Real.log_two_gt_d9])).trans hc2
    exact (errorRate_le_inv_log_two_mul_crossEntropyRisk ρ hpred hint hpos).trans
      (mul_le_mul_of_nonneg_right hinv_le (crossEntropyRisk_nonneg ρ f))

/-- Unconditional Yang–Ye error-rate upper bound for `argmaxPredictor` on `tempSoftmax`. -/
theorem errorRate_argmaxPredictor_tempSoftmax_le [Fintype L] [LinearOrder L] [Nonempty L]
    (ρ : Measure (𝒳 × L)) [IsProbabilityMeasure ρ] (T : ℝ) (logits : 𝒳 → L → ℝ)
    (hint : Integrable (fun z : 𝒳 × L ↦ crossEntropyLoss z.2 (tempSoftmax T logits z.1)) ρ) :
    errorRate ρ (argmaxPredictor (tempSoftmax T logits)) ≤
      (Fintype.card L : ℝ) * crossEntropyRisk ρ (tempSoftmax T logits) :=
  errorRate_le_card_mul_crossEntropyRisk ρ
    (isArgmaxPredictor_argmaxPredictor (tempSoftmax T logits)) hint
    (Filter.Eventually.of_forall fun z ↦ weights_tempSoftmax_pos T logits z.1 z.2)

end MeasurableErrorRate

end ErrorRateAndYangYeBound

section OneHotUnbiasednessAndEmpDatasetMeasure

variable {𝒳 L : Type*} [MeasurableSpace 𝒳] [MeasurableSpace L]

/-- Fiberwise conditional expectation of the one-hot vector $\mathbf{e}(Y)$ given $X = x$ equals
`bcpd ρ x`. -/
theorem integral_condKernel_single_weights [Fintype L] [MeasurableSingletonClass L]
    [StandardBorelSpace L] [Nonempty L] (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] (x : 𝒳) (c : L) :
    (∫ y, (StdSimplex.single (R := ℝ) y).weights c ∂ρ.condKernel x) = (bcpd ρ x).weights c := by
  classical
  rw [integral_fintype Integrable.of_finite, Finset.sum_eq_single c]
  · simp [StdSimplex.weights_single]
  · intro y _ hyc; simp [StdSimplex.weights_single, hyc]
  · intro hc; exact absurd (Finset.mem_univ c) hc

/-- Marginal expectation of the one-hot vector $\mathbf{e}(Y)$ equals $\mathbb{E}_X[P_X^*]$. -/
theorem integral_single_weights_eq_integral_bcpd [Fintype L] [MeasurableSingletonClass L]
    [StandardBorelSpace L] [Nonempty L] (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] (c : L) :
    (∫ z, (StdSimplex.single (R := ℝ) z.2).weights c ∂ρ) = ∫ x, (bcpd ρ x).weights c ∂ρ.fst := by
  have hmeas : Measurable fun z : 𝒳 × L ↦ (StdSimplex.single (R := ℝ) z.2).weights c := by
    have heq : (fun z : 𝒳 × L ↦ (StdSimplex.single (R := ℝ) z.2).weights c) =
        (Prod.snd ⁻¹' ({c} : Set L)).indicator fun _ ↦ (1 : ℝ) := by
      ext z; classical
      by_cases h : z.2 = c <;> simp [StdSimplex.weights_single, h]
    rw [heq]; exact measurable_const.indicator (measurable_snd (measurableSet_singleton c))
  have hint : Integrable (fun z : 𝒳 × L ↦ (StdSimplex.single (R := ℝ) z.2).weights c) ρ := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg ((StdSimplex.single (R := ℝ) z.2).weights_nonneg c)]
    exact (StdSimplex.single (R := ℝ) z.2).weights_apply_le_one c
  have hdis : ρ.fst ⊗ₘ ρ.condKernel = ρ := ρ.disintegrate ρ.condKernel
  conv_lhs => rw [← hdis]
  rw [Measure.integral_compProd (hdis.symm ▸ hint)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    integral_condKernel_single_weights ρ x c)

/-- Population cross-entropy risk under `empDatasetMeasure` recovers `empCrossEntropyRisk`. -/
theorem crossEntropyRisk_empDatasetMeasure [MeasurableSingletonClass 𝒳] [Fintype L]
    [MeasurableSingletonClass L] {N : ℕ} (x : Fin N → 𝒳) (y : Fin N → L)
    (f : 𝒳 → StdSimplex ℝ L) :
    crossEntropyRisk (empDatasetMeasure x y) f = empCrossEntropyRisk x y f := by
  rw [crossEntropyRisk_def, expectedRisk_def, empDatasetMeasure_def, integral_smul_measure,
    integral_finsetSum_measure (fun n _ ↦ integrable_dirac (by simp)), ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, empCrossEntropyRisk_def]
  simp only [integral_dirac, crossEntropyLoss_eq_neg_dotProduct_single, Finset.sum_neg_distrib]
  ring

/-- Measurable-classifier variant of `crossEntropyRisk_empDatasetMeasure` without requiring
`MeasurableSingletonClass 𝒳`. -/
theorem crossEntropyRisk_empDatasetMeasure_of_measurable [Fintype L] [MeasurableSingletonClass L]
    {N : ℕ} (x : Fin N → 𝒳) (y : Fin N → L) {f : 𝒳 → StdSimplex ℝ L}
    (hf : ∀ c : L, Measurable fun u ↦ (f u).weights c) :
    crossEntropyRisk (empDatasetMeasure x y) f = empCrossEntropyRisk x y f := by
  have hmeas : StronglyMeasurable fun z : 𝒳 × L ↦ crossEntropyLoss z.2 (f z.1) := by
    refine Measurable.stronglyMeasurable ?_
    simp only [crossEntropyLoss_apply]
    exact (Real.measurable_log.comp (measurable_weights_eval hf)).neg
  rw [crossEntropyRisk_def, expectedRisk_def, empDatasetMeasure_def, integral_smul_measure,
    integral_finsetSum_measure (fun n _ ↦ integrable_dirac' hmeas (by simp)),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, empCrossEntropyRisk_def]
  have hsum : (∑ n : Fin N, ∫ z, crossEntropyLoss z.2 (f z.1) ∂Measure.dirac (x n, y n)) =
      ∑ n : Fin N, -((StdSimplex.single (R := ℝ) (y n)).weights ⬝ᵥ
        fun c ↦ Real.log ((f (x n)).weights c)) :=
    Finset.sum_congr rfl fun n _ ↦ by
      rw [integral_dirac' _ (x n, y n) hmeas, crossEntropyLoss_eq_neg_dotProduct_single]
  rw [hsum, Finset.sum_neg_distrib]; ring

end OneHotUnbiasednessAndEmpDatasetMeasure

section EmpiricalKDAndZeroShot

/-- Inner product of one-hot vector $\mathbf{e}(y)$ with a class vector extracts coordinate $y$. -/
theorem dotProduct_single_left {L : Type*} [Fintype L] (y : L) (v : L → ℝ) :
    ((StdSimplex.single (R := ℝ) y).weights ⬝ᵥ v) = v y := by
  classical
  rw [dotProduct, Finset.sum_eq_single y]
  · simp [StdSimplex.weights_single]
  · intro c _ hcy; simp [StdSimplex.weights_single, Ne.symm hcy]
  · intro hy; exact absurd (Finset.mem_univ y) hy

/-- Empirical ground-truth log-likelihood is nonpositive ($\mathrm{LL}_{\mathrm{emp}}(f) \le 0$). -/
theorem empLogLikelihood_le_zero {𝒳 L : Type*} {N : ℕ} (x : Fin N → 𝒳) (y : Fin N → L)
    (f : 𝒳 → StdSimplex ℝ L) : empLogLikelihood x y f ≤ 0 := by
  rw [empLogLikelihood_def]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (Nat.cast_nonneg N))
    (Finset.sum_nonpos fun n _ ↦ ?_)
  have hnn := crossEntropyLoss_nonneg (y n) (f (x n))
  rw [crossEntropyLoss_apply] at hnn; linarith

section FiniteEmpirical

variable {𝒳 L : Type*} [Fintype L] {N : ℕ}

/-- Equivalence $R_{\mathrm{emp}}(f, \mathrm{H}) = -\mathrm{LL}_{\mathrm{emp}}(f)$. -/
theorem empCrossEntropyRisk_eq_neg_empLogLikelihood (x : Fin N → 𝒳) (y : Fin N → L)
    (f : 𝒳 → StdSimplex ℝ L) : empCrossEntropyRisk x y f = -empLogLikelihood x y f := by
  rw [empCrossEntropyRisk_def, empLogLikelihood_def]; simp_rw [dotProduct_single_left]; ring

/-- Empirical log-likelihood equals $-R_{\mathrm{emp}}(f, \mathrm{H})$. -/
theorem empLogLikelihood_eq_neg_empCrossEntropyRisk (x : Fin N → 𝒳) (y : Fin N → L)
    (f : 𝒳 → StdSimplex ℝ L) : empLogLikelihood x y f = -empCrossEntropyRisk x y f := by
  rw [empCrossEntropyRisk_eq_neg_empLogLikelihood, neg_neg]

/-- Minimizing one-hot empirical cross-entropy risk is equivalent to maximizing empirical
ground-truth log-likelihood. -/
theorem empCrossEntropyRisk_le_iff_empLogLikelihood_ge (x : Fin N → 𝒳) (y : Fin N → L)
    (f₁ f₂ : 𝒳 → StdSimplex ℝ L) :
    empCrossEntropyRisk x y f₁ ≤ empCrossEntropyRisk x y f₂ ↔
      empLogLikelihood x y f₂ ≤ empLogLikelihood x y f₁ := by
  rw [empCrossEntropyRisk_eq_neg_empLogLikelihood, empCrossEntropyRisk_eq_neg_empLogLikelihood,
    neg_le_neg_iff]

omit [Fintype L] in
/-- On a nonempty dataset where ground-truth class weights are strictly positive, empirical
ground-truth log-likelihood vanishes if and only if the classifier outputs the exact one-hot ground
truth at every training sample. -/
theorem empLogLikelihood_eq_zero_iff [NeZero N] (x : Fin N → 𝒳) (y : Fin N → L)
    {f : 𝒳 → StdSimplex ℝ L} (hpos : ∀ n : Fin N, 0 < (f (x n)).weights (y n)) :
    empLogLikelihood x y f = 0 ↔ ∀ n : Fin N, f (x n) = StdSimplex.single (y n) := by
  classical
  constructor
  · intro h0 n
    have hinv : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne N))
    rw [empLogLikelihood_def] at h0
    have hsum_neg : (∑ k : Fin N, -Real.log ((f (x k)).weights (y k))) = 0 := by
      rw [Finset.sum_neg_distrib, neg_eq_zero]
      exact (mul_eq_zero.1 h0).resolve_left hinv
    have hnn : ∀ k : Fin N, 0 ≤ -Real.log ((f (x k)).weights (y k)) := fun k ↦
      neg_nonneg.2 (Real.log_nonpos (hpos k).le ((f (x k)).weights_apply_le_one (y k)))
    have hlog0 : Real.log ((f (x n)).weights (y n)) = 0 :=
      neg_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn k).1 hsum_neg n
        (Finset.mem_univ n))
    have hw1 : (f (x n)).weights (y n) = 1 := by
      rw [← Real.exp_log (hpos n), hlog0, Real.exp_zero]
    ext c
    by_cases hc : c = y n
    · subst hc; simp [hw1, StdSimplex.weights_single]
    · let S : Finset L := {c, y n} ∪ (f (x n)).weights.support
      have hpair : (f (x n)).weights c + (f (x n)).weights (y n) ≤ 1 := calc
        (f (x n)).weights c + (f (x n)).weights (y n)
          = ∑ k ∈ ({c, y n} : Finset L), (f (x n)).weights k := (Finset.sum_pair hc).symm
        _ ≤ ∑ k ∈ S, (f (x n)).weights k := Finset.sum_le_sum_of_subset_of_nonneg
            Finset.subset_union_left fun k _ _ ↦ (f (x n)).weights_nonneg k
        _ = (f (x n)).weights.sum fun _ v ↦ v :=
          (Finsupp.sum_of_support_subset (f (x n)).weights Finset.subset_union_right
            (fun _ v ↦ v) (by simp)).symm
        _ = 1 := (f (x n)).total
      have hwc : (f (x n)).weights c = 0 := by
        linarith [(f (x n)).weights_nonneg c]
      simp [hwc, StdSimplex.weights_single, Ne.symm hc]
  · intro h
    rw [empLogLikelihood_def]
    suffices (∑ n : Fin N, Real.log ((f (x n)).weights (y n))) = 0 by rw [this, mul_zero]
    exact Finset.sum_eq_zero fun n _ ↦ by simp [h n, StdSimplex.weights_single]

/-- One-hot empirical cross-entropy risk is nonnegative. -/
theorem empCrossEntropyRisk_nonneg (x : Fin N → 𝒳) (y : Fin N → L) (f : 𝒳 → StdSimplex ℝ L) :
    0 ≤ empCrossEntropyRisk x y f := by
  rw [empCrossEntropyRisk_eq_neg_empLogLikelihood]; linarith [empLogLikelihood_le_zero x y f]

/-- One-hot empirical cross-entropy risk as the sample average of simplex cross-entropies. -/
theorem empCrossEntropyRisk_eq_avg_simplexCrossEntropy (x : Fin N → 𝒳) (y : Fin N → L)
    (f : 𝒳 → StdSimplex ℝ L) :
    empCrossEntropyRisk x y f =
      (N : ℝ)⁻¹ * ∑ n : Fin N, simplexCrossEntropy (StdSimplex.single (y n)) (f (x n)) := by
  rw [empCrossEntropyRisk_def]
  simp only [simplexCrossEntropy_eq_neg_dotProduct, Finset.sum_neg_distrib]; ring

/-- Empirical KD risk equals the sample average of `simplexCrossEntropy (fTar (x n)) (fStu (x n))`.
-/
theorem empKDRisk_eq_avg_simplexCrossEntropy (x : Fin N → 𝒳) (fTar fStu : 𝒳 → StdSimplex ℝ L) :
    empKDRisk x fTar fStu =
      (N : ℝ)⁻¹ * ∑ n : Fin N, simplexCrossEntropy (fTar (x n)) (fStu (x n)) := by
  rw [empKDRisk_def]
  simp only [simplexCrossEntropy_eq_neg_dotProduct, Finset.sum_neg_distrib]; ring

/-- Empirical KD cross-entropy risk is nonnegative. -/
theorem empKDRisk_nonneg (x : Fin N → 𝒳) (fTar fStu : 𝒳 → StdSimplex ℝ L) :
    0 ≤ empKDRisk x fTar fStu := by
  rw [empKDRisk_eq_avg_simplexCrossEntropy]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun n _ ↦ simplexCrossEntropy_nonneg (fTar (x n)) (fStu (x n)))

/-- One-hot target specialization of `empKDRisk` to `empCrossEntropyRisk`. -/
theorem empKDRisk_of_eq_single (x : Fin N → 𝒳) (y : Fin N → L) {fTar : 𝒳 → StdSimplex ℝ L}
    (fStu : 𝒳 → StdSimplex ℝ L) (htar : ∀ n : Fin N, fTar (x n) = StdSimplex.single (y n)) :
    empKDRisk x fTar fStu = empCrossEntropyRisk x y fStu := by
  rw [empKDRisk_def, empCrossEntropyRisk_def]; congr 1
  exact Finset.sum_congr rfl fun n _ ↦ by rw [htar n]

/-- Self-distillation KD risk equals the sample-average target Shannon entropy. -/
@[simp, grind =]
theorem empKDRisk_self (x : Fin N → 𝒳) (fTar : 𝒳 → StdSimplex ℝ L) :
    empKDRisk x fTar fTar = (N : ℝ)⁻¹ * ∑ n : Fin N, simplexEntropy (fTar (x n)) := by
  rw [empKDRisk_eq_avg_simplexCrossEntropy]; simp

/-- KL decomposition of `empKDRisk` into average target entropy plus average KL divergence. -/
theorem empKDRisk_eq_avg_entropy_add_kl (x : Fin N → 𝒳) {fTar fStu : 𝒳 → StdSimplex ℝ L}
    (hsupp : ∀ (n : Fin N) (c : L), (fStu (x n)).weights c = 0 → (fTar (x n)).weights c = 0) :
    empKDRisk x fTar fStu =
      (N : ℝ)⁻¹ * (∑ n : Fin N, simplexEntropy (fTar (x n))) +
        (N : ℝ)⁻¹ * ∑ n : Fin N, simplexKLDiv (fTar (x n)) (fStu (x n)) := by
  rw [empKDRisk_eq_avg_simplexCrossEntropy, ← mul_add, ← Finset.sum_add_distrib]; congr 1
  exact Finset.sum_congr rfl fun n _ ↦ simplexCrossEntropy_eq_add_simplexKLDiv (hsupp n)

/-- Matching the target distribution pointwise minimizes `empKDRisk`. -/
theorem empKDRisk_self_le (x : Fin N → 𝒳) {fTar fStu : 𝒳 → StdSimplex ℝ L}
    (hsupp : ∀ (n : Fin N) (c : L), (fStu (x n)).weights c = 0 → (fTar (x n)).weights c = 0) :
    empKDRisk x fTar fTar ≤ empKDRisk x fTar fStu := by
  rw [empKDRisk_self, empKDRisk_eq_avg_entropy_add_kl x hsupp]
  linarith [mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun n (_ : n ∈ Finset.univ) ↦ simplexKLDiv_nonneg (hsupp n))]

/-- On a nonempty dataset, `empKDRisk` attains its target minimum iff `fStu` agrees with `fTar` on
every training input. -/
theorem empKDRisk_eq_self_iff [NeZero N] (x : Fin N → 𝒳) {fTar fStu : 𝒳 → StdSimplex ℝ L}
    (hsupp : ∀ (n : Fin N) (c : L), (fStu (x n)).weights c = 0 → (fTar (x n)).weights c = 0) :
    empKDRisk x fTar fStu = empKDRisk x fTar fTar ↔ ∀ n : Fin N, fStu (x n) = fTar (x n) := by
  rw [empKDRisk_eq_avg_entropy_add_kl x hsupp, empKDRisk_self]
  have hNpos : (0 : ℝ) < (N : ℝ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N)))
  have hcancel : (N : ℝ)⁻¹ * (∑ n : Fin N, simplexEntropy (fTar (x n))) +
      (N : ℝ)⁻¹ * (∑ n : Fin N, simplexKLDiv (fTar (x n)) (fStu (x n))) =
      (N : ℝ)⁻¹ * ∑ n : Fin N, simplexEntropy (fTar (x n)) ↔
      (∑ n : Fin N, simplexKLDiv (fTar (x n)) (fStu (x n))) = 0 :=
    ⟨fun h ↦ (mul_eq_zero.1 (by
        linarith : (N : ℝ)⁻¹ * ∑ n : Fin N, simplexKLDiv (fTar (x n)) (fStu (x n)) = 0
      )).resolve_left hNpos.ne',
      fun h ↦ by rw [h, mul_zero, add_zero]⟩
  rw [hcancel, Finset.sum_eq_zero_iff_of_nonneg fun n _ ↦ simplexKLDiv_nonneg (hsupp n)]
  exact ⟨fun h n ↦ ((simplexKLDiv_eq_zero_iff (hsupp n)).1 (h n (Finset.mem_univ n))).symm,
    fun h n _ ↦ by simp [h n]⟩

/-- Convex mixture target $\frac{1}{1 + \gamma}\mathbf{e}(y) + \frac{\gamma}{1 + \gamma} P^t \in
\Delta^L$ for $\gamma \ge 0$. -/
def kdMixtureTarget (γ : ℝ) (hγ : 0 ≤ γ) (y : L) (pTar : StdSimplex ℝ L) : StdSimplex ℝ L where
  weights := Finsupp.equivFunOnFinite.symm fun c ↦
    (1 + γ)⁻¹ * (StdSimplex.single (R := ℝ) y).weights c + (γ / (1 + γ)) * pTar.weights c
  nonneg c := by
    have h1 : 0 < 1 + γ := by linarith
    simpa using add_nonneg (mul_nonneg (inv_nonneg.2 h1.le)
      ((StdSimplex.single (R := ℝ) y).weights_nonneg c))
      (mul_nonneg (div_nonneg hγ h1.le) (pTar.weights_nonneg c))
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    have h1 : 1 + γ ≠ 0 := by linarith
    have htot : (∑ c : L, ((1 + γ)⁻¹ * (StdSimplex.single (R := ℝ) y).weights c +
        (γ / (1 + γ)) * pTar.weights c)) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        (StdSimplex.single (R := ℝ) y).total_of_fintype, pTar.total_of_fintype]
      field_simp [h1]
    simpa using htot

@[simp, grind =]
lemma weights_kdMixtureTarget_apply (γ : ℝ) (hγ : 0 ≤ γ) (y : L) (pTar : StdSimplex ℝ L) (c : L) :
    (kdMixtureTarget γ hγ y pTar).weights c =
      (1 + γ)⁻¹ * (StdSimplex.single (R := ℝ) y).weights c + (γ / (1 + γ)) * pTar.weights c := by
  simp [kdMixtureTarget]

/-- Combined student distillation objective `kdCombinedLoss` is nonnegative whenever $\gamma \ge
0$. -/
theorem kdCombinedLoss_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (x : Fin N → 𝒳) (y : Fin N → L)
    (fTar fStu : 𝒳 → StdSimplex ℝ L) : 0 ≤ kdCombinedLoss γ x y fTar fStu := by
  rw [kdCombinedLoss_def]
  exact add_nonneg (empCrossEntropyRisk_nonneg x y fStu)
    (mul_nonneg hγ (empKDRisk_nonneg x fTar fStu))

/-- Mixture cross-entropy representation of `kdCombinedLoss` against `kdMixtureTarget`. -/
theorem kdCombinedLoss_eq_mul_avg_mixture_crossEntropy {γ : ℝ} (hγ : 0 ≤ γ) (x : Fin N → 𝒳)
    (y : Fin N → L) (fTar fStu : 𝒳 → StdSimplex ℝ L) :
    kdCombinedLoss γ x y fTar fStu = (1 + γ) * ((N : ℝ)⁻¹ * ∑ n : Fin N,
      simplexCrossEntropy (kdMixtureTarget γ hγ (y n) (fTar (x n))) (fStu (x n))) := by
  have h1 : 1 + γ ≠ 0 := by linarith
  rw [kdCombinedLoss_def, empCrossEntropyRisk_eq_avg_simplexCrossEntropy,
    empKDRisk_eq_avg_simplexCrossEntropy]
  have hpt : ∀ n : Fin N,
      simplexCrossEntropy (StdSimplex.single (y n)) (fStu (x n)) +
        γ * simplexCrossEntropy (fTar (x n)) (fStu (x n)) =
        (1 + γ) * simplexCrossEntropy (kdMixtureTarget γ hγ (y n) (fTar (x n))) (fStu (x n)) := by
    intro n
    simp only [simplexCrossEntropy_def, weights_kdMixtureTarget_apply]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by field_simp [h1]; ring
  have hlin :
      (N : ℝ)⁻¹ * (∑ n : Fin N, simplexCrossEntropy (StdSimplex.single (y n)) (fStu (x n))) +
      γ * ((N : ℝ)⁻¹ * ∑ n : Fin N, simplexCrossEntropy (fTar (x n)) (fStu (x n))) =
      (N : ℝ)⁻¹ * ∑ n : Fin N, (simplexCrossEntropy (StdSimplex.single (y n)) (fStu (x n)) +
        γ * simplexCrossEntropy (fTar (x n)) (fStu (x n))) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  rw [hlin, Finset.sum_congr rfl fun n _ ↦ hpt n, ← Finset.mul_sum]; ring

/-- In zero-shot KD where class `c₀` is omitted from student labels (`∀ n, y n ≠ c₀`), every
one-hot target assigns zero weight to `c₀`, whereas `tempSoftmax` assigns strictly positive weight.
-/
theorem zeroShot_omitted_class_single_zero_and_tempSoftmax_pos [Nonempty L] (x : Fin N → 𝒳)
    {y : Fin N → L} {c₀ : L} (homit : ∀ n : Fin N, y n ≠ c₀) (T : ℝ) (logits : 𝒳 → L → ℝ)
    (n : Fin N) :
    (StdSimplex.single (R := ℝ) (y n)).weights c₀ = 0 ∧
      0 < (tempSoftmax T logits (x n)).weights c₀ := by
  classical
  exact ⟨by simp [StdSimplex.weights_single, Ne.symm (homit n)],
    weights_tempSoftmax_pos T logits (x n) c₀⟩

end FiniteEmpirical

/-- Concrete three-class BCPD vector $[0.30, 0.68, 0.02] \in \Delta^{\mathrm{Fin}\,3}$ for a class-1
sample when class `0` is omitted from the student's dataset. -/
def zeroShotExampleBCPD : StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![(30 : ℝ) / 100, 68 / 100, 2 / 100]
  nonneg c := by fin_cases c <;> norm_num
  total := by rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]; norm_num

@[simp, grind =]
lemma weights_zeroShotExampleBCPD_apply (c : Fin 3) :
    zeroShotExampleBCPD.weights c = ![(30 : ℝ) / 100, 68 / 100, 2 / 100] c := by
  simp [zeroShotExampleBCPD]

/-- `zeroShotExampleBCPD` assigns probability $0.30 > 0$ to omitted class `0` while predicting class
`1` under `argmaxPredictor`, whereas the one-hot vector $[0, 1, 0]$ assigns $0$ to class `0`. -/
theorem zeroShotExampleBCPD_properties :
    zeroShotExampleBCPD.weights 0 = 30 / 100 ∧
      zeroShotExampleBCPD.weights 1 = 68 / 100 ∧
      zeroShotExampleBCPD.weights 2 = 2 / 100 ∧
      0 < zeroShotExampleBCPD.weights 0 ∧
      (StdSimplex.single (R := ℝ) (1 : Fin 3)).weights 0 = 0 ∧
      argmaxPredictor (fun _ : Unit ↦ zeroShotExampleBCPD) () = 1 := by
  refine ⟨by simp, by simp, by simp, by norm_num, by simp [StdSimplex.weights_single], ?_⟩
  have hpred := (isArgmaxPredictor_iff _ _).1
    (isArgmaxPredictor_argmaxPredictor (fun _ : Unit ↦ zeroShotExampleBCPD)) () 1
  generalize hc : argmaxPredictor (fun _ : Unit ↦ zeroShotExampleBCPD) () = c at hpred ⊢
  fin_cases c
  · norm_num at hpred
  · rfl
  · norm_num at hpred

end EmpiricalKDAndZeroShot

end Papers.arxiv_2401_08732

end
