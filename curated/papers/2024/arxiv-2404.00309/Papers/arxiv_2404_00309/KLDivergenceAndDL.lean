module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Meng He, Chuan Huang, Hengtao He,
   Shenghui Song, Jun Zhang, Khaled B. Letaief, "Model-Driven Deep Learning for Distributed
   Detection with Binary Quantization", arXiv:2404.00309 (v1), https://arxiv.org/abs/2404.00309v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Softmax.Basic
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2404_00309.MeanFusion

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kullback-Leibler Divergence, Model-Driven Deep Learning, and Gaussian Model

Formalization of Section IV (`\label{sec:DL_Opt}`, Proposition 2 `\label{prop:KL_diverngence}`,
eqs. `\label{eq:loss_func_quantizer}`–`\label{eq:approximate_KL_divergence}`), Appendix D, and
Section V of Guo et al.
(`arXiv:2404.00309v1`).

## Main declarations

* `Papers.arxiv_2404_00309.binomialPointMass`, `Papers.arxiv_2404_00309.meanMarginalProb`,
  `Papers.arxiv_2404_00309.truePosteriorProb`, `Papers.arxiv_2404_00309.truePosteriorMeasure`,
  `Papers.arxiv_2404_00309.posteriorApproxKernel`: binomial point mass $p^k(H_n)$, marginal
  $p(\bar{u} = k/K)$, Bayesian posterior $p(H_n \mid \bar{u} = k/K)$, and approximator kernel.
* `Papers.arxiv_2404_00309.expectedPosteriorKL`, `Papers.arxiv_2404_00309.binaryAvgKLDiv`,
  `Papers.arxiv_2404_00309.expectedPosteriorKL_eq_binaryAvgKLDiv`,
  `Papers.arxiv_2404_00309.binaryAvgKLDiv_nonneg`,
  `Papers.arxiv_2404_00309.binaryAvgKLDiv_eq_zero_iff`: expected posterior KL divergence,
  closed-form $D_{KL}^{\mathrm{binary}}$ (Proposition 2), Gibbs' inequality, and zero-KL iff.
* `Papers.arxiv_2404_00309.approxPosteriorDecisionRule`,
  `Papers.arxiv_2404_00309.approxPosteriorDetectorKernel`,
  `Papers.arxiv_2404_00309.meanDetectionErrorProb_approxPosteriorDetector_eq_min`: decision rule
  $\hat{H}_\Theta(\bar{u}) = \arg\max_H F_\Theta(H \mid \bar{u})$ and MAPDEP optimality at zero KL.
* `Papers.arxiv_2404_00309.mlpProbabilityController`,
  `Papers.arxiv_2404_00309.mlpPosteriorApproximator`, `Papers.arxiv_2404_00309.quantizerLoss`,
  `Papers.arxiv_2404_00309.empiricalBatchGamma`, `Papers.arxiv_2404_00309.empiricalBatchMAPDEP`,
  `Papers.arxiv_2404_00309.empiricalBatchKLDiv`: MLP probability controller and posterior
  approximator (on `NeuralNetwork.ANNChain`, `Real.sigmoid`, and `InformationTheory.softmax`)
  and empirical batch training losses.
* `Papers.arxiv_2404_00309.gaussianHypothesisLaw`, `Papers.arxiv_2404_00309.gaussianSNR`,
  `Papers.arxiv_2404_00309.gaussianHypothesisLaw_eq_withDensity`,
  `Papers.arxiv_2404_00309.exists_endToEnd_gaussian_dl_witness`: Gaussian model and witness.

## Source correspondence

* `\label{prop:KL_diverngence}`, `\label{append:proof_KL_divergence}`:
  `binomialPointMass`, `meanMarginalProb`, `truePosteriorProb`, `truePosteriorMeasure`,
  `posteriorApproxKernel`, `expectedPosteriorKL`, `binaryAvgKLDiv`,
  `expectedPosteriorKL_eq_binaryAvgKLDiv`, `binaryAvgKLDiv_nonneg`, `binaryAvgKLDiv_eq_zero_iff`.
* `\label{sec:DL_Opt}`, `\label{eq:loss_func_quantizer}`–`\label{eq:approximate_KL_divergence}`:
  `approxPosteriorDecisionRule`, `approxPosteriorDetectorKernel`, `mlpProbabilityController`,
  `mlpPosteriorApproximator`, `quantizerLoss`, `empiricalBatchGamma`, `empiricalBatchMAPDEP`,
  `empiricalBatchKLDiv`.
* `\label{sec:simulation}`: `gaussianHypothesisLaw`, `gaussianSNR`,
  `gaussianHypothesisLaw_eq_withDensity`, `exists_endToEnd_gaussian_dl_witness`.

## Formalization notes

* Eq. `\label{eq:approximate_gamma_phi}` writes $\gamma_{\Phi,n} = \sum_{t=1}^B G_\Phi(x_{t,n})$
  without the $1 / B$ normalization factor; `empiricalBatchGamma` includes $1 / B$.
* Eqs. `\label{eq:loss_func_quantizer}` and `\label{eq:approximate_loss_phi}` repeat a stray `p`
  before `(1 - \gamma)^{K-k}`; eqs. `\label{eq:KL_divergence}` and
  `\label{eq:approximate_KL_divergence}` write $F_\Theta(H_n \mid \bar{u})$ for $\bar{u} = k / K$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2404_00309

/-! ### Bayesian posterior and average KL divergence (Proposition 2) -/

section AverageKLDivergence

private lemma clampUnitInterval_coe_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((⟨max 0 (min 1 x), le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩ :
      unitInterval) : ℝ) = x := by
  simp [min_eq_right hx.2, max_eq_right hx.1]

private lemma bernoulli_real_singleton (p : unitInterval) (x : Fin 2) :
    (ProbabilityTheory.bernoulliMeasure (0 : Fin 2) 1 p).real {x} =
      if x = 0 then (p : ℝ) else 1 - (p : ℝ) := by
  fin_cases x
  · exact ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem p
      (MeasurableSet.singleton 0) rfl (by decide)
  · exact ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem p
      (MeasurableSet.singleton 1) (by decide) rfl

/-- Conditional binomial probability mass
$p^k(H_n) = \binom{K}{k} \gamma(H_n)^k (1 - \gamma(H_n))^{K - k}$. -/
noncomputable def binomialPointMass (K : ℕ) (γ : Fin 2 → ℝ) (k : ℕ) (n : Fin 2) : ℝ :=
  (Nat.choose K k : ℝ) * γ n ^ k * (1 - γ n) ^ (K - k)

theorem binomialPointMass_def (K : ℕ) (γ : Fin 2 → ℝ) (k : ℕ) (n : Fin 2) :
    binomialPointMass K γ k n = (Nat.choose K k : ℝ) * γ n ^ k * (1 - γ n) ^ (K - k) := rfl

@[simp]
theorem binomialPointMass_nonneg {γ : Fin 2 → ℝ} {n : Fin 2}
    (hγ : γ n ∈ Set.Icc (0 : ℝ) 1) (K k : ℕ) : 0 ≤ binomialPointMass K γ k n := by
  rw [binomialPointMass_def]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hγ.1 k))
    (pow_nonneg (sub_nonneg.mpr hγ.2) (K - k))

/-- Total binomial probability mass over $k \in \{0, \dots, K\}$ equals $1$. -/
theorem sum_binomialPointMass_eq_one (γ : Fin 2 → ℝ) (n : Fin 2) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), binomialPointMass K γ k n = 1 := by
  have hpow := add_pow (γ n) (1 - γ n) K
  rw [add_sub_cancel, one_pow] at hpow
  rw [hpow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [binomialPointMass_def]; ring

/-- Marginal probability $p(\bar{u} = k/K) = \sum_{n=0}^1 \pi_n p^k(H_n)$ of observing
empirical average $\bar{u} = k/K$. -/
noncomputable def meanMarginalProb (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    (γ : Fin 2 → ℝ) (k : ℕ) : ℝ :=
  ∑ n : Fin 2, priorProb π n * binomialPointMass K γ k n

theorem meanMarginalProb_def (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    (γ : Fin 2 → ℝ) (k : ℕ) :
    meanMarginalProb π K γ k = ∑ n : Fin 2, priorProb π n * binomialPointMass K γ k n := rfl

theorem meanMarginalProb_eq_add (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    (γ : Fin 2 → ℝ) (k : ℕ) :
    meanMarginalProb π K γ k =
      priorProb π 0 * binomialPointMass K γ k 0 +
        priorProb π 1 * binomialPointMass K γ k 1 := by
  rw [meanMarginalProb_def, Fin.sum_univ_two]

@[simp]
theorem meanMarginalProb_nonneg (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    {γ : Fin 2 → ℝ} (hγ : ∀ n : Fin 2, γ n ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    0 ≤ meanMarginalProb π K γ k :=
  Finset.sum_nonneg fun n _ ↦
    mul_nonneg (priorProb_nonneg π n) (binomialPointMass_nonneg (hγ n) K k)

/-- Total marginal probability $\sum_{k=0}^K p(\bar{u} = k/K)$ equals $1$. -/
theorem sum_meanMarginalProb_eq_one (π : ProbabilityMeasure (Fin 2)) (K : ℕ) (γ : Fin 2 → ℝ) :
    ∑ k ∈ Finset.range (K + 1), meanMarginalProb π K γ k = 1 := by
  simp_rw [meanMarginalProb_def]
  rw [Finset.sum_comm]
  have hinner : ∀ n : Fin 2,
      (∑ k ∈ Finset.range (K + 1), priorProb π n * binomialPointMass K γ k n) =
        priorProb π n := fun n ↦ by
    rw [← Finset.mul_sum, sum_binomialPointMass_eq_one γ n K, mul_one]
  simp_rw [hinner, Fin.sum_univ_two, priorProb_zero_add_one]

/-- True Bayesian posterior probability
$p(H_n \mid \bar{u} = k/K) = \frac{\pi_n p^k(H_n)}{\sum_{m=0}^1 \pi_m p^k(H_m)}$. -/
noncomputable def truePosteriorProb (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    (γ : Fin 2 → ℝ) (k : ℕ) (n : Fin 2) : ℝ :=
  (priorProb π n * binomialPointMass K γ k n) / meanMarginalProb π K γ k

theorem truePosteriorProb_def (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    (γ : Fin 2 → ℝ) (k : ℕ) (n : Fin 2) :
    truePosteriorProb π K γ k n =
      (priorProb π n * binomialPointMass K γ k n) / meanMarginalProb π K γ k := rfl

@[simp]
theorem truePosteriorProb_nonneg (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    {γ : Fin 2 → ℝ} (hγ : ∀ m : Fin 2, γ m ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) (n : Fin 2) :
    0 ≤ truePosteriorProb π K γ k n :=
  div_nonneg (mul_nonneg (priorProb_nonneg π n) (binomialPointMass_nonneg (hγ n) K k))
    (meanMarginalProb_nonneg π K hγ k)

/-- Posterior probabilities across hypotheses sum to $1$ whenever $p(\bar{u} = k/K) > 0$. -/
theorem sum_truePosteriorProb_eq_one (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    (γ : Fin 2 → ℝ) (k : ℕ) (hpos : 0 < meanMarginalProb π K γ k) :
    ∑ n : Fin 2, truePosteriorProb π K γ k n = 1 := by
  simp_rw [truePosteriorProb_def, ← Finset.sum_div, ← meanMarginalProb_def]
  exact div_self hpos.ne'

theorem truePosteriorProb_le_one (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    {γ : Fin 2 → ℝ} (hγ : ∀ m : Fin 2, γ m ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) (n : Fin 2) :
    truePosteriorProb π K γ k n ≤ 1 := by
  by_cases hpos : 0 < meanMarginalProb π K γ k
  · have hsum := sum_truePosteriorProb_eq_one π K γ k hpos
    have hle : truePosteriorProb π K γ k n ≤ ∑ m : Fin 2, truePosteriorProb π K γ k m :=
      Finset.single_le_sum (fun m _ ↦ truePosteriorProb_nonneg π K hγ k m) (Finset.mem_univ n)
    linarith
  · rw [truePosteriorProb_def,
      le_antisymm (not_lt.mp hpos) (meanMarginalProb_nonneg π K hγ k), div_zero]
    exact zero_le_one

theorem truePosteriorProb_mem_Icc (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    {γ : Fin 2 → ℝ} (hγ : ∀ m : Fin 2, γ m ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) (n : Fin 2) :
    truePosteriorProb π K γ k n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨truePosteriorProb_nonneg π K hγ k n, truePosteriorProb_le_one π K hγ k n⟩

/-- True Bayesian posterior distribution $p(H \mid \bar{u} = k/K)$ on $\mathrm{Fin}\ 2$,
represented as a Bernoulli measure assigning mass $p(H_0 \mid \bar{u} = k/K)$ to `0` and
$p(H_1 \mid \bar{u} = k/K)$ to `1`. -/
noncomputable def truePosteriorMeasure (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    (γ : Fin 2 → ℝ) (k : ℕ) : Measure (Fin 2) :=
  ProbabilityTheory.bernoulliMeasure (0 : Fin 2) 1
    ⟨max 0 (min 1 (truePosteriorProb π K γ k 0)),
      le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩

theorem truePosteriorMeasure_def (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    (γ : Fin 2 → ℝ) (k : ℕ) :
    truePosteriorMeasure π K γ k =
      ProbabilityTheory.bernoulliMeasure (0 : Fin 2) 1
        ⟨max 0 (min 1 (truePosteriorProb π K γ k 0)),
          le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩ := rfl

instance instIsProbabilityMeasureTruePosteriorMeasure (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    (γ : Fin 2 → ℝ) (k : ℕ) : IsProbabilityMeasure (truePosteriorMeasure π K γ k) := by
  rw [truePosteriorMeasure_def]; infer_instance

theorem truePosteriorMeasure_real_singleton (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    {γ : Fin 2 → ℝ} (hγ : ∀ m : Fin 2, γ m ∈ Set.Icc (0 : ℝ) 1) (k : ℕ)
    (hpos : 0 < meanMarginalProb π K γ k) (n : Fin 2) :
    (truePosteriorMeasure π K γ k).real {n} = truePosteriorProb π K γ k n := by
  rw [truePosteriorMeasure_def, bernoulli_real_singleton]
  have hmem := truePosteriorProb_mem_Icc π K hγ k 0
  have hsum := (Fin.sum_univ_two (truePosteriorProb π K γ k)).symm.trans
    (sum_truePosteriorProb_eq_one π K γ k hpos)
  rw [clampUnitInterval_coe_eq hmem]
  rcases (by fin_cases n <;> simp : n = 0 ∨ n = 1) with rfl | rfl
  · simp
  · simp only [Fin.reduceEq, ↓reduceIte]; linarith

private lemma eq_zero_of_add_eq_zero_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 0) : a = 0 ∧ b = 0 :=
  ⟨by linarith, by linarith⟩

/-- Markov kernel representation of the posterior approximator $F(H \mid \bar{u})$ on
$\mathrm{Fin}\ 2$. -/
noncomputable def posteriorApproxKernel (F : ℝ → Fin 2 → ℝ) (hF_meas : Measurable F)
    (hF0 : ∀ u n, 0 ≤ F u n) (hF1 : ∀ u, ∑ n : Fin 2, F u n = 1) :
    Kernel ℝ (Fin 2) where
  toFun u := ProbabilityTheory.bernoulliMeasure (0 : Fin 2) 1
    ⟨F u 0, ⟨hF0 u 0, by have h := (Fin.sum_univ_two (F u)).symm.trans (hF1 u); linarith [hF0 u 1]⟩⟩
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp only [ProbabilityTheory.bernoulliMeasure_def, add_apply, smul_apply,
      Measure.dirac_apply' _ hs]
    have hp : Measurable fun u ↦ (⟨F u 0, ⟨hF0 u 0, by
        have h := (Fin.sum_univ_two (F u)).symm.trans (hF1 u)
        linarith [hF0 u 1]⟩⟩ : unitInterval) :=
      ((measurable_pi_apply 0).comp hF_meas).subtype_mk
    fun_prop

@[grind =]
theorem posteriorApproxKernel_apply (F : ℝ → Fin 2 → ℝ) (hF_meas : Measurable F)
    (hF0 : ∀ u n, 0 ≤ F u n) (hF1 : ∀ u, ∑ n : Fin 2, F u n = 1) (u : ℝ) :
    posteriorApproxKernel F hF_meas hF0 hF1 u =
      ProbabilityTheory.bernoulliMeasure (0 : Fin 2) 1 ⟨F u 0, ⟨hF0 u 0, by
        have h := (Fin.sum_univ_two (F u)).symm.trans (hF1 u); linarith [hF0 u 1]⟩⟩ := rfl

instance instIsMarkovKernelPosteriorApproxKernel (F : ℝ → Fin 2 → ℝ)
    (hF_meas : Measurable F) (hF0 : ∀ u n, 0 ≤ F u n)
    (hF1 : ∀ u, ∑ n : Fin 2, F u n = 1) :
    IsMarkovKernel (posteriorApproxKernel F hF_meas hF0 hF1) :=
  ⟨fun u ↦ by rw [posteriorApproxKernel_apply]; infer_instance⟩

@[simp, grind =]
theorem posteriorApproxKernel_real_singleton (F : ℝ → Fin 2 → ℝ) (hF_meas : Measurable F)
    (hF0 : ∀ u n, 0 ≤ F u n) (hF1 : ∀ u, ∑ n : Fin 2, F u n = 1) (u : ℝ) (n : Fin 2) :
    (posteriorApproxKernel F hF_meas hF0 hF1 u).real {n} = F u n := by
  rw [posteriorApproxKernel_apply, bernoulli_real_singleton]
  have hsum := (Fin.sum_univ_two (F u)).symm.trans (hF1 u)
  rcases (by fin_cases n <;> simp : n = 0 ∨ n = 1) with rfl | rfl
  · simp
  · simp only [Fin.reduceEq, ↓reduceIte]
    change 1 - F u 0 = F u 1; linarith

/-- Expected posterior KL divergence
$\mathbb{E}_{\bar{u}}[D_{KL}(p(H \mid \bar{u}) \parallel F(H \mid \bar{u}))]$ over the
empirical average grid $\{k / K : 0 \le k \le K\}$. -/
noncomputable def expectedPosteriorKL (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    (γ : Fin 2 → ℝ) (F : ℝ → Fin 2 → ℝ) (hF_meas : Measurable F)
    (hF0 : ∀ u n, 0 ≤ F u n) (hF1 : ∀ u, ∑ n : Fin 2, F u n = 1) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (K + 1), ENNReal.ofReal (meanMarginalProb π K γ k) *
    InformationTheory.klDiv (truePosteriorMeasure π K γ k)
      (posteriorApproxKernel F hF_meas hF0 hF1 (meanGridPoint K k))

theorem expectedPosteriorKL_def (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    (γ : Fin 2 → ℝ) (F : ℝ → Fin 2 → ℝ) (hF_meas : Measurable F)
    (hF0 : ∀ u n, 0 ≤ F u n) (hF1 : ∀ u, ∑ n : Fin 2, F u n = 1) :
    expectedPosteriorKL π K γ F hF_meas hF0 hF1 =
      ∑ k ∈ Finset.range (K + 1), ENNReal.ofReal (meanMarginalProb π K γ k) *
        InformationTheory.klDiv (truePosteriorMeasure π K γ k)
          (posteriorApproxKernel F hF_meas hF0 hF1 (meanGridPoint K k)) := rfl

private noncomputable def klGridTerm (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    (γ : Fin 2 → ℝ) (F : ℝ → Fin 2 → ℝ) (k : ℕ) : ℝ :=
  ∑ n : Fin 2, priorProb π n * binomialPointMass K γ k n *
    Real.log ((priorProb π n * binomialPointMass K γ k n) /
      (F (meanGridPoint K k) n * meanMarginalProb π K γ k))

/-- Closed-form binary average KL divergence:
$$D_{KL}^{\mathrm{binary}} = \sum_{n=0}^1 \sum_{k=0}^K \pi_n p^k(H_n)
  \log \frac{\pi_n p^k(H_n)}{F(H_n \mid k/K) \sum_{m=0}^1 \pi_m p^k(H_m)}.$$ -/
noncomputable def binaryAvgKLDiv (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    (γ : Fin 2 → ℝ) (F : ℝ → Fin 2 → ℝ) : ℝ :=
  ∑ n : Fin 2, ∑ k ∈ Finset.range (K + 1),
    priorProb π n * binomialPointMass K γ k n *
      Real.log ((priorProb π n * binomialPointMass K γ k n) /
        (F (meanGridPoint K k) n * meanMarginalProb π K γ k))

theorem binaryAvgKLDiv_def (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    (γ : Fin 2 → ℝ) (F : ℝ → Fin 2 → ℝ) :
    binaryAvgKLDiv π K γ F =
      ∑ n : Fin 2, ∑ k ∈ Finset.range (K + 1),
        priorProb π n * binomialPointMass K γ k n *
          Real.log ((priorProb π n * binomialPointMass K γ k n) /
            (F (meanGridPoint K k) n * meanMarginalProb π K γ k)) := rfl

private lemma binaryAvgKLDiv_eq_sum_klGridTerm (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    (γ : Fin 2 → ℝ) (F : ℝ → Fin 2 → ℝ) :
    binaryAvgKLDiv π K γ F = ∑ k ∈ Finset.range (K + 1), klGridTerm π K γ F k := by
  rw [binaryAvgKLDiv_def, Finset.sum_comm]; rfl

private lemma bernoulli_ac_of_support {p q : unitInterval}
    (hsupp : ∀ x : Fin 2,
      0 < (ProbabilityTheory.bernoulliMeasure (0 : Fin 2) 1 p).real {x} →
        0 < (ProbabilityTheory.bernoulliMeasure (0 : Fin 2) 1 q).real {x}) :
    ProbabilityTheory.bernoulliMeasure (0 : Fin 2) 1 p ≪
      ProbabilityTheory.bernoulliMeasure (0 : Fin 2) 1 q := by
  let μ := ProbabilityTheory.bernoulliMeasure (0 : Fin 2) 1 p
  let ν := ProbabilityTheory.bernoulliMeasure (0 : Fin 2) 1 q
  refine Measure.AbsolutelyContinuous.mk fun s _ hνs ↦ ?_
  have hμ_sing : ∀ x : Fin 2, x ∈ s → μ {x} = 0 := fun x hxs ↦ by
    have hq0 : ν.real {x} = 0 := by
      rw [measureReal_def,
        le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hxs)).trans_eq hνs) bot_le,
        ENNReal.toReal_zero]
    have hp0 : μ.real {x} = 0 := by
      by_contra hne
      have hpos := hsupp x (lt_of_le_of_ne measureReal_nonneg (Ne.symm hne))
      linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {x}), ← measureReal_def, hp0, ENNReal.ofReal_zero]
  by_cases hs0 : (0 : Fin 2) ∈ s <;> by_cases hs1 : (1 : Fin 2) ∈ s
  · exact measure_mono_null (fun x _ ↦ by fin_cases x <;> simp)
      (measure_union_null (hμ_sing 0 hs0) (hμ_sing 1 hs1))
  · exact (by ext x; fin_cases x <;> simp [hs0, hs1] : s = {0}) ▸ hμ_sing 0 hs0
  · exact (by ext x; fin_cases x <;> simp [hs0, hs1] : s = {1}) ▸ hμ_sing 1 hs1
  · rw [(by ext x; fin_cases x <;> simp [hs0, hs1] : s = ∅), measure_empty]

private lemma bernoulli_klDiv_eq {p q : unitInterval}
    (h0 : 0 < (p : ℝ) → 0 < (q : ℝ)) (h1 : 0 < 1 - (p : ℝ) → 0 < 1 - (q : ℝ)) :
    let I : ℝ :=
      (p : ℝ) * Real.log ((p : ℝ) / (q : ℝ)) +
        (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - (q : ℝ)))
    0 ≤ I ∧
      InformationTheory.klDiv (ProbabilityTheory.bernoulliMeasure (0 : Fin 2) 1 p)
        (ProbabilityTheory.bernoulliMeasure (0 : Fin 2) 1 q) = ENNReal.ofReal I := by
  let μ := ProbabilityTheory.bernoulliMeasure (0 : Fin 2) 1 p
  let ν := ProbabilityTheory.bernoulliMeasure (0 : Fin 2) 1 q
  have hsupp : ∀ x : Fin 2, 0 < μ.real {x} → 0 < ν.real {x} := fun x hx ↦ by
    fin_cases x
    · simpa [μ, ν, bernoulli_real_singleton] using
        h0 (by simpa [μ, bernoulli_real_singleton] using hx)
    · simpa [μ, ν, bernoulli_real_singleton] using
        h1 (by simpa [μ, bernoulli_real_singleton] using hx)
  have hμν : μ ≪ ν := bernoulli_ac_of_support hsupp
  have hint : Integrable (llr μ ν) μ := ProbabilityTheory.integrable_bernoulliMeasure 0 1 p _
  have hnonneg : 0 ≤ ∫ x, llr μ ν x ∂μ := by
    have h := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hμν hint
    rw [probReal_univ, probReal_univ] at h; linarith
  have hkl : InformationTheory.klDiv μ ν = ENNReal.ofReal (∫ x, llr μ ν x ∂μ) := by
    rw [InformationTheory.klDiv_of_ac_of_integrable hμν hint]; simp [probReal_univ]
  have hterm : ∀ x : Fin 2, μ.real {x} * llr μ ν x =
      μ.real {x} * Real.log (μ.real {x} / ν.real {x}) := fun x ↦ by
    by_cases hpx : μ.real {x} = 0
    · simp [hpx]
    · have hνpos : 0 < ν.real {x} :=
        hsupp x (lt_of_le_of_ne measureReal_nonneg (Ne.symm hpx))
      have hsing : μ {x} = μ.rnDeriv ν x * ν {x} := by
        conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ ν hμν]
        rw [withDensity_apply' _ {x}, lintegral_singleton]
      have hmul : (μ.rnDeriv ν x).toReal * ν.real {x} = μ.real {x} := by
        rw [measureReal_def, measureReal_def, ← ENNReal.toReal_mul, ← hsing]
      rw [llr_def]; dsimp only; rw [eq_div_of_mul_eq hνpos.ne' hmul]
  have hint_eq : (∫ x, llr μ ν x ∂μ) =
      (p : ℝ) * Real.log ((p : ℝ) / (q : ℝ)) +
        (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - (q : ℝ))) := by
    rw [ProbabilityTheory.integral_bernoulliMeasure 0 1 p (llr μ ν)]
    simp only [smul_eq_mul]
    have h0' := hterm 0; have h1' := hterm 1
    simp only [μ, ν, bernoulli_real_singleton, ↓reduceIte, Fin.reduceEq] at h0' h1'
    rw [h0', h1']
  exact ⟨hint_eq ▸ hnonneg, hint_eq ▸ hkl⟩

private lemma klGridTerm_eq_zero_of_marginal_eq_zero (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    {γ : Fin 2 → ℝ} (hγ : ∀ n : Fin 2, γ n ∈ Set.Icc (0 : ℝ) 1)
    (F : ℝ → Fin 2 → ℝ) (k : ℕ) (hM0 : meanMarginalProb π K γ k = 0) :
    klGridTerm π K γ F k = 0 := by
  have hz := eq_zero_of_add_eq_zero_of_nonneg
    (mul_nonneg (priorProb_nonneg π 0) (binomialPointMass_nonneg (hγ 0) K k))
    (mul_nonneg (priorProb_nonneg π 1) (binomialPointMass_nonneg (hγ 1) K k))
    ((meanMarginalProb_eq_add π K γ k).symm.trans hM0)
  dsimp only [klGridTerm]; rw [Fin.sum_univ_two, hz.1, hz.2]; simp

private lemma kTerm_klDiv_eq (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    {γ : Fin 2 → ℝ} (hγ : ∀ n : Fin 2, γ n ∈ Set.Icc (0 : ℝ) 1)
    (F : ℝ → Fin 2 → ℝ) (hF0 : ∀ u n, 0 ≤ F u n) (hF1 : ∀ u, ∑ n : Fin 2, F u n = 1)
    {k : ℕ}
    (hsupp : ∀ n : Fin 2,
      0 < priorProb π n * binomialPointMass K γ k n → 0 < F (meanGridPoint K k) n) :
    0 ≤ klGridTerm π K γ F k ∧
      ENNReal.ofReal (meanMarginalProb π K γ k) *
        InformationTheory.klDiv (truePosteriorMeasure π K γ k)
          (ProbabilityTheory.bernoulliMeasure (0 : Fin 2) 1
            ⟨F (meanGridPoint K k) 0, ⟨hF0 _ 0, by
              have h := (Fin.sum_univ_two (F (meanGridPoint K k))).symm.trans
                (hF1 (meanGridPoint K k))
              linarith [hF0 (meanGridPoint K k) 1]⟩⟩) =
        ENNReal.ofReal (klGridTerm π K γ F k) := by
  let u := meanGridPoint K k
  let q : unitInterval := ⟨F u 0, ⟨hF0 u 0, by
    have h := (Fin.sum_univ_two (F u)).symm.trans (hF1 u); linarith [hF0 u 1]⟩⟩
  let M : ℝ := meanMarginalProb π K γ k
  have hM_nonneg : 0 ≤ M := meanMarginalProb_nonneg π K hγ k
  by_cases hMpos : 0 < M
  · let p : unitInterval := ⟨max 0 (min 1 (truePosteriorProb π K γ k 0)),
      le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
    have hp_coe : (p : ℝ) = truePosteriorProb π K γ k 0 :=
      clampUnitInterval_coe_eq (truePosteriorProb_mem_Icc π K hγ k 0)
    have hp1_coe : 1 - (p : ℝ) = truePosteriorProb π K γ k 1 := by
      have hsum := (Fin.sum_univ_two (truePosteriorProb π K γ k)).symm.trans
        (sum_truePosteriorProb_eq_one π K γ k hMpos)
      linarith
    have hq1_coe : 1 - (q : ℝ) = F u 1 := by
      have hsum := (Fin.sum_univ_two (F u)).symm.trans (hF1 u)
      change 1 - F u 0 = F u 1; linarith
    have h0 : 0 < (p : ℝ) → 0 < (q : ℝ) := fun hp0 ↦ by
      have hp0' : 0 < truePosteriorProb π K γ k 0 := hp_coe ▸ hp0
      rw [truePosteriorProb_def] at hp0'
      exact hsupp 0 (pos_of_mul_pos_left hp0' (inv_nonneg.mpr hM_nonneg))
    have h1 : 0 < 1 - (p : ℝ) → 0 < 1 - (q : ℝ) := fun hp1 ↦ by
      have hp1' : 0 < truePosteriorProb π K γ k 1 := hp1_coe ▸ hp1
      rw [truePosteriorProb_def] at hp1'
      rw [hq1_coe]
      exact hsupp 1 (pos_of_mul_pos_left hp1' (inv_nonneg.mpr hM_nonneg))
    have hbern := bernoulli_klDiv_eq h0 h1
    set I : ℝ := (p : ℝ) * Real.log ((p : ℝ) / (q : ℝ)) +
      (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - (q : ℝ)))
    have hterm_eq : klGridTerm π K γ F k = M * I := by
      have hMp0 : M * (p : ℝ) = priorProb π 0 * binomialPointMass K γ k 0 := by
        rw [hp_coe, truePosteriorProb_def]; exact mul_div_cancel₀ _ hMpos.ne'
      have hMp1 : M * (1 - (p : ℝ)) = priorProb π 1 * binomialPointMass K γ k 1 := by
        rw [hp1_coe, truePosteriorProb_def]; exact mul_div_cancel₀ _ hMpos.ne'
      dsimp only [klGridTerm, I]
      rw [Fin.sum_univ_two, mul_add, ← mul_assoc M (p : ℝ), ← mul_assoc M (1 - (p : ℝ)),
        hMp0, hMp1, hp1_coe, hp_coe, hq1_coe]
      simp only [truePosteriorProb_def, div_div]
      rw [mul_comm (meanMarginalProb π K γ k), mul_comm (meanMarginalProb π K γ k) (F u 1)]
    refine ⟨hterm_eq ▸ mul_nonneg hM_nonneg hbern.1, ?_⟩
    rw [truePosteriorMeasure_def]
    change ENNReal.ofReal M *
      InformationTheory.klDiv (ProbabilityTheory.bernoulliMeasure (0 : Fin 2) 1 p)
        (ProbabilityTheory.bernoulliMeasure (0 : Fin 2) 1 q) =
      ENNReal.ofReal (klGridTerm π K γ F k)
    rw [hbern.2, ← ENNReal.ofReal_mul hM_nonneg, hterm_eq]
  · have hM0 : M = 0 := le_antisymm (not_lt.mp hMpos) hM_nonneg
    rw [klGridTerm_eq_zero_of_marginal_eq_zero π K hγ F k hM0]
    refine ⟨le_rfl, ?_⟩
    change ENNReal.ofReal M * _ = ENNReal.ofReal 0
    rw [hM0, ENNReal.ofReal_zero, zero_mul]

/-- **Proposition 2 (Average KL Divergence Formula)**: The expected KL divergence between the
true Bayesian posterior $p(H \mid \bar{u})$ and the posterior approximator $F(H \mid \bar{u})$
equals `ENNReal.ofReal (binaryAvgKLDiv π K γ F)`. -/
theorem expectedPosteriorKL_eq_binaryAvgKLDiv (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    {γ : Fin 2 → ℝ} (hγ : ∀ n : Fin 2, γ n ∈ Set.Icc (0 : ℝ) 1)
    (F : ℝ → Fin 2 → ℝ) (hF_meas : Measurable F)
    (hF0 : ∀ u n, 0 ≤ F u n) (hF1 : ∀ u, ∑ n : Fin 2, F u n = 1)
    (hsupp : ∀ k ∈ Finset.range (K + 1), ∀ n : Fin 2,
      0 < priorProb π n * binomialPointMass K γ k n → 0 < F (meanGridPoint K k) n) :
    expectedPosteriorKL π K γ F hF_meas hF0 hF1 =
      ENNReal.ofReal (binaryAvgKLDiv π K γ F) := by
  rw [expectedPosteriorKL_def, binaryAvgKLDiv_eq_sum_klGridTerm]
  have hcongr : (∑ k ∈ Finset.range (K + 1),
      ENNReal.ofReal (meanMarginalProb π K γ k) *
        InformationTheory.klDiv (truePosteriorMeasure π K γ k)
          (posteriorApproxKernel F hF_meas hF0 hF1 (meanGridPoint K k))) =
      ∑ k ∈ Finset.range (K + 1), ENNReal.ofReal (klGridTerm π K γ F k) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [posteriorApproxKernel_apply]
      exact (kTerm_klDiv_eq π K hγ F hF0 hF1 (hsupp k hk)).2
  rw [hcongr, ← ENNReal.ofReal_sum_of_nonneg fun k hk ↦
    (kTerm_klDiv_eq π K hγ F hF0 hF1 (hsupp k hk)).1]

/-- **Gibbs' Inequality for Average KL Divergence**: `0 ≤ binaryAvgKLDiv π K γ F`. -/
theorem binaryAvgKLDiv_nonneg (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    {γ : Fin 2 → ℝ} (hγ : ∀ n : Fin 2, γ n ∈ Set.Icc (0 : ℝ) 1)
    (F : ℝ → Fin 2 → ℝ) (hF0 : ∀ u n, 0 ≤ F u n) (hF1 : ∀ u, ∑ n : Fin 2, F u n = 1)
    (hsupp : ∀ k ∈ Finset.range (K + 1), ∀ n : Fin 2,
      0 < priorProb π n * binomialPointMass K γ k n → 0 < F (meanGridPoint K k) n) :
    0 ≤ binaryAvgKLDiv π K γ F := by
  rw [binaryAvgKLDiv_eq_sum_klGridTerm]
  exact Finset.sum_nonneg fun k hk ↦ (kTerm_klDiv_eq π K hγ F hF0 hF1 (hsupp k hk)).1

/-- **Zero-Divergence Characterization**: `binaryAvgKLDiv π K γ F = 0` if and only if
$F(H_n \mid k/K) = p(H_n \mid \bar{u} = k/K)$ at every grid point $k/K$ with positive marginal
probability $p(\bar{u} = k/K) > 0$. -/
theorem binaryAvgKLDiv_eq_zero_iff (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    {γ : Fin 2 → ℝ} (hγ : ∀ n : Fin 2, γ n ∈ Set.Icc (0 : ℝ) 1)
    (F : ℝ → Fin 2 → ℝ) (hF0 : ∀ u n, 0 ≤ F u n) (hF1 : ∀ u, ∑ n : Fin 2, F u n = 1)
    (hsupp : ∀ k ∈ Finset.range (K + 1), ∀ n : Fin 2,
      0 < priorProb π n * binomialPointMass K γ k n → 0 < F (meanGridPoint K k) n) :
    binaryAvgKLDiv π K γ F = 0 ↔
      ∀ k ∈ Finset.range (K + 1), 0 < meanMarginalProb π K γ k →
        ∀ n : Fin 2, F (meanGridPoint K k) n = truePosteriorProb π K γ k n := by
  rw [binaryAvgKLDiv_eq_sum_klGridTerm, Finset.sum_eq_zero_iff_of_nonneg
    fun k hk ↦ (kTerm_klDiv_eq π K hγ F hF0 hF1 (hsupp k hk)).1]
  refine ⟨fun h k hk hpos n ↦ ?_, fun h k hk ↦ ?_⟩
  · have hk_eq := (kTerm_klDiv_eq π K hγ F hF0 hF1 (hsupp k hk)).2
    rw [h k hk, ENNReal.ofReal_zero] at hk_eq
    set q : unitInterval := ⟨F (meanGridPoint K k) 0, ⟨hF0 _ 0, by
      have hsum := (Fin.sum_univ_two (F (meanGridPoint K k))).symm.trans
        (hF1 (meanGridPoint K k))
      linarith [hF0 (meanGridPoint K k) 1]⟩⟩
    have hkl0 : InformationTheory.klDiv (truePosteriorMeasure π K γ k)
        (ProbabilityTheory.bernoulliMeasure (0 : Fin 2) 1 q) = 0 :=
      (mul_eq_zero.mp hk_eq).resolve_left (ENNReal.ofReal_pos.mpr hpos).ne'
    rw [InformationTheory.klDiv_eq_zero_iff] at hkl0
    have hreal : (ProbabilityTheory.bernoulliMeasure (0 : Fin 2) 1 q).real {n} =
        truePosteriorProb π K γ k n := by
      rw [← hkl0, truePosteriorMeasure_real_singleton π K hγ k hpos n]
    have hsumF := (Fin.sum_univ_two (F (meanGridPoint K k))).symm.trans (hF1 (meanGridPoint K k))
    rw [bernoulli_real_singleton] at hreal
    rcases (by fin_cases n <;> simp : n = 0 ∨ n = 1) with rfl | rfl
    · simpa using hreal
    · simp only [Fin.reduceEq, ↓reduceIte] at hreal
      change F (meanGridPoint K k) 1 = _; linarith
  · by_cases hpos : 0 < meanMarginalProb π K γ k
    · refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [h k hk hpos n, truePosteriorProb_def]
      by_cases hnum : priorProb π n * binomialPointMass K γ k n = 0
      · simp [hnum]
      · rw [div_mul_cancel₀ _ hpos.ne', div_self hnum, Real.log_one, mul_zero]
    · exact klGridTerm_eq_zero_of_marginal_eq_zero π K hγ F k
        (le_antisymm (not_lt.mp hpos) (meanMarginalProb_nonneg π K hγ k))

/-- Fusion-center decision rule induced by a posterior approximator $F$:
selects `0` ($H_0$) when $F(H_1 \mid \bar{u}) < F(H_0 \mid \bar{u})$, and `1` ($H_1$)
otherwise. -/
noncomputable def approxPosteriorDecisionRule (F : ℝ → Fin 2 → ℝ) (u : ℝ) : Fin 2 :=
  @ite (Fin 2) (F u 1 < F u 0) (Classical.propDecidable _) 0 1

theorem approxPosteriorDecisionRule_def (F : ℝ → Fin 2 → ℝ) (u : ℝ) :
    approxPosteriorDecisionRule F u =
      @ite (Fin 2) (F u 1 < F u 0) (Classical.propDecidable _) 0 1 := rfl

@[simp, grind =]
theorem approxPosteriorDecisionRule_eq_zero_iff (F : ℝ → Fin 2 → ℝ) (u : ℝ) :
    approxPosteriorDecisionRule F u = 0 ↔ F u 1 < F u 0 := by
  rw [approxPosteriorDecisionRule_def]; split_ifs with h <;> simp [h]

@[simp, grind =]
theorem approxPosteriorDecisionRule_eq_one_iff (F : ℝ → Fin 2 → ℝ) (u : ℝ) :
    approxPosteriorDecisionRule F u = 1 ↔ F u 0 ≤ F u 1 := by
  rw [approxPosteriorDecisionRule_def]
  split_ifs with h <;> simp [not_le.mpr, not_lt.mp, h]

theorem measurable_approxPosteriorDecisionRule (F : ℝ → Fin 2 → ℝ) (hF_meas : Measurable F) :
    Measurable (approxPosteriorDecisionRule F) :=
  Measurable.ite
    (measurableSet_lt ((measurable_pi_apply 1).comp hF_meas) ((measurable_pi_apply 0).comp hF_meas))
    measurable_const measurable_const

/-- Deterministic Markov kernel detector associated with `approxPosteriorDecisionRule F`. -/
noncomputable def approxPosteriorDetectorKernel (F : ℝ → Fin 2 → ℝ)
    (hF_meas : Measurable F) : Kernel ℝ (Fin 2) :=
  Kernel.deterministic (approxPosteriorDecisionRule F)
    (measurable_approxPosteriorDecisionRule F hF_meas)

theorem approxPosteriorDetectorKernel_def (F : ℝ → Fin 2 → ℝ) (hF_meas : Measurable F) :
    approxPosteriorDetectorKernel F hF_meas =
      Kernel.deterministic (approxPosteriorDecisionRule F)
        (measurable_approxPosteriorDecisionRule F hF_meas) := rfl

instance instIsMarkovKernelApproxPosteriorDetectorKernel (F : ℝ → Fin 2 → ℝ)
    (hF_meas : Measurable F) : IsMarkovKernel (approxPosteriorDetectorKernel F hF_meas) := by
  rw [approxPosteriorDetectorKernel_def]
  infer_instance

@[simp, grind =]
theorem approxPosteriorDetectorKernel_real_singleton (F : ℝ → Fin 2 → ℝ)
    (hF_meas : Measurable F) (u : ℝ) (m : Fin 2) :
    (approxPosteriorDetectorKernel F hF_meas u).real {m} =
      if approxPosteriorDecisionRule F u = m then 1 else 0 := by
  rw [approxPosteriorDetectorKernel_def, Kernel.deterministic_apply, measureReal_def,
    Measure.dirac_apply' _ (MeasurableSet.singleton m)]
  simp only [Set.indicator_apply, Set.mem_singleton_iff, eq_comm]
  split_ifs <;> simp

private lemma meanQuantizedLaw_real_singleton_eq_binomialPointMass {Ω : Type*}
    [MeasurableSpace Ω] (K : ℕ) (obsLaw : Fin 2 → ProbabilityMeasure Ω)
    (κ : Kernel Ω (Fin 2)) [IsMarkovKernel κ] (n : Fin 2) {k : ℕ} (hk : k ≤ K) :
    (meanQuantizedLaw K obsLaw κ n).real {meanGridPoint K k} =
      binomialPointMass K (binaryQuantizedOneProb obsLaw κ) k n := by
  by_cases hK : K = 0
  · subst hK
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    have hgrid : meanGridPoint 0 0 = 0 := by rw [meanGridPoint_def]; norm_num
    have hpre : meanQuantized 0 ⁻¹' {(0 : ℝ)} = Set.univ := by ext u; simp [meanQuantized_def]
    rw [hgrid, meanQuantizedLaw_def, measureReal_def,
      Measure.map_apply (measurable_of_finite _) (MeasurableSet.singleton 0), hpre, measure_univ,
      ENNReal.toReal_one, binomialPointMass_def]
    norm_num
  · exact @meanQuantizedLaw_real_singleton Ω _ K ⟨hK⟩ obsLaw κ _ n k hk

/-- **Optimality of Zero-KL Posterior Detector**: When `binaryAvgKLDiv` vanishes under support
positivity, the approximate posterior detector `approxPosteriorDetectorKernel F hF_meas` attains
the exact minimum scalar-average MAP detection error probability `meanMAPDEP`. -/
theorem meanDetectionErrorProb_approxPosteriorDetector_eq_min {Ω : Type*} [MeasurableSpace Ω]
    (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    (obsLaw : Fin 2 → ProbabilityMeasure Ω) (κ : Kernel Ω (Fin 2)) [IsMarkovKernel κ]
    (F : ℝ → Fin 2 → ℝ) (hF_meas : Measurable F)
    (hF0 : ∀ u n, 0 ≤ F u n) (hF1 : ∀ u, ∑ n : Fin 2, F u n = 1)
    (hsupp : ∀ k ∈ Finset.range (K + 1), ∀ n : Fin 2,
      0 < priorProb π n * binomialPointMass K (binaryQuantizedOneProb obsLaw κ) k n →
        0 < F (meanGridPoint K k) n)
    (hkl : binaryAvgKLDiv π K (binaryQuantizedOneProb obsLaw κ) F = 0) :
    meanDetectionErrorProb π K (meanQuantizedLaw K obsLaw κ)
      (approxPosteriorDetectorKernel F hF_meas) =
      meanMAPDEP π K (meanQuantizedLaw K obsLaw κ) := by
  let γ : Fin 2 → ℝ := binaryQuantizedOneProb obsLaw κ
  let P_bar : Fin 2 → Measure ℝ := meanQuantizedLaw K obsLaw κ
  have hpost := (binaryAvgKLDiv_eq_zero_iff π K (binaryQuantizedOneProb_mem_Icc obsLaw κ)
    F hF0 hF1 hsupp).mp hkl
  rw [meanDetectionErrorProb_def, meanMAPDEP_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  let u : ℝ := meanGridPoint K k
  have hp0 : (P_bar 0).real {u} = binomialPointMass K γ k 0 :=
    meanQuantizedLaw_real_singleton_eq_binomialPointMass K obsLaw κ 0 hk_le
  have hp1 : (P_bar 1).real {u} = binomialPointMass K γ k 1 :=
    meanQuantizedLaw_real_singleton_eq_binomialPointMass K obsLaw κ 1 hk_le
  by_cases hpos : 0 < meanMarginalProb π K γ k
  · have hlt_iff : F u 1 < F u 0 ↔
        priorProb π 1 * (P_bar 1).real {u} < priorProb π 0 * (P_bar 0).real {u} := by
      rw [hpost k hk hpos 0, hpost k hk hpos 1, truePosteriorProb_def, truePosteriorProb_def,
        hp0, hp1, div_lt_div_iff_of_pos_right hpos]
    change priorProb π 0 * ((approxPosteriorDetectorKernel F hF_meas u).real {1} *
        (P_bar 0).real {u}) + priorProb π 1 *
        ((approxPosteriorDetectorKernel F hF_meas u).real {0} * (P_bar 1).real {u}) =
      min (priorProb π 0 * (P_bar 0).real {u}) (priorProb π 1 * (P_bar 1).real {u})
    simp only [approxPosteriorDetectorKernel_real_singleton]
    by_cases hcmp : priorProb π 1 * (P_bar 1).real {u} < priorProb π 0 * (P_bar 0).real {u}
    · rw [(approxPosteriorDecisionRule_eq_zero_iff F u).mpr (hlt_iff.mpr hcmp),
        min_eq_right hcmp.le]; simp
    · rw [(approxPosteriorDecisionRule_eq_one_iff F u).mpr (not_lt.mp (hlt_iff.not.mpr hcmp)),
        min_eq_left (not_lt.mp hcmp)]; simp
  · have hM0 : meanMarginalProb π K γ k = 0 := le_antisymm (not_lt.mp hpos)
      (meanMarginalProb_nonneg π K (binaryQuantizedOneProb_mem_Icc obsLaw κ) k)
    have hz := eq_zero_of_add_eq_zero_of_nonneg
      (mul_nonneg (priorProb_nonneg π 0) (@measureReal_nonneg ℝ _ (P_bar 0) {u}))
      (mul_nonneg (priorProb_nonneg π 1) (@measureReal_nonneg ℝ _ (P_bar 1) {u}))
      (by rw [hp0, hp1, ← meanMarginalProb_eq_add]; exact hM0)
    rw [mul_left_comm (priorProb π 0), mul_left_comm (priorProb π 1), hz.1, hz.2]; simp

/-- Lifting the zero-KL posterior detector `approxPosteriorDetectorKernel F hF_meas` to the
full quantized vector achieves `mapDetectionErrorProb`. -/
theorem detectionErrorProb_liftApproxPosteriorDetector_eq_min {Ω : Type*} [MeasurableSpace Ω]
    (π : ProbabilityMeasure (Fin 2)) (K : ℕ) [NeZero K]
    (obsLaw : Fin 2 → ProbabilityMeasure Ω) (κ : Kernel Ω (Fin 2)) [IsMarkovKernel κ]
    (F : ℝ → Fin 2 → ℝ) (hF_meas : Measurable F)
    (hF0 : ∀ u n, 0 ≤ F u n) (hF1 : ∀ u, ∑ n : Fin 2, F u n = 1)
    (hsupp : ∀ k ∈ Finset.range (K + 1), ∀ n : Fin 2,
      0 < priorProb π n * binomialPointMass K (binaryQuantizedOneProb obsLaw κ) k n →
        0 < F (meanGridPoint K k) n)
    (hkl : binaryAvgKLDiv π K (binaryQuantizedOneProb obsLaw κ) F = 0) :
    detectionErrorProb π (jointQuantizedLaw obsLaw (fun _ : Fin K ↦ κ))
      (liftMeanDetector K (approxPosteriorDetectorKernel F hF_meas)) =
      mapDetectionErrorProb π (jointQuantizedLaw obsLaw (fun _ : Fin K ↦ κ)) := by
  rw [detectionErrorProb_liftMeanDetector,
    meanDetectionErrorProb_approxPosteriorDetector_eq_min π K obsLaw κ F hF_meas hF0 hF1
      hsupp hkl,
    ← (opt_mean_fusion π K obsLaw κ).2, ← (opt_mean_fusion π K obsLaw κ).1]

end AverageKLDivergence

/-! ### Model-driven deep learning architectures and empirical batch losses -/

section DeepLearningArchitectures

private lemma measurable_annChain_realize {σ : ℝ → ℝ} (hσ : Measurable σ) :
    ∀ {m n : ℕ} (c : NeuralNetwork.ANNChain m n), Measurable (c.realize σ)
  | _, _, .single L => L.continuous_eval.measurable
  | _, _, .cons head tail =>
    (measurable_annChain_realize hσ tail).comp (Measurable.of_eval fun i ↦
      hσ.comp ((measurable_pi_apply i).comp head.continuous_eval.measurable))

/-- Neural-network probability controller
$G_\Phi(x) = \mathrm{sigmoid}(\Phi.\mathrm{realize}\ \sigma\ (x)_0)$ mapping a scalar sensor
observation $x \in \mathbb{R}$ to $(0, 1) \subseteq [0, 1]$ via a feedforward neural network
`Φ : NeuralNetwork.ANNChain 1 1` and canonical logistic sigmoid `Real.sigmoid`. -/
noncomputable def mlpProbabilityController (σ : ℝ → ℝ) (Φ : NeuralNetwork.ANNChain 1 1)
    (x : ℝ) : ℝ :=
  Real.sigmoid ((Φ.realize σ (fun _ ↦ x)) 0)

theorem mlpProbabilityController_def (σ : ℝ → ℝ) (Φ : NeuralNetwork.ANNChain 1 1) (x : ℝ) :
    mlpProbabilityController σ Φ x = Real.sigmoid ((Φ.realize σ (fun _ ↦ x)) 0) := rfl

@[simp]
theorem mlpProbabilityController_pos (σ : ℝ → ℝ) (Φ : NeuralNetwork.ANNChain 1 1) (x : ℝ) :
    0 < mlpProbabilityController σ Φ x := Real.sigmoid_pos _

@[simp]
theorem mlpProbabilityController_lt_one (σ : ℝ → ℝ) (Φ : NeuralNetwork.ANNChain 1 1) (x : ℝ) :
    mlpProbabilityController σ Φ x < 1 := Real.sigmoid_lt_one _

theorem mlpProbabilityController_mem_Icc (σ : ℝ → ℝ) (Φ : NeuralNetwork.ANNChain 1 1) (x : ℝ) :
    mlpProbabilityController σ Φ x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩

@[fun_prop]
theorem measurable_mlpProbabilityController {σ : ℝ → ℝ} (hσ : Measurable σ)
    (Φ : NeuralNetwork.ANNChain 1 1) : Measurable (mlpProbabilityController σ Φ) :=
  continuous_sigmoid.measurable.comp ((measurable_pi_apply 0).comp
    ((measurable_annChain_realize hσ Φ).comp (Measurable.of_eval fun _ ↦ measurable_id)))

/-- Neural-network posterior approximator
$F_\Theta(H_n \mid \bar{u}) = \mathrm{softmax}(\Theta.\mathrm{realize}\ \sigma\ (\bar{u}))_n$
mapping the scalar fusion-center average $\bar{u} \in \mathbb{R}$ to a positive binary probability
vector via `Θ : NeuralNetwork.ANNChain 1 2` and canonical softmax `InformationTheory.softmax`. -/
noncomputable def mlpPosteriorApproximator (σ : ℝ → ℝ) (Θ : NeuralNetwork.ANNChain 1 2)
    (u : ℝ) (n : Fin 2) : ℝ :=
  PaperLib.InformationTheory.softmax (Θ.realize σ (fun _ ↦ u)) n

theorem mlpPosteriorApproximator_def (σ : ℝ → ℝ) (Θ : NeuralNetwork.ANNChain 1 2)
    (u : ℝ) (n : Fin 2) :
    mlpPosteriorApproximator σ Θ u n =
      PaperLib.InformationTheory.softmax (Θ.realize σ (fun _ ↦ u)) n := rfl

@[simp]
theorem mlpPosteriorApproximator_pos (σ : ℝ → ℝ) (Θ : NeuralNetwork.ANNChain 1 2)
    (u : ℝ) (n : Fin 2) : 0 < mlpPosteriorApproximator σ Θ u n :=
  PaperLib.InformationTheory.softmax_pos _ n

theorem mlpPosteriorApproximator_nonneg (σ : ℝ → ℝ) (Θ : NeuralNetwork.ANNChain 1 2)
    (u : ℝ) (n : Fin 2) : 0 ≤ mlpPosteriorApproximator σ Θ u n :=
  PaperLib.InformationTheory.softmax_nonneg _ n

theorem sum_mlpPosteriorApproximator_eq_one (σ : ℝ → ℝ) (Θ : NeuralNetwork.ANNChain 1 2)
    (u : ℝ) : ∑ n : Fin 2, mlpPosteriorApproximator σ Θ u n = 1 :=
  PaperLib.InformationTheory.sum_softmax _

@[fun_prop]
theorem measurable_mlpPosteriorApproximator {σ : ℝ → ℝ} (hσ : Measurable σ)
    (Θ : NeuralNetwork.ANNChain 1 2) : Measurable (mlpPosteriorApproximator σ Θ) := by
  have hsoft : Measurable (PaperLib.InformationTheory.softmax : (Fin 2 → ℝ) → Fin 2 → ℝ) := by
    refine Measurable.of_eval fun n ↦ ?_
    simp only [PaperLib.InformationTheory.softmax_def]; fun_prop
  exact hsoft.comp
    ((measurable_annChain_realize hσ Θ).comp (Measurable.of_eval fun _ ↦ measurable_id))

/-- Population training loss $\mathcal{L}_\Phi = P_E^{\mathrm{binary}}(\gamma_\Phi)$ for the
binary quantizer probability controller $G_\Phi$. -/
noncomputable def quantizerLoss {Ω : Type*} [MeasurableSpace Ω]
    (π : ProbabilityMeasure (Fin 2)) (K : ℕ) (obsLaw : Fin 2 → ProbabilityMeasure Ω)
    (G : Ω → ℝ) (hG_meas : Measurable G) (hG_mem : ∀ x, G x ∈ Set.Icc (0 : ℝ) 1) : ℝ :=
  binaryMAPDEP π K (binaryQuantizedOneProb obsLaw (ditherQuantizerKernel G hG_meas hG_mem))

theorem quantizerLoss_def {Ω : Type*} [MeasurableSpace Ω]
    (π : ProbabilityMeasure (Fin 2)) (K : ℕ) (obsLaw : Fin 2 → ProbabilityMeasure Ω)
    (G : Ω → ℝ) (hG_meas : Measurable G) (hG_mem : ∀ x, G x ∈ Set.Icc (0 : ℝ) 1) :
    quantizerLoss π K obsLaw G hG_meas hG_mem = binaryMAPDEP π K
      (binaryQuantizedOneProb obsLaw (ditherQuantizerKernel G hG_meas hG_mem)) := rfl

theorem quantizerLoss_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    (π : ProbabilityMeasure (Fin 2)) (K : ℕ) (obsLaw : Fin 2 → ProbabilityMeasure Ω)
    (G : Ω → ℝ) (hG_meas : Measurable G) (hG_mem : ∀ x, G x ∈ Set.Icc (0 : ℝ) 1) :
    quantizerLoss π K obsLaw G hG_meas hG_mem =
      binaryMAPDEP π K (fun n ↦ ∫ x, G x ∂(obsLaw n : Measure Ω)) := by
  rw [quantizerLoss_def]; congr 1; ext n
  exact binaryQuantizedOneProb_ditherQuantizerKernel obsLaw G hG_meas hG_mem n

theorem quantizerLoss_eq_withDensity (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    (obsLaw : Fin 2 → ProbabilityMeasure ℝ) (G : ℝ → ℝ) (hG_meas : Measurable G)
    (hG_mem : ∀ x, G x ∈ Set.Icc (0 : ℝ) 1) (f : Fin 2 → ℝ → ℝ)
    (hf_meas : ∀ n, Measurable (f n)) (hf_nonneg : ∀ n x, 0 ≤ f n x)
    (h_density : ∀ n, (obsLaw n : Measure ℝ) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (f n x))) :
    quantizerLoss π K obsLaw G hG_meas hG_mem =
      binaryMAPDEP π K (fun n ↦ ∫ x : ℝ, G x * f n x) := by
  rw [quantizerLoss_def]; congr 1; ext n
  exact binaryQuantizedOneProb_ditherQuantizerKernel_withDensity obsLaw G hG_meas hG_mem n
    (f n) (hf_meas n) (hf_nonneg n) (h_density n)

theorem quantizerLoss_eq_mapDetectionErrorProb {Ω : Type*} [MeasurableSpace Ω]
    (π : ProbabilityMeasure (Fin 2)) (K : ℕ) (obsLaw : Fin 2 → ProbabilityMeasure Ω)
    (G : Ω → ℝ) (hG_meas : Measurable G) (hG_mem : ∀ x, G x ∈ Set.Icc (0 : ℝ) 1) :
    quantizerLoss π K obsLaw G hG_meas hG_mem =
      mapDetectionErrorProb π
        (jointQuantizedLaw obsLaw (fun _ : Fin K ↦ ditherQuantizerKernel G hG_meas hG_mem)) :=
  (mapDetectionErrorProb_identical_binary_eq π K obsLaw
    (ditherQuantizerKernel G hG_meas hG_mem)).symm

/-- Empirical mini-batch mean estimator
$\hat{\gamma}_n = \frac{1}{B} \sum_{t=1}^B G(x_{t,n})$ of the conditional `1`-probability
$\mathbb{E}_X[G(X) \mid H_n]$. -/
noncomputable def empiricalBatchGamma (B : ℕ) (G : ℝ → ℝ) (x : Fin B → ℝ) : ℝ :=
  (∑ t : Fin B, G (x t)) / (B : ℝ)

theorem empiricalBatchGamma_def (B : ℕ) (G : ℝ → ℝ) (x : Fin B → ℝ) :
    empiricalBatchGamma B G x = (∑ t : Fin B, G (x t)) / (B : ℝ) := rfl

@[simp]
theorem empiricalBatchGamma_nonneg (B : ℕ) (G : ℝ → ℝ)
    (hG : ∀ z, 0 ≤ G z) (x : Fin B → ℝ) : 0 ≤ empiricalBatchGamma B G x :=
  div_nonneg (Finset.sum_nonneg fun t _ ↦ hG (x t)) (Nat.cast_nonneg B)

@[simp]
theorem empiricalBatchGamma_le_one (B : ℕ) (G : ℝ → ℝ)
    (hG : ∀ z, G z ≤ 1) (x : Fin B → ℝ) : empiricalBatchGamma B G x ≤ 1 := by
  rw [empiricalBatchGamma_def]
  by_cases hB : B = 0
  · subst hB; simp
  · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB))).mpr
      ((Finset.sum_le_sum fun t _ ↦ hG (x t)).trans_eq (by simp))

theorem empiricalBatchGamma_mem_Icc (B : ℕ) (G : ℝ → ℝ)
    (hG : ∀ z, G z ∈ Set.Icc (0 : ℝ) 1) (x : Fin B → ℝ) :
    empiricalBatchGamma B G x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨empiricalBatchGamma_nonneg B G (fun z ↦ (hG z).1) x,
    empiricalBatchGamma_le_one B G (fun z ↦ (hG z).2) x⟩

/-- Empirical mini-batch MAPDEP loss $\hat{P}_E^{\mathrm{binary}}$ for training the probability
controller $G_\Phi$ on a batch $\{x_{t,0}, x_{t,1}\}_{t=1}^B$. -/
noncomputable def empiricalBatchMAPDEP (π : ProbabilityMeasure (Fin 2)) (K B : ℕ)
    (G : ℝ → ℝ) (x : Fin 2 → Fin B → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), (Nat.choose K k : ℝ) *
    min (priorProb π 0 * empiricalBatchGamma B G (x 0) ^ k *
        (1 - empiricalBatchGamma B G (x 0)) ^ (K - k))
      (priorProb π 1 * empiricalBatchGamma B G (x 1) ^ k *
        (1 - empiricalBatchGamma B G (x 1)) ^ (K - k))

theorem empiricalBatchMAPDEP_def (π : ProbabilityMeasure (Fin 2)) (K B : ℕ)
    (G : ℝ → ℝ) (x : Fin 2 → Fin B → ℝ) : empiricalBatchMAPDEP π K B G x =
      ∑ k ∈ Finset.range (K + 1), (Nat.choose K k : ℝ) *
        min (priorProb π 0 * empiricalBatchGamma B G (x 0) ^ k *
            (1 - empiricalBatchGamma B G (x 0)) ^ (K - k))
          (priorProb π 1 * empiricalBatchGamma B G (x 1) ^ k *
            (1 - empiricalBatchGamma B G (x 1)) ^ (K - k)) := rfl

theorem empiricalBatchMAPDEP_eq_binaryMAPDEP (π : ProbabilityMeasure (Fin 2)) (K B : ℕ)
    (G : ℝ → ℝ) (x : Fin 2 → Fin B → ℝ) : empiricalBatchMAPDEP π K B G x =
      binaryMAPDEP π K (fun n ↦ empiricalBatchGamma B G (x n)) := rfl

@[simp]
theorem empiricalBatchMAPDEP_nonneg (π : ProbabilityMeasure (Fin 2)) (K B : ℕ)
    (G : ℝ → ℝ) (hG : ∀ z, G z ∈ Set.Icc (0 : ℝ) 1) (x : Fin 2 → Fin B → ℝ) :
    0 ≤ empiricalBatchMAPDEP π K B G x := by
  rw [empiricalBatchMAPDEP_eq_binaryMAPDEP, binaryMAPDEP_def]
  have hterm : ∀ (k : ℕ) (n : Fin 2), 0 ≤ priorProb π n * empiricalBatchGamma B G (x n) ^ k *
      (1 - empiricalBatchGamma B G (x n)) ^ (K - k) := fun k n ↦ by
    have hn := empiricalBatchGamma_mem_Icc B G hG (x n)
    exact mul_nonneg (mul_nonneg (priorProb_nonneg π n) (pow_nonneg hn.1 k))
      (pow_nonneg (sub_nonneg.mpr hn.2) (K - k))
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (le_min (hterm k 0) (hterm k 1))

/-- Empirical mini-batch average KL divergence loss $\hat{D}_{KL}^{\mathrm{binary}}$ for
training the posterior approximator $F_\Theta$ given a trained controller $G^*$. -/
noncomputable def empiricalBatchKLDiv (π : ProbabilityMeasure (Fin 2)) (K B : ℕ)
    (G_star : ℝ → ℝ) (x : Fin 2 → Fin B → ℝ) (F : ℝ → Fin 2 → ℝ) : ℝ :=
  ∑ n : Fin 2, ∑ k ∈ Finset.range (K + 1), priorProb π n * ((Nat.choose K k : ℝ) *
    empiricalBatchGamma B G_star (x n) ^ k * (1 - empiricalBatchGamma B G_star (x n)) ^ (K - k)) *
      Real.log ((priorProb π n * ((Nat.choose K k : ℝ) * empiricalBatchGamma B G_star (x n) ^ k *
        (1 - empiricalBatchGamma B G_star (x n)) ^ (K - k))) / (F (meanGridPoint K k) n *
        ∑ m : Fin 2, priorProb π m * ((Nat.choose K k : ℝ) *
          empiricalBatchGamma B G_star (x m) ^ k *
          (1 - empiricalBatchGamma B G_star (x m)) ^ (K - k))))

theorem empiricalBatchKLDiv_def (π : ProbabilityMeasure (Fin 2)) (K B : ℕ)
    (G_star : ℝ → ℝ) (x : Fin 2 → Fin B → ℝ) (F : ℝ → Fin 2 → ℝ) :
    empiricalBatchKLDiv π K B G_star x F = ∑ n : Fin 2, ∑ k ∈ Finset.range (K + 1),
      priorProb π n * ((Nat.choose K k : ℝ) * empiricalBatchGamma B G_star (x n) ^ k *
        (1 - empiricalBatchGamma B G_star (x n)) ^ (K - k)) * Real.log ((priorProb π n *
          ((Nat.choose K k : ℝ) * empiricalBatchGamma B G_star (x n) ^ k *
            (1 - empiricalBatchGamma B G_star (x n)) ^ (K - k))) / (F (meanGridPoint K k) n *
          ∑ m : Fin 2, priorProb π m * ((Nat.choose K k : ℝ) *
            empiricalBatchGamma B G_star (x m) ^ k *
            (1 - empiricalBatchGamma B G_star (x m)) ^ (K - k)))) := rfl

theorem empiricalBatchKLDiv_eq_binaryAvgKLDiv (π : ProbabilityMeasure (Fin 2)) (K B : ℕ)
    (G_star : ℝ → ℝ) (x : Fin 2 → Fin B → ℝ) (F : ℝ → Fin 2 → ℝ) :
    empiricalBatchKLDiv π K B G_star x F =
      binaryAvgKLDiv π K (fun n ↦ empiricalBatchGamma B G_star (x n)) F := rfl

theorem empiricalBatchKLDiv_nonneg (π : ProbabilityMeasure (Fin 2)) (K B : ℕ)
    (G_star : ℝ → ℝ) (hG : ∀ z, G_star z ∈ Set.Icc (0 : ℝ) 1) (x : Fin 2 → Fin B → ℝ)
    (F : ℝ → Fin 2 → ℝ) (hF0 : ∀ u n, 0 ≤ F u n) (hF1 : ∀ u, ∑ n : Fin 2, F u n = 1)
    (hsupp : ∀ k ∈ Finset.range (K + 1), ∀ n : Fin 2,
      0 < priorProb π n * binomialPointMass K (fun m ↦ empiricalBatchGamma B G_star (x m)) k n →
        0 < F (meanGridPoint K k) n) : 0 ≤ empiricalBatchKLDiv π K B G_star x F :=
  binaryAvgKLDiv_nonneg π K (fun n ↦ empiricalBatchGamma_mem_Icc B G_star hG (x n)) F hF0 hF1 hsupp

theorem empiricalBatchKLDiv_eq_zero_iff (π : ProbabilityMeasure (Fin 2)) (K B : ℕ)
    (G_star : ℝ → ℝ) (hG : ∀ z, G_star z ∈ Set.Icc (0 : ℝ) 1) (x : Fin 2 → Fin B → ℝ)
    (F : ℝ → Fin 2 → ℝ) (hF0 : ∀ u n, 0 ≤ F u n) (hF1 : ∀ u, ∑ n : Fin 2, F u n = 1)
    (hsupp : ∀ k ∈ Finset.range (K + 1), ∀ n : Fin 2,
      0 < priorProb π n * binomialPointMass K (fun m ↦ empiricalBatchGamma B G_star (x m)) k n →
        0 < F (meanGridPoint K k) n) :
    empiricalBatchKLDiv π K B G_star x F = 0 ↔ ∀ k ∈ Finset.range (K + 1),
      0 < meanMarginalProb π K (fun m ↦ empiricalBatchGamma B G_star (x m)) k → ∀ n : Fin 2,
        F (meanGridPoint K k) n =
          truePosteriorProb π K (fun m ↦ empiricalBatchGamma B G_star (x m)) k n :=
  binaryAvgKLDiv_eq_zero_iff π K (fun n ↦ empiricalBatchGamma_mem_Icc B G_star hG (x n))
    F hF0 hF1 hsupp

end DeepLearningArchitectures

/-! ### Gaussian hypothesis testing model and end-to-end witness -/

section GaussianSimulationModel

/-- Conditional Gaussian observation laws $X \mid H_0 \sim \mathcal{N}(-1, \sigma^2)$ and
$X \mid H_1 \sim \mathcal{N}(1, \sigma^2)$ with noise standard deviation $\sigma > 0$. -/
noncomputable def gaussianHypothesisLaw (σ : ℝ) (_ : 0 < σ) : Fin 2 → ProbabilityMeasure ℝ :=
  fun n ↦ if n = 0
    then ⟨ProbabilityTheory.gaussianReal (-1) (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0),
      ProbabilityTheory.instIsProbabilityMeasureGaussianReal (-1) ⟨σ ^ 2, sq_nonneg σ⟩⟩
    else ⟨ProbabilityTheory.gaussianReal 1 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0),
      ProbabilityTheory.instIsProbabilityMeasureGaussianReal 1 ⟨σ ^ 2, sq_nonneg σ⟩⟩

theorem gaussianHypothesisLaw_def (σ : ℝ) (hσ : 0 < σ) : gaussianHypothesisLaw σ hσ = fun n ↦
    if n = 0
    then ⟨ProbabilityTheory.gaussianReal (-1) (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0),
      ProbabilityTheory.instIsProbabilityMeasureGaussianReal (-1) ⟨σ ^ 2, sq_nonneg σ⟩⟩
    else ⟨ProbabilityTheory.gaussianReal 1 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0),
      ProbabilityTheory.instIsProbabilityMeasureGaussianReal 1 ⟨σ ^ 2, sq_nonneg σ⟩⟩ := rfl

@[simp]
theorem gaussianHypothesisLaw_zero (σ : ℝ) (hσ : 0 < σ) :
    (gaussianHypothesisLaw σ hσ 0 : Measure ℝ) =
      ProbabilityTheory.gaussianReal (-1) (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) := rfl

@[simp]
theorem gaussianHypothesisLaw_one (σ : ℝ) (hσ : 0 < σ) :
    (gaussianHypothesisLaw σ hσ 1 : Measure ℝ) =
      ProbabilityTheory.gaussianReal 1 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) := rfl

/-- Signal-to-noise ratio $\mathrm{SNR} = 1 / \sigma^2$ for unit-amplitude antipodal
signals $\pm 1$ in Gaussian noise of variance $\sigma^2$. -/
noncomputable def gaussianSNR (σ : ℝ) : ℝ := 1 / σ ^ 2

theorem gaussianSNR_def (σ : ℝ) : gaussianSNR σ = 1 / σ ^ 2 := rfl

theorem gaussianSNR_nonneg (σ : ℝ) : 0 ≤ gaussianSNR σ := by rw [gaussianSNR_def]; positivity

theorem gaussianSNR_pos {σ : ℝ} (hσ : 0 < σ) : 0 < gaussianSNR σ := by
  rw [gaussianSNR_def]; positivity

/-- Lebesgue density representation of the conditional Gaussian laws
$X \mid H_0 \sim \mathcal{N}(-1, \sigma^2)$ and $X \mid H_1 \sim \mathcal{N}(1, \sigma^2)$ for
$\sigma > 0$. -/
theorem gaussianHypothesisLaw_eq_withDensity (σ : ℝ) (hσ : 0 < σ) :
    (gaussianHypothesisLaw σ hσ 0 : Measure ℝ) = volume.withDensity (fun x ↦ ENNReal.ofReal
      (ProbabilityTheory.gaussianPDFReal (-1) (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) x)) ∧
    (gaussianHypothesisLaw σ hσ 1 : Measure ℝ) = volume.withDensity (fun x ↦ ENNReal.ofReal
      (ProbabilityTheory.gaussianPDFReal 1 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) x)) := by
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 := by
    intro h; exact (sq_pos_of_pos hσ).ne' (congrArg Subtype.val h)
  rw [gaussianHypothesisLaw_zero, gaussianHypothesisLaw_one,
    ProbabilityTheory.gaussianReal_of_var_ne_zero (-1) hv,
    ProbabilityTheory.gaussianReal_of_var_ne_zero 1 hv]
  exact ⟨rfl, rfl⟩

/-- Conditional `1`-probability $\gamma(H_n)$ under `gaussianHypothesisLaw σ hσ` and a dithered
binary probabilistic quantizer with controller $G$. -/
theorem binaryQuantizedOneProb_gaussianHypothesisLaw (σ : ℝ) (hσ : 0 < σ)
    (G : ℝ → ℝ) (hG_meas : Measurable G) (hG_mem : ∀ x, G x ∈ Set.Icc (0 : ℝ) 1) :
    binaryQuantizedOneProb (gaussianHypothesisLaw σ hσ)
        (ditherQuantizerKernel G hG_meas hG_mem) 0 =
      ∫ x : ℝ, G x * ProbabilityTheory.gaussianPDFReal (-1) (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) x ∧
    binaryQuantizedOneProb (gaussianHypothesisLaw σ hσ)
        (ditherQuantizerKernel G hG_meas hG_mem) 1 =
      ∫ x : ℝ, G x * ProbabilityTheory.gaussianPDFReal 1 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) x := by
  have hdens := gaussianHypothesisLaw_eq_withDensity σ hσ
  exact ⟨binaryQuantizedOneProb_ditherQuantizerKernel_withDensity _ G hG_meas hG_mem 0 _
      (ProbabilityTheory.measurable_gaussianPDFReal _ _)
      (ProbabilityTheory.gaussianPDFReal_nonneg _ _) hdens.1,
    binaryQuantizedOneProb_ditherQuantizerKernel_withDensity _ G hG_meas hG_mem 1 _
      (ProbabilityTheory.measurable_gaussianPDFReal _ _)
      (ProbabilityTheory.gaussianPDFReal_nonneg _ _) hdens.2⟩

private noncomputable def identityAffine (d : ℕ) : NeuralNetwork.AffineLayer d d where
  weight i j := if i = j then 1 else 0
  bias _ := 0

private lemma multidimAct_relu_identityAffine {d : ℕ} (w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i) :
    NeuralNetwork.multidimAct NeuralNetwork.relu ((identityAffine d).eval w) = w := by
  ext i
  simp [NeuralNetwork.multidimAct_apply, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec,
    dotProduct, identityAffine, NeuralNetwork.relu_eq_self_of_nonneg (hw i)]

private noncomputable def demoQuantizerNet : NeuralNetwork.ANNChain 1 1 :=
  .cons { weight := fun i _ ↦ if i.1 = 0 then 1 else if i.1 = 1 then -1 else 0, bias := fun _ ↦ 0 }
    (.cons (identityAffine 20)
      (.cons (identityAffine 20)
        (.single { weight := fun _ j ↦ if j.1 = 0 then 1 else if j.1 = 1 then -1 else 0
                   bias := fun _ ↦ 0 })))

private lemma realize_demoQuantizerNet (x : ℝ) :
    (demoQuantizerNet.realize NeuralNetwork.relu (fun _ ↦ x)) 0 = x := by
  let v : Fin 20 → ℝ := fun i ↦
    if i.1 = 0 then NeuralNetwork.relu x else if i.1 = 1 then NeuralNetwork.relu (-x) else 0
  have hv_nonneg : ∀ i, 0 ≤ v i := fun i ↦ by
    dsimp only [v]; split_ifs <;> simp [NeuralNetwork.relu_nonneg]
  have h1 : NeuralNetwork.multidimAct NeuralNetwork.relu
      (({ weight := fun i _ ↦ if i.1 = 0 then 1 else if i.1 = 1 then -1 else 0
          bias := fun _ ↦ 0 } : NeuralNetwork.AffineLayer 1 20).eval (fun _ ↦ x)) = v := by
    ext i
    simp only [NeuralNetwork.multidimAct_apply, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec,
      dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, add_zero, v]
    split_ifs <;> simp
  dsimp only [demoQuantizerNet]
  rw [NeuralNetwork.ANNChain.realize_cons, h1, NeuralNetwork.ANNChain.realize_cons,
    multidimAct_relu_identityAffine v hv_nonneg, NeuralNetwork.ANNChain.realize_cons,
    multidimAct_relu_identityAffine v hv_nonneg, NeuralNetwork.ANNChain.realize_single,
    NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  dsimp only
  have htail : (∑ m : Fin 18, (if (Fin.succ (Fin.succ m)).1 = 0 then (1 : ℝ) else
      if (Fin.succ (Fin.succ m)).1 = 1 then -1 else 0) * v (Fin.succ (Fin.succ m))) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by simp [Fin.val_succ]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, htail]
  simp [v]; linarith [NeuralNetwork.relu_sub_relu_neg x]

private noncomputable def demoDetectorNet (a : ℝ) : NeuralNetwork.ANNChain 1 2 :=
  .cons { weight := fun i _ ↦ if i.1 = 0 then 1 else 0, bias := fun _ ↦ 0 }
    (.cons (identityAffine 30)
      (.cons (identityAffine 30)
        (.single { weight := fun n j ↦ if j.1 = 0 then (if n = 0 then -2 * a else 2 * a) else 0
                   bias := fun n ↦ if n = 0 then a else -a })))

private lemma realize_demoDetectorNet (a : ℝ) {u : ℝ} (hu : 0 ≤ u) (n : Fin 2) :
    (demoDetectorNet a).realize NeuralNetwork.relu (fun _ ↦ u) n =
      if n = 0 then a * (1 - 2 * u) else -a * (1 - 2 * u) := by
  let v : Fin 30 → ℝ := fun i ↦ if i.1 = 0 then u else 0
  have hv_nonneg : ∀ i, 0 ≤ v i := fun i ↦ by dsimp only [v]; split_ifs <;> [exact hu; exact le_rfl]
  have h1 : NeuralNetwork.multidimAct NeuralNetwork.relu
      (({ weight := fun i _ ↦ if i.1 = 0 then 1 else 0
          bias := fun _ ↦ 0 } : NeuralNetwork.AffineLayer 1 30).eval (fun _ ↦ u)) = v := by
    ext i
    simp only [NeuralNetwork.multidimAct_apply, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec,
      dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, add_zero, v]
    split_ifs <;> simp [NeuralNetwork.relu_eq_self_of_nonneg hu]
  dsimp only [demoDetectorNet]
  rw [NeuralNetwork.ANNChain.realize_cons, h1, NeuralNetwork.ANNChain.realize_cons,
    multidimAct_relu_identityAffine v hv_nonneg, NeuralNetwork.ANNChain.realize_cons,
    multidimAct_relu_identityAffine v hv_nonneg, NeuralNetwork.ANNChain.realize_single,
    NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  dsimp only
  have htail : (∑ k : Fin 29, (if (Fin.succ k).1 = 0 then (if n = 0 then -2 * a else 2 * a)
      else 0) * v (Fin.succ k)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [Fin.val_succ]
  rw [Fin.sum_univ_succ, htail]; fin_cases n <;> simp [v] <;> ring

private lemma integrable_sigmoid_mul_gaussianPDF (μ s : ℝ) :
    Integrable (fun x : ℝ ↦
      Real.sigmoid (x + s) * ProbabilityTheory.gaussianPDFReal μ (1 : ℝ≥0) x) := by
  have hmeas : Measurable (fun x : ℝ ↦ Real.sigmoid (x + s)) :=
    continuous_sigmoid.measurable.comp (by fun_prop)
  refine Integrable.mono' (ProbabilityTheory.integrable_gaussianPDFReal μ (1 : ℝ≥0))
    (hmeas.mul (ProbabilityTheory.measurable_gaussianPDFReal μ (1 : ℝ≥0))).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have hf_nn := ProbabilityTheory.gaussianPDFReal_nonneg μ (1 : ℝ≥0) x
  rw [Real.norm_of_nonneg (mul_nonneg (Real.sigmoid_nonneg _) hf_nn)]
  exact mul_le_of_le_one_left hf_nn (Real.sigmoid_le_one _)

private lemma integral_mul_stdNormal_pos {g : ℝ → ℝ}
    (hg_int : Integrable (fun y : ℝ ↦ g y * ProbabilityTheory.gaussianPDFReal 0 (1 : ℝ≥0) y))
    (hg_nn : ∀ y, 0 ≤ g y) {c : ℝ} (hc : 0 < c)
    (hgc : ∀ y ∈ Set.Ioo (0 : ℝ) 1, c ≤ g y) :
    0 < ∫ y : ℝ, g y * ProbabilityTheory.gaussianPDFReal 0 (1 : ℝ≥0) y := by
  let φ : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 0 (1 : ℝ≥0)
  let d : ℝ := c * φ 1
  have hd_pos : 0 < d :=
    mul_pos hc (ProbabilityTheory.gaussianPDFReal_pos 0 (1 : ℝ≥0) 1 (by simp))
  have hind_int : Integrable (Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ d)) :=
    (integrableOn_const
      (hs := (Real.volume_Ioo.trans_lt ENNReal.ofReal_lt_top).ne)).integrable_indicator
      measurableSet_Ioo
  have hle : ∀ y : ℝ, Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ d) y ≤ g y * φ y := fun y ↦ by
    by_cases hy : y ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hy]
      have hφ_ge : φ 1 ≤ φ y := by
        simp only [φ, ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        nlinarith [hy.1, hy.2]
      exact mul_le_mul (hgc y hy) hφ_ge (ProbabilityTheory.gaussianPDFReal_nonneg _ _ 1) (hg_nn y)
    · rw [Set.indicator_of_notMem hy]
      exact mul_nonneg (hg_nn y) (ProbabilityTheory.gaussianPDFReal_nonneg _ _ y)
  have hint_le := integral_mono hind_int hg_int hle
  rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
    measureReal_def, Real.volume_Ioo] at hint_le
  exact hd_pos.trans_le ((by norm_num : (ENNReal.ofReal (1 - (0 : ℝ))).toReal * d = d) ▸ hint_le)

private lemma demo_gamma_bounds :
    let G := mlpProbabilityController NeuralNetwork.relu demoQuantizerNet
    let γ := binaryQuantizedOneProb (gaussianHypothesisLaw 1 one_pos)
      (ditherQuantizerKernel G
        (measurable_mlpProbabilityController NeuralNetwork.measurable_relu _)
        (mlpProbabilityController_mem_Icc NeuralNetwork.relu _))
    0 < γ 0 ∧ γ 0 < 1 / 2 ∧ γ 1 = 1 - γ 0 := by
  intro G γ
  have hG_eq : ∀ x : ℝ, G x = Real.sigmoid x := fun x ↦ by
    dsimp only [G]; rw [mlpProbabilityController_def, realize_demoQuantizerNet]
  have hdens := binaryQuantizedOneProb_gaussianHypothesisLaw 1 one_pos G
    (measurable_mlpProbabilityController NeuralNetwork.measurable_relu _)
    (mlpProbabilityController_mem_Icc NeuralNetwork.relu _)
  have h1nn : (⟨1 ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; norm_num
  have hγ0_eq : γ 0 = ∫ x : ℝ, Real.sigmoid x *
      ProbabilityTheory.gaussianPDFReal (-1) (1 : ℝ≥0) x := by
    dsimp only [γ]; rw [hdens.1, h1nn]; simp_rw [hG_eq]; rfl
  have hγ1_eq : γ 1 = ∫ x : ℝ, Real.sigmoid x *
      ProbabilityTheory.gaussianPDFReal 1 (1 : ℝ≥0) x := by
    dsimp only [γ]; rw [hdens.2, h1nn]; simp_rw [hG_eq]; rfl
  have hint0 : Integrable (fun x : ℝ ↦ Real.sigmoid x *
      ProbabilityTheory.gaussianPDFReal (-1) (1 : ℝ≥0) x) := by
    simpa using integrable_sigmoid_mul_gaussianPDF (-1) 0
  have hsym : γ 1 = 1 - γ 0 := by
    have hneg_int : (∫ x : ℝ, Real.sigmoid x *
        ProbabilityTheory.gaussianPDFReal 1 (1 : ℝ≥0) x) =
        ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal (-1) (1 : ℝ≥0) x -
          Real.sigmoid x * ProbabilityTheory.gaussianPDFReal (-1) (1 : ℝ≥0) x := by
      rw [← integral_neg_eq_self (fun y : ℝ ↦
        ProbabilityTheory.gaussianPDFReal (-1) (1 : ℝ≥0) y -
          Real.sigmoid y * ProbabilityTheory.gaussianPDFReal (-1) (1 : ℝ≥0) y)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      have hsub : Real.sigmoid x = 1 - Real.sigmoid (-x) := by linarith [Real.sigmoid_neg x]
      have hpdf : ProbabilityTheory.gaussianPDFReal 1 (1 : ℝ≥0) x =
          ProbabilityTheory.gaussianPDFReal (-1) (1 : ℝ≥0) (-x) := by
        simp only [ProbabilityTheory.gaussianPDFReal_def]; ring_nf
      rw [hpdf, hsub]; ring
    rw [hγ1_eq, hneg_int,
      integral_sub (ProbabilityTheory.integrable_gaussianPDFReal (-1) (1 : ℝ≥0)) hint0,
      ProbabilityTheory.integral_gaussianPDFReal_eq_one (-1) (by simp), hγ0_eq]
  let φ : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 0 (1 : ℝ≥0)
  have hφ_int : Integrable φ := ProbabilityTheory.integrable_gaussianPDFReal 0 (1 : ℝ≥0)
  have hshift : γ 0 = ∫ y : ℝ, Real.sigmoid (y - 1) * φ y := by
    rw [hγ0_eq, ← integral_sub_right_eq_self
      (fun x : ℝ ↦ Real.sigmoid x * ProbabilityTheory.gaussianPDFReal (-1) (1 : ℝ≥0) x) 1]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have hpdf : ProbabilityTheory.gaussianPDFReal (-1) (1 : ℝ≥0) (y - 1) = φ y := by
      simp only [φ, ProbabilityTheory.gaussianPDFReal_def]; ring_nf
    rw [hpdf]
  have hint_a : Integrable (fun y : ℝ ↦ Real.sigmoid (y - 1) * φ y) := by
    simpa [sub_eq_add_neg] using integrable_sigmoid_mul_gaussianPDF 0 (-1)
  have hγ0_pos : 0 < γ 0 := hshift ▸ integral_mul_stdNormal_pos hint_a
    (fun y ↦ Real.sigmoid_nonneg _) (Real.sigmoid_pos (-1))
    fun y hy ↦ Real.sigmoid_monotone (by linarith [hy.1])
  have hγ0_lt : γ 0 < 1 / 2 := by
    have hshift_neg : γ 0 = ∫ y : ℝ, Real.sigmoid (-y - 1) * φ y := by
      rw [hshift, ← integral_neg_eq_self (fun z : ℝ ↦ Real.sigmoid (-z - 1) * φ z)]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by
        simp only [φ, ProbabilityTheory.gaussianPDFReal_def, neg_neg]; ring_nf)
    have hint_b : Integrable (fun y : ℝ ↦ Real.sigmoid (-y - 1) * φ y) := by
      have hmeas : Measurable (fun y : ℝ ↦ Real.sigmoid (-y - 1)) :=
        continuous_sigmoid.measurable.comp (by fun_prop)
      refine Integrable.mono' hφ_int
        (hmeas.mul (ProbabilityTheory.measurable_gaussianPDFReal 0 (1 : ℝ≥0))).aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      have hφ_nn := ProbabilityTheory.gaussianPDFReal_nonneg 0 (1 : ℝ≥0) y
      rw [Real.norm_of_nonneg (mul_nonneg (Real.sigmoid_nonneg _) hφ_nn)]
      exact mul_le_of_le_one_left hφ_nn (Real.sigmoid_le_one _)
    have hdiff_eq : 1 - 2 * γ 0 =
        ∫ y : ℝ, (1 - (Real.sigmoid (y - 1) + Real.sigmoid (-y - 1))) * φ y := by
      have had := integral_add hint_a hint_b
      rw [← hshift, ← hshift_neg] at had
      have hsub := integral_sub hφ_int (hint_a.add hint_b)
      dsimp only [Pi.add_apply] at hsub
      rw [ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 (by simp), had] at hsub
      rw [show 1 - 2 * γ 0 = 1 - (γ 0 + γ 0) by ring, ← hsub]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; ring)
    have hs0 : Real.sigmoid 0 = 1 / 2 := by rw [Real.sigmoid_zero, one_div]
    have hpos_diff : ∀ y : ℝ, 0 ≤ 1 - (Real.sigmoid (y - 1) + Real.sigmoid (-y - 1)) := fun y ↦ by
      have hsym1 : Real.sigmoid (y - 1) + Real.sigmoid (1 - y) = 1 := by
        have hneg := Real.sigmoid_neg (y - 1)
        rw [neg_sub] at hneg
        linarith
      linarith [Real.sigmoid_strictMono (by linarith : -y - 1 < 1 - y)]
    have hint_diff : Integrable (fun y : ℝ ↦
        (1 - (Real.sigmoid (y - 1) + Real.sigmoid (-y - 1))) * φ y) := by
      convert hφ_int.sub (hint_a.add hint_b) using 1
      ext y; simp only [Pi.sub_apply, Pi.add_apply]; ring
    have hc_pos : 0 < 1 / 2 - Real.sigmoid (-1) :=
      sub_pos.mpr (hs0 ▸ Real.sigmoid_strictMono (by norm_num))
    have hlt_pos : 0 < 1 - 2 * γ 0 := by
      rw [hdiff_eq]
      refine integral_mul_stdNormal_pos hint_diff hpos_diff hc_pos fun y hy ↦ ?_
      linarith [hs0 ▸ Real.sigmoid_monotone (by linarith [hy.2] : y - 1 ≤ 0),
        Real.sigmoid_monotone (by linarith [hy.1] : -y - 1 ≤ -1)]
    linarith
  exact ⟨hγ0_pos, hγ0_lt, hsym⟩

private lemma demoDetectorNet_opt_posterior (c : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {u : ℝ} (hu : 0 ≤ u) (harg : c * (1 - 2 * u) = Real.log (x / y)) (n : Fin 2) :
    mlpPosteriorApproximator NeuralNetwork.relu (demoDetectorNet c) u n =
      ((1 / 2 : ℝ) * (if n = 0 then x ^ 2 else y ^ 2)) /
        ((1 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * y ^ 2) := by
  have hneg : -c * (1 - 2 * u) = -Real.log (x / y) := by linear_combination -harg
  have hexp_pos : Real.exp (c * (1 - 2 * u)) = x / y := by
    rw [harg, Real.exp_log (div_pos hx hy)]
  have hexp_neg : Real.exp (-c * (1 - 2 * u)) = y / x := by
    rw [hneg, Real.exp_neg, Real.exp_log (div_pos hx hy), inv_div]
  have h1 : 0 < x ^ 2 + y ^ 2 := by positivity
  rcases (by fin_cases n <;> simp : n = 0 ∨ n = 1) with rfl | rfl <;>
  · rw [mlpPosteriorApproximator_def, PaperLib.InformationTheory.softmax_def]
    dsimp only
    rw [Fin.sum_univ_two, realize_demoDetectorNet _ hu 0, realize_demoDetectorNet _ hu 1]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, hexp_pos, hexp_neg]
    field_simp

private lemma demoDetectorNet_opt_eq_truePosterior {π : ProbabilityMeasure (Fin 2)}
    {γ : Fin 2 → ℝ} (hπ0 : priorProb π 0 = 1 / 2) (hπ1 : priorProb π 1 = 1 / 2)
    (hγ0 : 0 < γ 0) (hγ0lt : γ 0 < 1) (hγ1_eq : γ 1 = 1 - γ 0) :
    ∀ k ∈ Finset.range 3, ∀ n : Fin 2,
      mlpPosteriorApproximator NeuralNetwork.relu
        (demoDetectorNet (Real.log ((1 - γ 0) / γ 0))) (meanGridPoint 2 k) n =
        truePosteriorProb π 2 γ k n := by
  intro k hk n
  have hu_nn : 0 ≤ meanGridPoint 2 k := by rw [meanGridPoint_def]; positivity
  rcases (by rw [Finset.mem_range] at hk; omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · rw [demoDetectorNet_opt_posterior _ (sub_pos.mpr hγ0lt) hγ0 hu_nn
      (by rw [meanGridPoint_def]; norm_num) n]
    rcases (by fin_cases n <;> simp : n = 0 ∨ n = 1) with rfl | rfl <;>
    · rw [truePosteriorProb_def, meanMarginalProb_eq_add, binomialPointMass_def,
        binomialPointMass_def, hπ0, hπ1, hγ1_eq]
      norm_num
  · have harg : Real.log ((1 - γ 0) / γ 0) * (1 - 2 * meanGridPoint 2 1) = 0 := by
      rw [meanGridPoint_def]; norm_num
    have hneg : -Real.log ((1 - γ 0) / γ 0) * (1 - 2 * meanGridPoint 2 1) = 0 := by
      linear_combination -harg
    have hden : 0 < γ 0 * (1 - γ 0) := mul_pos hγ0 (sub_pos.mpr hγ0lt)
    rcases (by fin_cases n <;> simp : n = 0 ∨ n = 1) with rfl | rfl <;>
    · rw [mlpPosteriorApproximator_def, PaperLib.InformationTheory.softmax_def]
      dsimp only
      rw [Fin.sum_univ_two, realize_demoDetectorNet _ hu_nn 0, realize_demoDetectorNet _ hu_nn 1,
        truePosteriorProb_def, meanMarginalProb_eq_add, binomialPointMass_def,
        binomialPointMass_def, hπ0, hπ1, hγ1_eq]
      simp only [↓reduceIte, Fin.reduceEq, harg, hneg, Real.exp_zero, Nat.choose_one_right,
        Nat.cast_ofNat, pow_one, sub_sub_cancel]
      field_simp; ring
  · have harg : Real.log ((1 - γ 0) / γ 0) * (1 - 2 * meanGridPoint 2 2) =
        Real.log (γ 0 / (1 - γ 0)) := by
      rw [meanGridPoint_def]; norm_num; rw [← Real.log_inv ((1 - γ 0) / γ 0), inv_div]
    rw [demoDetectorNet_opt_posterior _ hγ0 (sub_pos.mpr hγ0lt) hu_nn harg n]
    rcases (by fin_cases n <;> simp : n = 0 ∨ n = 1) with rfl | rfl <;>
    · rw [truePosteriorProb_def, meanMarginalProb_eq_add, binomialPointMass_def,
        binomialPointMass_def, hπ0, hπ1, hγ1_eq]
      norm_num

/-- **End-to-End Non-Vacuity Witness**: Instantiates the Gaussian hypothesis testing model
$X \mid H_n \sim \mathcal{N}(\pm 1, \sigma^2)$ ($\sigma = 1$, $\mathrm{SNR} = 1/\sigma^2 = 1$), a
3-hidden-layer width-20 (`hiddenDim = [20, 20, 20]`) ReLU probability controller
`mlpProbabilityController` on `NeuralNetwork.ANNChain 1 1`, the random dithered quantizer
`ditherQuantizerKernel`, the empirical average law `meanQuantizedLaw`, a 3-hidden-layer width-30
(`hiddenDim = [30, 30, 30]`) ReLU posterior approximator `mlpPosteriorApproximator` on
`NeuralNetwork.ANNChain 1 2` achieving $D_{KL}^{\mathrm{binary}} = 0$ and attaining `meanMAPDEP`,
and an untrained uniform posterior approximator with strictly positive
$D_{KL}^{\mathrm{binary}} > 0$. -/
theorem exists_endToEnd_gaussian_dl_witness :
    ∃ (π : ProbabilityMeasure (Fin 2)) (Φ : NeuralNetwork.ANNChain 1 1)
      (Θ_opt Θ_init : NeuralNetwork.ANNChain 1 2),
      let σ : ℝ := 1
      let hσ : 0 < σ := one_pos
      let obsLaw := gaussianHypothesisLaw σ hσ
      let G := mlpProbabilityController NeuralNetwork.relu Φ
      let hG_meas := measurable_mlpProbabilityController NeuralNetwork.measurable_relu Φ
      let hG_mem := mlpProbabilityController_mem_Icc NeuralNetwork.relu Φ
      let κ := ditherQuantizerKernel G hG_meas hG_mem
      let γ := binaryQuantizedOneProb obsLaw κ
      let P_bar := meanQuantizedLaw 2 obsLaw κ
      let F_opt := mlpPosteriorApproximator NeuralNetwork.relu Θ_opt
      let hF_opt_meas :=
        measurable_mlpPosteriorApproximator NeuralNetwork.measurable_relu Θ_opt
      let hF_opt_nonneg := mlpPosteriorApproximator_nonneg NeuralNetwork.relu Θ_opt
      let hF_opt_sum := sum_mlpPosteriorApproximator_eq_one NeuralNetwork.relu Θ_opt
      let F_init := mlpPosteriorApproximator NeuralNetwork.relu Θ_init
      Φ.hiddenDim = [20, 20, 20] ∧
      Θ_opt.hiddenDim = [30, 30, 30] ∧
      Θ_init.hiddenDim = [30, 30, 30] ∧
      gaussianSNR σ = 1 ∧
      (obsLaw 0 : Measure ℝ) = volume.withDensity (fun x ↦ ENNReal.ofReal
        (ProbabilityTheory.gaussianPDFReal (-1) (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) x)) ∧
      (obsLaw 1 : Measure ℝ) = volume.withDensity (fun x ↦ ENNReal.ofReal
        (ProbabilityTheory.gaussianPDFReal 1 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) x)) ∧
      binaryAvgKLDiv π 2 γ F_opt = 0 ∧
      expectedPosteriorKL π 2 γ F_opt hF_opt_meas hF_opt_nonneg hF_opt_sum = 0 ∧
      meanDetectionErrorProb π 2 P_bar (approxPosteriorDetectorKernel F_opt hF_opt_meas) =
        meanMAPDEP π 2 P_bar ∧
      meanDetectionErrorProb π 2 P_bar (meanMapDetectorKernel π P_bar) =
        meanMAPDEP π 2 P_bar ∧
      0 < meanMAPDEP π 2 P_bar ∧
      meanMAPDEP π 2 P_bar < 1 / 2 ∧
      0 < binaryAvgKLDiv π 2 γ F_init := by
  let p0nn : Fin 2 → ℝ≥0 := fun _ ↦ 1 / 2
  have hp0 : ∑ n : Fin 2, (p0nn n : ℝ≥0∞) = 1 := by
    rw [Fin.sum_univ_two, ← ENNReal.coe_add]; norm_num [p0nn]
  let π : ProbabilityMeasure (Fin 2) :=
    ⟨(PMF.ofFintype (fun n ↦ (p0nn n : ℝ≥0∞)) hp0).toMeasure, inferInstance⟩
  have hπ0 : priorProb π 0 = 1 / 2 := by rw [priorProb_def, measureReal_def]; simp [π, p0nn]
  have hπ1 : priorProb π 1 = 1 / 2 := by rw [priorProb_def, measureReal_def]; simp [π, p0nn]
  let κ := ditherQuantizerKernel (mlpProbabilityController NeuralNetwork.relu demoQuantizerNet)
    (measurable_mlpProbabilityController NeuralNetwork.measurable_relu demoQuantizerNet)
    (mlpProbabilityController_mem_Icc NeuralNetwork.relu demoQuantizerNet)
  let γ := binaryQuantizedOneProb (gaussianHypothesisLaw 1 one_pos) κ
  rcases demo_gamma_bounds with ⟨hγ0_pos, hγ0_lt, hγ1_eq⟩
  have hγ1_eq' : γ 1 = 1 - γ 0 := hγ1_eq
  have hγ0_lt1 : γ 0 < 1 := by linarith
  let Θ_opt := demoDetectorNet (Real.log ((1 - γ 0) / γ 0))
  let Θ_init := demoDetectorNet 0
  have hγ_mem := binaryQuantizedOneProb_mem_Icc (gaussianHypothesisLaw 1 one_pos) κ
  have hnn := mlpPosteriorApproximator_nonneg NeuralNetwork.relu
  have hsum1 := sum_mlpPosteriorApproximator_eq_one NeuralNetwork.relu
  have hsupp : ∀ Θ : NeuralNetwork.ANNChain 1 2, ∀ k ∈ Finset.range 3, ∀ n : Fin 2,
      0 < priorProb π n * binomialPointMass 2 γ k n →
        0 < mlpPosteriorApproximator NeuralNetwork.relu Θ (meanGridPoint 2 k) n :=
    fun Θ _ _ n _ ↦ mlpPosteriorApproximator_pos NeuralNetwork.relu Θ _ n
  have hkl_zero : binaryAvgKLDiv π 2 γ
      (mlpPosteriorApproximator NeuralNetwork.relu Θ_opt) = 0 :=
    (binaryAvgKLDiv_eq_zero_iff π 2 hγ_mem _ (hnn Θ_opt) (hsum1 Θ_opt) (hsupp Θ_opt)).mpr
      (fun k hk _ n ↦ demoDetectorNet_opt_eq_truePosterior hπ0 hπ1 hγ0_pos hγ0_lt1 hγ1_eq' k hk n)
  have hexp_kl_zero : expectedPosteriorKL π 2 γ
      (mlpPosteriorApproximator NeuralNetwork.relu Θ_opt)
      (measurable_mlpPosteriorApproximator NeuralNetwork.measurable_relu Θ_opt)
      (hnn Θ_opt) (hsum1 Θ_opt) = 0 := by
    rw [expectedPosteriorKL_eq_binaryAvgKLDiv π 2 hγ_mem _ _ _ _ (hsupp Θ_opt),
      hkl_zero, ENNReal.ofReal_zero]
  have happrox_min := meanDetectionErrorProb_approxPosteriorDetector_eq_min π 2
    (gaussianHypothesisLaw 1 one_pos) κ (mlpPosteriorApproximator NeuralNetwork.relu Θ_opt)
    (measurable_mlpPosteriorApproximator NeuralNetwork.measurable_relu Θ_opt)
    (hnn Θ_opt) (hsum1 Θ_opt) (hsupp Θ_opt) hkl_zero
  have hmap_min := meanDetectionErrorProb_meanMapDetectorKernel π 2
    (meanQuantizedLaw 2 (gaussianHypothesisLaw 1 one_pos) κ)
  have hmapdep_val :
      meanMAPDEP π 2 (meanQuantizedLaw 2 (gaussianHypothesisLaw 1 one_pos) κ) = γ 0 := by
    rw [← (opt_mean_fusion π 2 (gaussianHypothesisLaw 1 one_pos) κ).2]
    change binaryMAPDEP π 2 γ = γ 0
    rw [binaryMAPDEP_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hπ0, hπ1, hγ1_eq']
    have hsub : 1 - (1 - γ 0) = γ 0 := by ring
    have h21 : 2 - 1 = 1 := rfl
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
      Nat.cast_ofNat, Nat.sub_zero, Nat.sub_self, h21, pow_zero, pow_one, mul_one, one_mul, hsub]
    have h0_lt : (1 / 2 : ℝ) * γ 0 ^ 2 ≤ (1 / 2 : ℝ) * (1 - γ 0) ^ 2 := by nlinarith
    have hmid : (1 / 2 : ℝ) * (1 - γ 0) * γ 0 = (1 / 2 : ℝ) * γ 0 * (1 - γ 0) := by ring
    rw [min_eq_right h0_lt, min_eq_left h0_lt, hmid, min_self]; ring
  have hkl_init_pos : 0 < binaryAvgKLDiv π 2 γ
      (mlpPosteriorApproximator NeuralNetwork.relu Θ_init) := by
    refine lt_of_le_of_ne (binaryAvgKLDiv_nonneg π 2 hγ_mem _ (hnn Θ_init) (hsum1 Θ_init)
      (hsupp Θ_init)) fun heq ↦ ?_
    have hpost := (binaryAvgKLDiv_eq_zero_iff π 2 hγ_mem _ (hnn Θ_init) (hsum1 Θ_init)
      (hsupp Θ_init)).mp heq.symm
    have hM0_pos : 0 < meanMarginalProb π 2 γ 0 := by
      rw [meanMarginalProb_eq_add, binomialPointMass_def, binomialPointMass_def, hπ0, hπ1, hγ1_eq']
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero,
        sub_sub_cancel]; positivity
    have h0_eq : mlpPosteriorApproximator NeuralNetwork.relu Θ_init (meanGridPoint 2 0) 0 =
        truePosteriorProb π 2 γ 0 0 := hpost 0 (by decide) hM0_pos 0
    have hF_init_0 :
        mlpPosteriorApproximator NeuralNetwork.relu Θ_init (meanGridPoint 2 0) 0 = 1 / 2 := by
      rw [mlpPosteriorApproximator_def, PaperLib.InformationTheory.softmax_def]
      dsimp only
      rw [Fin.sum_univ_two,
        realize_demoDetectorNet 0 (by rw [meanGridPoint_def]; positivity) 0,
        realize_demoDetectorNet 0 (by rw [meanGridPoint_def]; positivity) 1]; norm_num
    rw [hF_init_0, truePosteriorProb_def, meanMarginalProb_eq_add, binomialPointMass_def,
      binomialPointMass_def, hπ0, hπ1, hγ1_eq'] at h0_eq
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero,
      sub_sub_cancel] at h0_eq
    rw [eq_div_iff (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * (1 - γ 0) ^ 2 +
      (1 / 2 : ℝ) * γ 0 ^ 2).ne'] at h0_eq
    nlinarith
  have hdens := gaussianHypothesisLaw_eq_withDensity 1 one_pos
  have hsnr : gaussianSNR 1 = 1 := by rw [gaussianSNR_def]; norm_num
  exact ⟨π, demoQuantizerNet, Θ_opt, Θ_init, rfl, rfl, rfl, hsnr, hdens.1, hdens.2, hkl_zero,
    hexp_kl_zero, happrox_min, hmap_min, hmapdep_val ▸ hγ0_pos, hmapdep_val ▸ hγ0_lt,
    hkl_init_pos⟩

end GaussianSimulationModel

end Papers.arxiv_2404_00309
