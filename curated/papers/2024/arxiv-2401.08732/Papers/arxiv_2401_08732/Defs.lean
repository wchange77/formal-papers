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

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Core Definitions for MCMI Bayes Conditional Distribution Estimation in Knowledge Distillation

Canonical probability-simplex, statistical-risk, Bayes conditional probability distribution (BCPD),
knowledge-distillation (KD), conditional mutual information (CMI), temperature-softmax, and maximum
conditional mutual information (MCMI) definitions for `arXiv:2401.08732v1`.

All class probability vectors live on the canonical Mathlib standard simplex
`Convexity.StdSimplex ℝ L` (with one-hot vectors `Convexity.StdSimplex.single y`), discrete
Kullback–Leibler divergence reuses `InformationTheory.discreteKLDiv`, and conditional label laws on
arbitrary measurable input spaces (including $\mathbb{R}^d$) are disintegrated via
`MeasureTheory.Measure.condKernel`.

## Main declarations

* `Papers.arxiv_2401_08732.simplexEntropy`,
  `Papers.arxiv_2401_08732.simplexCrossEntropy`,
  `Papers.arxiv_2401_08732.simplexKLDiv`,
  `Papers.arxiv_2401_08732.simplexToPMF`,
  `Papers.arxiv_2401_08732.measureToSimplex`: Shannon entropy, cross-entropy, and KL divergence
  on `StdSimplex ℝ L`, together with Gibbs' inequality, exact equality characterization, and bridges
  to `PMF L` and `Measure L`.
* `Papers.arxiv_2401_08732.bcpd`,
  `Papers.arxiv_2401_08732.expectedRisk`,
  `Papers.arxiv_2401_08732.crossEntropyLoss`,
  `Papers.arxiv_2401_08732.crossEntropyRisk`,
  `Papers.arxiv_2401_08732.IsArgmaxPredictor`,
  `Papers.arxiv_2401_08732.argmaxPredictor`,
  `Papers.arxiv_2401_08732.errorRate`,
  `Papers.arxiv_2401_08732.accuracy`: population Bayes conditional probability distribution
  $P_X^*$, general and cross-entropy classification risk, argmax prediction, error rate, and
  accuracy.
* `Papers.arxiv_2401_08732.empDatasetMeasure`,
  `Papers.arxiv_2401_08732.empCrossEntropyRisk`,
  `Papers.arxiv_2401_08732.empLogLikelihood`,
  `Papers.arxiv_2401_08732.empKDRisk`,
  `Papers.arxiv_2401_08732.kdCombinedLoss`,
  `Papers.arxiv_2401_08732.tempSoftmax`: empirical dataset measure, one-hot empirical risk,
  empirical log-likelihood, empirical teacher-to-student KD risk, combined student training loss,
  and temperature-scaled softmax classifiers.
* `Papers.arxiv_2401_08732.classCentroid`,
  `Papers.arxiv_2401_08732.modelCMI`,
  `Papers.arxiv_2401_08732.classSampleSet`,
  `Papers.arxiv_2401_08732.empClassCentroid`,
  `Papers.arxiv_2401_08732.empClassCentroidSimplex`,
  `Papers.arxiv_2401_08732.empCMI`,
  `Papers.arxiv_2401_08732.mcmiObjective`,
  `Papers.arxiv_2401_08732.mcmiFrozenObjective`: population and empirical class-conditional
  output centroids $Q^Y$ and $Q_{\mathrm{emp}}^y$, model and empirical CMI functionals, exact MCMI
  training objective, and frozen-centroid fine-tuning objective.

## Source correspondence

In `main.tex` (`arXiv:2401.08732v1`):
* Section 3.1 (`main.tex:140-147`): `simplexEntropy`, `simplexCrossEntropy`, `simplexKLDiv`.
* Section 3.2, `\label{eq:risk}` (`main.tex:161-170`) and `\label{eq:cross}` (`main.tex:171-174`):
  `bcpd`, `expectedRisk`, `crossEntropyLoss`, `crossEntropyRisk`, `IsArgmaxPredictor`,
  `argmaxPredictor`, `errorRate`, `accuracy`.
* Section 3.2–3.3, `\label{eqn:empirical-risk-one-hot}` (`main.tex:185-189`), `\label{eq:LLloss}`
  (`main.tex:195-198`), `\label{eq:emp-student}` (`main.tex:200-204`), `\label{eq:emp-tar}`
  (`main.tex:715-719`), and `\label{eq:KDOnjective}` (`main.tex:835-837`): `empCrossEntropyRisk`,
  `empLogLikelihood`, `empKDRisk`, `kdCombinedLoss`.
* Section 4.2, `\label{eq:CMI}` (`main.tex:245-248`), `\label{eq:emp_CMI}` (`main.tex:250-251`),
  and `\label{eq:Qemp}` (`main.tex:252-253`): `classCentroid`, `modelCMI`, `classSampleSet`,
  `empClassCentroid`, `empClassCentroidSimplex`, `empCMI`.
* Section 4.3 (`main.tex:274-283`): `tempSoftmax`.
* Section 5, `\label{eq:lossMCMI}` (`main.tex:330-351`): `mcmiObjective`, `mcmiFrozenObjective`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08732

open Convexity InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

section SimplexInformation

variable {L : Type*} [Fintype L]

/-- Discrete Shannon entropy $H(P) = \sum_{c \in L} -P[c] \log P[c]$ of a probability vector
$P \in \Delta^L$ on a finite label type $L$. -/
def simplexEntropy (p : StdSimplex ℝ L) : ℝ :=
  ∑ c : L, Real.negMulLog (p.weights c)

lemma simplexEntropy_def (p : StdSimplex ℝ L) :
    simplexEntropy p = ∑ c : L, Real.negMulLog (p.weights c) := by rfl

/-- Cross-entropy $H(P_1, P_2) = \sum_{c \in L} -P_1[c] \log P_2[c]$ between probability vectors
$P_1, P_2 \in \Delta^L$. -/
def simplexCrossEntropy (p q : StdSimplex ℝ L) : ℝ :=
  ∑ c : L, -p.weights c * Real.log (q.weights c)

lemma simplexCrossEntropy_def (p q : StdSimplex ℝ L) :
    simplexCrossEntropy p q = ∑ c : L, -p.weights c * Real.log (q.weights c) := by rfl

/-- Kullback–Leibler divergence $\mathrm{KL}(P_1 \Vert P_2) = \sum_{c \in L} P_1[c] \log(P_1[c] /
P_2[c])$ between probability vectors $P_1, P_2 \in \Delta^L$. -/
def simplexKLDiv (p q : StdSimplex ℝ L) : ℝ :=
  discreteKLDiv p.weights q.weights

lemma simplexKLDiv_def (p q : StdSimplex ℝ L) :
    simplexKLDiv p q = discreteKLDiv p.weights q.weights := by rfl

/-- Unfiltered sum representation of `simplexKLDiv`. -/
theorem simplexKLDiv_eq_sum (p q : StdSimplex ℝ L) :
    simplexKLDiv p q = ∑ c : L, p.weights c * Real.log (p.weights c / q.weights c) := by
  rw [simplexKLDiv_def, discreteKLDiv_eq_sum]

/-- Canonical conversion of a point `p : StdSimplex ℝ L` into a probability mass function `PMF L`.
-/
def simplexToPMF (p : StdSimplex ℝ L) : PMF L :=
  PMF.ofFintype (fun c ↦ ENNReal.ofReal (p.weights c)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun c _ ↦ p.weights_nonneg c, p.total_of_fintype,
      ENNReal.ofReal_one])

@[simp, grind =]
lemma simplexToPMF_apply (p : StdSimplex ℝ L) (c : L) :
    simplexToPMF p c = ENNReal.ofReal (p.weights c) := by
  exact PMF.ofFintype_apply _ c

lemma toReal_simplexToPMF_apply (p : StdSimplex ℝ L) (c : L) :
    (simplexToPMF p c).toReal = p.weights c := by
  rw [simplexToPMF_apply, ENNReal.toReal_ofReal (p.weights_nonneg c)]

/-- Canonical conversion of a probability measure on a finite measurable singleton space `L` into
`StdSimplex ℝ L`. -/
def measureToSimplex [MeasurableSpace L] [MeasurableSingletonClass L] (μ : Measure L)
    [IsProbabilityMeasure μ] : StdSimplex ℝ L where
  weights := Finsupp.equivFunOnFinite.symm fun c ↦ μ.real {c}
  nonneg c := by simp
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    have huniv : (Set.univ : Set L) = ↑(Finset.univ : Finset L) := by simp
    have hsum : (∑ c : L, μ.real {c}) = 1 := by
      rw [← probReal_univ (μ := μ), huniv, Measure.real, ← sum_measure_singleton,
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]
      rfl
    simp [hsum]

@[simp, grind =]
lemma weights_measureToSimplex_apply [MeasurableSpace L] [MeasurableSingletonClass L]
    (μ : Measure L) [IsProbabilityMeasure μ] (c : L) :
    (measureToSimplex μ).weights c = μ.real {c} := by
  simp [measureToSimplex]

/-- `simplexEntropy` coincides with `pmfShannonEntropyReal` on `simplexToPMF`. -/
theorem simplexEntropy_eq_pmfShannonEntropyReal (p : StdSimplex ℝ L) :
    simplexEntropy p = pmfShannonEntropyReal (simplexToPMF p) := by
  simp [simplexEntropy_def, pmfShannonEntropyReal_def]

/-- Shannon entropy of a one-hot probability vector vanishes. -/
@[simp, grind =]
theorem simplexEntropy_single (y : L) : simplexEntropy (StdSimplex.single y) = 0 := by
  classical
  rw [simplexEntropy_def]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases hc : c = y <;> simp [StdSimplex.weights_single, hc]

/-- Shannon entropy on `StdSimplex ℝ L` is nonnegative. -/
theorem simplexEntropy_nonneg (p : StdSimplex ℝ L) : 0 ≤ simplexEntropy p := by
  rw [simplexEntropy_eq_pmfShannonEntropyReal]
  exact pmfShannonEntropyReal_nonneg _

/-- Cross-entropy of a distribution with itself equals its Shannon entropy. -/
@[simp, grind =]
theorem simplexCrossEntropy_self (p : StdSimplex ℝ L) :
    simplexCrossEntropy p p = simplexEntropy p := by
  simp only [simplexCrossEntropy_def, simplexEntropy_def, Real.negMulLog]

/-- Cross-entropy of a one-hot vector $\mathbf{e}(y)$ against $q$ equals $-\log q[y]$. -/
@[simp, grind =]
theorem simplexCrossEntropy_single_left (y : L) (q : StdSimplex ℝ L) :
    simplexCrossEntropy (StdSimplex.single y) q = -Real.log (q.weights y) := by
  classical
  rw [simplexCrossEntropy_def, Finset.sum_eq_single y]
  · simp [StdSimplex.weights_single]
  · intro c _ hcy
    simp [StdSimplex.weights_single, Ne.symm hcy]
  · intro hy
    exact absurd (Finset.mem_univ y) hy

/-- Inner-product representation $H(P_1, P_2) = -P_1^\top \cdot \log(P_2)$. -/
theorem simplexCrossEntropy_eq_neg_dotProduct (p q : StdSimplex ℝ L) :
    simplexCrossEntropy p q = -(p.weights ⬝ᵥ fun c ↦ Real.log (q.weights c)) := by
  simp only [simplexCrossEntropy_def, dotProduct, neg_mul, Finset.sum_neg_distrib]

/-- Cross-entropy on `StdSimplex ℝ L` is nonnegative. -/
theorem simplexCrossEntropy_nonneg (p q : StdSimplex ℝ L) :
    0 ≤ simplexCrossEntropy p q := by
  rw [simplexCrossEntropy_def]
  refine Finset.sum_nonneg fun c _ ↦ ?_
  by_cases hq : q.weights c = 0
  · simp [hq]
  · have hq_pos : 0 < q.weights c := lt_of_le_of_ne (q.weights_nonneg c) (Ne.symm hq)
    have hlog : Real.log (q.weights c) ≤ 0 :=
      Real.log_nonpos hq_pos.le (q.weights_apply_le_one c)
    nlinarith [p.weights_nonneg c]

/-- Under support domination, `pmfCrossEntropy` on `simplexToPMF` coincides with
`ENNReal.ofReal (simplexCrossEntropy p q)`. -/
theorem pmfCrossEntropy_simplexToPMF {p q : StdSimplex ℝ L}
    (hsupp : ∀ c : L, q.weights c = 0 → p.weights c = 0) :
    pmfCrossEntropy (simplexToPMF p) (simplexToPMF q) =
      ENNReal.ofReal (simplexCrossEntropy p q) := by
  have hsub : (simplexToPMF p).support ⊆ (simplexToPMF q).support := fun c hc ↦ by
    rw [PMF.mem_support_iff, simplexToPMF_apply] at hc ⊢
    have hp_pos : 0 < p.weights c := ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hc)
    have hq_ne : q.weights c ≠ 0 := mt (hsupp c) hp_pos.ne'
    exact (ENNReal.ofReal_pos.2 (lt_of_le_of_ne (q.weights_nonneg c) hq_ne.symm)).ne'
  rw [pmfCrossEntropy_fintype hsub, simplexCrossEntropy_def]
  simp_rw [toReal_simplexToPMF_apply]

/-- KL divergence of a simplex distribution with itself vanishes. -/
@[simp, grind =]
theorem simplexKLDiv_self (p : StdSimplex ℝ L) : simplexKLDiv p p = 0 := by
  rw [simplexKLDiv_def, discreteKLDiv_self]

/-- Decomposition $H(P_1, P_2) = H(P_1) + \mathrm{KL}(P_1 \Vert P_2)$ whenever
$\mathrm{supp}(P_1) \subseteq \mathrm{supp}(P_2)$. -/
theorem simplexCrossEntropy_eq_add_simplexKLDiv {p q : StdSimplex ℝ L}
    (hsupp : ∀ c : L, q.weights c = 0 → p.weights c = 0) :
    simplexCrossEntropy p q = simplexEntropy p + simplexKLDiv p q := by
  rw [simplexCrossEntropy_def, simplexEntropy_def, simplexKLDiv_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hp : p.weights c = 0
  · simp [hp]
  · have hq : q.weights c ≠ 0 := mt (hsupp c) hp
    rw [Real.negMulLog, Real.log_div hp hq]
    ring

/-- Gibbs' nonnegativity of KL divergence on `StdSimplex ℝ L` under support domination. -/
theorem simplexKLDiv_nonneg {p q : StdSimplex ℝ L}
    (hsupp : ∀ c : L, q.weights c = 0 → p.weights c = 0) :
    0 ≤ simplexKLDiv p q := by
  rw [simplexKLDiv_def]
  exact discreteKLDiv_nonneg p.weights_nonneg q.weights_nonneg p.total_of_fintype
    q.total_of_fintype hsupp

private lemma kl_summand_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : v = 0 → u = 0) :
    0 ≤ u * Real.log (u / v) - (u - v) := by
  by_cases hu0 : u = 0
  · simp [hu0, hv]
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm (mt huv hu0))
    have hlog := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
    rw [show Real.log (v / u) = -Real.log (u / v) by rw [← inv_div, Real.log_inv]] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hu_pos.le
    have hsimp : u * (v / u - 1) = v - u := by field_simp [hu_pos.ne']
    linarith

private lemma kl_summand_eq_zero_iff {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : v = 0 → u = 0) :
    u * Real.log (u / v) - (u - v) = 0 ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; by_cases hu0 : u = 0 <;> simp [hu0]⟩
  by_cases hu0 : u = 0
  · simp only [hu0, zero_mul, zero_sub, neg_eq_zero] at h
    linarith
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm (mt huv hu0))
    have hdiv_pos : 0 < v / u := div_pos hv_pos hu_pos
    have hsimp : u * (v / u - 1) = v - u := by field_simp [hu_pos.ne']
    have hinv : Real.log (v / u) = -Real.log (u / v) := by rw [← inv_div, Real.log_inv]
    have hlog_eq : Real.log (v / u) = v / u - 1 := by
      have hmul : u * Real.log (v / u) = u * (v / u - 1) := by
        rw [hinv, mul_neg, hsimp]
        linarith
      exact mul_left_cancel₀ hu_pos.ne' hmul
    have h1 : v / u = 1 := by
      by_contra hne
      exact (Real.log_lt_sub_one_of_pos hdiv_pos hne).ne hlog_eq
    exact ((div_eq_one_iff_eq hu_pos.ne').1 h1).symm

/-- Exact equality characterization of Gibbs' inequality on `StdSimplex ℝ L`: under support
domination, $\mathrm{KL}(P_1 \Vert P_2) = 0$ if and only if $P_1 = P_2$. -/
theorem simplexKLDiv_eq_zero_iff {p q : StdSimplex ℝ L}
    (hsupp : ∀ c : L, q.weights c = 0 → p.weights c = 0) :
    simplexKLDiv p q = 0 ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ simplexKLDiv_self p⟩
  have hsum : ∑ c : L, (p.weights c * Real.log (p.weights c / q.weights c) -
      (p.weights c - q.weights c)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← simplexKLDiv_eq_sum, h,
      p.total_of_fintype, q.total_of_fintype, sub_self, sub_zero]
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦
    kl_summand_nonneg (p.weights_nonneg c) (q.weights_nonneg c) (hsupp c)).1 hsum
  ext c
  exact (kl_summand_eq_zero_iff (p.weights_nonneg c) (q.weights_nonneg c) (hsupp c)).1
    (hterm c (Finset.mem_univ c))

end SimplexInformation

section PopulationRiskAndBCPD

/-- Pointwise cross-entropy loss $\ell(y, P) = -\log(P[y])$. -/
def crossEntropyLoss {L : Type*} (y : L) (p : StdSimplex ℝ L) : ℝ :=
  -Real.log (p.weights y)

@[simp, grind =]
lemma crossEntropyLoss_apply {L : Type*} (y : L) (p : StdSimplex ℝ L) :
    crossEntropyLoss y p = -Real.log (p.weights y) := by rfl

/-- Pointwise cross-entropy loss equals $-\mathbf{e}(y)^\top \cdot \log(P)$ and coincides with
`simplexCrossEntropy (StdSimplex.single y) p`. -/
theorem crossEntropyLoss_eq_neg_dotProduct_single {L : Type*} [Fintype L] (y : L)
    (p : StdSimplex ℝ L) :
    crossEntropyLoss y p =
      -((StdSimplex.single (R := ℝ) y).weights ⬝ᵥ fun c ↦ Real.log (p.weights c)) := by
  rw [← simplexCrossEntropy_eq_neg_dotProduct, simplexCrossEntropy_single_left,
    crossEntropyLoss_apply]

/-- Predicate stating that $\tilde{y}(x) \in \arg\max_{c \in L} P_x[c]$ for every input $x$. -/
def IsArgmaxPredictor {𝒳 L : Type*} (f : 𝒳 → StdSimplex ℝ L) (yTilde : 𝒳 → L) : Prop :=
  ∀ (x : 𝒳) (c : L), (f x).weights c ≤ (f x).weights (yTilde x)

@[simp, grind =]
lemma isArgmaxPredictor_iff {𝒳 L : Type*} (f : 𝒳 → StdSimplex ℝ L) (yTilde : 𝒳 → L) :
    IsArgmaxPredictor f yTilde ↔ ∀ (x : 𝒳) (c : L), (f x).weights c ≤ (f x).weights (yTilde x) :=
  Iff.rfl

/-- Canonical tie-breaking $\arg\max$ label predictor selecting the smallest label in a linearly
ordered finite nonempty label set `L` (such as `Fin C`) that attains $\max_{c \in L} P_x[c]$. -/
def argmaxPredictor {𝒳 L : Type*} [Fintype L] [LinearOrder L] [Nonempty L]
    (f : 𝒳 → StdSimplex ℝ L) (x : 𝒳) : L :=
  let m := Finset.univ.sup' Finset.univ_nonempty fun c ↦ (f x).weights c
  have hne : (Finset.univ.filter fun c : L ↦ (f x).weights c = m).Nonempty := by
    obtain ⟨c₀, _, hc₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty fun c : L ↦ (f x).weights c
    exact ⟨c₀, Finset.mem_filter.2 ⟨Finset.mem_univ c₀, hc₀.symm⟩⟩
  (Finset.univ.filter fun c : L ↦ (f x).weights c = m).min' hne

/-- `argmaxPredictor f` always selects a global maximizer of `(f x).weights`. -/
theorem isArgmaxPredictor_argmaxPredictor {𝒳 L : Type*} [Fintype L] [LinearOrder L] [Nonempty L]
    (f : 𝒳 → StdSimplex ℝ L) :
    IsArgmaxPredictor f (argmaxPredictor f) := by
  intro x c
  dsimp only [argmaxPredictor]
  set m := Finset.univ.sup' Finset.univ_nonempty fun k : L ↦ (f x).weights k
  set S := Finset.univ.filter fun k : L ↦ (f x).weights k = m
  have hne : S.Nonempty := by
    obtain ⟨c₀, _, hc₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty fun k : L ↦ (f x).weights k
    exact ⟨c₀, Finset.mem_filter.2 ⟨Finset.mem_univ c₀, hc₀.symm⟩⟩
  have hmem : S.min' hne ∈ S := Finset.min'_mem S hne
  rw [(Finset.mem_filter.1 hmem).2]
  exact Finset.le_sup' (fun k : L ↦ (f x).weights k) (Finset.mem_univ c)

/-- Bayes conditional probability distribution (BCPD) $P_x^* = [\Pr(Y = y \mid X = x)]_{y \in L}
\in \Delta^L$ induced by a finite joint measure $\rho$ on $\mathcal{X} \times L$ via kernel
disintegration `ρ.condKernel`. -/
def bcpd {𝒳 L : Type*} [MeasurableSpace 𝒳] [Fintype L] [MeasurableSpace L]
    [MeasurableSingletonClass L] [StandardBorelSpace L] [Nonempty L]
    (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] (x : 𝒳) : StdSimplex ℝ L :=
  measureToSimplex (ρ.condKernel x)

lemma bcpd_def {𝒳 L : Type*} [MeasurableSpace 𝒳] [Fintype L] [MeasurableSpace L]
    [MeasurableSingletonClass L] [StandardBorelSpace L] [Nonempty L]
    (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] (x : 𝒳) :
    bcpd ρ x = measureToSimplex (ρ.condKernel x) := by rfl

@[simp, grind =]
lemma weights_bcpd_apply {𝒳 L : Type*} [MeasurableSpace 𝒳] [Fintype L] [MeasurableSpace L]
    [MeasurableSingletonClass L] [StandardBorelSpace L] [Nonempty L]
    (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] (x : 𝒳) (y : L) :
    (bcpd ρ x).weights y = (ρ.condKernel x).real {y} := by
  simp [bcpd]

/-- Population classification risk $R(f, \ell) = \mathbb{E}_{(X, Y) \sim \rho}[\ell(Y, f(X))]$. -/
def expectedRisk {𝒳 L : Type*} [MeasurableSpace 𝒳] [MeasurableSpace L] (ρ : Measure (𝒳 × L))
    (ℓ : L → StdSimplex ℝ L → ℝ) (f : 𝒳 → StdSimplex ℝ L) : ℝ :=
  ∫ z, ℓ z.2 (f z.1) ∂ρ

lemma expectedRisk_def {𝒳 L : Type*} [MeasurableSpace 𝒳] [MeasurableSpace L]
    (ρ : Measure (𝒳 × L)) (ℓ : L → StdSimplex ℝ L → ℝ) (f : 𝒳 → StdSimplex ℝ L) :
    expectedRisk ρ ℓ f = ∫ z, ℓ z.2 (f z.1) ∂ρ := by rfl

/-- Population cross-entropy risk $R(f, \mathrm{H}) = \mathbb{E}_{(X, Y) \sim \rho}[-\log(P_X[Y])]$.
-/
def crossEntropyRisk {𝒳 L : Type*} [MeasurableSpace 𝒳] [MeasurableSpace L] (ρ : Measure (𝒳 × L))
    (f : 𝒳 → StdSimplex ℝ L) : ℝ :=
  expectedRisk ρ crossEntropyLoss f

lemma crossEntropyRisk_def {𝒳 L : Type*} [MeasurableSpace 𝒳] [MeasurableSpace L]
    (ρ : Measure (𝒳 × L)) (f : 𝒳 → StdSimplex ℝ L) :
    crossEntropyRisk ρ f = expectedRisk ρ crossEntropyLoss f := by rfl

/-- Classification error rate $\epsilon = \Pr_{(X, Y) \sim \rho}(\tilde{y}(X) \neq Y)$. -/
def errorRate {𝒳 L : Type*} [MeasurableSpace 𝒳] [MeasurableSpace L] (ρ : Measure (𝒳 × L))
    (yTilde : 𝒳 → L) : ℝ :=
  ρ.real {z : 𝒳 × L | yTilde z.1 ≠ z.2}

lemma errorRate_def {𝒳 L : Type*} [MeasurableSpace 𝒳] [MeasurableSpace L] (ρ : Measure (𝒳 × L))
    (yTilde : 𝒳 → L) :
    errorRate ρ yTilde = ρ.real {z : 𝒳 × L | yTilde z.1 ≠ z.2} := by rfl

/-- Classification accuracy $1 - \epsilon = 1 - \Pr_{(X, Y) \sim \rho}(\tilde{y}(X) \neq Y)$. -/
def accuracy {𝒳 L : Type*} [MeasurableSpace 𝒳] [MeasurableSpace L] (ρ : Measure (𝒳 × L))
    (yTilde : 𝒳 → L) : ℝ :=
  1 - errorRate ρ yTilde

@[simp, grind =]
lemma accuracy_def {𝒳 L : Type*} [MeasurableSpace 𝒳] [MeasurableSpace L] (ρ : Measure (𝒳 × L))
    (yTilde : 𝒳 → L) :
    accuracy ρ yTilde = 1 - errorRate ρ yTilde := by rfl

end PopulationRiskAndBCPD

section EmpiricalKDAndSoftmax

/-- Empirical joint dataset measure
$\hat{\rho}_{\mathcal{D}} = \frac{1}{N} \sum_{n=1}^N \delta_{(x_n, y_n)}$. -/
def empDatasetMeasure {𝒳 L : Type*} [MeasurableSpace 𝒳] [MeasurableSpace L] {N : ℕ}
    (x : Fin N → 𝒳) (y : Fin N → L) : Measure (𝒳 × L) :=
  (N : ℝ≥0∞)⁻¹ • ∑ n : Fin N, Measure.dirac (x n, y n)

lemma empDatasetMeasure_def {𝒳 L : Type*} [MeasurableSpace 𝒳] [MeasurableSpace L] {N : ℕ}
    (x : Fin N → 𝒳) (y : Fin N → L) :
    empDatasetMeasure x y = (N : ℝ≥0∞)⁻¹ • ∑ n : Fin N, Measure.dirac (x n, y n) := by rfl

/-- For a nonempty dataset (`NeZero N`), `empDatasetMeasure x y` is a probability measure. -/
instance instIsProbabilityMeasureEmpDatasetMeasure {𝒳 L : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace L] {N : ℕ} [NeZero N] (x : Fin N → 𝒳) (y : Fin N → L) :
    IsProbabilityMeasure (empDatasetMeasure x y) where
  measure_univ := by
    have hsum : ∀ s : Finset (Fin N),
        (∑ n ∈ s, Measure.dirac (x n, y n)) Set.univ = s.card := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [ha, ih, add_comm]
    rw [empDatasetMeasure_def, smul_apply, hsum Finset.univ, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (NeZero.ne N)) (ENNReal.natCast_ne_top N)

/-- Empirical ground-truth log-likelihood
$\mathrm{LL}_{\mathrm{emp}}(f) = \frac{1}{N} \sum_{n=1}^N \log(P_{x_n}[y_n])$. -/
def empLogLikelihood {𝒳 L : Type*} {N : ℕ} (x : Fin N → 𝒳) (y : Fin N → L)
    (f : 𝒳 → StdSimplex ℝ L) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, Real.log ((f (x n)).weights (y n))

lemma empLogLikelihood_def {𝒳 L : Type*} {N : ℕ} (x : Fin N → 𝒳) (y : Fin N → L)
    (f : 𝒳 → StdSimplex ℝ L) :
    empLogLikelihood x y f = (N : ℝ)⁻¹ * ∑ n : Fin N, Real.log ((f (x n)).weights (y n)) := by rfl

/-- One-hot empirical cross-entropy risk
$R_{\mathrm{emp}}(f, \mathrm{H}) = -\frac{1}{N} \sum_{n=1}^N \mathbf{e}(y_n)^\top \log(P_{x_n})$. -/
def empCrossEntropyRisk {𝒳 L : Type*} [Fintype L] {N : ℕ} (x : Fin N → 𝒳) (y : Fin N → L)
    (f : 𝒳 → StdSimplex ℝ L) : ℝ :=
  -(N : ℝ)⁻¹ * ∑ n : Fin N,
    ((StdSimplex.single (R := ℝ) (y n)).weights ⬝ᵥ fun c ↦ Real.log ((f (x n)).weights c))

lemma empCrossEntropyRisk_def {𝒳 L : Type*} [Fintype L] {N : ℕ} (x : Fin N → 𝒳) (y : Fin N → L)
    (f : 𝒳 → StdSimplex ℝ L) :
    empCrossEntropyRisk x y f = -(N : ℝ)⁻¹ * ∑ n : Fin N,
      ((StdSimplex.single (R := ℝ) (y n)).weights ⬝ᵥ fun c ↦ Real.log ((f (x n)).weights c)) := by
  rfl

/-- Empirical knowledge-distillation cross-entropy risk
$R_{\mathrm{kd}}(f^t, f^s, \mathrm{H}) = -\frac{1}{N} \sum_{n=1}^N (P_{x_n}^t)^\top \log(P_{x_n}^s)$
of student `fStu` trained against target/teacher `fTar`. -/
def empKDRisk {𝒳 L : Type*} [Fintype L] {N : ℕ} (x : Fin N → 𝒳)
    (fTar fStu : 𝒳 → StdSimplex ℝ L) : ℝ :=
  -(N : ℝ)⁻¹ * ∑ n : Fin N,
    ((fTar (x n)).weights ⬝ᵥ fun c ↦ Real.log ((fStu (x n)).weights c))

lemma empKDRisk_def {𝒳 L : Type*} [Fintype L] {N : ℕ} (x : Fin N → 𝒳)
    (fTar fStu : 𝒳 → StdSimplex ℝ L) :
    empKDRisk x fTar fStu = -(N : ℝ)⁻¹ * ∑ n : Fin N,
      ((fTar (x n)).weights ⬝ᵥ fun c ↦ Real.log ((fStu (x n)).weights c)) := by rfl

/-- Linearly combined student distillation objective
$\ell = R_{\mathrm{emp}}(f^s, \mathrm{H}) + \gamma R_{\mathrm{kd}}(f^t, f^s, \mathrm{H})$. -/
def kdCombinedLoss {𝒳 L : Type*} [Fintype L] {N : ℕ} (γ : ℝ) (x : Fin N → 𝒳) (y : Fin N → L)
    (fTar fStu : 𝒳 → StdSimplex ℝ L) : ℝ :=
  empCrossEntropyRisk x y fStu + γ * empKDRisk x fTar fStu

lemma kdCombinedLoss_def {𝒳 L : Type*} [Fintype L] {N : ℕ} (γ : ℝ) (x : Fin N → 𝒳)
    (y : Fin N → L) (fTar fStu : 𝒳 → StdSimplex ℝ L) :
    kdCombinedLoss γ x y fTar fStu = empCrossEntropyRisk x y fStu + γ * empKDRisk x fTar fStu := by
  rfl

/-- Temperature-scaled softmax classifier
$P_{x, T}[c] = \frac{\exp(z_x[c] / T)}{\sum_{k \in L} \exp(z_x[k] / T)} \in \Delta^L$
associated to a logit map `logits : 𝒳 → L → ℝ` and temperature `T : ℝ`. -/
def tempSoftmax {𝒳 L : Type*} [Fintype L] [Nonempty L] (T : ℝ) (logits : 𝒳 → L → ℝ)
    (x : 𝒳) : StdSimplex ℝ L where
  weights := Finsupp.equivFunOnFinite.symm fun c ↦
    Real.exp (logits x c / T) / ∑ k : L, Real.exp (logits x k / T)
  nonneg c := by
    have hnn : 0 ≤ Real.exp (logits x c / T) / ∑ k : L, Real.exp (logits x k / T) :=
      div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    simpa using hnn
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    have hpos : 0 < ∑ k : L, Real.exp (logits x k / T) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have htot : (∑ c : L, Real.exp (logits x c / T) / ∑ k : L, Real.exp (logits x k / T)) = 1 := by
      rw [← Finset.sum_div, div_self hpos.ne']
    simpa using htot

@[simp, grind =]
lemma weights_tempSoftmax_apply {𝒳 L : Type*} [Fintype L] [Nonempty L] (T : ℝ)
    (logits : 𝒳 → L → ℝ) (x : 𝒳) (c : L) :
    (tempSoftmax T logits x).weights c =
      Real.exp (logits x c / T) / ∑ k : L, Real.exp (logits x k / T) := by
  simp [tempSoftmax]

/-- Every coordinate of `tempSoftmax T logits x` is strictly positive. -/
theorem weights_tempSoftmax_pos {𝒳 L : Type*} [Fintype L] [Nonempty L] (T : ℝ)
    (logits : 𝒳 → L → ℝ) (x : 𝒳) (c : L) :
    0 < (tempSoftmax T logits x).weights c := by
  rw [weights_tempSoftmax_apply]
  exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)

end EmpiricalKDAndSoftmax

section CMIAndMCMI

/-- Population class-conditional output centroid
$Q^y[c] = \mathbb{E}[P_X[c] \mid Y = y] = \frac{1}{\rho_Y(\{y\})} \int_{Y = y} P_x[c] \, d\rho$
of a classifier `f : 𝒳 → StdSimplex ℝ L` under a joint distribution `ρ` on `𝒳 × L`
(taking value `0` when $\rho_Y(\{y\}) = 0$). -/
def classCentroid {𝒳 L : Type*} [MeasurableSpace 𝒳] [MeasurableSpace L] (ρ : Measure (𝒳 × L))
    (f : 𝒳 → StdSimplex ℝ L) (y : L) : L → ℝ :=
  fun c ↦ if ρ.snd {y} = 0 then 0
    else (∫ z in Prod.snd ⁻¹' ({y} : Set L), (f z.1).weights c ∂ρ) / ρ.snd.real {y}

lemma classCentroid_def {𝒳 L : Type*} [MeasurableSpace 𝒳] [MeasurableSpace L]
    (ρ : Measure (𝒳 × L)) (f : 𝒳 → StdSimplex ℝ L) (y : L) :
    classCentroid ρ f y = fun c ↦ if ρ.snd {y} = 0 then 0
      else (∫ z in Prod.snd ⁻¹' ({y} : Set L), (f z.1).weights c ∂ρ) / ρ.snd.real {y} := by rfl

@[simp, grind =]
lemma classCentroid_apply_of_eq_zero {𝒳 L : Type*} [MeasurableSpace 𝒳] [MeasurableSpace L]
    (ρ : Measure (𝒳 × L)) (f : 𝒳 → StdSimplex ℝ L) {y : L} (hy : ρ.snd {y} = 0) (c : L) :
    classCentroid ρ f y c = 0 := by
  simp [classCentroid_def, hy]

lemma classCentroid_apply_of_ne_zero {𝒳 L : Type*} [MeasurableSpace 𝒳] [MeasurableSpace L]
    (ρ : Measure (𝒳 × L)) (f : 𝒳 → StdSimplex ℝ L) {y : L} (hy : ρ.snd {y} ≠ 0) (c : L) :
    classCentroid ρ f y c =
      (∫ z in Prod.snd ⁻¹' ({y} : Set L), (f z.1).weights c ∂ρ) / ρ.snd.real {y} := by
  simp [classCentroid_def, hy]

/-- Population conditional mutual information value
$\mathrm{CMI}(f) = \mathbb{E}_{(X, Y) \sim \rho}[\mathrm{KL}(P_X \Vert Q^Y)]$
of a classifier `f : 𝒳 → StdSimplex ℝ L` under `ρ`. -/
def modelCMI {𝒳 L : Type*} [MeasurableSpace 𝒳] [Fintype L] [MeasurableSpace L]
    (ρ : Measure (𝒳 × L)) (f : 𝒳 → StdSimplex ℝ L) : ℝ :=
  ∫ z, discreteKLDiv (f z.1).weights (classCentroid ρ f z.2) ∂ρ

lemma modelCMI_def {𝒳 L : Type*} [MeasurableSpace 𝒳] [Fintype L] [MeasurableSpace L]
    (ρ : Measure (𝒳 × L)) (f : 𝒳 → StdSimplex ℝ L) :
    modelCMI ρ f = ∫ z, discreteKLDiv (f z.1).weights (classCentroid ρ f z.2) ∂ρ := by rfl

/-- Dataset index fiber $\mathcal{D}_y = \{j \in [N] : y_j = y\}$ of training samples whose
ground-truth label equals `c`. -/
def classSampleSet {L : Type*} {N : ℕ} (y : Fin N → L) (c : L) : Finset (Fin N) :=
  by classical exact Finset.univ.filter fun j : Fin N ↦ y j = c

@[simp, grind =]
lemma mem_classSampleSet_iff {L : Type*} {N : ℕ} {y : Fin N → L} {c : L} {j : Fin N} :
    j ∈ classSampleSet y c ↔ y j = c := by
  classical simp [classSampleSet]

/-- Empirical class-conditional output centroid
$Q_{\mathrm{emp}}^y = \frac{1}{|\mathcal{D}_y|} \sum_{j \in \mathcal{D}_y} P_{x_j}$
for class `c : L`. -/
def empClassCentroid {𝒳 L : Type*} {N : ℕ} (x : Fin N → 𝒳) (y : Fin N → L)
    (f : 𝒳 → StdSimplex ℝ L) (c : L) : L → ℝ :=
  fun i ↦ ((classSampleSet y c).card : ℝ)⁻¹ * ∑ j ∈ classSampleSet y c, (f (x j)).weights i

lemma empClassCentroid_def {𝒳 L : Type*} {N : ℕ} (x : Fin N → 𝒳) (y : Fin N → L)
    (f : 𝒳 → StdSimplex ℝ L) (c : L) :
    empClassCentroid x y f c =
      fun i ↦ ((classSampleSet y c).card : ℝ)⁻¹ * ∑ j ∈ classSampleSet y c, (f (x j)).weights i :=
  by rfl

@[simp, grind =]
lemma empClassCentroid_apply {𝒳 L : Type*} {N : ℕ} (x : Fin N → 𝒳) (y : Fin N → L)
    (f : 𝒳 → StdSimplex ℝ L) (c i : L) :
    empClassCentroid x y f c i =
      ((classSampleSet y c).card : ℝ)⁻¹ * ∑ j ∈ classSampleSet y c, (f (x j)).weights i := by rfl

/-- When class `c` appears at least once in the dataset (`(classSampleSet y c).Nonempty`), its
empirical centroid `empClassCentroid x y f c` belongs to the probability simplex `StdSimplex ℝ L`.
-/
def empClassCentroidSimplex {𝒳 L : Type*} [Fintype L] {N : ℕ} (x : Fin N → 𝒳) (y : Fin N → L)
    (f : 𝒳 → StdSimplex ℝ L) (c : L) (hne : (classSampleSet y c).Nonempty) : StdSimplex ℝ L where
  weights := Finsupp.equivFunOnFinite.symm (empClassCentroid x y f c)
  nonneg i := by
    have hnn : 0 ≤ empClassCentroid x y f c i := by
      rw [empClassCentroid_apply]
      exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun j _ ↦ (f (x j)).weights_nonneg i)
    simpa using hnn
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    have htot : (∑ i : L, empClassCentroid x y f c i) = 1 := by
      simp_rw [empClassCentroid_apply, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [(f _).total_of_fintype, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : ((classSampleSet y c).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.2 hne.card_pos.ne'
      exact inv_mul_cancel₀ hcard
    simpa using htot

@[simp, grind =]
lemma weights_empClassCentroidSimplex_apply {𝒳 L : Type*} [Fintype L] {N : ℕ} (x : Fin N → 𝒳)
    (y : Fin N → L) (f : 𝒳 → StdSimplex ℝ L) (c : L) (hne : (classSampleSet y c).Nonempty)
    (i : L) :
    (empClassCentroidSimplex x y f c hne).weights i = empClassCentroid x y f c i := by
  simp [empClassCentroidSimplex]

/-- Empirical conditional mutual information
$\mathrm{CMI}_{\mathrm{emp}}(f) = \frac{1}{N} \sum_{y \in L} \sum_{j \in \mathcal{D}_y}
\mathrm{KL}(P_{x_j} \Vert Q_{\mathrm{emp}}^y)$. -/
def empCMI {𝒳 L : Type*} [Fintype L] {N : ℕ} (x : Fin N → 𝒳) (y : Fin N → L)
    (f : 𝒳 → StdSimplex ℝ L) : ℝ :=
  (N : ℝ)⁻¹ * ∑ c : L, ∑ j ∈ classSampleSet y c,
    discreteKLDiv (f (x j)).weights (empClassCentroid x y f c)

lemma empCMI_def {𝒳 L : Type*} [Fintype L] {N : ℕ} (x : Fin N → 𝒳) (y : Fin N → L)
    (f : 𝒳 → StdSimplex ℝ L) :
    empCMI x y f = (N : ℝ)⁻¹ * ∑ c : L, ∑ j ∈ classSampleSet y c,
      discreteKLDiv (f (x j)).weights (empClassCentroid x y f c) := by rfl

/-- Maximum conditional mutual information (MCMI) teacher objective
$\ell_{\mathrm{MCMI}}(f) = \mathrm{LL}_{\mathrm{emp}}(f) +
\lambda \, \mathrm{CMI}_{\mathrm{emp}}(f)$. -/
def mcmiObjective {𝒳 L : Type*} [Fintype L] {N : ℕ} (lam : ℝ) (x : Fin N → 𝒳) (y : Fin N → L)
    (f : 𝒳 → StdSimplex ℝ L) : ℝ :=
  empLogLikelihood x y f + lam * empCMI x y f

lemma mcmiObjective_def {𝒳 L : Type*} [Fintype L] {N : ℕ} (lam : ℝ) (x : Fin N → 𝒳)
    (y : Fin N → L) (f : 𝒳 → StdSimplex ℝ L) :
    mcmiObjective lam x y f = empLogLikelihood x y f + lam * empCMI x y f := by rfl

/-- Fine-tuning MCMI teacher objective holding reference class centroids `qFrozen` fixed across
fine-tuning steps:
$\ell_{\mathrm{MCMI}}^{\mathrm{frozen}}(f; Q) = \mathrm{LL}_{\mathrm{emp}}(f) +
\frac{\lambda}{N} \sum_{y \in L} \sum_{j \in \mathcal{D}_y} \mathrm{KL}(P_{x_j} \Vert Q^y)$. -/
def mcmiFrozenObjective {𝒳 L : Type*} [Fintype L] {N : ℕ} (lam : ℝ) (x : Fin N → 𝒳)
    (y : Fin N → L) (qFrozen : L → L → ℝ) (f : 𝒳 → StdSimplex ℝ L) : ℝ :=
  empLogLikelihood x y f + lam * ((N : ℝ)⁻¹ * ∑ c : L, ∑ j ∈ classSampleSet y c,
    discreteKLDiv (f (x j)).weights (qFrozen c))

lemma mcmiFrozenObjective_def {𝒳 L : Type*} [Fintype L] {N : ℕ} (lam : ℝ) (x : Fin N → 𝒳)
    (y : Fin N → L) (qFrozen : L → L → ℝ) (f : 𝒳 → StdSimplex ℝ L) :
    mcmiFrozenObjective lam x y qFrozen f =
      empLogLikelihood x y f + lam * ((N : ℝ)⁻¹ *
        ∑ c : L, ∑ j ∈ classSampleSet y c, discreteKLDiv (f (x j)).weights (qFrozen c)) := by
  rfl

/-- Markov kernel $\kappa_f : \mathcal{X} \leadsto L$ sampling the predicted label $\hat{Y} \in L$
with conditional probability $\Pr(\hat{Y} = c \mid X = x) = P_x[c]$ for a measurable classifier
`f : 𝒳 → StdSimplex ℝ L`. -/
def classifierKernel {𝒳 L : Type*} [MeasurableSpace 𝒳] [Fintype L] [MeasurableSpace L]
    (f : 𝒳 → StdSimplex ℝ L) (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) :
    Kernel 𝒳 L where
  toFun x := (simplexToPMF (f x)).toMeasure
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun x ↦ (simplexToPMF (f x)).toMeasure s) =
        fun x ↦ ∑ c : L, s.indicator (fun k ↦ ENNReal.ofReal ((f x).weights k)) c := by
      ext x
      rw [PMF.toMeasure_apply _ hs, tsum_fintype]
      exact Finset.sum_congr rfl fun c _ ↦ by
        by_cases hc : c ∈ s <;> simp [hc]
    rw [heq]
    refine Finset.measurable_sum _ fun c _ ↦ ?_
    by_cases hc : c ∈ s
    · simpa [hc] using (hf c).ennreal_ofReal
    · simp [hc]

lemma classifierKernel_apply {𝒳 L : Type*} [MeasurableSpace 𝒳] [Fintype L] [MeasurableSpace L]
    (f : 𝒳 → StdSimplex ℝ L) (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) (x : 𝒳) :
    classifierKernel f hf x = (simplexToPMF (f x)).toMeasure := by
  rfl

/-- `classifierKernel f hf` is a Markov kernel on `𝒳 → L`. -/
instance instIsMarkovKernelClassifierKernel {𝒳 L : Type*} [MeasurableSpace 𝒳] [Fintype L]
    [MeasurableSpace L] (f : 𝒳 → StdSimplex ℝ L)
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) :
    IsMarkovKernel (classifierKernel f hf) where
  isProbabilityMeasure x := by
    rw [classifierKernel_apply]
    infer_instance

@[simp, grind =]
lemma classifierKernel_apply_singleton {𝒳 L : Type*} [MeasurableSpace 𝒳] [Fintype L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (f : 𝒳 → StdSimplex ℝ L)
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) (x : 𝒳) (c : L) :
    classifierKernel f hf x {c} = ENNReal.ofReal ((f x).weights c) := by
  rw [classifierKernel_apply, (simplexToPMF (f x)).toMeasure_apply_singleton c
    (measurableSet_singleton c), simplexToPMF_apply]

@[simp, grind =]
lemma classifierKernel_real_singleton {𝒳 L : Type*} [MeasurableSpace 𝒳] [Fintype L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (f : 𝒳 → StdSimplex ℝ L)
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) (x : 𝒳) (c : L) :
    (classifierKernel f hf x).real {c} = (f x).weights c := by
  rw [Measure.real, classifierKernel_apply_singleton,
    ENNReal.toReal_ofReal ((f x).weights_nonneg c)]

/-- Canonical joint probability law on $(\mathcal{X} \times L) \times L$ coupling a data
distribution $\rho = \mathbb{P}_{(X, Y)}$ with the predicted label $\hat{Y}$ sampled from $P_X$ in
response to $X$ alone: $\mathbb{P}_{\rho, f} = \rho \otimes_{\mathrm{m}} (\kappa_f \circ \pi_X)$. -/
def modelPredictionLaw {𝒳 L : Type*} [MeasurableSpace 𝒳] [Fintype L] [MeasurableSpace L]
    (ρ : Measure (𝒳 × L)) (f : 𝒳 → StdSimplex ℝ L)
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) :
    Measure ((𝒳 × L) × L) :=
  ρ ⊗ₘ Kernel.comap (classifierKernel f hf) Prod.fst measurable_fst

lemma modelPredictionLaw_def {𝒳 L : Type*} [MeasurableSpace 𝒳] [Fintype L] [MeasurableSpace L]
    (ρ : Measure (𝒳 × L)) (f : 𝒳 → StdSimplex ℝ L)
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) :
    modelPredictionLaw ρ f hf =
      ρ ⊗ₘ Kernel.comap (classifierKernel f hf) Prod.fst measurable_fst := by
  rfl

/-- `modelPredictionLaw ρ f hf` is a probability measure whenever `ρ` is a probability measure. -/
instance instIsProbabilityMeasureModelPredictionLaw {𝒳 L : Type*} [MeasurableSpace 𝒳] [Fintype L]
    [MeasurableSpace L] (ρ : Measure (𝒳 × L)) [IsProbabilityMeasure ρ]
    (f : 𝒳 → StdSimplex ℝ L) (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) :
    IsProbabilityMeasure (modelPredictionLaw ρ f hf) := by
  rw [modelPredictionLaw_def]
  infer_instance

@[simp]
lemma fst_modelPredictionLaw {𝒳 L : Type*} [MeasurableSpace 𝒳] [Fintype L] [MeasurableSpace L]
    (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] (f : 𝒳 → StdSimplex ℝ L)
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) :
    (modelPredictionLaw ρ f hf).fst = ρ := by
  rw [modelPredictionLaw_def, Measure.fst_compProd]

/-- Input coordinate $X(\omega) = \omega.1.1$ on the canonical sample space
$(\mathcal{X} \times L) \times L$. -/
def modelInputRV {𝒳 L : Type*} (ω : (𝒳 × L) × L) : 𝒳 := ω.1.1

/-- Ground-truth label coordinate $Y(\omega) = \omega.1.2$ on $(\mathcal{X} \times L) \times L$. -/
def modelTrueLabelRV {𝒳 L : Type*} (ω : (𝒳 × L) × L) : L := ω.1.2

/-- Predicted label coordinate $\hat{Y}(\omega) = \omega.2$ on $(\mathcal{X} \times L) \times L$.
-/
def modelPredictedRV {𝒳 L : Type*} (ω : (𝒳 × L) × L) : L := ω.2

@[simp, grind =]
lemma modelInputRV_apply {𝒳 L : Type*} (ω : (𝒳 × L) × L) : modelInputRV ω = ω.1.1 := by rfl

@[simp, grind =]
lemma modelTrueLabelRV_apply {𝒳 L : Type*} (ω : (𝒳 × L) × L) : modelTrueLabelRV ω = ω.1.2 := by rfl

@[simp, grind =]
lemma modelPredictedRV_apply {𝒳 L : Type*} (ω : (𝒳 × L) × L) : modelPredictedRV ω = ω.2 := by rfl

theorem measurable_modelInputRV {𝒳 L : Type*} [MeasurableSpace 𝒳] [MeasurableSpace L] :
    Measurable (modelInputRV (𝒳 := 𝒳) (L := L)) :=
  measurable_fst.fst

theorem measurable_modelTrueLabelRV {𝒳 L : Type*} [MeasurableSpace 𝒳] [MeasurableSpace L] :
    Measurable (modelTrueLabelRV (𝒳 := 𝒳) (L := L)) :=
  measurable_fst.snd

theorem measurable_modelPredictedRV {𝒳 L : Type*} [MeasurableSpace 𝒳] [MeasurableSpace L] :
    Measurable (modelPredictedRV (𝒳 := 𝒳) (L := L)) :=
  measurable_snd

end CMIAndMCMI

end Papers.arxiv_2401_08732

end
