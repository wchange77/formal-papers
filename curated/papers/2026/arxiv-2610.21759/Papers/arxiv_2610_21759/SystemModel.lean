module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Meng He, Chuan Huang, Hengtao He,
   Shenghui Song, Jun Zhang, Khaled B. Letaief, "Model-Driven Deep Learning for Distributed
   Detection with Low-Bit Quantization", arXiv:2610.21759 (v1),
   https://arxiv.org/abs/2610.21759. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Kernel.Composition.MeasureComp

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# System Model, MAP Detection Error, and Network Chernoff Information

Formalizes Section II (`sec:model_problem`) and Appendix A (`append:proof_identical_quantizer`)
of *Model-Driven Deep Learning for Distributed Detection with Low-Bit Quantization*
(`arXiv:2610.21759v1`).

## Main declarations

* `Papers.«arxiv-2610.21759».IsProbVec`: predicate stating that a real-valued weight vector on a
  finite alphabet is nonnegative and sums to `1`.
* `Papers.«arxiv-2610.21759».condMsgProb`, `Papers.«arxiv-2610.21759».jointCondMsgProb`:
  class-conditional message probability induced by a probabilistic quantizer Markov kernel
  `κ : ProbabilityTheory.Kernel ℝ (Fin L)` and observation law `μ : MeasureTheory.Measure ℝ`,
  together with the product factorization `jointCondMsgProb_eq_prod` across conditionally i.i.d.
  sensors.
* `Papers.«arxiv-2610.21759».detectionErrorProb`, `Papers.«arxiv-2610.21759».mapDecisionRule`,
  `Papers.«arxiv-2610.21759».mapDetectionErrorProb`,
  `Papers.«arxiv-2610.21759».mapDetectionErrorProb_le_detectionErrorProb`:
  finite-sensor detection error probability, the MAP decision rule, the MAP detection error
  probability (MAPDEP), and Bayesian optimality of MAP over arbitrary randomized detectors.
* `Papers.«arxiv-2610.21759».chernoffCoeff`, `Papers.«arxiv-2610.21759».chernoffInfo`,
  `Papers.«arxiv-2610.21759».chernoffInfoReal`,
  `Papers.«arxiv-2610.21759».networkChernoffInfo`,
  `Papers.«arxiv-2610.21759».identical_quantizer_sup_networkChernoffInfo`:
  single-sensor and average network Chernoff information and proof that identical quantizers
  preserve the supremum of average network Chernoff information over all possibly heterogeneous
  quantizer collections.
* `Papers.«arxiv-2610.21759».binaryDitherQuantize`,
  `Papers.«arxiv-2610.21759».real_measure_binaryDitherQuantize_eq_one`:
  dithered binary thresholding rule and exact realization of target conditional probabilities
  under `Uniform(0, 1)` dithering.

## Source correspondence

* `\label{eq:local_noise_distribution}`: `Papers.«arxiv-2610.21759».jointCondMsgProb_eq_prod`.
* `\label{eq:detection_error}`: `Papers.«arxiv-2610.21759».detectionErrorProb`.
* `\label{eq:MAP_rule}`: `Papers.«arxiv-2610.21759».mapDecisionRule`.
* `\label{eq:MAPDEP}`: `Papers.«arxiv-2610.21759».mapDetectionErrorProb`,
  `Papers.«arxiv-2610.21759».detectionErrorProb_mapDecisionRule_eq`,
  `Papers.«arxiv-2610.21759».mapDetectionErrorProb_le_detectionErrorProb`.
* `\label{eq:network_Chernoff_information}`: `Papers.«arxiv-2610.21759».networkChernoffInfo`.
* `\label{lem:glob_opt_identical_quantizer}` & `\label{eq:max_Chernoff}`:
  `Papers.«arxiv-2610.21759».networkChernoffInfo_le_avg_singleSensor`,
  `Papers.«arxiv-2610.21759».identical_quantizer_sup_networkChernoffInfo`,
  `Papers.«arxiv-2610.21759».identical_quantizer_attains_sup_networkChernoffInfo`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2610_21759

/-! ### Probability vectors and Markov-kernel quantizer channels -/

section ProbabilityVectors

variable {α : Type*} [Fintype α]

/-- A real-valued function `p : α → ℝ` is a probability vector if every entry is nonnegative
and the entries sum to `1`. -/
def IsProbVec (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

lemma isProbVec_iff {p : α → ℝ} :
    IsProbVec p ↔ (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 :=
  Iff.rfl

lemma IsProbVec.nonneg {p : α → ℝ} (hp : IsProbVec p) (a : α) : 0 ≤ p a :=
  hp.1 a

lemma IsProbVec.sum_eq_one {p : α → ℝ} (hp : IsProbVec p) : ∑ a, p a = 1 :=
  hp.2

lemma IsProbVec.le_one {p : α → ℝ} (hp : IsProbVec p) (a : α) : p a ≤ 1 := by
  calc p a ≤ ∑ b, p b := Finset.single_le_sum (fun b _ ↦ hp.1 b) (Finset.mem_univ a)
    _ = 1 := hp.2

/-- Product of independent marginal probability vectors across `K` sensors. -/
def prodProbVec {K : ℕ} {L : ℕ} (p : Fin K → Fin L → ℝ) (u : Fin K → Fin L) : ℝ :=
  ∏ k : Fin K, p k (u k)

lemma prodProbVec_def {K L : ℕ} (p : Fin K → Fin L → ℝ) (u : Fin K → Fin L) :
    prodProbVec p u = ∏ k : Fin K, p k (u k) :=
  rfl

lemma isProbVec_prodProbVec {K L : ℕ} {p : Fin K → Fin L → ℝ}
    (hp : ∀ k, IsProbVec (p k)) : IsProbVec (prodProbVec p) := by
  refine ⟨fun u ↦ Finset.prod_nonneg fun k _ ↦ (hp k).1 (u k), ?_⟩
  simp only [prodProbVec, ← Fintype.prod_sum]
  exact Finset.prod_eq_one fun k _ ↦ (hp k).2

/-- Independent identically distributed joint probability vector across `K` sensors. -/
def iidProbVec (K : ℕ) {L : ℕ} (p : Fin L → ℝ) (u : Fin K → Fin L) : ℝ :=
  prodProbVec (fun _ ↦ p) u

lemma iidProbVec_def (K : ℕ) {L : ℕ} (p : Fin L → ℝ) (u : Fin K → Fin L) :
    iidProbVec K p u = ∏ k : Fin K, p (u k) :=
  rfl

lemma isProbVec_iidProbVec (K : ℕ) {L : ℕ} {p : Fin L → ℝ} (hp : IsProbVec p) :
    IsProbVec (iidProbVec K p) :=
  isProbVec_prodProbVec fun _ ↦ hp

end ProbabilityVectors

section ChannelModel

/-- Class-conditional message probability $p(u \mid H_i) = \mathbb{E}_{X \mid H_i}[p(u \mid X)]$
induced by a local probabilistic quantizer Markov kernel `κ : Kernel ℝ (Fin L)` under
observation law `μ : Measure ℝ`. -/
noncomputable def condMsgProb {L : ℕ} (κ : Kernel ℝ (Fin L)) (μ : Measure ℝ)
    (u : Fin L) : ℝ :=
  ((κ ∘ₘ μ) {u}).toReal

lemma condMsgProb_def {L : ℕ} (κ : Kernel ℝ (Fin L)) (μ : Measure ℝ) (u : Fin L) :
    condMsgProb κ μ u = ((κ ∘ₘ μ) {u}).toReal :=
  rfl

lemma condMsgProb_eq_integral {L : ℕ} (κ : Kernel ℝ (Fin L)) [IsMarkovKernel κ]
    (μ : Measure ℝ) (u : Fin L) :
    condMsgProb κ μ u = ∫ x, (κ x {u}).toReal ∂μ := by
  rw [condMsgProb, Measure.bind_apply (measurableSet_singleton u) (Kernel.aemeasurable κ)]
  have hfin : ∀ᵐ x ∂μ, κ x {u} < ⊤ :=
    ae_of_all _ fun _ ↦ lt_of_le_of_lt prob_le_one ENNReal.one_lt_top
  rw [integral_toReal (Kernel.measurable_coe κ (measurableSet_singleton u)).aemeasurable hfin]

lemma isProbVec_condMsgProb {L : ℕ} (κ : Kernel ℝ (Fin L)) [IsMarkovKernel κ]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbVec (condMsgProb κ μ) := by
  refine ⟨fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  have hprob : IsProbabilityMeasure (κ ∘ₘ μ) := inferInstance
  have hsum_enn : ∑ u : Fin L, (κ ∘ₘ μ) {u} = 1 := by
    rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
  have hne_top : ∀ u ∈ (Finset.univ : Finset (Fin L)), (κ ∘ₘ μ) {u} ≠ ⊤ :=
    fun _ _ ↦ measure_ne_top _ _
  simp only [condMsgProb]
  rw [← ENNReal.toReal_sum hne_top, hsum_enn, ENNReal.toReal_one]

/-- Joint conditional message probability $p(\mathbf{u} \mid H_i)$ for `K` sensors with
conditionally i.i.d. observations `μ` and independent local quantizers `κ k`. -/
noncomputable def jointCondMsgProb {K L : ℕ} (κ : Fin K → Kernel ℝ (Fin L))
    (μ : Measure ℝ) (u : Fin K → Fin L) : ℝ :=
  ((Measure.pi fun k ↦ κ k ∘ₘ μ) {u}).toReal

/-- Under conditionally i.i.d. observations and independent local quantizations, the joint
message PMF factors as the product of the marginal class-conditional PMFs across sensors
(cf. `\eqref{eq:local_noise_distribution}` and Appendix A). -/
theorem jointCondMsgProb_eq_prod {K L : ℕ} (κ : Fin K → Kernel ℝ (Fin L))
    [∀ k, IsMarkovKernel (κ k)] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (u : Fin K → Fin L) :
    jointCondMsgProb κ μ u = prodProbVec (fun k ↦ condMsgProb (κ k) μ) u := by
  rw [jointCondMsgProb, Measure.pi_singleton, ENNReal.toReal_prod]
  rfl

end ChannelModel

/-! ### Detection error probability and Bayesian optimality of the MAP detector -/

section MapDetection

/-- General randomized fusion rule `δ : α → Fin 2 → ℝ` specifying $P(\hat{H}(\mathbf{u}) = H_i
\mid \mathbf{u})$ with $0 \le \delta(\mathbf{u}, i)$ and $\delta(\mathbf{u}, 0) +
\delta(\mathbf{u}, 1) = 1$. -/
def IsFusionRule {α : Type*} (δ : α → Fin 2 → ℝ) : Prop :=
  ∀ u, (∀ i, 0 ≤ δ u i) ∧ δ u 0 + δ u 1 = 1

/-- Indicator fusion rule associated with a deterministic decision function `d : α → Fin 2`. -/
def detFusionRule {α : Type*} (d : α → Fin 2) (u : α) (i : Fin 2) : ℝ :=
  by
    classical
    exact if d u = i then 1 else 0

lemma isFusionRule_detFusionRule {α : Type*} (d : α → Fin 2) : IsFusionRule (detFusionRule d) := by
  intro u
  classical
  refine ⟨fun i ↦ by dsimp [detFusionRule]; split_ifs <;> norm_num, ?_⟩
  by_cases h0 : d u = 0
  · simp [detFusionRule, h0]
  · have h1 : d u = 1 := by omega
    simp [detFusionRule, h1]

variable {α : Type*} [Fintype α]

/-- Detection error probability $P_e(H, \mathbf{u}, \hat{H})$ for priors `π₀, π₁`, class-conditional
likelihoods `p₀, p₁`, and fusion rule `δ` (`\eqref{eq:detection_error}`). -/
def detectionErrorProb (π₀ π₁ : ℝ) (p₀ p₁ : α → ℝ) (δ : α → Fin 2 → ℝ) : ℝ :=
  π₀ * ∑ u, δ u 1 * p₀ u + π₁ * ∑ u, δ u 0 * p₁ u

lemma detectionErrorProb_def (π₀ π₁ : ℝ) (p₀ p₁ : α → ℝ) (δ : α → Fin 2 → ℝ) :
    detectionErrorProb π₀ π₁ p₀ p₁ δ =
      π₀ * ∑ u, δ u 1 * p₀ u + π₁ * ∑ u, δ u 0 * p₁ u :=
  rfl

/-- Maximum a posteriori (MAP) decision rule (`\eqref{eq:MAP_rule}`), returning `0` ($H_0$) when
$\pi_0 p(\mathbf{u} \mid H_0) > \pi_1 p(\mathbf{u} \mid H_1)$ and `1` ($H_1$) otherwise. -/
noncomputable def mapDecisionRule (π₀ π₁ : ℝ) (p₀ p₁ : α → ℝ) (u : α) : Fin 2 :=
  by
    classical
    exact if π₁ * p₁ u < π₀ * p₀ u then 0 else 1

/-- MAP detection error probability (MAPDEP) $P_E(H, \mathbf{u}) = \sum_{\mathbf{u}}
\min\{\pi_0 p(\mathbf{u} \mid H_0), \pi_1 p(\mathbf{u} \mid H_1)\}$ (`\eqref{eq:MAPDEP}`). -/
def mapDetectionErrorProb (π₀ π₁ : ℝ) (p₀ p₁ : α → ℝ) : ℝ :=
  ∑ u, min (π₀ * p₀ u) (π₁ * p₁ u)

lemma mapDetectionErrorProb_def (π₀ π₁ : ℝ) (p₀ p₁ : α → ℝ) :
    mapDetectionErrorProb π₀ π₁ p₀ p₁ = ∑ u, min (π₀ * p₀ u) (π₁ * p₁ u) :=
  rfl

/-- Evaluating `detectionErrorProb` on `mapDecisionRule` yields `mapDetectionErrorProb`
(`\eqref{eq:MAPDEP}`). -/
theorem detectionErrorProb_mapDecisionRule_eq (π₀ π₁ : ℝ) (p₀ p₁ : α → ℝ) :
    detectionErrorProb π₀ π₁ p₀ p₁ (detFusionRule (mapDecisionRule π₀ π₁ p₀ p₁)) =
      mapDetectionErrorProb π₀ π₁ p₀ p₁ := by
  classical
  rw [detectionErrorProb, mapDetectionErrorProb, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases h : π₁ * p₁ u < π₀ * p₀ u
  · simp [detFusionRule, mapDecisionRule, h, min_eq_right (le_of_lt h)]
  · simp [detFusionRule, mapDecisionRule, h, min_eq_left (not_lt.mp h)]

/-- Bayesian optimality of the MAP decision rule: no (possibly randomized) fusion rule achieves a
lower detection error probability than `mapDetectionErrorProb`. -/
theorem mapDetectionErrorProb_le_detectionErrorProb (π₀ π₁ : ℝ) (p₀ p₁ : α → ℝ)
    {δ : α → Fin 2 → ℝ} (hδ : IsFusionRule δ) :
    mapDetectionErrorProb π₀ π₁ p₀ p₁ ≤ detectionErrorProb π₀ π₁ p₀ p₁ δ := by
  rw [mapDetectionErrorProb, detectionErrorProb, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  obtain ⟨hδ_nonneg, hδ_sum⟩ := hδ u
  have h0 : 0 ≤ δ u 0 := hδ_nonneg 0
  have h1 : 0 ≤ δ u 1 := hδ_nonneg 1
  have hm0 : min (π₀ * p₀ u) (π₁ * p₁ u) ≤ π₀ * p₀ u := min_le_left _ _
  have hm1 : min (π₀ * p₀ u) (π₁ * p₁ u) ≤ π₁ * p₁ u := min_le_right _ _
  calc min (π₀ * p₀ u) (π₁ * p₁ u)
      = (δ u 1 + δ u 0) * min (π₀ * p₀ u) (π₁ * p₁ u) := by
        rw [add_comm, hδ_sum, one_mul]
    _ = δ u 1 * min (π₀ * p₀ u) (π₁ * p₁ u) + δ u 0 * min (π₀ * p₀ u) (π₁ * p₁ u) := by ring
    _ ≤ δ u 1 * (π₀ * p₀ u) + δ u 0 * (π₁ * p₁ u) := by gcongr
    _ = π₀ * (δ u 1 * p₀ u) + π₁ * (δ u 0 * p₁ u) := by ring

end MapDetection

/-! ### Chernoff information and identical-quantizer network optimality (Lemma 1) -/

section ChernoffInformation

variable {α : Type*} [Fintype α]

/-- Chernoff coefficient $Z(\lambda) = \sum_{u} p_0(u)^\lambda p_1(u)^{1-\lambda}$
for $\lambda \in [0, 1]$. -/
noncomputable def chernoffCoeff (p₀ p₁ : α → ℝ) (lam : ℝ) : ℝ :=
  ∑ u, (p₀ u) ^ lam * (p₁ u) ^ (1 - lam)

lemma chernoffCoeff_def (p₀ p₁ : α → ℝ) (lam : ℝ) :
    chernoffCoeff p₀ p₁ lam = ∑ u, (p₀ u) ^ lam * (p₁ u) ^ (1 - lam) :=
  rfl

lemma chernoffCoeff_nonneg {p₀ p₁ : α → ℝ} (hp₀ : ∀ u, 0 ≤ p₀ u) (hp₁ : ∀ u, 0 ≤ p₁ u)
    (lam : ℝ) : 0 ≤ chernoffCoeff p₀ p₁ lam :=
  Finset.sum_nonneg fun u _ ↦ mul_nonneg (Real.rpow_nonneg (hp₀ u) _) (Real.rpow_nonneg (hp₁ u) _)

lemma chernoffCoeff_le_one {p₀ p₁ : α → ℝ} (hp₀ : IsProbVec p₀) (hp₁ : IsProbVec p₁)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    chernoffCoeff p₀ p₁ lam ≤ 1 := by
  have h1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  have hw : lam + (1 - lam) = 1 := add_sub_cancel lam 1
  calc chernoffCoeff p₀ p₁ lam
      ≤ ∑ u, (lam * p₀ u + (1 - lam) * p₁ u) := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        exact Real.geom_mean_le_arith_mean2_weighted hlam0 h1 (hp₀.1 u) (hp₁.1 u) hw
    _ = lam * ∑ u, p₀ u + (1 - lam) * ∑ u, p₁ u := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 1 := by rw [hp₀.2, hp₁.2]; ring

/-- Extended-real Chernoff information $\sup_{\lambda \in [0, 1]} (-\log Z(\lambda)) \in
[0, \infty]$, avoiding any `Real.log 0 = 0` truncation when $Z(\lambda) = 0$. -/
noncomputable def chernoffInfo (p₀ p₁ : α → ℝ) : ℝ≥0∞ :=
  ⨆ lam ∈ Set.Icc (0 : ℝ) 1,
    (-ENNReal.log (ENNReal.ofReal (chernoffCoeff p₀ p₁ lam))).toENNReal

/-- Real-valued Chernoff information $-\inf_{\lambda \in [0, 1]} \log Z(\lambda)$, matching
`chernoffInfo` whenever $p_0$ and $p_1$ overlap at some symbol. -/
noncomputable def chernoffInfoReal (p₀ p₁ : α → ℝ) : ℝ :=
  -sInf ((fun lam ↦ Real.log (chernoffCoeff p₀ p₁ lam)) '' Set.Icc (0 : ℝ) 1)

lemma chernoffCoeff_pos_of_exists_pos {p₀ p₁ : α → ℝ} (hp₀ : ∀ u, 0 ≤ p₀ u)
    (hp₁ : ∀ u, 0 ≤ p₁ u) (hex : ∃ u, 0 < p₀ u ∧ 0 < p₁ u) (lam : ℝ) :
    0 < chernoffCoeff p₀ p₁ lam := by
  obtain ⟨u₀, hu₀, hu₁⟩ := hex
  refine lt_of_lt_of_le ?_
    (Finset.single_le_sum (fun u _ ↦ mul_nonneg (Real.rpow_nonneg (hp₀ u) _)
      (Real.rpow_nonneg (hp₁ u) _)) (Finset.mem_univ u₀))
  exact mul_pos (Real.rpow_pos_of_pos hu₀ _) (Real.rpow_pos_of_pos hu₁ _)

private lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (y : ℝ) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, f i ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma finset_prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    calc f a * ∏ i ∈ s, f i
        ≤ 1 * 1 := mul_le_mul (hf1 a (Finset.mem_insert_self a s))
          (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi)))
          (Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)) zero_le_one
      _ = 1 := one_mul 1

private lemma negLogOfReal_mul {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (-ENNReal.log (ENNReal.ofReal (a * b))).toENNReal =
      (-ENNReal.log (ENNReal.ofReal a)).toENNReal +
        (-ENNReal.log (ENNReal.ofReal b)).toENNReal := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
  have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb)
  have hab_pos : 0 < a * b := mul_pos ha_pos hb_pos
  have hna : 0 ≤ -Real.log a := neg_nonneg.mpr (Real.log_nonpos ha0 ha1)
  have hnb : 0 ≤ -Real.log b := neg_nonneg.mpr (Real.log_nonpos hb0 hb1)
  rw [ENNReal.log_ofReal_of_pos hab_pos, ENNReal.log_ofReal_of_pos ha_pos,
    ENNReal.log_ofReal_of_pos hb_pos, ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_neg,
    Real.log_mul ha hb, neg_add, EReal.coe_add,
    EReal.toENNReal_add (EReal.coe_nonneg.mpr hna) (EReal.coe_nonneg.mpr hnb)]

private lemma negLogOfReal_pow (n : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (-ENNReal.log (ENNReal.ofReal (a ^ n))).toENNReal =
      (n : ℝ≥0∞) * (-ENNReal.log (ENNReal.ofReal a)).toENNReal := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      negLogOfReal_mul (pow_nonneg ha0 m) (pow_le_one₀ ha0 ha1) ha0 ha1, ih, add_comm]

/-- Network Chernoff coefficient factorization across `K` independent sensors (`Appendix A`):
$\sum_{\mathbf{u}} p(\mathbf{u} \mid H_0)^\lambda p(\mathbf{u} \mid H_1)^{1-\lambda} =
\prod_{k=1}^K Z_k(\lambda)$. -/
theorem prodProbVec_chernoffCoeff_eq_prod {K L : ℕ} {p₀ p₁ : Fin K → Fin L → ℝ}
    (hp₀ : ∀ k u, 0 ≤ p₀ k u) (hp₁ : ∀ k u, 0 ≤ p₁ k u) (lam : ℝ) :
    chernoffCoeff (prodProbVec p₀) (prodProbVec p₁) lam =
      ∏ k : Fin K, chernoffCoeff (p₀ k) (p₁ k) lam := by
  simp only [chernoffCoeff, prodProbVec]
  have hterm : ∀ u : Fin K → Fin L,
      (∏ k : Fin K, p₀ k (u k)) ^ lam * (∏ k : Fin K, p₁ k (u k)) ^ (1 - lam) =
        ∏ k : Fin K, (p₀ k (u k)) ^ lam * (p₁ k (u k)) ^ (1 - lam) := by
    intro u
    rw [finset_prod_rpow_nonneg Finset.univ _ (fun k _ ↦ hp₀ k (u k)),
      finset_prod_rpow_nonneg Finset.univ _ (fun k _ ↦ hp₁ k (u k)),
      ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [Fintype.prod_sum]

/-- Single-sensor Chernoff information induced by Markov kernel `κ` under observation laws
`(μ₀, μ₁)`. -/
noncomputable def singleSensorChernoffInfo {L : ℕ} (κ : Kernel ℝ (Fin L))
    (μ₀ μ₁ : Measure ℝ) : ℝ≥0∞ :=
  chernoffInfo (condMsgProb κ μ₀) (condMsgProb κ μ₁)

/-- Average network Chernoff information $C(H, \mathbf{u})$ across `K` sensors
(`\eqref{eq:network_Chernoff_information}`). -/
noncomputable def networkChernoffInfo (K : ℕ) {L : ℕ} (κ : Fin K → Kernel ℝ (Fin L))
    (μ₀ μ₁ : Measure ℝ) : ℝ≥0∞ :=
  (⨆ lam ∈ Set.Icc (0 : ℝ) 1,
    (-ENNReal.log (ENNReal.ofReal
      (chernoffCoeff (jointCondMsgProb κ μ₀) (jointCondMsgProb κ μ₁) lam))).toENNReal) / K

/-- Supremum of single-sensor Chernoff information $C^*$ over all `L`-level probabilistic
quantizer Markov kernels (`Appendix A`). -/
noncomputable def supSingleSensorChernoffInfo (L : ℕ) (μ₀ μ₁ : Measure ℝ) : ℝ≥0∞ :=
  ⨆ (κ : Kernel ℝ (Fin L)) (_ : IsMarkovKernel κ), singleSensorChernoffInfo κ μ₀ μ₁

/-- Upper bound in Lemma 1 (`\eqref{eq:global_Chernoff_bound}`): for `K ≥ 1` sensors with
conditionally i.i.d. observations and independent local randomizations, the average network
Chernoff information of any heterogeneous collection `{κ_k}_{k=1}^K` is bounded above by the
arithmetic mean of single-sensor Chernoff informations and hence by `C^*`. -/
theorem networkChernoffInfo_le_avg_singleSensor {K L : ℕ} (hK : 0 < K)
    (κ : Fin K → Kernel ℝ (Fin L)) [∀ k, IsMarkovKernel (κ k)]
    (μ₀ μ₁ : Measure ℝ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] :
    networkChernoffInfo K κ μ₀ μ₁ ≤
      (∑ k : Fin K, singleSensorChernoffInfo (κ k) μ₀ μ₁) / K ∧
    (∑ k : Fin K, singleSensorChernoffInfo (κ k) μ₀ μ₁) / K ≤
      supSingleSensorChernoffInfo L μ₀ μ₁ := by
  have hp₀ : ∀ k, IsProbVec (condMsgProb (κ k) μ₀) := fun k ↦ isProbVec_condMsgProb (κ k) μ₀
  have hp₁ : ∀ k, IsProbVec (condMsgProb (κ k) μ₁) := fun k ↦ isProbVec_condMsgProb (κ k) μ₁
  have h1 : networkChernoffInfo K κ μ₀ μ₁ ≤
      (∑ k : Fin K, singleSensorChernoffInfo (κ k) μ₀ μ₁) / K := by
    rw [networkChernoffInfo]
    gcongr
    refine iSup₂_le fun lam hlam ↦ ?_
    have hj0 : jointCondMsgProb κ μ₀ = prodProbVec (fun k ↦ condMsgProb (κ k) μ₀) :=
      funext fun u ↦ jointCondMsgProb_eq_prod κ μ₀ u
    have hj1 : jointCondMsgProb κ μ₁ = prodProbVec (fun k ↦ condMsgProb (κ k) μ₁) :=
      funext fun u ↦ jointCondMsgProb_eq_prod κ μ₁ u
    rw [hj0, hj1, prodProbVec_chernoffCoeff_eq_prod (fun k ↦ (hp₀ k).1) (fun k ↦ (hp₁ k).1)]
    have hprod :
        (-ENNReal.log (ENNReal.ofReal
          (∏ k : Fin K, chernoffCoeff (condMsgProb (κ k) μ₀)
            (condMsgProb (κ k) μ₁) lam))).toENNReal =
        ∑ k : Fin K, (-ENNReal.log (ENNReal.ofReal
          (chernoffCoeff (condMsgProb (κ k) μ₀) (condMsgProb (κ k) μ₁) lam))).toENNReal := by
      induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ← ih]
        refine negLogOfReal_mul
          (chernoffCoeff_nonneg (hp₀ a).1 (hp₁ a).1 lam)
          (chernoffCoeff_le_one (hp₀ a) (hp₁ a) hlam.1 hlam.2)
          (Finset.prod_nonneg fun k _ ↦ chernoffCoeff_nonneg (hp₀ k).1 (hp₁ k).1 lam)
          (finset_prod_le_one_of_nonneg s _
            (fun k _ ↦ chernoffCoeff_nonneg (hp₀ k).1 (hp₁ k).1 lam)
            (fun k _ ↦ chernoffCoeff_le_one (hp₀ k) (hp₁ k) hlam.1 hlam.2))
    rw [hprod]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact le_iSup₂ (f := fun l (_ : l ∈ Set.Icc (0 : ℝ) 1) ↦
      (-ENNReal.log (ENNReal.ofReal
        (chernoffCoeff (condMsgProb (κ k) μ₀) (condMsgProb (κ k) μ₁) l))).toENNReal) lam hlam
  refine ⟨h1, ?_⟩
  have hsum : ∑ k : Fin K, singleSensorChernoffInfo (κ k) μ₀ μ₁ ≤
      ∑ _k : Fin K, supSingleSensorChernoffInfo L μ₀ μ₁ := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact le_iSup₂ (f := fun (η : Kernel ℝ (Fin L)) (_ : IsMarkovKernel η) ↦
      singleSensorChernoffInfo η μ₀ μ₁) (κ k) inferInstance
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hKne : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  have hKtop : (K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top K
  calc (∑ k : Fin K, singleSensorChernoffInfo (κ k) μ₀ μ₁) / K
      ≤ ((K : ℝ≥0∞) * supSingleSensorChernoffInfo L μ₀ μ₁) / K := by gcongr
    _ = supSingleSensorChernoffInfo L μ₀ μ₁ := by
        rw [mul_comm, ENNReal.mul_div_cancel_right hKne hKtop]

/-- Identical-deployment identity: deploying the same Markov kernel `κ` at all `K ≥ 1` sensors
achieves average network Chernoff information equal to `singleSensorChernoffInfo κ μ₀ μ₁`. -/
theorem networkChernoffInfo_identical {K L : ℕ} (hK : 0 < K) (κ : Kernel ℝ (Fin L))
    [IsMarkovKernel κ] (μ₀ μ₁ : Measure ℝ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] :
    networkChernoffInfo K (fun _ ↦ κ) μ₀ μ₁ = singleSensorChernoffInfo κ μ₀ μ₁ := by
  have hp₀ : IsProbVec (condMsgProb κ μ₀) := isProbVec_condMsgProb κ μ₀
  have hp₁ : IsProbVec (condMsgProb κ μ₁) := isProbVec_condMsgProb κ μ₁
  rw [networkChernoffInfo, singleSensorChernoffInfo, chernoffInfo]
  have hterm : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      (-ENNReal.log (ENNReal.ofReal
        (chernoffCoeff (jointCondMsgProb (fun _ : Fin K ↦ κ) μ₀)
          (jointCondMsgProb (fun _ : Fin K ↦ κ) μ₁) lam))).toENNReal =
      (K : ℝ≥0∞) * (-ENNReal.log (ENNReal.ofReal
        (chernoffCoeff (condMsgProb κ μ₀) (condMsgProb κ μ₁) lam))).toENNReal := by
    intro lam hlam
    have hj0 : jointCondMsgProb (fun _ : Fin K ↦ κ) μ₀ =
        prodProbVec (fun _ : Fin K ↦ condMsgProb κ μ₀) :=
      funext fun u ↦ jointCondMsgProb_eq_prod _ μ₀ u
    have hj1 : jointCondMsgProb (fun _ : Fin K ↦ κ) μ₁ =
        prodProbVec (fun _ : Fin K ↦ condMsgProb κ μ₁) :=
      funext fun u ↦ jointCondMsgProb_eq_prod _ μ₁ u
    rw [hj0, hj1, prodProbVec_chernoffCoeff_eq_prod (fun _ ↦ hp₀.1) (fun _ ↦ hp₁.1),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact negLogOfReal_pow K
      (chernoffCoeff_nonneg hp₀.1 hp₁.1 lam)
      (chernoffCoeff_le_one hp₀ hp₁ hlam.1 hlam.2)
  have hsup :
      (⨆ lam ∈ Set.Icc (0 : ℝ) 1,
        (-ENNReal.log (ENNReal.ofReal
          (chernoffCoeff (jointCondMsgProb (fun _ : Fin K ↦ κ) μ₀)
            (jointCondMsgProb (fun _ : Fin K ↦ κ) μ₁) lam))).toENNReal) =
      (K : ℝ≥0∞) * (⨆ lam ∈ Set.Icc (0 : ℝ) 1,
        (-ENNReal.log (ENNReal.ofReal
          (chernoffCoeff (condMsgProb κ μ₀) (condMsgProb κ μ₁) lam))).toENNReal) := by
    calc (⨆ lam ∈ Set.Icc (0 : ℝ) 1,
          (-ENNReal.log (ENNReal.ofReal
            (chernoffCoeff (jointCondMsgProb (fun _ : Fin K ↦ κ) μ₀)
              (jointCondMsgProb (fun _ : Fin K ↦ κ) μ₁) lam))).toENNReal)
        = ⨆ lam ∈ Set.Icc (0 : ℝ) 1, (K : ℝ≥0∞) *
            (-ENNReal.log (ENNReal.ofReal
              (chernoffCoeff (condMsgProb κ μ₀) (condMsgProb κ μ₁) lam))).toENNReal := by
          refine iSup_congr fun lam ↦ iSup_congr fun hlam ↦ hterm lam hlam
      _ = (K : ℝ≥0∞) * ⨆ lam ∈ Set.Icc (0 : ℝ) 1,
            (-ENNReal.log (ENNReal.ofReal
              (chernoffCoeff (condMsgProb κ μ₀) (condMsgProb κ μ₁) lam))).toENNReal := by
          simp_rw [ENNReal.mul_iSup]
  rw [hsup, mul_comm, ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK))
    (ENNReal.natCast_ne_top K)]

/-- **Lemma 1 (`lem:glob_opt_identical_quantizer`, `\eqref{eq:max_Chernoff}`)**: Under conditionally
i.i.d. observations, independent local randomizations, and a common `L`-level quantization
constraint, restricting all `K ≥ 1` sensors to an identical quantizer preserves the supremum of
the average network Chernoff information over all possibly heterogeneous local quantizers. -/
theorem identical_quantizer_sup_networkChernoffInfo {K L : ℕ} (hK : 0 < K)
    (μ₀ μ₁ : Measure ℝ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] :
    (⨆ (κ : Fin K → Kernel ℝ (Fin L)) (_ : ∀ k, IsMarkovKernel (κ k)),
      networkChernoffInfo K κ μ₀ μ₁) =
    supSingleSensorChernoffInfo L μ₀ μ₁ := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun κ hκ ↦ ?_
    have : ∀ k, IsMarkovKernel (κ k) := hκ
    exact (networkChernoffInfo_le_avg_singleSensor hK κ μ₀ μ₁).1.trans
      (networkChernoffInfo_le_avg_singleSensor hK κ μ₀ μ₁).2
  · refine iSup₂_le fun κ hκ ↦ ?_
    have : IsMarkovKernel κ := hκ
    calc singleSensorChernoffInfo κ μ₀ μ₁
        = networkChernoffInfo K (fun _ ↦ κ) μ₀ μ₁ :=
          (networkChernoffInfo_identical hK κ μ₀ μ₁).symm
      _ ≤ ⨆ (η : Fin K → Kernel ℝ (Fin L)) (_ : ∀ k, IsMarkovKernel (η k)),
            networkChernoffInfo K η μ₀ μ₁ :=
          le_iSup₂ (f := fun (η : Fin K → Kernel ℝ (Fin L)) (_ : ∀ k, IsMarkovKernel (η k)) ↦
            networkChernoffInfo K η μ₀ μ₁) (fun _ ↦ κ) (fun _ ↦ hκ)

/-- Optimality attainment in Lemma 1: if a single-sensor Markov kernel `κStar` attains the
single-sensor Chernoff supremum `C^*`, deploying `κStar` identically at every sensor attains the
global network Chernoff supremum over all heterogeneous quantizer collections. -/
theorem identical_quantizer_attains_sup_networkChernoffInfo {K L : ℕ} (hK : 0 < K)
    (μ₀ μ₁ : Measure ℝ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (κStar : Kernel ℝ (Fin L)) [IsMarkovKernel κStar]
    (hStar : singleSensorChernoffInfo κStar μ₀ μ₁ = supSingleSensorChernoffInfo L μ₀ μ₁) :
    networkChernoffInfo K (fun _ ↦ κStar) μ₀ μ₁ =
      ⨆ (κ : Fin K → Kernel ℝ (Fin L)) (_ : ∀ k, IsMarkovKernel (κ k)),
        networkChernoffInfo K κ μ₀ μ₁ := by
  rw [identical_quantizer_sup_networkChernoffInfo hK μ₀ μ₁,
    networkChernoffInfo_identical hK κStar μ₀ μ₁, hStar]

end ChernoffInformation

/-! ### Dithered binary quantization primitive -/

section DitheredThreshold

/-- Dithered binary thresholding rule $Q(g, z) = \mathbf{1}_{\{z < g\}} \in \{0, 1\}$,
corresponding to $(1 + \mathrm{sgn}(g - z)) / 2$ almost everywhere under
$z \sim \mathrm{Uniform}(0, 1)$ (`\eqref{eq:quantization_func}` and `\eqref{eq:tree_dither}`). -/
noncomputable def binaryDitherQuantize (g z : ℝ) : Fin 2 :=
  if z < g then 1 else 0

lemma binaryDitherQuantize_eq_one_iff (g z : ℝ) :
    binaryDitherQuantize g z = 1 ↔ z < g := by
  simp [binaryDitherQuantize]

lemma binaryDitherQuantize_eq_zero_iff (g z : ℝ) :
    binaryDitherQuantize g z = 0 ↔ g ≤ z := by
  simp [binaryDitherQuantize]

/-- For $z \ne g$, `binaryDitherQuantize g z` agrees identically with
$\frac{1 + \mathrm{sgn}(g - z)}{2}$. -/
lemma binaryDitherQuantize_coe_eq_sign_formula {g z : ℝ} (hne : z ≠ g) :
    ((binaryDitherQuantize g z : ℕ) : ℝ) =
      (1 + (if 0 < g - z then 1 else if g - z < 0 then -1 else 0)) / 2 := by
  by_cases hlt : z < g
  · have hpos : 0 < g - z := sub_pos.mpr hlt
    simp [binaryDitherQuantize, hlt, hpos]
  · have hneg : g - z < 0 := sub_neg.mpr (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    have hnotpos : ¬ 0 < g - z := not_lt.mpr (le_of_lt hneg)
    simp [binaryDitherQuantize, hlt, hnotpos, hneg]

/-- Under a uniform dithering random variable $Z \sim \mathrm{Uniform}(0, 1)$ and any target
probability $g \in [0, 1]$, the dithered output equals `1` with probability $g$ and `0` with
probability $1 - g$. -/
theorem real_measure_binaryDitherQuantize_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : MeasureTheory.pdf.IsUniform Z (Set.Ioo (0 : ℝ) 1) P volume)
    {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    P.real {ω | binaryDitherQuantize g (Z ω) = 1} = g ∧
      P.real {ω | binaryDitherQuantize g (Z ω) = 0} = 1 - g := by
  have hvol : volume (Set.Ioo (0 : ℝ) 1) = 1 := by simp [Real.volume_Ioo]
  have hns : volume (Set.Ioo (0 : ℝ) 1) ≠ 0 := by simp [hvol]
  have hnt : volume (Set.Ioo (0 : ℝ) 1) ≠ ⊤ := by simp [hvol]
  have hprob : IsProbabilityMeasure P := hZ.isProbabilityMeasure hns hnt
  have hset1 : {ω | binaryDitherQuantize g (Z ω) = 1} = Z ⁻¹' Set.Iio g := by
    ext ω; simp [binaryDitherQuantize_eq_one_iff]
  have hnull1 : NullMeasurableSet (Z ⁻¹' Set.Iio g) P :=
    hZ.aemeasurable.nullMeasurable measurableSet_Iio
  have hp1 : P (Z ⁻¹' Set.Iio g) = ENNReal.ofReal g := by
    rw [hZ.measure_preimage measurableSet_Iio, hvol, div_one]
    have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Iio g = Set.Ioo 0 g := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]
      constructor
      · rintro ⟨⟨hx0, _⟩, hxg⟩; exact ⟨hx0, hxg⟩
      · rintro ⟨hx0, hxg⟩; exact ⟨⟨hx0, lt_of_lt_of_le hxg hg1⟩, hxg⟩
    rw [hinter, Real.volume_Ioo, sub_zero]
  have hp1_real : P.real {ω | binaryDitherQuantize g (Z ω) = 1} = g := by
    rw [hset1, Measure.real, hp1, ENNReal.toReal_ofReal hg0]
  refine ⟨hp1_real, ?_⟩
  have hcompl : {ω | binaryDitherQuantize g (Z ω) = 0} = (Z ⁻¹' Set.Iio g)ᶜ := by
    ext ω
    simp [binaryDitherQuantize_eq_zero_iff]
  have hunion : P Set.univ = P (Z ⁻¹' Set.Iio g) + P (Z ⁻¹' Set.Iio g)ᶜ := by
    rw [← measure_union₀ hnull1.compl disjoint_compl_right.aedisjoint, Set.union_compl_self]
  rw [measure_univ, hp1] at hunion
  have hne_top : P (Z ⁻¹' Set.Iio g)ᶜ ≠ ⊤ := measure_ne_top P _
  have hsum_real := congrArg ENNReal.toReal hunion
  rw [ENNReal.toReal_one, ENNReal.toReal_add ENNReal.ofReal_ne_top hne_top,
    ENNReal.toReal_ofReal hg0] at hsum_real
  rw [hcompl, Measure.real]
  linarith

end DitheredThreshold

end Papers.arxiv_2610_21759
