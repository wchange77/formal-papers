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

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Decision.Risk.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Deterministic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Distributed Detection System Model and MAP Lower Bound

This module formalizes the distributed binary hypothesis testing model of Guo et al.
(`arXiv:2404.00309v1`, Section II and Section III through Lemma 1 and Remark 1).

## Main declarations

* `Papers.arxiv_2404_00309.priorProb`: prior probability $\pi_n = p(H = H_n)$ ($n \in \{0, 1\}$).
* `Papers.arxiv_2404_00309.iidObservationLaw`: conditionally i.i.d. joint observation law
  $f_{X_1,\dots,X_K \mid H}(\cdot \mid H_n) = \prod_{k=1}^K f_{X \mid H}(\cdot \mid H_n)$ across
  $K$ sensors.
* `Papers.arxiv_2404_00309.sensorQuantizedLaw`,
  `Papers.arxiv_2404_00309.jointQuantizedLaw`,
  `Papers.arxiv_2404_00309.jointQuantizedLaw_singleton_eq_lintegral_iidObservationLaw`:
  marginal and joint conditional distributions $p(u_k \mid H_n)$ and
  $p(\mathbf{u} \mid H_n) = \prod_{k=1}^K p(u_k \mid H_n)$ induced by sensor quantizer Markov
  kernels $\kappa_k : \Omega \leadsto \mathrm{Fin}\ L$.
* `Papers.arxiv_2404_00309.detectionErrorProb`,
  `Papers.arxiv_2404_00309.detectionErrorProb_eq_comp`: detection error probability
  $P_e(H, \mathbf{u}, \hat{H}) = \pi_0 p(\hat{H} = H_1 \mid H_0) + \pi_1 p(\hat{H} = H_0 \mid H_1)$
  for an arbitrary (possibly randomized) fusion-center detector.
* `Papers.arxiv_2404_00309.mapDecisionRule`, `Papers.arxiv_2404_00309.mapDetectorKernel`,
  `Papers.arxiv_2404_00309.mapDetectionErrorProb`: maximum a posteriori (MAP) decision rule
  $\hat{H}_{\mathrm{MAP}}(\mathbf{u})$ and minimum achievable MAP detection error probability
  (MAPDEP) $P_E(H, \mathbf{u})$.
* `Papers.arxiv_2404_00309.mapDetectionErrorProb_le_detectionErrorProb`,
  `Papers.arxiv_2404_00309.detectionErrorProb_mapDetectorKernel`,
  `Papers.arxiv_2404_00309.detectionErrorProb_mapDetectorKernel_eq_split`,
  `Papers.arxiv_2404_00309.exists_optimal_detector`,
  `Papers.arxiv_2404_00309.rem_MAPDEP_metric`: proof that $\hat{H}_{\mathrm{MAP}}$ minimizes
  detection error probability with minimum value $P_E(H, \mathbf{u})$ and decision-region split.
* `Papers.arxiv_2404_00309.zeroOneLoss`, `Papers.arxiv_2404_00309.condChannelKernel`,
  `Papers.arxiv_2404_00309.detectionErrorProb_eq_avgRisk`,
  `Papers.arxiv_2404_00309.mapDetectionErrorProb_eq_bayesRisk`: bridge to Mathlib's
  `ProbabilityTheory.avgRisk` and `ProbabilityTheory.bayesRisk`.
* `Papers.arxiv_2404_00309.exists_systemModel_witness`: non-vacuity witness on a two-sensor
  binary quantization network.

## Source correspondence

* `\label{subsec:system_model}`, `\label{eq:local_noise_distribution}`:
  `priorProb`, `iidObservationLaw`, `sensorQuantizedLaw`, `jointQuantizedLaw`,
  `jointQuantizedProb_eq_prod`, `jointQuantizedLaw_singleton_eq_lintegral_iidObservationLaw`,
  `jointQuantizedProb_eq_integral_iidObservationLaw`.
* `\label{subsec:problem}`, `\label{eq:opt_problem}`:
  `detectionErrorProb`, `detectionErrorProb_eq_comp`, `detectionErrorProb_deterministic`.
* `\label{eq:MAP_rule}`, `\label{rem:MAPDEP_metric}`:
  `mapDecisionRule`, `mapDecisionRule_eq_zero_iff_ratio_gt_one`,
  `mapDecisionRule_eq_zero_iff_posterior_gt`, `mapDetectorKernel`,
  `mapDetectionErrorProb`, `mapDetectionErrorProb_le_detectionErrorProb`,
  `detectionErrorProb_mapDetectorKernel`, `detectionErrorProb_mapDetectorKernel_eq_split`,
  `exists_optimal_detector`, `rem_MAPDEP_metric`.

## Formalization notes

In `arXiv:2404.00309v1`, the intermediate sum in `\label{eq: MAPDEP_proof}`
(`Detection_Conf_Extended.tex:139-143`) swaps the summands $\pi_0 p(\mathbf{u} \mid H_0)$ and
$\pi_1 p(\mathbf{u} \mid H_1)$; `detectionErrorProb_mapDetectorKernel_eq_split` formalizes the
corrected decision-region split.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2404_00309

/-! ### Prior probabilities and conditionally i.i.d. observations -/

section ObservationAndQuantizerModel

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Real-valued prior probability $\pi_n = \mathbb{P}(H = H_n)$ for binary hypothesis
$n \in \mathrm{Fin}\ 2$. -/
noncomputable def priorProb (π : ProbabilityMeasure (Fin 2)) (n : Fin 2) : ℝ :=
  (π : Measure (Fin 2)).real {n}

theorem priorProb_def (π : ProbabilityMeasure (Fin 2)) (n : Fin 2) :
    priorProb π n = (π : Measure (Fin 2)).real {n} := rfl

@[simp]
theorem priorProb_nonneg (π : ProbabilityMeasure (Fin 2)) (n : Fin 2) :
    0 ≤ priorProb π n :=
  measureReal_nonneg

@[simp]
theorem priorProb_le_one (π : ProbabilityMeasure (Fin 2)) (n : Fin 2) :
    priorProb π n ≤ 1 := by
  rw [priorProb_def]
  exact measureReal_le_one

/-- The binary prior probabilities sum to $1$: $\pi_0 + \pi_1 = 1$. -/
theorem priorProb_zero_add_one (π : ProbabilityMeasure (Fin 2)) :
    priorProb π 0 + priorProb π 1 = 1 := by
  rw [priorProb_def, priorProb_def, ← Fin.sum_univ_two (fun n ↦ (π : Measure (Fin 2)).real {n}),
    sum_measureReal_singleton]
  simp

/-- Conditionally i.i.d. joint observation law across $K$ distributed sensors given hypothesis
$H_n$: $\mathbb{P}_{X_1,\dots,X_K \mid H_n} = \bigotimes_{k=1}^K \mathbb{P}_{X \mid H_n}$. -/
noncomputable def iidObservationLaw (K : ℕ) (obsLaw : Fin 2 → ProbabilityMeasure Ω)
    (n : Fin 2) : Measure (Fin K → Ω) :=
  Measure.pi (fun _ : Fin K ↦ (obsLaw n : Measure Ω))

theorem iidObservationLaw_def (K : ℕ) (obsLaw : Fin 2 → ProbabilityMeasure Ω) (n : Fin 2) :
    iidObservationLaw K obsLaw n = Measure.pi (fun _ : Fin K ↦ (obsLaw n : Measure Ω)) := rfl

instance instIsProbabilityMeasureIidObservationLaw (K : ℕ)
    (obsLaw : Fin 2 → ProbabilityMeasure Ω) (n : Fin 2) :
    IsProbabilityMeasure (iidObservationLaw K obsLaw n) := by
  rw [iidObservationLaw_def]
  infer_instance

/-- Marginal conditional law $p(u_k \mid H_n) = \int_\Omega \kappa_k(u_k \mid x)\,
d\mathbb{P}(x \mid H_n)$ of the quantized message $u_k \in \mathrm{Fin}\ L$ at sensor $k$ given
hypothesis $H_n$. -/
noncomputable def sensorQuantizedLaw {L : ℕ} (obsLaw : Fin 2 → ProbabilityMeasure Ω)
    (κ : Kernel Ω (Fin L)) (n : Fin 2) : Measure (Fin L) :=
  κ ∘ₘ (obsLaw n : Measure Ω)

theorem sensorQuantizedLaw_def {L : ℕ} (obsLaw : Fin 2 → ProbabilityMeasure Ω)
    (κ : Kernel Ω (Fin L)) (n : Fin 2) :
    sensorQuantizedLaw obsLaw κ n = κ ∘ₘ (obsLaw n : Measure Ω) := rfl

instance instIsProbabilityMeasureSensorQuantizedLaw {L : ℕ}
    (obsLaw : Fin 2 → ProbabilityMeasure Ω) (κ : Kernel Ω (Fin L)) [IsMarkovKernel κ]
    (n : Fin 2) : IsProbabilityMeasure (sensorQuantizedLaw obsLaw κ n) := by
  rw [sensorQuantizedLaw_def]
  infer_instance

/-- Integral representation of the single-sensor quantized probability mass:
$p(u \mid H_n) = \int_\Omega \kappa(x, \{u\})\, d\mathbb{P}(x \mid H_n)$. -/
theorem sensorQuantizedProb_eq_integral {L : ℕ} (obsLaw : Fin 2 → ProbabilityMeasure Ω)
    (κ : Kernel Ω (Fin L)) [IsMarkovKernel κ] (n : Fin 2) (u : Fin L) :
    (sensorQuantizedLaw obsLaw κ n).real {u} =
      ∫ x, (κ x).real {u} ∂(obsLaw n : Measure Ω) := by
  rw [sensorQuantizedLaw_def, measureReal_def,
    Measure.bind_apply (MeasurableSet.singleton u) κ.aemeasurable]
  have hnonneg : 0 ≤ᵐ[(obsLaw n : Measure Ω)] fun x ↦ (κ x).real {u} :=
    ae_of_all _ fun _ ↦ measureReal_nonneg
  have haes : AEStronglyMeasurable (fun x ↦ (κ x).real {u}) (obsLaw n : Measure Ω) :=
    (Kernel.measurable_coe κ (MeasurableSet.singleton u)).ennreal_toReal.aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg haes]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (κ x) {u})]

/-- Joint conditional distribution $p(\mathbf{u} \mid H_n)$ of the aggregated quantized vector
$\mathbf{u} = [u_1, \dots, u_K]^T \in (\mathrm{Fin}\ K \to \mathrm{Fin}\ L)$ given hypothesis
$H_n$. -/
noncomputable def jointQuantizedLaw {K L : ℕ} (obsLaw : Fin 2 → ProbabilityMeasure Ω)
    (κ : Fin K → Kernel Ω (Fin L)) (n : Fin 2) : Measure (Fin K → Fin L) :=
  Measure.pi (fun k : Fin K ↦ sensorQuantizedLaw obsLaw (κ k) n)

theorem jointQuantizedLaw_def {K L : ℕ} (obsLaw : Fin 2 → ProbabilityMeasure Ω)
    (κ : Fin K → Kernel Ω (Fin L)) (n : Fin 2) :
    jointQuantizedLaw obsLaw κ n =
      Measure.pi (fun k : Fin K ↦ sensorQuantizedLaw obsLaw (κ k) n) := rfl

instance instIsProbabilityMeasureJointQuantizedLaw {K L : ℕ}
    (obsLaw : Fin 2 → ProbabilityMeasure Ω) (κ : Fin K → Kernel Ω (Fin L))
    [∀ k, IsMarkovKernel (κ k)] (n : Fin 2) :
    IsProbabilityMeasure (jointQuantizedLaw obsLaw κ n) := by
  rw [jointQuantizedLaw_def]
  infer_instance

/-- Product factorization of the joint quantized distribution:
$p(\mathbf{u} \mid H_n) = \prod_{k=1}^K p(u_k \mid H_n)$. -/
theorem jointQuantizedProb_eq_prod {K L : ℕ} (obsLaw : Fin 2 → ProbabilityMeasure Ω)
    (κ : Fin K → Kernel Ω (Fin L)) [∀ k, IsMarkovKernel (κ k)]
    (n : Fin 2) (u : Fin K → Fin L) :
    (jointQuantizedLaw obsLaw κ n).real {u} =
      ∏ k : Fin K, (sensorQuantizedLaw obsLaw (κ k) n).real {u k} := by
  rw [jointQuantizedLaw_def, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  rfl

/-- Integral representation of the joint quantized probability mass with respect to the
conditionally i.i.d. observation law:
$p(\mathbf{u} \mid H_n) = \int \prod_{k=1}^K \kappa_k(x_k, \{u_k\})\,
d\mathbb{P}_{X_1,\dots,X_K \mid H_n}(\mathbf{x})$. -/
theorem jointQuantizedLaw_singleton_eq_lintegral_iidObservationLaw {K L : ℕ}
    (obsLaw : Fin 2 → ProbabilityMeasure Ω) (κ : Fin K → Kernel Ω (Fin L))
    [∀ k, IsMarkovKernel (κ k)] (n : Fin 2) (u : Fin K → Fin L) :
    jointQuantizedLaw obsLaw κ n {u} =
      ∫⁻ x : Fin K → Ω, (∏ k : Fin K, κ k (x k) {u k}) ∂(iidObservationLaw K obsLaw n) := by
  rw [jointQuantizedLaw_def, Measure.pi_singleton, iidObservationLaw_def]
  have hmeas : ∀ k : Fin K, Measurable (fun x : Ω ↦ κ k x {u k}) :=
    fun k ↦ Kernel.measurable_coe (κ k) (MeasurableSet.singleton (u k))
  have hprod : (∏ k : Fin K, sensorQuantizedLaw obsLaw (κ k) n {u k}) =
      ∏ k : Fin K, ∫⁻ x, κ k x {u k} ∂(obsLaw n : Measure Ω) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [sensorQuantizedLaw_def,
      Measure.bind_apply (MeasurableSet.singleton (u k)) (κ k).aemeasurable]
  rw [hprod, TauCeti.lintegral_fintype_prod_eq_prod _ hmeas]

/-- Real-valued Bochner integral representation of the joint quantized probability mass with
respect to the conditionally i.i.d. observation law. -/
theorem jointQuantizedProb_eq_integral_iidObservationLaw {K L : ℕ}
    (obsLaw : Fin 2 → ProbabilityMeasure Ω) (κ : Fin K → Kernel Ω (Fin L))
    [∀ k, IsMarkovKernel (κ k)] (n : Fin 2) (u : Fin K → Fin L) :
    (jointQuantizedLaw obsLaw κ n).real {u} =
      ∫ x : Fin K → Ω, (∏ k : Fin K, (κ k (x k)).real {u k})
        ∂(iidObservationLaw K obsLaw n) := by
  rw [measureReal_def, jointQuantizedLaw_singleton_eq_lintegral_iidObservationLaw]
  have hnonneg : 0 ≤ᵐ[iidObservationLaw K obsLaw n]
      fun x : Fin K → Ω ↦ ∏ k : Fin K, (κ k (x k)).real {u k} :=
    ae_of_all _ fun _ ↦ Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg
  have hmeas : Measurable (fun x : Fin K → Ω ↦ ∏ k : Fin K, (κ k (x k)).real {u k}) :=
    Finset.measurable_prod Finset.univ fun k _ ↦
      ((Kernel.measurable_coe (κ k) (MeasurableSet.singleton (u k))).ennreal_toReal).comp
        (measurable_pi_apply k)
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hmeas.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ measureReal_nonneg)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (κ k (x k)) {u k})]

end ObservationAndQuantizerModel

/-! ### Detection error probability and MAP optimality (Lemma 1) -/

section MAPOptimality

/-- Detection error probability $P_e(H, \mathbf{u}, \hat{H}) = \mathbb{P}(\hat{H} \neq H)$ for a
fusion-center detector Markov kernel $\delta : \mathcal{U} \leadsto \mathrm{Fin}\ 2$:
$$P_e(H, \mathbf{u}, \hat{H}) = \pi_0 \sum_{\mathbf{u}} p(\hat{H}(\mathbf{u}) = H_1 \mid \mathbf{u})
  p(\mathbf{u} \mid H_0) + \pi_1 \sum_{\mathbf{u}} p(\hat{H}(\mathbf{u}) = H_0 \mid \mathbf{u})
  p(\mathbf{u} \mid H_1).$$ -/
noncomputable def detectionErrorProb {U : Type*} [Fintype U] [MeasurableSpace U]
    (π : ProbabilityMeasure (Fin 2)) (P : Fin 2 → Measure U)
    (δ : Kernel U (Fin 2)) : ℝ :=
  priorProb π 0 * (∑ u : U, (δ u).real {1} * (P 0).real {u}) +
    priorProb π 1 * (∑ u : U, (δ u).real {0} * (P 1).real {u})

theorem detectionErrorProb_def {U : Type*} [Fintype U] [MeasurableSpace U]
    (π : ProbabilityMeasure (Fin 2)) (P : Fin 2 → Measure U) (δ : Kernel U (Fin 2)) :
    detectionErrorProb π P δ =
      priorProb π 0 * (∑ u : U, (δ u).real {1} * (P 0).real {u}) +
        priorProb π 1 * (∑ u : U, (δ u).real {0} * (P 1).real {u}) := rfl

/-- Equivalence between the expanded sum form of `detectionErrorProb` and the kernel-composition
form $\pi_0 \mathbb{P}(\hat{H} = H_1 \mid H_0) + \pi_1 \mathbb{P}(\hat{H} = H_0 \mid H_1)$. -/
theorem detectionErrorProb_eq_comp {U : Type*} [Fintype U] [MeasurableSpace U]
    [MeasurableSingletonClass U] (π : ProbabilityMeasure (Fin 2))
    (P : Fin 2 → Measure U) [∀ n, IsFiniteMeasure (P n)]
    (δ : Kernel U (Fin 2)) [IsMarkovKernel δ] :
    detectionErrorProb π P δ =
      priorProb π 0 * (δ ∘ₘ P 0).real {1} + priorProb π 1 * (δ ∘ₘ P 1).real {0} := by
  have hcomp : ∀ (n : Fin 2) (m : Fin 2),
      (δ ∘ₘ P n).real {m} = ∑ u : U, (δ u).real {m} * (P n).real {u} := by
    intro n m
    rw [measureReal_def, Measure.bind_apply (MeasurableSet.singleton m) δ.aemeasurable,
      lintegral_fintype, ENNReal.toReal_sum (fun u _ ↦
        ENNReal.mul_ne_top (measure_ne_top (δ u) {m}) (measure_ne_top (P n) {u}))]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [ENNReal.toReal_mul, measureReal_def, measureReal_def]
  rw [detectionErrorProb_def, hcomp 0 1, hcomp 1 0]

/-- Deterministic detector kernel associated with a decision rule $d : U \to \mathrm{Fin}\ 2$. -/
noncomputable def deterministicDetector {U : Type*} [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [Finite U] (d : U → Fin 2) : Kernel U (Fin 2) :=
  Kernel.deterministic d (measurable_of_finite d)

theorem deterministicDetector_def {U : Type*} [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [Finite U] (d : U → Fin 2) :
    deterministicDetector d = Kernel.deterministic d (measurable_of_finite d) := rfl

instance instIsMarkovKernelDeterministicDetector {U : Type*} [MeasurableSpace U]
    [DiscreteMeasurableSpace U] [Finite U] (d : U → Fin 2) :
    IsMarkovKernel (deterministicDetector d) := by
  rw [deterministicDetector_def]
  infer_instance

@[simp, grind =]
theorem deterministicDetector_real_singleton {U : Type*} [MeasurableSpace U]
    [DiscreteMeasurableSpace U] [Finite U] (d : U → Fin 2) (u : U) (m : Fin 2) :
    (deterministicDetector d u).real {m} = if d u = m then 1 else 0 := by
  rw [deterministicDetector_def, Kernel.deterministic_apply,
    measureReal_def, Measure.dirac_apply' _ (MeasurableSet.singleton m)]
  simp only [Set.indicator_apply, Set.mem_singleton_iff, eq_comm]
  split_ifs <;> simp

/-- Detection error probability of a deterministic decision rule $d : U \to \mathrm{Fin}\ 2$. -/
theorem detectionErrorProb_deterministic {U : Type*} [Fintype U] [MeasurableSpace U]
    [DiscreteMeasurableSpace U] (π : ProbabilityMeasure (Fin 2)) (P : Fin 2 → Measure U)
    (d : U → Fin 2) :
    detectionErrorProb π P (deterministicDetector d) =
      priorProb π 0 * (∑ u ∈ univ.filter (fun u ↦ d u = 1), (P 0).real {u}) +
        priorProb π 1 * (∑ u ∈ univ.filter (fun u ↦ d u = 0), (P 1).real {u}) := by
  rw [detectionErrorProb_def]
  simp only [deterministicDetector_real_singleton, ite_mul, one_mul, zero_mul,
    Finset.sum_filter]

/-- Maximum a posteriori (MAP) decision rule at the fusion center:
select $H_0$ if $\pi_0 p(\mathbf{u} \mid H_0) > \pi_1 p(\mathbf{u} \mid H_1)$, and $H_1$
otherwise. -/
noncomputable def mapDecisionRule {U : Type*} [MeasurableSpace U]
    (π : ProbabilityMeasure (Fin 2)) (P : Fin 2 → Measure U) (u : U) : Fin 2 :=
  @ite (Fin 2) (priorProb π 1 * (P 1).real {u} < priorProb π 0 * (P 0).real {u})
    (Classical.propDecidable _) 0 1

theorem mapDecisionRule_def {U : Type*} [MeasurableSpace U]
    (π : ProbabilityMeasure (Fin 2)) (P : Fin 2 → Measure U) (u : U) :
    mapDecisionRule π P u =
      @ite (Fin 2) (priorProb π 1 * (P 1).real {u} < priorProb π 0 * (P 0).real {u})
        (Classical.propDecidable _) 0 1 := rfl

@[simp, grind =]
theorem mapDecisionRule_eq_zero_iff {U : Type*} [MeasurableSpace U]
    (π : ProbabilityMeasure (Fin 2)) (P : Fin 2 → Measure U) (u : U) :
    mapDecisionRule π P u = 0 ↔
      priorProb π 1 * (P 1).real {u} < priorProb π 0 * (P 0).real {u} := by
  rw [mapDecisionRule_def]
  split_ifs with h
  · simp [h]
  · simp [h]

@[simp, grind =]
theorem mapDecisionRule_eq_one_iff {U : Type*} [MeasurableSpace U]
    (π : ProbabilityMeasure (Fin 2)) (P : Fin 2 → Measure U) (u : U) :
    mapDecisionRule π P u = 1 ↔
      priorProb π 0 * (P 0).real {u} ≤ priorProb π 1 * (P 1).real {u} := by
  rw [mapDecisionRule_def]
  split_ifs with h
  · simp [not_le.mpr h]
  · simp [not_lt.mp h]

/-- Likelihood-ratio equivalence for the MAP decision rule: when $\pi_1 p(\mathbf{u} \mid H_1) > 0$,
$\hat{H}_{\mathrm{MAP}}(\mathbf{u}) = H_0$ if and only if
$\frac{\pi_0 p(\mathbf{u} \mid H_0)}{\pi_1 p(\mathbf{u} \mid H_1)} > 1$. -/
theorem mapDecisionRule_eq_zero_iff_ratio_gt_one {U : Type*} [MeasurableSpace U]
    (π : ProbabilityMeasure (Fin 2)) (P : Fin 2 → Measure U) (u : U)
    (hpos : 0 < priorProb π 1 * (P 1).real {u}) :
    mapDecisionRule π P u = 0 ↔
      1 < (priorProb π 0 * (P 0).real {u}) / (priorProb π 1 * (P 1).real {u}) := by
  rw [mapDecisionRule_eq_zero_iff, one_lt_div hpos]

/-- Posterior probability comparison form of the MAP decision rule: when the marginal likelihood
$p(\mathbf{u}) = \pi_0 p(\mathbf{u} \mid H_0) + \pi_1 p(\mathbf{u} \mid H_1)$ is positive,
$\hat{H}_{\mathrm{MAP}}(\mathbf{u}) = H_0$ if and only if
$p(H_1 \mid \mathbf{u}) < p(H_0 \mid \mathbf{u})$. -/
theorem mapDecisionRule_eq_zero_iff_posterior_gt {U : Type*} [MeasurableSpace U]
    (π : ProbabilityMeasure (Fin 2)) (P : Fin 2 → Measure U) (u : U)
    (hpos : 0 < priorProb π 0 * (P 0).real {u} + priorProb π 1 * (P 1).real {u}) :
    mapDecisionRule π P u = 0 ↔
      (priorProb π 1 * (P 1).real {u}) /
          (priorProb π 0 * (P 0).real {u} + priorProb π 1 * (P 1).real {u}) <
        (priorProb π 0 * (P 0).real {u}) /
          (priorProb π 0 * (P 0).real {u} + priorProb π 1 * (P 1).real {u}) := by
  rw [mapDecisionRule_eq_zero_iff, div_lt_div_iff_of_pos_right hpos]

/-- Markov kernel representation of the MAP detector $\hat{H}_{\mathrm{MAP}}$. -/
noncomputable def mapDetectorKernel {U : Type*} [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [Finite U] (π : ProbabilityMeasure (Fin 2)) (P : Fin 2 → Measure U) : Kernel U (Fin 2) :=
  deterministicDetector (mapDecisionRule π P)

theorem mapDetectorKernel_def {U : Type*} [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [Finite U] (π : ProbabilityMeasure (Fin 2)) (P : Fin 2 → Measure U) :
    mapDetectorKernel π P = deterministicDetector (mapDecisionRule π P) := rfl

instance instIsMarkovKernelMapDetectorKernel {U : Type*} [MeasurableSpace U]
    [DiscreteMeasurableSpace U] [Finite U] (π : ProbabilityMeasure (Fin 2))
    (P : Fin 2 → Measure U) : IsMarkovKernel (mapDetectorKernel π P) := by
  rw [mapDetectorKernel_def]
  infer_instance

/-- Minimum achievable MAP detection error probability (MAPDEP):
$$P_E(H, \mathbf{u}) \triangleq \sum_{\mathbf{u}} \min\left\{\pi_0 p(\mathbf{u} \mid H_0),
  \pi_1 p(\mathbf{u} \mid H_1)\right\}.$$ -/
noncomputable def mapDetectionErrorProb {U : Type*} [Fintype U] [MeasurableSpace U]
    (π : ProbabilityMeasure (Fin 2)) (P : Fin 2 → Measure U) : ℝ :=
  ∑ u : U, min (priorProb π 0 * (P 0).real {u}) (priorProb π 1 * (P 1).real {u})

theorem mapDetectionErrorProb_def {U : Type*} [Fintype U] [MeasurableSpace U]
    (π : ProbabilityMeasure (Fin 2)) (P : Fin 2 → Measure U) :
    mapDetectionErrorProb π P =
      ∑ u : U, min (priorProb π 0 * (P 0).real {u}) (priorProb π 1 * (P 1).real {u}) := rfl

@[simp]
theorem mapDetectionErrorProb_nonneg {U : Type*} [Fintype U] [MeasurableSpace U]
    (π : ProbabilityMeasure (Fin 2)) (P : Fin 2 → Measure U) :
    0 ≤ mapDetectionErrorProb π P := by
  rw [mapDetectionErrorProb_def]
  exact Finset.sum_nonneg fun _ _ ↦ le_min (mul_nonneg (priorProb_nonneg π 0) measureReal_nonneg)
    (mul_nonneg (priorProb_nonneg π 1) measureReal_nonneg)

private lemma detector_prob_zero_add_one {U : Type*} [MeasurableSpace U]
    (δ : Kernel U (Fin 2)) [IsMarkovKernel δ] (u : U) :
    (δ u).real {0} + (δ u).real {1} = 1 := by
  rw [← Fin.sum_univ_two (fun m ↦ (δ u).real {m}), sum_measureReal_singleton]
  simp

private lemma convex_comb_ge_min {a b q₀ q₁ : ℝ} (hq₀ : 0 ≤ q₀) (hq₁ : 0 ≤ q₁)
    (hsum : q₀ + q₁ = 1) :
    min a b ≤ q₁ * a + q₀ * b := by
  calc
    min a b = q₁ * min a b + q₀ * min a b := by
      have h1 : q₁ + q₀ = 1 := by linarith
      calc
        min a b = 1 * min a b := (one_mul _).symm
        _ = (q₁ + q₀) * min a b := by rw [h1]
        _ = q₁ * min a b + q₀ * min a b := add_mul _ _ _
    _ ≤ q₁ * a + q₀ * b :=
      add_le_add (mul_le_mul_of_nonneg_left (min_le_left a b) hq₁)
        (mul_le_mul_of_nonneg_left (min_le_right a b) hq₀)

/-- **MAP Optimality Lower Bound**: For any (possibly randomized) fusion-center detector
$\delta : U \leadsto \mathrm{Fin}\ 2$, its detection error probability satisfies
$P_e(H, \mathbf{u}, \delta) \ge P_E(H, \mathbf{u})$. -/
theorem mapDetectionErrorProb_le_detectionErrorProb {U : Type*} [Fintype U] [MeasurableSpace U]
    (π : ProbabilityMeasure (Fin 2)) (P : Fin 2 → Measure U)
    (δ : Kernel U (Fin 2)) [IsMarkovKernel δ] :
    mapDetectionErrorProb π P ≤ detectionErrorProb π P δ := by
  rw [mapDetectionErrorProb_def, detectionErrorProb_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  have hsum : (δ u).real {0} + (δ u).real {1} = 1 := detector_prob_zero_add_one δ u
  have hmin := convex_comb_ge_min
    (a := priorProb π 0 * (P 0).real {u}) (b := priorProb π 1 * (P 1).real {u})
    (measureReal_nonneg (μ := δ u) (s := {0}))
    (measureReal_nonneg (μ := δ u) (s := {1})) hsum
  refine hmin.trans_eq ?_
  ring

/-- **MAP Achievability**: The MAP detector $\hat{H}_{\mathrm{MAP}}$ attains the minimum detection
error probability: $P_e(H, \mathbf{u}, \hat{H}_{\mathrm{MAP}}) = P_E(H, \mathbf{u})$. -/
theorem detectionErrorProb_mapDetectorKernel {U : Type*} [Fintype U] [MeasurableSpace U]
    [DiscreteMeasurableSpace U] (π : ProbabilityMeasure (Fin 2)) (P : Fin 2 → Measure U) :
    detectionErrorProb π P (mapDetectorKernel π P) = mapDetectionErrorProb π P := by
  rw [mapDetectorKernel_def, detectionErrorProb_def, mapDetectionErrorProb_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [deterministicDetector_real_singleton]
  by_cases h : priorProb π 1 * (P 1).real {u} < priorProb π 0 * (P 0).real {u}
  · have h0 : mapDecisionRule π P u = 0 := (mapDecisionRule_eq_zero_iff π P u).2 h
    simp [h0, min_eq_right h.le]
  · have hle : priorProb π 0 * (P 0).real {u} ≤ priorProb π 1 * (P 1).real {u} := not_lt.1 h
    have h1 : mapDecisionRule π P u = 1 := (mapDecisionRule_eq_one_iff π P u).2 hle
    simp [h1, min_eq_left hle]

/-- Decision-region decomposition of the MAP detection error probability (Eq. (6)):
$P_e(H, \mathbf{u}, \hat{H}_{\mathrm{MAP}}) =
\sum_{\mathbf{u} : \pi_1 p(\mathbf{u} \mid H_1) < \pi_0 p(\mathbf{u} \mid H_0)}
  \pi_1 p(\mathbf{u} \mid H_1) +
\sum_{\mathbf{u} : \pi_0 p(\mathbf{u} \mid H_0) \le \pi_1 p(\mathbf{u} \mid H_1)}
  \pi_0 p(\mathbf{u} \mid H_0)$. -/
theorem detectionErrorProb_mapDetectorKernel_eq_split {U : Type*} [Fintype U] [MeasurableSpace U]
    [DiscreteMeasurableSpace U] (π : ProbabilityMeasure (Fin 2)) (P : Fin 2 → Measure U) :
    detectionErrorProb π P (mapDetectorKernel π P) =
      (∑ u ∈ univ.filter (fun u ↦ priorProb π 1 * (P 1).real {u} < priorProb π 0 * (P 0).real {u}),
        priorProb π 1 * (P 1).real {u}) +
      (∑ u ∈ univ.filter (fun u ↦ priorProb π 0 * (P 0).real {u} ≤ priorProb π 1 * (P 1).real {u}),
        priorProb π 0 * (P 0).real {u}) := by
  rw [mapDetectorKernel_def, detectionErrorProb_deterministic, Finset.mul_sum, Finset.mul_sum,
    add_comm]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mapDecisionRule_eq_zero_iff]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mapDecisionRule_eq_one_iff]

/-- **Existence of Globally Optimal Detector**: There exists a deterministic Markov kernel
detector $\delta^*$ (namely `mapDetectorKernel π P`) minimizing $P_e(H, \mathbf{u}, \delta)$ over
all Markov kernel detectors $\delta$, with value $P_E(H, \mathbf{u})$. -/
theorem exists_optimal_detector {U : Type*} [Fintype U] [MeasurableSpace U]
    [DiscreteMeasurableSpace U] (π : ProbabilityMeasure (Fin 2)) (P : Fin 2 → Measure U) :
    ∃ δ_opt : Kernel U (Fin 2), IsMarkovKernel δ_opt ∧
      detectionErrorProb π P δ_opt = mapDetectionErrorProb π P ∧
      ∀ δ : Kernel U (Fin 2), IsMarkovKernel δ →
        detectionErrorProb π P δ_opt ≤ detectionErrorProb π P δ :=
  ⟨mapDetectorKernel π P, inferInstance, detectionErrorProb_mapDetectorKernel π P,
    fun δ _ ↦ (detectionErrorProb_mapDetectorKernel π P).symm ▸
      mapDetectionErrorProb_le_detectionErrorProb π P δ⟩

/-- **Remark 1**: $P_E(H, \mathbf{u})$ is the exact minimum
achievable detection error probability over all Markov kernel detectors $\delta : U \leadsto
\mathrm{Fin}\ 2$. -/
theorem rem_MAPDEP_metric {U : Type*} [Fintype U] [MeasurableSpace U]
    [DiscreteMeasurableSpace U] (π : ProbabilityMeasure (Fin 2)) (P : Fin 2 → Measure U) :
    IsLeast {r : ℝ | ∃ δ : Kernel U (Fin 2), IsMarkovKernel δ ∧ detectionErrorProb π P δ = r}
      (mapDetectionErrorProb π P) :=
  ⟨⟨mapDetectorKernel π P, inferInstance, detectionErrorProb_mapDetectorKernel π P⟩,
    fun _ ⟨δ, _, hr⟩ ↦ hr ▸ mapDetectionErrorProb_le_detectionErrorProb π P δ⟩

/-- Upper bound on MAPDEP by the minimum prior probability:
$P_E(H, \mathbf{u}) \le \min(\pi_0, \pi_1)$. -/
theorem mapDetectionErrorProb_le_min_prior {U : Type*} [Fintype U] [MeasurableSpace U]
    [MeasurableSingletonClass U] (π : ProbabilityMeasure (Fin 2))
    (P : Fin 2 → Measure U) [∀ n, IsProbabilityMeasure (P n)] :
    mapDetectionErrorProb π P ≤ min (priorProb π 0) (priorProb π 1) := by
  rw [mapDetectionErrorProb_def]
  refine le_min ?_ ?_
  · calc
      ∑ u : U, min (priorProb π 0 * (P 0).real {u}) (priorProb π 1 * (P 1).real {u})
        ≤ ∑ u : U, priorProb π 0 * (P 0).real {u} :=
          Finset.sum_le_sum fun u _ ↦ min_le_left _ _
      _ = priorProb π 0 * ∑ u : U, (P 0).real {u} := (Finset.mul_sum _ _ _).symm
      _ = priorProb π 0 := by rw [sum_measureReal_singleton]; simp
  · calc
      ∑ u : U, min (priorProb π 0 * (P 0).real {u}) (priorProb π 1 * (P 1).real {u})
        ≤ ∑ u : U, priorProb π 1 * (P 1).real {u} :=
          Finset.sum_le_sum fun u _ ↦ min_le_right _ _
      _ = priorProb π 1 * ∑ u : U, (P 1).real {u} := (Finset.mul_sum _ _ _).symm
      _ = priorProb π 1 := by rw [sum_measureReal_singleton]; simp

end MAPOptimality

/-! ### Bridge to Mathlib's decision-theoretic risk -/

section DecisionTheoryBridge

/-- Zero-one classification loss $\ell(h, \hat{h}) = \mathbf{1}_{h \neq \hat{h}}$ on
`Fin 2`. -/
noncomputable def zeroOneLoss (h hHat : Fin 2) : ℝ≥0∞ :=
  if h = hHat then 0 else 1

theorem zeroOneLoss_def (h hHat : Fin 2) :
    zeroOneLoss h hHat = if h = hHat then 0 else 1 := rfl

/-- Conditional channel kernel $P : \mathrm{Fin}\ 2 \leadsto U$ associated with an indexed family
of observation measures $P_n$ on $U$. -/
noncomputable def condChannelKernel {U : Type*} [MeasurableSpace U] (P : Fin 2 → Measure U) :
    Kernel (Fin 2) U :=
  ⟨P, Measurable.of_discrete⟩

theorem condChannelKernel_def {U : Type*} [MeasurableSpace U] (P : Fin 2 → Measure U) :
    condChannelKernel P = ⟨P, Measurable.of_discrete⟩ := rfl

@[simp]
theorem condChannelKernel_apply {U : Type*} [MeasurableSpace U] (P : Fin 2 → Measure U)
    (n : Fin 2) : condChannelKernel P n = P n := rfl

/-- The detection error probability `detectionErrorProb` coincides with Mathlib's
`ProbabilityTheory.avgRisk` under zero-one loss `zeroOneLoss` and conditional channel kernel
`condChannelKernel P`. -/
theorem detectionErrorProb_eq_avgRisk {U : Type*} [Fintype U] [MeasurableSpace U]
    [DiscreteMeasurableSpace U] (π : ProbabilityMeasure (Fin 2))
    (P : Fin 2 → Measure U) [∀ n, IsFiniteMeasure (P n)]
    (δ : Kernel U (Fin 2)) [IsMarkovKernel δ] :
    ENNReal.ofReal (detectionErrorProb π P δ) =
      ProbabilityTheory.avgRisk zeroOneLoss (condChannelKernel P) δ (π : Measure (Fin 2)) := by
  rw [detectionErrorProb_eq_comp,
    ENNReal.ofReal_add (mul_nonneg (priorProb_nonneg π 0) measureReal_nonneg)
      (mul_nonneg (priorProb_nonneg π 1) measureReal_nonneg),
    ENNReal.ofReal_mul (priorProb_nonneg π 0), ENNReal.ofReal_mul (priorProb_nonneg π 1)]
  simp only [priorProb_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ProbabilityTheory.avgRisk, lintegral_fintype, Fin.sum_univ_two, Kernel.comp_apply,
    condChannelKernel_apply, zeroOneLoss_def]
  norm_num [mul_comm]

/-- The MAP detection error probability `mapDetectionErrorProb` coincides with Mathlib's
`ProbabilityTheory.bayesRisk` under zero-one loss `zeroOneLoss` and conditional channel kernel
`condChannelKernel P`. -/
theorem mapDetectionErrorProb_eq_bayesRisk {U : Type*} [Fintype U] [MeasurableSpace U]
    [DiscreteMeasurableSpace U] (π : ProbabilityMeasure (Fin 2))
    (P : Fin 2 → Measure U) [∀ n, IsFiniteMeasure (P n)] :
    ENNReal.ofReal (mapDetectionErrorProb π P) =
      ProbabilityTheory.bayesRisk zeroOneLoss (condChannelKernel P) (π : Measure (Fin 2)) := by
  refine le_antisymm ?_ ?_
  · rw [ProbabilityTheory.bayesRisk]
    refine le_iInf₂ fun δ _ ↦ ?_
    rw [← detectionErrorProb_eq_avgRisk π P δ]
    exact ENNReal.ofReal_le_ofReal (mapDetectionErrorProb_le_detectionErrorProb π P δ)
  · calc
      ProbabilityTheory.bayesRisk zeroOneLoss (condChannelKernel P) (π : Measure (Fin 2))
        ≤ ProbabilityTheory.avgRisk zeroOneLoss (condChannelKernel P) (mapDetectorKernel π P)
            (π : Measure (Fin 2)) :=
          ProbabilityTheory.bayesRisk_le_avgRisk _ _ _ _
      _ = ENNReal.ofReal (detectionErrorProb π P (mapDetectorKernel π P)) :=
          (detectionErrorProb_eq_avgRisk π P (mapDetectorKernel π P)).symm
      _ = ENNReal.ofReal (mapDetectionErrorProb π P) := by
          rw [detectionErrorProb_mapDetectorKernel]

end DecisionTheoryBridge

/-! ### Non-vacuity witness -/

section Witness

/-- Non-vacuity witness for the distributed detection model with $K = 2$ sensors, binary
quantization ($L = 2$), equiprobable priors, and asymmetric binary symmetric sensor channels. -/
theorem exists_systemModel_witness :
    ∃ (π : ProbabilityMeasure (Fin 2)) (obsLaw : Fin 2 → ProbabilityMeasure (Fin 2))
      (κ : Fin 2 → Kernel (Fin 2) (Fin 2)),
      (∀ k, IsMarkovKernel (κ k)) ∧
      priorProb π 0 = 1 / 2 ∧
      0 < mapDetectionErrorProb π (jointQuantizedLaw obsLaw κ) ∧
      mapDetectionErrorProb π (jointQuantizedLaw obsLaw κ) < 1 / 2 := by
  let p0nn : Fin 2 → ℝ≥0 := fun _ ↦ 1 / 2
  have hp0 : ∑ n : Fin 2, (p0nn n : ℝ≥0∞) = 1 := by
    rw [Fin.sum_univ_two, ← ENNReal.coe_add]
    norm_num [p0nn]
  let π : ProbabilityMeasure (Fin 2) :=
    ⟨(PMF.ofFintype (fun n ↦ (p0nn n : ℝ≥0∞)) hp0).toMeasure, inferInstance⟩
  let q0nn : Fin 2 → ℝ≥0 := fun x ↦ if x = 0 then 3 / 4 else 1 / 4
  have hq0 : ∑ x : Fin 2, (q0nn x : ℝ≥0∞) = 1 := by
    rw [Fin.sum_univ_two, ← ENNReal.coe_add]
    norm_num [q0nn]
  let q1nn : Fin 2 → ℝ≥0 := fun x ↦ if x = 0 then 1 / 4 else 3 / 4
  have hq1 : ∑ x : Fin 2, (q1nn x : ℝ≥0∞) = 1 := by
    rw [Fin.sum_univ_two, ← ENNReal.coe_add]
    norm_num [q1nn]
  let obsLaw : Fin 2 → ProbabilityMeasure (Fin 2) := fun n ↦
    if n = 0 then ⟨(PMF.ofFintype (fun x ↦ (q0nn x : ℝ≥0∞)) hq0).toMeasure, inferInstance⟩
    else ⟨(PMF.ofFintype (fun x ↦ (q1nn x : ℝ≥0∞)) hq1).toMeasure, inferInstance⟩
  let κ : Fin 2 → Kernel (Fin 2) (Fin 2) := fun _ ↦ Kernel.id
  have hκ : ∀ k, IsMarkovKernel (κ k) := fun _ ↦ inferInstance
  have hπ0 : priorProb π 0 = 1 / 2 := by
    rw [priorProb_def, measureReal_def]
    simp [π, p0nn]
  have hπ1 : priorProb π 1 = 1 / 2 := by
    rw [priorProb_def, measureReal_def]
    simp [π, p0nn]
  have hs0 : ∀ k, (sensorQuantizedLaw obsLaw (κ k) 0).real {0} = 3 / 4 := fun k ↦ by
    rw [sensorQuantizedLaw_def]
    simp [κ, obsLaw, measureReal_def, q0nn]
  have hs0' : ∀ k, (sensorQuantizedLaw obsLaw (κ k) 0).real {1} = 1 / 4 := fun k ↦ by
    rw [sensorQuantizedLaw_def]
    simp [κ, obsLaw, measureReal_def, q0nn]
  have hs1 : ∀ k, (sensorQuantizedLaw obsLaw (κ k) 1).real {0} = 1 / 4 := fun k ↦ by
    rw [sensorQuantizedLaw_def]
    simp [κ, obsLaw, measureReal_def, q1nn]
  have hs1' : ∀ k, (sensorQuantizedLaw obsLaw (κ k) 1).real {1} = 3 / 4 := fun k ↦ by
    rw [sensorQuantizedLaw_def]
    simp [κ, obsLaw, measureReal_def, q1nn]
  have hval : mapDetectionErrorProb π (jointQuantizedLaw obsLaw κ) = 1 / 4 := by
    rw [mapDetectionErrorProb_def]
    refine (Fintype.sum_equiv (finTwoArrowEquiv (Fin 2))
      (fun u : Fin 2 → Fin 2 ↦
        min (priorProb π 0 * (jointQuantizedLaw obsLaw κ 0).real {u})
          (priorProb π 1 * (jointQuantizedLaw obsLaw κ 1).real {u}))
      (fun x : Fin 2 × Fin 2 ↦
        min (1 / 2 * ((sensorQuantizedLaw obsLaw (κ 0) 0).real {x.1} *
            (sensorQuantizedLaw obsLaw (κ 1) 0).real {x.2}))
          (1 / 2 * ((sensorQuantizedLaw obsLaw (κ 0) 1).real {x.1} *
            (sensorQuantizedLaw obsLaw (κ 1) 1).real {x.2})))
      (fun u ↦ ?_)).trans ?_
    · simp only [jointQuantizedProb_eq_prod, Fin.prod_univ_two, hπ0, hπ1, finTwoArrowEquiv]
      rfl
    · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hs0, hs0', hs1, hs1']
      norm_num
  refine ⟨π, obsLaw, κ, hκ, hπ0, ?_, ?_⟩
  · rw [hval]; norm_num
  · rw [hval]; norm_num

end Witness

end Papers.arxiv_2404_00309
