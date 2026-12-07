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

public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2404_00309.BinaryQuantizer

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar-Average Fusion Center Detector and Optimality (Theorem 1)

This module formalizes Section III.B, Theorem 1, and Appendix C of Guo et al.
(`arXiv:2404.00309v1`).

## Main declarations

* `Papers.arxiv_2404_00309.meanQuantized`, `Papers.arxiv_2404_00309.meanGridPoint`:
  empirical average $\bar{u} = \frac{1}{K} \sum_{k=1}^K u_k$ of binary quantized messages
  $\mathbf{u} \in (\mathrm{Fin}\ K \to \mathrm{Fin}\ 2)$ and uniform grid points $k / K$.
* `Papers.arxiv_2404_00309.meanQuantizedLaw`,
  `Papers.arxiv_2404_00309.meanQuantizedLaw_real_singleton`,
  `Papers.arxiv_2404_00309.meanQuantizedLaw_eq_map_binomial`: conditional distribution
  $p(\bar{u} \mid H_n)$ as the pushforward of the joint binary sensor law under `meanQuantized`,
  its binomial PMF $p(\bar{u} = k/K \mid H_n) = \binom{K}{k} \gamma(H_n)^k (1 - \gamma(H_n))^{K-k}$,
  and its identification with the rescaled `ProbabilityTheory.binomial` distribution.
* `Papers.arxiv_2404_00309.liftMeanDetector`,
  `Papers.arxiv_2404_00309.meanDetectionErrorProb`,
  `Papers.arxiv_2404_00309.detectionErrorProb_liftMeanDetector`: lifting a scalar-average
  fusion-center detector $\bar{\delta} : \mathbb{R} \leadsto \mathrm{Fin}\ 2$ to
  $\mathbf{u} \mapsto \bar{\delta}(\bar{u})$ and equivalence of its detection error probability
  with `meanDetectionErrorProb`.
* `Papers.arxiv_2404_00309.meanMapDecisionRule`,
  `Papers.arxiv_2404_00309.meanMapDecisionRule_eq_zero_iff_posterior`,
  `Papers.arxiv_2404_00309.meanMapDetectorKernel`, `Papers.arxiv_2404_00309.meanMAPDEP`:
  scalar-average MAP decision rule $\hat{H}_{\mathrm{MAP}}(\bar{u}) = \arg\max_H p(H \mid \bar{u})$,
  its Markov kernel realization, and the mean-fusion MAPDEP $P_E(H, \bar{u})$.
* `Papers.arxiv_2404_00309.meanMAPDEP_le_meanDetectionErrorProb`,
  `Papers.arxiv_2404_00309.meanDetectionErrorProb_meanMapDetectorKernel`,
  `Papers.arxiv_2404_00309.opt_mean_fusion`,
  `Papers.arxiv_2404_00309.detectionErrorProb_liftMeanMapDetector`: optimality of the
  scalar-average MAP detector and equality $P_E(H, \mathbf{u}) = P_E^{\mathrm{binary}} =
  P_E(H, \bar{u})$.
* `Papers.arxiv_2404_00309.exists_meanFusion_witness`: concrete non-vacuity witness with a
  non-constant dithered binary quantizer and Lebesgue-density observations.

## Source correspondence

* `\label{sec:detector_design}`, `\label{eq:mean_fusion_MAPDEP}`:
  `meanQuantized`, `meanMAPDEP`, `opt_mean_fusion`, `detectionErrorProb_liftMeanMapDetector`.
* `\label{eq:MAP_detector_average}`, Fig. 3: `liftMeanDetector`, `meanMapDecisionRule`,
  `meanMapDecisionRule_eq_zero_iff_posterior`, `meanMapDetectorKernel`.
* `\label{append:proof_mean_fusion}`, `\label{eq: bernoulli_binomial_distribution}`:
  `meanQuantizedLaw`, `meanQuantizedLaw_real_singleton`, `meanQuantizedLaw_eq_map_binomial`,
  `meanQuantizedLaw_real_singleton_eq_zero_of_notMem`.

## Formalization notes

* In `arXiv:2404.00309v1`, Appendix C writes "with given
  $\theta$" instead of $H$ before `\eqref{eq: bernoulli_binomial_distribution}`, and repeats the
  stray `p` before `(1 - \gamma(H_n))^{K-k}` in the unnumbered MAPDEP display.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2404_00309

/-! ### Empirical average of binary quantized sensor reports -/

section MeanQuantized

private lemma finTwo_val_eq_ite (x : Fin 2) :
    ((x : ℕ) : ℝ) = if x = 1 then 1 else 0 := by
  fin_cases x <;> norm_num

/-- Empirical average $\bar{u} = \frac{1}{K} \sum_{k=1}^K u_k$ of a binary quantized vector
$\mathbf{u} \in (\mathrm{Fin}\ K \to \mathrm{Fin}\ 2)$. -/
noncomputable def meanQuantized (K : ℕ) (u : Fin K → Fin 2) : ℝ :=
  (∑ k : Fin K, ((u k : ℕ) : ℝ)) / (K : ℝ)

theorem meanQuantized_def (K : ℕ) (u : Fin K → Fin 2) :
    meanQuantized K u = (∑ k : Fin K, ((u k : ℕ) : ℝ)) / (K : ℝ) := rfl

/-- Expression of `meanQuantized` as normalized Hamming weight:
$\bar{u} = \frac{1}{K} \mathrm{wt}_H(\mathbf{u})$. -/
theorem meanQuantized_eq_hammingWeight_div (K : ℕ) (u : Fin K → Fin 2) :
    meanQuantized K u = (hammingWeight K u : ℝ) / (K : ℝ) := by
  rw [meanQuantized_def, hammingWeight_def]
  have hsum : (∑ k : Fin K, ((u k : ℕ) : ℝ)) =
      ((Finset.univ.filter (fun k : Fin K ↦ u k = 1)).card : ℝ) := by
    simp_rw [finTwo_val_eq_ite]
    rw [Finset.sum_boole]
  rw [hsum]

@[simp]
theorem meanQuantized_nonneg (K : ℕ) (u : Fin K → Fin 2) :
    0 ≤ meanQuantized K u := by
  rw [meanQuantized_eq_hammingWeight_div]
  positivity

@[simp]
theorem meanQuantized_le_one (K : ℕ) (u : Fin K → Fin 2) :
    meanQuantized K u ≤ 1 := by
  rw [meanQuantized_eq_hammingWeight_div]
  by_cases hK : K = 0
  · subst hK
    norm_num
  · have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
    have hle : (hammingWeight K u : ℝ) ≤ K := Nat.cast_le.mpr (hammingWeight_le K u)
    exact (div_le_one hKpos).mpr hle

theorem meanQuantized_mem_Icc (K : ℕ) (u : Fin K → Fin 2) :
    meanQuantized K u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨meanQuantized_nonneg K u, meanQuantized_le_one K u⟩

/-- Characterization $\bar{u} = k / K \iff \mathrm{wt}_H(\mathbf{u}) = k$ for $K \neq 0$. -/
theorem meanQuantized_eq_div_iff {K : ℕ} (hK : K ≠ 0) (u : Fin K → Fin 2) (k : ℕ) :
    meanQuantized K u = (k : ℝ) / (K : ℝ) ↔ hammingWeight K u = k := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  rw [meanQuantized_eq_hammingWeight_div, div_left_inj₀ hKne, Nat.cast_inj]

/-- Grid point $k / K \in \mathbb{R}$ representing the empirical average of $k$ ones among $K$
binary sensor reports. -/
noncomputable def meanGridPoint (K k : ℕ) : ℝ :=
  (k : ℝ) / (K : ℝ)

theorem meanGridPoint_def (K k : ℕ) :
    meanGridPoint K k = (k : ℝ) / (K : ℝ) := rfl

theorem meanQuantized_eq_meanGridPoint (K : ℕ) (u : Fin K → Fin 2) :
    meanQuantized K u = meanGridPoint K (hammingWeight K u) := by
  rw [meanQuantized_eq_hammingWeight_div, meanGridPoint_def]

/-- Injectivity of the grid map $k \mapsto k / K$ on $\mathbb{N}$ when $K \neq 0$. -/
theorem meanGridPoint_injective {K : ℕ} (hK : K ≠ 0) :
    Function.Injective (meanGridPoint K) := by
  intro k₁ k₂ h
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  rw [meanGridPoint_def, meanGridPoint_def, div_left_inj₀ hKne, Nat.cast_inj] at h
  exact h

private lemma meanGridPoint_injOn_range (K : ℕ) :
    Set.InjOn (meanGridPoint K) (Finset.range (K + 1)) := by
  intro k₁ hk₁ k₂ hk₂ h
  by_cases hK : K = 0
  · subst hK
    simp only [Finset.coe_range, Set.mem_Iio] at hk₁ hk₂
    omega
  · exact meanGridPoint_injective hK h

end MeanQuantized

/-! ### Conditional binomial distribution of the empirical average -/

section MeanQuantizedLaw

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Conditional distribution $p(\bar{u} \mid H_n)$ of the empirical average $\bar{u}$ across $K$
conditionally i.i.d. binary sensor quantizers given hypothesis $H_n$. -/
noncomputable def meanQuantizedLaw (K : ℕ) (obsLaw : Fin 2 → ProbabilityMeasure Ω)
    (κ : Kernel Ω (Fin 2)) (n : Fin 2) : Measure ℝ :=
  (jointQuantizedLaw obsLaw (fun _ : Fin K ↦ κ) n).map (meanQuantized K)

theorem meanQuantizedLaw_def (K : ℕ) (obsLaw : Fin 2 → ProbabilityMeasure Ω)
    (κ : Kernel Ω (Fin 2)) (n : Fin 2) :
    meanQuantizedLaw K obsLaw κ n =
      (jointQuantizedLaw obsLaw (fun _ : Fin K ↦ κ) n).map (meanQuantized K) := rfl

instance instIsProbabilityMeasureMeanQuantizedLaw (K : ℕ)
    (obsLaw : Fin 2 → ProbabilityMeasure Ω) (κ : Kernel Ω (Fin 2)) [IsMarkovKernel κ]
    (n : Fin 2) : IsProbabilityMeasure (meanQuantizedLaw K obsLaw κ n) := by
  rw [meanQuantizedLaw_def]
  have hmeas : AEMeasurable (meanQuantized K)
      (jointQuantizedLaw obsLaw (fun _ : Fin K ↦ κ) n) :=
    (measurable_of_finite (meanQuantized K)).aemeasurable
  infer_instance

/-- Identification of the conditional law $p(\bar{u} \mid H_n)$ with the pushforward of the
binomial distribution $\mathrm{Bin}(K, \gamma(H_n))$ under the grid map $k \mapsto k / K$. -/
theorem meanQuantizedLaw_eq_map_binomial (K : ℕ) (obsLaw : Fin 2 → ProbabilityMeasure Ω)
    (κ : Kernel Ω (Fin 2)) [IsMarkovKernel κ] (n : Fin 2) :
    meanQuantizedLaw K obsLaw κ n =
      (ProbabilityTheory.binomial K
        ⟨binaryQuantizedOneProb obsLaw κ n,
          binaryQuantizedOneProb_mem_Icc obsLaw κ n⟩).map (meanGridPoint K) := by
  classical
  let μ : Measure (Fin K → Fin 2) := jointQuantizedLaw obsLaw (fun _ : Fin K ↦ κ) n
  let γ : ℝ := binaryQuantizedOneProb obsLaw κ n
  let p : unitInterval := ⟨γ, binaryQuantizedOneProb_mem_Icc obsLaw κ n⟩
  have hbin : (ProbabilityTheory.binomial K p).map (meanGridPoint K) =
      ∑ k ∈ Finset.Iic K,
        ENNReal.ofReal ((Nat.choose K k : ℝ) * γ ^ k * (1 - γ) ^ (K - k)) •
          Measure.dirac (meanGridPoint K k) := by
    rw [ProbabilityTheory.binomial_eq_sum_dirac K p, Measure.map_finset_sum .of_discrete]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Measure.map_smul _ (by fun_prop), Measure.map_dirac' .of_discrete]
  rw [hbin]
  ext s hs
  rw [meanQuantizedLaw_def, Measure.map_apply (measurable_of_finite _) hs,
    FunLike.coe_sum, Finset.sum_apply]
  have hpre : meanQuantized K ⁻¹' s =
      ((Finset.univ.filter (fun u : Fin K → Fin 2 ↦ meanQuantized K u ∈ s) :
        Finset (Fin K → Fin 2)) : Set (Fin K → Fin 2)) := by
    ext u
    simp
  rw [hpre, Finset.coe_filter]
  have hdisj : Set.PairwiseDisjoint
      (Finset.univ.filter (fun u : Fin K → Fin 2 ↦ meanQuantized K u ∈ s) :
        Set (Fin K → Fin 2))
      (fun u ↦ ({u} : Set (Fin K → Fin 2))) :=
    fun u₁ _ u₂ _ hne ↦ Set.disjoint_singleton.mpr hne
  have hunion : (⋃ u ∈ Finset.univ.filter (fun u : Fin K → Fin 2 ↦ meanQuantized K u ∈ s),
      ({u} : Set (Fin K → Fin 2))) =
      {a : Fin K → Fin 2 | a ∈ Finset.univ ∧ meanQuantized K a ∈ s} := by
    ext u
    simp
  rw [← hunion, measure_biUnion_finset hdisj (fun u _ ↦ MeasurableSet.singleton u),
    Finset.sum_filter]
  have hmaps : ∀ u ∈ (Finset.univ : Finset (Fin K → Fin 2)),
      hammingWeight K u ∈ Finset.Iic K := fun u _ ↦
    Finset.mem_Iic.mpr (hammingWeight_le K u)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  let Uk : Finset (Fin K → Fin 2) :=
    Finset.univ.filter (fun u : Fin K → Fin 2 ↦ hammingWeight K u = k)
  have hcongr : (∑ u ∈ Uk, if meanQuantized K u ∈ s then μ {u} else 0) =
      ∑ _u ∈ Uk,
        (if meanGridPoint K k ∈ s then ENNReal.ofReal (γ ^ k * (1 - γ) ^ (K - k)) else 0) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hk : hammingWeight K u = k := (Finset.mem_filter.mp hu).2
    rw [meanQuantized_eq_meanGridPoint K u, hk]
    split_ifs
    · have hreal : μ.real {u} = γ ^ k * (1 - γ) ^ (K - k) :=
        jointBinaryQuantizedProb_eq obsLaw κ n u hk
      rw [← hreal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ {u})]
    · rfl
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_hammingWeight_eq_choose K k]
  split_ifs with hmem
  · rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]
  · rw [Set.indicator_of_notMem hmem, mul_zero, mul_zero]

/-- Conditional binomial PMF of the empirical average $\bar{u}$ given hypothesis $H_n$:
$$p\left(\bar{u} = \frac{k}{K} \mid H_n\right) =
  \binom{K}{k} \gamma(H_n)^k (1 - \gamma(H_n))^{K - k}$$
for $K \neq 0$ and $0 \le k \le K$. -/
theorem meanQuantizedLaw_real_singleton (K : ℕ) [NeZero K]
    (obsLaw : Fin 2 → ProbabilityMeasure Ω) (κ : Kernel Ω (Fin 2)) [IsMarkovKernel κ]
    (n : Fin 2) (k : ℕ) (hk : k ≤ K) :
    (meanQuantizedLaw K obsLaw κ n).real {meanGridPoint K k} =
      (Nat.choose K k : ℝ) * binaryQuantizedOneProb obsLaw κ n ^ k *
        (1 - binaryQuantizedOneProb obsLaw κ n) ^ (K - k) := by
  let p : unitInterval :=
    ⟨binaryQuantizedOneProb obsLaw κ n, binaryQuantizedOneProb_mem_Icc obsLaw κ n⟩
  rw [meanQuantizedLaw_eq_map_binomial K obsLaw κ n, measureReal_def,
    Measure.map_apply .of_discrete (MeasurableSet.singleton _),
    ProbabilityTheory.binomial_eq_sum_dirac K p,
    FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single k]
  · have hmem : k ∈ meanGridPoint K ⁻¹' {meanGridPoint K k} := rfl
    rw [smul_apply, Measure.dirac_apply' _ .of_discrete, Set.indicator_of_mem hmem,
      Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.toReal_ofReal ProbabilityTheory.binomial_nonneg
  · intro j _ hj
    have hne : j ∉ meanGridPoint K ⁻¹' {meanGridPoint K k} := by
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact fun heq ↦ hj (meanGridPoint_injective (NeZero.ne K) heq)
    rw [smul_apply, Measure.dirac_apply' _ .of_discrete,
      Set.indicator_of_notMem hne, smul_zero]
  · intro hk_not
    exact False.elim (hk_not (Finset.mem_Iic.mpr hk))

/-- Outside the grid $\{k / K : 0 \le k \le K\}$, every singleton has zero probability mass under
`meanQuantizedLaw`. -/
theorem meanQuantizedLaw_real_singleton_eq_zero_of_notMem (K : ℕ)
    (obsLaw : Fin 2 → ProbabilityMeasure Ω) (κ : Kernel Ω (Fin 2)) [IsMarkovKernel κ]
    (n : Fin 2) {x : ℝ} (hx : ∀ k ∈ Finset.range (K + 1), x ≠ meanGridPoint K k) :
    (meanQuantizedLaw K obsLaw κ n).real {x} = 0 := by
  let p : unitInterval :=
    ⟨binaryQuantizedOneProb obsLaw κ n, binaryQuantizedOneProb_mem_Icc obsLaw κ n⟩
  rw [meanQuantizedLaw_eq_map_binomial K obsLaw κ n, measureReal_def,
    Measure.map_apply .of_discrete (MeasurableSet.singleton x),
    ProbabilityTheory.binomial_eq_sum_dirac K p,
    FunLike.coe_sum, Finset.sum_apply]
  have hzero : (∑ k ∈ Finset.Iic K,
      (ENNReal.ofReal ((Nat.choose K k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (K - k)) •
        Measure.dirac k) (meanGridPoint K ⁻¹' {x})) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_range : k ∈ Finset.range (K + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Iic.mp hk))
    have hne : k ∉ meanGridPoint K ⁻¹' {x} := by
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact (hx k hk_range).symm
    rw [smul_apply, Measure.dirac_apply' _ .of_discrete,
      Set.indicator_of_notMem hne, smul_zero]
  rw [hzero, ENNReal.toReal_zero]

end MeanQuantizedLaw

/-! ### Scalar-average fusion center detector and mean MAPDEP -/

section MeanDetector

/-- Lifting a scalar-average detector $\bar{\delta} : \mathbb{R} \leadsto \mathrm{Fin}\ 2$ to a
full-vector detector $\mathbf{u} \mapsto \bar{\delta}(\bar{u})$ on
$\mathrm{Fin}\ K \to \mathrm{Fin}\ 2$. -/
noncomputable def liftMeanDetector (K : ℕ) (δ_bar : Kernel ℝ (Fin 2)) :
    Kernel (Fin K → Fin 2) (Fin 2) :=
  δ_bar.comap (meanQuantized K) (measurable_of_finite (meanQuantized K))

theorem liftMeanDetector_def (K : ℕ) (δ_bar : Kernel ℝ (Fin 2)) :
    liftMeanDetector K δ_bar =
      δ_bar.comap (meanQuantized K) (measurable_of_finite (meanQuantized K)) := rfl

@[simp, grind =]
theorem liftMeanDetector_apply (K : ℕ) (δ_bar : Kernel ℝ (Fin 2)) (u : Fin K → Fin 2) :
    liftMeanDetector K δ_bar u = δ_bar (meanQuantized K u) := rfl

instance instIsMarkovKernelLiftMeanDetector (K : ℕ) (δ_bar : Kernel ℝ (Fin 2))
    [IsMarkovKernel δ_bar] : IsMarkovKernel (liftMeanDetector K δ_bar) := by
  rw [liftMeanDetector_def]
  infer_instance

/-- Detection error probability of a scalar-average fusion-center detector
$\bar{\delta} : \mathbb{R} \leadsto \mathrm{Fin}\ 2$ evaluated over the grid points
$\{k / K : 0 \le k \le K\}$. -/
noncomputable def meanDetectionErrorProb (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    (P_bar : Fin 2 → Measure ℝ) (δ_bar : Kernel ℝ (Fin 2)) : ℝ :=
  priorProb π 0 * (∑ k ∈ Finset.range (K + 1),
    (δ_bar (meanGridPoint K k)).real {1} * (P_bar 0).real {meanGridPoint K k}) +
  priorProb π 1 * (∑ k ∈ Finset.range (K + 1),
    (δ_bar (meanGridPoint K k)).real {0} * (P_bar 1).real {meanGridPoint K k})

theorem meanDetectionErrorProb_def (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    (P_bar : Fin 2 → Measure ℝ) (δ_bar : Kernel ℝ (Fin 2)) :
    meanDetectionErrorProb π K P_bar δ_bar =
      priorProb π 0 * (∑ k ∈ Finset.range (K + 1),
        (δ_bar (meanGridPoint K k)).real {1} * (P_bar 0).real {meanGridPoint K k}) +
      priorProb π 1 * (∑ k ∈ Finset.range (K + 1),
        (δ_bar (meanGridPoint K k)).real {0} * (P_bar 1).real {meanGridPoint K k}) := rfl

private lemma comp_real_singleton_of_supported_grid (K : ℕ) (μ : Measure ℝ)
    [IsFiniteMeasure μ]
    (hsupp : μ (((Finset.range (K + 1)).image (meanGridPoint K) : Finset ℝ) : Set ℝ)ᶜ = 0)
    (δ_bar : Kernel ℝ (Fin 2)) [IsMarkovKernel δ_bar] (m : Fin 2) :
    (δ_bar ∘ₘ μ).real {m} =
      ∑ k ∈ Finset.range (K + 1),
        (δ_bar (meanGridPoint K k)).real {m} * μ.real {meanGridPoint K k} := by
  let S : Finset ℝ := (Finset.range (K + 1)).image (meanGridPoint K)
  have hS_meas : MeasurableSet (S : Set ℝ) := S.measurableSet
  rw [measureReal_def, Measure.bind_apply (MeasurableSet.singleton m) δ_bar.aemeasurable,
    ← lintegral_add_compl (fun x ↦ δ_bar x {m}) hS_meas]
  have hcompl : (∫⁻ x in (S : Set ℝ)ᶜ, δ_bar x {m} ∂μ) = 0 := by
    have hrestrict : μ.restrict (S : Set ℝ)ᶜ = 0 := Measure.restrict_eq_zero.mpr hsupp
    rw [hrestrict, lintegral_zero_measure]
  rw [hcompl, add_zero]
  have hdisj : Set.PairwiseDisjoint (S : Set ℝ) (fun x ↦ ({x} : Set ℝ)) :=
    fun x₁ _ x₂ _ hne ↦ Set.disjoint_singleton.mpr hne
  have hunion : (⋃ x ∈ S, ({x} : Set ℝ)) = (S : Set ℝ) := by
    ext x
    simp
  rw [← hunion, lintegral_biUnion_finset hdisj (fun x _ ↦ MeasurableSet.singleton x)]
  have hsing : ∀ x ∈ S, (∫⁻ y in ({x} : Set ℝ), δ_bar y {m} ∂μ) =
      δ_bar x {m} * μ {x} := by
    intro x _
    rw [lintegral_singleton]
  rw [Finset.sum_congr rfl hsing, ENNReal.toReal_sum (fun x _ ↦
    ENNReal.mul_ne_top (measure_ne_top (δ_bar x) {m}) (measure_ne_top μ {x}))]
  have hmul : (∑ x ∈ S, (δ_bar x {m} * μ {x}).toReal) =
      ∑ x ∈ S, (δ_bar x).real {m} * μ.real {x} := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ENNReal.toReal_mul, measureReal_def, measureReal_def]
  rw [hmul, Finset.sum_image (fun k₁ hk₁ k₂ hk₂ h ↦ meanGridPoint_injOn_range K hk₁ hk₂ h)]

/-- Equivalence between the finite-grid sum `meanDetectionErrorProb` and the kernel-composition
error probability when `P_bar` is supported on the grid $\{k / K : 0 \le k \le K\}$. -/
theorem meanDetectionErrorProb_eq_comp (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    (P_bar : Fin 2 → Measure ℝ) [∀ n, IsFiniteMeasure (P_bar n)]
    (hsupp : ∀ n,
      P_bar n (((Finset.range (K + 1)).image (meanGridPoint K) : Finset ℝ) : Set ℝ)ᶜ = 0)
    (δ_bar : Kernel ℝ (Fin 2)) [IsMarkovKernel δ_bar] :
    meanDetectionErrorProb π K P_bar δ_bar =
      priorProb π 0 * (δ_bar ∘ₘ P_bar 0).real {1} +
        priorProb π 1 * (δ_bar ∘ₘ P_bar 1).real {0} := by
  rw [meanDetectionErrorProb_def,
    comp_real_singleton_of_supported_grid K (P_bar 0) (hsupp 0) δ_bar 1,
    comp_real_singleton_of_supported_grid K (P_bar 1) (hsupp 1) δ_bar 0]

/-- The empirical average law `meanQuantizedLaw` is supported on the finite grid
$\{k / K : 0 \le k \le K\}$. -/
theorem meanQuantizedLaw_compl_grid_eq_zero {Ω : Type*} [MeasurableSpace Ω] (K : ℕ)
    (obsLaw : Fin 2 → ProbabilityMeasure Ω) (κ : Kernel Ω (Fin 2))
    (n : Fin 2) :
    meanQuantizedLaw K obsLaw κ n
      (((Finset.range (K + 1)).image (meanGridPoint K) : Finset ℝ) : Set ℝ)ᶜ = 0 := by
  let S : Finset ℝ := (Finset.range (K + 1)).image (meanGridPoint K)
  rw [meanQuantizedLaw_def, Measure.map_apply (measurable_of_finite _) S.measurableSet.compl]
  have hpre : meanQuantized K ⁻¹' (S : Set ℝ)ᶜ = ∅ := by
    ext u
    simp only [Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe, Set.mem_empty_iff_false,
      iff_false, not_not]
    refine Finset.mem_image.mpr ⟨hammingWeight K u,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingWeight_le K u)),
      (meanQuantized_eq_meanGridPoint K u).symm⟩
  rw [hpre, measure_empty]

/-- Kernel-composition form of `meanDetectionErrorProb` specialized to `meanQuantizedLaw`. -/
theorem meanDetectionErrorProb_meanQuantizedLaw_eq_comp {Ω : Type*} [MeasurableSpace Ω]
    (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    (obsLaw : Fin 2 → ProbabilityMeasure Ω) (κ : Kernel Ω (Fin 2)) [IsMarkovKernel κ]
    (δ_bar : Kernel ℝ (Fin 2)) [IsMarkovKernel δ_bar] :
    meanDetectionErrorProb π K (meanQuantizedLaw K obsLaw κ) δ_bar =
      priorProb π 0 * (δ_bar ∘ₘ meanQuantizedLaw K obsLaw κ 0).real {1} +
        priorProb π 1 * (δ_bar ∘ₘ meanQuantizedLaw K obsLaw κ 1).real {0} :=
  meanDetectionErrorProb_eq_comp π K (meanQuantizedLaw K obsLaw κ)
    (meanQuantizedLaw_compl_grid_eq_zero K obsLaw κ) δ_bar

/-- Lifting any scalar-average detector $\bar{\delta}$ to $\mathbf{u} \mapsto \bar{\delta}(\bar{u})$
preserves the exact detection error probability. -/
theorem detectionErrorProb_liftMeanDetector {Ω : Type*} [MeasurableSpace Ω]
    (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    (obsLaw : Fin 2 → ProbabilityMeasure Ω) (κ : Kernel Ω (Fin 2)) [IsMarkovKernel κ]
    (δ_bar : Kernel ℝ (Fin 2)) [IsMarkovKernel δ_bar] :
    detectionErrorProb π (jointQuantizedLaw obsLaw (fun _ : Fin K ↦ κ))
      (liftMeanDetector K δ_bar) =
      meanDetectionErrorProb π K (meanQuantizedLaw K obsLaw κ) δ_bar := by
  have hcomp : ∀ n : Fin 2,
      liftMeanDetector K δ_bar ∘ₘ jointQuantizedLaw obsLaw (fun _ : Fin K ↦ κ) n =
        δ_bar ∘ₘ meanQuantizedLaw K obsLaw κ n := by
    intro n
    ext s hs
    rw [liftMeanDetector_def, meanQuantizedLaw_def,
      Measure.bind_apply hs (δ_bar.comap (meanQuantized K) _).aemeasurable,
      Measure.bind_apply hs δ_bar.aemeasurable,
      lintegral_map (δ_bar.measurable_coe hs) (measurable_of_finite (meanQuantized K))]
    rfl
  rw [detectionErrorProb_eq_comp, meanDetectionErrorProb_meanQuantizedLaw_eq_comp,
    hcomp 0, hcomp 1]

/-- Scalar-average MAP decision rule $\hat{H}_{\mathrm{MAP}}(\bar{u})$: selects `0` ($H_0$) if
$\pi_0 p(\bar{u} \mid H_0) > \pi_1 p(\bar{u} \mid H_1)$, and `1` ($H_1$) otherwise. -/
noncomputable def meanMapDecisionRule (π : ProbabilityMeasure (Fin 2))
    (P_bar : Fin 2 → Measure ℝ) (u : ℝ) : Fin 2 :=
  @ite (Fin 2) (priorProb π 1 * (P_bar 1).real {u} < priorProb π 0 * (P_bar 0).real {u})
    (Classical.propDecidable _) 0 1

theorem meanMapDecisionRule_def (π : ProbabilityMeasure (Fin 2))
    (P_bar : Fin 2 → Measure ℝ) (u : ℝ) :
    meanMapDecisionRule π P_bar u =
      @ite (Fin 2) (priorProb π 1 * (P_bar 1).real {u} < priorProb π 0 * (P_bar 0).real {u})
        (Classical.propDecidable _) 0 1 := rfl

@[simp, grind =]
theorem meanMapDecisionRule_eq_zero_iff (π : ProbabilityMeasure (Fin 2))
    (P_bar : Fin 2 → Measure ℝ) (u : ℝ) :
    meanMapDecisionRule π P_bar u = 0 ↔
      priorProb π 1 * (P_bar 1).real {u} < priorProb π 0 * (P_bar 0).real {u} := by
  rw [meanMapDecisionRule_def]
  split_ifs with h
  · simp [h]
  · simp [h]

@[simp, grind =]
theorem meanMapDecisionRule_eq_one_iff (π : ProbabilityMeasure (Fin 2))
    (P_bar : Fin 2 → Measure ℝ) (u : ℝ) :
    meanMapDecisionRule π P_bar u = 1 ↔
      priorProb π 0 * (P_bar 0).real {u} ≤ priorProb π 1 * (P_bar 1).real {u} := by
  rw [meanMapDecisionRule_def]
  split_ifs with h
  · simp [not_le.mpr h]
  · simp [not_lt.mp h]

/-- Posterior comparison equivalence for `meanMapDecisionRule`: when the marginal probability
$\pi_0 p(\bar{u} \mid H_0) + \pi_1 p(\bar{u} \mid H_1)$ is positive,
$\hat{H}_{\mathrm{MAP}}(\bar{u}) = H_0 \iff p(H_1 \mid \bar{u}) < p(H_0 \mid \bar{u})$. -/
theorem meanMapDecisionRule_eq_zero_iff_posterior (π : ProbabilityMeasure (Fin 2))
    (P_bar : Fin 2 → Measure ℝ) (u : ℝ)
    (hpos : 0 < priorProb π 0 * (P_bar 0).real {u} + priorProb π 1 * (P_bar 1).real {u}) :
    meanMapDecisionRule π P_bar u = 0 ↔
      (priorProb π 1 * (P_bar 1).real {u}) /
          (priorProb π 0 * (P_bar 0).real {u} + priorProb π 1 * (P_bar 1).real {u}) <
        (priorProb π 0 * (P_bar 0).real {u}) /
          (priorProb π 0 * (P_bar 0).real {u} + priorProb π 1 * (P_bar 1).real {u}) := by
  rw [meanMapDecisionRule_eq_zero_iff, div_lt_div_iff_of_pos_right hpos]

/-- For any finite measure $\mu$ on $\mathbb{R}$, the singleton mass function $u \mapsto \mu(\{u\})$
is measurable because $\mu$ has at most countably many atoms. -/
theorem measurable_measureReal_singleton (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable (fun u : ℝ ↦ μ.real {u}) := by
  let S : Set ℝ := {t : ℝ | 0 < μ {a : ℝ | a = t}}
  have hS : S.Countable := Measure.countable_meas_level_set_pos (measurable_id : Measurable id)
  have hzero_of_notMem : ∀ u, u ∉ S → μ.real {u} = 0 := by
    intro u huS
    have hle : μ {a : ℝ | a = u} ≤ 0 := not_lt.mp huS
    have heq : ({a : ℝ | a = u} : Set ℝ) = {u} := by ext a; simp
    have hμ0 : μ {u} = 0 := le_antisymm (heq ▸ hle) bot_le
    simp [measureReal_def, hμ0]
  intro B _
  by_cases h0 : (0 : ℝ) ∈ B
  · rw [← MeasurableSet.compl_iff]
    refine (hS.mono fun u hu ↦ ?_).measurableSet
    by_contra huS
    exact hu (by simpa [Set.mem_preimage, hzero_of_notMem u huS] using h0)
  · refine (hS.mono fun u hu ↦ ?_).measurableSet
    by_contra huS
    exact h0 (by simpa [Set.mem_preimage, hzero_of_notMem u huS] using hu)

theorem measurable_meanMapDecisionRule (π : ProbabilityMeasure (Fin 2))
    (P_bar : Fin 2 → Measure ℝ) [∀ n, IsFiniteMeasure (P_bar n)] :
    Measurable (meanMapDecisionRule π P_bar) := by
  have hm0 : Measurable fun u : ℝ ↦ priorProb π 0 * (P_bar 0).real {u} :=
    (measurable_measureReal_singleton (P_bar 0)).const_mul _
  have hm1 : Measurable fun u : ℝ ↦ priorProb π 1 * (P_bar 1).real {u} :=
    (measurable_measureReal_singleton (P_bar 1)).const_mul _
  have hset : MeasurableSet
      {u : ℝ | priorProb π 1 * (P_bar 1).real {u} < priorProb π 0 * (P_bar 0).real {u}} :=
    measurableSet_lt hm1 hm0
  exact Measurable.ite hset measurable_const measurable_const

/-- Markov kernel representation of the scalar-average MAP detector
$\hat{H}_{\mathrm{MAP}}(\bar{u})$. -/
noncomputable def meanMapDetectorKernel (π : ProbabilityMeasure (Fin 2))
    (P_bar : Fin 2 → Measure ℝ) [∀ n, IsFiniteMeasure (P_bar n)] : Kernel ℝ (Fin 2) :=
  Kernel.deterministic (meanMapDecisionRule π P_bar)
    (measurable_meanMapDecisionRule π P_bar)

theorem meanMapDetectorKernel_def (π : ProbabilityMeasure (Fin 2))
    (P_bar : Fin 2 → Measure ℝ) [∀ n, IsFiniteMeasure (P_bar n)] :
    meanMapDetectorKernel π P_bar =
      Kernel.deterministic (meanMapDecisionRule π P_bar)
        (measurable_meanMapDecisionRule π P_bar) := rfl

instance instIsMarkovKernelMeanMapDetectorKernel (π : ProbabilityMeasure (Fin 2))
    (P_bar : Fin 2 → Measure ℝ) [∀ n, IsFiniteMeasure (P_bar n)] :
    IsMarkovKernel (meanMapDetectorKernel π P_bar) := by
  rw [meanMapDetectorKernel_def]
  infer_instance

@[simp, grind =]
theorem meanMapDetectorKernel_real_singleton (π : ProbabilityMeasure (Fin 2))
    (P_bar : Fin 2 → Measure ℝ) [∀ n, IsFiniteMeasure (P_bar n)] (u : ℝ) (m : Fin 2) :
    (meanMapDetectorKernel π P_bar u).real {m} =
      if meanMapDecisionRule π P_bar u = m then 1 else 0 := by
  rw [meanMapDetectorKernel_def, Kernel.deterministic_apply, measureReal_def,
    Measure.dirac_apply' _ (MeasurableSet.singleton m)]
  simp only [Set.indicator_apply, Set.mem_singleton_iff, eq_comm]
  split_ifs <;> simp

/-- Minimum achievable MAP detection error probability using the empirical average $\bar{u}$:
$$P_E(H, \bar{u}) \triangleq \sum_{k=0}^K \min\left\{
  \pi_0 p(\bar{u} = k/K \mid H_0), \pi_1 p(\bar{u} = k/K \mid H_1)\right\}.$$ -/
noncomputable def meanMAPDEP (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    (P_bar : Fin 2 → Measure ℝ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1),
    min (priorProb π 0 * (P_bar 0).real {meanGridPoint K k})
      (priorProb π 1 * (P_bar 1).real {meanGridPoint K k})

theorem meanMAPDEP_def (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    (P_bar : Fin 2 → Measure ℝ) :
    meanMAPDEP π K P_bar =
      ∑ k ∈ Finset.range (K + 1),
        min (priorProb π 0 * (P_bar 0).real {meanGridPoint K k})
          (priorProb π 1 * (P_bar 1).real {meanGridPoint K k}) := rfl

@[simp]
theorem meanMAPDEP_nonneg (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    (P_bar : Fin 2 → Measure ℝ) :
    0 ≤ meanMAPDEP π K P_bar := by
  rw [meanMAPDEP_def]
  exact Finset.sum_nonneg fun _ _ ↦ le_min (mul_nonneg (priorProb_nonneg π 0) measureReal_nonneg)
    (mul_nonneg (priorProb_nonneg π 1) measureReal_nonneg)

end MeanDetector

/-! ### Optimality of mean fusion (Theorem 1) -/

section OptimalityOfMeanFusion

private lemma mean_detector_prob_zero_add_one (δ_bar : Kernel ℝ (Fin 2))
    [IsMarkovKernel δ_bar] (x : ℝ) :
    (δ_bar x).real {0} + (δ_bar x).real {1} = 1 := by
  rw [← Fin.sum_univ_two (fun m ↦ (δ_bar x).real {m}), sum_measureReal_singleton]
  simp

private lemma mean_convex_comb_ge_min {a b q₀ q₁ : ℝ} (hq₀ : 0 ≤ q₀) (hq₁ : 0 ≤ q₁)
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

/-- **Mean-Fusion MAP Lower Bound**: For any (possibly randomized) scalar-average detector
$\bar{\delta} : \mathbb{R} \leadsto \mathrm{Fin}\ 2$, its detection error probability satisfies
$P_E(H, \bar{u}) \le P_e(H, \bar{u}, \bar{\delta})$. -/
theorem meanMAPDEP_le_meanDetectionErrorProb (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    (P_bar : Fin 2 → Measure ℝ) (δ_bar : Kernel ℝ (Fin 2)) [IsMarkovKernel δ_bar] :
    meanMAPDEP π K P_bar ≤ meanDetectionErrorProb π K P_bar δ_bar := by
  rw [meanMAPDEP_def, meanDetectionErrorProb_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hsum : (δ_bar (meanGridPoint K k)).real {0} +
      (δ_bar (meanGridPoint K k)).real {1} = 1 :=
    mean_detector_prob_zero_add_one δ_bar (meanGridPoint K k)
  have hmin := mean_convex_comb_ge_min
    (a := priorProb π 0 * (P_bar 0).real {meanGridPoint K k})
    (b := priorProb π 1 * (P_bar 1).real {meanGridPoint K k})
    (measureReal_nonneg (μ := δ_bar (meanGridPoint K k)) (s := {0}))
    (measureReal_nonneg (μ := δ_bar (meanGridPoint K k)) (s := {1})) hsum
  refine hmin.trans_eq ?_
  ring

/-- **Mean-Fusion MAP Achievability**: The scalar-average MAP detector
$\hat{H}_{\mathrm{MAP}}(\bar{u})$ attains $P_E(H, \bar{u})$. -/
theorem meanDetectionErrorProb_meanMapDetectorKernel (π : ProbabilityMeasure (Fin 2))
    (K : ℕ) (P_bar : Fin 2 → Measure ℝ) [∀ n, IsFiniteMeasure (P_bar n)] :
    meanDetectionErrorProb π K P_bar (meanMapDetectorKernel π P_bar) =
      meanMAPDEP π K P_bar := by
  rw [meanDetectionErrorProb_def, meanMAPDEP_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [meanMapDetectorKernel_real_singleton]
  by_cases h :
      priorProb π 1 * (P_bar 1).real {meanGridPoint K k} <
        priorProb π 0 * (P_bar 0).real {meanGridPoint K k}
  · have h0 : meanMapDecisionRule π P_bar (meanGridPoint K k) = 0 :=
      (meanMapDecisionRule_eq_zero_iff π P_bar (meanGridPoint K k)).2 h
    simp [h0, min_eq_right h.le]
  · have hle :
        priorProb π 0 * (P_bar 0).real {meanGridPoint K k} ≤
          priorProb π 1 * (P_bar 1).real {meanGridPoint K k} := not_lt.1 h
    have h1 : meanMapDecisionRule π P_bar (meanGridPoint K k) = 1 :=
      (meanMapDecisionRule_eq_one_iff π P_bar (meanGridPoint K k)).2 hle
    simp [h1, min_eq_left hle]

/-- **Optimality of Mean Fusion**: When $K \ge 1$ sensors employ an identical binary quantizer
Markov kernel $\kappa$ on conditionally i.i.d. observations, the full-vector MAPDEP, the closed-form
binary MAPDEP, and the scalar-average MAPDEP are all equal:
$$P_E(H, \mathbf{u}) = P_E^{\mathrm{binary}} = P_E(H, \bar{u}).$$ -/
theorem opt_mean_fusion {Ω : Type*} [MeasurableSpace Ω] (π : ProbabilityMeasure (Fin 2))
    (K : ℕ) [NeZero K] (obsLaw : Fin 2 → ProbabilityMeasure Ω) (κ : Kernel Ω (Fin 2))
    [IsMarkovKernel κ] :
    mapDetectionErrorProb π (jointQuantizedLaw obsLaw (fun _ : Fin K ↦ κ)) =
        binaryMAPDEP π K (binaryQuantizedOneProb obsLaw κ) ∧
      binaryMAPDEP π K (binaryQuantizedOneProb obsLaw κ) =
        meanMAPDEP π K (meanQuantizedLaw K obsLaw κ) := by
  refine ⟨mapDetectionErrorProb_identical_binary_eq π K obsLaw κ, ?_⟩
  rw [binaryMAPDEP_def, meanMAPDEP_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [meanQuantizedLaw_real_singleton K obsLaw κ 0 k hk_le,
    meanQuantizedLaw_real_singleton K obsLaw κ 1 k hk_le]
  have hc_nonneg : (0 : ℝ) ≤ Nat.choose K k := Nat.cast_nonneg _
  rw [← mul_assoc (priorProb π 0), mul_left_comm (priorProb π 0) (Nat.choose K k : ℝ),
    ← mul_assoc (priorProb π 1), mul_left_comm (priorProb π 1) (Nat.choose K k : ℝ),
    mul_min_of_nonneg _ _ hc_nonneg]
  simp_rw [mul_assoc]

/-- Lifting the scalar-average MAP detector $\hat{H}_{\mathrm{MAP}}(\bar{u})$ to $\mathbf{u}$
achieves the exact global minimum detection error probability $P_E(H, \mathbf{u})$. -/
theorem detectionErrorProb_liftMeanMapDetector {Ω : Type*} [MeasurableSpace Ω]
    (π : ProbabilityMeasure (Fin 2)) (K : ℕ) [NeZero K]
    (obsLaw : Fin 2 → ProbabilityMeasure Ω) (κ : Kernel Ω (Fin 2)) [IsMarkovKernel κ] :
    detectionErrorProb π (jointQuantizedLaw obsLaw (fun _ : Fin K ↦ κ))
      (liftMeanDetector K (meanMapDetectorKernel π (meanQuantizedLaw K obsLaw κ))) =
      mapDetectionErrorProb π (jointQuantizedLaw obsLaw (fun _ : Fin K ↦ κ)) := by
  rw [detectionErrorProb_liftMeanDetector, meanDetectionErrorProb_meanMapDetectorKernel,
    ← (opt_mean_fusion π K obsLaw κ).2, ← (opt_mean_fusion π K obsLaw κ).1]

/-- **Existence of Globally Optimal Scalar-Average Fusion Detector**: There exists a deterministic
scalar-average detector $\bar{\delta}^* : \mathbb{R} \leadsto \mathrm{Fin}\ 2$ (namely
`meanMapDetectorKernel π (meanQuantizedLaw K obsLaw κ)`) whose lifted detector achieves the global
minimum detection error probability over all full-vector Markov kernel detectors. -/
theorem exists_optimal_mean_detector {Ω : Type*} [MeasurableSpace Ω]
    (π : ProbabilityMeasure (Fin 2)) (K : ℕ) [NeZero K]
    (obsLaw : Fin 2 → ProbabilityMeasure Ω) (κ : Kernel Ω (Fin 2)) [IsMarkovKernel κ] :
    ∃ δ_bar_opt : Kernel ℝ (Fin 2), IsMarkovKernel δ_bar_opt ∧
      meanDetectionErrorProb π K (meanQuantizedLaw K obsLaw κ) δ_bar_opt =
        meanMAPDEP π K (meanQuantizedLaw K obsLaw κ) ∧
      detectionErrorProb π (jointQuantizedLaw obsLaw (fun _ : Fin K ↦ κ))
        (liftMeanDetector K δ_bar_opt) =
        mapDetectionErrorProb π (jointQuantizedLaw obsLaw (fun _ : Fin K ↦ κ)) ∧
      (∀ δ_bar : Kernel ℝ (Fin 2), IsMarkovKernel δ_bar →
        meanDetectionErrorProb π K (meanQuantizedLaw K obsLaw κ) δ_bar_opt ≤
          meanDetectionErrorProb π K (meanQuantizedLaw K obsLaw κ) δ_bar) ∧
      (∀ δ : Kernel (Fin K → Fin 2) (Fin 2), IsMarkovKernel δ →
        detectionErrorProb π (jointQuantizedLaw obsLaw (fun _ : Fin K ↦ κ))
          (liftMeanDetector K δ_bar_opt) ≤
          detectionErrorProb π (jointQuantizedLaw obsLaw (fun _ : Fin K ↦ κ)) δ) := by
  refine ⟨meanMapDetectorKernel π (meanQuantizedLaw K obsLaw κ), inferInstance,
    meanDetectionErrorProb_meanMapDetectorKernel π K (meanQuantizedLaw K obsLaw κ),
    detectionErrorProb_liftMeanMapDetector π K obsLaw κ, fun δ_bar _ ↦ ?_, fun δ _ ↦ ?_⟩
  · rw [meanDetectionErrorProb_meanMapDetectorKernel]
    exact meanMAPDEP_le_meanDetectionErrorProb π K (meanQuantizedLaw K obsLaw κ) δ_bar
  · rw [detectionErrorProb_liftMeanMapDetector]
    exact mapDetectionErrorProb_le_detectionErrorProb π
      (jointQuantizedLaw obsLaw (fun _ : Fin K ↦ κ)) δ

end OptimalityOfMeanFusion

/-! ### Non-vacuity witness -/

section Witness

/-- Non-vacuity witness instantiating scalar-average fusion on $K = 2$ sensors with a non-constant
dithered binary quantizer and Lebesgue-density observation laws, verifying the binomial PMF
formula, $P_E(H, \mathbf{u}) = P_E^{\mathrm{binary}} = P_E(H, \bar{u}) = 1 / 4 \in (0, 1 / 2)$,
and non-constancy of $\hat{H}_{\mathrm{MAP}}(\bar{u})$ across the grid. -/
theorem exists_meanFusion_witness :
    ∃ (π : ProbabilityMeasure (Fin 2)) (obsLaw : Fin 2 → ProbabilityMeasure ℝ)
      (G : ℝ → ℝ) (hG_meas : Measurable G) (hG_mem : ∀ x, G x ∈ Set.Icc (0 : ℝ) 1),
      let κ := ditherQuantizerKernel G hG_meas hG_mem
      let P_bar := meanQuantizedLaw 2 obsLaw κ
      (∃ x y, G x ≠ G y) ∧
      meanMapDecisionRule π P_bar (meanGridPoint 2 0) = 0 ∧
      meanMapDecisionRule π P_bar (meanGridPoint 2 2) = 1 ∧
      (P_bar 0).real {meanGridPoint 2 1} = 3 / 8 ∧
      mapDetectionErrorProb π (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ)) =
        meanMAPDEP π 2 P_bar ∧
      detectionErrorProb π (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ))
        (liftMeanDetector 2 (meanMapDetectorKernel π P_bar)) =
        meanMAPDEP π 2 P_bar ∧
      0 < meanMAPDEP π 2 P_bar ∧
      meanMAPDEP π 2 P_bar < 1 / 2 := by
  let p0nn : Fin 2 → ℝ≥0 := fun _ ↦ 1 / 2
  have hp0 : ∑ n : Fin 2, (p0nn n : ℝ≥0∞) = 1 := by
    rw [Fin.sum_univ_two, ← ENNReal.coe_add]
    norm_num [p0nn]
  let π : ProbabilityMeasure (Fin 2) :=
    ⟨(PMF.ofFintype (fun n ↦ (p0nn n : ℝ≥0∞)) hp0).toMeasure, inferInstance⟩
  let f₀ : ℝ → ℝ := Set.indicator (Set.Ioo (-1 : ℝ) 0) (fun _ ↦ 1)
  let f₁ : ℝ → ℝ := Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1)
  have hf₀_meas : Measurable f₀ := measurable_const.indicator measurableSet_Ioo
  have hf₁_meas : Measurable f₁ := measurable_const.indicator measurableSet_Ioo
  have hf₀_nonneg : ∀ x, 0 ≤ f₀ x := fun x ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hf₁_nonneg : ∀ x, 0 ≤ f₁ x := fun x ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  let μ₀ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f₀ x))
  let μ₁ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x))
  have hμ₀_prob : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have heq : (fun x ↦ ENNReal.ofReal (f₀ x)) =
        Set.indicator (Set.Ioo (-1 : ℝ) 0) (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x
      by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 0 <;> simp [f₀, hx]
    rw [heq, lintegral_indicator measurableSet_Ioo, lintegral_const,
      Measure.restrict_apply_univ, Real.volume_Ioo]
    norm_num
  have hμ₁_prob : IsProbabilityMeasure μ₁ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have heq : (fun x ↦ ENNReal.ofReal (f₁ x)) =
        Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x
      by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1 <;> simp [f₁, hx]
    rw [heq, lintegral_indicator measurableSet_Ioo, lintegral_const,
      Measure.restrict_apply_univ, Real.volume_Ioo]
    norm_num
  let obsLaw : Fin 2 → ProbabilityMeasure ℝ := fun n ↦
    if n = 0 then ⟨μ₀, hμ₀_prob⟩ else ⟨μ₁, hμ₁_prob⟩
  let G : ℝ → ℝ := fun x ↦ if x ≤ 0 then 1 / 4 else 3 / 4
  have hG_meas : Measurable G :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hG_mem : ∀ x, G x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    dsimp only [G]
    split_ifs <;> norm_num
  let κ : Kernel ℝ (Fin 2) := ditherQuantizerKernel G hG_meas hG_mem
  let P_bar : Fin 2 → Measure ℝ := meanQuantizedLaw 2 obsLaw κ
  have hG_nonconst : ∃ x y, G x ≠ G y := ⟨0, 1, by norm_num [G]⟩
  have hπ0 : priorProb π 0 = 1 / 2 := by
    rw [priorProb_def, measureReal_def]
    simp [π, p0nn]
  have hπ1 : priorProb π 1 = 1 / 2 := by
    rw [priorProb_def, measureReal_def]
    simp [π, p0nn]
  have hγ0 : binaryQuantizedOneProb obsLaw κ 0 = 1 / 4 := by
    rw [binaryQuantizedOneProb_ditherQuantizerKernel_withDensity obsLaw G hG_meas hG_mem
      0 f₀ hf₀_meas hf₀_nonneg rfl]
    have heq : (fun x : ℝ ↦ G x * f₀ x) =
        Set.indicator (Set.Ioo (-1 : ℝ) 0) (fun _ ↦ (1 / 4 : ℝ)) := by
      ext x
      by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 0
      · have hle : x ≤ 0 := hx.2.le
        simp [f₀, G, hx, hle]
      · simp [f₀, hx]
    rw [heq, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
      measureReal_def, Real.volume_Ioo]
    norm_num
  have hγ1 : binaryQuantizedOneProb obsLaw κ 1 = 3 / 4 := by
    have hdens₁ : (obsLaw 1 : Measure ℝ) = μ₁ := rfl
    rw [binaryQuantizedOneProb_ditherQuantizerKernel_withDensity obsLaw G hG_meas hG_mem
      1 f₁ hf₁_meas hf₁_nonneg hdens₁]
    have heq : (fun x : ℝ ↦ G x * f₁ x) =
        Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (3 / 4 : ℝ)) := by
      ext x
      by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
      · have hnle : ¬ x ≤ 0 := not_le_of_gt hx.1
        simp [f₁, G, hx, hnle]
      · simp [f₁, hx]
    rw [heq, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
      measureReal_def, Real.volume_Ioo]
    norm_num
  have hp00 : (P_bar 0).real {meanGridPoint 2 0} = 9 / 16 := by
    rw [meanQuantizedLaw_real_singleton 2 obsLaw κ 0 0 (by omega), hγ0]
    norm_num [Nat.choose]
  have hp10 : (P_bar 1).real {meanGridPoint 2 0} = 1 / 16 := by
    rw [meanQuantizedLaw_real_singleton 2 obsLaw κ 1 0 (by omega), hγ1]
    norm_num [Nat.choose]
  have hp01 : (P_bar 0).real {meanGridPoint 2 1} = 3 / 8 := by
    rw [meanQuantizedLaw_real_singleton 2 obsLaw κ 0 1 (by omega), hγ0]
    norm_num [Nat.choose]
  have hp02 : (P_bar 0).real {meanGridPoint 2 2} = 1 / 16 := by
    rw [meanQuantizedLaw_real_singleton 2 obsLaw κ 0 2 (by omega), hγ0]
    norm_num [Nat.choose]
  have hp12 : (P_bar 1).real {meanGridPoint 2 2} = 9 / 16 := by
    rw [meanQuantizedLaw_real_singleton 2 obsLaw κ 1 2 (by omega), hγ1]
    norm_num [Nat.choose]
  have hrule0 : meanMapDecisionRule π P_bar (meanGridPoint 2 0) = 0 := by
    rw [meanMapDecisionRule_eq_zero_iff, hπ0, hπ1, hp00, hp10]
    norm_num
  have hrule2 : meanMapDecisionRule π P_bar (meanGridPoint 2 2) = 1 := by
    rw [meanMapDecisionRule_eq_one_iff, hπ0, hπ1, hp02, hp12]
    norm_num
  have hopt := opt_mean_fusion π 2 obsLaw κ
  have hmap_eq : mapDetectionErrorProb π (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ)) =
      meanMAPDEP π 2 P_bar :=
    hopt.1.trans hopt.2
  have hval : meanMAPDEP π 2 P_bar = 1 / 4 := by
    rw [← hopt.2, binaryMAPDEP_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [hπ0, hπ1, hγ0, hγ1]
    norm_num [Nat.choose]
  have hlift : detectionErrorProb π (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ))
      (liftMeanDetector 2 (meanMapDetectorKernel π P_bar)) =
      meanMAPDEP π 2 P_bar :=
    (detectionErrorProb_liftMeanMapDetector π 2 obsLaw κ).trans hmap_eq
  refine ⟨π, obsLaw, G, hG_meas, hG_mem, hG_nonconst, hrule0, hrule2, hp01,
    hmap_eq, hlift, ?_, ?_⟩
  · rw [hval]; norm_num
  · rw [hval]; norm_num

end Witness

end Papers.arxiv_2404_00309
