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

public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2404_00309.SystemModel
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Binary Quantizer Design and Random Dithered Probabilistic Quantizer

This module formalizes Section III.A, Proposition 1, and the random dithered binary
probabilistic quantizer
(`\label{eq:quantization_func}`, Fig. 2) of Guo et al. (`arXiv:2404.00309v1`).

## Main declarations

* `Papers.arxiv_2404_00309.binaryQuantizedOneProb`: conditional probability
  $\gamma(H_n) = p(u = 1 \mid H_n)$ of quantizing an observation to `1` under hypothesis $H_n$.
* `Papers.arxiv_2404_00309.hammingWeight`,
  `Papers.arxiv_2404_00309.card_hammingWeight_eq_choose`: Hamming weight of a binary sensor
  report vector $\mathbf{u} \in \{0, 1\}^K$ and cardinality $\binom{K}{k}$ of each weight fiber.
* `Papers.arxiv_2404_00309.jointBinaryQuantizedProb_eq`: conditional binomial-product
  distribution $p(\mathbf{u} \mid H_n) = \gamma(H_n)^k (1 - \gamma(H_n))^{K - k}$ for identical
  binary sensor quantizers.
* `Papers.arxiv_2404_00309.binaryMAPDEP`,
  `Papers.arxiv_2404_00309.mapDetectionErrorProb_identical_binary_eq`: closed-form binary MAP
  detection error probability $P_E^{\mathrm{binary}}$ (Proposition 1).
* `Papers.arxiv_2404_00309.ditherSign`, `Papers.arxiv_2404_00309.ditherQuantize`,
  `Papers.arxiv_2404_00309.prob_ditherQuantize_eq_one`,
  `Papers.arxiv_2404_00309.prob_ditherQuantize_eq_zero`,
  `Papers.arxiv_2404_00309.prob_ditherQuantize_uniformMeasure_one`,
  `Papers.arxiv_2404_00309.prob_ditherQuantize_uniformMeasure_zero`,
  `Papers.arxiv_2404_00309.prob_realSign_dither_uniformMeasure_one`,
  `Papers.arxiv_2404_00309.prob_realSign_dither_uniformMeasure_zero`: random dithered binary
  quantization $Q(p) = (1 + \mathrm{sgn}(p - z)) / 2$ under uniform dither $z \sim U(0, 1)$.
* `Papers.arxiv_2404_00309.ditherQuantizerKernel`,
  `Papers.arxiv_2404_00309.ditherQuantizerKernel_eq_map_uniform`,
  `Papers.arxiv_2404_00309.ditherQuantizerKernel_eq_map_uniformMeasure`,
  `Papers.arxiv_2404_00309.binaryQuantizedOneProb_ditherQuantizerKernel_withDensity`: Markov
  kernel representation of the dithered binary probabilistic quantizer with controller
  $G : \Omega \to [0, 1]$ and its expected conditional `1`-probability.
* `Papers.arxiv_2404_00309.exists_binaryQuantizer_witness`: non-vacuity witness instantiating
  the dithered binary quantizer on a non-constant controller with Lebesgue-density observations.

## Source correspondence

* `\label{subsec:binary_quantizer}`, `\label{eq: gamma(H) 1}`: `binaryQuantizedOneProb`,
  `binaryQuantizedZeroProb_eq_one_sub`, `binaryQuantizedOneProb_eq_integral`.
* `\label{append:proof_MAPDEP_binary_quantize}`, `\label{eq:bernoulli_distribution}`:
  `hammingWeight`, `card_hammingWeight_eq_choose`, `jointBinaryQuantizedProb_eq`.
* `\label{prop:MAPDEP_binary_quantize}`, `\label{eq:MAPDEP_Binary_Quantization}`:
  `binaryMAPDEP`, `mapDetectionErrorProb_identical_binary_eq`.
* `\label{eq:quantization_func}`, Fig. 2: `ditherSign`, `ditherQuantize`,
  `ditherQuantize_ae_eq_realSign`, `ditherQuantize_ae_eq_realSign_uniform`,
  `prob_ditherQuantize_eq_one`, `prob_ditherQuantize_eq_zero`,
  `prob_ditherQuantize_uniformMeasure_one`, `prob_ditherQuantize_uniformMeasure_zero`,
  `prob_realSign_dither_uniformMeasure_one`, `prob_realSign_dither_uniformMeasure_zero`,
  `ditherQuantizerKernel`, `ditherQuantizerKernel_eq_map_uniform`,
  `ditherQuantizerKernel_eq_map_uniformMeasure`.
* `\label{eq:loss_func_quantizer}`: `binaryQuantizedOneProb_ditherQuantizerKernel`,
  `binaryQuantizedOneProb_ditherQuantizerKernel_withDensity`.

## Formalization notes

* In `arXiv:2404.00309v1`, eq. `\label{eq:MAPDEP_Binary_Quantization}` (and the repeated
  display in `\label{eq:loss_func_quantizer}`, and
  `\label{append:proof_mean_fusion}`) prints a stray `p` before `(1 - \gamma(H_1))^{K-k}` in
  the second argument of `\min`; compare `\label{eq:bernoulli_distribution}` and
  `\label{eq: bernoulli_binomial_distribution}`, which give the intended factor
  `(1 - \gamma(H_1))^{K-k}`.
* In `arXiv:2404.00309v1`, the inline display following `\label{eq:loss_func_quantizer}` omits
  the integrand `G_\Phi(x)` in `\int_x f_{X|H}(x|H_n)\,dx` for
  `\gamma_\Phi(H_n) = \mathbb{E}_X[G_\Phi(X) \mid H_n]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2404_00309

/-! ### Binary quantization and MAPDEP formula (Proposition 1) -/

section BinaryQuantization

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Conditional probability $\gamma(H_n) = p(u = 1 \mid H_n)$ that a binary sensor quantizer
outputs `1` given hypothesis $H_n$. -/
noncomputable def binaryQuantizedOneProb (obsLaw : Fin 2 → ProbabilityMeasure Ω)
    (κ : Kernel Ω (Fin 2)) (n : Fin 2) : ℝ :=
  (sensorQuantizedLaw obsLaw κ n).real {1}

theorem binaryQuantizedOneProb_def (obsLaw : Fin 2 → ProbabilityMeasure Ω)
    (κ : Kernel Ω (Fin 2)) (n : Fin 2) :
    binaryQuantizedOneProb obsLaw κ n = (sensorQuantizedLaw obsLaw κ n).real {1} := rfl

@[simp]
theorem binaryQuantizedOneProb_nonneg (obsLaw : Fin 2 → ProbabilityMeasure Ω)
    (κ : Kernel Ω (Fin 2)) (n : Fin 2) :
    0 ≤ binaryQuantizedOneProb obsLaw κ n :=
  measureReal_nonneg

@[simp]
theorem binaryQuantizedOneProb_le_one (obsLaw : Fin 2 → ProbabilityMeasure Ω)
    (κ : Kernel Ω (Fin 2)) [IsMarkovKernel κ] (n : Fin 2) :
    binaryQuantizedOneProb obsLaw κ n ≤ 1 := by
  rw [binaryQuantizedOneProb_def]
  exact measureReal_le_one

theorem binaryQuantizedOneProb_mem_Icc (obsLaw : Fin 2 → ProbabilityMeasure Ω)
    (κ : Kernel Ω (Fin 2)) [IsMarkovKernel κ] (n : Fin 2) :
    binaryQuantizedOneProb obsLaw κ n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨binaryQuantizedOneProb_nonneg obsLaw κ n, binaryQuantizedOneProb_le_one obsLaw κ n⟩

/-- Conditional probability $p(u = 0 \mid H_n) = 1 - \gamma(H_n)$ of outputting `0` given
hypothesis $H_n$. -/
theorem binaryQuantizedZeroProb_eq_one_sub (obsLaw : Fin 2 → ProbabilityMeasure Ω)
    (κ : Kernel Ω (Fin 2)) [IsMarkovKernel κ] (n : Fin 2) :
    (sensorQuantizedLaw obsLaw κ n).real {0} = 1 - binaryQuantizedOneProb obsLaw κ n := by
  rw [binaryQuantizedOneProb_def]
  have hsum : (sensorQuantizedLaw obsLaw κ n).real {0} +
      (sensorQuantizedLaw obsLaw κ n).real {1} = 1 := by
    rw [← Fin.sum_univ_two (fun m ↦ (sensorQuantizedLaw obsLaw κ n).real {m}),
      sum_measureReal_singleton]
    simp
  linarith

/-- Integral expression $\gamma(H_n) = \mathbb{E}_X[\kappa(1 \mid X) \mid H_n]$ for the
conditional probability of quantized output `1`. -/
theorem binaryQuantizedOneProb_eq_integral (obsLaw : Fin 2 → ProbabilityMeasure Ω)
    (κ : Kernel Ω (Fin 2)) [IsMarkovKernel κ] (n : Fin 2) :
    binaryQuantizedOneProb obsLaw κ n =
      ∫ x, (κ x).real {1} ∂(obsLaw n : Measure Ω) := by
  rw [binaryQuantizedOneProb_def]
  exact sensorQuantizedProb_eq_integral obsLaw κ n 1

/-- Hamming weight $\sum_{k=1}^K \mathbf{1}_{\{u_k = 1\}}$ of a binary sensor output vector
$\mathbf{u} \in (\mathrm{Fin}\ K \to \mathrm{Fin}\ 2)$. -/
def hammingWeight (K : ℕ) (u : Fin K → Fin 2) : ℕ :=
  (Finset.univ.filter (fun k ↦ u k = 1)).card

theorem hammingWeight_def (K : ℕ) (u : Fin K → Fin 2) :
    hammingWeight K u = (Finset.univ.filter (fun k ↦ u k = 1)).card := rfl

theorem hammingWeight_le (K : ℕ) (u : Fin K → Fin 2) : hammingWeight K u ≤ K := by
  rw [hammingWeight_def]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Number of binary vectors $\mathbf{u} \in \{0, 1\}^K$ of Hamming weight $k$ equals
$\binom{K}{k}$. -/
theorem card_hammingWeight_eq_choose (K k : ℕ) :
    (Finset.univ.filter (fun u : Fin K → Fin 2 ↦ hammingWeight K u = k)).card =
      Nat.choose K k := by
  have hcard :
      (Finset.univ.filter (fun u : Fin K → Fin 2 ↦ hammingWeight K u = k)).card =
        (Finset.powersetCard k (Finset.univ : Finset (Fin K))).card := by
    refine Finset.card_bij
      (fun u _ ↦ Finset.univ.filter (fun j : Fin K ↦ u j = 1)) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter] at hu
      rw [Finset.mem_powersetCard, ← hammingWeight_def]
      exact ⟨Finset.subset_univ _, hu.2⟩
    · intro u₁ _ u₂ _ h
      ext j
      have hj : j ∈ Finset.univ.filter (fun i : Fin K ↦ u₁ i = 1) ↔
          j ∈ Finset.univ.filter (fun i : Fin K ↦ u₂ i = 1) := by
        rw [h]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      omega
    · intro A hA
      rw [Finset.mem_powersetCard] at hA
      refine ⟨fun j ↦ if j ∈ A then 1 else 0, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hammingWeight_def]
        have hfilt :
            Finset.univ.filter (fun j : Fin K ↦ (if j ∈ A then (1 : Fin 2) else 0) = 1) = A := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hj
          · simp [hj]
          · simp [hj]
        rw [hfilt, hA.2]
      · ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hj
        · simp [hj]
        · simp [hj]
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Conditional probability $p(\mathbf{u} \mid H_n) = \gamma(H_n)^k (1 - \gamma(H_n))^{K - k}$ of
a binary vector $\mathbf{u}$ of Hamming weight $k$ under identical binary sensor quantizers. -/
theorem jointBinaryQuantizedProb_eq {K : ℕ} (obsLaw : Fin 2 → ProbabilityMeasure Ω)
    (κ : Kernel Ω (Fin 2)) [IsMarkovKernel κ] (n : Fin 2)
    (u : Fin K → Fin 2) {k : ℕ} (hk : hammingWeight K u = k) :
    (jointQuantizedLaw obsLaw (fun _ ↦ κ) n).real {u} =
      binaryQuantizedOneProb obsLaw κ n ^ k *
        (1 - binaryQuantizedOneProb obsLaw κ n) ^ (K - k) := by
  rw [jointQuantizedProb_eq_prod]
  let S₁ : Finset (Fin K) := Finset.univ.filter (fun j ↦ u j = 1)
  let S₀ : Finset (Fin K) := Finset.univ.filter (fun j ↦ ¬ u j = 1)
  have hsplit : (∏ j : Fin K, (sensorQuantizedLaw obsLaw κ n).real {u j}) =
      (∏ j ∈ S₁, (sensorQuantizedLaw obsLaw κ n).real {u j}) *
        (∏ j ∈ S₀, (sensorQuantizedLaw obsLaw κ n).real {u j}) :=
    (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j ↦ u j = 1)
      (fun j ↦ (sensorQuantizedLaw obsLaw κ n).real {u j})).symm
  have hS₁_card : S₁.card = k := by
    simpa [S₁, hammingWeight_def] using hk
  have hS₀_card : S₀.card = K - k := by
    have hadd : S₁.card + S₀.card = (Finset.univ : Finset (Fin K)).card :=
      Finset.card_filter_add_card_filter_not (fun j : Fin K ↦ u j = 1)
    have huniv : (Finset.univ : Finset (Fin K)).card = K := by simp
    omega
  have hprod₁ : (∏ j ∈ S₁, (sensorQuantizedLaw obsLaw κ n).real {u j}) =
      binaryQuantizedOneProb obsLaw κ n ^ k := by
    have hcongr : (∏ j ∈ S₁, (sensorQuantizedLaw obsLaw κ n).real {u j}) =
        ∏ _j ∈ S₁, binaryQuantizedOneProb obsLaw κ n := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have huj : u j = 1 := (Finset.mem_filter.mp hj).2
      rw [huj, binaryQuantizedOneProb_def]
    rw [hcongr, Finset.prod_const, hS₁_card]
  have hprod₀ : (∏ j ∈ S₀, (sensorQuantizedLaw obsLaw κ n).real {u j}) =
      (1 - binaryQuantizedOneProb obsLaw κ n) ^ (K - k) := by
    have hcongr : (∏ j ∈ S₀, (sensorQuantizedLaw obsLaw κ n).real {u j}) =
        ∏ _j ∈ S₀, (1 - binaryQuantizedOneProb obsLaw κ n) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : u j ≠ 1 := (Finset.mem_filter.mp hj).2
      have huj : u j = 0 := by omega
      rw [huj, binaryQuantizedZeroProb_eq_one_sub]
    rw [hcongr, Finset.prod_const, hS₀_card]
  rw [hsplit, hprod₁, hprod₀]

/-- Closed-form binary MAP detection error probability (MAPDEP) for $K$ conditionally i.i.d.
sensors with conditional `1`-probabilities $\gamma(H_0), \gamma(H_1)$:
$$P_E^{\mathrm{binary}} = \sum_{k=0}^K \binom{K}{k} \min\left\{
  \pi_0 \gamma(H_0)^k (1 - \gamma(H_0))^{K - k},
  \pi_1 \gamma(H_1)^k (1 - \gamma(H_1))^{K - k}\right\}.$$ -/
noncomputable def binaryMAPDEP (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    (γ : Fin 2 → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1),
    (Nat.choose K k : ℝ) *
      min (priorProb π 0 * γ 0 ^ k * (1 - γ 0) ^ (K - k))
        (priorProb π 1 * γ 1 ^ k * (1 - γ 1) ^ (K - k))

theorem binaryMAPDEP_def (π : ProbabilityMeasure (Fin 2)) (K : ℕ) (γ : Fin 2 → ℝ) :
    binaryMAPDEP π K γ =
      ∑ k ∈ Finset.range (K + 1),
        (Nat.choose K k : ℝ) *
          min (priorProb π 0 * γ 0 ^ k * (1 - γ 0) ^ (K - k))
            (priorProb π 1 * γ 1 ^ k * (1 - γ 1) ^ (K - k)) := rfl

/-- Closed-form MAPDEP formula for identical binary sensor quantizers across $K$ conditionally
i.i.d. sensors: $P_E(H, \mathbf{u}) = P_E^{\mathrm{binary}}$. -/
theorem mapDetectionErrorProb_identical_binary_eq (π : ProbabilityMeasure (Fin 2)) (K : ℕ)
    (obsLaw : Fin 2 → ProbabilityMeasure Ω) (κ : Kernel Ω (Fin 2)) [IsMarkovKernel κ] :
    mapDetectionErrorProb π (jointQuantizedLaw obsLaw (fun _ : Fin K ↦ κ)) =
      binaryMAPDEP π K (binaryQuantizedOneProb obsLaw κ) := by
  rw [mapDetectionErrorProb_def, binaryMAPDEP_def]
  have hmaps : ∀ u ∈ (Finset.univ : Finset (Fin K → Fin 2)),
      hammingWeight K u ∈ Finset.range (K + 1) := fun u _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingWeight_le K u))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let Uk : Finset (Fin K → Fin 2) := Finset.univ.filter (fun u ↦ hammingWeight K u = k)
  let γ : Fin 2 → ℝ := binaryQuantizedOneProb obsLaw κ
  have hcongr :
      (∑ u ∈ Uk,
        min (priorProb π 0 * (jointQuantizedLaw obsLaw (fun _ ↦ κ) 0).real {u})
          (priorProb π 1 * (jointQuantizedLaw obsLaw (fun _ ↦ κ) 1).real {u})) =
      ∑ _u ∈ Uk,
        min (priorProb π 0 * γ 0 ^ k * (1 - γ 0) ^ (K - k))
          (priorProb π 1 * γ 1 ^ k * (1 - γ 1) ^ (K - k)) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hk : hammingWeight K u = k := (Finset.mem_filter.mp hu).2
    rw [jointBinaryQuantizedProb_eq obsLaw κ 0 u hk,
      jointBinaryQuantizedProb_eq obsLaw κ 1 u hk, mul_assoc, mul_assoc]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_hammingWeight_eq_choose K k]

end BinaryQuantization

/-! ### Random dithered binary probabilistic quantizer -/

section DitheredQuantizer

/-- Binary threshold sign function mapping nonnegative inputs to `1` and negative inputs to
`-1`. -/
noncomputable def ditherSign (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 else -1

theorem ditherSign_def (t : ℝ) : ditherSign t = if 0 ≤ t then 1 else -1 := rfl

/-- Random dithered binary quantization function $Q(p) = \frac{1 + \mathrm{sgn}(p - z)}{2} \in
\{0, 1\}$ for probability control level $p \in [0, 1]$ and dither threshold $z \in \mathbb{R}$. -/
noncomputable def ditherQuantize (p z : ℝ) : ℝ :=
  (1 + ditherSign (p - z)) / 2

theorem ditherQuantize_def (p z : ℝ) :
    ditherQuantize p z = (1 + ditherSign (p - z)) / 2 := rfl

@[simp, grind =]
theorem ditherQuantize_eq_one_iff (p z : ℝ) : ditherQuantize p z = 1 ↔ z ≤ p := by
  rw [ditherQuantize_def, ditherSign_def]
  split_ifs <;> constructor <;> intro <;> linarith

@[simp, grind =]
theorem ditherQuantize_eq_zero_iff (p z : ℝ) : ditherQuantize p z = 0 ↔ p < z := by
  rw [ditherQuantize_def, ditherSign_def]
  split_ifs <;> constructor <;> intro <;> linarith

/-- Every output of `ditherQuantize` lies in $\{0, 1\}$. -/
theorem ditherQuantize_mem_zero_one (p z : ℝ) : ditherQuantize p z ∈ ({0, 1} : Set ℝ) := by
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, ditherQuantize_eq_zero_iff,
    ditherQuantize_eq_one_iff]
  exact lt_or_ge p z

theorem ditherQuantize_eq_ite (p z : ℝ) :
    ditherQuantize p z = if z ≤ p then 1 else 0 := by
  split_ifs with h
  · exact (ditherQuantize_eq_one_iff p z).mpr h
  · exact (ditherQuantize_eq_zero_iff p z).mpr (lt_of_not_ge h)

private lemma uniformMeasure_singleton (a b x : ℝ) :
    TauCeti.Probability.uniformMeasure a b {x} = 0 := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hvol : (volume : Measure ℝ) ({x} ∩ Set.Ioc a b) = 0 :=
    measure_mono_null Set.inter_subset_left Real.volume_singleton
  simp [hvol]

private lemma realSign_dither_ne_subset (p : ℝ) :
    {z : ℝ | ¬ (1 + Real.sign (p - z)) / 2 = ditherQuantize p z} ⊆ {p} := by
  intro z hz
  rw [Set.mem_singleton_iff]
  by_contra hne
  apply hz
  rw [ditherQuantize_def, ditherSign_def]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [Real.sign_of_pos (sub_pos.mpr hlt)]
    split_ifs <;> linarith
  · rw [Real.sign_of_neg (sub_neg.mpr hgt)]
    split_ifs <;> linarith

/-- Almost-everywhere agreement between `Real.sign` and `ditherSign` in the dithered binary
quantizer formula with respect to Lebesgue measure on $\mathbb{R}$. -/
theorem ditherQuantize_ae_eq_realSign (p : ℝ) :
    ∀ᵐ z ∂(volume : Measure ℝ), (1 + Real.sign (p - z)) / 2 = ditherQuantize p z := by
  rw [ae_iff]
  exact measure_mono_null (realSign_dither_ne_subset p) Real.volume_singleton

/-- Almost-everywhere agreement between `Real.sign` and `ditherSign` in the dithered binary
quantizer formula with respect to `TauCeti.Probability.uniformMeasure 0 1`. -/
theorem ditherQuantize_ae_eq_realSign_uniform (p : ℝ) :
    ∀ᵐ z ∂(TauCeti.Probability.uniformMeasure 0 1),
      (1 + Real.sign (p - z)) / 2 = ditherQuantize p z := by
  rw [ae_iff]
  exact measure_mono_null (realSign_dither_ne_subset p) (uniformMeasure_singleton 0 1 p)

private lemma cond_Ioo_zero_one_eq_uniformMeasure :
    ProbabilityTheory.cond (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1) =
      TauCeti.Probability.uniformMeasure 0 1 := by
  refine Measure.ext fun s _ ↦ ?_
  rw [ProbabilityTheory.cond_apply measurableSet_Ioo, TauCeti.Probability.uniformMeasure_apply]
  have hvol : (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1) = 1 := by rw [Real.volume_Ioo]; simp
  rw [hvol, inv_one, one_mul, sub_zero, ENNReal.ofReal_one, inv_one, one_mul, Set.inter_comm]
  refine le_antisymm (measure_mono fun z ⟨hzs, hz0, hz1⟩ ↦ ⟨hzs, hz0, hz1.le⟩) ?_
  calc (volume : Measure ℝ) (s ∩ Set.Ioc 0 1)
      ≤ volume ((s ∩ Set.Ioo 0 1) ∪ ({1} : Set ℝ)) :=
        measure_mono fun z ⟨hzs, hz0, hz1⟩ ↦ by
          rcases eq_or_lt_of_le hz1 with rfl | hlt
          · exact Or.inr rfl
          · exact Or.inl ⟨hzs, hz0, hlt⟩
    _ ≤ volume (s ∩ Set.Ioo 0 1) + volume ({1} : Set ℝ) := measure_union_le _ _
    _ = volume (s ∩ Set.Ioo 0 1) := by rw [Real.volume_singleton, add_zero]

private lemma uniformMeasure_zero_one_Iic {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.Probability.uniformMeasure 0 1 (Set.Iic p) = ENNReal.ofReal p := by
  have hio : TauCeti.Probability.uniformMeasure 0 1 (Set.Iio p) = ENNReal.ofReal p := by
    rw [TauCeti.Probability.uniformMeasure_Iio zero_lt_one hp.2, sub_zero, sub_zero, div_one]
  rw [← hio]
  refine le_antisymm ?_ (measure_mono fun z (hz : z < p) ↦ hz.le)
  calc TauCeti.Probability.uniformMeasure 0 1 (Set.Iic p)
      ≤ TauCeti.Probability.uniformMeasure 0 1 (Set.Iio p ∪ {p}) :=
        measure_mono fun z (hz : z ≤ p) ↦ hz.lt_or_eq
    _ ≤ TauCeti.Probability.uniformMeasure 0 1 (Set.Iio p) +
          TauCeti.Probability.uniformMeasure 0 1 {p} := measure_union_le _ _
    _ = TauCeti.Probability.uniformMeasure 0 1 (Set.Iio p) := by
        rw [uniformMeasure_singleton, add_zero]

private lemma uniformMeasure_zero_one_Ioi {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.Probability.uniformMeasure 0 1 (Set.Ioi p) = ENNReal.ofReal (1 - p) := by
  have hci : TauCeti.Probability.uniformMeasure 0 1 (Set.Ici p) = ENNReal.ofReal (1 - p) := by
    rw [TauCeti.Probability.uniformMeasure_Ici zero_lt_one hp.1, sub_zero, div_one]
  rw [← hci]
  refine le_antisymm (measure_mono fun z (hz : p < z) ↦ hz.le) ?_
  calc TauCeti.Probability.uniformMeasure 0 1 (Set.Ici p)
      ≤ TauCeti.Probability.uniformMeasure 0 1 (Set.Ioi p ∪ {p}) :=
        measure_mono fun z (hz : p ≤ z) ↦ hz.lt_or_eq.imp_right Eq.symm
    _ ≤ TauCeti.Probability.uniformMeasure 0 1 (Set.Ioi p) +
          TauCeti.Probability.uniformMeasure 0 1 {p} := measure_union_le _ _
    _ = TauCeti.Probability.uniformMeasure 0 1 (Set.Ioi p) := by
        rw [uniformMeasure_singleton, add_zero]

/-- Under a standard uniform dither $Z \sim U(0, 1)$ and any probability level $p \in [0, 1]$,
the dithered quantizer outputs `1` with probability $p$. -/
theorem prob_ditherQuantize_eq_one {Ω_Z : Type*} [MeasurableSpace Ω_Z]
    {P_Z : Measure Ω_Z} {Z : Ω_Z → ℝ}
    (hZ : MeasureTheory.pdf.IsUniform Z (Set.Ioo (0 : ℝ) 1) P_Z)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    P_Z.real {z | ditherQuantize p (Z z) = 1} = p := by
  have hset : {z | ditherQuantize p (Z z) = 1} = Z ⁻¹' Set.Iic p := by
    ext z; simp [ditherQuantize_eq_one_iff]
  rw [hset, measureReal_def, hZ.measure_preimage measurableSet_Iic, ENNReal.div_eq_inv_mul,
    ← ProbabilityTheory.cond_apply measurableSet_Ioo, cond_Ioo_zero_one_eq_uniformMeasure,
    uniformMeasure_zero_one_Iic hp, ENNReal.toReal_ofReal hp.1]

/-- Under a standard uniform dither $Z \sim U(0, 1)$ and any probability level $p \in [0, 1]$,
the dithered quantizer outputs `0` with probability $1 - p$. -/
theorem prob_ditherQuantize_eq_zero {Ω_Z : Type*} [MeasurableSpace Ω_Z]
    {P_Z : Measure Ω_Z} {Z : Ω_Z → ℝ}
    (hZ : MeasureTheory.pdf.IsUniform Z (Set.Ioo (0 : ℝ) 1) P_Z)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    P_Z.real {z | ditherQuantize p (Z z) = 0} = 1 - p := by
  have hset : {z | ditherQuantize p (Z z) = 0} = Z ⁻¹' Set.Ioi p := by
    ext z; simp [ditherQuantize_eq_zero_iff]
  rw [hset, measureReal_def, hZ.measure_preimage measurableSet_Ioi, ENNReal.div_eq_inv_mul,
    ← ProbabilityTheory.cond_apply measurableSet_Ioo, cond_Ioo_zero_one_eq_uniformMeasure,
    uniformMeasure_zero_one_Ioi hp, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]

/-- Under `TauCeti.Probability.uniformMeasure 0 1` and $p \in [0, 1]$, `ditherQuantize p z`
equals `1` with probability $p$. -/
theorem prob_ditherQuantize_uniformMeasure_one {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (TauCeti.Probability.uniformMeasure 0 1).real {z : ℝ | ditherQuantize p z = 1} = p := by
  have hset : {z : ℝ | ditherQuantize p z = 1} = Set.Iic p := by
    ext z; exact ditherQuantize_eq_one_iff p z
  rw [hset, measureReal_def, uniformMeasure_zero_one_Iic hp, ENNReal.toReal_ofReal hp.1]

/-- Under `TauCeti.Probability.uniformMeasure 0 1` and $p \in [0, 1]$, `ditherQuantize p z`
equals `0` with probability $1 - p$. -/
theorem prob_ditherQuantize_uniformMeasure_zero {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (TauCeti.Probability.uniformMeasure 0 1).real {z : ℝ | ditherQuantize p z = 0} = 1 - p := by
  have hset : {z : ℝ | ditherQuantize p z = 0} = Set.Ioi p := by
    ext z; exact ditherQuantize_eq_zero_iff p z
  rw [hset, measureReal_def, uniformMeasure_zero_one_Ioi hp,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]

private lemma realSign_dither_eq_one_iff (p z : ℝ) :
    (1 + Real.sign (p - z)) / 2 = 1 ↔ z < p := by
  rcases lt_trichotomy z p with hlt | rfl | hgt
  · rw [Real.sign_of_pos (sub_pos.mpr hlt)]; simp only [hlt, iff_true]; norm_num
  · rw [sub_self, Real.sign_zero]; simp only [lt_irrefl z, iff_false]; norm_num
  · rw [Real.sign_of_neg (sub_neg.mpr hgt)]; simp only [not_lt.mpr hgt.le, iff_false]; norm_num

private lemma realSign_dither_eq_zero_iff (p z : ℝ) :
    (1 + Real.sign (p - z)) / 2 = 0 ↔ p < z := by
  rcases lt_trichotomy z p with hlt | rfl | hgt
  · rw [Real.sign_of_pos (sub_pos.mpr hlt)]; simp only [not_lt.mpr hlt.le, iff_false]; norm_num
  · rw [sub_self, Real.sign_zero]; simp only [lt_irrefl z, iff_false]; norm_num
  · rw [Real.sign_of_neg (sub_neg.mpr hgt)]; simp only [hgt, iff_true]; norm_num

/-- Under `TauCeti.Probability.uniformMeasure 0 1` and $p \in [0, 1]$, the literal dithered formula
$(1 + \mathrm{sgn}(p - z)) / 2$ equals `1` with probability $p$. -/
theorem prob_realSign_dither_uniformMeasure_one {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (TauCeti.Probability.uniformMeasure 0 1).real
      {z : ℝ | (1 + Real.sign (p - z)) / 2 = 1} = p := by
  have hset : {z : ℝ | (1 + Real.sign (p - z)) / 2 = 1} = Set.Iio p := by
    ext z; exact realSign_dither_eq_one_iff p z
  rw [hset, measureReal_def, TauCeti.Probability.uniformMeasure_Iio zero_lt_one hp.2,
    sub_zero, sub_zero, div_one, ENNReal.toReal_ofReal hp.1]

/-- Under `TauCeti.Probability.uniformMeasure 0 1` and $p \in [0, 1]$, the literal dithered formula
$(1 + \mathrm{sgn}(p - z)) / 2$ equals `0` with probability $1 - p$. -/
theorem prob_realSign_dither_uniformMeasure_zero {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (TauCeti.Probability.uniformMeasure 0 1).real
      {z : ℝ | (1 + Real.sign (p - z)) / 2 = 0} = 1 - p := by
  have hset : {z : ℝ | (1 + Real.sign (p - z)) / 2 = 0} = Set.Ioi p := by
    ext z; exact realSign_dither_eq_zero_iff p z
  rw [hset, measureReal_def, uniformMeasure_zero_one_Ioi hp,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]

/-- Markov kernel representation of the random dithered binary probabilistic quantizer with
probability controller $G : \Omega \to [0, 1]$, assigning Bernoulli distribution
$\mathrm{Ber}(1, 0, G(x))$ on $\mathrm{Fin}\ 2$ to each sensor observation $x \in \Omega$. -/
noncomputable def ditherQuantizerKernel {Ω : Type*} [MeasurableSpace Ω]
    (G : Ω → ℝ) (hG_meas : Measurable G) (hG_mem : ∀ x, G x ∈ Set.Icc (0 : ℝ) 1) :
    Kernel Ω (Fin 2) where
  toFun x := ProbabilityTheory.bernoulliMeasure (1 : Fin 2) 0 ⟨G x, hG_mem x⟩
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp only [ProbabilityTheory.bernoulliMeasure_def, add_apply, smul_apply,
      Measure.dirac_apply' _ hs]
    have hp : Measurable fun x ↦ (⟨G x, hG_mem x⟩ : unitInterval) := hG_meas.subtype_mk
    fun_prop

@[grind =]
theorem ditherQuantizerKernel_apply {Ω : Type*} [MeasurableSpace Ω]
    (G : Ω → ℝ) (hG_meas : Measurable G) (hG_mem : ∀ x, G x ∈ Set.Icc (0 : ℝ) 1) (x : Ω) :
    ditherQuantizerKernel G hG_meas hG_mem x =
      ProbabilityTheory.bernoulliMeasure (1 : Fin 2) 0 ⟨G x, hG_mem x⟩ := rfl

instance instIsMarkovKernelDitherQuantizerKernel {Ω : Type*} [MeasurableSpace Ω]
    (G : Ω → ℝ) (hG_meas : Measurable G) (hG_mem : ∀ x, G x ∈ Set.Icc (0 : ℝ) 1) :
    IsMarkovKernel (ditherQuantizerKernel G hG_meas hG_mem) :=
  ⟨fun x ↦ by rw [ditherQuantizerKernel_apply]; infer_instance⟩

/-- Conditional probability $p(u = 1 \mid X = x) = G(x)$ under `ditherQuantizerKernel`. -/
@[simp, grind =]
theorem ditherQuantizerKernel_real_one {Ω : Type*} [MeasurableSpace Ω]
    (G : Ω → ℝ) (hG_meas : Measurable G) (hG_mem : ∀ x, G x ∈ Set.Icc (0 : ℝ) 1) (x : Ω) :
    (ditherQuantizerKernel G hG_meas hG_mem x).real {1} = G x := by
  rw [ditherQuantizerKernel_apply]
  exact ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem ⟨G x, hG_mem x⟩
    (MeasurableSet.singleton 1) rfl (by decide)

/-- Conditional probability $p(u = 0 \mid X = x) = 1 - G(x)$ under `ditherQuantizerKernel`. -/
@[simp, grind =]
theorem ditherQuantizerKernel_real_zero {Ω : Type*} [MeasurableSpace Ω]
    (G : Ω → ℝ) (hG_meas : Measurable G) (hG_mem : ∀ x, G x ∈ Set.Icc (0 : ℝ) 1) (x : Ω) :
    (ditherQuantizerKernel G hG_meas hG_mem x).real {0} = 1 - G x := by
  rw [ditherQuantizerKernel_apply]
  exact ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem ⟨G x, hG_mem x⟩
    (MeasurableSet.singleton 0) (by decide) rfl

/-- Pushforward realization of `ditherQuantizerKernel G hG_meas hG_mem x` as the law of the
threshold indicator $z \mapsto \mathbf{1}_{\{z \le G(x)\}}$ under
`TauCeti.Probability.uniformMeasure 0 1`. -/
theorem ditherQuantizerKernel_eq_map_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    (G : Ω → ℝ) (hG_meas : Measurable G) (hG_mem : ∀ x, G x ∈ Set.Icc (0 : ℝ) 1) (x : Ω) :
    ditherQuantizerKernel G hG_meas hG_mem x =
      (TauCeti.Probability.uniformMeasure 0 1).map
        (fun z ↦ if z ≤ G x then (1 : Fin 2) else 0) := by
  let φ : ℝ → Fin 2 := fun z ↦ if z ≤ G x then 1 else 0
  have hφ : Measurable φ :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  rw [ditherQuantizerKernel_apply]
  refine Measure.ext_of_singleton (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [Measure.map_apply hφ (MeasurableSet.singleton 0)]
    have hpre : φ ⁻¹' {(0 : Fin 2)} = Set.Ioi (G x) := by ext z; simp [φ]
    rw [hpre, uniformMeasure_zero_one_Ioi (hG_mem x),
      ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem ⟨G x, hG_mem x⟩
        (MeasurableSet.singleton 0) (by decide) rfl]
    simp only [unitInterval.symm, ENNReal.ofReal, ENNReal.coe_inj]
    ext
    simp [(hG_mem x).2]
  · rw [Measure.map_apply hφ (MeasurableSet.singleton 1)]
    have hpre : φ ⁻¹' {(1 : Fin 2)} = Set.Iic (G x) := by ext z; simp [φ]
    rw [hpre, uniformMeasure_zero_one_Iic (hG_mem x),
      ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem ⟨G x, hG_mem x⟩
        (MeasurableSet.singleton 1) rfl (by decide)]
    simp only [ENNReal.ofReal, ENNReal.coe_inj]
    ext
    simp [(hG_mem x).1]

/-- Pushforward realization of `ditherQuantizerKernel G hG_meas hG_mem x` as the law of the
uniformly dithered threshold indicator $z \mapsto \mathbf{1}_{\{z \le G(x)\}}$ under
$z \sim U(0, 1)$. -/
theorem ditherQuantizerKernel_eq_map_uniform {Ω : Type*} [MeasurableSpace Ω]
    (G : Ω → ℝ) (hG_meas : Measurable G) (hG_mem : ∀ x, G x ∈ Set.Icc (0 : ℝ) 1) (x : Ω) :
    ditherQuantizerKernel G hG_meas hG_mem x =
      (ProbabilityTheory.cond (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1)).map
        (fun z ↦ if z ≤ G x then (1 : Fin 2) else 0) := by
  rw [cond_Ioo_zero_one_eq_uniformMeasure]
  exact ditherQuantizerKernel_eq_map_uniformMeasure G hG_meas hG_mem x

/-- Conditional `1`-probability $\gamma(H_n) = \int_\Omega G(x)\, d\mathbb{P}(x \mid H_n)$ for
the dithered binary probabilistic quantizer with controller $G$. -/
@[simp]
theorem binaryQuantizedOneProb_ditherQuantizerKernel {Ω : Type*} [MeasurableSpace Ω]
    (obsLaw : Fin 2 → ProbabilityMeasure Ω) (G : Ω → ℝ) (hG_meas : Measurable G)
    (hG_mem : ∀ x, G x ∈ Set.Icc (0 : ℝ) 1) (n : Fin 2) :
    binaryQuantizedOneProb obsLaw (ditherQuantizerKernel G hG_meas hG_mem) n =
      ∫ x, G x ∂(obsLaw n : Measure Ω) := by
  rw [binaryQuantizedOneProb_eq_integral]
  simp

/-- Conditional `1`-probability $\gamma(H_n) = \int_{\mathbb{R}} G(x) f(x)\, dx$ when the
conditional observation distribution $\mathbb{P}_{X \mid H_n}$ has Lebesgue PDF $f$. -/
theorem binaryQuantizedOneProb_ditherQuantizerKernel_withDensity
    (obsLaw : Fin 2 → ProbabilityMeasure ℝ) (G : ℝ → ℝ) (hG_meas : Measurable G)
    (hG_mem : ∀ x, G x ∈ Set.Icc (0 : ℝ) 1) (n : Fin 2) (f : ℝ → ℝ)
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (h_density : (obsLaw n : Measure ℝ) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    binaryQuantizedOneProb obsLaw (ditherQuantizerKernel G hG_meas hG_mem) n =
      ∫ x : ℝ, G x * f x := by
  rw [binaryQuantizedOneProb_ditherQuantizerKernel, h_density,
    integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hf_nonneg x), smul_eq_mul, mul_comm]

end DitheredQuantizer

/-! ### Non-vacuity witness -/

section Witness

/-- Non-vacuity witness instantiating the dithered binary quantizer on a non-constant controller
$G : \mathbb{R} \to [0, 1]$ and $K = 2$ sensors with Lebesgue-density observation laws,
verifying the binary MAPDEP identity and $0 < P_E^{\mathrm{binary}} < 1 / 2$. -/
theorem exists_binaryQuantizer_witness :
    ∃ (π : ProbabilityMeasure (Fin 2)) (obsLaw : Fin 2 → ProbabilityMeasure ℝ)
      (G : ℝ → ℝ) (hG_meas : Measurable G) (hG_mem : ∀ x, G x ∈ Set.Icc (0 : ℝ) 1),
      (∃ x y, G x ≠ G y) ∧
      priorProb π 0 = 1 / 2 ∧
      mapDetectionErrorProb π
        (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ ditherQuantizerKernel G hG_meas hG_mem)) =
        binaryMAPDEP π 2
          (binaryQuantizedOneProb obsLaw (ditherQuantizerKernel G hG_meas hG_mem)) ∧
      0 < binaryMAPDEP π 2
        (binaryQuantizedOneProb obsLaw (ditherQuantizerKernel G hG_meas hG_mem)) ∧
      binaryMAPDEP π 2
        (binaryQuantizedOneProb obsLaw (ditherQuantizerKernel G hG_meas hG_mem)) < 1 / 2 := by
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
  have hprop : mapDetectionErrorProb π (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ)) =
      binaryMAPDEP π 2 (binaryQuantizedOneProb obsLaw κ) :=
    mapDetectionErrorProb_identical_binary_eq π 2 obsLaw κ
  have hval : binaryMAPDEP π 2 (binaryQuantizedOneProb obsLaw κ) = 1 / 4 := by
    rw [binaryMAPDEP_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [hπ0, hπ1, hγ0, hγ1]
    norm_num [Nat.choose]
  refine ⟨π, obsLaw, G, hG_meas, hG_mem, hG_nonconst, hπ0, hprop, ?_, ?_⟩
  · rw [hval]; norm_num
  · rw [hval]; norm_num

end Witness

end Papers.arxiv_2404_00309
