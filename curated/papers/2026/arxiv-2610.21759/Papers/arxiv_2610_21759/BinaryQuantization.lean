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

public import Papers.arxiv_2610_21759.SystemModel

/-!
# Binary Quantization, Mean Fusion Optimality, and Analytical MAP Detection

Formalizes Section III (`sec:quantizer_FC_design`) and Appendices B–C
(`append:proof_MAPDEP_binary_quantize`, `append:proof_mean_fusion`) of
*Model-Driven Deep Learning for Distributed Detection with Low-Bit Quantization*
(`arXiv:2610.21759v1`).

## Main declarations

* `Papers.«arxiv-2610.21759».binaryBernoulliPMF`, `Papers.«arxiv-2610.21759».hammingWeight`,
  `Papers.«arxiv-2610.21759».iidProbVec_binaryBernoulliPMF`,
  `Papers.«arxiv-2610.21759».card_hammingWeight_eq`:
  single-sensor Bernoulli PMF, binary vector Hamming weight, product Bernoulli likelihood, and
  binomial fiber cardinality.
* `Papers.«arxiv-2610.21759».binaryMapdep`,
  `Papers.«arxiv-2610.21759».mapdep_binary_eq_binomial_sum`:
  closed-form binomial MAP detection error probability (MAPDEP) under identical binary
  quantization (Proposition 1).
* `Papers.«arxiv-2610.21759».binaryControllerKernel`,
  `Papers.«arxiv-2610.21759».binaryTrainingLoss`,
  `Papers.«arxiv-2610.21759».binaryTrainingLoss_eq_mapDetectionErrorProb`:
  probabilistic binary quantizer Markov kernel induced by a probability controller $G : \mathbb{R}
  \to [0, 1]$ and equivalence of the model-driven training loss to the network MAPDEP.
* `Papers.«arxiv-2610.21759».binaryCountPMF`, `Papers.«arxiv-2610.21759».binarySampleMean`,
  `Papers.«arxiv-2610.21759».binaryMeanPMF`, `Papers.«arxiv-2610.21759».binary_mean_fusion_opt`:
  binomial count PMF, sample-average statistic $\bar{u} = \frac{1}{K}\sum_{k=1}^K u_k$, and
  optimality of sample-mean fusion at the fusion center (Theorem 1).
* `Papers.«arxiv-2610.21759».binaryMapPosterior`,
  `Papers.«arxiv-2610.21759».binaryMapPosterior_eq_bayes`,
  `Papers.«arxiv-2610.21759».binaryLogPosteriorOdds`,
  `Papers.«arxiv-2610.21759».binaryAnalyticalMapRule`,
  `Papers.«arxiv-2610.21759».binaryAnalyticalMapRule_eq_mapDecisionRule`:
  analytical MAP posterior with binomial coefficient cancellation, closed-form log-posterior odds
  detector, and exact agreement with the vector and count MAP decision rules.

## Source correspondence

* `\label{eq:binary_output_probability}` & `\label{eq:bernoulli_distribution}`:
  `Papers.«arxiv-2610.21759».binaryBernoulliPMF`,
  `Papers.«arxiv-2610.21759».iidProbVec_binaryBernoulliPMF`.
* `\label{prop:MAPDEP_binary_quantize}` & `\label{eq:MAPDEP_Binary_Quantization}`:
  `Papers.«arxiv-2610.21759».binaryMapdep`,
  `Papers.«arxiv-2610.21759».mapdep_binary_eq_binomial_sum`.
* `\label{eq:quantization_func}` & `\label{eq:loss_func_quantizer}`:
  `Papers.«arxiv-2610.21759».binaryControllerKernel`,
  `Papers.«arxiv-2610.21759».binaryTrainingLoss`,
  `Papers.«arxiv-2610.21759».binaryTrainingLoss_eq_mapDetectionErrorProb`.
* `\label{th:opt_mean_fusion}`, `\label{eq:mean_fusion_MAPDEP}`, &
  `\label{eq:binary_average_distribution}`:
  `Papers.«arxiv-2610.21759».binaryCountPMF`,
  `Papers.«arxiv-2610.21759».binarySampleMean`,
  `Papers.«arxiv-2610.21759».binary_mean_fusion_opt`.
* `\label{eq:binary_count_likelihood}`, `\label{eq:binary_MAP_posterior}`,
  `\label{eq:binary_analytical_MAP_LLR}`, & `\label{eq:binary_analytical_MAP_rule}`:
  `Papers.«arxiv-2610.21759».binaryMapPosterior`,
  `Papers.«arxiv-2610.21759».binaryMapPosterior_eq_bayes`,
  `Papers.«arxiv-2610.21759».binaryLogPosteriorOdds`,
  `Papers.«arxiv-2610.21759».binaryAnalyticalMapRule`,
  `Papers.«arxiv-2610.21759».binaryAnalyticalMapRule_eq_mapDecisionRule`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Finset

namespace Papers.arxiv_2610_21759

/-! ### Bernoulli binary PMF, Hamming weight, and fiber cardinalities -/

section BinaryBernoulli

/-- Single-sensor binary Bernoulli PMF assigning probability `γ` to `1` and `1 - γ` to `0`
(`\eqref{eq:binary_output_probability}`). -/
def binaryBernoulliPMF (γ : ℝ) (u : Fin 2) : ℝ :=
  if u = 1 then γ else 1 - γ

lemma binaryBernoulliPMF_def (γ : ℝ) (u : Fin 2) :
    binaryBernoulliPMF γ u = if u = 1 then γ else 1 - γ :=
  rfl

@[simp]
lemma binaryBernoulliPMF_zero (γ : ℝ) : binaryBernoulliPMF γ 0 = 1 - γ := by
  simp [binaryBernoulliPMF]

@[simp]
lemma binaryBernoulliPMF_one (γ : ℝ) : binaryBernoulliPMF γ 1 = γ := by
  simp [binaryBernoulliPMF]

/-- For `γ ∈ [0, 1]`, `binaryBernoulliPMF γ` is a valid probability vector on `Fin 2`. -/
lemma isProbVec_binaryBernoulliPMF {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    IsProbVec (binaryBernoulliPMF γ) := by
  refine ⟨fun u ↦ ?_, ?_⟩
  · fin_cases u <;> simp [hγ0, sub_nonneg.mpr hγ1]
  · simp [Fin.sum_univ_two]

/-- Number of sensors transmitting symbol `1` in a binary message vector `u : Fin K → Fin 2`. -/
def hammingWeight {K : ℕ} (u : Fin K → Fin 2) : ℕ :=
  #{k : Fin K | u k = 1}

lemma hammingWeight_def {K : ℕ} (u : Fin K → Fin 2) :
    hammingWeight u = #{k : Fin K | u k = 1} :=
  rfl

lemma hammingWeight_le {K : ℕ} (u : Fin K → Fin 2) : hammingWeight u ≤ K := by
  simpa [hammingWeight] using (Finset.card_le_univ ({k : Fin K | u k = 1} : Finset (Fin K)))

lemma card_filter_eq_zero {K : ℕ} (u : Fin K → Fin 2) :
    #{k : Fin K | u k = 0} = K - hammingWeight u := by
  have hcompl : ({k : Fin K | u k = 0} : Finset (Fin K)) =
      ({k : Fin K | u k = 1} : Finset (Fin K))ᶜ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    generalize hx : u k = x
    fin_cases x <;> simp
  rw [hcompl, Finset.card_compl, Fintype.card_fin, hammingWeight]

/-- Under conditionally i.i.d. binary quantization with success probability `γ`, the joint
message PMF depends on `u` solely through its Hamming weight (`\eqref{eq:bernoulli_distribution}`):
$p(\mathbf{u} \mid H) = \gamma^s (1 - \gamma)^{K - s}$ where $s = \sum_{k=1}^K u_k$. -/
theorem iidProbVec_binaryBernoulliPMF (K : ℕ) (γ : ℝ) (u : Fin K → Fin 2) :
    iidProbVec K (binaryBernoulliPMF γ) u =
      γ ^ hammingWeight u * (1 - γ) ^ (K - hammingWeight u) := by
  rw [iidProbVec_def,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin K ↦ u k = 1)]
  have h1 : ∏ k ∈ Finset.univ with u k = 1, binaryBernoulliPMF γ (u k) = γ ^ hammingWeight u := by
    have hcongr : ∏ k ∈ Finset.univ with u k = 1, binaryBernoulliPMF γ (u k) =
        ∏ _k ∈ Finset.univ with u _k = 1, γ := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [(Finset.mem_filter.mp hk).2, binaryBernoulliPMF_one]
    rw [hcongr, Finset.prod_const, hammingWeight]
  have h0 : ∏ k ∈ Finset.univ with ¬ u k = 1, binaryBernoulliPMF γ (u k) =
      (1 - γ) ^ (K - hammingWeight u) := by
    have hfilt : ({k : Fin K | ¬ u k = 1} : Finset (Fin K)) =
        ({k : Fin K | u k = 0} : Finset (Fin K)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      generalize hx : u k = x
      fin_cases x <;> simp
    rw [hfilt]
    have hcongr : ∏ k ∈ Finset.univ with u k = 0, binaryBernoulliPMF γ (u k) =
        ∏ _k ∈ Finset.univ with u _k = 0, (1 - γ) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [(Finset.mem_filter.mp hk).2, binaryBernoulliPMF_zero]
    rw [hcongr, Finset.prod_const, card_filter_eq_zero]
  rw [h1, h0]

/-- Number of binary message vectors in `{0, 1}^K` having Hamming weight `s` equals
`Nat.choose K s` (`Appendix B`). -/
theorem card_hammingWeight_eq (K s : ℕ) :
    #{u : Fin K → Fin 2 | hammingWeight u = s} = Nat.choose K s := by
  have hbij : #{u : Fin K → Fin 2 | hammingWeight u = s} =
      ((Finset.univ : Finset (Fin K)).powersetCard s).card := by
    refine Finset.card_bij (fun u _ ↦ ({k : Fin K | u k = 1} : Finset (Fin K))) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      simpa [hammingWeight] using (Finset.mem_filter.mp hu).2
    · intro u₁ _ u₂ _ heq
      funext k
      have hk : u₁ k = 1 ↔ u₂ k = 1 := by
        simpa using Finset.ext_iff.mp heq k
      generalize hx₁ : u₁ k = x₁ at hk
      generalize hx₂ : u₂ k = x₂ at hk
      fin_cases x₁ <;> fin_cases x₂ <;> simp_all
    · intro A hA
      rw [Finset.mem_powersetCard] at hA
      let uA : Fin K → Fin 2 := fun k ↦ by
        classical
        exact if k ∈ A then 1 else 0
      refine ⟨uA, ?_, ?_⟩
      · have hset : ({k : Fin K | uA k = 1} : Finset (Fin K)) = A := by
          ext k
          simp [uA]
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [hammingWeight, hset, hA.2]⟩
      · ext k
        simp [uA]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end BinaryBernoulli

/-! ### Closed-form binary MAPDEP (Proposition 1) -/

section BinaryMapdep

/-- Closed-form binary MAP detection error probability $P_E^{\text{Binary}}$
(`\eqref{eq:MAPDEP_Binary_Quantization}`):
$\sum_{k=0}^{K} C_K^k \min\{\pi_0 \gamma_0^k (1 - \gamma_0)^{K-k},
\pi_1 \gamma_1^k (1 - \gamma_1)^{K-k}\}$. -/
def binaryMapdep (K : ℕ) (π₀ π₁ γ₀ γ₁ : ℝ) : ℝ :=
  ∑ s ∈ Finset.range (K + 1),
    (Nat.choose K s : ℝ) *
      min (π₀ * γ₀ ^ s * (1 - γ₀) ^ (K - s)) (π₁ * γ₁ ^ s * (1 - γ₁) ^ (K - s))

lemma binaryMapdep_def (K : ℕ) (π₀ π₁ γ₀ γ₁ : ℝ) :
    binaryMapdep K π₀ π₁ γ₀ γ₁ =
      ∑ s ∈ Finset.range (K + 1),
        (Nat.choose K s : ℝ) *
          min (π₀ * γ₀ ^ s * (1 - γ₀) ^ (K - s)) (π₁ * γ₁ ^ s * (1 - γ₁) ^ (K - s)) :=
  rfl

/-- **Proposition 1 (`prop:MAPDEP_binary_quantize`, `\eqref{eq:MAPDEP_Binary_Quantization}`)**:
When binary quantized messages across `K` sensors are conditionally i.i.d. Bernoulli with
class-conditional success probabilities `γ₀` and `γ₁`, the vector MAP detection error probability
collapses to the binomial sum `binaryMapdep K π₀ π₁ γ₀ γ₁`. -/
theorem mapdep_binary_eq_binomial_sum (K : ℕ) (π₀ π₁ γ₀ γ₁ : ℝ) :
    mapDetectionErrorProb π₀ π₁
      (iidProbVec K (binaryBernoulliPMF γ₀)) (iidProbVec K (binaryBernoulliPMF γ₁)) =
    binaryMapdep K π₀ π₁ γ₀ γ₁ := by
  rw [mapDetectionErrorProb_def, binaryMapdep_def,
    ← Finset.sum_fiberwise_of_maps_to
      (g := hammingWeight) (t := Finset.range (K + 1))
      (fun u _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingWeight_le u)))]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hcongr :
      ∑ u ∈ Finset.univ with hammingWeight u = s,
        min (π₀ * iidProbVec K (binaryBernoulliPMF γ₀) u)
          (π₁ * iidProbVec K (binaryBernoulliPMF γ₁) u) =
      ∑ _u ∈ (Finset.univ : Finset (Fin K → Fin 2)) with hammingWeight _u = s,
        min (π₀ * γ₀ ^ s * (1 - γ₀) ^ (K - s)) (π₁ * γ₁ ^ s * (1 - γ₁) ^ (K - s)) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hs : hammingWeight u = s := (Finset.mem_filter.mp hu).2
    rw [iidProbVec_binaryBernoulliPMF, iidProbVec_binaryBernoulliPMF, hs, mul_assoc, mul_assoc]
  rw [hcongr, Finset.sum_const, card_hammingWeight_eq, nsmul_eq_mul]

end BinaryMapdep

/-! ### Probabilistic binary controller Markov kernel and training loss -/

section BinaryController

/-- Probabilistic binary quantizer Markov kernel induced by a measurable probability controller
`G : ℝ → ℝ` (`\eqref{eq:quantization_func}`), mapping `x : ℝ` to the Bernoulli measure
`(1 - G x) • δ₀ + G x • δ₁` on `Fin 2`. -/
noncomputable def binaryControllerKernel (G : ℝ → ℝ) (hGm : Measurable G) :
    Kernel ℝ (Fin 2) where
  toFun x :=
    (ENNReal.ofReal (1 - G x)) • Measure.dirac 0 + (ENNReal.ofReal (G x)) • Measure.dirac 1
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply]
    refine Measurable.add ?_ ?_
    · exact ((measurable_const.sub hGm).ennreal_ofReal).mul measurable_const
    · exact (hGm.ennreal_ofReal).mul measurable_const

lemma binaryControllerKernel_apply (G : ℝ → ℝ) (hGm : Measurable G) (x : ℝ) :
    binaryControllerKernel G hGm x =
      (ENNReal.ofReal (1 - G x)) • Measure.dirac 0 + (ENNReal.ofReal (G x)) • Measure.dirac 1 :=
  rfl

/-- Whenever `0 ≤ G x ≤ 1` for all `x`, `binaryControllerKernel G hGm` is a Markov kernel. -/
theorem isMarkovKernel_binaryControllerKernel {G : ℝ → ℝ} {hGm : Measurable G}
    (hG0 : ∀ x, 0 ≤ G x) (hG1 : ∀ x, G x ≤ 1) :
    IsMarkovKernel (binaryControllerKernel G hGm) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [binaryControllerKernel_apply, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hG1 x)) (hG0 x), sub_add_cancel, ENNReal.ofReal_one]

lemma binaryControllerKernel_apply_one (G : ℝ → ℝ) (hGm : Measurable G) (x : ℝ) :
    binaryControllerKernel G hGm x {1} = ENNReal.ofReal (G x) := by
  rw [binaryControllerKernel_apply, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton 1),
    Measure.dirac_apply' _ (measurableSet_singleton 1)]
  simp

lemma binaryControllerKernel_apply_zero (G : ℝ → ℝ) (hGm : Measurable G) (x : ℝ) :
    binaryControllerKernel G hGm x {0} = ENNReal.ofReal (1 - G x) := by
  rw [binaryControllerKernel_apply, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton 0),
    Measure.dirac_apply' _ (measurableSet_singleton 0)]
  simp

/-- Under `binaryControllerKernel G hGm` and observation law `μ`, the conditional probability of
transmitting `1` is $\mathbb{E}_{X \sim \mu}[G(X)]$. -/
theorem condMsgProb_binaryControllerKernel_one {G : ℝ → ℝ} (hGm : Measurable G)
    (hG0 : ∀ x, 0 ≤ G x) (hG1 : ∀ x, G x ≤ 1)
    (μ : Measure ℝ) :
    condMsgProb (binaryControllerKernel G hGm) μ 1 = ∫ x, G x ∂μ := by
  have hmk : IsMarkovKernel (binaryControllerKernel G hGm) :=
    isMarkovKernel_binaryControllerKernel hG0 hG1
  rw [condMsgProb_eq_integral]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [binaryControllerKernel_apply_one, ENNReal.toReal_ofReal (hG0 x)]

/-- Under `binaryControllerKernel G hGm` and observation law `μ`, the conditional probability of
transmitting `0` is $1 - \mathbb{E}_{X \sim \mu}[G(X)]$. -/
theorem condMsgProb_binaryControllerKernel_zero {G : ℝ → ℝ} (hGm : Measurable G)
    (hG0 : ∀ x, 0 ≤ G x) (hG1 : ∀ x, G x ≤ 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    condMsgProb (binaryControllerKernel G hGm) μ 0 = 1 - ∫ x, G x ∂μ := by
  have hmk : IsMarkovKernel (binaryControllerKernel G hGm) :=
    isMarkovKernel_binaryControllerKernel hG0 hG1
  have hp : IsProbVec (condMsgProb (binaryControllerKernel G hGm) μ) :=
    isProbVec_condMsgProb (binaryControllerKernel G hGm) μ
  have hsum : condMsgProb (binaryControllerKernel G hGm) μ 0 +
      condMsgProb (binaryControllerKernel G hGm) μ 1 = 1 := by
    simpa [Fin.sum_univ_two] using hp.sum_eq_one
  rw [condMsgProb_binaryControllerKernel_one hGm hG0 hG1 μ] at hsum
  linarith

lemma condMsgProb_binaryControllerKernel_eq {G : ℝ → ℝ} (hGm : Measurable G)
    (hG0 : ∀ x, 0 ≤ G x) (hG1 : ∀ x, G x ≤ 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    condMsgProb (binaryControllerKernel G hGm) μ = binaryBernoulliPMF (∫ x, G x ∂μ) := by
  ext u
  fin_cases u
  · simp [condMsgProb_binaryControllerKernel_zero hGm hG0 hG1 μ]
  · simp [condMsgProb_binaryControllerKernel_one hGm hG0 hG1 μ]

/-- Model-driven binary quantizer training loss $\mathcal{L}_{\Phi}$
(`\eqref{eq:loss_func_quantizer}`), obtained by substituting $\gamma_{\Phi}(H_i) =
\mathbb{E}_{X \mid H_i}[G_{\Phi}(X)]$ into `binaryMapdep`. -/
noncomputable def binaryTrainingLoss (K : ℕ) (π₀ π₁ : ℝ) (G : ℝ → ℝ)
    (μ₀ μ₁ : Measure ℝ) : ℝ :=
  binaryMapdep K π₀ π₁ (∫ x, G x ∂μ₀) (∫ x, G x ∂μ₁)

lemma binaryTrainingLoss_def (K : ℕ) (π₀ π₁ : ℝ) (G : ℝ → ℝ) (μ₀ μ₁ : Measure ℝ) :
    binaryTrainingLoss K π₀ π₁ G μ₀ μ₁ =
      binaryMapdep K π₀ π₁ (∫ x, G x ∂μ₀) (∫ x, G x ∂μ₁) :=
  rfl

/-- Exact equivalence between the model-driven training loss `binaryTrainingLoss`
(`\eqref{eq:loss_func_quantizer}`) and the finite-sensor MAP detection error probability induced
by deploying `binaryControllerKernel G hGm` identically across all `K` sensors. -/
theorem binaryTrainingLoss_eq_mapDetectionErrorProb (K : ℕ) (π₀ π₁ : ℝ)
    {G : ℝ → ℝ} (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x) (hG1 : ∀ x, G x ≤ 1)
    (μ₀ μ₁ : Measure ℝ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] :
    binaryTrainingLoss K π₀ π₁ G μ₀ μ₁ =
      mapDetectionErrorProb π₀ π₁
        (jointCondMsgProb (fun _ : Fin K ↦ binaryControllerKernel G hGm) μ₀)
        (jointCondMsgProb (fun _ : Fin K ↦ binaryControllerKernel G hGm) μ₁) := by
  have hmk : IsMarkovKernel (binaryControllerKernel G hGm) :=
    isMarkovKernel_binaryControllerKernel hG0 hG1
  have hj₀ : jointCondMsgProb (fun _ : Fin K ↦ binaryControllerKernel G hGm) μ₀ =
      iidProbVec K (binaryBernoulliPMF (∫ x, G x ∂μ₀)) := by
    ext u
    rw [jointCondMsgProb_eq_prod, prodProbVec_def, iidProbVec_def,
      condMsgProb_binaryControllerKernel_eq hGm hG0 hG1 μ₀]
  have hj₁ : jointCondMsgProb (fun _ : Fin K ↦ binaryControllerKernel G hGm) μ₁ =
      iidProbVec K (binaryBernoulliPMF (∫ x, G x ∂μ₁)) := by
    ext u
    rw [jointCondMsgProb_eq_prod, prodProbVec_def, iidProbVec_def,
      condMsgProb_binaryControllerKernel_eq hGm hG0 hG1 μ₁]
  rw [hj₀, hj₁, mapdep_binary_eq_binomial_sum, binaryTrainingLoss_def]

end BinaryController

/-! ### Sample-mean fusion optimality (Theorem 1) -/

section MeanFusion

/-- Binomial count PMF $p(s \mid H) = C_K^s \gamma^s (1 - \gamma)^{K - s}$ for $s \in
\{0, \dots, K\}$ (`\eqref{eq:binary_count_likelihood}`,
`\eqref{eq:binary_average_distribution}`). -/
def binaryCountPMF (K : ℕ) (γ : ℝ) (s : Fin (K + 1)) : ℝ :=
  (Nat.choose K s.1 : ℝ) * γ ^ s.1 * (1 - γ) ^ (K - s.1)

lemma binaryCountPMF_def (K : ℕ) (γ : ℝ) (s : Fin (K + 1)) :
    binaryCountPMF K γ s = (Nat.choose K s.1 : ℝ) * γ ^ s.1 * (1 - γ) ^ (K - s.1) :=
  rfl

/-- For `γ ∈ [0, 1]`, `binaryCountPMF K γ` is a probability vector on `Fin (K + 1)`. -/
lemma isProbVec_binaryCountPMF (K : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    IsProbVec (binaryCountPMF K γ) := by
  refine ⟨fun s ↦ ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hγ0 _))
      (pow_nonneg (sub_nonneg.mpr hγ1) _)
  · simp only [binaryCountPMF_def]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (Nat.choose K k : ℝ) * γ ^ k * (1 - γ) ^ (K - k))]
    calc ∑ k ∈ Finset.range (K + 1), (Nat.choose K k : ℝ) * γ ^ k * (1 - γ) ^ (K - k)
        = ∑ k ∈ Finset.range (K + 1), γ ^ k * (1 - γ) ^ (K - k) * (Nat.choose K k : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (γ + (1 - γ)) ^ K := (add_pow γ (1 - γ) K).symm
      _ = 1 := by simp

/-- Sample average $\bar{u} = \frac{1}{K} \sum_{k=1}^K u_k$ of binary sensor messages. -/
noncomputable def binarySampleMean {K : ℕ} (u : Fin K → Fin 2) : ℝ :=
  (∑ k : Fin K, ((u k).1 : ℝ)) / K

/-- Rational support grid $\{s / K : s \in \{0, \dots, K\}\}$ of the sample average $\bar{u}$. -/
noncomputable def binaryMeanSupport (K : ℕ) (s : Fin (K + 1)) : ℝ :=
  (s.1 : ℝ) / K

lemma binaryMeanSupport_injective {K : ℕ} (hK : 0 < K) :
    Function.Injective (binaryMeanSupport K) := by
  intro s₁ s₂ heq
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  have hcast : (s₁.1 : ℝ) = (s₂.1 : ℝ) := (div_left_inj₀ hK0).mp heq
  exact Fin.ext (Nat.cast_injective hcast)

lemma sum_val_eq_hammingWeight {K : ℕ} (u : Fin K → Fin 2) :
    (∑ k : Fin K, ((u k).1 : ℝ)) = (hammingWeight u : ℝ) := by
  have hnat : (∑ k : Fin K, (u k).1) = hammingWeight u := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin K ↦ u k = 1)]
    have h1 : ∑ k ∈ Finset.univ with u k = 1, (u k).1 = hammingWeight u := by
      have hcongr : ∑ k ∈ Finset.univ with u k = 1, (u k).1 =
          ∑ _k ∈ Finset.univ with u _k = 1, 1 := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [(Finset.mem_filter.mp hk).2]
        rfl
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one, hammingWeight]
    have h0 : ∑ k ∈ Finset.univ with ¬ u k = 1, (u k).1 = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : ¬ u k = 1 := (Finset.mem_filter.mp hk).2
      generalize hx : u k = x at hne
      fin_cases x <;> simp_all
    rw [h1, h0, add_zero]
  exact_mod_cast hnat

lemma binarySampleMean_eq_binaryMeanSupport {K : ℕ} (u : Fin K → Fin 2) :
    binarySampleMean u =
      binaryMeanSupport K ⟨hammingWeight u, Nat.lt_succ_of_le (hammingWeight_le u)⟩ := by
  rw [binarySampleMean, sum_val_eq_hammingWeight, binaryMeanSupport]

/-- Pushforward PMF of the sample mean $\bar{u}$ on its finite support
`Set.range (binaryMeanSupport K)` (`\eqref{eq:binary_average_distribution}`). -/
noncomputable def binaryMeanPMF (K : ℕ) (γ : ℝ) (x : Set.range (binaryMeanSupport K)) : ℝ :=
  ∑ u : Fin K → Fin 2 with binarySampleMean u = x.1, iidProbVec K (binaryBernoulliPMF γ) u

lemma binaryMeanPMF_apply_support {K : ℕ} (hK : 0 < K) (γ : ℝ) (s : Fin (K + 1)) :
    binaryMeanPMF K γ ⟨binaryMeanSupport K s, ⟨s, rfl⟩⟩ = binaryCountPMF K γ s := by
  rw [binaryMeanPMF]
  have hfilt : ({u : Fin K → Fin 2 | binarySampleMean u = binaryMeanSupport K s} :
      Finset (Fin K → Fin 2)) =
      ({u : Fin K → Fin 2 | hammingWeight u = s.1} : Finset (Fin K → Fin 2)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [binarySampleMean_eq_binaryMeanSupport]
    constructor
    · intro h
      exact congrArg Fin.val (binaryMeanSupport_injective hK h)
    · intro h
      congr 1
      exact Fin.ext h
  rw [hfilt]
  have hcongr :
      ∑ u ∈ Finset.univ with hammingWeight u = s.1, iidProbVec K (binaryBernoulliPMF γ) u =
      ∑ _u ∈ (Finset.univ : Finset (Fin K → Fin 2)) with hammingWeight _u = s.1,
        γ ^ s.1 * (1 - γ) ^ (K - s.1) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [iidProbVec_binaryBernoulliPMF, (Finset.mem_filter.mp hu).2]
  rw [hcongr, Finset.sum_const, card_hammingWeight_eq, nsmul_eq_mul, binaryCountPMF_def, mul_assoc]

/-- **Theorem 1 (`th:opt_mean_fusion`, `\eqref{eq:mean_fusion_MAPDEP}`)**:
For `K ≥ 1` conditionally i.i.d. binary sensors, MAP detection using the sample average
$\bar{u} = \frac{1}{K}\sum_{k=1}^K u_k$ (or equivalently the Hamming count $s = K\bar{u}$)
achieves the exact same minimum detection error probability `binaryMapdep` as MAP detection on the
full quantized message vector $\mathbf{u} = [u_1, \dots, u_K]^T$. -/
theorem binary_mean_fusion_opt {K : ℕ} (hK : 0 < K) (π₀ π₁ γ₀ γ₁ : ℝ) :
    mapDetectionErrorProb π₀ π₁
      (iidProbVec K (binaryBernoulliPMF γ₀)) (iidProbVec K (binaryBernoulliPMF γ₁)) =
      binaryMapdep K π₀ π₁ γ₀ γ₁ ∧
    mapDetectionErrorProb π₀ π₁ (binaryCountPMF K γ₀) (binaryCountPMF K γ₁) =
      binaryMapdep K π₀ π₁ γ₀ γ₁ ∧
    mapDetectionErrorProb π₀ π₁ (binaryMeanPMF K γ₀) (binaryMeanPMF K γ₁) =
      binaryMapdep K π₀ π₁ γ₀ γ₁ := by
  have h1 : mapDetectionErrorProb π₀ π₁
      (iidProbVec K (binaryBernoulliPMF γ₀)) (iidProbVec K (binaryBernoulliPMF γ₁)) =
      binaryMapdep K π₀ π₁ γ₀ γ₁ :=
    mapdep_binary_eq_binomial_sum K π₀ π₁ γ₀ γ₁
  have h2 : mapDetectionErrorProb π₀ π₁ (binaryCountPMF K γ₀) (binaryCountPMF K γ₁) =
      binaryMapdep K π₀ π₁ γ₀ γ₁ := by
    simp only [mapDetectionErrorProb_def, binaryMapdep_def, binaryCountPMF_def]
    rw [Fin.sum_univ_eq_sum_range (fun s ↦
      min (π₀ * ((Nat.choose K s : ℝ) * γ₀ ^ s * (1 - γ₀) ^ (K - s)))
        (π₁ * ((Nat.choose K s : ℝ) * γ₁ ^ s * (1 - γ₁) ^ (K - s))))]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hc : (0 : ℝ) ≤ (Nat.choose K s : ℝ) := Nat.cast_nonneg _
    have hmul₀ : π₀ * ((Nat.choose K s : ℝ) * γ₀ ^ s * (1 - γ₀) ^ (K - s)) =
        (Nat.choose K s : ℝ) * (π₀ * γ₀ ^ s * (1 - γ₀) ^ (K - s)) := by ring
    have hmul₁ : π₁ * ((Nat.choose K s : ℝ) * γ₁ ^ s * (1 - γ₁) ^ (K - s)) =
        (Nat.choose K s : ℝ) * (π₁ * γ₁ ^ s * (1 - γ₁) ^ (K - s)) := by ring
    rw [hmul₀, hmul₁, ← mul_min_of_nonneg _ _ hc]
  refine ⟨h1, h2, ?_⟩
  let e : Fin (K + 1) ≃ Set.range (binaryMeanSupport K) :=
    Equiv.ofInjective (binaryMeanSupport K) (binaryMeanSupport_injective hK)
  rw [mapDetectionErrorProb_def, ← e.sum_comp, ← h2, mapDetectionErrorProb_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have he : e s = ⟨binaryMeanSupport K s, ⟨s, rfl⟩⟩ := rfl
  rw [he, binaryMeanPMF_apply_support hK, binaryMeanPMF_apply_support hK]

end MeanFusion

/-! ### Analytical MAP posterior and log-posterior odds detector -/

section AnalyticalMap

/-- Analytical MAP posterior probability $p_{\Phi}(H_i \mid s)$ after canceling the common
binomial coefficient $C_K^s$ (`\eqref{eq:binary_MAP_posterior}`). -/
noncomputable def binaryMapPosterior (K : ℕ) (π₀ π₁ γ₀ γ₁ : ℝ) (i : Fin 2)
    (s : Fin (K + 1)) : ℝ :=
  let num := if i = 0 then π₀ * γ₀ ^ s.1 * (1 - γ₀) ^ (K - s.1)
    else π₁ * γ₁ ^ s.1 * (1 - γ₁) ^ (K - s.1)
  let den := π₀ * γ₀ ^ s.1 * (1 - γ₀) ^ (K - s.1) + π₁ * γ₁ ^ s.1 * (1 - γ₁) ^ (K - s.1)
  num / den

/-- Bayes posterior identity (`\eqref{eq:binary_MAP_posterior}`): the binomial coefficient
$C_K^s > 0$ cancels identically between the numerator and denominator of the count posterior. -/
theorem binaryMapPosterior_eq_bayes (K : ℕ) (π₀ π₁ γ₀ γ₁ : ℝ) (i : Fin 2)
    (s : Fin (K + 1)) :
    binaryMapPosterior K π₀ π₁ γ₀ γ₁ i s =
      (if i = 0 then π₀ * binaryCountPMF K γ₀ s else π₁ * binaryCountPMF K γ₁ s) /
        (π₀ * binaryCountPMF K γ₀ s + π₁ * binaryCountPMF K γ₁ s) := by
  have hc_pos : 0 < Nat.choose K s.1 := Nat.choose_pos (Nat.lt_succ_iff.mp s.2)
  have hc_ne : (Nat.choose K s.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
  have hden : π₀ * binaryCountPMF K γ₀ s + π₁ * binaryCountPMF K γ₁ s =
      (Nat.choose K s.1 : ℝ) *
        (π₀ * γ₀ ^ s.1 * (1 - γ₀) ^ (K - s.1) + π₁ * γ₁ ^ s.1 * (1 - γ₁) ^ (K - s.1)) := by
    simp only [binaryCountPMF_def]
    ring
  rw [hden]
  fin_cases i
  · have hnum : π₀ * binaryCountPMF K γ₀ s =
        (Nat.choose K s.1 : ℝ) * (π₀ * γ₀ ^ s.1 * (1 - γ₀) ^ (K - s.1)) := by
      simp only [binaryCountPMF_def]
      ring
    simp only [binaryMapPosterior, hnum]
    exact (mul_div_mul_left _ _ hc_ne).symm
  · have hnum : π₁ * binaryCountPMF K γ₁ s =
        (Nat.choose K s.1 : ℝ) * (π₁ * γ₁ ^ s.1 * (1 - γ₁) ^ (K - s.1)) := by
      simp only [binaryCountPMF_def]
      ring
    simp only [binaryMapPosterior, hnum]
    exact (mul_div_mul_left _ _ hc_ne).symm

/-- Closed-form binary log-posterior odds $\Lambda_{\Phi}(s)$ as a function of the count
$s = \sum_{k=1}^K u_k$ (`\eqref{eq:binary_analytical_MAP_LLR}`):
$\log \frac{\pi_1}{\pi_0} + s \log \frac{\gamma_1}{\gamma_0} +
(K - s) \log \frac{1 - \gamma_1}{1 - \gamma_0}$. -/
noncomputable def binaryLogPosteriorOdds (K : ℕ) (π₀ π₁ γ₀ γ₁ : ℝ) (s : ℕ) : ℝ :=
  Real.log (π₁ / π₀) + (s : ℝ) * Real.log (γ₁ / γ₀) +
    ((K - s : ℕ) : ℝ) * Real.log ((1 - γ₁) / (1 - γ₀))

lemma binaryLogPosteriorOdds_def (K : ℕ) (π₀ π₁ γ₀ γ₁ : ℝ) (s : ℕ) :
    binaryLogPosteriorOdds K π₀ π₁ γ₀ γ₁ s =
      Real.log (π₁ / π₀) + (s : ℝ) * Real.log (γ₁ / γ₀) +
        ((K - s : ℕ) : ℝ) * Real.log ((1 - γ₁) / (1 - γ₀)) :=
  rfl

/-- Closed-form binary log-posterior odds parameterized directly by the sample average $\bar{u}$
via $s = K\bar{u}$ (`\eqref{eq:binary_analytical_MAP_rule}`). -/
noncomputable def binaryLogPosteriorOddsMean (K : ℕ) (π₀ π₁ γ₀ γ₁ barU : ℝ) : ℝ :=
  Real.log (π₁ / π₀) + (K : ℝ) * barU * Real.log (γ₁ / γ₀) +
    (K : ℝ) * (1 - barU) * Real.log ((1 - γ₁) / (1 - γ₀))

/-- Evaluating `binaryLogPosteriorOddsMean` at `binarySampleMean u` recovers
`binaryLogPosteriorOdds` at `hammingWeight u` for any `K ≥ 1`. -/
lemma binaryLogPosteriorOddsMean_sampleMean {K : ℕ} (hK : 0 < K) (π₀ π₁ γ₀ γ₁ : ℝ)
    (u : Fin K → Fin 2) :
    binaryLogPosteriorOddsMean K π₀ π₁ γ₀ γ₁ (binarySampleMean u) =
      binaryLogPosteriorOdds K π₀ π₁ γ₀ γ₁ (hammingWeight u) := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  have hmean : (K : ℝ) * binarySampleMean u = (hammingWeight u : ℝ) := by
    rw [binarySampleMean, sum_val_eq_hammingWeight, mul_div_cancel₀ _ hK0]
  have hsub : (K : ℝ) * (1 - binarySampleMean u) = ((K - hammingWeight u : ℕ) : ℝ) := by
    rw [mul_sub, mul_one, hmean, Nat.cast_sub (hammingWeight_le u)]
  rw [binaryLogPosteriorOddsMean, binaryLogPosteriorOdds, hmean, hsub]

/-- Exact log-likelihood-ratio identity (`\eqref{eq:binary_analytical_MAP_LLR}`): for interior
parameters $\pi_0, \pi_1 > 0$ and $\gamma_0, \gamma_1 \in (0, 1)$, `binaryLogPosteriorOdds`
equals $\log \frac{\pi_1 p(s \mid H_1)}{\pi_0 p(s \mid H_0)}$. -/
theorem binaryLogPosteriorOdds_eq_log_ratio {K s : ℕ} {π₀ π₁ γ₀ γ₁ : ℝ}
    (hπ₀ : 0 < π₀) (hπ₁ : 0 < π₁) (hγ₀0 : 0 < γ₀) (hγ₀1 : γ₀ < 1)
    (hγ₁0 : 0 < γ₁) (hγ₁1 : γ₁ < 1) (hs : s ≤ K) :
    binaryLogPosteriorOdds K π₀ π₁ γ₀ γ₁ s =
      Real.log
        ((π₁ * binaryCountPMF K γ₁ ⟨s, Nat.lt_succ_of_le hs⟩) /
          (π₀ * binaryCountPMF K γ₀ ⟨s, Nat.lt_succ_of_le hs⟩)) := by
  have hc_pos : (0 : ℝ) < (Nat.choose K s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hs)
  have hc_ne : (Nat.choose K s : ℝ) ≠ 0 := hc_pos.ne'
  have h1γ₀ : 0 < 1 - γ₀ := sub_pos.mpr hγ₀1
  have h1γ₁ : 0 < 1 - γ₁ := sub_pos.mpr hγ₁1
  have hratio :
      (π₁ * binaryCountPMF K γ₁ ⟨s, Nat.lt_succ_of_le hs⟩) /
        (π₀ * binaryCountPMF K γ₀ ⟨s, Nat.lt_succ_of_le hs⟩) =
      (π₁ / π₀) * ((γ₁ / γ₀) ^ s * ((1 - γ₁) / (1 - γ₀)) ^ (K - s)) := by
    simp only [binaryCountPMF_def, div_pow]
    calc
      (π₁ * ((Nat.choose K s : ℝ) * γ₁ ^ s * (1 - γ₁) ^ (K - s))) /
          (π₀ * ((Nat.choose K s : ℝ) * γ₀ ^ s * (1 - γ₀) ^ (K - s)))
        = ((Nat.choose K s : ℝ) * (π₁ * γ₁ ^ s * (1 - γ₁) ^ (K - s))) /
            ((Nat.choose K s : ℝ) * (π₀ * γ₀ ^ s * (1 - γ₀) ^ (K - s))) := by ring_nf
      _ = (π₁ * γ₁ ^ s * (1 - γ₁) ^ (K - s)) /
            (π₀ * γ₀ ^ s * (1 - γ₀) ^ (K - s)) := mul_div_mul_left _ _ hc_ne
      _ = (π₁ / π₀) * (γ₁ ^ s / γ₀ ^ s * ((1 - γ₁) ^ (K - s) / (1 - γ₀) ^ (K - s))) := by ring
  have hπ_ne : π₁ / π₀ ≠ 0 := (div_pos hπ₁ hπ₀).ne'
  have hγ_ne : (γ₁ / γ₀) ^ s ≠ 0 := (pow_pos (div_pos hγ₁0 hγ₀0) s).ne'
  have h1γ_ne : ((1 - γ₁) / (1 - γ₀)) ^ (K - s) ≠ 0 :=
    (pow_pos (div_pos h1γ₁ h1γ₀) (K - s)).ne'
  rw [hratio, Real.log_mul hπ_ne (mul_ne_zero hγ_ne h1γ_ne), Real.log_mul hγ_ne h1γ_ne,
    Real.log_pow, Real.log_pow, binaryLogPosteriorOdds, add_assoc]

/-- Nonnegativity of `binaryLogPosteriorOdds` characterizes the MAP decision region
$\pi_0 p(s \mid H_0) \le \pi_1 p(s \mid H_1)$. -/
theorem binaryLogPosteriorOdds_nonneg_iff {K s : ℕ} {π₀ π₁ γ₀ γ₁ : ℝ}
    (hπ₀ : 0 < π₀) (hπ₁ : 0 < π₁) (hγ₀0 : 0 < γ₀) (hγ₀1 : γ₀ < 1)
    (hγ₁0 : 0 < γ₁) (hγ₁1 : γ₁ < 1) (hs : s ≤ K) :
    0 ≤ binaryLogPosteriorOdds K π₀ π₁ γ₀ γ₁ s ↔
      π₀ * binaryCountPMF K γ₀ ⟨s, Nat.lt_succ_of_le hs⟩ ≤
        π₁ * binaryCountPMF K γ₁ ⟨s, Nat.lt_succ_of_le hs⟩ := by
  have hc_pos : (0 : ℝ) < (Nat.choose K s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hs)
  have hA₀ : 0 < π₀ * binaryCountPMF K γ₀ ⟨s, Nat.lt_succ_of_le hs⟩ := by
    simp only [binaryCountPMF_def]
    exact mul_pos hπ₀ (mul_pos (mul_pos hc_pos (pow_pos hγ₀0 s))
      (pow_pos (sub_pos.mpr hγ₀1) (K - s)))
  have hA₁ : 0 < π₁ * binaryCountPMF K γ₁ ⟨s, Nat.lt_succ_of_le hs⟩ := by
    simp only [binaryCountPMF_def]
    exact mul_pos hπ₁ (mul_pos (mul_pos hc_pos (pow_pos hγ₁0 s))
      (pow_pos (sub_pos.mpr hγ₁1) (K - s)))
  rw [binaryLogPosteriorOdds_eq_log_ratio hπ₀ hπ₁ hγ₀0 hγ₀1 hγ₁0 hγ₁1 hs,
    Real.log_nonneg_iff (div_pos hA₁ hA₀), one_le_div hA₀]

/-- Analytical MAP decision rule $\hat{H}_{\mathrm{MAP}}(s)$
(`\eqref{eq:binary_analytical_MAP_rule}`), deciding `1` ($H_1$) when $\Lambda_{\Phi}(s) \ge 0$
and `0` ($H_0$) when $\Lambda_{\Phi}(s) < 0$. -/
noncomputable def binaryAnalyticalMapRule (K : ℕ) (π₀ π₁ γ₀ γ₁ : ℝ) (s : ℕ) : Fin 2 :=
  if 0 ≤ binaryLogPosteriorOdds K π₀ π₁ γ₀ γ₁ s then 1 else 0

private lemma mapDecisionRule_of_lt {α : Type*} {π₀ π₁ : ℝ} {p₀ p₁ : α → ℝ} {u : α}
    (hlt : π₁ * p₁ u < π₀ * p₀ u) :
    mapDecisionRule π₀ π₁ p₀ p₁ u = 0 := by
  have hdef : mapDecisionRule π₀ π₁ p₀ p₁ u =
      @ite (Fin 2) (π₁ * p₁ u < π₀ * p₀ u) (Classical.propDecidable _) 0 1 := rfl
  rw [hdef]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd hlt hn

private lemma mapDecisionRule_of_le {α : Type*} {π₀ π₁ : ℝ} {p₀ p₁ : α → ℝ} {u : α}
    (hle : π₀ * p₀ u ≤ π₁ * p₁ u) :
    mapDecisionRule π₀ π₁ p₀ p₁ u = 1 := by
  have hdef : mapDecisionRule π₀ π₁ p₀ p₁ u =
      @ite (Fin 2) (π₁ * p₁ u < π₀ * p₀ u) (Classical.propDecidable _) 0 1 := rfl
  rw [hdef]
  exact ite_eq_right_iff.mpr fun hp ↦ absurd hp (not_lt.mpr hle)

/-- Exact agreement between `binaryAnalyticalMapRule` and `mapDecisionRule` on both the
binomial count PMF `binaryCountPMF` and the full product Bernoulli PMF `iidProbVec`. -/
theorem binaryAnalyticalMapRule_eq_mapDecisionRule {K : ℕ} {π₀ π₁ γ₀ γ₁ : ℝ}
    (hπ₀ : 0 < π₀) (hπ₁ : 0 < π₁) (hγ₀0 : 0 < γ₀) (hγ₀1 : γ₀ < 1)
    (hγ₁0 : 0 < γ₁) (hγ₁1 : γ₁ < 1) :
    (∀ s : Fin (K + 1),
      binaryAnalyticalMapRule K π₀ π₁ γ₀ γ₁ s.1 =
        mapDecisionRule π₀ π₁ (binaryCountPMF K γ₀) (binaryCountPMF K γ₁) s) ∧
    (∀ u : Fin K → Fin 2,
      binaryAnalyticalMapRule K π₀ π₁ γ₀ γ₁ (hammingWeight u) =
        mapDecisionRule π₀ π₁
          (iidProbVec K (binaryBernoulliPMF γ₀)) (iidProbVec K (binaryBernoulliPMF γ₁)) u) := by
  refine ⟨fun s ↦ ?_, fun u ↦ ?_⟩
  · have hs : s.1 ≤ K := Nat.lt_succ_iff.mp s.2
    have hiff := binaryLogPosteriorOdds_nonneg_iff hπ₀ hπ₁ hγ₀0 hγ₀1 hγ₁0 hγ₁1 hs
    simp only [binaryAnalyticalMapRule]
    by_cases h : 0 ≤ binaryLogPosteriorOdds K π₀ π₁ γ₀ γ₁ s.1
    · have hle : π₀ * binaryCountPMF K γ₀ s ≤ π₁ * binaryCountPMF K γ₁ s := hiff.mp h
      rw [mapDecisionRule_of_le hle]
      exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn
    · have hlt : π₁ * binaryCountPMF K γ₁ s < π₀ * binaryCountPMF K γ₀ s :=
        not_le.mp (mt hiff.mpr h)
      rw [mapDecisionRule_of_lt hlt]
      exact ite_eq_right_iff.mpr fun hp ↦ absurd hp h
  · let s : Fin (K + 1) := ⟨hammingWeight u, Nat.lt_succ_of_le (hammingWeight_le u)⟩
    have hs : s.1 ≤ K := hammingWeight_le u
    have hiff := binaryLogPosteriorOdds_nonneg_iff hπ₀ hπ₁ hγ₀0 hγ₀1 hγ₁0 hγ₁1 hs
    have hc_pos : (0 : ℝ) < (Nat.choose K s.1 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hs)
    have hrel₀ : π₀ * binaryCountPMF K γ₀ s =
        (Nat.choose K s.1 : ℝ) * (π₀ * iidProbVec K (binaryBernoulliPMF γ₀) u) := by
      simp only [binaryCountPMF_def, iidProbVec_binaryBernoulliPMF, s]
      ring
    have hrel₁ : π₁ * binaryCountPMF K γ₁ s =
        (Nat.choose K s.1 : ℝ) * (π₁ * iidProbVec K (binaryBernoulliPMF γ₁) u) := by
      simp only [binaryCountPMF_def, iidProbVec_binaryBernoulliPMF, s]
      ring
    simp only [binaryAnalyticalMapRule]
    by_cases h : 0 ≤ binaryLogPosteriorOdds K π₀ π₁ γ₀ γ₁ (hammingWeight u)
    · have hle : π₀ * binaryCountPMF K γ₀ s ≤ π₁ * binaryCountPMF K γ₁ s := hiff.mp h
      rw [hrel₀, hrel₁] at hle
      have hle' : π₀ * iidProbVec K (binaryBernoulliPMF γ₀) u ≤
          π₁ * iidProbVec K (binaryBernoulliPMF γ₁) u := le_of_mul_le_mul_left hle hc_pos
      rw [mapDecisionRule_of_le hle']
      exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn
    · have hlt : π₁ * binaryCountPMF K γ₁ s < π₀ * binaryCountPMF K γ₀ s :=
        not_le.mp (mt hiff.mpr h)
      rw [hrel₀, hrel₁] at hlt
      have hlt' : π₁ * iidProbVec K (binaryBernoulliPMF γ₁) u <
          π₀ * iidProbVec K (binaryBernoulliPMF γ₀) u := lt_of_mul_lt_mul_left hlt hc_pos.le
      rw [mapDecisionRule_of_lt hlt']
      exact ite_eq_right_iff.mpr fun hp ↦ absurd hp h

end AnalyticalMap

end Papers.arxiv_2610_21759
