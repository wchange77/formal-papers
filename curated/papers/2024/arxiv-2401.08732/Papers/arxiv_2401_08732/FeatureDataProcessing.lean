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

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import Papers.arxiv_2401_08732.Defs

import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Papers.arxiv_2401_08732.ConditionalMutualInfo

/-!
# Feature-Space Conditional Data Processing for Deep Neural Networks

Formalization of the intermediate-feature conditional mutual information bound
$I(X; \hat{Y} \mid Y) \le I(X; \boldsymbol{f}_X \mid Y)$ for layered deep neural networks (DNNs)
and every intermediate step of its proof in `arXiv:2401.08732v1`, in both discrete Shannon-entropy
form (`InformationTheory.condEntropyRVReal`, `InformationTheory.condMutualInfoRVReal`) and general
Standard-Borel measure-theoretic form (`InformationTheory.condMutualInfoRV`), together with the
population `modelCMI` feature-bound bridges and a stochastic-layer Markov-kernel generalization.
All results hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_08732.modelFeatureRV`, `Papers.arxiv_2401_08732.measurable_modelFeatureRV`,
  `Papers.arxiv_2401_08732.modelPredictionLaw_apply_singleton`,
  `Papers.arxiv_2401_08732.modelPredictionLaw_real_singleton`.
* `Papers.arxiv_2401_08732.dnn_condMutualInfoRVReal_output_given_feature_eq_zero`,
  `Papers.arxiv_2401_08732.dnn_condMutualInfoRVReal_output_given_feature_label_eq_zero`,
  `Papers.arxiv_2401_08732.dnn_condMutualInfoRV_output_given_feature_eq_zero`,
  `Papers.arxiv_2401_08732.dnn_condMutualInfoRV_output_given_feature_label_eq_zero`.
* `Papers.arxiv_2401_08732.dnn_cmi_output_eq_condEntropy_sub`,
  `Papers.arxiv_2401_08732.dnn_cmi_feature_eq_condEntropy_sub`,
  `Papers.arxiv_2401_08732.dnn_condEntropy_feature_eq_triple`,
  `Papers.arxiv_2401_08732.dnn_condEntropy_triple_le_output`,
  `Papers.arxiv_2401_08732.proposition_feature_cmi_discrete`.
* `Papers.arxiv_2401_08732.proposition_feature_cmi`,
  `Papers.arxiv_2401_08732.ofReal_modelCMI_le_feature_condMutualInfoRV`,
  `Papers.arxiv_2401_08732.modelCMI_le_toReal_feature_condMutualInfoRV`,
  `Papers.arxiv_2401_08732.stochasticDNNLaw`,
  `Papers.arxiv_2401_08732.stochastic_dnn_feature_cmi_le`.

## Source correspondence

In `main.tex` (`arXiv:2401.08732v1`): Section 5, `\label{eq:prop}`
(`main.tex:358-362`), and Appendix A.5, `\label{ineq2}` (`main.tex:677-696`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08732

open Convexity InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

section FeatureRVAndSingletonAPI

/-- Intermediate feature random variable $\boldsymbol{f}_X(\omega) = \varphi(X(\omega))$ on the
canonical sample space $(\mathcal{X} \times L) \times L$ associated to `φ : 𝒳 → ℱ`. -/
def modelFeatureRV {𝒳 L ℱ : Type*} (φ : 𝒳 → ℱ) (ω : (𝒳 × L) × L) : ℱ :=
  φ (modelInputRV ω)

lemma modelFeatureRV_def {𝒳 L ℱ : Type*} (φ : 𝒳 → ℱ) :
    modelFeatureRV (L := L) φ = fun ω ↦ φ (modelInputRV ω) := by rfl

@[simp, grind =]
lemma modelFeatureRV_apply {𝒳 L ℱ : Type*} (φ : 𝒳 → ℱ) (ω : (𝒳 × L) × L) :
    modelFeatureRV φ ω = φ (modelInputRV ω) := by rfl

/-- `modelFeatureRV φ` is measurable whenever the feature map `φ` is measurable. -/
theorem measurable_modelFeatureRV {𝒳 L ℱ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace L]
    [MeasurableSpace ℱ] {φ : 𝒳 → ℱ} (hφ : Measurable φ) :
    Measurable (modelFeatureRV (L := L) φ) :=
  hφ.comp measurable_modelInputRV

/-- Exact singleton probability under `modelPredictionLaw`: the joint mass of $((x, y), c)$ equals
$\rho\{(x, y)\} \cdot P_x[c]$. -/
@[simp, grind =]
theorem modelPredictionLaw_apply_singleton {𝒳 L : Type*} [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (ρ : Measure (𝒳 × L)) [SFinite ρ] (f : 𝒳 → StdSimplex ℝ L)
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) (x : 𝒳) (y c : L) :
    modelPredictionLaw ρ f hf {((x, y), c)} =
      ρ {(x, y)} * ENNReal.ofReal ((f x).weights c) := by
  rw [modelPredictionLaw_def, Measure.compProd_apply (measurableSet_singleton ((x, y), c))]
  let κc : Kernel (𝒳 × L) L := Kernel.comap (classifierKernel f hf) Prod.fst measurable_fst
  have hfn : (fun z : 𝒳 × L ↦ κc z (Prod.mk z ⁻¹' {((x, y), c)})) =
      ({(x, y)} : Set (𝒳 × L)).indicator (fun _ ↦ ENNReal.ofReal ((f x).weights c)) := by
    ext z; by_cases hz : z = (x, y)
    · subst hz; simp [κc, show Prod.mk (x, y) ⁻¹' ({((x, y), c)} : Set ((𝒳 × L) × L)) = {c} by
        ext; simp]
    · simp [κc, hz, show Prod.mk z ⁻¹' ({((x, y), c)} : Set ((𝒳 × L) × L)) = ∅ by ext; simp [hz]]
  change ∫⁻ z, κc z (Prod.mk z ⁻¹' {((x, y), c)}) ∂ρ = _
  rw [hfn, lintegral_indicator (measurableSet_singleton (x, y)), lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, mul_comm]

/-- Real-valued singleton probability under `modelPredictionLaw`:
$\mathbb{P}_{\rho, f}\{((x, y), c)\} = \rho_{\mathbb{R}}\{(x, y)\} \cdot P_x[c]$. -/
@[simp, grind =]
theorem modelPredictionLaw_real_singleton {𝒳 L : Type*} [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] (f : 𝒳 → StdSimplex ℝ L)
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) (x : 𝒳) (y c : L) :
    (modelPredictionLaw ρ f hf).real {((x, y), c)} = ρ.real {(x, y)} * (f x).weights c := by
  rw [Measure.real, modelPredictionLaw_apply_singleton, ENNReal.toReal_mul, ← Measure.real,
    ENNReal.toReal_ofReal ((f x).weights_nonneg c)]

end FeatureRVAndSingletonAPI

section DiscreteDNNMarkovAndProof

private lemma measureReal_eq_sum_singleton {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (P : Measure Ω) [IsFiniteMeasure P] (s : Set Ω)
    [DecidablePred (· ∈ s)] :
    P.real s = ∑ ω : Ω, if ω ∈ s then P.real {ω} else 0 := by
  have hs : s = ↑(Finset.univ.filter (· ∈ s)) := by ext ω; simp
  conv_lhs => rw [hs]
  rw [Measure.real, ← sum_measure_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _, Finset.sum_filter]
  rfl

private lemma modelPredictionLaw_real_fst_preimage {𝒳 L : Type*} [MeasurableSpace 𝒳] [Fintype 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace L] [Fintype L] [MeasurableSingletonClass L]
    (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] (f : 𝒳 → StdSimplex ℝ L)
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) (s : Set (𝒳 × L))
    [DecidablePred (· ∈ s)] :
    (modelPredictionLaw ρ f hf).real (Prod.fst ⁻¹' s) =
      ∑ z : 𝒳 × L, if z ∈ s then ρ.real {z} else 0 := by
  rw [Measure.real, ← Measure.map_apply measurable_fst (Set.Finite.measurableSet (Set.toFinite s)),
    ← Measure.fst, fst_modelPredictionLaw, ← Measure.real, measureReal_eq_sum_singleton]

private lemma modelPredictionLaw_real_fst_inter_predicted {𝒳 L : Type*} [MeasurableSpace 𝒳]
    [Fintype 𝒳] [MeasurableSingletonClass 𝒳] [MeasurableSpace L] [Fintype L]
    [MeasurableSingletonClass L] (ρ : Measure (𝒳 × L)) [IsProbabilityMeasure ρ]
    (f : 𝒳 → StdSimplex ℝ L) (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c)
    (s : Set (𝒳 × L)) [DecidablePred (· ∈ s)] (c : L) :
    (modelPredictionLaw ρ f hf).real (Prod.fst ⁻¹' s ∩ modelPredictedRV ⁻¹' {c}) =
      ∑ z : 𝒳 × L, if z ∈ s then ρ.real {z} * (f z.1).weights c else 0 := by
  classical
  rw [measureReal_eq_sum_singleton, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ⟨x, y⟩ _ ↦ ?_
  rw [Finset.sum_eq_single c]
  · by_cases hz : (x, y) ∈ s <;> simp [hz]
  · intro c' _ hc'; simp [hc']
  · intro hc; exact absurd (Finset.mem_univ c) hc

variable {𝒳 ℱ L : Type*}
  [MeasurableSpace 𝒳] [Fintype 𝒳] [MeasurableSingletonClass 𝒳]
  [MeasurableSpace ℱ] [Fintype ℱ] [MeasurableSingletonClass ℱ]
  [MeasurableSpace L] [Fintype L] [MeasurableSingletonClass L]

omit [Fintype ℱ] [MeasurableSingletonClass ℱ] in
private theorem dnn_condMutualInfoRVReal_eq_zero_of_factor {β : Type*} [MeasurableSpace β]
    [Fintype β] [MeasurableSingletonClass β] (ρ : Measure (𝒳 × L)) [IsProbabilityMeasure ρ]
    {φ : 𝒳 → ℱ} (hφ : Measurable φ) {h : ℱ → StdSimplex ℝ L}
    (hh : ∀ c : L, Measurable fun u ↦ (h u).weights c) {ψ : 𝒳 × L → β} (hψ : Measurable ψ)
    {π : β → ℱ} (hπψ : ∀ z : 𝒳 × L, π (ψ z) = φ z.1) :
    condMutualInfoRVReal modelInputRV modelPredictedRV (fun ω ↦ ψ ω.1)
      (modelPredictionLaw ρ (h ∘ φ) fun c ↦ (hh c).comp hφ) = 0 := by
  classical
  have hW : Measurable fun ω : (𝒳 × L) × L ↦ ψ ω.1 := hψ.comp measurable_fst
  rw [condMutualInfoRVReal_eq_zero_iff measurable_modelInputRV.aemeasurable
    measurable_modelPredictedRV.aemeasurable hW.aemeasurable]
  intro x c b
  rw [show modelInputRV ⁻¹' {x} ∩
        (modelPredictedRV ⁻¹' {c} ∩ (fun ω : (𝒳 × L) × L ↦ ψ ω.1) ⁻¹' {b}) =
        Prod.fst ⁻¹' {z : 𝒳 × L | z.1 = x ∧ ψ z = b} ∩ modelPredictedRV ⁻¹' {c} by
      ext ω; simp; tauto,
    show modelInputRV ⁻¹' {x} ∩ (fun ω : (𝒳 × L) × L ↦ ψ ω.1) ⁻¹' {b} =
        Prod.fst ⁻¹' {z : 𝒳 × L | z.1 = x ∧ ψ z = b} by ext ω; simp,
    show modelPredictedRV ⁻¹' {c} ∩ (fun ω : (𝒳 × L) × L ↦ ψ ω.1) ⁻¹' {b} =
        Prod.fst ⁻¹' {z : 𝒳 × L | ψ z = b} ∩ modelPredictedRV ⁻¹' {c} by ext ω; simp [and_comm],
    show (fun ω : (𝒳 × L) × L ↦ ψ ω.1) ⁻¹' {b} = Prod.fst ⁻¹' {z : 𝒳 × L | ψ z = b} from rfl,
    modelPredictionLaw_real_fst_inter_predicted, modelPredictionLaw_real_fst_preimage,
    modelPredictionLaw_real_fst_inter_predicted, modelPredictionLaw_real_fst_preimage]
  simp only [Set.mem_ofPred_eq]
  have hsum1 :
      (∑ z : 𝒳 × L, if z.1 = x ∧ ψ z = b then ρ.real {z} * ((h ∘ φ) z.1).weights c else 0) =
        (∑ z : 𝒳 × L, if z.1 = x ∧ ψ z = b then ρ.real {z} else 0) * (h (π b)).weights c := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : z.1 = x ∧ ψ z = b
    · simp [hz, Function.comp_apply, show φ x = π b by rw [← hz.1, ← hπψ z, hz.2]]
    · simp [hz]
  have hsum2 : (∑ z : 𝒳 × L, if ψ z = b then ρ.real {z} * ((h ∘ φ) z.1).weights c else 0) =
      (∑ z : 𝒳 × L, if ψ z = b then ρ.real {z} else 0) * (h (π b)).weights c := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : ψ z = b
    · simp [hz, Function.comp_apply, show φ z.1 = π b by rw [← hπψ z, hz]]
    · simp [hz]
  rw [hsum1, hsum2]; ring

/-- Discrete DNN Markov-chain property $X \to \boldsymbol{f}_X \to \hat{Y}$: for any layered
classifier $f = h \circ \varphi$, $I(X; \hat{Y} \mid \boldsymbol{f}_X) = 0$. -/
theorem dnn_condMutualInfoRVReal_output_given_feature_eq_zero (ρ : Measure (𝒳 × L))
    [IsProbabilityMeasure ρ] {φ : 𝒳 → ℱ} (hφ : Measurable φ) {h : ℱ → StdSimplex ℝ L}
    (hh : ∀ c : L, Measurable fun u ↦ (h u).weights c) :
    condMutualInfoRVReal modelInputRV modelPredictedRV (modelFeatureRV φ)
      (modelPredictionLaw ρ (h ∘ φ) fun c ↦ (hh c).comp hφ) = 0 := by
  rw [show modelFeatureRV (L := L) φ = fun ω ↦ φ ω.1.1 by ext ω; simp]
  exact dnn_condMutualInfoRVReal_eq_zero_of_factor (ψ := fun z : 𝒳 × L ↦ φ z.1) (π := id)
    ρ hφ hh (hφ.comp measurable_fst) fun _ ↦ rfl

/-- Label-conditioned discrete DNN Markov-chain property
$X \to (\boldsymbol{f}_X, Y) \to \hat{Y}$: given $(\varphi(X), Y)$, $\hat{Y}$ is conditionally
independent of $X$. -/
theorem dnn_condMutualInfoRVReal_output_given_feature_label_eq_zero (ρ : Measure (𝒳 × L))
    [IsProbabilityMeasure ρ] {φ : 𝒳 → ℱ} (hφ : Measurable φ) {h : ℱ → StdSimplex ℝ L}
    (hh : ∀ c : L, Measurable fun u ↦ (h u).weights c) :
    condMutualInfoRVReal modelInputRV modelPredictedRV
      (fun ω ↦ (modelFeatureRV φ ω, modelTrueLabelRV ω))
      (modelPredictionLaw ρ (h ∘ φ) fun c ↦ (hh c).comp hφ) = 0 := by
  rw [show (fun ω : (𝒳 × L) × L ↦ (modelFeatureRV φ ω, modelTrueLabelRV ω)) =
      fun ω ↦ (φ ω.1.1, ω.1.2) by funext ω; simp]
  exact dnn_condMutualInfoRVReal_eq_zero_of_factor (ψ := fun z : 𝒳 × L ↦ (φ z.1, z.2))
    (π := Prod.fst) ρ hφ hh ((hφ.comp measurable_fst).prodMk measurable_snd) fun _ ↦ rfl

omit [Fintype ℱ] [MeasurableSingletonClass ℱ] in
/-- Conditional Shannon entropy decomposition of the output CMI:
$I(X; \hat{Y} \mid Y) = H(X \mid Y) - H(X \mid \hat{Y}, Y)$. -/
theorem dnn_cmi_output_eq_condEntropy_sub (ρ : Measure (𝒳 × L)) [IsProbabilityMeasure ρ]
    {φ : 𝒳 → ℱ} (hφ : Measurable φ) {h : ℱ → StdSimplex ℝ L}
    (hh : ∀ c : L, Measurable fun u ↦ (h u).weights c) :
    let P := modelPredictionLaw ρ (h ∘ φ) fun c ↦ (hh c).comp hφ
    condMutualInfoRVReal modelInputRV modelPredictedRV modelTrueLabelRV P =
      condEntropyRVReal modelInputRV modelTrueLabelRV P -
        condEntropyRVReal modelInputRV (fun ω ↦ (modelPredictedRV ω, modelTrueLabelRV ω)) P :=
  condMutualInfoRVReal_eq_cond_sub measurable_modelInputRV.aemeasurable
    measurable_modelPredictedRV.aemeasurable measurable_modelTrueLabelRV.aemeasurable

/-- Conditional Shannon entropy decomposition of the intermediate-feature CMI:
$I(X; \boldsymbol{f}_X \mid Y) = H(X \mid Y) - H(X \mid \boldsymbol{f}_X, Y)$. -/
theorem dnn_cmi_feature_eq_condEntropy_sub (ρ : Measure (𝒳 × L)) [IsProbabilityMeasure ρ]
    {φ : 𝒳 → ℱ} (hφ : Measurable φ) {h : ℱ → StdSimplex ℝ L}
    (hh : ∀ c : L, Measurable fun u ↦ (h u).weights c) :
    let P := modelPredictionLaw ρ (h ∘ φ) fun c ↦ (hh c).comp hφ
    condMutualInfoRVReal modelInputRV (modelFeatureRV φ) modelTrueLabelRV P =
      condEntropyRVReal modelInputRV modelTrueLabelRV P -
        condEntropyRVReal modelInputRV (fun ω ↦ (modelFeatureRV φ ω, modelTrueLabelRV ω)) P :=
  condMutualInfoRVReal_eq_cond_sub measurable_modelInputRV.aemeasurable
    (measurable_modelFeatureRV hφ).aemeasurable measurable_modelTrueLabelRV.aemeasurable

/-- Markov-chain invariance of the feature-conditioned input entropy:
$H(X \mid \boldsymbol{f}_X, Y) = H(X \mid \hat{Y}, \boldsymbol{f}_X, Y)$. -/
theorem dnn_condEntropy_feature_eq_triple (ρ : Measure (𝒳 × L)) [IsProbabilityMeasure ρ]
    {φ : 𝒳 → ℱ} (hφ : Measurable φ) {h : ℱ → StdSimplex ℝ L}
    (hh : ∀ c : L, Measurable fun u ↦ (h u).weights c) :
    let P := modelPredictionLaw ρ (h ∘ φ) fun c ↦ (hh c).comp hφ
    condEntropyRVReal modelInputRV (fun ω ↦ (modelFeatureRV φ ω, modelTrueLabelRV ω)) P =
      condEntropyRVReal modelInputRV
        (fun ω ↦ (modelPredictedRV ω, (modelFeatureRV φ ω, modelTrueLabelRV ω))) P := by
  intro P
  linarith [dnn_condMutualInfoRVReal_output_given_feature_label_eq_zero ρ hφ hh,
    condMutualInfoRVReal_eq_cond_sub (P := P) measurable_modelInputRV.aemeasurable
      measurable_modelPredictedRV.aemeasurable
      ((measurable_modelFeatureRV hφ).prodMk measurable_modelTrueLabelRV).aemeasurable]

/-- Dropping the intermediate feature $\boldsymbol{f}_X$ from the conditioning variables cannot
decrease conditional Shannon entropy:
$H(X \mid \hat{Y}, \boldsymbol{f}_X, Y) \le H(X \mid \hat{Y}, Y)$. -/
theorem dnn_condEntropy_triple_le_output (ρ : Measure (𝒳 × L)) [IsProbabilityMeasure ρ]
    {φ : 𝒳 → ℱ} (hφ : Measurable φ) {h : ℱ → StdSimplex ℝ L}
    (hh : ∀ c : L, Measurable fun u ↦ (h u).weights c) :
    let P := modelPredictionLaw ρ (h ∘ φ) fun c ↦ (hh c).comp hφ
    condEntropyRVReal modelInputRV
        (fun ω ↦ (modelPredictedRV ω, (modelFeatureRV φ ω, modelTrueLabelRV ω))) P ≤
      condEntropyRVReal modelInputRV (fun ω ↦ (modelPredictedRV ω, modelTrueLabelRV ω)) P := by
  intro P
  exact condEntropyRVReal_le_comp_right measurable_modelInputRV.aemeasurable
    (measurable_modelPredictedRV.prodMk
      ((measurable_modelFeatureRV hφ).prodMk measurable_modelTrueLabelRV)).aemeasurable
    (h := fun q : L × (ℱ × L) ↦ (q.1, q.2.2)) (measurable_fst.prodMk measurable_snd.snd)

/-- Discrete Shannon-entropy feature data-processing inequality for layered DNN classifiers:
$I(X; \hat{Y} \mid Y) \le I(X; \boldsymbol{f}_X \mid Y)$. -/
theorem proposition_feature_cmi_discrete (ρ : Measure (𝒳 × L)) [IsProbabilityMeasure ρ]
    {φ : 𝒳 → ℱ} (hφ : Measurable φ) {h : ℱ → StdSimplex ℝ L}
    (hh : ∀ c : L, Measurable fun u ↦ (h u).weights c) :
    let P := modelPredictionLaw ρ (h ∘ φ) fun c ↦ (hh c).comp hφ
    condMutualInfoRVReal modelInputRV modelPredictedRV modelTrueLabelRV P ≤
      condMutualInfoRVReal modelInputRV (modelFeatureRV φ) modelTrueLabelRV P := by
  intro P
  linarith [dnn_cmi_output_eq_condEntropy_sub ρ hφ hh,
    dnn_cmi_feature_eq_condEntropy_sub ρ hφ hh,
    dnn_condEntropy_feature_eq_triple ρ hφ hh,
    dnn_condEntropy_triple_le_output ρ hφ hh]

end DiscreteDNNMarkovAndProof

section StandardBorelAndStochasticDNN

private theorem condMutualInfoRV_compProd_eq_zero_of_factor
    {Ω₀ α γ δ : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace γ] [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ]
    (μ : Measure Ω₀) [IsProbabilityMeasure μ] (κ₀ : Kernel Ω₀ δ) [IsMarkovKernel κ₀]
    (κ₁ : Kernel γ δ) [IsMarkovKernel κ₁] {a : Ω₀ → α} (ha : Measurable a)
    {b : Ω₀ → γ} (hb : Measurable b) (hfactor : ∀ ω₀ : Ω₀, κ₀ ω₀ = κ₁ (b ω₀)) :
    condMutualInfoRV (fun ω : Ω₀ × δ ↦ a ω.1) Prod.snd (fun ω : Ω₀ × δ ↦ b ω.1)
      (μ ⊗ₘ κ₀) = 0 := by
  let P := μ ⊗ₘ κ₀
  let ψ : Ω₀ × δ → γ × (α × δ) := fun ω ↦ (b ω.1, (a ω.1, ω.2))
  have hψ : Measurable ψ :=
    (hb.comp measurable_fst).prodMk ((ha.comp measurable_fst).prodMk measurable_snd)
  let ρ := P.map ψ
  let ρBA := μ.map fun ω₀ ↦ (b ω₀, a ω₀)
  have hρ_prob : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply hψ MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hρBA_prob : IsProbabilityMeasure ρBA :=
    ⟨by rw [Measure.map_apply (hb.prodMk ha) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hfst : ρ.fst = ρBA.fst := by
    change (P.map ψ).map Prod.fst = (μ.map fun ω₀ ↦ (b ω₀, a ω₀)).map Prod.fst
    rw [Measure.map_map measurable_fst hψ, Measure.map_map measurable_fst (hb.prodMk ha)]
    change P.map (b ∘ Prod.fst) = μ.map b
    rw [← Measure.map_map hb measurable_fst]
    change P.fst.map b = μ.map b; rw [Measure.fst_compProd]
  let κ : Kernel γ (α × δ) := Kernel.prod ρBA.condKernel κ₁
  have hcomp : ρ = ρ.fst ⊗ₘ κ := by
    ext s hs
    rw [Measure.map_apply hψ hs, Measure.compProd_apply (hψ hs), hfst, Measure.compProd_apply hs]
    let assocInv : (γ × α) × δ → γ × (α × δ) := fun p ↦ (p.1.1, (p.1.2, p.2))
    have hassoc : Measurable assocInv :=
      measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
    let κc : Kernel (γ × α) δ := Kernel.comap κ₁ Prod.fst measurable_fst
    let G : γ × α → ℝ≥0∞ := fun q ↦ κc q (Prod.mk q ⁻¹' (assocInv ⁻¹' s))
    have hG : Measurable G := Kernel.measurable_kernel_prodMk_left (hassoc hs)
    have hlhs : (∫⁻ ω₀ : Ω₀, κ₀ ω₀ (Prod.mk ω₀ ⁻¹' (ψ ⁻¹' s)) ∂μ) =
        ∫⁻ ω₀ : Ω₀, G (b ω₀, a ω₀) ∂μ :=
      lintegral_congr fun ω₀ ↦ by
        change κ₀ ω₀ {d : δ | (b ω₀, (a ω₀, d)) ∈ s} = κ₁ (b ω₀) {d : δ | (b ω₀, (a ω₀, d)) ∈ s}
        rw [hfactor ω₀]
    rw [hlhs, ← lintegral_map hG (hb.prodMk ha)]
    change ∫⁻ q : γ × α, G q ∂ρBA = _
    conv_lhs => rw [← ρBA.disintegrate ρBA.condKernel]
    rw [Measure.lintegral_compProd hG]
    exact lintegral_congr fun c ↦ by
      rw [Kernel.prod_apply, Measure.prod_apply (measurable_prodMk_left hs)]; rfl
  have hae := eq_condKernel_of_measure_eq_compProd κ hcomp
  rw [condMutualInfoRV_def]
  refine (lintegral_congr_ae (hae.mono fun c hc ↦ ?_)).trans lintegral_zero
  rw [← hc]; dsimp [κ]; rw [Kernel.prod_apply, mutualInfo_prod]

/-- Measure-theoretic DNN Markov-chain property $X \to \boldsymbol{f}_X \to \hat{Y}$ on Standard
Borel spaces: $I(X; \hat{Y} \mid \boldsymbol{f}_X) = 0$. -/
theorem dnn_condMutualInfoRV_output_given_feature_eq_zero {𝒳 ℱ L : Type*}
    [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [MeasurableSpace ℱ]
    [Fintype L] [MeasurableSpace L] [StandardBorelSpace L] [Nonempty L]
    (ρ : Measure (𝒳 × L)) [IsProbabilityMeasure ρ] {φ : 𝒳 → ℱ} (hφ : Measurable φ)
    {h : ℱ → StdSimplex ℝ L} (hh : ∀ c : L, Measurable fun u ↦ (h u).weights c) :
    condMutualInfoRV modelInputRV modelPredictedRV (modelFeatureRV φ)
      (modelPredictionLaw ρ (h ∘ φ) fun c ↦ (hh c).comp hφ) = 0 := by
  have h0 := condMutualInfoRV_compProd_eq_zero_of_factor (a := Prod.fst)
    (b := fun z : 𝒳 × L ↦ φ z.1) ρ
    (Kernel.comap (classifierKernel (h ∘ φ) fun c ↦ (hh c).comp hφ)
      (Prod.fst : 𝒳 × L → 𝒳) measurable_fst)
    (classifierKernel h hh) measurable_fst (hφ.comp measurable_fst) fun z ↦ by
      rw [Kernel.comap_apply, classifierKernel_apply, classifierKernel_apply, Function.comp_apply]
  have hX : modelInputRV (𝒳 := 𝒳) (L := L) = fun ω ↦ ω.1.1 := funext fun _ ↦ by simp
  have hY : modelPredictedRV (𝒳 := 𝒳) (L := L) = Prod.snd := funext fun _ ↦ by simp
  have hF : modelFeatureRV (L := L) φ = fun ω ↦ φ ω.1.1 := funext fun _ ↦ by simp
  simpa only [modelPredictionLaw_def, hX, hY, hF] using h0

/-- Label-conditioned measure-theoretic DNN Markov-chain property
$X \to (\boldsymbol{f}_X, Y) \to \hat{Y}$ on Standard Borel spaces:
$I(X; \hat{Y} \mid (\boldsymbol{f}_X, Y)) = 0$. -/
theorem dnn_condMutualInfoRV_output_given_feature_label_eq_zero {𝒳 ℱ L : Type*}
    [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [MeasurableSpace ℱ]
    [Fintype L] [MeasurableSpace L] [StandardBorelSpace L] [Nonempty L]
    (ρ : Measure (𝒳 × L)) [IsProbabilityMeasure ρ] {φ : 𝒳 → ℱ} (hφ : Measurable φ)
    {h : ℱ → StdSimplex ℝ L} (hh : ∀ c : L, Measurable fun u ↦ (h u).weights c) :
    condMutualInfoRV modelInputRV modelPredictedRV
      (fun ω ↦ (modelFeatureRV φ ω, modelTrueLabelRV ω))
      (modelPredictionLaw ρ (h ∘ φ) fun c ↦ (hh c).comp hφ) = 0 := by
  have h0 := condMutualInfoRV_compProd_eq_zero_of_factor (a := Prod.fst)
    (b := fun z : 𝒳 × L ↦ (φ z.1, z.2)) ρ
    (Kernel.comap (classifierKernel (h ∘ φ) fun c ↦ (hh c).comp hφ)
      (Prod.fst : 𝒳 × L → 𝒳) measurable_fst)
    (Kernel.comap (classifierKernel h hh) (Prod.fst : ℱ × L → ℱ) measurable_fst)
    measurable_fst ((hφ.comp measurable_fst).prodMk measurable_snd) fun z ↦ by
      rw [Kernel.comap_apply, Kernel.comap_apply, classifierKernel_apply, classifierKernel_apply,
        Function.comp_apply]
  have hX : modelInputRV (𝒳 := 𝒳) (L := L) = fun ω ↦ ω.1.1 := funext fun _ ↦ by simp
  have hY : modelPredictedRV (𝒳 := 𝒳) (L := L) = Prod.snd := funext fun _ ↦ by simp
  have hFY : (fun ω : (𝒳 × L) × L ↦ (modelFeatureRV φ ω, modelTrueLabelRV ω)) =
      fun ω ↦ (φ ω.1.1, ω.1.2) := funext fun _ ↦ by simp
  simpa only [modelPredictionLaw_def, hX, hY, hFY] using h0

/-- General Standard-Borel feature conditional mutual information bound for layered DNNs: if
$\varphi : \mathcal{X} \to \mathcal{F}$ is an intermediate feature map and
$h : \mathcal{F} \to \Delta^L$ is the downstream classification head, then
$I(X; \hat{Y} \mid Y) \le I(X; \boldsymbol{f}_X \mid Y)$ under the induced prediction law. -/
theorem proposition_feature_cmi {𝒳 ℱ L : Type*}
    [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [MeasurableSpace ℱ] [StandardBorelSpace ℱ] [Nonempty ℱ]
    [Fintype L] [MeasurableSpace L] [StandardBorelSpace L] [Nonempty L]
    (ρ : Measure (𝒳 × L)) [IsProbabilityMeasure ρ] {φ : 𝒳 → ℱ} (hφ : Measurable φ)
    {h : ℱ → StdSimplex ℝ L} (hh : ∀ c : L, Measurable fun u ↦ (h u).weights c) :
    condMutualInfoRV modelInputRV modelPredictedRV modelTrueLabelRV
        (modelPredictionLaw ρ (h ∘ φ) fun c ↦ (hh c).comp hφ) ≤
      condMutualInfoRV modelInputRV (modelFeatureRV φ) modelTrueLabelRV
        (modelPredictionLaw ρ (h ∘ φ) fun c ↦ (hh c).comp hφ) :=
  condMutualInfoRV_le_of_condMutualInfoRV_eq_zero
    measurable_modelInputRV.aemeasurable (measurable_modelFeatureRV hφ).aemeasurable
    measurable_modelPredictedRV.aemeasurable measurable_modelTrueLabelRV.aemeasurable
    (dnn_condMutualInfoRV_output_given_feature_label_eq_zero ρ hφ hh)

/-- Population `modelCMI` feature data-processing bound in `ℝ≥0∞`: for any layered classifier
$f = h \circ \varphi$ on Standard Borel spaces, $\mathrm{CMI}(h \circ \varphi)$ is bounded above
by the intermediate-feature CMI $I(X; \boldsymbol{f}_X \mid Y)$. -/
theorem ofReal_modelCMI_le_feature_condMutualInfoRV {𝒳 ℱ L : Type*}
    [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [MeasurableSpace ℱ] [StandardBorelSpace ℱ] [Nonempty ℱ]
    [Fintype L] [MeasurableSpace L] [StandardBorelSpace L] [Nonempty L]
    (ρ : Measure (𝒳 × L)) [IsProbabilityMeasure ρ] {φ : 𝒳 → ℱ} (hφ : Measurable φ)
    {h : ℱ → StdSimplex ℝ L} (hh : ∀ c : L, Measurable fun u ↦ (h u).weights c) :
    ENNReal.ofReal (modelCMI ρ (h ∘ φ)) ≤
      condMutualInfoRV modelInputRV (modelFeatureRV φ) modelTrueLabelRV
        (modelPredictionLaw ρ (h ∘ φ) fun c ↦ (hh c).comp hφ) := by
  rw [← condMutualInfoRV_modelPredictionLaw ρ (f := h ∘ φ) fun c ↦ (hh c).comp hφ]
  exact proposition_feature_cmi ρ hφ hh

/-- Real-valued population `modelCMI` feature data-processing bound: whenever the intermediate
feature CMI $I(X; \boldsymbol{f}_X \mid Y)$ is finite,
$\mathrm{CMI}(h \circ \varphi) \le (I(X; \boldsymbol{f}_X \mid Y))_{\mathbb{R}}$. -/
theorem modelCMI_le_toReal_feature_condMutualInfoRV {𝒳 ℱ L : Type*}
    [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [MeasurableSpace ℱ] [StandardBorelSpace ℱ] [Nonempty ℱ]
    [Fintype L] [MeasurableSpace L] [StandardBorelSpace L] [Nonempty L]
    (ρ : Measure (𝒳 × L)) [IsProbabilityMeasure ρ] {φ : 𝒳 → ℱ} (hφ : Measurable φ)
    {h : ℱ → StdSimplex ℝ L} (hh : ∀ c : L, Measurable fun u ↦ (h u).weights c)
    (hfin : condMutualInfoRV modelInputRV (modelFeatureRV φ) modelTrueLabelRV
      (modelPredictionLaw ρ (h ∘ φ) fun c ↦ (hh c).comp hφ) ≠ ∞) :
    modelCMI ρ (h ∘ φ) ≤
      (condMutualInfoRV modelInputRV (modelFeatureRV φ) modelTrueLabelRV
        (modelPredictionLaw ρ (h ∘ φ) fun c ↦ (hh c).comp hφ)).toReal := by
  rw [← ENNReal.toReal_ofReal (modelCMI_nonneg ρ (f := h ∘ φ) fun c ↦ (hh c).comp hφ)]
  exact ENNReal.toReal_mono hfin (ofReal_modelCMI_le_feature_condMutualInfoRV ρ hφ hh)

/-- Canonical joint probability law on $((\mathcal{X} \times L) \times \mathcal{F}) \times L$ for a
two-stage stochastic deep neural network sampling $(X, Y) \sim \rho$, intermediate feature
$F \sim \kappa_{\mathrm{feat}}(X, \cdot)$, and output
$\hat{Y} \sim \kappa_{\mathrm{head}}(F, \cdot)$. -/
def stochasticDNNLaw {𝒳 L ℱ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace L] [MeasurableSpace ℱ]
    (ρ : Measure (𝒳 × L)) (κFeat : Kernel 𝒳 ℱ) (κHead : Kernel ℱ L) :
    Measure (((𝒳 × L) × ℱ) × L) :=
  (ρ ⊗ₘ Kernel.comap κFeat Prod.fst measurable_fst) ⊗ₘ
    Kernel.comap κHead Prod.snd measurable_snd

lemma stochasticDNNLaw_def {𝒳 L ℱ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace L]
    [MeasurableSpace ℱ] (ρ : Measure (𝒳 × L)) (κFeat : Kernel 𝒳 ℱ) (κHead : Kernel ℱ L) :
    stochasticDNNLaw ρ κFeat κHead =
      (ρ ⊗ₘ Kernel.comap κFeat Prod.fst measurable_fst) ⊗ₘ
        Kernel.comap κHead Prod.snd measurable_snd := by rfl

/-- `stochasticDNNLaw ρ κFeat κHead` is a probability measure for Markov kernels `κFeat` and
`κHead`. -/
instance instIsProbabilityMeasureStochasticDNNLaw {𝒳 L ℱ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace L] [MeasurableSpace ℱ] (ρ : Measure (𝒳 × L)) [IsProbabilityMeasure ρ]
    (κFeat : Kernel 𝒳 ℱ) [IsMarkovKernel κFeat] (κHead : Kernel ℱ L) [IsMarkovKernel κHead] :
    IsProbabilityMeasure (stochasticDNNLaw ρ κFeat κHead) := by
  rw [stochasticDNNLaw_def]; infer_instance

/-- Stochastic-layer DNN generalization of the feature conditional mutual information bound: when
an intermediate stochastic feature kernel $\kappa_{\mathrm{feat}} : \mathcal{X} \leadsto
\mathcal{F}$ is composed with a stochastic output head $\kappa_{\mathrm{head}} : \mathcal{F}
\leadsto L$, $I(X; \hat{Y} \mid Y) \le I(X; F \mid Y)$. -/
theorem stochastic_dnn_feature_cmi_le {𝒳 ℱ L : Type*}
    [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [MeasurableSpace ℱ] [StandardBorelSpace ℱ] [Nonempty ℱ]
    [MeasurableSpace L] [StandardBorelSpace L] [Nonempty L]
    (ρ : Measure (𝒳 × L)) [IsProbabilityMeasure ρ]
    (κFeat : Kernel 𝒳 ℱ) [IsMarkovKernel κFeat] (κHead : Kernel ℱ L) [IsMarkovKernel κHead] :
    let P := stochasticDNNLaw ρ κFeat κHead
    condMutualInfoRV (fun ω ↦ ω.1.1.1) (fun ω ↦ ω.2) (fun ω ↦ ω.1.1.2) P ≤
      condMutualInfoRV (fun ω ↦ ω.1.1.1) (fun ω ↦ ω.1.2) (fun ω ↦ ω.1.1.2) P := by
  intro P
  exact condMutualInfoRV_le_of_condMutualInfoRV_eq_zero measurable_fst.fst.fst.aemeasurable
    measurable_fst.snd.aemeasurable measurable_snd.aemeasurable
    measurable_fst.fst.snd.aemeasurable <|
    condMutualInfoRV_compProd_eq_zero_of_factor
      (ρ ⊗ₘ Kernel.comap κFeat (Prod.fst : 𝒳 × L → 𝒳) measurable_fst)
      (Kernel.comap κHead (Prod.snd : (𝒳 × L) × ℱ → ℱ) measurable_snd)
      (Kernel.comap κHead (Prod.fst : ℱ × L → ℱ) measurable_fst)
      measurable_fst.fst (measurable_snd.prodMk measurable_fst.snd) fun _ ↦ rfl

end StandardBorelAndStochasticDNN

end Papers.arxiv_2401_08732

end
