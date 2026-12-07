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

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2401_08732.Defs
public import Papers.arxiv_2401_08732.FeatureDataProcessing

import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Non-Vacuity and Strictness Witnesses for Feature Data Processing

Explicit finite and continuous Euclidean Gaussian-mixture witnesses demonstrating non-vacuity and
strict data-processing gap in `arXiv:2401.08732v1`, formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_08732.exists_strict_lt_proposition_feature_cmi`: 3-class discrete witness
  with a non-injective intermediate feature projection and temperature-softmax head satisfying
  $0 < I(X; \hat{Y} \mid Y) < I(X; \boldsymbol{f}_X \mid Y)$.
* `Papers.arxiv_2401_08732.exists_euclidean_gaussian_relu_softmax_witness`: isotropic 3-class
  Gaussian mixture on `EuclideanSpace ℝ (Fin 2) × Fin 3` with coordinatewise ReLU feature map and
  temperature-softmax head jointly satisfying $0 < \mathrm{CMI}(h \circ \varphi)$,
  $I(X; \hat{Y} \mid Y) \ne 0$, and $I(X; \hat{Y} \mid Y) \le I(X; \boldsymbol{f}_X \mid Y)$.

## Source correspondence

In `main.tex` (`arXiv:2401.08732v1`): Section 3.2
(`main.tex:161-165`), Section 5, `\label{eq:prop}` (`main.tex:358-360`), Appendix A.5
(`\label{app:prop}`, `main.tex:677-696`), and Appendix A.6 (`\label{app:synthetic}`,
`main.tex:710-713`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08732

open Convexity InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

section PrivateMeasureHelpers

private lemma measureReal_eq_sum_singleton' {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (P : Measure Ω) [IsFiniteMeasure P] (s : Set Ω)
    [DecidablePred (· ∈ s)] :
    P.real s = ∑ ω : Ω, if ω ∈ s then P.real {ω} else 0 := by
  have hs : s = ↑(Finset.univ.filter (· ∈ s)) := by ext ω; simp
  conv_lhs => rw [hs]
  rw [Measure.real, ← sum_measure_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _, Finset.sum_filter]
  rfl

private lemma modelPredictionLaw_real_fst_preimage' {𝒳 L : Type*} [MeasurableSpace 𝒳] [Fintype 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace L] [Fintype L] [MeasurableSingletonClass L]
    (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] (f : 𝒳 → StdSimplex ℝ L)
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) (s : Set (𝒳 × L))
    [DecidablePred (· ∈ s)] :
    (modelPredictionLaw ρ f hf).real (Prod.fst ⁻¹' s) =
      ∑ z : 𝒳 × L, if z ∈ s then ρ.real {z} else 0 := by
  rw [Measure.real, ← Measure.map_apply measurable_fst (Set.Finite.measurableSet (Set.toFinite s)),
    ← Measure.fst, fst_modelPredictionLaw, ← Measure.real, measureReal_eq_sum_singleton']

private lemma modelPredictionLaw_real_fst_inter_predicted' {𝒳 L : Type*} [MeasurableSpace 𝒳]
    [Fintype 𝒳] [MeasurableSingletonClass 𝒳] [MeasurableSpace L] [Fintype L]
    [MeasurableSingletonClass L] (ρ : Measure (𝒳 × L)) [IsProbabilityMeasure ρ]
    (f : 𝒳 → StdSimplex ℝ L) (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c)
    (s : Set (𝒳 × L)) [DecidablePred (· ∈ s)] (c : L) :
    (modelPredictionLaw ρ f hf).real (Prod.fst ⁻¹' s ∩ modelPredictedRV ⁻¹' {c}) =
      ∑ z : 𝒳 × L, if z ∈ s then ρ.real {z} * (f z.1).weights c else 0 := by
  classical
  rw [measureReal_eq_sum_singleton', Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ⟨x, y⟩ _ ↦ ?_
  rw [Finset.sum_eq_single c]
  · by_cases hz : (x, y) ∈ s <;> simp [hz]
  · intro c' _ hc'; simp [hc']
  · intro hc; exact absurd (Finset.mem_univ c) hc

end PrivateMeasureHelpers

section NonVacuityAndStrictnessWitnesses

/-- Multi-class strictness witness for the feature data-processing inequality: there exist a
3-class joint distribution $\rho$ on $\mathrm{Fin}\,4 \times \mathrm{Fin}\,3$ assigning positive
probability to every class, a non-injective feature projection
$\varphi : \mathrm{Fin}\,4 \to \mathrm{Fin}\,3$, and a temperature-softmax head
$h : \mathrm{Fin}\,3 \to \Delta^{\mathrm{Fin}\,3}$ such that
$0 < I(X; \hat{Y} \mid Y) < I(X; \boldsymbol{f}_X \mid Y)$. -/
theorem exists_strict_lt_proposition_feature_cmi :
    ∃ (ρ : Measure (Fin 4 × Fin 3)) (_ : IsProbabilityMeasure ρ)
      (φ : Fin 4 → Fin 3) (hφ : Measurable φ)
      (h : Fin 3 → StdSimplex ℝ (Fin 3)) (hh : ∀ c : Fin 3, Measurable fun u ↦ (h u).weights c),
      let P := modelPredictionLaw ρ (h ∘ φ) fun c ↦ (hh c).comp hφ
      (¬ Function.Injective φ) ∧ (∀ y : Fin 3, 0 < ρ.snd.real {y}) ∧
      0 < condMutualInfoRVReal modelInputRV modelPredictedRV modelTrueLabelRV P ∧
      condMutualInfoRVReal modelInputRV modelPredictedRV modelTrueLabelRV P <
        condMutualInfoRVReal modelInputRV (modelFeatureRV φ) modelTrueLabelRV P := by
  classical
  let w : Fin 4 × Fin 3 → ℝ≥0∞ := fun z ↦
    if z = (0, 0) ∨ z = (1, 0) ∨ z = (2, 1) ∨ z = (3, 2) then (4 : ℝ≥0∞)⁻¹ else 0
  have hw_sum : ∑ z : Fin 4 × Fin 3, w z = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, w, Prod.mk.injEq, Fin.reduceEq, and_self,
      and_false, false_and, or_false, false_or, ↓reduceIte, add_zero, zero_add]
    exact (by ring : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ + 4⁻¹ + 4⁻¹ = 4 * 4⁻¹).trans
      (ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
  let ρ : Measure (Fin 4 × Fin 3) := (PMF.ofFintype w hw_sum).toMeasure
  have hρ_prob : IsProbabilityMeasure ρ := inferInstance
  have hρ_real : ∀ (x : Fin 4) (y : Fin 3), ρ.real {(x, y)} =
      if (x, y) = (0, 0) ∨ (x, y) = (1, 0) ∨ (x, y) = (2, 1) ∨ (x, y) = (3, 2)
      then (1 / 4 : ℝ) else 0 := fun x y ↦ by
    rw [Measure.real, (PMF.ofFintype w hw_sum).toMeasure_apply_singleton (x, y)
      (measurableSet_singleton _), PMF.ofFintype_apply]; dsimp [w]; split_ifs <;> norm_num
  let φ : Fin 4 → Fin 3 := fun x ↦ ⟨min x.val 2, by omega⟩
  have hφ : Measurable φ := Measurable.of_discrete
  let logits : Fin 3 → Fin 3 → ℝ := fun u c ↦ if u = c then 1 else 0
  let h : Fin 3 → StdSimplex ℝ (Fin 3) := tempSoftmax 1 logits
  have hh : ∀ c : Fin 3, Measurable fun u ↦ (h u).weights c := fun _ ↦ Measurable.of_discrete
  refine ⟨ρ, hρ_prob, φ, hφ, h, hh, ?_⟩
  dsimp only; set P := modelPredictionLaw ρ (h ∘ φ) fun c ↦ (hh c).comp hφ
  have hnot_inj : ¬ Function.Injective φ := fun hinj ↦
    absurd (hinj (show φ 2 = φ 3 by decide)) (by decide)
  have hsnd_pos : ∀ y : Fin 3, 0 < ρ.snd.real {y} := fun y ↦ by
    rw [Measure.real, Measure.snd_apply (measurableSet_singleton y), ← Measure.real,
      measureReal_eq_sum_singleton']
    fin_cases y <;> simp [Fintype.sum_prod_type, Fin.sum_univ_four, hρ_real]
  have hh01_ne : (h 0).weights 0 ≠ (h 1).weights 0 := by
    simp only [h, weights_tempSoftmax_apply, logits, Fin.sum_univ_three, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, div_one, Real.exp_zero]
    have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 zero_lt_one
    intro heq; rw [div_eq_div_iff (by linarith) (by linarith)] at heq; nlinarith
  have hp00 : P.real (Prod.fst ⁻¹' {z : Fin 4 × Fin 3 | z.2 = 0} ∩ modelPredictedRV ⁻¹' {0}) =
      (1 / 4 : ℝ) * (h 0).weights 0 + (1 / 4 : ℝ) * (h 1).weights 0 := by
    rw [modelPredictionLaw_real_fst_inter_predicted']
    simp [Fintype.sum_prod_type, Fin.sum_univ_four, hρ_real, φ]
  have hcmi_pos : 0 < condMutualInfoRVReal modelInputRV modelPredictedRV modelTrueLabelRV P := by
    refine lt_of_le_of_ne (condMutualInfoRVReal_nonneg measurable_modelInputRV.aemeasurable
      measurable_modelPredictedRV.aemeasurable measurable_modelTrueLabelRV.aemeasurable)
      fun hzero ↦ hh01_ne ?_
    have hprod := (condMutualInfoRVReal_eq_zero_iff measurable_modelInputRV.aemeasurable
      measurable_modelPredictedRV.aemeasurable measurable_modelTrueLabelRV.aemeasurable).1
      hzero.symm 0 0 0
    have hp1 : P.real (modelInputRV ⁻¹' {(0 : Fin 4)} ∩
        (modelPredictedRV ⁻¹' {(0 : Fin 3)} ∩ modelTrueLabelRV ⁻¹' {(0 : Fin 3)})) =
        (1 / 4 : ℝ) * (h 0).weights 0 := by
      rw [show modelInputRV ⁻¹' {(0 : Fin 4)} ∩
          (modelPredictedRV ⁻¹' {(0 : Fin 3)} ∩ modelTrueLabelRV ⁻¹' {(0 : Fin 3)}) =
          {((0, 0), 0)} by ext ⟨⟨x, y⟩, c⟩; simp; tauto,
        modelPredictionLaw_real_singleton, hρ_real]; simp [φ]
    have hp2 : P.real (modelTrueLabelRV ⁻¹' {(0 : Fin 3)}) = 1 / 2 := by
      rw [show modelTrueLabelRV ⁻¹' {(0 : Fin 3)} =
          (Prod.fst ⁻¹' {z : Fin 4 × Fin 3 | z.2 = 0} : Set ((Fin 4 × Fin 3) × Fin 3)) by
        ext; simp, modelPredictionLaw_real_fst_preimage']
      simp [Fintype.sum_prod_type, Fin.sum_univ_four, hρ_real]; norm_num
    have hp3 : P.real (modelInputRV ⁻¹' {(0 : Fin 4)} ∩ modelTrueLabelRV ⁻¹' {(0 : Fin 3)}) =
        1 / 4 := by
      rw [show modelInputRV ⁻¹' {(0 : Fin 4)} ∩ modelTrueLabelRV ⁻¹' {(0 : Fin 3)} =
          (Prod.fst ⁻¹' {(0, 0)} : Set ((Fin 4 × Fin 3) × Fin 3)) by ext ⟨⟨x, y⟩, c⟩; simp,
        modelPredictionLaw_real_fst_preimage']
      simp [hρ_real]
    have hp4 : P.real (modelPredictedRV ⁻¹' {(0 : Fin 3)} ∩ modelTrueLabelRV ⁻¹' {(0 : Fin 3)}) =
        (1 / 4 : ℝ) * (h 0).weights 0 + (1 / 4 : ℝ) * (h 1).weights 0 := by
      rw [show modelPredictedRV ⁻¹' {(0 : Fin 3)} ∩ modelTrueLabelRV ⁻¹' {(0 : Fin 3)} =
          Prod.fst ⁻¹' {z : Fin 4 × Fin 3 | z.2 = 0} ∩ modelPredictedRV ⁻¹' {0} by
        ext; simp [and_comm]]
      exact hp00
    rw [hp1, hp2, hp3, hp4] at hprod; linarith
  have hfeat_zero : condEntropyRVReal modelInputRV
      (fun ω ↦ (modelFeatureRV φ ω, modelTrueLabelRV ω)) P = 0 := by
    rw [condEntropyRVReal_eq_zero_iff_measureReal measurable_modelInputRV.aemeasurable
      ((measurable_modelFeatureRV hφ).prodMk measurable_modelTrueLabelRV).aemeasurable]
    rintro ⟨u, y⟩ _
    let g : Fin 3 × Fin 3 → Fin 4 := fun q ↦
      if q = (0, 0) then 0 else if q = (1, 0) then 1 else if q = (2, 1) then 2 else 3
    refine ⟨g (u, y), ?_⟩
    rw [measureReal_eq_sum_singleton', measureReal_eq_sum_singleton']
    refine Finset.sum_congr rfl fun ⟨⟨x, y'⟩, c⟩ _ ↦ ?_
    by_cases hmem : (x, y') = (0, 0) ∨ (x, y') = (1, 0) ∨ (x, y') = (2, 1) ∨ (x, y') = (3, 2)
    · rcases hmem with h0 | h0 | h0 | h0 <;>
        (rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩; fin_cases u <;> fin_cases y <;> simp [g, φ])
    · have hzero_wt : P.real {((x, y'), c)} = 0 := by
        rw [modelPredictionLaw_real_singleton, hρ_real,
          ite_eq_right_iff.mpr fun hm ↦ absurd hm hmem, zero_mul]
      simp [hzero_wt]
  have hout_pos : 0 < condEntropyRVReal modelInputRV
      (fun ω ↦ (modelPredictedRV ω, modelTrueLabelRV ω)) P := by
    refine lt_of_le_of_ne (condEntropyRVReal_nonneg modelInputRV
      (fun ω ↦ (modelPredictedRV ω, modelTrueLabelRV ω)) P) fun hzero ↦ ?_
    have hp0_pos : 0 < (h 0).weights 0 := weights_tempSoftmax_pos 1 logits 0 0
    have hp1_pos : 0 < (h 1).weights 0 := weights_tempSoftmax_pos 1 logits 1 0
    have hsum00 : P.real ((fun ω ↦ (modelPredictedRV ω, modelTrueLabelRV ω)) ⁻¹' {(0, 0)}) =
        (1 / 4 : ℝ) * (h 0).weights 0 + (1 / 4 : ℝ) * (h 1).weights 0 := by
      rw [show ((fun ω : (Fin 4 × Fin 3) × Fin 3 ↦
          (modelPredictedRV ω, modelTrueLabelRV ω)) ⁻¹' {(0, 0)}) =
          Prod.fst ⁻¹' {z : Fin 4 × Fin 3 | z.2 = 0} ∩ modelPredictedRV ⁻¹' {0} by
        ext; simp [and_comm]]
      exact hp00
    obtain ⟨x, hx⟩ := (condEntropyRVReal_eq_zero_iff_measureReal
      measurable_modelInputRV.aemeasurable
      (measurable_modelPredictedRV.prodMk measurable_modelTrueLabelRV).aemeasurable).1
      hzero.symm (0, 0) (by rw [hsum00]; linarith)
    rw [hsum00, measureReal_eq_sum_singleton', Fintype.sum_prod_type] at hx
    fin_cases x <;> simp [Fintype.sum_prod_type, Fin.sum_univ_three, P, hρ_real, φ] at hx <;>
      linarith
  exact ⟨hnot_inj, hsnd_pos, hcmi_pos, by
    linarith [dnn_cmi_output_eq_condEntropy_sub ρ hφ hh,
      dnn_cmi_feature_eq_condEntropy_sub ρ hφ hh, hfeat_zero, hout_pos]⟩

/-- Euclidean Gaussian-mixture ReLU + temperature-softmax witness on
$\mathcal{X} = \mathcal{F} = \mathbb{R}^2$ and $L = \mathrm{Fin}\,3$: a uniform 3-class isotropic
Gaussian mixture $\rho$, coordinatewise ReLU feature map $\varphi$, and temperature-softmax head
$h$ jointly satisfy $0 < \mathrm{CMI}(h \circ \varphi)$,
$I(X; \hat{Y} \mid Y) \ne 0$, and
$I(X; \hat{Y} \mid Y) \le I(X; \boldsymbol{f}_X \mid Y)$. -/
theorem exists_euclidean_gaussian_relu_softmax_witness :
    ∃ (ρ : Measure (EuclideanSpace ℝ (Fin 2) × Fin 3)) (_ : IsProbabilityMeasure ρ)
      (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (hφ : Measurable φ)
      (h : EuclideanSpace ℝ (Fin 2) → StdSimplex ℝ (Fin 3))
      (hh : ∀ c : Fin 3, Measurable fun u ↦ (h u).weights c),
      let P := modelPredictionLaw ρ (h ∘ φ) fun c ↦ (hh c).comp hφ
      (∃ μMean : Fin 3 → EuclideanSpace ℝ (Fin 2),
        ρ = ∑ k : Fin 3,
          (3 : ℝ≥0∞)⁻¹ • ((multivariateGaussian (μMean k) 1).prod (Measure.dirac k))) ∧
      (∀ (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), φ x i = max 0 (x i)) ∧
      (∃ logits : EuclideanSpace ℝ (Fin 2) → Fin 3 → ℝ,
        Continuous logits ∧ h = tempSoftmax 1 logits) ∧
      0 < modelCMI ρ (h ∘ φ) ∧
      condMutualInfoRV modelInputRV modelPredictedRV modelTrueLabelRV P ≠ 0 ∧
      condMutualInfoRV modelInputRV modelPredictedRV modelTrueLabelRV P ≤
        condMutualInfoRV modelInputRV (modelFeatureRV φ) modelTrueLabelRV P := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let μMean : Fin 3 → E2 := fun
    | 0 => 0
    | 1 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 1]
    | 2 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, -1]
  let γ : Fin 3 → Measure E2 := fun k ↦ multivariateGaussian (μMean k) 1
  have hγ_prob : ∀ k : Fin 3, IsProbabilityMeasure (γ k) := fun k ↦ by dsimp [γ]; infer_instance
  have hγ0_open_pos : ∀ {U : Set E2}, IsOpen U → U.Nonempty → 0 < γ 0 U := by
    rintro U hU ⟨x, hx⟩
    have hsupp : x ∈ (stdGaussian E2).support := by
      rw [TauCeti.Probability.support_stdGaussian E2]; exact mem_univ x
    rw [show γ 0 = stdGaussian E2 from multivariateGaussian_zero_one]
    rw [Measure.support_eq_forall_isOpen] at hsupp; exact hsupp U hx hU
  let ins : Fin 3 → E2 → E2 × Fin 3 := fun k x ↦ (x, k)
  have hins_meas : ∀ k : Fin 3, Measurable (ins k) := fun _ ↦ measurable_id.prodMk measurable_const
  let ν : Fin 3 → Measure (E2 × Fin 3) := fun k ↦ (3 : ℝ≥0∞)⁻¹ • ((γ k).prod (Measure.dirac k))
  have hν_map : ∀ k : Fin 3, ν k = (3 : ℝ≥0∞)⁻¹ • ((γ k).map (ins k)) := fun k ↦ by
    dsimp [ν, ins]; rw [Measure.prod_dirac]
  have hν_apply : ∀ (k : Fin 3) {s : Set (E2 × Fin 3)}, MeasurableSet s →
      ν k s = (3 : ℝ≥0∞)⁻¹ * (γ k) {x : E2 | (x, k) ∈ s} := fun k s hs ↦ by
    rw [hν_map k, smul_apply, smul_eq_mul, Measure.map_apply (hins_meas k) hs]; rfl
  let ρ : Measure (E2 × Fin 3) := ∑ k : Fin 3, ν k
  have hρ_sum : ρ = ν 0 + ν 1 + ν 2 := by dsimp [ρ]; rw [Fin.sum_univ_three]
  have hρ_apply : ∀ {s : Set (E2 × Fin 3)}, MeasurableSet s → ρ s = ν 0 s + ν 1 s + ν 2 s :=
    fun _ ↦ by rw [hρ_sum]; simp
  have hρ_prob : IsProbabilityMeasure ρ := ⟨by
    rw [hρ_apply MeasurableSet.univ, hν_apply 0 MeasurableSet.univ,
      hν_apply 1 MeasurableSet.univ, hν_apply 2 MeasurableSet.univ]
    simp only [mem_univ, Set.ofPred_true, measure_univ, mul_one]
    exact (by ring : (3 : ℝ≥0∞)⁻¹ + 3⁻¹ + 3⁻¹ = 3 * 3⁻¹).trans
      (ENNReal.mul_inv_cancel (by norm_num) (by norm_num))⟩
  let φ : E2 → E2 := fun x ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm fun i ↦ max 0 (x i)
  have hφ_cont : Continuous φ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp <| continuous_pi fun i ↦
      continuous_const.max ((continuous_apply i).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous)
  have hφ : Measurable φ := hφ_cont.measurable
  let logits : E2 → Fin 3 → ℝ := fun u ↦ fun | 0 => u 0 | 1 => u 1 | 2 => 0
  have hlogits_cont : Continuous logits := continuous_pi fun c ↦ by
    fin_cases c
    · exact (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
    · exact (continuous_apply 1).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
    · exact continuous_const
  let h : E2 → StdSimplex ℝ (Fin 3) := tempSoftmax 1 logits
  have hh_cont : ∀ c : Fin 3, Continuous fun u : E2 ↦ (h u).weights c := fun c ↦ by
    simp only [h, weights_tempSoftmax_apply, div_one, Fin.sum_univ_three]
    have hexp_c : ∀ k : Fin 3, Continuous fun u : E2 ↦ Real.exp (logits u k) :=
      fun k ↦ Real.continuous_exp.comp ((continuous_apply k).comp hlogits_cont)
    exact (hexp_c c).div (((hexp_c 0).add (hexp_c 1)).add (hexp_c 2)) fun u ↦ by
      linarith [Real.exp_pos (logits u 0), Real.exp_pos (logits u 1), Real.exp_pos (logits u 2)]
  have hh : ∀ c : Fin 3, Measurable fun u : E2 ↦ (h u).weights c := fun c ↦ (hh_cont c).measurable
  let f : E2 → StdSimplex ℝ (Fin 3) := h ∘ φ
  have hf_cont : ∀ c : Fin 3, Continuous fun x : E2 ↦ (f x).weights c :=
    fun c ↦ (hh_cont c).comp hφ_cont
  let x₁ : E2 := 0
  let x₂ : E2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  have hexp2 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
  have hfx1 : (f x₁).weights 0 = 1 / 3 := by
    have hφ0 : φ x₁ = 0 := by ext i; simp [φ, x₁]
    simp [f, h, hφ0, logits, Fin.sum_univ_three]; norm_num
  have hfx2 : 9 / 20 < (f x₂).weights 0 := by
    have hφ2_0 : φ x₂ 0 = 1 := by simp [φ, x₂]
    have hφ2_1 : φ x₂ 1 = 0 := by simp [φ, x₂]
    simp only [f, Function.comp_apply, h, weights_tempSoftmax_apply, logits, Fin.sum_univ_three,
      Fin.isValue, div_one, hφ2_0, hφ2_1, Real.exp_zero]
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hρ_snd : ∀ y : Fin 3, ρ.snd {y} = (3 : ℝ≥0∞)⁻¹ := fun y ↦ by
    have hs : MeasurableSet (Prod.snd ⁻¹' ({y} : Set (Fin 3)) : Set (E2 × Fin 3)) :=
      measurable_snd (measurableSet_singleton y)
    rw [Measure.snd_apply (measurableSet_singleton y), hρ_apply hs,
      hν_apply 0 hs, hν_apply 1 hs, hν_apply 2 hs]; fin_cases y <;> simp
  have hρ_restrict : ∀ y : Fin 3, ρ.restrict (Prod.snd ⁻¹' ({y} : Set (Fin 3))) = ν y :=
    fun y ↦ Measure.ext fun s hs ↦ by
      have hsi : MeasurableSet (s ∩ Prod.snd ⁻¹' ({y} : Set (Fin 3))) :=
        hs.inter (measurable_snd (measurableSet_singleton y))
      rw [Measure.restrict_apply hs, hρ_apply hsi, hν_apply 0 hsi, hν_apply 1 hsi,
        hν_apply 2 hsi, hν_apply y hs]; fin_cases y <;> simp
  have hf_int_γ : ∀ (y c : Fin 3), Integrable (fun x : E2 ↦ (f x).weights c) (γ y) :=
    fun y c ↦ Integrable.of_bound (hf_cont c).measurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg ((f x).weights_nonneg c)]
        exact (f x).weights_apply_le_one c)
  have h3_pos : 0 < ((3 : ℝ≥0∞)⁻¹).toReal := ENNReal.toReal_pos (by norm_num) (by norm_num)
  have hcentroid_eq : ∀ (y c : Fin 3),
      classCentroid ρ f y c = ∫ x : E2, (f x).weights c ∂(γ y) := fun y c ↦ by
    have hgm : AEStronglyMeasurable (fun z : E2 × Fin 3 ↦ (f z.1).weights c)
        ((γ y).map (ins y)) :=
      ((hf_cont c).measurable.comp measurable_fst).aestronglyMeasurable
    rw [classCentroid_apply_of_ne_zero ρ f (by rw [hρ_snd y]; norm_num) c, hρ_restrict y,
      hν_map y, integral_smul_measure, smul_eq_mul, integral_map (hins_meas y).aemeasurable hgm,
      Measure.real, hρ_snd y, mul_div_cancel_left₀ _ h3_pos.ne']
  have hcentroid_pos : ∀ (y c : Fin 3), 0 < classCentroid ρ f y c := fun y c ↦ by
    rw [hcentroid_eq y c, integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ (f x).weights_nonneg c) (hf_int_γ y c)]
    have hsupp : Function.support (fun x : E2 ↦ (f x).weights c) = univ := Set.ext fun x ↦ by
      simp only [Function.mem_support, mem_univ, iff_true]
      exact (weights_tempSoftmax_pos 1 logits (φ x) c).ne'
    rw [hsupp, measure_univ]; exact zero_lt_one
  have hcentroid_sum : ∀ y : Fin 3, ∑ c : Fin 3, classCentroid ρ f y c = 1 := fun y ↦ by
    simp_rw [hcentroid_eq y, Fin.sum_univ_three]
    have hi01 : Integrable (fun x : E2 ↦ (f x).weights 0 + (f x).weights 1) (γ y) := by
      simpa [Pi.add_def] using (hf_int_γ y 0).add (hf_int_γ y 1)
    rw [← integral_add (hf_int_γ y 0) (hf_int_γ y 1), ← integral_add hi01 (hf_int_γ y 2)]
    have htot : (fun x : E2 ↦ (f x).weights 0 + (f x).weights 1 + (f x).weights 2) =
        fun _ ↦ (1 : ℝ) := funext fun x ↦ by
      have ht := (f x).total_of_fintype; rwa [Fin.sum_univ_three] at ht
    rw [htot, integral_const, probReal_univ, smul_eq_mul, mul_one]
  let qSimplex : Fin 3 → StdSimplex ℝ (Fin 3) := fun y ↦
    { weights := Finsupp.equivFunOnFinite.symm (classCentroid ρ f y)
      nonneg := fun c ↦ by simp [(hcentroid_pos y c).le]
      total := by rw [Finsupp.sum_fintype _ _ (by simp)]; simpa using hcentroid_sum y }
  have hq_w : ∀ (y c : Fin 3), (qSimplex y).weights c = classCentroid ρ f y c :=
    fun y c ↦ by simp [qSimplex]
  have hkl_nonneg : ∀ z : E2 × Fin 3, 0 ≤ simplexKLDiv (f z.1) (qSimplex z.2) := fun z ↦
    simplexKLDiv_nonneg fun c hc ↦ absurd (hq_w z.2 c ▸ hc) (hcentroid_pos z.2 c).ne'
  have hkl_le : ∀ (k : Fin 3) (x : E2),
      ‖simplexKLDiv (f x) (qSimplex k)‖ ≤ ∑ c : Fin 3, |Real.log (classCentroid ρ f k c)| :=
    fun k x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hkl_nonneg (x, k))]
      have hdecomp := simplexCrossEntropy_eq_add_simplexKLDiv (p := f x) (q := qSimplex k)
        fun c hc ↦ absurd (hq_w k c ▸ hc) (hcentroid_pos k c).ne'
      have hce_le : simplexCrossEntropy (f x) (qSimplex k) ≤
          ∑ c : Fin 3, |Real.log (classCentroid ρ f k c)| := by
        rw [simplexCrossEntropy_def]; refine Finset.sum_le_sum fun c _ ↦ ?_
        rw [hq_w k c]
        calc -(f x).weights c * Real.log (classCentroid ρ f k c)
          _ ≤ |-(f x).weights c * Real.log (classCentroid ρ f k c)| := le_abs_self _
          _ = (f x).weights c * |Real.log (classCentroid ρ f k c)| := by
              rw [abs_mul, abs_neg, abs_of_nonneg ((f x).weights_nonneg c)]
          _ ≤ 1 * |Real.log (classCentroid ρ f k c)| :=
              mul_le_mul_of_nonneg_right ((f x).weights_apply_le_one c) (abs_nonneg _)
          _ = |Real.log (classCentroid ρ f k c)| := one_mul _
      linarith [simplexEntropy_nonneg (f x)]
  have hkl_meas : Measurable fun z : E2 × Fin 3 ↦ simplexKLDiv (f z.1) (qSimplex z.2) := by
    simp_rw [simplexKLDiv_eq_sum]
    refine Finset.measurable_sum _ fun c _ ↦ ((hf_cont c).measurable.comp measurable_fst).mul ?_
    exact Real.measurable_log.comp (((hf_cont c).measurable.comp measurable_fst).div
      ((Measurable.of_discrete (f := fun y : Fin 3 ↦ (qSimplex y).weights c)).comp measurable_snd))
  have hν_int : ∀ k : Fin 3, Integrable (fun x : E2 ↦ simplexKLDiv (f x) (qSimplex k)) (γ k) ∧
      Integrable (fun z : E2 × Fin 3 ↦ simplexKLDiv (f z.1) (qSimplex z.2)) (ν k) ∧
        (∫ z, simplexKLDiv (f z.1) (qSimplex z.2) ∂(ν k)) =
          ((3 : ℝ≥0∞)⁻¹).toReal * ∫ x : E2, simplexKLDiv (f x) (qSimplex k) ∂(γ k) := fun k ↦ by
    have hgk : Integrable (fun x : E2 ↦ simplexKLDiv (f x) (qSimplex k)) (γ k) :=
      Integrable.of_bound (hkl_meas.comp (hins_meas k)).aestronglyMeasurable
        (∑ c : Fin 3, |Real.log (classCentroid ρ f k c)|) (Filter.Eventually.of_forall (hkl_le k))
    have hmap := (integrable_map_measure hkl_meas.aestronglyMeasurable
      (hins_meas k).aemeasurable).2 hgk
    rw [hν_map k]
    exact ⟨hgk, hmap.smul_measure (by norm_num), by
      rw [integral_smul_measure, smul_eq_mul,
        integral_map (hins_meas k).aemeasurable hkl_meas.aestronglyMeasurable]⟩
  have hcmi_model_pos : 0 < modelCMI ρ f := by
    have hkl_eq : ∀ z : E2 × Fin 3, discreteKLDiv (f z.1).weights (classCentroid ρ f z.2) =
        simplexKLDiv (f z.1) (qSimplex z.2) := fun z ↦ by
      rw [simplexKLDiv_def, show (⇑(qSimplex z.2).weights : Fin 3 → ℝ) = classCentroid ρ f z.2 from
        funext (hq_w z.2)]
    rw [modelCMI_def]; simp_rw [hkl_eq]
    obtain ⟨hγ0_i, hi0, hv0⟩ := hν_int 0
    obtain ⟨_, hi1, hv1⟩ := hν_int 1; obtain ⟨_, hi2, hv2⟩ := hν_int 2
    rw [hρ_sum, integral_add_measure (hi0.add_measure hi1) hi2,
      integral_add_measure hi0 hi1, hv0, hv1, hv2]
    have hnn1 : 0 ≤ ((3 : ℝ≥0∞)⁻¹).toReal * ∫ x : E2, simplexKLDiv (f x) (qSimplex 1) ∂(γ 1) :=
      mul_nonneg ENNReal.toReal_nonneg (integral_nonneg fun x ↦ hkl_nonneg (x, 1))
    have hnn2 : 0 ≤ ((3 : ℝ≥0∞)⁻¹).toReal * ∫ x : E2, simplexKLDiv (f x) (qSimplex 2) ∂(γ 2) :=
      mul_nonneg ENNReal.toReal_nonneg (integral_nonneg fun x ↦ hkl_nonneg (x, 2))
    have hpos0 : 0 < ∫ x : E2, simplexKLDiv (f x) (qSimplex 0) ∂(γ 0) := by
      rw [integral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall fun x ↦ hkl_nonneg (x, 0)) hγ0_i]
      have hterm_c : ∀ c : Fin 3, Continuous fun x : E2 ↦
          (f x).weights c * Real.log ((f x).weights c / (qSimplex 0).weights c) := fun c ↦
        (hf_cont c).mul <| Continuous.log
          ((hf_cont c).div continuous_const fun _ ↦ hq_w 0 c ▸ (hcentroid_pos 0 c).ne')
          fun x ↦ div_ne_zero (weights_tempSoftmax_pos 1 logits (φ x) c).ne'
            (hq_w 0 c ▸ (hcentroid_pos 0 c).ne')
      have hcont0 : Continuous fun x : E2 ↦ simplexKLDiv (f x) (qSimplex 0) := by
        simp_rw [simplexKLDiv_eq_sum, Fin.sum_univ_three]
        exact ((hterm_c 0).add (hterm_c 1)).add (hterm_c 2)
      have hne_supp : (Function.support fun x : E2 ↦ simplexKLDiv (f x) (qSimplex 0)).Nonempty := by
        by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
        have hall : ∀ x : E2, f x = qSimplex 0 := fun x ↦ by
          refine (simplexKLDiv_eq_zero_iff fun c hc ↦
            absurd (hq_w 0 c ▸ hc) (hcentroid_pos 0 c).ne').1 ?_
          by_contra hne
          have hmem : x ∈ Function.support fun z : E2 ↦ simplexKLDiv (f z) (qSimplex 0) := hne
          rwa [hemp] at hmem
        linarith [show (f x₁).weights 0 = (f x₂).weights 0 by rw [hall x₁, hall x₂]]
      exact hγ0_open_pos (isOpen_ne_fun hcont0 continuous_const) hne_supp
    nlinarith
  set hf : ∀ c : Fin 3, Measurable fun x : E2 ↦ (f x).weights c := fun c ↦ (hh c).comp hφ
  set P := modelPredictionLaw ρ f hf
  have hcmi_rv_ne : condMutualInfoRV modelInputRV modelPredictedRV modelTrueLabelRV P ≠ 0 := by
    intro hcmi0
    let ψQ : (E2 × Fin 3) × Fin 3 → Fin 3 × (E2 × Fin 3) := fun ω ↦ (ω.1.2, (ω.1.1, ω.2))
    have hψQ : Measurable ψQ := measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd)
    have hψQ_eq : (fun ω : (E2 × Fin 3) × Fin 3 ↦
        (modelTrueLabelRV ω, (modelInputRV ω, modelPredictedRV ω))) = ψQ := funext fun ω ↦ by
      simp [ψQ]
    let Q := P.map ψQ
    have hQ_fst : Q.fst = ρ.snd := by
      change (P.map ψQ).map Prod.fst = ρ.snd
      rw [Measure.map_map measurable_fst hψQ]
      change P.map (Prod.snd ∘ Prod.fst) = ρ.snd
      rw [← Measure.map_map measurable_snd measurable_fst]
      change P.fst.snd = ρ.snd; rw [fst_modelPredictionLaw]
    let η : Kernel (Fin 3) (E2 × Fin 3) :=
      { toFun := fun k ↦ γ k ⊗ₘ classifierKernel f hf, measurable' := Measurable.of_discrete }
    have hη_markov : IsMarkovKernel η := ⟨fun k ↦ by dsimp [η]; infer_instance⟩
    have hQ_comp : Q = Q.fst ⊗ₘ η := by
      ext s hs
      rw [Measure.map_apply hψQ hs, show P = _ from modelPredictionLaw_def ρ f hf,
        Measure.compProd_apply (hψQ hs), hQ_fst, Measure.compProd_apply hs]
      conv_rhs => rw [lintegral_fintype, Fin.sum_univ_three]
      let κc : Kernel (E2 × Fin 3) (Fin 3) :=
        Kernel.comap (classifierKernel f hf) Prod.fst measurable_fst
      let gQ : E2 × Fin 3 → ℝ≥0∞ := fun z ↦ κc z (Prod.mk z ⁻¹' (ψQ ⁻¹' s))
      have hgQ : Measurable gQ := Kernel.measurable_kernel_prodMk_left (hψQ hs)
      have hν_lint : ∀ k : Fin 3, ∫⁻ z, gQ z ∂(ν k) = η k (Prod.mk k ⁻¹' s) * ρ.snd {k} :=
        fun k ↦ by
          rw [hν_map k, lintegral_smul_measure, smul_eq_mul, lintegral_map hgQ (hins_meas k),
            hρ_snd k, mul_comm]
          congr 1; dsimp [η]; rw [Measure.compProd_apply (measurable_prodMk_left hs)]; rfl
      change ∫⁻ z, gQ z ∂ρ = _
      conv_lhs => rw [hρ_sum]
      rw [lintegral_add_measure, lintegral_add_measure, hν_lint 0, hν_lint 1, hν_lint 2]
    have hae := eq_condKernel_of_measure_eq_compProd η hQ_comp
    rw [condMutualInfoRV_def, hψQ_eq] at hcmi0
    have h0_sum : ∑ k : Fin 3, mutualInfo (η k) * Q.fst {k} = 0 := by
      rw [← lintegral_fintype]
      exact (lintegral_congr_ae (hae.mono fun k hk ↦ by rw [hk])).trans hcmi0
    have h0_term : mutualInfo (η 0) * Q.fst {0} = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ zero_le).1 h0_sum 0 (Finset.mem_univ 0)
    have hmi0 : mutualInfo (η 0) = 0 :=
      (mul_eq_zero.1 h0_term).resolve_right (by rw [hQ_fst, hρ_snd 0]; norm_num)
    let M : Measure (E2 × Fin 3) := η 0
    have hM_prob : IsProbabilityMeasure M := hη_markov.isProbabilityMeasure 0
    have hM_prod : M = M.fst.prod M.snd := mutualInfo_eq_zero_iff.1 hmi0
    have hM_fst : M.fst = γ 0 := Measure.fst_compProd (γ 0) (classifierKernel f hf)
    have hM_rect : ∀ {A : Set E2}, MeasurableSet A →
        ∫⁻ x in A, ENNReal.ofReal ((f x).weights 0) ∂(γ 0) = γ 0 A * M.snd {0} := fun {A} hA ↦ by
      have hprod_eq : M (A ×ˢ ({0} : Set (Fin 3))) = γ 0 A * M.snd {0} := by
        conv_lhs => rw [hM_prod]; rw [Measure.prod_prod, hM_fst]
      rw [← hprod_eq]; dsimp [M, η]
      rw [Measure.compProd_apply (hA.prod (measurableSet_singleton 0)), ← lintegral_indicator hA]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ A
      · simp [hx, show Prod.mk x ⁻¹' (A ×ˢ ({0} : Set (Fin 3))) = {0} by ext; simp [hx]]
      · simp [hx, show Prod.mk x ⁻¹' (A ×ˢ ({0} : Set (Fin 3))) = ∅ by ext; simp [hx]]
    let A₁ : Set E2 := {x : E2 | (f x).weights 0 < 2 / 5}
    let A₂ : Set E2 := {x : E2 | 9 / 20 < (f x).weights 0}
    have hA₁_open : IsOpen A₁ := isOpen_lt (hf_cont 0) continuous_const
    have hA₂_open : IsOpen A₂ := isOpen_lt continuous_const (hf_cont 0)
    have hA₁_pos : 0 < (γ 0 A₁).toReal := ENNReal.toReal_pos
      (hγ0_open_pos hA₁_open ⟨x₁, by dsimp [A₁]; linarith⟩).ne' (measure_ne_top _ _)
    have hA₂_pos : 0 < (γ 0 A₂).toReal := ENNReal.toReal_pos
      (hγ0_open_pos hA₂_open ⟨x₂, hfx2⟩).ne' (measure_ne_top _ _)
    have hle1 : γ 0 A₁ * M.snd {0} ≤ γ 0 A₁ * ENNReal.ofReal (2 / 5) := by
      rw [← hM_rect hA₁_open.measurableSet]
      refine (setLIntegral_mono' hA₁_open.measurableSet fun x hx ↦
        ENNReal.ofReal_le_ofReal hx.le).trans_eq ?_
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, mul_comm]
    have hle2 : γ 0 A₂ * ENNReal.ofReal (9 / 20) ≤ γ 0 A₂ * M.snd {0} := by
      rw [← hM_rect hA₂_open.measurableSet]
      calc γ 0 A₂ * ENNReal.ofReal (9 / 20)
        _ = ENNReal.ofReal (9 / 20) * γ 0 A₂ := mul_comm _ _
        _ = ∫⁻ _ in A₂, ENNReal.ofReal (9 / 20) ∂(γ 0) := by
            rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
        _ ≤ ∫⁻ x in A₂, ENNReal.ofReal ((f x).weights 0) ∂(γ 0) :=
            setLIntegral_mono' hA₂_open.measurableSet fun x hx ↦ ENNReal.ofReal_le_ofReal hx.le
    have hr1 : (γ 0 A₁).toReal * (M.snd {0}).toReal ≤ (γ 0 A₁).toReal * (2 / 5) := by
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 5)] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top) hle1
    have hr2 : (γ 0 A₂).toReal * (9 / 20) ≤ (γ 0 A₂).toReal * (M.snd {0}).toReal := by
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 9 / 20)] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) hle2
    linarith [le_of_mul_le_mul_left hr1 hA₁_pos, le_of_mul_le_mul_left hr2 hA₂_pos]
  exact ⟨ρ, hρ_prob, φ, hφ, h, hh, ⟨μMean, rfl⟩, fun _ _ ↦ rfl, ⟨logits, hlogits_cont, rfl⟩,
    hcmi_model_pos, hcmi_rv_ne, proposition_feature_cmi ρ hφ hh⟩

end NonVacuityAndStrictnessWitnesses

end Papers.arxiv_2401_08732

end
