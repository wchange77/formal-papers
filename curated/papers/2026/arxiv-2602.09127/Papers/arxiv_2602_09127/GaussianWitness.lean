module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei You, "Epistemic Throughput: Fundamental
   Limits of Attention-Constrained Inference", arXiv:2602.09127 (v1),
   https://arxiv.org/abs/2602.09127v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2602_09127.Achievability

import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Probability.Distributions.Bernoulli
import Papers.arxiv_2602_09127.Defs
import Papers.arxiv_2602_09127.InformationTools
import Papers.arxiv_2602_09127.OrderQuantiles
import Papers.arxiv_2602_09127.SigmoidKLBounds
import Papers.arxiv_2602_09127.TailLeverage
import Papers.arxiv_2602_09127.WeakScreening
import TauCeti.Probability.Distributions.Bernoulli.Measurability

/-!
# Non-Vacuity of Weak-Screening Families on Standard Normal Scores

Concrete construction of a `WeakScreeningFamily Bool ℝ (Option Bool)` for every informative
prevalence $p \in (0, 1)$ (including $p \neq 1 / 2$) using standard normal latent screening scores
$G_i \sim \mathcal{N}(0, 1)$, logistic Bernoulli conditional type kernels calibrated via
`bayesConsistentIntercept`, uniform binary per-record claims $\Theta_i \sim \mathrm{Ber}(1 / 2)$,
and exact side-channel verification $V_i = \mathbf{1}_{T_i} \mathrm{some}\,\Theta_i$ with
$I_{\mathrm{ver}} = 1 > 0$.

## Main declarations

- `Papers.arxiv_2602_09127.exists_gaussian_weakScreeningFamily`: joint non-vacuity of
  `WeakScreeningFamily`, showing that every $p \in (0, 1)$ admits a decoupled weak-screening
  family with $\mu_G = \mathcal{N}(0, 1)$ and $I_{\mathrm{ver}} = 1 > 0$.

## Source correspondence

- `sections/theory.tex`: `\label{asmp:weak-screening}`, and `\label{cor:tight-sqrt}`.

## Formalization Notes

- General prevalence $p \in (0, 1)$ (including $p \neq 1 / 2$) relies on the Bayes-consistent
  intercept calibration `bayesConsistentIntercept (gaussianReal 0 1) p ε` documented in
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2602_09127

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

section GaussianWeakScreeningWitness

private lemma indepFun_zero_measure {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (f : Ω → α) (g : Ω → β) : IndepFun f g (0 : Measure Ω) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _; simp

private noncomputable def gaussianSigmoidKernel (p ε : ℝ) : Kernel ℝ Bool where
  toFun g := bernoulliMeasure true false
    ⟨Real.sigmoid (bayesConsistentIntercept (gaussianReal 0 1) p ε + ε * g),
      Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩
  measurable' :=
    Measurable.bernoulliMeasure measurable_const measurable_const
      (continuous_sigmoid.measurable.comp
        (measurable_const.add (measurable_const.mul measurable_id))).subtype_mk

private lemma isMarkovKernel_gaussianSigmoidKernel (p ε : ℝ) :
    IsMarkovKernel (gaussianSigmoidKernel p ε) :=
  ⟨fun _ ↦ by dsimp [gaussianSigmoidKernel]; infer_instance⟩

private noncomputable def gaussianRecordPairMeasure (p ε : ℝ) : Measure (ℝ × Bool) :=
  (gaussianReal 0 1) ⊗ₘ gaussianSigmoidKernel p ε

private lemma isProbabilityMeasure_gaussianRecordPairMeasure (p ε : ℝ) :
    IsProbabilityMeasure (gaussianRecordPairMeasure p ε) := by
  have _ := isMarkovKernel_gaussianSigmoidKernel p ε
  exact ⟨by rw [gaussianRecordPairMeasure, Measure.compProd_apply_univ, measure_univ]⟩

private noncomputable def gaussianRecordMeasure (p ε : ℝ) : Measure (Bool × (ℝ × Bool)) :=
  uniformBoolMeasure.prod (gaussianRecordPairMeasure p ε)

private lemma isProbabilityMeasure_gaussianRecordMeasure (p ε : ℝ) :
    IsProbabilityMeasure (gaussianRecordMeasure p ε) := by
  have _ := isProbabilityMeasure_gaussianRecordPairMeasure p ε
  dsimp [gaussianRecordMeasure]; infer_instance

private noncomputable def gaussianWindowMeasure (p ε : ℝ) (K : ℕ) :
    Measure (Fin K → Bool × (ℝ × Bool)) :=
  have _ := isProbabilityMeasure_gaussianRecordMeasure p ε
  Measure.pi fun _ : Fin K ↦ gaussianRecordMeasure p ε

private lemma isProbabilityMeasure_gaussianWindowMeasure (p ε : ℝ) (K : ℕ) :
    IsProbabilityMeasure (gaussianWindowMeasure p ε K) := by
  have _ := isProbabilityMeasure_gaussianRecordMeasure p ε
  dsimp [gaussianWindowMeasure]; infer_instance

private lemma gaussianRecordMeasure_map_score (p ε : ℝ) :
    (gaussianRecordMeasure p ε).map (Prod.fst ∘ Prod.snd : Bool × (ℝ × Bool) → ℝ) =
      gaussianReal 0 1 := by
  have _ := isMarkovKernel_gaussianSigmoidKernel p ε
  have _ := isProbabilityMeasure_gaussianRecordPairMeasure p ε
  rw [← Measure.map_map measurable_fst measurable_snd, gaussianRecordMeasure, Measure.map_snd_prod,
    measure_univ, one_smul, ← Measure.fst, gaussianRecordPairMeasure, Measure.fst_compProd]

private lemma pi_gaussianRecordMeasure_map_psi_symm (p ε : ℝ) (K : ℕ) :
    let μB : Measure (Fin K → Bool) := Measure.pi fun _ ↦ uniformBoolMeasure
    let μGZ : Measure (Fin K → ℝ × Bool) := Measure.pi fun _ ↦ gaussianRecordPairMeasure p ε
    let ψ_symm : (Fin K → Bool) × (Fin K → ℝ × Bool) → (Fin K → Bool × (ℝ × Bool)) :=
      fun xy i ↦ (xy.1 i, xy.2 i)
    (μB.prod μGZ).map ψ_symm = gaussianWindowMeasure p ε K := by
  have _ := isProbabilityMeasure_gaussianRecordPairMeasure p ε
  have _ := isProbabilityMeasure_gaussianRecordMeasure p ε
  intro μB μGZ ψ_symm
  have hm_symm : Measurable ψ_symm :=
    measurable_pi_iff.2 fun i ↦ ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  dsimp only [gaussianWindowMeasure]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hpre : ψ_symm ⁻¹' (Set.univ.pi s) =
      {xy : (Fin K → Bool) × (Fin K → ℝ × Bool) | ∀ i : Fin K, (xy.1 i, xy.2 i) ∈ s i} := by
    ext xy; simp [ψ_symm, Set.mem_pi]
  rw [Measure.map_apply hm_symm (MeasurableSet.univ_pi hs), hpre,
    Measure.prod_apply (hpre ▸ hm_symm (MeasurableSet.univ_pi hs))]
  have hslice : ∀ b : Fin K → Bool,
      μGZ (Prod.mk b ⁻¹'
        {xy : (Fin K → Bool) × (Fin K → ℝ × Bool) | ∀ i : Fin K, (xy.1 i, xy.2 i) ∈ s i}) =
        ∏ i : Fin K, gaussianRecordPairMeasure p ε (Prod.mk (b i) ⁻¹' s i) := fun b ↦ by
    have hset : Prod.mk b ⁻¹'
          {xy : (Fin K → Bool) × (Fin K → ℝ × Bool) | ∀ i : Fin K, (xy.1 i, xy.2 i) ∈ s i} =
        Set.univ.pi fun i : Fin K ↦ Prod.mk (b i) ⁻¹' s i := by
      ext y; simp [Set.mem_pi]
    rw [hset, Measure.pi_pi]
  simp_rw [hslice, lintegral_fintype]
  dsimp only [μB]
  simp_rw [Measure.pi_singleton, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun (i : Fin K) (a : Bool) ↦
    gaussianRecordPairMeasure p ε (Prod.mk a ⁻¹' s i) * uniformBoolMeasure {a}]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [gaussianRecordMeasure, Measure.prod_apply (hs i), lintegral_fintype]

private lemma gaussianWindow_restrict_map_true (p ε : ℝ) (K : ℕ) (i : Fin K) :
    let P := gaussianWindowMeasure p ε K
    let T : (Fin K → Bool × (ℝ × Bool)) → Bool := fun ω ↦ (ω i).2.2
    let Z : (Fin K → Bool × (ℝ × Bool)) → ℝ := fun ω ↦ (ω i).2.1
    let s : ℝ := bayesConsistentIntercept (gaussianReal 0 1) p ε
    (P.restrict {ω | T ω = true}).map Z =
      (gaussianReal 0 1).withDensity (fun g ↦ ENNReal.ofReal (Real.sigmoid (s + ε * g))) := by
  have _ := isMarkovKernel_gaussianSigmoidKernel p ε
  have _ := isProbabilityMeasure_gaussianRecordPairMeasure p ε
  have _ := isProbabilityMeasure_gaussianRecordMeasure p ε
  intro P T Z s
  have hmZ : Measurable Z := measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i))
  ext A hA
  rw [Measure.map_apply hmZ hA, Measure.restrict_apply (hmZ hA), withDensity_apply _ hA]
  have hpre : Z ⁻¹' A ∩ {ω | T ω = true} =
      (fun ω : Fin K → Bool × (ℝ × Bool) ↦ ω i) ⁻¹' (Set.univ ×ˢ (A ×ˢ ({true} : Set Bool))) := by
    ext ω; simp [T, Z]
  rw [hpre, ← Measure.map_apply (measurable_pi_apply i)
      (MeasurableSet.univ.prod (hA.prod (measurableSet_singleton true))),
    show P = Measure.pi fun _ : Fin K ↦ gaussianRecordMeasure p ε from rfl,
    (measurePreserving_eval (fun _ : Fin K ↦ gaussianRecordMeasure p ε) i).map_eq,
    gaussianRecordMeasure, Measure.prod_prod, measure_univ, one_mul,
    gaussianRecordPairMeasure, Measure.compProd_apply_prod hA (measurableSet_singleton true)]
  refine setLIntegral_congr_fun hA fun g _ ↦ ?_
  dsimp [gaussianSigmoidKernel]
  rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true)
      (Set.mem_singleton true) (by simp)]
  exact (ENNReal.ofReal_eq_coe_nnreal (Real.sigmoid_nonneg _)).symm

private lemma gaussianWindow_bayesScore_ae (p ε : ℝ) (K : ℕ) (i : Fin K) :
    let P := gaussianWindowMeasure p ε K
    let T : (Fin K → Bool × (ℝ × Bool)) → Bool := fun ω ↦ (ω i).2.2
    let Z : (Fin K → Bool × (ℝ × Bool)) → ℝ := fun ω ↦ (ω i).2.1
    let s : ℝ := bayesConsistentIntercept (gaussianReal 0 1) p ε
    ∀ᵐ ω ∂P, bayesScore P T Z (Z ω) = Real.sigmoid (s + ε * Z ω) := by
  have _ := isProbabilityMeasure_gaussianRecordMeasure p ε
  intro P T Z s
  have hmZ : Measurable Z := measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i))
  have hm_dens : Measurable fun g : ℝ ↦ ENNReal.ofReal (Real.sigmoid (s + ε * g)) :=
    ENNReal.measurable_ofReal.comp
      (continuous_sigmoid.measurable.comp
        (measurable_const.add (measurable_const.mul measurable_id)))
  have hmapZ : P.map Z = gaussianReal 0 1 := by
    change P.map ((Prod.fst ∘ Prod.snd) ∘ fun ω ↦ ω i) = _
    rw [← Measure.map_map (measurable_fst.comp measurable_snd) (measurable_pi_apply i),
      show P = Measure.pi fun _ : Fin K ↦ gaussianRecordMeasure p ε from rfl,
      (measurePreserving_eval (fun _ : Fin K ↦ gaussianRecordMeasure p ε) i).map_eq,
      gaussianRecordMeasure_map_score]
  have hrn : ((P.restrict {ω | T ω = true}).map Z).rnDeriv (P.map Z) =ᵐ[gaussianReal 0 1]
      fun g ↦ ENNReal.ofReal (Real.sigmoid (s + ε * g)) := by
    rw [gaussianWindow_restrict_map_true p ε K i, hmapZ]
    exact (gaussianReal 0 1).rnDeriv_withDensity hm_dens
  have hae_Z : ∀ᵐ g ∂(P.map Z), bayesScore P T Z g = Real.sigmoid (s + ε * g) := by
    rw [hmapZ]
    filter_upwards [hrn] with g hg
    rw [bayesScore_def, hg, ENNReal.toReal_ofReal (Real.sigmoid_nonneg _),
      min_eq_left (Real.sigmoid_le_one _)]
  exact ae_of_ae_map hmZ.aemeasurable hae_Z

private lemma gaussianWindow_isWeakScreeningRecord {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {ε : ℝ}
    (hε : 0 ≤ ε) (K : ℕ) (i : Fin K) :
    let P := gaussianWindowMeasure p ε K
    let T : (Fin K → Bool × (ℝ × Bool)) → Bool := fun ω ↦ (ω i).2.2
    let Z : (Fin K → Bool × (ℝ × Bool)) → ℝ := fun ω ↦ (ω i).2.1
    IsWeakScreeningRecord P T Z Z p ε := by
  have _ := isProbabilityMeasure_gaussianRecordMeasure p ε
  have _ := isProbabilityMeasure_gaussianWindowMeasure p ε K
  intro P T Z
  have hmT : Measurable T := measurable_snd.comp (measurable_snd.comp (measurable_pi_apply i))
  have hmZ : Measurable Z := measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i))
  have hmapZ : P.map Z = gaussianReal 0 1 := by
    change P.map ((Prod.fst ∘ Prod.snd) ∘ fun ω ↦ ω i) = _
    rw [← Measure.map_map (measurable_fst.comp measurable_snd) (measurable_pi_apply i),
      show P = Measure.pi fun _ : Fin K ↦ gaussianRecordMeasure p ε from rfl,
      (measurePreserving_eval (fun _ : Fin K ↦ gaussianRecordMeasure p ε) i).map_eq,
      gaussianRecordMeasure_map_score]
  have hae_scr := gaussianWindow_bayesScore_ae p ε K i
  have hprob_true : P.real {ω | T ω = true} = p := by
    rw [← integral_bayesScore_eq P hmT hmZ, integral_congr_ae hae_scr]
    change ∫ ω, (fun g : ℝ ↦ Real.sigmoid
        (bayesConsistentIntercept (gaussianReal 0 1) p ε + ε * g)) (Z ω) ∂P = p
    have hm_sig : Continuous fun g : ℝ ↦
        Real.sigmoid (bayesConsistentIntercept (gaussianReal 0 1) p ε + ε * g) :=
      continuous_sigmoid.comp (continuous_const.add (continuous_const.mul continuous_id))
    rw [← integral_map hmZ.aemeasurable hm_sig.aestronglyMeasurable, hmapZ]
    exact integral_sigmoid_bayesConsistentIntercept (gaussianReal 0 1) hp ε
  refine isWeakScreeningRecord_iff.2 ⟨hp, hε, hmT, hmZ, hmZ, hprob_true, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hae_scr] with ω hω
    rw [hmapZ, hω]
    exact ⟨⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩, logit_sigmoid _⟩
  · change ∫ ω, id (Z ω) ∂P = 0
    rw [← integral_map hmZ.aemeasurable aestronglyMeasurable_id, hmapZ]
    exact integral_id_gaussianReal_zero_one
  · change ∫ ω, (fun g : ℝ ↦ g ^ 2) (Z ω) ∂P = 1
    rw [← integral_map hmZ.aemeasurable (continuous_pow 2).aestronglyMeasurable, hmapZ]
    exact integral_sq_gaussianReal_zero_one
  · change Integrable (fun ω ↦ (fun g : ℝ ↦ |g| ^ 3) (Z ω)) P
    exact (integrable_map_measure (continuous_abs.pow 3).aestronglyMeasurable hmZ.aemeasurable).1
      (hmapZ ▸ integrable_abs_pow_three_gaussianReal_zero_one)
  · rw [hmapZ]
    exact (continuous_cdf_iff_nullSingletonClass (gaussianReal 0 1)).2
      nullSingletonClass_gaussianReal_zero_one

private lemma gaussianWindow_verif_eq_one {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (ε : ℝ) (K : ℕ)
    (i : Fin K) :
    let P := gaussianWindowMeasure p ε K
    let Θ : (Fin K → Bool × (ℝ × Bool)) → Bool := fun ω ↦ (ω i).1
    let T : (Fin K → Bool × (ℝ × Bool)) → Bool := fun ω ↦ (ω i).2.2
    let Z : (Fin K → Bool × (ℝ × Bool)) → ℝ := fun ω ↦ (ω i).2.1
    let V : (Fin K → Bool × (ℝ × Bool)) → Option Bool := fun ω ↦
      if (ω i).2.2 then some (ω i).1 else none
    P.real {ω | T ω = true} = p →
      IsVerificationChannel P Θ T Z V ∧ verifInfo P Θ T V = 1 := by
  have _ := isProbabilityMeasure_gaussianRecordPairMeasure p ε
  have _ := isProbabilityMeasure_gaussianRecordMeasure p ε
  have _ := isProbabilityMeasure_gaussianWindowMeasure p ε K
  intro P Θ T Z V hprob_true
  have hmΘ : Measurable Θ := measurable_fst.comp (measurable_pi_apply i)
  have hmT : Measurable T := measurable_snd.comp (measurable_snd.comp (measurable_pi_apply i))
  have hmZ : Measurable Z := measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i))
  have hmV : Measurable V :=
    (Option.measurable_some.comp hmΘ).ite (hmT (measurableSet_singleton true)) measurable_const
  have hm_eval : P.map (fun ω ↦ ω i) = gaussianRecordMeasure p ε := by
    change (Measure.pi fun _ : Fin K ↦ gaussianRecordMeasure p ε).map (fun ω ↦ ω i) = _
    exact (measurePreserving_eval (fun _ : Fin K ↦ gaussianRecordMeasure p ε) i).map_eq
  have hind_fst_snd : IndepFun (fun ω : Fin K → Bool × (ℝ × Bool) ↦ (ω i).1)
      (fun ω : Fin K → Bool × (ℝ × Bool) ↦ (ω i).2) P := by
    change IndepFun (Prod.fst ∘ fun ω ↦ ω i) (Prod.snd ∘ fun ω ↦ ω i) P
    rw [indepFun_iff_map_prod_eq_prod_map_map
      (measurable_fst.comp (measurable_pi_apply i)).aemeasurable
      (measurable_snd.comp (measurable_pi_apply i)).aemeasurable]
    change P.map (fun ω ↦ ω i) =
      (P.map (Prod.fst ∘ fun ω ↦ ω i)).prod (P.map (Prod.snd ∘ fun ω ↦ ω i))
    rw [← Measure.map_map measurable_fst (measurable_pi_apply i),
      ← Measure.map_map measurable_snd (measurable_pi_apply i), hm_eval, gaussianRecordMeasure,
      Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, measure_univ, one_smul, one_smul]
  have hmapΘ : P.map Θ = uniformBoolMeasure := by
    change P.map (Prod.fst ∘ fun ω ↦ ω i) = _
    rw [← Measure.map_map measurable_fst (measurable_pi_apply i), hm_eval, gaussianRecordMeasure,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hcond_vz : ∀ θ b : Bool,
      IndepFun V Z (ProbabilityTheory.cond P {ω | Θ ω = θ ∧ T ω = b}) := fun θ b ↦ by
    by_cases h0 : P {ω | Θ ω = θ ∧ T ω = b} = 0
    · rw [ProbabilityTheory.cond_eq_zero.2 (Or.inr h0)]; exact indepFun_zero_measure _ _
    · have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := P) h0
      have hm_ev : MeasurableSet {ω | Θ ω = θ ∧ T ω = b} :=
        (hmΘ (measurableSet_singleton θ)).inter (hmT (measurableSet_singleton b))
      have hae : V =ᵐ[ProbabilityTheory.cond P {ω | Θ ω = θ ∧ T ω = b}]
          fun _ ↦ if b then some θ else none := by
        refine (ProbabilityTheory.ae_cond_of_forall_mem hm_ev (μ := P) fun _ h ↦ h).mono ?_
        intro ω hω
        dsimp only [Set.mem_ofPred_eq] at hω
        simp [V, Θ, T, hω.1, hω.2]
      exact (indepFun_const_left (if b then some θ else none) Z).congr hae.symm
        Filter.EventuallyEq.rfl
  have hcond_false : IndepFun V Θ (ProbabilityTheory.cond P {ω | T ω = false}) := by
    by_cases h0 : P {ω | T ω = false} = 0
    · rw [ProbabilityTheory.cond_eq_zero.2 (Or.inr h0)]; exact indepFun_zero_measure _ _
    · have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := P) h0
      have hm_ev : MeasurableSet {ω | T ω = false} := hmT (measurableSet_singleton false)
      have hae : V =ᵐ[ProbabilityTheory.cond P {ω | T ω = false}] fun _ ↦ none :=
        (ProbabilityTheory.ae_cond_of_forall_mem hm_ev (μ := P) fun _ h ↦ h).mono
          fun ω (hω : T ω = false) ↦ by simp [V, T, hω]
      exact (indepFun_const_left (none : Option Bool) Θ).congr hae.symm Filter.EventuallyEq.rfl
  have hPT : P {ω | T ω = true} ≠ 0 := fun h0 ↦ by
    have : (0 : ℝ) < p := hp.1
    rw [← hprob_true, measureReal_def, h0] at this
    simp at this
  have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := P) hPT
  let P₁ := ProbabilityTheory.cond P {ω | T ω = true}
  have hcond_map_Θ : P₁.map Θ = uniformBoolMeasure := by
    have hind_ΘT : IndepFun Θ T P := hind_fst_snd.comp measurable_id measurable_snd
    ext A hA
    dsimp only [P₁]
    rw [Measure.map_apply hmΘ hA, show {ω | T ω = true} = T ⁻¹' {true} from rfl,
      ProbabilityTheory.cond_apply (hmT (measurableSet_singleton true)), Set.inter_comm,
      hind_ΘT.measure_inter_preimage_eq_mul A {true} hA (measurableSet_singleton true),
      mul_comm (P (Θ ⁻¹' A)) _, ← mul_assoc,
      ENNReal.inv_mul_cancel (by simpa [Set.preimage] using hPT) (measure_ne_top P _), one_mul,
      ← Measure.map_apply hmΘ hA, hmapΘ]
  have hver_one : verifInfo P Θ T V = 1 := by
    have hae : (fun ω ↦ (Θ ω, V ω)) =ᵐ[P₁] fun ω ↦ (Θ ω, some (Θ ω)) :=
      (ProbabilityTheory.ae_cond_of_forall_mem (hmT (measurableSet_singleton true)) (μ := P)
        fun _ h ↦ h).mono fun ω (hTω : T ω = true) ↦ by simp [Θ, V, show (ω i).2.2 = true from hTω]
    have hm_ps : Measurable (Prod.map (id : Bool → Bool) (some : Bool → Option Bool)) :=
      measurable_fst.prodMk (Option.measurable_some.comp measurable_snd)
    have hm_getD : Measurable (fun o : Option Bool ↦ o.getD false) :=
      Option.measurable_iff.2 measurable_id
    have hmap₁ : P₁.map (fun ω ↦ (Θ ω, V ω)) = diagonalBoolMeasure.map (Prod.map id some) := by
      refine (Measure.map_congr hae).trans ?_
      rw [show (fun ω ↦ (Θ ω, some (Θ ω))) =
          (Prod.map id some) ∘ ((fun b : Bool ↦ (b, b)) ∘ Θ) from rfl,
        ← Measure.map_map hm_ps ((by fun_prop : Measurable (fun b : Bool ↦ (b, b))).comp hmΘ),
        ← Measure.map_map (by fun_prop) hmΘ, hcond_map_Θ, ← diagonalBoolMeasure_def]
    have hmap_diag : P₁.map (fun ω ↦ (Θ ω, Θ ω)) = diagonalBoolMeasure := by
      rw [show (fun ω ↦ (Θ ω, Θ ω)) = (fun b : Bool ↦ (b, b)) ∘ Θ from rfl,
        ← Measure.map_map (by fun_prop) hmΘ, hcond_map_Θ, ← diagonalBoolMeasure_def]
    have hle1 : mutualInfoRV Θ V P₁ ≤ ENNReal.ofReal (Real.log 2) := by
      have hcomp := mutualInfoRV_comp_le (P := P₁) hmΘ.aemeasurable hmΘ.aemeasurable
        measurable_id Option.measurable_some
      rw [mutualInfoRV_def, mutualInfoRV_def, hmap_diag, mutualInfo_diagonalBoolMeasure] at hcomp
      refine hcomp.trans_eq' ?_
      rw [mutualInfoRV_def, show (fun ω ↦ ((id ∘ Θ) ω, (some ∘ Θ) ω)) =
          Prod.map (id : Bool → Bool) (some : Bool → Option Bool) ∘ fun ω ↦ (Θ ω, Θ ω) from rfl,
        ← Measure.map_map hm_ps (hmΘ.prodMk hmΘ), hmap_diag, hmap₁]
    have hle2 : ENNReal.ofReal (Real.log 2) ≤ mutualInfoRV Θ V P₁ := by
      have hcomp := mutualInfoRV_comp_le (P := P₁) hmΘ.aemeasurable hmV.aemeasurable
        measurable_id hm_getD
      have hm_pg : Measurable (Prod.map (id : Bool → Bool) (fun o : Option Bool ↦ o.getD false)) :=
        measurable_fst.prodMk (hm_getD.comp measurable_snd)
      rw [mutualInfoRV_def (id ∘ Θ), show (fun ω ↦ ((id ∘ Θ) ω,
          ((fun o : Option Bool ↦ o.getD false) ∘ V) ω)) =
          Prod.map id (fun o : Option Bool ↦ o.getD false) ∘ fun ω ↦ (Θ ω, V ω) from rfl,
        ← Measure.map_map hm_pg (hmΘ.prodMk hmV), hmap₁, Measure.map_map hm_pg hm_ps,
        show (Prod.map (id : Bool → Bool) (fun o : Option Bool ↦ o.getD false)) ∘
          Prod.map id some = id by ext ⟨a, b⟩ <;> rfl,
        Measure.map_id, mutualInfo_diagonalBoolMeasure] at hcomp
      exact hcomp
    rw [verifInfo_def, mutualInfoBits_def, le_antisymm hle1 hle2,
      ENNReal.toReal_ofReal (Real.log_pos (by norm_num)).le,
      div_self (Real.log_pos (by norm_num)).ne']
  exact ⟨isVerificationChannel_iff.2 ⟨hmV, hcond_vz, hcond_false⟩, hver_one⟩

private lemma gaussianWindow_isDecoupledClaimChannel {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {ε : ℝ}
    (hε : 0 ≤ ε) (K : ℕ) :
    IsDecoupledClaimChannel (gaussianWindowMeasure p ε K) (fun i ω ↦ (ω i).1)
      (fun i ω ↦ (ω i).2.2) (fun i ω ↦ (ω i).2.1)
      (fun i ω ↦ if (ω i).2.2 then some (ω i).1 else none)
      p (weakScreeningQuality (gaussianReal 0 1) p ε) 1 := by
  have _ := isProbabilityMeasure_gaussianRecordPairMeasure p ε
  have _ := isProbabilityMeasure_gaussianRecordMeasure p ε
  have _ := isProbabilityMeasure_gaussianWindowMeasure p ε K
  let P := gaussianWindowMeasure p ε K
  let Θ : Fin K → (Fin K → Bool × (ℝ × Bool)) → Bool := fun i ω ↦ (ω i).1
  let T : Fin K → (Fin K → Bool × (ℝ × Bool)) → Bool := fun i ω ↦ (ω i).2.2
  let Z : Fin K → (Fin K → Bool × (ℝ × Bool)) → ℝ := fun i ω ↦ (ω i).2.1
  let V : Fin K → (Fin K → Bool × (ℝ × Bool)) → Option Bool :=
    fun i ω ↦ if (ω i).2.2 then some (ω i).1 else none
  have hmΘ : ∀ i, Measurable (Θ i) := fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have hmT : ∀ i, Measurable (T i) :=
    fun i ↦ measurable_snd.comp (measurable_snd.comp (measurable_pi_apply i))
  have hmZ : ∀ i, Measurable (Z i) :=
    fun i ↦ measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i))
  have hmV : ∀ i, Measurable (V i) := fun i ↦
    (Option.measurable_some.comp (hmΘ i)).ite ((hmT i) (measurableSet_singleton true))
      measurable_const
  have hm_eval : ∀ i : Fin K, P.map (fun ω ↦ ω i) = gaussianRecordMeasure p ε := fun i ↦ by
    change (Measure.pi fun _ : Fin K ↦ gaussianRecordMeasure p ε).map (fun ω ↦ ω i) = _
    exact (measurePreserving_eval (fun _ : Fin K ↦ gaussianRecordMeasure p ε) i).map_eq
  have hind_full : iIndepFun (fun i ω ↦ (Θ i ω, T i ω, Z i ω, V i ω)) P :=
    iIndepFun_pi (X := fun (_ : Fin K) (r : Bool × (ℝ × Bool)) ↦
      (r.1, r.2.2, r.2.1, if r.2.2 then some r.1 else none)) fun _ ↦
        (measurable_fst.prodMk (measurable_snd.snd.prodMk (measurable_snd.fst.prodMk
          ((Option.measurable_some.comp measurable_fst).ite
            (measurable_snd.snd (measurableSet_singleton true)) measurable_const)))).aemeasurable
  have hind_claims : iIndepFun Θ P := hind_full.comp (fun _ x ↦ x.1) fun _ ↦ measurable_fst
  have hind_screen : iIndepFun (fun i ω ↦ (T i ω, Z i ω)) P :=
    hind_full.comp (fun _ x ↦ (x.2.1, x.2.2.1))
      fun _ ↦ measurable_fst.comp measurable_snd |>.prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hident_claims : ∀ i j : Fin K, IdentDistrib (Θ i) (Θ j) P P := fun i j ↦
    ⟨(hmΘ i).aemeasurable, (hmΘ j).aemeasurable, by
      change P.map (Prod.fst ∘ fun ω ↦ ω i) = P.map (Prod.fst ∘ fun ω ↦ ω j)
      rw [← Measure.map_map measurable_fst (measurable_pi_apply i),
        ← Measure.map_map measurable_fst (measurable_pi_apply j), hm_eval i, hm_eval j]⟩
  have hident_screen : ∀ i j : Fin K,
      IdentDistrib (fun ω ↦ (T i ω, Z i ω)) (fun ω ↦ (T j ω, Z j ω)) P P := fun i j ↦
    ⟨((hmT i).prodMk (hmZ i)).aemeasurable, ((hmT j).prodMk (hmZ j)).aemeasurable, by
      change P.map ((fun r : Bool × (ℝ × Bool) ↦ (r.2.2, r.2.1)) ∘ fun ω ↦ ω i) =
        P.map ((fun r : Bool × (ℝ × Bool) ↦ (r.2.2, r.2.1)) ∘ fun ω ↦ ω j)
      have hm_tz : Measurable (fun r : Bool × (ℝ × Bool) ↦ (r.2.2, r.2.1)) :=
        measurable_snd.snd.prodMk measurable_snd.fst
      rw [← Measure.map_map hm_tz (measurable_pi_apply i),
        ← Measure.map_map hm_tz (measurable_pi_apply j), hm_eval i, hm_eval j]⟩
  have hws : ∀ i : Fin K, IsWeakScreeningRecord P (T i) (Z i) (Z i) p ε :=
    fun i ↦ gaussianWindow_isWeakScreeningRecord hp hε K i
  have hprob_true : ∀ i : Fin K, P.real {ω | T i ω = true} = p :=
    fun i ↦ (isWeakScreeningRecord_iff.1 (hws i)).2.2.2.2.2.1
  have hmapZ : ∀ i : Fin K, P.map (Z i) = gaussianReal 0 1 := fun i ↦ by
    change P.map ((Prod.fst ∘ Prod.snd) ∘ fun ω ↦ ω i) = _
    rw [← Measure.map_map (measurable_fst.comp measurable_snd) (measurable_pi_apply i),
      hm_eval i, gaussianRecordMeasure_map_score]
  have hscr_j : ∀ i : Fin K,
      screeningQuality (T i) (Z i) P = weakScreeningQuality (gaussianReal 0 1) p ε :=
    fun i ↦ by rw [(hws i).screeningQuality_eq, hmapZ i]
  have hclaims_indep_screen :
      IndepFun (fun ω i ↦ Θ i ω) (fun ω i ↦ (T i ω, Z i ω)) P := by
    let ψ : (Fin K → Bool × (ℝ × Bool)) ≃ᵐ (Fin K → Bool) × (Fin K → ℝ × Bool) :=
      { toFun := fun ω ↦ (fun i ↦ (ω i).1, fun i ↦ (ω i).2)
        invFun := fun xy i ↦ (xy.1 i, xy.2 i)
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        measurable_toFun :=
          (measurable_pi_iff.2 fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
            (measurable_pi_iff.2 fun i ↦ measurable_snd.comp (measurable_pi_apply i))
        measurable_invFun := measurable_pi_iff.2 fun i ↦
          ((measurable_pi_apply i).comp measurable_fst).prodMk
            ((measurable_pi_apply i).comp measurable_snd) }
    let μB : Measure (Fin K → Bool) := Measure.pi fun _ ↦ uniformBoolMeasure
    let μGZ : Measure (Fin K → ℝ × Bool) := Measure.pi fun _ ↦ gaussianRecordPairMeasure p ε
    have hmap_ψ : P.map ψ = μB.prod μGZ := by
      have hsymm := pi_gaussianRecordMeasure_map_psi_symm p ε K
      have hcomp : P.map ψ = ((μB.prod μGZ).map ψ.symm).map ψ := by
        congr 1; exact hsymm.symm
      rw [hcomp, Measure.map_map ψ.measurable ψ.symm.measurable, ψ.self_comp_symm, Measure.map_id]
    have hind_xy : IndepFun (fun ω ↦ (ψ ω).1) (fun ω ↦ (ψ ω).2) P := by
      change IndepFun (Prod.fst ∘ ψ) (Prod.snd ∘ ψ) P
      rw [indepFun_iff_map_prod_eq_prod_map_map
        (measurable_fst.comp ψ.measurable).aemeasurable
        (measurable_snd.comp ψ.measurable).aemeasurable]
      change P.map ψ = (P.map (Prod.fst ∘ ψ)).prod (P.map (Prod.snd ∘ ψ))
      rw [← Measure.map_map measurable_fst ψ.measurable,
        ← Measure.map_map measurable_snd ψ.measurable, hmap_ψ,
        Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, measure_univ,
        one_smul, one_smul]
    exact hind_xy.comp measurable_id (measurable_pi_iff.2 fun i ↦
      (measurable_snd.comp (measurable_pi_apply i)).prodMk
        (measurable_fst.comp (measurable_pi_apply i)))
  exact
    { hp := hp
      measurable_claim := hmΘ
      measurable_type := hmT
      measurable_screen := hmZ
      measurable_verif := hmV
      indep_claims := hind_claims
      ident_claims := hident_claims
      indep_screen := hind_screen
      ident_screen := hident_screen
      prob_type_true := hprob_true
      screen_quality := hscr_j
      claims_indep_screen := hclaims_indep_screen
      indep_full_records := hind_full
      record_verif_channel := fun i ↦ gaussianWindow_verif_eq_one hp ε K i (hprob_true i) }

private lemma indepFun_comp_measurableEquiv {Ω₁ Ω₀ α β : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₀] [MeasurableSpace α] [MeasurableSpace β] (e : Ω₁ ≃ᵐ Ω₀)
    {P₀ : Measure Ω₀} {f : Ω₀ → α} {g : Ω₀ → β} (hf : Measurable f) (hg : Measurable g)
    (h : IndepFun f g P₀) : IndepFun (f ∘ e) (g ∘ e) (P₀.map e.symm) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have he_map : (P₀.map e.symm).map e = P₀ := by
    rw [Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]
  have hpre : (f ∘ e) ⁻¹' s ∩ (g ∘ e) ⁻¹' t = e ⁻¹' (f ⁻¹' s ∩ g ⁻¹' t) := rfl
  have hpre1 : (f ∘ e) ⁻¹' s = e ⁻¹' (f ⁻¹' s) := rfl
  have hpre2 : (g ∘ e) ⁻¹' t = e ⁻¹' (g ⁻¹' t) := rfl
  rw [hpre, hpre1, hpre2, ← Measure.map_apply e.measurable ((hf hs).inter (hg ht)),
    ← Measure.map_apply e.measurable (hf hs), ← Measure.map_apply e.measurable (hg ht), he_map]
  exact h.measure_inter_preimage_eq_mul s t hs ht

private lemma iIndepFun_comp_measurableEquiv {Ω₁ Ω₀ ι : Type*} {α : ι → Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₀] [∀ i, MeasurableSpace (α i)]
    (e : Ω₁ ≃ᵐ Ω₀) {P₀ : Measure Ω₀} {X : ∀ i, Ω₀ → α i} (hX : ∀ i, Measurable (X i))
    (h : iIndepFun X P₀) : iIndepFun (fun i ↦ X i ∘ e) (P₀.map e.symm) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hsets
  have he_map : (P₀.map e.symm).map e = P₀ := by
    rw [Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]
  have hm_bi : MeasurableSet (⋂ i ∈ s, X i ⁻¹' sets i) :=
    MeasurableSet.biInter (Finset.countable_toSet s) fun i hi ↦ hX i (hsets i hi)
  have hpre_bi : (⋂ i ∈ s, (X i ∘ e) ⁻¹' sets i) = e ⁻¹' (⋂ i ∈ s, X i ⁻¹' sets i) := by
    ext; simp
  rw [hpre_bi, ← Measure.map_apply e.measurable hm_bi, he_map,
    (iIndepFun_iff_measure_inter_preimage_eq_mul.1 h) s hsets]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [show (X i ∘ e) ⁻¹' sets i = e ⁻¹' (X i ⁻¹' sets i) from rfl,
    ← Measure.map_apply e.measurable (hX i (hsets i hi)), he_map]

private lemma cond_map_equiv {Ω₁ Ω₀ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₀]
    (e : Ω₁ ≃ᵐ Ω₀) (P₀ : Measure Ω₀) {S : Set Ω₀} (hS : MeasurableSet S) :
    (ProbabilityTheory.cond (P₀.map e.symm) (e ⁻¹' S)).map e = ProbabilityTheory.cond P₀ S := by
  have he_map : (P₀.map e.symm).map e = P₀ := by
    rw [Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]
  have hpre_meas : (P₀.map e.symm) (e ⁻¹' S) = P₀ S := by
    rw [← Measure.map_apply e.measurable hS, he_map]
  ext A hA
  rw [Measure.map_apply e.measurable hA, ProbabilityTheory.cond_apply (e.measurable hS),
    ProbabilityTheory.cond_apply hS, hpre_meas, show e ⁻¹' S ∩ e ⁻¹' A = e ⁻¹' (S ∩ A) from rfl,
    ← Measure.map_apply e.measurable (hS.inter hA), he_map]

private lemma isWeakScreeningRecord_comp_equiv {Ω₁ Ω₀ 𝓩 : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₀] [MeasurableSpace 𝓩] (e : Ω₁ ≃ᵐ Ω₀) {P₀ : Measure Ω₀}
    {T : Ω₀ → Bool} {Z : Ω₀ → 𝓩} {G : Ω₀ → ℝ} {p ε : ℝ}
    (h : IsWeakScreeningRecord P₀ T Z G p ε) :
    IsWeakScreeningRecord (P₀.map e.symm) (T ∘ e) (Z ∘ e) (G ∘ e) p ε := by
  rcases isWeakScreeningRecord_iff.1 h with
    ⟨hp, hε, hmT, hmZ, hmG, hprob_true, hae_logit, hmean, hsq, hcube, hcont⟩
  have he_map : (P₀.map e.symm).map e = P₀ := by
    rw [Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]
  have hmp : MeasurePreserving e (P₀.map e.symm) P₀ := ⟨e.measurable, he_map⟩
  have hmapG : (P₀.map e.symm).map (G ∘ e) = P₀.map G := by
    rw [← Measure.map_map hmG e.measurable, he_map]
  have hmapZ : (P₀.map e.symm).map (Z ∘ e) = P₀.map Z := by
    rw [← Measure.map_map hmZ e.measurable, he_map]
  have hresZ : ((P₀.map e.symm).restrict {ω | (T ∘ e) ω = true}).map (Z ∘ e) =
      (P₀.restrict {ω | T ω = true}).map Z := by
    ext A hA
    rw [Measure.map_apply (hmZ.comp e.measurable) hA,
      Measure.restrict_apply ((hmZ.comp e.measurable) hA),
      Measure.map_apply hmZ hA, Measure.restrict_apply (hmZ hA),
      show (Z ∘ e) ⁻¹' A ∩ {ω | (T ∘ e) ω = true} = e ⁻¹' (Z ⁻¹' A ∩ T ⁻¹' {true}) by
        ext; simp,
      hmp.measure_preimage ((hmZ hA).inter (hmT (measurableSet_singleton true))).nullMeasurableSet]
    rfl
  have hscore : bayesScore (P₀.map e.symm) (T ∘ e) (Z ∘ e) = bayesScore P₀ T Z := by
    ext z
    rw [bayesScore_def, bayesScore_def, hmapZ]
    congr 4
  refine isWeakScreeningRecord_iff.2 ⟨hp, hε, hmT.comp e.measurable, hmZ.comp e.measurable,
    hmG.comp e.measurable, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show {ω | (T ∘ e) ω = true} = e ⁻¹' (T ⁻¹' {true}) from rfl,
      hmp.measureReal_preimage (hmT (measurableSet_singleton true)).nullMeasurableSet]
    exact hprob_true
  · rw [hscore, hmapG]
    have hae' : ∀ᵐ x ∂((P₀.map e.symm).map e),
        bayesScore P₀ T Z (Z x) ∈ Set.Ioo 0 1 ∧
          logit (bayesScore P₀ T Z (Z x)) = bayesConsistentIntercept (P₀.map G) p ε + ε * G x := by
      rw [he_map]
      exact hae_logit
    exact ae_of_ae_map e.measurable.aemeasurable hae'
  · change ∫ ω, id ((G ∘ e) ω) ∂(P₀.map e.symm) = 0
    rw [← integral_map (hmG.comp e.measurable).aemeasurable aestronglyMeasurable_id, hmapG,
      integral_map hmG.aemeasurable aestronglyMeasurable_id]
    exact hmean
  · change ∫ ω, (fun x : ℝ ↦ x ^ 2) ((G ∘ e) ω) ∂(P₀.map e.symm) = 1
    rw [← integral_map (hmG.comp e.measurable).aemeasurable (continuous_pow 2).aestronglyMeasurable,
      hmapG, integral_map hmG.aemeasurable (continuous_pow 2).aestronglyMeasurable]
    exact hsq
  · exact (integrable_map_measure (continuous_abs.pow 3).aestronglyMeasurable
      (hmG.comp e.measurable).aemeasurable).1 (by
        rw [hmapG]
        exact (integrable_map_measure (continuous_abs.pow 3).aestronglyMeasurable
          hmG.aemeasurable).2 hcube)
  · rwa [hmapG]

private lemma isDecoupledClaimChannel_comp_equiv {Ω₁ Ω₀ 𝓣₀ 𝓩 𝓥 : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₀] [MeasurableSpace 𝓣₀] [MeasurableSingletonClass 𝓣₀]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] {K : ℕ} (e : Ω₁ ≃ᵐ Ω₀) {P₀ : Measure Ω₀}
    {Θ : Fin K → Ω₀ → 𝓣₀} {T : Fin K → Ω₀ → Bool} {Z : Fin K → Ω₀ → 𝓩}
    {V : Fin K → Ω₀ → 𝓥} {p J Iver : ℝ} (hch : IsDecoupledClaimChannel P₀ Θ T Z V p J Iver) :
    IsDecoupledClaimChannel (P₀.map e.symm) (fun i ↦ Θ i ∘ e) (fun i ↦ T i ∘ e)
      (fun i ↦ Z i ∘ e) (fun i ↦ V i ∘ e) p J Iver := by
  have he_map : (P₀.map e.symm).map e = P₀ := by
    rw [Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]
  have hmp : MeasurePreserving e (P₀.map e.symm) P₀ := ⟨e.measurable, he_map⟩
  refine
    { hp := hch.hp
      measurable_claim := fun i ↦ (hch.measurable_claim i).comp e.measurable
      measurable_type := fun i ↦ (hch.measurable_type i).comp e.measurable
      measurable_screen := fun i ↦ (hch.measurable_screen i).comp e.measurable
      measurable_verif := fun i ↦ (hch.measurable_verif i).comp e.measurable
      indep_claims := iIndepFun_comp_measurableEquiv e hch.measurable_claim hch.indep_claims
      ident_claims := fun i j ↦ ⟨((hch.measurable_claim i).comp e.measurable).aemeasurable,
        ((hch.measurable_claim j).comp e.measurable).aemeasurable, by
        rw [← Measure.map_map (hch.measurable_claim i) e.measurable,
          ← Measure.map_map (hch.measurable_claim j) e.measurable, he_map]
        exact (hch.ident_claims i j).map_eq⟩
      indep_screen := iIndepFun_comp_measurableEquiv e
        (fun i ↦ (hch.measurable_type i).prodMk (hch.measurable_screen i)) hch.indep_screen
      ident_screen := fun i j ↦
        ⟨(((hch.measurable_type i).prodMk
            (hch.measurable_screen i)).comp e.measurable).aemeasurable,
        (((hch.measurable_type j).prodMk
            (hch.measurable_screen j)).comp e.measurable).aemeasurable,
        by
          have hm_i : Measurable (fun ω₀ ↦ (T i ω₀, Z i ω₀)) :=
            (hch.measurable_type i).prodMk (hch.measurable_screen i)
          have hm_j : Measurable (fun ω₀ ↦ (T j ω₀, Z j ω₀)) :=
            (hch.measurable_type j).prodMk (hch.measurable_screen j)
          change (P₀.map e.symm).map ((fun ω₀ ↦ (T i ω₀, Z i ω₀)) ∘ e) =
            (P₀.map e.symm).map ((fun ω₀ ↦ (T j ω₀, Z j ω₀)) ∘ e)
          rw [← Measure.map_map hm_i e.measurable, ← Measure.map_map hm_j e.measurable, he_map]
          exact (hch.ident_screen i j).map_eq⟩
      prob_type_true := fun i ↦ by
        rw [show {ω | (T i ∘ e) ω = true} = e ⁻¹' ((T i) ⁻¹' {true}) from rfl,
          hmp.measureReal_preimage
            ((hch.measurable_type i) (measurableSet_singleton true)).nullMeasurableSet]
        exact hch.prob_type_true i
      screen_quality := fun i ↦ by
        rw [screeningQuality_def, mutualInfoBits_def, mutualInfoRV_def]
        have hm_tz : Measurable (fun ω₀ ↦ (T i ω₀, Z i ω₀)) :=
          (hch.measurable_type i).prodMk (hch.measurable_screen i)
        have hmap : (P₀.map e.symm).map (fun ω ↦ ((T i ∘ e) ω, (Z i ∘ e) ω)) =
            P₀.map (fun ω₀ ↦ (T i ω₀, Z i ω₀)) := by
          change (P₀.map e.symm).map ((fun ω₀ ↦ (T i ω₀, Z i ω₀)) ∘ e) = _
          rw [← Measure.map_map hm_tz e.measurable, he_map]
        rw [hmap, ← hch.screen_quality i, screeningQuality_def, mutualInfoBits_def,
          mutualInfoRV_def]
      claims_indep_screen := indepFun_comp_measurableEquiv e
        (measurable_pi_iff.2 hch.measurable_claim)
        (measurable_pi_iff.2 fun i ↦ (hch.measurable_type i).prodMk (hch.measurable_screen i))
        hch.claims_indep_screen
      indep_full_records := iIndepFun_comp_measurableEquiv e
        (fun i ↦ (hch.measurable_claim i).prodMk ((hch.measurable_type i).prodMk
          ((hch.measurable_screen i).prodMk (hch.measurable_verif i))))
        hch.indep_full_records
      record_verif_channel := fun i ↦ by
        rcases hch.record_verif_channel i with ⟨hver, hinfo⟩
        rcases isVerificationChannel_iff.1 hver with ⟨hmV, hcond_vz, hcond_false⟩
        refine ⟨isVerificationChannel_iff.2 ⟨hmV.comp e.measurable, fun θ b ↦ ?_, ?_⟩, ?_⟩
        · have hmS : MeasurableSet {ω₀ | Θ i ω₀ = θ ∧ T i ω₀ = b} :=
            ((hch.measurable_claim i) (measurableSet_singleton θ)).inter
              ((hch.measurable_type i) (measurableSet_singleton b))
          have hcond_e : (ProbabilityTheory.cond (P₀.map e.symm)
                {ω | (Θ i ∘ e) ω = θ ∧ (T i ∘ e) ω = b}).map e =
              ProbabilityTheory.cond P₀ {ω₀ | Θ i ω₀ = θ ∧ T i ω₀ = b} :=
            cond_map_equiv e P₀ hmS
          rw [indepFun_iff_measure_inter_preimage_eq_mul]
          intro s t hs ht
          have hpre : (V i ∘ e) ⁻¹' s ∩ (Z i ∘ e) ⁻¹' t =
              e ⁻¹' (V i ⁻¹' s ∩ Z i ⁻¹' t) := rfl
          have hpre1 : (V i ∘ e) ⁻¹' s = e ⁻¹' (V i ⁻¹' s) := rfl
          have hpre2 : (Z i ∘ e) ⁻¹' t = e ⁻¹' (Z i ⁻¹' t) := rfl
          rw [hpre, hpre1, hpre2,
            ← Measure.map_apply e.measurable ((hmV hs).inter (hch.measurable_screen i ht)),
            ← Measure.map_apply e.measurable (hmV hs),
            ← Measure.map_apply e.measurable (hch.measurable_screen i ht), hcond_e]
          exact (hcond_vz θ b).measure_inter_preimage_eq_mul s t hs ht
        · have hmS : MeasurableSet {ω₀ | T i ω₀ = false} :=
            (hch.measurable_type i) (measurableSet_singleton false)
          have hcond_e :
              (ProbabilityTheory.cond (P₀.map e.symm) {ω | (T i ∘ e) ω = false}).map e =
                ProbabilityTheory.cond P₀ {ω₀ | T i ω₀ = false} :=
            cond_map_equiv e P₀ hmS
          rw [indepFun_iff_measure_inter_preimage_eq_mul]
          intro s t hs ht
          have hpre : (V i ∘ e) ⁻¹' s ∩ (Θ i ∘ e) ⁻¹' t =
              e ⁻¹' (V i ⁻¹' s ∩ Θ i ⁻¹' t) := rfl
          have hpre1 : (V i ∘ e) ⁻¹' s = e ⁻¹' (V i ⁻¹' s) := rfl
          have hpre2 : (Θ i ∘ e) ⁻¹' t = e ⁻¹' (Θ i ⁻¹' t) := rfl
          rw [hpre, hpre1, hpre2,
            ← Measure.map_apply e.measurable ((hmV hs).inter (hch.measurable_claim i ht)),
            ← Measure.map_apply e.measurable (hmV hs),
            ← Measure.map_apply e.measurable (hch.measurable_claim i ht), hcond_e]
          exact hcond_false.measure_inter_preimage_eq_mul s t hs ht
        · rw [verifInfo_def, mutualInfoBits_def, mutualInfoRV_def]
          have hmS : MeasurableSet {ω₀ | T i ω₀ = true} :=
            (hch.measurable_type i) (measurableSet_singleton true)
          have hcond_e :
              (ProbabilityTheory.cond (P₀.map e.symm) {ω | (T i ∘ e) ω = true}).map e =
                ProbabilityTheory.cond P₀ {ω₀ | T i ω₀ = true} :=
            cond_map_equiv e P₀ hmS
          have hmap : (ProbabilityTheory.cond (P₀.map e.symm) {ω | (T i ∘ e) ω = true}).map
                (fun ω ↦ ((Θ i ∘ e) ω, (V i ∘ e) ω)) =
              (ProbabilityTheory.cond P₀ {ω₀ | T i ω₀ = true}).map
                (fun ω₀ ↦ (Θ i ω₀, V i ω₀)) := by
            change (ProbabilityTheory.cond (P₀.map e.symm) {ω | (T i ∘ e) ω = true}).map
                ((fun ω₀ ↦ (Θ i ω₀, V i ω₀)) ∘ e) = _
            rw [← Measure.map_map ((hch.measurable_claim i).prodMk hmV) e.measurable, hcond_e]
          rw [hmap, ← hinfo, verifInfo_def, mutualInfoBits_def, mutualInfoRV_def] }

/-- Concrete joint non-vacuity witness for `WeakScreeningFamily`: for every informative prevalence
$p \in (0, 1)$ (including $p \neq 1 / 2$), standard normal latent screening scores
$G_i \sim \mathcal{N}(0, 1)$ with Bayes-consistent logistic conditional type kernels and
side-channel verification $V_i = \mathbf{1}_{T_i}\,\mathrm{some}\,\Theta_i$ realize a
`WeakScreeningFamily Bool ℝ (Option Bool)` with $I_{\mathrm{ver}} = 1 > 0$. -/
theorem exists_gaussian_weakScreeningFamily {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∃ fam : WeakScreeningFamily Bool ℝ (Option Bool),
      fam.p = p ∧ fam.scoreLaw = gaussianReal 0 1 ∧ fam.Iver = 1 ∧ 0 < fam.Iver := by
  have hcont_cdf : Continuous (cdf (gaussianReal 0 1)) :=
    (continuous_cdf_iff_nullSingletonClass (gaussianReal 0 1)).2
      nullSingletonClass_gaussianReal_zero_one
  let e : ∀ K, ULift (Fin K → Bool × (ℝ × Bool)) ≃ᵐ (Fin K → Bool × (ℝ × Bool)) :=
    fun _ ↦ MeasurableEquiv.ulift
  refine ⟨{
    p := p
    Iver := 1
    scoreLaw := gaussianReal 0 1
    scoreLaw_prob := inferInstance
    scoreLaw_cont := hcont_cdf
    scoreLaw_mean := integral_id_gaussianReal_zero_one
    scoreLaw_sq := integral_sq_gaussianReal_zero_one
    scoreLaw_cube := integrable_abs_pow_three_gaussianReal_zero_one
    Ω := fun _ K ↦ ULift (Fin K → Bool × (ℝ × Bool))
    instMeas := fun _ K ↦ inferInstance
    P := fun ε K ↦ (gaussianWindowMeasure p ε K).map (e K).symm
    prob := fun ε K ↦
      have _ := isProbabilityMeasure_gaussianWindowMeasure p ε K
      (Measure.isProbabilityMeasure_map_iff (e K).symm.measurable.aemeasurable).2 inferInstance
    Θ := fun _ K i ω ↦ ((e K ω) i).1
    T := fun _ K i ω ↦ ((e K ω) i).2.2
    Z := fun _ K i ω ↦ ((e K ω) i).2.1
    G := fun _ K i ω ↦ ((e K ω) i).2.1
    V := fun _ K i ω ↦ if ((e K ω) i).2.2 then some ((e K ω) i).1 else none
    channel := fun ε K hε ↦
      have _ := isProbabilityMeasure_gaussianWindowMeasure p ε K
      isDecoupledClaimChannel_comp_equiv (e K) (gaussianWindow_isDecoupledClaimChannel hp hε K)
    weak_screening := fun ε K hε i ↦
      have _ := isProbabilityMeasure_gaussianWindowMeasure p ε K
      isWeakScreeningRecord_comp_equiv (e K) (gaussianWindow_isWeakScreeningRecord hp hε K i)
    map_score := fun ε K _ i ↦ by
      have _ := isProbabilityMeasure_gaussianRecordMeasure p ε
      have hmZ : Measurable (fun ω₀ : Fin K → Bool × (ℝ × Bool) ↦ (ω₀ i).2.1) :=
        measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i))
      have he_map : ((gaussianWindowMeasure p ε K).map (e K).symm).map (e K) =
          gaussianWindowMeasure p ε K := by
        rw [Measure.map_map (e K).measurable (e K).symm.measurable, (e K).self_comp_symm,
          Measure.map_id]
      change ((gaussianWindowMeasure p ε K).map (e K).symm).map
          ((fun ω₀ : Fin K → Bool × (ℝ × Bool) ↦ (ω₀ i).2.1) ∘ e K) = _
      rw [← Measure.map_map hmZ (e K).measurable, he_map]
      change (Measure.pi fun _ : Fin K ↦ gaussianRecordMeasure p ε).map
          ((Prod.fst ∘ Prod.snd) ∘ fun ω ↦ ω i) = _
      have hm_r : Measurable (Prod.fst ∘ Prod.snd : Bool × (ℝ × Bool) → ℝ) :=
        measurable_fst.comp measurable_snd
      rw [← Measure.map_map hm_r (measurable_pi_apply i),
        (measurePreserving_eval (fun _ : Fin K ↦ gaussianRecordMeasure p ε) i).map_eq,
        gaussianRecordMeasure_map_score] }, rfl, rfl, rfl, zero_lt_one⟩

end GaussianWeakScreeningWitness

end Papers.arxiv_2602_09127
