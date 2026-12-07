module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu,
   "Observer-Quotient Security: Composable Leakage Bounds for Hidden State Continuations",
   arXiv:2607.03610 (v1), https://arxiv.org/abs/2607.03610. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03610.QuotientDynamics

import PaperLib.MeasureTheory.Group.TranslationOverlap
import PaperLib.Probability.Coupling.DoeblinMinorization
import PaperLib.Probability.Coupling.MaximalCoupling
import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Observer-Quotient Security: Approximate Lifting, Hidden Continuations, and Composability

Formalizes approximate quotient lifting, deterministic and algebraic hidden continuations,
post-processing closure, sequential hybrid composition, observer refinement monotonicity,
approximate post-processing stability, and the Blackwell order interpretation for
`main.tex` (`arXiv:2607.03610v1`) on top of
`Papers.arxiv_2607_03610.Defs` and `QuotientDynamics`:

- One-step quotient defect (`quotientDefect`) and telescoping trace bounds
  (`telescoping_trace_bound`, `telescoping_trace_bound_of_compatible`,
  `oqsgAdvantage_le_of_telescoping_trace_bound`).
- Deterministic observers (`detObserver`), hidden continuations from non-injectivity
  (`noninjective_observer_admits_hidden_continuation`), linear invisible directions
  (`linear_kernel_invisible_direction`), finite separation between one-step observational
  fixedness and trace security (`oneStep_obsFixed_not_trace_secure`), and hidden continuation
  sets and submonoids (`hiddenContinuationSet`, `strictHiddenContinuationSet`,
  `local_monoid_hiddenContinuation`, `hiddenContinuationSubmonoid`).
- Post-processing of observer channels (`composeObserverChannel`, `observer_post_processing`,
  `obsEquiv_of_subset_postProcessing`, `observerDist_eq_of_subset_postProcessing`), sequential
  hybrid composition bounds (`hybrid_composition_bound`, `probTvDist_bind_right_le`,
  `hybrid_conditional_composition_bound`), and subset refinement monotonicity
  (`observerDist_mono_subset`, `obsEquiv_anti_subset`, `quotientRefinementMap`).
- Approximate observer equivalence stability (`epsObsEquiv_post_processing`) and Blackwell order
  refinement (`BlackwellMoreInformative`, `obsEquiv_blackwell_refinement`).

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal BigOperators

namespace Papers.arxiv_2607_03610

universe u v w

/-! ### Approximate Lifting and Telescoping Trace Bounds -/

section ApproximateLifting

variable {X : Type u} [MeasurableSpace X]

/-- One-step quotient transition defect `δ_Π(K₀, K₁)`, measuring the supremum over
`Π`-equivalent pairs `x ≡_Π x'` of the normalized total-variation distance between
`q_{Π#} K₀(x)` and `q_{Π#} K₁(x')`, clipped at `1` for unconditional boundedness. -/
noncomputable def quotientDefect (Pi : Set (ObserverChannel.{u, v} X))
    (K₀ K₁ : Kernel X X) : ℝ :=
  sSup {r : ℝ | ∃ x x' : X, ObsEquiv Pi x x' ∧
    r = min 1 (probTvDist ((K₀ x).map (quotientMap Pi)) ((K₁ x').map (quotientMap Pi)))}

/-- Definitional unfolding of `quotientDefect`. -/
theorem quotientDefect_def (Pi : Set (ObserverChannel.{u, v} X)) (K₀ K₁ : Kernel X X) :
    quotientDefect Pi K₀ K₁ =
      sSup {r : ℝ | ∃ x x' : X, ObsEquiv Pi x x' ∧
        r = min 1 (probTvDist ((K₀ x).map (quotientMap Pi))
          ((K₁ x').map (quotientMap Pi)))} := by rfl

/-- The one-step quotient defect is always nonnegative. -/
theorem quotientDefect_nonneg (Pi : Set (ObserverChannel.{u, v} X)) (K₀ K₁ : Kernel X X) :
    0 ≤ quotientDefect Pi K₀ K₁ :=
  Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ le_min zero_le_one (probTvDist_nonneg _ _)

/-- The one-step quotient defect is bounded above by `1`. -/
theorem quotientDefect_le_one (Pi : Set (ObserverChannel.{u, v} X)) (K₀ K₁ : Kernel X X) :
    quotientDefect Pi K₀ K₁ ≤ 1 :=
  Real.sSup_le (fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ min_le_left 1 _) zero_le_one

/-- Symmetry of `quotientDefect` in the two kernels `K₀` and `K₁`. -/
theorem quotientDefect_comm (Pi : Set (ObserverChannel.{u, v} X)) (K₀ K₁ : Kernel X X) :
    quotientDefect Pi K₀ K₁ = quotientDefect Pi K₁ K₀ := by
  rw [quotientDefect_def, quotientDefect_def]
  congr 1; ext r; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨x, x', h, hr⟩ ↦ ⟨x', x, obsEquiv_symm h, hr.trans (by rw [probTvDist_comm])⟩,
    fun ⟨x, x', h, hr⟩ ↦ ⟨x', x, obsEquiv_symm h, hr.trans (by rw [probTvDist_comm])⟩⟩

/-- For Markov transition kernels, `quotientDefect` equals the unclipped supremum of normalized
total-variation distances between quotient pushforwards. -/
theorem quotientDefect_eq_sSup (Pi : Set (ObserverChannel.{u, v} X))
    (K₀ K₁ : Kernel X X) [IsMarkovKernel K₀] [IsMarkovKernel K₁] :
    quotientDefect Pi K₀ K₁ =
      sSup {r : ℝ | ∃ x x' : X, ObsEquiv Pi x x' ∧
        r = probTvDist ((K₀ x).map (quotientMap Pi)) ((K₁ x').map (quotientMap Pi))} := by
  rw [quotientDefect_def]; congr 1; ext r; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, x', hxx', rfl⟩
    have hae₀ : AEMeasurable (quotientMap Pi) (K₀ x) := (measurable_quotientMap Pi).aemeasurable
    have hae₁ : AEMeasurable (quotientMap Pi) (K₁ x') := (measurable_quotientMap Pi).aemeasurable
    have _ : IsProbabilityMeasure ((K₀ x).map (quotientMap Pi)) := inferInstance
    have _ : IsProbabilityMeasure ((K₁ x').map (quotientMap Pi)) := inferInstance
    exact ⟨x, x', hxx', min_eq_right (probTvDist_le_one _ _)⟩
  · rintro ⟨x, x', hxx', rfl⟩
    have hae₀ : AEMeasurable (quotientMap Pi) (K₀ x) := (measurable_quotientMap Pi).aemeasurable
    have hae₁ : AEMeasurable (quotientMap Pi) (K₁ x') := (measurable_quotientMap Pi).aemeasurable
    have _ : IsProbabilityMeasure ((K₀ x).map (quotientMap Pi)) := inferInstance
    have _ : IsProbabilityMeasure ((K₁ x').map (quotientMap Pi)) := inferInstance
    exact ⟨x, x', hxx', (min_eq_right (probTvDist_le_one _ _)).symm⟩

/-- Pointwise bound on quotient pushforward TV distance by `quotientDefect` for Markov kernels. -/
theorem probTvDist_map_quotientMap_le_quotientDefect (Pi : Set (ObserverChannel.{u, v} X))
    (K₀ K₁ : Kernel X X) [IsMarkovKernel K₀] [IsMarkovKernel K₁] {x x' : X}
    (hxx' : ObsEquiv Pi x x') :
    probTvDist ((K₀ x).map (quotientMap Pi)) ((K₁ x').map (quotientMap Pi)) ≤
      quotientDefect Pi K₀ K₁ := by
  have hae₀ : AEMeasurable (quotientMap Pi) (K₀ x) := (measurable_quotientMap Pi).aemeasurable
  have hae₁ : AEMeasurable (quotientMap Pi) (K₁ x') := (measurable_quotientMap Pi).aemeasurable
  have _ : IsProbabilityMeasure ((K₀ x).map (quotientMap Pi)) := inferInstance
  have _ : IsProbabilityMeasure ((K₁ x').map (quotientMap Pi)) := inferInstance
  have hle : probTvDist ((K₀ x).map (quotientMap Pi)) ((K₁ x').map (quotientMap Pi)) =
      min 1 (probTvDist ((K₀ x).map (quotientMap Pi)) ((K₁ x').map (quotientMap Pi))) :=
    (min_eq_right (probTvDist_le_one _ _)).symm
  rw [hle, quotientDefect_def]
  exact le_csSup ⟨1, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ min_le_left 1 _⟩ ⟨x, x', hxx', rfl⟩

/-- Upper-bound criterion for `quotientDefect` from a uniform pointwise bound over equivalent
states. -/
theorem quotientDefect_le_of_forall (Pi : Set (ObserverChannel.{u, v} X))
    (K₀ K₁ : Kernel X X) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x x' : X, ObsEquiv Pi x x' →
      probTvDist ((K₀ x).map (quotientMap Pi)) ((K₁ x').map (quotientMap Pi)) ≤ b) :
    quotientDefect Pi K₀ K₁ ≤ b :=
  Real.sSup_le (fun _ ⟨x, x', hxx', hr⟩ ↦ hr ▸ (min_le_right 1 _).trans (h x x' hxx')) hb

/-- Quotient-compatible kernels with identical induced quotient kernels have zero quotient
defect. -/
theorem quotientDefect_eq_zero_of_compatible (Pi : Set (ObserverChannel.{u, v} X))
    (K₀ K₁ : Kernel X X) (hK₀ : IsQuotientCompatible Pi K₀)
    (hK₁ : IsQuotientCompatible Pi K₁)
    (hKbar : inducedQuotientKernel Pi K₀ hK₀ = inducedQuotientKernel Pi K₁ hK₁) :
    quotientDefect Pi K₀ K₁ = 0 := by
  refine le_antisymm (quotientDefect_le_of_forall Pi K₀ K₁ le_rfl fun x x' hxx' ↦ ?_)
    (quotientDefect_nonneg Pi K₀ K₁)
  have hq : quotientMap Pi x = quotientMap Pi x' := (quotientMap_eq_iff Pi x x').mpr hxx'
  have hpush : (K₀ x).map (quotientMap Pi) = (K₁ x').map (quotientMap Pi) := by
    rw [← inducedQuotientKernel_apply Pi K₀ hK₀ x, hKbar, hq,
      inducedQuotientKernel_apply Pi K₁ hK₁ x']
  rw [hpush, probTvDist_self]

/-- Kernel data-processing inequality for normalized total-variation distance. -/
theorem probTvDist_bind_left_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] (μ ν : Measure α) :
    probTvDist (μ.bind κ) (ν.bind κ) ≤ probTvDist μ ν := by
  rw [probTvDist_def, probTvDist_def]
  exact mul_le_mul_of_nonneg_left (MeasureTheory.tvDist_bind_le κ μ ν) (by positivity)

private lemma measureReal_bind_eq_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ]
    {B : Set β} (hB : MeasurableSet B) :
    (μ.bind κ).real B = ∫ x, (κ x).real B ∂μ := by
  rw [measureReal_def, Measure.bind_apply hB κ.aemeasurable]
  have htoReal : (∫⁻ x, κ x B ∂μ) = ∫⁻ x, ENNReal.ofReal ((κ x).real B) ∂μ :=
    lintegral_congr fun x ↦ by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [htoReal]
  have hint : Integrable (fun x ↦ (κ x).real B) μ :=
    Integrable.of_bound (κ.measurable_coe hB).ennreal_toReal.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  exact (integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) hint.aestronglyMeasurable).symm

/-- Uniform conditional kernel bound on normalized total-variation distance between binds. -/
theorem probTvDist_bind_right_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (κ₀ κ₁ : Kernel α β)
    [IsMarkovKernel κ₀] [IsMarkovKernel κ₁] {ε : ℝ}
    (hbound : ∀ x : α, probTvDist (κ₀ x) (κ₁ x) ≤ ε) :
    probTvDist (μ.bind κ₀) (μ.bind κ₁) ≤ ε := by
  have hne : Nonempty α := by
    by_contra hempty
    have h0empty : IsEmpty α := not_nonempty_iff.mp hempty
    have h1 : (μ Set.univ : ℝ≥0∞) = 1 := measure_univ
    simp [Set.univ_eq_empty_iff.mpr h0empty] at h1
  have _ : IsProbabilityMeasure (μ.bind κ₀) := inferInstance
  have _ : IsProbabilityMeasure (μ.bind κ₁) := inferInstance
  have hε : 0 ≤ ε := (probTvDist_nonneg _ _).trans (hbound (Classical.arbitrary α))
  rw [probTvDist_eq_iSup_abs_measureReal_sub]
  refine ciSup_le fun B ↦ ?_
  by_cases hB : MeasurableSet B
  · rw [ciSup_pos hB]
    have hi₀ : Integrable (fun x ↦ (κ₀ x).real B) μ :=
      Integrable.of_bound (κ₀.measurable_coe hB).ennreal_toReal.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have hi₁ : Integrable (fun x ↦ (κ₁ x).real B) μ :=
      Integrable.of_bound (κ₁.measurable_coe hB).ennreal_toReal.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    rw [measureReal_bind_eq_integral μ κ₀ hB, measureReal_bind_eq_integral μ κ₁ hB,
      ← integral_sub hi₀ hi₁]
    calc |∫ x, ((κ₀ x).real B - (κ₁ x).real B) ∂μ|
        ≤ ∫ x, |(κ₀ x).real B - (κ₁ x).real B| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _, ε ∂μ := integral_mono (hi₀.sub hi₁).abs (integrable_const ε) fun x ↦
          (abs_measureReal_sub_le_probTvDist (κ₀ x) (κ₁ x) hB).trans (hbound x)
      _ = ε := by simp
  · rw [ciSup_neg hB, Real.sSup_empty]
    exact hε

private lemma map_stateExtendKernel_quotTraj {Pi : Set (ObserverChannel.{u, v} X)}
    {K : Kernel X X} [IsMarkovKernel K] (hK : IsQuotientCompatible Pi K) (n : ℕ)
    (x : (t : Fin (n + 1)) → X) :
    ((stateExtendKernel K n) x).map (fun y t ↦ quotientMap Pi (y t)) =
      stateExtendKernel (inducedQuotientKernel Pi K hK) n (fun t ↦ quotientMap Pi (x t)) := by
  have hqn1 : Measurable (fun (y : (t : Fin (n + 2)) → X) t ↦ quotientMap Pi (y t)) :=
    Measurable.of_eval fun t ↦ (measurable_quotientMap Pi).comp (measurable_pi_apply t)
  have hf_x : Measurable (fun z : X ↦ (Fin.snoc x z : (t : Fin (n + 2)) → X)) :=
    measurable_pi_iff.2 <| Fin.lastCases (by simp only [Fin.snoc_last]; exact measurable_id)
      (fun _ ↦ by simp only [Fin.snoc_castSucc]; exact measurable_const)
  have hf_q : Measurable (fun z : ObsQuotient X Pi ↦
      (Fin.snoc (fun t ↦ quotientMap Pi (x t)) z : (t : Fin (n + 2)) → ObsQuotient X Pi)) :=
    measurable_pi_iff.2 <| Fin.lastCases (by simp only [Fin.snoc_last]; exact measurable_id)
      (fun _ ↦ by simp only [Fin.snoc_castSucc]; exact measurable_const)
  rw [stateExtendKernel_apply K n x,
    stateExtendKernel_apply (inducedQuotientKernel Pi K hK) n (fun t ↦ quotientMap Pi (x t)),
    Measure.map_map hqn1 hf_x, inducedQuotientKernel_apply,
    Measure.map_map hf_q (measurable_quotientMap Pi)]
  congr 1
  exact funext fun _ ↦ funext <| Fin.lastCases
    (by simp only [Function.comp_apply, Fin.snoc_last])
    (fun _ ↦ by simp only [Function.comp_apply, Fin.snoc_castSucc])

private lemma probTvDist_markovChainLawFrom_quotMap_le_of_compatible
    (Pi : Set (ObserverChannel.{u, v} X)) (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (K₀ K₁ : Kernel X X) [IsMarkovKernel K₀] [IsMarkovKernel K₁]
    (hK₀ : IsQuotientCompatible Pi K₀) {δ η : ℝ} (hδ : quotientDefect Pi K₀ K₁ ≤ δ)
    (hη : probTvDist (μ₀.map (quotientMap Pi)) (μ₁.map (quotientMap Pi)) ≤ η) :
    ∀ T : ℕ, probTvDist ((markovChainLawFrom μ₀ K₀ T).map (fun x t ↦ quotientMap Pi (x t)))
      ((markovChainLawFrom μ₁ K₁ T).map (fun x t ↦ quotientMap Pi (x t))) ≤ η + (T : ℝ) * δ
  | 0 => by
    have hq0 : Measurable (fun (x : Fin 1 → X) t ↦ quotientMap Pi (x t)) :=
      Measurable.of_eval fun t ↦ (measurable_quotientMap Pi).comp (measurable_pi_apply t)
    have hf1 : Measurable (fun x : X ↦ fun _ : Fin 1 ↦ x) :=
      Measurable.of_eval fun _ ↦ measurable_id
    have hf2 : Measurable (fun q : ObsQuotient X Pi ↦ fun _ : Fin 1 ↦ q) :=
      Measurable.of_eval fun _ ↦ measurable_id
    rw [markovChainLawFrom_zero, markovChainLawFrom_zero, Measure.map_map hq0 hf1,
      Measure.map_map hq0 hf1]
    have hcomp : ((fun (x : Fin 1 → X) t ↦ quotientMap Pi (x t)) ∘ (fun x (_ : Fin 1) ↦ x)) =
        (fun q (_ : Fin 1) ↦ q) ∘ quotientMap Pi := rfl
    rw [hcomp, ← Measure.map_map hf2 (measurable_quotientMap Pi),
      ← Measure.map_map hf2 (measurable_quotientMap Pi)]
    simpa using (probTvDist_map_le hf2 (μ₀.map (quotientMap Pi))
      (μ₁.map (quotientMap Pi))).trans hη
  | n + 1 => by
    have ih := probTvDist_markovChainLawFrom_quotMap_le_of_compatible Pi μ₀ μ₁ K₀ K₁ hK₀ hδ hη n
    let qn := fun (x : (t : Fin (n + 1)) → X) t ↦ quotientMap Pi (x t)
    let qn1 := fun (x : (t : Fin (n + 2)) → X) t ↦ quotientMap Pi (x t)
    have hqn : Measurable qn :=
      Measurable.of_eval fun t ↦ (measurable_quotientMap Pi).comp (measurable_pi_apply t)
    have hqn1 : Measurable qn1 :=
      Measurable.of_eval fun t ↦ (measurable_quotientMap Pi).comp (measurable_pi_apply t)
    let extKbar := stateExtendKernel (inducedQuotientKernel Pi K₀ hK₀) n
    let extK0q := (stateExtendKernel K₀ n).map qn1
    let extK1q := (stateExtendKernel K₁ n).map qn1
    have _ : IsMarkovKernel extK0q := Kernel.IsMarkovKernel.map _ hqn1
    have _ : IsMarkovKernel extK1q := Kernel.IsMarkovKernel.map _ hqn1
    have hcongr : ∀ x, ((stateExtendKernel K₀ n) x).map qn1 = extKbar (qn x) :=
      fun x ↦ map_stateExtendKernel_quotTraj hK₀ n x
    have hmid0 : ((markovChainLawFrom μ₀ K₀ (n + 1)).map qn1) =
        ((markovChainLawFrom μ₀ K₀ n).map qn).bind extKbar := by
      rw [markovChainLawFrom_succ,
        Measure.map_bind (stateExtendKernel K₀ n).aemeasurable hqn1.aemeasurable]
      simp_rw [hcongr]; exact (Measure.bind_map hqn.aemeasurable extKbar.aemeasurable).symm
    have hmid1_compat : (((markovChainLawFrom μ₁ K₁ n).bind (stateExtendKernel K₀ n)).map qn1) =
        ((markovChainLawFrom μ₁ K₁ n).map qn).bind extKbar := by
      rw [Measure.map_bind (stateExtendKernel K₀ n).aemeasurable hqn1.aemeasurable]
      simp_rw [hcongr]; exact (Measure.bind_map hqn.aemeasurable extKbar.aemeasurable).symm
    have hbind0 : (((markovChainLawFrom μ₁ K₁ n).bind (stateExtendKernel K₀ n)).map qn1) =
        (markovChainLawFrom μ₁ K₁ n).bind extK0q := by
      rw [Measure.map_bind (stateExtendKernel K₀ n).aemeasurable hqn1.aemeasurable]
      exact Measure.bind_congr_right (Filter.Eventually.of_forall fun x ↦
        (Kernel.map_apply _ hqn1 x).symm)
    have hbind1 : ((markovChainLawFrom μ₁ K₁ (n + 1)).map qn1) =
        (markovChainLawFrom μ₁ K₁ n).bind extK1q := by
      rw [markovChainLawFrom_succ,
        Measure.map_bind (stateExtendKernel K₁ n).aemeasurable hqn1.aemeasurable]
      exact Measure.bind_congr_right (Filter.Eventually.of_forall fun x ↦
        (Kernel.map_apply _ hqn1 x).symm)
    have hstep_bound : ∀ x : (t : Fin (n + 1)) → X, probTvDist (extK0q x) (extK1q x) ≤ δ := by
      intro x
      rw [Kernel.map_apply _ hqn1 x, Kernel.map_apply _ hqn1 x,
        stateExtendKernel_apply K₀ n x, stateExtendKernel_apply K₁ n x]
      have hfx : Measurable (fun y : X ↦ (Fin.snoc x y : (t : Fin (n + 2)) → X)) :=
        measurable_pi_iff.2 <| Fin.lastCases (by simp only [Fin.snoc_last]; exact measurable_id)
          (fun _ ↦ by simp only [Fin.snoc_castSucc]; exact measurable_const)
      have hfq : Measurable (fun q : ObsQuotient X Pi ↦
          (Fin.snoc (qn x) q : (t : Fin (n + 2)) → ObsQuotient X Pi)) :=
        measurable_pi_iff.2 <| Fin.lastCases (by simp only [Fin.snoc_last]; exact measurable_id)
          (fun _ ↦ by simp only [Fin.snoc_castSucc]; exact measurable_const)
      rw [Measure.map_map hqn1 hfx, Measure.map_map hqn1 hfx]
      have hcomp_snoc : qn1 ∘ (fun y : X ↦ (Fin.snoc x y : (t : Fin (n + 2)) → X)) =
          (fun q : ObsQuotient X Pi ↦
            (Fin.snoc (qn x) q : (t : Fin (n + 2)) → ObsQuotient X Pi)) ∘ quotientMap Pi :=
        funext fun _ ↦ funext <| Fin.lastCases
          (by simp only [Function.comp_apply, Fin.snoc_last, qn1])
          (fun _ ↦ by simp only [Function.comp_apply, Fin.snoc_castSucc, qn1, qn])
      rw [hcomp_snoc, ← Measure.map_map hfq (measurable_quotientMap Pi),
        ← Measure.map_map hfq (measurable_quotientMap Pi)]
      exact (probTvDist_map_le hfq _ _).trans
        ((probTvDist_map_quotientMap_le_quotientDefect Pi K₀ K₁
          (obsEquiv_refl Pi (x (Fin.last n)))).trans hδ)
    have hae_mid :
        AEMeasurable qn1 ((markovChainLawFrom μ₁ K₁ n).bind (stateExtendKernel K₀ n)) :=
      hqn1.aemeasurable
    have _ : IsProbabilityMeasure
        (((markovChainLawFrom μ₁ K₁ n).bind (stateExtendKernel K₀ n)).map qn1) := inferInstance
    have htri := probTvDist_triangle ((markovChainLawFrom μ₀ K₀ (n + 1)).map qn1)
      (((markovChainLawFrom μ₁ K₁ n).bind (stateExtendKernel K₀ n)).map qn1)
      ((markovChainLawFrom μ₁ K₁ (n + 1)).map qn1)
    have h1 : probTvDist ((markovChainLawFrom μ₀ K₀ (n + 1)).map qn1)
        (((markovChainLawFrom μ₁ K₁ n).bind (stateExtendKernel K₀ n)).map qn1) ≤
        η + (n : ℝ) * δ := by
      rw [hmid0, hmid1_compat]; exact (probTvDist_bind_left_le extKbar _ _).trans ih
    have h2 : probTvDist (((markovChainLawFrom μ₁ K₁ n).bind (stateExtendKernel K₀ n)).map qn1)
        ((markovChainLawFrom μ₁ K₁ (n + 1)).map qn1) ≤ δ := by
      rw [hbind0, hbind1]
      exact probTvDist_bind_right_le (markovChainLawFrom μ₁ K₁ n) extK0q extK1q hstep_bound
    calc probTvDist ((markovChainLawFrom μ₀ K₀ (n + 1)).map qn1)
          ((markovChainLawFrom μ₁ K₁ (n + 1)).map qn1)
        ≤ (η + (n : ℝ) * δ) + δ := htri.trans (add_le_add h1 h2)
      _ = η + (((n + 1 : ℕ) : ℝ) * δ) := by push_cast; ring

/-- **Telescoping trace bound (quotient-compatible reference kernel)**: on any measurable state
space, if `K₀` is `Pi`-compatible, `quotientDefect Pi K₀ K₁ ≤ δ`, and the initial quotient
pushforwards are within `η` in normalized total variation, then for every finite horizon `T` and
non-adaptive Markov observer schedule `π`, the transcript laws lie within `η + T * δ`. -/
theorem telescoping_trace_bound_of_compatible
    (Pi : Set (ObserverChannel.{u, v} X)) (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (K₀ K₁ : Kernel X X) [IsMarkovKernel K₀] [IsMarkovKernel K₁]
    (hK₀ : IsQuotientCompatible Pi K₀) {δ η : ℝ} (hδ : quotientDefect Pi K₀ K₁ ≤ δ)
    (hη : probTvDist (μ₀.map (quotientMap Pi)) (μ₁.map (quotientMap Pi)) ≤ η)
    (T : ℕ) (π : (t : Fin (T + 1)) → ObserverChannel.{u, v} X)
    (hπ : ∀ t, π t ∈ Pi) (hmk : ∀ t, IsMarkovKernel (π t).kernel) :
    probTvDist (transcriptLawFrom μ₀ K₀ T π) (transcriptLawFrom μ₁ K₁ T π) ≤ η + (T : ℝ) * δ := by
  have _ : IsMarkovKernel (quotObsTrajectoryKernel T Pi π hπ) :=
    isMarkovKernel_quotObsTrajectoryKernel T Pi π hπ hmk
  rw [transcriptLawFrom_eq_quotBind μ₀ K₀ T Pi π hπ hmk,
    transcriptLawFrom_eq_quotBind μ₁ K₁ T Pi π hπ hmk]
  exact (probTvDist_bind_left_le (quotObsTrajectoryKernel T Pi π hπ) _ _).trans
    (probTvDist_markovChainLawFrom_quotMap_le_of_compatible Pi μ₀ μ₁ K₀ K₁ hK₀ hδ hη T)

private lemma measurableSet_of_countable {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Set α) : MeasurableSet s := by
  rw [← Set.biUnion_of_singleton s]
  exact MeasurableSet.biUnion (Set.to_countable s) fun _ _ ↦ measurableSet_singleton _

private lemma measurable_of_countable {α β : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun _ _ ↦ measurableSet_of_countable _

private lemma measurableSingletonClass_obsQuotient [Countable X] [MeasurableSingletonClass X]
    (Pi : Set (ObserverChannel.{u, v} X)) : MeasurableSingletonClass (ObsQuotient X Pi) :=
  ⟨fun _ ↦ measurableSet_quotient.mpr (measurableSet_of_countable _)⟩

private noncomputable def fiberCondKernel [Countable X] [MeasurableSingletonClass X]
    (Pi : Set (ObserverChannel.{u, v} X)) (μ : Measure X) :
    Kernel (ObsQuotient X Pi) X :=
  have _ : Countable (ObsQuotient X Pi) :=
    Function.Surjective.countable (surjective_quotientMap Pi)
  have _ : MeasurableSingletonClass (ObsQuotient X Pi) := measurableSingletonClass_obsQuotient Pi
  { toFun := fun q ↦
      if (0 : ℝ≥0∞) < (μ.map (quotientMap Pi)) {q} then
        ((μ.map (quotientMap Pi)) {q})⁻¹ • μ.restrict (quotientMap Pi ⁻¹' {q})
      else μ
    measurable' := measurable_of_countable _ }

private lemma isMarkovKernel_fiberCondKernel [Countable X] [MeasurableSingletonClass X]
    (Pi : Set (ObserverChannel.{u, v} X)) (μ : Measure X) [IsProbabilityMeasure μ] :
    IsMarkovKernel (fiberCondKernel Pi μ) := by
  have _ : MeasurableSingletonClass (ObsQuotient X Pi) := measurableSingletonClass_obsQuotient Pi
  refine ⟨fun q ↦ ⟨?_⟩⟩
  change (if (0 : ℝ≥0∞) < (μ.map (quotientMap Pi)) {q} then
    ((μ.map (quotientMap Pi)) {q})⁻¹ • μ.restrict (quotientMap Pi ⁻¹' {q}) else μ) Set.univ = 1
  split_ifs with hpos
  · have hmap : (μ.map (quotientMap Pi)) {q} = μ (quotientMap Pi ⁻¹' {q}) :=
      Measure.map_apply (measurable_quotientMap Pi) (measurableSet_singleton q)
    simp only [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, ← hmap]
    exact ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ _)
  · exact measure_univ

private lemma bind_fiberCondKernel [Countable X] [MeasurableSingletonClass X]
    (Pi : Set (ObserverChannel.{u, v} X)) (μ : Measure X) [IsProbabilityMeasure μ] :
    (μ.map (quotientMap Pi)).bind (fiberCondKernel Pi μ) = μ := by
  classical
  have _ : Countable (ObsQuotient X Pi) :=
    Function.Surjective.countable (surjective_quotientMap Pi)
  have _ : MeasurableSingletonClass (ObsQuotient X Pi) := measurableSingletonClass_obsQuotient Pi
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton x) (fiberCondKernel Pi μ).aemeasurable,
    lintegral_countable']
  have hsingle : fiberCondKernel Pi μ (quotientMap Pi x) {x} *
      (μ.map (quotientMap Pi)) {quotientMap Pi x} = μ {x} := by
    change (if (0 : ℝ≥0∞) < (μ.map (quotientMap Pi)) {quotientMap Pi x} then
        ((μ.map (quotientMap Pi)) {quotientMap Pi x})⁻¹ •
          μ.restrict (quotientMap Pi ⁻¹' {quotientMap Pi x})
      else μ) {x} * (μ.map (quotientMap Pi)) {quotientMap Pi x} = μ {x}
    split_ifs with hpos
    · have hmem : {x} ∩ quotientMap Pi ⁻¹' {quotientMap Pi x} = ({x} : Set X) := by ext y; simp
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton x), hmem,
        mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel hpos.ne' (measure_ne_top _ _), one_mul]
    · have hzero : (μ.map (quotientMap Pi)) {quotientMap Pi x} = 0 := by
        simpa using not_lt.mp hpos
      have hle : μ {x} ≤ (μ.map (quotientMap Pi)) {quotientMap Pi x} := by
        rw [Measure.map_apply (measurable_quotientMap Pi) (measurableSet_singleton _)]
        exact measure_mono fun y hy ↦ by simp only [Set.mem_singleton_iff] at hy; simp [hy]
      rw [hzero, mul_zero, le_antisymm (hle.trans_eq hzero) bot_le]
  have hterm : ∀ q : ObsQuotient X Pi,
      fiberCondKernel Pi μ q {x} * (μ.map (quotientMap Pi)) {q} =
        if q = quotientMap Pi x then μ {x} else 0 := fun q ↦ by
    by_cases hq : q = quotientMap Pi x
    · subst hq; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hsingle]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hq h).elim]
      by_cases hpos : (0 : ℝ≥0∞) < (μ.map (quotientMap Pi)) {q}
      · have hdisj : {x} ∩ quotientMap Pi ⁻¹' {q} = (∅ : Set X) := by
          ext y; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_preimage,
            Set.mem_empty_iff_false, iff_false, not_and]; rintro rfl hqy; exact hq hqy.symm
        change (if (0 : ℝ≥0∞) < (μ.map (quotientMap Pi)) {q} then
          ((μ.map (quotientMap Pi)) {q})⁻¹ • μ.restrict (quotientMap Pi ⁻¹' {q})
          else μ) {x} * (μ.map (quotientMap Pi)) {q} = 0
        rw [ite_eq_left_iff.mpr fun h ↦ (h hpos).elim, smul_apply, smul_eq_mul,
          Measure.restrict_apply (measurableSet_singleton x), hdisj, measure_empty,
          mul_zero, zero_mul]
      · have hzero : (μ.map (quotientMap Pi)) {q} = 0 := by simpa using not_lt.mp hpos
        rw [hzero, mul_zero]
  simp_rw [hterm]; exact tsum_ite_eq (quotientMap Pi x) (fun _ ↦ μ {x})

private noncomputable def liftQuotientCoupling [Countable X] [MeasurableSingletonClass X]
    (Pi : Set (ObserverChannel.{u, v} X)) (α β : Measure X) : Measure (X × X) :=
  have _ : Countable (ObsQuotient X Pi) :=
    Function.Surjective.countable (surjective_quotientMap Pi)
  have _ : MeasurableSingletonClass (ObsQuotient X Pi) := measurableSingletonClass_obsQuotient Pi
  let pairKer : Kernel (ObsQuotient X Pi × ObsQuotient X Pi) (X × X) :=
    { toFun := fun p ↦ (fiberCondKernel Pi α p.1).prod (fiberCondKernel Pi β p.2)
      measurable' := measurable_of_countable _ }
  (dobrushinCoupling (α.map (quotientMap Pi)) (β.map (quotientMap Pi))).bind pairKer

private lemma isCoupling_liftQuotientCoupling [Countable X] [MeasurableSingletonClass X]
    (Pi : Set (ObserverChannel.{u, v} X)) (α β : Measure X)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    IsCoupling (liftQuotientCoupling Pi α β) α β := by
  have _ : Countable (ObsQuotient X Pi) :=
    Function.Surjective.countable (surjective_quotientMap Pi)
  have _ : MeasurableSingletonClass (ObsQuotient X Pi) := measurableSingletonClass_obsQuotient Pi
  have _ : IsMarkovKernel (fiberCondKernel Pi α) := isMarkovKernel_fiberCondKernel Pi α
  have _ : IsMarkovKernel (fiberCondKernel Pi β) := isMarkovKernel_fiberCondKernel Pi β
  have haeα : AEMeasurable (quotientMap Pi) α := (measurable_quotientMap Pi).aemeasurable
  have haeβ : AEMeasurable (quotientMap Pi) β := (measurable_quotientMap Pi).aemeasurable
  have _ : IsProbabilityMeasure (α.map (quotientMap Pi)) := inferInstance
  have _ : IsProbabilityMeasure (β.map (quotientMap Pi)) := inferInstance
  let γ := dobrushinCoupling (α.map (quotientMap Pi)) (β.map (quotientMap Pi))
  have hγ : IsCoupling γ (α.map (quotientMap Pi)) (β.map (quotientMap Pi)) :=
    isCoupling_dobrushinCoupling (measure_univ.trans measure_univ.symm)
  let pairKer : Kernel (ObsQuotient X Pi × ObsQuotient X Pi) (X × X) :=
    { toFun := fun p ↦ (fiberCondKernel Pi α p.1).prod (fiberCondKernel Pi β p.2)
      measurable' := measurable_of_countable _ }
  have hp_fst : (liftQuotientCoupling Pi α β).fst = α := by
    rw [Measure.fst, liftQuotientCoupling,
      Measure.map_bind pairKer.aemeasurable measurable_fst.aemeasurable]
    have hker_fst : (fun p : ObsQuotient X Pi × ObsQuotient X Pi ↦ (pairKer p).map Prod.fst) =
        fun p ↦ fiberCondKernel Pi α p.1 := funext fun p ↦ by
      change ((fiberCondKernel Pi α p.1).prod (fiberCondKernel Pi β p.2)).fst = _
      exact Measure.fst_prod
    rw [hker_fst,
      ← Measure.bind_map measurable_fst.aemeasurable (fiberCondKernel Pi α).aemeasurable]
    change γ.fst.bind (fiberCondKernel Pi α) = α
    rw [hγ.fst_eq, bind_fiberCondKernel]
  have hp_snd : (liftQuotientCoupling Pi α β).snd = β := by
    rw [Measure.snd, liftQuotientCoupling,
      Measure.map_bind pairKer.aemeasurable measurable_snd.aemeasurable]
    have hker_snd : (fun p : ObsQuotient X Pi × ObsQuotient X Pi ↦ (pairKer p).map Prod.snd) =
        fun p ↦ fiberCondKernel Pi β p.2 := funext fun p ↦ by
      change ((fiberCondKernel Pi α p.1).prod (fiberCondKernel Pi β p.2)).snd = _
      exact Measure.snd_prod
    rw [hker_snd,
      ← Measure.bind_map measurable_snd.aemeasurable (fiberCondKernel Pi β).aemeasurable]
    change γ.snd.bind (fiberCondKernel Pi β) = β
    rw [hγ.snd_eq, bind_fiberCondKernel]
  exact ⟨hp_fst, hp_snd⟩

private lemma liftQuotientCoupling_ne_le [Countable X] [MeasurableSingletonClass X]
    (Pi : Set (ObserverChannel.{u, v} X)) (α β : Measure X)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    liftQuotientCoupling Pi α β {p : X × X | quotientMap Pi p.1 ≠ quotientMap Pi p.2} ≤
      ENNReal.ofReal (probTvDist (α.map (quotientMap Pi)) (β.map (quotientMap Pi))) := by
  have _ : Countable (ObsQuotient X Pi) :=
    Function.Surjective.countable (surjective_quotientMap Pi)
  have _ : MeasurableSingletonClass (ObsQuotient X Pi) := measurableSingletonClass_obsQuotient Pi
  have haeα : AEMeasurable (quotientMap Pi) α := (measurable_quotientMap Pi).aemeasurable
  have haeβ : AEMeasurable (quotientMap Pi) β := (measurable_quotientMap Pi).aemeasurable
  have _ : IsProbabilityMeasure (α.map (quotientMap Pi)) := inferInstance
  have _ : IsProbabilityMeasure (β.map (quotientMap Pi)) := inferInstance
  have huniv : (α.map (quotientMap Pi)) Set.univ = (β.map (quotientMap Pi)) Set.univ :=
    measure_univ.trans measure_univ.symm
  let γ := dobrushinCoupling (α.map (quotientMap Pi)) (β.map (quotientMap Pi))
  have hγ : IsCoupling γ (α.map (quotientMap Pi)) (β.map (quotientMap Pi)) :=
    isCoupling_dobrushinCoupling huniv
  let pairKer : Kernel (ObsQuotient X Pi × ObsQuotient X Pi) (X × X) :=
    { toFun := fun p ↦ (fiberCondKernel Pi α p.1).prod (fiberCondKernel Pi β p.2)
      measurable' := measurable_of_countable _ }
  let D : Set (X × X) := {p : X × X | quotientMap Pi p.1 ≠ quotientMap Pi p.2}
  have hD : MeasurableSet D := measurableSet_of_countable D
  have hγ_diag : γ (diagonal (ObsQuotient X Pi))ᶜ =
      ENNReal.ofReal (probTvDist (α.map (quotientMap Pi)) (β.map (quotientMap Pi))) := by
    have h2r := two_mul_dobrushinCoupling_real_compl_diagonal huniv
    have hptv : γ.real (diagonal (ObsQuotient X Pi))ᶜ =
        probTvDist (α.map (quotientMap Pi)) (β.map (quotientMap Pi)) := by
      rw [probTvDist_def, ← h2r]; ring
    have _ : IsFiniteMeasure γ :=
      instIsFiniteMeasureDobrushinCoupling (α.map (quotientMap Pi)) (β.map (quotientMap Pi))
    rw [← hptv, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top γ _)]
  rw [← hγ_diag, liftQuotientCoupling, Measure.bind_apply hD pairKer.aemeasurable,
    lintegral_countable']
  have hdiag_set : MeasurableSet (diagonal (ObsQuotient X Pi))ᶜ := measurableSet_of_countable _
  have hterm : ∀ p : ObsQuotient X Pi × ObsQuotient X Pi,
      pairKer p D * γ {p} ≤
        (diagonal (ObsQuotient X Pi))ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) p * γ {p} := by
    rintro ⟨q₀, q₁⟩
    by_cases hq : q₀ = q₁
    · subst hq
      rw [Set.indicator_of_notMem (by simp [Set.diagonal]), zero_mul]
      by_cases hγ0 : γ {(q₀, q₀)} = 0
      · rw [hγ0, mul_zero]
      · have hpos_γ : (0 : ℝ≥0∞) < γ {(q₀, q₀)} := pos_iff_ne_zero.mpr hγ0
        have hpos_α : (0 : ℝ≥0∞) < (α.map (quotientMap Pi)) {q₀} := by
          rw [← hγ.fst_eq, Measure.fst_apply (measurableSet_singleton q₀)]
          exact hpos_γ.trans_le (measure_mono fun p hp ↦ by
            simp only [Set.mem_singleton_iff] at hp; simp [hp])
        have hpos_β : (0 : ℝ≥0∞) < (β.map (quotientMap Pi)) {q₀} := by
          rw [← hγ.snd_eq, Measure.snd_apply (measurableSet_singleton q₀)]
          exact hpos_γ.trans_le (measure_mono fun p hp ↦ by
            simp only [Set.mem_singleton_iff] at hp; simp [hp])
        have hsupp : pairKer (q₀, q₀) D = 0 := by
          have hsub : D ⊆ (quotientMap Pi ⁻¹' {q₀})ᶜ ×ˢ Set.univ ∪
              Set.univ ×ˢ (quotientMap Pi ⁻¹' {q₀})ᶜ := by
            rintro ⟨x, x'⟩ hx
            by_cases hx0 : quotientMap Pi x = q₀
            · right; exact ⟨trivial, fun hx1 ↦ hx (hx0.trans hx1.symm)⟩
            · left; exact ⟨hx0, trivial⟩
          refine le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_)) bot_le
          change ((fiberCondKernel Pi α q₀).prod (fiberCondKernel Pi β q₀))
              ((quotientMap Pi ⁻¹' {q₀})ᶜ ×ˢ Set.univ) +
            ((fiberCondKernel Pi α q₀).prod (fiberCondKernel Pi β q₀))
              (Set.univ ×ˢ (quotientMap Pi ⁻¹' {q₀})ᶜ) ≤ 0
          rw [Measure.prod_prod, Measure.prod_prod]
          have hf1 : fiberCondKernel Pi α q₀ (quotientMap Pi ⁻¹' {q₀})ᶜ = 0 := by
            change (if (0 : ℝ≥0∞) < (α.map (quotientMap Pi)) {q₀} then
              ((α.map (quotientMap Pi)) {q₀})⁻¹ • α.restrict (quotientMap Pi ⁻¹' {q₀})
              else α) (quotientMap Pi ⁻¹' {q₀})ᶜ = 0
            rw [ite_eq_left_iff.mpr fun h ↦ (h hpos_α).elim]
            simp [Measure.restrict_apply (measurableSet_of_countable _)]
          have hf2 : fiberCondKernel Pi β q₀ (quotientMap Pi ⁻¹' {q₀})ᶜ = 0 := by
            change (if (0 : ℝ≥0∞) < (β.map (quotientMap Pi)) {q₀} then
              ((β.map (quotientMap Pi)) {q₀})⁻¹ • β.restrict (quotientMap Pi ⁻¹' {q₀})
              else β) (quotientMap Pi ⁻¹' {q₀})ᶜ = 0
            rw [ite_eq_left_iff.mpr fun h ↦ (h hpos_β).elim]
            simp [Measure.restrict_apply (measurableSet_of_countable _)]
          rw [hf1, zero_mul, hf2, mul_zero, zero_add]
        rw [hsupp, zero_mul]
    · rw [Set.indicator_of_mem (hq : (q₀, q₁) ∈ (diagonal (ObsQuotient X Pi))ᶜ), one_mul]
      have _ : IsMarkovKernel (fiberCondKernel Pi α) := isMarkovKernel_fiberCondKernel Pi α
      have _ : IsMarkovKernel (fiberCondKernel Pi β) := isMarkovKernel_fiberCondKernel Pi β
      have _ : IsProbabilityMeasure (pairKer (q₀, q₁)) := by
        change IsProbabilityMeasure ((fiberCondKernel Pi α q₀).prod (fiberCondKernel Pi β q₁))
        infer_instance
      have hle1 : pairKer (q₀, q₁) D ≤ 1 := (measure_mono (subset_univ _)).trans_eq measure_univ
      exact (mul_le_mul_of_nonneg_right hle1 bot_le).trans_eq (one_mul _)
  rw [← lintegral_countable']
  calc (∫⁻ p, pairKer p D ∂γ)
      ≤ ∫⁻ p, (diagonal (ObsQuotient X Pi))ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂γ := by
        rw [lintegral_countable', lintegral_countable']; exact tsum_le_tsum hterm
    _ = γ (diagonal (ObsQuotient X Pi))ᶜ := by
        rw [lintegral_indicator hdiag_set, setLIntegral_one]

private lemma exists_coupled_markovChainLawFrom [Countable X] [MeasurableSingletonClass X]
    (Pi : Set (ObserverChannel.{u, v} X)) (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (K₀ K₁ : Kernel X X) [IsMarkovKernel K₀] [IsMarkovKernel K₁]
    {δ η : ℝ} (hδ : quotientDefect Pi K₀ K₁ ≤ δ)
    (hη : probTvDist (μ₀.map (quotientMap Pi)) (μ₁.map (quotientMap Pi)) ≤ η) :
    ∀ T : ℕ, ∃ Γ : Measure (((t : Fin (T + 1)) → X) × ((t : Fin (T + 1)) → X)),
      IsCoupling Γ (markovChainLawFrom μ₀ K₀ T) (markovChainLawFrom μ₁ K₁ T) ∧
      Γ {p | ∃ t : Fin (T + 1), quotientMap Pi (p.1 t) ≠ quotientMap Pi (p.2 t)} ≤
        ENNReal.ofReal (η + (T : ℝ) * δ)
  | 0 => by
    let γ0 := liftQuotientCoupling Pi μ₀ μ₁
    have hγ0 : IsCoupling γ0 μ₀ μ₁ := isCoupling_liftQuotientCoupling Pi μ₀ μ₁
    let f0 : X → (Fin 1 → X) := fun x _ ↦ x
    have hf0 : Measurable f0 := Measurable.of_eval fun _ ↦ measurable_id
    refine ⟨γ0.map (Prod.map f0 f0), ⟨?_, ?_⟩, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst (hf0.prodMap hf0), markovChainLawFrom_zero]
      exact (Measure.map_map hf0 measurable_fst).symm.trans (congrArg (Measure.map f0) hγ0.fst_eq)
    · rw [Measure.snd, Measure.map_map measurable_snd (hf0.prodMap hf0), markovChainLawFrom_zero]
      exact (Measure.map_map hf0 measurable_snd).symm.trans (congrArg (Measure.map f0) hγ0.snd_eq)
    · rw [Measure.map_apply (hf0.prodMap hf0) (measurableSet_of_countable _)]
      have hsub : Prod.map f0 f0 ⁻¹'
          {p : (Fin 1 → X) × (Fin 1 → X) |
            ∃ t : Fin 1, quotientMap Pi (p.1 t) ≠ quotientMap Pi (p.2 t)} ⊆
          {p : X × X | quotientMap Pi p.1 ≠ quotientMap Pi p.2} := fun _ ⟨_, ht⟩ ↦ ht
      exact (measure_mono hsub).trans ((liftQuotientCoupling_ne_le Pi μ₀ μ₁).trans
        (by simpa using ENNReal.ofReal_le_ofReal hη))
  | n + 1 => by
    obtain ⟨Γ_n, hΓ_n, hdec_n⟩ := exists_coupled_markovChainLawFrom Pi μ₀ μ₁ K₀ K₁ hδ hη n
    let stepPair : Kernel (((t : Fin (n + 1)) → X) × ((t : Fin (n + 1)) → X))
        (((t : Fin (n + 2)) → X) × ((t : Fin (n + 2)) → X)) :=
      { toFun := fun p ↦
          (liftQuotientCoupling Pi (K₀ (p.1 (Fin.last n))) (K₁ (p.2 (Fin.last n)))).map
            (fun y ↦ (Fin.snoc p.1 y.1, Fin.snoc p.2 y.2))
        measurable' := measurable_of_countable _ }
    have hsnoc_meas : ∀ p : ((t : Fin (n + 1)) → X) × ((t : Fin (n + 1)) → X),
        Measurable (fun y : X × X ↦
          ((Fin.snoc p.1 y.1 : (t : Fin (n + 2)) → X),
           (Fin.snoc p.2 y.2 : (t : Fin (n + 2)) → X))) := fun _ ↦ measurable_of_countable _
    refine ⟨Γ_n.bind stepPair, ⟨?_, ?_⟩, ?_⟩
    · rw [Measure.fst, Measure.map_bind stepPair.aemeasurable measurable_fst.aemeasurable]
      have hfst_ker : (fun p : ((t : Fin (n + 1)) → X) × ((t : Fin (n + 1)) → X) ↦
          (stepPair p).map Prod.fst) = fun p ↦ stateExtendKernel K₀ n p.1 := funext fun p ↦ by
        have hc := isCoupling_liftQuotientCoupling Pi
          (K₀ (p.1 (Fin.last n))) (K₁ (p.2 (Fin.last n)))
        change ((liftQuotientCoupling Pi _ _).map _).map Prod.fst = _
        rw [Measure.map_map measurable_fst (hsnoc_meas p)]
        have hcomp : Prod.fst ∘ (fun y : X × X ↦
            ((Fin.snoc p.1 y.1 : (t : Fin (n + 2)) → X),
             (Fin.snoc p.2 y.2 : (t : Fin (n + 2)) → X))) =
            (fun z : X ↦ (Fin.snoc p.1 z : (t : Fin (n + 2)) → X)) ∘ Prod.fst := rfl
        rw [hcomp, ← Measure.map_map (measurable_of_countable _) measurable_fst]
        change ((liftQuotientCoupling Pi _ _).fst).map _ = _
        rw [hc.fst_eq, stateExtendKernel_apply K₀ n p.1]
      rw [hfst_ker, ← Measure.bind_map measurable_fst.aemeasurable
        (stateExtendKernel K₀ n).aemeasurable]
      change Γ_n.fst.bind (stateExtendKernel K₀ n) = _
      rw [hΓ_n.fst_eq, markovChainLawFrom_succ]
    · rw [Measure.snd, Measure.map_bind stepPair.aemeasurable measurable_snd.aemeasurable]
      have hsnd_ker : (fun p : ((t : Fin (n + 1)) → X) × ((t : Fin (n + 1)) → X) ↦
          (stepPair p).map Prod.snd) = fun p ↦ stateExtendKernel K₁ n p.2 := funext fun p ↦ by
        have hc := isCoupling_liftQuotientCoupling Pi
          (K₀ (p.1 (Fin.last n))) (K₁ (p.2 (Fin.last n)))
        change ((liftQuotientCoupling Pi _ _).map _).map Prod.snd = _
        rw [Measure.map_map measurable_snd (hsnoc_meas p)]
        have hcomp : Prod.snd ∘ (fun y : X × X ↦
            ((Fin.snoc p.1 y.1 : (t : Fin (n + 2)) → X),
             (Fin.snoc p.2 y.2 : (t : Fin (n + 2)) → X))) =
            (fun z : X ↦ (Fin.snoc p.2 z : (t : Fin (n + 2)) → X)) ∘ Prod.snd := rfl
        rw [hcomp, ← Measure.map_map (measurable_of_countable _) measurable_snd]
        change ((liftQuotientCoupling Pi _ _).snd).map _ = _
        rw [hc.snd_eq, stateExtendKernel_apply K₁ n p.2]
      rw [hsnd_ker, ← Measure.bind_map measurable_snd.aemeasurable
        (stateExtendKernel K₁ n).aemeasurable]
      change Γ_n.snd.bind (stateExtendKernel K₁ n) = _
      rw [hΓ_n.snd_eq, markovChainLawFrom_succ]
    · let E_n : Set (((t : Fin (n + 1)) → X) × ((t : Fin (n + 1)) → X)) :=
        {p | ∃ t : Fin (n + 1), quotientMap Pi (p.1 t) ≠ quotientMap Pi (p.2 t)}
      let E_n1 : Set (((t : Fin (n + 2)) → X) × ((t : Fin (n + 2)) → X)) :=
        {p | ∃ t : Fin (n + 2), quotientMap Pi (p.1 t) ≠ quotientMap Pi (p.2 t)}
      have hEn : MeasurableSet E_n := measurableSet_of_countable E_n
      have hEn1 : MeasurableSet E_n1 := measurableSet_of_countable E_n1
      have _ : IsProbabilityMeasure Γ_n :=
        ⟨by rw [← Measure.fst_univ, hΓ_n.fst_eq, measure_univ]⟩
      rw [Measure.bind_apply hEn1 stepPair.aemeasurable]
      have hptwise : ∀ p : ((t : Fin (n + 1)) → X) × ((t : Fin (n + 1)) → X),
          stepPair p E_n1 ≤ E_n.indicator (fun _ ↦ (1 : ℝ≥0∞)) p + ENNReal.ofReal δ := by
        intro p
        by_cases hp : p ∈ E_n
        · rw [Set.indicator_of_mem hp]
          have hc := isCoupling_liftQuotientCoupling Pi
            (K₀ (p.1 (Fin.last n))) (K₁ (p.2 (Fin.last n)))
          have _ : IsProbabilityMeasure
              (liftQuotientCoupling Pi (K₀ (p.1 (Fin.last n))) (K₁ (p.2 (Fin.last n)))) :=
            ⟨by rw [← Measure.fst_univ, hc.fst_eq, measure_univ]⟩
          have hae_snoc : AEMeasurable (fun y : X × X ↦
              ((Fin.snoc p.1 y.1 : (t : Fin (n + 2)) → X),
               (Fin.snoc p.2 y.2 : (t : Fin (n + 2)) → X)))
              (liftQuotientCoupling Pi (K₀ (p.1 (Fin.last n))) (K₁ (p.2 (Fin.last n)))) :=
            (hsnoc_meas p).aemeasurable
          have _ : IsProbabilityMeasure (stepPair p) := by
            change IsProbabilityMeasure ((liftQuotientCoupling Pi _ _).map _); infer_instance
          exact ((measure_mono (subset_univ _)).trans_eq measure_univ).trans le_self_add
        · rw [Set.indicator_of_notMem hp, zero_add]
          have hforall : ∀ t : Fin (n + 1), quotientMap Pi (p.1 t) = quotientMap Pi (p.2 t) :=
            fun t ↦ by_contra fun hne ↦ hp ⟨t, hne⟩
          have heqv_last : ObsEquiv Pi (p.1 (Fin.last n)) (p.2 (Fin.last n)) :=
            (quotientMap_eq_iff Pi _ _).mp (hforall (Fin.last n))
          change ((liftQuotientCoupling Pi _ _).map _) E_n1 ≤ ENNReal.ofReal δ
          rw [Measure.map_apply (hsnoc_meas p) hEn1]
          have hpre_sub : (fun y : X × X ↦
              ((Fin.snoc p.1 y.1 : (t : Fin (n + 2)) → X),
               (Fin.snoc p.2 y.2 : (t : Fin (n + 2)) → X))) ⁻¹' E_n1 ⊆
              {y : X × X | quotientMap Pi y.1 ≠ quotientMap Pi y.2} := by
            rintro ⟨y₀, y₁⟩ ⟨t, ht⟩
            change quotientMap Pi y₀ ≠ quotientMap Pi y₁
            revert ht
            refine Fin.lastCases (fun ht ↦ by simpa only [Fin.snoc_last] using ht)
              (fun j ht ↦ ?_) t
            simp only [Fin.snoc_castSucc] at ht; exact (ht (hforall j)).elim
          exact (measure_mono hpre_sub).trans ((liftQuotientCoupling_ne_le Pi _ _).trans
            (ENNReal.ofReal_le_ofReal
              ((probTvDist_map_quotientMap_le_quotientDefect Pi K₀ K₁ heqv_last).trans hδ)))
      have hη_nn : 0 ≤ η := (probTvDist_nonneg _ _).trans hη
      have hδ_nn : 0 ≤ δ := (quotientDefect_nonneg Pi K₀ K₁).trans hδ
      calc (∫⁻ p, stepPair p E_n1 ∂Γ_n)
          ≤ ∫⁻ p, (E_n.indicator (fun _ ↦ (1 : ℝ≥0∞)) p + ENNReal.ofReal δ) ∂Γ_n :=
            lintegral_mono hptwise
        _ = (∫⁻ p, E_n.indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂Γ_n) +
              ∫⁻ _, ENNReal.ofReal δ ∂Γ_n := lintegral_add_right _ measurable_const
        _ = Γ_n E_n + ENNReal.ofReal δ := by
            rw [lintegral_indicator hEn, setLIntegral_one, lintegral_const, measure_univ, mul_one]
        _ ≤ ENNReal.ofReal (η + (n : ℝ) * δ) + ENNReal.ofReal δ :=
            add_le_add_left hdec_n (ENNReal.ofReal δ)
        _ = ENNReal.ofReal (η + ((n + 1 : ℕ) : ℝ) * δ) := by
            rw [← ENNReal.ofReal_add (by positivity) hδ_nn]; congr 1; push_cast; ring

/-- **Telescoping trace bound**: on any countable (in particular, finite) measurable state space
with measurable singletons, if `quotientDefect Pi K₀ K₁ ≤ δ` and the initial quotient
pushforwards satisfy `probTvDist (μ₀.map q_Pi) (μ₁.map q_Pi) ≤ η`, then for every horizon `T`
and every non-adaptive Markov observer schedule `π` in `Pi`, the transcript distributions lie
within `η + T * δ` in normalized total-variation distance. -/
theorem telescoping_trace_bound [Countable X] [MeasurableSingletonClass X]
    (Pi : Set (ObserverChannel.{u, v} X)) (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (K₀ K₁ : Kernel X X) [IsMarkovKernel K₀] [IsMarkovKernel K₁]
    {δ η : ℝ} (hδ : quotientDefect Pi K₀ K₁ ≤ δ)
    (hη : probTvDist (μ₀.map (quotientMap Pi)) (μ₁.map (quotientMap Pi)) ≤ η)
    (T : ℕ) (π : (t : Fin (T + 1)) → ObserverChannel.{u, v} X)
    (hπ : ∀ t, π t ∈ Pi) (hmk : ∀ t, IsMarkovKernel (π t).kernel) :
    probTvDist (transcriptLawFrom μ₀ K₀ T π) (transcriptLawFrom μ₁ K₁ T π) ≤ η + (T : ℝ) * δ := by
  obtain ⟨Γ, hΓ, hdec⟩ := exists_coupled_markovChainLawFrom Pi μ₀ μ₁ K₀ K₁ hδ hη T
  have _ : IsFiniteMeasure Γ := hΓ.isFiniteMeasure
  let qtraj : ((t : Fin (T + 1)) → X) → ((t : Fin (T + 1)) → ObsQuotient X Pi) :=
    fun x t ↦ quotientMap Pi (x t)
  have hqtraj : Measurable qtraj :=
    Measurable.of_eval fun t ↦ (measurable_quotientMap Pi).comp (measurable_pi_apply t)
  have _ : Countable (ObsQuotient X Pi) :=
    Function.Surjective.countable (surjective_quotientMap Pi)
  have _ : MeasurableSingletonClass (ObsQuotient X Pi) := measurableSingletonClass_obsQuotient Pi
  have _ : MeasurableEq ((t : Fin (T + 1)) → ObsQuotient X Pi) := ⟨measurableSet_of_countable _⟩
  let Γq := Γ.map (Prod.map qtraj qtraj)
  have hΓq : IsCoupling Γq ((markovChainLawFrom μ₀ K₀ T).map qtraj)
      ((markovChainLawFrom μ₁ K₁ T).map qtraj) :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst (hqtraj.prodMap hqtraj)]
        exact (Measure.map_map hqtraj measurable_fst).symm.trans
          (congrArg (Measure.map qtraj) hΓ.fst_eq),
     by rw [Measure.snd, Measure.map_map measurable_snd (hqtraj.prodMap hqtraj)]
        exact (Measure.map_map hqtraj measurable_snd).symm.trans
          (congrArg (Measure.map qtraj) hΓ.snd_eq)⟩
  have htv_q : probTvDist ((markovChainLawFrom μ₀ K₀ T).map qtraj)
      ((markovChainLawFrom μ₁ K₁ T).map qtraj) ≤ η + (T : ℝ) * δ := by
    have hdiag_le : Γq (diagonal ((t : Fin (T + 1)) → ObsQuotient X Pi))ᶜ ≤
        ENNReal.ofReal (η + (T : ℝ) * δ) := by
      rw [Measure.map_apply (hqtraj.prodMap hqtraj) (measurableSet_of_countable _)]
      refine (measure_mono ?_).trans hdec
      rintro ⟨x, x'⟩ hx
      simp only [Set.mem_preimage, Prod.map_apply, Set.mem_compl_iff, Set.mem_diagonal_iff,
        Function.ne_iff] at hx
      exact hx
    have htv2 := tvDist_le_two_mul_measureReal_compl_diagonal hΓq
    have hηδ : 0 ≤ η + (T : ℝ) * δ := by
      have h0 := (probTvDist_nonneg _ _).trans hη
      have h1 := (quotientDefect_nonneg Pi K₀ K₁).trans hδ
      positivity
    have hr : Γq.real (diagonal _)ᶜ ≤ η + (T : ℝ) * δ := by
      rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal hηδ hdiag_le
    rw [probTvDist_def]; linarith
  have _ : IsMarkovKernel (quotObsTrajectoryKernel T Pi π hπ) :=
    isMarkovKernel_quotObsTrajectoryKernel T Pi π hπ hmk
  rw [transcriptLawFrom_eq_quotBind μ₀ K₀ T Pi π hπ hmk,
    transcriptLawFrom_eq_quotBind μ₁ K₁ T Pi π hπ hmk]
  exact (probTvDist_bind_left_le (quotObsTrajectoryKernel T Pi π hπ) _ _).trans htv_q

/-- Advantage bound from `telescoping_trace_bound` for two experiments sharing horizon and
observer class over any family `𝒜` of measurable transcript events on a countable (in particular,
finite) state space. -/
theorem oqsgAdvantage_le_of_telescoping_trace_bound [Countable X] [MeasurableSingletonClass X]
    (Exp₀ Exp₁ : OQSGExperiment.{u, v} X) [IsMarkovKernel Exp₀.K] [IsMarkovKernel Exp₁.K]
    (hPi : IsMarkovObserverClass Exp₀.Pi) (hT : Exp₀.T = Exp₁.T) (hPiEq : Exp₀.Pi = Exp₁.Pi)
    {δ : ℝ} (hδ : quotientDefect Exp₀.Pi Exp₀.K Exp₁.K ≤ δ)
    (hx₀ : ObsEquiv Exp₀.Pi Exp₀.x₀ Exp₁.x₀) (π : (t : Fin (Exp₀.T + 1)) → Exp₀.Pi)
    {𝒜 : Set (Set ((t : Fin (Exp₀.T + 1)) → (π t).1.Out))} (h𝒜 : 𝒜 ⊆ {A | MeasurableSet A}) :
    oqsgAdvantage Exp₀ Exp₁ hT hPiEq π 𝒜 ≤ (Exp₀.T : ℝ) * δ := by
  have hle_all : oqsgAdvantage Exp₀ Exp₁ hT hPiEq π 𝒜 ≤
      oqsgAdvantage Exp₀ Exp₁ hT hPiEq π {A | MeasurableSet A} := by
    have hnn := oqsgAdvantage_nonneg Exp₀ Exp₁ hT hPiEq π {A | MeasurableSet A}
    rw [oqsgAdvantage_def]
    refine Real.sSup_le ?_ hnn
    rintro _ ⟨⟨A, hA⟩, -, rfl⟩
    rw [oqsgAdvantage_def]
    exact le_csSup ⟨1, fun _ ⟨_, _, hr⟩ ↦ hr ▸ min_le_left 1 _⟩
      ⟨⟨A, h𝒜 hA⟩, Set.mem_univ _, rfl⟩
  refine hle_all.trans ?_
  rw [oqsgAdvantage_allMeasurable_eq_probTvDist Exp₀ Exp₁ hPi hT hPiEq π]
  rcases Exp₀ with ⟨x0_0, K₀, Pi₀, T₀⟩; rcases Exp₁ with ⟨x0_1, K₁, Pi₁, T₁⟩
  dsimp only at hT hPiEq hPi hδ hx₀ π ⊢; subst hT hPiEq
  rw [transcriptLaw_def, transcriptLawOn_rfl]
  have hinit : probTvDist ((Measure.dirac x0_0).map (quotientMap Pi₀))
      ((Measure.dirac x0_1).map (quotientMap Pi₀)) ≤ 0 := by
    rw [Measure.map_dirac' (measurable_quotientMap Pi₀),
      Measure.map_dirac' (measurable_quotientMap Pi₀),
      (quotientMap_eq_iff Pi₀ x0_0 x0_1).mpr hx₀, probTvDist_self]
  have hmk : ∀ t, IsMarkovKernel (π t).1.kernel :=
    fun t ↦ (isMarkovObserverClass_iff.mp hPi) (π t).1 (π t).2
  simpa using telescoping_trace_bound Pi₀ (Measure.dirac x0_0) (Measure.dirac x0_1)
    K₀ K₁ hδ hinit T₀ (fun t ↦ (π t).1) (fun t ↦ (π t).2) hmk

end ApproximateLifting

/-! ### Hidden Continuations -/

section HiddenContinuations

variable {X : Type u} [MeasurableSpace X]

/-- Deterministic observer channel induced by a measurable map `π : X → Y`. -/
@[expose] noncomputable def detObserver {Y : Type v} [MeasurableSpace Y] (π : X → Y)
    (hπ : Measurable π) : ObserverChannel.{u, v} X where
  Out := Y
  kernel := Kernel.deterministic π hπ

/-- Definitional unfolding of `detObserver`. -/
theorem detObserver_def {Y : Type v} [MeasurableSpace Y] (π : X → Y) (hπ : Measurable π) :
    detObserver π hπ = ⟨Y, Kernel.deterministic π hπ⟩ := by rfl

/-- Pointwise evaluation of `detObserver π hπ` yields the Dirac measure at `π x`. -/
@[simp, grind =]
theorem detObserver_apply {Y : Type v} [MeasurableSpace Y] (π : X → Y) (hπ : Measurable π)
    (x : X) : (detObserver π hπ).kernel x = Measure.dirac (π x) :=
  Kernel.deterministic_apply hπ x

/-- Every deterministic observer channel is a Markov observer. -/
instance isMarkovObserver_detObserver {Y : Type v} [MeasurableSpace Y] (π : X → Y)
    (hπ : Measurable π) : IsMarkovObserver (detObserver π hπ) :=
  ⟨inferInstanceAs (IsMarkovKernel (Kernel.deterministic π hπ))⟩

/-- Equal outputs imply observer equivalence for a singleton deterministic observer. -/
theorem obsEquiv_detObserver_of_eq {Y : Type v} [MeasurableSpace Y] {π : X → Y}
    (hπ : Measurable π) {x x' : X} (h : π x = π x') :
    ObsEquiv {detObserver π hπ} x x' := by
  rw [obsEquiv_iff]
  rintro c hc
  rw [Set.mem_singleton_iff] at hc
  subst hc
  rw [detObserver_apply, detObserver_apply, h]

/-- Exact characterization of observer equivalence under a singleton deterministic observer on a
space with measurable singletons. -/
@[grind =]
theorem obsEquiv_singleton_detObserver_iff {Y : Type v} [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {π : X → Y} (hπ : Measurable π) (x x' : X) :
    ObsEquiv {detObserver π hπ} x x' ↔ π x = π x' := by
  refine ⟨fun h ↦ ?_, obsEquiv_detObserver_of_eq hπ⟩
  have h1 := (obsEquiv_iff.mp h) (detObserver π hπ) (Set.mem_singleton _)
  rw [detObserver_apply, detObserver_apply] at h1
  by_contra hne
  have happ := congrArg (fun μ : Measure Y ↦ μ {π x}) h1
  rw [Measure.dirac_apply' _ (measurableSet_singleton (π x)),
    Measure.dirac_apply' _ (measurableSet_singleton (π x)),
    Set.indicator_of_mem (Set.mem_singleton _),
    Set.indicator_of_notMem (fun hx' : π x' ∈ ({π x} : Set Y) ↦
      hne (Set.mem_singleton_iff.mp hx').symm)] at happ
  exact one_ne_zero happ

/-- **Non-injective observers admit hidden continuations**: if a deterministic measurable
observer `π : X → Y` is not injective, then there exist a transition `T : X → X` and a state
`x : X` with `HasDetHiddenContinuation {detObserver π hπ} T x` and `π (T x) = π x`. -/
theorem noninjective_observer_admits_hidden_continuation
    {Y : Type v} [MeasurableSpace Y] {π : X → Y} (hπ : Measurable π)
    (hnot : ¬ Function.Injective π) :
    ∃ (T : X → X) (x : X),
      HasDetHiddenContinuation {detObserver π hπ} T x ∧ π (T x) = π x := by
  classical
  have hex : ∃ x x' : X, π x = π x' ∧ x ≠ x' := by
    by_contra h; push Not at h; exact hnot fun a b hab ↦ h a b hab
  obtain ⟨x, x', hπeq, hne⟩ := hex
  refine ⟨fun u ↦ if u = x then x' else u, x, ?_, by simp [hπeq]⟩
  rw [hasDetHiddenContinuation_iff]
  exact ⟨by simp [hne.symm], obsEquiv_detObserver_of_eq hπ (by simp [hπeq])⟩

/-- **Observer kernels have invisible directions**: for any linear output map
`C : (Fin n → ℝ) →ₗ[ℝ] (Fin p → ℝ)` and any vector `v ∈ LinearMap.ker C`, shifting any state
`x` by `v` leaves `C` unchanged and yields an observational fixed point (and a hidden
continuation whenever `v ≠ 0`). -/
theorem linear_kernel_invisible_direction {n p : ℕ}
    (C : (Fin n → ℝ) →ₗ[ℝ] (Fin p → ℝ)) {v : Fin n → ℝ} (hv : v ∈ LinearMap.ker C)
    (x : Fin n → ℝ) :
    let hC : Measurable C := C.continuous_of_finiteDimensional.measurable
    C (x + v) = C x ∧
      IsDetObsFixedPoint {detObserver C hC} (fun u ↦ u + v) x ∧
      (v ≠ 0 → HasDetHiddenContinuation {detObserver C hC} (fun u ↦ u + v) x) := by
  intro hC
  have hshift : C (x + v) = C x := by rw [map_add, LinearMap.mem_ker.mp hv, add_zero]
  refine ⟨hshift, isDetObsFixedPoint_iff.mpr (obsEquiv_detObserver_of_eq hC hshift), fun hv0 ↦ ?_⟩
  rw [hasDetHiddenContinuation_iff]
  exact ⟨fun hadd ↦ hv0 (add_eq_left.mp hadd), obsEquiv_detObserver_of_eq hC hshift⟩

/-- When `LinearMap.ker C ≠ ⊥`, there exists a nonzero invisible direction giving a
deterministic hidden continuation at every state. -/
theorem exists_hiddenContinuation_of_ker_ne_bot {n p : ℕ}
    (C : (Fin n → ℝ) →ₗ[ℝ] (Fin p → ℝ)) (hker : LinearMap.ker C ≠ ⊥) :
    let hC : Measurable C := C.continuous_of_finiteDimensional.measurable
    ∃ v ∈ LinearMap.ker C, v ≠ 0 ∧
      ∀ x : Fin n → ℝ, HasDetHiddenContinuation {detObserver C hC} (fun u ↦ u + v) x := by
  intro hC
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨v, hv, hv0, fun x ↦ (linear_kernel_invisible_direction C hv x).2.2 hv0⟩

/-- **One-step observational fixedness does not imply trace security**: there exists a finite
six-state system `(Fin 3 × Bool)` with deterministic observer `π`, deterministic transition `T`,
and distinct initial states `x₀, x₁` that agree under `π` at times `0` and `1` (making both
initial states one-step observationally fixed under `T`), yet their length-three transcripts
(`T = 2`, times `0, 1, 2`) have distinguishing advantage `1`. -/
theorem oneStep_obsFixed_not_trace_secure :
    ∃ (X : Type) (_ : Fintype X) (_ : MeasurableSpace X)
      (Y : Type) (_ : Fintype Y) (_ : MeasurableSpace Y)
      (π : X → Y) (hπ : Measurable π)
      (T : X → X) (hT : Measurable T) (x₀ x₁ : X),
      π x₀ = π x₁ ∧ π (T x₀) = π (T x₁) ∧
      IsDetObsFixedPoint {detObserver π hπ} T x₀ ∧
      IsDetObsFixedPoint {detObserver π hπ} T x₁ ∧
      let K : Kernel X X := Kernel.deterministic T hT
      let obs := detObserver π hπ
      let Exp₀ : OQSGExperiment X := ⟨x₀, K, {obs}, 2⟩
      let Exp₁ : OQSGExperiment X := ⟨x₁, K, {obs}, 2⟩
      let sched : (t : Fin 3) → Exp₀.Pi := fun _ ↦ ⟨obs, rfl⟩
      oqsgAdvantage Exp₀ Exp₁ rfl rfl sched {A | MeasurableSet A} = 1 := by
  let X := Fin 3 × Bool
  let π : X → Bool := fun p ↦ if p.1 = 2 then p.2 else false
  let T : X → X := fun p ↦ (if p.1 = 0 then 1 else 2, p.2)
  have hπ : Measurable π := .of_discrete
  have hT : Measurable T := .of_discrete
  let x₀ : X := (0, false)
  let x₁ : X := (0, true)
  refine ⟨X, inferInstance, inferInstance, Bool, inferInstance, inferInstance,
    π, hπ, T, hT, x₀, x₁, rfl, rfl,
    isDetObsFixedPoint_iff.mpr (obsEquiv_detObserver_of_eq hπ rfl),
    isDetObsFixedPoint_iff.mpr (obsEquiv_detObserver_of_eq hπ rfl), ?_⟩
  intro K obs Exp₀ Exp₁ sched
  dsimp only [K, obs, Exp₀, Exp₁, sched, detObserver]
  have hK_apply : ∀ x : X, Kernel.deterministic T hT x = Measure.dirac (T x) :=
    fun x ↦ Kernel.deterministic_apply hT x
  have hchain : ∀ x : X,
      markovChainLawFrom (Measure.dirac x) (Kernel.deterministic T hT) 2 =
        Measure.dirac ![x, T x, T (T x)] := by
    intro x
    rw [markovChainLawFrom_succ, markovChainLawFrom_succ, markovChainLawFrom_zero]
    have h0 : (Measure.dirac x).map (fun y (_ : Fin 1) ↦ y) =
        Measure.dirac (fun (_ : Fin 1) ↦ x) :=
      Measure.map_dirac' (Measurable.of_eval fun _ ↦ measurable_id) x
    rw [h0, Measure.dirac_bind (stateExtendKernel (Kernel.deterministic T hT) 0).measurable,
      stateExtendKernel_apply (Kernel.deterministic T hT) 0, hK_apply,
      Measure.map_dirac' (Measurable.of_eval fun _ ↦ measurable_of_countable _),
      Measure.dirac_bind (stateExtendKernel (Kernel.deterministic T hT) 1).measurable,
      stateExtendKernel_apply (Kernel.deterministic T hT) 1]
    have hlast1 : @Fin.snoc 1 (fun _ ↦ X) (fun (_ : Fin 1) ↦ x) (T x) (Fin.last 1) = T x :=
      rfl
    rw [hlast1, hK_apply,
      Measure.map_dirac' (Measurable.of_eval fun _ ↦ measurable_of_countable _)]
    congr 1; funext t; fin_cases t <;> rfl
  let c : ObserverChannel X := ⟨Bool, Kernel.deterministic π hπ⟩
  have hobs_ker : ∀ z : Fin 3 → X,
      obsTrajectoryKernel 2 (fun _ : Fin 3 ↦ c) z =
        Measure.dirac (fun t ↦ π (z t)) := by
    intro z
    have hmk : ∀ _ : Fin 3, IsMarkovKernel c.kernel := fun _ ↦ inferInstance
    have hmk1 : ∀ _ : Fin 2, IsMarkovKernel c.kernel := fun _ ↦ inferInstance
    rw [obsTrajectoryKernel_succ 1 (fun _ ↦ c) hmk z,
      obsTrajectoryKernel_succ 0 (fun _ ↦ c) hmk1 _,
      obsTrajectoryKernel_zero]
    have hobsk : ∀ y : X, c.kernel y = Measure.dirac (π y) :=
      fun y ↦ Kernel.deterministic_apply hπ y
    rw [hobsk, hobsk, hobsk]
    have hm0 : Measurable (fun w : Bool ↦ @Fin.cases 0 (fun _ ↦ Bool) w Fin.elim0) :=
      .of_discrete
    have hm1 : Measurable (fun p : (Fin 1 → Bool) × Bool ↦
        @Fin.snoc 1 (fun _ ↦ Bool) p.1 p.2) := .of_discrete
    have hm2 : Measurable (fun p : (Fin 2 → Bool) × Bool ↦
        @Fin.snoc 2 (fun _ ↦ Bool) p.1 p.2) := .of_discrete
    rw [Measure.map_dirac' hm0, Measure.dirac_prod_dirac, Measure.map_dirac' hm1,
      Measure.dirac_prod_dirac, Measure.map_dirac' hm2]
    congr 1; funext t; fin_cases t <;> rfl
  have htr : ∀ x : X,
      transcriptLawFrom (Measure.dirac x) (Kernel.deterministic T hT) 2 (fun _ : Fin 3 ↦ c) =
        Measure.dirac (fun t : Fin 3 ↦ π (![x, T x, T (T x)] t)) := by
    intro x
    rw [transcriptLawFrom_def, hchain x,
      Measure.dirac_bind (obsTrajectoryKernel 2 _).measurable, hobs_ker]
  let E0 : OQSGExperiment X := ⟨x₀, Kernel.deterministic T hT, {c}, 2⟩
  let E1 : OQSGExperiment X := ⟨x₁, Kernel.deterministic T hT, {c}, 2⟩
  let sc : (t : Fin 3) → E0.Pi := fun _ ↦ ⟨c, rfl⟩
  change oqsgAdvantage E0 E1 rfl rfl sc {A | MeasurableSet A} = 1
  have hPi_mk : IsMarkovObserverClass E0.Pi := by
    rw [isMarkovObserverClass_iff]
    rintro d hd; rw [Set.mem_singleton_iff.mp hd]; infer_instance
  have hK0 : IsMarkovKernel E0.K := inferInstanceAs (IsMarkovKernel (Kernel.deterministic T hT))
  have hK1 : IsMarkovKernel E1.K := inferInstanceAs (IsMarkovKernel (Kernel.deterministic T hT))
  refine le_antisymm (oqsgAdvantage_le_one E0 E1 rfl rfl sc _) ?_
  rw [oqsgAdvantage_allMeasurable_eq_probTvDist E0 E1 hPi_mk rfl rfl sc,
    transcriptLaw_def, transcriptLawOn_rfl]
  change (1 : ℝ) ≤ probTvDist
    (transcriptLawFrom (Measure.dirac x₀) (Kernel.deterministic T hT) 2 (fun _ : Fin 3 ↦ c))
    (transcriptLawFrom (Measure.dirac x₁) (Kernel.deterministic T hT) 2 (fun _ : Fin 3 ↦ c))
  rw [htr x₀, htr x₁]
  have hf0 : (fun t : Fin 3 ↦ π (![x₀, T x₀, T (T x₀)] t)) = fun _ : Fin 3 ↦ false := by
    funext t; fin_cases t <;> rfl
  have hf1 : (fun t : Fin 3 ↦ π (![x₁, T x₁, T (T x₁)] t)) =
      fun t : Fin 3 ↦ if t = 2 then true else false := by
    funext t; fin_cases t <;> rfl
  rw [hf0, hf1]
  let A : Set (Fin 3 → Bool) := {z | z 2 = false}
  have hA : MeasurableSet A := .of_discrete
  have hbd := abs_measureReal_sub_le_probTvDist
    (Measure.dirac (fun _ : Fin 3 ↦ false))
    (Measure.dirac (fun t : Fin 3 ↦ if t = 2 then true else false)) hA
  refine le_trans ?_ hbd
  rw [measureReal_def, measureReal_def,
    Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA]
  have hin0 : (fun _ : Fin 3 ↦ false) ∈ A := rfl
  have hin1 : (fun t : Fin 3 ↦ if t = 2 then true else false) ∉ A := by decide
  rw [Set.indicator_of_mem hin0, Set.indicator_of_notMem hin1]
  norm_num

/-- Hidden continuation set `H_Π(x) = {S ∈ 𝒯 : S • x ≡_Π x}` for a transition family `𝒯`
acting on `X`. -/
def hiddenContinuationSet (Pi : Set (ObserverChannel.{u, v} X)) (𝒯 : Type w) [SMul 𝒯 X]
    (x : X) : Set 𝒯 :=
  {S : 𝒯 | ObsEquiv Pi (S • x) x}

/-- Definitional unfolding of `hiddenContinuationSet`. -/
theorem hiddenContinuationSet_def (Pi : Set (ObserverChannel.{u, v} X)) (𝒯 : Type w) [SMul 𝒯 X]
    (x : X) :
    hiddenContinuationSet Pi 𝒯 x = {S : 𝒯 | ObsEquiv Pi (S • x) x} := by rfl

/-- Membership characterization for `hiddenContinuationSet`. -/
@[simp, grind =]
theorem mem_hiddenContinuationSet_iff {Pi : Set (ObserverChannel.{u, v} X)} {𝒯 : Type w}
    [SMul 𝒯 X] {x : X} {S : 𝒯} :
    S ∈ hiddenContinuationSet Pi 𝒯 x ↔ ObsEquiv Pi (S • x) x := by rfl

/-- Strict hidden continuation set `H_Π^{≠}(x) = {S ∈ H_Π(x) : S • x ≠ x}`. -/
def strictHiddenContinuationSet (Pi : Set (ObserverChannel.{u, v} X)) (𝒯 : Type w)
    [SMul 𝒯 X] (x : X) : Set 𝒯 :=
  {S ∈ hiddenContinuationSet Pi 𝒯 x | S • x ≠ x}

/-- Definitional unfolding of `strictHiddenContinuationSet`. -/
theorem strictHiddenContinuationSet_def (Pi : Set (ObserverChannel.{u, v} X)) (𝒯 : Type w)
    [SMul 𝒯 X] (x : X) :
    strictHiddenContinuationSet Pi 𝒯 x = {S ∈ hiddenContinuationSet Pi 𝒯 x | S • x ≠ x} := by rfl

/-- Membership characterization for `strictHiddenContinuationSet`. -/
@[simp, grind =]
theorem mem_strictHiddenContinuationSet_iff {Pi : Set (ObserverChannel.{u, v} X)} {𝒯 : Type w}
    [SMul 𝒯 X] {x : X} {S : 𝒯} :
    S ∈ strictHiddenContinuationSet Pi 𝒯 x ↔ ObsEquiv Pi (S • x) x ∧ S • x ≠ x := by rfl

/-- **Local monoid property (semigroup action form)**: if `S ∈ H_Π(x)` and
`(R * S) • x ≡_Π S • x`, then `R * S ∈ H_Π(x)`. -/
theorem local_monoid_hiddenContinuation {Pi : Set (ObserverChannel.{u, v} X)} {𝒯 : Type w}
    [Semigroup 𝒯] [SMul 𝒯 X] {x : X} {R S : 𝒯}
    (hS : S ∈ hiddenContinuationSet Pi 𝒯 x)
    (hRS : ObsEquiv Pi ((R * S) • x) (S • x)) :
    R * S ∈ hiddenContinuationSet Pi 𝒯 x :=
  obsEquiv_trans hRS hS

/-- **Local monoid property (`MulAction` form)**: if `S ∈ H_Π(x)` and `R • (S • x) ≡_Π S • x`,
then `R * S ∈ H_Π(x)`. -/
theorem local_monoid_hiddenContinuation_mulAction {Pi : Set (ObserverChannel.{u, v} X)}
    {𝒯 : Type w} [Monoid 𝒯] [MulAction 𝒯 X] {x : X} {R S : 𝒯}
    (hS : S ∈ hiddenContinuationSet Pi 𝒯 x)
    (hRS : ObsEquiv Pi (R • (S • x)) (S • x)) :
    R * S ∈ hiddenContinuationSet Pi 𝒯 x := by
  rw [mem_hiddenContinuationSet_iff, mul_smul]
  exact obsEquiv_trans hRS hS

/-- Submonoid of hidden continuations at `x` inside a submonoid `U` of transitions preserving
`ObsEquiv Pi`. -/
def hiddenContinuationSubmonoid (Pi : Set (ObserverChannel.{u, v} X)) {𝒯 : Type w}
    [Monoid 𝒯] [MulAction 𝒯 X] (U : Submonoid 𝒯)
    (hpres : ∀ R ∈ U, ∀ y z : X, ObsEquiv Pi y z → ObsEquiv Pi (R • y) (R • z))
    (x : X) : Submonoid 𝒯 where
  carrier := {S : 𝒯 | S ∈ U ∧ S ∈ hiddenContinuationSet Pi 𝒯 x}
  one_mem' := ⟨U.one_mem, by rw [mem_hiddenContinuationSet_iff, one_smul]⟩
  mul_mem' := by
    rintro R S ⟨hRU, hRx⟩ ⟨hSU, hSx⟩
    refine ⟨U.mul_mem hRU hSU, ?_⟩
    rw [mem_hiddenContinuationSet_iff, mul_smul]
    exact obsEquiv_trans (hpres R hRU (S • x) x hSx) hRx

/-- Membership characterization for `hiddenContinuationSubmonoid`. -/
@[simp, grind =]
theorem mem_hiddenContinuationSubmonoid_iff {Pi : Set (ObserverChannel.{u, v} X)} {𝒯 : Type w}
    [Monoid 𝒯] [MulAction 𝒯 X] {U : Submonoid 𝒯}
    {hpres : ∀ R ∈ U, ∀ y z : X, ObsEquiv Pi y z → ObsEquiv Pi (R • y) (R • z)}
    {x : X} {S : 𝒯} :
    S ∈ hiddenContinuationSubmonoid Pi U hpres x ↔ S ∈ U ∧ ObsEquiv Pi (S • x) x := by rfl

/-- If every transition in a monoid `𝒯` acting on `X` preserves observer equivalence, then
`hiddenContinuationSet Pi 𝒯 x` is the carrier of a `Submonoid 𝒯`. -/
theorem submonoid_hiddenContinuation (Pi : Set (ObserverChannel.{u, v} X)) {𝒯 : Type w}
    [Monoid 𝒯] [MulAction 𝒯 X]
    (hpres : ∀ R : 𝒯, ∀ y z : X, ObsEquiv Pi y z → ObsEquiv Pi (R • y) (R • z))
    (x : X) :
    ∃ M : Submonoid 𝒯, (M : Set 𝒯) = hiddenContinuationSet Pi 𝒯 x :=
  ⟨hiddenContinuationSubmonoid Pi ⊤ (fun R _ ↦ hpres R) x, by ext; simp⟩

end HiddenContinuations

/-! ### Composability, Post-Processing, and Refinement Monotonicity -/

section Composability

variable {X : Type u} [MeasurableSpace X]

/-- Post-processed observer channel `R ∘ π` obtained by composing `π.kernel` with a channel
`R : Kernel π.Out W`. -/
@[expose] noncomputable def composeObserverChannel (π : ObserverChannel.{u, v} X)
    {W : Type w} [MeasurableSpace W] (R : Kernel π.Out W) :
    ObserverChannel.{u, w} X where
  Out := W
  kernel := R ∘ₖ π.kernel

/-- Definitional unfolding of `composeObserverChannel`. -/
theorem composeObserverChannel_def (π : ObserverChannel.{u, v} X)
    {W : Type w} [MeasurableSpace W] (R : Kernel π.Out W) :
    composeObserverChannel π R = ⟨W, R ∘ₖ π.kernel⟩ := by rfl

/-- Pointwise evaluation of `composeObserverChannel π R`. -/
@[simp, grind =]
theorem composeObserverChannel_apply (π : ObserverChannel.{u, v} X)
    {W : Type w} [MeasurableSpace W] (R : Kernel π.Out W) (x : X) :
    (composeObserverChannel π R).kernel x = (π.kernel x).bind R := by
  change (R ∘ₖ π.kernel) x = (π.kernel x).bind R
  rw [Kernel.comp_apply]

/-- Post-processing a Markov observer by a Markov kernel yields a Markov observer. -/
instance isMarkovObserver_composeObserverChannel (π : ObserverChannel.{u, v} X)
    [IsMarkovObserver π] {W : Type w} [MeasurableSpace W] (R : Kernel π.Out W)
    [IsMarkovKernel R] : IsMarkovObserver (composeObserverChannel π R) :=
  ⟨inferInstanceAs (IsMarkovKernel (R ∘ₖ π.kernel))⟩

/-- **Observer post-processing (data-processing inequality)**: for any observer `π` and any
Markov post-processing kernel `R : Kernel π.Out W`, total-variation distance between
`(R ∘ π)(· | x)` and `(R ∘ π)(· | x')` never exceeds that between `π(· | x)` and `π(· | x')`. -/
theorem observer_post_processing (π : ObserverChannel.{u, v} X)
    {W : Type w} [MeasurableSpace W] (R : Kernel π.Out W) [IsMarkovKernel R] (x x' : X) :
    probTvDist ((composeObserverChannel π R).kernel x)
      ((composeObserverChannel π R).kernel x') ≤
    probTvDist (π.kernel x) (π.kernel x') := by
  rw [composeObserverChannel_apply, composeObserverChannel_apply]
  exact probTvDist_bind_left_le R (π.kernel x) (π.kernel x')

/-- Adding only post-processings of observers in `Pi` preserves exact observer equivalence. -/
theorem obsEquiv_of_subset_postProcessing {Pi Pi' : Set (ObserverChannel.{u, v} X)}
    (hsub : Pi ⊆ Pi')
    (hpost : ∀ π' ∈ Pi', ∃ π ∈ Pi, ∃ R : Kernel π.Out π'.Out, π'.kernel = R ∘ₖ π.kernel)
    (x x' : X) :
    ObsEquiv Pi' x x' ↔ ObsEquiv Pi x x' := by
  simp only [obsEquiv_iff]
  refine ⟨fun h π hπ ↦ h π (hsub hπ), fun h π' hπ' ↦ ?_⟩
  obtain ⟨π, hπ, R, hker⟩ := hpost π' hπ'
  rw [hker, Kernel.comp_apply, Kernel.comp_apply, h π hπ]

/-- Adding only Markov post-processings of observers in `Pi` preserves `observerDist`. -/
theorem observerDist_eq_of_subset_postProcessing {Pi Pi' : Set (ObserverChannel.{u, v} X)}
    (hPi : IsMarkovObserverClass Pi) (hsub : Pi ⊆ Pi')
    (hpost : ∀ π' ∈ Pi', ∃ π ∈ Pi, ∃ R : Kernel π.Out π'.Out,
      IsMarkovKernel R ∧ π'.kernel = R ∘ₖ π.kernel)
    (x x' : X) :
    observerDist Pi' x x' = observerDist Pi x x' := by
  refine le_antisymm ?_ ?_
  · have hnn := observerDist_nonneg Pi x x'
    rw [observerDist_def]
    refine Real.sSup_le ?_ hnn
    rintro _ ⟨⟨π', hπ'⟩, -, rfl⟩
    obtain ⟨π, hπ, R, hR, hker⟩ := hpost π' hπ'
    refine (min_le_right 1 _).trans ?_
    have hdp : probTvDist (π'.kernel x) (π'.kernel x') ≤
        probTvDist (π.kernel x) (π.kernel x') := by
      rw [hker]; exact observer_post_processing π R x x'
    exact hdp.trans (probTvDist_le_observerDist hPi hπ x x')
  · have hnn := observerDist_nonneg Pi' x x'
    rw [observerDist_def]
    refine Real.sSup_le ?_ hnn
    rintro _ ⟨⟨π, hπ⟩, -, rfl⟩
    rw [observerDist_def]
    exact le_csSup ⟨1, fun _ ⟨_, _, hr⟩ ↦ hr ▸ min_le_left 1 _⟩
      ⟨⟨π, hsub hπ⟩, Set.mem_univ _, rfl⟩

/-- Canonical measurable equivalence between observer quotients when `Pi'` adds only
post-processings of `Pi`. -/
noncomputable def obsQuotientEquiv_of_postProcessing {Pi Pi' : Set (ObserverChannel.{u, v} X)}
    (hsub : Pi ⊆ Pi')
    (hpost : ∀ π' ∈ Pi', ∃ π ∈ Pi, ∃ R : Kernel π.Out π'.Out, π'.kernel = R ∘ₖ π.kernel) :
    ObsQuotient X Pi' ≃ᵐ ObsQuotient X Pi where
  toFun := Quotient.lift (quotientMap Pi) fun x x' h ↦
    (quotientMap_eq_iff Pi x x').mpr ((obsEquiv_of_subset_postProcessing hsub hpost x x').mp h)
  invFun := Quotient.lift (quotientMap Pi') fun x x' h ↦
    (quotientMap_eq_iff Pi' x x').mpr ((obsEquiv_of_subset_postProcessing hsub hpost x x').mpr h)
  left_inv q := Quotient.inductionOn q fun _ ↦ rfl
  right_inv q := Quotient.inductionOn q fun _ ↦ rfl
  measurable_toFun :=
    (measurable_from_quotient (s := obsSetoid Pi')).2 (measurable_quotientMap Pi)
  measurable_invFun :=
    (measurable_from_quotient (s := obsSetoid Pi)).2 (measurable_quotientMap Pi')

/-- **Hybrid composition bound**: if a sequence of finite-measure hybrids `H 0, ..., H q`
satisfies `probTvDist (H j) (H (j + 1)) ≤ ε j` for every `j < q`, then
`probTvDist (H 0) (H q) ≤ ∑ j ∈ Finset.range q, ε j`. -/
theorem hybrid_composition_bound {Ω : Type*} [MeasurableSpace Ω] (q : ℕ)
    (H : ℕ → Measure Ω) (hH : ∀ j ≤ q, IsFiniteMeasure (H j)) (ε : ℕ → ℝ)
    (hadj : ∀ j < q, probTvDist (H j) (H (j + 1)) ≤ ε j) :
    probTvDist (H 0) (H q) ≤ ∑ j ∈ Finset.range q, ε j := by
  induction q with
  | zero => simp
  | succ k ih =>
    have hHk : ∀ j ≤ k, IsFiniteMeasure (H j) := fun j hj ↦ hH j (hj.trans (Nat.le_succ k))
    have hadjk : ∀ j < k, probTvDist (H j) (H (j + 1)) ≤ ε j :=
      fun j hj ↦ hadj j (hj.trans (Nat.lt_succ_self k))
    have _ : IsFiniteMeasure (H k) := hH k (Nat.le_succ k)
    rw [Finset.sum_range_succ]
    exact (probTvDist_triangle (H 0) (H k) (H (k + 1))).trans
      (add_le_add (ih hHk hadjk) (hadj k (Nat.lt_succ_self k)))

/-- Distinguishing-advantage corollary of `hybrid_composition_bound` for probability measures. -/
theorem hybrid_advantage_bound {Ω : Type*} [MeasurableSpace Ω] (q : ℕ)
    (H : ℕ → Measure Ω) (hH : ∀ j ≤ q, IsProbabilityMeasure (H j)) (ε : ℕ → ℝ)
    (hadj : ∀ j < q, probTvDist (H j) (H (j + 1)) ≤ ε j)
    {A : Set Ω} (hA : MeasurableSet A) :
    |(H 0).real A - (H q).real A| ≤ ∑ j ∈ Finset.range q, ε j := by
  have _ : IsProbabilityMeasure (H 0) := hH 0 (Nat.zero_le q)
  have _ : IsProbabilityMeasure (H q) := hH q le_rfl
  exact (abs_measureReal_sub_le_probTvDist (H 0) (H q) hA).trans
    (hybrid_composition_bound q H (fun j hj ↦ by have _ := hH j hj; infer_instance) ε hadj)

/-- Conditional prefix bind total-variation bound as a Bochner integral on countable spaces with
measurable singletons. -/
theorem probTvDist_bind_le_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable β] [MeasurableSingletonClass β] (μ : Measure α) [IsProbabilityMeasure μ]
    (κ₀ κ₁ : Kernel α β) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁] :
    probTvDist (μ.bind κ₀) (μ.bind κ₁) ≤ ∫ x, probTvDist (κ₀ x) (κ₁ x) ∂μ := by
  have _ : IsProbabilityMeasure (μ.bind κ₀) := inferInstance
  have _ : IsProbabilityMeasure (μ.bind κ₁) := inferInstance
  have hmeas_tv : Measurable (fun x : α ↦ probTvDist (κ₀ x) (κ₁ x)) := by
    have heq : (fun x : α ↦ probTvDist (κ₀ x) (κ₁ x)) =
        fun x ↦ (1 / 2 : ℝ) * ∑' y : β, |(κ₀ x).real {y} - (κ₁ x).real {y}| :=
      funext fun _ ↦ by rw [probTvDist_def, MeasureTheory.tvDist_eq_tsum_abs_singleton]
    rw [heq]
    refine Measurable.const_mul (Measurable.tsum fun y ↦ ?_) (1 / 2 : ℝ)
    exact continuous_abs.measurable.comp
      ((κ₀.measurable_coe (measurableSet_singleton y)).ennreal_toReal.sub
        (κ₁.measurable_coe (measurableSet_singleton y)).ennreal_toReal)
  have hint_tv : Integrable (fun x : α ↦ probTvDist (κ₀ x) (κ₁ x)) μ :=
    Integrable.of_bound hmeas_tv.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (probTvDist_nonneg _ _)]; exact probTvDist_le_one _ _)
  rw [probTvDist_eq_iSup_abs_measureReal_sub]
  refine ciSup_le fun B ↦ ?_
  by_cases hB : MeasurableSet B
  · rw [ciSup_pos hB]
    have hi₀ : Integrable (fun x ↦ (κ₀ x).real B) μ :=
      Integrable.of_bound (κ₀.measurable_coe hB).ennreal_toReal.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have hi₁ : Integrable (fun x ↦ (κ₁ x).real B) μ :=
      Integrable.of_bound (κ₁.measurable_coe hB).ennreal_toReal.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    rw [measureReal_bind_eq_integral μ κ₀ hB, measureReal_bind_eq_integral μ κ₁ hB,
      ← integral_sub hi₀ hi₁]
    exact abs_integral_le_integral_abs.trans
      (integral_mono (hi₀.sub hi₁).abs hint_tv fun x ↦
        abs_measureReal_sub_le_probTvDist (κ₀ x) (κ₁ x) hB)
  · rw [ciSup_neg hB, Real.sSup_empty]
    exact integral_nonneg fun _ ↦ probTvDist_nonneg _ _

/-- **Conditional hybrid composition bound**: when each adjacent hybrid hop `j → j + 1` factors
through a prefix distribution `μ j` and conditional continuation kernels `κ₀ j, κ₁ j` with
uniform conditional total-variation bound `ε j`, `probTvDist (H 0) (H q)` is bounded by
`∑ j ∈ Finset.range q, ε j`. -/
theorem hybrid_conditional_composition_bound {Ω : Type*} [MeasurableSpace Ω] (q : ℕ)
    (H : ℕ → Measure Ω) (hH : ∀ j ≤ q, IsProbabilityMeasure (H j)) (ε : ℕ → ℝ)
    (hhop : ∀ j < q, ∃ (P : Type*) (_ : MeasurableSpace P) (μ : Measure P)
      (_ : IsProbabilityMeasure μ) (κ₀ κ₁ : Kernel P Ω)
      (_ : IsMarkovKernel κ₀) (_ : IsMarkovKernel κ₁),
      H j = μ.bind κ₀ ∧ H (j + 1) = μ.bind κ₁ ∧ ∀ p : P, probTvDist (κ₀ p) (κ₁ p) ≤ ε j) :
    probTvDist (H 0) (H q) ≤ ∑ j ∈ Finset.range q, ε j := by
  refine hybrid_composition_bound q H (fun j hj ↦ by have _ := hH j hj; infer_instance) ε
    fun j hj ↦ ?_
  obtain ⟨P, _, μ, _, κ₀, κ₁, _, _, h0, h1, hbd⟩ := hhop j hj
  rw [h0, h1]; exact probTvDist_bind_right_le μ κ₀ κ₁ hbd

/-- **Refinement monotonicity of `observerDist`**: enlarging the observer class `Pi ⊆ Pi'`
increases `observerDist`. -/
theorem observerDist_mono_subset {Pi Pi' : Set (ObserverChannel.{u, v} X)} (hsub : Pi ⊆ Pi')
    (x x' : X) :
    observerDist Pi x x' ≤ observerDist Pi' x x' := by
  have hnn := observerDist_nonneg Pi' x x'
  rw [observerDist_def]
  refine Real.sSup_le ?_ hnn
  rintro _ ⟨⟨π, hπ⟩, -, rfl⟩
  rw [observerDist_def]
  exact le_csSup ⟨1, fun _ ⟨_, _, hr⟩ ↦ hr ▸ min_le_left 1 _⟩
    ⟨⟨π, hsub hπ⟩, Set.mem_univ _, rfl⟩

/-- **Antitonicity of `ObsEquiv`**: enlarging the observer class `Pi ⊆ Pi'` refines exact
observer equivalence. -/
theorem obsEquiv_anti_subset {Pi Pi' : Set (ObserverChannel.{u, v} X)} (hsub : Pi ⊆ Pi')
    {x x' : X} (h : ObsEquiv Pi' x x') : ObsEquiv Pi x x' :=
  obsEquiv_iff.mpr fun π hπ ↦ (obsEquiv_iff.mp h) π (hsub hπ)

/-- **Antitonicity of `EpsObsEquiv`**: enlarging the observer class `Pi ⊆ Pi'` refines
approximate observer equivalence. -/
theorem epsObsEquiv_anti_subset {Pi Pi' : Set (ObserverChannel.{u, v} X)} (hsub : Pi ⊆ Pi')
    {ε : ℝ} {x x' : X} (h : EpsObsEquiv Pi' ε x x') : EpsObsEquiv Pi ε x x' :=
  epsObsEquiv_iff.mpr ((observerDist_mono_subset hsub x x').trans (epsObsEquiv_iff.mp h))

/-- Canonical quotient coarsening map `X / Pi' → X / Pi` witnessing that `X / Pi'` refines
`X / Pi` whenever `Pi ⊆ Pi'`. -/
noncomputable def quotientRefinementMap {Pi Pi' : Set (ObserverChannel.{u, v} X)}
    (hsub : Pi ⊆ Pi') : ObsQuotient X Pi' → ObsQuotient X Pi :=
  Quotient.lift (quotientMap Pi) fun _ _ h ↦
    (quotientMap_eq_iff Pi _ _).mpr (obsEquiv_anti_subset hsub h)

/-- Definitional unfolding of `quotientRefinementMap`. -/
theorem quotientRefinementMap_def {Pi Pi' : Set (ObserverChannel.{u, v} X)}
    (hsub : Pi ⊆ Pi') :
    quotientRefinementMap hsub =
      Quotient.lift (quotientMap Pi) fun _ _ h ↦
        (quotientMap_eq_iff Pi _ _).mpr (obsEquiv_anti_subset hsub h) := by rfl

/-- Pointwise evaluation of `quotientRefinementMap` on quotient classes. -/
@[simp, grind =]
theorem quotientRefinementMap_apply {Pi Pi' : Set (ObserverChannel.{u, v} X)}
    (hsub : Pi ⊆ Pi') (x : X) :
    quotientRefinementMap hsub (quotientMap Pi' x) = quotientMap Pi x := by rfl

/-- `quotientRefinementMap` is measurable. -/
@[fun_prop]
theorem measurable_quotientRefinementMap {Pi Pi' : Set (ObserverChannel.{u, v} X)}
    (hsub : Pi ⊆ Pi') : Measurable (quotientRefinementMap hsub) :=
  (measurable_from_quotient (s := obsSetoid Pi')).2 (measurable_quotientMap Pi)

/-- `quotientRefinementMap` is surjective. -/
theorem surjective_quotientRefinementMap {Pi Pi' : Set (ObserverChannel.{u, v} X)}
    (hsub : Pi ⊆ Pi') : Function.Surjective (quotientRefinementMap hsub) := fun q ↦ by
  obtain ⟨x, rfl⟩ := surjective_quotientMap Pi q
  exact ⟨quotientMap Pi' x, rfl⟩

end Composability

/-! ### Approximate Post-Processing Stability and Blackwell Order Interpretation -/

section AppendixDetails

variable {X : Type u} [MeasurableSpace X]

/-- **Approximate observer equivalence stability under post-processing**: if
`EpsObsEquiv Pi ε x x'` holds for a Markov observer class `Pi`, then for every `π ∈ Pi` and every
Markov post-processing kernel `R : Kernel π.Out W`, the post-processed channels satisfy
`probTvDist ((R ∘ₖ π.kernel) x) ((R ∘ₖ π.kernel) x') ≤ ε`. -/
theorem epsObsEquiv_post_processing {Pi : Set (ObserverChannel.{u, v} X)}
    (hPi : IsMarkovObserverClass Pi) {ε : ℝ} {x x' : X} (hx : EpsObsEquiv Pi ε x x')
    {π : ObserverChannel.{u, v} X} (hπ : π ∈ Pi)
    {W : Type w} [MeasurableSpace W] (R : Kernel π.Out W) [IsMarkovKernel R] :
    probTvDist ((R ∘ₖ π.kernel) x) ((R ∘ₖ π.kernel) x') ≤ ε :=
  (observer_post_processing π R x x').trans
    ((probTvDist_le_observerDist hPi hπ x x').trans (epsObsEquiv_iff.mp hx))

/-- **Blackwell order on observer channels**: `W₂` is Blackwell-more-informative than `W₁`
(`W₁ ≤_B W₂`) if there exists a Markov post-processing kernel `R : Kernel W₂.Out W₁.Out` such
that `W₁.kernel = R ∘ₖ W₂.kernel`. -/
def BlackwellMoreInformative (W₂ : ObserverChannel.{u, v} X)
    (W₁ : ObserverChannel.{u, w} X) : Prop :=
  ∃ R : Kernel W₂.Out W₁.Out, IsMarkovKernel R ∧ W₁.kernel = R ∘ₖ W₂.kernel

/-- Definitional unfolding of `BlackwellMoreInformative`. -/
theorem blackwellMoreInformative_def (W₂ : ObserverChannel.{u, v} X)
    (W₁ : ObserverChannel.{u, w} X) :
    BlackwellMoreInformative W₂ W₁ =
      (∃ R : Kernel W₂.Out W₁.Out, IsMarkovKernel R ∧ W₁.kernel = R ∘ₖ W₂.kernel) := by rfl

/-- Characterization of `BlackwellMoreInformative`. -/
@[simp, grind =]
theorem blackwellMoreInformative_iff {W₂ : ObserverChannel.{u, v} X}
    {W₁ : ObserverChannel.{u, w} X} :
    BlackwellMoreInformative W₂ W₁ ↔
      ∃ R : Kernel W₂.Out W₁.Out, IsMarkovKernel R ∧ W₁.kernel = R ∘ₖ W₂.kernel := by rfl

/-- Reflexivity of the Blackwell order. -/
theorem blackwellMoreInformative_refl (W : ObserverChannel.{u, v} X) :
    BlackwellMoreInformative W W :=
  ⟨Kernel.id, inferInstance, by simp⟩

/-- Transitivity of the Blackwell order. -/
theorem blackwellMoreInformative_trans {W₃ : ObserverChannel.{u, v} X}
    {W₂ : ObserverChannel.{u, w} X} {W₁ : ObserverChannel.{u, v} X}
    (h₃₂ : BlackwellMoreInformative W₃ W₂) (h₂₁ : BlackwellMoreInformative W₂ W₁) :
    BlackwellMoreInformative W₃ W₁ := by
  obtain ⟨R₂, hR₂, hW₂⟩ := h₃₂
  obtain ⟨R₁, hR₁, hW₁⟩ := h₂₁
  exact ⟨R₁ ∘ₖ R₂, inferInstance, by rw [hW₁, hW₂, Kernel.comp_assoc]⟩

/-- **Blackwell refinement theorem**: if `W₂` is Blackwell-more-informative than `W₁`, then for
all states `x, x'`,
`probTvDist (W₁.kernel x) (W₁.kernel x') ≤ probTvDist (W₂.kernel x) (W₂.kernel x')`,
every `{W₂}`-equivalence implies `{W₁}`-equivalence, and there is a canonical surjective
measurable map `ObsQuotient X {W₂} → ObsQuotient X {W₁}` witnessing that `{W₂}` refines `{W₁}`. -/
theorem obsEquiv_blackwell_refinement {W₂ : ObserverChannel.{u, v} X}
    {W₁ : ObserverChannel.{u, w} X} (hBW : BlackwellMoreInformative W₂ W₁) :
    (∀ x x' : X,
      probTvDist (W₁.kernel x) (W₁.kernel x') ≤ probTvDist (W₂.kernel x) (W₂.kernel x')) ∧
    (∀ x x' : X, ObsEquiv {W₂} x x' → ObsEquiv {W₁} x x') ∧
    (∃ qmap : ObsQuotient X {W₂} → ObsQuotient X {W₁},
      Measurable qmap ∧ Function.Surjective qmap ∧
      ∀ x : X, qmap (quotientMap {W₂} x) = quotientMap {W₁} x) := by
  obtain ⟨R, hR, hker⟩ := hBW
  have htv : ∀ x x' : X,
      probTvDist (W₁.kernel x) (W₁.kernel x') ≤ probTvDist (W₂.kernel x) (W₂.kernel x') :=
    fun x x' ↦ by rw [hker]; exact observer_post_processing W₂ R x x'
  have heq : ∀ x x' : X, ObsEquiv {W₂} x x' → ObsEquiv {W₁} x x' := fun x x' h2 ↦ by
    rw [obsEquiv_iff]; intro π hπ; rw [Set.mem_singleton_iff] at hπ; subst hπ
    rw [hker, Kernel.comp_apply, Kernel.comp_apply,
      (obsEquiv_iff.mp h2) W₂ (Set.mem_singleton W₂)]
  refine ⟨htv, heq, Quotient.lift (quotientMap {W₁}) fun x x' h ↦
      (quotientMap_eq_iff {W₁} x x').mpr (heq x x' h),
    (measurable_from_quotient (s := obsSetoid {W₂})).2 (measurable_quotientMap _),
    ?_, fun _ ↦ rfl⟩
  intro q; obtain ⟨x, rfl⟩ := surjective_quotientMap {W₁} q; exact ⟨quotientMap {W₂} x, rfl⟩

end AppendixDetails

end Papers.arxiv_2607_03610
