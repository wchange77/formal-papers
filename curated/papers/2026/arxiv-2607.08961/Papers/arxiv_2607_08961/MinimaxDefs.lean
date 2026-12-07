module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berkay Anahtarci, "NL-PAC: Specification
   Ambiguity and Certified Minimax Risk Floors in LLM-Mediated Supervision", arXiv:2607.08961
   (v1), https://arxiv.org/abs/2607.08961v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2607_08961.Geometry

import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Randomized Learners and Minimax Risk Carriers for NL-PAC

This module defines the decision-theoretic carriers for randomized classifiers, mediated learners,
and minimax risks in NL-PAC:

1. **Randomized classifiers**: `classifierKernelRisk` measuring expected disagreement of a Markov
   kernel $\kappa : \mathcal{X} \to \Delta(\mathcal{Y})$ against a target $f : \mathcal{X} \to
   \mathcal{Y}$, deterministic specialization, and the randomized triangle inequality.
2. **Mediated learners and seed-based equivalence**: `sliceKernel`, `learnerSampleRisk`,
   `learnerRisk`, `seedLearnerKernel`, and `seedLearnerRisk_eq_learnerRisk` connecting behavioral
   learner kernels to seed-randomized classifier rules via Fubini's theorem.
3. **Sample-size minimax risk and target-blind reduction**: `dataFreeLearner`,
   `sampleAveragedClassifier`, `minimaxSampleRisk` ($R_m(\mathcal{G})$), `blindMinimaxValue`
   ($V_{\mathrm{blind}}(\mathcal{G})$), `IsTargetBlindOn`, and the exact sample-size reduction
   `minimaxSampleRisk_eq_blindMinimaxValue`.

## Main declarations

- `Papers.arxiv_2607_08961.classifierKernelRisk`,
  `Papers.arxiv_2607_08961.classifierKernelRisk_deterministic`,
  `Papers.arxiv_2607_08961.disagreement_le_add_classifierKernelRisk`: randomized classifier risk
  and pairwise disagreement lower bound.
- `Papers.arxiv_2607_08961.learnerSampleRisk`,
  `Papers.arxiv_2607_08961.learnerRisk`,
  `Papers.arxiv_2607_08961.seedLearnerKernel`,
  `Papers.arxiv_2607_08961.seedLearnerRisk_eq_learnerRisk`: mediated learner risk and seed-rule
  equivalence.
- `Papers.arxiv_2607_08961.dataFreeLearner`,
  `Papers.arxiv_2607_08961.sampleAveragedClassifier`,
  `Papers.arxiv_2607_08961.minimaxSampleRisk`,
  `Papers.arxiv_2607_08961.blindMinimaxValue`,
  `Papers.arxiv_2607_08961.IsTargetBlindOn`,
  `Papers.arxiv_2607_08961.minimaxSampleRisk_eq_blindMinimaxValue`: minimax risk functionals and
  sample-size invariance under target blindness.

## Source correspondence

Corresponds to Section 2.1, Section 3.1, Section 3.2 ($R_m(\mathcal{G})$), and Section 3.3
($V_{\mathrm{blind}}(\mathcal{G})$) of `arXiv:2607.08961v1`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_08961

private lemma probReal_le_one_minimax {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {s : Set α} :
    μ.real s ≤ 1 :=
  (measureReal_mono (subset_univ s)).trans_eq probReal_univ

private lemma measurable_kernel_err {Z X Y : Type*}
    [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] [Finite Y]
    (κ : Kernel Z Y) {g : Z → X} (hg : Measurable g) {f : X → Y} (hf : Measurable f) :
    Measurable (fun z : Z ↦ (κ z).real {y : Y | y ≠ f (g z)}) := by
  cases nonempty_fintype Y
  classical
  have heq : (fun z : Z ↦ (κ z).real {y : Y | y ≠ f (g z)}) =
      fun z ↦ ∑ y : Y,
        ({z' : Z | f (g z') = y}).indicator (fun z' ↦ (κ z').real ({y}ᶜ)) z := by
    ext z
    rw [Finset.sum_eq_single (f (g z))]
    · have hmem : z ∈ {z' : Z | f (g z') = f (g z)} := rfl
      rw [Set.indicator_of_mem hmem]
      rfl
    · intro y _ hy
      have hnmem : z ∉ {z' : Z | f (g z') = y} := fun h ↦ hy h.symm
      exact Set.indicator_of_notMem hnmem _
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun y _ ↦ ?_
  have hk : Measurable (fun z' : Z ↦ (κ z').real ({y}ᶜ)) :=
    (κ.measurable_coe (MeasurableSet.singleton y).compl).ennreal_toReal
  exact hk.indicator ((hf.comp hg) (MeasurableSet.singleton y))

/-! ### Randomized classifiers, learners, and minimax risk -/

section LearnerAndMinimax

/-- Expected disagreement risk $\int_{\mathcal{X}} \kappa(x)(\{y \neq f(x)\})\,\mathrm{d}P(x)$ of a
randomized classifier $\kappa : \mathcal{X} \to \Delta(\mathcal{Y})$ against target $f$. -/
noncomputable def classifierKernelRisk {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (κ : Kernel X Y) (f : X → Y) : ℝ :=
  ∫ x, (κ x).real {y : Y | y ≠ f x} ∂P

/-- Definitional unfolding of `classifierKernelRisk`. -/
lemma classifierKernelRisk_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (κ : Kernel X Y) (f : X → Y) :
    classifierKernelRisk P κ f = ∫ x, (κ x).real {y : Y | y ≠ f x} ∂P := by
  unfold classifierKernelRisk; rfl

/-- Randomized classifier risk is nonnegative. -/
lemma classifierKernelRisk_nonneg {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (κ : Kernel X Y) (f : X → Y) :
    0 ≤ classifierKernelRisk P κ f := by
  rw [classifierKernelRisk_def]
  exact integral_nonneg fun _ ↦ measureReal_nonneg

/-- Under a probability distribution $P$ and Markov classifier $\kappa$, risk is at most $1$. -/
lemma classifierKernelRisk_le_one {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Finite Y]
    (P : Measure X) [IsProbabilityMeasure P]
    (κ : Kernel X Y) [IsMarkovKernel κ] {f : X → Y} (hf : Measurable f) :
    classifierKernelRisk P κ f ≤ 1 := by
  rw [classifierKernelRisk_def]
  have hint : Integrable (fun x : X ↦ (κ x).real {y : Y | y ≠ f x}) P := by
    refine Integrable.of_bound (measurable_kernel_err κ measurable_id hf).aestronglyMeasurable 1 ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact probReal_le_one_minimax
  exact (integral_mono hint (integrable_const 1) fun _ ↦ probReal_le_one_minimax).trans_eq
    (by simp)

/-- For a deterministic measurable classifier $h : \mathcal{X} \to \mathcal{Y}$,
`classifierKernelRisk` reduces to `disagreement P h f`. -/
theorem classifierKernelRisk_deterministic {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Finite Y]
    (P : Measure X)
    {h f : X → Y} (hh : Measurable h) (hf : Measurable f) :
    classifierKernelRisk P (Kernel.deterministic h hh) f = disagreement P h f := by
  cases nonempty_fintype Y
  have hEq : MeasurableSet {x : X | h x = f x} := by
    have hu : {x : X | h x = f x} = ⋃ y : Y, {x : X | h x = y} ∩ {x : X | f x = y} := by
      ext x; simp [eq_comm]
    rw [hu]
    exact MeasurableSet.iUnion fun y ↦
      (hh (MeasurableSet.singleton y)).inter (hf (MeasurableSet.singleton y))
  have hNe : MeasurableSet {x : X | h x ≠ f x} := by
    simpa [Set.compl_ofPred] using hEq.compl
  rw [classifierKernelRisk_def, disagreement_def]
  have hpt : (fun x : X ↦ (Kernel.deterministic h hh x).real {y : Y | y ≠ f x}) =
      {x : X | h x ≠ f x}.indicator 1 := by
    ext x
    rw [Kernel.deterministic_apply, Measure.real_def,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    by_cases hx : h x ≠ f x
    · have hm : h x ∈ {y : Y | y ≠ f x} := hx
      simp [hx, hm]
    · push Not at hx
      have hm : h x ∉ {y : Y | y ≠ f x} := fun hne ↦ hne hx
      have hx' : x ∉ {x' : X | h x' ≠ f x'} := fun hne ↦ hne hx
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hx', ENNReal.toReal_zero]
  rw [hpt, integral_indicator_one hNe]

/-- Triangle inequality for randomized classifiers: against any two measurable targets $f_1, f_2$,
the sum of risks of any Markov classifier $\kappa$ is at least $d_P(f_1, f_2)$. -/
theorem disagreement_le_add_classifierKernelRisk {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Finite Y]
    (P : Measure X) [IsProbabilityMeasure P]
    (κ : Kernel X Y) [IsMarkovKernel κ] {f₁ f₂ : X → Y}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    disagreement P f₁ f₂ ≤ classifierKernelRisk P κ f₁ + classifierKernelRisk P κ f₂ := by
  cases nonempty_fintype Y
  have hEq : MeasurableSet {x : X | f₁ x = f₂ x} := by
    have hu : {x : X | f₁ x = f₂ x} = ⋃ y : Y, {x : X | f₁ x = y} ∩ {x : X | f₂ x = y} := by
      ext x; simp [eq_comm]
    rw [hu]
    exact MeasurableSet.iUnion fun y ↦
      (hf₁ (MeasurableSet.singleton y)).inter (hf₂ (MeasurableSet.singleton y))
  have hNe : MeasurableSet {x : X | f₁ x ≠ f₂ x} := by
    simpa [Set.compl_ofPred] using hEq.compl
  have hint₁ : Integrable (fun x : X ↦ (κ x).real {y : Y | y ≠ f₁ x}) P := by
    refine Integrable.of_bound (measurable_kernel_err κ measurable_id hf₁).aestronglyMeasurable 1 ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact probReal_le_one_minimax
  have hint₂ : Integrable (fun x : X ↦ (κ x).real {y : Y | y ≠ f₂ x}) P := by
    refine Integrable.of_bound (measurable_kernel_err κ measurable_id hf₂).aestronglyMeasurable 1 ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact probReal_le_one_minimax
  rw [disagreement_def, ← integral_indicator_one hNe, classifierKernelRisk_def,
    classifierKernelRisk_def, ← integral_add hint₁ hint₂]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator hNe) (hint₁.add hint₂) fun x ↦ ?_
  by_cases hx : f₁ x ≠ f₂ x
  · have hm : x ∈ {x' : X | f₁ x' ≠ f₂ x'} := hx
    rw [Set.indicator_of_mem hm, Pi.one_apply]
    have huniv : ({y : Y | y ≠ f₁ x} ∪ {y : Y | y ≠ f₂ x}) = Set.univ := by
      ext y
      simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
      by_contra hnot
      push Not at hnot
      exact hx (hnot.1.symm.trans hnot.2)
    have hle := measureReal_union_le {y : Y | y ≠ f₁ x} {y : Y | y ≠ f₂ x} (μ := κ x)
    rw [huniv, probReal_univ] at hle
    exact hle
  · push Not at hx
    have hm : x ∉ {x' : X | f₁ x' ≠ f₂ x'} := fun hne ↦ hne hx
    rw [Set.indicator_of_notMem hm]
    exact add_nonneg measureReal_nonneg measureReal_nonneg

/-- Slice of a randomized learner kernel $\hat h : \mathcal{S} \times \mathcal{X} \to
\Delta(\mathcal{Y})$ at a realized sample $s \in \mathcal{S}$. -/
noncomputable def sliceKernel {S X Y : Type*}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    (hatH : Kernel (S × X) Y) (s : S) : Kernel X Y :=
  Kernel.comap hatH (Prod.mk s) (measurable_const.prodMk measurable_id)

/-- Definitional unfolding of `sliceKernel`. -/
lemma sliceKernel_def {S X Y : Type*}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    (hatH : Kernel (S × X) Y) (s : S) :
    sliceKernel hatH s =
      Kernel.comap hatH (Prod.mk s) (measurable_const.prodMk measurable_id) := by
  unfold sliceKernel; rfl

/-- Evaluation of `sliceKernel` at an input $x \in \mathcal{X}$. -/
@[simp, grind =]
lemma sliceKernel_apply {S X Y : Type*}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    (hatH : Kernel (S × X) Y) (s : S) (x : X) :
    sliceKernel hatH s x = hatH (s, x) := by
  rw [sliceKernel_def, Kernel.comap_apply]

instance instIsMarkovKernelSliceKernel {S X Y : Type*}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    (hatH : Kernel (S × X) Y) [IsMarkovKernel hatH] (s : S) :
    IsMarkovKernel (sliceKernel hatH s) := by
  rw [sliceKernel_def]
  infer_instance

/-- Sample-conditional disagreement risk $d_P(\hat h(s), f)$ of a learner $\hat h$ at sample $s$. -/
noncomputable def learnerSampleRisk {S X Y : Type*}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (hatH : Kernel (S × X) Y) (f : X → Y) (s : S) : ℝ :=
  classifierKernelRisk P (sliceKernel hatH s) f

/-- Definitional unfolding of `learnerSampleRisk`. -/
lemma learnerSampleRisk_def {S X Y : Type*}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (hatH : Kernel (S × X) Y) (f : X → Y) (s : S) :
    learnerSampleRisk P hatH f s = classifierKernelRisk P (sliceKernel hatH s) f := by
  unfold learnerSampleRisk; rfl

/-- Sample-conditional learner risk is nonnegative. -/
lemma learnerSampleRisk_nonneg {S X Y : Type*}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (hatH : Kernel (S × X) Y) (f : X → Y) (s : S) :
    0 ≤ learnerSampleRisk P hatH f s := by
  rw [learnerSampleRisk_def]
  exact classifierKernelRisk_nonneg P (sliceKernel hatH s) f

/-- Sample-conditional learner risk is measurable in the sample $s$. -/
lemma measurable_learnerSampleRisk {S X Y : Type*}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] [Finite Y]
    (P : Measure X) [IsFiniteMeasure P]
    (hatH : Kernel (S × X) Y) {f : X → Y} (hf : Measurable f) :
    Measurable (learnerSampleRisk P hatH f) := by
  have heq : learnerSampleRisk P hatH f =
      fun s : S ↦ ∫ x, (hatH (s, x)).real {y : Y | y ≠ f x} ∂P := by
    ext s
    simp [learnerSampleRisk_def, classifierKernelRisk_def]
  rw [heq]
  have hjoint : Measurable (fun p : S × X ↦ (hatH p).real {y : Y | y ≠ f p.2}) :=
    measurable_kernel_err hatH measurable_snd hf
  exact hjoint.stronglyMeasurable.integral_prod_right'.measurable

/-- Sample-conditional learner risk is integrable under any finite sample measure $Q$. -/
lemma integrable_learnerSampleRisk {S X Y : Type*}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] [Finite Y]
    (P : Measure X) [IsProbabilityMeasure P]
    (Q : Measure S) [IsFiniteMeasure Q]
    (hatH : Kernel (S × X) Y) [IsMarkovKernel hatH] {f : X → Y} (hf : Measurable f) :
    Integrable (learnerSampleRisk P hatH f) Q := by
  refine Integrable.of_bound
    (measurable_learnerSampleRisk P hatH hf).aestronglyMeasurable 1 ?_
  filter_upwards with s
  rw [Real.norm_of_nonneg (learnerSampleRisk_nonneg P hatH f s), learnerSampleRisk_def]
  exact classifierKernelRisk_le_one P (sliceKernel hatH s) hf

/-- Expected mediated disagreement risk $\mathbb{E}_{S \sim Q}[d_P(\hat h(S), f)]$ of a measurable,
possibly randomized learner $\hat h$ under sample law $Q$. -/
noncomputable def learnerRisk {S X Y : Type*}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure S) (hatH : Kernel (S × X) Y) (f : X → Y) : ℝ :=
  ∫ s, learnerSampleRisk P hatH f s ∂Q

/-- Definitional unfolding of `learnerRisk`. -/
lemma learnerRisk_def {S X Y : Type*}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure S) (hatH : Kernel (S × X) Y) (f : X → Y) :
    learnerRisk P Q hatH f = ∫ s, learnerSampleRisk P hatH f s ∂Q := by
  unfold learnerRisk; rfl

/-- Expected learner risk is nonnegative. -/
lemma learnerRisk_nonneg {S X Y : Type*}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure S) (hatH : Kernel (S × X) Y) (f : X → Y) :
    0 ≤ learnerRisk P Q hatH f := by
  rw [learnerRisk_def]
  exact integral_nonneg fun s ↦ learnerSampleRisk_nonneg P hatH f s

/-- Under probability laws $P$ and $Q$, expected learner risk is at most $1$. -/
lemma learnerRisk_le_one {S X Y : Type*}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] [Finite Y]
    (P : Measure X) [IsProbabilityMeasure P]
    (Q : Measure S) [IsProbabilityMeasure Q]
    (hatH : Kernel (S × X) Y) [IsMarkovKernel hatH] {f : X → Y} (hf : Measurable f) :
    learnerRisk P Q hatH f ≤ 1 := by
  rw [learnerRisk_def]
  refine (integral_mono (integrable_learnerSampleRisk P Q hatH hf) (integrable_const 1)
    fun s ↦ ?_).trans_eq (by simp)
  rw [learnerSampleRisk_def]
  exact classifierKernelRisk_le_one P (sliceKernel hatH s) hf

/-- Behavioral learner kernel induced by a jointly measurable seed-randomized classifier rule
$h : \mathcal{S} \times \mathcal{W} \times \mathcal{X} \to \mathcal{Y}$ with internal randomness law
$\mu_W$. -/
noncomputable def seedLearnerKernel {S W X Y : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace Y]
    (μW : Measure W) [IsProbabilityMeasure μW]
    {h : S × W × X → Y} (hh : Measurable h) : Kernel (S × X) Y where
  toFun p := μW.map (fun w ↦ h (p.1, w, p.2))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    have hswap : Measurable (fun q : (S × X) × W ↦ (q.1.1, q.2, q.1.2)) :=
      (measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    have hpre : MeasurableSet ((fun q : (S × X) × W ↦ h (q.1.1, q.2, q.1.2)) ⁻¹' A) :=
      (hh.comp hswap) hA
    have heq : (fun p : S × X ↦ (μW.map (fun w ↦ h (p.1, w, p.2))) A) =
        fun p : S × X ↦ (Kernel.const (S × X) μW p)
          (Prod.mk p ⁻¹' ((fun q : (S × X) × W ↦ h (q.1.1, q.2, q.1.2)) ⁻¹' A)) := by
      ext p
      have hw : Measurable (fun w : W ↦ h (p.1, w, p.2)) :=
        hh.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
      rw [Measure.map_apply hw hA, Kernel.const_apply]
      rfl
    rw [heq]
    exact Kernel.measurable_kernel_prodMk_left hpre

instance instIsMarkovKernelSeedLearnerKernel {S W X Y : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace Y]
    (μW : Measure W) [IsProbabilityMeasure μW]
    {h : S × W × X → Y} (hh : Measurable h) :
    IsMarkovKernel (seedLearnerKernel μW hh) where
  isProbabilityMeasure p := by
    have hw : Measurable (fun w : W ↦ h (p.1, w, p.2)) :=
      hh.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    exact (Measure.isProbabilityMeasure_map_iff (μ := μW) hw.aemeasurable).mpr inferInstance

/-- Expected disagreement risk of a seed-randomized classifier rule coincides with `learnerRisk` of
its induced `seedLearnerKernel`. -/
theorem seedLearnerRisk_eq_learnerRisk {S W X Y : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] [Finite Y]
    (P : Measure X) [IsProbabilityMeasure P]
    (Q : Measure S) [IsProbabilityMeasure Q]
    (μW : Measure W) [IsProbabilityMeasure μW]
    {h : S × W × X → Y} (hh : Measurable h) {f : X → Y} (hf : Measurable f) :
    ∫ sw : S × W, disagreement P (fun x ↦ h (sw.1, sw.2, x)) f ∂(Q.prod μW) =
      learnerRisk P Q (seedLearnerKernel μW hh) f := by
  cases nonempty_fintype Y
  let ind : (S × W) × X → ℝ :=
    {q : (S × W) × X | h (q.1.1, q.1.2, q.2) ≠ f q.2}.indicator 1
  have hEq : MeasurableSet {q : (S × W) × X | h (q.1.1, q.1.2, q.2) = f q.2} := by
    have hu : {q : (S × W) × X | h (q.1.1, q.1.2, q.2) = f q.2} =
        ⋃ y : Y, {q | h (q.1.1, q.1.2, q.2) = y} ∩ {q | f q.2 = y} := by
      ext q; simp [eq_comm]
    rw [hu]
    have hq : Measurable (fun q : (S × W) × X ↦ (q.1.1, q.1.2, q.2)) :=
      (measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact MeasurableSet.iUnion fun y ↦
      ((hh.comp hq) (MeasurableSet.singleton y)).inter
        ((hf.comp measurable_snd) (MeasurableSet.singleton y))
  have hNe : MeasurableSet {q : (S × W) × X | h (q.1.1, q.1.2, q.2) ≠ f q.2} := by
    simpa [Set.compl_ofPred] using hEq.compl
  have hind_meas : Measurable ind := measurable_const.indicator hNe
  have hind_int : Integrable ind ((Q.prod μW).prod P) := by
    refine Integrable.of_bound hind_meas.aestronglyMeasurable 1 ?_
    filter_upwards with q
    by_cases hq : q ∈ {q' : (S × W) × X | h (q'.1.1, q'.1.2, q'.2) ≠ f q'.2}
    · simp [ind, hq]
    · simp [ind, hq]
  have hdis : ∀ sw : S × W, disagreement P (fun x ↦ h (sw.1, sw.2, x)) f =
      ∫ x, ind (sw, x) ∂P := by
    intro sw
    rw [disagreement_def]
    have hsw : MeasurableSet {x : X | h (sw.1, sw.2, x) ≠ f x} :=
      measurable_prodMk_left hNe
    rw [← integral_indicator_one hsw]
    rfl
  simp_rw [hdis]
  have hassoc : ∀ s : S,
      Integrable (fun wx : W × X ↦ ind ((s, wx.1), wx.2)) (μW.prod P) := by
    intro s
    have hms : Measurable (fun wx : W × X ↦ ind ((s, wx.1), wx.2)) :=
      hind_meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    refine Integrable.of_bound hms.aestronglyMeasurable 1 ?_
    filter_upwards with wx
    by_cases hwx : ((s, wx.1), wx.2) ∈
        {q' : (S × W) × X | h (q'.1.1, q'.1.2, q'.2) ≠ f q'.2}
    · simp [ind, hwx]
    · simp [ind, hwx]
  have houter : Integrable (fun sw : S × W ↦ ∫ x, ind (sw, x) ∂P) (Q.prod μW) :=
    hind_int.integral_prod_left
  rw [integral_prod _ houter, learnerRisk_def]
  refine integral_congr_ae (ae_of_all Q fun s ↦ ?_)
  dsimp only
  have h1 : (∫ w, ∫ x, ind ((s, w), x) ∂P ∂μW) =
      ∫ wx : W × X, ind ((s, wx.1), wx.2) ∂(μW.prod P) :=
    (integral_prod (fun wx : W × X ↦ ind ((s, wx.1), wx.2)) (hassoc s)).symm
  have h2 : (∫ wx : W × X, ind ((s, wx.1), wx.2) ∂(μW.prod P)) =
      ∫ x, ∫ w, ind ((s, w), x) ∂μW ∂P :=
    integral_prod_symm (fun wx : W × X ↦ ind ((s, wx.1), wx.2)) (hassoc s)
  rw [h1, h2, learnerSampleRisk_def, classifierKernelRisk_def]
  refine integral_congr_ae (ae_of_all P fun x ↦ ?_)
  dsimp only
  have hw : Measurable (fun w : W ↦ h (s, w, x)) :=
    hh.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have hsetW : MeasurableSet {w : W | h (s, w, x) ≠ f x} :=
    hw (MeasurableSet.singleton (f x)).compl
  have hindW : (fun w : W ↦ ind ((s, w), x)) = {w : W | h (s, w, x) ≠ f x}.indicator 1 := rfl
  rw [hindW, integral_indicator_one hsetW, sliceKernel_apply]
  unfold seedLearnerKernel
  change μW.real {w : W | h (s, w, x) ≠ f x} =
    (μW.map (fun w ↦ h (s, w, x))).real {y : Y | y ≠ f x}
  rw [map_measureReal_apply hw MeasurableSet.of_discrete]
  rfl

/-- Data-independent learner wrapping a fixed randomized classifier $\kappa : \mathcal{X} \to
\Delta(\mathcal{Y})$ by ignoring the sample $s \in \mathcal{S}$. -/
noncomputable def dataFreeLearner {S X Y : Type*}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) : Kernel (S × X) Y :=
  Kernel.comap κ Prod.snd measurable_snd

/-- Definitional unfolding of `dataFreeLearner`. -/
lemma dataFreeLearner_def {S X Y : Type*}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) :
    dataFreeLearner (S := S) κ = Kernel.comap κ Prod.snd measurable_snd := by
  unfold dataFreeLearner; rfl

/-- Evaluation of `dataFreeLearner` at $(s, x)$. -/
@[simp, grind =]
lemma dataFreeLearner_apply {S X Y : Type*}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) (p : S × X) :
    dataFreeLearner κ p = κ p.2 := by
  rw [dataFreeLearner_def, Kernel.comap_apply]

instance instIsMarkovKernelDataFreeLearner {S X Y : Type*}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    IsMarkovKernel (dataFreeLearner (S := S) κ) := by
  rw [dataFreeLearner_def]
  infer_instance

/-- Under any probability sample law $Q$, the risk of `dataFreeLearner κ` equals
`classifierKernelRisk P κ f`. -/
@[simp, grind =]
lemma learnerRisk_dataFreeLearner {S X Y : Type*}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure S) [IsProbabilityMeasure Q]
    (κ : Kernel X Y) (f : X → Y) :
    learnerRisk P Q (dataFreeLearner κ) f = classifierKernelRisk P κ f := by
  have hslice : ∀ s : S, sliceKernel (dataFreeLearner (S := S) κ) s = κ := by
    intro s; ext x A
    simp
  simp [learnerRisk_def, learnerSampleRisk_def, hslice]

/-- Data-independent randomized classifier obtained by averaging a learner $\hat h$ over a sample
law $Q$. -/
noncomputable def sampleAveragedClassifier {S X Y : Type*}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    (Q : Measure S) (hatH : Kernel (S × X) Y) : Kernel X Y :=
  hatH ∘ₖ (Kernel.const X Q ×ₖ Kernel.id)

instance instIsMarkovKernelSampleAveragedClassifier {S X Y : Type*}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    (Q : Measure S) [IsProbabilityMeasure Q]
    (hatH : Kernel (S × X) Y) [IsMarkovKernel hatH] :
    IsMarkovKernel (sampleAveragedClassifier Q hatH) := by
  unfold sampleAveragedClassifier
  infer_instance

/-- Averaging a learner $\hat h$ over a sample law $Q$ preserves its expected risk against every
measurable target $f$. -/
theorem classifierKernelRisk_sampleAveragedClassifier {S X Y : Type*}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] [Finite Y]
    (P : Measure X) [IsProbabilityMeasure P]
    (Q : Measure S) [IsProbabilityMeasure Q]
    (hatH : Kernel (S × X) Y) [IsMarkovKernel hatH] {f : X → Y} (hf : Measurable f) :
    classifierKernelRisk P (sampleAveragedClassifier Q hatH) f =
      learnerRisk P Q hatH f := by
  have hjoint_m : Measurable (fun p : S × X ↦ (hatH p).real {y : Y | y ≠ f p.2}) :=
    measurable_kernel_err hatH measurable_snd hf
  have hjoint_int : Integrable (fun p : S × X ↦ (hatH p).real {y : Y | y ≠ f p.2}) (Q.prod P) := by
    refine Integrable.of_bound hjoint_m.aestronglyMeasurable 1 ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact probReal_le_one_minimax
  have hpt : ∀ x : X, (sampleAveragedClassifier Q hatH x).real {y : Y | y ≠ f x} =
      ∫ s, (hatH (s, x)).real {y : Y | y ≠ f x} ∂Q := by
    intro x
    have hA : MeasurableSet {y : Y | y ≠ f x} := (MeasurableSet.singleton (f x)).compl
    let ins : S → S × X := fun s ↦ (s, x)
    have hins : Measurable ins := measurable_id.prodMk measurable_const
    have hprod : (Kernel.const X Q ×ₖ Kernel.id) x = Q.map ins := by
      rw [Kernel.prod_apply, Kernel.const_apply, Kernel.id_apply]
      ext B hB
      rw [Measure.prod_apply hB, Measure.map_apply hins hB]
      have hcongr : (fun s : S ↦ (Measure.dirac x) (Prod.mk s ⁻¹' B)) =
          (ins ⁻¹' B).indicator 1 := by
        ext s
        rw [Measure.dirac_apply' x (measurable_prodMk_left hB)]
        by_cases hsx : (s, x) ∈ B <;> simp [ins, hsx]
      rw [hcongr, lintegral_indicator_one (hins hB)]
    unfold sampleAveragedClassifier
    rw [Measure.real_def, Kernel.comp_apply' _ _ _ hA, hprod,
      lintegral_map (hatH.measurable_coe hA) hins]
    have hslice_m : Measurable (fun s : S ↦ (hatH (s, x)).real {y : Y | y ≠ f x}) :=
      (hatH.measurable_coe hA).ennreal_toReal.comp hins
    have hslice_int : Integrable (fun s : S ↦ (hatH (s, x)).real {y : Y | y ≠ f x}) Q := by
      refine Integrable.of_bound hslice_m.aestronglyMeasurable 1 ?_
      filter_upwards with s
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact probReal_le_one_minimax
    have hofReal : (∫⁻ s, hatH (ins s) {y : Y | y ≠ f x} ∂Q) =
        ENNReal.ofReal (∫ s, (hatH (s, x)).real {y : Y | y ≠ f x} ∂Q) := by
      rw [ofReal_integral_eq_lintegral_ofReal hslice_int (ae_of_all Q fun _ ↦ measureReal_nonneg)]
      refine lintegral_congr fun s ↦ ?_
      dsimp [ins]
      rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hofReal, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]
  rw [classifierKernelRisk_def, learnerRisk_def]
  simp_rw [hpt, learnerSampleRisk_def, classifierKernelRisk_def, sliceKernel_apply]
  have h1 := (integral_prod_symm (fun p : S × X ↦ (hatH p).real {y : Y | y ≠ f p.2})
    hjoint_int).symm
  have h2 := integral_prod (fun p : S × X ↦ (hatH p).real {y : Y | y ≠ f p.2}) hjoint_int
  exact h1.trans h2

/-- Sample-size-$m$ minimax mediated risk
$R_m(\mathcal{G}) := \inf_{\hat h} \sup_{f \in \mathcal{G}} \mathbb{E}_{S \sim P_f^{\otimes m}}
[d_P(\hat h(S), f)]$ over all Markov randomized learners. -/
noncomputable def minimaxSampleRisk {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (oneLaw : (X → Y) → Measure (X × Y)) (G : Set (X → Y)) (m : ℕ) : ℝ :=
  sInf ((fun κ : {κ : Kernel ((Fin m → X × Y) × X) Y // IsMarkovKernel κ} ↦
    sSup ((fun f : X → Y ↦
      learnerRisk P (Measure.pi fun _ : Fin m ↦ oneLaw f) κ.1 f) '' G)) '' Set.univ)

/-- Definitional unfolding of `minimaxSampleRisk`. -/
lemma minimaxSampleRisk_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (oneLaw : (X → Y) → Measure (X × Y)) (G : Set (X → Y)) (m : ℕ) :
    minimaxSampleRisk P oneLaw G m =
      sInf ((fun κ : {κ : Kernel ((Fin m → X × Y) × X) Y // IsMarkovKernel κ} ↦
        sSup ((fun f : X → Y ↦
          learnerRisk P (Measure.pi fun _ : Fin m ↦ oneLaw f) κ.1 f) '' G)) '' Set.univ) := by
  unfold minimaxSampleRisk; rfl

/-- Data-independent minimax risk $V_{\mathrm{blind}}(\mathcal{G}) :=
\inf_{\kappa} \sup_{f \in \mathcal{G}} \mathrm{classifierKernelRisk}(P, \kappa, f)$ over all Markov
randomized classifiers $\kappa : \mathcal{X} \to \Delta(\mathcal{Y})$. -/
noncomputable def blindMinimaxValue {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (G : Set (X → Y)) : ℝ :=
  sInf ((fun κ : {κ : Kernel X Y // IsMarkovKernel κ} ↦
    sSup ((fun f : X → Y ↦ classifierKernelRisk P κ.1 f) '' G)) '' Set.univ)

/-- Definitional unfolding of `blindMinimaxValue`. -/
lemma blindMinimaxValue_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (G : Set (X → Y)) :
    blindMinimaxValue P G =
      sInf ((fun κ : {κ : Kernel X Y // IsMarkovKernel κ} ↦
        sSup ((fun f : X → Y ↦ classifierKernelRisk P κ.1 f) '' G)) '' Set.univ) := by
  unfold blindMinimaxValue; rfl

/-- Target-blindness of a target-indexed law `oneLaw` on a target family $\mathcal{G}$: all targets
in $\mathcal{G}$ induce the same law. -/
def IsTargetBlindOn {α β : Type*} (oneLaw : α → β) (G : Set α) : Prop :=
  ∀ f₁ ∈ G, ∀ f₂ ∈ G, oneLaw f₁ = oneLaw f₂

/-- Definitional unfolding of `IsTargetBlindOn`. -/
lemma isTargetBlindOn_def {α β : Type*} (oneLaw : α → β) (G : Set α) :
    IsTargetBlindOn oneLaw G = (∀ f₁ ∈ G, ∀ f₂ ∈ G, oneLaw f₁ = oneLaw f₂) := by
  unfold IsTargetBlindOn; rfl

/-- Equivalence characterization of `IsTargetBlindOn`. -/
@[simp, grind =]
lemma isTargetBlindOn_iff {α β : Type*} {oneLaw : α → β} {G : Set α} :
    IsTargetBlindOn oneLaw G ↔ ∀ f₁ ∈ G, ∀ f₂ ∈ G, oneLaw f₁ = oneLaw f₂ := by
  rw [isTargetBlindOn_def]

/-- Target-blindness is monotone under subset inclusion. -/
lemma IsTargetBlindOn.mono {α β : Type*} {oneLaw : α → β} {G₁ G₂ : Set α}
    (h : IsTargetBlindOn oneLaw G₂) (hsub : G₁ ⊆ G₂) :
    IsTargetBlindOn oneLaw G₁ := by
  rw [isTargetBlindOn_iff] at h ⊢
  exact fun f₁ hf₁ f₂ hf₂ ↦ h f₁ (hsub hf₁) f₂ (hsub hf₂)

/-- Upper bound on `minimaxSampleRisk` witnessed by a specific Markov learner $\hat h$. -/
lemma minimaxSampleRisk_le_of_learner {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (oneLaw : (X → Y) → Measure (X × Y)) (G : Set (X → Y)) (m : ℕ)
    (hatH : Kernel ((Fin m → X × Y) × X) Y) [IsMarkovKernel hatH] :
    minimaxSampleRisk P oneLaw G m ≤
      sSup ((fun f : X → Y ↦
        learnerRisk P (Measure.pi fun _ : Fin m ↦ oneLaw f) hatH f) '' G) := by
  rw [minimaxSampleRisk_def]
  refine csInf_le ⟨0, ?_⟩ ⟨⟨hatH, inferInstance⟩, Set.mem_univ _, rfl⟩
  rintro _ ⟨κ, _, rfl⟩
  exact Real.sSup_nonneg fun _ ⟨f, _, hf⟩ ↦ hf ▸ learnerRisk_nonneg P _ κ.1 f

/-- Lower bound criterion for `minimaxSampleRisk`. -/
lemma le_minimaxSampleRisk {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y]
    (P : Measure X) (oneLaw : (X → Y) → Measure (X × Y)) (G : Set (X → Y)) (m : ℕ)
    {c : ℝ} (h : ∀ (hatH : Kernel ((Fin m → X × Y) × X) Y), IsMarkovKernel hatH →
      c ≤ sSup ((fun f : X → Y ↦
        learnerRisk P (Measure.pi fun _ : Fin m ↦ oneLaw f) hatH f) '' G)) :
    c ≤ minimaxSampleRisk P oneLaw G m := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  rw [minimaxSampleRisk_def]
  refine le_csInf ⟨_, ⟨⟨Kernel.const ((Fin m → X × Y) × X) (Measure.dirac y₀), inferInstance⟩,
    Set.mem_univ _, rfl⟩⟩ ?_
  rintro _ ⟨κ, _, rfl⟩
  exact h κ.1 κ.2

/-- Upper bound on `blindMinimaxValue` witnessed by a specific Markov classifier $\kappa$. -/
lemma blindMinimaxValue_le_of_classifier {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (G : Set (X → Y)) (κ : Kernel X Y) [IsMarkovKernel κ] :
    blindMinimaxValue P G ≤ sSup ((fun f : X → Y ↦ classifierKernelRisk P κ f) '' G) := by
  rw [blindMinimaxValue_def]
  refine csInf_le ⟨0, ?_⟩ ⟨⟨κ, inferInstance⟩, Set.mem_univ _, rfl⟩
  rintro _ ⟨κ', _, rfl⟩
  exact Real.sSup_nonneg fun _ ⟨f, _, hf⟩ ↦ hf ▸ classifierKernelRisk_nonneg P κ'.1 f

/-- Lower bound criterion for `blindMinimaxValue`. -/
lemma le_blindMinimaxValue {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y]
    (P : Measure X) (G : Set (X → Y)) {c : ℝ}
    (h : ∀ (κ : Kernel X Y), IsMarkovKernel κ →
      c ≤ sSup ((fun f : X → Y ↦ classifierKernelRisk P κ f) '' G)) :
    c ≤ blindMinimaxValue P G := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  rw [blindMinimaxValue_def]
  refine le_csInf ⟨_, ⟨⟨Kernel.const X (Measure.dirac y₀), inferInstance⟩,
    Set.mem_univ _, rfl⟩⟩ ?_
  rintro _ ⟨κ, _, rfl⟩
  exact h κ.1 κ.2

/-- BddAbove helper for `learnerRisk` over a family of measurable targets. -/
lemma bddAbove_learnerRisk_image {S X Y : Type*}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] [Finite Y]
    (P : Measure X) [IsProbabilityMeasure P]
    (Q : (X → Y) → Measure S) [∀ f, IsProbabilityMeasure (Q f)]
    (hatH : Kernel (S × X) Y) [IsMarkovKernel hatH]
    {G : Set (X → Y)} (hG : ∀ f ∈ G, Measurable f) :
    BddAbove ((fun f : X → Y ↦ learnerRisk P (Q f) hatH f) '' G) :=
  ⟨1, fun _ ⟨f, hf, hfeq⟩ ↦ hfeq ▸ learnerRisk_le_one P (Q f) hatH (hG f hf)⟩

/-- BddAbove helper for `classifierKernelRisk` over a family of measurable targets. -/
lemma bddAbove_classifierKernelRisk_image {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Finite Y]
    (P : Measure X) [IsProbabilityMeasure P]
    (κ : Kernel X Y) [IsMarkovKernel κ]
    {G : Set (X → Y)} (hG : ∀ f ∈ G, Measurable f) :
    BddAbove ((fun f : X → Y ↦ classifierKernelRisk P κ f) '' G) :=
  ⟨1, fun _ ⟨f, hf, hfeq⟩ ↦ hfeq ▸ classifierKernelRisk_le_one P κ (hG f hf)⟩

/-- Monotonicity of `minimaxSampleRisk` under target-family inclusion. -/
lemma minimaxSampleRisk_mono {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Finite Y] [Nonempty Y]
    (P : Measure X) [IsProbabilityMeasure P]
    (oneLaw : (X → Y) → Measure (X × Y)) [∀ f, IsProbabilityMeasure (oneLaw f)]
    {G₁ G₂ : Set (X → Y)} (hsub : G₁ ⊆ G₂) (hG₂ : ∀ f ∈ G₂, Measurable f) (m : ℕ) :
    minimaxSampleRisk P oneLaw G₁ m ≤ minimaxSampleRisk P oneLaw G₂ m := by
  refine le_minimaxSampleRisk P oneLaw G₂ m fun hatH hM ↦ ?_
  refine (minimaxSampleRisk_le_of_learner P oneLaw G₁ m hatH).trans ?_
  by_cases hne : G₁.Nonempty
  · refine csSup_le_csSup (bddAbove_learnerRisk_image P _ hatH hG₂) (hne.image _) ?_
    exact Set.image_mono hsub
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty]
    exact Real.sSup_nonneg fun _ ⟨f, _, hf⟩ ↦ hf ▸ learnerRisk_nonneg P _ hatH f

/-- **Sample-size invariance under target blindness**: when `oneLaw` is target-blind on a family
$\mathcal{G}$ of measurable targets, $R_m(\mathcal{G}) = V_{\mathrm{blind}}(\mathcal{G})$ for every
sample size $m \in \mathbb{N}$. -/
theorem minimaxSampleRisk_eq_blindMinimaxValue {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Finite Y] [Nonempty Y]
    (P : Measure X) [IsProbabilityMeasure P]
    (oneLaw : (X → Y) → Measure (X × Y)) [∀ f, IsProbabilityMeasure (oneLaw f)]
    {G : Set (X → Y)} (hG : ∀ f ∈ G, Measurable f)
    (hblind : IsTargetBlindOn oneLaw G) (m : ℕ) :
    minimaxSampleRisk P oneLaw G m = blindMinimaxValue P G := by
  by_cases hne : G.Nonempty
  · obtain ⟨f₀, hf₀⟩ := hne
    let Q₀ : Measure (Fin m → X × Y) := Measure.pi fun _ : Fin m ↦ oneLaw f₀
    have hQeq : ∀ f ∈ G, (Measure.pi fun _ : Fin m ↦ oneLaw f) = Q₀ := by
      intro f hf
      simp only [Q₀, (isTargetBlindOn_iff.mp hblind) f hf f₀ hf₀]
    refine le_antisymm ?_ ?_
    · refine le_blindMinimaxValue P G fun κ hκ ↦ ?_
      refine (minimaxSampleRisk_le_of_learner P oneLaw G m (dataFreeLearner κ)).trans ?_
      apply le_of_eq
      congr 1
      ext r
      simp only [mem_image]
      refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
      rw [learnerRisk_dataFreeLearner]
    · refine le_minimaxSampleRisk P oneLaw G m fun hatH hhatH ↦ ?_
      refine (blindMinimaxValue_le_of_classifier P G (sampleAveragedClassifier Q₀ hatH)).trans ?_
      apply le_of_eq
      congr 1
      ext r
      simp only [mem_image]
      refine exists_congr fun f ↦ and_congr_right fun hf ↦ ?_
      rw [classifierKernelRisk_sampleAveragedClassifier P Q₀ hatH (hG f hf), hQeq f hf]
  · have hemp : G = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    subst hemp
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    have h1 : minimaxSampleRisk P oneLaw ∅ m = 0 := by
      refine le_antisymm ?_ (le_minimaxSampleRisk P oneLaw ∅ m fun _ _ ↦ by simp)
      simpa using minimaxSampleRisk_le_of_learner P oneLaw ∅ m
        (Kernel.const ((Fin m → X × Y) × X) (Measure.dirac y₀))
    have h2 : blindMinimaxValue P (∅ : Set (X → Y)) = 0 := by
      refine le_antisymm ?_ (le_blindMinimaxValue P (∅ : Set (X → Y)) fun _ _ ↦ by simp)
      simpa using blindMinimaxValue_le_of_classifier P (∅ : Set (X → Y))
        (Kernel.const X (Measure.dirac y₀))
    rw [h1, h2]

end LearnerAndMinimax

end Papers.arxiv_2607_08961

end
