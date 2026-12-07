module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phillip Lee, Kevin Smith, "Privacy Leakage
   over Dependent Attributes in One-Sided Differential Privacy", arXiv:2112.09771 (v1),
   https://arxiv.org/abs/2112.09771. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2112_09771.Model

import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.ConditionalProbability

/-!
# Discrete Conditional Independence and Multi-Attribute OSDPRR Kernel Factorizations

Formalizes the discrete conditional independence framework and canonical Markov-kernel satisfaction
and conditional-independence properties for `osdprrPiMeasure`, `osdprrRepeatedMeasure`, and
`osdprrPiRepeatedMeasure` supporting `arXiv:2112.09771v1`
(`main.tex`, Lemma 1 `\label{lemma1}`,
Corollary 1 `\label{cor:composition}`, and Theorem 4 `\label{thm:collusion}`):

1. **Discrete conditional independence (`IsCondIndepGiven`)**:
   Fiberwise conditional independence of random variables given a discrete conditioning variable,
   together with its equivalence `isCondIndepGiven_iff_condIndepFun` with
   `ProbabilityTheory.CondIndepFun` on finite discrete spaces.
2. **Bayes conditional-independence symmetry & marginalization**:
   `condProb_sensitivity_eq_of_condProb_release_eq` and
   `condIndep_sensitivity_of_condIndep_release`.
3. **Canonical multi-attribute and repeated-query kernel properties**:
   - `isOSDPRRMechanismWeak_osdprrPiMeasure`, `isOSDPRRMechanism_osdprrPiMeasure`,
     `isCondIndepGiven_pair_osdprrPiMeasure`, `condIndep_osdprrPiMeasure`, and
     `isCondIndepGiven_release_osdprrPiMeasure`.
   - `isOSDPRRRepeated_osdprrRepeatedMeasure`, `isOSDPRRRepeated_osdprrPiRepeatedMeasure`, and
     `condIndep_osdprrPiRepeatedMeasure`.

## Main declarations

- `Papers.arxiv_2112_09771.IsCondIndepGiven`, `isCondIndepGiven_iff_condIndepFun`.
- `Papers.arxiv_2112_09771.condProb_sensitivity_eq_of_condProb_release_eq`,
  `condIndep_sensitivity_of_condIndep_release`.
- `Papers.arxiv_2112_09771.isOSDPRRMechanismWeak_osdprrPiMeasure`,
  `isOSDPRRMechanism_osdprrPiMeasure`, `condIndep_osdprrPiMeasure`,
  `isCondIndepGiven_release_osdprrPiMeasure`.
- `Papers.arxiv_2112_09771.isOSDPRRRepeated_osdprrRepeatedMeasure`,
  `isOSDPRRRepeated_osdprrPiRepeatedMeasure`, `condIndep_osdprrPiRepeatedMeasure`.

## Source correspondence

- `main.tex`:
  - Lemma 1 (`\label{lemma1}`, lines 44–60): `condProb_sensitivity_eq_of_condProb_release_eq`,
    `condIndep_sensitivity_of_condIndep_release`, `condIndep_osdprrPiMeasure`.
  - Multi-query mechanism satisfaction & $n$-query conditional independence
    (`\label{eq:composition}`, lines 29–35, 101–109):
    `isOSDPRRRepeated_osdprrRepeatedMeasure`, `isOSDPRRRepeated_osdprrPiRepeatedMeasure`,
    `condIndep_osdprrPiRepeatedMeasure`.
  - Colluding release conditional independence (`\label{eq:general}`, lines 159–165):
    `isCondIndepGiven_release_osdprrPiMeasure`.

## Formalization Notes

None in this module. All results rely strictly on standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal MeasureTheory

namespace Papers.arxiv_2112_09771

/-! ### Discrete conditional independence (`IsCondIndepGiven`) -/

section ConditionalIndependence

/-- Fiberwise conditional independence of `X : Ω → α` and `Y : Ω → β` given `Z : Ω → γ` under
`μ`: on every positive-measure fiber `Z ⁻¹' {z}`, the conditional measure `μ[|Z ⁻¹' {z}]`
factorizes across singletons `X ⁻¹' {x}` and `Y ⁻¹' {y}`. -/
def IsCondIndepGiven {Ω α β γ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : Prop :=
  ∀ (x : α) (y : β) (z : γ), μ (Z ⁻¹' {z}) ≠ 0 →
    μ[|Z ⁻¹' {z}] (X ⁻¹' {x} ∩ Y ⁻¹' {y}) =
      μ[|Z ⁻¹' {z}] (X ⁻¹' {x}) * μ[|Z ⁻¹' {z}] (Y ⁻¹' {y})

/-- Definitional unfolding of `IsCondIndepGiven`. -/
lemma isCondIndepGiven_def {Ω α β γ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    IsCondIndepGiven μ X Y Z =
      (∀ (x : α) (y : β) (z : γ), μ (Z ⁻¹' {z}) ≠ 0 →
        μ[|Z ⁻¹' {z}] (X ⁻¹' {x} ∩ Y ⁻¹' {y}) =
          μ[|Z ⁻¹' {z}] (X ⁻¹' {x}) * μ[|Z ⁻¹' {z}] (Y ⁻¹' {y})) := by
  rfl

/-- Characterization of `IsCondIndepGiven`. -/
@[grind =]
lemma isCondIndepGiven_iff {Ω α β γ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    IsCondIndepGiven μ X Y Z ↔
      ∀ (x : α) (y : β) (z : γ), μ (Z ⁻¹' {z}) ≠ 0 →
        μ[|Z ⁻¹' {z}] (X ⁻¹' {x} ∩ Y ⁻¹' {y}) =
          μ[|Z ⁻¹' {z}] (X ⁻¹' {x}) * μ[|Z ⁻¹' {z}] (Y ⁻¹' {y}) := by
  rfl

/-- Symmetry of `IsCondIndepGiven` in `X` and `Y`. -/
@[symm]
lemma IsCondIndepGiven.symm {Ω α β γ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} (h : IsCondIndepGiven μ X Y Z) :
    IsCondIndepGiven μ Y X Z := by
  intro y x z hz
  rw [Set.inter_comm, h x y z hz, mul_comm]

/-- Unconditional singleton factorization under `IsCondIndepGiven`. -/
lemma IsCondIndepGiven.apply {Ω α β γ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} (h : IsCondIndepGiven μ X Y Z)
    (x : α) (y : β) (z : γ) :
    μ[|Z ⁻¹' {z}] (X ⁻¹' {x} ∩ Y ⁻¹' {y}) =
      μ[|Z ⁻¹' {z}] (X ⁻¹' {x}) * μ[|Z ⁻¹' {z}] (Y ⁻¹' {y}) := by
  by_cases hz : μ (Z ⁻¹' {z}) = 0
  · simp [cond_eq_zero_of_meas_eq_zero hz]
  · exact h x y z hz

/-- Real-valued singleton factorization under `IsCondIndepGiven`. -/
lemma IsCondIndepGiven.real_eq {Ω α β γ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} (h : IsCondIndepGiven μ X Y Z)
    (x : α) (y : β) (z : γ) :
    (μ[|Z ⁻¹' {z}]).real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) =
      (μ[|Z ⁻¹' {z}]).real (X ⁻¹' {x}) * (μ[|Z ⁻¹' {z}]).real (Y ⁻¹' {y}) := by
  simp [Measure.real, h.apply x y z, ENNReal.toReal_mul]

/-- Under `IsCondIndepGiven μ X Y Z`, further conditioning on `Y = y` leaves the conditional
probability of `X = x` given `Z = z` unchanged whenever `μ (Z ⁻¹' {z} ∩ Y ⁻¹' {y}) ≠ 0`. -/
lemma IsCondIndepGiven.condProb_eq {Ω α β γ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (h : IsCondIndepGiven μ X Y Z) {x : α} {y : β} {z : γ}
    (hY : MeasurableSet (Y ⁻¹' {y})) (hZ : MeasurableSet (Z ⁻¹' {z}))
    (hZY : μ (Z ⁻¹' {z} ∩ Y ⁻¹' {y}) ≠ 0) :
    μ[|Z ⁻¹' {z} ∩ Y ⁻¹' {y}] (X ⁻¹' {x}) = μ[|Z ⁻¹' {z}] (X ⁻¹' {x}) := by
  have hcondY_pos : 0 < μ[|Z ⁻¹' {z}] (Y ⁻¹' {y}) := cond_pos_of_inter_ne_zero hZ hZY
  rw [← cond_cond_eq_cond_inter hZ hY μ, cond_apply hY, Set.inter_comm (Y ⁻¹' {y}),
    h.apply x y z, mul_comm (μ[|Z ⁻¹' {z}] (X ⁻¹' {x})), ← mul_assoc,
    ENNReal.inv_mul_cancel hcondY_pos.ne' (measure_ne_top _ _), one_mul]

/-- Real-valued version of `IsCondIndepGiven.condProb_eq`. -/
lemma IsCondIndepGiven.condProb_real_eq {Ω α β γ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (h : IsCondIndepGiven μ X Y Z) {x : α} {y : β} {z : γ}
    (hY : MeasurableSet (Y ⁻¹' {y})) (hZ : MeasurableSet (Z ⁻¹' {z}))
    (hZY : μ (Z ⁻¹' {z} ∩ Y ⁻¹' {y}) ≠ 0) :
    (μ[|Z ⁻¹' {z} ∩ Y ⁻¹' {y}]).real (X ⁻¹' {x}) = (μ[|Z ⁻¹' {z}]).real (X ⁻¹' {x}) := by
  simp [Measure.real, h.condProb_eq hY hZ hZY]

/-- Joint intersection factorization under `IsCondIndepGiven`. -/
lemma IsCondIndepGiven.measure_inter_eq {Ω α β γ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (h : IsCondIndepGiven μ X Y Z) (x : α) (y : β) {z : γ} (hZ : MeasurableSet (Z ⁻¹' {z})) :
    μ (Z ⁻¹' {z} ∩ (X ⁻¹' {x} ∩ Y ⁻¹' {y})) =
      μ (Z ⁻¹' {z} ∩ X ⁻¹' {x}) * μ[|Z ⁻¹' {z}] (Y ⁻¹' {y}) := by
  rw [← cond_mul_eq_inter hZ, h.apply x y z, mul_right_comm, cond_mul_eq_inter hZ]

/-- Real-valued joint intersection factorization under `IsCondIndepGiven`. -/
lemma IsCondIndepGiven.measureReal_inter_eq {Ω α β γ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (h : IsCondIndepGiven μ X Y Z) (x : α) (y : β) {z : γ} (hZ : MeasurableSet (Z ⁻¹' {z})) :
    μ.real (Z ⁻¹' {z} ∩ (X ⁻¹' {x} ∩ Y ⁻¹' {y})) =
      μ.real (Z ⁻¹' {z} ∩ X ⁻¹' {x}) * (μ[|Z ⁻¹' {z}]).real (Y ⁻¹' {y}) := by
  simp [Measure.real, h.measure_inter_eq x y hZ, ENNReal.toReal_mul]

/-- Post-composition in the second variable preserves `IsCondIndepGiven` when the codomain of `Y`
is a finite discrete measurable space. -/
lemma IsCondIndepGiven.comp_right {Ω α β β' γ : Type*} [MeasurableSpace Ω]
    [Finite β] [MeasurableSpace β] [DiscreteMeasurableSpace β]
    {μ : Measure Ω} {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (h : IsCondIndepGiven μ X Y Z) (hY : Measurable Y) (f : β → β') :
    IsCondIndepGiven μ X (f ∘ Y) Z := by
  classical
  cases nonempty_fintype β
  intro x y' z hz
  let ν : Measure Ω := μ[|Z ⁻¹' {z}]
  let S : Finset β := Finset.univ.filter fun y ↦ f y = y'
  have hpre : (f ∘ Y) ⁻¹' {y'} = ⋃ y ∈ S, Y ⁻¹' {y} := by ext ω; simp [S]
  have hdisj : (S : Set β).PairwiseDisjoint fun y ↦ Y ⁻¹' {y} :=
    fun _ _ _ _ hne ↦ Disjoint.preimage Y (Set.disjoint_singleton.mpr hne)
  have hmY : ∀ y ∈ S, MeasurableSet (Y ⁻¹' {y}) := fun _ _ ↦ hY MeasurableSet.of_discrete
  have hmU : MeasurableSet (⋃ y ∈ S, Y ⁻¹' {y}) :=
    MeasurableSet.biUnion (Finset.countable_toSet S) hmY
  have hrestrict : ν (X ⁻¹' {x} ∩ ⋃ y ∈ S, Y ⁻¹' {y}) = ∑ y ∈ S, ν (X ⁻¹' {x} ∩ Y ⁻¹' {y}) := by
    rw [Set.inter_comm, ← Measure.restrict_apply hmU, measure_biUnion_finset hdisj hmY]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [Measure.restrict_apply (hmY y hy), Set.inter_comm]
  rw [hpre, hrestrict, measure_biUnion_finset hdisj hmY, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ h x y z hz

private lemma condExp_indicator_comap_discrete {Ω γ : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [Finite γ] [mγ : MeasurableSpace γ] [DiscreteMeasurableSpace γ]
    {Z : Ω → γ} (hZ : Measurable Z) {A : Set Ω} (hA : MeasurableSet A) :
    μ⟦A | mγ.comap Z⟧ =ᵐ[μ] fun ω ↦ (μ[|Z ⁻¹' {Z ω}]).real A := by
  classical
  cases nonempty_fintype γ
  let g : Ω → ℝ := fun ω ↦ (μ[|Z ⁻¹' {Z ω}]).real A
  have hg_comap : Measurable[mγ.comap Z] g :=
    fun u _ ↦ ⟨(fun z ↦ (μ[|Z ⁻¹' {z}]).real A) ⁻¹' u, MeasurableSet.of_discrete, rfl⟩
  have hg_meas : Measurable g := hg_comap.mono hZ.comap_le le_rfl
  have hg_bdd : ∀ ω, ‖g ω‖ ≤ 1 := fun ω ↦ by
    rw [Real.norm_of_nonneg measureReal_nonneg]
    refine (measureReal_mono (Set.subset_univ A)).trans ?_
    rcases eq_zero_or_isProbabilityMeasure (μ[|Z ⁻¹' {Z ω}]) with h0 | _ <;>
      simp [Measure.real, *]
  have hg_int : Integrable g μ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hg_bdd)
  have hf_int : Integrable (A.indicator fun _ : Ω ↦ (1 : ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hA
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hZ.comap_le hf_int
    (fun _ _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_)
    hg_comap.stronglyMeasurable.aestronglyMeasurable
  rcases hs with ⟨T, _, rfl⟩
  have hT : Z ⁻¹' T = ⋃ z ∈ T.toFinset, Z ⁻¹' {z} := by ext ω; simp
  have hdisj : (T.toFinset : Set γ).PairwiseDisjoint fun z ↦ Z ⁻¹' {z} :=
    fun _ _ _ _ hne ↦ Disjoint.preimage Z (Set.disjoint_singleton.mpr hne)
  have hmZ : ∀ z ∈ T.toFinset, MeasurableSet (Z ⁻¹' {z}) :=
    fun _ _ ↦ hZ MeasurableSet.of_discrete
  rw [hT, integral_biUnion_finset T.toFinset hmZ hdisj (fun _ _ ↦ hg_int.integrableOn),
    integral_biUnion_finset T.toFinset hmZ hdisj (fun _ _ ↦ hf_int.integrableOn)]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hmZz : MeasurableSet (Z ⁻¹' {z}) := hmZ z hz
  have hcongr : Set.EqOn g (fun _ ↦ (μ[|Z ⁻¹' {z}]).real A) (Z ⁻¹' {z}) := fun ω hω ↦ by
    have hzω : Z ω = z := hω
    simp only [g, hzω]
  have hmul := congrArg ENNReal.toReal (cond_mul_eq_inter hmZz A μ)
  rw [ENNReal.toReal_mul] at hmul
  rw [setIntegral_congr_fun hmZz hcongr, setIntegral_const, smul_eq_mul, mul_comm,
    integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  simp only [Measure.real, Measure.restrict_apply hA, Set.inter_comm] at hmul ⊢
  exact hmul

/-- Equivalence between `IsCondIndepGiven μ X Y Z` and Mathlib's `ProbabilityTheory.CondIndepFun`
(`X ⟂ᵢ[Z, hZ; μ] Y`) on finite discrete measurable spaces. -/
theorem isCondIndepGiven_iff_condIndepFun {Ω α β γ : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Finite α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Finite β] [MeasurableSpace β] [DiscreteMeasurableSpace β]
    [Finite γ] [MeasurableSpace γ] [DiscreteMeasurableSpace γ]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    IsCondIndepGiven μ X Y Z ↔ (X ⟂ᵢ[Z, hZ; μ] Y) := by
  classical
  cases nonempty_fintype α; cases nonempty_fintype β; cases nonempty_fintype γ
  rw [condIndepFun_iff (MeasurableSpace.comap Z inferInstance) hZ.comap_le X Y hX hY μ]
  constructor
  · intro h t1 t2 ht1 ht2
    rcases ht1 with ⟨S1, _, rfl⟩
    rcases ht2 with ⟨S2, _, rfl⟩
    have hm1 : MeasurableSet (X ⁻¹' S1) := hX MeasurableSet.of_discrete
    have hm2 : MeasurableSet (Y ⁻¹' S2) := hY MeasurableSet.of_discrete
    filter_upwards [condExp_indicator_comap_discrete (μ := μ) hZ (hm1.inter hm2),
      condExp_indicator_comap_discrete (μ := μ) hZ hm1,
      condExp_indicator_comap_discrete (μ := μ) hZ hm2] with ω h12 h1 h2
    rw [h12, Pi.mul_apply, h1, h2]
    let z := Z ω
    let ν := μ[|Z ⁻¹' {z}]
    have hS1 : X ⁻¹' S1 = ⋃ x ∈ S1.toFinset, X ⁻¹' {x} := by ext; simp
    have hS2 : Y ⁻¹' S2 = ⋃ y ∈ S2.toFinset, Y ⁻¹' {y} := by ext; simp
    have hd1 : (S1.toFinset : Set α).PairwiseDisjoint fun x ↦ X ⁻¹' {x} :=
      fun _ _ _ _ hne ↦ Disjoint.preimage X (Set.disjoint_singleton.mpr hne)
    have hd2 : (S2.toFinset : Set β).PairwiseDisjoint fun y ↦ Y ⁻¹' {y} :=
      fun _ _ _ _ hne ↦ Disjoint.preimage Y (Set.disjoint_singleton.mpr hne)
    have hmX : ∀ x ∈ S1.toFinset, MeasurableSet (X ⁻¹' {x}) :=
      fun _ _ ↦ hX MeasurableSet.of_discrete
    have hmY : ∀ y ∈ S2.toFinset, MeasurableSet (Y ⁻¹' {y}) :=
      fun _ _ ↦ hY MeasurableSet.of_discrete
    have hr1 : ν.real (X ⁻¹' S1) = ∑ x ∈ S1.toFinset, ν.real (X ⁻¹' {x}) := by
      rw [hS1, measureReal_biUnion_finset hd1 hmX]
    have hr2 : ν.real (Y ⁻¹' S2) = ∑ y ∈ S2.toFinset, ν.real (Y ⁻¹' {y}) := by
      rw [hS2, measureReal_biUnion_finset hd2 hmY]
    have hr12 : ν.real (X ⁻¹' S1 ∩ Y ⁻¹' S2) =
        ∑ x ∈ S1.toFinset, ∑ y ∈ S2.toFinset, ν.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) := by
      have hd1' : (S1.toFinset : Set α).PairwiseDisjoint fun x ↦ X ⁻¹' {x} ∩ Y ⁻¹' S2 :=
        fun _ hx₁ _ hx₂ hne ↦ (hd1 hx₁ hx₂ hne).mono Set.inter_subset_left Set.inter_subset_left
      rw [show X ⁻¹' S1 ∩ Y ⁻¹' S2 = ⋃ x ∈ S1.toFinset, (X ⁻¹' {x} ∩ Y ⁻¹' S2) by
        rw [hS1, Set.iUnion₂_inter],
        measureReal_biUnion_finset hd1' (fun x hx ↦ (hmX x hx).inter hm2)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hd2' : (S2.toFinset : Set β).PairwiseDisjoint fun y ↦ X ⁻¹' {x} ∩ Y ⁻¹' {y} :=
        fun _ hy₁ _ hy₂ hne ↦ (hd2 hy₁ hy₂ hne).mono Set.inter_subset_right Set.inter_subset_right
      rw [show X ⁻¹' {x} ∩ Y ⁻¹' S2 = ⋃ y ∈ S2.toFinset, (X ⁻¹' {x} ∩ Y ⁻¹' {y}) by
        rw [hS2, Set.inter_iUnion₂],
        measureReal_biUnion_finset hd2'
          (fun y hy ↦ (hX MeasurableSet.of_discrete).inter (hmY y hy))]
    change ν.real (X ⁻¹' S1 ∩ Y ⁻¹' S2) = ν.real (X ⁻¹' S1) * ν.real (Y ⁻¹' S2)
    rw [hr12, hr1, hr2, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ h.real_eq x y z
  · intro h x y z hz
    have ht1 : MeasurableSet[MeasurableSpace.comap X inferInstance] (X ⁻¹' {x}) :=
      ⟨{x}, MeasurableSet.of_discrete, rfl⟩
    have ht2 : MeasurableSet[MeasurableSpace.comap Y inferInstance] (Y ⁻¹' {y}) :=
      ⟨{y}, MeasurableSet.of_discrete, rfl⟩
    have hm1 : MeasurableSet (X ⁻¹' {x}) := hX MeasurableSet.of_discrete
    have hm2 : MeasurableSet (Y ⁻¹' {y}) := hY MeasurableSet.of_discrete
    have hae' : ∀ᵐ ω ∂μ, (μ[|Z ⁻¹' {Z ω}]).real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) =
        (μ[|Z ⁻¹' {Z ω}]).real (X ⁻¹' {x}) * (μ[|Z ⁻¹' {Z ω}]).real (Y ⁻¹' {y}) := by
      filter_upwards [h (X ⁻¹' {x}) (Y ⁻¹' {y}) ht1 ht2,
        condExp_indicator_comap_discrete (μ := μ) hZ (hm1.inter hm2),
        condExp_indicator_comap_discrete (μ := μ) hZ hm1,
        condExp_indicator_comap_discrete (μ := μ) hZ hm2] with ω hω h12 h1 h2
      rw [← h12, hω, Pi.mul_apply, h1, h2]
    have hex : ∃ ω ∈ Z ⁻¹' {z}, (μ[|Z ⁻¹' {Z ω}]).real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) =
        (μ[|Z ⁻¹' {Z ω}]).real (X ⁻¹' {x}) * (μ[|Z ⁻¹' {Z ω}]).real (Y ⁻¹' {y}) := by
      by_contra hnone
      push Not at hnone
      exact hz (measure_mono_null (fun ω hω ↦ hnone ω hω) (ae_iff.mp hae'))
    rcases hex with ⟨ω, hω, hreal⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hω
    rw [hω] at hreal
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μ[|Z ⁻¹' {z}]) (X ⁻¹' {x} ∩ Y ⁻¹' {y})),
      ← Measure.real, hreal, ENNReal.ofReal_mul measureReal_nonneg, Measure.real, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-! ### Bayes symmetry and marginalization -/

/-- Bayes-rule conditional-probability symmetry: if conditioning further on `Xⱼ = xⱼ` does not
alter the conditional probability of `Mᵢ = mᵢ` given `Xᵢ = xᵢ`, then conditioning further on
`Mᵢ = mᵢ` does not alter the conditional probability of `Xⱼ = xⱼ` given `Xᵢ = xᵢ`. -/
lemma condProb_sensitivity_eq_of_condProb_release_eq {Ω α β γ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Xᵢ : Ω → α} {Xⱼ : Ω → β} {Mᵢ : Ω → γ}
    {xᵢ : α} {xⱼ : β} {mᵢ : γ}
    (hXᵢ : MeasurableSet (Xᵢ ⁻¹' {xᵢ})) (hXⱼ : MeasurableSet (Xⱼ ⁻¹' {xⱼ}))
    (hMᵢ : MeasurableSet (Mᵢ ⁻¹' {mᵢ})) (hXM : μ (Xᵢ ⁻¹' {xᵢ} ∩ Mᵢ ⁻¹' {mᵢ}) ≠ 0)
    (hrel : μ[|Xᵢ ⁻¹' {xᵢ} ∩ Xⱼ ⁻¹' {xⱼ}] (Mᵢ ⁻¹' {mᵢ}) = μ[|Xᵢ ⁻¹' {xᵢ}] (Mᵢ ⁻¹' {mᵢ})) :
    μ[|Xᵢ ⁻¹' {xᵢ} ∩ Mᵢ ⁻¹' {mᵢ}] (Xⱼ ⁻¹' {xⱼ}) = μ[|Xᵢ ⁻¹' {xᵢ}] (Xⱼ ⁻¹' {xⱼ}) := by
  by_cases hXX : μ (Xᵢ ⁻¹' {xᵢ} ∩ Xⱼ ⁻¹' {xⱼ}) = 0
  · have h3 : μ (Xᵢ ⁻¹' {xᵢ} ∩ Mᵢ ⁻¹' {mᵢ} ∩ Xⱼ ⁻¹' {xⱼ}) = 0 :=
      measure_mono_null (t := Xᵢ ⁻¹' {xᵢ} ∩ Xⱼ ⁻¹' {xⱼ})
        (fun _ hω ↦ ⟨hω.1.1, hω.2⟩) hXX
    rw [cond_apply (hXᵢ.inter hMᵢ), h3, mul_zero, cond_apply hXᵢ, hXX, mul_zero]
  · have hcondM_pos : 0 < μ[|Xᵢ ⁻¹' {xᵢ}] (Mᵢ ⁻¹' {mᵢ}) := cond_pos_of_inter_ne_zero hXᵢ hXM
    rw [← cond_cond_eq_cond_inter hXᵢ hMᵢ μ,
      cond_eq_inv_mul_cond_mul hMᵢ hXⱼ (μ[|Xᵢ ⁻¹' {xᵢ}]),
      cond_cond_eq_cond_inter hXᵢ hXⱼ μ, hrel,
      ENNReal.inv_mul_cancel hcondM_pos.ne' (measure_ne_top _ _), one_mul]

/-- Marginalization of conditional independence: if the joint sensitivity pair
`(Xᵢ, Xⱼ)` is conditionally independent of `Mᵢ` given `Xᵢ`, then `Xⱼ` is conditionally independent
of `Mᵢ` given `Xᵢ`. -/
theorem condIndep_sensitivity_of_condIndep_release {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure Ω} {Xᵢ : Ω → α} {Xⱼ : Ω → β} {Mᵢ : Ω → γ}
    (hXᵢ : Measurable Xᵢ) (h : IsCondIndepGiven μ (fun ω ↦ (Xᵢ ω, Xⱼ ω)) Mᵢ Xᵢ) :
    IsCondIndepGiven μ Xⱼ Mᵢ Xᵢ := by
  intro xⱼ mᵢ xᵢ hxᵢ
  have hmXᵢ : MeasurableSet (Xᵢ ⁻¹' {xᵢ}) := hXᵢ (measurableSet_singleton xᵢ)
  have heq1 : Xᵢ ⁻¹' {xᵢ} ∩ (Xⱼ ⁻¹' {xⱼ} ∩ Mᵢ ⁻¹' {mᵢ}) =
      Xᵢ ⁻¹' {xᵢ} ∩ ((fun ω ↦ (Xᵢ ω, Xⱼ ω)) ⁻¹' {(xᵢ, xⱼ)} ∩ Mᵢ ⁻¹' {mᵢ}) := by
    ext ω; simp; tauto
  have heq2 : Xᵢ ⁻¹' {xᵢ} ∩ Xⱼ ⁻¹' {xⱼ} =
      Xᵢ ⁻¹' {xᵢ} ∩ (fun ω ↦ (Xᵢ ω, Xⱼ ω)) ⁻¹' {(xᵢ, xⱼ)} := by ext ω; simp
  rw [← cond_inter_self hmXᵢ, heq1, cond_inter_self hmXᵢ, h (xᵢ, xⱼ) mᵢ xᵢ hxᵢ,
    ← cond_inter_self hmXᵢ ((fun ω ↦ (Xᵢ ω, Xⱼ ω)) ⁻¹' {(xᵢ, xⱼ)}), ← heq2,
    cond_inter_self hmXᵢ]

/-! ### Canonical `osdprrPiMeasure`, `osdprrRepeatedMeasure`, and `osdprrPiRepeatedMeasure` APIs -/

private noncomputable def osdprrBinaryMass (ε : ℝ) (x m : Fin 2) : ℝ≥0∞ :=
  if x = 0 then (if m = 0 then 1 else 0)
  else (if m = 0 then ENNReal.ofReal (Real.exp (-ε)) else 1 - ENNReal.ofReal (Real.exp (-ε)))

private lemma osdprrKernel_releaseIndicator_preimage {R : Type*} [MeasurableSpace R]
    (P : R → Fin 2) (hP : Measurable P) {ε : ℝ} (hε : 0 ≤ ε) (r : R) (m : Fin 2) :
    (osdprrKernel P hP ε r) (releaseIndicator ⁻¹' {m}) = osdprrBinaryMass ε (P r) m := by
  rw [osdprrKernel_apply]
  have hm : m = 0 ∨ m = 1 := by omega
  have hr : P r = 0 ∨ P r = 1 := by omega
  rcases hm with rfl | rfl
  · rw [show (releaseIndicator ⁻¹' {0} : Set (Suppressed R)) = {suppressed} by ext o; simp,
      (osdprrPMF P ε r).toMeasure_apply_singleton suppressed (measurableSet_singleton_suppressed R)]
    rcases hr with hr0 | hr1 <;>
      simp [osdprrBinaryMass, *, osdprrPMF_apply_suppressed_of_one hε]
  · have hset : (releaseIndicator ⁻¹' {1} : Set (Suppressed R)) = ({suppressed})ᶜ := by
      ext o
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff,
        ← releaseIndicator_eq_zero_iff]
      omega
    rw [hset, prob_compl_eq_one_sub (measurableSet_singleton_suppressed R),
      (osdprrPMF P ε r).toMeasure_apply_singleton suppressed (measurableSet_singleton_suppressed R)]
    rcases hr with hr0 | hr1 <;>
      simp [osdprrBinaryMass, *, osdprrPMF_apply_suppressed_of_one hε]

private lemma osdprrPiKernel_releaseIndicator_preimage {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k))
    {ε : ι → ℝ} {i : ι} (hε : 0 ≤ ε i) (r : ∀ k, R k) (m : Fin 2) :
    (osdprrPiKernel P hP ε r) ((fun y : ∀ k, Suppressed (R k) ↦ releaseIndicator (y i)) ⁻¹' {m}) =
      osdprrBinaryMass (ε i) (P i (r i)) m := by
  rw [osdprrPiKernel_apply]
  exact ((measurePreserving_eval (μ := fun k ↦ osdprrKernel (P k) (hP k) (ε k) (r k)) i)
    |>.measure_preimage (measurable_releaseIndicator (measurableSet_singleton m)).nullMeasurableSet)
    |>.trans (osdprrKernel_releaseIndicator_preimage (P i) (hP i) hε (r i) m)

private lemma osdprrPiKernel_releaseIndicator_inter {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k))
    (ε : ι → ℝ) {i j : ι} (hij : i ≠ j) (r : ∀ k, R k) (mⱼ mᵢ : Fin 2) :
    (osdprrPiKernel P hP ε r)
        (((fun y : ∀ k, Suppressed (R k) ↦ releaseIndicator (y j)) ⁻¹' {mⱼ}) ∩
          ((fun y : ∀ k, Suppressed (R k) ↦ releaseIndicator (y i)) ⁻¹' {mᵢ})) =
      (osdprrKernel (P j) (hP j) (ε j) (r j)) (releaseIndicator ⁻¹' {mⱼ}) *
        (osdprrKernel (P i) (hP i) (ε i) (r i)) (releaseIndicator ⁻¹' {mᵢ}) := by
  classical
  rw [osdprrPiKernel_apply]
  let f : ∀ k, Set (Suppressed (R k)) := fun k ↦
    if k = j then releaseIndicator ⁻¹' {mⱼ}
    else if k = i then releaseIndicator ⁻¹' {mᵢ} else Set.univ
  have heq : (((fun y : ∀ k, Suppressed (R k) ↦ releaseIndicator (y j)) ⁻¹' {mⱼ}) ∩
      ((fun y : ∀ k, Suppressed (R k) ↦ releaseIndicator (y i)) ⁻¹' {mᵢ})) =
      (({j, i} : Finset ι) : Set ι).pi f := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_insert,
      Finset.coe_singleton, Set.mem_pi]
    refine ⟨fun ⟨hj, hi⟩ k hk ↦ ?_, fun h ↦ ?_⟩
    · rcases hk with rfl | hk
      · simp [f, hj]
      · rw [Set.mem_singleton_iff] at hk; subst hk; simp [f, hij, hi]
    · have hj := h j (by simp); have hi := h i (by simp)
      simp only [f, ↓reduceIte, hij] at hj hi; exact ⟨hj, hi⟩
  rw [heq, Measure.pi_pi_finset, Finset.prod_pair hij.symm]
  simp [f, hij]

/-- First-coordinate marginal identity for `osdprrPiMeasure`. -/
lemma osdprrPiMeasure_fst_preimage {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k)) [SFinite μ]
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) (ε : ι → ℝ)
    {s : Set (∀ k, R k)} (hs : MeasurableSet s) :
    osdprrPiMeasure μ P hP ε (Prod.fst ⁻¹' s) = μ s := by
  rw [osdprrPiMeasure_def, show (Prod.fst ⁻¹' s :
      Set ((∀ k, R k) × (∀ k, Suppressed (R k)))) = s ×ˢ Set.univ by ext ⟨r, y⟩; simp,
    Measure.compProd_apply_prod hs MeasurableSet.univ]
  simp [measure_univ]

/-- Attribute-sensitivity marginal identity for `osdprrPiMeasure`. -/
lemma osdprrPiMeasure_sens_preimage {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k)) [SFinite μ]
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) (ε : ι → ℝ) (j : ι) (b : Fin 2) :
    osdprrPiMeasure μ P hP ε ((fun ω ↦ P j (ω.1 j)) ⁻¹' {b}) =
      μ ((fun r ↦ P j (r j)) ⁻¹' {b}) :=
  osdprrPiMeasure_fst_preimage μ P hP ε
    (((hP j).comp (measurable_pi_apply j)) (measurableSet_singleton b))

private lemma osdprrPiMeasure_prod_of_subset_sens {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k)) [SFinite μ]
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) {ε : ι → ℝ} {i : ι}
    (hε : 0 ≤ ε i) {E : Set (∀ k, R k)} (hE : MeasurableSet E) {z : Fin 2}
    (hsub : ∀ r ∈ E, P i (r i) = z) (m : Fin 2) :
    osdprrPiMeasure μ P hP ε
        (E ×ˢ ((fun y : ∀ k, Suppressed (R k) ↦ releaseIndicator (y i)) ⁻¹' {m})) =
      osdprrBinaryMass (ε i) z m * μ E := by
  have hmM : MeasurableSet ((fun y : ∀ k, Suppressed (R k) ↦ releaseIndicator (y i)) ⁻¹' {m}) :=
    (measurable_releaseIndicator.comp (measurable_pi_apply i)) (measurableSet_singleton m)
  rw [osdprrPiMeasure_def, Measure.compProd_apply_prod hE hmM]
  have hcongr : ∀ r ∈ E,
      (osdprrPiKernel P hP ε r) ((fun y ↦ releaseIndicator (y i)) ⁻¹' {m}) =
        osdprrBinaryMass (ε i) z m :=
    fun r hr ↦ (osdprrPiKernel_releaseIndicator_preimage P hP hε r m).trans (by rw [hsub r hr])
  rw [setLIntegral_congr_fun hE hcongr, lintegral_const, Measure.restrict_apply_univ]

/-- Under `osdprrPiMeasure μ P hP ε` with `0 ≤ ε i`, attribute `i`'s sensitivity indicator and
release indicator satisfy `IsOSDPRRMechanismWeak` with parameter `ε i`. -/
theorem isOSDPRRMechanismWeak_osdprrPiMeasure {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k)) [SFinite μ]
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) {ε : ι → ℝ} {i : ι} (hε : 0 ≤ ε i) :
    IsOSDPRRMechanismWeak (osdprrPiMeasure μ P hP ε)
      (fun ω ↦ P i (ω.1 i)) (fun ω ↦ releaseIndicator (ω.2 i)) (ε i) := by
  rw [isOSDPRRMechanismWeak_def]
  refine ⟨hε, (hP i).comp ((measurable_pi_apply i).comp measurable_fst),
    measurable_releaseIndicator.comp ((measurable_pi_apply i).comp measurable_snd), ?_, ?_⟩
  · have hE0 : MeasurableSet ((fun r : ∀ k, R k ↦ P i (r i)) ⁻¹' {0}) :=
      ((hP i).comp (measurable_pi_apply i)) (measurableSet_singleton 0)
    have hprod := osdprrPiMeasure_prod_of_subset_sens μ P hP hε hE0 (fun _ hr ↦ hr) 0
    simp only [osdprrBinaryMass, ↓reduceIte, one_mul] at hprod
    exact hprod.trans (osdprrPiMeasure_sens_preimage μ P hP ε i 0).symm
  · have hE1 : MeasurableSet ((fun r : ∀ k, R k ↦ P i (r i)) ⁻¹' {1}) :=
      ((hP i).comp (measurable_pi_apply i)) (measurableSet_singleton 1)
    have hprod := osdprrPiMeasure_prod_of_subset_sens μ P hP hε hE1 (fun _ hr ↦ hr) 0
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [osdprrBinaryMass, h10, ↓reduceIte] at hprod
    exact hprod.trans <| congrArg (ENNReal.ofReal (Real.exp (-ε i)) * ·)
      (osdprrPiMeasure_sens_preimage μ P hP ε i 1).symm

/-- Under `osdprrPiMeasure μ P hP ε` with `0 < ε i`, attribute `i`'s sensitivity indicator and
release indicator satisfy `IsOSDPRRMechanism` with parameter `ε i`. -/
theorem isOSDPRRMechanism_osdprrPiMeasure {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k)) [SFinite μ]
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) {ε : ι → ℝ} {i : ι} (hε : 0 < ε i) :
    IsOSDPRRMechanism (osdprrPiMeasure μ P hP ε)
      (fun ω ↦ P i (ω.1 i)) (fun ω ↦ releaseIndicator (ω.2 i)) (ε i) := by
  have hw := isOSDPRRMechanismWeak_osdprrPiMeasure μ P hP hε.le
  rw [isOSDPRRMechanism_def]
  exact ⟨hε, hw.measurable_X, hw.measurable_M, hw.measure_zero_zero, hw.measure_one_zero⟩

/-- Under `osdprrPiMeasure μ P hP ε` with `0 ≤ ε i`, the sensitivity pair `(X_i, X_j)` and the
release indicator `M_i` are conditionally independent given `X_i`. -/
theorem isCondIndepGiven_pair_osdprrPiMeasure {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k)) [IsProbabilityMeasure μ]
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) {ε : ι → ℝ} {i : ι}
    (j : ι) (hε : 0 ≤ ε i) :
    IsCondIndepGiven (osdprrPiMeasure μ P hP ε)
      (fun ω ↦ (P i (ω.1 i), P j (ω.1 j)))
      (fun ω ↦ releaseIndicator (ω.2 i))
      (fun ω ↦ P i (ω.1 i)) := by
  intro ⟨x₁, x₂⟩ m z hz
  let Ez : Set (∀ k, R k) := (fun r ↦ P i (r i)) ⁻¹' {z}
  have hEz : MeasurableSet Ez := ((hP i).comp (measurable_pi_apply i)) (measurableSet_singleton z)
  have hZ : MeasurableSet ((fun ω : (∀ k, R k) × (∀ k, Suppressed (R k)) ↦ P i (ω.1 i)) ⁻¹' {z}) :=
    measurable_fst hEz
  have hνZ : osdprrPiMeasure μ P hP ε ((fun ω ↦ P i (ω.1 i)) ⁻¹' {z}) = μ Ez :=
    osdprrPiMeasure_fst_preimage μ P hP ε hEz
  have hμEz : μ Ez ≠ 0 := by rwa [← hνZ]
  have hcondM : (osdprrPiMeasure μ P hP ε)[|(fun ω ↦ P i (ω.1 i)) ⁻¹' {z}]
      ((fun ω ↦ releaseIndicator (ω.2 i)) ⁻¹' {m}) = osdprrBinaryMass (ε i) z m := by
    rw [cond_apply hZ, hνZ,
      show ((fun ω : (∀ k, R k) × (∀ k, Suppressed (R k)) ↦ P i (ω.1 i)) ⁻¹' {z}) ∩
          ((fun ω ↦ releaseIndicator (ω.2 i)) ⁻¹' {m}) =
        Ez ×ˢ ((fun y ↦ releaseIndicator (y i)) ⁻¹' {m}) from rfl,
      osdprrPiMeasure_prod_of_subset_sens μ P hP hε hEz (fun _ hr ↦ hr) m,
      mul_comm (osdprrBinaryMass _ _ _), ← mul_assoc,
      ENNReal.inv_mul_cancel hμEz (measure_ne_top μ Ez), one_mul]
  let Exz : Set (∀ k, R k) := Ez ∩ (fun r ↦ (P i (r i), P j (r j))) ⁻¹' {(x₁, x₂)}
  have hExz : MeasurableSet Exz :=
    hEz.inter ((((hP i).comp (measurable_pi_apply i)).prodMk
      ((hP j).comp (measurable_pi_apply j))) (measurableSet_singleton (x₁, x₂)))
  have hinter3 : ((fun ω : (∀ k, R k) × (∀ k, Suppressed (R k)) ↦ P i (ω.1 i)) ⁻¹' {z}) ∩
      (((fun ω ↦ (P i (ω.1 i), P j (ω.1 j))) ⁻¹' {(x₁, x₂)}) ∩
        ((fun ω ↦ releaseIndicator (ω.2 i)) ⁻¹' {m})) =
      Exz ×ˢ ((fun y ↦ releaseIndicator (y i)) ⁻¹' {m}) := by
    ext ⟨r, y⟩; simp [Exz, Ez]; tauto
  rw [cond_apply hZ, hinter3,
    osdprrPiMeasure_prod_of_subset_sens μ P hP hε hExz (fun _ hr ↦ hr.1) m,
    cond_apply hZ, show ((fun ω : (∀ k, R k) × (∀ k, Suppressed (R k)) ↦ P i (ω.1 i)) ⁻¹' {z}) ∩
      ((fun ω ↦ (P i (ω.1 i), P j (ω.1 j))) ⁻¹' {(x₁, x₂)}) = Prod.fst ⁻¹' Exz from rfl,
    osdprrPiMeasure_fst_preimage μ P hP ε hExz, hcondM, hνZ]
  ring

/-- Concrete instantiation of Lemma 1 on `osdprrPiMeasure μ P hP ε`: for
`0 ≤ ε i`, attribute `j`'s sensitivity `X_j` and attribute `i`'s release `M_i` are conditionally
independent given `X_i`. -/
theorem condIndep_osdprrPiMeasure {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k)) [IsProbabilityMeasure μ]
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) {ε : ι → ℝ} {i : ι}
    (j : ι) (hε : 0 ≤ ε i) :
    IsCondIndepGiven (osdprrPiMeasure μ P hP ε)
      (fun ω ↦ P j (ω.1 j)) (fun ω ↦ releaseIndicator (ω.2 i)) (fun ω ↦ P i (ω.1 i)) :=
  condIndep_sensitivity_of_condIndep_release
    ((hP i).comp ((measurable_pi_apply i).comp measurable_fst))
    (isCondIndepGiven_pair_osdprrPiMeasure μ P hP j hε)

/-- For distinct attributes `i ≠ j` and `0 ≤ ε j`, under `osdprrPiMeasure μ P hP ε`, the release
indicators `M_j` and `M_i` are conditionally independent given `X_j`. -/
theorem isCondIndepGiven_release_osdprrPiMeasure {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k)) [IsProbabilityMeasure μ]
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) {ε : ι → ℝ} {i j : ι}
    (hij : i ≠ j) (hεj : 0 ≤ ε j) :
    IsCondIndepGiven (osdprrPiMeasure μ P hP ε)
      (fun ω ↦ releaseIndicator (ω.2 j))
      (fun ω ↦ releaseIndicator (ω.2 i))
      (fun ω ↦ P j (ω.1 j)) := by
  intro mⱼ mᵢ z hz
  let Ej : Set (∀ k, R k) := (fun r ↦ P j (r j)) ⁻¹' {z}
  have hEj : MeasurableSet Ej := ((hP j).comp (measurable_pi_apply j)) (measurableSet_singleton z)
  have hZ : MeasurableSet ((fun ω : (∀ k, R k) × (∀ k, Suppressed (R k)) ↦ P j (ω.1 j)) ⁻¹' {z}) :=
    measurable_fst hEj
  have hνZ : osdprrPiMeasure μ P hP ε ((fun ω ↦ P j (ω.1 j)) ⁻¹' {z}) = μ Ej :=
    osdprrPiMeasure_fst_preimage μ P hP ε hEj
  have hμEj : μ Ej ≠ 0 := by rwa [← hνZ]
  have hmMj : MeasurableSet ((fun y : ∀ k, Suppressed (R k) ↦ releaseIndicator (y j)) ⁻¹' {mⱼ}) :=
    (measurable_releaseIndicator.comp (measurable_pi_apply j)) (measurableSet_singleton mⱼ)
  have hmMi : MeasurableSet ((fun y : ∀ k, Suppressed (R k) ↦ releaseIndicator (y i)) ⁻¹' {mᵢ}) :=
    (measurable_releaseIndicator.comp (measurable_pi_apply i)) (measurableSet_singleton mᵢ)
  have hcondMj : (osdprrPiMeasure μ P hP ε)[|(fun ω ↦ P j (ω.1 j)) ⁻¹' {z}]
      ((fun ω ↦ releaseIndicator (ω.2 j)) ⁻¹' {mⱼ}) = osdprrBinaryMass (ε j) z mⱼ := by
    rw [cond_apply hZ, hνZ,
      show ((fun ω : (∀ k, R k) × (∀ k, Suppressed (R k)) ↦ P j (ω.1 j)) ⁻¹' {z}) ∩
          ((fun ω ↦ releaseIndicator (ω.2 j)) ⁻¹' {mⱼ}) =
        Ej ×ˢ ((fun y ↦ releaseIndicator (y j)) ⁻¹' {mⱼ}) from rfl,
      osdprrPiMeasure_prod_of_subset_sens μ P hP hεj hEj (fun _ hr ↦ hr) mⱼ,
      mul_comm (osdprrBinaryMass _ _ _), ← mul_assoc,
      ENNReal.inv_mul_cancel hμEj (measure_ne_top μ Ej), one_mul]
  have hjoint : osdprrPiMeasure μ P hP ε
      (Ej ×ˢ (((fun y ↦ releaseIndicator (y j)) ⁻¹' {mⱼ}) ∩
        ((fun y ↦ releaseIndicator (y i)) ⁻¹' {mᵢ}))) =
      osdprrBinaryMass (ε j) z mⱼ *
        osdprrPiMeasure μ P hP ε (Ej ×ˢ ((fun y ↦ releaseIndicator (y i)) ⁻¹' {mᵢ})) := by
    rw [osdprrPiMeasure_def, Measure.compProd_apply_prod hEj (hmMj.inter hmMi),
      Measure.compProd_apply_prod hEj hmMi]
    have hcongr : ∀ r ∈ Ej,
        (osdprrPiKernel P hP ε r) (((fun y ↦ releaseIndicator (y j)) ⁻¹' {mⱼ}) ∩
          ((fun y ↦ releaseIndicator (y i)) ⁻¹' {mᵢ})) =
        osdprrBinaryMass (ε j) z mⱼ *
          (osdprrPiKernel P hP ε r) ((fun y ↦ releaseIndicator (y i)) ⁻¹' {mᵢ}) := fun r hr ↦ by
      have hrj : P j (r j) = z := hr
      have heval : (osdprrPiKernel P hP ε r) ((fun y ↦ releaseIndicator (y i)) ⁻¹' {mᵢ}) =
          (osdprrKernel (P i) (hP i) (ε i) (r i)) (releaseIndicator ⁻¹' {mᵢ}) := by
        rw [osdprrPiKernel_apply]
        exact (measurePreserving_eval (μ := fun k ↦ osdprrKernel (P k) (hP k) (ε k) (r k)) i)
          |>.measure_preimage
            ((measurable_releaseIndicator (measurableSet_singleton mᵢ)).nullMeasurableSet)
      rw [osdprrPiKernel_releaseIndicator_inter P hP ε hij r mⱼ mᵢ,
        osdprrKernel_releaseIndicator_preimage (P j) (hP j) hεj (r j) mⱼ, hrj, heval]
    rw [setLIntegral_congr_fun hEj hcongr,
      lintegral_const_mul _ ((osdprrPiKernel P hP ε).measurable_coe hmMi)]
  rw [cond_apply hZ, show ((fun ω : (∀ k, R k) × (∀ k, Suppressed (R k)) ↦ P j (ω.1 j)) ⁻¹' {z}) ∩
      (((fun ω ↦ releaseIndicator (ω.2 j)) ⁻¹' {mⱼ}) ∩
        ((fun ω ↦ releaseIndicator (ω.2 i)) ⁻¹' {mᵢ})) =
      Ej ×ˢ (((fun y ↦ releaseIndicator (y j)) ⁻¹' {mⱼ}) ∩
        ((fun y ↦ releaseIndicator (y i)) ⁻¹' {mᵢ})) from rfl,
    hjoint, hcondMj, cond_apply hZ,
    show ((fun ω : (∀ k, R k) × (∀ k, Suppressed (R k)) ↦ P j (ω.1 j)) ⁻¹' {z}) ∩
      ((fun ω ↦ releaseIndicator (ω.2 i)) ⁻¹' {mᵢ}) =
      Ej ×ˢ ((fun y ↦ releaseIndicator (y i)) ⁻¹' {mᵢ}) from rfl]
  ring

/-- Canonical single-attribute repeated-query satisfaction: `osdprrRepeatedMeasure μ P hP ε n`
satisfies `IsOSDPRRRepeated` for every probability measure `μ`, measurable policy `P`, `0 < ε`, and
`n : ℕ`. -/
theorem isOSDPRRRepeated_osdprrRepeatedMeasure {R : Type*} [MeasurableSpace R]
    (μ : Measure R) [IsProbabilityMeasure μ] (P : R → Fin 2) (hP : Measurable P)
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    IsOSDPRRRepeated (osdprrRepeatedMeasure μ P hP ε n)
      (fun ω ↦ P ω.1) (fun ω k ↦ releaseIndicator (ω.2 k)) ε := by
  have hX : Measurable (fun ω : R × (Fin n → Suppressed R) ↦ P ω.1) := hP.comp measurable_fst
  have hfst : ∀ {s : Set R}, MeasurableSet s →
      osdprrRepeatedMeasure μ P hP ε n (Prod.fst ⁻¹' s) = μ s := by
    intro s hs
    rw [osdprrRepeatedMeasure_def, show (Prod.fst ⁻¹' s : Set (R × (Fin n → Suppressed R))) =
      s ×ˢ Set.univ by ext ⟨r, y⟩; simp, Measure.compProd_apply_prod hs MeasurableSet.univ]
    simp [measure_univ]
  have hprod_single : ∀ (z : Fin 2) (k : Fin n) (m : Fin 2),
      osdprrRepeatedMeasure μ P hP ε n
          (((fun ω ↦ P ω.1) ⁻¹' {z}) ∩ ((fun ω ↦ releaseIndicator (ω.2 k)) ⁻¹' {m})) =
        osdprrBinaryMass ε z m * μ (P ⁻¹' {z}) := fun z k m ↦ by
    have hPz : MeasurableSet (P ⁻¹' {z}) := hP (measurableSet_singleton z)
    have hmk : MeasurableSet ((fun y : Fin n → Suppressed R ↦ releaseIndicator (y k)) ⁻¹' {m}) :=
      (measurable_releaseIndicator.comp (measurable_pi_apply k)) (measurableSet_singleton m)
    rw [show (((fun ω : R × (Fin n → Suppressed R) ↦ P ω.1) ⁻¹' {z}) ∩
        ((fun ω ↦ releaseIndicator (ω.2 k)) ⁻¹' {m})) =
      (P ⁻¹' {z}) ×ˢ ((fun y ↦ releaseIndicator (y k)) ⁻¹' {m}) from rfl,
      osdprrRepeatedMeasure_def, Measure.compProd_apply_prod hPz hmk]
    have hcongr : ∀ r ∈ P ⁻¹' {z},
        (osdprrRepeatedKernel P hP ε n r) ((fun y ↦ releaseIndicator (y k)) ⁻¹' {m}) =
          osdprrBinaryMass ε z m := fun r hr ↦ by
      have hr_eq : P r = z := hr
      have heval : (osdprrRepeatedKernel P hP ε n r)
          ((fun y : Fin n → Suppressed R ↦ releaseIndicator (y k)) ⁻¹' {m}) =
          (osdprrKernel P hP ε r) (releaseIndicator ⁻¹' {m}) := by
        rw [osdprrRepeatedKernel_apply]
        exact (measurePreserving_eval (μ := fun _ : Fin n ↦ osdprrKernel P hP ε r) k)
          |>.measure_preimage
            ((measurable_releaseIndicator (measurableSet_singleton m)).nullMeasurableSet)
      rw [heval, osdprrKernel_releaseIndicator_preimage P hP hε.le r m, hr_eq]
    rw [setLIntegral_congr_fun hPz hcongr, lintegral_const, Measure.restrict_apply_univ]
  rw [isOSDPRRRepeated_def]
  refine ⟨hε, hX, fun k ↦ ?_, ?_⟩
  · rw [isOSDPRRMechanism_def]
    refine ⟨hε, hX, measurable_releaseIndicator.comp ((measurable_pi_apply k).comp measurable_snd),
      ?_, ?_⟩
    · rw [hprod_single 0 k 0, show ((fun ω : R × (Fin n → Suppressed R) ↦ P ω.1) ⁻¹' {0}) =
          Prod.fst ⁻¹' (P ⁻¹' {0}) from rfl, hfst (hP (measurableSet_singleton 0))]
      simp [osdprrBinaryMass]
    · rw [hprod_single 1 k 0, show ((fun ω : R × (Fin n → Suppressed R) ↦ P ω.1) ⁻¹' {1}) =
          Prod.fst ⁻¹' (P ⁻¹' {1}) from rfl, hfst (hP (measurableSet_singleton 1))]
      simp [osdprrBinaryMass]
  · rw [isCondMutIndepGiven_def]
    intro c m hc
    have hPc : MeasurableSet (P ⁻¹' {c}) := hP (measurableSet_singleton c)
    have hXc : MeasurableSet ((fun ω : R × (Fin n → Suppressed R) ↦ P ω.1) ⁻¹' {c}) :=
      hX (measurableSet_singleton c)
    have hνc : osdprrRepeatedMeasure μ P hP ε n ((fun ω ↦ P ω.1) ⁻¹' {c}) = μ (P ⁻¹' {c}) :=
      hfst hPc
    have hμc : μ (P ⁻¹' {c}) ≠ 0 := by rwa [← hνc]
    have hsingle : ∀ k : Fin n,
        (osdprrRepeatedMeasure μ P hP ε n)[|(fun ω ↦ P ω.1) ⁻¹' {c}]
          ((fun ω ↦ releaseIndicator (ω.2 k)) ⁻¹' {m k}) = osdprrBinaryMass ε c (m k) := fun k ↦ by
      rw [cond_apply hXc, hνc, hprod_single c k (m k), mul_comm (osdprrBinaryMass _ _ _),
        ← mul_assoc, ENNReal.inv_mul_cancel hμc (measure_ne_top μ _), one_mul]
    rw [Finset.prod_congr rfl fun k _ ↦ hsingle k]
    let cyl : Set (Fin n → Suppressed R) := Set.univ.pi fun k ↦ releaseIndicator ⁻¹' {m k}
    have hmcyl : MeasurableSet cyl :=
      MeasurableSet.univ_pi fun k ↦ measurable_releaseIndicator (measurableSet_singleton (m k))
    rw [cond_apply hXc, hνc, show (((fun ω : R × (Fin n → Suppressed R) ↦ P ω.1) ⁻¹' {c}) ∩
        ⋂ k : Fin n, (fun ω ↦ releaseIndicator (ω.2 k)) ⁻¹' {m k}) = (P ⁻¹' {c}) ×ˢ cyl by
      ext ⟨r, y⟩; simp [cyl], osdprrRepeatedMeasure_def, Measure.compProd_apply_prod hPc hmcyl]
    have hcongr_all : ∀ r ∈ P ⁻¹' {c},
        (osdprrRepeatedKernel P hP ε n r) cyl =
          ∏ k : Fin n, osdprrBinaryMass ε c (m k) := fun r hr ↦ by
      rw [osdprrRepeatedKernel_apply, Measure.pi_pi]
      exact Finset.prod_congr rfl fun k _ ↦ by
        rw [osdprrKernel_releaseIndicator_preimage P hP hε.le r (m k), hr]
    rw [setLIntegral_congr_fun hPc hcongr_all, lintegral_const, Measure.restrict_apply_univ,
      mul_comm (∏ k : Fin n, osdprrBinaryMass ε c (m k)), ← mul_assoc,
      ENNReal.inv_mul_cancel hμc (measure_ne_top μ _), one_mul]

/-- First-coordinate marginal identity for `osdprrPiRepeatedMeasure`. -/
lemma osdprrPiRepeatedMeasure_fst_preimage {ι : Type*} {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k)) [SFinite μ]
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) (i : ι) (εᵢ : ℝ) (n : ℕ)
    {s : Set (∀ k, R k)} (hs : MeasurableSet s) :
    osdprrPiRepeatedMeasure μ P hP i εᵢ n (Prod.fst ⁻¹' s) = μ s := by
  rw [osdprrPiRepeatedMeasure_def,
    show (Prod.fst ⁻¹' s : Set ((∀ k, R k) × (Fin n → Suppressed (R i)))) =
      s ×ˢ Set.univ by ext ⟨r, y⟩; simp,
    Measure.compProd_apply_prod hs MeasurableSet.univ]
  simp [measure_univ]

private lemma osdprrPiRepeatedMeasure_prod_of_subset_sens {ι : Type*} {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k)) [SFinite μ]
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) {i : ι} {εᵢ : ℝ} (hε : 0 ≤ εᵢ)
    (n : ℕ) {E : Set (∀ k, R k)} (hE : MeasurableSet E) {z : Fin 2}
    (hsub : ∀ r ∈ E, P i (r i) = z) (m : Fin n → Fin 2) :
    osdprrPiRepeatedMeasure μ P hP i εᵢ n
        (E ×ˢ ((fun y : Fin n → Suppressed (R i) ↦ fun k ↦ releaseIndicator (y k)) ⁻¹' {m})) =
      (∏ k : Fin n, osdprrBinaryMass εᵢ z (m k)) * μ E := by
  let cyl : Set (Fin n → Suppressed (R i)) :=
    Set.univ.pi fun k ↦ releaseIndicator ⁻¹' {m k}
  have hcyl_eq :
      ((fun y : Fin n → Suppressed (R i) ↦ fun k ↦ releaseIndicator (y k)) ⁻¹' {m}) = cyl := by
    ext y; simp [cyl, funext_iff]
  have hmcyl : MeasurableSet cyl :=
    MeasurableSet.univ_pi fun k ↦ measurable_releaseIndicator (measurableSet_singleton (m k))
  rw [hcyl_eq, osdprrPiRepeatedMeasure_def, Measure.compProd_apply_prod hE hmcyl]
  have hcongr : ∀ r ∈ E,
      (osdprrPiRepeatedKernel P hP i εᵢ n r) cyl =
        ∏ k : Fin n, osdprrBinaryMass εᵢ z (m k) := fun r hr ↦ by
    rw [osdprrPiRepeatedKernel_apply, osdprrRepeatedKernel_apply, Measure.pi_pi]
    exact Finset.prod_congr rfl fun k _ ↦
      (osdprrKernel_releaseIndicator_preimage (P i) (hP i) hε (r i) (m k)).trans
        (by rw [hsub r hr])
  rw [setLIntegral_congr_fun hE hcongr, lintegral_const, Measure.restrict_apply_univ]

/-- Canonical multi-attribute mechanism satisfaction: `osdprrPiRepeatedMeasure μ P hP i εᵢ n`
satisfies `IsOSDPRRRepeated` on attribute `i` for any probability prior `μ` and `0 < εᵢ`. -/
theorem isOSDPRRRepeated_osdprrPiRepeatedMeasure {ι : Type*} {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k)) [IsProbabilityMeasure μ]
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) (i : ι) {εᵢ : ℝ} (hε : 0 < εᵢ)
    (n : ℕ) :
    IsOSDPRRRepeated (osdprrPiRepeatedMeasure μ P hP i εᵢ n)
      (fun ω ↦ P i (ω.1 i)) (fun ω k ↦ releaseIndicator (ω.2 k)) εᵢ := by
  have hXi : Measurable (fun ω : (∀ k, R k) × (Fin n → Suppressed (R i)) ↦ P i (ω.1 i)) :=
    (hP i).comp ((measurable_pi_apply i).comp measurable_fst)
  have hfst_sens : ∀ z : Fin 2,
      osdprrPiRepeatedMeasure μ P hP i εᵢ n ((fun ω ↦ P i (ω.1 i)) ⁻¹' {z}) =
        μ ((fun r ↦ P i (r i)) ⁻¹' {z}) := fun z ↦
    osdprrPiRepeatedMeasure_fst_preimage μ P hP i εᵢ n
      (((hP i).comp (measurable_pi_apply i)) (measurableSet_singleton z))
  have hprod_single : ∀ (z : Fin 2) (k : Fin n) (b : Fin 2),
      osdprrPiRepeatedMeasure μ P hP i εᵢ n
          (((fun ω ↦ P i (ω.1 i)) ⁻¹' {z}) ∩ ((fun ω ↦ releaseIndicator (ω.2 k)) ⁻¹' {b})) =
        osdprrBinaryMass εᵢ z b * μ ((fun r ↦ P i (r i)) ⁻¹' {z}) := fun z k b ↦ by
    have hEz : MeasurableSet ((fun r : ∀ l, R l ↦ P i (r i)) ⁻¹' {z}) :=
      ((hP i).comp (measurable_pi_apply i)) (measurableSet_singleton z)
    have hmk : MeasurableSet
        ((fun y : Fin n → Suppressed (R i) ↦ releaseIndicator (y k)) ⁻¹' {b}) :=
      (measurable_releaseIndicator.comp (measurable_pi_apply k)) (measurableSet_singleton b)
    rw [show (((fun ω : (∀ l, R l) × (Fin n → Suppressed (R i)) ↦ P i (ω.1 i)) ⁻¹' {z}) ∩
          ((fun ω ↦ releaseIndicator (ω.2 k)) ⁻¹' {b})) =
        ((fun r ↦ P i (r i)) ⁻¹' {z}) ×ˢ ((fun y ↦ releaseIndicator (y k)) ⁻¹' {b}) from rfl,
      osdprrPiRepeatedMeasure_def, Measure.compProd_apply_prod hEz hmk]
    have hcongr : ∀ r ∈ (fun r : ∀ l, R l ↦ P i (r i)) ⁻¹' {z},
        (osdprrPiRepeatedKernel P hP i εᵢ n r) ((fun y ↦ releaseIndicator (y k)) ⁻¹' {b}) =
          osdprrBinaryMass εᵢ z b := fun r hr ↦ by
      have hr_eq : P i (r i) = z := hr
      have heval : (osdprrRepeatedKernel (P i) (hP i) εᵢ n (r i))
          ((fun y : Fin n → Suppressed (R i) ↦ releaseIndicator (y k)) ⁻¹' {b}) =
          (osdprrKernel (P i) (hP i) εᵢ (r i)) (releaseIndicator ⁻¹' {b}) := by
        rw [osdprrRepeatedKernel_apply]
        exact (measurePreserving_eval (μ := fun _ : Fin n ↦ osdprrKernel (P i) (hP i) εᵢ (r i)) k)
          |>.measure_preimage
            ((measurable_releaseIndicator (measurableSet_singleton b)).nullMeasurableSet)
      rw [osdprrPiRepeatedKernel_apply, heval,
        osdprrKernel_releaseIndicator_preimage (P i) (hP i) hε.le (r i) b, hr_eq]
    rw [setLIntegral_congr_fun hEz hcongr, lintegral_const, Measure.restrict_apply_univ]
  rw [isOSDPRRRepeated_def]
  refine ⟨hε, hXi, fun k ↦ ?_, ?_⟩
  · rw [isOSDPRRMechanism_def]
    refine ⟨hε, hXi, measurable_releaseIndicator.comp ((measurable_pi_apply k).comp measurable_snd),
      ?_, ?_⟩
    · rw [hprod_single 0 k 0, hfst_sens 0]; simp [osdprrBinaryMass]
    · rw [hprod_single 1 k 0, hfst_sens 1]; simp [osdprrBinaryMass]
  · rw [isCondMutIndepGiven_def]
    intro c m hc
    have hEc : MeasurableSet ((fun r : ∀ l, R l ↦ P i (r i)) ⁻¹' {c}) :=
      ((hP i).comp (measurable_pi_apply i)) (measurableSet_singleton c)
    have hXc : MeasurableSet
        ((fun ω : (∀ l, R l) × (Fin n → Suppressed (R i)) ↦ P i (ω.1 i)) ⁻¹' {c}) :=
      hXi (measurableSet_singleton c)
    have hμc : μ ((fun r ↦ P i (r i)) ⁻¹' {c}) ≠ 0 := by rwa [← hfst_sens c]
    have hsingle : ∀ k : Fin n,
        (osdprrPiRepeatedMeasure μ P hP i εᵢ n)[|(fun ω ↦ P i (ω.1 i)) ⁻¹' {c}]
          ((fun ω ↦ releaseIndicator (ω.2 k)) ⁻¹' {m k}) = osdprrBinaryMass εᵢ c (m k) :=
      fun k ↦ by
        rw [cond_apply hXc, hfst_sens c, hprod_single c k (m k), mul_comm (osdprrBinaryMass _ _ _),
          ← mul_assoc, ENNReal.inv_mul_cancel hμc (measure_ne_top μ _), one_mul]
    rw [Finset.prod_congr rfl fun k _ ↦ hsingle k, cond_apply hXc, hfst_sens c,
      show (((fun ω : (∀ l, R l) × (Fin n → Suppressed (R i)) ↦ P i (ω.1 i)) ⁻¹' {c}) ∩
          ⋂ k : Fin n, (fun ω ↦ releaseIndicator (ω.2 k)) ⁻¹' {m k}) =
        ((fun r ↦ P i (r i)) ⁻¹' {c}) ×ˢ
          ((fun y : Fin n → Suppressed (R i) ↦ fun k ↦ releaseIndicator (y k)) ⁻¹' {m}) by
        ext ⟨r, y⟩; simp [funext_iff],
      osdprrPiRepeatedMeasure_prod_of_subset_sens μ P hP hε.le n hEc (fun _ hr ↦ hr) m,
      mul_comm (∏ k : Fin n, osdprrBinaryMass _ _ _), ← mul_assoc,
      ENNReal.inv_mul_cancel hμc (measure_ne_top μ _), one_mul]

/-- Multi-query conditional independence (`\label{lemma1}` for $n$ queries): under
`osdprrPiRepeatedMeasure μ P hP i εᵢ n` with `0 ≤ εᵢ`, attribute `j`'s sensitivity `X_j` and
attribute `i`'s `n`-query release vector `Mseq` are conditionally independent given `X_i`. -/
theorem condIndep_osdprrPiRepeatedMeasure {ι : Type*} {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k)) [IsProbabilityMeasure μ]
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) {i : ι} (j : ι)
    {εᵢ : ℝ} (hε : 0 ≤ εᵢ) (n : ℕ) :
    IsCondIndepGiven (osdprrPiRepeatedMeasure μ P hP i εᵢ n)
      (fun ω ↦ P j (ω.1 j)) (fun ω k ↦ releaseIndicator (ω.2 k)) (fun ω ↦ P i (ω.1 i)) := by
  refine condIndep_sensitivity_of_condIndep_release
    ((hP i).comp ((measurable_pi_apply i).comp measurable_fst)) ?_
  intro ⟨x₁, x₂⟩ m z hz
  let Ez : Set (∀ k, R k) := (fun r ↦ P i (r i)) ⁻¹' {z}
  have hEz : MeasurableSet Ez := ((hP i).comp (measurable_pi_apply i)) (measurableSet_singleton z)
  have hZ : MeasurableSet
      ((fun ω : (∀ k, R k) × (Fin n → Suppressed (R i)) ↦ P i (ω.1 i)) ⁻¹' {z}) :=
    measurable_fst hEz
  have hνZ : osdprrPiRepeatedMeasure μ P hP i εᵢ n ((fun ω ↦ P i (ω.1 i)) ⁻¹' {z}) = μ Ez :=
    osdprrPiRepeatedMeasure_fst_preimage μ P hP i εᵢ n hEz
  have hμEz : μ Ez ≠ 0 := by rwa [← hνZ]
  have hcondM : (osdprrPiRepeatedMeasure μ P hP i εᵢ n)[|(fun ω ↦ P i (ω.1 i)) ⁻¹' {z}]
      ((fun ω k ↦ releaseIndicator (ω.2 k)) ⁻¹' {m}) =
      ∏ k : Fin n, osdprrBinaryMass εᵢ z (m k) := by
    rw [cond_apply hZ, hνZ,
      show (((fun ω : (∀ k, R k) × (Fin n → Suppressed (R i)) ↦ P i (ω.1 i)) ⁻¹' {z}) ∩
          ((fun ω k ↦ releaseIndicator (ω.2 k)) ⁻¹' {m})) =
        Ez ×ˢ ((fun y : Fin n → Suppressed (R i) ↦ fun k ↦ releaseIndicator (y k)) ⁻¹' {m}) from
        rfl,
      osdprrPiRepeatedMeasure_prod_of_subset_sens μ P hP hε n hEz (fun _ hr ↦ hr) m,
      mul_comm (∏ k : Fin n, osdprrBinaryMass _ _ _), ← mul_assoc,
      ENNReal.inv_mul_cancel hμEz (measure_ne_top μ Ez), one_mul]
  let Exz : Set (∀ k, R k) := Ez ∩ (fun r ↦ (P i (r i), P j (r j))) ⁻¹' {(x₁, x₂)}
  have hExz : MeasurableSet Exz :=
    hEz.inter ((((hP i).comp (measurable_pi_apply i)).prodMk
      ((hP j).comp (measurable_pi_apply j))) (measurableSet_singleton (x₁, x₂)))
  have hinter3 :
      (((fun ω : (∀ k, R k) × (Fin n → Suppressed (R i)) ↦ P i (ω.1 i)) ⁻¹' {z}) ∩
        (((fun ω ↦ (P i (ω.1 i), P j (ω.1 j))) ⁻¹' {(x₁, x₂)}) ∩
          ((fun ω k ↦ releaseIndicator (ω.2 k)) ⁻¹' {m}))) =
      Exz ×ˢ ((fun y : Fin n → Suppressed (R i) ↦ fun k ↦ releaseIndicator (y k)) ⁻¹' {m}) := by
    ext ⟨r, y⟩; simp [Exz, Ez]; tauto
  rw [cond_apply hZ, hinter3,
    osdprrPiRepeatedMeasure_prod_of_subset_sens μ P hP hε n hExz (fun _ hr ↦ hr.1) m,
    cond_apply hZ,
    show (((fun ω : (∀ k, R k) × (Fin n → Suppressed (R i)) ↦ P i (ω.1 i)) ⁻¹' {z}) ∩
      ((fun ω ↦ (P i (ω.1 i), P j (ω.1 j))) ⁻¹' {(x₁, x₂)})) = Prod.fst ⁻¹' Exz from rfl,
    osdprrPiRepeatedMeasure_fst_preimage μ P hP i εᵢ n hExz, hcondM, hνZ]
  ring

end ConditionalIndependence

end Papers.arxiv_2112_09771
