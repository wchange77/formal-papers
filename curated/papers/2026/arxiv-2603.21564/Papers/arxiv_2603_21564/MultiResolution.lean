module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yashar Talebirad, Ali Parsaee, Csongor Y.
   Szepesvari, Amirhossein Nadiri, Osmar Zaiane, "Toward a Theory of Hierarchical Memory for
   Language Agents", arXiv:2603.21564 (v1), https://arxiv.org/abs/2603.21564v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21564.Defs
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Multi-Resolution Representation and Information Monotonicity

Formalizes the information-theoretic monotonicity properties of deterministic multi-level
coarsening chains $V_0 \to V_1 \to \cdots \to V_L$:

1. **Deterministic entropy non-increase and strict decrease**: For any deterministic measurable
   coarsening $f$, $H_P(f \circ V) \le H_P(V)$, with strict inequality $H_P(f \circ V) < H_P(V)$
   whenever $f$ loses information on a positive-probability event (equivalently, is not almost
   surely invertible on $V$). Iterating along a hierarchy yields $H_P(V_0) > H_P(V_1) > \cdots >
   H_P(V_L)$.
2. **Query-agnostic Data Processing Inequality**: For any query variable $Q$ and deterministic
   coarsening chain $V_{\ell+1} = c_\ell \circ V_\ell$ independent of $Q$, the Markov condition
   $I_P(Q; V_{\ell+1} \mid V_\ell) = 0$ holds and $I_P(Q; V_0) \ge I_P(Q; V_1) \ge \cdots \ge
   I_P(Q; V_L)$.

## Main declarations

- `shannonEntropyRVReal_eq_comp_add_condEntropy`: chain-rule decomposition
  $H_P(V) = H_P(f \circ V) + H_P(V \mid f \circ V)$.
- `multires_entropy_antitone`: single-step entropy inequality $H_P(f \circ V) \le H_P(V)$.
- `IsInformationLosing`, `isInformationLosing_iff_not_ae_invertible`, and
  `isInformationLosing_iff_not_exists_ae_inv`: positive-probability non-invertibility of $f$ on
  $V$ under $P$ and its equivalence to non-existence of an a.e. inverse $g : Y \to X$.
- `isInformationLosing_of_two_pos_fibers`: sufficient condition when $f$ identifies two distinct
  outcomes of positive probability.
- `multires_entropy_strict_lt`: strict single-step entropy drop $H_P(f \circ V) < H_P(V)$ under
  `IsInformationLosing P V f`.
- `multires_hierarchy_entropy_strictAnti` and `multires_extraction_hierarchy_entropy_strictAnti`:
  strict entropy monotonicity $H_P(V_0) > H_P(V_1) > \cdots > H_P(V_L)$ across an
  information-losing hierarchy (and its specialization to `Extraction` and `MemoryHierarchy`).
- `multires_mutualInfo_antitone`, `multires_hierarchy_mutualInfo_antitone`, and
  `multires_extraction_hierarchy_mutualInfo_antitone`: Data Processing Inequality
  $I_P(Q; V_0) \ge I_P(Q; V_1) \ge \cdots \ge I_P(Q; V_L)$.
- `multires_markov_condMutualInfo_eq_zero` and `multires_markov_condMutualInfoRVReal_eq_zero`:
  Markov condition $I_P(Q; f \circ V \mid V) = 0$.

## Source correspondence

- `workshop_paper.tex` Section 2.2 (Multi-Resolution Representation, lines 79–86)

## Formalization Notes

- None in this module.
-/

public section

namespace Papers.arxiv_2603_21564

open MeasureTheory InformationTheory
open scoped Papers.arxiv_2603_21564

section InformationLosingDef

variable {Ω X Y : Type*} [MeasurableSpace Ω]

/-- A deterministic coarsening $f : X \to Y$ is **information-losing** on $V$ under $P$ when
there exists a positive-probability output $y \in Y$ whose preimage fiber is not concentrated on a
single input $x \in X$ up to $P$-null sets (equivalently, $f$ is not almost surely invertible on
$V$). -/
@[expose] def IsInformationLosing (P : Measure Ω) (V : Ω → X) (f : X → Y) : Prop :=
  ∃ y : Y, P.real ((f ∘ V) ⁻¹' {y}) ≠ 0 ∧
    ∀ x : X, P.real (V ⁻¹' {x} ∩ (f ∘ V) ⁻¹' {y}) ≠ P.real ((f ∘ V) ⁻¹' {y})

/-- Definitional unfolding of `IsInformationLosing`. -/
lemma isInformationLosing_def (P : Measure Ω) (V : Ω → X) (f : X → Y) :
    IsInformationLosing P V f ↔
      ∃ y : Y, P.real ((f ∘ V) ⁻¹' {y}) ≠ 0 ∧
        ∀ x : X, P.real (V ⁻¹' {x} ∩ (f ∘ V) ⁻¹' {y}) ≠ P.real ((f ∘ V) ⁻¹' {y}) :=
  Iff.rfl

/-- Equivalent characterization of `IsInformationLosing` as the negation of almost-sure fiber
concentration. -/
theorem isInformationLosing_iff_not_ae_invertible (P : Measure Ω) (V : Ω → X) (f : X → Y) :
    IsInformationLosing P V f ↔
      ¬ ∀ y : Y, P.real ((f ∘ V) ⁻¹' {y}) ≠ 0 →
        ∃ x : X, P.real (V ⁻¹' {x} ∩ (f ∘ V) ⁻¹' {y}) = P.real ((f ∘ V) ⁻¹' {y}) := by
  simp [IsInformationLosing]

/-- Equivalence between `IsInformationLosing` and non-existence of an almost-sure inverse
$g : Y \to X$ satisfying $g(f(V(\omega))) = V(\omega)$ almost everywhere under $P$. -/
theorem isInformationLosing_iff_not_exists_ae_inv
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {V : Ω → X} {P : Measure Ω} [IsProbabilityMeasure P]
    (hV : AEMeasurable V P) {f : X → Y} (hf : Measurable f) :
    IsInformationLosing P V f ↔ ¬ ∃ g : Y → X, ∀ᵐ ω ∂P, g ((f ∘ V) ω) = V ω := by
  rw [iff_not_comm]
  constructor
  · rintro ⟨g, hae⟩ hloss
    obtain ⟨y, _, hnot⟩ := hloss
    have hdiff_null : P ((f ∘ V) ⁻¹' {y} \ (V ⁻¹' {g y} ∩ (f ∘ V) ⁻¹' {y})) = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hae)
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Function.comp_apply, not_and] at hω
      simp only [Set.mem_ofPred_eq]
      intro heq
      have h1 : f (V ω) = y := hω.1
      have h2 : V ω = g ((f ∘ V) ω) := heq.symm
      rw [Function.comp_apply, h1] at h2
      exact hω.2 h2 h1
    have hmeas : P (V ⁻¹' {g y} ∩ (f ∘ V) ⁻¹' {y}) = P ((f ∘ V) ⁻¹' {y}) := by
      refine le_antisymm (measure_mono Set.inter_subset_right) ?_
      have hcov : (f ∘ V) ⁻¹' {y} ⊆ (V ⁻¹' {g y} ∩ (f ∘ V) ⁻¹' {y}) ∪
          ((f ∘ V) ⁻¹' {y} \ (V ⁻¹' {g y} ∩ (f ∘ V) ⁻¹' {y})) := fun ω hω ↦ by
        by_cases hgx : ω ∈ V ⁻¹' {g y}
        · exact Or.inl ⟨hgx, hω⟩
        · exact Or.inr ⟨hω, fun h ↦ hgx h.1⟩
      calc P ((f ∘ V) ⁻¹' {y})
          ≤ P ((V ⁻¹' {g y} ∩ (f ∘ V) ⁻¹' {y}) ∪
              ((f ∘ V) ⁻¹' {y} \ (V ⁻¹' {g y} ∩ (f ∘ V) ⁻¹' {y}))) :=
            measure_mono hcov
        _ ≤ P (V ⁻¹' {g y} ∩ (f ∘ V) ⁻¹' {y}) +
              P ((f ∘ V) ⁻¹' {y} \ (V ⁻¹' {g y} ∩ (f ∘ V) ⁻¹' {y})) :=
            measure_union_le _ _
        _ = P (V ⁻¹' {g y} ∩ (f ∘ V) ⁻¹' {y}) := by rw [hdiff_null, add_zero]
    exact hnot (g y) (by simp only [Measure.real, hmeas])
  · intro hnot
    rw [isInformationLosing_iff_not_ae_invertible] at hnot
    push Not at hnot
    have hΩ : Nonempty Ω := by
      by_contra hem
      rw [not_nonempty_iff] at hem
      have huniv : P Set.univ = 0 := by simp [Set.eq_empty_of_isEmpty (Set.univ : Set Ω)]
      exact one_ne_zero (measure_univ (μ := P) ▸ huniv)
    obtain ⟨ω₀⟩ := hΩ
    classical
    let g : Y → X := fun y ↦
      if hy : P.real ((f ∘ V) ⁻¹' {y}) ≠ 0 then Classical.choose (hnot y hy) else V ω₀
    refine ⟨g, ?_⟩
    rw [ae_iff]
    have hsub : {ω : Ω | ¬ g ((f ∘ V) ω) = V ω} ⊆
        ⋃ y : Y, ((f ∘ V) ⁻¹' {y} \ (V ⁻¹' {g y} ∩ (f ∘ V) ⁻¹' {y})) := by
      intro ω hω
      refine Set.mem_iUnion.2 ⟨(f ∘ V) ω, ?_⟩
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Function.comp_apply, not_and]
      exact ⟨trivial, fun heq _ ↦ hω heq.symm⟩
    refine measure_mono_null hsub (measure_iUnion_null fun y ↦ ?_)
    by_cases hy : P.real ((f ∘ V) ⁻¹' {y}) = 0
    · have hBy0 : P ((f ∘ V) ⁻¹' {y}) = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).1 hy).resolve_right (measure_ne_top P _)
      exact measure_mono_null Set.sdiff_subset hBy0
    · have hspec : P.real (V ⁻¹' {g y} ∩ (f ∘ V) ⁻¹' {y}) = P.real ((f ∘ V) ⁻¹' {y}) := by
        simpa [g, hy] using Classical.choose_spec (hnot y hy)
      have hB_meas : NullMeasurableSet ((f ∘ V) ⁻¹' {y}) P :=
        (hf.comp_aemeasurable hV).nullMeasurable (measurableSet_singleton y)
      have hA_meas : NullMeasurableSet (V ⁻¹' {g y} ∩ (f ∘ V) ⁻¹' {y}) P :=
        (hV.nullMeasurable (measurableSet_singleton (g y))).inter hB_meas
      have hunion : P ((f ∘ V) ⁻¹' {y}) =
          P (V ⁻¹' {g y} ∩ (f ∘ V) ⁻¹' {y}) +
            P ((f ∘ V) ⁻¹' {y} \ (V ⁻¹' {g y} ∩ (f ∘ V) ⁻¹' {y})) := by
        rw [← measure_union₀ (hB_meas.diff hA_meas) disjoint_sdiff_self_right.aedisjoint,
          Set.union_sdiff_cancel Set.inter_subset_right]
      have hreal_union :
          P.real ((f ∘ V) ⁻¹' {y}) =
            P.real (V ⁻¹' {g y} ∩ (f ∘ V) ⁻¹' {y}) +
              P.real ((f ∘ V) ⁻¹' {y} \ (V ⁻¹' {g y} ∩ (f ∘ V) ⁻¹' {y})) := by
        simp only [Measure.real]
        rw [hunion, ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)]
      have hdiff_real : P.real ((f ∘ V) ⁻¹' {y} \ (V ⁻¹' {g y} ∩ (f ∘ V) ⁻¹' {y})) = 0 := by
        linarith
      exact ((ENNReal.toReal_eq_zero_iff _).1 hdiff_real).resolve_right (measure_ne_top P _)

/-- If $f$ merges two distinct outcomes $x_1 \neq x_2$ ($f(x_1) = f(x_2)$) that both occur with
strictly positive probability under $P$, then $f$ is information-losing on $V$. -/
theorem isInformationLosing_of_two_pos_fibers [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {V : Ω → X} {P : Measure Ω} [IsFiniteMeasure P] (hV : AEMeasurable V P)
    {f : X → Y} (hf : Measurable f) {x₁ x₂ : X} (hne : x₁ ≠ x₂) (hfeq : f x₁ = f x₂)
    (hx₁ : 0 < P.real (V ⁻¹' {x₁})) (hx₂ : 0 < P.real (V ⁻¹' {x₂})) :
    IsInformationLosing P V f := by
  refine ⟨f x₁, ?_, fun x hEq ↦ ?_⟩
  · have hsub : V ⁻¹' {x₁} ⊆ (f ∘ V) ⁻¹' {f x₁} := fun ω hω ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply] at hω ⊢
      rw [hω]
    have hle : P.real (V ⁻¹' {x₁}) ≤ P.real ((f ∘ V) ⁻¹' {f x₁}) := measureReal_mono hsub
    linarith
  · have hdisj : Disjoint (V ⁻¹' {x₁}) (V ⁻¹' {x₂}) :=
      Set.disjoint_left.2 fun ω h1 h2 ↦ hne (h1.symm.trans h2)
    have hunion_sub : V ⁻¹' {x₁} ∪ V ⁻¹' {x₂} ⊆ (f ∘ V) ⁻¹' {f x₁} := by
      rintro ω (h1 | h2)
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply] at h1 ⊢
        rw [h1]
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply] at h2 ⊢
        rw [h2, hfeq]
    have hmeas1 : NullMeasurableSet (V ⁻¹' {x₁}) P :=
      hV.nullMeasurable (measurableSet_singleton x₁)
    have hmeas2 : NullMeasurableSet (V ⁻¹' {x₂}) P :=
      hV.nullMeasurable (measurableSet_singleton x₂)
    have hsum_le : P.real (V ⁻¹' {x₁}) + P.real (V ⁻¹' {x₂}) ≤ P.real ((f ∘ V) ⁻¹' {f x₁}) := by
      have hunion_eq : P.real (V ⁻¹' {x₁} ∪ V ⁻¹' {x₂}) =
          P.real (V ⁻¹' {x₁}) + P.real (V ⁻¹' {x₂}) := by
        simp only [Measure.real]
        rw [measure_union₀ hmeas2 hdisj.aedisjoint,
          ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)]
      rw [← hunion_eq]
      exact measureReal_mono hunion_sub
    by_cases hxx₁ : x = x₁
    · subst hxx₁
      have hinter : V ⁻¹' {x} ∩ (f ∘ V) ⁻¹' {f x} = V ⁻¹' {x} :=
        Set.inter_eq_left.2 fun ω hω ↦ by
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply] at hω ⊢
          rw [hω]
      rw [hinter] at hEq
      linarith
    · have hdisj' : Disjoint (V ⁻¹' {x₁}) (V ⁻¹' {x} ∩ (f ∘ V) ⁻¹' {f x₁}) :=
        Set.disjoint_left.2 fun ω h1 h2 ↦ hxx₁ (h2.1.symm.trans h1)
      have hunion_sub' : V ⁻¹' {x₁} ∪ (V ⁻¹' {x} ∩ (f ∘ V) ⁻¹' {f x₁}) ⊆
          (f ∘ V) ⁻¹' {f x₁} := by
        rintro ω (h1 | h2)
        · simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply] at h1 ⊢
          rw [h1]
        · exact h2.2
      have hmeas' : NullMeasurableSet (V ⁻¹' {x} ∩ (f ∘ V) ⁻¹' {f x₁}) P :=
        (hV.nullMeasurable (measurableSet_singleton x)).inter
          ((hf.comp_aemeasurable hV).nullMeasurable (measurableSet_singleton (f x₁)))
      have hsum_le' :
          P.real (V ⁻¹' {x₁}) + P.real (V ⁻¹' {x} ∩ (f ∘ V) ⁻¹' {f x₁}) ≤
            P.real ((f ∘ V) ⁻¹' {f x₁}) := by
        have hunion_eq' : P.real (V ⁻¹' {x₁} ∪ (V ⁻¹' {x} ∩ (f ∘ V) ⁻¹' {f x₁})) =
            P.real (V ⁻¹' {x₁}) + P.real (V ⁻¹' {x} ∩ (f ∘ V) ⁻¹' {f x₁}) := by
          simp only [Measure.real]
          rw [measure_union₀ hmeas' hdisj'.aedisjoint,
            ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)]
        rw [← hunion_eq']
        exact measureReal_mono hunion_sub'
      linarith

end InformationLosingDef

section SingleStepEntropy

variable {Ω X Y : Type*} [MeasurableSpace Ω]
  [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- **Deterministic coarsening entropy decomposition**: for any measurable function $f : X \to Y$,
$H_P(V) = H_P(f \circ V) + H_P(V \mid f \circ V)$. -/
theorem shannonEntropyRVReal_eq_comp_add_condEntropy {V : Ω → X} {P : Measure Ω}
    [IsProbabilityMeasure P] (hV : AEMeasurable V P) {f : X → Y} (hf : Measurable f) :
    shannonEntropyRVReal V P =
      shannonEntropyRVReal (f ∘ V) P + condEntropyRVReal V (f ∘ V) P := by
  have h1 := shannonEntropyRVReal_prod_eq_left hV (hf.comp_aemeasurable hV)
  have h2 := shannonEntropyRVReal_prod_eq_right hV (hf.comp_aemeasurable hV)
  have hdet : condEntropyRVReal (f ∘ V) V P = 0 := condEntropyRVReal_comp_self hf hV
  linarith

/-- **Single-step entropy non-increase**: deterministic coarsening cannot increase Shannon
entropy, $H_P(f \circ V) \le H_P(V)$. -/
theorem multires_entropy_antitone {V : Ω → X} {P : Measure Ω} [IsProbabilityMeasure P]
    (hV : AEMeasurable V P) {f : X → Y} (hf : Measurable f) :
    shannonEntropyRVReal (f ∘ V) P ≤ shannonEntropyRVReal V P := by
  linarith [shannonEntropyRVReal_eq_comp_add_condEntropy hV hf,
    condEntropyRVReal_nonneg V (f ∘ V) P]

/-- **Strict entropy drop under positive-probability information loss**: if $f$ is
information-losing on $V$ under $P$, then $H_P(f \circ V) < H_P(V)$. -/
theorem multires_entropy_strict_lt {V : Ω → X} {P : Measure Ω} [IsProbabilityMeasure P]
    (hV : AEMeasurable V P) {f : X → Y} (hf : Measurable f)
    (hloss : IsInformationLosing P V f) :
    shannonEntropyRVReal (f ∘ V) P < shannonEntropyRVReal V P := by
  have hcond_ne : condEntropyRVReal V (f ∘ V) P ≠ 0 := by
    intro h0
    rw [condEntropyRVReal_eq_zero_iff_measureReal hV (hf.comp_aemeasurable hV)] at h0
    obtain ⟨y, hy, hnot⟩ := hloss
    obtain ⟨x, hx⟩ := h0 y hy
    exact hnot x hx
  have hcond_pos : 0 < condEntropyRVReal V (f ∘ V) P :=
    lt_of_le_of_ne (condEntropyRVReal_nonneg V (f ∘ V) P) (Ne.symm hcond_ne)
  linarith [shannonEntropyRVReal_eq_comp_add_condEntropy hV hf]

end SingleStepEntropy

section DataProcessingAndChains

variable {Ω X Y Q : Type*} [MeasurableSpace Ω]

/-- **Query-agnostic Data Processing Inequality (single step)**: for any query $Q$ and any
deterministic measurable coarsening $f : X \to Y$, $I_P(Q; f \circ V) \le I_P(Q; V)$. -/
theorem multires_mutualInfo_antitone [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Q]
    {Qrv : Ω → Q} {V : Ω → X} {P : Measure Ω} [IsProbabilityMeasure P]
    (hQ : AEMeasurable Qrv P) (hV : AEMeasurable V P) {f : X → Y} (hf : Measurable f) :
    mutualInfoRV Qrv (f ∘ V) P ≤ mutualInfoRV Qrv V P := by
  simpa [Function.id_comp] using mutualInfoRV_comp_le hQ hV measurable_id hf

/-- **Markov property of deterministic query-agnostic coarsening**: learning $f(V)$ provides
zero additional information about $Q$ once $V$ is known, $I_P(Q; f \circ V \mid V) = 0$. -/
theorem multires_markov_condMutualInfo_eq_zero [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace Q] [StandardBorelSpace Q] [Nonempty Q]
    {Qrv : Ω → Q} {V : Ω → X} {P : Measure Ω} [IsProbabilityMeasure P]
    (hQ : AEMeasurable Qrv P) (hV : AEMeasurable V P) {f : X → Y} (hf : Measurable f) :
    condMutualInfoRV Qrv (f ∘ V) V P = 0 := by
  have hind : ProbabilityTheory.IndepFun (fun _ : Ω ↦ ()) (fun ω ↦ (Qrv ω, V ω)) P := by
    rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    by_cases hs : () ∈ s
    · have hpre : (fun _ : Ω ↦ ()) ⁻¹' s = Set.univ := by ext; simp [hs]
      simp [hpre]
    · have hpre : (fun _ : Ω ↦ ()) ⁻¹' s = ∅ := by ext; simp [hs]
      simp [hpre]
  exact condMutualInfoRV_eq_zero_of_indepFun_of_comp hQ hV aemeasurable_const
    (hf.comp measurable_fst) hind

/-- **Finite-alphabet Markov property of deterministic query-agnostic coarsening**: on finite
alphabets, learning $f(V)$ provides zero additional information about $Q$ once $V$ is known,
$I_{P,\mathbb{R}}(Q; f \circ V \mid V) = 0$. -/
theorem multires_markov_condMutualInfoRVReal_eq_zero
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Q] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    {Qrv : Ω → Q} {V : Ω → X} {P : Measure Ω} [IsProbabilityMeasure P]
    (hQ : AEMeasurable Qrv P) (hV : AEMeasurable V P) {f : X → Y} (hf : Measurable f) :
    condMutualInfoRVReal Qrv (f ∘ V) V P = 0 := by
  rw [condMutualInfoRVReal_comm hQ (hf.comp_aemeasurable hV) hV,
    condMutualInfoRVReal_eq_cond_sub (hf.comp_aemeasurable hV) hQ hV,
    condEntropyRVReal_comp_self hf hV, zero_sub, neg_eq_zero]
  exact le_antisymm
    ((condEntropyRVReal_prod_right_le (hf.comp_aemeasurable hV) hQ hV).trans_eq
      (condEntropyRVReal_comp_self hf hV))
    (condEntropyRVReal_nonneg (f ∘ V) (fun ω ↦ (Qrv ω, V ω)) P)

/-- **Multi-resolution strict entropy decrease across $L$ coarsening levels**: if $V_0, \ldots,
V_L$ are generated by deterministic information-losing coarsenings $V_{\ell+1} = c_\ell \circ
V_\ell$, then $H_P(V_0) > H_P(V_1) > \cdots > H_P(V_L)$. -/
theorem multires_hierarchy_entropy_strictAnti {L : ℕ} {α : Fin (L + 1) → Type*}
    [∀ ℓ, Fintype (α ℓ)] [∀ ℓ, MeasurableSpace (α ℓ)] [∀ ℓ, MeasurableSingletonClass (α ℓ)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (V : ∀ ℓ : Fin (L + 1), Ω → α ℓ) (hV : ∀ ℓ, AEMeasurable (V ℓ) P)
    (c : ∀ ℓ : Fin L, α ℓ.castSucc → α ℓ.succ) (hc : ∀ ℓ, Measurable (c ℓ))
    (hstep : ∀ ℓ : Fin L, V ℓ.succ = c ℓ ∘ V ℓ.castSucc)
    (hloss : ∀ ℓ : Fin L, IsInformationLosing P (V ℓ.castSucc) (c ℓ)) :
    StrictAnti fun ℓ : Fin (L + 1) ↦ shannonEntropyRVReal (V ℓ) P := by
  refine Fin.strictAnti_iff_succ_lt.mpr fun ℓ ↦ ?_
  rw [hstep ℓ]
  exact multires_entropy_strict_lt (hV ℓ.castSucc) (hc ℓ) (hloss ℓ)

/-- **Multi-resolution query mutual-information monotonicity**: across any deterministic
coarsening chain $V_{\ell+1} = c_\ell \circ V_\ell$, query mutual information is non-increasing:
$I_P(Q; V_0) \ge I_P(Q; V_1) \ge \cdots \ge I_P(Q; V_L)$. -/
theorem multires_hierarchy_mutualInfo_antitone {L : ℕ} {α : Fin (L + 1) → Type*}
    [∀ ℓ, MeasurableSpace (α ℓ)] [MeasurableSpace Q]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Qrv : Ω → Q} (hQ : AEMeasurable Qrv P)
    (V : ∀ ℓ : Fin (L + 1), Ω → α ℓ) (hV : ∀ ℓ, AEMeasurable (V ℓ) P)
    (c : ∀ ℓ : Fin L, α ℓ.castSucc → α ℓ.succ) (hc : ∀ ℓ, Measurable (c ℓ))
    (hstep : ∀ ℓ : Fin L, V ℓ.succ = c ℓ ∘ V ℓ.castSucc) :
    Antitone fun ℓ : Fin (L + 1) ↦ mutualInfoRV Qrv (V ℓ) P := by
  refine Fin.antitone_iff_succ_le.mpr fun ℓ ↦ ?_
  rw [hstep ℓ]
  exact multires_mutualInfo_antitone hQ (hV ℓ.castSucc) (hc ℓ)

end DataProcessingAndChains

section ExtractionHierarchyBridge

/-- **Strict entropy decrease for $(\alpha, C)$ hierarchies**: given a random data input
$D : \Omega \to \mathcal{D}$, an extraction operator $\alpha : \mathrm{Extraction}\ \mathcal{D}\ U$,
and a hierarchy family $H(D)$ whose base graph $G_0 = \alpha(D)$ is iteratively transformed by
deterministic measurable coarsenings `step ℓ : UnitGraph U → UnitGraph U`, positive-probability
information loss at every level forces $H_P(G_0) > H_P(G_1) > \cdots > H_P(G_L)$ with
$H_P(G_0) = H_P(\alpha \circ D)$. -/
theorem multires_extraction_hierarchy_entropy_strictAnti
    {Ω 𝒟 U : Type*} [MeasurableSpace Ω] [Fintype U] [DecidableEq U]
    {L : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (D : Ω → 𝒟) (α : Extraction 𝒟 U) (H : 𝒟 → MemoryHierarchy U L)
    (h0 : ∀ d : 𝒟, (H d).layers 0 = α d)
    (step : Fin L → UnitGraph U → UnitGraph U)
    (hstep : ∀ (ℓ : Fin L) (d : 𝒟),
      (H d).layers ℓ.succ = step ℓ ((H d).layers ℓ.castSucc))
    (hG : ∀ ℓ : Fin (L + 1), AEMeasurable (fun ω ↦ (H (D ω)).layers ℓ) P)
    (hc : ∀ ℓ : Fin L, Measurable (step ℓ))
    (hloss : ∀ ℓ : Fin L,
      IsInformationLosing P (fun ω ↦ (H (D ω)).layers ℓ.castSucc) (step ℓ)) :
    StrictAnti (fun ℓ : Fin (L + 1) ↦
        shannonEntropyRVReal (fun ω ↦ (H (D ω)).layers ℓ) P) ∧
      shannonEntropyRVReal (fun ω ↦ (H (D ω)).layers 0) P = shannonEntropyRVReal (α ∘ D) P := by
  refine ⟨multires_hierarchy_entropy_strictAnti (fun ℓ ω ↦ (H (D ω)).layers ℓ) hG step hc
    (fun ℓ ↦ funext fun ω ↦ hstep ℓ (D ω)) hloss, ?_⟩
  congr 1
  funext ω
  exact h0 (D ω)

/-- **Query-agnostic Data Processing Inequality for $(\alpha, C)$ hierarchies**: along any
deterministic coarsening chain $G_{\ell+1} = \mathrm{step}_\ell(G_\ell)$ starting at
$G_0 = \alpha(D)$, query mutual information is non-increasing,
$I_P(Q; \alpha(D)) = I_P(Q; G_0) \ge I_P(Q; G_1) \ge \cdots \ge I_P(Q; G_L)$. -/
theorem multires_extraction_hierarchy_mutualInfo_antitone
    {Ω 𝒟 U Q : Type*} [MeasurableSpace Ω] [DecidableEq U] [MeasurableSpace Q]
    {L : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Qrv : Ω → Q} (hQ : AEMeasurable Qrv P)
    (D : Ω → 𝒟) (α : Extraction 𝒟 U) (H : 𝒟 → MemoryHierarchy U L)
    (h0 : ∀ d : 𝒟, (H d).layers 0 = α d)
    (step : Fin L → UnitGraph U → UnitGraph U)
    (hstep : ∀ (ℓ : Fin L) (d : 𝒟),
      (H d).layers ℓ.succ = step ℓ ((H d).layers ℓ.castSucc))
    (hG : ∀ ℓ : Fin (L + 1), AEMeasurable (fun ω ↦ (H (D ω)).layers ℓ) P)
    (hc : ∀ ℓ : Fin L, Measurable (step ℓ)) :
    Antitone (fun ℓ : Fin (L + 1) ↦
        mutualInfoRV Qrv (fun ω ↦ (H (D ω)).layers ℓ) P) ∧
      mutualInfoRV Qrv (fun ω ↦ (H (D ω)).layers 0) P = mutualInfoRV Qrv (α ∘ D) P := by
  refine ⟨multires_hierarchy_mutualInfo_antitone hQ (fun ℓ ω ↦ (H (D ω)).layers ℓ)
    hG step hc (fun ℓ ↦ funext fun ω ↦ hstep ℓ (D ω)), ?_⟩
  have hfun : (fun ω ↦ (H (D ω)).layers 0) = α ∘ D := funext fun ω ↦ h0 (D ω)
  rw [hfun]

end ExtractionHierarchyBridge

section ConcreteMultiResWitness

open scoped ENNReal

/-- Non-degenerate 2-step coarsening chain on a uniform 4-atom source (`Fin 4 → Fin 2 → Fin 1`)
exhibiting strictly decreasing Shannon entropies $H(V_2) < H(V_1) < H(V_0)$, non-increasing query
mutual information $I(Q; V_2) \le I(Q; V_1) \le I(Q; V_0)$, and zero conditional mutual
information $I(Q; V_1 \mid V_0) = 0$. -/
theorem exists_multires_strict_entropy_drop :
    ∃ (P : Measure (Fin 4)) (V₀ : Fin 4 → Fin 4) (c₀ : Fin 4 → Fin 2) (c₁ : Fin 2 → Fin 1)
      (Qrv : Fin 4 → Bool),
      IsProbabilityMeasure P ∧ Measurable V₀ ∧ Measurable c₀ ∧ Measurable c₁ ∧ Measurable Qrv ∧
      IsInformationLosing P V₀ c₀ ∧
      IsInformationLosing P (c₀ ∘ V₀) c₁ ∧
      shannonEntropyRVReal (c₁ ∘ c₀ ∘ V₀) P < shannonEntropyRVReal (c₀ ∘ V₀) P ∧
      shannonEntropyRVReal (c₀ ∘ V₀) P < shannonEntropyRVReal V₀ P ∧
      mutualInfoRV Qrv (c₁ ∘ c₀ ∘ V₀) P ≤ mutualInfoRV Qrv (c₀ ∘ V₀) P ∧
      mutualInfoRV Qrv (c₀ ∘ V₀) P ≤ mutualInfoRV Qrv V₀ P ∧
      condMutualInfoRVReal Qrv (c₀ ∘ V₀) V₀ P = 0 := by
  let P : Measure (Fin 4) := (PMF.uniformFintype (Fin 4)).toMeasure
  let V₀ : Fin 4 → Fin 4 := id
  let c₀ : Fin 4 → Fin 2 := fun i ↦ if i.val < 2 then 0 else 1
  let c₁ : Fin 2 → Fin 1 := fun _ ↦ 0
  let Qrv : Fin 4 → Bool := fun i ↦ decide (i.val < 2)
  have hP : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure _
  have hc₀ : Measurable c₀ := Measurable.of_discrete
  have hc₁ : Measurable c₁ := Measurable.of_discrete
  have hQ : Measurable Qrv := Measurable.of_discrete
  have hsing : ∀ x : Fin 4, 0 < P.real (V₀ ⁻¹' {x}) := fun x ↦ by
    have hpre : V₀ ⁻¹' {x} = {x} := rfl
    rw [hpre, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      PMF.uniformFintype_apply, Fintype.card_fin]
    norm_num
  have hloss₀ : IsInformationLosing P V₀ c₀ :=
    isInformationLosing_of_two_pos_fibers aemeasurable_id hc₀ (by decide : (0 : Fin 4) ≠ 1)
      (by decide : c₀ 0 = c₀ 1) (hsing 0) (hsing 1)
  have hc₀_pos : ∀ y : Fin 2, 0 < P.real ((c₀ ∘ V₀) ⁻¹' {y}) := fun y ↦ by
    fin_cases y
    · have hsub : V₀ ⁻¹' {0} ⊆ (c₀ ∘ V₀) ⁻¹' {0} := fun i hi ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply] at hi ⊢
        rw [hi]; decide
      exact (hsing 0).trans_le (measureReal_mono hsub)
    · have hsub : V₀ ⁻¹' {2} ⊆ (c₀ ∘ V₀) ⁻¹' {1} := fun i hi ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply] at hi ⊢
        rw [hi]; decide
      exact (hsing 2).trans_le (measureReal_mono hsub)
  have hloss₁ : IsInformationLosing P (c₀ ∘ V₀) c₁ :=
    isInformationLosing_of_two_pos_fibers hc₀.aemeasurable hc₁ (by decide : (0 : Fin 2) ≠ 1)
      rfl (hc₀_pos 0) (hc₀_pos 1)
  refine ⟨P, V₀, c₀, c₁, Qrv, hP, measurable_id, hc₀, hc₁, hQ, hloss₀, hloss₁,
    multires_entropy_strict_lt hc₀.aemeasurable hc₁ hloss₁,
    multires_entropy_strict_lt aemeasurable_id hc₀ hloss₀,
    multires_mutualInfo_antitone hQ.aemeasurable hc₀.aemeasurable hc₁,
    multires_mutualInfo_antitone hQ.aemeasurable aemeasurable_id hc₀,
    multires_markov_condMutualInfoRVReal_eq_zero hQ.aemeasurable aemeasurable_id hc₀⟩

end ConcreteMultiResWitness

end Papers.arxiv_2603_21564
