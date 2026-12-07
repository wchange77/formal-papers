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

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Kernel.Composition.CompNotation
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.MeasureTheory.MeasurableSpace.List

/-!
# NL-PAC Supervision and Admissibility Channels

This module formalizes the basic channel objects, measurability assumption, target blindness,
constrained first-token verbalization, and disagreement geometry of NL-PAC:

1. **Generative admissibility channel**: label-extraction kernel $V$, prompt template $\Pi$,
   decoded label kernel, prompt-conditioned admissibility score
   $\pi_{\mathrm{LLM}}(y \mid f_{\mathrm{NL}}, x)$, series representation over token strings, and
   the measurability assumption.
2. **Constrained first-token verbalizer channel**: renormalization of raw class-token probabilities
   over declared class tokens $\{v_y\}_{y \in \mathcal{Y}}$.
3. **Justification oracle and decoder**: Markov oracle kernel $g$, deterministic decoder $\rho$,
   observed-label kernel $Q$, one-example law $P_f$, $m$-sample law $P_f^{\otimes m}$,
   fixed-description target blindness, and oracle error rate $\epsilon_g$.
4. **Disagreement pseudometric and class diameter**: $d_P(f_1, f_2) = P(f_1 \neq f_2)$ and
   $\mathrm{diam}_P(\mathcal{G})$.

## Main declarations

- `Papers.arxiv_2607_08961.decodedLabelKernel`,
  `Papers.arxiv_2607_08961.admissibilityScore`,
  `Papers.arxiv_2607_08961.admissibilityScore_eq_tsum`,
  `Papers.arxiv_2607_08961.IsAdmissibilityMeasurable`,
  `Papers.arxiv_2607_08961.isAdmissibilityMeasurable_of_measurable_prompt`: generative label
  decoding probabilities and measurability.
- `Papers.arxiv_2607_08961.exposedFirstTokenScore`,
  `Papers.arxiv_2607_08961.firstTokenVerbalizer`,
  `Papers.arxiv_2607_08961.constrainedFirstTokenScore`,
  `Papers.arxiv_2607_08961.admissibilityScore_firstTokenVerbalizer_eq`: constrained first-token
  verbalizer channel.
- `Papers.arxiv_2607_08961.oracleAtDescription`,
  `Papers.arxiv_2607_08961.observedLabelKernel`,
  `Papers.arxiv_2607_08961.oneExampleLaw`,
  `Papers.arxiv_2607_08961.oracleSampleLaw`,
  `Papers.arxiv_2607_08961.deployed_blindness`,
  `Papers.arxiv_2607_08961.oracleError`: justification oracle, sample law, target blindness,
  and oracle error.
- `Papers.arxiv_2607_08961.disagreement`,
  `Papers.arxiv_2607_08961.disagreement_triangle`,
  `Papers.arxiv_2607_08961.classDiameter`: disagreement pseudometric and class diameter.

## Source correspondence

Corresponds to Section 2.1, Section 2.2 (part), and Appendix C.9 of `arXiv:2607.08961v1`:
- Section 2.1 — `decodedLabelKernel`, `admissibilityScore`,
  `admissibilityScore_eq_tsum`
- `\label{a:measurable}` — `IsAdmissibilityMeasurable`,
  `isAdmissibilityMeasurable_of_measurable_prompt`
- `\label{def:oracle}` — `oracleAtDescription`
- `\label{a:kernel}`, `\label{def:oracle_sample}` — `oracleSampleLaw`,
  `oneExampleLaw_eq_map_compProd`
- `\label{def:decoder}` — `observedLabelKernel`
- `\label{prop:deployed_blindness}` — `deployed_blindness`, `eq_oneExampleLaw_of_ae_eq`,
  `eq_oracleSampleLaw_of_ae_eq`
- Oracle accuracy (`\egora`) — `oracleError`, `oracleError_eq_oneExampleLaw`
- `\label{def:ambiguity_set}` (i), (iii) — `disagreement`, `classDiameter`
- Appendix C.9 — `exposedFirstTokenScore`,
  `firstTokenVerbalizer`, `constrainedFirstTokenScore`,
  `admissibilityScore_firstTokenVerbalizer_eq`

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace Papers.arxiv_2607_08961

private lemma probReal_le_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {s : Set α} :
    μ.real s ≤ 1 :=
  (measureReal_mono (subset_univ s)).trans_eq probReal_univ

private lemma summable_measureReal_singleton {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] :
    Summable (fun a : α ↦ μ.real {a}) := by
  classical
  refine @summable_of_sum_le α (fun a ↦ μ.real {a}) (μ.real Set.univ)
    (fun _ ↦ measureReal_nonneg) fun s ↦ ?_
  have hdisj : (s : Set α).PairwiseDisjoint (fun a : α ↦ ({a} : Set α)) :=
    fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab
  rw [← measureReal_biUnion_finset hdisj (fun a _ ↦ MeasurableSet.of_discrete)]
  exact measureReal_mono (subset_univ _)

/-! ### Generative admissibility channel and measurability -/

section AdmissibilityChannel

/-- The decoded label Markov kernel mapping a token prompt $u \in \mathcal{T}^*$ to its induced
label distribution on $\mathcal{Y}$ under a generative language model and verbalizer kernel. -/
noncomputable def decodedLabelKernel {Tok Y : Type*}
    [MeasurableSpace Tok] [MeasurableSpace Y]
    (llm : Kernel (List Tok) (List Tok)) (verbalizer : Kernel (List Tok) Y) :
    Kernel (List Tok) Y :=
  verbalizer ∘ₖ llm

/-- Definitional unfolding of `decodedLabelKernel`. -/
lemma decodedLabelKernel_def {Tok Y : Type*}
    [MeasurableSpace Tok] [MeasurableSpace Y]
    (llm : Kernel (List Tok) (List Tok)) (verbalizer : Kernel (List Tok) Y) :
    decodedLabelKernel llm verbalizer = verbalizer ∘ₖ llm := rfl

/-- Evaluation of `decodedLabelKernel` on a measurable set of labels. -/
@[simp, grind =]
lemma decodedLabelKernel_apply {Tok Y : Type*}
    [MeasurableSpace Tok] [MeasurableSpace Y]
    (llm : Kernel (List Tok) (List Tok)) (verbalizer : Kernel (List Tok) Y)
    (u : List Tok) {s : Set Y} (hs : MeasurableSet s) :
    decodedLabelKernel llm verbalizer u s = ∫⁻ t, verbalizer t s ∂(llm u) := by
  rw [decodedLabelKernel_def, Kernel.comp_apply' _ _ _ hs]

instance instIsMarkovKernelDecodedLabelKernel {Tok Y : Type*}
    [MeasurableSpace Tok] [MeasurableSpace Y]
    (llm : Kernel (List Tok) (List Tok)) [IsMarkovKernel llm]
    (verbalizer : Kernel (List Tok) Y) [IsMarkovKernel verbalizer] :
    IsMarkovKernel (decodedLabelKernel llm verbalizer) := by
  rw [decodedLabelKernel_def]
  infer_instance

/-- The prompt-conditioned admissibility score $\pi_{\mathrm{LLM}}(y \mid f_{\mathrm{NL}}, x)$
giving the decoded probability of label $y \in \mathcal{Y}$ on prompt $\Pi(f_{\mathrm{NL}}, x)$. -/
noncomputable def admissibilityScore {Tok X Y S_NL : Type*}
    [MeasurableSpace Tok] [MeasurableSpace Y]
    (llm : Kernel (List Tok) (List Tok)) (verbalizer : Kernel (List Tok) Y)
    (prompt : S_NL → X → List Tok) (fNL : S_NL) (y : Y) (x : X) : ℝ :=
  (decodedLabelKernel llm verbalizer (prompt fNL x)).real {y}

/-- Definitional unfolding of `admissibilityScore`. -/
lemma admissibilityScore_def {Tok X Y S_NL : Type*}
    [MeasurableSpace Tok] [MeasurableSpace Y]
    (llm : Kernel (List Tok) (List Tok)) (verbalizer : Kernel (List Tok) Y)
    (prompt : S_NL → X → List Tok) (fNL : S_NL) (y : Y) (x : X) :
    admissibilityScore llm verbalizer prompt fNL y x =
      (decodedLabelKernel llm verbalizer (prompt fNL x)).real {y} := rfl

/-- Admissibility scores are nonnegative. -/
lemma admissibilityScore_nonneg {Tok X Y S_NL : Type*}
    [MeasurableSpace Tok] [MeasurableSpace Y]
    (llm : Kernel (List Tok) (List Tok)) (verbalizer : Kernel (List Tok) Y)
    (prompt : S_NL → X → List Tok) (fNL : S_NL) (y : Y) (x : X) :
    0 ≤ admissibilityScore llm verbalizer prompt fNL y x :=
  measureReal_nonneg

/-- Admissibility scores are at most $1$ when the language model and verbalizer are Markov
kernels. -/
lemma admissibilityScore_le_one {Tok X Y S_NL : Type*}
    [MeasurableSpace Tok] [MeasurableSpace Y]
    (llm : Kernel (List Tok) (List Tok)) [IsMarkovKernel llm]
    (verbalizer : Kernel (List Tok) Y) [IsMarkovKernel verbalizer]
    (prompt : S_NL → X → List Tok) (fNL : S_NL) (y : Y) (x : X) :
    admissibilityScore llm verbalizer prompt fNL y x ≤ 1 :=
  probReal_le_one

/-- For every input $x$, the admissibility scores sum to $1$ over $y \in \mathcal{Y}$. -/
lemma sum_admissibilityScore_eq_one {Tok X Y S_NL : Type*}
    [MeasurableSpace Tok] [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y]
    (llm : Kernel (List Tok) (List Tok)) [IsMarkovKernel llm]
    (verbalizer : Kernel (List Tok) Y) [IsMarkovKernel verbalizer]
    (prompt : S_NL → X → List Tok) (fNL : S_NL) (x : X) :
    ∑ y : Y, admissibilityScore llm verbalizer prompt fNL y x = 1 := by
  classical
  have hdisj : ((Finset.univ : Finset Y) : Set Y).PairwiseDisjoint (fun y : Y ↦ ({y} : Set Y)) :=
    fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab
  have hunion : (⋃ y ∈ (Finset.univ : Finset Y), ({y} : Set Y)) = Set.univ := by
    ext z; simp
  have hsum := measureReal_biUnion_finset hdisj
    (fun y _ ↦ MeasurableSet.singleton y)
    (μ := decodedLabelKernel llm verbalizer (prompt fNL x))
  rw [hunion, probReal_univ] at hsum
  exact hsum.symm

/-- Series expansion of `admissibilityScore` over countable token strings
$s \in \mathcal{T}^*$: $\pi_{\mathrm{LLM}}(y \mid f_{\mathrm{NL}}, x) =
\sum_{s \in \mathcal{T}^*} V(y \mid s)\,\mathrm{LLM}(s \mid \Pi(f_{\mathrm{NL}}, x))$. -/
theorem admissibilityScore_eq_tsum {Tok X Y S_NL : Type*}
    [Countable Tok] [MeasurableSpace Tok] [MeasurableSingletonClass Tok]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (llm : Kernel (List Tok) (List Tok)) [IsMarkovKernel llm]
    (verbalizer : Kernel (List Tok) Y) [IsMarkovKernel verbalizer]
    (prompt : S_NL → X → List Tok) (fNL : S_NL) (y : Y) (x : X) :
    admissibilityScore llm verbalizer prompt fNL y x =
      ∑' s : List Tok, (verbalizer s).real {y} * (llm (prompt fNL x)).real {s} := by
  classical
  let μ := llm (prompt fNL x)
  have hlint : ∫⁻ s, verbalizer s {y} ∂μ =
      ∑' s : List Tok, verbalizer s {y} * μ {s} := by
    rw [lintegral_countable']
  have heq : (decodedLabelKernel llm verbalizer (prompt fNL x)) {y} =
      ∑' s : List Tok, verbalizer s {y} * μ {s} := by
    rw [decodedLabelKernel_apply llm verbalizer (prompt fNL x) (MeasurableSet.singleton y)]
    exact hlint
  rw [admissibilityScore_def, Measure.real_def, heq]
  have hsumm : Summable (fun s : List Tok ↦ (verbalizer s).real {y} * μ.real {s}) := by
    refine Summable.of_nonneg_of_le
      (fun s ↦ mul_nonneg measureReal_nonneg measureReal_nonneg)
      (fun s ↦ mul_le_of_le_one_left measureReal_nonneg probReal_le_one) ?_
    exact summable_measureReal_singleton μ
  have hofReal : (∑' s : List Tok, verbalizer s {y} * μ {s}) =
      ENNReal.ofReal (∑' s : List Tok, (verbalizer s).real {y} * μ.real {s}) := by
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun s ↦ mul_nonneg measureReal_nonneg measureReal_nonneg) hsumm]
    refine tsum_congr fun s ↦ ?_
    rw [Measure.real_def, Measure.real_def,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hofReal, ENNReal.toReal_ofReal (tsum_nonneg fun s ↦
    mul_nonneg measureReal_nonneg measureReal_nonneg)]

/-- Measurability assumption: for every label $y \in \mathcal{Y}$, the admissibility score map
$x \mapsto \pi(y, x)$ is $\mathscr{F}_{\mathcal{X}}$-measurable. -/
def IsAdmissibilityMeasurable {X Y : Type*} [MeasurableSpace X] (π : Y → X → ℝ) : Prop :=
  ∀ y : Y, Measurable (π y)

/-- Definitional unfolding of `IsAdmissibilityMeasurable`. -/
lemma isAdmissibilityMeasurable_def {X Y : Type*} [MeasurableSpace X] (π : Y → X → ℝ) :
    IsAdmissibilityMeasurable π = (∀ y : Y, Measurable (π y)) := rfl

/-- Equivalence characterization of `IsAdmissibilityMeasurable`. -/
@[simp, grind =]
lemma isAdmissibilityMeasurable_iff {X Y : Type*} [MeasurableSpace X] {π : Y → X → ℝ} :
    IsAdmissibilityMeasurable π ↔ ∀ y : Y, Measurable (π y) := Iff.rfl

/-- Whenever the prompt map $x \mapsto \Pi(f_{\mathrm{NL}}, x)$ is measurable into the discrete
space of token strings, the induced admissibility score satisfies `IsAdmissibilityMeasurable`. -/
theorem isAdmissibilityMeasurable_of_measurable_prompt {Tok X Y S_NL : Type*}
    [MeasurableSpace Tok] [MeasurableSpace X]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (llm : Kernel (List Tok) (List Tok))
    (verbalizer : Kernel (List Tok) Y)
    (prompt : S_NL → X → List Tok) (fNL : S_NL)
    (hprompt : Measurable (prompt fNL)) :
    IsAdmissibilityMeasurable (admissibilityScore llm verbalizer prompt fNL) := by
  intro y
  have hk : Measurable (fun u : List Tok ↦ (decodedLabelKernel llm verbalizer u).real {y}) :=
    ((decodedLabelKernel llm verbalizer).measurable_coe (MeasurableSet.singleton y)).ennreal_toReal
  exact hk.comp hprompt

end AdmissibilityChannel

/-! ### Constrained first-token verbalizer channel -/

section ExposedFirstToken

/-- The constrained first-token label probability obtained by renormalizing a token distribution
$q$ over an injective class-token family $\{v_y\}_{y \in \mathcal{Y}}$. -/
noncomputable def exposedFirstTokenScore {Tok Y : Type*} [Fintype Y]
    (v : Y → Tok) (q : Tok → ℝ) (y : Y) : ℝ :=
  q (v y) / ∑ y' : Y, q (v y')

/-- Definitional unfolding of `exposedFirstTokenScore`. -/
lemma exposedFirstTokenScore_def {Tok Y : Type*} [Fintype Y]
    (v : Y → Tok) (q : Tok → ℝ) (y : Y) :
    exposedFirstTokenScore v q y = q (v y) / ∑ y' : Y, q (v y') := rfl

/-- Constrained first-token scores are nonnegative when the token distribution is nonnegative. -/
lemma exposedFirstTokenScore_nonneg {Tok Y : Type*} [Fintype Y]
    (v : Y → Tok) (q : Tok → ℝ) (hq : ∀ t, 0 ≤ q t) (y : Y) :
    0 ≤ exposedFirstTokenScore v q y :=
  div_nonneg (hq (v y)) (Finset.sum_nonneg fun y' _ ↦ hq (v y'))

/-- Constrained first-token scores sum to $1$ whenever the declared class tokens carry positive
total probability mass. -/
lemma sum_exposedFirstTokenScore_eq_one {Tok Y : Type*} [Fintype Y]
    (v : Y → Tok) (q : Tok → ℝ) (hpos : 0 < ∑ y' : Y, q (v y')) :
    ∑ y : Y, exposedFirstTokenScore v q y = 1 := by
  simp only [exposedFirstTokenScore_def, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hpos.ne'

/-- The deterministic verbalizer kernel extracting the leading class token from a string
$s \in \mathcal{T}^*$ when $s$ begins with $v_y$ for a unique $y \in \mathcal{Y}$, and defaulting
to $y_0$ otherwise. -/
noncomputable def firstTokenVerbalizer {Tok Y : Type*}
    [MeasurableSpace Tok] [Countable Tok] [MeasurableSingletonClass Tok]
    [MeasurableSpace Y]
    (v : Y → Tok) (y₀ : Y) : Kernel (List Tok) Y where
  toFun s := by
    classical
    exact Option.elim s.head? (Measure.dirac y₀)
      (fun t ↦ if h : ∃ y : Y, v y = t then Measure.dirac h.choose else Measure.dirac y₀)
  measurable' := Measurable.of_discrete

/-- Definitional unfolding of `firstTokenVerbalizer`. -/
lemma firstTokenVerbalizer_def {Tok Y : Type*}
    [MeasurableSpace Tok] [Countable Tok] [MeasurableSingletonClass Tok]
    [MeasurableSpace Y]
    (v : Y → Tok) (y₀ : Y) (s : List Tok) :
    firstTokenVerbalizer v y₀ s = by
      classical
      exact Option.elim s.head? (Measure.dirac y₀)
        (fun t ↦ if h : ∃ y : Y, v y = t then Measure.dirac h.choose else Measure.dirac y₀) := rfl

instance instIsMarkovKernelFirstTokenVerbalizer {Tok Y : Type*}
    [MeasurableSpace Tok] [Countable Tok] [MeasurableSingletonClass Tok]
    [MeasurableSpace Y]
    (v : Y → Tok) (y₀ : Y) :
    IsMarkovKernel (firstTokenVerbalizer v y₀) where
  isProbabilityMeasure s := by
    classical
    rw [firstTokenVerbalizer_def]
    cases s.head? with
    | none =>
      simp only [Option.elim_none]
      infer_instance
    | some t =>
      simp only [Option.elim_some]
      split_ifs <;> infer_instance

/-- Evaluation of `firstTokenVerbalizer` on a string whose leading token is $v_y$ for an injective
class-token map $v$. -/
lemma firstTokenVerbalizer_apply_head {Tok Y : Type*}
    [MeasurableSpace Tok] [Countable Tok] [MeasurableSingletonClass Tok]
    [MeasurableSpace Y]
    {v : Y → Tok} (hv : Function.Injective v) (y₀ y : Y) {s : List Tok}
    (hs : s.head? = some (v y)) :
    firstTokenVerbalizer v y₀ s = Measure.dirac y := by
  classical
  rw [firstTokenVerbalizer_def, hs, Option.elim_some]
  have hex : ∃ y' : Y, v y' = v y := ⟨y, rfl⟩
  rw [dite_eq_left hex]
  congr 1
  exact hv hex.choose_spec

/-- The declared-label conditional first-token law
$\pi_{\mathrm{LLM}}(y \mid f_{\mathrm{NL}}, x) =
\frac{\Pr(T_1 = v_y \mid u)}{\sum_{y' \in \mathcal{Y}} \Pr(T_1 = v_{y'} \mid u)}$
with $u = \Pi(f_{\mathrm{NL}}, x)$. -/
noncomputable def constrainedFirstTokenScore {Tok X Y S_NL : Type*}
    [MeasurableSpace Tok] [Fintype Y]
    (llm : Kernel (List Tok) (List Tok)) (v : Y → Tok)
    (prompt : S_NL → X → List Tok) (fNL : S_NL) (y : Y) (x : X) : ℝ :=
  (llm (prompt fNL x)).real {s : List Tok | s.head? = some (v y)} /
    ∑ y' : Y, (llm (prompt fNL x)).real {s : List Tok | s.head? = some (v y')}

/-- Definitional unfolding of `constrainedFirstTokenScore`. -/
lemma constrainedFirstTokenScore_def {Tok X Y S_NL : Type*}
    [MeasurableSpace Tok] [Fintype Y]
    (llm : Kernel (List Tok) (List Tok)) (v : Y → Tok)
    (prompt : S_NL → X → List Tok) (fNL : S_NL) (y : Y) (x : X) :
    constrainedFirstTokenScore llm v prompt fNL y x =
      (llm (prompt fNL x)).real {s : List Tok | s.head? = some (v y)} /
        ∑ y' : Y, (llm (prompt fNL x)).real {s : List Tok | s.head? = some (v y')} := rfl

/-- Constrained first-token scores are nonnegative. -/
lemma constrainedFirstTokenScore_nonneg {Tok X Y S_NL : Type*}
    [MeasurableSpace Tok] [Fintype Y]
    (llm : Kernel (List Tok) (List Tok)) (v : Y → Tok)
    (prompt : S_NL → X → List Tok) (fNL : S_NL) (y : Y) (x : X) :
    0 ≤ constrainedFirstTokenScore llm v prompt fNL y x :=
  div_nonneg measureReal_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)

/-- Constrained first-token scores sum to $1$ whenever the declared class tokens have positive
first-token probability mass. -/
lemma sum_constrainedFirstTokenScore_eq_one {Tok X Y S_NL : Type*}
    [MeasurableSpace Tok] [Fintype Y]
    (llm : Kernel (List Tok) (List Tok)) (v : Y → Tok)
    (prompt : S_NL → X → List Tok) (fNL : S_NL) (x : X)
    (hpos : 0 < ∑ y' : Y, (llm (prompt fNL x)).real {s : List Tok | s.head? = some (v y')}) :
    ∑ y : Y, constrainedFirstTokenScore llm v prompt fNL y x = 1 := by
  simp only [constrainedFirstTokenScore_def, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hpos.ne'

/-- When decoding is constrained to continuations starting with declared class tokens
$\{v_y\}_{y \in \mathcal{Y}}$, the general admissibility score under `firstTokenVerbalizer`
coincides identically with `constrainedFirstTokenScore`. -/
theorem admissibilityScore_firstTokenVerbalizer_eq {Tok X Y S_NL : Type*}
    [MeasurableSpace Tok] [Countable Tok] [MeasurableSingletonClass Tok]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y]
    (llm : Kernel (List Tok) (List Tok)) [IsMarkovKernel llm]
    {v : Y → Tok} (hv : Function.Injective v) (y₀ : Y)
    (prompt : S_NL → X → List Tok) (fNL : S_NL) (x : X)
    (hsupp : ∀ᵐ s ∂(llm (prompt fNL x)), ∃ y' : Y, s.head? = some (v y')) (y : Y) :
    admissibilityScore llm (firstTokenVerbalizer v y₀) prompt fNL y x =
      constrainedFirstTokenScore llm v prompt fNL y x := by
  classical
  let μ := llm (prompt fNL x)
  let S : Y → Set (List Tok) := fun y' ↦ {s : List Tok | s.head? = some (v y')}
  have hS_meas : ∀ y', MeasurableSet (S y') := fun _ ↦ MeasurableSet.of_discrete
  have hS_disj : ((Finset.univ : Finset Y) : Set Y).PairwiseDisjoint S := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro s hsa hsb
    have heq : some (v a) = some (v b) := hsa.symm.trans hsb
    exact hab (hv (Option.some.inj heq))
  have hsum_eq : ∑ y' : Y, μ.real (S y') = 1 := by
    have hunion := measureReal_biUnion_finset hS_disj (fun y' _ ↦ hS_meas y') (μ := μ)
    have hcomp : (⋃ y' ∈ (Finset.univ : Finset Y), S y')ᶜ =
        {s : List Tok | ¬ ∃ y' : Y, s.head? = some (v y')} := by
      ext s; simp [S]
    have hnull : μ.real (⋃ y' ∈ (Finset.univ : Finset Y), S y')ᶜ = 0 := by
      rw [hcomp, Measure.real_def, ae_iff.mp hsupp, ENNReal.toReal_zero]
    have htot := measureReal_add_measureReal_compl
      (s := ⋃ y' ∈ (Finset.univ : Finset Y), S y')
      (Finset.measurableSet_biUnion Finset.univ (fun y' _ ↦ hS_meas y')) (μ := μ)
    rw [hnull, add_zero, probReal_univ] at htot
    exact hunion.symm.trans htot
  rw [constrainedFirstTokenScore_def, hsum_eq, div_one]
  have hlint : ∫⁻ s, firstTokenVerbalizer v y₀ s {y} ∂μ = μ (S y) := by
    have hae : (fun s ↦ firstTokenVerbalizer v y₀ s {y}) =ᵐ[μ] (S y).indicator 1 := by
      filter_upwards [hsupp] with s ⟨y', hy'⟩
      rw [firstTokenVerbalizer_apply_head hv y₀ y' hy',
        Measure.dirac_apply' _ (MeasurableSet.singleton y)]
      by_cases hyy' : y = y'
      · subst hyy'
        have hs_mem : s ∈ S y := hy'
        simp [hs_mem]
      · have hs_not : s ∉ S y := by
          intro hmem
          have heq : some (v y) = some (v y') := hmem.symm.trans hy'
          exact hyy' (hv (Option.some.inj heq))
        have hy'_not : y' ∉ ({y} : Set Y) := by simp [Ne.symm hyy']
        rw [indicator_of_notMem hy'_not, indicator_of_notMem hs_not]
    rw [lintegral_congr_ae hae, lintegral_indicator_one (hS_meas y)]
  rw [admissibilityScore_def, Measure.real_def,
    decodedLabelKernel_apply llm (firstTokenVerbalizer v y₀) (prompt fNL x)
      (MeasurableSet.singleton y), hlint, Measure.real_def]

end ExposedFirstToken

/-! ### Justification oracle, decoder, sample laws, and target blindness -/

section SupervisionChannel

/-- Conditioning a justification oracle $g : \mathcal{S}_{\mathrm{NL}} \times \mathcal{X} \to
\mathcal{J}_{\mathrm{NL}}$ on a fixed task description $f_{\mathrm{NL}} \in
\mathcal{S}_{\mathrm{NL}}$ produces a Markov kernel from $\mathcal{X}$ to
$\mathcal{J}_{\mathrm{NL}}$. -/
noncomputable def oracleAtDescription {X S_NL J_NL : Type*}
    [MeasurableSpace X] [MeasurableSpace S_NL] [MeasurableSpace J_NL]
    (g : Kernel (S_NL × X) J_NL) (fNL : S_NL) : Kernel X J_NL :=
  Kernel.comap g (fun x : X ↦ (fNL, x)) (measurable_const.prodMk measurable_id)

/-- Definitional unfolding of `oracleAtDescription`. -/
lemma oracleAtDescription_def {X S_NL J_NL : Type*}
    [MeasurableSpace X] [MeasurableSpace S_NL] [MeasurableSpace J_NL]
    (g : Kernel (S_NL × X) J_NL) (fNL : S_NL) :
    oracleAtDescription g fNL =
      Kernel.comap g (fun x : X ↦ (fNL, x)) (measurable_const.prodMk measurable_id) := rfl

/-- Evaluation of `oracleAtDescription` at an input $x \in \mathcal{X}$. -/
@[simp, grind =]
lemma oracleAtDescription_apply {X S_NL J_NL : Type*}
    [MeasurableSpace X] [MeasurableSpace S_NL] [MeasurableSpace J_NL]
    (g : Kernel (S_NL × X) J_NL) (fNL : S_NL) (x : X) :
    oracleAtDescription g fNL x = g (fNL, x) := rfl

instance instIsMarkovKernelOracleAtDescription {X S_NL J_NL : Type*}
    [MeasurableSpace X] [MeasurableSpace S_NL] [MeasurableSpace J_NL]
    (g : Kernel (S_NL × X) J_NL) [IsMarkovKernel g] (fNL : S_NL) :
    IsMarkovKernel (oracleAtDescription g fNL) := by
  rw [oracleAtDescription_def]
  infer_instance

instance instIsSFiniteKernelOracleAtDescription {X S_NL J_NL : Type*}
    [MeasurableSpace X] [MeasurableSpace S_NL] [MeasurableSpace J_NL]
    (g : Kernel (S_NL × X) J_NL) [IsSFiniteKernel g] (fNL : S_NL) :
    IsSFiniteKernel (oracleAtDescription g fNL) := by
  rw [oracleAtDescription_def]
  infer_instance

/-- The observed-label Markov kernel
$Q(\cdot \mid x) = \mathrm{Law}(\rho(J, x) \mid f_{\mathrm{NL}}, x)$ obtained by pushing
$J \sim g(\cdot \mid f_{\mathrm{NL}}, x)$ through a measurable justification decoder
$\rho : \mathcal{J}_{\mathrm{NL}} \times \mathcal{X} \to \mathcal{Y}$. -/
noncomputable def observedLabelKernel {X Y S_NL J_NL : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S_NL] [MeasurableSpace J_NL]
    (g : Kernel (S_NL × X) J_NL) [IsSFiniteKernel g]
    {ρ : J_NL × X → Y} (hρ : Measurable ρ) (fNL : S_NL) : Kernel X Y where
  toFun x := (oracleAtDescription g fNL x).map (fun j ↦ ρ (j, x))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hmeas : Measurable (fun p : X × J_NL ↦ (p.2, p.1)) :=
      measurable_snd.prodMk measurable_fst
    have hs' : MeasurableSet ((fun p : X × J_NL ↦ ρ (p.2, p.1)) ⁻¹' s) :=
      (hρ.comp hmeas) hs
    have heq : (fun x ↦ ((oracleAtDescription g fNL x).map (fun j ↦ ρ (j, x))) s) =
        fun x ↦ oracleAtDescription g fNL x
          (Prod.mk x ⁻¹' ((fun p : X × J_NL ↦ ρ (p.2, p.1)) ⁻¹' s)) := by
      ext x
      let φ : J_NL → Y := fun j ↦ ρ (j, x)
      have hφ : Measurable φ := hρ.comp (measurable_id.prodMk measurable_const)
      rw [Measure.map_apply hφ hs]
      rfl
    rw [heq]
    exact Kernel.measurable_kernel_prodMk_left hs'

/-- Definitional unfolding of `observedLabelKernel`. -/
lemma observedLabelKernel_def {X Y S_NL J_NL : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S_NL] [MeasurableSpace J_NL]
    (g : Kernel (S_NL × X) J_NL) [IsSFiniteKernel g]
    {ρ : J_NL × X → Y} (hρ : Measurable ρ) (fNL : S_NL) :
    observedLabelKernel g hρ fNL =
      ⟨fun x ↦ (oracleAtDescription g fNL x).map (fun j ↦ ρ (j, x)),
        (observedLabelKernel g hρ fNL).measurable⟩ := rfl

/-- Evaluation of `observedLabelKernel` at an input $x \in \mathcal{X}$. -/
@[simp, grind =]
lemma observedLabelKernel_apply {X Y S_NL J_NL : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S_NL] [MeasurableSpace J_NL]
    (g : Kernel (S_NL × X) J_NL) [IsSFiniteKernel g]
    {ρ : J_NL × X → Y} (hρ : Measurable ρ) (fNL : S_NL) (x : X) :
    observedLabelKernel g hρ fNL x = (g (fNL, x)).map (fun j ↦ ρ (j, x)) := rfl

instance instIsMarkovKernelObservedLabelKernel {X Y S_NL J_NL : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S_NL] [MeasurableSpace J_NL]
    (g : Kernel (S_NL × X) J_NL) [IsMarkovKernel g]
    {ρ : J_NL × X → Y} (hρ : Measurable ρ) (fNL : S_NL) :
    IsMarkovKernel (observedLabelKernel g hρ fNL) where
  isProbabilityMeasure x := by
    rw [observedLabelKernel_apply]
    let φ : J_NL → Y := fun j ↦ ρ (j, x)
    have hφ : Measurable φ := hρ.comp (measurable_id.prodMk measurable_const)
    exact (Measure.isProbabilityMeasure_map_iff (μ := g (fNL, x)) hφ.aemeasurable).mpr
      inferInstance

/-- The single-example observation law $P_1 = \mathrm{Law}(X, \rho(J, X))$ under input
distribution $P$, task description $f_{\mathrm{NL}}$, oracle $g$, and decoder $\rho$. -/
noncomputable def oneExampleLaw {X Y S_NL J_NL : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S_NL] [MeasurableSpace J_NL]
    (P : Measure X) (g : Kernel (S_NL × X) J_NL) [IsSFiniteKernel g]
    {ρ : J_NL × X → Y} (hρ : Measurable ρ) (fNL : S_NL) : Measure (X × Y) :=
  P ⊗ₘ observedLabelKernel g hρ fNL

/-- Definitional unfolding of `oneExampleLaw`. -/
lemma oneExampleLaw_def {X Y S_NL J_NL : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S_NL] [MeasurableSpace J_NL]
    (P : Measure X) (g : Kernel (S_NL × X) J_NL) [IsSFiniteKernel g]
    {ρ : J_NL × X → Y} (hρ : Measurable ρ) (fNL : S_NL) :
    oneExampleLaw P g hρ fNL = P ⊗ₘ observedLabelKernel g hρ fNL := rfl

instance instIsProbabilityMeasureOneExampleLaw {X Y S_NL J_NL : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S_NL] [MeasurableSpace J_NL]
    (P : Measure X) [IsProbabilityMeasure P]
    (g : Kernel (S_NL × X) J_NL) [IsMarkovKernel g]
    {ρ : J_NL × X → Y} (hρ : Measurable ρ) (fNL : S_NL) :
    IsProbabilityMeasure (oneExampleLaw P g hρ fNL) := by
  rw [oneExampleLaw_def]
  infer_instance

/-- The single-example observation law equals the pushforward of the joint input-justification
law $P \otimes g(\cdot \mid f_{\mathrm{NL}}, \cdot)$ under
$(x, j) \mapsto (x, \rho(j, x))$. -/
theorem oneExampleLaw_eq_map_compProd {X Y S_NL J_NL : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S_NL] [MeasurableSpace J_NL]
    (P : Measure X) [IsProbabilityMeasure P]
    (g : Kernel (S_NL × X) J_NL) [IsMarkovKernel g]
    {ρ : J_NL × X → Y} (hρ : Measurable ρ) (fNL : S_NL) :
    oneExampleLaw P g hρ fNL =
      (P ⊗ₘ oracleAtDescription g fNL).map (fun p : X × J_NL ↦ (p.1, ρ (p.2, p.1))) := by
  let dec : X × J_NL → X × Y := fun p ↦ (p.1, ρ (p.2, p.1))
  have hdec : Measurable dec :=
    measurable_fst.prodMk (hρ.comp (measurable_snd.prodMk measurable_fst))
  ext s hs
  rw [oneExampleLaw_def, Measure.compProd_apply hs, Measure.map_apply hdec hs,
    Measure.compProd_apply (hdec hs)]
  refine lintegral_congr fun x ↦ ?_
  let φ : J_NL → Y := fun j ↦ ρ (j, x)
  have hφ : Measurable φ := hρ.comp (measurable_id.prodMk measurable_const)
  rw [observedLabelKernel_apply, Measure.map_apply hφ (measurable_prodMk_left hs)]
  rfl

/-- The $m$-sample i.i.d. oracle-labeled sample law $P^{\otimes m}$ over
$((X_i, \widehat Y_i))_{i=1}^m$. -/
noncomputable def oracleSampleLaw {X Y S_NL J_NL : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S_NL] [MeasurableSpace J_NL]
    (P : Measure X) (g : Kernel (S_NL × X) J_NL) [IsSFiniteKernel g]
    {ρ : J_NL × X → Y} (hρ : Measurable ρ) (fNL : S_NL) (m : ℕ) :
    Measure (Fin m → X × Y) :=
  Measure.pi (fun _ : Fin m ↦ oneExampleLaw P g hρ fNL)

/-- Definitional unfolding of `oracleSampleLaw`. -/
lemma oracleSampleLaw_def {X Y S_NL J_NL : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S_NL] [MeasurableSpace J_NL]
    (P : Measure X) (g : Kernel (S_NL × X) J_NL) [IsSFiniteKernel g]
    {ρ : J_NL × X → Y} (hρ : Measurable ρ) (fNL : S_NL) (m : ℕ) :
    oracleSampleLaw P g hρ fNL m =
      Measure.pi (fun _ : Fin m ↦ oneExampleLaw P g hρ fNL) := rfl

instance instIsProbabilityMeasureOracleSampleLaw {X Y S_NL J_NL : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S_NL] [MeasurableSpace J_NL]
    (P : Measure X) [IsProbabilityMeasure P]
    (g : Kernel (S_NL × X) J_NL) [IsMarkovKernel g]
    {ρ : J_NL × X → Y} (hρ : Measurable ρ) (fNL : S_NL) (m : ℕ) :
    IsProbabilityMeasure (oracleSampleLaw P g hρ fNL m) := by
  rw [oracleSampleLaw_def]
  infer_instance

/-- **Fixed-description target blindness**: when the justification oracle $g$ does not depend on
the operative target $f$, any two candidate targets $f_1, f_2 : \mathcal{X} \to \mathcal{Y}$ induce
the exact same single-example observation law and $m$-sample observation law. -/
theorem deployed_blindness {X Y S_NL J_NL : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S_NL] [MeasurableSpace J_NL]
    (P : Measure X)
    (g : (X → Y) → Kernel (S_NL × X) J_NL) [∀ f, IsMarkovKernel (g f)]
    (hblind : ∀ f₁ f₂ : X → Y, g f₁ = g f₂)
    {ρ : J_NL × X → Y} (hρ : Measurable ρ) (fNL : S_NL)
    (f₁ f₂ : X → Y) (m : ℕ) :
    oneExampleLaw P (g f₁) hρ fNL = oneExampleLaw P (g f₂) hρ fNL ∧
      oracleSampleLaw P (g f₁) hρ fNL m = oracleSampleLaw P (g f₂) hρ fNL m := by
  have hg : g f₁ = g f₂ := hblind f₁ f₂
  refine ⟨?_, ?_⟩
  · rw [oneExampleLaw_def, oneExampleLaw_def]
    congr 1
    ext x s
    simp [hg]
  · rw [oracleSampleLaw_def, oracleSampleLaw_def]
    congr 1
    ext i
    rw [oneExampleLaw_def, oneExampleLaw_def]
    congr 1
    ext x s
    simp [hg]

/-- Unresolved conditional-law criterion: if the decoded conditional label laws under $f_1$ and
$f_2$ agree $P$-almost everywhere, then their single-example observation laws coincide. -/
theorem eq_oneExampleLaw_of_ae_eq {X Y S_NL J_NL : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S_NL] [MeasurableSpace J_NL]
    (P : Measure X)
    (g₁ g₂ : Kernel (S_NL × X) J_NL) [IsMarkovKernel g₁] [IsMarkovKernel g₂]
    {ρ : J_NL × X → Y} (hρ : Measurable ρ) (fNL : S_NL)
    (hae : ∀ᵐ x ∂P, observedLabelKernel g₁ hρ fNL x = observedLabelKernel g₂ hρ fNL x) :
    oneExampleLaw P g₁ hρ fNL = oneExampleLaw P g₂ hρ fNL := by
  rw [oneExampleLaw_def, oneExampleLaw_def]
  exact Measure.compProd_congr hae

/-- Unresolved conditional-law criterion for $m$-sample laws: if the decoded conditional label
laws under $f_1$ and $f_2$ agree $P$-almost everywhere, then their $m$-sample laws coincide. -/
theorem eq_oracleSampleLaw_of_ae_eq {X Y S_NL J_NL : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S_NL] [MeasurableSpace J_NL]
    (P : Measure X)
    (g₁ g₂ : Kernel (S_NL × X) J_NL) [IsMarkovKernel g₁] [IsMarkovKernel g₂]
    {ρ : J_NL × X → Y} (hρ : Measurable ρ) (fNL : S_NL) (m : ℕ)
    (hae : ∀ᵐ x ∂P, observedLabelKernel g₁ hρ fNL x = observedLabelKernel g₂ hρ fNL x) :
    oracleSampleLaw P g₁ hρ fNL m = oracleSampleLaw P g₂ hρ fNL m := by
  rw [oracleSampleLaw_def, oracleSampleLaw_def, eq_oneExampleLaw_of_ae_eq P g₁ g₂ hρ fNL hae]

/-- The oracle error rate
$\epsilon_g := \Pr_{X \sim P,\, J \sim g(\cdot \mid f_{\mathrm{NL}}, X)}[\rho(J, X) \neq f(X)]$
measuring the aggregate disagreement between the decoded oracle label and a target $f$. -/
noncomputable def oracleError {X Y S_NL J_NL : Type*}
    [MeasurableSpace X] [MeasurableSpace S_NL] [MeasurableSpace J_NL]
    (P : Measure X) (g : Kernel (S_NL × X) J_NL) (ρ : J_NL × X → Y)
    (fNL : S_NL) (f : X → Y) : ℝ :=
  (P ⊗ₘ oracleAtDescription g fNL).real {p : X × J_NL | ρ (p.2, p.1) ≠ f p.1}

/-- Definitional unfolding of `oracleError`. -/
lemma oracleError_def {X Y S_NL J_NL : Type*}
    [MeasurableSpace X] [MeasurableSpace S_NL] [MeasurableSpace J_NL]
    (P : Measure X) (g : Kernel (S_NL × X) J_NL) (ρ : J_NL × X → Y)
    (fNL : S_NL) (f : X → Y) :
    oracleError P g ρ fNL f =
      (P ⊗ₘ oracleAtDescription g fNL).real {p : X × J_NL | ρ (p.2, p.1) ≠ f p.1} := rfl

/-- Oracle error rates are nonnegative. -/
lemma oracleError_nonneg {X Y S_NL J_NL : Type*}
    [MeasurableSpace X] [MeasurableSpace S_NL] [MeasurableSpace J_NL]
    (P : Measure X) (g : Kernel (S_NL × X) J_NL) (ρ : J_NL × X → Y)
    (fNL : S_NL) (f : X → Y) :
    0 ≤ oracleError P g ρ fNL f :=
  measureReal_nonneg

/-- Oracle error rates are at most $1$. -/
lemma oracleError_le_one {X Y S_NL J_NL : Type*}
    [MeasurableSpace X] [MeasurableSpace S_NL] [MeasurableSpace J_NL]
    (P : Measure X) [IsProbabilityMeasure P]
    (g : Kernel (S_NL × X) J_NL) [IsMarkovKernel g]
    (ρ : J_NL × X → Y) (fNL : S_NL) (f : X → Y) :
    oracleError P g ρ fNL f ≤ 1 :=
  probReal_le_one

/-- Expression of the oracle error rate directly under the single-example observation law. -/
theorem oracleError_eq_oneExampleLaw {X Y S_NL J_NL : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Finite Y]
    [MeasurableSpace S_NL] [MeasurableSpace J_NL]
    (P : Measure X) [IsProbabilityMeasure P]
    (g : Kernel (S_NL × X) J_NL) [IsMarkovKernel g]
    {ρ : J_NL × X → Y} (hρ : Measurable ρ) (fNL : S_NL)
    {f : X → Y} (hf : Measurable f) :
    oracleError P g ρ fNL f =
      (oneExampleLaw P g hρ fNL).real {q : X × Y | q.2 ≠ f q.1} := by
  cases nonempty_fintype Y
  let dec : X × J_NL → X × Y := fun p ↦ (p.1, ρ (p.2, p.1))
  have hdec : Measurable dec :=
    measurable_fst.prodMk (hρ.comp (measurable_snd.prodMk measurable_fst))
  have hEq : {q : X × Y | q.2 = f q.1} =
      ⋃ y : Y, {q : X × Y | q.2 = y} ∩ {q : X × Y | f q.1 = y} := by
    ext q; simp [eq_comm]
  have hsetEq : MeasurableSet {q : X × Y | q.2 = f q.1} := by
    rw [hEq]
    refine MeasurableSet.iUnion fun y ↦ ?_
    exact (measurable_snd (MeasurableSet.singleton y)).inter
      ((hf.comp measurable_fst) (MeasurableSet.singleton y))
  have hset : MeasurableSet {q : X × Y | q.2 ≠ f q.1} := by
    simpa [Set.compl_ofPred] using hsetEq.compl
  rw [oracleError_def, oneExampleLaw_eq_map_compProd P g hρ fNL,
    map_measureReal_apply hdec hset]
  rfl

end SupervisionChannel

/-! ### Disagreement pseudometric and class diameter -/

section Disagreement

/-- The disagreement pseudometric $d_P(f_1, f_2) := \Pr_{x \sim P}[f_1(x) \neq f_2(x)]$. -/
noncomputable def disagreement {X Y : Type*} [MeasurableSpace X]
    (P : Measure X) (f₁ f₂ : X → Y) : ℝ :=
  P.real {x : X | f₁ x ≠ f₂ x}

/-- Definitional unfolding of `disagreement`. -/
lemma disagreement_def {X Y : Type*} [MeasurableSpace X]
    (P : Measure X) (f₁ f₂ : X → Y) :
    disagreement P f₁ f₂ = P.real {x : X | f₁ x ≠ f₂ x} := rfl

/-- Disagreement is nonnegative. -/
lemma disagreement_nonneg {X Y : Type*} [MeasurableSpace X]
    (P : Measure X) (f₁ f₂ : X → Y) :
    0 ≤ disagreement P f₁ f₂ :=
  measureReal_nonneg

/-- Under a probability measure, disagreement is at most $1$. -/
lemma disagreement_le_one {X Y : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (f₁ f₂ : X → Y) :
    disagreement P f₁ f₂ ≤ 1 :=
  probReal_le_one

/-- Disagreement of a labeling with itself is $0$. -/
@[simp, grind =]
lemma disagreement_self {X Y : Type*} [MeasurableSpace X]
    (P : Measure X) (f : X → Y) :
    disagreement P f f = 0 := by
  simp [disagreement_def]

/-- Disagreement is symmetric. -/
lemma disagreement_comm {X Y : Type*} [MeasurableSpace X]
    (P : Measure X) (f₁ f₂ : X → Y) :
    disagreement P f₁ f₂ = disagreement P f₂ f₁ := by
  simp only [disagreement_def, ne_comm]

/-- Triangle inequality for the disagreement pseudometric. -/
theorem disagreement_triangle {X Y : Type*} [MeasurableSpace X]
    (P : Measure X) [IsFiniteMeasure P] (f₁ f₂ f₃ : X → Y) :
    disagreement P f₁ f₃ ≤ disagreement P f₁ f₂ + disagreement P f₂ f₃ := by
  have hsub : {x : X | f₁ x ≠ f₃ x} ⊆ {x : X | f₁ x ≠ f₂ x} ∪ {x : X | f₂ x ≠ f₃ x} := by
    intro x hx
    by_cases h12 : f₁ x = f₂ x
    · exact Or.inr fun h23 ↦ hx (h12.trans h23)
    · exact Or.inl h12
  rw [disagreement_def, disagreement_def, disagreement_def]
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Almost everywhere equal labelings have zero disagreement. -/
lemma disagreement_eq_zero_of_ae_eq {X Y : Type*} [MeasurableSpace X]
    (P : Measure X) {f₁ f₂ : X → Y} (h : f₁ =ᵐ[P] f₂) :
    disagreement P f₁ f₂ = 0 := by
  rw [disagreement_def, Measure.real_def, ae_iff.mp h, ENNReal.toReal_zero]

/-- Disagreement is invariant under $P$-almost-everywhere equality. -/
lemma disagreement_congr_ae {X Y : Type*} [MeasurableSpace X]
    (P : Measure X) [IsFiniteMeasure P] {f₁ f₂ g₁ g₂ : X → Y}
    (h1 : f₁ =ᵐ[P] g₁) (h2 : f₂ =ᵐ[P] g₂) :
    disagreement P f₁ f₂ = disagreement P g₁ g₂ := by
  have hle1 : disagreement P f₁ f₂ ≤ disagreement P g₁ g₂ := by
    calc disagreement P f₁ f₂
      _ ≤ disagreement P f₁ g₁ + disagreement P g₁ f₂ := disagreement_triangle P f₁ g₁ f₂
      _ ≤ disagreement P f₁ g₁ + (disagreement P g₁ g₂ + disagreement P g₂ f₂) :=
          add_le_add_right (disagreement_triangle P g₁ g₂ f₂) _
      _ = disagreement P g₁ g₂ := by
          rw [disagreement_eq_zero_of_ae_eq P h1,
            disagreement_eq_zero_of_ae_eq P (ae_eq_symm h2), zero_add, add_zero]
  have hle2 : disagreement P g₁ g₂ ≤ disagreement P f₁ f₂ := by
    calc disagreement P g₁ g₂
      _ ≤ disagreement P g₁ f₁ + disagreement P f₁ g₂ := disagreement_triangle P g₁ f₁ g₂
      _ ≤ disagreement P g₁ f₁ + (disagreement P f₁ f₂ + disagreement P f₂ g₂) :=
          add_le_add_right (disagreement_triangle P f₁ f₂ g₂) _
      _ = disagreement P f₁ f₂ := by
          rw [disagreement_eq_zero_of_ae_eq P (ae_eq_symm h1),
            disagreement_eq_zero_of_ae_eq P h2, zero_add, add_zero]
  exact le_antisymm hle1 hle2

/-- The $d_P$-diameter $\mathrm{diam}_P(\mathcal{G}) := \sup_{f_1, f_2 \in \mathcal{G}}
d_P(f_1, f_2)$ of a family $\mathcal{G}$ of labelings (taking value $0$ when
$|\mathcal{G}| \le 1$). -/
noncomputable def classDiameter {X Y : Type*} [MeasurableSpace X]
    (P : Measure X) (G : Set (X → Y)) : ℝ :=
  sSup ((fun p : (X → Y) × (X → Y) ↦ disagreement P p.1 p.2) '' (G ×ˢ G))

/-- Definitional unfolding of `classDiameter`. -/
lemma classDiameter_def {X Y : Type*} [MeasurableSpace X]
    (P : Measure X) (G : Set (X → Y)) :
    classDiameter P G =
      sSup ((fun p : (X → Y) × (X → Y) ↦ disagreement P p.1 p.2) '' (G ×ˢ G)) := rfl

private lemma bddAbove_disagreement_image {X Y : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (G : Set (X → Y)) :
    BddAbove ((fun p : (X → Y) × (X → Y) ↦ disagreement P p.1 p.2) '' (G ×ˢ G)) :=
  ⟨1, fun _ ⟨p, _, hp⟩ ↦ hp ▸ disagreement_le_one P p.1 p.2⟩

/-- Class diameter is nonnegative. -/
lemma classDiameter_nonneg {X Y : Type*} [MeasurableSpace X]
    (P : Measure X) (G : Set (X → Y)) :
    0 ≤ classDiameter P G := by
  rw [classDiameter_def]
  exact Real.sSup_nonneg fun _ ⟨p, _, hp⟩ ↦ hp ▸ disagreement_nonneg P p.1 p.2

/-- Under a probability measure, class diameter is at most $1$. -/
lemma classDiameter_le_one {X Y : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (G : Set (X → Y)) :
    classDiameter P G ≤ 1 := by
  rw [classDiameter_def]
  exact Real.sSup_le (fun _ ⟨p, _, hp⟩ ↦ hp ▸ disagreement_le_one P p.1 p.2) zero_le_one

/-- Every pair in $\mathcal{G}$ has disagreement bounded above by $\mathrm{diam}_P(\mathcal{G})$. -/
lemma disagreement_le_classDiameter {X Y : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    {G : Set (X → Y)} {f₁ f₂ : X → Y} (hf₁ : f₁ ∈ G) (hf₂ : f₂ ∈ G) :
    disagreement P f₁ f₂ ≤ classDiameter P G := by
  rw [classDiameter_def]
  exact le_csSup (bddAbove_disagreement_image P G) ⟨(f₁, f₂), ⟨hf₁, hf₂⟩, rfl⟩

/-- Upper bound criterion for `classDiameter`. -/
lemma classDiameter_le {X Y : Type*} [MeasurableSpace X]
    (P : Measure X) {G : Set (X → Y)} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ f₁ ∈ G, ∀ f₂ ∈ G, disagreement P f₁ f₂ ≤ c) :
    classDiameter P G ≤ c := by
  rw [classDiameter_def]
  exact Real.sSup_le (fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ h p.1 hp.1 p.2 hp.2) hc

/-- Monotonicity of `classDiameter` under set inclusion. -/
lemma classDiameter_mono {X Y : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    {G₁ G₂ : Set (X → Y)} (h : G₁ ⊆ G₂) :
    classDiameter P G₁ ≤ classDiameter P G₂ := by
  refine classDiameter_le P (classDiameter_nonneg P G₂) fun f₁ hf₁ f₂ hf₂ ↦ ?_
  exact disagreement_le_classDiameter P (h hf₁) (h hf₂)

/-- A subsingleton family of labelings has diameter $0$. -/
lemma classDiameter_subsingleton {X Y : Type*} [MeasurableSpace X]
    (P : Measure X) {G : Set (X → Y)} (hG : G.Subsingleton) :
    classDiameter P G = 0 := by
  refine le_antisymm (classDiameter_le P le_rfl fun f₁ hf₁ f₂ hf₂ ↦ ?_)
    (classDiameter_nonneg P G)
  rw [hG hf₁ hf₂, disagreement_self]

end Disagreement

end Papers.arxiv_2607_08961

end
