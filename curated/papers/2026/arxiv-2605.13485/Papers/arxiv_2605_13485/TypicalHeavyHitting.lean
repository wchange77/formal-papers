module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirmehdi Jafari Fesharaki, Mohammadamin
   Rami, Aslan Tchamkerten, "Effective Context in Transformers: An Analysis of Fragmentation and
   Tokenization", arXiv:2605.13485 (v1), https://arxiv.org/abs/2605.13485. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13485.Defs
public import Papers.arxiv_2605_13485.GreedyVocab
public import Papers.arxiv_2605_13485.GreedyTokenizer
public import Papers.arxiv_2605_13485.PredictorTransferBase
public import Papers.arxiv_2605_13485.TokenizationGain
public import Papers.arxiv_2605_13485.TypicalHeavyHittingBase

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Existence of Typical Source-Span Tokenizers (Appendix B)

Formalizes Appendix B of `arXiv:2605.13485v1`
(*Effective Context in Transformers: An Analysis of Fragmentation and Tokenization*), translating
high-probability substring coverage for $\delta$-positive $k$-th order Markov sources into the
typical source-span condition (`IsTypicalSourceSpan`), compression rate bounds, and
effective-context tokenization-gain guarantees, together with a concrete first-order Markov joint
non-vacuity witness built on `boolMarkovKernel` and `boolMarkovLaw` from `TypicalHeavyHittingBase`.

## Main declarations

- `Papers.arxiv_2605_13485.highProbSubstrings`,
  `Papers.arxiv_2605_13485.nextSourceSymbol`,
  `Papers.arxiv_2605_13485.HasTypicalMbetaCoverage`,
  `Papers.arxiv_2605_13485.TypicalLZWCoverage`,
  `Papers.arxiv_2605_13485.IsTypicallyHeavyHitting`,
  `Papers.arxiv_2605_13485.typicalHeavyHitting_of_typicalMbetaCoverage`,
  `Papers.arxiv_2605_13485.exists_typicalHeavyHitting_of_typicalLZWCoverage`.
- `Papers.arxiv_2605_13485.effectiveMinTokenLen`,
  `Papers.arxiv_2605_13485.longTokens_of_typicalHeavyHitting`,
  `Papers.arxiv_2605_13485.targetSpan`,
  `Papers.arxiv_2605_13485.typicalSourceSpan_of_typicalHeavyHitting`,
  `Papers.arxiv_2605_13485.rateBound_of_typicalHeavyHitting`,
  `Papers.arxiv_2605_13485.exists_typicalEffectiveContext`.
- `Papers.arxiv_2605_13485.lenLe3Vocab`,
  `Papers.arxiv_2605_13485.card_token_lenLe3Vocab`,
  `Papers.arxiv_2605_13485.maxTokenLen_lenLe3Vocab`,
  `Papers.arxiv_2605_13485.ae_length_decodeToken_lenLe3Vocab`,
  `Papers.arxiv_2605_13485.hasTypicalMbetaCoverage_lenLe3Vocab`,
  `Papers.arxiv_2605_13485.isTypicalSourceSpan_lenLe3Vocab`,
  `Papers.arxiv_2605_13485.typicalLZWCoverage_lenLe3Vocab`,
  `Papers.arxiv_2605_13485.exists_joint_nonvacuous_effective_context_witness`.

## Source correspondence

In `main.tex` (Appendix B, lines 2128–2751; setup definitions `HasKthOrderMarkovKernel`,
`IsDeltaPositiveKernel`, and `pMax` live in `TypicalHeavyHittingBase.lean`):
- Definition B.1 (`main.tex:2233-2267`): `highProbSubstrings`,
  `nextSourceSymbol`, `HasTypicalMbetaCoverage`.
- Assumption 2 (`main.tex:2275-2287`): `TypicalLZWCoverage`.
- Definition B.2 (`main.tex:2300-2310`): `IsTypicallyHeavyHitting`.
- Lemma B.1 (`main.tex:2312-2389`):
  `typicalHeavyHitting_of_typicalMbetaCoverage`.
- Corollary B.2 (`main.tex:2391-2404`):
  `exists_typicalHeavyHitting_of_typicalLZWCoverage`.
- Lemma B.3 (`main.tex:2411-2464`): `effectiveMinTokenLen`,
  `longTokens_of_typicalHeavyHitting`.
- Lemma B.4 (`main.tex:2466-2567`): `targetSpan`,
  `typicalSourceSpan_of_typicalHeavyHitting`.
- Lemma B.5 (`main.tex:2588-2636`): `rateBound_of_typicalHeavyHitting`.
- Theorem B.6 (`main.tex:2643-2741`):
  `exists_typicalEffectiveContext` (generalized to all `0 < β`, since `β < 1` is only used to
  motivate Assumption 2).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2605_13485

/-! ### 1. High-Probability Substrings, Typical Coverage, and Typical Heavy-Hitting -/

section CoverageAndHeavyHitting

/-- The high-probability substring set `M_β := {t | δ / d ^ β ≤ pMax P t}`. -/
def highProbSubstrings {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {k : ℕ}
    (P : ContextPredictor k 𝒴) (d : ℕ) (β δ : ℝ) (t : List 𝒴) : Prop :=
  δ / (d : ℝ) ^ β ≤ pMax P t

/-- Definitional unfolding of `highProbSubstrings`. -/
lemma highProbSubstrings_def {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {k : ℕ}
    (P : ContextPredictor k 𝒴) (d : ℕ) (β δ : ℝ) (t : List 𝒴) :
    highProbSubstrings P d β δ t = (δ / (d : ℝ) ^ β ≤ pMax P t) := by rfl

@[simp, grind =]
lemma highProbSubstrings_iff {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {k : ℕ}
    {P : ContextPredictor k 𝒴} {d : ℕ} {β δ : ℝ} {t : List 𝒴} :
    highProbSubstrings P d β δ t ↔ δ / (d : ℝ) ^ β ≤ pMax P t := by exact Iff.rfl

/-- Next source symbol `A_0` immediately following `Γ_𝒵(Z_0)` along a token trajectory `z`. -/
def nextSourceSymbol {𝒴 : Type*} {𝒵 : GreedyVocab 𝒴} (z : ℤ → Token 𝒵) : 𝒴 :=
  (decodeToken (z 1)).head (decodeToken_ne_nil (z 1))

/-- Definitional unfolding of `nextSourceSymbol`. -/
lemma nextSourceSymbol_def {𝒴 : Type*} {𝒵 : GreedyVocab 𝒴} (z : ℤ → Token 𝒵) :
    nextSourceSymbol z = (decodeToken (z 1)).head (decodeToken_ne_nil (z 1)) := by rfl

/-- Definition B.1: greedy vocabulary `𝒵` satisfies
`(β, η)`-typical `M_β`-coverage if the stationary probability under `tokenizedLaw Y μ 𝒵` that the
one-symbol continuation `Γ_𝒵(Z_0) A_0` lies in `M_β \ 𝒵` is at most `η`. -/
def HasTypicalMbetaCoverage {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Fintype 𝒴] [Nonempty 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) {k : ℕ} (P : ContextPredictor k 𝒴)
    (d : ℕ) (β δ η : ℝ) (𝒵 : GreedyVocab 𝒴) : Prop :=
  (tokenizedLaw Y μ 𝒵).real
    {z | highProbSubstrings P d β δ (decodeToken (z 0) ++ [nextSourceSymbol z]) ∧
      decodeToken (z 0) ++ [nextSourceSymbol z] ∉ 𝒵.vocab} ≤ η

/-- Definitional unfolding of `HasTypicalMbetaCoverage`. -/
lemma hasTypicalMbetaCoverage_def {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Fintype 𝒴] [Nonempty 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) {k : ℕ} (P : ContextPredictor k 𝒴)
    (d : ℕ) (β δ η : ℝ) (𝒵 : GreedyVocab 𝒴) :
    HasTypicalMbetaCoverage Y μ P d β δ η 𝒵 =
      ((tokenizedLaw Y μ 𝒵).real
        {z | highProbSubstrings P d β δ (decodeToken (z 0) ++ [nextSourceSymbol z]) ∧
          decodeToken (z 0) ++ [nextSourceSymbol z] ∉ 𝒵.vocab} ≤ η) := by rfl

@[simp, grind =]
lemma hasTypicalMbetaCoverage_iff {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Fintype 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} {k : ℕ} {P : ContextPredictor k 𝒴}
    {d : ℕ} {β δ η : ℝ} {𝒵 : GreedyVocab 𝒴} :
    HasTypicalMbetaCoverage Y μ P d β δ η 𝒵 ↔
      (tokenizedLaw Y μ 𝒵).real
        {z | highProbSubstrings P d β δ (decodeToken (z 0) ++ [nextSourceSymbol z]) ∧
          decodeToken (z 0) ++ [nextSourceSymbol z] ∉ 𝒵.vocab} ≤ η := by exact Iff.rfl

/-- Assumption 2 (Typical LZW coverage): a random vocabulary
sequence `𝒵_seq n ω_tr` of budget at most `d` satisfies `(β, η)`-typical `M_β`-coverage with
probability at least `1 - ξ n` under `μ_tr`, where `ξ n → 0`. -/
def TypicalLZWCoverage {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Fintype 𝒴] [Nonempty 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) {k : ℕ} (P : ContextPredictor k 𝒴)
    (d : ℕ) (β δ η : ℝ)
    (Ω_tr : Type*) [MeasurableSpace Ω_tr] (μ_tr : Measure Ω_tr)
    (𝒵_seq : ℕ → Ω_tr → GreedyVocab 𝒴) (ξ : ℕ → ℝ) : Prop :=
  IsProbabilityMeasure μ_tr ∧
    Tendsto ξ atTop (𝓝 0) ∧
    (∀ n ω_tr, Fintype.card (Token (𝒵_seq n ω_tr)) ≤ d) ∧
    (∃ N₀ : ℕ, ∀ n ≥ N₀,
      1 - ξ n ≤ μ_tr.real {ω_tr | HasTypicalMbetaCoverage Y μ P d β δ η (𝒵_seq n ω_tr)})

/-- Definitional unfolding of `TypicalLZWCoverage`. -/
lemma typicalLZWCoverage_def {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Fintype 𝒴] [Nonempty 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) {k : ℕ} (P : ContextPredictor k 𝒴)
    (d : ℕ) (β δ η : ℝ)
    (Ω_tr : Type*) [MeasurableSpace Ω_tr] (μ_tr : Measure Ω_tr)
    (𝒵_seq : ℕ → Ω_tr → GreedyVocab 𝒴) (ξ : ℕ → ℝ) :
    TypicalLZWCoverage Y μ P d β δ η Ω_tr μ_tr 𝒵_seq ξ =
      (IsProbabilityMeasure μ_tr ∧
        Tendsto ξ atTop (𝓝 0) ∧
        (∀ n ω_tr, Fintype.card (Token (𝒵_seq n ω_tr)) ≤ d) ∧
        (∃ N₀ : ℕ, ∀ n ≥ N₀,
          1 - ξ n ≤ μ_tr.real {ω_tr | HasTypicalMbetaCoverage Y μ P d β δ η (𝒵_seq n ω_tr)})) := by
  rfl

@[simp, grind =]
lemma typicalLZWCoverage_iff {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Fintype 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} {k : ℕ} {P : ContextPredictor k 𝒴}
    {d : ℕ} {β δ η : ℝ}
    {Ω_tr : Type*} [MeasurableSpace Ω_tr] {μ_tr : Measure Ω_tr}
    {𝒵_seq : ℕ → Ω_tr → GreedyVocab 𝒴} {ξ : ℕ → ℝ} :
    TypicalLZWCoverage Y μ P d β δ η Ω_tr μ_tr 𝒵_seq ξ ↔
      IsProbabilityMeasure μ_tr ∧
        Tendsto ξ atTop (𝓝 0) ∧
        (∀ n ω_tr, Fintype.card (Token (𝒵_seq n ω_tr)) ≤ d) ∧
        (∃ N₀ : ℕ, ∀ n ≥ N₀,
          1 - ξ n ≤
            μ_tr.real {ω_tr | HasTypicalMbetaCoverage Y μ P d β δ η (𝒵_seq n ω_tr)}) := by
  exact Iff.rfl

/-- Definition B.2: greedy tokenizer `𝒵` is
`(β, η)`-typically heavy-hitting if `Pr[p_max(Γ_𝒵(Z_0)) > d^(-β)] ≤ η`. -/
def IsTypicallyHeavyHitting {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Fintype 𝒴] [Nonempty 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) {k : ℕ} (P : ContextPredictor k 𝒴)
    (d : ℕ) (β η : ℝ) (𝒵 : GreedyVocab 𝒴) : Prop :=
  (tokenizedLaw Y μ 𝒵).real {z | ((d : ℝ) ^ β)⁻¹ < pMax P (decodeToken (z 0))} ≤ η

/-- Definitional unfolding of `IsTypicallyHeavyHitting`. -/
lemma isTypicallyHeavyHitting_def {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Fintype 𝒴] [Nonempty 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) {k : ℕ} (P : ContextPredictor k 𝒴)
    (d : ℕ) (β η : ℝ) (𝒵 : GreedyVocab 𝒴) :
    IsTypicallyHeavyHitting Y μ P d β η 𝒵 =
      ((tokenizedLaw Y μ 𝒵).real {z | ((d : ℝ) ^ β)⁻¹ < pMax P (decodeToken (z 0))} ≤ η) := by
  rfl

@[simp, grind =]
lemma isTypicallyHeavyHitting_iff {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Fintype 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} {k : ℕ} {P : ContextPredictor k 𝒴}
    {d : ℕ} {β η : ℝ} {𝒵 : GreedyVocab 𝒴} :
    IsTypicallyHeavyHitting Y μ P d β η 𝒵 ↔
      (tokenizedLaw Y μ 𝒵).real {z | ((d : ℝ) ^ β)⁻¹ < pMax P (decodeToken (z 0))} ≤ η := by
  exact Iff.rfl

/-- **Lemma B.1**: under `IsDeltaPositiveKernel P δ`,
`(β, η)`-typical `M_β`-coverage implies `(β, η)`-typical heavy-hitting. -/
theorem typicalHeavyHitting_of_typicalMbetaCoverage {Ω 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] [Fintype 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : ∀ i, AEMeasurable (Y i) μ) {k : ℕ} {P : ContextPredictor k 𝒴} {d : ℕ}
    {β δ η : ℝ} (hP : IsDeltaPositiveKernel P δ) {𝒵 : GreedyVocab 𝒴}
    (hcov : HasTypicalMbetaCoverage Y μ P d β δ η 𝒵) :
    IsTypicallyHeavyHitting Y μ P d β η 𝒵 := by
  rw [isTypicallyHeavyHitting_iff]
  rw [hasTypicalMbetaCoverage_iff] at hcov
  set ν := tokenizedLaw Y μ 𝒵
  let A : Set (ℤ → Token 𝒵) := {z | ((d : ℝ) ^ β)⁻¹ < pMax P (decodeToken (z 0))}
  let B : Set (ℤ → Token 𝒵) :=
    {z | highProbSubstrings P d β δ (decodeToken (z 0) ++ [nextSourceSymbol z]) ∧
      decodeToken (z 0) ++ [nextSourceSymbol z] ∉ 𝒵.vocab}
  have hae : ∀ᵐ z ∂ν, z ∈ A → z ∈ B := by
    filter_upwards [ae_isGreedyAdjacent_tokenizedLaw hY 𝒵] with z hadj hzA
    refine ⟨?_, ?_⟩
    · rw [highProbSubstrings_iff, div_eq_mul_inv]
      have h1 : δ * ((d : ℝ) ^ β)⁻¹ < δ * pMax P (decodeToken (z 0)) :=
        mul_lt_mul_of_pos_left hzA hP.pos
      exact (h1.trans_le (le_pMax_append_singleton hP (decodeToken (z 0)) (nextSourceSymbol z))).le
    · exact (isGreedyAdjacent_def 𝒵 (z 0) (z 1)).mp (hadj 0)
  have hle : ν A ≤ ν B := measure_mono_ae hae
  exact (ENNReal.toReal_mono (measure_ne_top ν B) hle).trans hcov

/-- **Corollary B.2**: under $\delta$-positivity and
typical LZW coverage, for all sufficiently large `n`, `𝒵_seq n ω_tr` is `(β, η)`-typically
heavy-hitting with `μ_tr`-probability at least `1 - ξ n`. -/
theorem exists_typicalHeavyHitting_of_typicalLZWCoverage {Ω 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] [Fintype 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : ∀ i, AEMeasurable (Y i) μ) {k : ℕ} {P : ContextPredictor k 𝒴} {d : ℕ}
    {β δ η : ℝ} (hP : IsDeltaPositiveKernel P δ)
    {Ω_tr : Type*} [MeasurableSpace Ω_tr] {μ_tr : Measure Ω_tr}
    {𝒵_seq : ℕ → Ω_tr → GreedyVocab 𝒴} {ξ : ℕ → ℝ}
    (hcov : TypicalLZWCoverage Y μ P d β δ η Ω_tr μ_tr 𝒵_seq ξ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      1 - ξ n ≤ μ_tr.real {ω_tr | IsTypicallyHeavyHitting Y μ P d β η (𝒵_seq n ω_tr)} := by
  have _ : IsProbabilityMeasure μ_tr := hcov.1
  obtain ⟨N₀, hN₀⟩ := hcov.2.2.2
  refine ⟨N₀, fun n hn ↦ (hN₀ n hn).trans (measureReal_mono fun ω_tr hω ↦ ?_)⟩
  exact typicalHeavyHitting_of_typicalMbetaCoverage hY hP hω

end CoverageAndHeavyHitting

/-! ### 2. Token Length, Source Span, Rate Bounds, and Effective Context -/

section SpanRateAndEffectiveContext

private lemma integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_fun s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Effective minimum heavy-hitting token length `ℓ_d := (β * log₂ d) / log₂(1 / δ)`. -/
def effectiveMinTokenLen (d : ℕ) (β δ : ℝ) : ℝ :=
  (β * Real.logb 2 d) / Real.logb 2 (1 / δ)

/-- Definitional unfolding of `effectiveMinTokenLen`. -/
lemma effectiveMinTokenLen_def (d : ℕ) (β δ : ℝ) :
    effectiveMinTokenLen d β δ = (β * Real.logb 2 d) / Real.logb 2 (1 / δ) := by rfl

lemma effectiveMinTokenLen_nonneg {d : ℕ} {β δ : ℝ} (hd : 1 ≤ d) (hβ : 0 ≤ β)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) : 0 ≤ effectiveMinTokenLen d β δ := by
  have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hnum : 0 ≤ β * Real.logb 2 d := mul_nonneg hβ (Real.logb_nonneg (by norm_num) hd_ge)
  have hden : 0 < Real.logb 2 (1 / δ) := Real.logb_pos (by norm_num) (one_lt_one_div hδ₀ hδ₁)
  exact div_nonneg hnum hden.le

lemma effectiveMinTokenLen_pos {d : ℕ} {β δ : ℝ} (hd : 2 ≤ d) (hβ : 0 < β)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) : 0 < effectiveMinTokenLen d β δ := by
  have hd_gt : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hnum : 0 < β * Real.logb 2 d := mul_pos hβ (Real.logb_pos (by norm_num) hd_gt)
  have hden : 0 < Real.logb 2 (1 / δ) := Real.logb_pos (by norm_num) (one_lt_one_div hδ₀ hδ₁)
  exact div_pos hnum hden

/-- **Lemma B.3**: if `𝒵` is `(β, η)`-typically heavy-hitting with
respect to a $\delta$-positive kernel `P` (`δ < 1`, `1 ≤ d`), then
`Pr[|Γ_𝒵(Z_0)| < ℓ_d] ≤ η`. -/
theorem longTokens_of_typicalHeavyHitting {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Fintype 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} {k : ℕ} {P : ContextPredictor k 𝒴} {d : ℕ}
    {β δ η : ℝ} (hd : 1 ≤ d) (hP : IsDeltaPositiveKernel P δ) (hδ₁ : δ < 1)
    {𝒵 : GreedyVocab 𝒴} (hhh : IsTypicallyHeavyHitting Y μ P d β η 𝒵) :
    (tokenizedLaw Y μ 𝒵).real
      {z | ((decodeToken (z 0)).length : ℝ) < effectiveMinTokenLen d β δ} ≤ η := by
  rw [isTypicallyHeavyHitting_iff] at hhh
  refine (measureReal_mono (μ := tokenizedLaw Y μ 𝒵) fun z hz ↦ ?_).trans hhh
  change ((d : ℝ) ^ β)⁻¹ < pMax P (decodeToken (z 0))
  by_contra! hle
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hpow : δ ^ (decodeToken (z 0)).length ≤ ((d : ℝ) ^ β)⁻¹ :=
    (pow_le_pMax_of_isDeltaPositive hP (decodeToken (z 0))).trans hle
  have hlog : Real.log (δ ^ (decodeToken (z 0)).length) ≤ Real.log (((d : ℝ) ^ β)⁻¹) :=
    Real.log_le_log (pow_pos hP.pos _) hpow
  rw [Real.log_pow, Real.log_inv, Real.log_rpow hd_pos] at hlog
  have hlog_neg : β * Real.log d ≤ ((decodeToken (z 0)).length : ℝ) * Real.log (1 / δ) := by
    rw [one_div, Real.log_inv]
    linarith
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb : β * Real.logb 2 d ≤ ((decodeToken (z 0)).length : ℝ) * Real.logb 2 (1 / δ) := by
    simp only [Real.logb, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hlog_neg hlog2.le
  have hden_pos : 0 < Real.logb 2 (1 / δ) :=
    Real.logb_pos (by norm_num) (one_lt_one_div hP.pos hδ₁)
  have hlen : effectiveMinTokenLen d β δ ≤ ((decodeToken (z 0)).length : ℝ) :=
    (div_le_iff₀ hden_pos).mpr hlogb
  have hz_lt : ((decodeToken (z 0)).length : ℝ) < effectiveMinTokenLen d β δ := hz
  linarith

/-- Target effective source span `w_d := ⌊(3 / 4) * w * ℓ_d⌋₊`. -/
def targetSpan (w d : ℕ) (β δ : ℝ) : ℕ :=
  Nat.floor ((3 / 4 : ℝ) * w * effectiveMinTokenLen d β δ)

/-- Definitional unfolding of `targetSpan`. -/
lemma targetSpan_def (w d : ℕ) (β δ : ℝ) :
    targetSpan w d β δ = Nat.floor ((3 / 4 : ℝ) * w * effectiveMinTokenLen d β δ) := by rfl

/-- **Lemma B.4**: for `w ≥ 1`, `β ≥ 0`, `d ≥ 1`, and `δ < 1`,
every `(β, η)`-typically heavy-hitting greedy tokenizer `𝒵` is `(4 * η, w, targetSpan w d β δ)`-
typical. -/
theorem typicalSourceSpan_of_typicalHeavyHitting {Ω 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] [Fintype 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} {k : ℕ} {P : ContextPredictor k 𝒴} {w d : ℕ}
    {β δ η : ℝ} (hw : 1 ≤ w) (hβ : 0 ≤ β) (hd : 1 ≤ d)
    (hP : IsDeltaPositiveKernel P δ) (hδ₁ : δ < 1) {𝒵 : GreedyVocab 𝒴}
    (hhh : IsTypicallyHeavyHitting Y μ P d β η 𝒵) :
    IsTypicalSourceSpan Y μ 𝒵 (4 * η) w (targetSpan w d β δ) := by
  rw [isTypicalSourceSpan_iff]
  set ν := tokenizedLaw Y μ 𝒵
  set ℓ_d := effectiveMinTokenLen d β δ
  have hℓ_nn : 0 ≤ ℓ_d := effectiveMinTokenLen_nonneg hd hβ hP.pos hδ₁
  let badAt : Fin w → (ℤ → Token 𝒵) → ℝ := fun j z ↦
    if ((decodeToken (z (-(w : ℤ) + j.1))).length : ℝ) < ℓ_d then 1 else 0
  let B : (ℤ → Token 𝒵) → ℝ := fun z ↦ ∑ j : Fin w, badAt j z
  have hbad_meas : ∀ j : Fin w, Measurable (badAt j) := fun j ↦
    (Measurable.of_discrete (α := Token 𝒵)
      (f := fun t : Token 𝒵 ↦ if ((decodeToken t).length : ℝ) < ℓ_d then (1 : ℝ) else 0)).comp
      (measurable_pi_apply (-(w : ℤ) + j.1))
  have hbad_int : ∀ j : Fin w, Integrable (badAt j) ν := fun j ↦
    Integrable.of_bound (hbad_meas j).aestronglyMeasurable 1 (ae_of_all ν fun z ↦ by
      dsimp only [badAt]; split_ifs <;> simp)
  have hB_meas : Measurable B := Finset.measurable_sum Finset.univ fun j _ ↦ hbad_meas j
  have hB_int : Integrable B ν := integrable_finset_sum_fun Finset.univ fun j _ ↦ hbad_int j
  have hB_nn : ∀ z, 0 ≤ B z := fun z ↦
    Finset.sum_nonneg fun j _ ↦ by dsimp only [badAt]; split_ifs <;> norm_num
  have hint_bad : ∀ j : Fin w, ∫ z, badAt j z ∂ν ≤ η := fun j ↦ by
    have hstat := isTwoSidedStationary_tokenizedCoord Y μ 𝒵
    have hid := hstat.identDistrib_apply (-(w : ℤ) + j.1) 0
    let g : Token 𝒵 → ℝ := fun t ↦ if ((decodeToken t).length : ℝ) < ℓ_d then 1 else 0
    have heq : ∫ z, badAt j z ∂ν = ∫ z, g (z 0) ∂ν :=
      (hid.comp (Measurable.of_discrete (f := g))).integral_eq
    have hset : (fun z : ℤ → Token 𝒵 ↦ g (z 0)) =
        ({z : ℤ → Token 𝒵 | ((decodeToken (z 0)).length : ℝ) < ℓ_d}).indicator 1 := by
      ext z
      dsimp only [g, Set.indicator, Pi.one_apply, Set.mem_ofPred_eq]
    have hm0 : MeasurableSet {z : ℤ → Token 𝒵 | ((decodeToken (z 0)).length : ℝ) < ℓ_d} := by
      change MeasurableSet
        ((fun z : ℤ → Token 𝒵 ↦ z 0) ⁻¹' {t : Token 𝒵 | ((decodeToken t).length : ℝ) < ℓ_d})
      exact (Set.toFinite _).measurableSet.preimage (measurable_pi_apply 0)
    rw [heq, hset, integral_indicator_one hm0]
    exact longTokens_of_typicalHeavyHitting hd hP hδ₁ hhh
  have hint_B : ∫ z, B z ∂ν ≤ (w : ℝ) * η := by
    rw [integral_finset_sum_fun Finset.univ fun j _ ↦ hbad_int j]
    calc ∑ j : Fin w, ∫ z, badAt j z ∂ν
        ≤ ∑ _j : Fin w, η := Finset.sum_le_sum fun j _ ↦ hint_bad j
      _ = (w : ℝ) * η := by simp
  have hsub : {z : ℤ → Token 𝒵 |
        sourceSpan (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w z)) < targetSpan w d β δ} ⊆
      {z : ℤ → Token 𝒵 | (w : ℝ) / 4 < B z} := by
    intro z hz
    change (w : ℝ) / 4 < B z
    by_contra! hBz
    have hspan_eq : (sourceSpan (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w z)) : ℝ) =
        ∑ j : Fin w, ((decodeToken (z (-(w : ℤ) + j.1))).length : ℝ) := by
      rw [sourceSpan_eq_sum]
      push_cast
      refine Finset.sum_equiv (finCongr (List.length_ofFn)) (fun _ ↦ by simp) fun j _ ↦ ?_
      simp [pastWindow_apply]
    have hpt : ∀ j : Fin w, ℓ_d * (1 - badAt j z) ≤
        ((decodeToken (z (-(w : ℤ) + j.1))).length : ℝ) := fun j ↦ by
      dsimp only [badAt]
      split_ifs with hlt
      · simp [Nat.cast_nonneg]
      · simp only [sub_zero, mul_one]
        exact not_lt.mp hlt
    have hsum_lb : ((w : ℝ) - B z) * ℓ_d ≤
        (sourceSpan (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w z)) : ℝ) := by
      have hid : ((w : ℝ) - B z) * ℓ_d = ∑ j : Fin w, ℓ_d * (1 - badAt j z) := by
        dsimp only [B]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, mul_one, mul_comm]
      rw [hid, hspan_eq]
      exact Finset.sum_le_sum fun j _ ↦ hpt j
    have hge_floor : (targetSpan w d β δ : ℝ) ≤ (3 / 4 : ℝ) * w * ℓ_d := by
      rw [targetSpan_def]
      exact Nat.floor_le (by positivity)
    have hge_34 : (3 / 4 : ℝ) * w * ℓ_d ≤ ((w : ℝ) - B z) * ℓ_d := by
      have hsub_ge : (3 / 4 : ℝ) * w ≤ (w : ℝ) - B z := by linarith
      exact mul_le_mul_of_nonneg_right hsub_ge hℓ_nn
    have hle_nat : targetSpan w d β δ ≤
        sourceSpan (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w z)) := by
      exact_mod_cast hge_floor.trans (hge_34.trans hsum_lb)
    exact absurd hz (not_lt.mpr hle_nat)
  let A : Set (ℤ → Token 𝒵) := {z : ℤ → Token 𝒵 | (w : ℝ) / 4 < B z}
  have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hB_meas
  have hw4_pos : (0 : ℝ) < (w : ℝ) / 4 := by
    have hw_pos : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
    linarith
  have hmarkov : ((w : ℝ) / 4) * ν.real A ≤ (w : ℝ) * η := by
    calc ((w : ℝ) / 4) * ν.real A
        = ∫ _z in A, (w : ℝ) / 4 ∂ν := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ z in A, B z ∂ν :=
            setIntegral_mono_on (integrableOn_const (C := (w : ℝ) / 4)) hB_int.integrableOn
              hA_meas fun z hz ↦ (show (w : ℝ) / 4 < B z from hz).le
      _ ≤ ∫ z, B z ∂ν := setIntegral_le_integral hB_int (ae_of_all ν hB_nn)
      _ ≤ (w : ℝ) * η := hint_B
  have hA_le : ν.real A ≤ 4 * η := by
    have hdiv := (le_div_iff₀' hw4_pos).mpr hmarkov
    have h4 : ((w : ℝ) * η) / ((w : ℝ) / 4) = 4 * η := by
      have hw_ne : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hw_ne]
    rwa [h4] at hdiv
  exact (measureReal_mono hsub).trans hA_le

private lemma integrable_decodeToken_length {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (𝒵 : GreedyVocab 𝒴) :
    Integrable (fun z : ℤ → Token 𝒵 ↦ ((decodeToken (z 0)).length : ℝ))
      (tokenizedLaw Y μ 𝒵) := by
  have hm : Measurable (fun z : ℤ → Token 𝒵 ↦ ((decodeToken (z 0)).length : ℝ)) :=
    (Measurable.of_discrete (f := fun t : Token 𝒵 ↦ ((decodeToken t).length : ℝ))).comp
      (measurable_pi_apply 0)
  refine Integrable.of_bound hm.aestronglyMeasurable (maxTokenLen 𝒵 : ℝ) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast length_decodeToken_le_maxTokenLen (z 0)

/-- **Lemma B.5**: if `𝒵` is `(β, η)`-typically heavy-hitting with
`Fintype.card (Token 𝒵) ≤ d`, `0 < β`, `0 ≤ η ≤ 1`, and `2 ≤ Fintype.card 𝒴`, then
`α_𝒵 ≥ (1 - η) * ℓ_d + η` and `R_𝒵 ≤ log₂ d / (((1 - η) * ℓ_d + η) * log₂ |𝒴|)`. -/
theorem rateBound_of_typicalHeavyHitting {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Fintype 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} {k : ℕ} {P : ContextPredictor k 𝒴} {d : ℕ}
    {β δ η : ℝ} (hβ : 0 < β) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (hcard : 2 ≤ Fintype.card 𝒴) {𝒵 : GreedyVocab 𝒴} (hd : Fintype.card (Token 𝒵) ≤ d)
    (hP : IsDeltaPositiveKernel P δ) (hhh : IsTypicallyHeavyHitting Y μ P d β η 𝒵) :
    ((1 - η) * effectiveMinTokenLen d β δ + η ≤ expectedTokenLen Y μ 𝒵) ∧
      compressionRate Y μ 𝒵 ≤
        Real.logb 2 d /
          (((1 - η) * effectiveMinTokenLen d β δ + η) * Real.logb 2 (Fintype.card 𝒴)) := by
  have hYZ : Fintype.card 𝒴 ≤ Fintype.card (Token 𝒵) :=
    Fintype.card_le_of_injective (singletonToken 𝒵) (singletonToken_injective 𝒵)
  have hd2 : 2 ≤ d := hcard.trans (hYZ.trans hd)
  have hd1 : 1 ≤ d := by omega
  have hδ1 : δ < 1 := hP.lt_one hcard
  set ℓ_d := effectiveMinTokenLen d β δ
  have hℓ_pos : 0 < ℓ_d := effectiveMinTokenLen_pos hd2 hβ hP.pos hδ1
  have hα : (1 - η) * ℓ_d + η ≤ expectedTokenLen Y μ 𝒵 := by
    by_cases hℓ1 : ℓ_d ≤ 1
    · have hle1 : (1 - η) * ℓ_d + η ≤ 1 := by
        nlinarith [mul_le_mul_of_nonneg_left hℓ1 (sub_nonneg.mpr hη₁)]
      exact hle1.trans (one_le_expectedTokenLen Y μ 𝒵)
    · have h1ℓ : 1 ≤ ℓ_d := (not_le.mp hℓ1).le
      set ν := tokenizedLaw Y μ 𝒵
      let G : Set (ℤ → Token 𝒵) := {z | ℓ_d ≤ ((decodeToken (z 0)).length : ℝ)}
      have hG_meas : MeasurableSet G := by
        change MeasurableSet
          ((fun z : ℤ → Token 𝒵 ↦ z 0) ⁻¹' {t : Token 𝒵 | ℓ_d ≤ ((decodeToken t).length : ℝ)})
        exact (Set.toFinite _).measurableSet.preimage (measurable_pi_apply 0)
      have hG_compl : Gᶜ = {z : ℤ → Token 𝒵 | ((decodeToken (z 0)).length : ℝ) < ℓ_d} := by
        ext z; simp [G]
      have hbad : ν.real Gᶜ ≤ η := by
        rw [hG_compl]
        exact longTokens_of_typicalHeavyHitting hd1 hP hδ1 hhh
      have hG_prob : 1 - η ≤ ν.real G := by
        have hcomp := measureReal_compl (μ := ν) hG_meas
        have huniv : ν.real Set.univ = 1 := by
          rw [Measure.real_def, measure_univ, ENNReal.toReal_one]
        linarith
      let f : (ℤ → Token 𝒵) → ℝ := fun z ↦ 1 + (ℓ_d - 1) * G.indicator (fun _ ↦ 1) z
      have hf_int : Integrable f ν :=
        (integrable_const 1).add (((integrable_const (1 : ℝ)).indicator hG_meas).const_mul _)
      have hpt : ∀ z : ℤ → Token 𝒵, f z ≤ ((decodeToken (z 0)).length : ℝ) := fun z ↦ by
        dsimp only [f]
        by_cases hz : z ∈ G
        · simp only [Set.indicator_of_mem hz, mul_one, add_sub_cancel]
          exact hz
        · simp only [Set.indicator_of_notMem hz, mul_zero, add_zero]
          exact_mod_cast one_le_length_decodeToken (z 0)
      have hint_f : ∫ z, f z ∂ν = 1 + (ℓ_d - 1) * ν.real G := by
        dsimp only [f]
        rw [integral_add (integrable_const 1)
            (((integrable_const (1 : ℝ)).indicator hG_meas).const_mul _),
          integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
          one_mul, integral_const_mul, integral_indicator hG_meas, setIntegral_const,
          smul_eq_mul, mul_one]
      have hmono : ∫ z, f z ∂ν ≤ expectedTokenLen Y μ 𝒵 := by
        rw [expectedTokenLen_def]
        exact integral_mono hf_int (integrable_decodeToken_length Y μ 𝒵) hpt
      rw [hint_f] at hmono
      have hlin : (1 - η) * ℓ_d + η ≤ 1 + (ℓ_d - 1) * ν.real G := by
        have hmul := mul_le_mul_of_nonneg_left hG_prob (sub_nonneg.mpr h1ℓ)
        linarith
      exact hlin.trans hmono
  refine ⟨hα, ?_⟩
  have hden_pos : 0 < (1 - η) * ℓ_d + η := by
    rcases hη₀.eq_or_lt with rfl | hη_pos
    · simpa using hℓ_pos
    · have hnn : 0 ≤ (1 - η) * ℓ_d := mul_nonneg (sub_nonneg.mpr hη₁) hℓ_pos.le
      linarith
  have hlogY_pos : 0 < Real.logb 2 (Fintype.card 𝒴) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < Fintype.card 𝒴))
  have hcardZ_pos : (0 : ℝ) < Fintype.card (Token 𝒵) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hcardZ_ge1 : (1 : ℝ) ≤ Fintype.card (Token 𝒵) :=
    by exact_mod_cast Fintype.card_pos (α := Token 𝒵)
  have hnum_le : Real.logb 2 (Fintype.card (Token 𝒵)) ≤ Real.logb 2 d :=
    Real.logb_le_logb_of_le (by norm_num) hcardZ_pos (by exact_mod_cast hd)
  have hnum_nn : 0 ≤ Real.logb 2 (Fintype.card (Token 𝒵)) :=
    Real.logb_nonneg (by norm_num) hcardZ_ge1
  rw [compressionRate_def]
  exact div_le_div₀ (hnum_nn.trans hnum_le) hnum_le (mul_pos hden_pos hlogY_pos)
    (mul_le_mul_of_nonneg_right hα hlogY_pos.le)

/-- **Theorem B.6 (Existence of tokenizers with typical effective context)**: combining
`TypicalLZWCoverage`, `IsDeltaPositiveKernel`,
`typicalSourceSpan_of_typicalHeavyHitting`, `rateBound_of_typicalHeavyHitting`, and
`tokenization_gain`, for `n ≥ N₀` with `μ_tr`-probability at least `1 - ξ n`, the learned greedy
tokenizer `𝒵 = 𝒵_seq n ω_tr` satisfies the `(4 * η, w, w_d)`-typical source-span condition, the
compression-rate upper bound, and both tokenized log-loss bounds relative to `ℒ_Y(w_d)`. -/
theorem exists_typicalEffectiveContext {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Fintype 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : IsTwoSidedStationary Y μ) (hcard : 2 ≤ Fintype.card 𝒴)
    {k : ℕ} {P : ContextPredictor k 𝒴} {d w : ℕ} {β δ η : ℝ}
    (hP : IsDeltaPositiveKernel P δ) (hβ : 0 < β) (hw : 1 ≤ w)
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1 / 4)
    {Ω_tr : Type*} [MeasurableSpace Ω_tr] {μ_tr : Measure Ω_tr}
    {𝒵_seq : ℕ → Ω_tr → GreedyVocab 𝒴} {ξ : ℕ → ℝ}
    (hcov : TypicalLZWCoverage Y μ P d β δ η Ω_tr μ_tr 𝒵_seq ξ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      1 - ξ n ≤ μ_tr.real {ω_tr |
        let 𝒵 := 𝒵_seq n ω_tr
        IsTypicalSourceSpan Y μ 𝒵 (4 * η) w (targetSpan w d β δ) ∧
        compressionRate Y μ 𝒵 ≤
          Real.logb 2 d / (((1 - η) * effectiveMinTokenLen d β δ + η) *
            Real.logb 2 (Fintype.card 𝒴)) ∧
        optimalTokLoss Y μ 𝒵 w ≤
          optimalSourceLoss Y μ (targetSpan w d β δ) +
            4 * η * compressionRate Y μ 𝒵 * Real.logb 2 (Fintype.card 𝒴) ∧
        optimalTokLoss Y μ 𝒵 w ≤
          optimalSourceLoss Y μ (targetSpan w d β δ) +
            4 * η * (Real.logb 2 d / ((1 - η) * effectiveMinTokenLen d β δ + η))} := by
  have _ : IsProbabilityMeasure μ_tr := hcov.1
  obtain ⟨N₀, hN₀⟩ := hcov.2.2.2
  have hδ₁ : δ < 1 := hP.lt_one hcard
  have hη_le1 : η ≤ 1 := hη₁.trans (by norm_num)
  have hlogY_pos : 0 < Real.logb 2 (Fintype.card 𝒴) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < Fintype.card 𝒴))
  refine ⟨N₀, fun n hn ↦ (hN₀ n hn).trans (measureReal_mono fun ω_tr hω ↦ ?_)⟩
  set 𝒵 := 𝒵_seq n ω_tr
  have hhh : IsTypicallyHeavyHitting Y μ P d β η 𝒵 :=
    typicalHeavyHitting_of_typicalMbetaCoverage hY.aemeasurable hP hω
  have hd : Fintype.card (Token 𝒵) ≤ d := hcov.2.2.1 n ω_tr
  have hd1 : 1 ≤ d :=
    Nat.one_le_of_lt (lt_of_lt_of_le (by omega : 1 < Fintype.card 𝒴)
      ((Fintype.card_le_of_injective (singletonToken 𝒵) (singletonToken_injective 𝒵)).trans hd))
  have htyp : IsTypicalSourceSpan Y μ 𝒵 (4 * η) w (targetSpan w d β δ) :=
    typicalSourceSpan_of_typicalHeavyHitting hw hβ.le hd1 hP hδ₁ hhh
  have hrate : compressionRate Y μ 𝒵 ≤
      Real.logb 2 d / (((1 - η) * effectiveMinTokenLen d β δ + η) *
        Real.logb 2 (Fintype.card 𝒴)) :=
    (rateBound_of_typicalHeavyHitting hβ hη₀ hη_le1 hcard hd hP hhh).2
  have hgain : optimalTokLoss Y μ 𝒵 w ≤
      optimalSourceLoss Y μ (targetSpan w d β δ) +
        4 * η * compressionRate Y μ 𝒵 * Real.logb 2 (Fintype.card 𝒴) :=
    tokenization_gain hY 𝒵 hw hcard htyp
  have hrate_mul : compressionRate Y μ 𝒵 * Real.logb 2 (Fintype.card 𝒴) ≤
      Real.logb 2 d / ((1 - η) * effectiveMinTokenLen d β δ + η) := by
    have hmul := mul_le_mul_of_nonneg_right hrate hlogY_pos.le
    rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hlogY_pos.ne'] at hmul
  have hgain' : optimalTokLoss Y μ 𝒵 w ≤
      optimalSourceLoss Y μ (targetSpan w d β δ) +
        4 * η * (Real.logb 2 d / ((1 - η) * effectiveMinTokenLen d β δ + η)) := by
    have h4η : 0 ≤ 4 * η := by linarith
    have hmul := mul_le_mul_of_nonneg_left hrate_mul h4η
    linarith
  exact ⟨htyp, hrate, hgain, hgain'⟩

end SpanRateAndEffectiveContext

/-! ### 3. Joint Non-Vacuity Witness for Appendix B and `thm:tokenization_gain` -/

section NonVacuityWitness

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      hfs (hfa.trans (hfg a (Finset.mem_insert_self a s)))

private def boolWordsOfLen (n : ℕ) : Finset (List Bool) :=
  Finset.univ.image fun f : Fin n → Bool ↦ List.ofFn f

private lemma mem_boolWordsOfLen_iff (n : ℕ) (s : List Bool) :
    s ∈ boolWordsOfLen n ↔ s.length = n := by
  rw [boolWordsOfLen, Finset.mem_image]
  constructor
  · rintro ⟨f, -, rfl⟩
    simp
  · intro hs
    refine ⟨fun j ↦ s[j.1]'(by omega), Finset.mem_univ _, ?_⟩
    refine List.ext_getElem (by simp [hs]) fun i hi1 hi2 ↦ ?_
    simp

private lemma card_boolWordsOfLen (n : ℕ) : (boolWordsOfLen n).card = 2 ^ n := by
  rw [boolWordsOfLen, Finset.card_image_of_injective _ List.ofFn_injective,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Greedy vocabulary consisting of all nonempty binary strings of length at most `3`. -/
def lenLe3Vocab : GreedyVocab Bool where
  vocab := boolWordsOfLen 1 ∪ boolWordsOfLen 2 ∪ boolWordsOfLen 3
  singletons_mem a := by
    refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
    rw [mem_boolWordsOfLen_iff]
    simp
  nil_notMem := by
    simp [mem_boolWordsOfLen_iff]
  prefix_closed z hz p hp hne := by
    simp only [Finset.mem_union, mem_boolWordsOfLen_iff] at hz ⊢
    have hp_pos : 1 ≤ p.length := Nat.succ_le_of_lt (List.length_pos_of_ne_nil hne)
    have hp_le : p.length ≤ z.length := hp.length_le
    omega

lemma mem_lenLe3Vocab_iff (s : List Bool) :
    s ∈ lenLe3Vocab.vocab ↔ 1 ≤ s.length ∧ s.length ≤ 3 := by
  simp only [lenLe3Vocab, Finset.mem_union, mem_boolWordsOfLen_iff]
  omega

lemma card_token_lenLe3Vocab : Fintype.card (Token lenLe3Vocab) = 14 := by
  rw [card_token]
  change (boolWordsOfLen 1 ∪ boolWordsOfLen 2 ∪ boolWordsOfLen 3).card = 14
  have hd12 : Disjoint (boolWordsOfLen 1) (boolWordsOfLen 2) :=
    Finset.disjoint_left.mpr fun s h1 h2 ↦ by
      rw [mem_boolWordsOfLen_iff] at h1 h2; omega
  have hd123 : Disjoint (boolWordsOfLen 1 ∪ boolWordsOfLen 2) (boolWordsOfLen 3) :=
    Finset.disjoint_left.mpr fun s h12 h3 ↦ by
      simp only [Finset.mem_union, mem_boolWordsOfLen_iff] at h12 h3; omega
  rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
    card_boolWordsOfLen 1, card_boolWordsOfLen 2, card_boolWordsOfLen 3]
  norm_num

lemma maxTokenLen_lenLe3Vocab : maxTokenLen lenLe3Vocab = 3 := by
  refine le_antisymm ?_ ?_
  · rw [maxTokenLen_def]
    exact Finset.sup_le fun s hs ↦ ((mem_lenLe3Vocab_iff s).mp hs).2
  · have hmem : [false, false, false] ∈ lenLe3Vocab.vocab := by
      rw [mem_lenLe3Vocab_iff]; simp
    rw [maxTokenLen_def]
    exact (by simp : ([false, false, false] : List Bool).length = 3) ▸
      Finset.le_sup (f := List.length) hmem

lemma length_eq_three_of_isGreedyAdjacent_lenLe3Vocab {u v : Token lenLe3Vocab}
    (hadj : IsGreedyAdjacent lenLe3Vocab u v) : (decodeToken u).length = 3 := by
  have hlen := (mem_lenLe3Vocab_iff (decodeToken u)).mp (decodeToken_mem u)
  by_contra hne
  apply (isGreedyAdjacent_def lenLe3Vocab u v).mp hadj
  rw [mem_lenLe3Vocab_iff]
  simp only [List.length_append, List.length_singleton]
  omega

/-- Under `tokenizedLaw Y μ lenLe3Vocab`, every emitted token almost surely has length `3`. -/
theorem ae_length_decodeToken_lenLe3Vocab {Ω : Type*} [MeasurableSpace Ω]
    {Y : ℤ → Ω → Bool} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : ∀ i, AEMeasurable (Y i) μ) :
    ∀ᵐ z ∂(tokenizedLaw Y μ lenLe3Vocab), ∀ j : ℤ, (decodeToken (z j)).length = 3 := by
  filter_upwards [ae_isGreedyAdjacent_tokenizedLaw hY lenLe3Vocab] with z hz j
  exact length_eq_three_of_isGreedyAdjacent_lenLe3Vocab (hz j)

lemma pMax_boolMarkovKernel_le (t : List Bool) :
    pMax boolMarkovKernel t ≤ (2 / 3 : ℝ) ^ t.length := by
  rw [pMax_def]
  refine Finset.sup'_le _ _ fun c _ ↦ ?_
  rw [wordTransitionProb_def, seqProb_def, ENNReal.toReal_prod]
  calc ∏ j : Fin t.length,
        (boolMarkovKernel (sufWindow 1 (List.ofFn c ++ t.take j.1) (by simp)) t[j.1]).toReal
      ≤ ∏ _j : Fin t.length, (2 / 3 : ℝ) :=
        prod_le_prod_nonneg Finset.univ (fun _ _ ↦ ENNReal.toReal_nonneg)
          fun j _ ↦ boolMarkovKernel_toReal_le _ _
    _ = (2 / 3 : ℝ) ^ t.length := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- On the stationary binary Markov chain `boolMarkovLaw` (`δ = 1/3`), `lenLe3Vocab` satisfies
`(1/8, 0)`-typical `M_{1/8}`-coverage with vocabulary budget `d = 14`. -/
theorem hasTypicalMbetaCoverage_lenLe3Vocab :
    HasTypicalMbetaCoverage (fun (i : ℤ) (ω : ℤ → Bool) ↦ ω i) boolMarkovLaw
      boolMarkovKernel 14 (1 / 8) (1 / 3) 0 lenLe3Vocab := by
  rw [hasTypicalMbetaCoverage_iff]
  have h14 : (14 : ℝ) ^ (1 / 8 : ℝ) < 27 / 16 := by
    have hpow : (14 : ℝ) < (27 / 16 : ℝ) ^ (8 : ℕ) := by norm_num
    have hr := Real.rpow_lt_rpow (by norm_num) hpow (by norm_num : (0 : ℝ) < 1 / 8)
    rw [← Real.rpow_natCast (27 / 16 : ℝ) 8, ← Real.rpow_mul (by norm_num)] at hr
    norm_num at hr
    exact hr
  have h14_pos : (0 : ℝ) < (14 : ℝ) ^ (1 / 8 : ℝ) := by positivity
  have h16_81 : (16 / 81 : ℝ) < (1 / 3 : ℝ) / ((14 : ℝ) ^ (1 / 8 : ℝ)) := by
    rw [lt_div_iff₀ h14_pos]
    linarith
  set ν := tokenizedLaw (fun (i : ℤ) (ω : ℤ → Bool) ↦ ω i) boolMarkovLaw lenLe3Vocab
  have hae : ∀ᵐ z ∂ν,
      ¬ (highProbSubstrings boolMarkovKernel 14 (1 / 8) (1 / 3)
          (decodeToken (z 0) ++ [nextSourceSymbol z]) ∧
        decodeToken (z 0) ++ [nextSourceSymbol z] ∉ lenLe3Vocab.vocab) := by
    filter_upwards [ae_length_decodeToken_lenLe3Vocab
        (Y := fun (i : ℤ) (ω : ℤ → Bool) ↦ ω i) (μ := boolMarkovLaw)
        (fun i ↦ (measurable_pi_apply i).aemeasurable)] with z hz hbad
    have hlen4 : (decodeToken (z 0) ++ [nextSourceSymbol z]).length = 4 := by
      simp [hz 0]
    have hp : pMax boolMarkovKernel (decodeToken (z 0) ++ [nextSourceSymbol z]) ≤ 16 / 81 := by
      have hle := pMax_boolMarkovKernel_le (decodeToken (z 0) ++ [nextSourceSymbol z])
      rw [hlen4] at hle
      norm_num at hle
      exact hle
    have hcov := hbad.1
    rw [highProbSubstrings_iff] at hcov
    push_cast at hcov
    linarith
  have hsub : {z : ℤ → Token lenLe3Vocab |
      highProbSubstrings boolMarkovKernel 14 (1 / 8) (1 / 3)
        (decodeToken (z 0) ++ [nextSourceSymbol z]) ∧
      decodeToken (z 0) ++ [nextSourceSymbol z] ∉ lenLe3Vocab.vocab} ⊆
      {z | ¬ ¬ (highProbSubstrings boolMarkovKernel 14 (1 / 8) (1 / 3)
          (decodeToken (z 0) ++ [nextSourceSymbol z]) ∧
        decodeToken (z 0) ++ [nextSourceSymbol z] ∉ lenLe3Vocab.vocab)} :=
    fun _ hz hnot ↦ hnot hz
  have hnull : ν {z | highProbSubstrings boolMarkovKernel 14 (1 / 8) (1 / 3)
      (decodeToken (z 0) ++ [nextSourceSymbol z]) ∧
      decodeToken (z 0) ++ [nextSourceSymbol z] ∉ lenLe3Vocab.vocab} = 0 :=
    measure_mono_null hsub (ae_iff.mp hae)
  rw [Measure.real_def, hnull, ENNReal.toReal_zero]

/-- Under `boolMarkovLaw` and `lenLe3Vocab`, every `2`-token window spans `6` source symbols
almost surely, so `lenLe3Vocab` is `(0, 2, 6)`-typical. -/
theorem isTypicalSourceSpan_lenLe3Vocab :
    IsTypicalSourceSpan (fun (i : ℤ) (ω : ℤ → Bool) ↦ ω i) boolMarkovLaw lenLe3Vocab 0 2 6 := by
  rw [isTypicalSourceSpan_iff]
  set ν := tokenizedLaw (fun (i : ℤ) (ω : ℤ → Bool) ↦ ω i) boolMarkovLaw lenLe3Vocab
  have hae : ∀ᵐ z ∂ν,
      6 ≤ sourceSpan (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 2 z)) := by
    filter_upwards [ae_length_decodeToken_lenLe3Vocab
        (Y := fun (i : ℤ) (ω : ℤ → Bool) ↦ ω i) (μ := boolMarkovLaw)
        (fun i ↦ (measurable_pi_apply i).aemeasurable)] with z hz
    rw [sourceSpan_eq_sum]
    simp only [List.getElem_ofFn, pastWindow_apply, hz]
    norm_num
  have hsub : {z : ℤ → Token lenLe3Vocab |
      sourceSpan (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 2 z)) < 6} ⊆
      {z | ¬ (6 ≤ sourceSpan (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 2 z)))} :=
    fun _ hz hge ↦ not_lt.mpr hge hz
  have hnull : ν {z | sourceSpan (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 2 z)) < 6} = 0 :=
    measure_mono_null hsub (ae_iff.mp hae)
  rw [Measure.real_def, hnull, ENNReal.toReal_zero]

/-- Constant-vocabulary witness on `Bool` under the uniform probability measure satisfying
`TypicalLZWCoverage` with `ξ ≡ 0`. -/
theorem typicalLZWCoverage_lenLe3Vocab :
    TypicalLZWCoverage (fun (i : ℤ) (ω : ℤ → Bool) ↦ ω i) boolMarkovLaw boolMarkovKernel
      14 (1 / 8) (1 / 3) 0 Bool (PMF.uniformFintype Bool).toMeasure (fun _ _ ↦ lenLe3Vocab)
      (fun _ ↦ 0) := by
  refine ⟨inferInstance, tendsto_const_nhds, fun _ _ ↦ card_token_lenLe3Vocab.le, 0, fun _ _ ↦ ?_⟩
  have huniv : {ω : Bool | HasTypicalMbetaCoverage (fun (i : ℤ) (ω : ℤ → Bool) ↦ ω i)
      boolMarkovLaw boolMarkovKernel 14 (1 / 8) (1 / 3) 0 lenLe3Vocab} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ hasTypicalMbetaCoverage_lenLe3Vocab
  rw [huniv, Measure.real_def, measure_univ, ENNReal.toReal_one]
  norm_num

lemma one_le_targetSpan_eight : 1 ≤ targetSpan 8 14 (1 / 8) (1 / 3) := by
  rw [targetSpan_def, Nat.one_le_floor_iff, effectiveMinTokenLen_def]
  have hdiv : (3 / 4 : ℝ) * (8 : ℕ) *
        ((1 / 8 * Real.logb 2 (14 : ℕ)) / Real.logb 2 (1 / (1 / 3))) =
      (3 * Real.log 14) / (4 * Real.log 3) := by
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    simp only [Real.logb, one_div, inv_inv]
    push_cast
    field_simp [hlog2]
  rw [hdiv, one_le_div (by positivity)]
  have hlog_le : Real.log ((3 : ℝ) ^ 4) ≤ Real.log ((14 : ℝ) ^ 3) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hlog_le
  push_cast at hlog_le
  linarith

/-- **Joint non-vacuity witness for Appendix B and `thm:tokenization_gain`**: constructs a genuine
stationary non-i.i.d. 1st-order `δ = 1/3`-positive binary Markov source (`boolMarkovLaw`,
`boolMarkovKernel`), non-trivial greedy vocabulary `lenLe3Vocab` (`|𝒵| = 14`, `maxTokenLen = 3`),
and `TypicalLZWCoverage` instance jointly satisfying `HasKthOrderMarkovKernel`,
`IsDeltaPositiveKernel`, `HasTypicalMbetaCoverage`, `IsTypicalSourceSpan` (`w = 2, w_s = 6`),
`tokenization_gain`, `tokenization_gain_of_isKthOrderMarkov` (`k = 1`), and
`exists_typicalEffectiveContext` (both at `w = 2` and at `w = 8` where `1 ≤ w_d`). -/
theorem exists_joint_nonvacuous_effective_context_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Y : ℤ → Ω → Bool) (P : ContextPredictor 1 Bool) (𝒵 : GreedyVocab Bool)
      (Ω_tr : Type) (_ : MeasurableSpace Ω_tr) (μ_tr : Measure Ω_tr)
      (𝒵_seq : ℕ → Ω_tr → GreedyVocab Bool) (ξ : ℕ → ℝ),
      (∀ i, Measurable (Y i)) ∧
      IsTwoSidedStationary Y μ ∧
      HasKthOrderMarkovKernel Y μ 1 P ∧
      IsDeltaPositiveKernel P (1 / 3) ∧
      (P (fun _ ↦ false) false ≠ P (fun _ ↦ true) false) ∧
      Fintype.card (Token 𝒵) = 14 ∧
      maxTokenLen 𝒵 = 3 ∧
      HasTypicalMbetaCoverage Y μ P 14 (1 / 8) (1 / 3) 0 𝒵 ∧
      TypicalLZWCoverage Y μ P 14 (1 / 8) (1 / 3) 0 Ω_tr μ_tr 𝒵_seq ξ ∧
      IsTypicalSourceSpan Y μ 𝒵 0 2 6 ∧
      (1 ≤ targetSpan 8 14 (1 / 8) (1 / 3)) ∧
      (optimalTokLoss Y μ 𝒵 2 ≤
        optimalSourceLoss Y μ 6 + 0 * compressionRate Y μ 𝒵 * Real.logb 2 (Fintype.card Bool)) ∧
      (optimalTokLoss Y μ 𝒵 2 ≤
        optimalSourceLoss Y μ 1 + 0 * compressionRate Y μ 𝒵 * Real.logb 2 (Fintype.card Bool)) ∧
      (∃ N₀ : ℕ, ∀ n ≥ N₀,
        1 - ξ n ≤ μ_tr.real {ω_tr |
          let 𝒵' := 𝒵_seq n ω_tr
          IsTypicalSourceSpan Y μ 𝒵' (4 * 0) 2 (targetSpan 2 14 (1 / 8) (1 / 3)) ∧
          compressionRate Y μ 𝒵' ≤
            Real.logb 2 14 / (((1 - 0) * effectiveMinTokenLen 14 (1 / 8) (1 / 3) + 0) *
              Real.logb 2 (Fintype.card Bool)) ∧
          optimalTokLoss Y μ 𝒵' 2 ≤
            optimalSourceLoss Y μ (targetSpan 2 14 (1 / 8) (1 / 3)) +
              4 * 0 * compressionRate Y μ 𝒵' * Real.logb 2 (Fintype.card Bool) ∧
          optimalTokLoss Y μ 𝒵' 2 ≤
            optimalSourceLoss Y μ (targetSpan 2 14 (1 / 8) (1 / 3)) +
              4 * 0 * (Real.logb 2 14 /
                ((1 - 0) * effectiveMinTokenLen 14 (1 / 8) (1 / 3) + 0))}) ∧
      (∃ N₀ : ℕ, ∀ n ≥ N₀,
        1 - ξ n ≤ μ_tr.real {ω_tr |
          let 𝒵' := 𝒵_seq n ω_tr
          IsTypicalSourceSpan Y μ 𝒵' (4 * 0) 8 (targetSpan 8 14 (1 / 8) (1 / 3)) ∧
          compressionRate Y μ 𝒵' ≤
            Real.logb 2 14 / (((1 - 0) * effectiveMinTokenLen 14 (1 / 8) (1 / 3) + 0) *
              Real.logb 2 (Fintype.card Bool)) ∧
          optimalTokLoss Y μ 𝒵' 8 ≤
            optimalSourceLoss Y μ 1 +
              4 * 0 * compressionRate Y μ 𝒵' * Real.logb 2 (Fintype.card Bool)}) := by
  let Y : ℤ → (ℤ → Bool) → Bool := fun i ω ↦ ω i
  have hYm : ∀ i, Measurable (Y i) := fun i ↦ measurable_pi_apply i
  have hcard : 2 ≤ Fintype.card Bool := by simp
  have hstat := isTwoSidedStationary_boolMarkovLaw
  have hkern := hasKthOrderMarkovKernel_boolMarkovLaw
  have hdelta := boolMarkovKernel_isDeltaPositive
  have hcov := typicalLZWCoverage_lenLe3Vocab
  have htyp := isTypicalSourceSpan_lenLe3Vocab
  have hgain6 := tokenization_gain hstat lenLe3Vocab (by omega : 1 ≤ 2) hcard htyp
  have hgain1 := tokenization_gain_of_isKthOrderMarkov hstat hYm hkern.isKthOrderMarkov
    lenLe3Vocab (by omega : 1 ≤ 2) (by omega : 1 ≤ 6) hcard htyp
  have heff2 := exists_typicalEffectiveContext hstat hcard hdelta (by norm_num : (0 : ℝ) < 1 / 8)
    (by omega : 1 ≤ 2) (le_refl 0) (by norm_num : (0 : ℝ) ≤ 1 / 4) hcov
  have heff8 := exists_typicalEffectiveContext hstat hcard hdelta (by norm_num : (0 : ℝ) < 1 / 8)
    (by omega : 1 ≤ 8) (le_refl 0) (by norm_num : (0 : ℝ) ≤ 1 / 4) hcov
  have heff8' : ∃ N₀ : ℕ, ∀ n ≥ N₀,
      1 - (fun _ : ℕ ↦ (0 : ℝ)) n ≤ ((PMF.uniformFintype Bool).toMeasure).real {ω_tr : Bool |
        let 𝒵' := (fun (_ : ℕ) (_ : Bool) ↦ lenLe3Vocab) n ω_tr
        IsTypicalSourceSpan Y boolMarkovLaw 𝒵' (4 * 0) 8 (targetSpan 8 14 (1 / 8) (1 / 3)) ∧
        compressionRate Y boolMarkovLaw 𝒵' ≤
          Real.logb 2 14 / (((1 - 0) * effectiveMinTokenLen 14 (1 / 8) (1 / 3) + 0) *
            Real.logb 2 (Fintype.card Bool)) ∧
        optimalTokLoss Y boolMarkovLaw 𝒵' 8 ≤
          optimalSourceLoss Y boolMarkovLaw 1 +
            4 * 0 * compressionRate Y boolMarkovLaw 𝒵' * Real.logb 2 (Fintype.card Bool)} := by
    obtain ⟨N₀, hN₀⟩ := heff8
    refine ⟨N₀, fun n hn ↦ (hN₀ n hn).trans (measureReal_mono fun ω_tr hω ↦ ?_)⟩
    have hsat := optimalSourceLoss_eq_of_isKthOrderMarkov hYm hkern.isKthOrderMarkov
      one_le_targetSpan_eight
    refine ⟨hω.1, hω.2.1, ?_⟩
    have hgain8 := hω.2.2.1
    dsimp only [Y] at hsat ⊢
    rwa [hsat] at hgain8
  exact ⟨ℤ → Bool, inferInstance, boolMarkovLaw, inferInstance, Y, boolMarkovKernel,
    lenLe3Vocab, Bool, inferInstance, (PMF.uniformFintype Bool).toMeasure,
    fun _ _ ↦ lenLe3Vocab, fun _ ↦ 0,
    hYm, hstat, hkern, hdelta, boolMarkovKernel_non_iid, card_token_lenLe3Vocab,
    maxTokenLen_lenLe3Vocab, hasTypicalMbetaCoverage_lenLe3Vocab, hcov, htyp,
    one_le_targetSpan_eight, hgain6, hgain1, heff2, heff8'⟩

end NonVacuityWitness

end Papers.arxiv_2605_13485
