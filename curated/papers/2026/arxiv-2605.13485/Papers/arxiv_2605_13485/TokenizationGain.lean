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
public import Papers.arxiv_2605_13485.PredictorTransfer

/-!
# Typical Source Span and Tokenization Gain

Formalizes Section 4 and
Appendix Proof A.4 of `arXiv:2605.13485v1`:

- Defines the `(ε, w, w_s)`-typical source-span condition `IsTypicalSourceSpan` via the lower-tail
  probability that a stationary `w`-token window spans fewer than `w_s` source symbols under
  `tokenizedLaw Y μ 𝒵`.
- Constructs the span-switched token-level predictor `typicalContextPredictor`
  (`\tilde q_{\mathrm{typ}}`), agreeing with `transferPredictorBySpan` whenever
  `w_s ≤ sourceSpan (Z_{-w}^{-1})` and falling back to `PMF.uniformFintype (Token 𝒵)` otherwise.
- Proves `tokPopulationLossReal_typicalContextPredictor_le` for any strictly positive `w_s`-context
  source predictor `q` by combining the Palm-transferred predictor loss on `Bᶜ` with the uniform
  fallback cost `log₂ |𝒵| / α_𝒵` on the bad-span event `B`.
- Deduces `tokenization_gain_unnormalized`, `tokenization_gain` (`thm:tokenization_gain`), and
  `tokenization_gain_of_isKthOrderMarkov` by passing to the `η → 0+` limit along smoothed optimal
  source predictors.

## Main declarations

- `Papers.arxiv_2605_13485.IsTypicalSourceSpan`,
  `Papers.arxiv_2605_13485.isTypicalSourceSpan_zero_worstCaseSpan`.
- `Papers.arxiv_2605_13485.typicalContextPredictor`,
  `Papers.arxiv_2605_13485.typicalContextPredictor_ae_ne_zero`,
  `Papers.arxiv_2605_13485.tokPopulationLossENNReal_typicalContextPredictor_ne_top`,
  `Papers.arxiv_2605_13485.tokPopulationLossReal_typicalContextPredictor_le`.
- `Papers.arxiv_2605_13485.tokenization_gain_unnormalized`,
  `Papers.arxiv_2605_13485.tokenization_gain`,
  `Papers.arxiv_2605_13485.tokenization_gain_of_isKthOrderMarkov`.

## Source correspondence

In `main.tex` (Section 4 and Appendix A.4, lines 1022–1093 and
1891–2125):
- Definition 4.1 (`main.tex:1030-1047`): `IsTypicalSourceSpan`.
- Span-switched token predictor `\tilde q_{\mathrm{typ},\eta}` (`main.tex:1947-1964`):
  `typicalContextPredictor`.
- Population loss decomposition (`main.tex:1966-2060`):
  `tokPopulationLossReal_typicalContextPredictor_le`.
- Theorem 4.3 and Appendix A.4 (`main.tex:1071-1084, 1892-2124`):
  `tokenization_gain_unnormalized`, `tokenization_gain`, `tokenization_gain_of_isKthOrderMarkov`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2605_13485

/-! ### 1. Typical Source-Span Condition (`def:context_extending`) -/

section TypicalSourceSpan

/-- A greedy tokenizer `𝒵` is `(ε, w, w_s)`-typical with respect to source `{Y_i}` under `μ` if
the stationary probability under `tokenizedLaw Y μ 𝒵` that a
`w`-token window spans fewer than `w_s` source symbols is at most `ε`. -/
def IsTypicalSourceSpan {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (𝒵 : GreedyVocab 𝒴) (ε : ℝ) (w w_s : ℕ) : Prop :=
  (tokenizedLaw Y μ 𝒵).real
    {z | sourceSpan (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w z)) < w_s} ≤ ε

/-- Definitional unfolding of `IsTypicalSourceSpan`. -/
lemma isTypicalSourceSpan_def {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (𝒵 : GreedyVocab 𝒴) (ε : ℝ) (w w_s : ℕ) :
    IsTypicalSourceSpan Y μ 𝒵 ε w w_s =
      ((tokenizedLaw Y μ 𝒵).real
        {z | sourceSpan (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w z)) < w_s} ≤ ε) := by
  rfl

@[simp, grind =]
lemma isTypicalSourceSpan_iff {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} {𝒵 : GreedyVocab 𝒴} {ε : ℝ} {w w_s : ℕ} :
    IsTypicalSourceSpan Y μ 𝒵 ε w w_s ↔
      (tokenizedLaw Y μ 𝒵).real
        {z | sourceSpan (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w z)) < w_s} ≤ ε :=
  Iff.rfl

lemma IsTypicalSourceSpan.nonneg {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} {𝒵 : GreedyVocab 𝒴} {ε : ℝ} {w w_s : ℕ}
    (htyp : IsTypicalSourceSpan Y μ 𝒵 ε w w_s) : 0 ≤ ε :=
  measureReal_nonneg.trans htyp

lemma IsTypicalSourceSpan.mono {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} {𝒵 : GreedyVocab 𝒴} {ε ε' : ℝ} {w w_s w_s' : ℕ}
    (htyp : IsTypicalSourceSpan Y μ 𝒵 ε w w_s) (hε : ε ≤ ε') (hws : w_s' ≤ w_s) :
    IsTypicalSourceSpan Y μ 𝒵 ε' w w_s' := by
  refine (measureReal_mono (μ := tokenizedLaw Y μ 𝒵) ?_).trans (htyp.trans hε)
  intro z hz
  exact lt_of_lt_of_le hz hws

/-- Every measurable source process is `(0, w, worstCaseSpan 𝒵 w)`-typical, recovering the
deterministic worst-case span setting when `ε = 0`. -/
theorem isTypicalSourceSpan_zero_worstCaseSpan {Ω 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : ∀ i, AEMeasurable (Y i) μ) (𝒵 : GreedyVocab 𝒴) (w : ℕ) :
    IsTypicalSourceSpan Y μ 𝒵 0 w (worstCaseSpan 𝒵 w) := by
  rw [isTypicalSourceSpan_iff]
  have hae := ae_worstCaseSpan_le_sourceSpan_tokenizedLaw hY 𝒵 0 w
  have hnull : tokenizedLaw Y μ 𝒵
      {z | sourceSpan (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w z)) < worstCaseSpan 𝒵 w} =
      0 := by
    rw [ae_iff] at hae
    convert hae using 2
    ext z
    simp [not_le]
  simp [Measure.real, hnull]

end TypicalSourceSpan

/-! ### 2. Span-Switched Predictor and Population Loss Bound -/

section TypicalPredictor

/-- Span-switched `w`-context token predictor `\tilde q_{\mathrm{typ}}`: evaluates
`transferPredictorBySpan 𝒵 hw w_s q c` whenever `w_s ≤ sourceSpan (List.ofFn c)`, and falls back
to the uniform distribution `PMF.uniformFintype (Token 𝒵)` on bad-span contexts. -/
def typicalContextPredictor {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] (𝒵 : GreedyVocab 𝒴) {w : ℕ}
    (hw : 1 ≤ w) (w_s : ℕ) (q : ContextPredictor w_s 𝒴) : ContextPredictor w (Token 𝒵) :=
  fun c ↦
    if w_s ≤ sourceSpan (List.ofFn c) then
      transferPredictorBySpan 𝒵 hw w_s q c
    else
      PMF.uniformFintype (Token 𝒵)

/-- Definitional unfolding of `typicalContextPredictor`. -/
lemma typicalContextPredictor_def {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] (𝒵 : GreedyVocab 𝒴)
    {w : ℕ} (hw : 1 ≤ w) (w_s : ℕ) (q : ContextPredictor w_s 𝒴) (c : Fin w → Token 𝒵) :
    typicalContextPredictor 𝒵 hw w_s q c =
      if w_s ≤ sourceSpan (List.ofFn c) then
        transferPredictorBySpan 𝒵 hw w_s q c
      else
        PMF.uniformFintype (Token 𝒵) := by
  rfl

lemma typicalContextPredictor_eq_transferPredictorBySpan {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    (𝒵 : GreedyVocab 𝒴) {w : ℕ} (hw : 1 ≤ w) (w_s : ℕ) (q : ContextPredictor w_s 𝒴) :
    typicalContextPredictor 𝒵 hw w_s q = transferPredictorBySpan 𝒵 hw w_s q := by
  ext c z
  rw [typicalContextPredictor_def]
  split_ifs with h
  · rfl
  · rw [transferPredictorBySpan_eq_uniform_of_lt 𝒵 hw w_s q c (lt_of_not_ge h)]

lemma typicalContextPredictor_eq_of_le_sourceSpan {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    (𝒵 : GreedyVocab 𝒴) {w : ℕ} (hw : 1 ≤ w) {w_s : ℕ} (q : ContextPredictor w_s 𝒴)
    {c : Fin w → Token 𝒵} (hspan : w_s ≤ sourceSpan (List.ofFn c)) :
    typicalContextPredictor 𝒵 hw w_s q c = transferPredictorBySpan 𝒵 hw w_s q c := by
  simp [typicalContextPredictor_def, hspan]

lemma typicalContextPredictor_eq_uniform_of_lt {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    (𝒵 : GreedyVocab 𝒴) {w : ℕ} (hw : 1 ≤ w) {w_s : ℕ} (q : ContextPredictor w_s 𝒴)
    {c : Fin w → Token 𝒵} (hlt : sourceSpan (List.ofFn c) < w_s) :
    typicalContextPredictor 𝒵 hw w_s q c = PMF.uniformFintype (Token 𝒵) := by
  have hnot : ¬ w_s ≤ sourceSpan (List.ofFn c) := not_le.mpr hlt
  simp [typicalContextPredictor_def, hnot]

private lemma measurableSet_badSpan {𝒴 : Type*} (𝒵 : GreedyVocab 𝒴) (w w_s : ℕ) :
    MeasurableSet
      {z : ℤ → Token 𝒵 |
        sourceSpan (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w z)) < w_s} := by
  have hm : Measurable (pastWindow (fun (j : ℤ) (z' : ℤ → Token 𝒵) ↦ z' j) 0 w) :=
    measurable_pastWindow (fun j ↦ measurable_pi_apply j) 0 w
  have hpre :
      {z : ℤ → Token 𝒵 |
        sourceSpan (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w z)) < w_s} =
        pastWindow (fun j z' ↦ z' j) 0 w ⁻¹'
          {c : Fin w → Token 𝒵 | sourceSpan (List.ofFn c) < w_s} := rfl
  rw [hpre]
  exact (Set.toFinite _).measurableSet.preimage hm

private lemma integrable_of_pastWindow_tok {𝒴 : Type*} [Nonempty 𝒴] (𝒵 : GreedyVocab 𝒴)
    (ν : Measure (ℤ → Token 𝒵)) [IsProbabilityMeasure ν] (w : ℕ)
    (F : (Fin w → Token 𝒵) → Token 𝒵 → ℝ) :
    Integrable (fun z ↦ F (pastWindow (fun j z' ↦ z' j) 0 w z) (z 0)) ν := by
  let g : (ℤ → Token 𝒵) → (Fin w → Token 𝒵) × Token 𝒵 :=
    fun z ↦ (pastWindow (fun j z' ↦ z' j) 0 w z, z 0)
  have hg : Measurable g :=
    (measurable_pastWindow (fun j ↦ measurable_pi_apply j) 0 w).prodMk (measurable_pi_apply 0)
  let F' : (Fin w → Token 𝒵) × Token 𝒵 → ℝ := fun p ↦ F p.1 p.2
  have hF' : Measurable F' := fun s _ ↦ (Set.toFinite (F' ⁻¹' s)).measurableSet
  let B : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty fun p : (Fin w → Token 𝒵) × Token 𝒵 ↦ |F' p|
  refine Integrable.of_bound ((hF'.comp hg).aestronglyMeasurable) B (ae_of_all ν fun z ↦ ?_)
  simpa only [Real.norm_eq_abs, Function.comp_apply, F', g] using
    Finset.le_sup' (f := fun p : (Fin w → Token 𝒵) × Token 𝒵 ↦ |F' p|) (Finset.mem_univ (g z))

private lemma transferPredictorOfSuffix_ne_zero_of_adj {𝒴 : Type*} [Fintype 𝒴]
    (𝒵 : GreedyVocab 𝒴) {w_s : ℕ} {q : ContextPredictor w_s 𝒴} (hq : ∀ c a, q c a ≠ 0)
    {u_last z₀ z₁ : Token 𝒵} (h1 : IsGreedyAdjacent 𝒵 u_last z₀)
    (h2 : IsGreedyAdjacent 𝒵 z₀ z₁) (c_suf : Fin w_s → 𝒴) :
    transferPredictorOfSuffix 𝒵 w_s q u_last c_suf z₀ ≠ 0 := by
  have hext1 : extSet 𝒵 u_last ≠ Finset.univ := fun hu ↦
    (isGreedyAdjacent_iff_notMem_extSet 𝒵 u_last z₀).mp h1 (hu ▸ Finset.mem_univ _)
  have hext2 : extSet 𝒵 z₀ ≠ Finset.univ := fun hu ↦
    (isGreedyAdjacent_iff_notMem_extSet 𝒵 z₀ z₁).mp h2 (hu ▸ Finset.mem_univ _)
  have hstop1 : stopFactor 𝒵 w_s q c_suf u_last ≠ 0 :=
    stopFactor_ne_zero_of_ne_univ 𝒵 hq c_suf hext1
  have hstop2 : stopFactor 𝒵 w_s q
      (sufWindow w_s (List.ofFn c_suf ++ decodeToken z₀) (by simp)) z₀ ≠ 0 :=
    stopFactor_ne_zero_of_ne_univ 𝒵 hq _ hext2
  rw [transferPredictorOfSuffix_apply_eq 𝒵 w_s q u_last c_suf hstop1 h1]
  exact ENNReal.div_ne_zero.mpr
    ⟨mul_ne_zero (seqProb_ne_zero hq _ _) hstop2, stopFactor_ne_top _ _ _ _ _⟩

/-- Along `tokenizedLaw Y μ 𝒵`, `typicalContextPredictor` assigns nonzero probability to `Z_0`
almost surely whenever `q` is everywhere strictly positive. -/
theorem typicalContextPredictor_ae_ne_zero {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Fintype 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : IsTwoSidedStationary Y μ) (𝒵 : GreedyVocab 𝒴) {w : ℕ} (hw : 1 ≤ w)
    (w_s : ℕ) {q : ContextPredictor w_s 𝒴} (hq : ∀ c a, q c a ≠ 0) :
    ∀ᵐ z ∂(tokenizedLaw Y μ 𝒵),
      typicalContextPredictor 𝒵 hw w_s q (pastWindow (fun j z' ↦ z' j) 0 w z) (z 0) ≠ 0 := by
  filter_upwards [ae_isGreedyAdjacent_tokenizedLaw hY.aemeasurable 𝒵] with z hadj
  rw [typicalContextPredictor_eq_transferPredictorBySpan]
  by_cases hspan : w_s ≤ sourceSpan (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w z))
  · rw [transferPredictorBySpan_eq_ofSuffix 𝒵 hw w_s q _ hspan]
    have hlast : pastWindow (fun j z' ↦ z' j) 0 w z ⟨w - 1, by omega⟩ = z (-1) := by
      simp only [pastWindow_apply]; congr 1; omega
    have hadj_m1 : IsGreedyAdjacent 𝒵 (z (-1)) (z 0) := by simpa using hadj (-1)
    rw [hlast]
    exact transferPredictorOfSuffix_ne_zero_of_adj 𝒵 hq hadj_m1 (hadj 0) _
  · rw [transferPredictorBySpan_eq_uniform_of_lt 𝒵 hw w_s q _ (lt_of_not_ge hspan),
      PMF.uniformFintype_apply]
    simp [ENNReal.inv_eq_zero, ENNReal.natCast_ne_top]

/-- Finiteness of the extended tokenized population log-loss for `typicalContextPredictor` when `q`
is strictly positive. -/
theorem tokPopulationLossENNReal_typicalContextPredictor_ne_top {Ω 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] [Fintype 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : IsTwoSidedStationary Y μ) (𝒵 : GreedyVocab 𝒴) {w : ℕ} (hw : 1 ≤ w)
    (w_s : ℕ) {q : ContextPredictor w_s 𝒴} (hq : ∀ c a, q c a ≠ 0) :
    tokPopulationLossENNReal Y μ 𝒵 w (typicalContextPredictor 𝒵 hw w_s q) ≠ ∞ := by
  have hmeas : ∀ j : ℤ,
      AEMeasurable (fun z : ℤ → Token 𝒵 ↦ z j) (tokenizedLaw Y μ 𝒵) :=
    fun j ↦ (measurable_pi_apply j).aemeasurable
  have hsrc :
      sourceLossENNReal (fun j z ↦ z j) (tokenizedLaw Y μ 𝒵) w
        (typicalContextPredictor 𝒵 hw w_s q) ≠ ∞ :=
    (sourceLossENNReal_ne_top_iff_ae hmeas w _).mpr
      (typicalContextPredictor_ae_ne_zero hY 𝒵 hw w_s hq)
  rw [tokPopulationLossENNReal_def]
  exact ENNReal.div_ne_top hsrc (ENNReal.ofReal_pos.mpr (expectedTokenLen_pos Y μ 𝒵)).ne'

private lemma transferPredictor_sourceLossENNReal_ne_top' {Ω 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] [Fintype 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : IsTwoSidedStationary Y μ) (𝒵 : GreedyVocab 𝒴) {w w_s : ℕ} (hw : 1 ≤ w)
    (hws : w_s ≤ worstCaseSpan 𝒵 w) {q : ContextPredictor w_s 𝒴} (hq : ∀ c a, q c a ≠ 0) :
    sourceLossENNReal (fun (j : ℤ) (z : ℤ → Token 𝒵) ↦ z j) (tokenizedLaw Y μ 𝒵) w
        (transferPredictor 𝒵 hw hws q) ≠ ∞ := by
  have hmeas : ∀ j : ℤ,
      AEMeasurable (fun z : ℤ → Token 𝒵 ↦ z j) (tokenizedLaw Y μ 𝒵) :=
    fun j ↦ (measurable_pi_apply j).aemeasurable
  rw [sourceLossENNReal_ne_top_iff_ae hmeas w _]
  filter_upwards [ae_isValidTokenWindow_tokenizedLaw hY.aemeasurable 𝒵 0 w,
    ae_isGreedyAdjacent_tokenizedLaw hY.aemeasurable 𝒵] with z hval hadj
  rw [transferPredictor_eq_ofSuffix 𝒵 hw hws q hval]
  have hlast : pastWindow (fun j z' ↦ z' j) 0 w z ⟨w - 1, by omega⟩ = z (-1) := by
    simp only [pastWindow_apply]; congr 1; omega
  have hadj_m1 : IsGreedyAdjacent 𝒵 (z (-1)) (z 0) := by simpa using hadj (-1)
  rw [hlast]
  exact transferPredictorOfSuffix_ne_zero_of_adj 𝒵 hq hadj_m1 (hadj 0) _

/-- **Finite-smoothing tokenization-gain loss bound (`proof:tokenization_gain`).**
For any strictly positive `w_s`-context source predictor `q` and `(ε, w, w_s)`-typical vocabulary
`𝒵`, `typicalContextPredictor 𝒵 hw w_s q` achieves tokenized population loss bounded by
`sourceLossReal Y μ w_s q + ε * (Real.logb 2 (Fintype.card (Token 𝒵)) / expectedTokenLen Y μ 𝒵)`.
-/
theorem tokPopulationLossReal_typicalContextPredictor_le {Ω 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] [Fintype 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : IsTwoSidedStationary Y μ) (𝒵 : GreedyVocab 𝒴) {ε : ℝ} {w w_s : ℕ}
    (hw : 1 ≤ w) (htyp : IsTypicalSourceSpan Y μ 𝒵 ε w w_s)
    {q : ContextPredictor w_s 𝒴} (hq : ∀ c a, q c a ≠ 0) :
    tokPopulationLossReal Y μ 𝒵 w (typicalContextPredictor 𝒵 hw w_s q) ≤
      sourceLossReal Y μ w_s q +
        ε * (Real.logb 2 (Fintype.card (Token 𝒵)) / expectedTokenLen Y μ 𝒵) := by
  set ν := tokenizedLaw Y μ 𝒵
  let Z : ℤ → (ℤ → Token 𝒵) → Token 𝒵 := fun j z ↦ z j
  have hmeasZ : ∀ j : ℤ, AEMeasurable (Z j) ν := fun j ↦ (measurable_pi_apply j).aemeasurable
  let w_tr := max 1 w_s
  have hw_tr : 1 ≤ w_tr := le_max_left 1 w_s
  have hws_max : w_s ≤ worstCaseSpan 𝒵 w_tr :=
    (le_max_right 1 w_s).trans (le_worstCaseSpan 𝒵 w_tr)
  let qtyp := typicalContextPredictor 𝒵 hw w_s q
  let qtr := transferPredictor 𝒵 hw_tr hws_max q
  let B : Set (ℤ → Token 𝒵) :=
    {z | sourceSpan (List.ofFn (pastWindow Z 0 w z)) < w_s}
  have hB_meas : MeasurableSet B := measurableSet_badSpan 𝒵 w w_s
  let ltyp : (ℤ → Token 𝒵) → ℝ :=
    fun z ↦ (negLog2ENNReal (qtyp (pastWindow Z 0 w z) (z 0))).toReal
  let ltr : (ℤ → Token 𝒵) → ℝ :=
    fun z ↦ (negLog2ENNReal (qtr (pastWindow Z 0 w_tr z) (z 0))).toReal
  have hltyp_int : Integrable ltyp ν :=
    integrable_of_pastWindow_tok 𝒵 ν w fun c z₀ ↦ (negLog2ENNReal (qtyp c z₀)).toReal
  have hltr_int : Integrable ltr ν :=
    integrable_of_pastWindow_tok 𝒵 ν w_tr fun c z₀ ↦ (negLog2ENNReal (qtr c z₀)).toReal
  have hsrc_typ_ne_top : sourceLossENNReal Z ν w qtyp ≠ ∞ :=
    (sourceLossENNReal_ne_top_iff_ae hmeasZ w qtyp).mpr
      (typicalContextPredictor_ae_ne_zero hY 𝒵 hw w_s hq)
  have hsrc_tr_ne_top : sourceLossENNReal Z ν w_tr qtr ≠ ∞ :=
    transferPredictor_sourceLossENNReal_ne_top' hY 𝒵 hw_tr hws_max hq
  have hloss_typ_eq : sourceLossReal Z ν w qtyp = ∫ z, ltyp z ∂ν :=
    sourceLossReal_eq_integral_of_ne_top hmeasZ w hsrc_typ_ne_top
  have hloss_tr_eq : sourceLossReal Z ν w_tr qtr = ∫ z, ltr z ∂ν :=
    sourceLossReal_eq_integral_of_ne_top hmeasZ w_tr hsrc_tr_ne_top
  let c_unif : ℝ := Real.logb 2 (Fintype.card (Token 𝒵))
  have hc_unif_nn : 0 ≤ c_unif := by
    have hcard : (1 : ℝ) ≤ Fintype.card (Token 𝒵) := by exact_mod_cast Fintype.card_pos
    exact Real.logb_nonneg (by norm_num) hcard
  have hbad_pt : ∀ z ∈ B, ltyp z = c_unif := fun z hz ↦ by
    have hinv_ne0 : (Fintype.card (Token 𝒵) : ℝ≥0∞)⁻¹ ≠ 0 := by
      simp [ENNReal.inv_eq_zero, ENNReal.natCast_ne_top]
    have hinv_le1 : (Fintype.card (Token 𝒵) : ℝ≥0∞)⁻¹ ≤ 1 :=
      ENNReal.inv_le_one.mpr (by exact_mod_cast Fintype.card_pos (α := Token 𝒵))
    dsimp only [ltyp, qtyp]
    rw [typicalContextPredictor_eq_uniform_of_lt 𝒵 hw q hz, PMF.uniformFintype_apply,
      toReal_negLog2ENNReal hinv_ne0 hinv_le1, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Real.logb_inv, neg_neg]
  have hint_B : ∫ z in B, ltyp z ∂ν ≤ ε * c_unif := by
    rw [setIntegral_congr_fun hB_meas hbad_pt, setIntegral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right htyp hc_unif_nn
  have hae_good : ∀ᵐ z ∂ν, z ∈ Bᶜ → ltyp z = ltr z := by
    filter_upwards [ae_isValidTokenWindow_tokenizedLaw hY.aemeasurable 𝒵 0 w_tr] with z hval hz
    have hspan_w : w_s ≤ sourceSpan (List.ofFn (pastWindow Z 0 w z)) :=
      not_lt.mp (Set.mem_compl_iff B z |>.mp hz)
    have hspan_tr : w_s ≤ sourceSpan (List.ofFn (pastWindow Z 0 w_tr z)) :=
      hws_max.trans (worstCaseSpan_le_sourceSpan hval)
    have hpred_eq : qtyp (pastWindow Z 0 w z) = qtr (pastWindow Z 0 w_tr z) := by
      dsimp only [qtyp, qtr]
      rw [typicalContextPredictor_eq_of_le_sourceSpan 𝒵 hw q hspan_w,
        transferPredictor_eq_bySpan 𝒵 hw_tr hws_max q hval]
      exact transferPredictorBySpan_pastWindow_eq 𝒵 hw hw_tr q z hspan_w hspan_tr
    dsimp only [ltyp, ltr]
    rw [hpred_eq]
  have hint_Bc : ∫ z in Bᶜ, ltyp z ∂ν ≤ ∫ z, ltr z ∂ν := by
    rw [setIntegral_congr_ae hB_meas.compl hae_good, ← integral_indicator hB_meas.compl]
    refine integral_mono (hltr_int.indicator hB_meas.compl) hltr_int fun z ↦ ?_
    rw [Set.indicator_apply]
    split_ifs
    · exact le_rfl
    · exact ENNReal.toReal_nonneg
  have hsum_le : sourceLossReal Z ν w qtyp ≤ sourceLossReal Z ν w_tr qtr + ε * c_unif := by
    rw [hloss_typ_eq, ← integral_add_compl hB_meas hltyp_int, hloss_tr_eq]
    linarith [hint_B, hint_Bc]
  have hlen_pos : 0 < expectedTokenLen Y μ 𝒵 := expectedTokenLen_pos Y μ 𝒵
  calc tokPopulationLossReal Y μ 𝒵 w qtyp
      = sourceLossReal Z ν w qtyp / expectedTokenLen Y μ 𝒵 :=
        tokPopulationLossReal_eq_div Y μ 𝒵 w qtyp
    _ ≤ (sourceLossReal Z ν w_tr qtr + ε * c_unif) / expectedTokenLen Y μ 𝒵 :=
        div_le_div_of_nonneg_right hsum_le hlen_pos.le
    _ = sourceLossReal Z ν w_tr qtr / expectedTokenLen Y μ 𝒵 +
          ε * (c_unif / expectedTokenLen Y μ 𝒵) := by
        rw [add_div, mul_div_assoc]
    _ = tokPopulationLossReal Y μ 𝒵 w_tr qtr + ε * (c_unif / expectedTokenLen Y μ 𝒵) := by
        rw [← tokPopulationLossReal_eq_div Y μ 𝒵 w_tr qtr]
    _ = sourceLossReal Y μ w_s q + ε * (c_unif / expectedTokenLen Y μ 𝒵) := by
        rw [tokPopulationLossReal_transferPredictor_eq hY 𝒵 hw_tr hws_max hq]

end TypicalPredictor

/-! ### 3. Tokenization Gain Theorems (`thm:tokenization_gain`) -/

section TokenizationGainTheorems

/-- **Unnormalized tokenization gain (`proof:tokenization_gain`, pre-rate form).**
For any two-sided strictly stationary source `{Y_i}` on a nonempty alphabet `𝒴` supporting a
`(ε, w, w_s)`-typical greedy vocabulary `𝒵` with `w ≥ 1`, the optimal `w`-context tokenized
log-loss satisfies `ℒ_Z^tok(w) ≤ ℒ_Y(w_s) + ε * (log₂ |𝒵| / α_𝒵)`. -/
theorem tokenization_gain_unnormalized {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : IsTwoSidedStationary Y μ) (𝒵 : GreedyVocab 𝒴) {ε : ℝ} {w w_s : ℕ}
    (hw : 1 ≤ w) (htyp : IsTypicalSourceSpan Y μ 𝒵 ε w w_s) :
    optimalTokLoss Y μ 𝒵 w ≤
      optimalSourceLoss Y μ w_s +
        ε * (Real.logb 2 (Fintype.card (Token 𝒵)) / expectedTokenLen Y μ 𝒵) := by
  have _ : Finite 𝒴 := finite_of_greedyVocab 𝒵
  classical
  let _ : Fintype 𝒴 := Fintype.ofFinite 𝒴
  obtain ⟨q_opt, hq_opt⟩ := exists_optimal_sourcePredictor hY.aemeasurable w_s
  have hq_ne_top : sourceLossENNReal Y μ w_s q_opt ≠ ∞ := by
    rw [hq_opt]; exact ENNReal.ofReal_ne_top
  have hq_real : sourceLossReal Y μ w_s q_opt = optimalSourceLoss Y μ w_s := by
    rw [sourceLossReal_def, hq_opt, optimalSourceLoss_def,
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  have hev_le : ∀ᶠ η : ℝ in 𝓝[>] 0,
      optimalTokLoss Y μ 𝒵 w ≤
        sourceLossReal Y μ w_s (smoothedPredictor q_opt η) +
          ε * (Real.logb 2 (Fintype.card (Token 𝒵)) / expectedTokenLen Y μ 𝒵) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with η hη
    have hsm_pos := smoothedPredictor_pos_of_mem_Ioo q_opt hη
    let qtyp := typicalContextPredictor 𝒵 hw w_s (smoothedPredictor q_opt η)
    have hqtyp_fin : tokPopulationLossENNReal Y μ 𝒵 w qtyp ≠ ∞ :=
      tokPopulationLossENNReal_typicalContextPredictor_ne_top hY 𝒵 hw w_s hsm_pos
    exact (optimalTokLoss_le_tokPopulationLossReal Y μ 𝒵 w hqtyp_fin).trans
      (tokPopulationLossReal_typicalContextPredictor_le hY 𝒵 hw htyp hsm_pos)
  rw [← hq_real]
  exact ge_of_tendsto
    ((tendsto_sourceLossReal_smoothedPredictor hY.aemeasurable w_s hq_ne_top).add_const _)
    hev_le

/-- **Tokenization gain (`thm:tokenization_gain`, general stationary formulation).**
If `𝒵` is `(ε, w, w_s)`-typical for a stationary source `{Y_i}` on a finite alphabet `𝒴` with
`2 ≤ |𝒴|` and `w ≥ 1`, then
`ℒ_Z^tok(w) ≤ ℒ_Y(w_s) + ε * R_𝒵 * log₂ |𝒴|`. -/
theorem tokenization_gain {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Fintype 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : IsTwoSidedStationary Y μ) (𝒵 : GreedyVocab 𝒴) {ε : ℝ} {w w_s : ℕ}
    (hw : 1 ≤ w) (hcard : 2 ≤ Fintype.card 𝒴)
    (htyp : IsTypicalSourceSpan Y μ 𝒵 ε w w_s) :
    optimalTokLoss Y μ 𝒵 w ≤
      optimalSourceLoss Y μ w_s +
        ε * compressionRate Y μ 𝒵 * Real.logb 2 (Fintype.card 𝒴) := by
  have h := tokenization_gain_unnormalized hY 𝒵 hw htyp
  rwa [← compressionRate_mul_logb Y μ 𝒵 hcard, ← mul_assoc] at h

/-- **Tokenization gain for stationary `k`-th order Markov sources (`thm:tokenization_gain`).**
When `{Y_i}` is stationary and `k`-th order Markov with `k ≤ w_s` and `2 ≤ |𝒴|`, the target
`w_s`-context loss equals `ℒ_Y(k)`, giving
`ℒ_Z^tok(w) ≤ ℒ_Y(k) + ε * R_𝒵 * log₂ |𝒴|`. -/
theorem tokenization_gain_of_isKthOrderMarkov {Ω 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] [Fintype 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : IsTwoSidedStationary Y μ) (hYm : ∀ i, Measurable (Y i))
    {k : ℕ} (hM : IsKthOrderMarkov Y μ k) (𝒵 : GreedyVocab 𝒴) {ε : ℝ} {w w_s : ℕ}
    (hw : 1 ≤ w) (hkw : k ≤ w_s) (hcard : 2 ≤ Fintype.card 𝒴)
    (htyp : IsTypicalSourceSpan Y μ 𝒵 ε w w_s) :
    optimalTokLoss Y μ 𝒵 w ≤
      optimalSourceLoss Y μ k +
        ε * compressionRate Y μ 𝒵 * Real.logb 2 (Fintype.card 𝒴) :=
  (tokenization_gain hY 𝒵 hw hcard htyp).trans_eq
    (by rw [optimalSourceLoss_eq_of_isKthOrderMarkov hYm hM hkw])

end TokenizationGainTheorems

end Papers.arxiv_2605_13485
