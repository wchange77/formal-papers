module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Jin, Emmanuel J. Candès, "Model-free
   selective inference under covariate shift via weighted conformal p-values", arXiv:2307.09291
   (v1), https://arxiv.org/abs/2307.09291. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.MultipleTesting.StepUp
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Probability.ConditionalProbability

/-!
# Positive Regression Dependence, Second-Step WCS Pruning, and eBH Equivalence

This module formalizes positive regression dependence (`PRDS`), the second-step Weighted
Conformalized Selection (`WCS`) pruning procedures, and their exact equivalence with the
e-value Benjamini--Hochberg (`eBH`) procedure:

1. **Positive Regression Dependence on a Subset (`PRDS`)**: kernel-level positive regression
   dependence (`IsPRDSKernel`) and event-level tail positive regression dependence (`IsTailPRDS`),
   lower-set and conditional-probability monotonicity properties, and the ray scaling PRDS lemma
   (`monotone_ite_scaledCoord_mem_of_isUpperSet`, `scaledRay_isTailPRDS`,
   `measureReal_wcsHomoCount_le_cond_le`).
2. **WCS second-step pruning procedures**: calibrated first-step thresholds (`wcsThreshold`),
   first-step selection set (`wcsFirstStepSet`), effective pruning scores (`wcsEffectiveScore`),
   heterogeneous random pruning (`wcsHeteCount`, `wcsHeteSet`), homogeneous random pruning
   (`wcsHomoCount`, `wcsHomoSet`), and deterministic pruning (`wcsDtmCount`, `wcsDtmSet`), together
   with cardinality self-consistency (`card_wcsHeteSet`, `card_wcsHomoSet`, `card_wcsDtmSet`),
   first-step inclusion, antitonicity in the randomizer, and the deterministic-to-random inclusions
   (`wcsDtmSet_subset_wcsHeteSet`, `wcsDtmSet_subset_wcsHomoSet`).
3. **Equivalence with the eBH procedure**: e-value step-up rejection counts and sets (`ebhCount`,
   `ebhSet`), WCS calibrated e-values (`wcsEValue`), and exact equivalence of deterministic,
   heterogeneous, and homogeneous WCS pruning with `ebhSet` applied to `wcsEValue`,
   `wcsEValue / ξ`, and `wcsEValue / ξ₀` (`wcsDtmSet_eq_ebhSet`, `wcsHeteSet_eq_ebhSet`,
   `wcsHomoSet_eq_ebhSet`).

See `Papers.arxiv-2307.09291.PruningFDR` for the second-step pruning FDR reduction lemmas.

## Main declarations

- `Papers.arxiv_2307_09291.IsPRDSKernel`, `Papers.arxiv_2307_09291.IsTailPRDS`,
  `Papers.arxiv_2307_09291.monotone_ite_scaledCoord_mem_of_isUpperSet`,
  `Papers.arxiv_2307_09291.scaledRay_isTailPRDS`,
  `Papers.arxiv_2307_09291.measureReal_wcsHomoCount_le_cond_le`.
- `Papers.arxiv_2307_09291.wcsThreshold`, `Papers.arxiv_2307_09291.wcsFirstStepSet`,
  `Papers.arxiv_2307_09291.wcsEffectiveScore`, `Papers.arxiv_2307_09291.wcsHeteCount`,
  `Papers.arxiv_2307_09291.wcsHeteSet`, `Papers.arxiv_2307_09291.wcsHomoCount`,
  `Papers.arxiv_2307_09291.wcsHomoSet`, `Papers.arxiv_2307_09291.wcsDtmCount`,
  `Papers.arxiv_2307_09291.wcsDtmSet`.
- `Papers.arxiv_2307_09291.card_wcsHeteSet`, `Papers.arxiv_2307_09291.card_wcsHomoSet`,
  `Papers.arxiv_2307_09291.card_wcsDtmSet`,
  `Papers.arxiv_2307_09291.wcsDtmSet_subset_wcsHeteSet`,
  `Papers.arxiv_2307_09291.wcsDtmSet_subset_wcsHomoSet`.
- `Papers.arxiv_2307_09291.ebhCount`, `Papers.arxiv_2307_09291.ebhSet`,
  `Papers.arxiv_2307_09291.wcsEValue`, `Papers.arxiv_2307_09291.wcsDtmSet_eq_ebhSet`,
  `Papers.arxiv_2307_09291.wcsHeteSet_eq_ebhSet`,
  `Papers.arxiv_2307_09291.wcsHomoSet_eq_ebhSet`.

## Source correspondence

- Section 2.2, Definition 2.3: `IsPRDSKernel`, `IsTailPRDS`.
- Appendix C.2, Lemma C.2 (`\label{lem:prds}` and display (C.10)):
  `monotone_ite_scaledCoord_mem_of_isUpperSet`, `scaledRay_isTailPRDS`,
  `measureReal_wcsHomoCount_le_cond_le`, `cond_wcsHomoCount_le_mono`.
- Section 3.1, displays `\eqref{eq:R_hete}`, `\eqref{eq:R_homo}`, `\eqref{eq:R_dete}` and line 65:
  `wcsThreshold`, `wcsFirstStepSet`, `wcsEffectiveScore`, `wcsHeteCount`, `wcsHeteSet`,
  `wcsHomoCount`, `wcsHomoSet`, `wcsDtmCount`, `wcsDtmSet`, `card_wcsHeteSet`, `card_wcsHomoSet`,
  `card_wcsDtmSet`, `wcsDtmSet_subset_wcsHeteSet`, `wcsDtmSet_subset_wcsHomoSet`.
- Section 3.2, Remark 3.3 and display `\eqref{eq:eval}`: `ebhCount`, `ebhSet`, `wcsEValue`,
  `wcsDtmSet_eq_ebhSet`, `wcsHeteSet_eq_ebhSet`, `wcsHomoSet_eq_ebhSet`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Statistics
open scoped Finset

namespace Papers.arxiv_2307_09291

/-! ### Section 2.2 & Appendix C.2: Positive regression dependence on a subset (PRDS) -/

section PRDS

variable {ι Ω : Type*}

private theorem cond_real_apply [MeasurableSpace Ω] (μ : Measure Ω) {s t : Set Ω}
    (hs : MeasurableSet s) :
    (μ[|s]).real t = μ.real (t ∩ s) / μ.real s := by
  simp [Measure.real, cond_apply hs, Set.inter_comm, div_eq_inv_mul]

private theorem measureReal_cond_le_of_upper_diff [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A C₁ C₂ : Set Ω) (hsub : C₂ ⊆ C₁)
    (hdiff : (A ∩ (C₁ \ C₂)).Nonempty → C₂ ⊆ A) :
    μ.real (A ∩ C₁) * μ.real C₂ ≤ μ.real (A ∩ C₂) * μ.real C₁ := by
  by_cases hne : (A ∩ (C₁ \ C₂)).Nonempty
  · have hAC₂ : A ∩ C₂ = C₂ := Set.inter_eq_self_of_subset_right (hdiff hne)
    rw [hAC₂]
    exact (mul_le_mul_of_nonneg_right
      (measureReal_mono (μ := μ) (Set.inter_subset_right : A ∩ C₁ ⊆ C₁))
      measureReal_nonneg).trans_eq (mul_comm _ _)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hAC_eq : A ∩ C₁ = A ∩ C₂ := by
      ext ω
      refine ⟨fun ⟨hA, hC₁⟩ ↦ ⟨hA, by_contra fun hC₂ ↦ ?_⟩, fun ⟨hA, hC₂⟩ ↦ ⟨hA, hsub hC₂⟩⟩
      exact Set.notMem_empty ω (hne ▸ ⟨hA, hC₁, hC₂⟩)
    rw [hAC_eq]
    exact mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hsub) measureReal_nonneg

private theorem measureReal_cond_le_of_lower_diff [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A B₁ B₂ : Set Ω)
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) (hsub : B₁ ⊆ B₂)
    (hdiff : (A ∩ B₁).Nonempty → B₂ \ B₁ ⊆ A) :
    μ.real (A ∩ B₁) * μ.real B₂ ≤ μ.real (A ∩ B₂) * μ.real B₁ := by
  by_cases hne : (A ∩ B₁).Nonempty
  · have hB₂_un : B₁ ∪ (B₂ \ B₁) = B₂ := Set.union_sdiff_cancel hsub
    have hAB₂_un : (A ∩ B₁) ∪ (B₂ \ B₁) = A ∩ B₂ := by
      ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
      refine ⟨fun h ↦ ?_, fun ⟨hA, hB₂⟩ ↦ ?_⟩
      · rcases h with ⟨hA, hB₁⟩ | ⟨hB₂, hB₁⟩
        · exact ⟨hA, hsub hB₁⟩
        · exact ⟨hdiff hne ⟨hB₂, hB₁⟩, hB₂⟩
      · by_cases hB₁ : ω ∈ B₁
        · exact Or.inl ⟨hA, hB₁⟩
        · exact Or.inr ⟨hB₂, hB₁⟩
    have hμB₂ : μ.real B₂ = μ.real B₁ + μ.real (B₂ \ B₁) := by
      have h := measureReal_union (μ := μ) disjoint_sdiff_self_right (hB₂.diff hB₁)
      rwa [hB₂_un] at h
    have hμAB₂ : μ.real (A ∩ B₂) = μ.real (A ∩ B₁) + μ.real (B₂ \ B₁) := by
      have h := measureReal_union (μ := μ)
        (disjoint_sdiff_self_right.mono_left Set.inter_subset_right) (hB₂.diff hB₁)
      rwa [hAB₂_un] at h
    have hle : μ.real (A ∩ B₁) ≤ μ.real B₁ := measureReal_mono (μ := μ) Set.inter_subset_right
    have hpos : 0 ≤ μ.real (B₂ \ B₁) := measureReal_nonneg
    rw [hμB₂, hμAB₂]; nlinarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, measureReal_empty, zero_mul]; positivity

/-- Positive regression dependence on a subset (`PRDS`) in conditional-kernel form: `κ i x` is
monotone nondecreasing in `x ∈ S i` on every measurable upper set `D` for each `i ∈ I`. -/
def IsPRDSKernel [MeasurableSpace (ι → ℝ)]
    (κ : ι → ℝ → Measure (ι → ℝ)) (I : Set ι) (S : ι → Set ℝ) : Prop :=
  ∀ i ∈ I, ∀ D : Set (ι → ℝ), MeasurableSet D → IsUpperSet D →
    MonotoneOn (fun x ↦ (κ i x).real D) (S i)

/-- Definitional equality for `IsPRDSKernel`. -/
theorem isPRDSKernel_def [MeasurableSpace (ι → ℝ)]
    (κ : ι → ℝ → Measure (ι → ℝ)) (I : Set ι) (S : ι → Set ℝ) :
    IsPRDSKernel κ I S ↔
      ∀ i ∈ I, ∀ D : Set (ι → ℝ), MeasurableSet D → IsUpperSet D →
        MonotoneOn (fun x ↦ (κ i x).real D) (S i) :=
  Iff.rfl

/-- Event-level tail positive regression dependence on a subset (`PRDS`) for `X : Ω → ι → ℝ` on
`(Ω, μ)` with respect to `I : Set ι`: both `t ↦ ℙ(X ∈ D | X_i ≥ t)` and `t ↦ ℙ(X ∈ D | X_i ≤ t)`
are nondecreasing for every `i ∈ I` and every measurable upper set `D`. -/
def IsTailPRDS [MeasurableSpace Ω] [MeasurableSpace (ι → ℝ)]
    (μ : Measure Ω) (X : Ω → ι → ℝ) (I : Set ι) : Prop :=
  ∀ i ∈ I, ∀ D : Set (ι → ℝ), MeasurableSet D → IsUpperSet D →
    ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ≤ t₂ →
      (μ.real ({ω | X ω ∈ D} ∩ {ω | t₁ ≤ X ω i}) * μ.real {ω | t₂ ≤ X ω i} ≤
        μ.real ({ω | X ω ∈ D} ∩ {ω | t₂ ≤ X ω i}) * μ.real {ω | t₁ ≤ X ω i}) ∧
      (μ.real ({ω | X ω ∈ D} ∩ {ω | X ω i ≤ t₁}) * μ.real {ω | X ω i ≤ t₂} ≤
        μ.real ({ω | X ω ∈ D} ∩ {ω | X ω i ≤ t₂}) * μ.real {ω | X ω i ≤ t₁})

/-- Definitional equality for `IsTailPRDS`. -/
theorem isTailPRDS_def [MeasurableSpace Ω] [MeasurableSpace (ι → ℝ)]
    (μ : Measure Ω) (X : Ω → ι → ℝ) (I : Set ι) :
    IsTailPRDS μ X I ↔
      ∀ i ∈ I, ∀ D : Set (ι → ℝ), MeasurableSet D → IsUpperSet D →
        ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ≤ t₂ →
          (μ.real ({ω | X ω ∈ D} ∩ {ω | t₁ ≤ X ω i}) * μ.real {ω | t₂ ≤ X ω i} ≤
            μ.real ({ω | X ω ∈ D} ∩ {ω | t₂ ≤ X ω i}) * μ.real {ω | t₁ ≤ X ω i}) ∧
          (μ.real ({ω | X ω ∈ D} ∩ {ω | X ω i ≤ t₁}) * μ.real {ω | X ω i ≤ t₂} ≤
            μ.real ({ω | X ω ∈ D} ∩ {ω | X ω i ≤ t₂}) * μ.real {ω | X ω i ≤ t₁}) :=
  Iff.rfl

/-- Under `IsTailPRDS`, upper-tail conditional probabilities `ℙ(X ∈ D | X_i ≥ t)` of any measurable
increasing set `D` are nondecreasing in `t`. -/
theorem IsTailPRDS.cond_upperTail_le [MeasurableSpace Ω] [MeasurableSpace (ι → ℝ)]
    {μ : Measure Ω} {X : Ω → ι → ℝ} {I : Set ι} (hPRDS : IsTailPRDS μ X I)
    {i : ι} (hi : i ∈ I) (hXi : Measurable fun ω ↦ X ω i)
    {D : Set (ι → ℝ)} (hD_meas : MeasurableSet D) (hD_up : IsUpperSet D)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hpos₁ : 0 < μ.real {ω | t₁ ≤ X ω i}) (hpos₂ : 0 < μ.real {ω | t₂ ≤ X ω i}) :
    (μ[|{ω | t₁ ≤ X ω i}]).real {ω | X ω ∈ D} ≤
      (μ[|{ω | t₂ ≤ X ω i}]).real {ω | X ω ∈ D} := by
  rw [cond_real_apply μ (measurableSet_le measurable_const hXi),
    cond_real_apply μ (measurableSet_le measurable_const hXi), div_le_div_iff₀ hpos₁ hpos₂]
  exact (hPRDS i hi D hD_meas hD_up ht).1

/-- Under `IsTailPRDS`, lower-tail conditional probabilities `ℙ(X ∈ D | X_i ≤ t)` of any measurable
increasing set `D` are nondecreasing in `t`. -/
theorem IsTailPRDS.cond_lowerTail_le [MeasurableSpace Ω] [MeasurableSpace (ι → ℝ)]
    {μ : Measure Ω} {X : Ω → ι → ℝ} {I : Set ι} (hPRDS : IsTailPRDS μ X I)
    {i : ι} (hi : i ∈ I) (hXi : Measurable fun ω ↦ X ω i)
    {D : Set (ι → ℝ)} (hD_meas : MeasurableSet D) (hD_up : IsUpperSet D)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hpos₁ : 0 < μ.real {ω | X ω i ≤ t₁}) (hpos₂ : 0 < μ.real {ω | X ω i ≤ t₂}) :
    (μ[|{ω | X ω i ≤ t₁}]).real {ω | X ω ∈ D} ≤
      (μ[|{ω | X ω i ≤ t₂}]).real {ω | X ω ∈ D} := by
  rw [cond_real_apply μ (measurableSet_le hXi measurable_const),
    cond_real_apply μ (measurableSet_le hXi measurable_const), div_le_div_iff₀ hpos₁ hpos₂]
  exact (hPRDS i hi D hD_meas hD_up ht).2

private theorem measureReal_compl_inter [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ.real (Aᶜ ∩ B) = μ.real B - μ.real (A ∩ B) := by
  have hdisj : Disjoint (A ∩ B) (Aᶜ ∩ B) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.1 hx₁.1
  have hunion : (A ∩ B) ∪ (Aᶜ ∩ B) = B := by
    ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
  have hsum := measureReal_union (μ := μ) hdisj (hA.compl.inter hB)
  rw [hunion] at hsum; linarith

/-- Under `IsTailPRDS`, for any measurable decreasing set `L` (`IsLowerSet L`), upper-tail
conditional probabilities `ℙ(X ∈ L | X_i ≥ t)` are nonincreasing in `t`. -/
theorem IsTailPRDS.lowerSet_upperTail [MeasurableSpace Ω] [MeasurableSpace (ι → ℝ)]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ι → ℝ} {I : Set ι}
    (hX : Measurable X) (hXi : ∀ i, Measurable fun ω ↦ X ω i)
    (hPRDS : IsTailPRDS μ X I) {i : ι} (hi : i ∈ I)
    {L : Set (ι → ℝ)} (hL_meas : MeasurableSet L) (hL_low : IsLowerSet L)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    μ.real ({ω | X ω ∈ L} ∩ {ω | t₂ ≤ X ω i}) * μ.real {ω | t₁ ≤ X ω i} ≤
      μ.real ({ω | X ω ∈ L} ∩ {ω | t₁ ≤ X ω i}) * μ.real {ω | t₂ ≤ X ω i} := by
  have hup := (hPRDS i hi Lᶜ hL_meas.compl hL_low.compl ht).1
  have hA : MeasurableSet {ω | X ω ∈ L} := hL_meas.preimage hX
  have hB₁ : MeasurableSet {ω | t₁ ≤ X ω i} := measurableSet_le measurable_const (hXi i)
  have hB₂ : MeasurableSet {ω | t₂ ≤ X ω i} := measurableSet_le measurable_const (hXi i)
  change μ.real ({ω | X ω ∈ L}ᶜ ∩ {ω | t₁ ≤ X ω i}) * μ.real {ω | t₂ ≤ X ω i} ≤
    μ.real ({ω | X ω ∈ L}ᶜ ∩ {ω | t₂ ≤ X ω i}) * μ.real {ω | t₁ ≤ X ω i} at hup
  rw [measureReal_compl_inter μ hA hB₁, measureReal_compl_inter μ hA hB₂] at hup
  linarith

/-- Under `IsTailPRDS`, for any measurable decreasing set `L` (`IsLowerSet L`), lower-tail
conditional probabilities `ℙ(X ∈ L | X_i ≤ t)` are nonincreasing in `t`. -/
theorem IsTailPRDS.lowerSet_lowerTail [MeasurableSpace Ω] [MeasurableSpace (ι → ℝ)]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ι → ℝ} {I : Set ι}
    (hX : Measurable X) (hXi : ∀ i, Measurable fun ω ↦ X ω i)
    (hPRDS : IsTailPRDS μ X I) {i : ι} (hi : i ∈ I)
    {L : Set (ι → ℝ)} (hL_meas : MeasurableSet L) (hL_low : IsLowerSet L)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    μ.real ({ω | X ω ∈ L} ∩ {ω | X ω i ≤ t₂}) * μ.real {ω | X ω i ≤ t₁} ≤
      μ.real ({ω | X ω ∈ L} ∩ {ω | X ω i ≤ t₁}) * μ.real {ω | X ω i ≤ t₂} := by
  have hlo := (hPRDS i hi Lᶜ hL_meas.compl hL_low.compl ht).2
  have hA : MeasurableSet {ω | X ω ∈ L} := hL_meas.preimage hX
  have hB₁ : MeasurableSet {ω | X ω i ≤ t₁} := measurableSet_le (hXi i) measurable_const
  have hB₂ : MeasurableSet {ω | X ω i ≤ t₂} := measurableSet_le (hXi i) measurable_const
  change μ.real ({ω | X ω ∈ L}ᶜ ∩ {ω | X ω i ≤ t₁}) * μ.real {ω | X ω i ≤ t₂} ≤
    μ.real ({ω | X ω ∈ L}ᶜ ∩ {ω | X ω i ≤ t₂}) * μ.real {ω | X ω i ≤ t₁} at hlo
  rw [measureReal_compl_inter μ hA hB₁, measureReal_compl_inter μ hA hB₂] at hlo
  linarith

/-- Pointwise coordinate scaling map `x ↦ (l ↦ x * a l / a j)` is monotone when `a` is nonnegative
and `0 < a j`. -/
theorem monotone_scaledCoord_div {a : ι → ℝ} (ha : ∀ l, 0 ≤ a l) {j : ι} (haj : 0 < a j) :
    Monotone (fun x : ℝ ↦ fun l : ι ↦ x * a l / a j) := fun _ _ hx l ↦
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx (ha l)) haj.le

/-- Pointwise conditional distribution monotonicity for ray-scaled variables (Lemma C.2): for
nonnegative `a : ι → ℝ`, `0 < a j`, and any increasing set `D : Set (ι → ℝ)` (`IsUpperSet D`),
`x ↦ if (fun l ↦ x * a l / a j) ∈ D then (1 : ℝ) else 0` is monotone on `ℝ` (and hence
`MonotoneOn` on `Set.Ici 0` and `Set.Icc 0 (a j)`). -/
theorem monotone_ite_scaledCoord_mem_of_isUpperSet {a : ι → ℝ} (ha : ∀ l, 0 ≤ a l)
    {j : ι} (haj : 0 < a j) {D : Set (ι → ℝ)} [DecidablePred (· ∈ D)] (hD : IsUpperSet D) :
    Monotone (fun x : ℝ ↦ if (fun l : ι ↦ x * a l / a j) ∈ D then (1 : ℝ) else 0) := by
  intro x₁ x₂ hx
  by_cases h₁ : (fun l : ι ↦ x₁ * a l / a j) ∈ D
  · simp [h₁, hD (monotone_scaledCoord_div ha haj hx) h₁]
  · simp only [h₁, ↓reduceIte]; split_ifs <;> norm_num

/-- Pointwise conditional distribution monotonicity restricted to `Set.Ici 0`. -/
theorem monotoneOn_ite_scaledCoord_mem_Ici {a : ι → ℝ} (ha : ∀ l, 0 ≤ a l)
    {j : ι} (haj : 0 < a j) {D : Set (ι → ℝ)} [DecidablePred (· ∈ D)] (hD : IsUpperSet D) :
    MonotoneOn (fun x : ℝ ↦ if (fun l : ι ↦ x * a l / a j) ∈ D then (1 : ℝ) else 0)
      (Set.Ici 0) :=
  (monotone_ite_scaledCoord_mem_of_isUpperSet ha haj hD).monotoneOn _

/-- For any nonnegative constants `a : ι → ℝ` and any measurable real random variable `ξ : Ω → ℝ`
on a finite measure space `(Ω, μ)`, the ray-scaled vector `ω ↦ (l ↦ a l * ξ ω)` satisfies
`IsTailPRDS` on `Set.univ`. -/
theorem scaledRay_isTailPRDS [MeasurableSpace Ω] [MeasurableSpace (ι → ℝ)]
    (μ : Measure Ω) [IsFiniteMeasure μ] {a : ι → ℝ} (ha : ∀ l, 0 ≤ a l)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) :
    IsTailPRDS μ (fun ω l ↦ a l * ξ ω) Set.univ := by
  intro j _ D _ hD_up t₁ t₂ ht
  have hXj_meas : Measurable fun ω ↦ a j * ξ ω := measurable_const.mul hξ
  set A := {ω | (fun l ↦ a l * ξ ω) ∈ D}
  constructor
  · set C₁ := {ω | t₁ ≤ a j * ξ ω}
    set C₂ := {ω | t₂ ≤ a j * ξ ω}
    have hC₂_sub_C₁ : C₂ ⊆ C₁ := fun _ hω ↦ ht.trans hω
    by_cases haj : a j = 0
    · by_cases ht₂ : t₂ ≤ 0
      · have hC_eq : C₁ = C₂ := by ext ω; simp [C₁, C₂, haj, ht₂, ht.trans ht₂]
        rw [hC_eq]
      · have hC₂_em : C₂ = ∅ := by ext ω; simp [C₂, haj, not_le.mpr (lt_of_not_ge ht₂)]
        simp [hC₂_em]
    · have haj_pos : 0 < a j := lt_of_le_of_ne (ha j) (Ne.symm haj)
      refine measureReal_cond_le_of_upper_diff μ A C₁ C₂ hC₂_sub_C₁
        fun ⟨ω₀, hω₀A, _, hω₀C₂⟩ ω hωC₂ ↦ ?_
      have hξ_le : ξ ω₀ ≤ ξ ω :=
        le_of_lt ((mul_lt_mul_iff_right₀ haj_pos).mp ((lt_of_not_ge hω₀C₂).trans_le hωC₂))
      exact hD_up (fun l ↦ mul_le_mul_of_nonneg_left hξ_le (ha l)) hω₀A
  · set B₁ := {ω | a j * ξ ω ≤ t₁}
    set B₂ := {ω | a j * ξ ω ≤ t₂}
    have hB₁_sub_B₂ : B₁ ⊆ B₂ := fun _ hω ↦ hω.trans ht
    have hB₁_meas : MeasurableSet B₁ := measurableSet_le hXj_meas measurable_const
    have hB₂_meas : MeasurableSet B₂ := measurableSet_le hXj_meas measurable_const
    by_cases haj : a j = 0
    · by_cases ht₁ : 0 ≤ t₁
      · have hB_eq : B₁ = B₂ := by ext ω; simp [B₁, B₂, haj, ht₁, ht₁.trans ht]
        rw [hB_eq]
      · have hB₁_em : B₁ = ∅ := by ext ω; simp [B₁, haj, not_le.mpr (lt_of_not_ge ht₁)]
        simp [hB₁_em]
    · have haj_pos : 0 < a j := lt_of_le_of_ne (ha j) (Ne.symm haj)
      refine measureReal_cond_le_of_lower_diff μ A B₁ B₂ hB₁_meas hB₂_meas hB₁_sub_B₂
        fun ⟨ω₀, hω₀A, hω₀B₁⟩ ω ⟨_, hωB₁⟩ ↦ ?_
      have hξ_le : ξ ω₀ ≤ ξ ω :=
        le_of_lt ((mul_lt_mul_iff_right₀ haj_pos).mp (hω₀B₁.trans_lt (lt_of_not_ge hωB₁)))
      exact hD_up (fun l ↦ mul_le_mul_of_nonneg_left hξ_le (ha l)) hω₀A

end PRDS

/-! ### Section 3.1: Second-step WCS pruning procedures (`hete`, `homo`, `dtm`) -/

section PruningProcedures

variable {ι : Type*}

/-- The calibrated first-step threshold `s_j = q * k_loo j / #ι` for hypothesis `j : ι`. -/
noncomputable def wcsThreshold [Fintype ι] (q : ℝ) (k_loo : ι → ℕ) (j : ι) : ℝ :=
  q * (k_loo j : ℝ) / (Fintype.card ι : ℝ)

/-- Definitional equality for `wcsThreshold`. -/
theorem wcsThreshold_def [Fintype ι] (q : ℝ) (k_loo : ι → ℕ) (j : ι) :
    wcsThreshold q k_loo j = q * (k_loo j : ℝ) / (Fintype.card ι : ℝ) :=
  rfl

/-- `wcsThreshold` coincides with `bhThreshold ι q (k_loo j)`. -/
theorem wcsThreshold_eq_bhThreshold [Fintype ι] (q : ℝ) (k_loo : ι → ℕ) (j : ι) :
    wcsThreshold q k_loo j = bhThreshold ι q (k_loo j) :=
  rfl

/-- For `0 ≤ q`, the calibrated threshold `wcsThreshold q k_loo j` is nonnegative. -/
theorem wcsThreshold_nonneg [Fintype ι] {q : ℝ} (hq : 0 ≤ q) (k_loo : ι → ℕ) (j : ι) :
    0 ≤ wcsThreshold q k_loo j := by
  rw [wcsThreshold_def]; positivity

/-- The WCS first-step selection set `ℛ^{(1)} = {j | p j ≤ wcsThreshold q k_loo j}`. -/
noncomputable def wcsFirstStepSet [Fintype ι] (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) : Finset ι := by
  classical
  exact Finset.univ.filter fun j ↦ p j ≤ wcsThreshold q k_loo j

/-- Definitional equality for `wcsFirstStepSet`. -/
theorem wcsFirstStepSet_def [Fintype ι] (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) :
    wcsFirstStepSet q p k_loo =
      @Finset.filter ι (fun j ↦ p j ≤ wcsThreshold q k_loo j)
        (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =]
theorem mem_wcsFirstStepSet_iff [Fintype ι] (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (j : ι) :
    j ∈ wcsFirstStepSet q p k_loo ↔ p j ≤ wcsThreshold q k_loo j := by
  classical
  rw [wcsFirstStepSet_def, Finset.mem_filter]; simp

/-- The identity step-up critical value `r ↦ (r : ℝ)` used by second-step WCS pruning. -/
def idThreshold (r : ℕ) : ℝ :=
  (r : ℝ)

/-- Definitional equality for `idThreshold`. -/
theorem idThreshold_def (r : ℕ) : idThreshold r = (r : ℝ) :=
  rfl

/-- The identity threshold `r ↦ (r : ℝ)` is monotone. -/
theorem monotone_idThreshold : Monotone idThreshold :=
  fun _ _ h ↦ Nat.cast_le.mpr h

/-- Effective second-step pruning score: `ξ j * k_loo j` if `p j ≤ wcsThreshold q k_loo j`, and
`#ι + 1` otherwise. -/
noncomputable def wcsEffectiveScore [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (ξ : ι → ℝ) (j : ι) : ℝ := by
  classical
  exact if p j ≤ wcsThreshold q k_loo j then ξ j * (k_loo j : ℝ)
    else (Fintype.card ι : ℝ) + 1

/-- Definitional equality for `wcsEffectiveScore`. -/
theorem wcsEffectiveScore_def [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (ξ : ι → ℝ) (j : ι) :
    wcsEffectiveScore q p k_loo ξ j =
      if p j ≤ wcsThreshold q k_loo j then ξ j * (k_loo j : ℝ)
      else (Fintype.card ι : ℝ) + 1 := by
  classical
  rfl

/-- Congruence in the randomizer coordinate `ξ j` for `wcsEffectiveScore`. -/
theorem wcsEffectiveScore_congr_xi [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) {ξ₁ ξ₂ : ι → ℝ} {j : ι} (h : ξ₁ j = ξ₂ j) :
    wcsEffectiveScore q p k_loo ξ₁ j = wcsEffectiveScore q p k_loo ξ₂ j := by
  simp only [wcsEffectiveScore_def, h]

/-- For `r ≤ #ι`, `wcsEffectiveScore q p k_loo ξ j ≤ r` iff
`p j ≤ wcsThreshold q k_loo j ∧ ξ j * k_loo j ≤ r`. -/
theorem wcsEffectiveScore_le_natCast_iff [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (ξ : ι → ℝ) (j : ι)
    {r : ℕ} (hr : r ≤ Fintype.card ι) :
    wcsEffectiveScore q p k_loo ξ j ≤ (r : ℝ) ↔
      (p j ≤ wcsThreshold q k_loo j ∧ ξ j * (k_loo j : ℝ) ≤ (r : ℝ)) := by
  classical
  rw [wcsEffectiveScore_def]
  split_ifs with hp
  · simp [hp]
  · have hlt : (r : ℝ) < (Fintype.card ι : ℝ) + 1 := by
      have hr' : (r : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_le.mpr hr
      linarith
    simp [hp, not_le.mpr hlt]

/-- `wcsEffectiveScore` is monotone in the randomizer vector `ξ`. -/
theorem wcsEffectiveScore_mono_xi [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) {ξ₁ ξ₂ : ι → ℝ} (hξ : ∀ j, ξ₁ j ≤ ξ₂ j) (j : ι) :
    wcsEffectiveScore q p k_loo ξ₁ j ≤ wcsEffectiveScore q p k_loo ξ₂ j := by
  classical
  rw [wcsEffectiveScore_def, wcsEffectiveScore_def]
  split_ifs
  · exact mul_le_mul_of_nonneg_right (hξ j) (Nat.cast_nonneg _)
  · exact le_rfl

/-- The heterogeneous WCS pruning count `r_hete^*`. -/
noncomputable def wcsHeteCount [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (ξ : ι → ℝ) : ℕ :=
  stepUpCount idThreshold (wcsEffectiveScore q p k_loo ξ)

/-- Definitional equality for `wcsHeteCount`. -/
theorem wcsHeteCount_def [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (ξ : ι → ℝ) :
    wcsHeteCount q p k_loo ξ = stepUpCount idThreshold (wcsEffectiveScore q p k_loo ξ) :=
  rfl

/-- The heterogeneous WCS pruned rejection set `ℛ_hete`. -/
noncomputable def wcsHeteSet [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (ξ : ι → ℝ) : Finset ι :=
  stepUpSet idThreshold (wcsEffectiveScore q p k_loo ξ)

/-- Definitional equality for `wcsHeteSet`. -/
theorem wcsHeteSet_def [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (ξ : ι → ℝ) :
    wcsHeteSet q p k_loo ξ = stepUpSet idThreshold (wcsEffectiveScore q p k_loo ξ) :=
  rfl

/-- The homogeneous WCS pruning count `r_homo^*`. -/
noncomputable def wcsHomoCount [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (ξ₀ : ℝ) : ℕ :=
  wcsHeteCount q p k_loo (fun _ ↦ ξ₀)

/-- Definitional equality for `wcsHomoCount`. -/
theorem wcsHomoCount_def [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (ξ₀ : ℝ) :
    wcsHomoCount q p k_loo ξ₀ = wcsHeteCount q p k_loo (fun _ ↦ ξ₀) :=
  rfl

/-- The homogeneous WCS pruned rejection set `ℛ_homo`. -/
noncomputable def wcsHomoSet [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (ξ₀ : ℝ) : Finset ι :=
  wcsHeteSet q p k_loo (fun _ ↦ ξ₀)

/-- Definitional equality for `wcsHomoSet`. -/
theorem wcsHomoSet_def [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (ξ₀ : ℝ) :
    wcsHomoSet q p k_loo ξ₀ = wcsHeteSet q p k_loo (fun _ ↦ ξ₀) :=
  rfl

/-- The deterministic WCS pruning count `r_dtm^*`. -/
noncomputable def wcsDtmCount [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) : ℕ :=
  wcsHomoCount q p k_loo 1

/-- Definitional equality for `wcsDtmCount`. -/
theorem wcsDtmCount_def [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) :
    wcsDtmCount q p k_loo = wcsHomoCount q p k_loo 1 :=
  rfl

/-- The deterministic WCS pruned rejection set `ℛ_dtm`. -/
noncomputable def wcsDtmSet [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) : Finset ι :=
  wcsHomoSet q p k_loo 1

/-- Definitional equality for `wcsDtmSet`. -/
theorem wcsDtmSet_def [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) :
    wcsDtmSet q p k_loo = wcsHomoSet q p k_loo 1 :=
  rfl

/-- `wcsHeteCount` is bounded above by `#ι`. -/
theorem wcsHeteCount_le_card [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (ξ : ι → ℝ) :
    wcsHeteCount q p k_loo ξ ≤ Fintype.card ι :=
  stepUpCount_le_card _ _

/-- `wcsHomoCount` is bounded above by `#ι`. -/
theorem wcsHomoCount_le_card [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (ξ₀ : ℝ) :
    wcsHomoCount q p k_loo ξ₀ ≤ Fintype.card ι :=
  stepUpCount_le_card _ _

/-- `wcsDtmCount` is bounded above by `#ι`. -/
theorem wcsDtmCount_le_card [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) :
    wcsDtmCount q p k_loo ≤ Fintype.card ι :=
  stepUpCount_le_card _ _

/-- Explicit maximization formula for `wcsHeteCount` (`\eqref{eq:R_hete}`). -/
theorem wcsHeteCount_eq_sup [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (ξ : ι → ℝ) :
    wcsHeteCount q p k_loo ξ = (Finset.Icc 1 (Fintype.card ι)).sup fun r ↦
      if r ≤ #(@Finset.filter ι
        (fun j ↦ p j ≤ wcsThreshold q k_loo j ∧ ξ j * (k_loo j : ℝ) ≤ (r : ℝ))
        (Classical.decPred _) Finset.univ) then r else 0 := by
  classical
  rw [wcsHeteCount_def, stepUpCount_def]
  refine Finset.sup_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ Fintype.card ι := (Finset.mem_Icc.mp hr).2
  have hcard :
      #(@Finset.filter ι (fun j ↦ wcsEffectiveScore q p k_loo ξ j ≤ idThreshold r)
          (Classical.decPred _) Finset.univ) =
        #(@Finset.filter ι
          (fun j ↦ p j ≤ wcsThreshold q k_loo j ∧ ξ j * (k_loo j : ℝ) ≤ (r : ℝ))
          (Classical.decPred _) Finset.univ) := by
    refine congrArg Finset.card (Finset.ext fun j ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [idThreshold_def]
    exact wcsEffectiveScore_le_natCast_iff q p k_loo ξ j hr_le
  rw [hcard]

/-- Explicit maximization formula for `wcsHomoCount` (`\eqref{eq:R_homo}`). -/
theorem wcsHomoCount_eq_sup [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (ξ₀ : ℝ) :
    wcsHomoCount q p k_loo ξ₀ = (Finset.Icc 1 (Fintype.card ι)).sup fun r ↦
      if r ≤ #(@Finset.filter ι
        (fun j ↦ p j ≤ wcsThreshold q k_loo j ∧ ξ₀ * (k_loo j : ℝ) ≤ (r : ℝ))
        (Classical.decPred _) Finset.univ) then r else 0 :=
  wcsHeteCount_eq_sup q p k_loo (fun _ ↦ ξ₀)

/-- Explicit maximization formula for `wcsDtmCount` (`\eqref{eq:R_dete}`). -/
theorem wcsDtmCount_eq_sup [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) :
    wcsDtmCount q p k_loo = (Finset.Icc 1 (Fintype.card ι)).sup fun r ↦
      if r ≤ #(@Finset.filter ι
        (fun j ↦ p j ≤ wcsThreshold q k_loo j ∧ (k_loo j : ℝ) ≤ (r : ℝ))
        (Classical.decPred _) Finset.univ) then r else 0 := by
  simpa [wcsDtmCount_def, one_mul] using wcsHomoCount_eq_sup q p k_loo 1

@[simp, grind =]
theorem mem_wcsHeteSet_iff [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (ξ : ι → ℝ) (j : ι) :
    j ∈ wcsHeteSet q p k_loo ξ ↔
      0 < wcsHeteCount q p k_loo ξ ∧
        p j ≤ wcsThreshold q k_loo j ∧
        ξ j * (k_loo j : ℝ) ≤ (wcsHeteCount q p k_loo ξ : ℝ) := by
  rw [wcsHeteSet_def, mem_stepUpSet_iff, ← wcsHeteCount_def, idThreshold_def,
    wcsEffectiveScore_le_natCast_iff q p k_loo ξ j (wcsHeteCount_le_card q p k_loo ξ)]

@[simp, grind =]
theorem mem_wcsHomoSet_iff [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (ξ₀ : ℝ) (j : ι) :
    j ∈ wcsHomoSet q p k_loo ξ₀ ↔
      0 < wcsHomoCount q p k_loo ξ₀ ∧
        p j ≤ wcsThreshold q k_loo j ∧
        ξ₀ * (k_loo j : ℝ) ≤ (wcsHomoCount q p k_loo ξ₀ : ℝ) :=
  mem_wcsHeteSet_iff q p k_loo (fun _ ↦ ξ₀) j

@[simp, grind =]
theorem mem_wcsDtmSet_iff [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (j : ι) :
    j ∈ wcsDtmSet q p k_loo ↔
      0 < wcsDtmCount q p k_loo ∧
        p j ≤ wcsThreshold q k_loo j ∧
        (k_loo j : ℝ) ≤ (wcsDtmCount q p k_loo : ℝ) := by
  simp [wcsDtmSet_def, wcsDtmCount_def, one_mul]

/-- Self-consistency of heterogeneous WCS pruning: `#(wcsHeteSet q p k_loo ξ) = wcsHeteCount`. -/
theorem card_wcsHeteSet [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (ξ : ι → ℝ) :
    #(wcsHeteSet q p k_loo ξ) = wcsHeteCount q p k_loo ξ :=
  card_stepUpSet (monotone_idThreshold.monotoneOn _) _

/-- Self-consistency of homogeneous WCS pruning: `#(wcsHomoSet q p k_loo ξ₀) = wcsHomoCount`. -/
theorem card_wcsHomoSet [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (ξ₀ : ℝ) :
    #(wcsHomoSet q p k_loo ξ₀) = wcsHomoCount q p k_loo ξ₀ :=
  card_wcsHeteSet q p k_loo (fun _ ↦ ξ₀)

/-- Self-consistency of deterministic WCS pruning: `#(wcsDtmSet q p k_loo) = wcsDtmCount`. -/
theorem card_wcsDtmSet [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) :
    #(wcsDtmSet q p k_loo) = wcsDtmCount q p k_loo :=
  card_wcsHomoSet q p k_loo 1

/-- Every hypothesis selected by heterogeneous pruning belongs to `wcsFirstStepSet`. -/
theorem wcsHeteSet_subset_wcsFirstStepSet [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (ξ : ι → ℝ) :
    wcsHeteSet q p k_loo ξ ⊆ wcsFirstStepSet q p k_loo :=
  fun _ hj ↦ (mem_wcsFirstStepSet_iff _ _ _ _).mpr ((mem_wcsHeteSet_iff _ _ _ _ _).mp hj).2.1

/-- Every hypothesis selected by homogeneous pruning belongs to `wcsFirstStepSet`. -/
theorem wcsHomoSet_subset_wcsFirstStepSet [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (ξ₀ : ℝ) :
    wcsHomoSet q p k_loo ξ₀ ⊆ wcsFirstStepSet q p k_loo :=
  wcsHeteSet_subset_wcsFirstStepSet q p k_loo (fun _ ↦ ξ₀)

/-- Every hypothesis selected by deterministic pruning belongs to `wcsFirstStepSet`. -/
theorem wcsDtmSet_subset_wcsFirstStepSet [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) :
    wcsDtmSet q p k_loo ⊆ wcsFirstStepSet q p k_loo :=
  wcsHomoSet_subset_wcsFirstStepSet q p k_loo 1

/-- The heterogeneous WCS pruning count is antitone in the randomizer vector `ξ`. -/
theorem wcsHeteCount_anti_xi [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) {ξ₁ ξ₂ : ι → ℝ} (hξ : ∀ j, ξ₁ j ≤ ξ₂ j) :
    wcsHeteCount q p k_loo ξ₂ ≤ wcsHeteCount q p k_loo ξ₁ :=
  stepUpCount_anti_pvalues idThreshold (wcsEffectiveScore_mono_xi q p k_loo hξ)

/-- The heterogeneous WCS pruned rejection set is antitone in the randomizer vector `ξ`. -/
theorem wcsHeteSet_anti_xi [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) {ξ₁ ξ₂ : ι → ℝ} (hξ : ∀ j, ξ₁ j ≤ ξ₂ j) :
    wcsHeteSet q p k_loo ξ₂ ⊆ wcsHeteSet q p k_loo ξ₁ :=
  stepUpSet_anti_pvalues (monotone_idThreshold.monotoneOn _)
    (wcsEffectiveScore_mono_xi q p k_loo hξ)

/-- The homogeneous WCS pruning count is antitone in the scalar randomizer `ξ₀`. -/
theorem wcsHomoCount_anti_xi [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) {ξ₁ ξ₂ : ℝ} (hξ : ξ₁ ≤ ξ₂) :
    wcsHomoCount q p k_loo ξ₂ ≤ wcsHomoCount q p k_loo ξ₁ :=
  wcsHeteCount_anti_xi q p k_loo fun _ ↦ hξ

/-- The homogeneous WCS pruned rejection set is antitone in the scalar randomizer `ξ₀`. -/
theorem wcsHomoSet_anti_xi [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) {ξ₁ ξ₂ : ℝ} (hξ : ξ₁ ≤ ξ₂) :
    wcsHomoSet q p k_loo ξ₂ ⊆ wcsHomoSet q p k_loo ξ₁ :=
  wcsHeteSet_anti_xi q p k_loo fun _ ↦ hξ

/-- Random pruning inclusion `ℛ_dtm ⊆ ℛ_hete` when `ξ j ≤ 1` for all `j`. -/
theorem wcsDtmSet_subset_wcsHeteSet [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) {ξ : ι → ℝ} (hξ : ∀ j, ξ j ≤ 1) :
    wcsDtmSet q p k_loo ⊆ wcsHeteSet q p k_loo ξ :=
  wcsHeteSet_anti_xi q p k_loo hξ

/-- Random pruning inclusion `ℛ_dtm ⊆ ℛ_homo` when `ξ₀ ≤ 1`. -/
theorem wcsDtmSet_subset_wcsHomoSet [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) {ξ₀ : ℝ} (hξ₀ : ξ₀ ≤ 1) :
    wcsDtmSet q p k_loo ⊆ wcsHomoSet q p k_loo ξ₀ :=
  wcsHomoSet_anti_xi q p k_loo hξ₀

/-- The leave-one-out heterogeneous pruning count `|ℛ_{ξ_j → 0}|` at coordinate `j : ι`. -/
noncomputable def wcsHeteLeaveOneOutCount [Fintype ι] [DecidableEq ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (ξ : ι → ℝ) (j : ι) : ℕ :=
  stepUpLeaveOneOutCount idThreshold (wcsEffectiveScore q p k_loo ξ) j

/-- Definitional equality for `wcsHeteLeaveOneOutCount`. -/
theorem wcsHeteLeaveOneOutCount_def [Fintype ι] [DecidableEq ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (ξ : ι → ℝ) (j : ι) :
    wcsHeteLeaveOneOutCount q p k_loo ξ j =
      stepUpLeaveOneOutCount idThreshold (wcsEffectiveScore q p k_loo ξ) j :=
  rfl

/-- Leave-one-out characterization of heterogeneous pruning for `1 ≤ k ≤ #ι`. -/
theorem mem_wcsHeteSet_and_card_eq_iff [Fintype ι] [DecidableEq ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (ξ : ι → ℝ) {j : ι}
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ Fintype.card ι) :
    (j ∈ wcsHeteSet q p k_loo ξ ∧ #(wcsHeteSet q p k_loo ξ) = k) ↔
      ((p j ≤ wcsThreshold q k_loo j ∧ ξ j * (k_loo j : ℝ) ≤ (k : ℝ)) ∧
        wcsHeteLeaveOneOutCount q p k_loo ξ j = k) := by
  rw [wcsHeteSet_def, wcsHeteLeaveOneOutCount_def,
    mem_stepUpSet_and_card_eq_iff (monotone_idThreshold.monotoneOn _) _ hk₁ hk₂,
    idThreshold_def, wcsEffectiveScore_le_natCast_iff q p k_loo ξ j hk₂]

/-- When `p j ≤ wcsThreshold q k_loo j`, `wcsHeteLeaveOneOutCount` equals the heterogeneous
pruning count with `ξ_j` replaced by `0`. -/
theorem wcsHeteLeaveOneOutCount_eq_wcsHeteCount_update_zero [Fintype ι] [DecidableEq ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (ξ : ι → ℝ) {j : ι}
    (hpj : p j ≤ wcsThreshold q k_loo j) :
    wcsHeteLeaveOneOutCount q p k_loo ξ j =
      wcsHeteCount q p k_loo (Function.update ξ j 0) := by
  have hscore_j (k : ℕ) (hk₂ : k ≤ Fintype.card ι) :
      wcsEffectiveScore q p k_loo (Function.update ξ j 0) j ≤ idThreshold k := by
    rw [idThreshold_def, wcsEffectiveScore_le_natCast_iff _ _ _ _ _ hk₂]
    exact ⟨hpj, by simp⟩
  have hloo_eq : wcsHeteLeaveOneOutCount q p k_loo ξ j =
      wcsHeteLeaveOneOutCount q p k_loo (Function.update ξ j 0) j := by
    rw [wcsHeteLeaveOneOutCount_def, wcsHeteLeaveOneOutCount_def]
    exact stepUpLeaveOneOutCount_congr idThreshold fun l hlj ↦
      wcsEffectiveScore_congr_xi q p k_loo (Function.update_of_ne hlj _ _).symm
  rw [hloo_eq]
  set k := wcsHeteLeaveOneOutCount q p k_loo (Function.update ξ j 0) j
  have hk₁ : 1 ≤ k := one_le_stepUpLeaveOneOutCount idThreshold _ j
  have hk₂ : k ≤ Fintype.card ι := stepUpLeaveOneOutCount_le_card idThreshold _ j
  have hmem := (mem_stepUpSet_and_card_eq_iff (monotone_idThreshold.monotoneOn _)
    (wcsEffectiveScore q p k_loo (Function.update ξ j 0)) hk₁ hk₂ (i := j)).mpr
    ⟨hscore_j k hk₂, rfl⟩
  rw [← card_wcsHeteSet, wcsHeteSet_def, hmem.2]

/-- Conditional PRDS inequality for homogeneous WCS pruning (display (C.10) in Lemma C.1):
`ℙ(|ℛ_homo(ξ)| ≤ k ∧ ξ k_loo j ≤ k) ℙ(ξ k_loo j ≤ k + 1) ≤
  ℙ(|ℛ_homo(ξ)| ≤ k ∧ ξ k_loo j ≤ k + 1) ℙ(ξ k_loo j ≤ k)`. -/
theorem measureReal_wcsHomoCount_le_cond_le {Ω : Type*} [MeasurableSpace Ω]
    [Fintype ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (j : ι) (k : ℕ) :
    μ.real ({ω | wcsHomoCount q p k_loo (ξ ω) ≤ k} ∩ {ω | ξ ω * (k_loo j : ℝ) ≤ (k : ℝ)}) *
        μ.real {ω | ξ ω * (k_loo j : ℝ) ≤ (k + 1 : ℝ)} ≤
      μ.real ({ω | wcsHomoCount q p k_loo (ξ ω) ≤ k} ∩ {ω | ξ ω * (k_loo j : ℝ) ≤ (k + 1 : ℝ)}) *
        μ.real {ω | ξ ω * (k_loo j : ℝ) ≤ (k : ℝ)} := by
  let A := {ω | wcsHomoCount q p k_loo (ξ ω) ≤ k}
  let B₁ := {ω | ξ ω * (k_loo j : ℝ) ≤ (k : ℝ)}
  let B₂ := {ω | ξ ω * (k_loo j : ℝ) ≤ (k + 1 : ℝ)}
  have hB₁_sub_B₂ : B₁ ⊆ B₂ := fun _ hω ↦
    le_trans hω (le_add_of_nonneg_right (zero_le_one' ℝ))
  have hB₁_meas : MeasurableSet B₁ := measurableSet_le (hξ.mul_const _) measurable_const
  have hB₂_meas : MeasurableSet B₂ := measurableSet_le (hξ.mul_const _) measurable_const
  by_cases hkj : k_loo j = 0
  · have h1 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h2 : (0 : ℝ) ≤ (k + 1 : ℝ) := by positivity
    have hB_eq : B₁ = B₂ := by ext ω; simp [B₁, B₂, hkj, h1, h2]
    change μ.real (A ∩ B₁) * μ.real B₂ ≤ μ.real (A ∩ B₂) * μ.real B₁
    rw [hB_eq]
  · have hkj_pos : (0 : ℝ) < (k_loo j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hkj)
    refine measureReal_cond_le_of_lower_diff μ A B₁ B₂ hB₁_meas hB₂_meas hB₁_sub_B₂
      fun ⟨ω₀, hω₀A, hω₀B₁⟩ ω ⟨_, hωB₁⟩ ↦ ?_
    have hξ_le : ξ ω₀ ≤ ξ ω :=
      le_of_lt ((mul_lt_mul_iff_left₀ hkj_pos).mp (hω₀B₁.trans_lt (lt_of_not_ge hωB₁)))
    exact (wcsHomoCount_anti_xi q p k_loo hξ_le).trans hω₀A

/-- Conditional probability form of display (C.10):
`ℙ(|ℛ_homo(ξ)| ≤ k | ξ k_loo j ≤ k) ≤ ℙ(|ℛ_homo(ξ)| ≤ k | ξ k_loo j ≤ k + 1)`. -/
theorem cond_wcsHomoCount_le_mono {Ω : Type*} [MeasurableSpace Ω]
    [Fintype ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (j : ι) (k : ℕ)
    (hpos₁ : 0 < μ.real {ω | ξ ω * (k_loo j : ℝ) ≤ (k : ℝ)})
    (hpos₂ : 0 < μ.real {ω | ξ ω * (k_loo j : ℝ) ≤ (k + 1 : ℝ)}) :
    (μ[|{ω | ξ ω * (k_loo j : ℝ) ≤ (k : ℝ)}]).real
        {ω | wcsHomoCount q p k_loo (ξ ω) ≤ k} ≤
      (μ[|{ω | ξ ω * (k_loo j : ℝ) ≤ (k + 1 : ℝ)}]).real
        {ω | wcsHomoCount q p k_loo (ξ ω) ≤ k} := by
  have hB₁ : MeasurableSet {ω | ξ ω * (k_loo j : ℝ) ≤ (k : ℝ)} :=
    measurableSet_le (hξ.mul_const _) measurable_const
  have hB₂ : MeasurableSet {ω | ξ ω * (k_loo j : ℝ) ≤ (k + 1 : ℝ)} :=
    measurableSet_le (hξ.mul_const _) measurable_const
  rw [cond_real_apply μ hB₁, cond_real_apply μ hB₂, div_le_div_iff₀ hpos₁ hpos₂]
  exact measureReal_wcsHomoCount_le_cond_le μ q p k_loo hξ j k

end PruningProcedures

/-! ### Section 3.2, Remark 3.3: Connection to the eBH procedure -/

section EBH

variable {ι : Type*}

/-- The e-value Benjamini--Hochberg (`eBH`) step-up rejection count at level `q`:
`max {k ∈ {1, ..., #ι} | #{j | e j ≥ #ι / (q * k)} ≥ k}`, or `0` if none exists. -/
noncomputable def ebhCount [Fintype ι] (q : ℝ) (e : ι → ℝ) : ℕ := by
  classical
  exact (Finset.Icc 1 (Fintype.card ι)).sup fun k ↦
    if k ≤ #(Finset.univ.filter fun j ↦ (Fintype.card ι : ℝ) / (q * (k : ℝ)) ≤ e j)
    then k else 0

/-- Definitional equality for `ebhCount`. -/
theorem ebhCount_def [Fintype ι] (q : ℝ) (e : ι → ℝ) :
    ebhCount q e = (Finset.Icc 1 (Fintype.card ι)).sup fun k ↦
      if k ≤ #(@Finset.filter ι (fun j ↦ (Fintype.card ι : ℝ) / (q * (k : ℝ)) ≤ e j)
        (Classical.decPred _) Finset.univ) then k else 0 := by
  classical
  unfold ebhCount; refine Finset.sup_congr rfl fun k _ ↦ ?_; congr! 1

/-- `ebhCount` is bounded above by `#ι`. -/
theorem ebhCount_le_card [Fintype ι] (q : ℝ) (e : ι → ℝ) :
    ebhCount q e ≤ Fintype.card ι := by
  classical
  unfold ebhCount
  refine Finset.sup_le fun k hk ↦ ?_
  split_ifs
  · exact (Finset.mem_Icc.mp hk).2
  · exact Nat.zero_le _

/-- The e-value Benjamini--Hochberg (`eBH`) rejection set `{j | e j ≥ #ι / (q * ebhCount q e)}`
(and `∅` when `ebhCount q e = 0`). -/
noncomputable def ebhSet [Fintype ι] (q : ℝ) (e : ι → ℝ) : Finset ι := by
  classical
  exact if ebhCount q e = 0 then ∅
    else Finset.univ.filter fun j ↦ (Fintype.card ι : ℝ) / (q * (ebhCount q e : ℝ)) ≤ e j

/-- Definitional equality for `ebhSet`. -/
theorem ebhSet_def [Fintype ι] (q : ℝ) (e : ι → ℝ) :
    ebhSet q e =
      if ebhCount q e = 0 then ∅
      else @Finset.filter ι (fun j ↦ (Fintype.card ι : ℝ) / (q * (ebhCount q e : ℝ)) ≤ e j)
        (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =]
theorem mem_ebhSet_iff [Fintype ι] (q : ℝ) (e : ι → ℝ) (j : ι) :
    j ∈ ebhSet q e ↔
      0 < ebhCount q e ∧ (Fintype.card ι : ℝ) / (q * (ebhCount q e : ℝ)) ≤ e j := by
  classical
  rw [ebhSet_def]
  by_cases h0 : ebhCount q e = 0 <;> simp [h0, Nat.pos_iff_ne_zero]

/-- The WCS calibrated e-value `e_j = 1_{p_j ≤ s_j} / s_j` (`\eqref{eq:eval}`). -/
noncomputable def wcsEValue [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (j : ι) : ℝ := by
  classical
  exact if p j ≤ wcsThreshold q k_loo j then 1 / wcsThreshold q k_loo j else 0

/-- Definitional equality for `wcsEValue`. -/
theorem wcsEValue_def [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (j : ι) :
    wcsEValue q p k_loo j =
      if p j ≤ wcsThreshold q k_loo j then 1 / wcsThreshold q k_loo j else 0 := by
  classical
  rfl

/-- For `0 ≤ q`, every WCS calibrated e-value is nonnegative. -/
theorem wcsEValue_nonneg [Fintype ι]
    {q : ℝ} (hq : 0 ≤ q) (p : ι → ℝ) (k_loo : ι → ℕ) (j : ι) :
    0 ≤ wcsEValue q p k_loo j := by
  classical
  rw [wcsEValue_def]
  split_ifs
  · exact one_div_nonneg.mpr (wcsThreshold_nonneg hq k_loo j)
  · exact le_rfl

private theorem wcsEffectiveScore_le_iff_le_wcsEValue_div [Fintype ι]
    {q : ℝ} (hq : 0 < q) (p : ι → ℝ) {k_loo : ι → ℕ} (hk_loo : ∀ j, 1 ≤ k_loo j)
    {ξ : ι → ℝ} (hξ : ∀ j, 0 < ξ j) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ Fintype.card ι)
    (j : ι) :
    (Fintype.card ι : ℝ) / (q * (k : ℝ)) ≤ wcsEValue q p k_loo j / ξ j ↔
      (p j ≤ wcsThreshold q k_loo j ∧ ξ j * (k_loo j : ℝ) ≤ (k : ℝ)) := by
  classical
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (hk₁.trans hk₂)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk₁
  have hkj_pos : (0 : ℝ) < (k_loo j : ℝ) := Nat.cast_pos.mpr (hk_loo j)
  have hξ_pos : 0 < ξ j := hξ j
  have hqk_pos : 0 < q * (k : ℝ) := mul_pos hq hk_pos
  have hlhs_pos : 0 < (Fintype.card ι : ℝ) / (q * (k : ℝ)) := div_pos hm_pos hqk_pos
  rw [wcsEValue_def]
  split_ifs with hp
  · rw [wcsThreshold_def, one_div_div, div_div,
      div_le_div_iff₀ hqk_pos (mul_pos (mul_pos hq hkj_pos) hξ_pos)]
    refine ⟨fun h ↦ ⟨hp, ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
    · have h' : (Fintype.card ι : ℝ) * q * (ξ j * (k_loo j : ℝ)) ≤
          (Fintype.card ι : ℝ) * q * (k : ℝ) := by linarith
      exact le_of_mul_le_mul_left h' (mul_pos hm_pos hq)
    · have h' := mul_le_mul_of_nonneg_left h (mul_pos hm_pos hq).le
      linarith
  · simp [hp, zero_div, not_le.mpr hlhs_pos]

/-- Heterogeneous WCS pruning count coincides with `ebhCount` on `wcsEValue / ξ`. -/
theorem wcsHeteCount_eq_ebhCount [Fintype ι]
    {q : ℝ} (hq : 0 < q) (p : ι → ℝ) {k_loo : ι → ℕ} (hk_loo : ∀ j, 1 ≤ k_loo j)
    {ξ : ι → ℝ} (hξ : ∀ j, 0 < ξ j) :
    wcsHeteCount q p k_loo ξ = ebhCount q (fun j ↦ wcsEValue q p k_loo j / ξ j) := by
  classical
  rw [wcsHeteCount_eq_sup, ebhCount_def]
  refine Finset.sup_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hcard :
      #(@Finset.filter ι
          (fun j ↦ p j ≤ wcsThreshold q k_loo j ∧ ξ j * (k_loo j : ℝ) ≤ (k : ℝ))
          (Classical.decPred _) Finset.univ) =
        #(@Finset.filter ι
          (fun j ↦ (Fintype.card ι : ℝ) / (q * (k : ℝ)) ≤ wcsEValue q p k_loo j / ξ j)
          (Classical.decPred _) Finset.univ) := by
    refine congrArg Finset.card (Finset.ext fun j ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (wcsEffectiveScore_le_iff_le_wcsEValue_div hq p hk_loo hξ hk.1 hk.2 j).symm
  rw [hcard]

/-- Remark 3.3 (heterogeneous case): `wcsHeteSet q p k_loo ξ` equals
`ebhSet q (fun j ↦ wcsEValue q p k_loo j / ξ j)`. -/
theorem wcsHeteSet_eq_ebhSet [Fintype ι]
    {q : ℝ} (hq : 0 < q) (p : ι → ℝ) {k_loo : ι → ℕ} (hk_loo : ∀ j, 1 ≤ k_loo j)
    {ξ : ι → ℝ} (hξ : ∀ j, 0 < ξ j) :
    wcsHeteSet q p k_loo ξ = ebhSet q (fun j ↦ wcsEValue q p k_loo j / ξ j) := by
  ext j
  rw [mem_wcsHeteSet_iff, mem_ebhSet_iff, ← wcsHeteCount_eq_ebhCount hq p hk_loo hξ]
  by_cases hpos : 0 < wcsHeteCount q p k_loo ξ
  · have hle : wcsHeteCount q p k_loo ξ ≤ Fintype.card ι := wcsHeteCount_le_card q p k_loo ξ
    simp [hpos, wcsEffectiveScore_le_iff_le_wcsEValue_div hq p hk_loo hξ hpos hle j]
  · simp [hpos]

/-- Homogeneous WCS pruning count coincides with `ebhCount` on `wcsEValue / ξ₀`. -/
theorem wcsHomoCount_eq_ebhCount [Fintype ι]
    {q : ℝ} (hq : 0 < q) (p : ι → ℝ) {k_loo : ι → ℕ} (hk_loo : ∀ j, 1 ≤ k_loo j)
    {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) :
    wcsHomoCount q p k_loo ξ₀ = ebhCount q (fun j ↦ wcsEValue q p k_loo j / ξ₀) :=
  wcsHeteCount_eq_ebhCount hq p hk_loo fun _ ↦ hξ₀

/-- Remark 3.3 (homogeneous case): `wcsHomoSet q p k_loo ξ₀` equals
`ebhSet q (fun j ↦ wcsEValue q p k_loo j / ξ₀)`. -/
theorem wcsHomoSet_eq_ebhSet [Fintype ι]
    {q : ℝ} (hq : 0 < q) (p : ι → ℝ) {k_loo : ι → ℕ} (hk_loo : ∀ j, 1 ≤ k_loo j)
    {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) :
    wcsHomoSet q p k_loo ξ₀ = ebhSet q (fun j ↦ wcsEValue q p k_loo j / ξ₀) :=
  wcsHeteSet_eq_ebhSet hq p hk_loo fun _ ↦ hξ₀

/-- Deterministic WCS pruning count coincides with `ebhCount` on `wcsEValue q p k_loo`. -/
theorem wcsDtmCount_eq_ebhCount [Fintype ι]
    {q : ℝ} (hq : 0 < q) (p : ι → ℝ) {k_loo : ι → ℕ} (hk_loo : ∀ j, 1 ≤ k_loo j) :
    wcsDtmCount q p k_loo = ebhCount q (wcsEValue q p k_loo) := by
  simpa [wcsDtmCount_def, div_one] using wcsHomoCount_eq_ebhCount hq p hk_loo zero_lt_one

/-- Remark 3.3 (deterministic case): `wcsDtmSet q p k_loo` equals
`ebhSet q (wcsEValue q p k_loo)`. -/
theorem wcsDtmSet_eq_ebhSet [Fintype ι]
    {q : ℝ} (hq : 0 < q) (p : ι → ℝ) {k_loo : ι → ℕ} (hk_loo : ∀ j, 1 ≤ k_loo j) :
    wcsDtmSet q p k_loo = ebhSet q (wcsEValue q p k_loo) := by
  simpa [wcsDtmSet_def, div_one] using wcsHomoSet_eq_ebhSet hq p hk_loo zero_lt_one

end EBH

end Papers.arxiv_2307_09291
