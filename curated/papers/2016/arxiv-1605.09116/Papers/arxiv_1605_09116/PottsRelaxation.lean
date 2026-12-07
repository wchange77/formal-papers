module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baoli Shi, Zhi-Feng Pang, and Jing Xu,
   "Image segmentation based on the hybrid total variation model and the K-means clustering
   strategy", arXiv:1605.09116 (v1), https://arxiv.org/abs/1605.09116. Original paper copyright
   (c) 2016 Baoli Shi, Zhi-Feng Pang, and Jing Xu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1605_09116.KMeansThresholding
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.BoundedVariation.Perimeter

/-!
# Multiphase Potts Model and Convex Unit-Simplex Relaxation

Formalization under standard Lean axioms of Section 2.3 (the multiphase Potts segmentation model,
its convex unit-simplex relaxation, non-uniqueness of non-binary relaxed minimizers, and
largest-component binary rounding) from Baoli Shi, Zhi-Feng Pang, and Jing Xu, *Image segmentation
based on the hybrid total variation model and the K-means clustering strategy*
(`arXiv:1605.09116v1`).

## Main declarations

- `Papers.arxiv_1605_09116.IsBinarySimplexField`,
  `Papers.arxiv_1605_09116.IsRelaxedSimplexField`,
  `Papers.arxiv_1605_09116.IsBinarySimplexField.isRelaxedSimplexField`,
  `Papers.arxiv_1605_09116.convex_isRelaxedSimplexField`,
  `Papers.arxiv_1605_09116.not_convex_isBinarySimplexField`: binary (`\mathcal{C}_1`) and relaxed
  (`\mathcal{C}`) simplex admissible label-field sets, convexity of `\mathcal{C}`, and
  non-convexity of `\mathcal{C}_1`.
- `Papers.arxiv_1605_09116.labelIndicatorField`,
  `Papers.arxiv_1605_09116.isBinarySimplexField_labelIndicatorField`,
  `Papers.arxiv_1605_09116.totalVariationOn_labelIndicatorField`: pixel-labeling indicator fields
  and identification of their total variation with De Giorgi region perimeter.
- `Papers.arxiv_1605_09116.pottsEnergy`,
  `Papers.arxiv_1605_09116.pottsEnergy_labelIndicatorField`,
  `Papers.arxiv_1605_09116.pottsEnergy_convexCombo_le`,
  `Papers.arxiv_1605_09116.iInf_pottsEnergy_relaxed_le_binary`,
  `Papers.arxiv_1605_09116.isMinOn_pottsEnergy_binary_of_relaxed`: multiphase Potts energy,
  perimeter reduction, convexity on `\mathcal{C}`, relaxation bound, and exactness of binary
  relaxed minimizers.
- `Papers.arxiv_1605_09116.exists_nonunique_nonbinary_potts_minimizer`,
  `Papers.arxiv_1605_09116.exists_nonunique_nonbinary_potts_minimizer_distinct`: concrete planar
  non-uniqueness witnesses exhibiting strictly non-binary global relaxed minimizers alongside
  binary global minimizers.
- `Papers.arxiv_1605_09116.largestComponentField`,
  `Papers.arxiv_1605_09116.isBinarySimplexField_largestComponentField`,
  `Papers.arxiv_1605_09116.largestComponentField_eq_self_of_binary`: tie-broken largest-component
  rounding via `argmaxFin`.

## Source correspondence

Anchored to `arXiv:1605.09116v1`:

- Section 2.3 (Eqs. `(2.4)`–`(2.6)`, lines 124–158): `IsBinarySimplexField`,
  `IsRelaxedSimplexField`, `convex_isRelaxedSimplexField`, `not_convex_isBinarySimplexField`,
  `labelIndicatorField`, `totalVariationOn_labelIndicatorField`, `pottsEnergy`,
  `pottsEnergy_labelIndicatorField`, `pottsEnergy_convexCombo_le`,
  `iInf_pottsEnergy_relaxed_le_binary`, `isMinOn_pottsEnergy_binary_of_relaxed`,
  `exists_nonunique_nonbinary_potts_minimizer`,
  `exists_nonunique_nonbinary_potts_minimizer_distinct`, `largestComponentField`,
  `isBinarySimplexField_largestComponentField`, `largestComponentField_eq_self_of_binary`.
-/

public section

namespace Papers.arxiv_1605_09116

open Set TopologicalSpace Filter MeasureTheory TauCeti
open scoped ENNReal BigOperators

section SimplexFields
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]

/-- Binary label simplex constraint `\mathcal{C}_1` (Eq. `(2.5)`): each component is
`μ.restrict Ω`-a.e. strongly measurable, and almost everywhere on `Ω` each component takes values
in `{0, 1}` with components summing to `1`. -/
def IsBinarySimplexField (μ : Measure E) (Ω : Opens E) (M : ℕ) (u : Fin M → E → ℝ) : Prop :=
  (∀ i : Fin M, AEStronglyMeasurable (u i) (μ.restrict Ω)) ∧
    ∀ᵐ x ∂μ.restrict Ω, (∀ i : Fin M, u i x = 0 ∨ u i x = 1) ∧ ∑ i : Fin M, u i x = 1

lemma isBinarySimplexField_def (μ : Measure E) (Ω : Opens E) (M : ℕ) (u : Fin M → E → ℝ) :
    IsBinarySimplexField μ Ω M u =
      ((∀ i : Fin M, AEStronglyMeasurable (u i) (μ.restrict Ω)) ∧
        ∀ᵐ x ∂μ.restrict Ω, (∀ i : Fin M, u i x = 0 ∨ u i x = 1) ∧ ∑ i : Fin M, u i x = 1) := by
  rfl

@[simp, grind =] lemma isBinarySimplexField_iff (μ : Measure E) (Ω : Opens E) (M : ℕ)
    (u : Fin M → E → ℝ) :
    IsBinarySimplexField μ Ω M u ↔
      (∀ i : Fin M, AEStronglyMeasurable (u i) (μ.restrict Ω)) ∧
        ∀ᵐ x ∂μ.restrict Ω, (∀ i : Fin M, u i x = 0 ∨ u i x = 1) ∧ ∑ i : Fin M, u i x = 1 := by
  rfl

/-- Relaxed unit simplex constraint `\mathcal{C}` (Eq. `(2.6)`): each component is
`μ.restrict Ω`-a.e. strongly measurable, and almost everywhere on `Ω` each component lies in
`[0, 1]` with components summing to `1`. -/
def IsRelaxedSimplexField (μ : Measure E) (Ω : Opens E) (M : ℕ) (u : Fin M → E → ℝ) : Prop :=
  (∀ i : Fin M, AEStronglyMeasurable (u i) (μ.restrict Ω)) ∧
    ∀ᵐ x ∂μ.restrict Ω, (∀ i : Fin M, u i x ∈ Icc (0 : ℝ) 1) ∧ ∑ i : Fin M, u i x = 1

lemma isRelaxedSimplexField_def (μ : Measure E) (Ω : Opens E) (M : ℕ) (u : Fin M → E → ℝ) :
    IsRelaxedSimplexField μ Ω M u =
      ((∀ i : Fin M, AEStronglyMeasurable (u i) (μ.restrict Ω)) ∧
        ∀ᵐ x ∂μ.restrict Ω,
          (∀ i : Fin M, u i x ∈ Icc (0 : ℝ) 1) ∧ ∑ i : Fin M, u i x = 1) := by
  rfl

@[simp, grind =] lemma isRelaxedSimplexField_iff (μ : Measure E) (Ω : Opens E) (M : ℕ)
    (u : Fin M → E → ℝ) :
    IsRelaxedSimplexField μ Ω M u ↔
      (∀ i : Fin M, AEStronglyMeasurable (u i) (μ.restrict Ω)) ∧
        ∀ᵐ x ∂μ.restrict Ω,
          (∀ i : Fin M, u i x ∈ Icc (0 : ℝ) 1) ∧ ∑ i : Fin M, u i x = 1 := by
  rfl

/-- Componentwise a.e.-strong measurability extracted from `IsBinarySimplexField`. -/
theorem IsBinarySimplexField.aestronglyMeasurable {μ : Measure E} {Ω : Opens E} {M : ℕ}
    {u : Fin M → E → ℝ} (hu : IsBinarySimplexField μ Ω M u) (i : Fin M) :
    AEStronglyMeasurable (u i) (μ.restrict Ω) := hu.1 i

/-- Componentwise a.e.-strong measurability extracted from `IsRelaxedSimplexField`. -/
theorem IsRelaxedSimplexField.aestronglyMeasurable {μ : Measure E} {Ω : Opens E} {M : ℕ}
    {u : Fin M → E → ℝ} (hu : IsRelaxedSimplexField μ Ω M u) (i : Fin M) :
    AEStronglyMeasurable (u i) (μ.restrict Ω) := hu.1 i

/-- On a locally finite measure space, every relaxed simplex field is locally integrable on `Ω`. -/
theorem IsRelaxedSimplexField.locallyIntegrableOn {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {Ω : Opens E} {M : ℕ} {u : Fin M → E → ℝ} (hu : IsRelaxedSimplexField μ Ω M u) (i : Fin M) :
    LocallyIntegrableOn (u i) Ω μ := by
  intro x hx
  obtain ⟨U, hxU, hU_open, hU_lt⟩ := μ.exists_isOpen_measure_lt_top x
  refine ⟨U ∩ Ω, Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hU_open.mem_nhds hxU))
    self_mem_nhdsWithin, ?_⟩
  have hsub : U ∩ Ω ⊆ Ω := inter_subset_right
  refine IntegrableOn.of_bound ((measure_mono inter_subset_left).trans_lt hU_lt)
    ((hu.1 i).mono_set hsub) 1 ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hu.2] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (hy.1 i).1]; exact (hy.1 i).2

/-- Inclusion `\mathcal{C}_1 \subseteq \mathcal{C}`: every binary simplex field is a relaxed
simplex field. -/
theorem IsBinarySimplexField.isRelaxedSimplexField {μ : Measure E} {Ω : Opens E} {M : ℕ}
    {u : Fin M → E → ℝ} (hu : IsBinarySimplexField μ Ω M u) :
    IsRelaxedSimplexField μ Ω M u := by
  refine ⟨hu.1, hu.2.mono fun x ⟨h01, hsum⟩ ↦ ⟨fun i ↦ ?_, hsum⟩⟩
  rcases h01 i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Convexity of the relaxed simplex admissible set `\mathcal{C}` (Eq. `(2.6)`). -/
theorem convex_isRelaxedSimplexField (μ : Measure E) (Ω : Opens E) (M : ℕ) :
    Convex ℝ {u : Fin M → E → ℝ | IsRelaxedSimplexField μ Ω M u} := by
  intro u hu v hv a b ha hb hab
  change IsRelaxedSimplexField μ Ω M u at hu; change IsRelaxedSimplexField μ Ω M v at hv
  refine ⟨fun i ↦ ((hu.1 i).const_smul a).add ((hv.1 i).const_smul b),
    (hu.2.and hv.2).mono fun x ⟨⟨hu_mem, hu_sum⟩, ⟨hv_mem, hv_sum⟩⟩ ↦ ⟨fun i ↦ ?_, ?_⟩⟩
  · have hui := hu_mem i; have hvi := hv_mem i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg ha hui.1) (mul_nonneg hb hvi.1),
      by nlinarith [hui.1, hui.2, hvi.1, hvi.2]⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hu_sum, hv_sum, mul_one, hab]

/-- Non-convexity of the binary simplex set `\mathcal{C}_1` whenever `M ≥ 2` and `0 < μ Ω`. -/
theorem not_convex_isBinarySimplexField {μ : Measure E} {Ω : Opens E} {M : ℕ}
    (hM : 2 ≤ M) (hΩ : 0 < μ Ω) :
    ¬ Convex ℝ {u : Fin M → E → ℝ | IsBinarySimplexField μ Ω M u} := by
  intro hconv
  let i₀ : Fin M := ⟨0, by omega⟩; let i₁ : Fin M := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let u₀ : Fin M → E → ℝ := fun i _ ↦ if i = i₀ then 1 else 0
  let u₁ : Fin M → E → ℝ := fun i _ ↦ if i = i₁ then 1 else 0
  have hu₀ : IsBinarySimplexField μ Ω M u₀ := ⟨fun _ ↦ aestronglyMeasurable_const,
    Eventually.of_forall fun _ ↦ ⟨fun i ↦ by by_cases hi : i = i₀ <;> simp [u₀, hi],
      by simp [u₀]⟩⟩
  have hu₁ : IsBinarySimplexField μ Ω M u₁ := ⟨fun _ ↦ aestronglyMeasurable_const,
    Eventually.of_forall fun _ ↦ ⟨fun i ↦ by by_cases hi : i = i₁ <;> simp [u₁, hi],
      by simp [u₁]⟩⟩
  have hmid : IsBinarySimplexField μ Ω M ((1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • u₁) :=
    hconv hu₀ hu₁ (by norm_num) (by norm_num) (by norm_num)
  have _ : NeBot (ae (μ.restrict (Ω : Set E))) :=
    MeasureTheory.ae_neBot.mpr (by rw [Ne, Measure.restrict_eq_zero]; exact hΩ.ne')
  obtain ⟨x, hx⟩ := hmid.2.exists
  have hx0 : ((1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • u₁) i₀ x = 1 / 2 := by simp [u₀, u₁, hne]
  rcases hx.1 i₀ with h0 | h1 <;> linarith

end SimplexFields

section LabelField

/-- Indicator field `(u_1, \dots, u_M)` induced by a pixel labeling `l : E → Fin M`. -/
noncomputable def labelIndicatorField {E : Type*} (M : ℕ) (l : E → Fin M) : Fin M → E → ℝ :=
  fun i ↦ ({x : E | l x = i}).indicator 1

lemma labelIndicatorField_def {E : Type*} (M : ℕ) (l : E → Fin M) :
    labelIndicatorField M l = fun i ↦ ({x : E | l x = i}).indicator 1 := by rfl

@[simp, grind =] lemma labelIndicatorField_apply {E : Type*} (M : ℕ) (l : E → Fin M) (i : Fin M)
    (x : E) : labelIndicatorField M l i x = if l x = i then 1 else 0 := by
  by_cases h : l x = i <;> simp [labelIndicatorField, h]

/-- Every `μ.restrict Ω`-a.e. measurable labeling `l : E → Fin M` induces a binary simplex
indicator field. -/
theorem isBinarySimplexField_labelIndicatorField {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] (μ : Measure E) (Ω : Opens E) (M : ℕ) {l : E → Fin M}
    (hl : AEMeasurable l (μ.restrict Ω)) :
    IsBinarySimplexField μ Ω M (labelIndicatorField M l) := by
  refine ⟨fun i ↦ ?_, Eventually.of_forall fun x ↦
    ⟨fun i ↦ by by_cases h : l x = i <;> simp [h], by simp⟩⟩
  have hfn : Measurable (fun y : Fin M ↦ if y = i then (1 : ℝ) else 0) :=
    Measurable.of_discrete
  exact (hfn.comp_aemeasurable hl).aestronglyMeasurable.congr
    (Eventually.of_forall fun x ↦ (labelIndicatorField_apply M l i x).symm)

end LabelField

section PottsModel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- The total variation of the `i`-th label indicator field equals the De Giorgi perimeter of the
`i`-th phase `{x | l x = i}` in `Ω`. -/
theorem totalVariationOn_labelIndicatorField (μ : Measure E) (Ω : Opens E) (M : ℕ)
    (l : E → Fin M) (i : Fin M) :
    totalVariationOn μ Ω (labelIndicatorField M l i) = perimeter μ Ω {x | l x = i} := by
  rw [perimeter_def, labelIndicatorField_def]

/-- Multiphase Potts / relaxed Potts variational energy (Eqs. `(2.5)`–`(2.6)`) on `Ω`. -/
noncomputable def pottsEnergy (μ : Measure E) (Ω : Opens E) (f : E → ℝ)
    {M : ℕ} (c : Fin M → ℝ) (γ : ℝ) (u : Fin M → E → ℝ) : ℝ≥0∞ :=
  ∑ i : Fin M, ((∫⁻ x in Ω, ENNReal.ofReal ((f x - c i) ^ 2 * u i x) ∂μ) +
    ENNReal.ofReal γ * totalVariationOn μ Ω (u i))

lemma pottsEnergy_def (μ : Measure E) (Ω : Opens E) (f : E → ℝ) {M : ℕ} (c : Fin M → ℝ) (γ : ℝ) :
    pottsEnergy μ Ω f c γ = fun u ↦
      ∑ i : Fin M, ((∫⁻ x in Ω, ENNReal.ofReal ((f x - c i) ^ 2 * u i x) ∂μ) +
        ENNReal.ofReal γ * totalVariationOn μ Ω (u i)) := by rfl

@[simp, grind =] lemma pottsEnergy_apply (μ : Measure E) (Ω : Opens E) (f : E → ℝ)
    {M : ℕ} (c : Fin M → ℝ) (γ : ℝ) (u : Fin M → E → ℝ) :
    pottsEnergy μ Ω f c γ u =
      ∑ i : Fin M, ((∫⁻ x in Ω, ENNReal.ofReal ((f x - c i) ^ 2 * u i x) ∂μ) +
        ENNReal.ofReal γ * totalVariationOn μ Ω (u i)) := by rfl

/-- Reduction (Eq. `(2.4)` to Eq. `(2.5)`) of the multiphase Potts energy on a measurable
labeling `l` to sum of phase fitting integrals plus `γ` times region perimeters. -/
theorem pottsEnergy_labelIndicatorField (μ : Measure E) (Ω : Opens E) (f : E → ℝ)
    {M : ℕ} (c : Fin M → ℝ) (γ : ℝ) {l : E → Fin M} (hl : Measurable l) :
    pottsEnergy μ Ω f c γ (labelIndicatorField M l) =
      ∑ i : Fin M, ((∫⁻ x in (Ω : Set E) ∩ {x | l x = i}, ENNReal.ofReal ((f x - c i) ^ 2) ∂μ) +
        ENNReal.ofReal γ * perimeter μ Ω {x | l x = i}) := by
  simp only [pottsEnergy_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmeas : MeasurableSet {x : E | l x = i} := hl (MeasurableSet.singleton i)
  have hpt : (fun x ↦ ENNReal.ofReal ((f x - c i) ^ 2 * labelIndicatorField M l i x)) =
      ({x : E | l x = i}).indicator (fun x ↦ ENNReal.ofReal ((f x - c i) ^ 2)) := by
    ext x; by_cases hx : l x = i <;> simp [hx]
  rw [hpt, setLIntegral_indicator hmeas, inter_comm, totalVariationOn_labelIndicatorField]

/-- Convexity inequality for `pottsEnergy` on relaxed simplex fields (Eq. `(2.6)`). -/
theorem pottsEnergy_convexCombo_le [OpensMeasurableSpace E] {μ : Measure E}
    [IsLocallyFiniteMeasure μ] {Ω : Opens E} {f : E → ℝ} (hf : AEMeasurable f (μ.restrict Ω))
    {M : ℕ} (c : Fin M → ℝ) (γ : ℝ) {u v : Fin M → E → ℝ} (hu : IsRelaxedSimplexField μ Ω M u)
    (hv : IsRelaxedSimplexField μ Ω M v) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pottsEnergy μ Ω f c γ (a • u + b • v) ≤
      ENNReal.ofReal a * pottsEnergy μ Ω f c γ u +
        ENNReal.ofReal b * pottsEnergy μ Ω f c γ v := by
  simp only [pottsEnergy_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlin_ae : (fun x ↦ ENNReal.ofReal ((f x - c i) ^ 2 * (a • u + b • v) i x)) =ᵐ[μ.restrict Ω]
      fun x ↦ ENNReal.ofReal a * ENNReal.ofReal ((f x - c i) ^ 2 * u i x) +
        ENNReal.ofReal b * ENNReal.ofReal ((f x - c i) ^ 2 * v i x) := by
    filter_upwards [hu.2, hv.2] with x hx hvx
    have h_eq : (f x - c i) ^ 2 * (a • u + b • v) i x =
        a * ((f x - c i) ^ 2 * u i x) + b * ((f x - c i) ^ 2 * v i x) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h_eq, ENNReal.ofReal_add (mul_nonneg ha (mul_nonneg (sq_nonneg _) (hx.1 i).1))
      (mul_nonneg hb (mul_nonneg (sq_nonneg _) (hvx.1 i).1)),
      ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
  have hm₁ : AEMeasurable (fun x ↦ ENNReal.ofReal ((f x - c i) ^ 2 * u i x)) (μ.restrict Ω) :=
    ((hf.sub_const _).pow_const 2 |>.mul (hu.aestronglyMeasurable i).aemeasurable).ennreal_ofReal
  have hfit : ∫⁻ x in Ω, ENNReal.ofReal ((f x - c i) ^ 2 * (a • u + b • v) i x) ∂μ =
      ENNReal.ofReal a * (∫⁻ x in Ω, ENNReal.ofReal ((f x - c i) ^ 2 * u i x) ∂μ) +
        ENNReal.ofReal b * (∫⁻ x in Ω, ENNReal.ofReal ((f x - c i) ^ 2 * v i x) ∂μ) := by
    rw [lintegral_congr_ae hlin_ae, lintegral_add_left' (hm₁.const_mul _),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have htv : totalVariationOn μ Ω ((a • u + b • v) i) ≤
      ENNReal.ofReal a * totalVariationOn μ Ω (u i) +
        ENNReal.ofReal b * totalVariationOn μ Ω (v i) := by
    change totalVariationOn μ Ω (a • u i + b • v i) ≤ _
    exact (totalVariationOn_add_le ((hu.locallyIntegrableOn i).smul a)).trans_eq
      (by rw [totalVariationOn_smul_of_nonneg ha, totalVariationOn_smul_of_nonneg hb])
  calc (∫⁻ x in Ω, ENNReal.ofReal ((f x - c i) ^ 2 * (a • u + b • v) i x) ∂μ) +
        ENNReal.ofReal γ * totalVariationOn μ Ω ((a • u + b • v) i)
      ≤ (ENNReal.ofReal a * (∫⁻ x in Ω, ENNReal.ofReal ((f x - c i) ^ 2 * u i x) ∂μ) +
          ENNReal.ofReal b * (∫⁻ x in Ω, ENNReal.ofReal ((f x - c i) ^ 2 * v i x) ∂μ)) +
          ENNReal.ofReal γ * (ENNReal.ofReal a * totalVariationOn μ Ω (u i) +
            ENNReal.ofReal b * totalVariationOn μ Ω (v i)) := by
        rw [hfit]; exact add_le_add_right (mul_le_mul_of_nonneg_left htv zero_le) _
    _ = ENNReal.ofReal a * ((∫⁻ x in Ω, ENNReal.ofReal ((f x - c i) ^ 2 * u i x) ∂μ) +
          ENNReal.ofReal γ * totalVariationOn μ Ω (u i)) +
        ENNReal.ofReal b * ((∫⁻ x in Ω, ENNReal.ofReal ((f x - c i) ^ 2 * v i x) ∂μ) +
          ENNReal.ofReal γ * totalVariationOn μ Ω (v i)) := by ring

/-- Relaxation lower bound: the infimum of `pottsEnergy` over `\mathcal{C}` is at most the
infimum over `\mathcal{C}_1`. -/
theorem iInf_pottsEnergy_relaxed_le_binary (μ : Measure E) (Ω : Opens E) (f : E → ℝ)
    {M : ℕ} (c : Fin M → ℝ) (γ : ℝ) :
    (⨅ (u : Fin M → E → ℝ) (_ : IsRelaxedSimplexField μ Ω M u), pottsEnergy μ Ω f c γ u) ≤
      ⨅ (u : Fin M → E → ℝ) (_ : IsBinarySimplexField μ Ω M u), pottsEnergy μ Ω f c γ u :=
  le_iInf₂ fun u hu ↦ iInf₂_le u hu.isRelaxedSimplexField

/-- Exactness of binary relaxed minimizers (line 154): if a minimizer `uStar` of the relaxed Potts
problem (Eq. `(2.6)`) belongs to `\mathcal{C}_1`, then `uStar` is a global minimizer of the
original binary Potts problem (Eq. `(2.5)`), and the two infima coincide. -/
theorem isMinOn_pottsEnergy_binary_of_relaxed {μ : Measure E} {Ω : Opens E} {f : E → ℝ}
    {M : ℕ} {c : Fin M → ℝ} {γ : ℝ} {uStar : Fin M → E → ℝ}
    (hu_bin : IsBinarySimplexField μ Ω M uStar)
    (hu_min : ∀ u, IsRelaxedSimplexField μ Ω M u →
      pottsEnergy μ Ω f c γ uStar ≤ pottsEnergy μ Ω f c γ u) :
    (∀ u, IsBinarySimplexField μ Ω M u →
        pottsEnergy μ Ω f c γ uStar ≤ pottsEnergy μ Ω f c γ u) ∧
      (⨅ (u : Fin M → E → ℝ) (_ : IsRelaxedSimplexField μ Ω M u), pottsEnergy μ Ω f c γ u) =
        ⨅ (u : Fin M → E → ℝ) (_ : IsBinarySimplexField μ Ω M u), pottsEnergy μ Ω f c γ u :=
  ⟨fun u hu ↦ hu_min u hu.isRelaxedSimplexField, le_antisymm
    (iInf_pottsEnergy_relaxed_le_binary μ Ω f c γ) (le_trans (iInf₂_le uStar hu_bin)
      (le_iInf₂ hu_min))⟩

end PottsModel

section NonuniquenessAndRounding

private lemma volume_ball_ae_neBot :
    NeBot (ae (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))) :=
  MeasureTheory.ae_neBot.mpr (by
    rw [Ne, Measure.restrict_eq_zero]; exact (Metric.measure_ball_pos volume 0 zero_lt_one).ne')

/-- Non-uniqueness witness for the relaxed Potts problem on the open unit ball in `ℝ²` (`M = 3`,
`c = ![0, 0, 1]`, `f = 0`, `γ = 1`): both a binary field in `\mathcal{C}_1` and a strictly
nonbinary field in `\mathcal{C} \setminus \mathcal{C}_1` attain the global minimum energy `0`. -/
theorem exists_nonunique_nonbinary_potts_minimizer :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let c : Fin 3 → ℝ := ![0, 0, 1]
    ∃ uBin uNonbin : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ,
      IsBinarySimplexField volume Ω 3 uBin ∧ IsRelaxedSimplexField volume Ω 3 uNonbin ∧
      ¬ IsBinarySimplexField volume Ω 3 uNonbin ∧
      (∀ u, IsBinarySimplexField volume Ω 3 u →
        pottsEnergy volume Ω f c 1 uBin ≤ pottsEnergy volume Ω f c 1 u) ∧
      (∀ u, IsRelaxedSimplexField volume Ω 3 u →
        pottsEnergy volume Ω f c 1 uNonbin ≤ pottsEnergy volume Ω f c 1 u) ∧
      pottsEnergy volume Ω f c 1 uBin = pottsEnergy volume Ω f c 1 uNonbin := by
  dsimp only
  set Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
  let c : Fin 3 → ℝ := ![0, 0, 1]
  let uBin : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ := ![fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0]
  let uNonbin : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ := ![fun _ ↦ 1 / 2, fun _ ↦ 1 / 2, fun _ ↦ 0]
  have huBin_e : pottsEnergy volume Ω f c 1 uBin = 0 := by
    simp [pottsEnergy_apply, Fin.sum_univ_three, f, c, uBin, totalVariationOn_const]
  have huNonbin_e : pottsEnergy volume Ω f c 1 uNonbin = 0 := by
    simp [pottsEnergy_apply, Fin.sum_univ_three, f, c, uNonbin, totalVariationOn_const]
  have _ : NeBot (ae (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) := volume_ball_ae_neBot
  refine ⟨uBin, uNonbin, ⟨fun i ↦ by fin_cases i <;> exact aestronglyMeasurable_const,
    Eventually.of_forall fun _ ↦
      ⟨fun i ↦ by fin_cases i <;> simp [uBin], by simp [Fin.sum_univ_three, uBin]⟩⟩,
    ⟨fun i ↦ by fin_cases i <;> exact aestronglyMeasurable_const, Eventually.of_forall fun _ ↦
      ⟨fun i ↦ by fin_cases i <;> norm_num [uNonbin], by norm_num [Fin.sum_univ_three, uNonbin]⟩⟩,
    fun h ↦ ?_, fun _ _ ↦ huBin_e ▸ zero_le, fun _ _ ↦ huNonbin_e ▸ zero_le,
    huBin_e.trans huNonbin_e.symm⟩
  obtain ⟨x, hx⟩ := h.2.exists
  rcases hx.1 0 with h0 | h1
  · norm_num [uNonbin] at h0
  · norm_num [uNonbin] at h1

/-- Non-uniqueness witness with distinct region constants `c = ![0, 1]` on the unit ball in `ℝ²`
(`f = 1 / 2`, `γ = 1`, line 154): both a binary constant field and the symmetric nonbinary field
`(1/2, 1/2)` attain the strictly positive global minimum relaxed Potts energy across all
`IsRelaxedSimplexField` fields, with zero smuggled hypotheses. -/
theorem exists_nonunique_nonbinary_potts_minimizer_distinct :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1 / 2
    let c : Fin 2 → ℝ := ![0, 1]
    ∃ uBin uNonbin : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ,
      IsBinarySimplexField volume Ω 2 uBin ∧ IsRelaxedSimplexField volume Ω 2 uNonbin ∧
      ¬ IsBinarySimplexField volume Ω 2 uNonbin ∧
      (∀ u, IsRelaxedSimplexField volume Ω 2 u →
        pottsEnergy volume Ω f c 1 uNonbin ≤ pottsEnergy volume Ω f c 1 u) ∧
      pottsEnergy volume Ω f c 1 uBin = pottsEnergy volume Ω f c 1 uNonbin ∧
      0 < pottsEnergy volume Ω f c 1 uBin := by
  dsimp only
  set Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1 / 2
  let c : Fin 2 → ℝ := ![0, 1]
  let uBin : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := ![fun _ ↦ 1, fun _ ↦ 0]
  let uNonbin : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := ![fun _ ↦ 1 / 2, fun _ ↦ 1 / 2]
  have hconst (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      pottsEnergy volume Ω f c 1 ![fun _ ↦ a, fun _ ↦ b] =
        ENNReal.ofReal (1 / 4) * volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    simp only [pottsEnergy_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      totalVariationOn_const, mul_zero, add_zero, f, c]
    have h0 : (1 / 2 - (0 : ℝ)) ^ 2 * a = 1 / 4 * a := by ring
    have h1 : (1 / 2 - (1 : ℝ)) ^ 2 * b = 1 / 4 * b := by ring
    simp_rw [h0, h1, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
      lintegral_const_mul _ measurable_const, setLIntegral_const]
    rw [← mul_add, ← add_mul, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_mul]
  have huBin_e := hconst 1 0 zero_le_one le_rfl (by norm_num)
  have huNonbin_e := hconst (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hpos : 0 < pottsEnergy volume Ω f c 1 uBin := by
    rw [huBin_e]
    exact ENNReal.mul_pos (by positivity) (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
  have _ : NeBot (ae (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) := volume_ball_ae_neBot
  refine ⟨uBin, uNonbin, ⟨fun i ↦ by fin_cases i <;> exact aestronglyMeasurable_const,
    Eventually.of_forall fun _ ↦
      ⟨fun i ↦ by fin_cases i <;> simp [uBin], by simp [Fin.sum_univ_two, uBin]⟩⟩,
    ⟨fun i ↦ by fin_cases i <;> exact aestronglyMeasurable_const, Eventually.of_forall fun _ ↦
      ⟨fun i ↦ by fin_cases i <;> norm_num [uNonbin], by norm_num [Fin.sum_univ_two, uNonbin]⟩⟩,
    fun h ↦ ?_, fun u hu ↦ ?_, huBin_e.trans huNonbin_e.symm, hpos⟩
  · obtain ⟨x, hx⟩ := h.2.exists
    rcases hx.1 0 with h0 | h1
    · norm_num [uNonbin] at h0
    · norm_num [uNonbin] at h1
  · rw [huNonbin_e]
    have hm0 : AEMeasurable (fun x ↦ ENNReal.ofReal ((f x - c 0) ^ 2 * u 0 x))
        (volume.restrict Ω) :=
      ((aemeasurable_const.sub_const _).pow_const 2 |>.mul
        (hu.aestronglyMeasurable 0).aemeasurable).ennreal_ofReal
    have hae : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (1 / 4)) =ᵐ[volume.restrict Ω]
        fun x ↦ ENNReal.ofReal ((f x - c 0) ^ 2 * u 0 x) +
          ENNReal.ofReal ((f x - c 1) ^ 2 * u 1 x) := by
      filter_upwards [hu.2] with x hx
      have hsum : u 0 x + u 1 x = 1 := by simpa [Fin.sum_univ_two] using hx.2
      have h0 : (f x - c 0) ^ 2 * u 0 x = 1 / 4 * u 0 x := by
        simp only [f, c, Matrix.cons_val_zero]; ring
      have h1 : (f x - c 1) ^ 2 * u 1 x = 1 / 4 * u 1 x := by
        simp only [f, c, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
      rw [h0, h1, ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (hx.1 0).1)
        (mul_nonneg (by norm_num) (hx.1 1).1), ← mul_add, hsum, mul_one]
    have hlow : ENNReal.ofReal (1 / 4) * volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≤
        ∑ i : Fin 2, ∫⁻ x in Ω, ENNReal.ofReal ((f x - c i) ^ 2 * u i x) ∂volume := by
      rw [Fin.sum_univ_two, ← lintegral_add_left' hm0, ← lintegral_congr_ae hae]; simp
    exact hlow.trans (Finset.sum_le_sum fun _ _ ↦ le_self_add)

/-- Largest-component binary rounding (lines 154–155) of a relaxed field `u : Fin M → E → ℝ`,
breaking ties by the smallest label index in `Fin M` via `argmaxFin`. -/
noncomputable def largestComponentField {E : Type*} {M : ℕ} [NeZero M]
    (u : Fin M → E → ℝ) : Fin M → E → ℝ :=
  labelIndicatorField M (fun x ↦ argmaxFin (fun i ↦ u i x))

lemma largestComponentField_def {E : Type*} {M : ℕ} [NeZero M] (u : Fin M → E → ℝ) :
    largestComponentField u = labelIndicatorField M (fun x ↦ argmaxFin (fun i ↦ u i x)) := by rfl

@[simp, grind =] lemma largestComponentField_apply {E : Type*} {M : ℕ} [NeZero M]
    (u : Fin M → E → ℝ) (i : Fin M) (x : E) :
    largestComponentField u i x = if argmaxFin (fun j ↦ u j x) = i then 1 else 0 :=
  labelIndicatorField_apply M _ i x

/-- Measurable largest-component rounding yields a valid binary simplex field on `Ω`. -/
theorem isBinarySimplexField_largestComponentField {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] (μ : Measure E) (Ω : Opens E) {M : ℕ} [NeZero M] {u : Fin M → E → ℝ}
    (hu : ∀ i : Fin M, AEStronglyMeasurable (u i) (μ.restrict Ω)) :
    IsBinarySimplexField μ Ω M (largestComponentField u) := by
  let u' : Fin M → E → ℝ := fun j ↦ (hu j).mk (u j)
  have hu'_meas : ∀ j, Measurable (u' j) := fun j ↦ (hu j).measurable_mk
  have h_ae : (fun x ↦ argmaxFin (fun j ↦ u j x)) =ᵐ[μ.restrict Ω]
      fun x ↦ argmaxFin (fun j ↦ u' j x) := by
    have hall : ∀ᵐ x ∂μ.restrict Ω, ∀ j : Fin M, u j x = u' j x :=
      ae_all_iff.mpr fun j ↦ (hu j).ae_eq_mk
    filter_upwards [hall] with x hx
    have hfun : (fun j ↦ u j x) = (fun j ↦ u' j x) := funext hx
    simp [hfun]
  have hmeas_argmax : Measurable (fun x ↦ argmaxFin (fun j ↦ u' j x)) := by
    refine measurable_to_countable fun y ↦ ?_
    set i : Fin M := argmaxFin (fun j ↦ u' j y)
    have hset : (fun x ↦ argmaxFin (fun j ↦ u' j x)) ⁻¹' {i} =
        (⋂ j : Fin M, {x : E | u' j x ≤ u' i x}) ∩
          (⋂ j : Fin M, ⋂ (_ : j < i), {x : E | u' j x < u' i x}) := by
      ext x
      simp only [mem_preimage, mem_inter_iff, mem_iInter, mem_ofPred_eq]
      exact argmaxFin_eq_iff (fun j ↦ u' j x) i
    rw [hset]
    refine MeasurableSet.inter (MeasurableSet.iInter fun j ↦ measurableSet_le (hu'_meas j)
      (hu'_meas i)) (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt (hu'_meas j) (hu'_meas i))
  exact isBinarySimplexField_labelIndicatorField μ Ω M
    (hmeas_argmax.aemeasurable.congr h_ae.symm)

/-- Largest-component rounding of any relaxed simplex field is a valid binary simplex field. -/
theorem IsRelaxedSimplexField.largestComponentField {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] {μ : Measure E} {Ω : Opens E} {M : ℕ} [NeZero M] {u : Fin M → E → ℝ}
    (hu : IsRelaxedSimplexField μ Ω M u) :
    IsBinarySimplexField μ Ω M (largestComponentField u) :=
  isBinarySimplexField_largestComponentField μ Ω hu.1

/-- Largest-component rounding is idempotent on pointwise binary simplex vectors. -/
theorem largestComponentField_eq_self_of_binary {E : Type*} {M : ℕ} [NeZero M]
    {u : Fin M → E → ℝ} {x : E} (h01 : ∀ i, u i x = 0 ∨ u i x = 1)
    (hsum : ∑ i : Fin M, u i x = 1) (i : Fin M) : largestComponentField u i x = u i x := by
  have hargmax : u (argmaxFin (fun j ↦ u j x)) x = 1 := by
    by_contra hne
    have hzero : u (argmaxFin (fun j ↦ u j x)) x = 0 := (h01 _).resolve_right hne
    have hall : ∀ j : Fin M, u j x = 0 := fun j ↦ by
      have hj := le_apply_argmaxFin (fun k ↦ u k x) j; rw [hzero] at hj
      rcases h01 j with h0 | h1
      · exact h0
      · linarith
    have hsum0 : ∑ j : Fin M, u j x = 0 := Finset.sum_eq_zero fun j _ ↦ hall j
    linarith
  rw [largestComponentField_apply]
  by_cases hi : argmaxFin (fun j ↦ u j x) = i
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, ← hi, hargmax]
  · simp only [hi, ↓reduceIte]
    rcases h01 i with h0 | h1
    · exact h0.symm
    · exfalso
      have hge : 2 ≤ ∑ j ∈ ({argmaxFin (fun k ↦ u k x), i} : Finset (Fin M)), u j x := by
        rw [Finset.sum_pair hi, hargmax, h1]; norm_num
      have hle : ∑ j ∈ ({argmaxFin (fun k ↦ u k x), i} : Finset (Fin M)), u j x ≤
          ∑ j : Fin M, u j x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ by
          rcases h01 j with h0 | h1' <;> linarith
      linarith

end NonuniquenessAndRounding

end Papers.arxiv_1605_09116
