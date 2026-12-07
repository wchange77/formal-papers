module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuelin Yang, Baihe Huang, Yilong Hou, Guido
   Imbens, Michael I. Jordan, "PICPIs: Prediction-Interval-Conditional Prediction Intervals",
   arXiv:2609.25388 (v2), https://arxiv.org/abs/2609.25388. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.IdentDistrib
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Papers.arxiv_2609_25388.Basic

/-!
# Regularity, Sample-Size Concentration, and Conditional Distribution Shift

This module formalizes the predictor regularity condition (Definition 3.1) and supporting Lemmas
3.3 and 3.5 of Section 3 (with proofs in Appendix A) of `arXiv:2609.25388v2`:

- **`λ`-regularity (Definition 3.1)**: `IsLambdaRegular` of a random variable over `[0, 1]`, lower
  bounds on interval prediction mass `predMass`, the upper bound `lam ≤ 1`, and the canonical
  uniform-law witness `isLambdaRegular_id_restrict_Icc`.
- **Sample size in each interval (Lemma 3.3)**: Multiplicative Chernoff lower-tail concentration
  `sample_size_interval` and `sample_size_interval_pred` guaranteeing at least `λ c n / 2`
  calibration observations in every candidate interval of length at least `c` with probability at
  least `1 - |ℐ| exp(-λ c n / 8)`.
- **Bounds under conditional distribution shift (Lemma 3.5)**: Pointwise endpoint-overlap bound
  `sum_indicator_Icc_le_two_of_pairwiseDisjoint_Ioo` for intervals with disjoint open interiors,
  and Markov selection `exists_subcollection_cond_dist_shift` controlling conditional expectation
  discrepancy by `2 ε / δ` while losing at most `δ` probability mass.

## Main declarations

- `Papers.arxiv_2609_25388.IsLambdaRegular`: `λ`-regularity predicate over `[0, 1]`.
- `Papers.arxiv_2609_25388.isLambdaRegular_id_restrict_Icc`: uniform-distribution instantiation.
- `Papers.arxiv_2609_25388.sample_size_interval`,
  `Papers.arxiv_2609_25388.sample_size_interval_pred`: sample-size lower-tail guarantees.
- `Papers.arxiv_2609_25388.sum_indicator_Icc_le_two_of_pairwiseDisjoint_Ioo`,
  `Papers.arxiv_2609_25388.exists_subcollection_cond_dist_shift`: conditional distribution shift.

## Source correspondence

- `sections/4-consistency.tex` & `sections/proofs/proofs_4-consistency/`:
  - Definition 3.1 (`λ`-regularity): `IsLambdaRegular`.
  - Lemma 3.3 (Appendix A proof): `measureReal_empiricalCount_lt_le_exp`,
    `measureReal_exists_empiricalCount_lt_le`, `sample_size_interval`, `sample_size_interval_pred`.
  - Lemma 3.5 (Appendix A proof): `sum_indicator_Icc_le_two_of_pairwiseDisjoint_Ioo`,
    `exists_subcollection_cond_dist_shift`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Finset
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2609_25388

/-! ### $\lambda$-Regularity -/

section LambdaRegular

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω]

/-- A random variable `Z : Ω → ℝ` on a measure space `(Ω, μ)` is `λ`-regular over `[0, 1]` if
`Z ω ∈ [0, 1]` almost everywhere and for every measurable set `A ⊆ [0, 1]`,
`ℙ(Z ∈ A) ≥ λ · volume(A)`. -/
def IsLambdaRegular (μ : Measure Ω) (Z : Ω → ℝ) (lam : ℝ) : Prop :=
  (∀ᵐ ω ∂μ, Z ω ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ A : Set ℝ, MeasurableSet A → A ⊆ Set.Icc (0 : ℝ) 1 →
      lam * volume.real A ≤ μ.real (Z ⁻¹' A)

lemma isLambdaRegular_def (μ : Measure Ω) (Z : Ω → ℝ) (lam : ℝ) :
    IsLambdaRegular μ Z lam =
      ((∀ᵐ ω ∂μ, Z ω ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ A : Set ℝ, MeasurableSet A → A ⊆ Set.Icc (0 : ℝ) 1 →
          lam * volume.real A ≤ μ.real (Z ⁻¹' A)) := rfl

@[simp]
lemma isLambdaRegular_iff (μ : Measure Ω) (Z : Ω → ℝ) (lam : ℝ) :
    IsLambdaRegular μ Z lam ↔
      (∀ᵐ ω ∂μ, Z ω ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ A : Set ℝ, MeasurableSet A → A ⊆ Set.Icc (0 : ℝ) 1 →
          lam * volume.real A ≤ μ.real (Z ⁻¹' A) := Iff.rfl

lemma IsLambdaRegular.ae_mem_Icc {μ : Measure Ω} {Z : Ω → ℝ} {lam : ℝ}
    (h : IsLambdaRegular μ Z lam) :
    ∀ᵐ ω ∂μ, Z ω ∈ Set.Icc (0 : ℝ) 1 := h.1

lemma IsLambdaRegular.le_measureReal_preimage {μ : Measure Ω} {Z : Ω → ℝ} {lam : ℝ}
    (h : IsLambdaRegular μ Z lam) {A : Set ℝ} (hA : MeasurableSet A)
    (hA_sub : A ⊆ Set.Icc (0 : ℝ) 1) :
    lam * volume.real A ≤ μ.real (Z ⁻¹' A) := h.2 A hA hA_sub

/-- On a probability space, the regularity constant `λ` of any `λ`-regular random variable satisfies
`λ ≤ 1`. -/
lemma IsLambdaRegular.lam_le_one {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ} {lam : ℝ}
    (h : IsLambdaRegular μ Z lam) :
    lam ≤ 1 := by
  have h1 := h.2 (Set.Icc (0 : ℝ) 1) measurableSet_Icc Subset.rfl
  rw [Real.volume_real_Icc_of_le zero_le_one, sub_zero, mul_one] at h1
  exact h1.trans measureReal_le_one

/-- For any subinterval `[a, b] ⊆ [0, 1]`, a `λ`-regular random variable `Z` assigns mass at least
`λ (b - a)` to `[a, b]`. -/
lemma IsLambdaRegular.lam_mul_sub_le_measureReal_Icc {μ : Measure Ω} {Z : Ω → ℝ} {lam : ℝ}
    (h : IsLambdaRegular μ Z lam) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    lam * (b - a) ≤ μ.real {ω | Z ω ∈ Set.Icc a b} := by
  have h1 := h.2 (Set.Icc a b) measurableSet_Icc (Set.Icc_subset_Icc ha hb)
  rwa [Real.volume_real_Icc_of_le hab] at h1

/-- For any subinterval `[a, b] ⊆ [0, 1]`, a `λ`-regular predictor `p ∘ X` has `predMass` at least
`λ (b - a)`. -/
lemma IsLambdaRegular.lam_mul_sub_le_predMass_Icc {μ : Measure Ω} {p : 𝒳 → ℝ} {X : Ω → 𝒳}
    {lam : ℝ} (h : IsLambdaRegular μ (fun ω ↦ p (X ω)) lam)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    lam * (b - a) ≤ predMass μ p X (Set.Icc a b) :=
  h.lam_mul_sub_le_measureReal_Icc ha hab hb

/-- Concrete non-vacuity witness for `IsLambdaRegular`: the uniform probability measure
`volume.restrict (Set.Icc 0 1)` on `ℝ` with `Z = id` is a probability measure and is `1`-regular. -/
theorem isLambdaRegular_id_restrict_Icc :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      IsLambdaRegular (volume.restrict (Set.Icc (0 : ℝ) 1)) id 1 := by
  have hprob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  refine ⟨hprob, ae_restrict_mem measurableSet_Icc, fun A hA hA_sub ↦ ?_⟩
  rw [one_mul, preimage_id, measureReal_restrict_apply hA, inter_eq_self_of_subset_left hA_sub]

end LambdaRegular

/-! ### Sample Size in Each Interval (`\label{lem:sample-size-interval}`) -/

section SampleSizeInterval

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω]

/-- Single-interval lower-tail multiplicative Chernoff bound for the empirical sample count in
`[a, b] ⊆ [0, 1]` of length `b - a ≥ c` under `λ`-regularity. -/
theorem measureReal_empiricalCount_lt_le_exp
    {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} {Z_sample : Fin n → Ω → ℝ}
    (hZ_meas : Measurable Z)
    (h_sample_meas : ∀ k, Measurable (Z_sample k))
    (h_indep : iIndepFun Z_sample μ)
    (h_ident : ∀ k, IdentDistrib (Z_sample k) Z μ μ)
    {lam : ℝ} (h_reg : IsLambdaRegular μ Z lam) (hlam : 0 ≤ lam)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hlen : c ≤ b - a) :
    μ.real {ω | (empiricalCount id (fun k ↦ Z_sample k ω) (Set.Icc a b) : ℝ) <
      lam * c * (n : ℝ) / 2} ≤
      Real.exp (-lam * c * (n : ℝ) / 8) := by
  let I := Set.Icc a b
  let W : Fin n → Ω → ℝ := fun k ω ↦ I.indicator (fun _ ↦ (1 : ℝ)) (Z_sample k ω)
  have hφ_meas : Measurable (I.indicator (fun _ : ℝ ↦ (1 : ℝ))) :=
    measurable_const.indicator measurableSet_Icc
  have hW_indep : iIndepFun W μ :=
    h_indep.comp (fun _ ↦ I.indicator (fun _ : ℝ ↦ (1 : ℝ))) (fun _ ↦ hφ_meas)
  have hW_aemeas : ∀ k ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (W k) μ :=
    fun k _ ↦ (hφ_meas.comp (h_sample_meas k)).aemeasurable
  have hW_Icc : ∀ k ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂μ, W k ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro k _
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp [W]
    by_cases hω : Z_sample k ω ∈ I <;> simp [hω]
  have hW_mean : ∀ k : Fin n, ∫ ω, W k ω ∂μ = μ.real {ω | Z ω ∈ I} := by
    intro k
    have heq := ((h_ident k).comp hφ_meas).integral_eq
    dsimp [Function.comp, W] at heq ⊢
    rw [heq]
    have hpre : {ω | Z ω ∈ I} = Z ⁻¹' I := rfl
    rw [hpre, ← integral_indicator_one (measurableSet_Icc.preimage hZ_meas)]
    rfl
  have h_sum_mean : lam * c * (n : ℝ) ≤ ∑ k ∈ (Finset.univ : Finset (Fin n)), ∫ ω, W k ω ∂μ := by
    simp only [hW_mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h_mass : lam * c ≤ μ.real {ω | Z ω ∈ I} :=
      (mul_le_mul_of_nonneg_left hlen hlam).trans
        (h_reg.lam_mul_sub_le_measureReal_Icc ha hab hb)
    nlinarith
  have h_chernoff :=
    hW_indep.measureReal_sum_le_one_sub_mul_le_exp (s := Finset.univ) (δ := 1 / 2)
      hW_aemeas hW_Icc (by norm_num)
  have h_sub : {ω | (empiricalCount id (fun k ↦ Z_sample k ω) I : ℝ) < lam * c * (n : ℝ) / 2} ⊆
      {ω | ∑ k ∈ (Finset.univ : Finset (Fin n)), W k ω ≤
        (1 - 1 / 2) * ∑ k ∈ (Finset.univ : Finset (Fin n)), ∫ ω', W k ω' ∂μ} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [empiricalCount_eq_sum_indicator] at hω
    dsimp only [id_eq, W] at hω ⊢
    linarith
  refine (measureReal_mono h_sub (measure_ne_top μ _)).trans (h_chernoff.trans ?_)
  exact Real.exp_le_exp.mpr (by linarith)

/-- Bad-event upper bound for `\label{lem:sample-size-interval}`: for i.i.d. draws from a
`λ`-regular random variable `Z` and any finite collection `ℐ` of subintervals `[a, b] ⊆ [0, 1]`
of length `b - a ≥ c`, the probability that some interval in `ℐ` receives fewer than `λ c n / 2`
samples is at most `|ℐ| exp(-λ c n / 8)`. -/
theorem measureReal_exists_empiricalCount_lt_le
    {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} {Z_sample : Fin n → Ω → ℝ}
    (hZ_meas : Measurable Z)
    (h_sample_meas : ∀ k, Measurable (Z_sample k))
    (h_indep : iIndepFun Z_sample μ)
    (h_ident : ∀ k, IdentDistrib (Z_sample k) Z μ μ)
    {lam : ℝ} (h_reg : IsLambdaRegular μ Z lam) (hlam : 0 ≤ lam)
    {ℐ : Finset (ℝ × ℝ)} {c : ℝ}
    (hℐ_Icc : ∀ ab ∈ ℐ, 0 ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ 1)
    (hℐ_len : ∀ ab ∈ ℐ, c ≤ ab.2 - ab.1) :
    μ.real {ω | ∃ ab ∈ ℐ,
      (empiricalCount id (fun k ↦ Z_sample k ω) (Set.Icc ab.1 ab.2) : ℝ) <
        lam * c * (n : ℝ) / 2} ≤
      (ℐ.card : ℝ) * Real.exp (-lam * c * (n : ℝ) / 8) := by
  have h_eq : {ω | ∃ ab ∈ ℐ,
      (empiricalCount id (fun k ↦ Z_sample k ω) (Set.Icc ab.1 ab.2) : ℝ) <
        lam * c * (n : ℝ) / 2} =
      ⋃ ab ∈ ℐ, {ω | (empiricalCount id (fun k ↦ Z_sample k ω) (Set.Icc ab.1 ab.2) : ℝ) <
        lam * c * (n : ℝ) / 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  rw [h_eq]
  calc μ.real (⋃ ab ∈ ℐ, {ω |
        (empiricalCount id (fun k ↦ Z_sample k ω) (Set.Icc ab.1 ab.2) : ℝ) <
          lam * c * (n : ℝ) / 2})
    _ ≤ ∑ ab ∈ ℐ, μ.real {ω |
          (empiricalCount id (fun k ↦ Z_sample k ω) (Set.Icc ab.1 ab.2) : ℝ) <
            lam * c * (n : ℝ) / 2} :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ab ∈ ℐ, Real.exp (-lam * c * (n : ℝ) / 8) := by
      refine Finset.sum_le_sum fun ab hab ↦ ?_
      rcases hℐ_Icc ab hab with ⟨ha, hab_le, hb⟩
      exact measureReal_empiricalCount_lt_le_exp hZ_meas h_sample_meas h_indep h_ident
        h_reg hlam ha hab_le hb (hℐ_len ab hab)
    _ = (ℐ.card : ℝ) * Real.exp (-lam * c * (n : ℝ) / 8) := by simp

/-- Sample size in each interval (`\label{lem:sample-size-interval}`): let `Z` be a `λ`-regular
random variable over `[0, 1]` and let `ℐ` be a finite collection of intervals `[a, b] ⊆ [0, 1]`
with `b - a ≥ c`. For `n` i.i.d. samples from `Z`, with probability at least
`1 - |ℐ| exp(-λ c n / 8)`, every interval `[a, b] ∈ ℐ` contains at least `λ c n / 2` sample
points. -/
theorem sample_size_interval
    {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} {Z_sample : Fin n → Ω → ℝ}
    (hZ_meas : Measurable Z)
    (h_sample_meas : ∀ k, Measurable (Z_sample k))
    (h_indep : iIndepFun Z_sample μ)
    (h_ident : ∀ k, IdentDistrib (Z_sample k) Z μ μ)
    {lam : ℝ} (h_reg : IsLambdaRegular μ Z lam) (hlam : 0 ≤ lam)
    {ℐ : Finset (ℝ × ℝ)} {c : ℝ}
    (hℐ_Icc : ∀ ab ∈ ℐ, 0 ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ 1)
    (hℐ_len : ∀ ab ∈ ℐ, c ≤ ab.2 - ab.1) :
    1 - (ℐ.card : ℝ) * Real.exp (-lam * c * (n : ℝ) / 8) ≤
      μ.real {ω | ∀ ab ∈ ℐ,
        lam * c * (n : ℝ) / 2 ≤
          (empiricalCount id (fun k ↦ Z_sample k ω) (Set.Icc ab.1 ab.2) : ℝ)} := by
  set G := {ω | ∀ ab ∈ ℐ,
    lam * c * (n : ℝ) / 2 ≤
      (empiricalCount id (fun k ↦ Z_sample k ω) (Set.Icc ab.1 ab.2) : ℝ)}
  set B := {ω | ∃ ab ∈ ℐ,
    (empiricalCount id (fun k ↦ Z_sample k ω) (Set.Icc ab.1 ab.2) : ℝ) <
      lam * c * (n : ℝ) / 2}
  have h_univ : (Set.univ : Set Ω) ⊆ G ∪ B := by
    intro ω _
    by_cases hω : ω ∈ G
    · exact Or.inl hω
    · right
      simp only [G, Set.mem_ofPred_eq, not_forall, not_le] at hω
      rcases hω with ⟨ab, hab, hlt⟩
      exact ⟨ab, hab, hlt⟩
  have h1 : 1 ≤ μ.real G + μ.real B := by
    calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
      _ ≤ μ.real (G ∪ B) := measureReal_mono h_univ (measure_ne_top μ _)
      _ ≤ μ.real G + μ.real B := measureReal_union_le G B
  have hB := measureReal_exists_empiricalCount_lt_le hZ_meas h_sample_meas h_indep h_ident
    h_reg hlam hℐ_Icc hℐ_len
  linarith

/-- Predictor-composition form of `\label{lem:sample-size-interval}` for
`Z_sample k = p ∘ X_sample k`. -/
theorem sample_size_interval_pred
    [MeasurableSpace 𝒳]
    {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : 𝒳 → ℝ} {X : Ω → 𝒳} {X_sample : Fin n → Ω → 𝒳}
    (hp : Measurable p) (hX_meas : Measurable X)
    (h_sample_meas : ∀ k, Measurable (X_sample k))
    (h_indep : iIndepFun X_sample μ)
    (h_ident : ∀ k, IdentDistrib (X_sample k) X μ μ)
    {lam : ℝ} (h_reg : IsLambdaRegular μ (fun ω ↦ p (X ω)) lam) (hlam : 0 ≤ lam)
    {ℐ : Finset (ℝ × ℝ)} {c : ℝ}
    (hℐ_Icc : ∀ ab ∈ ℐ, 0 ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ 1)
    (hℐ_len : ∀ ab ∈ ℐ, c ≤ ab.2 - ab.1) :
    1 - (ℐ.card : ℝ) * Real.exp (-lam * c * (n : ℝ) / 8) ≤
      μ.real {ω | ∀ ab ∈ ℐ,
        lam * c * (n : ℝ) / 2 ≤
          (empiricalCount p (fun k ↦ X_sample k ω) (Set.Icc ab.1 ab.2) : ℝ)} := by
  have hZ_indep : iIndepFun (fun k ω ↦ p (X_sample k ω)) μ :=
    h_indep.comp (fun _ ↦ p) (fun _ ↦ hp)
  have hZ_ident : ∀ k, IdentDistrib (fun ω ↦ p (X_sample k ω)) (fun ω ↦ p (X ω)) μ μ :=
    fun k ↦ (h_ident k).comp hp
  exact sample_size_interval (hp.comp hX_meas) (fun k ↦ hp.comp (h_sample_meas k))
    hZ_indep hZ_ident h_reg hlam hℐ_Icc hℐ_len

end SampleSizeInterval

/-! ### Pointwise Overlap and Conditional Distribution Shift
    (`\label{lem:conditional-dist-shift}`) -/

section ConditionalDistShift

/-- Any real number `x : ℝ` belongs to at most two closed intervals `[a, b]` from a finite family
`ℐ` of non-degenerate intervals (`a < b`) with pairwise disjoint open interiors `(a, b)`. -/
lemma card_filter_mem_Icc_le_two_of_pairwiseDisjoint_Ioo
    (ℐ : Finset (ℝ × ℝ))
    (h_lt : ∀ ab ∈ ℐ, ab.1 < ab.2)
    (h_disj : (ℐ : Set (ℝ × ℝ)).PairwiseDisjoint fun ab ↦ Set.Ioo ab.1 ab.2)
    (x : ℝ) :
    (ℐ.filter fun ab ↦ x ∈ Set.Icc ab.1 ab.2).card ≤ 2 := by
  classical
  set S := ℐ.filter fun ab ↦ x ∈ Set.Icc ab.1 ab.2
  set S₁ := S.filter fun ab ↦ ab.1 < x
  set S₂ := S.filter fun ab ↦ ¬(ab.1 < x)
  have h_card : S.card = S₁.card + S₂.card :=
    (Finset.card_filter_add_card_filter_not (s := S) (p := fun ab : ℝ × ℝ ↦ ab.1 < x)).symm
  have hS₁ : S₁.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro ab₁ hab₁ ab₂ hab₂
    simp only [S₁, S, Finset.mem_filter, Set.mem_Icc] at hab₁ hab₂
    by_contra hne
    have hdisj : Disjoint (Set.Ioo ab₁.1 ab₁.2) (Set.Ioo ab₂.1 ab₂.2) :=
      h_disj hab₁.1.1 hab₂.1.1 hne
    have hmax_lt : max ab₁.1 ab₂.1 < x := max_lt hab₁.2 hab₂.2
    have hmax1 : ab₁.1 ≤ max ab₁.1 ab₂.1 := le_max_left _ _
    have hmax2 : ab₂.1 ≤ max ab₁.1 ab₂.1 := le_max_right _ _
    have hy₁ : (max ab₁.1 ab₂.1 + x) / 2 ∈ Set.Ioo ab₁.1 ab₁.2 :=
      ⟨by linarith, by linarith [hab₁.1.2.2]⟩
    have hy₂ : (max ab₁.1 ab₂.1 + x) / 2 ∈ Set.Ioo ab₂.1 ab₂.2 :=
      ⟨by linarith, by linarith [hab₂.1.2.2]⟩
    exact Set.disjoint_left.mp hdisj hy₁ hy₂
  have hS₂ : S₂.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro ab₁ hab₁ ab₂ hab₂
    simp only [S₂, S, Finset.mem_filter, Set.mem_Icc, not_lt] at hab₁ hab₂
    by_contra hne
    have hdisj : Disjoint (Set.Ioo ab₁.1 ab₁.2) (Set.Ioo ab₂.1 ab₂.2) :=
      h_disj hab₁.1.1 hab₂.1.1 hne
    have h1 : ab₁.1 = x := le_antisymm hab₁.1.2.1 hab₁.2
    have h2 : ab₂.1 = x := le_antisymm hab₂.1.2.1 hab₂.2
    have hlt1 : x < ab₁.2 := h1 ▸ h_lt ab₁ hab₁.1.1
    have hlt2 : x < ab₂.2 := h2 ▸ h_lt ab₂ hab₂.1.1
    have hmin_gt : x < min ab₁.2 ab₂.2 := lt_min hlt1 hlt2
    have hmin1 : min ab₁.2 ab₂.2 ≤ ab₁.2 := min_le_left _ _
    have hmin2 : min ab₁.2 ab₂.2 ≤ ab₂.2 := min_le_right _ _
    have hy₁ : (x + min ab₁.2 ab₂.2) / 2 ∈ Set.Ioo ab₁.1 ab₁.2 :=
      ⟨by linarith, by linarith⟩
    have hy₂ : (x + min ab₁.2 ab₂.2) / 2 ∈ Set.Ioo ab₂.1 ab₂.2 :=
      ⟨by linarith, by linarith⟩
    exact Set.disjoint_left.mp hdisj hy₁ hy₂
  omega

/-- Pointwise indicator sum bound: for any finite collection `ℐ` of intervals `[a, b]` with `a < b`
and pairwise disjoint open interiors `(a, b)`, and any `x : ℝ`,
`∑_{[a, b] ∈ ℐ} 1_{[a, b]}(x) ≤ 2`. -/
lemma sum_indicator_Icc_le_two_of_pairwiseDisjoint_Ioo
    (ℐ : Finset (ℝ × ℝ))
    (h_lt : ∀ ab ∈ ℐ, ab.1 < ab.2)
    (h_disj : (ℐ : Set (ℝ × ℝ)).PairwiseDisjoint fun ab ↦ Set.Ioo ab.1 ab.2)
    (x : ℝ) :
    ∑ ab ∈ ℐ, (Set.Icc ab.1 ab.2).indicator (fun _ ↦ (1 : ℝ)) x ≤ 2 := by
  classical
  have h_eq : ∑ ab ∈ ℐ, (Set.Icc ab.1 ab.2).indicator (fun _ ↦ (1 : ℝ)) x =
      ((ℐ.filter fun ab ↦ x ∈ Set.Icc ab.1 ab.2).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    by_cases hx : x ∈ Set.Icc ab.1 ab.2 <;> simp [hx]
  rw [h_eq]
  exact_mod_cast card_filter_mem_Icc_le_two_of_pairwiseDisjoint_Ioo ℐ h_lt h_disj x

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω]

private lemma integrable_and_sum_integral_eq {ι : Type*}
    {μ : Measure Ω} (s : Finset ι) (g : ι → Ω → ℝ)
    (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) μ ∧
      (∑ i ∈ s, ∫ ω, g i ω ∂μ) = ∫ ω, (∑ i ∈ s, g i ω) ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (g a) μ := hg a (Finset.mem_insert_self a s)
    have hs_int : ∀ i ∈ s, Integrable (g i) μ :=
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    obtain ⟨h_sum_int, h_sum_eq⟩ := ih hs_int
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add h_sum_int, by rw [h_sum_eq, ← integral_add ha_int h_sum_int]⟩

/-- For any finite measure `μ`, nonnegative integrable `f : Ω → ℝ`, measurable `V : Ω → ℝ`, and
finite collection `ℐ` of intervals `[a, b]` with `a < b` and pairwise disjoint open interiors,
`∑_{[a, b] ∈ ℐ} ∫_{V ∈ [a, b]} f dμ ≤ 2 ∫ f dμ`. -/
lemma sum_setIntegral_Icc_le_two_mul_integral
    {μ : Measure Ω} {V f : Ω → ℝ} (hV : Measurable V)
    (hf_int : Integrable f μ) (hf_nonneg : ∀ ω, 0 ≤ f ω)
    (ℐ : Finset (ℝ × ℝ))
    (h_lt : ∀ ab ∈ ℐ, ab.1 < ab.2)
    (h_disj : (ℐ : Set (ℝ × ℝ)).PairwiseDisjoint fun ab ↦ Set.Ioo ab.1 ab.2) :
    ∑ ab ∈ ℐ, ∫ ω in {ω | V ω ∈ Set.Icc ab.1 ab.2}, f ω ∂μ ≤ 2 * ∫ ω, f ω ∂μ := by
  have h_each : ∀ ab ∈ ℐ,
      (∫ ω in {ω | V ω ∈ Set.Icc ab.1 ab.2}, f ω ∂μ) =
        ∫ ω, ({ω | V ω ∈ Set.Icc ab.1 ab.2} : Set Ω).indicator f ω ∂μ := by
    intro ab _
    exact (integral_indicator (measurableSet_Icc.preimage hV)).symm
  have h_int_ind : ∀ ab ∈ ℐ,
      Integrable (({ω | V ω ∈ Set.Icc ab.1 ab.2} : Set Ω).indicator f) μ :=
    fun ab _ ↦ hf_int.indicator (measurableSet_Icc.preimage hV)
  obtain ⟨h_sum_int, h_sum_eq⟩ := integrable_and_sum_integral_eq ℐ _ h_int_ind
  rw [Finset.sum_congr rfl h_each, h_sum_eq, ← integral_const_mul]
  refine integral_mono h_sum_int (hf_int.const_mul 2) fun ω ↦ ?_
  have h_ind : ∑ ab ∈ ℐ, ({ω | V ω ∈ Set.Icc ab.1 ab.2} : Set Ω).indicator f ω =
      f ω * ∑ ab ∈ ℐ, (Set.Icc ab.1 ab.2).indicator (fun _ ↦ (1 : ℝ)) (V ω) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    by_cases hω : V ω ∈ Set.Icc ab.1 ab.2
    · have hω' : ω ∈ {ω | V ω ∈ Set.Icc ab.1 ab.2} := hω
      rw [Set.indicator_of_mem hω', Set.indicator_of_mem hω, mul_one]
    · have hω' : ω ∉ {ω | V ω ∈ Set.Icc ab.1 ab.2} := hω
      rw [Set.indicator_of_notMem hω', Set.indicator_of_notMem hω, mul_zero]
  rw [h_ind, mul_comm 2 (f ω)]
  exact mul_le_mul_of_nonneg_left
    (sum_indicator_Icc_le_two_of_pairwiseDisjoint_Ioo ℐ h_lt h_disj (V ω))
    (hf_nonneg ω)

/-- For any finite measure `μ`, measurable `V : Ω → ℝ`, and finite collection `ℐ` of intervals
`[a, b]` with `a < b` and pairwise disjoint open interiors, the sum of interval masses is at most
`2 * μ.real Set.univ`. -/
lemma sum_measureReal_Icc_le_two_mul_univ
    {μ : Measure Ω} [IsFiniteMeasure μ] {V : Ω → ℝ} (hV : Measurable V)
    (ℐ : Finset (ℝ × ℝ))
    (h_lt : ∀ ab ∈ ℐ, ab.1 < ab.2)
    (h_disj : (ℐ : Set (ℝ × ℝ)).PairwiseDisjoint fun ab ↦ Set.Ioo ab.1 ab.2) :
    ∑ ab ∈ ℐ, μ.real {ω | V ω ∈ Set.Icc ab.1 ab.2} ≤ 2 * μ.real Set.univ := by
  have h := sum_setIntegral_Icc_le_two_mul_integral (μ := μ) hV (integrable_const (1 : ℝ))
    (fun _ ↦ zero_le_one) ℐ h_lt h_disj
  simpa using h

/-- Bounds under conditional distribution shift (`\label{lem:conditional-dist-shift}`): let
`U, V : Ω → ℝ` be integrable random variables on a probability space `(Ω, μ)` satisfying
`𝔼[|U - V|] ≤ ε` (`0 ≤ ε`), and let `ℐ` be a finite collection of intervals `[a, b]` with `a < b`
and pairwise disjoint open interiors `(a, b)`. For any `δ > 0`, there exists a subcollection
`J_set ⊆ ℐ` such that every `[a, b] ∈ J_set` has conditional mean discrepancy at most `2 ε / δ` and
the discarded intervals `ℐ \ J_set` carry total probability mass at most `δ`. -/
theorem exists_subcollection_cond_dist_shift
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V : Ω → ℝ} (hU : Integrable U μ) (hV_int : Integrable V μ) (hV_meas : Measurable V)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (h_err : ∫ ω, |U ω - V ω| ∂μ ≤ ε)
    {ℐ : Finset (ℝ × ℝ)}
    (h_lt : ∀ ab ∈ ℐ, ab.1 < ab.2)
    (h_disj : (ℐ : Set (ℝ × ℝ)).PairwiseDisjoint fun ab ↦ Set.Ioo ab.1 ab.2) :
    ∃ J_set ⊆ ℐ,
      (∀ ab ∈ J_set,
        |condOutcomeMean μ id V U (Set.Icc ab.1 ab.2) -
          condOutcomeMean μ id V V (Set.Icc ab.1 ab.2)| ≤ 2 * ε / δ) ∧
      (∑ ab ∈ ℐ \ J_set, predMass μ id V (Set.Icc ab.1 ab.2) ≤ δ) ∧
      (μ.real {ω | ∃ ab ∈ ℐ \ J_set, V ω ∈ Set.Icc ab.1 ab.2} ≤ δ) := by
  classical
  let J_set := ℐ.filter fun ab ↦
    |condOutcomeMean μ id V U (Set.Icc ab.1 ab.2) -
      condOutcomeMean μ id V V (Set.Icc ab.1 ab.2)| ≤ 2 * ε / δ
  let W_set := ℐ \ J_set
  have hW_eq : W_set = ℐ.filter fun ab ↦
      2 * ε / δ <
        |condOutcomeMean μ id V U (Set.Icc ab.1 ab.2) -
          condOutcomeMean μ id V V (Set.Icc ab.1 ab.2)| := by
    ext ab
    simp only [W_set, J_set, Finset.mem_sdiff, Finset.mem_filter, not_and, not_le]
    tauto
  have hW_sub : W_set ⊆ ℐ := Finset.sdiff_subset
  have h_each_bad : ∀ ab ∈ W_set,
      predMass μ id V (Set.Icc ab.1 ab.2) * (2 * ε / δ) <
        ∫ ω in {ω | V ω ∈ Set.Icc ab.1 ab.2}, |U ω - V ω| ∂μ := by
    intro ab hab
    rw [hW_eq, Finset.mem_filter] at hab
    rcases hab with ⟨_hab_mem, h_gt⟩
    set I := Set.Icc ab.1 ab.2
    have h_pos : 0 < predMass μ id V I := by
      by_contra hle
      have h0 : predMass μ id V I = 0 := le_antisymm (not_lt.mp hle) (predMass_nonneg μ id V I)
      have hmeas0 : μ {ω | V ω ∈ I} = 0 := by
        by_contra hne0
        have : 0 < predMass μ id V I := ENNReal.toReal_pos hne0 (measure_ne_top μ _)
        linarith
      have hcond0 : μ[|{ω | V ω ∈ I}] = 0 :=
        ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hmeas0
      have hU0 : condOutcomeMean μ id V U I = 0 := by
        rw [condOutcomeMean_def]
        dsimp only [id_eq]
        rw [hcond0]
        simp
      have hV0 : condOutcomeMean μ id V V I = 0 := by
        rw [condOutcomeMean_def]
        dsimp only [id_eq]
        rw [hcond0]
        simp
      rw [hU0, hV0, sub_self, abs_zero] at h_gt
      have : 0 ≤ 2 * ε / δ := div_nonneg (by linarith) hδ.le
      linarith
    refine (mul_lt_mul_of_pos_left h_gt h_pos).trans_le ?_
    have h_abs_scale :
        predMass μ id V I * |condOutcomeMean μ id V U I - condOutcomeMean μ id V V I| =
          |predMass μ id V I * condOutcomeMean μ id V U I -
            predMass μ id V I * condOutcomeMean μ id V V I| := by
      rw [← mul_sub, abs_mul, abs_of_pos h_pos]
    rw [h_abs_scale, predMass_mul_condOutcomeMean_eq_setIntegral,
      predMass_mul_condOutcomeMean_eq_setIntegral]
    change |∫ ω in {ω | V ω ∈ I}, U ω ∂μ - ∫ ω in {ω | V ω ∈ I}, V ω ∂μ| ≤
      ∫ ω in {ω | V ω ∈ I}, |U ω - V ω| ∂μ
    rw [← integral_sub hU.integrableOn hV_int.integrableOn]
    simpa [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := μ.restrict {ω | V ω ∈ I}) (fun ω ↦ U ω - V ω))
  have h_sum_mass : ∑ ab ∈ W_set, predMass μ id V (Set.Icc ab.1 ab.2) ≤ δ := by
    by_cases hW_empty : W_set = ∅
    · simp [hW_empty, hδ.le]
    · obtain ⟨ab₀, hab₀⟩ := Finset.nonempty_iff_ne_empty.mpr hW_empty
      have h_int_abs : Integrable (fun ω ↦ |U ω - V ω|) μ := (hU.sub hV_int).norm
      have h_sum_lt :
          (∑ ab ∈ W_set, predMass μ id V (Set.Icc ab.1 ab.2)) * (2 * ε / δ) < 2 * ε := by
        calc (∑ ab ∈ W_set, predMass μ id V (Set.Icc ab.1 ab.2)) * (2 * ε / δ)
          _ = ∑ ab ∈ W_set, predMass μ id V (Set.Icc ab.1 ab.2) * (2 * ε / δ) :=
            Finset.sum_mul _ _ _
          _ < ∑ ab ∈ W_set, ∫ ω in {ω | V ω ∈ Set.Icc ab.1 ab.2}, |U ω - V ω| ∂μ :=
            Finset.sum_lt_sum_of_nonempty ⟨ab₀, hab₀⟩ h_each_bad
          _ ≤ 2 * ∫ ω, |U ω - V ω| ∂μ :=
            sum_setIntegral_Icc_le_two_mul_integral hV_meas h_int_abs (fun _ ↦ abs_nonneg _)
              W_set (fun ab hab ↦ h_lt ab (hW_sub hab)) (h_disj.subset hW_sub)
          _ ≤ 2 * ε := mul_le_mul_of_nonneg_left h_err (by norm_num)
      have hε_pos : 0 < 2 * ε := by
        have h_nonneg : 0 ≤ (∑ ab ∈ W_set, predMass μ id V (Set.Icc ab.1 ab.2)) * (2 * ε / δ) :=
          mul_nonneg (Finset.sum_nonneg fun ab _ ↦ predMass_nonneg μ id V _)
            (div_nonneg (by linarith) hδ.le)
        linarith
      have h_div_pos : 0 < 2 * ε / δ := div_pos hε_pos hδ
      have h_le : (∑ ab ∈ W_set, predMass μ id V (Set.Icc ab.1 ab.2)) * (2 * ε / δ) ≤
          δ * (2 * ε / δ) := by
        rw [mul_div_cancel₀ _ hδ.ne']
        exact h_sum_lt.le
      exact le_of_mul_le_mul_right h_le h_div_pos
  refine ⟨J_set, Finset.filter_subset _ _, fun ab hab ↦ (Finset.mem_filter.mp hab).2,
    h_sum_mass, ?_⟩
  have h_union : {ω | ∃ ab ∈ W_set, V ω ∈ Set.Icc ab.1 ab.2} =
      ⋃ ab ∈ W_set, {ω | V ω ∈ Set.Icc ab.1 ab.2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  rw [h_union]
  exact (measureReal_biUnion_finset_le _ _).trans h_sum_mass

end ConditionalDistShift

end Papers.arxiv_2609_25388
