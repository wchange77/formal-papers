module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Jin, Zhimei Ren, "Confidence on the
   Focal: Conformal Prediction with Selection-Conditional Coverage", arXiv:2403.03868 (v3),
   https://arxiv.org/abs/2403.03868. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Asymptotic Calibration Reference-Set Size

Formalization of Appendix E.5 (**Proposition 9** and the application remark for quantile and
conformal p-value selection rules, `appendix.tex:2718-2780`) of Jin and Ren, *Confidence on the
Focal: Conformal Prediction with Selection-Conditional Coverage* (`arXiv:2403.03868v3`), under
standard Lean axioms:

1. **Threshold reference set (`appendix.tex:2731-2739`)**:
   - `thresholdRefSet` (`\widehat{\mathcal{R}} = \{i \in [n] : h(X_i) \ge \hat{q}\}`), membership
     equivalence `mem_thresholdRefSet_iff`, antitonicity in the threshold, and indicator-sum
     cardinality representation.
2. **Proposition 9 (`appendix.tex:2738-2747`)**:
   - `tendsto_card_thresholdRefSet_div_ae` (assuming continuity at `q*`) and
     `tendsto_card_thresholdRefSet_div_ae_of_continuous` (assuming global continuity of
     `G(t) = \mathbb{P}(h(X) \ge t)`): `\frac{1}{n} |\widehat{\mathcal{R}}| \to G(q^*)` almost
     surely as `n, m \to \infty`, proved via a countable rational-perturbation sandwich using
     `ProbabilityTheory.strong_law_ae_real`.
3. **Conformal p-value two-regime corollary (`appendix.tex:2773-2780`)**:
   - `pvalTwoRegimeRefSet` (`\{i \in [n] : (Y_i \le c_i \wedge \widehat{S}_i \ge \tau_1) \vee
     (c_i < Y_i \wedge \widehat{S}_i \ge \tau_2)\}`) and
     `tendsto_card_pvalTwoRegimeRefSet_div_ae`, plus a non-degenerate i.i.d. `Uniform(0, 1)`
     witness `exists_tendsto_card_thresholdRefSet_witness`.

## Main declarations

- `Papers.arxiv_2403_03868.thresholdRefSet`
- `Papers.arxiv_2403_03868.mem_thresholdRefSet_iff`
- `Papers.arxiv_2403_03868.tendsto_card_thresholdRefSet_div_ae`
- `Papers.arxiv_2403_03868.tendsto_card_thresholdRefSet_div_ae_of_continuous`
- `Papers.arxiv_2403_03868.pvalTwoRegimeRefSet`
- `Papers.arxiv_2403_03868.tendsto_card_pvalTwoRegimeRefSet_div_ae`
- `Papers.arxiv_2403_03868.tendsto_card_pvalTwoRegimeRefSet_div_ae_of_continuous`
- `Papers.arxiv_2403_03868.exists_tendsto_card_thresholdRefSet_witness`

## Source correspondence

- `appendix.tex:2731-2739`: `thresholdRefSet`.
- **Proposition 9** (`appendix.tex:2738-2762`): `tendsto_card_thresholdRefSet_div_ae`,
  `tendsto_card_thresholdRefSet_div_ae_of_continuous`.
- `appendix.tex:2764-2780`: `pvalTwoRegimeRefSet`, `tendsto_card_pvalTwoRegimeRefSet_div_ae`,
  `tendsto_card_pvalTwoRegimeRefSet_div_ae_of_continuous`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Topology Finset

namespace Papers.arxiv_2403_03868

/-! ### Threshold reference sets and Proposition 9 -/

section ThresholdRefSet

variable {𝒳 : Type*} {n : ℕ}

/-- Calibration reference set determined by thresholding a feature map `h : 𝒳 → ℝ` at `q`:
`\widehat{\mathcal{R}} = \{i \in [n] : h(X_i) \ge q\}` (`appendix.tex:2731-2739`). -/
noncomputable def thresholdRefSet (h : 𝒳 → ℝ) (q : ℝ) (xc : Fin n → 𝒳) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun i ↦ q ≤ h (xc i)) (Classical.decPred _) Finset.univ

@[simp, grind =]
theorem mem_thresholdRefSet_iff (h : 𝒳 → ℝ) (q : ℝ) (xc : Fin n → 𝒳) (i : Fin n) :
    i ∈ thresholdRefSet h q xc ↔ q ≤ h (xc i) := by
  simp [thresholdRefSet]

/-- `thresholdRefSet` is antitone in the threshold parameter `q`. -/
theorem thresholdRefSet_antitone (h : 𝒳 → ℝ) (xc : Fin n → 𝒳) :
    Antitone (fun q : ℝ ↦ thresholdRefSet h q xc) := by
  intro q₁ q₂ hq i hi
  rw [mem_thresholdRefSet_iff] at hi ⊢
  exact hq.trans hi

/-- Cardinality of `thresholdRefSet` as a sum of `0`/`1` indicators. -/
theorem card_thresholdRefSet_eq_sum (h : 𝒳 → ℝ) (q : ℝ) (xc : Fin n → 𝒳) :
    (#(thresholdRefSet h q xc) : ℝ) =
      ∑ i : Fin n, ({x : 𝒳 | q ≤ h x}).indicator (fun _ ↦ (1 : ℝ)) (xc i) := by
  classical
  have hfilt :
      thresholdRefSet h q xc = Finset.univ.filter (fun i : Fin n ↦ q ≤ h (xc i)) := by
    ext i; simp
  rw [hfilt, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : q ≤ h (xc i) <;> simp [hi]

end ThresholdRefSet

section Proposition9

private lemma tendsto_thresholdAvg_ae
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure 𝒳}
    {X : ℕ → Ω → 𝒳} (hMeasX : ∀ i, Measurable (X i)) (hMap : ∀ i, μ.map (X i) = P)
    (hIndep : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    {h : 𝒳 → ℝ} (hMeasH : Measurable h) (t : ℝ) :
    ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun n : ℕ ↦
        (#(thresholdRefSet h t (fun i : Fin n ↦ X i.1 ω)) : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 (P.real {x : 𝒳 | t ≤ h x})) := by
  let A : Set 𝒳 := {x : 𝒳 | t ≤ h x}
  have hA : MeasurableSet A := hMeasH measurableSet_Ici
  let φ : 𝒳 → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  have hφ : Measurable φ := measurable_const.indicator hA
  let Z : ℕ → Ω → ℝ := fun i ω ↦ φ (X i ω)
  have hZ_int : Integrable (Z 0) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hφ.comp (hMeasX 0)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp [Z, φ]
    by_cases hω : X 0 ω ∈ A <;> simp [hω]
  have hZ_indep : Pairwise (fun i j ↦ IndepFun (Z i) (Z j) μ) :=
    fun _ _ hij ↦ (hIndep hij).comp hφ hφ
  have hZ_ident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ := fun i ↦
    (⟨(hMeasX i).aemeasurable, (hMeasX 0).aemeasurable,
      (hMap i).trans (hMap 0).symm⟩ : IdentDistrib (X i) (X 0) μ μ).comp hφ
  have hInt : ∫ ω, Z 0 ω ∂μ = P.real A := by
    have hZ0 : Z 0 = (X 0 ⁻¹' A).indicator (1 : Ω → ℝ) := by
      ext ω; by_cases hω : X 0 ω ∈ A <;> simp [Z, φ, hω]
    rw [hZ0, integral_indicator_one ((hMeasX 0) hA),
      ← map_measureReal_apply (hMeasX 0) hA, hMap 0]
  filter_upwards [ProbabilityTheory.strong_law_ae_real Z hZ_int hZ_indep hZ_ident] with ω hω
  rw [hInt] at hω
  refine hω.congr fun n ↦ ?_
  rw [card_thresholdRefSet_eq_sum]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun i ↦ Z i ω) n).symm

/-- **Appendix E.5, Proposition 9** (`appendix.tex:2738-2747`): if `{X_i}_{i ∈ ℕ}` are pairwise
independent with common law `P`, `h : 𝒳 → ℝ` is measurable, `\hat{q}_{n,m} → q^*` almost surely
along `Filter.atTop ×ˢ Filter.atTop`, and `G(t) = P.real {x | t ≤ h x}` is continuous at `q^*`,
then `|\widehat{\mathcal{R}}| / n → G(q^*)` almost surely along `Filter.atTop ×ˢ Filter.atTop`. -/
theorem tendsto_card_thresholdRefSet_div_ae
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure 𝒳}
    {X : ℕ → Ω → 𝒳} (hMeasX : ∀ i, Measurable (X i)) (hMap : ∀ i, μ.map (X i) = P)
    (hIndep : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    {h : 𝒳 → ℝ} (hMeasH : Measurable h)
    {qHat : ℕ → ℕ → Ω → ℝ} {qStar : ℝ}
    (hqHat : ∀ᵐ ω ∂μ, Filter.Tendsto (fun p : ℕ × ℕ ↦ qHat p.1 p.2 ω)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 qStar))
    (hCont : ContinuousAt (fun t : ℝ ↦ P.real {x : 𝒳 | t ≤ h x}) qStar) :
    ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun p : ℕ × ℕ ↦
        (#(thresholdRefSet h (qHat p.1 p.2 ω) (fun i : Fin p.1 ↦ X i.1 ω)) : ℝ) / (p.1 : ℝ))
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 (P.real {x : 𝒳 | qStar ≤ h x})) := by
  let G : ℝ → ℝ := fun t ↦ P.real {x : 𝒳 | t ≤ h x}
  let u : ℕ → ℝ := fun k ↦ qStar + 1 / ((k : ℝ) + 1)
  let l : ℕ → ℝ := fun k ↦ qStar - 1 / ((k : ℝ) + 1)
  have hu : ∀ᵐ ω ∂μ, ∀ k : ℕ, Filter.Tendsto
      (fun n : ℕ ↦ (#(thresholdRefSet h (u k) (fun i : Fin n ↦ X i.1 ω)) : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 (G (u k))) :=
    ae_all_iff.mpr fun k ↦ tendsto_thresholdAvg_ae hMeasX hMap hIndep hMeasH (u k)
  have hl : ∀ᵐ ω ∂μ, ∀ k : ℕ, Filter.Tendsto
      (fun n : ℕ ↦ (#(thresholdRefSet h (l k) (fun i : Fin n ↦ X i.1 ω)) : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 (G (l k))) :=
    ae_all_iff.mpr fun k ↦ tendsto_thresholdAvg_ae hMeasX hMap hIndep hMeasH (l k)
  filter_upwards [hqHat, hu, hl] with ω hq hωu hωl
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hGδ⟩ := Metric.continuousAt_iff.mp hCont (ε / 2) (half_pos hε)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  have hdk : 1 / ((k : ℝ) + 1) < δ := by simpa using hk
  have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hGu : |G (u k) - G qStar| < ε / 2 := hGδ (by
    rw [Real.dist_eq, show u k - qStar = 1 / ((k : ℝ) + 1) by simp [u],
      abs_of_pos hk_pos]; exact hdk)
  have hGl : |G (l k) - G qStar| < ε / 2 := hGδ (by
    rw [Real.dist_eq, show l k - qStar = -(1 / ((k : ℝ) + 1)) by simp [l],
      abs_neg, abs_of_pos hk_pos]; exact hdk)
  have hq_ev : ∀ᶠ p : ℕ × ℕ in Filter.atTop ×ˢ Filter.atTop,
      dist (qHat p.1 p.2 ω) qStar < 1 / ((k : ℝ) + 1) :=
    Metric.tendsto_nhds.mp hq (1 / ((k : ℝ) + 1)) hk_pos
  have hu_ev : ∀ᶠ p : ℕ × ℕ in Filter.atTop ×ˢ Filter.atTop,
      dist ((#(thresholdRefSet h (u k) (fun i : Fin p.1 ↦ X i.1 ω)) : ℝ) / (p.1 : ℝ))
        (G (u k)) < ε / 2 :=
    Metric.tendsto_nhds.mp ((hωu k).comp Filter.tendsto_fst) (ε / 2) (half_pos hε)
  have hl_ev : ∀ᶠ p : ℕ × ℕ in Filter.atTop ×ˢ Filter.atTop,
      dist ((#(thresholdRefSet h (l k) (fun i : Fin p.1 ↦ X i.1 ω)) : ℝ) / (p.1 : ℝ))
        (G (l k)) < ε / 2 :=
    Metric.tendsto_nhds.mp ((hωl k).comp Filter.tendsto_fst) (ε / 2) (half_pos hε)
  filter_upwards [hq_ev, hu_ev, hl_ev] with p hqp hup hlp
  rw [Real.dist_eq] at hqp hup hlp ⊢
  have h_bounds : l k ≤ qHat p.1 p.2 ω ∧ qHat p.1 p.2 ω ≤ u k := by
    obtain ⟨h1, h2⟩ := abs_lt.mp hqp
    exact ⟨by dsimp [l]; linarith, by dsimp [u]; linarith⟩
  have hcard_le :
      (#(thresholdRefSet h (u k) (fun i : Fin p.1 ↦ X i.1 ω)) : ℝ) ≤
        (#(thresholdRefSet h (qHat p.1 p.2 ω) (fun i : Fin p.1 ↦ X i.1 ω)) : ℝ) := by
    exact_mod_cast Finset.card_le_card
      (thresholdRefSet_antitone h (fun i : Fin p.1 ↦ X i.1 ω) h_bounds.2)
  have hcard_ge :
      (#(thresholdRefSet h (qHat p.1 p.2 ω) (fun i : Fin p.1 ↦ X i.1 ω)) : ℝ) ≤
        (#(thresholdRefSet h (l k) (fun i : Fin p.1 ↦ X i.1 ω)) : ℝ) := by
    exact_mod_cast Finset.card_le_card
      (thresholdRefSet_antitone h (fun i : Fin p.1 ↦ X i.1 ω) h_bounds.1)
  have hdiv_le :
      (#(thresholdRefSet h (u k) (fun i : Fin p.1 ↦ X i.1 ω)) : ℝ) / (p.1 : ℝ) ≤
        (#(thresholdRefSet h (qHat p.1 p.2 ω) (fun i : Fin p.1 ↦ X i.1 ω)) : ℝ) /
          (p.1 : ℝ) :=
    div_le_div_of_nonneg_right hcard_le (Nat.cast_nonneg _)
  have hdiv_ge :
      (#(thresholdRefSet h (qHat p.1 p.2 ω) (fun i : Fin p.1 ↦ X i.1 ω)) : ℝ) / (p.1 : ℝ) ≤
        (#(thresholdRefSet h (l k) (fun i : Fin p.1 ↦ X i.1 ω)) : ℝ) / (p.1 : ℝ) :=
    div_le_div_of_nonneg_right hcard_ge (Nat.cast_nonneg _)
  rw [abs_lt] at hup hlp hGu hGl ⊢
  constructor <;> linarith

/-- **Appendix E.5, Proposition 9** (`appendix.tex:2738-2747`), global continuity version: if
`G(t) = P.real {x | t ≤ h x}` is continuous on `ℝ`, then `|\widehat{\mathcal{R}}| / n → G(q^*)`
almost surely. -/
theorem tendsto_card_thresholdRefSet_div_ae_of_continuous
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure 𝒳}
    {X : ℕ → Ω → 𝒳} (hMeasX : ∀ i, Measurable (X i)) (hMap : ∀ i, μ.map (X i) = P)
    (hIndep : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    {h : 𝒳 → ℝ} (hMeasH : Measurable h)
    {qHat : ℕ → ℕ → Ω → ℝ} {qStar : ℝ}
    (hqHat : ∀ᵐ ω ∂μ, Filter.Tendsto (fun p : ℕ × ℕ ↦ qHat p.1 p.2 ω)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 qStar))
    (hCont : Continuous (fun t : ℝ ↦ P.real {x : 𝒳 | t ≤ h x})) :
    ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun p : ℕ × ℕ ↦
        (#(thresholdRefSet h (qHat p.1 p.2 ω) (fun i : Fin p.1 ↦ X i.1 ω)) : ℝ) / (p.1 : ℝ))
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 (P.real {x : 𝒳 | qStar ≤ h x})) :=
  tendsto_card_thresholdRefSet_div_ae hMeasX hMap hIndep hMeasH hqHat hCont.continuousAt

end Proposition9

/-! ### Two-regime conformal p-value reference-set asymptotic corollary -/

section ConformalPValueAsymptotics

variable {𝒳 : Type*} {n : ℕ}

/-- Two-regime conformal p-value calibration reference set (`appendix.tex:2775-2778`):
`\{i \in [n] : (Y_i \le c_i \wedge \widehat{S}_i \ge \tau_1) \vee (c_i < Y_i \wedge
\widehat{S}_i \ge \tau_2)\}`. -/
noncomputable def pvalTwoRegimeRefSet (S : 𝒳 → ℝ → ℝ) (τ₁ τ₂ : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) : Finset (Fin n) :=
  @Finset.filter (Fin n)
    (fun i ↦ ((dc i).2 ≤ (dc i).1.2 ∧ τ₁ ≤ S (dc i).1.1 (dc i).1.2) ∨
      ((dc i).1.2 < (dc i).2 ∧ τ₂ ≤ S (dc i).1.1 (dc i).1.2))
    (Classical.decPred _) Finset.univ

@[simp, grind =]
theorem mem_pvalTwoRegimeRefSet_iff (S : 𝒳 → ℝ → ℝ) (τ₁ τ₂ : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (i : Fin n) :
    i ∈ pvalTwoRegimeRefSet S τ₁ τ₂ dc ↔
      ((dc i).2 ≤ (dc i).1.2 ∧ τ₁ ≤ S (dc i).1.1 (dc i).1.2) ∨
        ((dc i).1.2 < (dc i).2 ∧ τ₂ ≤ S (dc i).1.1 (dc i).1.2) := by
  simp [pvalTwoRegimeRefSet]

private lemma thresholdRefSet_max_subset_pvalTwoRegimeRefSet (S : 𝒳 → ℝ → ℝ) (τ₁ τ₂ : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) :
    thresholdRefSet (fun z : (𝒳 × ℝ) × ℝ ↦ S z.1.1 z.1.2) (max τ₁ τ₂) dc ⊆
      pvalTwoRegimeRefSet S τ₁ τ₂ dc := by
  intro i hi
  rw [mem_thresholdRefSet_iff] at hi
  rw [mem_pvalTwoRegimeRefSet_iff]
  rcases le_or_gt (dc i).2 (dc i).1.2 with hle | hlt
  · exact Or.inl ⟨hle, (le_max_left τ₁ τ₂).trans hi⟩
  · exact Or.inr ⟨hlt, (le_max_right τ₁ τ₂).trans hi⟩

private lemma pvalTwoRegimeRefSet_subset_thresholdRefSet_min (S : 𝒳 → ℝ → ℝ) (τ₁ τ₂ : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) :
    pvalTwoRegimeRefSet S τ₁ τ₂ dc ⊆
      thresholdRefSet (fun z : (𝒳 × ℝ) × ℝ ↦ S z.1.1 z.1.2) (min τ₁ τ₂) dc := by
  intro i hi
  rw [mem_pvalTwoRegimeRefSet_iff] at hi
  rw [mem_thresholdRefSet_iff]
  rcases hi with ⟨_, h1⟩ | ⟨_, h2⟩
  · exact (min_le_left τ₁ τ₂).trans h1
  · exact (min_le_right τ₁ τ₂).trans h2

private lemma measureReal_score_eq_add [MeasurableSpace 𝒳] {P : Measure ((𝒳 × ℝ) × ℝ)}
    [IsFiniteMeasure P] {S : 𝒳 → ℝ → ℝ} (hMeasS : Measurable (Function.uncurry S)) (t : ℝ) :
    P.real {z : (𝒳 × ℝ) × ℝ | t ≤ S z.1.1 z.1.2} =
      P.real {z : (𝒳 × ℝ) × ℝ | z.2 ≤ z.1.2 ∧ t ≤ S z.1.1 z.1.2} +
        P.real {z : (𝒳 × ℝ) × ℝ | z.1.2 < z.2 ∧ t ≤ S z.1.1 z.1.2} := by
  have hS : Measurable (fun z : (𝒳 × ℝ) × ℝ ↦ S z.1.1 z.1.2) := hMeasS.comp measurable_fst
  have hM1 : MeasurableSet {z : (𝒳 × ℝ) × ℝ | z.2 ≤ z.1.2 ∧ t ≤ S z.1.1 z.1.2} :=
    (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst)).inter
      (hS measurableSet_Ici)
  have hM2 : MeasurableSet {z : (𝒳 × ℝ) × ℝ | z.1.2 < z.2 ∧ t ≤ S z.1.1 z.1.2} :=
    (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd).inter
      (hS measurableSet_Ici)
  have hdisj :
      Disjoint {z : (𝒳 × ℝ) × ℝ | z.2 ≤ z.1.2 ∧ t ≤ S z.1.1 z.1.2}
        {z : (𝒳 × ℝ) × ℝ | z.1.2 < z.2 ∧ t ≤ S z.1.1 z.1.2} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.1 h2.1
  have hunion :
      {z : (𝒳 × ℝ) × ℝ | t ≤ S z.1.1 z.1.2} =
        {z : (𝒳 × ℝ) × ℝ | z.2 ≤ z.1.2 ∧ t ≤ S z.1.1 z.1.2} ∪
          {z : (𝒳 × ℝ) × ℝ | z.1.2 < z.2 ∧ t ≤ S z.1.1 z.1.2} := by
    ext z
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hz
      rcases le_or_gt z.2 z.1.2 with hle | hlt
      · exact Or.inl ⟨hle, hz⟩
      · exact Or.inr ⟨hlt, hz⟩
    · intro hz
      rcases hz with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
  rw [hunion, measureReal_union hdisj hM2]

/-- **Appendix E.5 conformal p-value asymptotic sample-size corollary** (`appendix.tex:2773-2780`):
if both regime thresholds `\tau_1(n, m)` and `\tau_2(n, m)` converge almost surely to `q^*`, and
both regime survival probabilities `G_{\mathrm{null}}(t)` and `G_{\mathrm{alt}}(t)` are
continuous at `q^*`, then `|\mathcal{R}(n, m)| / n \to \mathbb{P}(S(X, c) \ge q^*)` almost
surely. -/
theorem tendsto_card_pvalTwoRegimeRefSet_div_ae
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure ((𝒳 × ℝ) × ℝ)}
    {Z : ℕ → Ω → (𝒳 × ℝ) × ℝ} (hMeasZ : ∀ i, Measurable (Z i))
    (hMap : ∀ i, μ.map (Z i) = P) (hIndep : Pairwise (fun i j ↦ IndepFun (Z i) (Z j) μ))
    {S : 𝒳 → ℝ → ℝ} (hMeasS : Measurable (Function.uncurry S))
    {τ₁ τ₂ : ℕ → ℕ → Ω → ℝ} {qStar : ℝ}
    (hτ₁ : ∀ᵐ ω ∂μ, Filter.Tendsto (fun p : ℕ × ℕ ↦ τ₁ p.1 p.2 ω)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 qStar))
    (hτ₂ : ∀ᵐ ω ∂μ, Filter.Tendsto (fun p : ℕ × ℕ ↦ τ₂ p.1 p.2 ω)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 qStar))
    (hContNull : ContinuousAt
      (fun t : ℝ ↦ P.real {z : (𝒳 × ℝ) × ℝ | z.2 ≤ z.1.2 ∧ t ≤ S z.1.1 z.1.2}) qStar)
    (hContAlt : ContinuousAt
      (fun t : ℝ ↦ P.real {z : (𝒳 × ℝ) × ℝ | z.1.2 < z.2 ∧ t ≤ S z.1.1 z.1.2}) qStar) :
    ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun p : ℕ × ℕ ↦
        (#(pvalTwoRegimeRefSet S (τ₁ p.1 p.2 ω) (τ₂ p.1 p.2 ω)
          (fun i : Fin p.1 ↦ Z i.1 ω)) : ℝ) / (p.1 : ℝ))
      (Filter.atTop ×ˢ Filter.atTop)
      (𝓝 (P.real {z : (𝒳 × ℝ) × ℝ | qStar ≤ S z.1.1 z.1.2})) := by
  have hP : IsProbabilityMeasure P := by
    rw [← hMap 0]
    exact (Measure.isProbabilityMeasure_map_iff (hMeasZ 0).aemeasurable).mpr inferInstance
  let h : (𝒳 × ℝ) × ℝ → ℝ := fun z ↦ S z.1.1 z.1.2
  have hMeasH : Measurable h := hMeasS.comp measurable_fst
  have hContG : ContinuousAt (fun t : ℝ ↦ P.real {z : (𝒳 × ℝ) × ℝ | t ≤ h z}) qStar := by
    have heq : (fun t : ℝ ↦ P.real {z : (𝒳 × ℝ) × ℝ | t ≤ h z}) =
        (fun t : ℝ ↦ P.real {z : (𝒳 × ℝ) × ℝ | z.2 ≤ z.1.2 ∧ t ≤ S z.1.1 z.1.2} +
          P.real {z : (𝒳 × ℝ) × ℝ | z.1.2 < z.2 ∧ t ≤ S z.1.1 z.1.2}) :=
      funext fun t ↦ measureReal_score_eq_add hMeasS t
    rw [heq]
    exact hContNull.add hContAlt
  have hMax : ∀ᵐ ω ∂μ, Filter.Tendsto (fun p : ℕ × ℕ ↦ max (τ₁ p.1 p.2 ω) (τ₂ p.1 p.2 ω))
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 qStar) := by
    filter_upwards [hτ₁, hτ₂] with ω h1 h2
    simpa only [max_self] using h1.max h2
  have hMin : ∀ᵐ ω ∂μ, Filter.Tendsto (fun p : ℕ × ℕ ↦ min (τ₁ p.1 p.2 ω) (τ₂ p.1 p.2 ω))
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 qStar) := by
    filter_upwards [hτ₁, hτ₂] with ω h1 h2
    simpa only [min_self] using h1.min h2
  have hLo := tendsto_card_thresholdRefSet_div_ae
    (qHat := fun n m ω ↦ max (τ₁ n m ω) (τ₂ n m ω)) hMeasZ hMap hIndep hMeasH hMax hContG
  have hHi := tendsto_card_thresholdRefSet_div_ae
    (qHat := fun n m ω ↦ min (τ₁ n m ω) (τ₂ n m ω)) hMeasZ hMap hIndep hMeasH hMin hContG
  filter_upwards [hLo, hHi] with ω hlo hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun p ↦ ?_) (fun p ↦ ?_)
  · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card
      (thresholdRefSet_max_subset_pvalTwoRegimeRefSet S (τ₁ p.1 p.2 ω) (τ₂ p.1 p.2 ω) _)
  · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card
      (pvalTwoRegimeRefSet_subset_thresholdRefSet_min S (τ₁ p.1 p.2 ω) (τ₂ p.1 p.2 ω) _)

/-- Global-continuity version of `tendsto_card_pvalTwoRegimeRefSet_div_ae`
(`appendix.tex:2773-2780`). -/
theorem tendsto_card_pvalTwoRegimeRefSet_div_ae_of_continuous
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure ((𝒳 × ℝ) × ℝ)}
    {Z : ℕ → Ω → (𝒳 × ℝ) × ℝ} (hMeasZ : ∀ i, Measurable (Z i))
    (hMap : ∀ i, μ.map (Z i) = P) (hIndep : Pairwise (fun i j ↦ IndepFun (Z i) (Z j) μ))
    {S : 𝒳 → ℝ → ℝ} (hMeasS : Measurable (Function.uncurry S))
    {τ₁ τ₂ : ℕ → ℕ → Ω → ℝ} {qStar : ℝ}
    (hτ₁ : ∀ᵐ ω ∂μ, Filter.Tendsto (fun p : ℕ × ℕ ↦ τ₁ p.1 p.2 ω)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 qStar))
    (hτ₂ : ∀ᵐ ω ∂μ, Filter.Tendsto (fun p : ℕ × ℕ ↦ τ₂ p.1 p.2 ω)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 qStar))
    (hContNull : Continuous
      (fun t : ℝ ↦ P.real {z : (𝒳 × ℝ) × ℝ | z.2 ≤ z.1.2 ∧ t ≤ S z.1.1 z.1.2}))
    (hContAlt : Continuous
      (fun t : ℝ ↦ P.real {z : (𝒳 × ℝ) × ℝ | z.1.2 < z.2 ∧ t ≤ S z.1.1 z.1.2})) :
    ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun p : ℕ × ℕ ↦
        (#(pvalTwoRegimeRefSet S (τ₁ p.1 p.2 ω) (τ₂ p.1 p.2 ω)
          (fun i : Fin p.1 ↦ Z i.1 ω)) : ℝ) / (p.1 : ℝ))
      (Filter.atTop ×ˢ Filter.atTop)
      (𝓝 (P.real {z : (𝒳 × ℝ) × ℝ | qStar ≤ S z.1.1 z.1.2})) :=
  tendsto_card_pvalTwoRegimeRefSet_div_ae hMeasZ hMap hIndep hMeasS hτ₁ hτ₂
    hContNull.continuousAt hContAlt.continuousAt

end ConformalPValueAsymptotics

/-! ### Non-degenerate i.i.d. `Uniform(0, 1)` witness for Proposition 9 -/

section Witness

private lemma uniformZeroOne_measureReal_Ici (t : ℝ) :
    (TauCeti.Probability.uniformMeasure 0 1).real {x : ℝ | t ≤ x} =
      max 0 (min 1 (1 - t)) := by
  rw [Measure.real, TauCeti.Probability.uniformMeasure_apply]
  have h1 : (ENNReal.ofReal (1 - 0))⁻¹ = 1 := by norm_num
  rw [h1, one_mul]
  change (volume (Set.Ici t ∩ Set.Ioc 0 1)).toReal = max 0 (min 1 (1 - t))
  rcases le_or_gt t 0 with ht0 | ht0
  · have hinter : Set.Ici t ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 1 := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨ht0.trans h.1.le, h⟩⟩
    rw [hinter, Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num),
      min_eq_left (by linarith), max_eq_right (by norm_num)]
    norm_num
  · rcases le_or_gt t 1 with ht1 | ht1
    · have hinter : Set.Ici t ∩ Set.Ioc (0 : ℝ) 1 = Set.Icc t 1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
        exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ⟨ht0.trans_le h.1, h.2⟩⟩⟩
      rw [hinter, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht1)]
      rw [min_eq_right (by linarith), max_eq_right (sub_nonneg.mpr ht1)]
    · have hinter : Set.Ici t ∩ Set.Ioc (0 : ℝ) 1 = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_empty_iff_false,
          iff_false]
        rintro ⟨hx, _, h1⟩
        linarith
      rw [hinter, measure_empty, ENNReal.toReal_zero, min_eq_right (by linarith),
        max_eq_left (by linarith)]

private lemma tendsto_one_half_add_inv_nat_prod :
    Filter.Tendsto (fun p : ℕ × ℕ ↦ (1 / 2 : ℝ) + 1 / ((p.1 : ℝ) + (p.2 : ℝ) + 1))
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 (1 / 2 : ℝ)) := by
  have hden : Filter.Tendsto (fun p : ℕ × ℕ ↦ (p.1 : ℝ) + (p.2 : ℝ) + 1)
      (Filter.atTop ×ˢ Filter.atTop) Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun p ↦ ?_)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp Filter.tendsto_fst)
    dsimp
    linarith [Nat.cast_nonneg (α := ℝ) p.2]
  have hinv := tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop hden
  simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hinv

/-- Non-degenerate joint witness for Proposition 9 (`exists_tendsto_card_thresholdRefSet_witness`):
on an i.i.d. `Uniform(0, 1)` sequence `X_i` (`h = id`, `qHat n m = 1 / 2 + 1 / (n + m + 1)`,
`q^* = 1 / 2`), `G(t) = \max(0, \min(1, 1 - t))` is continuous with `G(1 / 2) = 1 / 2`, and
`|\widehat{\mathcal{R}}| / n → 1 / 2` almost surely. -/
theorem exists_tendsto_card_thresholdRefSet_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (P : Measure ℝ) (X : ℕ → Ω → ℝ) (qHat : ℕ → ℕ → Ω → ℝ),
      (∀ i, Measurable (X i)) ∧
      (∀ i, μ.map (X i) = P) ∧
      Pairwise (fun i j ↦ IndepFun (X i) (X j) μ) ∧
      (∀ᵐ ω ∂μ, Filter.Tendsto (fun p : ℕ × ℕ ↦ qHat p.1 p.2 ω)
        (Filter.atTop ×ˢ Filter.atTop) (𝓝 (1 / 2 : ℝ))) ∧
      Continuous (fun t : ℝ ↦ P.real {x : ℝ | t ≤ x}) ∧
      P.real {x : ℝ | (1 / 2 : ℝ) ≤ x} = 1 / 2 ∧
      (∀ᵐ ω ∂μ, Filter.Tendsto
        (fun p : ℕ × ℕ ↦
          (#(thresholdRefSet id (qHat p.1 p.2 ω) (fun i : Fin p.1 ↦ X i.1 ω)) : ℝ) /
            (p.1 : ℝ))
        (Filter.atTop ×ˢ Filter.atTop) (𝓝 (1 / 2 : ℝ))) := by
  let ν : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  let qHat : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun n m _ ↦ 1 / 2 + 1 / ((n : ℝ) + (m : ℝ) + 1)
  have hMeasX : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hiIndep : iIndepFun X μ := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ ↦ ν)
  have hIndep : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ) := fun _ _ hij ↦ hiIndep.indepFun hij
  have hMap : ∀ i, μ.map (X i) = ν := fun i ↦ by
    simpa [X] using Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) i
  have hqHat : ∀ᵐ ω ∂μ, Filter.Tendsto (fun p : ℕ × ℕ ↦ qHat p.1 p.2 ω)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 (1 / 2 : ℝ)) :=
    Filter.Eventually.of_forall fun _ ↦ tendsto_one_half_add_inv_nat_prod
  have hG : (fun t : ℝ ↦ ν.real {x : ℝ | t ≤ x}) = fun t : ℝ ↦ max 0 (min 1 (1 - t)) :=
    funext uniformZeroOne_measureReal_Ici
  have hCont : Continuous (fun t : ℝ ↦ ν.real {x : ℝ | t ≤ x}) := by
    rw [hG]; fun_prop
  have hVal : ν.real {x : ℝ | (1 / 2 : ℝ) ≤ x} = 1 / 2 := by
    rw [uniformZeroOne_measureReal_Ici]; norm_num
  have hLim := tendsto_card_thresholdRefSet_div_ae_of_continuous hMeasX hMap hIndep measurable_id
    hqHat hCont
  rw [show ν.real {x : ℝ | (1 / 2 : ℝ) ≤ id x} = 1 / 2 from hVal] at hLim
  exact ⟨ℕ → ℝ, inferInstance, μ, inferInstance, ν, X, qHat,
    hMeasX, hMap, hIndep, hqHat, hCont, hVal, hLim⟩

end Witness

end Papers.arxiv_2403_03868
