module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haozhou Hu, Harpreet S. Dhillon, R. Michael
   Buehrer, "Foundations of Vision-Based Localization: A New Approach to Localizability Analysis
   Using Stochastic Geometry", arXiv:2409.09525 (v1), https://arxiv.org/abs/2409.09525. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09525.RangeSets
public import Papers.arxiv_2409_09525.RangeVectors
public import Papers.arxiv_2409_09525.RelativeLocations

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Cross-Modality Comparisons, Table I, Asymptotic Limits, and Map Uniqueness (`arXiv:2409.09525v1`)

This module formalizes Section III monotonicity claims (line 307), the Section VI Remark
(`rangeVector` vs. `rangeSet`), Section VII (`Results and Discussions`, `\label{sec:simulation}`,
`\label{tab:comparison}`), error-free high-intensity limits across all modalities, and
multi-candidate map uniqueness (`p \simeq P_{\rm Loc}^{n-1}`, including the `n = 100`,
`P_{\rm Loc} = 0.999` worked example) of `arXiv:2409.09525v1`:

- **Cross-modality ordering**: pointwise and probabilistic hierarchies
  `count ≤ rangeSet ≤ rangeVector ≤ 1 - exp (-2 * m)` and
  `count ≤ rangeSet ≤ relLoc ≤ 1 - exp (-2 * m)`.
- **Noise monotonicity**: non-localizability is monotone and localizability is antitone in the
  noise tolerance `ε` for all three measurement modalities.
- **Table I parameter & bound comparisons**: `diskBallOverlapFrac dv ε ≤ (ε / dv)^2 ≤
  rangeOverlapFrac dv ε ≤ 1` for `0 ≤ ε ≤ dv` (`0 < dv`), monotonicity of `Real.besselI 0` on
  `[0, ∞)`, and ordering of the Table I non-localizability lower/upper bounds.
- **Intensity & visibility-radius monotonicity**: `m ↦ exp (-2 * m) * I_0 (2 * α * m)` is strictly
  decreasing on `[0, ∞)` for `0 ≤ α ≤ 1` (via `Real.besselI 1 z < Real.besselI 0 z`), yielding
  strict monotonicity of `localizabilityProb` in `lam` for count and range vectors and strict
  monotonicity in `dv` for count-based localizability.
- **Universal high-intensity limits**: as `lam → ∞`, `nonLocalizabilityProb → 0` and
  `localizabilityProb → 1` across count, range-set, relative-location, and range-vector modalities.
- **Multi-candidate map uniqueness (`p ≃ P_Loc^{n-1}`)**: exact product power
  `condLocalizabilityProb ^ m` for a fixed signature and pairwise separated candidate balls,
  Jensen lower bound `localizabilityProb ^ (n - 1) ≤ P[∀ i : Fin (n - 1), ¬ overlap ...]` for
  `n` pairwise separated candidate visibility disks, and the concrete `n = 100`, `P_Loc = 0.999`
  numerical example (`> 0.905`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2409_09525

private abbrev Cfg := PointConfig PlanarPoint
private abbrev pat0 (dv : ℝ) := landmarkPattern dv 0

/-! ### 1. Pointwise Overlap Hierarchy and Cross-Modality Probability Ordering -/

/-- Pointwise relative-location overlap implies range-set overlap (`|‖p‖ - ‖q‖| ≤ ‖p - q‖`). -/
theorem relLocOverlap_imp_rangeSetOverlap {ε : ℝ} {s₁ s₂ : Finset PlanarPoint}
    (h : relLocOverlap ε s₁ s₂) : rangeSetOverlap ε s₁ s₂ := by
  rw [relLocOverlap_def] at h
  rcases h with ⟨hcard, hdist⟩
  have hlen : (clockSortedPoints s₁).length = (clockSortedPoints s₂).length := by
    simp [length_clockSortedPoints, hcard]
  rcases (relLocMatchingDist_le_iff hlen).mp hdist with ⟨hε, σ, hσ⟩
  rw [rangeSetOverlap_iff]
  refine ⟨hcard, ?_⟩
  let f₁ : Fin s₁.card → ℝ := fun i ↦
    (clockSortedNorms s₁)[i.1]'(by simp [length_clockSortedNorms])
  let f₂ : Fin s₁.card → ℝ := fun i ↦
    (clockSortedNorms s₂)[i.1]'(i.2.trans_eq (by simp [length_clockSortedNorms, hcard]))
  have hf₁ : List.ofFn f₁ = clockSortedNorms s₁ :=
    List.ext_getElem (by simp [length_clockSortedNorms]) fun i hi _ ↦ by simp [f₁]
  have hf₂ : List.ofFn f₂ = clockSortedNorms s₂ :=
    List.ext_getElem (by simp [length_clockSortedNorms, hcard]) fun i hi _ ↦ by simp [f₂]
  rw [← hf₁, ← hf₂, rangeSetMatchingDist_ofFn_le_iff]
  let e : Fin s₁.card ≃ Fin (clockSortedPoints s₁).length :=
    finCongr (length_clockSortedPoints s₁).symm
  refine ⟨hε, e.trans (σ.trans e.symm), fun i ↦ ?_⟩
  have hi2 : (e.trans (σ.trans e.symm) i).1 < (clockSortedPoints s₂).length := by
    simpa [e] using (σ (e i)).2.trans_eq hlen
  have hf1_eq : f₁ i = ‖(clockSortedPoints s₁)[i.1]'(i.2.trans_eq
      (length_clockSortedPoints s₁).symm)‖ := by
    simp [f₁, clockSortedNorms_def]
  have hf2_eq : f₂ (e.trans (σ.trans e.symm) i) =
      ‖(clockSortedPoints s₂)[(σ (e i)).1]'hi2‖ := by
    simp [f₂, e, clockSortedNorms_def]
  rw [hf1_eq, hf2_eq]
  exact (abs_norm_sub_norm_le _ _).trans (hσ (e i))

/-- Equivalence between `rangeVectorOverlap` on `rangeVector` and `orderedRangeOverlap` on
`clockSortedNorms`. -/
theorem rangeVectorOverlap_iff_orderedRangeOverlap (ε : ℝ) (s₁ s₂ : Finset PlanarPoint) :
    rangeVectorOverlap ε (rangeVector s₁) (rangeVector s₂) ↔
      orderedRangeOverlap ε (clockSortedNorms s₁) (clockSortedNorms s₂) := by
  rw [rangeVectorOverlap_def, orderedRangeOverlap_iff, rangeVector_def, rangeVector_def]
  refine and_congr_right fun hlen ↦ ?_
  have hr₁ : rangeTupleDist (clockSortedNorms s₁) (clockSortedNorms s₂) ≤ ε ↔
      0 ≤ ε ∧ ∀ i : Fin (clockSortedNorms s₁).length,
        |(clockSortedNorms s₁)[i.1] - (clockSortedNorms s₂)[i.1]'(i.2.trans_eq hlen)| ≤ ε := by
    let g₁ : Fin (clockSortedNorms s₁).length → ℝ := fun i ↦ (clockSortedNorms s₁)[i.1]
    let g₂ : Fin (clockSortedNorms s₁).length → ℝ := fun i ↦
      (clockSortedNorms s₂)[i.1]'(i.2.trans_eq hlen)
    have hg₁ : List.ofFn g₁ = clockSortedNorms s₁ :=
      List.ext_getElem (by simp) fun _ _ _ ↦ by simp [g₁]
    have hg₂ : List.ofFn g₂ = clockSortedNorms s₂ :=
      List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp [g₂]
    conv_lhs => rw [← hg₁, ← hg₂]
    exact rangeTupleDist_ofFn_le_iff
  exact Iff.trans (paddedChebyshevDist_le_iff_of_length_eq 0 rfl hlen.symm) hr₁.symm

/-- Pointwise range-vector overlap implies range-set overlap (Section VI Remark). -/
theorem rangeVectorOverlap_imp_rangeSetOverlap {ε : ℝ} {s₁ s₂ : Finset PlanarPoint}
    (h : rangeVectorOverlap ε (rangeVector s₁) (rangeVector s₂)) : rangeSetOverlap ε s₁ s₂ := by
  rw [rangeVectorOverlap_iff_orderedRangeOverlap, orderedRangeOverlap_iff] at h
  rw [rangeSetOverlap_iff]
  exact ⟨by simpa [length_clockSortedNorms] using h.1,
    (rangeSetMatchingDist_le_rangeTupleDist h.1).trans h.2⟩

/-- Range-set overlap implies equal visible landmark counts. -/
theorem rangeSetOverlap_imp_card_eq {ε : ℝ} {s₁ s₂ : Finset PlanarPoint}
    (h : rangeSetOverlap ε s₁ s₂) : s₁.card = s₂.card :=
  ((rangeSetOverlap_iff ε s₁ s₂).mp h).1

/-- Relative-location overlap implies equal visible landmark counts. -/
theorem relLocOverlap_imp_card_eq {ε : ℝ} {s₁ s₂ : Finset PlanarPoint}
    (h : relLocOverlap ε s₁ s₂) : s₁.card = s₂.card :=
  ((relLocOverlap_def ε s₁ s₂).mp h).1

/-- Range-vector overlap implies equal visible landmark counts. -/
theorem rangeVectorOverlap_imp_card_eq {ε : ℝ} {s₁ s₂ : Finset PlanarPoint}
    (h : rangeVectorOverlap ε (rangeVector s₁) (rangeVector s₂)) : s₁.card = s₂.card := by
  simpa [length_rangeVector] using ((rangeVectorOverlap_def ε _ _).mp h).1

private lemma meas_count_diag (dv : ℝ) (x : PlanarPoint) :
    MeasurableSet {ω : Cfg | (pat0 dv ω).card = (landmarkPattern dv x ω).card} := by
  simp_rw [pat0, ← visibleCount_def]
  exact measurableSet_eq_fun (measurable_visibleCount dv 0) (measurable_visibleCount dv x)

private lemma meas_rangeSet_prod (dv ε : ℝ) :
    MeasurableSet {p : PointConfig PlanarPoint × PointConfig PlanarPoint |
      rangeSetOverlap ε (landmarkPattern dv 0 p.1) (landmarkPattern dv 0 p.2)} := by
  simp_rw [rangeSetOverlap_iff, ← visibleCount_def]
  exact (measurableSet_eq_fun ((measurable_visibleCount dv 0).comp measurable_fst)
      ((measurable_visibleCount dv 0).comp measurable_snd)).inter
    (measurableSet_le (measurable_rangeSetMatchingDist.comp
      (((measurable_clockSortedNorms_landmarkPattern dv 0).comp measurable_fst).prodMk
        ((measurable_clockSortedNorms_landmarkPattern dv 0).comp measurable_snd)))
      measurable_const)

private lemma meas_rangeSet_diag (dv ε : ℝ) (x : PlanarPoint) :
    MeasurableSet {ω : Cfg | rangeSetOverlap ε (pat0 dv ω) (landmarkPattern dv x ω)} := by
  simp_rw [rangeSetOverlap_iff, pat0, ← visibleCount_def]
  exact (measurableSet_eq_fun (measurable_visibleCount dv 0) (measurable_visibleCount dv x)).inter
    (measurableSet_le (measurable_rangeSetMatchingDist.comp
      ((measurable_clockSortedNorms_landmarkPattern dv 0).prodMk
        (measurable_clockSortedNorms_landmarkPattern dv x))) measurable_const)

private lemma meas_rangeVector_diag (dv ε : ℝ) (x : PlanarPoint) :
    MeasurableSet {ω : Cfg |
      rangeVectorOverlap ε (rangeVector (pat0 dv ω)) (rangeVector (landmarkPattern dv x ω))} :=
  (measurableSet_rangeVectorOverlap ε).preimage
    ((measurable_rangeVector_landmarkPattern dv 0).prodMk
      (measurable_rangeVector_landmarkPattern dv x))

private lemma meas_relLoc_diag (dv ε : ℝ) (x : PlanarPoint) :
    MeasurableSet {ω : Cfg | relLocOverlap ε (pat0 dv ω) (landmarkPattern dv x ω)} :=
  (measurableSet_relLocOverlap_prod dv ε x).preimage (measurable_id.prodMk measurable_id)

private lemma loc_le_of_pointwise {α β : Type*} (lam : ℝ≥0) (dv : ℝ) (x : PlanarPoint)
    {m₁ : Finset PlanarPoint → α} {r₁ : α → α → Prop}
    {m₂ : Finset PlanarPoint → β} {r₂ : β → β → Prop}
    (hm₁ : MeasurableSet {ω : Cfg | r₁ (m₁ (pat0 dv ω)) (m₁ (landmarkPattern dv x ω))})
    (hm₂ : MeasurableSet {ω : Cfg | r₂ (m₂ (pat0 dv ω)) (m₂ (landmarkPattern dv x ω))})
    (himp : ∀ s₁ s₂, r₂ (m₂ s₁) (m₂ s₂) → r₁ (m₁ s₁) (m₁ s₂)) :
    localizabilityProb lam dv x m₁ r₁ ≤ localizabilityProb lam dv x m₂ r₂ := by
  rw [localizabilityProb_eq_one_sub_nonLocalizabilityProb lam dv x m₁ r₁ hm₁,
    localizabilityProb_eq_one_sub_nonLocalizabilityProb lam dv x m₂ r₂ hm₂,
    nonLocalizabilityProb_def, nonLocalizabilityProb_def]
  exact sub_le_sub_left (measureReal_mono fun _ h ↦ himp _ _ h) 1

/-- Count-based localizability never exceeds range-set localizability (for any `x : PlanarPoint`).
-/
theorem localizabilityProb_count_le_rangeSet (lam : ℝ≥0) (dv ε : ℝ) (x : PlanarPoint) :
    localizabilityProb lam dv x Finset.card (· = ·) ≤
      localizabilityProb lam dv x id (rangeSetOverlap ε) :=
  loc_le_of_pointwise lam dv x (meas_count_diag dv x) (meas_rangeSet_diag dv ε x)
    fun _ _ ↦ rangeSetOverlap_imp_card_eq

/-- Range-set localizability never exceeds range-vector localizability (Section VI Remark, for any
`x : PlanarPoint`). -/
theorem localizabilityProb_rangeSet_le_rangeVector (lam : ℝ≥0) (dv ε : ℝ) (x : PlanarPoint) :
    localizabilityProb lam dv x id (rangeSetOverlap ε) ≤
      localizabilityProb lam dv x rangeVector (rangeVectorOverlap ε) :=
  loc_le_of_pointwise lam dv x (meas_rangeSet_diag dv ε x) (meas_rangeVector_diag dv ε x)
    fun _ _ ↦ rangeVectorOverlap_imp_rangeSetOverlap

/-- Range-set localizability never exceeds relative-location localizability (for any `x`). -/
theorem localizabilityProb_rangeSet_le_relLoc (lam : ℝ≥0) (dv ε : ℝ) (x : PlanarPoint) :
    localizabilityProb lam dv x id (rangeSetOverlap ε) ≤
      localizabilityProb lam dv x id (relLocOverlap ε) :=
  loc_le_of_pointwise lam dv x (meas_rangeSet_diag dv ε x) (meas_relLoc_diag dv ε x)
    fun _ _ ↦ relLocOverlap_imp_rangeSetOverlap

/-- Full Section VII chain for range measurements when `0 ≤ dv` and `2 * dv ≤ ‖x‖`:
`count ≤ rangeSet ≤ rangeVector ≤ 1 - exp (-2 * m)`. -/
theorem localizabilityProb_chain_rangeVector (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 ≤ dv) (hε : 0 ≤ ε)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) :
    localizabilityProb lam dv x Finset.card (· = ·) ≤
        localizabilityProb lam dv x id (rangeSetOverlap ε) ∧
      localizabilityProb lam dv x id (rangeSetOverlap ε) ≤
        localizabilityProb lam dv x rangeVector (rangeVectorOverlap ε) ∧
      localizabilityProb lam dv x rangeVector (rangeVectorOverlap ε) ≤
        1 - Real.exp (-2 * meanVisibleCount lam dv) :=
  ⟨localizabilityProb_count_le_rangeSet lam dv ε x,
    localizabilityProb_rangeSet_le_rangeVector lam dv ε x,
    localizabilityProb_le_one_sub_exp lam hdv hx rangeVector (rangeVectorOverlap ε)
      (by simp [rangeVectorOverlap_def, hε]) (meas_rangeVector_diag dv ε x)⟩

/-- Full Section VII chain for set measurements when `0 ≤ dv`, `0 ≤ ε`, and `2 * dv ≤ ‖x‖`:
`count ≤ rangeSet ≤ relLoc ≤ 1 - exp (-2 * m)`. -/
theorem localizabilityProb_chain_relLoc (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 ≤ dv) (hε : 0 ≤ ε)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) :
    localizabilityProb lam dv x Finset.card (· = ·) ≤
        localizabilityProb lam dv x id (rangeSetOverlap ε) ∧
      localizabilityProb lam dv x id (rangeSetOverlap ε) ≤
        localizabilityProb lam dv x id (relLocOverlap ε) ∧
      localizabilityProb lam dv x id (relLocOverlap ε) ≤
        1 - Real.exp (-2 * meanVisibleCount lam dv) :=
  ⟨localizabilityProb_count_le_rangeSet lam dv ε x,
    localizabilityProb_rangeSet_le_relLoc lam dv ε x,
    localizabilityProb_le_one_sub_exp lam hdv hx id (relLocOverlap ε)
      (by simp [relLocOverlap_def, hε]) (meas_relLoc_diag dv ε x)⟩

/-! ### 2. Noise-Tolerance Monotonicity in `ε` -/

private lemma antitone_loc_of {α : Type*} (lam : ℝ≥0) (dv : ℝ) (x : PlanarPoint)
    (meas : Finset PlanarPoint → α) (ov : ℝ → α → α → Prop)
    (hm : ∀ ε, MeasurableSet {ω : Cfg | ov ε (meas (pat0 dv ω)) (meas (landmarkPattern dv x ω))})
    (hmono : ∀ {ε₁ ε₂}, ε₁ ≤ ε₂ → ∀ s₁ s₂, ov ε₁ s₁ s₂ → ov ε₂ s₁ s₂) :
    Antitone (fun ε : ℝ ↦ localizabilityProb lam dv x meas (ov ε)) :=
  fun _ _ hε ↦ loc_le_of_pointwise lam dv x (hm _) (hm _) fun _ _ ↦ hmono hε _ _

private lemma mono_nloc_of {α : Type*} (lam : ℝ≥0) (dv : ℝ) (x : PlanarPoint)
    (meas : Finset PlanarPoint → α) (ov : ℝ → α → α → Prop)
    (hmono : ∀ {ε₁ ε₂}, ε₁ ≤ ε₂ → ∀ s₁ s₂, ov ε₁ s₁ s₂ → ov ε₂ s₁ s₂) :
    Monotone (fun ε : ℝ ↦ nonLocalizabilityProb lam dv x meas (ov ε)) :=
  fun _ _ hε ↦ by
    dsimp only
    rw [nonLocalizabilityProb_def, nonLocalizabilityProb_def]
    exact measureReal_mono fun _ h ↦ hmono hε _ _ h

theorem antitone_localizabilityProb_rangeVector (lam : ℝ≥0) (dv : ℝ) (x : PlanarPoint) :
    Antitone (fun ε : ℝ ↦ localizabilityProb lam dv x rangeVector (rangeVectorOverlap ε)) :=
  antitone_loc_of lam dv x rangeVector rangeVectorOverlap (fun ε ↦ meas_rangeVector_diag dv ε x)
    fun hε _ _ h ↦ by
      rw [rangeVectorOverlap_def] at h ⊢
      exact ⟨h.1, h.2.trans hε⟩

theorem mono_nonLocalizabilityProb_rangeVector (lam : ℝ≥0) (dv : ℝ) (x : PlanarPoint) :
    Monotone (fun ε : ℝ ↦ nonLocalizabilityProb lam dv x rangeVector (rangeVectorOverlap ε)) :=
  mono_nloc_of lam dv x rangeVector rangeVectorOverlap fun hε _ _ h ↦ by
    rw [rangeVectorOverlap_def] at h ⊢
    exact ⟨h.1, h.2.trans hε⟩

theorem antitone_localizabilityProb_relLoc (lam : ℝ≥0) (dv : ℝ) (x : PlanarPoint) :
    Antitone (fun ε : ℝ ↦ localizabilityProb lam dv x id (relLocOverlap ε)) :=
  antitone_loc_of lam dv x id relLocOverlap (fun ε ↦ meas_relLoc_diag dv ε x) fun hε _ _ h ↦ by
    rw [relLocOverlap_def] at h ⊢
    exact ⟨h.1, h.2.trans hε⟩

theorem mono_nonLocalizabilityProb_relLoc (lam : ℝ≥0) (dv : ℝ) (x : PlanarPoint) :
    Monotone (fun ε : ℝ ↦ nonLocalizabilityProb lam dv x id (relLocOverlap ε)) :=
  mono_nloc_of lam dv x id relLocOverlap fun hε _ _ h ↦ by
    rw [relLocOverlap_def] at h ⊢
    exact ⟨h.1, h.2.trans hε⟩

theorem antitone_localizabilityProb_rangeSet (lam : ℝ≥0) (dv : ℝ) (x : PlanarPoint) :
    Antitone (fun ε : ℝ ↦ localizabilityProb lam dv x id (rangeSetOverlap ε)) :=
  antitone_loc_of lam dv x id rangeSetOverlap (fun ε ↦ meas_rangeSet_diag dv ε x)
    fun hε _ _ h ↦ by
      rw [rangeSetOverlap_iff] at h ⊢
      exact ⟨h.1, h.2.trans hε⟩

theorem mono_nonLocalizabilityProb_rangeSet (lam : ℝ≥0) (dv : ℝ) (x : PlanarPoint) :
    Monotone (fun ε : ℝ ↦ nonLocalizabilityProb lam dv x id (rangeSetOverlap ε)) :=
  mono_nloc_of lam dv x id rangeSetOverlap fun hε _ _ h ↦ by
    rw [rangeSetOverlap_iff] at h ⊢
    exact ⟨h.1, h.2.trans hε⟩

/-! ### 3. Table I Parameter & Bound Comparisons (`\label{tab:comparison}`) -/

private lemma hasSum_I0 (x : ℝ) :
    HasSum (fun k : ℕ ↦ (x / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2)) (Real.besselI 0 x) :=
  (by simpa only [Nat.cast_zero] using Real.hasSum_besselI_natCast 0 x : HasSum _ _).congr_fun
    fun k ↦ by rw [add_zero, Nat.add_zero, sq]

/-- `Real.besselI 0` is monotone on `[0, ∞)`. -/
theorem besselI_zero_mono_nonneg {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (h12 : x₁ ≤ x₂) :
    Real.besselI 0 x₁ ≤ Real.besselI 0 x₂ := by
  refine hasSum_le (fun k ↦ ?_) (hasSum_I0 x₁) (hasSum_I0 x₂)
  gcongr

/-- `Real.besselI 0` is strictly increasing on `[0, ∞)`. -/
theorem besselI_zero_strictMonoOn_Ici : StrictMonoOn (Real.besselI 0) (Set.Ici 0) := by
  intro x₁ hx₁ x₂ _ h12
  refine hasSum_lt (i := 1) (fun k ↦ ?_) ?_ (hasSum_I0 x₁) (hasSum_I0 x₂)
  · have : 0 ≤ x₁ := hx₁
    gcongr
  · simp only [mul_one, Nat.factorial_one, Nat.cast_one, one_pow, div_one]
    have : 0 ≤ x₁ / 2 := div_nonneg hx₁ zero_le_two
    have : x₁ / 2 < x₂ / 2 := by linarith
    exact pow_lt_pow_left₀ ‹x₁ / 2 < x₂ / 2› ‹0 ≤ x₁ / 2› two_ne_zero

/-- For `0 < dv` and `0 ≤ ε ≤ dv`, `(ε / dv) ^ 2 ≤ rangeOverlapFrac dv ε`. -/
theorem sq_div_le_rangeOverlapFrac {dv ε : ℝ} (hdv : 0 < dv) (hε0 : 0 ≤ ε) (hε : ε ≤ dv) :
    (ε / dv) ^ 2 ≤ rangeOverlapFrac dv ε := by
  rw [rangeOverlapFrac_of_mem_Icc hdv hε0 hε, div_pow, ← sub_nonneg]
  have hdiff : (8 * dv ^ 3 * ε - 6 * dv ^ 2 * ε ^ 2 + ε ^ 4) / (3 * dv ^ 4) - ε ^ 2 / dv ^ 2 =
      ε * (dv - ε) * (6 * dv ^ 2 + dv * (dv - ε) + (dv ^ 2 - ε ^ 2)) / (3 * dv ^ 4) := by
    field_simp [hdv.ne']
    ring
  rw [hdiff]
  have h1 : 0 ≤ dv - ε := sub_nonneg.mpr hε
  have h2 : 0 ≤ dv ^ 2 - ε ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hε0 hε 2)
  positivity

/-- Strict inequality `(ε / dv) ^ 2 < rangeOverlapFrac dv ε` for `0 < ε < dv`. -/
theorem sq_div_lt_rangeOverlapFrac {dv ε : ℝ} (hε0 : 0 < ε) (hε : ε < dv) :
    (ε / dv) ^ 2 < rangeOverlapFrac dv ε := by
  have hdv : 0 < dv := hε0.trans hε
  rw [rangeOverlapFrac_of_lt hdv hε0.le hε, div_pow, ← sub_pos]
  have hdiff : (8 * dv ^ 3 * ε - 6 * dv ^ 2 * ε ^ 2 + ε ^ 4) / (3 * dv ^ 4) - ε ^ 2 / dv ^ 2 =
      ε * (dv - ε) * (6 * dv ^ 2 + dv * (dv - ε) + (dv ^ 2 - ε ^ 2)) / (3 * dv ^ 4) := by
    field_simp [hdv.ne']
    ring
  rw [hdiff]
  have h1 : 0 < dv - ε := sub_pos.mpr hε
  have h2 : 0 ≤ dv ^ 2 - ε ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hε0.le hε.le 2)
  positivity

/-- Table I effective overlap factor ordering for `0 < dv` and `0 ≤ ε ≤ dv`:
`0 ≤ diskBallOverlapFrac dv ε ≤ (ε / dv) ^ 2 ≤ rangeOverlapFrac dv ε ≤ 1`. -/
theorem tableOne_alpha_chain {dv ε : ℝ} (hdv : 0 < dv) (hε0 : 0 ≤ ε) (hε : ε ≤ dv) :
    0 ≤ diskBallOverlapFrac dv ε ∧
      diskBallOverlapFrac dv ε ≤ (ε / dv) ^ 2 ∧
      (ε / dv) ^ 2 ≤ rangeOverlapFrac dv ε ∧
      rangeOverlapFrac dv ε ≤ 1 :=
  ⟨diskBallOverlapFrac_nonneg dv ε,
    (diskBallOverlapFrac_le_min hdv hε0).trans (min_le_right _ _),
    sq_div_le_rangeOverlapFrac hdv hε0 hε,
    rangeOverlapFrac_le_one dv ε⟩

/-- Strict Table I `α` chain when `0 < ε < dv`. -/
theorem tableOne_alpha_strict_chain {dv ε : ℝ} (hε0 : 0 < ε) (hε : ε < dv) :
    diskBallOverlapFrac dv ε < (ε / dv) ^ 2 ∧
      (ε / dv) ^ 2 < rangeOverlapFrac dv ε ∧
      rangeOverlapFrac dv ε < 1 := by
  have hdv : 0 < dv := hε0.trans hε
  refine ⟨diskBallOverlapFrac_lt_sq_div hdv hε0, sq_div_lt_rangeOverlapFrac hε0 hε, ?_⟩
  rw [rangeOverlapFrac_of_lt hdv hε0.le hε, div_lt_one (by positivity), ← sub_pos]
  have hdiff : 3 * dv ^ 4 - (8 * dv ^ 3 * ε - 6 * dv ^ 2 * ε ^ 2 + ε ^ 4) =
      (dv - ε) ^ 3 * (3 * dv + ε) := by
    ring
  rw [hdiff]
  have h1 : 0 < dv - ε := sub_pos.mpr hε
  positivity

/-- Ordering of the Table I Bessel non-localizability expressions (`\label{tab:comparison}`) for
`0 < dv` and `0 ≤ ε ≤ dv`:
`exp (-2 * m) * I_0 (2 * m * √α_rel_rep) ≤ exp (-2 * m) * I_0 (2 * m * ε / dv) ≤
 exp (-2 * m) * I_0 (2 * m * √α_range) ≤ exp (-2 * m) * I_0 (2 * m)`. -/
theorem tableOne_bessel_nloc_bounds_le (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 < dv) (hε0 : 0 ≤ ε)
    (hε : ε ≤ dv) :
    let m := meanVisibleCount lam dv
    Real.exp (-2 * m) * Real.besselI 0 (2 * m * Real.sqrt (diskBallOverlapFrac dv ε)) ≤
        Real.exp (-2 * m) * Real.besselI 0 (2 * m * (ε / dv)) ∧
      Real.exp (-2 * m) * Real.besselI 0 (2 * m * (ε / dv)) ≤
        Real.exp (-2 * m) * Real.besselI 0 (2 * m * Real.sqrt (rangeOverlapFrac dv ε)) ∧
      Real.exp (-2 * m) * Real.besselI 0 (2 * m * Real.sqrt (rangeOverlapFrac dv ε)) ≤
        Real.exp (-2 * m) * Real.besselI 0 (2 * m) := by
  intro m
  have hm0 : 0 ≤ m := meanVisibleCount_nonneg lam dv
  have hexp0 : 0 ≤ Real.exp (-2 * m) := (Real.exp_pos _).le
  rcases tableOne_alpha_chain hdv hε0 hε with ⟨h0, h1, h2, h3⟩
  have hs1 : Real.sqrt (diskBallOverlapFrac dv ε) ≤ ε / dv :=
    (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (div_nonneg hε0 hdv.le))
  have hs2 : ε / dv ≤ Real.sqrt (rangeOverlapFrac dv ε) :=
    (Real.sqrt_sq (div_nonneg hε0 hdv.le)).symm.trans_le (Real.sqrt_le_sqrt h2)
  have hs3 : Real.sqrt (rangeOverlapFrac dv ε) ≤ 1 := Real.sqrt_le_one.mpr h3
  refine ⟨mul_le_mul_of_nonneg_left (besselI_zero_mono_nonneg (by positivity)
      (mul_le_mul_of_nonneg_left hs1 (by positivity))) hexp0,
    mul_le_mul_of_nonneg_left (besselI_zero_mono_nonneg (by positivity)
      (mul_le_mul_of_nonneg_left hs2 (by positivity))) hexp0,
    mul_le_mul_of_nonneg_left (besselI_zero_mono_nonneg (by positivity)
      (by simpa using mul_le_mul_of_nonneg_left hs3 (by positivity))) hexp0⟩

/-- Ordering of the Table I exponential upper bounds on `P_{N-Loc}` for `0 < dv` and `0 ≤ ε ≤ dv`.
-/
theorem tableOne_exp_nloc_bounds_le (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 < dv) (hε0 : 0 ≤ ε)
    (hε : ε ≤ dv) :
    let m := meanVisibleCount lam dv
    Real.exp (m ^ 2 * diskBallOverlapFrac dv ε - 2 * m) ≤
        Real.exp (m ^ 2 * (ε / dv) ^ 2 - 2 * m) ∧
      Real.exp (m ^ 2 * (ε / dv) ^ 2 - 2 * m) ≤
        Real.exp (m ^ 2 * rangeOverlapFrac dv ε - 2 * m) := by
  intro m
  have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
  rcases tableOne_alpha_chain hdv hε0 hε with ⟨_, h1, h2, _⟩
  exact ⟨Real.exp_le_exp.mpr (by nlinarith), Real.exp_le_exp.mpr (by nlinarith)⟩

/-! ### 4. Intensity (`lam`) & Visibility-Radius (`dv`) Monotonicity via `I_1 < I_0` -/

/-- Strict Bessel order inequality `I_1(z) < I_0(z)` for every `z : ℝ`. -/
theorem besselI_one_lt_besselI_zero (z : ℝ) :
    Real.besselI 1 z < Real.besselI 0 z := by
  have hi0 := Real.integral_exp_mul_cos_mul_cos z 0
  have hi1 := Real.integral_exp_mul_cos_mul_cos z 1
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, Nat.cast_one, one_mul] at hi0 hi1
  let f : ℝ → ℝ := fun θ ↦ Real.exp (z * Real.cos θ) * (1 - Real.cos θ)
  have hf_cont : Continuous f := by fun_prop
  have hsub : 2 * π * (Real.besselI 0 z - Real.besselI 1 z) = ∫ θ in -π..π, f θ := by
    have h0 : IntervalIntegrable (fun θ ↦ Real.exp (z * Real.cos θ)) volume (-π) π :=
      (by fun_prop : Continuous fun θ ↦ Real.exp (z * Real.cos θ)).intervalIntegrable _ _
    have h1 : IntervalIntegrable (fun θ ↦ Real.exp (z * Real.cos θ) * Real.cos θ) volume (-π) π :=
      (by fun_prop : Continuous fun θ ↦
        Real.exp (z * Real.cos θ) * Real.cos θ).intervalIntegrable _ _
    have heq : ∫ θ in -π..π, f θ =
        (∫ θ in -π..π, Real.exp (z * Real.cos θ)) -
          ∫ θ in -π..π, Real.exp (z * Real.cos θ) * Real.cos θ := by
      rw [← intervalIntegral.integral_sub h0 h1]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      dsimp only [f]
      ring
    rw [heq, hi0, hi1]
    ring
  have hsplit : ∫ θ in -π..π, f θ =
      (∫ θ in -π..0, f θ) + ∫ θ in 0..π, f θ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (-π) 0) (hf_cont.intervalIntegrable 0 π)).symm
  have hleft_nn : 0 ≤ ∫ θ in -π..0, f θ := by
    refine intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦ ?_
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.cos_le_one θ))
  have hright_pos : 0 < ∫ θ in 0..π, f θ := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (hf_cont.intervalIntegrable 0 π) (fun θ hθ ↦ ?_) Real.pi_pos
    have hcos_lt : Real.cos θ < 1 := by
      simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1
    exact mul_pos (Real.exp_pos _) (sub_pos.mpr hcos_lt)
  have hint_pos : 0 < ∫ θ in -π..π, f θ := by linarith
  have : 0 < 2 * π * (Real.besselI 0 z - Real.besselI 1 z) := by linarith [hsub]
  nlinarith [Real.pi_pos]

/-- For `0 ≤ α ≤ 1`, `m ↦ exp (-2 * m) * I_0 (2 * α * m)` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_exp_neg_two_mul_besselI {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    StrictAntiOn (fun m : ℝ ↦ Real.exp (-2 * m) * Real.besselI 0 (2 * α * m)) (Set.Ici 0) := by
  rcases hα0.eq_or_lt with rfl | hα_pos
  · simp only [mul_zero, zero_mul, Real.besselI_zero, ↓reduceIte, mul_one]
    intro m₁ _ m₂ _ h12
    exact Real.exp_lt_exp.mpr (by linarith)
  · let g : ℝ → ℝ := fun m ↦ Real.exp (-2 * m) * Real.besselI 0 (2 * α * m)
    have hcont : Continuous g := by
      have hb0 : Continuous (Real.besselI 0) := by
        simpa only [Nat.cast_zero] using Real.continuous_besselI_natCast 0
      exact (by fun_prop : Continuous fun m : ℝ ↦ Real.exp (-2 * m)).mul
        (hb0.comp (by fun_prop : Continuous fun m : ℝ ↦ 2 * α * m))
    refine strictAntiOn_of_deriv_neg (convex_Ici (0 : ℝ)) hcont.continuousOn fun m hm ↦ ?_
    rw [interior_Ici] at hm
    have hm_pos : 0 < m := hm
    have hz_pos : 0 < 2 * α * m := by positivity
    have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t)) (-2 * Real.exp (-2 * m)) m := by
      convert (((hasDerivAt_id' m).const_mul (-2)).exp) using 1
      ring
    have hd_bes : HasDerivAt (fun t : ℝ ↦ Real.besselI 0 (2 * α * t))
        (Real.besselI 1 (2 * α * m) * (2 * α)) m := by
      have hb := (Real.hasDerivAt_besselI 0 hz_pos.ne').comp m
        ((hasDerivAt_id' m).const_mul (2 * α))
      convert hb using 1
      · simp [Function.comp_def]
      · norm_num
    have hd_g : HasDerivAt g
        (-2 * Real.exp (-2 * m) * Real.besselI 0 (2 * α * m) +
          Real.exp (-2 * m) * (Real.besselI 1 (2 * α * m) * (2 * α))) m :=
      hd_exp.mul hd_bes
    rw [hd_g.deriv]
    have hI1_pos : 0 < Real.besselI 1 (2 * α * m) :=
      Real.besselI_pos (by norm_num) hz_pos
    have hI_lt : Real.besselI 1 (2 * α * m) < Real.besselI 0 (2 * α * m) :=
      besselI_one_lt_besselI_zero (2 * α * m)
    have hle : α * Real.besselI 1 (2 * α * m) < Real.besselI 0 (2 * α * m) := by
      nlinarith [mul_le_mul_of_nonneg_right hα1 hI1_pos.le]
    nlinarith [Real.exp_pos (-2 * m)]

/-- Count-based non-localizability strictly decreases as intensity `lam : ℝ≥0` increases
(Section III line 307 & Section VII line 1006). -/
theorem strictAnti_nonLocalizabilityProb_count {dv : ℝ} (hdv : 0 < dv) {x : PlanarPoint}
    (hx : 2 * dv ≤ ‖x‖) :
    StrictAnti (fun lam : ℝ≥0 ↦ nonLocalizabilityProb lam dv x Finset.card (· = ·)) := by
  intro lam₁ lam₂ h12
  dsimp only
  have heq (lam : ℝ≥0) : nonLocalizabilityProb lam dv x Finset.card (· = ·) =
      Real.exp (-2 * meanVisibleCount lam dv) * Real.besselI 0 (2 * meanVisibleCount lam dv) := by
    have h1 := localizabilityProb_eq_one_sub_nonLocalizabilityProb lam dv x Finset.card (· = ·)
      (meas_count_diag dv x)
    linarith [localizabilityProb_count_eq lam hdv.le hx]
  rw [heq lam₁, heq lam₂]
  have hm_lt : meanVisibleCount lam₁ dv < meanVisibleCount lam₂ dv := by
    rw [meanVisibleCount_def, meanVisibleCount_def, mul_assoc, mul_assoc]
    have hcoe : (lam₁ : ℝ) < (lam₂ : ℝ) := NNReal.coe_lt_coe.mpr h12
    nlinarith [show 0 < π * dv ^ 2 by positivity]
  simpa using strictAntiOn_exp_neg_two_mul_besselI zero_le_one le_rfl
    (meanVisibleCount_nonneg lam₁ dv) (meanVisibleCount_nonneg lam₂ dv) hm_lt

/-- Count-based localizability strictly increases with intensity `lam : ℝ≥0` (Section III,
line 307). -/
theorem strictMono_localizabilityProb_count {dv : ℝ} (hdv : 0 < dv) {x : PlanarPoint}
    (hx : 2 * dv ≤ ‖x‖) :
    StrictMono (fun lam : ℝ≥0 ↦ localizabilityProb lam dv x Finset.card (· = ·)) := by
  intro lam₁ lam₂ h12
  have h1 := localizabilityProb_eq_one_sub_nonLocalizabilityProb lam₁ dv x Finset.card (· = ·)
    (meas_count_diag dv x)
  have h2 := localizabilityProb_eq_one_sub_nonLocalizabilityProb lam₂ dv x Finset.card (· = ·)
    (meas_count_diag dv x)
  linarith [strictAnti_nonLocalizabilityProb_count hdv hx h12]

/-- Under two independent realizations (`localizabilityProbIndep`), count-based localizability
strictly increases with maximum visibility distance `dv` on `[0, ∞)` whenever `0 < lam`
(Section III, line 307). -/
theorem strictMonoOn_localizabilityProbIndep_count_dv {lam : ℝ≥0} (hlam : 0 < lam)
    (x : PlanarPoint) :
    StrictMonoOn (fun dv : ℝ ↦ localizabilityProbIndep lam dv x Finset.card (· = ·))
      (Set.Ici 0) := by
  intro dv₁ hdv₁ dv₂ hdv₂ h12
  have h1 := localizabilityProbIndep_count_eq lam hdv₁ x
  have h2 := localizabilityProbIndep_count_eq lam hdv₂ x
  have hm_lt : meanVisibleCount lam dv₁ < meanVisibleCount lam dv₂ := by
    rw [meanVisibleCount_def, meanVisibleCount_def]
    have hsq : dv₁ ^ 2 < dv₂ ^ 2 := pow_lt_pow_left₀ h12 hdv₁ two_ne_zero
    have hlp : 0 < (lam : ℝ) * π := mul_pos (NNReal.coe_pos.mpr hlam) Real.pi_pos
    exact mul_lt_mul_of_pos_left hsq hlp
  have hdec := strictAntiOn_exp_neg_two_mul_besselI zero_le_one le_rfl
    (meanVisibleCount_nonneg lam dv₁) (meanVisibleCount_nonneg lam dv₂) hm_lt
  simp only [mul_one] at hdec
  dsimp only
  linarith

/-- On the disjoint-disk visibility regime `{dv : ℝ | 0 ≤ dv ∧ 2 * dv ≤ ‖x‖}`, single-PPP
count-based localizability strictly increases with `dv` whenever `0 < lam` (Section III,
line 307). -/
theorem strictMonoOn_localizabilityProb_count_dv {lam : ℝ≥0} (hlam : 0 < lam)
    (x : PlanarPoint) :
    StrictMonoOn (fun dv : ℝ ↦ localizabilityProb lam dv x Finset.card (· = ·))
      {dv : ℝ | 0 ≤ dv ∧ 2 * dv ≤ ‖x‖} := by
  intro dv₁ hdv₁ dv₂ hdv₂ h12
  have hm1 : MeasurableSet {p : PointConfig PlanarPoint × PointConfig PlanarPoint |
      (landmarkPattern dv₁ 0 p.1).card = (landmarkPattern dv₁ x p.2).card} := by
    simp_rw [← visibleCount_def]
    exact measurableSet_eq_fun ((measurable_visibleCount dv₁ 0).comp measurable_fst)
      ((measurable_visibleCount dv₁ x).comp measurable_snd)
  have hm2 : MeasurableSet {p : PointConfig PlanarPoint × PointConfig PlanarPoint |
      (landmarkPattern dv₂ 0 p.1).card = (landmarkPattern dv₂ x p.2).card} := by
    simp_rw [← visibleCount_def]
    exact measurableSet_eq_fun ((measurable_visibleCount dv₂ 0).comp measurable_fst)
      ((measurable_visibleCount dv₂ x).comp measurable_snd)
  dsimp only
  rw [localizabilityProb_eq_localizabilityProbIndep lam hdv₁.2 Finset.card (· = ·) hm1,
    localizabilityProb_eq_localizabilityProbIndep lam hdv₂.2 Finset.card (· = ·) hm2]
  exact strictMonoOn_localizabilityProbIndep_count_dv hlam x hdv₁.1 hdv₂.1 h12

/-- Range-vector non-localizability strictly decreases as intensity `lam : ℝ≥0` increases. -/
theorem strictAnti_nonLocalizabilityProb_rangeVector {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) :
    StrictAnti (fun lam : ℝ≥0 ↦
      nonLocalizabilityProb lam dv x rangeVector (rangeVectorOverlap ε)) := by
  intro lam₁ lam₂ h12
  dsimp only
  have heq (lam : ℝ≥0) : nonLocalizabilityProb lam dv x rangeVector (rangeVectorOverlap ε) =
      Real.exp (-2 * meanVisibleCount lam dv) *
        Real.besselI 0 (2 * meanVisibleCount lam dv * Real.sqrt (rangeOverlapFrac dv ε)) := by
    have h1 := localizabilityProb_eq_one_sub_nonLocalizabilityProb lam dv x rangeVector
      (rangeVectorOverlap ε) (meas_rangeVector_diag dv ε x)
    linarith [localizabilityProb_rangeVector_eq lam hdv hε hx]
  rw [heq lam₁, heq lam₂]
  have hm_lt : meanVisibleCount lam₁ dv < meanVisibleCount lam₂ dv := by
    rw [meanVisibleCount_def, meanVisibleCount_def, mul_assoc, mul_assoc]
    have hcoe : (lam₁ : ℝ) < (lam₂ : ℝ) := NNReal.coe_lt_coe.mpr h12
    nlinarith [show 0 < π * dv ^ 2 by positivity]
  have hcmp := strictAntiOn_exp_neg_two_mul_besselI (Real.sqrt_nonneg _)
    (Real.sqrt_le_one.mpr (rangeOverlapFrac_le_one dv ε)) (meanVisibleCount_nonneg lam₁ dv)
    (meanVisibleCount_nonneg lam₂ dv) hm_lt
  simpa only [mul_right_comm] using hcmp

/-- Range-vector localizability strictly increases with intensity `lam : ℝ≥0`. -/
theorem strictMono_localizabilityProb_rangeVector {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) :
    StrictMono (fun lam : ℝ≥0 ↦
      localizabilityProb lam dv x rangeVector (rangeVectorOverlap ε)) := by
  intro lam₁ lam₂ h12
  have h1 := localizabilityProb_eq_one_sub_nonLocalizabilityProb lam₁ dv x rangeVector
    (rangeVectorOverlap ε) (meas_rangeVector_diag dv ε x)
  have h2 := localizabilityProb_eq_one_sub_nonLocalizabilityProb lam₂ dv x rangeVector
    (rangeVectorOverlap ε) (meas_rangeVector_diag dv ε x)
  linarith [strictAnti_nonLocalizabilityProb_rangeVector hdv hε hx h12]

/-! ### 5. Universal High-Intensity Error-Free Localization Limits (`lam → ∞`) -/

/-- As `lam → ∞`, count-based localizability converges to `1` whenever `0 < dv` and
`2 * dv ≤ ‖x‖` (Sections I, III, VII). -/
theorem tendsto_localizabilityProb_count_atTop {dv : ℝ} (hdv : 0 < dv) {x : PlanarPoint}
    (hx : 2 * dv ≤ ‖x‖) :
    Tendsto (fun lam : ℝ≥0 ↦ localizabilityProb lam dv x Finset.card (· = ·)) atTop (𝓝 1) :=
  (tendsto_localizabilityProb_rangeVector_atTop hdv hdv.le hx).congr fun lam ↦
    localizabilityProb_rangeVector_eq_count_of_le lam hdv le_rfl hx

/-- As `lam → ∞`, count-based non-localizability converges to `0` whenever `0 < dv` and
`2 * dv ≤ ‖x‖`. -/
theorem tendsto_nonLocalizabilityProb_count_atTop {dv : ℝ} (hdv : 0 < dv) {x : PlanarPoint}
    (hx : 2 * dv ≤ ‖x‖) :
    Tendsto (fun lam : ℝ≥0 ↦ nonLocalizabilityProb lam dv x Finset.card (· = ·)) atTop (𝓝 0) := by
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_localizabilityProb_count_atTop hdv hx)
  rw [sub_self] at hsub
  refine hsub.congr fun lam ↦ ?_
  have h1 := localizabilityProb_eq_one_sub_nonLocalizabilityProb lam dv x Finset.card (· = ·)
    (meas_count_diag dv x)
  linarith

/-- As `lam → ∞`, range-set non-localizability converges to `0` for every noise tolerance `ε : ℝ`
whenever `0 < dv` and `2 * dv ≤ ‖x‖` (Section VII, line 1007). -/
theorem tendsto_nonLocalizabilityProb_rangeSet_atTop {dv : ℝ} (hdv : 0 < dv) (ε : ℝ)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) :
    Tendsto (fun lam : ℝ≥0 ↦ nonLocalizabilityProb lam dv x id (rangeSetOverlap ε))
      atTop (𝓝 0) := by
  refine squeeze_zero (fun lam ↦ ?_) (fun lam ↦ ?_)
    (tendsto_nonLocalizabilityProb_count_atTop hdv hx)
  · rw [nonLocalizabilityProb_def]
    exact measureReal_nonneg
  · rw [nonLocalizabilityProb_def, nonLocalizabilityProb_def]
    exact measureReal_mono fun _ h ↦ rangeSetOverlap_imp_card_eq h

/-- As `lam → ∞`, range-set localizability converges to `1` for every noise tolerance `ε : ℝ`
whenever `0 < dv` and `2 * dv ≤ ‖x‖`. -/
theorem tendsto_localizabilityProb_rangeSet_atTop {dv : ℝ} (hdv : 0 < dv) (ε : ℝ)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) :
    Tendsto (fun lam : ℝ≥0 ↦ localizabilityProb lam dv x id (rangeSetOverlap ε))
      atTop (𝓝 1) := by
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_nonLocalizabilityProb_rangeSet_atTop hdv ε hx)
  rw [sub_zero] at hsub
  exact hsub.congr fun lam ↦
    (localizabilityProb_eq_one_sub_nonLocalizabilityProb lam dv x id (rangeSetOverlap ε)
      (meas_rangeSet_diag dv ε x)).symm

/-- As `lam → ∞`, relative-location non-localizability converges to `0` for every noise tolerance
`ε : ℝ` whenever `0 < dv` and `2 * dv ≤ ‖x‖` (Section VII, line 1007). -/
theorem tendsto_nonLocalizabilityProb_relLoc_atTop {dv : ℝ} (hdv : 0 < dv) (ε : ℝ)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) :
    Tendsto (fun lam : ℝ≥0 ↦ nonLocalizabilityProb lam dv x id (relLocOverlap ε))
      atTop (𝓝 0) := by
  refine squeeze_zero (fun lam ↦ ?_) (fun lam ↦ ?_)
    (tendsto_nonLocalizabilityProb_count_atTop hdv hx)
  · rw [nonLocalizabilityProb_def]
    exact measureReal_nonneg
  · rw [nonLocalizabilityProb_def, nonLocalizabilityProb_def]
    exact measureReal_mono fun _ h ↦ relLocOverlap_imp_card_eq h

/-- As `lam → ∞`, relative-location localizability converges to `1` for every noise tolerance
`ε : ℝ` whenever `0 < dv` and `2 * dv ≤ ‖x‖`. -/
theorem tendsto_localizabilityProb_relLoc_atTop {dv : ℝ} (hdv : 0 < dv) (ε : ℝ)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) :
    Tendsto (fun lam : ℝ≥0 ↦ localizabilityProb lam dv x id (relLocOverlap ε))
      atTop (𝓝 1) := by
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_nonLocalizabilityProb_relLoc_atTop hdv ε hx)
  rw [sub_zero] at hsub
  exact hsub.congr fun lam ↦
    (localizabilityProb_eq_one_sub_nonLocalizabilityProb lam dv x id (relLocOverlap ε)
      (meas_relLoc_diag dv ε x)).symm

/-! ### 6. Multi-Candidate Map Uniqueness (`p ≃ P_{\rm Loc}^{n-1}`) and Worked Example -/

private noncomputable def shiftWindow (dv : ℝ) (x : PlanarPoint) (ω : Cfg) : Cfg :=
  (ω.window (Metric.ball x dv)).shift x

private lemma measurable_shiftWindow (dv : ℝ) (x : PlanarPoint) : Measurable (shiftWindow dv x) :=
  (PointConfig.measurable_shift x).comp (measurable_window_of_measurableSet measurableSet_ball)

private lemma landmarkPattern_shiftWindow (dv : ℝ) (x : PlanarPoint) (ω : Cfg) :
    pat0 dv (shiftWindow dv x ω) = landmarkPattern dv x ω := by
  rw [shiftWindow, pat0, landmarkPattern_zero_shift, landmarkPattern_window_ball]

private lemma hasLaw_shiftWindow (lam : ℝ≥0) (dv : ℝ) (x : PlanarPoint) :
    HasLaw (shiftWindow dv x) ((landmarkPPP lam).map (PointConfig.window (Metric.ball 0 dv)))
      (landmarkPPP lam) :=
  ⟨(measurable_shiftWindow dv x).aemeasurable, map_shift_window_ball_landmarkPPP lam dv x⟩

private lemma iIndepFun_shiftWindow {k : ℕ} (lam : ℝ≥0) (dv : ℝ) (d : Fin k → PlanarPoint)
    (hd : Pairwise fun i j ↦ 2 * dv ≤ ‖d i - d j‖) :
    iIndepFun (fun i ω ↦ shiftWindow dv (d i) ω) (landmarkPPP lam) := by
  have hpair : Pairwise (Disjoint on fun i : Fin k ↦ Metric.ball (d i) dv) := fun i j hij ↦
    Metric.ball_disjoint_ball (by
      rw [dist_eq_norm]
      linarith [hd hij])
  rw [landmarkPPP_def]
  exact (iIndepFun_window_poissonConfigMeasure lam (volume : Measure PlanarPoint)
    (fun _ ↦ measurableSet_ball) hpair).comp (fun i ↦ PointConfig.shift (d i))
    fun i ↦ PointConfig.measurable_shift (d i)

private lemma map_pi_shiftWindow {k : ℕ} (lam : ℝ≥0) (dv : ℝ) (d : Fin k → PlanarPoint)
    (hd : Pairwise fun i j ↦ 2 * dv ≤ ‖d i - d j‖) :
    (landmarkPPP lam).map (fun ω (i : Fin k) ↦ shiftWindow dv (d i) ω) =
      Measure.pi fun _ : Fin k ↦ (landmarkPPP lam).map (PointConfig.window (Metric.ball 0 dv)) := by
  have hm_win : Measurable (PointConfig.window (Metric.ball (0 : PlanarPoint) dv)) :=
    measurable_window_of_measurableSet measurableSet_ball
  have := (Measure.isProbabilityMeasure_map_iff hm_win.aemeasurable
    (μ := landmarkPPP lam)).mpr inferInstance
  exact ((iIndepFun_shiftWindow lam dv d hd).hasLaw_pi fun i ↦
    hasLaw_shiftWindow lam dv (d i)).map_eq

/-- Exact conditional multi-candidate uniqueness probability (Section VII, line 1009–1011):
when the measurement `f₀` at the origin is fixed and `m` candidate locations `c : Fin m → ℝ²`
have pairwise disjoint visibility disks (`∀ i j, i ≠ j → 2 * dv ≤ ‖c i - c j‖`), the joint
probability that none of the `m` candidates match `f₀` equals `condLocalizabilityProb ^ m`. -/
theorem prob_unique_fixed_signature {α : Type*} {m : ℕ} (lam : ℝ≥0) (dv : ℝ)
    (c : Fin m → PlanarPoint) (hc : Pairwise fun i j ↦ 2 * dv ≤ ‖c i - c j‖)
    (meas : Finset PlanarPoint → α) (overlap : α → α → Prop) (f₀ : α)
    (hm : MeasurableSet
      {ω : PointConfig PlanarPoint | overlap (meas (landmarkPattern dv 0 ω)) f₀}) :
    (landmarkPPP lam).real {ω | ∀ i : Fin m, ¬ overlap (meas (landmarkPattern dv (c i) ω)) f₀} =
      condLocalizabilityProb lam dv meas overlap f₀ ^ m := by
  let μW := (landmarkPPP lam).map (PointConfig.window (Metric.ball (0 : PlanarPoint) dv))
  have hm_win : Measurable (PointConfig.window (Metric.ball (0 : PlanarPoint) dv)) :=
    measurable_window_of_measurableSet measurableSet_ball
  have := (Measure.isProbabilityMeasure_map_iff hm_win.aemeasurable
    (μ := landmarkPPP lam)).mpr inferInstance
  let T : Set Cfg := {ξ | ¬ overlap (meas (pat0 dv ξ)) f₀}
  have hTm : MeasurableSet T := hm.compl
  have hμW_T : μW.real T = condLocalizabilityProb lam dv meas overlap f₀ := by
    have hpre : PointConfig.window (Metric.ball (0 : PlanarPoint) dv) ⁻¹' T = T := by
      ext ω
      simp [T, pat0, landmarkPattern_window_ball]
    rw [measureReal_def, Measure.map_apply hm_win hTm, hpre, ← measureReal_def,
      condLocalizabilityProb_def]
  let box : Set (Fin m → Cfg) := Set.univ.pi fun _ ↦ T
  have hbox_m : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ hTm
  have hpre_ev : (fun ω (i : Fin m) ↦ shiftWindow dv (c i) ω) ⁻¹' box =
      {ω | ∀ i : Fin m, ¬ overlap (meas (landmarkPattern dv (c i) ω)) f₀} := by
    ext ω
    simp [box, T, landmarkPattern_shiftWindow]
  have hm_map : Measurable fun ω (i : Fin m) ↦ shiftWindow dv (c i) ω :=
    measurable_pi_iff.mpr fun i ↦ measurable_shiftWindow dv (c i)
  rw [← hpre_ev, measureReal_def, ← Measure.map_apply hm_map hbox_m,
    map_pi_shiftWindow lam dv c hc, Measure.pi_pi, Finset.prod_const, Finset.card_fin,
    ENNReal.toReal_pow, ← measureReal_def, hμW_T]

/-- Marginal multi-candidate uniqueness lower bound (`P_Loc^m ≤ P_map_unique`, Section VII
line 1010): when the target at `0` and `m` candidate locations `c : Fin m → ℝ²` have pairwise
disjoint visibility disks (`∀ i, 2 * dv ≤ ‖c i‖` and `∀ i j, i ≠ j → 2 * dv ≤ ‖c i - c j‖`), the
probability that the target's measurement at `0` overlaps none of the `m` candidates is at least
`localizabilityProb lam dv x meas overlap ^ m` (by Jensen's inequality for `t ↦ t ^ m`). -/
theorem localizabilityProb_pow_le_prob_unique_candidates {α : Type*} {m : ℕ} (lam : ℝ≥0) (dv : ℝ)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) (c : Fin m → PlanarPoint)
    (hc0 : ∀ i : Fin m, 2 * dv ≤ ‖c i‖) (hc : Pairwise fun i j ↦ 2 * dv ≤ ‖c i - c j‖)
    (meas : Finset PlanarPoint → α) (overlap : α → α → Prop)
    (hm : MeasurableSet {p : PointConfig PlanarPoint × PointConfig PlanarPoint |
      overlap (meas (landmarkPattern dv 0 p.1)) (meas (landmarkPattern dv 0 p.2))}) :
    localizabilityProb lam dv x meas overlap ^ m ≤
      (landmarkPPP lam).real {ω | ∀ i : Fin m,
        ¬ overlap (meas (landmarkPattern dv 0 ω)) (meas (landmarkPattern dv (c i) ω))} := by
  let μW := (landmarkPPP lam).map (PointConfig.window (Metric.ball (0 : PlanarPoint) dv))
  have hm_win : Measurable (PointConfig.window (Metric.ball (0 : PlanarPoint) dv)) :=
    measurable_window_of_measurableSet measurableSet_ball
  have := (Measure.isProbabilityMeasure_map_iff hm_win.aemeasurable
    (μ := landmarkPPP lam)).mpr inferInstance
  let d : Fin (m + 1) → PlanarPoint := Fin.cons 0 c
  have hd : Pairwise fun i j ↦ 2 * dv ≤ ‖d i - d j‖ := by
    intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j' => simpa [d, norm_neg] using hc0 j'
    | succ i' =>
      induction j using Fin.cases with
      | zero => simpa [d] using hc0 i'
      | succ j' => exact hc fun heq ↦ hij (congrArg Fin.succ heq)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Cfg) 0
  let Φ : Cfg → Cfg × (Fin m → Cfg) := fun ω ↦ e (fun k ↦ shiftWindow dv (d k) ω)
  have hmΦ : Measurable Φ := e.measurable.comp
    (measurable_pi_iff.mpr fun k ↦ measurable_shiftWindow dv (d k))
  have hlaw_Φ : (landmarkPPP lam).map Φ = μW.prod (Measure.pi fun _ : Fin m ↦ μW) := by
    have hcomp : Φ = e ∘ (fun ω (k : Fin (m + 1)) ↦ shiftWindow dv (d k) ω) := rfl
    rw [hcomp, ← Measure.map_map e.measurable
        (measurable_pi_iff.mpr fun k ↦ measurable_shiftWindow dv (d k)),
      map_pi_shiftWindow lam dv d hd]
    exact (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μW) 0).map_eq
  let Q : Set (Cfg × (Fin m → Cfg)) :=
    {q | ∀ i : Fin m, ¬ overlap (meas (pat0 dv q.1)) (meas (pat0 dv (q.2 i)))}
  have hm_Q : MeasurableSet Q := by
    have hset : Q = ⋂ i : Fin m,
        ((Prod.map id (fun η : Fin m → Cfg ↦ η i)) ⁻¹'
          {p : Cfg × Cfg | overlap (meas (pat0 dv p.1)) (meas (pat0 dv p.2))})ᶜ := by
      ext ⟨ξ₀, η⟩
      simp [Q]
    rw [hset]
    exact MeasurableSet.iInter fun i ↦
      (hm.preimage (measurable_id.prodMap (measurable_pi_apply i))).compl
  have hpre_Q : Φ ⁻¹' Q =
      {ω | ∀ i : Fin m,
        ¬ overlap (meas (landmarkPattern dv 0 ω)) (meas (landmarkPattern dv (c i) ω))} := by
    ext ω
    dsimp only [Φ, Q, e, d]
    simp [Fin.tail, landmarkPattern_shiftWindow]
  let P0 : Set (Cfg × Cfg) := {p | overlap (meas (pat0 dv p.1)) (meas (pat0 dv p.2))}
  let pCond (ξ₀ : Cfg) : ℝ := μW.real {ξ₁ | ¬ overlap (meas (pat0 dv ξ₀)) (meas (pat0 dv ξ₁))}
  have hsec_meas : Measurable fun ξ₀ : Cfg ↦ μW {ξ₁ | ¬ overlap (meas (pat0 dv ξ₀))
      (meas (pat0 dv ξ₁))} := by
    have h := Measurable.lintegral_prod_right' (ν := μW) (measurable_one.indicator hm.compl)
    convert h using 1
    ext ξ₀
    exact (lintegral_indicator_one (measurable_prodMk_left hm.compl)).symm
  have hpCond_meas : Measurable pCond := hsec_meas.ennreal_toReal
  have hpCond_mem (ξ₀ : Cfg) : pCond ξ₀ ∈ Set.Ici (0 : ℝ) := measureReal_nonneg
  have hpCond_int : Integrable pCond μW :=
    Integrable.of_bound hpCond_meas.aestronglyMeasurable 1 (Eventually.of_forall fun ξ₀ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  have hpCond_pow_int : Integrable (fun ξ₀ ↦ pCond ξ₀ ^ m) μW :=
    Integrable.of_bound (hpCond_meas.pow_const m).aestronglyMeasurable 1
      (Eventually.of_forall fun ξ₀ ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg measureReal_nonneg m)]
        exact pow_le_one₀ measureReal_nonneg measureReal_le_one)
  have hjensen : (∫ ξ₀, pCond ξ₀ ∂μW) ^ m ≤ ∫ ξ₀, pCond ξ₀ ^ m ∂μW :=
    (convexOn_pow m).map_integral_le (continuous_pow m).continuousOn isClosed_Ici
      (Eventually.of_forall hpCond_mem) hpCond_int hpCond_pow_int
  have h_rhs : (landmarkPPP lam).real {ω | ∀ i : Fin m,
      ¬ overlap (meas (landmarkPattern dv 0 ω)) (meas (landmarkPattern dv (c i) ω))} =
      ∫ ξ₀, pCond ξ₀ ^ m ∂μW := by
    rw [← hpre_Q, measureReal_def, ← Measure.map_apply hmΦ hm_Q, hlaw_Φ,
      Measure.prod_apply hm_Q]
    have hfib : (fun ξ₀ : Cfg ↦ (Measure.pi fun _ : Fin m ↦ μW) (Prod.mk ξ₀ ⁻¹' Q)) =
        fun ξ₀ ↦ ENNReal.ofReal (pCond ξ₀ ^ m) := by
      ext ξ₀
      have hfib_eq : Prod.mk ξ₀ ⁻¹' Q =
          Set.univ.pi fun _ : Fin m ↦
            {ξ₁ | ¬ overlap (meas (pat0 dv ξ₀)) (meas (pat0 dv ξ₁))} := by
        ext η
        simp [Q]
      rw [hfib_eq, Measure.pi_pi, Finset.prod_const, Finset.card_fin,
        ENNReal.ofReal_pow measureReal_nonneg, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top μW _)]
    rw [hfib, ← ofReal_integral_eq_lintegral_ofReal hpCond_pow_int
        (Eventually.of_forall fun ξ₀ ↦ pow_nonneg measureReal_nonneg m),
      ENNReal.toReal_ofReal (integral_nonneg fun ξ₀ ↦ pow_nonneg measureReal_nonneg m)]
  have h_lhs : localizabilityProb lam dv x meas overlap = ∫ ξ₀, pCond ξ₀ ∂μW := by
    have hm_x : MeasurableSet {p : Cfg × Cfg |
        overlap (meas (landmarkPattern dv 0 p.1)) (meas (landmarkPattern dv x p.2))} := by
      have hpre : Prod.map id (PointConfig.shift x) ⁻¹' P0 =
          {p | overlap (meas (landmarkPattern dv 0 p.1)) (meas (landmarkPattern dv x p.2))} := by
        ext ⟨ω₁, ω₂⟩
        simp [P0, pat0, landmarkPattern_zero_shift]
      rw [← hpre]
      exact hm.preimage (measurable_id.prodMap (PointConfig.measurable_shift x))
    rw [localizabilityProb_eq_localizabilityProbIndep lam hx meas overlap hm_x,
      localizabilityProbIndep_eq_one_sub lam dv x meas overlap hm_x,
      nonLocalizabilityProbIndep_eq_origin lam dv x meas overlap hm]
    have hcompl_eq :
        ((landmarkPPP lam).prod (landmarkPPP lam)).real P0ᶜ =
          1 - ((landmarkPPP lam).prod (landmarkPPP lam)).real P0 := by
      rw [measureReal_def, measureReal_def, prob_compl_eq_one_sub hm,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    have hfib_1 : ∀ ω₀ : Cfg, (landmarkPPP lam) (Prod.mk ω₀ ⁻¹' P0ᶜ) =
        ENNReal.ofReal (pCond (ω₀.window (Metric.ball 0 dv))) := fun ω₀ ↦ by
      have h1 : (landmarkPPP lam) (Prod.mk ω₀ ⁻¹' P0ᶜ) =
          μW (Prod.mk (ω₀.window (Metric.ball 0 dv)) ⁻¹' P0ᶜ) := by
        have hpre : PointConfig.window (Metric.ball (0 : PlanarPoint) dv) ⁻¹'
            (Prod.mk (ω₀.window (Metric.ball 0 dv)) ⁻¹' P0ᶜ) = Prod.mk ω₀ ⁻¹' P0ᶜ := by
          ext ω₁
          simp [P0, pat0, landmarkPattern_window_ball]
        rw [Measure.map_apply hm_win (measurable_prodMk_left (hm.compl : MeasurableSet P0ᶜ)), hpre]
      rw [h1]
      dsimp only [pCond]
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μW _)]
      rfl
    have hint_win : Integrable (fun ω₀ : Cfg ↦ pCond (ω₀.window (Metric.ball 0 dv)))
        (landmarkPPP lam) :=
      hpCond_int.comp_measurable hm_win
    have hprod_compl : 1 - ((landmarkPPP lam).prod (landmarkPPP lam)).real P0 =
        ((landmarkPPP lam).prod (landmarkPPP lam)).real P0ᶜ := hcompl_eq.symm
    rw [hprod_compl, measureReal_def, Measure.prod_apply (hm.compl : MeasurableSet P0ᶜ),
      lintegral_congr hfib_1]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_win
        (Eventually.of_forall fun _ ↦ measureReal_nonneg),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg),
      ← integral_map hm_win.aemeasurable hpCond_int.aestronglyMeasurable]
  rw [h_lhs, h_rhs]
  exact hjensen

/-- Canonical `n`-candidate map uniqueness inequality (`p ≃ P_Loc^{n-1}`, Section VII line 1010)
with `m = n - 1` candidate locations `c : Fin (n - 1) → ℝ²`. -/
theorem localizabilityProb_pow_sub_one_le_prob_unique {α : Type*} (n : ℕ) (lam : ℝ≥0) (dv : ℝ)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) (c : Fin (n - 1) → PlanarPoint)
    (hc0 : ∀ i : Fin (n - 1), 2 * dv ≤ ‖c i‖)
    (hc : Pairwise fun i j ↦ 2 * dv ≤ ‖c i - c j‖)
    (meas : Finset PlanarPoint → α) (overlap : α → α → Prop)
    (hm : MeasurableSet {p : PointConfig PlanarPoint × PointConfig PlanarPoint |
      overlap (meas (landmarkPattern dv 0 p.1)) (meas (landmarkPattern dv 0 p.2))}) :
    localizabilityProb lam dv x meas overlap ^ (n - 1) ≤
      (landmarkPPP lam).real {ω | ∀ i : Fin (n - 1),
        ¬ overlap (meas (landmarkPattern dv 0 ω)) (meas (landmarkPattern dv (c i) ω))} :=
  localizabilityProb_pow_le_prob_unique_candidates lam dv hx c hc0 hc meas overlap hm

/-- Concrete `n`-candidate uniqueness inequality for range vectors (Case 1). -/
theorem localizabilityProb_rangeVector_pow_sub_one_le_prob_unique (n : ℕ) (lam : ℝ≥0) (dv ε : ℝ)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) (c : Fin (n - 1) → PlanarPoint)
    (hc0 : ∀ i : Fin (n - 1), 2 * dv ≤ ‖c i‖)
    (hc : Pairwise fun i j ↦ 2 * dv ≤ ‖c i - c j‖) :
    localizabilityProb lam dv x rangeVector (rangeVectorOverlap ε) ^ (n - 1) ≤
      (landmarkPPP lam).real {ω | ∀ i : Fin (n - 1),
        ¬ rangeVectorOverlap ε (rangeVector (landmarkPattern dv 0 ω))
          (rangeVector (landmarkPattern dv (c i) ω))} :=
  localizabilityProb_pow_sub_one_le_prob_unique n lam dv hx c hc0 hc rangeVector
    (rangeVectorOverlap ε)
    ((measurableSet_rangeVectorOverlap ε).preimage
      (((measurable_rangeVector_landmarkPattern dv 0).comp measurable_fst).prodMk
        ((measurable_rangeVector_landmarkPattern dv 0).comp measurable_snd)))

/-- Concrete `n`-candidate uniqueness inequality for sets of relative locations (Case 2). -/
theorem localizabilityProb_relLoc_pow_sub_one_le_prob_unique (n : ℕ) (lam : ℝ≥0) (dv ε : ℝ)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) (c : Fin (n - 1) → PlanarPoint)
    (hc0 : ∀ i : Fin (n - 1), 2 * dv ≤ ‖c i‖)
    (hc : Pairwise fun i j ↦ 2 * dv ≤ ‖c i - c j‖) :
    localizabilityProb lam dv x id (relLocOverlap ε) ^ (n - 1) ≤
      (landmarkPPP lam).real {ω | ∀ i : Fin (n - 1),
        ¬ relLocOverlap ε (landmarkPattern dv 0 ω) (landmarkPattern dv (c i) ω)} :=
  localizabilityProb_pow_sub_one_le_prob_unique n lam dv hx c hc0 hc id (relLocOverlap ε)
    (measurableSet_relLocOverlap_prod dv ε 0)

/-- Concrete `n`-candidate uniqueness inequality for sets of ranges (Case 3). -/
theorem localizabilityProb_rangeSet_pow_sub_one_le_prob_unique (n : ℕ) (lam : ℝ≥0) (dv ε : ℝ)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) (c : Fin (n - 1) → PlanarPoint)
    (hc0 : ∀ i : Fin (n - 1), 2 * dv ≤ ‖c i‖)
    (hc : Pairwise fun i j ↦ 2 * dv ≤ ‖c i - c j‖) :
    localizabilityProb lam dv x id (rangeSetOverlap ε) ^ (n - 1) ≤
      (landmarkPPP lam).real {ω | ∀ i : Fin (n - 1),
        ¬ rangeSetOverlap ε (landmarkPattern dv 0 ω) (landmarkPattern dv (c i) ω)} :=
  localizabilityProb_pow_sub_one_le_prob_unique n lam dv hx c hc0 hc id (rangeSetOverlap ε)
    (meas_rangeSet_prod dv ε)

/-- Section VII numerical worked example arithmetic (lines 1010–1011): for `n = 100` candidate
locations and `P_Loc = 0.999`, `(0.999)^{100 - 1} ∈ (0.9056, 0.9057)` (`≈ 0.905`). -/
theorem map_uniqueness_pow_n100_bounds :
    (9056 / 10000 : ℝ) < (999 / 1000 : ℝ) ^ (100 - 1) ∧
      (999 / 1000 : ℝ) ^ (100 - 1) < (9057 / 10000 : ℝ) := by
  norm_num

/-- Section VII worked example (`n = 100`, `P_Loc ≥ 0.999`, lines 1010–1011): in a landmark map
with `100` pairwise `2 * dv`-separated candidate locations (the target at `0` plus `99` candidate
locations `c : Fin (100 - 1) → ℝ²`), whenever pairwise localizability satisfies
`999 / 1000 ≤ localizabilityProb lam dv x meas overlap`, the probability that the target's
measurement uniquely distinguishes `0` from all `99` other candidates exceeds `0.905`. -/
theorem map_uniqueness_example_n100 {α : Type*} (lam : ℝ≥0) (dv : ℝ)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) (c : Fin (100 - 1) → PlanarPoint)
    (hc0 : ∀ i : Fin (100 - 1), 2 * dv ≤ ‖c i‖)
    (hc : Pairwise fun i j ↦ 2 * dv ≤ ‖c i - c j‖)
    (meas : Finset PlanarPoint → α) (overlap : α → α → Prop)
    (hm : MeasurableSet {p : PointConfig PlanarPoint × PointConfig PlanarPoint |
      overlap (meas (landmarkPattern dv 0 p.1)) (meas (landmarkPattern dv 0 p.2))})
    (hploc : (999 / 1000 : ℝ) ≤ localizabilityProb lam dv x meas overlap) :
    (905 / 1000 : ℝ) <
      (landmarkPPP lam).real {ω | ∀ i : Fin (100 - 1),
        ¬ overlap (meas (landmarkPattern dv 0 ω)) (meas (landmarkPattern dv (c i) ω))} := by
  have hpow : (999 / 1000 : ℝ) ^ (100 - 1) ≤
      localizabilityProb lam dv x meas overlap ^ (100 - 1) :=
    pow_le_pow_left₀ (by norm_num) hploc (100 - 1)
  have huniq := localizabilityProb_pow_sub_one_le_prob_unique 100 lam dv hx c hc0 hc meas overlap hm
  have hnum := map_uniqueness_pow_n100_bounds.1
  exact (by norm_num : (905 / 1000 : ℝ) < 9056 / 10000).trans (hnum.trans_le (hpow.trans huniq))

end Papers.arxiv_2409_09525
