module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nacira Agram, Bernt Øksendal, Frank Proske,
   Olena Tymoshenko, "A Kalman filter for linear systems driven by time-space Brownian sheet",
   arXiv:2407.06386, https://arxiv.org/abs/2407.06386. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06386.GaussianClosure
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Parameter Wiener Integrals Against a Brownian Sheet

This module constructs the canonical `L²` two-parameter Wiener integral against a Brownian sheet
`B : ℝ≥0 × ℝ≥0 → Ω → ℝ` for `arXiv:2407.06386`:

1. **Planar increments and rectangle density (`section PlanarIncrements`)**: two-parameter planar
   increments `sheetRectInc` on `(a, b] × (c, d]` match the `L²(posQuadMeasure)` inner products of
   rectangle indicators `rectIndicatorLp`, whose span is dense in `Lp ℝ 2 posQuadMeasure` and
   locally dense on every coordinate rectangle `sheetRect z = (0, z.1] × (0, z.2]`.
2. **Canonical two-parameter Wiener integral (`section SheetWienerIntegral`)**: the linear isometry
   `sheetWienerLI : Lp ℝ 2 posQuadMeasure →ₗᵢ[ℝ] Lp ℝ 2 P`, the localized integral
   `sheetWienerInt hB z f`, its isometry, linearity, continuity in `z`, mean-zero Gaussianity, and
   membership in `closedLinearSpanOfLp hB.toL2`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2407_06386

/-! ### 1. Planar increments and rectangle indicator density -/

section PlanarIncrements

/-- Lebesgue measure restricted to the strict positive quadrant `(0, ∞) × (0, ∞)`. -/
def posQuadMeasure : Measure (ℝ × ℝ) :=
  (volume : Measure (ℝ × ℝ)).restrict (Ioi 0 ×ˢ Ioi 0)

/-- Definitional unfolding of `posQuadMeasure`. -/
theorem posQuadMeasure_def :
    posQuadMeasure = (volume : Measure (ℝ × ℝ)).restrict (Ioi 0 ×ˢ Ioi 0) := by rfl

theorem measurableSet_posQuad : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
  measurableSet_Ioi.prod measurableSet_Ioi

theorem posQuadMeasure_apply_of_subset {s : Set (ℝ × ℝ)} (hs : s ⊆ Ioi 0 ×ˢ Ioi 0) :
    posQuadMeasure s = volume s := by
  rw [posQuadMeasure_def, Measure.restrict_apply' measurableSet_posQuad, inter_eq_left.mpr hs]

theorem posQuadMeasure_restrict_of_subset {s : Set (ℝ × ℝ)} (hs : s ⊆ Ioi 0 ×ˢ Ioi 0) :
    posQuadMeasure.restrict s = volume.restrict s := by
  rw [posQuadMeasure_def, Measure.restrict_restrict' measurableSet_posQuad, inter_eq_left.mpr hs]

/-- Coordinate rectangle `(0, t] × (0, x]` associated with `z = (t, x) : ℝ≥0 × ℝ≥0`. -/
def sheetRect (z : ℝ≥0 × ℝ≥0) : Set (ℝ × ℝ) :=
  Ioc 0 (z.1 : ℝ) ×ˢ Ioc 0 (z.2 : ℝ)

/-- Definitional unfolding of `sheetRect`. -/
theorem sheetRect_def (z : ℝ≥0 × ℝ≥0) :
    sheetRect z = Ioc 0 (z.1 : ℝ) ×ˢ Ioc 0 (z.2 : ℝ) := by rfl

@[simp]
theorem mem_sheetRect (z : ℝ≥0 × ℝ≥0) (p : ℝ × ℝ) :
    p ∈ sheetRect z ↔ p.1 ∈ Ioc 0 (z.1 : ℝ) ∧ p.2 ∈ Ioc 0 (z.2 : ℝ) := by
  rw [sheetRect_def]; rfl

theorem measurableSet_sheetRect (z : ℝ≥0 × ℝ≥0) : MeasurableSet (sheetRect z) := by
  rw [sheetRect_def]; exact measurableSet_Ioc.prod measurableSet_Ioc

theorem sheetRect_subset_posQuad (z : ℝ≥0 × ℝ≥0) : sheetRect z ⊆ Ioi 0 ×ˢ Ioi 0 := by
  intro p hp
  rw [mem_sheetRect] at hp
  exact ⟨hp.1.1, hp.2.1⟩

theorem sheetRect_mono {z₁ z₂ : ℝ≥0 × ℝ≥0} (hz : z₁ ≤ z₂) :
    sheetRect z₁ ⊆ sheetRect z₂ := by
  intro p hp
  rw [mem_sheetRect] at hp ⊢
  exact ⟨⟨hp.1.1, hp.1.2.trans (NNReal.coe_le_coe.mpr hz.1)⟩,
    ⟨hp.2.1, hp.2.2.trans (NNReal.coe_le_coe.mpr hz.2)⟩⟩

theorem volume_sheetRect (z : ℝ≥0 × ℝ≥0) :
    volume (sheetRect z) = ENNReal.ofReal ((z.1 : ℝ) * (z.2 : ℝ)) := by
  rw [sheetRect_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
    sub_zero, sub_zero, ENNReal.ofReal_mul (NNReal.coe_nonneg z.1)]

theorem posQuadMeasure_sheetRect_ne_top (z : ℝ≥0 × ℝ≥0) :
    posQuadMeasure (sheetRect z) ≠ ∞ := by
  rw [posQuadMeasure_apply_of_subset (sheetRect_subset_posQuad z), volume_sheetRect]
  exact ENNReal.ofReal_ne_top

/-- Parameterization of planar rectangles `(a, b] × (c, d]` in `ℝ≥0 × ℝ≥0`. -/
abbrev RectParam : Type :=
  { r : ℝ≥0 × ℝ≥0 × ℝ≥0 × ℝ≥0 // r.1 ≤ r.2.1 ∧ r.2.2.1 ≤ r.2.2.2 }

/-- Planar rectangle `(a, b] × (c, d]` associated with `r : RectParam`. -/
def rectSet (r : RectParam) : Set (ℝ × ℝ) :=
  Ioc (r.1.1 : ℝ) (r.1.2.1 : ℝ) ×ˢ Ioc (r.1.2.2.1 : ℝ) (r.1.2.2.2 : ℝ)

/-- Definitional unfolding of `rectSet`. -/
theorem rectSet_def (r : RectParam) :
    rectSet r = Ioc (r.1.1 : ℝ) (r.1.2.1 : ℝ) ×ˢ Ioc (r.1.2.2.1 : ℝ) (r.1.2.2.2 : ℝ) := by rfl

@[simp]
theorem mem_rectSet (r : RectParam) (p : ℝ × ℝ) :
    p ∈ rectSet r ↔ p.1 ∈ Ioc (r.1.1 : ℝ) (r.1.2.1 : ℝ) ∧
      p.2 ∈ Ioc (r.1.2.2.1 : ℝ) (r.1.2.2.2 : ℝ) := by
  rw [rectSet_def]; rfl

theorem measurableSet_rectSet (r : RectParam) : MeasurableSet (rectSet r) := by
  rw [rectSet_def]; exact measurableSet_Ioc.prod measurableSet_Ioc

theorem rectSet_subset_posQuad (r : RectParam) : rectSet r ⊆ Ioi 0 ×ˢ Ioi 0 := by
  intro p hp
  rw [mem_rectSet] at hp
  exact ⟨lt_of_le_of_lt r.1.1.2 hp.1.1, lt_of_le_of_lt r.1.2.2.1.2 hp.2.1⟩

theorem volume_rectSet (r : RectParam) :
    volume (rectSet r) = ENNReal.ofReal
      (((r.1.2.1 : ℝ) - r.1.1) * ((r.1.2.2.2 : ℝ) - r.1.2.2.1)) := by
  rw [rectSet_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
    ENNReal.ofReal_mul (sub_nonneg.mpr (NNReal.coe_le_coe.mpr r.2.1))]

theorem posQuadMeasure_rectSet_ne_top (r : RectParam) :
    posQuadMeasure (rectSet r) ≠ ∞ := by
  rw [posQuadMeasure_apply_of_subset (rectSet_subset_posQuad r), volume_rectSet]
  exact ENNReal.ofReal_ne_top

/-- Planar increment `B(b, d) - B(a, d) - B(b, c) + B(a, c)` of `B` over `(a, b] × (c, d]`. -/
def sheetRectInc {Ω : Type*} (B : ℝ≥0 × ℝ≥0 → Ω → ℝ) (a b c d : ℝ≥0) (ω : Ω) : ℝ :=
  B (b, d) ω - B (a, d) ω - B (b, c) ω + B (a, c) ω

/-- Definitional unfolding of `sheetRectInc`. -/
theorem sheetRectInc_def {Ω : Type*} (B : ℝ≥0 × ℝ≥0 → Ω → ℝ) (a b c d : ℝ≥0) :
    sheetRectInc B a b c d = fun ω ↦ B (b, d) ω - B (a, d) ω - B (b, c) ω + B (a, c) ω := by rfl

@[simp]
theorem sheetRectInc_apply {Ω : Type*} (B : ℝ≥0 × ℝ≥0 → Ω → ℝ) (a b c d : ℝ≥0) (ω : Ω) :
    sheetRectInc B a b c d ω = B (b, d) ω - B (a, d) ω - B (b, c) ω + B (a, c) ω := by rfl

/-- `L²(P)` element representing the planar increment of `B` over `r : RectParam`. -/
def sheetRectIncLp {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 × ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsTwoParamBrownianSheet B P) (r : RectParam) : Lp ℝ 2 P :=
  hB.toL2 (r.1.2.1, r.1.2.2.2) - hB.toL2 (r.1.1, r.1.2.2.2) -
    hB.toL2 (r.1.2.1, r.1.2.2.1) + hB.toL2 (r.1.1, r.1.2.2.1)

/-- Definitional unfolding of `sheetRectIncLp`. -/
theorem sheetRectIncLp_def {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsTwoParamBrownianSheet B P) (r : RectParam) :
    sheetRectIncLp hB r =
      hB.toL2 (r.1.2.1, r.1.2.2.2) - hB.toL2 (r.1.1, r.1.2.2.2) -
        hB.toL2 (r.1.2.1, r.1.2.2.1) + hB.toL2 (r.1.1, r.1.2.2.1) := by rfl

theorem coeFn_sheetRectIncLp {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsTwoParamBrownianSheet B P) (r : RectParam) :
    (sheetRectIncLp hB r : Ω → ℝ) =ᵐ[P]
      sheetRectInc B r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2 := by
  rw [sheetRectIncLp_def]
  let X₁ := hB.toL2 (r.1.2.1, r.1.2.2.2)
  let X₂ := hB.toL2 (r.1.1, r.1.2.2.2)
  let X₃ := hB.toL2 (r.1.2.1, r.1.2.2.1)
  let X₄ := hB.toL2 (r.1.1, r.1.2.2.1)
  filter_upwards [Lp.coeFn_add (X₁ - X₂ - X₃) X₄, Lp.coeFn_sub (X₁ - X₂) X₃, Lp.coeFn_sub X₁ X₂,
    hB.coeFn_toL2 (r.1.2.1, r.1.2.2.2), hB.coeFn_toL2 (r.1.1, r.1.2.2.2),
    hB.coeFn_toL2 (r.1.2.1, r.1.2.2.1), hB.coeFn_toL2 (r.1.1, r.1.2.2.1)]
    with ω h1 h2 h3 h4 h5 h6 h7
  simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
  rw [h1, h2, h3, h4, h5, h6, h7, sheetRectInc_apply]

/-- `L²(posQuadMeasure)` indicator element of `rectSet r`. -/
def rectIndicatorLp (r : RectParam) : Lp ℝ 2 posQuadMeasure :=
  indicatorConstLp 2 (measurableSet_rectSet r) (posQuadMeasure_rectSet_ne_top r) (1 : ℝ)

/-- Definitional unfolding of `rectIndicatorLp`. -/
theorem rectIndicatorLp_def (r : RectParam) :
    rectIndicatorLp r =
      indicatorConstLp 2 (measurableSet_rectSet r) (posQuadMeasure_rectSet_ne_top r) (1 : ℝ) := by
  rfl

theorem inner_rectIndicatorLp_eq_setIntegral (r : RectParam) (g : Lp ℝ 2 posQuadMeasure) :
    ⟪rectIndicatorLp r, g⟫_ℝ = ∫ p in rectSet r, g p ∂posQuadMeasure := by
  rw [rectIndicatorLp_def]
  exact L2.inner_indicatorConstLp_one (measurableSet_rectSet r)
    (posQuadMeasure_rectSet_ne_top r) g

private lemma rectIndicatorLp_eq_zero_of_degenerate (r : RectParam)
    (hr : r.1.1 = r.1.2.1 ∨ r.1.2.2.1 = r.1.2.2.2) :
    rectIndicatorLp r = 0 := by
  have hempty : rectSet r = ∅ := by
    rw [rectSet_def]
    rcases hr with h1 | h2
    · simp [h1]
    · simp [h2]
  rw [rectIndicatorLp_def]
  refine Lp.ext ?_
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_rectSet r)
      (hμs := posQuadMeasure_rectSet_ne_top r) (c := (1 : ℝ)),
    Lp.coeFn_zero (E := ℝ) (p := 2) (μ := posQuadMeasure)] with p hp1 hp2
  rw [hp1, hp2, hempty, indicator_empty, Pi.zero_apply]

private lemma min_sub_add_eq_max_zero {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    min b₁ b₂ - min a₁ b₂ - min b₁ a₂ + min a₁ a₂ = max (min b₁ b₂ - max a₁ a₂) 0 := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

private lemma posQuadMeasure_real_rectSet_inter (r₁ r₂ : RectParam) :
    posQuadMeasure.real (rectSet r₁ ∩ rectSet r₂) =
      (min (r₁.1.2.1 : ℝ) r₂.1.2.1 - min (r₁.1.1 : ℝ) r₂.1.2.1 -
        min (r₁.1.2.1 : ℝ) r₂.1.1 + min (r₁.1.1 : ℝ) r₂.1.1) *
      (min (r₁.1.2.2.2 : ℝ) r₂.1.2.2.2 - min (r₁.1.2.2.1 : ℝ) r₂.1.2.2.2 -
        min (r₁.1.2.2.2 : ℝ) r₂.1.2.2.1 + min (r₁.1.2.2.1 : ℝ) r₂.1.2.2.1) := by
  have hinter : rectSet r₁ ∩ rectSet r₂ =
      Ioc (max (r₁.1.1 : ℝ) r₂.1.1) (min (r₁.1.2.1 : ℝ) r₂.1.2.1) ×ˢ
        Ioc (max (r₁.1.2.2.1 : ℝ) r₂.1.2.2.1) (min (r₁.1.2.2.2 : ℝ) r₂.1.2.2.2) := by
    rw [rectSet_def, rectSet_def, prod_inter_prod, Ioc_inter_Ioc, Ioc_inter_Ioc]
  rw [measureReal_def, posQuadMeasure_apply_of_subset
    (inter_subset_left.trans (rectSet_subset_posQuad r₁)), hinter, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  rw [← min_sub_add_eq_max_zero (NNReal.coe_le_coe.mpr r₁.2.1) (NNReal.coe_le_coe.mpr r₂.2.1),
    ← min_sub_add_eq_max_zero (NNReal.coe_le_coe.mpr r₁.2.2) (NNReal.coe_le_coe.mpr r₂.2.2)]

/-- `L²` inner product identity between planar Brownian sheet increments and rectangle indicators.
-/
theorem inner_sheetRectInc_toL2 {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsTwoParamBrownianSheet B P) (r₁ r₂ : RectParam) :
    ⟪sheetRectIncLp hB r₁, sheetRectIncLp hB r₂⟫_ℝ =
        posQuadMeasure.real (rectSet r₁ ∩ rectSet r₂) ∧
      ⟪rectIndicatorLp r₁, rectIndicatorLp r₂⟫_ℝ =
        posQuadMeasure.real (rectSet r₁ ∩ rectSet r₂) := by
  refine ⟨?_, ?_⟩
  · rw [sheetRectIncLp_def, sheetRectIncLp_def]
    simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right, hB.inner_toL2,
      twoParamSheetCov_def]
    rw [posQuadMeasure_real_rectSet_inter]
    ring
  · rw [rectIndicatorLp_def, rectIndicatorLp_def]
    exact L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
      (measurableSet_rectSet r₁) (measurableSet_rectSet r₂)
      (posQuadMeasure_rectSet_ne_top r₁) (posQuadMeasure_rectSet_ne_top r₂)

private def iocLeSet : Set (Set ℝ) :=
  { s : Set ℝ | ∃ l u : ℝ, l ≤ u ∧ Ioc l u = s }

private def piSystemRects : Set (Set (ℝ × ℝ)) :=
  image2 (· ×ˢ ·) iocLeSet iocLeSet

private lemma isPiSystem_piSystemRects : IsPiSystem piSystemRects := by
  rintro _ ⟨_, ⟨a₁, b₁, _, rfl⟩, _, ⟨c₁, d₁, _, rfl⟩, rfl⟩
    _ ⟨_, ⟨a₂, b₂, _, rfl⟩, _, ⟨c₂, d₂, _, rfl⟩, rfl⟩ hne
  rw [prod_inter_prod, Ioc_inter_Ioc, Ioc_inter_Ioc] at hne ⊢
  obtain ⟨p, hp⟩ := hne
  exact ⟨_, ⟨max a₁ a₂, min b₁ b₂, (hp.1.1.trans_le hp.1.2).le, rfl⟩,
    _, ⟨max c₁ c₂, min d₁ d₂, (hp.2.1.trans_le hp.2.2).le, rfl⟩, rfl⟩

private lemma isCountablySpanning_iocLeSet : IsCountablySpanning iocLeSet := by
  refine ⟨fun n : ℕ ↦ Ioc (-(n : ℝ)) (n : ℝ), fun n ↦ ⟨-(n : ℝ), n, by linarith, rfl⟩, ?_⟩
  ext x
  simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  have hlt := abs_lt.mp hn
  exact ⟨n, hlt.1, hlt.2.le⟩

private lemma isCountablySpanning_piSystemRects : IsCountablySpanning piSystemRects :=
  isCountablySpanning_iocLeSet.prod isCountablySpanning_iocLeSet

private lemma generateFrom_piSystemRects :
    (inferInstance : MeasurableSpace (ℝ × ℝ)) = MeasurableSpace.generateFrom piSystemRects := by
  have hb : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom iocLeSet := by
    change borel ℝ = MeasurableSpace.generateFrom iocLeSet
    exact borel_eq_generateFrom_Ioc_le ℝ
  have hprod := generateFrom_prod_eq isCountablySpanning_iocLeSet isCountablySpanning_iocLeSet
  rw [← hb] at hprod
  exact hprod

private lemma inter_sheetRect_eq_rectSet (z : ℝ≥0 × ℝ≥0) {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) :
    ∃ r : RectParam, rectSet r ⊆ sheetRect z ∧
      (Ioc a b ×ˢ Ioc c d) ∩ sheetRect z = rectSet r := by
  let a' : ℝ≥0 := (min (max a 0) z.1).toNNReal
  let b' : ℝ≥0 := (min (max b 0) z.1).toNNReal
  let c' : ℝ≥0 := (min (max c 0) z.2).toNNReal
  let d' : ℝ≥0 := (min (max d 0) z.2).toNNReal
  have ha' : (a' : ℝ) = min (max a 0) z.1 :=
    Real.coe_toNNReal _ (le_min (le_max_right _ _) z.1.2)
  have hb' : (b' : ℝ) = min (max b 0) z.1 :=
    Real.coe_toNNReal _ (le_min (le_max_right _ _) z.1.2)
  have hc' : (c' : ℝ) = min (max c 0) z.2 :=
    Real.coe_toNNReal _ (le_min (le_max_right _ _) z.2.2)
  have hd' : (d' : ℝ) = min (max d 0) z.2 :=
    Real.coe_toNNReal _ (le_min (le_max_right _ _) z.2.2)
  let r : RectParam :=
    ⟨(a', b', c', d'),
      Real.toNNReal_le_toNNReal (min_le_min_right _ (max_le_max_right _ hab)),
      Real.toNNReal_le_toNNReal (min_le_min_right _ (max_le_max_right _ hcd))⟩
  refine ⟨r, fun p hp ↦ ?_, ?_⟩
  · rw [mem_rectSet] at hp
    rw [mem_sheetRect]
    have h1a : 0 ≤ (a' : ℝ) := a'.2
    have h1b : (b' : ℝ) ≤ z.1 := by rw [hb']; exact min_le_right _ _
    have h2c : 0 ≤ (c' : ℝ) := c'.2
    have h2d : (d' : ℝ) ≤ z.2 := by rw [hd']; exact min_le_right _ _
    exact ⟨⟨h1a.trans_lt hp.1.1, hp.1.2.trans h1b⟩, ⟨h2c.trans_lt hp.2.1, hp.2.2.trans h2d⟩⟩
  · ext ⟨x, y⟩
    simp only [mem_inter_iff, mem_prod, mem_Ioc, mem_sheetRect, mem_rectSet, r, ha', hb', hc',
      hd']
    constructor
    · rintro ⟨⟨⟨hax, hxb⟩, ⟨hcy, hyd⟩⟩, ⟨hx0, hxz⟩, ⟨hy0, hyz⟩⟩
      exact ⟨⟨min_lt_iff.mpr (Or.inl (max_lt hax hx0)),
          le_min (hxb.trans (le_max_left _ _)) hxz⟩,
        ⟨min_lt_iff.mpr (Or.inl (max_lt hcy hy0)),
          le_min (hyd.trans (le_max_left _ _)) hyz⟩⟩
    · rintro ⟨⟨hax', hxb'⟩, ⟨hcy', hyd'⟩⟩
      have hx0 : 0 < x := (le_min (le_max_right _ _) z.1.2).trans_lt hax'
      have hxz : x ≤ z.1 := hxb'.trans (min_le_right _ _)
      have hax : a < x := by
        have hlt : max a 0 < x := by
          rcases le_total (max a 0) z.1 with h | h
          · rwa [min_eq_left h] at hax'
          · rw [min_eq_right h] at hax'; exact False.elim (hax'.not_ge hxz)
        exact (le_max_left a 0).trans_lt hlt
      have hxb : x ≤ b := by
        have hxb0 : x ≤ max b 0 := hxb'.trans (min_le_left _ _)
        rcases le_or_gt b 0 with hb0 | hb0
        · rw [max_eq_right hb0] at hxb0; exact False.elim (hx0.not_ge hxb0)
        · rwa [max_eq_left hb0.le] at hxb0
      have hy0 : 0 < y := (le_min (le_max_right _ _) z.2.2).trans_lt hcy'
      have hyz : y ≤ z.2 := hyd'.trans (min_le_right _ _)
      have hcy : c < y := by
        have hlt : max c 0 < y := by
          rcases le_total (max c 0) z.2 with h | h
          · rwa [min_eq_left h] at hcy'
          · rw [min_eq_right h] at hcy'; exact False.elim (hcy'.not_ge hyz)
        exact (le_max_left c 0).trans_lt hlt
      have hyd : y ≤ d := by
        have hyd0 : y ≤ max d 0 := hyd'.trans (min_le_left _ _)
        rcases le_or_gt d 0 with hd0 | hd0
        · rw [max_eq_right hd0] at hyd0; exact False.elim (hy0.not_ge hyd0)
        · rwa [max_eq_left hd0.le] at hyd0
      exact ⟨⟨⟨hax, hxb⟩, ⟨hcy, hyd⟩⟩, ⟨hx0, hxz⟩, ⟨hy0, hyz⟩⟩

private lemma ae_zero_on_sheetRect_of_forall_inner_eq_zero (z : ℝ≥0 × ℝ≥0)
    {g : Lp ℝ 2 posQuadMeasure}
    (hg : ∀ r : RectParam, rectSet r ⊆ sheetRect z → ⟪rectIndicatorLp r, g⟫_ℝ = 0) :
    (g : ℝ × ℝ → ℝ) =ᵐ[posQuadMeasure.restrict (sheetRect z)] 0 := by
  let μ : Measure (ℝ × ℝ) := posQuadMeasure.restrict (sheetRect z)
  have hμ_fin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (posQuadMeasure_sheetRect_ne_top z).lt_top⟩
  have hg_int : Integrable (g : ℝ × ℝ → ℝ) μ :=
    ((Lp.memLp g).mono_measure Measure.restrict_le_self).integrable one_le_two
  have hg_meas : Measurable (g : ℝ × ℝ → ℝ) := (Lp.stronglyMeasurable g).measurable
  have h_pi : ∀ s ∈ piSystemRects, ∫ p in s, (g : ℝ × ℝ → ℝ) p ∂μ = 0 := by
    rintro _ ⟨_, ⟨a, b, hab, rfl⟩, _, ⟨c, d, hcd, rfl⟩, rfl⟩
    obtain ⟨r, hr_sub, hr_eq⟩ := inter_sheetRect_eq_rectSet z hab hcd
    have hm_s : MeasurableSet (Ioc a b ×ˢ Ioc c d) := measurableSet_Ioc.prod measurableSet_Ioc
    rw [Measure.restrict_restrict hm_s, hr_eq, ← inner_rectIndicatorLp_eq_setIntegral]
    exact hg r hr_sub
  let S : ℕ → Set (ℝ × ℝ) := fun n ↦ Ioc (-(n : ℝ)) (n : ℝ) ×ˢ Ioc (-(n : ℝ)) (n : ℝ)
  have hS_mem (n : ℕ) : S n ∈ piSystemRects :=
    ⟨_, ⟨-(n : ℝ), n, by linarith, rfl⟩, _, ⟨-(n : ℝ), n, by linarith, rfl⟩, rfl⟩
  have hS_mono : Monotone S := fun m n hmn ↦
    prod_mono (Ioc_subset_Ioc (neg_le_neg (Nat.cast_le.mpr hmn)) (Nat.cast_le.mpr hmn))
      (Ioc_subset_Ioc (neg_le_neg (Nat.cast_le.mpr hmn)) (Nat.cast_le.mpr hmn))
  have hS_cov : ⋃ n, S n = univ := by
    ext ⟨x, y⟩
    simp only [mem_iUnion, mem_prod, mem_Ioc, mem_univ, iff_true, S]
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt |x|
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt |y|
    have hx := abs_lt.mp hn₁
    have hy := abs_lt.mp hn₂
    have hle1 : (n₁ : ℝ) ≤ (max n₁ n₂ : ℕ) := Nat.cast_le.mpr (le_max_left _ _)
    have hle2 : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := Nat.cast_le.mpr (le_max_right _ _)
    exact ⟨max n₁ n₂, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have h_univ : ∫ p, (g : ℝ × ℝ → ℝ) p ∂μ = 0 := by
    have htend : Tendsto (fun n ↦ ∫ p, (S n).indicator (g : ℝ × ℝ → ℝ) p ∂μ) atTop
        (𝓝 (∫ p, (g : ℝ × ℝ → ℝ) p ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun p ↦ ‖(g : ℝ × ℝ → ℝ) p‖)
        (fun n ↦ hg_int.aestronglyMeasurable.indicator (measurableSet_Ioc.prod measurableSet_Ioc))
        hg_int.norm (fun n ↦ ae_of_all _ fun p ↦ ?_) (ae_of_all _ fun p ↦ ?_)
      · by_cases hp : p ∈ S n
        · simp [hp]
        · simp [hp]
      · have hp_cov : p ∈ ⋃ n, S n := hS_cov.symm ▸ mem_univ p
        obtain ⟨N, hN⟩ := mem_iUnion.mp hp_cov
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        rw [indicator_of_mem (hS_mono hn hN)]
    have h_seq : (fun n ↦ ∫ p, (S n).indicator (g : ℝ × ℝ → ℝ) p ∂μ) = fun _ ↦ 0 :=
      funext fun n ↦ by
        rw [integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc)]
        exact h_pi (S n) (hS_mem n)
    rw [h_seq] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  have h_all : ∀ s, MeasurableSet s → ∫ p in s, (g : ℝ × ℝ → ℝ) p ∂μ = 0 := by
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter generateFrom_piSystemRects
        isPiSystem_piSystemRects with
    | empty => exact setIntegral_empty
    | basic s hs => exact h_pi s hs
    | compl s hs ih =>
      have hadd := integral_add_compl hs hg_int
      rw [ih, h_univ, zero_add] at hadd
      exact hadd
    | iUnion f h_disj h_meas ih =>
      rw [integral_iUnion h_meas h_disj hg_int.integrableOn]
      simp [ih]
  have hs_pos : MeasurableSet {p : ℝ × ℝ | 0 ≤ (g : ℝ × ℝ → ℝ) p} :=
    measurableSet_le measurable_const hg_meas
  have hs_neg : MeasurableSet {p : ℝ × ℝ | (g : ℝ × ℝ → ℝ) p ≤ 0} :=
    measurableSet_le hg_meas measurable_const
  have hpos : ∀ᵐ p ∂μ, 0 ≤ (g : ℝ × ℝ → ℝ) p → (g : ℝ × ℝ → ℝ) p = 0 := by
    have hres : ∀ᵐ p ∂(μ.restrict {p : ℝ × ℝ | 0 ≤ (g : ℝ × ℝ → ℝ) p}),
        (g : ℝ × ℝ → ℝ) p = 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_mem hs_pos)
        hg_int.integrableOn).mp (h_all _ hs_pos)
    rw [ae_restrict_iff' hs_pos] at hres
    exact hres.mono fun _ hp hle ↦ hp hle
  have hneg : ∀ᵐ p ∂μ, (g : ℝ × ℝ → ℝ) p ≤ 0 → (g : ℝ × ℝ → ℝ) p = 0 := by
    have h0 : ∫ p in {p : ℝ × ℝ | (g : ℝ × ℝ → ℝ) p ≤ 0}, -(g : ℝ × ℝ → ℝ) p ∂μ = 0 := by
      rw [integral_neg, h_all _ hs_neg, neg_zero]
    have hnn : 0 ≤ᵐ[μ.restrict {p : ℝ × ℝ | (g : ℝ × ℝ → ℝ) p ≤ 0}]
        fun p ↦ -(g : ℝ × ℝ → ℝ) p :=
      (ae_restrict_mem hs_neg).mono fun _ hp ↦ neg_nonneg.mpr hp
    have hres : ∀ᵐ p ∂(μ.restrict {p : ℝ × ℝ | (g : ℝ × ℝ → ℝ) p ≤ 0}),
        -(g : ℝ × ℝ → ℝ) p = 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae hnn hg_int.neg.integrableOn).mp h0
    rw [ae_restrict_iff' hs_neg] at hres
    exact hres.mono fun _ hp hle ↦ neg_eq_zero.mp (hp hle)
  filter_upwards [hpos, hneg] with p hp1 hp2
  rcases le_total 0 ((g : ℝ × ℝ → ℝ) p) with h | h
  · exact hp1 h
  · exact hp2 h

/-- Linear combinations of rectangle indicators `rectIndicatorLp r` are dense in
`Lp ℝ 2 posQuadMeasure`. -/
theorem topologicalClosure_span_rectIndicatorLp_eq_top :
    (Submodule.span ℝ (Set.range rectIndicatorLp)).topologicalClosure = ⊤ := by
  let K := Submodule.span ℝ (Set.range rectIndicatorLp)
  rw [Submodule.eq_top_iff']
  intro f
  rw [← Submodule.orthogonal_orthogonal_eq_closure (K := K), Submodule.mem_orthogonal]
  intro g hg
  have hinner (r : RectParam) : ⟪rectIndicatorLp r, g⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal K g).mp hg _ (Submodule.subset_span ⟨r, rfl⟩)
  have hzero_n (n : ℕ) : ∀ᵐ p ∂posQuadMeasure, p ∈ sheetRect (n, n) → (g : ℝ × ℝ → ℝ) p = 0 := by
    rw [← ae_restrict_iff' (measurableSet_sheetRect (n, n))]
    exact ae_zero_on_sheetRect_of_forall_inner_eq_zero (n, n) fun r _ ↦ hinner r
  have hg_zero : (g : ℝ × ℝ → ℝ) =ᵐ[posQuadMeasure] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_posQuad, ae_all_iff.mpr hzero_n]
      with p hp_pos hp_n
    obtain ⟨n₁, hn₁⟩ := exists_nat_ge p.1
    obtain ⟨n₂, hn₂⟩ := exists_nat_ge p.2
    have hmem : p ∈ sheetRect ((max n₁ n₂ : ℕ), (max n₁ n₂ : ℕ)) := by
      rw [mem_sheetRect]
      exact ⟨⟨hp_pos.1, hn₁.trans (Nat.cast_le.mpr (le_max_left _ _))⟩,
        ⟨hp_pos.2, hn₂.trans (Nat.cast_le.mpr (le_max_right _ _))⟩⟩
    exact hp_n (max n₁ n₂) hmem
  have hg0 : g = 0 := Lp.ext (hg_zero.trans (Lp.coeFn_zero _ _ _).symm)
  rw [hg0, inner_zero_left]

/-- Any `f : Lp ℝ 2 posQuadMeasure` vanishing `posQuadMeasure`-a.e. outside `sheetRect z` lies
in the closed linear span of rectangle indicators supported inside `sheetRect z`. -/
theorem mem_topologicalClosure_span_rectIndicatorLp_of_ae_zero_outside (z : ℝ≥0 × ℝ≥0)
    {f : Lp ℝ 2 posQuadMeasure}
    (hf : ∀ᵐ p ∂posQuadMeasure, p ∉ sheetRect z → (f : ℝ × ℝ → ℝ) p = 0) :
    f ∈ (Submodule.span ℝ
      { x : Lp ℝ 2 posQuadMeasure | ∃ r : RectParam, rectSet r ⊆ sheetRect z ∧
        x = rectIndicatorLp r }).topologicalClosure := by
  let Kz := Submodule.span ℝ
    { x : Lp ℝ 2 posQuadMeasure | ∃ r : RectParam, rectSet r ⊆ sheetRect z ∧
      x = rectIndicatorLp r }
  rw [← Submodule.orthogonal_orthogonal_eq_closure (K := Kz), Submodule.mem_orthogonal]
  intro g hg
  have hg_in : ∀ᵐ p ∂posQuadMeasure, p ∈ sheetRect z → (g : ℝ × ℝ → ℝ) p = 0 := by
    rw [← ae_restrict_iff' (measurableSet_sheetRect z)]
    exact ae_zero_on_sheetRect_of_forall_inner_eq_zero z fun r hr ↦
      (Submodule.mem_orthogonal Kz g).mp hg _ (Submodule.subset_span ⟨r, hr, rfl⟩)
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hf, hg_in] with p hfp hgp
  by_cases hp : p ∈ sheetRect z
  · simp [hgp hp]
  · simp [hfp hp]

end PlanarIncrements

/-! ### 2. Canonical two-parameter Wiener integral -/

section SheetWienerIntegral

private def stepToLp : (RectParam →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 posQuadMeasure :=
  Finsupp.linearCombination ℝ rectIndicatorLp

private def stepToSheet {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 × ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsTwoParamBrownianSheet B P) : (RectParam →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 P :=
  Finsupp.linearCombination ℝ (sheetRectIncLp hB)

private lemma norm_linearCombination_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : RectParam → E) (c : RectParam →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ v c‖ ^ 2 =
      ∑ r₁ ∈ c.support, ∑ r₂ ∈ c.support, c r₁ * c r₂ * ⟪v r₁, v r₂⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  simp only [conj_trivial, real_inner_comm]
  ring

private lemma norm_stepToSheet_eq {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsTwoParamBrownianSheet B P) (c : RectParam →₀ ℝ) :
    ‖stepToSheet hB c‖ = ‖stepToLp c‖ := by
  have hnorm_sq : ‖stepToSheet hB c‖ ^ 2 = ‖stepToLp c‖ ^ 2 := by
    rw [stepToSheet, stepToLp, norm_linearCombination_sq, norm_linearCombination_sq]
    refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
    rw [(inner_sheetRectInc_toL2 hB r₁ r₂).1, (inner_sheetRectInc_toL2 hB r₁ r₂).2]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq

private lemma stepToSheet_eq_of_stepToLp_eq {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 × ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsTwoParamBrownianSheet B P)
    {c₁ c₂ : RectParam →₀ ℝ} (h : stepToLp c₁ = stepToLp c₂) :
    stepToSheet hB c₁ = stepToSheet hB c₂ := by
  have hsub : stepToLp (c₁ - c₂) = 0 := by rw [map_sub, h, sub_self]
  have hn : ‖stepToSheet hB (c₁ - c₂)‖ = 0 := by rw [norm_stepToSheet_eq, hsub, norm_zero]
  rw [norm_eq_zero, map_sub, sub_eq_zero] at hn
  exact hn

/-- Canonical two-parameter Wiener integral linear isometry
`Lp ℝ 2 posQuadMeasure →ₗᵢ[ℝ] Lp ℝ 2 P` associated with a Brownian sheet `B`. -/
def sheetWienerLI {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 × ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsTwoParamBrownianSheet B P) : Lp ℝ 2 posQuadMeasure →ₗᵢ[ℝ] Lp ℝ 2 P :=
  let K := Submodule.span ℝ (Set.range rectIndicatorLp)
  have hrange : LinearMap.range stepToLp = K :=
    Finsupp.range_linearCombination (R := ℝ) (v := rectIndicatorLp)
  have hdense : DenseRange K.subtype := by
    rw [denseRange_iff_closure_range, Submodule.coe_subtype, Subtype.range_val,
      ← Submodule.topologicalClosure_coe, topologicalClosure_span_rectIndicatorLp_eq_top]
    rfl
  have hmem (x : K) : (x : Lp ℝ 2 posQuadMeasure) ∈ LinearMap.range stepToLp := by
    rw [hrange]; exact x.2
  let rep (x : K) : RectParam →₀ ℝ := Classical.choose (hmem x)
  have hrep (x : K) : stepToLp (rep x) = x := Classical.choose_spec (hmem x)
  let f₀ : K →ₗ[ℝ] Lp ℝ 2 P :=
    { toFun x := stepToSheet hB (rep x)
      map_add' x y := by
        rw [← map_add]
        exact stepToSheet_eq_of_stepToLp_eq hB (by rw [map_add, hrep, hrep, hrep]; rfl)
      map_smul' a x := by
        simp only [RingHom.id_apply]
        rw [← map_smul]
        exact stepToSheet_eq_of_stepToLp_eq hB (by rw [map_smul, hrep, hrep]; rfl) }
  f₀.extendOfIsometry (e := K.subtype) hdense fun x ↦ by
    change ‖stepToSheet hB (rep x)‖ = ‖(x : Lp ℝ 2 posQuadMeasure)‖
    rw [norm_stepToSheet_eq, hrep]

theorem norm_sheetWienerLI {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsTwoParamBrownianSheet B P) (f : Lp ℝ 2 posQuadMeasure) :
    ‖sheetWienerLI hB f‖ = ‖f‖ :=
  (sheetWienerLI hB).norm_map f

theorem inner_sheetWienerLI {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsTwoParamBrownianSheet B P) (f g : Lp ℝ 2 posQuadMeasure) :
    ⟪sheetWienerLI hB f, sheetWienerLI hB g⟫_ℝ = ⟪f, g⟫_ℝ :=
  (sheetWienerLI hB).inner_map_map f g

@[simp]
theorem sheetWienerLI_rectIndicatorLp {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsTwoParamBrownianSheet B P) (r : RectParam) :
    sheetWienerLI hB (rectIndicatorLp r) = sheetRectIncLp hB r := by
  let K := Submodule.span ℝ (Set.range rectIndicatorLp)
  let x : K := ⟨rectIndicatorLp r, Submodule.subset_span ⟨r, rfl⟩⟩
  change sheetWienerLI hB (K.subtype x) = sheetRectIncLp hB r
  dsimp only [sheetWienerLI]
  rw [LinearMap.extendOfIsometry_eq]
  change stepToSheet hB (Classical.choose _) = sheetRectIncLp hB r
  have hsingle : stepToLp (Finsupp.single r 1) = rectIndicatorLp r := by simp [stepToLp]
  have hs_sheet : stepToSheet hB (Finsupp.single r 1) = sheetRectIncLp hB r := by
    simp [stepToSheet]
  have hmem : (x : Lp ℝ 2 posQuadMeasure) ∈ LinearMap.range stepToLp := by
    rw [stepToLp, Finsupp.range_linearCombination (R := ℝ) (v := rectIndicatorLp)]; exact x.2
  rw [← hs_sheet]
  exact stepToSheet_eq_of_stepToLp_eq hB ((Classical.choose_spec hmem).trans hsingle.symm)

/-- `L²(posQuadMeasure)` indicator element of the coordinate rectangle `sheetRect z`. -/
def sheetRectIndicatorLp (z : ℝ≥0 × ℝ≥0) : Lp ℝ 2 posQuadMeasure :=
  indicatorConstLp 2 (measurableSet_sheetRect z) (posQuadMeasure_sheetRect_ne_top z) (1 : ℝ)

/-- Definitional unfolding of `sheetRectIndicatorLp`. -/
theorem sheetRectIndicatorLp_def (z : ℝ≥0 × ℝ≥0) :
    sheetRectIndicatorLp z =
      indicatorConstLp 2 (measurableSet_sheetRect z) (posQuadMeasure_sheetRect_ne_top z)
        (1 : ℝ) := by rfl

@[simp]
theorem sheetWienerLI_sheetRectIndicatorLp {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 × ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsTwoParamBrownianSheet B P) (z : ℝ≥0 × ℝ≥0) :
    sheetWienerLI hB (sheetRectIndicatorLp z) = hB.toL2 z := by
  let r : RectParam := ⟨(0, z.1, 0, z.2), z.1.2, z.2.2⟩
  have hr_eq : rectIndicatorLp r = sheetRectIndicatorLp z := by
    rw [rectIndicatorLp_def, sheetRectIndicatorLp_def]
    congr 1
  have hz1 : hB.toL2 (0, z.2) = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, hB.norm_toL2_sq]; simp
  have hz2 : hB.toL2 (z.1, 0) = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, hB.norm_toL2_sq]; simp
  have hz0 : hB.toL2 (0, 0) = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, hB.norm_toL2_sq]; simp
  rw [← hr_eq, sheetWienerLI_rectIndicatorLp, sheetRectIncLp_def]
  change hB.toL2 (z.1, z.2) - hB.toL2 (0, z.2) - hB.toL2 (z.1, 0) + hB.toL2 (0, 0) = hB.toL2 z
  rw [hz1, hz2, hz0]
  simp

/-- Every Brownian sheet Wiener integral belongs to `closedLinearSpanOfLp hB.toL2`. -/
theorem sheetWienerLI_mem_closedLinearSpan {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 × ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsTwoParamBrownianSheet B P)
    (f : Lp ℝ 2 posQuadMeasure) :
    sheetWienerLI hB f ∈ closedLinearSpanOfLp hB.toL2 := by
  let L : Lp ℝ 2 posQuadMeasure →L[ℝ] Lp ℝ 2 P := (sheetWienerLI hB).toContinuousLinearMap
  let K : Submodule ℝ (Lp ℝ 2 posQuadMeasure) :=
    (closedLinearSpanOfLp hB.toL2).comap L.toLinearMap
  have hK_closed : IsClosed (K : Set (Lp ℝ 2 posQuadMeasure)) :=
    (isClosed_closedLinearSpanOfLp hB.toL2).preimage L.continuous
  have hgen : Submodule.span ℝ (Set.range rectIndicatorLp) ≤ K := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, rfl⟩
    change sheetWienerLI hB (rectIndicatorLp r) ∈ closedLinearSpanOfLp hB.toL2
    rw [sheetWienerLI_rectIndicatorLp, sheetRectIncLp_def, closedLinearSpanOfLp_def]
    refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_) ?_ <;>
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, rfl⟩)
  have htop : K = ⊤ := by
    rw [← top_le_iff, ← topologicalClosure_span_rectIndicatorLp_eq_top]
    exact Submodule.topologicalClosure_minimal _ hgen hK_closed
  have hmem : f ∈ K := htop ▸ Submodule.mem_top
  exact hmem

/-- `closedLinearSpanOfLp hB.toL2` is contained in `closedAffineSpan B P`. -/
theorem closedLinearSpanOfLp_sheet_le_closedAffineSpan {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 × ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsTwoParamBrownianSheet B P) :
    closedLinearSpanOfLp hB.toL2 ≤ closedAffineSpan B P := by
  rw [closedLinearSpanOfLp_def]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (isClosed_closedAffineSpan B P)
  rintro _ ⟨z, rfl⟩
  have heq : hB.toL2 z = (hB.memLp_two z).toLp (B z) :=
    Lp.ext ((hB.coeFn_toL2 z).trans (hB.memLp_two z).coeFn_toLp.symm)
  rw [heq]
  exact toLp_mem_closedAffineSpan B (hB.memLp_two z)

/-- Every two-parameter Wiener integral has expectation zero. -/
theorem integral_sheetWienerLI_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 × ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsTwoParamBrownianSheet B P)
    (f : Lp ℝ 2 posQuadMeasure) :
    ∫ ω, (sheetWienerLI hB f : Ω → ℝ) ω ∂P = 0 := by
  have := hB.isProbabilityMeasure
  have h1_int : ∫ ω, (sheetWienerLI hB f : Ω → ℝ) ω ∂P =
      ⟪sheetWienerLI hB f, Lp.const 2 P (1 : ℝ)⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 P (1 : ℝ)] with ω hω
    rw [hω]; simp
  let K : Submodule ℝ (Lp ℝ 2 P) :=
    { carrier := { W | ⟪W, Lp.const 2 P (1 : ℝ)⟫_ℝ = 0 }
      zero_mem' := inner_zero_left _
      add_mem' ha hb := by change ⟪_ + _, _⟫_ℝ = 0; rw [inner_add_left, ha, hb, add_zero]
      smul_mem' c a ha := by change ⟪c • a, _⟫_ℝ = 0; rw [inner_smul_left, ha, mul_zero] }
  have hK_closed : IsClosed (K : Set (Lp ℝ 2 P)) :=
    isClosed_eq (continuous_inner.comp (continuous_id.prodMk continuous_const)) continuous_const
  have hsub : closedLinearSpanOfLp hB.toL2 ≤ K := by
    rw [closedLinearSpanOfLp_def]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hK_closed
    rintro _ ⟨z, rfl⟩
    change ⟪hB.toL2 z, Lp.const 2 P (1 : ℝ)⟫_ℝ = 0
    rw [L2.inner_def]
    have hae : (fun ω ↦ ⟪(hB.toL2 z : Ω → ℝ) ω, (Lp.const 2 P (1 : ℝ)) ω⟫_ℝ) =ᵐ[P] B z := by
      filter_upwards [hB.coeFn_toL2 z, Lp.coeFn_const 2 P (1 : ℝ)] with ω hz h1
      rw [hz, h1]; simp
    rw [integral_congr_ae hae, hB.integral_eval z]
  rw [h1_int]
  exact hsub (sheetWienerLI_mem_closedLinearSpan hB f)

/-- Any family of Wiener integrals against `B` forms a centered Gaussian process. -/
theorem isGaussianProcess_sheetWienerLI {Ω T : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 × ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsTwoParamBrownianSheet B P)
    (g : T → Lp ℝ 2 posQuadMeasure) :
    IsGaussianProcess (fun t ω ↦ (sheetWienerLI hB (g t) : Ω → ℝ) ω) P := by
  have hgp := isGaussianProcess_of_mem_closedAffineSpan hB.isGaussianProcess
    fun t ↦ closedLinearSpanOfLp_sheet_le_closedAffineSpan hB
      (sheetWienerLI_mem_closedLinearSpan hB (g t))
  exact hgp.comp_right Sum.inr

/-- A Wiener integral `sheetWienerLI hB f` has a Gaussian law. -/
theorem hasGaussianLaw_sheetWienerLI {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 × ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsTwoParamBrownianSheet B P)
    (f : Lp ℝ 2 posQuadMeasure) :
    HasGaussianLaw (sheetWienerLI hB f : Ω → ℝ) P :=
  (isGaussianProcess_sheetWienerLI hB (fun _ : Unit ↦ f)).hasGaussianLaw_eval ()

/-- Canonical `L²(posQuadMeasure)` representation of `(sheetRect z).indicator f` (returning `0`
when `f` is not square-integrable on `sheetRect z`). -/
def sheetRectFuncLp (z : ℝ≥0 × ℝ≥0) (f : ℝ × ℝ → ℝ) : Lp ℝ 2 posQuadMeasure := by
  classical
  exact if h : MemLp ((sheetRect z).indicator f) 2 posQuadMeasure then
    h.toLp ((sheetRect z).indicator f)
  else 0

theorem sheetRectFuncLp_of_memLp {z : ℝ≥0 × ℝ≥0} {f : ℝ × ℝ → ℝ}
    (hf : MemLp ((sheetRect z).indicator f) 2 posQuadMeasure) :
    sheetRectFuncLp z f = hf.toLp ((sheetRect z).indicator f) := by
  dsimp only [sheetRectFuncLp]
  exact dite_eq_left hf

theorem sheetRectFuncLp_of_not_memLp {z : ℝ≥0 × ℝ≥0} {f : ℝ × ℝ → ℝ}
    (hf : ¬ MemLp ((sheetRect z).indicator f) 2 posQuadMeasure) :
    sheetRectFuncLp z f = 0 := by
  dsimp only [sheetRectFuncLp]
  exact dite_eq_right hf

theorem memLp_indicator_sheetRect_of_mono {z₁ z₂ : ℝ≥0 × ℝ≥0} (hz : z₁ ≤ z₂)
    {f : ℝ × ℝ → ℝ} (hf : MemLp ((sheetRect z₂).indicator f) 2 posQuadMeasure) :
    MemLp ((sheetRect z₁).indicator f) 2 posQuadMeasure := by
  have h_eq : (sheetRect z₁).indicator f =
      (sheetRect z₁).indicator ((sheetRect z₂).indicator f) := by
    ext p
    by_cases hp : p ∈ sheetRect z₁
    · simp [hp, sheetRect_mono hz hp]
    · simp [hp]
  rw [h_eq]
  exact hf.indicator (measurableSet_sheetRect z₁).nullMeasurableSet

theorem memLp_indicator_sheetRect_of_bounded (z : ℝ≥0 × ℝ≥0) {f : ℝ × ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (posQuadMeasure.restrict (sheetRect z)))
    {C : ℝ} (hC : ∀ p ∈ sheetRect z, |f p| ≤ C) :
    MemLp ((sheetRect z).indicator f) 2 posQuadMeasure := by
  rw [memLp_indicator_iff_restrict (measurableSet_sheetRect z).nullMeasurableSet]
  have : Fact (posQuadMeasure (sheetRect z) < ∞) :=
    ⟨(posQuadMeasure_sheetRect_ne_top z).lt_top⟩
  refine MemLp.of_bound hf_meas C ?_
  filter_upwards [ae_restrict_mem (measurableSet_sheetRect z)] with p hp
  simpa [Real.norm_eq_abs] using hC p hp

@[simp]
theorem sheetRectFuncLp_const_one (z : ℝ≥0 × ℝ≥0) :
    sheetRectFuncLp z (fun _ ↦ (1 : ℝ)) = sheetRectIndicatorLp z := by
  have hmem : MemLp ((sheetRect z).indicator fun _ ↦ (1 : ℝ)) 2 posQuadMeasure :=
    memLp_indicator_sheetRect_of_bounded z aestronglyMeasurable_const (C := 1) fun _ _ ↦ by norm_num
  rw [sheetRectFuncLp_of_memLp hmem, sheetRectIndicatorLp_def]
  refine Lp.ext ?_
  exact hmem.coeFn_toLp.trans indicatorConstLp_coeFn.symm

theorem sheetRectFuncLp_add (z : ℝ≥0 × ℝ≥0) {f g : ℝ × ℝ → ℝ}
    (hf : MemLp ((sheetRect z).indicator f) 2 posQuadMeasure)
    (hg : MemLp ((sheetRect z).indicator g) 2 posQuadMeasure) :
    sheetRectFuncLp z (f + g) = sheetRectFuncLp z f + sheetRectFuncLp z g := by
  have hind : (sheetRect z).indicator (f + g) =
      (sheetRect z).indicator f + (sheetRect z).indicator g := by
    ext p; by_cases hp : p ∈ sheetRect z <;> simp [hp]
  have hfg : MemLp ((sheetRect z).indicator (f + g)) 2 posQuadMeasure := by
    rw [hind]; exact hf.add hg
  rw [sheetRectFuncLp_of_memLp hfg, sheetRectFuncLp_of_memLp hf, sheetRectFuncLp_of_memLp hg]
  refine Lp.ext ?_
  filter_upwards [hfg.coeFn_toLp, Lp.coeFn_add (hf.toLp _) (hg.toLp _), hf.coeFn_toLp,
    hg.coeFn_toLp] with p h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4, hind, Pi.add_apply]

theorem sheetRectFuncLp_sub (z : ℝ≥0 × ℝ≥0) {f g : ℝ × ℝ → ℝ}
    (hf : MemLp ((sheetRect z).indicator f) 2 posQuadMeasure)
    (hg : MemLp ((sheetRect z).indicator g) 2 posQuadMeasure) :
    sheetRectFuncLp z (f - g) = sheetRectFuncLp z f - sheetRectFuncLp z g := by
  have hind : (sheetRect z).indicator (f - g) =
      (sheetRect z).indicator f - (sheetRect z).indicator g := by
    ext p; by_cases hp : p ∈ sheetRect z <;> simp [hp]
  have hfg : MemLp ((sheetRect z).indicator (f - g)) 2 posQuadMeasure := by
    rw [hind]; exact hf.sub hg
  rw [sheetRectFuncLp_of_memLp hfg, sheetRectFuncLp_of_memLp hf, sheetRectFuncLp_of_memLp hg]
  refine Lp.ext ?_
  filter_upwards [hfg.coeFn_toLp, Lp.coeFn_sub (hf.toLp _) (hg.toLp _), hf.coeFn_toLp,
    hg.coeFn_toLp] with p h1 h2 h3 h4
  rw [h1, h2, Pi.sub_apply, h3, h4, hind, Pi.sub_apply]

theorem sheetRectFuncLp_smul (z : ℝ≥0 × ℝ≥0) (c : ℝ) {f : ℝ × ℝ → ℝ}
    (hf : MemLp ((sheetRect z).indicator f) 2 posQuadMeasure) :
    sheetRectFuncLp z (c • f) = c • sheetRectFuncLp z f := by
  have hind : (sheetRect z).indicator (c • f) = c • (sheetRect z).indicator f := by
    ext p; by_cases hp : p ∈ sheetRect z <;> simp [hp]
  have hcf : MemLp ((sheetRect z).indicator (c • f)) 2 posQuadMeasure := by
    rw [hind]; exact hf.const_smul c
  rw [sheetRectFuncLp_of_memLp hcf, sheetRectFuncLp_of_memLp hf]
  refine Lp.ext ?_
  filter_upwards [hcf.coeFn_toLp, Lp.coeFn_smul c (hf.toLp _), hf.coeFn_toLp] with p h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, hind, Pi.smul_apply]

theorem sheetRectFuncLp_ae_zero_outside (z : ℝ≥0 × ℝ≥0) (f : ℝ × ℝ → ℝ) :
    ∀ᵐ p ∂posQuadMeasure, p ∉ sheetRect z → (sheetRectFuncLp z f : ℝ × ℝ → ℝ) p = 0 := by
  by_cases hf : MemLp ((sheetRect z).indicator f) 2 posQuadMeasure
  · rw [sheetRectFuncLp_of_memLp hf]
    filter_upwards [hf.coeFn_toLp] with p hp hnot
    rw [hp, indicator_of_notMem hnot]
  · rw [sheetRectFuncLp_of_not_memLp hf]
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := posQuadMeasure)] with p hp _
    exact hp

private lemma posQuadMeasure_coord_line_union_zero (z : ℝ≥0 × ℝ≥0) :
    posQuadMeasure ({p : ℝ × ℝ | p.1 = (z.1 : ℝ)} ∪ {p : ℝ × ℝ | p.2 = (z.2 : ℝ)}) = 0 := by
  have h1 : volume {p : ℝ × ℝ | p.1 = (z.1 : ℝ)} = 0 := by
    have hs : {p : ℝ × ℝ | p.1 = (z.1 : ℝ)} = {(z.1 : ℝ)} ×ˢ univ := by ext ⟨x, y⟩; simp
    rw [hs, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have h2 : volume {p : ℝ × ℝ | p.2 = (z.2 : ℝ)} = 0 := by
    have hs : {p : ℝ × ℝ | p.2 = (z.2 : ℝ)} = univ ×ˢ {(z.2 : ℝ)} := by ext ⟨x, y⟩; simp
    rw [hs, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  refine le_antisymm ?_ bot_le
  calc posQuadMeasure ({p : ℝ × ℝ | p.1 = (z.1 : ℝ)} ∪ {p : ℝ × ℝ | p.2 = (z.2 : ℝ)})
      ≤ volume ({p : ℝ × ℝ | p.1 = (z.1 : ℝ)} ∪ {p : ℝ × ℝ | p.2 = (z.2 : ℝ)}) :=
        Measure.restrict_apply_le _ _
    _ ≤ volume {p : ℝ × ℝ | p.1 = (z.1 : ℝ)} + volume {p : ℝ × ℝ | p.2 = (z.2 : ℝ)} :=
        measure_union_le _ _
    _ = 0 := by rw [h1, h2, add_zero]

/-- Continuity of `z ↦ sheetRectFuncLp z f` in `Lp ℝ 2 posQuadMeasure` when `f` is locally in
`L²` on every rectangle `sheetRect z`. -/
theorem continuous_sheetRectFuncLp {f : ℝ × ℝ → ℝ}
    (hf : ∀ z : ℝ≥0 × ℝ≥0, MemLp ((sheetRect z).indicator f) 2 posQuadMeasure) :
    Continuous (fun z ↦ sheetRectFuncLp z f) := by
  rw [continuous_iff_seqContinuous]
  intro u z huz
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun n ↦ (u n).1) atTop (𝓝 z.1) := continuous_fst.continuousAt.tendsto.comp huz
  have h2 : Tendsto (fun n ↦ (u n).2) atTop (𝓝 z.2) := continuous_snd.continuousAt.tendsto.comp huz
  let Z : ℝ≥0 × ℝ≥0 := (z.1 + 1, z.2 + 1)
  have hu_le : ∀ᶠ n in atTop, u n ≤ Z := by
    have hev1 : ∀ᶠ n in atTop, (u n).1 < z.1 + 1 :=
      h1 (Iio_mem_nhds (lt_add_one z.1))
    have hev2 : ∀ᶠ n in atTop, (u n).2 < z.2 + 1 :=
      h2 (Iio_mem_nhds (lt_add_one z.2))
    filter_upwards [hev1, hev2] with n hn1 hn2
    exact ⟨hn1.le, hn2.le⟩
  have hz_le : z ≤ Z := ⟨le_self_add, le_self_add⟩
  let F : ℕ → ℝ × ℝ → ℝ := fun n p ↦
    ((sheetRect (u n)).indicator f p - (sheetRect z).indicator f p) ^ 2
  let bound : ℝ × ℝ → ℝ := fun p ↦ ((sheetRect Z).indicator f p) ^ 2
  have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) posQuadMeasure := by
    have hdiff := ((hf (u n)).aestronglyMeasurable).sub (hf z).aestronglyMeasurable
    exact (continuous_pow 2).comp_aestronglyMeasurable hdiff
  have hbound_int : Integrable bound posQuadMeasure := (hf Z).integrable_sq
  have hbound_le : ∀ᶠ n in atTop, ∀ᵐ p ∂posQuadMeasure, ‖F n p‖ ≤ bound p := by
    filter_upwards [hu_le] with n hn
    refine ae_of_all _ fun p ↦ ?_
    dsimp only [F, bound]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hpZ : p ∈ sheetRect Z
    · rw [indicator_of_mem hpZ]
      by_cases h1p : p ∈ sheetRect (u n) <;> by_cases h2p : p ∈ sheetRect z <;>
        simp [h1p, h2p, sq_nonneg]
    · have h1p : p ∉ sheetRect (u n) := fun h ↦ hpZ (sheetRect_mono hn h)
      have h2p : p ∉ sheetRect z := fun h ↦ hpZ (sheetRect_mono hz_le h)
      simp [hpZ, h1p, h2p]
  have hlim_ae : ∀ᵐ p ∂posQuadMeasure, Tendsto (fun n ↦ F n p) atTop (𝓝 0) := by
    have hnull : ∀ᵐ p ∂posQuadMeasure,
        p ∉ ({p : ℝ × ℝ | p.1 = (z.1 : ℝ)} ∪ {p : ℝ × ℝ | p.2 = (z.2 : ℝ)}) := by
      simp only [ae_iff, not_not]
      exact posQuadMeasure_coord_line_union_zero z
    filter_upwards [hnull] with p hp
    simp only [mem_union, Set.mem_ofPred_eq, not_or] at hp
    have hev : ∀ᶠ n in atTop,
        (sheetRect (u n)).indicator f p = (sheetRect z).indicator f p := by
      have hev1 : ∀ᶠ n in atTop,
          p.1 ∈ Ioc (0 : ℝ) ((u n).1 : ℝ) ↔ p.1 ∈ Ioc (0 : ℝ) (z.1 : ℝ) := by
        have h1' : Tendsto (fun n ↦ ((u n).1 : ℝ)) atTop (𝓝 (z.1 : ℝ)) :=
          NNReal.continuous_coe.continuousAt.tendsto.comp h1
        rcases lt_or_gt_of_ne hp.1 with hlt | hgt
        · filter_upwards [h1' (Ioi_mem_nhds hlt)] with n hn
          simp [mem_Ioc, hlt.le, hn.le]
        · filter_upwards [h1' (Iio_mem_nhds hgt)] with n hn
          simp [mem_Ioc, hgt.not_ge, hn.not_ge]
      have hev2 : ∀ᶠ n in atTop,
          p.2 ∈ Ioc (0 : ℝ) ((u n).2 : ℝ) ↔ p.2 ∈ Ioc (0 : ℝ) (z.2 : ℝ) := by
        have h2' : Tendsto (fun n ↦ ((u n).2 : ℝ)) atTop (𝓝 (z.2 : ℝ)) :=
          NNReal.continuous_coe.continuousAt.tendsto.comp h2
        rcases lt_or_gt_of_ne hp.2 with hlt | hgt
        · filter_upwards [h2' (Ioi_mem_nhds hlt)] with n hn
          simp [mem_Ioc, hlt.le, hn.le]
        · filter_upwards [h2' (Iio_mem_nhds hgt)] with n hn
          simp [mem_Ioc, hgt.not_ge, hn.not_ge]
      filter_upwards [hev1, hev2] with n hn1 hn2
      have hm : p ∈ sheetRect (u n) ↔ p ∈ sheetRect z := by
        rw [mem_sheetRect, mem_sheetRect, hn1, hn2]
      by_cases hmem : p ∈ sheetRect z
      · simp [hmem, hm.mpr hmem]
      · simp [hmem, mt hm.mp hmem]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    simp [F, hn]
  have hint_tend : Tendsto (fun n ↦ ∫ p, F n p ∂posQuadMeasure) atTop (𝓝 (0 : ℝ)) := by
    simpa using tendsto_integral_filter_of_dominated_convergence bound (.of_forall hF_meas)
      hbound_le hbound_int hlim_ae
  have hnorm_sq (n : ℕ) :
      ‖sheetRectFuncLp (u n) f - sheetRectFuncLp z f‖ ^ 2 = ∫ p, F n p ∂posQuadMeasure := by
    rw [sheetRectFuncLp_of_memLp (hf (u n)), sheetRectFuncLp_of_memLp (hf z),
      ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((hf (u n)).toLp _) ((hf z).toLp _),
      (hf (u n)).coeFn_toLp, (hf z).coeFn_toLp] with p hsub h1' h2'
    simp only [F, hsub, Pi.sub_apply, h1', h2', RCLike.inner_apply, conj_trivial, sq]
  have hsq_tend : Tendsto (fun n ↦ ‖sheetRectFuncLp (u n) f - sheetRectFuncLp z f‖ ^ 2) atTop
      (𝓝 0) := by
    simpa [hnorm_sq] using hint_tend
  have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend).congr
    (fun n ↦ Real.sqrt_sq (norm_nonneg _))
  simpa using hsqrt

/-- Localized two-parameter Wiener integral `∫_{(0, t] × (0, x]} f(s, a) B(ds, da)` in `L²(P)`.
-/
def sheetWienerInt {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 × ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsTwoParamBrownianSheet B P) (z : ℝ≥0 × ℝ≥0) (f : ℝ × ℝ → ℝ) : Lp ℝ 2 P :=
  sheetWienerLI hB (sheetRectFuncLp z f)

/-- Definitional unfolding of `sheetWienerInt`. -/
theorem sheetWienerInt_def {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsTwoParamBrownianSheet B P) (z : ℝ≥0 × ℝ≥0) (f : ℝ × ℝ → ℝ) :
    sheetWienerInt hB z f = sheetWienerLI hB (sheetRectFuncLp z f) := by rfl

@[simp]
theorem sheetWienerInt_const_one {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsTwoParamBrownianSheet B P) (z : ℝ≥0 × ℝ≥0) :
    sheetWienerInt hB z (fun _ ↦ (1 : ℝ)) = hB.toL2 z := by
  rw [sheetWienerInt_def, sheetRectFuncLp_const_one, sheetWienerLI_sheetRectIndicatorLp]

/-- `L²` inner product (Wiener itô-isometry) for `sheetWienerInt`. -/
theorem inner_sheetWienerInt {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsTwoParamBrownianSheet B P) {z₁ z₂ : ℝ≥0 × ℝ≥0} {f g : ℝ × ℝ → ℝ}
    (hf : MemLp ((sheetRect z₁).indicator f) 2 posQuadMeasure)
    (hg : MemLp ((sheetRect z₂).indicator g) 2 posQuadMeasure) :
    ⟪sheetWienerInt hB z₁ f, sheetWienerInt hB z₂ g⟫_ℝ =
      ∫ p in sheetRect z₁ ∩ sheetRect z₂, f p * g p ∂posQuadMeasure := by
  rw [sheetWienerInt_def, sheetWienerInt_def, inner_sheetWienerLI,
    sheetRectFuncLp_of_memLp hf, sheetRectFuncLp_of_memLp hg, L2.inner_def,
    ← integral_indicator (measurableSet_sheetRect z₁ |>.inter (measurableSet_sheetRect z₂))]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with p hfp hgp
  rw [hfp, hgp, RCLike.inner_apply, conj_trivial]
  by_cases h1 : p ∈ sheetRect z₁ <;> by_cases h2 : p ∈ sheetRect z₂ <;>
    simp [h1, h2, mul_comm]

/-- `L²` norm-squared (Wiener isometry) for `sheetWienerInt`. -/
theorem norm_sheetWienerInt_sq {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsTwoParamBrownianSheet B P) {z : ℝ≥0 × ℝ≥0} {f : ℝ × ℝ → ℝ}
    (hf : MemLp ((sheetRect z).indicator f) 2 posQuadMeasure) :
    ‖sheetWienerInt hB z f‖ ^ 2 = ∫ p in sheetRect z, (f p) ^ 2 ∂posQuadMeasure := by
  rw [← real_inner_self_eq_norm_sq, inner_sheetWienerInt hB hf hf, inter_self]
  simp_rw [sq]

/-- Inner product of `sheetWienerInt hB z₁ f` with `hB.toL2 z₂`. -/
theorem inner_sheetWienerInt_toL2 {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsTwoParamBrownianSheet B P) {z₁ z₂ : ℝ≥0 × ℝ≥0} {f : ℝ × ℝ → ℝ}
    (hf : MemLp ((sheetRect z₁).indicator f) 2 posQuadMeasure) :
    ⟪sheetWienerInt hB z₁ f, hB.toL2 z₂⟫_ℝ =
      ∫ p in sheetRect z₁ ∩ sheetRect z₂, f p ∂posQuadMeasure := by
  have h1 : MemLp ((sheetRect z₂).indicator fun _ ↦ (1 : ℝ)) 2 posQuadMeasure :=
    memLp_indicator_sheetRect_of_bounded z₂ aestronglyMeasurable_const (C := 1) fun _ _ ↦ by
      norm_num
  rw [← sheetWienerInt_const_one hB z₂, inner_sheetWienerInt hB hf h1]
  simp

theorem sheetWienerInt_add {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsTwoParamBrownianSheet B P) (z : ℝ≥0 × ℝ≥0) {f g : ℝ × ℝ → ℝ}
    (hf : MemLp ((sheetRect z).indicator f) 2 posQuadMeasure)
    (hg : MemLp ((sheetRect z).indicator g) 2 posQuadMeasure) :
    sheetWienerInt hB z (f + g) = sheetWienerInt hB z f + sheetWienerInt hB z g := by
  rw [sheetWienerInt_def, sheetRectFuncLp_add z hf hg, map_add]
  rfl

theorem sheetWienerInt_sub {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsTwoParamBrownianSheet B P) (z : ℝ≥0 × ℝ≥0) {f g : ℝ × ℝ → ℝ}
    (hf : MemLp ((sheetRect z).indicator f) 2 posQuadMeasure)
    (hg : MemLp ((sheetRect z).indicator g) 2 posQuadMeasure) :
    sheetWienerInt hB z (f - g) = sheetWienerInt hB z f - sheetWienerInt hB z g := by
  rw [sheetWienerInt_def, sheetRectFuncLp_sub z hf hg, map_sub]
  rfl

theorem sheetWienerInt_smul {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsTwoParamBrownianSheet B P) (z : ℝ≥0 × ℝ≥0) (c : ℝ)
    {f : ℝ × ℝ → ℝ} (hf : MemLp ((sheetRect z).indicator f) 2 posQuadMeasure) :
    sheetWienerInt hB z (c • f) = c • sheetWienerInt hB z f := by
  rw [sheetWienerInt_def, sheetRectFuncLp_smul z c hf, map_smul]
  rfl

/-- `z ↦ sheetWienerInt hB z f` is continuous into `Lp ℝ 2 P` whenever `f` is locally in `L²`. -/
theorem continuous_sheetWienerInt {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsTwoParamBrownianSheet B P) {f : ℝ × ℝ → ℝ}
    (hf : ∀ z : ℝ≥0 × ℝ≥0, MemLp ((sheetRect z).indicator f) 2 posQuadMeasure) :
    Continuous (fun z ↦ sheetWienerInt hB z f) :=
  (sheetWienerLI hB).continuous.comp (continuous_sheetRectFuncLp hf)

/-- `sheetWienerInt hB z f` lies in `closedLinearSpanOfLp hB.toL2`. -/
theorem sheetWienerInt_mem_closedLinearSpan {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 × ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsTwoParamBrownianSheet B P)
    (z : ℝ≥0 × ℝ≥0) (f : ℝ × ℝ → ℝ) :
    sheetWienerInt hB z f ∈ closedLinearSpanOfLp hB.toL2 :=
  sheetWienerLI_mem_closedLinearSpan hB (sheetRectFuncLp z f)

/-- `sheetWienerInt hB z f` lies in the closed linear span generated by `{B(s) : s ≤ Z}`
whenever `z ≤ Z`. -/
theorem sheetWienerInt_mem_closedLinearSpan_le {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 × ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsTwoParamBrownianSheet B P)
    {z Z : ℝ≥0 × ℝ≥0} (hz : z ≤ Z) (f : ℝ × ℝ → ℝ) :
    sheetWienerInt hB z f ∈
      closedLinearSpanOfLp (fun s : { s : ℝ≥0 × ℝ≥0 // s ≤ Z } ↦ hB.toL2 s.1) := by
  let L : Lp ℝ 2 posQuadMeasure →L[ℝ] Lp ℝ 2 P := (sheetWienerLI hB).toContinuousLinearMap
  let Ksub : Submodule ℝ (Lp ℝ 2 P) :=
    closedLinearSpanOfLp (fun s : { s : ℝ≥0 × ℝ≥0 // s ≤ Z } ↦ hB.toL2 s.1)
  let Kpre : Submodule ℝ (Lp ℝ 2 posQuadMeasure) := Ksub.comap L.toLinearMap
  have hK_closed : IsClosed (Kpre : Set (Lp ℝ 2 posQuadMeasure)) :=
    (isClosed_closedLinearSpanOfLp _).preimage L.continuous
  have hmem_KZ : sheetRectFuncLp z f ∈ (Submodule.span ℝ
      { x : Lp ℝ 2 posQuadMeasure | ∃ r : RectParam, rectSet r ⊆ sheetRect Z ∧
        x = rectIndicatorLp r }).topologicalClosure := by
    refine mem_topologicalClosure_span_rectIndicatorLp_of_ae_zero_outside Z ?_
    filter_upwards [sheetRectFuncLp_ae_zero_outside z f] with p hp hnotZ
    exact hp (fun hmemz ↦ hnotZ (sheetRect_mono hz hmemz))
  have hsub : Submodule.span ℝ
      { x : Lp ℝ 2 posQuadMeasure | ∃ r : RectParam, rectSet r ⊆ sheetRect Z ∧
        x = rectIndicatorLp r } ≤ Kpre := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, hr, rfl⟩
    change sheetWienerLI hB (rectIndicatorLp r) ∈ Ksub
    by_cases hdeg : r.1.1 = r.1.2.1 ∨ r.1.2.2.1 = r.1.2.2.2
    · rw [rectIndicatorLp_eq_zero_of_degenerate r hdeg, map_zero]
      exact Submodule.zero_mem _
    · obtain ⟨h1, h2⟩ := not_or.mp hdeg
      have hlt1 : r.1.1 < r.1.2.1 := lt_of_le_of_ne r.2.1 h1
      have hlt2 : r.1.2.2.1 < r.1.2.2.2 := lt_of_le_of_ne r.2.2 h2
      have hbd_in : ((r.1.2.1 : ℝ), (r.1.2.2.2 : ℝ)) ∈ rectSet r := by
        rw [mem_rectSet]
        exact ⟨⟨NNReal.coe_lt_coe.mpr hlt1, le_rfl⟩, ⟨NNReal.coe_lt_coe.mpr hlt2, le_rfl⟩⟩
      have hbd_Z := hr hbd_in
      rw [mem_sheetRect] at hbd_Z
      have h1Z : r.1.2.1 ≤ Z.1 := NNReal.coe_le_coe.mp hbd_Z.1.2
      have h2Z : r.1.2.2.2 ≤ Z.2 := NNReal.coe_le_coe.mp hbd_Z.2.2
      have hsub_Ksub (s : ℝ≥0 × ℝ≥0) (hs : s ≤ Z) : hB.toL2 s ∈ Ksub := by
        dsimp only [Ksub]
        rw [closedLinearSpanOfLp_def]
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩)
      rw [sheetWienerLI_rectIndicatorLp, sheetRectIncLp_def]
      exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
        (hsub_Ksub (r.1.2.1, r.1.2.2.2) ⟨h1Z, h2Z⟩)
        (hsub_Ksub (r.1.1, r.1.2.2.2) ⟨r.2.1.trans h1Z, h2Z⟩))
        (hsub_Ksub (r.1.2.1, r.1.2.2.1) ⟨h1Z, r.2.2.trans h2Z⟩))
        (hsub_Ksub (r.1.1, r.1.2.2.1) ⟨r.2.1.trans h1Z, r.2.2.trans h2Z⟩)
  exact Submodule.topologicalClosure_minimal _ hsub hK_closed hmem_KZ

theorem integral_sheetWienerInt_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 × ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsTwoParamBrownianSheet B P)
    (z : ℝ≥0 × ℝ≥0) (f : ℝ × ℝ → ℝ) :
    ∫ ω, (sheetWienerInt hB z f : Ω → ℝ) ω ∂P = 0 :=
  integral_sheetWienerLI_eq_zero hB (sheetRectFuncLp z f)

theorem hasGaussianLaw_sheetWienerInt {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 × ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsTwoParamBrownianSheet B P)
    (z : ℝ≥0 × ℝ≥0) (f : ℝ × ℝ → ℝ) :
    HasGaussianLaw (sheetWienerInt hB z f : Ω → ℝ) P :=
  hasGaussianLaw_sheetWienerLI hB (sheetRectFuncLp z f)

theorem isGaussianProcess_sheetWienerInt {Ω T : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 × ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsTwoParamBrownianSheet B P)
    (z : T → ℝ≥0 × ℝ≥0) (f : T → ℝ × ℝ → ℝ) :
    IsGaussianProcess (fun t ω ↦ (sheetWienerInt hB (z t) (f t) : Ω → ℝ) ω) P :=
  isGaussianProcess_sheetWienerLI hB (fun t ↦ sheetRectFuncLp (z t) (f t))

end SheetWienerIntegral

end Papers.arxiv_2407_06386
