module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel E. Hurtado, Axel Osses, Rodrigo
   Quezada, "Methods based on Radon transform for non-affine deformable image registration of
   noisy images", arXiv:2409.00037 (v1), https://arxiv.org/abs/2409.00037. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.RadonTransform.RealPlanar
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Image Domain Geometry and Forward Planar Radon Transform

This module formalizes the planar image domain $\Omega = (-a, a)^2 \subset \mathbb{R}^2$ ($a > 0$),
the sinogram measure space $S^1_+ \times \mathbb{R}$, pointwise $L^\infty$ bounds, and the
continuous linear forward planar Radon transform
$\mathcal{R} : L^2(\Omega) \to L^2(S^1_+ \times \mathbb{R})$ on canonical `Mathlib` and
`PaperLib` carriers.

## Main declarations

* `Papers.arxiv_2409_00037.squareSet`, `Papers.arxiv_2409_00037.squareOpen`,
  `Papers.arxiv_2409_00037.isBoundedLipschitzDomain_squareSet`,
  `Papers.arxiv_2409_00037.isBoundedLipschitzDomain_squareOpen`: the open square
  image domain $\Omega = (-a, a)^2 \subset \mathbb{R}^2$, with convexity, boundedness, finite
  measure, `Set.IsLipschitzDomainWith`, and `MeasureTheory.IsBoundedLipschitzDomain` regularity.
* `Papers.arxiv_2409_00037.upperSemicircle`, `Papers.arxiv_2409_00037.upperSemicircleMeasure`,
  `Papers.arxiv_2409_00037.sinogramMeasure`: upper semicircle
  $S^1 = \{(\cos\omega, \sin\omega) \mid \omega \in (0, \pi)\}$ and product sinogram measure.
* `Papers.arxiv_2409_00037.zeroExtendDomain`, `Papers.arxiv_2409_00037.domainRadonFun`,
  `Papers.arxiv_2409_00037.domainBackprojFun`: pointwise planar Radon and backprojection
  transforms with $L^\infty$ bounds.
* `Papers.arxiv_2409_00037.domainRadonL`, `Papers.arxiv_2409_00037.domainRadonL_apply_ae`,
  `Papers.arxiv_2409_00037.norm_domainRadonL_le`: bounded linear forward Radon operator
  $\mathcal{R} : L^2(\Omega) \toL[\mathbb{R}] L^2(S^1_+ \times \mathbb{R})$.

## Source correspondence

From `arXiv:2409.00037v1` (`Article.tex`, Sections 2–3):
* Section 2 & Section 3:
  `squareSet`, `squareOpen`, `isBoundedLipschitzDomain_squareSet`, `upperSemicircle`,
  `sinogramMeasure`.
* Eq. `\eqref{eq:RadonTransform}`: `domainRadonFun`, `domainBackprojFun`, `domainRadonL`,
  `domainRadonL_apply_ae`, `norm_domainRadonL_le`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_00037

open Bornology MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Square Image Domain $\Omega = (-a, a)^2 \subset \mathbb{R}^2$ -/

section ImageDomain

/-- The open square $(-a, a)^2 \subset \mathbb{R}^2$. -/
def squareSet (a : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | |x.ofLp 0| < a ∧ |x.ofLp 1| < a}

/-- Membership characterization for `squareSet`. -/
@[simp, grind =]
theorem mem_squareSet_iff (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ squareSet a ↔ |x.ofLp 0| < a ∧ |x.ofLp 1| < a :=
  Iff.rfl

/-- `squareSet a` is open in $\mathbb{R}^2$. -/
theorem isOpen_squareSet (a : ℝ) : IsOpen (squareSet a) := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ |x.ofLp 0| :=
    continuous_abs.comp (PiLp.continuous_apply 2 _ 0)
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ |x.ofLp 1| :=
    continuous_abs.comp (PiLp.continuous_apply 2 _ 1)
  exact (isOpen_lt h0 continuous_const).inter (isOpen_lt h1 continuous_const)

/-- The open square $\Omega = (-a, a)^2 \subset \mathbb{R}^2$ bundled as an `Opens` set. -/
def squareOpen (a : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨squareSet a, isOpen_squareSet a⟩

/-- Membership characterization for `squareOpen`. -/
@[simp, grind =]
theorem mem_squareOpen_iff (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ squareOpen a ↔ |x.ofLp 0| < a ∧ |x.ofLp 1| < a :=
  Iff.rfl

/-- `squareSet a` is convex. -/
theorem convex_squareSet (a : ℝ) : Convex ℝ (squareSet a) := by
  intro x hx y hy u v hu hv huv
  rw [mem_squareSet_iff] at hx hy ⊢
  refine ⟨?_, ?_⟩
  · calc |(u • x + v • y).ofLp 0|
        = |u * x.ofLp 0 + v * y.ofLp 0| := by simp
      _ ≤ |u * x.ofLp 0| + |v * y.ofLp 0| := abs_add_le _ _
      _ = u * |x.ofLp 0| + v * |y.ofLp 0| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
      _ < u * a + v * a := by
          rcases eq_or_lt_of_le hu with rfl | hu'
          · rw [zero_add] at huv
            subst huv
            simpa using hy.1
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.1 hu')
              (mul_le_mul_of_nonneg_left hy.1.le hv)
      _ = a := by linear_combination a * huv
  · calc |(u • x + v • y).ofLp 1|
        = |u * x.ofLp 1 + v * y.ofLp 1| := by simp
      _ ≤ |u * x.ofLp 1| + |v * y.ofLp 1| := abs_add_le _ _
      _ = u * |x.ofLp 1| + v * |y.ofLp 1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
      _ < u * a + v * a := by
          rcases eq_or_lt_of_le hu with rfl | hu'
          · rw [zero_add] at huv
            subst huv
            simpa using hy.2
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2 hu')
              (mul_le_mul_of_nonneg_left hy.2.le hv)
      _ = a := by linear_combination a * huv

/-- For $a > 0$, `squareSet a` is nonempty (it contains the origin). -/
theorem nonempty_squareSet {a : ℝ} (ha : 0 < a) : (squareSet a).Nonempty :=
  ⟨0, by simp [ha]⟩

/-- For $a > 0$, `squareSet a` is contained in `Metric.ball 0 (2 * a)`. -/
theorem squareSet_subset_ball {a : ℝ} (ha : 0 < a) :
    squareSet a ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * a) := by
  intro x hx
  rw [mem_squareSet_iff] at hx
  rw [Metric.mem_ball, dist_zero_right]
  have hlt2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right hlt2 ha)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  have hsq : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 ≤ (Real.sqrt 2 * a) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [abs_nonneg (x.ofLp 0), abs_nonneg (x.ofLp 1),
      sq_abs (x.ofLp 0), sq_abs (x.ofLp 1)]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

/-- For $a > 0$, `squareSet a` is bounded. -/
theorem isBounded_squareSet {a : ℝ} (ha : 0 < a) : IsBounded (squareSet a) :=
  Metric.isBounded_ball.subset (squareSet_subset_ball ha)

/-- For $a > 0$, `squareSet a` has finite Lebesgue measure. -/
theorem volume_squareSet_lt_top {a : ℝ} (ha : 0 < a) :
    volume (squareSet a) < ⊤ :=
  (measure_mono (squareSet_subset_ball ha)).trans_lt measure_ball_lt_top

/-- Restricted volume on `squareOpen a` ($a > 0$) is a finite measure. -/
theorem isFiniteMeasure_volume_restrict_squareOpen {a : ℝ} (ha : 0 < a) :
    IsFiniteMeasure (volume.restrict (squareOpen a : Set (EuclideanSpace ℝ (Fin 2)))) :=
  ⟨by simpa [squareOpen] using volume_squareSet_lt_top ha⟩

/-- For $a > 0$, `squareSet a` maps under `TauCeti.PDE.euclideanSplitEquiv` to a uniform Lipschitz
domain `Set.IsLipschitzDomainWith L`. -/
theorem exists_isLipschitzDomainWith_image_squareSet {a : ℝ} (ha : 0 < a) :
    ∃ L : ℝ≥0,
      (TauCeti.PDE.euclideanSplitEquiv (d := 2) (by decide) '' squareSet a).IsLipschitzDomainWith
        L :=
  (convex_squareSet a).exists_isLipschitzDomainWith_image_of_isBounded
    (isOpen_squareSet a) (isBounded_squareSet ha)
    (TauCeti.PDE.euclideanSplitEquiv (d := 2) (by decide)).toAffineIsometryEquiv

private theorem isBoundedLipschitzDomain_of_isLipschitzDomainWith_image {d : ℕ} (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {L : ℝ≥0} (hbdd : Bornology.IsBounded Ω)
    (hLD : (TauCeti.PDE.euclideanSplitEquiv hd '' Ω).IsLipschitzDomainWith L) :
    MeasureTheory.IsBoundedLipschitzDomain Ω := by
  let g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
    (TauCeti.PDE.euclideanSplitEquiv hd).toAffineIsometryEquiv
  have hLD' : (g '' Ω).IsLipschitzDomainWith L := hLD
  obtain ⟨hopen, hat⟩ := (Set.isLipschitzDomainWith_image_iff g).mp hLD'
  let M : ℝ := (L : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  have hLM : (L : ℝ) ≤ M := by
    dsimp only [M]
    linarith
  rw [isBoundedLipschitzDomain_iff]
  refine ⟨hbdd, ?_⟩
  by_cases hfr : (frontier Ω).Nonempty
  · choose e φ a b hep hchart using fun p : frontier Ω ↦
      (Set.isLipschitzDomainAtWith_iff Ω L p.1).mp (hat p.1 p.2)
    have ha_pos : ∀ p : frontier Ω, 0 < a p := fun p ↦ (hchart p).toIsLipschitzChart.height_pos
    have hb_pos : ∀ p : frontier Ω, 0 < b p := fun p ↦ (hchart p).toIsLipschitzChart.radius_pos
    let U : frontier Ω → Set (EuclideanSpace ℝ (Fin d)) :=
      fun p ↦ e p ⁻¹' TauCeti.normalCylinder (a p / 2) (b p / 2)
    have hU_open : ∀ p : frontier Ω, IsOpen (U p) := fun p ↦
      (TauCeti.isOpen_normalCylinder (a p / 2) (b p / 2)).preimage (e p).continuous
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
    have hK : IsCompact (frontier Ω) :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).of_isClosed_subset isClosed_frontier
        (frontier_subset_closure.trans (closure_minimal hR isClosed_closedBall))
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU_open fun z hz ↦
      mem_iUnion.mpr ⟨⟨z, hz⟩, by
        change e ⟨z, hz⟩ z ∈ TauCeti.normalCylinder (a ⟨z, hz⟩ / 2) (b ⟨z, hz⟩ / 2)
        rw [hep ⟨z, hz⟩]
        exact TauCeti.zero_mem_normalCylinder (half_pos (ha_pos _)) (half_pos (hb_pos _))⟩
    have ht_ne : t.Nonempty := by
      obtain ⟨z₀, hz₀⟩ := hfr
      obtain ⟨p₀, hp₀, _⟩ := mem_iUnion₂.mp (ht hz₀)
      exact ⟨p₀, hp₀⟩
    let rp : frontier Ω → ℝ := fun p ↦ min (b p / 2) (a p / (2 * (2 * M + 2)))
    have hrp_pos : ∀ p : frontier Ω, 0 < rp p := fun p ↦
      lt_min (half_pos (hb_pos p)) (div_pos (ha_pos p) (by positivity))
    let r₀ : ℝ := t.inf' ht_ne rp
    have hr₀_pos : 0 < r₀ := (Finset.lt_inf'_iff ht_ne).mpr fun p _ ↦ hrp_pos p
    refine ⟨r₀, M, hasLipschitzBoundary_iff.mpr ⟨hd, hr₀_pos, hM_pos, hopen, fun z hz ↦ ?_⟩⟩
    obtain ⟨p, hpt, hzU⟩ := mem_iUnion₂.mp (ht hz)
    have hr₀_le : r₀ ≤ rp p := Finset.inf'_le rp hpt
    have hr₀_b : r₀ ≤ b p / 2 := hr₀_le.trans (min_le_left _ _)
    have hr₀_a : (2 * M + 2) * r₀ ≤ a p / 2 := by
      have h1 : r₀ ≤ a p / (2 * (2 * M + 2)) := hr₀_le.trans (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * M + 2)
      have hne : (2 * M + 2 : ℝ) ≠ 0 := by positivity
      calc (2 * M + 2) * r₀
          ≤ (2 * M + 2) * (a p / (2 * (2 * M + 2))) := h2
        _ = a p / 2 := by field_simp
    let w₀ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) := e p z
    have hw₀_half : w₀ ∈ TauCeti.normalCylinder (a p / 2) (b p / 2) := hzU
    have hw₀_full : w₀ ∈ TauCeti.normalCylinder (a p) (b p) :=
      TauCeti.normalCylinder_mono (half_le_self (ha_pos p).le) (half_le_self (hb_pos p).le)
        hw₀_half
    rw [TauCeti.mem_normalCylinder] at hw₀_half
    have hw₀_eq : w₀.fst = φ p w₀.snd :=
      (hchart p).toIsLipschitzChart.fst_apply_eq_of_mem_frontier hz hw₀_full
    let C : BoundaryGraphChart d :=
      { center := z
        rotation := (e p).linearIsometryEquiv.trans (TauCeti.PDE.euclideanSplitEquiv hd).symm
        profile := fun y' ↦ φ p (w₀.snd + y') - w₀.fst }
    have he_from : ∀ y : EuclideanSpace ℝ (Fin d),
        e p (C.fromCoord y) = w₀ + TauCeti.PDE.euclideanSplitEquiv hd y := fun y ↦ by
      have hvsub : e p (C.fromCoord y) - e p z =
          (e p).linearIsometryEquiv (C.fromCoord y - z) :=
        ((e p).map_vsub (C.fromCoord y) z).symm
      have hdiff : C.fromCoord y - z =
          (e p).linearIsometryEquiv.symm (TauCeti.PDE.euclideanSplitEquiv hd y) := by
        rw [BoundaryGraphChart.fromCoord_apply, add_sub_cancel_left]
        rfl
      rw [hdiff, LinearIsometryEquiv.apply_symm_apply] at hvsub
      exact sub_eq_iff_eq_add'.mp hvsub
    have hcyl_in : ∀ y ∈ boundaryCylinder d r₀ M,
        e p (C.fromCoord y) ∈ TauCeti.normalCylinder (a p) (b p) := fun y hy ↦ by
      obtain ⟨hty, hvy⟩ := mem_boundaryCylinder.mp hy
      rw [abs_lt] at hvy
      rw [he_from y, TauCeti.mem_normalCylinder, WithLp.add_fst, WithLp.add_snd,
        TauCeti.PDE.fst_euclideanSplitEquiv, TauCeti.PDE.snd_euclideanSplitEquiv]
      refine ⟨by linarith [hw₀_half.1], by linarith [hw₀_half.2.1], ?_⟩
      calc ‖w₀.snd + tangentialCoord y‖
          ≤ ‖w₀.snd‖ + ‖tangentialCoord y‖ := norm_add_le _ _
        _ < b p / 2 + b p / 2 := add_lt_add_of_lt_of_le hw₀_half.2.2 (hty.le.trans hr₀_b)
        _ = b p := add_halves (b p)
    refine ⟨C, rfl, by simp [C, hw₀_eq], fun y₁' y₂' ↦ ?_, ?_⟩
    · have hlip := (hchart p).lipschitzWith.dist_le_mul (w₀.snd + y₁') (w₀.snd + y₂')
      rw [Real.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub] at hlip
      have hsub : C.profile y₁' - C.profile y₂' = φ p (w₀.snd + y₁') - φ p (w₀.snd + y₂') := by
        dsimp only [C]
        ring
      rw [hsub]
      exact hlip.trans (mul_le_mul_of_nonneg_right hLM (norm_nonneg _))
    · rw [BoundaryGraphChart.matchesCylinder_iff]
      refine ⟨Set.ext fun y ↦ ?_, Set.ext fun y ↦ ?_⟩
      · simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq]
        refine ⟨fun ⟨hyΩ, hyC⟩ ↦ ⟨hyC, ?_⟩, fun ⟨hyC, hlt⟩ ↦ ⟨?_, hyC⟩⟩
        · have hm := ((hchart p).mem_iff (hcyl_in y hyC)).mp hyΩ
          rw [he_from y, WithLp.add_fst, WithLp.add_snd, TauCeti.PDE.fst_euclideanSplitEquiv,
            TauCeti.PDE.snd_euclideanSplitEquiv] at hm
          dsimp only [C]
          linarith
        · refine ((hchart p).mem_iff (hcyl_in y hyC)).mpr ?_
          rw [he_from y, WithLp.add_fst, WithLp.add_snd, TauCeti.PDE.fst_euclideanSplitEquiv,
            TauCeti.PDE.snd_euclideanSplitEquiv]
          dsimp only [C] at hlt
          linarith
      · simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq]
        refine ⟨fun ⟨hyfr, hyC⟩ ↦ ⟨hyC, ?_⟩, fun ⟨hyC, heq⟩ ↦ ⟨?_, hyC⟩⟩
        · have hm :=
            (hchart p).toIsLipschitzChart.fst_apply_eq_of_mem_frontier hyfr (hcyl_in y hyC)
          rw [he_from y, WithLp.add_fst, WithLp.add_snd, TauCeti.PDE.fst_euclideanSplitEquiv,
            TauCeti.PDE.snd_euclideanSplitEquiv] at hm
          dsimp only [C]
          linarith
        · have hmem : e p (C.fromCoord y) ∈
              {x | x.fst = φ p x.snd} ∩ TauCeti.normalCylinder (a p) (b p) := by
            refine ⟨?_, hcyl_in y hyC⟩
            rw [mem_ofPred_eq, he_from y, WithLp.add_fst, WithLp.add_snd,
              TauCeti.PDE.fst_euclideanSplitEquiv, TauCeti.PDE.snd_euclideanSplitEquiv]
            dsimp only [C] at heq
            linarith
          rw [← (hchart p).toIsLipschitzChart.image_frontier_inter_normalCylinder] at hmem
          exact (e p).injective.mem_set_image.mp hmem.1
  · rw [Set.not_nonempty_iff_eq_empty] at hfr
    exact ⟨1, M, hasLipschitzBoundary_iff.mpr
      ⟨hd, zero_lt_one, hM_pos, hopen, fun z hz ↦ by simp [hfr] at hz⟩⟩

/-- For $a > 0$, `squareSet a` is a bounded Lipschitz domain
(`MeasureTheory.IsBoundedLipschitzDomain`). -/
theorem isBoundedLipschitzDomain_squareSet {a : ℝ} (ha : 0 < a) :
    MeasureTheory.IsBoundedLipschitzDomain (squareSet a) := by
  obtain ⟨L, hL⟩ := exists_isLipschitzDomainWith_image_squareSet ha
  exact isBoundedLipschitzDomain_of_isLipschitzDomainWith_image (by decide)
    (isBounded_squareSet ha) hL

/-- For $a > 0$, the bundled open square domain `squareOpen a` is a bounded Lipschitz domain. -/
theorem isBoundedLipschitzDomain_squareOpen {a : ℝ} (ha : 0 < a) :
    MeasureTheory.IsBoundedLipschitzDomain
      (squareOpen a : Set (EuclideanSpace ℝ (Fin 2))) :=
  isBoundedLipschitzDomain_squareSet ha

end ImageDomain

/-! ### 2. Sinogram Measure Space and Pointwise / $L^\infty$ Radon Bounds -/

section PlanarRadonPointwise

/-- The open upper semicircle
$S^1_+ = \{\xi_\omega = (\cos\omega, \sin\omega) \mid \omega \in (0, \pi)\}$ inside
$\mathbb{S}^1$. -/
def upperSemicircle : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  {ω | 0 < ω.1.ofLp 1}

/-- `upperSemicircle` is open in $\mathbb{S}^1$. -/
theorem isOpen_upperSemicircle : IsOpen upperSemicircle :=
  isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val)

/-- `upperSemicircle` is measurable in $\mathbb{S}^1$. -/
theorem measurableSet_upperSemicircle : MeasurableSet upperSemicircle :=
  isOpen_upperSemicircle.measurableSet

/-- The surface measure on the upper semicircle $S^1_+$. -/
noncomputable def upperSemicircleMeasure :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))).restrict upperSemicircle

/-- Unfolding of `upperSemicircleMeasure`. -/
theorem upperSemicircleMeasure_def :
    upperSemicircleMeasure =
      (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))).restrict upperSemicircle :=
  rfl

/-- The total measure of `upperSemicircleMeasure` is at most $2\pi$. -/
theorem upperSemicircleMeasure_univ_le :
    upperSemicircleMeasure Set.univ ≤ ENNReal.ofReal (2 * Real.pi) := by
  rw [upperSemicircleMeasure, Measure.restrict_apply_univ]
  calc Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))) upperSemicircle
      ≤ Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))) Set.univ :=
        measure_mono (Set.subset_univ _)
    _ = ENNReal.ofReal (2 * Real.pi) := toSphere_volume_two_univ

/-- `upperSemicircleMeasure` is a finite measure. -/
instance instIsFiniteMeasureUpperSemicircleMeasure : IsFiniteMeasure upperSemicircleMeasure :=
  ⟨upperSemicircleMeasure_univ_le.trans_lt ENNReal.ofReal_lt_top⟩

/-- The canonical product sinogram measure $\sigma_+ \otimes \mathrm{vol}$ on
$S^1_+ \times \mathbb{R}$. -/
noncomputable def sinogramMeasure :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ) :=
  upperSemicircleMeasure.prod volume

/-- Unfolding of `sinogramMeasure`. -/
theorem sinogramMeasure_def :
    sinogramMeasure = upperSemicircleMeasure.prod volume :=
  rfl

instance instSigmaFiniteSinogramMeasure : SigmaFinite sinogramMeasure := by
  rw [sinogramMeasure]
  infer_instance

/-- Zero extension of a function $f : \mathbb{R}^2 \to \mathbb{R}$ outside $\Omega$. -/
noncomputable def zeroExtendDomain (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  (Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator f

/-- Unfolding of `zeroExtendDomain`. -/
theorem zeroExtendDomain_def (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    zeroExtendDomain Ω f = (Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator f :=
  rfl

/-- Pointwise planar Radon transform of $f$ supported on $\Omega$:
$\mathcal{R}(f)[\omega, s] =
  \int_{\mathbb{R}} \mathbf{1}_\Omega(s\omega + t\omega^\perp) f(s\omega + t\omega^\perp)\,dt$. -/
noncomputable def domainRadonFun (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) : ℝ :=
  realRadonTransform (zeroExtendDomain Ω f) ω s

/-- Unfolding of `domainRadonFun`. -/
theorem domainRadonFun_apply (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) :
    domainRadonFun Ω f ω s = realRadonTransform (zeroExtendDomain Ω f) ω s :=
  rfl

/-- Pointwise backprojection (adjoint Radon transform) on $S^1_+$:
$\mathcal{R}^\#(g)[x] = \int_{S^1_+} g(\omega, \langle x, \omega \rangle)\,d\sigma_+(\omega)$. -/
noncomputable def domainBackprojFun
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
    g ω ⟪x, ω.1⟫_ℝ ∂upperSemicircleMeasure

/-- Unfolding of `domainBackprojFun`. -/
theorem domainBackprojFun_apply
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    domainBackprojFun g x =
      ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        g ω ⟪x, ω.1⟫_ℝ ∂upperSemicircleMeasure :=
  rfl

/-- If $\Omega \subseteq \text{ball } 0\ R_0$ ($R_0 > 0$) and $s\omega + t\omega^\perp \in \Omega$,
then $|s| < R_0$ and $|t| < R_0$. -/
theorem abs_lt_of_planarFrameEquiv_mem_ball {R₀ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {s t : ℝ}
    (hmem : s • ω.1 + t • perpUnit2 ω.1 ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    |s| < R₀ ∧ |t| < R₀ := by
  have hb := hΩ hmem
  rw [Metric.mem_ball, dist_zero_right] at hb
  have hω : ‖ω.1‖ = 1 := by simp
  have hperp : ‖perpUnit2 ω.1‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h1 : ‖ω.1‖ ^ 2 = 1 := by
      rw [hω]
      norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simp only [perpUnit2_ofLp_zero, perpUnit2_ofLp_one, Real.norm_eq_abs, sq_abs] at h1 ⊢
    linarith
  have horth : ⟪s • ω.1, t • perpUnit2 ω.1⟫_ℝ = 0 := by
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_perpUnit2_right,
      mul_zero, mul_zero]
  have hpyth : s ^ 2 + t ^ 2 = ‖s • ω.1 + t • perpUnit2 ω.1‖ ^ 2 := by
    rw [norm_add_sq_real, horth, norm_smul, norm_smul, hω, hperp, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  have hR₀ : 0 < R₀ := lt_of_le_of_lt (norm_nonneg _) hb
  have hlt : s ^ 2 + t ^ 2 < R₀ ^ 2 := by
    rw [hpyth]
    exact pow_lt_pow_left₀ hb (norm_nonneg _) two_ne_zero
  refine ⟨?_, ?_⟩
  · nlinarith [sq_nonneg s, sq_nonneg t, sq_abs s]
  · nlinarith [sq_nonneg s, sq_nonneg t, sq_abs t]

/-- Pointwise $L^\infty$ bound on `domainRadonFun` for bounded
$\Omega \subseteq \text{ball } 0\ R_0$. -/
theorem abs_domainRadonFun_le_of_bdd {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |f x| ≤ M)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) :
    |domainRadonFun Ω f ω s| ≤ 2 * R₀ * M := by
  rw [domainRadonFun, realRadonTransform_apply]
  have hdom : ∀ t : ℝ,
      |zeroExtendDomain Ω f (s • ω.1 + t • perpUnit2 ω.1)| ≤
        (Set.Ioo (-R₀) R₀).indicator (fun _ ↦ M) t := by
    intro t
    by_cases hmem : s • ω.1 + t • perpUnit2 ω.1 ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    · have ht := (abs_lt_of_planarFrameEquiv_mem_ball hΩ ω hmem).2
      rw [zeroExtendDomain, Set.indicator_of_mem hmem,
        Set.indicator_of_mem (Set.mem_Ioo.mpr (abs_lt.mp ht))]
      exact hf _ hmem
    · rw [zeroExtendDomain, Set.indicator_of_notMem hmem, abs_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ hM) t
  have hint : Integrable ((Set.Ioo (-R₀) R₀).indicator (fun _ : ℝ ↦ M)) volume :=
    (integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo
  calc |∫ t : ℝ, zeroExtendDomain Ω f (s • ω.1 + t • perpUnit2 ω.1)|
      ≤ ∫ t : ℝ, |zeroExtendDomain Ω f (s • ω.1 + t • perpUnit2 ω.1)| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm
            (f := fun t : ℝ ↦ zeroExtendDomain Ω f (s • ω.1 + t • perpUnit2 ω.1))
    _ ≤ ∫ t : ℝ, (Set.Ioo (-R₀) R₀).indicator (fun _ ↦ M) t :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hint
          (Filter.Eventually.of_forall hdom)
    _ = 2 * R₀ * M := by
        rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
          Measure.real_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith), mul_comm]
        ring

/-- For $|s| \ge R_0$ with $\Omega \subseteq \text{ball } 0\ R_0$, `domainRadonFun Ω f ω s = 0`. -/
theorem domainRadonFun_eq_zero_of_abs_ge {R₀ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {s : ℝ} (hs : R₀ ≤ |s|) :
    domainRadonFun Ω f ω s = 0 := by
  rw [domainRadonFun, realRadonTransform_apply]
  have hzero : ∀ t : ℝ, zeroExtendDomain Ω f (s • ω.1 + t • perpUnit2 ω.1) = 0 := by
    intro t
    rw [zeroExtendDomain]
    refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
    exact not_lt.mpr hs (abs_lt_of_planarFrameEquiv_mem_ball hΩ ω hmem).1
  simp [hzero]

/-- Pointwise $L^\infty$ bound on `domainBackprojFun` for bounded $g$. -/
theorem abs_domainBackprojFun_le_of_bdd
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ ω s, |g ω s| ≤ M) (x : EuclideanSpace ℝ (Fin 2)) :
    |domainBackprojFun g x| ≤ 2 * Real.pi * M := by
  rw [domainBackprojFun]
  calc |∫ ω, g ω ⟪x, ω.1⟫_ℝ ∂upperSemicircleMeasure|
      ≤ ∫ ω, |g ω ⟪x, ω.1⟫_ℝ| ∂upperSemicircleMeasure := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm
            (f := fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ g ω ⟪x, ω.1⟫_ℝ)
    _ ≤ ∫ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, M ∂upperSemicircleMeasure :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (integrable_const M) (Filter.Eventually.of_forall fun ω ↦ hg ω _)
    _ = upperSemicircleMeasure.real Set.univ * M := by
        rw [integral_const, Measure.real_def, smul_eq_mul]
    _ ≤ 2 * Real.pi * M := by
        refine mul_le_mul_of_nonneg_right ?_ hM
        rw [Measure.real_def]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top upperSemicircleMeasure_univ_le).trans_eq
          (ENNReal.toReal_ofReal Real.two_pi_pos.le)

/-- Boundedness of the composition $\mathcal{R}^\#(\mathcal{R} f)$ in $L^\infty(\Omega)$ on
$\Omega \subseteq \text{ball } 0\ R_0$. -/
theorem abs_domainBackprojFun_domainRadonFun_le_of_bdd {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |f x| ≤ M)
    (x : EuclideanSpace ℝ (Fin 2)) :
    |domainBackprojFun (domainRadonFun Ω f) x| ≤ 4 * Real.pi * R₀ * M := by
  calc |domainBackprojFun (domainRadonFun Ω f) x|
      ≤ 2 * Real.pi * (2 * R₀ * M) :=
        abs_domainBackprojFun_le_of_bdd (by positivity)
          (abs_domainRadonFun_le_of_bdd hR₀ hΩ hM hf) x
    _ = 4 * Real.pi * R₀ * M := by ring

end PlanarRadonPointwise

/-! ### 3. Bounded Linear Forward Radon Transform on $L^2(\Omega)$ -/

section PlanarRadonForward

/-- `zeroExtendDomain Ω f` is `AEStronglyMeasurable` with respect to `volume`. -/
theorem aestronglyMeasurable_zeroExtendDomain
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    AEStronglyMeasurable (zeroExtendDomain Ω f) volume := by
  have hf := Lp.aestronglyMeasurable f
  refine ⟨(Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator (hf.mk f),
    hf.stronglyMeasurable_mk.indicator Ω.isOpen.measurableSet, ?_⟩
  have hae := (ae_restrict_iff' Ω.isOpen.measurableSet).mp hf.ae_eq_mk
  refine hae.mono fun x hx ↦ ?_
  by_cases hmem : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  · simp [zeroExtendDomain, Set.indicator_of_mem hmem, hx hmem]
  · simp [zeroExtendDomain, Set.indicator_of_notMem hmem]

/-- Helper: `ENNReal.ofReal (|x| ^ 2) = ENNReal.ofReal |x| ^ (2 : ℝ)`. -/
private lemma ofReal_abs_sq_eq_rpow (x : ℝ) :
    ENNReal.ofReal (|x| ^ 2) = ENNReal.ofReal |x| ^ (2 : ℝ) := by
  rw [sq, ENNReal.ofReal_mul (abs_nonneg x), ← sq, ENNReal.rpow_two]

/-- Slice a.e. equality of `realRadonTransform` along a fixed angle `ω` when `f =ᵐ[volume] g`. -/
private lemma ae_realRadonTransform_slice_congr {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hfg : f =ᵐ[volume] g) (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    realRadonTransform f ω =ᵐ[volume] realRadonTransform g ω := by
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hfg
  let indN : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := N.indicator 1
  have hindN : Measurable indN := measurable_const.indicator hN_meas
  have hm : Measurable (fun s : ℝ ↦ ∫⁻ t : ℝ, indN (s • ω.1 + t • perpUnit2 ω.1)) :=
    (hindN.comp ((measurable_fst.smul_const ω.1).add
      (measurable_snd.smul_const (perpUnit2 ω.1)))).lintegral_prod_right'
  have hzero : ∫⁻ s : ℝ, (∫⁻ t : ℝ, indN (s • ω.1 + t • perpUnit2 ω.1)) = 0 := by
    have hm' : Measurable (fun q : ℝ × ℝ ↦ indN (planarFrameEquiv ω q)) :=
      hindN.comp (planarFrameEquiv ω).measurable
    change ∫⁻ s : ℝ, (∫⁻ t : ℝ, indN (planarFrameEquiv ω (s, t))) = 0
    rw [← lintegral_prod _ hm'.aemeasurable,
      (measurePreserving_planarFrameEquiv ω).lintegral_comp_emb
        (planarFrameEquiv ω).measurableEmbedding indN, lintegral_indicator_one hN_meas, hN_zero]
  refine ((lintegral_eq_zero_iff hm).mp hzero).mono fun s hs ↦ ?_
  have h_ae_t := (lintegral_eq_zero_iff (hindN.comp
    (measurable_const.add (measurable_id.smul_const (perpUnit2 ω.1))))).mp hs
  rw [realRadonTransform_apply, realRadonTransform_apply]
  exact integral_congr_ae (h_ae_t.mono fun t ht ↦ by_contra fun hne ↦ by
    simp [indN, Set.indicator_of_mem (hN_sub hne)] at ht)

/-- Squared `lintegral` bound for `domainRadonFun` on $L^2(\Omega)$ when
$\Omega \subseteq \text{ball } 0\ R_0$. -/
private lemma lintegral_sq_domainRadonFun_le {R₀ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    (∫⁻ p, ENNReal.ofReal (|domainRadonFun Ω f p.1 p.2| ^ 2) ∂sinogramMeasure) ≤
      ENNReal.ofReal (4 * Real.pi * R₀) *
        (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ENNReal.ofReal (|f x| ^ 2)) := by
  let f₀ : EuclideanSpace ℝ (Fin 2) → ℝ := zeroExtendDomain Ω f
  have hf₀_ae : AEStronglyMeasurable f₀ volume := aestronglyMeasurable_zeroExtendDomain Ω f
  let f₁ := hf₀_ae.mk f₀
  have hf₁_m : Measurable f₁ := hf₀_ae.stronglyMeasurable_mk.measurable
  have hconj : Real.HolderConjugate 2 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  let indI : ℝ → ℝ≥0∞ := (Set.Ioo (-R₀) R₀).indicator 1
  have hindI : Measurable indI := measurable_const.indicator measurableSet_Ioo
  have hindI_sq : (∫⁻ t : ℝ, indI t ^ (2 : ℝ)) = ENNReal.ofReal (2 * R₀) := by
    have hsq : ∀ t : ℝ, indI t ^ (2 : ℝ) = indI t := fun t ↦ by
      by_cases ht : t ∈ Set.Ioo (-R₀) R₀
      · simp [indI, ht]
      · simp [indI, ht]
    simp_rw [hsq, indI]
    rw [lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo]
    congr 1
    ring
  have hslice : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∫⁻ s : ℝ, ENNReal.ofReal (|domainRadonFun Ω f ω s| ^ 2)) ≤
        ENNReal.ofReal (2 * R₀) *
          (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ENNReal.ofReal (|f x| ^ 2)) := by
    intro ω
    have hae_rad : domainRadonFun Ω f ω =ᵐ[volume]
        realRadonTransform ((Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator f₁) ω := by
      have hae_ind : f₀ =ᵐ[volume] (Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator f₁ := by
        refine hf₀_ae.ae_eq_mk.mono fun x hx ↦ ?_
        by_cases hmem : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
        · dsimp only [f₁] at hx ⊢
          simp only [f₀, zeroExtendDomain, Set.indicator_of_mem hmem] at hx ⊢
          exact hx
        · simp [f₀, zeroExtendDomain, Set.indicator_of_notMem hmem]
      exact ae_realRadonTransform_slice_congr hae_ind ω
    let gω : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal |f₁ (planarFrameEquiv ω p)|
    have hgω_m : Measurable gω :=
      (hf₁_m.comp (planarFrameEquiv ω).measurable).norm.ennreal_ofReal
    have hpt : ∀ s : ℝ,
        ENNReal.ofReal (|realRadonTransform
          ((Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator f₁) ω s| ^ 2) ≤
          ENNReal.ofReal (2 * R₀) *
            ∫⁻ t : ℝ, ENNReal.ofReal (|f₁ (planarFrameEquiv ω (s, t))| ^ 2) := by
      intro s
      have habs : ENNReal.ofReal
          |realRadonTransform ((Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator f₁) ω s| ≤
          ∫⁻ t : ℝ, indI t * gω (s, t) := by
        rw [realRadonTransform_apply, ← Real.eNorm_eq_ofReal_abs]
        calc ‖∫ t : ℝ, (Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator f₁
              (s • ω.1 + t • perpUnit2 ω.1)‖ₑ
            ≤ ∫⁻ t : ℝ, ‖(Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator f₁
                (s • ω.1 + t • perpUnit2 ω.1)‖ₑ :=
              eNorm_integral_le_lintegral_eNorm _
          _ ≤ ∫⁻ t : ℝ, indI t * gω (s, t) := by
              refine lintegral_mono fun t ↦ ?_
              rw [Real.eNorm_eq_ofReal_abs]
              change ENNReal.ofReal
                |(Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator f₁ (s • ω.1 + t • perpUnit2 ω.1)| ≤
                indI t * ENNReal.ofReal |f₁ (planarFrameEquiv ω (s, t))|
              have hfeq : planarFrameEquiv ω (s, t) = s • ω.1 + t • perpUnit2 ω.1 := rfl
              rw [hfeq]
              by_cases hmem : s • ω.1 + t • perpUnit2 ω.1 ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
              · have ht := (abs_lt_of_planarFrameEquiv_mem_ball hΩ ω hmem).2
                simp [indI, Set.indicator_of_mem hmem,
                  Set.indicator_of_mem (Set.mem_Ioo.mpr (abs_lt.mp ht))]
              · simp [Set.indicator_of_notMem hmem]
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hindI.aemeasurable
        (hgω_m.comp
          (measurable_const.prodMk measurable_id : Measurable fun t : ℝ ↦ (s, t))).aemeasurable
      rw [hindI_sq] at hhold
      rw [ofReal_abs_sq_eq_rpow]
      calc (ENNReal.ofReal
              |realRadonTransform ((Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator f₁) ω s|) ^
              (2 : ℝ)
          ≤ (∫⁻ t : ℝ, indI t * gω (s, t)) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow habs (by norm_num)
        _ ≤ (ENNReal.ofReal (2 * R₀) ^ (1 / 2 : ℝ) *
              (∫⁻ t : ℝ, gω (s, t) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow hhold (by norm_num)
        _ = ENNReal.ofReal (2 * R₀) * ∫⁻ t : ℝ, gω (s, t) ^ (2 : ℝ) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
              ← ENNReal.rpow_mul]
            norm_num
        _ = ENNReal.ofReal (2 * R₀) *
              ∫⁻ t : ℝ, ENNReal.ofReal (|f₁ (planarFrameEquiv ω (s, t))| ^ 2) := by
            congr 1
            refine lintegral_congr fun t ↦ ?_
            exact (ofReal_abs_sq_eq_rpow _).symm
    have hprod_m : Measurable
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (|f₁ (planarFrameEquiv ω p)| ^ 2)) :=
      ((hf₁_m.comp (planarFrameEquiv ω).measurable).norm.pow_const 2).ennreal_ofReal
    have hae_sq : (fun s : ℝ ↦ ENNReal.ofReal (|domainRadonFun Ω f ω s| ^ 2)) =ᵐ[volume]
        fun s : ℝ ↦ ENNReal.ofReal
          (|realRadonTransform ((Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator f₁) ω s| ^ 2) :=
      hae_rad.mono fun s hs ↦ by
        dsimp only
        rw [hs]
    calc (∫⁻ s : ℝ, ENNReal.ofReal (|domainRadonFun Ω f ω s| ^ 2))
        = ∫⁻ s : ℝ, ENNReal.ofReal (|realRadonTransform
            ((Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator f₁) ω s| ^ 2) :=
          lintegral_congr_ae hae_sq
      _ ≤ ∫⁻ s : ℝ, ENNReal.ofReal (2 * R₀) *
            ∫⁻ t : ℝ, ENNReal.ofReal (|f₁ (planarFrameEquiv ω (s, t))| ^ 2) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (2 * R₀) *
            ∫⁻ s : ℝ, (∫⁻ t : ℝ, ENNReal.ofReal (|f₁ (planarFrameEquiv ω (s, t))| ^ 2)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (2 * R₀) *
            ∫⁻ p : ℝ × ℝ,
              ENNReal.ofReal (|f₁ (planarFrameEquiv ω p)| ^ 2) ∂(volume.prod volume) := by
          congr 1
          exact (lintegral_prod _ hprod_m.aemeasurable).symm
      _ = ENNReal.ofReal (2 * R₀) *
            ∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (|f₁ x| ^ 2) := by
          rw [(measurePreserving_planarFrameEquiv ω).lintegral_comp_emb
            (planarFrameEquiv ω).measurableEmbedding
            (fun x ↦ ENNReal.ofReal (|f₁ x| ^ 2))]
      _ = ENNReal.ofReal (2 * R₀) *
            ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ENNReal.ofReal (|f x| ^ 2) := by
          congr 1
          have hae_f1 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (|f₁ x| ^ 2)) =ᵐ[volume]
              fun x ↦ ENNReal.ofReal (|f₀ x| ^ 2) :=
            hf₀_ae.ae_eq_mk.symm.mono fun x hx ↦ by
              dsimp only [f₁]
              rw [hx]
          rw [lintegral_congr_ae hae_f1, ← lintegral_indicator Ω.isOpen.measurableSet]
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
          · simp [f₀, zeroExtendDomain, Set.indicator_of_mem hx]
          · simp [f₀, zeroExtendDomain, Set.indicator_of_notMem hx]
  have hrad_ae : AEStronglyMeasurable (Function.uncurry (domainRadonFun Ω f)) sinogramMeasure :=
    (aestronglyMeasurable_realRadonTransform hf₀_ae).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hnorm_ae : AEMeasurable
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
        ENNReal.ofReal (|domainRadonFun Ω f p.1 p.2| ^ 2)) sinogramMeasure :=
    (hrad_ae.aemeasurable.norm.pow_const 2).ennreal_ofReal
  rw [sinogramMeasure, lintegral_prod _ hnorm_ae]
  calc (∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (∫⁻ s : ℝ, ENNReal.ofReal (|domainRadonFun Ω f ω s| ^ 2)) ∂upperSemicircleMeasure)
      ≤ ∫⁻ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ENNReal.ofReal (2 * R₀) *
            (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ENNReal.ofReal (|f x| ^ 2))
          ∂upperSemicircleMeasure :=
        lintegral_mono hslice
    _ = upperSemicircleMeasure Set.univ *
          (ENNReal.ofReal (2 * R₀) *
            (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ENNReal.ofReal (|f x| ^ 2))) := by
        rw [lintegral_const, mul_comm]
    _ ≤ ENNReal.ofReal (2 * Real.pi) *
          (ENNReal.ofReal (2 * R₀) *
            (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ENNReal.ofReal (|f x| ^ 2))) :=
        mul_le_mul_left upperSemicircleMeasure_univ_le _
    _ = ENNReal.ofReal (4 * Real.pi * R₀) *
          (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ENNReal.ofReal (|f x| ^ 2)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul Real.two_pi_pos.le]
        congr 2
        ring

/-- `domainRadonFun Ω f` belongs to $L^2(S^1_+ \times \mathbb{R})$ whenever $f \in L^2(\Omega)$
and $\Omega \subseteq \text{ball } 0\ R_0$. -/
theorem memLp_domainRadonFun {R₀ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    MemLp (Function.uncurry (domainRadonFun Ω f)) 2 sinogramMeasure := by
  have hf₀_ae : AEStronglyMeasurable (zeroExtendDomain Ω f) volume :=
    aestronglyMeasurable_zeroExtendDomain Ω f
  have hrad_ae : AEStronglyMeasurable (Function.uncurry (domainRadonFun Ω f)) sinogramMeasure :=
    (aestronglyMeasurable_realRadonTransform hf₀_ae).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  simp only [MemLp, eLpNorm, eLpNorm', hrad_ae, ↓reduceIte, OfNat.ofNat_ne_zero,
    ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
  have hfin : (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ENNReal.ofReal (|f x| ^ 2)) < ⊤ := by
    have h2 := (Lp.memLp f).eLpNorm_lt_top
    simp only [eLpNorm, eLpNorm', Lp.aestronglyMeasurable f, ↓reduceIte, OfNat.ofNat_ne_zero,
      ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat] at h2
    rw [ENNReal.rpow_lt_top_iff_of_pos (by norm_num)] at h2
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) h2
    rw [Real.eNorm_eq_ofReal_abs, ofReal_abs_sq_eq_rpow]
  have hle := lintegral_sq_domainRadonFun_le hΩ f
  have hlt2 : (∫⁻ p, ENNReal.ofReal (|domainRadonFun Ω f p.1 p.2| ^ 2) ∂sinogramMeasure) < ⊤ :=
    hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  have hcon : (∫⁻ p, ‖Function.uncurry (domainRadonFun Ω f) p‖ₑ ^ (2 : ℝ) ∂sinogramMeasure) =
      ∫⁻ p, ENNReal.ofReal (|domainRadonFun Ω f p.1 p.2| ^ 2) ∂sinogramMeasure := by
    refine lintegral_congr fun p ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ofReal_abs_sq_eq_rpow]
    rfl
  rw [hcon]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt2.ne

/-- $L^2$ norm bound for
`(memLp_domainRadonFun hΩ f).toLp (Function.uncurry (domainRadonFun Ω f))`. -/
theorem norm_toLp_domainRadonFun_le {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    ‖(memLp_domainRadonFun hΩ f).toLp (Function.uncurry (domainRadonFun Ω f))‖ ≤
      Real.sqrt (4 * Real.pi * R₀) * ‖f‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), Lp.norm_def, Lp.norm_def]
  simp only [eLpNorm, eLpNorm', Lp.aestronglyMeasurable _, ↓reduceIte, OfNat.ofNat_ne_zero,
    ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
  rw [← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← Real.rpow_two, ← Real.rpow_two,
    ← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num
  have h1 : (∫⁻ p, ‖(memLp_domainRadonFun hΩ f).toLp
      (Function.uncurry (domainRadonFun Ω f)) p‖ₑ ^ (2 : ℝ) ∂sinogramMeasure) =
      ∫⁻ p, ENNReal.ofReal (|domainRadonFun Ω f p.1 p.2| ^ 2) ∂sinogramMeasure := by
    refine lintegral_congr_ae ?_
    filter_upwards [(memLp_domainRadonFun hΩ f).coeFn_toLp] with p hp
    rw [hp, Real.eNorm_eq_ofReal_abs, ofReal_abs_sq_eq_rpow]
    rfl
  have h2 : (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖f x‖ₑ ^ (2 : ℝ)) =
      ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ENNReal.ofReal (|f x| ^ 2) := by
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ofReal_abs_sq_eq_rpow]
  have hle := lintegral_sq_domainRadonFun_le hΩ f
  rw [← h1, ← h2] at hle
  have hfin_rhs : (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖f x‖ₑ ^ (2 : ℝ)) ≠ ⊤ := by
    have h2' := (Lp.memLp f).eLpNorm_lt_top
    simp only [eLpNorm, eLpNorm', Lp.aestronglyMeasurable f, ↓reduceIte, OfNat.ofNat_ne_zero,
      ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat] at h2'
    rw [ENNReal.rpow_lt_top_iff_of_pos (by norm_num)] at h2'
    exact h2'.ne
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_rhs) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htoReal
  simpa only [ENNReal.rpow_two] using htoReal

private lemma ae_integrable_slice_zeroExtendDomain {R₀ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∀ᵐ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ∂sinogramMeasure,
      Integrable (fun t : ℝ ↦ zeroExtendDomain Ω f (p.2 • p.1.1 + t • perpUnit2 p.1.1))
        volume := by
  have hf₀_ae : AEStronglyMeasurable (zeroExtendDomain Ω f) volume :=
    aestronglyMeasurable_zeroExtendDomain Ω f
  let f₁ := hf₀_ae.mk (zeroExtendDomain Ω f)
  have hf₁_m : Measurable f₁ := hf₀_ae.stronglyMeasurable_mk.measurable
  have hfin_f : (∫⁻ x, ENNReal.ofReal |f₁ x|) < ⊤ := by
    have hΩ_lt : (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) Set.univ < ⊤ := by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono hΩ).trans_lt measure_ball_lt_top
    have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := ⟨hΩ_lt⟩
    have h1 := ((Lp.memLp f).integrable one_le_two).2
    have hae_f1 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal |f₁ x|) =ᵐ[volume]
        (Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator (fun x ↦ ENNReal.ofReal |f x|) := by
      refine hf₀_ae.ae_eq_mk.symm.mono fun x hx ↦ ?_
      dsimp only [f₁] at hx ⊢
      rw [hx]
      by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      · simp [zeroExtendDomain, Set.indicator_of_mem hxΩ]
      · simp [zeroExtendDomain, Set.indicator_of_notMem hxΩ]
    rw [lintegral_congr_ae hae_f1, lintegral_indicator Ω.isOpen.measurableSet]
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) h1
    rw [Real.eNorm_eq_ofReal_abs]
  have hae_f₁ : ∀ᵐ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ∂sinogramMeasure,
      Integrable (fun t : ℝ ↦ f₁ (p.2 • p.1.1 + t • perpUnit2 p.1.1)) volume := by
    have h_m : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
        ∫⁻ t : ℝ, ENNReal.ofReal |f₁ (p.2 • p.1.1 + t • perpUnit2 p.1.1)|) :=
      (hf₁_m.comp (((continuous_snd.comp continuous_fst).smul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).add
        (continuous_snd.smul
          (continuous_perpUnit2.comp
            (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))))).measurable
        ).norm.ennreal_ofReal.lintegral_prod_right'
    have h_tot : (∫⁻ p, (∫⁻ t : ℝ, ENNReal.ofReal |f₁ (p.2 • p.1.1 + t • perpUnit2 p.1.1)|)
        ∂sinogramMeasure) < ⊤ := by
      rw [sinogramMeasure, lintegral_prod _ h_m.aemeasurable]
      have hω : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (∫⁻ s : ℝ, (∫⁻ t : ℝ, ENNReal.ofReal |f₁ (s • ω.1 + t • perpUnit2 ω.1)|)) =
          ∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal |f₁ x| := by
        intro ω
        have hfr_m : Measurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal |f₁ (planarFrameEquiv ω q)|) :=
          (hf₁_m.comp (planarFrameEquiv ω).measurable).norm.ennreal_ofReal
        change ∫⁻ s : ℝ, (∫⁻ t : ℝ, ENNReal.ofReal |f₁ (planarFrameEquiv ω (s, t))|) = _
        rw [← lintegral_prod _ hfr_m.aemeasurable,
          (measurePreserving_planarFrameEquiv ω).lintegral_comp_emb
            (planarFrameEquiv ω).measurableEmbedding (fun x ↦ ENNReal.ofReal |f₁ x|)]
      simp_rw [hω]
      rw [lintegral_const]
      exact ENNReal.mul_lt_top hfin_f (measure_lt_top upperSemicircleMeasure Set.univ)
    refine (ae_lt_top' h_m.aemeasurable h_tot.ne).mono fun p hp ↦ ?_
    refine ⟨(hf₁_m.comp (measurable_const.add
      (measurable_id.smul_const (perpUnit2 p.1.1)))).aestronglyMeasurable, ?_⟩
    exact lt_of_le_of_lt (lintegral_mono fun t ↦ by rw [Real.eNorm_eq_ofReal_abs]) hp
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hf₀_ae.ae_eq_mk
  let indN : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := N.indicator 1
  have hindN : Measurable indN := measurable_const.indicator hN_meas
  have hm : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
      ∫⁻ t : ℝ, indN (p.2 • p.1.1 + t • perpUnit2 p.1.1)) :=
    (hindN.comp (((continuous_snd.comp continuous_fst).smul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).add
      (continuous_snd.smul
        (continuous_perpUnit2.comp
          (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))))).measurable
      ).lintegral_prod_right'
  have hzero_N :
      ∫⁻ p, (∫⁻ t : ℝ, indN (p.2 • p.1.1 + t • perpUnit2 p.1.1)) ∂sinogramMeasure = 0 := by
    rw [sinogramMeasure, lintegral_prod _ hm.aemeasurable]
    refine (lintegral_eq_zero_iff hm.lintegral_prod_right').mpr (.of_forall fun ω ↦ ?_)
    have hmω : Measurable (fun q : ℝ × ℝ ↦ indN (planarFrameEquiv ω q)) :=
      hindN.comp (planarFrameEquiv ω).measurable
    change ∫⁻ s : ℝ, (∫⁻ t : ℝ, indN (planarFrameEquiv ω (s, t))) = 0
    rw [← lintegral_prod _ hmω.aemeasurable,
      (measurePreserving_planarFrameEquiv ω).lintegral_comp_emb
        (planarFrameEquiv ω).measurableEmbedding indN, lintegral_indicator_one hN_meas, hN_zero]
  have hae_slice_eq : ∀ᵐ p ∂sinogramMeasure,
      (fun t : ℝ ↦ zeroExtendDomain Ω f (p.2 • p.1.1 + t • perpUnit2 p.1.1)) =ᵐ[volume]
        fun t : ℝ ↦ f₁ (p.2 • p.1.1 + t • perpUnit2 p.1.1) := by
    refine ((lintegral_eq_zero_iff hm).mp hzero_N).mono fun p hp ↦ ?_
    have h0 := (lintegral_eq_zero_iff (hindN.comp
      (measurable_const.add (measurable_id.smul_const (perpUnit2 p.1.1))))).mp hp
    exact h0.mono fun t ht ↦ by_contra fun hne ↦ by
      simp [indN, Set.indicator_of_mem (hN_sub hne)] at ht
  filter_upwards [hae_f₁, hae_slice_eq] with p hp1 hp2
  exact hp1.congr hp2.symm

/-- The continuous linear planar Radon transform
$\mathcal{R} : L^2(\Omega) \to L^2(S^1_+ \times \mathbb{R})$ on a bounded domain
$\Omega \subseteq \text{ball } 0\ R_0$. -/
noncomputable def domainRadonL {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) →L[ℝ]
      Lp ℝ 2 sinogramMeasure :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_domainRadonFun hΩ f).toLp (Function.uncurry (domainRadonFun Ω f))
      map_add' := fun f₁ f₂ ↦ by
        apply Lp.ext
        have hzero : zeroExtendDomain Ω (f₁ + f₂ : Lp ℝ 2 _) =ᵐ[volume]
            zeroExtendDomain Ω f₁ + zeroExtendDomain Ω f₂ := by
          have hae := (ae_restrict_iff' Ω.isOpen.measurableSet).mp (Lp.coeFn_add f₁ f₂)
          refine hae.mono fun x hx ↦ ?_
          by_cases hmem : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
          · have hx' := hx hmem
            simp only [zeroExtendDomain, Set.indicator_of_mem hmem, Pi.add_apply] at hx' ⊢
            exact hx'
          · simp [zeroExtendDomain, Set.indicator_of_notMem hmem]
        have hrad12 : Function.uncurry (domainRadonFun Ω (f₁ + f₂ : Lp ℝ 2 _)) =ᵐ[sinogramMeasure]
            Function.uncurry (realRadonTransform (zeroExtendDomain Ω f₁ + zeroExtendDomain Ω f₂)) :=
          ae_mono (Measure.prod_mono Measure.restrict_le_self le_rfl)
            (ae_realRadonTransform_congr hzero)
        filter_upwards [(memLp_domainRadonFun hΩ (f₁ + f₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_domainRadonFun hΩ f₁).toLp _)
            ((memLp_domainRadonFun hΩ f₂).toLp _),
          (memLp_domainRadonFun hΩ f₁).coeFn_toLp,
          (memLp_domainRadonFun hΩ f₂).coeFn_toLp,
          hrad12,
          ae_integrable_slice_zeroExtendDomain hΩ f₁,
          ae_integrable_slice_zeroExtendDomain hΩ f₂] with p hp12 hadd hp1 hp2 hr12 hi1 hi2
        rw [hp12, hadd, Pi.add_apply, hp1, hp2, hr12]
        exact realRadonTransform_add p.1 p.2 hi1 hi2
      map_smul' := fun c f ↦ by
        apply Lp.ext
        have hzero : zeroExtendDomain Ω (c • f : Lp ℝ 2 _) =ᵐ[volume]
            c • zeroExtendDomain Ω f := by
          have hae := (ae_restrict_iff' Ω.isOpen.measurableSet).mp (Lp.coeFn_smul c f)
          refine hae.mono fun x hx ↦ ?_
          by_cases hmem : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
          · have hx' := hx hmem
            simp only [zeroExtendDomain, Set.indicator_of_mem hmem, Pi.smul_apply] at hx' ⊢
            exact hx'
          · simp [zeroExtendDomain, Set.indicator_of_notMem hmem]
        have hradc : Function.uncurry (domainRadonFun Ω (c • f : Lp ℝ 2 _)) =ᵐ[sinogramMeasure]
            Function.uncurry (realRadonTransform (c • zeroExtendDomain Ω f)) :=
          ae_mono (Measure.prod_mono Measure.restrict_le_self le_rfl)
            (ae_realRadonTransform_congr hzero)
        filter_upwards [(memLp_domainRadonFun hΩ (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_domainRadonFun hΩ f).toLp _),
          (memLp_domainRadonFun hΩ f).coeFn_toLp, hradc] with p hpc hsmul hp hrc
        dsimp only [RingHom.id_apply]
        rw [hpc, hsmul, Pi.smul_apply, hp, hrc]
        exact realRadonTransform_smul c _ p.1 p.2 }
    (Real.sqrt (4 * Real.pi * R₀)) (norm_toLp_domainRadonFun_le hR₀ hΩ)

/-- Almost-everywhere evaluation of `domainRadonL`. -/
theorem domainRadonL_apply_ae {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    (domainRadonL hR₀ hΩ f :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → ℝ) =ᵐ[sinogramMeasure]
      Function.uncurry (domainRadonFun Ω f) :=
  (memLp_domainRadonFun hΩ f).coeFn_toLp

/-- Operator norm bound $\|\mathcal{R}\| \le \sqrt{4\pi R_0}$ for `domainRadonL`. -/
theorem norm_domainRadonL_le {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀) :
    ‖domainRadonL hR₀ hΩ‖ ≤ Real.sqrt (4 * Real.pi * R₀) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

end PlanarRadonForward

end Papers.arxiv_2409_00037
