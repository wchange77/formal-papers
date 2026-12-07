module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fubin Yan, Ruxuan Dong, Ruoxuan Shi, Duolei
   Wang, Kenneth W. Shum, "Aligning Information Theory and Formal Verification: A Lean
   Formalization of Rate-Distortion Theory", arXiv:2610.22404 (v1),
   https://arxiv.org/abs/2610.22404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22404.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Analytical Properties of the Information Rate-Distortion Function

Extremal distortion thresholds $D_{\min}$ and $D_{\max}$, threshold behavior of
`rateDistortionFunction` below $D_{\min}$ and above $D_{\max}$, convexity on $[D_{\min}, \infty)$,
strict decrease on $[D_{\min}, D_{\max}]$ and $(D_{\min}, D_{\max})$, and right continuity of
$R_I(D)$ at every distortion threshold $D \in [0, \infty]$.

## Main declarations

- Extremal distortion thresholds: `dMin_le_expectedDistortion`,
  `dMin_le_expectedDistortionSingle`, `exists_channel_expectedDistortionSingle_eq_dMin`,
  `expectedDistortionSingle_const_pure`, `mutualInformation_inducedJoint_const_pure`,
  `exists_const_expectedDistortion_eq_dMax`, `exists_const_expectedDistortionSingle_eq_dMax`,
  `dMin_le_dMax`.
- Threshold behavior of `rateDistortionFunction`: `rateDistortionFunction_eq_top_of_lt_dMin`,
  `rateDistortionFunction_ne_top_iff`, `rateDistortionFunction_dMin_le_shannonEntropy`,
  `rateDistortionFunction_le_shannonEntropy`, `rateDistortionFunction_eq_zero_of_dMax_le`,
  `rateDistortionFunction_pos_of_lt_dMax`, `rateDistortionFunction_eq_zero_iff`.
- Convexity and strict decrease: `convexOn_toReal_rateDistortionFunction`,
  `rateDistortionFunction_mix_le`, `strictAntiOn_toReal_rateDistortionFunction_Icc`,
  `strictAntiOn_toReal_rateDistortionFunction_Ioo`, `strictAntiOn_rateDistortionFunction_Icc`,
  `strictAntiOn_rateDistortionFunction_Ioo`.
- Right continuity: `rateDistortionRightContinuousAt`, `rateDistortionRightContinuousAt_def`,
  `rateDistortionRightContinuousAt_all`.

## Source correspondence

From `CIEIT2026.tex` (`arXiv:2610.22404v1`):
- Section 2.1: Definition 2.4 ($D_{\max}$ and $D_{\min}$
  thresholds), $R_I(D) = 0$ for $D \ge D_{\max}$, deterministic optimal channel achieving
  $D_{\min}$ with rate at most $H(X)$, $R_I(D) = \infty$ for $D < D_{\min}$, Theorem 2.5 (strict
  decrease on $(D_{\min}, D_{\max})$), and Theorem 2.6 (convexity on $[D_{\min}, \infty)$).
- Section 6.1: `rateDistortionRightContinuousAt` and
  `rateDistortionRightContinuousAt_all`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_22404

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

public section

noncomputable section

/-! ### Section 2.1: Extremal distortion thresholds `dMin` and `dMax` -/

section ExtremalThresholds

variable {X Y : Type*}

/-- The smallest attainable average distortion `dMin P d` lower-bounds the real-valued expected
distortion `InformationTheory.expectedDistortion P W (distortionToReal d)` of any test channel
`W`. -/
theorem dMin_le_expectedDistortion [Fintype X] [Fintype Y]
    (P : PMF X) (W : X → PMF Y) (d : Distortion (X := X) (Y := Y)) :
    dMin P d ≤ InformationTheory.expectedDistortion P W (distortionToReal d) := by
  rw [dMin_def, InformationTheory.expectedDistortion_def]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hrow : sInf (Set.range fun y : Y ↦ (d x y : ℝ)) ≤
      ∑ y : Y, (W x y).toReal * (d x y : ℝ) := by
    have hbdd : BddBelow (Set.range fun y : Y ↦ (d x y : ℝ)) :=
      ⟨0, by rintro _ ⟨y, rfl⟩; exact (d x y).2⟩
    calc sInf (Set.range fun y : Y ↦ (d x y : ℝ))
        = (∑ y : Y, (W x y).toReal) * sInf (Set.range fun y : Y ↦ (d x y : ℝ)) := by
          rw [(W x).sum_toReal_eq_one, one_mul]
      _ = ∑ y : Y, (W x y).toReal * sInf (Set.range fun y : Y ↦ (d x y : ℝ)) := by
          rw [Finset.sum_mul]
      _ ≤ ∑ y : Y, (W x y).toReal * (d x y : ℝ) :=
          Finset.sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left (csInf_le hbdd ⟨y, rfl⟩) ENNReal.toReal_nonneg
  calc (P x).toReal * sInf (Set.range fun y : Y ↦ (d x y : ℝ))
      ≤ (P x).toReal * ∑ y : Y, (W x y).toReal * (d x y : ℝ) :=
        mul_le_mul_of_nonneg_left hrow ENNReal.toReal_nonneg
    _ = ∑ y : Y, (P x).toReal * (W x y).toReal * (d x y : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ (mul_assoc _ _ _).symm
  simp [distortionToReal_apply]

/-- `ENNReal.ofReal (dMin P d)` lower-bounds `expectedDistortionSingle P W d` for every test
channel `W`. -/
theorem dMin_le_expectedDistortionSingle [Fintype X] [Fintype Y]
    (P : PMF X) (W : X → PMF Y) (d : Distortion (X := X) (Y := Y)) :
    ENNReal.ofReal (dMin P d) ≤ expectedDistortionSingle P W d := by
  rw [expectedDistortionSingle_eq_ofReal]
  exact ENNReal.ofReal_le_ofReal (dMin_le_expectedDistortion P W d)

/-- There exists a deterministic channel `W x := PMF.pure (g x)` achieving expected distortion
`ENNReal.ofReal (dMin P d)` and mutual information at most `ENNReal.ofReal (shannonEntropy P)`. -/
theorem exists_channel_expectedDistortionSingle_eq_dMin [Fintype X] [Fintype Y] [Nonempty Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) :
    ∃ g : X → Y,
      expectedDistortionSingle P (fun x ↦ PMF.pure (g x)) d = ENNReal.ofReal (dMin P d) ∧
        mutualInformation (inducedJoint P (fun x ↦ PMF.pure (g x))) ≤
          ENNReal.ofReal (shannonEntropy P) := by
  classical
  have hex : ∀ x : X, ∃ y₀ ∈ (Finset.univ : Finset Y),
      ∀ y ∈ (Finset.univ : Finset Y), (d x y₀ : ℝ) ≤ (d x y : ℝ) := fun x ↦
    Finset.exists_min_image Finset.univ (fun y : Y ↦ (d x y : ℝ)) Finset.univ_nonempty
  let g : X → Y := fun x ↦ (hex x).choose
  have hg_min : ∀ (x : X) (y : Y), (d x (g x) : ℝ) ≤ (d x y : ℝ) := fun x y ↦
    (hex x).choose_spec.2 y (Finset.mem_univ y)
  refine ⟨g, ?_, ?_⟩
  · rw [expectedDistortionSingle_eq_ofReal, dMin_def]
    refine congrArg ENNReal.ofReal ?_
    rw [InformationTheory.expectedDistortion_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hsInf : sInf (Set.range fun y : Y ↦ (d x y : ℝ)) = (d x (g x) : ℝ) := by
      refine le_antisymm (csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact (d x y).2⟩ ⟨g x, rfl⟩)
        (le_csInf (Set.range_nonempty _) ?_)
      rintro _ ⟨y, rfl⟩; exact hg_min x y
    rw [hsInf, Finset.sum_eq_single (g x)]
    · simp [PMF.pure_apply]
    · intro y _ hy; simp [PMF.pure_apply, hy]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ (g x)))
  · rw [mutualInformation_inducedJoint_eq_ofReal, shannonEntropy_def]
    exact ENNReal.ofReal_le_ofReal (InformationTheory.channelMutualInfoNat_le_pmfShannonEntropyReal
      P (fun x ↦ PMF.pure (g x)))

/-- Single-letter expected distortion of a constant deterministic channel `fun _ ↦ PMF.pure y₀`
equals `ENNReal.ofReal (∑ x : X, (P x).toReal * (d x y₀ : ℝ))`. -/
theorem expectedDistortionSingle_const_pure [Fintype X] [Fintype Y]
    (P : PMF X) (y₀ : Y) (d : Distortion (X := X) (Y := Y)) :
    expectedDistortionSingle P (fun _ ↦ PMF.pure y₀) d =
      ENNReal.ofReal (∑ x : X, (P x).toReal * (d x y₀ : ℝ)) := by
  classical
  rw [expectedDistortionSingle_eq_ofReal, InformationTheory.expectedDistortion_def]
  refine congrArg ENNReal.ofReal (Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [Finset.sum_eq_single y₀]
  · simp [PMF.pure_apply]
  · intro y _ hy; simp [PMF.pure_apply, hy]
  · intro hy₀; exact False.elim (hy₀ (Finset.mem_univ y₀))

/-- Mutual information of the joint distribution induced by a constant deterministic channel
`fun _ ↦ PMF.pure y₀` vanishes. -/
theorem mutualInformation_inducedJoint_const_pure (P : PMF X) (y₀ : Y) :
    mutualInformation (inducedJoint P (fun _ ↦ PMF.pure y₀)) = 0 := by
  have hind : inducedJoint P (fun _ ↦ PMF.pure y₀) = productPMF P (PMF.pure y₀) := by
    ext ⟨x, y⟩
    rw [inducedJoint_apply, productPMF_apply]
  have hsnd : (productPMF P (PMF.pure y₀)).map Prod.snd = PMF.pure y₀ := map_snd_productPMF _ _
  have hfst : (productPMF P (PMF.pure y₀)).map Prod.fst = P := map_fst_productPMF _ _
  rw [mutualInformation_def, hind, hfst, hsnd, klDivergence_self]

/-- There exists a constant reproduction symbol `y₀ : Y` whose average distortion under `P` equals
`dMax P d`. -/
theorem exists_const_expectedDistortion_eq_dMax [Fintype X] [Finite Y] [Nonempty Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) :
    ∃ y₀ : Y, (∑ x : X, (P x).toReal * (d x y₀ : ℝ)) = dMax P d := by
  let _ : Fintype Y := Fintype.ofFinite Y
  let f : Y → ℝ := fun y ↦ ∑ x : X, (P x).toReal * (d x y : ℝ)
  obtain ⟨y₀, _, hy₀_min⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨y₀, le_antisymm ?_ ?_⟩
  · rw [dMax_def]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    exact hy₀_min y (Finset.mem_univ y)
  · rw [dMax_def]
    refine csInf_le ⟨0, ?_⟩ ⟨y₀, rfl⟩
    rintro _ ⟨y, rfl⟩
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (d x y).2

/-- There exists a constant reproduction symbol `y₀ : Y` whose constant test channel achieves
single-letter expected distortion `ENNReal.ofReal (dMax P d)` and zero mutual information. -/
theorem exists_const_expectedDistortionSingle_eq_dMax [Fintype X] [Fintype Y] [Nonempty Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) :
    ∃ y₀ : Y,
      expectedDistortionSingle P (fun _ ↦ PMF.pure y₀) d = ENNReal.ofReal (dMax P d) ∧
        mutualInformation (inducedJoint P (fun _ ↦ PMF.pure y₀)) = 0 := by
  obtain ⟨y₀, hy₀⟩ := exists_const_expectedDistortion_eq_dMax P d
  exact ⟨y₀, by rw [expectedDistortionSingle_const_pure, hy₀],
    mutualInformation_inducedJoint_const_pure P y₀⟩

/-- On a nonempty reproduction alphabet `Y`, `dMin P d ≤ dMax P d`. -/
theorem dMin_le_dMax [Fintype X] [Nonempty Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) :
    dMin P d ≤ dMax P d := by
  rw [dMax_def]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩
  rw [dMin_def]
  refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  exact csInf_le ⟨0, by rintro _ ⟨y', rfl⟩; exact (d x y').2⟩ ⟨y, rfl⟩

end ExtremalThresholds

/-! ### Section 2.1: Threshold behavior of `rateDistortionFunction` -/

section ThresholdBehavior

variable {X Y : Type*}

/-- Below the minimum distortion threshold `dMin P d`, `rateDistortionFunction P d D = ⊤`. -/
theorem rateDistortionFunction_eq_top_of_lt_dMin [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) {D : ℝ≥0∞}
    (hD : D < ENNReal.ofReal (dMin P d)) :
    rateDistortionFunction P d D = ⊤ :=
  (rateDistortionFunction_eq_top_iff P d D).mpr fun W ↦
    hD.trans_le (dMin_le_expectedDistortionSingle P W d)

/-- On a nonempty finite reproduction alphabet `Y`, `rateDistortionFunction P d D` is finite if
and only if `ENNReal.ofReal (dMin P d) ≤ D`. -/
theorem rateDistortionFunction_ne_top_iff [Fintype X] [Fintype Y] [Nonempty Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞) :
    rateDistortionFunction P d D ≠ ⊤ ↔ ENNReal.ofReal (dMin P d) ≤ D := by
  refine ⟨fun hfin ↦ not_lt.mp fun hlt ↦
      hfin (rateDistortionFunction_eq_top_of_lt_dMin P d hlt), fun hD ↦ ?_⟩
  obtain ⟨g, hg_dist, _⟩ := exists_channel_expectedDistortionSingle_eq_dMin P d
  have hle : rateDistortionFunction P d D ≤
      mutualInformation (inducedJoint P (fun x ↦ PMF.pure (g x))) :=
    rateDistortionFunction_le_of_le (hg_dist.symm ▸ hD)
  exact (hle.trans_lt (lt_top_iff_ne_top.mpr (mutualInformation_ne_top _))).ne

/-- At the minimum distortion threshold `dMin P d`, `rateDistortionFunction` is bounded above by
the source Shannon entropy `ENNReal.ofReal (shannonEntropy P)`. -/
theorem rateDistortionFunction_dMin_le_shannonEntropy [Fintype X] [Fintype Y] [Nonempty Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) :
    rateDistortionFunction P d (ENNReal.ofReal (dMin P d)) ≤ ENNReal.ofReal (shannonEntropy P) := by
  obtain ⟨g, hg_dist, hg_mi⟩ := exists_channel_expectedDistortionSingle_eq_dMin P d
  exact (rateDistortionFunction_le_of_le hg_dist.le).trans hg_mi

/-- For every feasible distortion threshold `ENNReal.ofReal (dMin P d) ≤ D`,
`rateDistortionFunction P d D ≤ ENNReal.ofReal (shannonEntropy P)`. -/
theorem rateDistortionFunction_le_shannonEntropy [Fintype X] [Fintype Y] [Nonempty Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) {D : ℝ≥0∞}
    (hD : ENNReal.ofReal (dMin P d) ≤ D) :
    rateDistortionFunction P d D ≤ ENNReal.ofReal (shannonEntropy P) :=
  (rateDistortionFunction_anti P d hD).trans (rateDistortionFunction_dMin_le_shannonEntropy P d)

/-- Above the zero-rate distortion threshold `dMax P d`, `rateDistortionFunction P d D = 0`. -/
theorem rateDistortionFunction_eq_zero_of_dMax_le [Fintype X] [Fintype Y] [Nonempty Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) {D : ℝ≥0∞}
    (hD : ENNReal.ofReal (dMax P d) ≤ D) :
    rateDistortionFunction P d D = 0 := by
  obtain ⟨y₀, hy₀_dist, hy₀_mi⟩ := exists_const_expectedDistortionSingle_eq_dMax P d
  exact le_antisymm ((rateDistortionFunction_le_of_le (hy₀_dist.symm ▸ hD)).trans_eq hy₀_mi) bot_le

/-- Strictly below `ENNReal.ofReal (dMax P d)`, `rateDistortionFunction P d D` is strictly
positive. -/
theorem rateDistortionFunction_pos_of_lt_dMax [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) {D : ℝ≥0∞}
    (hD : D < ENNReal.ofReal (dMax P d)) :
    0 < rateDistortionFunction P d D := by
  rcases eq_or_ne (rateDistortionFunction P d D) ⊤ with htop | hfin
  · simp [htop]
  · refine pos_iff_ne_zero.mpr fun hzero ↦ ?_
    obtain ⟨W, hW_dist, hW_mi⟩ := rateDistortionFunction_attained P d hfin
    rw [hzero] at hW_mi
    let _ : MeasurableSpace X := ⊤
    let _ : MeasurableSpace Y := ⊤
    have _ : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
    have _ : DiscreteMeasurableSpace Y := ⟨fun _ ↦ trivial⟩
    have hmXY : (⊤ : MeasurableSpace (X × Y)) = Prod.instMeasurableSpace := by
      ext s; exact ⟨fun _ ↦ MeasurableSet.of_discrete, fun _ ↦ trivial⟩
    have hmi0 : InformationTheory.mutualInfo (inducedJoint P W).toMeasure = 0 := by
      simpa [mutualInformation_eq_mutualInfo] using hW_mi
    have hprod := (InformationTheory.mutualInfo_eq_zero_iff
      (ρ := (inducedJoint P W).toMeasure)).mp hmi0
    let q : PMF Y := InformationTheory.channelOutputPMF P W
    have hfst : (inducedJoint P W).toMeasure.fst = P.toMeasure := by
      rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst, map_fst_inducedJoint]
    have hsnd : (inducedJoint P W).toMeasure.snd = q.toMeasure := by
      rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd, map_snd_inducedJoint]
    have hpt : ∀ (x : X) (y : Y), (P x).toReal * (W x y).toReal = (P x).toReal * (q y).toReal := by
      intro x y
      have hmeas_eq := congrArg (fun μ : Measure (X × Y) ↦ μ {(x, y)}) hprod
      rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), inducedJoint_apply,
        hfst, hsnd] at hmeas_eq
      conv_rhs at hmeas_eq =>
        rw [← Set.singleton_prod_singleton, Measure.prod_prod,
          PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
          PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
      simpa [ENNReal.toReal_mul] using congrArg ENNReal.toReal hmeas_eq
    have hdMax_lt : InformationTheory.expectedDistortion P W (distortionToReal d) < dMax P d := by
      have hlt_ofReal :
          ENNReal.ofReal (InformationTheory.expectedDistortion P W (distortionToReal d)) <
            ENNReal.ofReal (dMax P d) :=
        (expectedDistortionSingle_eq_ofReal P W d ▸ hW_dist).trans_lt hD
      have hexp_nn : 0 ≤ InformationTheory.expectedDistortion P W (distortionToReal d) :=
        InformationTheory.expectedDistortion_nonneg P W fun x y ↦ by
          rw [distortionToReal_apply]; exact (d x y).2
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hexp_nn).mp hlt_ofReal
    have hdMax_le : dMax P d ≤ InformationTheory.expectedDistortion P W (distortionToReal d) := by
      have hbdd : BddBelow (Set.range fun y : Y ↦ ∑ x : X, (P x).toReal * (d x y : ℝ)) :=
        ⟨0, by rintro _ ⟨y, rfl⟩; exact Finset.sum_nonneg fun x _ ↦
          mul_nonneg ENNReal.toReal_nonneg (d x y).2⟩
      have hdMax_le_y : ∀ y : Y, dMax P d ≤ ∑ x : X, (P x).toReal * (d x y : ℝ) := fun y ↦ by
        rw [dMax_def]
        exact csInf_le hbdd ⟨y, rfl⟩
      calc dMax P d
          = (∑ y : Y, (q y).toReal) * dMax P d := by rw [q.sum_toReal_eq_one, one_mul]
        _ = ∑ y : Y, (q y).toReal * dMax P d := Finset.sum_mul _ _ _
        _ ≤ ∑ y : Y, (q y).toReal * ∑ x : X, (P x).toReal * (d x y : ℝ) :=
            Finset.sum_le_sum fun y _ ↦
              mul_le_mul_of_nonneg_left (hdMax_le_y y) ENNReal.toReal_nonneg
        _ = ∑ y : Y, ∑ x : X, (P x).toReal * (q y).toReal * (d x y : ℝ) := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = ∑ x : X, ∑ y : Y, (P x).toReal * (W x y).toReal * (d x y : ℝ) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by rw [hpt x y]
        _ = InformationTheory.expectedDistortion P W (distortionToReal d) := by
            rw [InformationTheory.expectedDistortion_def]
            simp [distortionToReal_apply]
    exact hdMax_lt.not_ge hdMax_le

/-- On a nonempty finite reproduction alphabet `Y`, `rateDistortionFunction P d D = 0` if and
only if `ENNReal.ofReal (dMax P d) ≤ D`. -/
theorem rateDistortionFunction_eq_zero_iff [Fintype X] [Fintype Y] [Nonempty Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞) :
    rateDistortionFunction P d D = 0 ↔ ENNReal.ofReal (dMax P d) ≤ D :=
  ⟨fun hzero ↦ not_lt.mp fun hlt ↦
      (rateDistortionFunction_pos_of_lt_dMax P d hlt).ne' hzero,
    rateDistortionFunction_eq_zero_of_dMax_le P d⟩

end ThresholdBehavior

/-! ### Section 2.1: Convexity and strict decrease -/

section ConvexityAndStrictDecrease

variable {X Y : Type*}

private lemma rateDistortionFunction_eq_top_of_isEmpty [Fintype X] [Fintype Y] [IsEmpty Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞) :
    rateDistortionFunction P d D = ⊤ :=
  (rateDistortionFunction_eq_top_iff P d D).mpr fun W ↦ by
    obtain ⟨x, _⟩ := P.support_nonempty
    exact False.elim (IsEmpty.false (W x).support_nonempty.choose)

private lemma dMin_eq_zero_of_isEmpty [Fintype X] [IsEmpty Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) : dMin P d = 0 := by
  rw [dMin_def]
  simp [Set.range_eq_empty]

private lemma dMax_eq_zero_of_isEmpty [Fintype X] [IsEmpty Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) : dMax P d = 0 := by
  rw [dMax_def]
  simp [Set.range_eq_empty]

/-- The real-valued rate-distortion function
`D ↦ (rateDistortionFunction P d (ENNReal.ofReal D)).toReal` is convex on `Set.Ici (dMin P d)`. -/
theorem convexOn_toReal_rateDistortionFunction [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) :
    ConvexOn ℝ (Set.Ici (dMin P d))
      (fun D ↦ (rateDistortionFunction P d (ENNReal.ofReal D)).toReal) := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · have hconst : (fun D : ℝ ↦ (rateDistortionFunction P d (ENNReal.ofReal D)).toReal) =
        fun _ ↦ (0 : ℝ) := by
      funext D
      rw [rateDistortionFunction_eq_top_of_isEmpty, ENNReal.toReal_top]
    rw [hconst]
    exact convexOn_const 0 (convex_Ici (dMin P d))
  · have hdom : {D : ℝ | (InformationTheory.rdFeasibleChannels P (distortionToReal d) D).Nonempty} =
        Set.Ici (dMin P d) := by
      ext D
      simp only [Set.mem_ofPred_eq, Set.mem_Ici]
      refine ⟨fun ⟨W, hW⟩ ↦ (dMin_le_expectedDistortion P W d).trans hW, fun hD ↦ ?_⟩
      obtain ⟨g, hg_dist, _⟩ := exists_channel_expectedDistortionSingle_eq_dMin P d
      refine ⟨fun x ↦ PMF.pure (g x), ?_⟩
      rw [InformationTheory.mem_rdFeasibleChannels_iff]
      have hD0 : 0 ≤ D := (dMin_nonneg P d).trans hD
      have h1 : ENNReal.ofReal (InformationTheory.expectedDistortion P (fun x ↦ PMF.pure (g x))
          (distortionToReal d)) ≤ ENNReal.ofReal D := by
        rw [← expectedDistortionSingle_eq_ofReal, hg_dist]
        exact ENNReal.ofReal_le_ofReal hD
      exact (ENNReal.ofReal_le_ofReal_iff hD0).mp h1
    have hconv := InformationTheory.convexOn_rateDistortion P (distortionToReal d)
    rw [hdom] at hconv
    refine hconv.congr fun D hD ↦ ?_
    have hD0 : 0 ≤ D := (dMin_nonneg P d).trans hD
    have hfeas : (InformationTheory.rdFeasibleChannels P (distortionToReal d) D).Nonempty := by
      have hDmem : D ∈ Set.Ici (dMin P d) := hD
      rwa [← hdom] at hDmem
    have hfeas' :
        (InformationTheory.rdFeasibleChannels P (distortionToReal d)
          (ENNReal.ofReal D).toReal).Nonempty := by
      rwa [ENNReal.toReal_ofReal hD0]
    rw [rateDistortionFunction_eq_ofReal_rateDistortion P d ENNReal.ofReal_ne_top hfeas',
      ENNReal.toReal_ofReal hD0,
      ENNReal.toReal_ofReal (InformationTheory.rateDistortion_nonneg hfeas)]

/-- Convexity inequality for `rateDistortionFunction` in `ℝ≥0∞` over weights `a + b = 1` and
feasible distortion thresholds `ENNReal.ofReal (dMin P d) ≤ D₁, D₂`. -/
theorem rateDistortionFunction_mix_le [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) {a b : ℝ≥0} (hab : a + b = 1)
    {D₁ D₂ : ℝ≥0∞} (hD₁ : ENNReal.ofReal (dMin P d) ≤ D₁)
    (hD₂ : ENNReal.ofReal (dMin P d) ≤ D₂) :
    rateDistortionFunction P d ((a : ℝ≥0∞) * D₁ + (b : ℝ≥0∞) * D₂) ≤
      (a : ℝ≥0∞) * rateDistortionFunction P d D₁ +
        (b : ℝ≥0∞) * rateDistortionFunction P d D₂ := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · simp only [rateDistortionFunction_eq_top_of_isEmpty]
    rcases eq_or_ne a 0 with rfl | ha0
    · have hb1 : b = 1 := by simpa using hab
      simp [hb1]
    · have ha_coe : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr ha0
      simp [ENNReal.mul_top ha_coe]
  · rcases eq_or_ne a 0 with rfl | ha0
    · have hb1 : b = 1 := by simpa using hab
      simp [hb1]
    rcases eq_or_ne b 0 with rfl | hb0
    · have ha1 : a = 1 := by simpa using hab
      simp [ha1]
    rcases eq_or_ne D₁ ⊤ with rfl | hD₁top
    · have ha_coe : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr ha0
      rw [ENNReal.mul_top ha_coe, top_add, rateDistortionFunction_top]
      exact bot_le
    rcases eq_or_ne D₂ ⊤ with rfl | hD₂top
    · have hb_coe : (b : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hb0
      rw [ENNReal.mul_top hb_coe, add_top, rateDistortionFunction_top]
      exact bot_le
    have hD₁_real : dMin P d ≤ D₁.toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hD₁top).mp hD₁
    have hD₂_real : dMin P d ≤ D₂.toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hD₂top).mp hD₂
    have hab_real : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
    have hmix_eq : (a : ℝ≥0∞) * D₁ + (b : ℝ≥0∞) * D₂ =
        ENNReal.ofReal ((a : ℝ) * D₁.toReal + (b : ℝ) * D₂.toReal) := by
      conv_lhs =>
        rw [← ENNReal.ofReal_toReal hD₁top, ← ENNReal.ofReal_toReal hD₂top]
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul a.coe_nonneg, ← ENNReal.ofReal_mul b.coe_nonneg,
        ← ENNReal.ofReal_add (mul_nonneg a.coe_nonneg ENNReal.toReal_nonneg)
          (mul_nonneg b.coe_nonneg ENNReal.toReal_nonneg)]
    have hmix_dMin : ENNReal.ofReal (dMin P d) ≤ (a : ℝ≥0∞) * D₁ + (b : ℝ≥0∞) * D₂ := by
      rw [hmix_eq]
      exact ENNReal.ofReal_le_ofReal (by
        calc dMin P d = (a : ℝ) * dMin P d + (b : ℝ) * dMin P d := by
              rw [← add_mul, hab_real, one_mul]
          _ ≤ (a : ℝ) * D₁.toReal + (b : ℝ) * D₂.toReal :=
              add_le_add (mul_le_mul_of_nonneg_left hD₁_real a.coe_nonneg)
                (mul_le_mul_of_nonneg_left hD₂_real b.coe_nonneg))
    have hR₁_top : rateDistortionFunction P d D₁ ≠ ⊤ :=
      (rateDistortionFunction_ne_top_iff P d D₁).mpr hD₁
    have hR₂_top : rateDistortionFunction P d D₂ ≠ ⊤ :=
      (rateDistortionFunction_ne_top_iff P d D₂).mpr hD₂
    have hRm_top : rateDistortionFunction P d ((a : ℝ≥0∞) * D₁ + (b : ℝ≥0∞) * D₂) ≠ ⊤ :=
      (rateDistortionFunction_ne_top_iff P d _).mpr hmix_dMin
    have hconv := (convexOn_toReal_rateDistortionFunction P d).2 hD₁_real hD₂_real
      a.coe_nonneg b.coe_nonneg hab_real
    simp only [smul_eq_mul, ENNReal.ofReal_toReal hD₁top, ENNReal.ofReal_toReal hD₂top] at hconv
    rw [hmix_eq] at hRm_top ⊢
    conv_lhs => rw [← ENNReal.ofReal_toReal hRm_top]
    conv_rhs =>
      rw [← ENNReal.ofReal_toReal hR₁_top, ← ENNReal.ofReal_toReal hR₂_top,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul a.coe_nonneg, ← ENNReal.ofReal_mul b.coe_nonneg,
        ← ENNReal.ofReal_add (mul_nonneg a.coe_nonneg ENNReal.toReal_nonneg)
          (mul_nonneg b.coe_nonneg ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_le_ofReal hconv

/-- On `[dMin P d, dMax P d]`, `D ↦ (rateDistortionFunction P d (ENNReal.ofReal D)).toReal` is
strictly decreasing. -/
theorem strictAntiOn_toReal_rateDistortionFunction_Icc [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) :
    StrictAntiOn (fun D ↦ (rateDistortionFunction P d (ENNReal.ofReal D)).toReal)
      (Set.Icc (dMin P d) (dMax P d)) := by
  intro D₁ hD₁ D₂ hD₂ h12
  have hlt_mm : dMin P d < dMax P d := (hD₁.1.trans_lt h12).trans_le hD₂.2
  have hY : Nonempty Y := by
    by_contra hemp
    have _ : IsEmpty Y := not_nonempty_iff.mp hemp
    rw [dMin_eq_zero_of_isEmpty, dMax_eq_zero_of_isEmpty] at hlt_mm
    exact lt_irrefl 0 hlt_mm
  have hD₁_lt_max : ENNReal.ofReal D₁ < ENNReal.ofReal (dMax P d) :=
    ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (dMin_nonneg P d) (hD₁.1.trans_lt h12 |>.trans_le
      hD₂.2)) |>.mpr (h12.trans_le hD₂.2)
  have hR₁_pos : 0 < rateDistortionFunction P d (ENNReal.ofReal D₁) :=
    rateDistortionFunction_pos_of_lt_dMax P d hD₁_lt_max
  have hR₁_top : rateDistortionFunction P d (ENNReal.ofReal D₁) ≠ ⊤ :=
    (rateDistortionFunction_ne_top_iff P d (ENNReal.ofReal D₁)).mpr (ENNReal.ofReal_le_ofReal hD₁.1)
  have hR₁_real_pos : 0 < (rateDistortionFunction P d (ENNReal.ofReal D₁)).toReal :=
    ENNReal.toReal_pos hR₁_pos.ne' hR₁_top
  have hRmax : (rateDistortionFunction P d (ENNReal.ofReal (dMax P d))).toReal = 0 := by
    rw [rateDistortionFunction_eq_zero_of_dMax_le P d le_rfl, ENNReal.toReal_zero]
  rcases eq_or_lt_of_le hD₂.2 with rfl | hD₂_lt
  · simpa [hRmax] using hR₁_real_pos
  · let θ : ℝ := (D₂ - D₁) / (dMax P d - D₁)
    have hden_pos : 0 < dMax P d - D₁ := sub_pos.mpr (h12.trans hD₂_lt)
    have hθ_pos : 0 < θ := div_pos (sub_pos.mpr h12) hden_pos
    have hθ_lt : θ < 1 := (div_lt_one hden_pos).mpr (sub_lt_sub_right hD₂_lt D₁)
    have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
    have hcomb : (1 - θ) * D₁ + θ * dMax P d = D₂ := by
      dsimp only [θ]
      field_simp [hden_pos.ne']
      ring
    have hconv := (convexOn_toReal_rateDistortionFunction P d).2 hD₁.1 (dMin_le_dMax P d)
      h1θ_pos.le hθ_pos.le (sub_add_cancel 1 θ)
    simp only [smul_eq_mul, hcomb, hRmax, mul_zero, add_zero] at hconv
    have hmul_lt : (1 - θ) * (rateDistortionFunction P d (ENNReal.ofReal D₁)).toReal <
        1 * (rateDistortionFunction P d (ENNReal.ofReal D₁)).toReal :=
      mul_lt_mul_of_pos_right (sub_lt_self 1 hθ_pos) hR₁_real_pos
    linarith

/-- On `(dMin P d, dMax P d)`, `D ↦ (rateDistortionFunction P d (ENNReal.ofReal D)).toReal` is
strictly decreasing. -/
theorem strictAntiOn_toReal_rateDistortionFunction_Ioo [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) :
    StrictAntiOn (fun D ↦ (rateDistortionFunction P d (ENNReal.ofReal D)).toReal)
      (Set.Ioo (dMin P d) (dMax P d)) :=
  (strictAntiOn_toReal_rateDistortionFunction_Icc P d).mono Set.Ioo_subset_Icc_self

/-- On `[ENNReal.ofReal (dMin P d), ENNReal.ofReal (dMax P d)]`, `rateDistortionFunction P d` is
strictly decreasing in `ℝ≥0∞`. -/
theorem strictAntiOn_rateDistortionFunction_Icc [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) :
    StrictAntiOn (rateDistortionFunction P d)
      (Set.Icc (ENNReal.ofReal (dMin P d)) (ENNReal.ofReal (dMax P d))) := by
  intro D₁ hD₁ D₂ hD₂ h12
  have hD₂_top : D₂ ≠ ⊤ := (hD₂.2.trans_lt ENNReal.ofReal_lt_top).ne
  have hD₁_top : D₁ ≠ ⊤ := (hD₁.2.trans_lt ENNReal.ofReal_lt_top).ne
  have hlt_mm : ENNReal.ofReal (dMin P d) < ENNReal.ofReal (dMax P d) :=
    (hD₁.1.trans_lt h12).trans_le hD₂.2
  have hlt_mm_real : dMin P d < dMax P d :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (dMin_nonneg P d)).mp hlt_mm
  have hY : Nonempty Y := by
    by_contra hemp
    have _ : IsEmpty Y := not_nonempty_iff.mp hemp
    rw [dMin_eq_zero_of_isEmpty, dMax_eq_zero_of_isEmpty] at hlt_mm_real
    exact lt_irrefl 0 hlt_mm_real
  have hD₁_real : D₁.toReal ∈ Set.Icc (dMin P d) (dMax P d) :=
    ⟨(ENNReal.ofReal_le_iff_le_toReal hD₁_top).mp hD₁.1,
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hD₁.2).trans_eq
        (ENNReal.toReal_ofReal (dMax_nonneg P d))⟩
  have hD₂_real : D₂.toReal ∈ Set.Icc (dMin P d) (dMax P d) :=
    ⟨(ENNReal.ofReal_le_iff_le_toReal hD₂_top).mp hD₂.1,
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hD₂.2).trans_eq
        (ENNReal.toReal_ofReal (dMax_nonneg P d))⟩
  have hreal_lt : D₁.toReal < D₂.toReal := ENNReal.toReal_strict_mono hD₂_top h12
  have hanti := strictAntiOn_toReal_rateDistortionFunction_Icc P d hD₁_real hD₂_real hreal_lt
  dsimp only at hanti
  rw [ENNReal.ofReal_toReal hD₁_top, ENNReal.ofReal_toReal hD₂_top] at hanti
  have hR₁_top : rateDistortionFunction P d D₁ ≠ ⊤ :=
    (rateDistortionFunction_ne_top_iff P d D₁).mpr hD₁.1
  have hR₂_top : rateDistortionFunction P d D₂ ≠ ⊤ :=
    (rateDistortionFunction_ne_top_iff P d D₂).mpr hD₂.1
  exact (ENNReal.toReal_lt_toReal hR₂_top hR₁_top).mp hanti

/-- On `(ENNReal.ofReal (dMin P d), ENNReal.ofReal (dMax P d))`, `rateDistortionFunction P d` is
strictly decreasing in `ℝ≥0∞`. -/
theorem strictAntiOn_rateDistortionFunction_Ioo [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) :
    StrictAntiOn (rateDistortionFunction P d)
      (Set.Ioo (ENNReal.ofReal (dMin P d)) (ENNReal.ofReal (dMax P d))) :=
  (strictAntiOn_rateDistortionFunction_Icc P d).mono Set.Ioo_subset_Icc_self

end ConvexityAndStrictDecrease

/-! ### Section 6.1: Right continuity of `rateDistortionFunction` -/

section RightContinuity

variable {X Y : Type*}

private lemma isCompact_channelPolytope [Fintype Y] :
    IsCompact {w : X → Y → ℝ | (∀ x y, 0 ≤ w x y) ∧ ∀ x, ∑ y : Y, w x y = 1} := by
  have hK_eq : {w : X → Y → ℝ | (∀ x y, 0 ≤ w x y) ∧ ∀ x, ∑ y : Y, w x y = 1} =
      (⋂ x : X, ⋂ y : Y, {w : X → Y → ℝ | 0 ≤ w x y}) ∩
        (⋂ x : X, {w : X → Y → ℝ | ∑ y : Y, w x y = 1}) := by
    ext w; simp
  have hK_closed :
      IsClosed {w : X → Y → ℝ | (∀ x y, 0 ≤ w x y) ∧ ∀ x, ∑ y : Y, w x y = 1} := by
    rw [hK_eq]
    exact (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_iInter fun x ↦ isClosed_eq (by fun_prop) continuous_const)
  exact isCompact_Icc.of_isClosed_subset hK_closed fun w ⟨hw0, hw1⟩ ↦
    ⟨hw0, fun x y ↦ (Finset.single_le_sum (fun y' _ ↦ hw0 x y') (Finset.mem_univ y)).trans_eq
      (hw1 x)⟩

private lemma exists_channel_of_polytope [Fintype Y] {w : X → Y → ℝ}
    (hw0 : ∀ x y, 0 ≤ w x y) (hw1 : ∀ x, ∑ y : Y, w x y = 1) :
    ∃ W : X → PMF Y, ∀ x y, (W x y).toReal = w x y :=
  ⟨fun x ↦ PMF.ofFintype (fun y ↦ ENNReal.ofReal (w x y)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hw0 x y, hw1 x, ENNReal.ofReal_one]),
    fun x y ↦ by rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw0 x y)]⟩

private def polyDist [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (w : X → Y → ℝ) : ℝ :=
  ∑ x : X, ∑ y : Y, (P x).toReal * w x y * (d x y : ℝ)

private def polyMutualInfoNat [Fintype X] [Fintype Y]
    (P : PMF X) (w : X → Y → ℝ) : ℝ :=
  (∑ y : Y, Real.negMulLog (∑ x : X, (P x).toReal * w x y)) -
    ∑ x : X, (P x).toReal * ∑ y : Y, Real.negMulLog (w x y)

private lemma continuous_polyDist [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) :
    Continuous (polyDist P d) := by
  unfold polyDist; fun_prop

private lemma continuous_polyMutualInfoNat [Fintype X] [Fintype Y] (P : PMF X) :
    Continuous (polyMutualInfoNat (Y := Y) P) := by
  unfold polyMutualInfoNat; fun_prop

private lemma polyDist_channel [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (W : X → PMF Y) :
    ENNReal.ofReal (polyDist P d (fun x y ↦ (W x y).toReal)) = expectedDistortionSingle P W d := by
  rw [expectedDistortionSingle_eq_ofReal, InformationTheory.expectedDistortion_def]
  simp [polyDist, distortionToReal_apply]

private lemma polyMutualInfoNat_channel [Fintype X] [Fintype Y]
    (P : PMF X) (W : X → PMF Y) :
    ENNReal.ofReal (polyMutualInfoNat (Y := Y) P (fun x y ↦ (W x y).toReal)) =
      mutualInformation (inducedJoint P W) := by
  rw [mutualInformation_inducedJoint_eq_ofReal]
  refine congrArg ENNReal.ofReal ?_
  unfold polyMutualInfoNat
  rw [InformationTheory.channelMutualInfoNat_eq_sub_pmfShannonEntropyReal,
    InformationTheory.pmfShannonEntropyReal_def]
  simp_rw [← InformationTheory.toReal_channelOutputPMF_apply,
    InformationTheory.pmfShannonEntropyReal_def]

/-- Predicate asserting right continuity of `rateDistortionFunction P d` at distortion threshold
`D : ℝ≥0∞`. -/
def rateDistortionRightContinuousAt [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞) : Prop :=
  Tendsto (fun ε : ℝ≥0∞ ↦ rateDistortionFunction P d (D + ε))
    (nhdsWithin (0 : ℝ≥0∞) (Set.Ioi 0)) (nhds (rateDistortionFunction P d D))

/-- Definitional unfolding of `rateDistortionRightContinuousAt`. -/
lemma rateDistortionRightContinuousAt_def [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞) :
    rateDistortionRightContinuousAt P d D ↔
      Tendsto (fun ε : ℝ≥0∞ ↦ rateDistortionFunction P d (D + ε))
        (nhdsWithin (0 : ℝ≥0∞) (Set.Ioi 0)) (nhds (rateDistortionFunction P d D)) := by
  exact Iff.rfl

/-- `rateDistortionFunction P d` is right continuous at every distortion threshold `D : ℝ≥0∞`. -/
theorem rateDistortionRightContinuousAt_all [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞) :
    rateDistortionRightContinuousAt P d D := by
  rw [rateDistortionRightContinuousAt_def]
  rcases isEmpty_or_nonempty Y with hY | hY
  · have hconst : (fun ε : ℝ≥0∞ ↦ rateDistortionFunction P d (D + ε)) =
        fun _ ↦ rateDistortionFunction P d D := by
      funext ε
      rw [rateDistortionFunction_eq_top_of_isEmpty, rateDistortionFunction_eq_top_of_isEmpty]
    rw [hconst]
    exact tendsto_const_nhds
  rcases eq_or_ne D ⊤ with rfl | hDtop
  · simp only [top_add]
    exact tendsto_const_nhds
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    have ha_top : a ≠ ⊤ := (ha.trans_le le_top).ne
    let K : Set (X → Y → ℝ) :=
      {w | (∀ x y, 0 ≤ w x y) ∧ ∀ x, ∑ y : Y, w x y = 1}
    let K_le : Set (X → Y → ℝ) := K ∩ {w | polyMutualInfoNat (Y := Y) P w ≤ a.toReal}
    have hK_le_compact : IsCompact K_le :=
      isCompact_channelPolytope.of_isClosed_subset
        (isCompact_channelPolytope.isClosed.inter
          (isClosed_le (continuous_polyMutualInfoNat (Y := Y) P) continuous_const))
        Set.inter_subset_left
    rcases K_le.eq_empty_or_nonempty with hK_empty | hK_ne
    · refine Eventually.of_forall fun ε ↦ ?_
      by_contra! hle
      have hfin_eps : rateDistortionFunction P d (D + ε) ≠ ⊤ :=
        (hle.trans_lt (lt_top_iff_ne_top.mpr ha_top)).ne
      obtain ⟨W, _, hW_mi⟩ := rateDistortionFunction_attained P d hfin_eps
      have hW_mem : (fun x y ↦ (W x y).toReal) ∈ K_le := by
        refine ⟨⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun x ↦ (W x).sum_toReal_eq_one⟩, ?_⟩
        have h1 : ENNReal.ofReal (polyMutualInfoNat (Y := Y) P (fun x y ↦ (W x y).toReal)) ≤ a :=
          by rw [polyMutualInfoNat_channel]; exact hW_mi.trans_le hle
        exact (ENNReal.ofReal_le_iff_le_toReal ha_top).mp h1
      rw [hK_empty] at hW_mem
      exact hW_mem
    · obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
        hK_le_compact.exists_isMinOn hK_ne (continuous_polyDist P d).continuousOn
      let Dstar : ℝ := polyDist P d w₀
      have hD_lt_star : D.toReal < Dstar := by
        obtain ⟨W₀, hW₀⟩ := exists_channel_of_polytope hw₀_mem.1.1 hw₀_mem.1.2
        have hw₀_eq : (fun x y ↦ (W₀ x y).toReal) = w₀ := funext fun x ↦ funext (hW₀ x)
        have hW₀_mi : mutualInformation (inducedJoint P W₀) ≤ a := by
          rw [← polyMutualInfoNat_channel, hw₀_eq]
          exact (ENNReal.ofReal_le_iff_le_toReal ha_top).mpr hw₀_mem.2
        have hnot : ¬ expectedDistortionSingle P W₀ d ≤ D := fun hle ↦
          ha.not_ge ((rateDistortionFunction_le_of_le hle).trans hW₀_mi)
        have hlt_enn : D < ENNReal.ofReal Dstar := by
          dsimp only [Dstar]
          rw [← hw₀_eq, polyDist_channel]
          exact not_le.mp hnot
        have hofReal : ENNReal.ofReal D.toReal < ENNReal.ofReal Dstar := by
          rwa [ENNReal.ofReal_toReal hDtop]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mp hofReal
      let δ : ℝ≥0∞ := ENNReal.ofReal ((Dstar - D.toReal) / 2)
      have hδ_pos : 0 < δ := ENNReal.ofReal_pos.mpr (half_pos (sub_pos.mpr hD_lt_star))
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ_pos)] with ε hε
      have hDe_lt : D + ε < ENNReal.ofReal Dstar := by
        have h1 : D + ε < ENNReal.ofReal D.toReal + δ := by
          conv_lhs => rw [← ENNReal.ofReal_toReal hDtop]
          exact ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hε
        refine h1.trans_le ?_
        rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (half_pos (sub_pos.mpr hD_lt_star)).le]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      by_contra! hle
      have hfin_eps : rateDistortionFunction P d (D + ε) ≠ ⊤ :=
        (hle.trans_lt (lt_top_iff_ne_top.mpr ha_top)).ne
      obtain ⟨W, hW_dist, hW_mi⟩ := rateDistortionFunction_attained P d hfin_eps
      have hW_mem : (fun x y ↦ (W x y).toReal) ∈ K_le := by
        refine ⟨⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun x ↦ (W x).sum_toReal_eq_one⟩, ?_⟩
        have h1 : ENNReal.ofReal (polyMutualInfoNat (Y := Y) P (fun x y ↦ (W x y).toReal)) ≤ a :=
          by rw [polyMutualInfoNat_channel]; exact hW_mi.trans_le hle
        exact (ENNReal.ofReal_le_iff_le_toReal ha_top).mp h1
      have hstar_le : Dstar ≤ polyDist P d (fun x y ↦ (W x y).toReal) := hw₀_min hW_mem
      have hofReal_le : ENNReal.ofReal Dstar ≤ expectedDistortionSingle P W d := by
        rw [← polyDist_channel]
        exact ENNReal.ofReal_le_ofReal hstar_le
      exact (hofReal_le.trans hW_dist).not_gt hDe_lt
  · intro b hb
    exact Eventually.of_forall fun ε ↦
      (rateDistortionFunction_anti P d le_self_add).trans_lt hb

end RightContinuity

end

end

end Papers.arxiv_2610_22404
