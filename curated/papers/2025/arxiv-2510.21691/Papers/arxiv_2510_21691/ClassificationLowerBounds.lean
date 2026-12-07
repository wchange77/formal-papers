module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Berman, Jacob Ginesin, Marco Pacini,
   Robin Walters, "On Uncertainty Calibration for Equivariant Functions", arXiv:2510.21691 (v4),
   https://arxiv.org/abs/2510.21691. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2510_21691.ClassificationUpperBounds

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Minority Orbit Dissent, Invariant ECE Lower Bounds, and Sample Concentration

This module formalizes Section 4.5 (classification error upper bounds via minority orbit dissent
and invariant expected calibration error lower bounds) and Appendix C (finite-sample binning
estimators and Hoeffding sample calibration concentration) of Edward Berman, Jacob Ginesin, Marco
Pacini, and Robin Walters, *On Uncertainty Calibration for Equivariant Functions*
(`arXiv:2510.21691v4`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.21691».orbitErr_le_minorityOrbitDissent`,
  `Papers.«arxiv-2510.21691».errCls_withDensity_le_integral_minorityOrbitDissent`,
  `Papers.«arxiv-2510.21691».accCls_withDensity_ge_one_sub_integral_minorityOrbitDissent`:
  minority label orbit dissent upper bound on classification error and lower bound on accuracy.
* `Papers.«arxiv-2510.21691».minorityOrbitDissent_eq_orbitDensity_of_omits_label`,
  `Papers.«arxiv-2510.21691».counterexample_nt_note_zero_claim`: identity `κ(Gx) = p(Gx)` when an
  orbit omits a label, and discrete witness refuting the literal `κ(Gx) = 0` wording.
* `Papers.«arxiv-2510.21691».ece_ge_integral_Icc_sub_of_fiberAcc_ge`,
  `Papers.«arxiv-2510.21691».ece_ge_integral_sub_of_fiber_minorityOrbitDissent`: invariant ECE
  lower bounds from fiberwise accuracy lower bounds and minority orbit dissent.
* `Papers.«arxiv-2510.21691».sampleBinAcc`, `Papers.«arxiv-2510.21691».sampleBinConf`,
  `Papers.«arxiv-2510.21691».sampleBinnedECE`,
  `Papers.«arxiv-2510.21691».sampleBinnedECE_mem_Icc`: finite-sample bin accuracy, bin
  confidence, and binned ECE estimator with `[0, 1]` range bounds.
* `Papers.«arxiv-2510.21691».pointwiseCE`, `Papers.«arxiv-2510.21691».pointwiseCE_mem_Icc`,
  `Papers.«arxiv-2510.21691».measure_abs_sampleCE_sub_ece_ge_le`,
  `Papers.«arxiv-2510.21691».measure_abs_sampleCE_sub_ece_gt_le`: pointwise sample calibration
  error and Hoeffding sample calibration concentration inequalities.

## Source correspondence

* Section 4.5, Proposition 3 `prop:cls_acc_up` (`main.tex:599-619`):
  `orbitErr_le_minorityOrbitDissent`, `errCls_withDensity_le_integral_minorityOrbitDissent`,
  `accCls_withDensity_ge_one_sub_integral_minorityOrbitDissent`.
* Section 4.5, Note `nt:note` (`main.tex:621-623`):
  `minorityOrbitDissent_eq_orbitDensity_of_omits_label`, `counterexample_nt_note_zero_claim`.
* Section 4.5, Theorem 2 `thm:ece_lb` (`main.tex:631-638`):
  `ece_ge_integral_Icc_sub_of_fiberAcc_ge`, `ece_ge_integral_sub_of_fiber_minorityOrbitDissent`.
* Appendix C, binning estimators `eq:acc`–`eq:approx` (`main.tex:1164-1171`):
  `sampleBinAcc`, `sampleBinConf`, `sampleBinnedECE`, `sampleBinAcc_mem_Icc`,
  `sampleBinConf_mem_Icc`, `sampleBinnedECE_mem_Icc`.
* Appendix C, sample calibration proposition (`sec:corollary_bins`, `main.tex:1174-1188`):
  `pointwiseCE`, `pointwiseCE_mem_Icc`, `measure_abs_sampleCE_sub_ece_ge_le`,
  `measure_abs_sampleCE_sub_ece_gt_le`.
-/

public section

namespace Papers.arxiv_2510_21691

open Function MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### Minority orbit dissent and invariant ECE lower bounds -/

section LowerBounds

/-- On each orbit `Gx`, the weighted classification error of a `G`-invariant classifier `h` is at
most the minority label total dissent `minorityOrbitDissent (orbitMeasure μG α) q f x`. -/
theorem orbitErr_le_minorityOrbitDissent
    {G X Y : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X]
    [Fintype Y] [Nonempty Y] {F : Set X} {μX ν : Measure X} {μG : Measure G} {α : X → G → ℝ}
    (hdec : IsOrbitDecomposition G F μX ν μG α)
    {q : X → ℝ} {f h : X → Y} (hh : IsInvariant G h) (x : X)
    (hm_err : AEStronglyMeasurable
      (fun z ↦ q z * {w : X | f w ≠ h w}.indicator (1 : X → ℝ) z) (orbitMeasure μG α x))
    (hm_y : AEStronglyMeasurable
      (fun z ↦ q z * {w : X | f w ≠ h x}.indicator (1 : X → ℝ) z) (orbitMeasure μG α x)) :
    ∫ z, q z * {w : X | f w ≠ h w}.indicator (1 : X → ℝ) z ∂orbitMeasure μG α x ≤
      minorityOrbitDissent (orbitMeasure μG α) q f x := by
  rw [isInvariant_iff] at hh
  refine ( ?_ : _ = ∫ z, q z * {w : X | f w ≠ h x}.indicator (1 : X → ℝ) z
      ∂orbitMeasure μG α x).trans_le (le_minorityOrbitDissent (orbitMeasure μG α) q f x (h x))
  rw [integral_orbitMeasure_real (hdec.measurable_smul_left x) (hdec.measurable_weight_apply x)
      (hdec.weight_nonneg x) hm_err,
    integral_orbitMeasure_real (hdec.measurable_smul_left x) (hdec.measurable_weight_apply x)
      (hdec.weight_nonneg x) hm_y]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  have hhx : h (g • x) = h x := hh g x
  by_cases hfg : f (g • x) = h x <;> simp [Set.indicator, hhx, hfg]

/-- For any `G`-invariant classifier `h : X → Y`, the classification error under
`μX.withDensity (ENNReal.ofReal ∘ q)` is at most the transversal integral of the minority label
total dissent `∫ x in F, minorityOrbitDissent (orbitMeasure μG α) q f x ∂ν`. -/
theorem errCls_withDensity_le_integral_minorityOrbitDissent
    {G X Y : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X]
    [Fintype Y] [Nonempty Y] [TopologicalSpace Y] [DiscreteTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {F : Set X} {μX ν : Measure X} {μG : Measure G} [SFinite μG] {α : X → G → ℝ}
    (hdec : IsOrbitDecomposition G F μX ν μG α)
    {q : X → ℝ} (hq_meas : Measurable q) (hq_nn : ∀ x, 0 ≤ q x) (hq_int : Integrable q μX)
    {f h : X → Y} (hf : Measurable f) (hh_meas : Measurable h) (hh_inv : IsInvariant G h) :
    errCls (μX.withDensity fun x ↦ ENNReal.ofReal (q x)) f h ≤
      ∫ x in F, minorityOrbitDissent (orbitMeasure μG α) q f x ∂ν := by
  have hmeas_orb : Measurable (orbitMeasure μG α) := hdec.measurable_orbitMeasure
  have hdiag : MeasurableSet {p : Y × Y | p.1 ≠ p.2} := isOpen_discrete _ |>.measurableSet
  have hset_err : MeasurableSet {z : X | f z ≠ h z} := hdiag.preimage (hf.prodMk hh_meas)
  have herr_eq : errCls (μX.withDensity fun x ↦ ENNReal.ofReal (q x)) f h =
      ∫ x, q x * {z : X | f z ≠ h z}.indicator (1 : X → ℝ) x ∂μX := by
    rw [errCls_def, integral_withDensity_eq_integral_toReal_smul hq_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [ENNReal.toReal_ofReal (hq_nn x)]
  have herr_int : Integrable (fun x ↦ q x * {z : X | f z ≠ h z}.indicator (1 : X → ℝ) x) μX := by
    refine hq_int.mono' (hq_meas.mul (measurable_const.indicator hset_err)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_nn x)]
    by_cases hx : f x = h x <;> simp [hx, hq_nn x]
  rw [herr_eq, hdec.integral_eq hmeas_orb.aemeasurable herr_int]
  have horb_int : IntegrableOn
      (fun x ↦ ∫ z, q z * {w : X | f w ≠ h w}.indicator (1 : X → ℝ) z ∂orbitMeasure μG α x)
      F ν :=
    hdec.integrable_orbitIntegral hmeas_orb herr_int
  have hq_orb_int : IntegrableOn (orbitDensity (orbitMeasure μG α) q) F ν := by
    rw [funext (orbitDensity_def _ _)]
    exact hdec.integrable_orbitIntegral hmeas_orb hq_int
  have hdiss_meas_sup :=
    measurable_minorityOrbitDissent hdec hq_meas hf
  have hdiss_le_dens : ∀ᵐ x ∂ν.restrict F,
      ‖minorityOrbitDissent (orbitMeasure μG α) q f x‖ ≤
        orbitDensity (orbitMeasure μG α) q x := by
    have hq_ae : ∀ᵐ x ∂ν.restrict F, Integrable q (orbitMeasure μG α x) := by
      have hq_bind : Integrable q (ν.bind (orbitMeasure μG α)) := hdec.bind_eq ▸ hq_int
      rw [hdec.restrict_eq_self]
      exact (Measure.integrable_bind_iff hmeas_orb hq_bind.aestronglyMeasurable).1
        hq_bind |>.1
    filter_upwards [hq_ae] with x hqx
    have hnn : 0 ≤ minorityOrbitDissent (orbitMeasure μG α) q f x := by
      obtain ⟨y₀⟩ := ‹Nonempty Y›
      exact (integral_nonneg fun z ↦ mul_nonneg (hq_nn z)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z)).trans
        (le_minorityOrbitDissent (orbitMeasure μG α) q f x y₀)
    rw [Real.norm_of_nonneg hnn, minorityOrbitDissent_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun y _ ↦ ?_
    have hy_set : MeasurableSet {w : X | f w ≠ y} :=
      hdiag.preimage (hf.prodMk measurable_const)
    have hy_int : Integrable (fun z ↦ q z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z)
        (orbitMeasure μG α x) := by
      refine hqx.mono' (hq_meas.mul (measurable_const.indicator hy_set)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_nn z)]
      by_cases hz : f z = y <;> simp [hz, hq_nn z]
    rw [orbitDensity_def]
    exact integral_mono hy_int hqx fun z ↦ by
      by_cases hz : f z = y <;> simp [hz, hq_nn z]
  have hdiss_int : IntegrableOn (minorityOrbitDissent (orbitMeasure μG α) q f) F ν :=
    hq_orb_int.mono' hdiss_meas_sup.aestronglyMeasurable hdiss_le_dens
  have hle_pt : ∀ x : X,
      ∫ z, q z * {w : X | f w ≠ h w}.indicator (1 : X → ℝ) z ∂orbitMeasure μG α x ≤
        minorityOrbitDissent (orbitMeasure μG α) q f x := by
    intro x
    have hy_set : MeasurableSet {w : X | f w ≠ h x} :=
      hdiag.preimage (hf.prodMk measurable_const)
    have hm1 : Measurable fun z ↦ q z * {w : X | f w ≠ h w}.indicator (1 : X → ℝ) z :=
      hq_meas.mul (measurable_const.indicator hset_err)
    have hm2 : Measurable fun z ↦ q z * {w : X | f w ≠ h x}.indicator (1 : X → ℝ) z :=
      hq_meas.mul (measurable_const.indicator hy_set)
    exact orbitErr_le_minorityOrbitDissent hdec hh_inv x
      hm1.aestronglyMeasurable hm2.aestronglyMeasurable
  exact integral_mono_ae horb_int hdiss_int (ae_of_all _ hle_pt)

/-- On a probability space `μX.withDensity (ENNReal.ofReal ∘ q)`, the classification accuracy of
any `G`-invariant classifier `h : X → Y` is bounded below by
`1 - ∫ x in F, minorityOrbitDissent (orbitMeasure μG α) q f x ∂ν`. -/
theorem accCls_withDensity_ge_one_sub_integral_minorityOrbitDissent
    {G X Y : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X]
    [Fintype Y] [Nonempty Y] [TopologicalSpace Y] [DiscreteTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {F : Set X} {μX ν : Measure X} {μG : Measure G} [SFinite μG] {α : X → G → ℝ}
    (hdec : IsOrbitDecomposition G F μX ν μG α)
    {q : X → ℝ} (hq_meas : Measurable q) (hq_nn : ∀ x, 0 ≤ q x) (hq_int : Integrable q μX)
    [IsProbabilityMeasure (μX.withDensity fun x ↦ ENNReal.ofReal (q x))]
    {f h : X → Y} (hf : Measurable f) (hh_meas : Measurable h) (hh_inv : IsInvariant G h) :
    1 - ∫ x in F, minorityOrbitDissent (orbitMeasure μG α) q f x ∂ν ≤
      accCls (μX.withDensity fun x ↦ ENNReal.ofReal (q x)) f h := by
  have hdiag_eq : MeasurableSet {p : Y × Y | p.1 = p.2} := isOpen_discrete _ |>.measurableSet
  have hset_eq : MeasurableSet {z : X | f z = h z} := hdiag_eq.preimage (hf.prodMk hh_meas)
  have hsum := accCls_add_errCls (μX.withDensity fun x ↦ ENNReal.ofReal (q x)) hset_eq
  have herr := errCls_withDensity_le_integral_minorityOrbitDissent hdec
    hq_meas hq_nn hq_int hf hh_meas hh_inv
  linarith

/-- If an orbit measure `orb x` omits at least one label `y₀ : Y` almost everywhere
(`∀ᵐ z ∂orb x, f z ≠ y₀`), then its minority label total dissent equals the full orbit density
`orbitDensity orb q x`. -/
theorem minorityOrbitDissent_eq_orbitDensity_of_omits_label
    {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (orb : X → Measure X) {q : X → ℝ} (hq_meas : Measurable q) (hq_nn : ∀ z, 0 ≤ q z)
    {x : X} (hq_int : Integrable q (orb x))
    {f : X → Y} (hf : Measurable f) {y₀ : Y} (homit : ∀ᵐ z ∂orb x, f z ≠ y₀) :
    minorityOrbitDissent orb q f x = orbitDensity orb q x := by
  have hdiag : MeasurableSet {p : Y × Y | p.1 ≠ p.2} := isOpen_discrete _ |>.measurableSet
  refine le_antisymm ?_ ?_
  · rw [minorityOrbitDissent_def, orbitDensity_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun y _ ↦ ?_
    have hy_set : MeasurableSet {w : X | f w ≠ y} :=
      hdiag.preimage (hf.prodMk measurable_const)
    have hy_int : Integrable (fun z ↦ q z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z) (orb x) :=
      hq_int.mono' (hq_meas.mul (measurable_const.indicator hy_set)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_nn z)]
          by_cases hz : f z = y <;> simp [hz, hq_nn z])
    exact integral_mono hy_int hq_int fun z ↦ by
      by_cases hz : f z = y <;> simp [hz, hq_nn z]
  · refine ( ?_ : orbitDensity orb q x =
        ∫ z, q z * {w : X | f w ≠ y₀}.indicator (1 : X → ℝ) z ∂orb x).trans_le
      (le_minorityOrbitDissent orb q f x y₀)
    rw [orbitDensity_def]
    refine integral_congr_ae ?_
    filter_upwards [homit] with z hz
    simp [hz]

/-- Concrete witness on a two-point transitive orbit (`X = Bool`) with uniform probability mass
`q = 1 / 2` and `3`-class ground-truth labels `Y = Fin 3` omitting class `2`: every orbit omits at
least one label, yet `minorityOrbitDissent (fun _ ↦ Measure.count) q f b = 1 ≠ 0`. -/
theorem counterexample_nt_note_zero_claim :
    ∃ (q : Bool → ℝ) (f : Bool → Fin 3),
      (∀ b, 0 < q b) ∧ (∑ b : Bool, q b = 1) ∧
      (∃ y₀ : Fin 3, ∀ z : Bool, f z ≠ y₀) ∧
      (∀ b : Bool,
        minorityOrbitDissent (fun _ ↦ Measure.count) q f b = 1 ∧
        minorityOrbitDissent (fun _ ↦ Measure.count) q f b ≠ 0) := by
  refine ⟨fun _ ↦ 1 / 2, fun b ↦ if b then 0 else 1, fun _ ↦ by norm_num, by norm_num,
    ⟨2, fun z ↦ by cases z <;> decide⟩, fun b ↦ ?_⟩
  have h1 : minorityOrbitDissent (fun _ : Bool ↦ Measure.count) (fun _ ↦ (1 / 2 : ℝ))
      (fun z : Bool ↦ if z then (0 : Fin 3) else 1) b = 1 := by
    have hq_int : Integrable (fun _ : Bool ↦ (1 / 2 : ℝ)) Measure.count :=
      Integrable.of_finite
    rw [minorityOrbitDissent_eq_orbitDensity_of_omits_label
      (fun _ ↦ Measure.count) measurable_const (fun _ ↦ by norm_num) hq_int
      Measurable.of_discrete (y₀ := (2 : Fin 3))
      (ae_of_all _ fun z ↦ by cases z <;> decide),
      orbitDensity_def, integral_const, Measure.real, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_bool]
    norm_num
  exact ⟨h1, by rw [h1]; norm_num⟩

/-- If `m ≤ fiberAcc κ f (Prod.fst ∘ h) p` holds for `μP`-almost every confidence value `p`, then
`∫ p in Icc 0 m, (m - p) ∂μP ≤ ece μP κ f h`. -/
theorem ece_ge_integral_Icc_sub_of_fiberAcc_ge {X Y : Type*} [MeasurableSpace X]
    {μP : Measure ℝ} [IsProbabilityMeasure μP]
    {κ : ℝ → Measure X} (hprob : ∀ᵐ p ∂μP, IsProbabilityMeasure (κ p))
    {f : X → Y} {h : X → Y × ℝ}
    (hacc_meas : AEStronglyMeasurable (fiberAcc κ f (Prod.fst ∘ h)) μP)
    (hid : Integrable (id : ℝ → ℝ) μP)
    {m : ℝ} (hm_le : ∀ᵐ p ∂μP, m ≤ fiberAcc κ f (Prod.fst ∘ h) p) :
    ∫ p in Icc 0 m, (m - p) ∂μP ≤ ece μP κ f h := by
  rcases lt_or_ge m 0 with hm_neg | hm_nn
  · rw [Icc_eq_empty (not_le.2 hm_neg), Measure.restrict_empty, integral_zero_measure]
    exact ece_nonneg μP κ f h
  · have ha_int : Integrable (fiberAcc κ f (Prod.fst ∘ h)) μP :=
      integrable_fiberAcc_of_aestronglyMeasurable hprob hacc_meas
    have hece_int : Integrable (fun p ↦ |fiberAcc κ f (Prod.fst ∘ h) p - p|) μP :=
      (ha_int.sub hid).norm
    have hsub_int : IntegrableOn (fun p : ℝ ↦ m - p) (Icc 0 m) μP :=
      ((integrable_const m).sub hid).integrableOn
    rw [ece_def, ← integral_indicator measurableSet_Icc]
    refine integral_mono_ae (hsub_int.integrable_indicator measurableSet_Icc) hece_int ?_
    filter_upwards [hm_le] with p hp_m
    by_cases hp : p ∈ Icc 0 m
    · rw [Set.indicator_of_mem hp]
      have hmp : m - p ≤ fiberAcc κ f (Prod.fst ∘ h) p - p := by linarith
      exact hmp.trans (le_abs_self _)
    · rw [Set.indicator_of_notMem hp]
      exact abs_nonneg _

/-- If on `μP`-almost every fiber `p`, `κ p = (μFp p).withDensity (qp p)` is a probability measure
equipped with an orbit decomposition and `m` lower-bounds
`1 - ∫ x in Fp p, minorityOrbitDissent (orbitMeasure μG (αp p)) (qp p) f x ∂νp p`, then
`∫ p in Icc 0 m, (m - p) ∂μP ≤ ece μP κ f h`. -/
theorem ece_ge_integral_sub_of_fiber_minorityOrbitDissent
    {G X Y : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X]
    [Fintype Y] [Nonempty Y] [TopologicalSpace Y] [DiscreteTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {μP : Measure ℝ} [IsProbabilityMeasure μP] {κ : ℝ → Measure X}
    (hprob : ∀ᵐ p ∂μP, IsProbabilityMeasure (κ p))
    {Fp : ℝ → Set X} {μFp νp : ℝ → Measure X} {μG : Measure G} [SFinite μG]
    {αp : ℝ → X → G → ℝ} {qp : ℝ → X → ℝ}
    {f : X → Y} (hf : Measurable f) {h : X → Y × ℝ}
    (hhY_meas : Measurable (Prod.fst ∘ h)) (hhY_inv : IsInvariant G (Prod.fst ∘ h))
    (hacc_meas : AEStronglyMeasurable (fiberAcc κ f (Prod.fst ∘ h)) μP)
    (hid : Integrable (id : ℝ → ℝ) μP) {m : ℝ}
    (hfiber : ∀ᵐ p ∂μP,
      κ p = (μFp p).withDensity (fun x ↦ ENNReal.ofReal (qp p x)) ∧
        IsOrbitDecomposition G (Fp p) (μFp p) (νp p) μG (αp p) ∧
        Measurable (qp p) ∧ (∀ x, 0 ≤ qp p x) ∧ Integrable (qp p) (μFp p) ∧
        m ≤ 1 - ∫ x in Fp p, minorityOrbitDissent (orbitMeasure μG (αp p)) (qp p) f x ∂νp p) :
    ∫ p in Icc 0 m, (m - p) ∂μP ≤ ece μP κ f h := by
  refine ece_ge_integral_Icc_sub_of_fiberAcc_ge hprob hacc_meas hid ?_
  filter_upwards [hprob, hfiber] with p hκp ⟨hκ_eq, hdec, hqp_meas, hqp_nn, hqp_int, hm_le⟩
  have hκp' : IsProbabilityMeasure ((μFp p).withDensity fun x ↦ ENNReal.ofReal (qp p x)) :=
    hκ_eq ▸ hκp
  have hacc_ge := @accCls_withDensity_ge_one_sub_integral_minorityOrbitDissent
    G X Y _ _ _ _ _ _ _ _ _ _ (Fp p) (μFp p) (νp p) μG _ (αp p) hdec
    (qp p) hqp_meas hqp_nn hqp_int hκp' f (Prod.fst ∘ h) hf hhY_meas hhY_inv
  rw [fiberAcc_def, hκ_eq]
  exact hm_le.trans hacc_ge

end LowerBounds

/-! ### Finite-sample binning estimators and Hoeffding sample calibration concentration -/

section SampleConcentration

/-- Empirical classification accuracy `|Bm|⁻¹ ∑_{i ∈ Bm} 1(f(x_i) = h_Y(x_i))` on a finite sample
index bin `Bm : Finset (Fin n)`. -/
noncomputable def sampleBinAcc {X Y : Type*} {n : ℕ}
    (x : Fin n → X) (f : X → Y) (h : X → Y × ℝ) (Bm : Finset (Fin n)) : ℝ :=
  (Bm.card : ℝ)⁻¹ * ∑ i ∈ Bm, {z : X | f z = (h z).1}.indicator (1 : X → ℝ) (x i)

/-- Definitional unfolding of `sampleBinAcc`. -/
theorem sampleBinAcc_def {X Y : Type*} {n : ℕ}
    (x : Fin n → X) (f : X → Y) (h : X → Y × ℝ) :
    sampleBinAcc x f h =
      fun Bm ↦
        (Bm.card : ℝ)⁻¹ * ∑ i ∈ Bm, {z : X | f z = (h z).1}.indicator (1 : X → ℝ) (x i) := by
  rfl

@[simp]
theorem sampleBinAcc_apply {X Y : Type*} {n : ℕ}
    (x : Fin n → X) (f : X → Y) (h : X → Y × ℝ) (Bm : Finset (Fin n)) :
    sampleBinAcc x f h Bm =
      (Bm.card : ℝ)⁻¹ * ∑ i ∈ Bm, {z : X | f z = (h z).1}.indicator (1 : X → ℝ) (x i) := by
  rfl

/-- Empirical average confidence `|Bm|⁻¹ ∑_{i ∈ Bm} h_P(x_i)` on a finite sample index bin
`Bm : Finset (Fin n)`. -/
noncomputable def sampleBinConf {X Y : Type*} {n : ℕ}
    (x : Fin n → X) (h : X → Y × ℝ) (Bm : Finset (Fin n)) : ℝ :=
  (Bm.card : ℝ)⁻¹ * ∑ i ∈ Bm, (h (x i)).2

/-- Definitional unfolding of `sampleBinConf`. -/
theorem sampleBinConf_def {X Y : Type*} {n : ℕ}
    (x : Fin n → X) (h : X → Y × ℝ) :
    sampleBinConf x h = fun Bm ↦ (Bm.card : ℝ)⁻¹ * ∑ i ∈ Bm, (h (x i)).2 := by
  rfl

@[simp]
theorem sampleBinConf_apply {X Y : Type*} {n : ℕ}
    (x : Fin n → X) (h : X → Y × ℝ) (Bm : Finset (Fin n)) :
    sampleBinConf x h Bm = (Bm.card : ℝ)⁻¹ * ∑ i ∈ Bm, (h (x i)).2 := by
  rfl

/-- Finite-sample binned expected calibration error estimator
`∑_{m : Fin M} (|B_m| / n) |acc(B_m) - conf(B_m)|`. -/
noncomputable def sampleBinnedECE {X Y : Type*} {n M : ℕ}
    (x : Fin n → X) (f : X → Y) (h : X → Y × ℝ) (B : Fin M → Finset (Fin n)) : ℝ :=
  ∑ m : Fin M, ((B m).card : ℝ) / (n : ℝ) * |sampleBinAcc x f h (B m) - sampleBinConf x h (B m)|

/-- Definitional unfolding of `sampleBinnedECE`. -/
theorem sampleBinnedECE_def {X Y : Type*} {n M : ℕ}
    (x : Fin n → X) (f : X → Y) (h : X → Y × ℝ) :
    sampleBinnedECE x f h =
      fun B : Fin M → Finset (Fin n) ↦
        ∑ m : Fin M,
          ((B m).card : ℝ) / (n : ℝ) * |sampleBinAcc x f h (B m) - sampleBinConf x h (B m)| := by
  rfl

@[simp]
theorem sampleBinnedECE_apply {X Y : Type*} {n M : ℕ}
    (x : Fin n → X) (f : X → Y) (h : X → Y × ℝ) (B : Fin M → Finset (Fin n)) :
    sampleBinnedECE x f h B =
      ∑ m : Fin M,
        ((B m).card : ℝ) / (n : ℝ) * |sampleBinAcc x f h (B m) - sampleBinConf x h (B m)| := by
  rfl

/-- The empirical bin accuracy `sampleBinAcc x f h Bm` always lies in `[0, 1]`. -/
theorem sampleBinAcc_mem_Icc {X Y : Type*} {n : ℕ}
    (x : Fin n → X) (f : X → Y) (h : X → Y × ℝ) (Bm : Finset (Fin n)) :
    sampleBinAcc x f h Bm ∈ Icc (0 : ℝ) 1 := by
  rw [sampleBinAcc_apply]
  rcases Bm.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hpos : (0 : ℝ) < Bm.card := Nat.cast_pos.2 hne.card_pos
    have h0 : 0 ≤ ∑ i ∈ Bm, {z : X | f z = (h z).1}.indicator (1 : X → ℝ) (x i) :=
      Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have h1 : (∑ i ∈ Bm, {z : X | f z = (h z).1}.indicator (1 : X → ℝ) (x i)) ≤ Bm.card := by
      calc (∑ i ∈ Bm, {z : X | f z = (h z).1}.indicator (1 : X → ℝ) (x i))
          ≤ ∑ _i ∈ Bm, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            by_cases hi : f (x i) = (h (x i)).1 <;> simp [hi]
        _ = Bm.card := by simp
    refine ⟨mul_nonneg (inv_nonneg.2 hpos.le) h0, ?_⟩
    calc (Bm.card : ℝ)⁻¹ * ∑ i ∈ Bm, {z : X | f z = (h z).1}.indicator (1 : X → ℝ) (x i)
        ≤ (Bm.card : ℝ)⁻¹ * Bm.card := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- When every sample confidence `(h (x i)).2` lies in `[0, 1]`, the empirical bin confidence
`sampleBinConf x h Bm` lies in `[0, 1]`. -/
theorem sampleBinConf_mem_Icc {X Y : Type*} {n : ℕ}
    (x : Fin n → X) {h : X → Y × ℝ} (hhP : ∀ i : Fin n, (h (x i)).2 ∈ Icc (0 : ℝ) 1)
    (Bm : Finset (Fin n)) :
    sampleBinConf x h Bm ∈ Icc (0 : ℝ) 1 := by
  rw [sampleBinConf_apply]
  rcases Bm.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hpos : (0 : ℝ) < Bm.card := Nat.cast_pos.2 hne.card_pos
    have h0 : 0 ≤ ∑ i ∈ Bm, (h (x i)).2 :=
      Finset.sum_nonneg fun i _ ↦ (hhP i).1
    have h1 : (∑ i ∈ Bm, (h (x i)).2) ≤ Bm.card := by
      calc (∑ i ∈ Bm, (h (x i)).2)
          ≤ ∑ _i ∈ Bm, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hhP i).2
        _ = Bm.card := by simp
    refine ⟨mul_nonneg (inv_nonneg.2 hpos.le) h0, ?_⟩
    calc (Bm.card : ℝ)⁻¹ * ∑ i ∈ Bm, (h (x i)).2
        ≤ (Bm.card : ℝ)⁻¹ * Bm.card := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- When the sample bins `B : Fin M → Finset (Fin n)` are pairwise disjoint and all sample
confidences `(h (x i)).2` lie in `[0, 1]`, the binned calibration estimator
`sampleBinnedECE x f h B` satisfies
`0 ≤ sampleBinnedECE x f h B ∧ sampleBinnedECE x f h B ≤ 1`. -/
theorem sampleBinnedECE_mem_Icc {X Y : Type*} {n M : ℕ}
    (x : Fin n → X) (f : X → Y) {h : X → Y × ℝ}
    (hhP : ∀ i : Fin n, (h (x i)).2 ∈ Icc (0 : ℝ) 1)
    {B : Fin M → Finset (Fin n)} (hdisj : Pairwise (Disjoint on B)) :
    0 ≤ sampleBinnedECE x f h B ∧ sampleBinnedECE x f h B ≤ 1 := by
  classical
  rw [sampleBinnedECE_apply]
  refine ⟨Finset.sum_nonneg fun m _ ↦
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (abs_nonneg _), ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have hdiff : ∀ m : Fin M, |sampleBinAcc x f h (B m) - sampleBinConf x h (B m)| ≤ 1 := by
      intro m
      obtain ⟨ha0, ha1⟩ := sampleBinAcc_mem_Icc x f h (B m)
      obtain ⟨hc0, hc1⟩ := sampleBinConf_mem_Icc x hhP (B m)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hcard_sum : (∑ m : Fin M, (B m).card) ≤ n := by
      have hbi : (Finset.univ.biUnion B).card = ∑ m : Fin M, (B m).card :=
        Finset.card_biUnion fun m₁ _ m₂ _ hne ↦ hdisj hne
      calc (∑ m : Fin M, (B m).card)
          = (Finset.univ.biUnion B).card := hbi.symm
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := Finset.card_fin n
    calc (∑ m : Fin M, ((B m).card : ℝ) / (n : ℝ) *
            |sampleBinAcc x f h (B m) - sampleBinConf x h (B m)|)
        ≤ ∑ m : Fin M, ((B m).card : ℝ) / (n : ℝ) * 1 :=
          Finset.sum_le_sum fun m _ ↦
            mul_le_mul_of_nonneg_left (hdiff m)
              (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
      _ = ((∑ m : Fin M, (B m).card : ℕ) : ℝ) / (n : ℝ) := by
          simp_rw [mul_one, ← Finset.sum_div, Nat.cast_sum]
      _ ≤ (n : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.2 hcard_sum) hn_pos.le
      _ = 1 := div_self hn_pos.ne'

/-- Pointwise sample calibration error `|fiberAcc κ f (Prod.fst ∘ h) (h x).2 - (h x).2|`
evaluated at a sample input `x : X`. -/
noncomputable def pointwiseCE {X Y : Type*} [MeasurableSpace X]
    (κ : ℝ → Measure X) (f : X → Y) (h : X → Y × ℝ) (x : X) : ℝ :=
  |fiberAcc κ f (Prod.fst ∘ h) (h x).2 - (h x).2|

/-- Definitional unfolding of `pointwiseCE`. -/
theorem pointwiseCE_def {X Y : Type*} [MeasurableSpace X]
    (κ : ℝ → Measure X) (f : X → Y) (h : X → Y × ℝ) :
    pointwiseCE κ f h = fun x ↦ |fiberAcc κ f (Prod.fst ∘ h) (h x).2 - (h x).2| := by rfl

@[simp]
theorem pointwiseCE_apply {X Y : Type*} [MeasurableSpace X]
    (κ : ℝ → Measure X) (f : X → Y) (h : X → Y × ℝ) (x : X) :
    pointwiseCE κ f h x = |fiberAcc κ f (Prod.fst ∘ h) (h x).2 - (h x).2| := by rfl

/-- Whenever `(h x).2 ∈ [0, 1]` and `κ (h x).2` is a probability measure, `pointwiseCE κ f h x`
lies in `[0, 1]`. -/
theorem pointwiseCE_mem_Icc {X Y : Type*} [MeasurableSpace X]
    (κ : ℝ → Measure X) (f : X → Y) (h : X → Y × ℝ) {x : X}
    (hp : (h x).2 ∈ Icc (0 : ℝ) 1) [IsProbabilityMeasure (κ (h x).2)] :
    pointwiseCE κ f h x ∈ Icc (0 : ℝ) 1 :=
  ⟨abs_nonneg _, abs_fiberAcc_sub_le_one κ f (Prod.fst ∘ h) hp⟩

/-- Hoeffding concentration inequality (`≥ ε` form) for empirical sample calibration error: for
`n` independent sample calibration values `pointwiseCE κ f h (Z i ω)` taking values in `[0, 1]`
with mean `ece μP κ f h`,
`P.real {ω | ε ≤ |n⁻¹ * ∑_{i < n} pointwiseCE κ f h (Z i ω) - ece μP κ f h|} ≤ 2 exp(-2 n ε²)`. -/
theorem measure_abs_sampleCE_sub_ece_ge_le
    {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {μP : Measure ℝ} {κ : ℝ → Measure X} {f : X → Y} {h : X → Y × ℝ}
    {Z : ℕ → Ω → X} {n : ℕ} (hn : 0 < n)
    (hindep : iIndepFun (fun i ω ↦ pointwiseCE κ f h (Z i ω)) P)
    (hmeas : ∀ i < n, AEMeasurable (fun ω ↦ pointwiseCE κ f h (Z i ω)) P)
    (hbdd : ∀ i < n, ∀ᵐ ω ∂P, pointwiseCE κ f h (Z i ω) ∈ Icc (0 : ℝ) 1)
    (hmean : ∀ i < n, (∫ ω, pointwiseCE κ f h (Z i ω) ∂P) = ece μP κ f h)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, pointwiseCE κ f h (Z i ω)) -
        ece μP κ f h|} ≤
      2 * Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  set ce := fun i ω ↦ pointwiseCE κ f h (Z i ω)
  set μ := ece μP κ f h
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hc_eq : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by
    ext
    simp
    norm_num
  have hsubG_pos : ∀ i < n, HasSubgaussianMGF (fun ω ↦ ce i ω - μ) (1 / 4 : ℝ≥0) P := by
    intro i hi
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (hmeas i hi) (hbdd i hi)
    rwa [hmean i hi, hc_eq] at hsg
  have hsubG_neg : ∀ i < n, HasSubgaussianMGF (fun ω ↦ -(ce i ω - μ)) (1 / 4 : ℝ≥0) P := by
    intro i hi
    have hb_neg : ∀ᵐ ω ∂P, -ce i ω ∈ Icc (-1 : ℝ) 0 := by
      filter_upwards [hbdd i hi] with ω ⟨h0, h1⟩
      exact ⟨by linarith, by linarith⟩
    have hc_neg : ((‖(0 : ℝ) - (-1)‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by
      ext
      simp
      norm_num
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
      (X := fun ω ↦ -ce i ω) (hmeas i hi).neg hb_neg
    have hmean_neg : (∫ ω, -ce i ω ∂P) = -μ := by
      rw [integral_neg, hmean i hi]
    rw [hmean_neg, hc_neg] at hsg
    convert hsg using 1
    ext ω
    ring
  have hindep_pos : iIndepFun (fun i ω ↦ ce i ω - μ) P :=
    hindep.comp (fun _ u ↦ u - μ) (fun _ ↦ measurable_id.sub_const μ)
  have hindep_neg : iIndepFun (fun i ω ↦ -(ce i ω - μ)) P :=
    hindep.comp (fun _ u ↦ -(u - μ)) (fun _ ↦ (measurable_id.sub_const μ).neg)
  have hnε_nn : 0 ≤ (n : ℝ) * ε := mul_nonneg hn_pos.le hε.le
  have htail_pos := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
    hindep_pos hsubG_pos hnε_nn
  have htail_neg := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
    hindep_neg hsubG_neg hnε_nn
  have hexp_eq : -((n : ℝ) * ε) ^ 2 / (2 * (n : ℝ) * ((1 / 4 : ℝ≥0) : ℝ)) =
      -2 * (n : ℝ) * ε ^ 2 := by
    push_cast
    field_simp [hn_ne]
    ring
  rw [hexp_eq] at htail_pos htail_neg
  have hset_sub :
      {ω | ε ≤ |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, ce i ω) - μ|} ⊆
        {ω | (n : ℝ) * ε ≤ ∑ i ∈ Finset.range n, (ce i ω - μ)} ∪
          {ω | (n : ℝ) * ε ≤ ∑ i ∈ Finset.range n, -(ce i ω - μ)} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    have hsum_eq : ∑ i ∈ Finset.range n, (ce i ω - μ) =
        (∑ i ∈ Finset.range n, ce i ω) - (n : ℝ) * μ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum_neg : ∑ i ∈ Finset.range n, -(ce i ω - μ) =
        -(∑ i ∈ Finset.range n, (ce i ω - μ)) := Finset.sum_neg_distrib _
    have hdiv : (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, ce i ω) - μ =
        (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, (ce i ω - μ)) := by
      rw [hsum_eq]
      field_simp [hn_ne]
    rw [hdiv, abs_mul, abs_of_pos (inv_pos.2 hn_pos)] at hω
    have hmul : (n : ℝ) * ε ≤ |∑ i ∈ Finset.range n, (ce i ω - μ)| := by
      have := mul_le_mul_of_nonneg_left hω hn_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul] at this
    rcases le_abs.1 hmul with h1 | h2
    · exact Or.inl h1
    · rw [hsum_neg]
      exact Or.inr h2
  calc P.real {ω | ε ≤ |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, ce i ω) - μ|}
      ≤ P.real ({ω | (n : ℝ) * ε ≤ ∑ i ∈ Finset.range n, (ce i ω - μ)} ∪
          {ω | (n : ℝ) * ε ≤ ∑ i ∈ Finset.range n, -(ce i ω - μ)}) :=
        measureReal_mono hset_sub
    _ ≤ P.real {ω | (n : ℝ) * ε ≤ ∑ i ∈ Finset.range n, (ce i ω - μ)} +
          P.real {ω | (n : ℝ) * ε ≤ ∑ i ∈ Finset.range n, -(ce i ω - μ)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-2 * (n : ℝ) * ε ^ 2) + Real.exp (-2 * (n : ℝ) * ε ^ 2) :=
        add_le_add htail_pos htail_neg
    _ = 2 * Real.exp (-2 * (n : ℝ) * ε ^ 2) := (two_mul _).symm

/-- Hoeffding concentration inequality (`> ε` form) for empirical sample calibration error:
`P.real {ω | ε < |n⁻¹ * ∑_{i < n} pointwiseCE κ f h (Z i ω) - ece μP κ f h|} ≤ 2 exp(-2 n ε²)`
for all `ε > 0`. -/
theorem measure_abs_sampleCE_sub_ece_gt_le
    {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {μP : Measure ℝ} {κ : ℝ → Measure X} {f : X → Y} {h : X → Y × ℝ}
    {Z : ℕ → Ω → X} {n : ℕ} (hn : 0 < n)
    (hindep : iIndepFun (fun i ω ↦ pointwiseCE κ f h (Z i ω)) P)
    (hmeas : ∀ i < n, AEMeasurable (fun ω ↦ pointwiseCE κ f h (Z i ω)) P)
    (hbdd : ∀ i < n, ∀ᵐ ω ∂P, pointwiseCE κ f h (Z i ω) ∈ Icc (0 : ℝ) 1)
    (hmean : ∀ i < n, (∫ ω, pointwiseCE κ f h (Z i ω) ∂P) = ece μP κ f h)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε < |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, pointwiseCE κ f h (Z i ω)) -
        ece μP κ f h|} ≤
      2 * Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  have hsub :
      {ω | ε < |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, pointwiseCE κ f h (Z i ω)) -
          ece μP κ f h|} ⊆
        {ω | ε ≤ |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, pointwiseCE κ f h (Z i ω)) -
          ece μP κ f h|} := by
    intro ω hlt
    simp only [mem_ofPred_eq] at hlt ⊢
    exact le_of_lt hlt
  exact (measureReal_mono hsub).trans
    (measure_abs_sampleCE_sub_ece_ge_le P hn hindep hmeas hbdd hmean hε)

end SampleConcentration

end Papers.arxiv_2510_21691
