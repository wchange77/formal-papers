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

public import PaperLib.MeasureTheory.Constructions.MeasureDisintegration
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Papers.arxiv_2510_21691.ClassificationUpperBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Exact Discrete Classification Calibration Bounds and Continuous Counterexample

This module formalizes the exact finite-domain classification calibration upper bounds of
Section 4.2 of Edward Berman, Jacob Ginesin, Marco Pacini, and Robin Walters,
*On Uncertainty Calibration for Equivariant Functions* (`arXiv:2510.21691v4`), together with a
2-dimensional continuous Euclidean counterexample refuting the unnormalized fiber-density step on
continuous domains, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.21691».discreteFiberMass`,
  `Papers.«arxiv-2510.21691».discreteFiberDensity`,
  `Papers.«arxiv-2510.21691».discreteFiberMeasure`: finite-domain confidence fiber probability
  mass, renormalized conditional fiber mass function, and conditional fiber measure.
* `Papers.«arxiv-2510.21691».ece_le_discrete_min_orbitDissent`,
  `Papers.«arxiv-2510.21691».ece_le_one_sub_discrete_min_orbitDissent_of_card_two`: exact
  finite-domain minimum-orbit-dissent upper bounds on expected calibration error for general and
  binary classification.
* `Papers.«arxiv-2510.21691».horizReflectSubgroup`,
  `Papers.«arxiv-2510.21691».counterexample_thm_inc_bound_and_binary_cor`: horizontal reflection
  symmetry group on `EuclideanSpace ℝ (Fin 2)` and genuine continuous counterexample with smooth
  submersion confidence map, explicit fiberwise disintegration, and fundamental-domain orbit
  decomposition, violating both literal unnormalized continuous bounds.

## Source correspondence

* Section 4.2, Theorem 1 `thm:inc_bound` (`main.tex:405-453`):
  `discreteFiberMass`, `discreteFiberDensity`, `discreteFiberMeasure`,
  `ece_le_discrete_min_orbitDissent`, `counterexample_thm_inc_bound_and_binary_cor`.
* Section 4.2, Corollary 2 `cor:binary_cor` (`main.tex:475-480`):
  `ece_le_one_sub_discrete_min_orbitDissent_of_card_two`,
  `counterexample_thm_inc_bound_and_binary_cor`.
-/

public section

namespace Papers.arxiv_2510_21691

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### Exact discrete bounds on finite spaces -/

section DiscreteExactBounds

/-- Total probability mass `∑_{x : h_P(x) = p} q(x)` on confidence fiber `p` for a finite domain
`X`. -/
noncomputable def discreteFiberMass {X : Type*} [Fintype X]
    (q : X → ℝ) (hP : X → ℝ) (p : ℝ) : ℝ :=
  ∑ x : X, ({hP x} : Set ℝ).indicator (fun _ ↦ q x) p

/-- Definitional unfolding of `discreteFiberMass`. -/
theorem discreteFiberMass_def {X : Type*} [Fintype X] (q : X → ℝ) (hP : X → ℝ) :
    discreteFiberMass q hP = fun p ↦ ∑ x : X, ({hP x} : Set ℝ).indicator (fun _ ↦ q x) p := by
  rfl

@[simp]
theorem discreteFiberMass_apply {X : Type*} [Fintype X] (q : X → ℝ) (hP : X → ℝ) (p : ℝ) :
    discreteFiberMass q hP p = ∑ x : X, ({hP x} : Set ℝ).indicator (fun _ ↦ q x) p := by rfl

/-- Renormalized conditional probability mass function `q(x) / discreteFiberMass q hP p` on the
fiber `{x | hP x = p}` (zero outside the fiber) for a finite domain `X`. -/
noncomputable def discreteFiberDensity {X : Type*} [Fintype X]
    (q : X → ℝ) (hP : X → ℝ) (p : ℝ) (x : X) : ℝ :=
  ({hP x} : Set ℝ).indicator (fun p' ↦ q x / discreteFiberMass q hP p') p

/-- Definitional unfolding of `discreteFiberDensity`. -/
theorem discreteFiberDensity_def {X : Type*} [Fintype X] (q : X → ℝ) (hP : X → ℝ) (p : ℝ) :
    discreteFiberDensity q hP p =
      fun x ↦ ({hP x} : Set ℝ).indicator (fun p' ↦ q x / discreteFiberMass q hP p') p := by rfl

@[simp]
theorem discreteFiberDensity_of_eq {X : Type*} [Fintype X]
    (q : X → ℝ) (hP : X → ℝ) {p : ℝ} {x : X} (hx : hP x = p) :
    discreteFiberDensity q hP p x = q x / discreteFiberMass q hP p := by
  rw [discreteFiberDensity, Set.indicator_of_mem (mem_singleton_iff.2 hx.symm)]

@[simp]
theorem discreteFiberDensity_of_ne {X : Type*} [Fintype X]
    (q : X → ℝ) (hP : X → ℝ) {p : ℝ} {x : X} (hx : hP x ≠ p) :
    discreteFiberDensity q hP p x = 0 := by
  rw [discreteFiberDensity, Set.indicator_of_notMem (fun h ↦ hx (mem_singleton_iff.1 h).symm)]

/-- Conditional fiber measure on a finite discrete space `X` with density
`discreteFiberDensity q hP p` with respect to counting measure. -/
noncomputable def discreteFiberMeasure {X : Type*} [Fintype X] [MeasurableSpace X]
    (q : X → ℝ) (hP : X → ℝ) (p : ℝ) : Measure X :=
  Measure.count.withDensity fun x ↦ ENNReal.ofReal (discreteFiberDensity q hP p x)

/-- Definitional unfolding of `discreteFiberMeasure`. -/
theorem discreteFiberMeasure_def {X : Type*} [Fintype X] [MeasurableSpace X]
    (q : X → ℝ) (hP : X → ℝ) (p : ℝ) :
    discreteFiberMeasure q hP p =
      Measure.count.withDensity fun x ↦ ENNReal.ofReal (discreteFiberDensity q hP p x) := by rfl

private theorem discrete_fiber_setup
    {G X Y : Type*} [Group G] [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] [MulAction G X]
    [Fintype Y] [Nonempty Y]
    {q : X → ℝ} (hq_nn : ∀ x, 0 ≤ q x) (hq_sum : ∑ x : X, q x = 1)
    {f : X → Y} {h : X → Y × ℝ} (hh_inv : IsInvariant G h)
    {k_min : ℝ}
    (hk_min : ∀ x : X, q x ≠ 0 →
      k_min ≤ majorityOrbitDissent (orbitMeasure Measure.count (stabilizerInvWeight G)) q f x) :
    let μX : Measure X := Measure.count.withDensity fun x ↦ ENNReal.ofReal (q x)
    let μP : Measure ℝ := μX.map (Prod.snd ∘ h)
    let κ : ℝ → Measure X := discreteFiberMeasure q (Prod.snd ∘ h)
    let F : Set X := Set.range (Quotient.out : MulAction.orbitRel.Quotient G X → X)
    IsProbabilityMeasure μP ∧
      Measurable (fiberAcc κ f (Prod.fst ∘ h)) ∧
      Integrable (fun p : ℝ ↦ |1 / 2 - p|) μP ∧
      IsOrbitDecomposition G F Measure.count (Measure.count.restrict F) Measure.count
        (stabilizerInvWeight G) ∧
      (∀ᵐ p ∂μP, IsProbabilityMeasure (κ p) ∧
        (∀ x, 0 ≤ discreteFiberDensity q (Prod.snd ∘ h) p x) ∧
        Integrable (discreteFiberDensity q (Prod.snd ∘ h) p) Measure.count ∧
        k_min ≤ ∫ x in F,
          majorityOrbitDissent (orbitMeasure Measure.count (stabilizerInvWeight G))
            (discreteFiberDensity q (Prod.snd ∘ h) p) f x ∂Measure.count.restrict F) := by
  intro μX μP κ F
  set hP := Prod.snd ∘ h
  set hY := Prod.fst ∘ h
  have hP_meas : Measurable hP := Measurable.of_discrete
  have hμX_prob : IsProbabilityMeasure μX := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hq_nn x), hq_sum,
      ENNReal.ofReal_one]⟩
  have hμP_prob : IsProbabilityMeasure μP := ⟨by
    rw [Measure.map_apply hP_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmass_meas : Measurable (discreteFiberMass q hP) := Finset.measurable_sum Finset.univ
    fun x _ ↦ measurable_const.indicator (measurableSet_singleton (hP x))
  have hdens_meas : ∀ x : X, Measurable (fun p ↦ discreteFiberDensity q hP p x) := fun x ↦
    (measurable_const.div hmass_meas).indicator (measurableSet_singleton (hP x))
  have hmass_nn : ∀ p, 0 ≤ discreteFiberMass q hP p := fun p ↦
    Finset.sum_nonneg fun x _ ↦ Set.indicator_nonneg (fun _ _ ↦ hq_nn x) p
  have hdens_nn : ∀ p x, 0 ≤ discreteFiberDensity q hP p x := fun p x ↦
    Set.indicator_nonneg (fun p' _ ↦ div_nonneg (hq_nn x) (hmass_nn p')) p
  have hacc_meas : Measurable (fiberAcc κ f hY) := by
    have heq : fiberAcc κ f hY = fun p ↦
        ∑ x : X, {z : X | f z = hY z}.indicator (1 : X → ℝ) x *
          discreteFiberDensity q hP p x := by
      ext p; dsimp only [κ]
      rw [fiberAcc_apply, discreteFiberMeasure_def,
        integral_withDensity_eq_integral_toReal_smul Measurable.of_discrete
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
        integral_fintype Integrable.of_finite]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [Measure.real, hdens_nn p x, hP, mul_comm]
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun x _ ↦ measurable_const.mul (hdens_meas x)
  have hid_int : Integrable (fun p : ℝ ↦ |1 / 2 - p|) μP :=
    (integrable_map_measure ((measurable_const.sub measurable_id).norm).aestronglyMeasurable
      hP_meas.aemeasurable).2 Integrable.of_finite
  have hF_rep : ∀ x : X, ∃! y : X, y ∈ F ∧ y ∈ MulAction.orbit G x := fun x ↦
    ⟨Quotient.out (⟦x⟧ : MulAction.orbitRel.Quotient G X),
      ⟨⟨⟦x⟧, rfl⟩, Quotient.exact (Quotient.out_eq (⟦x⟧ : MulAction.orbitRel.Quotient G X))⟩,
      fun y ⟨⟨q₀, hq₀⟩, hy⟩ ↦ by
        subst hq₀
        rw [(Quotient.out_eq q₀).symm.trans (Quotient.sound hy)]⟩
  have hdec : IsOrbitDecomposition G F Measure.count (Measure.count.restrict F) Measure.count
      (stabilizerInvWeight G) := isOrbitDecomposition_fintype_stabilizer hF_rep
  have hpos_ae : ∀ᵐ p ∂μP, 0 < discreteFiberMass q hP p := by
    rw [ae_iff]
    have hset_m : MeasurableSet {p : ℝ | ¬ 0 < discreteFiberMass q hP p} :=
      (hmass_meas measurableSet_Ioi).compl
    rw [Measure.map_apply hP_meas hset_m, withDensity_apply _ (hP_meas hset_m),
      ← lintegral_indicator (hP_meas hset_m), lintegral_count, tsum_fintype]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x ∈ hP ⁻¹' {p : ℝ | ¬ 0 < discreteFiberMass q hP p}
    · rw [Set.indicator_of_mem hx]
      have hqx_le : q x ≤ discreteFiberMass q hP (hP x) := by
        have hmem : ({hP x} : Set ℝ).indicator (fun _ ↦ q x) (hP x) = q x := by simp
        rw [← hmem, discreteFiberMass_apply]
        exact Finset.single_le_sum
          (f := fun z ↦ ({hP z} : Set ℝ).indicator (fun _ ↦ q z) (hP x))
          (fun z _ ↦ Set.indicator_nonneg (fun _ _ ↦ hq_nn z) _) (Finset.mem_univ x)
      simp [le_antisymm (hqx_le.trans (not_lt.1 hx)) (hq_nn x)]
    · rw [Set.indicator_of_notMem hx]
  refine ⟨hμP_prob, hacc_meas, hid_int, hdec, ?_⟩
  filter_upwards [hpos_ae] with p hp_pos
  have hmass_le_one : discreteFiberMass q hP p ≤ 1 := by
    rw [← hq_sum, discreteFiberMass_apply]
    exact Finset.sum_le_sum fun x _ ↦ by by_cases hxp : p = hP x <;> simp [hxp, hq_nn x]
  have hκp_prob : IsProbabilityMeasure (κ p) := ⟨by
    dsimp only [κ]
    rw [discreteFiberMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_count, tsum_fintype,
      ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hdens_nn p x)]
    have hsum_dens : (∑ x : X, discreteFiberDensity q hP p x) = 1 := by
      have hdiv : (∑ x : X, discreteFiberDensity q hP p x) =
          (∑ x : X, ({hP x} : Set ℝ).indicator (fun _ ↦ q x) p) / discreteFiberMass q hP p := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hxp : hP x = p
        · rw [discreteFiberDensity_of_eq q hP hxp,
            Set.indicator_of_mem (mem_singleton_iff.2 hxp.symm)]
        · rw [discreteFiberDensity_of_ne q hP hxp,
            Set.indicator_of_notMem (fun hm ↦ hxp (mem_singleton_iff.1 hm).symm), zero_div]
      rw [hdiv, ← discreteFiberMass_apply, div_self hp_pos.ne']
    rw [hsum_dens, ENNReal.ofReal_one]⟩
  refine ⟨hκp_prob, hdens_nn p, Integrable.of_finite, ?_⟩
  obtain ⟨x₀, _, hx₀_pos⟩ : ∃ x₀ ∈ Finset.univ,
      0 < ({hP x₀} : Set ℝ).indicator (fun _ ↦ q x₀) p :=
    Finset.exists_lt_of_sum_lt (by simpa [discreteFiberMass_apply] using hp_pos)
  have hx₀_p : hP x₀ = p := by
    by_contra hne
    have h0 : ({hP x₀} : Set ℝ).indicator (fun _ ↦ q x₀) p = 0 :=
      Set.indicator_of_notMem (fun hm ↦ hne (mem_singleton_iff.1 hm).symm) _
    linarith
  have hqx₀_pos : 0 < q x₀ := by
    rwa [Set.indicator_of_mem (mem_singleton_iff.2 hx₀_p.symm)] at hx₀_pos
  set y₀ : X := Quotient.out (⟦x₀⟧ : MulAction.orbitRel.Quotient G X)
  have hy₀F : y₀ ∈ F := ⟨⟦x₀⟧, rfl⟩
  have horb_eq : MulAction.orbit G y₀ = MulAction.orbit G x₀ := MulAction.orbit_eq_iff.2
    (Quotient.exact (Quotient.out_eq (⟦x₀⟧ : MulAction.orbitRel.Quotient G X)))
  have horb_meas_eq : orbitMeasure Measure.count (stabilizerInvWeight G) y₀ =
      orbitMeasure Measure.count (stabilizerInvWeight G) x₀ := by
    rw [orbitMeasure_stabilizerInvWeight_eq, orbitMeasure_stabilizerInvWeight_eq, horb_eq]
  have hhP_inv : ∀ g z, hP (g • z) = hP z :=
    fun g z ↦ congrArg Prod.snd (isInvariant_iff.1 hh_inv g z)
  have hy₀_diss : k_min ≤
      majorityOrbitDissent (orbitMeasure Measure.count (stabilizerInvWeight G))
        (discreteFiberDensity q hP p) f y₀ := by
    have hscale : majorityOrbitDissent (orbitMeasure Measure.count (stabilizerInvWeight G))
        (discreteFiberDensity q hP p) f y₀ =
        (discreteFiberMass q hP p)⁻¹ *
          majorityOrbitDissent (orbitMeasure Measure.count (stabilizerInvWeight G)) q f x₀ := by
      rw [majorityOrbitDissent_def, majorityOrbitDissent_def, horb_meas_eq,
        orbitMeasure_stabilizerInvWeight_eq]
      have hterm : ∀ y : Y,
          (∫ z, discreteFiberDensity q hP p z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z
              ∂Measure.count.restrict (MulAction.orbit G x₀)) =
          (discreteFiberMass q hP p)⁻¹ *
            (∫ z, q z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z
              ∂Measure.count.restrict (MulAction.orbit G x₀)) := by
        intro y; rw [← integral_const_mul]
        refine setIntegral_congr_fun MeasurableSet.of_discrete fun z ⟨g, hg⟩ ↦ ?_
        rw [← hg, discreteFiberDensity_of_eq q hP ((hhP_inv g x₀).trans hx₀_p)]; ring
      simp_rw [hterm]
      have hinv_nn : 0 ≤ (discreteFiberMass q hP p)⁻¹ := inv_nonneg.2 hp_pos.le
      refine le_antisymm ?_
        (Finset.le_inf' Finset.univ_nonempty _ fun y _ ↦
          mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ y)) hinv_nn)
      obtain ⟨y_min, _, hy_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun y ↦ ∫ z, q z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z
          ∂Measure.count.restrict (MulAction.orbit G x₀))
      rw [hy_min]
      exact Finset.inf'_le (fun y ↦ (discreteFiberMass q hP p)⁻¹ *
        ∫ z, q z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z
          ∂Measure.count.restrict (MulAction.orbit G x₀)) (Finset.mem_univ y_min)
    calc k_min
        ≤ majorityOrbitDissent (orbitMeasure Measure.count (stabilizerInvWeight G)) q f x₀ :=
          hk_min x₀ hqx₀_pos.ne'
      _ = 1 * majorityOrbitDissent (orbitMeasure Measure.count (stabilizerInvWeight G)) q f x₀ :=
          (one_mul _).symm
      _ ≤ (discreteFiberMass q hP p)⁻¹ *
            majorityOrbitDissent (orbitMeasure Measure.count (stabilizerInvWeight G)) q f x₀ :=
          mul_le_mul_of_nonneg_right ((one_le_inv₀ hp_pos).2 hmass_le_one)
            (majorityOrbitDissent_nonneg _ hq_nn f x₀)
      _ = majorityOrbitDissent (orbitMeasure Measure.count (stabilizerInvWeight G))
            (discreteFiberDensity q hP p) f y₀ := hscale.symm
  classical
  have hsum_F : (∫ x in F,
      majorityOrbitDissent (orbitMeasure Measure.count (stabilizerInvWeight G))
        (discreteFiberDensity q hP p) f x ∂Measure.count.restrict F) =
      ∑ x ∈ F.toFinset,
        majorityOrbitDissent (orbitMeasure Measure.count (stabilizerInvWeight G))
          (discreteFiberDensity q hP p) f x := by
    rw [Measure.restrict_restrict MeasurableSet.of_discrete, Set.inter_self,
      integral_fintype Integrable.of_finite]
    trans ∑ x : X, F.indicator
      (majorityOrbitDissent (orbitMeasure Measure.count (stabilizerInvWeight G))
        (discreteFiberDensity q hP p) f) x
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hxF : x ∈ F <;>
        simp [Measure.real, Measure.restrict_apply MeasurableSet.of_discrete, hxF]
    · rw [← Finset.sum_subset (Finset.subset_univ F.toFinset)]
      · exact Finset.sum_congr rfl fun x hx ↦ by simp [Set.mem_toFinset.1 hx]
      · exact fun x _ hx ↦ by simp [show x ∉ F from fun hm ↦ hx (Set.mem_toFinset.2 hm)]
  rw [hsum_F]
  exact hy₀_diss.trans (Finset.single_le_sum
    (fun x _ ↦ majorityOrbitDissent_nonneg _ (hdens_nn p) f x) (Set.mem_toFinset.2 hy₀F))

/-- On a finite discrete space `X` with probability mass function `q`, `G`-invariant predictor
`h : X → Y × ℝ`, pushforward confidence measure
`μP = (Measure.count.withDensity (ENNReal.ofReal ∘ q)).map (Prod.snd ∘ h)`, and conditional fiber
distribution `discreteFiberMeasure q (Prod.snd ∘ h)`, if `k_min` lower-bounds the majority orbit
dissent on every in-support orbit (`q x ≠ 0`), then
`ece μP κ f h ≤ 1 / 2 + (∫ p, |1 / 2 - p| ∂μP) - k_min * μP.real {p | 1 / 2 ≤ fiberAcc ... p}`. -/
theorem ece_le_discrete_min_orbitDissent
    {G X Y : Type*} [Group G] [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] [MulAction G X]
    [Fintype Y] [Nonempty Y]
    {q : X → ℝ} (hq_nn : ∀ x, 0 ≤ q x) (hq_sum : ∑ x : X, q x = 1)
    {f : X → Y} {h : X → Y × ℝ} (hh_inv : IsInvariant G h)
    {k_min : ℝ}
    (hk_min : ∀ x : X, q x ≠ 0 →
      k_min ≤ majorityOrbitDissent (orbitMeasure Measure.count (stabilizerInvWeight G)) q f x) :
    let μP := (Measure.count.withDensity fun x ↦ ENNReal.ofReal (q x)).map (Prod.snd ∘ h)
    let κ := discreteFiberMeasure q (Prod.snd ∘ h)
    ece μP κ f h ≤
      1 / 2 + (∫ p, |1 / 2 - p| ∂μP) -
        k_min * μP.real {p : ℝ | 1 / 2 ≤ fiberAcc κ f (Prod.fst ∘ h) p} := by
  let _ : TopologicalSpace Y := ⊥
  have : DiscreteTopology Y := ⟨rfl⟩
  let _ : MeasurableSpace Y := ⊤
  have : BorelSpace Y := ⟨by symm; exact borel_eq_top_of_discrete⟩
  obtain ⟨hμP_prob, hacc_meas, hid_int, hdec, hae⟩ :=
    discrete_fiber_setup hq_nn hq_sum hh_inv hk_min
  set F : Set X := Set.range (Quotient.out : MulAction.orbitRel.Quotient G X → X)
  exact @ece_le_min_fiber_majorityOrbitDissent G X Y _ _ _ _ _ _ _ _ _ _
    _ hμP_prob _ (hae.mono fun _ hp ↦ hp.1)
    (fun _ ↦ F) (fun _ ↦ Measure.count) (fun _ ↦ Measure.count.restrict F)
    Measure.count _ (fun _ ↦ stabilizerInvWeight G)
    (discreteFiberDensity q (Prod.snd ∘ h)) f Measurable.of_discrete h
    Measurable.of_discrete (hh_inv.comp Prod.fst) hacc_meas.aestronglyMeasurable
    hid_int k_min
    (hae.mono fun p ⟨_, hnn, hint, hkm⟩ _ ↦
      ⟨discreteFiberMeasure_def _ _ p, hdec, Measurable.of_discrete, hnn, hint, hkm⟩)

/-- On a finite discrete space `X` with binary labels (`Fintype.card Y = 2`), confidence values
in `[0, 1]`, and `k_min` lower-bounding the majority orbit dissent on every in-support orbit
(`q x ≠ 0`), the expected calibration error satisfies `ece μP κ f h ≤ 1 - k_min`
unconditionally. -/
theorem ece_le_one_sub_discrete_min_orbitDissent_of_card_two
    {G X Y : Type*} [Group G] [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] [MulAction G X]
    [Fintype Y] [Nonempty Y] (hcard : Fintype.card Y = 2)
    {q : X → ℝ} (hq_nn : ∀ x, 0 ≤ q x) (hq_sum : ∑ x : X, q x = 1)
    {f : X → Y} {h : X → Y × ℝ} (hh_inv : IsInvariant G h)
    (hhP_Icc : ∀ x, (h x).2 ∈ Icc (0 : ℝ) 1)
    {k_min : ℝ}
    (hk_min : ∀ x : X, q x ≠ 0 →
      k_min ≤ majorityOrbitDissent (orbitMeasure Measure.count (stabilizerInvWeight G)) q f x) :
    let μP := (Measure.count.withDensity fun x ↦ ENNReal.ofReal (q x)).map (Prod.snd ∘ h)
    let κ := discreteFiberMeasure q (Prod.snd ∘ h)
    ece μP κ f h ≤ 1 - k_min := by
  let _ : TopologicalSpace Y := ⊥
  have : DiscreteTopology Y := ⟨rfl⟩
  let _ : MeasurableSpace Y := ⊤
  have : BorelSpace Y := ⟨by symm; exact borel_eq_top_of_discrete⟩
  obtain ⟨hμP_prob, _, _, hdec, hae⟩ := discrete_fiber_setup hq_nn hq_sum hh_inv hk_min
  set μX : Measure X := Measure.count.withDensity fun x ↦ ENNReal.ofReal (q x)
  have hsupp : (μX.map (Prod.snd ∘ h)) (Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.map_apply Measurable.of_discrete measurableSet_Icc.compl]
    have hempty : (Prod.snd ∘ h) ⁻¹' (Icc (0 : ℝ) 1)ᶜ = ∅ := by ext x; simp [hhP_Icc x]
    simp [hempty]
  set F : Set X := Set.range (Quotient.out : MulAction.orbitRel.Quotient G X → X)
  exact @ece_le_one_sub_min_fiber_dissent_of_card_two G X Y _ _ _ _ _ _ hcard _ _ _ _
    _ hμP_prob hsupp _ (hae.mono fun _ hp ↦ hp.1)
    (fun _ ↦ F) (fun _ ↦ Measure.count) (fun _ ↦ Measure.count.restrict F)
    Measure.count _ (fun _ ↦ stabilizerInvWeight G)
    (discreteFiberDensity q (Prod.snd ∘ h)) f Measurable.of_discrete h
    Measurable.of_discrete (hh_inv.comp Prod.fst) k_min
    (hae.mono fun p ⟨_, hnn, hint, hkm⟩ ↦
      ⟨discreteFiberMeasure_def _ _ p, hdec, Measurable.of_discrete, hnn, hint, hkm⟩)

end DiscreteExactBounds

/-! ### Continuous 2-dimensional counterexample to unnormalized fiber-density bounds -/

section ContinuousCounterexample

/-- Two-element horizontal reflection subgroup `ℤˣ × {1} ≤ (Fin 2 → ℤˣ)` acting coordinatewise on
`EuclideanSpace ℝ (Fin 2)` via `(x₀, x₁) ↦ (± x₀, x₁)`. -/
def horizReflectSubgroup : Subgroup (Fin 2 → ℤˣ) :=
  Subgroup.zpowers ![(-1 : ℤˣ), 1]

/-- Definitional unfolding of `horizReflectSubgroup`. -/
theorem horizReflectSubgroup_def :
    horizReflectSubgroup = Subgroup.zpowers ![(-1 : ℤˣ), 1] := by rfl

private def horizFlip : horizReflectSubgroup :=
  ⟨![(-1 : ℤˣ), 1], Subgroup.mem_zpowers _⟩

private lemma horizGen_sq : (![(-1 : ℤˣ), 1] : Fin 2 → ℤˣ) ^ 2 = 1 := by
  ext i; fin_cases i <;> simp

private lemma horizReflectSubgroup_eq_one_or_flip (g : horizReflectSubgroup) :
    g = 1 ∨ g = horizFlip := by
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 g.2
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left
    have hk : (![(-1 : ℤˣ), 1] : Fin 2 → ℤˣ) ^ (k + k) = 1 := by
      rw [← two_mul, zpow_mul, zpow_two, ← sq, horizGen_sq, one_zpow]
    exact Subtype.ext (by rw [← hn, hk]; rfl)
  · right
    have hk : (![(-1 : ℤˣ), 1] : Fin 2 → ℤˣ) ^ (2 * k + 1) = ![(-1 : ℤˣ), 1] := by
      rw [zpow_add, zpow_one, zpow_mul, zpow_two, ← sq, horizGen_sq, one_zpow, one_mul]
    exact Subtype.ext (by rw [← hn, hk]; rfl)

private lemma one_ne_horizFlip : (1 : horizReflectSubgroup) ≠ horizFlip := fun h ↦ by
  have h0 := congrFun (congrArg Subtype.val h) 0; simp [horizFlip] at h0

private lemma horizFlip_smul_zero (x : EuclideanSpace ℝ (Fin 2)) : (horizFlip • x) 0 = -x 0 := by
  change ((-1 : ℤˣ) • x 0 : ℝ) = -x 0; simp [Units.smul_def]

private lemma horizFlip_smul_one (x : EuclideanSpace ℝ (Fin 2)) : (horizFlip • x) 1 = x 1 := by
  change ((1 : ℤˣ) • x 1 : ℝ) = x 1; simp

private lemma horizReflect_smul_one (g : horizReflectSubgroup) (x : EuclideanSpace ℝ (Fin 2)) :
    (g • x) 1 = x 1 := by
  rcases horizReflectSubgroup_eq_one_or_flip g with rfl | rfl
  · simp
  · exact horizFlip_smul_one x

private local instance instFintypeHorizReflect : Fintype horizReflectSubgroup where
  elems := {1, horizFlip}
  complete g := by rcases horizReflectSubgroup_eq_one_or_flip g with rfl | rfl <;> simp

private local instance instDiscreteMeasurableSpaceHorizReflect :
    DiscreteMeasurableSpace horizReflectSubgroup := by
  classical
  refine ⟨fun s ↦ ?_⟩
  have hsing : ∀ g₀ : horizReflectSubgroup, MeasurableSet ({g₀} : Set horizReflectSubgroup) := by
    intro g₀
    have heval0 : Measurable (fun g : horizReflectSubgroup ↦ ((g.1 0 : ℤˣ) : ℤ)) :=
      Measurable.of_comap_le le_rfl |>.comp
        ((measurable_pi_apply (0 : Fin 2)).comp measurable_subtype_coe)
    rcases horizReflectSubgroup_eq_one_or_flip g₀ with rfl | rfl
    · convert heval0 (measurableSet_singleton (1 : ℤ)) using 1
      ext g; rcases horizReflectSubgroup_eq_one_or_flip g with rfl | rfl
      · simp
      · refine ⟨fun hg ↦ (one_ne_horizFlip hg.symm).elim, fun hg ↦ ?_⟩
        simp only [mem_preimage, mem_singleton_iff, horizFlip] at hg; norm_num at hg
    · convert heval0 (measurableSet_singleton (-1 : ℤ)) using 1
      ext g; rcases horizReflectSubgroup_eq_one_or_flip g with rfl | rfl
      · refine ⟨fun hg ↦ (one_ne_horizFlip hg).elim, fun hg ↦ ?_⟩
        simp only [mem_preimage, mem_singleton_iff] at hg; norm_num at hg
      · simp [horizFlip]
  have hset : s = (if (1 : horizReflectSubgroup) ∈ s then {1} else ∅) ∪
      (if horizFlip ∈ s then {horizFlip} else ∅) := by
    ext g; rcases horizReflectSubgroup_eq_one_or_flip g with rfl | rfl <;>
      by_cases h1 : (1 : horizReflectSubgroup) ∈ s <;> by_cases h2 : horizFlip ∈ s <;>
      simp [h1, h2, one_ne_horizFlip, one_ne_horizFlip.symm]
  rw [hset]
  exact MeasurableSet.union (by split_ifs <;> simp [hsing]) (by split_ifs <;> simp [hsing])

private noncomputable def equiv2 : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma equiv2_apply (x : EuclideanSpace ℝ (Fin 2)) : equiv2 x = (x 0, x 1) := rfl
private lemma equiv2_symm_fst (z : ℝ × ℝ) : (equiv2.symm z) 0 = z.1 := rfl
private lemma equiv2_symm_snd (z : ℝ × ℝ) : (equiv2.symm z) 1 = z.2 := rfl

private lemma measurePreserving_equiv2 :
    MeasurePreserving equiv2 volume (volume.prod volume) := by
  have hmp : MeasurePreserving equiv2 volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  simpa only [Measure.volume_eq_prod] using hmp

private lemma volume_fst_eq_zero : volume ({x : EuclideanSpace ℝ (Fin 2) | x 0 = 0}) = 0 := by
  have hpre : ({x : EuclideanSpace ℝ (Fin 2) | x 0 = 0}) =
      equiv2 ⁻¹' (({0} : Set ℝ) ×ˢ Set.univ) := by ext x; simp [equiv2_apply]
  rw [hpre, measurePreserving_equiv2.measure_preimage
    ((measurableSet_singleton (0 : ℝ)).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma smulInvariantMeasure_horizReflect :
    SMulInvariantMeasure horizReflectSubgroup (EuclideanSpace ℝ (Fin 2)) volume := by
  refine ⟨fun g s hs ↦ ?_⟩
  rcases horizReflectSubgroup_eq_one_or_flip g with rfl | rfl
  · simp
  · have hinv : (fun x : EuclideanSpace ℝ (Fin 2) ↦ horizFlip • x) ⁻¹' s =
        equiv2 ⁻¹' ((fun z : ℝ × ℝ ↦ (-z.1, z.2)) ⁻¹' (equiv2.symm ⁻¹' s)) := by
      ext x
      have heq : equiv2.symm (-(equiv2 x).1, (equiv2 x).2) = horizFlip • x := by
        ext i; fin_cases i <;> simp [equiv2_apply, equiv2_symm_fst, equiv2_symm_snd,
          horizFlip_smul_zero, horizFlip_smul_one]
      simp [heq]
    have hmp_neg : MeasurePreserving (fun z : ℝ × ℝ ↦ (-z.1, z.2))
        (volume.prod volume) (volume.prod volume) :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id volume)
    have hs' : MeasurableSet (equiv2.symm ⁻¹' s) := equiv2.symm.measurable hs
    rw [hinv, measurePreserving_equiv2.measure_preimage
      (hmp_neg.measurable hs' |>.nullMeasurableSet),
      hmp_neg.measure_preimage hs'.nullMeasurableSet,
      (measurePreserving_equiv2.symm equiv2).measure_preimage hs.nullMeasurableSet]

private lemma isOrbitDecomposition_horizReflect :
    IsOrbitDecomposition horizReflectSubgroup
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0}
      volume (volume.restrict {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0})
      Measure.count (fun _ _ ↦ 1) := by
  let _ : SMulInvariantMeasure horizReflectSubgroup (EuclideanSpace ℝ (Fin 2)) volume :=
    smulInvariantMeasure_horizReflect
  have hF_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} :=
    isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      |>.measurableSet
  have hsmul :
      Measurable fun p : horizReflectSubgroup × EuclideanSpace ℝ (Fin 2) ↦ p.1 • p.2 := by
    refine measurable_from_prod_countable_right fun g ↦ ?_
    rcases horizReflectSubgroup_eq_one_or_flip g with rfl | rfl
    · have hid : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 : horizReflectSubgroup) • x) = id := by
        ext x i; simp
      rw [hid]; exact measurable_id
    · have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ horizFlip • x := by
        have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
            WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then -x 0 else x 1) :=
          (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
            fin_cases i
            · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.neg
            · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
        refine h1.congr fun x ↦ ?_
        ext i; fin_cases i <;> simp [horizFlip_smul_zero, horizFlip_smul_one]
      exact hcont.measurable
  have hfund : IsFundamentalDomain horizReflectSubgroup
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} volume := by
    refine ⟨hF_meas.nullMeasurableSet, Filter.Eventually.of_forall fun x ↦ ?_, ?_⟩
    · by_cases hx : 0 ≤ x 0
      · exact ⟨1, by simpa using hx⟩
      · refine ⟨horizFlip, ?_⟩
        change 0 ≤ (horizFlip • x) 0; rw [horizFlip_smul_zero]; linarith
    · intro g₁ g₂ hne
      let F0 : Set (EuclideanSpace ℝ (Fin 2)) := {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0}
      change volume (((fun x ↦ g₁ • x) '' F0) ∩ ((fun x ↦ g₂ • x) '' F0)) = 0
      have hsub : ((fun x ↦ g₁ • x) '' F0) ∩ ((fun x ↦ g₂ • x) '' F0) ⊆
          {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} := by
        rintro x ⟨⟨y₁, hy₁, rfl⟩, ⟨y₂, hy₂, heq⟩⟩
        have hy₁' : 0 ≤ y₁ 0 := hy₁
        have hy₂' : 0 ≤ y₂ 0 := hy₂
        rcases horizReflectSubgroup_eq_one_or_flip g₁ with rfl | rfl <;>
          rcases horizReflectSubgroup_eq_one_or_flip g₂ with rfl | rfl
        · exact (hne rfl).elim
        · have h0 : (horizFlip • y₂) 0 = ((1 : horizReflectSubgroup) • y₁) 0 :=
            congrArg (fun v ↦ v 0) heq
          rw [horizFlip_smul_zero, one_smul] at h0
          change ((1 : horizReflectSubgroup) • y₁) 0 = 0; rw [one_smul]; linarith
        · have h0 : (horizFlip • y₁) 0 = ((1 : horizReflectSubgroup) • y₂) 0 :=
            congrArg (fun v ↦ v 0) heq.symm
          rw [horizFlip_smul_zero, one_smul] at h0
          change (horizFlip • y₁) 0 = 0; rw [horizFlip_smul_zero]; linarith
        · exact (hne rfl).elim
      exact measure_mono_null hsub volume_fst_eq_zero
  exact isOrbitDecomposition_of_isFundamentalDomain hsmul hfund

private lemma integral_Icc_abs_half_sub :
    ∫ p in Icc (0 : ℝ) 1, |1 / 2 - p| ∂volume = 1 / 4 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hcont : Continuous (fun p : ℝ ↦ |1 / 2 - p|) := (continuous_const.sub continuous_id).abs
  rw [← intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := 1 / 2) (c := 1)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have h1 : (∫ p in (0 : ℝ)..(1 / 2), |1 / 2 - p|) = 1 / 8 := by
    rw [intervalIntegral.integral_congr (f := fun p ↦ |1 / 2 - p|) (g := fun p ↦ 1 / 2 - p)
      fun p hp ↦ by rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hp
                    exact abs_of_nonneg (by linarith [hp.2])]
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 / 2 : ℝ)) (g := fun t : ℝ ↦ t)
      intervalIntegrable_const (continuous_id.intervalIntegrable 0 (1 / 2)),
      intervalIntegral.integral_const, integral_id]
    norm_num
  have h2 : (∫ p in (1 / 2 : ℝ)..1, |1 / 2 - p|) = 1 / 8 := by
    rw [intervalIntegral.integral_congr (f := fun p ↦ |1 / 2 - p|) (g := fun p ↦ p - 1 / 2)
      fun p hp ↦ by rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hp
                    dsimp only; rw [abs_sub_comm]; exact abs_of_nonneg (by linarith [hp.1])]
    rw [intervalIntegral.integral_sub (f := fun t : ℝ ↦ t) (g := fun _ : ℝ ↦ (1 / 2 : ℝ))
      (continuous_id.intervalIntegrable (1 / 2) 1) intervalIntegrable_const,
      intervalIntegral.integral_const, integral_id]
    norm_num
  rw [h1, h2]; norm_num

private lemma lintegral_Icc_ten_mul {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    10 * ∫⁻ y : ℝ, (Icc (0 : ℝ) (1 / 10)).indicator (fun y' ↦ g (10 * y')) y ∂volume =
      ∫⁻ p : ℝ, (Icc (0 : ℝ) 1).indicator g p ∂volume := by
  have hmul : Measurable (fun y : ℝ ↦ (10 : ℝ) * y) := measurable_const.mul measurable_id
  have hmem : ∀ y : ℝ, 10 * y ∈ Icc (0 : ℝ) 1 ↔ y ∈ Icc (0 : ℝ) (1 / 10) := fun y ↦ by
    simp only [mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hmap : ∫⁻ y : ℝ, (Icc (0 : ℝ) (1 / 10)).indicator (fun y' ↦ g (10 * y')) y ∂volume =
      ∫⁻ p : ℝ, (Icc (0 : ℝ) 1).indicator g p ∂volume.map (fun y : ℝ ↦ 10 * y) := by
    rw [lintegral_map (hg.indicator isClosed_Icc.measurableSet) hmul]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ Icc (0 : ℝ) (1 / 10)
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((hmem y).2 hy)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt (hmem y).1 hy)]
  rw [hmap, Real.map_volume_mul_left (by norm_num : (10 : ℝ) ≠ 0), lintegral_smul_measure,
    smul_eq_mul, ← mul_assoc]
  have h10 : (10 : ℝ≥0∞) * ENNReal.ofReal |(10 : ℝ)⁻¹| = 1 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 10⁻¹),
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 10), ENNReal.ofReal_ofNat,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  rw [h10, one_mul]

/-- Continuous 2-dimensional counterexample on `EuclideanSpace ℝ (Fin 2)` under horizontal
reflection symmetry `horizReflectSubgroup`: there exist a probability density `q` (`q = 10` on
`([-1 / 2, 1 / 2] \ {0}) × [0, 1 / 10]`), a smooth submersion confidence map `hP(x) = 10 * x 1`
with everywhere nonzero derivative, binary ground-truth labels `f(x) = decide (0 ≤ x 0)` with
pointwise incorrect invariance on every in-support orbit, a `horizReflectSubgroup`-invariant
predictor `h(x) = (true, hP x)`, and an explicit fiberwise disintegration `κ` such that:
* the fundamental domain `{x | 0 ≤ x 0}` satisfies `IsOrbitDecomposition`;
* `μP = volume.restrict (Icc 0 1)` is a probability measure with `fiberAcc = 1 / 2` on `Icc 0 1`,
  `P₂ = Icc 0 1`, `μP.real P₂ = 1`, and `ece μP (fun p ↦ κ p) f h = 1 / 4`;
* every in-support orbit (`q x ≠ 0`) has unnormalized majority orbit dissent `k_star = 10`, so
  both `1 / 2 + (∫ p, |1 / 2 - p| ∂μP) - 10 * μP.real P₂ = -37 / 4 < ece μP (fun p ↦ κ p) f h`
  and `1 - 10 = -9 < ece μP (fun p ↦ κ p) f h`. -/
theorem counterexample_thm_inc_bound_and_binary_cor :
    ∃ (q : EuclideanSpace ℝ (Fin 2) → ℝ)
      (hP : EuclideanSpace ℝ (Fin 2) → ℝ)
      (f : EuclideanSpace ℝ (Fin 2) → Bool)
      (h : EuclideanSpace ℝ (Fin 2) → Bool × ℝ)
      (κ : Kernel ℝ (EuclideanSpace ℝ (Fin 2))),
      let μX : Measure (EuclideanSpace ℝ (Fin 2)) :=
        volume.withDensity fun x ↦ ENNReal.ofReal (q x)
      let μP : Measure ℝ := μX.map hP
      let P₂ : Set ℝ :=
        {p : ℝ | 1 / 2 ≤ fiberAcc (fun p ↦ κ p) f (Prod.fst ∘ h) p}
      IsOrbitDecomposition horizReflectSubgroup
        {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0}
        volume (volume.restrict {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0})
        Measure.count (fun _ _ ↦ 1) ∧
      Differentiable ℝ hP ∧ (∀ x, fderiv ℝ hP x ≠ 0) ∧
      Measurable q ∧ (∀ x, 0 ≤ q x) ∧ ∫ x, q x ∂volume = 1 ∧
      Measurable f ∧
      IsInvariant horizReflectSubgroup h ∧ Prod.snd ∘ h = hP ∧
      μP = volume.restrict (Icc (0 : ℝ) 1) ∧
      IsProbabilityMeasure μP ∧ μP (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      IsFiberwiseDisintegration hP μX (Icc (0 : ℝ) 1)ᶜ κ ∧
      (∃ x, q x ≠ 0) ∧
      (∀ x, q x ≠ 0 → ∃ g : horizReflectSubgroup, q (g • x) ≠ 0 ∧ f (g • x) ≠ f x) ∧
      (∀ x, q x ≠ 0 →
        majorityOrbitDissent
          (orbitMeasure Measure.count (fun _ (_ : horizReflectSubgroup) ↦ 1)) q f x = 10) ∧
      P₂ = Icc (0 : ℝ) 1 ∧ μP.real P₂ = 1 ∧
      ece μP (fun p ↦ κ p) f h = 1 / 4 ∧
      1 / 2 + (∫ p, |1 / 2 - p| ∂μP) - 10 * μP.real P₂ = -37 / 4 ∧
      1 / 2 + (∫ p, |1 / 2 - p| ∂μP) - 10 * μP.real P₂ < ece μP (fun p ↦ κ p) f h ∧
      (1 - (10 : ℝ)) = -9 ∧
      (1 - (10 : ℝ)) < ece μP (fun p ↦ κ p) f h := by
  classical
  let J : Set ℝ := Icc (-1 / 2 : ℝ) (1 / 2)
  let J_nz : Set ℝ := J \ {0}
  let I_y : Set ℝ := Icc (0 : ℝ) (1 / 10)
  let I01 : Set ℝ := Icc (0 : ℝ) 1
  let S : Set (EuclideanSpace ℝ (Fin 2)) := equiv2 ⁻¹' (J_nz ×ˢ I_y)
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := S.indicator (fun _ ↦ (10 : ℝ))
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := (10 : ℝ) • EuclideanSpace.proj 1
  let hP : EuclideanSpace ℝ (Fin 2) → ℝ := L
  let f : EuclideanSpace ℝ (Fin 2) → Bool := fun x ↦ decide (0 ≤ x 0)
  let h : EuclideanSpace ℝ (Fin 2) → Bool × ℝ := fun x ↦ (true, hP x)
  let κ_prod : Kernel ℝ (ℝ × ℝ) :=
    Kernel.const ℝ (volume.restrict J) ×ₖ
      Kernel.deterministic (fun p : ℝ ↦ p / 10) (measurable_id.div_const 10)
  let κ : Kernel ℝ (EuclideanSpace ℝ (Fin 2)) :=
    Kernel.piecewise (s := I01) isClosed_Icc.measurableSet (κ_prod.map equiv2.symm) 0
  refine ⟨q, hP, f, h, κ, ?_⟩
  intro μX μP P₂
  have hJ_meas : MeasurableSet J := isClosed_Icc.measurableSet
  have hJnz_meas : MeasurableSet J_nz := hJ_meas.diff (measurableSet_singleton 0)
  have hIy_meas : MeasurableSet I_y := isClosed_Icc.measurableSet
  have hI01_meas : MeasurableSet I01 := isClosed_Icc.measurableSet
  have hS_meas : MeasurableSet S := equiv2.measurable (hJnz_meas.prod hIy_meas)
  have hJ_prob : IsProbabilityMeasure (volume.restrict J) := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hJnz_ae : (J_nz : Set ℝ) =ᵐ[volume] J := by
    have hdiff : volume (J \ J_nz) = 0 := measure_mono_null (fun t ht ↦ by
      simp only [J_nz, Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not] at ht
      exact ht.2 ht.1) Real.volume_singleton
    exact ae_eq_set.2 ⟨measure_mono_null (fun t ht ↦ absurd ht.1.1 ht.2) measure_empty, hdiff⟩
  have hhP_apply : ∀ x : EuclideanSpace ℝ (Fin 2), hP x = 10 * x 1 := fun _ ↦ rfl
  have hhP_diff : Differentiable ℝ hP := L.differentiable
  have hhP_grad : ∀ x, fderiv ℝ hP x ≠ 0 := fun x hzero ↦ by
    have h10 : L (EuclideanSpace.single 1 1) = 10 := by simp [L]
    have h0 : L (EuclideanSpace.single 1 1) = 0 := by rw [← L.fderiv (x := x), hzero]; rfl
    linarith
  have hq_meas : Measurable q := measurable_const.indicator hS_meas
  have hq_nn : ∀ x, 0 ≤ q x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ by norm_num) x
  have hq_one : ∫ x, q x ∂volume = 1 := by
    have hcomp := measurePreserving_equiv2.integral_comp'
      (fun z : ℝ × ℝ ↦ (J_nz ×ˢ I_y).indicator (fun _ ↦ (10 : ℝ)) z)
    change (∫ x, (fun z : ℝ × ℝ ↦ (J_nz ×ˢ I_y).indicator (fun _ ↦ (10 : ℝ)) z) (equiv2 x)
        ∂volume) = 1
    rw [hcomp, integral_indicator (hJnz_meas.prod hIy_meas), setIntegral_const,
      Measure.real, Measure.prod_prod, measure_congr hJnz_ae, Real.volume_Icc, Real.volume_Icc]
    norm_num [ENNReal.toReal_mul]
  have hf_meas : Measurable f := by
    refine measurable_to_bool ?_
    have hF0 : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} :=
      isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
        |>.measurableSet
    convert hF0 using 1; ext x; simp [f]
  have hh_inv : IsInvariant horizReflectSubgroup h := by
    rw [isInvariant_iff]; intro g x; simp [h, hhP_apply, horizReflect_smul_one]
  have hμX_apply : ∀ B : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet B →
      μX B = 10 * ((volume.restrict J).prod (volume.restrict I_y)) (equiv2.symm ⁻¹' B) := by
    intro B hB
    have hB' : MeasurableSet (equiv2.symm ⁻¹' B) := equiv2.symm.measurable hB
    dsimp only [μX]
    rw [withDensity_apply _ hB, ← lintegral_indicator hB]
    have hfun : B.indicator (fun x ↦ ENNReal.ofReal (q x)) =
        (fun z : ℝ × ℝ ↦ (equiv2.symm ⁻¹' B).indicator (1 : ℝ × ℝ → ℝ≥0∞) z *
          (J_nz ×ˢ I_y).indicator (fun _ ↦ (10 : ℝ≥0∞)) z) ∘ equiv2 := by
      ext x
      have hx : equiv2.symm (equiv2 x) = x := equiv2.symm_apply_apply x
      by_cases hxB : x ∈ B <;> by_cases hxS : equiv2 x ∈ J_nz ×ˢ I_y <;>
        simp [q, S, hx, hxB, hxS, ENNReal.ofReal_ofNat]
    have hmeas_z : Measurable fun z : ℝ × ℝ ↦
        (equiv2.symm ⁻¹' B).indicator (1 : ℝ × ℝ → ℝ≥0∞) z *
          (J_nz ×ˢ I_y).indicator (fun _ ↦ (10 : ℝ≥0∞)) z :=
      (measurable_const.indicator hB').mul (measurable_const.indicator (hJnz_meas.prod hIy_meas))
    have hcomp := measurePreserving_equiv2.lintegral_comp hmeas_z
    rw [hfun]
    change (∫⁻ a, ((equiv2.symm ⁻¹' B).indicator (1 : ℝ × ℝ → ℝ≥0∞) (equiv2 a) *
        (J_nz ×ˢ I_y).indicator (fun _ ↦ (10 : ℝ≥0∞)) (equiv2 a)) ∂volume) = _
    rw [hcomp]
    have hprod_ae : (J_nz ×ˢ I_y : Set (ℝ × ℝ)) =ᵐ[volume.prod volume] J ×ˢ I_y := by
      refine ae_eq_set.2 ⟨?_, ?_⟩
      · exact measure_mono_null (fun z hz ↦ absurd hz.1.2 (fun _ ↦ hz.2 ⟨hz.1.1.1, hz.1.2⟩))
          measure_empty
      · have hsub : (J ×ˢ I_y) \ (J_nz ×ˢ I_y) ⊆ ({0} : Set ℝ) ×ˢ I_y :=
          fun ⟨_, y⟩ ⟨⟨htJ, hyI⟩, hnot⟩ ↦ ⟨by_contra fun ht0 ↦ hnot ⟨⟨htJ, ht0⟩, hyI⟩, hyI⟩
        exact measure_mono_null hsub (by rw [Measure.prod_prod, Real.volume_singleton, zero_mul])
    have hcongr : (fun z : ℝ × ℝ ↦ (equiv2.symm ⁻¹' B).indicator (1 : ℝ × ℝ → ℝ≥0∞) z *
        (J_nz ×ˢ I_y).indicator (fun _ ↦ (10 : ℝ≥0∞)) z) =ᵐ[volume.prod volume]
        fun z : ℝ × ℝ ↦ 10 * (J ×ˢ I_y).indicator ((equiv2.symm ⁻¹' B).indicator 1) z := by
      filter_upwards [hprod_ae] with z hz
      have hmem : z ∈ J_nz ×ˢ I_y ↔ z ∈ J ×ˢ I_y := hz
      by_cases hzB : z ∈ equiv2.symm ⁻¹' B <;> by_cases hzR : z ∈ J ×ˢ I_y <;>
        simp [hzB, hzR, hmem.2, mt hmem.1]
    rw [lintegral_congr_ae hcongr,
      lintegral_const_mul 10 ((measurable_const.indicator hB').indicator (hJ_meas.prod hIy_meas) :
        Measurable fun z : ℝ × ℝ ↦ (J ×ˢ I_y).indicator ((equiv2.symm ⁻¹' B).indicator 1) z),
      lintegral_indicator (hJ_meas.prod hIy_meas), lintegral_indicator_one hB',
      Measure.prod_restrict]
  have hμP_eq : μP = volume.restrict I01 := by
    change μX.map hP = volume.restrict I01
    ext B hB
    rw [Measure.map_apply hhP_diff.continuous.measurable hB,
      hμX_apply _ (hhP_diff.continuous.measurable hB)]
    have hpre : equiv2.symm ⁻¹' (hP ⁻¹' B) = Set.univ ×ˢ ((fun y : ℝ ↦ 10 * y) ⁻¹' B) := by
      ext ⟨t, y⟩; simp [hhP_apply, equiv2_symm_snd]
    have hmul_meas : Measurable (fun y : ℝ ↦ 10 * y) := measurable_id.const_mul 10
    rw [hpre, Measure.prod_prod, measure_univ, one_mul,
      Measure.restrict_apply (hmul_meas hB), Measure.restrict_apply hB,
      ← lintegral_indicator_one ((hmul_meas hB).inter hIy_meas),
      ← lintegral_indicator_one (hB.inter hI01_meas)]
    have hl := lintegral_Icc_ten_mul (g := B.indicator (1 : ℝ → ℝ≥0∞))
      (measurable_const.indicator hB)
    refine (congrArg (10 * ·) (lintegral_congr fun y ↦ ?_)).trans
      (hl.trans (lintegral_congr fun p ↦ ?_))
    · by_cases hyB : 10 * y ∈ B <;> by_cases hyI : y ∈ I_y <;>
        simp only [I_y, Set.indicator_apply, Set.mem_inter_iff, Set.mem_preimage,
          hyB, hyI, Pi.one_apply, and_self, and_true, and_false, ↓reduceIte]
    · by_cases hpB : p ∈ B <;> by_cases hpI : p ∈ I01 <;>
        simp only [I01, Set.indicator_apply, Set.mem_inter_iff, hpB, hpI, Pi.one_apply,
          and_self, and_true, and_false, ↓reduceIte]
  have hμP_prob : IsProbabilityMeasure μP := ⟨by
    rw [hμP_eq, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hμP_supp : μP (Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [hμP_eq, Measure.restrict_apply hI01_meas.compl, compl_inter_self, measure_empty]
  have hκ_on : ∀ p ∈ I01,
      κ p = ((volume.restrict J).prod (Measure.dirac (p / 10))).map equiv2.symm := fun p hp ↦ by
    simp [κ, κ_prod, Kernel.piecewise_apply, hp, Kernel.map_apply _ equiv2.symm.measurable,
      Kernel.prod_apply, Kernel.const_apply, Kernel.deterministic_apply]
  have hκ_off : ∀ p ∈ I01ᶜ, κ p = 0 := fun p hp ↦ by
    have hp' : p ∉ I01 := hp; simp [κ, Kernel.piecewise_apply, hp']
  have hdisint : IsFiberwiseDisintegration hP μX I01ᶜ κ := by
    rw [isFiberwiseDisintegration_iff]
    refine ⟨hI01_meas.compl, hμP_supp, hκ_off, ?_, ?_⟩
    · intro p hp
      rw [hκ_on p (not_not.1 hp)]
      have hprob_p : IsProbabilityMeasure
          (((volume.restrict J).prod (Measure.dirac (p / 10))).map equiv2.symm) :=
        ⟨by rw [Measure.map_apply equiv2.symm.measurable MeasurableSet.univ,
              Set.preimage_univ, measure_univ]⟩
      refine ⟨hprob_p, inferInstance, inferInstance, ?_⟩
      rw [Measure.map_apply equiv2.symm.measurable
        (hhP_diff.continuous.measurable (measurableSet_singleton p)).compl]
      have hpre : equiv2.symm ⁻¹' (hP ⁻¹' {p})ᶜ = Set.univ ×ˢ ({p / 10} : Set ℝ)ᶜ := by
        ext ⟨t, y⟩
        simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, hhP_apply, equiv2_symm_snd,
          mem_prod, mem_univ, true_and]
        exact not_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [hpre, Measure.prod_prod,
        Measure.dirac_apply' (p / 10) (measurableSet_singleton _).compl]
      simp
    · intro B hB
      change ∫⁻ p, κ p B ∂μP = μX B
      have hB' : MeasurableSet (equiv2.symm ⁻¹' B) := equiv2.symm.measurable hB
      have hlhs : ∫⁻ p, κ p B ∂μP =
          ∫⁻ p, I01.indicator
            (fun p' ↦ ((volume.restrict J).prod (Measure.dirac (p' / 10))) (equiv2.symm ⁻¹' B)) p
            ∂volume := by
        rw [hμP_eq, ← lintegral_indicator hI01_meas]
        refine lintegral_congr fun p ↦ ?_
        by_cases hp : p ∈ I01
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, hκ_on p hp,
            Measure.map_apply equiv2.symm.measurable hB]
        · simp [hp]
      rw [hlhs, hμX_apply B hB, Measure.prod_apply_symm hB']
      have hdirac : ∀ p : ℝ,
          ((volume.restrict J).prod (Measure.dirac (p / 10))) (equiv2.symm ⁻¹' B) =
            (volume.restrict J) {t : ℝ | (t, p / 10) ∈ equiv2.symm ⁻¹' B} := fun p ↦ by
        rw [Measure.prod_apply_symm hB', lintegral_dirac' _ (measurable_measure_prodMk_right hB')]
        rfl
      simp_rw [hdirac]
      rw [← lintegral_indicator hIy_meas]
      have hl := lintegral_Icc_ten_mul (g := fun p' : ℝ ↦
        (volume.restrict J) {t : ℝ | (t, p' / 10) ∈ equiv2.symm ⁻¹' B})
        ((measurable_measure_prodMk_right hB').comp (measurable_id.div_const 10))
      refine hl.symm.trans (congrArg (10 * ·) (lintegral_congr fun y ↦ ?_))
      by_cases hy : y ∈ I_y
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, show (10 * y / 10 : ℝ) = y by ring]
        rfl
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
  have hx_wit : ∃ x, q x ≠ 0 := by
    refine ⟨equiv2.symm (1 / 4, 1 / 20), ?_⟩
    have hm : equiv2.symm (1 / 4, 1 / 20) ∈ S := by
      simp only [S, J_nz, J, I_y, mem_preimage, equiv2.apply_symm_apply, mem_prod, Set.mem_sdiff,
        mem_Icc]
      norm_num
    dsimp only [q]; rw [Set.indicator_of_mem hm]; norm_num
  have hflip_mem_S : ∀ x, x ∈ S → horizFlip • x ∈ S := fun x ⟨⟨⟨hx1, hx2⟩, hx0⟩, hy⟩ ↦ by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, by simpa [equiv2_apply, horizFlip_smul_one] using hy⟩
    · simp only [equiv2_apply, horizFlip_smul_zero] at hx2 ⊢; linarith
    · simp only [equiv2_apply, horizFlip_smul_zero] at hx1 ⊢; linarith
    · simp only [equiv2_apply, horizFlip_smul_zero, mem_singleton_iff] at hx0 ⊢
      exact neg_ne_zero.2 hx0
  have hinc_inv : ∀ x, q x ≠ 0 → ∃ g : horizReflectSubgroup, q (g • x) ≠ 0 ∧ f (g • x) ≠ f x := by
    intro x hqx
    have hxS : x ∈ S := by_contra fun hnot ↦ hqx (Set.indicator_of_notMem hnot _)
    have hx0 : x 0 ≠ 0 := by simpa [equiv2_apply] using hxS.1.2
    refine ⟨horizFlip, by simp [q, hflip_mem_S x hxS], ?_⟩
    dsimp only [f]; rw [horizFlip_smul_zero]
    rcases lt_or_gt_of_ne hx0 with hneg | hpos
    · simp [show 0 ≤ -x 0 by linarith, show ¬ 0 ≤ x 0 by linarith]
    · simp [show ¬ 0 ≤ -x 0 by linarith, hpos.le]
  have hdiss_eq : ∀ x, q x ≠ 0 →
      majorityOrbitDissent
        (orbitMeasure Measure.count (fun _ (_ : horizReflectSubgroup) ↦ 1)) q f x = 10 := by
    intro x hqx
    have hxS : x ∈ S := by_contra fun hnot ↦ hqx (Set.indicator_of_notMem hnot _)
    have hx0 : x 0 ≠ 0 := by simpa [equiv2_apply] using hxS.1.2
    have hfxS : horizFlip • x ∈ S := hflip_mem_S x hxS
    have hterm : ∀ y : Bool,
        ∫ z, q z * {w | f w ≠ y}.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) z
          ∂orbitMeasure Measure.count (fun _ (_ : horizReflectSubgroup) ↦ 1) x = 10 := fun y ↦ by
      have hy_set : MeasurableSet {w : EuclideanSpace ℝ (Fin 2) | f w ≠ y} :=
        hf_meas (MeasurableSet.of_discrete (s := ({y} : Set Bool)ᶜ))
      have hint_z : AEStronglyMeasurable
          (fun z ↦ q z * {w | f w ≠ y}.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) z)
          (orbitMeasure Measure.count (fun _ (_ : horizReflectSubgroup) ↦ 1) x) :=
        (hq_meas.mul (measurable_const.indicator hy_set)).aestronglyMeasurable
      rw [integral_orbitMeasure_real (μG := Measure.count)
        (α := fun _ (_ : horizReflectSubgroup) ↦ 1) (x := x) Measurable.of_discrete
        measurable_const (fun _ ↦ zero_le_one) hint_z, integral_fintype Integrable.of_finite]
      rw [show (Finset.univ : Finset horizReflectSubgroup) = {1, horizFlip} from rfl,
        Finset.sum_pair one_ne_horizFlip]
      simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul, mul_one,
        q, hxS, hfxS, Set.indicator_of_mem]
      rcases lt_or_gt_of_ne hx0 with hneg | hpos
      · have hx_f : f x = false := by dsimp only [f]; exact decide_eq_false (by linarith)
        have hfx_t : f (horizFlip • x) = true := by
          dsimp only [f]; rw [horizFlip_smul_zero]; exact decide_eq_true (by linarith)
        cases y
        · rw [Set.indicator_of_notMem (by simp [hx_f]), Set.indicator_of_mem (by simp [hfx_t])]
          norm_num
        · rw [Set.indicator_of_mem (by simp [hx_f]), Set.indicator_of_notMem (by simp [hfx_t])]
          norm_num
      · have hx_t : f x = true := by dsimp only [f]; exact decide_eq_true hpos.le
        have hfx_f : f (horizFlip • x) = false := by
          dsimp only [f]; rw [horizFlip_smul_zero]; exact decide_eq_false (by linarith)
        cases y
        · rw [Set.indicator_of_mem (by simp [hx_t]), Set.indicator_of_notMem (by simp [hfx_f])]
          norm_num
        · rw [Set.indicator_of_notMem (by simp [hx_t]), Set.indicator_of_mem (by simp [hfx_f])]
          norm_num
    rw [majorityOrbitDissent_def]; simp_rw [hterm]; simp
  have hacc_half : ∀ p : ℝ,
      fiberAcc (fun p ↦ κ p) f (Prod.fst ∘ h) p = I01.indicator (fun _ ↦ (1 / 2 : ℝ)) p := by
    intro p; by_cases hp : p ∈ I01
    · rw [Set.indicator_of_mem hp, fiberAcc_apply, hκ_on p hp]
      have hF0 : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0} :=
        isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
          |>.measurableSet
      have heq_set : {z : EuclideanSpace ℝ (Fin 2) | f z = (Prod.fst ∘ h) z} =
          {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0} := by ext z; simp [f, h]
      rw [heq_set, integral_indicator_one hF0, Measure.real,
        Measure.map_apply equiv2.symm.measurable hF0]
      have hpre : equiv2.symm ⁻¹' {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0} =
          Ici (0 : ℝ) ×ˢ Set.univ := by ext ⟨t, y⟩; simp [equiv2_symm_fst]
      have hJ_inter : Ici (0 : ℝ) ∩ J = Icc (0 : ℝ) (1 / 2) := by
        ext t; simp only [J, mem_inter_iff, mem_Ici, mem_Icc]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith, h2⟩⟩
      rw [hpre, Measure.prod_prod, Measure.restrict_apply measurableSet_Ici, hJ_inter,
        Real.volume_Icc, measure_univ, mul_one]; norm_num
    · rw [Set.indicator_of_notMem hp, fiberAcc_apply, hκ_off p hp, integral_zero_measure]
  have hP₂_eq : P₂ = Icc (0 : ℝ) 1 := by
    ext p; dsimp only [P₂]; rw [mem_ofPred_eq, hacc_half p]
    by_cases hp : p ∈ I01
    · simp only [I01, Set.indicator_of_mem hp, hp, iff_true]; norm_num
    · simp only [I01, Set.indicator_of_notMem hp, hp, iff_false]; norm_num
  have hP₂_real : μP.real P₂ = 1 := by
    rw [hP₂_eq, hμP_eq, Measure.real, Measure.restrict_apply isClosed_Icc.measurableSet,
      inter_self, Real.volume_Icc]; norm_num
  have hint_abs : ∫ p, |1 / 2 - p| ∂μP = 1 / 4 := by rw [hμP_eq]; exact integral_Icc_abs_half_sub
  have hece_val : ece μP (fun p ↦ κ p) f h = 1 / 4 := by
    rw [ece_def, hμP_eq]
    have hcongr : EqOn (fun p ↦ |fiberAcc (fun p ↦ κ p) f (Prod.fst ∘ h) p - p|)
        (fun p ↦ |1 / 2 - p|) I01 := fun p hp ↦ by
      dsimp only; rw [hacc_half p, Set.indicator_of_mem hp]
    rw [setIntegral_congr_fun hI01_meas hcongr]; exact integral_Icc_abs_half_sub
  refine ⟨isOrbitDecomposition_horizReflect, hhP_diff, hhP_grad, hq_meas, hq_nn, hq_one,
    hf_meas, hh_inv, rfl, hμP_eq, hμP_prob, hμP_supp, hdisint, hx_wit, hinc_inv, hdiss_eq,
    hP₂_eq, hP₂_real, hece_val, ?_, ?_, by norm_num, ?_⟩
  · rw [hint_abs, hP₂_real]; norm_num
  · rw [hint_abs, hP₂_real, hece_val]; norm_num
  · rw [hece_val]; norm_num

end ContinuousCounterexample

end Papers.arxiv_2510_21691
