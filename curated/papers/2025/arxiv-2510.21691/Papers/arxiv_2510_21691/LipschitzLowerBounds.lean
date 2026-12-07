module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Berman, Jacob Ginesin, Marco Pacini,
   Robin Walters, "On Uncertainty Calibration for Equivariant Functions", arXiv:2510.21691 (v1),
   https://arxiv.org/abs/2510.21691. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Orthogonal
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2510_21691.CoareaBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Fiber-Independent Coarea and Lipschitz ECE Lower Bounds

This module formalizes exact discrete fiber-independent accuracy and ECE lower bounds, sharp
repaired continuous coarea and Lipschitz ECE lower bounds on `EuclideanSpace ℝ (Fin d)` via
`coareaFiberDensity` and `(d - 1)`-dimensional Euclidean Hausdorff fiber mass bounds, and a
2-dimensional horizontal-reflection counterexample on `EuclideanSpace ℝ (Fin 2)` refuting the
unadjusted continuous orbit-mass substitutions (`arXiv:2510.21691v1`, Section 4.5), proved under
standard Lean axioms.

## Source correspondence

* Section 4.5, Proposition 4 `prop:h_p_low` (`main.tex:644-663`):
  `fiberMass_ge_orbitDensity_min_fintype`,
  `accCls_fiber_ge_one_sub_inv_orbitDensity_min_fintype`,
  `ece_ge_setIntegral_sub_of_fintype_orbitDensity_min`,
  `fiberAcc_ge_one_sub_div_of_fiber_orbitDecomposition`,
  `ece_ge_setIntegral_coareaFiberDensity_mul_sub`,
  `ece_ge_setIntegral_coareaFiberDensity_of_fiber_orbitDecomposition`,
  `counterexample_prop_h_p_low_and_lowest`.
* Section 4.5, Proposition 5 `prop:lowest` (`main.tex:669-683`):
  `ece_ge_lipschitz_fiberMass_bounds`, `counterexample_prop_h_p_low_and_lowest`.
* Source discrepancies (`README.md#formalization-notes`): `prop:h_p_low` and `prop:lowest` are
  proved
  in exact discrete and repaired continuous Hausdorff-fiber forms and refuted in literal
  continuous form by `counterexample_prop_h_p_low_and_lowest`.
-/

public section

namespace Papers.arxiv_2510_21691

open MeasureTheory Measure Set Filter Function ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Internal minority-dissent and interval integration helpers -/

section InternalHelpers

private theorem setIntegral_Icc_linear_aux {a b c m : ℝ} (hab : a ≤ b) :
    ∫ p in Set.Icc a b, (c + m * p) ∂volume = c * (b - a) + m * (b ^ 2 - a ^ 2) / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ p ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ c * t + m * (t ^ 2 / 2)) (c + m * p) p := fun p _ ↦
    (by simpa using (hasDerivAt_id p).const_mul c : HasDerivAt (fun t : ℝ ↦ c * t) c p).add
      (by convert ((hasDerivAt_pow 2 p).div_const 2).const_mul m using 1; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable a b)]; ring

private theorem integrable_mul_indicator_aux {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {q : X → ℝ} (hq_int : Integrable q μ) (hq_nn : ∀ z, 0 ≤ q z) {s : Set X}
    (hs : MeasurableSet s) : Integrable (fun z ↦ q z * s.indicator (1 : X → ℝ) z) μ :=
  hq_int.mono' (hq_int.aestronglyMeasurable.mul
    (measurable_const.indicator hs).aestronglyMeasurable) (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_nn z)]
      by_cases hz : z ∈ s <;> simp [hz, hq_nn z])

private theorem measurable_minorityOrbitDissent_aux
    {G X Y : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X]
    [Fintype Y] [Nonempty Y] [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y]
    [BorelSpace Y] {F : Set X} {μX ν : Measure X} {μG : Measure G} [SFinite μG]
    {α : X → G → ℝ} (hdec : IsOrbitDecomposition G F μX ν μG α) {q : X → ℝ}
    (hq_meas : Measurable q) {f : X → Y} (hf_meas : Measurable f) :
    Measurable (minorityOrbitDissent (orbitMeasure μG α) q f) := by
  let term : Y → X → ℝ := fun y x ↦
    ∫ z, q z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z ∂orbitMeasure μG α x
  have hterm : ∀ y : Y, Measurable (term y) := fun y ↦ by
    have hmy := (measurableSet_singleton y).compl.preimage hf_meas
    rw [show term y = fun x ↦ ∫ g : G, (q (g • x) *
        {w : X | f w ≠ y}.indicator (1 : X → ℝ) (g • x)) * α x g ∂μG from funext fun x ↦
      integral_orbitMeasure_real (hdec.measurable_smul_left x) (hdec.measurable_weight_apply x)
        (hdec.weight_nonneg x)
        (hq_meas.mul (measurable_const.indicator hmy)).aestronglyMeasurable]
    exact (((hq_meas.mul (measurable_const.indicator hmy)).comp hdec.measurable_smul).mul
      (hdec.measurable_weight.comp measurable_swap)).stronglyMeasurable
      |>.integral_prod_left'.measurable
  have hind : ∀ (s : Finset Y) (hs : s.Nonempty),
      Measurable fun x : X ↦ s.sup' hs (fun y ↦ term y x) := by
    intro s hs
    classical
    induction s using Finset.cons_induction with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | cons a t hat ih =>
      rcases t.eq_empty_or_nonempty with rfl | hne
      · simpa using hterm a
      · rw [show (fun x ↦ (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) fun y ↦ term y x)
            = fun x ↦ max (term a x) (t.sup' hne fun y ↦ term y x) from
          funext fun x ↦ Finset.sup'_cons hne _]; exact (hterm a).max (ih hne)
  rw [show minorityOrbitDissent (orbitMeasure μG α) q f = fun x ↦
      Finset.univ.sup' Finset.univ_nonempty (fun y ↦ term y x) from
    funext fun x ↦ minorityOrbitDissent_def _ _ _ _]; exact hind Finset.univ Finset.univ_nonempty

private theorem errCls_withDensity_le_integral_minorityOrbitDissent
    {G X Y : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X]
    [Fintype Y] [Nonempty Y] [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y]
    [BorelSpace Y] {F : Set X} {μX ν : Measure X} {μG : Measure G} [SFinite μG]
    {α : X → G → ℝ} (hdec : IsOrbitDecomposition G F μX ν μG α) {q : X → ℝ}
    (hq_meas : Measurable q) (hq_nn : ∀ x, 0 ≤ q x) (hq_int : Integrable q μX)
    {f hY : X → Y} (hf_meas : Measurable f) (hhY_meas : Measurable hY)
    (hhY_inv : IsInvariant G hY) : errCls (μX.withDensity fun x ↦ ENNReal.ofReal (q x)) f hY ≤
      ∫ x in F, minorityOrbitDissent (orbitMeasure μG α) q f x ∂ν := by
  have hm_neq : MeasurableSet {z : X | f z ≠ hY z} :=
    (isOpen_ne_fun continuous_fst continuous_snd).measurableSet.preimage (hf_meas.prodMk hhY_meas)
  let g_err : X → ℝ := fun x ↦ q x * {z : X | f z ≠ hY z}.indicator (1 : X → ℝ) x
  have herr_eq :
      errCls (μX.withDensity fun x ↦ ENNReal.ofReal (q x)) f hY = ∫ x, g_err x ∂μX := by
    rw [errCls_def, integral_withDensity_eq_integral_toReal_smul hq_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [g_err]; rw [ENNReal.toReal_ofReal (hq_nn x), smul_eq_mul])
  have hint_diss : IntegrableOn (minorityOrbitDissent (orbitMeasure μG α) q f) F ν := by
    have hq_orb_ae : ∀ᵐ x ∂ν.restrict F, Integrable q (orbitMeasure μG α x) := by
      have hbind : Integrable q (ν.bind (orbitMeasure μG α)) := hdec.bind_eq ▸ hq_int
      rw [hdec.restrict_eq_self]; exact (Measure.integrable_bind_iff
        hdec.measurable_orbitMeasure hbind.aestronglyMeasurable).1 hbind |>.1
    refine (hdec.integrable_orbitIntegral hdec.measurable_orbitMeasure hq_int).mono'
      (measurable_minorityOrbitDissent_aux (hdec := hdec) hq_meas hf_meas).aestronglyMeasurable ?_
    filter_upwards [hq_orb_ae] with x hqx; obtain ⟨y₀⟩ := ‹Nonempty Y›
    have hnn : 0 ≤ minorityOrbitDissent (orbitMeasure μG α) q f x := (integral_nonneg fun z ↦
      mul_nonneg (hq_nn z) (Set.indicator_nonneg (fun _ _ ↦ by norm_num) z)).trans
      (le_minorityOrbitDissent _ q f x y₀)
    rw [Real.norm_of_nonneg hnn, minorityOrbitDissent_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun y _ ↦ integral_mono
      (integrable_mul_indicator_aux hqx hq_nn
        ((measurableSet_singleton y).compl.preimage hf_meas))
      hqx fun z ↦ by by_cases hfz : f z = y <;> simp [hfz, hq_nn z]
  rw [herr_eq, hdec.integral_eq hdec.measurable_orbitMeasure.aemeasurable
    (integrable_mul_indicator_aux hq_int hq_nn hm_neq)]
  refine integral_mono (hdec.integrable_orbitIntegral hdec.measurable_orbitMeasure
    (integrable_mul_indicator_aux hq_int hq_nn hm_neq)) hint_diss fun x ↦ ?_
  have hm_yx := (measurableSet_singleton (hY x)).compl.preimage hf_meas
  have horb_eq : ∫ z, g_err z ∂orbitMeasure μG α x =
      ∫ z, q z * {w : X | f w ≠ hY x}.indicator (1 : X → ℝ) z ∂orbitMeasure μG α x := by
    dsimp only [g_err]
    rw [integral_orbitMeasure_real (μG := μG) (hdec.measurable_smul_left x)
        (hdec.measurable_weight_apply x) (hdec.weight_nonneg x)
        (φ := fun z ↦ q z * {w : X | f w ≠ hY w}.indicator (1 : X → ℝ) z)
        (hq_meas.mul (measurable_const.indicator hm_neq)).aestronglyMeasurable,
      integral_orbitMeasure_real (μG := μG) (hdec.measurable_smul_left x)
        (hdec.measurable_weight_apply x) (hdec.weight_nonneg x)
        (φ := fun z ↦ q z * {w : X | f w ≠ hY x}.indicator (1 : X → ℝ) z)
        (hq_meas.mul (measurable_const.indicator hm_yx)).aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g ↦ by
      dsimp only [g_err]; have hhx : hY (g • x) = hY x := isInvariant_iff.1 hhY_inv g x
      by_cases hfg : f (g • x) = hY x <;> simp [hhx, hfg])
  rw [horb_eq]; exact le_minorityOrbitDissent (orbitMeasure μG α) q f x (hY x)

private theorem setIntegral_coareaFiberDensity_mul_eq_aux {d : ℕ}
    {q hP : EuclideanSpace ℝ (Fin d) → ℝ} (hq_meas : Measurable q) (hq_nn : ∀ x, 0 ≤ q x)
    (hq_int : Integrable q volume) (hhP : Differentiable ℝ hP) (hgrad : ∀ x, fderiv ℝ hP x ≠ 0)
    (m' : ℝ) : ∫ p in Set.Icc 0 m', coareaFiberDensity d q hP p * (m' - p) ∂volume =
      ∫ p in Set.Icc 0 m', (m' - p)
        ∂((volume.withDensity fun x ↦ ENNReal.ofReal (q x)).map hP) := by
  have hcf_int := integrable_coareaFiberDensity hq_meas hq_nn hq_int hhP hgrad
  rw [map_withDensity_eq_withDensity_coareaFiberDensity hq_meas hq_nn hq_int hhP hgrad,
    ← integral_indicator isClosed_Icc.measurableSet,
    ← integral_indicator isClosed_Icc.measurableSet,
    integral_withDensity_eq_integral_toReal_smul₀
      hcf_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_); dsimp only
  rw [ENNReal.toReal_ofReal (coareaFiberDensity_nonneg hq_nn hP p), smul_eq_mul]
  by_cases hp : p ∈ Set.Icc 0 m' <;> simp [hp]

private theorem integral_withDensity_Icc_four_aux {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ)
    {c m : ℝ} (hg : ∀ p ∈ Set.Icc a b, 4 * g p = c + m * p) :
    ∫ p, g p ∂(volume.withDensity ((Set.Icc a b).indicator fun _ ↦ (4 : ℝ≥0∞))) =
      c * (b - a) + m * (b ^ 2 - a ^ 2) / 2 := by
  rw [show volume.withDensity ((Set.Icc a b).indicator fun _ ↦ (4 : ℝ≥0∞)) =
      volume.withDensity fun p ↦ ENNReal.ofReal ((Set.Icc a b).indicator (fun _ ↦ (4 : ℝ)) p) by
      congr 1; ext p; by_cases hp : p ∈ Set.Icc a b <;> simp [hp, ENNReal.ofReal_ofNat],
    integral_withDensity_eq_integral_toReal_smul
      ((measurable_const.indicator isClosed_Icc.measurableSet).ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    show (∫ p : ℝ, (ENNReal.ofReal ((Set.Icc a b).indicator (fun _ ↦ (4 : ℝ)) p)).toReal •
        g p ∂volume) = ∫ p : ℝ, (Set.Icc a b).indicator (fun t ↦ c + m * t) p ∂volume by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_); dsimp only
      by_cases hp : p ∈ Set.Icc a b
      · rw [indicator_of_mem hp, indicator_of_mem hp, ENNReal.toReal_ofReal (by norm_num),
          smul_eq_mul, hg p hp]
      · simp [hp], integral_indicator isClosed_Icc.measurableSet, setIntegral_Icc_linear_aux hab]

private theorem integral_e2_prod_indicator_aux
    (e2 : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ) (hmp2 : MeasurePreserving e2 volume volume)
    (he2_coord : ∀ x : EuclideanSpace ℝ (Fin 2), e2 x = (x 0, x 1))
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (a b : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
      A.indicator (fun _ ↦ a) (x 0) * B.indicator (fun _ ↦ b) (x 1) ∂volume =
      (volume.real A * a) * (volume.real B * b) := by
  rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦
      A.indicator (fun _ ↦ a) (x 0) * B.indicator (fun _ ↦ b) (x 1)) =
      fun x ↦ A.indicator (fun _ ↦ a) (e2 x).1 * B.indicator (fun _ ↦ b) (e2 x).2 from
      funext fun x ↦ by rw [he2_coord x],
    hmp2.integral_comp e2.measurableEmbedding (fun u : ℝ × ℝ ↦
      A.indicator (fun _ ↦ a) u.1 * B.indicator (fun _ ↦ b) u.2),
    Measure.volume_eq_prod, integral_prod_mul, integral_indicator hA, integral_indicator hB,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]

end InternalHelpers

/-! ### Exact discrete fiber-independent accuracy and ECE lower bounds -/

section DiscreteOrbitLowerBounds

/-- Canonical orbit-representative transversal property: every `G`-orbit on `X` meets
`Set.range (Quotient.out : MulAction.orbitRel.Quotient G X → X)` in a unique point. -/
theorem existsUnique_mem_range_quotient_out (G X : Type*) [Group G] [MulAction G X] (x : X) :
    ∃! y : X, y ∈ Set.range (Quotient.out : MulAction.orbitRel.Quotient G X → X) ∧
      y ∈ MulAction.orbit G x := by
  let qx : MulAction.orbitRel.Quotient G X := ⟦x⟧
  refine ⟨Quotient.out qx, ⟨⟨qx, rfl⟩, Quotient.exact (Quotient.out_eq qx)⟩, fun y hy ↦ ?_⟩
  rcases hy with ⟨⟨qy, rfl⟩, hyorb⟩
  rw [show qy = qx by rw [← Quotient.out_eq qy]; exact Quotient.sound hyorb]

/-- On a finite discrete `G`-space `X`, any fiber `{x | (h x).2 = p}` of a `G`-invariant map
`h : X → Y × ℝ` with positive probability mass `q_Fp = ∑ x, {(h x).2}.indicator (fun _ ↦ q x) p`
contains at least one in-support `G`-orbit, so `q_star ≤ q_Fp` whenever `q_star` lower-bounds
`orbitDensity` on the support of `q`. -/
theorem fiberMass_ge_orbitDensity_min_fintype {G X Y : Type*} [Group G] [Finite G] [Fintype X]
    [MeasurableSpace G] [MeasurableSingletonClass G] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MulAction G X] {q : X → ℝ} (hq_nn : ∀ x, 0 ≤ q x)
    {h : X → Y × ℝ} (hh_inv : IsInvariant G h) {q_star : ℝ} (hq_star : ∀ x, q x ≠ 0 →
      q_star ≤ orbitDensity (orbitMeasure Measure.count (stabilizerInvWeight G)) q x)
    {p : ℝ} (hp_pos : 0 < ∑ x : X, ({(h x).2} : Set ℝ).indicator (fun _ ↦ q x) p) :
    q_star ≤ ∑ x : X, ({(h x).2} : Set ℝ).indicator (fun _ ↦ q x) p := by
  obtain ⟨x₀, _, hx₀_pos⟩ : ∃ x₀ ∈ Finset.univ, 0 < ({(h x₀).2} : Set ℝ).indicator
      (fun _ ↦ q x₀) p := by by_contra! hle; exact not_le_of_gt hp_pos (Finset.sum_nonpos hle)
  have hp_eq : p = (h x₀).2 := by
    by_contra hne; rw [Set.indicator_of_notMem hne] at hx₀_pos; exact lt_irrefl 0 hx₀_pos
  have hqx₀_ne : q x₀ ≠ 0 := by rw [Set.indicator_of_mem hp_eq] at hx₀_pos; exact hx₀_pos.ne'
  have horb_eq : orbitDensity (orbitMeasure Measure.count (stabilizerInvWeight G)) q x₀ =
      ∑ z : X, (MulAction.orbit G x₀).indicator q z := by
    rw [orbitDensity_def, orbitMeasure_stabilizerInvWeight_eq,
      ← integral_indicator MeasurableSet.of_discrete, integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun z _ ↦ by simp [Measure.real]
  calc q_star ≤ orbitDensity (orbitMeasure Measure.count (stabilizerInvWeight G)) q x₀ :=
        hq_star x₀ hqx₀_ne
    _ = ∑ z : X, (MulAction.orbit G x₀).indicator q z := horb_eq
    _ ≤ ∑ z : X, ({(h z).2} : Set ℝ).indicator (fun _ ↦ q z) p := Finset.sum_le_sum fun z _ ↦ by
        by_cases hz : z ∈ MulAction.orbit G x₀
        · rcases hz with ⟨g, rfl⟩
          rw [indicator_of_mem (⟨g, rfl⟩ : g • x₀ ∈ MulAction.orbit G x₀), indicator_of_mem (by
            rw [mem_singleton_iff, isInvariant_iff.1 hh_inv g x₀, hp_eq] :
            p ∈ ({(h (g • x₀)).2} : Set ℝ))]
        · rw [indicator_of_notMem hz]; exact Set.indicator_nonneg (fun _ _ ↦ hq_nn z) p

/-- On a finite discrete `G`-space `X` with orbit-representative transversal `F`, for any
positive-mass confidence fiber `p`, the normalized fiber minority dissent sum is bounded above by
`q_star⁻¹` times the dataset minority dissent sum, yielding `m' ≤ accCls ...`. -/
theorem accCls_fiber_ge_one_sub_inv_orbitDensity_min_fintype
    {G X Y : Type*} [Group G] [Finite G] [Fintype X] [MeasurableSpace G]
    [MeasurableSingletonClass G] [MeasurableSpace X] [MeasurableSingletonClass X] [MulAction G X]
    [Fintype Y] [Nonempty Y] [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y]
    [BorelSpace Y] {F : Set X} (hF : ∀ x : X, ∃! y : X, y ∈ F ∧ y ∈ MulAction.orbit G x)
    {q : X → ℝ} (hq_nn : ∀ x, 0 ≤ q x) {f : X → Y} {h : X → Y × ℝ} (hh_inv : IsInvariant G h)
    {q_star : ℝ} (hq_star_pos : 0 < q_star) (hq_star : ∀ x, q x ≠ 0 →
      q_star ≤ orbitDensity (orbitMeasure Measure.count (stabilizerInvWeight G)) q x)
    {p : ℝ} (hp_pos : 0 < ∑ x : X, ({(h x).2} : Set ℝ).indicator (fun _ ↦ q x) p) :
    let orb := orbitMeasure Measure.count (stabilizerInvWeight G)
    let q_Fp := ∑ x : X, ({(h x).2} : Set ℝ).indicator (fun _ ↦ q x) p
    let q_p : X → ℝ := fun z ↦ ({(h z).2} : Set ℝ).indicator (fun _ ↦ q z / q_Fp) p
    let m' := 1 - q_star⁻¹ * ∫ x in F, minorityOrbitDissent orb q f x ∂Measure.count.restrict F
    ∫ x in F, minorityOrbitDissent orb q_p f x ∂Measure.count.restrict F ≤
      q_star⁻¹ * ∫ x in F, minorityOrbitDissent orb q f x ∂Measure.count.restrict F ∧
    m' ≤ accCls (Measure.count.withDensity fun z ↦ ENNReal.ofReal (q_p z)) f (Prod.fst ∘ h) := by
  intro orb q_Fp q_p m'
  have hdec := isOrbitDecomposition_fintype_stabilizer hF
  have hqFp_ge := fiberMass_ge_orbitDensity_min_fintype hq_nn hh_inv hq_star hp_pos
  have hqp_nn : ∀ z, 0 ≤ q_p z := fun z ↦
    Set.indicator_nonneg (fun _ _ ↦ div_nonneg (hq_nn z) hp_pos.le) p
  have hqp_le : ∀ z, q_p z ≤ q_star⁻¹ * q z := fun z ↦ by
    dsimp only [q_p]; by_cases hz : p ∈ ({(h z).2} : Set ℝ)
    · rw [Set.indicator_of_mem hz, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ hp_pos hq_star_pos).2 hqFp_ge) (hq_nn z)
    · rw [Set.indicator_of_notMem hz]; exact mul_nonneg (inv_nonneg.2 hq_star_pos.le) (hq_nn z)
  have hpt_dissent : ∀ x, minorityOrbitDissent orb q_p f x ≤
      q_star⁻¹ * minorityOrbitDissent orb q f x := fun x ↦ by
    rw [minorityOrbitDissent_def]; refine Finset.sup'_le Finset.univ_nonempty _ fun y _ ↦ ?_
    have : IsFiniteMeasure (orb x) := ⟨by
      rw [show orb x = Measure.count.restrict (MulAction.orbit G x) from
        orbitMeasure_stabilizerInvWeight_eq x, Measure.restrict_apply_univ,
        Measure.count_apply_finite _ (Set.toFinite _)]; exact ENNReal.natCast_lt_top _⟩
    calc ∫ z, q_p z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z ∂orb x
        ≤ ∫ z, (q_star⁻¹ * q z) * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z ∂orb x :=
          integral_mono Integrable.of_finite Integrable.of_finite fun z ↦
            mul_le_mul_of_nonneg_right (hqp_le z) (Set.indicator_nonneg (fun _ _ ↦ by norm_num) z)
      _ = q_star⁻¹ * ∫ z, q z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z ∂orb x := by
          simp_rw [mul_assoc]; exact integral_const_mul _ _
      _ ≤ q_star⁻¹ * minorityOrbitDissent orb q f x := mul_le_mul_of_nonneg_left
          (le_minorityOrbitDissent orb q f x y) (inv_nonneg.2 hq_star_pos.le)
  have : IsFiniteMeasure (Measure.count.restrict F) := ⟨by
    rw [Measure.restrict_apply_univ, Measure.count_apply_finite _ (Set.toFinite _)]
    exact ENNReal.natCast_lt_top _⟩
  have hdissent_sum : ∫ x in F, minorityOrbitDissent orb q_p f x ∂Measure.count.restrict F ≤
      q_star⁻¹ * ∫ x in F, minorityOrbitDissent orb q f x ∂Measure.count.restrict F :=
    (integral_mono Integrable.of_finite Integrable.of_finite hpt_dissent).trans_eq
      (integral_const_mul _ _)
  have hμp_prob : IsProbabilityMeasure
      (Measure.count.withDensity fun z ↦ ENNReal.ofReal (q_p z)) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hqp_nn z), show ∑ z : X, q_p z = 1
      by rw [show (∑ z : X, q_p z) =
            (∑ z : X, ({(h z).2} : Set ℝ).indicator (fun _ ↦ q z) p) / q_Fp by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun z _ ↦ ?_; dsimp only [q_p]
          by_cases hz : p ∈ ({(h z).2} : Set ℝ) <;> simp [hz], div_self hp_pos.ne'],
      ENNReal.ofReal_one]⟩
  have herr_le := errCls_withDensity_le_integral_minorityOrbitDissent (hdec := hdec)
    (f := f) (hY := Prod.fst ∘ h) Measurable.of_discrete hqp_nn Integrable.of_finite
    Measurable.of_discrete Measurable.of_discrete (hh_inv.comp Prod.fst)
  have hsum_acc := accCls_add_errCls (Measure.count.withDensity fun z ↦ ENNReal.ofReal (q_p z))
    (f := f) (h := Prod.fst ∘ h) MeasurableSet.of_discrete
  exact ⟨hdissent_sum, by linarith⟩

/-- **Discrete Fiber-Independent ECE Lower Bound**: On a finite discrete `G`-space `X` with
probability mass function `q`, `G`-invariant model `h : X → Y × ℝ`, canonical transversal `F`, and
minimum in-support orbit mass `q_star > 0`, the conditional fiber distributions `κ` disintegrate
`μX`, satisfy `q_star ≤ q_Fp p` and `m' ≤ fiberAcc κ f (Prod.fst ∘ h) p` on positive-mass fibers,
and yield `∫ p in Set.Icc 0 m', (m' - p) ∂μP ≤ ece μP κ f h`. -/
theorem ece_ge_setIntegral_sub_of_fintype_orbitDensity_min
    {G X Y : Type*} [Group G] [Finite G] [Fintype X] [MeasurableSpace G]
    [MeasurableSingletonClass G] [MeasurableSpace X] [MeasurableSingletonClass X] [MulAction G X]
    [Fintype Y] [Nonempty Y] [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y]
    [BorelSpace Y] {q : X → ℝ} (hq_nn : ∀ x, 0 ≤ q x) (hq_sum : ∑ x : X, q x = 1)
    {f : X → Y} {h : X → Y × ℝ} (hh_inv : IsInvariant G h) {q_star : ℝ}
    (hq_star_pos : 0 < q_star) (hq_star : ∀ x, q x ≠ 0 →
      q_star ≤ orbitDensity (orbitMeasure Measure.count (stabilizerInvWeight G)) q x) :
    let F : Set X := Set.range (Quotient.out : MulAction.orbitRel.Quotient G X → X)
    let orb := orbitMeasure Measure.count (stabilizerInvWeight G)
    let q_Fp : ℝ → ℝ := fun p ↦ ∑ x : X, ({(h x).2} : Set ℝ).indicator (fun _ ↦ q x) p
    let q_p : ℝ → X → ℝ := fun p z ↦ ({(h z).2} : Set ℝ).indicator (fun _ ↦ q z / q_Fp p) p
    let μX : Measure X := Measure.count.withDensity fun x ↦ ENNReal.ofReal (q x)
    let μP : Measure ℝ := μX.map (Prod.snd ∘ h)
    let κ : ℝ → Measure X := fun p ↦ Measure.count.withDensity fun z ↦ ENNReal.ofReal (q_p p z)
    let m' : ℝ :=
      1 - q_star⁻¹ * ∫ x in F, minorityOrbitDissent orb q f x ∂Measure.count.restrict F
    IsOrbitDecomposition G F Measure.count (Measure.count.restrict F)
      Measure.count (stabilizerInvWeight G) ∧
    (∀ p, 0 < q_Fp p → q_star ≤ q_Fp p ∧ m' ≤ fiberAcc κ f (Prod.fst ∘ h) p) ∧ μP.bind κ = μX ∧
    ∫ p in Set.Icc 0 m', (m' - p) ∂μP ≤ ece μP κ f h := by
  intro F orb q_Fp q_p μX μP κ m'
  have hF := existsUnique_mem_range_quotient_out G X
  have hdec := isOrbitDecomposition_fintype_stabilizer hF
  have hμX_prob : IsProbabilityMeasure μX := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hq_nn x), hq_sum,
      ENNReal.ofReal_one]⟩
  have hμP_prob : IsProbabilityMeasure μP :=
    (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).2 hμX_prob
  have hfib_props : ∀ p, 0 < q_Fp p → q_star ≤ q_Fp p ∧ m' ≤ fiberAcc κ f (Prod.fst ∘ h) p :=
    fun p hp_pos ↦ ⟨fiberMass_ge_orbitDensity_min_fintype hq_nn hh_inv hq_star hp_pos, by
      rw [fiberAcc_def]; exact (accCls_fiber_ge_one_sub_inv_orbitDensity_min_fintype
        hF hq_nn hh_inv hq_star_pos hq_star hp_pos).2⟩
  have hqFp_meas : Measurable q_Fp := Finset.measurable_sum Finset.univ fun x _ ↦
    measurable_const.indicator (measurableSet_singleton (h x).2)
  have hqp_meas : ∀ z : X, Measurable fun p : ℝ ↦ q_p p z := fun z ↦
    (measurable_const.div hqFp_meas).indicator (measurableSet_singleton (h z).2)
  have hκ_meas : Measurable κ := by
    refine Measure.measurable_of_measurable_coe _ fun B _ ↦ ?_
    rw [show (fun p : ℝ ↦ κ p B) = fun p : ℝ ↦
        ∑ z : X, B.indicator (fun w ↦ ENNReal.ofReal (q_p p w)) z from funext fun p ↦ by
      rw [withDensity_apply _ MeasurableSet.of_discrete,
        ← lintegral_indicator MeasurableSet.of_discrete, lintegral_count, tsum_fintype]]
    exact Finset.measurable_sum Finset.univ fun z _ ↦ by
      by_cases hz : z ∈ B <;> simp [hz, (hqp_meas z).ennreal_ofReal, measurable_const]
  have hqx_le_qFp : ∀ x : X, q x ≤ q_Fp (h x).2 := fun x ↦ by
    simpa [q_Fp] using Finset.single_le_sum (f := fun y : X ↦ ({(h y).2} : Set ℝ).indicator
      (fun _ ↦ q y) (h x).2) (fun y _ ↦ Set.indicator_nonneg (fun _ _ ↦ hq_nn y) (h x).2)
      (Finset.mem_univ x)
  have hae_pos : ∀ᵐ p ∂μP, 0 < q_Fp p := by
    have hnot_meas : MeasurableSet {a : ℝ | ¬ 0 < q_Fp a} :=
      (measurableSet_Ioi.preimage hqFp_meas).compl
    rw [ae_iff, show μP = μX.map (Prod.snd ∘ h) from rfl,
      Measure.map_apply Measurable.of_discrete hnot_meas,
      withDensity_apply _ MeasurableSet.of_discrete,
      ← lintegral_indicator MeasurableSet.of_discrete, lintegral_count, tsum_fintype]
    exact Finset.sum_eq_zero fun x _ ↦ by
      by_cases hx : x ∈ (Prod.snd ∘ h) ⁻¹' {p : ℝ | ¬ 0 < q_Fp p}
      · rw [indicator_of_mem hx, le_antisymm ((hqx_le_qFp x).trans (not_lt.1 hx)) (hq_nn x),
          ENNReal.ofReal_zero]
      · rw [indicator_of_notMem hx]
  have hbind : μP.bind κ = μX := by
    ext B _
    have hmap_l : ∫⁻ p : ℝ, κ p B ∂μP = ∫⁻ x : X, κ (h x).2 B ∂μX := lintegral_map
      ((Measure.measurable_coe MeasurableSet.of_discrete).comp hκ_meas) Measurable.of_discrete
    have hlint_μX : ∫⁻ x : X, κ (h x).2 B ∂μX = ∑ x : X, κ (h x).2 B * ENNReal.ofReal (q x) := by
      dsimp only [μX]; rw [lintegral_withDensity_eq_lintegral_mul (g := fun x ↦ κ (h x).2 B) _
        Measurable.of_discrete ((Measure.measurable_coe MeasurableSet.of_discrete).comp
          (hκ_meas.comp Measurable.of_discrete)), lintegral_count, tsum_fintype]
      exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    rw [Measure.bind_apply MeasurableSet.of_discrete hκ_meas.aemeasurable, hmap_l, hlint_μX,
      withDensity_apply _ MeasurableSet.of_discrete,
      ← lintegral_indicator MeasurableSet.of_discrete, lintegral_count, tsum_fintype,
      show (∑ x : X, κ (h x).2 B * ENNReal.ofReal (q x)) = ∑ z : X, B.indicator
          (fun w ↦ ∑ x : X, ENNReal.ofReal (q_p (h x).2 w) * ENNReal.ofReal (q x)) z by
        have hlhs : ∀ x : X, κ (h x).2 B * ENNReal.ofReal (q x) = ∑ z : X, B.indicator
            (fun w ↦ ENNReal.ofReal (q_p (h x).2 w) * ENNReal.ofReal (q x)) z := fun x ↦ by
          rw [withDensity_apply _ MeasurableSet.of_discrete,
            ← lintegral_indicator MeasurableSet.of_discrete, lintegral_count, tsum_fintype,
            Finset.sum_mul]
          exact Finset.sum_congr rfl fun z _ ↦ by by_cases hz : z ∈ B <;> simp [hz]
        simp_rw [hlhs]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ ↦ by by_cases hz : z ∈ B <;> simp [hz]]
    refine Finset.sum_congr rfl fun z _ ↦ ?_; by_cases hzB : z ∈ B
    · rw [indicator_of_mem hzB, indicator_of_mem hzB]; by_cases hqz0 : q z = 0
      · simp [q_p, hqz0]
      · have hqFp_z_pos : 0 < q_Fp (h z).2 :=
          (lt_of_le_of_ne (hq_nn z) (Ne.symm hqz0)).trans_le (hqx_le_qFp z)
        have hterm : ∀ x : X, ENNReal.ofReal (q_p (h x).2 z) * ENNReal.ofReal (q x) =
            ENNReal.ofReal (q z / q_Fp (h z).2 *
              ({(h x).2} : Set ℝ).indicator (fun _ ↦ q x) (h z).2) := fun x ↦ by
          by_cases hxz : (h x).2 = (h z).2
          · rw [show q_p (h x).2 z = q z / q_Fp (h z).2 by simp [q_p, hxz],
              Set.indicator_of_mem hxz.symm,
              ← ENNReal.ofReal_mul (div_nonneg (hq_nn z) hqFp_z_pos.le)]
          · dsimp only [q_p]; rw [Set.indicator_of_notMem hxz,
              Set.indicator_of_notMem (Ne.symm hxz)]; simp
        simp_rw [hterm]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ mul_nonneg (div_nonneg (hq_nn z)
            hqFp_z_pos.le) (Set.indicator_nonneg (fun _ _ ↦ hq_nn x) _)),
          ← Finset.mul_sum, div_mul_cancel₀ (q z) hqFp_z_pos.ne']
    · simp [hzB]
  have hacc_meas : Measurable (fiberAcc κ f (Prod.fst ∘ h)) := by
    rw [show fiberAcc κ f (Prod.fst ∘ h) = fun p : ℝ ↦
        ∑ z : X, {w : X | f w = (h w).1}.indicator (fun w ↦ max (q_p p w) 0) z from
      funext fun p ↦ by
        have hqp_p_nn : ∀ z : X, 0 ≤ q_p p z := fun z ↦ Set.indicator_nonneg (fun _ _ ↦
          div_nonneg (hq_nn z) (Finset.sum_nonneg fun y _ ↦
            Set.indicator_nonneg (fun _ _ ↦ hq_nn y) p)) p
        rw [fiberAcc_apply, integral_withDensity_eq_integral_toReal_smul Measurable.of_discrete
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
          integral_fintype Integrable.of_finite]
        exact Finset.sum_congr rfl fun z _ ↦ by
          simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one,
            ENNReal.toReal_ofReal (hqp_p_nn z), smul_eq_mul, one_mul]
          by_cases hfz : f z = (h z).1 <;> simp [hfz, max_eq_left (hqp_p_nn z)]]
    exact Finset.measurable_sum Finset.univ fun z _ ↦ by
      by_cases hfz : f z = (h z).1 <;>
        simp [hfz, (hqp_meas z).max measurable_const, measurable_const]
  have hint_ece : Integrable (fun p ↦ |fiberAcc κ f (Prod.fst ∘ h) p - p|) μP :=
    (integrable_map_measure (g := fun p : ℝ ↦ |fiberAcc κ f (Prod.fst ∘ h) p - p|)
      (hacc_meas.sub measurable_id).norm.aestronglyMeasurable
      Measurable.of_discrete.aemeasurable).2 Integrable.of_finite
  refine ⟨hdec, hfib_props, hbind, ?_⟩; rw [ece_def]
  refine (integral_mono_ae (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc
    hint_ece.integrableOn ?_).trans
    (setIntegral_le_integral hint_ece (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _))
  filter_upwards [ae_restrict_mem isClosed_Icc.measurableSet,
    ae_restrict_of_ae (hae_pos.mono fun p hp ↦ (hfib_props p hp).2)] with p _ hpm'
  exact (sub_le_sub_right hpm' p).trans (le_abs_self _)

end DiscreteOrbitLowerBounds

/-! ### Repaired continuous coarea and Lipschitz ECE lower bounds -/

section ContinuousCoareaLipschitzLowerBounds

/-- **Fiber Orbit-Decomposition Minority-Dissent Accuracy Bound**: If a confidence fiber carries
`IsOrbitDecomposition G Fp μFp νp μG αp` with positive mass `0 < q_fib_min ≤ ∫ q ∂μFp`,
normalized density `q / ∫ q ∂μFp`, `G`-invariant `hY`, and minority dissent `≤ K_tot`, then
`κ p` is a probability measure and `1 - K_tot / q_fib_min ≤ fiberAcc κ f hY p`. -/
theorem fiberAcc_ge_one_sub_div_of_fiber_orbitDecomposition
    {G X Y : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X] [Fintype Y]
    [Nonempty Y] [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {Fp : Set X} {μFp νp : Measure X} {μG : Measure G} [SFinite μG] {αp : X → G → ℝ}
    (hdec : IsOrbitDecomposition G Fp μFp νp μG αp) {q : X → ℝ} (hq_meas : Measurable q)
    (hq_nn : ∀ x, 0 ≤ q x) (hq_int : Integrable q μFp) {q_fib_min K_tot : ℝ}
    (hq_min_pos : 0 < q_fib_min) (hq_min_le : q_fib_min ≤ ∫ x, q x ∂μFp) {κ : ℝ → Measure X}
    {p : ℝ} (hκp : κ p = μFp.withDensity fun x ↦ ENNReal.ofReal (q x / ∫ z, q z ∂μFp))
    {f hY : X → Y} (hf_meas : Measurable f) (hhY_meas : Measurable hY)
    (hhY_inv : IsInvariant G hY)
    (hdissent_le : ∫ x in Fp, minorityOrbitDissent (orbitMeasure μG αp) q f x ∂νp ≤ K_tot) :
    IsProbabilityMeasure (κ p) ∧ 1 - K_tot / q_fib_min ≤ fiberAcc κ f hY p := by
  set q_Fp : ℝ := ∫ z, q z ∂μFp
  have hqFp_pos : 0 < q_Fp := hq_min_pos.trans_le hq_min_le
  let q_p : X → ℝ := fun x ↦ q x / q_Fp
  have hqp_nn : ∀ x, 0 ≤ q_p x := fun x ↦ div_nonneg (hq_nn x) hqFp_pos.le
  have hprob : IsProbabilityMeasure (κ p) := by
    rw [hκp]; refine ⟨?_⟩; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hq_int.div_const q_Fp)
        (Filter.Eventually.of_forall hqp_nn),
      show ∫ x, q_p x ∂μFp = 1 by rw [integral_div, div_self hqFp_pos.ne'], ENNReal.ofReal_one]
  have hscale : ∀ x, minorityOrbitDissent (orbitMeasure μG αp) q_p f x =
      q_Fp⁻¹ * minorityOrbitDissent (orbitMeasure μG αp) q f x := fun x ↦ by
    have hsm : ∀ (c : ℝ) (hc : 0 ≤ c) (u v : X → ℝ), (∀ z, u z = c * v z) →
        minorityOrbitDissent (orbitMeasure μG αp) u f x ≤
          c * minorityOrbitDissent (orbitMeasure μG αp) v f x := fun c hc u v huv ↦ by
      rw [minorityOrbitDissent_def]; refine Finset.sup'_le Finset.univ_nonempty _ fun y _ ↦ ?_
      rw [show (fun z ↦ u z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z) =
          fun z ↦ c * (v z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z) from
          funext fun z ↦ by rw [huv z, mul_assoc], integral_const_mul]
      exact mul_le_mul_of_nonneg_left (le_minorityOrbitDissent _ v f x y) hc
    exact le_antisymm
      (hsm q_Fp⁻¹ (inv_nonneg.2 hqFp_pos.le) q_p q fun z ↦ by dsimp only [q_p]; ring)
      ((mul_le_mul_of_nonneg_left (hsm q_Fp hqFp_pos.le q q_p fun z ↦ by
          dsimp only [q_p]; rw [mul_div_cancel₀ _ hqFp_pos.ne'])
        (inv_nonneg.2 hqFp_pos.le)).trans_eq (inv_mul_cancel_left₀ hqFp_pos.ne' _))
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hK_nn : 0 ≤ K_tot := (integral_nonneg fun x ↦ (integral_nonneg fun z ↦ mul_nonneg
    (hq_nn z) (Set.indicator_nonneg (fun _ _ ↦ by norm_num) z)).trans
    (le_minorityOrbitDissent _ q f x y₀)).trans hdissent_le
  have herr_le : errCls (κ p) f hY ≤ K_tot / q_fib_min := by
    rw [hκp]
    calc errCls (μFp.withDensity fun x ↦ ENNReal.ofReal (q_p x)) f hY
        ≤ ∫ x in Fp, minorityOrbitDissent (orbitMeasure μG αp) q_p f x ∂νp :=
          errCls_withDensity_le_integral_minorityOrbitDissent (hdec := hdec)
            (hq_meas.div_const q_Fp) hqp_nn (hq_int.div_const q_Fp) hf_meas hhY_meas hhY_inv
      _ = q_Fp⁻¹ * ∫ x in Fp, minorityOrbitDissent (orbitMeasure μG αp) q f x ∂νp := by
          simp_rw [hscale]; exact integral_const_mul _ _
      _ ≤ q_Fp⁻¹ * K_tot := mul_le_mul_of_nonneg_left hdissent_le (inv_nonneg.2 hqFp_pos.le)
      _ ≤ q_fib_min⁻¹ * K_tot :=
          mul_le_mul_of_nonneg_right ((inv_le_inv₀ hqFp_pos hq_min_pos).2 hq_min_le) hK_nn
      _ = K_tot / q_fib_min := by rw [div_eq_inv_mul]
  have hsum := @accCls_add_errCls X Y _ (κ p) hprob f hY
    ((isClosed_eq continuous_fst continuous_snd).measurableSet.preimage (hf_meas.prodMk hhY_meas))
  rw [fiberAcc_def]; exact ⟨hprob, by linarith⟩

/-- **Continuous Coarea ECE Lower Bound**: For differentiable `hP : ℝ^d → ℝ` with nowhere-zero
derivative, probability density `q` (`∫ q = 1`), `μP = (volume.withDensity q).map hP` supported on
`Icc 0 1`, a.e. probability kernel `κ`, and `m' ≤ fiberAcc κ f (Prod.fst ∘ h) p` `μP`-a.e.,
`∫ p in Set.Icc 0 m', coareaFiberDensity d q hP p * (m' - p) ∂volume ≤ ece μP κ f h`. -/
theorem ece_ge_setIntegral_coareaFiberDensity_mul_sub {d : ℕ} {Y : Type*}
    {q hP : EuclideanSpace ℝ (Fin d) → ℝ} (hq_meas : Measurable q) (hq_nn : ∀ x, 0 ≤ q x)
    (hq_one : ∫ x, q x ∂volume = 1) (hhP : Differentiable ℝ hP) (hgrad : ∀ x, fderiv ℝ hP x ≠ 0)
    {μP : Measure ℝ} (hμP : μP = (volume.withDensity fun x ↦ ENNReal.ofReal (q x)).map hP)
    (hsupp : μP (Set.Icc (0 : ℝ) 1)ᶜ = 0) {κ : ℝ → Measure (EuclideanSpace ℝ (Fin d))}
    (hprob_κ : ∀ᵐ p ∂μP, IsProbabilityMeasure (κ p)) {f : EuclideanSpace ℝ (Fin d) → Y}
    {h : EuclideanSpace ℝ (Fin d) → Y × ℝ} (hacc_meas : Measurable (fiberAcc κ f (Prod.fst ∘ h)))
    {m' : ℝ} (hm' : ∀ᵐ p ∂μP, m' ≤ fiberAcc κ f (Prod.fst ∘ h) p) :
    ∫ p in Set.Icc 0 m', coareaFiberDensity d q hP p * (m' - p) ∂volume ≤ ece μP κ f h := by
  have hq_int : Integrable q volume := by
    by_contra hni; rw [integral_undef hni] at hq_one; norm_num at hq_one
  have hμP_prob : IsProbabilityMeasure μP := by
    have : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) :=
      ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hq_int (Filter.Eventually.of_forall hq_nn),
        hq_one, ENNReal.ofReal_one]⟩
    rw [hμP]; exact (Measure.isProbabilityMeasure_map_iff hhP.continuous.measurable.aemeasurable).2
      this
  have hint_ece : Integrable (fun p ↦ |fiberAcc κ f (Prod.fst ∘ h) p - p|) μP := by
    refine (integrable_const (2 : ℝ)).mono'
      (hacc_meas.sub measurable_id).norm.aestronglyMeasurable ?_
    filter_upwards [mem_ae_iff.2 hsupp, hprob_κ] with p hpIcc hp_prob
    rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
    have ha_nn : 0 ≤ fiberAcc κ f (Prod.fst ∘ h) p := by
      rw [fiberAcc_def]; exact accCls_nonneg (κ p) f (Prod.fst ∘ h)
    have ha_le : fiberAcc κ f (Prod.fst ∘ h) p ≤ 1 := by
      rw [fiberAcc_def]; exact @accCls_le_one _ _ _ (κ p) hp_prob f (Prod.fst ∘ h)
    exact ⟨by linarith [hpIcc.2], by linarith [hpIcc.1]⟩
  rw [setIntegral_coareaFiberDensity_mul_eq_aux hq_meas hq_nn hq_int hhP hgrad m', ← hμP, ece_def]
  refine (integral_mono_ae (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc
    hint_ece.integrableOn ?_).trans
    (setIntegral_le_integral hint_ece (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _))
  filter_upwards [ae_restrict_mem isClosed_Icc.measurableSet, ae_restrict_of_ae hm'] with p _ hm
  exact (sub_le_sub_right hm p).trans (le_abs_self _)

/-- **Continuous Coarea ECE Lower Bound under Fiber Orbit Decompositions**: Combining
`fiberAcc_ge_one_sub_div_of_fiber_orbitDecomposition` across `μP`-a.e. fibers with
`ece_ge_setIntegral_coareaFiberDensity_mul_sub` yields the explicit minority-dissent coarea ECE
lower bound with `m' = 1 - K_tot / q_fib_min`. -/
theorem ece_ge_setIntegral_coareaFiberDensity_of_fiber_orbitDecomposition
    {G : Type*} {d : ℕ} {Y : Type*} [Group G] [MeasurableSpace G]
    [MulAction G (EuclideanSpace ℝ (Fin d))] [Fintype Y] [Nonempty Y] [TopologicalSpace Y]
    [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {q hP : EuclideanSpace ℝ (Fin d) → ℝ} (hq_meas : Measurable q) (hq_nn : ∀ x, 0 ≤ q x)
    (hq_one : ∫ x, q x ∂volume = 1) (hhP : Differentiable ℝ hP) (hgrad : ∀ x, fderiv ℝ hP x ≠ 0)
    {μP : Measure ℝ} (hμP : μP = (volume.withDensity fun x ↦ ENNReal.ofReal (q x)).map hP)
    (hsupp : μP (Set.Icc (0 : ℝ) 1)ᶜ = 0) {μG : Measure G} [SFinite μG]
    {Fp : ℝ → Set (EuclideanSpace ℝ (Fin d))} {μFp νp : ℝ → Measure (EuclideanSpace ℝ (Fin d))}
    {αp : ℝ → EuclideanSpace ℝ (Fin d) → G → ℝ} {κ : ℝ → Measure (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → Y} {h : EuclideanSpace ℝ (Fin d) → Y × ℝ}
    (hf_meas : Measurable f) (hhY_meas : Measurable (Prod.fst ∘ h))
    (hhY_inv : IsInvariant G (Prod.fst ∘ h))
    (hacc_meas : Measurable (fiberAcc κ f (Prod.fst ∘ h))) {q_fib_min K_tot : ℝ}
    (hq_min_pos : 0 < q_fib_min) (hfib : ∀ᵐ p ∂μP,
      IsOrbitDecomposition G (Fp p) (μFp p) (νp p) μG (αp p) ∧ Integrable q (μFp p) ∧
      q_fib_min ≤ ∫ x, q x ∂μFp p ∧
      κ p = (μFp p).withDensity (fun x ↦ ENNReal.ofReal (q x / ∫ z, q z ∂μFp p)) ∧
      ∫ x in Fp p, minorityOrbitDissent (orbitMeasure μG (αp p)) q f x ∂νp p ≤ K_tot) :
    let m' := 1 - K_tot / q_fib_min
    ∫ p in Set.Icc 0 m', coareaFiberDensity d q hP p * (m' - p) ∂volume ≤ ece μP κ f h := by
  intro m'
  have hae_both : ∀ᵐ p ∂μP, IsProbabilityMeasure (κ p) ∧ m' ≤ fiberAcc κ f (Prod.fst ∘ h) p := by
    filter_upwards [hfib] with p ⟨hdec, hq_int_p, hq_lo_p, hκp, hdiss_p⟩
    exact @fiberAcc_ge_one_sub_div_of_fiber_orbitDecomposition G (EuclideanSpace ℝ (Fin d)) Y
      _ _ _ _ _ _ _ _ _ _ (Fp p) (μFp p) (νp p) μG _ (αp p) hdec q hq_meas hq_nn hq_int_p
      q_fib_min K_tot hq_min_pos hq_lo_p κ p hκp f (Prod.fst ∘ h) hf_meas hhY_meas hhY_inv hdiss_p
  exact ece_ge_setIntegral_coareaFiberDensity_mul_sub hq_meas hq_nn hq_one hhP hgrad hμP hsupp
    (hae_both.mono fun _ hp ↦ hp.1) hacc_meas (hae_both.mono fun _ hp ↦ hp.2)

/-- **Continuous Lipschitz ECE Lower Bounds**: If `hP` is `K`-Lipschitz (`0 < (K : ℝ)`) and the
`(d - 1)`-Euclidean Hausdorff fiber mass of `q` on `hP ⁻¹' {p}` is bounded below by `q_fib_lo`
for `volume`-a.e. `p ∈ Set.Icc 0 m'`, then
`∫ p in Set.Icc 0 m', (q_fib_lo / (K : ℝ)) * (m' - p) ∂volume ≤ ece μP κ f h`, and when
`0 ≤ m'`, `(q_fib_lo / (K : ℝ)) * (m' ^ 2 / 2) ≤ ece μP κ f h`. -/
theorem ece_ge_lipschitz_fiberMass_bounds {d : ℕ} {Y : Type*}
    {q hP : EuclideanSpace ℝ (Fin d) → ℝ} (hq_meas : Measurable q) (hq_nn : ∀ x, 0 ≤ q x)
    (hq_one : ∫ x, q x ∂volume = 1) (hhP : Differentiable ℝ hP) (hgrad : ∀ x, fderiv ℝ hP x ≠ 0)
    {K : ℝ≥0} (hK : 0 < (K : ℝ)) (hlip : LipschitzWith K hP) {μP : Measure ℝ}
    (hμP : μP = (volume.withDensity fun x ↦ ENNReal.ofReal (q x)).map hP)
    (hsupp : μP (Set.Icc (0 : ℝ) 1)ᶜ = 0) {κ : ℝ → Measure (EuclideanSpace ℝ (Fin d))}
    (hprob_κ : ∀ᵐ p ∂μP, IsProbabilityMeasure (κ p)) {f : EuclideanSpace ℝ (Fin d) → Y}
    {h : EuclideanSpace ℝ (Fin d) → Y × ℝ} (hacc_meas : Measurable (fiberAcc κ f (Prod.fst ∘ h)))
    {m' q_fib_lo : ℝ} (hm' : ∀ᵐ p ∂μP, m' ≤ fiberAcc κ f (Prod.fst ∘ h) p)
    (hq_lo : ∀ᵐ p ∂volume, p ∈ Set.Icc 0 m' →
      q_fib_lo ≤ ∫ x in hP ⁻¹' {p}, q x ∂Measure.euclideanHausdorffMeasure (d - 1)) :
    ∫ p in Set.Icc 0 m', (q_fib_lo / (K : ℝ)) * (m' - p) ∂volume ≤ ece μP κ f h ∧
    (0 ≤ m' → (q_fib_lo / (K : ℝ)) * (m' ^ 2 / 2) ≤ ece μP κ f h) := by
  have hq_int : Integrable q volume := by
    by_contra hni; rw [integral_undef hni] at hq_one; norm_num at hq_one
  have hcf_ge := ae_coareaFiberDensity_ge_of_fderiv_le hq_meas hq_nn hq_int hhP hgrad hK
    (norm_fderiv_le_of_lipschitzWith hlip) hq_lo
  have hcf_int := integrable_coareaFiberDensity hq_meas hq_nn hq_int hhP hgrad
  have hi_rhs : IntegrableOn (fun p : ℝ ↦ coareaFiberDensity d q hP p * (m' - p))
      (Set.Icc 0 m') volume := by
    refine (hcf_int.integrableOn.mul_const (|m'| + 1)).mono'
      (hcf_int.integrableOn.aestronglyMeasurable.mul
        (continuous_const.sub continuous_id).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem isClosed_Icc.measurableSet] with p hp
    rw [Real.norm_of_nonneg (mul_nonneg (coareaFiberDensity_nonneg hq_nn hP p)
      (sub_nonneg.2 hp.2))]
    exact mul_le_mul_of_nonneg_left (by linarith [hp.1, le_abs_self m'])
      (coareaFiberDensity_nonneg hq_nn hP p)
  have hpart1 : ∫ p in Set.Icc 0 m', (q_fib_lo / (K : ℝ)) * (m' - p) ∂volume ≤ ece μP κ f h := by
    refine (integral_mono_ae ((continuous_const.mul
      (continuous_const.sub continuous_id)).continuousOn.integrableOn_Icc) hi_rhs ?_).trans
      (ece_ge_setIntegral_coareaFiberDensity_mul_sub
        hq_meas hq_nn hq_one hhP hgrad hμP hsupp hprob_κ hacc_meas hm')
    filter_upwards [ae_restrict_mem isClosed_Icc.measurableSet,
      (ae_restrict_iff' isClosed_Icc.measurableSet).2 hcf_ge] with p hp hge
    exact mul_le_mul_of_nonneg_right hge (sub_nonneg.2 hp.2)
  refine ⟨hpart1, fun hm'_nn ↦ ?_⟩
  rw [show (q_fib_lo / (K : ℝ)) * (m' ^ 2 / 2) =
      ∫ p in Set.Icc 0 m', (q_fib_lo / (K : ℝ)) * (m' - p) ∂volume by
    rw [integral_const_mul,
      show (fun p : ℝ ↦ m' - p) = fun p : ℝ ↦ m' + (-1 : ℝ) * p by ext p; ring,
      setIntegral_Icc_linear_aux hm'_nn]; ring]
  exact hpart1

end ContinuousCoareaLipschitzLowerBounds

/-! ### Two-dimensional orthogonal reflection counterexample -/

section Counterexample2D

/-- Horizontal reflection matrix `diag(-1, 1)` on `ℝ²`. -/
def horizReflectMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 0], ![0, 1]]

/-- Definitional unfolding of `horizReflectMatrix`. -/
theorem horizReflectMatrix_def : horizReflectMatrix = Matrix.of ![![-1, 0], ![0, 1]] := by rfl

@[simp] theorem horizReflectMatrix_apply (i j : Fin 2) :
    horizReflectMatrix i j = ![![(-1 : ℝ), 0], ![0, 1]] i j := by rfl

/-- Horizontal reflection `diag(-1, 1)` as an element of `Matrix.orthogonalGroup (Fin 2) ℝ`. -/
def horizReflectOrthogonal : Matrix.orthogonalGroup (Fin 2) ℝ := ⟨horizReflectMatrix, by
  rw [Matrix.mem_orthogonalGroup_iff]; ext i j
  fin_cases i <;> fin_cases j <;> simp [horizReflectMatrix_apply, Matrix.mul_apply]⟩

/-- Definitional unfolding of `horizReflectOrthogonal`. -/
theorem horizReflectOrthogonal_def : horizReflectOrthogonal.1 = horizReflectMatrix := by rfl

/-- Order-`2` horizontal reflection subgroup `C₂ = ⟨diag(-1, 1)⟩ ≤ O(2)`. -/
def horizReflectGroup : Subgroup (Matrix.orthogonalGroup (Fin 2) ℝ) :=
  Subgroup.zpowers horizReflectOrthogonal

/-- Definitional unfolding of `horizReflectGroup`. -/
theorem horizReflectGroup_def :
    horizReflectGroup = Subgroup.zpowers horizReflectOrthogonal := by rfl

private theorem horizReflect_isOrbitDecomposition_aux :
    let F : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0}
    let σ : ↥horizReflectGroup := ⟨horizReflectOrthogonal, Subgroup.mem_zpowers _⟩
    IsOrbitDecomposition ↥horizReflectGroup F volume (volume.restrict F)
      Measure.count (fun _ _ ↦ 1) ∧
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) {x | x 0 = 0} = 0 ∧
    (∀ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)), Measurable φ →
      ∫ z, φ z ∂orbitMeasure (G := ↥horizReflectGroup) Measure.count (fun _ _ ↦ 1) x =
        φ x + φ (σ • x)) ∧ (∀ g : ↥horizReflectGroup, g = 1 ∨ g = σ) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), (σ • x) 0 = -x 0 ∧ (σ • x) 1 = x 1) := by
  intro F σ; classical
  have hsq : horizReflectOrthogonal * horizReflectOrthogonal = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [horizReflectOrthogonal, horizReflectMatrix_apply, Matrix.mul_apply]
  have hpair : ∀ g : ↥horizReflectGroup, g = 1 ∨ g = σ := by
    rintro ⟨g, hg⟩; obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
    have h2 : horizReflectOrthogonal ^ (2 : ℤ) = 1 := by rw [zpow_two, hsq]
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left; apply Subtype.ext; change horizReflectOrthogonal ^ (m + m) = 1
      rw [show m + m = 2 * m by ring, zpow_mul, h2, one_zpow]
    · right; apply Subtype.ext
      change horizReflectOrthogonal ^ (2 * m + 1) = horizReflectOrthogonal
      rw [zpow_add, zpow_one, zpow_mul, h2, one_zpow, one_mul]
  have hσ_app : ∀ x : EuclideanSpace ℝ (Fin 2), (σ • x) 0 = -x 0 ∧ (σ • x) 1 = x 1 := fun x ↦
    ⟨by change (horizReflectMatrix.mulVec x.ofLp) 0 = -x 0
        simp [horizReflectMatrix_apply, Matrix.mulVec, dotProduct],
     by change (horizReflectMatrix.mulVec x.ofLp) 1 = x 1
        simp [horizReflectMatrix_apply, Matrix.mulVec, dotProduct]⟩
  let e2 : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hσ_ne : σ ≠ 1 := fun h ↦ by
    have h00 := congrArg (fun g : ↥horizReflectGroup ↦ ((g : Matrix.orthogonalGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
    have hv : ((σ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = -1 := by
      change horizReflectOrthogonal.1 0 0 = -1; simp [horizReflectOrthogonal_def]
    have h1v : (((1 : ↥horizReflectGroup) : Matrix.orthogonalGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := by simp
    linarith
  let eG : Bool ≃ ↥horizReflectGroup :=
    { toFun := fun b ↦ if b then σ else 1, invFun := fun g ↦ decide (g = σ)
      left_inv := fun b ↦ by cases b <;> simp [hσ_ne.symm]
      right_inv := fun g ↦ by
        rcases hpair g with rfl | rfl
        · simp [hσ_ne.symm]
        · exact ite_eq_left_iff.2 fun hne ↦ absurd (decide_eq_true rfl) hne }
  let _ : Fintype ↥horizReflectGroup := Fintype.ofEquiv Bool eG
  have : Countable ↥horizReflectGroup := Finite.to_countable
  have : MeasurableSingletonClass ↥horizReflectGroup := ⟨fun _ ↦ isClosed_singleton.measurableSet⟩
  have hmp2 : MeasurePreserving e2 volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hF_meas : MeasurableSet F :=
    measurableSet_Ici.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable
  have hnull_axis : (volume : Measure (EuclideanSpace ℝ (Fin 2))) {x | x 0 = 0} = 0 := by
    rw [show {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} = e2 ⁻¹' ({(0 : ℝ)} ×ˢ univ) by
        ext x; simp [e2], hmp2.measure_preimage
      ((measurableSet_singleton 0).prod MeasurableSet.univ).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hsmul_meas : Measurable
      fun p : ↥horizReflectGroup × EuclideanSpace ℝ (Fin 2) ↦ p.1 • p.2 := by
    rw [show (fun p : ↥horizReflectGroup × EuclideanSpace ℝ (Fin 2) ↦ p.1 • p.2) =
        fun p ↦ if p.1 = 1 then p.2 else e2.symm (-(p.2 0), p.2 1) by
      ext ⟨g, x⟩ i; rcases hpair g with rfl | rfl
      · simp
      · have h0 : (e2.symm (-x 0, x 1)) 0 = -x 0 := by simp [e2]
        have h1 : (e2.symm (-x 0, x 1)) 1 = x 1 := by simp [e2]
        rw [ite_eq_right_iff.2 fun h1 ↦ absurd h1 hσ_ne]
        fin_cases i <;> [exact (hσ_app x).1.trans h0.symm; exact (hσ_app x).2.trans h1.symm]]
    exact Measurable.ite ((measurableSet_singleton (1 : ↥horizReflectGroup)).preimage
      measurable_fst) measurable_snd (e2.symm.measurable.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable.comp measurable_snd).neg.prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable.comp measurable_snd)))
  have hsmul_inv : SMulInvariantMeasure ↥horizReflectGroup
      (EuclideanSpace ℝ (Fin 2)) volume := ⟨fun g s hs ↦ by
    rcases hpair g with rfl | rfl
    · simp
    · have hσ_norm : ∀ x : EuclideanSpace ℝ (Fin 2), ‖σ • x‖ = ‖x‖ := fun x ↦
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
            Fin.sum_univ_two, (hσ_app x).1, (hσ_app x).2]; simp [Real.norm_eq_abs]
      let reflLIE : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
        { toLinearEquiv := LinearEquiv.ofInvolutive
            { toFun := fun x ↦ σ • x, map_add' := fun x y ↦ smul_add σ x y
              map_smul' := fun r x ↦ smul_comm σ r x }
            fun x ↦ by change σ • (σ • x) = x; rw [← mul_smul,
              show σ * σ = 1 from Subtype.ext hsq, one_smul]
          norm_map' := hσ_norm }
      exact reflLIE.measurePreserving.measure_preimage hs.nullMeasurableSet⟩
  have hfund : IsFundamentalDomain ↥horizReflectGroup F volume := by
    refine IsFundamentalDomain.mk hF_meas.nullMeasurableSet
      (Filter.Eventually.of_forall fun x ↦ ?_) (fun g₁ g₂ hne ↦ ?_)
    · by_cases hx : 0 ≤ x 0
      · exact ⟨1, by simpa [F] using hx⟩
      · exact ⟨σ, by change 0 ≤ (σ • x) 0; rw [(hσ_app x).1]; linarith⟩
    · refine measure_mono_null (fun x ⟨hx₁, hx₂⟩ ↦ ?_) hnull_axis
      have hinv_ne : g₁⁻¹ ≠ g₂⁻¹ := fun heq ↦ hne (inv_injective heq)
      have hx₁ : g₁⁻¹ • x ∈ F :=
        (open scoped Pointwise in Set.mem_smul_set_iff_inv_smul_mem).1 hx₁
      have hx₂ : g₂⁻¹ • x ∈ F :=
        (open scoped Pointwise in Set.mem_smul_set_iff_inv_smul_mem).1 hx₂
      rcases hpair g₁⁻¹ with h₁ | h₁ <;> rcases hpair g₂⁻¹ with h₂ | h₂
      · exact absurd (h₁.trans h₂.symm) hinv_ne
      · rw [h₁, one_smul] at hx₁; rw [h₂] at hx₂
        have h1 : 0 ≤ x.ofLp 0 := hx₁; have h2 : 0 ≤ (σ • x).ofLp 0 := hx₂
        rw [(hσ_app x).1] at h2; exact le_antisymm (by linarith) h1
      · rw [h₁] at hx₁; rw [h₂, one_smul] at hx₂
        have h1 : 0 ≤ (σ • x).ofLp 0 := hx₁; have h2 : 0 ≤ x.ofLp 0 := hx₂
        rw [(hσ_app x).1] at h1; exact le_antisymm (by linarith) h2
      · exact absurd (h₁.trans h₂.symm) hinv_ne
  have hdec := isOrbitDecomposition_of_isFundamentalDomain hsmul_meas hfund
  refine ⟨hdec, hnull_axis, fun φ x hφ ↦ ?_, hpair, hσ_app⟩
  have huniv_G : (Finset.univ : Finset ↥horizReflectGroup) = {1, σ} := by ext g; simp [hpair g]
  rw [integral_orbitMeasure_real (hdec.measurable_smul_left x) measurable_const
      (fun _ ↦ zero_le_one) hφ.aestronglyMeasurable,
    integral_fintype Integrable.of_finite, huniv_G, Finset.sum_pair hσ_ne.symm]
  simp [Measure.real]

private theorem counterexample_isFiberwiseDisintegration_aux
    (e2 : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ) (hmp2 : MeasurePreserving e2 volume volume)
    (he2_coord : ∀ x : EuclideanSpace ℝ (Fin 2), e2 x = (x 0, x 1))
    (Sx Sp : Set ℝ) (hSx : MeasurableSet Sx) (hSp : MeasurableSet Sp)
    (hSx_l : ∫⁻ t : ℝ, Sx.indicator (fun _ ↦ (20 : ℝ≥0∞)) t ∂volume = 4)
    (hν_prob : IsProbabilityMeasure ((5 : ℝ≥0∞) • volume.restrict Sx))
    [DecidablePred fun x : ℝ ↦ x ∈ Sp] :
    let hP : EuclideanSpace ℝ (Fin 2) → ℝ := EuclideanSpace.proj 1
    let q : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ Sx.indicator (fun _ ↦ (20 : ℝ)) (x 0) * Sp.indicator (fun _ ↦ (1 : ℝ)) (x 1)
    let μX : Measure (EuclideanSpace ℝ (Fin 2)) := volume.withDensity fun x ↦ ENNReal.ofReal (q x)
    let ν_t : Measure ℝ := (5 : ℝ≥0∞) • volume.restrict Sx
    let κ : Kernel ℝ (EuclideanSpace ℝ (Fin 2)) :=
      Kernel.piecewise hSp (Kernel.map (Kernel.const ℝ ν_t ×ₖ Kernel.id) e2.symm) 0
    μX.map hP = volume.withDensity (Sp.indicator fun _ ↦ (4 : ℝ≥0∞)) ∧
      (∀ p ∈ Sp, κ p = (ν_t.prod (Measure.dirac p)).map e2.symm) ∧
      IsFiberwiseDisintegration hP μX Spᶜ κ := by
  intro hP q μX ν_t κ
  have hhP_meas : Measurable hP :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
  have hμP_eq : μX.map hP = volume.withDensity (Sp.indicator fun _ ↦ (4 : ℝ≥0∞)) := by
    ext B hB
    rw [Measure.map_apply hhP_meas hB, withDensity_apply _ (hhP_meas hB), withDensity_apply _ hB,
      ← lintegral_indicator hB, ← lintegral_indicator (hhP_meas hB),
      show ∫⁻ x : EuclideanSpace ℝ (Fin 2),
          (hP ⁻¹' B).indicator (fun z ↦ ENNReal.ofReal (q z)) x ∂volume =
          ∫⁻ u : ℝ × ℝ, Sx.indicator (fun _ ↦ (20 : ℝ≥0∞)) u.1 *
            (B.indicator 1 u.2 * Sp.indicator (fun _ ↦ (1 : ℝ≥0∞)) u.2) ∂volume by
        rw [← hmp2.lintegral_comp_emb e2.measurableEmbedding _]
        refine lintegral_congr fun x ↦ ?_; rw [he2_coord x]
        by_cases hx0 : x 0 ∈ Sx <;> by_cases hx1 : x 1 ∈ Sp <;> by_cases hxB : x 1 ∈ B <;>
          simp [q, hP, hx0, hx1, hxB, ENNReal.ofReal_ofNat],
      Measure.volume_eq_prod, lintegral_prod_mul
        (f := fun t : ℝ ↦ Sx.indicator (fun _ ↦ (20 : ℝ≥0∞)) t)
        (g := fun p : ℝ ↦ B.indicator 1 p * Sp.indicator (fun _ ↦ (1 : ℝ≥0∞)) p)
        (measurable_const.indicator hSx).aemeasurable
        ((measurable_const.indicator hB).mul (measurable_const.indicator hSp)).aemeasurable,
      hSx_l, show (4 : ℝ≥0∞) *
          ∫⁻ y, B.indicator 1 y * Sp.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂volume =
        ∫⁻ y, (4 : ℝ≥0∞) * (B.indicator 1 y * Sp.indicator (fun _ ↦ (1 : ℝ≥0∞)) y) ∂volume from
        (lintegral_const_mul (4 : ℝ≥0∞)
          ((measurable_const.indicator hB).mul (measurable_const.indicator hSp))).symm]
    exact lintegral_congr fun p ↦ by
      by_cases hpB : p ∈ B <;> by_cases hpS : p ∈ Sp <;> simp [hpB, hpS]
  have hκ_on : ∀ p ∈ Sp, κ p = (ν_t.prod (Measure.dirac p)).map e2.symm := fun p hp ↦ by
    dsimp only [κ]; rw [Kernel.piecewise_apply, ite_eq_left_iff.2 fun hne ↦ absurd hp hne,
      Kernel.map_apply _ e2.symm.measurable, Kernel.prod_apply, Kernel.const_apply,
      Kernel.id_apply]
  refine ⟨hμP_eq, hκ_on, isFiberwiseDisintegration_iff.2 ⟨hSp.compl, ?_,
    fun p hp ↦ by have hp' : p ∉ Sp := hp; simp [κ, Kernel.piecewise_apply, hp'], ?_, ?_⟩⟩
  · rw [hμP_eq, withDensity_apply _ hSp.compl, ← lintegral_indicator hSp.compl]
    exact (lintegral_eq_zero_iff ((measurable_const.indicator hSp).indicator hSp.compl)).2
      (Filter.Eventually.of_forall fun p ↦ by
        by_cases hp : p ∈ Sp
        · rw [indicator_of_notMem (not_not.2 hp)]; rfl
        · rw [indicator_of_mem hp, indicator_of_notMem hp]; rfl)
  · intro p hp; rw [hκ_on p (not_not.1 hp)]
    refine ⟨(Measure.isProbabilityMeasure_map_iff e2.symm.measurable.aemeasurable).2
      inferInstance, inferInstance, inferInstance, ?_⟩
    have hpre_p : e2.symm ⁻¹' (hP ⁻¹' {p})ᶜ = univ ×ˢ ({p} : Set ℝ)ᶜ := by
      ext ⟨t, r⟩; have hcoord : (e2.symm (t, r)) 1 = r := by
        simpa [he2_coord (e2.symm (t, r))] using congrArg Prod.snd (e2.apply_symm_apply (t, r))
      simp [hP, hcoord]
    rw [Measure.map_apply e2.symm.measurable (hhP_meas (measurableSet_singleton p)).compl, hpre_p,
      Measure.prod_prod, Measure.dirac_apply' p (measurableSet_singleton p).compl]; simp
  · intro B hB; change ∫⁻ p, κ p B ∂(μX.map hP) = μX B
    rw [hμP_eq, lintegral_withDensity_eq_lintegral_mul _
      (measurable_const.indicator hSp) (κ.measurable_coe hB)]
    have hlhs : ∫⁻ p : ℝ, (Sp.indicator (fun _ ↦ (4 : ℝ≥0∞)) * fun a ↦ κ a B) p ∂volume =
        ∫⁻ p : ℝ, ∫⁻ t : ℝ, (e2.symm ⁻¹' B).indicator 1 (t, p) *
          (Sx.indicator (fun _ ↦ (20 : ℝ≥0∞)) t * Sp.indicator 1 p) ∂volume ∂volume := by
      refine lintegral_congr fun p ↦ ?_; dsimp only [Pi.mul_apply]; by_cases hpS : p ∈ Sp
      · have hdir : ∀ t : ℝ, (4 : ℝ≥0∞) * Measure.dirac p (Prod.mk t ⁻¹' (e2.symm ⁻¹' B)) =
            (4 : ℝ≥0∞) * (e2.symm ⁻¹' B).indicator 1 (t, p) := fun t ↦ by
          rw [show Prod.mk t ⁻¹' (e2.symm ⁻¹' B) = (fun a : ℝ ↦ (t, a)) ⁻¹' (e2.symm ⁻¹' B) from
              rfl, Measure.dirac_apply' (s := (fun a : ℝ ↦ (t, a)) ⁻¹' (e2.symm ⁻¹' B)) p
              ((measurable_const.prodMk measurable_id) (e2.symm.measurable hB))]; rfl
        rw [indicator_of_mem hpS, hκ_on p hpS, Measure.map_apply e2.symm.measurable hB,
          Measure.prod_apply (e2.symm.measurable hB),
          ← lintegral_const_mul _ (measurable_measure_prodMk_left (e2.symm.measurable hB))]
        simp_rw [hdir]; dsimp only [ν_t]
        rw [lintegral_smul_measure, smul_eq_mul, ← lintegral_indicator hSx,
          ← lintegral_const_mul _ (f := fun t ↦ Sx.indicator (fun u ↦
            (4 : ℝ≥0∞) * (e2.symm ⁻¹' B).indicator 1 (u, p)) t) ((measurable_const.mul
              ((measurable_const.indicator (e2.symm.measurable hB)).comp
                (measurable_id.prodMk measurable_const))).indicator hSx)]
        exact lintegral_congr fun t ↦ by
          have h54 : (5 : ℝ≥0∞) * 4 = 20 := by norm_num
          by_cases htS : t ∈ Sx <;> by_cases htB : (t, p) ∈ e2.symm ⁻¹' B <;>
            simp [hpS, htS, htB, h54]
      · simp [hpS]
    have hjoint_meas : Measurable fun u : ℝ × ℝ ↦ (e2.symm ⁻¹' B).indicator (1 : ℝ × ℝ → ℝ≥0∞) u *
        (Sx.indicator (fun _ ↦ (20 : ℝ≥0∞)) u.1 * Sp.indicator 1 u.2) :=
      (measurable_const.indicator (e2.symm.measurable hB)).mul
        (((measurable_const.indicator hSx).comp measurable_fst).mul
          ((measurable_const.indicator hSp).comp measurable_snd))
    rw [hlhs, ← lintegral_prod_symm _ hjoint_meas.aemeasurable, ← Measure.volume_eq_prod,
      ← hmp2.lintegral_comp_emb e2.measurableEmbedding _]
    dsimp only [μX]; rw [withDensity_apply _ hB, ← lintegral_indicator hB]
    refine lintegral_congr fun x ↦ ?_
    have hx_mem : e2 x ∈ e2.symm ⁻¹' B ↔ x ∈ B := by simp [mem_preimage]
    by_cases hxB : x ∈ B
    · rw [indicator_of_mem (hx_mem.2 hxB), indicator_of_mem hxB, he2_coord x]
      by_cases hx0 : x 0 ∈ Sx <;> by_cases hx1 : x 1 ∈ Sp <;>
        simp [q, hx0, hx1, ENNReal.ofReal_ofNat]
    · rw [indicator_of_notMem (mt hx_mem.1 hxB), indicator_of_notMem hxB, zero_mul]

/-- **Two-Dimensional Reflection Counterexample to Unadjusted Continuous Orbit-Mass ECE Lower
Bounds**: On `EuclideanSpace ℝ (Fin 2)` under `horizReflectGroup ≤ O(2)` with fundamental domain
`F = {x | 0 ≤ x 0}`, there exist a smooth, nowhere-critical, `1`-Lipschitz confidence map `hP`,
density `q` (`∫ q = 1`), label map `f`, `horizReflectGroup`-invariant model `h`, and exact
`IsFiberwiseDisintegration` kernel `κ` such that every in-support point has `orbitDensity = 40`,
`m' = 79 / 80`, `ece = 1 / 8`, and unadjusted coarea/Lipschitz integrals equal `29 / 80` and
`6241 / 320` (`> 1 / 8`). -/
theorem counterexample_prop_h_p_low_and_lowest :
    let F : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0}
    let orb := orbitMeasure Measure.count
      (fun (_ : EuclideanSpace ℝ (Fin 2)) (_ : ↥horizReflectGroup) ↦ (1 : ℝ))
    ∃ (q hP : EuclideanSpace ℝ (Fin 2) → ℝ) (f : EuclideanSpace ℝ (Fin 2) → Bool)
      (h : EuclideanSpace ℝ (Fin 2) → Bool × ℝ)
      (κ : ProbabilityTheory.Kernel ℝ (EuclideanSpace ℝ (Fin 2))),
      let μX : Measure (EuclideanSpace ℝ (Fin 2)) :=
        volume.withDensity fun x ↦ ENNReal.ofReal (q x)
      let μP : Measure ℝ := μX.map hP
      let m' : ℝ := 1 - (40 : ℝ)⁻¹ * ∫ x in F, minorityOrbitDissent orb q f x ∂volume.restrict F
      IsOrbitDecomposition ↥horizReflectGroup F volume (volume.restrict F) Measure.count
        (fun _ _ ↦ 1) ∧ ContDiff ℝ (⊤ : ℕ∞) hP ∧ Differentiable ℝ hP ∧
      (∀ x, fderiv ℝ hP x ≠ 0) ∧ LipschitzWith 1 hP ∧ Measurable q ∧ (∀ x, 0 ≤ q x) ∧
      ∫ x, q x ∂volume = 1 ∧ IsInvariant ↥horizReflectGroup h ∧ Prod.snd ∘ h = hP ∧
      IsProbabilityMeasure μP ∧ μP (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      IsFiberwiseDisintegration hP μX (Set.Icc (1 / 2 : ℝ) (3 / 4))ᶜ κ ∧
      (∀ x, q x ≠ 0 → orbitDensity orb q x = 40) ∧
      ∫ x in F, minorityOrbitDissent orb q f x ∂volume.restrict F = 1 / 2 ∧ m' = 79 / 80 ∧
      ece μP (fun p ↦ κ p) f h = 1 / 8 ∧
      ∫ p in Set.Icc 0 m', coareaFiberDensity 2 q hP p * (m' - p) ∂volume = 29 / 80 ∧
      ece μP (fun p ↦ κ p) f h <
        ∫ p in Set.Icc 0 m', coareaFiberDensity 2 q hP p * (m' - p) ∂volume ∧
      ∫ p in Set.Icc 0 m', (40 / (1 : ℝ)) * (m' - p) ∂volume = 6241 / 320 ∧
      ece μP (fun p ↦ κ p) f h < ∫ p in Set.Icc 0 m', (40 / (1 : ℝ)) * (m' - p) ∂volume := by
  intro F orb; classical
  let σ : ↥horizReflectGroup := ⟨horizReflectOrthogonal, Subgroup.mem_zpowers _⟩
  let e2 : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he2_coord : ∀ x : EuclideanSpace ℝ (Fin 2), e2 x = (x 0, x 1) := fun _ ↦ rfl
  have hmp2 : MeasurePreserving e2 volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  obtain ⟨hdec, hnull_axis, horb_int, hpair, hσ_app⟩ := horizReflect_isOrbitDecomposition_aux
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let hP : EuclideanSpace ℝ (Fin 2) → ℝ := L
  let Sx : Set ℝ := Set.Icc (-1 / 10 : ℝ) (1 / 10); let Sp : Set ℝ := Set.Icc (1 / 2 : ℝ) (3 / 4)
  let q : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ Sx.indicator (fun _ ↦ (20 : ℝ)) (x 0) * Sp.indicator (fun _ ↦ (1 : ℝ)) (x 1)
  let f : EuclideanSpace ℝ (Fin 2) → Bool := fun x ↦ decide (0 ≤ x 0)
  let h : EuclideanSpace ℝ (Fin 2) → Bool × ℝ := fun x ↦ (true, hP x)
  let ν_t : Measure ℝ := (5 : ℝ≥0∞) • volume.restrict Sx
  have hν_t_prob : IsProbabilityMeasure ν_t := ⟨by
    rw [smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul,
      show (1 / 10 : ℝ) - (-1 / 10) = (5 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos
        (by norm_num), ENNReal.ofReal_ofNat, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩
  let κ : Kernel ℝ (EuclideanSpace ℝ (Fin 2)) := Kernel.piecewise (s := Sp)
    isClosed_Icc.measurableSet (Kernel.map (Kernel.const ℝ ν_t ×ₖ Kernel.id) e2.symm) 0
  refine ⟨q, hP, f, h, κ, ?_⟩; intro μX μP m'
  have hF_meas : MeasurableSet F :=
    measurableSet_Ici.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable
  have hhP_grad : ∀ x, fderiv ℝ hP x ≠ 0 := fun x h0 ↦ by
    have h1 : L (EuclideanSpace.single 1 1) = 1 := by simp [L]
    have h2 : L (EuclideanSpace.single 1 1) = 0 := by rw [← L.fderiv (x := x), h0]; rfl
    linarith
  have hhP_lip : LipschitzWith 1 hP := by
    rw [lipschitzWith_iff_dist_le_mul]; intro x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (x - y) 1
  have hq_meas : Measurable q := ((measurable_const.indicator isClosed_Icc.measurableSet).comp
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable).mul ((measurable_const.indicator
      isClosed_Icc.measurableSet).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable)
  have hq_nn : ∀ x, 0 ≤ q x := fun x ↦ mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ by norm_num) _)
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hq_one : ∫ x, q x ∂volume = 1 := by
    rw [integral_e2_prod_indicator_aux e2 hmp2 he2_coord isClosed_Icc.measurableSet
      isClosed_Icc.measurableSet 20 1, Real.volume_real_Icc, Real.volume_real_Icc]
    norm_num [Sx, Sp]
  have hh_inv : IsInvariant ↥horizReflectGroup h := by
    rw [isInvariant_iff]; intro g x; rcases hpair g with rfl | rfl
    · simp
    · ext <;> simp [h, hP, L, (hσ_app x).2]
  have hSx_l : ∫⁻ t : ℝ, Sx.indicator (fun _ ↦ (20 : ℝ≥0∞)) t ∂volume = 4 := by
    rw [lintegral_indicator isClosed_Icc.measurableSet, lintegral_const,
      Measure.restrict_apply_univ, Real.volume_Icc,
      show (1 / 10 : ℝ) - (-1 / 10) = (5 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos
        (by norm_num), ENNReal.ofReal_ofNat, show (20 : ℝ≥0∞) = 4 * 5 by norm_num, mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  obtain ⟨hμP_eq, hκ_on, hdisint⟩ := counterexample_isFiberwiseDisintegration_aux
    e2 hmp2 he2_coord Sx Sp isClosed_Icc.measurableSet isClosed_Icc.measurableSet hSx_l hν_t_prob
  have hμP_prob : IsProbabilityMeasure μP := ⟨by
    rw [show μP = volume.withDensity (Sp.indicator fun _ ↦ (4 : ℝ≥0∞)) from hμP_eq,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_indicator isClosed_Icc.measurableSet, lintegral_const,
      Measure.restrict_apply_univ, Real.volume_Icc,
      show (3 / 4 : ℝ) - 1 / 2 = (4 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩
  have hμP_supp : μP (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [show μP = volume.withDensity (Sp.indicator fun _ ↦ (4 : ℝ≥0∞)) from hμP_eq,
      withDensity_apply _ isClosed_Icc.measurableSet.compl,
      ← lintegral_indicator isClosed_Icc.measurableSet.compl]
    exact (lintegral_eq_zero_iff ((measurable_const.indicator
      isClosed_Icc.measurableSet).indicator isClosed_Icc.measurableSet.compl)).2
      (Filter.Eventually.of_forall fun p ↦ by
        by_cases hp : p ∈ Set.Icc (0 : ℝ) 1
        · rw [indicator_of_notMem (not_not.2 hp)]; rfl
        · rw [indicator_of_mem hp, indicator_of_notMem fun hps ↦ hp ⟨by linarith [hps.1],
            by linarith [hps.2]⟩]; rfl)
  have hqσ_eq : ∀ x : EuclideanSpace ℝ (Fin 2), q (σ • x) = q x := fun x ↦ by
    dsimp only [q]; rw [(hσ_app x).1, (hσ_app x).2]
    have hx_mem : -x.ofLp 0 ∈ Sx ↔ x.ofLp 0 ∈ Sx := by
      simp only [Sx, mem_Icc]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
    by_cases hx0 : x.ofLp 0 ∈ Sx
    · rw [indicator_of_mem (hx_mem.2 hx0), indicator_of_mem hx0]
    · rw [indicator_of_notMem (mt hx_mem.1 hx0), indicator_of_notMem hx0]
  have horb_dens : ∀ x, q x ≠ 0 → orbitDensity orb q x = 40 := fun x hqx ↦ by
    have hx0 : x 0 ∈ Sx := by by_contra h0; exact hqx (by simp [q, h0])
    have hx1 : x 1 ∈ Sp := by by_contra h1; exact hqx (by simp [q, h1])
    rw [orbitDensity_def, horb_int q x hq_meas, hqσ_eq x]
    simp [q, indicator_of_mem hx0, indicator_of_mem hx1]; norm_num
  have hdissent_val : ∫ x in F, minorityOrbitDissent orb q f x ∂volume.restrict F = 1 / 2 := by
    have hf_meas : Measurable f := (show f = fun x : EuclideanSpace ℝ (Fin 2) ↦ if 0 ≤ x 0 then
      true else false from funext fun x ↦ by by_cases hx : 0 ≤ x 0 <;> simp [f, hx]) ▸
      Measurable.ite hF_meas measurable_const measurable_const
    rw [show (volume.restrict F).restrict F = volume.restrict F from Measure.restrict_restrict
      hF_meas |>.trans (by rw [F.inter_self]), ← integral_indicator hF_meas]
    let Sx_pos : Set ℝ := Set.Icc 0 (1 / 10)
    have hae_eq : F.indicator (minorityOrbitDissent orb q f) =ᵐ[volume]
        fun x : EuclideanSpace ℝ (Fin 2) ↦
          Sx_pos.indicator (fun _ ↦ (20 : ℝ)) (x 0) * Sp.indicator (fun _ ↦ (1 : ℝ)) (x 1) := by
      filter_upwards [compl_mem_ae_iff.2 hnull_axis] with x hx_ne0; by_cases hxF : 0 ≤ x 0
      · rw [indicator_of_mem hxF, minorityOrbitDissent_def]
        have h_each : ∀ y : Bool, ∫ z, q z *
            {w | f w ≠ y}.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) z ∂orb x =
            Sx_pos.indicator (fun _ ↦ (20 : ℝ)) (x 0) * Sp.indicator (fun _ ↦ (1 : ℝ)) (x 1) :=
          fun y ↦ by
          have hm_y : Measurable fun z ↦
              q z * {w | f w ≠ y}.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) z := hq_meas.mul
            (measurable_const.indicator ((measurableSet_singleton y).compl.preimage hf_meas))
          have hfx : f x = true := decide_eq_true hxF
          have hfσ : f (σ • x) = false := by
            have hx_pos : 0 < x.ofLp 0 := lt_of_le_of_ne hxF (Ne.symm hx_ne0)
            dsimp only [f]; rw [(hσ_app x).1, decide_eq_false_iff_not]; linarith
          rw [horb_int _ x hm_y, hqσ_eq x]
          by_cases hx10 : x 0 ≤ 1 / 10
          · have hxSx : x 0 ∈ Sx := ⟨by linarith, hx10⟩
            have hxSx_pos : x 0 ∈ Sx_pos := ⟨hxF, hx10⟩
            by_cases hx1 : x 1 ∈ Sp
            · have hq_x : q x = 20 := by simp [q, hxSx, hx1]
              cases y
              · rw [hq_x, indicator_of_mem (by simp [hfx] : x ∈ {w | f w ≠ false}),
                  indicator_of_notMem (by simp [hfσ] : σ • x ∉ {w | f w ≠ false}),
                  indicator_of_mem hxSx_pos, indicator_of_mem hx1]; simp
              · rw [hq_x, indicator_of_notMem (by simp [hfx] : x ∉ {w | f w ≠ true}),
                  indicator_of_mem (by simp [hfσ] : σ • x ∈ {w | f w ≠ true}),
                  indicator_of_mem hxSx_pos, indicator_of_mem hx1]; simp
            · simp [q, hx1]
          · have hxnSx : x.ofLp 0 ∉ Sx := fun hm ↦ hx10 hm.2
            have hxnSx_pos : x.ofLp 0 ∉ Sx_pos := fun hm ↦ hx10 hm.2
            dsimp only [q]; rw [indicator_of_notMem hxnSx, indicator_of_notMem hxnSx_pos]; ring
        simp [h_each]
      · rw [indicator_of_notMem hxF,
          indicator_of_notMem (fun hm : x 0 ∈ Sx_pos ↦ hxF hm.1), zero_mul]
    rw [integral_congr_ae hae_eq, integral_e2_prod_indicator_aux e2 hmp2 he2_coord
      isClosed_Icc.measurableSet isClosed_Icc.measurableSet 20 1,
      Real.volume_real_Icc, Real.volume_real_Icc]; norm_num [Sx_pos, Sp]
  have hm'_val : m' = 79 / 80 := by
    change 1 - (40 : ℝ)⁻¹ * ∫ x in F, minorityOrbitDissent orb q f x ∂volume.restrict F = 79 / 80
    rw [hdissent_val]; norm_num
  have hacc_on : ∀ p ∈ Sp, fiberAcc (fun p ↦ κ p) f (Prod.fst ∘ h) p = 1 / 2 := fun p hpS ↦ by
    have hm_set : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | f z = (Prod.fst ∘ h) z} :=
      (show {z : EuclideanSpace ℝ (Fin 2) | f z = (Prod.fst ∘ h) z} = F by
        ext z; simp [f, h, F]) ▸ hF_meas
    have hpre_F : e2.symm ⁻¹' {z : EuclideanSpace ℝ (Fin 2) | f z = (Prod.fst ∘ h) z} =
        Set.Ici (0 : ℝ) ×ˢ univ := by
      ext ⟨t, r⟩; have h0 : (e2.symm (t, r)) 0 = t := by
        simpa [he2_coord (e2.symm (t, r))] using congrArg Prod.fst (e2.apply_symm_apply (t, r))
      simp [f, h, h0]
    rw [fiberAcc_apply, integral_indicator_one hm_set, Measure.real,
      show κ p = (ν_t.prod (Measure.dirac p)).map e2.symm from hκ_on p hpS,
      Measure.map_apply e2.symm.measurable hm_set, hpre_F,
      Measure.prod_prod, measure_univ, mul_one]
    dsimp only [ν_t]; rw [smul_apply, Measure.restrict_apply measurableSet_Ici, smul_eq_mul,
      show Set.Ici (0 : ℝ) ∩ Sx = Set.Icc (0 : ℝ) (1 / 10) by
        ext t; simp only [Sx, mem_inter_iff, mem_Ici, mem_Icc]
        exact ⟨fun ⟨h0, _, h1⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, by linarith, h1⟩⟩,
      Real.volume_Icc]; norm_num
  have hece_val : ece μP (fun p ↦ κ p) f h = 1 / 8 := by
    rw [ece_def, show μP = volume.withDensity (Sp.indicator fun _ ↦ (4 : ℝ≥0∞)) from hμP_eq,
      integral_withDensity_Icc_four_aux (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4) _ (c := -2) (m := 4)
        (fun p hpS ↦ by rw [hacc_on p hpS, abs_of_nonpos (by linarith [hpS.1])]; ring)]
    norm_num
  have hprop4_val :
      ∫ p in Set.Icc 0 m', coareaFiberDensity 2 q hP p * (m' - p) ∂volume = 29 / 80 := by
    have hq_int : Integrable q volume := by
      by_contra hni; rw [integral_undef hni] at hq_one; norm_num at hq_one
    rw [setIntegral_coareaFiberDensity_mul_eq_aux hq_meas hq_nn hq_int L.differentiable hhP_grad,
      show (volume.withDensity fun x ↦ ENNReal.ofReal (q x)).map hP = μP from rfl, hm'_val,
      ← integral_indicator isClosed_Icc.measurableSet,
      show μP = volume.withDensity (Sp.indicator fun _ ↦ (4 : ℝ≥0∞)) from hμP_eq,
      integral_withDensity_Icc_four_aux (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4) _ (c := 79 / 20)
        (m := -4) (fun p hpS ↦ by
          rw [indicator_of_mem (⟨by linarith [hpS.1], by linarith [hpS.2]⟩ :
            p ∈ Set.Icc (0 : ℝ) (79 / 80))]; ring)]; norm_num
  have hprop5_val : ∫ p in Set.Icc 0 m', (40 / (1 : ℝ)) * (m' - p) ∂volume = 6241 / 320 := by
    rw [hm'_val, show (fun p : ℝ ↦ (40 / (1 : ℝ)) * (79 / 80 - p)) =
      fun p : ℝ ↦ (79 / 2 : ℝ) + (-40 : ℝ) * p by ext p; ring,
      setIntegral_Icc_linear_aux (by norm_num)]; norm_num
  refine ⟨hdec, L.contDiff, L.differentiable, hhP_grad, hhP_lip, hq_meas, hq_nn, hq_one,
    hh_inv, rfl, hμP_prob, hμP_supp, hdisint, horb_dens, hdissent_val, hm'_val,
    hece_val, hprop4_val, by rw [hece_val, hprop4_val]; norm_num,
    hprop5_val, by rw [hece_val, hprop5_val]; norm_num⟩

end Counterexample2D

end Papers.arxiv_2510_21691
