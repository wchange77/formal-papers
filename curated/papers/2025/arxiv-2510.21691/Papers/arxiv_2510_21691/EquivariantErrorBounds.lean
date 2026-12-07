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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2510_21691.OrbitDecomposition
public import TauCeti.Probability.Distributions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Equivariant Error Lower Bounds and Evidential Regression Moments

This module proves the classification and regression error lower bounds for invariant and
equivariant models (Section 3.4, establishing from first principles Theorems 4.3, 4.8, and 4.9 of
Wang et al. 2024 as stated in `arXiv:2510.21691v4`) together with the Normal-Inverse-Gamma /
Student-t marginal density, prior moments, and non-identifiability results of Section 3.5.

## Main declarations

* `Papers.«arxiv-2510.21691».majorityOrbitDissent_le_orbitErr`,
  `Papers.«arxiv-2510.21691».errCls_withDensity_ge_integral_majorityOrbitDissent`,
  `Papers.«arxiv-2510.21691».orbitAcc_bounds_of_card_two`: invariant classification error lower
  bound (`thm:cls_lwr`) and two-sided binary orbit accuracy bounds.
* `Papers.«arxiv-2510.21691».integral_orbitMeasure_norm_sub_sq_eq`,
  `Papers.«arxiv-2510.21691».errReg_withDensity_ge_integral_orbitVariance`,
  `Papers.«arxiv-2510.21691».errReg_withDensity_orbitMean_eq`: invariant regression bias-variance
  decomposition, lower bound (`thm:invreg`), and exact attainment by `orbitMean`.
* `Papers.«arxiv-2510.21691».integral_equivariantOrbitWeight_eq_id`,
  `Papers.«arxiv-2510.21691».equivariantOrbitMean_of_isRepEquivariant`,
  `Papers.«arxiv-2510.21691».equivariantOrbitMean_stabilizer_fixed`,
  `Papers.«arxiv-2510.21691».errReg_withDensity_ge_equivariant_orbitBound`: equivariant regression
  normalization, stabilizer invariance, and error lower bound (`thm:equivareg`).
* `Papers.«arxiv-2510.21691».NormalInverseGammaPrior.integral_id_inverseGammaMeasure`,
  `Papers.«arxiv-2510.21691».NormalInverseGammaPrior.integral_epistemic_inverseGammaMeasure`,
  `Papers.«arxiv-2510.21691».NormalInverseGammaPrior.studentTPDFReal_eq_formula`,
  `Papers.«arxiv-2510.21691».NormalInverseGammaPrior.integral_marginal_eq_studentTPDFReal`,
  `Papers.«arxiv-2510.21691».exists_normalInverseGammaPrior_same_studentT_ne_uncertainties`,
  `Papers.«arxiv-2510.21691».counterexample_studentT_scale_unsquared`:
  evidential regression prior moments, Student-t formula (`eq:st`), Normal-Inverse-Gamma marginal
  integration (`p(y | m) = St(y; γ, σ, 2α)`), non-identifiability, and scale erratum witness
  (Section 3.5).

## Source correspondence

* Section 3.4, `thm:cls_lwr` (`main.tex:284-286`):
  `errCls_withDensity_ge_integral_majorityOrbitDissent`.
* Section 3.4, `thm:invreg` (`main.tex:290-300`):
  `errReg_withDensity_ge_integral_orbitVariance`, `errReg_withDensity_orbitMean_eq`.
* Section 3.4, `thm:equivareg` (`main.tex:304-320`):
  `integral_equivariantOrbitWeight_eq_id`, `equivariantOrbitMean_of_isRepEquivariant`,
  `errReg_withDensity_ge_equivariant_orbitBound`.
* Section 3.5 (`sec:der`, `main.tex:327-351`):
  `NormalInverseGammaPrior.integral_id_inverseGammaMeasure`,
  `NormalInverseGammaPrior.integral_epistemic_inverseGammaMeasure`,
  `NormalInverseGammaPrior.studentTPDFReal_eq_formula`,
  `NormalInverseGammaPrior.integral_marginal_eq_studentTPDFReal`,
  `exists_normalInverseGammaPrior_same_studentT_ne_uncertainties`,
  `counterexample_studentT_scale_unsquared`.
-/

public section

namespace Papers.arxiv_2510_21691

open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Invariant classification lower bound (`thm:cls_lwr`, Section 3.4) -/

section InvariantClassification

/-- On each orbit `Gx`, the weighted classification error of a `G`-invariant classifier `h` is at
least the majority label total dissent `k(Gx)` (orbit step of `thm:cls_lwr`). -/
theorem majorityOrbitDissent_le_orbitErr
    {G X Y : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X]
    [Fintype Y] [Nonempty Y] {F : Set X} {μX ν : Measure X} {μG : Measure G} {α : X → G → ℝ}
    (hdec : IsOrbitDecomposition G F μX ν μG α)
    {q : X → ℝ} {f h : X → Y} (hh : IsInvariant G h) (x : X)
    (hm_err : AEStronglyMeasurable
      (fun z ↦ q z * {w : X | f w ≠ h w}.indicator (1 : X → ℝ) z) (orbitMeasure μG α x))
    (hm_y : AEStronglyMeasurable
      (fun z ↦ q z * {w : X | f w ≠ h x}.indicator (1 : X → ℝ) z) (orbitMeasure μG α x)) :
    majorityOrbitDissent (orbitMeasure μG α) q f x ≤
      ∫ z, q z * {w : X | f w ≠ h w}.indicator (1 : X → ℝ) z ∂orbitMeasure μG α x := by
  rw [isInvariant_iff] at hh
  refine (majorityOrbitDissent_le (orbitMeasure μG α) q f x (h x)).trans_eq ?_
  rw [integral_orbitMeasure_real (hdec.measurable_smul_left x) (hdec.measurable_weight_apply x)
      (hdec.weight_nonneg x) hm_y,
    integral_orbitMeasure_real (hdec.measurable_smul_left x) (hdec.measurable_weight_apply x)
      (hdec.weight_nonneg x) hm_err]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  have hhx : h (g • x) = h x := hh g x
  have hind : {w : X | f w ≠ h w}.indicator (1 : X → ℝ) (g • x) =
      {w : X | f w ≠ h x}.indicator (1 : X → ℝ) (g • x) := by
    by_cases hfg : f (g • x) = h x <;> simp [Set.indicator, hhx, hfg]
  dsimp only
  rw [hind]

/-- **Wang et al. Theorem 4.3 (`thm:cls_lwr`, Section 3.4)**: For any `G`-invariant classifier
`h : X → Y`, the classification error `errCls (μX.withDensity q) f h` is bounded below by the
integrated majority label total dissent `∫_{x ∈ F} k(Gx) dν(x)`. -/
theorem errCls_withDensity_ge_integral_majorityOrbitDissent
    {G X Y : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X]
    [MulAction G X] [Fintype Y] [Nonempty Y] [TopologicalSpace Y] [DiscreteTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {F : Set X} {μX ν : Measure X} {μG : Measure G} [SFinite μG] {α : X → G → ℝ}
    (hdec : IsOrbitDecomposition G F μX ν μG α)
    {q : X → ℝ} (hq_meas : Measurable q) (hq_nn : ∀ x, 0 ≤ q x) (hq_int : Integrable q μX)
    {f h : X → Y} (hf : Measurable f) (hh_meas : Measurable h) (hh_inv : IsInvariant G h) :
    ∫ x in F, majorityOrbitDissent (orbitMeasure μG α) q f x ∂ν ≤
      errCls (μX.withDensity fun x ↦ ENNReal.ofReal (q x)) f h := by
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
      (fun x ↦ ∫ z, q z * {w : X | f w ≠ h w}.indicator (1 : X → ℝ) z ∂orbitMeasure μG α x) F ν :=
    hdec.integrable_orbitIntegral hmeas_orb herr_int
  have hdiss_meas : ∀ y : Y, StronglyMeasurable fun x ↦
      ∫ z, q z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z ∂orbitMeasure μG α x := by
    intro y
    have hy_set : MeasurableSet {w : X | f w ≠ y} :=
      hdiag.preimage (hf.prodMk measurable_const)
    have hrew : (fun x ↦ ∫ z, q z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z
        ∂orbitMeasure μG α x) =
        fun x ↦ ∫ g : G, q (g • x) * {w : X | f w ≠ y}.indicator (1 : X → ℝ) (g • x) *
          α x g ∂μG := by
      ext x
      have hm_y : Measurable fun z ↦ q z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z :=
        hq_meas.mul (measurable_const.indicator hy_set)
      exact integral_orbitMeasure_real (hdec.measurable_smul_left x)
        (hdec.measurable_weight_apply x) (hdec.weight_nonneg x) hm_y.aestronglyMeasurable
    rw [hrew]
    have hprod : Measurable fun p : G × X ↦
        q (p.1 • p.2) * {w : X | f w ≠ y}.indicator (1 : X → ℝ) (p.1 • p.2) * α p.2 p.1 :=
      (((hq_meas.mul (measurable_const.indicator hy_set)).comp hdec.measurable_smul).mul
        (hdec.measurable_weight.comp measurable_swap))
    exact hprod.stronglyMeasurable.integral_prod_left'
  have hdiss_meas_inf : Measurable (majorityOrbitDissent (orbitMeasure μG α) q f) := by
    classical
    have : ∀ s : Finset Y, ∀ hs : s.Nonempty, Measurable fun x ↦
        s.inf' hs fun y ↦
          ∫ z, q z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z ∂orbitMeasure μG α x := by
      intro s
      refine Finset.induction_on s (fun h ↦ (Finset.not_nonempty_empty h).elim) ?_
      intro a s _ ih _
      rcases s.eq_empty_or_nonempty with rfl | hne
      · simpa using (hdiss_meas a).measurable
      · simp_rw [Finset.inf'_insert hne]
        exact (hdiss_meas a).measurable.min (ih hne)
    have hdef : majorityOrbitDissent (orbitMeasure μG α) q f = fun x ↦
        Finset.univ.inf' Finset.univ_nonempty fun y ↦
          ∫ z, q z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z ∂orbitMeasure μG α x := by
      ext x; exact majorityOrbitDissent_def _ _ _ _
    rw [hdef]
    exact this Finset.univ Finset.univ_nonempty
  have hle_pt : ∀ x : X, majorityOrbitDissent (orbitMeasure μG α) q f x ≤
      ∫ z, q z * {w : X | f w ≠ h w}.indicator (1 : X → ℝ) z ∂orbitMeasure μG α x := by
    intro x
    have hy_set : MeasurableSet {w : X | f w ≠ h x} :=
      hdiag.preimage (hf.prodMk measurable_const)
    have hm1 : Measurable fun z ↦ q z * {w : X | f w ≠ h w}.indicator (1 : X → ℝ) z :=
      hq_meas.mul (measurable_const.indicator hset_err)
    have hm2 : Measurable fun z ↦ q z * {w : X | f w ≠ h x}.indicator (1 : X → ℝ) z :=
      hq_meas.mul (measurable_const.indicator hy_set)
    exact majorityOrbitDissent_le_orbitErr hdec hh_inv x
      hm1.aestronglyMeasurable hm2.aestronglyMeasurable
  have hdiss_int : IntegrableOn (majorityOrbitDissent (orbitMeasure μG α) q f) F ν := by
    refine horb_int.mono' hdiss_meas_inf.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have h0 := majorityOrbitDissent_nonneg (orbitMeasure μG α) hq_nn f x
    rw [Real.norm_of_nonneg h0]
    exact hle_pt x
  exact integral_mono_ae hdiss_int horb_int (ae_of_all _ hle_pt)

/-- For binary classification (`Fintype.card Y = 2`) and a `G`-invariant classifier `h`, the
orbit accuracy `∫_{Gx} q(z) 1(f(z) = h(z)) dz` is sandwiched between `k(Gx)` and `p(Gx) - k(Gx)`
on every orbit `x` (used in `cor:binary_cor`). -/
theorem orbitAcc_bounds_of_card_two
    {G X Y : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X]
    [Fintype Y] [Nonempty Y] (hcard : Fintype.card Y = 2)
    [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {F : Set X} {μX ν : Measure X} {μG : Measure G} {α : X → G → ℝ}
    (hdec : IsOrbitDecomposition G F μX ν μG α)
    {q : X → ℝ} (hq_meas : Measurable q) (hq_int : ∀ x, Integrable q (orbitMeasure μG α x))
    {f h : X → Y} (hf : Measurable f) (hh_meas : Measurable h) (hh_inv : IsInvariant G h) (x : X) :
    majorityOrbitDissent (orbitMeasure μG α) q f x ≤
        ∫ z, q z * {w : X | f w = h w}.indicator (1 : X → ℝ) z ∂orbitMeasure μG α x ∧
      ∫ z, q z * {w : X | f w = h w}.indicator (1 : X → ℝ) z ∂orbitMeasure μG α x ≤
        orbitDensity (orbitMeasure μG α) q x - majorityOrbitDissent (orbitMeasure μG α) q f x := by
  classical
  have hh_inv' : ∀ g z, h (g • z) = h z := isInvariant_iff.1 hh_inv
  have hdiag_eq : MeasurableSet {p : Y × Y | p.1 = p.2} := isOpen_discrete _ |>.measurableSet
  have hset_eq : MeasurableSet {z : X | f z = h z} := hdiag_eq.preimage (hf.prodMk hh_meas)
  have hset_ne : MeasurableSet {z : X | f z ≠ h z} := hset_eq.compl
  have hother : ∃ y' : Y, y' ≠ h x ∧ ∀ u : Y, u = h x ↔ u ≠ y' := by
    obtain ⟨a, b, hab, huniv⟩ := Finset.card_eq_two.1 (Finset.card_univ.trans hcard)
    have hmem : h x ∈ ({a, b} : Finset Y) := huniv ▸ Finset.mem_univ (h x)
    rcases Finset.mem_insert.1 hmem with rfl | hx_b
    · refine ⟨b, hab.symm, fun u ↦ ?_⟩
      have hu : u = h x ∨ u = b := by
        simpa using (huniv ▸ Finset.mem_univ u : u ∈ ({h x, b} : Finset Y))
      rcases hu with rfl | rfl
      · simp [hab]
      · simp [hab.symm]
    · have hxb : h x = b := Finset.mem_singleton.1 hx_b
      rw [hxb]
      refine ⟨a, hab, fun u ↦ ?_⟩
      have hu : u = a ∨ u = b := by
        simpa using (huniv ▸ Finset.mem_univ u : u ∈ ({a, b} : Finset Y))
      rcases hu with rfl | rfl
      · simp [hab]
      · simp [hab.symm]
  obtain ⟨y', _, hiff⟩ := hother
  have hset_y' : MeasurableSet {w : X | f w ≠ y'} :=
    hdiag_eq.compl.preimage (hf.prodMk measurable_const)
  have hm_eq : Measurable fun z ↦ q z * {w : X | f w = h w}.indicator (1 : X → ℝ) z :=
    hq_meas.mul (measurable_const.indicator hset_eq)
  have hm_ne : Measurable fun z ↦ q z * {w : X | f w ≠ h w}.indicator (1 : X → ℝ) z :=
    hq_meas.mul (measurable_const.indicator hset_ne)
  have hm_y' : Measurable fun z ↦ q z * {w : X | f w ≠ y'}.indicator (1 : X → ℝ) z :=
    hq_meas.mul (measurable_const.indicator hset_y')
  have hacc_eq_y' : ∫ z, q z * {w : X | f w = h w}.indicator (1 : X → ℝ) z ∂orbitMeasure μG α x =
      ∫ z, q z * {w : X | f w ≠ y'}.indicator (1 : X → ℝ) z ∂orbitMeasure μG α x := by
    rw [integral_orbitMeasure_real (hdec.measurable_smul_left x) (hdec.measurable_weight_apply x)
        (hdec.weight_nonneg x) hm_eq.aestronglyMeasurable,
      integral_orbitMeasure_real (hdec.measurable_smul_left x) (hdec.measurable_weight_apply x)
        (hdec.weight_nonneg x) hm_y'.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    have hfg_iff := hiff (f (g • x))
    have hhx : h (g • x) = h x := hh_inv' g x
    by_cases hfg : f (g • x) = h x
    · have hny' : f (g • x) ≠ y' := hfg_iff.1 hfg
      have ind1 : {w : X | f w = h w}.indicator (1 : X → ℝ) (g • x) = 1 := by
        simp [Set.indicator, hhx, hfg]
      have ind2 : {w : X | f w ≠ y'}.indicator (1 : X → ℝ) (g • x) = 1 := by
        simp [Set.indicator, hny']
      dsimp only
      rw [ind1, ind2]
    · have hy' : f (g • x) = y' := by
        by_contra hne
        exact hfg (hfg_iff.2 hne)
      have ind1 : {w : X | f w = h w}.indicator (1 : X → ℝ) (g • x) = 0 := by
        simp [Set.indicator, hhx, hfg]
      have ind2 : {w : X | f w ≠ y'}.indicator (1 : X → ℝ) (g • x) = 0 := by
        simp [Set.indicator, hy']
      dsimp only
      rw [ind1, ind2]
  have hsum : (∫ z, q z * {w : X | f w = h w}.indicator (1 : X → ℝ) z ∂orbitMeasure μG α x) +
      (∫ z, q z * {w : X | f w ≠ h w}.indicator (1 : X → ℝ) z ∂orbitMeasure μG α x) =
      orbitDensity (orbitMeasure μG α) q x := by
    have hi1 : Integrable (fun z ↦ q z * {w : X | f w = h w}.indicator (1 : X → ℝ) z)
        (orbitMeasure μG α x) :=
      (hq_int x).mono hm_eq.aestronglyMeasurable
        (ae_of_all _ fun z ↦ by by_cases hz : f z = h z <;> simp [hz])
    have hi2 : Integrable (fun z ↦ q z * {w : X | f w ≠ h w}.indicator (1 : X → ℝ) z)
        (orbitMeasure μG α x) :=
      (hq_int x).mono hm_ne.aestronglyMeasurable
        (ae_of_all _ fun z ↦ by by_cases hz : f z = h z <;> simp [hz])
    rw [← integral_add hi1 hi2, orbitDensity_def]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    by_cases hz : f z = h z <;> simp [hz]
  constructor
  · rw [hacc_eq_y']
    exact majorityOrbitDissent_le (orbitMeasure μG α) q f x y'
  · have herr_ge : majorityOrbitDissent (orbitMeasure μG α) q f x ≤
        ∫ z, q z * {w : X | f w ≠ h w}.indicator (1 : X → ℝ) z ∂orbitMeasure μG α x := by
      have hset_hx : MeasurableSet {w : X | f w ≠ h x} :=
        hdiag_eq.compl.preimage (hf.prodMk measurable_const)
      have hm_hx : Measurable fun z ↦ q z * {w : X | f w ≠ h x}.indicator (1 : X → ℝ) z :=
        hq_meas.mul (measurable_const.indicator hset_hx)
      exact majorityOrbitDissent_le_orbitErr hdec hh_inv x
        hm_ne.aestronglyMeasurable hm_hx.aestronglyMeasurable
    linarith

end InvariantClassification

/-! ### Invariant regression lower bound (`thm:invreg`, Section 3.4) -/

section InvariantRegression

/-- Orbit bias-variance decomposition in a real inner product space: for any constant vector
`c : E` on the orbit of `x`,
`∫_{Gx} q(z) ‖c - f(z)‖² dz = p(Gx) ‖c - 𝔼_{Gx}[f]‖² + p(Gx) 𝕍_{Gx}[f]`. -/
theorem integral_orbitMeasure_norm_sub_sq_eq
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (orb : X → Measure X) {q : X → ℝ} (hq_nn : ∀ z, 0 ≤ q z) {x : X}
    (hq_int : Integrable q (orb x))
    {f : X → E} (hf_int : Integrable (fun z ↦ q z • f z) (orb x))
    (hf2_int : Integrable (fun z ↦ q z * ‖f z‖ ^ 2) (orb x)) (c : E) :
    ∫ z, q z * ‖c - f z‖ ^ 2 ∂orb x =
      orbitDensity orb q x * ‖c - orbitMean orb q f x‖ ^ 2 +
        orbitDensity orb q x * orbitVariance orb q f x := by
  set P := orbitDensity orb q x
  set m := orbitMean orb q f x
  have hP_def : ∫ z, q z ∂orb x = P := (orbitDensity_def orb q x).symm
  have hm_def : m = P⁻¹ • ∫ z, q z • f z ∂orb x := orbitMean_def orb q f x
  have hP_nn : 0 ≤ P := orbitDensity_nonneg orb hq_nn x
  rcases hP_nn.eq_or_lt with hP0 | hP_pos
  · have hq0 : ∫ z, q z ∂orb x = 0 := hP_def.trans hP0.symm
    have hq_ae : q =ᵐ[orb x] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun z ↦ hq_nn z) hq_int).1 hq0
    have hlhs : ∫ z, q z * ‖c - f z‖ ^ 2 ∂orb x = 0 := by
      refine integral_eq_zero_of_ae (hq_ae.mono fun z hz ↦ ?_)
      simp [hz]
    rw [hlhs, ← hP0]
    ring
  · have hP_ne : P ≠ 0 := hP_pos.ne'
    have hvar_eq : P * orbitVariance orb q f x = ∫ z, q z * ‖m - f z‖ ^ 2 ∂orb x := by
      rw [orbitVariance_def, show orbitDensity orb q x = P from rfl,
        show orbitMean orb q f x = m from rfl, ← mul_assoc, mul_inv_cancel₀ hP_ne, one_mul]
    have hmean_eq : ∫ z, q z • (m - f z) ∂orb x = 0 := by
      have hm_int : Integrable (fun z ↦ q z • m) (orb x) := hq_int.smul_const m
      have hsub : (fun z ↦ q z • (m - f z)) = fun z ↦ q z • m - q z • f z := by
        ext z; exact smul_sub (q z) m (f z)
      rw [hsub, integral_sub hm_int hf_int, integral_smul_const, hP_def, hm_def,
        smul_smul, mul_inv_cancel₀ hP_ne, one_smul, sub_self]
    have hsub_int : Integrable (fun z ↦ q z • (m - f z)) (orb x) :=
      ((hq_int.smul_const m).sub hf_int).congr
        (ae_of_all _ fun z ↦ (smul_sub (q z) m (f z)).symm)
    have hcross_int : Integrable (fun z ↦ 2 * ⟪c - m, q z • (m - f z)⟫) (orb x) :=
      ((innerSL ℝ (c - m)).integrable_comp hsub_int).const_mul 2
    have hcross_zero : ∫ z, 2 * ⟪c - m, q z • (m - f z)⟫ ∂orb x = 0 := by
      rw [integral_const_mul]
      have hcomm := (innerSL ℝ (c - m)).integral_comp_comm hsub_int
      dsimp only [innerSL_apply_apply] at hcomm
      rw [hcomm, hmean_eq, inner_zero_right, mul_zero]
    have h1_int : Integrable (fun z ↦ q z * ‖c - m‖ ^ 2) (orb x) := hq_int.mul_const _
    have h2_int : Integrable (fun z ↦ q z * ‖m - f z‖ ^ 2) (orb x) := by
      have hdom : ∀ z, ‖q z * ‖m - f z‖ ^ 2‖ ≤ 2 * ‖m‖ ^ 2 * q z + 2 * (q z * ‖f z‖ ^ 2) := by
        intro z
        have htri : ‖m - f z‖ ^ 2 ≤ 2 * ‖m‖ ^ 2 + 2 * ‖f z‖ ^ 2 := by
          have := norm_sub_le m (f z)
          have hsq : (‖m‖ + ‖f z‖) ^ 2 ≤ 2 * ‖m‖ ^ 2 + 2 * ‖f z‖ ^ 2 := by
            nlinarith [sq_nonneg (‖m‖ - ‖f z‖)]
          exact (pow_le_pow_left₀ (norm_nonneg _) this 2).trans hsq
        rw [Real.norm_of_nonneg (mul_nonneg (hq_nn z) (sq_nonneg _))]
        nlinarith [hq_nn z]
      have hmeas : AEStronglyMeasurable (fun z ↦ q z * ‖m - f z‖ ^ 2) (orb x) := by
        have : (fun z ↦ q z * ‖m - f z‖ ^ 2) =
            fun z ↦ q z * ‖m‖ ^ 2 - 2 * ⟪m, q z • f z⟫ + q z * ‖f z‖ ^ 2 := by
          ext z
          rw [norm_sub_sq_real, inner_smul_right]
          ring
        rw [this]
        exact ((hq_int.mul_const _).aestronglyMeasurable.sub
          (((innerSL ℝ m).integrable_comp hf_int).const_mul 2).aestronglyMeasurable).add
            hf2_int.aestronglyMeasurable
      exact ((hq_int.const_mul (2 * ‖m‖ ^ 2)).add (hf2_int.const_mul 2)).mono' hmeas
        (ae_of_all _ hdom)
    have h1c_int : Integrable
        (fun z ↦ q z * ‖c - m‖ ^ 2 + 2 * ⟪c - m, q z • (m - f z)⟫) (orb x) :=
      h1_int.add hcross_int
    have hexpand : (fun z ↦ q z * ‖c - f z‖ ^ 2) =
        fun z ↦ (q z * ‖c - m‖ ^ 2 + 2 * ⟪c - m, q z • (m - f z)⟫) + q z * ‖m - f z‖ ^ 2 := by
      ext z
      have hsplit : c - f z = (c - m) + (m - f z) := by abel
      rw [hsplit, norm_add_sq_real, inner_smul_right]
      ring
    rw [hexpand, integral_add h1c_int h2_int, integral_add h1_int hcross_int,
      hcross_zero, add_zero, integral_mul_const, hP_def, ← hvar_eq]

/-- **Wang et al. Theorem 4.8 (`thm:invreg`, Section 3.4)**: For any `G`-invariant regression
predictor `h : X → E`, `errReg (μX.withDensity q) f h ≥ ∫_{x ∈ F} p(Gx) 𝕍_{Gx}[f] dν(x)`. -/
theorem errReg_withDensity_ge_integral_orbitVariance
    {G X E : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {F : Set X} {μX ν : Measure X} {μG : Measure G} [SFinite μG] {α : X → G → ℝ}
    (hdec : IsOrbitDecomposition G F μX ν μG α)
    {q : X → ℝ} (hq_meas : Measurable q) (hq_nn : ∀ x, 0 ≤ q x)
    {f h : X → E} (hf_meas : Measurable f) (hh_meas : Measurable h) (hh_inv : IsInvariant G h)
    (hf_int : ∀ x, Integrable (fun z ↦ q z • f z) (orbitMeasure μG α x))
    (hf2_int : ∀ x, Integrable (fun z ↦ q z * ‖f z‖ ^ 2) (orbitMeasure μG α x))
    (hq_orb_int : ∀ x, Integrable q (orbitMeasure μG α x))
    (herr_int : Integrable (fun x ↦ q x * ‖h x - f x‖ ^ 2) μX) :
    ∫ x in F, orbitDensity (orbitMeasure μG α) q x *
        orbitVariance (orbitMeasure μG α) q f x ∂ν ≤
      errReg (μX.withDensity fun x ↦ ENNReal.ofReal (q x)) f h := by
  have hh_inv' : ∀ g z, h (g • z) = h z := isInvariant_iff.1 hh_inv
  have hmeas_orb : Measurable (orbitMeasure μG α) := hdec.measurable_orbitMeasure
  have herr_eq : errReg (μX.withDensity fun x ↦ ENNReal.ofReal (q x)) f h =
      ∫ x, q x * ‖h x - f x‖ ^ 2 ∂μX := by
    rw [errReg_def, integral_withDensity_eq_integral_toReal_smul hq_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [ENNReal.toReal_ofReal (hq_nn x)]
  rw [herr_eq, hdec.integral_eq hmeas_orb.aemeasurable herr_int]
  have horb_int : IntegrableOn
      (fun x ↦ ∫ z, q z * ‖h z - f z‖ ^ 2 ∂orbitMeasure μG α x) F ν :=
    hdec.integrable_orbitIntegral hmeas_orb herr_int
  have horb_const : ∀ x : X,
      ∫ z, q z * ‖h z - f z‖ ^ 2 ∂orbitMeasure μG α x =
        ∫ z, q z * ‖h x - f z‖ ^ 2 ∂orbitMeasure μG α x := by
    intro x
    have hm1 : Measurable fun z ↦ q z * ‖h z - f z‖ ^ 2 :=
      hq_meas.mul ((hh_meas.sub hf_meas).norm.pow_const 2)
    have hm2 : Measurable fun z ↦ q z * ‖h x - f z‖ ^ 2 :=
      hq_meas.mul ((measurable_const.sub hf_meas).norm.pow_const 2)
    rw [integral_orbitMeasure_real (hdec.measurable_smul_left x) (hdec.measurable_weight_apply x)
        (hdec.weight_nonneg x) hm1.aestronglyMeasurable,
      integral_orbitMeasure_real (hdec.measurable_smul_left x) (hdec.measurable_weight_apply x)
        (hdec.weight_nonneg x) hm2.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    simp [hh_inv' g x]
  have hle_pt : ∀ x : X,
      orbitDensity (orbitMeasure μG α) q x * orbitVariance (orbitMeasure μG α) q f x ≤
        ∫ z, q z * ‖h z - f z‖ ^ 2 ∂orbitMeasure μG α x := by
    intro x
    rw [horb_const x,
      integral_orbitMeasure_norm_sub_sq_eq (orbitMeasure μG α) hq_nn (hq_orb_int x)
        (hf_int x) (hf2_int x) (h x)]
    have h0 : 0 ≤ orbitDensity (orbitMeasure μG α) q x *
        ‖h x - orbitMean (orbitMeasure μG α) q f x‖ ^ 2 :=
      mul_nonneg (orbitDensity_nonneg _ hq_nn x) (sq_nonneg _)
    linarith
  have hvar_meas : Measurable fun x ↦
      orbitDensity (orbitMeasure μG α) q x * orbitVariance (orbitMeasure μG α) q f x :=
    (hdec.measurable_orbitDensity hq_meas).mul (hdec.measurable_orbitVariance hq_meas hf_meas)
  have hvar_int : IntegrableOn
      (fun x ↦ orbitDensity (orbitMeasure μG α) q x *
        orbitVariance (orbitMeasure μG α) q f x) F ν := by
    refine horb_int.mono' hvar_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have h0 : 0 ≤ orbitDensity (orbitMeasure μG α) q x *
        orbitVariance (orbitMeasure μG α) q f x :=
      mul_nonneg (orbitDensity_nonneg _ hq_nn x) (orbitVariance_nonneg _ hq_nn f x)
    rw [Real.norm_of_nonneg h0]
    exact hle_pt x
  exact integral_mono_ae hvar_int horb_int (ae_of_all _ hle_pt)

/-- `orbitMean` is `G`-invariant under any `IsOrbitDecomposition` on a measurable group `G`. -/
theorem isInvariant_orbitMean
    {G X E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [MeasurableSpace X] [MulAction G X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Set X} {μX ν : Measure X} {μG : Measure G} {α : X → G → ℝ}
    (hdec : IsOrbitDecomposition G F μX ν μG α) (q : X → ℝ) (f : X → E) :
    IsInvariant G (orbitMean (orbitMeasure μG α) q f) := by
  rw [isInvariant_iff]
  intro g x
  have horb := hdec.orbitMeasure_smul g x
  simp only [orbitMean_def, orbitDensity_def, horb]

/-- `orbitMean` achieves the exact lower bound `∫_{x ∈ F} p(Gx) 𝕍_{Gx}[f] dν(x)` in `thm:invreg`
(`eq:specialcase` in Section 5.2). -/
theorem errReg_withDensity_orbitMean_eq
    {G X E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [MeasurableSpace X] [MulAction G X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {F : Set X} {μX ν : Measure X} {μG : Measure G} [SFinite μG] {α : X → G → ℝ}
    (hdec : IsOrbitDecomposition G F μX ν μG α)
    {q : X → ℝ} (hq_meas : Measurable q) (hq_nn : ∀ x, 0 ≤ q x)
    {f : X → E} (hf_meas : Measurable f)
    (hf_int : ∀ x, Integrable (fun z ↦ q z • f z) (orbitMeasure μG α x))
    (hf2_int : ∀ x, Integrable (fun z ↦ q z * ‖f z‖ ^ 2) (orbitMeasure μG α x))
    (hq_orb_int : ∀ x, Integrable q (orbitMeasure μG α x))
    (herr_int : Integrable
      (fun x ↦ q x * ‖orbitMean (orbitMeasure μG α) q f x - f x‖ ^ 2) μX) :
    errReg (μX.withDensity fun x ↦ ENNReal.ofReal (q x)) f
        (orbitMean (orbitMeasure μG α) q f) =
      ∫ x in F, orbitDensity (orbitMeasure μG α) q x *
        orbitVariance (orbitMeasure μG α) q f x ∂ν := by
  have hmeas_orb : Measurable (orbitMeasure μG α) := hdec.measurable_orbitMeasure
  have hh_inv : ∀ g z, orbitMean (orbitMeasure μG α) q f (g • z) =
      orbitMean (orbitMeasure μG α) q f z :=
    isInvariant_iff.1 (isInvariant_orbitMean hdec q f)
  have hmean_meas : Measurable (orbitMean (orbitMeasure μG α) q f) :=
    hdec.measurable_orbitMean hq_meas hf_meas
  have herr_eq : errReg (μX.withDensity fun x ↦ ENNReal.ofReal (q x)) f
      (orbitMean (orbitMeasure μG α) q f) =
      ∫ x, q x * ‖orbitMean (orbitMeasure μG α) q f x - f x‖ ^ 2 ∂μX := by
    rw [errReg_def, integral_withDensity_eq_integral_toReal_smul hq_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [ENNReal.toReal_ofReal (hq_nn x)]
  rw [herr_eq, hdec.integral_eq hmeas_orb.aemeasurable herr_int]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hm1 : Measurable fun z ↦ q z * ‖orbitMean (orbitMeasure μG α) q f z - f z‖ ^ 2 :=
    hq_meas.mul ((hmean_meas.sub hf_meas).norm.pow_const 2)
  have hm2 : Measurable fun z ↦ q z * ‖orbitMean (orbitMeasure μG α) q f x - f z‖ ^ 2 :=
    hq_meas.mul ((measurable_const.sub hf_meas).norm.pow_const 2)
  rw [integral_orbitMeasure_real (hdec.measurable_smul_left x) (hdec.measurable_weight_apply x)
      (hdec.weight_nonneg x) hm1.aestronglyMeasurable]
  have hconst : (fun g : G ↦
      q (g • x) * ‖orbitMean (orbitMeasure μG α) q f (g • x) - f (g • x)‖ ^ 2 * α x g) =
      fun g : G ↦
        q (g • x) * ‖orbitMean (orbitMeasure μG α) q f x - f (g • x)‖ ^ 2 * α x g := by
    ext g
    rw [hh_inv g x]
  rw [hconst, ← integral_orbitMeasure_real (hdec.measurable_smul_left x)
      (hdec.measurable_weight_apply x) (hdec.weight_nonneg x) hm2.aestronglyMeasurable,
    integral_orbitMeasure_norm_sub_sq_eq (orbitMeasure μG α) hq_nn (hq_orb_int x)
      (hf_int x) (hf2_int x) (orbitMean (orbitMeasure μG α) q f x)]
  simp

end InvariantRegression

/-! ### Equivariant regression lower bound (`thm:equivareg`, Section 3.4) -/

section EquivariantRegression

private theorem adjoint_mul_clm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (A B : E →L[ℝ] E) :
    (A * B).adjoint = B.adjoint * A.adjoint := by
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
    ← ContinuousLinearMap.mul_def]

/-- Normalization identity `∫_G q(gx) dg = Id` when the equivariant orbit Gram operator `Q_{Gx}`
is invertible (`main.tex:305`). -/
theorem integral_equivariantOrbitWeight_eq_id
    {G X E : Type*} [Group G] [MeasurableSpace G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {μG : Measure G} {ρY : G →* (E →L[ℝ] E)} {p : X → ℝ} {α : X → G → ℝ} {x : X}
    (hint : Integrable (fun g ↦ (p (g • x) * α x g) • ((ρY g).adjoint * ρY g)) μG)
    (hunit : IsUnit (equivariantOrbitGram μG ρY p α x)) :
    ∫ g, equivariantOrbitWeight μG ρY p α x g ∂μG = ContinuousLinearMap.id ℝ E := by
  let L : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (Ring.inverse (equivariantOrbitGram μG ρY p α x))
  have hfun : (fun g ↦ equivariantOrbitWeight μG ρY p α x g) =
      fun g ↦ L ((p (g • x) * α x g) • ((ρY g).adjoint * ρY g)) := by
    ext g v
    rw [equivariantOrbitWeight_def]
    rfl
  rw [hfun, L.integral_comp_comm hint, ← equivariantOrbitGram_def]
  change Ring.inverse (equivariantOrbitGram μG ρY p α x) * equivariantOrbitGram μG ρY p α x = 1
  exact Ring.inverse_mul_cancel _ hunit

/-- If `f` is `ρY`-equivariant, then `ρY(g⁻¹)(f(g • x)) = f(x)` is constant along the orbit of `x`,
and `equivariantOrbitMean` equals `f x` whenever `Q_{Gx}` is invertible (`main.tex:312-315`). -/
theorem equivariantOrbitMean_of_isRepEquivariant
    {G X E : Type*} [Group G] [MeasurableSpace G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {μG : Measure G} {ρY : G →* (E →L[ℝ] E)} {p : X → ℝ} {α : X → G → ℝ} {f : X → E} {x : X}
    (hf : IsRepEquivariant ρY f)
    (hint : Integrable (fun g ↦ (p (g • x) * α x g) • ((ρY g).adjoint * ρY g)) μG)
    (hunit : IsUnit (equivariantOrbitGram μG ρY p α x)) :
    (∀ g : G, ρY g⁻¹ (f (g • x)) = f x) ∧
      equivariantOrbitMean μG ρY p α f x = f x := by
  have hf' : ∀ g z, f (g • z) = ρY g (f z) := isRepEquivariant_iff.1 hf
  have hconst : ∀ g : G, ρY g⁻¹ (f (g • x)) = f x := fun g ↦ by
    rw [hf' g x]
    change (ρY g⁻¹ * ρY g) (f x) = f x
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  refine ⟨hconst, ?_⟩
  rw [equivariantOrbitMean_def]
  simp_rw [hconst]
  let ev : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (f x)
  have hw_int : Integrable (equivariantOrbitWeight μG ρY p α x) μG := by
    let L : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
      ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (Ring.inverse (equivariantOrbitGram μG ρY p α x))
    have hfun : equivariantOrbitWeight μG ρY p α x =
        fun g ↦ L ((p (g • x) * α x g) • ((ρY g).adjoint * ρY g)) := by
      ext g v
      rw [equivariantOrbitWeight_def]
      rfl
    rw [hfun]
    exact L.integrable_comp hint
  have hrew : (fun g ↦ equivariantOrbitWeight μG ρY p α x g (f x)) =
      fun g ↦ ev (equivariantOrbitWeight μG ρY p α x g) := rfl
  rw [hrew, ev.integral_comp_comm hw_int]
  simp [ev, integral_equivariantOrbitWeight_eq_id hint hunit]

/-- Normal equation `Q_{Gx} (ℰ_G[f, x]) = ∫_G p(gx) α(x, g) ρ_Y(g)† f(gx) dg` when `Q_{Gx}` is
invertible. -/
theorem equivariantOrbitGram_apply_mean
    {G X E : Type*} [Group G] [MeasurableSpace G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {μG : Measure G} {ρY : G →* (E →L[ℝ] E)} {p : X → ℝ} {α : X → G → ℝ} {f : X → E} {x : X}
    (hint : Integrable (fun g ↦ (p (g • x) * α x g) • (ρY g).adjoint (f (g • x))) μG)
    (hunit : IsUnit (equivariantOrbitGram μG ρY p α x)) :
    equivariantOrbitGram μG ρY p α x (equivariantOrbitMean μG ρY p α f x) =
      ∫ g, (p (g • x) * α x g) • (ρY g).adjoint (f (g • x)) ∂μG := by
  set Q := equivariantOrbitGram μG ρY p α x
  have hsimp : ∀ g : G, equivariantOrbitWeight μG ρY p α x g (ρY g⁻¹ (f (g • x))) =
      (Ring.inverse Q) ((p (g • x) * α x g) • (ρY g).adjoint (f (g • x))) := fun g ↦ by
    rw [equivariantOrbitWeight_def, show equivariantOrbitGram μG ρY p α x = Q from rfl,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      FunLike.coe_smul, Pi.smul_apply]
    congr 2
    change ((ρY g).adjoint * (ρY g * ρY g⁻¹)) (f (g • x)) = (ρY g).adjoint (f (g • x))
    rw [← map_mul, mul_inv_cancel, map_one, mul_one]
  rw [equivariantOrbitMean_def]
  simp_rw [hsimp]
  rw [(Ring.inverse Q).integral_comp_comm hint]
  change (Q * Ring.inverse Q) (∫ g, (p (g • x) * α x g) • (ρY g).adjoint (f (g • x)) ∂μG) = _
  rw [Ring.mul_inverse_cancel Q hunit]
  rfl

/-- Stabilizer invariance of `ℰ_G[f, x]`: for any `k : G` fixing `x` (`k • x = x`), if `α(x, ·)`
and `μG` are right-invariant under `k`, then `ρY k (ℰ_G[f, x]) = ℰ_G[f, x]`. -/
theorem equivariantOrbitMean_stabilizer_fixed
    {G X E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {μG : Measure G} [μG.IsMulRightInvariant]
    {ρY : G →* (E →L[ℝ] E)} {p : X → ℝ} {α : X → G → ℝ} {f : X → E} {x : X}
    {k : G} (hk : k • x = x) (hα : ∀ g : G, α x (g * k) = α x g)
    (hQ_int : Integrable (fun g ↦ (p (g • x) * α x g) • ((ρY g).adjoint * ρY g)) μG)
    (hv_int : Integrable (fun g ↦ (p (g • x) * α x g) • (ρY g).adjoint (f (g • x))) μG)
    (hunit : IsUnit (equivariantOrbitGram μG ρY p α x)) :
    ρY k (equivariantOrbitMean μG ρY p α f x) = equivariantOrbitMean μG ρY p α f x := by
  set Q := equivariantOrbitGram μG ρY p α x
  set m := equivariantOrbitMean μG ρY p α f x
  set v := ∫ g, (p (g • x) * α x g) • (ρY g).adjoint (f (g • x)) ∂μG
  have hQm : Q m = v := equivariantOrbitGram_apply_mean hv_int hunit
  have hQ_conj : (ρY k).adjoint * Q * ρY k = Q := by
    let T : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
      (ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (ρY k).adjoint).comp
        ((ContinuousLinearMap.mul ℝ (E →L[ℝ] E)).flip (ρY k))
    have hT : (ρY k).adjoint * Q * ρY k = T Q := rfl
    rw [hT]
    dsimp only [Q]
    rw [equivariantOrbitGram_def, (T.integral_comp_comm hQ_int).symm]
    symm
    rw [← integral_mul_right_eq_self _ k]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    have hgk : (g * k) • x = g • x := by rw [mul_smul, hk]
    dsimp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply']
    rw [hgk, hα g, map_mul, adjoint_mul_clm]
    ext w
    simp
  have hv_conj : (ρY k).adjoint v = v := by
    dsimp only [v]
    rw [((ρY k).adjoint.integral_comp_comm hv_int).symm]
    symm
    rw [← integral_mul_right_eq_self _ k]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    dsimp only
    have hgk : (g * k) • x = g • x := by rw [mul_smul, hk]
    rw [hgk, hα g, map_mul, adjoint_mul_clm]
    simp
  have heq_adj : (ρY k).adjoint (Q (ρY k m)) = (ρY k).adjoint (Q m) := by
    calc (ρY k).adjoint (Q (ρY k m))
        = ((ρY k).adjoint * Q * ρY k) m := rfl
      _ = Q m := by rw [hQ_conj]
      _ = v := hQm
      _ = (ρY k).adjoint v := hv_conj.symm
      _ = (ρY k).adjoint (Q m) := by rw [hQm]
  have hQ_eq : Q (ρY k m) = Q m := by
    have hinj : ∀ u : E, (ρY k⁻¹).adjoint ((ρY k).adjoint u) = u := fun u ↦ by
      change ((ρY k⁻¹).adjoint * (ρY k).adjoint) u = u
      rw [← adjoint_mul_clm, ← map_mul, mul_inv_cancel, map_one]
      change (ContinuousLinearMap.id ℝ E).adjoint u = u
      rw [ContinuousLinearMap.adjoint_id]
      rfl
    simpa [hinj] using congrArg (ρY k⁻¹).adjoint heq_adj
  calc ρY k m = (Ring.inverse Q * Q) (ρY k m) := by rw [Ring.inverse_mul_cancel Q hunit]; rfl
    _ = Ring.inverse Q (Q m) := by change Ring.inverse Q (Q (ρY k m)) = _; rw [hQ_eq]
    _ = (Ring.inverse Q * Q) m := rfl
    _ = m := by rw [Ring.inverse_mul_cancel Q hunit]; rfl

/-- Orbit Pythagorean decomposition for equivariant regression (`thm:equivareg`): for any vector
`c : E` (in particular `c = h x` when `h` is `ρY`-equivariant), if `Q_{Gx}` is invertible or
`p(gx) α(x, g) = 0` a.e., then `c₀ = ℰ_G[f, x]` minimizes
`∫_G p(gx) ‖f(gx) - ρ_Y(g) c‖² α(x, g) dg`. -/
theorem equivariantOrbit_pythagorean
    {G X E : Type*} [Group G] [MeasurableSpace G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {μG : Measure G} {ρY : G →* (E →L[ℝ] E)} {p : X → ℝ} {α : X → G → ℝ} {f : X → E} {x : X}
    (hQ_int : Integrable (fun g ↦ (p (g • x) * α x g) • ((ρY g).adjoint * ρY g)) μG)
    (hv_int : Integrable (fun g ↦ (p (g • x) * α x g) • (ρY g).adjoint (f (g • x))) μG)
    (hf2_int : Integrable (fun g ↦ p (g • x) * ‖f (g • x)‖ ^ 2 * α x g) μG)
    (hreg : IsUnit (equivariantOrbitGram μG ρY p α x) ∨
      (fun g ↦ p (g • x) * α x g) =ᵐ[μG] 0) (c : E) :
    ∫ g, p (g • x) * ‖f (g • x) - ρY g (equivariantOrbitMean μG ρY p α f x)‖ ^ 2 * α x g ∂μG +
      ∫ g, p (g • x) * ‖ρY g (equivariantOrbitMean μG ρY p α f x - c)‖ ^ 2 * α x g ∂μG =
      ∫ g, p (g • x) * ‖f (g • x) - ρY g c‖ ^ 2 * α x g ∂μG := by
  set m := equivariantOrbitMean μG ρY p α f x
  rcases hreg with hunit | hzero
  · set Q := equivariantOrbitGram μG ρY p α x
    have hQm : Q m = ∫ g, (p (g • x) * α x g) • (ρY g).adjoint (f (g • x)) ∂μG :=
      equivariantOrbitGram_apply_mean hv_int hunit
    have hQuad_int : ∀ u : E, Integrable (fun g ↦ p (g • x) * ‖ρY g u‖ ^ 2 * α x g) μG := by
      intro u
      let φ : (E →L[ℝ] E) →L[ℝ] ℝ :=
        (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ E u)
      have hrew : (fun g ↦ p (g • x) * ‖ρY g u‖ ^ 2 * α x g) =
          fun g ↦ φ ((p (g • x) * α x g) • ((ρY g).adjoint * ρY g)) := by
        ext g
        simp only [φ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
          FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.mul_def,
          innerSL_apply_apply, real_inner_smul_right,
          ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
        ring
      rw [hrew]
      exact φ.integrable_comp hQ_int
    have hCross_int : ∀ u w : E,
        Integrable (fun g ↦ (p (g • x) * α x g) * ⟪f (g • x) - ρY g u, ρY g w⟫) μG := by
      intro u w
      have hrew : (fun g ↦ (p (g • x) * α x g) * ⟪f (g • x) - ρY g u, ρY g w⟫) =
          fun g ↦ ⟪w, (p (g • x) * α x g) • (ρY g).adjoint (f (g • x))⟫ -
            ⟪w, ((p (g • x) * α x g) • ((ρY g).adjoint * ρY g)) u⟫ := by
        ext g
        simp only [inner_sub_left, ContinuousLinearMap.adjoint_inner_right,
          FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply, real_inner_smul_right]
        rw [real_inner_comm (f (g • x)) ((ρY g) w), real_inner_comm ((ρY g) u) ((ρY g) w)]
        ring
      rw [hrew]
      have hi1 : Integrable
          (fun g ↦ ⟪w, (p (g • x) * α x g) • (ρY g).adjoint (f (g • x))⟫) μG :=
        (innerSL ℝ w).integrable_comp hv_int
      let ev_u : (E →L[ℝ] E) →L[ℝ] ℝ := (innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ E u)
      have hi2 :
          Integrable (fun g ↦ ⟪w, ((p (g • x) * α x g) • ((ρY g).adjoint * ρY g)) u⟫) μG :=
        ev_u.integrable_comp hQ_int
      exact hi1.sub hi2
    have hCross_zero :
        ∫ g, 2 * ((p (g • x) * α x g) * ⟪f (g • x) - ρY g m, ρY g (m - c)⟫) ∂μG = 0 := by
      rw [integral_const_mul]
      have hrew : (fun g ↦ (p (g • x) * α x g) * ⟪f (g • x) - ρY g m, ρY g (m - c)⟫) =
          fun g ↦ ⟪m - c, (p (g • x) * α x g) • (ρY g).adjoint (f (g • x))⟫ -
            ⟪m - c, ((p (g • x) * α x g) • ((ρY g).adjoint * ρY g)) m⟫ := by
        ext g
        simp only [inner_sub_left, ContinuousLinearMap.adjoint_inner_right,
          FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply, real_inner_smul_right]
        rw [map_sub, inner_sub_right, inner_sub_right,
          real_inner_comm (f (g • x)) ((ρY g) m), real_inner_comm (f (g • x)) ((ρY g) c),
          real_inner_comm ((ρY g) c) ((ρY g) m)]
        ring
      let ev_m : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E m
      have hi1 :
          Integrable (fun g ↦ ⟪m - c, (p (g • x) * α x g) • (ρY g).adjoint (f (g • x))⟫) μG :=
        (innerSL ℝ (m - c)).integrable_comp hv_int
      have hi2 :
          Integrable (fun g ↦ ⟪m - c, ((p (g • x) * α x g) • ((ρY g).adjoint * ρY g)) m⟫) μG :=
        ((innerSL ℝ (m - c)).comp ev_m).integrable_comp hQ_int
      have hc1 := (innerSL ℝ (m - c)).integral_comp_comm hv_int
      have hc2 := ((innerSL ℝ (m - c)).comp ev_m).integral_comp_comm hQ_int
      dsimp only [ContinuousLinearMap.comp_apply, ev_m, ContinuousLinearMap.apply_apply,
        innerSL_apply_apply] at hc1 hc2
      rw [hrew, integral_sub hi1 hi2, hc1, hc2, ← equivariantOrbitGram_def]
      change 2 * (⟪m - c, ∫ g, (p (g • x) * α x g) • (ρY g).adjoint (f (g • x)) ∂μG⟫ -
        ⟪m - c, Q m⟫) = 0
      rw [hQm, sub_self, mul_zero]
    have hRes_int : ∀ u : E,
        Integrable (fun g ↦ p (g • x) * ‖f (g • x) - ρY g u‖ ^ 2 * α x g) μG := by
      intro u
      have hrew : (fun g ↦ p (g • x) * ‖f (g • x) - ρY g u‖ ^ 2 * α x g) =
          fun g ↦ p (g • x) * ‖f (g • x)‖ ^ 2 * α x g -
            2 * ⟪u, (p (g • x) * α x g) • (ρY g).adjoint (f (g • x))⟫ +
            p (g • x) * ‖ρY g u‖ ^ 2 * α x g := by
        ext g
        simp only [norm_sub_sq_real, ContinuousLinearMap.adjoint_inner_right,
          real_inner_smul_right]
        rw [real_inner_comm (f (g • x))]
        ring
      rw [hrew]
      exact (hf2_int.sub (((innerSL ℝ u).integrable_comp hv_int).const_mul 2)).add (hQuad_int u)
    have hRC_int : Integrable
        (fun g ↦ p (g • x) * ‖f (g • x) - ρY g m‖ ^ 2 * α x g +
          2 * ((p (g • x) * α x g) * ⟪f (g • x) - ρY g m, ρY g (m - c)⟫)) μG :=
      (hRes_int m).add ((hCross_int m (m - c)).const_mul 2)
    have hexpand : (fun g ↦ p (g • x) * ‖f (g • x) - ρY g c‖ ^ 2 * α x g) =
        fun g ↦ (p (g • x) * ‖f (g • x) - ρY g m‖ ^ 2 * α x g +
          2 * ((p (g • x) * α x g) * ⟪f (g • x) - ρY g m, ρY g (m - c)⟫)) +
          p (g • x) * ‖ρY g (m - c)‖ ^ 2 * α x g := by
      ext g
      have hsplit : f (g • x) - ρY g c = (f (g • x) - ρY g m) + ρY g (m - c) := by
        rw [map_sub]
        abel
      rw [hsplit, norm_add_sq_real]
      ring
    rw [hexpand, integral_add hRC_int (hQuad_int (m - c)),
      integral_add (hRes_int m) ((hCross_int m (m - c)).const_mul 2), hCross_zero, add_zero]
  · have hz1 : (fun g ↦ p (g • x) * ‖f (g • x) - ρY g m‖ ^ 2 * α x g) =ᵐ[μG] 0 :=
      hzero.mono fun g hg ↦ by
        dsimp only [Pi.zero_apply] at hg ⊢
        linear_combination hg * ‖f (g • x) - ρY g m‖ ^ 2
    have hz2 : (fun g ↦ p (g • x) * ‖ρY g (m - c)‖ ^ 2 * α x g) =ᵐ[μG] 0 :=
      hzero.mono fun g hg ↦ by
        dsimp only [Pi.zero_apply] at hg ⊢
        linear_combination hg * ‖ρY g (m - c)‖ ^ 2
    have hz3 : (fun g ↦ p (g • x) * ‖f (g • x) - ρY g c‖ ^ 2 * α x g) =ᵐ[μG] 0 :=
      hzero.mono fun g hg ↦ by
        dsimp only [Pi.zero_apply] at hg ⊢
        linear_combination hg * ‖f (g • x) - ρY g c‖ ^ 2
    rw [integral_eq_zero_of_ae hz1, integral_eq_zero_of_ae hz2, integral_eq_zero_of_ae hz3,
      add_zero]

/-- **Wang et al. Theorem 4.9 (`thm:equivareg`, Section 3.4)**: For any `ρY`-equivariant predictor
`h : X → E`, the regression error `errReg (μX.withDensity p) f h` is bounded below by
`∫_{x ∈ F} ∫_G p(gx) ‖f(gx) - ρ_Y(g) ℰ_G[f, x]‖² α(x, g) dg dν(x)`. -/
theorem errReg_withDensity_ge_equivariant_orbitBound
    {G X E : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : Set X} {μX ν : Measure X} {μG : Measure G} [SFinite μG] {α : X → G → ℝ}
    (hdec : IsOrbitDecomposition G F μX ν μG α)
    {ρY : G →* (E →L[ℝ] E)} {p : X → ℝ} (hp_meas : Measurable p) (hp_nn : ∀ x, 0 ≤ p x)
    {f h : X → E} (hf_meas : Measurable f) (hh_meas : Measurable h)
    (hh_eq : IsRepEquivariant ρY h)
    (hQ_int : ∀ x ∈ F, Integrable (fun g ↦ (p (g • x) * α x g) • ((ρY g).adjoint * ρY g)) μG)
    (hv_int : ∀ x ∈ F, Integrable (fun g ↦ (p (g • x) * α x g) • (ρY g).adjoint (f (g • x))) μG)
    (hf2_int : ∀ x ∈ F, Integrable (fun g ↦ p (g • x) * ‖f (g • x)‖ ^ 2 * α x g) μG)
    (hreg : ∀ x ∈ F, IsUnit (equivariantOrbitGram μG ρY p α x) ∨
      (fun g ↦ p (g • x) * α x g) =ᵐ[μG] 0)
    (hlb_int : IntegrableOn
      (fun x ↦ ∫ g, p (g • x) *
        ‖f (g • x) - ρY g (equivariantOrbitMean μG ρY p α f x)‖ ^ 2 * α x g ∂μG) F ν)
    (herr_int : Integrable (fun x ↦ p x * ‖h x - f x‖ ^ 2) μX) :
    ∫ x in F, (∫ g, p (g • x) *
        ‖f (g • x) - ρY g (equivariantOrbitMean μG ρY p α f x)‖ ^ 2 * α x g ∂μG) ∂ν ≤
      errReg (μX.withDensity fun x ↦ ENNReal.ofReal (p x)) f h := by
  have hh_eq' : ∀ g z, h (g • z) = ρY g (h z) := isRepEquivariant_iff.1 hh_eq
  have hmeas_orb : Measurable (orbitMeasure μG α) := hdec.measurable_orbitMeasure
  have herr_eq : errReg (μX.withDensity fun x ↦ ENNReal.ofReal (p x)) f h =
      ∫ x, p x * ‖h x - f x‖ ^ 2 ∂μX := by
    rw [errReg_def, integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [ENNReal.toReal_ofReal (hp_nn x)]
  rw [herr_eq, hdec.integral_eq hmeas_orb.aemeasurable herr_int]
  have horb_int : IntegrableOn
      (fun x ↦ ∫ z, p z * ‖h z - f z‖ ^ 2 ∂orbitMeasure μG α x) F ν :=
    hdec.integrable_orbitIntegral hmeas_orb herr_int
  have hae_F : ∀ᵐ x ∂ν.restrict F, x ∈ F := by
    rw [hdec.restrict_eq_self]
    exact mem_ae_iff.mpr hdec.null_compl
  refine integral_mono_ae hlb_int horb_int (hae_F.mono fun x hxF ↦ ?_)
  dsimp only
  have hm_err : Measurable fun z ↦ p z * ‖h z - f z‖ ^ 2 :=
    hp_meas.mul ((hh_meas.sub hf_meas).norm.pow_const 2)
  rw [integral_orbitMeasure_real (hdec.measurable_smul_left x) (hdec.measurable_weight_apply x)
      (hdec.weight_nonneg x) hm_err.aestronglyMeasurable]
  have hrew : (fun g : G ↦ p (g • x) * ‖h (g • x) - f (g • x)‖ ^ 2 * α x g) =
      fun g : G ↦ p (g • x) * ‖f (g • x) - ρY g (h x)‖ ^ 2 * α x g := by
    ext g
    rw [hh_eq' g x, norm_sub_rev]
  rw [hrew, ← equivariantOrbit_pythagorean
      (hQ_int x hxF) (hv_int x hxF) (hf2_int x hxF) (hreg x hxF) (h x)]
  have hnonneg : 0 ≤ ∫ g, p (g • x) *
      ‖ρY g (equivariantOrbitMean μG ρY p α f x - h x)‖ ^ 2 * α x g ∂μG :=
    integral_nonneg fun g ↦
      mul_nonneg (mul_nonneg (hp_nn _) (sq_nonneg _)) (hdec.weight_nonneg x g)
  linarith

end EquivariantRegression

/-! ### Evidential regression moments, Student-t marginal, and non-identifiability (Section 3.5) -/

section EvidentialMoments

/-- Under `σ² ∼ InvGamma(α, β)` (`α > 1`, `β > 0`), the expected variance `𝔼[σ²]` equals the
aleatoric uncertainty `β / (α - 1)` (`main.tex:343`). -/
theorem NormalInverseGammaPrior.integral_id_inverseGammaMeasure (m : NormalInverseGammaPrior) :
    ∫ s, s ∂TauCeti.Probability.inverseGammaMeasure m.α m.β = m.aleatoricUncertainty := by
  have hα0 : 0 < m.α := zero_lt_one.trans m.one_lt_α
  have hα1 : 0 < m.α - 1 := sub_pos.2 m.one_lt_α
  have hid : Measurable fun s : ℝ ↦ s := measurable_id'
  rw [TauCeti.Probability.inverseGammaMeasure_of_pos hα0 m.β_pos,
    integral_map measurable_inv.aemeasurable hid.aestronglyMeasurable]
  have hpow1 : (fun x : ℝ ↦ x⁻¹) = fun x : ℝ ↦ (x ^ (1 : ℕ))⁻¹ := by ext x; simp
  change ∫ x, x⁻¹ ∂ProbabilityTheory.gammaMeasure m.α m.β = m.aleatoricUncertainty
  rw [hpow1,
    TauCeti.Probability.integral_inv_pow_gammaMeasure m.β_pos 1 (by simpa using m.one_lt_α)]
  have hgamma : Real.Gamma m.α = (m.α - 1) * Real.Gamma (m.α - 1) := by
    have h := Real.Gamma_add_one hα1.ne'
    have hadd : m.α - 1 + 1 = m.α := sub_add_cancel m.α 1
    rw [hadd] at h
    exact h
  have hgamma_ne : Real.Gamma (m.α - 1) ≠ 0 := (Real.Gamma_pos_of_pos hα1).ne'
  rw [NormalInverseGammaPrior.aleatoricUncertainty_def, pow_one, Nat.cast_one, hgamma]
  field_simp

/-- Under `μ | σ² ∼ N(γ, σ² ν⁻¹)` and `σ² ∼ InvGamma(α, β)` with constant conditional mean `γ`,
the marginal variance `Var[μ] = 𝔼[σ² ν⁻¹]` equals the epistemic uncertainty
`β / (ν (α - 1))` (`main.tex:344`). -/
theorem NormalInverseGammaPrior.integral_epistemic_inverseGammaMeasure
    (m : NormalInverseGammaPrior) :
    ∫ s, s * m.ν⁻¹ ∂TauCeti.Probability.inverseGammaMeasure m.α m.β =
      m.epistemicUncertainty := by
  rw [integral_mul_const, m.integral_id_inverseGammaMeasure,
    NormalInverseGammaPrior.aleatoricUncertainty_def,
    NormalInverseGammaPrior.epistemicUncertainty_def]
  have hν : m.ν ≠ 0 := m.ν_pos.ne'
  have hα : m.α - 1 ≠ 0 := (sub_pos.2 m.one_lt_α).ne'
  field_simp

/-- Explicit closed-form formula for the Student-t predictive density `St(t; γ, σ, 2α)` matching
`eq:st` in Section 3.5 (`main.tex:336`). -/
theorem NormalInverseGammaPrior.studentTPDFReal_eq_formula
    (m : NormalInverseGammaPrior) (t : ℝ) :
    m.studentTPDFReal t =
      Real.Gamma ((2 * m.α + 1) / 2) /
          (√(Real.pi * (2 * m.α)) * m.studentTScale * Real.Gamma m.α) *
        (1 + ((t - m.γ) / m.studentTScale) ^ 2 / (2 * m.α)) ^ (-((2 * m.α + 1) / 2)) := by
  have h2α : 0 < 2 * m.α := by linarith [m.one_lt_α]
  have hhalf : 2 * m.α / 2 = m.α := by ring
  have hcomm : 2 * m.α * Real.pi = Real.pi * (2 * m.α) := mul_comm _ _
  rw [NormalInverseGammaPrior.studentTPDFReal_def, TauCeti.Probability.studentTPDFReal_of_pos h2α,
    hhalf, hcomm]
  ring

/-- **Normal-Inverse-Gamma Student-t marginalization (`main.tex:327-336`)**: Integrating the
conditional normal likelihood `y | σ² ∼ N(γ, σ² (1 + ν) / ν)` (obtained from `y | μ, σ² ∼ N(μ, σ²)`
and `μ | σ² ∼ N(γ, σ² ν⁻¹)`) against `σ² ∼ InvGamma(α, β)` yields the Student-t predictive density
`m.studentTPDFReal y`. -/
theorem NormalInverseGammaPrior.integral_marginal_eq_studentTPDFReal
    (m : NormalInverseGammaPrior) (y : ℝ) :
    ∫ s, ProbabilityTheory.gaussianPDFReal m.γ
        (Real.toNNReal (s * ((1 + m.ν) / m.ν))) y
      ∂TauCeti.Probability.inverseGammaMeasure m.α m.β =
      m.studentTPDFReal y := by
  have hα0 : 0 < m.α := zero_lt_one.trans m.one_lt_α
  have h1ν : 0 < 1 + m.ν := by linarith [m.ν_pos]
  set c : ℝ := (1 + m.ν) / m.ν
  have hc_pos : 0 < c := div_pos h1ν m.ν_pos
  have hc_ne : c ≠ 0 := hc_pos.ne'
  set D : ℝ := (y - m.γ) ^ 2 / (2 * c)
  have hD_nn : 0 ≤ D := div_nonneg (sq_nonneg _) (by positivity)
  set R : ℝ := m.β + D
  have hR_pos : 0 < R := add_pos_of_pos_of_nonneg m.β_pos hD_nn
  have hα_half : 0 < m.α + 1 / 2 := by linarith
  have hg_meas : Measurable fun s : ℝ ↦
      ProbabilityTheory.gaussianPDFReal m.γ (Real.toNNReal (s * c)) y := by
    unfold ProbabilityTheory.gaussianPDFReal
    fun_prop
  rw [TauCeti.Probability.inverseGammaMeasure_of_pos hα0 m.β_pos,
    integral_map measurable_inv.aemeasurable hg_meas.aestronglyMeasurable,
    TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hα0 m.β_pos]
  have hprob : ∫ x, (1 : ℝ) ∂ProbabilityTheory.gammaMeasure (m.α + 1 / 2) R = 1 := by
    have h0 := TauCeti.Probability.integral_pow_gammaMeasure hα_half hR_pos 0
    have hgam_ne : Real.Gamma (m.α + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos hα_half).ne'
    rw [Nat.cast_zero, add_zero, pow_zero, mul_one, div_self hgam_ne] at h0
    simpa only [pow_zero] using h0
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hα_half hR_pos] at hprob
  set K : ℝ := m.β ^ m.α / Real.Gamma m.α * (2 * Real.pi * c) ^ (-(1 : ℝ) / 2) *
      (Real.Gamma (m.α + 1 / 2) / R ^ (m.α + 1 / 2))
  have hcongr : ∫ x in Ioi (0 : ℝ),
      (m.β ^ m.α / Real.Gamma m.α * x ^ (m.α - 1) * Real.exp (-(m.β * x))) •
        ProbabilityTheory.gaussianPDFReal m.γ (Real.toNNReal (x⁻¹ * c)) y =
      K * ∫ x in Ioi (0 : ℝ),
        (R ^ (m.α + 1 / 2) / Real.Gamma (m.α + 1 / 2) *
          x ^ (m.α + 1 / 2 - 1) * Real.exp (-(R * x))) • (1 : ℝ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := hx
    have hxc_pos : 0 < x⁻¹ * c := mul_pos (inv_pos.2 hx_pos) hc_pos
    dsimp only [smul_eq_mul]
    rw [ProbabilityTheory.gaussianPDFReal_def, Real.coe_toNNReal _ hxc_pos.le]
    have hsqrt_x : (√(2 * Real.pi * (x⁻¹ * c)))⁻¹ =
        (2 * Real.pi * c) ^ (-(1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) := by
      have h2pc : 0 < 2 * Real.pi * c := by positivity
      have hprod : 2 * Real.pi * (x⁻¹ * c) = (2 * Real.pi * c) * x⁻¹ := by ring
      rw [hprod, Real.sqrt_mul h2pc.le, Real.sqrt_inv, mul_inv,
        Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul h2pc.le,
        inv_inv, Real.sqrt_eq_rpow]
      ring_nf
    have hexp_x : Real.exp (-(m.β * x)) * Real.exp (-(y - m.γ) ^ 2 / (2 * (x⁻¹ * c))) =
        Real.exp (-(R * x)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [R, D]
      have hx_ne : x ≠ 0 := hx_pos.ne'
      field_simp
      ring
    have hrpow_x : x ^ (m.α - 1) * x ^ ((1 : ℝ) / 2) = x ^ (m.α + 1 / 2 - 1) := by
      rw [← Real.rpow_add hx_pos]
      congr 1
      ring
    have hgam_ne : Real.Gamma (m.α + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos hα_half).ne'
    have hRpow_ne : R ^ (m.α + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hR_pos _).ne'
    dsimp only [K]
    calc m.β ^ m.α / Real.Gamma m.α * x ^ (m.α - 1) * Real.exp (-(m.β * x)) *
          ((√(2 * Real.pi * (x⁻¹ * c)))⁻¹ * Real.exp (-(y - m.γ) ^ 2 / (2 * (x⁻¹ * c))))
        = (m.β ^ m.α / Real.Gamma m.α) * (2 * Real.pi * c) ^ (-(1 : ℝ) / 2) *
            (x ^ (m.α - 1) * x ^ ((1 : ℝ) / 2)) *
            (Real.exp (-(m.β * x)) * Real.exp (-(y - m.γ) ^ 2 / (2 * (x⁻¹ * c)))) := by
          rw [hsqrt_x]
          ring
      _ = (m.β ^ m.α / Real.Gamma m.α) * (2 * Real.pi * c) ^ (-(1 : ℝ) / 2) *
            x ^ (m.α + 1 / 2 - 1) * Real.exp (-(R * x)) := by
          rw [hrpow_x, hexp_x]
      _ = m.β ^ m.α / Real.Gamma m.α * (2 * Real.pi * c) ^ (-(1 : ℝ) / 2) *
            (Real.Gamma (m.α + 1 / 2) / R ^ (m.α + 1 / 2)) *
            (R ^ (m.α + 1 / 2) / Real.Gamma (m.α + 1 / 2) *
              x ^ (m.α + 1 / 2 - 1) * Real.exp (-(R * x)) * 1) := by
          field_simp
  rw [hcongr, hprob, mul_one, m.studentTPDFReal_eq_formula y]
  have hscale_pos : 0 < m.β * (1 + m.ν) / (m.α * m.ν) :=
    div_pos (mul_pos m.β_pos h1ν) (mul_pos hα0 m.ν_pos)
  have hst_pos : 0 < m.studentTScale := by
    rw [NormalInverseGammaPrior.studentTScale_def]
    exact Real.sqrt_pos.2 hscale_pos
  have hscale_sq : m.studentTScale ^ 2 = m.β * c / m.α := by
    rw [NormalInverseGammaPrior.studentTScale_def, Real.sq_sqrt hscale_pos.le]
    dsimp only [c]
    have hα_ne : m.α ≠ 0 := hα0.ne'
    have hν_ne : m.ν ≠ 0 := m.ν_pos.ne'
    field_simp
  have hR_eq : R = m.β * (1 + ((y - m.γ) / m.studentTScale) ^ 2 / (2 * m.α)) := by
    dsimp only [R, D]
    rw [div_pow, hscale_sq]
    have hα_ne : m.α ≠ 0 := hα0.ne'
    have hβ_ne : m.β ≠ 0 := m.β_pos.ne'
    field_simp
  have hbase_pos : 0 < 1 + ((y - m.γ) / m.studentTScale) ^ 2 / (2 * m.α) := by
    have : 0 ≤ ((y - m.γ) / m.studentTScale) ^ 2 / (2 * m.α) :=
      div_nonneg (sq_nonneg _) (by positivity)
    linarith
  have hR_pow : R ^ (m.α + 1 / 2) =
      m.β ^ m.α * m.β ^ ((1 : ℝ) / 2) *
        (1 + ((y - m.γ) / m.studentTScale) ^ 2 / (2 * m.α)) ^ ((2 * m.α + 1) / 2) := by
    rw [hR_eq, Real.mul_rpow m.β_pos.le hbase_pos.le, Real.rpow_add m.β_pos]
    congr 2
    ring
  have h2pc : (2 * Real.pi * c) ^ (-(1 : ℝ) / 2) / m.β ^ ((1 : ℝ) / 2) =
      (√(Real.pi * (2 * m.α)) * m.studentTScale)⁻¹ := by
    have h2pc_pos : 0 < 2 * Real.pi * c := by positivity
    have hprod_eq : (2 * Real.pi * c) * m.β = (Real.pi * (2 * m.α)) * m.studentTScale ^ 2 := by
      rw [hscale_sq]
      have hα_ne : m.α ≠ 0 := hα0.ne'
      field_simp
    have h2pa_pos : 0 < Real.pi * (2 * m.α) := by positivity
    have hneg12 : (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) := by ring
    rw [hneg12, Real.rpow_neg h2pc_pos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      div_eq_mul_inv, ← mul_inv, ← Real.sqrt_mul h2pc_pos.le, hprod_eq,
      Real.sqrt_mul h2pa_pos.le, Real.sqrt_sq hst_pos.le]
  have hexp_neg :
      ((1 + ((y - m.γ) / m.studentTScale) ^ 2 / (2 * m.α)) ^ ((2 * m.α + 1) / 2))⁻¹ =
        (1 + ((y - m.γ) / m.studentTScale) ^ 2 / (2 * m.α)) ^ (-((2 * m.α + 1) / 2)) :=
    (Real.rpow_neg hbase_pos.le _).symm
  have hα_exp : m.α + 1 / 2 = (2 * m.α + 1) / 2 := by ring
  dsimp only [K]
  rw [hR_pow, hα_exp]
  have hβ_pow_ne : m.β ^ m.α ≠ 0 := (Real.rpow_pos_of_pos m.β_pos _).ne'
  calc m.β ^ m.α / Real.Gamma m.α * (2 * Real.pi * c) ^ (-(1 : ℝ) / 2) *
        (Real.Gamma ((2 * m.α + 1) / 2) /
          (m.β ^ m.α * m.β ^ ((1 : ℝ) / 2) *
            (1 + ((y - m.γ) / m.studentTScale) ^ 2 / (2 * m.α)) ^ ((2 * m.α + 1) / 2)))
      = (m.β ^ m.α / m.β ^ m.α) *
          (Real.Gamma ((2 * m.α + 1) / 2) / Real.Gamma m.α) *
          ((2 * Real.pi * c) ^ (-(1 : ℝ) / 2) / m.β ^ ((1 : ℝ) / 2)) *
          ((1 + ((y - m.γ) / m.studentTScale) ^ 2 / (2 * m.α)) ^ ((2 * m.α + 1) / 2))⁻¹ := by
        ring
    _ = _ := by
        rw [div_self hβ_pow_ne, h2pc, hexp_neg]
        ring

/-- **Evidential non-identifiability (Section 3.5, `main.tex:351`)**: There exist two distinct
priors `m₁, m₂ : NormalInverseGammaPrior` that induce the exact same marginal Student-t predictive
density `St(t; γ, σ, 2α)` for every `t : ℝ`, yet assign strictly different aleatoric and epistemic
uncertainties. -/
theorem exists_normalInverseGammaPrior_same_studentT_ne_uncertainties :
    ∃ m₁ m₂ : NormalInverseGammaPrior,
      (∀ t : ℝ, m₁.studentTPDFReal t = m₂.studentTPDFReal t) ∧
        m₁.aleatoricUncertainty ≠ m₂.aleatoricUncertainty ∧
        m₁.epistemicUncertainty ≠ m₂.epistemicUncertainty := by
  let m₁ : NormalInverseGammaPrior :=
    { γ := 0, ν := 1, α := 2, β := 1
      ν_pos := by norm_num
      one_lt_α := by norm_num
      β_pos := by norm_num }
  let m₂ : NormalInverseGammaPrior :=
    { γ := 0, ν := 3, α := 2, β := 3 / 2
      ν_pos := by norm_num
      one_lt_α := by norm_num
      β_pos := by norm_num }
  have hscale : m₁.studentTScale = m₂.studentTScale := by
    rw [NormalInverseGammaPrior.studentTScale_def, NormalInverseGammaPrior.studentTScale_def]
    congr 1
    norm_num [m₁, m₂]
  refine ⟨m₁, m₂, fun t ↦ ?_, ?_, ?_⟩
  · rw [NormalInverseGammaPrior.studentTPDFReal_def, NormalInverseGammaPrior.studentTPDFReal_def,
      hscale]
  · rw [NormalInverseGammaPrior.aleatoricUncertainty_def,
      NormalInverseGammaPrior.aleatoricUncertainty_def]
    norm_num [m₁, m₂]
  · rw [NormalInverseGammaPrior.epistemicUncertainty_def,
      NormalInverseGammaPrior.epistemicUncertainty_def]
    norm_num [m₁, m₂]

/-- **Section 3.5 scale erratum witness (`main.tex:333, 986`)**: the prose writes
`St(y_i; γ, β(1 + ν) / (αν), 2α)` with unsquared scale `σ_raw = β(1 + ν) / (αν)` instead of
`σ = √(β(1 + ν) / (αν))`; at `m = (0, 1, 2, 2)` we have `m.studentTScale = √2 ≠ 2`, and the
true Normal-Inverse-Gamma marginal density at `y = 0` strictly differs from substituting `σ_raw`
into `eq:st`. -/
theorem counterexample_studentT_scale_unsquared :
    ∃ m : NormalInverseGammaPrior,
      let σ_raw : ℝ := m.β * (1 + m.ν) / (m.α * m.ν)
      m.studentTScale ≠ σ_raw ∧
      (∫ s, ProbabilityTheory.gaussianPDFReal m.γ
          (Real.toNNReal (s * ((1 + m.ν) / m.ν))) 0
        ∂TauCeti.Probability.inverseGammaMeasure m.α m.β) ≠
        σ_raw⁻¹ * TauCeti.Probability.studentTPDFReal (2 * m.α) ((0 - m.γ) / σ_raw) := by
  let m : NormalInverseGammaPrior :=
    { γ := 0, ν := 1, α := 2, β := 2
      ν_pos := by norm_num
      one_lt_α := by norm_num
      β_pos := by norm_num }
  have hm_scale : m.studentTScale = √2 := by
    rw [NormalInverseGammaPrior.studentTScale_def]
    norm_num [m]
  have hσ_raw : m.β * (1 + m.ν) / (m.α * m.ν) = 2 := by
    norm_num [m]
  have hne : m.studentTScale ≠ 2 := by
    rw [hm_scale]
    intro hsq
    have h4 := congrArg (fun x : ℝ ↦ x ^ 2) hsq
    rw [Real.sq_sqrt (by norm_num)] at h4
    norm_num at h4
  have hpdf_pos : 0 < TauCeti.Probability.studentTPDFReal 4 0 := by
    rw [TauCeti.Probability.studentTPDFReal_of_pos (by norm_num)]
    have hg1 : 0 < Real.Gamma ((4 + 1 : ℝ) / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have hg2 : 0 < Real.Gamma ((4 : ℝ) / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have hsqrt : 0 < √((4 : ℝ) * Real.pi) := Real.sqrt_pos.2 (mul_pos (by norm_num) Real.pi_pos)
    positivity
  refine ⟨m, ?_, ?_⟩
  · simpa [hσ_raw] using hne
  · rw [m.integral_marginal_eq_studentTPDFReal 0, NormalInverseGammaPrior.studentTPDFReal_def]
    rw [hσ_raw]
    have hzero : (0 - m.γ) / m.studentTScale = 0 := by simp [m]
    have hzero' : (0 - m.γ) / (2 : ℝ) = 0 := by simp [m]
    have h2α : (2 * m.α : ℝ) = 4 := by norm_num [m]
    rw [hzero, hzero', h2α]
    intro heq
    have hinv : (m.studentTScale)⁻¹ = (2 : ℝ)⁻¹ := mul_right_cancel₀ hpdf_pos.ne' heq
    exact hne (inv_inj.mp hinv)

end EvidentialMoments

end Papers.arxiv_2510_21691
