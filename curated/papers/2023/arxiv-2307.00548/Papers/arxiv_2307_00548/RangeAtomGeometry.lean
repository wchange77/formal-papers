module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Domingos, João Xavier, "Robust Target
   Localization in 2D: A Value-at-Risk Approach", arXiv:2307.00548 (v1),
   https://arxiv.org/abs/2307.00548. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.FocalConic
public import PaperLib.Geometry.Euclidean.PlanarTrilateration.Basic
public import Papers.arxiv_2307_00548.SelectorMajorization

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Range-Deviation Atom Geometry and Majorizer Parametrization

Section 3.2 (`subsection: Parametrizing`) of Domingos and Xavier (`arXiv:2307.00548v1`):
first-order differentiability and non-stationarity analysis of the range-deviation atoms
`f_m(x) = |y_m - ‖x - a_m‖|`, the non-differentiable circle parametrization
`\eqref{eqn:computations_1}`–`\eqref{eqn:circle_parametrization}` (with non-negative range
assumption), the equal-value locus `E_{m₁, m₂}` decomposition via
`EuclideanGeometry.planarRotAffine` (`lemma:rotated_translated_set`), specialization of
`EuclideanGeometry.focalEllipse` / `focalHyperbolaPos` / `focalHyperbolaNeg` parametrizations
(`lemma:trigonometric_hyperbolic`), and majorization
`rpteMinimizers L hL a y ⊆ rangeMajorizer L hL a y` (`\eqref{eqn:majorization_ineq}`).

## Main declarations

* `Papers.arxiv_2307_00548.hasFDerivAt_rangeDeviationLoss`: exact gradient formula
  `\eqref{eqn:gradient}` away from `{a_m}` and the sphere `{x | ‖x - a_m‖ = y_m}`.
* `Papers.arxiv_2307_00548.fderiv_rangeDeviationLoss_ne_zero`: `S_m = ∅` (no stationary points).
* `Papers.arxiv_2307_00548.not_differentiableAt_rangeDeviationLoss_center` and
  `Papers.arxiv_2307_00548.not_differentiableAt_rangeDeviationLoss_sphere`: exact
  non-differentiability locus `N_m = {a_m} ∪ {x | ‖x - a_m‖ = y_m}` in `ℝ^2`.
* `Papers.arxiv_2307_00548.nonDiffSphere_eq_circleParam`: `\eqref{eqn:circle_parametrization}`
  for `0 ≤ y_m`.
* `Papers.arxiv_2307_00548.pairMidpoint`, `pairSemiFocus`, `pairEllipseSum`, `pairHyperDiff`,
  `pairAngle`, `pairRigidMotion`: quantities `(\bar a, c, k_E, k_H, θ^*, \bar a + R ·)` of
  `lemma:rotated_translated_set`.
* `Papers.arxiv_2307_00548.equalAtomSet_eq_rigidMotion_focalConic`:
  `lemma:rotated_translated_set` decomposing `E_{m₁, m₂}` into rigid-motion images of
  `focalEllipse`, `focalHyperbolaPos`, or their union.
* `Papers.arxiv_2307_00548.rangeMajorizer` and `rpteMinimizers_subset_rangeMajorizer`:
  `\arg\min \subseteq \Phi`.

## Source correspondence

* `main_new.tex` (`arXiv:2307.00548v1`):
  - Equations `\eqref{eqn:majorizer_concrete_case_1}`–`\eqref{eqn:circle_parametrization}`:
    `hasFDerivAt_rangeDeviationLoss`, `fderiv_rangeDeviationLoss_ne_zero`,
    `nonDiffRangeAtom_eq`, `nonDiffSphere_eq_circleParam`.
  - Lemma `\label{lemma:rotated_translated_set}`:
    `equalAtomSet_eq_rigidMotion_focalConic`.
  - Lemma `\label{lemma:trigonometric_hyperbolic}`:
    `focalEllipse_eq_image_Icc_paper`, `focalHyperbolaPos_eq_range_paper`,
    `focalHyperbolaNeg_eq_range_paper`.
-/

@[expose] public section

open Set EuclideanGeometry
open scoped Real InnerProductSpace

namespace Papers.arxiv_2307_00548

/-! ### Differentiability, Gradient, and Circles `N_m` of Range-Deviation Atoms -/

section RangeAtomCalculus

private lemma hasFDerivAt_norm_sub {D : ℕ} (x a : EuclideanSpace ℝ (Fin D)) (hne : x ≠ a) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin D) ↦ ‖z - a‖)
      ((‖x - a‖⁻¹) • innerSL ℝ (x - a)) x := by
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin D) ↦ z - a)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D))) x :=
    (hasFDerivAt_id x).sub_const a
  have hsq := hsub.norm_sq
  have hpos : 0 < ‖x - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hsqrt := Real.hasDerivAt_sqrt (sq_pos_of_pos hpos).ne'
  have hcomp := hsqrt.comp_hasFDerivAt x hsq
  have heq : ((fun t : ℝ ↦ Real.sqrt t) ∘ fun z : EuclideanSpace ℝ (Fin D) ↦ ‖z - a‖ ^ 2) =
      fun z ↦ ‖z - a‖ := by
    ext z; exact Real.sqrt_sq (norm_nonneg _)
  rw [heq] at hcomp
  convert hcomp using 1
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul,
    Real.sqrt_sq (norm_nonneg (x - a)), nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [hpos.ne']

/-- Gradient / Fréchet derivative formula `\eqref{eqn:gradient}` for `rangeDeviationLoss a y`
away from the anchor `a` and the circle/sphere `‖x - a‖ = y`. -/
theorem hasFDerivAt_rangeDeviationLoss {D : ℕ} (a : EuclideanSpace ℝ (Fin D)) (y : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (hxa : x ≠ a) (hxy : ‖x - a‖ ≠ y) :
    HasFDerivAt (rangeDeviationLoss a y)
      ((if ‖x - a‖ < y then -(‖x - a‖⁻¹) else ‖x - a‖⁻¹) • innerSL ℝ (x - a)) x := by
  have hnorm : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin D) ↦ ‖z - a‖)
      ((‖x - a‖⁻¹) • innerSL ℝ (x - a)) x := hasFDerivAt_norm_sub x a hxa
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin D) ↦ y - ‖z - a‖)
      (-((‖x - a‖⁻¹) • innerSL ℝ (x - a))) x := hnorm.const_sub y
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hpos : 0 < y - ‖x - a‖ := sub_pos.mpr hlt
    have habs : HasDerivAt (fun t : ℝ ↦ |t|) 1 (y - ‖x - a‖) := by
      have hid := hasDerivAt_id (y - ‖x - a‖)
      refine hid.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hpos] with t ht
      exact abs_of_pos ht
    have hcomp := habs.comp_hasFDerivAt x hsub
    have hfun : ((fun t : ℝ ↦ |t|) ∘ fun z ↦ y - ‖z - a‖) = rangeDeviationLoss a y := rfl
    rw [hfun] at hcomp
    convert hcomp using 1
    rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hlt)]
    ext v
    simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul, one_smul]
    ring
  · have hneg : y - ‖x - a‖ < 0 := sub_neg.mpr hgt
    have habs : HasDerivAt (fun t : ℝ ↦ |t|) (-1) (y - ‖x - a‖) := by
      have hid := (hasDerivAt_id (y - ‖x - a‖)).neg
      refine hid.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds hneg] with t ht
      exact abs_of_neg ht
    have hcomp := habs.comp_hasFDerivAt x hsub
    have hfun : ((fun t : ℝ ↦ |t|) ∘ fun z ↦ y - ‖z - a‖) = rangeDeviationLoss a y := rfl
    rw [hfun] at hcomp
    convert hcomp using 1
    rw [ite_eq_right_iff.mpr fun hn ↦ False.elim (lt_asymm hn hgt)]
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, neg_one_smul, neg_neg]

/-- `S_m = ∅`: `rangeDeviationLoss a y` has no stationary points (`x ≠ a` forces `D ≥ 1`),
because at every differentiable point `x ≠ a`, `‖x - a‖ ≠ y`, and the gradient evaluated on
`x - a` equals `± ‖x - a‖ ≠ 0`. -/
theorem fderiv_rangeDeviationLoss_ne_zero {D : ℕ} (a : EuclideanSpace ℝ (Fin D))
    (y : ℝ) (x : EuclideanSpace ℝ (Fin D)) (hxa : x ≠ a) (hxy : ‖x - a‖ ≠ y) :
    fderiv ℝ (rangeDeviationLoss a y) x ≠ 0 := by
  intro hf
  have hfd := hasFDerivAt_rangeDeviationLoss a y x hxa hxy
  have hzero : ((if ‖x - a‖ < y then -(‖x - a‖⁻¹) else ‖x - a‖⁻¹) • innerSL ℝ (x - a)) = 0 :=
    hfd.fderiv.symm.trans hf
  have hval := congrArg (fun L : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ ↦ L (x - a)) hzero
  have hnorm_pos : 0 < ‖x - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxa)
  simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
    smul_eq_mul, zero_apply] at hval
  split_ifs at hval
  · have hmul : (-(‖x - a‖⁻¹)) * ‖x - a‖ ^ 2 = -‖x - a‖ := by
      field_simp [hnorm_pos.ne']
    linarith [hmul, hnorm_pos]
  · have hmul : ‖x - a‖⁻¹ * ‖x - a‖ ^ 2 = ‖x - a‖ := by
      field_simp [hnorm_pos.ne']
    linarith [hmul, hnorm_pos]

/-- Non-differentiability of `rangeDeviationLoss a y` at the anchor `x = a` when `D ≥ 1`. -/
theorem not_differentiableAt_rangeDeviationLoss_center {D : ℕ} [NeZero D]
    (a : EuclideanSpace ℝ (Fin D)) (y : ℝ) :
    ¬ DifferentiableAt ℝ (rangeDeviationLoss a y) a := by
  intro hdiff
  let e0 : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single (0 : Fin D) (1 : ℝ)
  let g : ℝ → EuclideanSpace ℝ (Fin D) := fun t ↦ a + t • e0
  have hg0 : g 0 = a := by simp [g]
  have hg : DifferentiableAt ℝ g 0 :=
    (differentiableAt_const a).add (differentiableAt_id.smul_const e0)
  have hdiff' : DifferentiableAt ℝ (rangeDeviationLoss a y) (g 0) := hg0 ▸ hdiff
  have hcomp := hdiff'.comp (0 : ℝ) hg
  have he0_norm : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e0, PiLp.single_apply]
    nlinarith [norm_nonneg e0]
  have hfun : (rangeDeviationLoss a y ∘ g) = fun t : ℝ ↦ |y - (|t|)| := by
    ext t
    simp [Function.comp_apply, rangeDeviationLoss_apply, g, norm_smul, he0_norm]
  rw [hfun] at hcomp
  by_cases hy0 : y = 0
  · subst hy0
    have hline : DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0 := by
      simpa [abs_abs] using hcomp
    exact not_differentiableAt_abs_zero hline
  · have hne_t : ∀ᶠ t in nhds (0 : ℝ), y - |t| ≠ 0 := by
      have hcont : Continuous fun t : ℝ ↦ y - |t| := continuous_const.sub continuous_abs
      exact (isOpen_ne.preimage hcont).mem_nhds (by simp [hy0])
    rcases lt_or_gt_of_ne hy0 with hlt | hgt
    · have hline : DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0 := by
        have heq : (fun t : ℝ ↦ |y - (|t|)|) =ᶠ[nhds (0 : ℝ)] fun t ↦ |t| - y := by
          filter_upwards [hne_t] with t ht
          have hsub : y - |t| < 0 := by linarith [abs_nonneg t]
          rw [abs_of_neg hsub]
          ring
        have hcomp' := heq.differentiableAt_iff.mp hcomp
        simpa using hcomp'.add_const y
      exact not_differentiableAt_abs_zero hline
    · have hline : DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0 := by
        have hpos_nbhd : ∀ᶠ t in nhds (0 : ℝ), 0 < y - |t| := by
          have hcont : Continuous fun t : ℝ ↦ y - |t| := continuous_const.sub continuous_abs
          exact (isOpen_lt continuous_const hcont).mem_nhds (by simpa using hgt)
        have heq : (fun t : ℝ ↦ |y - (|t|)|) =ᶠ[nhds (0 : ℝ)] fun t ↦ y - |t| := by
          filter_upwards [hpos_nbhd] with t ht
          exact abs_of_pos ht
        have hcomp' := (heq.differentiableAt_iff.mp hcomp).const_sub y
        simpa using hcomp'
      exact not_differentiableAt_abs_zero hline

/-- Non-differentiability of `rangeDeviationLoss a y` on the circle/sphere `‖x - a‖ = y`
whenever `x ≠ a` (equivalently, `0 < y`). -/
theorem not_differentiableAt_rangeDeviationLoss_sphere {D : ℕ} (a : EuclideanSpace ℝ (Fin D))
    {y : ℝ} {x : EuclideanSpace ℝ (Fin D)} (hxa : x ≠ a) (hxy : ‖x - a‖ = y) :
    ¬ DifferentiableAt ℝ (rangeDeviationLoss a y) x := by
  intro hdiff
  let u : EuclideanSpace ℝ (Fin D) := x - a
  have hu_norm : ‖u‖ = y := hxy
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxa)
  let g : ℝ → EuclideanSpace ℝ (Fin D) := fun t ↦ a + (1 + t) • u
  have hg0 : g 0 = x := by simp [g, u]
  have hg : DifferentiableAt ℝ g 0 :=
    (differentiableAt_const a).add
      (((differentiableAt_const (1 : ℝ)).add differentiableAt_id).smul_const u)
  have hdiff' : DifferentiableAt ℝ (rangeDeviationLoss a y) (g 0) := hg0 ▸ hdiff
  have hcomp := hdiff'.comp (0 : ℝ) hg
  have hnbhd : ∀ᶠ t in nhds (0 : ℝ), 0 ≤ 1 + t := by
    have hcont : Continuous fun t : ℝ ↦ 1 + t := continuous_const.add continuous_id
    have hopen : IsOpen {t : ℝ | 0 < 1 + t} := isOpen_lt continuous_const hcont
    have hmem : ∀ᶠ t in nhds (0 : ℝ), 0 < 1 + t := hopen.mem_nhds (by norm_num)
    exact hmem.mono fun _ ht ↦ ht.le
  have heq : (rangeDeviationLoss a y ∘ g) =ᶠ[nhds (0 : ℝ)] fun t : ℝ ↦ y * |t| := by
    filter_upwards [hnbhd] with t ht
    simp only [Function.comp_apply, rangeDeviationLoss_apply, g, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ht, hu_norm]
    rw [show y - (1 + t) * y = -(y * t) by ring, abs_neg, abs_mul, abs_of_pos (hu_norm ▸ hu_pos)]
  have hcomp' := heq.differentiableAt_iff.mp hcomp
  have hy_ne : y ≠ 0 := (hu_norm ▸ hu_pos).ne'
  have hline : DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0 := by
    simpa [hy_ne] using hcomp'.const_mul y⁻¹
  exact not_differentiableAt_abs_zero hline

/-- Exact characterization of the differentiability locus of `rangeDeviationLoss a y` (`D ≥ 1`). -/
theorem differentiableAt_rangeDeviationLoss_iff {D : ℕ} [NeZero D]
    (a : EuclideanSpace ℝ (Fin D)) (y : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    DifferentiableAt ℝ (rangeDeviationLoss a y) x ↔ x ≠ a ∧ ‖x - a‖ ≠ y := by
  constructor
  · intro hdiff
    refine ⟨?_, ?_⟩
    · intro hxa
      rw [hxa] at hdiff
      exact not_differentiableAt_rangeDeviationLoss_center a y hdiff
    · intro hxy
      have hxa : x ≠ a := by
        intro hx
        rw [hx] at hdiff
        exact not_differentiableAt_rangeDeviationLoss_center a y hdiff
      exact not_differentiableAt_rangeDeviationLoss_sphere a hxa hxy hdiff
  · rintro ⟨hxa, hxy⟩
    exact (hasFDerivAt_rangeDeviationLoss a y x hxa hxy).differentiableAt

/-- Exact non-differentiability locus `\eqref{eqn:computations_1}`:
`{x | ¬ DifferentiableAt ℝ (rangeDeviationLoss a y) x} = {a} ∪ {x | ‖x - a‖ = y}`. -/
theorem nonDiffRangeAtom_eq {D : ℕ} [NeZero D] (a : EuclideanSpace ℝ (Fin D)) (y : ℝ) :
    {x : EuclideanSpace ℝ (Fin D) | ¬ DifferentiableAt ℝ (rangeDeviationLoss a y) x} =
      {a} ∪ {x | ‖x - a‖ = y} := by
  ext x
  simp only [Set.mem_ofPred_eq, differentiableAt_rangeDeviationLoss_iff, not_and, not_not,
    Set.mem_union, Set.mem_singleton_iff]
  constructor
  · intro h
    by_cases hxa : x = a
    · exact Or.inl hxa
    · exact Or.inr (h hxa)
  · rintro (rfl | hxy)
    · intro hne; exact False.elim (hne rfl)
    · intro _; exact hxy

/-- Parametric circle representation `\eqref{eqn:circle_parametrization}` in `ℝ^2`:
when `0 ≤ y`, `{x | ‖x - a‖ = y} = {a + y • (cos θ, sin θ) | θ ∈ [0, 2 * π]}`. -/
theorem nonDiffSphere_eq_circleParam (a : EuclideanSpace ℝ (Fin 2)) {y : ℝ} (hy : 0 ≤ y) :
    {x : EuclideanSpace ℝ (Fin 2) | ‖x - a‖ = y} =
      (fun θ : ℝ ↦ a + WithLp.toLp 2 ![y * Real.cos θ, y * Real.sin θ]) '' Set.Icc 0 (2 * π) := by
  apply Subset.antisymm
  · intro x hx
    have hx' : ‖x - a‖ = y := hx
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · have hxa : x = a := sub_eq_zero.mp (norm_eq_zero.mp hx')
      refine ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, ?_⟩
      ext i; fin_cases i <;> simp [hxa]
    · set z : ℂ := ⟨(x - a) 0, (x - a) 1⟩
      have hz_norm : ‖z‖ = y := by
        have hsq : ‖z‖ ^ 2 = y ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          have hns : ‖x - a‖ ^ 2 = (x 0 - a 0) ^ 2 + (x 1 - a 1) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
          rw [hx'] at hns
          simpa [z, sq] using hns.symm
        nlinarith [norm_nonneg z]
      have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; exact hy_pos.ne')
      set θ : ℝ := if 0 ≤ z.arg then z.arg else z.arg + 2 * π
      have hθ_mem : θ ∈ Set.Icc 0 (2 * π) := by
        have harg := Complex.arg_mem_Ioc z
        dsimp [θ]
        split_ifs with hnonneg
        · exact ⟨hnonneg, harg.2.trans (by linarith [Real.pi_pos])⟩
        · exact ⟨by linarith [harg.1], by linarith [Real.pi_pos, hnonneg]⟩
      have hcos : Real.cos θ = (x - a) 0 / y := by
        have hcos_arg : Real.cos z.arg = z.re / ‖z‖ := Complex.cos_arg hz_ne
        have hcos_val : Real.cos z.arg = (x - a) 0 / y := by
          rw [hcos_arg, hz_norm]
        dsimp [θ]
        split_ifs
        · exact hcos_val
        · rw [Real.cos_add_two_pi]; exact hcos_val
      have hsin : Real.sin θ = (x - a) 1 / y := by
        have hsin_arg : Real.sin z.arg = z.im / ‖z‖ := Complex.sin_arg z
        have hsin_val : Real.sin z.arg = (x - a) 1 / y := by
          rw [hsin_arg, hz_norm]
        dsimp [θ]
        split_ifs
        · exact hsin_val
        · rw [Real.sin_add_two_pi]; exact hsin_val
      refine ⟨θ, hθ_mem, ?_⟩
      ext i; fin_cases i
      · simp only [PiLp.add_apply, hcos]
        change a 0 + y * ((x - a) 0 / y) = x 0
        rw [mul_div_cancel₀ _ hy_pos.ne']
        simp
      · simp only [PiLp.add_apply, hsin]
        change a 1 + y * ((x - a) 1 / y) = x 1
        rw [mul_div_cancel₀ _ hy_pos.ne']
        simp
  · rintro _ ⟨θ, _, rfl⟩
    simp only [Set.mem_ofPred_eq, add_sub_cancel_left]
    have hsq : ‖WithLp.toLp 2 ![y * Real.cos θ, y * Real.sin θ]‖ ^ 2 = y ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![y * Real.cos θ, y * Real.sin θ]), hy]

end RangeAtomCalculus

/-! ### Pairwise Equal-Atom Sets `E_{m₁, m₂}` (`lemma:rotated_translated_set`) -/

section EqualAtomConics

/-- Pairwise equal-atom set
`E_{m₁, m₂} = {x | rangeDeviationLoss a₁ y₁ x = rangeDeviationLoss a₂ y₂ x}`. -/
def equalAtomSet {D : ℕ} (a₁ a₂ : EuclideanSpace ℝ (Fin D)) (y₁ y₂ : ℝ) :
    Set (EuclideanSpace ℝ (Fin D)) :=
  {x | rangeDeviationLoss a₁ y₁ x = rangeDeviationLoss a₂ y₂ x}

/-- Definitional unfolding of `equalAtomSet`. -/
theorem equalAtomSet_def {D : ℕ} (a₁ a₂ : EuclideanSpace ℝ (Fin D)) (y₁ y₂ : ℝ) :
    equalAtomSet a₁ a₂ y₁ y₂ = {x | rangeDeviationLoss a₁ y₁ x = rangeDeviationLoss a₂ y₂ x} := rfl

@[simp, grind =]
theorem mem_equalAtomSet_iff {D : ℕ} (a₁ a₂ : EuclideanSpace ℝ (Fin D)) (y₁ y₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    x ∈ equalAtomSet a₁ a₂ y₁ y₂ ↔ |y₁ - ‖x - a₁‖| = |y₂ - ‖x - a₂‖| := Iff.rfl

/-- Anchor midpoint `\bar a = (a₁ + a₂) / 2` in Lemma `lemma:rotated_translated_set`. -/
noncomputable def pairMidpoint (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • (a₁ + a₂)

/-- Definitional unfolding of `pairMidpoint`. -/
theorem pairMidpoint_def (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) :
    pairMidpoint a₁ a₂ = (1 / 2 : ℝ) • (a₁ + a₂) := rfl

/-- Semi-focal distance `c = ‖a₂ - \bar a‖` in Lemma `lemma:rotated_translated_set`. -/
noncomputable def pairSemiFocus (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖a₂ - pairMidpoint a₁ a₂‖

/-- Definitional unfolding of `pairSemiFocus`. -/
theorem pairSemiFocus_def (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) :
    pairSemiFocus a₁ a₂ = ‖a₂ - pairMidpoint a₁ a₂‖ := rfl

/-- Ellipse focal sum constant `k_E = y₁ + y₂`. -/
def pairEllipseSum (y₁ y₂ : ℝ) : ℝ := y₁ + y₂

/-- Definitional unfolding of `pairEllipseSum`. -/
theorem pairEllipseSum_def (y₁ y₂ : ℝ) : pairEllipseSum y₁ y₂ = y₁ + y₂ := rfl

/-- Hyperbola focal difference constant `k_H = y₁ - y₂`. -/
def pairHyperDiff (y₁ y₂ : ℝ) : ℝ := y₁ - y₂

/-- Definitional unfolding of `pairHyperDiff`. -/
theorem pairHyperDiff_def (y₁ y₂ : ℝ) : pairHyperDiff y₁ y₂ = y₁ - y₂ := rfl

/-- Polar angle `θ^* = atan2(a₂ - \bar a)` of the directed half-baseline `a₂ - \bar a` via
`Complex.arg`. -/
noncomputable def pairAngle (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let v := a₂ - pairMidpoint a₁ a₂
  Complex.arg ⟨v 0, v 1⟩

/-- Definitional unfolding of `pairAngle`. -/
theorem pairAngle_def (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) :
    pairAngle a₁ a₂ = Complex.arg ⟨(a₂ - pairMidpoint a₁ a₂) 0, (a₂ - pairMidpoint a₁ a₂) 1⟩ :=
  rfl

/-- Direct rigid motion `x ↦ \bar a + R x` mapping `focalPointLeft c = (-c, 0)` to `a₁` and
`focalPointRight c = (c, 0)` to `a₂`. -/
noncomputable def pairRigidMotion (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  planarRotAffine (pairMidpoint a₁ a₂) (pairAngle a₁ a₂)

/-- Definitional unfolding of `pairRigidMotion`. -/
theorem pairRigidMotion_def (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) :
    pairRigidMotion a₁ a₂ = planarRotAffine (pairMidpoint a₁ a₂) (pairAngle a₁ a₂) := rfl

/-- Evaluation formula for `pairRigidMotion`. -/
theorem pairRigidMotion_apply (a₁ a₂ x : EuclideanSpace ℝ (Fin 2)) :
    pairRigidMotion a₁ a₂ x =
      pairMidpoint a₁ a₂ + planarRot (pairAngle a₁ a₂) x := by
  rw [pairRigidMotion_def, planarRotAffine_apply]

/-- Directed half-baseline `a₂ - pairMidpoint a₁ a₂` equals half of `a₂ - a₁`. -/
theorem pairMidpoint_sub_eq (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) :
    a₂ - pairMidpoint a₁ a₂ = (1 / 2 : ℝ) • (a₂ - a₁) := by
  ext i; simp [pairMidpoint]; ring

/-- Distance from `a₁` to `pairMidpoint a₁ a₂` equals `pairSemiFocus a₁ a₂`. -/
theorem norm_left_sub_pairMidpoint (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) :
    ‖a₁ - pairMidpoint a₁ a₂‖ = pairSemiFocus a₁ a₂ := by
  have h : a₁ - pairMidpoint a₁ a₂ = -(a₂ - pairMidpoint a₁ a₂) := by
    ext i; simp [pairMidpoint]; ring
  rw [h, norm_neg, pairSemiFocus_def]

/-- Symmetry of the semi-focal distance `pairSemiFocus a₁ a₂ = pairSemiFocus a₂ a₁`. -/
theorem pairSemiFocus_comm (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) :
    pairSemiFocus a₁ a₂ = pairSemiFocus a₂ a₁ := by
  rw [← norm_left_sub_pairMidpoint a₂ a₁, pairSemiFocus_def]
  have h : pairMidpoint a₁ a₂ = pairMidpoint a₂ a₁ := by
    rw [pairMidpoint_def, pairMidpoint_def, add_comm]
  rw [h]

/-- Distance from `a₂` to `pairMidpoint a₁ a₂` equals `pairSemiFocus a₁ a₂`. -/
theorem norm_right_sub_pairMidpoint (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) :
    ‖a₂ - pairMidpoint a₁ a₂‖ = pairSemiFocus a₁ a₂ :=
  (pairSemiFocus_def a₁ a₂).symm

/-- The semi-focal distance `pairSemiFocus a₁ a₂` equals half the distance `dist a₁ a₂ / 2`. -/
theorem pairSemiFocus_eq_half_dist (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) :
    pairSemiFocus a₁ a₂ = dist a₁ a₂ / 2 := by
  rw [pairSemiFocus, pairMidpoint_sub_eq, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num), dist_comm, dist_eq_norm]
  ring

/-- Total focal separation `2 * pairSemiFocus a₁ a₂` equals `dist a₁ a₂`. -/
theorem two_mul_pairSemiFocus (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) :
    2 * pairSemiFocus a₁ a₂ = dist a₁ a₂ := by
  rw [pairSemiFocus_eq_half_dist]; ring

/-- Whenever `a₁ ≠ a₂`, the semi-focal distance `pairSemiFocus a₁ a₂` is strictly positive. -/
theorem pairSemiFocus_pos_of_ne {a₁ a₂ : EuclideanSpace ℝ (Fin 2)} (hne : a₁ ≠ a₂) :
    0 < pairSemiFocus a₁ a₂ := by
  rw [pairSemiFocus_eq_half_dist]
  exact div_pos (dist_pos.mpr hne) (by norm_num)

private lemma pairRigidMotion_focalPointRight (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) :
    pairRigidMotion a₁ a₂ (focalPointRight (pairSemiFocus a₁ a₂)) = a₂ := by
  let v := a₂ - pairMidpoint a₁ a₂
  set z : ℂ := ⟨v 0, v 1⟩
  have hz_norm : ‖z‖ = pairSemiFocus a₁ a₂ := by
    have hsq : ‖z‖ ^ 2 = pairSemiFocus a₁ a₂ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, pairSemiFocus, EuclideanSpace.norm_sq_eq]
      simp only [z, v, Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      ring
    have hsf_nn : 0 ≤ pairSemiFocus a₁ a₂ := norm_nonneg _
    nlinarith [norm_nonneg z, hsf_nn]
  by_cases hv : v = 0
  · have hzero : z = 0 := Complex.ext (by simp [z, hv]) (by simp [z, hv])
    have hsf0 : pairSemiFocus a₁ a₂ = 0 := by rw [← hz_norm, hzero, norm_zero]
    have ha2 : a₂ = pairMidpoint a₁ a₂ := sub_eq_zero.mp hv
    have h0 : pairRigidMotion a₁ a₂ (focalPointRight (pairSemiFocus a₁ a₂)) 0 = a₂ 0 := by
      rw [pairRigidMotion, planarRotAffine_apply, PiLp.add_apply, planarRot_apply_zero,
        focalPointRight_zero, focalPointRight_one, hsf0, ← ha2]
      ring
    have h1 : pairRigidMotion a₁ a₂ (focalPointRight (pairSemiFocus a₁ a₂)) 1 = a₂ 1 := by
      rw [pairRigidMotion, planarRotAffine_apply, PiLp.add_apply, planarRot_apply_one,
        focalPointRight_zero, focalPointRight_one, hsf0, ← ha2]
      ring
    ext i; fin_cases i
    · exact h0
    · exact h1
  · have hz_ne : z ≠ 0 := by
      intro h0
      apply hv
      ext i; fin_cases i
      · exact congrArg Complex.re h0
      · exact congrArg Complex.im h0
    have hcos : Real.cos (pairAngle a₁ a₂) = v 0 / pairSemiFocus a₁ a₂ := by
      rw [pairAngle]
      have hc := Complex.cos_arg hz_ne
      rw [hz_norm] at hc
      exact hc
    have hsin : Real.sin (pairAngle a₁ a₂) = v 1 / pairSemiFocus a₁ a₂ := by
      rw [pairAngle]
      have hs := Complex.sin_arg z
      rw [hz_norm] at hs
      exact hs
    have hsf_ne : pairSemiFocus a₁ a₂ ≠ 0 := by
      rw [pairSemiFocus]; exact norm_ne_zero_iff.mpr hv
    have h0 : pairRigidMotion a₁ a₂ (focalPointRight (pairSemiFocus a₁ a₂)) 0 = a₂ 0 := by
      rw [pairRigidMotion, planarRotAffine_apply, PiLp.add_apply, planarRot_apply_zero,
        focalPointRight_zero, focalPointRight_one, mul_zero, sub_zero, hcos,
        div_mul_cancel₀ _ hsf_ne]
      dsimp [v]; simp
    have h1 : pairRigidMotion a₁ a₂ (focalPointRight (pairSemiFocus a₁ a₂)) 1 = a₂ 1 := by
      rw [pairRigidMotion, planarRotAffine_apply, PiLp.add_apply, planarRot_apply_one,
        focalPointRight_zero, focalPointRight_one, mul_zero, add_zero, hsin,
        div_mul_cancel₀ _ hsf_ne]
      dsimp [v]; simp
    ext i; fin_cases i
    · exact h0
    · exact h1

private lemma pairRigidMotion_focalPointLeft (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) :
    pairRigidMotion a₁ a₂ (focalPointLeft (pairSemiFocus a₁ a₂)) = a₁ := by
  have hneg : focalPointLeft (pairSemiFocus a₁ a₂) =
      -(focalPointRight (pairSemiFocus a₁ a₂)) := by simp
  have hmid : a₁ = (2 : ℝ) • pairMidpoint a₁ a₂ - a₂ := by
    ext i; simp [pairMidpoint]
  rw [hneg]
  have h20 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0)
    (pairRigidMotion_focalPointRight a₁ a₂)
  have h21 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1)
    (pairRigidMotion_focalPointRight a₁ a₂)
  rw [pairRigidMotion, planarRotAffine_apply, PiLp.add_apply] at h20 h21
  have h0 : pairRigidMotion a₁ a₂ (-(focalPointRight (pairSemiFocus a₁ a₂))) 0 = a₁ 0 := by
    have hm := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hmid
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hm
    rw [pairRigidMotion, planarRotAffine_apply, PiLp.add_apply, map_neg, PiLp.neg_apply]
    linarith
  have h1 : pairRigidMotion a₁ a₂ (-(focalPointRight (pairSemiFocus a₁ a₂))) 1 = a₁ 1 := by
    have hm := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hmid
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hm
    rw [pairRigidMotion, planarRotAffine_apply, PiLp.add_apply, map_neg, PiLp.neg_apply]
    linarith
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma equalAtomSet_eq_opposite_union_same (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) (y₁ y₂ : ℝ) :
    equalAtomSet a₁ a₂ y₁ y₂ =
      {x | dist x a₁ + dist x a₂ = y₁ + y₂} ∪
        {x | dist x a₁ - dist x a₂ = y₁ - y₂} := by
  ext x
  simp only [mem_equalAtomSet_iff, Set.mem_union, Set.mem_ofPred_eq, dist_eq_norm]
  rw [abs_eq_abs]
  constructor
  · rintro (h | h)
    · right; linarith
    · left; linarith
  · rintro (h | h)
    · right; linarith
    · left; linarith

/-- **Rotated and Translated Conic Decomposition** (`lemma:rotated_translated_set`):
for anchors `a₁, a₂ ∈ ℝ^2` and range measurements `y₁, y₂ : ℝ`, `equalAtomSet a₁ a₂ y₁ y₂` is
the image under `pairRigidMotion a₁ a₂` (`x ↦ \bar a + R x`) of `focalEllipse c k_E`,
`focalHyperbolaPos c k_H`, or their union according to `2c < k_H`, `2c > k_E`, or
`k_H ≤ 2c ≤ k_E`, where `c = pairSemiFocus a₁ a₂`, `k_E = y₁ + y₂`, `k_H = y₁ - y₂`.
(Generalizes `lemma:rotated_translated_set` by not needing `y₂ ≤ y₁` for the set identity;
`y₂ ≤ y₁` guarantees `0 ≤ k_H` for `focalHyperbolaPos_eq_range_paper`.) -/
theorem equalAtomSet_eq_rigidMotion_focalConic (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) (y₁ y₂ : ℝ) :
    let c := pairSemiFocus a₁ a₂
    let kE := pairEllipseSum y₁ y₂
    let kH := pairHyperDiff y₁ y₂
    equalAtomSet a₁ a₂ y₁ y₂ =
      (pairRigidMotion a₁ a₂) ''
        (if 2 * c < kH then focalEllipse c kE
        else if kE < 2 * c then focalHyperbolaPos c kH
        else focalEllipse c kE ∪ focalHyperbolaPos c kH) := by
  intro c kE kH
  have hc0 : 0 ≤ c := by dsimp [c, pairSemiFocus]; exact norm_nonneg _
  let g := pairRigidMotion a₁ a₂
  have hgL : g (focalPointLeft c) = a₁ := pairRigidMotion_focalPointLeft a₁ a₂
  have hgR : g (focalPointRight c) = a₂ := pairRigidMotion_focalPointRight a₁ a₂
  have hO_eq : {x : EuclideanSpace ℝ (Fin 2) | dist x a₁ + dist x a₂ = kE} =
      g '' focalEllipse c kE := by
    ext x
    rw [Set.mem_image]
    constructor
    · intro hx
      refine ⟨g.symm x, ?_, g.apply_symm_apply x⟩
      rw [mem_focalEllipse_iff, ← g.dist_map (g.symm x) (focalPointLeft c),
        ← g.dist_map (g.symm x) (focalPointRight c), g.apply_symm_apply x, hgL, hgR]
      exact hx
    · rintro ⟨z, hz, rfl⟩
      rw [mem_focalEllipse_iff] at hz
      change dist (g z) a₁ + dist (g z) a₂ = kE
      rw [← hgL, ← hgR, g.dist_map z (focalPointLeft c), g.dist_map z (focalPointRight c)]
      exact hz
  have hS_eq : {x : EuclideanSpace ℝ (Fin 2) | dist x a₁ - dist x a₂ = kH} =
      g '' focalHyperbolaPos c kH := by
    ext x
    rw [Set.mem_image]
    constructor
    · intro hx
      refine ⟨g.symm x, ?_, g.apply_symm_apply x⟩
      rw [mem_focalHyperbolaPos_iff, ← g.dist_map (g.symm x) (focalPointLeft c),
        ← g.dist_map (g.symm x) (focalPointRight c), g.apply_symm_apply x, hgL, hgR]
      exact hx
    · rintro ⟨z, hz, rfl⟩
      rw [mem_focalHyperbolaPos_iff] at hz
      change dist (g z) a₁ - dist (g z) a₂ = kH
      rw [← hgL, ← hgR, g.dist_map z (focalPointLeft c), g.dist_map z (focalPointRight c)]
      exact hz
  rw [equalAtomSet_eq_opposite_union_same a₁ a₂ y₁ y₂]
  change {x | dist x a₁ + dist x a₂ = kE} ∪ {x | dist x a₁ - dist x a₂ = kH} = _
  rw [hO_eq, hS_eq]
  split_ifs with hlt hgt
  · have hH_empty : focalHyperbolaPos c kH = ∅ := focalHyperbolaPos_eq_empty_of_lt hc0 hlt
    rw [hH_empty, Set.image_empty, Set.union_empty]
  · have hE_empty : focalEllipse c kE = ∅ := focalEllipse_eq_empty_of_lt hc0 hgt
    rw [hE_empty, Set.image_empty, Set.empty_union]
  · rw [Set.image_union]

/-! ### Trigonometric and Hyperbolic Parametrizations (`lemma:trigonometric_hyperbolic`) -/

/-- Trigonometric parametrization of `focalEllipse c k_E` (`lemma:trigonometric_hyperbolic`). -/
theorem focalEllipse_eq_image_Icc_paper {c kE : ℝ} (hc : 0 ≤ c) (hck : 2 * c ≤ kE) :
    focalEllipse c kE = focalEllipseParam c kE '' Set.Icc 0 (2 * π) :=
  focalEllipse_eq_image_Icc hc hck

/-- Hyperbolic parametrization of `focalHyperbolaPos c k_H` (`lemma:trigonometric_hyperbolic`). -/
theorem focalHyperbolaPos_eq_range_paper {c kH : ℝ} (hc : 0 < c) (hk0 : 0 ≤ kH)
    (hkc : kH ≤ 2 * c) :
    focalHyperbolaPos c kH = Set.range (focalHyperbolaPosParam c kH) :=
  focalHyperbolaPos_eq_range hc hk0 hkc

/-- Hyperbolic parametrization of `focalHyperbolaNeg c k_H` (`lemma:trigonometric_hyperbolic`). -/
theorem focalHyperbolaNeg_eq_range_paper {c kH : ℝ} (hc : 0 < c) (hk0 : 0 ≤ kH)
    (hkc : kH ≤ 2 * c) :
    focalHyperbolaNeg c kH = Set.range (focalHyperbolaNegParam c kH) :=
  focalHyperbolaNeg_eq_range hc hk0 hkc

/-! ### Full Untruncated Majorizer `\Phi` and Inclusion `\arg\min \subseteq \Phi` -/

/-- Untruncated majorizer set `\Phi` in `\eqref{eqn:majorizer_concrete_case_1}` specialized to
`rangeDeviationLoss (a m) (y m)`: union of anchors, circles `{x | ‖x - a_m‖ = y_m}`, and
pairwise equal-atom loci `E_{m₁, m₂}` for `m₁ < m₂`. -/
def rangeMajorizer {D M : ℕ} (a : Fin M → EuclideanSpace ℝ (Fin D)) (y : Fin M → ℝ) :
    Set (EuclideanSpace ℝ (Fin D)) :=
  (⋃ m : Fin M, ({a m} ∪ {x | ‖x - a m‖ = y m})) ∪
    (⋃ m₁ : Fin M, ⋃ m₂ : Fin M, ⋃ (_ : m₁ < m₂), equalAtomSet (a m₁) (a m₂) (y m₁) (y m₂))

/-- Definitional unfolding of `rangeMajorizer`. -/
theorem rangeMajorizer_def {D M : ℕ} (a : Fin M → EuclideanSpace ℝ (Fin D)) (y : Fin M → ℝ) :
    rangeMajorizer a y =
      (⋃ m : Fin M, ({a m} ∪ {x | ‖x - a m‖ = y m})) ∪
        (⋃ m₁ : Fin M, ⋃ m₂ : Fin M, ⋃ (_ : m₁ < m₂),
          equalAtomSet (a m₁) (a m₂) (y m₁) (y m₂)) := rfl

@[simp, grind =]
theorem mem_rangeMajorizer_iff {D M : ℕ} (a : Fin M → EuclideanSpace ℝ (Fin D)) (y : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    x ∈ rangeMajorizer a y ↔
      (∃ m, x = a m ∨ ‖x - a m‖ = y m) ∨
      (∃ m₁ m₂, m₁ < m₂ ∧ x ∈ equalAtomSet (a m₁) (a m₂) (y m₁) (y m₂)) := by
  simp only [rangeMajorizer, Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, exists_prop]

/-- **Untruncated 2D Majorization** (`\eqref{eqn:majorization_ineq}`):
when `D ≥ 1`, every global minimizer of `rpteObjective L hL a y` lies in `rangeMajorizer a y`. -/
theorem rpteMinimizers_subset_rangeMajorizer {D M : ℕ} [NeZero D] (L : ℕ) (hL : L < M)
    (a : Fin M → EuclideanSpace ℝ (Fin D)) (y : Fin M → ℝ) :
    rpteMinimizers L hL a y ⊆ rangeMajorizer a y := by
  intro x hx
  have hx' : x ∈ {z | IsMinOn (fun w ↦ percentile L hL fun m ↦ rangeDeviationLoss (a m) (y m) w)
      Set.univ z} := hx
  have hcont : ∀ m : Fin M, Continuous (rangeDeviationLoss (a m) (y m)) :=
    fun m ↦ continuous_rangeDeviationLoss (a m) (y m)
  have hmem := percentile_minimizer_mem_selectorMajorizer L hL hcont hx'
  rw [mem_selectorMajorizer_iff] at hmem
  rw [mem_rangeMajorizer_iff]
  rcases hmem with ⟨m, hdiff, hfderiv⟩ | ⟨m, hnotdiff⟩ | ⟨m₁, m₂, hlt, heq⟩
  · exfalso
    rw [differentiableAt_rangeDeviationLoss_iff] at hdiff
    exact fderiv_rangeDeviationLoss_ne_zero (a m) (y m) x hdiff.1 hdiff.2 hfderiv
  · left
    refine ⟨m, ?_⟩
    have hx_mem : x ∈ {z : EuclideanSpace ℝ (Fin D) |
        ¬ DifferentiableAt ℝ (rangeDeviationLoss (a m) (y m)) z} := hnotdiff
    rw [nonDiffRangeAtom_eq (a m) (y m)] at hx_mem
    simpa [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] using hx_mem
  · right
    exact ⟨m₁, m₂, hlt, heq⟩

end EqualAtomConics

end Papers.arxiv_2307_00548
