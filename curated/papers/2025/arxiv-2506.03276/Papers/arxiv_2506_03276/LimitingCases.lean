module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Gopalakrishnan, Michael Neunteufel,
   "Guided modes of helical waveguides", arXiv:2506.03276 (v1),
   https://arxiv.org/abs/2506.03276v1, DOI: https://doi.org/10.1016/j.wavemoti.2025.103621.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03276.ReducedModelDefs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Toroidal and Upright Limiting Regimes

This module formalizes Sections 4.3 and 4.4 of Jay Gopalakrishnan and Michael Neunteufel,
*"Guided modes of helical waveguides"*, `arXiv:2506.03276v1`, under standard Lean axioms:

1. **Toroidal limiting case** (Section 4.3): exact evaluations at $b_{\mathrm{H}} = 0$ and limits
   as $b_{\mathrm{H}} \to 0$ ($\alpha \to 0^+$ with $b_{\mathrm{H}} = a_{\mathrm{H}} \tan \alpha$),
   equivalence with `SolvesToroidalLinearEigenproblem`, and $Z \cdot \nabla U = 0 \iff
   T(S) \cdot \nabla U = 0$.
2. **Upright limiting cases** (Section 4.4): infinite-pitch limit ($b_{\mathrm{H}} \to +\infty$,
   $\tau \to 0$), vanishing-radius twisted-cylinder limit ($a_{\mathrm{H}} \to 0^+$,
   $\tau \to b_{\mathrm{H}}^{-1}$), rank-one decomposition of $(I + r r^\top)$,
   `SolvesUprightQuadraticEigenproblem`, `SolvesStraightLinearEigenproblem`, and convergence of
   `unbendingMap` to `uprightTwistMap`.

## Main declarations

- `Papers.arxiv_2506_03276.toroidalJacobian2D`,
  `Papers.arxiv_2506_03276.SolvesToroidalLinearEigenproblem`,
  `Papers.arxiv_2506_03276.solves2DWeakEigenproblem_toroidal_iff`,
  `Papers.arxiv_2506_03276.toroidal_transversality_iff`.
- `Papers.arxiv_2506_03276.uprightDrift2D`,
  `Papers.arxiv_2506_03276.SolvesUprightQuadraticEigenproblem`,
  `Papers.arxiv_2506_03276.SolvesStraightLinearEigenproblem`,
  `Papers.arxiv_2506_03276.l2Inner_uprightMetric_w12ComplexGrad`,
  `Papers.arxiv_2506_03276.solves2DWeakEigenproblem_zero_left_iff`,
  `Papers.arxiv_2506_03276.solvesUprightQuadraticEigenproblem_zero_iff`,
  `Papers.arxiv_2506_03276.uprightTwistMap`,
  `Papers.arxiv_2506_03276.tendsto_unbendingMap_upright`,
  `Papers.arxiv_2506_03276.bijOn_uprightTwistMap`,
  `Papers.arxiv_2506_03276.isZIndependentOnCylinder_comp_uprightTwistMap`.

## Source correspondence

- `the_text.tex` (`arXiv:2506.03276v1`):
  - Section 4.3 (`\label{sec:torus}`, lines 1040–1097): `tendsto_helixSlopeAngle_toroidal`,
    `tendsto_helixScale_toroidal`, `tendsto_helixTorsion_toroidal`,
    `tendsto_helixCurvature_toroidal`, `toroidalJacobian2D`, `jacobianFactor2D_toroidal`,
    `torsionDrift2D_toroidal`, `reducedMetricMatrix2D_toroidal`,
    `tendsto_jacobianFactor2D_toroidal`, `tendsto_torsionDrift2D_toroidal`,
    `tendsto_reducedMetricMatrix2D_toroidal`, `SolvesToroidalLinearEigenproblem`,
    `solves2DWeakEigenproblem_toroidal_iff`, `toroidal_transversality_iff`.
  - Section 4.4 (`\label{sec:upright-limit}`, lines 1099–1188, Figure 2):
    `tendsto_helixSlopeAngle_atTop`, `tendsto_helixScale_atTop`,
    `tendsto_helixCurvature_atTop`, `tendsto_helixTorsion_atTop`,
    `tendsto_jacobianFactor2D_atTop`, `tendsto_torsionDrift2D_atTop`,
    `tendsto_reducedMetricMatrix2D_atTop`, `uprightDrift2D`, `tendsto_helixSlopeAngle_upright`,
    `tendsto_helixScale_upright`, `tendsto_helixCurvature_upright`,
    `tendsto_helixTorsion_upright`, `tendsto_jacobianFactor2D_upright`,
    `tendsto_torsionDrift2D_upright`, `tendsto_reducedMetricMatrix2D_upright`,
    `SolvesUprightQuadraticEigenproblem`, `SolvesStraightLinearEigenproblem`,
    `l2Inner_uprightMetric_w12ComplexGrad`, `solves2DWeakEigenproblem_zero_left_iff`,
    `solvesUprightQuadraticEigenproblem_zero_iff`, `uprightTwistMap`,
    `tendsto_unbendingMap_upright`, `bijOn_uprightTwistMap`,
    `isZIndependentOnCylinder_comp_uprightTwistMap`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_03276

open Filter InnerProductGeometry Matrix MeasureTheory Set TopologicalSpace Topology WithLp
open scoped ENNReal InnerProductSpace Matrix RealInnerProductSpace

/-! ### Convergence and Coordinate Helpers -/

private lemma tendsto_vec2 {α : Type*} {l : Filter α} {f g : α → ℝ} {a b : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun t ↦ vec2 (f t) (g t)) l (𝓝 (vec2 a b)) := by
  have hpi : Tendsto (fun t ↦ (![f t, g t] : Fin 2 → ℝ)) l (𝓝 ![a, b]) :=
    tendsto_pi_nhds.mpr fun i ↦ by fin_cases i <;> simpa using ‹_›
  simp_rw [vec2_def]
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).tendsto ![a, b]).comp hpi

private lemma tendsto_vec3 {α : Type*} {l : Filter α} {f g h : α → ℝ} {a b c : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hh : Tendsto h l (𝓝 c)) :
    Tendsto (fun t ↦ vec3 (f t) (g t) (h t)) l (𝓝 (vec3 a b c)) := by
  have hpi : Tendsto (fun t ↦ (![f t, g t, h t] : Fin 3 → ℝ)) l (𝓝 ![a, b, c]) :=
    tendsto_pi_nhds.mpr fun i ↦ by fin_cases i <;> simpa using ‹_›
  simp_rw [vec3_def]
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).tendsto ![a, b, c]).comp hpi

private lemma tendsto_matrix2 {α : Type*} {l : Filter α}
    {M : α → Matrix (Fin 2) (Fin 2) ℝ} {L : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : Tendsto (fun t ↦ M t 0 0) l (𝓝 (L 0 0)))
    (h01 : Tendsto (fun t ↦ M t 0 1) l (𝓝 (L 0 1)))
    (h10 : Tendsto (fun t ↦ M t 1 0) l (𝓝 (L 1 0)))
    (h11 : Tendsto (fun t ↦ M t 1 1) l (𝓝 (L 1 1))) :
    Tendsto M l (𝓝 L) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> assumption

private lemma tendsto_jacobianFactor2D_of_tendsto {α : Type*} {l : Filter α}
    {fa fb : α → ℝ} {κ₀ : ℝ} (x : Vec2)
    (hκ : Tendsto (fun t ↦ helixCurvature (fa t) (fb t)) l (𝓝 κ₀)) :
    Tendsto (fun t ↦ jacobianFactor2D (fa t) (fb t) x) l (𝓝 |1 - x 0 * κ₀|) := by
  simp_rw [jacobianFactor2D_def]
  exact ((tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := x 0)).mul hκ)).abs

private lemma tendsto_torsionDrift2D_of_tendsto {α : Type*} {l : Filter α}
    {fa fb : α → ℝ} {J₀ τ₀ : ℝ} (x : Vec2) (hJ_ne : J₀ ≠ 0)
    (hJ : Tendsto (fun t ↦ jacobianFactor2D (fa t) (fb t) x) l (𝓝 J₀))
    (hτ : Tendsto (fun t ↦ helixTorsion (fa t) (fb t)) l (𝓝 τ₀)) :
    Tendsto (fun t ↦ torsionDrift2D (fa t) (fb t) x) l
      (𝓝 ((J₀⁻¹ ^ 2) • vec2 (τ₀ * x 1) (-(τ₀ * x 0)))) := by
  simp_rw [torsionDrift2D_def]
  exact ((hJ.inv₀ hJ_ne).pow 2).smul
    (tendsto_vec2 (hτ.mul (tendsto_const_nhds (x := x 1)))
      (hτ.mul (tendsto_const_nhds (x := x 0))).neg)

private lemma tendsto_reducedMetricMatrix2D_of_tendsto {α : Type*} {l : Filter α}
    {fa fb : α → ℝ} {J₀ τ₀ : ℝ} (x : Vec2) (hJ_ne : J₀ ≠ 0)
    (hJ : Tendsto (fun t ↦ jacobianFactor2D (fa t) (fb t) x) l (𝓝 J₀))
    (hτ : Tendsto (fun t ↦ helixTorsion (fa t) (fb t)) l (𝓝 τ₀)) :
    Tendsto (fun t ↦ reducedMetricMatrix2D (fa t) (fb t) x) l
      (𝓝 (Matrix.of
        ![![1 + J₀⁻¹ ^ 2 * τ₀ ^ 2 * x 1 ^ 2, -(J₀⁻¹ ^ 2 * τ₀ ^ 2 * x 0 * x 1)],
          ![-(J₀⁻¹ ^ 2 * τ₀ ^ 2 * x 0 * x 1), 1 + J₀⁻¹ ^ 2 * τ₀ ^ 2 * x 0 ^ 2]])) := by
  have hinv2 := (hJ.inv₀ hJ_ne).pow 2
  have hτ2 := hτ.pow 2
  have hdiag : ∀ c : ℝ, Tendsto
      (fun t ↦ (jacobianFactor2D (fa t) (fb t) x)⁻¹ ^ 2 *
        (jacobianFactor2D (fa t) (fb t) x ^ 2 + helixTorsion (fa t) (fb t) ^ 2 * c)) l
      (𝓝 (1 + J₀⁻¹ ^ 2 * τ₀ ^ 2 * c)) := fun c ↦ by
    have h := hinv2.mul ((hJ.pow 2).add (hτ2.mul (tendsto_const_nhds (x := c))))
    have hval : J₀⁻¹ ^ 2 * (J₀ ^ 2 + τ₀ ^ 2 * c) = 1 + J₀⁻¹ ^ 2 * τ₀ ^ 2 * c := by
      have h1 : J₀⁻¹ ^ 2 * J₀ ^ 2 = 1 := by
        rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hJ_ne)]
      linear_combination h1
    rwa [hval] at h
  have hoff : Tendsto
      (fun t ↦ (jacobianFactor2D (fa t) (fb t) x)⁻¹ ^ 2 *
        (-(helixTorsion (fa t) (fb t) ^ 2 * x 0 * x 1))) l
      (𝓝 (-(J₀⁻¹ ^ 2 * τ₀ ^ 2 * x 0 * x 1))) := by
    have h := hinv2.mul (((hτ2.mul (tendsto_const_nhds (x := x 0))).mul
      (tendsto_const_nhds (x := x 1))).neg)
    have hval : J₀⁻¹ ^ 2 * -(τ₀ ^ 2 * x 0 * x 1) = -(J₀⁻¹ ^ 2 * τ₀ ^ 2 * x 0 * x 1) := by ring
    rwa [hval] at h
  refine tendsto_matrix2 ?_ ?_ ?_ ?_
  · exact (hdiag (x 1 ^ 2)).congr fun t ↦ by simp [reducedMetricMatrix2D_def]
  · exact hoff.congr fun t ↦ by simp [reducedMetricMatrix2D_def]
  · exact hoff.congr fun t ↦ by simp [reducedMetricMatrix2D_def]
  · exact (hdiag (x 0 ^ 2)).congr fun t ↦ by simp [reducedMetricMatrix2D_def]

private lemma tendsto_mul_tan_nhdsGT_zero (aH : ℝ) :
    Tendsto (fun α : ℝ ↦ aH * Real.tan α) (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousAt Real.tan 0 := by
    rw [funext Real.tan_eq_sin_div_cos]
    exact Real.continuous_sin.continuousAt.div Real.continuous_cos.continuousAt (by norm_num)
  have htan : Tendsto Real.tan (𝓝 0) (𝓝 0) := by simpa using hcont.tendsto
  exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (tendsto_const_nhds (x := aH)).mul htan)

private lemma abs_coord_lt_of_mem_crossSectionDiskSet {R : ℝ} (hR : 0 < R) {x : Vec2}
    (hx : x ∈ crossSectionDiskSet R) (i : Fin 2) : |x i| < R := by
  rw [mem_crossSectionDiskSet_iff] at hx
  refine (sq_lt_sq₀ (abs_nonneg _) hR.le).mp ?_
  rw [sq_abs]; fin_cases i <;> dsimp <;> linarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma abs_coord_le_abs_of_mem_crossSectionDiskSet {R : ℝ} {x : Vec2}
    (hx : x ∈ crossSectionDiskSet R) (i : Fin 2) : |x i| ≤ |R| := by
  rw [mem_crossSectionDiskSet_iff] at hx
  refine (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp ?_
  rw [sq_abs, sq_abs]; fin_cases i <;> dsimp <;> linarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-! ### 1. Toroidal Limiting Case (Section 4.3) -/

/-- At $b_{\mathrm{H}} = 0$, the helix slope angle vanishes. -/
@[simp] theorem helixSlopeAngle_zero_right (aH : ℝ) : helixSlopeAngle aH 0 = 0 := by
  simp [helixSlopeAngle_def]

/-- For $a_{\mathrm{H}} \ge 0$ and $b_{\mathrm{H}} = 0$, $l = a_{\mathrm{H}}$. -/
theorem helixScale_zero_right {aH : ℝ} (ha : 0 ≤ aH) : helixScale aH 0 = aH := by
  simp [helixScale_def, Real.sqrt_sq ha]

/-- At $b_{\mathrm{H}} = 0$, the Frenet torsion vanishes. -/
@[simp] theorem helixTorsion_zero_right (aH : ℝ) : helixTorsion aH 0 = 0 := by
  simp [helixTorsion_def]

/-- At $b_{\mathrm{H}} = 0$, the helix curvature equals $a_{\mathrm{H}}^{-1}$. -/
@[simp] theorem helixCurvature_zero_right (aH : ℝ) : helixCurvature aH 0 = aH⁻¹ := by
  by_cases ha : aH = 0
  · subst ha; simp [helixCurvature_def]
  · rw [helixCurvature_def, zero_pow two_ne_zero, add_zero, sq, div_mul_cancel_left₀ ha]

/-- Parameterizing $b_{\mathrm{H}} = a_{\mathrm{H}} \tan \alpha$ recovers `helixSlopeAngle`. -/
theorem helixSlopeAngle_mul_tan {aH α : ℝ} (ha : 0 < aH) (hα₁ : -(Real.pi / 2) < α)
    (hα₂ : α < Real.pi / 2) : helixSlopeAngle aH (aH * Real.tan α) = α := by
  rw [helixSlopeAngle_def, mul_div_cancel_left₀ _ ha.ne', Real.arctan_tan hα₁ hα₂]

/-- Toroidal limit of `helixSlopeAngle`: $\alpha \to 0$ as $b_{\mathrm{H}} \to 0$. -/
theorem tendsto_helixSlopeAngle_toroidal (aH : ℝ) :
    Tendsto (helixSlopeAngle aH) (𝓝 0) (𝓝 0) := by
  have hcont : Continuous (helixSlopeAngle aH) := by
    rw [funext (helixSlopeAngle_def aH)]
    exact Real.continuous_arctan.comp (continuous_id.div_const aH)
  simpa [helixSlopeAngle_zero_right] using hcont.tendsto 0

/-- Toroidal limit of `helixScale`: $l \to a_{\mathrm{H}}$ as $b_{\mathrm{H}} \to 0$. -/
theorem tendsto_helixScale_toroidal {aH : ℝ} (ha : 0 ≤ aH) :
    Tendsto (helixScale aH) (𝓝 0) (𝓝 aH) := by
  have hcont : Continuous (helixScale aH) := by
    rw [funext (helixScale_def aH)]
    exact Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
  simpa [helixScale_zero_right ha] using hcont.tendsto 0

/-- Toroidal limit of `helixTorsion`: $\tau \to 0$ as $b_{\mathrm{H}} \to 0$
($a_{\mathrm{H}} > 0$). -/
theorem tendsto_helixTorsion_toroidal {aH : ℝ} (ha : 0 < aH) :
    Tendsto (helixTorsion aH) (𝓝 0) (𝓝 0) := by
  have hcont : Continuous (helixTorsion aH) := by
    rw [funext (helixTorsion_def aH)]
    exact continuous_id.div (continuous_const.add (continuous_id.pow 2)) fun x ↦ by positivity
  simpa [helixTorsion_zero_right] using hcont.tendsto 0

/-- Toroidal limit of `helixCurvature`: $\kappa \to a_{\mathrm{H}}^{-1}$ as
$b_{\mathrm{H}} \to 0$. -/
theorem tendsto_helixCurvature_toroidal {aH : ℝ} (ha : 0 < aH) :
    Tendsto (helixCurvature aH) (𝓝 0) (𝓝 aH⁻¹) := by
  rw [funext (helixCurvature_def aH)]
  have hden : (aH ^ 2 + (0 : ℝ) ^ 2) ≠ 0 := by positivity
  have h := (tendsto_const_nhds (x := aH)).div
    ((tendsto_const_nhds (x := aH ^ 2)).add (tendsto_id.pow 2)) hden
  have hval : aH / (aH ^ 2 + 0 ^ 2) = aH⁻¹ := by
    rw [zero_pow two_ne_zero, add_zero, sq, div_mul_cancel_left₀ ha.ne']
  rwa [hval] at h

/-- Slope-angle toroidal limit
$l(a_{\mathrm{H}}, a_{\mathrm{H}} \tan \alpha) \to a_{\mathrm{H}}$. -/
theorem tendsto_helixScale_mul_tan {aH : ℝ} (ha : 0 < aH) :
    Tendsto (fun α ↦ helixScale aH (aH * Real.tan α)) (𝓝[>] 0) (𝓝 aH) :=
  (tendsto_helixScale_toroidal ha.le).comp (tendsto_mul_tan_nhdsGT_zero aH)

/-- Slope-angle toroidal limit $\tau(a_{\mathrm{H}}, a_{\mathrm{H}} \tan \alpha) \to 0$. -/
theorem tendsto_helixTorsion_mul_tan {aH : ℝ} (ha : 0 < aH) :
    Tendsto (fun α ↦ helixTorsion aH (aH * Real.tan α)) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_helixTorsion_toroidal ha).comp (tendsto_mul_tan_nhdsGT_zero aH)

/-- Slope-angle toroidal limit $\kappa(a_{\mathrm{H}}, a_{\mathrm{H}} \tan \alpha) \to
a_{\mathrm{H}}^{-1}$. -/
theorem tendsto_helixCurvature_mul_tan {aH : ℝ} (ha : 0 < aH) :
    Tendsto (fun α ↦ helixCurvature aH (aH * Real.tan α)) (𝓝[>] 0) (𝓝 aH⁻¹) :=
  (tendsto_helixCurvature_toroidal ha).comp (tendsto_mul_tan_nhdsGT_zero aH)

/-- Limiting 2D Jacobian factor $J_{\mathrm{tor}}(\hat x, \hat y) = 1 - \hat x / a_{\mathrm{H}}$. -/
noncomputable def toroidalJacobian2D (aH : ℝ) (x : Vec2) : ℝ := 1 - x 0 / aH

theorem toroidalJacobian2D_def (aH : ℝ) (x : Vec2) :
    toroidalJacobian2D aH x = 1 - x 0 / aH := by rfl

/-- On `crossSectionDiskSet R` ($0 < R < a_{\mathrm{H}}$), `toroidalJacobian2D` is positive. -/
theorem toroidalJacobian2D_pos {aH R : ℝ} (hR : 0 < R) (hRa : R < aH) {x : Vec2}
    (hx : x ∈ crossSectionDiskSet R) : 0 < toroidalJacobian2D aH x := by
  have ha : 0 < aH := hR.trans hRa
  have hx0 : x 0 < aH :=
    (le_abs_self (x 0)).trans_lt ((abs_coord_lt_of_mem_crossSectionDiskSet hR hx 0).trans hRa)
  have hdiv : x 0 / aH < 1 := (div_lt_one ha).mpr hx0
  rw [toroidalJacobian2D_def]; linarith

/-- Evaluation of `jacobianFactor2D` at $b_{\mathrm{H}} = 0$ ($0 < R < a_{\mathrm{H}}$). -/
theorem jacobianFactor2D_toroidal {aH R : ℝ} (hR : 0 < R) (hRa : R < aH) {x : Vec2}
    (hx : x ∈ crossSectionDiskSet R) : jacobianFactor2D aH 0 x = 1 - x 0 / aH := by
  rw [jacobianFactor2D_def, helixCurvature_zero_right, ← div_eq_mul_inv, ← toroidalJacobian2D_def,
    abs_of_pos (toroidalJacobian2D_pos hR hRa hx), toroidalJacobian2D_def]

/-- Evaluation of `torsionDrift2D` at $b_{\mathrm{H}} = 0$: $r = 0$. -/
@[simp] theorem torsionDrift2D_toroidal (aH : ℝ) (x : Vec2) : torsionDrift2D aH 0 x = 0 := by
  ext i; fin_cases i <;> simp

/-- Evaluation of `reducedMetricMatrix2D` at $b_{\mathrm{H}} = 0$ ($0 < R < a_{\mathrm{H}}$). -/
theorem reducedMetricMatrix2D_toroidal {aH R : ℝ} (hR : 0 < R) (hRa : R < aH) {x : Vec2}
    (hx : x ∈ crossSectionDiskSet R) : reducedMetricMatrix2D aH 0 x = 1 := by
  have hJ : jacobianFactor2D aH 0 x ≠ 0 := by
    rw [jacobianFactor2D_toroidal hR hRa hx, ← toroidalJacobian2D_def]
    exact (toroidalJacobian2D_pos hR hRa hx).ne'
  rw [reducedMetricMatrix2D_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [helixTorsion_zero_right, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hJ)]

/-- Toroidal limit $J \to 1 - \hat x / a_{\mathrm{H}}$ as $b_{\mathrm{H}} \to 0$. -/
theorem tendsto_jacobianFactor2D_toroidal {aH R : ℝ} (hR : 0 < R) (hRa : R < aH) {x : Vec2}
    (hx : x ∈ crossSectionDiskSet R) :
    Tendsto (fun bH ↦ jacobianFactor2D aH bH x) (𝓝 0) (𝓝 (1 - x 0 / aH)) := by
  have h := tendsto_jacobianFactor2D_of_tendsto x (tendsto_helixCurvature_toroidal (hR.trans hRa))
  have hval : |1 - x 0 * aH⁻¹| = 1 - x 0 / aH := by
    rw [← div_eq_mul_inv, ← toroidalJacobian2D_def, abs_of_pos (toroidalJacobian2D_pos hR hRa hx),
      toroidalJacobian2D_def]
  rwa [hval] at h

/-- Toroidal limit $r \to 0$ as $b_{\mathrm{H}} \to 0$ on `crossSectionDiskSet R`. -/
theorem tendsto_torsionDrift2D_toroidal {aH R : ℝ} (hR : 0 < R) (hRa : R < aH) {x : Vec2}
    (hx : x ∈ crossSectionDiskSet R) :
    Tendsto (fun bH ↦ torsionDrift2D aH bH x) (𝓝 0) (𝓝 0) := by
  have hJ_ne : 1 - x 0 / aH ≠ 0 := by
    rw [← toroidalJacobian2D_def]; exact (toroidalJacobian2D_pos hR hRa hx).ne'
  have h := tendsto_torsionDrift2D_of_tendsto x hJ_ne
    (tendsto_jacobianFactor2D_toroidal hR hRa hx) (tendsto_helixTorsion_toroidal (hR.trans hRa))
  have hz : ((1 - x 0 / aH)⁻¹ ^ 2) • vec2 (0 * x 1) (-(0 * x 0)) = (0 : Vec2) := by
    ext i; fin_cases i <;> simp
  rwa [hz] at h

/-- Toroidal limit $\mathcal{A} \to I_{2 \times 2}$ as $b_{\mathrm{H}} \to 0$. -/
theorem tendsto_reducedMetricMatrix2D_toroidal {aH R : ℝ} (hR : 0 < R) (hRa : R < aH) {x : Vec2}
    (hx : x ∈ crossSectionDiskSet R) :
    Tendsto (fun bH ↦ reducedMetricMatrix2D aH bH x) (𝓝 0) (𝓝 1) := by
  have hJ_ne : 1 - x 0 / aH ≠ 0 := by
    rw [← toroidalJacobian2D_def]; exact (toroidalJacobian2D_pos hR hRa hx).ne'
  have h := tendsto_reducedMetricMatrix2D_of_tendsto x hJ_ne
    (tendsto_jacobianFactor2D_toroidal hR hRa hx) (tendsto_helixTorsion_toroidal (hR.trans hRa))
  have hone : Matrix.of
      ![![1 + (1 - x 0 / aH)⁻¹ ^ 2 * 0 ^ 2 * x 1 ^ 2,
          -((1 - x 0 / aH)⁻¹ ^ 2 * 0 ^ 2 * x 0 * x 1)],
        ![-((1 - x 0 / aH)⁻¹ ^ 2 * 0 ^ 2 * x 0 * x 1),
          1 + (1 - x 0 / aH)⁻¹ ^ 2 * 0 ^ 2 * x 0 ^ 2]] = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rwa [hone] at h

/-- Slope-angle toroidal limit of `jacobianFactor2D` ($\alpha \to 0^+$). -/
theorem tendsto_jacobianFactor2D_mul_tan {aH R : ℝ} (hR : 0 < R) (hRa : R < aH) {x : Vec2}
    (hx : x ∈ crossSectionDiskSet R) :
    Tendsto (fun α ↦ jacobianFactor2D aH (aH * Real.tan α) x) (𝓝[>] 0) (𝓝 (1 - x 0 / aH)) :=
  (tendsto_jacobianFactor2D_toroidal hR hRa hx).comp (tendsto_mul_tan_nhdsGT_zero aH)

/-- Slope-angle toroidal limit of `torsionDrift2D` ($\alpha \to 0^+$). -/
theorem tendsto_torsionDrift2D_mul_tan {aH R : ℝ} (hR : 0 < R) (hRa : R < aH) {x : Vec2}
    (hx : x ∈ crossSectionDiskSet R) :
    Tendsto (fun α ↦ torsionDrift2D aH (aH * Real.tan α) x) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_torsionDrift2D_toroidal hR hRa hx).comp (tendsto_mul_tan_nhdsGT_zero aH)

/-- Slope-angle toroidal limit of `reducedMetricMatrix2D` ($\alpha \to 0^+$). -/
theorem tendsto_reducedMetricMatrix2D_mul_tan {aH R : ℝ} (hR : 0 < R) (hRa : R < aH) {x : Vec2}
    (hx : x ∈ crossSectionDiskSet R) :
    Tendsto (fun α ↦ reducedMetricMatrix2D aH (aH * Real.tan α) x) (𝓝[>] 0) (𝓝 1) :=
  (tendsto_reducedMetricMatrix2D_toroidal hR hRa hx).comp (tendsto_mul_tan_nhdsGT_zero aH)

/-- Weak 2D linear eigenproblem on $H_0^1(\hat D)$ for a toroidal waveguide
($b_{\mathrm{H}} = 0$, $J = 1 - \hat x / a_{\mathrm{H}}$). -/
def SolvesToroidalLinearEigenproblem (aH R k : ℝ) (n2D : Vec2 → ℝ) (β : ℝ)
    (Uhat : TauCeti.W12Complex volume (crossSectionDisk R)) : Prop :=
  Uhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R) ∧
    ∀ Vhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R),
      l2Inner (crossSectionDiskSet R)
          (fun x ↦ (toroidalJacobian2D aH x : ℂ) • w12ComplexGrad Uhat x) (w12ComplexGrad Vhat) -
        l2Inner (crossSectionDiskSet R) (fun x ↦ ((toroidalJacobian2D aH x * k ^ 2 * n2D x ^ 2 :
          ℝ) : ℂ) * TauCeti.W12Complex.value Uhat x) (TauCeti.W12Complex.value Vhat) =
        -((β : ℂ) ^ 2) * l2Inner (crossSectionDiskSet R)
          (fun x ↦ ((toroidalJacobian2D aH x)⁻¹ : ℂ) * TauCeti.W12Complex.value Uhat x)
          (TauCeti.W12Complex.value Vhat)

theorem solvesToroidalLinearEigenproblem_def (aH R k : ℝ) (n2D : Vec2 → ℝ) (β : ℝ)
    (Uhat : TauCeti.W12Complex volume (crossSectionDisk R)) :
    SolvesToroidalLinearEigenproblem aH R k n2D β Uhat =
      (Uhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R) ∧
        ∀ Vhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R),
          l2Inner (crossSectionDiskSet R) (fun x ↦ (toroidalJacobian2D aH x : ℂ) •
              w12ComplexGrad Uhat x) (w12ComplexGrad Vhat) -
            l2Inner (crossSectionDiskSet R) (fun x ↦ ((toroidalJacobian2D aH x * k ^ 2 *
              n2D x ^ 2 : ℝ) : ℂ) * TauCeti.W12Complex.value Uhat x)
              (TauCeti.W12Complex.value Vhat) =
            -((β : ℂ) ^ 2) * l2Inner (crossSectionDiskSet R)
              (fun x ↦ ((toroidalJacobian2D aH x)⁻¹ : ℂ) * TauCeti.W12Complex.value Uhat x)
              (TauCeti.W12Complex.value Vhat)) := by rfl

@[simp] theorem solvesToroidalLinearEigenproblem_iff {aH R k : ℝ} {n2D : Vec2 → ℝ} {β : ℝ}
    {Uhat : TauCeti.W12Complex volume (crossSectionDisk R)} :
    SolvesToroidalLinearEigenproblem aH R k n2D β Uhat ↔
      Uhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R) ∧
        ∀ Vhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R),
          l2Inner (crossSectionDiskSet R) (fun x ↦ (toroidalJacobian2D aH x : ℂ) •
              w12ComplexGrad Uhat x) (w12ComplexGrad Vhat) -
            l2Inner (crossSectionDiskSet R) (fun x ↦ ((toroidalJacobian2D aH x * k ^ 2 *
              n2D x ^ 2 : ℝ) : ℂ) * TauCeti.W12Complex.value Uhat x)
              (TauCeti.W12Complex.value Vhat) =
            -((β : ℂ) ^ 2) * l2Inner (crossSectionDiskSet R)
              (fun x ↦ ((toroidalJacobian2D aH x)⁻¹ : ℂ) * TauCeti.W12Complex.value Uhat x)
              (TauCeti.W12Complex.value Vhat) := by rfl

private lemma realMatMulCVec_one {d : ℕ} (w : CVec d) :
    realMatMulCVec (1 : Matrix (Fin d) (Fin d) ℝ) w = w := by
  ext i; simp [realMatMulCVec_apply, Matrix.one_apply, apply_ite Complex.ofReal]

/-- At $b_{\mathrm{H}} = 0$, the gyroscopic sesquilinear form `sesqB2D` vanishes identically. -/
@[simp] theorem sesqB2D_toroidal (aH R : ℝ)
    (Uhat Vhat : TauCeti.W12Complex volume (crossSectionDisk R)) :
    sesqB2D aH 0 R Uhat Vhat = 0 := by
  rw [sesqB2D_def]
  have hz : ∀ W : TauCeti.W12Complex volume (crossSectionDisk R),
      (fun x ↦ realDotCVec (torsionDrift2D aH 0 x) (w12ComplexGrad W x)) = 0 := fun W ↦ by
    ext x; simp [realDotCVec_def]
  have hz' : (fun x ↦ (jacobianFactor2D aH 0 x : ℂ) *
      realDotCVec (torsionDrift2D aH 0 x) (w12ComplexGrad Uhat x)) = 0 := by
    ext x; simp [realDotCVec_def]
  rw [hz Vhat, hz', l2Inner_zero_right, l2Inner_zero_left, sub_zero, mul_zero]

/-- Equivalence between `Solves2DWeakEigenproblem` at $b_{\mathrm{H}} = 0$ and
`SolvesToroidalLinearEigenproblem` for $0 < R < a_{\mathrm{H}}$. -/
theorem solves2DWeakEigenproblem_toroidal_iff {aH R : ℝ} (hR : 0 < R) (hRa : R < aH)
    (k : ℝ) (n2D : Vec2 → ℝ) (β : ℝ) (Uhat : TauCeti.W12Complex volume (crossSectionDisk R)) :
    Solves2DWeakEigenproblem aH 0 R k n2D β Uhat ↔
      SolvesToroidalLinearEigenproblem aH R k n2D β Uhat := by
  rw [solves2DWeakEigenproblem_iff, solvesToroidalLinearEigenproblem_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun Vhat _ ↦ ?_
  have hm := (isOpen_crossSectionDiskSet R).measurableSet
  have hA1 : l2Inner (crossSectionDiskSet R) (fun x ↦ (jacobianFactor2D aH 0 x : ℂ) •
        realMatMulCVec (reducedMetricMatrix2D aH 0 x) (w12ComplexGrad Uhat x))
        (w12ComplexGrad Vhat) =
      l2Inner (crossSectionDiskSet R) (fun x ↦ (toroidalJacobian2D aH x : ℂ) •
        w12ComplexGrad Uhat x) (w12ComplexGrad Vhat) :=
    l2Inner_congr_ae ((ae_restrict_mem hm).mono fun x hx ↦ by
      dsimp only; rw [jacobianFactor2D_toroidal hR hRa hx, reducedMetricMatrix2D_toroidal hR hRa hx,
        realMatMulCVec_one, ← toroidalJacobian2D_def]) EventuallyEq.rfl
  have hA2 : l2Inner (crossSectionDiskSet R) (fun x ↦ ((jacobianFactor2D aH 0 x * k ^ 2 *
        n2D x ^ 2 : ℝ) : ℂ) * TauCeti.W12Complex.value Uhat x) (TauCeti.W12Complex.value Vhat) =
      l2Inner (crossSectionDiskSet R) (fun x ↦ ((toroidalJacobian2D aH x * k ^ 2 *
        n2D x ^ 2 : ℝ) : ℂ) * TauCeti.W12Complex.value Uhat x) (TauCeti.W12Complex.value Vhat) :=
    l2Inner_congr_ae ((ae_restrict_mem hm).mono fun x hx ↦ by
      dsimp only; rw [jacobianFactor2D_toroidal hR hRa hx, ← toroidalJacobian2D_def])
      EventuallyEq.rfl
  have hC : sesqC2D aH 0 R Uhat Vhat = l2Inner (crossSectionDiskSet R)
      (fun x ↦ ((toroidalJacobian2D aH x)⁻¹ : ℂ) * TauCeti.W12Complex.value Uhat x)
      (TauCeti.W12Complex.value Vhat) := by
    rw [sesqC2D_def]
    exact l2Inner_congr_ae ((ae_restrict_mem hm).mono fun x hx ↦ by
      dsimp only; rw [jacobianFactor2D_toroidal hR hRa hx, ← toroidalJacobian2D_def])
      EventuallyEq.rfl
  rw [sesqA2D_def, sesqB2D_toroidal, mul_zero, add_zero, hA1, hA2, hC]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Transverse radial distance identity: for $p \in \Omega$, the squared cross-sectional norm of
`unbendingInv aH bH R p` equals $\|p - \gamma(S(p))\|^2$. -/
theorem unbendingInv_norm_sq_eq {aH bH R : ℝ} (ha : 0 < aH) {p : Vec3}
    (hp : p ∈ helicalWaveguideSet aH bH R) :
    unbendingInv aH bH R p 0 ^ 2 + unbendingInv aH bH R p 1 ^ 2 =
      ‖p - helix aH bH (arclengthPhase aH bH R p)‖ ^ 2 := by
  let s := arclengthPhase aH bH R p
  obtain ⟨horth, _⟩ := mem_transverseDisk_iff.mp (mem_transverseDisk_arclengthPhase hp)
  have hfr := isRightHandedFrame3_helix ha bH s
  let v := p - helix aH bH s
  have hv : v = ⟪helixNormal aH bH s, v⟫ • helixNormal aH bH s +
      ⟪helixBinormal aH bH s, v⟫ • helixBinormal aH bH s := by
    have htv : ⟪helixTangent aH bH s, v⟫ = 0 := by rw [real_inner_comm]; exact horth
    simpa [htv] using hfr.eq_inner_smul_add v
  rw [unbendingInv_zero, unbendingInv_one]
  change ⟪v, helixNormal aH bH s⟫ ^ 2 + ⟪v, helixBinormal aH bH s⟫ ^ 2 = ‖v‖ ^ 2
  conv_rhs => rw [hv]
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    hfr.inner_n_n, hfr.inner_n_b, hfr.inner_b_n, hfr.inner_b_b,
    real_inner_comm (helixNormal aH bH s) v, real_inner_comm (helixBinormal aH bH s) v]
  ring

/-- Every $p \in \Omega$ maps under `unbendingInv aH bH R` into `straightCylinderSet R`. -/
theorem unbendingInv_mem_straightCylinderSet_of_mem {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    {p : Vec3} (hp : p ∈ helicalWaveguideSet aH bH R) :
    unbendingInv aH bH R p ∈ straightCylinderSet R := by
  obtain ⟨_, hlt⟩ := mem_transverseDisk_iff.mp (mem_transverseDisk_arclengthPhase hp)
  rw [mem_straightCylinderSet_iff, unbendingInv_norm_sq_eq ha hp]
  exact (sq_lt_sq₀ (norm_nonneg _) hR.le).mpr hlt

/-- At $b_{\mathrm{H}} = 0$, `helicalTransverseField` reduces to $(1 - \hat x / a_{\mathrm{H}})
T(S(p))$. -/
theorem helicalTransverseField_toroidal (aH R : ℝ) (p : Vec3) :
    helicalTransverseField aH 0 R p =
      (1 - unbendingInv aH 0 R p 0 / aH) • helixTangent aH 0 (arclengthPhase aH 0 R p) := by
  rw [helicalTransverseField_apply, helixTorsion_zero_right, helixCurvature_zero_right,
    unbendingInv_two, ← div_eq_mul_inv]
  module

/-- For $0 < R < a_{\mathrm{H}}$ and $p \in \Omega$, $1 - \Phi^{-1}(p)_0 / a_{\mathrm{H}} > 0$. -/
theorem one_sub_unbendingInv_div_pos {aH R : ℝ} (hR : 0 < R) (hRa : R < aH) {p : Vec3}
    (hp : p ∈ helicalWaveguideSet aH 0 R) : 0 < 1 - unbendingInv aH 0 R p 0 / aH := by
  have ha : 0 < aH := hR.trans hRa
  have hq := unbendingInv_mem_straightCylinderSet_of_mem ha hR hp
  have hlt : unbendingInv aH 0 R p 0 < aH :=
    (le_abs_self _).trans_lt ((abs_zero_lt_of_mem_straightCylinderSet hR hq).trans hRa)
  linarith [(div_lt_one ha).mpr hlt]

/-- Torsion-free transversality reduction at $b_{\mathrm{H}} = 0$ ($0 < R < a_{\mathrm{H}}$):
$Z(p) \cdot \nabla U(p) = 0 \iff T(S(p)) \cdot \nabla U(p) = 0$. -/
theorem toroidal_transversality_iff {aH R : ℝ} (hR : 0 < R) (hRa : R < aH) {p : Vec3}
    (hp : p ∈ helicalWaveguideSet aH 0 R) (U : Vec3 → ℂ) :
    realDotCVec (helicalTransverseField aH 0 R p) (cgrad U p) = 0 ↔
      realDotCVec (helixTangent aH 0 (arclengthPhase aH 0 R p)) (cgrad U p) = 0 := by
  have hne : ((1 - unbendingInv aH 0 R p 0 / aH : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (one_sub_unbendingInv_div_pos hR hRa hp).ne'
  have hscale : realDotCVec (helicalTransverseField aH 0 R p) (cgrad U p) =
      ((1 - unbendingInv aH 0 R p 0 / aH : ℝ) : ℂ) *
        realDotCVec (helixTangent aH 0 (arclengthPhase aH 0 R p)) (cgrad U p) := by
    rw [helicalTransverseField_toroidal, realDotCVec_def, realDotCVec_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_assoc]
  rw [hscale, mul_eq_zero, or_iff_right hne]

/-! ### 2. Upright Limiting Cases (Section 4.4) -/

/-- First upright regime ($a_{\mathrm{H}} > 0$ fixed, $b_{\mathrm{H}} \to +\infty$):
$\alpha \to \pi / 2$. -/
theorem tendsto_helixSlopeAngle_atTop {aH : ℝ} (ha : 0 < aH) :
    Tendsto (helixSlopeAngle aH) atTop (𝓝 (Real.pi / 2)) := by
  rw [funext (helixSlopeAngle_def aH)]
  exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (tendsto_id.atTop_div_const ha)

/-- First upright regime ($b_{\mathrm{H}} \to +\infty$): $l \to +\infty$. -/
theorem tendsto_helixScale_atTop (aH : ℝ) : Tendsto (helixScale aH) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with bH hbH
  rw [id_eq, helixScale_def]
  exact (Real.sqrt_sq hbH).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg aH)))

/-- First upright regime ($b_{\mathrm{H}} \to +\infty$): $\kappa \to 0$. -/
theorem tendsto_helixCurvature_atTop (aH : ℝ) : Tendsto (helixCurvature aH) atTop (𝓝 0) := by
  rw [funext (helixCurvature_def aH)]
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_left atTop (aH ^ 2) (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))

/-- First upright regime ($b_{\mathrm{H}} \to +\infty$): $\tau \to 0$. -/
theorem tendsto_helixTorsion_atTop (aH : ℝ) : Tendsto (helixTorsion aH) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.mp (eventually_ge_atTop (1 : ℝ)) (Eventually.of_forall
      fun bH _ ↦ by rw [helixTorsion_def]; positivity))
    (Eventually.mp (eventually_ge_atTop (1 : ℝ)) (Eventually.of_forall fun bH hbH ↦ ?_))
    tendsto_inv_atTop_zero
  rw [helixTorsion_def]
  have hbH_pos : 0 < bH := zero_lt_one.trans_le hbH
  calc
    bH / (aH ^ 2 + bH ^ 2) ≤ bH / bH ^ 2 :=
      div_le_div_of_nonneg_left hbH_pos.le (sq_pos_of_pos hbH_pos)
        (le_add_of_nonneg_left (sq_nonneg aH))
    _ = bH⁻¹ := by rw [sq, div_mul_cancel_left₀ hbH_pos.ne']

/-- Pointwise limit $J \to 1$ in the first upright regime ($b_{\mathrm{H}} \to +\infty$). -/
theorem tendsto_jacobianFactor2D_atTop (aH : ℝ) (x : Vec2) :
    Tendsto (fun bH ↦ jacobianFactor2D aH bH x) atTop (𝓝 1) := by
  simpa using tendsto_jacobianFactor2D_of_tendsto x (tendsto_helixCurvature_atTop aH)

/-- Pointwise limit $r \to 0$ in the first upright regime ($b_{\mathrm{H}} \to +\infty$). -/
theorem tendsto_torsionDrift2D_atTop (aH : ℝ) (x : Vec2) :
    Tendsto (fun bH ↦ torsionDrift2D aH bH x) atTop (𝓝 0) := by
  have h := tendsto_torsionDrift2D_of_tendsto x one_ne_zero
    (tendsto_jacobianFactor2D_atTop aH x) (tendsto_helixTorsion_atTop aH)
  have hz : (1⁻¹ ^ 2 : ℝ) • vec2 (0 * x 1) (-(0 * x 0)) = (0 : Vec2) := by
    ext i; fin_cases i <;> simp
  rwa [hz] at h

/-- Pointwise limit $\mathcal{A} \to I_{2 \times 2}$ as $b_{\mathrm{H}} \to +\infty$. -/
theorem tendsto_reducedMetricMatrix2D_atTop (aH : ℝ) (x : Vec2) :
    Tendsto (fun bH ↦ reducedMetricMatrix2D aH bH x) atTop (𝓝 1) := by
  have h := tendsto_reducedMetricMatrix2D_of_tendsto x one_ne_zero
    (tendsto_jacobianFactor2D_atTop aH x) (tendsto_helixTorsion_atTop aH)
  have hone : Matrix.of
      ![![1 + (1 : ℝ)⁻¹ ^ 2 * 0 ^ 2 * x 1 ^ 2, -((1 : ℝ)⁻¹ ^ 2 * 0 ^ 2 * x 0 * x 1)],
        ![-((1 : ℝ)⁻¹ ^ 2 * 0 ^ 2 * x 0 * x 1), 1 + (1 : ℝ)⁻¹ ^ 2 * 0 ^ 2 * x 0 ^ 2]] =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rwa [hone] at h

/-- Limiting cross-sectional drift vector $r_{\mathrm{up}}(\tau; \hat x, \hat y) =
(\tau \hat y, -\tau \hat x)^\top$. -/
noncomputable def uprightDrift2D (τ : ℝ) (x : Vec2) : Vec2 := vec2 (τ * x 1) (-(τ * x 0))

theorem uprightDrift2D_def (τ : ℝ) (x : Vec2) :
    uprightDrift2D τ x = vec2 (τ * x 1) (-(τ * x 0)) := by rfl

@[simp] theorem uprightDrift2D_zero (τ : ℝ) (x : Vec2) :
    uprightDrift2D τ x 0 = τ * x 1 := by rw [uprightDrift2D_def, vec2_zero]

@[simp] theorem uprightDrift2D_one (τ : ℝ) (x : Vec2) :
    uprightDrift2D τ x 1 = -(τ * x 0) := by rw [uprightDrift2D_def, vec2_one]

@[simp] theorem uprightDrift2D_zero_torsion (x : Vec2) :
    uprightDrift2D 0 x = 0 := by ext i; fin_cases i <;> simp

/-- Second upright regime ($b_{\mathrm{H}} > 0$ fixed, $a_{\mathrm{H}} \to 0^+$):
$\alpha \to \pi / 2$. -/
theorem tendsto_helixSlopeAngle_upright {bH : ℝ} (hb : 0 < bH) :
    Tendsto (fun aH ↦ helixSlopeAngle aH bH) (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
  have hdiv : Tendsto (fun aH : ℝ ↦ bH / aH) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop hb tendsto_inv_nhdsGT_zero
  simp_rw [helixSlopeAngle_def]
  exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv

/-- Second upright regime ($b_{\mathrm{H}} > 0$ fixed, $a_{\mathrm{H}} \to 0^+$):
$l \to b_{\mathrm{H}}$. -/
theorem tendsto_helixScale_upright {bH : ℝ} (hb : 0 < bH) :
    Tendsto (fun aH ↦ helixScale aH bH) (𝓝[>] 0) (𝓝 bH) := by
  have hcont : Continuous (fun aH : ℝ ↦ helixScale aH bH) := by
    simp_rw [helixScale_def]
    exact Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)
  have ht := hcont.tendsto 0
  rw [show helixScale 0 bH = bH by simp [helixScale_def, Real.sqrt_sq hb.le]] at ht
  exact tendsto_nhdsWithin_of_tendsto_nhds ht

/-- Second upright regime ($b_{\mathrm{H}} > 0$ fixed, $a_{\mathrm{H}} \to 0^+$): $\kappa \to 0$. -/
theorem tendsto_helixCurvature_upright {bH : ℝ} (hb : 0 < bH) :
    Tendsto (fun aH ↦ helixCurvature aH bH) (𝓝[>] 0) (𝓝 0) := by
  simp_rw [helixCurvature_def]
  have hden : ((0 : ℝ) ^ 2 + bH ^ 2) ≠ 0 := by positivity
  have h : Tendsto (fun aH : ℝ ↦ aH / (aH ^ 2 + bH ^ 2)) (𝓝 0) (𝓝 ((0 : ℝ) / (0 ^ 2 + bH ^ 2))) :=
    tendsto_id.div ((tendsto_id.pow 2).add (tendsto_const_nhds (x := bH ^ 2))) hden
  exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa only [zero_div] using h)

/-- Second upright regime ($b_{\mathrm{H}} > 0$ fixed, $a_{\mathrm{H}} \to 0^+$):
$\tau \to b_{\mathrm{H}}^{-1}$. -/
theorem tendsto_helixTorsion_upright {bH : ℝ} (hb : 0 < bH) :
    Tendsto (fun aH ↦ helixTorsion aH bH) (𝓝[>] 0) (𝓝 bH⁻¹) := by
  simp_rw [helixTorsion_def]
  have hden : ((0 : ℝ) ^ 2 + bH ^ 2) ≠ 0 := by positivity
  have h := (tendsto_const_nhds (x := bH)).div
    ((tendsto_id.pow 2).add (tendsto_const_nhds (x := bH ^ 2))) hden
  have hval : bH / (0 ^ 2 + bH ^ 2) = bH⁻¹ := by
    rw [zero_pow two_ne_zero, zero_add, sq, div_mul_cancel_left₀ hb.ne']
  rw [hval] at h
  exact tendsto_nhdsWithin_of_tendsto_nhds h

/-- Pointwise limit $J \to 1$ in the second upright regime ($a_{\mathrm{H}} \to 0^+$). -/
theorem tendsto_jacobianFactor2D_upright {bH : ℝ} (hb : 0 < bH) (x : Vec2) :
    Tendsto (fun aH ↦ jacobianFactor2D aH bH x) (𝓝[>] 0) (𝓝 1) := by
  simpa using tendsto_jacobianFactor2D_of_tendsto x (tendsto_helixCurvature_upright hb)

/-- Pointwise limit $r \to r_{\mathrm{up}}(b_{\mathrm{H}}^{-1})$ as $a_{\mathrm{H}} \to 0^+$. -/
theorem tendsto_torsionDrift2D_upright {bH : ℝ} (hb : 0 < bH) (x : Vec2) :
    Tendsto (fun aH ↦ torsionDrift2D aH bH x) (𝓝[>] 0) (𝓝 (uprightDrift2D bH⁻¹ x)) := by
  have h := tendsto_torsionDrift2D_of_tendsto x one_ne_zero
    (tendsto_jacobianFactor2D_upright hb x) (tendsto_helixTorsion_upright hb)
  simpa [uprightDrift2D_def] using h

/-- Pointwise limit $\mathcal{A} \to I_{2 \times 2} + r r^\top$ as $a_{\mathrm{H}} \to 0^+$. -/
theorem tendsto_reducedMetricMatrix2D_upright {bH : ℝ} (hb : 0 < bH) (x : Vec2) :
    Tendsto (fun aH ↦ reducedMetricMatrix2D aH bH x) (𝓝[>] 0)
      (𝓝 (1 + Matrix.vecMulVec (uprightDrift2D bH⁻¹ x).ofLp (uprightDrift2D bH⁻¹ x).ofLp)) := by
  have h := tendsto_reducedMetricMatrix2D_of_tendsto x one_ne_zero
    (tendsto_jacobianFactor2D_upright hb x) (tendsto_helixTorsion_upright hb)
  have hmat : Matrix.of
      ![![1 + (1 : ℝ)⁻¹ ^ 2 * (bH⁻¹) ^ 2 * x 1 ^ 2, -((1 : ℝ)⁻¹ ^ 2 * (bH⁻¹) ^ 2 * x 0 * x 1)],
        ![-((1 : ℝ)⁻¹ ^ 2 * (bH⁻¹) ^ 2 * x 0 * x 1), 1 + (1 : ℝ)⁻¹ ^ 2 * (bH⁻¹) ^ 2 * x 0 ^ 2]] =
      1 + Matrix.vecMulVec (uprightDrift2D bH⁻¹ x).ofLp (uprightDrift2D bH⁻¹ x).ofLp := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply] <;> ring
  rwa [hmat] at h

/-- Weak 2D quadratic eigenproblem on $H_0^1(\hat D)$ in the upright limit with torsion $\tau$. -/
def SolvesUprightQuadraticEigenproblem (τ R k : ℝ) (n2D : Vec2 → ℝ) (β : ℝ)
    (Uhat : TauCeti.W12Complex volume (crossSectionDisk R)) : Prop :=
  Uhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R) ∧
    ∀ Vhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R),
      l2Inner (crossSectionDiskSet R) (w12ComplexGrad Uhat) (w12ComplexGrad Vhat) +
        l2Inner (crossSectionDiskSet R)
          (fun x ↦ realDotCVec (uprightDrift2D τ x) (w12ComplexGrad Uhat x))
          (fun x ↦ realDotCVec (uprightDrift2D τ x) (w12ComplexGrad Vhat x)) -
        l2Inner (crossSectionDiskSet R) (fun x ↦ ((k ^ 2 * n2D x ^ 2 : ℝ) : ℂ) *
          TauCeti.W12Complex.value Uhat x) (TauCeti.W12Complex.value Vhat) +
        (β : ℂ) * Complex.I * (l2Inner (crossSectionDiskSet R) (TauCeti.W12Complex.value Uhat)
            (fun x ↦ realDotCVec (uprightDrift2D τ x) (w12ComplexGrad Vhat x)) -
          l2Inner (crossSectionDiskSet R)
            (fun x ↦ realDotCVec (uprightDrift2D τ x) (w12ComplexGrad Uhat x))
            (TauCeti.W12Complex.value Vhat)) +
        (β : ℂ) ^ 2 * l2Inner (crossSectionDiskSet R)
          (TauCeti.W12Complex.value Uhat) (TauCeti.W12Complex.value Vhat) = 0

theorem solvesUprightQuadraticEigenproblem_def (τ R k : ℝ) (n2D : Vec2 → ℝ) (β : ℝ)
    (Uhat : TauCeti.W12Complex volume (crossSectionDisk R)) :
    SolvesUprightQuadraticEigenproblem τ R k n2D β Uhat =
      (Uhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R) ∧
        ∀ Vhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R),
          l2Inner (crossSectionDiskSet R) (w12ComplexGrad Uhat) (w12ComplexGrad Vhat) +
            l2Inner (crossSectionDiskSet R)
              (fun x ↦ realDotCVec (uprightDrift2D τ x) (w12ComplexGrad Uhat x))
              (fun x ↦ realDotCVec (uprightDrift2D τ x) (w12ComplexGrad Vhat x)) -
            l2Inner (crossSectionDiskSet R) (fun x ↦ ((k ^ 2 * n2D x ^ 2 : ℝ) : ℂ) *
              TauCeti.W12Complex.value Uhat x) (TauCeti.W12Complex.value Vhat) +
            (β : ℂ) * Complex.I * (l2Inner (crossSectionDiskSet R) (TauCeti.W12Complex.value Uhat)
                (fun x ↦ realDotCVec (uprightDrift2D τ x) (w12ComplexGrad Vhat x)) -
              l2Inner (crossSectionDiskSet R)
                (fun x ↦ realDotCVec (uprightDrift2D τ x) (w12ComplexGrad Uhat x))
                (TauCeti.W12Complex.value Vhat)) +
            (β : ℂ) ^ 2 * l2Inner (crossSectionDiskSet R)
              (TauCeti.W12Complex.value Uhat) (TauCeti.W12Complex.value Vhat) = 0) := by rfl

@[simp] theorem solvesUprightQuadraticEigenproblem_iff {τ R k : ℝ} {n2D : Vec2 → ℝ} {β : ℝ}
    {Uhat : TauCeti.W12Complex volume (crossSectionDisk R)} :
    SolvesUprightQuadraticEigenproblem τ R k n2D β Uhat ↔
      Uhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R) ∧
        ∀ Vhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R),
          l2Inner (crossSectionDiskSet R) (w12ComplexGrad Uhat) (w12ComplexGrad Vhat) +
            l2Inner (crossSectionDiskSet R)
              (fun x ↦ realDotCVec (uprightDrift2D τ x) (w12ComplexGrad Uhat x))
              (fun x ↦ realDotCVec (uprightDrift2D τ x) (w12ComplexGrad Vhat x)) -
            l2Inner (crossSectionDiskSet R) (fun x ↦ ((k ^ 2 * n2D x ^ 2 : ℝ) : ℂ) *
              TauCeti.W12Complex.value Uhat x) (TauCeti.W12Complex.value Vhat) +
            (β : ℂ) * Complex.I * (l2Inner (crossSectionDiskSet R) (TauCeti.W12Complex.value Uhat)
                (fun x ↦ realDotCVec (uprightDrift2D τ x) (w12ComplexGrad Vhat x)) -
              l2Inner (crossSectionDiskSet R)
                (fun x ↦ realDotCVec (uprightDrift2D τ x) (w12ComplexGrad Uhat x))
                (TauCeti.W12Complex.value Vhat)) +
            (β : ℂ) ^ 2 * l2Inner (crossSectionDiskSet R)
              (TauCeti.W12Complex.value Uhat) (TauCeti.W12Complex.value Vhat) = 0 := by rfl

/-- Standard weak 2D linear eigenproblem on $H_0^1(\hat D)$ for an unbent straight waveguide. -/
def SolvesStraightLinearEigenproblem (R k : ℝ) (n2D : Vec2 → ℝ) (β : ℝ)
    (Uhat : TauCeti.W12Complex volume (crossSectionDisk R)) : Prop :=
  Uhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R) ∧
    ∀ Vhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R),
      l2Inner (crossSectionDiskSet R) (w12ComplexGrad Uhat) (w12ComplexGrad Vhat) -
        l2Inner (crossSectionDiskSet R) (fun x ↦ ((k ^ 2 * n2D x ^ 2 : ℝ) : ℂ) *
          TauCeti.W12Complex.value Uhat x) (TauCeti.W12Complex.value Vhat) =
        -((β : ℂ) ^ 2) * l2Inner (crossSectionDiskSet R)
          (TauCeti.W12Complex.value Uhat) (TauCeti.W12Complex.value Vhat)

theorem solvesStraightLinearEigenproblem_def (R k : ℝ) (n2D : Vec2 → ℝ) (β : ℝ)
    (Uhat : TauCeti.W12Complex volume (crossSectionDisk R)) :
    SolvesStraightLinearEigenproblem R k n2D β Uhat =
      (Uhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R) ∧
        ∀ Vhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R),
          l2Inner (crossSectionDiskSet R) (w12ComplexGrad Uhat) (w12ComplexGrad Vhat) -
            l2Inner (crossSectionDiskSet R) (fun x ↦ ((k ^ 2 * n2D x ^ 2 : ℝ) : ℂ) *
              TauCeti.W12Complex.value Uhat x) (TauCeti.W12Complex.value Vhat) =
            -((β : ℂ) ^ 2) * l2Inner (crossSectionDiskSet R)
              (TauCeti.W12Complex.value Uhat) (TauCeti.W12Complex.value Vhat)) := by rfl

@[simp] theorem solvesStraightLinearEigenproblem_iff {R k : ℝ} {n2D : Vec2 → ℝ} {β : ℝ}
    {Uhat : TauCeti.W12Complex volume (crossSectionDisk R)} :
    SolvesStraightLinearEigenproblem R k n2D β Uhat ↔
      Uhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R) ∧
        ∀ Vhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R),
          l2Inner (crossSectionDiskSet R) (w12ComplexGrad Uhat) (w12ComplexGrad Vhat) -
            l2Inner (crossSectionDiskSet R) (fun x ↦ ((k ^ 2 * n2D x ^ 2 : ℝ) : ℂ) *
              TauCeti.W12Complex.value Uhat x) (TauCeti.W12Complex.value Vhat) =
            -((β : ℂ) ^ 2) * l2Inner (crossSectionDiskSet R)
              (TauCeti.W12Complex.value Uhat) (TauCeti.W12Complex.value Vhat) := by rfl

private lemma memLp_w12ComplexGrad_coord {R : ℝ}
    (Uhat : TauCeti.W12Complex volume (crossSectionDisk R)) (i : Fin 2) :
    MemLp (fun x ↦ w12ComplexGrad Uhat x i) 2 (volume.restrict (crossSectionDiskSet R)) := by
  let proj : Vec2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i
  have hre := Complex.ofRealCLM.comp_memLp'
    (proj.comp_memLp' (Lp.memLp (TauCeti.W12Complex.gradRe Uhat)))
  have him := Complex.ofRealCLM.comp_memLp'
    (proj.comp_memLp' (Lp.memLp (TauCeti.W12Complex.gradIm Uhat)))
  rw [← coe_crossSectionDisk R]
  exact (hre.add (him.const_mul Complex.I)).ae_eq
    (Filter.Eventually.of_forall fun x ↦ (w12ComplexGrad_apply Uhat x i).symm)

private lemma memLp_realDotCVec_uprightDrift2D (τ R : ℝ)
    (Uhat : TauCeti.W12Complex volume (crossSectionDisk R)) :
    MemLp (fun x ↦ realDotCVec (uprightDrift2D τ x) (w12ComplexGrad Uhat x)) 2
      (volume.restrict (crossSectionDiskSet R)) := by
  have hm := (isOpen_crossSectionDiskSet R).measurableSet
  have hi : ∀ i : Fin 2, MemLp (fun x : Vec2 ↦ (uprightDrift2D τ x i : ℂ)) ∞
      (volume.restrict (crossSectionDiskSet R)) := fun i ↦ by
    have hc : Continuous (fun x : Vec2 ↦ (uprightDrift2D τ x i : ℂ)) := by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, uprightDrift2D_zero,
        uprightDrift2D_one]
      · exact Complex.continuous_ofReal.comp
          (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
      · exact Complex.continuous_ofReal.comp
          ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).neg)
    refine memLp_top_of_bound hc.aestronglyMeasurable (|τ| * |R|) ((ae_restrict_mem hm).mono ?_)
    intro x hx; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
      uprightDrift2D_zero, uprightDrift2D_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_mul]
    · exact mul_le_mul_of_nonneg_left (abs_coord_le_abs_of_mem_crossSectionDiskSet hx 1)
        (abs_nonneg τ)
    · exact mul_le_mul_of_nonneg_left (abs_coord_le_abs_of_mem_crossSectionDiskSet hx 0)
        (abs_nonneg τ)
  exact (((hi 0).mul (memLp_w12ComplexGrad_coord Uhat 0)).add
      ((hi 1).mul (memLp_w12ComplexGrad_coord Uhat 1))).ae_eq
    (Filter.Eventually.of_forall fun x ↦ by simp [realDotCVec_def, Fin.sum_univ_two])

/-- Rank-one decomposition of the upright stiffness pairing on $H^1(\hat D)$. -/
theorem l2Inner_uprightMetric_w12ComplexGrad (τ R : ℝ)
    (Uhat Vhat : TauCeti.W12Complex volume (crossSectionDisk R)) :
    l2Inner (crossSectionDiskSet R)
        (fun x ↦ realMatMulCVec
          (1 + Matrix.vecMulVec (uprightDrift2D τ x).ofLp (uprightDrift2D τ x).ofLp)
          (w12ComplexGrad Uhat x)) (w12ComplexGrad Vhat) =
      l2Inner (crossSectionDiskSet R) (w12ComplexGrad Uhat) (w12ComplexGrad Vhat) +
        l2Inner (crossSectionDiskSet R)
          (fun x ↦ realDotCVec (uprightDrift2D τ x) (w12ComplexGrad Uhat x))
          (fun x ↦ realDotCVec (uprightDrift2D τ x) (w12ComplexGrad Vhat x)) := by
  have hpt : ∀ x : Vec2,
      ⟪w12ComplexGrad Vhat x, realMatMulCVec
        (1 + Matrix.vecMulVec (uprightDrift2D τ x).ofLp (uprightDrift2D τ x).ofLp)
        (w12ComplexGrad Uhat x)⟫_ℂ =
      ⟪w12ComplexGrad Vhat x, w12ComplexGrad Uhat x⟫_ℂ +
        ⟪realDotCVec (uprightDrift2D τ x) (w12ComplexGrad Vhat x),
          realDotCVec (uprightDrift2D τ x) (w12ComplexGrad Uhat x)⟫_ℂ := fun x ↦ by
    rw [PiLp.inner_apply, PiLp.inner_apply, RCLike.inner_apply]
    simp only [Fin.sum_univ_two, realMatMulCVec_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, realDotCVec_def, RCLike.inner_apply, Complex.ofReal_add,
      Complex.ofReal_mul, map_add, map_mul, Complex.conj_ofReal]
    norm_num; ring
  have h0 := (memLp_w12ComplexGrad_coord Vhat 0).integrable_inner (𝕜 := ℂ)
    (memLp_w12ComplexGrad_coord Uhat 0)
  have h1 := (memLp_w12ComplexGrad_coord Vhat 1).integrable_inner (𝕜 := ℂ)
    (memLp_w12ComplexGrad_coord Uhat 1)
  have hint1 : IntegrableOn (fun x ↦ ⟪w12ComplexGrad Vhat x, w12ComplexGrad Uhat x⟫_ℂ)
      (crossSectionDiskSet R) volume :=
    IntegrableOn.congr_fun (h0.add h1) (fun x _ ↦ by simp [PiLp.inner_apply, Fin.sum_univ_two])
      (isOpen_crossSectionDiskSet R).measurableSet
  have hint2 := (memLp_realDotCVec_uprightDrift2D τ R Vhat).integrable_inner (𝕜 := ℂ)
    (memLp_realDotCVec_uprightDrift2D τ R Uhat)
  rw [l2Inner_def, l2Inner_def, l2Inner_def, funext hpt]
  exact integral_add hint1 hint2

/-- At $a_{\mathrm{H}} = 0$ ($b_{\mathrm{H}} > 0$), `Solves2DWeakEigenproblem` coincides with
`SolvesUprightQuadraticEigenproblem bH⁻¹`. -/
theorem solves2DWeakEigenproblem_zero_left_iff {bH : ℝ} (hb : 0 < bH) (R k : ℝ)
    (n2D : Vec2 → ℝ) (β : ℝ) (Uhat : TauCeti.W12Complex volume (crossSectionDisk R)) :
    Solves2DWeakEigenproblem 0 bH R k n2D β Uhat ↔
      SolvesUprightQuadraticEigenproblem bH⁻¹ R k n2D β Uhat := by
  have hκ0 : helixCurvature 0 bH = 0 := by simp [helixCurvature_def]
  have hτ0 : helixTorsion 0 bH = bH⁻¹ := by
    rw [helixTorsion_def, zero_pow two_ne_zero, zero_add, sq, div_mul_cancel_left₀ hb.ne']
  have hJ0 : ∀ x : Vec2, jacobianFactor2D 0 bH x = 1 := fun x ↦ by simp [jacobianFactor2D_def, hκ0]
  have hr0 : ∀ x : Vec2, torsionDrift2D 0 bH x = uprightDrift2D bH⁻¹ x := fun x ↦ by
    ext i; fin_cases i <;> simp [hJ0, hτ0]
  have hA0 : ∀ x : Vec2, reducedMetricMatrix2D 0 bH x =
      1 + Matrix.vecMulVec (uprightDrift2D bH⁻¹ x).ofLp (uprightDrift2D bH⁻¹ x).ofLp := fun x ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [reducedMetricMatrix2D_def, hJ0, hτ0, Matrix.vecMulVec_apply] <;> ring
  rw [solves2DWeakEigenproblem_iff, solvesUprightQuadraticEigenproblem_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun Vhat _ ↦ ?_
  rw [sesqA2D_def, sesqB2D_def, sesqC2D_def]
  simp only [hJ0, hr0, hA0, inv_one, Complex.ofReal_one, one_smul, one_mul]
  rw [l2Inner_uprightMetric_w12ComplexGrad]
  have hvalU : (fun x : Vec2 ↦ TauCeti.W12Complex.value Uhat x) =
      ⇑(TauCeti.W12Complex.value Uhat) := rfl
  rw [hvalU]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- When $\tau = 0$, `SolvesUprightQuadraticEigenproblem` reduces to
`SolvesStraightLinearEigenproblem`. -/
theorem solvesUprightQuadraticEigenproblem_zero_iff (R k : ℝ) (n2D : Vec2 → ℝ) (β : ℝ)
    (Uhat : TauCeti.W12Complex volume (crossSectionDisk R)) :
    SolvesUprightQuadraticEigenproblem 0 R k n2D β Uhat ↔
      SolvesStraightLinearEigenproblem R k n2D β Uhat := by
  rw [solvesUprightQuadraticEigenproblem_iff, solvesStraightLinearEigenproblem_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun Vhat _ ↦ ?_
  have hz : ∀ W : TauCeti.W12Complex volume (crossSectionDisk R),
      (fun x ↦ realDotCVec (uprightDrift2D 0 x) (w12ComplexGrad W x)) = 0 := fun W ↦ by
    ext x; simp [realDotCVec_def]
  rw [hz Uhat, hz Vhat, l2Inner_zero_left, l2Inner_zero_right, l2Inner_zero_left, add_zero,
    sub_zero, mul_zero, add_zero]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Pure-twist diffeomorphism of the straight cylinder arising as the $a_{\mathrm{H}} \to 0^+$
limit of `unbendingMap aH bH` for fixed $b_{\mathrm{H}} > 0$. -/
noncomputable def uprightTwistMap (bH : ℝ) (q : Vec3) : Vec3 :=
  vec3 (-(q 0) * Real.cos (q 2 / bH) + q 1 * Real.sin (q 2 / bH))
    (-(q 0) * Real.sin (q 2 / bH) - q 1 * Real.cos (q 2 / bH)) (q 2)

theorem uprightTwistMap_def (bH : ℝ) (q : Vec3) :
    uprightTwistMap bH q = vec3 (-(q 0) * Real.cos (q 2 / bH) + q 1 * Real.sin (q 2 / bH))
      (-(q 0) * Real.sin (q 2 / bH) - q 1 * Real.cos (q 2 / bH)) (q 2) := by rfl

@[simp] theorem uprightTwistMap_zero (bH : ℝ) (q : Vec3) :
    uprightTwistMap bH q 0 = -(q 0) * Real.cos (q 2 / bH) + q 1 * Real.sin (q 2 / bH) := by
  rw [uprightTwistMap_def, vec3_zero]

@[simp] theorem uprightTwistMap_one (bH : ℝ) (q : Vec3) :
    uprightTwistMap bH q 1 = -(q 0) * Real.sin (q 2 / bH) - q 1 * Real.cos (q 2 / bH) := by
  rw [uprightTwistMap_def, vec3_one]

@[simp] theorem uprightTwistMap_two (bH : ℝ) (q : Vec3) : uprightTwistMap bH q 2 = q 2 := by
  rw [uprightTwistMap_def, vec3_two]

/-- Inverse untwisting map of `uprightTwistMap bH` on `Vec3`. -/
noncomputable def uprightTwistInv (bH : ℝ) (p : Vec3) : Vec3 :=
  vec3 (-(p 0) * Real.cos (p 2 / bH) - p 1 * Real.sin (p 2 / bH))
    (p 0 * Real.sin (p 2 / bH) - p 1 * Real.cos (p 2 / bH)) (p 2)

theorem uprightTwistInv_def (bH : ℝ) (p : Vec3) :
    uprightTwistInv bH p = vec3 (-(p 0) * Real.cos (p 2 / bH) - p 1 * Real.sin (p 2 / bH))
      (p 0 * Real.sin (p 2 / bH) - p 1 * Real.cos (p 2 / bH)) (p 2) := by rfl

@[simp] theorem uprightTwistInv_zero (bH : ℝ) (p : Vec3) :
    uprightTwistInv bH p 0 = -(p 0) * Real.cos (p 2 / bH) - p 1 * Real.sin (p 2 / bH) := by
  rw [uprightTwistInv_def, vec3_zero]

@[simp] theorem uprightTwistInv_one (bH : ℝ) (p : Vec3) :
    uprightTwistInv bH p 1 = p 0 * Real.sin (p 2 / bH) - p 1 * Real.cos (p 2 / bH) := by
  rw [uprightTwistInv_def, vec3_one]

@[simp] theorem uprightTwistInv_two (bH : ℝ) (p : Vec3) : uprightTwistInv bH p 2 = p 2 := by
  rw [uprightTwistInv_def, vec3_two]

@[simp] theorem uprightTwistInv_uprightTwistMap (bH : ℝ) (q : Vec3) :
    uprightTwistInv bH (uprightTwistMap bH q) = q := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, uprightTwistInv_zero, uprightTwistMap_zero,
      uprightTwistMap_one, uprightTwistMap_two]
    linear_combination q 0 * Real.cos_sq_add_sin_sq (q 2 / bH)
  · simp only [Fin.mk_one, Fin.isValue, uprightTwistInv_one, uprightTwistMap_zero,
      uprightTwistMap_one, uprightTwistMap_two]
    linear_combination q 1 * Real.cos_sq_add_sin_sq (q 2 / bH)
  · simp

@[simp] theorem uprightTwistMap_uprightTwistInv (bH : ℝ) (p : Vec3) :
    uprightTwistMap bH (uprightTwistInv bH p) = p := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, uprightTwistMap_zero, uprightTwistInv_zero,
      uprightTwistInv_one, uprightTwistInv_two]
    linear_combination p 0 * Real.cos_sq_add_sin_sq (p 2 / bH)
  · simp only [Fin.mk_one, Fin.isValue, uprightTwistMap_one, uprightTwistInv_zero,
      uprightTwistInv_one, uprightTwistInv_two]
    linear_combination p 1 * Real.cos_sq_add_sin_sq (p 2 / bH)
  · simp

/-- Pointwise convergence of `unbendingMap aH bH q` as $a_{\mathrm{H}} \to 0^+$ to
`uprightTwistMap bH q`. -/
theorem tendsto_unbendingMap_upright {bH : ℝ} (hb : 0 < bH) (q : Vec3) :
    Tendsto (fun aH ↦ unbendingMap aH bH q) (𝓝[>] 0) (𝓝 (uprightTwistMap bH q)) := by
  have hl := tendsto_helixScale_upright hb
  have hlinv := hl.inv₀ hb.ne'
  have harg : Tendsto (fun aH ↦ q 2 / helixScale aH bH) (𝓝[>] 0) (𝓝 (q 2 / bH)) :=
    (tendsto_const_nhds (x := q 2)).div hl hb.ne'
  have hcos := (Real.continuous_cos.tendsto _).comp harg
  have hsin := (Real.continuous_sin.tendsto _).comp harg
  have haH : Tendsto (fun aH : ℝ ↦ aH) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hev : (fun aH ↦ unbendingMap aH bH q) =ᶠ[𝓝[>] 0] fun aH ↦ vec3
      (aH * Real.cos (q 2 / helixScale aH bH) - q 0 * Real.cos (q 2 / helixScale aH bH) +
        q 1 * ((helixScale aH bH)⁻¹ * (bH * Real.sin (q 2 / helixScale aH bH))))
      (aH * Real.sin (q 2 / helixScale aH bH) - q 0 * Real.sin (q 2 / helixScale aH bH) +
        q 1 * ((helixScale aH bH)⁻¹ * (-bH * Real.cos (q 2 / helixScale aH bH))))
      (bH * q 2 / helixScale aH bH + q 1 * ((helixScale aH bH)⁻¹ * aH)) := by
    filter_upwards [self_mem_nhdsWithin] with aH (ha : 0 < aH)
    ext i; rw [unbendingMap_apply, helixNormal_eq ha, helixBinormal_eq ha]
    fin_cases i <;> simp <;> ring
  rw [uprightTwistMap_def]
  refine Tendsto.congr' hev.symm (tendsto_vec3 ?_ ?_ ?_)
  · have h := ((haH.mul hcos).sub ((tendsto_const_nhds (x := q 0)).mul hcos)).add
      ((tendsto_const_nhds (x := q 1)).mul (hlinv.mul ((tendsto_const_nhds (x := bH)).mul hsin)))
    have hval : 0 * Real.cos (q 2 / bH) - q 0 * Real.cos (q 2 / bH) +
        q 1 * (bH⁻¹ * (bH * Real.sin (q 2 / bH))) =
        -(q 0) * Real.cos (q 2 / bH) + q 1 * Real.sin (q 2 / bH) := by field_simp [hb.ne']; ring
    rwa [hval] at h
  · have h := ((haH.mul hsin).sub ((tendsto_const_nhds (x := q 0)).mul hsin)).add
      ((tendsto_const_nhds (x := q 1)).mul (hlinv.mul ((tendsto_const_nhds (x := -bH)).mul hcos)))
    have hval : 0 * Real.sin (q 2 / bH) - q 0 * Real.sin (q 2 / bH) +
        q 1 * (bH⁻¹ * (-bH * Real.cos (q 2 / bH))) =
        -(q 0) * Real.sin (q 2 / bH) - q 1 * Real.cos (q 2 / bH) := by field_simp [hb.ne']; ring
    rwa [hval] at h
  · have h := ((tendsto_const_nhds (x := bH * q 2)).div hl hb.ne').add
      ((tendsto_const_nhds (x := q 1)).mul (hlinv.mul haH))
    have hval : bH * q 2 / bH + q 1 * (bH⁻¹ * 0) = q 2 := by field_simp [hb.ne']; ring
    rwa [hval] at h

private lemma radius_sq_uprightTwistMap (bH : ℝ) (q : Vec3) :
    uprightTwistMap bH q 0 ^ 2 + uprightTwistMap bH q 1 ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
  simp only [uprightTwistMap_zero, uprightTwistMap_one]
  linear_combination (q 0 ^ 2 + q 1 ^ 2) * Real.cos_sq_add_sin_sq (q 2 / bH)

/-- `uprightTwistMap bH` restricts to a bijection of `straightCylinderSet R` onto itself. -/
theorem bijOn_uprightTwistMap (bH R : ℝ) :
    Set.BijOn (uprightTwistMap bH) (straightCylinderSet R) (straightCylinderSet R) := by
  refine ⟨fun q hq ↦ ?_, fun q₁ _ q₂ _ heq ↦ ?_, fun p hp ↦ ?_⟩
  · rw [mem_straightCylinderSet_iff] at hq ⊢; rwa [radius_sq_uprightTwistMap]
  · have h := congrArg (uprightTwistInv bH) heq
    rwa [uprightTwistInv_uprightTwistMap, uprightTwistInv_uprightTwistMap] at h
  · refine ⟨uprightTwistInv bH p, ?_, uprightTwistMap_uprightTwistInv bH p⟩
    rw [mem_straightCylinderSet_iff] at hp ⊢
    have hid := radius_sq_uprightTwistMap bH (uprightTwistInv bH p)
    rw [uprightTwistMap_uprightTwistInv] at hid; rwa [← hid]

/-- The image of `straightCylinderSet R` under `uprightTwistMap bH` is `straightCylinderSet R`. -/
theorem image_uprightTwistMap_straightCylinderSet (bH R : ℝ) :
    uprightTwistMap bH '' straightCylinderSet R = straightCylinderSet R :=
  (bijOn_uprightTwistMap bH R).image_eq

/-- Pulling back a twisted material profile along `uprightTwistMap bH` yields a
$\hat z$-independent index on `straightCylinderSet R`. -/
theorem isZIndependentOnCylinder_comp_uprightTwistMap (bH R : ℝ) (n2D : Vec2 → ℝ) :
    IsZIndependentOnCylinder R
      ((fun p ↦ n2D (crossSectionProj (uprightTwistInv bH p))) ∘ uprightTwistMap bH) := by
  rw [isZIndependentOnCylinder_iff]
  intro q₁ q₂ _ _ h0 h1
  simp only [Function.comp_apply, uprightTwistInv_uprightTwistMap]
  have hproj : crossSectionProj q₁ = crossSectionProj q₂ := by ext i; fin_cases i <;> simp [h0, h1]
  rw [hproj]

end Papers.arxiv_2506_03276
