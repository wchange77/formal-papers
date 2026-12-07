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

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Geometry and Moving Frenet Frame of Circular Helical Waveguides

This module formalizes Section 2.1 and the closest-point orthogonality equation of Section 5.2 of
Jay Gopalakrishnan and Michael Neunteufel, *"Guided modes of helical waveguides"*,
`arXiv:2506.03276v1`, under standard Lean axioms:

1. **Arclength-parameterized circular helix**: the centerline curve $\gamma : \mathbb{R} \to
   \mathbb{R}^3$ (`helix`) on `EuclideanSpace ℝ (Fin 3)` (`Vec3`), scale factor
   $l = \sqrt{a_{\mathrm{H}}^2 + b_{\mathrm{H}}^2}$ (`helixScale`), trace $\mathcal{S}$
   (`helixTrace`), pitch $2\pi b_{\mathrm{H}}$ (`helixPitch`), turn length $L = 2\pi l$
   (`helixTurnLength`), slope angle $\alpha = \arctan(b_{\mathrm{H}} / a_{\mathrm{H}})$
   (`helixSlopeAngle`), $C^\infty$ regularity, unit-speed parameterization, global injectivity,
   smooth global left-inverse `helixInv`, screw-translation under $s \mapsto s + L$, and
   non-periodicity of $\gamma$ for $b_{\mathrm{H}} > 0$.
2. **Moving Frenet frame and curvatures**: `helixTangent`, `helixNormal`, and `helixBinormal`
   defined directly via `InnerProductGeometry.curveTangent`, `principalNormal`, and
   `curveBinormal`, explicit coordinate formulas, agreement of `frenetCurvature` and
   `frenetTorsion` with `helixCurvature` and `helixTorsion`, slope-angle identities, Frenet
   structure equations, inner-product curvature/torsion formulas, right-handed orthonormality,
   $C^\infty$ smoothness, and strict $L$-periodicity of $(T, N, B)$.
3. **Transverse disks, tubular waveguide domain, projection, and arclength phase**: transverse open
   disks $D(s)$ (`transverseDisk`), normal-plane disk parameterization, waveguide domain $\Omega$
   (`helicalWaveguideSet`), pairwise disk disjointness (`PairwiseDisjointDisks`), explicit
   sufficient radius bound implying both pairwise disjointness and $R < \kappa^{-1}$, unique disk
   membership, arclength phase $S$ (`arclengthPhase`), centerline projection $P$
   (`centerlineProj`), the identity $S = \gamma^{-1} \circ P$, orthogonality
   $(p - \gamma(S(p))) \cdot T(S(p)) = 0$, and strict global closest-point minimization
   $\|p - P(p)\| < \|p - \gamma(s)\|$ for $s \neq S(p)$.

## Main declarations

- `Papers.arxiv_2506_03276.Vec3`, `Papers.arxiv_2506_03276.vec3`: Euclidean $3$-space carrier
  and coordinate constructor.
- `Papers.arxiv_2506_03276.helixScale`, `Papers.arxiv_2506_03276.helix`,
  `Papers.arxiv_2506_03276.helixTrace`, `Papers.arxiv_2506_03276.helixPitch`,
  `Papers.arxiv_2506_03276.helixTurnLength`, `Papers.arxiv_2506_03276.helixSlopeAngle`,
  `Papers.arxiv_2506_03276.helixInv`: circular helix geometry, parameters, and left-inverse.
- `Papers.arxiv_2506_03276.helixTangent`, `Papers.arxiv_2506_03276.helixNormal`,
  `Papers.arxiv_2506_03276.helixBinormal`, `Papers.arxiv_2506_03276.helixCurvature`,
  `Papers.arxiv_2506_03276.helixTorsion`, `Papers.arxiv_2506_03276.helixGeodesicCurvature`,
  `Papers.arxiv_2506_03276.helixNormalCurvature`: Frenet frame and curvature invariants.
- `Papers.arxiv_2506_03276.transverseDisk`, `Papers.arxiv_2506_03276.helicalWaveguideSet`,
  `Papers.arxiv_2506_03276.PairwiseDisjointDisks`,
  `Papers.arxiv_2506_03276.pairwiseDisjointDisks_of_le`: transverse disks, tubular domain, and
  unconditional existence of non-self-intersecting waveguide radii.
- `Papers.arxiv_2506_03276.arclengthPhase`, `Papers.arxiv_2506_03276.centerlineProj`,
  `Papers.arxiv_2506_03276.arclengthPhase_eq_helixInv_comp_centerlineProj`,
  `Papers.arxiv_2506_03276.inner_sub_centerlineProj_tangent`,
  `Papers.arxiv_2506_03276.norm_sub_centerlineProj_lt`: arclength phase $S$, closest-point
  projection $P$, orthogonality, and strict global closest-point property.

## Source correspondence

- `the_text.tex` (`arXiv:2506.03276v1`):
  - `\label{eq:helix'}` and `\label{eq:alpha-defn}` (lines 151–235): `helixScale`, `helix`,
    `helixTrace`, `helixPitch`, `helixTurnLength`, `helixSlopeAngle`, `contDiff_helix`,
    `deriv_helix`, `norm_deriv_helix`, `injective_helix`, `bijective_rangeFactorization_helix`,
    `helixInv`, `helixInv_helix`, `helix_add_turnLength`, `not_periodic_helix`.
  - `\label{eq:Frenet-normal}`, `\label{eq:torsion_frenet_helix}`
    (lines 237–309): `helixTangent`, `helixNormal`, `helixBinormal`, `helixCurvature`,
    `helixTorsion`, `helixGeodesicCurvature`, `helixNormalCurvature`, `helixTangent_eq`,
    `helixNormal_eq`, `helixBinormal_eq`, `frenetCurvature_helix`, `frenetTorsion_helix`,
    `sin_helixSlopeAngle`, `cos_helixSlopeAngle`, `helixTorsion_eq_sin_div`,
    `helixCurvature_eq_cos_div`, `helixCurvature_eq_total`, `deriv_helixTangent`,
    `deriv_helixNormal`, `deriv_helixBinormal`, `isRightHandedFrame3_helix`,
    `periodic_helixTangent`, `periodic_helixNormal`, `periodic_helixBinormal`.
  - `\label{eq:3}`, `\label{eq:S-defn-2}` (lines 310–383) and
    `\label{eq:closest_point_projection}` (lines 1277–1285): `transverseDisk`,
    `mem_transverseDisk_iff_exists`, `helicalWaveguideSet`, `PairwiseDisjointDisks`,
    `pairwiseDisjointDisks_of_le`, `existsUnique_mem_transverseDisk`, `arclengthPhase`,
    `centerlineProj`, `arclengthPhase_eq_of_mem`, `centerlineProj_eq_of_mem`,
    `arclengthPhase_eq_helixInv_comp_centerlineProj`, `inner_sub_centerlineProj_tangent`,
    `norm_sub_centerlineProj_lt`.

## Formalization Notes

- Prose note at `the_text.tex:177` (`arXiv:2506.03276v1`): the sentence *"Moreover, $\gamma(s)$
  is periodic with $L$ being the period"* describes the vertical screw-symmetry of the helix;
  literally, for $b_{\mathrm{H}} > 0$, $\gamma(s + L) = \gamma(s) + (0, 0, 2\pi b_{\mathrm{H}})
  \neq \gamma(s)$ (`helix_add_turnLength`, `not_periodic_helix`, `not_periodic_helix_one_one`),
  while the Frenet frame $(T, N, B)$ is strictly $L$-periodic (`periodic_helixTangent`,
  `periodic_helixNormal`, `periodic_helixBinormal`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2506_03276

open InnerProductGeometry Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace

/-! ### Euclidean 3-Space Carrier and Coordinate Helpers -/

/-- Oriented Euclidean $3$-space $\mathbb{R}^3$ equipped with the standard $L^2$ inner product. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Explicit coordinate constructor $(x, y, z) \in \mathbb{R}^3$ in `Vec3`. -/
noncomputable def vec3 (x y z : ℝ) : Vec3 := toLp 2 ![x, y, z]

theorem vec3_def (x y z : ℝ) : vec3 x y z = toLp 2 ![x, y, z] := by rfl

@[simp] theorem vec3_zero (x y z : ℝ) : vec3 x y z 0 = x := by rfl
@[simp] theorem vec3_one (x y z : ℝ) : vec3 x y z 1 = y := by rfl
@[simp] theorem vec3_two (x y z : ℝ) : vec3 x y z 2 = z := by rfl

/-- Standard first unit basis vector $e_x = (1, 0, 0)$ in `Vec3`. -/
noncomputable def e3x : Vec3 := vec3 1 0 0

/-- Standard second unit basis vector $e_y = (0, 1, 0)$ in `Vec3`. -/
noncomputable def e3y : Vec3 := vec3 0 1 0

/-- Standard third unit basis vector $e_z = (0, 0, 1)$ in `Vec3`. -/
noncomputable def e3z : Vec3 := vec3 0 0 1

theorem e3x_def : e3x = vec3 1 0 0 := by rfl
theorem e3y_def : e3y = vec3 0 1 0 := by rfl
theorem e3z_def : e3z = vec3 0 0 1 := by rfl

/-- Euclidean inner product of two `vec3` triples in coordinate form. -/
theorem inner_vec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪vec3 x₁ y₁ z₁, vec3 x₂ y₂ z₂⟫ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [vec3_def, vec3_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
    ofLp_toLp, ofLp_toLp, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]

/-- Squared Euclidean norm of `vec3 x y z`. -/
theorem norm_sq_vec3 (x y z : ℝ) : ‖vec3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec3]; ring

/-- Euclidean cross product of two `vec3` triples in coordinate form. -/
theorem cross3_vec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    cross3 (vec3 x₁ y₁ z₁) (vec3 x₂ y₂ z₂) =
      vec3 (y₁ * z₂ - z₁ * y₂) (z₁ * x₂ - x₁ * z₂) (x₁ * y₂ - y₁ * x₂) := by
  ext i
  fin_cases i <;>
    simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two, vec3_def]

private lemma abs_coord_le_norm (v : Vec3) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  have hv : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    have heq : v = vec3 (v 0) (v 1) (v 2) := by ext j; fin_cases j <;> rfl
    nth_rw 1 [heq]; exact norm_sq_vec3 (v 0) (v 1) (v 2)
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg v)]
  apply Real.sqrt_le_sqrt
  rw [hv]
  fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ t : ℝ}
    (h₀ : HasDerivAt f₀ a₀ t) (h₁ : HasDerivAt f₁ a₁ t) (h₂ : HasDerivAt f₂ a₂ t) :
    HasDerivAt (fun s ↦ vec3 (f₀ s) (f₁ s) (f₂ s)) (vec3 a₀ a₁ a₂) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (vec3 a₀ a₁ a₂) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![a₀, a₁, a₂] : Fin 3 → ℝ) i) := by
    ext; simp [vec3_def]
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

private lemma contDiff_vec3 {n : WithTop ℕ∞} {f₀ f₁ f₂ : ℝ → ℝ}
    (h₀ : ContDiff ℝ n f₀) (h₁ : ContDiff ℝ n f₁) (h₂ : ContDiff ℝ n f₂) :
    ContDiff ℝ n (fun s ↦ vec3 (f₀ s) (f₁ s) (f₂ s)) := by
  refine contDiff_euclidean.mpr fun i ↦ ?_
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

/-! ### Circular Helix Parameters, Arclength Regularity, Inverse, and Screw-Periodicity -/

/-- Helical arclength scale factor $l = \sqrt{a_{\mathrm{H}}^2 + b_{\mathrm{H}}^2}$. -/
noncomputable def helixScale (aH bH : ℝ) : ℝ := √(aH ^ 2 + bH ^ 2)

theorem helixScale_def (aH bH : ℝ) : helixScale aH bH = √(aH ^ 2 + bH ^ 2) := by rfl

/-- `helixScale aH bH` is nonnegative for all real parameters. -/
theorem helixScale_nonneg (aH bH : ℝ) : 0 ≤ helixScale aH bH := Real.sqrt_nonneg _

/-- `helixScale aH bH` is positive whenever $a_{\mathrm{H}} > 0$ or $b_{\mathrm{H}} > 0$. -/
theorem helixScale_pos {aH bH : ℝ} (h : 0 < aH ∨ 0 < bH) : 0 < helixScale aH bH := by
  rw [helixScale_def, Real.sqrt_pos]
  rcases h with ha | hb <;> positivity

@[simp]
theorem helixScale_sq (aH bH : ℝ) : helixScale aH bH ^ 2 = aH ^ 2 + bH ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma hasDerivAt_div_helixScale (aH bH s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ r / helixScale aH bH) (helixScale aH bH)⁻¹ s := by
  simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const (helixScale aH bH)⁻¹

/-- Arclength-parameterized circular helix
$\gamma(s) = (a_{\mathrm{H}} \cos(s / l), a_{\mathrm{H}} \sin(s / l), b_{\mathrm{H}} s / l)$ with
$l = \sqrt{a_{\mathrm{H}}^2 + b_{\mathrm{H}}^2}$. -/
noncomputable def helix (aH bH : ℝ) (s : ℝ) : Vec3 :=
  vec3 (aH * Real.cos (s / helixScale aH bH))
    (aH * Real.sin (s / helixScale aH bH))
    (bH * s / helixScale aH bH)

theorem helix_def (aH bH : ℝ) :
    helix aH bH = fun s ↦ vec3 (aH * Real.cos (s / helixScale aH bH))
      (aH * Real.sin (s / helixScale aH bH)) (bH * s / helixScale aH bH) := by rfl

theorem helix_apply (aH bH s : ℝ) :
    helix aH bH s = vec3 (aH * Real.cos (s / helixScale aH bH))
      (aH * Real.sin (s / helixScale aH bH)) (bH * s / helixScale aH bH) := by rfl

@[simp] theorem helix_zero (aH bH s : ℝ) :
    helix aH bH s 0 = aH * Real.cos (s / helixScale aH bH) := by rfl

@[simp] theorem helix_one (aH bH s : ℝ) :
    helix aH bH s 1 = aH * Real.sin (s / helixScale aH bH) := by rfl

@[simp] theorem helix_two (aH bH s : ℝ) :
    helix aH bH s 2 = bH * s / helixScale aH bH := by rfl

/-- The trace $\mathcal{S} = \gamma(\mathbb{R}) \subseteq \mathbb{R}^3$ of the circular helix. -/
noncomputable def helixTrace (aH bH : ℝ) : Set Vec3 := range (helix aH bH)

theorem helixTrace_def (aH bH : ℝ) : helixTrace aH bH = range (helix aH bH) := by rfl

@[simp] theorem mem_helixTrace_iff {aH bH : ℝ} {p : Vec3} :
    p ∈ helixTrace aH bH ↔ ∃ s : ℝ, helix aH bH s = p := by rfl

/-- Axial pitch $2\pi b_{\mathrm{H}}$ (vertical height of one full turn) of the helix. -/
noncomputable def helixPitch (bH : ℝ) : ℝ := 2 * Real.pi * bH

theorem helixPitch_def (bH : ℝ) : helixPitch bH = 2 * Real.pi * bH := by rfl

/-- Arclength $L = 2\pi l$ of one full turn of the circular helix. -/
noncomputable def helixTurnLength (aH bH : ℝ) : ℝ := 2 * Real.pi * helixScale aH bH

theorem helixTurnLength_def (aH bH : ℝ) :
    helixTurnLength aH bH = 2 * Real.pi * helixScale aH bH := by rfl

/-- `helixTurnLength aH bH` is positive whenever $a_{\mathrm{H}} > 0$ or $b_{\mathrm{H}} > 0$. -/
theorem helixTurnLength_pos {aH bH : ℝ} (h : 0 < aH ∨ 0 < bH) : 0 < helixTurnLength aH bH := by
  rw [helixTurnLength_def]; exact mul_pos (by positivity) (helixScale_pos h)

private lemma add_helixTurnLength_div {aH bH : ℝ} (h : 0 < aH ∨ 0 < bH) (s : ℝ) :
    (s + helixTurnLength aH bH) / helixScale aH bH = s / helixScale aH bH + 2 * Real.pi := by
  have hl : helixScale aH bH ≠ 0 := (helixScale_pos h).ne'
  rw [helixTurnLength_def]; field_simp [hl]

/-- Slope angle $\alpha = \arctan(b_{\mathrm{H}} / a_{\mathrm{H}})$ of the circular helix. -/
noncomputable def helixSlopeAngle (aH bH : ℝ) : ℝ := Real.arctan (bH / aH)

theorem helixSlopeAngle_def (aH bH : ℝ) : helixSlopeAngle aH bH = Real.arctan (bH / aH) := by rfl

/-- The circular helix $\gamma : \mathbb{R} \to \mathbb{R}^3$ is $C^\infty$ smooth. -/
theorem contDiff_helix (aH bH : ℝ) : ContDiff ℝ ∞ (helix aH bH) := by
  rw [helix_def]
  exact contDiff_vec3
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_id.div_const _)))
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const _)))
    ((contDiff_const.mul contDiff_id).div_const _)

private lemma hasDerivAt_helix (aH bH s : ℝ) :
    HasDerivAt (helix aH bH)
      ((helixScale aH bH)⁻¹ • vec3 (-aH * Real.sin (s / helixScale aH bH))
        (aH * Real.cos (s / helixScale aH bH)) bH) s := by
  have harg := hasDerivAt_div_helixScale aH bH s
  have h0 := (harg.cos.const_mul aH).congr_deriv
    (show aH * (-Real.sin (s / helixScale aH bH) * (helixScale aH bH)⁻¹) =
      (helixScale aH bH)⁻¹ * (-aH * Real.sin (s / helixScale aH bH)) by ring)
  have h1 := (harg.sin.const_mul aH).congr_deriv
    (show aH * (Real.cos (s / helixScale aH bH) * (helixScale aH bH)⁻¹) =
      (helixScale aH bH)⁻¹ * (aH * Real.cos (s / helixScale aH bH)) by ring)
  have h2 : HasDerivAt (fun r ↦ bH * r / helixScale aH bH)
      ((helixScale aH bH)⁻¹ * bH) s := by
    simpa [mul_div_assoc, mul_comm] using harg.const_mul bH
  refine (hasDerivAt_vec3 h0 h1 h2).congr_deriv ?_
  ext i; fin_cases i <;> simp [vec3_def]

/-- Velocity vector $\gamma'(s)$ of the circular helix. -/
theorem deriv_helix (aH bH s : ℝ) :
    deriv (helix aH bH) s =
      (helixScale aH bH)⁻¹ • vec3 (-aH * Real.sin (s / helixScale aH bH))
        (aH * Real.cos (s / helixScale aH bH)) bH :=
  (hasDerivAt_helix aH bH s).deriv

/-- Unit-speed arclength parameterization $\|\gamma'(s)\| = 1$ whenever $a_{\mathrm{H}} > 0$ or
$b_{\mathrm{H}} > 0$. -/
theorem norm_deriv_helix {aH bH : ℝ} (h : 0 < aH ∨ 0 < bH) (s : ℝ) :
    ‖deriv (helix aH bH) s‖ = 1 := by
  have hl : 0 < helixScale aH bH := helixScale_pos h
  rw [deriv_helix, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hl)]
  have hnorm : ‖vec3 (-aH * Real.sin (s / helixScale aH bH))
      (aH * Real.cos (s / helixScale aH bH)) bH‖ = helixScale aH bH := by
    refine (sq_eq_sq₀ (norm_nonneg _) hl.le).mp ?_
    rw [norm_sq_vec3, helixScale_sq]
    linear_combination aH ^ 2 * Real.sin_sq_add_cos_sq (s / helixScale aH bH)
  rw [hnorm, inv_mul_cancel₀ hl.ne']

/-- Smooth global extension $(l / b_{\mathrm{H}}) p_2$ of the inverse map $\gamma^{-1}$ to
$\mathbb{R}^3$. -/
noncomputable def helixInv (aH bH : ℝ) (p : Vec3) : ℝ := (helixScale aH bH / bH) * p 2

theorem helixInv_def (aH bH : ℝ) :
    helixInv aH bH = fun p ↦ (helixScale aH bH / bH) * p 2 := by rfl

theorem helixInv_apply (aH bH : ℝ) (p : Vec3) :
    helixInv aH bH p = (helixScale aH bH / bH) * p 2 := by rfl

/-- `helixInv aH bH` is $C^\infty$ smooth on all of `Vec3`. -/
theorem contDiff_helixInv (aH bH : ℝ) : ContDiff ℝ ∞ (helixInv aH bH) := by
  rw [helixInv_def]
  have hproj : ContDiff ℝ ∞ (fun p : Vec3 ↦ p 2) := contDiff_euclidean.mp contDiff_id 2
  exact (contDiff_const (c := helixScale aH bH / bH)).mul hproj

/-- For $b_{\mathrm{H}} > 0$, `helixInv` is a left-inverse to `helix` at every arclength $s$. -/
theorem helixInv_helix {aH bH : ℝ} (hb : 0 < bH) (s : ℝ) :
    helixInv aH bH (helix aH bH s) = s := by
  have hl : helixScale aH bH ≠ 0 := (helixScale_pos (Or.inr hb)).ne'
  rw [helixInv_apply, helix_two]; field_simp [hb.ne', hl]

/-- For $b_{\mathrm{H}} > 0$, the circular helix $\gamma : \mathbb{R} \to \mathbb{R}^3$ is globally
injective (has no self-intersections). -/
theorem injective_helix {aH bH : ℝ} (hb : 0 < bH) : Function.Injective (helix aH bH) :=
  Function.LeftInverse.injective (helixInv_helix hb)

/-- For $b_{\mathrm{H}} > 0$, $\gamma$ restricts to a bijection from $\mathbb{R}$ onto its trace
$\mathcal{S} = \gamma(\mathbb{R})$. -/
theorem bijective_rangeFactorization_helix {aH bH : ℝ} (hb : 0 < bH) :
    Function.Bijective (rangeFactorization (helix aH bH)) :=
  ⟨rangeFactorization_injective.mpr (injective_helix hb), fun ⟨_, s, rfl⟩ ↦ ⟨s, rfl⟩⟩

/-- On the trace $\mathcal{S}$, `helixInv` is a two-sided inverse to `helix`. -/
theorem helix_helixInv_of_mem {aH bH : ℝ} (hb : 0 < bH) {p : Vec3} (hp : p ∈ helixTrace aH bH) :
    helix aH bH (helixInv aH bH p) = p := by
  rcases hp with ⟨s, rfl⟩; rw [helixInv_helix hb]

/-- Screw-translation law: advancing arclength by one turn length $L = 2\pi l$ shifts $\gamma(s)$
vertically by the pitch $(0, 0, 2\pi b_{\mathrm{H}})$. -/
theorem helix_add_turnLength {aH bH : ℝ} (h : 0 < aH ∨ 0 < bH) (s : ℝ) :
    helix aH bH (s + helixTurnLength aH bH) = helix aH bH s + vec3 0 0 (helixPitch bH) := by
  have hl : helixScale aH bH ≠ 0 := (helixScale_pos h).ne'
  have hdiv := add_helixTurnLength_div h s
  ext i
  fin_cases i
  · simp [helix_apply, vec3_def, hdiv, Real.cos_add_two_pi]
  · simp [helix_apply, vec3_def, hdiv, Real.sin_add_two_pi]
  · simp only [Fin.reduceFinMk, Fin.isValue, PiLp.add_apply, helix_two, vec3_two,
      helixTurnLength_def, helixPitch_def]
    field_simp [hl]

/-- For $b_{\mathrm{H}} > 0$, the helix $\gamma$ is not periodic with period $L = 2\pi l$. -/
theorem not_periodic_helix {aH bH : ℝ} (hb : 0 < bH) :
    ¬ Function.Periodic (helix aH bH) (helixTurnLength aH bH) := by
  intro hper
  have h0 := congrArg (fun v : Vec3 ↦ v 2) (hper 0)
  rw [helix_add_turnLength (Or.inr hb) 0] at h0
  simp only [PiLp.add_apply, helix_two, mul_zero, zero_div, vec3_two, zero_add,
    helixPitch_def] at h0
  have hpos : 0 < 2 * Real.pi * bH := by positivity
  linarith

/-- Concrete counterexample for $a_{\mathrm{H}} = 1, b_{\mathrm{H}} = 1$: $\gamma$ is not periodic
with period $L = 2\pi \sqrt{2}$. -/
theorem not_periodic_helix_one_one : ¬ Function.Periodic (helix 1 1) (helixTurnLength 1 1) :=
  not_periodic_helix one_pos

/-! ### Frenet Frame, Structure Equations, and Curvature/Torsion Invariants -/

/-- Unit tangent vector field $T(s)$ of the circular helix, defined via
`InnerProductGeometry.curveTangent`. -/
noncomputable def helixTangent (aH bH : ℝ) (s : ℝ) : Vec3 := curveTangent (helix aH bH) s

theorem helixTangent_def (aH bH : ℝ) : helixTangent aH bH = curveTangent (helix aH bH) := by rfl
theorem helixTangent_apply (aH bH s : ℝ) :
    helixTangent aH bH s = curveTangent (helix aH bH) s := by rfl

/-- Principal Frenet normal vector field $N(s)$ of the circular helix, defined via
`InnerProductGeometry.principalNormal`. -/
noncomputable def helixNormal (aH bH : ℝ) (s : ℝ) : Vec3 := principalNormal (helix aH bH) s

theorem helixNormal_def (aH bH : ℝ) : helixNormal aH bH = principalNormal (helix aH bH) := by rfl
theorem helixNormal_apply (aH bH s : ℝ) :
    helixNormal aH bH s = principalNormal (helix aH bH) s := by rfl

/-- Frenet binormal vector field $B(s)$ of the circular helix, defined via
`InnerProductGeometry.curveBinormal`. -/
noncomputable def helixBinormal (aH bH : ℝ) (s : ℝ) : Vec3 := curveBinormal (helix aH bH) s

theorem helixBinormal_def (aH bH : ℝ) : helixBinormal aH bH = curveBinormal (helix aH bH) := by rfl
theorem helixBinormal_apply (aH bH s : ℝ) :
    helixBinormal aH bH s = curveBinormal (helix aH bH) s := by rfl

/-- Constant total curvature $\kappa = a_{\mathrm{H}} / (a_{\mathrm{H}}^2 + b_{\mathrm{H}}^2)$ of
the circular helix. -/
noncomputable def helixCurvature (aH bH : ℝ) : ℝ := aH / (aH ^ 2 + bH ^ 2)

theorem helixCurvature_def (aH bH : ℝ) : helixCurvature aH bH = aH / (aH ^ 2 + bH ^ 2) := by rfl

/-- For $a_{\mathrm{H}} > 0$, the helix curvature $\kappa$ is strictly positive. -/
theorem helixCurvature_pos {aH : ℝ} (ha : 0 < aH) (bH : ℝ) : 0 < helixCurvature aH bH := by
  rw [helixCurvature_def]; positivity

/-- Constant Frenet torsion $\tau = b_{\mathrm{H}} / (a_{\mathrm{H}}^2 + b_{\mathrm{H}}^2)$ of the
circular helix. -/
noncomputable def helixTorsion (aH bH : ℝ) : ℝ := bH / (aH ^ 2 + bH ^ 2)

theorem helixTorsion_def (aH bH : ℝ) : helixTorsion aH bH = bH / (aH ^ 2 + bH ^ 2) := by rfl

/-- For $b_{\mathrm{H}} > 0$, the helix torsion $\tau$ is strictly positive. -/
theorem helixTorsion_pos (aH : ℝ) {bH : ℝ} (hb : 0 < bH) : 0 < helixTorsion aH bH := by
  rw [helixTorsion_def]; positivity

/-- Geodesic curvature $\kappa_g = 0$ in the Frenet frame of the circular helix. -/
def helixGeodesicCurvature : ℝ := 0

@[simp] theorem helixGeodesicCurvature_eq_zero : helixGeodesicCurvature = 0 := by rfl

/-- Normal curvature $\kappa_n = \kappa$ in the Frenet frame of the circular helix. -/
noncomputable def helixNormalCurvature (aH bH : ℝ) : ℝ := helixCurvature aH bH

theorem helixNormalCurvature_def (aH bH : ℝ) :
    helixNormalCurvature aH bH = helixCurvature aH bH := by rfl

/-- Since $\gamma$ has unit speed, $T(s) = \gamma'(s)$ whenever $a_{\mathrm{H}} > 0$ or
$b_{\mathrm{H}} > 0$. -/
theorem helixTangent_eq_deriv {aH bH : ℝ} (h : 0 < aH ∨ 0 < bH) (s : ℝ) :
    helixTangent aH bH s = deriv (helix aH bH) s := by
  rw [helixTangent_apply, curveTangent_def, norm_deriv_helix h, inv_one, one_smul]

/-- Explicit coordinate formula for the unit tangent vector $T(s)$. -/
theorem helixTangent_eq (aH bH s : ℝ) :
    helixTangent aH bH s =
      (helixScale aH bH)⁻¹ • vec3 (-aH * Real.sin (s / helixScale aH bH))
        (aH * Real.cos (s / helixScale aH bH)) bH := by
  by_cases h0 : aH = 0 ∧ bH = 0
  · rcases h0 with ⟨rfl, rfl⟩
    have hl0 : helixScale 0 0 = 0 := by simp [helixScale_def]
    simp [helixTangent_apply, curveTangent_def, deriv_helix, hl0]
  · have hl_pos : 0 < helixScale aH bH := by
      rw [helixScale_def, Real.sqrt_pos]
      rcases not_and_or.mp h0 with ha | hb
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)
    have hnorm : ‖deriv (helix aH bH) s‖ = 1 := by
      rw [deriv_helix, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hl_pos)]
      have hv : ‖vec3 (-aH * Real.sin (s / helixScale aH bH))
          (aH * Real.cos (s / helixScale aH bH)) bH‖ = helixScale aH bH := by
        refine (sq_eq_sq₀ (norm_nonneg _) hl_pos.le).mp ?_
        rw [norm_sq_vec3, helixScale_sq]
        linear_combination aH ^ 2 * Real.sin_sq_add_cos_sq (s / helixScale aH bH)
      rw [hv, inv_mul_cancel₀ hl_pos.ne']
    rw [helixTangent_apply, curveTangent_def, hnorm, inv_one, one_smul, deriv_helix]

private lemma hasDerivAt_helixTangent_raw (aH bH s : ℝ) :
    HasDerivAt (helixTangent aH bH)
      ((-(helixScale aH bH ^ 2)⁻¹ * aH) •
        vec3 (Real.cos (s / helixScale aH bH)) (Real.sin (s / helixScale aH bH)) 0) s := by
  let l := helixScale aH bH
  have hfn : helixTangent aH bH = fun r ↦
      vec3 (-(aH / l) * Real.sin (r / l)) ((aH / l) * Real.cos (r / l)) (bH / l) := by
    ext r i; fin_cases i <;> simp [helixTangent_eq, vec3_def, l, div_eq_inv_mul] <;> ring
  rw [hfn]
  have harg := hasDerivAt_div_helixScale aH bH s
  have h0 := (harg.sin.const_mul (-(aH / l))).congr_deriv
    (show -(aH / l) * (Real.cos (s / l) * l⁻¹) = -(l ^ 2)⁻¹ * aH * Real.cos (s / l) by ring)
  have h1 := (harg.cos.const_mul (aH / l)).congr_deriv
    (show aH / l * (-Real.sin (s / l) * l⁻¹) = -(l ^ 2)⁻¹ * aH * Real.sin (s / l) by ring)
  have h2 : HasDerivAt (fun _ : ℝ ↦ bH / l) 0 s := hasDerivAt_const s (bH / l)
  refine (hasDerivAt_vec3 h0 h1 h2).congr_deriv ?_
  ext i; fin_cases i <;> simp [vec3_def, l]

private lemma curveNormalAccel_helix {aH bH : ℝ} (h : 0 < aH ∨ 0 < bH) (s : ℝ) :
    curveNormalAccel (helix aH bH) s = deriv (helixTangent aH bH) s := by
  have hγ : ContDiffAt ℝ 2 (helix aH bH) s :=
    ((contDiff_helix aH bH).of_le (by simp)).contDiffAt
  have hunit : ∀ᶠ r in nhds s, ‖deriv (helix aH bH) r‖ = 1 :=
    Filter.Eventually.of_forall fun r ↦ norm_deriv_helix h r
  rw [curveNormalAccel_of_unitSpeed hγ hunit]
  rw [funext fun r ↦ helixTangent_eq_deriv h r]

private lemma norm_unit_circle_vec3 (θ : ℝ) : ‖vec3 (Real.cos θ) (Real.sin θ) 0‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [norm_sq_vec3]; linear_combination Real.cos_sq_add_sin_sq θ

/-- Agreement of `InnerProductGeometry.frenetCurvature` on `helix aH bH` with `helixCurvature`
for $a_{\mathrm{H}} > 0$. -/
@[simp]
theorem frenetCurvature_helix {aH : ℝ} (ha : 0 < aH) (bH s : ℝ) :
    frenetCurvature (helix aH bH) s = helixCurvature aH bH := by
  have hγ : ContDiffAt ℝ 2 (helix aH bH) s :=
    ((contDiff_helix aH bH).of_le (by simp)).contDiffAt
  have hunit : ∀ᶠ r in nhds s, ‖deriv (helix aH bH) r‖ = 1 :=
    Filter.Eventually.of_forall fun r ↦ norm_deriv_helix (Or.inl ha) r
  rw [frenetCurvature_of_unitSpeed hγ hunit, ← curveNormalAccel_of_unitSpeed hγ hunit,
    curveNormalAccel_helix (Or.inl ha), (hasDerivAt_helixTangent_raw aH bH s).deriv,
    helixScale_sq, norm_smul, norm_unit_circle_vec3, mul_one, Real.norm_eq_abs]
  have hκ : 0 < aH / (aH ^ 2 + bH ^ 2) := by positivity
  have heq : -(aH ^ 2 + bH ^ 2)⁻¹ * aH = -(aH / (aH ^ 2 + bH ^ 2)) := by ring
  rw [heq, abs_neg, abs_of_pos hκ, helixCurvature_def]

/-- The Frenet normal equals the normalized tangent derivative $\|T'(s)\|^{-1} T'(s)$ whenever
$a_{\mathrm{H}} > 0$ or $b_{\mathrm{H}} > 0$. -/
theorem helixNormal_eq_deriv_helixTangent {aH bH : ℝ} (h : 0 < aH ∨ 0 < bH) (s : ℝ) :
    helixNormal aH bH s = ‖deriv (helixTangent aH bH) s‖⁻¹ • deriv (helixTangent aH bH) s := by
  rw [helixNormal_apply, principalNormal_def, curveNormalAccel_helix h]

/-- Explicit coordinate formula $N(s) = -(\cos(s/l), \sin(s/l), 0)$ for $a_{\mathrm{H}} > 0$. -/
theorem helixNormal_eq {aH : ℝ} (ha : 0 < aH) (bH s : ℝ) :
    helixNormal aH bH s =
      -vec3 (Real.cos (s / helixScale aH bH)) (Real.sin (s / helixScale aH bH)) 0 := by
  rw [helixNormal_eq_deriv_helixTangent (Or.inl ha),
    (hasDerivAt_helixTangent_raw aH bH s).deriv, helixScale_sq, norm_smul,
    norm_unit_circle_vec3, mul_one, Real.norm_eq_abs]
  have hκ : 0 < aH / (aH ^ 2 + bH ^ 2) := by positivity
  have heq : -(aH ^ 2 + bH ^ 2)⁻¹ * aH = -(aH / (aH ^ 2 + bH ^ 2)) := by ring
  rw [heq, abs_neg, abs_of_pos hκ, smul_smul]
  have hcancel : (aH / (aH ^ 2 + bH ^ 2))⁻¹ * -(aH / (aH ^ 2 + bH ^ 2)) = -1 := by
    field_simp [hκ.ne']
  rw [hcancel, neg_one_smul]

/-- The binormal vector $B(s)$ equals the cross product $T(s) \times N(s)$. -/
theorem helixBinormal_eq_cross3 (aH bH s : ℝ) :
    helixBinormal aH bH s = cross3 (helixTangent aH bH s) (helixNormal aH bH s) :=
  curveBinormal_eq_cross3 (helix aH bH) s

/-- Explicit coordinate formula
$B(s) = l^{-1} (b_{\mathrm{H}} \sin(s/l), -b_{\mathrm{H}} \cos(s/l), a_{\mathrm{H}})$ for
$a_{\mathrm{H}} > 0$. -/
theorem helixBinormal_eq {aH : ℝ} (ha : 0 < aH) (bH s : ℝ) :
    helixBinormal aH bH s =
      (helixScale aH bH)⁻¹ • vec3 (bH * Real.sin (s / helixScale aH bH))
        (-bH * Real.cos (s / helixScale aH bH)) aH := by
  rw [helixBinormal_eq_cross3, helixTangent_eq, helixNormal_eq ha, cross3_smul_left,
    cross3_neg_right, cross3_vec3]
  ext i
  fin_cases i
  · simp [vec3_def]
  · simp [vec3_def]
  · simp only [Fin.reduceFinMk, Fin.isValue, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      vec3_two]
    have htrig : -(-aH * Real.sin (s / helixScale aH bH) * Real.sin (s / helixScale aH bH) -
        aH * Real.cos (s / helixScale aH bH) * Real.cos (s / helixScale aH bH)) = aH := by
      linear_combination aH * Real.sin_sq_add_cos_sq (s / helixScale aH bH)
    rw [htrig]

private lemma deriv_helix_ne_zero {aH bH : ℝ} (h : 0 < aH ∨ 0 < bH) (s : ℝ) :
    deriv (helix aH bH) s ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_deriv_helix h]; exact one_ne_zero

private lemma curveNormalAccel_helix_ne_zero {aH : ℝ} (ha : 0 < aH) (bH s : ℝ) :
    curveNormalAccel (helix aH bH) s ≠ 0 := by
  have hpos : 0 < frenetCurvature (helix aH bH) s := by
    rw [frenetCurvature_helix ha]; exact helixCurvature_pos ha bH
  exact (frenetCurvature_pos_iff.mp hpos).2

/-- First Frenet structure equation $T'(s) = \kappa N(s)$ for $a_{\mathrm{H}} > 0$. -/
theorem deriv_helixTangent {aH : ℝ} (ha : 0 < aH) (bH s : ℝ) :
    deriv (helixTangent aH bH) s = helixCurvature aH bH • helixNormal aH bH s := by
  have hγ : ContDiffAt ℝ 2 (helix aH bH) s :=
    ((contDiff_helix aH bH).of_le (by simp)).contDiffAt
  rw [helixTangent_def, deriv_curveTangent hγ (deriv_helix_ne_zero (Or.inl ha) s),
    norm_deriv_helix (Or.inl ha), one_mul, frenetCurvature_helix ha, helixNormal_apply]

/-- Third Frenet structure equation $B'(s) = -\tau N(s)$ for $a_{\mathrm{H}} > 0$. -/
theorem deriv_helixBinormal {aH : ℝ} (ha : 0 < aH) (bH s : ℝ) :
    deriv (helixBinormal aH bH) s = -(helixTorsion aH bH) • helixNormal aH bH s := by
  let l := helixScale aH bH
  have hfn : helixBinormal aH bH = fun r ↦
      vec3 ((bH / l) * Real.sin (r / l)) (-(bH / l) * Real.cos (r / l)) (aH / l) := by
    ext r i; fin_cases i <;> simp [helixBinormal_eq ha, vec3_def, l, div_eq_inv_mul] <;> ring
  have harg := hasDerivAt_div_helixScale aH bH s
  have h0 := (harg.sin.const_mul (bH / l)).congr_deriv
    (show bH / l * (Real.cos (s / l) * l⁻¹) = (l ^ 2)⁻¹ * bH * Real.cos (s / l) by ring)
  have h1 := (harg.cos.const_mul (-(bH / l))).congr_deriv
    (show -(bH / l) * (-Real.sin (s / l) * l⁻¹) = (l ^ 2)⁻¹ * bH * Real.sin (s / l) by ring)
  have h2 : HasDerivAt (fun _ : ℝ ↦ aH / l) 0 s := hasDerivAt_const s (aH / l)
  rw [hfn, (hasDerivAt_vec3 h0 h1 h2).deriv, helixNormal_eq ha, helixTorsion_def]
  have hl2 : l ^ 2 = aH ^ 2 + bH ^ 2 := helixScale_sq aH bH
  ext i; fin_cases i <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, PiLp.smul_apply,
      PiLp.neg_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two, hl2]
    ring

/-- Right-handed orthonormality of the moving Frenet frame $(T(s), N(s), B(s))$ for
$a_{\mathrm{H}} > 0$. -/
theorem isRightHandedFrame3_helix {aH : ℝ} (ha : 0 < aH) (bH s : ℝ) :
    IsRightHandedFrame3 (helixTangent aH bH s) (helixNormal aH bH s) (helixBinormal aH bH s) :=
  isRightHandedFrame3_frenetFrame (deriv_helix_ne_zero (Or.inl ha) s)
    (curveNormalAccel_helix_ne_zero ha bH s)

/-- Agreement of `InnerProductGeometry.frenetTorsion` on `helix aH bH` with `helixTorsion`
for $a_{\mathrm{H}} > 0$. -/
@[simp]
theorem frenetTorsion_helix {aH : ℝ} (ha : 0 < aH) (bH s : ℝ) :
    frenetTorsion (helix aH bH) s = helixTorsion aH bH := by
  have hfr := isRightHandedFrame3_helix ha bH s
  rw [frenetTorsion_def, norm_deriv_helix (Or.inl ha), inv_one, ← helixBinormal_def,
    deriv_helixBinormal ha, ← helixNormal_apply, real_inner_smul_left, hfr.inner_n_n]
  ring

/-- Second Frenet structure equation $N'(s) = -\kappa T(s) + \tau B(s)$ for $a_{\mathrm{H}} > 0$. -/
theorem deriv_helixNormal {aH : ℝ} (ha : 0 < aH) (bH s : ℝ) :
    deriv (helixNormal aH bH) s =
      -(helixCurvature aH bH) • helixTangent aH bH s +
        helixTorsion aH bH • helixBinormal aH bH s := by
  have hγ : ContDiffAt ℝ 3 (helix aH bH) s :=
    ((contDiff_helix aH bH).of_le (by simp)).contDiffAt
  rw [helixNormal_def, deriv_principalNormal hγ (deriv_helix_ne_zero (Or.inl ha) s)
      (curveNormalAccel_helix_ne_zero ha bH s),
    norm_deriv_helix (Or.inl ha), one_mul, one_mul, frenetCurvature_helix ha,
    frenetTorsion_helix ha, helixTangent_apply, helixBinormal_apply]

/-- Full Frenet structure system in $(\kappa_g, \kappa_n, \tau)$ notation for
$a_{\mathrm{H}} > 0$. -/
theorem frenet_structure_equations_helix {aH : ℝ} (ha : 0 < aH) (bH s : ℝ) :
    deriv (helixTangent aH bH) s =
        helixNormalCurvature aH bH • helixNormal aH bH s -
          helixGeodesicCurvature • helixBinormal aH bH s ∧
      deriv (helixNormal aH bH) s =
        -(helixNormalCurvature aH bH) • helixTangent aH bH s +
          helixTorsion aH bH • helixBinormal aH bH s ∧
      deriv (helixBinormal aH bH) s =
        helixGeodesicCurvature • helixTangent aH bH s -
          helixTorsion aH bH • helixNormal aH bH s := by
  simp [helixNormalCurvature_def, deriv_helixTangent ha, deriv_helixNormal ha,
    deriv_helixBinormal ha, neg_smul]

/-- Inner-product identities for the geodesic curvature:
$B'(s) \cdot T(s) = -T'(s) \cdot B(s) = \kappa_g = 0$. -/
theorem helixGeodesicCurvature_eq_inner {aH : ℝ} (ha : 0 < aH) (bH s : ℝ) :
    ⟪deriv (helixBinormal aH bH) s, helixTangent aH bH s⟫ = helixGeodesicCurvature ∧
      -⟪deriv (helixTangent aH bH) s, helixBinormal aH bH s⟫ = helixGeodesicCurvature := by
  have hfr := isRightHandedFrame3_helix ha bH s
  rw [deriv_helixBinormal ha, deriv_helixTangent ha, real_inner_smul_left, real_inner_smul_left,
    hfr.inner_n_t, hfr.inner_n_b]
  simp

/-- Inner-product and norm identities for the normal curvature:
$T'(s) \cdot N(s) = -N'(s) \cdot T(s) = \|T'(s)\| = \kappa_n$. -/
theorem helixNormalCurvature_eq_inner {aH : ℝ} (ha : 0 < aH) (bH s : ℝ) :
    ⟪deriv (helixTangent aH bH) s, helixNormal aH bH s⟫ = helixNormalCurvature aH bH ∧
      -⟪deriv (helixNormal aH bH) s, helixTangent aH bH s⟫ = helixNormalCurvature aH bH ∧
      ‖deriv (helixTangent aH bH) s‖ = helixNormalCurvature aH bH := by
  have hfr := isRightHandedFrame3_helix ha bH s
  have hκ_pos : 0 < helixCurvature aH bH := helixCurvature_pos ha bH
  rw [deriv_helixTangent ha, deriv_helixNormal ha, real_inner_smul_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, hfr.inner_n_n, hfr.inner_t_t, hfr.inner_b_t,
    norm_smul, hfr.norm_n, mul_one, Real.norm_eq_abs, abs_of_pos hκ_pos, helixNormalCurvature_def]
  exact ⟨by ring, by ring, by ring⟩

/-- Inner-product identities for the torsion:
$N'(s) \cdot B(s) = -B'(s) \cdot N(s) = \tau$. -/
theorem helixTorsion_eq_inner {aH : ℝ} (ha : 0 < aH) (bH s : ℝ) :
    ⟪deriv (helixNormal aH bH) s, helixBinormal aH bH s⟫ = helixTorsion aH bH ∧
      -⟪deriv (helixBinormal aH bH) s, helixNormal aH bH s⟫ = helixTorsion aH bH := by
  have hfr := isRightHandedFrame3_helix ha bH s
  rw [deriv_helixNormal ha, deriv_helixBinormal ha, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, hfr.inner_t_b, hfr.inner_b_b, hfr.inner_n_n]
  exact ⟨by ring, by ring⟩

private lemma sqrt_one_add_div_sq {aH : ℝ} (ha : 0 < aH) (bH : ℝ) :
    √(1 + (bH / aH) ^ 2) = helixScale aH bH / aH := by
  have h1 : 1 + (bH / aH) ^ 2 = (aH ^ 2 + bH ^ 2) / aH ^ 2 := by field_simp [ha.ne']
  rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq ha.le, helixScale_def]

/-- Trigonometric identity $\sin(\alpha) = b_{\mathrm{H}} / l$ ($a_{\mathrm{H}} > 0$). -/
theorem sin_helixSlopeAngle {aH : ℝ} (ha : 0 < aH) (bH : ℝ) :
    Real.sin (helixSlopeAngle aH bH) = bH / helixScale aH bH := by
  have hl : helixScale aH bH ≠ 0 := (helixScale_pos (Or.inl ha)).ne'
  rw [helixSlopeAngle_def, Real.sin_arctan, sqrt_one_add_div_sq ha]
  field_simp [ha.ne', hl]

/-- Trigonometric identity $\cos(\alpha) = a_{\mathrm{H}} / l$ ($a_{\mathrm{H}} > 0$). -/
theorem cos_helixSlopeAngle {aH : ℝ} (ha : 0 < aH) (bH : ℝ) :
    Real.cos (helixSlopeAngle aH bH) = aH / helixScale aH bH := by
  have hl : helixScale aH bH ≠ 0 := (helixScale_pos (Or.inl ha)).ne'
  rw [helixSlopeAngle_def, Real.cos_arctan, sqrt_one_add_div_sq ha]
  field_simp [ha.ne', hl]

/-- Torsion in terms of slope angle: $\tau = \sin(\alpha) / l$ for $a_{\mathrm{H}} > 0$. -/
theorem helixTorsion_eq_sin_div {aH : ℝ} (ha : 0 < aH) (bH : ℝ) :
    helixTorsion aH bH = Real.sin (helixSlopeAngle aH bH) / helixScale aH bH := by
  rw [sin_helixSlopeAngle ha, div_div, ← sq, helixScale_sq, helixTorsion_def]

/-- Curvature in terms of slope angle: $\kappa = \cos(\alpha) / l$ for $a_{\mathrm{H}} > 0$. -/
theorem helixCurvature_eq_cos_div {aH : ℝ} (ha : 0 < aH) (bH : ℝ) :
    helixCurvature aH bH = Real.cos (helixSlopeAngle aH bH) / helixScale aH bH := by
  rw [cos_helixSlopeAngle ha, div_div, ← sq, helixScale_sq, helixCurvature_def]

/-- Total curvature relation $\kappa = \sqrt{\kappa_g^2 + \kappa_n^2}$ for $a_{\mathrm{H}} > 0$. -/
theorem helixCurvature_eq_total {aH : ℝ} (ha : 0 < aH) (bH : ℝ) :
    helixCurvature aH bH = √(helixGeodesicCurvature ^ 2 + helixNormalCurvature aH bH ^ 2) := by
  rw [helixGeodesicCurvature_eq_zero, helixNormalCurvature_def, zero_pow two_ne_zero, zero_add,
    Real.sqrt_sq (helixCurvature_pos ha bH).le]

/-- $C^\infty$ smoothness of `helixTangent`. -/
theorem contDiff_helixTangent (aH bH : ℝ) : ContDiff ℝ ∞ (helixTangent aH bH) := by
  rw [funext (helixTangent_eq aH bH)]
  exact (contDiff_const (c := (helixScale aH bH)⁻¹)).smul (contDiff_vec3
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const _)))
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_id.div_const _)))
    contDiff_const)

/-- $C^\infty$ smoothness of `helixNormal` for $a_{\mathrm{H}} > 0$. -/
theorem contDiff_helixNormal {aH : ℝ} (ha : 0 < aH) (bH : ℝ) :
    ContDiff ℝ ∞ (helixNormal aH bH) := by
  rw [funext (helixNormal_eq ha bH)]
  exact (contDiff_vec3
    (Real.contDiff_cos.comp (contDiff_id.div_const _))
    (Real.contDiff_sin.comp (contDiff_id.div_const _))
    contDiff_const).neg

/-- $C^\infty$ smoothness of `helixBinormal` for $a_{\mathrm{H}} > 0$. -/
theorem contDiff_helixBinormal {aH : ℝ} (ha : 0 < aH) (bH : ℝ) :
    ContDiff ℝ ∞ (helixBinormal aH bH) := by
  rw [funext (helixBinormal_eq ha bH)]
  exact (contDiff_const (c := (helixScale aH bH)⁻¹)).smul (contDiff_vec3
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const _)))
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_id.div_const _)))
    contDiff_const)

/-- Strict $L$-periodicity of the unit tangent field $T(s)$ ($L = 2\pi l$). -/
theorem periodic_helixTangent {aH bH : ℝ} (h : 0 < aH ∨ 0 < bH) :
    Function.Periodic (helixTangent aH bH) (helixTurnLength aH bH) := fun s ↦ by
  rw [helixTangent_eq, helixTangent_eq, add_helixTurnLength_div h, Real.sin_add_two_pi,
    Real.cos_add_two_pi]

/-- Strict $L$-periodicity of the principal normal field $N(s)$ for $a_{\mathrm{H}} > 0$. -/
theorem periodic_helixNormal {aH : ℝ} (ha : 0 < aH) (bH : ℝ) :
    Function.Periodic (helixNormal aH bH) (helixTurnLength aH bH) := fun s ↦ by
  rw [helixNormal_eq ha, helixNormal_eq ha, add_helixTurnLength_div (Or.inl ha),
    Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Strict $L$-periodicity of the binormal field $B(s)$ for $a_{\mathrm{H}} > 0$. -/
theorem periodic_helixBinormal {aH : ℝ} (ha : 0 < aH) (bH : ℝ) :
    Function.Periodic (helixBinormal aH bH) (helixTurnLength aH bH) := fun s ↦ by
  rw [helixBinormal_eq ha, helixBinormal_eq ha, add_helixTurnLength_div (Or.inl ha),
    Real.sin_add_two_pi, Real.cos_add_two_pi]

/-! ### Transverse Disks, Waveguide Domain, Non-Self-Intersection, Projection, and Phase -/

/-- Transverse open disk $D(s)$ of radius $R$ centered at $\gamma(s)$ in the plane orthogonal to
$T(s)$. -/
noncomputable def transverseDisk (aH bH R s : ℝ) : Set Vec3 :=
  {p : Vec3 | ⟪p - helix aH bH s, helixTangent aH bH s⟫ = 0 ∧ ‖p - helix aH bH s‖ < R}

theorem transverseDisk_def (aH bH R s : ℝ) :
    transverseDisk aH bH R s =
      {p : Vec3 | ⟪p - helix aH bH s, helixTangent aH bH s⟫ = 0 ∧ ‖p - helix aH bH s‖ < R} := by
  rfl

@[simp] theorem mem_transverseDisk_iff {aH bH R s : ℝ} {p : Vec3} :
    p ∈ transverseDisk aH bH R s ↔
      ⟪p - helix aH bH s, helixTangent aH bH s⟫ = 0 ∧ ‖p - helix aH bH s‖ < R := by rfl

/-- For $R > 0$, the centerline point $\gamma(s)$ belongs to the transverse disk $D(s)$. -/
theorem center_mem_transverseDisk (aH bH : ℝ) {R : ℝ} (hR : 0 < R) (s : ℝ) :
    helix aH bH s ∈ transverseDisk aH bH R s := by
  simp [hR]

/-- Normal-plane coordinate parameterization of $D(s)$: for $a_{\mathrm{H}} > 0$ and $R > 0$,
$p \in D(s)$ if and only if $p = \gamma(s) + x N(s) + y B(s)$ with $x^2 + y^2 < R^2$. -/
theorem mem_transverseDisk_iff_exists {aH : ℝ} (ha : 0 < aH) (bH : ℝ) {R : ℝ} (hR : 0 < R)
    (s : ℝ) {p : Vec3} :
    p ∈ transverseDisk aH bH R s ↔
      ∃ x y : ℝ, x ^ 2 + y ^ 2 < R ^ 2 ∧
        p = helix aH bH s + x • helixNormal aH bH s + y • helixBinormal aH bH s := by
  have hfr := isRightHandedFrame3_helix ha bH s
  have hnorm_combo : ∀ x y : ℝ,
      ‖x • helixNormal aH bH s + y • helixBinormal aH bH s‖ ^ 2 = x ^ 2 + y ^ 2 := fun x y ↦ by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      hfr.inner_n_n, hfr.inner_n_b, hfr.inner_b_n, hfr.inner_b_b]
    ring
  constructor
  · rintro ⟨horth, hlt⟩
    let v := p - helix aH bH s
    let x := ⟪helixNormal aH bH s, v⟫
    let y := ⟪helixBinormal aH bH s, v⟫
    have hv : v = x • helixNormal aH bH s + y • helixBinormal aH bH s := by
      have htv : ⟪helixTangent aH bH s, v⟫ = 0 := by rwa [real_inner_comm]
      simpa [htv, x, y] using hfr.eq_inner_smul_add v
    refine ⟨x, y, ?_, ?_⟩
    · rw [← hnorm_combo, ← hv]; exact (sq_lt_sq₀ (norm_nonneg v) hR.le).mpr hlt
    · calc
        p = helix aH bH s + v := (add_sub_cancel (helix aH bH s) p).symm
        _ = helix aH bH s + x • helixNormal aH bH s + y • helixBinormal aH bH s := by
          rw [hv, add_assoc]
  · rintro ⟨x, y, hxy, rfl⟩
    have hsub : helix aH bH s + x • helixNormal aH bH s + y • helixBinormal aH bH s -
        helix aH bH s = x • helixNormal aH bH s + y • helixBinormal aH bH s := by abel
    rw [mem_transverseDisk_iff, hsub]
    refine ⟨?_, (sq_lt_sq₀ (norm_nonneg _) hR.le).mp (by rwa [hnorm_combo])⟩
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hfr.inner_n_t, hfr.inner_b_t]
    ring

/-- Infinite helical waveguide domain $\Omega = \bigcup_{s \in \mathbb{R}} D(s)$. -/
noncomputable def helicalWaveguideSet (aH bH R : ℝ) : Set Vec3 :=
  ⋃ s : ℝ, transverseDisk aH bH R s

theorem helicalWaveguideSet_def (aH bH R : ℝ) :
    helicalWaveguideSet aH bH R = ⋃ s : ℝ, transverseDisk aH bH R s := by rfl

@[simp] theorem mem_helicalWaveguideSet_iff {aH bH R : ℝ} {p : Vec3} :
    p ∈ helicalWaveguideSet aH bH R ↔ ∃ s : ℝ, p ∈ transverseDisk aH bH R s := mem_iUnion

/-- Every transverse disk $D(s)$ is contained in the waveguide domain $\Omega$. -/
theorem subset_helicalWaveguideSet (aH bH R s : ℝ) :
    transverseDisk aH bH R s ⊆ helicalWaveguideSet aH bH R :=
  subset_iUnion (transverseDisk aH bH R) s

/-- Standing global non-self-intersection condition: $D(s_1) \cap D(s_2) = \emptyset$ for all
$s_1 \neq s_2$. -/
def PairwiseDisjointDisks (aH bH R : ℝ) : Prop :=
  Pairwise fun s₁ s₂ : ℝ ↦ Disjoint (transverseDisk aH bH R s₁) (transverseDisk aH bH R s₂)

theorem pairwiseDisjointDisks_def (aH bH R : ℝ) :
    PairwiseDisjointDisks aH bH R =
      Pairwise fun s₁ s₂ : ℝ ↦ Disjoint (transverseDisk aH bH R s₁) (transverseDisk aH bH R s₂) :=
  by rfl

@[simp] theorem pairwiseDisjointDisks_iff {aH bH R : ℝ} :
    PairwiseDisjointDisks aH bH R ↔
      ∀ ⦃s₁ s₂ : ℝ⦄, s₁ ≠ s₂ → Disjoint (transverseDisk aH bH R s₁) (transverseDisk aH bH R s₂) :=
  by rfl

/-- Under `PairwiseDisjointDisks`, membership in $D(s_1)$ and $D(s_2)$ forces $s_1 = s_2$. -/
theorem PairwiseDisjointDisks.eq_of_mem {aH bH R s₁ s₂ : ℝ} {p : Vec3}
    (hd : PairwiseDisjointDisks aH bH R)
    (hp₁ : p ∈ transverseDisk aH bH R s₁) (hp₂ : p ∈ transverseDisk aH bH R s₂) :
    s₁ = s₂ := by
  by_contra hne; exact Set.disjoint_left.mp (hd hne) hp₁ hp₂

private lemma norm_helixTangent_sub_le {aH : ℝ} (ha : 0 < aH) (bH s₁ s₂ : ℝ) :
    ‖helixTangent aH bH s₂ - helixTangent aH bH s₁‖ ≤ helixCurvature aH bH * |s₂ - s₁| := by
  have hdiff : ∀ t ∈ (univ : Set ℝ), DifferentiableAt ℝ (helixTangent aH bH) t := fun t _ ↦
    (contDiff_helixTangent aH bH).contDiffAt.differentiableAt (by simp)
  have hbound : ∀ t ∈ (univ : Set ℝ), ‖deriv (helixTangent aH bH) t‖ ≤ helixCurvature aH bH := by
    intro t _
    rw [deriv_helixTangent ha, norm_smul, (isRightHandedFrame3_helix ha bH t).norm_n, mul_one,
      Real.norm_eq_abs, abs_of_pos (helixCurvature_pos ha bH)]
  simpa [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le hdiff hbound (mem_univ s₁) (mem_univ s₂)

private lemma abs_inner_helix_sub_tangent_sub_le {aH : ℝ} (ha : 0 < aH) (bH s₁ s₂ : ℝ) :
    |⟪helix aH bH s₂ - helix aH bH s₁, helixTangent aH bH s₁⟫ - (s₂ - s₁)| ≤
      helixCurvature aH bH * |s₂ - s₁| ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ ⟪helix aH bH t - helix aH bH s₁, helixTangent aH bH s₁⟫ - (t - s₁)
  let I : Set ℝ := Icc (min s₁ s₂) (max s₁ s₂)
  have hfr₁ := isRightHandedFrame3_helix ha bH s₁
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g ⟪helixTangent aH bH t - helixTangent aH bH s₁, helixTangent aH bH s₁⟫ t := by
    intro t
    have hγt : HasDerivAt (helix aH bH) (helixTangent aH bH t) t := by
      rw [helixTangent_eq_deriv (Or.inl ha)]
      exact (hasDerivAt_helix aH bH t).congr_deriv (deriv_helix aH bH t).symm
    refine (((hγt.sub_const (helix aH bH s₁)).inner ℝ
      (hasDerivAt_const t (helixTangent aH bH s₁))).sub
      ((hasDerivAt_id t).sub_const s₁)).congr_deriv ?_
    rw [inner_zero_right, zero_add, inner_sub_left, hfr₁.inner_t_t]
  have hdiff : ∀ t ∈ I, DifferentiableAt ℝ g t := fun t _ ↦ (hg_deriv t).differentiableAt
  have hbound : ∀ t ∈ I, ‖deriv g t‖ ≤ helixCurvature aH bH * |s₂ - s₁| := by
    rintro t ⟨ht_lo, ht_hi⟩
    rw [(hg_deriv t).deriv, Real.norm_eq_abs]
    have hcs := abs_real_inner_le_norm (helixTangent aH bH t - helixTangent aH bH s₁)
      (helixTangent aH bH s₁)
    rw [hfr₁.norm_t, mul_one] at hcs
    have hts₁ : |t - s₁| ≤ |s₂ - s₁| := by
      rcases le_total s₁ s₂ with hle | hle
      · rw [min_eq_left hle] at ht_lo; rw [max_eq_right hle] at ht_hi
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right hle] at ht_lo; rw [max_eq_left hle] at ht_hi
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    exact hcs.trans ((norm_helixTangent_sub_le ha bH s₁ t).trans
      (mul_le_mul_of_nonneg_left hts₁ (helixCurvature_pos ha bH).le))
  have hmvt := (convex_Icc (min s₁ s₂) (max s₁ s₂)).norm_image_sub_le_of_norm_deriv_le hdiff
    hbound ⟨min_le_left s₁ s₂, le_max_left s₁ s₂⟩ ⟨min_le_right s₁ s₂, le_max_right s₁ s₂⟩
  have hg1 : g s₁ = 0 := by simp [g]
  rw [hg1, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  simpa [g, sq, mul_assoc] using hmvt

/-- **Unconditional non-self-intersection theorem**: for any $a_{\mathrm{H}} > 0$,
$b_{\mathrm{H}} > 0$, and any radius $R \le (\kappa (1 + 2 l / b_{\mathrm{H}}))^{-1}$, the
transverse disks $D(s)$ are pairwise disjoint (`PairwiseDisjointDisks aH bH R`) and satisfy the
local curvature bound $R < \kappa^{-1}$. -/
theorem pairwiseDisjointDisks_of_le {aH bH R : ℝ} (ha : 0 < aH) (hb : 0 < bH)
    (hR : R ≤ (helixCurvature aH bH * (1 + 2 * helixScale aH bH / bH))⁻¹) :
    PairwiseDisjointDisks aH bH R ∧ R < (helixCurvature aH bH)⁻¹ := by
  have hl : 0 < helixScale aH bH := helixScale_pos (Or.inl ha)
  have hκ : 0 < helixCurvature aH bH := helixCurvature_pos ha bH
  have hfac : 1 < 1 + 2 * helixScale aH bH / bH := by
    have hdiv : 0 < 2 * helixScale aH bH / bH := by positivity
    linarith
  have hR_lt_inv : R < (helixCurvature aH bH)⁻¹ :=
    hR.trans_lt ((inv_lt_inv₀ (mul_pos hκ (by linarith)) hκ).mpr (lt_mul_of_one_lt_right hκ hfac))
  refine ⟨?_, hR_lt_inv⟩
  rw [pairwiseDisjointDisks_iff]
  intro s₁ s₂ hne
  rw [Set.disjoint_left]
  intro p ⟨horth₁, hnorm₁⟩ ⟨horth₂, hnorm₂⟩
  have hds_pos : 0 < |s₂ - s₁| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hz₁ : |p 2 - helix aH bH s₁ 2| < R :=
    (abs_coord_le_norm (p - helix aH bH s₁) 2).trans_lt hnorm₁
  have hz₂ : |p 2 - helix aH bH s₂ 2| < R :=
    (abs_coord_le_norm (p - helix aH bH s₂) 2).trans_lt hnorm₂
  have hz_diff : |helix aH bH s₂ 2 - helix aH bH s₁ 2| < 2 * R := by
    have htri := abs_sub (p 2 - helix aH bH s₁ 2) (p 2 - helix aH bH s₂ 2)
    have heq : (p 2 - helix aH bH s₁ 2) - (p 2 - helix aH bH s₂ 2) =
        helix aH bH s₂ 2 - helix aH bH s₁ 2 := by ring
    rw [heq] at htri; linarith
  have hz_eq : helix aH bH s₂ 2 - helix aH bH s₁ 2 =
      (bH / helixScale aH bH) * (s₂ - s₁) := by simp only [helix_two]; ring
  rw [hz_eq, abs_mul, abs_of_pos (div_pos hb hl)] at hz_diff
  have hds_bound : |s₂ - s₁| < 2 * helixScale aH bH * R / bH := by
    have hmul := mul_lt_mul_of_pos_left hz_diff (div_pos hl hb)
    have hcancel_lhs : helixScale aH bH / bH * (bH / helixScale aH bH * |s₂ - s₁|) = |s₂ - s₁| := by
      field_simp [hb.ne', hl.ne']
    have hcancel_rhs : helixScale aH bH / bH * (2 * R) = 2 * helixScale aH bH * R / bH := by ring
    rwa [hcancel_lhs, hcancel_rhs] at hmul
  have horth_id : ⟪helix aH bH s₂ - helix aH bH s₁, helixTangent aH bH s₁⟫ =
      ⟪p - helix aH bH s₂, helixTangent aH bH s₂ - helixTangent aH bH s₁⟫ := by
    have hdiff_p : p - helix aH bH s₁ =
        (p - helix aH bH s₂) + (helix aH bH s₂ - helix aH bH s₁) := by abel
    have h1 : ⟪p - helix aH bH s₁, helixTangent aH bH s₁⟫ = 0 := horth₁
    rw [hdiff_p, inner_add_left] at h1
    have h2 : ⟪p - helix aH bH s₂, helixTangent aH bH s₂ - helixTangent aH bH s₁⟫ =
        -⟪p - helix aH bH s₂, helixTangent aH bH s₁⟫ := by
      rw [inner_sub_right, horth₂, zero_sub]
    linarith
  have hinner_lt : |⟪helix aH bH s₂ - helix aH bH s₁, helixTangent aH bH s₁⟫| <
      R * (helixCurvature aH bH * |s₂ - s₁|) := by
    rw [horth_id]
    have hcs := abs_real_inner_le_norm (p - helix aH bH s₂)
      (helixTangent aH bH s₂ - helixTangent aH bH s₁)
    have h1 := mul_le_mul_of_nonneg_left (norm_helixTangent_sub_le ha bH s₁ s₂)
      (norm_nonneg (p - helix aH bH s₂))
    have h2 := mul_lt_mul_of_pos_right hnorm₂ (mul_pos hκ hds_pos)
    exact (hcs.trans h1).trans_lt h2
  have htaylor := abs_inner_helix_sub_tangent_sub_le ha bH s₁ s₂
  have htri_ds : |s₂ - s₁| ≤
      |⟪helix aH bH s₂ - helix aH bH s₁, helixTangent aH bH s₁⟫| +
        |⟪helix aH bH s₂ - helix aH bH s₁, helixTangent aH bH s₁⟫ - (s₂ - s₁)| := by
    have heq : s₂ - s₁ = ⟪helix aH bH s₂ - helix aH bH s₁, helixTangent aH bH s₁⟫ -
        (⟪helix aH bH s₂ - helix aH bH s₁, helixTangent aH bH s₁⟫ - (s₂ - s₁)) := by ring
    nth_rw 1 [heq]; exact abs_sub _ _
  have hcomb : |s₂ - s₁| <
      (R * helixCurvature aH bH + helixCurvature aH bH * |s₂ - s₁|) * |s₂ - s₁| := by
    nlinarith [htri_ds, hinner_lt, htaylor]
  have hgt_one : 1 < R * helixCurvature aH bH + helixCurvature aH bH * |s₂ - s₁| := by
    nlinarith [hcomb, hds_pos]
  have hden : 0 < helixCurvature aH bH * (1 + 2 * helixScale aH bH / bH) :=
    mul_pos hκ (by linarith)
  have hle_one : R * (helixCurvature aH bH * (1 + 2 * helixScale aH bH / bH)) ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_right hR hden.le
    rwa [inv_mul_cancel₀ hden.ne'] at hm
  have hlt_step := mul_lt_mul_of_pos_left hds_bound hκ
  have hid : R * helixCurvature aH bH + helixCurvature aH bH * (2 * helixScale aH bH * R / bH) =
      R * (helixCurvature aH bH * (1 + 2 * helixScale aH bH / bH)) := by ring
  linarith

/-- Intended-domain inhabitation: for all $a_{\mathrm{H}}, b_{\mathrm{H}} > 0$, there exists a
strictly positive waveguide radius $R > 0$ such that the disks $D(s)$ are pairwise disjoint,
$R < \kappa^{-1}$, and the waveguide domain $\Omega$ is nonempty. -/
theorem exists_pos_radius_pairwiseDisjointDisks {aH bH : ℝ} (ha : 0 < aH) (hb : 0 < bH) :
    ∃ R > 0, PairwiseDisjointDisks aH bH R ∧ R < (helixCurvature aH bH)⁻¹ ∧
      (helicalWaveguideSet aH bH R).Nonempty := by
  let R := (helixCurvature aH bH * (1 + 2 * helixScale aH bH / bH))⁻¹
  have hl : 0 < helixScale aH bH := helixScale_pos (Or.inl ha)
  have hκ : 0 < helixCurvature aH bH := helixCurvature_pos ha bH
  have hR_pos : 0 < R := inv_pos.mpr (mul_pos hκ (by positivity))
  obtain ⟨hd, hlt⟩ := pairwiseDisjointDisks_of_le ha hb (le_refl R)
  have hmem := subset_helicalWaveguideSet aH bH R 0 (center_mem_transverseDisk aH bH hR_pos 0)
  exact ⟨R, hR_pos, hd, hlt, ⟨helix aH bH 0, hmem⟩⟩

/-- Under `PairwiseDisjointDisks`, every point $p \in \Omega$ belongs to a unique transverse disk
$D(s)$. -/
theorem existsUnique_mem_transverseDisk {aH bH R : ℝ} (hd : PairwiseDisjointDisks aH bH R)
    {p : Vec3} (hp : p ∈ helicalWaveguideSet aH bH R) :
    ∃! s : ℝ, p ∈ transverseDisk aH bH R s := by
  rcases mem_helicalWaveguideSet_iff.mp hp with ⟨s, hs⟩
  exact ⟨s, hs, fun s' hs' ↦ hd.eq_of_mem hs' hs⟩

/-- Centerline arclength phase $S(p)$ of a point $p \in \Omega$ (equal to the unique $s$ with
$p \in D(s)$ on $\Omega$, and $0$ outside $\Omega$). -/
noncomputable def arclengthPhase (aH bH R : ℝ) (p : Vec3) : ℝ := by
  classical
  exact if hp : ∃ s : ℝ, p ∈ transverseDisk aH bH R s then hp.choose else 0

private lemma arclengthPhase_eq_dite (aH bH R : ℝ) (p : Vec3) :
    arclengthPhase aH bH R p =
      @dite ℝ (∃ s : ℝ, p ∈ transverseDisk aH bH R s) (Classical.propDecidable _)
        (fun hp ↦ hp.choose) (fun _ ↦ 0) := by rfl

/-- On $\Omega$, `arclengthPhase` selects `hp.choose` for $hp : \exists s, p \in D(s)$. -/
theorem arclengthPhase_eq_choose (aH bH R : ℝ) (p : Vec3)
    (hp : ∃ s : ℝ, p ∈ transverseDisk aH bH R s) :
    arclengthPhase aH bH R p = hp.choose := by
  rw [arclengthPhase_eq_dite]
  split_ifs
  rfl

/-- Outside $\Omega$, `arclengthPhase` defaults to $0$. -/
theorem arclengthPhase_of_not_mem {aH bH R : ℝ} {p : Vec3}
    (hp : p ∉ helicalWaveguideSet aH bH R) :
    arclengthPhase aH bH R p = 0 := by
  rw [arclengthPhase_eq_dite]
  split_ifs with h
  · exact False.elim (hp (mem_helicalWaveguideSet_iff.mpr h))
  · rfl

/-- Closest-point centerline projection $P(p) = \gamma(S(p))$ onto the circular helix. -/
noncomputable def centerlineProj (aH bH R : ℝ) (p : Vec3) : Vec3 :=
  helix aH bH (arclengthPhase aH bH R p)

theorem centerlineProj_def (aH bH R : ℝ) :
    centerlineProj aH bH R = fun p ↦ helix aH bH (arclengthPhase aH bH R p) := by rfl

theorem centerlineProj_apply (aH bH R : ℝ) (p : Vec3) :
    centerlineProj aH bH R p = helix aH bH (arclengthPhase aH bH R p) := by rfl

/-- Every projected point $P(p)$ lies on the helix trace $\mathcal{S}$. -/
theorem centerlineProj_mem_helixTrace (aH bH R : ℝ) (p : Vec3) :
    centerlineProj aH bH R p ∈ helixTrace aH bH :=
  ⟨arclengthPhase aH bH R p, rfl⟩

/-- Every $p \in \Omega$ belongs to the transverse disk $D(S(p))$ at its arclength phase $S(p)$. -/
theorem mem_transverseDisk_arclengthPhase {aH bH R : ℝ} {p : Vec3}
    (hp : p ∈ helicalWaveguideSet aH bH R) :
    p ∈ transverseDisk aH bH R (arclengthPhase aH bH R p) := by
  have hex : ∃ s : ℝ, p ∈ transverseDisk aH bH R s := mem_helicalWaveguideSet_iff.mp hp
  rw [arclengthPhase_eq_choose aH bH R p hex]
  exact hex.choose_spec

/-- Under `PairwiseDisjointDisks`, $p \in D(s)$ implies $S(p) = s$. -/
theorem arclengthPhase_eq_of_mem {aH bH R s : ℝ} {p : Vec3}
    (hd : PairwiseDisjointDisks aH bH R) (hp : p ∈ transverseDisk aH bH R s) :
    arclengthPhase aH bH R p = s :=
  hd.eq_of_mem (mem_transverseDisk_arclengthPhase (subset_helicalWaveguideSet aH bH R s hp)) hp

/-- Under `PairwiseDisjointDisks`, $p \in D(s)$ implies $P(p) = \gamma(s)$. -/
theorem centerlineProj_eq_of_mem {aH bH R s : ℝ} {p : Vec3}
    (hd : PairwiseDisjointDisks aH bH R) (hp : p ∈ transverseDisk aH bH R s) :
    centerlineProj aH bH R p = helix aH bH s := by
  rw [centerlineProj_apply, arclengthPhase_eq_of_mem hd hp]

/-- Representation identity $S = \gamma^{-1} \circ P$ for $b_{\mathrm{H}} > 0$. -/
theorem arclengthPhase_eq_helixInv_comp_centerlineProj {aH bH : ℝ} (hb : 0 < bH) (R : ℝ) :
    arclengthPhase aH bH R = helixInv aH bH ∘ centerlineProj aH bH R := by
  funext p; simp [Function.comp_apply, centerlineProj_apply, helixInv_helix hb]

/-- Closest-point orthogonality equation $(p - \gamma(S(p))) \cdot T(S(p)) = 0$ for every
$p \in \Omega$. -/
theorem inner_sub_centerlineProj_tangent {aH bH R : ℝ} {p : Vec3}
    (hp : p ∈ helicalWaveguideSet aH bH R) :
    ⟪p - helix aH bH (arclengthPhase aH bH R p),
      helixTangent aH bH (arclengthPhase aH bH R p)⟫ = 0 :=
  (mem_transverseDisk_arclengthPhase hp).1

/-- For every $p \in \Omega$, the distance $\|p - P(p)\|$ to the centerline projection is strictly
less than the waveguide radius $R$. -/
theorem norm_sub_centerlineProj_lt_radius {aH bH R : ℝ} {p : Vec3}
    (hp : p ∈ helicalWaveguideSet aH bH R) :
    ‖p - centerlineProj aH bH R p‖ < R :=
  (mem_transverseDisk_arclengthPhase hp).2

private lemma eq_arclengthPhase_of_forall_norm_sq_le {aH bH R : ℝ} (hb : 0 < bH)
    (hd : PairwiseDisjointDisks aH bH R) {p : Vec3} (hp : p ∈ helicalWaveguideSet aH bH R)
    {t₀ : ℝ} (hmin : ∀ t : ℝ, ‖p - helix aH bH t₀‖ ^ 2 ≤ ‖p - helix aH bH t‖ ^ 2) :
    t₀ = arclengthPhase aH bH R p := by
  let f : ℝ → ℝ := fun t ↦ ‖helix aH bH t - p‖ ^ 2
  have hf_eq : (fun t ↦ ‖p - helix aH bH t‖ ^ 2) = f :=
    funext fun t ↦ by rw [norm_sub_rev]
  have hf_deriv : HasDerivAt f (2 * ⟪helix aH bH t₀ - p, helixTangent aH bH t₀⟫) t₀ := by
    have hγ : HasDerivAt (helix aH bH) (helixTangent aH bH t₀) t₀ := by
      rw [helixTangent_eq_deriv (Or.inr hb)]
      exact (hasDerivAt_helix aH bH t₀).congr_deriv (deriv_helix aH bH t₀).symm
    exact (hγ.sub_const p).norm_sq
  have hmin' : ∀ t : ℝ, f t₀ ≤ f t := fun t ↦ by simpa [← hf_eq] using hmin t
  have hloc : IsLocalMin f t₀ := Filter.Eventually.of_forall hmin'
  have hzero := hloc.hasDerivAt_eq_zero hf_deriv
  have horth : ⟪p - helix aH bH t₀, helixTangent aH bH t₀⟫ = 0 := by
    have hsub_neg : p - helix aH bH t₀ = -(helix aH bH t₀ - p) := by abel
    rw [hsub_neg, inner_neg_left]
    linarith
  have hs₀_lt : ‖p - centerlineProj aH bH R p‖ < R := norm_sub_centerlineProj_lt_radius hp
  have hR_pos : 0 < R := (norm_nonneg _).trans_lt hs₀_lt
  have hlt_R : ‖p - helix aH bH t₀‖ < R :=
    (sq_lt_sq₀ (norm_nonneg _) hR_pos.le).mp
      ((hmin (arclengthPhase aH bH R p)).trans_lt
        ((sq_lt_sq₀ (norm_nonneg _) hR_pos.le).mpr hs₀_lt))
  exact (arclengthPhase_eq_of_mem hd ⟨horth, hlt_R⟩).symm

/-- Global closest-point inequality: for $b_{\mathrm{H}} > 0$ and pairwise disjoint transverse
disks, $\|p - P(p)\| \le \|p - \gamma(s)\|$ for all $p \in \Omega$ and $s \in \mathbb{R}$. -/
theorem norm_sub_centerlineProj_le {aH bH R : ℝ} (hb : 0 < bH)
    (hd : PairwiseDisjointDisks aH bH R) {p : Vec3} (hp : p ∈ helicalWaveguideSet aH bH R)
    (s : ℝ) :
    ‖p - centerlineProj aH bH R p‖ ≤ ‖p - helix aH bH s‖ := by
  let s₀ := arclengthPhase aH bH R p
  have hs₀_lt : ‖p - centerlineProj aH bH R p‖ < R := norm_sub_centerlineProj_lt_radius hp
  have hR_pos : 0 < R := (norm_nonneg _).trans_lt hs₀_lt
  have hl : 0 < helixScale aH bH := helixScale_pos (Or.inr hb)
  let M : ℝ := |s₀| + (|p 2| + R) * helixScale aH bH / bH + 1
  let f : ℝ → ℝ := fun t ↦ ‖p - helix aH bH t‖ ^ 2
  have hf_cont : Continuous f :=
    ((continuous_const.sub (contDiff_helix aH bH).continuous).norm).pow 2
  have hs₀_mem : s₀ ∈ Icc (-M) M := by
    have hdiv : 0 ≤ (|p 2| + R) * helixScale aH bH / bH := by positivity
    rw [mem_Icc]; dsimp [M]; constructor <;> linarith [neg_abs_le s₀, le_abs_self s₀]
  obtain ⟨t_min, _, ht_min⟩ := isCompact_Icc.exists_isMinOn ⟨s₀, hs₀_mem⟩ hf_cont.continuousOn
  have hglobal : ∀ t : ℝ, f t_min ≤ f t := by
    intro t
    by_cases ht : t ∈ Icc (-M) M
    · exact ht_min ht
    · have habs_gt : M < |t| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with hlt | hgt
        · rw [abs_of_neg (by linarith [hs₀_mem.1, hs₀_mem.2])]; linarith
        · exact hgt.trans_le (le_abs_self t)
      have hgt_bound : (|p 2| + R) * helixScale aH bH / bH < |t| := by
        dsimp [M] at habs_gt; linarith [abs_nonneg s₀]
      have hmul : |p 2| + R < (bH / helixScale aH bH) * |t| := by
        have h1 := mul_lt_mul_of_pos_left hgt_bound (div_pos hb hl)
        have hlhs : bH / helixScale aH bH * ((|p 2| + R) * helixScale aH bH / bH) = |p 2| + R := by
          field_simp [hb.ne', hl.ne']
        rwa [hlhs] at h1
      have hz_gt : R < |p 2 - helix aH bH t 2| := by
        have htri := abs_sub_abs_le_abs_sub (helix aH bH t 2) (p 2)
        rw [abs_sub_comm] at htri
        have hbt : helix aH bH t 2 = (bH / helixScale aH bH) * t := by rw [helix_two]; ring
        have hz_abs : |helix aH bH t 2| = (bH / helixScale aH bH) * |t| := by
          rw [hbt, abs_mul, abs_of_pos (div_pos hb hl)]
        linarith
      have hnorm_gt : R < ‖p - helix aH bH t‖ :=
        hz_gt.trans_le (abs_coord_le_norm (p - helix aH bH t) 2)
      have hfs₀_lt : f s₀ < f t := by
        dsimp [f]
        have h1 : ‖p - helix aH bH s₀‖ < ‖p - helix aH bH t‖ := by
          simpa [centerlineProj_apply, s₀] using hs₀_lt.trans hnorm_gt
        exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h1
      exact (ht_min hs₀_mem).trans hfs₀_lt.le
  have ht_eq : t_min = s₀ := eq_arclengthPhase_of_forall_norm_sq_le hb hd hp hglobal
  have hsq : ‖p - centerlineProj aH bH R p‖ ^ 2 ≤ ‖p - helix aH bH s‖ ^ 2 := by
    simpa [f, centerlineProj_apply, s₀, ht_eq] using hglobal s
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Strict global closest-point theorem**: for $b_{\mathrm{H}} > 0$ and pairwise disjoint
transverse disks, $P(p) = \gamma(S(p))$ is the unique global closest point on the helix to any
$p \in \Omega$, i.e., $\|p - P(p)\| < \|p - \gamma(s)\|$ for all $s \neq S(p)$. -/
theorem norm_sub_centerlineProj_lt {aH bH R : ℝ} (hb : 0 < bH)
    (hd : PairwiseDisjointDisks aH bH R) {p : Vec3} (hp : p ∈ helicalWaveguideSet aH bH R)
    {s : ℝ} (hs : s ≠ arclengthPhase aH bH R p) :
    ‖p - centerlineProj aH bH R p‖ < ‖p - helix aH bH s‖ := by
  refine lt_of_le_of_ne (norm_sub_centerlineProj_le hb hd hp s) fun heq ↦ hs ?_
  have hmin : ∀ t : ℝ, ‖p - helix aH bH s‖ ^ 2 ≤ ‖p - helix aH bH t‖ ^ 2 := fun t ↦ by
    rw [← heq]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_sub_centerlineProj_le hb hd hp t)
  exact eq_arclengthPhase_of_forall_norm_sq_le hb hd hp hmin

end Papers.arxiv_2506_03276
