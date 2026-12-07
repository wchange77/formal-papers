module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, "Analytic First Derivatives
   of SIDER Interpolation", arXiv:2606.13998v2, https://arxiv.org/abs/2606.13998v2. Original paper
   copyright (c) 2026 Shingyu Leung, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.Slerp

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# SIDER Interpolation on Unit Spheres

In a real inner product space `E`, Spherical Interpolation of orDER `n` (SIDER-`n`) constructs an
intrinsic sphere-valued curve `Sider.sider n p : ℝ → Metric.sphere (0 : E) 1` interpolating
ordered data `p : Fin (n + 1) → Metric.sphere (0 : E) 1` at the uniform nodes `j / n` (`0 ≤ j ≤ n`)
by recursive spherical linear interpolation (`Metric.slerp`). The quadratic base case `Sider.sider2`
forms two extrapolated control points `Sider.sider2LeftCtrl` and `Sider.sider2RightCtrl` and blends
two inner SLERP arcs; for `n ≥ 3`, `Sider.sider n p t` blends lower-order curves on the left and
right `n`-point slices `Sider.siderLeftData p` and `Sider.siderRightData p` along the affine
reparameterizations `Sider.siderLeftParam n` and `Sider.siderRightParam n`.

Under the recursive non-antipodality predicate `Sider.IsSiderNonsingular` and the consecutive-pair
orientation condition `Sider.IsSiderTriplePositive`, `Sider.sider_node_eq` establishes exact
interpolation `Sider.sider n p ((j : ℝ) / n) = p j`. Constructive sufficiency criteria are provided
both by open-hemisphere positivity for SIDER2 (`Sider.sider2_nonsingular_of_inner_pos`) and by a
uniform chordal-cap radius bound (`Sider.siderCapFactor`, `Sider.norm_sider_sub_center_le`,
`Sider.isSiderNonsingular_of_norm_sub_le`, `Sider.isSiderTriplePositive_of_norm_sub_le`) covering
all extrapolations on `[-M, M]`.

## Main declarations

* `Sider.siderLeftData`, `Sider.siderRightData`, `Sider.siderLeftParam`, `Sider.siderRightParam`,
  `Sider.hasDerivAt_siderLeftParam`, `Sider.hasDerivAt_siderRightParam`: branch data slices and
  affine reparameterizations with node, midpoint, and derivative formulas.
* `Sider.sider2LeftCtrl`, `Sider.sider2RightCtrl`, `Sider.sider2LeftInner`,
  `Sider.sider2RightInner`, `Sider.sider2`, `Sider.sider2_zero`, `Sider.sider2_one`,
  `Sider.sider2_half`: quadratic SIDER2 curve and endpoint/midpoint interpolation.
* `Sider.sider`, `Sider.sider_zero_order`, `Sider.sider_one_order`, `Sider.sider_two_order`,
  `Sider.sider_succ_succ_succ`, `Sider.sider_eq_slerp`, `Sider.sider3_eq`, `Sider.sider4_eq`,
  `Sider.sider_zero`: recursive SIDER-`n` curve and order-3 / order-4 specializations.
* `Sider.IsSiderNonsingular`, `Sider.IsSiderTriplePositive`, `Sider.sider_node_eq`,
  `Sider.sider3_node_eq`, `Sider.sider4_node_eq`: recursive non-antipodality, triple inner-product
  positivity, and general node interpolation theorem.
* `Sider.sider2_nonsingular_of_inner_pos`, `Sider.siderCapFactor`, `Sider.norm_sider_sub_center_le`,
  `Sider.isSiderNonsingular_of_norm_sub_le`, `Sider.isSiderTriplePositive_of_norm_sub_le`,
  `Sider.sider_node_eq_of_norm_sub_le`: open-hemisphere and chordal-cap sufficiency criteria.
* `Sider.sider2_euclideanFinThree_noncoplanar`, `Sider.sider4_euclideanFinThree_cap_witness`:
  concrete non-degenerate witnesses on `EuclideanSpace ℝ (Fin 3)`.

## Source correspondence

* Shingyu Leung, *"Analytic First Derivatives of SIDER Interpolation"*, `arXiv:2606.13998`
  (`leu26_NoFormat.tex`):
  - Section 2.2 (`\label{eq:sider2}`, `\label{eq:sider-n}`, lines 269–379):
    `Sider.siderLeftData`, `Sider.siderRightData`, `Sider.siderLeftParam`,
    `Sider.siderRightParam`, `Sider.sider2LeftCtrl`, `Sider.sider2RightCtrl`,
    `Sider.sider2LeftInner`, `Sider.sider2RightInner`, `Sider.sider2`, `Sider.sider2_zero`,
    `Sider.sider2_one`, `Sider.sider2_half`, `Sider.sider`, `Sider.sider3_eq`, `Sider.sider4_eq`,
    `Sider.sider_node_eq`, `Sider.sider3_node_eq`, `Sider.sider4_node_eq`.
  - Section 7 (`\label{sec:implementation}`, lines 1505–1530):
    `Sider.IsSiderNonsingular`, `Sider.IsSiderTriplePositive`,
    `Sider.sider2_nonsingular_of_inner_pos`, `Sider.siderCapFactor`,
    `Sider.norm_sider_sub_center_le`, `Sider.isSiderNonsingular_of_norm_sub_le`,
    `Sider.isSiderTriplePositive_of_norm_sub_le`, `Sider.sider_node_eq_of_norm_sub_le`.
-/

@[expose] public section

open Metric Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2606_13998.Sider

/-! ### Data Slices and Affine Reparameterizations -/

section DataSlices

variable {E : Type*} [NormedAddCommGroup E]

/-- Left `(n + 1)`-point branch slice `(p₀, …, pₙ)` of an `(n + 2)`-point unit-sphere tuple. -/
def siderLeftData {n : ℕ} (p : Fin (n + 2) → sphere (0 : E) 1) :
    Fin (n + 1) → sphere (0 : E) 1 :=
  p ∘ Fin.castSucc

/-- Right `(n + 1)`-point branch slice `(p₁, …, pₙ₊₁)` of an `(n + 2)`-point unit-sphere tuple. -/
def siderRightData {n : ℕ} (p : Fin (n + 2) → sphere (0 : E) 1) :
    Fin (n + 1) → sphere (0 : E) 1 :=
  p ∘ Fin.succ

/-- Definitional unfolding of `Sider.siderLeftData`. -/
theorem siderLeftData_def {n : ℕ} (p : Fin (n + 2) → sphere (0 : E) 1) :
    siderLeftData p = p ∘ Fin.castSucc :=
  (rfl)

/-- Definitional unfolding of `Sider.siderRightData`. -/
theorem siderRightData_def {n : ℕ} (p : Fin (n + 2) → sphere (0 : E) 1) :
    siderRightData p = p ∘ Fin.succ :=
  (rfl)

/-- Pointwise evaluation of `Sider.siderLeftData`. -/
@[simp, grind =]
theorem siderLeftData_apply {n : ℕ} (p : Fin (n + 2) → sphere (0 : E) 1) (i : Fin (n + 1)) :
    siderLeftData p i = p i.castSucc :=
  (rfl)

/-- Pointwise evaluation of `Sider.siderRightData`. -/
@[simp, grind =]
theorem siderRightData_apply {n : ℕ} (p : Fin (n + 2) → sphere (0 : E) 1) (i : Fin (n + 1)) :
    siderRightData p i = p i.succ :=
  (rfl)

end DataSlices

section Reparameterizations

/-- Left branch affine reparameterization `gₙ(t) = (n / (n - 1)) * t`. -/
noncomputable def siderLeftParam (n : ℕ) (t : ℝ) : ℝ :=
  (n : ℝ) / ((n - 1 : ℕ) : ℝ) * t

/-- Right branch affine reparameterization `hₙ(t) = (n / (n - 1)) * t - 1 / (n - 1)`. -/
noncomputable def siderRightParam (n : ℕ) (t : ℝ) : ℝ :=
  (n : ℝ) / ((n - 1 : ℕ) : ℝ) * t - 1 / ((n - 1 : ℕ) : ℝ)

/-- Definitional unfolding of `Sider.siderLeftParam`. -/
theorem siderLeftParam_def (n : ℕ) (t : ℝ) :
    siderLeftParam n t = (n : ℝ) / ((n - 1 : ℕ) : ℝ) * t :=
  (rfl)

/-- Definitional unfolding of `Sider.siderRightParam`. -/
theorem siderRightParam_def (n : ℕ) (t : ℝ) :
    siderRightParam n t = (n : ℝ) / ((n - 1 : ℕ) : ℝ) * t - 1 / ((n - 1 : ℕ) : ℝ) :=
  (rfl)

/-- At `t = 0`, `siderLeftParam n 0 = 0`. -/
@[simp]
theorem siderLeftParam_zero (n : ℕ) :
    siderLeftParam n 0 = 0 := by
  simp only [siderLeftParam_def, mul_zero]

/-- At `t = 0`, `siderRightParam n 0 = -(((n - 1 : ℕ) : ℝ)⁻¹)`. -/
@[simp]
theorem siderRightParam_zero (n : ℕ) :
    siderRightParam n 0 = -(((n - 1 : ℕ) : ℝ)⁻¹) := by
  simp only [siderRightParam_def, mul_zero, zero_sub, one_div]

/-- At `t = 1`, `siderLeftParam n 1 = (n : ℝ) / ((n - 1 : ℕ) : ℝ)`. -/
theorem siderLeftParam_one (n : ℕ) :
    siderLeftParam n 1 = (n : ℝ) / ((n - 1 : ℕ) : ℝ) := by
  simp only [siderLeftParam_def, mul_one]

/-- At `t = 1`, `siderRightParam n 1 = 1` whenever `2 ≤ n`. -/
theorem siderRightParam_one {n : ℕ} (hn : 2 ≤ n) :
    siderRightParam n 1 = 1 := by
  have hne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [siderRightParam_def, mul_one, ← sub_div, ← hcast, div_self hne]

/-- At node `t = (j : ℝ) / n` (with `0 < n`), `siderLeftParam n ((j : ℝ) / n) = j / (n - 1)`. -/
theorem siderLeftParam_node {n : ℕ} (hn : 0 < n) (j : ℝ) :
    siderLeftParam n (j / n) = j / ((n - 1 : ℕ) : ℝ) := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [siderLeftParam_def]
  field_simp [hne]

/-- At node `t = (j : ℝ) / n` (with `0 < n`),
`siderRightParam n ((j : ℝ) / n) = (j - 1) / (n - 1)`. -/
theorem siderRightParam_node {n : ℕ} (hn : 0 < n) (j : ℝ) :
    siderRightParam n (j / n) = (j - 1) / ((n - 1 : ℕ) : ℝ) := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [siderRightParam_def]
  field_simp [hne]

/-- At middle point `t = (j + 1 / 2 : ℝ) / n` (with `0 < n`),
`siderLeftParam n ((j + 1 / 2 : ℝ) / n) = (j + 1 / 2) / (n - 1)`. -/
theorem siderLeftParam_middle {n : ℕ} (hn : 0 < n) (j : ℝ) :
    siderLeftParam n ((j + 1 / 2 : ℝ) / n) = (j + 1 / 2) / ((n - 1 : ℕ) : ℝ) :=
  siderLeftParam_node hn (j + 1 / 2)

/-- At middle point `t = (j + 1 / 2 : ℝ) / n` (with `0 < n`),
`siderRightParam n ((j + 1 / 2 : ℝ) / n) = (j - 1 / 2) / (n - 1)`. -/
theorem siderRightParam_middle {n : ℕ} (hn : 0 < n) (j : ℝ) :
    siderRightParam n ((j + 1 / 2 : ℝ) / n) = (j - 1 / 2) / ((n - 1 : ℕ) : ℝ) := by
  rw [siderRightParam_node hn, show (j + 1 / 2 : ℝ) - 1 = j - 1 / 2 by ring]

/-- Derivative of the left reparameterization `siderLeftParam n` at every `t : ℝ`. -/
theorem hasDerivAt_siderLeftParam (n : ℕ) (t : ℝ) :
    HasDerivAt (siderLeftParam n) ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) t := by
  rw [hasDerivAt_iff_tendsto]
  have hzero : ∀ x : ℝ,
      ‖x - t‖⁻¹ * ‖siderLeftParam n x - siderLeftParam n t -
        (x - t) • ((n : ℝ) / ((n - 1 : ℕ) : ℝ))‖ = 0 := fun x ↦ by
    have hdiff : siderLeftParam n x - siderLeftParam n t -
        (x - t) • ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) = 0 := by
      simp only [siderLeftParam_def, smul_eq_mul]
      ring
    rw [hdiff, norm_zero, mul_zero]
  simpa only [hzero] using tendsto_const_nhds

/-- Derivative of the right reparameterization `siderRightParam n` at every `t : ℝ`. -/
theorem hasDerivAt_siderRightParam (n : ℕ) (t : ℝ) :
    HasDerivAt (siderRightParam n) ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) t := by
  rw [hasDerivAt_iff_tendsto]
  have hzero : ∀ x : ℝ,
      ‖x - t‖⁻¹ * ‖siderRightParam n x - siderRightParam n t -
        (x - t) • ((n : ℝ) / ((n - 1 : ℕ) : ℝ))‖ = 0 := fun x ↦ by
    have hdiff : siderRightParam n x - siderRightParam n t -
        (x - t) • ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) = 0 := by
      simp only [siderRightParam_def, smul_eq_mul]
      ring
    rw [hdiff, norm_zero, mul_zero]
  simpa only [hzero] using tendsto_const_nhds

end Reparameterizations

/-! ### Quadratic Construction: SIDER2 -/

section Sider2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Left extrapolated SIDER2 control point `cₐ = slerp (p 2) (p 1) 2`. -/
noncomputable def sider2LeftCtrl (p : Fin 3 → sphere (0 : E) 1) : sphere (0 : E) 1 :=
  slerp (p 2) (p 1) 2

/-- Right extrapolated SIDER2 control point `c_b = slerp (p 0) (p 1) 2`. -/
noncomputable def sider2RightCtrl (p : Fin 3 → sphere (0 : E) 1) : sphere (0 : E) 1 :=
  slerp (p 0) (p 1) 2

/-- Left inner SIDER2 geodesic arc `A₂(t) = slerp (p 0) (sider2LeftCtrl p) t`. -/
noncomputable def sider2LeftInner (p : Fin 3 → sphere (0 : E) 1) (t : ℝ) : sphere (0 : E) 1 :=
  slerp (p 0) (sider2LeftCtrl p) t

/-- Right inner SIDER2 geodesic arc `B₂(t) = slerp (sider2RightCtrl p) (p 2) t`. -/
noncomputable def sider2RightInner (p : Fin 3 → sphere (0 : E) 1) (t : ℝ) : sphere (0 : E) 1 :=
  slerp (sider2RightCtrl p) (p 2) t

/-- Quadratic SIDER2 curve `sider2 p t = slerp (sider2LeftInner p t) (sider2RightInner p t) t`. -/
noncomputable def sider2 (p : Fin 3 → sphere (0 : E) 1) (t : ℝ) : sphere (0 : E) 1 :=
  slerp (sider2LeftInner p t) (sider2RightInner p t) t

/-- Definitional unfolding of `Sider.sider2LeftCtrl`. -/
theorem sider2LeftCtrl_def (p : Fin 3 → sphere (0 : E) 1) :
    sider2LeftCtrl p = slerp (p 2) (p 1) 2 :=
  (rfl)

/-- Definitional unfolding of `Sider.sider2RightCtrl`. -/
theorem sider2RightCtrl_def (p : Fin 3 → sphere (0 : E) 1) :
    sider2RightCtrl p = slerp (p 0) (p 1) 2 :=
  (rfl)

/-- Definitional unfolding of `Sider.sider2LeftInner`. -/
theorem sider2LeftInner_def (p : Fin 3 → sphere (0 : E) 1) (t : ℝ) :
    sider2LeftInner p t = slerp (p 0) (sider2LeftCtrl p) t :=
  (rfl)

/-- Definitional unfolding of `Sider.sider2RightInner`. -/
theorem sider2RightInner_def (p : Fin 3 → sphere (0 : E) 1) (t : ℝ) :
    sider2RightInner p t = slerp (sider2RightCtrl p) (p 2) t :=
  (rfl)

/-- Definitional unfolding of `Sider.sider2`. -/
theorem sider2_def (p : Fin 3 → sphere (0 : E) 1) (t : ℝ) :
    sider2 p t = slerp (sider2LeftInner p t) (sider2RightInner p t) t :=
  (rfl)

/-- Ambient vector formula for `sider2LeftCtrl p` when `p 2 ≠ -p 1`. -/
theorem coe_sider2LeftCtrl {p : Fin 3 → sphere (0 : E) 1} (hp : p 2 ≠ -p 1) :
    (sider2LeftCtrl p : E) = (2 * ⟪(p 2 : E), (p 1 : E)⟫) • (p 1 : E) - (p 2 : E) :=
  coe_slerp_two hp

/-- Ambient vector formula for `sider2RightCtrl p` when `p 0 ≠ -p 1`. -/
theorem coe_sider2RightCtrl {p : Fin 3 → sphere (0 : E) 1} (hp : p 0 ≠ -p 1) :
    (sider2RightCtrl p : E) = (2 * ⟪(p 0 : E), (p 1 : E)⟫) • (p 1 : E) - (p 0 : E) :=
  coe_slerp_two hp

/-- At `t = 0`, `sider2LeftInner p 0 = p 0`. -/
@[simp, grind =]
theorem sider2LeftInner_zero (p : Fin 3 → sphere (0 : E) 1) :
    sider2LeftInner p 0 = p 0 :=
  slerp_zero _ _

/-- At `t = 0`, `sider2RightInner p 0 = sider2RightCtrl p`. -/
@[simp, grind =]
theorem sider2RightInner_zero (p : Fin 3 → sphere (0 : E) 1) :
    sider2RightInner p 0 = sider2RightCtrl p :=
  slerp_zero _ _

/-- At `t = 1`, `sider2LeftInner p 1 = sider2LeftCtrl p` whenever `p 0 ≠ -sider2LeftCtrl p`. -/
@[simp]
theorem sider2LeftInner_one {p : Fin 3 → sphere (0 : E) 1} (hp : p 0 ≠ -sider2LeftCtrl p) :
    sider2LeftInner p 1 = sider2LeftCtrl p :=
  slerp_one hp

/-- At `t = 1`, `sider2RightInner p 1 = p 2` whenever `sider2RightCtrl p ≠ -p 2`. -/
@[simp]
theorem sider2RightInner_one {p : Fin 3 → sphere (0 : E) 1} (hp : sider2RightCtrl p ≠ -p 2) :
    sider2RightInner p 1 = p 2 :=
  slerp_one hp

/-- Unconditional left endpoint interpolation `sider2 p 0 = p 0`. -/
@[simp, grind =]
theorem sider2_zero (p : Fin 3 → sphere (0 : E) 1) :
    sider2 p 0 = p 0 := by
  rw [sider2_def, slerp_zero, sider2LeftInner_zero]

/-- Right endpoint interpolation `sider2 p 1 = p 2` under non-antipodality of the right inner and
outer SLERPs. -/
theorem sider2_one {p : Fin 3 → sphere (0 : E) 1} (hB : sider2RightCtrl p ≠ -p 2)
    (houter : sider2LeftInner p 1 ≠ -sider2RightInner p 1) :
    sider2 p 1 = p 2 := by
  rw [sider2_def, slerp_one houter, sider2RightInner_one hB]

/-- Midpoint interpolation `sider2 p (1 / 2) = p 1` under non-antipodality of the control and inner
arcs together with positive consecutive inner-product sum `0 < ⟪p 0, p 1⟫ + ⟪p 1, p 2⟫`. -/
theorem sider2_half {p : Fin 3 → sphere (0 : E) 1} (hca : p 2 ≠ -p 1) (hcb : p 0 ≠ -p 1)
    (hA : p 0 ≠ -sider2LeftCtrl p) (hB : sider2RightCtrl p ≠ -p 2)
    (hpos : 0 < ⟪(p 0 : E), (p 1 : E)⟫ + ⟪(p 1 : E), (p 2 : E)⟫) :
    sider2 p (1 / 2) = p 1 := by
  have hsum_ca : (p 0 : E) + (sider2LeftCtrl p : E) =
      ((p 0 : E) - (p 2 : E)) + (2 * ⟪(p 1 : E), (p 2 : E)⟫) • (p 1 : E) := by
    rw [coe_sider2LeftCtrl hca, real_inner_comm (p 2 : E) (p 1 : E)]
    module
  have hsum_cb : (sider2RightCtrl p : E) + (p 2 : E) =
      ((p 2 : E) - (p 0 : E)) + (2 * ⟪(p 0 : E), (p 1 : E)⟫) • (p 1 : E) := by
    rw [coe_sider2RightCtrl hcb]
    module
  have hnorm_sq : ‖(p 0 : E) + (sider2LeftCtrl p : E)‖ ^ 2 =
      ‖(sider2RightCtrl p : E) + (p 2 : E)‖ ^ 2 := by
    rw [norm_add_sq_real, norm_add_sq_real, norm_eq_of_mem_sphere (p 0),
      norm_eq_of_mem_sphere (sider2LeftCtrl p), norm_eq_of_mem_sphere (sider2RightCtrl p),
      norm_eq_of_mem_sphere (p 2), coe_sider2LeftCtrl hca, coe_sider2RightCtrl hcb,
      inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_comm (p 2 : E) (p 1 : E)]
    ring
  have hnorm_eq : ‖(p 0 : E) + (sider2LeftCtrl p : E)‖ =
      ‖(sider2RightCtrl p : E) + (p 2 : E)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hnorm_sq
  have hnorm_pos : 0 < ‖(p 0 : E) + (sider2LeftCtrl p : E)‖ := by
    refine (norm_pos_iff).2 fun hzero ↦ hA (Subtype.ext ?_)
    rw [coe_neg_sphere]
    exact eq_neg_of_add_eq_zero_left hzero
  set d : ℝ := ‖(p 0 : E) + (sider2LeftCtrl p : E)‖
  have hA_coe : (sider2LeftInner p (1 / 2) : E) =
      d⁻¹ • ((p 0 : E) + (sider2LeftCtrl p : E)) := by
    rw [sider2LeftInner_def, coe_slerp_half_eq_inv_norm_smul hA]
  have hB_coe : (sider2RightInner p (1 / 2) : E) =
      d⁻¹ • ((sider2RightCtrl p : E) + (p 2 : E)) := by
    rw [sider2RightInner_def, coe_slerp_half_eq_inv_norm_smul hB, ← hnorm_eq]
  set s : ℝ := d⁻¹ * (2 * (⟪(p 0 : E), (p 1 : E)⟫ + ⟪(p 1 : E), (p 2 : E)⟫))
  have hs_pos : 0 < s := mul_pos (inv_pos.2 hnorm_pos) (by linarith)
  have hAB_sum : (sider2LeftInner p (1 / 2) : E) + (sider2RightInner p (1 / 2) : E) =
      s • (p 1 : E) := by
    rw [hA_coe, hB_coe, ← smul_add, hsum_ca, hsum_cb]
    dsimp only [s]
    module
  have hAB_ne_zero :
      (sider2LeftInner p (1 / 2) : E) + (sider2RightInner p (1 / 2) : E) ≠ 0 := by
    rw [hAB_sum]
    exact smul_ne_zero hs_pos.ne' (ne_zero_of_mem_unit_sphere (p 1))
  have houter : sider2LeftInner p (1 / 2) ≠ -sider2RightInner p (1 / 2) := by
    intro heq
    apply hAB_ne_zero
    rw [heq, coe_neg_sphere, neg_add_cancel]
  apply Subtype.ext
  rw [sider2_def, coe_slerp_half_eq_inv_norm_smul houter, hAB_sum, norm_smul,
    Real.norm_of_nonneg hs_pos.le, norm_eq_of_mem_sphere (p 1), mul_one, smul_smul,
    inv_mul_cancel₀ hs_pos.ne', one_smul]

end Sider2

/-! ### Recursive SIDER-$n$ Curve and Specializations -/

section RecursiveSider

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Recursive SIDER-`n` spherical interpolation curve on `sphere (0 : E) 1`: returns `p 0` for
`n = 0`, `slerp (p 0) (p 1) t` for `n = 1`, `sider2 p t` for `n = 2`, and recursively blends the
left and right `(n + 2)`-point SIDER curves along `siderLeftParam (n + 3)` and
`siderRightParam (n + 3)` for `n + 3`. -/
noncomputable def sider :
    (n : ℕ) → (Fin (n + 1) → sphere (0 : E) 1) → ℝ → sphere (0 : E) 1
  | 0, p, _ => p 0
  | 1, p, t => slerp (p 0) (p 1) t
  | 2, p, t => sider2 p t
  | n + 3, p, t =>
      slerp
        (sider (n + 2) (siderLeftData p) (siderLeftParam (n + 3) t))
        (sider (n + 2) (siderRightData p) (siderRightParam (n + 3) t))
        t

/-- Base case `n = 0`: `sider 0 p t = p 0`. -/
@[simp, grind =]
theorem sider_zero_order (p : Fin 1 → sphere (0 : E) 1) (t : ℝ) :
    sider 0 p t = p 0 :=
  (rfl)

/-- Base case `n = 1`: `sider 1 p t = slerp (p 0) (p 1) t`. -/
theorem sider_one_order (p : Fin 2 → sphere (0 : E) 1) (t : ℝ) :
    sider 1 p t = slerp (p 0) (p 1) t :=
  (rfl)

/-- Base case `n = 2`: `sider 2 p t = sider2 p t`. -/
theorem sider_two_order (p : Fin 3 → sphere (0 : E) 1) (t : ℝ) :
    sider 2 p t = sider2 p t :=
  (rfl)

/-- Inductive step `n + 3`: `sider (n + 3) p t` as the outer SLERP of the left and right
`(n + 2)`-order branches. -/
theorem sider_succ_succ_succ (n : ℕ) (p : Fin (n + 4) → sphere (0 : E) 1) (t : ℝ) :
    sider (n + 3) p t =
      slerp
        (sider (n + 2) (siderLeftData p) (siderLeftParam (n + 3) t))
        (sider (n + 2) (siderRightData p) (siderRightParam (n + 3) t))
        t :=
  (rfl)

/-- General recursive unfolding of `sider n p t` for any `3 ≤ n`. -/
theorem sider_eq_slerp {n : ℕ} (hn : 3 ≤ n) (p : Fin (n + 1) → sphere (0 : E) 1) (t : ℝ) :
    sider n p t =
      slerp
        (sider (n - 1) (p ∘ Fin.castSucc ∘ Fin.cast (by omega)) (siderLeftParam n t))
        (sider (n - 1) (p ∘ Fin.succ ∘ Fin.cast (by omega)) (siderRightParam n t))
        t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- Explicit SIDER3 formula in terms of left and right SIDER2 branches at `3 * t / 2` and
`(3 * t - 1) / 2`. -/
theorem sider3_eq (p : Fin 4 → sphere (0 : E) 1) (t : ℝ) :
    sider 3 p t =
      slerp
        (sider2 (siderLeftData p) (3 * t / 2))
        (sider2 (siderRightData p) ((3 * t - 1) / 2))
        t := by
  rw [sider_succ_succ_succ, sider_two_order, sider_two_order, siderLeftParam_def,
    siderRightParam_def]
  congr 2 <;> norm_num <;> ring

/-- Explicit SIDER4 formula in terms of left and right SIDER3 branches at `4 * t / 3` and
`(4 * t - 1) / 3`. -/
theorem sider4_eq (p : Fin 5 → sphere (0 : E) 1) (t : ℝ) :
    sider 4 p t =
      slerp
        (sider 3 (siderLeftData p) (4 * t / 3))
        (sider 3 (siderRightData p) ((4 * t - 1) / 3))
        t := by
  rw [sider_succ_succ_succ, siderLeftParam_def, siderRightParam_def]
  congr 2 <;> norm_num <;> ring

/-- Unconditional evaluation of `sider n p` at `t = 0`: `sider n p 0 = p 0` for all `n : ℕ`. -/
@[simp, grind =]
theorem sider_zero :
    ∀ {n : ℕ} (p : Fin (n + 1) → sphere (0 : E) 1), sider n p 0 = p 0
  | 0, _ => rfl
  | 1, p => slerp_zero (p 0) (p 1)
  | 2, p => sider2_zero p
  | n + 3, p => by
      rw [sider_succ_succ_succ, slerp_zero, siderLeftParam_zero, sider_zero (siderLeftData p),
        siderLeftData_apply]
      rfl

end RecursiveSider

/-! ### Nonsingularity, Triple Positivity, and Node Interpolation -/

section Interpolation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Recursive non-antipodality condition ensuring every SLERP node in the evaluation tree of
`sider n p t` connects non-antipodal unit vectors. -/
def IsSiderNonsingular :
    (n : ℕ) → (Fin (n + 1) → sphere (0 : E) 1) → ℝ → Prop
  | 0, _, _ => True
  | 1, p, _ => p 0 ≠ -p 1
  | 2, p, t =>
      p 2 ≠ -p 1 ∧ p 0 ≠ -p 1 ∧ p 0 ≠ -sider2LeftCtrl p ∧
        sider2RightCtrl p ≠ -p 2 ∧ sider2LeftInner p t ≠ -sider2RightInner p t
  | n + 3, p, t =>
      IsSiderNonsingular (n + 2) (siderLeftData p) (siderLeftParam (n + 3) t) ∧
        IsSiderNonsingular (n + 2) (siderRightData p) (siderRightParam (n + 3) t) ∧
        sider (n + 2) (siderLeftData p) (siderLeftParam (n + 3) t) ≠
          -sider (n + 2) (siderRightData p) (siderRightParam (n + 3) t)

/-- Order-`0` nonsingularity holds unconditionally. -/
@[simp]
theorem isSiderNonsingular_zero (p : Fin 1 → sphere (0 : E) 1) (t : ℝ) :
    IsSiderNonsingular 0 p t :=
  trivial

/-- Characterization of order-`1` nonsingularity as `p 0 ≠ -p 1`. -/
@[simp]
theorem isSiderNonsingular_one (p : Fin 2 → sphere (0 : E) 1) (t : ℝ) :
    IsSiderNonsingular 1 p t ↔ p 0 ≠ -p 1 :=
  Iff.rfl

/-- Characterization of order-`2` nonsingularity. -/
theorem isSiderNonsingular_two (p : Fin 3 → sphere (0 : E) 1) (t : ℝ) :
    IsSiderNonsingular 2 p t ↔
      p 2 ≠ -p 1 ∧ p 0 ≠ -p 1 ∧ p 0 ≠ -sider2LeftCtrl p ∧
        sider2RightCtrl p ≠ -p 2 ∧ sider2LeftInner p t ≠ -sider2RightInner p t :=
  Iff.rfl

/-- Left control-point non-antipodality `p 2 ≠ -p 1` from `IsSiderNonsingular 2 p t`. -/
theorem IsSiderNonsingular.ctrlLeft {p : Fin 3 → sphere (0 : E) 1} {t : ℝ}
    (h : IsSiderNonsingular 2 p t) : p 2 ≠ -p 1 :=
  h.1

/-- Right control-point non-antipodality `p 0 ≠ -p 1` from `IsSiderNonsingular 2 p t`. -/
theorem IsSiderNonsingular.ctrlRight {p : Fin 3 → sphere (0 : E) 1} {t : ℝ}
    (h : IsSiderNonsingular 2 p t) : p 0 ≠ -p 1 :=
  h.2.1

/-- Left inner-arc non-antipodality `p 0 ≠ -sider2LeftCtrl p` from `IsSiderNonsingular 2 p t`. -/
theorem IsSiderNonsingular.innerLeft {p : Fin 3 → sphere (0 : E) 1} {t : ℝ}
    (h : IsSiderNonsingular 2 p t) : p 0 ≠ -sider2LeftCtrl p :=
  h.2.2.1

/-- Right inner-arc non-antipodality `sider2RightCtrl p ≠ -p 2` from `IsSiderNonsingular 2 p t`. -/
theorem IsSiderNonsingular.innerRight {p : Fin 3 → sphere (0 : E) 1} {t : ℝ}
    (h : IsSiderNonsingular 2 p t) : sider2RightCtrl p ≠ -p 2 :=
  h.2.2.2.1

/-- Outer SIDER2 non-antipodality `sider2LeftInner p t ≠ -sider2RightInner p t` from
`IsSiderNonsingular 2 p t`. -/
theorem IsSiderNonsingular.outer2 {p : Fin 3 → sphere (0 : E) 1} {t : ℝ}
    (h : IsSiderNonsingular 2 p t) : sider2LeftInner p t ≠ -sider2RightInner p t :=
  h.2.2.2.2

/-- Characterization of recursive nonsingularity at order `n + 3`. -/
theorem isSiderNonsingular_succ (n : ℕ) (p : Fin (n + 4) → sphere (0 : E) 1) (t : ℝ) :
    IsSiderNonsingular (n + 3) p t ↔
      IsSiderNonsingular (n + 2) (siderLeftData p) (siderLeftParam (n + 3) t) ∧
        IsSiderNonsingular (n + 2) (siderRightData p) (siderRightParam (n + 3) t) ∧
        sider (n + 2) (siderLeftData p) (siderLeftParam (n + 3) t) ≠
          -sider (n + 2) (siderRightData p) (siderRightParam (n + 3) t) :=
  Iff.rfl

/-- Left branch nonsingularity extracted from `IsSiderNonsingular (n + 3) p t`. -/
theorem IsSiderNonsingular.left {n : ℕ} {p : Fin (n + 4) → sphere (0 : E) 1} {t : ℝ}
    (h : IsSiderNonsingular (n + 3) p t) :
    IsSiderNonsingular (n + 2) (siderLeftData p) (siderLeftParam (n + 3) t) :=
  h.1

/-- Right branch nonsingularity extracted from `IsSiderNonsingular (n + 3) p t`. -/
theorem IsSiderNonsingular.right {n : ℕ} {p : Fin (n + 4) → sphere (0 : E) 1} {t : ℝ}
    (h : IsSiderNonsingular (n + 3) p t) :
    IsSiderNonsingular (n + 2) (siderRightData p) (siderRightParam (n + 3) t) :=
  h.2.1

/-- Outer SLERP non-antipodality extracted from `IsSiderNonsingular (n + 3) p t`. -/
theorem IsSiderNonsingular.outer {n : ℕ} {p : Fin (n + 4) → sphere (0 : E) 1} {t : ℝ}
    (h : IsSiderNonsingular (n + 3) p t) :
    sider (n + 2) (siderLeftData p) (siderLeftParam (n + 3) t) ≠
      -sider (n + 2) (siderRightData p) (siderRightParam (n + 3) t) :=
  h.2.2

/-- General `3 ≤ n` characterization of `IsSiderNonsingular n p t`. -/
theorem isSiderNonsingular_of_three_le {n : ℕ} (hn : 3 ≤ n)
    (p : Fin (n + 1) → sphere (0 : E) 1) (t : ℝ) :
    IsSiderNonsingular n p t ↔
      IsSiderNonsingular (n - 1) (p ∘ Fin.castSucc ∘ Fin.cast (by omega))
          (siderLeftParam n t) ∧
        IsSiderNonsingular (n - 1) (p ∘ Fin.succ ∘ Fin.cast (by omega))
          (siderRightParam n t) ∧
        sider (n - 1) (p ∘ Fin.castSucc ∘ Fin.cast (by omega)) (siderLeftParam n t) ≠
          -sider (n - 1) (p ∘ Fin.succ ∘ Fin.cast (by omega)) (siderRightParam n t) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- Consecutive triple inner-product positivity `0 < ⟪p i, p (i + 1)⟫ + ⟪p (i + 1), p (i + 2)⟫`
for every consecutive triple in `p`, ensuring every SIDER2 midpoint picks `p (i + 1)` rather than
its antipode. -/
def IsSiderTriplePositive {n : ℕ} (p : Fin (n + 1) → sphere (0 : E) 1) : Prop :=
  ∀ i : ℕ, (hi : i + 2 ≤ n) →
    0 < ⟪(p ⟨i, by omega⟩ : E), (p ⟨i + 1, by omega⟩ : E)⟫ +
      ⟪(p ⟨i + 1, by omega⟩ : E), (p ⟨i + 2, by omega⟩ : E)⟫

/-- Definitional unfolding of `Sider.IsSiderTriplePositive`. -/
theorem isSiderTriplePositive_def {n : ℕ} (p : Fin (n + 1) → sphere (0 : E) 1) :
    IsSiderTriplePositive p =
      (∀ i : ℕ, (hi : i + 2 ≤ n) →
        0 < ⟪(p ⟨i, by omega⟩ : E), (p ⟨i + 1, by omega⟩ : E)⟫ +
          ⟪(p ⟨i + 1, by omega⟩ : E), (p ⟨i + 2, by omega⟩ : E)⟫) :=
  (rfl)

/-- Equivalence characterization of `Sider.IsSiderTriplePositive`. -/
theorem isSiderTriplePositive_iff {n : ℕ} (p : Fin (n + 1) → sphere (0 : E) 1) :
    IsSiderTriplePositive p ↔
      ∀ i : ℕ, (hi : i + 2 ≤ n) →
        0 < ⟪(p ⟨i, by omega⟩ : E), (p ⟨i + 1, by omega⟩ : E)⟫ +
          ⟪(p ⟨i + 1, by omega⟩ : E), (p ⟨i + 2, by omega⟩ : E)⟫ :=
  Iff.rfl

/-- Left branch slice inherits `IsSiderTriplePositive`. -/
theorem IsSiderTriplePositive.left {n : ℕ} {p : Fin (n + 2) → sphere (0 : E) 1}
    (hp : IsSiderTriplePositive p) : IsSiderTriplePositive (siderLeftData p) :=
  fun i hi ↦ hp i (by omega)

/-- Right branch slice inherits `IsSiderTriplePositive`. -/
theorem IsSiderTriplePositive.right {n : ℕ} {p : Fin (n + 2) → sphere (0 : E) 1}
    (hp : IsSiderTriplePositive p) : IsSiderTriplePositive (siderRightData p) :=
  fun i hi ↦ hp (i + 1) (by omega)

/-- At order `2`, `IsSiderTriplePositive p` yields `0 < ⟪p 0, p 1⟫ + ⟪p 1, p 2⟫`. -/
theorem IsSiderTriplePositive.two {p : Fin 3 → sphere (0 : E) 1}
    (hp : IsSiderTriplePositive p) :
    0 < ⟪(p 0 : E), (p 1 : E)⟫ + ⟪(p 1 : E), (p 2 : E)⟫ :=
  hp 0 le_rfl

private lemma sider_add_two_node_eq :
    ∀ (m : ℕ) (p : Fin (m + 3) → sphere (0 : E) 1),
      IsSiderTriplePositive p →
      (∀ k : Fin (m + 3), IsSiderNonsingular (m + 2) p ((k : ℝ) / (m + 2 : ℕ))) →
      ∀ j : Fin (m + 3), sider (m + 2) p ((j : ℝ) / (m + 2 : ℕ)) = p j
  | 0, p, htp, hns, j => by
      fin_cases j <;> dsimp only
      · rw [Nat.cast_zero, zero_div, sider_zero]
        rfl
      · have h1 := (isSiderNonsingular_two p (1 / 2)).1 (by simpa using hns 1)
        have ht1 : (((⟨1, by decide⟩ : Fin 3) : ℕ) : ℝ) / ((0 + 2 : ℕ) : ℝ) = 1 / 2 := by
          norm_num
        rw [ht1]
        exact sider2_half h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 htp.two
      · have h2 := (isSiderNonsingular_two p 1).1 (by simpa using hns 2)
        have ht2 : (((⟨2, by decide⟩ : Fin 3) : ℕ) : ℝ) / ((0 + 2 : ℕ) : ℝ) = 1 := by
          norm_num
        rw [ht2]
        exact sider2_one h2.2.2.2.1 h2.2.2.2.2
  | m + 1, p, htp, hns, j => by
      have hm3 : (m + 3 - 1 : ℕ) = m + 2 := by omega
      have hL : ∀ k : Fin (m + 3),
          IsSiderNonsingular (m + 2) (siderLeftData p) ((k : ℝ) / (m + 2 : ℕ)) := fun k ↦ by
        have hk := (hns k.castSucc).left
        rw [Fin.val_castSucc, siderLeftParam_node (by positivity), hm3] at hk
        exact hk
      have hR : ∀ k : Fin (m + 3),
          IsSiderNonsingular (m + 2) (siderRightData p) ((k : ℝ) / (m + 2 : ℕ)) := fun k ↦ by
        have hk := (hns k.succ).right
        rw [Fin.val_succ, Nat.cast_add, Nat.cast_one, siderRightParam_node (by positivity),
          add_sub_cancel_right, hm3] at hk
        exact hk
      have ihL := sider_add_two_node_eq m (siderLeftData p) htp.left hL
      have ihR := sider_add_two_node_eq m (siderRightData p) htp.right hR
      rcases Nat.eq_zero_or_pos j.val with hj0 | hj_pos
      · have hj : j = 0 := Fin.ext hj0
        subst hj
        rw [Fin.val_zero, Nat.cast_zero, zero_div]
        exact sider_zero p
      · rcases eq_or_lt_of_le (Nat.le_of_lt_succ j.isLt) with hj_last | hj_int
        · have hj1 : ((j : ℝ) / ((m + 3 : ℕ) : ℝ)) = 1 := by
            rw [hj_last, div_self (Nat.cast_ne_zero.2 (by omega))]
          have houter := (hns j).outer
          change sider (m + 3) p ((j : ℝ) / ((m + 3 : ℕ) : ℝ)) = p j
          rw [hj1] at houter ⊢
          rw [sider_succ_succ_succ, slerp_one houter, siderRightParam_one (by omega)]
          have hlast := ihR ⟨m + 2, by omega⟩
          have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
          rw [show (((⟨m + 2, by omega⟩ : Fin (m + 3)) : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) = 1 from
            div_self hm2_ne] at hlast
          rw [hlast, siderRightData_apply]
          exact congrArg p (Fin.ext (by simp [hj_last]))
        · have hj_le : j.val ≤ m + 2 := Nat.lt_succ_iff.1 hj_int
          let jL : Fin (m + 3) := ⟨j.val, by omega⟩
          let jR : Fin (m + 3) := ⟨j.val - 1, by omega⟩
          have hL_eq : sider (m + 2) (siderLeftData p)
              (siderLeftParam (m + 3) ((j : ℝ) / (m + 3 : ℕ))) = p j := by
            rw [siderLeftParam_node (by omega), hm3]
            exact (ihL jL).trans (congrArg p (Fin.ext rfl))
          have hR_eq : sider (m + 2) (siderRightData p)
              (siderRightParam (m + 3) ((j : ℝ) / (m + 3 : ℕ))) = p j := by
            rw [siderRightParam_node (by omega), hm3,
              show ((j : ℝ) - 1) = ((jR : ℕ) : ℝ) by
                simp only [jR, Nat.cast_sub hj_pos, Nat.cast_one]]
            exact (ihR jR).trans (congrArg p (Fin.ext (by simp [jR]; omega)))
          change sider (m + 3) p ((j : ℝ) / ((m + 3 : ℕ) : ℝ)) = p j
          rw [sider_succ_succ_succ, hL_eq, hR_eq, slerp_self]

/-- Interpolation theorem for SIDER-`n` (`2 ≤ n`): under `IsSiderTriplePositive p` and nodewise
nonsingularity `∀ k, IsSiderNonsingular n p ((k : ℝ) / n)`, the curve interpolates `p j` at
`t = (j : ℝ) / n` for every `j : Fin (n + 1)`. -/
theorem sider_node_eq {n : ℕ} (hn : 2 ≤ n) (p : Fin (n + 1) → sphere (0 : E) 1)
    (htp : IsSiderTriplePositive p)
    (hns : ∀ k : Fin (n + 1), IsSiderNonsingular n p ((k : ℝ) / n))
    (j : Fin (n + 1)) :
    sider n p ((j : ℝ) / n) = p j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact sider_add_two_node_eq m p htp hns j

/-- Explicit node interpolation for SIDER3 at `0`, `1 / 3`, `2 / 3`, and `1`. -/
theorem sider3_node_eq (p : Fin 4 → sphere (0 : E) 1) (htp : IsSiderTriplePositive p)
    (hns : ∀ k : Fin 4, IsSiderNonsingular 3 p ((k : ℝ) / 3)) :
    sider 3 p 0 = p 0 ∧ sider 3 p (1 / 3) = p 1 ∧
      sider 3 p (2 / 3) = p 2 ∧ sider 3 p 1 = p 3 := by
  have h := fun j : Fin 4 ↦ sider_node_eq (by omega : 2 ≤ 3) p htp (by simpa using hns) j
  refine ⟨sider_zero p, ?_, ?_, ?_⟩
  · simpa using h 1
  · simpa using h 2
  · simpa using h 3

/-- Explicit node interpolation for SIDER4 at `0`, `1 / 4`, `1 / 2`, `3 / 4`, and `1`. -/
theorem sider4_node_eq (p : Fin 5 → sphere (0 : E) 1) (htp : IsSiderTriplePositive p)
    (hns : ∀ k : Fin 5, IsSiderNonsingular 4 p ((k : ℝ) / 4)) :
    sider 4 p 0 = p 0 ∧ sider 4 p (1 / 4) = p 1 ∧ sider 4 p (1 / 2) = p 2 ∧
      sider 4 p (3 / 4) = p 3 ∧ sider 4 p 1 = p 4 := by
  have h := fun j : Fin 5 ↦ sider_node_eq (by omega : 2 ≤ 4) p htp (by simpa using hns) j
  refine ⟨sider_zero p, ?_, ?_, ?_, ?_⟩
  · simpa using h 1
  · simpa [show (2 : ℝ) / 4 = 1 / 2 by norm_num] using h 2
  · simpa using h 3
  · simpa using h 4

end Interpolation

/-! ### Constructive Hemisphere and Chordal-Cap Sufficiency -/

section Sufficiency

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Open-hemisphere sufficiency for SIDER2: if `0 < ⟪p 0, p 1⟫` and `0 < ⟪p 1, p 2⟫`, then all
three data points and both extrapolated control points lie in the open hemisphere around `p 1`, so
`IsSiderTriplePositive p` and `IsSiderNonsingular 2 p t` hold for every `t ∈ [0, 1]`. -/
theorem sider2_nonsingular_of_inner_pos {p : Fin 3 → sphere (0 : E) 1}
    (h01 : 0 < ⟪(p 0 : E), (p 1 : E)⟫) (h12 : 0 < ⟪(p 1 : E), (p 2 : E)⟫) :
    IsSiderTriplePositive p ∧ ∀ t ∈ Icc (0 : ℝ) 1, IsSiderNonsingular 2 p t := by
  have h11 : 0 < ⟪(p 1 : E), (p 1 : E)⟫ := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (p 1), one_pow]
    exact zero_lt_one
  have hp12 : 0 < ⟪(p 2 : E), (p 1 : E)⟫ := by rwa [real_inner_comm]
  have hca_ne : p 2 ≠ -p 1 := ne_neg_of_inner_pos hp12 h11
  have hcb_ne : p 0 ≠ -p 1 := ne_neg_of_inner_pos h01 h11
  have hca_hem : 0 < ⟪(sider2LeftCtrl p : E), (p 1 : E)⟫ := by
    rw [coe_sider2LeftCtrl hca_ne, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (p 1), one_pow, mul_one]
    linarith
  have hcb_hem : 0 < ⟪(sider2RightCtrl p : E), (p 1 : E)⟫ := by
    rw [coe_sider2RightCtrl hcb_ne, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (p 1), one_pow, mul_one]
    linarith
  have hA_ne : p 0 ≠ -sider2LeftCtrl p := ne_neg_of_inner_pos h01 hca_hem
  have hB_ne : sider2RightCtrl p ≠ -p 2 := ne_neg_of_inner_pos hcb_hem hp12
  refine ⟨fun i hi ↦ ?_, fun t ht ↦ ⟨hca_ne, hcb_ne, hA_ne, hB_ne, ?_⟩⟩
  · have hi0 : i = 0 := by omega
    subst hi0
    change 0 < ⟪(p 0 : E), (p 1 : E)⟫ + ⟪(p 1 : E), (p 2 : E)⟫
    exact add_pos h01 h12
  · exact ne_neg_of_inner_pos
      (inner_slerp_pos_of_mem_openHemisphere h01 hca_hem ht)
      (inner_slerp_pos_of_mem_openHemisphere hcb_hem hp12 ht)

/-- Explicit amplification factor bounding the chordal deviation of `sider n p t` from a unit
sphere center `q` across all `t ∈ [-M, M]` (`1 ≤ M`). -/
def siderCapFactor : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, M => 4 * M + 1
  | 2, M => 80 * M ^ 2 + 40 * M + 1
  | n + 3, M => (4 * M + 1) * siderCapFactor (n + 2) (2 * M)

/-- Order-`0` chordal cap factor `siderCapFactor 0 M = 1`. -/
@[simp]
theorem siderCapFactor_zero (M : ℝ) : siderCapFactor 0 M = 1 :=
  (rfl)

/-- Order-`1` chordal cap factor `siderCapFactor 1 M = 4 * M + 1`. -/
theorem siderCapFactor_one (M : ℝ) : siderCapFactor 1 M = 4 * M + 1 :=
  (rfl)

/-- Order-`2` chordal cap factor `siderCapFactor 2 M = 80 * M ^ 2 + 40 * M + 1`. -/
theorem siderCapFactor_two (M : ℝ) : siderCapFactor 2 M = 80 * M ^ 2 + 40 * M + 1 :=
  (rfl)

/-- Recursive formula for `siderCapFactor (n + 3) M`. -/
theorem siderCapFactor_succ_succ_succ (n : ℕ) (M : ℝ) :
    siderCapFactor (n + 3) M = (4 * M + 1) * siderCapFactor (n + 2) (2 * M) :=
  (rfl)

/-- For every `n : ℕ` and `1 ≤ M`, `1 ≤ siderCapFactor n M`. -/
theorem one_le_siderCapFactor :
    ∀ (n : ℕ) {M : ℝ}, 1 ≤ M → 1 ≤ siderCapFactor n M
  | 0, _, _ => le_rfl
  | 1, M, hM => by rw [siderCapFactor_one]; linarith
  | 2, M, hM => by
      rw [siderCapFactor_two]
      nlinarith
  | n + 3, M, hM => by
      rw [siderCapFactor_succ_succ_succ]
      have h1 : 1 ≤ 4 * M + 1 := by linarith
      have h2 : 1 ≤ siderCapFactor (n + 2) (2 * M) :=
        one_le_siderCapFactor (n + 2) (by linarith)
      nlinarith

/-- For every `1 ≤ n` and `1 ≤ M`, `5 ≤ siderCapFactor n M`. -/
theorem five_le_siderCapFactor {n : ℕ} (hn : 1 ≤ n) {M : ℝ} (hM : 1 ≤ M) :
    5 ≤ siderCapFactor n M := by
  cases n with
  | zero => omega
  | succ k =>
    cases k with
    | zero => rw [siderCapFactor_one]; linarith
    | succ k' =>
      cases k' with
      | zero => rw [siderCapFactor_two]; nlinarith
      | succ m =>
        rw [siderCapFactor_succ_succ_succ]
        have h1 : 5 ≤ 4 * M + 1 := by linarith
        have h2 : 1 ≤ siderCapFactor (m + 2) (2 * M) :=
          one_le_siderCapFactor (m + 2) (by linarith)
        nlinarith

private lemma norm_slerp_sub_center_le (x y q : sphere (0 : E) 1) {R₁ R₂ L lam : ℝ}
    (hx : ‖(x : E) - (q : E)‖ ≤ R₁) (hy : ‖(y : E) - (q : E)‖ ≤ R₂) (hlam : |lam| ≤ L) :
    ‖(slerp x y lam : E) - (q : E)‖ ≤ 2 * L * (R₁ + R₂) + R₁ := by
  have h0 := norm_slerp_sub_left_le x y lam
  have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
  have hL : 0 ≤ L := (abs_nonneg lam).trans hlam
  have hxy : ‖(x : E) - (y : E)‖ ≤ R₁ + R₂ := by
    calc ‖(x : E) - (y : E)‖ = ‖((x : E) - (q : E)) - ((y : E) - (q : E))‖ := by abel_nf
      _ ≤ ‖(x : E) - (q : E)‖ + ‖(y : E) - (q : E)‖ := norm_sub_le _ _
      _ ≤ R₁ + R₂ := add_le_add hx hy
  have htri : ‖(slerp x y lam : E) - (q : E)‖ ≤
      ‖(slerp x y lam : E) - (x : E)‖ + ‖(x : E) - (q : E)‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hmul : |lam| * (Real.pi / 2) * ‖(x : E) - (y : E)‖ ≤ 2 * L * (R₁ + R₂) :=
    calc |lam| * (Real.pi / 2) * ‖(x : E) - (y : E)‖
        ≤ L * 2 * (R₁ + R₂) := by gcongr
      _ = 2 * L * (R₁ + R₂) := by ring
  linarith

private lemma abs_siderLeftParam_le (n : ℕ) {t M : ℝ} (ht : |t| ≤ M) (hM : 1 ≤ M) :
    |siderLeftParam (n + 3) t| ≤ 2 * M := by
  rw [siderLeftParam_def, abs_mul, abs_div, Nat.abs_cast, Nat.abs_cast]
  have hpos : (0 : ℝ) < ((n + 3 - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hratio : ((n + 3 : ℕ) : ℝ) / ((n + 3 - 1 : ℕ) : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hpos]
    rw [show (n + 3 - 1 : ℕ) = n + 2 by omega]
    norm_cast
    omega
  have hM0 : 0 ≤ M := by linarith
  calc ((n + 3 : ℕ) : ℝ) / ((n + 3 - 1 : ℕ) : ℝ) * |t|
      ≤ 2 * M := mul_le_mul hratio ht (abs_nonneg t) zero_le_two

private lemma abs_siderRightParam_le (n : ℕ) {t M : ℝ} (ht : |t| ≤ M) (hM : 1 ≤ M) :
    |siderRightParam (n + 3) t| ≤ 2 * M := by
  rw [siderRightParam_def]
  have htri : |((n + 3 : ℕ) : ℝ) / ((n + 3 - 1 : ℕ) : ℝ) * t - 1 / ((n + 3 - 1 : ℕ) : ℝ)| ≤
      |((n + 3 : ℕ) : ℝ) / ((n + 3 - 1 : ℕ) : ℝ) * t| + |1 / ((n + 3 - 1 : ℕ) : ℝ)| :=
    abs_sub _ _
  have hpos : (0 : ℝ) < ((n + 3 - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hleft : |((n + 3 : ℕ) : ℝ) / ((n + 3 - 1 : ℕ) : ℝ) * t| ≤
      ((n + 3 : ℕ) : ℝ) / ((n + 3 - 1 : ℕ) : ℝ) * M := by
    rw [abs_mul, abs_div, abs_of_pos (Nat.cast_pos.2 (by omega)), abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_left ht (div_nonneg (Nat.cast_nonneg _) hpos.le)
  have hright : |1 / ((n + 3 - 1 : ℕ) : ℝ)| = 1 / ((n + 3 - 1 : ℕ) : ℝ) :=
    abs_of_pos (one_div_pos.2 hpos)
  have hbound : ((n + 3 : ℕ) : ℝ) / ((n + 3 - 1 : ℕ) : ℝ) * M + 1 / ((n + 3 - 1 : ℕ) : ℝ) ≤
      2 * M := by
    rw [show ((n + 3 : ℕ) : ℝ) / ((n + 3 - 1 : ℕ) : ℝ) * M + 1 / ((n + 3 - 1 : ℕ) : ℝ) =
        (((n + 3 : ℕ) : ℝ) * M + 1) / ((n + 3 - 1 : ℕ) : ℝ) by ring, div_le_iff₀ hpos]
    have hcast : ((n + 3 - 1 : ℕ) : ℝ) = (n : ℝ) + 2 := by
      rw [show (n + 3 - 1 : ℕ) = n + 2 by omega]
      norm_cast
    rw [hcast, show ((n + 3 : ℕ) : ℝ) = (n : ℝ) + 3 by norm_cast]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  linarith

private lemma sider2_cap_bounds {p : Fin 3 → sphere (0 : E) 1} {q : sphere (0 : E) 1}
    {r t M : ℝ} (hp : ∀ i, ‖(p i : E) - (q : E)‖ ≤ r) (ht : |t| ≤ M) :
    ‖(sider2LeftCtrl p : E) - (q : E)‖ ≤ 9 * r ∧
      ‖(sider2RightCtrl p : E) - (q : E)‖ ≤ 9 * r ∧
      ‖(sider2LeftInner p t : E) - (q : E)‖ ≤ (20 * M + 1) * r ∧
      ‖(sider2RightInner p t : E) - (q : E)‖ ≤ (20 * M + 9) * r ∧
      ‖(sider2 p t : E) - (q : E)‖ ≤ siderCapFactor 2 M * r := by
  have hca : ‖(sider2LeftCtrl p : E) - (q : E)‖ ≤ 9 * r := by
    have h := norm_slerp_sub_center_le (p 2) (p 1) q (hp 2) (hp 1)
      (by norm_num : |(2 : ℝ)| ≤ 2)
    rw [← sider2LeftCtrl_def] at h
    linarith
  have hcb : ‖(sider2RightCtrl p : E) - (q : E)‖ ≤ 9 * r := by
    have h := norm_slerp_sub_center_le (p 0) (p 1) q (hp 0) (hp 1)
      (by norm_num : |(2 : ℝ)| ≤ 2)
    rw [← sider2RightCtrl_def] at h
    linarith
  have hA : ‖(sider2LeftInner p t : E) - (q : E)‖ ≤ (20 * M + 1) * r := by
    have h := norm_slerp_sub_center_le (p 0) (sider2LeftCtrl p) q (hp 0) hca ht
    rw [← sider2LeftInner_def] at h
    linarith
  have hB : ‖(sider2RightInner p t : E) - (q : E)‖ ≤ (20 * M + 9) * r := by
    have h := norm_slerp_sub_center_le (sider2RightCtrl p) (p 2) q hcb (hp 2) ht
    rw [← sider2RightInner_def] at h
    linarith
  have hS : ‖(sider2 p t : E) - (q : E)‖ ≤ siderCapFactor 2 M * r := by
    have h := norm_slerp_sub_center_le (sider2LeftInner p t) (sider2RightInner p t) q hA hB ht
    rw [← sider2_def] at h
    rw [siderCapFactor_two]
    linarith
  exact ⟨hca, hcb, hA, hB, hS⟩

/-- Chordal-cap stability bound: if every data point `p i` lies within chordal distance `r` of a
unit vector `q`, then for `1 ≤ M` and `|t| ≤ M`, `‖(sider n p t : E) - (q : E)‖` is bounded by
`siderCapFactor n M * r`. -/
theorem norm_sider_sub_center_le :
    ∀ (n : ℕ) (p : Fin (n + 1) → sphere (0 : E) 1) (q : sphere (0 : E) 1)
      {r t M : ℝ}, (∀ i, ‖(p i : E) - (q : E)‖ ≤ r) → |t| ≤ M → 1 ≤ M →
      ‖(sider n p t : E) - (q : E)‖ ≤ siderCapFactor n M * r
  | 0, p, q, _, _, _, hp, _, _ => by simpa [sider_zero_order, siderCapFactor_zero] using hp 0
  | 1, p, q, _, _, _, hp, ht, _ => by
      have h := norm_slerp_sub_center_le (p 0) (p 1) q (hp 0) (hp 1) ht
      rw [sider_one_order, siderCapFactor_one]
      linarith
  | 2, p, q, _, _, _, hp, ht, _ => (sider2_cap_bounds hp ht).2.2.2.2
  | n + 3, p, q, r, t, M, hp, ht, hM => by
      have hL := norm_sider_sub_center_le (n + 2) (siderLeftData p) q
        (fun i ↦ hp i.castSucc) (abs_siderLeftParam_le n ht hM) (by linarith)
      have hR := norm_sider_sub_center_le (n + 2) (siderRightData p) q
        (fun i ↦ hp i.succ) (abs_siderRightParam_le n ht hM) (by linarith)
      have h := norm_slerp_sub_center_le _ _ q hL hR ht
      rw [sider_succ_succ_succ, siderCapFactor_succ_succ_succ]
      linarith

private lemma ne_neg_of_norm_sub_lt_one {x y q : sphere (0 : E) 1}
    (hx : ‖(x : E) - (q : E)‖ < 1) (hy : ‖(y : E) - (q : E)‖ < 1) : x ≠ -y := by
  intro h
  have h2 : ‖(x : E) - (y : E)‖ = 2 := by
    have hxy : (x : E) = -(y : E) := congrArg Subtype.val h
    rw [hxy, sub_eq_add_neg, ← neg_add, norm_neg, ← two_smul ℝ (y : E), norm_smul,
      Real.norm_of_nonneg zero_le_two, norm_eq_of_mem_sphere y, mul_one]
  have htri : ‖(x : E) - (y : E)‖ ≤ ‖(x : E) - (q : E)‖ + ‖(y : E) - (q : E)‖ := by
    calc ‖(x : E) - (y : E)‖ = ‖((x : E) - (q : E)) - ((y : E) - (q : E))‖ := by abel_nf
      _ ≤ ‖(x : E) - (q : E)‖ + ‖(y : E) - (q : E)‖ := norm_sub_le _ _
  linarith

/-- Constructive chordal-cap nonsingularity: if `∀ i, ‖(p i : E) - (q : E)‖ ≤ r` with `1 ≤ M`
and `siderCapFactor n M * r < 1`, then `IsSiderNonsingular n p t` holds for every `|t| ≤ M`. -/
theorem isSiderNonsingular_of_norm_sub_le :
    ∀ (n : ℕ) (p : Fin (n + 1) → sphere (0 : E) 1) (q : sphere (0 : E) 1)
      {r t M : ℝ}, (∀ i, ‖(p i : E) - (q : E)‖ ≤ r) → |t| ≤ M → 1 ≤ M →
      siderCapFactor n M * r < 1 → IsSiderNonsingular n p t
  | 0, p, _, _, t, _, _, _, _, _ => isSiderNonsingular_zero p t
  | 1, p, q, r, _, M, hp, _, hM, hr => by
      have hr0 : 0 ≤ r := (norm_nonneg _).trans (hp 0)
      have hfac : 1 ≤ siderCapFactor 1 M := one_le_siderCapFactor 1 hM
      have hr1 : r < 1 := by nlinarith
      exact ne_neg_of_norm_sub_lt_one ((hp 0).trans_lt hr1) ((hp 1).trans_lt hr1)
  | 2, p, q, r, t, M, hp, ht, hM, hr => by
      have hr0 : 0 ≤ r := (norm_nonneg _).trans (hp 0)
      obtain ⟨hca, hcb, hA, hB, _⟩ := sider2_cap_bounds hp ht
      have h2_9 : 9 ≤ siderCapFactor 2 M := by rw [siderCapFactor_two]; nlinarith
      have h2_20a : 20 * M + 1 ≤ siderCapFactor 2 M := by rw [siderCapFactor_two]; nlinarith
      have h2_20b : 20 * M + 9 ≤ siderCapFactor 2 M := by rw [siderCapFactor_two]; nlinarith
      have h2_1 : 1 ≤ siderCapFactor 2 M := one_le_siderCapFactor 2 hM
      have hr1 : r < 1 := by nlinarith
      have hca_lt : ‖(sider2LeftCtrl p : E) - (q : E)‖ < 1 := by nlinarith
      have hcb_lt : ‖(sider2RightCtrl p : E) - (q : E)‖ < 1 := by nlinarith
      have hA_lt : ‖(sider2LeftInner p t : E) - (q : E)‖ < 1 := by nlinarith
      have hB_lt : ‖(sider2RightInner p t : E) - (q : E)‖ < 1 := by nlinarith
      exact ⟨ne_neg_of_norm_sub_lt_one ((hp 2).trans_lt hr1) ((hp 1).trans_lt hr1),
        ne_neg_of_norm_sub_lt_one ((hp 0).trans_lt hr1) ((hp 1).trans_lt hr1),
        ne_neg_of_norm_sub_lt_one ((hp 0).trans_lt hr1) hca_lt,
        ne_neg_of_norm_sub_lt_one hcb_lt ((hp 2).trans_lt hr1),
        ne_neg_of_norm_sub_lt_one hA_lt hB_lt⟩
  | n + 3, p, q, r, t, M, hp, ht, hM, hr => by
      have hr0 : 0 ≤ r := (norm_nonneg _).trans (hp 0)
      have hM2 : 1 ≤ 2 * M := by linarith
      have h4M : 1 ≤ 4 * M + 1 := by linarith
      have hsub_fac : siderCapFactor (n + 2) (2 * M) * r < 1 := by
        rw [siderCapFactor_succ_succ_succ] at hr
        have hfac_nn : 0 ≤ siderCapFactor (n + 2) (2 * M) :=
          (zero_le_one.trans (one_le_siderCapFactor (n + 2) hM2))
        nlinarith
      have hLt := abs_siderLeftParam_le n ht hM
      have hRt := abs_siderRightParam_le n ht hM
      have hnsL := isSiderNonsingular_of_norm_sub_le (n + 2) (siderLeftData p) q
        (fun i ↦ hp i.castSucc) hLt hM2 hsub_fac
      have hnsR := isSiderNonsingular_of_norm_sub_le (n + 2) (siderRightData p) q
        (fun i ↦ hp i.succ) hRt hM2 hsub_fac
      have hnormL : ‖(sider (n + 2) (siderLeftData p) (siderLeftParam (n + 3) t) : E) -
          (q : E)‖ < 1 :=
        (norm_sider_sub_center_le (n + 2) (siderLeftData p) q
          (fun i ↦ hp i.castSucc) hLt hM2).trans_lt hsub_fac
      have hnormR : ‖(sider (n + 2) (siderRightData p) (siderRightParam (n + 3) t) : E) -
          (q : E)‖ < 1 :=
        (norm_sider_sub_center_le (n + 2) (siderRightData p) q
          (fun i ↦ hp i.succ) hRt hM2).trans_lt hsub_fac
      exact ⟨hnsL, hnsR, ne_neg_of_norm_sub_lt_one hnormL hnormR⟩

/-- Chordal-cap triple positivity: if all points `p i` lie within chordal distance `r` of `q` with
`2 * r ^ 2 < 1`, then `IsSiderTriplePositive p` holds. -/
theorem isSiderTriplePositive_of_norm_sub_le {n : ℕ} (p : Fin (n + 1) → sphere (0 : E) 1)
    (q : sphere (0 : E) 1) {r : ℝ} (hp : ∀ i, ‖(p i : E) - (q : E)‖ ≤ r)
    (hr : 2 * r ^ 2 < 1) : IsSiderTriplePositive p := by
  have inner_pos : ∀ i j : Fin (n + 1), 0 < ⟪(p i : E), (p j : E)⟫ := fun i j ↦ by
    have hij : ‖(p i : E) - (p j : E)‖ ≤ 2 * r := by
      calc ‖(p i : E) - (p j : E)‖ =
            ‖((p i : E) - (q : E)) - ((p j : E) - (q : E))‖ := by abel_nf
        _ ≤ ‖(p i : E) - (q : E)‖ + ‖(p j : E) - (q : E)‖ := norm_sub_le _ _
        _ ≤ 2 * r := by linarith [hp i, hp j]
    have hsq : ‖(p i : E) - (p j : E)‖ ^ 2 ≤ (2 * r) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hij 2
    have hnorm : ‖(p i : E) - (p j : E)‖ ^ 2 = 2 * (1 - ⟪(p i : E), (p j : E)⟫) := by
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere (p i), norm_eq_of_mem_sphere (p j)]
      ring
    linarith
  intro i hi
  exact add_pos (inner_pos ⟨i, by omega⟩ ⟨i + 1, by omega⟩)
    (inner_pos ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩)

/-- Combined chordal-cap interpolation theorem: for `2 ≤ n` and `1 ≤ M`, if every data point `p i`
lies within chordal radius `r` of `q` with `siderCapFactor n M * r < 1`, then
`IsSiderTriplePositive p`, `IsSiderNonsingular n p t` for all `|t| ≤ M`, and
`sider n p ((j : ℝ) / n) = p j` for every `j : Fin (n + 1)`. -/
theorem sider_node_eq_of_norm_sub_le {n : ℕ} (hn : 2 ≤ n) (p : Fin (n + 1) → sphere (0 : E) 1)
    (q : sphere (0 : E) 1) {r M : ℝ} (hp : ∀ i, ‖(p i : E) - (q : E)‖ ≤ r) (hM : 1 ≤ M)
    (hr : siderCapFactor n M * r < 1) :
    IsSiderTriplePositive p ∧
      (∀ t : ℝ, |t| ≤ M → IsSiderNonsingular n p t) ∧
      (∀ j : Fin (n + 1), sider n p ((j : ℝ) / n) = p j) := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hp 0)
  have h5 : 5 ≤ siderCapFactor n M := five_le_siderCapFactor (by omega) hM
  have hr2 : 2 * r ^ 2 < 1 := by nlinarith
  have htp := isSiderTriplePositive_of_norm_sub_le p q hp hr2
  have hns : ∀ t : ℝ, |t| ≤ M → IsSiderNonsingular n p t := fun t ht ↦
    isSiderNonsingular_of_norm_sub_le n p q hp ht hM hr
  have hnode : ∀ j : Fin (n + 1), sider n p ((j : ℝ) / n) = p j :=
    sider_node_eq hn p htp fun k ↦ hns ((k : ℝ) / n) <| by
      rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      have hkn : ((k : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.le_of_lt_succ k.isLt
      have hle1 : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.2 (by omega))).2 hkn
      exact hle1.trans hM
  exact ⟨htp, hns, hnode⟩

end Sufficiency

/-! ### Concrete Non-Degenerate Witnesses on `EuclideanSpace ℝ (Fin 3)` -/

section ConcreteWitnesses

/-- Non-coplanar SIDER2 witness on `S² ⊂ ℝ³`: for `p₀ = (1, 0, 0)`, `p₁ = (3/5, 4/5, 0)`, and
`p₂ = (3/5, 0, 4/5)`, the open-hemisphere condition holds, `IsSiderNonsingular 2 p t` holds on
`[0, 1]`, and `sider 2 p` interpolates `p 0`, `p 1`, `p 2` at `0`, `1 / 2`, `1`. -/
theorem sider2_euclideanFinThree_noncoplanar :
    let p₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    let p₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨(3 / 5 : ℝ) • EuclideanSpace.single 0 1 + (4 / 5 : ℝ) • EuclideanSpace.single 1 1, by
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        norm_num⟩
    let p₂ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨(3 / 5 : ℝ) • EuclideanSpace.single 0 1 + (4 / 5 : ℝ) • EuclideanSpace.single 2 1, by
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        norm_num⟩
    let p : Fin 3 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ![p₀, p₁, p₂]
    (∀ t ∈ Icc (0 : ℝ) 1, IsSiderNonsingular 2 p t) ∧
      sider 2 p 0 = p 0 ∧ sider 2 p (1 / 2) = p 1 ∧ sider 2 p 1 = p 2 := by
  intro p₀ p₁ p₂ p
  have h01 : 0 < ⟪(p 0 : EuclideanSpace ℝ (Fin 3)), (p 1 : EuclideanSpace ℝ (Fin 3))⟫ := by
    dsimp only [p, p₀, p₁]
    simp [PiLp.inner_apply]
  have h12 : 0 < ⟪(p 1 : EuclideanSpace ℝ (Fin 3)), (p 2 : EuclideanSpace ℝ (Fin 3))⟫ := by
    dsimp only [p, p₁, p₂]
    simp [PiLp.inner_apply, Fin.sum_univ_three]
  obtain ⟨htp, hns⟩ := sider2_nonsingular_of_inner_pos h01 h12
  refine ⟨hns, sider2_zero p, ?_, ?_⟩
  · have h1 := sider_node_eq (by omega : 2 ≤ 2) p htp
      (fun k ↦ by fin_cases k <;> exact hns _ (by norm_num)) 1
    simpa only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat] using h1
  · have h2 := sider_node_eq (by omega : 2 ≤ 2) p htp
      (fun k ↦ by fin_cases k <;> exact hns _ (by norm_num)) 2
    simpa only [Fin.coe_ofNat_eq_mod, Nat.mod_succ, Nat.cast_ofNat,
      show (2 : ℝ) / 2 = 1 by norm_num] using h2

private lemma norm_sub_single_zero_le_of_inner {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {c r : ℝ} (hc : c ≤ ⟪(x : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single 0 (1 : ℝ)⟫)
    (hr0 : 0 ≤ r) (hcr : 2 * (1 - c) ≤ r ^ 2) :
    ‖(x : EuclideanSpace ℝ (Fin 3)) - EuclideanSpace.single 0 (1 : ℝ)‖ ≤ r := by
  rw [← sq_le_sq₀ (norm_nonneg _) hr0, norm_sub_sq_real, norm_eq_of_mem_sphere x]
  have hs : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
  rw [hs]
  linarith

/-- Non-degenerate SIDER4 chordal-cap witness on `S² ⊂ ℝ³`: five distinct points near `(1, 0, 0)`
within chordal radius `1 / 100000` satisfy `siderCapFactor 4 1 * (1 / 100000) < 1`, hence
`IsSiderTriplePositive p`, `IsSiderNonsingular 4 p t` on `[-1, 1]`, and exact interpolation at
`0`, `1 / 4`, `1 / 2`, `3 / 4`, `1`. -/
theorem sider4_euclideanFinThree_cap_witness :
    let q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let a : ℝ := (200000 ^ 2 - 1 : ℝ) / (200000 ^ 2 + 1)
    let b : ℝ := (2 * 200000 : ℝ) / (200000 ^ 2 + 1)
    let c : ℝ := (400000 ^ 2 - 1 : ℝ) / (400000 ^ 2 + 1)
    let d : ℝ := (2 * 400000 : ℝ) / (400000 ^ 2 + 1)
    let p₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1, by
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        norm_num [a, b]⟩
    let p₂ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 2 1, by
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        norm_num [a, b]⟩
    let p₃ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨c • EuclideanSpace.single 0 1 + d • EuclideanSpace.single 1 1, by
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        norm_num [c, d]⟩
    let p₄ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨c • EuclideanSpace.single 0 1 + d • EuclideanSpace.single 2 1, by
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        norm_num [c, d]⟩
    let p : Fin 5 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ![q, p₁, p₂, p₃, p₄]
    IsSiderTriplePositive p ∧
      (∀ t : ℝ, |t| ≤ 1 → IsSiderNonsingular 4 p t) ∧
      (∀ j : Fin 5, sider 4 p ((j : ℝ) / 4) = p j) := by
  intro q a b c d p₁ p₂ p₃ p₄ p
  have hp : ∀ i : Fin 5, ‖(p i : EuclideanSpace ℝ (Fin 3)) - (q : _)‖ ≤ (1 / 100000 : ℝ) := by
    intro i
    fin_cases i <;> dsimp only [p, q]
    · norm_num
    · refine norm_sub_single_zero_le_of_inner (c := a) ?_ (by norm_num) (by norm_num [a])
      dsimp only [p₁]
      simp only [EuclideanSpace.inner_single_right]
      norm_num [a]
    · refine norm_sub_single_zero_le_of_inner (c := a) ?_ (by norm_num) (by norm_num [a])
      dsimp only [p₂]
      simp only [EuclideanSpace.inner_single_right]
      norm_num [a]
    · refine norm_sub_single_zero_le_of_inner (c := c) ?_ (by norm_num) (by norm_num [c])
      dsimp only [p₃]
      simp only [EuclideanSpace.inner_single_right]
      norm_num [c]
    · refine norm_sub_single_zero_le_of_inner (c := c) ?_ (by norm_num) (by norm_num [c])
      dsimp only [p₄]
      simp only [EuclideanSpace.inner_single_right]
      norm_num [c]
  have hfac : siderCapFactor 4 1 * (1 / 100000 : ℝ) < 1 := by
    norm_num [siderCapFactor, siderCapFactor_succ_succ_succ, siderCapFactor_two]
  simpa only [Nat.cast_ofNat] using
    sider_node_eq_of_norm_sub_le (by omega : 2 ≤ 4) p q hp le_rfl hfac

end ConcreteWitnesses

end Papers.arxiv_2606_13998.Sider
