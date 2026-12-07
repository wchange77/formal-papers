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
public import Papers.arxiv_2606_13998.Derivative

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Explicit SIDER2/SIDER3/SIDER4 Formulas and Sphere Witnesses

This module specializes the general SIDER-`n` first-derivative recursion of
`Papers.arxiv_2606_13998.Derivative` to orders `2`, `3`, and `4`, records the middle-point
derivative specializations in the normalized and index coordinates, formalizes the `ℝ³`
latitude-longitude parameterization used in the numerical example, and establishes a joint
intended-domain witness on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` covering orders `2`,
`3`, and `4` simultaneously.

## Main declarations

* `Sider.siderDeriv2_eq_explicit`, `Sider.siderDeriv2_zero`, `Sider.siderDeriv2_one`,
  `Sider.siderDeriv2_one_of_innerLeft`, `Sider.siderDeriv2_half`, `Sider.siderDeriv2_one_fourth`,
  `Sider.siderDeriv2_three_fourths`: explicit SIDER2 derivative formulas at general parameters,
  endpoints, midpoint, and middle points.
* `Sider.siderDeriv3_eq`, `Sider.siderDeriv3_zero`, `Sider.siderDeriv3_one_third`,
  `Sider.siderDeriv3_two_thirds`, `Sider.siderDeriv3_one`, `Sider.siderDeriv3_one_sixth`,
  `Sider.siderDeriv3_half`, `Sider.siderDeriv3_five_sixths`: explicit SIDER3 derivative formulas at
  general parameters, nodes, endpoints, and middle points.
* `Sider.siderDeriv4_eq`, `Sider.siderDeriv4_half`, `Sider.siderDeriv4_one_eighth`,
  `Sider.siderDeriv4_three_eighths`, `Sider.siderDeriv4_five_eighths`,
  `Sider.siderDeriv4_seven_eighths`: explicit SIDER4 derivative formulas at general parameters, the
  central node `1 / 2`, and the four middle points.
* `Sider.latLonPoint_mem_sphere`, `Sider.latLonPoint`, `Sider.latLonPoint_def`,
  `Sider.coe_latLonPoint`, `Sider.sec8Data`, `Sider.sec8Data_def`, `Sider.sec8Data_apply`,
  `Sider.sec8Data_zero_eq`, `Sider.sec8Data_zero_ne_two`: spherical latitude-longitude
  parameterization on `S² ⊂ ℝ³` and the five-point numerical example sequence.
* `Sider.sider234_euclideanFinThree_joint_witness`: joint intended-domain verification on
  `EuclideanSpace ℝ (Fin 3)` establishing triple positivity, nonsingularity on `[-1, 1]`,
  `HasDerivAt`, explicit derivative identities, physical-interval scaling, and tangent-space
  membership across orders `2`, `3`, and `4`.

## Source correspondence

* Shingyu Leung, *"Analytic First Derivatives of SIDER Interpolation"*, `arXiv:2606.13998`
  (`leu26_NoFormat.tex`):
  - Section 4 (`\label{sec:middle-points}`, lines 634–703):
    `Sider.siderDeriv2_one_fourth`, `Sider.siderDeriv2_three_fourths`,
    `Sider.siderDeriv3_one_sixth`, `Sider.siderDeriv3_half`, `Sider.siderDeriv3_five_sixths`,
    `Sider.siderDeriv4_one_eighth`, `Sider.siderDeriv4_three_eighths`,
    `Sider.siderDeriv4_five_eighths`, `Sider.siderDeriv4_seven_eighths`.
  - Section 6.1 (`\label{eq:d2-general}`, lines 990–1165):
    `Sider.siderDeriv2_eq_explicit`, `Sider.siderDeriv2_zero`, `Sider.siderDeriv2_one`,
    `Sider.siderDeriv2_one_of_innerLeft`, `Sider.siderDeriv2_half`.
  - Section 6.2 (`\label{eq:d3-general}`, lines 1166–1416):
    `Sider.siderDeriv3_eq`, `Sider.siderDeriv3_zero`, `Sider.siderDeriv3_one_third`,
    `Sider.siderDeriv3_two_thirds`, `Sider.siderDeriv3_one`.
  - Section 6.3 (lines 1417–1504):
    `Sider.siderDeriv4_eq`, `Sider.siderDeriv4_half`, `Sider.siderDeriv4_three_eighths`.
  - Section 8 (`\label{sec:numerical-example}`, lines 1557–1616):
    `Sider.latLonPoint`, `Sider.sec8Data`, `Sider.sec8Data_zero_eq`,
    `Sider.sider234_euclideanFinThree_joint_witness`.
-/

@[expose] public section

open Metric Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2606_13998.Sider

/-! ### SIDER2 Explicit Formulas and Middle Points -/

section Sider2Examples

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma slerpDeriv_fixed_endpoints_of_ne {x y : sphere (0 : E) 1}
    (hne : x ≠ y) (hneg : x ≠ -y) (t : ℝ) :
    slerpDeriv x y t 0 0 1 =
      (Real.arccos ⟪(x : E), (y : E)⟫ / Real.sin (Real.arccos ⟪(x : E), (y : E)⟫)) •
        (-Real.cos ((1 - t) * Real.arccos ⟪(x : E), (y : E)⟫) • (x : E) +
          Real.cos (t * Real.arccos ⟪(x : E), (y : E)⟫) • (y : E)) := by
  set θ := Real.arccos ⟪(x : E), (y : E)⟫
  have hθ : θ ≠ 0 := mt (arccos_inner_eq_zero_iff x y).1 hne
  rw [slerpDeriv_fixed_endpoints hneg, Real.sinc_of_ne_zero hθ, smul_add, smul_smul, smul_smul]
  congr 2
  · rw [div_div_eq_mul_div]
    ring
  · rw [div_div_eq_mul_div]
    ring

/-- Explicit SIDER2 first-derivative formula in terms of the inner arc velocities expressed via
`θ / sin θ` whenever neither inner SLERP endpoint pair coincides or is antipodal. -/
theorem siderDeriv2_eq_explicit {p : Fin 3 → sphere (0 : E) 1}
    (hneA : p 0 ≠ sider2LeftCtrl p) (hnegA : p 0 ≠ -sider2LeftCtrl p)
    (hneB : sider2RightCtrl p ≠ p 2) (hnegB : sider2RightCtrl p ≠ -p 2) (t : ℝ) :
    siderDeriv 2 p t =
      let θ₀ₐ := Real.arccos ⟪(p 0 : E), (sider2LeftCtrl p : E)⟫
      let θb₂ := Real.arccos ⟪(sider2RightCtrl p : E), (p 2 : E)⟫
      let u := (θ₀ₐ / Real.sin θ₀ₐ) •
        (-Real.cos ((1 - t) * θ₀ₐ) • (p 0 : E) + Real.cos (t * θ₀ₐ) • (sider2LeftCtrl p : E))
      let v := (θb₂ / Real.sin θb₂) •
        (-Real.cos ((1 - t) * θb₂) • (sider2RightCtrl p : E) + Real.cos (t * θb₂) • (p 2 : E))
      slerpDeriv (sider2LeftInner p t) (sider2RightInner p t) t u v 1 := by
  dsimp only
  rw [siderDeriv_two_order, slerpDeriv_fixed_endpoints_of_ne hneA hnegA t,
    slerpDeriv_fixed_endpoints_of_ne hneB hnegB t]

/-- Left-endpoint formula for SIDER2 at `t = 0`:
`siderDeriv 2 p 0 = sphereLog (p 0) (sider2LeftCtrl p) + sphereLog (p 0) (sider2RightCtrl p)`. -/
theorem siderDeriv2_zero {p : Fin 3 → sphere (0 : E) 1}
    (hA : p 0 ≠ -sider2LeftCtrl p) (houter : p 0 ≠ -sider2RightCtrl p) :
    siderDeriv 2 p 0 =
      sphereLog (p 0) (sider2LeftCtrl p) + sphereLog (p 0) (sider2RightCtrl p) := by
  rw [siderDeriv_two_order, sider2LeftInner_zero, sider2RightInner_zero,
    slerpDeriv_zero_left hA, slerpDeriv_zero_left houter, zero_add, one_smul, one_smul]

/-- Right-endpoint formula for SIDER2 at `t = 1` in terms of `sider2LeftInner p 1` and
`sider2RightCtrl p`. -/
theorem siderDeriv2_one {p : Fin 3 → sphere (0 : E) 1}
    (hB : sider2RightCtrl p ≠ -p 2)
    (houter : sider2LeftInner p 1 ≠ -sider2RightInner p 1) :
    siderDeriv 2 p 1 =
      -sphereLog (p 2) (sider2LeftInner p 1) - sphereLog (p 2) (sider2RightCtrl p) := by
  rw [sider2RightInner_one hB] at houter
  rw [siderDeriv_two_order, sider2RightInner_one hB, slerpDeriv_one_right hB,
    slerpDeriv_one_right houter, zero_sub, one_smul, one_smul]
  abel

/-- Right-endpoint formula for SIDER2 at `t = 1` assuming also `p 0 ≠ -sider2LeftCtrl p`,
simplifying `sider2LeftInner p 1` to `sider2LeftCtrl p`. -/
theorem siderDeriv2_one_of_innerLeft {p : Fin 3 → sphere (0 : E) 1}
    (hA : p 0 ≠ -sider2LeftCtrl p) (hB : sider2RightCtrl p ≠ -p 2)
    (houter : sider2LeftInner p 1 ≠ -sider2RightInner p 1) :
    siderDeriv 2 p 1 =
      -sphereLog (p 2) (sider2LeftCtrl p) - sphereLog (p 2) (sider2RightCtrl p) := by
  rw [siderDeriv2_one hB houter, sider2LeftInner_one hA]

/-- Explicit half-angle midpoint formula for `siderDeriv 2 p (1 / 2)` when the inner arcs are
distinct and non-antipodal at `t = 1 / 2`. -/
theorem siderDeriv2_half {p : Fin 3 → sphere (0 : E) 1}
    (hne : sider2LeftInner p (1 / 2) ≠ sider2RightInner p (1 / 2))
    (hneg : sider2LeftInner p (1 / 2) ≠ -sider2RightInner p (1 / 2)) :
    siderDeriv 2 p (1 / 2) =
      let a := sider2LeftInner p (1 / 2)
      let b := sider2RightInner p (1 / 2)
      let u := slerpDeriv (p 0) (sider2LeftCtrl p) (1 / 2) 0 0 1
      let v := slerpDeriv (sider2RightCtrl p) (p 2) (1 / 2) 0 0 1
      let φ := Real.arccos ⟪(a : E), (b : E)⟫
      let φ' := -(⟪u, (b : E)⟫ + ⟪(a : E), v⟫) / Real.sin φ
      (1 / (2 * Real.cos (φ / 2))) • (u + v) +
        (Real.tan (φ / 2) / (4 * Real.cos (φ / 2)) * φ') • ((a : E) + (b : E)) +
        (φ / (2 * Real.sin (φ / 2))) • ((b : E) - (a : E)) := by
  rw [siderDeriv_two_order]
  exact slerpDeriv_half hne hneg _ _

/-- SIDER2 first derivative at the first middle point `t = 1 / 4` (`ξ = 1 / 2`). -/
theorem siderDeriv2_one_fourth (p : Fin 3 → sphere (0 : E) 1) :
    siderDeriv 2 p (1 / 4) =
      slerpDeriv (sider2LeftInner p (1 / 4)) (sider2RightInner p (1 / 4)) (1 / 4)
        (slerpDeriv (p 0) (sider2LeftCtrl p) (1 / 4) 0 0 1)
        (slerpDeriv (sider2RightCtrl p) (p 2) (1 / 4) 0 0 1) 1 :=
  siderDeriv_two_order p (1 / 4)

/-- SIDER2 first derivative at the second middle point `t = 3 / 4` (`ξ = 3 / 2`). -/
theorem siderDeriv2_three_fourths (p : Fin 3 → sphere (0 : E) 1) :
    siderDeriv 2 p (3 / 4) =
      slerpDeriv (sider2LeftInner p (3 / 4)) (sider2RightInner p (3 / 4)) (3 / 4)
        (slerpDeriv (p 0) (sider2LeftCtrl p) (3 / 4) 0 0 1)
        (slerpDeriv (sider2RightCtrl p) (p 2) (3 / 4) 0 0 1) 1 :=
  siderDeriv_two_order p (3 / 4)

end Sider2Examples

/-! ### SIDER3 Explicit Formulas and Middle Points -/

section Sider3Examples

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Explicit SIDER3 derivative formula in terms of the left and right SIDER2 branches evaluated at
`3 * t / 2` and `(3 * t - 1) / 2`. -/
theorem siderDeriv3_eq (p : Fin 4 → sphere (0 : E) 1) (t : ℝ) :
    siderDeriv 3 p t =
      slerpDeriv
        (sider2 (siderLeftData p) (3 * t / 2))
        (sider2 (siderRightData p) ((3 * t - 1) / 2))
        t
        ((3 / 2 : ℝ) • siderDeriv 2 (siderLeftData p) (3 * t / 2))
        ((3 / 2 : ℝ) • siderDeriv 2 (siderRightData p) ((3 * t - 1) / 2))
        1 := by
  have hL : siderLeftParam 3 t = 3 * t / 2 := by
    rw [siderLeftParam_def]
    norm_num
    ring
  have hR : siderRightParam 3 t = (3 * t - 1) / 2 := by
    rw [siderRightParam_def]
    norm_num
    ring
  have hc : (((0 : ℕ) : ℝ) + 3) / ((0 + 2 : ℕ) : ℝ) = (3 / 2 : ℝ) := by norm_num
  have h := siderDeriv_succ_succ_succ 0 p t
  rw [sider_two_order, sider_two_order, hc] at h
  change siderDeriv 3 p t = _ at h
  rwa [hL, hR] at h

/-- Left-endpoint derivative formula for SIDER3 at `t = 0`. -/
theorem siderDeriv3_zero {p : Fin 4 → sphere (0 : E) 1} (hns : IsSiderNonsingular 3 p 0) :
    siderDeriv 3 p 0 =
      (3 / 2 : ℝ) • siderDeriv 2 (siderLeftData p) 0 +
        sphereLog (p 0) (sider2 (siderRightData p) (-(1 / 2 : ℝ))) := by
  have h := siderDeriv_zero (n := 0) hns
  change siderDeriv 3 p 0 = _ at h
  rw [sider_two_order] at h
  norm_num [one_div] at h ⊢
  exact h

/-- First interior-node derivative formula for SIDER3 at `t = 1 / 3`. -/
theorem siderDeriv3_one_third {p : Fin 4 → sphere (0 : E) 1} (htp : IsSiderTriplePositive p)
    (hns : ∀ k : Fin 4, IsSiderNonsingular 3 p ((k : ℝ) / 3)) :
    siderDeriv 3 p (1 / 3) =
      siderDeriv 2 (siderLeftData p) (1 / 2) + (1 / 2 : ℝ) • siderDeriv 2 (siderRightData p) 0 := by
  have h := siderDeriv_interior_node (n := 0) (j := 1) le_rfl (by omega) htp (by simpa using hns)
  norm_num at h
  exact h

/-- Second interior-node derivative formula for SIDER3 at `t = 2 / 3`. -/
theorem siderDeriv3_two_thirds {p : Fin 4 → sphere (0 : E) 1} (htp : IsSiderTriplePositive p)
    (hns : ∀ k : Fin 4, IsSiderNonsingular 3 p ((k : ℝ) / 3)) :
    siderDeriv 3 p (2 / 3) =
      (1 / 2 : ℝ) • siderDeriv 2 (siderLeftData p) 1 + siderDeriv 2 (siderRightData p) (1 / 2) := by
  have h := siderDeriv_interior_node (n := 0) (j := 2) (by omega) (by omega) htp
    (by simpa using hns)
  norm_num at h
  exact h

/-- Right-endpoint derivative formula for SIDER3 at `t = 1`. -/
theorem siderDeriv3_one {p : Fin 4 → sphere (0 : E) 1} (hns : IsSiderNonsingular 3 p 1) :
    siderDeriv 3 p 1 =
      (3 / 2 : ℝ) • siderDeriv 2 (siderRightData p) 1 -
        sphereLog (p 3) (sider2 (siderLeftData p) (3 / 2)) := by
  have h := siderDeriv_one (n := 0) hns
  change siderDeriv 3 p 1 = _ at h
  rw [sider_two_order] at h
  norm_num at h
  exact h

/-- SIDER3 first derivative at the first middle point `t = 1 / 6` (`ξ = 1 / 2`). -/
theorem siderDeriv3_one_sixth (p : Fin 4 → sphere (0 : E) 1) :
    siderDeriv 3 p (1 / 6) =
      slerpDeriv
        (sider2 (siderLeftData p) (1 / 4))
        (sider2 (siderRightData p) (-(1 / 4 : ℝ)))
        (1 / 6)
        ((3 / 2 : ℝ) • siderDeriv 2 (siderLeftData p) (1 / 4))
        ((3 / 2 : ℝ) • siderDeriv 2 (siderRightData p) (-(1 / 4 : ℝ)))
        1 := by
  simpa only [show 3 * (1 / 6 : ℝ) / 2 = 1 / 4 by norm_num,
    show (3 * (1 / 6 : ℝ) - 1) / 2 = -(1 / 4 : ℝ) by norm_num] using siderDeriv3_eq p (1 / 6)

/-- SIDER3 first derivative at the central middle point `t = 1 / 2` (`ξ = 3 / 2`). -/
theorem siderDeriv3_half (p : Fin 4 → sphere (0 : E) 1) :
    siderDeriv 3 p (1 / 2) =
      slerpDeriv
        (sider2 (siderLeftData p) (3 / 4))
        (sider2 (siderRightData p) (1 / 4))
        (1 / 2)
        ((3 / 2 : ℝ) • siderDeriv 2 (siderLeftData p) (3 / 4))
        ((3 / 2 : ℝ) • siderDeriv 2 (siderRightData p) (1 / 4))
        1 := by
  simpa only [show 3 * (1 / 2 : ℝ) / 2 = 3 / 4 by norm_num,
    show (3 * (1 / 2 : ℝ) - 1) / 2 = 1 / 4 by norm_num] using siderDeriv3_eq p (1 / 2)

/-- SIDER3 first derivative at the third middle point `t = 5 / 6` (`ξ = 5 / 2`). -/
theorem siderDeriv3_five_sixths (p : Fin 4 → sphere (0 : E) 1) :
    siderDeriv 3 p (5 / 6) =
      slerpDeriv
        (sider2 (siderLeftData p) (5 / 4))
        (sider2 (siderRightData p) (3 / 4))
        (5 / 6)
        ((3 / 2 : ℝ) • siderDeriv 2 (siderLeftData p) (5 / 4))
        ((3 / 2 : ℝ) • siderDeriv 2 (siderRightData p) (3 / 4))
        1 := by
  simpa only [show 3 * (5 / 6 : ℝ) / 2 = 5 / 4 by norm_num,
    show (3 * (5 / 6 : ℝ) - 1) / 2 = 3 / 4 by norm_num] using siderDeriv3_eq p (5 / 6)

end Sider3Examples

/-! ### SIDER4 Explicit Formulas and Middle Points -/

section Sider4Examples

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Explicit SIDER4 derivative formula in terms of the left and right SIDER3 branches evaluated at
`4 * t / 3` and `(4 * t - 1) / 3`. -/
theorem siderDeriv4_eq (p : Fin 5 → sphere (0 : E) 1) (t : ℝ) :
    siderDeriv 4 p t =
      slerpDeriv
        (sider 3 (siderLeftData p) (4 * t / 3))
        (sider 3 (siderRightData p) ((4 * t - 1) / 3))
        t
        ((4 / 3 : ℝ) • siderDeriv 3 (siderLeftData p) (4 * t / 3))
        ((4 / 3 : ℝ) • siderDeriv 3 (siderRightData p) ((4 * t - 1) / 3))
        1 := by
  have hL : siderLeftParam 4 t = 4 * t / 3 := by
    rw [siderLeftParam_def]
    norm_num
    ring
  have hR : siderRightParam 4 t = (4 * t - 1) / 3 := by
    rw [siderRightParam_def]
    norm_num
    ring
  have hc : (((1 : ℕ) : ℝ) + 3) / ((1 + 2 : ℕ) : ℝ) = (4 / 3 : ℝ) := by norm_num
  have h := siderDeriv_succ_succ_succ 1 p t
  rw [hc] at h
  change siderDeriv 4 p t = _ at h
  rwa [hL, hR] at h

/-- Central interior-node derivative formula for SIDER4 at `t = 1 / 2`. -/
theorem siderDeriv4_half {p : Fin 5 → sphere (0 : E) 1} (htp : IsSiderTriplePositive p)
    (hns : ∀ k : Fin 5, IsSiderNonsingular 4 p ((k : ℝ) / 4)) :
    siderDeriv 4 p (1 / 2) =
      (2 / 3 : ℝ) • siderDeriv 3 (siderLeftData p) (2 / 3) +
        (2 / 3 : ℝ) • siderDeriv 3 (siderRightData p) (1 / 3) := by
  have h := siderDeriv_interior_node (n := 1) (j := 2) (by omega) (by omega) htp
    (by simpa using hns)
  norm_num at h
  exact h

/-- SIDER4 first derivative at the first middle point `t = 1 / 8` (`ξ = 1 / 2`). -/
theorem siderDeriv4_one_eighth (p : Fin 5 → sphere (0 : E) 1) :
    siderDeriv 4 p (1 / 8) =
      slerpDeriv
        (sider 3 (siderLeftData p) (1 / 6))
        (sider 3 (siderRightData p) (-(1 / 6 : ℝ)))
        (1 / 8)
        ((4 / 3 : ℝ) • siderDeriv 3 (siderLeftData p) (1 / 6))
        ((4 / 3 : ℝ) • siderDeriv 3 (siderRightData p) (-(1 / 6 : ℝ)))
        1 := by
  simpa only [show 4 * (1 / 8 : ℝ) / 3 = 1 / 6 by norm_num,
    show (4 * (1 / 8 : ℝ) - 1) / 3 = -(1 / 6 : ℝ) by norm_num] using siderDeriv4_eq p (1 / 8)

/-- SIDER4 first derivative at the second middle point `t = 3 / 8` (`ξ = 3 / 2`). -/
theorem siderDeriv4_three_eighths (p : Fin 5 → sphere (0 : E) 1) :
    siderDeriv 4 p (3 / 8) =
      slerpDeriv
        (sider 3 (siderLeftData p) (1 / 2))
        (sider 3 (siderRightData p) (1 / 6))
        (3 / 8)
        ((4 / 3 : ℝ) • siderDeriv 3 (siderLeftData p) (1 / 2))
        ((4 / 3 : ℝ) • siderDeriv 3 (siderRightData p) (1 / 6))
        1 := by
  simpa only [show 4 * (3 / 8 : ℝ) / 3 = 1 / 2 by norm_num,
    show (4 * (3 / 8 : ℝ) - 1) / 3 = 1 / 6 by norm_num] using siderDeriv4_eq p (3 / 8)

/-- SIDER4 first derivative at the third middle point `t = 5 / 8` (`ξ = 5 / 2`). -/
theorem siderDeriv4_five_eighths (p : Fin 5 → sphere (0 : E) 1) :
    siderDeriv 4 p (5 / 8) =
      slerpDeriv
        (sider 3 (siderLeftData p) (5 / 6))
        (sider 3 (siderRightData p) (1 / 2))
        (5 / 8)
        ((4 / 3 : ℝ) • siderDeriv 3 (siderLeftData p) (5 / 6))
        ((4 / 3 : ℝ) • siderDeriv 3 (siderRightData p) (1 / 2))
        1 := by
  simpa only [show 4 * (5 / 8 : ℝ) / 3 = 5 / 6 by norm_num,
    show (4 * (5 / 8 : ℝ) - 1) / 3 = 1 / 2 by norm_num] using siderDeriv4_eq p (5 / 8)

/-- SIDER4 first derivative at the fourth middle point `t = 7 / 8` (`ξ = 7 / 2`). -/
theorem siderDeriv4_seven_eighths (p : Fin 5 → sphere (0 : E) 1) :
    siderDeriv 4 p (7 / 8) =
      slerpDeriv
        (sider 3 (siderLeftData p) (7 / 6))
        (sider 3 (siderRightData p) (5 / 6))
        (7 / 8)
        ((4 / 3 : ℝ) • siderDeriv 3 (siderLeftData p) (7 / 6))
        ((4 / 3 : ℝ) • siderDeriv 3 (siderRightData p) (5 / 6))
        1 := by
  simpa only [show 4 * (7 / 8 : ℝ) / 3 = 7 / 6 by norm_num,
    show (4 * (7 / 8 : ℝ) - 1) / 3 = 5 / 6 by norm_num] using siderDeriv4_eq p (7 / 8)

end Sider4Examples

/-! ### `ℝ³` Spherical Parameterization and Joint Intended-Domain Witnesses -/

section Section8AndWitnesses

/-- Any latitude-longitude vector `(cos φ * cos ℓ, cos φ * sin ℓ, sin φ)` lies on the unit
sphere `sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
theorem latLonPoint_mem_sphere (φ ℓ : ℝ) :
    WithLp.toLp 2 ![Real.cos φ * Real.cos ℓ, Real.cos φ * Real.sin ℓ, Real.sin φ] ∈
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.norm_eq_abs, sq_abs]
  have htrig :
      (Real.cos φ * Real.cos ℓ) ^ 2 + (Real.cos φ * Real.sin ℓ) ^ 2 + Real.sin φ ^ 2 = 1 := by
    calc (Real.cos φ * Real.cos ℓ) ^ 2 + (Real.cos φ * Real.sin ℓ) ^ 2 + Real.sin φ ^ 2
        = Real.cos φ ^ 2 * (Real.cos ℓ ^ 2 + Real.sin ℓ ^ 2) + Real.sin φ ^ 2 := by ring
      _ = Real.cos φ ^ 2 * 1 + Real.sin φ ^ 2 := by rw [Real.cos_sq_add_sin_sq]
      _ = 1 := by rw [mul_one, Real.cos_sq_add_sin_sq]
  rw [htrig, Real.sqrt_one]

/-- Unit-sphere point in `EuclideanSpace ℝ (Fin 3)` parameterized by latitude `φ` and longitude
`ℓ`: `(cos φ * cos ℓ, cos φ * sin ℓ, sin φ)`. -/
noncomputable def latLonPoint (φ ℓ : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 ![Real.cos φ * Real.cos ℓ, Real.cos φ * Real.sin ℓ, Real.sin φ],
    latLonPoint_mem_sphere φ ℓ⟩

/-- Definitional unfolding of `Sider.latLonPoint`. -/
theorem latLonPoint_def (φ ℓ : ℝ) :
    latLonPoint φ ℓ =
      ⟨WithLp.toLp 2 ![Real.cos φ * Real.cos ℓ, Real.cos φ * Real.sin ℓ, Real.sin φ],
        latLonPoint_mem_sphere φ ℓ⟩ :=
  (rfl)

/-- Ambient coercion of `Sider.latLonPoint φ ℓ` into `EuclideanSpace ℝ (Fin 3)`. -/
@[simp, grind =]
theorem coe_latLonPoint (φ ℓ : ℝ) :
    (latLonPoint φ ℓ : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![Real.cos φ * Real.cos ℓ, Real.cos φ * Real.sin ℓ, Real.sin φ] :=
  (rfl)

/-- Five-point unit-sphere test sequence with uniform parameter `u i = i / 4`, longitude
`ℓ i = 0.20 + 1.50 * π * u i`, and latitude `φ i = 0.45 * sin (2 * π * u i) + 0.15 * u i`. -/
noncomputable def sec8Data (i : Fin 5) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  let u : ℝ := (i : ℝ) / 4
  latLonPoint (0.45 * Real.sin (2 * Real.pi * u) + 0.15 * u) (0.20 + 1.50 * Real.pi * u)

/-- Definitional unfolding of `Sider.sec8Data`. -/
theorem sec8Data_def (i : Fin 5) :
    sec8Data i =
      let u : ℝ := (i : ℝ) / 4
      latLonPoint (0.45 * Real.sin (2 * Real.pi * u) + 0.15 * u) (0.20 + 1.50 * Real.pi * u) :=
  (rfl)

/-- Pointwise evaluation of `Sider.sec8Data`. -/
@[simp, grind =]
theorem sec8Data_apply (i : Fin 5) :
    sec8Data i =
      latLonPoint
        (0.45 * Real.sin (2 * Real.pi * ((i : ℝ) / 4)) + 0.15 * ((i : ℝ) / 4))
        (0.20 + 1.50 * Real.pi * ((i : ℝ) / 4)) :=
  (rfl)

/-- Initial point evaluation `sec8Data 0 = latLonPoint 0 0.20`. -/
theorem sec8Data_zero_eq :
    sec8Data 0 = latLonPoint 0 0.20 := by
  simp only [sec8Data_apply, Fin.val_zero, Nat.cast_zero, zero_div, mul_zero, Real.sin_zero,
    add_zero]

/-- Non-degeneracy check on `sec8Data`: the initial and middle points `sec8Data 0` and `sec8Data 2`
are distinct (differing in their third coordinate `sin 0.075 ≠ 0`). -/
theorem sec8Data_zero_ne_two :
    sec8Data 0 ≠ sec8Data 2 := by
  intro heq
  have h2 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
    (x : EuclideanSpace ℝ (Fin 3)) 2) heq
  simp only [sec8Data_apply, Fin.val_zero, Nat.cast_zero, zero_div, mul_zero, Real.sin_zero,
    add_zero, coe_latLonPoint, PiLp.toLp_apply, Fin.val_two, Nat.cast_ofNat] at h2
  change (0 : ℝ) = Real.sin (0.45 * Real.sin (2 * Real.pi * (2 / 4)) + 0.15 * (2 / 4)) at h2
  have hpi : 2 * Real.pi * (2 / 4 : ℝ) = Real.pi := by ring
  rw [hpi, Real.sin_pi, mul_zero, zero_add] at h2
  have hpos : 0 < Real.sin (0.15 * (2 / 4)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · norm_num
    · linarith [Real.pi_gt_three]
  linarith

private lemma node_div_mem_Icc {n : ℕ} (hn : 0 < n) (k : Fin (n + 1)) :
    ((k : ℝ) / n) ∈ Icc (-1 : ℝ) 1 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine ⟨by linarith [show (0 : ℝ) ≤ (k : ℝ) / n by positivity], ?_⟩
  rw [div_le_one hn0]
  exact_mod_cast Nat.le_of_lt_succ k.isLt

private lemma middle_div_mem_Icc {n : ℕ} (hn : 0 < n) (j : Fin n) :
    ((j : ℝ) + 1 / 2) / n ∈ Icc (-1 : ℝ) 1 := by
  have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hj1 : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine ⟨by linarith [show (0 : ℝ) ≤ ((j : ℝ) + 1 / 2) / n by positivity], ?_⟩
  rw [div_le_one hn0]
  linarith

private lemma fin5_cap_injective {a b c d : ℝ} (ha1 : a ≠ 1) (hc1 : c ≠ 1) (hac : a ≠ c)
    (hb : b ≠ 0) (hd : d ≠ 0) (q p₁ p₂ p₃ p₄ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hq : (q : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 0 1)
    (hp₁ : (p₁ : EuclideanSpace ℝ (Fin 3)) =
      a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1)
    (hp₂ : (p₂ : EuclideanSpace ℝ (Fin 3)) =
      a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 2 1)
    (hp₃ : (p₃ : EuclideanSpace ℝ (Fin 3)) =
      c • EuclideanSpace.single 0 1 + d • EuclideanSpace.single 1 1)
    (hp₄ : (p₄ : EuclideanSpace ℝ (Fin 3)) =
      c • EuclideanSpace.single 0 1 + d • EuclideanSpace.single 2 1) :
    Function.Injective ![q, p₁, p₂, p₃, p₄] := by
  let coords : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ × ℝ × ℝ := fun x ↦
    ((x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1,
      (x : EuclideanSpace ℝ (Fin 3)) 2)
  let f : Fin 5 → ℝ × ℝ × ℝ := ![(1, 0, 0), (a, b, 0), (a, 0, b), (c, d, 0), (c, 0, d)]
  have hq_c : coords q = (1, 0, 0) := by simp [coords, hq]
  have hp₁_c : coords p₁ = (a, b, 0) := by simp [coords, hp₁]
  have hp₂_c : coords p₂ = (a, 0, b) := by simp [coords, hp₂]
  have hp₃_c : coords p₃ = (c, d, 0) := by simp [coords, hp₃]
  have hp₄_c : coords p₄ = (c, 0, d) := by simp [coords, hp₄]
  have hfc : ∀ k : Fin 5, coords (![q, p₁, p₂, p₃, p₄] k) = f k := fun k ↦ by
    fin_cases k
    · simpa [f] using hq_c
    · simpa [f] using hp₁_c
    · simpa [f] using hp₂_c
    · simpa [f] using hp₃_c
    · simpa [f] using hp₄_c
  intro i j hij
  have heq : f i = f j := by
    rw [← hfc i, ← hfc j, hij]
  fin_cases i <;> fin_cases j <;> first | rfl | (
    exfalso
    dsimp [f] at heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨h_0, h_1, _⟩
    first | exact ha1 h_0 | exact ha1 h_0.symm | exact hc1 h_0 | exact hc1 h_0.symm |
      exact hac h_0 | exact hac h_0.symm |
      exact hb h_1 | exact hb h_1.symm | exact hd h_1 | exact hd h_1.symm)

/-- Joint intended-domain witness on `S² ⊂ ℝ³`: for the non-degenerate 5-point rational dataset
`p = ![q, p₁, p₂, p₃, p₄]` and its SIDER3 (`p3 = siderLeftData p`) and SIDER2
(`p2 = siderLeftData p3`) slices, establishes jointly: distinctness (`Function.Injective p`),
`IsSiderTriplePositive` and `IsSiderNonsingular` on `[-1, 1]` for orders `2`, `3`, and `4`,
`HasDerivAt` at nodes, middle points, and physical time `T = 5` on `[2, 10]`, exact SIDER3 (`1/3`,
`2/3`) and SIDER4 (`1/2`, `3/8`) derivative identities, and tangent-space membership across general
parameters, all interpolation nodes, and all index-coordinate middle points. -/
theorem sider234_euclideanFinThree_joint_witness :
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
    let p3 : Fin 4 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := siderLeftData p
    let p2 : Fin 3 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := siderLeftData p3
    Function.Injective p ∧
      IsSiderTriplePositive p2 ∧ (∀ t ∈ Icc (-1 : ℝ) 1, IsSiderNonsingular 2 p2 t) ∧
      IsSiderTriplePositive p3 ∧ (∀ t ∈ Icc (-1 : ℝ) 1, IsSiderNonsingular 3 p3 t) ∧
      IsSiderTriplePositive p ∧ (∀ t ∈ Icc (-1 : ℝ) 1, IsSiderNonsingular 4 p t) ∧
      HasDerivAt (fun s ↦ (sider 2 p2 s : EuclideanSpace ℝ (Fin 3)))
        (siderDeriv 2 p2 (1 / 2)) (1 / 2) ∧
      HasDerivAt (fun s ↦ (sider 2 p2 s : EuclideanSpace ℝ (Fin 3)))
        (siderDeriv 2 p2 (1 / 4)) (1 / 4) ∧
      HasDerivAt (fun s ↦ (sider 3 p3 s : EuclideanSpace ℝ (Fin 3)))
        (siderDeriv 3 p3 (1 / 3)) (1 / 3) ∧
      HasDerivAt (fun s ↦ (sider 3 p3 s : EuclideanSpace ℝ (Fin 3)))
        (siderDeriv 3 p3 (1 / 6)) (1 / 6) ∧
      HasDerivAt (fun s ↦ (sider 4 p s : EuclideanSpace ℝ (Fin 3)))
        (siderDeriv 4 p (1 / 2)) (1 / 2) ∧
      HasDerivAt (fun s ↦ (sider 4 p s : EuclideanSpace ℝ (Fin 3)))
        (siderDeriv 4 p (3 / 8)) (3 / 8) ∧
      HasDerivAt (fun τ ↦ (siderPhysicalCurve 2 p2 2 10 τ : EuclideanSpace ℝ (Fin 3)))
        (siderPhysicalDeriv 2 p2 2 10 5) 5 ∧
      HasDerivAt (fun τ ↦ (siderPhysicalCurve 3 p3 2 10 τ : EuclideanSpace ℝ (Fin 3)))
        (siderPhysicalDeriv 3 p3 2 10 5) 5 ∧
      HasDerivAt (fun τ ↦ (siderPhysicalCurve 4 p 2 10 τ : EuclideanSpace ℝ (Fin 3)))
        (siderPhysicalDeriv 4 p 2 10 5) 5 ∧
      siderDeriv 3 p3 (1 / 3) =
        siderDeriv 2 (siderLeftData p3) (1 / 2) +
          (1 / 2 : ℝ) • siderDeriv 2 (siderRightData p3) 0 ∧
      siderDeriv 3 p3 (2 / 3) =
        (1 / 2 : ℝ) • siderDeriv 2 (siderLeftData p3) 1 +
          siderDeriv 2 (siderRightData p3) (1 / 2) ∧
      siderDeriv 4 p (1 / 2) =
        (2 / 3 : ℝ) • siderDeriv 3 (siderLeftData p) (2 / 3) +
          (2 / 3 : ℝ) • siderDeriv 3 (siderRightData p) (1 / 3) ∧
      siderDeriv 4 p (3 / 8) =
        slerpDeriv (sider 3 (siderLeftData p) (1 / 2)) (sider 3 (siderRightData p) (1 / 6))
          (3 / 8) ((4 / 3 : ℝ) • siderDeriv 3 (siderLeftData p) (1 / 2))
          ((4 / 3 : ℝ) • siderDeriv 3 (siderRightData p) (1 / 6)) 1 ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, siderDeriv 2 p2 t ∈ sphereTangentSpace (sider 2 p2 t)) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, siderDeriv 3 p3 t ∈ sphereTangentSpace (sider 3 p3 t)) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, siderDeriv 4 p t ∈ sphereTangentSpace (sider 4 p t)) ∧
      (∀ j : Fin 3, siderDeriv 2 p2 ((j : ℝ) / 2) ∈ sphereTangentSpace (p2 j)) ∧
      (∀ j : Fin 4, siderDeriv 3 p3 ((j : ℝ) / 3) ∈ sphereTangentSpace (p3 j)) ∧
      (∀ j : Fin 5, siderDeriv 4 p ((j : ℝ) / 4) ∈ sphereTangentSpace (p j)) ∧
      (∀ j : Fin 2, siderIndexDeriv 2 p2 ((j : ℝ) + 1 / 2) ∈
        sphereTangentSpace (siderIndexCurve 2 p2 ((j : ℝ) + 1 / 2))) ∧
      (∀ j : Fin 3, siderIndexDeriv 3 p3 ((j : ℝ) + 1 / 2) ∈
        sphereTangentSpace (siderIndexCurve 3 p3 ((j : ℝ) + 1 / 2))) ∧
      (∀ j : Fin 4, siderIndexDeriv 4 p ((j : ℝ) + 1 / 2) ∈
        sphereTangentSpace (siderIndexCurve 4 p ((j : ℝ) + 1 / 2))) := by
  intro q a b c d p₁ p₂ p₃ p₄ p p3 p2
  obtain ⟨htp4, hns4_abs, _⟩ := sider4_euclideanFinThree_cap_witness
  have hns4 : ∀ t ∈ Icc (-1 : ℝ) 1, IsSiderNonsingular 4 p t := fun t ht ↦
    hns4_abs t (abs_le.2 ht)
  have htp3 : IsSiderTriplePositive p3 := htp4.left
  have hns3 : ∀ t ∈ Icc (-1 : ℝ) 1, IsSiderNonsingular 3 p3 t := fun t ht ↦ by
    have h4 := (hns4 ((3 / 4 : ℝ) * t) ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩).left
    have hparam : siderLeftParam 4 ((3 / 4 : ℝ) * t) = t := by
      rw [siderLeftParam_def]
      norm_num
      ring
    rwa [hparam] at h4
  have htp2 : IsSiderTriplePositive p2 := htp3.left
  have hns2 : ∀ t ∈ Icc (-1 : ℝ) 1, IsSiderNonsingular 2 p2 t := fun t ht ↦ by
    have h3 := (hns3 ((2 / 3 : ℝ) * t) ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩).left
    have hparam : siderLeftParam 3 ((2 / 3 : ℝ) * t) = t := by
      rw [siderLeftParam_def]
      norm_num
      ring
    rwa [hparam] at h3
  have hinj : Function.Injective p :=
    fin5_cap_injective (by norm_num [a]) (by norm_num [c]) (by norm_num [a, c])
      (by norm_num [b]) (by norm_num [d]) q p₁ p₂ p₃ p₄ rfl rfl rfl rfl rfl
  have hT : (2 : ℝ) ≠ 10 := by norm_num
  have h38 : ((5 : ℝ) - 2) / (10 - 2) = 3 / 8 := by norm_num
  have h38_mem : ((5 : ℝ) - 2) / (10 - 2) ∈ Icc (-1 : ℝ) 1 := by rw [h38]; norm_num
  have hns2_node : ∀ k : Fin 3, IsSiderNonsingular 2 p2 ((k : ℝ) / 2) := fun k ↦
    hns2 _ (node_div_mem_Icc (by omega) k)
  have hns3_node : ∀ k : Fin 4, IsSiderNonsingular 3 p3 ((k : ℝ) / 3) := fun k ↦
    hns3 _ (node_div_mem_Icc (by omega) k)
  have hns4_node : ∀ k : Fin 5, IsSiderNonsingular 4 p ((k : ℝ) / 4) := fun k ↦
    hns4 _ (node_div_mem_Icc (by omega) k)
  refine ⟨hinj, htp2, hns2, htp3, hns3, htp4, hns4,
    hasDerivAt_sider (hns2 _ (by norm_num)),
    hasDerivAt_sider (hns2 _ (by norm_num)),
    hasDerivAt_sider (hns3 _ (by norm_num)),
    hasDerivAt_sider (hns3 _ (by norm_num)),
    hasDerivAt_sider (hns4 _ (by norm_num)),
    hasDerivAt_sider (hns4 _ (by norm_num)),
    hasDerivAt_siderPhysicalCurve hT (hns2 _ h38_mem),
    hasDerivAt_siderPhysicalCurve hT (hns3 _ h38_mem),
    hasDerivAt_siderPhysicalCurve hT (hns4 _ h38_mem),
    siderDeriv3_one_third htp3 hns3_node,
    siderDeriv3_two_thirds htp3 hns3_node,
    siderDeriv4_half htp4 hns4_node,
    siderDeriv4_three_eighths p,
    fun t ht ↦ siderDeriv_mem_sphereTangentSpace (hns2 t ht),
    fun t ht ↦ siderDeriv_mem_sphereTangentSpace (hns3 t ht),
    fun t ht ↦ siderDeriv_mem_sphereTangentSpace (hns4 t ht),
    siderDeriv_node_mem_sphereTangentSpace (by omega) htp2 hns2_node,
    siderDeriv_node_mem_sphereTangentSpace (by omega) htp3 hns3_node,
    siderDeriv_node_mem_sphereTangentSpace (by omega) htp4 hns4_node,
    fun j ↦ by
      simpa only [siderIndexCurve_def] using
        siderIndexDeriv_middle_mem_sphereTangentSpace (hns2 _ (middle_div_mem_Icc (by omega) j)),
    fun j ↦ by
      simpa only [siderIndexCurve_def] using
        siderIndexDeriv_middle_mem_sphereTangentSpace (hns3 _ (middle_div_mem_Icc (by omega) j)),
    fun j ↦ by
      simpa only [siderIndexCurve_def] using
        siderIndexDeriv_middle_mem_sphereTangentSpace (hns4 _ (middle_div_mem_Icc (by omega) j))⟩

end Section8AndWitnesses

end Papers.arxiv_2606_13998.Sider
