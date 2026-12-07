module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, Wai Ming Chau, Young Kyu
   Lee, "SLERP-TVDRK (STVDRK) Methods for Ordinary Differential Equations on Spheres",
   arXiv:2410.10420, https://arxiv.org/abs/2410.10420, DOI:
   https://doi.org/10.1007/s10915-024-02702-2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2410_10420.ProjectedAndSlerpRK

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Geometric SLERP Stability and Lie-Group Comparisons for STVDRK Methods

Formalization of the geometric SLERP step-size conditions, the Figure 1(b) great-circle
mis-interpolation counterexample, and comparisons with Lie-group integrators under standard Lean
axioms:

1. **Geometric SLERP Stability Conditions**: co-hemisphericity of any three non-coplanar points,
   open-hemisphere preservation under `sphereSlerp`, SFE geodesic consistency (`h‖f‖ < π`),
   STVDRK2 and STVDRK3 geometric stability (`h‖f‖ < π/2`), and an explicit Figure 1(b)
   mis-interpolation witness for `h‖f‖ = 2π/3 > π/2`.
2. **Comparisons with Lie-Group Integrators**: Crouch–Grossman exponential evaluation count
   `s(s + 1)/2` versus `STVDRK2`/`STVDRK3`, and exact equivalence between Rodrigues / Lie-Euler
   rotation `exp(h hat(ω)) p` and `sphereExp p (h • (ω × p))` when `ω ⊥ p` on `S²`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2410_10420`:

* `inner_plane_normal_eq`, `exists_open_hemisphere_of_not_coplanar`,
  `inner_sphereSlerp_pos_of_pos`, `sfeStep_slerp_consistent`, `sphericalDist_sfeStep_eq`,
  `stvdrk2Step_geometric_stability`, `stvdrk2Step_fig1b_misinterpolation`,
  `stvdrk3Step_geometric_stability`: geometric SLERP stability and Figure 1(b) witness.
* `crouchGrossmanExpCount`, `crouchGrossmanExpCount_eq`, `hatMatrix`, `rodriguesRot`,
  `hasDerivAt_rodriguesRot`, `rodriguesRot_eq_sphereExp_of_inner_zero`,
  `rodriguesRot_eq_sfeStep_hatMatrix`: Lie-group comparisons.

## Source correspondence

* `leuchalee24_NoFormat.tex`:
  - Section 3.5: geometric SLERP
    step-size conditions (`h‖f‖ < π` for SFE, `h‖f‖ < π/2` for STVDRK2/STVDRK3), co-hemisphericity,
    and the Figure 1(b) great-circle mis-interpolation phenomenon.
  - Section 3.6: Crouch–Grossman exponential count `s(s + 1)/2` and Lie-Euler / Rodrigues
    comparison with `SFE`.
-/

public section

namespace Papers.arxiv_2410_10420

open scoped RealInnerProductSpace Matrix
open Metric

private lemma norm_sq_e3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp [sq]

private lemma norm_toLp3_eq_one (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [norm_sq_e3]; simpa using h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))]

private lemma toEuclideanLin_apply_coord (M : Matrix (Fin 3) (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    Matrix.toEuclideanLin M v i = (M *ᵥ v.ofLp) i := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma inner_e3_eq_dot (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

/-! ### 1. Geometric SLERP Stability Conditions -/

section GeometricSlerpStability

/-- Co-hemisphericity plane-normal identity in `ℝ³`: for `n = (q₁ - q₂) × (q₁ - p)`, the linear
functional `φ(x) = ⟪n, x⟫` takes the common value `⟪q₂ × p, q₁⟫` at all three points
`q₁`, `q₂`, and `p`. -/
theorem inner_plane_normal_eq (p q₁ q₂ : EuclideanSpace ℝ (Fin 3)) :
    let n : EuclideanSpace ℝ (Fin 3) := (q₁ - q₂).cross (q₁ - p)
    ⟪n, q₁⟫ = ⟪q₂.cross p, q₁⟫ ∧
      ⟪n, q₂⟫ = ⟪q₂.cross p, q₁⟫ ∧
      ⟪n, p⟫ = ⟪q₂.cross p, q₁⟫ := by
  intro n
  have hn : n = p.cross q₁ + q₁.cross q₂ + q₂.cross p := by
    have h1 : q₁ - q₂ = q₁ + (-1 : ℝ) • q₂ := by module
    have h2 : q₁ - p = q₁ + (-1 : ℝ) • p := by module
    rw [show n = (q₁ - q₂).cross (q₁ - p) from rfl, h1, h2,
      EuclideanSpace.cross_add_left, EuclideanSpace.cross_add_right,
      EuclideanSpace.cross_add_right, EuclideanSpace.cross_self,
      EuclideanSpace.cross_smul_left, EuclideanSpace.cross_smul_right,
      EuclideanSpace.cross_smul_left, EuclideanSpace.cross_smul_right,
      EuclideanSpace.cross_anticomm p q₁, EuclideanSpace.cross_anticomm q₁ q₂]
    module
  have hq1 : ⟪n, q₁⟫ = ⟪q₂.cross p, q₁⟫ := by
    rw [hn, inner_add_left, inner_add_left, real_inner_comm q₁ (p.cross q₁),
      EuclideanSpace.inner_cross_self, real_inner_comm q₁ (q₁.cross q₂),
      EuclideanSpace.inner_self_cross, zero_add, zero_add]
  have hq2 : ⟪n, q₂⟫ = ⟪q₂.cross p, q₁⟫ := by
    rw [hn, inner_add_left, inner_add_left, real_inner_comm q₂ (q₁.cross q₂),
      EuclideanSpace.inner_cross_self, real_inner_comm q₂ (q₂.cross p),
      EuclideanSpace.inner_self_cross, add_zero, add_zero, real_inner_comm q₂ (p.cross q₁),
      ← EuclideanSpace.tripleProd_def, EuclideanSpace.tripleProd_cyclic,
      EuclideanSpace.tripleProd_cyclic, EuclideanSpace.tripleProd_def, real_inner_comm]
  have hp : ⟪n, p⟫ = ⟪q₂.cross p, q₁⟫ := by
    rw [hn, inner_add_left, inner_add_left, real_inner_comm p (p.cross q₁),
      EuclideanSpace.inner_self_cross, real_inner_comm p (q₂.cross p),
      EuclideanSpace.inner_cross_self, zero_add, add_zero, real_inner_comm p (q₁.cross q₂),
      ← EuclideanSpace.tripleProd_def, EuclideanSpace.tripleProd_cyclic,
      EuclideanSpace.tripleProd_def, real_inner_comm]
  exact ⟨hq1, hq2, hp⟩

/-- Any three points `p, q₁, q₂ ∈ ℝ³` not coplanar with the origin (`⟪q₂ × p, q₁⟫ ≠ 0`) lie in a
common open hemisphere `{x | 0 < ⟪w, x⟫}` with `‖w‖ = 1`. -/
theorem exists_open_hemisphere_of_not_coplanar {p q₁ q₂ : EuclideanSpace ℝ (Fin 3)}
    (hnc : ⟪q₂.cross p, q₁⟫ ≠ 0) :
    ∃ w : EuclideanSpace ℝ (Fin 3), ‖w‖ = 1 ∧ 0 < ⟪w, p⟫ ∧ 0 < ⟪w, q₁⟫ ∧ 0 < ⟪w, q₂⟫ := by
  let n : EuclideanSpace ℝ (Fin 3) := (q₁ - q₂).cross (q₁ - p)
  have hvals := inner_plane_normal_eq p q₁ q₂
  have hn_ne : n ≠ 0 := by
    intro hn0
    have h0 : ⟪n, q₁⟫ = 0 := by rw [hn0, inner_zero_left]
    exact hnc (hvals.1.symm.trans h0)
  have hnorm_pos : 0 < ‖n‖ := norm_pos_iff.2 hn_ne
  rcases lt_or_gt_of_ne hnc with hneg | hpos
  · refine ⟨sphereProj (-n), norm_sphereProj (neg_ne_zero.2 hn_ne), ?_, ?_, ?_⟩
    · rw [sphereProj_def, norm_neg, real_inner_smul_left, inner_neg_left, hvals.2.2]
      exact mul_pos (inv_pos.2 hnorm_pos) (neg_pos.2 hneg)
    · rw [sphereProj_def, norm_neg, real_inner_smul_left, inner_neg_left, hvals.1]
      exact mul_pos (inv_pos.2 hnorm_pos) (neg_pos.2 hneg)
    · rw [sphereProj_def, norm_neg, real_inner_smul_left, inner_neg_left, hvals.2.1]
      exact mul_pos (inv_pos.2 hnorm_pos) (neg_pos.2 hneg)
  · refine ⟨sphereProj n, norm_sphereProj hn_ne, ?_, ?_, ?_⟩
    · rw [sphereProj_def, real_inner_smul_left, hvals.2.2]
      exact mul_pos (inv_pos.2 hnorm_pos) hpos
    · rw [sphereProj_def, real_inner_smul_left, hvals.1]
      exact mul_pos (inv_pos.2 hnorm_pos) hpos
    · rw [sphereProj_def, real_inner_smul_left, hvals.2.1]
      exact mul_pos (inv_pos.2 hnorm_pos) hpos

section GeneralSpaceSlerpStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Open-hemisphere preservation of `sphereSlerp`: if two non-antipodal unit vectors `p, q` both
lie in the open hemisphere `{x | 0 < ⟪w, x⟫}`, then `sphereSlerp p q t` stays in that open
hemisphere for all `t ∈ [0, 1]`. -/
theorem inner_sphereSlerp_pos_of_pos {p q w : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : ⟪p, q⟫ ≠ -1) (hwp : 0 < ⟪w, p⟫) (hwq : 0 < ⟪w, q⟫)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < ⟪w, sphereSlerp p q t⟫ := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simpa using hwp
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rwa [sphereSlerp_one hp hq hpq]
  rw [sphereSlerp_def]
  dsimp only
  set θ := InnerProductGeometry.angle p q
  split_ifs with hsin
  · exact hwp
  · have hθ0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg p q
    have hθpi : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi p q
    have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 fun h0 ↦ hsin (by rw [← h0, Real.sin_zero])
    have hθ_lt_pi : θ < Real.pi := lt_of_le_of_ne hθpi fun hpi ↦ hsin (by rw [hpi, Real.sin_pi])
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
    have h1t : 0 < 1 - t := sub_pos.2 ht1
    have hsin1 : 0 < Real.sin ((1 - t) * θ) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos h1t hθ_pos) (by nlinarith)
    have hsin2 : 0 < Real.sin (t * θ) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos ht0 hθ_pos) (by nlinarith)
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_pos (mul_pos (div_pos hsin1 hsin_pos) hwp) (mul_pos (div_pos hsin2 hsin_pos) hwq)

/-- `SFE` geometric SLERP consistency: if `h ≥ 0` and `h * ‖f p t‖ < π` for a unit vector `p` with
tangential velocity `⟪f p t, p⟫ = 0`, then `sphereSlerp p (sfeStep f h p t) s` agrees identically
with the geodesic `sphereExp p ((s * h) • f p t)`. -/
theorem sfeStep_slerp_consistent {f : E → ℝ → E} {p : E} (hp : ‖p‖ = 1)
    {t h : ℝ} (htan : ⟪f p t, p⟫ = 0) (hh : 0 ≤ h) (hbound : h * ‖f p t‖ < Real.pi) (s : ℝ) :
    sphereSlerp p (sfeStep f h p t) s = sphereExp p ((s * h) • f p t) := by
  have horth : ⟪p, h • f p t⟫ = 0 := by rw [real_inner_smul_right, real_inner_comm, htan, mul_zero]
  have hnorm : ‖h • f p t‖ < Real.pi := by
    rwa [norm_smul, Real.norm_of_nonneg hh]
  rw [sfeStep_def, sphereSlerp_exp_eq hp horth hnorm s, smul_smul]

/-- Exact intrinsic spherical distance traversed by a single `sfeStep` when `0 ≤ h` and
`h * ‖f p t‖ ≤ π`. -/
theorem sphericalDist_sfeStep_eq {f : E → ℝ → E} {p : sphere (0 : E) 1}
    {t h : ℝ} (htan : ⟪f (p : E) t, (p : E)⟫ = 0) (hh : 0 ≤ h)
    (hbound : h * ‖f (p : E) t‖ ≤ Real.pi) :
    sphericalDist 1 p ⟨sfeStep f h (p : E) t, sfeStep_mem_sphere p.2 htan h⟩ =
      h * ‖f (p : E) t‖ := by
  have hp : ‖(p : E)‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
  have horth : ⟪(p : E), h • f (p : E) t⟫ = 0 := by
    rw [real_inner_smul_right, real_inner_comm, htan, mul_zero]
  have hq : ‖sfeStep f h (p : E) t‖ = 1 := by
    rw [sfeStep_def]; exact norm_sphereExp hp horth
  have hnorm : ‖h • f (p : E) t‖ = h * ‖f (p : E) t‖ := by
    rw [norm_smul, Real.norm_of_nonneg hh]
  rw [sphericalDist_one]
  change InnerProductGeometry.angle (p : E) (sfeStep f h (p : E) t) = h * ‖f (p : E) t‖
  have hcos : Real.cos (InnerProductGeometry.angle (p : E) (sfeStep f h (p : E) t)) =
      Real.cos (h * ‖f (p : E) t‖) := by
    rw [InnerProductGeometry.cos_angle, hp, hq, mul_one, div_one, real_inner_comm, sfeStep_def,
      inner_sphereExp_self hp horth, hnorm]
  rw [← Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _), hcos,
    Real.arccos_cos (mul_nonneg hh (norm_nonneg _)) hbound]

private lemma neg_one_lt_inner_of_sphericalDist_lt_pi {p q : sphere (0 : E) 1}
    (h : sphericalDist 1 p q < Real.pi) : -1 < ⟪(p : E), (q : E)⟫ := by
  have hp : ‖(p : E)‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
  have hq : ‖(q : E)‖ = 1 := mem_sphere_zero_iff_norm.1 q.2
  rw [sphericalDist_one] at h
  have hcos : Real.cos (InnerProductGeometry.angle (p : E) (q : E)) = ⟪(p : E), (q : E)⟫ := by
    simpa [hp, hq] using InnerProductGeometry.cos_angle (p : E) (q : E)
  rw [← hcos, ← Real.cos_pi]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _) le_rfl h

/-- `STVDRK2` geometric SLERP stability under `h * ‖f‖ < π / 2`: the two `SFE` stages stay within
distance `π / 2` each, hence `sphericalDist 1 p q₂ < π` (so `p` and `q₂` are strictly
non-antipodal), `sphericalDist 1 p pNext = sphericalDist 1 p q₂ / 2 < π / 2`, and `pNext` remains
in every open hemisphere containing `p` and `q₂`. -/
theorem stvdrk2Step_geometric_stability {f : E → ℝ → E}
    (hf : ∀ x : E, ‖x‖ = 1 → ∀ τ : ℝ, ⟪f x τ, x⟫ = 0)
    {p : sphere (0 : E) 1} {h t : ℝ} (hh : 0 ≤ h)
    (h1 : h * ‖f (p : E) t‖ < Real.pi / 2)
    (h2 : h * ‖f (sfeStep f h (p : E) t) (t + h)‖ < Real.pi / 2) :
    let q₁ : sphere (0 : E) 1 :=
      ⟨sfeStep f h (p : E) t, sfeStep_mem_sphere p.2 (hf _ (mem_sphere_zero_iff_norm.1 p.2) t) h⟩
    let q₂ : sphere (0 : E) 1 :=
      ⟨sfeStep f h (q₁ : E) (t + h),
        sfeStep_mem_sphere q₁.2 (hf _ (mem_sphere_zero_iff_norm.1 q₁.2) (t + h)) h⟩
    let pNext : sphere (0 : E) 1 :=
      ⟨stvdrk2Step f h (p : E) t, stvdrk2Step_mem_sphere hf p.2 h t⟩
    sphericalDist 1 p q₁ < Real.pi / 2 ∧
      sphericalDist 1 q₁ q₂ < Real.pi / 2 ∧
      sphericalDist 1 p q₂ < Real.pi ∧
      -1 < ⟪(p : E), (q₂ : E)⟫ ∧
      sphericalDist 1 p pNext = sphericalDist 1 p q₂ / 2 ∧
      sphericalDist 1 p pNext < Real.pi / 2 ∧
      ∀ w : E, 0 < ⟪w, (p : E)⟫ → 0 < ⟪w, (q₂ : E)⟫ → 0 < ⟪w, (pNext : E)⟫ := by
  intro q₁ q₂ pNext
  have hd1 : sphericalDist 1 p q₁ = h * ‖f (p : E) t‖ :=
    sphericalDist_sfeStep_eq (hf _ (mem_sphere_zero_iff_norm.1 p.2) t) hh
      (by linarith [Real.pi_pos])
  have hd2 : sphericalDist 1 q₁ q₂ = h * ‖f (q₁ : E) (t + h)‖ :=
    sphericalDist_sfeStep_eq (hf _ (mem_sphere_zero_iff_norm.1 q₁.2) (t + h)) hh
      (by linarith [Real.pi_pos])
  have hlt1 : sphericalDist 1 p q₁ < Real.pi / 2 := hd1 ▸ h1
  have hlt2 : sphericalDist 1 q₁ q₂ < Real.pi / 2 := hd2 ▸ h2
  have htri : sphericalDist 1 p q₂ ≤ sphericalDist 1 p q₁ + sphericalDist 1 q₁ q₂ :=
    sphericalDist_triangle zero_le_one p q₁ q₂
  have hlt12 : sphericalDist 1 p q₂ < Real.pi := by linarith
  have hnonanti : -1 < ⟪(p : E), (q₂ : E)⟫ := neg_one_lt_inner_of_sphericalDist_lt_pi hlt12
  have hmid : sphericalDist 1 p pNext = sphericalDist 1 p q₂ / 2 := by
    have h := sphericalDist_sphereSlerp (p := p) (q := q₂) hnonanti.ne'
      (show (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num)
    simpa [pNext, stvdrk2Step_def, q₁, q₂, div_eq_inv_mul] using h
  refine ⟨hlt1, hlt2, hlt12, hnonanti, hmid, by linarith, fun w hwp hwq2 ↦ ?_⟩
  simpa [pNext, stvdrk2Step_def, q₁, q₂] using
    inner_sphereSlerp_pos_of_pos (mem_sphere_zero_iff_norm.1 p.2)
      (mem_sphere_zero_iff_norm.1 q₂.2) hnonanti.ne' hwp hwq2
      (show (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num)

/-- `STVDRK3` geometric SLERP stability under `h * ‖f‖ < π / 2`: the intermediate point `q₃` lies
within `π / 4` of `p`, so `q₄` lies within `3π / 4 < π` of `p`. Consequently both SLERP calls
(`q₃` and final `pNext`) have strictly non-antipodal endpoints and preserve open hemispheres. -/
theorem stvdrk3Step_geometric_stability {f : E → ℝ → E}
    (hf : ∀ x : E, ‖x‖ = 1 → ∀ τ : ℝ, ⟪f x τ, x⟫ = 0)
    {p : sphere (0 : E) 1} {h t : ℝ} (hh : 0 ≤ h)
    (h1 : h * ‖f (p : E) t‖ < Real.pi / 2)
    (h2 : h * ‖f (sfeStep f h (p : E) t) (t + h)‖ < Real.pi / 2)
    (h3 : h * ‖f (sphereSlerp (p : E) (sfeStep f h (sfeStep f h (p : E) t) (t + h)) (1 / 4))
      (t + h / 2)‖ < Real.pi / 2) :
    let q₁ : sphere (0 : E) 1 :=
      ⟨sfeStep f h (p : E) t, sfeStep_mem_sphere p.2 (hf _ (mem_sphere_zero_iff_norm.1 p.2) t) h⟩
    let q₂ : sphere (0 : E) 1 :=
      ⟨sfeStep f h (q₁ : E) (t + h),
        sfeStep_mem_sphere q₁.2 (hf _ (mem_sphere_zero_iff_norm.1 q₁.2) (t + h)) h⟩
    let q₃ : sphere (0 : E) 1 :=
      ⟨sphereSlerp (p : E) (q₂ : E) (1 / 4), sphereSlerp_mem_sphere p.2 q₂.2 (1 / 4)⟩
    let q₄ : sphere (0 : E) 1 :=
      ⟨sfeStep f h (q₃ : E) (t + h / 2),
        sfeStep_mem_sphere q₃.2 (hf _ (mem_sphere_zero_iff_norm.1 q₃.2) (t + h / 2)) h⟩
    let pNext : sphere (0 : E) 1 :=
      ⟨stvdrk3Step f h (p : E) t, stvdrk3Step_mem_sphere hf p.2 h t⟩
    sphericalDist 1 p q₂ < Real.pi ∧
      -1 < ⟪(p : E), (q₂ : E)⟫ ∧
      sphericalDist 1 p q₃ = (1 / 4) * sphericalDist 1 p q₂ ∧
      sphericalDist 1 p q₃ < Real.pi / 4 ∧
      sphericalDist 1 q₃ q₄ < Real.pi / 2 ∧
      sphericalDist 1 p q₄ < 3 * Real.pi / 4 ∧
      sphericalDist 1 p q₄ < Real.pi ∧
      -1 < ⟪(p : E), (q₄ : E)⟫ ∧
      sphericalDist 1 p pNext = (2 / 3) * sphericalDist 1 p q₄ ∧
      sphericalDist 1 p pNext < Real.pi / 2 ∧
      (∀ w : E, 0 < ⟪w, (p : E)⟫ → 0 < ⟪w, (q₂ : E)⟫ → 0 < ⟪w, (q₃ : E)⟫) ∧
      (∀ w : E, 0 < ⟪w, (p : E)⟫ → 0 < ⟪w, (q₄ : E)⟫ → 0 < ⟪w, (pNext : E)⟫) := by
  intro q₁ q₂ q₃ q₄ pNext
  have hd1 : sphericalDist 1 p q₁ = h * ‖f (p : E) t‖ :=
    sphericalDist_sfeStep_eq (hf _ (mem_sphere_zero_iff_norm.1 p.2) t) hh
      (by linarith [Real.pi_pos])
  have hd2 : sphericalDist 1 q₁ q₂ = h * ‖f (q₁ : E) (t + h)‖ :=
    sphericalDist_sfeStep_eq (hf _ (mem_sphere_zero_iff_norm.1 q₁.2) (t + h)) hh
      (by linarith [Real.pi_pos])
  have hlt12 : sphericalDist 1 p q₂ < Real.pi := by
    have htri := sphericalDist_triangle zero_le_one p q₁ q₂
    linarith
  have hna2 : -1 < ⟪(p : E), (q₂ : E)⟫ := neg_one_lt_inner_of_sphericalDist_lt_pi hlt12
  have hd3 : sphericalDist 1 p q₃ = (1 / 4) * sphericalDist 1 p q₂ :=
    sphericalDist_sphereSlerp (p := p) (q := q₂) hna2.ne'
      (show (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num)
  have hlt3 : sphericalDist 1 p q₃ < Real.pi / 4 := by linarith
  have hd34 : sphericalDist 1 q₃ q₄ = h * ‖f (q₃ : E) (t + h / 2)‖ :=
    sphericalDist_sfeStep_eq (hf _ (mem_sphere_zero_iff_norm.1 q₃.2) (t + h / 2)) hh
      (by linarith [Real.pi_pos])
  have hlt34 : sphericalDist 1 q₃ q₄ < Real.pi / 2 := hd34 ▸ h3
  have hlt4_34 : sphericalDist 1 p q₄ < 3 * Real.pi / 4 := by
    have htri := sphericalDist_triangle zero_le_one p q₃ q₄
    linarith
  have hlt4_pi : sphericalDist 1 p q₄ < Real.pi := by linarith [Real.pi_pos]
  have hna4 : -1 < ⟪(p : E), (q₄ : E)⟫ := neg_one_lt_inner_of_sphericalDist_lt_pi hlt4_pi
  have hdnext : sphericalDist 1 p pNext = (2 / 3) * sphericalDist 1 p q₄ := by
    have h := sphericalDist_sphereSlerp (p := p) (q := q₄) hna4.ne'
      (show (2 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num)
    simpa [pNext, stvdrk3Step_def, q₁, q₂, q₃, q₄] using h
  refine ⟨hlt12, hna2, hd3, hlt3, hlt34, hlt4_34, hlt4_pi, hna4, hdnext, by linarith, ?_, ?_⟩
  · intro w hwp hwq2
    exact inner_sphereSlerp_pos_of_pos (mem_sphere_zero_iff_norm.1 p.2)
      (mem_sphere_zero_iff_norm.1 q₂.2) hna2.ne' hwp hwq2
      (show (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num)
  · intro w hwp hwq4
    simpa [pNext, stvdrk3Step_def, q₁, q₂, q₃, q₄] using
      inner_sphereSlerp_pos_of_pos (mem_sphere_zero_iff_norm.1 p.2)
        (mem_sphere_zero_iff_norm.1 q₄.2) hna4.ne' hwp hwq4
        (show (2 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num)

end GeneralSpaceSlerpStability

/-- Explicit great-circle failure witness when `h * ‖f‖ > π / 2`: for unit-speed equatorial
rotation `f(x) = e₂ × x` at `p = (1, 0, 0)` with step `h = 2π / 3`, `q₁` reaches angle `2π / 3`
and `q₂` reaches angle `4π / 3`, so `stvdrk2Step f h p 0 = sphereSlerp p q₂ (1/2)` lands on `-q₁`
(angle `-π / 3`), antipodal to the expected travel midpoint `q₁` (angle `2π / 3`). -/
theorem stvdrk2Step_fig1b_misinterpolation :
    let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    let f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) := fun x _ ↦ e₂.cross x
    let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let h : ℝ := 2 * Real.pi / 3
    let q₁ : EuclideanSpace ℝ (Fin 3) := sfeStep f h p 0
    let q₂ : EuclideanSpace ℝ (Fin 3) := sfeStep f h q₁ h
    Real.pi / 2 < h * ‖f p 0‖ ∧
      q₁ = WithLp.toLp 2 ![-(1 / 2 : ℝ), Real.sqrt 3 / 2, 0] ∧
      q₂ = WithLp.toLp 2 ![-(1 / 2 : ℝ), -(Real.sqrt 3 / 2), 0] ∧
      stvdrk2Step f h p 0 = -q₁ ∧
      stvdrk2Step f h p 0 ≠ q₁ := by
  intro e₂ f p h q₁ q₂
  have hp_norm : ‖p‖ = 1 := norm_toLp3_eq_one 1 0 0 (by norm_num)
  have hfp : f p 0 = WithLp.toLp 2 ![0, 1, 0] := by
    ext i; fin_cases i <;>
      simp [f, e₂, p, EuclideanSpace.cross_def, cross_apply]
  have hfp_norm : ‖f p 0‖ = 1 := by rw [hfp]; exact norm_toLp3_eq_one 0 1 0 (by norm_num)
  have hh_pos : 0 < h := by positivity
  have hcos23 : Real.cos h = -(1 / 2 : ℝ) := by
    have heq : h = Real.pi - Real.pi / 3 := by dsimp only [h]; ring
    rw [heq, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin23 : Real.sin h = Real.sqrt 3 / 2 := by
    have heq : h = Real.pi - Real.pi / 3 := by dsimp only [h]; ring
    rw [heq, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hq₁_eq : q₁ = WithLp.toLp 2 ![-(1 / 2 : ℝ), Real.sqrt 3 / 2, 0] := by
    have hnorm_s : ‖h • f p 0‖ = h := by
      rw [norm_smul, Real.norm_of_nonneg hh_pos.le, hfp_norm, mul_one]
    have hq₁_def : q₁ = sphereExp p (h • f p 0) := sfeStep_def f h p 0
    rw [hq₁_def, sphereExp_def, hnorm_s, Real.sinc_of_ne_zero hh_pos.ne', hcos23, hsin23, hfp]
    ext i; fin_cases i
    · simp [p]
    · simp [p]; field_simp [hh_pos.ne']
    · simp [p]
  have hfq₁ : f q₁ h = WithLp.toLp 2 ![-(Real.sqrt 3 / 2), -(1 / 2 : ℝ), 0] := by
    rw [hq₁_eq]
    ext i; fin_cases i <;>
      simp [f, e₂, EuclideanSpace.cross_def, cross_apply]
  have hfq₁_norm : ‖f q₁ h‖ = 1 := by
    rw [hfq₁]
    refine norm_toLp3_eq_one _ _ _ ?_
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hq₂_eq : q₂ = WithLp.toLp 2 ![-(1 / 2 : ℝ), -(Real.sqrt 3 / 2), 0] := by
    have hnorm_s : ‖h • f q₁ h‖ = h := by
      rw [norm_smul, Real.norm_of_nonneg hh_pos.le, hfq₁_norm, mul_one]
    have hq₂_def : q₂ = sphereExp q₁ (h • f q₁ h) := sfeStep_def f h q₁ h
    rw [hq₂_def, sphereExp_def, hnorm_s, Real.sinc_of_ne_zero hh_pos.ne', hcos23, hsin23, hfq₁,
      hq₁_eq]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ext i; fin_cases i
    · simp
      field_simp [hh_pos.ne']
      nlinarith
    · simp
      field_simp [hh_pos.ne']
      ring
    · simp
  have hq₂_norm : ‖q₂‖ = 1 := by
    rw [hq₂_eq]
    refine norm_toLp3_eq_one _ _ _ ?_
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hinner_pq2 : ⟪p, q₂⟫ = -(1 / 2 : ℝ) := by
    rw [inner_e3_eq_dot, hq₂_eq]; simp [p]
  have hang : InnerProductGeometry.angle p q₂ = h := by
    have hcos := InnerProductGeometry.cos_angle p q₂
    rw [hinner_pq2, hp_norm, hq₂_norm, mul_one, div_one] at hcos
    rw [← Real.arccos_cos (InnerProductGeometry.angle_nonneg p q₂)
        (InnerProductGeometry.angle_le_pi p q₂), hcos, ← hcos23,
      Real.arccos_cos hh_pos.le (by dsimp only [h]; linarith [Real.pi_pos])]
  have hsin_ne : Real.sin (InnerProductGeometry.angle p q₂) ≠ 0 := by
    rw [hang, hsin23]; positivity
  have hstep : stvdrk2Step f h p 0 = -q₁ := by
    have h0h : (0 : ℝ) + h = h := zero_add h
    rw [stvdrk2Step_def]; dsimp only
    rw [h0h]
    change sphereSlerp p q₂ (1 / 2) = -q₁
    rw [sphereSlerp_of_sin_ne_zero hsin_ne (1 / 2), hang, hsin23]
    have hhalf1 : (1 - (1 / 2 : ℝ)) * h = Real.pi / 3 := by dsimp only [h]; ring
    have hhalf2 : (1 / 2 : ℝ) * h = Real.pi / 3 := by dsimp only [h]; ring
    rw [hhalf1, hhalf2, Real.sin_pi_div_three, div_self (by positivity), one_smul, one_smul,
      hq₂_eq, hq₁_eq]
    ext i; fin_cases i <;> simp [p]; norm_num
  have hne : stvdrk2Step f h p 0 ≠ q₁ := by
    rw [hstep, hq₁_eq]
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
    simp at h0
    norm_num at h0
  exact ⟨by rw [hfp_norm, mul_one]; dsimp only [h]; linarith [Real.pi_pos],
    hq₁_eq, hq₂_eq, hstep, hne⟩

end GeometricSlerpStability

/-! ### 2. Comparisons with Lie-Group Integrators -/

section LieGroupComparison

/-- Maximum number of matrix-exponential evaluations in an explicit `s`-stage Crouch–Grossman
method (`∑ i ∈ range s, (i + 1)`). -/
def crouchGrossmanExpCount (s : ℕ) : ℕ :=
  ∑ i ∈ Finset.range s, (i + 1)

/-- Definitional unfolding of `crouchGrossmanExpCount`. -/
theorem crouchGrossmanExpCount_def (s : ℕ) :
    crouchGrossmanExpCount s = ∑ i ∈ Finset.range s, (i + 1) := by rfl

/-- Closed-form identity `2 * crouchGrossmanExpCount s = s * (s + 1)`. -/
theorem two_mul_crouchGrossmanExpCount (s : ℕ) :
    2 * crouchGrossmanExpCount s = s * (s + 1) := by
  induction s with
  | zero => simp [crouchGrossmanExpCount_def]
  | succ k ih =>
    rw [crouchGrossmanExpCount_def, Finset.sum_range_succ, mul_add]
    rw [← crouchGrossmanExpCount_def, ih]
    ring

/-- Closed-form Crouch–Grossman exponential evaluation bound `s * (s + 1) / 2`. -/
theorem crouchGrossmanExpCount_eq (s : ℕ) :
    crouchGrossmanExpCount s = s * (s + 1) / 2 := by
  have h := two_mul_crouchGrossmanExpCount s
  omega

/-- Concrete comparison values for `s = 2` (`3` vs `STVDRK2`'s `2`) and `s = 3` (`6` vs
`STVDRK3`'s `3`). -/
theorem crouchGrossmanExpCount_two_three :
    crouchGrossmanExpCount 2 = 3 ∧ crouchGrossmanExpCount 3 = 6 := by
  rw [crouchGrossmanExpCount_eq, crouchGrossmanExpCount_eq]; norm_num

/-- Skew-symmetric hat matrix `hat(ω) ∈ so(3)` representing `v ↦ ω × v`. -/
noncomputable def hatMatrix (ω : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -ω 2, ω 1; ω 2, 0, -ω 0; -ω 1, ω 0, 0]

/-- Definitional unfolding of `hatMatrix`. -/
theorem hatMatrix_def (ω : EuclideanSpace ℝ (Fin 3)) :
    hatMatrix ω = !![0, -ω 2, ω 1; ω 2, 0, -ω 0; -ω 1, ω 0, 0] := by rfl

/-- `hatMatrix ω` is skew-symmetric for every `ω ∈ ℝ³`. -/
theorem hatMatrix_transpose (ω : EuclideanSpace ℝ (Fin 3)) :
    (hatMatrix ω)ᵀ = -hatMatrix ω := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hatMatrix_def]

/-- `hatMatrix ω` acts on `ℝ³` as the cross product `v ↦ ω × v`. -/
theorem toEuclideanLin_hatMatrix (ω v : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin (hatMatrix ω) v = ω.cross v := by
  ext i
  fin_cases i <;>
    simp [hatMatrix_def, toEuclideanLin_apply_coord, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      EuclideanSpace.cross_def, cross_apply] <;> ring

/-- Rodrigues rotation formula `exp(h hat(ω)) p` for rotation around axis `ω` by angle `h ‖ω‖`. -/
noncomputable def rodriguesRot (ω : EuclideanSpace ℝ (Fin 3)) (h : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let ωHat := sphereProj ω
  Real.cos (h * ‖ω‖) • p +
    (1 - Real.cos (h * ‖ω‖)) • (⟪ωHat, p⟫ • ωHat) +
    Real.sin (h * ‖ω‖) • ωHat.cross p

/-- Definitional unfolding of `rodriguesRot`. -/
theorem rodriguesRot_def (ω : EuclideanSpace ℝ (Fin 3)) (h : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    rodriguesRot ω h p =
      let ωHat := sphereProj ω
      Real.cos (h * ‖ω‖) • p +
        (1 - Real.cos (h * ‖ω‖)) • (⟪ωHat, p⟫ • ωHat) +
        Real.sin (h * ‖ω‖) • ωHat.cross p := by rfl

@[simp, grind =] theorem rodriguesRot_zero (ω p : EuclideanSpace ℝ (Fin 3)) :
    rodriguesRot ω 0 p = p := by
  simp [rodriguesRot_def]

/-- `t ↦ rodriguesRot ω t p` solves the Lie-algebra linear ODE `γ'(t) = hatMatrix ω * γ(t)`,
confirming that `rodriguesRot ω h p` is the exact Lie-Euler exponential action `exp(h hat(ω)) p`. -/
theorem hasDerivAt_rodriguesRot (ω p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun s ↦ rodriguesRot ω s p)
      (Matrix.toEuclideanLin (hatMatrix ω) (rodriguesRot ω t p)) t := by
  by_cases hω : ω = 0
  · subst hω
    have hconst : (fun s : ℝ ↦ rodriguesRot 0 s p) = fun _ ↦ p := funext fun s ↦ by
      simp [rodriguesRot_def]
    have hval : rodriguesRot 0 t p = p := congrFun hconst t
    rw [hconst, hval, toEuclideanLin_hatMatrix]
    have hcross0 : (0 : EuclideanSpace ℝ (Fin 3)).cross p = 0 := by
      ext i; fin_cases i <;> simp [EuclideanSpace.cross_def]
    rw [hcross0]
    exact hasDerivAt_const t p
  · set ωHat := sphereProj ω with hωHat_def
    have hωHat_norm : ‖ωHat‖ = 1 := norm_sphereProj hω
    have hω_eq : ω = ‖ω‖ • ωHat := by
      rw [hωHat_def, sphereProj_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hω), one_smul]
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ‖ω‖) ‖ω‖ t := by
      simpa using (hasDerivAt_id t).mul_const ‖ω‖
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (s * ‖ω‖))
        (-Real.sin (t * ‖ω‖) * ‖ω‖) t := hlin.cos
    have h1cos : HasDerivAt (fun s : ℝ ↦ 1 - Real.cos (s * ‖ω‖))
        (Real.sin (t * ‖ω‖) * ‖ω‖) t := by
      have hsub := (hasDerivAt_const t (1 : ℝ)).sub hcos
      have hfun : (fun s : ℝ ↦ 1 - Real.cos (s * ‖ω‖)) =
          (fun _ : ℝ ↦ (1 : ℝ)) - fun s : ℝ ↦ Real.cos (s * ‖ω‖) := rfl
      rw [hfun]
      convert hsub using 1
      ring
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (s * ‖ω‖))
        (Real.cos (t * ‖ω‖) * ‖ω‖) t := hlin.sin
    have htot := ((hcos.smul_const p).add (h1cos.smul_const (⟪ωHat, p⟫ • ωHat))).add
      (hsin.smul_const (ωHat.cross p))
    have htot' : HasDerivAt (fun s : ℝ ↦ rodriguesRot ω s p)
        ((-Real.sin (t * ‖ω‖) * ‖ω‖) • p +
          (Real.sin (t * ‖ω‖) * ‖ω‖) • (⟪ωHat, p⟫ • ωHat) +
          (Real.cos (t * ‖ω‖) * ‖ω‖) • ωHat.cross p) t :=
      htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        simp [rodriguesRot_def, hωHat_def])
    convert htot' using 1
    rw [toEuclideanLin_hatMatrix, rodriguesRot_def]
    dsimp only
    rw [← hωHat_def]
    conv_lhs => arg 1; rw [hω_eq]
    rw [EuclideanSpace.cross_smul_left, EuclideanSpace.cross_add_right,
      EuclideanSpace.cross_add_right, EuclideanSpace.cross_smul_right,
      EuclideanSpace.cross_smul_right, EuclideanSpace.cross_smul_right,
      EuclideanSpace.cross_smul_right, EuclideanSpace.cross_self, smul_zero, smul_zero, add_zero,
      EuclideanSpace.cross_cross_right, real_inner_self_eq_norm_sq, hωHat_norm, one_pow, one_smul]
    module

/-- Equivalence between Rodrigues / Lie-Euler rotation and the spherical exponential map on `S²`:
when `‖p‖ = 1` and `ω ⊥ p`, `rodriguesRot ω h p = sphereExp p (h • (ω × p))` for every `h : ℝ`. -/
theorem rodriguesRot_eq_sphereExp_of_inner_zero {ω p : EuclideanSpace ℝ (Fin 3)}
    (hp : ‖p‖ = 1) (hωp : ⟪ω, p⟫ = 0) (h : ℝ) :
    rodriguesRot ω h p = sphereExp p (h • ω.cross p) := by
  by_cases hω : ω = 0
  · subst hω
    have hcross0 : (0 : EuclideanSpace ℝ (Fin 3)).cross p = 0 := by
      ext i; fin_cases i <;> simp [EuclideanSpace.cross_def]
    simp [rodriguesRot_def, hcross0]
  · have hω_pos : 0 < ‖ω‖ := norm_pos_iff.2 hω
    have hcross_norm : ‖ω.cross p‖ = ‖ω‖ := by
      have hsq : ‖ω.cross p‖ ^ 2 = ‖ω‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_cross, hp, hωp]; ring
      nlinarith [norm_nonneg (ω.cross p), norm_nonneg ω]
    have hωHat_p : ⟪sphereProj ω, p⟫ = 0 := by
      rw [sphereProj_def, real_inner_smul_left, hωp, mul_zero]
    rw [rodriguesRot_def]
    dsimp only
    rw [hωHat_p, zero_smul, smul_zero, add_zero, sphereExp_smul_eq, hcross_norm]
    congr 1
    rw [sphereProj_def, EuclideanSpace.cross_smul_left, smul_smul]
    congr 1
    by_cases hh : h = 0
    · simp [hh]
    · rw [Real.sinc_of_ne_zero (mul_ne_zero hh hω_pos.ne')]
      field_simp [hh, hω_pos.ne']

/-- Lie-Euler vs `SFE` equivalence on `S²`: for a skew-symmetric generator `hatMatrix ω` with
`ω ⊥ p` at `‖p‖ = 1`, one Lie-Euler step `rodriguesRot ω h p` coincides with `sfeStep`. -/
theorem rodriguesRot_eq_sfeStep_hatMatrix {ω p : EuclideanSpace ℝ (Fin 3)}
    (hp : ‖p‖ = 1) (hωp : ⟪ω, p⟫ = 0) (h t : ℝ) :
    rodriguesRot ω h p =
      sfeStep (fun x _ ↦ Matrix.toEuclideanLin (hatMatrix ω) x) h p t := by
  rw [sfeStep_def, toEuclideanLin_hatMatrix, rodriguesRot_eq_sphereExp_of_inner_zero hp hωp h]

end LieGroupComparison

end Papers.arxiv_2410_10420
