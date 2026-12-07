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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2410_10420.ProjectedAndSlerpRK

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Local Norm Accuracy, SFE Local Error Order, and Appendix A Analysis

Formalization of Section 3.4 and Appendix A under standard Lean axioms:

1. **Norm Accuracy**: exact `‖feStep f h p t‖ = √(1 + h^2 ‖f p t‖^2)`, `O(h^2)` drift, and exact
   unit-norm preservation for `sfeStep`, `stvdrk2Step`, and `stvdrk3Step`.
2. **FE vs SFE Comparison** (Proposition 1): closed-form `cos`/`sinc`/`sin` decomposition of
   `feStep f h p t - sfeStep f h p t`, explicit bound, and `O(h^2)` estimate.
3. **SFE Local Error** (Theorem 1): `‖x - sphereProj x‖ = |‖x‖ - 1|`,
   `‖sphereProj x - y‖ ≤ 2 ‖x - y‖`, `O(h^2)` error for `pfeStep`, and the three-term triangle
   inequality proof of `‖sfeStep f h p t - p* h‖ = O(h^2)`.
4. **Appendix A (`TVDRK2` `O(h^4)` Norm Accuracy) and Sign Erratum**: general-dimension identity
   `‖tvdrk2Step f h p t‖^2 = 1 + (h^2 / 4) ‖a - b‖^2`, `O(h^4)` norm accuracy (direct and via
   `velExt`), planar Figure 10(a) construction, sharp `O(h^6)` Taylor expansion, and disproof of
   the negative-sign fourth-order coefficient at `a = b = 1`.

## Source correspondence & errata

* `leuchalee24_NoFormat.tex`: Section 3.4 (`\label{SubSec:Accuracy}`,
  Proposition 1 `\label{Prop:pFEpSFE}`, Theorem 1 `\label{Thm:SFE}`) and Appendix A
  (`\label{Fig:TVDRK2_2}`(a)).
* Line 544 writes `√(1 + h^2)` omitting `‖s₀‖^2` (exact iff `h = 0 ∨ ‖s₀‖ = 1`;
  `norm_feStep_eq_sqrt_one_add_sq_iff`, `norm_feStep_paper_formula_false`).
* Line 1031 writes `-(1/128)((a - b)^4 + 16 a^3 b) h^4`; the true term is
  `+(1/128)(16 a^3 b - (a - b)^4) h^4` (`appendixA_norm_h4_coeff_sign_erratum`).
-/

public section

namespace Papers.arxiv_2410_10420

open scoped RealInnerProductSpace
open Asymptotics Filter Metric Topology

/-! ### Elementary analytic helpers -/

private lemma abs_sub_one_le_of_sq_eq_one_add {r d : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hsq : r ^ 2 = 1 + d) : |r - 1| ≤ d / 2 := by
  have hr1 : 1 ≤ r := by nlinarith
  rw [abs_of_nonneg (sub_nonneg.2 hr1)]; nlinarith

private lemma one_sub_cos_le_half_sq (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have hc := Real.cos_two_mul (x / 2); have hsq := Real.cos_sq_add_sin_sq (x / 2)
  rw [show 2 * (x / 2) = x by ring] at hc
  have hle : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  linarith

private lemma abs_sub_sin_le_cube_div_six (x : ℝ) : |x - Real.sin x| ≤ |x| ^ 3 / 6 := by
  suffices hpos : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t ∧ t - Real.sin t ≤ t ^ 3 / 6 by
    rcases le_total 0 x with hx | hx
    · have ⟨h1, h2⟩ := hpos x hx; rw [abs_of_nonneg h1, abs_of_nonneg hx]; exact h2
    · have ⟨h1, h2⟩ := hpos (-x) (neg_nonneg.2 hx)
      rw [show x - Real.sin x = -((-x) - Real.sin (-x)) by rw [Real.sin_neg]; ring,
        abs_neg, abs_of_nonneg h1, abs_of_nonpos hx]; exact h2
  intro t ht
  refine ⟨sub_nonneg.2 (Real.sin_le ht), ?_⟩
  let g : ℝ → ℝ := fun u ↦ u ^ 3 / 6 - (u - Real.sin u)
  have hdg : ∀ u : ℝ, HasDerivAt g (u ^ 2 / 2 - (1 - Real.cos u)) u := fun u ↦
    (by convert (hasDerivAt_pow 3 u).div_const (6 : ℝ) using 1; ring :
      HasDerivAt (fun u : ℝ ↦ u ^ 3 / 6) (u ^ 2 / 2) u).sub
      ((hasDerivAt_id u).sub (Real.hasDerivAt_sin u))
  have hg0 := monotone_of_deriv_nonneg (fun u ↦ (hdg u).differentiableAt)
    (fun u ↦ by rw [(hdg u).deriv]; linarith [one_sub_cos_le_half_sq u]) ht
  simp only [g, zero_pow (by norm_num : 3 ≠ 0), zero_div, Real.sin_zero, sub_self] at hg0; linarith

private lemma abs_one_sub_sinc_le (x : ℝ) : |1 - Real.sinc x| ≤ x ^ 2 / 6 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [Real.sinc_of_ne_zero hx, show 1 - Real.sin x / x = (x - Real.sin x) / x by field_simp [hx],
      abs_div, div_le_iff₀ (abs_pos.2 hx), ← sq_abs x]
    linarith [abs_sub_sin_le_cube_div_six x]

private lemma sinc_abs (x : ℝ) : Real.sinc |x| = Real.sinc x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx]
    rcases eq_or_ne x 0 with rfl | hne
    · simp
    · rw [Real.sinc_of_ne_zero (neg_ne_zero.2 hne), Real.sinc_of_ne_zero hne, Real.sin_neg,
        neg_div_neg_eq]

private lemma inv_sqrt_one_add_sub_linear_bound {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |1 / Real.sqrt (1 + u) - (1 - u / 2)| ≤ u ^ 2 := by
  set s := Real.sqrt (1 + u)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs1 : 1 ≤ s := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hs_sq : s ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  have hden : 1 ≤ s * (1 + (1 - u / 2) * s) := by nlinarith
  have hprod : (1 / s - (1 - u / 2)) * (s * (1 + (1 - u / 2) * s)) = u ^ 2 * (3 / 4 - u / 4) := by
    have : (1 / s - (1 - u / 2)) * (s * (1 + (1 - u / 2) * s)) =
        1 - (1 - u / 2) ^ 2 * s ^ 2 := by field_simp [hs_pos.ne']; ring
    rw [this, hs_sq]; ring
  rw [abs_of_nonneg (by nlinarith [sq_nonneg u])]; nlinarith [sq_nonneg u]

/-! ### 1. Norm Accuracy of FE, SFE, STVDRK2, and STVDRK3 -/

section NormAccuracy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact squared Euclidean norm of one Forward Euler step `feStep f h p t` from a unit vector
`p` with tangent velocity `⟪p, f p t⟫ = 0`. -/
theorem norm_feStep_sq {f : E → ℝ → E} {p : E} (hp : ‖p‖ = 1) {t : ℝ} (htan : ⟪p, f p t⟫ = 0)
    (h : ℝ) : ‖feStep f h p t‖ ^ 2 = 1 + h ^ 2 * ‖f p t‖ ^ 2 := by
  rw [feStep_def, norm_add_sq_real, hp, one_pow, real_inner_smul_right, htan, mul_zero, mul_zero,
    add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Exact Euclidean norm `‖feStep f h p t‖ = √(1 + h^2 ‖f p t‖^2)` from a unit vector `p` with
orthogonal velocity `⟪p, f p t⟫ = 0`. -/
theorem norm_feStep_eq_sqrt {f : E → ℝ → E} {p : E} (hp : ‖p‖ = 1) {t : ℝ}
    (htan : ⟪p, f p t⟫ = 0) (h : ℝ) :
    ‖feStep f h p t‖ = Real.sqrt (1 + h ^ 2 * ‖f p t‖ ^ 2) := by
  have hsq := norm_feStep_sq hp htan h
  have hrt := Real.sq_sqrt (by positivity : 0 ≤ 1 + h ^ 2 * ‖f p t‖ ^ 2)
  nlinarith [norm_nonneg (feStep f h p t), Real.sqrt_nonneg (1 + h ^ 2 * ‖f p t‖ ^ 2)]

/-- Unit-speed specialization of `norm_feStep_eq_sqrt`: when `‖f p t‖ = 1`,
`‖feStep f h p t‖ = √(1 + h^2)`. -/
theorem norm_feStep_eq_sqrt_of_unit_vel {f : E → ℝ → E} {p : E} (hp : ‖p‖ = 1) {t : ℝ}
    (htan : ⟪p, f p t⟫ = 0) (hvel : ‖f p t‖ = 1) (h : ℝ) :
    ‖feStep f h p t‖ = Real.sqrt (1 + h ^ 2) := by
  rw [norm_feStep_eq_sqrt hp htan h, hvel, one_pow, mul_one]

/-- Exact characterization of when the displayed Section 3.4 formula
`‖feStep f h p t‖ = √(1 + h^2)` holds: precisely when `h = 0` or `‖f p t‖ = 1`. -/
theorem norm_feStep_eq_sqrt_one_add_sq_iff {f : E → ℝ → E} {p : E} (hp : ‖p‖ = 1) {t : ℝ}
    (htan : ⟪p, f p t⟫ = 0) (h : ℝ) :
    ‖feStep f h p t‖ = Real.sqrt (1 + h ^ 2) ↔ h = 0 ∨ ‖f p t‖ = 1 := by
  rw [norm_feStep_eq_sqrt hp htan h, Real.sqrt_inj (by positivity) (by positivity)]
  constructor
  · intro heq
    have hmul : h ^ 2 * (‖f p t‖ ^ 2 - 1) = 0 := by linarith
    rcases mul_eq_zero.1 hmul with hh | hv
    · exact Or.inl (sq_eq_zero_iff.1 hh)
    · exact Or.inr (by nlinarith [norm_nonneg (f p t)])
  · rintro (rfl | hvel)
    · ring
    · rw [hvel]; ring

/-- Counterexample disproving the literal Section 3.4 display `‖p^FE‖ = √(1 + h^2)` on `S²`:
for the autonomous, globally `2`-Lipschitz tangential velocity field
`f (x, y, z) _ = (-2y, 2x, 0)` on `S²` and unit vector `p = (1, 0, 0)`, one has `f p t ≠ 0`
(`‖f p t‖ = 2 ≠ 1`), so `‖feStep f h p t‖ = √(1 + 4 h^2) ≠ √(1 + h^2)` for every nonzero
step size `h ≠ 0`. -/
theorem norm_feStep_paper_formula_false :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
      (p : EuclideanSpace ℝ (Fin 3)),
      p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      (∀ x τ₁ τ₂, f x τ₁ = f x τ₂) ∧
      (∃ K : NNReal, LipschitzWith K (fun x ↦ f x 0)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 → ∀ τ : ℝ, ⟪x, f x τ⟫ = 0) ∧
      (∀ τ : ℝ, f p τ ≠ 0) ∧
      ∀ h t : ℝ, h ≠ 0 → ‖feStep f h p t‖ ≠ Real.sqrt (1 + h ^ 2) := by
  let f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun x _ ↦ WithLp.toLp 2 ![-2 * x 1, 2 * x 0, 0]
  let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have hp : ‖p‖ = 1 := by
    have hsq : ‖p‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      simp [p]
    nlinarith [norm_nonneg p]
  have hlip : LipschitzWith 2 (fun x ↦ f x 0) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have h1 : ‖f x 0 - f y 0‖ ^ 2 =
        4 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      simp [f]; ring
    have h2 : ‖x - y‖ ^ 2 =
        (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      simp [sq]
    have hsq : ‖f x 0 - f y 0‖ ^ 2 ≤ (2 * ‖x - y‖) ^ 2 := by
      nlinarith [sq_nonneg (x 2 - y 2)]
    norm_cast; nlinarith [norm_nonneg (f x 0 - f y 0), norm_nonneg (x - y)]
  have htan : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 → ∀ τ : ℝ, ⟪x, f x τ⟫ = 0 := by
    intro x _ _
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [f]; ring
  have hvel : ∀ τ : ℝ, ‖f p τ‖ = 2 := by
    intro τ
    have hsq : ‖f p τ‖ ^ 2 = 4 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      simp [f, p]; norm_num
    nlinarith [norm_nonneg (f p τ)]
  refine ⟨f, p, mem_sphere_zero_iff_norm.2 hp, fun _ _ _ ↦ rfl, ⟨2, hlip⟩, htan,
    fun τ h0 ↦ by have := hvel τ; rw [h0, norm_zero] at this; norm_num at this,
    fun h t hh heq ↦ ?_⟩
  rcases (norm_feStep_eq_sqrt_one_add_sq_iff hp (htan p hp t) h).1 heq with rfl | h1
  · exact hh rfl
  · linarith [hvel t]

/-- Quantitative quadratic bound on the norm drift of one Forward Euler step. -/
theorem abs_norm_feStep_sub_one_le {f : E → ℝ → E} {p : E} (hp : ‖p‖ = 1) {t : ℝ}
    (htan : ⟪p, f p t⟫ = 0) (h : ℝ) :
    |‖feStep f h p t‖ - 1| ≤ (1 / 2) * ‖f p t‖ ^ 2 * h ^ 2 := by
  linarith [abs_sub_one_le_of_sq_eq_one_add (norm_nonneg _) (by positivity)
    (norm_feStep_sq hp htan h)]

/-- Local `O(h^2)` norm accuracy of Forward Euler on the unit sphere. -/
theorem norm_feStep_sub_one_isBigO {f : E → ℝ → E} {p : E} (hp : ‖p‖ = 1) {t : ℝ}
    (htan : ⟪p, f p t⟫ = 0) :
    (fun h : ℝ ↦ ‖feStep f h p t‖ - 1) =O[nhds 0] (fun h : ℝ ↦ h ^ 2) := by
  refine IsBigO.of_bound ((1 / 2) * ‖f p t‖ ^ 2) (Eventually.of_forall fun h ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
  exact abs_norm_feStep_sub_one_le hp htan h

/-- Exact unit-norm preservation of Spherical Forward Euler (`SFE`). -/
theorem norm_sfeStep_eq_one {f : E → ℝ → E} {p : E} (hp : ‖p‖ = 1) {t : ℝ}
    (htan : ⟪p, f p t⟫ = 0) (h : ℝ) : ‖sfeStep f h p t‖ = 1 :=
  mem_sphere_zero_iff_norm.1 (sfeStep_mem_sphere (mem_sphere_zero_iff_norm.2 hp)
    (by rwa [real_inner_comm]) h)

/-- Exact unit-norm preservation of `STVDRK2` for tangential vector fields on the unit sphere. -/
theorem norm_stvdrk2Step_eq_one {f : E → ℝ → E}
    (hf : ∀ x : E, ‖x‖ = 1 → ∀ τ : ℝ, ⟪f x τ, x⟫ = 0) {p : E} (hp : ‖p‖ = 1) (h t : ℝ) :
    ‖stvdrk2Step f h p t‖ = 1 :=
  mem_sphere_zero_iff_norm.1 (stvdrk2Step_mem_sphere hf (mem_sphere_zero_iff_norm.2 hp) h t)

/-- Exact unit-norm preservation of `STVDRK3` for tangential vector fields on the unit sphere. -/
theorem norm_stvdrk3Step_eq_one {f : E → ℝ → E}
    (hf : ∀ x : E, ‖x‖ = 1 → ∀ τ : ℝ, ⟪f x τ, x⟫ = 0) {p : E} (hp : ‖p‖ = 1) (h t : ℝ) :
    ‖stvdrk3Step f h p t‖ = 1 :=
  mem_sphere_zero_iff_norm.1 (stvdrk3Step_mem_sphere hf (mem_sphere_zero_iff_norm.2 hp) h t)

end NormAccuracy

/-! ### 2. Comparison of FE and SFE (`‖p^FE - p^SFE‖ = O(h^2)`) -/

section FeVsSfe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Closed-form decomposition of `feStep f h p t - sfeStep f h p t` using `cos` and `sinc`. -/
theorem feStep_sub_sfeStep_eq (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) :
    feStep f h p t - sfeStep f h p t =
      (1 - Real.cos (h * ‖f p t‖)) • p + (h - h * Real.sinc (h * ‖f p t‖)) • f p t := by
  have hnorm : ‖h • f p t‖ = |h * ‖f p t‖| := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
  rw [feStep_def, sfeStep_def, sphereExp_def, hnorm, Real.cos_abs, sinc_abs, smul_smul]; module

/-- Closed-form decomposition of `feStep f h p t - sfeStep f h p t` in terms of `sin` when
`f p t ≠ 0`. -/
theorem feStep_sub_sfeStep_eq_of_ne_zero {f : E → ℝ → E} {p : E} {t : ℝ} (hvel : f p t ≠ 0)
    (h : ℝ) :
    feStep f h p t - sfeStep f h p t =
      (1 - Real.cos (h * ‖f p t‖)) • p +
        (h - Real.sin (h * ‖f p t‖) / ‖f p t‖) • f p t := by
  rw [feStep_sub_sfeStep_eq]
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · have hnv : ‖f p t‖ ≠ 0 := norm_ne_zero_iff.2 hvel
    rw [Real.sinc_of_ne_zero (mul_ne_zero hh hnv)]; congr 2; field_simp [hh, hnv]

/-- Quantitative bound on `‖feStep f h p t - sfeStep f h p t‖` valid for all step sizes `h`. -/
theorem norm_feStep_sub_sfeStep_le (f : E → ℝ → E) {p : E} (hp : ‖p‖ = 1) (h t : ℝ) :
    ‖feStep f h p t - sfeStep f h p t‖ ≤
      (1 / 2) * ‖f p t‖ ^ 2 * h ^ 2 + (1 / 6) * ‖f p t‖ ^ 3 * |h| ^ 3 := by
  rw [feStep_sub_sfeStep_eq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, hp, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [Real.cos_le_one (h * ‖f p t‖)])]
    linarith [one_sub_cos_le_half_sq (h * ‖f p t‖)]
  · rw [show h - h * Real.sinc (h * ‖f p t‖) = h * (1 - Real.sinc (h * ‖f p t‖)) by ring,
      norm_smul, Real.norm_eq_abs, abs_mul]
    have h2 : |h| * |1 - Real.sinc (h * ‖f p t‖)| * ‖f p t‖ ≤
        |h| * ((h * ‖f p t‖) ^ 2 / 6) * ‖f p t‖ := by
      have := abs_one_sub_sinc_le (h * ‖f p t‖); gcongr
    have hcube : |h| * h ^ 2 = |h| ^ 3 := by rw [← sq_abs h]; ring
    linarith [show |h| * ((h * ‖f p t‖) ^ 2 / 6) * ‖f p t‖ = (1 / 6) * ‖f p t‖ ^ 3 * |h| ^ 3 by
      rw [← hcube]; ring]

/-- Quadratic bound on `‖feStep f h p t - sfeStep f h p t‖` for `|h| ≤ 1`. -/
theorem norm_feStep_sub_sfeStep_le_of_abs_le_one (f : E → ℝ → E) {p : E} (hp : ‖p‖ = 1)
    {h : ℝ} (hh : |h| ≤ 1) (t : ℝ) :
    ‖feStep f h p t - sfeStep f h p t‖ ≤
      ((1 / 2) * ‖f p t‖ ^ 2 + (1 / 6) * ‖f p t‖ ^ 3) * h ^ 2 := by
  have h1 := norm_feStep_sub_sfeStep_le f hp h t
  have hcube : |h| ^ 3 ≤ h ^ 2 := by rw [← sq_abs h]; nlinarith [abs_nonneg h, sq_nonneg |h|]
  nlinarith [pow_nonneg (norm_nonneg (f p t)) 3]

/-- Asymptotic `O(h^2)` comparison between Forward Euler and Spherical Forward Euler. -/
theorem feStep_sub_sfeStep_isBigO (f : E → ℝ → E) {p : E} (hp : ‖p‖ = 1) (t : ℝ) :
    (fun h : ℝ ↦ feStep f h p t - sfeStep f h p t) =O[nhds 0] (fun h : ℝ ↦ h ^ 2) := by
  refine IsBigO.of_bound ((1 / 2) * ‖f p t‖ ^ 2 + (1 / 6) * ‖f p t‖ ^ 3) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
  have habs : |h| ≤ 1 := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh; exact hh.le
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
  exact norm_feStep_sub_sfeStep_le_of_abs_le_one f hp habs t

end FeVsSfe

/-! ### 3. Second-Order Local Error of PFE and SFE (`‖p^SFE - p*‖ = O(h^2)`) -/

section SfeLocalOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Distance from any nonzero vector `x` to its radial projection `sphereProj x` equals
`|‖x‖ - 1|`. -/
theorem norm_sub_sphereProj {x : E} (hx : x ≠ 0) : ‖x - sphereProj x‖ = |‖x‖ - 1| := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [show x - sphereProj x = (1 - ‖x‖⁻¹) • x by rw [sphereProj_def]; module,
    norm_smul, Real.norm_eq_abs,
    show |1 - ‖x‖⁻¹| * ‖x‖ = |(1 - ‖x‖⁻¹) * ‖x‖| by rw [abs_mul, abs_of_pos hnx]]
  congr 1; field_simp [hnx.ne']

/-- Projection stability around the unit sphere: for any `x ≠ 0` and unit vector `y`,
`‖sphereProj x - y‖ ≤ 2 * ‖x - y‖`. -/
theorem norm_sphereProj_sub_le {x y : E} (hx : x ≠ 0) (hy : ‖y‖ = 1) :
    ‖sphereProj x - y‖ ≤ 2 * ‖x - y‖ := by
  have h1 := norm_sub_le_norm_sub_add_norm_sub (sphereProj x) x y
  rw [norm_sub_rev (sphereProj x) x] at h1; linarith [dist_sphereProj_le hx hy]

private lemma feStep_ne_zero {f : E → ℝ → E} {p : E} (hp : ‖p‖ = 1) {t : ℝ}
    (htan : ⟪p, f p t⟫ = 0) (h : ℝ) : feStep f h p t ≠ 0 := by
  intro h0; have hsq := norm_feStep_sq hp htan h
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq; nlinarith [sq_nonneg (h * ‖f p t‖)]

/-- Exact distance between `feStep` and `pfeStep` for a unit vector `p` with tangent velocity. -/
theorem norm_feStep_sub_pfeStep {f : E → ℝ → E} {p : E} (hp : ‖p‖ = 1) {t : ℝ}
    (htan : ⟪p, f p t⟫ = 0) (h : ℝ) :
    ‖feStep f h p t - pfeStep f h p t‖ = |‖feStep f h p t‖ - 1| := by
  rw [pfeStep_def, norm_sub_sphereProj (feStep_ne_zero hp htan h)]

/-- The projection discrepancy `feStep f h p t - pfeStep f h p t` is `O(h^2)` as `h → 0`. -/
theorem feStep_sub_pfeStep_isBigO {f : E → ℝ → E} {p : E} (hp : ‖p‖ = 1) {t : ℝ}
    (htan : ⟪p, f p t⟫ = 0) :
    (fun h : ℝ ↦ feStep f h p t - pfeStep f h p t) =O[nhds 0] (fun h : ℝ ↦ h ^ 2) := by
  refine IsBigO.of_bound ((1 / 2) * ‖f p t‖ ^ 2) (Eventually.of_forall fun h ↦ ?_)
  rw [norm_feStep_sub_pfeStep hp htan h, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
  exact abs_norm_feStep_sub_one_le hp htan h

/-- Local `O(h^2)` error of Projected Forward Euler (`PFE`) from the `O(h^2)` local error of
Forward Euler for any exact unit-sphere trajectory `pStar`. -/
theorem pfeStep_sub_exact_isBigO {f : E → ℝ → E} {p : E} (hp : ‖p‖ = 1) {t : ℝ}
    (htan : ⟪p, f p t⟫ = 0) {pStar : ℝ → E} (hpStar_norm : ∀ᶠ h in nhds 0, ‖pStar h‖ = 1)
    (hfe : (fun h : ℝ ↦ pStar h - feStep f h p t) =O[nhds 0] (fun h : ℝ ↦ h ^ 2)) :
    (fun h : ℝ ↦ pfeStep f h p t - pStar h) =O[nhds 0] (fun h : ℝ ↦ h ^ 2) := by
  rcases hfe.bound with ⟨C, hC⟩
  refine IsBigO.of_bound (2 * C) ?_
  filter_upwards [hpStar_norm, hC] with h hnorm hfe_h
  have h1 := norm_sphereProj_sub_le (feStep_ne_zero hp htan h) hnorm
  rw [pfeStep_def]; rw [norm_sub_rev (feStep f h p t)] at h1; linarith

/-- First-principles `O(h^2)` Forward Euler truncation error for any `C²` trajectory `pStar` with
`pStar 0 = p` and `HasDerivAt pStar (f p t) 0`. -/
theorem exact_sub_feStep_isBigO_of_contDiffAt {f : E → ℝ → E} {p : E} {t : ℝ} {pStar : ℝ → E}
    (h0 : pStar 0 = p) (hder0 : HasDerivAt pStar (f p t) 0) (hc2 : ContDiffAt ℝ 2 pStar 0) :
    (fun h : ℝ ↦ pStar h - feStep f h p t) =O[nhds 0] (fun h : ℝ ↦ h ^ 2) := by
  have hder_lip : (fun s : ℝ ↦ deriv pStar s - deriv pStar 0) =O[nhds 0] (fun s : ℝ ↦ s) := by
    simpa [sub_zero] using ((hc2.derivWithin (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt.isBigO_sub
  rcases hder_lip.exists_pos with ⟨C, hCpos, hC⟩
  have hdiff_ev : ∀ᶠ s in nhds (0 : ℝ), DifferentiableAt ℝ pStar s := by
    obtain ⟨u, hu, hcu⟩ := hc2.contDiffOn (m := 1) (by norm_num) (by simp)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hu
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with s hs
    exact ((hcu.contDiffWithinAt (hball hs)).differentiableWithinAt (by norm_num)).differentiableAt
      (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hs) hball)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hdiff_ev.and hC.bound)
  refine IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with h hh
  have hhr : |h| < r := by rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  have hsub : ∀ s ∈ Metric.closedBall (0 : ℝ) |h|, s ∈ Metric.ball (0 : ℝ) r := fun s hs ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; exact lt_of_le_of_lt hs hhr
  have hg_deriv : ∀ s ∈ Metric.closedBall (0 : ℝ) |h|,
      HasDerivWithinAt (fun u ↦ pStar u - feStep f u p t) (deriv pStar s - f p t)
        (Metric.closedBall 0 |h|) s := fun s hs ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ feStep f u p t) (f p t) s := by
      simp only [feStep_def]; simpa using ((hasDerivAt_id s).smul_const (f p t)).const_add p
    exact ((hball (hsub s hs)).1.hasDerivAt.sub hlin).hasDerivWithinAt
  have hg_bound : ∀ s ∈ Metric.closedBall (0 : ℝ) |h|, ‖deriv pStar s - f p t‖ ≤ C * |h| := by
    intro s hs
    have hs_abs : |s| ≤ |h| := by
      rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hs
    have hb := (hball (hsub s hs)).2; rw [hder0.deriv, Real.norm_eq_abs] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hs_abs hCpos.le)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg_bound
    (convex_closedBall 0 |h|) (Metric.mem_closedBall_self (abs_nonneg h))
    (by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs])
  have hg0 : pStar 0 - feStep f 0 p t = 0 := by simp [h0, feStep_def]
  rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h), ← sq_abs h, sq, ← mul_assoc]; exact hmvt

/-- Second-order local accuracy of Spherical Forward Euler (`SFE`) proved via the three-term
triangle inequality `‖p^SFE - p*‖ ≤ ‖p^SFE - p^FE‖ + ‖p^FE - p^PFE‖ + ‖p^PFE - p*‖`. -/
theorem sfeStep_sub_exact_isBigO {f : E → ℝ → E} {p : E} (hp : ‖p‖ = 1) {t : ℝ}
    (htan : ⟪p, f p t⟫ = 0) {pStar : ℝ → E} (hpStar_norm : ∀ᶠ h in nhds 0, ‖pStar h‖ = 1)
    (hfe : (fun h : ℝ ↦ pStar h - feStep f h p t) =O[nhds 0] (fun h : ℝ ↦ h ^ 2)) :
    (fun h : ℝ ↦ sfeStep f h p t - pStar h) =O[nhds 0] (fun h : ℝ ↦ h ^ 2) := by
  have h1 : (fun h : ℝ ↦ sfeStep f h p t - feStep f h p t) =O[nhds 0] (fun h : ℝ ↦ h ^ 2) := by
    simpa [neg_sub] using (feStep_sub_sfeStep_isBigO f hp t).neg_left
  refine ((h1.add (feStep_sub_pfeStep_isBigO hp htan)).add
    (pfeStep_sub_exact_isBigO hp htan hpStar_norm hfe)).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [sub_add_sub_cancel, sub_add_sub_cancel])
    EventuallyEq.rfl

/-- Second-order local accuracy of Spherical Forward Euler (`SFE`) for any `C²` exact solution
`pStar` on the unit sphere with `pStar 0 = p` and `HasDerivAt pStar (f p t) 0`. -/
theorem sfeStep_sub_exact_isBigO_of_contDiffAt {f : E → ℝ → E} {p : E} (hp : ‖p‖ = 1) {t : ℝ}
    (htan : ⟪p, f p t⟫ = 0) {pStar : ℝ → E} (h0 : pStar 0 = p)
    (hder0 : HasDerivAt pStar (f p t) 0) (hc2 : ContDiffAt ℝ 2 pStar 0)
    (hpStar_norm : ∀ᶠ h in nhds 0, ‖pStar h‖ = 1) :
    (fun h : ℝ ↦ sfeStep f h p t - pStar h) =O[nhds 0] (fun h : ℝ ↦ h ^ 2) :=
  sfeStep_sub_exact_isBigO hp htan hpStar_norm (exact_sub_feStep_isBigO_of_contDiffAt h0 hder0 hc2)

end SfeLocalOrder

/-! ### 4. Fourth-Order Norm Accuracy of TVDRK2 and Appendix A Sign Erratum -/

section AppendixA

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact general-dimension squared-norm identity for one `TVDRK2` step: whenever `‖p‖ = 1`,
`⟪p, f p t⟫ = 0`, and `⟪p + h • f p t, f (p + h • f p t) (t + h)⟫ = 0`,
`‖tvdrk2Step f h p t‖ ^ 2 = 1 + (h ^ 2 / 4) * ‖f p t - f (p + h • f p t) (t + h)‖ ^ 2`. -/
theorem norm_tvdrk2Step_sq {f : E → ℝ → E} {p : E} (hp : ‖p‖ = 1) {t h : ℝ}
    (htan0 : ⟪p, f p t⟫ = 0)
    (htan1 : ⟪p + h • f p t, f (p + h • f p t) (t + h)⟫ = 0) :
    ‖tvdrk2Step f h p t‖ ^ 2 =
      1 + (h ^ 2 / 4) * ‖f p t - f (p + h • f p t) (t + h)‖ ^ 2 := by
  set a := f p t; set b := f (p + h • a) (t + h)
  have hstep : tvdrk2Step f h p t = p + (h / 2) • (a + b) := by
    rw [tvdrk2Step_def]; dsimp only; module
  have hpb : ⟪p, b⟫ = -h * ⟪a, b⟫ := by
    rw [inner_add_left, real_inner_smul_left] at htan1; linarith
  rw [hstep, norm_add_sq_real, hp, one_pow, real_inner_smul_right, inner_add_right, htan0, hpb,
    zero_add, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_add_sq_real, norm_sub_sq_real]
  ring

/-- Quantitative fourth-order-type norm drift bound for `TVDRK2` in any inner product space. -/
theorem abs_norm_tvdrk2Step_sub_one_le {f : E → ℝ → E} {p : E} (hp : ‖p‖ = 1) {t h : ℝ}
    (htan0 : ⟪p, f p t⟫ = 0)
    (htan1 : ⟪p + h • f p t, f (p + h • f p t) (t + h)⟫ = 0) :
    |‖tvdrk2Step f h p t‖ - 1| ≤ (h ^ 2 / 8) * ‖f p t - f (p + h • f p t) (t + h)‖ ^ 2 := by
  linarith [abs_sub_one_le_of_sq_eq_one_add (norm_nonneg _) (by positivity)
    (norm_tvdrk2Step_sq hp htan0 htan1)]

/-- General-dimension `O(h^4)` norm preservation of `TVDRK2` whenever stage velocities are
orthogonal to their base points and `f p t - f (p + h • f p t) (t + h) = O(h)`. -/
theorem norm_tvdrk2Step_sub_one_isBigO {f : E → ℝ → E} {p : E} (hp : ‖p‖ = 1) {t : ℝ}
    (htan0 : ⟪p, f p t⟫ = 0)
    (htan1 : ∀ᶠ h in nhds 0, ⟪p + h • f p t, f (p + h • f p t) (t + h)⟫ = 0)
    (hlip : (fun h : ℝ ↦ f p t - f (p + h • f p t) (t + h)) =O[nhds 0] (fun h : ℝ ↦ h)) :
    (fun h : ℝ ↦ ‖tvdrk2Step f h p t‖ - 1) =O[nhds 0] (fun h : ℝ ↦ h ^ 4) := by
  rcases hlip.bound with ⟨K, hK⟩
  refine IsBigO.of_bound (K ^ 2 / 8) ?_
  filter_upwards [htan1, hK] with h h1 hKh
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ h ^ 4)]
  rw [Real.norm_eq_abs] at hKh
  have hsq : ‖f p t - f (p + h • f p t) (t + h)‖ ^ 2 ≤ K ^ 2 * h ^ 2 := by
    have := mul_self_le_mul_self (norm_nonneg _) hKh; nlinarith [sq_abs h]
  nlinarith [abs_norm_tvdrk2Step_sub_one_le hp htan0 h1, sq_nonneg h]

/-- Exact squared-norm identity for `TVDRK2` under the radial velocity extension `velExt f`. -/
theorem norm_tvdrk2Step_velExt_sq {f : E → ℝ → E}
    (hf : ∀ x : E, ‖x‖ = 1 → ∀ τ : ℝ, ⟪f x τ, x⟫ = 0) {p : E} (hp : ‖p‖ = 1) (h t : ℝ) :
    ‖tvdrk2Step (velExt f) h p t‖ ^ 2 =
      1 + (h ^ 2 / 4) * ‖f p t - velExt f (p + h • f p t) (t + h)‖ ^ 2 := by
  have h0 : ⟪p, velExt f p t⟫ = 0 := by rw [real_inner_comm]; exact velExt_inner_self_eq_zero hf p t
  have h1 : ⟪p + h • velExt f p t, velExt f (p + h • velExt f p t) (t + h)⟫ = 0 := by
    rw [real_inner_comm]; exact velExt_inner_self_eq_zero hf _ _
  rw [norm_tvdrk2Step_sq hp h0 h1, velExt_eq_of_norm_eq_one f hp t]

/-- General-dimension `O(h^4)` norm preservation of `TVDRK2` under `velExt f` for any tangential
vector field `f` that is locally Lipschitz on the unit sphere at `(p, t)`. -/
theorem norm_tvdrk2Step_velExt_sub_one_isBigO {f : E → ℝ → E}
    (hf : ∀ x : E, ‖x‖ = 1 → ∀ τ : ℝ, ⟪f x τ, x⟫ = 0) {p : E} (hp : ‖p‖ = 1) {t : ℝ} {K : ℝ}
    (hlip : ∀ x : E, ‖x‖ = 1 → ∀ τ : ℝ, ‖f x τ - f p t‖ ≤ K * (‖x - p‖ + |τ - t|)) :
    (fun h : ℝ ↦ ‖tvdrk2Step (velExt f) h p t‖ - 1) =O[nhds 0] (fun h : ℝ ↦ h ^ 4) := by
  have h0 : ⟪p, velExt f p t⟫ = 0 := by rw [real_inner_comm]; exact velExt_inner_self_eq_zero hf p t
  have htanp : ⟪p, f p t⟫ = 0 := by rwa [velExt_eq_of_norm_eq_one f hp t] at h0
  have hK0 : 0 ≤ K := by
    have := hlip p hp (t + 1)
    simp only [sub_self, norm_zero, add_sub_cancel_left, abs_one, zero_add, mul_one] at this
    exact (norm_nonneg _).trans this
  refine norm_tvdrk2Step_sub_one_isBigO hp h0
    (Eventually.of_forall fun _ ↦ by rw [real_inner_comm]; exact velExt_inner_self_eq_zero hf _ _)
    (IsBigO.of_bound (K * (2 * ‖f p t‖ + 1)) (Eventually.of_forall fun h ↦ ?_))
  rw [velExt_eq_of_norm_eq_one f hp t, velExt_def, norm_sub_rev, Real.norm_eq_abs]
  have hne : p + h • f p t ≠ 0 := by simpa [feStep_def] using feStep_ne_zero hp htanp h
  have hproj : ‖sphereProj (p + h • f p t) - p‖ ≤ 2 * |h| * ‖f p t‖ := by
    have := norm_sphereProj_sub_le hne hp
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at this; linarith
  have hstep := hlip _ (norm_sphereProj hne) (t + h)
  rw [add_sub_cancel_left] at hstep; nlinarith

/-- Planar base point `p^n = (0, -1)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def appendixAp0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
/-- Definitional unfolding of `appendixAp0`. -/
theorem appendixAp0_def :
    appendixAp0 = (WithLp.toLp 2 ![0, -1] : EuclideanSpace ℝ (Fin 2)) := by rfl

/-- First intermediate stage `p^(1) = (a h, -1)` of the planar `TVDRK2` construction. -/
noncomputable def appendixAp1 (a h : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a * h, -1]
/-- Definitional unfolding of `appendixAp1`. -/
theorem appendixAp1_def (a h : ℝ) :
    appendixAp1 a h = (WithLp.toLp 2 ![a * h, -1] : EuclideanSpace ℝ (Fin 2)) := by rfl

/-- Second-stage tangent velocity `b = (b / √(1 + a^2 h^2)) (1, a h)` orthogonal to `p^(1)`. -/
noncomputable def appendixAbVec (a b h : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (b / Real.sqrt (1 + a ^ 2 * h ^ 2)) • WithLp.toLp 2 ![1, a * h]
/-- Definitional unfolding of `appendixAbVec`. -/
theorem appendixAbVec_def (a b h : ℝ) :
    appendixAbVec a b h = (b / Real.sqrt (1 + a ^ 2 * h ^ 2)) •
      (WithLp.toLp 2 ![1, a * h] : EuclideanSpace ℝ (Fin 2)) := by rfl

/-- Second intermediate stage `p^(2) = p^(1) + h • b` of the planar `TVDRK2` construction. -/
noncomputable def appendixAp2 (a b h : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  appendixAp1 a h + h • appendixAbVec a b h
/-- Definitional unfolding of `appendixAp2`. -/
theorem appendixAp2_def (a b h : ℝ) :
    appendixAp2 a b h = appendixAp1 a h + h • appendixAbVec a b h := by rfl

/-- Final planar `TVDRK2` midpoint `p^{n+1} = (1 / 2) • (p^n + p^(2))`. -/
noncomputable def appendixApNext (a b h : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • (appendixAp0 + appendixAp2 a b h)
/-- Definitional unfolding of `appendixApNext`. -/
theorem appendixApNext_def (a b h : ℝ) :
    appendixApNext a b h = (1 / 2 : ℝ) • (appendixAp0 + appendixAp2 a b h) := by rfl

/-- Source paper's fourth-order norm expansion formula with the erroneous sign on `16 a^3 b`. -/
noncomputable def appendixAPaperApprox (a b h : ℝ) : ℝ :=
  1 + (1 / 8) * (a - b) ^ 2 * h ^ 2 - (1 / 128) * ((a - b) ^ 4 + 16 * a ^ 3 * b) * h ^ 4
/-- Definitional unfolding of `appendixAPaperApprox`. -/
theorem appendixAPaperApprox_def (a b h : ℝ) :
    appendixAPaperApprox a b h = 1 + (1 / 8) * (a - b) ^ 2 * h ^ 2 -
      (1 / 128) * ((a - b) ^ 4 + 16 * a ^ 3 * b) * h ^ 4 := by rfl

/-- Orthogonality of both planar stages `p^n ⊥ (a, 0)` and `p^(1) ⊥ b`. -/
theorem appendixA_inner_ortho (a b h : ℝ) :
    ⟪appendixAp0, (WithLp.toLp 2 ![a, 0] : EuclideanSpace ℝ (Fin 2))⟫ = 0 ∧
      ⟪appendixAp1 a h, appendixAbVec a b h⟫ = 0 := by
  constructor
  · rw [appendixAp0_def, PiLp.inner_apply, Fin.sum_univ_two]; simp
  · rw [appendixAp1_def, appendixAbVec_def, real_inner_smul_right, PiLp.inner_apply,
      Fin.sum_univ_two]; simp

/-- Explicit coordinate representation of `appendixApNext a b h`. -/
theorem appendixApNext_coords (a b h : ℝ) :
    appendixApNext a b h 0 = a * h / 2 + b * h / (2 * Real.sqrt (1 + a ^ 2 * h ^ 2)) ∧
      appendixApNext a b h 1 = -1 + a * b * h ^ 2 / (2 * Real.sqrt (1 + a ^ 2 * h ^ 2)) := by
  rw [appendixApNext_def, appendixAp0_def, appendixAp2_def, appendixAp1_def, appendixAbVec_def]
  constructor <;> simp <;> ring

/-- Exact squared-norm formula for `appendixApNext a b h` matching the orthogonal-stage sum. -/
theorem norm_appendixApNext_sq (a b h : ℝ) :
    ‖appendixApNext a b h‖ ^ 2 =
      1 + (h ^ 2 / 4) * (a - b / Real.sqrt (1 + a ^ 2 * h ^ 2)) ^ 2 +
        (a ^ 2 * b ^ 2 * h ^ 4) / (4 * (1 + a ^ 2 * h ^ 2)) := by
  have hc := appendixApNext_coords a b h
  have hsq : ‖appendixApNext a b h‖ ^ 2 =
      appendixApNext a b h 0 ^ 2 + appendixApNext a b h 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [sq]
  set s := Real.sqrt (1 + a ^ 2 * h ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs_sq : s ^ 2 = 1 + a ^ 2 * h ^ 2 := Real.sq_sqrt (by positivity)
  rw [hsq, hc.1, hc.2, ← hs_sq]; field_simp [hs_pos.ne']; ring

/-- Simplified exact squared-norm formula for `appendixApNext a b h`. -/
theorem norm_appendixApNext_sq_simplified (a b h : ℝ) :
    ‖appendixApNext a b h‖ ^ 2 =
      1 + (a ^ 2 + b ^ 2) * h ^ 2 / 4 -
        a * b * h ^ 2 / (2 * Real.sqrt (1 + a ^ 2 * h ^ 2)) := by
  rw [norm_appendixApNext_sq]
  set s := Real.sqrt (1 + a ^ 2 * h ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs_sq : s ^ 2 = 1 + a ^ 2 * h ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : (h ^ 2 / 4) * (a - b / s) ^ 2 + (a ^ 2 * b ^ 2 * h ^ 4) / (4 * s ^ 2) =
      (a ^ 2 + b ^ 2) * h ^ 2 / 4 - a * b * h ^ 2 / (2 * s) := by
    field_simp [hs_pos.ne']
    linear_combination (2 * b ^ 2 * h ^ 2) * (by linarith [hs_sq] : 1 + a ^ 2 * h ^ 2 - s ^ 2 = 0)
  rw [← hs_sq]; linarith

/-- Sharp fourth-order Taylor expansion of `‖appendixApNext a b h‖` through `O(h^6)`, repairing
the sign of the `16 a^3 b` term from `-16 a^3 b` to `+16 a^3 b`. -/
theorem norm_appendixApNext_taylor_isBigO (a b : ℝ) :
    (fun h : ℝ ↦ ‖appendixApNext a b h‖ -
      (1 + (1 / 8) * (a - b) ^ 2 * h ^ 2 +
        (1 / 128) * (16 * a ^ 3 * b - (a - b) ^ 4) * h ^ 4)) =O[nhds 0]
      (fun h : ℝ ↦ h ^ 6) := by
  let c₂ : ℝ := (1 / 8) * (a - b) ^ 2
  let c₄ : ℝ := (1 / 128) * (16 * a ^ 3 * b - (a - b) ^ 4)
  let P : ℝ → ℝ := fun h ↦ 1 + c₂ * h ^ 2 + c₄ * h ^ 4
  have hP_pos : ∀ᶠ h in nhds (0 : ℝ), 0 ≤ P h :=
    ((by fun_prop : Continuous P).tendsto 0).eventually (Ici_mem_nhds (by simp [P]))
  have hu_le : ∀ᶠ h in nhds (0 : ℝ), a ^ 2 * h ^ 2 ≤ 1 :=
    ((by fun_prop : Continuous fun h : ℝ ↦ a ^ 2 * h ^ 2).tendsto 0).eventually
      (Iic_mem_nhds (by norm_num))
  refine IsBigO.of_bound (|a * b| * a ^ 4 / 2 + |2 * c₂ * c₄| + c₄ ^ 2) ?_
  filter_upwards [hP_pos, hu_le, Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hPh huh hball
  have habs1 : |h| ≤ 1 := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hball; exact hball.le
  have hh2_le : h ^ 2 ≤ 1 := by rw [← sq_abs h]; nlinarith [abs_nonneg h]
  have hr1 : 1 ≤ ‖appendixApNext a b h‖ := by
    have hsq := norm_appendixApNext_sq a b h
    have : 0 ≤ (h ^ 2 / 4) * (a - b / Real.sqrt (1 + a ^ 2 * h ^ 2)) ^ 2 := by positivity
    have : 0 ≤ (a ^ 2 * b ^ 2 * h ^ 4) / (4 * (1 + a ^ 2 * h ^ 2)) := by positivity
    nlinarith [norm_nonneg (appendixApNext a b h)]
  have hdiff_sq : ‖appendixApNext a b h‖ ^ 2 - P h ^ 2 =
      -(a * b * h ^ 2 / 2) * (1 / Real.sqrt (1 + a ^ 2 * h ^ 2) - (1 - a ^ 2 * h ^ 2 / 2)) -
        (2 * c₂ * c₄ + c₄ ^ 2 * h ^ 2) * h ^ 6 := by
    rw [norm_appendixApNext_sq_simplified]; simp only [P, c₂, c₄]; ring
  have hrem1 : |-(a * b * h ^ 2 / 2) *
      (1 / Real.sqrt (1 + a ^ 2 * h ^ 2) - (1 - a ^ 2 * h ^ 2 / 2))| ≤
      (|a * b| * a ^ 4 / 2) * h ^ 6 := by
    rw [abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
      abs_of_nonneg (sq_nonneg h)]
    have hb := inv_sqrt_one_add_sub_linear_bound (by positivity : 0 ≤ a ^ 2 * h ^ 2) huh
    have : |a * b| * h ^ 2 / 2 *
        |1 / Real.sqrt (1 + a ^ 2 * h ^ 2) - (1 - a ^ 2 * h ^ 2 / 2)| ≤
        |a * b| * h ^ 2 / 2 * (a ^ 2 * h ^ 2) ^ 2 := by gcongr
    linarith
  have hrem2 : |(2 * c₂ * c₄ + c₄ ^ 2 * h ^ 2) * h ^ 6| ≤
      (|2 * c₂ * c₄| + c₄ ^ 2) * h ^ 6 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ h ^ 6)]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by
      rw [abs_of_nonneg (by positivity : 0 ≤ c₄ ^ 2 * h ^ 2)]; nlinarith [sq_nonneg c₄]))
      (by positivity)
  have hfac : |‖appendixApNext a b h‖ - P h| ≤ |‖appendixApNext a b h‖ ^ 2 - P h ^ 2| := by
    rw [show ‖appendixApNext a b h‖ ^ 2 - P h ^ 2 =
      (‖appendixApNext a b h‖ - P h) * (‖appendixApNext a b h‖ + P h) by ring, abs_mul,
      abs_of_nonneg (show 0 ≤ ‖appendixApNext a b h‖ + P h by linarith)]
    nlinarith [abs_nonneg (‖appendixApNext a b h‖ - P h)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ h ^ 6)]
  linarith [hdiff_sq ▸ abs_sub (-(a * b * h ^ 2 / 2) *
    (1 / Real.sqrt (1 + a ^ 2 * h ^ 2) - (1 - a ^ 2 * h ^ 2 / 2)))
    ((2 * c₂ * c₄ + c₄ ^ 2 * h ^ 2) * h ^ 6)]

/-- Concrete realization of `appendixApNext 1 1 h` as a genuine `tvdrk2Step (velExt f)` step for
the unit-speed rotation field `f (x, y) _ = (-y, x)` on `ℝ²`. -/
theorem appendixA_tvdrk2_realization :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = 1 → ∀ τ : ℝ, ⟪f x τ, x⟫ = 0) ∧
      ∀ h : ℝ, tvdrk2Step (velExt f) h appendixAp0 0 = appendixApNext 1 1 h := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun x _ ↦ WithLp.toLp 2 ![-x 1, x 0]
  refine ⟨f, fun x _ _ ↦ by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [f]; ring, fun h ↦ ?_⟩
  have hp0_norm : ‖appendixAp0‖ = 1 := by
    have : ‖appendixAp0‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, appendixAp0_def, PiLp.inner_apply, Fin.sum_univ_two]; simp
    nlinarith [norm_nonneg appendixAp0]
  have hf0 : velExt f appendixAp0 0 = WithLp.toLp 2 ![1, 0] := by
    rw [velExt_eq_of_norm_eq_one f hp0_norm]; ext i; fin_cases i <;> simp [f, appendixAp0_def]
  have hq1 : appendixAp0 + h • velExt f appendixAp0 0 = appendixAp1 1 h := by
    rw [hf0]; ext i; fin_cases i <;> simp [appendixAp0_def, appendixAp1_def]
  have hq1_norm : ‖appendixAp1 1 h‖ = Real.sqrt (1 + 1 ^ 2 * h ^ 2) := by
    have : ‖appendixAp1 1 h‖ ^ 2 = 1 + 1 ^ 2 * h ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, appendixAp1_def, PiLp.inner_apply, Fin.sum_univ_two]
      simp; ring
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + 1 ^ 2 * h ^ 2),
      norm_nonneg (appendixAp1 1 h), Real.sqrt_nonneg (1 + 1 ^ 2 * h ^ 2)]
  have hf1 : velExt f (appendixAp1 1 h) (0 + h) = appendixAbVec 1 1 h := by
    rw [velExt_def, sphereProj_def, hq1_norm, appendixAbVec_def]
    ext i; fin_cases i <;> simp [f, appendixAp1_def, div_eq_mul_inv]
  rw [tvdrk2Step_def]; dsimp only; rw [hq1, hf1, appendixApNext_def, appendixAp2_def]

private lemma tendsto_div_pow4_zero_of_isBigO_pow6 {g : ℝ → ℝ}
    (hg : g =O[nhds 0] (fun h : ℝ ↦ h ^ 6)) :
    Tendsto (fun h : ℝ ↦ g h / h ^ 4) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  rcases hg.bound with ⟨C, hC⟩
  have hbig : (fun h : ℝ ↦ g h / h ^ 4) =O[nhdsWithin 0 {0}ᶜ] (fun h : ℝ ↦ h ^ 2) := by
    refine IsBigO.of_bound C ?_
    filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with h hCh hne
    have hh4 : 0 < h ^ 4 := by have : h ≠ 0 := hne; positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hh4, div_le_iff₀ hh4,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ h ^ 6)] at hCh
    linarith
  exact hbig.trans_tendsto (by
    simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds)

/-- Sign erratum disproof for Appendix A: at `a = b = 1`, the true norm strictly exceeds `1` for
all `h ≠ 0` with `(‖p^{n+1}‖ - 1) / h^4 → 1 / 8`, whereas the paper's formula gives
`1 - (1 / 8) * h^4 < 1`, differing by `(1 / 4) * h^4 + O(h^6)` and failing to be `O(h^6)`. -/
theorem appendixA_norm_h4_coeff_sign_erratum :
    (∀ h : ℝ, h ≠ 0 → 1 < ‖appendixApNext 1 1 h‖ ∧ appendixAPaperApprox 1 1 h < 1) ∧
    Tendsto (fun h : ℝ ↦ (‖appendixApNext 1 1 h‖ - 1) / h ^ 4) (nhdsWithin 0 {0}ᶜ) (nhds (1 / 8)) ∧
    Tendsto (fun h : ℝ ↦ (‖appendixApNext 1 1 h‖ - appendixAPaperApprox 1 1 h) / h ^ 4)
      (nhdsWithin 0 {0}ᶜ) (nhds (1 / 4)) ∧
    ¬ ((fun h : ℝ ↦ ‖appendixApNext 1 1 h‖ - appendixAPaperApprox 1 1 h) =O[nhds 0]
        (fun h : ℝ ↦ h ^ 6)) := by
  have hgt : ∀ h : ℝ, h ≠ 0 → 1 < ‖appendixApNext 1 1 h‖ ∧ appendixAPaperApprox 1 1 h < 1 := by
    intro h hh; have hsq := norm_appendixApNext_sq 1 1 h
    have : 0 < (1 ^ 2 * 1 ^ 2 * h ^ 4) / (4 * (1 + 1 ^ 2 * h ^ 2)) := by positivity
    have : 0 ≤ (h ^ 2 / 4) * (1 - 1 / Real.sqrt (1 + 1 ^ 2 * h ^ 2)) ^ 2 := by positivity
    refine ⟨by nlinarith [norm_nonneg (appendixApNext 1 1 h)], ?_⟩
    rw [appendixAPaperApprox_def]; linarith [show (0 : ℝ) < h ^ 4 by positivity]
  have htaylor : (fun h : ℝ ↦ ‖appendixApNext 1 1 h‖ - (1 + (1 / 8) * h ^ 4)) =O[nhds 0]
      (fun h : ℝ ↦ h ^ 6) :=
    (norm_appendixApNext_taylor_isBigO 1 1).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl
  have hlim1 : Tendsto (fun h : ℝ ↦ (‖appendixApNext 1 1 h‖ - 1) / h ^ 4)
      (nhdsWithin 0 {0}ᶜ) (nhds (1 / 8)) := by
    have hadd := (tendsto_div_pow4_zero_of_isBigO_pow6 htaylor).add_const (1 / 8 : ℝ)
    rw [zero_add] at hadd; refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hne; have hne' : h ≠ 0 := hne
    field_simp [hne']; ring
  have hlim2 : Tendsto (fun h : ℝ ↦ (‖appendixApNext 1 1 h‖ - appendixAPaperApprox 1 1 h) / h ^ 4)
      (nhdsWithin 0 {0}ᶜ) (nhds (1 / 4)) := by
    have hadd := hlim1.add_const (1 / 8 : ℝ)
    rw [show (1 / 8 : ℝ) + 1 / 8 = 1 / 4 by norm_num] at hadd; refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hne
    have hne' : h ≠ 0 := hne; rw [appendixAPaperApprox_def]; field_simp [hne']; ring
  refine ⟨hgt, hlim1, hlim2, fun hO ↦ ?_⟩
  have heq : (1 / 4 : ℝ) = 0 := tendsto_nhds_unique hlim2 (tendsto_div_pow4_zero_of_isBigO_pow6 hO)
  norm_num at heq

end AppendixA

end Papers.arxiv_2410_10420
