module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long Li, Liang Ding, "SVD method for sparse
   recovery", arXiv:2506.11379, https://arxiv.org/abs/2506.11379. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11379.HalfThresholding

/-!
# One-Dimensional Local and Global Variational Optimality for Half Thresholding

This module establishes the coordinatewise local and global variational theory of the
non-convex $\ell^{1/2}$-regularized objective $x \mapsto (\sigma x - y)^2 + \alpha \sqrt{|x|}$
around both the stationary-cutoff operator `halfThreshold` and the global-cutoff operator
`globalHalfThreshold` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_11379.lHalfCoord_inactive_quad_growth`: quadratic growth around $0$ on
  inactive coordinates without dividing by $y = 0$.
- `Papers.arxiv_2506_11379.lHalfCoord_active_local_min`,
  `Papers.arxiv_2506_11379.lHalfCoord_active_strict_local_min`: local and strict local optimality
  of `halfThreshold` on active coordinates.
- `Papers.arxiv_2506_11379.lHalfCoord_zero_lt_halfThreshold_of_transition`: strict global
  suboptimality of `halfThreshold` in the transition region $(3 / 4) \alpha^{2/3} < |\sigma^{1/3} y|
  < \frac{\sqrt[3]{54}}{4} \alpha^{2/3}$.
- `Papers.arxiv_2506_11379.lHalfCoord_globalMin`,
  `Papers.arxiv_2506_11379.lHalfCoord_eq_globalHalfThreshold_of_isMin`: global optimality and
  uniqueness away from the transition boundary for `globalHalfThreshold`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.11379v1`):
- `\label{the3.12}`, `\label{equ3.28}`: `lHalfCoord_inactive_quad_growth`,
  `lHalfCoord_active_local_min`, `lHalfCoord_active_strict_local_min`, `lHalfCoord_globalMin`,
  `lHalfCoord_eq_globalHalfThreshold_of_isMin`, `lHalfCoord_zero_lt_halfThreshold_of_transition`.
-/

public noncomputable section

namespace Papers.arxiv_2506_11379

private lemma rpow_third_cubed {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [one_div]; exact Real.rpow_inv_natCast_pow hx (by decide : (3 : ℕ) ≠ 0)

private lemma rpow_third_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 2 = x ^ (2 / 3 : ℝ) := by
  rw [← Real.rpow_mul_natCast hx (1 / 3) 2]; norm_num

private lemma rpow_third_pow_four {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 3 : ℝ)) ^ 4 = x ^ (4 / 3 : ℝ) := by
  rw [← Real.rpow_mul_natCast hx (1 / 3) 4]; norm_num

private lemma inv_sqrt_pow_three_eq_rpow {x : ℝ} (hx : 0 ≤ x) :
    ((Real.sqrt x) ^ 3)⁻¹ = x ^ (-(3 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hx (1 / 2) 3, ← Real.rpow_neg hx]; norm_num

private lemma abs_div_three_pos {α t : ℝ} (hα : 0 < α)
    (ht : (3 / 4) * α ^ (2 / 3 : ℝ) < |t|) : 0 < |t| / 3 := by
  have : 0 < α ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hα _
  linarith [show 0 < (3 / 4) * α ^ (2 / 3 : ℝ) by positivity]

/-- Inactive-coordinate quadratic growth whenever $2|\sigma y|\sqrt{|h|} \le \alpha$. -/
theorem lHalfCoord_inactive_quad_growth_of_mul_sqrt_le {α σ y h : ℝ}
    (hbound : 2 * |σ * y| * Real.sqrt |h| ≤ α) :
    σ ^ 2 * h ^ 2 ≤ (σ * h - y) ^ 2 + α * Real.sqrt |h| - y ^ 2 := by
  have hmul := mul_le_mul_of_nonneg_right hbound (Real.sqrt_nonneg |h|)
  have hsq : (2 * |σ * y| * Real.sqrt |h|) * Real.sqrt |h| = 2 * |σ * y * h| := by
    rw [mul_assoc (2 * |σ * y|), Real.mul_self_sqrt (abs_nonneg h), mul_assoc 2, ← abs_mul]
  rw [hsq] at hmul
  have h2 : 2 * (σ * y * h) ≤ 2 * |σ * y * h| := by linarith [le_abs_self (σ * y * h)]
  have hid : (σ * h - y) ^ 2 + α * Real.sqrt |h| - y ^ 2 - σ ^ 2 * h ^ 2 =
      α * Real.sqrt |h| - 2 * (σ * y * h) := by ring
  linarith

/-- Inactive-coordinate quadratic growth under the uniform perturbation radius
$|h| \le \frac{4 \alpha^{2/3}}{9 (\sigma + 1)^{4/3}}$. -/
theorem lHalfCoord_inactive_quad_growth {α σ y h : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hy : |σ ^ (1 / 3 : ℝ) * y| ≤ (3 / 4) * α ^ (2 / 3 : ℝ))
    (hh : |h| ≤ (4 * α ^ (2 / 3 : ℝ)) / (9 * (σ + 1) ^ (4 / 3 : ℝ))) :
    σ ^ 2 * h ^ 2 ≤ (σ * h - y) ^ 2 + α * Real.sqrt |h| - y ^ 2 := by
  set a := α ^ (1 / 3 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hα _
  have ha2 : a ^ 2 = α ^ (2 / 3 : ℝ) := rpow_third_sq hα.le
  have ha3 : a ^ 3 = α := rpow_third_cubed hα.le
  set c := σ ^ (1 / 3 : ℝ)
  have hc : 0 < c := Real.rpow_pos_of_pos hσ _
  have hc3 : c ^ 3 = σ := rpow_third_cubed hσ.le
  have hσ1 : 0 < σ + 1 := by linarith
  set d := (σ + 1) ^ (1 / 3 : ℝ)
  have hd : 0 < d := Real.rpow_pos_of_pos hσ1 _
  have hd4 : d ^ 4 = (σ + 1) ^ (4 / 3 : ℝ) := rpow_third_pow_four hσ1.le
  have hcd : c < d := Real.rpow_lt_rpow hσ.le (by linarith) (by positivity)
  have hc2_le : c ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hc.le hcd.le 2
  have hσy : |σ * y| ≤ d ^ 2 * ((3 / 4) * a ^ 2) := by
    have heq : σ * y = c ^ 2 * (c * y) := by rw [← hc3]; ring
    rw [heq, abs_mul, abs_of_pos (by positivity : 0 < c ^ 2)]
    rw [← ha2] at hy
    exact mul_le_mul hc2_le hy (abs_nonneg _) (by positivity)
  have hsqrt_h : Real.sqrt |h| ≤ 2 * a / (3 * d ^ 2) := by
    have hrhs : (4 * α ^ (2 / 3 : ℝ)) / (9 * (σ + 1) ^ (4 / 3 : ℝ)) =
        (2 * a / (3 * d ^ 2)) ^ 2 := by
      rw [← ha2, ← hd4]; ring
    rw [hrhs] at hh
    calc
      Real.sqrt |h| ≤ Real.sqrt ((2 * a / (3 * d ^ 2)) ^ 2) := Real.sqrt_le_sqrt hh
      _ = 2 * a / (3 * d ^ 2) := Real.sqrt_sq (by positivity)
  refine lHalfCoord_inactive_quad_growth_of_mul_sqrt_le ?_
  calc
    2 * |σ * y| * Real.sqrt |h|
        ≤ 2 * (d ^ 2 * ((3 / 4) * a ^ 2)) * (2 * a / (3 * d ^ 2)) := by
          have h1 : 2 * |σ * y| ≤ 2 * (d ^ 2 * ((3 / 4) * a ^ 2)) := by linarith
          exact mul_le_mul h1 hsqrt_h (Real.sqrt_nonneg _) (by positivity)
    _ = a ^ 3 := by field_simp; ring
    _ = α := ha3

private lemma lHalfCoord_active_diff_factor {α σ y h : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (ht : (3 / 4) * α ^ (2 / 3 : ℝ) < |σ ^ (1 / 3 : ℝ) * y|)
    (hh : |h| ≤ |halfThreshold α σ (σ ^ (1 / 3 : ℝ) * y)| -
      α ^ (2 / 3 : ℝ) / (4 * σ ^ (4 / 3 : ℝ))) :
    let u := halfThreshold α σ (σ ^ (1 / 3 : ℝ) * y)
    let a := |u|
    let b := |u + h|
    0 < σ ^ 2 - α / (2 * Real.sqrt a * (Real.sqrt b + Real.sqrt a) ^ 2) ∧
      (σ * (u + h) - y) ^ 2 + α * Real.sqrt b - ((σ * u - y) ^ 2 + α * Real.sqrt a) =
        h ^ 2 * (σ ^ 2 - α / (2 * Real.sqrt a * (Real.sqrt b + Real.sqrt a) ^ 2)) := by
  intro u a b
  set a0 := α ^ (1 / 3 : ℝ)
  have ha0 : 0 < a0 := Real.rpow_pos_of_pos hα _
  have ha02 : a0 ^ 2 = α ^ (2 / 3 : ℝ) := rpow_third_sq hα.le
  have ha03 : a0 ^ 3 = α := rpow_third_cubed hα.le
  set c := σ ^ (1 / 3 : ℝ)
  have hc : 0 < c := Real.rpow_pos_of_pos hσ _
  have hc3 : c ^ 3 = σ := rpow_third_cubed hσ.le
  have hc4 : c ^ 4 = σ ^ (4 / 3 : ℝ) := rpow_third_pow_four hσ.le
  set rc0 := a0 / (2 * c ^ 2)
  have hrc0 : 0 < rc0 := by positivity
  have hrc0_sq : rc0 ^ 2 = α ^ (2 / 3 : ℝ) / (4 * σ ^ (4 / 3 : ℝ)) := by
    rw [← ha02, ← hc4]; ring
  have ha_gt : rc0 ^ 2 < a := by rw [hrc0_sq]; exact abs_halfThreshold_gt hα hσ ht
  have htri : a ≤ b + |h| := by
    have h1 : |u| ≤ |u + h| + |-h| := by simpa using abs_add_le (u + h) (-h)
    simpa [a, b, abs_neg] using h1
  have hb_ge : rc0 ^ 2 ≤ b := by rw [← hrc0_sq] at hh; linarith
  have hh_lt_a : |h| < a := by
    rw [← hrc0_sq] at hh
    have : 0 < rc0 ^ 2 := by positivity
    linarith
  set ra := Real.sqrt a
  set rb := Real.sqrt b
  have hra : 0 < ra := Real.sqrt_pos_of_pos ((by positivity : 0 < rc0 ^ 2).trans ha_gt)
  have hrb : 0 < rb := Real.sqrt_pos_of_pos ((by positivity : 0 < rc0 ^ 2).trans_le hb_ge)
  have hra2 : ra ^ 2 = a := Real.sq_sqrt (by positivity)
  have hrb2 : rb ^ 2 = b := Real.sq_sqrt (by positivity)
  have hra_gt : rc0 < ra := by nlinarith
  have hrb_ge : rc0 ≤ rb := by nlinarith
  have hsum_gt : 2 * rc0 < rb + ra := by linarith
  have hden_gt : α / σ ^ 2 < 2 * ra * (rb + ra) ^ 2 := by
    have hsq_lt : (2 * rc0) ^ 2 < (rb + ra) ^ 2 := by nlinarith
    have hprod_lt : (2 * rc0) * (2 * rc0) ^ 2 < (2 * ra) * (rb + ra) ^ 2 :=
      mul_lt_mul'' (by linarith) hsq_lt (by positivity) (by positivity)
    have hrc0_cube : (2 * rc0) * (2 * rc0) ^ 2 = α / σ ^ 2 := by
      rw [show rc0 = a0 / (2 * c ^ 2) from rfl, ← ha03, ← hc3]; field_simp
    rwa [hrc0_cube] at hprod_lt
  have hpos_coef : 0 < σ ^ 2 - α / (2 * ra * (rb + ra) ^ 2) := by
    have hlt : α / (2 * ra * (rb + ra) ^ 2) < σ ^ 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have := mul_lt_mul_of_pos_left hden_gt (sq_pos_of_pos hσ)
      have hcancel : σ ^ 2 * (α / σ ^ 2) = α := by field_simp
      linarith
    linarith
  refine ⟨hpos_coef, ?_⟩
  set s := if 0 < u then (1 : ℝ) else -1
  have hs_diff : b - a = s * h ∧ s ^ 2 = 1 := by
    have hu_ne : u ≠ 0 := abs_pos.mp ((by positivity : 0 < rc0 ^ 2).trans ha_gt)
    rcases lt_or_gt_of_ne hu_ne with hu_neg | hu_pos
    · have hs_eq : s = -1 := ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (not_lt.mpr hu_neg.le)
      have ha_eq : a = -u := abs_of_neg hu_neg
      have huh_neg : u + h < 0 := by linarith [(abs_lt.mp hh_lt_a).2]
      have hb_eq : b = -(u + h) := abs_of_neg huh_neg
      rw [hs_eq, ha_eq, hb_eq]; exact ⟨by ring, by norm_num⟩
    · have hs_eq : s = 1 := ite_eq_left_iff.mpr fun h0 ↦ absurd hu_pos h0
      have ha_eq : a = u := abs_of_pos hu_pos
      have huh_pos : 0 < u + h := by linarith [(abs_lt.mp hh_lt_a).1]
      have hb_eq : b = u + h := abs_of_pos huh_pos
      rw [hs_eq, ha_eq, hb_eq]; exact ⟨by ring, by norm_num⟩
  have hfo := halfThreshold_first_order_eq hα hσ ht
  change 2 * σ * (σ * u - y) + α * s / (2 * ra) = 0 at hfo
  have hlin : 2 * σ * (σ * u - y) * h = -(α * (s * h) / (2 * ra)) := by
    have h1 : 2 * σ * (σ * u - y) = -(α * s / (2 * ra)) := by linarith
    rw [h1]; ring
  have hquad : (σ * (u + h) - y) ^ 2 - (σ * u - y) ^ 2 =
      σ ^ 2 * h ^ 2 + 2 * σ * (σ * u - y) * h := by ring
  have hba : rb ^ 2 - ra ^ 2 = s * h := by rw [hrb2, hra2, hs_diff.1]
  have hba_sq : (rb ^ 2 - ra ^ 2) ^ 2 = h ^ 2 := by
    rw [hba]
    calc
      (s * h) ^ 2 = s ^ 2 * h ^ 2 := by ring
      _ = h ^ 2 := by rw [hs_diff.2, one_mul]
  have hsqrt_id : rb - ra - (s * h) / (2 * ra) = -h ^ 2 / (2 * ra * (rb + ra) ^ 2) := by
    rw [← hba, ← hba_sq]; field_simp; ring
  calc
    (σ * (u + h) - y) ^ 2 + α * rb - ((σ * u - y) ^ 2 + α * ra)
        = ((σ * (u + h) - y) ^ 2 - (σ * u - y) ^ 2) + α * (rb - ra) := by ring
    _ = σ ^ 2 * h ^ 2 + α * (rb - ra - (s * h) / (2 * ra)) := by rw [hquad, hlin]; ring
    _ = σ ^ 2 * h ^ 2 + α * (-h ^ 2 / (2 * ra * (rb + ra) ^ 2)) := by rw [hsqrt_id]
    _ = h ^ 2 * (σ ^ 2 - α / (2 * ra * (rb + ra) ^ 2)) := by ring

/-- Active-coordinate local optimality of `halfThreshold` on the ball
$|h| \le |u| - \frac{\alpha^{2/3}}{4\sigma^{4/3}}$. -/
theorem lHalfCoord_active_local_min {α σ y h : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (ht : (3 / 4) * α ^ (2 / 3 : ℝ) < |σ ^ (1 / 3 : ℝ) * y|)
    (hh : |h| ≤ |halfThreshold α σ (σ ^ (1 / 3 : ℝ) * y)| -
      α ^ (2 / 3 : ℝ) / (4 * σ ^ (4 / 3 : ℝ))) :
    0 ≤ (σ * (halfThreshold α σ (σ ^ (1 / 3 : ℝ) * y) + h) - y) ^ 2 +
          α * Real.sqrt |halfThreshold α σ (σ ^ (1 / 3 : ℝ) * y) + h| -
        ((σ * halfThreshold α σ (σ ^ (1 / 3 : ℝ) * y) - y) ^ 2 +
          α * Real.sqrt |halfThreshold α σ (σ ^ (1 / 3 : ℝ) * y)|) := by
  obtain ⟨hpos, heq⟩ := lHalfCoord_active_diff_factor hα hσ ht hh
  rw [heq]; exact mul_nonneg (sq_nonneg h) hpos.le

/-- Strict active-coordinate local optimality of `halfThreshold` for nonzero perturbations
$h \ne 0$ satisfying $|h| \le |u| - \frac{\alpha^{2/3}}{4\sigma^{4/3}}$. -/
theorem lHalfCoord_active_strict_local_min {α σ y h : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (ht : (3 / 4) * α ^ (2 / 3 : ℝ) < |σ ^ (1 / 3 : ℝ) * y|)
    (hh : |h| ≤ |halfThreshold α σ (σ ^ (1 / 3 : ℝ) * y)| -
      α ^ (2 / 3 : ℝ) / (4 * σ ^ (4 / 3 : ℝ)))
    (hh0 : h ≠ 0) :
    0 < (σ * (halfThreshold α σ (σ ^ (1 / 3 : ℝ) * y) + h) - y) ^ 2 +
          α * Real.sqrt |halfThreshold α σ (σ ^ (1 / 3 : ℝ) * y) + h| -
        ((σ * halfThreshold α σ (σ ^ (1 / 3 : ℝ) * y) - y) ^ 2 +
          α * Real.sqrt |halfThreshold α σ (σ ^ (1 / 3 : ℝ) * y)|) := by
  obtain ⟨hpos, heq⟩ := lHalfCoord_active_diff_factor hα hσ ht hh
  rw [heq]; exact mul_pos (sq_pos_of_ne_zero hh0) hpos

/-- Exact objective value difference at `halfThreshold` relative to $0$ in the active region. -/
theorem lHalfCoord_halfThreshold_sub_sq {α σ y : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (ht : (3 / 4) * α ^ (2 / 3 : ℝ) < |σ ^ (1 / 3 : ℝ) * y|) :
    let t := σ ^ (1 / 3 : ℝ) * y
    let u := halfThreshold α σ t
    let η := σ ^ (2 / 3 : ℝ) * Real.sqrt |u|
    (σ * u - y) ^ 2 + α * Real.sqrt |u| - y ^ 2 =
      σ ^ (-(2 / 3 : ℝ)) * η ^ 2 * (2 * |t| - 3 * η ^ 2) := by
  intro t u η
  set c := σ ^ (1 / 3 : ℝ)
  have hc : 0 < c := Real.rpow_pos_of_pos hσ _
  have hc2 : c ^ 2 = σ ^ (2 / 3 : ℝ) := rpow_third_sq hσ.le
  have hc3 : c ^ 3 = σ := rpow_third_cubed hσ.le
  have hc_neg2 : σ ^ (-(2 / 3 : ℝ)) = (c ^ 2)⁻¹ := by rw [Real.rpow_neg hσ.le, ← hc2]
  set ru := Real.sqrt |u|
  have hru2 : ru ^ 2 = |u| := Real.sq_sqrt (abs_nonneg u)
  have hu2 : u ^ 2 = ru ^ 4 := by
    calc
      u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      _ = (ru ^ 2) ^ 2 := by rw [hru2]
      _ = ru ^ 4 := by ring
  have hcub := halfThreshold_cubic_eq (σ := σ) hα hσ ht
  change η ^ 3 - |t| * η + α / 4 = 0 at hcub
  have hα_eq : α = 4 * |t| * η - 4 * η ^ 3 := by linarith
  have hη_eq : η = c ^ 2 * ru := by change σ ^ (2 / 3 : ℝ) * ru = c ^ 2 * ru; rw [← hc2]
  have hut_sign : u * t = ru ^ 2 * |t| := by
    have hu_ne : u ≠ 0 := (halfThreshold_ne_zero_iff hα hσ).mpr ht
    rcases lt_or_gt_of_ne hu_ne with hu_neg | hu_pos
    · have ht_neg : t < -((3 / 4) * α ^ (2 / 3 : ℝ)) := (halfThreshold_neg_iff hα hσ).mp hu_neg
      have ht0 : t < 0 := by
        have : 0 < (3 / 4) * α ^ (2 / 3 : ℝ) := by
          have : 0 < α ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hα _; positivity
        linarith
      rw [hru2, abs_of_neg hu_neg, abs_of_neg ht0]; ring
    · have ht_pos : (3 / 4) * α ^ (2 / 3 : ℝ) < t := (halfThreshold_pos_iff hα hσ).mp hu_pos
      have ht0 : 0 < t := by
        have : 0 < (3 / 4) * α ^ (2 / 3 : ℝ) := by
          have : 0 < α ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hα _; positivity
        linarith
      rw [hru2, abs_of_pos hu_pos, abs_of_pos ht0]
  have hσuy : σ * u * y = c ^ 2 * ru ^ 2 * |t| := by
    have ht_def : t = c * y := rfl
    calc
      σ * u * y = c ^ 2 * (u * (c * y)) := by rw [← hc3]; ring
      _ = c ^ 2 * (ru ^ 2 * |t|) := by rw [← ht_def, hut_sign]
      _ = c ^ 2 * ru ^ 2 * |t| := by ring
  calc
    (σ * u - y) ^ 2 + α * Real.sqrt |u| - y ^ 2
        = σ ^ 2 * u ^ 2 - 2 * (σ * u * y) + α * ru := by ring
    _ = c ^ 6 * ru ^ 4 - 2 * (c ^ 2 * ru ^ 2 * |t|) + (4 * |t| * η - 4 * η ^ 3) * ru := by
          rw [hσuy, ← hc3, hu2, hα_eq]; ring
    _ = (c ^ 2)⁻¹ * η ^ 2 * (2 * |t| - 3 * η ^ 2) := by rw [hη_eq]; field_simp; ring
    _ = σ ^ (-(2 / 3 : ℝ)) * η ^ 2 * (2 * |t| - 3 * η ^ 2) := by rw [hc_neg2]

private lemma three_mul_eta_sq_sub_two_abs_eq {α σ t : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (ht : (3 / 4) * α ^ (2 / 3 : ℝ) < |t|) :
    let η := σ ^ (2 / 3 : ℝ) * Real.sqrt |halfThreshold α σ t|
    3 * η ^ 2 - 2 * |t| =
      2 * |t| * Real.cos (2 * ((Real.pi - halfThresholdAngle α t) / 3)) := by
  intro η
  have hη : η = 2 * Real.sqrt (|t| / 3) * Real.cos ((Real.pi - halfThresholdAngle α t) / 3) :=
    halfThreshold_eta_eq hα hσ ht
  have ht_pos : 0 ≤ |t| / 3 := by positivity
  set θ := (Real.pi - halfThresholdAngle α t) / 3
  calc
    3 * η ^ 2 - 2 * |t|
        = 3 * (4 * (Real.sqrt (|t| / 3)) ^ 2 * (Real.cos θ) ^ 2) - 2 * |t| := by rw [hη]; ring
    _ = 2 * |t| * (2 * (Real.cos θ) ^ 2 - 1) := by rw [Real.sq_sqrt ht_pos]; ring
    _ = 2 * |t| * Real.cos (2 * θ) := by rw [Real.cos_two_mul]

private lemma globalHalfCutoff_pos {α : ℝ} (hα : 0 < α) : 0 < globalHalfCutoff α := by
  rw [globalHalfCutoff_def]
  have hk54 : 0 < (54 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have ha : 0 < α ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hα _
  positivity

private lemma globalHalfCutoff_cubed {α : ℝ} (hα : 0 ≤ α) :
    (globalHalfCutoff α) ^ 3 = (27 / 32) * α ^ 2 := by
  rw [globalHalfCutoff_def, ← rpow_third_sq hα]
  have ha3 : (α ^ (1 / 3 : ℝ)) ^ 3 = α := rpow_third_cubed hα
  have hk54_3 : ((54 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 54 := rpow_third_cubed (by norm_num)
  calc
    (((54 : ℝ) ^ (1 / 3 : ℝ) / 4) * (α ^ (1 / 3 : ℝ)) ^ 2) ^ 3
        = (((54 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 / 64) * ((α ^ (1 / 3 : ℝ)) ^ 3) ^ 2 := by ring
    _ = (27 / 32) * α ^ 2 := by rw [hk54_3, ha3]; ring

private lemma three_mul_eta_sq_lt_of_lt_globalHalfCutoff {α σ t : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (ht1 : (3 / 4) * α ^ (2 / 3 : ℝ) < |t|) (ht2 : |t| < globalHalfCutoff α) :
    3 * (σ ^ (2 / 3 : ℝ) * Real.sqrt |halfThreshold α σ t|) ^ 2 < 2 * |t| := by
  have ht_pos : 0 < |t| / 3 := abs_div_three_pos hα ht1
  set r := Real.sqrt (|t| / 3)
  have hr : 0 < r := Real.sqrt_pos_of_pos ht_pos
  have hr2 : |t| = 3 * r ^ 2 := by linarith [Real.sq_sqrt ht_pos.le]
  have hcube_lt : |t| ^ 3 < (globalHalfCutoff α) ^ 3 :=
    pow_lt_pow_left₀ ht2 (abs_nonneg t) (by decide)
  rw [hr2, globalHalfCutoff_cubed hα.le] at hcube_lt
  have hr6_lt : r ^ 6 < α ^ 2 / 32 := by linarith [show (3 * r ^ 2) ^ 3 = 27 * r ^ 6 by ring]
  set z := (α / 8) / r ^ 3
  have hz_eq : (α / 8) * (|t| / 3) ^ (-(3 / 2 : ℝ)) = z := by
    rw [← inv_sqrt_pow_three_eq_rpow ht_pos.le, ← div_eq_mul_inv]
  have hz_lt1 : z < 1 := by
    obtain ⟨hφ0, _⟩ := halfThresholdAngle_mem_Ioo hα ht1
    rw [halfThresholdAngle_def, hz_eq] at hφ0; exact Real.arccos_pos.mp hφ0
  have hz_gt : Real.sqrt 2 / 2 < z := by
    have hz_sq : (Real.sqrt 2 / 2) ^ 2 < z ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        show z ^ 2 = (α ^ 2 / 64) / r ^ 6 by dsimp [z]; ring,
        div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hsqrt2_pos : 0 < Real.sqrt 2 / 2 := by positivity
    have hz_pos : 0 < z := by positivity
    nlinarith
  have hφ_lt : halfThresholdAngle α t < Real.pi / 4 := by
    rw [halfThresholdAngle_def, hz_eq]
    have hpi4 : Real.pi / 4 = Real.arccos (Real.sqrt 2 / 2) := by
      rw [← Real.cos_pi_div_four]
      exact (Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])).symm
    rw [hpi4]
    exact Real.arccos_lt_arccos (by linarith [Real.sqrt_nonneg 2]) hz_gt hz_lt1.le
  obtain ⟨hφ0, hφ_pi2⟩ := halfThresholdAngle_mem_Ioo hα ht1
  set θ := (Real.pi - halfThresholdAngle α t) / 3
  have hθ_def : θ = (Real.pi - halfThresholdAngle α t) / 3 := rfl
  have hcos2θ_neg : Real.cos (2 * θ) < 0 := by
    rw [← Real.cos_pi_div_two]
    exact Real.strictAntiOn_cos
      ⟨by linarith [Real.pi_pos, hθ_def], by linarith [Real.pi_pos, hθ_def]⟩
      ⟨by linarith [Real.pi_pos, hθ_def], by linarith [Real.pi_pos, hθ_def]⟩
      (by linarith [Real.pi_pos, hθ_def])
  have hdiff := three_mul_eta_sq_sub_two_abs_eq (σ := σ) hα hσ ht1
  have ht_abs_pos : 0 < 2 * |t| := by linarith
  have hprod_neg : 2 * |t| * Real.cos (2 * θ) < 0 := mul_neg_of_pos_of_neg ht_abs_pos hcos2θ_neg
  linarith

private lemma two_abs_lt_three_mul_eta_sq_of_gt_globalHalfCutoff {α σ t : ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (ht : globalHalfCutoff α < |t|) :
    2 * |t| < 3 * (σ ^ (2 / 3 : ℝ) * Real.sqrt |halfThreshold α σ t|) ^ 2 := by
  have ht1 : (3 / 4) * α ^ (2 / 3 : ℝ) < |t| :=
    (three_quarters_lt_globalHalfCutoff hα).trans ht
  have ht_pos : 0 < |t| / 3 := abs_div_three_pos hα ht1
  set r := Real.sqrt (|t| / 3)
  have hr : 0 < r := Real.sqrt_pos_of_pos ht_pos
  have hr2 : |t| = 3 * r ^ 2 := by linarith [Real.sq_sqrt ht_pos.le]
  have hcube_gt : (globalHalfCutoff α) ^ 3 < |t| ^ 3 :=
    pow_lt_pow_left₀ ht (globalHalfCutoff_pos hα).le (by decide)
  rw [hr2, globalHalfCutoff_cubed hα.le] at hcube_gt
  have hr6_gt : α ^ 2 / 32 < r ^ 6 := by linarith [show (3 * r ^ 2) ^ 3 = 27 * r ^ 6 by ring]
  set z := (α / 8) / r ^ 3
  have hz_eq : (α / 8) * (|t| / 3) ^ (-(3 / 2 : ℝ)) = z := by
    rw [← inv_sqrt_pow_three_eq_rpow ht_pos.le, ← div_eq_mul_inv]
  have hz_pos : 0 < z := by positivity
  have hz_lt : z < Real.sqrt 2 / 2 := by
    have hz_sq : z ^ 2 < (Real.sqrt 2 / 2) ^ 2 := by
      rw [show z ^ 2 = (α ^ 2 / 64) / r ^ 6 by dsimp [z]; ring, div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hsqrt2_pos : 0 < Real.sqrt 2 / 2 := by positivity
    nlinarith
  have hsqrt2_le1 : Real.sqrt 2 / 2 ≤ 1 := by
    have h24 : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hφ_gt : Real.pi / 4 < halfThresholdAngle α t := by
    rw [halfThresholdAngle_def, hz_eq]
    have hpi4 : Real.pi / 4 = Real.arccos (Real.sqrt 2 / 2) := by
      rw [← Real.cos_pi_div_four]
      exact (Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])).symm
    rw [hpi4]
    exact Real.arccos_lt_arccos (by linarith) hz_lt hsqrt2_le1
  obtain ⟨hφ0, hφ_pi2⟩ := halfThresholdAngle_mem_Ioo hα ht1
  set θ := (Real.pi - halfThresholdAngle α t) / 3
  have hθ_def : θ = (Real.pi - halfThresholdAngle α t) / 3 := rfl
  have hcos2θ_pos : 0 < Real.cos (2 * θ) := by
    rw [← Real.cos_pi_div_two]
    exact Real.strictAntiOn_cos
      ⟨by linarith [Real.pi_pos, hθ_def], by linarith [Real.pi_pos, hθ_def]⟩
      ⟨by linarith [Real.pi_pos, hθ_def], by linarith [Real.pi_pos, hθ_def]⟩
      (by linarith [Real.pi_pos, hθ_def])
  have hdiff := three_mul_eta_sq_sub_two_abs_eq (σ := σ) hα hσ ht1
  have ht_abs_pos : 0 < 2 * |t| := by linarith
  have hprod_pos : 0 < 2 * |t| * Real.cos (2 * θ) := mul_pos ht_abs_pos hcos2θ_pos
  linarith

/-- In the transition region $(3 / 4) \alpha^{2/3} < |\sigma^{1/3} y| <
\mathrm{globalHalfCutoff}(\alpha)$, the nonzero stationary point `halfThreshold` has strictly
larger objective value than $0$. -/
theorem lHalfCoord_zero_lt_halfThreshold_of_transition {α σ y : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (ht1 : (3 / 4) * α ^ (2 / 3 : ℝ) < |σ ^ (1 / 3 : ℝ) * y|)
    (ht2 : |σ ^ (1 / 3 : ℝ) * y| < globalHalfCutoff α) :
    y ^ 2 < (σ * halfThreshold α σ (σ ^ (1 / 3 : ℝ) * y) - y) ^ 2 +
      α * Real.sqrt |halfThreshold α σ (σ ^ (1 / 3 : ℝ) * y)| := by
  have hval := lHalfCoord_halfThreshold_sub_sq hα hσ ht1
  dsimp only at hval
  set t := σ ^ (1 / 3 : ℝ) * y
  set u := halfThreshold α σ t
  set η := σ ^ (2 / 3 : ℝ) * Real.sqrt |u|
  have hlt := three_mul_eta_sq_lt_of_lt_globalHalfCutoff (σ := σ) hα hσ ht1 ht2
  have hu_ne : u ≠ 0 := (halfThreshold_ne_zero_iff hα hσ).mpr ht1
  have hη_pos : 0 < η := mul_pos (Real.rpow_pos_of_pos hσ _)
    (Real.sqrt_pos_of_pos (abs_pos.mpr hu_ne))
  have hσ_pos : 0 < σ ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hσ _
  have hrhs_pos : 0 < σ ^ (-(2 / 3 : ℝ)) * η ^ 2 * (2 * |t| - 3 * η ^ 2) :=
    mul_pos (mul_pos hσ_pos (sq_pos_of_pos hη_pos)) (by linarith)
  linarith

private lemma globalHalfCutoff_eq_three_halves_sq {α : ℝ} (hα : 0 < α) :
    globalHalfCutoff α = (3 / 2) * ((α / 2) ^ (1 / 3 : ℝ)) ^ 2 := by
  set β := (α / 2) ^ (1 / 3 : ℝ)
  have hβ : 0 < β := Real.rpow_pos_of_pos (by positivity) _
  have hβ3 : β ^ 3 = α / 2 := rpow_third_cubed (by positivity)
  set lhs := globalHalfCutoff α
  set rhs := (3 / 2) * β ^ 2
  have hlhs_pos : 0 < lhs := globalHalfCutoff_pos hα
  have hrhs_pos : 0 < rhs := by positivity
  have hcube : lhs ^ 3 = rhs ^ 3 := by
    have h1 : lhs ^ 3 = (27 / 32) * α ^ 2 := globalHalfCutoff_cubed hα.le
    have h2 : rhs ^ 3 = (27 / 32) * α ^ 2 := by
      calc
        ((3 / 2) * β ^ 2) ^ 3 = (27 / 8) * (β ^ 3) ^ 2 := by ring
        _ = (27 / 32) * α ^ 2 := by rw [hβ3]; ring
    rw [h1, h2]
  have hfac : (lhs - rhs) * (lhs ^ 2 + lhs * rhs + rhs ^ 2) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with hsub | hquad
  · exact sub_eq_zero.mp hsub
  · exfalso; linarith [show 0 < lhs ^ 2 + lhs * rhs + rhs ^ 2 by positivity]

private lemma lHalfCoord_quartic_decomp {α σ y x : ℝ} (hσ : 0 < σ) :
    let c := σ ^ (1 / 3 : ℝ)
    let ξ := c ^ 2 * Real.sqrt |x|
    (σ * x - y) ^ 2 + α * Real.sqrt |x| - y ^ 2 =
      2 * σ * (|x * y| - x * y) + (c ^ 2)⁻¹ * (ξ ^ 4 - 2 * |c * y| * ξ ^ 2 + α * ξ) := by
  intro c ξ
  have hc : 0 < c := Real.rpow_pos_of_pos hσ _
  have hc3 : c ^ 3 = σ := rpow_third_cubed hσ.le
  set rx := Real.sqrt |x|
  have hrx2 : rx ^ 2 = |x| := Real.sq_sqrt (abs_nonneg x)
  have hx2 : x ^ 2 = rx ^ 4 := by
    calc
      x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      _ = (rx ^ 2) ^ 2 := by rw [hrx2]
      _ = rx ^ 4 := by ring
  have hξ_def : ξ = c ^ 2 * rx := rfl
  have habs_cy : |c * y| = c * |y| := by rw [abs_mul, abs_of_pos hc]
  have habs_xy : |x * y| = rx ^ 2 * |y| := by rw [abs_mul, hrx2]
  rw [← hc3, habs_cy, habs_xy, hξ_def]
  have h1 : (c ^ 3 * x - y) ^ 2 + α * rx - y ^ 2 =
      c ^ 6 * rx ^ 4 - 2 * c ^ 3 * x * y + α * rx := by
    calc
      (c ^ 3 * x - y) ^ 2 + α * rx - y ^ 2
          = c ^ 6 * x ^ 2 - 2 * c ^ 3 * x * y + α * rx := by ring
      _ = c ^ 6 * rx ^ 4 - 2 * c ^ 3 * x * y + α * rx := by rw [hx2]
  rw [h1]; field_simp; ring

/-- `globalHalfThreshold α σ (σ ^ (1 / 3 : ℝ) * y)` is a global minimizer of
$x \mapsto (\sigma x - y)^2 + \alpha \sqrt{|x|}$ over $\mathbb{R}$ for every $y \in \mathbb{R}$. -/
theorem lHalfCoord_globalMin {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) (y x : ℝ) :
    (σ * globalHalfThreshold α σ (σ ^ (1 / 3 : ℝ) * y) - y) ^ 2 +
        α * Real.sqrt |globalHalfThreshold α σ (σ ^ (1 / 3 : ℝ) * y)| ≤
      (σ * x - y) ^ 2 + α * Real.sqrt |x| := by
  set c := σ ^ (1 / 3 : ℝ)
  have hc : 0 < c := Real.rpow_pos_of_pos hσ _
  have hc2 : c ^ 2 = σ ^ (2 / 3 : ℝ) := rpow_third_sq hσ.le
  set t := c * y
  set ξ := c ^ 2 * Real.sqrt |x|
  have hξ : 0 ≤ ξ := by positivity
  have hxy_ge : 0 ≤ 2 * σ * (|x * y| - x * y) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (le_abs_self (x * y)))
  have hdecomp := lHalfCoord_quartic_decomp (α := α) (y := y) (x := x) hσ
  change (σ * x - y) ^ 2 + α * Real.sqrt |x| - y ^ 2 =
    2 * σ * (|x * y| - x * y) + (c ^ 2)⁻¹ * (ξ ^ 4 - 2 * |t| * ξ ^ 2 + α * ξ) at hdecomp
  rcases le_or_gt |t| (globalHalfCutoff α) with hle | hgt
  · rw [globalHalfThreshold_of_le hle, mul_zero, zero_sub, neg_sq, abs_zero, Real.sqrt_zero,
      mul_zero, add_zero]
    set β := (α / 2) ^ (1 / 3 : ℝ)
    have hβ : 0 < β := Real.rpow_pos_of_pos (by positivity) _
    have hβ3 : α = 2 * β ^ 3 := by linarith [rpow_third_cubed (x := α / 2) (by positivity)]
    have hcut : globalHalfCutoff α = (3 / 2) * β ^ 2 := globalHalfCutoff_eq_three_halves_sq hα
    have hpoly : ξ ^ 4 - 2 * |t| * ξ ^ 2 + α * ξ =
        ξ * (ξ - β) ^ 2 * (ξ + 2 * β) + 2 * ξ ^ 2 * (globalHalfCutoff α - |t|) := by
      rw [hcut, hβ3]; ring
    have hpoly_nn : 0 ≤ ξ ^ 4 - 2 * |t| * ξ ^ 2 + α * ξ := by
      rw [hpoly]
      have h1 : 0 ≤ ξ * (ξ - β) ^ 2 * (ξ + 2 * β) := by positivity
      have h2 : 0 ≤ 2 * ξ ^ 2 * (globalHalfCutoff α - |t|) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hle)
      linarith
    have hrhs_nn : 0 ≤ 2 * σ * (|x * y| - x * y) +
        (c ^ 2)⁻¹ * (ξ ^ 4 - 2 * |t| * ξ ^ 2 + α * ξ) :=
      add_nonneg hxy_ge (mul_nonneg (by positivity) hpoly_nn)
    linarith
  · have ht1 : (3 / 4) * α ^ (2 / 3 : ℝ) < |t| :=
      (three_quarters_lt_globalHalfCutoff hα).trans hgt
    have heq_ght : globalHalfThreshold α σ t = halfThreshold α σ t := by
      rw [globalHalfThreshold_of_gt hgt, halfThreshold_of_gt ht1]
    rw [heq_ght]
    set u := halfThreshold α σ t
    set η := σ ^ (2 / 3 : ℝ) * Real.sqrt |u|
    have hη : 0 < η := mul_pos (Real.rpow_pos_of_pos hσ _)
      (Real.sqrt_pos_of_pos (abs_pos.mpr ((halfThreshold_ne_zero_iff hα hσ).mpr ht1)))
    have hval := lHalfCoord_halfThreshold_sub_sq hα hσ ht1
    change (σ * u - y) ^ 2 + α * Real.sqrt |u| - y ^ 2 =
      σ ^ (-(2 / 3 : ℝ)) * η ^ 2 * (2 * |t| - 3 * η ^ 2) at hval
    have hc_neg2 : σ ^ (-(2 / 3 : ℝ)) = (c ^ 2)⁻¹ := by rw [Real.rpow_neg hσ.le, ← hc2]
    rw [hc_neg2] at hval
    have hcub := halfThreshold_cubic_eq (σ := σ) hα hσ ht1
    change η ^ 3 - |t| * η + α / 4 = 0 at hcub
    have hα_eq : α = 4 * |t| * η - 4 * η ^ 3 := by linarith
    have h3η2 : 2 * |t| < 3 * η ^ 2 :=
      two_abs_lt_three_mul_eta_sq_of_gt_globalHalfCutoff hα hσ hgt
    have hpoly_diff : (ξ ^ 4 - 2 * |t| * ξ ^ 2 + α * ξ) - η ^ 2 * (2 * |t| - 3 * η ^ 2) =
        (ξ - η) ^ 2 * (ξ ^ 2 + 2 * η * ξ + (3 * η ^ 2 - 2 * |t|)) := by rw [hα_eq]; ring
    have hquad_pos : 0 < ξ ^ 2 + 2 * η * ξ + (3 * η ^ 2 - 2 * |t|) := by
      have : 0 ≤ ξ ^ 2 + 2 * η * ξ := by positivity
      linarith
    have hdiff_nn : 0 ≤ (c ^ 2)⁻¹ * ((ξ - η) ^ 2 * (ξ ^ 2 + 2 * η * ξ + (3 * η ^ 2 - 2 * |t|))) :=
      mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) hquad_pos.le)
    have htot : (σ * x - y) ^ 2 + α * Real.sqrt |x| -
        ((σ * u - y) ^ 2 + α * Real.sqrt |u|) =
        2 * σ * (|x * y| - x * y) +
          (c ^ 2)⁻¹ * ((ξ - η) ^ 2 * (ξ ^ 2 + 2 * η * ξ + (3 * η ^ 2 - 2 * |t|))) := by
      have : (σ * x - y) ^ 2 + α * Real.sqrt |x| - ((σ * u - y) ^ 2 + α * Real.sqrt |u|) =
          ((σ * x - y) ^ 2 + α * Real.sqrt |x| - y ^ 2) -
            ((σ * u - y) ^ 2 + α * Real.sqrt |u| - y ^ 2) := by ring
      rw [this, hdecomp, hval, ← hpoly_diff]; ring
    linarith

/-- Away from the transition boundary $|\sigma^{1/3} y| = \mathrm{globalHalfCutoff}(\alpha)$,
`globalHalfThreshold α σ (σ ^ (1 / 3 : ℝ) * y)` is the unique global minimizer of
$x \mapsto (\sigma x - y)^2 + \alpha \sqrt{|x|}$. -/
theorem lHalfCoord_eq_globalHalfThreshold_of_isMin {α σ y u' : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hne : |σ ^ (1 / 3 : ℝ) * y| ≠ globalHalfCutoff α)
    (hmin : ∀ x : ℝ, (σ * u' - y) ^ 2 + α * Real.sqrt |u'| ≤
      (σ * x - y) ^ 2 + α * Real.sqrt |x|) :
    u' = globalHalfThreshold α σ (σ ^ (1 / 3 : ℝ) * y) := by
  set c := σ ^ (1 / 3 : ℝ)
  have hc : 0 < c := Real.rpow_pos_of_pos hσ _
  have hc2 : c ^ 2 = σ ^ (2 / 3 : ℝ) := rpow_third_sq hσ.le
  set t := c * y
  set ξ := c ^ 2 * Real.sqrt |u'|
  have hξ : 0 ≤ ξ := by positivity
  have hxy_ge : 0 ≤ 2 * σ * (|u' * y| - u' * y) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (le_abs_self (u' * y)))
  have hdecomp := lHalfCoord_quartic_decomp (α := α) (y := y) (x := u') hσ
  change (σ * u' - y) ^ 2 + α * Real.sqrt |u'| - y ^ 2 =
    2 * σ * (|u' * y| - u' * y) + (c ^ 2)⁻¹ * (ξ ^ 4 - 2 * |t| * ξ ^ 2 + α * ξ) at hdecomp
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [globalHalfThreshold_of_le hlt.le]
    have hle0 := hmin 0
    rw [mul_zero, zero_sub, neg_sq, abs_zero, Real.sqrt_zero, mul_zero, add_zero] at hle0
    set β := (α / 2) ^ (1 / 3 : ℝ)
    have hβ : 0 < β := Real.rpow_pos_of_pos (by positivity) _
    have hβ3 : α = 2 * β ^ 3 := by linarith [rpow_third_cubed (x := α / 2) (by positivity)]
    have hcut : globalHalfCutoff α = (3 / 2) * β ^ 2 := globalHalfCutoff_eq_three_halves_sq hα
    have hpoly : ξ ^ 4 - 2 * |t| * ξ ^ 2 + α * ξ =
        ξ * (ξ - β) ^ 2 * (ξ + 2 * β) + 2 * ξ ^ 2 * (globalHalfCutoff α - |t|) := by
      rw [hcut, hβ3]; ring
    have h1 : 0 ≤ (c ^ 2)⁻¹ * (ξ * (ξ - β) ^ 2 * (ξ + 2 * β)) := by positivity
    have h2 : (c ^ 2)⁻¹ * (2 * ξ ^ 2 * (globalHalfCutoff α - |t|)) ≤ 0 := by
      rw [hpoly] at hdecomp; linarith
    have hgap_pos : 0 < (c ^ 2)⁻¹ * (2 * (globalHalfCutoff α - |t|)) := by
      have : 0 < globalHalfCutoff α - |t| := sub_pos.mpr hlt
      positivity
    have hξ2_le : ξ ^ 2 ≤ 0 := by
      by_contra hpos; push Not at hpos
      linarith [mul_pos hpos hgap_pos]
    have hξ0 : ξ = 0 := sq_eq_zero_iff.mp (le_antisymm hξ2_le (sq_nonneg ξ))
    have hsqrt0 : Real.sqrt |u'| = 0 := by
      rcases mul_eq_zero.mp hξ0 with hc20 | hs0
      · exfalso; exact (ne_of_gt (sq_pos_of_pos hc)) hc20
      · exact hs0
    have habs0 : |u'| = 0 := by rw [← Real.sq_sqrt (abs_nonneg u'), hsqrt0]; norm_num
    exact abs_eq_zero.mp habs0
  · have ht1 : (3 / 4) * α ^ (2 / 3 : ℝ) < |t| :=
      (three_quarters_lt_globalHalfCutoff hα).trans hgt
    have heq_ght : globalHalfThreshold α σ t = halfThreshold α σ t := by
      rw [globalHalfThreshold_of_gt hgt, halfThreshold_of_gt ht1]
    rw [heq_ght]
    set u := halfThreshold α σ t
    have hleu := hmin u
    set η := σ ^ (2 / 3 : ℝ) * Real.sqrt |u|
    have hu_ne : u ≠ 0 := (halfThreshold_ne_zero_iff hα hσ).mpr ht1
    have hη : 0 < η := mul_pos (Real.rpow_pos_of_pos hσ _)
      (Real.sqrt_pos_of_pos (abs_pos.mpr hu_ne))
    have hval := lHalfCoord_halfThreshold_sub_sq hα hσ ht1
    change (σ * u - y) ^ 2 + α * Real.sqrt |u| - y ^ 2 =
      σ ^ (-(2 / 3 : ℝ)) * η ^ 2 * (2 * |t| - 3 * η ^ 2) at hval
    have hc_neg2 : σ ^ (-(2 / 3 : ℝ)) = (c ^ 2)⁻¹ := by rw [Real.rpow_neg hσ.le, ← hc2]
    rw [hc_neg2] at hval
    have hcub := halfThreshold_cubic_eq (σ := σ) hα hσ ht1
    change η ^ 3 - |t| * η + α / 4 = 0 at hcub
    have hα_eq : α = 4 * |t| * η - 4 * η ^ 3 := by linarith
    have h3η2 : 2 * |t| < 3 * η ^ 2 :=
      two_abs_lt_three_mul_eta_sq_of_gt_globalHalfCutoff hα hσ hgt
    have hpoly_diff : (ξ ^ 4 - 2 * |t| * ξ ^ 2 + α * ξ) - η ^ 2 * (2 * |t| - 3 * η ^ 2) =
        (ξ - η) ^ 2 * (ξ ^ 2 + 2 * η * ξ + (3 * η ^ 2 - 2 * |t|)) := by rw [hα_eq]; ring
    have hquad_pos : 0 < ξ ^ 2 + 2 * η * ξ + (3 * η ^ 2 - 2 * |t|) := by
      have : 0 ≤ ξ ^ 2 + 2 * η * ξ := by positivity
      linarith
    have htot : (σ * u' - y) ^ 2 + α * Real.sqrt |u'| -
        ((σ * u - y) ^ 2 + α * Real.sqrt |u|) =
        2 * σ * (|u' * y| - u' * y) +
          (c ^ 2)⁻¹ * ((ξ - η) ^ 2 * (ξ ^ 2 + 2 * η * ξ + (3 * η ^ 2 - 2 * |t|))) := by
      have : (σ * u' - y) ^ 2 + α * Real.sqrt |u'| - ((σ * u - y) ^ 2 + α * Real.sqrt |u|) =
          ((σ * u' - y) ^ 2 + α * Real.sqrt |u'| - y ^ 2) -
            ((σ * u - y) ^ 2 + α * Real.sqrt |u| - y ^ 2) := by ring
      rw [this, hdecomp, hval, ← hpoly_diff]; ring
    have hterm2_nn : 0 ≤ (c ^ 2)⁻¹ *
        ((ξ - η) ^ 2 * (ξ ^ 2 + 2 * η * ξ + (3 * η ^ 2 - 2 * |t|))) :=
      mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) hquad_pos.le)
    have hxy_zero : 2 * σ * (|u' * y| - u' * y) = 0 := by linarith
    have hterm2_zero : (c ^ 2)⁻¹ *
        ((ξ - η) ^ 2 * (ξ ^ 2 + 2 * η * ξ + (3 * η ^ 2 - 2 * |t|))) = 0 := by linarith
    have hξη : ξ = η := by
      have hprod0 : (ξ - η) ^ 2 * (ξ ^ 2 + 2 * η * ξ + (3 * η ^ 2 - 2 * |t|)) = 0 := by
        rcases mul_eq_zero.mp hterm2_zero with hc0 | hp
        · exfalso; exact (ne_of_gt (by positivity : 0 < (c ^ 2)⁻¹)) hc0
        · exact hp
      rcases mul_eq_zero.mp hprod0 with hsq0 | hq0
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      · exfalso; linarith
    have hsqrt_eq : Real.sqrt |u'| = Real.sqrt |u| := by
      have hη_c : η = c ^ 2 * Real.sqrt |u| := by
        change σ ^ (2 / 3 : ℝ) * Real.sqrt |u| = c ^ 2 * Real.sqrt |u|; rw [← hc2]
      rw [hη_c] at hξη
      exact mul_left_cancel₀ (ne_of_gt (sq_pos_of_pos hc)) hξη
    have habs_eq : |u'| = |u| := by
      rw [← Real.sq_sqrt (abs_nonneg u'), ← Real.sq_sqrt (abs_nonneg u), hsqrt_eq]
    have huy_nonneg : 0 ≤ u' * y := by
      have hsub0 : |u' * y| - u' * y = 0 := by
        rcases mul_eq_zero.mp hxy_zero with h2σ | hs
        · exfalso; linarith
        · exact hs
      rw [← sub_eq_zero.mp hsub0]; exact abs_nonneg _
    have huy_pos : 0 < u * y := by
      rcases lt_or_gt_of_ne hu_ne with hu_neg | hu_pos
      · have ht_neg : c * y < -((3 / 4) * α ^ (2 / 3 : ℝ)) :=
          (halfThreshold_neg_iff hα hσ).mp hu_neg
        have hcy_neg : c * y < 0 := by
          have : 0 < (3 / 4) * α ^ (2 / 3 : ℝ) := by
            have : 0 < α ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hα _; positivity
          linarith
        have hy_neg : y < 0 := by
          by_contra hy; push Not at hy; linarith [mul_nonneg hc.le hy]
        exact mul_pos_of_neg_of_neg hu_neg hy_neg
      · have ht_pos : (3 / 4) * α ^ (2 / 3 : ℝ) < c * y :=
          (halfThreshold_pos_iff hα hσ).mp hu_pos
        have hcy_pos : 0 < c * y := by
          have : 0 < (3 / 4) * α ^ (2 / 3 : ℝ) := by
            have : 0 < α ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hα _; positivity
          linarith
        have hy_pos : 0 < y := by
          by_contra hy; push Not at hy; linarith [mul_nonpos_of_nonneg_of_nonpos hc.le hy]
        exact mul_pos hu_pos hy_pos
    rcases abs_eq_abs.mp habs_eq with hsame | hopp
    · exact hsame
    · exfalso; rw [hopp, neg_mul] at huy_nonneg; linarith

end Papers.arxiv_2506_11379
