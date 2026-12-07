module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaohan Li, Yunpeng Shi, Gilad Lerman,
   "Cycle-Sync: Robust Global Camera Pose Estimation through Enhanced Cycle-Consistent
   Synchronization", arXiv:2511.02329 (v1), https://arxiv.org/abs/2511.02329. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02329.SphericalCone

import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Gram-Cone Perturbation and Clean-Edge Cycle-Inconsistency Stability Bound

This module establishes the Lipschitz perturbation bounds ($6\delta$ in general and $4\delta$ on a
clean edge) for the unnormalized Gram-cone coordinate
$\langle \gamma_{ij}, \gamma_{ki} \rangle - \langle \gamma_{ij}, \gamma_{jk} \rangle
\langle \gamma_{jk}, \gamma_{ki} \rangle$, together with the clean-edge cycle-inconsistency
stability bound $\tilde d_{ij,k} \le C_\alpha (\tilde s_{ik}^* + \tilde s_{jk}^*)$ on
well-shaped triangles ($\alpha < \angle(\gamma_{ik}, -\gamma_{kj}) < \pi - \alpha$) from
Appendix A (`thm:dijk`) of `arXiv:2511.02329v1`.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2511_02329

/-! ### 1. Gram-Cone Coordinate Perturbation Bounds -/

private lemma abs_inner_sub_inner_le
    {u v u' v' : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hu' : ‖u'‖ = 1) (hv' : ‖v'‖ = 1) :
    |⟪u', v'⟫ - ⟪u, v⟫| ≤ ‖u - u'‖ + ‖v - v'‖ := by
  have hid : ⟪u', v'⟫ - ⟪u, v⟫ =
      (1 / 2 : ℝ) * (⟪u' - u, v' + v⟫ + ⟪u' + u, v' - v⟫) := by
    rw [inner_sub_left, inner_add_right, inner_add_right, inner_add_left, inner_sub_right,
      inner_sub_right]
    ring
  have h1 : |⟪u' - u, v' + v⟫| ≤ 2 * ‖u - u'‖ := by
    calc |⟪u' - u, v' + v⟫| ≤ ‖u' - u‖ * ‖v' + v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u' - u‖ * (‖v'‖ + ‖v‖) := by gcongr; exact norm_add_le _ _
      _ = 2 * ‖u - u'‖ := by rw [hv', hv, norm_sub_rev]; ring
  have h2 : |⟪u' + u, v' - v⟫| ≤ 2 * ‖v - v'‖ := by
    calc |⟪u' + u, v' - v⟫| ≤ ‖u' + u‖ * ‖v' - v‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖u'‖ + ‖u‖) * ‖v' - v‖ := by gcongr; exact norm_add_le _ _
      _ = 2 * ‖v - v'‖ := by rw [hu', hu, norm_sub_rev]; ring
  rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have htri : |⟪u' - u, v' + v⟫ + ⟪u' + u, v' - v⟫| ≤
      2 * ‖u - u'‖ + 2 * ‖v - v'‖ :=
    (abs_add_le _ _).trans (add_le_add h1 h2)
  linarith

private lemma abs_gramConeCoord_sub_le
    {u v w u' v' w' : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hu' : ‖u'‖ = 1) (hv' : ‖v'‖ = 1) (hw' : ‖w'‖ = 1) :
    |(⟪u', w'⟫ - ⟪u', v'⟫ * ⟪v', w'⟫) - (⟪u, w⟫ - ⟪u, v⟫ * ⟪v, w⟫)| ≤
      2 * ‖u - u'‖ + 2 * ‖v - v'‖ + 2 * ‖w - w'‖ := by
  have hid : (⟪u', w'⟫ - ⟪u', v'⟫ * ⟪v', w'⟫) - (⟪u, w⟫ - ⟪u, v⟫ * ⟪v, w⟫) =
      (⟪u', w'⟫ - ⟪u, w⟫) -
        (1 / 2 : ℝ) * ((⟪u', v'⟫ - ⟪u, v⟫) * (⟪v', w'⟫ + ⟪v, w⟫) +
          (⟪u', v'⟫ + ⟪u, v⟫) * (⟪v', w'⟫ - ⟪v, w⟫)) := by
    ring
  have huw : |⟪u', w'⟫ - ⟪u, w⟫| ≤ ‖u - u'‖ + ‖w - w'‖ :=
    abs_inner_sub_inner_le hu hw hu' hw'
  have huv : |⟪u', v'⟫ - ⟪u, v⟫| ≤ ‖u - u'‖ + ‖v - v'‖ :=
    abs_inner_sub_inner_le hu hv hu' hv'
  have hvw : |⟪v', w'⟫ - ⟪v, w⟫| ≤ ‖v - v'‖ + ‖w - w'‖ :=
    abs_inner_sub_inner_le hv hw hv' hw'
  have hb_vw : |⟪v', w'⟫ + ⟪v, w⟫| ≤ 2 := by
    calc |⟪v', w'⟫ + ⟪v, w⟫| ≤ |⟪v', w'⟫| + |⟪v, w⟫| := abs_add_le _ _
      _ ≤ ‖v'‖ * ‖w'‖ + ‖v‖ * ‖w‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ = 2 := by rw [hv', hw', hv, hw]; norm_num
  have hb_uv : |⟪u', v'⟫ + ⟪u, v⟫| ≤ 2 := by
    calc |⟪u', v'⟫ + ⟪u, v⟫| ≤ |⟪u', v'⟫| + |⟪u, v⟫| := abs_add_le _ _
      _ ≤ ‖u'‖ * ‖v'‖ + ‖u‖ * ‖v‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ = 2 := by rw [hu', hv', hu, hv]; norm_num
  have hprod : |(⟪u', v'⟫ - ⟪u, v⟫) * (⟪v', w'⟫ + ⟪v, w⟫) +
      (⟪u', v'⟫ + ⟪u, v⟫) * (⟪v', w'⟫ - ⟪v, w⟫)| ≤
      (‖u - u'‖ + ‖v - v'‖) * 2 + 2 * (‖v - v'‖ + ‖w - w'‖) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul huv hb_vw (abs_nonneg _) (by positivity)
    · rw [abs_mul]
      exact mul_le_mul hb_uv hvw (abs_nonneg _) (by positivity)
  rw [hid]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-- General Lipschitz perturbation bound ($6\delta$) for the unnormalized Gram-cone coordinate
$\langle \gamma_{ij}, \gamma_{ki} \rangle - \langle \gamma_{ij}, \gamma_{jk} \rangle
\langle \gamma_{jk}, \gamma_{ki} \rangle$ under unit-vector perturbations bounded by `δ`. -/
theorem gram_cone_coord_perturbation_le
    {γij γjk γki γijStar γjkStar γkiStar : EuclideanSpace ℝ (Fin 3)} {δ : ℝ}
    (hγij : ‖γij‖ = 1) (hγjk : ‖γjk‖ = 1) (hγki : ‖γki‖ = 1)
    (hγijStar : ‖γijStar‖ = 1) (hγjkStar : ‖γjkStar‖ = 1) (hγkiStar : ‖γkiStar‖ = 1)
    (hδij : ‖γij - γijStar‖ ≤ δ) (hδjk : ‖γjk - γjkStar‖ ≤ δ) (hδki : ‖γki - γkiStar‖ ≤ δ) :
    |(⟪γijStar, γkiStar⟫ - ⟪γijStar, γjkStar⟫ * ⟪γjkStar, γkiStar⟫) -
      (⟪γij, γki⟫ - ⟪γij, γjk⟫ * ⟪γjk, γki⟫)| ≤ 6 * δ := by
  have h := abs_gramConeCoord_sub_le hγij hγjk hγki hγijStar hγjkStar hγkiStar
  linarith

/-- Clean-edge Lipschitz perturbation bound ($4\delta$) for the unnormalized Gram-cone coordinate
when `γij = γijStar`. -/
theorem gram_cone_coord_perturbation_le_of_eq
    {γij γjk γki γjkStar γkiStar : EuclideanSpace ℝ (Fin 3)} {δ : ℝ}
    (hγij : ‖γij‖ = 1) (hγjk : ‖γjk‖ = 1) (hγki : ‖γki‖ = 1)
    (hγjkStar : ‖γjkStar‖ = 1) (hγkiStar : ‖γkiStar‖ = 1)
    (hδjk : ‖γjk - γjkStar‖ ≤ δ) (hδki : ‖γki - γkiStar‖ ≤ δ) :
    |(⟪γij, γkiStar⟫ - ⟪γij, γjkStar⟫ * ⟪γjkStar, γkiStar⟫) -
      (⟪γij, γki⟫ - ⟪γij, γjk⟫ * ⟪γjk, γki⟫)| ≤ 4 * δ := by
  have h := abs_gramConeCoord_sub_le hγij hγjk hγki hγij hγjkStar hγkiStar
  rw [sub_self, norm_zero, mul_zero, zero_add] at h
  linarith

/-! ### 2. Clean-Edge Cycle-Inconsistency Stability Bound -/

/-- Positivity of `stabilityConst α` for `0 < α < π`. -/
theorem stabilityConst_pos {α : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi) :
    0 < stabilityConst α := by
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ
  have hcs := Real.sin_sq_add_cos_sq α
  have hcos_sq : Real.cos α ^ 2 < 1 := by nlinarith only [hcs, sq_pos_of_pos hsin_pos]
  have hsqrt_gt : 1 < Real.sqrt (5 - 4 * Real.cos α ^ 2) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hcos_ge : -1 ≤ Real.cos α := Real.neg_one_le_cos α
  have hnum : 0 < 2 * (Real.cos α + Real.sqrt (5 - 4 * Real.cos α ^ 2)) := by linarith
  rw [stabilityConst_def]
  exact div_pos hnum (sq_pos_of_pos hsin_pos)

/-- Polynomial lower bound on `stabilityConst α` for `0 < α < π / 2`:
`2 * (Real.cos α + 1 + (6 / 5) * Real.sin α ^ 2) / Real.sin α ^ 2 ≤ stabilityConst α`. -/
theorem stabilityConst_ge_poly {α : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi / 2) :
    2 * (Real.cos α + 1 + (6 / 5) * Real.sin α ^ 2) / Real.sin α ^ 2 ≤ stabilityConst α := by
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  have hcs := Real.sin_sq_add_cos_sq α
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hαπ⟩
  have hs2_lt : Real.sin α ^ 2 < 1 := by nlinarith only [hcs, sq_pos_of_pos hcos_pos]
  have hsq_le : (1 + (6 / 5 : ℝ) * Real.sin α ^ 2) ^ 2 ≤ 5 - 4 * Real.cos α ^ 2 := by
    nlinarith only [hcs, sq_pos_of_pos hsin_pos, hs2_lt]
  have hsqrt_le : 1 + (6 / 5 : ℝ) * Real.sin α ^ 2 ≤ Real.sqrt (5 - 4 * Real.cos α ^ 2) :=
    Real.le_sqrt_of_sq_le hsq_le
  rw [stabilityConst_def]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

private lemma poly_A_nonneg (s : ℝ) :
    0 ≤ 16 - (126 / 5 : ℝ) * s + (56 / 5) * s ^ 2 - (63 / 25) * s ^ 3 + (639 / 400) * s ^ 4 := by
  have h1 : 0 ≤ 16 - (126 / 5 : ℝ) * s + 10 * s ^ 2 := by
    nlinarith only [sq_nonneg (s - 63 / 50)]
  have h2 : 0 ≤ (6 / 5 : ℝ) - (63 / 25) * s + (639 / 400) * s ^ 2 := by
    nlinarith only [sq_nonneg (s - 56 / 71)]
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  have hA_eq :
      16 - (126 / 5 : ℝ) * s + (56 / 5) * s ^ 2 - (63 / 25) * s ^ 3 + (639 / 400) * s ^ 4 =
        (16 - (126 / 5 : ℝ) * s + 10 * s ^ 2) +
          s ^ 2 * ((6 / 5 : ℝ) - (63 / 25) * s + (639 / 400) * s ^ 2) := by
    ring
  rw [hA_eq]
  nlinarith only [h1, h2, hs2]

private lemma poly_B_nonneg_of_le {s : ℝ} (hs45 : s ≤ 4 / 5) :
    0 ≤ 16 - (126 / 5 : ℝ) * s + (96 / 5) * s ^ 2 - (378 / 25) * s ^ 3 := by
  obtain ⟨t, ht_eq⟩ : ∃ t : ℝ, t = 4 / 5 - s := ⟨4 / 5 - s, rfl⟩
  have ht : 0 ≤ t := by linarith
  have hs_eq : s = 4 / 5 - t := by linarith
  rw [hs_eq]
  have hq : 0 ≤ (11319 / 625 : ℝ) + (114 / 125) * t + (3 / 25) * t ^ 2 +
      15 * (t - 3 / 5) ^ 2 := by
    nlinarith only [ht, sq_nonneg t, sq_nonneg (t - 3 / 5)]
  have hB_eq :
      16 - (126 / 5 : ℝ) * (4 / 5 - t) + (96 / 5) * (4 / 5 - t) ^ 2 -
          (378 / 25) * (4 / 5 - t) ^ 3 =
        (1208 / 3125 : ℝ) + t * ((11319 / 625 : ℝ) + (114 / 125) * t +
          (3 / 25) * t ^ 2 + 15 * (t - 3 / 5) ^ 2) := by
    ring
  rw [hB_eq]
  nlinarith only [ht, hq]

private lemma poly_AB_nonneg_of_gt {s : ℝ} (hs45 : 4 / 5 < s) (hs_lt : s < 1) :
    0 ≤ (16 - (126 / 5 : ℝ) * s + (56 / 5) * s ^ 2 - (63 / 25) * s ^ 3 + (639 / 400) * s ^ 4) +
      ((13 - 12 * s) / 5) *
        (16 - (126 / 5 : ℝ) * s + (96 / 5) * s ^ 2 - (378 / 25) * s ^ 3) := by
  obtain ⟨r, hr_eq⟩ : ∃ r : ℝ, r = 1 - s := ⟨1 - s, rfl⟩
  have hr0 : 0 < r := by linarith
  have hr5 : r < 1 / 5 := by linarith
  have hs_eq : s = 1 - r := by linarith
  rw [hs_eq]
  have h1 : 0 ≤ (107 / 2000 : ℝ) - (943 / 500) * r + 20 * r ^ 2 := by
    nlinarith only [sq_nonneg (r - 943 / 20000)]
  have h2 : 0 ≤ (65177 / 1000 : ℝ) - (6363 / 100) * r + (75771 / 2000) * r ^ 2 := by
    nlinarith only [hr0, hr5, sq_nonneg r]
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  have hQ_eq :
      (16 - (126 / 5 : ℝ) * (1 - r) + (56 / 5) * (1 - r) ^ 2 -
          (63 / 25) * (1 - r) ^ 3 + (639 / 400) * (1 - r) ^ 4) +
        ((13 - 12 * (1 - r)) / 5) *
          (16 - (126 / 5 : ℝ) * (1 - r) + (96 / 5) * (1 - r) ^ 2 -
            (378 / 25) * (1 - r) ^ 3) =
        ((107 / 2000 : ℝ) - (943 / 500) * r + 20 * r ^ 2) +
          r ^ 2 * ((65177 / 1000 : ℝ) - (6363 / 100) * r + (75771 / 2000) * r ^ 2) := by
    ring
  rw [hQ_eq]
  nlinarith only [h1, h2, hr2]

private lemma eta0_le_sin_sub {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) :
    let η₀ := (63 / 20 : ℝ) * s ^ 2 / (2 * (c + 1 + (6 / 5) * s ^ 2))
    η₀ ≤ s * (1 - η₀ ^ 2 / 2) - c * η₀ := by
  dsimp only
  have hs_lt : s < 1 := by nlinarith only [hc, hs, hcs]
  obtain ⟨D, hD_def⟩ : ∃ D : ℝ, D = 2 * (c + 1 + (6 / 5) * s ^ 2) := ⟨_, rfl⟩
  rw [← hD_def]
  have hD_pos : 0 < D := by rw [hD_def]; positivity
  obtain ⟨η₀, hη_def⟩ : ∃ η₀ : ℝ, η₀ = (63 / 20 : ℝ) * s ^ 2 / D := ⟨_, rfl⟩
  rw [← hη_def]
  have hη_eq : η₀ * D = (63 / 20 : ℝ) * s ^ 2 := by
    rw [hη_def]; exact div_mul_cancel₀ _ hD_pos.ne'
  obtain ⟨A, hA_def⟩ : ∃ A : ℝ,
      A = 16 - (126 / 5 : ℝ) * s + (56 / 5) * s ^ 2 - (63 / 25) * s ^ 3 + (639 / 400) * s ^ 4 :=
    ⟨_, rfl⟩
  obtain ⟨B, hB_def⟩ : ∃ B : ℝ,
      B = 16 - (126 / 5 : ℝ) * s + (96 / 5) * s ^ 2 - (378 / 25) * s ^ 3 :=
    ⟨_, rfl⟩
  have hpoly : 2 * D ^ 2 - (63 / 10 : ℝ) * (c + 1) * s * D - (3969 / 400) * s ^ 4 = A + c * B := by
    have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
    rw [hD_def, hA_def, hB_def]
    calc 2 * (2 * (c + 1 + (6 / 5) * s ^ 2)) ^ 2 -
          (63 / 10 : ℝ) * (c + 1) * s * (2 * (c + 1 + (6 / 5) * s ^ 2)) - (3969 / 400) * s ^ 4
        = (8 - (63 / 5) * s) * c ^ 2 +
            c * (16 - (126 / 5) * s + (96 / 5) * s ^ 2 - (378 / 25) * s ^ 3) +
            (8 - (63 / 5) * s + (96 / 5) * s ^ 2 - (378 / 25) * s ^ 3 + (639 / 400) * s ^ 4) := by
          ring
      _ = (8 - (63 / 5) * s) * (1 - s ^ 2) +
            c * (16 - (126 / 5) * s + (96 / 5) * s ^ 2 - (378 / 25) * s ^ 3) +
            (8 - (63 / 5) * s + (96 / 5) * s ^ 2 - (378 / 25) * s ^ 3 + (639 / 400) * s ^ 4) := by
          rw [hc2]
      _ = (16 - (126 / 5) * s + (56 / 5) * s ^ 2 - (63 / 25) * s ^ 3 + (639 / 400) * s ^ 4) +
            c * (16 - (126 / 5) * s + (96 / 5) * s ^ 2 - (378 / 25) * s ^ 3) := by
          ring
  have hA : 0 ≤ A := hA_def ▸ poly_A_nonneg s
  have hAB : 0 ≤ A + c * B := by
    rcases le_or_gt s (4 / 5) with hs45 | hs45
    · have hB : 0 ≤ B := hB_def ▸ poly_B_nonneg_of_le hs45
      nlinarith only [hA, hB, hc]
    · rcases le_or_gt 0 B with hB | hB
      · nlinarith only [hA, hB, hc]
      · have hc_ub : c ≤ (13 - 12 * s) / 5 := by
          nlinarith only [hcs, hc, hs_lt, sq_nonneg (13 * s - 12)]
        have hQ : 0 ≤ A + ((13 - 12 * s) / 5) * B := by
          rw [hA_def, hB_def]
          exact poly_AB_nonneg_of_gt hs45 hs_lt
        nlinarith only [hc_ub, hB, hQ]
  have hdiff_eq : 2 * D ^ 2 * (s * (1 - η₀ ^ 2 / 2) - c * η₀ - η₀) =
      s * (2 * D ^ 2 - (63 / 10 : ℝ) * (c + 1) * s * D - (3969 / 400) * s ^ 4) := by
    calc 2 * D ^ 2 * (s * (1 - η₀ ^ 2 / 2) - c * η₀ - η₀)
        = 2 * D ^ 2 * s - s * (η₀ * D) ^ 2 - 2 * D * (c + 1) * (η₀ * D) := by ring
      _ = 2 * D ^ 2 * s - s * ((63 / 20 : ℝ) * s ^ 2) ^ 2 -
            2 * D * (c + 1) * ((63 / 20 : ℝ) * s ^ 2) := by rw [hη_eq]
      _ = s * (2 * D ^ 2 - (63 / 10 : ℝ) * (c + 1) * s * D - (3969 / 400) * s ^ 4) := by ring
  have hprod_nonneg : 0 ≤ 2 * D ^ 2 * (s * (1 - η₀ ^ 2 / 2) - c * η₀ - η₀) := by
    rw [hdiff_eq, hpoly]
    exact mul_nonneg hs.le hAB
  have h2D2 : 0 < 2 * D ^ 2 := by positivity
  have hsub_nonneg : 0 ≤ s * (1 - η₀ ^ 2 / 2) - c * η₀ - η₀ :=
    nonneg_of_mul_nonneg_right hprod_nonneg h2D2
  linarith

private lemma norm_sub_pos_comb_le_div_sin
    {γijStar γik γkj γikStar γkjStar : EuclideanSpace ℝ (Fin 3)}
    (hγik : ‖γik‖ = 1) (hγkj : ‖γkj‖ = 1)
    (hγikStar : ‖γikStar‖ = 1) (hγkjStar : ‖γkjStar‖ = 1)
    (hne : γik + γkj ≠ 0)
    (hcone : γijStar ∈ aabConeSet (-γkjStar) (-γikStar))
    (hsin_star_pos : 0 < Real.sin (InnerProductGeometry.angle γikStar γkjStar)) :
    aabInconsistency γijStar (-γkj) (-γik) ≤
      (InnerProductGeometry.angle γik γikStar + InnerProductGeometry.angle γkj γkjStar) /
        Real.sin (InnerProductGeometry.angle γikStar γkjStar) := by
  obtain ⟨θStar, hθStar_def⟩ :
      ∃ θStar : ℝ, θStar = InnerProductGeometry.angle γikStar γkjStar := ⟨_, rfl⟩
  rw [← hθStar_def] at hsin_star_pos ⊢
  obtain ⟨hγijStar_norm, c₁, c₂, hc₁, hc₂, hcomb⟩ := mem_aabConeSet_iff_pos_comb.mp hcone
  simp only [neg_neg] at hcomb
  have hc_sq : c₁ ^ 2 + 2 * c₁ * c₂ * Real.cos θStar + c₂ ^ 2 = 1 := by
    have h1 : ‖c₁ • γikStar + c₂ • γkjStar‖ ^ 2 = 1 := by rw [← hcomb, hγijStar_norm, one_pow]
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      hγikStar, hγkjStar, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hγikStar hγkjStar,
      ← hθStar_def] at h1
    linarith
  have hcs_star : Real.sin θStar ^ 2 + Real.cos θStar ^ 2 = 1 := Real.sin_sq_add_cos_sq θStar
  have hc₂_le : c₂ ≤ 1 / Real.sin θStar := by
    have hsq : (c₂ * Real.sin θStar) ^ 2 ≤ 1 ^ 2 := by
      have hid : (c₁ + c₂ * Real.cos θStar) ^ 2 + (c₂ * Real.sin θStar) ^ 2 = 1 := by
        calc (c₁ + c₂ * Real.cos θStar) ^ 2 + (c₂ * Real.sin θStar) ^ 2
            = c₁ ^ 2 + 2 * c₁ * c₂ * Real.cos θStar +
                c₂ ^ 2 * (Real.sin θStar ^ 2 + Real.cos θStar ^ 2) := by ring
          _ = c₁ ^ 2 + 2 * c₁ * c₂ * Real.cos θStar + c₂ ^ 2 * 1 := by rw [hcs_star]
          _ = 1 := by linarith
      nlinarith only [hid, sq_nonneg (c₁ + c₂ * Real.cos θStar)]
    have hmul : c₂ * Real.sin θStar ≤ 1 := by nlinarith only [hsq, hc₂, hsin_star_pos]
    exact (le_div_iff₀ hsin_star_pos).mpr hmul
  have hc₁_le : c₁ ≤ 1 / Real.sin θStar := by
    have hsq : (c₁ * Real.sin θStar) ^ 2 ≤ 1 ^ 2 := by
      have hid : (c₂ + c₁ * Real.cos θStar) ^ 2 + (c₁ * Real.sin θStar) ^ 2 = 1 := by
        calc (c₂ + c₁ * Real.cos θStar) ^ 2 + (c₁ * Real.sin θStar) ^ 2
            = c₁ ^ 2 * (Real.sin θStar ^ 2 + Real.cos θStar ^ 2) +
                2 * c₁ * c₂ * Real.cos θStar + c₂ ^ 2 := by ring
          _ = c₁ ^ 2 * 1 + 2 * c₁ * c₂ * Real.cos θStar + c₂ ^ 2 := by rw [hcs_star]
          _ = 1 := by linarith
      nlinarith only [hid, sq_nonneg (c₂ + c₁ * Real.cos θStar)]
    have hmul : c₁ * Real.sin θStar ≤ 1 := by nlinarith only [hsq, hc₁, hsin_star_pos]
    exact (le_div_iff₀ hsin_star_pos).mpr hmul
  have hd_comb : aabInconsistency γijStar (-γkj) (-γik) ≤
      ‖γijStar - (c₁ • γik + c₂ • γkj)‖ :=
    aabInconsistency_le_norm_sub_of_pos_comb hγijStar_norm hγik hγkj hne hc₁ hc₂
  refine hd_comb.trans ?_
  have hsub : γijStar - (c₁ • γik + c₂ • γkj) =
      c₁ • (γikStar - γik) + c₂ • (γkjStar - γkj) := by
    rw [hcomb]; module
  have hn1 : ‖γikStar - γik‖ ≤ InnerProductGeometry.angle γik γikStar := by
    rw [norm_sub_rev]
    exact InnerProductGeometry.norm_sub_le_angle hγik hγikStar
  have hn2 : ‖γkjStar - γkj‖ ≤ InnerProductGeometry.angle γkj γkjStar := by
    rw [norm_sub_rev]
    exact InnerProductGeometry.norm_sub_le_angle hγkj hγkjStar
  calc ‖γijStar - (c₁ • γik + c₂ • γkj)‖
      = ‖c₁ • (γikStar - γik) + c₂ • (γkjStar - γkj)‖ := by rw [hsub]
    _ ≤ ‖c₁ • (γikStar - γik)‖ + ‖c₂ • (γkjStar - γkj)‖ := norm_add_le _ _
    _ = c₁ * ‖γikStar - γik‖ + c₂ * ‖γkjStar - γkj‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hc₁, abs_of_pos hc₂]
    _ ≤ (1 / Real.sin θStar) * InnerProductGeometry.angle γik γikStar +
          (1 / Real.sin θStar) * InnerProductGeometry.angle γkj γkjStar := by
        gcongr
    _ = (InnerProductGeometry.angle γik γikStar +
          InnerProductGeometry.angle γkj γkjStar) / Real.sin θStar := by ring

private lemma trig_perturbation_bound
    {α φ θ θStar : ℝ}
    (hα : 0 < α) (hφ_nn : 0 ≤ φ)
    (hθ_lo : α < θ) (hθ_hi : θ < Real.pi - α)
    (htri1 : θStar ≤ θ + φ) (htri2 : θ ≤ θStar + φ)
    (hsmall : stabilityConst α * (φ / Real.pi) < 1) :
    0 < Real.sin θStar ∧
      φ / Real.sin θStar ≤ stabilityConst α * (φ / Real.pi) := by
  have hα_half : α < Real.pi / 2 := by linarith only [hθ_lo, hθ_hi]
  have hα_pi : α < Real.pi := by linarith only [hα_half, Real.pi_pos]
  have hC_pos : 0 < stabilityConst α := stabilityConst_pos hα hα_pi
  have hφ_lt_div : φ < Real.pi / stabilityConst α := by
    have h1 : stabilityConst α * φ < Real.pi := by
      calc stabilityConst α * φ
          = Real.pi * (stabilityConst α * (φ / Real.pi)) := by
            field_simp [Real.pi_ne_zero]
        _ < Real.pi * 1 := mul_lt_mul_of_pos_left hsmall Real.pi_pos
        _ = Real.pi := mul_one _
    exact (lt_div_iff₀' hC_pos).mpr h1
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = Real.cos α := ⟨_, rfl⟩
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = Real.sin α := ⟨_, rfl⟩
  have hs_pos : 0 < s := hs_def ▸ Real.sin_pos_of_pos_of_lt_pi hα hα_pi
  have hc_pos : 0 < c :=
    hc_def ▸ Real.cos_pos_of_mem_Ioo ⟨by linarith only [Real.pi_pos, hα], hα_half⟩
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    rw [hc_def, hs_def]; linarith only [Real.sin_sq_add_cos_sq α]
  have hs_lt : s < 1 := by nlinarith only [hc_pos, hs_pos, hcs]
  obtain ⟨D, hD_def⟩ : ∃ D : ℝ, D = 2 * (c + 1 + (6 / 5) * s ^ 2) := ⟨_, rfl⟩
  have hD_pos : 0 < D := by rw [hD_def]; positivity
  obtain ⟨η₀, hη_def⟩ : ∃ η₀ : ℝ, η₀ = (63 / 20 : ℝ) * s ^ 2 / D := ⟨_, rfl⟩
  have hη_pos : 0 < η₀ := by rw [hη_def]; exact div_pos (by positivity) hD_pos
  have hpoly_le : D / s ^ 2 ≤ stabilityConst α := by
    rw [hD_def, hc_def, hs_def]
    exact stabilityConst_ge_poly hα hα_half
  have hDs_pos : 0 < D / s ^ 2 := div_pos hD_pos (sq_pos_of_pos hs_pos)
  have hdiv_le : Real.pi / stabilityConst α ≤ Real.pi * s ^ 2 / D := by
    have h1 : Real.pi / stabilityConst α ≤ Real.pi / (D / s ^ 2) :=
      div_le_div_of_nonneg_left Real.pi_pos.le hDs_pos hpoly_le
    have h2 : Real.pi / (D / s ^ 2) = Real.pi * s ^ 2 / D := by
      field_simp [hs_pos.ne', hD_pos.ne']
    linarith only [h1, h2]
  have hpi_lt : Real.pi < 63 / 20 := by
    have h := Real.pi_lt_d2
    norm_num at h ⊢
    exact h
  have hdiv_lt_η : Real.pi * s ^ 2 / D < η₀ := by
    rw [hη_def]
    gcongr
  have hφ_lt_η : φ < η₀ := hφ_lt_div.trans (hdiv_le.trans_lt hdiv_lt_η)
  have hD_gt_4 : 4 < D := by
    have hc_lt : c < 1 := by nlinarith only [hc_pos, sq_pos_of_pos hs_pos, hcs]
    have hc_gt : c ^ 2 < c := by
      have hmul := mul_pos hc_pos (sub_pos.mpr hc_lt)
      nlinarith only [hmul]
    rw [hD_def]
    nlinarith only [hc_gt, hcs, sq_pos_of_pos hs_pos]
  have hη_lt_α : η₀ < α := by
    have h1 : η₀ < s := by
      rw [hη_def]
      exact (div_lt_iff₀ hD_pos).mpr (by nlinarith only [hs_pos, hs_lt, hD_gt_4])
    rw [hs_def] at h1
    exact h1.trans (Real.sin_lt hα)
  have hθStar_lo : α - η₀ < θStar := by linarith only [hθ_lo, htri2, hφ_lt_η]
  have hθStar_hi : θStar < Real.pi - (α - η₀) := by linarith only [hθ_hi, htri1, hφ_lt_η]
  have hsin_ang_le : Real.sin (α - η₀) ≤ Real.sin θStar := by
    rcases le_or_gt θStar (Real.pi / 2) with hθ_le | hθ_gt
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith only [hη_lt_α, Real.pi_pos]) hθ_le (by linarith only [hθStar_lo])
    · rw [← Real.sin_pi_sub θStar]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith only [hη_lt_α, Real.pi_pos]) (by linarith only [hθ_gt])
        (by linarith only [hθStar_hi])
  have hcos_η : 1 - η₀ ^ 2 / 2 ≤ Real.cos η₀ := Real.one_sub_sq_div_two_le_cos
  have hsin_η : Real.sin η₀ ≤ η₀ := Real.sin_le hη_pos.le
  have hsin_sub_ge : s * (1 - η₀ ^ 2 / 2) - c * η₀ ≤ Real.sin (α - η₀) := by
    rw [Real.sin_sub, ← hs_def, ← hc_def]
    nlinarith only [hs_pos, hc_pos, hcos_η, hsin_η]
  have hη_le_sub : η₀ ≤ s * (1 - η₀ ^ 2 / 2) - c * η₀ := by
    have h := eta0_le_sin_sub hc_pos hs_pos hcs
    dsimp only at h
    rwa [← hD_def, ← hη_def] at h
  have hη_le_sin : η₀ ≤ Real.sin θStar := hη_le_sub.trans (hsin_sub_ge.trans hsin_ang_le)
  have hsin_star_pos : 0 < Real.sin θStar := hη_pos.trans_le hη_le_sin
  refine ⟨hsin_star_pos, ?_⟩
  have hsin_div : φ / Real.sin θStar ≤ φ / η₀ :=
    div_le_div_of_nonneg_left hφ_nn hη_pos hη_le_sin
  have hη_div : φ / η₀ ≤ stabilityConst α * (φ / Real.pi) := by
    have hpi_inv : (20 / 63 : ℝ) ≤ 1 / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]
      linarith only [hpi_lt]
    have heq : φ / η₀ = (D / s ^ 2) * (φ * (20 / 63)) := by
      rw [hη_def]
      field_simp [hs_pos.ne', hD_pos.ne']
    rw [heq]
    have hstep1 : (D / s ^ 2) * (φ * (20 / 63)) ≤ (D / s ^ 2) * (φ * (1 / Real.pi)) := by
      gcongr
    have hstep2 : (D / s ^ 2) * (φ * (1 / Real.pi)) = (D / s ^ 2) * (φ / Real.pi) := by ring
    have hstep3 : (D / s ^ 2) * (φ / Real.pi) ≤ stabilityConst α * (φ / Real.pi) := by
      gcongr
    exact hstep1.trans (hstep2.trans_le hstep3)
  exact hsin_div.trans hη_div

/-- **Clean-edge cycle-inconsistency stability bound**: on any well-shaped triangle where
`α < InnerProductGeometry.angle γik (-γkj) < Real.pi - α` (`0 < α`) and the ground-truth
direction `γijStar` belongs to the ground-truth positive cone `aabConeSet (-γkjStar) (-γikStar)`,
the cycle inconsistency `aabInconsistency γijStar (-γkj) (-γik)` is bounded by
`stabilityConst α * (angularCorruption γik γikStar + angularCorruption (-γkj) (-γkjStar))`. -/
theorem aabInconsistency_le_stabilityConst_mul_add
    {α : ℝ} {γijStar γik γkj γikStar γkjStar : EuclideanSpace ℝ (Fin 3)}
    (hα : 0 < α)
    (hγik : ‖γik‖ = 1) (hγkj : ‖γkj‖ = 1)
    (hγikStar : ‖γikStar‖ = 1) (hγkjStar : ‖γkjStar‖ = 1)
    (hcone : γijStar ∈ aabConeSet (-γkjStar) (-γikStar))
    (hθ_lo : α < InnerProductGeometry.angle γik (-γkj))
    (hθ_hi : InnerProductGeometry.angle γik (-γkj) < Real.pi - α) :
    aabInconsistency γijStar (-γkj) (-γik) ≤
      stabilityConst α * (angularCorruption γik γikStar + angularCorruption (-γkj) (-γkjStar)) := by
  have hγik_ne : γik ≠ 0 := fun h ↦ by rw [h, norm_zero] at hγik; norm_num at hγik
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : ℝ, θ₀ = InnerProductGeometry.angle γik (-γkj) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = InnerProductGeometry.angle γik γkj := ⟨_, rfl⟩
  obtain ⟨θStar, hθStar⟩ :
      ∃ θStar : ℝ, θStar = InnerProductGeometry.angle γikStar γkjStar := ⟨_, rfl⟩
  obtain ⟨φ₁, hφ₁⟩ : ∃ φ₁ : ℝ, φ₁ = InnerProductGeometry.angle γik γikStar := ⟨_, rfl⟩
  obtain ⟨φ₂, hφ₂⟩ : ∃ φ₂ : ℝ, φ₂ = InnerProductGeometry.angle γkj γkjStar := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = φ₁ + φ₂ := ⟨_, rfl⟩
  have hang_neg : θ₀ = Real.pi - θ := by
    rw [hθ₀, hθ]
    exact InnerProductGeometry.angle_neg_right γik γkj
  rw [← hθ₀] at hθ_lo hθ_hi
  have hθ_ik_kj_lo : α < θ := by linarith only [hθ_hi, hang_neg]
  have hθ_ik_kj_hi : θ < Real.pi - α := by linarith only [hθ_lo, hang_neg]
  have hne : γik + γkj ≠ 0 := by
    intro h0
    have hkj_eq : -γkj = γik := (eq_neg_of_add_eq_zero_left h0).symm
    have hself : θ₀ = 0 := by
      rw [hθ₀, hkj_eq]
      exact InnerProductGeometry.angle_self hγik_ne
    linarith only [hα, hθ_lo, hself]
  have hd_le_one : aabInconsistency γijStar (-γkj) (-γik) ≤ 1 :=
    aabInconsistency_le_one (aabConeSet_nonempty_of_add_ne_zero hγik hγkj hne)
  have hφ_nn : 0 ≤ φ := by
    rw [hφ, hφ₁, hφ₂]
    exact add_nonneg (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_nonneg _ _)
  have hcorr_sum : angularCorruption γik γikStar + angularCorruption (-γkj) (-γkjStar) =
      φ / Real.pi := by
    rw [angularCorruption_neg_neg, angularCorruption_def, angularCorruption_def,
      ← hφ₁, ← hφ₂, ← add_div, ← hφ]
  rw [hcorr_sum]
  rcases le_or_gt 1 (stabilityConst α * (φ / Real.pi)) with hbig | hsmall
  · exact hd_le_one.trans hbig
  · have htri1 : θStar ≤ θ + φ := by
      have h1 := InnerProductGeometry.angle_le_angle_add_angle γikStar γik γkjStar
      have h2 := InnerProductGeometry.angle_le_angle_add_angle γik γkj γkjStar
      rw [InnerProductGeometry.angle_comm γikStar γik] at h1
      obtain ⟨ψ₁, hψ₁⟩ : ∃ ψ₁ : ℝ, ψ₁ = InnerProductGeometry.angle γik γkjStar := ⟨_, rfl⟩
      rw [← hθStar, ← hφ₁, ← hψ₁] at h1
      rw [← hψ₁, ← hθ, ← hφ₂] at h2
      linarith only [h1, h2, hφ]
    have htri2 : θ ≤ θStar + φ := by
      have h1 := InnerProductGeometry.angle_le_angle_add_angle γik γikStar γkj
      have h2 := InnerProductGeometry.angle_le_angle_add_angle γikStar γkjStar γkj
      rw [InnerProductGeometry.angle_comm γkjStar γkj] at h2
      obtain ⟨ψ₂, hψ₂⟩ : ∃ ψ₂ : ℝ, ψ₂ = InnerProductGeometry.angle γikStar γkj := ⟨_, rfl⟩
      rw [← hθ, ← hφ₁, ← hψ₂] at h1
      rw [← hψ₂, ← hθStar, ← hφ₂] at h2
      linarith only [h1, h2, hφ]
    obtain ⟨hsin_pos, htrig⟩ :=
      trig_perturbation_bound hα hφ_nn hθ_ik_kj_lo hθ_ik_kj_hi htri1 htri2 hsmall
    rw [hθStar] at hsin_pos
    have hstep := norm_sub_pos_comb_le_div_sin hγik hγkj hγikStar hγkjStar hne hcone hsin_pos
    rw [← hφ₁, ← hφ₂, ← hφ, ← hθStar] at hstep
    exact hstep.trans htrig

end Papers.arxiv_2511_02329
