module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Służalec, Marcin Łoś, Askold Vilkha,
   Maciej Paszyński, "Python library supporting Discrete Variational Formulations and training
   solutions with Collocation-based Robust Variational Physics Informed Neural Networks
   (DVF-CRVPINN)", arXiv:2604.15398 (v1), https://arxiv.org/abs/2604.15398v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15398.DiscreteHardyAndLayerProfile

/-!
# Smooth Cubic Hermite Corner Cutoff and Finite-Difference Bounds

This module defines a $C^{1,1}$ cubic Hermite radial cutoff `cutoffPhi`, the smooth parabolic
corner-distance weight `smoothConeDist`, and the 2D conical cutoff function `cutoffChi`, and proves
first- and second-order discrete finite-difference estimates weighted by `coneDist` and $j$. These
bounds ensure that truncating the boundary-layer streamfunction `psiBase` near the adjacent corners
preserves mesh-uniform $H^1_0$ stability.

## Main declarations

* `Papers.arxiv_2604_15398.cutoffPhi`, `Papers.arxiv_2604_15398.cutoffPhiDeriv`: $C^{1,1}$
  cubic Hermite transition profile on $[1/2, 1]$ and its explicit piecewise derivative.
* `Papers.arxiv_2604_15398.smoothConeDist`: smooth parabolic edge distance $i(m - i)/m$.
* `Papers.arxiv_2604_15398.cutoffChi`: 2D corner cutoff $\phi(j / \tilde{d}(m, i))$ vanishing
  on $i \in \{0, 1, m - 1, m\}$ for $j \ge 1$ and identically $1$ at $j = 1$ away from corners.
* `Papers.arxiv_2604_15398.abs_cutoffChi_second_diff_y_le`,
  `Papers.arxiv_2604_15398.abs_cutoffChi_second_diff_x_le`,
  `Papers.arxiv_2604_15398.abs_cutoffChi_mixed_diff_le`: second-order cutoff bounds matching
  the 2D Hardy weights.

## Source correspondence

Supports Section 3 (`lem:babuska-aziz`, `lem:div-bound`, `paper.tex`,
`arXiv:2604.15398v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_15398

/-! ### 1. Smooth $C^{1,1}$ Cubic Hermite Cutoff Profile -/

private def clampUnit (t : ℝ) : ℝ :=
  max (1 / 2 : ℝ) (min 1 t)

private lemma clampUnit_ge_half (t : ℝ) : (1 / 2 : ℝ) ≤ clampUnit t :=
  le_max_left _ _

private lemma clampUnit_le_one (t : ℝ) : clampUnit t ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

private lemma abs_clampUnit_sub_le (a b : ℝ) :
    |clampUnit b - clampUnit a| ≤ |b - a| := by
  dsimp only [clampUnit]
  rw [abs_sub_le_iff]
  have h1 : ∀ x y : ℝ,
      max (1 / 2 : ℝ) (min 1 x) - max (1 / 2 : ℝ) (min 1 y) ≤ |x - y| := by
    intro x y
    have hxy : min 1 x ≤ min 1 y + |x - y| := by
      rcases le_total 1 x with hx | hx <;> rcases le_total 1 y with hy | hy <;>
        cases abs_cases (x - y) <;> linarith [min_eq_left hx, min_eq_right hx,
          min_eq_left hy, min_eq_right hy]
    have hmy : min 1 y ≤ max (1 / 2 : ℝ) (min 1 y) := le_max_right _ _
    have hm : min 1 x ≤ max (1 / 2 : ℝ) (min 1 y) + |x - y| := by linarith
    have hlo : (1 / 2 : ℝ) ≤ max (1 / 2 : ℝ) (min 1 y) + |x - y| := by
      linarith [le_max_left (1 / 2 : ℝ) (min 1 y), abs_nonneg (x - y)]
    linarith [max_le hlo hm]
  exact ⟨h1 b a, by simpa only [abs_sub_comm] using h1 a b⟩

/-- Smooth $C^{1,1}$ cubic Hermite cutoff profile equal to $1$ on $(-\infty, 1/2]$, equal to
$(2 - 2t)^2(4t - 1)$ on $(1/2, 1)$, and equal to $0$ on $[1, \infty)$. -/
def cutoffPhi (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then 1
  else if t < 1 then (2 - 2 * t) ^ 2 * (4 * t - 1)
  else 0

/-- Explicit derivative $\phi'(t) = -12(2t - 1)(2 - 2t)$ on $(1/2, 1)$ and $0$ elsewhere. -/
def cutoffPhiDeriv (t : ℝ) : ℝ :=
  if 1 / 2 < t ∧ t < 1 then -12 * (2 * t - 1) * (2 - 2 * t) else 0

private lemma cutoffPhi_eq_clamp (t : ℝ) :
    cutoffPhi t = (2 - 2 * clampUnit t) ^ 2 * (4 * clampUnit t - 1) := by
  dsimp only [cutoffPhi, clampUnit]
  split_ifs with h1 h2
  · have ht1 : t ≤ 1 := by linarith
    rw [min_eq_right ht1, max_eq_left h1]
    norm_num
  · have hhalf : 1 / 2 ≤ t := by linarith
    rw [min_eq_right h2.le, max_eq_right hhalf]
  · have h1' : 1 ≤ t := by linarith
    rw [min_eq_left h1', max_eq_right (by norm_num)]
    norm_num

private lemma cutoffPhiDeriv_eq_clamp (t : ℝ) :
    cutoffPhiDeriv t = -12 * (2 * clampUnit t - 1) * (2 - 2 * clampUnit t) := by
  dsimp only [cutoffPhiDeriv, clampUnit]
  split_ifs with h
  · rw [min_eq_right h.2.le, max_eq_right h.1.le]
  · by_cases ht : t ≤ 1 / 2
    · have ht1 : t ≤ 1 := by linarith
      rw [min_eq_right ht1, max_eq_left ht]
      norm_num
    · have h1' : 1 ≤ t := not_lt.mp fun hlt ↦ h ⟨not_le.mp ht, hlt⟩
      rw [min_eq_left h1', max_eq_right (by norm_num)]
      norm_num

lemma cutoffPhi_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) : cutoffPhi t = 1 := by
  dsimp only [cutoffPhi]
  exact ite_eq_left_iff.mpr fun h ↦ (h ht).elim

lemma cutoffPhi_of_ge_one {t : ℝ} (ht : 1 ≤ t) : cutoffPhi t = 0 := by
  dsimp only [cutoffPhi]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)]

private lemma cutoffPhi_eq_mem {t : ℝ} (ht1 : 1 / 2 < t) (ht2 : t < 1) :
    cutoffPhi t = (2 - 2 * t) ^ 2 * (4 * t - 1) := by
  dsimp only [cutoffPhi]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
    ite_eq_left_iff.mpr fun h ↦ absurd ht2 h]

private lemma cutoffPhiDeriv_eq_mem {t : ℝ} (ht1 : 1 / 2 < t) (ht2 : t < 1) :
    cutoffPhiDeriv t = -12 * (2 * t - 1) * (2 - 2 * t) := by
  dsimp only [cutoffPhiDeriv]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht1, ht2⟩ h

private lemma cutoffPhiDeriv_eq_zero {t : ℝ} (ht : ¬(1 / 2 < t ∧ t < 1)) :
    cutoffPhiDeriv t = 0 := by
  dsimp only [cutoffPhiDeriv]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h ht

lemma cutoffPhi_nonneg (t : ℝ) : 0 ≤ cutoffPhi t := by
  rw [cutoffPhi_eq_clamp]
  have ha := clampUnit_ge_half t
  have h1 : 0 ≤ 4 * clampUnit t - 1 := by linarith
  exact mul_nonneg (sq_nonneg _) h1

lemma cutoffPhi_le_one (t : ℝ) : cutoffPhi t ≤ 1 := by
  rw [cutoffPhi_eq_clamp]
  have ha := clampUnit_ge_half t
  have hb := clampUnit_le_one t
  set u := 2 * clampUnit t - 1
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith
  have hu1 : u ≤ 1 := by dsimp only [u]; linarith
  have heq : (2 - 2 * clampUnit t) ^ 2 * (4 * clampUnit t - 1) =
      1 - u ^ 2 * (3 - 2 * u) := by
    dsimp only [u]; ring
  rw [heq]
  nlinarith [sq_nonneg u]

lemma abs_cutoffPhiDeriv_le (t : ℝ) : |cutoffPhiDeriv t| ≤ 3 := by
  rw [cutoffPhiDeriv_eq_clamp]
  have ha := clampUnit_ge_half t
  have hb := clampUnit_le_one t
  set u := 2 * clampUnit t - 1
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith
  have hu1 : u ≤ 1 := by dsimp only [u]; linarith
  have heq : -12 * (2 * clampUnit t - 1) * (2 - 2 * clampUnit t) = -12 * u * (1 - u) := by
    dsimp only [u]; ring
  rw [heq, abs_le]
  constructor
  · nlinarith [sq_nonneg (2 * u - 1)]
  · nlinarith

lemma abs_cutoffPhi_sub_le (a b : ℝ) : |cutoffPhi b - cutoffPhi a| ≤ 3 * |b - a| := by
  rw [cutoffPhi_eq_clamp b, cutoffPhi_eq_clamp a]
  have ha0 := clampUnit_ge_half a
  have ha1 := clampUnit_le_one a
  have hb0 := clampUnit_ge_half b
  have hb1 := clampUnit_le_one b
  set u := 2 * clampUnit a - 1
  set v := 2 * clampUnit b - 1
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith
  have hu1 : u ≤ 1 := by dsimp only [u]; linarith
  have hv0 : 0 ≤ v := by dsimp only [v]; linarith
  have hv1 : v ≤ 1 := by dsimp only [v]; linarith
  have hfact : (2 - 2 * clampUnit b) ^ 2 * (4 * clampUnit b - 1) -
      (2 - 2 * clampUnit a) ^ 2 * (4 * clampUnit a - 1) =
      (v - u) * (-3 * (u + v) + 2 * (v ^ 2 + u * v + u ^ 2)) := by
    dsimp only [u, v]; ring
  have hq0 : -3 * (u + v) + 2 * (v ^ 2 + u * v + u ^ 2) ≤ 0 := by
    nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hu1), mul_nonneg hv0 (sub_nonneg.mpr hv1),
      mul_nonneg hu0 (sub_nonneg.mpr hv1), mul_nonneg hv0 (sub_nonneg.mpr hu1)]
  have hq1 : -(3 / 2 : ℝ) ≤ -3 * (u + v) + 2 * (v ^ 2 + u * v + u ^ 2) := by
    nlinarith [sq_nonneg (u + v - 1), sq_nonneg (u - v)]
  have hqabs : |-3 * (u + v) + 2 * (v ^ 2 + u * v + u ^ 2)| ≤ 3 / 2 :=
    abs_le.mpr ⟨hq1, by linarith⟩
  have hvu : |v - u| = 2 * |clampUnit b - clampUnit a| := by
    have : v - u = 2 * (clampUnit b - clampUnit a) := by dsimp only [u, v]; ring
    rw [this, abs_mul, abs_of_pos zero_lt_two]
  rw [hfact, abs_mul]
  calc |v - u| * |-3 * (u + v) + 2 * (v ^ 2 + u * v + u ^ 2)|
      ≤ |v - u| * (3 / 2 : ℝ) := mul_le_mul_of_nonneg_left hqabs (abs_nonneg _)
    _ = 3 * |clampUnit b - clampUnit a| := by rw [hvu]; ring
    _ ≤ 3 * |b - a| := mul_le_mul_of_nonneg_left (abs_clampUnit_sub_le a b) (by norm_num)

lemma abs_cutoffPhiDeriv_sub_le (a b : ℝ) :
    |cutoffPhiDeriv b - cutoffPhiDeriv a| ≤ 24 * |b - a| := by
  rw [cutoffPhiDeriv_eq_clamp b, cutoffPhiDeriv_eq_clamp a]
  have ha0 := clampUnit_ge_half a
  have ha1 := clampUnit_le_one a
  have hb0 := clampUnit_ge_half b
  have hb1 := clampUnit_le_one b
  have hfact : -12 * (2 * clampUnit b - 1) * (2 - 2 * clampUnit b) -
      (-12 * (2 * clampUnit a - 1) * (2 - 2 * clampUnit a)) =
      48 * (clampUnit b - clampUnit a) * (clampUnit a + clampUnit b - 3 / 2) := by
    ring
  have hmid : |clampUnit a + clampUnit b - 3 / 2| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [hfact, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 48)]
  calc 48 * |clampUnit b - clampUnit a| * |clampUnit a + clampUnit b - 3 / 2|
      ≤ 48 * |clampUnit b - clampUnit a| * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hmid (by positivity)
    _ = 24 * |clampUnit b - clampUnit a| := by ring
    _ ≤ 24 * |b - a| := mul_le_mul_of_nonneg_left (abs_clampUnit_sub_le a b) (by norm_num)

lemma abs_cutoffPhi_taylor_le (a b : ℝ) :
    |cutoffPhi b - cutoffPhi a - cutoffPhiDeriv a * (b - a)| ≤ 12 * (b - a) ^ 2 := by
  by_cases ha1 : a ≤ 1 / 2
  · rw [cutoffPhi_of_le_half ha1, cutoffPhiDeriv_eq_zero (fun h ↦ by linarith), zero_mul, sub_zero]
    by_cases hb1 : b ≤ 1 / 2
    · rw [cutoffPhi_of_le_half hb1, sub_self, abs_zero]
      positivity
    · by_cases hb2 : b < 1
      · rw [cutoffPhi_eq_mem (not_le.mp hb1) hb2]
        set v := 2 * b - 1
        have hv0 : 0 < v := by dsimp only [v]; linarith
        have hv1 : v < 1 := by dsimp only [v]; linarith
        have heq : (2 - 2 * b) ^ 2 * (4 * b - 1) - 1 = -(v ^ 2 * (3 - 2 * v)) := by
          dsimp only [v]; ring
        have hsq : v ^ 2 ≤ 4 * (b - a) ^ 2 := by
          have : v ≤ 2 * (b - a) := by dsimp only [v]; linarith
          nlinarith
        rw [heq, abs_neg, abs_of_nonneg (mul_nonneg (sq_nonneg v) (by linarith))]
        nlinarith [sq_nonneg v]
      · rw [cutoffPhi_of_ge_one (not_lt.mp hb2), zero_sub, abs_neg, abs_one]
        nlinarith
  · have ha_gt : 1 / 2 < a := not_le.mp ha1
    by_cases ha2 : a < 1
    · rw [cutoffPhi_eq_mem ha_gt ha2, cutoffPhiDeriv_eq_mem ha_gt ha2]
      set u := 2 * a - 1
      have hu0 : 0 < u := by dsimp only [u]; linarith
      have hu1 : u < 1 := by dsimp only [u]; linarith
      by_cases hb1 : b ≤ 1 / 2
      · rw [cutoffPhi_of_le_half hb1]
        set z := 1 / 2 - b
        have hz0 : 0 ≤ z := by dsimp only [z]; linarith
        have heq : 1 - (2 - 2 * a) ^ 2 * (4 * a - 1) -
            -12 * (2 * a - 1) * (2 - 2 * a) * (b - a) =
            u ^ 2 * (4 * u - 3) - 12 * u * (1 - u) * z := by
          dsimp only [u, z]; ring
        have hba : (b - a) ^ 2 = (u / 2 + z) ^ 2 := by dsimp only [u, z]; ring
        have htri : |u ^ 2 * (4 * u - 3) - 12 * u * (1 - u) * z| ≤
            |u ^ 2 * (4 * u - 3)| + |12 * u * (1 - u) * z| := abs_sub _ _
        have hp1 : |u ^ 2 * (4 * u - 3)| ≤ 3 * u ^ 2 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg u), mul_comm (u ^ 2)]
          have hlin : |4 * u - 3| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
          exact mul_le_mul_of_nonneg_right hlin (sq_nonneg u)
        have hp2 : |12 * u * (1 - u) * z| ≤ 12 * u * z := by
          rw [abs_of_nonneg (by positivity)]
          nlinarith [mul_nonneg hu0.le hz0]
        rw [heq, hba]
        nlinarith [sq_nonneg z]
      · by_cases hb2 : b < 1
        · rw [cutoffPhi_eq_mem (not_le.mp hb1) hb2]
          set v := 2 * b - 1
          have heq : (2 - 2 * b) ^ 2 * (4 * b - 1) - (2 - 2 * a) ^ 2 * (4 * a - 1) -
              -12 * (2 * a - 1) * (2 - 2 * a) * (b - a) =
              (v - u) ^ 2 * (2 * v + 4 * u - 3) := by
            dsimp only [u, v]; ring
          have hvu : (v - u) ^ 2 = 4 * (b - a) ^ 2 := by dsimp only [u, v]; ring
          have hmid : |2 * v + 4 * u - 3| ≤ 3 :=
            abs_le.mpr ⟨by dsimp only [u, v]; linarith, by dsimp only [u, v]; linarith⟩
          rw [heq, abs_mul, abs_of_nonneg (sq_nonneg _), hvu]
          exact (mul_le_mul_of_nonneg_left hmid (by positivity)).trans (by ring_nf; rfl)
        · rw [cutoffPhi_of_ge_one (not_lt.mp hb2), zero_sub]
          set w := 1 - u
          set z := b - 1
          have hw0 : 0 < w := by dsimp only [w]; linarith
          have hw1 : w < 1 := by dsimp only [w]; linarith
          have hz0 : 0 ≤ z := by dsimp only [z]; linarith
          have heq : -((2 - 2 * a) ^ 2 * (4 * a - 1)) -
              -12 * (2 * a - 1) * (2 - 2 * a) * (b - a) =
              w ^ 2 * (3 - 4 * w) + 12 * w * (1 - w) * z := by
            dsimp only [w, u, z]; ring
          have hba : (b - a) ^ 2 = (w / 2 + z) ^ 2 := by dsimp only [w, u, z]; ring
          have htri : |w ^ 2 * (3 - 4 * w) + 12 * w * (1 - w) * z| ≤
              |w ^ 2 * (3 - 4 * w)| + |12 * w * (1 - w) * z| := abs_add_le _ _
          have hp1 : |w ^ 2 * (3 - 4 * w)| ≤ 3 * w ^ 2 := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg w), mul_comm (w ^ 2)]
            have hlin : |3 - 4 * w| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
            exact mul_le_mul_of_nonneg_right hlin (sq_nonneg w)
          have hp2 : |12 * w * (1 - w) * z| ≤ 12 * w * z := by
            rw [abs_of_nonneg (by positivity)]
            nlinarith [mul_nonneg hw0.le hz0]
          rw [heq, hba]
          nlinarith [sq_nonneg z]
    · have ha_ge : 1 ≤ a := not_lt.mp ha2
      rw [cutoffPhi_of_ge_one ha_ge, cutoffPhiDeriv_eq_zero (fun h ↦ by linarith),
        zero_mul, sub_zero, sub_zero]
      by_cases hb1 : b ≤ 1 / 2
      · rw [cutoffPhi_of_le_half hb1, abs_one]
        nlinarith
      · by_cases hb2 : b < 1
        · rw [cutoffPhi_eq_mem (not_le.mp hb1) hb2]
          set w := 2 * (1 - b)
          have hw0 : 0 < w := by dsimp only [w]; linarith
          have hw1 : w < 1 := by dsimp only [w]; linarith
          have heq : (2 - 2 * b) ^ 2 * (4 * b - 1) = w ^ 2 * (3 - 2 * w) := by
            dsimp only [w]; ring
          have hsq : w ^ 2 ≤ 4 * (b - a) ^ 2 := by
            have : w ≤ 2 * (a - b) := by dsimp only [w]; linarith
            nlinarith
          rw [heq, abs_of_nonneg (mul_nonneg (sq_nonneg w) (by linarith))]
          nlinarith [sq_nonneg w]
        · rw [cutoffPhi_of_ge_one (not_lt.mp hb2), abs_zero]
          positivity

/-! ### 2. Smooth Parabolic Corner Distance and 2D Cutoff $\chi$ -/

/-- Smooth parabolic width $\tilde{d}(m, i) = i(m - i)/m$ approximating `coneDist m i` with
smooth finite differences. -/
def smoothConeDist (m i : ℕ) : ℝ :=
  ((i : ℝ) * ((m : ℝ) - (i : ℝ))) / (m : ℝ)

lemma smoothConeDist_pos {m i : ℕ} (hm : 3 ≤ m) (hi1 : 1 ≤ i) (hi2 : i ≤ m - 1) :
    0 < smoothConeDist m i := by
  dsimp only [smoothConeDist]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi1
  have him_le : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ m)
  have hmi_pos : (0 : ℝ) < (m : ℝ) - (i : ℝ) := by linarith
  positivity

lemma two_thirds_le_smoothConeDist {m i : ℕ} (hm : 3 ≤ m) (hi1 : 1 ≤ i) (hi2 : i ≤ m - 1) :
    (2 / 3 : ℝ) ≤ smoothConeDist m i := by
  dsimp only [smoothConeDist]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [div_le_div_iff₀ (by norm_num) hm_pos]
  have hiR : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
  have him : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ m)
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  nlinarith [mul_nonneg (by linarith : 0 ≤ (i : ℝ) - 1) (by linarith : 0 ≤ (m : ℝ) - 1 - (i : ℝ))]

lemma coneDist_le_two_mul_smoothConeDist {m i : ℕ} (hm : 3 ≤ m) (hi1 : 1 ≤ i) (hi2 : i ≤ m - 1) :
    (coneDist m i : ℝ) ≤ 2 * smoothConeDist m i := by
  dsimp only [smoothConeDist]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [← mul_div_assoc, le_div_iff₀ hm_pos]
  by_cases hle : i ≤ m - i
  · have hcdR : (coneDist m i : ℝ) ≤ (i : ℝ) := by exact_mod_cast coneDist_le_left hi1
    have h2 : (m : ℝ) + 2 * (i : ℝ) ≤ 2 * (m : ℝ) := by
      exact_mod_cast (by omega : m + 2 * i ≤ 2 * m)
    nlinarith [Nat.cast_nonneg (α := ℝ) i]
  · have hcd : coneDist m i ≤ m - i := coneDist_le_right (by omega)
    have hcd_add : (coneDist m i : ℝ) + (i : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (by omega : coneDist m i + i ≤ m)
    have h2 : (m : ℝ) ≤ 2 * (i : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * i)
    have hmi : 0 ≤ (m : ℝ) - (i : ℝ) := by
      have : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : i ≤ m)
      linarith
    nlinarith

lemma smoothConeDist_le_div_four (m i : ℕ) (hm : 1 ≤ m) :
    smoothConeDist m i ≤ (m : ℝ) / 4 := by
  dsimp only [smoothConeDist]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [div_le_div_iff₀ hm_pos (by norm_num)]
  nlinarith [sq_nonneg ((m : ℝ) - 2 * (i : ℝ))]

lemma two_le_smoothConeDist_of_four_le_coneDist {m i : ℕ} (hm : 3 ≤ m)
    (hi1 : 1 ≤ i) (hi2 : i ≤ m - 1) (hcd : 4 ≤ coneDist m i) :
    2 ≤ smoothConeDist m i := by
  have h4 : (4 : ℝ) ≤ (coneDist m i : ℝ) := by exact_mod_cast hcd
  linarith [coneDist_le_two_mul_smoothConeDist hm hi1 hi2]

lemma smoothConeDist_lt_two_of_two {m : ℕ} (hm : 3 ≤ m) :
    smoothConeDist m 2 < 2 := by
  dsimp only [smoothConeDist]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [div_lt_iff₀ hm_pos]
  push_cast
  linarith

lemma smoothConeDist_sub_right (m i : ℕ) (hi : i ≤ m) :
    smoothConeDist m (m - i) = smoothConeDist m i := by
  dsimp only [smoothConeDist]
  rw [Nat.cast_sub hi]
  ring

lemma abs_smoothConeDist_succ_sub_le {m i : ℕ} (hm : 1 ≤ m) (hi : i + 1 ≤ m) :
    |smoothConeDist m (i + 1) - smoothConeDist m i| ≤ 1 := by
  dsimp only [smoothConeDist]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hdiff : ((i + 1 : ℕ) : ℝ) * ((m : ℝ) - ((i + 1 : ℕ) : ℝ)) / (m : ℝ) -
      (i : ℝ) * ((m : ℝ) - (i : ℝ)) / (m : ℝ) =
      ((m : ℝ) - 2 * (i : ℝ) - 1) / (m : ℝ) := by
    push_cast; field_simp [hm_ne]; ring
  rw [hdiff, abs_div, abs_of_pos hm_pos, div_le_one hm_pos, abs_le]
  have hiR : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  constructor <;> linarith

lemma smoothConeDist_second_diff {m i : ℕ} (hm : 1 ≤ m) (hi : 1 ≤ i) :
    smoothConeDist m (i + 1) - 2 * smoothConeDist m i + smoothConeDist m (i - 1) =
      -(2 : ℝ) / (m : ℝ) := by
  dsimp only [smoothConeDist]
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  rw [Nat.cast_sub hi]
  push_cast
  field_simp [hm_ne]
  ring

lemma smoothConeDist_succ_le_two_mul {m i : ℕ} (hm : 3 ≤ m) (hi1 : 1 ≤ i) (hi2 : i + 1 ≤ m - 1) :
    smoothConeDist m (i + 1) ≤ 2 * smoothConeDist m i := by
  dsimp only [smoothConeDist]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [← mul_div_assoc, div_le_div_iff₀ hm_pos hm_pos]
  have ha : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
  have hb : (i : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast (by omega : i + 2 ≤ m)
  push_cast
  nlinarith [mul_nonneg (by linarith : 0 ≤ (i : ℝ) - 1) (by linarith : 0 ≤ (m : ℝ) - 2 - (i : ℝ))]

lemma smoothConeDist_le_two_mul_succ {m i : ℕ} (hm : 3 ≤ m) (hi1 : 1 ≤ i) (hi2 : i + 1 ≤ m - 1) :
    smoothConeDist m i ≤ 2 * smoothConeDist m (i + 1) := by
  let j := m - 1 - i
  have hj1 : 1 ≤ j := by omega
  have hj2 : j + 1 ≤ m - 1 := by omega
  have h1 := smoothConeDist_succ_le_two_mul hm hj1 hj2
  have heq1 : smoothConeDist m (j + 1) = smoothConeDist m i := by
    have : j + 1 = m - i := by omega
    rw [this, smoothConeDist_sub_right m i (by omega)]
  have heq2 : smoothConeDist m j = smoothConeDist m (i + 1) := by
    have : j = m - (i + 1) := by omega
    rw [this, smoothConeDist_sub_right m (i + 1) (by omega)]
  rw [heq1, heq2] at h1
  exact h1

/-- 2D corner cutoff weight $\chi(m, i, j) = \phi(j / \tilde{d}(m, i))$ for $1 \le i \le m - 1$
and $0$ otherwise. -/
def cutoffChi (m i j : ℕ) : ℝ :=
  if 1 ≤ i ∧ i ≤ m - 1 then cutoffPhi ((j : ℝ) / smoothConeDist m i) else 0

lemma cutoffChi_nonneg (m i j : ℕ) : 0 ≤ cutoffChi m i j := by
  dsimp only [cutoffChi]
  split_ifs
  · exact cutoffPhi_nonneg _
  · exact le_rfl

lemma cutoffChi_le_one (m i j : ℕ) : cutoffChi m i j ≤ 1 := by
  dsimp only [cutoffChi]
  split_ifs
  · exact cutoffPhi_le_one _
  · norm_num

lemma cutoffChi_of_out {m i j : ℕ} (hi : ¬(1 ≤ i ∧ i ≤ m - 1)) : cutoffChi m i j = 0 := by
  dsimp only [cutoffChi]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hi

lemma cutoffChi_of_mem {m i j : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ m - 1) :
    cutoffChi m i j = cutoffPhi ((j : ℝ) / smoothConeDist m i) := by
  dsimp only [cutoffChi]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hi1, hi2⟩ h

lemma cutoffChi_zero {m i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ m - 1) : cutoffChi m i 0 = 1 := by
  rw [cutoffChi_of_mem hi1 hi2, Nat.cast_zero, zero_div]
  exact cutoffPhi_of_le_half (by norm_num)

lemma cutoffChi_one_of_pos {m j : ℕ} (hm : 2 ≤ m) (hj : 1 ≤ j) : cutoffChi m 1 j = 0 := by
  dsimp only [cutoffChi]
  split_ifs with h
  · apply cutoffPhi_of_ge_one
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm_sub : (0 : ℝ) < (m : ℝ) - ((1 : ℕ) : ℝ) := by
      rw [Nat.cast_one, sub_pos]
      exact_mod_cast (by omega : 1 < m)
    have hd_pos : 0 < smoothConeDist m 1 := by
      dsimp only [smoothConeDist]
      positivity
    rw [le_div_iff₀ hd_pos, one_mul]
    dsimp only [smoothConeDist]
    rw [div_le_iff₀ hm_pos]
    have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    push_cast
    nlinarith
  · rfl

lemma cutoffChi_pred_of_pos {m j : ℕ} (hm : 2 ≤ m) (hj : 1 ≤ j) :
    cutoffChi m (m - 1) j = 0 := by
  dsimp only [cutoffChi]
  split_ifs with h
  · apply cutoffPhi_of_ge_one
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm_sub : (0 : ℝ) < (m : ℝ) - ((1 : ℕ) : ℝ) := by
      rw [Nat.cast_one, sub_pos]
      exact_mod_cast (by omega : 1 < m)
    rw [smoothConeDist_sub_right m 1 (by omega)]
    have hd_pos : 0 < smoothConeDist m 1 := by
      dsimp only [smoothConeDist]
      positivity
    rw [le_div_iff₀ hd_pos, one_mul]
    dsimp only [smoothConeDist]
    rw [div_le_iff₀ hm_pos]
    have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    push_cast
    nlinarith
  · rfl

lemma cutoffChi_eq_zero_of_ge_sub_three {N : ℕ} (hN : 4 ≤ N) (i j : ℕ) (hj : N - 3 ≤ j) :
    cutoffChi (N - 1) i j = 0 := by
  dsimp only [cutoffChi]
  split_ifs with hi
  · apply cutoffPhi_of_ge_one
    have hd_pos := smoothConeDist_pos (by omega : 3 ≤ N - 1) hi.1 hi.2
    rw [le_div_iff₀ hd_pos, one_mul]
    have hd_le := smoothConeDist_le_div_four (N - 1) i (by omega)
    have hj_ge : ((N - 1 : ℕ) : ℝ) / 4 ≤ (j : ℝ) := by
      have : ((N - 1 : ℕ) : ℝ) ≤ 4 * (j : ℝ) := by exact_mod_cast (by omega : N - 1 ≤ 4 * j)
      linarith
    exact hd_le.trans hj_ge
  · rfl

lemma cutoffChi_row_one_eq_one_of_four_le_coneDist {m i : ℕ} (hm : 3 ≤ m)
    (hi1 : 1 ≤ i) (hi2 : i ≤ m - 1) (hcd : 4 ≤ coneDist m i) :
    cutoffChi m i 1 = 1 := by
  rw [cutoffChi_of_mem hi1 hi2]
  apply cutoffPhi_of_le_half
  have hd_pos := smoothConeDist_pos hm hi1 hi2
  have hd2 := two_le_smoothConeDist_of_four_le_coneDist hm hi1 hi2 hcd
  rw [Nat.cast_one, div_le_iff₀ hd_pos]
  linarith

/-! ### 3. First- and Second-Order Difference Bounds for $\chi$ -/

lemma abs_cutoffChi_sub_y_le_j {m i j : ℕ} (hm : 3 ≤ m) (hi1 : 1 ≤ i) (hi2 : i ≤ m - 1)
    (hj : 1 ≤ j) :
    |cutoffChi m i (j + 1) - cutoffChi m i j| ≤ 3 / (j : ℝ) := by
  have hd_pos := smoothConeDist_pos hm hi1 hi2
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  rw [cutoffChi_of_mem hi1 hi2, cutoffChi_of_mem hi1 hi2]
  by_cases hj_ge : smoothConeDist m i ≤ (j : ℝ)
  · have h1 : 1 ≤ ((j + 1 : ℕ) : ℝ) / smoothConeDist m i := by
      rw [le_div_iff₀ hd_pos, one_mul]; push_cast; linarith
    have h0 : 1 ≤ (j : ℝ) / smoothConeDist m i := (le_div_iff₀ hd_pos).mpr (by linarith)
    rw [cutoffPhi_of_ge_one h1, cutoffPhi_of_ge_one h0, sub_self, abs_zero]
    positivity
  · have hj_lt : (j : ℝ) < smoothConeDist m i := lt_of_not_ge hj_ge
    have hlip := abs_cutoffPhi_sub_le ((j : ℝ) / smoothConeDist m i)
      (((j + 1 : ℕ) : ℝ) / smoothConeDist m i)
    have hdiff : ((j + 1 : ℕ) : ℝ) / smoothConeDist m i - (j : ℝ) / smoothConeDist m i =
        1 / smoothConeDist m i := by
      push_cast; field_simp [hd_pos.ne']; ring
    rw [hdiff, abs_of_pos (div_pos one_pos hd_pos)] at hlip
    calc |cutoffPhi (((j + 1 : ℕ) : ℝ) / smoothConeDist m i) -
          cutoffPhi ((j : ℝ) / smoothConeDist m i)|
        ≤ 3 * (1 / smoothConeDist m i) := hlip
      _ ≤ 3 * (1 / (j : ℝ)) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hj_pos hj_lt.le) (by norm_num)
      _ = 3 / (j : ℝ) := by ring

lemma abs_cutoffChi_sub_y_le_coneDist {m i j : ℕ} (hm : 3 ≤ m) (hi1 : 1 ≤ i) (hi2 : i ≤ m - 1) :
    |cutoffChi m i (j + 1) - cutoffChi m i j| ≤ 6 / (coneDist m i : ℝ) := by
  have hd_pos := smoothConeDist_pos hm hi1 hi2
  have hcd_pos : (0 : ℝ) < (coneDist m i : ℝ) := Nat.cast_pos.mpr (coneDist_pos m i)
  rw [cutoffChi_of_mem hi1 hi2, cutoffChi_of_mem hi1 hi2]
  have hlip := abs_cutoffPhi_sub_le ((j : ℝ) / smoothConeDist m i)
    (((j + 1 : ℕ) : ℝ) / smoothConeDist m i)
  have hdiff : ((j + 1 : ℕ) : ℝ) / smoothConeDist m i - (j : ℝ) / smoothConeDist m i =
      1 / smoothConeDist m i := by
    push_cast; field_simp [hd_pos.ne']; ring
  rw [hdiff, abs_of_pos (div_pos one_pos hd_pos)] at hlip
  have hcd2 := coneDist_le_two_mul_smoothConeDist hm hi1 hi2
  have hinv : 1 / smoothConeDist m i ≤ 2 / (coneDist m i : ℝ) := by
    rw [div_le_div_iff₀ hd_pos hcd_pos]
    linarith
  calc |cutoffPhi (((j + 1 : ℕ) : ℝ) / smoothConeDist m i) -
        cutoffPhi ((j : ℝ) / smoothConeDist m i)|
      ≤ 3 * (1 / smoothConeDist m i) := hlip
    _ ≤ 3 * (2 / (coneDist m i : ℝ)) := mul_le_mul_of_nonneg_left hinv (by norm_num)
    _ = 6 / (coneDist m i : ℝ) := by ring

lemma abs_cutoffChi_sub_x_le {m i j : ℕ} (hm : 3 ≤ m) (hi1 : 1 ≤ i) (hi2 : i ≤ m - 1) (hj : 1 ≤ j) :
    |cutoffChi m (i + 1) j - cutoffChi m i j| ≤ 12 / (coneDist m i : ℝ) ∧
      |cutoffChi m (i + 1) j - cutoffChi m i j| ≤ 12 / (j : ℝ) := by
  have hcd_pos : (0 : ℝ) < (coneDist m i : ℝ) := Nat.cast_pos.mpr (coneDist_pos m i)
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  by_cases hi_last : i = m - 1
  · subst hi_last
    rw [cutoffChi_pred_of_pos (by omega) hj, cutoffChi_of_out (by omega), sub_zero, abs_zero]
    exact ⟨by positivity, by positivity⟩
  · have hi2' : i + 1 ≤ m - 1 := by omega
    have hd0_pos := smoothConeDist_pos hm hi1 hi2
    have hd1_pos := smoothConeDist_pos hm (by omega : 1 ≤ i + 1) hi2'
    rw [cutoffChi_of_mem (by omega : 1 ≤ i + 1) hi2', cutoffChi_of_mem hi1 hi2]
    by_cases hge : smoothConeDist m i ≤ (j : ℝ) ∧ smoothConeDist m (i + 1) ≤ (j : ℝ)
    · have ha : 1 ≤ (j : ℝ) / smoothConeDist m i := (le_div_iff₀ hd0_pos).mpr (by linarith)
      have hb : 1 ≤ (j : ℝ) / smoothConeDist m (i + 1) := (le_div_iff₀ hd1_pos).mpr (by linarith)
      rw [cutoffPhi_of_ge_one ha, cutoffPhi_of_ge_one hb, sub_self, abs_zero]
      exact ⟨by positivity, by positivity⟩
    · have hmax : (j : ℝ) < smoothConeDist m i ∨ (j : ℝ) < smoothConeDist m (i + 1) := by
        by_cases h1 : smoothConeDist m i ≤ (j : ℝ)
        · right; by_contra h2; exact hge ⟨h1, not_lt.mp h2⟩
        · left; exact lt_of_not_ge h1
      have hratio1 := smoothConeDist_succ_le_two_mul hm hi1 hi2'
      have hratio2 := smoothConeDist_le_two_mul_succ hm hi1 hi2'
      have hj_lt0 : (j : ℝ) < 2 * smoothConeDist m i := by
        rcases hmax with h | h <;> linarith [hd0_pos, hratio1]
      have hj_lt1 : (j : ℝ) < 2 * smoothConeDist m (i + 1) := by
        rcases hmax with h | h <;> linarith [hd1_pos, hratio2]
      have hlip := abs_cutoffPhi_sub_le ((j : ℝ) / smoothConeDist m i)
        ((j : ℝ) / smoothConeDist m (i + 1))
      have hdiff : (j : ℝ) / smoothConeDist m (i + 1) - (j : ℝ) / smoothConeDist m i =
          (j : ℝ) * (smoothConeDist m i - smoothConeDist m (i + 1)) /
            (smoothConeDist m i * smoothConeDist m (i + 1)) := by
        field_simp [hd0_pos.ne', hd1_pos.ne']
      have hd_sub := abs_smoothConeDist_succ_sub_le (by omega) (by omega : i + 1 ≤ m)
      have hd_sub' : |smoothConeDist m i - smoothConeDist m (i + 1)| ≤ 1 := by
        rwa [abs_sub_comm]
      rw [hdiff, abs_div, abs_mul, abs_of_pos hj_pos,
        abs_of_pos (mul_pos hd0_pos hd1_pos)] at hlip
      have hnum : (j : ℝ) * |smoothConeDist m i - smoothConeDist m (i + 1)| ≤
          2 * smoothConeDist m (i + 1) := by
        calc (j : ℝ) * |smoothConeDist m i - smoothConeDist m (i + 1)|
            ≤ (j : ℝ) * 1 := mul_le_mul_of_nonneg_left hd_sub' hj_pos.le
          _ ≤ 2 * smoothConeDist m (i + 1) := by linarith
      have hdiv : (j : ℝ) * |smoothConeDist m i - smoothConeDist m (i + 1)| /
          (smoothConeDist m i * smoothConeDist m (i + 1)) ≤ 2 / smoothConeDist m i := by
        rw [div_le_div_iff₀ (mul_pos hd0_pos hd1_pos) hd0_pos]
        nlinarith [hd0_pos, hd1_pos]
      have hbound_d0 : 3 * ((j : ℝ) * |smoothConeDist m i - smoothConeDist m (i + 1)| /
          (smoothConeDist m i * smoothConeDist m (i + 1))) ≤ 6 / smoothConeDist m i :=
        (mul_le_mul_of_nonneg_left hdiv (by norm_num)).trans (le_of_eq (by ring))
      have hb1 : 6 / smoothConeDist m i ≤ 12 / (coneDist m i : ℝ) := by
        rw [div_le_div_iff₀ hd0_pos hcd_pos]
        linarith [coneDist_le_two_mul_smoothConeDist hm hi1 hi2]
      have hb2 : 6 / smoothConeDist m i ≤ 12 / (j : ℝ) := by
        rw [div_le_div_iff₀ hd0_pos hj_pos]
        linarith
      exact ⟨hlip.trans (hbound_d0.trans hb1), hlip.trans (hbound_d0.trans hb2)⟩

lemma abs_cutoffChi_succ_sub_pred_x_le_j {m i j : ℕ} (hm : 3 ≤ m) (hi1 : 1 ≤ i) (hi2 : i ≤ m - 1)
    (hj : 1 ≤ j) :
    |cutoffChi m (i + 1) j - cutoffChi m (i - 1) j| ≤ 24 / (j : ℝ) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  by_cases hi_one : i = 1
  · subst hi_one
    rw [cutoffChi_of_out (by omega : ¬(1 ≤ 0 ∧ 0 ≤ m - 1)), sub_zero]
    by_cases hm3 : m = 3
    · subst hm3
      have h2 := cutoffChi_pred_of_pos (m := 3) (j := j) (by omega) hj
      norm_num at h2
      rw [h2, abs_zero]
      positivity
    · by_cases hj2 : 2 ≤ j
      · have hc : cutoffChi m 2 j = 0 := by
          rw [cutoffChi_of_mem (by omega) (by omega : 2 ≤ m - 1)]
          apply cutoffPhi_of_ge_one
          have hd_pos := smoothConeDist_pos hm (by omega : 1 ≤ 2) (by omega : 2 ≤ m - 1)
          rw [le_div_iff₀ hd_pos, one_mul]
          exact (smoothConeDist_lt_two_of_two hm).le.trans (by exact_mod_cast hj2)
        rw [hc, abs_zero]
        positivity
      · have hj1 : j = 1 := by omega
        subst hj1
        rw [Nat.cast_one, div_one, abs_of_nonneg (cutoffChi_nonneg m 2 1)]
        exact (cutoffChi_le_one m 2 1).trans (by norm_num)
  · have hi_ge2 : 2 ≤ i := by omega
    have htri : |cutoffChi m (i + 1) j - cutoffChi m (i - 1) j| ≤
        |cutoffChi m (i + 1) j - cutoffChi m i j| +
          |cutoffChi m i j - cutoffChi m (i - 1) j| := abs_sub_le _ _ _
    have h1 := (abs_cutoffChi_sub_x_le hm hi1 hi2 hj).2
    have h2 := (abs_cutoffChi_sub_x_le hm (by omega : 1 ≤ i - 1) (by omega : i - 1 ≤ m - 1) hj).2
    have hieq : i - 1 + 1 = i := by omega
    rw [hieq] at h2
    have hsum24 : (12 : ℝ) / (j : ℝ) + 12 / (j : ℝ) = 24 / (j : ℝ) := by ring
    linarith

lemma abs_cutoffChi_second_diff_y_le {m i j : ℕ} (hm : 3 ≤ m) (hi1 : 1 ≤ i) (hi2 : i ≤ m - 1)
    (hj : 1 ≤ j) :
    |cutoffChi m i (j + 1) - 2 * cutoffChi m i j + cutoffChi m i (j - 1)| ≤
      96 / ((coneDist m i : ℝ) * (j : ℝ)) := by
  have hd_pos := smoothConeDist_pos hm hi1 hi2
  have hcd_pos : (0 : ℝ) < (coneDist m i : ℝ) := Nat.cast_pos.mpr (coneDist_pos m i)
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  by_cases hj1 : j = 1
  · subst hj1
    rw [Nat.cast_one, mul_one, show (1 : ℕ) + 1 = 2 from rfl, show (1 : ℕ) - 1 = 0 from rfl]
    by_cases hcd8 : 8 ≤ coneDist m i
    · have ha : (2 : ℝ) / smoothConeDist m i ≤ 1 / 2 := by
        have h4 : (8 : ℝ) ≤ (coneDist m i : ℝ) := by exact_mod_cast hcd8
        have hd4 : 4 ≤ smoothConeDist m i := by
          linarith [coneDist_le_two_mul_smoothConeDist hm hi1 hi2]
        rw [div_le_div_iff₀ hd_pos zero_lt_two]
        linarith
      have hc2 : cutoffChi m i 2 = 1 := by
        rw [cutoffChi_of_mem hi1 hi2]
        exact cutoffPhi_of_le_half (by exact_mod_cast ha)
      have hc1 : cutoffChi m i 1 = 1 := by
        rw [cutoffChi_of_mem hi1 hi2]
        have ha1 : (1 : ℝ) / smoothConeDist m i ≤ 1 / 2 := by
          rw [div_le_iff₀ hd_pos] at ha ⊢
          linarith
        exact cutoffPhi_of_le_half (by exact_mod_cast ha1)
      have hc0 : cutoffChi m i 0 = 1 := cutoffChi_zero hi1 hi2
      rw [hc2, hc1, hc0]
      norm_num
      positivity
    · have hcd7 : (coneDist m i : ℝ) ≤ 7 := by exact_mod_cast (by omega : coneDist m i ≤ 7)
      have h00 := cutoffChi_nonneg m i 0
      have h01 := cutoffChi_le_one m i 0
      have h10 := cutoffChi_nonneg m i 1
      have h11 := cutoffChi_le_one m i 1
      have h20 := cutoffChi_nonneg m i 2
      have h21 := cutoffChi_le_one m i 2
      have habs : |cutoffChi m i 2 - 2 * cutoffChi m i 1 + cutoffChi m i 0| ≤ 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have h96 : (2 : ℝ) ≤ 96 / (coneDist m i : ℝ) := by
        rw [le_div_iff₀ hcd_pos]
        linarith
      exact habs.trans h96
  · have hj2 : 2 ≤ j := by omega
    rw [cutoffChi_of_mem hi1 hi2, cutoffChi_of_mem hi1 hi2, cutoffChi_of_mem hi1 hi2]
    by_cases hj_ge : smoothConeDist m i ≤ ((j - 1 : ℕ) : ℝ)
    · have hm1 : 1 ≤ ((j - 1 : ℕ) : ℝ) / smoothConeDist m i := by
        rw [le_div_iff₀ hd_pos, one_mul]; exact hj_ge
      have h0 : 1 ≤ (j : ℝ) / smoothConeDist m i := by
        rw [le_div_iff₀ hd_pos, one_mul]
        have : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : j - 1 ≤ j)
        linarith
      have hp1 : 1 ≤ ((j + 1 : ℕ) : ℝ) / smoothConeDist m i := by
        rw [le_div_iff₀ hd_pos, one_mul]
        have : ((j - 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j - 1 ≤ j + 1)
        linarith
      rw [cutoffPhi_of_ge_one hp1, cutoffPhi_of_ge_one h0, cutoffPhi_of_ge_one hm1]
      norm_num
      positivity
    · have hj_lt : ((j - 1 : ℕ) : ℝ) < smoothConeDist m i := lt_of_not_ge hj_ge
      have hj_le2d : (j : ℝ) ≤ 2 * smoothConeDist m i := by
        have : (j : ℝ) ≤ 2 * ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ 2 * (j - 1))
        linarith
      set a := ((j - 1 : ℕ) : ℝ) / smoothConeDist m i
      set c := (j : ℝ) / smoothConeDist m i
      set b := ((j + 1 : ℕ) : ℝ) / smoothConeDist m i
      have ha_diff : a - c = -(1 / smoothConeDist m i) := by
        dsimp only [a, c]; rw [Nat.cast_sub hj]; field_simp [hd_pos.ne']; ring
      have hb_diff : b - c = 1 / smoothConeDist m i := by
        dsimp only [b, c]; push_cast; field_simp [hd_pos.ne']; ring
      have hid : cutoffPhi b - 2 * cutoffPhi c + cutoffPhi a =
          (cutoffPhi b - cutoffPhi c - cutoffPhiDeriv c * (b - c)) +
            (cutoffPhi a - cutoffPhi c - cutoffPhiDeriv c * (a - c)) := by
        have hsum0 : (b - c) + (a - c) = 0 := by rw [ha_diff, hb_diff]; ring
        calc cutoffPhi b - 2 * cutoffPhi c + cutoffPhi a
            = (cutoffPhi b - cutoffPhi c - cutoffPhiDeriv c * (b - c)) +
                (cutoffPhi a - cutoffPhi c - cutoffPhiDeriv c * (a - c)) +
                cutoffPhiDeriv c * ((b - c) + (a - c)) := by ring
          _ = (cutoffPhi b - cutoffPhi c - cutoffPhiDeriv c * (b - c)) +
                (cutoffPhi a - cutoffPhi c - cutoffPhiDeriv c * (a - c)) := by
              rw [hsum0, mul_zero, add_zero]
      have ht1 := abs_cutoffPhi_taylor_le c b
      have ht2 := abs_cutoffPhi_taylor_le c a
      have hb_sq : (b - c) ^ 2 = (1 / smoothConeDist m i) ^ 2 := by rw [hb_diff]
      have ha_sq : (a - c) ^ 2 = (1 / smoothConeDist m i) ^ 2 := by rw [ha_diff]; ring
      have htri : |cutoffPhi b - 2 * cutoffPhi c + cutoffPhi a| ≤
          24 * (1 / smoothConeDist m i) ^ 2 := by
        rw [hid]
        calc |(cutoffPhi b - cutoffPhi c - cutoffPhiDeriv c * (b - c)) +
              (cutoffPhi a - cutoffPhi c - cutoffPhiDeriv c * (a - c))|
            ≤ |cutoffPhi b - cutoffPhi c - cutoffPhiDeriv c * (b - c)| +
              |cutoffPhi a - cutoffPhi c - cutoffPhiDeriv c * (a - c)| := abs_add_le _ _
          _ ≤ 12 * (b - c) ^ 2 + 12 * (a - c) ^ 2 := add_le_add ht1 ht2
          _ = 24 * (1 / smoothConeDist m i) ^ 2 := by rw [hb_sq, ha_sq]; ring
      have hfin : 24 * (1 / smoothConeDist m i) ^ 2 ≤ 96 / ((coneDist m i : ℝ) * (j : ℝ)) := by
        have hcd2 := coneDist_le_two_mul_smoothConeDist hm hi1 hi2
        rw [div_pow, one_pow, mul_div_assoc', div_le_div_iff₀ (sq_pos_of_pos hd_pos)
          (mul_pos hcd_pos hj_pos)]
        nlinarith [mul_nonneg (sub_nonneg.mpr hcd2) (sub_nonneg.mpr hj_le2d)]
      exact htri.trans hfin

private lemma second_diff_cutoff_algebra {d0 dp dm j : ℝ}
    (hd0 : 0 < d0) (hdp : 0 < dp) (hdm : 0 < dm) (hj : 0 < j)
    (hdp1 : |dp - d0| ≤ 1) (hdm1 : |d0 - dm| ≤ 1)
    (hp2 : d0 ≤ 2 * dp) (hm2 : d0 ≤ 2 * dm)
    (hsec : |d0 * (dp - 2 * d0 + dm)| ≤ 1) (hj2d : j < 2 * d0) :
    |cutoffPhi (j / dp) - 2 * cutoffPhi (j / d0) + cutoffPhi (j / dm)| ≤ 912 / (j * d0) := by
  set c := j / d0
  set b := j / dp
  set a := j / dm
  have hid : cutoffPhi b - 2 * cutoffPhi c + cutoffPhi a =
      (cutoffPhi b - cutoffPhi c - cutoffPhiDeriv c * (b - c)) +
        (cutoffPhi a - cutoffPhi c - cutoffPhiDeriv c * (a - c)) +
        cutoffPhiDeriv c * (b - 2 * c + a) := by ring
  have htb := abs_cutoffPhi_taylor_le c b
  have hta := abs_cutoffPhi_taylor_le c a
  have hbc_sq : (b - c) ^ 2 ≤ 4 * j ^ 2 / d0 ^ 4 := by
    have heq : b - c = j * (d0 - dp) / (d0 * dp) := by
      dsimp only [b, c]; field_simp [hd0.ne', hdp.ne']
    have hsub : |d0 - dp| ≤ 1 := by rwa [abs_sub_comm]
    have hnum_sq : (j * (d0 - dp)) ^ 2 ≤ j ^ 2 := by
      rw [← sq_abs]
      have hmul : |j * (d0 - dp)| ≤ j := by
        rw [abs_mul, abs_of_pos hj]
        calc j * |d0 - dp| ≤ j * 1 := mul_le_mul_of_nonneg_left hsub hj.le
          _ = j := mul_one j
      exact pow_le_pow_left₀ (abs_nonneg _) hmul 2
    have hden_sq : d0 ^ 4 / 4 ≤ (d0 * dp) ^ 2 := by
      have : d0 ^ 2 ≤ 2 * (d0 * dp) := by nlinarith [hd0]
      nlinarith [sq_nonneg d0, sq_nonneg dp]
    rw [heq, div_pow, div_le_div_iff₀ (sq_pos_of_pos (mul_pos hd0 hdp)) (pow_pos hd0 4)]
    nlinarith [pow_pos hd0 4]
  have hac_sq : (a - c) ^ 2 ≤ 4 * j ^ 2 / d0 ^ 4 := by
    have heq : a - c = j * (d0 - dm) / (d0 * dm) := by
      dsimp only [a, c]; field_simp [hd0.ne', hdm.ne']
    have hnum_sq : (j * (d0 - dm)) ^ 2 ≤ j ^ 2 := by
      rw [← sq_abs]
      have hmul : |j * (d0 - dm)| ≤ j := by
        rw [abs_mul, abs_of_pos hj]
        calc j * |d0 - dm| ≤ j * 1 := mul_le_mul_of_nonneg_left hdm1 hj.le
          _ = j := mul_one j
      exact pow_le_pow_left₀ (abs_nonneg _) hmul 2
    have hden_sq : d0 ^ 4 / 4 ≤ (d0 * dm) ^ 2 := by
      have : d0 ^ 2 ≤ 2 * (d0 * dm) := by nlinarith [hd0]
      nlinarith [sq_nonneg d0, sq_nonneg dm]
    rw [heq, div_pow, div_le_div_iff₀ (sq_pos_of_pos (mul_pos hd0 hdm)) (pow_pos hd0 4)]
    nlinarith [pow_pos hd0 4]
  have h2nd_alg : b - 2 * c + a =
      j * (2 * (dp - d0) * (d0 - dm) - d0 * (dp - 2 * d0 + dm)) / (dp * d0 * dm) := by
    dsimp only [a, b, c]; field_simp [hd0.ne', hdp.ne', hdm.ne']; ring
  have hnum_2nd : |2 * (dp - d0) * (d0 - dm) - d0 * (dp - 2 * d0 + dm)| ≤ 3 := by
    calc |2 * (dp - d0) * (d0 - dm) - d0 * (dp - 2 * d0 + dm)|
        ≤ |2 * (dp - d0) * (d0 - dm)| + |d0 * (dp - 2 * d0 + dm)| := abs_sub _ _
      _ ≤ 2 * 1 * 1 + 1 := by
          refine add_le_add ?_ hsec
          rw [abs_mul, abs_mul, abs_two]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hdp1 zero_le_two) hdm1
            (abs_nonneg _) (by positivity)
      _ = 3 := by norm_num
  have hden_2nd : d0 ^ 3 / 4 ≤ dp * d0 * dm := by
    have h1 : d0 ^ 2 / 4 ≤ dp * dm := by nlinarith [hp2, hm2]
    nlinarith [hd0]
  have hlin_bound : |cutoffPhiDeriv c * (b - 2 * c + a)| ≤ 36 * j / d0 ^ 3 := by
    rw [abs_mul, h2nd_alg, abs_div, abs_mul, abs_of_pos hj,
      abs_of_pos (mul_pos (mul_pos hdp hd0) hdm)]
    have hderiv := abs_cutoffPhiDeriv_le c
    have hnum : j * |2 * (dp - d0) * (d0 - dm) - d0 * (dp - 2 * d0 + dm)| ≤ 3 * j := by
      nlinarith [hj, hnum_2nd]
    have hfrac : j * |2 * (dp - d0) * (d0 - dm) - d0 * (dp - 2 * d0 + dm)| /
        (dp * d0 * dm) ≤ 12 * j / d0 ^ 3 := by
      rw [div_le_div_iff₀ (mul_pos (mul_pos hdp hd0) hdm) (pow_pos hd0 3)]
      nlinarith [hnum, hden_2nd, pow_pos hd0 3]
    calc |cutoffPhiDeriv c| *
            (j * |2 * (dp - d0) * (d0 - dm) - d0 * (dp - 2 * d0 + dm)| / (dp * d0 * dm))
        ≤ 3 * (12 * j / d0 ^ 3) := mul_le_mul hderiv hfrac (by positivity) (by norm_num)
      _ = 36 * j / d0 ^ 3 := by ring
  have htb_d0 : |cutoffPhi b - cutoffPhi c - cutoffPhiDeriv c * (b - c)| ≤
      48 * (j ^ 2 / d0 ^ 4) := by
    have : 12 * (b - c) ^ 2 ≤ 12 * (4 * j ^ 2 / d0 ^ 4) :=
      mul_le_mul_of_nonneg_left hbc_sq (by norm_num)
    linarith [htb, show 12 * (4 * j ^ 2 / d0 ^ 4) = 48 * (j ^ 2 / d0 ^ 4) by ring]
  have hta_d0 : |cutoffPhi a - cutoffPhi c - cutoffPhiDeriv c * (a - c)| ≤
      48 * (j ^ 2 / d0 ^ 4) := by
    have : 12 * (a - c) ^ 2 ≤ 12 * (4 * j ^ 2 / d0 ^ 4) :=
      mul_le_mul_of_nonneg_left hac_sq (by norm_num)
    linarith [hta, show 12 * (4 * j ^ 2 / d0 ^ 4) = 48 * (j ^ 2 / d0 ^ 4) by ring]
  have htot_d0 : |cutoffPhi b - 2 * cutoffPhi c + cutoffPhi a| ≤
      96 * (j ^ 2 / d0 ^ 4) + 36 * (j / d0 ^ 3) := by
    rw [hid]
    calc |cutoffPhi b - cutoffPhi c - cutoffPhiDeriv c * (b - c) +
            (cutoffPhi a - cutoffPhi c - cutoffPhiDeriv c * (a - c)) +
            cutoffPhiDeriv c * (b - 2 * c + a)|
        ≤ |cutoffPhi b - cutoffPhi c - cutoffPhiDeriv c * (b - c) +
            (cutoffPhi a - cutoffPhi c - cutoffPhiDeriv c * (a - c))| +
          |cutoffPhiDeriv c * (b - 2 * c + a)| := abs_add_le _ _
      _ ≤ (|cutoffPhi b - cutoffPhi c - cutoffPhiDeriv c * (b - c)| +
            |cutoffPhi a - cutoffPhi c - cutoffPhiDeriv c * (a - c)|) +
          |cutoffPhiDeriv c * (b - 2 * c + a)| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (48 * (j ^ 2 / d0 ^ 4) + 48 * (j ^ 2 / d0 ^ 4)) + 36 * (j / d0 ^ 3) :=
          add_le_add (add_le_add htb_d0 hta_d0)
            (le_trans hlin_bound (le_of_eq (by ring)))
      _ = 96 * (j ^ 2 / d0 ^ 4) + 36 * (j / d0 ^ 3) := by ring
  have hcomp1 : j ^ 2 / d0 ^ 4 ≤ 8 / (j * d0) := by
    rw [div_le_div_iff₀ (pow_pos hd0 4) (mul_pos hj hd0)]
    have h3 : j ^ 3 ≤ 8 * d0 ^ 3 := by
      calc j ^ 3 ≤ (2 * d0) ^ 3 := pow_le_pow_left₀ hj.le hj2d.le 3
        _ = 8 * d0 ^ 3 := by ring
    have hm := mul_le_mul_of_nonneg_right h3 hd0.le
    calc j ^ 2 * (j * d0) = j ^ 3 * d0 := by ring
      _ ≤ 8 * d0 ^ 3 * d0 := hm
      _ = 8 * d0 ^ 4 := by ring
  have hcomp2 : j / d0 ^ 3 ≤ 4 / (j * d0) := by
    rw [div_le_div_iff₀ (pow_pos hd0 3) (mul_pos hj hd0)]
    have h2 : j ^ 2 ≤ 4 * d0 ^ 2 := by
      calc j ^ 2 ≤ (2 * d0) ^ 2 := pow_le_pow_left₀ hj.le hj2d.le 2
        _ = 4 * d0 ^ 2 := by ring
    have hm := mul_le_mul_of_nonneg_right h2 hd0.le
    calc j * (j * d0) = j ^ 2 * d0 := by ring
      _ ≤ 4 * d0 ^ 2 * d0 := hm
      _ = 4 * d0 ^ 3 := by ring
  calc |cutoffPhi (j / dp) - 2 * cutoffPhi (j / d0) + cutoffPhi (j / dm)|
      ≤ 96 * (j ^ 2 / d0 ^ 4) + 36 * (j / d0 ^ 3) := htot_d0
    _ ≤ 96 * (8 / (j * d0)) + 36 * (4 / (j * d0)) :=
        add_le_add (mul_le_mul_of_nonneg_left hcomp1 (by norm_num))
          (mul_le_mul_of_nonneg_left hcomp2 (by norm_num))
    _ = 912 / (j * d0) := by ring

lemma abs_cutoffChi_second_diff_x_le {m i j : ℕ} (hm : 3 ≤ m) (hi1 : 1 ≤ i) (hi2 : i ≤ m - 1)
    (hj : 1 ≤ j) :
    |cutoffChi m (i + 1) j - 2 * cutoffChi m i j + cutoffChi m (i - 1) j| ≤
      1824 / ((coneDist m i : ℝ) * (j : ℝ)) := by
  have hcd_pos : (0 : ℝ) < (coneDist m i : ℝ) := Nat.cast_pos.mpr (coneDist_pos m i)
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  by_cases hi_one : i = 1
  · subst hi_one
    rw [cutoffChi_of_out (by omega : ¬(1 ≤ 0 ∧ 0 ≤ m - 1)), cutoffChi_one_of_pos (by omega) hj]
    simp only [mul_zero, sub_zero, add_zero]
    rw [coneDist_one, Nat.cast_one, one_mul]
    by_cases hm3 : m = 3
    · subst hm3
      have h2 := cutoffChi_pred_of_pos (m := 3) (j := j) (by omega) hj
      norm_num at h2
      rw [h2, abs_zero]
      positivity
    · by_cases hj2 : 2 ≤ j
      · have hc : cutoffChi m 2 j = 0 := by
          rw [cutoffChi_of_mem (by omega) (by omega : 2 ≤ m - 1)]
          apply cutoffPhi_of_ge_one
          have hd_pos := smoothConeDist_pos hm (by omega : 1 ≤ 2) (by omega : 2 ≤ m - 1)
          rw [le_div_iff₀ hd_pos, one_mul]
          exact (smoothConeDist_lt_two_of_two hm).le.trans (by exact_mod_cast hj2)
        rw [hc, abs_zero]
        positivity
      · have hj1 : j = 1 := by omega
        subst hj1
        rw [Nat.cast_one, div_one, abs_of_nonneg (cutoffChi_nonneg m 2 1)]
        exact (cutoffChi_le_one m 2 1).trans (by norm_num)
  · by_cases hi_last : i = m - 1
    · subst hi_last
      rw [cutoffChi_of_out (by omega : ¬(1 ≤ m - 1 + 1 ∧ m - 1 + 1 ≤ m - 1)),
        cutoffChi_pred_of_pos (by omega) hj]
      simp only [mul_zero, sub_zero, zero_add]
      rw [coneDist_sub_one, Nat.cast_one, one_mul]
      by_cases hm3 : m = 3
      · subst hm3
        have h1 : cutoffChi 3 (3 - 1 - 1) j = 0 := cutoffChi_one_of_pos (by omega) hj
        rw [h1, abs_zero]
        positivity
      · have h2m : smoothConeDist m (m - 2) = smoothConeDist m 2 :=
          smoothConeDist_sub_right m 2 (by omega)
        by_cases hj2 : 2 ≤ j
        · have hc : cutoffChi m (m - 1 - 1) j = 0 := by
            rw [cutoffChi_of_mem (by omega) (by omega : m - 1 - 1 ≤ m - 1)]
            apply cutoffPhi_of_ge_one
            rw [show m - 1 - 1 = m - 2 by omega, h2m]
            have hd_pos := smoothConeDist_pos hm (by omega : 1 ≤ 2) (by omega : 2 ≤ m - 1)
            rw [le_div_iff₀ hd_pos, one_mul]
            exact (smoothConeDist_lt_two_of_two hm).le.trans (by exact_mod_cast hj2)
          rw [hc, abs_zero]
          positivity
        · have hj1 : j = 1 := by omega
          subst hj1
          rw [Nat.cast_one, div_one, abs_of_nonneg (cutoffChi_nonneg m (m - 1 - 1) 1)]
          exact (cutoffChi_le_one m (m - 1 - 1) 1).trans (by norm_num)
    · have hi_ge2 : 2 ≤ i := by omega
      have hi_le : i + 1 ≤ m - 1 := by omega
      have hd0_pos := smoothConeDist_pos hm hi1 hi2
      have hdp_pos := smoothConeDist_pos hm (by omega : 1 ≤ i + 1) hi_le
      have hdm_pos := smoothConeDist_pos hm (by omega : 1 ≤ i - 1) (by omega : i - 1 ≤ m - 1)
      rw [cutoffChi_of_mem (by omega : 1 ≤ i + 1) hi_le, cutoffChi_of_mem hi1 hi2,
        cutoffChi_of_mem (by omega : 1 ≤ i - 1) (by omega : i - 1 ≤ m - 1)]
      by_cases hge : smoothConeDist m i ≤ (j : ℝ) ∧ smoothConeDist m (i + 1) ≤ (j : ℝ) ∧
          smoothConeDist m (i - 1) ≤ (j : ℝ)
      · have h0 : 1 ≤ (j : ℝ) / smoothConeDist m i := (le_div_iff₀ hd0_pos).mpr (by linarith)
        have hp : 1 ≤ (j : ℝ) / smoothConeDist m (i + 1) := (le_div_iff₀ hdp_pos).mpr (by linarith)
        have hm1 : 1 ≤ (j : ℝ) / smoothConeDist m (i - 1) := (le_div_iff₀ hdm_pos).mpr (by linarith)
        rw [cutoffPhi_of_ge_one hp, cutoffPhi_of_ge_one h0, cutoffPhi_of_ge_one hm1]
        norm_num
        positivity
      · have hp_r2 := smoothConeDist_le_two_mul_succ hm hi1 hi_le
        have hm_r1 := smoothConeDist_succ_le_two_mul hm (by omega : 1 ≤ i - 1)
          (by omega : i - 1 + 1 ≤ m - 1)
        have hieq : i - 1 + 1 = i := by omega
        rw [hieq] at hm_r1
        have hmax : (j : ℝ) < smoothConeDist m i ∨ (j : ℝ) < smoothConeDist m (i + 1) ∨
            (j : ℝ) < smoothConeDist m (i - 1) := by
          by_cases h1 : smoothConeDist m i ≤ (j : ℝ)
          · by_cases h2 : smoothConeDist m (i + 1) ≤ (j : ℝ)
            · right; right; by_contra h3; exact hge ⟨h1, h2, not_lt.mp h3⟩
            · right; left; exact lt_of_not_ge h2
          · left; exact lt_of_not_ge h1
        have hp_r1 := smoothConeDist_succ_le_two_mul hm hi1 hi_le
        have hm_r2 := smoothConeDist_le_two_mul_succ hm (by omega : 1 ≤ i - 1)
          (by omega : i - 1 + 1 ≤ m - 1)
        rw [hieq] at hm_r2
        have hj_lt_d0 : (j : ℝ) < 2 * smoothConeDist m i := by
          rcases hmax with h | h | h
          · linarith [hd0_pos]
          · linarith [hp_r1]
          · linarith [hm_r2]
        have hdp_sub := abs_smoothConeDist_succ_sub_le (by omega) (by omega : i + 1 ≤ m)
        have hdm_sub := abs_smoothConeDist_succ_sub_le (by omega) (by omega : i - 1 + 1 ≤ m)
        rw [hieq] at hdm_sub
        have hsec : |smoothConeDist m i * (smoothConeDist m (i + 1) - 2 * smoothConeDist m i +
            smoothConeDist m (i - 1))| ≤ 1 := by
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
          rw [smoothConeDist_second_diff (by omega) hi1, abs_mul, abs_of_pos hd0_pos,
            abs_div, abs_neg, abs_two, abs_of_pos hm_pos, mul_div_assoc', div_le_one hm_pos]
          linarith [smoothConeDist_le_div_four m i (by omega)]
        have halg := second_diff_cutoff_algebra hd0_pos hdp_pos hdm_pos hj_pos
          hdp_sub hdm_sub hp_r2 hm_r1 hsec hj_lt_d0
        have hcd2 := coneDist_le_two_mul_smoothConeDist hm hi1 hi2
        have hfinal : 912 / ((j : ℝ) * smoothConeDist m i) ≤
            1824 / ((coneDist m i : ℝ) * (j : ℝ)) := by
          rw [div_le_div_iff₀ (mul_pos hj_pos hd0_pos) (mul_pos hcd_pos hj_pos)]
          nlinarith [hj_pos, hcd2]
        exact halg.trans hfinal

private lemma mixed_diff_cutoff_algebra {d0 d1 j : ℝ}
    (hd0 : 0 < d0) (hd1 : 0 < d1) (hj : 0 < j)
    (hd10 : |d1 - d0| ≤ 1) (hr2 : d0 ≤ 2 * d1) (hj2d : j < 2 * d0) :
    |(cutoffPhi ((j + 1) / d1) - cutoffPhi (j / d1)) -
      (cutoffPhi ((j + 1) / d0) - cutoffPhi (j / d0))| ≤ 516 / (j * d0) := by
  set a0 := j / d0
  set b0 := (j + 1) / d0
  set a1 := j / d1
  set b1 := (j + 1) / d1
  have hdiff0 : b0 - a0 = 1 / d0 := by dsimp only [b0, a0]; field_simp [hd0.ne']; ring
  have hdiff1 : b1 - a1 = 1 / d1 := by dsimp only [b1, a1]; field_simp [hd1.ne']; ring
  have hid : (cutoffPhi b1 - cutoffPhi a1) - (cutoffPhi b0 - cutoffPhi a0) =
      (cutoffPhi b1 - cutoffPhi a1 - cutoffPhiDeriv a1 * (b1 - a1)) -
        (cutoffPhi b0 - cutoffPhi a0 - cutoffPhiDeriv a0 * (b0 - a0)) +
        (cutoffPhiDeriv a1 - cutoffPhiDeriv a0) * (b1 - a1) +
        cutoffPhiDeriv a0 * ((b1 - a1) - (b0 - a0)) := by ring
  have ht1 := abs_cutoffPhi_taylor_le a1 b1
  have ht0 := abs_cutoffPhi_taylor_le a0 b0
  rw [hdiff1] at ht1
  rw [hdiff0] at ht0
  have ht1_d0 : 12 * (1 / d1) ^ 2 ≤ 48 / d0 ^ 2 := by
    rw [div_pow, one_pow, mul_div_assoc', div_le_div_iff₀ (sq_pos_of_pos hd1) (sq_pos_of_pos hd0)]
    nlinarith [hr2]
  have hsub' : |d0 - d1| ≤ 1 := by rwa [abs_sub_comm]
  have hl1 : |(cutoffPhiDeriv a1 - cutoffPhiDeriv a0) * (b1 - a1)| ≤ 96 * j / d0 ^ 3 := by
    have hda := abs_cutoffPhiDeriv_sub_le a0 a1
    have ha_diff : |a1 - a0| ≤ 2 * j / d0 ^ 2 := by
      have heq : a1 - a0 = j * (d0 - d1) / (d0 * d1) := by
        dsimp only [a1, a0]; field_simp [hd0.ne', hd1.ne']
      have hmul : j * |d0 - d1| ≤ j := by
        calc j * |d0 - d1| ≤ j * 1 := mul_le_mul_of_nonneg_left hsub' hj.le
          _ = j := mul_one j
      rw [heq, abs_div, abs_mul, abs_of_pos hj, abs_of_pos (mul_pos hd0 hd1),
        div_le_div_iff₀ (mul_pos hd0 hd1) (sq_pos_of_pos hd0)]
      have hnum_sq : j * |d0 - d1| * d0 ^ 2 ≤ j * d0 ^ 2 :=
        mul_le_mul_of_nonneg_right hmul (sq_nonneg d0)
      have hjd0 : 0 ≤ j * d0 := mul_nonneg hj.le hd0.le
      have hden_sq : j * d0 ^ 2 ≤ 2 * j * (d0 * d1) := by
        have hm := mul_le_mul_of_nonneg_left hr2 hjd0
        linarith
      linarith
    have hb1_d0 : |b1 - a1| ≤ 2 / d0 := by
      rw [hdiff1, abs_of_pos (div_pos one_pos hd1), div_le_div_iff₀ hd1 hd0]
      linarith [hr2]
    rw [abs_mul]
    calc |cutoffPhiDeriv a1 - cutoffPhiDeriv a0| * |b1 - a1|
        ≤ (24 * |a1 - a0|) * (2 / d0) :=
          mul_le_mul hda hb1_d0 (abs_nonneg _) (by positivity)
      _ ≤ (24 * (2 * j / d0 ^ 2)) * (2 / d0) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_diff (by norm_num))
            (by positivity)
      _ = 96 * j / d0 ^ 3 := by ring
  have hl2 : |cutoffPhiDeriv a0 * ((b1 - a1) - (b0 - a0))| ≤ 6 / d0 ^ 2 := by
    have hderiv := abs_cutoffPhiDeriv_le a0
    have hsub_inv : |(b1 - a1) - (b0 - a0)| ≤ 2 / d0 ^ 2 := by
      rw [hdiff1, hdiff0]
      have heq : 1 / d1 - 1 / d0 = (d0 - d1) / (d0 * d1) := by
        field_simp [hd0.ne', hd1.ne']
      rw [heq, abs_div, abs_of_pos (mul_pos hd0 hd1),
        div_le_div_iff₀ (mul_pos hd0 hd1) (sq_pos_of_pos hd0)]
      nlinarith [hr2]
    rw [abs_mul]
    calc |cutoffPhiDeriv a0| * |(b1 - a1) - (b0 - a0)|
        ≤ 3 * (2 / d0 ^ 2) := mul_le_mul hderiv hsub_inv (abs_nonneg _) (by norm_num)
      _ = 6 / d0 ^ 2 := by ring
  have htri : |(cutoffPhi b1 - cutoffPhi a1) - (cutoffPhi b0 - cutoffPhi a0)| ≤
      66 * (1 / d0 ^ 2) + 96 * (j / d0 ^ 3) := by
    rw [hid]
    calc |(cutoffPhi b1 - cutoffPhi a1 - cutoffPhiDeriv a1 * (b1 - a1)) -
            (cutoffPhi b0 - cutoffPhi a0 - cutoffPhiDeriv a0 * (b0 - a0)) +
            (cutoffPhiDeriv a1 - cutoffPhiDeriv a0) * (b1 - a1) +
            cutoffPhiDeriv a0 * ((b1 - a1) - (b0 - a0))|
        ≤ |(cutoffPhi b1 - cutoffPhi a1 - cutoffPhiDeriv a1 * (b1 - a1)) -
            (cutoffPhi b0 - cutoffPhi a0 - cutoffPhiDeriv a0 * (b0 - a0)) +
            (cutoffPhiDeriv a1 - cutoffPhiDeriv a0) * (b1 - a1)| +
          |cutoffPhiDeriv a0 * ((b1 - a1) - (b0 - a0))| := abs_add_le _ _
      _ ≤ (|(cutoffPhi b1 - cutoffPhi a1 - cutoffPhiDeriv a1 * (b1 - a1)) -
              (cutoffPhi b0 - cutoffPhi a0 - cutoffPhiDeriv a0 * (b0 - a0))| +
            |(cutoffPhiDeriv a1 - cutoffPhiDeriv a0) * (b1 - a1)|) +
          |cutoffPhiDeriv a0 * ((b1 - a1) - (b0 - a0))| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ 66 * (1 / d0 ^ 2) + 96 * (j / d0 ^ 3) := by
          have hsub : |(cutoffPhi b1 - cutoffPhi a1 - cutoffPhiDeriv a1 * (b1 - a1)) -
              (cutoffPhi b0 - cutoffPhi a0 - cutoffPhiDeriv a0 * (b0 - a0))| ≤
              60 / d0 ^ 2 := by
            rw [hdiff1, hdiff0]
            calc |(cutoffPhi b1 - cutoffPhi a1 - cutoffPhiDeriv a1 * (1 / d1)) -
                  (cutoffPhi b0 - cutoffPhi a0 - cutoffPhiDeriv a0 * (1 / d0))|
                ≤ |cutoffPhi b1 - cutoffPhi a1 - cutoffPhiDeriv a1 * (1 / d1)| +
                  |cutoffPhi b0 - cutoffPhi a0 - cutoffPhiDeriv a0 * (1 / d0)| := abs_sub _ _
              _ ≤ 12 * (1 / d1) ^ 2 + 12 * (1 / d0) ^ 2 := add_le_add ht1 ht0
              _ ≤ 48 / d0 ^ 2 + 12 / d0 ^ 2 :=
                  add_le_add ht1_d0 (le_of_eq (by ring))
              _ = 60 / d0 ^ 2 := by ring
          calc |(cutoffPhi b1 - cutoffPhi a1 - cutoffPhiDeriv a1 * (b1 - a1)) -
                  (cutoffPhi b0 - cutoffPhi a0 - cutoffPhiDeriv a0 * (b0 - a0))| +
                |(cutoffPhiDeriv a1 - cutoffPhiDeriv a0) * (b1 - a1)| +
                |cutoffPhiDeriv a0 * ((b1 - a1) - (b0 - a0))|
              ≤ 60 / d0 ^ 2 + 96 * j / d0 ^ 3 + 6 / d0 ^ 2 :=
                add_le_add (add_le_add hsub hl1) hl2
            _ = 66 * (1 / d0 ^ 2) + 96 * (j / d0 ^ 3) := by ring
  have hcomp1 : 1 / d0 ^ 2 ≤ 2 / (j * d0) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hd0) (mul_pos hj hd0)]
    nlinarith [hd0, hj2d]
  have hcomp2 : j / d0 ^ 3 ≤ 4 / (j * d0) := by
    rw [div_le_div_iff₀ (pow_pos hd0 3) (mul_pos hj hd0)]
    have h2 : j ^ 2 ≤ 4 * d0 ^ 2 := by
      calc j ^ 2 ≤ (2 * d0) ^ 2 := pow_le_pow_left₀ hj.le hj2d.le 2
        _ = 4 * d0 ^ 2 := by ring
    have hm := mul_le_mul_of_nonneg_right h2 hd0.le
    calc j * (j * d0) = j ^ 2 * d0 := by ring
      _ ≤ 4 * d0 ^ 2 * d0 := hm
      _ = 4 * d0 ^ 3 := by ring
  calc |(cutoffPhi b1 - cutoffPhi a1) - (cutoffPhi b0 - cutoffPhi a0)|
      ≤ 66 * (1 / d0 ^ 2) + 96 * (j / d0 ^ 3) := htri
    _ ≤ 66 * (2 / (j * d0)) + 96 * (4 / (j * d0)) :=
        add_le_add (mul_le_mul_of_nonneg_left hcomp1 (by norm_num))
          (mul_le_mul_of_nonneg_left hcomp2 (by norm_num))
    _ = 516 / (j * d0) := by ring

lemma abs_cutoffChi_mixed_diff_le {m i j : ℕ} (hm : 3 ≤ m) (hi1 : 1 ≤ i) (hi2 : i ≤ m - 1)
    (hj : 1 ≤ j) :
    |(cutoffChi m (i + 1) (j + 1) - cutoffChi m (i + 1) j) -
      (cutoffChi m i (j + 1) - cutoffChi m i j)| ≤ 1032 / ((coneDist m i : ℝ) * (j : ℝ)) := by
  have hcd_pos : (0 : ℝ) < (coneDist m i : ℝ) := Nat.cast_pos.mpr (coneDist_pos m i)
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  by_cases hi_last : i = m - 1
  · subst hi_last
    rw [cutoffChi_pred_of_pos (by omega) (by omega : 1 ≤ j + 1),
      cutoffChi_pred_of_pos (by omega) hj,
      cutoffChi_of_out (by omega), cutoffChi_of_out (by omega)]
    norm_num
    positivity
  · have hi_le : i + 1 ≤ m - 1 := by omega
    have hd0_pos := smoothConeDist_pos hm hi1 hi2
    have hd1_pos := smoothConeDist_pos hm (by omega : 1 ≤ i + 1) hi_le
    rw [cutoffChi_of_mem (by omega : 1 ≤ i + 1) hi_le, cutoffChi_of_mem (by omega) hi_le,
      cutoffChi_of_mem hi1 hi2, cutoffChi_of_mem hi1 hi2]
    by_cases hge : smoothConeDist m i ≤ (j : ℝ) ∧ smoothConeDist m (i + 1) ≤ (j : ℝ)
    · have ha0 : 1 ≤ (j : ℝ) / smoothConeDist m i := (le_div_iff₀ hd0_pos).mpr (by linarith)
      have hb0 : 1 ≤ ((j + 1 : ℕ) : ℝ) / smoothConeDist m i := by
        rw [le_div_iff₀ hd0_pos, one_mul]; push_cast; linarith
      have ha1 : 1 ≤ (j : ℝ) / smoothConeDist m (i + 1) := (le_div_iff₀ hd1_pos).mpr (by linarith)
      have hb1 : 1 ≤ ((j + 1 : ℕ) : ℝ) / smoothConeDist m (i + 1) := by
        rw [le_div_iff₀ hd1_pos, one_mul]; push_cast; linarith
      rw [cutoffPhi_of_ge_one hb1, cutoffPhi_of_ge_one ha1,
        cutoffPhi_of_ge_one hb0, cutoffPhi_of_ge_one ha0]
      norm_num
      positivity
    · have hr1 := smoothConeDist_succ_le_two_mul hm hi1 hi_le
      have hr2 := smoothConeDist_le_two_mul_succ hm hi1 hi_le
      have hmax : (j : ℝ) < smoothConeDist m i ∨ (j : ℝ) < smoothConeDist m (i + 1) := by
        by_cases h1 : smoothConeDist m i ≤ (j : ℝ)
        · right; by_contra h2; exact hge ⟨h1, not_lt.mp h2⟩
        · left; exact lt_of_not_ge h1
      have hj_lt_d0 : (j : ℝ) < 2 * smoothConeDist m i := by
        rcases hmax with h | h <;> linarith [hd0_pos, hr1]
      have hd_sub : |smoothConeDist m (i + 1) - smoothConeDist m i| ≤ 1 :=
        abs_smoothConeDist_succ_sub_le (by omega) (by omega)
      have halg := mixed_diff_cutoff_algebra hd0_pos hd1_pos hj_pos hd_sub hr2 hj_lt_d0
      have hj1_cast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      rw [hj1_cast]
      have hcd2 := coneDist_le_two_mul_smoothConeDist hm hi1 hi2
      have hfin : 516 / ((j : ℝ) * smoothConeDist m i) ≤
          1032 / ((coneDist m i : ℝ) * (j : ℝ)) := by
        rw [div_le_div_iff₀ (mul_pos hj_pos hd0_pos) (mul_pos hcd_pos hj_pos)]
        nlinarith [hj_pos, hcd2]
      exact halg.trans hfin

end Papers.arxiv_2604_15398
