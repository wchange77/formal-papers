module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long Li, Liang Ding, "SVD method for sparse
   recovery", arXiv:2506.11379, https://arxiv.org/abs/2506.11379. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.SoftThresholding

/-!
# Scalar Soft Thresholding Operator for $\ell^1$-SVD Sparsity Regularization

This module defines the scalar soft-thresholding operator $\mathcal{S}_\alpha$ with deadzone radius
$\alpha / 2$ and proves its piecewise branches, singular-value rescaling identity, $1$-Lipschitz
non-expansiveness, coordinate bias formulas, and one-dimensional quadratic growth / unique global
optimality for $(\sigma x - y)^2 + \alpha |x|$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_11379.softThresholdOp`: scalar soft thresholding with parameter $\alpha$.
- `Papers.arxiv_2506_11379.softThresholdOp_div_sq`: singular-value rescaling identity (Eq. 3.4).
- `Papers.arxiv_2506_11379.abs_softThresholdOp_sub_le`,
  `Papers.arxiv_2506_11379.lipschitzWith_softThresholdOp`: $1$-Lipschitz non-expansiveness
  (Lemma 3.7).
- `Papers.arxiv_2506_11379.sq_div_sq_softThresholdOp_sub_eq_min`: exact squared coordinate bias.
- `Papers.arxiv_2506_11379.l1Coord_quad_growth`, `Papers.arxiv_2506_11379.l1Coord_isMin_iff`:
  one-dimensional $\ell^1$ quadratic growth and unique global optimality.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.11379v1`):
- `\label{def3.2}`, `\label{equ3.4}`: `softThresholdOp`,
  `softThresholdOp_of_le_neg`, `softThresholdOp_of_abs_le`, `softThresholdOp_of_ge`,
  `softThresholdOp_div_sq`.
- `\label{lem3.7}`: `abs_softThresholdOp_sub_le`, `lipschitzWith_softThresholdOp`.
-/

public noncomputable section

namespace Papers.arxiv_2506_11379

/-- Scalar soft-thresholding function with regularization parameter $\alpha$, matching deadzone
radius $\alpha / 2$. -/
def softThresholdOp (α t : ℝ) : ℝ := Real.softThreshold (α / 2) t

/-- Unapplied definitional equality for `softThresholdOp`. -/
theorem softThresholdOp_def (α t : ℝ) : softThresholdOp α t = Real.softThreshold (α / 2) t := by
  rfl

/-- Lower active branch of scalar soft thresholding for $t \le -\alpha / 2$. -/
theorem softThresholdOp_of_le_neg {α t : ℝ} (hα : 0 ≤ α) (ht : t ≤ -(α / 2)) :
    softThresholdOp α t = t + α / 2 := Real.softThreshold_of_le_neg (by linarith) ht

/-- Deadzone branch of scalar soft thresholding for $|t| \le \alpha / 2$. -/
theorem softThresholdOp_of_abs_le {α t : ℝ} (ht : |t| ≤ α / 2) : softThresholdOp α t = 0 :=
  Real.softThreshold_of_abs_le ht

/-- Upper active branch of scalar soft thresholding for $\alpha / 2 \le t$. -/
theorem softThresholdOp_of_ge {α t : ℝ} (hα : 0 ≤ α) (ht : α / 2 ≤ t) :
    softThresholdOp α t = t - α / 2 := Real.softThreshold_of_ge (by linarith) ht

/-- Scalar soft thresholding maps $0$ to $0$ when $0 \le \alpha$. -/
@[simp] theorem softThresholdOp_zero_right {α : ℝ} (hα : 0 ≤ α) : softThresholdOp α 0 = 0 :=
  Real.softThreshold_zero_right_of_nonneg (by linarith)

/-- Scalar soft thresholding is odd in its second argument. -/
@[simp] theorem softThresholdOp_neg (α t : ℝ) : softThresholdOp α (-t) = -softThresholdOp α t :=
  Real.softThreshold_neg (α / 2) t

/-- Deadzone characterization of `softThresholdOp` for $0 \le \alpha$. -/
theorem softThresholdOp_eq_zero_iff {α t : ℝ} (hα : 0 ≤ α) :
    softThresholdOp α t = 0 ↔ |t| ≤ α / 2 := Real.softThreshold_eq_zero_iff (by linarith)

/-- Support characterization of `softThresholdOp` for $0 \le \alpha$. -/
theorem softThresholdOp_ne_zero_iff {α t : ℝ} (hα : 0 ≤ α) :
    softThresholdOp α t ≠ 0 ↔ α / 2 < |t| := by
  rw [ne_eq, softThresholdOp_eq_zero_iff hα, not_le]

/-- Strict positivity characterization of `softThresholdOp` for $0 \le \alpha$. -/
theorem softThresholdOp_pos_iff {α t : ℝ} (hα : 0 ≤ α) : 0 < softThresholdOp α t ↔ α / 2 < t :=
  Real.softThreshold_pos_iff (by linarith)

/-- Strict negativity characterization of `softThresholdOp` for $0 \le \alpha$. -/
theorem softThresholdOp_neg_iff {α t : ℝ} (hα : 0 ≤ α) : softThresholdOp α t < 0 ↔ t < -(α / 2) :=
  Real.softThreshold_neg_iff (by linarith)

/-- Singular-value rescaling identity for `softThresholdOp`. -/
theorem softThresholdOp_div_sq {α σ s : ℝ} (hα : 0 ≤ α) (hσ : 0 < σ) :
    softThresholdOp (α / σ ^ 2) (s / σ) = (1 / σ ^ 2) * softThresholdOp α (σ * s) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hα_div : 0 ≤ α / σ ^ 2 := div_nonneg hα hσ2.le
  rcases le_or_gt |σ * s| (α / 2) with habs | habs
  · have habs' : |s / σ| ≤ (α / σ ^ 2) / 2 := by
      rw [abs_div, abs_of_pos hσ, div_le_iff₀ hσ,
        show (α / σ ^ 2) / 2 * σ = (α / 2) / σ by field_simp, le_div_iff₀ hσ]
      rw [abs_mul, abs_of_pos hσ] at habs; linarith
    rw [softThresholdOp_of_abs_le habs', softThresholdOp_of_abs_le habs, mul_zero]
  · rcases lt_abs.mp habs with hpos | hneg
    · have hge' : (α / σ ^ 2) / 2 ≤ s / σ := by
        rw [le_div_iff₀ hσ, show (α / σ ^ 2) / 2 * σ = (α / 2) / σ by field_simp, div_le_iff₀ hσ]
        linarith
      rw [softThresholdOp_of_ge hα_div hge', softThresholdOp_of_ge hα hpos.le]; field_simp
    · have hle' : s / σ ≤ -((α / σ ^ 2) / 2) := by
        rw [div_le_iff₀ hσ, show -((α / σ ^ 2) / 2) * σ = -(α / 2) / σ by field_simp,
          le_div_iff₀ hσ]
        linarith
      rw [softThresholdOp_of_le_neg hα_div hle', softThresholdOp_of_le_neg hα (by linarith)]
      field_simp

/-- Non-expansiveness ($1$-Lipschitz property) of `softThresholdOp` for $0 \le \alpha$. -/
theorem abs_softThresholdOp_sub_le {α : ℝ} (hα : 0 ≤ α) (t t' : ℝ) :
    |softThresholdOp α t - softThresholdOp α t'| ≤ |t - t'| :=
  Real.abs_softThreshold_sub_softThreshold_le (by linarith) t t'

/-- `softThresholdOp α` is $1$-Lipschitz for $0 \le \alpha$. -/
theorem lipschitzWith_softThresholdOp {α : ℝ} (hα : 0 ≤ α) : LipschitzWith 1 (softThresholdOp α) :=
  Real.lipschitzWith_softThreshold (by linarith)

/-- Coordinate norm-contraction bound for SVD soft thresholding. -/
theorem div_sq_softThresholdOp_sq_le {α σ s : ℝ} (hα : 0 ≤ α) (hσ : 0 < σ) :
    ((1 / σ ^ 2) * softThresholdOp α (σ * s)) ^ 2 ≤ s ^ 2 / σ ^ 2 := by
  have hle : |softThresholdOp α (σ * s)| ≤ |σ * s| :=
    Real.abs_softThreshold_le_abs (by linarith) (σ * s)
  have hsq : (softThresholdOp α (σ * s)) ^ 2 ≤ (σ * s) ^ 2 := sq_le_sq.mpr hle
  have hσ4 : 0 < σ ^ 4 := by positivity
  calc
    ((1 / σ ^ 2) * softThresholdOp α (σ * s)) ^ 2
        = (softThresholdOp α (σ * s)) ^ 2 / σ ^ 4 := by ring
    _ ≤ (σ * s) ^ 2 / σ ^ 4 := div_le_div_of_nonneg_right hsq hσ4.le
    _ = s ^ 2 / σ ^ 2 := by field_simp

/-- Exact coordinate bias magnitude identity for noiseless SVD soft thresholding. -/
theorem abs_div_sq_softThresholdOp_sub_eq_min {α σ a : ℝ} (hα : 0 ≤ α) (hσ : 0 < σ) :
    |(1 / σ ^ 2) * softThresholdOp α (σ ^ 2 * a) - a| = min (α / (2 * σ ^ 2)) |a| := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  rcases le_or_gt |σ ^ 2 * a| (α / 2) with habs | habs
  · rw [softThresholdOp_of_abs_le habs, mul_zero, zero_sub, abs_neg]
    have ha : |a| ≤ α / (2 * σ ^ 2) := by
      rw [abs_mul, abs_of_pos hσ2] at habs
      rw [le_div_iff₀ (by positivity)]
      linarith
    exact (min_eq_right ha).symm
  · have ha : α / (2 * σ ^ 2) ≤ |a| := by
      rw [abs_mul, abs_of_pos hσ2] at habs
      rw [div_le_iff₀ (by positivity)]
      linarith
    rw [min_eq_left ha]
    rcases lt_abs.mp habs with hpos | hneg
    · rw [softThresholdOp_of_ge hα hpos.le]
      have hsub : (1 / σ ^ 2) * (σ ^ 2 * a - α / 2) - a = -(α / (2 * σ ^ 2)) := by
        field_simp
        ring
      rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
    · rw [softThresholdOp_of_le_neg hα (by linarith)]
      have hsub : (1 / σ ^ 2) * (σ ^ 2 * a + α / 2) - a = α / (2 * σ ^ 2) := by
        field_simp
        ring
      rw [hsub, abs_of_nonneg (by positivity)]

/-- Squared coordinate bias identity for noiseless SVD soft thresholding. -/
theorem sq_div_sq_softThresholdOp_sub_eq_min {α σ a : ℝ} (hα : 0 ≤ α) (hσ : 0 < σ) :
    ((1 / σ ^ 2) * softThresholdOp α (σ ^ 2 * a) - a) ^ 2 = min (α ^ 2 / (4 * σ ^ 4)) (a ^ 2) := by
  have habs := abs_div_sq_softThresholdOp_sub_eq_min (a := a) hα hσ
  have hsq : ((1 / σ ^ 2) * softThresholdOp α (σ ^ 2 * a) - a) ^ 2 =
      (min (α / (2 * σ ^ 2)) |a|) ^ 2 := by
    rw [← sq_abs ((1 / σ ^ 2) * softThresholdOp α (σ ^ 2 * a) - a), habs]
  rw [hsq]
  rcases le_total (α / (2 * σ ^ 2)) |a| with hle | hle
  · rw [min_eq_left hle]
    have hle2 : (α / (2 * σ ^ 2)) ^ 2 ≤ a ^ 2 := by
      rw [← sq_abs a]
      exact pow_le_pow_left₀ (by positivity) hle 2
    have hrew : (α / (2 * σ ^ 2)) ^ 2 = α ^ 2 / (4 * σ ^ 4) := by ring
    rw [hrew] at hle2 ⊢
    exact (min_eq_left hle2).symm
  · rw [min_eq_right hle, sq_abs]
    have hle2 : a ^ 2 ≤ α ^ 2 / (4 * σ ^ 4) := by
      calc
        a ^ 2 = |a| ^ 2 := (sq_abs a).symm
        _ ≤ (α / (2 * σ ^ 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg a) hle 2
        _ = α ^ 2 / (4 * σ ^ 4) := by ring
    exact (min_eq_right hle2).symm

/-- Quadratic growth of the one-dimensional $\ell^1$-regularized objective around the scaled
soft-thresholding minimizer. -/
theorem l1Coord_quad_growth {α σ y : ℝ} (hα : 0 ≤ α) (hσ : 0 < σ) (h : ℝ) :
    σ ^ 2 * h ^ 2 ≤
      (σ * ((1 / σ ^ 2) * softThresholdOp α (σ * y) + h) - y) ^ 2 +
        α * |(1 / σ ^ 2) * softThresholdOp α (σ * y) + h| -
      ((σ * ((1 / σ ^ 2) * softThresholdOp α (σ * y)) - y) ^ 2 +
        α * |(1 / σ ^ 2) * softThresholdOp α (σ * y)|) := by
  set s := Real.softThreshold (α / 2) (σ * y)
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hgap := Real.proximal_gap_softThreshold (lam := α / 2) (by linarith) (σ * y) (s + σ ^ 2 * h)
  have hmul := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 2 / σ ^ 2 by positivity)
  have h_lhs :
      (2 / σ ^ 2) * ((1 / 2) * (σ * y - s) ^ 2 + (α / 2) * |s| +
          (1 / 2) * (s + σ ^ 2 * h - s) ^ 2) =
        (σ * ((1 / σ ^ 2) * s) - y) ^ 2 + α * |(1 / σ ^ 2) * s| + σ ^ 2 * h ^ 2 := by
    have habs_s : (2 / σ ^ 2) * ((α / 2) * |s|) = α * |(1 / σ ^ 2) * s| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / σ ^ 2)]
      field_simp
    have hq1 : (2 / σ ^ 2) * ((1 / 2) * (σ * y - s) ^ 2) = (σ * ((1 / σ ^ 2) * s) - y) ^ 2 := by
      field_simp
      ring
    have hq2 : (2 / σ ^ 2) * ((1 / 2) * (s + σ ^ 2 * h - s) ^ 2) = σ ^ 2 * h ^ 2 := by
      field_simp
      ring
    linarith
  have h_rhs :
      (2 / σ ^ 2) * ((1 / 2) * (σ * y - (s + σ ^ 2 * h)) ^ 2 + (α / 2) * |s + σ ^ 2 * h|) =
        (σ * ((1 / σ ^ 2) * s + h) - y) ^ 2 + α * |(1 / σ ^ 2) * s + h| := by
    have habs_sh : (2 / σ ^ 2) * ((α / 2) * |s + σ ^ 2 * h|) = α * |(1 / σ ^ 2) * s + h| := by
      have heq : (1 / σ ^ 2) * s + h = (1 / σ ^ 2) * (s + σ ^ 2 * h) := by field_simp
      rw [heq, abs_mul, abs_of_pos (by positivity : 0 < 1 / σ ^ 2)]
      field_simp
    have hq3 : (2 / σ ^ 2) * ((1 / 2) * (σ * y - (s + σ ^ 2 * h)) ^ 2) =
        (σ * ((1 / σ ^ 2) * s + h) - y) ^ 2 := by
      field_simp
      ring
    linarith
  rw [softThresholdOp_def]
  change σ ^ 2 * h ^ 2 ≤
    (σ * ((1 / σ ^ 2) * s + h) - y) ^ 2 + α * |(1 / σ ^ 2) * s + h| -
      ((σ * ((1 / σ ^ 2) * s) - y) ^ 2 + α * |(1 / σ ^ 2) * s|)
  linarith

/-- Unique global minimizer characterization for the one-dimensional $\ell^1$-regularized
coordinate objective. -/
theorem l1Coord_isMin_iff {α σ y u' : ℝ} (hα : 0 ≤ α) (hσ : 0 < σ) :
    (∀ x : ℝ, (σ * u' - y) ^ 2 + α * |u'| ≤ (σ * x - y) ^ 2 + α * |x|) ↔
      u' = (1 / σ ^ 2) * softThresholdOp α (σ * y) := by
  set u := (1 / σ ^ 2) * softThresholdOp α (σ * y)
  constructor
  · intro hmin
    have hle := hmin u
    have hgrowth := l1Coord_quad_growth (y := y) hα hσ (u' - u)
    have hadd : u + (u' - u) = u' := add_sub_cancel u u'
    rw [hadd] at hgrowth
    have hsq : σ ^ 2 * (u' - u) ^ 2 ≤ 0 := by linarith
    have hzero : σ ^ 2 * (u' - u) ^ 2 = 0 := le_antisymm hsq (by positivity)
    rcases mul_eq_zero.mp hzero with hσ0 | hdu
    · exfalso; exact (ne_of_gt (sq_pos_of_pos hσ)) hσ0
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdu)
  · rintro rfl x
    have hgrowth := l1Coord_quad_growth (y := y) hα hσ (x - u)
    have hadd : u + (x - u) = x := add_sub_cancel u x
    rw [hadd] at hgrowth
    have hnn : 0 ≤ σ ^ 2 * (x - u) ^ 2 := by positivity
    linarith

end Papers.arxiv_2506_11379
