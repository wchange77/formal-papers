module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Berlin, "Full-range Binary
   Classifier Calibration for Stable Model Updates in Production", arXiv:2607.05481,
   https://arxiv.org/abs/2607.05481. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Clipped Piecewise-Linear Splines and Tie-Block Isotonic Regression

This module develops the mathematical theory of clipped piecewise-linear splines and tie-block
averaged isotonic regression underlying Spline 1 (`IsotonicRegression(increasing=False)`),
Spline 2 (`IsotonicRegression(increasing=True)`), and the log-scale anchor map in Sections 3–4
(`sec:method`, `sec:artifact`) of Konstantin Berlin,
*Full-range Binary Classifier Calibration for Stable Model Updates in Production*
(`arXiv:2607.05481`).

## Main definitions

* `Papers.arxiv_2607_05481.SplineKnots`: a nonempty finite table of strictly increasing knot
  positions `x : Fin (m + 1) → ℝ` with associated values `y : Fin (m + 1) → ℝ`.
* `Papers.arxiv_2607_05481.SplineKnots.eval`: continuous piecewise-linear interpolation on
  `[x 0, x (Fin.last m)]` with constant boundary clipping outside `[x 0, x (Fin.last m)]`.
* `Papers.arxiv_2607_05481.squaredError`: sum of squared residuals
  `\sum_i (f(u_i) - c_i)^2` on finite training pairs `(u_i, c_i)`.
* `Papers.arxiv_2607_05481.tieBlockSpline`: exact tie-block averaged knot table over the sorted
  distinct `u`-values of a nonempty finite training sample `(u, c)`.

## Main results

* `Papers.arxiv_2607_05481.SplineKnots.eval_knot`,
  `Papers.arxiv_2607_05481.SplineKnots.continuous_eval`,
  `Papers.arxiv_2607_05481.SplineKnots.monotone_eval_of_monotone`,
  `Papers.arxiv_2607_05481.SplineKnots.antitone_eval_of_antitone`,
  `Papers.arxiv_2607_05481.SplineKnots.strictMonoOn_eval_of_strictMono`,
  `Papers.arxiv_2607_05481.SplineKnots.strictAntiOn_eval_of_strictAnti`,
  `Papers.arxiv_2607_05481.SplineKnots.eval_mem_Icc_of_monotone`: interpolation, continuity,
  monotonicity, antitonicity, and range preservation of clipped piecewise-linear splines.
* `Papers.arxiv_2607_05481.tieBlockSpline_monotone_of_ordered`: tie-block averaging preserves
  monotonicity whenever `u_i < u_j → c_i ≤ c_j` (in particular for compositions of two antitone
  maps, explaining `main.tex`, Section 3, line 293).
* `Papers.arxiv_2607_05481.tieBlockSpline_minimizes_sse`: tie-block averaging achieves the
  exact global least-squares minimum among all functions `f : ℝ → ℝ` (and hence solves isotonic
  regression exactly whenever `u_i < u_j → c_i ≤ c_j`).
* `Papers.arxiv_2607_05481.tieBlockSpline_knotCount_le`: retained breakpoints are bounded by
  the number of distinct training abscissas.
-/

public section

namespace Papers.arxiv_2607_05481

open Set

/-- A finite table of `m + 1` strictly increasing knot positions `x` and knot values `y`. -/
@[ext]
structure SplineKnots where
  /-- One less than the number of knots (`m + 1 ≥ 1`). -/
  m : ℕ
  /-- Strictly increasing knot abscissas `x 0 < x 1 < ... < x m`. -/
  x : Fin (m + 1) → ℝ
  /-- Knot ordinates `y 0, ..., y m`. -/
  y : Fin (m + 1) → ℝ
  /-- Strict monotonicity of the knot abscissas. -/
  hx : StrictMono x

/-- Single-segment clipped linear interpolation between `(a, ya)` and `(b, yb)`:
constant `ya` for `t ≤ a`, linear on `[a, b]`, and constant `yb` for `b ≤ t`. -/
noncomputable def linearSegClipped (a b ya yb t : ℝ) : ℝ :=
  ya + (yb - ya) * ((max a (min t b) - a) / (b - a))

private theorem fin_zero_lt_one {m : ℕ} : (0 : Fin (m + 2)) < 1 := by
  change (0 : ℕ) < 1 % (m + 2)
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem linearSegClipped_of_le_left {a b ya yb t : ℝ} (hab : a < b) (ht : t ≤ a) :
    linearSegClipped a b ya yb t = ya := by
  unfold linearSegClipped
  have hmin : min t b = t := min_eq_left (ht.trans hab.le)
  rw [hmin, max_eq_left ht]
  simp

private theorem linearSegClipped_of_right_le {a b ya yb t : ℝ} (hab : a < b) (ht : b ≤ t) :
    linearSegClipped a b ya yb t = yb := by
  unfold linearSegClipped
  have hmin : min t b = b := min_eq_right ht
  rw [hmin, max_eq_right hab.le, div_self (sub_ne_zero.mpr hab.ne')]
  ring

private theorem linearSegClipped_of_mem_Icc {a b ya yb t : ℝ} (hta : a ≤ t) (htb : t ≤ b) :
    linearSegClipped a b ya yb t = ya + (yb - ya) * ((t - a) / (b - a)) := by
  unfold linearSegClipped
  rw [min_eq_left htb, max_eq_right hta]

private theorem continuous_linearSegClipped (a b ya yb : ℝ) :
    Continuous (linearSegClipped a b ya yb) := by
  unfold linearSegClipped
  fun_prop

private theorem monotone_linearSegClipped {a b ya yb : ℝ} (hab : a < b) (hy : ya ≤ yb) :
    Monotone (linearSegClipped a b ya yb) := by
  intro t₁ t₂ ht
  unfold linearSegClipped
  have hden : 0 < b - a := sub_pos.mpr hab
  have hdy : 0 ≤ yb - ya := sub_nonneg.mpr hy
  have hclamp : max a (min t₁ b) ≤ max a (min t₂ b) :=
    max_le_max_left a (min_le_min_right b ht)
  have hdiv : (max a (min t₁ b) - a) / (b - a) ≤ (max a (min t₂ b) - a) / (b - a) :=
    div_le_div_of_nonneg_right (sub_le_sub_right hclamp a) hden.le
  linarith [mul_le_mul_of_nonneg_left hdiv hdy]

private theorem strictMonoOn_linearSegClipped {a b ya yb : ℝ} (hab : a < b) (hy : ya < yb) :
    StrictMonoOn (linearSegClipped a b ya yb) (Icc a b) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [linearSegClipped_of_mem_Icc ht₁.1 ht₁.2, linearSegClipped_of_mem_Icc ht₂.1 ht₂.2]
  have hden : 0 < b - a := sub_pos.mpr hab
  have hdy : 0 < yb - ya := sub_pos.mpr hy
  have hdiv : (t₁ - a) / (b - a) < (t₂ - a) / (b - a) :=
    div_lt_div_of_pos_right (sub_lt_sub_right hlt a) hden
  linarith [mul_lt_mul_of_pos_left hdiv hdy]

private theorem linearSegClipped_neg (a b ya yb t : ℝ) :
    linearSegClipped a b (-ya) (-yb) t = -linearSegClipped a b ya yb t := by
  unfold linearSegClipped
  ring

private noncomputable def pwLinearAux :
    ∀ {m : ℕ}, (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) → ℝ → ℝ
  | 0, _, y, _ => y 0
  | _ + 1, x, y, t =>
      if t ≤ x 1 then linearSegClipped (x 0) (x 1) (y 0) (y 1) t
      else pwLinearAux (x ∘ Fin.succ) (y ∘ Fin.succ) t

/-- Clipped piecewise-linear interpolation through the knots of `K`. -/
noncomputable def SplineKnots.eval (K : SplineKnots) (t : ℝ) : ℝ :=
  pwLinearAux K.x K.y t

private theorem pwLinearAux_of_le_first :
    ∀ {m : ℕ} {x y : Fin (m + 1) → ℝ} (_hx : StrictMono x) {t : ℝ} (_ht : t ≤ x 0),
      pwLinearAux x y t = y 0
  | 0, _, _, _, _, _ => rfl
  | _ + 1, x, y, hx, t, ht => by
      have h01 : x 0 < x 1 := hx fin_zero_lt_one
      have ht1 : t ≤ x 1 := ht.trans h01.le
      simp only [pwLinearAux, ht1, ↓reduceIte]
      exact linearSegClipped_of_le_left h01 ht

private theorem pwLinearAux_of_last_le :
    ∀ {m : ℕ} {x y : Fin (m + 1) → ℝ} (_hx : StrictMono x) {t : ℝ} (_ht : x (Fin.last m) ≤ t),
      pwLinearAux x y t = y (Fin.last m)
  | 0, _, _, _, _, _ => rfl
  | m + 1, x, y, hx, t, ht => by
      have h01 : x 0 < x 1 := hx fin_zero_lt_one
      have h1last : x 1 ≤ x (Fin.last (m + 1)) := hx.monotone (by
        change 1 % (m + 2) ≤ m + 1
        rw [Nat.mod_eq_of_lt (by omega)]
        omega)
      by_cases ht1 : t ≤ x 1
      · have hteq : t = x 1 := le_antisymm ht1 (h1last.trans ht)
        have hlast_eq : x (Fin.last (m + 1)) = x 1 := le_antisymm (ht.trans ht1) h1last
        have him : Fin.last (m + 1) = (1 : Fin (m + 2)) := hx.injective hlast_eq
        simp only [pwLinearAux, ht1, ↓reduceIte]
        rw [hteq, linearSegClipped_of_right_le h01 le_rfl, him]
      · simp only [pwLinearAux, ht1, ↓reduceIte]
        have hx' : StrictMono (x ∘ Fin.succ) := hx.comp Fin.strictMono_succ
        have hlast' : (x ∘ Fin.succ) (Fin.last m) ≤ t := by simpa [Fin.succ_last] using ht
        exact (pwLinearAux_of_last_le hx' hlast').trans (congrArg y (Fin.succ_last m))

private theorem pwLinearAux_knot :
    ∀ {m : ℕ} {x y : Fin (m + 1) → ℝ} (_hx : StrictMono x) (i : Fin (m + 1)),
      pwLinearAux x y (x i) = y i
  | 0, _, _, _, i => by
      fin_cases i
      rfl
  | m + 1, x, y, hx, i => by
      have h01 : x 0 < x 1 := hx fin_zero_lt_one
      refine Fin.cases ?_ ?_ i
      · simp only [pwLinearAux, h01.le, ↓reduceIte]
        exact linearSegClipped_of_le_left h01 le_rfl
      · intro j
        by_cases hj : j = 0
        · subst hj
          have h1 : (Fin.succ (0 : Fin (m + 1))) = (1 : Fin (m + 2)) := rfl
          rw [h1]
          simp only [pwLinearAux, le_rfl, ↓reduceIte]
          exact linearSegClipped_of_right_le h01 le_rfl
        · have hgt : (1 : Fin (m + 2)) < j.succ := by
            change 1 % (m + 2) < (j : ℕ) + 1
            rw [Nat.mod_eq_of_lt (by omega)]
            have : 0 < (j : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj)
            omega
          have hlt : x 1 < x j.succ := hx hgt
          have hnot : ¬ (x j.succ ≤ x 1) := not_le.mpr hlt
          simp only [pwLinearAux, hnot, ↓reduceIte]
          have hx' : StrictMono (x ∘ Fin.succ) := hx.comp Fin.strictMono_succ
          exact pwLinearAux_knot hx' j

private theorem pwLinearAux_on_segment :
    ∀ {m : ℕ} {x y : Fin (m + 1) → ℝ} (_hx : StrictMono x) (i : Fin m) {t : ℝ}
      (_ht1 : x i.castSucc ≤ t) (_ht2 : t ≤ x i.succ),
      pwLinearAux x y t =
        y i.castSucc + (y i.succ - y i.castSucc) *
          ((t - x i.castSucc) / (x i.succ - x i.castSucc))
  | 0, _, _, _, i, _, _, _ => Fin.elim0 i
  | m + 1, x, y, hx, i, t, ht1, ht2 => by
      revert ht1 ht2
      refine Fin.cases ?_ ?_ i
      · intro ht1 ht2
        have h0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
        have h1 : (0 : Fin (m + 1)).succ = (1 : Fin (m + 2)) := rfl
        rw [h0] at ht1 ⊢
        rw [h1] at ht2 ⊢
        simp only [pwLinearAux, ht2, ↓reduceIte]
        exact linearSegClipped_of_mem_Icc ht1 ht2
      · intro j ht1 ht2
        have h01 : x 0 < x 1 := hx fin_zero_lt_one
        by_cases ht_le1 : t ≤ x 1
        · have hj1 : (1 : Fin (m + 2)) ≤ j.succ.castSucc := by
            change 1 % (m + 2) ≤ (j : ℕ) + 1
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          have hx1 : x 1 ≤ x j.succ.castSucc := hx.monotone hj1
          have hteq : t = x 1 := le_antisymm ht_le1 (hx1.trans ht1)
          have hx_eq : x j.succ.castSucc = x 1 := le_antisymm (ht1.trans ht_le1) hx1
          have hidx : j.succ.castSucc = (1 : Fin (m + 2)) := hx.injective hx_eq
          simp only [pwLinearAux, ht_le1, ↓reduceIte]
          rw [hteq, hidx, linearSegClipped_of_right_le h01 le_rfl]
          simp
        · simp only [pwLinearAux, ht_le1, ↓reduceIte]
          have hx' : StrictMono (x ∘ Fin.succ) := hx.comp Fin.strictMono_succ
          have hcast : j.succ.castSucc = j.castSucc.succ := rfl
          rw [hcast] at ht1 ⊢
          exact pwLinearAux_on_segment hx' j ht1 ht2

private theorem pwLinearAux_continuous :
    ∀ {m : ℕ} {x y : Fin (m + 1) → ℝ} (_hx : StrictMono x), Continuous (pwLinearAux x y)
  | 0, _, _, _ => continuous_const
  | _ + 1, x, y, hx => by
      have h01 : x 0 < x 1 := hx fin_zero_lt_one
      have hx' : StrictMono (x ∘ Fin.succ) := hx.comp Fin.strictMono_succ
      have hleft : Continuous (linearSegClipped (x 0) (x 1) (y 0) (y 1)) :=
        continuous_linearSegClipped _ _ _ _
      have hright : Continuous (pwLinearAux (x ∘ Fin.succ) (y ∘ Fin.succ)) :=
        pwLinearAux_continuous hx'
      refine Continuous.if_le hleft hright continuous_id continuous_const fun t ht ↦ ?_
      rw [ht, linearSegClipped_of_right_le h01 le_rfl]
      exact (pwLinearAux_of_le_first (y := y ∘ Fin.succ) hx' le_rfl).symm

private theorem pwLinearAux_monotone :
    ∀ {m : ℕ} {x y : Fin (m + 1) → ℝ} (_hx : StrictMono x) (_hy : Monotone y),
      Monotone (pwLinearAux x y)
  | 0, _, _, _, _ => monotone_const
  | _ + 1, x, y, hx, hy => by
      have h01 : x 0 < x 1 := hx fin_zero_lt_one
      have hy01 : y 0 ≤ y 1 := hy fin_zero_lt_one.le
      have hx' : StrictMono (x ∘ Fin.succ) := hx.comp Fin.strictMono_succ
      have hy' : Monotone (y ∘ Fin.succ) := hy.comp Fin.strictMono_succ.monotone
      have hleft := monotone_linearSegClipped h01 hy01
      have hright := pwLinearAux_monotone hx' hy'
      intro t₁ t₂ hle
      dsimp only [pwLinearAux]
      split_ifs with h1 h2 h2
      · exact hleft hle
      · have hle1 : linearSegClipped (x 0) (x 1) (y 0) (y 1) t₁ ≤ y 1 := by
          calc
            linearSegClipped (x 0) (x 1) (y 0) (y 1) t₁
                ≤ linearSegClipped (x 0) (x 1) (y 0) (y 1) (x 1) := hleft h1
            _ = y 1 := linearSegClipped_of_right_le h01 le_rfl
        have hle2 : y 1 ≤ pwLinearAux (x ∘ Fin.succ) (y ∘ Fin.succ) t₂ := by
          calc
            y 1 = pwLinearAux (x ∘ Fin.succ) (y ∘ Fin.succ) (x 1) :=
                  (pwLinearAux_of_le_first (y := y ∘ Fin.succ) hx' le_rfl).symm
            _ ≤ pwLinearAux (x ∘ Fin.succ) (y ∘ Fin.succ) t₂ := hright (le_of_not_ge h2)
        exact hle1.trans hle2
      · exact absurd (hle.trans h2) h1
      · exact hright hle

private theorem pwLinearAux_strictMonoOn :
    ∀ {m : ℕ} {x y : Fin (m + 1) → ℝ} (_hx : StrictMono x) (_hy : StrictMono y),
      StrictMonoOn (pwLinearAux x y) (Icc (x 0) (x (Fin.last m)))
  | 0, _, _, _, _ => by
      intro t₁ ht₁ t₂ ht₂ hlt
      have hle : t₂ ≤ t₁ := ht₂.2.trans ht₁.1
      exact absurd hlt (not_lt.mpr hle)
  | m + 1, x, y, hx, hy => by
      have h01 : x 0 < x 1 := hx fin_zero_lt_one
      have hy01 : y 0 < y 1 := hy fin_zero_lt_one
      have hx' : StrictMono (x ∘ Fin.succ) := hx.comp Fin.strictMono_succ
      have hy' : StrictMono (y ∘ Fin.succ) := hy.comp Fin.strictMono_succ
      have hleft := strictMonoOn_linearSegClipped h01 hy01
      have hright := pwLinearAux_strictMonoOn hx' hy'
      intro t₁ ht₁ t₂ ht₂ hlt
      dsimp only [pwLinearAux]
      split_ifs with h1 h2 h2
      · exact hleft ⟨ht₁.1, h1⟩ ⟨ht₂.1, h2⟩ hlt
      · have hle1 : linearSegClipped (x 0) (x 1) (y 0) (y 1) t₁ ≤ y 1 := by
          calc
            linearSegClipped (x 0) (x 1) (y 0) (y 1) t₁
                ≤ linearSegClipped (x 0) (x 1) (y 0) (y 1) (x 1) :=
                  monotone_linearSegClipped h01 hy01.le h1
            _ = y 1 := linearSegClipped_of_right_le h01 le_rfl
        have hlt2 : y 1 < pwLinearAux (x ∘ Fin.succ) (y ∘ Fin.succ) t₂ := by
          have hmem1 : x 1 ∈ Icc ((x ∘ Fin.succ) 0) ((x ∘ Fin.succ) (Fin.last m)) := by
            refine ⟨le_rfl, ?_⟩
            have h1last : (1 : Fin (m + 2)) ≤ Fin.last (m + 1) := by
              change 1 % (m + 2) ≤ m + 1
              rw [Nat.mod_eq_of_lt (by omega)]
              omega
            simpa [Fin.succ_last] using hx.monotone h1last
          have hmem2 : t₂ ∈ Icc ((x ∘ Fin.succ) 0) ((x ∘ Fin.succ) (Fin.last m)) :=
            ⟨le_of_not_ge h2, by simpa [Fin.succ_last] using ht₂.2⟩
          calc
            y 1 = pwLinearAux (x ∘ Fin.succ) (y ∘ Fin.succ) (x 1) :=
                  (pwLinearAux_of_le_first (y := y ∘ Fin.succ) hx' le_rfl).symm
            _ < pwLinearAux (x ∘ Fin.succ) (y ∘ Fin.succ) t₂ :=
                  hright hmem1 hmem2 (lt_of_not_ge h2)
        exact lt_of_le_of_lt hle1 hlt2
      · exact absurd (hlt.le.trans h2) h1
      · have hmem1 : t₁ ∈ Icc ((x ∘ Fin.succ) 0) ((x ∘ Fin.succ) (Fin.last m)) :=
          ⟨le_of_not_ge h1, by simpa [Fin.succ_last] using ht₁.2⟩
        have hmem2 : t₂ ∈ Icc ((x ∘ Fin.succ) 0) ((x ∘ Fin.succ) (Fin.last m)) :=
          ⟨le_of_not_ge h2, by simpa [Fin.succ_last] using ht₂.2⟩
        exact hright hmem1 hmem2 hlt

private theorem pwLinearAux_neg :
    ∀ {m : ℕ} (x y : Fin (m + 1) → ℝ) (t : ℝ),
      pwLinearAux x (-y) t = -pwLinearAux x y t
  | 0, _, _, _ => rfl
  | _ + 1, x, y, t => by
      dsimp only [pwLinearAux]
      split_ifs
      · exact linearSegClipped_neg (x 0) (x 1) (y 0) (y 1) t
      · exact pwLinearAux_neg (x ∘ Fin.succ) (y ∘ Fin.succ) t

/-- Clipped piecewise-linear interpolation agrees exactly with the knot values at every knot. -/
theorem SplineKnots.eval_knot (K : SplineKnots) (i : Fin (K.m + 1)) :
    K.eval (K.x i) = K.y i :=
  pwLinearAux_knot K.hx i

/-- For inputs at or below the first knot, `SplineKnots.eval` clips to `K.y 0`. -/
theorem SplineKnots.eval_of_le_first (K : SplineKnots) {t : ℝ} (ht : t ≤ K.x 0) :
    K.eval t = K.y 0 :=
  pwLinearAux_of_le_first K.hx ht

/-- For inputs at or above the last knot, `SplineKnots.eval` clips to `K.y (Fin.last K.m)`. -/
theorem SplineKnots.eval_of_last_le (K : SplineKnots) {t : ℝ} (ht : K.x (Fin.last K.m) ≤ t) :
    K.eval t = K.y (Fin.last K.m) :=
  pwLinearAux_of_last_le K.hx ht

/-- On each segment `[K.x i.castSucc, K.x i.succ]`, `SplineKnots.eval` is the exact linear
interpolant between `(K.x i.castSucc, K.y i.castSucc)` and `(K.x i.succ, K.y i.succ)`. -/
theorem SplineKnots.eval_on_segment (K : SplineKnots) (i : Fin K.m) {t : ℝ}
    (ht1 : K.x i.castSucc ≤ t) (ht2 : t ≤ K.x i.succ) :
    K.eval t =
      K.y i.castSucc + (K.y i.succ - K.y i.castSucc) *
        ((t - K.x i.castSucc) / (K.x i.succ - K.x i.castSucc)) :=
  pwLinearAux_on_segment K.hx i ht1 ht2

/-- Every clipped piecewise-linear spline is continuous on all of `ℝ`. -/
theorem SplineKnots.continuous_eval (K : SplineKnots) : Continuous K.eval :=
  pwLinearAux_continuous K.hx

/-- A spline with monotone knot values is monotone on all of `ℝ`. -/
theorem SplineKnots.monotone_eval_of_monotone (K : SplineKnots) (hy : Monotone K.y) :
    Monotone K.eval :=
  pwLinearAux_monotone K.hx hy

/-- A spline with antitone knot values is antitone on all of `ℝ`. -/
theorem SplineKnots.antitone_eval_of_antitone (K : SplineKnots) (hy : Antitone K.y) :
    Antitone K.eval := by
  have hneg : Monotone (-K.y) := fun i j hij ↦ neg_le_neg (hy hij)
  have hm := pwLinearAux_monotone K.hx hneg
  intro t₁ t₂ hle
  have hstep := hm hle
  rw [pwLinearAux_neg, pwLinearAux_neg] at hstep
  exact neg_le_neg_iff.mp hstep

/-- A spline with strictly increasing knot values is strictly increasing on `[K.x 0, K.x last]`. -/
theorem SplineKnots.strictMonoOn_eval_of_strictMono (K : SplineKnots) (hy : StrictMono K.y) :
    StrictMonoOn K.eval (Icc (K.x 0) (K.x (Fin.last K.m))) :=
  pwLinearAux_strictMonoOn K.hx hy

/-- A spline with strictly decreasing knot values is strictly decreasing on `[K.x 0, K.x last]`. -/
theorem SplineKnots.strictAntiOn_eval_of_strictAnti (K : SplineKnots) (hy : StrictAnti K.y) :
    StrictAntiOn K.eval (Icc (K.x 0) (K.x (Fin.last K.m))) := by
  have hneg : StrictMono (-K.y) := fun i j hij ↦ neg_lt_neg (hy hij)
  have hm := pwLinearAux_strictMonoOn K.hx hneg
  intro t₁ ht₁ t₂ ht₂ hlt
  have hstep := hm ht₁ ht₂ hlt
  rw [pwLinearAux_neg, pwLinearAux_neg] at hstep
  exact neg_lt_neg_iff.mp hstep

/-- A monotone spline whose knot values lie in `[a, b]` maps all of `ℝ` into `[a, b]`. -/
theorem SplineKnots.eval_mem_Icc_of_monotone (K : SplineKnots) (hy : Monotone K.y)
    {a b : ℝ} (hbounds : ∀ i, K.y i ∈ Icc a b) (t : ℝ) :
    K.eval t ∈ Icc a b := by
  have hm := K.monotone_eval_of_monotone hy
  have hlo : K.y 0 ≤ K.eval t := by
    by_cases ht : t ≤ K.x 0
    · rw [K.eval_of_le_first ht]
    · rw [← K.eval_knot 0]
      exact hm (le_of_not_ge ht)
  have hhi : K.eval t ≤ K.y (Fin.last K.m) := by
    by_cases ht : K.x (Fin.last K.m) ≤ t
    · rw [K.eval_of_last_le ht]
    · rw [← K.eval_knot (Fin.last K.m)]
      exact hm (le_of_not_ge ht)
  exact ⟨(hbounds 0).1.trans hlo, hhi.trans (hbounds (Fin.last K.m)).2⟩

/-- An antitone spline whose knot values lie in `[a, b]` maps all of `ℝ` into `[a, b]`. -/
theorem SplineKnots.eval_mem_Icc_of_antitone (K : SplineKnots) (hy : Antitone K.y)
    {a b : ℝ} (hbounds : ∀ i, K.y i ∈ Icc a b) (t : ℝ) :
    K.eval t ∈ Icc a b := by
  have ha := K.antitone_eval_of_antitone hy
  have hhi : K.eval t ≤ K.y 0 := by
    by_cases ht : t ≤ K.x 0
    · rw [K.eval_of_le_first ht]
    · rw [← K.eval_knot 0]
      exact ha (le_of_not_ge ht)
  have hlo : K.y (Fin.last K.m) ≤ K.eval t := by
    by_cases ht : K.x (Fin.last K.m) ≤ t
    · rw [K.eval_of_last_le ht]
    · rw [← K.eval_knot (Fin.last K.m)]
      exact ha (le_of_not_ge ht)
  exact ⟨(hbounds (Fin.last K.m)).1.trans hlo, hhi.trans (hbounds 0).2⟩

/-- Sum of squared residuals `\sum_i (f(u_i) - c_i)^2` of a regressor `f : ℝ → ℝ` on training pairs
`(u_i, c_i)`. -/
noncomputable def squaredError {N : ℕ} (u c : Fin N → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ i : Fin N, (f (u i) - c i) ^ 2

/-- Any exact knot interpolator achieves zero squared error and therefore globally minimizes
`squaredError` over all functions (including all antitone/isotonic functions). -/
theorem SplineKnots.minimizes_squaredError (K : SplineKnots) (f : ℝ → ℝ) :
    squaredError K.x K.y K.eval = 0 ∧ squaredError K.x K.y K.eval ≤ squaredError K.x K.y f := by
  have hzero : squaredError K.x K.y K.eval = 0 := by
    unfold squaredError
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [K.eval_knot i, sub_self, sq_eq_zero_iff]
  refine ⟨hzero, ?_⟩
  rw [hzero]
  unfold squaredError
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- Exact tie-block averaged spline built from a nonempty finite training sample `(u, c)`:
the distinct values of `u` are sorted strictly increasing, and each tied block `{i | u i = x_r}`
is assigned the arithmetic mean of its `c`-values (`main.tex`, Section 3, lines 291–293). -/
noncomputable def tieBlockSpline {M : ℕ} (u c : Fin (M + 1) → ℝ) : SplineKnots := by
  classical
  let S : Finset ℝ := Finset.univ.image u
  have hS_pos : 0 < S.card :=
    Finset.card_pos.mpr ⟨u 0, Finset.mem_image_of_mem u (Finset.mem_univ 0)⟩
  let d : ℕ := S.card - 1
  have hcard : S.card = d + 1 := (Nat.sub_add_cancel hS_pos).symm
  let emb : Fin (d + 1) ↪o ℝ := S.orderEmbOfFin hcard
  refine
    { m := d
      x := fun r ↦ emb r
      y := fun r ↦
        let B := Finset.univ.filter (fun i : Fin (M + 1) ↦ u i = emb r)
        (∑ i ∈ B, c i) / (B.card : ℝ)
      hx := emb.strictMono }

/-- Number of knots retained by `tieBlockSpline` equals the number of distinct abscissas in `u`,
which is at most `M + 1`. -/
theorem tieBlockSpline_knotCount_le {M : ℕ} (u c : Fin (M + 1) → ℝ) :
    (tieBlockSpline u c).m + 1 ≤ M + 1 := by
  classical
  dsimp only [tieBlockSpline]
  have hS_pos : 0 < (Finset.univ.image u).card :=
    Finset.card_pos.mpr ⟨u 0, Finset.mem_image_of_mem u (Finset.mem_univ 0)⟩
  rw [Nat.sub_add_cancel hS_pos]
  calc
    (Finset.univ.image u).card ≤ (Finset.univ : Finset (Fin (M + 1))).card := Finset.card_image_le
    _ = M + 1 := Fintype.card_fin (M + 1)

private theorem tieBlock_nonempty {M : ℕ} [DecidableEq ℝ] (u : Fin (M + 1) → ℝ)
    (r : Fin (((Finset.univ.image u).card - 1) + 1))
    (hcard : (Finset.univ.image u).card = ((Finset.univ.image u).card - 1) + 1) :
    (Finset.univ.filter (fun i : Fin (M + 1) ↦
      u i = (Finset.univ.image u).orderEmbOfFin hcard r)).Nonempty := by
  have hmem : (Finset.univ.image u).orderEmbOfFin hcard r ∈ Finset.univ.image u :=
    Finset.orderEmbOfFin_mem (Finset.univ.image u) hcard r
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- Every tie-averaged knot value lies in `[a, b]` whenever every `c i ∈ [a, b]`. -/
theorem tieBlockSpline_y_mem_Icc {M : ℕ} (u c : Fin (M + 1) → ℝ) {a b : ℝ}
    (hc : ∀ i, c i ∈ Icc a b) (r : Fin ((tieBlockSpline u c).m + 1)) :
    (tieBlockSpline u c).y r ∈ Icc a b := by
  classical
  dsimp only [tieBlockSpline]
  set S : Finset ℝ := Finset.univ.image u
  have hS_pos : 0 < S.card :=
    Finset.card_pos.mpr ⟨u 0, Finset.mem_image_of_mem u (Finset.mem_univ 0)⟩
  have hcard : S.card = (S.card - 1) + 1 := (Nat.sub_add_cancel hS_pos).symm
  set B := Finset.univ.filter (fun i : Fin (M + 1) ↦ u i = S.orderEmbOfFin hcard r)
  have hBne : B.Nonempty := tieBlock_nonempty u r hcard
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hBne.card_pos
  constructor
  · rw [le_div_iff₀ hBpos]
    calc
      a * (B.card : ℝ) = ∑ _i ∈ B, a := by simp [mul_comm]
      _ ≤ ∑ i ∈ B, c i := Finset.sum_le_sum fun i _ ↦ (hc i).1
  · rw [div_le_iff₀ hBpos]
    calc
      ∑ i ∈ B, c i ≤ ∑ _i ∈ B, b := Finset.sum_le_sum fun i _ ↦ (hc i).2
      _ = b * (B.card : ℝ) := by simp [mul_comm]

/-- Tie-block averaging preserves monotonicity (`main.tex`, Section 3, line 293):
whenever strictly smaller abscissas never carry strictly larger targets
(`∀ i j, u i < u j → c i ≤ c j`), the tie-averaged knot values are monotone non-decreasing,
and hence `(tieBlockSpline u c).eval` is monotone on all of `ℝ`. -/
theorem tieBlockSpline_monotone_of_ordered {M : ℕ} {u c : Fin (M + 1) → ℝ}
    (hord : ∀ i j, u i < u j → c i ≤ c j) :
    Monotone (tieBlockSpline u c).y ∧ Monotone (tieBlockSpline u c).eval := by
  classical
  have hy : Monotone (tieBlockSpline u c).y := by
    intro r₁ r₂ hr
    rcases eq_or_lt_of_le hr with rfl | hlt
    · exact le_rfl
    · dsimp only [tieBlockSpline]
      set S : Finset ℝ := Finset.univ.image u
      have hS_pos : 0 < S.card :=
        Finset.card_pos.mpr ⟨u 0, Finset.mem_image_of_mem u (Finset.mem_univ 0)⟩
      have hcard : S.card = (S.card - 1) + 1 := (Nat.sub_add_cancel hS_pos).symm
      set x₁ := S.orderEmbOfFin hcard r₁
      set x₂ := S.orderEmbOfFin hcard r₂
      have hxlt : x₁ < x₂ := (S.orderEmbOfFin hcard).strictMono hlt
      set B₁ := Finset.univ.filter (fun i : Fin (M + 1) ↦ u i = x₁)
      set B₂ := Finset.univ.filter (fun i : Fin (M + 1) ↦ u i = x₂)
      have hB₁_ne : B₁.Nonempty := tieBlock_nonempty u r₁ hcard
      have hB₂_ne : B₂.Nonempty := tieBlock_nonempty u r₂ hcard
      have hB₁_pos : (0 : ℝ) < (B₁.card : ℝ) := Nat.cast_pos.mpr hB₁_ne.card_pos
      have hB₂_pos : (0 : ℝ) < (B₂.card : ℝ) := Nat.cast_pos.mpr hB₂_ne.card_pos
      rw [div_le_div_iff₀ hB₁_pos hB₂_pos]
      have hcross : (∑ i ∈ B₁, c i) * (B₂.card : ℝ) ≤ (∑ j ∈ B₂, c j) * (B₁.card : ℝ) := by
        have h1 : (∑ i ∈ B₁, c i) * (B₂.card : ℝ) = ∑ i ∈ B₁, ∑ _j ∈ B₂, c i := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [mul_comm]
        have h2 : (∑ j ∈ B₂, c j) * (B₁.card : ℝ) = ∑ i ∈ B₁, ∑ j ∈ B₂, c j := by
          rw [Finset.sum_mul, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [mul_comm]
        rw [h1, h2]
        refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
        have hui : u i = x₁ := (Finset.mem_filter.mp hi).2
        have huj : u j = x₂ := (Finset.mem_filter.mp hj).2
        exact hord i j (by rw [hui, huj]; exact hxlt)
      exact hcross
  exact ⟨hy, (tieBlockSpline u c).monotone_eval_of_monotone hy⟩

/-- Helper for compositions of two antitone maps (`u_i = g(p_i)`, `c_i = \phi(p_i)`):
strictly increasing `u` automatically implies non-decreasing `c`. -/
theorem ordered_of_antitone_pair {N : ℕ} {p : Fin N → ℝ} {g φ : ℝ → ℝ}
    (hg : Antitone g) (hφ : Antitone φ) :
    ∀ i j : Fin N, g (p i) < g (p j) → φ (p i) ≤ φ (p j) := by
  intro i j hlt
  have hp : p j < p i := by
    by_contra hle
    have hge : p i ≤ p j := le_of_not_gt hle
    exact not_le_of_gt hlt (hg hge)
  exact hφ hp.le

/-- Exact global least-squares optimality of tie-block averaging:
`tieBlockSpline u c` minimizes `squaredError u c f` over ALL functions `f : ℝ → ℝ`
(and in particular is an exact least-squares isotonic regression solution whenever
`∀ i j, u i < u j → c i ≤ c j`). -/
theorem tieBlockSpline_minimizes_sse {M : ℕ} (u c : Fin (M + 1) → ℝ) (f : ℝ → ℝ) :
    squaredError u c (tieBlockSpline u c).eval ≤ squaredError u c f := by
  classical
  unfold squaredError
  set K := tieBlockSpline u c
  set S : Finset ℝ := Finset.univ.image u
  have hS_pos : 0 < S.card :=
    Finset.card_pos.mpr ⟨u 0, Finset.mem_image_of_mem u (Finset.mem_univ 0)⟩
  have hcard : S.card = (S.card - 1) + 1 := (Nat.sub_add_cancel hS_pos).symm
  let emb : Fin ((S.card - 1) + 1) ↪o ℝ := S.orderEmbOfFin hcard
  have hpart : ∀ g : Fin (M + 1) → ℝ,
      ∑ i : Fin (M + 1), g i =
        ∑ r : Fin ((S.card - 1) + 1),
          ∑ i ∈ Finset.univ.filter (fun i : Fin (M + 1) ↦ u i = emb r), g i := by
    intro g
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin (M + 1)))) (t := S) (g := u)
      (fun i hi ↦ Finset.mem_image_of_mem u hi) g
    rw [← hfib]
    symm
    refine Finset.sum_bij (fun r _ ↦ emb r) (fun r _ ↦ Finset.orderEmbOfFin_mem S hcard r)
      (fun r₁ _ r₂ _ h ↦ emb.injective h) ?_ (fun _ _ ↦ rfl)
    intro x hx
    have hrange : Set.range emb = (S : Set ℝ) := Finset.range_orderEmbOfFin S hcard
    have hx' : x ∈ Set.range emb := by
      rw [hrange]
      exact hx
    obtain ⟨r, hr⟩ := hx'
    exact ⟨r, Finset.mem_univ r, hr⟩
  rw [hpart (fun i ↦ (K.eval (u i) - c i) ^ 2), hpart (fun i ↦ (f (u i) - c i) ^ 2)]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  set B := Finset.univ.filter (fun i : Fin (M + 1) ↦ u i = emb r)
  have hBne : B.Nonempty := tieBlock_nonempty u r hcard
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hBne.card_pos
  have heval_r : K.eval (emb r) = (∑ i ∈ B, c i) / (B.card : ℝ) := by
    have hkx : K.x r = emb r := rfl
    have hky : K.y r = (∑ i ∈ B, c i) / (B.card : ℝ) := rfl
    rw [← hkx, K.eval_knot r, hky]
  set μB : ℝ := (∑ i ∈ B, c i) / (B.card : ℝ)
  set v : ℝ := f (emb r)
  have hlhs : ∑ i ∈ B, (K.eval (u i) - c i) ^ 2 = ∑ i ∈ B, (μB - c i) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2, heval_r]
  have hrhs : ∑ i ∈ B, (f (u i) - c i) ^ 2 = ∑ i ∈ B, (v - c i) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2]
  rw [hlhs, hrhs]
  have hexpand : ∑ i ∈ B, (v - c i) ^ 2 =
      (B.card : ℝ) * (v - μB) ^ 2 + ∑ i ∈ B, (μB - c i) ^ 2 := by
    have hterm : ∀ i ∈ B,
        (v - c i) ^ 2 = (v - μB) ^ 2 + 2 * (v - μB) * (μB - c i) + (μB - c i) ^ 2 := by
      intro i _
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hconst : ∑ _i ∈ B, (v - μB) ^ 2 = (B.card : ℝ) * (v - μB) ^ 2 := by simp
    have hcross : ∑ i ∈ B, 2 * (v - μB) * (μB - c i) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hμ : (B.card : ℝ) * μB = ∑ i ∈ B, c i := by
        dsimp [μB]
        field_simp [hBpos.ne']
      rw [hμ, sub_self, mul_zero]
    rw [hconst, hcross, add_zero]
  rw [hexpand]
  have hnn : 0 ≤ (B.card : ℝ) * (v - μB) ^ 2 := by positivity
  linarith

private theorem tieBlockSpline_eval_at_sample {M : ℕ}
    (u c : Fin (M + 1) → ℝ) (i₀ : Fin (M + 1)) :
    (tieBlockSpline u c).eval (u i₀) =
      by
        classical
        exact (∑ i ∈ Finset.univ.filter (fun i : Fin (M + 1) ↦ u i = u i₀), c i) /
          ((Finset.univ.filter (fun i : Fin (M + 1) ↦ u i = u i₀)).card : ℝ) := by
  classical
  set K := tieBlockSpline u c
  set S : Finset ℝ := Finset.univ.image u
  have hS_pos : 0 < S.card :=
    Finset.card_pos.mpr ⟨u 0, Finset.mem_image_of_mem u (Finset.mem_univ 0)⟩
  have hcard : S.card = (S.card - 1) + 1 := (Nat.sub_add_cancel hS_pos).symm
  let emb : Fin ((S.card - 1) + 1) ↪o ℝ := S.orderEmbOfFin hcard
  have hmem : u i₀ ∈ Set.range emb := by
    rw [Finset.range_orderEmbOfFin S hcard]
    exact Finset.mem_image_of_mem u (Finset.mem_univ i₀)
  obtain ⟨r, hr⟩ := hmem
  have hkx : K.x r = u i₀ := hr
  rw [show (tieBlockSpline u c).eval (u i₀) = K.eval (K.x r) by rw [hkx], K.eval_knot r]
  change (∑ i ∈ Finset.univ.filter (fun i : Fin (M + 1) ↦ u i = emb r), c i) /
      ((Finset.univ.filter (fun i : Fin (M + 1) ↦ u i = emb r)).card : ℝ) = _
  simp only [hr]

/-- Exact knot recovery on an un-tied training abscissa: if `i₀` is the unique index with
`u i = u i₀`, then `(tieBlockSpline u c).eval (u i₀) = c i₀`. -/
theorem tieBlockSpline_eval_of_unique {M : ℕ} {u c : Fin (M + 1) → ℝ} {i₀ : Fin (M + 1)}
    (huniq : ∀ i, u i = u i₀ → i = i₀) :
    (tieBlockSpline u c).eval (u i₀) = c i₀ := by
  classical
  rw [tieBlockSpline_eval_at_sample u c i₀]
  have hB : Finset.univ.filter (fun i : Fin (M + 1) ↦ u i = u i₀) = {i₀} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨huniq i, fun h ↦ h ▸ rfl⟩
  simp [hB]

/-- Prefix ceiling bound for tie-block splines: if `u_i < u_j → c_i ≤ c_j`, `xBound` occurs among
the training abscissas, and every training pair with `u_i ≤ xBound` has `c_i ≤ b`, then
`(tieBlockSpline u c).eval t ≤ b` for all `t ≤ xBound`. -/
theorem tieBlockSpline_eval_le_of_prefix_bound {M : ℕ} {u c : Fin (M + 1) → ℝ}
    (hord : ∀ i j, u i < u j → c i ≤ c j) {xBound b : ℝ}
    (hbound : ∀ i, u i ≤ xBound → c i ≤ b)
    (hexists : ∃ i, u i = xBound)
    {t : ℝ} (ht : t ≤ xBound) :
    (tieBlockSpline u c).eval t ≤ b := by
  classical
  obtain ⟨i₀, hi₀⟩ := hexists
  have hmono : Monotone (tieBlockSpline u c).eval := (tieBlockSpline_monotone_of_ordered hord).2
  have hstep : (tieBlockSpline u c).eval t ≤ (tieBlockSpline u c).eval (u i₀) :=
    hmono (hi₀ ▸ ht)
  refine hstep.trans ?_
  rw [tieBlockSpline_eval_at_sample u c i₀]
  set B := Finset.univ.filter (fun i : Fin (M + 1) ↦ u i = u i₀)
  have hBne : B.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩⟩
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hBne.card_pos
  rw [div_le_iff₀ hBpos]
  calc
    ∑ i ∈ B, c i ≤ ∑ _i ∈ B, b := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hui : u i = xBound := (Finset.mem_filter.mp hi).2.trans hi₀
      exact hbound i hui.le
    _ = b * (B.card : ℝ) := by simp [mul_comm]

end Papers.arxiv_2607_05481
