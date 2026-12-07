module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, Maximilian Siebel, "Lower
   Bounds for Nonparametric Estimation of Ordinary Differential Equations", arXiv:2407.14993 (v1),
   https://arxiv.org/abs/2407.14993v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2407_14993.Smoothness
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Single-Trajectory Lipschitz Construction

This module constructs a globally Lipschitz autonomous planar vector field whose unique global
solution starting at the origin traverses `[0, 1]^2` horizontally along all grid levels `(0, k / K)`
for `k = 0, …, K`, establishing under standard Lean axioms that a single ODE trajectory suffices to
connect parallel grid initial conditions in dimension `2` with smoothness `β = 1`
(`arXiv:2407.14993v1`, Appendix E).

## Main declarations

* `zLeft`, `zRight`, `rotate90`, `speedOne`, `hBottom`, `singleTrajField`: four-region planar
  vector field equal to `(1, 0)` on `[0, 1]^2`, with unit-radius-damped semicircular turns on the
  left and right half-planes and downward drift across `A_bottom`.
* `lipschitzWith_singleTrajField`, `norm_singleTrajField_le`, `bddAbove_range_norm_singleTrajField`,
  `iSup_norm_singleTrajField`, `singleTrajField_mem_odeSmoothClass`,
  `singleTrajField_apply_of_mem_unitCube`: global `√(1 + 20 δ^2)`-Lipschitz continuity, supremum
  norm `√(1 + 4 δ^2)`, membership in `Σ^{2 → 2}(1; 2, 5)`, and unit-cube value `basisVec 0`.
* `roundTime`, `roundTime_self_add_one`, `singleTraj_at_roundTime`, `ode_solution_at_roundTime`:
  cumulative round times `s_k` and horizontal traversal `u(s_k + t) = (t, k / K)` over `[0, 1]`.
* `exists_single_trajectory_grid`, `exists_single_trajectory_grid_fin`,
  `not_exists_fin_K_range_eq_grid_succ`: single-trajectory grid existence for `δ ∈ (0, 1 / 2]` and
  cardinality refutation of a `K`-point family surjecting onto the `(K + 1)`-point grid.

## Source correspondence

* Section E.1 (`\label{eq:2dlipschtiz}`, `sec_app_run.tex`) — `zLeft`, `zRight`, `rotate90`,
  `speedOne`, `hBottom`, `singleTrajField`.
* Lemma E.2 (`\label{lemE2}`, `sec_app_run.tex`) — `lipschitzWith_singleTrajField`,
  `iSup_norm_singleTrajField`, `singleTrajField_mem_odeSmoothClass`,
  `singleTrajField_apply_of_mem_unitCube`.
* Lemma E.3 (`\label{lemE3}`, `sec_app_run.tex`) — `roundTime`, `roundTime_self_add_one`,
  `singleTraj_at_roundTime`, `ode_solution_at_roundTime`.
* Lemma E.1 (`\label{lmm:singleTraj}`, `sec_app_run.tex`) — `exists_single_trajectory_grid`,
  `exists_single_trajectory_grid_fin`, `not_exists_fin_K_range_eq_grid_succ`.

## Formalization Notes

In `arXiv:2407.14993v1`, Lemma E.1(iii) (`\label{lmm:singleTraj}`, `sec_app_run.tex`, lines 16–20)
writes `{u(s_j) : j ∈ {1, …, K}} = {(0, k / K)^⊤ : k ∈ {0, …, J}}` with an unintroduced upper index
`J` on the right-hand side. Lemma E.3 constructs `K + 1` grid times
`s_0, …, s_K ∈ [0, T]` hitting `{(0, k / K)^⊤ : k ∈ {0, …, K}}` (`exists_single_trajectory_grid`),
while the first `K` times hit `{(0, k / K)^⊤ : k ∈ {0, …, K - 1}}`
(`exists_single_trajectory_grid_fin`). By cardinality (`not_exists_fin_K_range_eq_grid_succ`), no
`s : Fin K → ℝ` can have range equal to `{(0, k / K)^⊤ : k ∈ {0, …, K}}` for `K ≥ 1`.
-/

public section

namespace Papers.arxiv_2407_14993

noncomputable section

open scoped NNReal

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### Planar coordinate helpers and piecewise vector field -/

private lemma ext_fin2 {u v : E2} (h0 : u.ofLp 0 = v.ofLp 0) (h1 : u.ofLp 1 = v.ofLp 1) :
    u = v := by
  ext i; fin_cases i <;> assumption

private lemma norm_sq_fin2 (u : E2) : ‖u‖ ^ 2 = (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma norm_fin2 (u : E2) : ‖u‖ = Real.sqrt ((u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg u), norm_sq_fin2]

/-- Left rotation center `z_left = (0, -1)` in `EuclideanSpace ℝ (Fin 2)`. -/
def zLeft : EuclideanSpace ℝ (Fin 2) := -basisVec 1
lemma zLeft_def : zLeft = -basisVec 1 := by rfl
@[simp, grind =] lemma zLeft_ofLp_zero : zLeft.ofLp 0 = 0 := by simp [zLeft_def]
@[simp, grind =] lemma zLeft_ofLp_one : zLeft.ofLp 1 = -1 := by simp [zLeft_def]

/-- Right rotation center `z_right = (1, -1)` in `EuclideanSpace ℝ (Fin 2)`. -/
def zRight : EuclideanSpace ℝ (Fin 2) := basisVec 0 - basisVec 1
lemma zRight_def : zRight = basisVec 0 - basisVec 1 := by rfl
@[simp, grind =] lemma zRight_ofLp_zero : zRight.ofLp 0 = 1 := by simp [zRight_def]
@[simp, grind =] lemma zRight_ofLp_one : zRight.ofLp 1 = -1 := by simp [zRight_def]

/-- Clockwise quarter-turn linear map `(v_0, v_1) ↦ (v_1, -v_0)` on `EuclideanSpace ℝ (Fin 2)`. -/
def rotate90 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  v.ofLp 1 • basisVec 0 - v.ofLp 0 • basisVec 1
lemma rotate90_def (v : EuclideanSpace ℝ (Fin 2)) :
    rotate90 v = v.ofLp 1 • basisVec 0 - v.ofLp 0 • basisVec 1 := by rfl
@[simp, grind =] lemma rotate90_ofLp_zero (v : EuclideanSpace ℝ (Fin 2)) :
    (rotate90 v).ofLp 0 = v.ofLp 1 := by simp [rotate90_def]
@[simp, grind =] lemma rotate90_ofLp_one (v : EuclideanSpace ℝ (Fin 2)) :
    (rotate90 v).ofLp 1 = -v.ofLp 0 := by simp [rotate90_def]
@[simp, grind =] lemma rotate90_zero : rotate90 0 = 0 := ext_fin2 (by simp) (by simp)
lemma rotate90_sub (u v : EuclideanSpace ℝ (Fin 2)) :
    rotate90 (u - v) = rotate90 u - rotate90 v := ext_fin2 (by simp) (by simp; ring)
lemma rotate90_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rotate90 (c • v) = c • rotate90 v := ext_fin2 (by simp) (by simp)
@[simp, grind =] lemma norm_rotate90 (v : EuclideanSpace ℝ (Fin 2)) : ‖rotate90 v‖ = ‖v‖ := by
  rw [norm_fin2, norm_fin2]; simp [add_comm]

/-- Unit-speed radial normalization `v ↦ ‖v‖⁻¹ • v` on `EuclideanSpace ℝ (Fin 2)`. -/
def speedOne (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := ‖v‖⁻¹ • v
@[simp, grind =] lemma speedOne_apply (v : EuclideanSpace ℝ (Fin 2)) :
    speedOne v = ‖v‖⁻¹ • v := by rfl

/-- Tent-shaped vertical drift profile `h_δ(x_1) = -4 δ (1 / 2 - |x_1 - 1 / 2|)` on `A_bottom`. -/
def hBottom (δ x₁ : ℝ) : ℝ := -4 * δ * (1 / 2 - |x₁ - 1 / 2|)
@[simp, grind =] lemma hBottom_apply (δ x₁ : ℝ) :
    hBottom δ x₁ = -4 * δ * (1 / 2 - |x₁ - 1 / 2|) := by rfl
lemma hBottom_zero_right (δ : ℝ) : hBottom δ 0 = 0 := by norm_num
lemma hBottom_one_right (δ : ℝ) : hBottom δ 1 = 0 := by norm_num
lemma hBottom_half_right (δ : ℝ) : hBottom δ (1 / 2) = -2 * δ := by simp; ring

/-- Piecewise planar vector field `f : ℝ^2 → ℝ^2` with shift parameter `δ`, equal to `(1, 0)` on
`[0, 1]^2`, performing unit-speed clockwise turns outside `{x | 0 < x_0 < 1}` damped inside unit
balls around `zLeft` and `zRight`, and shifting vertically by `-δ` across `A_bottom`. -/
def singleTrajField (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if x.ofLp 0 ≤ 0 then min 1 ‖x - zLeft‖ • speedOne (rotate90 (x - zLeft))
  else if 1 ≤ x.ofLp 0 then min 1 ‖x - zRight‖ • speedOne (rotate90 (x - zRight))
  else if -1 ≤ x.ofLp 1 then min 1 |x.ofLp 1 + 1| • basisVec 0
  else min 1 |x.ofLp 1 + 1| • (-basisVec 0 + hBottom δ (x.ofLp 0) • basisVec 1)

lemma singleTrajField_def (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    singleTrajField δ x =
      if x.ofLp 0 ≤ 0 then min 1 ‖x - zLeft‖ • speedOne (rotate90 (x - zLeft))
      else if 1 ≤ x.ofLp 0 then min 1 ‖x - zRight‖ • speedOne (rotate90 (x - zRight))
      else if -1 ≤ x.ofLp 1 then min 1 |x.ofLp 1 + 1| • basisVec 0
      else min 1 |x.ofLp 1 + 1| • (-basisVec 0 + hBottom δ (x.ofLp 0) • basisVec 1) := by rfl

private def unitBallProj (v : E2) : E2 := (max 1 ‖v‖)⁻¹ • v

private lemma min_one_norm_smul_speedOne_rotate90 (v : E2) :
    min 1 ‖v‖ • speedOne (rotate90 v) = rotate90 (unitBallProj v) := by
  rw [speedOne_apply, norm_rotate90, unitBallProj, rotate90_smul]
  by_cases hv0 : v = 0
  · subst hv0; simp
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    rcases le_total ‖v‖ 1 with hv1 | hv1
    · rw [min_eq_right hv1, max_eq_left hv1, smul_smul, mul_inv_cancel₀ hpos.ne', inv_one]
    · rw [min_eq_left hv1, max_eq_right hv1, one_smul]

private lemma unitBallProj_vertical (y : ℝ) :
    rotate90 (unitBallProj (y • basisVec 1)) =
      if 0 ≤ y then min 1 |y| • basisVec 0 else min 1 |y| • (-basisVec 0) := by
  rw [unitBallProj, rotate90_smul, show ‖y • basisVec (1 : Fin 2)‖ = |y| by simp [norm_smul],
    show rotate90 (y • basisVec 1) = y • basisVec 0 from ext_fin2 (by simp) (by simp), smul_smul]
  have hmax : (max 1 |y|)⁻¹ * |y| = min 1 |y| := by
    rcases le_total |y| 1 with hy1 | hy1
    · rw [max_eq_left hy1, min_eq_right hy1, inv_one, one_mul]
    · have hpos : 0 < |y| := by linarith
      rw [max_eq_right hy1, min_eq_left hy1, inv_mul_cancel₀ hpos.ne']
  by_cases hy : 0 ≤ y
  · simp only [hy, ↓reduceIte]; congr 1; rw [← hmax, abs_of_nonneg hy]
  · simp only [hy, ↓reduceIte, smul_neg, ← neg_smul]
    congr 1; rw [← hmax, abs_of_neg (not_le.mp hy)]; ring

/-- On `A_left = {x | x_0 ≤ 0}`, `singleTrajField δ` equals its left rotational branch. -/
lemma singleTrajField_of_le_zero (δ : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x.ofLp 0 ≤ 0) :
    singleTrajField δ x = min 1 ‖x - zLeft‖ • speedOne (rotate90 (x - zLeft)) := by
  simp only [singleTrajField_def, hx, ↓reduceIte]

/-- On `A_right = {x | 1 ≤ x_0}`, `singleTrajField δ` equals its right rotational branch. -/
lemma singleTrajField_of_one_le (δ : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : 1 ≤ x.ofLp 0) :
    singleTrajField δ x = min 1 ‖x - zRight‖ • speedOne (rotate90 (x - zRight)) := by
  simp only [singleTrajField_def, show ¬ x.ofLp 0 ≤ 0 by linarith, hx, ↓reduceIte]

private lemma singleTrajField_of_border (δ : ℝ) {x : E2} (hb : x.ofLp 0 = 0 ∨ x.ofLp 0 = 1) :
    singleTrajField δ x = rotate90 (unitBallProj ((x.ofLp 1 + 1) • basisVec 1)) := by
  rcases hb with h0 | h1
  · rw [singleTrajField_of_le_zero δ h0.le, min_one_norm_smul_speedOne_rotate90,
      show x - zLeft = (x.ofLp 1 + 1) • basisVec 1 from ext_fin2 (by simp [h0]) (by simp)]
  · rw [singleTrajField_of_one_le δ h1.ge, min_one_norm_smul_speedOne_rotate90,
      show x - zRight = (x.ofLp 1 + 1) • basisVec 1 from ext_fin2 (by simp [h1]) (by simp)]

/-- On `A_top = [0, 1] × [-1, ∞)` (including borders), `singleTrajField δ` equals its top branch. -/
lemma singleTrajField_of_mem_top (δ : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x.ofLp 0 ∈ Set.Icc 0 1) (hx1 : -1 ≤ x.ofLp 1) :
    singleTrajField δ x = min 1 |x.ofLp 1 + 1| • basisVec 0 := by
  have hy : 0 ≤ x.ofLp 1 + 1 := by linarith
  rcases eq_or_lt_of_le hx0.1 with h0 | h0
  · simp [singleTrajField_of_border δ (.inl h0.symm), unitBallProj_vertical, hy]
  · rcases eq_or_lt_of_le hx0.2 with h1 | h1
    · simp [singleTrajField_of_border δ (.inr h1), unitBallProj_vertical, hy]
    · simp only [singleTrajField_def, not_le.mpr h0, not_le.mpr h1, hx1, ↓reduceIte]

/-- On `A_bottom = [0, 1] × (-∞, -1]` (including borders), `singleTrajField δ` equals its bottom
branch. -/
lemma singleTrajField_of_mem_bottom (δ : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x.ofLp 0 ∈ Set.Icc 0 1) (hx1 : x.ofLp 1 ≤ -1) :
    singleTrajField δ x =
      min 1 |x.ofLp 1 + 1| • (-basisVec 0 + hBottom δ (x.ofLp 0) • basisVec 1) := by
  by_cases htop : -1 ≤ x.ofLp 1
  · rw [singleTrajField_of_mem_top δ hx0 htop, le_antisymm hx1 htop]; simp
  · have hy : ¬ 0 ≤ x.ofLp 1 + 1 := by linarith
    rcases eq_or_lt_of_le hx0.1 with h0 | h0
    · rw [singleTrajField_of_border δ (.inl h0.symm), unitBallProj_vertical, ← h0,
        hBottom_zero_right]
      simp [hy]
    · rcases eq_or_lt_of_le hx0.2 with h1 | h1
      · rw [singleTrajField_of_border δ (.inr h1), unitBallProj_vertical, h1, hBottom_one_right]
        simp [hy]
      · simp only [singleTrajField_def, not_le.mpr h0, not_le.mpr h1, htop, ↓reduceIte]

/-- On `unitCube 2 = [0, 1]^2`, `singleTrajField δ` is identically equal to `basisVec 0`. -/
@[simp] theorem singleTrajField_apply_of_mem_unitCube {δ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitCube 2) : singleTrajField δ x = basisVec 0 := by
  have hx0 := mem_unitCube_iff.mp hx 0; have hx1 := mem_unitCube_iff.mp hx 1
  rw [singleTrajField_of_mem_top δ hx0 (by linarith [hx1.1]),
    abs_of_nonneg (by linarith [hx1.1]), min_eq_left (by linarith [hx1.1]), one_smul]

/-! ### Global Lipschitz continuity, supremum norm, and smoothness class -/

private lemma norm_unitBallProj_le_one (v : E2) : ‖unitBallProj v‖ ≤ 1 := by
  have hpos : 0 < max 1 ‖v‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖v‖)
  rw [unitBallProj, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
  exact inv_mul_le_one_of_le₀ (le_max_right 1 ‖v‖) hpos.le

private lemma max_one_sq_sub_one_mul_sq (r : ℝ) :
    ((max 1 r) ^ 2 - 1) * r ^ 2 = ((max 1 r) ^ 2 - 1) * (max 1 r) ^ 2 := by
  rcases le_total r 1 with hr | hr
  · rw [max_eq_left hr]; ring
  · rw [max_eq_right hr]

private lemma norm_unitBallProj_sub_le (u v : E2) :
    ‖unitBallProj u - unitBallProj v‖ ≤ ‖u - v‖ := by
  let a : ℝ := max 1 ‖u‖; let b : ℝ := max 1 ‖v‖
  have ha1 : 1 ≤ a := le_max_left 1 ‖u‖
  have hb1 : 1 ≤ b := le_max_left 1 ‖v‖
  have hab_pos : 0 < a * b := by positivity
  have hab1 : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha1 hb1
  have hcs : inner ℝ u v ≤ a * b := (real_inner_le_norm u v).trans
    (mul_le_mul (le_max_right 1 ‖u‖) (le_max_right 1 ‖v‖) (norm_nonneg v) (by positivity))
  have hsq : ‖b • u - a • v‖ ^ 2 ≤ (a * b * ‖u - v‖) ^ 2 := by
    have hdiff : (a * b * ‖u - v‖) ^ 2 - ‖b • u - a • v‖ ^ 2 =
        a ^ 2 * b ^ 2 * (a - b) ^ 2 + 2 * a * b * (a * b - 1) * (a * b - inner ℝ u v) := by
      rw [mul_pow, mul_pow, norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
        real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs]
      linear_combination b ^ 2 * max_one_sq_sub_one_mul_sq ‖u‖ +
        a ^ 2 * max_one_sq_sub_one_mul_sq ‖v‖
    have hterm1 : 0 ≤ a ^ 2 * b ^ 2 * (a - b) ^ 2 := by positivity
    have hnonneg : 0 ≤ 2 * a * b * (a * b - 1) * (a * b - inner ℝ u v) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    linarith [hdiff, hterm1, hnonneg]
  have hle := (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have ha_ne : a ≠ 0 := by linarith
  have hb_ne : b ≠ 0 := by linarith
  have hsub : unitBallProj u - unitBallProj v = (a * b)⁻¹ • (b • u - a • v) := by
    rw [unitBallProj, unitBallProj, smul_sub, smul_smul, smul_smul]
    change a⁻¹ • u - b⁻¹ • v = ((a * b)⁻¹ * b) • u - ((a * b)⁻¹ * a) • v
    congr 1 <;> [ (congr 1; field_simp [ha_ne, hb_ne]); (congr 1; field_simp [ha_ne, hb_ne]) ]
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hab_pos]
  exact (inv_mul_le_iff₀ hab_pos).mpr hle

private lemma abs_hBottom_le (δ : ℝ) {x₁ : ℝ} (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) :
    |hBottom δ x₁| ≤ 2 * |δ| := by
  have h1 : |x₁ - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩
  have habs : |(1 / 2 - |x₁ - 1 / 2|)| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith [abs_nonneg (x₁ - 1 / 2)], by linarith [abs_nonneg (x₁ - 1 / 2)]⟩
  rw [hBottom_apply, abs_mul, abs_mul, show |(-4 : ℝ)| = 4 by norm_num]; nlinarith [abs_nonneg δ]

private lemma abs_hBottom_sub_le (δ x₁ y₁ : ℝ) :
    |hBottom δ x₁ - hBottom δ y₁| ≤ 4 * |δ| * |x₁ - y₁| := by
  have habs : |(|x₁ - 1 / 2| - |y₁ - 1 / 2|)| ≤ |x₁ - y₁| := by
    simpa [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x₁ - 1 / 2) (y₁ - 1 / 2)
  rw [show hBottom δ x₁ - hBottom δ y₁ = 4 * δ * (|x₁ - 1 / 2| - |y₁ - 1 / 2|) by
    simp only [hBottom_apply]; ring, abs_mul, abs_mul, show |(4 : ℝ)| = 4 by norm_num]
  exact mul_le_mul_of_nonneg_left habs (by positivity)

private lemma abs_min_one_abs_add_one_sub_le (a b : ℝ) :
    |(min 1 |a + 1| - min 1 |b + 1|)| ≤ |a - b| :=
  (abs_min_sub_min_le_max 1 |a + 1| 1 |b + 1|).trans <| by
    simpa [sub_add_sub_cancel'] using abs_abs_sub_abs_le_abs_sub (a + 1) (b + 1)

private lemma norm_bottom_sub_le (δ : ℝ) {x y : E2}
    (hx0 : x.ofLp 0 ∈ Set.Icc 0 1) (hx1 : x.ofLp 1 ≤ -1)
    (hy0 : y.ofLp 0 ∈ Set.Icc 0 1) (hy1 : y.ofLp 1 ≤ -1) :
    ‖singleTrajField δ x - singleTrajField δ y‖ ≤ Real.sqrt (1 + 20 * δ ^ 2) * ‖x - y‖ := by
  rw [singleTrajField_of_mem_bottom δ hx0 hx1, singleTrajField_of_mem_bottom δ hy0 hy1]
  let m₁ : ℝ := min 1 |x.ofLp 1 + 1|; let m₂ : ℝ := min 1 |y.ofLp 1 + 1|
  let h₁ : ℝ := hBottom δ (x.ofLp 0); let h₂ : ℝ := hBottom δ (y.ofLp 0)
  let dx : ℝ := |x.ofLp 0 - y.ofLp 0|; let dy : ℝ := |x.ofLp 1 - y.ofLp 1|
  have hm₁_0 : 0 ≤ m₁ := le_min zero_le_one (abs_nonneg _)
  have hm₁_1 : m₁ ≤ 1 := min_le_left _ _
  have hm_diff : |m₁ - m₂| ≤ dy := abs_min_one_abs_add_one_sub_le (x.ofLp 1) (y.ofLp 1)
  have hh₂_le : |h₂| ≤ 2 * |δ| := abs_hBottom_le δ hy0
  have hh_diff : |h₁ - h₂| ≤ 4 * |δ| * dx := abs_hBottom_sub_le δ (x.ofLp 0) (y.ofLp 0)
  have hcoord1 : |m₁ * h₁ - m₂ * h₂| ≤ 4 * |δ| * dx + 2 * |δ| * dy :=
    calc |m₁ * h₁ - m₂ * h₂| = |m₁ * (h₁ - h₂) + (m₁ - m₂) * h₂| := by ring_nf
      _ ≤ m₁ * |h₁ - h₂| + |m₁ - m₂| * |h₂| := by
          simpa [abs_mul, abs_of_nonneg hm₁_0] using abs_add_le (m₁ * (h₁ - h₂)) ((m₁ - m₂) * h₂)
      _ ≤ 1 * (4 * |δ| * dx) + dy * (2 * |δ|) := by gcongr
      _ = 4 * |δ| * dx + 2 * |δ| * dy := by ring
  have hsq1 : (m₁ * h₁ - m₂ * h₂) ^ 2 ≤ 20 * δ ^ 2 * (dx ^ 2 + dy ^ 2) := by
    have hstep : |m₁ * h₁ - m₂ * h₂| ^ 2 ≤ (4 * |δ| * dx + 2 * |δ| * dy) ^ 2 := by gcongr
    rw [sq_abs] at hstep; nlinarith [sq_abs δ, sq_nonneg (4 * |δ| * dy - 2 * |δ| * dx)]
  have hsq0 : (m₁ - m₂) ^ 2 ≤ dy ^ 2 := by
    have hstep : |m₁ - m₂| ^ 2 ≤ dy ^ 2 := by gcongr
    rwa [sq_abs] at hstep
  refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).2
  let w : E2 := m₁ • (-basisVec 0 + h₁ • basisVec 1) - m₂ • (-basisVec 0 + h₂ • basisVec 1)
  have hw0 : w.ofLp 0 = -(m₁ - m₂) := by simp [w]; ring
  have hw1 : w.ofLp 1 = m₁ * h₁ - m₂ * h₂ := by simp [w]
  change ‖w‖ ^ 2 ≤ _
  rw [norm_sq_fin2, mul_pow, Real.sq_sqrt (by positivity), norm_sq_fin2, hw0, hw1,
    show (x - y).ofLp 0 ^ 2 = dx ^ 2 by simp [dx, sq_abs],
    show (x - y).ofLp 1 ^ 2 = dy ^ 2 by simp [dy, sq_abs]]
  nlinarith [sq_nonneg dx]

private lemma norm_sub_le_of_halfspace_glue {S : Set E2} (hS : Convex ℝ S) (i : Fin 2) (c L : ℝ)
    {g : E2 → E2}
    (hle : ∀ x ∈ S, ∀ y ∈ S, x.ofLp i ≤ c → y.ofLp i ≤ c → ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hge : ∀ x ∈ S, ∀ y ∈ S, c ≤ x.ofLp i → c ≤ y.ofLp i → ‖g x - g y‖ ≤ L * ‖x - y‖) :
    ∀ x ∈ S, ∀ y ∈ S, ‖g x - g y‖ ≤ L * ‖x - y‖ := by
  have hcross : ∀ x ∈ S, ∀ y ∈ S, x.ofLp i < c → c < y.ofLp i → ‖g x - g y‖ ≤ L * ‖x - y‖ := by
    intro x hx y hy hxc hcy
    let θ : ℝ := (c - x.ofLp i) / (y.ofLp i - x.ofLp i)
    have hden : 0 < y.ofLp i - x.ofLp i := by linarith
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hden.le
    have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hden).mpr (by linarith))
    let z : E2 := (1 - θ) • x + θ • y
    have hzS : z ∈ S := hS hx hy hθ1 hθ0 (by ring)
    have hzi : z.ofLp i = c := by
      simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, θ]; field_simp [hden.ne']; ring
    have hxz : x - z = θ • (x - y) := ext_fin2 (by simp [z]; ring) (by simp [z]; ring)
    have hzy : z - y = (1 - θ) • (x - y) := ext_fin2 (by simp [z]; ring) (by simp [z]; ring)
    calc ‖g x - g y‖
        ≤ ‖g x - g z‖ + ‖g z - g y‖ := by simpa using norm_add_le (g x - g z) (g z - g y)
      _ ≤ L * ‖x - z‖ + L * ‖z - y‖ :=
          add_le_add (hle x hx z hzS hxc.le hzi.le) (hge z hzS y hy hzi.ge hcy.le)
      _ = L * ‖x - y‖ := by
          rw [hxz, hzy, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hθ0, abs_of_nonneg hθ1]; ring
  intro x hx y hy
  by_cases hxc : x.ofLp i ≤ c <;> by_cases hyc : y.ofLp i ≤ c
  · exact hle x hx y hy hxc hyc
  · exact (eq_or_lt_of_le hxc).elim (fun h ↦ hge x hx y hy h.ge (not_le.mp hyc).le)
      (fun h ↦ hcross x hx y hy h (not_le.mp hyc))
  · exact (eq_or_lt_of_le hyc).elim (fun h ↦ hge x hx y hy (not_le.mp hxc).le h.ge)
      (fun h ↦ by rw [norm_sub_rev (g x), norm_sub_rev x]; exact hcross y hy x hx h (not_le.mp hxc))
  · exact hge x hx y hy (not_le.mp hxc).le (not_le.mp hyc).le

/-- The planar vector field `singleTrajField δ` is globally `√(1 + 20 δ^2)`-Lipschitz on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_singleTrajField (δ : ℝ) :
    LipschitzWith (NNReal.mk (Real.sqrt (1 + 20 * δ ^ 2)) (by positivity))
      (singleTrajField δ) := by
  let L : ℝ := Real.sqrt (1 + 20 * δ ^ 2)
  have h1L : ∀ v : E2, ‖v‖ ≤ L * ‖v‖ := fun v ↦ by
    simpa using mul_le_mul_of_nonneg_right
      (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg δ]) : 1 ≤ L) (norm_nonneg v)
  have hrot_lip : ∀ z x y : E2, ‖min 1 ‖x - z‖ • speedOne (rotate90 (x - z)) -
      min 1 ‖y - z‖ • speedOne (rotate90 (y - z))‖ ≤ L * ‖x - y‖ := fun z x y ↦ by
    rw [min_one_norm_smul_speedOne_rotate90, min_one_norm_smul_speedOne_rotate90,
      ← rotate90_sub, norm_rotate90]
    exact (norm_unitBallProj_sub_le _ _).trans (by rw [sub_sub_sub_cancel_right]; exact h1L _)
  have htop : ∀ x y : E2, x.ofLp 0 ∈ Set.Icc 0 1 → y.ofLp 0 ∈ Set.Icc 0 1 →
      -1 ≤ x.ofLp 1 → -1 ≤ y.ofLp 1 → ‖singleTrajField δ x - singleTrajField δ y‖ ≤ L * ‖x - y‖ :=
    fun x y hx0 hy0 hx1 hy1 ↦ by
      rw [singleTrajField_of_mem_top δ hx0 hx1, singleTrajField_of_mem_top δ hy0 hy1, ← sub_smul,
        norm_smul, norm_basisVec, mul_one, Real.norm_eq_abs]
      exact (abs_min_one_abs_add_one_sub_le _ _).trans <|
        (by rw [coordProj_apply, PiLp.sub_apply] :
            |x.ofLp 1 - y.ofLp 1| = |coordProj 1 (x - y)|).trans_le <|
          (abs_coordProj_le 1 (x - y)).trans (h1L (x - y))
  have hconv_mid : Convex ℝ {x : E2 | x.ofLp 0 ∈ Set.Icc 0 1} := fun x hx y hy a b ha hb hab ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at hx hy ⊢
    exact ⟨by nlinarith, by nlinarith⟩
  have hmid := norm_sub_le_of_halfspace_glue hconv_mid 1 (-1) L
    (fun x hx0 y hy0 hx1 hy1 ↦ norm_bottom_sub_le δ hx0 hx1 hy0 hy1)
    (fun x hx0 y hy0 hx1 hy1 ↦ htop x y hx0 hy0 hx1 hy1)
  have hconv_le1 : Convex ℝ {x : E2 | x.ofLp 0 ≤ 1} := fun x hx y hy a b ha hb hab ↦ by
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    nlinarith
  have hle1 := norm_sub_le_of_halfspace_glue hconv_le1 0 0 L
    (fun x _ y _ hx0 hy0 ↦ by
      rw [singleTrajField_of_le_zero δ hx0, singleTrajField_of_le_zero δ hy0]
      exact hrot_lip zLeft x y)
    (fun x hx1 y hy1 hx0 hy0 ↦ hmid x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩)
  have huniv := norm_sub_le_of_halfspace_glue convex_univ 0 1 L
    (fun x _ y _ hx1 hy1 ↦ hle1 x hx1 y hy1)
    (fun x _ y _ hx1 hy1 ↦ by
      rw [singleTrajField_of_one_le δ hx1, singleTrajField_of_one_le δ hy1]
      exact hrot_lip zRight x y)
  exact LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_eq_norm, L] using huniv x trivial y trivial

/-- Pointwise Euclidean norm bound `‖singleTrajField δ x‖ ≤ √(1 + 4 δ^2)`. -/
theorem norm_singleTrajField_le (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖singleTrajField δ x‖ ≤ Real.sqrt (1 + 4 * δ ^ 2) := by
  have h1 : (1 : ℝ) ≤ Real.sqrt (1 + 4 * δ ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg δ])
  by_cases hx0 : x.ofLp 0 ≤ 0
  · rw [singleTrajField_of_le_zero δ hx0, min_one_norm_smul_speedOne_rotate90, norm_rotate90]
    exact (norm_unitBallProj_le_one _).trans h1
  · by_cases hx1 : 1 ≤ x.ofLp 0
    · rw [singleTrajField_of_one_le δ hx1, min_one_norm_smul_speedOne_rotate90, norm_rotate90]
      exact (norm_unitBallProj_le_one _).trans h1
    · have hmid : x.ofLp 0 ∈ Set.Icc 0 1 := ⟨by linarith, by linarith⟩
      by_cases htop : -1 ≤ x.ofLp 1
      · rw [singleTrajField_of_mem_top δ hmid htop, norm_smul, norm_basisVec, mul_one,
          Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
        exact (min_le_left _ _).trans h1
      · rw [singleTrajField_of_mem_bottom δ hmid (not_le.mp htop).le, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
        have hh_sq : (hBottom δ (x.ofLp 0)) ^ 2 ≤ 4 * δ ^ 2 := by
          have hstep : |hBottom δ (x.ofLp 0)| ^ 2 ≤ (2 * |δ|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_hBottom_le δ hmid) 2
          rw [sq_abs, mul_pow, sq_abs] at hstep; linarith
        have hvec : ‖-basisVec (0 : Fin 2) + hBottom δ (x.ofLp 0) • basisVec 1‖ ≤
            Real.sqrt (1 + 4 * δ ^ 2) := by
          rw [norm_fin2]; simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, basisVec_ofLp,
            ↓reduceIte, Fin.zero_eq_one_iff, Nat.succ_succ_ne_one, smul_eq_mul, mul_zero, add_zero,
            Fin.one_eq_zero_iff, neg_zero, mul_one, zero_add]
          exact Real.sqrt_le_sqrt (by linarith)
        exact (mul_le_mul (min_le_left _ _) hvec (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- The range of `x ↦ ‖singleTrajField δ x‖` is bounded above in `ℝ`. -/
lemma bddAbove_range_norm_singleTrajField (δ : ℝ) :
    BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖singleTrajField δ x‖) :=
  ⟨Real.sqrt (1 + 4 * δ ^ 2), by rintro _ ⟨x, rfl⟩; exact norm_singleTrajField_le δ x⟩

private lemma singleTrajField_bottom_of_le_neg_two (δ : ℝ) {x : E2}
    (hx0 : x.ofLp 0 ∈ Set.Icc 0 1) (hx1 : x.ofLp 1 ≤ -2) :
    singleTrajField δ x = -basisVec 0 + hBottom δ (x.ofLp 0) • basisVec 1 := by
  rw [singleTrajField_of_mem_bottom δ hx0 (by linarith), abs_of_nonpos (by linarith),
    min_eq_left (by linarith), one_smul]

/-- The supremum norm of `singleTrajField δ` over `ℝ^2` equals `√(1 + 4 δ^2)`. -/
theorem iSup_norm_singleTrajField (δ : ℝ) :
    (⨆ x : EuclideanSpace ℝ (Fin 2), ‖singleTrajField δ x‖) = Real.sqrt (1 + 4 * δ ^ 2) := by
  refine le_antisymm (ciSup_le (norm_singleTrajField_le δ)) ?_
  let x₀ : E2 := (1 / 2 : ℝ) • basisVec 0 + (-2 : ℝ) • basisVec 1
  have hval : ‖singleTrajField δ x₀‖ = Real.sqrt (1 + 4 * δ ^ 2) := by
    rw [singleTrajField_bottom_of_le_neg_two δ (by simp [x₀]; norm_num) (by simp [x₀]),
      show x₀.ofLp 0 = 1 / 2 by simp [x₀], hBottom_half_right, norm_fin2]
    congr 1; simp; ring
  exact hval ▸ le_ciSup (bddAbove_range_norm_singleTrajField δ) x₀

/-- For `δ ∈ (0, 1 / 2]`, `singleTrajField δ` belongs to the autonomous ODE smoothness class
`Σ^{2 → 2}(1; 2, 5)`. -/
theorem singleTrajField_mem_odeSmoothClass {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    singleTrajField δ ∈ odeSmoothClass 2 1 (fun k ↦ if k = 0 then 2 else 5) 5 := by
  have hδ_sq : δ ^ 2 ≤ 1 / 4 := by nlinarith [hδ.1, hδ.2]
  have hnorm_le2 : Real.sqrt (1 + 4 * δ ^ 2) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hlip_le5 : Real.sqrt (1 + 20 * δ ^ 2) ≤ 5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hlip := lipschitzWith_singleTrajField δ
  rw [mem_odeSmoothClass_iff]; intro j; rw [mem_holderClassScalar_iff]
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [mem_holderSeminormClass_one_iff]; intro x y
    calc |(singleTrajField δ x).ofLp j - (singleTrajField δ y).ofLp j|
        = |coordProj j (singleTrajField δ x - singleTrajField δ y)| := by
            rw [coordProj_apply, PiLp.sub_apply]
      _ ≤ ‖singleTrajField δ x - singleTrajField δ y‖ := abs_coordProj_le j _
      _ ≤ Real.sqrt (1 + 20 * δ ^ 2) * ‖x - y‖ := by
            simpa [dist_eq_norm] using hlip.dist_le_mul x y
      _ ≤ 5 * ‖x - y‖ := mul_le_mul_of_nonneg_right hlip_le5 (norm_nonneg _)
  · have hk_lt : k.1 < 0 + 1 := Nat.lt_of_lt_of_eq k.2 (congrArg (· + 1) strictFloorNat_one)
    have hk0 : k = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    subst hk0
    simp only [↓reduceIte, Fin.val_zero, Nat.cast_zero, mem_holderSeminormClass_zero_iff]
    exact fun x ↦ (coordProj_apply j _ ▸ abs_coordProj_le j _).trans
      ((norm_singleTrajField_le δ x).trans hnorm_le2)

/-! ### Explicit trajectory segments and grid-visiting times -/

/-- Cumulative round-trip time `s_k = ∑_{j = 0}^{k - 1} (2 + π (2 + j / K + (j + 1) / K))` elapsed
before the `k`-th horizontal pass across `[0, 1]^2`. -/
def roundTime (K k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, (2 + Real.pi * (2 + (j : ℝ) / K + ((j + 1 : ℕ) : ℝ) / K))
lemma roundTime_def (K k : ℕ) :
    roundTime K k =
      ∑ j ∈ Finset.range k, (2 + Real.pi * (2 + (j : ℝ) / K + ((j + 1 : ℕ) : ℝ) / K)) := by rfl
@[simp, grind =] lemma roundTime_zero (K : ℕ) : roundTime K 0 = 0 := by simp [roundTime_def]
lemma roundTime_succ (K k : ℕ) :
    roundTime K (k + 1) =
      roundTime K k + (2 + Real.pi * (2 + (k : ℝ) / K + ((k + 1 : ℕ) : ℝ) / K)) :=
  Finset.sum_range_succ _ k
lemma roundTime_nonneg (K k : ℕ) : 0 ≤ roundTime K k :=
  Finset.sum_nonneg fun _ _ ↦ by positivity
lemma roundTime_mono (K : ℕ) : Monotone (roundTime K) := fun _ _ hab ↦
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ ↦ by positivity

private lemma sum_two_mul_add_one (n : ℕ) :
    ∑ j ∈ Finset.range n, (2 * (j : ℝ) + 1) = (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- For `0 < K`, `roundTime K K + 1 = 1 + (2 + 3 π) K`. -/
theorem roundTime_self_add_one {K : ℕ} (hK : 0 < K) :
    roundTime K K + 1 = 1 + (2 + 3 * Real.pi) * (K : ℝ) := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hsum : roundTime K K =
      ∑ j ∈ Finset.range K, ((2 + 2 * Real.pi) + (Real.pi / K) * (2 * (j : ℝ) + 1)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; field_simp [hKne]; ring
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, sum_two_mul_add_one]; field_simp [hKne]; ring

private lemma eqOn_globalSolution_of_hasDerivAt {δ L : ℝ} {γ : ℝ → E2} (hcont : Continuous γ)
    (hderiv : ∀ t ∈ Set.Ico 0 L, HasDerivAt γ (singleTrajField δ (γ t)) t) :
    Set.EqOn γ (ODE.globalSolution (singleTrajField δ) (lipschitzWith_singleTrajField δ) (γ 0))
      (Set.Icc 0 L) :=
  ODE_solution_unique (fun _ ↦ lipschitzWith_singleTrajField δ) hcont.continuousOn
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt)
    (ODE.continuous_globalSolution_apply _ _ _).continuousOn
    (fun t _ ↦ (ODE.hasDerivAt_globalSolution _ _ _ t).hasDerivWithinAt)
    (ODE.globalSolution_zero _ _ _).symm

private lemma hasDerivAt_const_sub_id (c s : ℝ) : HasDerivAt (fun r ↦ c - r) (-1) s := by
  have h := ((hasDerivAt_id s).const_mul (-1 : ℝ)).const_add c
  rw [mul_one] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by dsimp; ring)

private def semiCurve (c σ a r : ℝ) : E2 :=
  (c + σ * a * Real.sin (r / a)) • basisVec 0 + (-1 + σ * a * Real.cos (r / a)) • basisVec 1

private lemma hasDerivAt_semiCurve (c σ : ℝ) {a s : ℝ} (ha : 0 < a) :
    HasDerivAt (semiCurve c σ a)
      ((σ * Real.cos (s / a)) • basisVec 0 + (-σ * Real.sin (s / a)) • basisVec 1) s := by
  have hd_arg : HasDerivAt (fun r : ℝ ↦ r / a) a⁻¹ s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const a⁻¹
  have hd0 := ((hd_arg.sin.const_mul (σ * a)).const_add c).congr_deriv
    (show σ * a * (Real.cos (s / a) * a⁻¹) = σ * Real.cos (s / a) by field_simp [ha.ne'])
  have hd1 := ((hd_arg.cos.const_mul (σ * a)).const_add (-1)).congr_deriv
    (show σ * a * (-Real.sin (s / a) * a⁻¹) = -σ * Real.sin (s / a) by field_simp [ha.ne'])
  exact (hd0.smul_const (basisVec 0)).add (hd1.smul_const (basisVec 1))

private lemma rot_semicircle_vec {σ a s : ℝ} (hσ : σ ^ 2 = 1) (ha : 1 ≤ a) :
    let w : E2 := (σ * a * Real.sin (s / a)) • basisVec 0 + (σ * a * Real.cos (s / a)) • basisVec 1
    min 1 ‖w‖ • speedOne (rotate90 w) =
      (σ * Real.cos (s / a)) • basisVec 0 + (-σ * Real.sin (s / a)) • basisVec 1 := by
  intro w
  have ha_pos : 0 < a := by linarith
  have hnorm : ‖w‖ = a := by
    rw [norm_fin2, Real.sqrt_eq_iff_eq_sq (by positivity) ha_pos.le]
    simp only [w, PiLp.add_apply, PiLp.smul_apply, basisVec_ofLp, ↓reduceIte, Fin.zero_eq_one_iff,
      Nat.succ_succ_ne_one, smul_eq_mul, mul_one, mul_zero, add_zero, Fin.one_eq_zero_iff, zero_add]
    linear_combination a ^ 2 * (Real.sin (s / a) ^ 2 + Real.cos (s / a) ^ 2) * hσ +
      a ^ 2 * Real.sin_sq_add_cos_sq (s / a)
  rw [speedOne_apply, norm_rotate90, hnorm, min_eq_left ha, one_smul]
  apply ext_fin2 <;> (simp [w]; field_simp [ha_pos.ne'])

/-- Starting at `(0, -1 + a)` with `1 ≤ a`, the solution of `singleTrajField δ` moves horizontally
along `t ↦ (t, -1 + a)` for `t ∈ [0, 1]`. -/
lemma singleTraj_segment_top (δ : ℝ) {a t : ℝ} (ha : 1 ≤ a) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ODE.globalSolution (singleTrajField δ) (lipschitzWith_singleTrajField δ)
      ((-1 + a) • basisVec 1) t = t • basisVec 0 + (-1 + a) • basisVec 1 := by
  let γ : ℝ → E2 := fun s ↦ s • basisVec 0 + (-1 + a) • basisVec 1
  have hderiv : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasDerivAt γ (singleTrajField δ (γ s)) s := fun s hs ↦ by
    rw [singleTrajField_of_mem_top δ (by simp [γ, hs.1, hs.2.le]) (by simp [γ]; linarith),
      show (γ s).ofLp 1 + 1 = a by simp [γ], abs_of_nonneg (by linarith), min_eq_left ha, one_smul]
    simpa [γ] using ((hasDerivAt_id s).smul_const (basisVec 0)).add_const ((-1 + a) • basisVec 1)
  simpa [γ] using (eqOn_globalSolution_of_hasDerivAt (by fun_prop) hderiv ht).symm

/-- Starting at `(1, -1 + a)` with `1 ≤ a`, the solution of `singleTrajField δ` traces the right
semicircle around `zRight = (1, -1)` and reaches `(1, -1 - a)` at time `π a`. -/
lemma singleTraj_segment_right (δ : ℝ) {a : ℝ} (ha : 1 ≤ a) :
    ODE.globalSolution (singleTrajField δ) (lipschitzWith_singleTrajField δ)
      (basisVec 0 + (-1 + a) • basisVec 1) (Real.pi * a) =
      basisVec 0 + (-1 - a) • basisVec 1 := by
  have ha_pos : 0 < a := by linarith
  have hderiv : ∀ s ∈ Set.Ico (0 : ℝ) (Real.pi * a),
      HasDerivAt (semiCurve 1 1 a) (singleTrajField δ (semiCurve 1 1 a s)) s := fun s hs ↦ by
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi
      (div_nonneg hs.1 ha_pos.le) ((div_le_iff₀ ha_pos).mpr hs.2.le)
    rw [singleTrajField_of_one_le δ (by simp [semiCurve]; nlinarith),
      show semiCurve 1 1 a s - zRight =
          (1 * a * Real.sin (s / a)) • basisVec 0 + (1 * a * Real.cos (s / a)) • basisVec 1 from
        ext_fin2 (by simp [semiCurve]) (by simp [semiCurve]),
      rot_semicircle_vec (by norm_num) ha]
    exact hasDerivAt_semiCurve 1 1 ha_pos
  have heq := eqOn_globalSolution_of_hasDerivAt (by unfold semiCurve; fun_prop)
    hderiv ⟨by positivity, le_rfl⟩
  have hdiv : Real.pi * a / a = Real.pi := mul_div_cancel_right₀ Real.pi ha_pos.ne'
  rw [show semiCurve 1 1 a 0 = basisVec 0 + (-1 + a) • basisVec 1 by simp [semiCurve],
    show semiCurve 1 1 a (Real.pi * a) = basisVec 0 + (-1 - a) • basisVec 1 from
      ext_fin2 (by simp [semiCurve, hdiv]) (by simp [semiCurve, hdiv]; ring)] at heq
  exact heq.symm

/-- Starting at `(1, -1 - a)` with `0 ≤ δ` and `1 ≤ a`, the solution of `singleTrajField δ`
crosses the bottom strip in unit time and reaches `(0, -1 - a - δ)` at time `1`. -/
lemma singleTraj_segment_bottom {δ a : ℝ} (hδ : 0 ≤ δ) (ha : 1 ≤ a) :
    ODE.globalSolution (singleTrajField δ) (lipschitzWith_singleTrajField δ)
      (basisVec 0 + (-1 - a) • basisVec 1) 1 = (-1 - a - δ) • basisVec 1 := by
  let γ₁ : ℝ → E2 := fun s ↦ (1 - s) • basisVec 0 + (-1 - a - 2 * δ * s ^ 2) • basisVec 1
  have hderiv₁ : ∀ s ∈ Set.Ico (0 : ℝ) (1 / 2), HasDerivAt γ₁ (singleTrajField δ (γ₁ s)) s := by
    intro s hs
    have hh : hBottom δ ((γ₁ s).ofLp 0) = -4 * δ * s := by
      rw [show (γ₁ s).ofLp 0 = 1 - s by simp [γ₁], hBottom_apply,
        show 1 - s - 1 / 2 = 1 / 2 - s by ring, abs_of_nonneg (by linarith [hs.2])]; ring
    rw [singleTrajField_bottom_of_le_neg_two δ
        (by simp [γ₁]; constructor <;> linarith [hs.1, hs.2])
        (by simp [γ₁]; nlinarith [sq_nonneg s]), hh, ← neg_one_smul ℝ]
    have hd1 : HasDerivAt (fun r ↦ -1 - a - 2 * δ * r ^ 2) (-4 * δ * s) s :=
      ((((hasDerivAt_pow 2 s).const_mul (-2 * δ)).const_add (-1 - a)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ by ring)).congr_deriv (by ring)
    exact ((hasDerivAt_const_sub_id 1 s).smul_const (basisVec 0)).add (hd1.smul_const (basisVec 1))
  have heq₁ := eqOn_globalSolution_of_hasDerivAt (by fun_prop) hderiv₁ ⟨by norm_num, le_rfl⟩
  rw [show γ₁ 0 = basisVec 0 + (-1 - a) • basisVec 1 by simp [γ₁],
    show γ₁ (1 / 2) = (1 / 2 : ℝ) • basisVec 0 + (-1 - a - δ / 2) • basisVec 1 from
      ext_fin2 (by simp [γ₁]; ring) (by simp [γ₁]; ring)] at heq₁
  let γ₂ : ℝ → E2 := fun s ↦
    (1 / 2 - s) • basisVec 0 + (-1 - a - δ + 2 * δ * (1 / 2 - s) ^ 2) • basisVec 1
  have hderiv₂ : ∀ s ∈ Set.Ico (0 : ℝ) (1 / 2), HasDerivAt γ₂ (singleTrajField δ (γ₂ s)) s := by
    intro s hs
    have hsq_le : (1 / 2 - s) ^ 2 ≤ 1 / 4 := by nlinarith [hs.1, hs.2]
    have hh : hBottom δ ((γ₂ s).ofLp 0) = -4 * δ * (1 / 2 - s) := by
      rw [show (γ₂ s).ofLp 0 = 1 / 2 - s by simp [γ₂], hBottom_apply,
        show 1 / 2 - s - 1 / 2 = -s by ring, abs_neg, abs_of_nonneg hs.1]
    rw [singleTrajField_bottom_of_le_neg_two δ
        (by simp [γ₂]; constructor <;> linarith [hs.1, hs.2])
        (by simp [γ₂]; nlinarith), hh, ← neg_one_smul ℝ]
    have hd0 := hasDerivAt_const_sub_id (1 / 2) s
    have hd1 := (((hd0.pow 2).const_mul (2 * δ)).const_add (-1 - a - δ)).congr_deriv
      (show 2 * δ * (2 * (1 / 2 - s) ^ (2 - 1) * -1) = -4 * δ * (1 / 2 - s) by ring)
    exact (hd0.smul_const (basisVec 0)).add (hd1.smul_const (basisVec 1))
  have heq₂ := eqOn_globalSolution_of_hasDerivAt (by fun_prop) hderiv₂ ⟨by norm_num, le_rfl⟩
  rw [show γ₂ 0 = (1 / 2 : ℝ) • basisVec 0 + (-1 - a - δ / 2) • basisVec 1 from
      ext_fin2 (by simp [γ₂]) (by simp [γ₂]; ring),
    show γ₂ (1 / 2) = (-1 - a - δ) • basisVec 1 from
      ext_fin2 (by simp [γ₂]) (by simp [γ₂])] at heq₂
  have hsplit := ODE.globalSolution_add (singleTrajField δ) (lipschitzWith_singleTrajField δ)
    (basisVec 0 + (-1 - a) • basisVec 1) (1 / 2) (1 / 2)
  norm_num at hsplit
  rw [hsplit, ← heq₁, ← heq₂]

/-- Starting at `(0, -1 - a)` with `1 ≤ a`, the solution of `singleTrajField δ` traces the left
semicircle around `zLeft = (0, -1)` and reaches `(0, -1 + a)` at time `π a`. -/
lemma singleTraj_segment_left (δ : ℝ) {a : ℝ} (ha : 1 ≤ a) :
    ODE.globalSolution (singleTrajField δ) (lipschitzWith_singleTrajField δ)
      ((-1 - a) • basisVec 1) (Real.pi * a) = (-1 + a) • basisVec 1 := by
  have ha_pos : 0 < a := by linarith
  have hderiv : ∀ s ∈ Set.Ico (0 : ℝ) (Real.pi * a),
      HasDerivAt (semiCurve 0 (-1) a) (singleTrajField δ (semiCurve 0 (-1) a s)) s := fun s hs ↦ by
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi
      (div_nonneg hs.1 ha_pos.le) ((div_le_iff₀ ha_pos).mpr hs.2.le)
    rw [singleTrajField_of_le_zero δ (by simp [semiCurve]; nlinarith),
      show semiCurve 0 (-1) a s - zLeft =
          ((-1) * a * Real.sin (s / a)) • basisVec 0 +
            ((-1) * a * Real.cos (s / a)) • basisVec 1 from
        ext_fin2 (by simp [semiCurve]) (by simp [semiCurve]),
      rot_semicircle_vec (by norm_num) ha]
    exact hasDerivAt_semiCurve 0 (-1) ha_pos
  have heq := eqOn_globalSolution_of_hasDerivAt (by unfold semiCurve; fun_prop)
    hderiv ⟨by positivity, le_rfl⟩
  have hdiv : Real.pi * a / a = Real.pi := mul_div_cancel_right₀ Real.pi ha_pos.ne'
  rw [show semiCurve 0 (-1) a 0 = (-1 - a) • basisVec 1 from
      ext_fin2 (by simp [semiCurve]) (by simp [semiCurve]; ring),
    show semiCurve 0 (-1) a (Real.pi * a) = (-1 + a) • basisVec 1 from
      ext_fin2 (by simp [semiCurve, hdiv]) (by simp [semiCurve, hdiv])] at heq
  exact heq.symm

/-- Starting at `(0, -1 + a)` with `0 ≤ δ` and `1 ≤ a`, one full round of duration
`2 + π (2 a + δ)` brings the global solution of `singleTrajField δ` to `(0, -1 + a + δ)`. -/
lemma singleTraj_one_round {δ a : ℝ} (hδ : 0 ≤ δ) (ha : 1 ≤ a) :
    ODE.globalSolution (singleTrajField δ) (lipschitzWith_singleTrajField δ)
      ((-1 + a) • basisVec 1) (2 + Real.pi * (2 * a + δ)) = (-1 + a + δ) • basisVec 1 := by
  rw [show 2 + Real.pi * (2 * a + δ) = ((1 + Real.pi * a) + 1) + Real.pi * (a + δ) by ring,
    ODE.globalSolution_add, ODE.globalSolution_add, ODE.globalSolution_add]
  have htop := singleTraj_segment_top δ ha ⟨zero_le_one, le_rfl⟩; rw [one_smul] at htop
  rw [htop, singleTraj_segment_right δ ha, singleTraj_segment_bottom hδ ha,
    show (-1 - a - δ) • basisVec (1 : Fin 2) = (-1 - (a + δ)) • basisVec 1 by congr 1; ring,
    singleTraj_segment_left δ (by linarith)]
  congr 1; ring

private lemma singleTraj_at_roundTime_zero {K : ℕ} (hK : 0 < K) (k : ℕ) :
    ODE.globalSolution (singleTrajField (1 / (K : ℝ)))
        (lipschitzWith_singleTrajField (1 / (K : ℝ))) 0 (roundTime K k) =
      ((k : ℝ) / (K : ℝ)) • basisVec 1 := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  induction k with
  | zero => rw [roundTime_zero, ODE.globalSolution_zero]; simp
  | succ k ih =>
    rw [roundTime_succ, ODE.globalSolution_add, ih]
    let a : ℝ := 1 + (k : ℝ) / (K : ℝ)
    have hinit : ((k : ℝ) / (K : ℝ)) • basisVec (1 : Fin 2) = (-1 + a) • basisVec 1 := by
      congr 1; dsimp [a]; ring
    have hstep : 2 + Real.pi * (2 + (k : ℝ) / K + ((k + 1 : ℕ) : ℝ) / K) =
        2 + Real.pi * (2 * a + 1 / (K : ℝ)) := by
      dsimp [a]; push_cast; field_simp [hKne]; ring
    rw [hinit, hstep, singleTraj_one_round (by positivity) (le_add_of_nonneg_right (by positivity))]
    congr 1; change -1 + (1 + (k : ℝ) / (K : ℝ)) + 1 / (K : ℝ) = ((k + 1 : ℕ) : ℝ) / (K : ℝ)
    push_cast; field_simp [hKne]; ring

/-- For `0 < K` and `δ = 1 / K`, the global solution of `singleTrajField (1 / K)` starting at `0`
satisfies `u(s_k + t) = (t, k / K)` for every `k ≤ K` and `t ∈ [0, 1]`, with total elapsed time
`s_K + 1 = 1 + (2 + 3 π) K`. -/
theorem singleTraj_at_roundTime {K : ℕ} (hK : 0 < K) :
    (∀ k ≤ K, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ODE.globalSolution (singleTrajField (1 / (K : ℝ)))
          (lipschitzWith_singleTrajField (1 / (K : ℝ))) 0 (roundTime K k + t) =
        t • basisVec 0 + ((k : ℝ) / (K : ℝ)) • basisVec 1) ∧
      roundTime K K + 1 = 1 + (2 + 3 * Real.pi) * (K : ℝ) := by
  refine ⟨fun k _ t ht ↦ ?_, roundTime_self_add_one hK⟩
  rw [ODE.globalSolution_add, singleTraj_at_roundTime_zero hK k]
  let a : ℝ := 1 + (k : ℝ) / (K : ℝ)
  have hinit : ((k : ℝ) / (K : ℝ)) • basisVec (1 : Fin 2) = (-1 + a) • basisVec 1 := by
    congr 1; dsimp [a]; ring
  rw [hinit, singleTraj_segment_top _ (le_add_of_nonneg_right (by positivity)) ht, ← hinit]

/-- Any solution `u` of `u'(t) = singleTrajField (1 / K) (u t)` on `[0, 1 + (2 + 3 π) K]` with
`u 0 = 0` satisfies `u(s_k + t) = (t, k / K)` for all `k ≤ K` and `t ∈ [0, 1]`. -/
theorem ode_solution_at_roundTime {K : ℕ} (hK : 0 < K) {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu_cont : ContinuousOn u (Set.Icc 0 (1 + (2 + 3 * Real.pi) * (K : ℝ))))
    (hu_deriv : ∀ t ∈ Set.Ico 0 (1 + (2 + 3 * Real.pi) * (K : ℝ)),
      HasDerivWithinAt u (singleTrajField (1 / (K : ℝ)) (u t)) (Set.Ici t) t)
    (hu0 : u 0 = 0) {k : ℕ} (hk : k ≤ K) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    u (roundTime K k + t) = t • basisVec 0 + ((k : ℝ) / (K : ℝ)) • basisVec 1 := by
  have heq : Set.EqOn u (ODE.globalSolution (singleTrajField (1 / (K : ℝ)))
      (lipschitzWith_singleTrajField (1 / (K : ℝ))) 0)
      (Set.Icc 0 (1 + (2 + 3 * Real.pi) * (K : ℝ))) :=
    ODE_solution_unique (fun _ ↦ lipschitzWith_singleTrajField _) hu_cont hu_deriv
      (ODE.continuous_globalSolution_apply _ _ _).continuousOn
      (fun s _ ↦ (ODE.hasDerivAt_globalSolution _ _ _ s).hasDerivWithinAt)
      (hu0.trans (ODE.globalSolution_zero _ _ _).symm)
  rw [heq ⟨add_nonneg (roundTime_nonneg K k) ht.1,
    (add_le_add (roundTime_mono K hk) ht.2).trans_eq (roundTime_self_add_one hK)⟩]
  exact (singleTraj_at_roundTime hK).1 k hk t ht

/-! ### Single-trajectory grid existence and pigeonhole cardinality obstruction -/

/-- No `K`-element family of sample times `s : Fin K → ℝ` along any curve `u : ℝ → ℝ^2` can have
range equal to the `(K + 1)`-point vertical grid `{(0, k / K) : k ≤ K}` for `0 < K`. -/
theorem not_exists_fin_K_range_eq_grid_succ {K : ℕ} (hK : 0 < K)
    (u : ℝ → EuclideanSpace ℝ (Fin 2)) :
    ¬ ∃ s : Fin K → ℝ, Set.range (fun j ↦ u (s j)) =
      {p : EuclideanSpace ℝ (Fin 2) | ∃ k ≤ K, p = ((k : ℝ) / (K : ℝ)) • basisVec 1} := by
  classical
  rintro ⟨s, hs⟩
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  let g : Fin (K + 1) → E2 := fun k ↦ ((k.1 : ℝ) / (K : ℝ)) • basisVec 1
  have hg_inj : Function.Injective g := fun k₁ k₂ hk ↦ by
    have h1 := congrArg (fun v : E2 ↦ v.ofLp 1) hk
    simp only [g, PiLp.smul_apply, basisVec_ofLp, ↓reduceIte, smul_eq_mul, mul_one] at h1
    exact Fin.ext (Nat.cast_injective ((div_left_inj₀ hKne).mp h1))
  let A : Finset E2 := Finset.univ.image (fun j : Fin K ↦ u (s j))
  let B : Finset E2 := Finset.univ.image g
  have hAB : A = B := by
    apply Finset.coe_inj.mp; simp only [A, B, Finset.coe_image, Finset.coe_univ, Set.image_univ, hs]
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_range, g]
    exact ⟨fun ⟨k, hk, hp⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le hk⟩, hp.symm⟩,
      fun ⟨⟨k, hk⟩, hp⟩ ↦ ⟨k, Nat.lt_succ_iff.mp hk, hp.symm⟩⟩
  have hcardA : A.card ≤ K := by
    simpa [A] using Finset.card_image_le (f := fun j : Fin K ↦ u (s j)) (s := Finset.univ)
  have hcardB : B.card = K + 1 := by simpa [B] using Finset.card_image_of_injective .univ hg_inj
  rw [hAB, hcardB] at hcardA; omega

/-- Single-trajectory grid existence for `δ ∈ (0, 1 / 2]` and `K = ⌈1 / δ⌉₊`: there exists an
autonomous vector field `f : ℝ^2 → ℝ^2` with global ODE solution `u : ℝ → ℝ^2` starting at `u 0 = 0`
such that `f = basisVec 0` on `unitCube 2`, `f ∈ Σ^{2 → 2}(1; 2, 5)`, and within time
`T ≤ (3 + 6 π) δ⁻¹` a `(K + 1)`-tuple of times in `[0, T]` visits the full vertical grid
`{(0, k / K) : k ≤ K}`. -/
theorem exists_single_trajectory_grid {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    let K : ℕ := ⌈1 / δ⌉₊
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (u : ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ t, HasDerivAt u (f (u t)) t) ∧ u 0 = 0 ∧
      (∀ x ∈ unitCube 2, f x = basisVec 0) ∧
      f ∈ odeSmoothClass 2 1 (fun k ↦ if k = 0 then 2 else 5) 5 ∧
      ∃ T > 0, T ≤ (3 + 6 * Real.pi) * δ⁻¹ ∧
        ∃ s : Fin (K + 1) → ℝ, (∀ j, s j ∈ Set.Icc 0 T) ∧
          Set.range (fun j ↦ u (s j)) =
            {p : EuclideanSpace ℝ (Fin 2) | ∃ k ≤ K, p = ((k : ℝ) / (K : ℝ)) • basisVec 1} := by
  dsimp only
  let K : ℕ := ⌈1 / δ⌉₊
  have h2_le_inv : 2 ≤ 1 / δ := by linarith [one_div_le_one_div_of_le hδ.1 hδ.2]
  have h2_le_K_real : (2 : ℝ) ≤ (K : ℝ) := h2_le_inv.trans (Nat.le_ceil (1 / δ))
  have h2_le_K : 2 ≤ K := by exact_mod_cast h2_le_K_real
  have hK_pos : 0 < K := by omega
  have hδK_mem : 1 / (K : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
    ⟨by positivity, (one_div_le_one_div (by positivity) zero_lt_two).mpr h2_le_K_real⟩
  let f := singleTrajField (1 / (K : ℝ))
  let u := ODE.globalSolution f (lipschitzWith_singleTrajField (1 / (K : ℝ))) 0
  let T : ℝ := 1 + (2 + 3 * Real.pi) * (K : ℝ)
  have hK_lt : (K : ℝ) < δ⁻¹ + 1 := by
    simpa [K, one_div] using Nat.ceil_lt_add_one (inv_nonneg.mpr hδ.1.le)
  have hK_le : (K : ℝ) ≤ (3 / 2) * δ⁻¹ := by
    linarith [show 2 ≤ δ⁻¹ by simpa [one_div] using h2_le_inv]
  have hT_le : T ≤ (3 + 6 * Real.pi) * δ⁻¹ := by
    dsimp [T]; have hpi := Real.pi_gt_three; have hdinv := inv_pos.mpr hδ.1
    nlinarith [mul_le_mul_of_nonneg_left hK_le (by positivity : 0 ≤ 2 + 3 * Real.pi)]
  refine ⟨f, u, ODE.hasDerivAt_globalSolution _ _ 0, ODE.globalSolution_zero _ _ 0,
    fun x hx ↦ singleTrajField_apply_of_mem_unitCube hx,
    singleTrajField_mem_odeSmoothClass hδK_mem, T, by dsimp [T]; positivity, hT_le,
    fun j ↦ roundTime K j.1, fun j ↦ ⟨roundTime_nonneg K j.1,
      (roundTime_mono K (Nat.lt_succ_iff.mp j.2)).trans
        ((le_add_of_nonneg_right zero_le_one).trans_eq (roundTime_self_add_one hK_pos))⟩, ?_⟩
  ext p; simp only [Set.mem_range, Set.mem_ofPred_eq]
  have hat : ∀ k ≤ K, u (roundTime K k) = ((k : ℝ) / (K : ℝ)) • basisVec 1 := fun k hk ↦ by
    simpa [u, f] using (singleTraj_at_roundTime hK_pos).1 k hk 0 ⟨le_rfl, zero_le_one⟩
  exact ⟨fun ⟨j, hj⟩ ↦
      ⟨j.1, Nat.lt_succ_iff.mp j.2, hj.symm.trans (hat j.1 (Nat.lt_succ_iff.mp j.2))⟩,
    fun ⟨k, hk, hp⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le hk⟩, (hat k hk).trans hp.symm⟩⟩

/-- `K`-point corollary of `exists_single_trajectory_grid`: restricting to the first `K` round times
yields `s : Fin K → ℝ` in `[0, T]` with range equal to the `K`-point vertical grid
`{(0, k / K) : k < K}`. -/
theorem exists_single_trajectory_grid_fin {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    let K : ℕ := ⌈1 / δ⌉₊
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (u : ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ t, HasDerivAt u (f (u t)) t) ∧ u 0 = 0 ∧
      (∀ x ∈ unitCube 2, f x = basisVec 0) ∧
      f ∈ odeSmoothClass 2 1 (fun k ↦ if k = 0 then 2 else 5) 5 ∧
      ∃ T > 0, T ≤ (3 + 6 * Real.pi) * δ⁻¹ ∧
        ∃ s : Fin K → ℝ, (∀ j, s j ∈ Set.Icc 0 T) ∧
          Set.range (fun j ↦ u (s j)) =
            {p : EuclideanSpace ℝ (Fin 2) | ∃ k < K, p = ((k : ℝ) / (K : ℝ)) • basisVec 1} := by
  dsimp only
  let K : ℕ := ⌈1 / δ⌉₊
  obtain ⟨f, u, hderiv, hu0, hcube, hsmooth, T, hT_pos, hT_le, s, hs_mem, hs_range⟩ :=
    exists_single_trajectory_grid hδ
  have hat_all : ∀ k ≤ K, ∃ j : Fin (K + 1), u (s j) = ((k : ℝ) / (K : ℝ)) • basisVec 1 := by
    intro k hk; change ((k : ℝ) / (K : ℝ)) • basisVec 1 ∈ Set.range (fun j ↦ u (s j))
    rw [hs_range]; exact ⟨k, hk, rfl⟩
  choose idx hidx using fun j : Fin K ↦ hat_all j.1 j.2.le
  refine ⟨f, u, hderiv, hu0, hcube, hsmooth, T, hT_pos, hT_le,
    fun j ↦ s (idx j), fun j ↦ hs_mem (idx j), ?_⟩
  ext p; simp only [Set.mem_range, Set.mem_ofPred_eq]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.1, j.2, hj.symm.trans (hidx j)⟩,
    fun ⟨k, hk, hp⟩ ↦ ⟨⟨k, hk⟩, (hidx ⟨k, hk⟩).trans hp.symm⟩⟩

end

end Papers.arxiv_2407_14993

end
