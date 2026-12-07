module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esten Nicolai Wøien, Markus Grasmair, "A
   PDE-based Method for Shape Registration", arXiv:2103.16537, https://arxiv.org/abs/2103.16537.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16537.Defs
public import Papers.arxiv_2103_16537.SRVTPreShape
public import Papers.arxiv_2103_16537.SRVTShapeSpace
public import Papers.arxiv_2103_16537.OptimalReparamChainRule
public import Papers.arxiv_2103_16537.OptimalReparamExistence
public import Papers.arxiv_2103_16537.ValueFunctionProperties
public import Papers.arxiv_2103_16537.SchemeFrameworkCore

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Backtracking, Geodesic Bounds, and SRVT Finite Differences

Formalisation of Section 6 (`chapters/backtracking.tex`: backtracking algorithm and discrete
geodesics) and Section 7.4 (`chapters/experiments.tex`: unit-sphere geodesic bounds, erratum
counterexamples, and sharp repairs) for `arXiv:2103.16537` under standard Lean axioms. Backward
finite-difference SRVT approximation (`Appendix A`) is separated into `FDApprox`.

## Main declarations

* Backtracking: `cellIdx`, `cellExitIdx`, `rayExitLeft`, `rayExitBot`, `rayExitTime`,
  `backtrackDir`, `backtrackStep`, `rayExitLeft_rayExitBot_comparable`, `backtrackStep_props`,
  `backtrackSeq`, `backtrackCount`, `backtrackSeq_hits_zero_le_two_mul`, `pwlPath`,
  `backtrackNodes`, `backtrackPath`, `isAdmissiblePathTo_backtrackPath`.
* Discrete geodesics: `discreteSrvtPt`, `canonicalStepSize`, `discreteObjective`,
  `discreteGeodesicPt`, `discreteInvSrvt`, `sum_canonicalStepSize`,
  `canonicalStepSize_pos_backtrackNodes`, `discreteObjective_eq_sum_sqrt`,
  `discreteObjective_dt_independent`, `discreteInvSrvt_eq_sum_sqrt_dt`,
  `discreteInvSrvt_dt_independent`.
* Section 7.4 & erratum: `arccos_inner_le_half_pi_mul_norm`, `arccos_inner_le_pi_mul_norm`,
  `l2Norm01`, `l2_arccos_inner_le_half_pi_mul_l2Norm01`, `l2_arccos_inner_le_pi_mul_l2Norm01`,
  `shapeDistCurves_invSrvt_le_pi_mul_l2Norm01`, `linear_geodesic_max_l2_eq`,
  `slerpWeight_add_le_inv_cos`, `slerp_geodesic_l2_bound`,
  `experiments_geodesic_max_equality_false`, `experiments_geodesic_arccos_bound_false`.
* Errata (`chapters/experiments.tex`): `experiments_geodesic_max_equality_false` and
  `experiments_geodesic_arccos_bound_false` refute the claimed slerp bounds; sharp repairs are
  `linear_geodesic_max_l2_eq` and `slerp_geodesic_l2_bound`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_16537

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

private lemma zero_mem_u01 : (0 : ℝ) ∈ unitInterval01 := by simp

private lemma uIcc_01 : uIcc (0 : ℝ) 1 = unitInterval01 := by
  rw [unitInterval01_def, uIcc_of_le zero_le_one]

/-! ### Section 1: Backtracking Algorithm -/

/-- Lower cell index $i = \lceil z N \rceil - 1$ placing $z \in (x_i, x_{i+1}]$ for
$z \in (0, 1]$. -/
def cellIdx (N : ℕ) (z : ℝ) : ℕ := Nat.ceil (z * (N : ℝ)) - 1

/-- Definitional unfolding of `cellIdx`. -/
theorem cellIdx_def : cellIdx = fun (N : ℕ) (z : ℝ) ↦ Nat.ceil (z * (N : ℝ)) - 1 := by rfl

@[simp] theorem cellIdx_apply (N : ℕ) (z : ℝ) : cellIdx N z = Nat.ceil (z * (N : ℝ)) - 1 := by rfl

/-- Upper cell index $\lceil z N \rceil$ bounding $z$ in $[0, 1]$ by $N$. -/
def cellExitIdx (N : ℕ) (z : ℝ) : ℕ := Nat.ceil (z * (N : ℝ))

/-- Definitional unfolding of `cellExitIdx`. -/
theorem cellExitIdx_def : cellExitIdx = fun (N : ℕ) (z : ℝ) ↦ Nat.ceil (z * (N : ℝ)) := by rfl

@[simp] theorem cellExitIdx_apply (N : ℕ) (z : ℝ) :
    cellExitIdx N z = Nat.ceil (z * (N : ℝ)) := by rfl

theorem cellExitIdx_zero (N : ℕ) : cellExitIdx N 0 = 0 := by simp
theorem cellExitIdx_one (N : ℕ) : cellExitIdx N 1 = N := by simp [Nat.ceil_natCast]
theorem cellIdx_zero (N : ℕ) : cellIdx N 0 = 0 := by simp

theorem cellExitIdx_eq_zero_iff {N : ℕ} (hN : 1 ≤ N) {z : ℝ} (hz : 0 ≤ z) :
    cellExitIdx N z = 0 ↔ z = 0 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [cellExitIdx_apply, Nat.ceil_eq_zero]
  exact ⟨fun h ↦ le_antisymm (nonpos_of_mul_nonpos_left h hNpos) hz, fun h ↦ by simp [h]⟩

theorem cellExitIdx_mono (N : ℕ) {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    cellExitIdx N z₁ ≤ cellExitIdx N z₂ :=
  Nat.ceil_mono (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg N))

theorem cellExitIdx_le_of_le_one (N : ℕ) {z : ℝ} (hz : z ≤ 1) : cellExitIdx N z ≤ N := by
  rw [cellExitIdx_apply, Nat.ceil_le]; simpa using mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg N)

theorem cellExitIdx_mul_gridStep {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    cellExitIdx N ((k : ℝ) * gridStep N) = k := by
  rw [cellExitIdx_apply, mul_assoc, mul_comm (gridStep N) _, mul_gridStep_self hN, mul_one,
    Nat.ceil_natCast]

private lemma cellIdx_bounds {N : ℕ} (hN : 1 ≤ N) {z : ℝ} (hz0 : 0 < z) :
    (cellIdx N z : ℝ) * gridStep N < z ∧ 0 ≤ (cellIdx N z : ℝ) * gridStep N ∧
      cellExitIdx N ((cellIdx N z : ℝ) * gridStep N) < cellExitIdx N z := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpos_m : 1 ≤ Nat.ceil (z * (N : ℝ)) := Nat.ceil_pos.mpr (mul_pos hz0 hNpos)
  have hlt_mul : (cellIdx N z : ℝ) < z * (N : ℝ) := by rw [cellIdx_apply, ← Nat.lt_ceil]; omega
  refine ⟨(mul_lt_mul_of_pos_right hlt_mul (gridStep_pos hN)).trans_eq
      (by rw [mul_assoc, mul_gridStep_self hN, mul_one]),
    mul_nonneg (Nat.cast_nonneg _) (gridStep_pos hN).le, ?_⟩
  rw [cellExitIdx_mul_gridStep hN, cellExitIdx_apply, cellIdx_apply]; omega

/-- Intersection of the backward ray $t \mapsto x - t \alpha$ with the vertical cell face
$x_0 = x_i$. -/
def rayExitLeft (x : EuclideanSpace ℝ (Fin 2)) (xi : ℝ) (α : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 xi (x 1 - (x 0 - xi) * α 1 / α 0)

/-- Definitional unfolding of `rayExitLeft`. -/
theorem rayExitLeft_def (x : EuclideanSpace ℝ (Fin 2)) (xi : ℝ) (α : EuclideanSpace ℝ (Fin 2)) :
    rayExitLeft x xi α = vec2 xi (x 1 - (x 0 - xi) * α 1 / α 0) := by rfl

@[simp] theorem rayExitLeft_zero_apply (x : EuclideanSpace ℝ (Fin 2)) (xi : ℝ)
    (α : EuclideanSpace ℝ (Fin 2)) : rayExitLeft x xi α 0 = xi := by simp [rayExitLeft_def]

@[simp] theorem rayExitLeft_one_apply (x : EuclideanSpace ℝ (Fin 2)) (xi : ℝ)
    (α : EuclideanSpace ℝ (Fin 2)) :
    rayExitLeft x xi α 1 = x 1 - (x 0 - xi) * α 1 / α 0 := by simp [rayExitLeft_def]

/-- Intersection of the backward ray $t \mapsto x - t \alpha$ with the horizontal cell face
$x_1 = x^j$. -/
def rayExitBot (x : EuclideanSpace ℝ (Fin 2)) (xj : ℝ) (α : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 (x 0 - (x 1 - xj) * α 0 / α 1) xj

/-- Definitional unfolding of `rayExitBot`. -/
theorem rayExitBot_def (x : EuclideanSpace ℝ (Fin 2)) (xj : ℝ) (α : EuclideanSpace ℝ (Fin 2)) :
    rayExitBot x xj α = vec2 (x 0 - (x 1 - xj) * α 0 / α 1) xj := by rfl

@[simp] theorem rayExitBot_zero_apply (x : EuclideanSpace ℝ (Fin 2)) (xj : ℝ)
    (α : EuclideanSpace ℝ (Fin 2)) :
    rayExitBot x xj α 0 = x 0 - (x 1 - xj) * α 0 / α 1 := by simp [rayExitBot_def]

@[simp] theorem rayExitBot_one_apply (x : EuclideanSpace ℝ (Fin 2)) (xj : ℝ)
    (α : EuclideanSpace ℝ (Fin 2)) : rayExitBot x xj α 1 = xj := by simp [rayExitBot_def]

/-- Travel parameter $t_{\mathrm{exit}} \ge 0$ until the ray $t \mapsto x - t \alpha$ hits the
left or bottom boundary of the grid cell containing $x$. -/
def rayExitTime (N : ℕ) (x α : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let xi := (cellIdx N (x 0) : ℝ) * gridStep N
  let xj := (cellIdx N (x 1) : ℝ) * gridStep N
  if 0 < α 0 then
    if 0 < α 1 then min ((x 0 - xi) / α 0) ((x 1 - xj) / α 1) else (x 0 - xi) / α 0
  else if 0 < α 1 then (x 1 - xj) / α 1 else 0

/-- Definitional unfolding of `rayExitTime`. -/
theorem rayExitTime_def (N : ℕ) (x α : EuclideanSpace ℝ (Fin 2)) :
    rayExitTime N x α =
      let xi := (cellIdx N (x 0) : ℝ) * gridStep N
      let xj := (cellIdx N (x 1) : ℝ) * gridStep N
      if 0 < α 0 then
        if 0 < α 1 then min ((x 0 - xi) / α 0) ((x 1 - xj) / α 1) else (x 0 - xi) / α 0
      else if 0 < α 1 then (x 1 - xj) / α 1 else 0 := by rfl

/-- Backtracking direction at $x$, enforcing the boundary convention $(1, 0)$ when $x_1 = 0$ and
$(0, 1)$ when $x_0 = 0$. -/
def backtrackDir (αFn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if x 1 = 0 then vec2 1 0 else if x 0 = 0 then vec2 0 1 else αFn x

/-- Definitional unfolding of `backtrackDir`. -/
theorem backtrackDir_def (αFn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    backtrackDir αFn x =
      if x 1 = 0 then vec2 1 0 else if x 0 = 0 then vec2 0 1 else αFn x := by rfl

/-- Single cell-exit backtracking step from $x$ toward $0$. -/
def backtrackStep (N : ℕ) (αFn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if x = 0 then 0 else let α := backtrackDir αFn x; x - rayExitTime N x α • α

/-- Definitional unfolding of `backtrackStep`. -/
theorem backtrackStep_def (N : ℕ) (αFn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    backtrackStep N αFn x =
      if x = 0 then 0 else let α := backtrackDir αFn x; x - rayExitTime N x α • α := by rfl

@[simp] theorem backtrackStep_zero (N : ℕ)
    (αFn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    backtrackStep N αFn 0 = 0 := by simp [backtrackStep_def]

/-- When $\alpha_1 > 0$ and $\alpha_2 > 0$, `rayExitLeft` and `rayExitBot` are comparable under
`CoordLe`, and the ray exit point coincides with their coordinatewise maximum. -/
theorem rayExitLeft_rayExitBot_comparable {x α : EuclideanSpace ℝ (Fin 2)} {xi xj : ℝ}
    (hα0 : 0 < α 0) (hα1 : 0 < α 1) :
    let pL := rayExitLeft x xi α; let pB := rayExitBot x xj α
    (CoordLe pB pL ∨ CoordLe pL pB) ∧
      x - min ((x 0 - xi) / α 0) ((x 1 - xj) / α 1) • α =
        vec2 (max (pL 0) (pB 0)) (max (pL 1) (pB 1)) := by
  intro pL pB; let t₁ := (x 0 - xi) / α 0; let t₂ := (x 1 - xj) / α 1
  have hpL0 : pL 0 = x 0 - t₁ * α 0 := by simp [pL, t₁]; field_simp [hα0.ne']; ring
  have hpL1 : pL 1 = x 1 - t₁ * α 1 := by simp [pL, t₁]; ring
  have hpB0 : pB 0 = x 0 - t₂ * α 0 := by simp [pB, t₂]; ring
  have hpB1 : pB 1 = x 1 - t₂ * α 1 := by simp [pB, t₂]; field_simp [hα1.ne']; ring
  rcases le_total t₁ t₂ with h12 | h21
  · have h0 : pB 0 ≤ pL 0 := by linarith [hpB0, hpL0, mul_le_mul_of_nonneg_right h12 hα0.le]
    have h1 : pB 1 ≤ pL 1 := by linarith [hpB1, hpL1, mul_le_mul_of_nonneg_right h12 hα1.le]
    refine ⟨Or.inl (coordLe_iff.mpr ⟨h0, h1⟩), ?_⟩
    rw [min_eq_left h12, max_eq_left h0, max_eq_left h1]
    ext i; fin_cases i <;> simp [hpL0, hpL1]
  · have h0 : pL 0 ≤ pB 0 := by linarith [hpL0, hpB0, mul_le_mul_of_nonneg_right h21 hα0.le]
    have h1 : pL 1 ≤ pB 1 := by linarith [hpL1, hpB1, mul_le_mul_of_nonneg_right h21 hα1.le]
    refine ⟨Or.inr (coordLe_iff.mpr ⟨h0, h1⟩), ?_⟩
    rw [min_eq_right h21, max_eq_right h0, max_eq_right h1]
    ext i; fin_cases i <;> simp [hpB0, hpB1]

private lemma backtrack_step_goal {N : ℕ} {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01)
    (h0l : 0 ≤ y 0) (h0u : y 0 ≤ x 0) (h1l : 0 ≤ y 1) (h1u : y 1 ≤ x 1)
    (hdec : cellExitIdx N (y 0) + cellExitIdx N (y 1) <
      cellExitIdx N (x 0) + cellExitIdx N (x 1)) :
    y ∈ box01 ∧ CoordLe y x ∧ y ≠ x ∧
      cellExitIdx N (y 0) + cellExitIdx N (y 1) <
        cellExitIdx N (x 0) + cellExitIdx N (x 1) := by
  have hxb := mem_box01_iff.mp hx
  exact ⟨mem_box01_iff.mpr ⟨⟨h0l, h0u.trans hxb.1.2⟩, ⟨h1l, h1u.trans hxb.2.2⟩⟩,
    coordLe_iff.mpr ⟨h0u, h1u⟩, fun h ↦ by rw [h] at hdec; exact lt_irrefl _ hdec, hdec⟩

private lemma backtrack_step_horiz {N : ℕ} (hN : 1 ≤ N) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ box01) (hx0 : 0 < x 0)
    (hy0 : y 0 = (cellIdx N (x 0) : ℝ) * gridStep N) (hy1 : y 1 = x 1) :
    y ∈ box01 ∧ CoordLe y x ∧ y ≠ x ∧
      cellExitIdx N (y 0) + cellExitIdx N (y 1) <
        cellExitIdx N (x 0) + cellExitIdx N (x 1) := by
  rcases cellIdx_bounds hN hx0 with ⟨hlt, hnn, hdec⟩; have hxb := mem_box01_iff.mp hx
  exact backtrack_step_goal hx (hy0 ▸ hnn) (hy0 ▸ hlt.le) (hy1 ▸ hxb.2.1) hy1.le
    (by rw [hy0, hy1]; exact Nat.add_lt_add_right hdec _)

private lemma backtrack_step_vert {N : ℕ} (hN : 1 ≤ N) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ box01) (hx1 : 0 < x 1)
    (hy0 : y 0 = x 0) (hy1 : y 1 = (cellIdx N (x 1) : ℝ) * gridStep N) :
    y ∈ box01 ∧ CoordLe y x ∧ y ≠ x ∧
      cellExitIdx N (y 0) + cellExitIdx N (y 1) <
        cellExitIdx N (x 0) + cellExitIdx N (x 1) := by
  rcases cellIdx_bounds hN hx1 with ⟨hlt, hnn, hdec⟩; have hxb := mem_box01_iff.mp hx
  exact backtrack_step_goal hx (hy0 ▸ hxb.1.1) hy0.le (hy1 ▸ hnn) (hy1 ▸ hlt.le)
    (by rw [hy0, hy1]; exact Nat.add_lt_add_left hdec _)

/-- For $x \in [0, 1]^2 \setminus \{0\}$, one backtracking step remains in $[0, 1]^2$, moves
coordinatewise downward, and strictly decreases the integer cell-exit index sum
`cellExitIdx N (y 0) + cellExitIdx N (y 1)`. -/
theorem backtrackStep_props {N : ℕ} (hN : 1 ≤ N)
    {αFn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01) (hx0 : x ≠ 0)
    (hα : x ∈ hjbDomain → αFn x ∈ nonnegQuadrant ∧ αFn x ≠ 0) :
    let y := backtrackStep N αFn x
    y ∈ box01 ∧ CoordLe y x ∧ y ≠ x ∧
      cellExitIdx N (y 0) + cellExitIdx N (y 1) <
        cellExitIdx N (x 0) + cellExitIdx N (x 1) := by
  intro y; have hxb := mem_box01_iff.mp hx
  let xi := (cellIdx N (x 0) : ℝ) * gridStep N; let xj := (cellIdx N (x 1) : ℝ) * gridStep N
  let α := backtrackDir αFn x
  have hy_eq : y = x - rayExitTime N x α • α := by
    dsimp only [y]; rw [backtrackStep_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx0]
  by_cases hx1 : x 1 = 0
  · have hx0_pos : 0 < x 0 := lt_of_le_of_ne hxb.1.1 fun h0 ↦
      hx0 (by ext i; fin_cases i <;> simp [h0.symm, hx1])
    have hα_eq : α = vec2 1 0 := by simp [α, backtrackDir_def, hx1]
    have ht_eq : rayExitTime N x α = x 0 - xi := by rw [rayExitTime_def, hα_eq]; simp [xi]
    exact backtrack_step_horiz hN hx hx0_pos
      (by rw [hy_eq, ht_eq, hα_eq]; simp [xi]) (by rw [hy_eq, ht_eq, hα_eq]; simp)
  · by_cases hx0_eq : x 0 = 0
    · have hx1_pos : 0 < x 1 := lt_of_le_of_ne hxb.2.1 (Ne.symm hx1)
      have hα_eq : α = vec2 0 1 := by simp [α, backtrackDir_def, hx1, hx0_eq]
      have ht_eq : rayExitTime N x α = x 1 - xj := by rw [rayExitTime_def, hα_eq]; simp [xj]
      exact backtrack_step_vert hN hx hx1_pos
        (by rw [hy_eq, ht_eq, hα_eq]; simp) (by rw [hy_eq, ht_eq, hα_eq]; simp [xj])
    · have hx0_pos : 0 < x 0 := lt_of_le_of_ne hxb.1.1 (Ne.symm hx0_eq)
      have hx1_pos : 0 < x 1 := lt_of_le_of_ne hxb.2.1 (Ne.symm hx1)
      rcases hα (mem_hjbDomain_iff.mpr ⟨⟨hx0_pos, hxb.1.2⟩, ⟨hx1_pos, hxb.2.2⟩⟩) with
        ⟨hα_nn, hα_nz⟩
      have hα_nn' := mem_nonnegQuadrant_iff.mp hα_nn
      have hα_eq : α = αFn x := by simp [α, backtrackDir_def, hx1, hx0_eq]
      rw [← hα_eq] at hα_nn' hα_nz
      by_cases h0 : 0 < α 0
      · by_cases h1 : 0 < α 1
        · rcases cellIdx_bounds hN hx0_pos with ⟨hlt0, hxi0, hdec0⟩
          rcases cellIdx_bounds hN hx1_pos with ⟨hlt1, hxj0, hdec1⟩
          let t₁ := (x 0 - xi) / α 0; let t₂ := (x 1 - xj) / α 1
          have ht_eq : rayExitTime N x α = min t₁ t₂ := by
            rw [rayExitTime_def, ite_eq_left_iff.mpr fun h ↦ absurd h0 h,
              ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
          have hyc : y 0 = x 0 - min t₁ t₂ * α 0 ∧ y 1 = x 1 - min t₁ t₂ * α 1 := by
            rw [hy_eq, ht_eq]; simp
          have ht0 : 0 ≤ min t₁ t₂ := le_min (div_nonneg (sub_nonneg.mpr hlt0.le) h0.le)
            (div_nonneg (sub_nonneg.mpr hlt1.le) h1.le)
          have h0u : y 0 ≤ x 0 := by linarith [hyc.1, mul_nonneg ht0 h0.le]
          have h1u : y 1 ≤ x 1 := by linarith [hyc.2, mul_nonneg ht0 h1.le]
          have h0l : xi ≤ y 0 := by
            have := mul_le_mul_of_nonneg_right (min_le_left t₁ t₂) h0.le
            linarith [hyc.1, div_mul_cancel₀ (x 0 - xi) h0.ne']
          have h1l : xj ≤ y 1 := by
            have := mul_le_mul_of_nonneg_right (min_le_right t₁ t₂) h1.le
            linarith [hyc.2, div_mul_cancel₀ (x 1 - xj) h1.ne']
          refine backtrack_step_goal hx (hxi0.trans h0l) h0u (hxj0.trans h1l) h1u ?_
          rcases le_total t₁ t₂ with h12 | h21
          · have hy0 : y 0 = xi := by
              rw [hyc.1, min_eq_left h12, div_mul_cancel₀ _ h0.ne', sub_sub_cancel]
            exact Nat.add_lt_add_of_lt_of_le (hy0 ▸ hdec0) (cellExitIdx_mono N h1u)
          · have hy1 : y 1 = xj := by
              rw [hyc.2, min_eq_right h21, div_mul_cancel₀ _ h1.ne', sub_sub_cancel]
            exact Nat.add_lt_add_of_le_of_lt (cellExitIdx_mono N h0u) (hy1 ▸ hdec1)
        · have hα1_eq : α 1 = 0 := le_antisymm (not_lt.mp h1) hα_nn'.2
          have ht_eq : rayExitTime N x α = (x 0 - xi) / α 0 := by
            rw [rayExitTime_def, ite_eq_left_iff.mpr fun h ↦ absurd h0 h,
              ite_eq_right_iff.mpr fun h ↦ absurd h h1]
          exact backtrack_step_horiz hN hx hx0_pos
            (by rw [hy_eq, ht_eq]; simp [xi, div_mul_cancel₀ _ h0.ne'])
            (by rw [hy_eq, ht_eq]; simp [hα1_eq])
      · have hα0_eq : α 0 = 0 := le_antisymm (not_lt.mp h0) hα_nn'.1
        have h1 : 0 < α 1 := lt_of_le_of_ne hα_nn'.2 fun h ↦
          hα_nz (by ext i; fin_cases i <;> simp [hα0_eq, h.symm])
        have ht_eq : rayExitTime N x α = (x 1 - xj) / α 1 := by
          rw [rayExitTime_def, ite_eq_right_iff.mpr fun h ↦ absurd h h0,
            ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
        exact backtrack_step_vert hN hx hx1_pos (by rw [hy_eq, ht_eq]; simp [hα0_eq])
          (by rw [hy_eq, ht_eq]; simp [xj, div_mul_cancel₀ _ h1.ne'])

/-- Backward sequence of grid-cell intersection points starting from $(1, 1)$. -/
def backtrackSeq (N : ℕ) (αFn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  Nat.rec (vec2 1 1) (fun _ prev ↦ backtrackStep N αFn prev) k

@[simp] theorem backtrackSeq_zero (N : ℕ)
    (αFn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    backtrackSeq N αFn 0 = vec2 1 1 := by rfl

@[simp] theorem backtrackSeq_succ (N : ℕ)
    (αFn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    backtrackSeq N αFn (k + 1) = backtrackStep N αFn (backtrackSeq N αFn k) := by rfl

/-- First step index $K \le 2N$ at which `backtrackSeq` reaches the origin $(0, 0)$. -/
def backtrackCount (N : ℕ) (αFn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℕ :=
  if h : ∃ k ≤ 2 * N, backtrackSeq N αFn k = 0 then Nat.find h else 2 * N

/-- Definitional unfolding of `backtrackCount`. -/
theorem backtrackCount_def (N : ℕ) (αFn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    backtrackCount N αFn =
      if h : ∃ k ≤ 2 * N, backtrackSeq N αFn k = 0 then Nat.find h else 2 * N := by rfl

private lemma backtrackSeq_box01_and_coordLe {N : ℕ} (hN : 1 ≤ N)
    {αFn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hα : ∀ x ∈ hjbDomain, αFn x ∈ nonnegQuadrant ∧ αFn x ≠ 0) (k : ℕ) :
    backtrackSeq N αFn k ∈ box01 ∧
      CoordLe (backtrackSeq N αFn (k + 1)) (backtrackSeq N αFn k) := by
  induction k with
  | zero =>
    have h0 : vec2 (1 : ℝ) 1 ∈ box01 := by simp [mem_box01_iff]
    exact ⟨h0, (backtrackStep_props hN h0
      (fun h ↦ by have := congrArg (fun v ↦ v 0) h; simp at this) (fun hd ↦ hα _ hd)).2.1⟩
  | succ k ih =>
    have hbox : backtrackSeq N αFn (k + 1) ∈ box01 := by
      by_cases hk : backtrackSeq N αFn k = 0
      · simp [backtrackSeq_succ, hk, mem_box01_iff]
      · exact (backtrackStep_props hN ih.1 hk (fun hd ↦ hα _ hd)).1
    refine ⟨hbox, ?_⟩
    by_cases hk1 : backtrackSeq N αFn (k + 1) = 0
    · rw [backtrackSeq_succ, hk1, backtrackStep_zero, coordLe_iff]; exact ⟨le_rfl, le_rfl⟩
    · exact (backtrackStep_props hN hbox hk1 (fun hd ↦ hα _ hd)).2.1

/-- The backtracking sequence remains in $[0, 1]^2$, decreases coordinatewise at each step, and
reaches the origin $(0, 0)$ in $K = \mathrm{backtrackCount}\,N\,\alpha_{\mathrm{Fn}} \in [1, 2N]$
steps. -/
theorem backtrackSeq_hits_zero_le_two_mul {N : ℕ} (hN : 1 ≤ N)
    {αFn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hα : ∀ x ∈ hjbDomain, αFn x ∈ nonnegQuadrant ∧ αFn x ≠ 0) :
    1 ≤ backtrackCount N αFn ∧ backtrackCount N αFn ≤ 2 * N ∧
      backtrackSeq N αFn (backtrackCount N αFn) = 0 ∧
      (∀ k < backtrackCount N αFn, backtrackSeq N αFn k ≠ 0) ∧
      (∀ k, backtrackSeq N αFn k ∈ box01 ∧
        CoordLe (backtrackSeq N αFn (k + 1)) (backtrackSeq N αFn k)) := by
  have hseq := fun k ↦ backtrackSeq_box01_and_coordLe hN hα k
  have hbound : ∀ k, (∀ m < k, backtrackSeq N αFn m ≠ 0) →
      cellExitIdx N (backtrackSeq N αFn k 0) +
        cellExitIdx N (backtrackSeq N αFn k 1) + k ≤ 2 * N := by
    intro k; induction k with
    | zero => intro _; simp [backtrackSeq_zero, two_mul]
    | succ k ih =>
      intro hne; have ihk := ih (fun m hm ↦ hne m (Nat.lt_succ_of_lt hm))
      have hdec := (backtrackStep_props hN (hseq k).1 (hne k (Nat.lt_succ_self k))
        (fun hd ↦ hα _ hd)).2.2.2
      rw [backtrackSeq_succ]; omega
  have hex : ∃ k ≤ 2 * N, backtrackSeq N αFn k = 0 := by
    by_contra hnone; push Not at hnone
    have h2N := hbound (2 * N) (fun m hm ↦ hnone m hm.le)
    have hxb := mem_box01_iff.mp (hseq (2 * N)).1
    have hc0 := (cellExitIdx_eq_zero_iff hN hxb.1.1).mp (by omega)
    have hc1 := (cellExitIdx_eq_zero_iff hN hxb.2.1).mp (by omega)
    exact hnone (2 * N) le_rfl (by ext i; fin_cases i <;> simp [hc0, hc1])
  have hcnt : backtrackCount N αFn = Nat.find hex := by rw [backtrackCount_def]; split_ifs; rfl
  have hspec := Nat.find_spec hex
  have hpos : 1 ≤ backtrackCount N αFn := Nat.pos_of_ne_zero fun h0 ↦ by
    simpa [← hcnt, h0] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hspec.2
  exact ⟨hpos, hcnt ▸ hspec.1, hcnt ▸ hspec.2, fun k hk hzk ↦
    Nat.find_min hex (hcnt ▸ hk) ⟨hk.le.trans (hcnt ▸ hspec.1), hzk⟩, hseq⟩

/-- Uniformly spaced piecewise-linear interpolation on $[0, 1]$ through $K + 1$ points
`pts 0, ..., pts K` with breakpoints $k / K$. -/
def pwlPath (K : ℕ) (pts : ℕ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  pts 0 + ∑ k ∈ Finset.range K,
    (max 0 (min ((K : ℝ) * s - (k : ℝ)) 1)) • (pts (k + 1) - pts k)

/-- Definitional unfolding of `pwlPath`. -/
theorem pwlPath_def (K : ℕ) (pts : ℕ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    pwlPath K pts s = pts 0 + ∑ k ∈ Finset.range K,
      (max 0 (min ((K : ℝ) * s - (k : ℝ)) 1)) • (pts (k + 1) - pts k) := by rfl

private lemma pwlPath_at_grid {K : ℕ} (hK : 1 ≤ K) (pts : ℕ → EuclideanSpace ℝ (Fin 2))
    {j : ℕ} (hj : j ≤ K) : pwlPath K pts ((j : ℝ) / (K : ℝ)) = pts j := by
  have hKpos : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have harg : ∀ k : ℕ, (K : ℝ) * ((j : ℝ) / (K : ℝ)) - (k : ℝ) = (j : ℝ) - (k : ℝ) := fun k ↦ by
    field_simp [hKpos]
  rw [pwlPath_def, show (∑ k ∈ Finset.range K,
      (max 0 (min ((K : ℝ) * ((j : ℝ) / (K : ℝ)) - (k : ℝ)) 1)) • (pts (k + 1) - pts k)) =
      ∑ k ∈ Finset.range j, (pts (k + 1) - pts k) from by
    rw [← Finset.sum_subset (Finset.range_mono hj)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hge1 : (1 : ℝ) ≤ (j : ℝ) - (k : ℝ) := by
        linarith [show (k : ℝ) + 1 ≤ j by exact_mod_cast Finset.mem_range.mp hk]
      rw [harg k, min_eq_right hge1, max_eq_right zero_le_one, one_smul]
    · intro k _ hkj
      have hle0 : (j : ℝ) - (k : ℝ) ≤ 0 :=
        sub_nonpos.mpr (by exact_mod_cast not_lt.mp (by simpa using hkj))
      rw [harg k, min_eq_left (hle0.trans zero_le_one), max_eq_left hle0, zero_smul],
    Finset.sum_range_sub (fun k ↦ pts k) j, add_sub_cancel]

private lemma isAdmissiblePathTo_pwlPath {K : ℕ} (hK : 1 ≤ K)
    {pts : ℕ → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (h0 : pts 0 = 0) (hx : pts K = x) (hmono : ∀ k < K, CoordLe (pts k) (pts (k + 1))) :
    IsAdmissiblePathTo 1 x (pwlPath K pts) := by
  have hKpos : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have hp0 : pwlPath K pts 0 = 0 := by
    simpa [zero_div, h0] using pwlPath_at_grid hK pts (Nat.zero_le K)
  have hp1 : pwlPath K pts 1 = x := by
    simpa [div_self hKpos, hx] using pwlPath_at_grid hK pts le_rfl
  have hramp : ∀ k : ℕ,
      LipschitzWith (K : ℝ≥0) (fun s : ℝ ↦ max 0 (min ((K : ℝ) * s - (k : ℝ)) 1)) := fun k ↦
    lipschitzWith_iff_dist_le_mul.mpr fun a b ↦ by
      have h1 : |max 0 (min ((K : ℝ) * a - k) 1) - max 0 (min ((K : ℝ) * b - k) 1)| ≤
          |min ((K : ℝ) * a - k) 1 - min ((K : ℝ) * b - k) 1| := by
        simpa [max_comm] using
          abs_max_sub_max_le_abs (min ((K : ℝ) * a - k) 1) (min ((K : ℝ) * b - k) 1) 0
      have h2 : |min ((K : ℝ) * a - k) 1 - min ((K : ℝ) * b - k) 1| ≤
          |(K : ℝ) * a - k - ((K : ℝ) * b - k)| := by
        simpa using abs_min_sub_min_le_max ((K : ℝ) * a - k) 1 ((K : ℝ) * b - k) 1
      have h3 : |(K : ℝ) * a - k - ((K : ℝ) * b - k)| = ((K : ℝ≥0) : ℝ) * dist a b := by
        rw [show (K : ℝ) * a - k - ((K : ℝ) * b - k) = (K : ℝ) * (a - b) by ring,
          abs_mul, abs_of_nonneg (Nat.cast_nonneg K), Real.dist_eq]; rfl
      rw [Real.dist_eq]; exact h1.trans (h2.trans_eq h3)
  have hval : ∀ (i : Fin 2) (s : ℝ), pwlPath K pts s i = pts 0 i + ∑ k ∈ Finset.range K,
      max 0 (min ((K : ℝ) * s - (k : ℝ)) 1) * (pts (k + 1) i - pts k i) := fun i s ↦ by
    simp [pwlPath_def]
  have hcoord_ac : ∀ i : Fin 2,
      AbsolutelyContinuousOnInterval (fun s ↦ pwlPath K pts s i) 0 1 := fun i ↦ by
    have hsum : ∀ S : Finset ℕ, ∃ C : ℝ≥0, LipschitzWith C (fun s : ℝ ↦
        ∑ k ∈ S, max 0 (min ((K : ℝ) * s - (k : ℝ)) 1) * (pts (k + 1) i - pts k i)) := by
      intro S; induction S using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert a s ha ih =>
        obtain ⟨Cs, hCs⟩ := ih
        have hCa : LipschitzWith (‖pts (a + 1) i - pts a i‖₊ * (K : ℝ≥0)) (fun s : ℝ ↦
            max 0 (min ((K : ℝ) * s - (a : ℝ)) 1) * (pts (a + 1) i - pts a i)) :=
          lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ by
            have hl := lipschitzWith_iff_dist_le_mul.mp (hramp a) u v
            rw [Real.dist_eq, ← sub_mul, abs_mul, mul_comm _ |pts (a + 1) i - pts a i|,
              ← Real.norm_eq_abs, ← Real.dist_eq]
            exact (mul_le_mul_of_nonneg_left hl (norm_nonneg _)).trans_eq (by simp [mul_assoc])
        exact ⟨_, by simpa [Finset.sum_insert ha] using hCa.add hCs⟩
    obtain ⟨C, hC⟩ := hsum (Finset.range K)
    exact (((LipschitzWith.const (pts 0 i)).add hC).lipschitzOnWith
      (s := uIcc 0 1)).absolutelyContinuousOnInterval.congr fun s _ ↦ (hval i s).symm
  have hcoord_mono : ∀ i : Fin 2, Monotone (fun s ↦ pwlPath K pts s i) := fun i a b hab ↦ by
    dsimp only; rw [hval i a, hval i b]
    refine add_le_add le_rfl (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
      (max_le_max_left 0 (min_le_min_right 1
        (sub_le_sub_right (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg K)) _))) ?_)
    have hm := coordLe_iff.mp (hmono k (Finset.mem_range.mp hk))
    fin_cases i <;> simp [sub_nonneg, hm]
  exact isAdmissiblePathTo_iff.mpr ⟨ac_of_ac_coords (hcoord_ac 0) (hcoord_ac 1), hp0, hp1,
    Filter.Eventually.of_forall fun s ↦
      ⟨(hcoord_mono 0).deriv_nonneg, (hcoord_mono 1).deriv_nonneg⟩⟩

/-- Forward-in-time backtracking node sequence from $(0, 0)$ to $(1, 1)$. -/
def backtrackNodes (N : ℕ) (αFn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  backtrackSeq N αFn (backtrackCount N αFn - k)

/-- Definitional unfolding of `backtrackNodes`. -/
theorem backtrackNodes_def (N : ℕ) (αFn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (k : ℕ) : backtrackNodes N αFn k = backtrackSeq N αFn (backtrackCount N αFn - k) := by rfl

/-- Piecewise-linear trajectory `backtrackPath` interpolating the reversed backtracking sequence
on $[0, 1]$. -/
def backtrackPath (N : ℕ) (αFn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    ℝ → EuclideanSpace ℝ (Fin 2) :=
  pwlPath (backtrackCount N αFn) (backtrackNodes N αFn)

/-- Definitional unfolding of `backtrackPath`. -/
theorem backtrackPath_def (N : ℕ) (αFn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    backtrackPath N αFn = pwlPath (backtrackCount N αFn) (backtrackNodes N αFn) := by rfl

/-- The reversed piecewise-linear backtracking trajectory `backtrackPath N αFn` is an admissible
path in $\mathcal{A}(1, (1, 1))$ interpolating all backtracking nodes. -/
theorem isAdmissiblePathTo_backtrackPath {N : ℕ} (hN : 1 ≤ N)
    {αFn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hα : ∀ x ∈ hjbDomain, αFn x ∈ nonnegQuadrant ∧ αFn x ≠ 0) :
    IsAdmissiblePathTo 1 (vec2 1 1) (backtrackPath N αFn) ∧
      ∀ j ≤ backtrackCount N αFn,
        backtrackPath N αFn ((j : ℝ) / (backtrackCount N αFn : ℝ)) =
          backtrackNodes N αFn j := by
  rcases backtrackSeq_hits_zero_le_two_mul hN hα with ⟨hK, _, heq0, _, hseq⟩
  have h0 : backtrackNodes N αFn 0 = 0 := by simpa [backtrackNodes_def] using heq0
  have hK1 : backtrackNodes N αFn (backtrackCount N αFn) = vec2 1 1 := by
    simp [backtrackNodes_def, backtrackSeq_zero]
  have hmono : ∀ k < backtrackCount N αFn,
      CoordLe (backtrackNodes N αFn k) (backtrackNodes N αFn (k + 1)) := fun k hk ↦ by
    rw [backtrackNodes_def, backtrackNodes_def,
      show backtrackCount N αFn - k = (backtrackCount N αFn - (k + 1)) + 1 by omega]
    exact (hseq (backtrackCount N αFn - (k + 1))).2
  rw [backtrackPath_def]
  exact ⟨isAdmissiblePathTo_pwlPath hK h0 hK1 hmono,
    fun j hj ↦ pwlPath_at_grid hK (backtrackNodes N αFn) hj⟩

/-! ### Section 2: Geodesic Discretisation -/

/-- Discrete reparametrised SRVT point estimate
$q_{i, k} = q_i(\varphi_{i, k}) \sqrt{(\varphi_{i, k} - \varphi_{i, k - 1}) / \Delta t_k}$. -/
def discreteSrvtPt {d : ℕ} (q : ℝ → EuclideanSpace ℝ (Fin d)) (φ Δt : ℕ → ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  Real.sqrt ((φ k - φ (k - 1)) / Δt k) • q (φ k)

/-- Definitional unfolding of `discreteSrvtPt`. -/
theorem discreteSrvtPt_def {d : ℕ} :
    (discreteSrvtPt (d := d)) = fun q φ Δt k ↦ Real.sqrt ((φ k - φ (k - 1)) / Δt k) • q (φ k) :=
  by rfl

@[simp] theorem discreteSrvtPt_apply {d : ℕ} (q : ℝ → EuclideanSpace ℝ (Fin d))
    (φ Δt : ℕ → ℝ) (k : ℕ) :
    discreteSrvtPt q φ Δt k = Real.sqrt ((φ k - φ (k - 1)) / Δt k) • q (φ k) := by rfl

/-- Canonical $\ell^1$-speed joint time increment
$\Delta t_k = \frac{1}{2}(\varphi_{1, k} - \varphi_{1, k - 1} +
\varphi_{2, k} - \varphi_{2, k - 1})$. -/
def canonicalStepSize (φ₁ φ₂ : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((φ₁ k - φ₁ (k - 1)) + (φ₂ k - φ₂ (k - 1))) / 2

/-- Definitional unfolding of `canonicalStepSize`. -/
theorem canonicalStepSize_def :
    canonicalStepSize = fun φ₁ φ₂ k ↦ ((φ₁ k - φ₁ (k - 1)) + (φ₂ k - φ₂ (k - 1))) / 2 := by rfl

@[simp] theorem canonicalStepSize_apply (φ₁ φ₂ : ℕ → ℝ) (k : ℕ) :
    canonicalStepSize φ₁ φ₂ k = ((φ₁ k - φ₁ (k - 1)) + (φ₂ k - φ₂ (k - 1))) / 2 := by rfl

/-- Discrete registration objective $J_h(\bm\varphi_h) = \sum_{k=1}^K \langle q_{1, k}, q_{2, k}
\rangle \Delta t_k$. -/
def discreteObjective {d : ℕ} (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d))
    (φ₁ φ₂ Δt : ℕ → ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, ⟪discreteSrvtPt q₁ φ₁ Δt k, discreteSrvtPt q₂ φ₂ Δt k⟫_ℝ * Δt k

/-- Definitional unfolding of `discreteObjective`. -/
theorem discreteObjective_def {d : ℕ} (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d))
    (φ₁ φ₂ Δt : ℕ → ℝ) (K : ℕ) :
    discreteObjective q₁ q₂ φ₁ φ₂ Δt K =
      ∑ k ∈ Finset.Icc 1 K, ⟪discreteSrvtPt q₁ φ₁ Δt k, discreteSrvtPt q₂ φ₂ Δt k⟫_ℝ * Δt k :=
  by rfl

/-- Discrete geodesic SRVT estimate $\gamma_k(\tau) = w_h^{\mathcal{S}}(1 - \tau)\,q_{1, k} +
w_h^{\mathcal{S}}(\tau)\,q_{2, k}$. -/
def discreteGeodesicPt {d : ℕ} (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d))
    (φ₁ φ₂ Δt : ℕ → ℝ) (K : ℕ) (τ : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  let J := discreteObjective q₁ q₂ φ₁ φ₂ Δt K
  slerpWeight (Real.arccos J) (1 - τ) • discreteSrvtPt q₁ φ₁ Δt k +
    slerpWeight (Real.arccos J) τ • discreteSrvtPt q₂ φ₂ Δt k

/-- Definitional unfolding of `discreteGeodesicPt`. -/
theorem discreteGeodesicPt_def {d : ℕ} (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d))
    (φ₁ φ₂ Δt : ℕ → ℝ) (K : ℕ) (τ : ℝ) (k : ℕ) :
    discreteGeodesicPt q₁ q₂ φ₁ φ₂ Δt K τ k =
      let J := discreteObjective q₁ q₂ φ₁ φ₂ Δt K
      slerpWeight (Real.arccos J) (1 - τ) • discreteSrvtPt q₁ φ₁ Δt k +
        slerpWeight (Real.arccos J) τ • discreteSrvtPt q₂ φ₂ Δt k := by rfl

/-- Discrete inverse SRVT geodesic reconstruction
$\sum_{l=1}^k \gamma_l(\tau) \lvert\gamma_l(\tau)\rvert \Delta t_l$. -/
def discreteInvSrvt {d : ℕ} (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d))
    (φ₁ φ₂ Δt : ℕ → ℝ) (K : ℕ) (τ : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  ∑ l ∈ Finset.Icc 1 k,
    (‖discreteGeodesicPt q₁ q₂ φ₁ φ₂ Δt K τ l‖ * Δt l) •
      discreteGeodesicPt q₁ q₂ φ₁ φ₂ Δt K τ l

/-- Definitional unfolding of `discreteInvSrvt`. -/
theorem discreteInvSrvt_def {d : ℕ} (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d))
    (φ₁ φ₂ Δt : ℕ → ℝ) (K : ℕ) (τ : ℝ) (k : ℕ) :
    discreteInvSrvt q₁ q₂ φ₁ φ₂ Δt K τ k =
      ∑ l ∈ Finset.Icc 1 k,
        (‖discreteGeodesicPt q₁ q₂ φ₁ φ₂ Δt K τ l‖ * Δt l) •
          discreteGeodesicPt q₁ q₂ φ₁ φ₂ Δt K τ l := by rfl

/-- The canonical joint increments `canonicalStepSize φ₁ φ₂ k` telescope to $1$ whenever
$\varphi_1(0) = \varphi_2(0) = 0$ and $\varphi_1(K) = \varphi_2(K) = 1$. -/
theorem sum_canonicalStepSize {φ₁ φ₂ : ℕ → ℝ} {K : ℕ}
    (h01 : φ₁ 0 = 0) (h02 : φ₂ 0 = 0) (h11 : φ₁ K = 1) (h12 : φ₂ K = 1) :
    (∑ k ∈ Finset.Icc 1 K, canonicalStepSize φ₁ φ₂ k) = 1 := by
  have hIcc : Finset.Icc 1 K = (Finset.range K).image (· + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, hk⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨m, hm, hm'⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [hIcc, Finset.sum_image fun _ _ _ _ h ↦ Nat.succ_inj.mp h]
  have hterm : ∀ k ∈ Finset.range K, canonicalStepSize φ₁ φ₂ (k + 1) =
      ((φ₁ (k + 1) - φ₁ k) + (φ₂ (k + 1) - φ₂ k)) / 2 := fun _ _ ↦ rfl
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_range_sub, Finset.sum_range_sub, h01, h02, h11, h12]; norm_num

/-- Every backtracking step before termination has strictly positive canonical step size. -/
theorem canonicalStepSize_pos_backtrackNodes {N : ℕ} (hN : 1 ≤ N)
    {αFn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hα : ∀ x ∈ hjbDomain, αFn x ∈ nonnegQuadrant ∧ αFn x ≠ 0)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (backtrackCount N αFn)) :
    0 < canonicalStepSize (fun j ↦ backtrackNodes N αFn j 0)
      (fun j ↦ backtrackNodes N αFn j 1) k := by
  rw [Finset.mem_Icc] at hk
  rcases backtrackSeq_hits_zero_le_two_mul hN hα with ⟨_, _, _, hmin, hseq⟩
  have hp := backtrackStep_props hN (hseq (backtrackCount N αFn - k)).1
    (hmin (backtrackCount N αFn - k) (by omega)) (fun hd ↦ hα _ hd)
  rw [canonicalStepSize_apply, backtrackNodes_def, backtrackNodes_def,
    show backtrackCount N αFn - (k - 1) = backtrackCount N αFn - k + 1 by omega, backtrackSeq_succ]
  have hle := coordLe_iff.mp hp.2.1; by_contra hnot
  exact hp.2.2.1 (by ext i; fin_cases i <;> dsimp <;> linarith [hle.1, hle.2, not_lt.mp hnot])

/-- Closed-form $\Delta t_k$-free formula for the discrete objective $J_h(\bm\varphi_h)$. -/
theorem discreteObjective_eq_sum_sqrt {d : ℕ} (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d))
    {φ₁ φ₂ Δt : ℕ → ℝ} {K : ℕ} (hΔt : ∀ k ∈ Finset.Icc 1 K, 0 < Δt k)
    (hmono : ∀ k ∈ Finset.Icc 1 K, φ₁ (k - 1) ≤ φ₁ k ∧ φ₂ (k - 1) ≤ φ₂ k) :
    discreteObjective q₁ q₂ φ₁ φ₂ Δt K =
      ∑ k ∈ Finset.Icc 1 K,
        ⟪q₁ (φ₁ k), q₂ (φ₂ k)⟫_ℝ * Real.sqrt ((φ₁ k - φ₁ (k - 1)) * (φ₂ k - φ₂ (k - 1))) := by
  rw [discreteObjective_def]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hdt := hΔt k hk; have hm := hmono k hk
  rw [discreteSrvtPt_apply, discreteSrvtPt_apply, real_inner_smul_left, real_inner_smul_right,
    Real.sqrt_div (sub_nonneg.mpr hm.1), Real.sqrt_div (sub_nonneg.mpr hm.2),
    Real.sqrt_mul (sub_nonneg.mpr hm.1)]
  have hsq : Real.sqrt (Δt k) ≠ 0 := (Real.sqrt_pos.mpr hdt).ne'
  field_simp [hsq]; rw [Real.sq_sqrt hdt.le]; ring

/-- Invariance of `discreteObjective` under any choice of positive step sizes $\Delta t_k > 0$. -/
theorem discreteObjective_dt_independent {d : ℕ} (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d))
    {φ₁ φ₂ Δt Δt' : ℕ → ℝ} {K : ℕ}
    (hΔt : ∀ k ∈ Finset.Icc 1 K, 0 < Δt k) (hΔt' : ∀ k ∈ Finset.Icc 1 K, 0 < Δt' k)
    (hmono : ∀ k ∈ Finset.Icc 1 K, φ₁ (k - 1) ≤ φ₁ k ∧ φ₂ (k - 1) ≤ φ₂ k) :
    discreteObjective q₁ q₂ φ₁ φ₂ Δt K = discreteObjective q₁ q₂ φ₁ φ₂ Δt' K := by
  rw [discreteObjective_eq_sum_sqrt q₁ q₂ hΔt hmono, discreteObjective_eq_sum_sqrt q₁ q₂ hΔt' hmono]

/-- Equivalent $\sqrt{\Delta t_l}$-rescaled sum form of `discreteInvSrvt`. -/
theorem discreteInvSrvt_eq_sum_sqrt_dt {d : ℕ} (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d))
    {φ₁ φ₂ Δt : ℕ → ℝ} {K : ℕ} (τ : ℝ) {k : ℕ}
    (hΔt : ∀ l ∈ Finset.Icc 1 k, 0 < Δt l) :
    discreteInvSrvt q₁ q₂ φ₁ φ₂ Δt K τ k =
      ∑ l ∈ Finset.Icc 1 k,
        ‖Real.sqrt (Δt l) • discreteGeodesicPt q₁ q₂ φ₁ φ₂ Δt K τ l‖ •
          (Real.sqrt (Δt l) • discreteGeodesicPt q₁ q₂ φ₁ φ₂ Δt K τ l) := by
  rw [discreteInvSrvt_def]; refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), smul_smul]; congr 1
  rw [mul_right_comm, Real.mul_self_sqrt (hΔt l hl).le]; exact mul_comm _ _

/-- Invariance of `discreteInvSrvt` under any choice of positive step sizes $\Delta t_l > 0$. -/
theorem discreteInvSrvt_dt_independent {d : ℕ} (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d))
    {φ₁ φ₂ Δt Δt' : ℕ → ℝ} {K : ℕ} (τ : ℝ) {k : ℕ} (hk : k ≤ K)
    (hΔt : ∀ l ∈ Finset.Icc 1 K, 0 < Δt l) (hΔt' : ∀ l ∈ Finset.Icc 1 K, 0 < Δt' l)
    (hmono : ∀ l ∈ Finset.Icc 1 K, φ₁ (l - 1) ≤ φ₁ l ∧ φ₂ (l - 1) ≤ φ₂ l) :
    discreteInvSrvt q₁ q₂ φ₁ φ₂ Δt K τ k = discreteInvSrvt q₁ q₂ φ₁ φ₂ Δt' K τ k := by
  have hsub : Finset.Icc 1 k ⊆ Finset.Icc 1 K := Finset.Icc_subset_Icc_right hk
  rw [discreteInvSrvt_eq_sum_sqrt_dt q₁ q₂ τ fun l hl ↦ hΔt l (hsub hl),
    discreteInvSrvt_eq_sum_sqrt_dt q₁ q₂ τ fun l hl ↦ hΔt' l (hsub hl)]
  have hJ := discreteObjective_dt_independent q₁ q₂ hΔt hΔt' hmono
  have hpt : ∀ (dSeq : ℕ → ℝ) (l : ℕ), l ∈ Finset.Icc 1 K → 0 < dSeq l →
      Real.sqrt (dSeq l) • discreteGeodesicPt q₁ q₂ φ₁ φ₂ dSeq K τ l =
        slerpWeight (Real.arccos (discreteObjective q₁ q₂ φ₁ φ₂ dSeq K)) (1 - τ) •
            (Real.sqrt (φ₁ l - φ₁ (l - 1)) • q₁ (φ₁ l)) +
          slerpWeight (Real.arccos (discreteObjective q₁ q₂ φ₁ φ₂ dSeq K)) τ •
            (Real.sqrt (φ₂ l - φ₂ (l - 1)) • q₂ (φ₂ l)) := fun dSeq l hlK hd ↦ by
    have hm := hmono l hlK; have hsq : Real.sqrt (dSeq l) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
    simp only [discreteGeodesicPt_def, discreteSrvtPt_apply, smul_add, smul_smul]
    refine congrArg₂ (· + ·) (congrArg (· • _) ?_) (congrArg (· • _) ?_)
    · rw [Real.sqrt_div (sub_nonneg.mpr hm.1)]; field_simp [hsq]
    · rw [Real.sqrt_div (sub_nonneg.mpr hm.2)]; field_simp [hsq]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [hpt Δt l (hsub hl) (hΔt l (hsub hl)), hpt Δt' l (hsub hl) (hΔt' l (hsub hl)), hJ]

/-! ### Section 3: Geodesic Convergence Bounds, Erratum Counterexamples, and Sharp Repairs -/

private lemma arccos_le_half_pi_mul_of_sq {r θ : ℝ} (hr0 : 0 ≤ r) (hθ0 : 0 ≤ θ)
    (hθpi : θ ≤ Real.pi) (hsq : r ^ 2 = 2 - 2 * Real.cos θ) : θ ≤ (Real.pi / 2) * r := by
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul]
    linear_combination 2 * Real.sin_sq_add_cos_sq (θ / 2)
  have hr_eq : r = 2 * Real.sin (θ / 2) := by
    have h1 := congrArg Real.sqrt (show r ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 by rw [hsq, hcos]; ring)
    have hsn : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rwa [Real.sqrt_sq hr0, Real.sqrt_sq (mul_nonneg zero_le_two hsn)] at h1
  have hjordan := Real.mul_le_sin (by linarith : 0 ≤ θ / 2) (by linarith : θ / 2 ≤ Real.pi / 2)
  calc θ = Real.pi * (2 / Real.pi * (θ / 2)) := by field_simp [Real.pi_pos.ne']
    _ ≤ Real.pi * Real.sin (θ / 2) := mul_le_mul_of_nonneg_left hjordan Real.pi_pos.le
    _ = (Real.pi / 2) * r := by rw [hr_eq]; ring

/-- Sharp spherical-chord comparison on the unit sphere of a real inner product space:
$\arccos \langle u, v \rangle \le (\pi / 2) \lVert u - v \rVert$. -/
theorem arccos_inner_le_half_pi_mul_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Real.arccos ⟪u, v⟫_ℝ ≤ (Real.pi / 2) * ‖u - v‖ := by
  have hbd := abs_le.mp (by simpa [hu, hv] using abs_real_inner_le_norm u v)
  exact arccos_le_half_pi_mul_of_sq (norm_nonneg _) (Real.arccos_nonneg _) (Real.arccos_le_pi _)
    (by rw [Real.cos_arccos hbd.1 hbd.2, norm_sub_sq_real, hu, hv]; ring)

/-- Weakened unit-sphere comparison $\arccos \langle u, v \rangle \le \pi \lVert u - v \rVert$. -/
theorem arccos_inner_le_pi_mul_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Real.arccos ⟪u, v⟫_ℝ ≤ Real.pi * ‖u - v‖ :=
  (arccos_inner_le_half_pi_mul_norm hu hv).trans
    (mul_le_mul_of_nonneg_right (half_le_self Real.pi_pos.le) (norm_nonneg _))

/-- $L^2([0, 1]; \mathbb{R}^d)$ norm $\bigl(\int_0^1 \lVert q(t) \rVert^2\,dt\bigr)^{1/2}$. -/
def l2Norm01 {d : ℕ} (q : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (∫ t in (0 : ℝ)..1, ‖q t‖ ^ 2)

/-- Definitional unfolding of `l2Norm01`. -/
theorem l2Norm01_def {d : ℕ} :
    (l2Norm01 (d := d)) = fun q ↦ Real.sqrt (∫ t in (0 : ℝ)..1, ‖q t‖ ^ 2) := by rfl

@[simp] theorem l2Norm01_apply {d : ℕ} (q : ℝ → EuclideanSpace ℝ (Fin d)) :
    l2Norm01 q = Real.sqrt (∫ t in (0 : ℝ)..1, ‖q t‖ ^ 2) := by rfl

theorem l2Norm01_nonneg {d : ℕ} (q : ℝ → EuclideanSpace ℝ (Fin d)) : 0 ≤ l2Norm01 q :=
  Real.sqrt_nonneg _

theorem l2Norm01_sq {d : ℕ} (q : ℝ → EuclideanSpace ℝ (Fin d)) :
    l2Norm01 q ^ 2 = ∫ t in (0 : ℝ)..1, ‖q t‖ ^ 2 :=
  Real.sq_sqrt (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)

theorem l2Norm01_smul {d : ℕ} (a : ℝ) (q : ℝ → EuclideanSpace ℝ (Fin d)) :
    l2Norm01 (fun t ↦ a • q t) = |a| * l2Norm01 q := by
  rw [l2Norm01_apply, l2Norm01_apply, show (∫ t in (0 : ℝ)..1, ‖a • q t‖ ^ 2) =
      a ^ 2 * ∫ t in (0 : ℝ)..1, ‖q t‖ ^ 2 from by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs],
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

private lemma integral_sq_combo_eq {d : ℕ} {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hq₁ : ContinuousOn q₁ unitInterval01) (hq₂ : ContinuousOn q₂ unitInterval01) (a b : ℝ) :
    (∫ t in (0 : ℝ)..1, ‖a • q₁ t + b • q₂ t‖ ^ 2) =
      a ^ 2 * l2Norm01 q₁ ^ 2 + 2 * a * b * (∫ t in (0 : ℝ)..1, ⟪q₁ t, q₂ t⟫_ℝ) +
        b ^ 2 * l2Norm01 q₂ ^ 2 := by
  rw [unitInterval01_def] at hq₁ hq₂
  have hi₁ : IntervalIntegrable (fun t ↦ ‖q₁ t‖ ^ 2) volume 0 1 :=
    ((continuous_norm.pow 2).comp_continuousOn hq₁).intervalIntegrable_of_Icc zero_le_one
  have hi₂ : IntervalIntegrable (fun t ↦ ‖q₂ t‖ ^ 2) volume 0 1 :=
    ((continuous_norm.pow 2).comp_continuousOn hq₂).intervalIntegrable_of_Icc zero_le_one
  have hi₁₂ : IntervalIntegrable (fun t ↦ ⟪q₁ t, q₂ t⟫_ℝ) volume 0 1 :=
    (hq₁.inner hq₂).intervalIntegrable_of_Icc zero_le_one
  have hpt : (∫ t in (0 : ℝ)..1, ‖a • q₁ t + b • q₂ t‖ ^ 2) = ∫ t in (0 : ℝ)..1,
      ((a ^ 2 * ‖q₁ t‖ ^ 2 + (2 * a * b) * ⟪q₁ t, q₂ t⟫_ℝ) + b ^ 2 * ‖q₂ t‖ ^ 2) :=
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]; ring
  rw [hpt, intervalIntegral.integral_add
      ((hi₁.const_mul (a ^ 2)).add (hi₁₂.const_mul (2 * a * b))) (hi₂.const_mul (b ^ 2)),
    intervalIntegral.integral_add (hi₁.const_mul (a ^ 2)) (hi₁₂.const_mul (2 * a * b)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, l2Norm01_sq, l2Norm01_sq]

private lemma abs_integral_inner_le_l2Norm01_mul {d : ℕ} {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hq₁ : ContinuousOn q₁ unitInterval01) (hq₂ : ContinuousOn q₂ unitInterval01) :
    |∫ t in (0 : ℝ)..1, ⟪q₁ t, q₂ t⟫_ℝ| ≤ l2Norm01 q₁ * l2Norm01 q₂ := by
  let I := ∫ t in (0 : ℝ)..1, ⟪q₁ t, q₂ t⟫_ℝ; let A := l2Norm01 q₁; let B := l2Norm01 q₂
  have hquad : ∀ s : ℝ, 0 ≤ A ^ 2 + 2 * s * I + s ^ 2 * B ^ 2 := fun s ↦ by
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, ‖(1 : ℝ) • q₁ t + s • q₂ t‖ ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    linarith [integral_sq_combo_eq hq₁ hq₂ 1 s]
  have hsq : I ^ 2 ≤ (A * B) ^ 2 := by
    by_cases hB : B = 0
    · have hI0 : I = 0 := by
        by_contra hne
        have hq := hquad (-(A ^ 2 + 1) / (2 * I)); rw [hB] at hq
        have hcalc : A ^ 2 + 2 * (-(A ^ 2 + 1) / (2 * I)) * I +
            (-(A ^ 2 + 1) / (2 * I)) ^ 2 * 0 ^ 2 = -1 := by field_simp [hne]; ring
        linarith
      rw [hI0, zero_pow two_ne_zero]; exact sq_nonneg _
    · have hB2 : 0 < B ^ 2 := sq_pos_of_ne_zero hB
      have hcalc : (A ^ 2 + 2 * (-(I / B ^ 2)) * I + (-(I / B ^ 2)) ^ 2 * B ^ 2) * B ^ 2 =
          (A * B) ^ 2 - I ^ 2 := by field_simp [hB2.ne']; ring
      nlinarith [mul_nonneg (hquad (-(I / B ^ 2))) hB2.le]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg (l2Norm01_nonneg _) (l2Norm01_nonneg _))]
  exact Real.sqrt_le_sqrt hsq

theorem l2Norm01_add_le {d : ℕ} {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hq₁ : ContinuousOn q₁ unitInterval01) (hq₂ : ContinuousOn q₂ unitInterval01) :
    l2Norm01 (fun t ↦ q₁ t + q₂ t) ≤ l2Norm01 q₁ + l2Norm01 q₂ := by
  have hcs := (le_abs_self _).trans (abs_integral_inner_le_l2Norm01_mul hq₁ hq₂)
  have hsq : l2Norm01 (fun t ↦ q₁ t + q₂ t) ^ 2 ≤ (l2Norm01 q₁ + l2Norm01 q₂) ^ 2 := by
    have hex := integral_sq_combo_eq hq₁ hq₂ 1 1
    simp only [one_smul, one_pow, one_mul, mul_one] at hex; rw [l2Norm01_sq, hex]; linarith
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (l2Norm01_nonneg _),
    Real.sqrt_sq (add_nonneg (l2Norm01_nonneg _) (l2Norm01_nonneg _))] at h

private lemma l2Norm01_combo_le {d : ℕ} {f g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : ContinuousOn f unitInterval01) (hg : ContinuousOn g unitInterval01) (a b : ℝ) :
    l2Norm01 (fun t ↦ a • f t + b • g t) ≤ |a| * l2Norm01 f + |b| * l2Norm01 g := by
  have h1 : ContinuousOn (fun t ↦ a • f t) unitInterval01 := hf.const_smul a
  have h2 : ContinuousOn (fun t ↦ b • g t) unitInterval01 := hg.const_smul b
  exact (l2Norm01_add_le h1 h2).trans_eq (by rw [l2Norm01_smul, l2Norm01_smul])

/-- Sharp $L^2$ unit-sphere bound
$\arccos\int_0^1 \langle q_1(t), q_2(t)\rangle\,dt \le (\pi / 2)\,\lVert q_1 - q_2\rVert_{L^2}$.
-/
theorem l2_arccos_inner_le_half_pi_mul_l2Norm01 {d : ℕ}
    {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hq₁ : ContinuousOn q₁ unitInterval01) (hq₂ : ContinuousOn q₂ unitInterval01)
    (hn₁ : (∫ t in (0 : ℝ)..1, ‖q₁ t‖ ^ 2) = 1)
    (hn₂ : (∫ t in (0 : ℝ)..1, ‖q₂ t‖ ^ 2) = 1) :
    Real.arccos (∫ t in (0 : ℝ)..1, ⟪q₁ t, q₂ t⟫_ℝ) ≤
      (Real.pi / 2) * l2Norm01 (fun t ↦ q₁ t - q₂ t) := by
  have hl1 : l2Norm01 q₁ = 1 := by rw [l2Norm01_apply, hn₁, Real.sqrt_one]
  have hl2 : l2Norm01 q₂ = 1 := by rw [l2Norm01_apply, hn₂, Real.sqrt_one]
  have hbd := abs_le.mp <| by
    have h := abs_integral_inner_le_l2Norm01_mul hq₁ hq₂; rwa [hl1, hl2, mul_one] at h
  have hsq : l2Norm01 (fun t ↦ q₁ t - q₂ t) ^ 2 =
      2 - 2 * Real.cos (Real.arccos (∫ t in (0 : ℝ)..1, ⟪q₁ t, q₂ t⟫_ℝ)) := by
    have hex := integral_sq_combo_eq hq₁ hq₂ 1 (-1)
    have heq : (fun t ↦ q₁ t - q₂ t) = fun t ↦ (1 : ℝ) • q₁ t + (-1 : ℝ) • q₂ t := by
      ext t i; simp [sub_eq_add_neg]
    rw [heq, l2Norm01_sq, hex, hl1, hl2, Real.cos_arccos hbd.1 hbd.2]; ring
  exact arccos_le_half_pi_mul_of_sq (l2Norm01_nonneg _) (Real.arccos_nonneg _)
    (Real.arccos_le_pi _) hsq

/-- $L^2$ unit-sphere bound
$\arccos\int_0^1 \langle q_1(t), q_2(t)\rangle\,dt \le \pi\,\lVert q_1 - q_2\rVert_{L^2}$. -/
theorem l2_arccos_inner_le_pi_mul_l2Norm01 {d : ℕ}
    {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hq₁ : ContinuousOn q₁ unitInterval01) (hq₂ : ContinuousOn q₂ unitInterval01)
    (hn₁ : (∫ t in (0 : ℝ)..1, ‖q₁ t‖ ^ 2) = 1)
    (hn₂ : (∫ t in (0 : ℝ)..1, ‖q₂ t‖ ^ 2) = 1) :
    Real.arccos (∫ t in (0 : ℝ)..1, ⟪q₁ t, q₂ t⟫_ℝ) ≤
      Real.pi * l2Norm01 (fun t ↦ q₁ t - q₂ t) :=
  (l2_arccos_inner_le_half_pi_mul_l2Norm01 hq₁ hq₂ hn₁ hn₂).trans
    (mul_le_mul_of_nonneg_right (half_le_self Real.pi_pos.le) (l2Norm01_nonneg _))

/-- Shape space distance between reconstructed curves `invSrvt q₁` and `invSrvt q₂` is bounded
by their pre-shape distance and by $\pi\,\lVert q_1 - q_2\rVert_{L^2}$. -/
theorem shapeDistCurves_invSrvt_le_pi_mul_l2Norm01 {d : ℕ}
    {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hq₁ : ContinuousOn q₁ unitInterval01) (hq₂ : ContinuousOn q₂ unitInterval01)
    (hz₁ : ∀ t ∈ unitInterval01, q₁ t ≠ 0) (hz₂ : ∀ t ∈ unitInterval01, q₂ t ≠ 0)
    (hn₁ : (∫ t in (0 : ℝ)..1, ‖q₁ t‖ ^ 2) = 1)
    (hn₂ : (∫ t in (0 : ℝ)..1, ‖q₂ t‖ ^ 2) = 1) :
    shapeDistCurves (invSrvt q₁) (invSrvt q₂) ≤ srvDist (invSrvt q₁) (invSrvt q₂) ∧
      srvDist (invSrvt q₁) (invSrvt q₂) ≤ Real.pi * l2Norm01 (fun t ↦ q₁ t - q₂ t) := by
  have h1 := (srvt_invSrvt hq₁ hz₁ hn₁).2; have h2 := (srvt_invSrvt hq₂ hz₂ hn₂).2
  have hin : srvInner (invSrvt q₁) (invSrvt q₂) = ∫ t in (0 : ℝ)..1, ⟪q₁ t, q₂ t⟫_ℝ := by
    rw [srvInner_def]; refine intervalIntegral.integral_congr ?_; rw [uIcc_01]
    exact fun t ht ↦ by dsimp only; rw [h1 t ht, h2 t ht]
  refine ⟨shapeDistCurves_le_srvDist (invSrvt q₁) (invSrvt q₂) isPosDiffeo01_id isPosDiffeo01_id,
    ?_⟩
  rw [srvDist_def, hin]; exact l2_arccos_inner_le_pi_mul_l2Norm01 hq₁ hq₂ hn₁ hn₂

/-- Sharp repair for linear convex interpolation $\gamma(\tau) = (1 - \tau) q_1 + \tau q_2$: the
supremum over $\tau \in [0, 1]$ of the $L^2$ difference equals the endpoint maximum. -/
theorem linear_geodesic_max_l2_eq {d : ℕ} {q₁h q₂h q₁e q₂e : ℝ → EuclideanSpace ℝ (Fin d)}
    (hq₁h : ContinuousOn q₁h unitInterval01) (hq₂h : ContinuousOn q₂h unitInterval01)
    (hq₁e : ContinuousOn q₁e unitInterval01) (hq₂e : ContinuousOn q₂e unitInterval01) :
    let γh : ℝ → ℝ → EuclideanSpace ℝ (Fin d) := fun τ t ↦ (1 - τ) • q₁h t + τ • q₂h t
    let γe : ℝ → ℝ → EuclideanSpace ℝ (Fin d) := fun τ t ↦ (1 - τ) • q₁e t + τ • q₂e t
    sSup ((fun τ ↦ l2Norm01 (fun t ↦ γh τ t - γe τ t)) '' unitInterval01) =
      max (l2Norm01 (fun t ↦ q₁h t - q₁e t)) (l2Norm01 (fun t ↦ q₂h t - q₂e t)) := by
  intro γh γe
  let d₁ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ q₁h t - q₁e t
  let d₂ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ q₂h t - q₂e t
  have hd₁ : ContinuousOn d₁ unitInterval01 := hq₁h.sub hq₁e
  have hd₂ : ContinuousOn d₂ unitInterval01 := hq₂h.sub hq₂e
  let M := max (l2Norm01 d₁) (l2Norm01 d₂)
  have hle : ∀ τ ∈ unitInterval01, l2Norm01 (fun t ↦ γh τ t - γe τ t) ≤ M := fun τ hτ ↦ by
    have hτ' := mem_unitInterval01_iff.mp hτ
    have hdiff : (fun t ↦ γh τ t - γe τ t) = fun t ↦ (1 - τ) • d₁ t + τ • d₂ t := by
      funext t; dsimp only [γh, γe, d₁, d₂]; rw [smul_sub, smul_sub]; abel
    have hcb := l2Norm01_combo_le hd₁ hd₂ (1 - τ) τ
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hτ'.1] at hcb; rw [hdiff]
    exact hcb.trans ((add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hτ'.1)).trans_eq (by ring))
  have hbdd : BddAbove ((fun τ ↦ l2Norm01 (fun t ↦ γh τ t - γe τ t)) '' unitInterval01) :=
    ⟨M, by rintro _ ⟨τ, hτ, rfl⟩; exact hle τ hτ⟩
  have h0 : l2Norm01 d₁ = l2Norm01 (fun t ↦ γh 0 t - γe 0 t) := by
    congr 1; funext t; simp [γh, γe, d₁]
  have h1 : l2Norm01 d₂ = l2Norm01 (fun t ↦ γh 1 t - γe 1 t) := by
    congr 1; funext t; simp [γh, γe, d₂]
  refine le_antisymm (csSup_le ⟨_, 0, zero_mem_u01, rfl⟩ (by rintro _ ⟨τ, hτ, rfl⟩; exact hle τ hτ))
    (max_le (h0 ▸ le_csSup hbdd ⟨0, zero_mem_u01, rfl⟩)
      (h1 ▸ le_csSup hbdd ⟨1, mem_unitInterval01_iff.mpr ⟨zero_le_one, le_rfl⟩, rfl⟩))

/-- Sharp spherical linear weight sum bound: for $0 \le \theta \le \theta_{\max} < \pi$ and
$\tau \in [0, 1]$, the weights are non-negative and satisfy
$w_\theta(1 - \tau) + w_\theta(\tau) \le \cos(\theta_{\max} / 2)^{-1}$. -/
theorem slerpWeight_add_le_inv_cos {θ θ_max τ : ℝ} (hθ0 : 0 ≤ θ) (hθle : θ ≤ θ_max)
    (hθmax : θ_max < Real.pi) (hτ : τ ∈ unitInterval01) :
    0 ≤ slerpWeight θ (1 - τ) ∧ 0 ≤ slerpWeight θ τ ∧
      slerpWeight θ (1 - τ) + slerpWeight θ τ ≤ (Real.cos (θ_max / 2))⁻¹ := by
  have hτ' := mem_unitInterval01_iff.mp hτ
  have hcos_max_pos : 0 < Real.cos (θ_max / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  rcases hθ0.eq_or_lt with rfl | hθpos
  · simp only [slerpWeight_def, Real.sin_zero, ↓reduceIte]
    refine ⟨by linarith, hτ'.1, ?_⟩
    rw [show (1 - τ) + τ = 1 by ring, one_le_inv₀ hcos_max_pos]; exact Real.cos_le_one _
  · have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθpos (hθle.trans_lt hθmax)
    have hw_nn : ∀ u, 0 ≤ u → u ≤ 1 → 0 ≤ slerpWeight θ u := fun u hu0 hu1 ↦ by
      rw [slerpWeight_of_sin_ne_zero hsin.ne']
      exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)) hsin.le
    have hcos_pos : 0 < Real.cos (θ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
    have hsin_half_pos : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (half_pos hθpos) (by linarith)
    have hsum_eq : slerpWeight θ (1 - τ) + slerpWeight θ τ =
        Real.cos ((1 / 2 - τ) * θ) / Real.cos (θ / 2) := by
      rw [slerpWeight_of_sin_ne_zero hsin.ne', slerpWeight_of_sin_ne_zero hsin.ne']
      have hadd : Real.sin ((1 - τ) * θ) + Real.sin (τ * θ) =
          2 * Real.sin (θ / 2) * Real.cos ((1 / 2 - τ) * θ) := by
        rw [show (1 - τ) * θ = θ / 2 + (1 / 2 - τ) * θ by ring,
          show τ * θ = θ / 2 - (1 / 2 - τ) * θ by ring, Real.sin_add, Real.sin_sub]; ring
      have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.sin_two_mul]
      rw [← add_div, hadd, hsin2]; field_simp [hsin_half_pos.ne', hcos_pos.ne']
    have hcos1 : Real.cos ((1 / 2 - τ) * θ) / Real.cos (θ / 2) ≤ (Real.cos (θ / 2))⁻¹ := by
      rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right (Real.cos_le_one _) hcos_pos.le
    have hbd : Real.cos ((1 / 2 - τ) * θ) / Real.cos (θ / 2) ≤ (Real.cos (θ_max / 2))⁻¹ :=
      hcos1.trans (inv_anti₀ hcos_max_pos
        (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)))
    exact ⟨hw_nn (1 - τ) (by linarith) (by linarith), hw_nn τ hτ'.1 hτ'.2, hsum_eq ▸ hbd⟩

/-- Quantitative $L^2$ stability bound for spherical linear interpolation geodesics with angles
bounded by $\theta_{\max} < \pi$. -/
theorem slerp_geodesic_l2_bound {d : ℕ} {q₁h q₂h q₁e q₂e : ℝ → EuclideanSpace ℝ (Fin d)}
    (hq₁h : ContinuousOn q₁h unitInterval01) (hq₂h : ContinuousOn q₂h unitInterval01)
    (hq₁e : ContinuousOn q₁e unitInterval01) (hq₂e : ContinuousOn q₂e unitInterval01)
    (hn₁e : (∫ t in (0 : ℝ)..1, ‖q₁e t‖ ^ 2) = 1)
    (hn₂e : (∫ t in (0 : ℝ)..1, ‖q₂e t‖ ^ 2) = 1)
    {θ_h θ_e θ_max τ : ℝ} (hθh0 : 0 ≤ θ_h) (hθhle : θ_h ≤ θ_max)
    (hθmax : θ_max < Real.pi) (hτ : τ ∈ unitInterval01) :
    let γh : ℝ → EuclideanSpace ℝ (Fin d) :=
      fun t ↦ slerpWeight θ_h (1 - τ) • q₁h t + slerpWeight θ_h τ • q₂h t
    let γe : ℝ → EuclideanSpace ℝ (Fin d) :=
      fun t ↦ slerpWeight θ_e (1 - τ) • q₁e t + slerpWeight θ_e τ • q₂e t
    l2Norm01 (fun t ↦ γh t - γe t) ≤
      (Real.cos (θ_max / 2))⁻¹ *
          max (l2Norm01 (fun t ↦ q₁h t - q₁e t)) (l2Norm01 (fun t ↦ q₂h t - q₂e t)) +
        |slerpWeight θ_h (1 - τ) - slerpWeight θ_e (1 - τ)| +
        |slerpWeight θ_h τ - slerpWeight θ_e τ| := by
  intro γh γe
  let w₁h := slerpWeight θ_h (1 - τ); let w₂h := slerpWeight θ_h τ
  let w₁e := slerpWeight θ_e (1 - τ); let w₂e := slerpWeight θ_e τ
  let d₁ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ q₁h t - q₁e t
  let d₂ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ q₂h t - q₂e t
  have hd₁ : ContinuousOn d₁ unitInterval01 := hq₁h.sub hq₁e
  have hd₂ : ContinuousOn d₂ unitInterval01 := hq₂h.sub hq₂e
  have hdec : (fun t ↦ γh t - γe t) = fun t ↦
      (w₁h • d₁ t + w₂h • d₂ t) + ((w₁h - w₁e) • q₁e t + (w₂h - w₂e) • q₂e t) := by
    funext t; dsimp only [γh, γe, d₁, d₂]; rw [smul_sub, smul_sub, sub_smul, sub_smul]; abel
  have hl1e : l2Norm01 q₁e = 1 := by rw [l2Norm01_apply, hn₁e, Real.sqrt_one]
  have hl2e : l2Norm01 q₂e = 1 := by rw [l2Norm01_apply, hn₂e, Real.sqrt_one]
  rcases slerpWeight_add_le_inv_cos hθh0 hθhle hθmax hτ with ⟨hw1, hw2, hwsum⟩
  have hA : l2Norm01 (fun t ↦ w₁h • d₁ t + w₂h • d₂ t) ≤
      (Real.cos (θ_max / 2))⁻¹ * max (l2Norm01 d₁) (l2Norm01 d₂) := by
    have hcb := l2Norm01_combo_le hd₁ hd₂ w₁h w₂h
    rw [abs_of_nonneg hw1, abs_of_nonneg hw2] at hcb
    exact hcb.trans ((add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hw1)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hw2)).trans_eq (add_mul _ _ _).symm |>.trans
      (mul_le_mul_of_nonneg_right hwsum (le_trans (l2Norm01_nonneg _) (le_max_left _ _))))
  have hB : l2Norm01 (fun t ↦ (w₁h - w₁e) • q₁e t + (w₂h - w₂e) • q₂e t) ≤
      |w₁h - w₁e| + |w₂h - w₂e| := by
    have hcb := l2Norm01_combo_le hq₁e hq₂e (w₁h - w₁e) (w₂h - w₂e)
    rwa [hl1e, hl2e, mul_one, mul_one] at hcb
  have h1 : ContinuousOn (fun t ↦ w₁h • d₁ t + w₂h • d₂ t) unitInterval01 :=
    (hd₁.const_smul w₁h).add (hd₂.const_smul w₂h)
  have h2 : ContinuousOn (fun t ↦ (w₁h - w₁e) • q₁e t + (w₂h - w₂e) • q₂e t) unitInterval01 :=
    (hq₁e.const_smul (w₁h - w₁e)).add (hq₂e.const_smul (w₂h - w₂e))
  rw [hdec]; exact ((l2Norm01_add_le h1 h2).trans (add_le_add hA hB)).trans_eq
    (by dsimp [w₁h, w₂h, w₁e, w₂e]; ring)

private lemma const_vec2_invSrvt (x y : ℝ) (hxy : x ^ 2 + y ^ 2 = 1) :
    IsC1Immersion 2 (invSrvt (fun _ ↦ vec2 x y)) ∧
      (∀ t ∈ unitInterval01, srvt (invSrvt (fun _ ↦ vec2 x y)) t = vec2 x y) ∧
      (∫ t in (0 : ℝ)..1, ‖srvt (invSrvt (fun _ ↦ vec2 x y)) t‖ ^ 2) = 1 := by
  have hnsq : ‖vec2 x y‖ ^ 2 = 1 := by rw [norm_sq_eq_fin2]; simp [hxy]
  have hnz : ∀ t ∈ unitInterval01, vec2 x y ≠ 0 := fun _ _ h0 ↦ by
    have h := hnsq; rw [h0, norm_zero, zero_pow two_ne_zero] at h; norm_num at h
  rcases srvt_invSrvt continuous_const.continuousOn hnz (by rw [hnsq]; simp) with ⟨himm, hsrvt⟩
  refine ⟨himm, hsrvt, ?_⟩
  rw [show (∫ t in (0 : ℝ)..1, ‖srvt (invSrvt (fun _ ↦ vec2 x y)) t‖ ^ 2) =
    ∫ _ in (0 : ℝ)..1, (1 : ℝ) from intervalIntegral.integral_congr (uIcc_01.symm ▸
      fun t ht ↦ by dsimp only; rw [hsrvt t ht, hnsq])]; simp

private lemma const_vec2_srvInner {x₁ y₁ x₂ y₂ : ℝ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h1 : ∀ t ∈ unitInterval01, srvt c₁ t = vec2 x₁ y₁)
    (h2 : ∀ t ∈ unitInterval01, srvt c₂ t = vec2 x₂ y₂) :
    srvInner c₁ c₂ = x₁ * x₂ + y₁ * y₂ := by
  rw [srvInner_def, show (∫ t in (0 : ℝ)..1, ⟪srvt c₁ t, srvt c₂ t⟫_ℝ) =
    ∫ _ in (0 : ℝ)..1, (x₁ * x₂ + y₁ * y₂) from intervalIntegral.integral_congr (uIcc_01.symm ▸
      fun t ht ↦ by dsimp only; rw [h1 t ht, h2 t ht, inner_eq_sum_fin2]; simp)]; simp

private lemma const_vec2_l2Norm_sub {x₁ y₁ x₂ y₂ : ℝ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h1 : ∀ t ∈ unitInterval01, srvt c₁ t = vec2 x₁ y₁)
    (h2 : ∀ t ∈ unitInterval01, srvt c₂ t = vec2 x₂ y₂) :
    l2Norm01 (fun t ↦ srvt c₁ t - srvt c₂ t) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [l2Norm01_apply, show (∫ t in (0 : ℝ)..1, ‖srvt c₁ t - srvt c₂ t‖ ^ 2) =
    ∫ _ in (0 : ℝ)..1, ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) from intervalIntegral.integral_congr
      (uIcc_01.symm ▸ fun t ht ↦ by dsimp only; rw [h1 t ht, h2 t ht, norm_sq_eq_fin2]; simp)]; simp

private lemma nonnegNoncollinear_of_vec2 {x₁ y₁ x₂ y₂ : ℝ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h1 : ∀ t ∈ unitInterval01, srvt c₁ t = vec2 x₁ y₁)
    (h2 : ∀ t ∈ unitInterval01, srvt c₂ t = vec2 x₂ y₂)
    (hsign : (0 < x₁ ∧ 0 < x₂) ∨ (x₁ < 0 ∧ x₂ < 0)) :
    NonnegNoncollinearOn01 (srvt c₁) (srvt c₂) := by
  rw [nonnegNoncollinearOn01_iff]; intro t ht a ha b hb hab heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
    h1 t ht, h2 t ht, vec2_zero_apply] at h0
  rcases hsign with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
  · have : 0 < a * x₁ + b * x₂ := by
      rcases ha.eq_or_lt with rfl | h <;> [nlinarith;
        exact add_pos_of_pos_of_nonneg (mul_pos h hx1) (mul_nonneg hb hx2.le)]
    linarith
  · have : a * x₁ + b * x₂ < 0 := by
      rcases ha.eq_or_lt with rfl | h <;> [nlinarith;
        exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h hx1)
          (mul_nonpos_of_nonneg_of_nonpos hb hx2.le)]
    linarith

private lemma vec2_counterexample_core {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hxy : x ^ 2 + y ^ 2 = 1) :
    let c₁h := invSrvt (fun _ ↦ vec2 x y)
    let c₂h := invSrvt (fun _ ↦ vec2 x (-y))
    let c₁e := invSrvt (fun _ ↦ vec2 (-x) y)
    let c₂e := invSrvt (fun _ ↦ vec2 (-x) (-y))
    let θ := Real.arccos (2 * x ^ 2 - 1)
    IsC1Immersion 2 c₁h ∧ IsC1Immersion 2 c₂h ∧ IsC1Immersion 2 c₁e ∧ IsC1Immersion 2 c₂e ∧
      (∫ t in (0 : ℝ)..1, ‖srvt c₁e t‖ ^ 2) = 1 ∧ (∫ t in (0 : ℝ)..1, ‖srvt c₂e t‖ ^ 2) = 1 ∧
      srvDist c₁h c₂h = θ ∧ srvDist c₁e c₂e = θ ∧ θ < Real.pi ∧
      NonnegNoncollinearOn01 (srvt c₁h) (srvt c₂h) ∧
      NonnegNoncollinearOn01 (srvt c₁e) (srvt c₂e) ∧
      l2Norm01 (fun t ↦ srvt c₁h t - srvt c₁e t) = 2 * x ∧
      l2Norm01 (fun t ↦ srvt c₂h t - srvt c₂e t) = 2 * x ∧
      l2Norm01 (fun t ↦ srvt (preShapeGeodesicCurve c₁h c₂h (1 / 2)) t -
        srvt (preShapeGeodesicCurve c₁e c₂e (1 / 2)) t) = 2 ∧
      (∫ t in (0 : ℝ)..1, ⟪srvt (preShapeGeodesicCurve c₁h c₂h (1 / 2)) t,
        srvt (preShapeGeodesicCurve c₁e c₂e (1 / 2)) t⟫_ℝ) = -1 := by
  intro c₁h c₂h c₁e c₂e θ
  rcases const_vec2_invSrvt x y hxy with ⟨hc₁h, hq₁h, _⟩
  rcases const_vec2_invSrvt x (-y) (by linear_combination hxy) with ⟨hc₂h, hq₂h, _⟩
  rcases const_vec2_invSrvt (-x) y (by linear_combination hxy) with ⟨hc₁e, hq₁e, hn₁e⟩
  rcases const_vec2_invSrvt (-x) (-y) (by linear_combination hxy) with ⟨hc₂e, hq₂e, hn₂e⟩
  have hdist_h : srvDist c₁h c₂h = θ := by
    rw [srvDist_def, const_vec2_srvInner hq₁h hq₂h]; congr 1; linear_combination -hxy
  have hdist_e : srvDist c₁e c₂e = θ := by
    rw [srvDist_def, const_vec2_srvInner hq₁e hq₂e]; congr 1; linear_combination -hxy
  have hθ0 : 0 < θ := Real.arccos_pos.mpr (by nlinarith)
  have hθpi : θ < Real.pi := Real.arccos_lt_pi.mpr (by nlinarith)
  have hncol_h := nonnegNoncollinear_of_vec2 hq₁h hq₂h (Or.inl ⟨hx0, hx0⟩)
  have hncol_e := nonnegNoncollinear_of_vec2 hq₁e hq₂e
    (Or.inr ⟨neg_lt_zero.mpr hx0, neg_lt_zero.mpr hx0⟩)
  have hd1 : l2Norm01 (fun t ↦ srvt c₁h t - srvt c₁e t) = 2 * x := by
    rw [const_vec2_l2Norm_sub hq₁h hq₁e, show (x - -x) ^ 2 + (y - y) ^ 2 = (2 * x) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  have hd2 : l2Norm01 (fun t ↦ srvt c₂h t - srvt c₂e t) = 2 * x := by
    rw [const_vec2_l2Norm_sub hq₂h hq₂e, show (x - -x) ^ 2 + (-y - -y) ^ 2 = (2 * x) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  have hw_half : slerpWeight θ (1 / 2) = (2 * x)⁻¹ := by
    have hcos_θ : Real.cos θ = 2 * x ^ 2 - 1 := Real.cos_arccos (by nlinarith) (by nlinarith)
    have hcos_half_sq : Real.cos (θ / 2) ^ 2 = x ^ 2 := by
      have h2 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
        conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul]
      linarith
    have hcos_half : Real.cos (θ / 2) = x := by
      have hnn : 0 ≤ Real.cos (θ / 2) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
      have hrt := congrArg Real.sqrt hcos_half_sq
      rwa [Real.sqrt_sq hnn, Real.sqrt_sq hx0.le] at hrt
    have hsin_θ : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.sin_two_mul]
    rw [slerpWeight_of_sin_ne_zero (Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi).ne',
      show (1 / 2 : ℝ) * θ = θ / 2 by ring, hsin_θ, hcos_half]
    field_simp [(Real.sin_pos_of_pos_of_lt_pi (half_pos hθ0) (by linarith)).ne', hx0.ne']
  have hhalf : (1 / 2 : ℝ) ∈ unitInterval01 := mem_unitInterval01_iff.mpr ⟨by norm_num, by norm_num⟩
  have hgh := (isC1Immersion_preShapeGeodesicCurve hc₁h hc₂h (hdist_h ▸ hθpi) hncol_h hhalf).2
  have hge := (isC1Immersion_preShapeGeodesicCurve hc₁e hc₂e (hdist_e ▸ hθpi) hncol_e hhalf).2
  have hgh_val : ∀ t ∈ unitInterval01,
      srvt (preShapeGeodesicCurve c₁h c₂h (1 / 2)) t = vec2 1 0 := fun t ht ↦ by
    rw [hgh t ht, hdist_h, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hw_half, hq₁h t ht, hq₂h t ht]
    ext i; fin_cases i <;> simp; field_simp [hx0.ne']; ring
  have hge_val : ∀ t ∈ unitInterval01,
      srvt (preShapeGeodesicCurve c₁e c₂e (1 / 2)) t = vec2 (-1) 0 := fun t ht ↦ by
    rw [hge t ht, hdist_e, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hw_half, hq₁e t ht, hq₂e t ht]
    ext i; fin_cases i <;> simp; field_simp [hx0.ne']; ring
  have hmid_l2 : l2Norm01 (fun t ↦ srvt (preShapeGeodesicCurve c₁h c₂h (1 / 2)) t -
      srvt (preShapeGeodesicCurve c₁e c₂e (1 / 2)) t) = 2 := by
    rw [const_vec2_l2Norm_sub hgh_val hge_val,
      show (1 - (-1 : ℝ)) ^ 2 + (0 - 0) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmid_in : (∫ t in (0 : ℝ)..1, ⟪srvt (preShapeGeodesicCurve c₁h c₂h (1 / 2)) t,
      srvt (preShapeGeodesicCurve c₁e c₂e (1 / 2)) t⟫_ℝ) = -1 := by
    have := const_vec2_srvInner hgh_val hge_val; rw [srvInner_def] at this; linarith
  exact ⟨hc₁h, hc₂h, hc₁e, hc₂e, hn₁e, hn₂e, hdist_h, hdist_e, hθpi,
    hncol_h, hncol_e, hd1, hd2, hmid_l2, hmid_in⟩

/-- Erratum counterexample: for genuine $C^1$ immersions with pre-shape geodesic distance
$2\pi/3 < \pi$, the spherical linear interpolation weight $w(1/2) = 1$ yields
$\pi \lVert \gamma_h(1/2) - \gamma_\epsilon(1/2) \rVert_{L^2} = 2\pi > \pi =
\pi \max\{\lVert q_{1, h} - q_{1, \epsilon}\rVert_{L^2},
\lVert q_{2, h} - q_{2, \epsilon}\rVert_{L^2}\}$, falsifying the claimed supremum equality. -/
theorem experiments_geodesic_max_equality_false :
    ∃ c₁h c₂h c₁e c₂e : ℝ → EuclideanSpace ℝ (Fin 2),
      IsC1Immersion 2 c₁h ∧ IsC1Immersion 2 c₂h ∧
      IsC1Immersion 2 c₁e ∧ IsC1Immersion 2 c₂e ∧
      srvDist c₁h c₂h < Real.pi ∧ srvDist c₁e c₂e < Real.pi ∧
      NonnegNoncollinearOn01 (srvt c₁h) (srvt c₂h) ∧
      NonnegNoncollinearOn01 (srvt c₁e) (srvt c₂e) ∧
      let γh : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ srvt (preShapeGeodesicCurve c₁h c₂h τ)
      let γe : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ srvt (preShapeGeodesicCurve c₁e c₂e τ)
      Real.pi * max (l2Norm01 (fun t ↦ srvt c₁h t - srvt c₁e t))
          (l2Norm01 (fun t ↦ srvt c₂h t - srvt c₂e t)) = Real.pi ∧
        Real.pi * l2Norm01 (fun t ↦ γh (1 / 2) t - γe (1 / 2) t) = 2 * Real.pi ∧
        Real.pi * max (l2Norm01 (fun t ↦ srvt c₁h t - srvt c₁e t))
            (l2Norm01 (fun t ↦ srvt c₂h t - srvt c₂e t)) <
          sSup ((fun τ ↦ Real.pi * l2Norm01 (fun t ↦ γh τ t - γe τ t)) '' unitInterval01) := by
  let s3 := Real.sqrt 3 / 2
  have hs3 : (1 / 2 : ℝ) ^ 2 + s3 ^ 2 = 1 := by simp [s3, div_pow]; norm_num
  let c₁h := invSrvt (fun _ ↦ vec2 (1 / 2) s3); let c₂h := invSrvt (fun _ ↦ vec2 (1 / 2) (-s3))
  let c₁e := invSrvt (fun _ ↦ vec2 (-(1 / 2)) s3)
  let c₂e := invSrvt (fun _ ↦ vec2 (-(1 / 2)) (-s3))
  rcases vec2_counterexample_core (by norm_num) (by norm_num) hs3 with
    ⟨hc₁h, hc₂h, hc₁e, hc₂e, hn₁e, hn₂e, hdist_h, hdist_e, hθ_lt,
      hncol_h, hncol_e, hd1, hd2, hmid_l2, _⟩
  let θ := Real.arccos (2 * (1 / 2 : ℝ) ^ 2 - 1)
  have hθ_eq : θ = 2 * Real.pi / 3 := by
    have hcos : 2 * (1 / 2 : ℝ) ^ 2 - 1 = Real.cos (2 * Real.pi / 3) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]; norm_num
    dsimp [θ]; rw [hcos, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  refine ⟨c₁h, c₂h, c₁e, c₂e, hc₁h, hc₂h, hc₁e, hc₂e, hdist_h ▸ hθ_lt, hdist_e ▸ hθ_lt,
    hncol_h, hncol_e, ?_⟩
  intro γh γe
  have hmax_pi : Real.pi * max (l2Norm01 (fun t ↦ srvt c₁h t - srvt c₁e t))
      (l2Norm01 (fun t ↦ srvt c₂h t - srvt c₂e t)) = Real.pi := by
    change Real.pi * max (l2Norm01 (fun t ↦ srvt (invSrvt _) t - srvt (invSrvt _) t))
      (l2Norm01 (fun t ↦ srvt (invSrvt _) t - srvt (invSrvt _) t)) = Real.pi
    rw [hd1, hd2]; norm_num
  have hmid : Real.pi * l2Norm01 (fun t ↦ γh (1 / 2) t - γe (1 / 2) t) = 2 * Real.pi := by
    change Real.pi * l2Norm01 (fun t ↦ srvt (preShapeGeodesicCurve c₁h c₂h (1 / 2)) t -
      srvt (preShapeGeodesicCurve c₁e c₂e (1 / 2)) t) = 2 * Real.pi
    rw [hmid_l2, mul_comm]
  have hcos2 : (Real.cos (θ / 2))⁻¹ = 2 := by
    rw [hθ_eq, show (2 * Real.pi / 3) / 2 = Real.pi / 3 by ring, Real.cos_pi_div_three]; norm_num
  have hbdd : BddAbove ((fun τ ↦ Real.pi * l2Norm01 (fun t ↦ γh τ t - γe τ t)) ''
      unitInterval01) := by
    refine ⟨2 * Real.pi, ?_⟩; rintro _ ⟨τ, hτ, rfl⟩
    have hgh := (isC1Immersion_preShapeGeodesicCurve hc₁h hc₂h (hdist_h ▸ hθ_lt) hncol_h hτ).2
    have hge := (isC1Immersion_preShapeGeodesicCurve hc₁e hc₂e (hdist_e ▸ hθ_lt) hncol_e hτ).2
    have heq_l2 : l2Norm01 (fun t ↦ γh τ t - γe τ t) =
        l2Norm01 (fun t ↦ (slerpWeight θ (1 - τ) • srvt c₁h t + slerpWeight θ τ • srvt c₂h t) -
          (slerpWeight θ (1 - τ) • srvt c₁e t + slerpWeight θ τ • srvt c₂e t)) := by
      rw [l2Norm01_apply, l2Norm01_apply]; congr 1
      refine intervalIntegral.integral_congr ?_; rw [uIcc_01]; intro t ht
      dsimp only [γh, γe]; rw [hgh t ht, hge t ht, hdist_h, hdist_e]
    have hsb := slerp_geodesic_l2_bound (θ_h := θ) (θ_e := θ) (θ_max := θ)
      (continuousOn_srvt hc₁h) (continuousOn_srvt hc₂h)
      (continuousOn_srvt hc₁e) (continuousOn_srvt hc₂e) hn₁e hn₂e
      (Real.arccos_nonneg _) le_rfl hθ_lt hτ
    dsimp only at hsb
    rw [hd1, hd2, max_self, sub_self, sub_self, abs_zero, add_zero, add_zero, hcos2,
      show (2 : ℝ) * (2 * (1 / 2)) = 2 by norm_num] at hsb
    exact (mul_le_mul_of_nonneg_left (heq_l2.trans_le hsb) Real.pi_pos.le).trans_eq (mul_comm _ _)
  have hle_sup := le_csSup hbdd ⟨1 / 2, mem_unitInterval01_iff.mpr ⟨by norm_num, by norm_num⟩, rfl⟩
  dsimp only at hle_sup; rw [hmid] at hle_sup; exact ⟨hmax_pi, hmid, by linarith [Real.pi_pos]⟩

/-- Stronger erratum counterexample: even the endpoint inequality
$\arccos\langle \gamma_h(1/2), \gamma_\epsilon(1/2)\rangle_{L^2} \le
\pi \max\{\lVert q_{1, h} - q_{1, \epsilon}\rVert_{L^2},
\lVert q_{2, h} - q_{2, \epsilon}\rVert_{L^2}\}$ fails when geodesic angles approach $\pi$. -/
theorem experiments_geodesic_arccos_bound_false :
    ∃ c₁h c₂h c₁e c₂e : ℝ → EuclideanSpace ℝ (Fin 2),
      IsC1Immersion 2 c₁h ∧ IsC1Immersion 2 c₂h ∧
      IsC1Immersion 2 c₁e ∧ IsC1Immersion 2 c₂e ∧
      srvDist c₁h c₂h < Real.pi ∧ srvDist c₁e c₂e < Real.pi ∧
      NonnegNoncollinearOn01 (srvt c₁h) (srvt c₂h) ∧
      NonnegNoncollinearOn01 (srvt c₁e) (srvt c₂e) ∧
      let γh : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ srvt (preShapeGeodesicCurve c₁h c₂h τ)
      let γe : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ srvt (preShapeGeodesicCurve c₁e c₂e τ)
      Real.pi * max (l2Norm01 (fun t ↦ srvt c₁h t - srvt c₁e t))
          (l2Norm01 (fun t ↦ srvt c₂h t - srvt c₂e t)) <
        Real.arccos (∫ t in (0 : ℝ)..1, ⟪γh (1 / 2) t, γe (1 / 2) t⟫_ℝ) := by
  let s15 := Real.sqrt 15 / 4
  have hs15 : (1 / 4 : ℝ) ^ 2 + s15 ^ 2 = 1 := by simp [s15, div_pow]; norm_num
  let c₁h := invSrvt (fun _ ↦ vec2 (1 / 4) s15); let c₂h := invSrvt (fun _ ↦ vec2 (1 / 4) (-s15))
  let c₁e := invSrvt (fun _ ↦ vec2 (-(1 / 4)) s15)
  let c₂e := invSrvt (fun _ ↦ vec2 (-(1 / 4)) (-s15))
  rcases vec2_counterexample_core (by norm_num) (by norm_num) hs15 with
    ⟨hc₁h, hc₂h, hc₁e, hc₂e, _, _, hdist_h, hdist_e, hθ_lt,
      hncol_h, hncol_e, hd1, hd2, _, hmid_in⟩
  refine ⟨c₁h, c₂h, c₁e, c₂e, hc₁h, hc₂h, hc₁e, hc₂e, hdist_h ▸ hθ_lt, hdist_e ▸ hθ_lt,
    hncol_h, hncol_e, ?_⟩
  intro γh γe
  change Real.pi * max (l2Norm01 (fun t ↦ srvt c₁h t - srvt c₁e t))
      (l2Norm01 (fun t ↦ srvt c₂h t - srvt c₂e t)) <
    Real.arccos (∫ t in (0 : ℝ)..1, ⟪srvt (preShapeGeodesicCurve c₁h c₂h (1 / 2)) t,
      srvt (preShapeGeodesicCurve c₁e c₂e (1 / 2)) t⟫_ℝ)
  rw [hd1, hd2, hmid_in, Real.arccos_neg_one, max_self]; linarith [Real.pi_pos]


end Papers.arxiv_2103_16537
