module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanat Biswas, Li Qiao, Andrew Dempster, "A
   Novel a priori State Computation Strategy for the Unscented Kalman Filter to Improve
   Computational Efficiency", arXiv:1608.05497 (v1), https://arxiv.org/abs/1608.05497, DOI:
   https://doi.org/10.1109/TAC.2016.2599291. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.ExistsUnique
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computation Complexity Analysis for UKF, SPUKF, and ESPUKF

Formalization of the operation-count and worst-case polynomial complexity bounds, percentage
computation time reductions, and state-dimension crossover polynomials comparing the Unscented
Kalman Filter (UKF), the Single Propagation Unscented Kalman Filter (SPUKF), and the Extrapolated
Single Propagation Unscented Kalman Filter (ESPUKF).

## Main declarations

* `Papers.arxiv_1608_05497.OperationCosts`, `Papers.arxiv_1608_05497.unitOperationCosts`:
  elementary scalar, vector, and matrix operation costs bounded in multiples of `t_max`, with a
  concrete unit-cost realization establishing non-vacuity and tightness for all `(n, h, j)`.
* `Papers.arxiv_1608_05497.OperationCosts.tRK`,
  `Papers.arxiv_1608_05497.OperationCosts.tJacobian`,
  `Papers.arxiv_1608_05497.OperationCosts.tMatExp`,
  `Papers.arxiv_1608_05497.OperationCosts.tUKF`,
  `Papers.arxiv_1608_05497.OperationCosts.tSP`,
  `Papers.arxiv_1608_05497.OperationCosts.tN2`,
  `Papers.arxiv_1608_05497.OperationCosts.tESP`:
  exact algorithm operation times for RK4 integration, numerical Jacobian evaluation, matrix
  exponential calculation, UKF, SPUKF, the second-level Richardson term, and ESPUKF.
* `Papers.arxiv_1608_05497.maxTimeUKF`, `Papers.arxiv_1608_05497.maxTimeSP`,
  `Papers.arxiv_1608_05497.maxTimeESP`:
  worst-case complexity polynomials and upper-bound theorems `tUKF_le`, `tSP_le`, `tN2_le`,
  `tESP_le_tight`, and `tESP_le`.
* `Papers.arxiv_1608_05497.efficiencyReduction`,
  `Papers.arxiv_1608_05497.worstCaseEfficiencySP`,
  `Papers.arxiv_1608_05497.worstCaseEfficiencyESP`,
  `Papers.arxiv_1608_05497.crossoverPolySP`,
  `Papers.arxiv_1608_05497.crossoverPolyESP`:
  percentage efficiency reductions, crossover polynomials, existence and uniqueness of positive
  crossover roots (`existsUnique_pos_root_crossoverPolySP`,
  `existsUnique_pos_root_crossoverPolyESP`), and `pos_root_crossoverPolyESP_lt_SP`.

## Source correspondence

* Section IV (`complexity.tex`, `arXiv:1608.05497v1`, eqs. (44)–(56)): `OperationCosts`,
  `tRK_le`, `tJacobian_le`, `tMatExp_le`, `tUKF_le`.
* Section IV-A (eqs. (57)–(62)): `tSP_le`, `efficiencyReduction_maxTimeSP_eq`,
  `maxTimeSP_lt_maxTimeUKF_iff`, `existsUnique_pos_root_crossoverPolySP`.
* Section IV-B (eqs. (63)–(68)): `tN2_le`, `tESP_le_tight`, `tESP_le`,
  `efficiencyReduction_maxTimeESP_eq`, `maxTimeESP_lt_maxTimeUKF_iff`,
  `existsUnique_pos_root_crossoverPolyESP`, `pos_root_crossoverPolyESP_lt_SP`.

## Formalization notes

* In `complexity.tex`, eq. (64) writes `(3n^3 + 3n^2 + (j+5)n + j + 1) t_max` instead of the
  tight bound `(3n^3 + 3n^2 + (j+5)n + 1) t_max`, and eqs. (65)–(66) write `(13h + 3j + 4)n`
  instead of `(13h + j + 5)n`; `tN2_le` and `tESP_le_tight` prove the tight bounds for all
  `j : ℕ`, while `tESP_le` proves the printed bound under the sharp guard `1 ≤ c.j` (at `j = 0`,
  `unitOperationCosts 1 1 0` gives `58 > 57`). Eq. (68) also has a typographical `k` for `j` in
  its numerator.
-/

namespace Papers.arxiv_1608_05497

public section

/-! ### Elementary Operation Costs -/

/-- Elementary operation costs and structural upper bounds for propagating `2 * n + 1` state
vectors across `h` fourth-order Runge–Kutta steps when evaluating the dynamics requires at most
`j` basic scalar operations, bounded in multiples of the unit scalar operation time `t_max`.
Fields: state dimension `n`, RK4 steps `h`, dynamics scalar operation count `j`, dynamics
evaluation time `t_f`, `n × n` matrix multiplication `t_mm`, `n × n` by `n × 1` matrix-vector
multiplication `t_m`, vector addition `t_a`, scalar-vector multiplication `t_ms`, vector-scalar
division `t_md`, `n × n` eigen-decomposition `t_diag`, scalar addition `t_sa`, scalar
multiplication `t_sm`, scalar division `t_sd`, scalar exponential `t_exp`, unit scalar operation
bound `t_max`, nonnegativity fields (`ht_*_nonneg`), scalar bounds (`ht_sa`, `ht_sm`, `ht_sd`,
`ht_exp`), matrix/dynamics bounds (`ht_mm`, `ht_m`, `ht_diag`, `ht_f`), and vector operation
decompositions (`ht_a`, `ht_ms`, `ht_md`). -/
@[ext]
structure OperationCosts where
  /-- State dimension $n$. -/
  n : ℕ
  /-- Number of RK4 integration steps $h$ per filter prediction interval. -/
  h : ℕ
  /-- Scalar arithmetic operation count $j$ of one evaluation of the dynamics $f$. -/
  j : ℕ
  /-- Computation time $t_f$ of a single evaluation of the continuous-time dynamics $f$. -/
  t_f : ℝ
  /-- Computation time $t_{mm}$ of an $n \times n$ matrix-matrix product. -/
  t_mm : ℝ
  /-- Computation time $t_m$ of an $n \times n$ by $n \times 1$ matrix-vector product. -/
  t_m : ℝ
  /-- Computation time $t_a$ of an $n$-dimensional vector addition. -/
  t_a : ℝ
  /-- Computation time $t_{ms}$ of scalar-vector multiplication in $\mathbb{R}^n$. -/
  t_ms : ℝ
  /-- Computation time $t_{md}$ of vector-scalar division in $\mathbb{R}^n$. -/
  t_md : ℝ
  /-- Computation time $t_{\mathrm{diag}}$ of an $n \times n$ eigendecomposition. -/
  t_diag : ℝ
  /-- Computation time $t_{sa}$ of a scalar addition. -/
  t_sa : ℝ
  /-- Computation time $t_{sm}$ of a scalar multiplication. -/
  t_sm : ℝ
  /-- Computation time $t_{sd}$ of a scalar division. -/
  t_sd : ℝ
  /-- Computation time $t_{\exp}$ of a scalar exponential evaluation. -/
  t_exp : ℝ
  /-- Uniform worst-case scalar operation cost upper bound $t_{\max}$. -/
  t_max : ℝ
  ht_max : 0 ≤ t_max
  ht_sa_nonneg : 0 ≤ t_sa
  ht_sm_nonneg : 0 ≤ t_sm
  ht_sd_nonneg : 0 ≤ t_sd
  ht_exp_nonneg : 0 ≤ t_exp
  ht_f_nonneg : 0 ≤ t_f
  ht_mm_nonneg : 0 ≤ t_mm
  ht_m_nonneg : 0 ≤ t_m
  ht_diag_nonneg : 0 ≤ t_diag
  ht_sa : t_sa ≤ t_max
  ht_sm : t_sm ≤ t_max
  ht_sd : t_sd ≤ t_max
  ht_exp : t_exp ≤ t_max
  ht_mm : t_mm ≤ (n : ℝ) ^ 3 * t_max
  ht_m : t_m ≤ (n : ℝ) ^ 2 * t_max
  ht_diag : t_diag ≤ (n : ℝ) ^ 3 * t_max
  ht_a : t_a = (n : ℝ) * t_sa
  ht_ms : t_ms = (n : ℝ) * t_sm
  ht_md : t_md = t_sd + (n : ℝ) * t_sm
  ht_f : t_f ≤ (j : ℝ) * t_max

/-- Concrete worst-case unit-cost instantiation (`t_max = 1`) for arbitrary `(n, h, j)`, proving
that `OperationCosts` is jointly inhabited and all structural upper bounds are attainable. -/
@[expose] def unitOperationCosts (n h j : ℕ) : OperationCosts where
  n := n; h := h; j := j
  t_f := (j : ℝ); t_mm := (n : ℝ) ^ 3; t_m := (n : ℝ) ^ 2
  t_a := (n : ℝ); t_ms := (n : ℝ); t_md := 1 + (n : ℝ); t_diag := (n : ℝ) ^ 3
  t_sa := 1; t_sm := 1; t_sd := 1; t_exp := 1; t_max := 1
  ht_max := zero_le_one; ht_sa_nonneg := zero_le_one; ht_sm_nonneg := zero_le_one
  ht_sd_nonneg := zero_le_one; ht_exp_nonneg := zero_le_one
  ht_f_nonneg := Nat.cast_nonneg j
  ht_mm_nonneg := by positivity
  ht_m_nonneg := by positivity
  ht_diag_nonneg := by positivity
  ht_sa := le_rfl; ht_sm := le_rfl; ht_sd := le_rfl; ht_exp := le_rfl
  ht_mm := by simp
  ht_m := by simp
  ht_diag := by simp
  ht_a := by simp
  ht_ms := by simp
  ht_md := by simp
  ht_f := by simp

@[simp] theorem unitOperationCosts_n (n h j : ℕ) : (unitOperationCosts n h j).n = n := rfl
@[simp] theorem unitOperationCosts_h (n h j : ℕ) : (unitOperationCosts n h j).h = h := rfl
@[simp] theorem unitOperationCosts_j (n h j : ℕ) : (unitOperationCosts n h j).j = j := rfl
@[simp] theorem unitOperationCosts_t_max (n h j : ℕ) : (unitOperationCosts n h j).t_max = 1 := rfl

/-- Nonnegativity of vector addition time `c.t_a`. -/
theorem OperationCosts.t_a_nonneg (c : OperationCosts) : 0 ≤ c.t_a := by
  rw [c.ht_a]; exact mul_nonneg (Nat.cast_nonneg c.n) c.ht_sa_nonneg

/-- Nonnegativity of scalar-vector multiplication time `c.t_ms`. -/
theorem OperationCosts.t_ms_nonneg (c : OperationCosts) : 0 ≤ c.t_ms := by
  rw [c.ht_ms]; exact mul_nonneg (Nat.cast_nonneg c.n) c.ht_sm_nonneg

/-- Nonnegativity of vector-scalar division time `c.t_md`. -/
theorem OperationCosts.t_md_nonneg (c : OperationCosts) : 0 ≤ c.t_md := by
  rw [c.ht_md]; exact add_nonneg c.ht_sd_nonneg (mul_nonneg (Nat.cast_nonneg c.n) c.ht_sm_nonneg)

/-- Upper bound `c.t_a ≤ n * c.t_max` on vector addition time. -/
theorem OperationCosts.t_a_le (c : OperationCosts) : c.t_a ≤ (c.n : ℝ) * c.t_max := by
  rw [c.ht_a]; exact mul_le_mul_of_nonneg_left c.ht_sa (Nat.cast_nonneg c.n)

/-- Upper bound `c.t_ms ≤ n * c.t_max` on scalar-vector multiplication time. -/
theorem OperationCosts.t_ms_le (c : OperationCosts) : c.t_ms ≤ (c.n : ℝ) * c.t_max := by
  rw [c.ht_ms]; exact mul_le_mul_of_nonneg_left c.ht_sm (Nat.cast_nonneg c.n)

/-- Upper bound `c.t_md ≤ (n + 1) * c.t_max` on vector-scalar division time. -/
theorem OperationCosts.t_md_le (c : OperationCosts) :
    c.t_md ≤ ((c.n : ℝ) + 1) * c.t_max := by
  rw [c.ht_md]
  have hmul := mul_le_mul_of_nonneg_left c.ht_sm (Nat.cast_nonneg c.n)
  linarith [c.ht_sd]

/-! ### Algorithm Operation Times and Worst-Case Polynomial Bounds -/

/-- Computation time for one step of the fourth-order Runge–Kutta integrator. -/
@[expose] def OperationCosts.tRK (c : OperationCosts) : ℝ :=
  4 * c.t_f + 3 * c.t_sa + 6 * c.t_ms + 7 * c.t_a + 2 * c.t_sd

@[simp] theorem OperationCosts.tRK_apply (c : OperationCosts) :
    c.tRK = 4 * c.t_f + 3 * c.t_sa + 6 * c.t_ms + 7 * c.t_a + 2 * c.t_sd := rfl

/-- Computation time for numerical Jacobian evaluation. -/
@[expose] def OperationCosts.tJacobian (c : OperationCosts) : ℝ :=
  (c.n : ℝ) * c.t_f + (c.n : ℝ) * c.t_a + (c.n : ℝ) * c.t_md + (c.n : ℝ) * c.t_sa

@[simp] theorem OperationCosts.tJacobian_apply (c : OperationCosts) :
    c.tJacobian =
      (c.n : ℝ) * c.t_f + (c.n : ℝ) * c.t_a + (c.n : ℝ) * c.t_md + (c.n : ℝ) * c.t_sa := rfl

/-- Computation time for the matrix exponential of an `n × n` matrix via eigen-decomposition. -/
@[expose] def OperationCosts.tMatExp (c : OperationCosts) : ℝ :=
  c.t_diag + (c.n : ℝ) * c.t_exp + 2 * c.t_mm

@[simp] theorem OperationCosts.tMatExp_apply (c : OperationCosts) :
    c.tMatExp = c.t_diag + (c.n : ℝ) * c.t_exp + 2 * c.t_mm := rfl

/-- Computation time required to propagate `2 * n + 1` sigma points in the standard UKF. -/
@[expose] def OperationCosts.tUKF (c : OperationCosts) : ℝ :=
  (c.h : ℝ) * (2 * (c.n : ℝ) + 1) * c.tRK

@[simp] theorem OperationCosts.tUKF_apply (c : OperationCosts) :
    c.tUKF = (c.h : ℝ) * (2 * (c.n : ℝ) + 1) * c.tRK := rfl

/-- Computation time required to propagate `2 * n + 1` sigma points in the SPUKF. -/
@[expose] def OperationCosts.tSP (c : OperationCosts) : ℝ :=
  (c.h : ℝ) * c.tRK + c.tJacobian + c.tMatExp +
    2 * (c.n : ℝ) * c.t_m + 2 * (c.n : ℝ) * c.t_a

@[simp] theorem OperationCosts.tSP_apply (c : OperationCosts) :
    c.tSP = (c.h : ℝ) * c.tRK + c.tJacobian + c.tMatExp +
      2 * (c.n : ℝ) * c.t_m + 2 * (c.n : ℝ) * c.t_a := rfl

/-- Computation time required for a half-step propagation evaluation `N_2(ΔY_i / 2)` in ESPUKF. -/
@[expose] def OperationCosts.tN2 (c : OperationCosts) : ℝ :=
  c.t_md + c.t_a + c.t_m + c.tJacobian + c.tMatExp

@[simp] theorem OperationCosts.tN2_apply (c : OperationCosts) :
    c.tN2 = c.t_md + c.t_a + c.t_m + c.tJacobian + c.tMatExp := rfl

/-- Computation time required to propagate `2 * n + 1` sigma points in the ESPUKF. -/
@[expose] def OperationCosts.tESP (c : OperationCosts) : ℝ :=
  c.tSP + 2 * (c.n : ℝ) * c.tN2 + 2 * (c.n : ℝ) * c.t_ms + 2 * (c.n : ℝ) * c.t_a

@[simp] theorem OperationCosts.tESP_apply (c : OperationCosts) :
    c.tESP = c.tSP + 2 * (c.n : ℝ) * c.tN2 + 2 * (c.n : ℝ) * c.t_ms + 2 * (c.n : ℝ) * c.t_a := rfl

/-- Worst-case UKF propagation complexity polynomial `26 h x^2 + (8 h j + 23 h) x + 4 h j + 5 h`. -/
@[expose] def maxTimeUKF (x : ℝ) (h j : ℕ) : ℝ :=
  26 * (h : ℝ) * x ^ 2 + (8 * (h : ℝ) * (j : ℝ) + 23 * (h : ℝ)) * x +
    4 * (h : ℝ) * (j : ℝ) + 5 * (h : ℝ)

@[simp] theorem maxTimeUKF_apply (x : ℝ) (h j : ℕ) :
    maxTimeUKF x h j =
      26 * (h : ℝ) * x ^ 2 + (8 * (h : ℝ) * (j : ℝ) + 23 * (h : ℝ)) * x +
        4 * (h : ℝ) * (j : ℝ) + 5 * (h : ℝ) := rfl

/-- Worst-case SPUKF propagation complexity polynomial
`5 x^3 + 4 x^2 + (13 h + j + 3) x + 4 h j + 5 h`. -/
@[expose] def maxTimeSP (x : ℝ) (h j : ℕ) : ℝ :=
  5 * x ^ 3 + 4 * x ^ 2 + (13 * (h : ℝ) + (j : ℝ) + 3) * x +
    4 * (h : ℝ) * (j : ℝ) + 5 * (h : ℝ)

@[simp] theorem maxTimeSP_apply (x : ℝ) (h j : ℕ) :
    maxTimeSP x h j =
      5 * x ^ 3 + 4 * x ^ 2 + (13 * (h : ℝ) + (j : ℝ) + 3) * x +
        4 * (h : ℝ) * (j : ℝ) + 5 * (h : ℝ) := rfl

/-- Worst-case ESPUKF propagation complexity polynomial
`6 x^4 + 11 x^3 + (2 j + 18) x^2 + (13 h + 3 j + 4) x + 4 h j + 5 h`. -/
@[expose] def maxTimeESP (x : ℝ) (h j : ℕ) : ℝ :=
  6 * x ^ 4 + 11 * x ^ 3 + (2 * (j : ℝ) + 18) * x ^ 2 +
    (13 * (h : ℝ) + 3 * (j : ℝ) + 4) * x + 4 * (h : ℝ) * (j : ℝ) + 5 * (h : ℝ)

@[simp] theorem maxTimeESP_apply (x : ℝ) (h j : ℕ) :
    maxTimeESP x h j =
      6 * x ^ 4 + 11 * x ^ 3 + (2 * (j : ℝ) + 18) * x ^ 2 +
        (13 * (h : ℝ) + 3 * (j : ℝ) + 4) * x + 4 * (h : ℝ) * (j : ℝ) + 5 * (h : ℝ) := rfl

/-- Upper bound `c.tRK ≤ (13 * n + 4 * j + 5) * c.t_max` on single-step RK4 time. -/
theorem OperationCosts.tRK_le (c : OperationCosts) :
    c.tRK ≤ (13 * (c.n : ℝ) + 4 * (c.j : ℝ) + 5) * c.t_max := by
  simp only [tRK_apply]
  linarith [c.ht_f, c.ht_sa, c.t_ms_le, c.t_a_le, c.ht_sd]

/-- Upper bound `c.tJacobian ≤ (2 * n ^ 2 + (j + 2) * n) * c.t_max` on Jacobian evaluation time. -/
theorem OperationCosts.tJacobian_le (c : OperationCosts) :
    c.tJacobian ≤ (2 * (c.n : ℝ) ^ 2 + ((c.j : ℝ) + 2) * (c.n : ℝ)) * c.t_max := by
  simp only [tJacobian_apply]
  have hn : 0 ≤ (c.n : ℝ) := Nat.cast_nonneg c.n
  have h1 := mul_le_mul_of_nonneg_left c.ht_f hn
  have h2 := mul_le_mul_of_nonneg_left c.t_a_le hn
  have h3 := mul_le_mul_of_nonneg_left c.t_md_le hn
  have h4 := mul_le_mul_of_nonneg_left c.ht_sa hn
  linarith

/-- Upper bound `c.tMatExp ≤ (3 * n ^ 3 + n) * c.t_max` on matrix exponential evaluation time. -/
theorem OperationCosts.tMatExp_le (c : OperationCosts) :
    c.tMatExp ≤ (3 * (c.n : ℝ) ^ 3 + (c.n : ℝ)) * c.t_max := by
  simp only [tMatExp_apply]
  have h2 := mul_le_mul_of_nonneg_left c.ht_exp (Nat.cast_nonneg c.n)
  linarith [c.ht_diag, c.ht_mm]

/-- Worst-case polynomial upper bound `c.tUKF ≤ maxTimeUKF c.n c.h c.j * c.t_max` on UKF state
propagation time. -/
theorem OperationCosts.tUKF_le (c : OperationCosts) :
    c.tUKF ≤ maxTimeUKF c.n c.h c.j * c.t_max := by
  simp only [tUKF_apply, maxTimeUKF_apply]
  have hmul := mul_le_mul_of_nonneg_left c.tRK_le
    (show 0 ≤ (c.h : ℝ) * (2 * (c.n : ℝ) + 1) by positivity)
  linarith

/-- Worst-case polynomial upper bound `c.tSP ≤ maxTimeSP c.n c.h c.j * c.t_max` on SPUKF state
propagation time. -/
theorem OperationCosts.tSP_le (c : OperationCosts) :
    c.tSP ≤ maxTimeSP c.n c.h c.j * c.t_max := by
  simp only [tSP_apply, maxTimeSP_apply]
  have h1 := mul_le_mul_of_nonneg_left c.tRK_le (Nat.cast_nonneg c.h)
  have h4 := mul_le_mul_of_nonneg_left c.ht_m (show 0 ≤ 2 * (c.n : ℝ) by positivity)
  have h5 := mul_le_mul_of_nonneg_left c.t_a_le (show 0 ≤ 2 * (c.n : ℝ) by positivity)
  linarith [c.tJacobian_le, c.tMatExp_le]

/-- Upper bound `c.tN2 ≤ (3 * n ^ 3 + 3 * n ^ 2 + (j + 5) * n + 1) * c.t_max` on the second-level
Richardson propagation term `c.tN2`. -/
theorem OperationCosts.tN2_le (c : OperationCosts) :
    c.tN2 ≤ (3 * (c.n : ℝ) ^ 3 + 3 * (c.n : ℝ) ^ 2 +
      ((c.j : ℝ) + 5) * (c.n : ℝ) + 1) * c.t_max := by
  simp only [tN2_apply]
  linarith [c.t_md_le, c.t_a_le, c.ht_m, c.tJacobian_le, c.tMatExp_le]

/-- Sharp polynomial upper bound on ESPUKF propagation time valid for all `c : OperationCosts`. -/
theorem OperationCosts.tESP_le_tight (c : OperationCosts) :
    c.tESP ≤ (6 * (c.n : ℝ) ^ 4 + 11 * (c.n : ℝ) ^ 3 +
      (2 * (c.j : ℝ) + 18) * (c.n : ℝ) ^ 2 +
      (13 * (c.h : ℝ) + (c.j : ℝ) + 5) * (c.n : ℝ) +
      4 * (c.h : ℝ) * (c.j : ℝ) + 5 * (c.h : ℝ)) * c.t_max := by
  simp only [tESP_apply]
  have h1 := c.tSP_le
  simp only [maxTimeSP_apply] at h1
  have h2n : 0 ≤ 2 * (c.n : ℝ) := by positivity
  have h2 := mul_le_mul_of_nonneg_left c.tN2_le h2n
  have h3 := mul_le_mul_of_nonneg_left c.t_ms_le h2n
  have h4 := mul_le_mul_of_nonneg_left c.t_a_le h2n
  linarith

/-- Worst-case polynomial upper bound `c.tESP ≤ maxTimeESP c.n c.h c.j * c.t_max` on ESPUKF state
propagation time when the dynamics evaluation uses at least `1 ≤ c.j` basic scalar operations. -/
theorem OperationCosts.tESP_le (c : OperationCosts) (hj : 1 ≤ c.j) :
    c.tESP ≤ maxTimeESP c.n c.h c.j * c.t_max := by
  have htight := c.tESP_le_tight
  simp only [maxTimeESP_apply]
  have hjR : (1 : ℝ) ≤ (c.j : ℝ) := Nat.one_le_cast.mpr hj
  have hnonneg : 0 ≤ (2 * (c.j : ℝ) - 1) * (c.n : ℝ) * c.t_max :=
    mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg c.n)) c.ht_max
  linarith

/-- Sharpness of `maxTimeUKF` on `unitOperationCosts`. -/
theorem tUKF_unitOperationCosts (n h j : ℕ) :
    (unitOperationCosts n h j).tUKF = maxTimeUKF n h j := by
  simp [unitOperationCosts]; ring

/-- Sharpness of `maxTimeSP` on `unitOperationCosts`. -/
theorem tSP_unitOperationCosts (n h j : ℕ) :
    (unitOperationCosts n h j).tSP = maxTimeSP n h j := by
  simp [unitOperationCosts]; ring

/-! ### Percentage Efficiency Reductions and Crossover Polynomials -/

/-- Percentage computation time reduction `(tBase - tAlg) / tBase * 100` relative to `tBase`. -/
@[expose] noncomputable def efficiencyReduction (tBase tAlg : ℝ) : ℝ :=
  (tBase - tAlg) / tBase * 100

@[simp] theorem efficiencyReduction_apply (tBase tAlg : ℝ) :
    efficiencyReduction tBase tAlg = (tBase - tAlg) / tBase * 100 := rfl

/-- Worst-case percentage computation time reduction `C_SP` of SPUKF relative to UKF. -/
@[expose] noncomputable def worstCaseEfficiencySP (x : ℝ) (h j : ℕ) : ℝ :=
  ((26 * (h : ℝ) - 4) * x ^ 2 +
    (8 * (h : ℝ) * (j : ℝ) + 10 * (h : ℝ) - (j : ℝ) - 3) * x - 5 * x ^ 3) /
    maxTimeUKF x h j * 100

@[simp] theorem worstCaseEfficiencySP_apply (x : ℝ) (h j : ℕ) :
    worstCaseEfficiencySP x h j =
      ((26 * (h : ℝ) - 4) * x ^ 2 +
        (8 * (h : ℝ) * (j : ℝ) + 10 * (h : ℝ) - (j : ℝ) - 3) * x - 5 * x ^ 3) /
        maxTimeUKF x h j * 100 := rfl

/-- Worst-case percentage computation time reduction `C_ESP` of ESPUKF relative to UKF. -/
@[expose] noncomputable def worstCaseEfficiencyESP (x : ℝ) (h j : ℕ) : ℝ :=
  ((26 * (h : ℝ) - 2 * (j : ℝ) - 18) * x ^ 2 +
    (8 * (h : ℝ) * (j : ℝ) + 10 * (h : ℝ) - 3 * (j : ℝ) - 4) * x -
    6 * x ^ 4 - 11 * x ^ 3) / maxTimeUKF x h j * 100

@[simp] theorem worstCaseEfficiencyESP_apply (x : ℝ) (h j : ℕ) :
    worstCaseEfficiencyESP x h j =
      ((26 * (h : ℝ) - 2 * (j : ℝ) - 18) * x ^ 2 +
        (8 * (h : ℝ) * (j : ℝ) + 10 * (h : ℝ) - 3 * (j : ℝ) - 4) * x -
        6 * x ^ 4 - 11 * x ^ 3) / maxTimeUKF x h j * 100 := rfl

/-- Exact polynomial identity equating `efficiencyReduction (maxTimeUKF x h j) (maxTimeSP x h j)`
with `worstCaseEfficiencySP x h j`. -/
theorem efficiencyReduction_maxTimeSP_eq (x : ℝ) (h j : ℕ) :
    efficiencyReduction (maxTimeUKF x h j) (maxTimeSP x h j) =
      worstCaseEfficiencySP x h j := by
  simp only [efficiencyReduction_apply, worstCaseEfficiencySP_apply,
    maxTimeUKF_apply, maxTimeSP_apply]
  congr 2; ring

/-- Exact polynomial identity equating `efficiencyReduction (maxTimeUKF x h j) (maxTimeESP x h j)`
with `worstCaseEfficiencyESP x h j`. -/
theorem efficiencyReduction_maxTimeESP_eq (x : ℝ) (h j : ℕ) :
    efficiencyReduction (maxTimeUKF x h j) (maxTimeESP x h j) =
      worstCaseEfficiencyESP x h j := by
  simp only [efficiencyReduction_apply, worstCaseEfficiencyESP_apply,
    maxTimeUKF_apply, maxTimeESP_apply]
  congr 2; ring

/-- Crossover cubic polynomial `5 x^3 - (26 h - 4) x^2 - (8 h j + 10 h - j - 3) x` whose positive
root marks the state-dimension limit where SPUKF worst-case time equals UKF worst-case time. -/
@[expose] def crossoverPolySP (x : ℝ) (h j : ℕ) : ℝ :=
  5 * x ^ 3 - (26 * (h : ℝ) - 4) * x ^ 2 -
    (8 * (h : ℝ) * (j : ℝ) + 10 * (h : ℝ) - (j : ℝ) - 3) * x

@[simp] theorem crossoverPolySP_apply (x : ℝ) (h j : ℕ) :
    crossoverPolySP x h j =
      5 * x ^ 3 - (26 * (h : ℝ) - 4) * x ^ 2 -
        (8 * (h : ℝ) * (j : ℝ) + 10 * (h : ℝ) - (j : ℝ) - 3) * x := rfl

/-- Crossover quartic polynomial
`6 x^4 + 11 x^3 - (26 h - 2 j - 18) x^2 - (8 h j + 10 h - 3 j - 4) x` whose positive root marks
the state-dimension limit where ESPUKF worst-case time equals UKF worst-case time. -/
@[expose] def crossoverPolyESP (x : ℝ) (h j : ℕ) : ℝ :=
  6 * x ^ 4 + 11 * x ^ 3 - (26 * (h : ℝ) - 2 * (j : ℝ) - 18) * x ^ 2 -
    (8 * (h : ℝ) * (j : ℝ) + 10 * (h : ℝ) - 3 * (j : ℝ) - 4) * x

@[simp] theorem crossoverPolyESP_apply (x : ℝ) (h j : ℕ) :
    crossoverPolyESP x h j =
      6 * x ^ 4 + 11 * x ^ 3 - (26 * (h : ℝ) - 2 * (j : ℝ) - 18) * x ^ 2 -
        (8 * (h : ℝ) * (j : ℝ) + 10 * (h : ℝ) - 3 * (j : ℝ) - 4) * x := rfl

/-- SPUKF worst-case time is strictly smaller than UKF worst-case time iff `crossoverPolySP` is
strictly negative. -/
theorem maxTimeSP_lt_maxTimeUKF_iff (x : ℝ) (h j : ℕ) :
    maxTimeSP x h j < maxTimeUKF x h j ↔ crossoverPolySP x h j < 0 := by
  simp only [maxTimeSP_apply, maxTimeUKF_apply, crossoverPolySP_apply]
  constructor <;> intro hlt <;> linarith

/-- ESPUKF worst-case time is strictly smaller than UKF worst-case time iff `crossoverPolyESP` is
strictly negative. -/
theorem maxTimeESP_lt_maxTimeUKF_iff (x : ℝ) (h j : ℕ) :
    maxTimeESP x h j < maxTimeUKF x h j ↔ crossoverPolyESP x h j < 0 := by
  simp only [maxTimeESP_apply, maxTimeUKF_apply, crossoverPolyESP_apply]
  constructor <;> intro hlt <;> linarith

private lemma coeff_sp_b_pos {h : ℕ} (hh : 1 ≤ h) : 0 < 26 * (h : ℝ) - 4 := by
  have : (1 : ℝ) ≤ (h : ℝ) := Nat.one_le_cast.mpr hh; linarith

private lemma coeff_sp_c_pos {h j : ℕ} (hh : 1 ≤ h) (hj : 1 ≤ j) :
    0 < 8 * (h : ℝ) * (j : ℝ) + 10 * (h : ℝ) - (j : ℝ) - 3 := by
  have hhR : (1 : ℝ) ≤ (h : ℝ) := Nat.one_le_cast.mpr hh
  have hjR : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
  nlinarith

private lemma crossoverPolySP_factor (x : ℝ) (h j : ℕ) :
    crossoverPolySP x h j =
      x * (5 * x ^ 2 - (26 * (h : ℝ) - 4) * x -
        (8 * (h : ℝ) * (j : ℝ) + 10 * (h : ℝ) - (j : ℝ) - 3)) := by
  simp only [crossoverPolySP_apply]; ring

/-- Any positive root `x > 0` of `crossoverPolySP x h j = 0` for `1 ≤ h` and `1 ≤ j` satisfies
`1 < x`. -/
theorem one_lt_of_crossoverPolySP_eq_zero {h j : ℕ} (hh : 1 ≤ h) (hj : 1 ≤ j)
    {x : ℝ} (hx : 0 < x) (hroot : crossoverPolySP x h j = 0) : 1 < x := by
  rw [crossoverPolySP_factor] at hroot
  have hq : 5 * x ^ 2 - (26 * (h : ℝ) - 4) * x -
      (8 * (h : ℝ) * (j : ℝ) + 10 * (h : ℝ) - (j : ℝ) - 3) = 0 :=
    (mul_eq_zero.mp hroot).resolve_left hx.ne'
  have hhR : (1 : ℝ) ≤ (h : ℝ) := Nat.one_le_cast.mpr hh
  have hjR : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
  have hb : 0 < 26 * (h : ℝ) - 4 := coeff_sp_b_pos hh
  by_contra hle; push Not at hle
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  nlinarith

/-- For `1 ≤ h` and `1 ≤ j`, there exists a unique positive real root `x > 0` of
`crossoverPolySP x h j = 0` (and this root satisfies `1 < x`). -/
theorem existsUnique_pos_root_crossoverPolySP (h j : ℕ) (hh : 1 ≤ h) (hj : 1 ≤ j) :
    ∃! x : ℝ, 0 < x ∧ crossoverPolySP x h j = 0 := by
  set b : ℝ := 26 * (h : ℝ) - 4
  set c : ℝ := 8 * (h : ℝ) * (j : ℝ) + 10 * (h : ℝ) - (j : ℝ) - 3
  have hb : 0 < b := coeff_sp_b_pos hh
  have hc : 0 < c := coeff_sp_c_pos hh hj
  have hd : 0 ≤ b ^ 2 + 20 * c := by positivity
  set r : ℝ := (b + Real.sqrt (b ^ 2 + 20 * c)) / 10
  have hr_pos : 0 < r := by
    have hs : 0 ≤ Real.sqrt (b ^ 2 + 20 * c) := Real.sqrt_nonneg _; dsimp [r]; linarith
  have hr_quad : 5 * r ^ 2 - b * r - c = 0 := by
    have hsq : Real.sqrt (b ^ 2 + 20 * c) ^ 2 = b ^ 2 + 20 * c := Real.sq_sqrt hd
    dsimp [r]; linear_combination (1 / 20 : ℝ) * hsq
  refine ⟨r, ⟨hr_pos, ?_⟩, ?_⟩
  · rw [crossoverPolySP_factor]; exact mul_eq_zero.mpr (Or.inr hr_quad)
  · rintro y ⟨hy_pos, hy_root⟩
    rw [crossoverPolySP_factor] at hy_root
    have hy_quad : 5 * y ^ 2 - b * y - c = 0 :=
      (mul_eq_zero.mp hy_root).resolve_left hy_pos.ne'
    have hdiff : (y - r) * (5 * (y + r) - b) = 0 := by linear_combination hy_quad - hr_quad
    rcases mul_eq_zero.mp hdiff with hsub | hsum
    · exact sub_eq_zero.mp hsub
    · exfalso
      have hy5 : b < 5 * y := by nlinarith
      have hr5 : b < 5 * r := by nlinarith
      linarith

private lemma coeff_esp_c_pos {h j : ℕ} (hh : 1 ≤ h) (hj : 1 ≤ j) :
    0 < 8 * (h : ℝ) * (j : ℝ) + 10 * (h : ℝ) - 3 * (j : ℝ) - 4 := by
  have hhR : (1 : ℝ) ≤ (h : ℝ) := Nat.one_le_cast.mpr hh
  have hjR : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
  nlinarith

private def reducedPolyESP (x : ℝ) (h j : ℕ) : ℝ :=
  6 * x ^ 3 + 11 * x ^ 2 - (26 * (h : ℝ) - 2 * (j : ℝ) - 18) * x -
    (8 * (h : ℝ) * (j : ℝ) + 10 * (h : ℝ) - 3 * (j : ℝ) - 4)

private lemma crossoverPolyESP_factor (x : ℝ) (h j : ℕ) :
    crossoverPolyESP x h j = x * reducedPolyESP x h j := by
  simp only [crossoverPolyESP_apply, reducedPolyESP]; ring

private lemma reducedPolyESP_cross_lt {h j : ℕ} (hh : 1 ≤ h) (hj : 1 ≤ j)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    y * reducedPolyESP x h j < x * reducedPolyESP y h j := by
  have hy : 0 < y := lt_trans hx hxy
  have hc := coeff_esp_c_pos hh hj
  have hid : x * reducedPolyESP y h j - y * reducedPolyESP x h j =
      (y - x) * (x * y * (6 * (y + x) + 11) +
        (8 * (h : ℝ) * (j : ℝ) + 10 * (h : ℝ) - 3 * (j : ℝ) - 4)) := by
    simp only [reducedPolyESP]; ring
  have hpos : 0 < x * reducedPolyESP y h j - y * reducedPolyESP x h j := by
    rw [hid]; have hsub : 0 < y - x := sub_pos.mpr hxy; positivity
  linarith

/-- Any positive root `x > 0` of `crossoverPolyESP x h j = 0` for `1 ≤ h` and `1 ≤ j` satisfies
`1 ≤ x`. -/
theorem one_le_of_crossoverPolyESP_eq_zero {h j : ℕ} (hh : 1 ≤ h) (hj : 1 ≤ j)
    {x : ℝ} (hx : 0 < x) (hroot : crossoverPolyESP x h j = 0) : 1 ≤ x := by
  rw [crossoverPolyESP_factor] at hroot
  have hred : reducedPolyESP x h j = 0 := (mul_eq_zero.mp hroot).resolve_left hx.ne'
  have hhR : (1 : ℝ) ≤ (h : ℝ) := Nat.one_le_cast.mpr hh
  have hjR : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
  have h1 : reducedPolyESP 1 h j ≤ 0 := by simp only [reducedPolyESP]; nlinarith
  by_contra hlt; push Not at hlt
  have hcross := reducedPolyESP_cross_lt hh hj hx hlt
  rw [hred, mul_zero] at hcross
  nlinarith

/-- Any positive root `x > 0` of `crossoverPolyESP x h j = 0` for `1 ≤ h` and `1 ≤ j` with
`1 < h ∨ 1 < j` satisfies `1 < x` (while at `h = 1, j = 1`, the unique positive root is `x = 1`). -/
theorem one_lt_of_crossoverPolyESP_eq_zero {h j : ℕ} (hh : 1 ≤ h) (hj : 1 ≤ j)
    (hne : 1 < h ∨ 1 < j) {x : ℝ} (hx : 0 < x) (hroot : crossoverPolyESP x h j = 0) : 1 < x := by
  rw [crossoverPolyESP_factor] at hroot
  have hred : reducedPolyESP x h j = 0 := (mul_eq_zero.mp hroot).resolve_left hx.ne'
  have hhR : (1 : ℝ) ≤ (h : ℝ) := Nat.one_le_cast.mpr hh
  have hjR : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
  have h1 : reducedPolyESP 1 h j < 0 := by
    simp only [reducedPolyESP]
    rcases hne with hh2 | hj2
    · have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh2
      nlinarith
    · have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      nlinarith
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · linarith
  · have hcross := reducedPolyESP_cross_lt hh hj hx hlt
    rw [hred, mul_zero] at hcross
    nlinarith

/-- For `1 ≤ h` and `1 ≤ j`, there exists a unique positive real root `x > 0` of
`crossoverPolyESP x h j = 0`. -/
theorem existsUnique_pos_root_crossoverPolyESP (h j : ℕ) (hh : 1 ≤ h) (hj : 1 ≤ j) :
    ∃! x : ℝ, 0 < x ∧ crossoverPolyESP x h j = 0 := by
  set b : ℝ := 26 * (h : ℝ) - 2 * (j : ℝ) - 18
  set c : ℝ := 8 * (h : ℝ) * (j : ℝ) + 10 * (h : ℝ) - 3 * (j : ℝ) - 4
  have hc : 0 < c := coeff_esp_c_pos hh hj
  set R : ℝ := |b| + c + 2
  have hb_nonneg : 0 ≤ |b| := abs_nonneg b
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have h0_neg : reducedPolyESP 0 h j < 0 := by simp only [reducedPolyESP]; dsimp [c] at hc; linarith
  have hR_pos_val : 0 < reducedPolyESP R h j := by
    have hb_le : b ≤ |b| := le_abs_self b
    have hR_gt_b : |b| < R := by dsimp [R]; linarith
    have hR_gt_c : c < R := by dsimp [R]; linarith
    have hR_gt_one : 1 < R := by dsimp [R]; linarith
    simp only [reducedPolyESP]; nlinarith
  have hcont : Continuous (fun x ↦ reducedPolyESP x h j) := by unfold reducedPolyESP; fun_prop
  obtain ⟨r, hr_mem, hr_root⟩ := intermediate_value_Icc (le_of_lt hR_pos)
    hcont.continuousOn ⟨le_of_lt h0_neg, le_of_lt hR_pos_val⟩
  dsimp only at hr_root
  have hr_pos : 0 < r := by
    rcases eq_or_lt_of_le hr_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  refine ⟨r, ⟨hr_pos, ?_⟩, ?_⟩
  · rw [crossoverPolyESP_factor]; exact mul_eq_zero.mpr (Or.inr hr_root)
  · rintro y ⟨hy_pos, hy_root⟩
    rw [crossoverPolyESP_factor] at hy_root
    have hy_red : reducedPolyESP y h j = 0 :=
      (mul_eq_zero.mp hy_root).resolve_left hy_pos.ne'
    rcases lt_trichotomy y r with hlt | rfl | hgt
    · have hcross := reducedPolyESP_cross_lt hh hj hy_pos hlt
      rw [hy_red, hr_root, mul_zero, mul_zero] at hcross; exact (lt_irrefl 0 hcross).elim
    · rfl
    · have hcross := reducedPolyESP_cross_lt hh hj hr_pos hgt
      rw [hy_red, hr_root, mul_zero, mul_zero] at hcross; exact (lt_irrefl 0 hcross).elim

/-- For all `1 ≤ h` and `1 ≤ j`, the unique positive crossover root `xESP` of ESPUKF is strictly
smaller than the unique positive crossover root `xSP` of SPUKF (`nLimitESP < nLimitSP`). -/
theorem pos_root_crossoverPolyESP_lt_SP {h j : ℕ} (hh : 1 ≤ h) (hj : 1 ≤ j)
    {xESP xSP : ℝ} (hxESP : 0 < xESP) (hrootESP : crossoverPolyESP xESP h j = 0)
    (hxSP : 0 < xSP) (hrootSP : crossoverPolySP xSP h j = 0) :
    xESP < xSP := by
  have hdiff : crossoverPolyESP xESP h j - crossoverPolySP xESP h j =
      6 * xESP ^ 4 + 6 * xESP ^ 3 + (2 * (j : ℝ) + 14) * xESP ^ 2 +
        (2 * (j : ℝ) + 1) * xESP := by
    simp only [crossoverPolyESP_apply, crossoverPolySP_apply]; ring
  have hdiff_pos : 0 < crossoverPolyESP xESP h j - crossoverPolySP xESP h j := by
    rw [hdiff]; have hj_nonneg : 0 ≤ (j : ℝ) := Nat.cast_nonneg j; positivity
  have hsp_neg : crossoverPolySP xESP h j < 0 := by linarith
  rw [crossoverPolySP_factor] at hsp_neg hrootSP
  set b : ℝ := 26 * (h : ℝ) - 4
  set c : ℝ := 8 * (h : ℝ) * (j : ℝ) + 10 * (h : ℝ) - (j : ℝ) - 3
  have hb : 0 < b := coeff_sp_b_pos hh
  have hc : 0 < c := coeff_sp_c_pos hh hj
  have hq_esp : 5 * xESP ^ 2 - b * xESP - c < 0 := neg_of_mul_neg_right hsp_neg hxESP.le
  have hq_sp : 5 * xSP ^ 2 - b * xSP - c = 0 :=
    (mul_eq_zero.mp hrootSP).resolve_left hxSP.ne'
  have hfac : (xESP - xSP) * (5 * (xESP + xSP) - b) < 0 := by
    have hid : (xESP - xSP) * (5 * (xESP + xSP) - b) =
        (5 * xESP ^ 2 - b * xESP - c) - (5 * xSP ^ 2 - b * xSP - c) := by ring
    linarith
  have hsum_pos : 0 < 5 * (xESP + xSP) - b := by
    have hxsp5 : b < 5 * xSP := by nlinarith
    linarith
  have hsub_neg : xESP - xSP < 0 := neg_of_mul_neg_left hfac hsum_pos.le
  linarith

end

end Papers.arxiv_1608_05497
