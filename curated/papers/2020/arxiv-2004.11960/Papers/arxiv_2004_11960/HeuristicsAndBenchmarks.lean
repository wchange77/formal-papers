module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Das, Ian Briggs, Ganesh
   Gopalakrishnan, Pavel Panchekha, Sriram Krishnamoorthy, "An Abstraction-guided Approach to
   Scalable and Rigorous Floating-Point Error Analysis", arXiv:2004.11960 (v1),
   https://arxiv.org/abs/2004.11960. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import PaperLib.NumericalAnalysis.IntervalArithmetic.RealInterval
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Abstraction Heuristics and Benchmark Error Analyses

This module formalizes the abstraction heuristics, algebraic canonicalizations, and analytical
benchmark error bounds in Sections 5 and 6 of `arXiv:2004.11960v1` under standard Lean axioms:

1. **Information-theoretic heuristics**: `depthInfo` and `costInfo`, proving nonnegativity on
   `(0, D]`, positivity on `(0, D)`, vanishing at `d = D`, and peak `1 / (e * ln 2)` at `1 / e`.
2. **DQMOM canonicalization**: `dqmomUnsimp = dqmomCanon` (`wᵢ ≠ 0`), plus `RealInterval` and
   `Set.Icc` bounds proving the `10⁵×` tightening from `[-9 * 10¹⁰, 9 * 10¹⁰]` to
   `[-9 * 10⁵, 9 * 10⁵]`.
3. **FFT `L² → L∞` and Re/Im split bounds**: `‖Z - Z_hat‖∞ ≤ B * N * ‖z‖∞ ≤ B * N * √2 * ‖z‖∞`,
   the `N = 1024`, `B = 30.99 * 2⁻⁵³` bound `< 4.99e-12`, and `‖Z - Z_hat‖∞ ≤ √(E_R² + E_I²)`.
4. **Discrete Lorenz system**: Euler step, exact Fréchet derivative `lorenzJacobian` (`HasFDerivAt`)
   with quadratic remainder `O(|dt| * ‖δ‖²)`, `L ^ K` and `exp(λ * K * |dt|)` growth bounds, and
   one-step floating-point rounding propagation.
5. **FDTD relative-error profile**: `relError`, `retainedBits`, `bitsLost`, and `qDiff ≥ 0`.

## Main declarations

- `Papers.arxiv_2004_11960.depthInfo`, `costInfo`, `depthInfo_le_inv_exp_mul_log`.
- `Papers.arxiv_2004_11960.dqmomUnsimp`, `dqmomCanon`, `dqmomUnsimp_eq_dqmomCanon`,
  `dqmom_naive_interval_enclosure`, `dqmom_canon_interval_enclosure`.
- `Papers.arxiv_2004_11960.lInfNorm`, `fft_lInf_error_bound`, `fft_analytical_1024_bound`,
  `fft_re_im_split_bound`, `fft_re_im_1024_enclosure`.
- `Papers.arxiv_2004_11960.lorenzStep`, `lorenzIter`, `lorenzJacobian`,
  `hasFDerivAt_lorenzStep`, `norm_lorenzIter_sub_le`, `flLorenzStep`, `norm_flLorenzStep_sub_le`.
- `Papers.arxiv_2004_11960.relError`, `retainedBits`, `bitsLost`, `qSat`, `qShadow`, `qDiff`,
  `qDiff_nonneg_iff`, `qDiff_nonneg_of_bound`, `qDiff_nonneg_of_rel_margin`.

## Source correspondence

- `heuristics.tex`: lines 23–36, Eq. `(12)`
  and lines 79–116, Eq. `(13)`.
- `fft.tex`: lines 28–64, Eq. `(14)` and
  lines 75–98.
- `lorentz.tex`: lines 16–45, Eq. `(15)`.
- `fdtd-rel-error.tex`: lines 12–40, 82–90, 149–150, Eq. `(16)`, and `figs/rel.pdf`.

## Formalization notes

- In `fft.tex:94-97`, for `E_R = 7.89 * 10⁻¹³` and `E_I = 7.67 * 10⁻¹³`, `√(E_R² + E_I²) =
  √(1.21081 * 10⁻²⁴) ≈ 1.100368 * 10⁻¹²`, which rounds to `1.1E-12` at two significant digits
  but slightly exceeds `1.1 * 10⁻¹²`. We prove `1.1 * 10⁻¹² < √(E_R² + E_I²) < 1.1004 * 10⁻¹²`,
  strictly below the analytical bound `≈ 4.9825 * 10⁻¹²`; see `README.md`
  (`## Formalization Notes`).
- In `fdtd-rel-error.tex:40`, `p - log₂(re(f) / u)` is called `# bits lost`, whereas
  `log₂(re(f) / u)` counts bits lost and `p - log₂(re(f) / u)` counts retained precision bits.
  In Eq. `(16)` (`fdtd-rel-error.tex:82-90, 149-150`), ensuring `qDiff ≥ 0` requires accounting
  for the distinct denominators `|f_dp|` vs. `|f_qp|` (`qDiff_nonneg_iff`,
  `qDiff_nonneg_of_bound`, `qDiff_nonneg_of_rel_margin`); see `ErrataCounterexamples.lean` and
  `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2004_11960

open FloatingPoint NumericalAnalysis

/-! ### Information-Theoretic Abstraction Heuristics -/

section Heuristics

/-- Shannon relative-depth information `-(d / D) * log₂(d / D)` for a node at depth `d` inside
an expression DAG of total depth `D`. -/
noncomputable def depthInfo (d D : ℝ) : ℝ := -(d / D) * Real.logb 2 (d / D)

theorem depthInfo_def (d D : ℝ) : depthInfo d D = -(d / D) * Real.logb 2 (d / D) := by
  unfold depthInfo; rfl

/-- Overall abstraction cost score `depthInfo d D * opCount * fanout`. -/
noncomputable def costInfo (d D opCount fanout : ℝ) : ℝ := depthInfo d D * opCount * fanout

theorem costInfo_def (d D opCount fanout : ℝ) :
    costInfo d D opCount fanout = depthInfo d D * opCount * fanout := by unfold costInfo; rfl

@[simp] theorem depthInfo_zero_left (D : ℝ) : depthInfo 0 D = 0 := by rw [depthInfo_def]; simp

/-- At the full AST depth `d = D > 0`, the relative-depth information vanishes. -/
theorem depthInfo_self {D : ℝ} (hD : 0 < D) : depthInfo D D = 0 := by
  rw [depthInfo_def, div_self hD.ne', Real.logb_one, mul_zero]

/-- At the full AST depth `d = D > 0`, the abstraction cost score vanishes. -/
theorem costInfo_self {D : ℝ} (hD : 0 < D) (opCount fanout : ℝ) :
    costInfo D D opCount fanout = 0 := by
  rw [costInfo_def, depthInfo_self hD, zero_mul, zero_mul]

/-- For `0 < d` and `d ≤ D`, the relative-depth information `depthInfo d D` is nonnegative. -/
theorem depthInfo_nonneg {d D : ℝ} (hd : 0 < d) (hdD : d ≤ D) : 0 ≤ depthInfo d D := by
  have hD : 0 < D := lt_of_lt_of_le hd hdD
  have hr : 0 < d / D := div_pos hd hD
  have hlog := Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) hr.le ((div_le_one hD).mpr hdD)
  rw [depthInfo_def, neg_mul]; exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le hlog)

/-- Strictly interior AST depths `0 < d < D` carry strictly positive `depthInfo d D`. -/
theorem depthInfo_pos {d D : ℝ} (hd : 0 < d) (hdD : d < D) : 0 < depthInfo d D := by
  have hD : 0 < D := lt_trans hd hdD
  have hr : 0 < d / D := div_pos hd hD
  have hlog := Real.logb_neg (by norm_num : (1 : ℝ) < 2) hr ((div_lt_one hD).mpr hdD)
  rw [depthInfo_def, neg_mul]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hr hlog)

/-- Nonnegativity of `costInfo` for `0 < d ≤ D` and nonnegative `opCount` and `fanout`. -/
theorem costInfo_nonneg {d D opCount fanout : ℝ} (hd : 0 < d) (hdD : d ≤ D)
    (hop : 0 ≤ opCount) (hfan : 0 ≤ fanout) : 0 ≤ costInfo d D opCount fanout := by
  rw [costInfo_def]; exact mul_nonneg (mul_nonneg (depthInfo_nonneg hd hdD) hop) hfan

/-- Global Shannon maximum: for all `0 < d` and `0 < D`,
`depthInfo d D ≤ 1 / (Real.exp 1 * Real.log 2)`. -/
theorem depthInfo_le_inv_exp_mul_log {d D : ℝ} (hd : 0 < d) (hD : 0 < D) :
    depthInfo d D ≤ 1 / (Real.exp 1 * Real.log 2) := by
  set r : ℝ := d / D
  have hr : 0 < r := div_pos hd hD
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hbound := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hr he))
  rw [Real.log_inv, Real.log_mul hr.ne' he.ne', Real.log_exp] at hbound
  have hmul : r * (-Real.log r) ≤ (Real.exp 1)⁻¹ := by
    calc r * (-Real.log r) ≤ r * (r * Real.exp 1)⁻¹ :=
          mul_le_mul_of_nonneg_left (by linarith) hr.le
      _ = (Real.exp 1)⁻¹ := by
          rw [mul_inv_rev, mul_comm (Real.exp 1)⁻¹, mul_inv_cancel_left₀ hr.ne']
  rw [depthInfo_def, show d / D = r from rfl, ← Real.log_div_log]
  calc -r * (Real.log r / Real.log 2) = (r * (-Real.log r)) / Real.log 2 := by ring
    _ ≤ (Real.exp 1)⁻¹ / Real.log 2 := div_le_div_of_nonneg_right hmul hlog2.le
    _ = 1 / (Real.exp 1 * Real.log 2) := by rw [inv_eq_one_div, div_div]

/-- The upper bound `1 / (Real.exp 1 * Real.log 2)` is attained at `d = D / Real.exp 1`. -/
theorem depthInfo_div_exp_eq {D : ℝ} (hD : 0 < D) :
    depthInfo (D / Real.exp 1) D = 1 / (Real.exp 1 * Real.log 2) := by
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have hdiv : (D / Real.exp 1) / D = (Real.exp 1)⁻¹ := by field_simp [hD.ne', he]
  rw [depthInfo_def, hdiv, ← Real.log_div_log, Real.log_inv, Real.log_exp]
  field_simp [he, (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

end Heuristics

/-! ### DQMOM Canonicalization and Interval Enclosure Tightening -/

section DQMOM

/-- Unsimplified DQMOM expression with repeated syntactic occurrences of `w i` and `a i`. -/
noncomputable def dqmomUnsimp (m w a : Fin 3 → ℝ) : ℝ :=
  0 + ((((w 2 * (0 - m 2)) * (-3 * ((1 * (a 2 / w 2)) * (a 2 / w 2)))) * 1) +
    ((((w 1 * (0 - m 1)) * (-3 * ((1 * (a 1 / w 1)) * (a 1 / w 1)))) * 1) +
      ((((w 0 * (0 - m 0)) * (-3 * ((1 * (a 0 / w 0)) * (a 0 / w 0)))) * 1) + 0)))

theorem dqmomUnsimp_def (m w a : Fin 3 → ℝ) :
    dqmomUnsimp m w a =
      0 + ((((w 2 * (0 - m 2)) * (-3 * ((1 * (a 2 / w 2)) * (a 2 / w 2)))) * 1) +
        ((((w 1 * (0 - m 1)) * (-3 * ((1 * (a 1 / w 1)) * (a 1 / w 1)))) * 1) +
          ((((w 0 * (0 - m 0)) * (-3 * ((1 * (a 0 / w 0)) * (a 0 / w 0)))) * 1) + 0))) := by
  unfold dqmomUnsimp; rfl

/-- Canonicalized DQMOM expression `3 * a₀² * m₀ / w₀ + 3 * a₁² * m₁ / w₁ + 3 * a₂² * m₂ / w₂`. -/
noncomputable def dqmomCanon (m w a : Fin 3 → ℝ) : ℝ :=
  3 * (a 0 ^ 2) * m 0 / w 0 + 3 * (a 1 ^ 2) * m 1 / w 1 + 3 * (a 2 ^ 2) * m 2 / w 2

theorem dqmomCanon_def (m w a : Fin 3 → ℝ) :
    dqmomCanon m w a =
      3 * (a 0 ^ 2) * m 0 / w 0 + 3 * (a 1 ^ 2) * m 1 / w 1 + 3 * (a 2 ^ 2) * m 2 / w 2 := by
  unfold dqmomCanon; rfl

/-- Decoupled DQMOM evaluation assigning independent variables `(w₁ i, w₂ i, w₃ i)` and
`(a₁ i, a₂ i)` to each syntactic occurrence in `dqmomUnsimp`. -/
noncomputable def dqmomDecoupled (m w₁ w₂ w₃ a₁ a₂ : Fin 3 → ℝ) : ℝ :=
  0 + ((((w₁ 2 * (0 - m 2)) * (-3 * ((1 * (a₁ 2 / w₂ 2)) * (a₂ 2 / w₃ 2)))) * 1) +
    ((((w₁ 1 * (0 - m 1)) * (-3 * ((1 * (a₁ 1 / w₂ 1)) * (a₂ 1 / w₃ 1)))) * 1) +
      ((((w₁ 0 * (0 - m 0)) * (-3 * ((1 * (a₁ 0 / w₂ 0)) * (a₂ 0 / w₃ 0)))) * 1) + 0)))

theorem dqmomDecoupled_def (m w₁ w₂ w₃ a₁ a₂ : Fin 3 → ℝ) :
    dqmomDecoupled m w₁ w₂ w₃ a₁ a₂ =
      0 + ((((w₁ 2 * (0 - m 2)) * (-3 * ((1 * (a₁ 2 / w₂ 2)) * (a₂ 2 / w₃ 2)))) * 1) +
        ((((w₁ 1 * (0 - m 1)) * (-3 * ((1 * (a₁ 1 / w₂ 1)) * (a₂ 1 / w₃ 1)))) * 1) +
          ((((w₁ 0 * (0 - m 0)) * (-3 * ((1 * (a₁ 0 / w₂ 0)) * (a₂ 0 / w₃ 0)))) * 1) + 0))) := by
  unfold dqmomDecoupled; rfl

@[simp] theorem dqmomDecoupled_diag (m w a : Fin 3 → ℝ) :
    dqmomDecoupled m w w w a a = dqmomUnsimp m w a := by rw [dqmomDecoupled_def, dqmomUnsimp_def]

/-- Algebraic equivalence of the unsimplified and canonicalized DQMOM expressions when `w i ≠ 0`. -/
theorem dqmomUnsimp_eq_dqmomCanon {m w a : Fin 3 → ℝ} (hw : ∀ i, w i ≠ 0) :
    dqmomUnsimp m w a = dqmomCanon m w a := by
  have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2
  rw [dqmomUnsimp_def, dqmomCanon_def]; field_simp [hw0, hw1, hw2]; ring

private lemma dqmom_decoupled_term_abs_le {m w₁ w₂ w₃ a₁ a₂ : ℝ}
    (hm : m ∈ Set.Icc (-1 : ℝ) 1) (hw₁ : w₁ ∈ Set.Icc ((10 : ℝ) ^ (-5 : ℤ)) 1)
    (hw₂ : w₂ ∈ Set.Icc ((10 : ℝ) ^ (-5 : ℤ)) 1) (hw₃ : w₃ ∈ Set.Icc ((10 : ℝ) ^ (-5 : ℤ)) 1)
    (ha₁ : a₁ ∈ Set.Icc ((10 : ℝ) ^ (-5 : ℤ)) 1) (ha₂ : a₂ ∈ Set.Icc ((10 : ℝ) ^ (-5 : ℤ)) 1) :
    |((w₁ * (0 - m)) * (-3 * ((1 * (a₁ / w₂)) * (a₂ / w₃)))) * 1| ≤ 3 * (10 : ℝ) ^ 10 := by
  have hw₁_pos : 0 ≤ w₁ := le_trans (by norm_num) hw₁.1
  have hw₂_pos : 0 < w₂ := lt_of_lt_of_le (by norm_num) hw₂.1
  have hw₃_pos : 0 < w₃ := lt_of_lt_of_le (by norm_num) hw₃.1
  have ha₁_pos : 0 ≤ a₁ := le_trans (by norm_num) ha₁.1
  have ha₂_pos : 0 ≤ a₂ := le_trans (by norm_num) ha₂.1
  have hq₁ : a₁ / w₂ ≤ (10 : ℝ) ^ 5 :=
    le_trans (div_le_div₀ zero_le_one ha₁.2 (by norm_num) hw₂.1) (by norm_num)
  have hq₂ : a₂ / w₃ ≤ (10 : ℝ) ^ 5 :=
    le_trans (div_le_div₀ zero_le_one ha₂.2 (by norm_num) hw₃.1) (by norm_num)
  have hprod : (a₁ / w₂) * (a₂ / w₃) ≤ (10 : ℝ) ^ 10 :=
    le_trans (mul_le_mul hq₁ hq₂ (div_nonneg ha₂_pos hw₃_pos.le) (by norm_num)) (by norm_num)
  have hwm : |w₁ * m| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hw₁_pos]
    simpa using mul_le_mul hw₁.2 (abs_le.mpr hm) (abs_nonneg m) zero_le_one
  rw [show ((w₁ * (0 - m)) * (-3 * ((1 * (a₁ / w₂)) * (a₂ / w₃)))) * 1 =
      3 * (w₁ * m) * ((a₁ / w₂) * (a₂ / w₃)) by ring,
    abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
    abs_of_nonneg (mul_nonneg (div_nonneg ha₁_pos hw₂_pos.le) (div_nonneg ha₂_pos hw₃_pos.le))]
  calc 3 * |w₁ * m| * ((a₁ / w₂) * (a₂ / w₃)) ≤ 3 * 1 * (10 : ℝ) ^ 10 := by gcongr
    _ = 3 * (10 : ℝ) ^ 10 := by ring

/-- Naive unsimplified DQMOM enclosure: bounding each syntactic occurrence of `w i` and `a i`
independently over `[10⁻⁵, 1]` and `m i` over `[-1, 1]` encloses the result in
`[-9 * 10¹⁰, 9 * 10¹⁰]`. -/
theorem dqmom_naive_interval_enclosure {m w₁ w₂ w₃ a₁ a₂ : Fin 3 → ℝ}
    (hm : ∀ i, m i ∈ Set.Icc (-1 : ℝ) 1) (hw₁ : ∀ i, w₁ i ∈ Set.Icc ((10 : ℝ) ^ (-5 : ℤ)) 1)
    (hw₂ : ∀ i, w₂ i ∈ Set.Icc ((10 : ℝ) ^ (-5 : ℤ)) 1)
    (hw₃ : ∀ i, w₃ i ∈ Set.Icc ((10 : ℝ) ^ (-5 : ℤ)) 1)
    (ha₁ : ∀ i, a₁ i ∈ Set.Icc ((10 : ℝ) ^ (-5 : ℤ)) 1)
    (ha₂ : ∀ i, a₂ i ∈ Set.Icc ((10 : ℝ) ^ (-5 : ℤ)) 1) :
    dqmomDecoupled m w₁ w₂ w₃ a₁ a₂ ∈ Set.Icc (-9 * (10 : ℝ) ^ 10) (9 * (10 : ℝ) ^ 10) := by
  have ht2 := dqmom_decoupled_term_abs_le (hm 2) (hw₁ 2) (hw₂ 2) (hw₃ 2) (ha₁ 2) (ha₂ 2)
  have ht1 := dqmom_decoupled_term_abs_le (hm 1) (hw₁ 1) (hw₂ 1) (hw₃ 1) (ha₁ 1) (ha₂ 1)
  have ht0 := dqmom_decoupled_term_abs_le (hm 0) (hw₁ 0) (hw₂ 0) (hw₃ 0) (ha₁ 0) (ha₂ 0)
  rw [Set.mem_Icc, neg_mul, ← abs_le, dqmomDecoupled_def, zero_add, add_zero]
  refine le_trans (abs_add_le _ _) (le_trans (add_le_add le_rfl (abs_add_le _ _)) ?_); linarith

/-- Exact interval-arithmetic evaluation of one unsimplified DQMOM summand in `RealInterval`. -/
noncomputable def dqmomTermUnsimpInterval (Im Iw Ia : RealInterval) : Option RealInterval :=
  (Ia.div? Iw).map fun q ↦
    ((Iw.mul ((RealInterval.singleton 0).sub Im)).mul
      ((RealInterval.singleton (-3)).mul (((RealInterval.singleton 1).mul q).mul q))).mul
      (RealInterval.singleton 1)

/-- Exact interval-arithmetic evaluation of the unsimplified DQMOM summand in `RealInterval`
produces `[-3 * 10¹⁰, 3 * 10¹⁰]`, summing to `[-9 * 10¹⁰, 9 * 10¹⁰]`. -/
theorem dqmomTermUnsimpInterval_eq :
    let Im : RealInterval := ⟨-1, 1, by norm_num⟩
    let Iw : RealInterval := ⟨(10 : ℝ) ^ (-5 : ℤ), 1, by norm_num⟩
    dqmomTermUnsimpInterval Im Iw Iw =
      some ⟨-3 * (10 : ℝ) ^ 10, 3 * (10 : ℝ) ^ 10, by norm_num⟩ := by
  intro Im Iw
  have hinv : Iw.inv? = some ⟨1, (10 : ℝ) ^ 5, by norm_num⟩ :=
    (RealInterval.inv?_eq_some_iff _ _).mpr ⟨Or.inl (by norm_num), by norm_num, by norm_num⟩
  unfold dqmomTermUnsimpInterval
  rw [(RealInterval.div?_eq_some_iff _ _ _).mpr ⟨_, hinv, rfl⟩, Option.map_some, Option.some.injEq]
  ext <;>
    simp only [Im, Iw, RealInterval.mul_lo, RealInterval.mul_hi, RealInterval.sub_lo,
      RealInterval.sub_hi, RealInterval.singleton_lo, RealInterval.singleton_hi] <;>
    norm_num

private lemma dqmom_canon_term_abs_le {m w a : ℝ}
    (hm : m ∈ Set.Icc (-1 : ℝ) 1) (hw : w ∈ Set.Icc ((10 : ℝ) ^ (-5 : ℤ)) 1)
    (ha : a ∈ Set.Icc ((10 : ℝ) ^ (-5 : ℤ)) 1) :
    |3 * (a ^ 2) * m / w| ≤ 3 * (10 : ℝ) ^ 5 := by
  have hm_abs : |m| ≤ 1 := abs_le.mpr hm
  have hw_pos : 0 < w := lt_of_lt_of_le (by norm_num) hw.1
  have ha_sq_le : a ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (le_trans (by norm_num) ha.1) ha.2 2
  have hnum : |3 * (a ^ 2) * m| ≤ 3 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_of_nonneg (sq_nonneg a)]
    calc 3 * a ^ 2 * |m| ≤ 3 * 1 * 1 := by gcongr
      _ = 3 := by ring
  rw [abs_div, abs_of_pos hw_pos]
  exact le_trans (div_le_div₀ (by norm_num) hnum (by norm_num) hw.1) (by norm_num)

/-- Canonicalized DQMOM enclosure: for `m i ∈ [-1, 1]` and `w i, a i ∈ [10⁻⁵, 1]`,
`dqmomCanon m w a` lies in `[-9 * 10⁵, 9 * 10⁵]`, a `10⁵×` tightening over the naive bound. -/
theorem dqmom_canon_interval_enclosure {m w a : Fin 3 → ℝ}
    (hm : ∀ i, m i ∈ Set.Icc (-1 : ℝ) 1)
    (hw : ∀ i, w i ∈ Set.Icc ((10 : ℝ) ^ (-5 : ℤ)) 1)
    (ha : ∀ i, a i ∈ Set.Icc ((10 : ℝ) ^ (-5 : ℤ)) 1) :
    dqmomCanon m w a ∈ Set.Icc (-9 * (10 : ℝ) ^ 5) (9 * (10 : ℝ) ^ 5) := by
  have ht0 := dqmom_canon_term_abs_le (hm 0) (hw 0) (ha 0)
  have ht1 := dqmom_canon_term_abs_le (hm 1) (hw 1) (ha 1)
  have ht2 := dqmom_canon_term_abs_le (hm 2) (hw 2) (ha 2)
  rw [Set.mem_Icc, neg_mul, ← abs_le, dqmomCanon_def]
  refine le_trans (abs_add_le _ _) (le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_); linarith

/-- Exact interval-arithmetic evaluation of one canonicalized DQMOM summand in `RealInterval`. -/
noncomputable def dqmomTermCanonInterval (Im Iw Ia : RealInterval) : Option RealInterval :=
  (((RealInterval.singleton 3).mul Ia.sq).mul Im).div? Iw

/-- Exact interval-arithmetic evaluation of the canonicalized DQMOM summand in `RealInterval`
produces `[-3 * 10⁵, 3 * 10⁵]`, summing to `[-9 * 10⁵, 9 * 10⁵]`. -/
theorem dqmomTermCanonInterval_eq :
    let Im : RealInterval := ⟨-1, 1, by norm_num⟩
    let Iw : RealInterval := ⟨(10 : ℝ) ^ (-5 : ℤ), 1, by norm_num⟩
    dqmomTermCanonInterval Im Iw Iw =
      some ⟨-3 * (10 : ℝ) ^ 5, 3 * (10 : ℝ) ^ 5, by norm_num⟩ := by
  intro Im Iw
  have hinv : Iw.inv? = some ⟨1, (10 : ℝ) ^ 5, by norm_num⟩ :=
    (RealInterval.inv?_eq_some_iff _ _).mpr ⟨Or.inl (by norm_num), by norm_num, by norm_num⟩
  unfold dqmomTermCanonInterval
  rw [(RealInterval.div?_eq_some_iff _ _ _).mpr ⟨_, hinv, rfl⟩, Option.some.injEq]
  ext <;>
    simp only [Im, Iw, RealInterval.mul_lo, RealInterval.mul_hi, RealInterval.sq_lo,
      RealInterval.sq_hi, RealInterval.singleton_lo, RealInterval.singleton_hi] <;>
    norm_num

/-- Sharpness of `dqmom_canon_interval_enclosure`: `9 * 10⁵` is attained on the input box. -/
theorem dqmom_canon_upper_attained :
    dqmomCanon (fun _ ↦ 1) (fun _ ↦ (10 : ℝ) ^ (-5 : ℤ)) (fun _ ↦ 1) = 9 * (10 : ℝ) ^ 5 := by
  rw [dqmomCanon_def]; norm_num

end DQMOM

/-! ### FFT `L² → L∞` Bound and Real/Imaginary Datapath Split -/

section FFT

/-- Supremum (`L∞`) norm `max_k ‖z k‖` of a vector `z : EuclideanSpace ℂ (Fin N)`. -/
noncomputable def lInfNorm {N : ℕ} (z : EuclideanSpace ℂ (Fin N)) : ℝ := ‖z.ofLp‖

theorem lInfNorm_def {N : ℕ} (z : EuclideanSpace ℂ (Fin N)) : lInfNorm z = ‖z.ofLp‖ := by
  unfold lInfNorm; rfl

theorem lInfNorm_nonneg {N : ℕ} (z : EuclideanSpace ℂ (Fin N)) : 0 ≤ lInfNorm z := by
  rw [lInfNorm_def]; exact norm_nonneg z.ofLp

theorem norm_apply_le_lInfNorm {N : ℕ} (z : EuclideanSpace ℂ (Fin N)) (k : Fin N) :
    ‖z k‖ ≤ lInfNorm z := by rw [lInfNorm_def]; exact norm_le_pi_norm z.ofLp k

theorem lInfNorm_le_iff {N : ℕ} {z : EuclideanSpace ℂ (Fin N)} {r : ℝ} (hr : 0 ≤ r) :
    lInfNorm z ≤ r ↔ ∀ k : Fin N, ‖z k‖ ≤ r := by
  rw [lInfNorm_def]; exact pi_norm_le_iff_of_nonneg hr

/-- Equivalence between the `L²` and `L∞` norms: `‖z‖ ≤ √N * lInfNorm z`. -/
theorem l2Norm_le_sqrt_mul_lInfNorm {N : ℕ} (z : EuclideanSpace ℂ (Fin N)) :
    ‖z‖ ≤ Real.sqrt N * lInfNorm z := by
  have hsq : ‖z‖ ^ 2 ≤ (Real.sqrt N * lInfNorm z) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    calc ∑ k : Fin N, ‖z k‖ ^ 2
        ≤ ∑ _k : Fin N, lInfNorm z ^ 2 := Finset.sum_le_sum fun k _ ↦
          pow_le_pow_left₀ (norm_nonneg (z k)) (norm_apply_le_lInfNorm z k) 2
      _ = (N : ℝ) * lInfNorm z ^ 2 := by simp
  exact (sq_le_sq₀ (norm_nonneg z)
    (mul_nonneg (Real.sqrt_nonneg N) (lInfNorm_nonneg z))).mp hsq

/-- Dominance of the `L²` norm over the `L∞` norm: `lInfNorm z ≤ ‖z‖`. -/
theorem lInfNorm_le_l2Norm {N : ℕ} (z : EuclideanSpace ℂ (Fin N)) : lInfNorm z ≤ ‖z‖ := by
  rw [lInfNorm_le_iff (norm_nonneg z)]; intro k
  have hsq : ‖z k‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖z i‖) (Finset.mem_univ k)
  exact (sq_le_sq₀ (norm_nonneg (z k)) (norm_nonneg z)).mp hsq

/-- Analytical `L² → L∞` FFT error bound: if `0 ≤ B`, `‖Z - Z_hat‖ ≤ B * ‖Z‖`, and
`‖Z‖ ≤ √N * ‖z‖`, then `lInfNorm (Z - Z_hat) ≤ B * N * lInfNorm z` and a fortiori
`lInfNorm (Z - Z_hat) ≤ B * N * √2 * lInfNorm z`. -/
theorem fft_lInf_error_bound {N : ℕ} {z Z Z_hat : EuclideanSpace ℂ (Fin N)} {B : ℝ}
    (hB : 0 ≤ B) (herr : ‖Z - Z_hat‖ ≤ B * ‖Z‖) (hparseval : ‖Z‖ ≤ Real.sqrt N * ‖z‖) :
    lInfNorm (Z - Z_hat) ≤ B * (N : ℝ) * lInfNorm z ∧
      lInfNorm (Z - Z_hat) ≤ B * (N : ℝ) * Real.sqrt 2 * lInfNorm z := by
  have h1 : lInfNorm (Z - Z_hat) ≤ B * (N : ℝ) * lInfNorm z := by
    calc lInfNorm (Z - Z_hat) ≤ ‖Z - Z_hat‖ := lInfNorm_le_l2Norm (Z - Z_hat)
      _ ≤ B * ‖Z‖ := herr
      _ ≤ B * (Real.sqrt N * ‖z‖) := mul_le_mul_of_nonneg_left hparseval hB
      _ ≤ B * (Real.sqrt N * (Real.sqrt N * lInfNorm z)) := by
          gcongr; exact l2Norm_le_sqrt_mul_lInfNorm z
      _ = B * (Real.sqrt N * Real.sqrt N) * lInfNorm z := by ring
      _ = B * (N : ℝ) * lInfNorm z := by rw [Real.mul_self_sqrt (Nat.cast_nonneg N)]
  refine ⟨h1, ?_⟩
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  calc lInfNorm (Z - Z_hat) ≤ B * (N : ℝ) * 1 * lInfNorm z := by simpa using h1
    _ ≤ B * (N : ℝ) * Real.sqrt 2 * lInfNorm z := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsqrt2 (mul_nonneg hB (Nat.cast_nonneg N))) (lInfNorm_nonneg z)

/-- Real/imaginary datapath split bound: if `|(Z k - Z_hat k).re| ≤ E_R` and
`|(Z k - Z_hat k).im| ≤ E_I` for every frequency bin `k`, then
`lInfNorm (Z - Z_hat) ≤ √(E_R² + E_I²)`. -/
theorem fft_re_im_split_bound {N : ℕ} {Z Z_hat : EuclideanSpace ℂ (Fin N)} {E_R E_I : ℝ}
    (hre : ∀ k : Fin N, |(Z k - Z_hat k).re| ≤ E_R)
    (him : ∀ k : Fin N, |(Z k - Z_hat k).im| ≤ E_I) :
    lInfNorm (Z - Z_hat) ≤ Real.sqrt (E_R ^ 2 + E_I ^ 2) := by
  rw [lInfNorm_le_iff (Real.sqrt_nonneg _)]; intro k
  change ‖Z k - Z_hat k‖ ≤ Real.sqrt (E_R ^ 2 + E_I ^ 2)
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
  · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hre k) 2
  · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (him k) 2

/-- Componentwise real/imaginary input corollary: if `|(z k).re| ≤ M` and `|(z k).im| ≤ M` for
all `k` (`0 ≤ M`), then `lInfNorm (Z - Z_hat) ≤ B * N * √2 * M`. -/
theorem fft_lInf_error_bound_of_re_im_le {N : ℕ} {z Z Z_hat : EuclideanSpace ℂ (Fin N)}
    {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (herr : ‖Z - Z_hat‖ ≤ B * ‖Z‖)
    (hparseval : ‖Z‖ ≤ Real.sqrt N * ‖z‖)
    (hz : ∀ k : Fin N, |(z k).re| ≤ M ∧ |(z k).im| ≤ M) :
    lInfNorm (Z - Z_hat) ≤ B * (N : ℝ) * Real.sqrt 2 * M := by
  have hz_inf : lInfNorm z ≤ Real.sqrt 2 * M := by
    have hsplit := fft_re_im_split_bound (Z := z) (Z_hat := 0)
      (fun k ↦ by simpa using (hz k).1) (fun k ↦ by simpa using (hz k).2)
    simpa [show M ^ 2 + M ^ 2 = 2 * M ^ 2 by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_sq hM] using hsplit
  calc lInfNorm (Z - Z_hat)
      ≤ B * (N : ℝ) * lInfNorm z := (fft_lInf_error_bound hB herr hparseval).1
    _ ≤ B * (N : ℝ) * (Real.sqrt 2 * M) :=
        mul_le_mul_of_nonneg_left hz_inf (mul_nonneg hB (Nat.cast_nonneg N))
    _ = B * (N : ℝ) * Real.sqrt 2 * M := by ring

/-- Concrete double-precision analytical FFT bound for `N = 1024` and `B = 30.99 * 2⁻⁵³`:
`4.98 * 10⁻¹² < B * 1024 * √2 < 4.99 * 10⁻¹²`. -/
theorem fft_analytical_1024_bound :
    4.98 * (10 : ℝ) ^ (-12 : ℤ) < (30.99 * (2 : ℝ) ^ (-53 : ℤ)) * 1024 * Real.sqrt 2 ∧
      (30.99 * (2 : ℝ) ^ (-53 : ℤ)) * 1024 * Real.sqrt 2 < 4.99 * (10 : ℝ) ^ (-12 : ℤ) := by
  set c : ℝ := (30.99 * (2 : ℝ) ^ (-53 : ℤ)) * 1024
  refine ⟨lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_, lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_⟩
  · rw [mul_pow c (Real.sqrt 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; dsimp [c]; norm_num
  · rw [mul_pow c (Real.sqrt 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; dsimp [c]; norm_num

/-- Sharp enclosure for the 1024-point FFT real/imaginary error bounds `E_R = 7.89 * 10⁻¹³`
and `E_I = 7.67 * 10⁻¹³`: `1.1 * 10⁻¹² < √(E_R² + E_I²) < 1.1004 * 10⁻¹²`. -/
theorem fft_re_im_1024_enclosure :
    1.1 * (10 : ℝ) ^ (-12 : ℤ) <
        Real.sqrt ((7.89 * (10 : ℝ) ^ (-13 : ℤ)) ^ 2 + (7.67 * (10 : ℝ) ^ (-13 : ℤ)) ^ 2) ∧
      Real.sqrt ((7.89 * (10 : ℝ) ^ (-13 : ℤ)) ^ 2 + (7.67 * (10 : ℝ) ^ (-13 : ℤ)) ^ 2) <
        1.1004 * (10 : ℝ) ^ (-12 : ℤ) := by
  set s : ℝ := (7.89 * (10 : ℝ) ^ (-13 : ℤ)) ^ 2 + (7.67 * (10 : ℝ) ^ (-13 : ℤ)) ^ 2
  exact ⟨Real.lt_sqrt_of_sq_lt (by dsimp [s]; norm_num),
    (Real.sqrt_lt' (by positivity)).mpr (by dsimp [s]; norm_num)⟩

/-- The real/imaginary split bound for the 1024-point FFT (`< 1.1004 * 10⁻¹²`) is strictly
tighter than the analytical `L² → L∞` bound `(30.99 * 2⁻⁵³) * 1024 * √2`. -/
theorem fft_re_im_1024_lt_analytical :
    Real.sqrt ((7.89 * (10 : ℝ) ^ (-13 : ℤ)) ^ 2 + (7.67 * (10 : ℝ) ^ (-13 : ℤ)) ^ 2) <
      (30.99 * (2 : ℝ) ^ (-53 : ℤ)) * 1024 * Real.sqrt 2 :=
  lt_trans fft_re_im_1024_enclosure.2 (lt_trans (by norm_num) fft_analytical_1024_bound.1)

end FFT

/-! ### Discrete Lorenz System, Jacobian Sensitivity, and Error Propagation -/

section Lorenz

/-- One forward-Euler step of the discretized Lorenz system with parameters `(a, b, r)` and
time-step `dt` on `(x, y, z) : ℝ × ℝ × ℝ`. -/
def lorenzStep (a b r dt : ℝ) (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (s.1 + a * (s.1 - s.2.1) * dt, s.2.1 + (-s.1 * s.2.2 + r * s.1 - s.2.1) * dt,
   s.2.2 + (s.1 * s.2.1 - b * s.2.2) * dt)

theorem lorenzStep_def (a b r dt : ℝ) (s : ℝ × ℝ × ℝ) :
    lorenzStep a b r dt s = (s.1 + a * (s.1 - s.2.1) * dt,
      s.2.1 + (-s.1 * s.2.2 + r * s.1 - s.2.1) * dt,
      s.2.2 + (s.1 * s.2.1 - b * s.2.2) * dt) := by unfold lorenzStep; rfl

/-- `K`-step unrolled discrete Lorenz trajectory starting at `s₀`. -/
def lorenzIter (a b r dt : ℝ) (K : ℕ) (s₀ : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (lorenzStep a b r dt)^[K] s₀

theorem lorenzIter_def (a b r dt : ℝ) (K : ℕ) (s₀ : ℝ × ℝ × ℝ) :
    lorenzIter a b r dt K s₀ = (lorenzStep a b r dt)^[K] s₀ := by unfold lorenzIter; rfl

@[simp] theorem lorenzIter_zero (a b r dt : ℝ) (s₀ : ℝ × ℝ × ℝ) :
    lorenzIter a b r dt 0 s₀ = s₀ := by rw [lorenzIter_def]; rfl

@[simp] theorem lorenzIter_succ (a b r dt : ℝ) (K : ℕ) (s₀ : ℝ × ℝ × ℝ) :
    lorenzIter a b r dt (K + 1) s₀ = lorenzStep a b r dt (lorenzIter a b r dt K s₀) := by
  rw [lorenzIter_def, lorenzIter_def, Function.iterate_succ_apply']

/-- First-order Jacobian continuous linear map of `lorenzStep a b r dt` at state `s`. -/
def lorenzJacobian (a b r dt : ℝ) (s : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  let dx : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let dy := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let dz := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  (dx + (a * dt) • (dx - dy)).prod
    ((dy + dt • ((r - s.2.2) • dx - dy - s.1 • dz)).prod
      (dz + dt • (s.2.1 • dx + s.1 • dy - b • dz)))

/-- Coordinate evaluation of `lorenzJacobian`. -/
theorem lorenzJacobian_apply (a b r dt : ℝ) (s δ : ℝ × ℝ × ℝ) :
    lorenzJacobian a b r dt s δ =
      (δ.1 + a * dt * (δ.1 - δ.2.1), δ.2.1 + dt * ((r - s.2.2) * δ.1 - δ.2.1 - s.1 * δ.2.2),
       δ.2.2 + dt * (s.2.1 * δ.1 + s.1 * δ.2.1 - b * δ.2.2)) := by
  unfold lorenzJacobian; ext <;> simp [smul_eq_mul]

/-- Exact quadratic bilinear remainder `(0, -δx * δz * dt, δx * δy * dt)` of `lorenzStep`. -/
def lorenzQuadRem (dt : ℝ) (δ : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (0, -δ.1 * δ.2.2 * dt, δ.1 * δ.2.1 * dt)

theorem lorenzQuadRem_def (dt : ℝ) (δ : ℝ × ℝ × ℝ) :
    lorenzQuadRem dt δ = (0, -δ.1 * δ.2.2 * dt, δ.1 * δ.2.1 * dt) := by unfold lorenzQuadRem; rfl

/-- Exact perturbation expansion of `lorenzStep` around `s` into its linear Jacobian response
plus explicit quadratic remainder. -/
theorem lorenzStep_add_eq (a b r dt : ℝ) (s δ : ℝ × ℝ × ℝ) :
    lorenzStep a b r dt (s + δ) =
      lorenzStep a b r dt s + lorenzJacobian a b r dt s δ + lorenzQuadRem dt δ := by
  rw [lorenzStep_def, lorenzStep_def, lorenzJacobian_apply, lorenzQuadRem_def]
  ext <;> dsimp <;> ring

/-- Quadratic remainder norm bound `‖lorenzQuadRem dt δ‖ ≤ |dt| * ‖δ‖²`. -/
theorem norm_lorenzQuadRem_le (dt : ℝ) (δ : ℝ × ℝ × ℝ) :
    ‖lorenzQuadRem dt δ‖ ≤ |dt| * ‖δ‖ ^ 2 := by
  have h1 : |δ.1| ≤ ‖δ‖ := le_max_left |δ.1| ‖δ.2‖
  have h23 : ‖δ.2‖ ≤ ‖δ‖ := le_max_right |δ.1| ‖δ.2‖
  have h2 : |δ.2.1| ≤ ‖δ‖ := le_trans (le_max_left |δ.2.1| |δ.2.2|) h23
  have h3 : |δ.2.2| ≤ ‖δ‖ := le_trans (le_max_right |δ.2.1| |δ.2.2|) h23
  rw [lorenzQuadRem_def]; simp only [Prod.norm_def, Real.norm_eq_abs, abs_zero, max_le_iff]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [abs_mul, abs_mul, abs_neg]; calc |δ.1| * |δ.2.2| * |dt| ≤ ‖δ‖ * ‖δ‖ * |dt| := by gcongr
      _ = |dt| * ‖δ‖ ^ 2 := by ring
  · rw [abs_mul, abs_mul]; calc |δ.1| * |δ.2.1| * |dt| ≤ ‖δ‖ * ‖δ‖ * |dt| := by gcongr
      _ = |dt| * ‖δ‖ ^ 2 := by ring

/-- `lorenzJacobian a b r dt s` is the exact Fréchet derivative of `lorenzStep a b r dt` at `s`. -/
theorem hasFDerivAt_lorenzStep (a b r dt : ℝ) (s : ℝ × ℝ × ℝ) :
    HasFDerivAt (lorenzStep a b r dt) (lorenzJacobian a b r dt s) s := by
  let dx : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let dy := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let dz := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have h1 : HasFDerivAt (fun v : ℝ × ℝ × ℝ ↦ v.1) dx s := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun v : ℝ × ℝ × ℝ ↦ v.2.1) dy s := hasFDerivAt_fst.comp s hasFDerivAt_snd
  have h3 : HasFDerivAt (fun v : ℝ × ℝ × ℝ ↦ v.2.2) dz s := hasFDerivAt_snd.comp s hasFDerivAt_snd
  have hfx : HasFDerivAt (fun v : ℝ × ℝ × ℝ ↦ v.1 + a * (v.1 - v.2.1) * dt)
      (dx + (a * dt) • (dx - dy)) s := by
    convert h1.add (((h1.sub h2).const_mul a).mul_const dt) using 1
    exact ContinuousLinearMap.ext fun v ↦ by
      simp only [dx, dy, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]; ring
  have hfy : HasFDerivAt (fun v : ℝ × ℝ × ℝ ↦ v.2.1 + (-v.1 * v.2.2 + r * v.1 - v.2.1) * dt)
      (dy + dt • ((r - s.2.2) • dx - dy - s.1 • dz)) s := by
    convert h2.add ((((h1.neg.mul h3).add (h1.const_mul r)).sub h2).mul_const dt) using 1
    exact ContinuousLinearMap.ext fun v ↦ by
      simp only [dx, dy, dz, add_apply, sub_apply, neg_apply, smul_apply, Pi.neg_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]; ring
  have hfz : HasFDerivAt (fun v : ℝ × ℝ × ℝ ↦ v.2.2 + (v.1 * v.2.1 - b * v.2.2) * dt)
      (dz + dt • (s.2.1 • dx + s.1 • dy - b • dz)) s := by
    convert h3.add (((h1.mul h2).sub (h3.const_mul b)).mul_const dt) using 1
    exact ContinuousLinearMap.ext fun v ↦ by
      simp only [dx, dy, dz, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]; ring
  rw [funext (lorenzStep_def a b r dt), show lorenzJacobian a b r dt s = _ by
    unfold lorenzJacobian; rfl]
  exact hfx.prodMk (hfy.prodMk hfz)

/-- Continuous-time local Lipschitz growth rate of the Lorenz vector field on `{v | ‖v‖ ≤ M}`. -/
noncomputable def lorenzLipRate (a b r M : ℝ) : ℝ :=
  max (2 * |a|) (max (2 * M + |r| + 1) (2 * M + |b|))

theorem lorenzLipRate_def (a b r M : ℝ) :
    lorenzLipRate a b r M = max (2 * |a|) (max (2 * M + |r| + 1) (2 * M + |b|)) := by
  unfold lorenzLipRate; rfl

theorem lorenzLipRate_nonneg (a b r M : ℝ) : 0 ≤ lorenzLipRate a b r M := by
  rw [lorenzLipRate_def]; exact le_trans (by positivity : (0 : ℝ) ≤ 2 * |a|) (le_max_left _ _)

private lemma abs_bilinear_diff_le {x₁ y₁ x₂ y₂ M d : ℝ}
    (hx₁ : |x₁| ≤ M) (hy₂ : |y₂| ≤ M) (hdx : |x₁ - x₂| ≤ d) (hdy : |y₁ - y₂| ≤ d)
    (hM : 0 ≤ M) (hd : 0 ≤ d) : |x₁ * y₁ - x₂ * y₂| ≤ 2 * M * d := by
  rw [show x₁ * y₁ - x₂ * y₂ = x₁ * (y₁ - y₂) + (x₁ - x₂) * y₂ by ring]
  refine le_trans (abs_add_le _ _) ?_; rw [abs_mul, abs_mul]
  calc |x₁| * |y₁ - y₂| + |x₁ - x₂| * |y₂|
      ≤ M * d + d * M := add_le_add (mul_le_mul hx₁ hdy (abs_nonneg _) hM)
          (mul_le_mul hdx hy₂ (abs_nonneg _) hd)
    _ = 2 * M * d := by ring

private lemma abs_euler_step_le {p q dt d C L : ℝ}
    (hd : 0 ≤ d) (hp : |p| ≤ d) (hq : |q| ≤ C * d) (hCL : C ≤ L) :
    |p + q * dt| ≤ (1 + L * |dt|) * d := by
  have h1 : |p + q * dt| ≤ d + C * d * |dt| := by
    refine le_trans (abs_add_le p (q * dt)) (add_le_add hp ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hq (abs_nonneg dt)
  calc |p + q * dt| ≤ (1 + C * |dt|) * d := by linarith
    _ ≤ (1 + L * |dt|) * d := mul_le_mul_of_nonneg_right
        (by linarith [mul_le_mul_of_nonneg_right hCL (abs_nonneg dt)]) hd

/-- One-step local Lipschitz sensitivity of `lorenzStep` on `{v | ‖v‖ ≤ M}`:
`‖lorenzStep a b r dt s - lorenzStep a b r dt s'‖ ≤
(1 + lorenzLipRate a b r M * |dt|) * ‖s - s'‖`. -/
theorem norm_lorenzStep_sub_le {a b r dt M : ℝ} {s s' : ℝ × ℝ × ℝ}
    (hM : 0 ≤ M) (hs : ‖s‖ ≤ M) (hs' : ‖s'‖ ≤ M) :
    ‖lorenzStep a b r dt s - lorenzStep a b r dt s'‖ ≤
      (1 + lorenzLipRate a b r M * |dt|) * ‖s - s'‖ := by
  set d : ℝ := ‖s - s'‖
  have hd : 0 ≤ d := norm_nonneg _
  have hdx : |s.1 - s'.1| ≤ d := le_max_left |s.1 - s'.1| ‖s.2 - s'.2‖
  have hd23 : ‖s.2 - s'.2‖ ≤ d := le_max_right |s.1 - s'.1| ‖s.2 - s'.2‖
  have hdy : |s.2.1 - s'.2.1| ≤ d := le_trans (le_max_left _ _) hd23
  have hdz : |s.2.2 - s'.2.2| ≤ d := le_trans (le_max_right _ _) hd23
  have hs1 : |s.1| ≤ M := le_trans (le_max_left _ _) hs
  have hs'2 : |s'.2.1| ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hs')
  have hs'3 : |s'.2.2| ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hs')
  have hL1 : 2 * |a| ≤ lorenzLipRate a b r M := by rw [lorenzLipRate_def]; exact le_max_left _ _
  have hL2 : 2 * M + |r| + 1 ≤ lorenzLipRate a b r M := by
    rw [lorenzLipRate_def]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hL3 : 2 * M + |b| ≤ lorenzLipRate a b r M := by
    rw [lorenzLipRate_def]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  rw [lorenzStep_def, lorenzStep_def]
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [show (s.1 + a * (s.1 - s.2.1) * dt) - (s'.1 + a * (s'.1 - s'.2.1) * dt) =
        (s.1 - s'.1) + (a * ((s.1 - s'.1) - (s.2.1 - s'.2.1))) * dt by ring]
    refine abs_euler_step_le hd hdx ?_ hL1; rw [abs_mul]
    calc |a| * |(s.1 - s'.1) - (s.2.1 - s'.2.1)|
        ≤ |a| * (d + d) := mul_le_mul_of_nonneg_left
            (le_trans (abs_sub _ _) (add_le_add hdx hdy)) (abs_nonneg a)
      _ = 2 * |a| * d := by ring
  · rw [show (s.2.1 + (-s.1 * s.2.2 + r * s.1 - s.2.1) * dt) -
          (s'.2.1 + (-s'.1 * s'.2.2 + r * s'.1 - s'.2.1) * dt) =
        (s.2.1 - s'.2.1) + (-(s.1 * s.2.2 - s'.1 * s'.2.2) +
          r * (s.1 - s'.1) - (s.2.1 - s'.2.1)) * dt by ring]
    refine abs_euler_step_le hd hdy ?_ hL2
    have hbil := abs_bilinear_diff_le hs1 hs'3 hdx hdz hM hd
    have hrx : |r * (s.1 - s'.1)| ≤ |r| * d := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdx (abs_nonneg r)
    have hsum : |-(s.1 * s.2.2 - s'.1 * s'.2.2) + r * (s.1 - s'.1)| ≤ 2 * M * d + |r| * d := by
      refine le_trans (abs_add_le _ _) ?_; rw [abs_neg]; exact add_le_add hbil hrx
    calc |-(s.1 * s.2.2 - s'.1 * s'.2.2) + r * (s.1 - s'.1) - (s.2.1 - s'.2.1)|
        ≤ (2 * M * d + |r| * d) + d := le_trans (abs_sub _ _) (add_le_add hsum hdy)
      _ = (2 * M + |r| + 1) * d := by ring
  · rw [show (s.2.2 + (s.1 * s.2.1 - b * s.2.2) * dt) -
          (s'.2.2 + (s'.1 * s'.2.1 - b * s'.2.2) * dt) =
        (s.2.2 - s'.2.2) + ((s.1 * s.2.1 - s'.1 * s'.2.1) -
          b * (s.2.2 - s'.2.2)) * dt by ring]
    refine abs_euler_step_le hd hdz ?_ hL3
    have hbil := abs_bilinear_diff_le hs1 hs'2 hdx hdy hM hd
    have hbz : |b * (s.2.2 - s'.2.2)| ≤ |b| * d := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdz (abs_nonneg b)
    calc |(s.1 * s.2.1 - s'.1 * s'.2.1) - b * (s.2.2 - s'.2.2)|
        ≤ 2 * M * d + |b| * d := le_trans (abs_sub _ _) (add_le_add hbil hbz)
      _ = (2 * M + |b|) * d := by ring

/-- Multi-step Lipschitz trajectory separation of `lorenzIter` over `K` steps in `{v | ‖v‖ ≤ M}`. -/
theorem norm_lorenzIter_sub_le {a b r dt M : ℝ} {K : ℕ} {s s' : ℝ × ℝ × ℝ} (hM : 0 ≤ M)
    (hK : ∀ k < K, ‖lorenzIter a b r dt k s‖ ≤ M ∧ ‖lorenzIter a b r dt k s'‖ ≤ M) :
    ‖lorenzIter a b r dt K s - lorenzIter a b r dt K s'‖ ≤
      (1 + lorenzLipRate a b r M * |dt|) ^ K * ‖s - s'‖ := by
  induction K with
  | zero => simp
  | succ K ih =>
    set L : ℝ := 1 + lorenzLipRate a b r M * |dt|
    have hL : 0 ≤ L := by have := lorenzLipRate_nonneg a b r M; positivity
    have hcur := hK K (Nat.lt_succ_self K)
    rw [lorenzIter_succ, lorenzIter_succ]
    calc ‖lorenzStep a b r dt (lorenzIter a b r dt K s) -
            lorenzStep a b r dt (lorenzIter a b r dt K s')‖
        ≤ L * ‖lorenzIter a b r dt K s - lorenzIter a b r dt K s'‖ :=
          norm_lorenzStep_sub_le hM hcur.1 hcur.2
      _ ≤ L * (L ^ K * ‖s - s'‖) :=
          mul_le_mul_of_nonneg_left (ih fun k hk ↦ hK k (Nat.lt_succ_of_lt hk)) hL
      _ = L ^ (K + 1) * ‖s - s'‖ := by ring

/-- Exponential trajectory-separation bound `‖s_K - s'_K‖ ≤ exp(λ * (K * |dt|)) * ‖s - s'‖`. -/
theorem norm_lorenzIter_sub_le_exp {a b r dt M : ℝ} {K : ℕ} {s s' : ℝ × ℝ × ℝ} (hM : 0 ≤ M)
    (hK : ∀ k < K, ‖lorenzIter a b r dt k s‖ ≤ M ∧ ‖lorenzIter a b r dt k s'‖ ≤ M) :
    ‖lorenzIter a b r dt K s - lorenzIter a b r dt K s'‖ ≤
      Real.exp (lorenzLipRate a b r M * ((K : ℝ) * |dt|)) * ‖s - s'‖ := by
  have hL0 : 0 ≤ 1 + lorenzLipRate a b r M * |dt| := by
    have := lorenzLipRate_nonneg a b r M; positivity
  have hexp : (1 + lorenzLipRate a b r M * |dt|) ^ K ≤
      Real.exp (lorenzLipRate a b r M * ((K : ℝ) * |dt|)) := by
    calc (1 + lorenzLipRate a b r M * |dt|) ^ K
        ≤ (Real.exp (lorenzLipRate a b r M * |dt|)) ^ K :=
          pow_le_pow_left₀ hL0 (by rw [add_comm]; exact Real.add_one_le_exp _) K
      _ = Real.exp ((K : ℝ) * (lorenzLipRate a b r M * |dt|)) := (Real.exp_nat_mul _ K).symm
      _ = Real.exp (lorenzLipRate a b r M * ((K : ℝ) * |dt|)) := by ring_nf
  exact le_trans (norm_lorenzIter_sub_le hM hK) (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))

/-- On a forward-invariant set `S` bounded by `M`, `K`-step trajectory separation satisfies
`‖lorenzIter a b r dt K s - lorenzIter a b r dt K s'‖ ≤ L ^ K * ‖s - s'‖` for all `K`. -/
theorem norm_lorenzIter_sub_le_of_mapsTo {a b r dt M : ℝ} {S : Set (ℝ × ℝ × ℝ)}
    (hM : 0 ≤ M) (hmaps : Set.MapsTo (lorenzStep a b r dt) S S) (hbound : ∀ v ∈ S, ‖v‖ ≤ M)
    {s s' : ℝ × ℝ × ℝ} (hs : s ∈ S) (hs' : s' ∈ S) (K : ℕ) :
    ‖lorenzIter a b r dt K s - lorenzIter a b r dt K s'‖ ≤
      (1 + lorenzLipRate a b r M * |dt|) ^ K * ‖s - s'‖ :=
  norm_lorenzIter_sub_le hM fun k _ ↦ by
    rw [lorenzIter_def, lorenzIter_def]
    exact ⟨hbound _ ((hmaps.iterate k) hs), hbound _ ((hmaps.iterate k) hs')⟩

/-- Floating-point evaluation of one discrete Lorenz step with 15 elementary rounding errors. -/
def flLorenzStep (a b r dt : ℝ) (s : ℝ × ℝ × ℝ) (δ : Fin 15 → ℝ) : ℝ × ℝ × ℝ :=
  let x1 := flAdd s.1 (flMul (flMul a (flSub s.1 s.2.1 (δ 0)) (δ 1)) dt (δ 2)) (δ 3)
  let y1 := flAdd s.2.1
    (flMul (flSub (flAdd (flMul (-s.1) s.2.2 (δ 4)) (flMul r s.1 (δ 5)) (δ 6)) s.2.1 (δ 7))
      dt (δ 8)) (δ 9)
  let z1 := flAdd s.2.2
    (flMul (flSub (flMul s.1 s.2.1 (δ 10)) (flMul b s.2.2 (δ 11)) (δ 12)) dt (δ 13)) (δ 14)
  (x1, y1, z1)

theorem flLorenzStep_def (a b r dt : ℝ) (s : ℝ × ℝ × ℝ) (δ : Fin 15 → ℝ) :
    flLorenzStep a b r dt s δ =
      (flAdd s.1 (flMul (flMul a (flSub s.1 s.2.1 (δ 0)) (δ 1)) dt (δ 2)) (δ 3),
       flAdd s.2.1 (flMul (flSub (flAdd (flMul (-s.1) s.2.2 (δ 4)) (flMul r s.1 (δ 5)) (δ 6))
         s.2.1 (δ 7)) dt (δ 8)) (δ 9),
       flAdd s.2.2 (flMul (flSub (flMul s.1 s.2.1 (δ 10)) (flMul b s.2.2 (δ 11)) (δ 12))
         dt (δ 13)) (δ 14)) := by unfold flLorenzStep; rfl

@[simp] theorem flLorenzStep_zero (a b r dt : ℝ) (s : ℝ × ℝ × ℝ) :
    flLorenzStep a b r dt s 0 = lorenzStep a b r dt s := by
  rw [flLorenzStep_def, lorenzStep_def]; ext <;> simp

/-- Explicit one-step forward rounding-error scale of `flLorenzStep` on `{v | ‖v‖ ≤ M}`. -/
def lorenzRoundScale (a b r dt M : ℝ) : ℝ :=
  M + max (30 * |a| * M)
    (max (31 * M ^ 2 + 31 * |r| * M + 7 * M) (15 * M ^ 2 + 15 * |b| * M)) * |dt|

theorem lorenzRoundScale_def (a b r dt M : ℝ) :
    lorenzRoundScale a b r dt M = M + max (30 * |a| * M)
      (max (31 * M ^ 2 + 31 * |r| * M + 7 * M) (15 * M ^ 2 + 15 * |b| * M)) * |dt| := by
  unfold lorenzRoundScale; rfl

private lemma abs_flAdd_sub_le {x x' y y' d u ex ey bx by_ : ℝ}
    (hu : u ≤ 1) (hd : |d| ≤ u)
    (hx : |x' - x| ≤ ex) (hy : |y' - y| ≤ ey) (hbx : |x| ≤ bx) (hby : |y| ≤ by_) :
    |flAdd x' y' d - (x + y)| ≤ 2 * (ex + ey) + (bx + by_) * u := by
  have h1d : |1 + d| ≤ 2 := le_trans (abs_add_le 1 d) (by norm_num; linarith)
  have herr : |(x' - x) + (y' - y)| ≤ ex + ey := le_trans (abs_add_le _ _) (add_le_add hx hy)
  have hxy : |x + y| ≤ bx + by_ := le_trans (abs_add_le x y) (add_le_add hbx hby)
  rw [flAdd_def, show (x' + y') * (1 + d) - (x + y) =
      ((x' - x) + (y' - y)) * (1 + d) + (x + y) * d by ring]
  refine le_trans (abs_add_le _ _) ?_; rw [abs_mul, abs_mul]
  have hp1 := mul_le_mul herr h1d (abs_nonneg _)
    (by linarith [abs_nonneg (x' - x), abs_nonneg (y' - y)])
  have hp2 := mul_le_mul hxy hd (abs_nonneg _) (by linarith [abs_nonneg x, abs_nonneg y])
  linarith

private lemma abs_flSub_sub_le {x x' y y' d u ex ey bx by_ : ℝ}
    (hu : u ≤ 1) (hd : |d| ≤ u)
    (hx : |x' - x| ≤ ex) (hy : |y' - y| ≤ ey) (hbx : |x| ≤ bx) (hby : |y| ≤ by_) :
    |flSub x' y' d - (x - y)| ≤ 2 * (ex + ey) + (bx + by_) * u := by
  have hy' : |-y' - (-y)| ≤ ey := by rw [show -y' - (-y) = -(y' - y) by ring, abs_neg]; exact hy
  have hby' : |-y| ≤ by_ := by rwa [abs_neg]
  simpa [flSub_def, flAdd_def, sub_eq_add_neg] using abs_flAdd_sub_le hu hd hx hy' hbx hby'

private lemma abs_flMul_left_sub_le (c : ℝ) {y y' d u ey by_ : ℝ}
    (hu : u ≤ 1) (hd : |d| ≤ u) (hy : |y' - y| ≤ ey) (hby : |y| ≤ by_) :
    |flMul c y' d - c * y| ≤ 2 * |c| * ey + |c| * by_ * u := by
  have h1d : |1 + d| ≤ 2 := le_trans (abs_add_le 1 d) (by norm_num; linarith)
  have hcy : |c * (y' - y)| ≤ |c| * ey := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg c)
  have hbcy : |c * y| ≤ |c| * by_ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hby (abs_nonneg c)
  rw [flMul_def, show c * y' * (1 + d) - c * y = (c * (y' - y)) * (1 + d) + (c * y) * d by ring]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul (c * (y' - y)) (1 + d), abs_mul (c * y) d]
  have hp1 := mul_le_mul hcy h1d (abs_nonneg _)
    (mul_nonneg (abs_nonneg c) (le_trans (abs_nonneg _) hy))
  have hp2 := mul_le_mul hbcy hd (abs_nonneg _)
    (mul_nonneg (abs_nonneg c) (le_trans (abs_nonneg _) hby))
  linarith

private lemma abs_flMul_right_sub_le (c : ℝ) {x x' d u ex bx : ℝ}
    (hu : u ≤ 1) (hd : |d| ≤ u) (hx : |x' - x| ≤ ex) (hbx : |x| ≤ bx) :
    |flMul x' c d - x * c| ≤ 2 * |c| * ex + |c| * bx * u := by
  rw [flMul_def, mul_comm x' c, ← flMul_def, mul_comm x c]
  exact abs_flMul_left_sub_le c hu hd hx hbx

private lemma abs_flMul_exact_le {x y d u bx by_ : ℝ}
    (hd : |d| ≤ u) (hbx : |x| ≤ bx) (hby : |y| ≤ by_) :
    |flMul x y d - x * y| ≤ bx * by_ * u := by
  have hbxy : |x * y| ≤ bx * by_ := by
    rw [abs_mul]; exact mul_le_mul hbx hby (abs_nonneg y) (le_trans (abs_nonneg x) hbx)
  rw [flMul_def, show x * y * (1 + d) - x * y = (x * y) * d by ring, abs_mul (x * y) d]
  exact mul_le_mul hbxy hd (abs_nonneg d) (le_trans (abs_nonneg _) hbxy)

/-- One-step forward floating-point rounding bound for `flLorenzStep`: if `‖s‖ ≤ M`, `u ≤ 1`,
and `∀ i, |δ i| ≤ u`, then `‖flLorenzStep a b r dt s δ - lorenzStep a b r dt s‖ ≤
lorenzRoundScale a b r dt M * u`. -/
theorem norm_flLorenzStep_sub_le {a b r dt M u : ℝ} {s : ℝ × ℝ × ℝ} {δ : Fin 15 → ℝ}
    (hu : u ≤ 1) (hδ : ∀ i, |δ i| ≤ u) (hs : ‖s‖ ≤ M) :
    ‖flLorenzStep a b r dt s δ - lorenzStep a b r dt s‖ ≤ lorenzRoundScale a b r dt M * u := by
  have hu0 : 0 ≤ u := le_trans (abs_nonneg (δ 0)) (hδ 0)
  have hs1 : |s.1| ≤ M := le_trans (le_max_left _ _) hs
  have hs23 : ‖s.2‖ ≤ M := le_trans (le_max_right _ _) hs
  have hs2 : |s.2.1| ≤ M := le_trans (le_max_left _ _) hs23
  have hs3 : |s.2.2| ≤ M := le_trans (le_max_right _ _) hs23
  have hM : 0 ≤ M := le_trans (abs_nonneg s.1) hs1
  have hz1 : |s.1 - s.1| ≤ 0 := by simp
  have hz2 : |s.2.1 - s.2.1| ≤ 0 := by simp
  have hz3 : |s.2.2 - s.2.2| ≤ 0 := by simp
  set S : ℝ := max (30 * |a| * M)
    (max (31 * M ^ 2 + 31 * |r| * M + 7 * M) (15 * M ^ 2 + 15 * |b| * M))
  rw [flLorenzStep_def, lorenzStep_def, lorenzRoundScale_def]
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hb1 : |s.1 - s.2.1| ≤ 2 * M := by linarith [abs_sub s.1 s.2.1]
    have hb2 : |a * (s.1 - s.2.1)| ≤ 2 * |a| * M := by
      rw [abs_mul]; simpa [mul_assoc, mul_left_comm] using
        mul_le_mul_of_nonneg_left hb1 (abs_nonneg a)
    have hb3 : |a * (s.1 - s.2.1) * dt| ≤ 2 * |a| * M * |dt| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hb2 (abs_nonneg dt)
    have he1 := abs_flSub_sub_le hu (hδ 0) hz1 hz2 hs1 hs2
    have he2 := abs_flMul_left_sub_le a hu (hδ 1) he1 hb1
    have he3 := abs_flMul_right_sub_le dt hu (hδ 2) he2 hb2
    have he4 := abs_flAdd_sub_le hu (hδ 3) hz1 he3 hs1 hb3
    have hS : 30 * |a| * M * |dt| * u ≤ S * |dt| * u :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg dt)) hu0
    linarith
  · have hb1 : |-s.1 * s.2.2| ≤ M ^ 2 := by
      rw [abs_mul, abs_neg, sq]; exact mul_le_mul hs1 hs3 (abs_nonneg _) hM
    have hb2 : |r * s.1| ≤ |r| * M := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs1 (abs_nonneg r)
    have hb3 : |-s.1 * s.2.2 + r * s.1| ≤ M ^ 2 + |r| * M :=
      le_trans (abs_add_le _ _) (add_le_add hb1 hb2)
    have hb4 : |-s.1 * s.2.2 + r * s.1 - s.2.1| ≤ M ^ 2 + |r| * M + M :=
      le_trans (abs_sub _ _) (add_le_add hb3 hs2)
    have hb5 : |(-s.1 * s.2.2 + r * s.1 - s.2.1) * dt| ≤ (M ^ 2 + |r| * M + M) * |dt| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hb4 (abs_nonneg dt)
    have he1 := abs_flMul_exact_le (hδ 4) (by rwa [abs_neg] : |-s.1| ≤ M) hs3
    have he2 := abs_flMul_exact_le (hδ 5) (le_rfl : |r| ≤ |r|) hs1
    have he3 := abs_flAdd_sub_le hu (hδ 6) he1 he2 hb1 hb2
    have he4 := abs_flSub_sub_le hu (hδ 7) he3 hz2 hb3 hs2
    have he5 := abs_flMul_right_sub_le dt hu (hδ 8) he4 hb4
    have he6 := abs_flAdd_sub_le hu (hδ 9) hz2 he5 hs2 hb5
    have hS : (31 * M ^ 2 + 31 * |r| * M + 7 * M) * |dt| * u ≤ S * |dt| * u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_trans (le_max_left _ _) (le_max_right _ _)) (abs_nonneg dt)) hu0
    linarith
  · have hb1 : |s.1 * s.2.1| ≤ M ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul hs1 hs2 (abs_nonneg _) hM
    have hb2 : |b * s.2.2| ≤ |b| * M := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs3 (abs_nonneg b)
    have hb3 : |s.1 * s.2.1 - b * s.2.2| ≤ M ^ 2 + |b| * M :=
      le_trans (abs_sub _ _) (add_le_add hb1 hb2)
    have hb4 : |(s.1 * s.2.1 - b * s.2.2) * dt| ≤ (M ^ 2 + |b| * M) * |dt| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hb3 (abs_nonneg dt)
    have he1 := abs_flMul_exact_le (hδ 10) hs1 hs2
    have he2 := abs_flMul_exact_le (hδ 11) (le_rfl : |b| ≤ |b|) hs3
    have he3 := abs_flSub_sub_le hu (hδ 12) he1 he2 hb1 hb2
    have he4 := abs_flMul_right_sub_le dt hu (hδ 13) he3 hb3
    have he5 := abs_flAdd_sub_le hu (hδ 14) hz3 he4 hs3 hb4
    have hS : (15 * M ^ 2 + 15 * |b| * M) * |dt| * u ≤ S * |dt| * u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_trans (le_max_right _ _) (le_max_right _ _)) (abs_nonneg dt)) hu0
    linarith

end Lorenz

/-! ### Relative Error, Precision-Bits Profile, and Shadow-Value Soundness -/

section RelativeError

/-- Relative error `|f - f_hat| / |f|` normalizing the absolute error by the magnitude `|f|`. -/
noncomputable def relError (f f_hat : ℝ) : ℝ := |f - f_hat| / |f|

theorem relError_def (f f_hat : ℝ) : relError f f_hat = |f - f_hat| / |f| := by
  unfold relError; rfl

/-- Relative error is always nonnegative. -/
theorem relError_nonneg (f f_hat : ℝ) : 0 ≤ relError f f_hat := by
  rw [relError_def]; exact div_nonneg (abs_nonneg _) (abs_nonneg _)

@[simp] theorem relError_self (f : ℝ) : relError f f = 0 := by
  rw [relError_def, sub_self, abs_zero, zero_div]

/-- Retained precision bits `(p : ℝ) - log₂(relErr / u)` for precision `p` and round-off `u`. -/
noncomputable def retainedBits (p : ℕ) (u relErr : ℝ) : ℝ := (p : ℝ) - Real.logb 2 (relErr / u)

theorem retainedBits_def (p : ℕ) (u relErr : ℝ) :
    retainedBits p u relErr = (p : ℝ) - Real.logb 2 (relErr / u) := by unfold retainedBits; rfl

/-- Precision bits lost `log₂(relErr / u)` above machine unit round-off `u`. -/
noncomputable def bitsLost (u relErr : ℝ) : ℝ := Real.logb 2 (relErr / u)

theorem bitsLost_def (u relErr : ℝ) : bitsLost u relErr = Real.logb 2 (relErr / u) := by
  unfold bitsLost; rfl

/-- `retainedBits` equals significand precision `p` minus `bitsLost`. -/
theorem retainedBits_eq_sub_bitsLost (p : ℕ) (u relErr : ℝ) :
    retainedBits p u relErr = (p : ℝ) - bitsLost u relErr := by rw [retainedBits_def, bitsLost_def]

/-- At unit round-off `relErr = u > 0`, zero bits are lost and all `p` bits are retained. -/
theorem bitsLost_self_and_retainedBits {u : ℝ} (p : ℕ) (hu : 0 < u) :
    bitsLost u u = 0 ∧ retainedBits p u u = (p : ℝ) := by
  rw [bitsLost_def, retainedBits_def, div_self hu.ne', Real.logb_one, sub_zero]; exact ⟨rfl, rfl⟩

/-- Monotonicity of `bitsLost` and antitonicity of `retainedBits` in `relErr > 0` (`0 < u`). -/
theorem bitsLost_mono_and_retainedBits_anti (p : ℕ) {u r₁ r₂ : ℝ}
    (hu : 0 < u) (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) :
    bitsLost u r₁ ≤ bitsLost u r₂ ∧ retainedBits p u r₂ ≤ retainedBits p u r₁ := by
  have hlog : Real.logb 2 (r₁ / u) ≤ Real.logb 2 (r₂ / u) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (div_pos hr₁ hu)
      (div_le_div_of_nonneg_right h12 hu.le)
  rw [bitsLost_def, bitsLost_def, retainedBits_def, retainedBits_def]
  exact ⟨hlog, sub_le_sub_left hlog (p : ℝ)⟩

/-- Dynamic relative-error upper-bound proxy `E_max / |f_dp|`. -/
noncomputable def qSat (E_max f_dp : ℝ) : ℝ := E_max / |f_dp|

theorem qSat_def (E_max f_dp : ℝ) : qSat E_max f_dp = E_max / |f_dp| := by unfold qSat; rfl

/-- High-precision shadow relative-error proxy `|f_qp - f_dp| / |f_qp|`. -/
noncomputable def qShadow (f_qp f_dp : ℝ) : ℝ := |f_qp - f_dp| / |f_qp|

theorem qShadow_def (f_qp f_dp : ℝ) : qShadow f_qp f_dp = |f_qp - f_dp| / |f_qp| := by
  unfold qShadow; rfl

/-- Prediction difference `Q = qSat E_max f_dp - qShadow f_qp f_dp`. -/
noncomputable def qDiff (E_max f_dp f_qp : ℝ) : ℝ := qSat E_max f_dp - qShadow f_qp f_dp

theorem qDiff_def (E_max f_dp f_qp : ℝ) :
    qDiff E_max f_dp f_qp = qSat E_max f_dp - qShadow f_qp f_dp := by unfold qDiff; rfl

/-- Exact necessary and sufficient condition for `0 ≤ qDiff E_max f_dp f_qp` when `0 < |f_dp|`
and `0 < |f_qp|`: `|f_qp - f_dp| * |f_dp| ≤ E_max * |f_qp|`. -/
theorem qDiff_nonneg_iff {E_max f_dp f_qp : ℝ} (hdp : 0 < |f_dp|) (hqp : 0 < |f_qp|) :
    0 ≤ qDiff E_max f_dp f_qp ↔ |f_qp - f_dp| * |f_dp| ≤ E_max * |f_qp| := by
  rw [qDiff_def, qSat_def, qShadow_def, sub_nonneg, div_le_div_iff₀ hqp hdp]

/-- Soundness of `qDiff ≥ 0`: whenever `0 < |f_dp|`, `0 < |f_qp|`, `|f_qp - f_dp| ≤ E_max`, and
`|f_dp| ≤ |f_qp|`, the prediction difference `qDiff E_max f_dp f_qp` is nonnegative. -/
theorem qDiff_nonneg_of_bound {E_max f_dp f_qp : ℝ}
    (hdp : 0 < |f_dp|) (hqp : 0 < |f_qp|)
    (herr : |f_qp - f_dp| ≤ E_max) (hmag : |f_dp| ≤ |f_qp|) :
    0 ≤ qDiff E_max f_dp f_qp := by
  rw [qDiff_nonneg_iff hdp hqp]
  exact mul_le_mul herr hmag hdp.le (le_trans (abs_nonneg _) herr)

/-- Denominator-perturbation soundness without assuming `|f_dp| ≤ |f_qp|`: if `0 < |f_dp|`,
`0 < |f_qp|`, and `|f_qp - f_dp| * (1 + qShadow f_qp f_dp) ≤ E_max`, then
`0 ≤ qDiff E_max f_dp f_qp`. -/
theorem qDiff_nonneg_of_rel_margin {E_max f_dp f_qp : ℝ}
    (hdp : 0 < |f_dp|) (hqp : 0 < |f_qp|)
    (hmargin : |f_qp - f_dp| * (1 + qShadow f_qp f_dp) ≤ E_max) :
    0 ≤ qDiff E_max f_dp f_qp := by
  rw [qDiff_nonneg_iff hdp hqp]
  have htri : |f_dp| ≤ |f_qp| + |f_qp - f_dp| := by
    calc |f_dp| = |f_qp - (f_qp - f_dp)| := by ring_nf
      _ ≤ |f_qp| + |f_qp - f_dp| := abs_sub _ _
  have hprod : (1 + qShadow f_qp f_dp) * |f_qp| = |f_qp| + |f_qp - f_dp| := by
    rw [qShadow_def, add_mul, one_mul, div_mul_cancel₀ _ hqp.ne']
  calc |f_qp - f_dp| * |f_dp|
      ≤ |f_qp - f_dp| * (|f_qp| + |f_qp - f_dp|) :=
        mul_le_mul_of_nonneg_left htri (abs_nonneg _)
    _ = (|f_qp - f_dp| * (1 + qShadow f_qp f_dp)) * |f_qp| := by rw [← hprod, mul_assoc]
    _ ≤ E_max * |f_qp| := mul_le_mul_of_nonneg_right hmargin hqp.le

/-- Bit-difference soundness (`figs/rel.pdf`): when `0 < u`,
`0 < E_max`, `0 < |f_dp|`, `0 < |f_qp|`, and `f_qp ≠ f_dp`, the difference in precision bits lost
`bitsLost u (qSat E_max f_dp) - bitsLost u (qShadow f_qp f_dp)` is nonnegative iff
`0 ≤ qDiff E_max f_dp f_qp`. -/
theorem bitsLost_qSat_sub_qShadow_nonneg_iff {u E_max f_dp f_qp : ℝ}
    (hu : 0 < u) (hE : 0 < E_max) (hdp : 0 < |f_dp|) (hqp : 0 < |f_qp|) (hne : f_qp ≠ f_dp) :
    0 ≤ bitsLost u (qSat E_max f_dp) - bitsLost u (qShadow f_qp f_dp) ↔
      0 ≤ qDiff E_max f_dp f_qp := by
  have hsat_pos : 0 < qSat E_max f_dp := div_pos hE hdp
  have hsh_pos : 0 < qShadow f_qp f_dp :=
    div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) hqp
  rw [sub_nonneg, qDiff_def, sub_nonneg]
  refine ⟨fun h ↦ by_contra fun hlt ↦ ?_,
    fun h ↦ (bitsLost_mono_and_retainedBits_anti 53 hu hsh_pos h).1⟩
  have hlt' : qSat E_max f_dp < qShadow f_qp f_dp := lt_of_not_ge hlt
  have hlog : Real.logb 2 (qSat E_max f_dp / u) < Real.logb 2 (qShadow f_qp f_dp / u) :=
    Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (div_pos hsat_pos hu)
      (div_lt_div_of_pos_right hlt' hu)
  rw [bitsLost_def, bitsLost_def] at h
  linarith

end RelativeError

end Papers.arxiv_2004_11960
