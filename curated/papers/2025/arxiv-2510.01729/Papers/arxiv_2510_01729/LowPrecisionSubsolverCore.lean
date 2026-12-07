module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Ene, Ta Duy Nguyen, Adrian Vladu,
   "Improved $\ell_{p}$ Regression via Iteratively Reweighted Least Squares", arXiv:2510.01729
   (v1), https://arxiv.org/abs/2510.01729. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01729.Duality

/-!
# Low-Precision $\ell_{2p}$ Regression Subsolver Core: Algorithm 2, Invariant, and `T_hi`

This module defines Algorithm 2 (`\subsolver(A, b, \epsilon, M)`) of Ene–Nguyen–Vladu
(`arXiv:2510.01729v1`) and proves its primal-dual invariant, Case 1 primal validity, Case 3 dual
infeasibility certificate, and the counterexample and repaired high-scale bound for `T_hi`.
Low-scale iteration bounds (`subsolver_t_lo_cert`, `subsolver_bound_t_lo`) and full convergence
guarantees (`subsolver_guarantee`) live in `Papers.arxiv_2510_01729.LowPrecisionSubsolver`.

## Main declarations

- **Algorithm 2**: `subsolverInit`, `subsolverThresh`, `subsolverGamma`, `subsolverAlpha`,
  `subsolverNextR`, `subsolverIterR`, `subsolverIterX`, `subsolverIterAlpha`, `subsolverHiSet`,
  `subsolverLoSet`, `SubsolverOutcome`, `runSubsolverLoop`, `runSubsolver`,
  `subsolverSolveCount`.
- **Invariants and `T_hi`**: `lpNormVec_sub_inv_ge`, `subsolver_invariant`,
  `subsolver_valid_rule`, `not_one_sub_ge_inv_one_add_sq_at_one`,
  `lem_resistance_increase_average_counterexample`, `subsolver_case3`,
  `lem_bound_t_hi_counterexample`, `subsolver_bound_t_hi`.

## Source correspondence and notes

- `low-precision.tex:63-105, 160` and `omitted-proofs.tex:186-309`.
- **Notes**: `omitted-proofs.tex:214` (Lemma D.4) claims `T_{hi} ≤ n / (S^q ε^q)`,
  refuted in `lem_bound_t_hi_counterexample` and repaired in `subsolver_bound_t_hi`;
  `omitted-proofs.tex:199, 295` (Lemma D.3) needs
  `ε ≤ (√5 - 1) / 2` (`not_one_sub_ge_inv_one_add_sq_at_one`,
  `lem_resistance_increase_average_counterexample`).
-/

public section

namespace Papers.arxiv_2510_01729

open Filter Finset Real Set
open scoped BigOperators Matrix

/-! ### 1. Algorithm 2 Definitions, Iterates, and Runner -/

section SubsolverDefs

variable {d n : ℕ}

/-- Initial uniform dual weights `r^(0)_i = n ^ (-1 / q)` (`low-precision.tex:75`). -/
noncomputable def subsolverInit (n : ℕ) (q : ℝ) : Fin n → ℝ := fun _ ↦ (n : ℝ) ^ (-(1 / q))
/-- Definitional formula for `subsolverInit`. -/
theorem subsolverInit_def (n : ℕ) (q : ℝ) :
    subsolverInit n q = fun _ ↦ (n : ℝ) ^ (-(1 / q)) := by rfl
/-- Coordinate evaluation of `subsolverInit`. -/
@[simp, grind =] theorem subsolverInit_apply (n : ℕ) (q : ℝ) (i : Fin n) :
    subsolverInit n q i = (n : ℝ) ^ (-(1 / q)) := by rfl
/-- Strict positivity of `subsolverInit` when `0 < n`. -/
theorem subsolverInit_pos {n : ℕ} (hn : 0 < n) (q : ℝ) (i : Fin n) : 0 < subsolverInit n q i :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
/-- Unit `ℓ_q` norm of `subsolverInit` when `0 < n` and `0 < q`. -/
theorem lpNormVec_subsolverInit {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : 0 < q) :
    lpNormVec q (subsolverInit n q) = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [lpNormVec_eq_sum hq]
  have hterm : ∀ i : Fin n, |subsolverInit n q i| ^ q = (n : ℝ)⁻¹ := fun i ↦ by
    rw [subsolverInit_apply, abs_of_pos (Real.rpow_pos_of_pos hn_pos _), ← Real.rpow_mul hn_pos.le,
      show -(1 / q) * q = -1 by field_simp [hq.ne'], Real.rpow_neg_one]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ hn_pos.ne', Real.one_rpow]

/-- Threshold `S = n^(2 / (2q + 1)) * (1 / ε)^((q - 1) / (2q + 1))` (`omitted-proofs.tex:210`). -/
noncomputable def subsolverThresh (n : ℕ) (q ε : ℝ) : ℝ :=
  (n : ℝ) ^ (2 / (2 * q + 1)) * (1 / ε) ^ ((q - 1) / (2 * q + 1))
/-- Definitional formula for `subsolverThresh`. -/
theorem subsolverThresh_def (n : ℕ) (q ε : ℝ) :
    subsolverThresh n q ε =
      (n : ℝ) ^ (2 / (2 * q + 1)) * (1 / ε) ^ ((q - 1) / (2 * q + 1)) := by rfl
/-- Positivity of `subsolverThresh` for `0 < n` and `0 < ε`. -/
theorem subsolverThresh_pos {n : ℕ} (hn : 0 < n) (q : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < subsolverThresh n q ε :=
  mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
    (Real.rpow_pos_of_pos (one_div_pos.mpr hε) _)
/-- `1 < subsolverThresh n q ε` whenever `0 < n`, `1 < q`, and `0 < ε < 1`. -/
theorem one_lt_subsolverThresh {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : 1 < q)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : 1 < subsolverThresh n q ε :=
  one_lt_mul_of_le_of_lt (Real.one_le_rpow (by exact_mod_cast hn) (by positivity))
    (Real.one_lt_rpow ((one_lt_div hε).mpr hε1) (div_pos (sub_pos.mpr hq) (by linarith)))

/-- Coordinate multiplier `γ_i` in Algorithm 2 (`low-precision.tex:81-84`). -/
noncomputable def subsolverGamma (r x : Fin n → ℝ) (q ε M : ℝ) (i : Fin n) : ℝ :=
  if (1 + ε) * M ^ 2 ≤ x i ^ 2 * lpNormVec q r ^ (q - 1) / r i ^ (q - 1) then
    x i ^ 2 * lpNormVec q r ^ (q - 1) / (M ^ 2 * r i ^ (q - 1)) else 1
/-- Definitional formula for `subsolverGamma`. -/
theorem subsolverGamma_def (r x : Fin n → ℝ) (q ε M : ℝ) (i : Fin n) :
    subsolverGamma r x q ε M i =
      if (1 + ε) * M ^ 2 ≤ x i ^ 2 * lpNormVec q r ^ (q - 1) / r i ^ (q - 1) then
        x i ^ 2 * lpNormVec q r ^ (q - 1) / (M ^ 2 * r i ^ (q - 1)) else 1 := by rfl
/-- `1 ≤ subsolverGamma` when `0 ≤ ε` and `0 < M`. -/
theorem one_le_subsolverGamma (r x : Fin n → ℝ) (q : ℝ) {ε M : ℝ}
    (hε : 0 ≤ ε) (hM : 0 < M) (i : Fin n) : 1 ≤ subsolverGamma r x q ε M i := by
  rw [subsolverGamma_def]; split_ifs with h
  · have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
    rw [show x i ^ 2 * lpNormVec q r ^ (q - 1) / (M ^ 2 * r i ^ (q - 1)) =
      (x i ^ 2 * lpNormVec q r ^ (q - 1) / r i ^ (q - 1)) / M ^ 2 by ring]
    exact (one_le_div hM2).mpr ((le_mul_of_one_le_left hM2.le (by linarith)).trans h)
  · exact le_rfl
/-- Strict growth `1 < subsolverGamma` implies `1 + ε ≤ subsolverGamma`. -/
theorem one_plus_eps_le_subsolverGamma_of_one_lt {r x : Fin n → ℝ} {q ε M : ℝ}
    (hM : 0 < M) {i : Fin n} (hgt : 1 < subsolverGamma r x q ε M i) :
    1 + ε ≤ subsolverGamma r x q ε M i := by
  rw [subsolverGamma_def] at hgt ⊢; split_ifs at hgt ⊢ with h
  · rw [show x i ^ 2 * lpNormVec q r ^ (q - 1) / (M ^ 2 * r i ^ (q - 1)) =
      (x i ^ 2 * lpNormVec q r ^ (q - 1) / r i ^ (q - 1)) / M ^ 2 by ring]
    exact (le_div_iff₀ (sq_pos_of_pos hM)).mpr h
  · exact absurd hgt (lt_irrefl 1)

/-- Coordinate step multiplier `α_i = γ_i ^ (1 / q)` (`low-precision.tex:89`). -/
noncomputable def subsolverAlpha (r x : Fin n → ℝ) (q ε M : ℝ) (i : Fin n) : ℝ :=
  subsolverGamma r x q ε M i ^ (1 / q)
/-- Definitional formula for `subsolverAlpha`. -/
theorem subsolverAlpha_def (r x : Fin n → ℝ) (q ε M : ℝ) (i : Fin n) :
    subsolverAlpha r x q ε M i = subsolverGamma r x q ε M i ^ (1 / q) := by rfl
/-- `1 ≤ subsolverAlpha` when `0 < q`, `0 ≤ ε`, and `0 < M`. -/
theorem one_le_subsolverAlpha (r x : Fin n → ℝ) {q ε M : ℝ} (hq : 0 < q)
    (hε : 0 ≤ ε) (hM : 0 < M) (i : Fin n) : 1 ≤ subsolverAlpha r x q ε M i :=
  Real.one_le_rpow (one_le_subsolverGamma r x q hε hM i) (one_div_pos.mpr hq).le
/-- `subsolverAlpha r x q ε M i ^ q = subsolverGamma r x q ε M i`. -/
theorem subsolverAlpha_rpow_q (r x : Fin n → ℝ) {q ε M : ℝ} (hq : 0 < q)
    (hε : 0 ≤ ε) (hM : 0 < M) (i : Fin n) :
    subsolverAlpha r x q ε M i ^ q = subsolverGamma r x q ε M i := by
  have h1 := one_le_subsolverGamma r x q hε hM i
  rw [subsolverAlpha_def, ← Real.rpow_mul (by linarith), one_div_mul_cancel hq.ne', Real.rpow_one]
/-- Characterization of `1 < subsolverAlpha`. -/
theorem one_lt_subsolverAlpha_iff {r x : Fin n → ℝ} {q ε M : ℝ} (hq : 0 < q)
    (hε : 0 < ε) (hM : 0 < M) (i : Fin n) : 1 < subsolverAlpha r x q ε M i ↔
      (1 + ε) * M ^ 2 ≤ x i ^ 2 * lpNormVec q r ^ (q - 1) / r i ^ (q - 1) := by
  rw [subsolverAlpha_def, subsolverGamma_def]; split_ifs with h
  · refine ⟨fun _ ↦ h, fun _ ↦ ?_⟩
    have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
    have h1ε : 1 < (x i ^ 2 * lpNormVec q r ^ (q - 1) / r i ^ (q - 1)) / M ^ 2 :=
      (lt_div_iff₀ hM2).mpr (by linarith [lt_mul_of_one_lt_left hM2 (by linarith : 1 < 1 + ε)])
    rw [show x i ^ 2 * lpNormVec q r ^ (q - 1) / (M ^ 2 * r i ^ (q - 1)) =
      (x i ^ 2 * lpNormVec q r ^ (q - 1) / r i ^ (q - 1)) / M ^ 2 by ring]
    exact Real.one_lt_rpow h1ε (one_div_pos.mpr hq)
  · simp [h]

/-- Next dual weight vector `r'_i = r_i * α_i` (`low-precision.tex:90`). -/
noncomputable def subsolverNextR (r x : Fin n → ℝ) (q ε M : ℝ) : Fin n → ℝ :=
  fun i ↦ r i * subsolverAlpha r x q ε M i
/-- Definitional formula for `subsolverNextR`. -/
theorem subsolverNextR_def (r x : Fin n → ℝ) (q ε M : ℝ) :
    subsolverNextR r x q ε M = fun i ↦ r i * subsolverAlpha r x q ε M i := by rfl
/-- Coordinate evaluation of `subsolverNextR`. -/
@[simp, grind =] theorem subsolverNextR_apply (r x : Fin n → ℝ) (q ε M : ℝ) (i : Fin n) :
    subsolverNextR r x q ε M i = r i * subsolverAlpha r x q ε M i := by rfl
/-- Positivity of `subsolverNextR`. -/
theorem subsolverNextR_pos {r x : Fin n → ℝ} (hr : ∀ i, 0 < r i) {q ε M : ℝ}
    (hq : 0 < q) (hε : 0 ≤ ε) (hM : 0 < M) (i : Fin n) : 0 < subsolverNextR r x q ε M i :=
  mul_pos (hr i) (lt_of_lt_of_le zero_lt_one (one_le_subsolverAlpha r x hq hε hM i))
/-- Coordinatewise monotonicity `r i ≤ subsolverNextR r x q ε M i`. -/
theorem le_subsolverNextR {r x : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) {q ε M : ℝ}
    (hq : 0 < q) (hε : 0 ≤ ε) (hM : 0 < M) (i : Fin n) : r i ≤ subsolverNextR r x q ε M i :=
  le_mul_of_one_le_right (hr i) (one_le_subsolverAlpha r x hq hε hM i)

/-- Dual iterate sequence `r^(t)` of Algorithm 2 (`low-precision.tex:75-100`). -/
noncomputable def subsolverIterR (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (p ε M : ℝ) : ℕ → Fin n → ℝ
  | 0 => subsolverInit n (p / (p - 1))
  | t + 1 => let r := subsolverIterR A b p ε M t
    subsolverNextR r (energyMinimizer A b r) (p / (p - 1)) ε M
/-- Primal iterate `x^(t) = energyMinimizer A b r^(t)` of Algorithm 2 (`low-precision.tex:79`). -/
noncomputable def subsolverIterX (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (p ε M : ℝ) (t : ℕ) : Fin n → ℝ := energyMinimizer A b (subsolverIterR A b p ε M t)
/-- Definitional formula for `subsolverIterX`. -/
theorem subsolverIterX_def (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (p ε M : ℝ) (t : ℕ) :
    subsolverIterX A b p ε M t = energyMinimizer A b (subsolverIterR A b p ε M t) := by rfl
/-- Step multiplier `α^(t)` of Algorithm 2 (`low-precision.tex:89`). -/
noncomputable def subsolverIterAlpha (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (p ε M : ℝ) (t : ℕ) : Fin n → ℝ :=
  subsolverAlpha (subsolverIterR A b p ε M t) (subsolverIterX A b p ε M t) (p / (p - 1)) ε M
/-- Definitional formula for `subsolverIterAlpha`. -/
theorem subsolverIterAlpha_def (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (p ε M : ℝ) (t : ℕ) : subsolverIterAlpha A b p ε M t =
      subsolverAlpha (subsolverIterR A b p ε M t) (subsolverIterX A b p ε M t)
        (p / (p - 1)) ε M := by rfl
/-- Initial value `subsolverIterR A b p ε M 0`. -/
@[simp, grind =] theorem subsolverIterR_zero (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (p ε M : ℝ) : subsolverIterR A b p ε M 0 = subsolverInit n (p / (p - 1)) := by rfl
/-- Successor step for `subsolverIterR`. -/
@[simp, grind =] theorem subsolverIterR_succ (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (p ε M : ℝ) (t : ℕ) : subsolverIterR A b p ε M (t + 1) = subsolverNextR
      (subsolverIterR A b p ε M t) (subsolverIterX A b p ε M t) (p / (p - 1)) ε M := by rfl

/-- Positivity of `subsolverIterR` at all steps and coordinates. -/
theorem subsolverIterR_pos {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    (hn : 0 < n) {p ε M : ℝ} (hp : 1 < p) (hε : 0 ≤ ε) (hM : 0 < M) (t : ℕ) (i : Fin n) :
    0 < subsolverIterR A b p ε M t i := by
  have hq : 0 < p / (p - 1) := div_pos (by linarith) (sub_pos.mpr hp)
  induction t generalizing i with
  | zero => exact subsolverInit_pos hn _ i
  | succ _ ih => exact subsolverNextR_pos ih hq hε hM i

/-- Coordinatewise monotonicity of `subsolverIterR`. -/
theorem subsolverIterR_mono {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    (hn : 0 < n) {p ε M : ℝ} (hp : 1 < p) (hε : 0 ≤ ε) (hM : 0 < M)
    {s t : ℕ} (hst : s ≤ t) (i : Fin n) :
    subsolverIterR A b p ε M s i ≤ subsolverIterR A b p ε M t i := by
  have hq : 0 < p / (p - 1) := div_pos (by linarith) (sub_pos.mpr hp)
  induction t with
  | zero => obtain rfl : s = 0 := Nat.le_zero.mp hst; exact le_rfl
  | succ t ih =>
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans
        (le_subsolverNextR (fun j ↦ (subsolverIterR_pos hn hp hε hM t j).le) hq hε hM i)

/-- Lower bound `1 ≤ ‖r^(t)‖_q` for all `t`. -/
theorem lpNormVec_subsolverIterR_ge_one {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    (hn : 0 < n) {p ε M : ℝ} (hp : 1 < p) (hε : 0 ≤ ε) (hM : 0 < M) (t : ℕ) :
    1 ≤ lpNormVec (p / (p - 1)) (subsolverIterR A b p ε M t) := by
  have hq : 0 < p / (p - 1) := div_pos (by linarith) (sub_pos.mpr hp)
  nth_rw 1 [← lpNormVec_subsolverInit hn hq]
  exact lpNormVec_le_lpNormVec_of_abs_le hq fun i ↦ by
    rw [abs_of_pos (subsolverInit_pos hn _ i), abs_of_pos (subsolverIterR_pos hn hp hε hM t i)]
    exact subsolverIterR_mono hn hp hε hM (Nat.zero_le t) i

/-- High-scale iteration subset `T_hi` among the first `T` steps (`omitted-proofs.tex:208-210`). -/
noncomputable def subsolverHiSet (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (p ε M : ℝ) (T : ℕ) : Finset ℕ := (Finset.range T).filter fun t ↦
  ∃ i : Fin n, subsolverThresh n (p / (p - 1)) ε < subsolverIterAlpha A b p ε M t i
/-- Definitional formula for `subsolverHiSet`. -/
theorem subsolverHiSet_def (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (p ε M : ℝ) (T : ℕ) :
    subsolverHiSet A b p ε M T = (Finset.range T).filter fun t ↦
      ∃ i : Fin n, subsolverThresh n (p / (p - 1)) ε < subsolverIterAlpha A b p ε M t i := by rfl
/-- Membership characterization for `subsolverHiSet`. -/
theorem mem_subsolverHiSet {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {p ε M : ℝ} {T t : ℕ} : t ∈ subsolverHiSet A b p ε M T ↔ t < T ∧
      ∃ i : Fin n, subsolverThresh n (p / (p - 1)) ε < subsolverIterAlpha A b p ε M t i := by
  rw [subsolverHiSet_def, Finset.mem_filter, Finset.mem_range]
/-- Low-scale iteration subset `T_lo` among the first `T` steps (`omitted-proofs.tex:208-211`). -/
noncomputable def subsolverLoSet (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (p ε M : ℝ) (T : ℕ) : Finset ℕ := (Finset.range T).filter fun t ↦
  ∀ i : Fin n, subsolverIterAlpha A b p ε M t i ≤ subsolverThresh n (p / (p - 1)) ε
/-- Definitional formula for `subsolverLoSet`. -/
theorem subsolverLoSet_def (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (p ε M : ℝ) (T : ℕ) :
    subsolverLoSet A b p ε M T = (Finset.range T).filter fun t ↦
      ∀ i : Fin n, subsolverIterAlpha A b p ε M t i ≤ subsolverThresh n (p / (p - 1)) ε := by rfl
/-- Membership characterization for `subsolverLoSet`. -/
theorem mem_subsolverLoSet {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {p ε M : ℝ} {T t : ℕ} : t ∈ subsolverLoSet A b p ε M T ↔ t < T ∧
      ∀ i : Fin n, subsolverIterAlpha A b p ε M t i ≤ subsolverThresh n (p / (p - 1)) ε := by
  rw [subsolverLoSet_def, Finset.mem_filter, Finset.mem_range]

/-- Outcome of Algorithm 2 (`\subsolver(A, b, \epsilon, M)`). -/
inductive SubsolverOutcome (n : ℕ) where
  | primal (x : Fin n → ℝ) : SubsolverOutcome n
  | dual (r : Fin n → ℝ) : SubsolverOutcome n
  | incomplete : SubsolverOutcome n

/-- Recursive loop state transition for Algorithm 2 (`low-precision.tex:77-103`). -/
noncomputable def runSubsolverLoop (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (p ε M : ℝ) : ℕ → (Fin n → ℝ) → (Fin n → ℝ) → ℕ → ℕ → SubsolverOutcome n × ℕ
  | 0, r, _, _, solves =>
    let q := p / (p - 1)
    if 1 / ε < lpNormVec q r then (.dual ((lpNormVec q r)⁻¹ • r), solves)
    else (.incomplete, solves)
  | k + 1, r, sSum, loCount, solves =>
    let q := p / (p - 1)
    if 1 / ε < lpNormVec q r then (.dual ((lpNormVec q r)⁻¹ • r), solves)
    else
      let x := energyMinimizer A b r; let α := subsolverAlpha r x q ε M
      if ∀ i : Fin n, α i = 1 then (.primal x, solves + 1)
      else
        let r' := subsolverNextR r x q ε M; let S := subsolverThresh n q ε
        let sSum' := if ∀ i : Fin n, α i ≤ S then sSum + x else sSum
        let loCount' := if ∀ i : Fin n, α i ≤ S then loCount + 1 else loCount
        if 0 < loCount' ∧ lpNormVec (2 * p) ((loCount' : ℝ)⁻¹ • sSum') ≤ (1 + ε) * M then
          (.primal ((loCount' : ℝ)⁻¹ • sSum'), solves + 1)
        else runSubsolverLoop A b p ε M k r' sSum' loCount' (solves + 1)
/-- Zero-fuel clause of `runSubsolverLoop`. -/
theorem runSubsolverLoop_zero (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (p ε M : ℝ) (r sSum : Fin n → ℝ) (loCount solves : ℕ) :
    runSubsolverLoop A b p ε M 0 r sSum loCount solves =
      let q := p / (p - 1)
      if 1 / ε < lpNormVec q r then (.dual ((lpNormVec q r)⁻¹ • r), solves)
      else (.incomplete, solves) := by rfl
/-- Recursive step clause of `runSubsolverLoop`. -/
theorem runSubsolverLoop_succ (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (p ε M : ℝ) (k : ℕ) (r sSum : Fin n → ℝ) (loCount solves : ℕ) :
    runSubsolverLoop A b p ε M (k + 1) r sSum loCount solves =
      let q := p / (p - 1)
      if 1 / ε < lpNormVec q r then (.dual ((lpNormVec q r)⁻¹ • r), solves)
      else
        let x := energyMinimizer A b r; let α := subsolverAlpha r x q ε M
        if ∀ i : Fin n, α i = 1 then (.primal x, solves + 1)
        else
          let r' := subsolverNextR r x q ε M; let S := subsolverThresh n q ε
          let sSum' := if ∀ i : Fin n, α i ≤ S then sSum + x else sSum
          let loCount' := if ∀ i : Fin n, α i ≤ S then loCount + 1 else loCount
          if 0 < loCount' ∧ lpNormVec (2 * p) ((loCount' : ℝ)⁻¹ • sSum') ≤ (1 + ε) * M then
            (.primal ((loCount' : ℝ)⁻¹ • sSum'), solves + 1)
          else runSubsolverLoop A b p ε M k r' sSum' loCount' (solves + 1) := by rfl

/-- Execution of Algorithm 2 (`\subsolver(A, b, \epsilon, M)`) for `maxSteps` steps. -/
noncomputable def runSubsolver (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (p ε M : ℝ) (maxSteps : ℕ) : SubsolverOutcome n :=
  (runSubsolverLoop A b p ε M maxSteps (subsolverInit n (p / (p - 1))) 0 0 0).1
/-- Definitional formula for `runSubsolver`. -/
theorem runSubsolver_def (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (p ε M : ℝ) (maxSteps : ℕ) : runSubsolver A b p ε M maxSteps =
      (runSubsolverLoop A b p ε M maxSteps (subsolverInit n (p / (p - 1))) 0 0 0).1 := by rfl
/-- Exact number of linear-system (`energyMinimizer`) calls made by `runSubsolver`. -/
noncomputable def subsolverSolveCount (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (p ε M : ℝ) (maxSteps : ℕ) : ℕ :=
  (runSubsolverLoop A b p ε M maxSteps (subsolverInit n (p / (p - 1))) 0 0 0).2
/-- Definitional formula for `subsolverSolveCount`. -/
theorem subsolverSolveCount_def (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (p ε M : ℝ) (maxSteps : ℕ) : subsolverSolveCount A b p ε M maxSteps =
      (runSubsolverLoop A b p ε M maxSteps (subsolverInit n (p / (p - 1))) 0 0 0).2 := by rfl

end SubsolverDefs

/-! ### 2. Progress Invariant, Case 1 Valid Rule, and Case 3 Dual Certificate -/

section InvariantAndCases

variable {d n : ℕ}

private lemma rpow_sub_one_mul {a q : ℝ} (ha : 0 < a) : a ^ (q - 1) * a = a ^ q := by
  calc a ^ (q - 1) * a = a ^ (q - 1) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = a ^ ((q - 1) + 1) := (Real.rpow_add ha _ _).symm
    _ = a ^ q := by ring_nf

private lemma sum_rpow_eq_lpNormVec_rpow {q : ℝ} (hq : 0 < q) {r : Fin n → ℝ}
    (hr : ∀ i, 0 ≤ r i) : ∑ i : Fin n, r i ^ q = lpNormVec q r ^ q := by
  rw [lpNormVec_rpow_eq_sum hq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_nonneg (hr i)]

private lemma rpow_tangent_bound {q a b : ℝ} (hq : 1 < q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    q * a ^ (q - 1) * b ≤ (q - 1) * a ^ q + b ^ q := by
  have hq0 : 0 < q := by linarith
  have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := (q - 1) / q) (w₂ := 1 / q)
    (p₁ := a ^ q) (p₂ := b ^ q) (div_nonneg (by linarith) hq0.le) (one_div_pos.mpr hq0).le
    (Real.rpow_nonneg ha q) (Real.rpow_nonneg hb q) (by field_simp [hq0.ne']; ring)
  rw [← Real.rpow_mul ha, show q * ((q - 1) / q) = q - 1 by field_simp [hq0.ne'],
    ← Real.rpow_mul hb, mul_one_div_cancel hq0.ne', Real.rpow_one] at hgm
  calc q * a ^ (q - 1) * b = q * (a ^ (q - 1) * b) := by ring
    _ ≤ q * ((q - 1) / q * a ^ q + 1 / q * b ^ q) := mul_le_mul_of_nonneg_left hgm hq0.le
    _ = (q - 1) * a ^ q + b ^ q := by field_simp [hq0.ne']

/-- Resistance-increase denominator bound (`low-precision.tex:160`, `omitted-proofs.tex:241-249`).
-/
theorem lpNormVec_sub_inv_ge {q : ℝ} (hq : 1 < q) {u v : Fin n → ℝ} (hu : u ≠ 0)
    (huv : lpNormVec q u < lpNormVec q v) :
    q * lpNormVec q u ^ (q - 1) / (lpNormVec q v ^ q - lpNormVec q u ^ q) ≤
      (lpNormVec q v - lpNormVec q u)⁻¹ := by
  let a := lpNormVec q u; let b := lpNormVec q v
  have ha : 0 < a := (lpNormVec_pos_iff q u).mpr hu
  have hb : 0 < b := ha.trans huv
  have hbq : 0 < b ^ q - a ^ q := sub_pos.mpr (Real.rpow_lt_rpow ha.le huv (by linarith))
  have hmul : q * a ^ (q - 1) * (b - a) ≤ b ^ q - a ^ q := by
    have htang := rpow_tangent_bound hq ha.le hb.le
    have haq : q * a ^ (q - 1) * a = q * a ^ q := by rw [mul_assoc, rpow_sub_one_mul ha]
    linarith [show q * a ^ (q - 1) * (b - a) = q * a ^ (q - 1) * b - q * a ^ (q - 1) * a by ring]
  rw [div_le_iff₀ hbq, inv_eq_one_div, div_mul_eq_mul_div, one_mul, le_div_iff₀ (sub_pos.mpr huv)]
  exact hmul

private lemma subsolver_invariant_coord {q ε M : ℝ} (hq : 1 < q) (hε : 0 < ε) (hM : 0 < M)
    {r x : Fin n → ℝ} (hr : ∀ i, 0 < r i) (i : Fin n) :
    let r' := subsolverNextR r x q ε M
    M ^ 2 * (r' i ^ q - r i ^ q) ≤
      q * lpNormVec q r ^ (q - 1) * (r i * x i ^ 2 * (1 - r i / r' i)) := by
  intro r'; let α := subsolverAlpha r x q ε M; have hq0 : 0 < q := by linarith
  rcases eq_or_lt_of_le (one_le_subsolverAlpha r x hq0 hε.le hM i) with h1 | hgt
  · have hr'_eq : r' i = r i := by dsimp [r', α]; rw [subsolverNextR_apply, ← h1, mul_one]
    rw [hr'_eq, div_self (hr i).ne', sub_self, sub_self, mul_zero, mul_zero, mul_zero]
  · have hα_pos : 0 < α i := by linarith
    have hα_sub : α i ^ q - 1 ≤ q * α i ^ (q - 1) * (α i - 1) := by
      have htang := rpow_tangent_bound hq hα_pos.le zero_le_one
      rw [Real.one_rpow, mul_one] at htang
      have hmul : q * α i ^ (q - 1) * (α i - 1) =
          q * (α i ^ (q - 1) * α i) - q * α i ^ (q - 1) := by ring
      rw [rpow_sub_one_mul hα_pos] at hmul; linarith
    have hcond := (one_lt_subsolverAlpha_iff hq0 hε hM i).mp hgt
    have hγ_eq : α i ^ q = x i ^ 2 * lpNormVec q r ^ (q - 1) / (M ^ 2 * r i ^ (q - 1)) := by
      dsimp [α]; rw [subsolverAlpha_rpow_q r x hq0 hε.le hM i, subsolverGamma_def]
      simp only [hcond, ↓reduceIte]
    have hx_eq : x i ^ 2 * lpNormVec q r ^ (q - 1) = α i ^ q * (M ^ 2 * r i ^ (q - 1)) := by
      rw [hγ_eq, div_mul_cancel₀ _
        (mul_ne_zero (sq_pos_of_pos hM).ne' (Real.rpow_pos_of_pos (hr i) _).ne')]
    have hsub_eq : M ^ 2 * (r' i ^ q - r i ^ q) = M ^ 2 * r i ^ q * (α i ^ q - 1) := by
      change M ^ 2 * ((r i * α i) ^ q - r i ^ q) = _; rw [Real.mul_rpow (hr i).le hα_pos.le]; ring
    have h1_sub : 1 - r i / r' i = (α i - 1) / α i := by
      change 1 - r i / (r i * α i) = _
      rw [div_mul_eq_div_div, div_self (hr i).ne']; field_simp [hα_pos.ne']
    have hrq : r i * r i ^ (q - 1) = r i ^ q := by rw [mul_comm, rpow_sub_one_mul (hr i)]
    have hαq : α i ^ q / α i = α i ^ (q - 1) := by
      rw [← rpow_sub_one_mul hα_pos, mul_div_cancel_right₀ _ hα_pos.ne']
    rw [hsub_eq, h1_sub, show q * lpNormVec q r ^ (q - 1) * (r i * x i ^ 2 * ((α i - 1) / α i)) =
        q * r i * (x i ^ 2 * lpNormVec q r ^ (q - 1)) * ((α i - 1) / α i) by ring, hx_eq,
      show q * r i * (α i ^ q * (M ^ 2 * r i ^ (q - 1))) * ((α i - 1) / α i) =
        M ^ 2 * (r i * r i ^ (q - 1)) * (q * (α i ^ q / α i) * (α i - 1)) by ring, hrq, hαq]
    exact mul_le_mul_of_nonneg_left hα_sub
      (mul_nonneg (sq_nonneg M) (Real.rpow_nonneg (hr i).le q))

/-- Dual progress invariant (Lemma D.1, `omitted-proofs.tex:186-189`). -/
theorem subsolver_invariant {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {p ε M : ℝ} (hp : 1 < p) (hε : 0 < ε) (hM : 0 < M)
    {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b)
    (hi : ∃ i : Fin n, 1 < subsolverAlpha r (energyMinimizer A b r) (p / (p - 1)) ε M i) :
    let q := p / (p - 1); let r' := subsolverNextR r (energyMinimizer A b r) q ε M
    lpNormVec q r < lpNormVec q r' ∧
      M ^ 2 * (lpNormVec q r' - lpNormVec q r) ≤ energy A b r' - energy A b r := by
  intro q r'
  have hq : 1 < q := (one_lt_div (sub_pos.mpr hp)).mpr (by linarith)
  have hq0 : 0 < q := by linarith
  have hr' : ∀ i, 0 < r' i := fun i ↦ subsolverNextR_pos hr hq0 hε.le hM i
  obtain ⟨i₀, hi₀⟩ := hi
  have hsum_lt : lpNormVec q r ^ q < lpNormVec q r' ^ q := by
    rw [lpNormVec_rpow_eq_sum hq0, lpNormVec_rpow_eq_sum hq0]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · rw [abs_of_pos (hr i), abs_of_pos (hr' i)]
      exact Real.rpow_le_rpow (hr i).le
        (le_subsolverNextR (fun j ↦ (hr j).le) hq0 hε.le hM i) hq0.le
    · rw [abs_of_pos (hr i₀), abs_of_pos (hr' i₀)]
      exact Real.rpow_lt_rpow (hr i₀).le (lt_mul_of_one_lt_right (hr i₀) hi₀) hq0
  have hnorm_lt : lpNormVec q r < lpNormVec q r' := by
    by_contra hnot; linarith [Real.rpow_le_rpow (lpNormVec_nonneg q r') (not_lt.mp hnot) hq0.le]
  refine ⟨hnorm_lt, ?_⟩
  have hr_ne : r ≠ 0 := fun h ↦ absurd (congrFun h i₀) (hr i₀).ne'
  have hnorm_pos : 0 < lpNormVec q r := (lpNormVec_pos_iff q r).mpr hr_ne
  have hsum_ineq : M ^ 2 * (lpNormVec q r' ^ q - lpNormVec q r ^ q) ≤
      q * lpNormVec q r ^ (q - 1) * (energy A b r' - energy A b r) := by
    rw [← sum_rpow_eq_lpNormVec_rpow hq0 fun i ↦ (hr' i).le,
      ← sum_rpow_eq_lpNormVec_rpow hq0 fun i ↦ (hr i).le, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ ↦ subsolver_invariant_coord hq hε hM hr i).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (energy_sub_ge hr hr' hb)
      (mul_nonneg hq0.le (Real.rpow_nonneg hnorm_pos.le _))
  have hqdiff : 0 < lpNormVec q r' ^ q - lpNormVec q r ^ q := sub_pos.mpr hsum_lt
  have hcross : q * lpNormVec q r ^ (q - 1) * (lpNormVec q r' - lpNormVec q r) ≤
      lpNormVec q r' ^ q - lpNormVec q r ^ q := by
    have h2 := mul_le_mul_of_nonneg_left (lpNormVec_sub_inv_ge hq hr_ne hnorm_lt) hqdiff.le
    rw [mul_div_cancel₀ _ hqdiff.ne', inv_eq_one_div, mul_one_div,
      le_div_iff₀ (sub_pos.mpr hnorm_lt)] at h2
    exact h2
  exact le_of_mul_le_mul_left (calc
    q * lpNormVec q r ^ (q - 1) * (M ^ 2 * (lpNormVec q r' - lpNormVec q r))
      = M ^ 2 * (q * lpNormVec q r ^ (q - 1) * (lpNormVec q r' - lpNormVec q r)) := by ring
    _ ≤ M ^ 2 * (lpNormVec q r' ^ q - lpNormVec q r ^ q) :=
        mul_le_mul_of_nonneg_left hcross (sq_nonneg M)
    _ ≤ q * lpNormVec q r ^ (q - 1) * (energy A b r' - energy A b r) := hsum_ineq)
    (mul_pos hq0 (Real.rpow_pos_of_pos hnorm_pos _))

/-- Case 1 primal validity (Lemma D.2, `omitted-proofs.tex:191-195`). -/
theorem subsolver_valid_rule (hn : 0 < n) {p ε M : ℝ} (hp : 1 < p) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    {r x : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (hx : ∀ i : Fin n, x i ^ 2 * lpNormVec (p / (p - 1)) r ^ (p / (p - 1) - 1) /
      r i ^ (p / (p - 1) - 1) ≤ (1 + ε) * M ^ 2) : lpNormVec (2 * p) x ≤ (1 + ε) * M := by
  let q := p / (p - 1)
  have hp0 : 0 < p := by linarith
  have h2p : 0 < 2 * p := by positivity
  have hq : 0 < q := div_pos hp0 (sub_pos.mpr hp)
  have hnorm_pos : 0 < lpNormVec q r :=
    (lpNormVec_pos_iff q r).mpr (fun h ↦ absurd (congrFun h ⟨0, hn⟩) (hr ⟨0, hn⟩).ne')
  have hpq : p * (q - 1) = q := by
    have hp1 : p - 1 ≠ 0 := by linarith
    dsimp [q]; field_simp [hp1]; ring
  have h1ε : 1 + ε ≤ (1 + ε) ^ 2 := by nlinarith
  have hterm : ∀ i : Fin n,
      |x i| ^ (2 * p) ≤ ((1 + ε) * M) ^ (2 * p) * (r i ^ q / lpNormVec q r ^ q) := fun i ↦ by
    have hri_pos := Real.rpow_pos_of_pos (hr i) (q - 1)
    have hnorm_q1 := Real.rpow_pos_of_pos hnorm_pos (q - 1)
    have hxi2 : x i ^ 2 ≤ (1 + ε) ^ 2 * M ^ 2 * (r i ^ (q - 1) / lpNormVec q r ^ (q - 1)) := by
      rw [mul_div_assoc', le_div_iff₀ hnorm_q1]
      exact ((div_le_iff₀ hri_pos).mp (hx i)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1ε (sq_nonneg M)) hri_pos.le)
    have hrpow := Real.rpow_le_rpow (sq_nonneg (x i)) hxi2 hp0.le
    rw [← sq_abs (x i), ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)] at hrpow
    refine hrpow.trans_eq ?_
    rw [Real.mul_rpow (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (div_nonneg hri_pos.le hnorm_q1.le),
      Real.div_rpow hri_pos.le hnorm_q1.le, ← Real.rpow_mul (hr i).le,
      ← Real.rpow_mul hnorm_pos.le, mul_comm (q - 1) p, hpq,
      show (1 + ε) ^ 2 * M ^ 2 = ((1 + ε) * M) ^ 2 by ring, ← Real.rpow_two,
      ← Real.rpow_mul (mul_nonneg (by linarith) hM)]
  have hsum : lpNormVec (2 * p) x ^ (2 * p) ≤ ((1 + ε) * M) ^ (2 * p) := by
    rw [lpNormVec_rpow_eq_sum h2p]
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
    rw [← Finset.mul_sum, ← Finset.sum_div, sum_rpow_eq_lpNormVec_rpow hq fun i ↦ (hr i).le,
      div_self (Real.rpow_pos_of_pos hnorm_pos q).ne', mul_one]
  by_contra hnot
  linarith [Real.rpow_lt_rpow (mul_nonneg (by linarith) hM) (not_le.mp hnot) h2p]

/-- Sharpness counterexample showing `1 - ε ≥ (1 + ε)⁻²` fails at `ε = 1`
(`low-precision.tex:154`, `omitted-proofs.tex:295`). -/
theorem not_one_sub_ge_inv_one_add_sq_at_one : ¬ ((1 - (1 : ℝ)) ≥ 1 / (1 + 1) ^ 2) := by norm_num

/-- Concrete `runSubsolver` counterexample refuting the unrestricted Case-3 dual lower bound
Lemma D.3 (`low-precision.tex:154`, `omitted-proofs.tex:199`) when
`ε = 1 > (√5 - 1) / 2`: on `d = 1, n = 512, p = 9, M = 1, ε = 1`, Algorithm 2 returns
`.dual rHat` with `‖rHat‖_q = 1` and `energy A b rHat < M ^ 2 / (1 + ε) ^ 2`. -/
theorem lem_resistance_increase_average_counterexample :
    let A : Matrix (Fin 1) (Fin 512) ℝ := Matrix.of (fun _ i ↦ if i = 0 then 1 else 0)
    let b : Fin 1 → ℝ := ![21 / 10]
    let p : ℝ := 9
    let q : ℝ := p / (p - 1)
    let ε : ℝ := 1
    let M : ℝ := 1
    (∃ x : Fin 512 → ℝ, A *ᵥ x = b) ∧
      ∃ rHat : Fin 512 → ℝ,
        (∀ {maxSteps : ℕ}, 1 ≤ maxSteps →
          runSubsolver A b p ε M maxSteps = SubsolverOutcome.dual rHat) ∧
          lpNormVec q rHat = 1 ∧ energy A b rHat < M ^ 2 / (1 + ε) ^ 2 := by
  intro A b p q ε M
  let xStar : Fin 512 → ℝ := fun i ↦ if i = 0 then 21 / 10 else 0
  have hq : q = 9 / 8 := by norm_num [q, p]
  have hq0 : 0 < q := by rw [hq]; norm_num
  have hq_ge1 : 1 ≤ q := by rw [hq]; norm_num
  have hp : 1 < p := by norm_num [p]
  have hxStar_feas : A *ᵥ xStar = b := by
    ext i; fin_cases i
    simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [xStar]
  have hb : ∃ x : Fin 512 → ℝ, A *ᵥ x = b := ⟨xStar, hxStar_feas⟩
  refine ⟨hb, ?_⟩
  have hxmin : ∀ r : Fin 512 → ℝ, (∀ i, 0 < r i) → energyMinimizer A b r = xStar := by
    intro r hr
    set x := energyMinimizer A b r
    have hx_feas := mulVec_energyMinimizer hr hb
    have hx0 : x 0 = 21 / 10 := by
      have h0 := congrFun hx_feas 0
      simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
      exact h0
    have hE_eq : energy A b r = ∑ i : Fin 512, r i * x i ^ 2 := energy_eq_energyMinimizer hr hb
    have hE_le : energy A b r ≤ r 0 * (21 / 10) ^ 2 := by
      refine (energy_le_of_mulVec_eq (fun i ↦ (hr i).le) hxStar_feas).trans_eq ?_
      rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [xStar, hi])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [xStar]
    have hsum_zero : ∑ i ∈ Finset.univ.erase (0 : Fin 512), r i * x i ^ 2 = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ r i * x i ^ 2)
        (Finset.mem_univ (0 : Fin 512))
      have hnn : 0 ≤ ∑ i ∈ Finset.univ.erase (0 : Fin 512), r i * x i ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hr i).le (sq_nonneg _)
      rw [hx0] at hsplit; linarith
    have hrest : ∀ i : Fin 512, i ≠ 0 → x i = 0 := fun i hi ↦ by
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hr j).le (sq_nonneg (x j))).mp hsum_zero i
          (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left (hr i).ne')
    ext i; by_cases hi : i = 0
    · subst hi; simp [xStar, hx0]
    · simp [xStar, hi, hrest i hi]
  let r0 := subsolverInit 512 q
  have hr0_val : ∀ i : Fin 512, r0 i = 1 / 256 := fun i ↦ by
    dsimp [r0]; rw [subsolverInit_apply, hq]
    rw [show ((512 : ℕ) : ℝ) = (2 : ℝ) ^ (9 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      show (9 : ℝ) * -(1 / (9 / 8 : ℝ)) = (-8 : ℤ) by norm_num, Real.rpow_intCast]
    norm_num
  have hr0_pos : ∀ i : Fin 512, 0 < r0 i := fun i ↦ by rw [hr0_val]; norm_num
  have hnorm0 : lpNormVec q r0 = 1 := lpNormVec_subsolverInit (by norm_num) hq0
  have hx0 : energyMinimizer A b r0 = xStar := hxmin r0 hr0_pos
  let α := subsolverAlpha r0 xStar q ε M
  have hr0_qm1 : r0 0 ^ (q - 1) = 1 / 2 := by
    rw [hr0_val, hq, show (1 / 256 : ℝ) = (2 : ℝ) ^ (-8 : ℝ) by
      rw [show (-8 : ℝ) = (-8 : ℤ) by norm_num, Real.rpow_intCast]; norm_num,
      ← Real.rpow_mul (by norm_num), show (-8 : ℝ) * (9 / 8 - 1) = (-1 : ℤ) by norm_num,
      Real.rpow_intCast]
    norm_num
  have hγ0 : subsolverGamma r0 xStar q ε M 0 = 441 / 50 := by
    have hv : xStar 0 ^ 2 * lpNormVec q r0 ^ (q - 1) / r0 0 ^ (q - 1) = 441 / 50 := by
      rw [hnorm0, Real.one_rpow, hr0_qm1]; simp [xStar]; norm_num
    rw [subsolverGamma_def, hv]
    have hcond : (1 + ε) * M ^ 2 ≤ 441 / 50 := by norm_num [ε, M]
    simp only [hcond, ↓reduceIte]
    rw [show xStar 0 ^ 2 * lpNormVec q r0 ^ (q - 1) / (M ^ 2 * r0 0 ^ (q - 1)) =
      (xStar 0 ^ 2 * lpNormVec q r0 ^ (q - 1) / r0 0 ^ (q - 1)) / M ^ 2 by ring, hv]
    norm_num [M]
  have hα0_gt1 : 1 < α 0 := by
    dsimp [α]; rw [one_lt_subsolverAlpha_iff hq0 (by norm_num [ε]) (by norm_num [M]) 0,
      hnorm0, Real.one_rpow, hr0_qm1]
    simp only [xStar, ↓reduceIte]; norm_num [ε, M]
  have hα0_le : α 0 ≤ 441 / 50 := by
    dsimp [α]; rw [subsolverAlpha_def, hγ0, hq]
    exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have hα_rest : ∀ i : Fin 512, i ≠ 0 → α i = 1 := fun i hi ↦ by
    dsimp [α]; rw [subsolverAlpha_def, subsolverGamma_def]
    have hxi : xStar i = 0 := by simp [xStar, hi]
    rw [hxi]; split_ifs with h
    · simp only [sq, zero_mul, zero_div] at h; norm_num [ε, M] at h
    · exact Real.one_rpow _
  let S := subsolverThresh 512 q ε
  have hS_ge : 22 ≤ S := by
    have h1 : (22 : ℝ) ≤ ((512 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsq : (22 : ℝ) ^ 2 ≤ ((512 : ℕ) : ℝ) := by norm_num
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow] at this
    have h2 : ((512 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ ((512 : ℕ) : ℝ) ^ (2 / (2 * q + 1)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hq]; norm_num)
    dsimp [S]; rw [subsolverThresh_def]
    simpa only [ε, div_self (by norm_num : (1 : ℝ) ≠ 0), Real.one_rpow, mul_one] using
      h1.trans h2
  have h_all_le : ∀ i : Fin 512, α i ≤ S := fun i ↦ by
    by_cases hi : i = 0
    · subst hi; exact hα0_le.trans (by linarith)
    · rw [hα_rest i hi]; linarith
  have hnot_c1 : ¬ ∀ i : Fin 512, α i = 1 := fun h ↦ by linarith [h 0, hα0_gt1]
  have hxStar_norm : lpNormVec (2 * p) xStar = 21 / 10 := by
    have h2p : 0 < 2 * p := by norm_num [p]
    have hpow : lpNormVec (2 * p) xStar ^ (2 * p) = (21 / 10 : ℝ) ^ (2 * p) := by
      rw [lpNormVec_rpow_eq_sum h2p, Finset.sum_eq_single 0
        (fun i _ hi ↦ by simp [xStar, hi, Real.zero_rpow h2p.ne'])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [xStar, ↓reduceIte]
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 21 / 10)]
    exact (Real.rpow_left_inj (lpNormVec_nonneg _ _) (by norm_num) h2p.ne').mp hpow
  have hnot_c2 : ¬ (0 < (1 : ℕ) ∧ lpNormVec (2 * p) ((1 : ℝ)⁻¹ • xStar) ≤ (1 + ε) * M) := by
    rintro ⟨_, hle⟩; rw [inv_one, one_smul, hxStar_norm] at hle; norm_num [ε, M] at hle
  let r1 := subsolverNextR r0 xStar q ε M
  have hr1_pos : ∀ i : Fin 512, 0 < r1 i := fun i ↦
    subsolverNextR_pos hr0_pos hq0 (by norm_num [ε]) (by norm_num [M]) i
  have hinv := subsolver_invariant (A := A) (b := b) (p := p) (ε := ε) (M := M) hp
    (by norm_num [ε]) (by norm_num [M]) hr0_pos hb ⟨0, by simpa [hx0] using hα0_gt1⟩
  have hnorm1_gt : 1 / ε < lpNormVec q r1 := by
    have hq_def : p / (p - 1) = q := rfl
    have hlt : lpNormVec q r0 < lpNormVec q r1 := by
      simpa only [hq_def, hx0] using hinv.1
    simpa [ε, hnorm0] using hlt
  have hnorm1_pos : 0 < lpNormVec q r1 := lt_trans (by norm_num [ε]) hnorm1_gt
  let rHat := (lpNormVec q r1)⁻¹ • r1
  refine ⟨rHat, fun {maxSteps} hmax ↦ ?_, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, maxSteps = k + 1 := ⟨maxSteps - 1, by omega⟩
    have h0_exit : ¬ 1 / ε < lpNormVec q r0 := by rw [hnorm0]; norm_num [ε]
    have hstep0 : runSubsolverLoop A b p ε M (k + 1) r0 0 0 0 =
        runSubsolverLoop A b p ε M k r1 xStar 1 1 := by
      rw [runSubsolverLoop_succ]; dsimp only
      split_ifs with h0 h1 h2 h3 h4
      · exact absurd h0 h0_exit
      · exact absurd (by simpa only [hx0] using h1) hnot_c1
      · exact absurd (by simpa only [hx0, zero_add, Nat.cast_one] using h3) hnot_c2
      · simp only [hx0, zero_add]; rfl
      · exact absurd (by simpa only [hx0] using h_all_le) h2
      · exact absurd (by simpa only [hx0] using h_all_le) h2
    rw [runSubsolver_def, show subsolverInit 512 (p / (p - 1)) = r0 from rfl, hstep0]
    cases k with
    | zero =>
      rw [runSubsolverLoop_zero]; dsimp only
      split_ifs with h1 <;> [rfl; exact absurd hnorm1_gt h1]
    | succ k' =>
      rw [runSubsolverLoop_succ]; dsimp only
      split_ifs with h1 <;> [rfl; exact absurd hnorm1_gt h1]
  · dsimp [rHat]
    rw [lpNormVec_smul hq_ge1, abs_of_pos (inv_pos.mpr hnorm1_pos), inv_mul_cancel₀ hnorm1_pos.ne']
  · have hE1 : energy A b r1 = r1 0 * (21 / 10) ^ 2 := by
      rw [energy_eq_energyMinimizer hr1_pos hb, hxmin r1 hr1_pos]
      rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [xStar, hi])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [xStar]
    have hr1_0 : r1 0 ≤ 441 / 12800 := by
      dsimp [r1]; rw [subsolverNextR_apply, hr0_val 0]
      exact (mul_le_mul_of_nonneg_left hα0_le (by norm_num)).trans (by norm_num)
    have hE1_pos : 0 < energy A b r1 := by
      rw [hE1]; exact mul_pos (hr1_pos 0) (by norm_num)
    have hE_hat : energy A b rHat = energy A b r1 / lpNormVec q r1 := by
      dsimp [rHat]
      rw [energy_def, Matrix.weightedMinEnergy_smul A b r1 (inv_pos.mpr hnorm1_pos).le,
        ← energy_def, inv_mul_eq_div]
    have hdiv_lt : energy A b r1 / lpNormVec q r1 < energy A b r1 :=
      div_lt_self hE1_pos (by simpa [ε] using hnorm1_gt)
    have hE1_lt : energy A b r1 < M ^ 2 / (1 + ε) ^ 2 := by
      rw [hE1]
      have hmul : r1 0 * (21 / 10 : ℝ) ^ 2 ≤ (441 / 12800 : ℝ) * (21 / 10) ^ 2 :=
        mul_le_mul_of_nonneg_right hr1_0 (by norm_num)
      linarith [show (441 / 12800 : ℝ) * (21 / 10) ^ 2 < M ^ 2 / (1 + ε) ^ 2 by norm_num [M, ε]]
    exact hE_hat ▸ hdiv_lt.trans hE1_lt


private lemma inv_one_add_sq_le_one_sub {ε : ℝ} (hε : 0 ≤ ε)
    (hε_hi : ε ≤ (Real.sqrt 5 - 1) / 2) : 1 / (1 + ε) ^ 2 ≤ 1 - ε := by
  rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]
  have hsq : (2 * ε + 1) ^ 2 ≤ 5 := (pow_le_pow_left₀ (by linarith)
    (by linarith : 2 * ε + 1 ≤ Real.sqrt 5) 2).trans_eq (Real.sq_sqrt (by norm_num))
  nlinarith

/-- Case 3 dual infeasibility certificate (Lemma D.3,
`omitted-proofs.tex:197-200`) for `0 < ε ≤ (√5 - 1) / 2`. -/
theorem subsolver_case3 {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {q ε M : ℝ} (hq : 1 ≤ q) (hε : 0 < ε) (hε_hi : ε ≤ (Real.sqrt 5 - 1) / 2)
    {r : ℕ → Fin n → ℝ} (T : ℕ) (hr0_nn : ∀ i, 0 ≤ r 0 i) (hr0_norm : lpNormVec q (r 0) = 1)
    (h_inv : ∀ t < T, M ^ 2 * (lpNormVec q (r (t + 1)) - lpNormVec q (r t)) ≤
      energy A b (r (t + 1)) - energy A b (r t)) (h_exit : 1 / ε ≤ lpNormVec q (r T)) :
    let rHat := (lpNormVec q (r T))⁻¹ • r T
    M ^ 2 * (1 - ε) ≤ energy A b (r T) / lpNormVec q (r T) ∧
      M ^ 2 / (1 + ε) ^ 2 ≤ energy A b (r T) / lpNormVec q (r T) ∧
      lpNormVec q rHat = 1 ∧ M ^ 2 / (1 + ε) ^ 2 ≤ energy A b rHat := by
  intro rHat; have hnormT_pos : 0 < lpNormVec q (r T) := lt_of_lt_of_le (one_div_pos.mpr hε) h_exit
  have htele : M ^ 2 * (lpNormVec q (r T) - 1) ≤ energy A b (r T) := by
    have hsum := Finset.sum_le_sum fun t (ht : t ∈ Finset.range T) ↦
      h_inv t (Finset.mem_range.mp ht)
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun t ↦ lpNormVec q (r t)) T,
      Finset.sum_range_sub (fun t ↦ energy A b (r t)) T, hr0_norm] at hsum
    linarith [energy_nonneg A b hr0_nn]
  have h1ε_le : 1 - ε ≤ 1 - (lpNormVec q (r T))⁻¹ := by
    have hinv_le : (lpNormVec q (r T))⁻¹ ≤ ε := by
      simpa only [one_div, inv_inv] using inv_anti₀ (one_div_pos.mpr hε) h_exit
    linarith
  have hratio1 : M ^ 2 * (1 - ε) ≤ energy A b (r T) / lpNormVec q (r T) := calc
    M ^ 2 * (1 - ε) ≤ M ^ 2 * (1 - (lpNormVec q (r T))⁻¹) :=
        mul_le_mul_of_nonneg_left h1ε_le (sq_nonneg M)
    _ = M ^ 2 * (lpNormVec q (r T) - 1) / lpNormVec q (r T) := by field_simp [hnormT_pos.ne']
    _ ≤ energy A b (r T) / lpNormVec q (r T) := div_le_div_of_nonneg_right htele hnormT_pos.le
  have hratio2 : M ^ 2 / (1 + ε) ^ 2 ≤ energy A b (r T) / lpNormVec q (r T) := calc
    M ^ 2 / (1 + ε) ^ 2 = M ^ 2 * (1 / (1 + ε) ^ 2) := by ring
    _ ≤ M ^ 2 * (1 - ε) :=
        mul_le_mul_of_nonneg_left (inv_one_add_sq_le_one_sub hε.le hε_hi) (sq_nonneg M)
    _ ≤ energy A b (r T) / lpNormVec q (r T) := hratio1
  have hrHat_norm : lpNormVec q rHat = 1 := by
    dsimp [rHat]
    rw [lpNormVec_smul hq, abs_of_pos (inv_pos.mpr hnormT_pos), inv_mul_cancel₀ hnormT_pos.ne']
  have hrHat_energy : energy A b rHat = energy A b (r T) / lpNormVec q (r T) := by
    dsimp [rHat]
    rw [energy_def, Matrix.weightedMinEnergy_smul A b (r T) (inv_pos.mpr hnormT_pos).le,
      ← energy_def, inv_mul_eq_div]
  exact ⟨hratio1, hratio2, hrHat_norm, hrHat_energy ▸ hratio2⟩

end InvariantAndCases

/-! ### 3. High-Scale Bound (`T_hi`): Counterexample and Sharp Repair -/

section BoundTHi

variable {d n : ℕ}

/-- Counterexample refuting the literal claim `T_hi ≤ n / (S^q * ε^q)` of
Lemma D.4 (`omitted-proofs.tex:214`) on `n = 2, d = 2, A = I_2, p = 2,
ε = 4/5, M = 1, b = ![√(49/(25√2)), √(179/(100√2))]`. -/
theorem lem_bound_t_hi_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : Fin 2 → ℝ :=
      ![Real.sqrt (49 / 25 / Real.sqrt 2), Real.sqrt (179 / 100 / Real.sqrt 2)]
    let S := subsolverThresh 2 2 (4 / 5)
    (∀ {maxSteps : ℕ}, 2 ≤ maxSteps →
      (∃ rHat, runSubsolver A b 2 (4 / 5) 1 maxSteps = SubsolverOutcome.dual rHat) ∧
        subsolverSolveCount A b 2 (4 / 5) 1 maxSteps = 2) ∧
      (subsolverHiSet A b 2 (4 / 5) 1 2).card = 2 ∧ (2 : ℝ) / (S ^ 2 * (4 / 5) ^ 2) < 2 := by
  intro A b S
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hq : (2 : ℝ) / (2 - 1) = 2 := by norm_num
  have hS5 : S ^ (5 : ℕ) = 5 := by
    dsimp [S]; rw [subsolverThresh_def, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]; norm_num
  have hxmin : ∀ r : Fin 2 → ℝ, (∀ i, 0 < r i) → energyMinimizer A b r = b := fun r hr ↦
    (Matrix.one_mulVec _).symm.trans (mulVec_energyMinimizer hr ⟨b, Matrix.one_mulVec b⟩)
  have hr0 : subsolverIterR A b 2 (4 / 5) 1 0 = fun _ ↦ (Real.sqrt 2)⁻¹ := by
    ext i; rw [subsolverIterR_zero, subsolverInit_apply, hq, Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow]; norm_num
  have hnorm0 : lpNormVec 2 (subsolverIterR A b 2 (4 / 5) 1 0) = 1 := by
    rw [subsolverIterR_zero, hq]; exact lpNormVec_subsolverInit (by norm_num) (by norm_num)
  have hx0 : subsolverIterX A b 2 (4 / 5) 1 0 = b :=
    hxmin _ fun i ↦ by rw [hr0]; exact inv_pos.mpr hsqrt2
  have hb0 : b 0 ^ 2 = 49 / 25 / Real.sqrt 2 := by dsimp [b]; exact Real.sq_sqrt (by positivity)
  have hb1 : b 1 ^ 2 = 179 / 100 / Real.sqrt 2 := by dsimp [b]; exact Real.sq_sqrt (by positivity)
  have hα0_0 : subsolverIterAlpha A b 2 (4 / 5) 1 0 0 = 7 / 5 := by
    have hv : b 0 ^ 2 * 1 / (Real.sqrt 2)⁻¹ = (7 / 5) ^ 2 := by
      rw [hb0]; field_simp [hsqrt2.ne']; norm_num
    rw [subsolverIterAlpha_def, hq, hx0, subsolverAlpha_def, subsolverGamma_def, hnorm0, hr0]
    dsimp only; simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, one_pow, one_mul, hv,
      show (1 + 4 / 5 : ℝ) * 1 ≤ (7 / 5) ^ 2 by norm_num, ↓reduceIte]
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by norm_num)]
  have hα0_1 : subsolverIterAlpha A b 2 (4 / 5) 1 0 1 = 1 := by
    have hv : b 1 ^ 2 * 1 / (Real.sqrt 2)⁻¹ = 179 / 100 := by rw [hb1]; field_simp [hsqrt2.ne']
    rw [subsolverIterAlpha_def, hq, hx0, subsolverAlpha_def, subsolverGamma_def, hnorm0, hr0]
    dsimp only; simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, one_pow, hv,
      show ¬ (1 + 4 / 5 : ℝ) * 1 ≤ 179 / 100 by norm_num, ↓reduceIte, Real.one_rpow]
  have hS_lt_0 : S < subsolverIterAlpha A b 2 (4 / 5) 1 0 0 :=
    hα0_0 ▸ lt_of_pow_lt_pow_left₀ 5 (by norm_num) (by rw [hS5]; norm_num)
  have hr1_0 : subsolverIterR A b 2 (4 / 5) 1 1 0 = (Real.sqrt 2)⁻¹ * (7 / 5) := by
    rw [subsolverIterR_succ, subsolverNextR_apply, ← subsolverIterAlpha_def, hr0, hα0_0]
  have hr1_1 : subsolverIterR A b 2 (4 / 5) 1 1 1 = (Real.sqrt 2)⁻¹ := by
    rw [subsolverIterR_succ, subsolverNextR_apply, ← subsolverIterAlpha_def, hr0, hα0_1, mul_one]
  have hnorm1 : lpNormVec 2 (subsolverIterR A b 2 (4 / 5) 1 1) = Real.sqrt 37 / 5 := by
    have hsq : lpNormVec 2 (subsolverIterR A b 2 (4 / 5) 1 1) ^ 2 = (Real.sqrt 37 / 5) ^ 2 := by
      rw [lpNormVec_two_sq_eq, Fin.sum_univ_two, hr1_0, hr1_1, mul_pow, inv_pow, div_pow,
        Real.sq_sqrt (by norm_num), div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [lpNormVec_nonneg 2 (subsolverIterR A b 2 (4 / 5) 1 1), Real.sqrt_nonneg 37]
  have hnorm1_le : lpNormVec 2 (subsolverIterR A b 2 (4 / 5) 1 1) ≤ 1 / (4 / 5 : ℝ) := by
    have h37 : Real.sqrt 37 ≤ 25 / 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hnorm1]; linarith
  have hx1 : subsolverIterX A b 2 (4 / 5) 1 1 = b := hxmin _ (Fin.forall_fin_two.mpr
    ⟨by rw [hr1_0]; positivity, by rw [hr1_1]; positivity⟩)
  have hα1_0 : subsolverIterAlpha A b 2 (4 / 5) 1 1 0 = 1 := by
    have h37 : Real.sqrt 37 < 45 / 7 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have hv : b 0 ^ 2 * (Real.sqrt 37 / 5) / ((Real.sqrt 2)⁻¹ * (7 / 5)) =
        7 * Real.sqrt 37 / 25 := by rw [hb0]; field_simp [hsqrt2.ne']; ring
    rw [subsolverIterAlpha_def, hq, hx1, subsolverAlpha_def, subsolverGamma_def, hnorm1, hr1_0]
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, one_pow, hv,
      show ¬ (1 + 4 / 5 : ℝ) * 1 ≤ 7 * Real.sqrt 37 / 25 by linarith, ↓reduceIte, Real.one_rpow]
  have hγ1_1 : 2 < subsolverGamma (subsolverIterR A b 2 (4 / 5) 1 1) b 2 (4 / 5) 1 1 := by
    have h37 : (6 : ℝ) < Real.sqrt 37 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hv : b 1 ^ 2 * (Real.sqrt 37 / 5) / (Real.sqrt 2)⁻¹ = 179 * Real.sqrt 37 / 500 := by
      rw [hb1]; field_simp [hsqrt2.ne']; ring
    rw [subsolverGamma_def, hnorm1, hr1_1]
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, one_pow, one_mul, hv,
      show (1 + 4 / 5 : ℝ) * 1 ≤ 179 * Real.sqrt 37 / 500 by linarith, ↓reduceIte]
    linarith
  have hα1_1_sq : subsolverIterAlpha A b 2 (4 / 5) 1 1 1 ^ 2 =
      subsolverGamma (subsolverIterR A b 2 (4 / 5) 1 1) b 2 (4 / 5) 1 1 := by
    rw [subsolverIterAlpha_def, hq, hx1, ← Real.rpow_natCast, Nat.cast_ofNat]
    exact subsolverAlpha_rpow_q _ b (q := 2) (ε := 4 / 5) (M := 1)
      (by norm_num) (by norm_num) (by norm_num) 1
  have hS_lt_1 : S < subsolverIterAlpha A b 2 (4 / 5) 1 1 1 := by
    have hα_nn : 0 ≤ subsolverIterAlpha A b 2 (4 / 5) 1 1 1 := by
      rw [subsolverIterAlpha_def, hq, hx1]
      exact zero_le_one.trans (one_le_subsolverAlpha _ _ (q := 2) (ε := 4 / 5) (M := 1)
        (by norm_num) (by norm_num) (by norm_num) 1)
    refine lt_of_pow_lt_pow_left₀ 10 hα_nn ?_
    rw [show S ^ 10 = (S ^ 5) ^ 2 by ring, hS5, show subsolverIterAlpha A b 2 (4 / 5) 1 1 1 ^ 10 =
        (subsolverIterAlpha A b 2 (4 / 5) 1 1 1 ^ 2) ^ 5 by ring, hα1_1_sq]
    exact (by norm_num : (5 : ℝ) ^ 2 < 2 ^ 5).trans
      (pow_lt_pow_left₀ hγ1_1 (by norm_num) (by norm_num))
  have hnorm2 : 1 / (4 / 5 : ℝ) < lpNormVec 2 (subsolverIterR A b 2 (4 / 5) 1 2) := by
    have hr2_0 : subsolverIterR A b 2 (4 / 5) 1 2 0 = (Real.sqrt 2)⁻¹ * (7 / 5) := by
      rw [subsolverIterR_succ, subsolverNextR_apply, ← subsolverIterAlpha_def, hr1_0, hα1_0,
        mul_one]
    have hr2_1 : subsolverIterR A b 2 (4 / 5) 1 2 1 =
        (Real.sqrt 2)⁻¹ * subsolverIterAlpha A b 2 (4 / 5) 1 1 1 := by
      rw [subsolverIterR_succ, subsolverNextR_apply, ← subsolverIterAlpha_def, hr1_1]
    refine lt_of_pow_lt_pow_left₀ 2 (lpNormVec_nonneg _ _) ?_
    rw [lpNormVec_two_sq_eq, Fin.sum_univ_two, hr2_0, hr2_1, mul_pow, mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num)]
    linarith [hα1_1_sq ▸ hγ1_1]
  refine ⟨fun {maxSteps} hmax ↦ ?_, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, maxSteps = k + 2 := ⟨maxSteps - 2, by omega⟩
    have hα_eq : ∀ t, subsolverAlpha (subsolverIterR A b 2 (4 / 5) 1 t)
        (energyMinimizer A b (subsolverIterR A b 2 (4 / 5) 1 t)) 2 (4 / 5) 1 =
        subsolverIterAlpha A b 2 (4 / 5) 1 t := fun t ↦ by
      rw [subsolverIterAlpha_def, subsolverIterX_def, hq]
    have hr'_eq : ∀ t, subsolverNextR (subsolverIterR A b 2 (4 / 5) 1 t)
        (energyMinimizer A b (subsolverIterR A b 2 (4 / 5) 1 t)) 2 (4 / 5) 1 =
        subsolverIterR A b 2 (4 / 5) 1 (t + 1) := fun t ↦ by
      rw [subsolverIterR_succ, subsolverIterX_def, hq]
    have h0_exit : ¬ 1 / (4 / 5 : ℝ) < lpNormVec 2 (subsolverIterR A b 2 (4 / 5) 1 0) := by
      rw [hnorm0]; norm_num
    have h0_c1 : ¬ ∀ i : Fin 2, subsolverIterAlpha A b 2 (4 / 5) 1 0 i = 1 :=
      fun h ↦ by linarith [h 0, hα0_0]
    have h1_c1 : ¬ ∀ i : Fin 2, subsolverIterAlpha A b 2 (4 / 5) 1 1 i = 1 := fun h ↦ by
      have hS1 := one_lt_subsolverThresh (n := 2) (by norm_num) (q := 2) (by norm_num)
        (ε := 4 / 5) (by norm_num) (by norm_num)
      linarith [h 1, hS_lt_1, hS1]
    have h0_lo : ¬ ∀ i : Fin 2,
        subsolverIterAlpha A b 2 (4 / 5) 1 0 i ≤ subsolverThresh 2 2 (4 / 5) :=
      fun h ↦ absurd (h 0) (not_le.mpr hS_lt_0)
    have h1_lo : ¬ ∀ i : Fin 2,
        subsolverIterAlpha A b 2 (4 / 5) 1 1 i ≤ subsolverThresh 2 2 (4 / 5) :=
      fun h ↦ absurd (h 1) (not_le.mpr hS_lt_1)
    have hloop : runSubsolverLoop A b 2 (4 / 5) 1 (k + 2)
        (subsolverIterR A b 2 (4 / 5) 1 0) 0 0 0 =
        (.dual ((lpNormVec 2 (subsolverIterR A b 2 (4 / 5) 1 2))⁻¹ •
          subsolverIterR A b 2 (4 / 5) 1 2), 2) := by
      rw [runSubsolverLoop_succ]; simp only [hq, h0_exit, ↓reduceIte]
      rw [hα_eq 0]; simp only [h0_c1, ↓reduceIte]
      rw [hr'_eq 0]; simp only [h0_lo, ↓reduceIte, lt_self_iff_false, false_and]
      rw [runSubsolverLoop_succ]; simp only [hq, not_lt.mpr hnorm1_le, ↓reduceIte]
      rw [hα_eq 1]; simp only [h1_c1, ↓reduceIte]
      rw [hr'_eq 1]; simp only [h1_lo, ↓reduceIte, lt_self_iff_false, false_and]
      cases k with
      | zero => rw [runSubsolverLoop_zero]; simp only [hq, hnorm2, ↓reduceIte]
      | succ k' => rw [runSubsolverLoop_succ]; simp only [hq, hnorm2, ↓reduceIte]
    rw [runSubsolver_def, subsolverSolveCount_def,
      show subsolverInit 2 (2 / (2 - 1)) = subsolverIterR A b 2 (4 / 5) 1 0 from rfl, hloop]
    exact ⟨⟨_, rfl⟩, rfl⟩
  · have hset : subsolverHiSet A b 2 (4 / 5) 1 2 = {0, 1} := by
      ext t; simp only [mem_subsolverHiSet, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨ht, _⟩ ↦ by omega, fun h ↦ by
        rcases h with rfl | rfl
        · refine ⟨by norm_num, 0, ?_⟩; simpa only [hq] using hS_lt_0
        · refine ⟨by norm_num, 1, ?_⟩; simpa only [hq] using hS_lt_1⟩
    rw [hset]; decide
  · have hS2_gt : 25 / 16 < S ^ 2 := lt_of_pow_lt_pow_left₀ 5 (sq_nonneg S)
      (by rw [show (S ^ 2) ^ 5 = (S ^ 5) ^ 2 by ring, hS5]; norm_num)
    rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- Sharp repaired high-scale iteration bound (Lemma D.4, `omitted-proofs.tex:214`):
when `1 < S`, `|T'_hi| ≤ n / ((S^q - 1) * ε^q)` and `|T_hi| ≤ 1 + n / ((S^q - 1) * ε^q)`. -/
theorem subsolver_bound_t_hi {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    (hn : 0 < n) {p ε M : ℝ} (hp : 1 < p) (hε : 0 < ε) (hM : 0 < M)
    (hS : 1 < subsolverThresh n (p / (p - 1)) ε) {T : ℕ}
    (h_enter : 0 < T → lpNormVec (p / (p - 1)) (subsolverIterR A b p ε M (T - 1)) ≤ 1 / ε) :
    let q := p / (p - 1); let S := subsolverThresh n q ε
    (subsolverHiSet A b p ε M (T - 1)).card ≤ (n : ℝ) / ((S ^ q - 1) * ε ^ q) ∧
      (subsolverHiSet A b p ε M T).card ≤ 1 + (n : ℝ) / ((S ^ q - 1) * ε ^ q) := by
  intro q S; have hq : 0 < q := div_pos (by linarith) (sub_pos.mpr hp)
  have hSq_sub : 0 < S ^ q - 1 := sub_pos.mpr (Real.one_lt_rpow hS hq)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hprefix : (subsolverHiSet A b p ε M (T - 1)).card ≤ (n : ℝ) / ((S ^ q - 1) * ε ^ q) := by
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp only [Nat.zero_sub, subsolverHiSet_def, Finset.range_zero, Finset.filter_empty,
        Finset.card_empty, Nat.cast_zero]
      exact div_nonneg hn_pos.le (mul_nonneg hSq_sub.le (Real.rpow_nonneg hε.le q))
    · have hstep : ∀ t ∈ Finset.range (T - 1),
          (if t ∈ subsolverHiSet A b p ε M (T - 1) then (S ^ q - 1) / (n : ℝ) else 0) ≤
            lpNormVec q (subsolverIterR A b p ε M (t + 1)) ^ q -
              lpNormVec q (subsolverIterR A b p ε M t) ^ q := fun t _ ↦ by
        have hr_pos := subsolverIterR_pos (A := A) (b := b) hn hp hε.le hM t
        have hr'_pos := subsolverIterR_pos (A := A) (b := b) hn hp hε.le hM (t + 1)
        rw [← sum_rpow_eq_lpNormVec_rpow hq fun i ↦ (hr'_pos i).le,
          ← sum_rpow_eq_lpNormVec_rpow hq fun i ↦ (hr_pos i).le, ← Finset.sum_sub_distrib]
        have hterm_nn : ∀ i : Fin n, 0 ≤ subsolverIterR A b p ε M (t + 1) i ^ q -
            subsolverIterR A b p ε M t i ^ q := fun i ↦ sub_nonneg.mpr (Real.rpow_le_rpow
          (hr_pos i).le (subsolverIterR_mono hn hp hε.le hM (Nat.le_succ t) i) hq.le)
        split_ifs with hmem
        · obtain ⟨_, i₀, hi₀⟩ := mem_subsolverHiSet.mp hmem
          have hr0_pow : (n : ℝ)⁻¹ ≤ subsolverIterR A b p ε M t i₀ ^ q := by
            have h0 := Real.rpow_le_rpow (subsolverInit_pos hn q i₀).le
              (subsolverIterR_mono (A := A) (b := b) hn hp hε.le hM (Nat.zero_le t) i₀) hq.le
            rwa [← subsolverIterR_zero A b p ε M, subsolverIterR_zero, subsolverInit_apply,
              ← Real.rpow_mul hn_pos.le, show -(1 / q) * q = -1 by field_simp [hq.ne'],
              Real.rpow_neg_one] at h0
          have hterm_i0 : (S ^ q - 1) / (n : ℝ) ≤
              subsolverIterR A b p ε M (t + 1) i₀ ^ q - subsolverIterR A b p ε M t i₀ ^ q := by
            have hmul : subsolverIterR A b p ε M (t + 1) i₀ ^ q =
                subsolverIterR A b p ε M t i₀ ^ q * subsolverIterAlpha A b p ε M t i₀ ^ q := by
              rw [subsolverIterR_succ, subsolverNextR_apply]
              exact Real.mul_rpow (hr_pos i₀).le
                (zero_le_one.trans (one_le_subsolverAlpha _ _ hq hε.le hM i₀))
            rw [hmul, show subsolverIterR A b p ε M t i₀ ^ q *
                subsolverIterAlpha A b p ε M t i₀ ^ q - subsolverIterR A b p ε M t i₀ ^ q =
                subsolverIterR A b p ε M t i₀ ^ q *
                  (subsolverIterAlpha A b p ε M t i₀ ^ q - 1) by ring,
              div_eq_mul_inv, mul_comm (S ^ q - 1)]
            exact mul_le_mul hr0_pow (sub_le_sub_right
              (Real.rpow_lt_rpow (zero_lt_one.trans hS).le hi₀ hq).le 1) hSq_sub.le
              (Real.rpow_pos_of_pos (hr_pos i₀) q).le
          exact hterm_i0.trans (Finset.single_le_sum (fun i _ ↦ hterm_nn i) (Finset.mem_univ i₀))
        · exact Finset.sum_nonneg fun i _ ↦ hterm_nn i
      have hsum := Finset.sum_le_sum hstep
      have hinter : subsolverHiSet A b p ε M (T - 1) ∩ Finset.range (T - 1) =
          subsolverHiSet A b p ε M (T - 1) :=
        Finset.inter_eq_left.mpr fun t ht ↦ Finset.mem_range.mpr (mem_subsolverHiSet.mp ht).1
      rw [Finset.sum_ite_mem, Finset.inter_comm, hinter, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_range_sub (fun t ↦ lpNormVec q (subsolverIterR A b p ε M t) ^ q) (T - 1),
        subsolverIterR_zero, lpNormVec_subsolverInit hn hq, Real.one_rpow] at hsum
      have hbound : (subsolverHiSet A b p ε M (T - 1)).card * ((S ^ q - 1) / (n : ℝ)) ≤
          (1 / ε) ^ q :=
        (by linarith : _ ≤ lpNormVec q (subsolverIterR A b p ε M (T - 1)) ^ q).trans
          (Real.rpow_le_rpow (lpNormVec_nonneg _ _) (h_enter hT) hq.le)
      rw [Real.div_rpow zero_le_one hε.le, Real.one_rpow] at hbound
      have h2 : ((subsolverHiSet A b p ε M (T - 1)).card : ℝ) * ((S ^ q - 1) * ε ^ q) ≤ n := by
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbound hn_pos.le)
          (Real.rpow_pos_of_pos hε q).le
        calc _ = ((subsolverHiSet A b p ε M (T - 1)).card : ℝ) *
              ((S ^ q - 1) / n) * n * ε ^ q := by field_simp [hn_pos.ne']
          _ ≤ (1 / ε ^ q) * n * ε ^ q := h1
          _ = n := by field_simp [(Real.rpow_pos_of_pos hε q).ne']
      exact (le_div_iff₀ (mul_pos hSq_sub (Real.rpow_pos_of_pos hε q))).mpr h2
  refine ⟨hprefix, ?_⟩
  rcases Nat.eq_zero_or_pos T with rfl | _
  · simp only [subsolverHiSet_def, Finset.range_zero, Finset.filter_empty, Finset.card_empty,
      Nat.cast_zero]
    exact add_nonneg zero_le_one
      (div_nonneg hn_pos.le (mul_nonneg hSq_sub.le (Real.rpow_nonneg hε.le q)))
  · have hsub : subsolverHiSet A b p ε M T ⊆ insert (T - 1) (subsolverHiSet A b p ε M (T - 1)) :=
      fun t ht ↦ by
        obtain ⟨ht_lt, h_ex⟩ := mem_subsolverHiSet.mp ht
        rw [Finset.mem_insert, mem_subsolverHiSet]
        by_cases heq : t = T - 1 <;> [exact Or.inl heq; exact Or.inr ⟨by omega, h_ex⟩]
    have hcard : ((subsolverHiSet A b p ε M T).card : ℝ) ≤
        ((subsolverHiSet A b p ε M (T - 1)).card : ℝ) + 1 := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    linarith

end BoundTHi

end Papers.arxiv_2510_01729
