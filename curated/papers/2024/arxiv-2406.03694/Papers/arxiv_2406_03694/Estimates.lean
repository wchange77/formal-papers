module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengyu Zhao, Xi Chen, Xin Yuan, Shirin
   Jalali, "Untrained Neural Nets for Snapshot Compressive Imaging: Theory and Algorithms",
   arXiv:2406.03694 (v1), https://arxiv.org/abs/2406.03694. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2406_03694.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quantization, Operator Norm, and Iterated Logarithm Estimates for DIP-SCI

Deterministic quantization, Cauchy–Schwarz operator norm bounds, and binary iterated logarithm
estimates supporting the DIP-SCI recovery proofs in `arXiv:2406.03694v1`.

## Main declarations

* `quantGrid`, `quantizeCube`, `quantizeCube_mem_unitCube`, `exists_quantizeCube_close`:
  $q$-bit uniform parameter quantization on $[0, 1]^k$ with $\ell_2$ error at most $2^{-q}\sqrt{k}$.
* `norm_sum_frames_sq_le`, `norm_sciMatrix_mulVec_sq_le`, `norm_sciMatrix_mulVec_le_mul`:
  Cauchy–Schwarz frame-sum and binary SCI sensing operator bounds.
* `logb_two_logb_two_pos`, `ceil_logb_two_logb_two_div_le`,
  `ceil_logb_two_logb_two_mul_log_two_div_two_le`: explicit bounds on $\log_2 \log_2 n$ and
  $\lceil \log_2 \log_2 n \rceil$ for $n \ge 3$.

## Source correspondence

Corresponds to `main.tex` (Section 6.2, proof of Theorem 3.1, and Section 6.4, proof of
Theorem 3.4).
-/

public section

noncomputable section

open Real Set
open scoped BigOperators

namespace Papers.arxiv_2406_03694

/-- Midpoint of the `m`-th bin in the `2^q`-uniform partition of `[0, 1]`. -/
def quantGrid (q : ℕ) (m : Fin (2 ^ q)) : ℝ :=
  ((m : ℝ) + 1 / 2) / (2 : ℝ) ^ q

lemma quantGrid_def (q : ℕ) (m : Fin (2 ^ q)) :
    quantGrid q m = ((m : ℝ) + 1 / 2) / (2 : ℝ) ^ q := by
  rfl

lemma quantGrid_mem_Icc (q : ℕ) (m : Fin (2 ^ q)) : quantGrid q m ∈ Set.Icc (0 : ℝ) 1 := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  have hm_lt : (m : ℝ) + 1 ≤ (2 : ℝ) ^ q := by exact_mod_cast m.isLt
  constructor
  · dsimp [quantGrid]
    positivity
  · rw [quantGrid, div_le_one hpow_pos]
    linarith

/-- `q`-bit quantized parameter vector in `EuclideanSpace ℝ (Fin k)` indexed by
`Fin k → Fin (2 ^ q)`. -/
def quantizeCube {k : ℕ} (q : ℕ) (idx : Fin k → Fin (2 ^ q)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun r ↦ quantGrid q (idx r)

lemma quantizeCube_def {k : ℕ} (q : ℕ) (idx : Fin k → Fin (2 ^ q)) :
    quantizeCube q idx = WithLp.toLp 2 fun r ↦ quantGrid q (idx r) := by
  rfl

@[simp]
lemma quantizeCube_apply {k : ℕ} (q : ℕ) (idx : Fin k → Fin (2 ^ q)) (r : Fin k) :
    quantizeCube q idx r = quantGrid q (idx r) := by
  rfl

lemma quantizeCube_mem_unitCube {k : ℕ} (q : ℕ) (idx : Fin k → Fin (2 ^ q)) :
    quantizeCube q idx ∈ EuclideanSpace.unitCube k :=
  EuclideanSpace.mem_unitCube_iff.mpr fun r ↦ quantGrid_mem_Icc q (idx r)

private lemma exists_quantGrid_close (q : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ m : Fin (2 ^ q), |x - quantGrid q m| ≤ (2 : ℝ) ^ (-(q : ℝ)) := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  have hpow_ge : 1 ≤ (2 ^ q : ℕ) := Nat.one_le_pow q 2 (by norm_num)
  let t : ℝ := x * (2 : ℝ) ^ q
  have ht0 : 0 ≤ t := mul_nonneg hx.1 hpow_pos.le
  have ht1 : t ≤ (2 : ℝ) ^ q := by
    dsimp [t]
    nlinarith [hx.2]
  by_cases hx1 : x = 1
  · refine ⟨⟨2 ^ q - 1, Nat.sub_lt hpow_ge zero_lt_one⟩, ?_⟩
    rw [hx1, quantGrid, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    have hm : ((2 ^ q - 1 : ℕ) : ℝ) = (2 : ℝ) ^ q - 1 := by
      rw [Nat.cast_sub hpow_ge, Nat.cast_pow]
      simp
    rw [hm, ← one_div]
    have hdiff : 1 - ((2 : ℝ) ^ q - 1 + 1 / 2) / (2 : ℝ) ^ q = (1 / 2 : ℝ) / (2 : ℝ) ^ q := by
      field_simp [hpow_pos.ne']
      ring
    rw [hdiff, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (by norm_num) hpow_pos.le
  · have hlt : x < 1 := lt_of_le_of_ne hx.2 hx1
    have ht_lt : t < ((2 ^ q : ℕ) : ℝ) := by
      dsimp [t]
      simpa using mul_lt_mul_of_pos_right hlt hpow_pos
    let n0 : ℕ := Nat.floor t
    have hn0_lt : n0 < 2 ^ q := by
      have : (n0 : ℝ) ≤ t := Nat.floor_le ht0
      exact_mod_cast this.trans_lt ht_lt
    refine ⟨⟨n0, hn0_lt⟩, ?_⟩
    rw [quantGrid, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    have hfl_le : (n0 : ℝ) ≤ t := Nat.floor_le ht0
    have hlt_fl : t < (n0 : ℝ) + 1 := Nat.lt_floor_add_one t
    have hdiff : |t - ((n0 : ℝ) + 1 / 2)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hrew : x - ((n0 : ℝ) + 1 / 2) / (2 : ℝ) ^ q =
        (t - ((n0 : ℝ) + 1 / 2)) / (2 : ℝ) ^ q := by
      dsimp [t]
      field_simp [hpow_pos.ne']
    rw [hrew, abs_div, abs_of_pos hpow_pos, ← one_div]
    exact div_le_div_of_nonneg_right hdiff hpow_pos.le

/-- Any parameter vector `θ ∈ [0, 1]^k` is within `2^(-q) √k` in `ℓ₂`-norm of a `q`-bit quantized
grid point `quantizeCube q idx`. -/
theorem exists_quantizeCube_close {k : ℕ} (q : ℕ) {θ : EuclideanSpace ℝ (Fin k)}
    (hθ : θ ∈ EuclideanSpace.unitCube k) :
    ∃ idx : Fin k → Fin (2 ^ q),
      ‖θ - quantizeCube q idx‖ ≤ (2 : ℝ) ^ (-(q : ℝ)) * Real.sqrt k := by
  choose idx hidx using fun r : Fin k ↦
    exists_quantGrid_close q (EuclideanSpace.mem_unitCube_iff.mp hθ r)
  refine ⟨idx, ?_⟩
  rw [PiLp.norm_eq_of_L2]
  have hsum : ∑ r : Fin k, ‖(θ - quantizeCube q idx) r‖ ^ 2 ≤
      ((2 : ℝ) ^ (-(q : ℝ))) ^ 2 * k := by
    calc ∑ r : Fin k, ‖(θ - quantizeCube q idx) r‖ ^ 2
        = ∑ r : Fin k, |θ r - quantGrid q (idx r)| ^ 2 := by
          refine Finset.sum_congr rfl fun r _ ↦ by simp [Real.norm_eq_abs]
      _ ≤ ∑ _r : Fin k, ((2 : ℝ) ^ (-(q : ℝ))) ^ 2 := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          exact pow_le_pow_left₀ (abs_nonneg _) (hidx r) 2
      _ = ((2 : ℝ) ^ (-(q : ℝ))) ^ 2 * k := by simp [mul_comm]
  calc √(∑ r : Fin k, ‖(θ - quantizeCube q idx) r‖ ^ 2)
      ≤ √(((2 : ℝ) ^ (-(q : ℝ))) ^ 2 * k) := Real.sqrt_le_sqrt hsum
    _ = √(((2 : ℝ) ^ (-(q : ℝ))) ^ 2) * √k := Real.sqrt_mul (sq_nonneg _) k
    _ = (2 : ℝ) ^ (-(q : ℝ)) * √k := by
        rw [Real.sqrt_sq (Real.rpow_nonneg (by norm_num) _)]

/-- Cauchy–Schwarz bound on the summed frames: `‖∑ i, u_i‖² ≤ B ‖u‖²`. -/
theorem norm_sum_frames_sq_le {B n : ℕ} (u : EuclideanSpace ℝ (Fin B × Fin n)) :
    ‖WithLp.toLp 2 (fun j : Fin n ↦ ∑ i : Fin B, u (i, j))‖ ^ 2 ≤ (B : ℝ) * ‖u‖ ^ 2 := by
  have h1 : ‖WithLp.toLp 2 (fun j : Fin n ↦ ∑ i : Fin B, u (i, j))‖ ^ 2 =
      ∑ j : Fin n, (∑ i : Fin B, u (i, j)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]
  have h2 : (B : ℝ) * ‖u‖ ^ 2 = (B : ℝ) * ∑ j : Fin n, ∑ i : Fin B, (u (i, j)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    congr 1
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin B))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ u (i, j))
  simpa using hcs

/-- Pointwise operator bound `‖H u‖² ≤ B ‖u‖²` for any binary mask `D_{i,j} ∈ {0, 1}`. -/
theorem norm_sciMatrix_mulVec_sq_le {B n : ℕ} {D : Fin B → Fin n → ℝ}
    (hD : ∀ i j, D i j = 0 ∨ D i j = 1) (u : EuclideanSpace ℝ (Fin B × Fin n)) :
    ‖sciForward D u‖ ^ 2 ≤ (B : ℝ) * ‖u‖ ^ 2 := by
  have h1 : ‖sciForward D u‖ ^ 2 = ∑ j : Fin n, (∑ i : Fin B, D i j * u (i, j)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]
  have h2 : (B : ℝ) * ‖u‖ ^ 2 = (B : ℝ) * ∑ j : Fin n, ∑ i : Fin B, (u (i, j)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    congr 1
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin B))
    (fun i ↦ D i j) (fun i ↦ u (i, j))
  have hDsum : ∑ i : Fin B, (D i j) ^ 2 ≤ (B : ℝ) := by
    calc ∑ i : Fin B, (D i j) ^ 2
        ≤ ∑ _i : Fin B, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rcases hD i j with h0 | h1'
          · simp [h0]
          · simp [h1']
      _ = (B : ℝ) := by simp
  calc (∑ i : Fin B, D i j * u (i, j)) ^ 2
      ≤ (∑ i : Fin B, (D i j) ^ 2) * ∑ i : Fin B, (u (i, j)) ^ 2 := hcs
    _ ≤ (B : ℝ) * ∑ i : Fin B, (u (i, j)) ^ 2 :=
        mul_le_mul_of_nonneg_right hDsum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Operator bound `‖H u‖ ≤ B ‖u‖` for `1 ≤ B` and binary masks `D_{i,j} ∈ {0, 1}`. -/
theorem norm_sciMatrix_mulVec_le_mul {B n : ℕ} (hB : 1 ≤ B) {D : Fin B → Fin n → ℝ}
    (hD : ∀ i j, D i j = 0 ∨ D i j = 1) (u : EuclideanSpace ℝ (Fin B × Fin n)) :
    ‖sciForward D u‖ ≤ (B : ℝ) * ‖u‖ := by
  have hsq : ‖sciForward D u‖ ^ 2 ≤ ((B : ℝ) * ‖u‖) ^ 2 := by
    have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
    have hBsq : (B : ℝ) ≤ (B : ℝ) ^ 2 := le_self_pow₀ hB1 (by norm_num)
    calc ‖sciForward D u‖ ^ 2
        ≤ (B : ℝ) * ‖u‖ ^ 2 := norm_sciMatrix_mulVec_sq_le hD u
      _ ≤ (B : ℝ) ^ 2 * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hBsq (sq_nonneg _)
      _ = ((B : ℝ) * ‖u‖) ^ 2 := by ring
  have hBnn : 0 ≤ (B : ℝ) * ‖u‖ := mul_nonneg (Nat.cast_nonneg B) (norm_nonneg u)
  nlinarith [norm_nonneg (sciForward D u), hBnn]

private lemma logb_two_three_fifths_lt : (3 : ℝ) / 5 < Real.logb 2 (Real.logb 2 3) := by
  have h1 : (2 : ℝ) ^ ((3 : ℝ) / 5) < 38 / 25 := by
    have hpow : ((2 : ℝ) ^ ((3 : ℝ) / 5)) ^ (5 : ℕ) < ((38 : ℝ) / 25) ^ (5 : ℕ) := by
      have h5 : ((2 : ℝ) ^ ((3 : ℝ) / 5)) ^ (5 : ℕ) = (2 : ℝ) ^ (3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h5]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) hpow
  have h2 : (2 : ℝ) ^ ((38 : ℝ) / 25) < 3 := by
    have hpow : ((2 : ℝ) ^ ((38 : ℝ) / 25)) ^ (25 : ℕ) < (3 : ℝ) ^ (25 : ℕ) := by
      have h25 : ((2 : ℝ) ^ ((38 : ℝ) / 25)) ^ (25 : ℕ) = (2 : ℝ) ^ (38 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h25]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 25 (by norm_num) hpow
  have hlt : (2 : ℝ) ^ ((2 : ℝ) ^ ((3 : ℝ) / 5)) < 3 :=
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h1).trans h2
  have hlog1 : (2 : ℝ) ^ ((3 : ℝ) / 5) < Real.logb 2 3 :=
    (Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)).mpr hlt
  exact (Real.lt_logb_iff_rpow_lt (by norm_num)
    (Real.logb_pos (by norm_num) (by norm_num))).mpr hlog1

private lemma logb_two_six_fifths_lt_five : (6 : ℝ) / 5 < Real.logb 2 (Real.logb 2 5) := by
  have h1 : (2 : ℝ) ^ ((6 : ℝ) / 5) < 23 / 10 := by
    have hpow : ((2 : ℝ) ^ ((6 : ℝ) / 5)) ^ (5 : ℕ) < ((23 : ℝ) / 10) ^ (5 : ℕ) := by
      have h5 : ((2 : ℝ) ^ ((6 : ℝ) / 5)) ^ (5 : ℕ) = (2 : ℝ) ^ (6 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h5]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) hpow
  have h2 : (2 : ℝ) ^ ((23 : ℝ) / 10) < 5 := by
    have hpow : ((2 : ℝ) ^ ((23 : ℝ) / 10)) ^ (10 : ℕ) < (5 : ℝ) ^ (10 : ℕ) := by
      have h10 : ((2 : ℝ) ^ ((23 : ℝ) / 10)) ^ (10 : ℕ) = (2 : ℝ) ^ (23 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h10]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 10 (by norm_num) hpow
  have hlt : (2 : ℝ) ^ ((2 : ℝ) ^ ((6 : ℝ) / 5)) < 5 :=
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h1).trans h2
  have hlog1 : (2 : ℝ) ^ ((6 : ℝ) / 5) < Real.logb 2 5 :=
    (Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)).mpr hlt
  exact (Real.lt_logb_iff_rpow_lt (by norm_num)
    (Real.logb_pos (by norm_num) (by norm_num))).mpr hlog1

/-- For `n ≥ 3`, `1 < log₂ n` and `0 < log₂ (log₂ n)`. -/
theorem logb_two_logb_two_pos {n : ℕ} (hn : 3 ≤ n) :
    1 < Real.logb 2 n ∧ 0 < Real.logb 2 (Real.logb 2 n) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_ge : Real.logb 2 3 ≤ Real.logb 2 n :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn3
  have h1 : 1 < Real.logb 2 3 := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
    norm_num
  have hlog2_ge : Real.logb 2 (Real.logb 2 3) ≤ Real.logb 2 (Real.logb 2 n) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hlog_ge
  exact ⟨lt_of_lt_of_le h1 hlog_ge, lt_of_lt_of_le (by linarith [logb_two_three_fifths_lt])
    hlog2_ge⟩

/-- For every integer `n ≥ 3`, `⌈log₂ (log₂ n)⌉₊ / log₂ (log₂ n) ≤ 5 / 3`. -/
theorem ceil_logb_two_logb_two_div_le {n : ℕ} (hn : 3 ≤ n) :
    (Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ) / Real.logb 2 (Real.logb 2 n) ≤ 5 / 3 := by
  have hxpos : 0 < Real.logb 2 (Real.logb 2 n) := (logb_two_logb_two_pos hn).2
  rw [div_le_iff₀ hxpos]
  by_cases hn4 : n ≤ 4
  · interval_cases n
    · have hlog1 : Real.logb 2 3 < 2 := by
        rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
        norm_num
      have hx_le1 : Real.logb 2 (Real.logb 2 3) ≤ 1 := by
        rw [Real.logb_le_iff_le_rpow (by norm_num) (Real.logb_pos (by norm_num) (by norm_num))]
        simpa using hlog1.le
      have hceil : Nat.ceil (Real.logb 2 (Real.logb 2 3)) = 1 :=
        le_antisymm (Nat.ceil_le.mpr (by simpa using hx_le1))
          (Nat.one_le_ceil_iff.mpr hxpos)
      simp only [Nat.cast_ofNat, hceil, Nat.cast_one]
      linarith [logb_two_three_fifths_lt]
    · have hx1 : Real.logb 2 (Real.logb 2 (4 : ℕ)) = 1 := by
        have h4 : Real.logb 2 ((4 : ℕ) : ℝ) = 2 := by
          rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
          simp
        rw [h4, Real.logb_self_eq_one (by norm_num)]
      rw [hx1]
      norm_num
  · have hn5 : 5 ≤ n := by omega
    by_cases hn16 : n ≤ 16
    · have hx_le2 : Real.logb 2 (Real.logb 2 n) ≤ 2 := by
        have h16 : Real.logb 2 n ≤ 4 := by
          rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
          exact_mod_cast (by norm_num; exact hn16 : (n : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ))
        rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith [(logb_two_logb_two_pos hn).1])]
        simpa [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] using h16
      have hceil_le : Nat.ceil (Real.logb 2 (Real.logb 2 n)) ≤ 2 :=
        Nat.ceil_le.mpr (by simpa using hx_le2)
      have hn5r : (5 : ℝ) ≤ n := by exact_mod_cast hn5
      have hx_gt : 6 / 5 < Real.logb 2 (Real.logb 2 n) := by
        have hlog5 : Real.logb 2 5 ≤ Real.logb 2 n :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn5r
        have hlog2_5 : Real.logb 2 (Real.logb 2 5) ≤ Real.logb 2 (Real.logb 2 n) :=
          Real.logb_le_logb_of_le (by norm_num) (Real.logb_pos (by norm_num) (by norm_num)) hlog5
        exact lt_of_lt_of_le logb_two_six_fifths_lt_five hlog2_5
      have hceil_r : (Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ) ≤ 2 := by
        exact_mod_cast hceil_le
      nlinarith
    · have hn17 : 17 ≤ n := by omega
      have hx_gt2 : 2 < Real.logb 2 (Real.logb 2 n) := by
        have h17 : 4 < Real.logb 2 n := by
          rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
          exact_mod_cast (by norm_num; exact hn17 : (2 : ℝ) ^ (4 : ℝ) < (n : ℝ))
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith)]
        simpa [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] using h17
      have hceil_lt : (Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ) <
          Real.logb 2 (Real.logb 2 n) + 1 := Nat.ceil_lt_add_one hxpos.le
      nlinarith

/-- For every integer `n ≥ 3`, `⌈log₂ (log₂ n)⌉₊ * (ln 2 / 2) ≤ log₂ (log₂ n)`. -/
theorem ceil_logb_two_logb_two_mul_log_two_div_two_le {n : ℕ} (hn : 3 ≤ n) :
    (Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ) * (Real.log 2 / 2) ≤
      Real.logb 2 (Real.logb 2 n) := by
  have hxpos : 0 < Real.logb 2 (Real.logb 2 n) := (logb_two_logb_two_pos hn).2
  have hdiv := ceil_logb_two_logb_two_div_le hn
  have hceil_le : (Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ) ≤
      (5 / 3) * Real.logb 2 (Real.logb 2 n) :=
    (div_le_iff₀ hxpos).mp hdiv
  have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  nlinarith

end Papers.arxiv_2406_03694
