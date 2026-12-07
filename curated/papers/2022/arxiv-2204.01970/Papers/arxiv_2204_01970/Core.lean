module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Fu, Yumei Huo, Hairong Zhao, "Streaming
   Algorithms for Multitasking Scheduling with Shared Processing", arXiv:2204.01970,
   https://arxiv.org/abs/2204.01970. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01970.Model
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Core Components: Parameters, Approximation Ratio, and Large-Job Search

Implements the shared algorithmic building blocks of `arXiv:2204.01970` reused across Algorithm 1
(Section 2.1), Algorithm 2 and its estimate variant (Sections 2.2–2.3), and Algorithm 3
(Section 2.4):

* Parameters $\gamma_0$, $N_0$, $q_0$, `ceilLog2`, `groupIndex`, and $k_L$ (`main.tex:206-216`).
* Step 2 (`main.tex:217-223`, `310-326`): geometric-grid binary search for $t$ using precomputed
  machine capacity tables, plus DFS enumeration over all $m^{|JS|}$ assignments of large jobs $JS$.
* Approximation-ratio bound `approxFormula_le_one_add_eps` (`main.tex:256-280`).
* Running-time benchmark `t1Bound` matching Equation (3) (`main.tex:286`).

## Main definitions

* `gammaZero`, `nZero`, `ceilLog2`, `qZero`, `groupIndex`, `findLargestIdx`, `approxFormula`.
* `gridMax`, `gridTime`, `binarySearchGridT`, `searchLargeAssignmentsDFST`.
* `t1Bound`: explicit running-time expression matching `t_1(m, m_1, ñ, ε, e_0)` in `main.tex:286`.

## Main results

* `searchLargeAssignmentsDFST_spec`: Step 2 finds a feasible large-job assignment with
  $t \le (1 + \epsilon/2) C_{\max}^*$ in time $O(t_1)$.
* `approxFormula_le_one_add_eps`: `approxFormula` is at most $(1 + \epsilon) C_{\max}^*$.
-/

public section

namespace Papers.arxiv_2204_01970

open Finset
open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.Scheduling (load)

/-! ### Parameters `γ₀`, `N₀`, `ceilLog2`, `q₀`, and group indices -/

/-- Integer exponent `γ₀ = ⌈log₂((m + m₁ - 1) / ((ε / 2) * m₁ * e₀))⌉`, ensuring
`2 ^ γ₀ ≥ (m + m₁ - 1) / ((ε / 2) * m₁ * e₀)` (`main.tex:208`). -/
noncomputable def gammaZero (m m₁ : ℕ) (e₀ ε : ℝ) : ℕ :=
  Nat.ceil (Real.logb 2 (((m + m₁ - 1 : ℕ) : ℝ) / ((ε / 2) * (m₁ : ℝ) * e₀)))

/-- Group size threshold `N₀ = ⌈m * (m + m₁ - 1) / ((ε / 4) * e₀ * m₁)⌉` (`main.tex:209`). -/
noncomputable def nZero (m m₁ : ℕ) (e₀ ε : ℝ) : ℕ :=
  Nat.ceil (((m : ℝ) * ((m + m₁ - 1 : ℕ) : ℝ)) / ((ε / 4) * e₀ * (m₁ : ℝ)))

/-- Integer ceiling of base-2 logarithm `⌈log₂ x⌉`. -/
noncomputable def ceilLog2 (x : ℝ) : ℤ :=
  Int.ceil (Real.logb 2 x)

/-- Base exponent `q₀ = ⌈log₂ p_max⌉ - γ₀ - 1` so `2^(q₀ + γ₀) < p_max ≤ 2^(q₀ + γ₀ + 1)`. -/
noncomputable def qZero (m m₁ : ℕ) (e₀ ε pMax : ℝ) : ℤ :=
  ceilLog2 pMax - (gammaZero m m₁ e₀ ε : ℤ) - 1

/-- Unfolding identity for `qZero`. -/
theorem qZero_eq (m m₁ : ℕ) (e₀ ε pMax : ℝ) :
    qZero m m₁ e₀ ε pMax = ceilLog2 pMax - (gammaZero m m₁ e₀ ε : ℤ) - 1 := by rfl

/-- Group index `k ∈ {-1, 0, ..., γ₀}` of processing time `x` relative to `q₀`:
`-1` if `x ≤ 2 ^ q₀`, else `⌈log₂ x⌉ - q₀ - 1`. -/
noncomputable def groupIndex (q₀ : ℤ) (x : ℝ) : ℤ :=
  if x ≤ (2 : ℝ) ^ q₀ then -1 else ceilLog2 x - q₀ - 1

/-- Find the largest index `k ∈ {0, ..., maxIdx}` with `counts k ≥ N₀`, or `-1` if none exists. -/
def findLargestIdx (N₀ : ℕ) (counts : ℕ → ℕ) : ℕ → ℤ
  | 0 => if N₀ ≤ counts 0 then 0 else -1
  | k + 1 => if N₀ ≤ counts (k + 1) then (k + 1 : ℤ) else findLargestIdx N₀ counts k

/-- Base-case unfolding equation for `findLargestIdx`. -/
theorem findLargestIdx_zero (N₀ : ℕ) (counts : ℕ → ℕ) :
    findLargestIdx N₀ counts 0 = if N₀ ≤ counts 0 then 0 else -1 := by rfl

/-- Step unfolding equation for `findLargestIdx`. -/
theorem findLargestIdx_succ (N₀ : ℕ) (counts : ℕ → ℕ) (k : ℕ) :
    findLargestIdx N₀ counts (k + 1) =
      if N₀ ≤ counts (k + 1) then (k + 1 : ℤ) else findLargestIdx N₀ counts k := by rfl

/-- Explicit approximation value `t + ⌈(m - 1) / m₁⌉ * (1 / e₀) * 2^(q₀ + k_L + 1)`
(`main.tex:252, 399, 554`). -/
noncomputable def approxFormula (m m₁ : ℕ) (e₀ t : ℝ) (q₀ kL : ℤ) : ℝ :=
  t + (Nat.ceil (((m - 1 : ℕ) : ℝ) / (m₁ : ℝ)) : ℝ) * (1 / e₀) * (2 : ℝ) ^ (q₀ + kL + 1)

/-- Unfolding identity for `approxFormula`. -/
theorem approxFormula_eq (m m₁ : ℕ) (e₀ t : ℝ) (q₀ kL : ℤ) :
    approxFormula m m₁ e₀ t q₀ kL =
      t + (Nat.ceil (((m - 1 : ℕ) : ℝ) / (m₁ : ℝ)) : ℝ) * (1 / e₀) * (2 : ℝ) ^ (q₀ + kL + 1) := by
  rfl

/-- For `x > 0`, `2 ^ (ceilLog2 x - 1) < x` and `x ≤ 2 ^ (ceilLog2 x)`. -/
theorem zpow_ceilLog2_bounds {x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ (ceilLog2 x - 1) < x ∧ x ≤ (2 : ℝ) ^ (ceilLog2 x) := by
  have h1 : Real.logb 2 x ≤ (ceilLog2 x : ℝ) := Int.le_ceil _
  have h2 : ((ceilLog2 x - 1 : ℤ) : ℝ) < Real.logb 2 x := by
    have hlt := Int.ceil_lt_add_one (Real.logb 2 x)
    push_cast
    dsimp only [ceilLog2]
    linarith
  have hle : x ≤ (2 : ℝ) ^ (ceilLog2 x) := by
    rw [← Real.rpow_intCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num) hx).1 h1
  have hlt : (2 : ℝ) ^ (ceilLog2 x - 1) < x := by
    rw [← Real.rpow_intCast]
    exact (Real.lt_logb_iff_rpow_lt (by norm_num) hx).1 h2
  exact ⟨hlt, hle⟩

/-- Characterization `ceilLog2 x = k ↔ 2^(k - 1) < x ∧ x ≤ 2^k` for `x > 0`. -/
theorem ceilLog2_eq_iff {x : ℝ} (hx : 0 < x) (k : ℤ) :
    ceilLog2 x = k ↔ (2 : ℝ) ^ (k - 1) < x ∧ x ≤ (2 : ℝ) ^ k := by
  constructor
  · rintro rfl; exact zpow_ceilLog2_bounds hx
  · rintro ⟨h1, h2⟩
    have hlt : ((k - 1 : ℤ) : ℝ) < Real.logb 2 x :=
      (Real.lt_logb_iff_rpow_lt (by norm_num) hx).2 (by rwa [Real.rpow_intCast])
    have hle : Real.logb 2 x ≤ (k : ℝ) :=
      (Real.logb_le_iff_le_rpow (by norm_num) hx).2 (by rwa [Real.rpow_intCast])
    push_cast at hlt
    exact Int.ceil_eq_iff.2 ⟨hlt, hle⟩

/-- `ceilLog2` is monotone on `(0, ∞)`. -/
theorem ceilLog2_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : ceilLog2 x ≤ ceilLog2 y :=
  Int.ceil_mono (Real.logb_le_logb_of_le (by norm_num) hx hxy)

/-- `ceilLog2 (2 ^ k) = k`. -/
@[simp]
theorem ceilLog2_zpow (k : ℤ) : ceilLog2 ((2 : ℝ) ^ k) = k := by
  rw [ceilLog2_eq_iff (by positivity)]
  refine ⟨?_, le_rfl⟩
  exact zpow_lt_zpow_right₀ (by norm_num) (by omega)

/-- Correct version of scaling bound requiring `0 < y`. -/
theorem ceilLog2_le_add_of_le_mul {x y α : ℝ} (hx : 0 < x) (hypos : 0 < y) (hα : 1 ≤ α)
    (hy : y ≤ α * x) :
    ceilLog2 y ≤ ceilLog2 x + (Nat.ceil (Real.logb 2 α) : ℤ) := by
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hx2 : x ≤ (2 : ℝ) ^ (ceilLog2 x) := (zpow_ceilLog2_bounds hx).2
  have hα2 : α ≤ (2 : ℝ) ^ (Nat.ceil (Real.logb 2 α) : ℤ) := by
    rw [← Real.rpow_intCast, Int.cast_natCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num) hαpos).1 (Nat.le_ceil _)
  have hy2 : y ≤ (2 : ℝ) ^ (ceilLog2 x + (Nat.ceil (Real.logb 2 α) : ℤ)) := by
    rw [zpow_add₀ (by norm_num), mul_comm]
    exact hy.trans (mul_le_mul hα2 hx2 (le_of_lt hx) (by positivity))
  have hlog : Real.logb 2 y ≤ ((ceilLog2 x + (Nat.ceil (Real.logb 2 α) : ℤ) : ℤ) : ℝ) :=
    (Real.logb_le_iff_le_rpow (by norm_num) hypos).2 (by rwa [Real.rpow_intCast])
  exact Int.ceil_le.2 hlog

/-- `2 ^ (qZero + γ₀) < pMax ≤ 2 ^ (qZero + γ₀ + 1)` whenever `pMax > 0`. -/
theorem zpow_qZero_bounds (m m₁ : ℕ) (e₀ ε : ℝ) {pMax : ℝ} (hp : 0 < pMax) :
    (2 : ℝ) ^ (qZero m m₁ e₀ ε pMax + (gammaZero m m₁ e₀ ε : ℤ)) < pMax ∧
    pMax ≤ (2 : ℝ) ^ (qZero m m₁ e₀ ε pMax + (gammaZero m m₁ e₀ ε : ℤ) + 1) := by
  have hb := zpow_ceilLog2_bounds hp
  have h1 : qZero m m₁ e₀ ε pMax + (gammaZero m m₁ e₀ ε : ℤ) = ceilLog2 pMax - 1 := by
    simp [qZero]; omega
  have h2 : qZero m m₁ e₀ ε pMax + (gammaZero m m₁ e₀ ε : ℤ) + 1 = ceilLog2 pMax := by
    simp [qZero]; omega
  rw [h2, h1]
  exact hb

/-- `2 ^ γ₀ ≥ (m + m₁ - 1) / ((ε / 2) * m₁ * e₀)` (`main.tex:208`). -/
theorem div_le_two_pow_gammaZero {m m₁ : ℕ} {e₀ ε : ℝ}
    (hm₁ : 0 < m₁) (hle : m₁ ≤ m) (he₀ : 0 < e₀) (hε : 0 < ε) :
    ((m + m₁ - 1 : ℕ) : ℝ) / ((ε / 2) * (m₁ : ℝ) * e₀) ≤ (2 : ℝ) ^ (gammaZero m m₁ e₀ ε) := by
  have hnum_pos : (0 : ℝ) < ((m + m₁ - 1 : ℕ) : ℝ) := by
    have : 0 < m + m₁ - 1 := by omega
    exact_mod_cast this
  have hden_pos : (0 : ℝ) < (ε / 2) * (m₁ : ℝ) * e₀ := by positivity
  have hval_pos : 0 < ((m + m₁ - 1 : ℕ) : ℝ) / ((ε / 2) * (m₁ : ℝ) * e₀) :=
    div_pos hnum_pos hden_pos
  rw [← Real.rpow_natCast]
  exact (Real.logb_le_iff_le_rpow (by norm_num) hval_pos).1 (Nat.le_ceil _)

/-- `N₀ ≥ m * (m + m₁ - 1) / ((ε / 4) * e₀ * m₁)` (`main.tex:209`). -/
theorem div_le_nZero (m m₁ : ℕ) (e₀ ε : ℝ) :
    ((m : ℝ) * ((m + m₁ - 1 : ℕ) : ℝ)) / ((ε / 4) * e₀ * (m₁ : ℝ)) ≤
      (nZero m m₁ e₀ ε : ℝ) :=
  Nat.le_ceil _

/-- Upper bound `N₀ ≤ 9 * m^2 / (ε * e₀ * m₁)` (`main.tex:305`). -/
theorem nZero_le {m m₁ : ℕ} {e₀ ε : ℝ}
    (hm₁ : 0 < m₁) (hle : m₁ ≤ m) (he₀ : 0 < e₀) (he₀1 : e₀ ≤ 1) (hε : 0 < ε) (hε1 : ε < 1) :
    (nZero m m₁ e₀ ε : ℝ) ≤ 9 * (m : ℝ) ^ 2 / (ε * e₀ * (m₁ : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le hm₁ hle)
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast hm₁
  have hsum_le : ((m + m₁ - 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
    have : m + m₁ - 1 ≤ 2 * m := by omega
    exact_mod_cast this
  have hratio_ge : (1 : ℝ) ≤ (m : ℝ) ^ 2 / (ε * e₀ * (m₁ : ℝ)) := by
    rw [one_le_div (by positivity)]
    have hm₁_le : (m₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
    have hεe : ε * e₀ ≤ 1 := by nlinarith
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le hm₁ hle)
    nlinarith
  have harg_nn : 0 ≤ ((m : ℝ) * ((m + m₁ - 1 : ℕ) : ℝ)) / ((ε / 4) * e₀ * (m₁ : ℝ)) := by
    positivity
  have hceil : (nZero m m₁ e₀ ε : ℝ) <
      ((m : ℝ) * ((m + m₁ - 1 : ℕ) : ℝ)) / ((ε / 4) * e₀ * (m₁ : ℝ)) + 1 :=
    Nat.ceil_lt_add_one harg_nn
  have harg_le : ((m : ℝ) * ((m + m₁ - 1 : ℕ) : ℝ)) / ((ε / 4) * e₀ * (m₁ : ℝ)) ≤
      8 * (m : ℝ) ^ 2 / (ε * e₀ * (m₁ : ℝ)) := by
    have hden_eq : (ε / 4) * e₀ * (m₁ : ℝ) = (ε * e₀ * (m₁ : ℝ)) / 4 := by ring
    rw [hden_eq, div_div_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  have h9 : 8 * (m : ℝ) ^ 2 / (ε * e₀ * (m₁ : ℝ)) + (m : ℝ) ^ 2 / (ε * e₀ * (m₁ : ℝ)) =
      9 * (m : ℝ) ^ 2 / (ε * e₀ * (m₁ : ℝ)) := by ring
  linarith

/-- Upper bound `γ₀ + 1 ≤ 4 * log₂(2 * m / (ε * e₀ * m₁))` (`main.tex:306-308`). -/
theorem gammaZero_add_one_le {m m₁ : ℕ} {e₀ ε : ℝ}
    (hm₁ : 0 < m₁) (hle : m₁ ≤ m) (he₀ : 0 < e₀) (he₀1 : e₀ ≤ 1) (hε : 0 < ε) (hε1 : ε < 1) :
    ((gammaZero m m₁ e₀ ε : ℝ) + 1) ≤
      4 * Real.logb 2 (2 * (m : ℝ) / (ε * e₀ * (m₁ : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le hm₁ hle)
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast hm₁
  have hm₁_le : (m₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
  have harg_pos : (0 : ℝ) < ((m + m₁ - 1 : ℕ) : ℝ) / ((ε / 2) * (m₁ : ℝ) * e₀) := by
    have : 0 < m + m₁ - 1 := by omega
    have hnum : (0 : ℝ) < ((m + m₁ - 1 : ℕ) : ℝ) := by exact_mod_cast this
    positivity
  have harg_ge1 : (1 : ℝ) ≤ ((m + m₁ - 1 : ℕ) : ℝ) / ((ε / 2) * (m₁ : ℝ) * e₀) := by
    rw [one_le_div (by positivity)]
    have hge : (m₁ : ℝ) ≤ ((m + m₁ - 1 : ℕ) : ℝ) := by
      have : m₁ ≤ m + m₁ - 1 := by omega
      exact_mod_cast this
    have hεe : (ε / 2) * e₀ ≤ 1 := by nlinarith
    nlinarith
  have hlog_nn : 0 ≤ Real.logb 2 (((m + m₁ - 1 : ℕ) : ℝ) / ((ε / 2) * (m₁ : ℝ) * e₀)) :=
    Real.logb_nonneg (by norm_num) harg_ge1
  have hceil : (gammaZero m m₁ e₀ ε : ℝ) <
      Real.logb 2 (((m + m₁ - 1 : ℕ) : ℝ) / ((ε / 2) * (m₁ : ℝ) * e₀)) + 1 :=
    Nat.ceil_lt_add_one hlog_nn
  have harg_le : ((m + m₁ - 1 : ℕ) : ℝ) / ((ε / 2) * (m₁ : ℝ) * e₀) ≤
      2 * (2 * (m : ℝ) / (ε * e₀ * (m₁ : ℝ))) := by
    have hsum_le : ((m + m₁ - 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
      have : m + m₁ - 1 ≤ 2 * m := by omega
      exact_mod_cast this
    have h1 : ((m + m₁ - 1 : ℕ) : ℝ) / ((ε / 2) * (m₁ : ℝ) * e₀) =
        2 * ((m + m₁ - 1 : ℕ) : ℝ) / (ε * e₀ * (m₁ : ℝ)) := by
      field_simp [ne_of_gt hε, ne_of_gt he₀, ne_of_gt hm₁_pos]
    have h2 : 2 * (2 * (m : ℝ) / (ε * e₀ * (m₁ : ℝ))) =
        4 * (m : ℝ) / (ε * e₀ * (m₁ : ℝ)) := by ring
    rw [h1, h2, div_le_div_iff_of_pos_right (by positivity)]
    linarith
  have hlog_le : Real.logb 2 (((m + m₁ - 1 : ℕ) : ℝ) / ((ε / 2) * (m₁ : ℝ) * e₀)) ≤
      1 + Real.logb 2 (2 * (m : ℝ) / (ε * e₀ * (m₁ : ℝ))) := by
    have hbase := Real.logb_le_logb_of_le (b := 2) (by norm_num) harg_pos harg_le
    rw [Real.logb_mul (by norm_num) (ne_of_gt (by positivity)),
      Real.logb_self_eq_one (b := 2) (by norm_num)] at hbase
    exact hbase
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (2 * (m : ℝ) / (ε * e₀ * (m₁ : ℝ))) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one,
      le_div_iff₀ (by positivity)]
    have hεe : ε * e₀ ≤ 1 := by nlinarith
    nlinarith
  linarith

/-- Product bound `N₀ * (γ₀ + 1) ≤ 36 * m^2 / (ε * e₀ * m₁) * log₂(2m / (ε e₀ m₁))`. -/
theorem nZero_mul_gammaZero_add_one_le {m m₁ : ℕ} {e₀ ε : ℝ}
    (hm₁ : 0 < m₁) (hle : m₁ ≤ m) (he₀ : 0 < e₀) (he₀1 : e₀ ≤ 1) (hε : 0 < ε) (hε1 : ε < 1) :
    ((nZero m m₁ e₀ ε : ℝ) * ((gammaZero m m₁ e₀ ε : ℝ) + 1)) ≤
      36 * (m : ℝ) ^ 2 / (ε * e₀ * (m₁ : ℝ)) *
        Real.logb 2 (2 * (m : ℝ) / (ε * e₀ * (m₁ : ℝ))) := by
  have hN := nZero_le hm₁ hle he₀ he₀1 hε hε1
  have hG := gammaZero_add_one_le hm₁ hle he₀ he₀1 hε hε1
  have hN_nn : (0 : ℝ) ≤ (nZero m m₁ e₀ ε : ℝ) := Nat.cast_nonneg _
  have hG_nn : (0 : ℝ) ≤ (gammaZero m m₁ e₀ ε : ℝ) + 1 := by positivity
  have hprod := mul_le_mul hN hG hG_nn (by positivity)
  calc (nZero m m₁ e₀ ε : ℝ) * ((gammaZero m m₁ e₀ ε : ℝ) + 1)
      ≤ 9 * (m : ℝ) ^ 2 / (ε * e₀ * (m₁ : ℝ)) *
          (4 * Real.logb 2 (2 * (m : ℝ) / (ε * e₀ * (m₁ : ℝ)))) := hprod
    _ = 36 * (m : ℝ) ^ 2 / (ε * e₀ * (m₁ : ℝ)) *
          Real.logb 2 (2 * (m : ℝ) / (ε * e₀ * (m₁ : ℝ))) := by ring

/-- `groupIndex q₀ x` bounds when `0 < x ≤ 2 ^ (q₀ + γ₀ + 1)`. -/
theorem groupIndex_bounds {q₀ : ℤ} {γ₀ : ℕ} {x : ℝ}
    (hx : 0 < x) (hxhi : x ≤ (2 : ℝ) ^ (q₀ + (γ₀ : ℤ) + 1)) :
    -1 ≤ groupIndex q₀ x ∧ groupIndex q₀ x ≤ (γ₀ : ℤ) := by
  unfold groupIndex
  split_ifs with hle
  · constructor <;> omega
  · push Not at hle
    have h1 : q₀ < ceilLog2 x := by
      by_contra hc
      push Not at hc
      have h2 : x ≤ (2 : ℝ) ^ q₀ :=
        (zpow_ceilLog2_bounds hx).2.trans (zpow_le_zpow_right₀ (by norm_num) hc)
      linarith
    have h2 : ceilLog2 x ≤ q₀ + (γ₀ : ℤ) + 1 := by
      have := ceilLog2_mono hx hxhi
      rwa [ceilLog2_zpow] at this
    omega

/-- For `k ≥ 0` and `x > 0`, `groupIndex q₀ x = k` iff `2^(q₀ + k) < x ≤ 2^(q₀ + k + 1)`. -/
theorem groupIndex_eq_nat_iff {q₀ : ℤ} {x : ℝ} (hx : 0 < x) (k : ℕ) :
    groupIndex q₀ x = (k : ℤ) ↔
      (2 : ℝ) ^ (q₀ + (k : ℤ)) < x ∧ x ≤ (2 : ℝ) ^ (q₀ + (k : ℤ) + 1) := by
  unfold groupIndex
  constructor
  · intro h
    by_cases hle : x ≤ (2 : ℝ) ^ q₀
    · rw [ite_eq_left hle] at h; omega
    · rw [ite_eq_right hle] at h
      have hceq : ceilLog2 x = q₀ + (k : ℤ) + 1 := by omega
      have hb := (ceilLog2_eq_iff hx (q₀ + (k : ℤ) + 1)).1 hceq
      simpa [add_sub_cancel_right] using hb
  · rintro ⟨h1, h2⟩
    have hnot : ¬ x ≤ (2 : ℝ) ^ q₀ := by
      have : (2 : ℝ) ^ q₀ ≤ (2 : ℝ) ^ (q₀ + (k : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith
    rw [ite_eq_right hnot]
    have hceq : ceilLog2 x = q₀ + (k : ℤ) + 1 :=
      (ceilLog2_eq_iff hx (q₀ + (k : ℤ) + 1)).2
        (by simpa [add_sub_cancel_right] using And.intro h1 h2)
    omega

/-- For `-1 ≤ kL` and `x > 0`, `kL < groupIndex q₀ x ↔ 2^(q₀ + kL + 1) < x`. -/
theorem lt_groupIndex_iff {q₀ kL : ℤ} (hkL : -1 ≤ kL) {x : ℝ} (hx : 0 < x) :
    kL < groupIndex q₀ x ↔ (2 : ℝ) ^ (q₀ + kL + 1) < x := by
  unfold groupIndex
  by_cases hle : x ≤ (2 : ℝ) ^ q₀
  · rw [ite_eq_left hle]
    have hpow : (2 : ℝ) ^ q₀ ≤ (2 : ℝ) ^ (q₀ + kL + 1) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    constructor
    · intro h; omega
    · intro h; linarith
  · rw [ite_eq_right hle]
    push Not at hle
    constructor
    · intro h
      have hge : q₀ + kL + 1 ≤ ceilLog2 x - 1 := by omega
      exact lt_of_le_of_lt (zpow_le_zpow_right₀ (by norm_num) hge) (zpow_ceilLog2_bounds hx).1
    · intro h
      by_contra hc
      push Not at hc
      have hle' : ceilLog2 x ≤ q₀ + kL + 1 := by omega
      have hxle : x ≤ (2 : ℝ) ^ (q₀ + kL + 1) :=
        (zpow_ceilLog2_bounds hx).2.trans (zpow_le_zpow_right₀ (by norm_num) hle')
      linarith

/-- Specification of `findLargestIdx`: bounds, attainment when `≥ 0`, and maximality. -/
theorem findLargestIdx_spec (N₀ : ℕ) (counts : ℕ → ℕ) (M : ℕ) :
    let kL := findLargestIdx N₀ counts M
    (-1 : ℤ) ≤ kL ∧ kL ≤ (M : ℤ) ∧
    (0 ≤ kL → N₀ ≤ counts kL.toNat) ∧
    (∀ k : ℕ, kL < (k : ℤ) → k ≤ M → counts k < N₀) := by
  induction M with
  | zero =>
    dsimp only [findLargestIdx]
    by_cases h0 : N₀ ≤ counts 0
    · rw [ite_eq_left h0]
      exact ⟨by omega, by omega, fun _ => by simpa using h0, fun k hk hle => by omega⟩
    · rw [ite_eq_right h0]
      refine ⟨by omega, by omega, fun h => by omega, fun k hk hle => ?_⟩
      have : k = 0 := by omega
      subst this; omega
  | succ m ih =>
    dsimp only [findLargestIdx]
    by_cases hm : N₀ ≤ counts (m + 1)
    · rw [ite_eq_left hm]
      exact ⟨by omega, by omega, fun _ => by simpa using hm, fun k hk hle => by omega⟩
    · rw [ite_eq_right hm]
      rcases ih with ⟨h1, h2, h3, h4⟩
      refine ⟨h1, by omega, h3, fun k hk hle => ?_⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · omega
      · exact h4 k hk (Nat.lt_succ_iff.1 hlt)

/-- Ceiling identity `⌈(m - 1) / m₁⌉ = (m - 1 + m₁ - 1) / m₁` for `m ≥ 1, m₁ ≥ 1`. -/
theorem nat_ceil_div_eq {m m₁ : ℕ} (hm₁ : 0 < m₁) :
    Nat.ceil (((m - 1 : ℕ) : ℝ) / (m₁ : ℝ)) = (m - 1 + m₁ - 1) / m₁ := by
  set a := m - 1
  by_cases ha : a = 0
  · rw [ha]
    simp only [Nat.cast_zero, zero_div, Nat.ceil_zero, zero_add]
    exact (Nat.div_eq_of_lt (by omega)).symm
  · have hpos : 0 < (a + m₁ - 1) / m₁ := by
      rw [Nat.div_pos_iff]
      omega
    rw [Nat.ceil_eq_iff (Nat.ne_of_gt hpos)]
    have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast hm₁
    have hdiv := Nat.div_add_mod (a + m₁ - 1) m₁
    have hmod := Nat.mod_lt (a + m₁ - 1) hm₁
    have hmul_comm : m₁ * ((a + m₁ - 1) / m₁) = (a + m₁ - 1) / m₁ * m₁ := Nat.mul_comm _ _
    have hq_lo : ((a + m₁ - 1) / m₁ - 1) * m₁ < a := by
      have hmul : ((a + m₁ - 1) / m₁ - 1) * m₁ + m₁ = (a + m₁ - 1) / m₁ * m₁ := by
        cases hq : (a + m₁ - 1) / m₁ with
        | zero => omega
        | succ q => simp [Nat.succ_mul]
      omega
    have hq_hi : a ≤ (a + m₁ - 1) / m₁ * m₁ := by omega
    constructor
    · rw [lt_div_iff₀ hm₁_pos]
      exact_mod_cast hq_lo
    · rw [div_le_iff₀ hm₁_pos]
      exact_mod_cast hq_hi

/-- Upper bound `⌈(m - 1) / m₁⌉ ≤ (m + m₁ - 1) / m₁` (`main.tex:262, 275`). -/
theorem ceil_sub_one_div_le {m m₁ : ℕ} (hm : 0 < m) (hm₁ : 0 < m₁) :
    (Nat.ceil (((m - 1 : ℕ) : ℝ) / (m₁ : ℝ)) : ℝ) ≤
      ((m + m₁ - 1 : ℕ) : ℝ) / (m₁ : ℝ) := by
  rw [nat_ceil_div_eq hm₁]
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast hm₁
  rw [le_div_iff₀ hm₁_pos]
  have hnat : (m - 1 + m₁ - 1) / m₁ * m₁ ≤ m + m₁ - 1 := by
    have h1 := Nat.div_mul_le_self (m - 1 + m₁ - 1) m₁
    omega
  exact_mod_cast hnat

/-! ### Core approximation-ratio inequality (`main.tex:256-280`) -/

/-- The second term of `approxFormula` is at most `(ε / 2) * optMakespan cfg p` in both cases
`kL ≥ 0` and `kL = -1`, so `t ≤ (1 + ε / 2) * C_max*` gives `approxFormula ≤ (1 + ε) * C_max*`. -/
theorem approxFormula_le_one_add_eps {m n : ℕ} [NeZero n] (cfg : MachineConfig m)
    {p : Fin n → ℝ} (hp : ∀ j, 0 < p j) {ε t : ℝ} (hε : 0 < ε)
    (ht : t ≤ (1 + ε / 2) * optMakespan cfg p)
    {q₀ kL : ℤ}
    (hq₀ : q₀ = qZero m cfg.m₁ cfg.e₀ ε (univ.sup' univ_nonempty p))
    (hkL_ge : -1 ≤ kL)
    (hkL_pos : 0 ≤ kL →
      nZero m cfg.m₁ cfg.e₀ ε ≤ (univ.filter fun j : Fin n => groupIndex q₀ (p j) = kL).card) :
    approxFormula m cfg.m₁ cfg.e₀ t q₀ kL ≤ (1 + ε) * optMakespan cfg p := by
  have hm_pos : 0 < m := cfg.m_pos
  have hm₁_pos : 0 < cfg.m₁ := cfg.m₁_pos
  have he₀ : 0 < cfg.e₀ := cfg.e₀_pos
  have hopt_nn : 0 ≤ optMakespan cfg p := optMakespan_nonneg cfg p
  have hceil_le := ceil_sub_one_div_le hm_pos hm₁_pos
  have h2pow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (q₀ + kL + 1) := by positivity
  have hceil_nn : (0 : ℝ) ≤ (Nat.ceil (((m - 1 : ℕ) : ℝ) / (cfg.m₁ : ℝ)) : ℝ) :=
    Nat.cast_nonneg _
  have hstep1 : approxFormula m cfg.m₁ cfg.e₀ t q₀ kL ≤
      t + ((m + cfg.m₁ - 1 : ℕ) : ℝ) / (cfg.m₁ : ℝ) * (1 / cfg.e₀) * (2 : ℝ) ^ (q₀ + kL + 1) := by
    unfold approxFormula
    have hmul : (Nat.ceil (((m - 1 : ℕ) : ℝ) / (cfg.m₁ : ℝ)) : ℝ) * (1 / cfg.e₀) *
          (2 : ℝ) ^ (q₀ + kL + 1) ≤
        ((m + cfg.m₁ - 1 : ℕ) : ℝ) / (cfg.m₁ : ℝ) * (1 / cfg.e₀) *
          (2 : ℝ) ^ (q₀ + kL + 1) := by
      gcongr
    linarith
  suffices hrem :
      ((m + cfg.m₁ - 1 : ℕ) : ℝ) / (cfg.m₁ : ℝ) * (1 / cfg.e₀) * (2 : ℝ) ^ (q₀ + kL + 1) ≤
        (ε / 2) * optMakespan cfg p by
    linarith
  by_cases hcase : 0 ≤ kL
  · -- Case 1: `kL ≥ 0` (`main.tex:256-265`)
    set S : Finset (Fin n) := univ.filter fun j : Fin n => groupIndex q₀ (p j) = kL
    have hcard : nZero m cfg.m₁ cfg.e₀ ε ≤ S.card := hkL_pos hcase
    have hsum_S : (S.card : ℝ) * (2 : ℝ) ^ (q₀ + kL) ≤ ∑ j ∈ S, p j := by
      have hterm : ∀ j ∈ S, (2 : ℝ) ^ (q₀ + kL) ≤ p j := by
        intro j hj
        have hgj : groupIndex q₀ (p j) = kL := (Finset.mem_filter.1 hj).2
        have hknat : kL = (kL.toNat : ℤ) := (Int.toNat_of_nonneg hcase).symm
        rw [hknat] at hgj
        have hb := (groupIndex_eq_nat_iff (hp j) kL.toNat).1 hgj
        rw [← hknat] at hb
        exact le_of_lt hb.1
      calc (S.card : ℝ) * (2 : ℝ) ^ (q₀ + kL)
          = ∑ _j ∈ S, (2 : ℝ) ^ (q₀ + kL) := by simp
        _ ≤ ∑ j ∈ S, p j := Finset.sum_le_sum hterm
    have hsum_all : ∑ j ∈ S, p j ≤ ∑ j : Fin n, p j :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun j _ _ => le_of_lt (hp j))
    have hopt_lb : (nZero m cfg.m₁ cfg.e₀ ε : ℝ) * (2 : ℝ) ^ (q₀ + kL) ≤
        (m : ℝ) * optMakespan cfg p := by
      have h1 : (nZero m cfg.m₁ cfg.e₀ ε : ℝ) * (2 : ℝ) ^ (q₀ + kL) ≤
          (S.card : ℝ) * (2 : ℝ) ^ (q₀ + kL) := by
        gcongr
      exact h1.trans (hsum_S.trans (hsum_all.trans
        (sum_le_mul_optMakespan cfg (fun j => le_of_lt (hp j)))))
    have hN0_ge := div_le_nZero m cfg.m₁ cfg.e₀ ε
    have hN0_pos : (0 : ℝ) < (nZero m cfg.m₁ cfg.e₀ ε : ℝ) := by
      have hnum_pos : (0 : ℝ) < (m : ℝ) * ((m + cfg.m₁ - 1 : ℕ) : ℝ) := by
        have : 0 < m + cfg.m₁ - 1 := by omega
        have : (0 : ℝ) < ((m + cfg.m₁ - 1 : ℕ) : ℝ) := by exact_mod_cast this
        positivity
      have hden_pos : (0 : ℝ) < (ε / 4) * cfg.e₀ * (cfg.m₁ : ℝ) := by positivity
      exact lt_of_lt_of_le (div_pos hnum_pos hden_pos) hN0_ge
    have hpow_le : (2 : ℝ) ^ (q₀ + kL + 1) ≤
        2 * (m : ℝ) * optMakespan cfg p / (nZero m cfg.m₁ cfg.e₀ ε : ℝ) := by
      rw [le_div_iff₀ hN0_pos, zpow_add_one₀ (by norm_num)]
      linarith
    have hcoeff_nn : 0 ≤ ((m + cfg.m₁ - 1 : ℕ) : ℝ) / (cfg.m₁ : ℝ) * (1 / cfg.e₀) := by
      positivity
    calc ((m + cfg.m₁ - 1 : ℕ) : ℝ) / (cfg.m₁ : ℝ) * (1 / cfg.e₀) * (2 : ℝ) ^ (q₀ + kL + 1)
        ≤ ((m + cfg.m₁ - 1 : ℕ) : ℝ) / (cfg.m₁ : ℝ) * (1 / cfg.e₀) *
            (2 * (m : ℝ) * optMakespan cfg p / (nZero m cfg.m₁ cfg.e₀ ε : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hpow_le hcoeff_nn
      _ ≤ (ε / 2) * optMakespan cfg p := by
          have hm₁_posR : (0 : ℝ) < (cfg.m₁ : ℝ) := by exact_mod_cast hm₁_pos
          have hmul_N0 : ((m : ℝ) * ((m + cfg.m₁ - 1 : ℕ) : ℝ)) ≤
              (nZero m cfg.m₁ cfg.e₀ ε : ℝ) * ((ε / 4) * cfg.e₀ * (cfg.m₁ : ℝ)) :=
            (div_le_iff₀ (by positivity)).1 hN0_ge
          have hfrac : ((m + cfg.m₁ - 1 : ℕ) : ℝ) / (cfg.m₁ : ℝ) * (1 / cfg.e₀) *
              (2 * (m : ℝ) / (nZero m cfg.m₁ cfg.e₀ ε : ℝ)) ≤ ε / 2 := by
            rw [show ((m + cfg.m₁ - 1 : ℕ) : ℝ) / (cfg.m₁ : ℝ) * (1 / cfg.e₀) *
                  (2 * (m : ℝ) / (nZero m cfg.m₁ cfg.e₀ ε : ℝ)) =
                (2 * ((m : ℝ) * ((m + cfg.m₁ - 1 : ℕ) : ℝ))) /
                  ((cfg.m₁ : ℝ) * cfg.e₀ * (nZero m cfg.m₁ cfg.e₀ ε : ℝ)) by ring]
            rw [div_le_iff₀ (by positivity)]
            linarith
          calc ((m + cfg.m₁ - 1 : ℕ) : ℝ) / (cfg.m₁ : ℝ) * (1 / cfg.e₀) *
                (2 * (m : ℝ) * optMakespan cfg p / (nZero m cfg.m₁ cfg.e₀ ε : ℝ))
              = (((m + cfg.m₁ - 1 : ℕ) : ℝ) / (cfg.m₁ : ℝ) * (1 / cfg.e₀) *
                  (2 * (m : ℝ) / (nZero m cfg.m₁ cfg.e₀ ε : ℝ))) * optMakespan cfg p := by ring
            _ ≤ (ε / 2) * optMakespan cfg p := mul_le_mul_of_nonneg_right hfrac hopt_nn
  · -- Case 2: `kL = -1` (`main.tex:266-278`)
    have hkL_eq : kL = -1 := by omega
    subst hkL_eq
    have hpMax_pos : 0 < univ.sup' univ_nonempty p :=
      lt_of_lt_of_le (hp ⟨0, NeZero.pos n⟩) (le_sup' p (mem_univ _))
    have hpMax_le_opt : univ.sup' univ_nonempty p ≤ optMakespan cfg p :=
      Finset.sup'_le _ _ fun j _ => proc_le_optMakespan cfg (fun i => le_of_lt (hp i)) j
    have hqb := zpow_qZero_bounds m cfg.m₁ cfg.e₀ ε hpMax_pos
    rw [← hq₀] at hqb
    have hpow_le : (2 : ℝ) ^ (q₀ + (-1) + 1) ≤
        optMakespan cfg p / (2 : ℝ) ^ (gammaZero m cfg.m₁ cfg.e₀ ε) := by
      have hsimp : q₀ + (-1 : ℤ) + 1 = q₀ := by omega
      rw [hsimp, le_div_iff₀ (by positivity)]
      have hmul : (2 : ℝ) ^ q₀ * (2 : ℝ) ^ (gammaZero m cfg.m₁ cfg.e₀ ε) =
          (2 : ℝ) ^ (q₀ + (gammaZero m cfg.m₁ cfg.e₀ ε : ℤ)) := by
        rw [zpow_add₀ (by norm_num), zpow_natCast]
      rw [hmul]
      exact le_trans (le_of_lt hqb.1) hpMax_le_opt
    have hG := div_le_two_pow_gammaZero hm₁_pos cfg.m₁_le he₀ hε
    have hm₁_posR : (0 : ℝ) < (cfg.m₁ : ℝ) := by exact_mod_cast hm₁_pos
    have hcoeff_nn : 0 ≤ ((m + cfg.m₁ - 1 : ℕ) : ℝ) / (cfg.m₁ : ℝ) * (1 / cfg.e₀) := by
      positivity
    calc ((m + cfg.m₁ - 1 : ℕ) : ℝ) / (cfg.m₁ : ℝ) * (1 / cfg.e₀) * (2 : ℝ) ^ (q₀ + (-1) + 1)
        ≤ ((m + cfg.m₁ - 1 : ℕ) : ℝ) / (cfg.m₁ : ℝ) * (1 / cfg.e₀) *
            (optMakespan cfg p / (2 : ℝ) ^ (gammaZero m cfg.m₁ cfg.e₀ ε)) :=
          mul_le_mul_of_nonneg_left hpow_le hcoeff_nn
      _ = (((m + cfg.m₁ - 1 : ℕ) : ℝ) / (cfg.m₁ : ℝ) * (1 / cfg.e₀) /
            (2 : ℝ) ^ (gammaZero m cfg.m₁ cfg.e₀ ε)) * optMakespan cfg p := by ring
      _ ≤ (ε / 2) * optMakespan cfg p := by
          refine mul_le_mul_of_nonneg_right ?_ hopt_nn
          have hmul_G : ((m + cfg.m₁ - 1 : ℕ) : ℝ) ≤
              (2 : ℝ) ^ (gammaZero m cfg.m₁ cfg.e₀ ε) * ((ε / 2) * (cfg.m₁ : ℝ) * cfg.e₀) :=
            (div_le_iff₀ (by positivity)).1 hG
          rw [show ((m + cfg.m₁ - 1 : ℕ) : ℝ) / (cfg.m₁ : ℝ) * (1 / cfg.e₀) /
                (2 : ℝ) ^ (gammaZero m cfg.m₁ cfg.e₀ ε) =
              ((m + cfg.m₁ - 1 : ℕ) : ℝ) /
                ((cfg.m₁ : ℝ) * cfg.e₀ * (2 : ℝ) ^ (gammaZero m cfg.m₁ cfg.e₀ ε)) by ring]
          rw [div_le_iff₀ (by positivity)]
          linarith

/-! ### Step 2: Geometric-grid binary search and DFS search (`main.tex:217-223, 310-326`) -/

/-- Number of geometric grid steps `X = ⌈log_{1 + ε/2}(m / e₀)⌉` (`main.tex:312-313`). -/
noncomputable def gridMax (m : ℕ) (e₀ ε : ℝ) : ℕ :=
  Nat.ceil (Real.logb (1 + ε / 2) ((m : ℝ) / e₀))

/-- Geometric grid point `t(x) = lb * (1 + ε/2)^x` (`main.tex:312`). -/
noncomputable def gridTime (lb ε : ℝ) (x : ℕ) : ℝ :=
  lb * (1 + ε / 2) ^ x

/-- Upper bound `gridMax ≤ 3 / ε * log(m / e₀) + 1` (`main.tex:313`). -/
theorem gridMax_le {m : ℕ} {e₀ ε : ℝ} (hm : 0 < m) (he₀ : 0 < e₀) (he₀1 : e₀ ≤ 1)
    (hε : 0 < ε) (hε1 : ε < 1) :
    (gridMax m e₀ ε : ℝ) ≤ 3 / ε * Real.log ((m : ℝ) / e₀) + 1 := by
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hme_ge1 : (1 : ℝ) ≤ (m : ℝ) / e₀ := by
    rw [one_le_div he₀]; linarith
  have hlog_nn : 0 ≤ Real.log ((m : ℝ) / e₀) := Real.log_nonneg hme_ge1
  have hbase_gt1 : (1 : ℝ) < 1 + ε / 2 := by linarith
  have hlog_base_ge : ε / 3 ≤ Real.log (1 + ε / 2) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + ε / 2)
    have h2 : ε / 3 ≤ 1 - (1 + ε / 2)⁻¹ := by
      have hpos : (0 : ℝ) < 1 + ε / 2 := by linarith
      rw [show 1 - (1 + ε / 2)⁻¹ = (ε / 2) / (1 + ε / 2) by field_simp [ne_of_gt hpos]; ring]
      rw [div_le_div_iff₀ (by norm_num) hpos]
      nlinarith
    exact h2.trans h1
  have hlogb_nn : 0 ≤ Real.logb (1 + ε / 2) ((m : ℝ) / e₀) :=
    Real.logb_nonneg hbase_gt1 hme_ge1
  have hceil : (gridMax m e₀ ε : ℝ) < Real.logb (1 + ε / 2) ((m : ℝ) / e₀) + 1 :=
    Nat.ceil_lt_add_one hlogb_nn
  have hlogb_le : Real.logb (1 + ε / 2) ((m : ℝ) / e₀) ≤ 3 / ε * Real.log ((m : ℝ) / e₀) := by
    rw [Real.logb]
    have h1 : Real.log ((m : ℝ) / e₀) / Real.log (1 + ε / 2) ≤
        Real.log ((m : ℝ) / e₀) / (ε / 3) :=
      div_le_div_of_nonneg_left hlog_nn (by positivity) hlog_base_ge
    calc Real.log ((m : ℝ) / e₀) / Real.log (1 + ε / 2)
        ≤ Real.log ((m : ℝ) / e₀) / (ε / 3) := h1
      _ = 3 / ε * Real.log ((m : ℝ) / e₀) := by ring
  linarith

/-- At `x = gridMax`, `gridTime (P / m) ε gridMax ≥ P / e₀`. -/
theorem div_e₀_le_gridTime_gridMax {m : ℕ} {e₀ ε P : ℝ} (hm : 0 < m) (he₀ : 0 < e₀)
    (hε : 0 < ε) (hP : 0 ≤ P) :
    P / e₀ ≤ gridTime (P / (m : ℝ)) ε (gridMax m e₀ ε) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpow : (m : ℝ) / e₀ ≤ (1 + ε / 2) ^ (gridMax m e₀ ε) := by
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow (by linarith) (div_pos hm_pos he₀)).1 (Nat.le_ceil _)
  unfold gridTime
  calc P / e₀ = (P / (m : ℝ)) * ((m : ℝ) / e₀) := by field_simp [ne_of_gt hm_pos]
    _ ≤ (P / (m : ℝ)) * (1 + ε / 2) ^ (gridMax m e₀ ε) :=
        mul_le_mul_of_nonneg_left hpow (div_nonneg hP (le_of_lt hm_pos))

/-- Check feasibility conditions (a) `totalP ≤ A(t)` and (b) `∀ i, loadsL i ≤ A_i(t)` via
precomputed capacity tables in `TimeM ℕ`. -/
noncomputable def checkFeasibleT {m : ℕ} (tbls : Fin m → CapacityTable) (totalP : ℝ)
    (loadsL : Fin m → ℝ) (t : ℝ) : TimeM ℕ Bool := do
  let res ← evalAllCapacitiesBST tbls t
  ⟨decide (totalP ≤ res.2 ∧ ∀ i : Fin m, loadsL i ≤ res.1 i), m + 1⟩

/-- Correctness of `checkFeasibleT`: matches conditions (a) and (b) of Step 2 (`main.tex:220`). -/
theorem checkFeasibleT_ret {m : ℕ} (cfg : MachineConfig m) (totalP : ℝ) (loadsL : Fin m → ℝ)
    (t : ℝ) :
    (checkFeasibleT (buildConfigTablesT cfg).ret totalP loadsL t).ret = true ↔
      totalP ≤ cfg.totalCapacity t ∧ ∀ i : Fin m, loadsL i ≤ (cfg.machines i).capacity t := by
  simp only [checkFeasibleT, TimeM.ret_bind, evalAllCapacitiesBST_ret, decide_eq_true_eq]

/-- Time bound for a single feasibility check: `≤ ∑ i, (Nat.log 2 k_i + 6)`. -/
theorem checkFeasibleT_time_le {m : ℕ} (cfg : MachineConfig m) (totalP : ℝ) (loadsL : Fin m → ℝ)
    (t : ℝ) :
    (checkFeasibleT (buildConfigTablesT cfg).ret totalP loadsL t).time ≤
      ∑ i : Fin m, (Nat.log 2 (cfg.machines i).segments.length + 6) := by
  simp only [checkFeasibleT, TimeM.time_bind]
  have h1 := evalAllCapacitiesBST_time_le cfg t
  have hm_pos : 1 ≤ m := cfg.m_pos
  have hsum : ∑ i : Fin m, (Nat.log 2 (cfg.machines i).segments.length + 6) =
      (∑ i : Fin m, (Nat.log 2 (cfg.machines i).segments.length + 4)) + 2 * m := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    omega
  omega

/-- Binary search over `x ∈ [lo, hi]` finding the smallest feasible index `x` (given `hi` is
feasible) in `TimeM ℕ`. -/
noncomputable def binarySearchGridAuxT {m : ℕ} (tbls : Fin m → CapacityTable) (totalP : ℝ)
    (loadsL : Fin m → ℝ) (lb ε : ℝ) (lo hi : ℕ) : TimeM ℕ ℕ :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    do
      let ok ← checkFeasibleT tbls totalP loadsL (gridTime lb ε mid)
      if ok then
        have hdec1 : mid - lo < hi - lo := by omega
        binarySearchGridAuxT tbls totalP loadsL lb ε lo mid
      else
        have hdec2 : hi - (mid + 1) < hi - lo := by omega
        binarySearchGridAuxT tbls totalP loadsL lb ε (mid + 1) hi
  else
    ⟨lo, 1⟩
termination_by hi - lo

/-- Full Step 2 binary search on `{0, ..., X}`: returns `none` if infeasible at `X`, else
`some (gridTime lb ε x)` for the smallest feasible `x ∈ [0, X]`. -/
noncomputable def binarySearchGridT {m : ℕ} (tbls : Fin m → CapacityTable) (totalP : ℝ)
    (loadsL : Fin m → ℝ) (lb ε : ℝ) (X : ℕ) : TimeM ℕ (Option ℝ) := do
  let okMax ← checkFeasibleT tbls totalP loadsL (gridTime lb ε X)
  if okMax then
    let x ← binarySearchGridAuxT tbls totalP loadsL lb ε 0 X
    ⟨some (gridTime lb ε x), 1⟩
  else
    ⟨none, 1⟩

private theorem gridTime_mono {lb ε : ℝ} (hlb : 0 ≤ lb) (hε : 0 ≤ ε) :
    Monotone (gridTime lb ε) := by
  intro x y hxy
  unfold gridTime
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hxy) hlb

private theorem gridTime_nonneg {lb ε : ℝ} (hlb : 0 ≤ lb) (hε : 0 ≤ ε) (x : ℕ) :
    0 ≤ gridTime lb ε x := by
  unfold gridTime
  positivity

private theorem binarySearchGridAuxT_spec {m : ℕ} (cfg : MachineConfig m) (totalP : ℝ)
    (loadsL : Fin m → ℝ) {lb ε : ℝ} (hlb : 0 ≤ lb) (hε : 0 ≤ ε) (hprobe : ℕ)
    (hprobe_ge : ∀ t, (checkFeasibleT (buildConfigTablesT cfg).ret totalP loadsL t).time ≤ hprobe)
    (hprobe_pos : 1 ≤ hprobe)
    (lo hi : ℕ) (hlo_hi : lo ≤ hi)
    (hhi_ok : totalP ≤ cfg.totalCapacity (gridTime lb ε hi) ∧
      ∀ i : Fin m, loadsL i ≤ (cfg.machines i).capacity (gridTime lb ε hi))
    (hlo_bad : ∀ x < lo, ¬ (totalP ≤ cfg.totalCapacity (gridTime lb ε x) ∧
      ∀ i : Fin m, loadsL i ≤ (cfg.machines i).capacity (gridTime lb ε x))) :
    let r := binarySearchGridAuxT (buildConfigTablesT cfg).ret totalP loadsL lb ε lo hi
    lo ≤ r.ret ∧ r.ret ≤ hi ∧
    (totalP ≤ cfg.totalCapacity (gridTime lb ε r.ret) ∧
      ∀ i : Fin m, loadsL i ≤ (cfg.machines i).capacity (gridTime lb ε r.ret)) ∧
    (∀ x < r.ret, ¬ (totalP ≤ cfg.totalCapacity (gridTime lb ε x) ∧
      ∀ i : Fin m, loadsL i ≤ (cfg.machines i).capacity (gridTime lb ε x))) ∧
    r.time ≤ (if hi = lo then 1 else Nat.log 2 (hi - lo) + 2) * hprobe := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    by_cases hlt : lo < hi
    · set mid := (lo + hi) / 2
      have hmid_ge : lo ≤ mid := by omega
      have hmid_lt : mid < hi := by omega
      have hhalf1 : mid - lo ≤ d / 2 := by omega
      have hhalf2 : hi - (mid + 1) ≤ d / 2 := by omega
      have hne_d : hi ≠ lo := by omega
      have hlog_step : ∀ d' ≤ d / 2,
          (if d' = 0 then 1 else Nat.log 2 d' + 2) + 1 ≤ Nat.log 2 d + 2 := by
        intro d' hd'
        by_cases hd0 : d' = 0
        · simp [hd0]
        · have hd2 : 2 ≤ d := by omega
          simp only [hd0, ↓reduceIte]
          have h1 : Nat.log 2 d' ≤ Nat.log 2 (d / 2) := Nat.log_mono_right hd'
          have h2 : Nat.log 2 (d / 2) + 1 = Nat.log 2 d := by
            have := Nat.log_of_one_lt_of_le (b := 2) (n := d) (by decide) hd2
            omega
          omega
      set chk := checkFeasibleT (buildConfigTablesT cfg).ret totalP loadsL (gridTime lb ε mid)
      have hchk_time : chk.time ≤ hprobe := hprobe_ge (gridTime lb ε mid)
      cases hok : chk.ret with
      | true =>
        have hr_eq :
            binarySearchGridAuxT (buildConfigTablesT cfg).ret totalP loadsL lb ε lo hi =
            (do let ok ← chk
                if ok then
                  binarySearchGridAuxT (buildConfigTablesT cfg).ret totalP loadsL lb ε lo mid
                else
                  binarySearchGridAuxT (buildConfigTablesT cfg).ret totalP loadsL lb ε
                    (mid + 1) hi) := by
          rw [binarySearchGridAuxT]; simp [hlt, mid, chk]
        dsimp only
        rw [hr_eq]
        simp only [TimeM.ret_bind, TimeM.time_bind, hok, ↓reduceIte]
        have hmid_ok := (checkFeasibleT_ret cfg totalP loadsL (gridTime lb ε mid)).1 hok
        have hrec := ih (mid - lo) (by omega) lo mid hmid_ge hmid_ok hlo_bad rfl
        rcases hrec with ⟨r1, r2, rok, rbad, rtime⟩
        refine ⟨r1, le_trans r2 (le_of_lt hmid_lt), rok, rbad, ?_⟩
        rw [ite_eq_right hne_d]
        have hstep := hlog_step (mid - lo) hhalf1
        by_cases hzm : mid = lo
        · rw [ite_eq_left hzm] at rtime
          have hz0 : mid - lo = 0 := by omega
          rw [ite_eq_left hz0] at hstep
          calc chk.time + (binarySearchGridAuxT _ _ _ _ _ lo mid).time
              ≤ hprobe + 1 * hprobe := Nat.add_le_add hchk_time rtime
            _ = (1 + 1) * hprobe := by ring
            _ ≤ (Nat.log 2 d + 2) * hprobe := Nat.mul_le_mul_right hprobe hstep
        · rw [ite_eq_right hzm] at rtime
          have hz0 : mid - lo ≠ 0 := by omega
          rw [ite_eq_right hz0] at hstep
          calc chk.time + (binarySearchGridAuxT _ _ _ _ _ lo mid).time
              ≤ hprobe + (Nat.log 2 (mid - lo) + 2) * hprobe := Nat.add_le_add hchk_time rtime
            _ = ((Nat.log 2 (mid - lo) + 2) + 1) * hprobe := by ring
            _ ≤ (Nat.log 2 d + 2) * hprobe := Nat.mul_le_mul_right hprobe hstep
      | false =>
        have hr_eq :
            binarySearchGridAuxT (buildConfigTablesT cfg).ret totalP loadsL lb ε lo hi =
            (do let ok ← chk
                if ok then
                  binarySearchGridAuxT (buildConfigTablesT cfg).ret totalP loadsL lb ε lo mid
                else
                  binarySearchGridAuxT (buildConfigTablesT cfg).ret totalP loadsL lb ε
                    (mid + 1) hi) := by
          rw [binarySearchGridAuxT]; simp [hlt, mid, chk]
        dsimp only
        rw [hr_eq]
        simp only [TimeM.ret_bind, TimeM.time_bind, hok, Bool.false_eq_true, ↓reduceIte]
        have hmid_bad : ¬ (totalP ≤ cfg.totalCapacity (gridTime lb ε mid) ∧
            ∀ i : Fin m, loadsL i ≤ (cfg.machines i).capacity (gridTime lb ε mid)) := by
          rw [← checkFeasibleT_ret cfg totalP loadsL (gridTime lb ε mid)]
          simp [chk, hok]
        have hbad_new : ∀ x < mid + 1, ¬ (totalP ≤ cfg.totalCapacity (gridTime lb ε x) ∧
            ∀ i : Fin m, loadsL i ≤ (cfg.machines i).capacity (gridTime lb ε x)) := by
          intro x hx hok_x
          have hxm : x ≤ mid := by omega
          have htm : gridTime lb ε x ≤ gridTime lb ε mid := gridTime_mono hlb hε hxm
          exact hmid_bad ⟨hok_x.1.trans (cfg.totalCapacity_mono htm),
            fun i => (hok_x.2 i).trans ((cfg.machines i).capacity_mono htm)⟩
        have hrec := ih (hi - (mid + 1)) (by omega) (mid + 1) hi (by omega) hhi_ok hbad_new rfl
        rcases hrec with ⟨r1, r2, rok, rbad, rtime⟩
        refine ⟨le_trans (by omega) r1, r2, rok, rbad, ?_⟩
        rw [ite_eq_right hne_d]
        have hstep := hlog_step (hi - (mid + 1)) hhalf2
        by_cases hzm : hi = mid + 1
        · rw [ite_eq_left hzm] at rtime
          have hz0 : hi - (mid + 1) = 0 := by omega
          rw [ite_eq_left hz0] at hstep
          calc chk.time + (binarySearchGridAuxT _ _ _ _ _ (mid + 1) hi).time
              ≤ hprobe + 1 * hprobe := Nat.add_le_add hchk_time rtime
            _ = (1 + 1) * hprobe := by ring
            _ ≤ (Nat.log 2 d + 2) * hprobe := Nat.mul_le_mul_right hprobe hstep
        · rw [ite_eq_right hzm] at rtime
          have hz0 : hi - (mid + 1) ≠ 0 := by omega
          rw [ite_eq_right hz0] at hstep
          calc chk.time + (binarySearchGridAuxT _ _ _ _ _ (mid + 1) hi).time
              ≤ hprobe + (Nat.log 2 (hi - (mid + 1)) + 2) * hprobe := Nat.add_le_add hchk_time rtime
            _ = ((Nat.log 2 (hi - (mid + 1)) + 2) + 1) * hprobe := by ring
            _ ≤ (Nat.log 2 d + 2) * hprobe := Nat.mul_le_mul_right hprobe hstep
    · have hr_eq : binarySearchGridAuxT (buildConfigTablesT cfg).ret totalP loadsL lb ε lo hi =
          ⟨lo, 1⟩ := by
        rw [binarySearchGridAuxT]; simp [hlt]
      dsimp only
      rw [hr_eq]
      have heq : lo = hi := by omega
      subst heq
      refine ⟨le_rfl, le_rfl, hhi_ok, hlo_bad, ?_⟩
      simpa using hprobe_pos

/-- Specification of `binarySearchGridT`: soundness, `(1 + ε/2)`-minimality against any feasible
time `T` with `lb ≤ T ≤ gridTime lb ε X`, and logarithmic-in-`X` time bound. -/
theorem binarySearchGridT_spec {m : ℕ} (cfg : MachineConfig m) (totalP : ℝ) (loadsL : Fin m → ℝ)
    {lb ε : ℝ} (hlb : 0 ≤ lb) (hε : 0 < ε) (X : ℕ) :
    let r := binarySearchGridT (buildConfigTablesT cfg).ret totalP loadsL lb ε X
    (∀ t, r.ret = some t →
      0 ≤ t ∧ totalP ≤ cfg.totalCapacity t ∧
      ∀ i : Fin m, loadsL i ≤ (cfg.machines i).capacity t) ∧
    (∀ T, lb ≤ T → T ≤ gridTime lb ε X →
      totalP ≤ cfg.totalCapacity T →
      (∀ i : Fin m, loadsL i ≤ (cfg.machines i).capacity T) →
      ∃ t, r.ret = some t ∧ t ≤ (1 + ε / 2) * T) ∧
    r.time ≤ (Nat.log 2 X + 4) *
      (∑ i : Fin m, (Nat.log 2 (cfg.machines i).segments.length + 6)) := by
  set hprobe := ∑ i : Fin m, (Nat.log 2 (cfg.machines i).segments.length + 6)
  have hprobe_ge : ∀ t,
      (checkFeasibleT (buildConfigTablesT cfg).ret totalP loadsL t).time ≤ hprobe :=
    fun t => checkFeasibleT_time_le cfg totalP loadsL t
  have hprobe_pos : 1 ≤ hprobe := by
    have hm_pos : 0 < m := cfg.m_pos
    have hle : 6 ≤ hprobe := by
      let i0 : Fin m := ⟨0, hm_pos⟩
      have h1 : 6 ≤ Nat.log 2 (cfg.machines i0).segments.length + 6 := by omega
      have h2 : Nat.log 2 (cfg.machines i0).segments.length + 6 ≤
          ∑ i : Fin m, (Nat.log 2 (cfg.machines i).segments.length + 6) :=
        Finset.single_le_sum (f := fun i => Nat.log 2 (cfg.machines i).segments.length + 6)
          (fun _ _ => Nat.zero_le _) (mem_univ i0)
      exact h1.trans h2
    omega
  have hchkX_time :
      (checkFeasibleT (buildConfigTablesT cfg).ret totalP loadsL (gridTime lb ε X)).time ≤ hprobe :=
    hprobe_ge _
  dsimp only [binarySearchGridT]
  cases hok : (checkFeasibleT (buildConfigTablesT cfg).ret totalP loadsL (gridTime lb ε X)).ret with
  | false =>
    have hX_bad : ¬ (totalP ≤ cfg.totalCapacity (gridTime lb ε X) ∧
        ∀ i : Fin m, loadsL i ≤ (cfg.machines i).capacity (gridTime lb ε X)) := by
      rw [← checkFeasibleT_ret cfg totalP loadsL (gridTime lb ε X)]
      simp [hok]
    simp only [TimeM.ret_bind, TimeM.time_bind, hok, Bool.false_eq_true, ↓reduceIte]
    refine ⟨(fun t ht => by cases ht), ?_, ?_⟩
    · intro T _ hTX hA hAi
      exfalso
      exact hX_bad ⟨hA.trans (cfg.totalCapacity_mono hTX),
        fun i => (hAi i).trans ((cfg.machines i).capacity_mono hTX)⟩
    · calc (checkFeasibleT (buildConfigTablesT cfg).ret totalP loadsL (gridTime lb ε X)).time + 1
          ≤ hprobe + hprobe := Nat.add_le_add hchkX_time hprobe_pos
        _ = 2 * hprobe := by ring
        _ ≤ (Nat.log 2 X + 4) * hprobe := Nat.mul_le_mul_right hprobe (by omega)
  | true =>
    have hX_ok := (checkFeasibleT_ret cfg totalP loadsL (gridTime lb ε X)).1 hok
    have haux := binarySearchGridAuxT_spec cfg totalP loadsL hlb (le_of_lt hε) hprobe
      hprobe_ge hprobe_pos 0 X (Nat.zero_le X) hX_ok (fun x hx => by omega)
    rcases haux with ⟨_, hxle, hxok, hxbad, hxtime⟩
    simp only [TimeM.ret_bind, TimeM.time_bind, hok, ↓reduceIte]
    set x := (binarySearchGridAuxT (buildConfigTablesT cfg).ret totalP loadsL lb ε 0 X).ret
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      have hteq : t = gridTime lb ε x := by simpa using ht.symm
      subst hteq
      exact ⟨gridTime_nonneg hlb (le_of_lt hε) x, hxok⟩
    · intro T hlbT _ hA hAi
      refine ⟨gridTime lb ε x, rfl, ?_⟩
      cases hx : x with
      | zero =>
        simp only [gridTime, pow_zero, mul_one]
        have hTnn : 0 ≤ T := hlb.trans hlbT
        nlinarith
      | succ k =>
        have hbadk := hxbad k (hx ▸ Nat.lt_succ_self k)
        have hlt : gridTime lb ε k < T := by
          by_contra hc
          push Not at hc
          exact hbadk ⟨hA.trans (cfg.totalCapacity_mono hc),
            fun i => (hAi i).trans ((cfg.machines i).capacity_mono hc)⟩
        have hpow : gridTime lb ε (k + 1) = (1 + ε / 2) * gridTime lb ε k := by
          unfold gridTime; rw [pow_succ]; ring
        rw [hpow]
        exact le_of_lt (mul_lt_mul_of_pos_left hlt (by linarith))
    · have haux_le : (binarySearchGridAuxT (buildConfigTablesT cfg).ret totalP loadsL lb ε 0 X).time
          ≤ (Nat.log 2 X + 2) * hprobe := by
        split_ifs at hxtime with hX0
        · rw [hX0] at hxtime ⊢
          calc _ ≤ 1 * hprobe := hxtime
            _ ≤ (Nat.log 2 0 + 2) * hprobe := Nat.mul_le_mul_right hprobe (by omega)
        · simpa [Nat.sub_zero] using hxtime
      calc (checkFeasibleT (buildConfigTablesT cfg).ret totalP loadsL (gridTime lb ε X)).time +
            ((binarySearchGridAuxT (buildConfigTablesT cfg).ret totalP loadsL lb ε 0 X).time + 1)
          ≤ hprobe + ((Nat.log 2 X + 2) * hprobe + hprobe) := by omega
        _ = (Nat.log 2 X + 4) * hprobe := by ring

/-- Pick the feasible `(assignment, t)` option with the smaller threshold `t`. -/
noncomputable def pickBestOption {m : ℕ} (a b : Option (List (ℕ × Fin m) × ℝ)) :
    Option (List (ℕ × Fin m) × ℝ) :=
  match a, b with
  | none, b => b
  | a, none => a
  | some (la, ta), some (lb, tb) => if ta ≤ tb then some (la, ta) else some (lb, tb)

/-- Fold over candidate machine choices `ms`, prepending `(jid, i)` to each branch's assignment
and keeping the feasible choice with minimal threshold `t`, in `TimeM ℕ`. -/
noncomputable def foldBestBranchT {m : ℕ} (jid : ℕ)
    (recFn : Fin m → TimeM ℕ (Option (List (ℕ × Fin m) × ℝ))) :
    List (Fin m) → TimeM ℕ (Option (List (ℕ × Fin m) × ℝ))
  | [] => ⟨none, 1⟩
  | i :: is => do
    let r ← recFn i
    let tail ← foldBestBranchT jid recFn is
    let r' := r.map fun (asgn, t) => ((jid, i) :: asgn, t)
    ⟨pickBestOption r' tail, 2⟩

/-- DFS over all `m ^ |JS|` assignments of `largeList`, incrementally updating machine loads
`curLoads` and calling `binarySearchGridT` at each leaf (`main.tex:217-224, 303-326`). -/
noncomputable def searchLargeAssignmentsDFST {m : ℕ} (tbls : Fin m → CapacityTable)
    (totalP lb ε : ℝ) (X : ℕ) :
    List (ℕ × ℝ) → (Fin m → ℝ) → TimeM ℕ (Option (List (ℕ × Fin m) × ℝ))
  | [], curLoads => do
    let ot ← binarySearchGridT tbls totalP curLoads lb ε X
    ⟨ot.map fun t => ([], t), 1⟩
  | (jid, pj) :: rest, curLoads =>
    foldBestBranchT jid
      (fun i => searchLargeAssignmentsDFST tbls totalP lb ε X rest
        (Function.update curLoads i (curLoads i + pj)))
      (List.finRange m)

/-- Compute the total processing time assigned to machine `i` by a list of `(jobId, machine)`
assignments paired with `largeList` `(jobId, procTime)`. -/
def largeListLoad {m : ℕ} : List (ℕ × ℝ) → List (ℕ × Fin m) → Fin m → ℝ
  | [], _, _ => 0
  | _, [], _ => 0
  | (_, pj) :: restJ, (_, mi) :: restA, i =>
    (if mi = i then pj else 0) + largeListLoad restJ restA i

/-- Empty-list unfolding identity for `largeListLoad`. -/
theorem largeListLoad_nil {m : ℕ} (i : Fin m) : largeListLoad [] [] i = 0 := by rfl

/-- Cons unfolding identity for `largeListLoad`. -/
theorem largeListLoad_cons {m : ℕ} (jid : ℕ) (pj : ℝ) (tlL : List (ℕ × ℝ))
    (aid : ℕ) (mi : Fin m) (tlA : List (ℕ × Fin m)) (i : Fin m) :
    largeListLoad ((jid, pj) :: tlL) ((aid, mi) :: tlA) i =
      (if mi = i then pj else 0) + largeListLoad tlL tlA i := by rfl

private theorem foldBestBranchT_time_le {m : ℕ} (jid : ℕ)
    (recFn : Fin m → TimeM ℕ (Option (List (ℕ × Fin m) × ℝ))) (B : ℕ)
    (hB : ∀ i, (recFn i).time ≤ B) (ms : List (Fin m)) :
    (foldBestBranchT jid recFn ms).time ≤ ms.length * B + 2 * ms.length + 1 := by
  induction ms with
  | nil => simp [foldBestBranchT]
  | cons i is ih =>
    simp only [foldBestBranchT, TimeM.time_bind, List.length_cons]
    have hi := hB i
    nlinarith

private theorem pickBestOption_spec {m : ℕ} {a b : Option (List (ℕ × Fin m) × ℝ)}
    {P : List (ℕ × Fin m) → ℝ → Prop}
    (ha : ∀ l t, a = some (l, t) → P l t)
    (hb : ∀ l t, b = some (l, t) → P l t) :
    (∀ l t, pickBestOption a b = some (l, t) → P l t) ∧
    (∀ la ta, a = some (la, ta) → ∃ l t, pickBestOption a b = some (l, t) ∧ t ≤ ta) ∧
    (∀ lb tb, b = some (lb, tb) → ∃ l t, pickBestOption a b = some (l, t) ∧ t ≤ tb) := by
  cases a with
  | none =>
    cases b with
    | none =>
      exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    | some pb =>
      refine ⟨hb, (fun _ _ h => by cases h), fun lb tb h => ?_⟩
      simp only [pickBestOption]
      exact ⟨lb, tb, h, le_rfl⟩
  | some pa =>
    cases b with
    | none =>
      refine ⟨ha, fun la ta h => ?_, (fun _ _ h => by cases h)⟩
      simp only [pickBestOption]
      exact ⟨la, ta, h, le_rfl⟩
    | some pb =>
      rcases pa with ⟨la, ta⟩
      rcases pb with ⟨lb, tb⟩
      simp only [pickBestOption]
      by_cases hle : ta ≤ tb
      · rw [ite_eq_left hle]
        refine ⟨fun l t h => ?_, fun l t h => ?_, fun l t h => ?_⟩
        · cases h; exact ha _ _ rfl
        · cases h; exact ⟨la, ta, rfl, le_rfl⟩
        · cases h; exact ⟨la, ta, rfl, hle⟩
      · rw [ite_eq_right hle]
        push Not at hle
        refine ⟨fun l t h => ?_, fun l t h => ?_, fun l t h => ?_⟩
        · cases h; exact hb _ _ rfl
        · cases h; exact ⟨lb, tb, rfl, le_of_lt hle⟩
        · cases h; exact ⟨lb, tb, rfl, le_rfl⟩

private theorem foldBestBranchT_spec {m : ℕ} (jid : ℕ)
    (recFn : Fin m → TimeM ℕ (Option (List (ℕ × Fin m) × ℝ)))
    (P : List (ℕ × Fin m) → ℝ → Prop)
    (ms : List (Fin m))
    (hrec : ∀ i ∈ ms, ∀ l t, (recFn i).ret = some (l, t) → P ((jid, i) :: l) t) :
    (∀ l t, (foldBestBranchT jid recFn ms).ret = some (l, t) → P l t) ∧
    (∀ i ∈ ms, ∀ li ti, (recFn i).ret = some (li, ti) →
      ∃ l t, (foldBestBranchT jid recFn ms).ret = some (l, t) ∧ t ≤ ti) := by
  induction ms with
  | nil =>
    exact ⟨fun _ _ h => by simp [foldBestBranchT] at h, fun _ hi => by cases hi⟩
  | cons i is ih =>
    simp only [foldBestBranchT, TimeM.ret_bind]
    have htail := ih (fun j hj => hrec j (by simp [hj]))
    have ha : ∀ l t, ((recFn i).ret.map fun (asgn, t) => ((jid, i) :: asgn, t)) = some (l, t) →
        P l t := by
      intro l t h
      cases hr : (recFn i).ret with
      | none => simp [hr] at h
      | some p =>
        rcases p with ⟨l0, t0⟩
        simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact hrec i (by simp) l0 t0 hr
    have hp := pickBestOption_spec ha htail.1
    refine ⟨hp.1, fun j hj lj tj hlj => ?_⟩
    rcases List.mem_cons.1 hj with rfl | hj'
    · exact hp.2.1 ((jid, j) :: lj) tj (by simp [hlj])
    · obtain ⟨l', t', hl', ht'⟩ := htail.2 j hj' lj tj hlj
      obtain ⟨l, t, hlt, htt⟩ := hp.2.2 l' t' hl'
      exact ⟨l, t, hlt, htt.trans ht'⟩

/-- Full specification of Step 2 DFS (`searchLargeAssignmentsDFST`):
1. Every returned `(asgn, t)` preserves job IDs 1:1 with `largeList`, has `0 ≤ t`, and satisfies
   (a) `totalP ≤ A(t)` and (b) `∀ i, curLoads i + largeListLoad largeList asgn i ≤ A_i(t)`.
2. For any candidate assignment `σ : ℕ → Fin m` and any time `T ∈ [lb, gridTime lb ε X]` feasible
   for `curLoads + load(σ)`, DFS returns `some (asgn, t)` with `t ≤ (1 + ε/2) * T`.
3. Time bound: at most `(B + 5) * m ^ largeList.length` for `m ≥ 2` (and `B + 3 * largeList.length`
   for `m = 1`), where `B = (Nat.log 2 X + 4) * (∑ i, (Nat.log 2 k_i + 6)) + 1`. -/
theorem searchLargeAssignmentsDFST_spec {m : ℕ} (cfg : MachineConfig m) (totalP : ℝ)
    {lb ε : ℝ} (hlb : 0 ≤ lb) (hε : 0 < ε) (X : ℕ)
    (largeList : List (ℕ × ℝ)) (curLoads : Fin m → ℝ) :
    let B := (Nat.log 2 X + 4) * (∑ i : Fin m, (Nat.log 2 (cfg.machines i).segments.length + 6)) + 1
    let r := searchLargeAssignmentsDFST (buildConfigTablesT cfg).ret
      totalP lb ε X largeList curLoads
    (∀ asgn t, r.ret = some (asgn, t) →
      asgn.map Prod.fst = largeList.map Prod.fst ∧
      0 ≤ t ∧ totalP ≤ cfg.totalCapacity t ∧
      ∀ i : Fin m, curLoads i + largeListLoad largeList asgn i ≤ (cfg.machines i).capacity t) ∧
    (∀ (σ : ℕ → Fin m) (T : ℝ), lb ≤ T → T ≤ gridTime lb ε X →
      totalP ≤ cfg.totalCapacity T →
      (∀ i : Fin m,
        curLoads i + largeListLoad largeList (largeList.map fun x => (x.1, σ x.1)) i ≤
          (cfg.machines i).capacity T) →
      ∃ asgn t, r.ret = some (asgn, t) ∧ t ≤ (1 + ε / 2) * T) ∧
    (if m = 1 then r.time ≤ B + 3 * largeList.length
     else r.time ≤ (B + 5) * m ^ largeList.length - 5) := by
  set B := (Nat.log 2 X + 4) * (∑ i : Fin m, (Nat.log 2 (cfg.machines i).segments.length + 6)) + 1
  induction largeList generalizing curLoads with
  | nil =>
    have hbs := binarySearchGridT_spec cfg totalP curLoads hlb hε X
    rcases hbs with ⟨hsound, hopt, htime⟩
    simp only [searchLargeAssignmentsDFST, TimeM.ret_bind, TimeM.time_bind, List.length_nil]
    refine ⟨?_, ?_, ?_⟩
    · intro asgn t h
      cases hret : (binarySearchGridT (buildConfigTablesT cfg).ret totalP curLoads lb ε X).ret with
      | none => simp [hret] at h
      | some t0 =>
        simp only [hret, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rcases hsound t0 hret with ⟨ht0, hA, hAi⟩
        exact ⟨rfl, ht0, hA, fun i => by simpa [largeListLoad] using hAi i⟩
    · intro σ T hlbT hTX hA hAi
      obtain ⟨t, ht, htle⟩ := hopt T hlbT hTX hA (fun i => by simpa [largeListLoad] using hAi i)
      exact ⟨[], t, by simp [ht], htle⟩
    · split_ifs <;> simp only [pow_zero, mul_one, B] <;> omega
  | cons hd rest ih =>
    rcases hd with ⟨jid, pj⟩
    simp only [searchLargeAssignmentsDFST, List.length_cons]
    let recFn := fun i : Fin m =>
      searchLargeAssignmentsDFST (buildConfigTablesT cfg).ret totalP lb ε X rest
        (Function.update curLoads i (curLoads i + pj))
    let P : List (ℕ × Fin m) → ℝ → Prop := fun asgn t =>
      asgn.map Prod.fst = ((jid, pj) :: rest).map Prod.fst ∧
      0 ≤ t ∧ totalP ≤ cfg.totalCapacity t ∧
      ∀ i : Fin m, curLoads i + largeListLoad ((jid, pj) :: rest) asgn i ≤
        (cfg.machines i).capacity t
    have hrec_P : ∀ i ∈ List.finRange m, ∀ l t, (recFn i).ret = some (l, t) →
        P ((jid, i) :: l) t := by
      intro i _ l t hlt
      rcases (ih (Function.update curLoads i (curLoads i + pj))).1 l t hlt with
        ⟨hids, ht0, hA, hAi⟩
      refine ⟨by simp [hids], ht0, hA, fun k => ?_⟩
      have hk := hAi k
      simp only [largeListLoad]
      by_cases hki : i = k
      · subst hki
        simp only [Function.update_self, ↓reduceIte] at hk ⊢
        linarith
      · simp only [Function.update_of_ne (Ne.symm hki), hki, ↓reduceIte, zero_add] at hk ⊢
        exact hk
    have hfold := foldBestBranchT_spec jid recFn P (List.finRange m) hrec_P
    refine ⟨hfold.1, ?_, ?_⟩
    · intro σ T hlbT hTX hA hAi
      let i0 := σ jid
      have hAi' : ∀ k : Fin m,
          Function.update curLoads i0 (curLoads i0 + pj) k +
            largeListLoad rest (rest.map fun x => (x.1, σ x.1)) k ≤
          (cfg.machines k).capacity T := by
        intro k
        have hk := hAi k
        simp only [List.map_cons, largeListLoad] at hk
        by_cases hki : i0 = k
        · subst hki
          simp only [Function.update_self, i0, ↓reduceIte] at hk ⊢
          linarith
        · have hki' : σ jid ≠ k := hki
          simp only [Function.update_of_ne (Ne.symm hki), hki', ↓reduceIte, zero_add] at hk ⊢
          exact hk
      obtain ⟨l0, t0, hl0, ht0⟩ :=
        (ih (Function.update curLoads i0 (curLoads i0 + pj))).2.1 σ T hlbT hTX hA hAi'
      obtain ⟨asgn, t, hasgn, htle⟩ := hfold.2 i0 (List.mem_finRange i0) l0 t0 hl0
      exact ⟨asgn, t, hasgn, htle.trans ht0⟩
    · by_cases hm1 : m = 1
      · rw [ite_eq_left hm1]
        have hrec_time : ∀ i : Fin m, (recFn i).time ≤ B + 3 * rest.length := by
          intro i
          have ht := (ih (Function.update curLoads i (curLoads i + pj))).2.2
          rwa [ite_eq_left hm1] at ht
        have hft := foldBestBranchT_time_le jid recFn (B + 3 * rest.length) hrec_time
          (List.finRange m)
        rw [List.length_finRange] at hft
        have hrhs : m * (B + 3 * rest.length) + 2 * m + 1 = B + 3 * (rest.length + 1) := by
          rw [hm1]; ring
        exact hft.trans_eq hrhs
      · rw [ite_eq_right hm1]
        have hm2 : 2 ≤ m := by have := cfg.m_pos; omega
        have hrec_time : ∀ i : Fin m, (recFn i).time ≤ (B + 5) * m ^ rest.length - 5 := by
          intro i
          have ht := (ih (Function.update curLoads i (curLoads i + pj))).2.2
          rwa [ite_eq_right hm1] at ht
        have hft := foldBestBranchT_time_le jid recFn ((B + 5) * m ^ rest.length - 5) hrec_time
          (List.finRange m)
        rw [List.length_finRange] at hft
        have hpow_ge : 5 ≤ (B + 5) * m ^ rest.length := by
          have : 1 ≤ m ^ rest.length := Nat.one_le_pow _ _ cfg.m_pos
          nlinarith
        have hmul_sub : m * ((B + 5) * m ^ rest.length - 5) + 2 * m + 1 ≤
            (B + 5) * m ^ (rest.length + 1) - 5 := by
          have h1 : m * ((B + 5) * m ^ rest.length - 5) =
              m * ((B + 5) * m ^ rest.length) - 5 * m := by
            rw [Nat.mul_sub_left_distrib]
            ring_nf
          have h2 : m * ((B + 5) * m ^ rest.length) = (B + 5) * m ^ (rest.length + 1) := by
            rw [pow_succ]; ring
          rw [h1, h2]
          have hge5m : 5 * m ≤ (B + 5) * m ^ (rest.length + 1) := by
            have : m ≤ m ^ (rest.length + 1) := by
              rw [pow_succ]; exact Nat.le_mul_of_pos_left m (Nat.one_le_pow _ _ cfg.m_pos)
            nlinarith
          omega
        exact hft.trans hmul_sub

/-! ### Running-time benchmark `t_1(m, m_1, ñ, ε, e_0)` (`main.tex:286`) -/

/-- Explicit running-time expression matching Equation (3) (`main.tex:286`):
`m^(36 m² / (ε e₀ m₁) log₂(2m / (ε e₀ m₁))) * (log₂(3/ε log(m/e₀) + 4) + 4) * ∑(log₂(k_i + 2) + 6)`.
The `+ 2` / `+ 4` / `2 * m` guards keep every logarithm strictly positive across the full domain
`m ≥ 1, 1 ≤ m₁ ≤ m, 0 < e₀ ≤ 1, 0 < ε < 1, k_i ≥ 0`. -/
noncomputable def t1Bound (m m₁ : ℕ) (k : Fin m → ℕ) (ε e₀ : ℝ) : ℝ :=
  (m : ℝ) ^ (36 * (m : ℝ) ^ 2 / (ε * e₀ * (m₁ : ℝ)) *
      Real.logb 2 (2 * (m : ℝ) / (ε * e₀ * (m₁ : ℝ)))) *
    (Real.logb 2 (3 / ε * Real.log ((m : ℝ) / e₀) + 4) + 4) *
    (∑ i : Fin m, (Real.logb 2 ((k i : ℝ) + 2) + 6))

/-- Unfolding identity for `t1Bound`. -/
theorem t1Bound_eq (m m₁ : ℕ) (k : Fin m → ℕ) (ε e₀ : ℝ) :
    t1Bound m m₁ k ε e₀ =
      (m : ℝ) ^ (36 * (m : ℝ) ^ 2 / (ε * e₀ * (m₁ : ℝ)) *
          Real.logb 2 (2 * (m : ℝ) / (ε * e₀ * (m₁ : ℝ)))) *
        (Real.logb 2 (3 / ε * Real.log ((m : ℝ) / e₀) + 4) + 4) *
        (∑ i : Fin m, (Real.logb 2 ((k i : ℝ) + 2) + 6)) := by rfl

/-- Auxiliary bound `Nat.log 2 k ≤ Real.logb 2 (k + 2)` for every `k : ℕ`. -/
theorem natLog2_le_realLogb2_add_two (k : ℕ) :
    (Nat.log 2 k : ℝ) ≤ Real.logb 2 ((k : ℝ) + 2) := by
  by_cases hk : k = 0
  · subst hk
    simp only [Nat.log_zero_right, Nat.cast_zero, zero_add]
    rw [Real.logb_self_eq_one (by norm_num)]
    norm_num
  · have hpow : (2 : ℝ) ^ (Nat.log 2 k : ℝ) ≤ (k : ℝ) + 2 := by
      rw [Real.rpow_natCast]
      have h1 : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 hk
      have h1R : (2 : ℝ) ^ Nat.log 2 k ≤ (k : ℝ) := by exact_mod_cast h1
      linarith
    exact (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).2 hpow

/-- Auxiliary bound: Step 2 DFS time for `largeList.length ≤ N₀ * (γ₀ + 1)` is bounded by
`7 * t1Bound + 3 * r` (`main.tex:303-326`). -/
theorem step2_time_le_t1Bound {m : ℕ} (cfg : MachineConfig m) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {r : ℕ} (hr_card : r ≤ nZero m cfg.m₁ cfg.e₀ ε * (gammaZero m cfg.m₁ cfg.e₀ ε + 1))
    {time : ℕ}
    (htime :
      let B := (Nat.log 2 (gridMax m cfg.e₀ ε) + 4) *
          (∑ i : Fin m, (Nat.log 2 (cfg.machines i).segments.length + 6)) + 1
      if m = 1 then time ≤ B + 3 * r else time ≤ (B + 5) * m ^ r - 5) :
    (time : ℝ) ≤
      7 * t1Bound m cfg.m₁ (fun i => (cfg.machines i).segments.length) ε cfg.e₀ + 3 * (r : ℝ) := by
  set k : Fin m → ℕ := fun i => (cfg.machines i).segments.length
  set X := gridMax m cfg.e₀ ε
  set S_k : ℕ := ∑ i : Fin m, (Nat.log 2 (k i) + 6)
  set S_kR : ℝ := ∑ i : Fin m, (Real.logb 2 ((k i : ℝ) + 2) + 6)
  set L_X : ℝ := Real.logb 2 (3 / ε * Real.log ((m : ℝ) / cfg.e₀) + 4) + 4
  have hm_pos : 0 < m := cfg.m_pos
  have hSk_le : (S_k : ℝ) ≤ S_kR := by
    dsimp only [S_k, S_kR]
    push_cast
    exact Finset.sum_le_sum fun i _ => by gcongr; exact natLog2_le_realLogb2_add_two (k i)
  have hSkR_ge : (6 : ℝ) ≤ S_kR := by
    let i0 : Fin m := ⟨0, hm_pos⟩
    have hlog_nn : ∀ i : Fin m, 0 ≤ Real.logb 2 ((k i : ℝ) + 2) := fun i =>
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (k i)])
    have hterm : (6 : ℝ) ≤ Real.logb 2 ((k i0 : ℝ) + 2) + 6 := by linarith [hlog_nn i0]
    have hsum : Real.logb 2 ((k i0 : ℝ) + 2) + 6 ≤
        ∑ i : Fin m, (Real.logb 2 ((k i : ℝ) + 2) + 6) :=
      Finset.single_le_sum (f := fun i => Real.logb 2 ((k i : ℝ) + 2) + 6)
        (fun i _ => by linarith [hlog_nn i]) (mem_univ i0)
    exact hterm.trans hsum
  have hLX_le : ((Nat.log 2 X + 4 : ℕ) : ℝ) ≤ L_X := by
    have h1 := natLog2_le_realLogb2_add_two X
    have hX := gridMax_le hm_pos cfg.e₀_pos cfg.e₀_le_one hε hε1
    have h2 : Real.logb 2 ((X : ℝ) + 2) ≤ Real.logb 2 (3 / ε * Real.log ((m : ℝ) / cfg.e₀) + 4) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    dsimp only [L_X]
    push_cast
    linarith
  have hLX_ge : (4 : ℝ) ≤ L_X := by
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have hme_ge1 : (1 : ℝ) ≤ (m : ℝ) / cfg.e₀ := by
      rw [one_le_div cfg.e₀_pos]; linarith [cfg.e₀_le_one]
    have hlog_nn : 0 ≤ Real.log ((m : ℝ) / cfg.e₀) := Real.log_nonneg hme_ge1
    have hge1 : (1 : ℝ) ≤ 3 / ε * Real.log ((m : ℝ) / cfg.e₀) + 4 := by
      have : 0 ≤ 3 / ε * Real.log ((m : ℝ) / cfg.e₀) := by positivity
      linarith
    have hlog2_nn : 0 ≤ Real.logb 2 (3 / ε * Real.log ((m : ℝ) / cfg.e₀) + 4) :=
      Real.logb_nonneg (by norm_num) hge1
    dsimp only [L_X]
    linarith
  have hB_le : (((Nat.log 2 X + 4) * S_k + 1 : ℕ) : ℝ) + 5 ≤ 2 * (L_X * S_kR) := by
    have hprod : ((Nat.log 2 X + 4 : ℕ) : ℝ) * (S_k : ℝ) ≤ L_X * S_kR :=
      mul_le_mul hLX_le hSk_le (Nat.cast_nonneg _) (by linarith)
    have h6 : (6 : ℝ) ≤ L_X * S_kR := by nlinarith
    push_cast at hprod ⊢
    linarith
  have hpow_le : ((m : ℝ) ^ r) ≤
      (m : ℝ) ^ (36 * (m : ℝ) ^ 2 / (ε * cfg.e₀ * (cfg.m₁ : ℝ)) *
        Real.logb 2 (2 * (m : ℝ) / (ε * cfg.e₀ * (cfg.m₁ : ℝ)))) := by
    rw [← Real.rpow_natCast]
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    refine Real.rpow_le_rpow_of_exponent_le hm_ge1 ?_
    have hrR : (r : ℝ) ≤
        (nZero m cfg.m₁ cfg.e₀ ε : ℝ) * ((gammaZero m cfg.m₁ cfg.e₀ ε : ℝ) + 1) := by
      exact_mod_cast hr_card
    exact hrR.trans (nZero_mul_gammaZero_add_one_le cfg.m₁_pos cfg.m₁_le
      cfg.e₀_pos cfg.e₀_le_one hε hε1)
  have ht1_eq : t1Bound m cfg.m₁ k ε cfg.e₀ =
      (m : ℝ) ^ (36 * (m : ℝ) ^ 2 / (ε * cfg.e₀ * (cfg.m₁ : ℝ)) *
        Real.logb 2 (2 * (m : ℝ) / (ε * cfg.e₀ * (cfg.m₁ : ℝ)))) * L_X * S_kR := rfl
  have hpow_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ r := by
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    exact one_le_pow₀ hm_ge1
  by_cases hm1 : m = 1
  · rw [ite_eq_left hm1] at htime
    have htimeR : (time : ℝ) ≤ (((Nat.log 2 X + 4) * S_k + 1 : ℕ) : ℝ) + 3 * (r : ℝ) := by
      exact_mod_cast htime
    have ht1_ge : L_X * S_kR ≤ t1Bound m cfg.m₁ k ε cfg.e₀ := by
      rw [ht1_eq, mul_assoc]
      have h1 : (1 : ℝ) ≤ (m : ℝ) ^ (36 * (m : ℝ) ^ 2 / (ε * cfg.e₀ * (cfg.m₁ : ℝ)) *
          Real.logb 2 (2 * (m : ℝ) / (ε * cfg.e₀ * (cfg.m₁ : ℝ)))) := hpow_ge1.trans hpow_le
      nlinarith
    linarith
  · rw [ite_eq_right hm1] at htime
    have htime' : time ≤ (((Nat.log 2 X + 4) * S_k + 1) + 5) * m ^ r :=
      htime.trans (Nat.sub_le _ _)
    have htimeR : (time : ℝ) ≤
        ((((Nat.log 2 X + 4) * S_k + 1 : ℕ) : ℝ) + 5) * (m : ℝ) ^ r := by
      exact_mod_cast htime'
    have hmul : ((((Nat.log 2 X + 4) * S_k + 1 : ℕ) : ℝ) + 5) * (m : ℝ) ^ r ≤
        2 * t1Bound m cfg.m₁ k ε cfg.e₀ := by
      rw [ht1_eq]
      have h1 := mul_le_mul hB_le hpow_le (by positivity) (by nlinarith)
      linarith
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
    have ht1_nn : 0 ≤ t1Bound m cfg.m₁ k ε cfg.e₀ := by
      rw [ht1_eq]; have : 0 ≤ (m : ℝ) ^ r := by positivity
      have := this.trans hpow_le
      nlinarith
    linarith

/-- Linear upper bound on `t1Bound` in terms of `totalIntervals` when `m, m₁, e₀, ε` are fixed
(`main.tex:295, 343`): `∑_i (log₂(k_i + 2) + 6) ≤ totalIntervals + 7 * m`. -/
theorem sum_logb_le_totalIntervals {m : ℕ} (cfg : MachineConfig m) :
    ∑ i : Fin m, (Real.logb 2 ((cfg.machines i).segments.length + 2 : ℝ) + 6) ≤
      (cfg.totalIntervals : ℝ) + 7 * (m : ℝ) := by
  have hterm : ∀ i : Fin m,
      Real.logb 2 (((cfg.machines i).segments.length : ℝ) + 2) + 6 ≤
        ((cfg.machines i).segments.length : ℝ) + 7 := by
    intro i
    have hk : (0 : ℝ) ≤ ((cfg.machines i).segments.length : ℝ) := Nat.cast_nonneg _
    have hlog : Real.logb 2 (((cfg.machines i).segments.length : ℝ) + 2) ≤
        ((cfg.machines i).segments.length : ℝ) + 1 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
      have hnat : (cfg.machines i).segments.length + 2 ≤
          2 ^ ((cfg.machines i).segments.length + 1) := by
        induction (cfg.machines i).segments.length with
        | zero => decide
        | succ k ihk =>
          rw [pow_succ]
          have : 2 ^ (k + 1) ≥ 2 := by
            have := Nat.one_le_pow k 2 (by decide)
            rw [pow_succ]; omega
          omega
      have hnatR : (((cfg.machines i).segments.length : ℝ) + 2) ≤
          (2 : ℝ) ^ ((cfg.machines i).segments.length + 1 : ℕ) := by
        exact_mod_cast hnat
      rwa [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one] at hnatR
    linarith
  calc ∑ i : Fin m, (Real.logb 2 (((cfg.machines i).segments.length : ℝ) + 2) + 6)
      ≤ ∑ i : Fin m, (((cfg.machines i).segments.length : ℝ) + 7) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (cfg.totalIntervals : ℝ) + 7 * (m : ℝ) := by
        rw [cfg.totalIntervals_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sum]
        ring

end Papers.arxiv_2204_01970
