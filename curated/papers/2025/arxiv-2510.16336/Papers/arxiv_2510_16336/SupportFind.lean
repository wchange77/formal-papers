module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pachara Sawettamalya, Huacheng Yu, "A
   (Very) Nearly Optimal Sketch for $k$-Edge Connectivity Certificates", arXiv:2510.16336,
   https://arxiv.org/abs/2510.16336. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Finset.Density
public import CslibFrontier.Probability.KWiseIndependent
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2510_16336.Defs
public import Papers.arxiv_2510_16336.SparseRecovery
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.KWiseIndependent.Concentration
import CslibFrontier.Probability.KWiseIndependent.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The `SupportFind` Dynamic Sketching Subroutine (Section 2, Lemma 2.2)

Formalizes the `SupportFind(k, n, m, δ)` linear sketching algorithm and proves **Lemma 2.2**
(`lem:find_support`, `main.tex:213-282`) under standard Lean axioms, without black-box
assumptions:

* **Bounded-independence geometric subsampling** (`main.tex:240-252`): we use the `2 * d`-wise
  independent polynomial hash family (`Cslib.Probability.isKWiseIndependentHash_polynomialHash`)
  over `ZMod q` (for a Bertrand prime `q ∈ (2^B, 2^(B+1)]` with `B = ⌈log₂(max m 2)⌉ + 2`),
  partitioning `ZMod q` into `B + 1` buckets `geoLevel B` of exact sizes `2^(B - j)` for
  `1 ≤ j ≤ B - 1`, `2` for `j = B`, and `q - 2^B` for `j = 0`.
* **Linear per-vector sketch** (`sfEncode`, `sfUpdate`): each vector `x_i ∈ ℤ^m` is sketched by
  maintaining `(32 * t)`-sparse Vandermonde sketches (`vandermondeSketch`) at each of the `B + 1`
  levels over `ZMod p` (for a Bertrand prime `p > max m M`), using `O(t * log^2 m)` bits per
  vector and `O(t * log m)` bits for the shared hash seed.
* **Top-down query decoder** (`sfQuery`, `main.tex:255-263`): sums `sk_S = ∑ i ∈ S, sk i`,
  runs `(32 * t)`-sparse recovery from level `B` down to `0`, returns `k` support coordinates from
  the first level with `‖a_j‖₀ ≥ t`, or falls back to `∑ j, a_j`.
* **Concentration analysis** (`sfQuery_error_le`, `main.tex:265-278`):
  - If `‖x_S‖₀ < 8 * t`, every level is `(32 * t)`-sparse and recovery succeeds deterministically.
  - If `‖x_S‖₀ ≥ 8 * t`, there exists `1 ≤ j* ≤ B - 1` with `2 * t ≤ μ_{j*} < 4 * t`; the lower
    tail `‖x^{(j*)}‖₀ ≤ t` and the combined upper tail `∑_{j ≥ j*} ‖x^{(j)}‖₀ ≥ 32 * t` (mean
    `2 * μ_{j*} ∈ [4 * t, 8 * t)`) are each bounded by `2 * (1 / 2)^d` via
    `Cslib.Probability.dens_abs_sum_sub_expect_le` (Schmidt–Siegel–Srinivasan), giving failure
    probability at most `4 * (1 / 2)^d ≤ δ`.
* **Non-adaptive union bound** (`sfQuery_nonadaptive_union_bound`, `main.tex:223`) and
  **asymptotic bit-space bounds** (`lemma_find_support_space`, `lemma_find_support`).
-/

public section

namespace Papers.arxiv_2510_16336

open Cslib.Probability Finset Fintype
open scoped BigOperators

/-! ### Deterministic subset truncation -/

/-- Deterministically select `min k s.card` elements from a finite set `s : Finset (Fin m)`. -/
def takeFinset {m : ℕ} (k : ℕ) (s : Finset (Fin m)) : Finset (Fin m) :=
  ((s.sort (· ≤ ·)).take k).toFinset

/-- `takeFinset k s` is always a subset of `s`. -/
theorem takeFinset_subset {m : ℕ} (k : ℕ) (s : Finset (Fin m)) :
    takeFinset k s ⊆ s := by
  intro x hx
  have hmem := List.mem_of_mem_take (List.mem_toFinset.mp hx)
  exact (Finset.mem_sort (· ≤ ·)).mp hmem

/-- `takeFinset k s` has cardinality `min k s.card`. -/
theorem card_takeFinset {m : ℕ} (k : ℕ) (s : Finset (Fin m)) :
    (takeFinset k s).card = min k s.card := by
  unfold takeFinset
  have hnodup : ((s.sort (· ≤ ·)).take k).Nodup :=
    (Finset.sort_nodup s (· ≤ ·)).take
  rw [List.toFinset_card_of_nodup hnodup, List.length_take, Finset.length_sort]

/-! ### Concrete `SupportFind` parameters -/

/-- Sparsity / independence parameter `t = max k (12 * (⌈log₂(1 / δ)⌉ + 3))` (`main.tex:214`). -/
noncomputable def sfParam (k : ℕ) (δ : ℝ) : ℕ :=
  max k (12 * (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 3))

/-- Half-independence moment degree `d = sfParam k δ / 12`. -/
noncomputable def sfDegree (k : ℕ) (δ : ℝ) : ℕ :=
  sfParam k δ / 12

/-- Number of geometric subsampling levels `B = ⌈log₂(max m 2)⌉ + 2` (`main.tex:240`). -/
def sfLevels (m : ℕ) : ℕ :=
  Nat.clog 2 (max m 2) + 2

/-- Prime modulus `q ∈ (2^B, 2^(B+1)]` for the `2 * d`-wise independent polynomial hash family. -/
noncomputable def sfHashPrime (m : ℕ) : ℕ :=
  choosePrime (2 ^ sfLevels m)

/-- Prime modulus `p ∈ (max m M, 2 * max m M]` for Vandermonde sparse recovery. -/
noncomputable def sfFieldPrime (m M : ℕ) : ℕ :=
  choosePrime (max m M)

/-- `sfParam k δ ≥ k`. -/
theorem le_sfParam (k : ℕ) (δ : ℝ) : k ≤ sfParam k δ :=
  le_max_left _ _

/-- `sfDegree k δ ≥ 3`. -/
theorem three_le_sfDegree (k : ℕ) (δ : ℝ) : 3 ≤ sfDegree k δ := by
  unfold sfDegree sfParam
  have h : 12 * (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 3) ≤
      max k (12 * (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 3)) := le_max_right _ _
  omega

/-- `12 * sfDegree k δ ≤ sfParam k δ`. -/
theorem twelve_mul_sfDegree_le (k : ℕ) (δ : ℝ) : 12 * sfDegree k δ ≤ sfParam k δ := by
  unfold sfDegree
  omega

/-- `3 ≤ sfLevels m` for every `m`. -/
theorem three_le_sfLevels (m : ℕ) : 3 ≤ sfLevels m := by
  unfold sfLevels
  have h1 : 1 ≤ Nat.clog 2 (max m 2) := Nat.clog_pos (by decide) (by omega)
  omega

/-- `4 * m ≤ 2 ^ sfLevels m`. -/
theorem four_mul_le_two_pow_sfLevels (m : ℕ) : 4 * m ≤ 2 ^ sfLevels m := by
  unfold sfLevels
  rw [pow_add]
  have h1 : max m 2 ≤ 2 ^ Nat.clog 2 (max m 2) := Nat.le_pow_clog (by decide) _
  have hm : m ≤ max m 2 := le_max_left _ _
  norm_num
  omega

/-- `2 ^ sfLevels m < 8 * max m 2`. -/
theorem two_pow_sfLevels_lt (m : ℕ) : 2 ^ sfLevels m < 8 * max m 2 := by
  unfold sfLevels
  have hpos : 1 < max m 2 := by omega
  have hclog : 1 ≤ Nat.clog 2 (max m 2) := Nat.clog_pos (by decide) hpos
  have hpred : 2 ^ (Nat.clog 2 (max m 2) - 1) < max m 2 :=
    Nat.pow_pred_clog_lt_self 2 hpos
  have hpow : 2 ^ (Nat.clog 2 (max m 2) + 2) = 8 * 2 ^ (Nat.clog 2 (max m 2) - 1) := by
    have : Nat.clog 2 (max m 2) + 2 = (Nat.clog 2 (max m 2) - 1) + 3 := by omega
    rw [this, pow_add]
    ring
  rw [hpow]
  omega

/-- `sfHashPrime m` is prime. -/
theorem sfHashPrime_prime (m : ℕ) : (sfHashPrime m).Prime :=
  choosePrime_prime _

instance instNeZeroSfHashPrime (m : ℕ) : NeZero (sfHashPrime m) :=
  ⟨(sfHashPrime_prime m).ne_zero⟩

/-- `sfFieldPrime m M` is prime. -/
theorem sfFieldPrime_prime (m M : ℕ) : (sfFieldPrime m M).Prime :=
  choosePrime_prime _

instance instNeZeroSfFieldPrime (m M : ℕ) : NeZero (sfFieldPrime m M) :=
  ⟨(sfFieldPrime_prime m M).ne_zero⟩

/-- `2 ^ sfLevels m < sfHashPrime m`. -/
theorem two_pow_sfLevels_lt_sfHashPrime (m : ℕ) : 2 ^ sfLevels m < sfHashPrime m :=
  lt_choosePrime _

/-- `sfHashPrime m ≤ 2 ^ (sfLevels m + 1)`. -/
theorem sfHashPrime_le_two_pow_succ (m : ℕ) : sfHashPrime m ≤ 2 ^ (sfLevels m + 1) := by
  have h1 : 1 ≤ 2 ^ sfLevels m := Nat.one_le_two_pow
  have h2 := choosePrime_le_two_mul h1
  rw [pow_succ']
  exact h2

/-- `m < sfHashPrime m`. -/
theorem lt_sfHashPrime (m : ℕ) : m < sfHashPrime m := by
  have h1 := four_mul_le_two_pow_sfLevels m
  have h2 := two_pow_sfLevels_lt_sfHashPrime m
  omega

/-- `m < sfFieldPrime m M` and `M < sfFieldPrime m M`. -/
theorem max_lt_sfFieldPrime (m M : ℕ) : max m M < sfFieldPrime m M :=
  lt_choosePrime _

/-- Upper bound `4 * (1 / 2) ^ sfDegree k δ ≤ δ` for `0 < δ`. -/
theorem four_mul_half_pow_sfDegree_le (k : ℕ) {δ : ℝ} (hδ0 : 0 < δ) :
    4 * ((1 : ℝ) / 2) ^ sfDegree k δ ≤ δ := by
  have hd : Nat.ceil (Real.log (1 / δ) / Real.log 2) + 3 ≤ sfDegree k δ := by
    unfold sfDegree sfParam
    have h := le_max_right k (12 * (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 3))
    omega
  set c : ℕ := Nat.ceil (Real.log (1 / δ) / Real.log 2)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hceil : Real.log (1 / δ) / Real.log 2 ≤ (c : ℝ) := Nat.le_ceil _
  have hlog_le : Real.log (1 / δ) ≤ (c : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog2).mp hceil
  have hinv_le : 1 / δ ≤ (2 : ℝ) ^ c := by
    have h1 : Real.exp (Real.log (1 / δ)) ≤ Real.exp (Real.log 2 * (c : ℝ)) := by
      rw [mul_comm]; exact Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (by positivity), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_natCast] at h1
    exact h1
  have hpow_le : ((1 : ℝ) / 2) ^ sfDegree k δ ≤ ((1 : ℝ) / 2) ^ (c + 3) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hd
  calc 4 * ((1 : ℝ) / 2) ^ sfDegree k δ
      ≤ 4 * ((1 : ℝ) / 2) ^ (c + 3) := by gcongr
    _ = ((1 : ℝ) / 2) * (1 / (2 : ℝ) ^ c) := by rw [pow_add, one_div, inv_pow, one_div]; ring
    _ ≤ 1 * (1 / (2 : ℝ) ^ c) := by gcongr; norm_num
    _ = 1 / (2 : ℝ) ^ c := one_mul _
    _ ≤ 1 / (1 / δ) := one_div_le_one_div_of_le (by positivity) hinv_le
    _ = δ := one_div_one_div δ

/-- `sfParam k δ ≤ 72 * max (k : ℝ) (Real.log (1 / δ))` for `1 ≤ k` and `0 < δ < 1`. -/
theorem sfParam_le_mul_max {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (sfParam k δ : ℝ) ≤ 72 * max (k : ℝ) (Real.log (1 / δ)) := by
  set M : ℝ := max (k : ℝ) (Real.log (1 / δ))
  have hkM : (k : ℝ) ≤ M := le_max_left _ _
  have h1M : (1 : ℝ) ≤ M := (by exact_mod_cast hk : (1 : ℝ) ≤ k).trans hkM
  have hlogM : Real.log (1 / δ) ≤ M := le_max_right _ _
  have hlog_nonneg : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; exact hδ1.le)
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hdiv : Real.log (1 / δ) / Real.log 2 ≤ 2 * Real.log (1 / δ) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hceil : (Nat.ceil (Real.log (1 / δ) / Real.log 2) : ℝ) <
      Real.log (1 / δ) / Real.log 2 + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hlog_nonneg (by linarith))
  unfold sfParam
  rw [Nat.cast_max]
  refine max_le (by linarith) ?_
  push_cast
  linarith

/-! ### Geometric level partition of `ZMod q` (`main.tex:240, 252`) -/

/-- Assign a residue `y : ℕ` to a geometric bucket in `Fin (B + 1)`:
* `0` if `y ≥ 2^B`,
* `B` if `y < 2`,
* `B - Nat.log 2 y ∈ {1, ..., B - 1}` if `2 ≤ y < 2^B`. -/
def geoLevel (B : ℕ) (y : ℕ) : Fin (B + 1) :=
  if h1 : 2 ^ B ≤ y then ⟨0, Nat.zero_lt_succ B⟩
  else if h2 : y < 2 then ⟨B, Nat.lt_succ_self B⟩
  else ⟨B - Nat.log 2 y, by
    have hlt : Nat.log 2 y < B := Nat.log_lt_of_lt_pow (by omega) (by omega)
    omega⟩

/-- Exact interval characterization of `(geoLevel B y).val = j` for `1 ≤ j ≤ B - 1`. -/
theorem geoLevel_val_eq_iff {B y j : ℕ} (hj1 : 1 ≤ j) (hjB : j ≤ B - 1) :
    (geoLevel B y).val = j ↔ 2 ^ (B - j) ≤ y ∧ y < 2 ^ (B - j + 1) := by
  unfold geoLevel
  by_cases h1 : 2 ^ B ≤ y
  · rw [dite_eq_left h1]
    simp only [show (0 : ℕ) ≠ j by omega, false_iff, not_and, not_lt]
    intro _
    have hle : B - j + 1 ≤ B := by omega
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hle).trans h1
  · rw [dite_eq_right h1]
    by_cases h2 : y < 2
    · rw [dite_eq_left h2]
      simp only [show B ≠ j by omega, false_iff, not_and]
      intro hge
      have h2le : 2 ≤ 2 ^ (B - j) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (B - j) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · rw [dite_eq_right h2]
      have hlog_lt : Nat.log 2 y < B := Nat.log_lt_of_lt_pow (by omega) (by omega)
      have hlog_pos : 1 ≤ Nat.log 2 y := by
        have h := Nat.log_mono_right (b := 2) (by omega : 2 ≤ y)
        have h21 : Nat.log 2 2 = 1 := by decide
        omega
      simp only []
      have hiff : B - Nat.log 2 y = j ↔ Nat.log 2 y = B - j := by omega
      rw [hiff, Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)]

/-- Exact prefix characterization of `j ≤ (geoLevel B y).val` for `1 ≤ j ≤ B - 1`:
all levels `≥ j` together form the single interval `[0, 2^(B - j + 1))`. -/
theorem le_geoLevel_val_iff {B y j : ℕ} (hj1 : 1 ≤ j) (hjB : j ≤ B - 1) :
    j ≤ (geoLevel B y).val ↔ y < 2 ^ (B - j + 1) := by
  unfold geoLevel
  by_cases h1 : 2 ^ B ≤ y
  · rw [dite_eq_left h1]
    simp only [show ¬ j ≤ 0 by omega, false_iff, not_lt]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : B - j + 1 ≤ B)).trans h1
  · rw [dite_eq_right h1]
    by_cases h2 : y < 2
    · rw [dite_eq_left h2]
      have h2le : 2 ≤ 2 ^ (B - j + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (B - j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      simp only [show j ≤ B by omega, true_iff]
      omega
    · rw [dite_eq_right h2]
      have hlog_lt : Nat.log 2 y < B := Nat.log_lt_of_lt_pow (by omega) (by omega)
      simp only []
      have hiff : j ≤ B - Nat.log 2 y ↔ Nat.log 2 y < B - j + 1 := by omega
      rw [hiff, Nat.log_lt_iff_lt_pow (by decide) (by omega)]

/-- Exact bucket count in `ZMod q`: for `1 ≤ j ≤ B - 1` and `2^B < q`, there are exactly
`2^(B - j)` residues `y : ZMod q` with `(geoLevel B y.val).val = j`. -/
theorem card_filter_geoLevel_eq {B q j : ℕ} [NeZero q] (hq : 2 ^ B < q)
    (hj1 : 1 ≤ j) (hjB : j ≤ B - 1) :
    #{y : ZMod q | (geoLevel B y.val).val = j} = 2 ^ (B - j) := by
  have hhi : 2 ^ (B - j + 1) ≤ q :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : B - j + 1 ≤ B)).trans hq.le
  have hbij :
      #{y : ZMod q | (geoLevel B y.val).val = j} =
        (Finset.Ico (2 ^ (B - j)) (2 ^ (B - j + 1))).card := by
    refine Finset.card_bij (fun (y : ZMod q) _ ↦ y.val) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter] at hy
      rw [Finset.mem_Ico]
      exact (geoLevel_val_eq_iff hj1 hjB).mp hy.2
    · intro y₁ _ y₂ _ heq
      exact ZMod.val_injective q heq
    · intro a ha
      rw [Finset.mem_Ico] at ha
      refine ⟨(a : ZMod q), ?_, ZMod.val_natCast_of_lt (lt_of_lt_of_le ha.2 hhi)⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (geoLevel_val_eq_iff hj1 hjB).mpr ?_⟩
      rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le ha.2 hhi)]
  rw [hbij, Nat.card_Ico, pow_succ]
  omega

/-- Exact tail bucket count in `ZMod q`: for `1 ≤ j ≤ B - 1` and `2^B < q`, there are exactly
`2^(B - j + 1)` residues `y : ZMod q` with `j ≤ (geoLevel B y.val).val`. -/
theorem card_filter_le_geoLevel {B q j : ℕ} [NeZero q] (hq : 2 ^ B < q)
    (hj1 : 1 ≤ j) (hjB : j ≤ B - 1) :
    #{y : ZMod q | j ≤ (geoLevel B y.val).val} = 2 ^ (B - j + 1) := by
  have hhi : 2 ^ (B - j + 1) ≤ q :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : B - j + 1 ≤ B)).trans hq.le
  have hbij :
      #{y : ZMod q | j ≤ (geoLevel B y.val).val} =
        (Finset.range (2 ^ (B - j + 1))).card := by
    refine Finset.card_bij (fun (y : ZMod q) _ ↦ y.val) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter] at hy
      rw [Finset.mem_range]
      exact (le_geoLevel_val_iff hj1 hjB).mp hy.2
    · intro y₁ _ y₂ _ heq
      exact ZMod.val_injective q heq
    · intro a ha
      rw [Finset.mem_range] at ha
      refine ⟨(a : ZMod q), ?_, ZMod.val_natCast_of_lt (lt_of_lt_of_le ha hhi)⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (le_geoLevel_val_iff hj1 hjB).mpr ?_⟩
      rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le ha hhi)]
  rw [hbij, Finset.card_range]

/-! ### Seed, hash function, linear sketch, and top-down query decoder -/

/-- Seed type for `SupportFind(k, n, m, δ)`: `2 * d` field elements in `ZMod (sfHashPrime m)`
defining a `2 * d`-wise independent polynomial hash function (`main.tex:252`). -/
abbrev SupportFindSeed (k m : ℕ) (δ : ℝ) : Type :=
  Fin (2 * sfDegree k δ) → ZMod (sfHashPrime m)

/-- Per-vector linear sketch state for `SupportFind(k, n, m, δ)`: `B + 1` Vandermonde sketches
for `(32 * t)`-sparse recovery over `ZMod (sfFieldPrime m M)` (`main.tex:242-243`). -/
abbrev SupportFindVertexSketch (k m M : ℕ) (δ : ℝ) : Type :=
  Fin (sfLevels m + 1) → Fin (2 * (32 * sfParam k δ)) → ZMod (sfFieldPrime m M)

/-- Evaluate the `2 * d`-wise independent polynomial hash on coordinate `e : Fin m`. -/
noncomputable def sfHash {k m : ℕ} {δ : ℝ} (seed : SupportFindSeed k m δ) (e : Fin m) :
    ZMod (sfHashPrime m) :=
  polynomialHash seed (e.val : ZMod (sfHashPrime m))

/-- Level assigned to coordinate `e : Fin m` under `seed`. -/
noncomputable def sfCoordLevel {k m : ℕ} {δ : ℝ} (seed : SupportFindSeed k m δ) (e : Fin m) :
    Fin (sfLevels m + 1) :=
  geoLevel (sfLevels m) (sfHash seed e).val

/-- `sfHash` is `2 * sfDegree k δ`-wise independent over `ZMod (sfHashPrime m)`. -/
theorem isKWiseIndependentHash_sfHash (k m : ℕ) (δ : ℝ) :
    IsKWiseIndependentHash (2 * sfDegree k δ) (sfHash (k := k) (m := m) (δ := δ)) := by
  have : Fact (sfHashPrime m).Prime := ⟨sfHashPrime_prime m⟩
  have hinj : Function.Injective (fun e : Fin m ↦ (e.val : ZMod (sfHashPrime m))) := by
    intro e₁ e₂ heq
    have hlt1 : e₁.val < sfHashPrime m := lt_trans e₁.isLt (lt_sfHashPrime m)
    have hlt2 : e₂.val < sfHashPrime m := lt_trans e₂.isLt (lt_sfHashPrime m)
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
    exact Fin.ext hval
  exact (isKWiseIndependentHash_polynomialHash (F := ZMod (sfHashPrime m))
    (2 * sfDegree k δ)).comp hinj

/-- Restrict a vector `x : Fin m → ZMod p` to coordinates hashing to level `j` (`main.tex:243`). -/
noncomputable def sfRestrict {k m p : ℕ} {δ : ℝ} (seed : SupportFindSeed k m δ)
    (j : Fin (sfLevels m + 1)) (x : Fin m → ZMod p) : Fin m → ZMod p :=
  fun e ↦ if sfCoordLevel seed e = j then x e else 0

/-- `sfRestrict` maps `0` to `0`. -/
theorem sfRestrict_zero {k m p : ℕ} {δ : ℝ} (seed : SupportFindSeed k m δ)
    (j : Fin (sfLevels m + 1)) :
    sfRestrict seed j (0 : Fin m → ZMod p) = 0 := by
  ext e; simp [sfRestrict]

/-- `sfRestrict` is additive. -/
theorem sfRestrict_add {k m p : ℕ} {δ : ℝ} (seed : SupportFindSeed k m δ)
    (j : Fin (sfLevels m + 1)) (x y : Fin m → ZMod p) :
    sfRestrict seed j (x + y) = sfRestrict seed j x + sfRestrict seed j y := by
  ext e; simp only [sfRestrict, Pi.add_apply]; split_ifs <;> simp

/-- `sfRestrict` commutes with finite sums. -/
theorem sfRestrict_sum {k m p : ℕ} {δ : ℝ} (seed : SupportFindSeed k m δ)
    (j : Fin (sfLevels m + 1)) {ι : Type*} (s : Finset ι) (f : ι → Fin m → ZMod p) :
    sfRestrict seed j (∑ i ∈ s, f i) = ∑ i ∈ s, sfRestrict seed j (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sfRestrict_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, sfRestrict_add, ih]

/-- Summing `sfRestrict seed j x` across all levels `j : Fin (sfLevels m + 1)` recovers `x`. -/
theorem sum_sfRestrict {k m p : ℕ} {δ : ℝ} (seed : SupportFindSeed k m δ)
    (x : Fin m → ZMod p) :
    ∑ j : Fin (sfLevels m + 1), sfRestrict seed j x = x := by
  ext e
  simp only [Finset.sum_apply, sfRestrict]
  rw [Finset.sum_eq_single (sfCoordLevel seed e)]
  · simp
  · intro j _ hj; simp [hj.symm]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Support of `sfRestrict seed j x` is the filter of `zmodSupport x` at level `j`. -/
theorem zmodSupport_sfRestrict {k m p : ℕ} {δ : ℝ} (seed : SupportFindSeed k m δ)
    (j : Fin (sfLevels m + 1)) (x : Fin m → ZMod p) :
    zmodSupport (sfRestrict seed j x) =
      (zmodSupport x).filter (fun e ↦ sfCoordLevel seed e = j) := by
  ext e
  simp only [mem_zmodSupport, Finset.mem_filter, sfRestrict]
  by_cases h : sfCoordLevel seed e = j <;> simp [h]

/-- Linear per-vector encoder `sk(x)` for `SupportFind(k, n, m, δ)` (`main.tex:242-243`). -/
noncomputable def sfEncode (k m M : ℕ) (δ : ℝ) (seed : SupportFindSeed k m δ) (x : Fin m → ℤ) :
    SupportFindVertexSketch k m M δ :=
  fun j ↦ vandermondeSketch (sfFieldPrime m M) (32 * sfParam k δ) m
    (sfRestrict seed j (intVecMod (sfFieldPrime m M) x))

/-- `sfEncode` maps `0` to `0`. -/
theorem sfEncode_zero (k m M : ℕ) (δ : ℝ) (seed : SupportFindSeed k m δ) :
    sfEncode k m M δ seed 0 = 0 := by
  ext j r
  simp [sfEncode, intVecMod_zero, sfRestrict_zero]

/-- `sfEncode` is additive (`main.tex:247, 281`). -/
theorem sfEncode_add (k m M : ℕ) (δ : ℝ) (seed : SupportFindSeed k m δ)
    (x y : Fin m → ℤ) :
    sfEncode k m M δ seed (x + y) =
      sfEncode k m M δ seed x + sfEncode k m M δ seed y := by
  funext j
  simp only [sfEncode, Pi.add_apply, intVecMod_add, sfRestrict_add, vandermondeSketch_add]

/-- `sfEncode` commutes with finite sums (`main.tex:281`). -/
theorem sfEncode_sum (k m M : ℕ) (δ : ℝ) (seed : SupportFindSeed k m δ)
    {ι : Type*} (s : Finset ι) (f : ι → Fin m → ℤ) :
    sfEncode k m M δ seed (∑ i ∈ s, f i) = ∑ i ∈ s, sfEncode k m M δ seed (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sfEncode_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, sfEncode_add, ih]

/-- Single-update transition on the array of `n` per-vector sketches (`main.tex:247`): modifies
only `sk u.idx` by adding `sfEncode k m M δ seed u.delta`. -/
noncomputable def sfUpdate {k n m M : ℕ} {δ : ℝ} (seed : SupportFindSeed k m δ)
    (sk : Fin n → SupportFindVertexSketch k m M δ) (u : VectorUpdate n m) :
    Fin n → SupportFindVertexSketch k m M δ :=
  fun i ↦ if i = u.idx then sk i + sfEncode k m M δ seed u.delta else sk i

/-- Folding `sfUpdate` over a stream `s` from zero yields `fun i ↦ sfEncode ... (x_i)`. -/
theorem foldl_sfUpdate_eq {k n m M : ℕ} {δ : ℝ} (seed : SupportFindSeed k m δ)
    (s : List (VectorUpdate n m)) :
    s.foldl (sfUpdate (M := M) seed) 0 =
      fun i ↦ sfEncode k m M δ seed (applyVectorUpdates s i) := by
  have hgen : ∀ (init : Fin n → SupportFindVertexSketch k m M δ)
      (t : List (VectorUpdate n m)),
      t.foldl (sfUpdate (M := M) seed) init =
        fun i ↦ init i + sfEncode k m M δ seed (applyVectorUpdates t i) := by
    intro init t
    induction t generalizing init with
    | nil =>
      funext i
      rw [List.foldl_nil, applyVectorUpdates_nil, sfEncode_zero, add_zero]
    | cons u rest ih =>
      rw [List.foldl_cons, ih]
      funext i
      rw [applyVectorUpdates_cons, sfEncode_add]
      unfold sfUpdate
      by_cases h : i = u.idx
      · simp only [h, ↓reduceIte, add_assoc]
      · have h' : u.idx ≠ i := fun heq ↦ h heq.symm
        simp only [h, h', ↓reduceIte, sfEncode_zero, zero_add]
  rw [hgen 0 s]
  funext i
  exact zero_add _

/-- Top-down search helper scanning levels `r, r - 1, ..., 0` for the first level with
`(zmodSupport (a j)).card ≥ t` (`main.tex:257-261`). -/
def sfScanDown {m B p : ℕ} (t : ℕ) (a : Fin (B + 1) → Fin m → ZMod p) :
    (r : ℕ) → r ≤ B → Option (Fin (B + 1))
  | 0, _ =>
    if t ≤ (zmodSupport (a ⟨0, Nat.zero_lt_succ B⟩)).card then
      some ⟨0, Nat.zero_lt_succ B⟩
    else none
  | r + 1, hr =>
    if t ≤ (zmodSupport (a ⟨r + 1, Nat.lt_succ_of_le hr⟩)).card then
      some ⟨r + 1, Nat.lt_succ_of_le hr⟩
    else sfScanDown t a r (Nat.le_of_succ_le hr)

/-- Whenever `sfScanDown t a r hr = some j`, we have `j.val ≤ r` and
`t ≤ (zmodSupport (a j)).card`. -/
theorem sfScanDown_some_spec {m B p : ℕ} {t : ℕ} {a : Fin (B + 1) → Fin m → ZMod p}
    {r : ℕ} {hr : r ≤ B} {j : Fin (B + 1)} (h : sfScanDown t a r hr = some j) :
    j.val ≤ r ∧ t ≤ (zmodSupport (a j)).card := by
  induction r with
  | zero =>
    unfold sfScanDown at h
    split_ifs at h with hcard
    have hj : j = ⟨0, Nat.zero_lt_succ B⟩ := (Option.some.inj h).symm
    rw [hj]; exact ⟨le_rfl, hcard⟩
  | succ r ih =>
    unfold sfScanDown at h
    split_ifs at h with hcard
    · have hj : j = ⟨r + 1, Nat.lt_succ_of_le hr⟩ := (Option.some.inj h).symm
      rw [hj]; exact ⟨le_rfl, hcard⟩
    · obtain ⟨hle, hc⟩ := ih h
      exact ⟨Nat.le_succ_of_le hle, hc⟩

/-- If `sfScanDown t a r hr = none`, then every level `j` with `j.val ≤ r` satisfies
`(zmodSupport (a j)).card < t`. -/
theorem sfScanDown_none_spec {m B p : ℕ} {t : ℕ} {a : Fin (B + 1) → Fin m → ZMod p}
    {r : ℕ} {hr : r ≤ B} (h : sfScanDown t a r hr = none)
    {j : Fin (B + 1)} (hjr : j.val ≤ r) :
    (zmodSupport (a j)).card < t := by
  induction r with
  | zero =>
    unfold sfScanDown at h
    split_ifs at h with hcard
    have hj : j = ⟨0, Nat.zero_lt_succ B⟩ := Fin.ext (Nat.eq_zero_of_le_zero hjr)
    rw [hj]; omega
  | succ r ih =>
    unfold sfScanDown at h
    split_ifs at h with hcard
    by_cases heq : j.val = r + 1
    · have hj : j = ⟨r + 1, Nat.lt_succ_of_le hr⟩ := Fin.ext heq
      rw [hj]; omega
    · exact ih h (by omega)

/-- If some level `j*` with `j*.val ≤ r` satisfies `t ≤ (zmodSupport (a j*)).card`, then
`sfScanDown t a r hr` returns `some j` with `j*.val ≤ j.val` and `t ≤ (zmodSupport (a j)).card`.
-/
theorem sfScanDown_ge_of_exists {m B p : ℕ} {t : ℕ} {a : Fin (B + 1) → Fin m → ZMod p}
    {r : ℕ} {hr : r ≤ B} {jStar : Fin (B + 1)} (hjr : jStar.val ≤ r)
    (hcardStar : t ≤ (zmodSupport (a jStar)).card) :
    ∃ j : Fin (B + 1), sfScanDown t a r hr = some j ∧
      jStar.val ≤ j.val ∧ t ≤ (zmodSupport (a j)).card := by
  induction r with
  | zero =>
    have hj : jStar = ⟨0, Nat.zero_lt_succ B⟩ := Fin.ext (Nat.eq_zero_of_le_zero hjr)
    rw [hj] at hcardStar
    refine ⟨⟨0, Nat.zero_lt_succ B⟩, ?_, by simp [hj], hcardStar⟩
    unfold sfScanDown
    rw [ite_eq_left hcardStar]
  | succ r ih =>
    unfold sfScanDown
    by_cases htop : t ≤ (zmodSupport (a ⟨r + 1, Nat.lt_succ_of_le hr⟩)).card
    · rw [ite_eq_left htop]
      exact ⟨⟨r + 1, Nat.lt_succ_of_le hr⟩, rfl, hjr, htop⟩
    · rw [ite_eq_right htop]
      have hne : jStar.val ≠ r + 1 := by
        intro heq
        have hj : jStar = ⟨r + 1, Nat.lt_succ_of_le hr⟩ := Fin.ext heq
        exact htop (hj ▸ hcardStar)
      exact ih (by omega)

/-- Query algorithm $\mathcal{A}$ for a single combined sketch (`main.tex:255-263`). -/
noncomputable def sfDecodeSingle (k m M : ℕ) (δ : ℝ)
    (sk : SupportFindVertexSketch k m M δ) : Finset (Fin m) :=
  let t := sfParam k δ
  let a : Fin (sfLevels m + 1) → Fin m → ZMod (sfFieldPrime m M) :=
    fun j ↦ sparseRecover (sfFieldPrime m M) (32 * t) m (sk j)
  match sfScanDown t a (sfLevels m) le_rfl with
  | some j => takeFinset k (zmodSupport (a j))
  | none => takeFinset k (zmodSupport (∑ j : Fin (sfLevels m + 1), a j))

/-- Query algorithm $\mathcal{A}$ operating on `sk : Fin n → SupportFindVertexSketch` and a query
subset `S : Finset (Fin n)` (`main.tex:217, 281`): sums `sk i` over `i ∈ S` and decodes. -/
noncomputable def sfQuery {k n m M : ℕ} {δ : ℝ}
    (sk : Fin n → SupportFindVertexSketch k m M δ) (S : Finset (Fin n)) : Finset (Fin m) :=
  sfDecodeSingle k m M δ (∑ i ∈ S, sk i)

/-! ### Correctness analysis (`main.tex:265-278`) -/

/-- Case 1 (`‖x‖₀ < 8 * t`, `main.tex:269`): `sfDecodeSingle` succeeds deterministically for every
seed when every entry satisfies `|x e| ≤ M`. -/
theorem sfDecodeSingle_correct_of_card_lt {k m M : ℕ} {δ : ℝ}
    (seed : SupportFindSeed k m δ) {x : Fin m → ℤ}
    (hM : ∀ e, |x e| ≤ (M : ℤ)) (hsmall : (vectorSupport x).card < 8 * sfParam k δ) :
    IsSupportFindAnswer k x (sfDecodeSingle k m M δ (sfEncode k m M δ seed x)) := by
  have : Fact (sfFieldPrime m M).Prime := ⟨sfFieldPrime_prime m M⟩
  set p := sfFieldPrime m M
  set t := sfParam k δ
  have hmp : m ≤ p := (le_max_left m M).trans (max_lt_sfFieldPrime m M).le
  have hx_lt_p : ∀ e, |x e| < (p : ℤ) := fun e ↦
    lt_of_le_of_lt (hM e) (by exact_mod_cast (le_max_right m M).trans_lt (max_lt_sfFieldPrime m M))
  have hsupp_mod : zmodSupport (intVecMod p x) = vectorSupport x :=
    zmodSupport_intVecMod_eq x hx_lt_p
  have ha_eq : ∀ j : Fin (sfLevels m + 1),
      sparseRecover p (32 * t) m (sfEncode k m M δ seed x j) =
        sfRestrict seed j (intVecMod p x) := by
    intro j
    apply sparseRecover_vandermondeSketch_eq hmp
    rw [zmodSupport_sfRestrict, hsupp_mod]
    calc ((vectorSupport x).filter (fun e ↦ sfCoordLevel seed e = j)).card
        ≤ (vectorSupport x).card := Finset.card_filter_le _ _
      _ ≤ 32 * t := by omega
  unfold sfDecodeSingle
  dsimp only
  set a : Fin (sfLevels m + 1) → Fin m → ZMod p :=
    fun j ↦ sparseRecover p (32 * t) m (sfEncode k m M δ seed x j)
  cases hscan : sfScanDown t a (sfLevels m) le_rfl with
  | some j =>
    dsimp only
    obtain ⟨_, hcard_j⟩ := sfScanDown_some_spec hscan
    have hsub : zmodSupport (a j) ⊆ vectorSupport x := by
      rw [show a j = sfRestrict seed j (intVecMod p x) from ha_eq j, zmodSupport_sfRestrict,
        hsupp_mod]
      exact Finset.filter_subset _ _
    have hk_le_j : k ≤ (zmodSupport (a j)).card := (le_sfParam k δ).trans hcard_j
    have hk_le_x : k ≤ (vectorSupport x).card := hk_le_j.trans (Finset.card_le_card hsub)
    rw [isSupportFindAnswer_iff]
    refine ⟨(takeFinset_subset k _).trans hsub, ?_⟩
    rw [card_takeFinset, Nat.min_eq_left hk_le_j, Nat.min_eq_left hk_le_x]
  | none =>
    dsimp only
    have hsum : ∑ j : Fin (sfLevels m + 1), a j = intVecMod p x := by
      calc ∑ j : Fin (sfLevels m + 1), a j
          = ∑ j : Fin (sfLevels m + 1), sfRestrict seed j (intVecMod p x) :=
            Finset.sum_congr rfl fun j _ ↦ ha_eq j
        _ = intVecMod p x := sum_sfRestrict seed (intVecMod p x)
    rw [hsum, hsupp_mod, isSupportFindAnswer_iff]
    exact ⟨takeFinset_subset k _, card_takeFinset k _⟩

/-- Existence of the balanced level `1 ≤ j* ≤ B - 1` with `2 * t ≤ s * 2^(B - j*) / q < 4 * t`
whenever `8 * t ≤ s ≤ m` (`main.tex:271`). -/
private theorem exists_balanced_level {m s t : ℕ} (ht : 1 ≤ t) (hs_lo : 8 * t ≤ s)
    (hs_hi : s ≤ m) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ sfLevels m - 1 ∧
      2 * (t : ℝ) ≤ (s : ℝ) * ((2 ^ (sfLevels m - j) : ℕ) : ℝ) / (sfHashPrime m : ℝ) ∧
      (s : ℝ) * ((2 ^ (sfLevels m - j) : ℕ) : ℝ) / (sfHashPrime m : ℝ) < 4 * (t : ℝ) := by
  set B := sfLevels m
  set q := sfHashPrime m
  have hB3 : 3 ≤ B := three_le_sfLevels m
  have hq_lo : 2 ^ B < q := two_pow_sfLevels_lt_sfHashPrime m
  have hq_hi : q ≤ 2 ^ (B + 1) := sfHashPrime_le_two_pow_succ m
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast (lt_trans (Nat.pos_of_ne_zero (by positivity)) hq_lo)
  let μ : ℕ → ℝ := fun j ↦ (s : ℝ) * ((2 ^ (B - j) : ℕ) : ℝ) / (q : ℝ)
  have hμ1 : 2 * (t : ℝ) ≤ μ 1 := by
    dsimp only [μ]
    rw [le_div_iff₀ hq_pos]
    have hpow : 2 ^ (B + 1) = 4 * 2 ^ (B - 1) := by
      have : B + 1 = (B - 1) + 2 := by omega
      rw [this, pow_add]; ring
    have hq_r : (q : ℝ) ≤ 4 * ((2 ^ (B - 1) : ℕ) : ℝ) := by
      exact_mod_cast (hq_hi.trans_eq hpow)
    have hs_r : 8 * (t : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_lo
    nlinarith [show (0 : ℝ) ≤ ((2 ^ (B - 1) : ℕ) : ℝ) by positivity]
  have hμ_last : μ (B - 1) < 2 * (t : ℝ) := by
    dsimp only [μ]
    rw [div_lt_iff₀ hq_pos]
    have hsub : B - (B - 1) = 1 := by omega
    rw [hsub, pow_one]
    have h4m : 4 * m < q := lt_of_le_of_lt (four_mul_le_two_pow_sfLevels m) hq_lo
    have hs_r : (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast hs_hi
    have h4m_r : 4 * (m : ℝ) < (q : ℝ) := by exact_mod_cast h4m
    have ht_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2]
    nlinarith
  let good : Finset ℕ := (Finset.Icc 1 (B - 1)).filter fun j ↦ 2 * (t : ℝ) ≤ μ j
  have h1_mem : 1 ∈ good :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hμ1⟩
  have hne : good.Nonempty := ⟨1, h1_mem⟩
  set jStar := good.max' hne
  have hj_mem : jStar ∈ good := Finset.max'_mem good hne
  have hj_icc : 1 ≤ jStar ∧ jStar ≤ B - 1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hj_mem).1
  have hj_lo : 2 * (t : ℝ) ≤ μ jStar := (Finset.mem_filter.mp hj_mem).2
  have hj_lt : jStar < B - 1 := by
    by_contra hge
    have heq : jStar = B - 1 := by omega
    linarith [heq ▸ hj_lo, hμ_last]
  have hj_succ_not : jStar + 1 ∉ good := fun hmem ↦
    not_lt_of_ge (Finset.le_max' good (jStar + 1) hmem) (Nat.lt_succ_self jStar)
  have hj_succ_lt : μ (jStar + 1) < 2 * (t : ℝ) := by
    by_contra hge
    push Not at hge
    exact hj_succ_not (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hge⟩)
  have hdouble : μ jStar = 2 * μ (jStar + 1) := by
    dsimp only [μ]
    have hsub : B - jStar = (B - (jStar + 1)) + 1 := by omega
    rw [hsub, pow_succ]
    push_cast
    ring
  exact ⟨jStar, hj_icc.1, hj_icc.2, hj_lo, by linarith⟩

/-- Deterministic success criterion in Case 2 (`main.tex:271`): if no tail overflow occurs at
levels `≥ j*` (`Y_{≥ j*} < 32 * t`) and level `j*` captures `> t` support elements, then
`sfDecodeSingle` returns a valid `SupportFind` answer. -/
private theorem sfDecodeSingle_correct_of_good_events {k m M : ℕ} {δ : ℝ}
    (seed : SupportFindSeed k m δ) {x : Fin m → ℤ}
    (hM : ∀ e, |x e| ≤ (M : ℤ))
    {jStar : ℕ} (hjB : jStar ≤ sfLevels m)
    (hnoE : ((vectorSupport x).filter fun e ↦ jStar ≤ (sfCoordLevel seed e).val).card <
      32 * sfParam k δ)
    (hnoF : sfParam k δ <
      ((vectorSupport x).filter fun e ↦ (sfCoordLevel seed e).val = jStar).card) :
    IsSupportFindAnswer k x (sfDecodeSingle k m M δ (sfEncode k m M δ seed x)) := by
  have : Fact (sfFieldPrime m M).Prime := ⟨sfFieldPrime_prime m M⟩
  set p := sfFieldPrime m M
  set t := sfParam k δ
  have hmp : m ≤ p := (le_max_left m M).trans (max_lt_sfFieldPrime m M).le
  have hx_lt_p : ∀ e, |x e| < (p : ℤ) := fun e ↦
    lt_of_le_of_lt (hM e) (by exact_mod_cast (le_max_right m M).trans_lt (max_lt_sfFieldPrime m M))
  have hsupp_mod : zmodSupport (intVecMod p x) = vectorSupport x :=
    zmodSupport_intVecMod_eq x hx_lt_p
  set a : Fin (sfLevels m + 1) → Fin m → ZMod p :=
    fun j ↦ sparseRecover p (32 * t) m (sfEncode k m M δ seed x j)
  have ha_ge : ∀ j : Fin (sfLevels m + 1), jStar ≤ j.val →
      a j = sfRestrict seed j (intVecMod p x) := by
    intro j hj
    apply sparseRecover_vandermondeSketch_eq hmp
    rw [zmodSupport_sfRestrict, hsupp_mod]
    have hsub : (vectorSupport x).filter (fun e ↦ sfCoordLevel seed e = j) ⊆
        (vectorSupport x).filter (fun e ↦ jStar ≤ (sfCoordLevel seed e).val) := by
      intro e he
      obtain ⟨hx, heq⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨hx, heq ▸ hj⟩
    exact (Finset.card_le_card hsub).trans (le_of_lt hnoE)
  let jStarFin : Fin (sfLevels m + 1) := ⟨jStar, Nat.lt_succ_of_le hjB⟩
  have hcard_jStar : t ≤ (zmodSupport (a jStarFin)).card := by
    rw [ha_ge jStarFin le_rfl, zmodSupport_sfRestrict, hsupp_mod]
    have hfilt : (vectorSupport x).filter (fun e ↦ sfCoordLevel seed e = jStarFin) =
        (vectorSupport x).filter (fun e ↦ (sfCoordLevel seed e).val = jStar) := by
      ext e; simp [jStarFin, Fin.ext_iff]
    rw [hfilt]
    exact le_of_lt hnoF
  obtain ⟨j, hscan, hj_ge, hcard_j⟩ :=
    sfScanDown_ge_of_exists (a := a) (r := sfLevels m) (hr := le_rfl) (jStar := jStarFin)
      hjB hcard_jStar
  unfold sfDecodeSingle
  dsimp only
  change IsSupportFindAnswer k x (match sfScanDown t a (sfLevels m) le_rfl with
    | some j => takeFinset k (zmodSupport (a j))
    | none => takeFinset k (zmodSupport (∑ j : Fin (sfLevels m + 1), a j)))
  rw [hscan]
  dsimp only
  have hsub : zmodSupport (a j) ⊆ vectorSupport x := by
    rw [ha_ge j hj_ge, zmodSupport_sfRestrict, hsupp_mod]
    exact Finset.filter_subset _ _
  have hk_le_j : k ≤ (zmodSupport (a j)).card := (le_sfParam k δ).trans hcard_j
  have hk_le_x : k ≤ (vectorSupport x).card := hk_le_j.trans (Finset.card_le_card hsub)
  rw [isSupportFindAnswer_iff]
  refine ⟨(takeFinset_subset k _).trans hsub, ?_⟩
  rw [card_takeFinset, Nat.min_eq_left hk_le_j, Nat.min_eq_left hk_le_x]

/-- Single-vector failure probability bound (`main.tex:265-278`): for any `x : Fin m → ℤ` with
`∀ e, |x e| ≤ M`, the fraction of seeds on which `sfDecodeSingle` errs is at most `δ`. -/
theorem dens_sfDecodeSingle_err_le (k m M : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {x : Fin m → ℤ} (hM : ∀ e, |x e| ≤ (M : ℤ)) :
    (Finset.dens {seed : SupportFindSeed k m δ |
      ¬ IsSupportFindAnswer k x (sfDecodeSingle k m M δ (sfEncode k m M δ seed x))} : ℝ) ≤ δ := by
  classical
  have : Fact (sfHashPrime m).Prime := ⟨sfHashPrime_prime m⟩
  set B := sfLevels m
  set q := sfHashPrime m
  set t := sfParam k δ
  set d := sfDegree k δ
  by_cases hsmall : (vectorSupport x).card < 8 * t
  · have hempty : ({seed : SupportFindSeed k m δ |
        ¬ IsSupportFindAnswer k x (sfDecodeSingle k m M δ (sfEncode k m M δ seed x))} :
        Finset (SupportFindSeed k m δ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro seed _ hnot
      exact hnot (sfDecodeSingle_correct_of_card_lt seed hM hsmall)
    rw [hempty]
    simpa [Finset.dens] using hδ0.le
  · push Not at hsmall
    have hd3 : 3 ≤ d := three_le_sfDegree k δ
    have h12d : 12 * d ≤ t := twelve_mul_sfDegree_le k δ
    have ht1 : 1 ≤ t := by omega
    have hs_hi : (vectorSupport x).card ≤ m :=
      (Finset.card_le_univ _).trans (by simp)
    obtain ⟨jStar, hj1, hjB, hμ_lo, hμ_hi⟩ := exists_balanced_level ht1 hsmall hs_hi
    have hh := isKWiseIndependentHash_sfHash k m δ
    have hq_lo : 2 ^ B < q := two_pow_sfLevels_lt_sfHashPrime m
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (sfHashPrime_prime m).pos
    set R : Finset (Fin m) := vectorSupport x
    -- Exact indicator expectation at level `jStar`
    let gEq : Fin m → ZMod q → ℝ := fun _ y ↦ if (geoLevel B y.val).val = jStar then 1 else 0
    have hgEq_Icc : ∀ e ∈ R, ∀ y, gEq e y ∈ Set.Icc (0 : ℝ) 1 := by
      intro _ _ y; dsimp only [gEq]; split_ifs <;> simp
    have hexp_gEq : ∀ e : Fin m, (𝔼 y : ZMod q, gEq e y) =
        ((2 ^ (B - jStar) : ℕ) : ℝ) / (q : ℝ) := by
      intro e
      dsimp only [gEq]
      rw [Fintype.expect_boole, Finset.dens, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
        ZMod.card, card_filter_geoLevel_eq hq_lo hj1 hjB]
    have hmean_gEq : ∑ e ∈ R, (𝔼 y : ZMod q, gEq e y) =
        (R.card : ℝ) * ((2 ^ (B - jStar) : ℕ) : ℝ) / (q : ℝ) := by
      simp_rw [hexp_gEq, Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
    -- Exact indicator expectation at levels `≥ jStar`
    let gGe : Fin m → ZMod q → ℝ := fun _ y ↦ if jStar ≤ (geoLevel B y.val).val then 1 else 0
    have hgGe_Icc : ∀ e ∈ R, ∀ y, gGe e y ∈ Set.Icc (0 : ℝ) 1 := by
      intro _ _ y; dsimp only [gGe]; split_ifs <;> simp
    have hexp_gGe : ∀ e : Fin m, (𝔼 y : ZMod q, gGe e y) =
        ((2 ^ (B - jStar + 1) : ℕ) : ℝ) / (q : ℝ) := by
      intro e
      dsimp only [gGe]
      rw [Fintype.expect_boole, Finset.dens, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
        ZMod.card, card_filter_le_geoLevel hq_lo hj1 hjB]
    have hmean_gGe : ∑ e ∈ R, (𝔼 y : ZMod q, gGe e y) =
        2 * ((R.card : ℝ) * ((2 ^ (B - jStar) : ℕ) : ℝ) / (q : ℝ)) := by
      simp_rw [hexp_gGe, Finset.sum_const, nsmul_eq_mul, pow_succ]
      push_cast
      ring
    -- Bound Event F: `‖x^{(j*)}‖₀ ≤ t`
    set μStar : ℝ := (R.card : ℝ) * ((2 ^ (B - jStar) : ℕ) : ℝ) / (q : ℝ)
    let evF : Finset (SupportFindSeed k m δ) :=
      Finset.univ.filter fun seed ↦
        (R.filter fun e ↦ (sfCoordLevel seed e).val = jStar).card ≤ t
    have hF_sub : evF ⊆ Finset.univ.filter fun seed ↦
        μStar / 2 ≤ |∑ e ∈ R, (gEq e (sfHash seed e) - 𝔼 y, gEq e y)| := by
      intro seed hseed
      have hc : (R.filter fun e ↦ (sfCoordLevel seed e).val = jStar).card ≤ t :=
        (Finset.mem_filter.mp hseed).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hsum_eq : ∑ e ∈ R, gEq e (sfHash seed e) =
          ((R.filter fun e ↦ (sfCoordLevel seed e).val = jStar).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        dsimp only [gEq, sfCoordLevel, B]
        by_cases hcond : (geoLevel (sfLevels m) (sfHash seed e).val).val = jStar
        · simp [hcond]
        · simp [hcond]
      rw [Finset.sum_sub_distrib, hsum_eq, hmean_gEq]
      have hc_r : ((R.filter fun e ↦ (sfCoordLevel seed e).val = jStar).card : ℝ) ≤ (t : ℝ) := by
        exact_mod_cast hc
      have hneg : μStar / 2 ≤ -(
          ((R.filter fun e ↦ (sfCoordLevel seed e).val = jStar).card : ℝ) - μStar) := by
        linarith
      exact hneg.trans (neg_le_abs _)
    have hF_dens : (evF.dens : ℝ) ≤ 2 * ((1 : ℝ) / 2) ^ d := by
      have h1 : (evF.dens : ℝ) ≤
          (((Finset.univ.filter fun seed ↦
            μStar / 2 ≤ |∑ e ∈ R, (gEq e (sfHash seed e) - 𝔼 y, gEq e y)|) :
            Finset (SupportFindSeed k m δ)).dens : ℝ) := by
        exact_mod_cast Finset.dens_le_dens hF_sub
      have h2 := dens_abs_sum_sub_expect_le (hm := (by omega : 1 ≤ d)) hh R gEq hgEq_Icc
        (μ := μStar) (a := μStar / 2) hmean_gEq.le
        (by
          have hd_r : (12 : ℝ) * (d : ℝ) ≤ (t : ℝ) := by exact_mod_cast h12d
          linarith)
        (by
          have ht_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
          linarith)
      have hrat : 3 * (d : ℝ) * μStar / (μStar / 2) ^ 2 ≤ (1 : ℝ) / 2 := by
        have ht_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
        have hμ_pos : 0 < μStar := by linarith
        have hd_r : (12 : ℝ) * (d : ℝ) ≤ (t : ℝ) := by exact_mod_cast h12d
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      refine h1.trans (h2.trans ?_)
      gcongr
    -- Bound Event E: `Y_{≥ j*} ≥ 32 * t`
    let evE : Finset (SupportFindSeed k m δ) :=
      Finset.univ.filter fun seed ↦
        32 * t ≤ (R.filter fun e ↦ jStar ≤ (sfCoordLevel seed e).val).card
    have hE_sub : evE ⊆ Finset.univ.filter fun seed ↦
        24 * (t : ℝ) ≤ |∑ e ∈ R, (gGe e (sfHash seed e) - 𝔼 y, gGe e y)| := by
      intro seed hseed
      have hc : 32 * t ≤ (R.filter fun e ↦ jStar ≤ (sfCoordLevel seed e).val).card :=
        (Finset.mem_filter.mp hseed).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hsum_eq : ∑ e ∈ R, gGe e (sfHash seed e) =
          ((R.filter fun e ↦ jStar ≤ (sfCoordLevel seed e).val).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        dsimp only [gGe, sfCoordLevel, B]
        by_cases hcond : jStar ≤ (geoLevel (sfLevels m) (sfHash seed e).val).val
        · simp [hcond]
        · simp [hcond]
      rw [Finset.sum_sub_distrib, hsum_eq, hmean_gGe]
      have hc_r : 32 * (t : ℝ) ≤
          ((R.filter fun e ↦ jStar ≤ (sfCoordLevel seed e).val).card : ℝ) := by
        exact_mod_cast hc
      have hpos : 24 * (t : ℝ) ≤
          ((R.filter fun e ↦ jStar ≤ (sfCoordLevel seed e).val).card : ℝ) - 2 * μStar := by
        linarith
      exact hpos.trans (le_abs_self _)
    have hE_dens : (evE.dens : ℝ) ≤ 2 * ((1 : ℝ) / 2) ^ d := by
      have h1 : (evE.dens : ℝ) ≤
          (((Finset.univ.filter fun seed ↦
            24 * (t : ℝ) ≤ |∑ e ∈ R, (gGe e (sfHash seed e) - 𝔼 y, gGe e y)|) :
            Finset (SupportFindSeed k m δ)).dens : ℝ) := by
        exact_mod_cast Finset.dens_le_dens hE_sub
      have hmean_le : ∑ e ∈ R, (𝔼 y : ZMod q, gGe e y) ≤ 8 * (t : ℝ) := by
        rw [hmean_gGe]; linarith
      have ht_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
      have hd_r : (12 : ℝ) * (d : ℝ) ≤ (t : ℝ) := by exact_mod_cast h12d
      have h2 := dens_abs_sum_sub_expect_le (hm := (by omega : 1 ≤ d)) hh R gGe hgGe_Icc
        (μ := 8 * (t : ℝ)) (a := 24 * (t : ℝ)) hmean_le (by linarith) (by linarith)
      have hrat : 3 * (d : ℝ) * (8 * (t : ℝ)) / (24 * (t : ℝ)) ^ 2 ≤ (1 : ℝ) / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      refine h1.trans (h2.trans ?_)
      gcongr
    -- Union bound: Bad ⊆ evE ∪ evF
    have hbad_sub : ({seed : SupportFindSeed k m δ |
        ¬ IsSupportFindAnswer k x (sfDecodeSingle k m M δ (sfEncode k m M δ seed x))} :
        Finset (SupportFindSeed k m δ)) ⊆ evE ∪ evF := by
      intro seed hseed
      have hnot := (Finset.mem_filter.mp hseed).2
      rw [Finset.mem_union]
      by_contra hneither
      push Not at hneither
      have hnoE : (R.filter fun e ↦ jStar ≤ (sfCoordLevel seed e).val).card < 32 * t := by
        by_contra hge
        push Not at hge
        exact hneither.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
      have hnoF : t < (R.filter fun e ↦ (sfCoordLevel seed e).val = jStar).card := by
        by_contra hle
        push Not at hle
        exact hneither.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      exact hnot (sfDecodeSingle_correct_of_good_events seed hM (by omega) hnoE hnoF)
    have hunion : (({seed : SupportFindSeed k m δ |
        ¬ IsSupportFindAnswer k x (sfDecodeSingle k m M δ (sfEncode k m M δ seed x))} :
        Finset (SupportFindSeed k m δ)).dens : ℝ) ≤ (evE.dens : ℝ) + (evF.dens : ℝ) := by
      have h1 : (({seed : SupportFindSeed k m δ |
          ¬ IsSupportFindAnswer k x (sfDecodeSingle k m M δ (sfEncode k m M δ seed x))} :
          Finset (SupportFindSeed k m δ)).dens : ℝ) ≤ ((evE ∪ evF).dens : ℝ) := by
        exact_mod_cast Finset.dens_le_dens hbad_sub
      have h2 : ((evE ∪ evF).dens : ℝ) ≤ (evE.dens : ℝ) + (evF.dens : ℝ) := by
        have hcard : ((evE ∪ evF).card : ℝ) ≤ (evE.card : ℝ) + (evF.card : ℝ) := by
          exact_mod_cast Finset.card_union_le evE evF
        simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast]
        rw [← add_div]
        gcongr
      exact h1.trans h2
    calc (({seed : SupportFindSeed k m δ |
          ¬ IsSupportFindAnswer k x (sfDecodeSingle k m M δ (sfEncode k m M δ seed x))} :
          Finset (SupportFindSeed k m δ)).dens : ℝ)
        ≤ (evE.dens : ℝ) + (evF.dens : ℝ) := hunion
      _ ≤ 2 * ((1 : ℝ) / 2) ^ d + 2 * ((1 : ℝ) / 2) ^ d := add_le_add hE_dens hF_dens
      _ = 4 * ((1 : ℝ) / 2) ^ d := by ring
      _ ≤ δ := four_mul_half_pow_sfDegree_le k hδ0

/-- Multi-vector query error bound (Lemma 2.2 part 2, `main.tex:217, 281`): given
`x : Fin n → Fin m → ℤ` and a query set `S : Finset (Fin n)` with
`∀ e, |(∑ i ∈ S, x i) e| ≤ M`, `sfQuery` returns a valid `SupportFind` answer for
`x_S = ∑ i ∈ S, x i` with error probability at most `δ`. -/
theorem dens_sfQuery_err_le {k n m M : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (x : Fin n → Fin m → ℤ) (S : Finset (Fin n))
    (hM : ∀ e, |(∑ i ∈ S, x i) e| ≤ (M : ℤ)) :
    (Finset.dens {seed : SupportFindSeed k m δ |
      ¬ IsSupportFindAnswer k (∑ i ∈ S, x i)
        (sfQuery (fun i ↦ sfEncode k m M δ seed (x i)) S)} : ℝ) ≤ δ := by
  classical
  have hlin : ∀ seed : SupportFindSeed k m δ,
      sfQuery (fun i ↦ sfEncode k m M δ seed (x i)) S =
        sfDecodeSingle k m M δ (sfEncode k m M δ seed (∑ i ∈ S, x i)) := by
    intro seed
    unfold sfQuery
    rw [sfEncode_sum]
  simp_rw [hlin]
  exact dens_sfDecodeSingle_err_le k m M hδ0 hδ1 hM

/-- Non-adaptive `q`-query union bound (`main.tex:223`): given a finite family `Q` of query sets,
`sfQuery` answers every `S ∈ Q` simultaneously with failure probability at most `Q.card * δ`. -/
theorem dens_sfQuery_nonadaptive_union_le {k n m M : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (x : Fin n → Fin m → ℤ) (Q : Finset (Finset (Fin n)))
    (hM : ∀ S ∈ Q, ∀ e, |(∑ i ∈ S, x i) e| ≤ (M : ℤ)) :
    (Finset.dens {seed : SupportFindSeed k m δ |
      ∃ S ∈ Q, ¬ IsSupportFindAnswer k (∑ i ∈ S, x i)
        (sfQuery (fun i ↦ sfEncode k m M δ seed (x i)) S)} : ℝ) ≤ (Q.card : ℝ) * δ := by
  classical
  let bad (S : Finset (Fin n)) : Finset (SupportFindSeed k m δ) :=
    Finset.univ.filter fun seed ↦
      ¬ IsSupportFindAnswer k (∑ i ∈ S, x i)
        (sfQuery (fun i ↦ sfEncode k m M δ seed (x i)) S)
  have hsub : ({seed : SupportFindSeed k m δ |
      ∃ S ∈ Q, ¬ IsSupportFindAnswer k (∑ i ∈ S, x i)
        (sfQuery (fun i ↦ sfEncode k m M δ seed (x i)) S)} :
      Finset (SupportFindSeed k m δ)) ⊆ Q.biUnion bad := by
    intro seed hseed
    obtain ⟨-, S, hSQ, hfail⟩ := Finset.mem_filter.mp hseed
    exact Finset.mem_biUnion.mpr ⟨S, hSQ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfail⟩⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card (SupportFindSeed k m δ) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have h1 : (({seed : SupportFindSeed k m δ |
      ∃ S ∈ Q, ¬ IsSupportFindAnswer k (∑ i ∈ S, x i)
        (sfQuery (fun i ↦ sfEncode k m M δ seed (x i)) S)} :
      Finset (SupportFindSeed k m δ)).dens : ℝ) ≤ ∑ S ∈ Q, ((bad S).dens : ℝ) := by
    have hc : (({seed : SupportFindSeed k m δ |
        ∃ S ∈ Q, ¬ IsSupportFindAnswer k (∑ i ∈ S, x i)
          (sfQuery (fun i ↦ sfEncode k m M δ seed (x i)) S)} :
        Finset (SupportFindSeed k m δ)).card : ℝ) ≤ ∑ S ∈ Q, ((bad S).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast]
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hc hcard_pos.le
  calc _ ≤ ∑ S ∈ Q, ((bad S).dens : ℝ) := h1
    _ ≤ ∑ _S ∈ Q, δ := Finset.sum_le_sum fun S hSQ ↦ dens_sfQuery_err_le hδ0 hδ1 x S (hM S hSQ)
    _ = (Q.card : ℝ) * δ := by simp

/-! ### Exact and asymptotic bit-space bounds (`main.tex:213-220, 250-253`) -/

/-- Exact bit-length of one per-vector sketch `SupportFindVertexSketch k m M δ`. -/
noncomputable def sfVertexBits (k m M : ℕ) (δ : ℝ) : ℕ :=
  (sfLevels m + 1) * (2 * (32 * sfParam k δ)) * Nat.clog 2 (sfFieldPrime m M)

/-- Exact bit-length of the shared hash seed `SupportFindSeed k m δ`. -/
noncomputable def sfSeedBits (k m : ℕ) (δ : ℝ) : ℕ :=
  2 * sfDegree k δ * Nat.clog 2 (sfHashPrime m)

/-- Cardinality of `SupportFindVertexSketch k m M δ` is at most `2 ^ sfVertexBits k m M δ`. -/
theorem card_sfVertexSketch_le_two_pow (k m M : ℕ) (δ : ℝ) :
    Fintype.card (SupportFindVertexSketch k m M δ) ≤ 2 ^ sfVertexBits k m M δ := by
  unfold SupportFindVertexSketch sfVertexBits
  rw [Fintype.card_fun, Fintype.card_fin]
  have h1 := card_vandermondeSketch_le_two_pow (sfFieldPrime m M) (32 * sfParam k δ)
  calc (Fintype.card (Fin (2 * (32 * sfParam k δ)) → ZMod (sfFieldPrime m M))) ^ (sfLevels m + 1)
      ≤ (2 ^ (2 * (32 * sfParam k δ) * Nat.clog 2 (sfFieldPrime m M))) ^ (sfLevels m + 1) :=
        Nat.pow_le_pow_left h1 _
    _ = 2 ^ ((sfLevels m + 1) * (2 * (32 * sfParam k δ)) * Nat.clog 2 (sfFieldPrime m M)) := by
        rw [← pow_mul]; congr 1; ring

/-- Cardinality of `SupportFindSeed k m δ` is at most `2 ^ sfSeedBits k m δ`. -/
theorem card_sfSeed_le_two_pow (k m : ℕ) (δ : ℝ) :
    Fintype.card (SupportFindSeed k m δ) ≤ 2 ^ sfSeedBits k m δ := by
  unfold SupportFindSeed sfSeedBits
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, mul_comm (2 * sfDegree k δ), pow_mul (2 : ℕ)]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (sfHashPrime m)) _

/-- Monotonicity at `m = 1`: `sfVertexBits k 1 1 δ ≤ sfVertexBits k 2 1 δ`. -/
theorem sfVertexBits_one_le_two (k : ℕ) (δ : ℝ) :
    sfVertexBits k 1 1 δ ≤ sfVertexBits k 2 1 δ := by
  unfold sfVertexBits sfLevels sfFieldPrime
  have hp1 : choosePrime (max 1 1) ≤ 2 := choosePrime_le_two_mul (n := max 1 1) (by decide)
  have hp2 : 2 < choosePrime (max 2 1) := lt_choosePrime (max 2 1)
  have hclog : Nat.clog 2 (choosePrime (max 1 1)) ≤ Nat.clog 2 (choosePrime (max 2 1)) :=
    Nat.clog_mono_right 2 (by omega)
  exact Nat.mul_le_mul_left _ hclog

/-- Equality at `m = 1`: `sfSeedBits k 1 δ = sfSeedBits k 2 δ`. -/
theorem sfSeedBits_one_eq_two (k : ℕ) (δ : ℝ) :
    sfSeedBits k 1 δ = sfSeedBits k 2 δ := by
  unfold sfSeedBits sfHashPrime sfLevels
  rfl

/-- Helper: `Nat.clog 2 a ≤ 4 * Real.log a` for every `2 ≤ a`. -/
theorem nat_clog_two_le_four_mul_log {a : ℕ} (ha : 2 ≤ a) :
    (Nat.clog 2 a : ℝ) ≤ 4 * Real.log (a : ℝ) := by
  have hpred : 2 ^ (Nat.clog 2 a - 1) < a := Nat.pow_pred_clog_lt_self 2 (by omega)
  have hpos : 1 ≤ Nat.clog 2 a := Nat.clog_pos (by decide) (by omega)
  have hlog : Real.log ((2 ^ (Nat.clog 2 a - 1) : ℕ) : ℝ) ≤ Real.log (a : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hpred.le)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog_a_ge : (1 : ℝ) / 2 ≤ Real.log (a : ℝ) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast ha))
  have hc_sub : ((Nat.clog 2 a - 1 : ℕ) : ℝ) = (Nat.clog 2 a : ℝ) - 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_one]
  rw [hc_sub] at hlog
  have hge0 : (0 : ℝ) ≤ (Nat.clog 2 a : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ (Nat.clog 2 a : ℝ) := by exact_mod_cast hpos
    linarith
  nlinarith

/-- **Lemma 2.2 (asymptotic bit-space bound, `main.tex:213-220`)**: for any polynomial exponent
`c ≥ 1` bounding `M ≤ m ^ c`, there exists `C > 0` such that for all `1 ≤ k`, `1 ≤ n`, `2 ≤ m`,
`0 < δ < 1`, and `M ≤ m ^ c`:
* each per-vector sketch `sk(x_i)` uses at most `C * max k (log(1/δ)) * (log m)^2` bits;
* the total space (including the shared hash seed and all `n` per-vector sketches) is at most
  `C * max k (log(1/δ)) * n * (log m)^2` bits. -/
theorem lemma_find_support_space (c : ℕ) (hc : 1 ≤ c) :
    ∃ C > (0 : ℝ), ∀ {k n m M : ℕ} {δ : ℝ},
      1 ≤ k → 1 ≤ n → 2 ≤ m → 0 < δ → δ < 1 → M ≤ m ^ c →
      (sfVertexBits k m M δ : ℝ) ≤
        C * max (k : ℝ) (Real.log (1 / δ)) * (Real.log (m : ℝ)) ^ 2 ∧
      ((sfSeedBits k m δ + n * sfVertexBits k m M δ : ℕ) : ℝ) ≤
        C * max (k : ℝ) (Real.log (1 / δ)) * (n : ℝ) * (Real.log (m : ℝ)) ^ 2 := by
  refine ⟨1000000 * (c : ℝ), by positivity, fun {k n m M δ} hk hn hm hδ0 hδ1 hM ↦ ?_⟩
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogm : (1 : ℝ) / 2 ≤ Real.log (m : ℝ) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hm))
  have hm_eq : max m 2 = m := max_eq_left hm
  have hlevels : (sfLevels m + 1 : ℝ) ≤ 10 * Real.log (m : ℝ) := by
    unfold sfLevels
    rw [hm_eq]
    have hcl := nat_clog_two_le_four_mul_log hm
    push_cast
    linarith
  have hp_le : sfFieldPrime m M ≤ 2 * m ^ c := by
    have hmax_le : max m M ≤ m ^ c := by
      refine max_le ?_ hM
      calc m = m ^ 1 := (pow_one m).symm
        _ ≤ m ^ c := Nat.pow_le_pow_right (by omega) hc
    have hmax_pos : 1 ≤ max m M := by omega
    exact (choosePrime_le_two_mul hmax_pos).trans (Nat.mul_le_mul_left 2 hmax_le)
  have hclog_p : (Nat.clog 2 (sfFieldPrime m M) : ℝ) ≤ 8 * (c : ℝ) * Real.log (m : ℝ) := by
    have hp2 : 2 ≤ sfFieldPrime m M := (sfFieldPrime_prime m M).two_le
    have h1 := nat_clog_two_le_four_mul_log hp2
    have h2 : Real.log (sfFieldPrime m M : ℝ) ≤ Real.log ((2 * m ^ c : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hp_le)
    have h3 : Real.log ((2 * m ^ c : ℕ) : ℝ) = Real.log 2 + (c : ℝ) * Real.log (m : ℝ) := by
      push_cast
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hlog2_le : Real.log 2 ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hm)
    have hc_r : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    nlinarith
  have hq_le : sfHashPrime m ≤ 16 * m := by
    have h1 := sfHashPrime_le_two_pow_succ m
    have h2 := two_pow_sfLevels_lt m
    rw [hm_eq] at h2
    rw [pow_succ'] at h1
    omega
  have hclog_q : (Nat.clog 2 (sfHashPrime m) : ℝ) ≤ 20 * Real.log (m : ℝ) := by
    have hq2 : 2 ≤ sfHashPrime m := (sfHashPrime_prime m).two_le
    have h1 := nat_clog_two_le_four_mul_log hq2
    have h2 : Real.log (sfHashPrime m : ℝ) ≤ Real.log ((16 * m : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hq_le)
    have h3 : Real.log ((16 * m : ℕ) : ℝ) = 4 * Real.log 2 + Real.log (m : ℝ) := by
      push_cast
      rw [Real.log_mul (by norm_num) (by positivity),
        show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]
      ring
    have hlog2_le : Real.log 2 ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hm)
    linarith
  have ht_le := sfParam_le_mul_max hk hδ0 hδ1
  set T : ℝ := max (k : ℝ) (Real.log (1 / δ))
  have hT_pos : (0 : ℝ) < T := lt_of_lt_of_le (by exact_mod_cast hk : (0 : ℝ) < k) (le_max_left _ _)
  have hc_r : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hvtx : (sfVertexBits k m M δ : ℝ) ≤ 400000 * (c : ℝ) * T * (Real.log (m : ℝ)) ^ 2 := by
    unfold sfVertexBits
    push_cast
    have hprod : ((sfLevels m : ℝ) + 1) * (2 * (32 * (sfParam k δ : ℝ))) *
        (Nat.clog 2 (sfFieldPrime m M) : ℝ) ≤
        (10 * Real.log (m : ℝ)) * (2 * (32 * (72 * T))) * (8 * (c : ℝ) * Real.log (m : ℝ)) := by
      gcongr
    have hconst : (10 * Real.log (m : ℝ)) * (2 * (32 * (72 * T))) *
        (8 * (c : ℝ) * Real.log (m : ℝ)) =
        368640 * (c : ℝ) * T * (Real.log (m : ℝ)) ^ 2 := by ring
    linarith [hprod, hconst, mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ c) hT_pos.le)
      (sq_nonneg (Real.log (m : ℝ)))]
  have hseed : (sfSeedBits k m δ : ℝ) ≤ 50000 * (c : ℝ) * T * (Real.log (m : ℝ)) ^ 2 := by
    unfold sfSeedBits
    push_cast
    have hd_le : (sfDegree k δ : ℝ) ≤ (sfParam k δ : ℝ) := by
      have : sfDegree k δ ≤ sfParam k δ := by unfold sfDegree; omega
      exact_mod_cast this
    have hprod : 2 * (sfDegree k δ : ℝ) * (Nat.clog 2 (sfHashPrime m) : ℝ) ≤
        2 * (72 * T) * (20 * Real.log (m : ℝ)) := by
      gcongr
      exact hd_le.trans ht_le
    have hconst : 2 * (72 * T) * (20 * Real.log (m : ℝ)) = 2880 * T * Real.log (m : ℝ) := by ring
    have h1 : 2880 * T * Real.log (m : ℝ) ≤ 5760 * T * (Real.log (m : ℝ)) ^ 2 := by
      nlinarith [mul_nonneg hT_pos.le (by linarith : (0 : ℝ) ≤ Real.log (m : ℝ))]
    have h2 : 5760 * T * (Real.log (m : ℝ)) ^ 2 ≤
        50000 * (c : ℝ) * T * (Real.log (m : ℝ)) ^ 2 := by
      nlinarith [mul_nonneg hT_pos.le (sq_nonneg (Real.log (m : ℝ)))]
    linarith
  refine ⟨?_, ?_⟩
  · nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ c) hT_pos.le)
      (sq_nonneg (Real.log (m : ℝ)))]
  · push_cast
    have htot1 : (sfSeedBits k m δ : ℝ) + (n : ℝ) * (sfVertexBits k m M δ : ℝ) ≤
        50000 * (c : ℝ) * T * (Real.log (m : ℝ)) ^ 2 +
          (n : ℝ) * (400000 * (c : ℝ) * T * (Real.log (m : ℝ)) ^ 2) := by
      gcongr
    have hseed_n : 50000 * (c : ℝ) * T * (Real.log (m : ℝ)) ^ 2 ≤
        50000 * (c : ℝ) * T * (n : ℝ) * (Real.log (m : ℝ)) ^ 2 := by
      have hnn : 0 ≤ 50000 * (c : ℝ) * T * (Real.log (m : ℝ)) ^ 2 := by positivity
      calc 50000 * (c : ℝ) * T * (Real.log (m : ℝ)) ^ 2
          = 50000 * (c : ℝ) * T * (Real.log (m : ℝ)) ^ 2 * 1 := (mul_one _).symm
        _ ≤ 50000 * (c : ℝ) * T * (Real.log (m : ℝ)) ^ 2 * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hn_r hnn
        _ = 50000 * (c : ℝ) * T * (n : ℝ) * (Real.log (m : ℝ)) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ c)
      (mul_nonneg hT_pos.le (by positivity : (0 : ℝ) ≤ n))) (sq_nonneg (Real.log (m : ℝ)))]

/-- **Lemma 2.2** (`lem:find_support`, `main.tex:213-220`): combined statement packaging the
linear per-vector sketch, dynamic update law, single-query error guarantee, and `O(t * log^2 m)`
per-vector / `O(t * n * log^2 m)` total bit-space bounds. -/
theorem lemma_find_support (c : ℕ) (hc : 1 ≤ c) :
    ∃ C > (0 : ℝ), ∀ {k n m M : ℕ} {δ : ℝ},
      1 ≤ k → 1 ≤ n → 2 ≤ m → 0 < δ → δ < 1 → M ≤ m ^ c →
      -- (1) Bit-space bounds for each per-vector sketch and for the full sketch (with seed)
      (Fintype.card (SupportFindVertexSketch k m M δ) ≤ 2 ^ sfVertexBits k m M δ ∧
        (sfVertexBits k m M δ : ℝ) ≤
          C * max (k : ℝ) (Real.log (1 / δ)) * (Real.log (m : ℝ)) ^ 2 ∧
        Fintype.card (SupportFindSeed k m δ × (Fin n → SupportFindVertexSketch k m M δ)) ≤
          2 ^ (sfSeedBits k m δ + n * sfVertexBits k m M δ) ∧
        ((sfSeedBits k m δ + n * sfVertexBits k m M δ : ℕ) : ℝ) ≤
          C * max (k : ℝ) (Real.log (1 / δ)) * (n : ℝ) * (Real.log (m : ℝ)) ^ 2) ∧
      -- (2) Stream-update linearity and query correctness with probability ≥ 1 - δ
      (∀ (s : List (VectorUpdate n m)) (S : Finset (Fin n)),
        (∀ e, |(∑ i ∈ S, applyVectorUpdates s i) e| ≤ (M : ℤ)) →
        (Finset.dens {seed : SupportFindSeed k m δ |
          ¬ IsSupportFindAnswer k (∑ i ∈ S, applyVectorUpdates s i)
            (sfQuery (s.foldl (sfUpdate (M := M) seed) 0) S)} : ℝ) ≤ δ) := by
  obtain ⟨C, hCpos, hC⟩ := lemma_find_support_space c hc
  refine ⟨C, hCpos, fun {k n m M δ} hk hn hm hδ0 hδ1 hM ↦ ?_⟩
  obtain ⟨hvtx_bits, htot_bits⟩ := hC hk hn hm hδ0 hδ1 hM
  refine ⟨⟨card_sfVertexSketch_le_two_pow k m M δ, hvtx_bits, ?_, htot_bits⟩, ?_⟩
  · rw [Fintype.card_prod, pow_add]
    refine Nat.mul_le_mul (card_sfSeed_le_two_pow k m δ) ?_
    rw [Fintype.card_fun, Fintype.card_fin]
    calc (Fintype.card (SupportFindVertexSketch k m M δ)) ^ n
        ≤ (2 ^ sfVertexBits k m M δ) ^ n :=
          Nat.pow_le_pow_left (card_sfVertexSketch_le_two_pow k m M δ) n
      _ = 2 ^ (n * sfVertexBits k m M δ) := by rw [← pow_mul, mul_comm]
  · intro s S hbound
    simp_rw [foldl_sfUpdate_eq]
    exact dens_sfQuery_err_le hδ0 hδ1 (applyVectorUpdates s) S hbound

end Papers.arxiv_2510_16336
