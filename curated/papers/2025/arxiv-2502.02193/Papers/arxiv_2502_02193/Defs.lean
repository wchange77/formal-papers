module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Walther, Wejdene Mansour, Johann
   Maximilian Zollner, Martin Werner, "Extending the Applicability of Bloom Filters by Relaxing
   their Parameter Constraints", arXiv:2502.02193, https://arxiv.org/abs/2502.02193, DOI:
   https://doi.org/10.1007/978-3-032-05727-3_2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Relaxed-Parameter Bloom Filters (`arXiv:2502.02193`)

Core mathematical definitions and basic API for the paper
*"Extending the Applicability of Bloom Filters by Relaxing their Parameter Constraints"*
by Paul Walther, Wejdene Mansour, Johann Maximilian Zollner, and Martin Werner (`arXiv:2502.02193`).

## Main definitions

* `BloomFilter`: standard Bloom filter of length `m` with `k` hash functions (Section 2).
* `fpRateExact`, `fpRateExp`, `fractionOfZerosExp`, `optimalK`, `optimalKExact`: continuous
  false positive rate formulas and optimal hash counts (Section 2, Equations (1)–(2)).
* `ProbActivatedHash`: probabilistically activated hash function (Definition 1,
  `def:probhashfunc`).
* `RationalBloomFilter`, `RationalBloomFilter.ofThreshold`, `RationalBloomFilter.ofReusedHash`:
  Rational Bloom Filter (Definition 2) and its hash-threshold realization (Algorithm 1,
  `alg:rationalbloom`).
-/

public section

namespace Papers.arxiv_2502_02193

/-! ### Bit arrays and standard Bloom filters (Section 2) -/

/-- The all-zero bit array of length `m` representing an empty Bloom filter (Section 2). -/
@[expose] def emptyBitArray (m : ℕ) : Fin m → Bool := fun _ ↦ false

@[simp]
theorem emptyBitArray_apply (m : ℕ) (i : Fin m) : emptyBitArray m i = false := rfl

/-- Pointwise monotonicity order on bit arrays: `bits₁` is dominated by `bits₂` if every `true`
bit of `bits₁` is also `true` in `bits₂`. -/
def BitArrayLe {m : ℕ} (bits₁ bits₂ : Fin m → Bool) : Prop :=
  ∀ i : Fin m, bits₁ i = true → bits₂ i = true

theorem bitArrayLe_iff {m : ℕ} {bits₁ bits₂ : Fin m → Bool} :
    BitArrayLe bits₁ bits₂ ↔ ∀ i : Fin m, bits₁ i = true → bits₂ i = true := Iff.rfl

theorem bitArrayLe_refl {m : ℕ} (bits : Fin m → Bool) : BitArrayLe bits bits :=
  fun _ h ↦ h

theorem bitArrayLe_trans {m : ℕ} {b₁ b₂ b₃ : Fin m → Bool}
    (h₁₂ : BitArrayLe b₁ b₂) (h₂₃ : BitArrayLe b₂ b₃) : BitArrayLe b₁ b₃ :=
  fun i hi ↦ h₂₃ i (h₁₂ i hi)

/-- A standard Bloom filter of length `m` using `k` hash functions mapping elements of `α`
into bit positions `Fin m` (Section 2). -/
@[ext]
structure BloomFilter (α : Type*) (m k : ℕ) where
  /-- The `k` hash functions mapping input elements to array indices `{0, ..., m - 1}`. -/
  hashes : Fin k → α → Fin m

namespace BloomFilter

variable {α : Type*} {m k : ℕ}

/-- Insert a single element `x` into bit array `bits` by setting all `k` hashed positions to
`true` (Section 2). -/
def insert (bf : BloomFilter α m k) (bits : Fin m → Bool) (x : α) : Fin m → Bool :=
  fun i ↦ bits i || decide (∃ j : Fin k, bf.hashes j x = i)

/-- Insert a list of elements sequentially starting from the empty all-zero bit array. -/
def insertList (bf : BloomFilter α m k) (xs : List α) : Fin m → Bool :=
  xs.foldl bf.insert (emptyBitArray m)

/-- Insert a finite set of elements `S` into an empty Bloom filter. -/
noncomputable def insertSet (bf : BloomFilter α m k) (S : Finset α) : Fin m → Bool :=
  fun i ↦ by
    classical
    exact decide (∃ x ∈ S, ∃ j : Fin k, bf.hashes j x = i)

/-- Query whether `x` is reported as a member by bit array `bits`: returns `true` iff every
hashed position `bf.hashes j x` is set to `true` (Section 2). -/
def query (bf : BloomFilter α m k) (bits : Fin m → Bool) (x : α) : Bool :=
  decide (∀ j : Fin k, bits (bf.hashes j x) = true)

theorem insert_apply_eq_true_iff (bf : BloomFilter α m k) (bits : Fin m → Bool)
    (x : α) (i : Fin m) :
    bf.insert bits x i = true ↔ bits i = true ∨ ∃ j : Fin k, bf.hashes j x = i := by
  simp [insert]

theorem insert_mono (bf : BloomFilter α m k) (bits : Fin m → Bool) (x : α) :
    BitArrayLe bits (bf.insert bits x) := by
  intro i hi
  rw [insert_apply_eq_true_iff]
  exact Or.inl hi

theorem insert_set_hash (bf : BloomFilter α m k) (bits : Fin m → Bool)
    (x : α) (j : Fin k) :
    bf.insert bits x (bf.hashes j x) = true := by
  rw [insert_apply_eq_true_iff]
  exact Or.inr ⟨j, rfl⟩

theorem foldl_insert_eq_true_iff (bf : BloomFilter α m k) (bits : Fin m → Bool)
    (xs : List α) (i : Fin m) :
    xs.foldl bf.insert bits i = true ↔
      bits i = true ∨ ∃ x ∈ xs, ∃ j : Fin k, bf.hashes j x = i := by
  induction xs generalizing bits with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, ih, insert_apply_eq_true_iff, List.mem_cons]
    constructor
    · rintro ((h | ⟨j, hj⟩) | ⟨x, hx, j, hj⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, Or.inl rfl, j, hj⟩
      · exact Or.inr ⟨x, Or.inr hx, j, hj⟩
    · rintro (h | ⟨x, rfl | hx, j, hj⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨j, hj⟩)
      · exact Or.inr ⟨x, hx, j, hj⟩

theorem insertList_eq_true_iff (bf : BloomFilter α m k) (xs : List α) (i : Fin m) :
    bf.insertList xs i = true ↔ ∃ x ∈ xs, ∃ j : Fin k, bf.hashes j x = i := by
  rw [insertList, foldl_insert_eq_true_iff]
  simp

theorem insertSet_eq_true_iff (bf : BloomFilter α m k) (S : Finset α) (i : Fin m) :
    bf.insertSet S i = true ↔ ∃ x ∈ S, ∃ j : Fin k, bf.hashes j x = i := by
  classical
  simp [insertSet]

theorem insertList_eq_insertSet [DecidableEq α] (bf : BloomFilter α m k) (xs : List α) :
    bf.insertList xs = bf.insertSet xs.toFinset := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [insertList_eq_true_iff, insertSet_eq_true_iff]
  simp

theorem query_eq_true_iff (bf : BloomFilter α m k) (bits : Fin m → Bool) (x : α) :
    bf.query bits x = true ↔ ∀ j : Fin k, bits (bf.hashes j x) = true := by
  simp [query]

theorem query_mono (bf : BloomFilter α m k) {b₁ b₂ : Fin m → Bool}
    (hle : BitArrayLe b₁ b₂) {x : α} (hq : bf.query b₁ x = true) :
    bf.query b₂ x = true := by
  rw [query_eq_true_iff] at hq ⊢
  exact fun j ↦ hle _ (hq j)

/-- A standard Bloom filter has no false negatives on any inserted set `S` (Section 2). -/
theorem no_false_negatives (bf : BloomFilter α m k) (S : Finset α) {x : α} (hx : x ∈ S) :
    bf.query (bf.insertSet S) x = true := by
  rw [query_eq_true_iff]
  intro j
  rw [insertSet_eq_true_iff]
  exact ⟨x, hx, j, rfl⟩

/-- A standard Bloom filter has no false negatives on any inserted list `xs` (Section 2). -/
theorem no_false_negatives_list (bf : BloomFilter α m k) (xs : List α) {x : α} (hx : x ∈ xs) :
    bf.query (bf.insertList xs) x = true := by
  rw [query_eq_true_iff]
  intro j
  rw [insertList_eq_true_iff]
  exact ⟨x, hx, j, rfl⟩

end BloomFilter

/-- Equation (3) (`eq:modulo`): for power-of-two filter length `m = 2 ^ c`, taking modulo `2 ^ c`
equals bitwise AND with `2 ^ c - 1`. -/
theorem hash_mod_two_pow_eq_and (h c : ℕ) : h % 2 ^ c = h &&& (2 ^ c - 1) :=
  (Nat.and_two_pow_sub_one_eq_mod h c).symm

/-! ### Continuous false positive rate formulas (Section 2, Equations (1)–(2)) -/

/-- The exponential approximation of the fraction of zero bits after inserting `n` elements with
`k` hash functions into a filter of length `m` (Section 2). -/
@[expose] noncomputable def fractionOfZerosExp (m n k : ℝ) : ℝ :=
  Real.exp (-(k * n / m))

/-- The continuous exponential Bloom filter false positive rate formula
`p_FP(m, n, k) = (1 - exp(-k * n / m)) ^ k` (Equation (1), `eq:fp_rate`). -/
@[expose] noncomputable def fpRateExp (m n k : ℝ) : ℝ :=
  (1 - Real.exp (-(k * n / m))) ^ k

/-- The continuous finite-`m` exact-base Bloom filter false positive rate formula
`p_FP(m, n, k) = (1 - (1 - 1 / m) ^ (k * n)) ^ k` (Equation (1), `eq:fp_rate`). -/
@[expose] noncomputable def fpRateExact (m n k : ℝ) : ℝ :=
  (1 - (1 - 1 / m) ^ (k * n)) ^ k

/-- The asymptotic optimal number of hash functions `k* = (m / n) * ln 2` minimizing
`fpRateExp` (Equation (2), `eq:optimalk`). -/
@[expose] noncomputable def optimalK (m n : ℝ) : ℝ :=
  m / n * Real.log 2

/-- The exact minimizer `k*_exact = ln 2 / (-n * ln(1 - 1 / m))` of `fpRateExact` for `m > 1`
and `n > 0`. -/
@[expose] noncomputable def optimalKExact (m n : ℝ) : ℝ :=
  Real.log 2 / (-(n * Real.log (1 - 1 / m)))

theorem optimalK_pos {m n : ℝ} (hm : 0 < m) (hn : 0 < n) : 0 < optimalK m n := by
  unfold optimalK
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

/-- Express `optimalK m n` as `ln 2 / (n / m)`. -/
theorem optimalK_eq_log_div_rate {m n : ℝ} (hm : m ≠ 0) (hn : n ≠ 0) :
    Real.log 2 / (n / m) = optimalK m n := by
  unfold optimalK
  field_simp [hm, hn]

/-- Express `optimalK m n` as a linear multiple `(ln 2 / n) * m` of filter length `m`. -/
theorem optimalK_eq_density_mul (m n : ℝ) : optimalK m n = (Real.log 2 / n) * m := by
  unfold optimalK
  ring

/-- Additive scaling of `optimalK` over zero length. -/
@[simp]
theorem optimalK_zero (n : ℝ) : optimalK 0 n = 0 := by
  simp [optimalK]

/-- Additivity of `optimalK` in filter length `m`. -/
theorem optimalK_add (m₁ m₂ n : ℝ) : optimalK (m₁ + m₂) n = optimalK m₁ n + optimalK m₂ n := by
  unfold optimalK
  ring

/-- Equation (10): the sum of optimal block hash counts `optimalK (ms j) n` equals
`optimalK (∑ j, ms j) n`. -/
theorem sum_optimalK_eq {ι : Type*} (s : Finset ι) (ms : ι → ℝ) (n : ℝ) :
    ∑ j ∈ s, optimalK (ms j) n = optimalK (∑ j ∈ s, ms j) n := by
  unfold optimalK
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.sum_mul]

/-- Rewrite `fpRateExp m n k` using the rate `n / m`. -/
theorem fpRateExp_eq_rate (m n k : ℝ) :
    fpRateExp m n k = (1 - Real.exp (-(n / m * k))) ^ k := by
  unfold fpRateExp
  congr 3
  ring

/-- Specialization of `fpRateExp` to `k = 1` hash function. -/
theorem fpRateExp_one (m n : ℝ) : fpRateExp m n 1 = 1 - Real.exp (-(n / m)) := by
  unfold fpRateExp
  rw [one_mul, Real.rpow_one]

/-- Specialization of `fpRateExp` to `k = 2` hash functions. -/
theorem fpRateExp_two (m n : ℝ) : fpRateExp m n 2 = (1 - Real.exp (-(2 * n / m))) ^ 2 := by
  unfold fpRateExp
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Rewrite `fpRateExact m n k` in exponential form for `m > 1`. -/
theorem fpRateExact_eq_exp_form {m n k : ℝ} (hm : 1 < m) :
    fpRateExact m n k = (1 - Real.exp (-((-(n * Real.log (1 - 1 / m))) * k))) ^ k := by
  unfold fpRateExact
  have h1 : 0 < 1 - 1 / m := by
    have : 1 / m < 1 := (div_lt_one (by linarith)).2 hm
    linarith
  rw [Real.rpow_def_of_pos h1]
  congr 3
  ring

/-- Express `fpRateExp` in terms of `fractionOfZerosExp`. -/
theorem fpRateExp_eq_one_sub_foz (m n k : ℝ) :
    fpRateExp m n k = (1 - fractionOfZerosExp m n k) ^ k := rfl

theorem fractionOfZerosExp_optimalK {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    fractionOfZerosExp m n (optimalK m n) = 1 / 2 := by
  unfold fractionOfZerosExp optimalK
  have hm0 : m ≠ 0 := hm.ne'
  have hn0 : n ≠ 0 := hn.ne'
  have harg : -(m / n * Real.log 2 * n / m) = -Real.log 2 := by
    field_simp [hm0, hn0]
  rw [harg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]

theorem fpRateExp_optimalK {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    fpRateExp m n (optimalK m n) = (1 / 2 : ℝ) ^ optimalK m n := by
  unfold fpRateExp
  have hfoz : Real.exp (-(optimalK m n * n / m)) = 1 / 2 := fractionOfZerosExp_optimalK hm hn
  rw [hfoz]
  norm_num

theorem optimalKExact_pos {m n : ℝ} (hm : 1 < m) (hn : 0 < n) : 0 < optimalKExact m n := by
  unfold optimalKExact
  have h1 : 0 < 1 - 1 / m := by
    have : 1 / m < 1 := (div_lt_one (by linarith)).2 hm
    linarith
  have h2 : 1 - 1 / m < 1 := by
    have : 0 < 1 / m := by positivity
    linarith
  have hlog_neg : Real.log (1 - 1 / m) < 0 := Real.log_neg h1 h2
  have hdenom : 0 < -(n * Real.log (1 - 1 / m)) := by nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact div_pos hlog2 hdenom

theorem fpRateExp_le_fpRateExact {m n k : ℝ} (hm : 1 < m) (hn : 0 ≤ n) (hk : 0 ≤ k) :
    fpRateExp m n k ≤ fpRateExact m n k := by
  unfold fpRateExp fpRateExact
  have hbase_pos : 0 < 1 - 1 / m := by
    have : 1 / m < 1 := (div_lt_one (by linarith)).2 hm
    linarith
  have hlog_le : Real.log (1 - 1 / m) ≤ -(1 / m) := by
    have := Real.log_le_sub_one_of_pos hbase_pos
    linarith
  have hexp_le : (1 - 1 / m) ^ (k * n) ≤ Real.exp (-(k * n / m)) := by
    rw [Real.rpow_def_of_pos hbase_pos]
    apply Real.exp_le_exp.mpr
    have hkn : 0 ≤ k * n := mul_nonneg hk hn
    calc
      Real.log (1 - 1 / m) * (k * n) ≤ -(1 / m) * (k * n) :=
        mul_le_mul_of_nonneg_right hlog_le hkn
      _ = -(k * n / m) := by ring
  have hsub_nonneg : 0 ≤ 1 - Real.exp (-(k * n / m)) := by
    have harg : -(k * n / m) ≤ 0 := by
      have hm0 : 0 < m := by linarith
      have : 0 ≤ k * n / m := by positivity
      linarith
    have : Real.exp (-(k * n / m)) ≤ 1 := Real.exp_le_one_iff.mpr harg
    linarith
  exact Real.rpow_le_rpow hsub_nonneg (by linarith) hk

/-! ### Probabilistically activated hash functions and Rational Bloom Filters (Section 3) -/

/-- Definition 1 (`def:probhashfunc`): a probabilistically activated hash function with
activation probability `prob ∈ [0, 1]` and an element-deterministic activation predicate
`activate : α → Bool`. -/
@[ext]
structure ProbActivatedHash (α : Type*) (m : ℕ) where
  /-- The underlying hash function mapping elements to filter slots `Fin m`. -/
  hash : α → Fin m
  /-- The nominal activation probability `p_activation ∈ [0, 1]`. -/
  prob : ℝ
  /-- Nonnegativity of activation probability (`0 ≤ p_activation`). -/
  prob_nonneg : 0 ≤ prob
  /-- Upper bound on activation probability (`p_activation ≤ 1`). -/
  prob_le_one : prob ≤ 1
  /-- Deterministic activation decision for each input element `x`. -/
  activate : α → Bool

/-- Definition 2: a Rational Bloom Filter (RBF) of bit-array length `m` and real hash count
`k > 0`, consisting of `⌊k⌋₊` always-applied hash functions and one probabilistically activated
hash function with activation probability `k - ⌊k⌋₊`. -/
@[ext]
structure RationalBloomFilter (α : Type*) (m : ℕ) (k : ℝ) where
  /-- Positivity of the rational/real hash count (`k ∈ ℝ⁺`). -/
  k_pos : 0 < k
  /-- The `⌊k⌋₊` always-applied hash functions `H₁, ..., H_{⌊k⌋}`. -/
  baseHashes : Fin ⌊k⌋₊ → α → Fin m
  /-- The probabilistically activated hash function `H_{⌊k⌋ + 1}`. -/
  extraHash : ProbActivatedHash α m
  /-- The activation probability matches the fractional part `k - ⌊k⌋₊`. -/
  prob_eq : extraHash.prob = k - (⌊k⌋₊ : ℝ)

namespace RationalBloomFilter

variable {α : Type*} {m : ℕ} {k : ℝ}

/-- The underlying standard Bloom filter formed by the `⌊k⌋₊` always-applied hash functions. -/
noncomputable def toBaseFilter (rbf : RationalBloomFilter α m k) : BloomFilter α m ⌊k⌋₊ :=
  ⟨rbf.baseHashes⟩

@[simp]
theorem toBaseFilter_hashes (rbf : RationalBloomFilter α m k) :
    rbf.toBaseFilter.hashes = rbf.baseHashes := by rfl

/-- Insert a single element `x` into bit array `bits` following Definition 2 / Algorithm 1:
always set the `⌊k⌋₊` base hashes, and set the extra hash iff `extraHash.activate x = true`. -/
noncomputable def insert (rbf : RationalBloomFilter α m k) (bits : Fin m → Bool)
    (x : α) : Fin m → Bool :=
  fun i ↦
    bits i || decide (∃ j : Fin ⌊k⌋₊, rbf.baseHashes j x = i) ||
      (rbf.extraHash.activate x && decide (rbf.extraHash.hash x = i))

/-- Insert a list of elements sequentially starting from the empty bit array. -/
noncomputable def insertList (rbf : RationalBloomFilter α m k) (xs : List α) : Fin m → Bool :=
  xs.foldl rbf.insert (emptyBitArray m)

/-- Insert a finite set of elements `S` into an empty Rational Bloom Filter. -/
noncomputable def insertSet (rbf : RationalBloomFilter α m k) (S : Finset α) : Fin m → Bool :=
  fun i ↦ by
    classical
    exact decide (∃ x ∈ S, (∃ j : Fin ⌊k⌋₊, rbf.baseHashes j x = i) ∨
      (rbf.extraHash.activate x = true ∧ rbf.extraHash.hash x = i))

/-- Query whether `x` is reported as present in `bits`: checks all `⌊k⌋₊` always-applied hashes
and, if `extraHash.activate x = true`, also checks `extraHash.hash x`. -/
noncomputable def query (rbf : RationalBloomFilter α m k) (bits : Fin m → Bool) (x : α) : Bool :=
  decide (∀ j : Fin ⌊k⌋₊, bits (rbf.baseHashes j x) = true) &&
    (!rbf.extraHash.activate x || bits (rbf.extraHash.hash x))

theorem insert_apply_eq_true_iff (rbf : RationalBloomFilter α m k) (bits : Fin m → Bool)
    (x : α) (i : Fin m) :
    rbf.insert bits x i = true ↔
      bits i = true ∨ (∃ j : Fin ⌊k⌋₊, rbf.baseHashes j x = i) ∨
        (rbf.extraHash.activate x = true ∧ rbf.extraHash.hash x = i) := by
  simp [insert, or_assoc]

theorem foldl_insert_eq_true_iff (rbf : RationalBloomFilter α m k) (bits : Fin m → Bool)
    (xs : List α) (i : Fin m) :
    xs.foldl rbf.insert bits i = true ↔
      bits i = true ∨
        ∃ x ∈ xs, (∃ j : Fin ⌊k⌋₊, rbf.baseHashes j x = i) ∨
          (rbf.extraHash.activate x = true ∧ rbf.extraHash.hash x = i) := by
  induction xs generalizing bits with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, ih, insert_apply_eq_true_iff, List.mem_cons]
    constructor
    · rintro ((h | h' | h'') | ⟨x, hx, hrest⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, Or.inl rfl, Or.inl h'⟩
      · exact Or.inr ⟨a, Or.inl rfl, Or.inr h''⟩
      · exact Or.inr ⟨x, Or.inr hx, hrest⟩
    · rintro (h | ⟨x, rfl | hx, h1 | h2⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inl (Or.inr (Or.inr h2))
      · exact Or.inr ⟨x, hx, Or.inl h1⟩
      · exact Or.inr ⟨x, hx, Or.inr h2⟩

theorem insertList_eq_true_iff (rbf : RationalBloomFilter α m k) (xs : List α) (i : Fin m) :
    rbf.insertList xs i = true ↔
      ∃ x ∈ xs, (∃ j : Fin ⌊k⌋₊, rbf.baseHashes j x = i) ∨
        (rbf.extraHash.activate x = true ∧ rbf.extraHash.hash x = i) := by
  rw [insertList, foldl_insert_eq_true_iff]
  simp

theorem insertSet_eq_true_iff (rbf : RationalBloomFilter α m k) (S : Finset α) (i : Fin m) :
    rbf.insertSet S i = true ↔
      ∃ x ∈ S, (∃ j : Fin ⌊k⌋₊, rbf.baseHashes j x = i) ∨
        (rbf.extraHash.activate x = true ∧ rbf.extraHash.hash x = i) := by
  classical
  simp [insertSet]

theorem query_eq_true_iff (rbf : RationalBloomFilter α m k) (bits : Fin m → Bool) (x : α) :
    rbf.query bits x = true ↔
      (∀ j : Fin ⌊k⌋₊, bits (rbf.baseHashes j x) = true) ∧
        (rbf.extraHash.activate x = true → bits (rbf.extraHash.hash x) = true) := by
  cases ha : rbf.extraHash.activate x <;> simp [query, ha]

/-- Algorithm 1 (`alg:rationalbloom`): construct an RBF whose activation decision compares a
deterministic hash `decisionHash x : Fin m` against `(k - ⌊k⌋₊) * m`. -/
noncomputable def ofThreshold (hk : 0 < k) (baseHashes : Fin ⌊k⌋₊ → α → Fin m)
    (extraHashFn : α → Fin m) (decisionHash : α → Fin m) :
    RationalBloomFilter α m k where
  k_pos := hk
  baseHashes := baseHashes
  extraHash := {
    hash := extraHashFn
    prob := k - (⌊k⌋₊ : ℝ)
    prob_nonneg := sub_nonneg.mpr (Nat.floor_le hk.le)
    prob_le_one := by
      have hlt : k < (⌊k⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one k
      linarith
    activate := fun x ↦ by
      classical
      exact decide ((decisionHash x : ℝ) < (k - (⌊k⌋₊ : ℝ)) * (m : ℝ))
  }
  prob_eq := rfl

/-- Algorithm 1, Line 6 (`H_r(x) = H_{⌊k⌋}(x)`): when `1 ≤ k`, reuse the last always-applied
hash function `baseHashes ⟨⌊k⌋₊ - 1, _⟩` as the activation decision hash. -/
noncomputable def ofReusedHash (hk : 1 ≤ k) (baseHashes : Fin ⌊k⌋₊ → α → Fin m)
    (extraHashFn : α → Fin m) : RationalBloomFilter α m k :=
  have hfl : 0 < ⌊k⌋₊ := Nat.floor_pos.mpr hk
  ofThreshold (by linarith) baseHashes extraHashFn
    (baseHashes ⟨⌊k⌋₊ - 1, Nat.sub_lt hfl Nat.zero_lt_one⟩)

theorem ofThreshold_activate_eq_true_iff (hk : 0 < k) (baseHashes : Fin ⌊k⌋₊ → α → Fin m)
    (extraHashFn decisionHash : α → Fin m) (x : α) :
    (ofThreshold hk baseHashes extraHashFn decisionHash).extraHash.activate x = true ↔
      (decisionHash x : ℝ) < (k - (⌊k⌋₊ : ℝ)) * (m : ℝ) := by
  classical
  simp [ofThreshold]

@[simp]
theorem ofThreshold_baseHashes (hk : 0 < k) (baseHashes : Fin ⌊k⌋₊ → α → Fin m)
    (extraHashFn decisionHash : α → Fin m) :
    (ofThreshold hk baseHashes extraHashFn decisionHash).baseHashes = baseHashes := by rfl

@[simp]
theorem ofThreshold_extraHash_hash (hk : 0 < k) (baseHashes : Fin ⌊k⌋₊ → α → Fin m)
    (extraHashFn decisionHash : α → Fin m) :
    (ofThreshold hk baseHashes extraHashFn decisionHash).extraHash.hash = extraHashFn := by rfl

@[simp]
theorem ofReusedHash_baseHashes (hk : 1 ≤ k) (baseHashes : Fin ⌊k⌋₊ → α → Fin m)
    (extraHashFn : α → Fin m) :
    (ofReusedHash hk baseHashes extraHashFn).baseHashes = baseHashes := by rfl

@[simp]
theorem ofReusedHash_extraHash_hash (hk : 1 ≤ k) (baseHashes : Fin ⌊k⌋₊ → α → Fin m)
    (extraHashFn : α → Fin m) :
    (ofReusedHash hk baseHashes extraHashFn).extraHash.hash = extraHashFn := by rfl

theorem ofReusedHash_activate_eq_true_iff (hk : 1 ≤ k) (baseHashes : Fin ⌊k⌋₊ → α → Fin m)
    (extraHashFn : α → Fin m) (x : α) :
    (ofReusedHash hk baseHashes extraHashFn).extraHash.activate x = true ↔
      (baseHashes ⟨⌊k⌋₊ - 1, Nat.sub_lt (Nat.floor_pos.mpr hk) Nat.zero_lt_one⟩ x : ℝ) <
        (k - (⌊k⌋₊ : ℝ)) * (m : ℝ) := by
  exact ofThreshold_activate_eq_true_iff _ _ _ _ x

end RationalBloomFilter

end Papers.arxiv_2502_02193
