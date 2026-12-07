module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Kosolobov, "Efficiency of ANS Entropy Encoders", arXiv:2201.02514 (v4),
https://arxiv.org/abs/2201.02514. Original paper copyright (c) 2022 Dmitry Kosolobov, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.VecNotation

/-!
# Preliminaries and General ANS State-Telescoping Inequalities

This module formalizes Section 2 ("Preliminaries") and the general state-telescoping and
single-step bit-growth inequalities from Section 4.1 of Dmitry Kosolobov's paper
*"Efficiency of ANS Entropy Encoders"* (`arXiv:2201.02514v4`).

Given an alphabet `[0..σ)` represented by `Fin σ`, a sequence `s : List (Fin σ)` of length `n`,
and symbol frequencies `f : Fin σ → ℕ`, we define:
* occurrence counts `seqFreq`, empirical probabilities `empiricalProb`, the empirical probability
  mass function `empiricalPMF : PMF (Fin σ)`, cumulative frequencies `cumFreq`
  (`c_a = ∑_{a' < a} f_{a'}`), and symbol lookup `findSymbol` inverting the partition of
  `[0..∑_a f_a)` into half-open intervals `[c_a..c_a + f_a)`;
* the information-theoretic entropy lower bound `entropyFormula` (Equation `(1)`), per-symbol
  contributions `entropyTerm`, encoding `redundancy`, and the exact bridge
  `entropyFormula_eq_mul_pmfEntropyBase` to `InformationTheory.pmfEntropyBase 2` from
  `PaperLib.InformationTheory.Entropy.SourceCoding`;
* the base-2 logarithmic inequalities used in the redundancy analysis, the ceiling bit-length
  bound `ceil_logb_two_lt_logb_two_add_one`, the single-step bit-increase bound
  `logb_two_mul_pow_add_sub_le` (Equation `(8)`), and the state-telescoping inequality
  `logb_two_foldl_le_sum_add` (Equation `(7)`).

## Main declarations

* `Papers.arxiv_2201_02514.seqFreq`, `Papers.arxiv_2201_02514.sum_seqFreq_eq_length`,
  `Papers.arxiv_2201_02514.seqFreq_pos_of_mem`
* `Papers.arxiv_2201_02514.empiricalProb`, `Papers.arxiv_2201_02514.sum_empiricalProb_eq_one`,
  `Papers.arxiv_2201_02514.empiricalPMF`,
  `Papers.arxiv_2201_02514.entropyFormula_eq_mul_pmfEntropyBase`
* `Papers.arxiv_2201_02514.cumFreq`, `Papers.arxiv_2201_02514.disjoint_Ico_cumFreq`,
  `Papers.arxiv_2201_02514.biUnion_Ico_cumFreq`
* `Papers.arxiv_2201_02514.findSymbol`, `Papers.arxiv_2201_02514.findSymbol_eq_iff`,
  `Papers.arxiv_2201_02514.findSymbol_cumFreq_add`
* `Papers.arxiv_2201_02514.entropyTerm`, `Papers.arxiv_2201_02514.entropyFormula`,
  `Papers.arxiv_2201_02514.redundancy`
* `Papers.arxiv_2201_02514.logb_two_one_add_le`,
  `Papers.arxiv_2201_02514.neg_div_one_sub_mul_logb_exp_le_logb_one_sub`,
  `Papers.arxiv_2201_02514.neg_logb_exp_div_inv_sub_one_le_logb_one_sub`
* `Papers.arxiv_2201_02514.ceil_logb_two_lt_logb_two_add_one`,
  `Papers.arxiv_2201_02514.logb_two_mul_pow_add_sub_le`,
  `Papers.arxiv_2201_02514.logb_two_foldl_le_sum_add`

## Source correspondence

* Section 2, Equation `(1)` (`\label{eq:entropy}`):
  `Papers.arxiv_2201_02514.entropyFormula`,
  `Papers.arxiv_2201_02514.entropyTerm`, `Papers.arxiv_2201_02514.redundancy`,
  `Papers.arxiv_2201_02514.empiricalPMF`,
  `Papers.arxiv_2201_02514.entropyFormula_eq_mul_pmfEntropyBase`
* Section 2, cumulative frequencies `c_a`: `Papers.arxiv_2201_02514.cumFreq`,
  `Papers.arxiv_2201_02514.biUnion_Ico_cumFreq`, `Papers.arxiv_2201_02514.findSymbol`
* Section 2, logarithmic inequalities: `Papers.arxiv_2201_02514.logb_two_one_add_le`,
  `Papers.arxiv_2201_02514.neg_div_one_sub_mul_logb_exp_le_logb_one_sub`,
  `Papers.arxiv_2201_02514.neg_logb_exp_div_inv_sub_one_le_logb_one_sub`
* Section 4, bit-length ceiling `⌈log₂ w⌉`:
  `Papers.arxiv_2201_02514.ceil_logb_two_lt_logb_two_add_one`
* Section 4.1, Equation `(7)` (`\label{eq:wn}`):
  `Papers.arxiv_2201_02514.logb_two_foldl_le_sum_add`
* Section 4.1, Equation `(8)` (`\label{eq:w-to-x}`):
  `Papers.arxiv_2201_02514.logb_two_mul_pow_add_sub_le`
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2201_02514

/-! ### Frequencies, Empirical Probabilities, and Cumulative Frequencies -/

/-- The frequency `f_a` of a symbol `a : Fin σ` in a sequence `s : List (Fin σ)`, defined as the
number of occurrences of `a` in `s`. -/
@[expose] def seqFreq {σ : ℕ} (s : List (Fin σ)) (a : Fin σ) : ℕ :=
  s.count a

theorem seqFreq_def {σ : ℕ} (s : List (Fin σ)) (a : Fin σ) :
    seqFreq s a = s.count a :=
  rfl

@[simp, grind =]
theorem seqFreq_nil {σ : ℕ} (a : Fin σ) :
    seqFreq ([] : List (Fin σ)) a = 0 :=
  List.count_nil

@[simp, grind =]
theorem seqFreq_cons {σ : ℕ} (b : Fin σ) (s : List (Fin σ)) (a : Fin σ) :
    seqFreq (b :: s) a = seqFreq s a + if b = a then 1 else 0 := by
  simp [seqFreq, List.count_cons, beq_iff_eq]

@[simp, grind =]
theorem seqFreq_append {σ : ℕ} (s₁ s₂ : List (Fin σ)) (a : Fin σ) :
    seqFreq (s₁ ++ s₂) a = seqFreq s₁ a + seqFreq s₂ a :=
  List.count_append

/-- Every symbol `a` occurring in a sequence `s : List (Fin σ)` has strictly positive occurrence
count `0 < seqFreq s a`. -/
theorem seqFreq_pos_of_mem {σ : ℕ} {s : List (Fin σ)} {a : Fin σ} (ha : a ∈ s) :
    0 < seqFreq s a :=
  List.count_pos_iff.mpr ha

/-- The sum of symbol frequencies `f_a` over all `a : Fin σ` in a sequence `s` equals the length of
`s`. -/
theorem sum_seqFreq_eq_length {σ : ℕ} (s : List (Fin σ)) :
    ∑ a : Fin σ, seqFreq s a = s.length := by
  induction s with
  | nil => simp
  | cons b s ih =>
    simp [Finset.sum_add_distrib, ih, Nat.add_comm]

/-- The empirical probability `f_a / n` of a symbol `a : Fin σ` with frequency `f a` in a sequence
of length `n`. -/
noncomputable def empiricalProb {σ : ℕ} (n : ℕ) (f : Fin σ → ℕ) (a : Fin σ) : ℝ :=
  (f a : ℝ) / (n : ℝ)

theorem empiricalProb_def {σ : ℕ} (n : ℕ) (f : Fin σ → ℕ) (a : Fin σ) :
    empiricalProb n f a = (f a : ℝ) / (n : ℝ) := by
  unfold empiricalProb; rfl

/-- Empirical probabilities `f_a / n` are non-negative. -/
theorem empiricalProb_nonneg {σ : ℕ} (n : ℕ) (f : Fin σ → ℕ) (a : Fin σ) :
    0 ≤ empiricalProb n f a := by
  unfold empiricalProb
  positivity

/-- When `n > 0` and the symbol frequencies `f a` sum to `n`, the empirical probabilities
`f_a / n` sum to `1`. -/
theorem sum_empiricalProb_eq_one {σ n : ℕ} {f : Fin σ → ℕ} (hn : 0 < n)
    (hf : ∑ a : Fin σ, f a = n) :
    ∑ a : Fin σ, empiricalProb n f a = 1 := by
  unfold empiricalProb
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, hf]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')

/-- The cumulative frequency `c_a = ∑_{a' < a} f_{a'}` of symbols strictly preceding `a : Fin σ`. -/
@[expose] def cumFreq {σ : ℕ} (f : Fin σ → ℕ) (a : Fin σ) : ℕ :=
  ∑ a' ∈ Finset.Iio a, f a'

theorem cumFreq_def {σ : ℕ} (f : Fin σ → ℕ) (a : Fin σ) :
    cumFreq f a = ∑ a' ∈ Finset.Iio a, f a' :=
  rfl

/-- The sum `c_a + f_a` equals the inclusive cumulative frequency `∑_{a' ≤ a} f_{a'}`. -/
theorem cumFreq_add_freq_eq_sum_Iic {σ : ℕ} (f : Fin σ → ℕ) (a : Fin σ) :
    cumFreq f a + f a = ∑ a' ∈ Finset.Iic a, f a' := by
  unfold cumFreq
  have h_ins : insert a (Finset.Iio a) = Finset.Iic a := by
    ext x
    simp [le_iff_lt_or_eq, or_comm]
  rw [← h_ins, Finset.sum_insert (by simp), add_comm]

/-- Cumulative frequencies are monotone with respect to the symbol order on `Fin σ`. -/
theorem cumFreq_mono {σ : ℕ} (f : Fin σ → ℕ) {a b : Fin σ} (hab : a ≤ b) :
    cumFreq f a ≤ cumFreq f b := by
  apply Finset.sum_le_sum_of_subset
  intro x hx
  simp only [Finset.mem_Iio] at hx ⊢
  exact lt_of_lt_of_le hx hab

/-- Whenever `a < b`, the end `c_a + f_a` of symbol `a`'s frequency interval is at most the start
`c_b` of symbol `b`'s frequency interval. -/
theorem cumFreq_add_freq_le_cumFreq_of_lt {σ : ℕ} (f : Fin σ → ℕ) {a b : Fin σ} (hab : a < b) :
    cumFreq f a + f a ≤ cumFreq f b := by
  rw [cumFreq_add_freq_eq_sum_Iic, cumFreq_def]
  apply Finset.sum_le_sum_of_subset
  intro x hx
  simp only [Finset.mem_Iic, Finset.mem_Iio] at hx ⊢
  exact lt_of_le_of_lt hx hab

/-- For every symbol `a : Fin σ`, `c_a + f_a` is at most the total frequency `∑ b, f b`. -/
theorem cumFreq_add_freq_le_sum {σ : ℕ} (f : Fin σ → ℕ) (a : Fin σ) :
    cumFreq f a + f a ≤ ∑ b : Fin σ, f b := by
  rw [cumFreq_add_freq_eq_sum_Iic]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Distinct symbols `a ≠ b` have disjoint cumulative-frequency intervals
`[c_a, c_a + f_a)` and `[c_b, c_b + f_b)`. -/
theorem disjoint_Ico_cumFreq {σ : ℕ} (f : Fin σ → ℕ) {a b : Fin σ} (hab : a ≠ b) :
    Disjoint (Finset.Ico (cumFreq f a) (cumFreq f a + f a))
      (Finset.Ico (cumFreq f b) (cumFreq f b + f b)) := by
  rw [Finset.disjoint_left]
  intro z hza hzb
  simp only [Finset.mem_Ico] at hza hzb
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hle := cumFreq_add_freq_le_cumFreq_of_lt f hlt
    omega
  · exact hab rfl
  · have hle := cumFreq_add_freq_le_cumFreq_of_lt f hgt
    omega

/-- The cumulative-frequency intervals `[c_a, c_a + f_a)` partition `[0, ∑_a f_a)`. -/
theorem biUnion_Ico_cumFreq {σ : ℕ} (f : Fin σ → ℕ) :
    Finset.univ.biUnion (fun a : Fin σ ↦ Finset.Ico (cumFreq f a) (cumFreq f a + f a)) =
      Finset.range (∑ a : Fin σ, f a) := by
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Ico,
      Finset.mem_range] at hz ⊢
    rcases hz with ⟨a, _, hza⟩
    exact lt_of_lt_of_le hza (cumFreq_add_freq_le_sum f a)
  · rw [Finset.card_range, Finset.card_biUnion]
    · simp
    · intro a _ b _ hab
      exact disjoint_Ico_cumFreq f hab

/-- Every index `z < ∑_a f_a` belongs to the cumulative-frequency interval `[c_a, c_a + f_a)` of
some symbol `a : Fin σ`. -/
theorem exists_cumFreq_le_and_lt_cumFreq_add {σ : ℕ} (f : Fin σ → ℕ) (z : ℕ)
    (hz : z < ∑ a : Fin σ, f a) :
    ∃ a : Fin σ, cumFreq f a ≤ z ∧ z < cumFreq f a + f a := by
  have hmem : z ∈ Finset.range (∑ a : Fin σ, f a) := Finset.mem_range.mpr hz
  rw [← biUnion_Ico_cumFreq f, Finset.mem_biUnion] at hmem
  rcases hmem with ⟨a, _, ha⟩
  exact ⟨a, Finset.mem_Ico.mp ha⟩

/-- Given `z < ∑_a f_a`, `findSymbol f z hz` returns the unique symbol `a : Fin σ` whose
cumulative-frequency interval `[c_a, c_a + f_a)` contains `z`. -/
noncomputable def findSymbol {σ : ℕ} (f : Fin σ → ℕ) (z : ℕ)
    (hz : z < ∑ a : Fin σ, f a) : Fin σ :=
  (exists_cumFreq_le_and_lt_cumFreq_add f z hz).choose

/-- The cumulative frequency of `findSymbol f z hz` is at most `z`. -/
theorem cumFreq_findSymbol_le {σ : ℕ} (f : Fin σ → ℕ) (z : ℕ)
    (hz : z < ∑ a : Fin σ, f a) :
    cumFreq f (findSymbol f z hz) ≤ z :=
  (exists_cumFreq_le_and_lt_cumFreq_add f z hz).choose_spec.1

/-- The index `z` is strictly less than `c_a + f_a` for `a = findSymbol f z hz`. -/
theorem lt_cumFreq_add_freq_findSymbol {σ : ℕ} (f : Fin σ → ℕ) (z : ℕ)
    (hz : z < ∑ a : Fin σ, f a) :
    z < cumFreq f (findSymbol f z hz) + f (findSymbol f z hz) :=
  (exists_cumFreq_le_and_lt_cumFreq_add f z hz).choose_spec.2

/-- The symbol `findSymbol f z hz` covering `z` has strictly positive frequency. -/
theorem freq_findSymbol_pos {σ : ℕ} (f : Fin σ → ℕ) (z : ℕ)
    (hz : z < ∑ a : Fin σ, f a) :
    0 < f (findSymbol f z hz) := by
  have h1 := cumFreq_findSymbol_le f z hz
  have h2 := lt_cumFreq_add_freq_findSymbol f z hz
  omega

/-- Characterization of `findSymbol f z hz`: it equals `a` if and only if `c_a ≤ z < c_a + f_a`. -/
theorem findSymbol_eq_iff {σ : ℕ} (f : Fin σ → ℕ) (z : ℕ)
    (hz : z < ∑ a : Fin σ, f a) (a : Fin σ) :
    findSymbol f z hz = a ↔ cumFreq f a ≤ z ∧ z < cumFreq f a + f a := by
  constructor
  · rintro rfl
    exact ⟨cumFreq_findSymbol_le f z hz, lt_cumFreq_add_freq_findSymbol f z hz⟩
  · rintro ⟨h1, h2⟩
    by_contra hne
    have hdisj := disjoint_Ico_cumFreq f hne
    rw [Finset.disjoint_left] at hdisj
    exact hdisj
      (Finset.mem_Ico.mpr ⟨cumFreq_findSymbol_le f z hz, lt_cumFreq_add_freq_findSymbol f z hz⟩)
      (Finset.mem_Ico.mpr ⟨h1, h2⟩)

@[simp, grind =]
theorem findSymbol_cumFreq_add {σ : ℕ} (f : Fin σ → ℕ) {a : Fin σ} {i : ℕ}
    (hi : i < f a) (hz : cumFreq f a + i < ∑ b : Fin σ, f b) :
    findSymbol f (cumFreq f a + i) hz = a := by
  rw [findSymbol_eq_iff]
  omega

/-! ### Entropy Formula, Redundancy, and Logarithmic Inequalities -/

/-- A single symbol's contribution `f_a log₂(n / f_a)` to the entropy formula (Equation `(1)`),
with the convention `0 * log₂(n / 0) = 0` when `f_a = 0`. -/
noncomputable def entropyTerm (n fa : ℕ) : ℝ :=
  if fa = 0 then 0 else (fa : ℝ) * Real.logb 2 ((n : ℝ) / (fa : ℝ))

theorem entropyTerm_def (n fa : ℕ) :
    entropyTerm n fa = if fa = 0 then 0 else (fa : ℝ) * Real.logb 2 ((n : ℝ) / (fa : ℝ)) := by
  unfold entropyTerm; rfl

@[simp, grind =]
theorem entropyTerm_zero (n : ℕ) :
    entropyTerm n 0 = 0 := by
  unfold entropyTerm; rfl

/-- Because `(0 : ℝ) * Real.logb 2 (n / 0) = 0`, `entropyTerm n fa` agrees unconditionally with
`(fa : ℝ) * Real.logb 2 ((n : ℝ) / (fa : ℝ))`. -/
theorem entropyTerm_eq_mul_logb (n fa : ℕ) :
    entropyTerm n fa = (fa : ℝ) * Real.logb 2 ((n : ℝ) / (fa : ℝ)) := by
  by_cases h : fa = 0 <;> simp [entropyTerm, h]

/-- The information-theoretic entropy formula `∑_{a ∈ [0..σ)} f_a log₂(n / f_a)` (Equation `(1)`,
`\label{eq:entropy}`). -/
noncomputable def entropyFormula {σ : ℕ} (n : ℕ) (f : Fin σ → ℕ) : ℝ :=
  ∑ a : Fin σ, (f a : ℝ) * Real.logb 2 ((n : ℝ) / (f a : ℝ))

theorem entropyFormula_def {σ : ℕ} (n : ℕ) (f : Fin σ → ℕ) :
    entropyFormula n f = ∑ a : Fin σ, (f a : ℝ) * Real.logb 2 ((n : ℝ) / (f a : ℝ)) := by
  unfold entropyFormula; rfl

/-- The entropy formula `entropyFormula n f` equals the sum of `entropyTerm n (f a)` with explicit
zero-frequency guards. -/
theorem entropyFormula_eq_sum_entropyTerm {σ : ℕ} (n : ℕ) (f : Fin σ → ℕ) :
    entropyFormula n f = ∑ a : Fin σ, entropyTerm n (f a) := by
  simp only [entropyFormula, entropyTerm_eq_mul_logb]

/-- When every symbol frequency satisfies `f a ≤ n`, the entropy formula is non-negative. -/
theorem entropyFormula_nonneg {σ n : ℕ} {f : Fin σ → ℕ} (hf : ∀ a : Fin σ, f a ≤ n) :
    0 ≤ entropyFormula n f := by
  apply Finset.sum_nonneg
  intro a _
  by_cases hfa : f a = 0
  · simp [hfa]
  · apply mul_nonneg (Nat.cast_nonneg _)
    apply Real.logb_nonneg (by norm_num)
    rw [ one_le_div (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hfa))]
    exact Nat.cast_le.mpr (hf a)

/-- The redundancy of an encoding of bit length `bits` relative to the entropy formula
`entropyFormula n f`, defined as `bits - ∑_a f_a log₂(n / f_a)`. -/
noncomputable def redundancy {σ : ℕ} (bits : ℝ) (n : ℕ) (f : Fin σ → ℕ) : ℝ :=
  bits - entropyFormula n f

theorem redundancy_def {σ : ℕ} (bits : ℝ) (n : ℕ) (f : Fin σ → ℕ) :
    redundancy bits n f = bits - entropyFormula n f := by
  unfold redundancy; rfl

/-- Base-2 logarithmic inequality `log₂(1 + x) ≤ x log₂ e` for `x > -1` (Section 2). -/
theorem logb_two_one_add_le {x : ℝ} (hx : -1 < x) :
    Real.logb 2 (1 + x) ≤ x * Real.logb 2 (Real.exp 1) := by
  have hpos : 0 < 1 + x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [Real.logb, Real.log_exp, mul_one_div]
  rw [div_le_div_iff_of_pos_right hlog2]
  have h := Real.log_le_sub_one_of_pos hpos
  linarith

/-- Base-2 logarithmic inequality `(-x / (1 - x)) log₂ e ≤ log₂(1 - x)` for `0 ≤ x < 1`
(Section 2). -/
theorem neg_div_one_sub_mul_logb_exp_le_logb_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    -x / (1 - x) * Real.logb 2 (Real.exp 1) ≤ Real.logb 2 (1 - x) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hu0 : 0 ≤ x / (1 - x) := div_nonneg hx0 h1x.le
  have hu : -1 < x / (1 - x) := by linarith
  have hstep := logb_two_one_add_le hu
  have h_inv : 1 + x / (1 - x) = (1 - x)⁻¹ := by
    rw [one_add_div h1x.ne', sub_add_cancel, one_div]
  rw [h_inv, Real.logb_inv] at hstep
  rw [neg_div, neg_mul]
  linarith

/-- Algebraic equivalence `(-x / (1 - x)) log₂ e = -log₂ e / (1 / x - 1)` for `x ≠ 0`
(Section 2). -/
theorem neg_div_one_sub_mul_logb_exp_eq {x : ℝ} (hx0 : x ≠ 0) :
    -x / (1 - x) * Real.logb 2 (Real.exp 1) = -Real.logb 2 (Real.exp 1) / (1 / x - 1) := by
  have h : 1 / x - 1 = (1 - x) / x := by
    rw [div_sub_one hx0]
  rw [h, div_div_eq_mul_div]
  ring

/-- Base-2 logarithmic inequality `-log₂ e / (1 / x - 1) ≤ log₂(1 - x)` for `0 < x < 1`
(Section 2). -/
theorem neg_logb_exp_div_inv_sub_one_le_logb_one_sub {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    -Real.logb 2 (Real.exp 1) / (1 / x - 1) ≤ Real.logb 2 (1 - x) := by
  rw [← neg_div_one_sub_mul_logb_exp_eq hx0.ne']
  exact neg_div_one_sub_mul_logb_exp_le_logb_one_sub hx0.le hx1

/-- Single-step bit-increase inequality (Equation `(8)`, `\label{eq:w-to-x}`): for integers
`0 < x ≤ x'`, `ℓ`, and `Δ`, replacing the top bits `x` of `w = x · 2^ℓ + Δ` by `x'` increases the
base-2 logarithm by at most `log₂ x' - log₂ x`. -/
theorem logb_two_mul_pow_add_sub_le {x x' ℓ Δ : ℕ} (hx : 0 < x) (hxx' : x ≤ x') :
    Real.logb 2 ((x' * 2 ^ ℓ + Δ : ℕ) : ℝ) - Real.logb 2 ((x * 2 ^ ℓ + Δ : ℕ) : ℝ) ≤
      Real.logb 2 (x' : ℝ) - Real.logb 2 (x : ℝ) := by
  have hx' : 0 < x' := lt_of_lt_of_le hx hxx'
  have hpow : 0 < 2 ^ ℓ := Nat.two_pow_pos ℓ
  have hden_nat : 0 < x * 2 ^ ℓ + Δ := Nat.add_pos_left (Nat.mul_pos hx hpow) Δ
  have hnum_nat : 0 < x' * 2 ^ ℓ + Δ := Nat.add_pos_left (Nat.mul_pos hx' hpow) Δ
  have hx_r : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx
  have hx'_r : (0 : ℝ) < (x' : ℝ) := Nat.cast_pos.mpr hx'
  have hden_r : (0 : ℝ) < ((x * 2 ^ ℓ + Δ : ℕ) : ℝ) := Nat.cast_pos.mpr hden_nat
  have hnum_r : (0 : ℝ) < ((x' * 2 ^ ℓ + Δ : ℕ) : ℝ) := Nat.cast_pos.mpr hnum_nat
  rw [← Real.logb_div hnum_r.ne' hden_r.ne', ← Real.logb_div hx'_r.ne' hx_r.ne']
  apply Real.logb_le_logb_of_le (by norm_num) (div_pos hnum_r hden_r)
  rw [div_le_div_iff₀ hden_r hx_r]
  exact_mod_cast
    (by nlinarith : (x' * 2 ^ ℓ + Δ) * x ≤ x' * (x * 2 ^ ℓ + Δ))

/-- Invariant preservation along `List.foldl`: if `M ≤ w₀` and `step` preserves `M ≤ w` for every
symbol in `s`, then `M ≤ s.foldl step w₀`. -/
theorem le_foldl_of_le {α : Type*} (step : ℕ → α → ℕ) (w₀ M : ℕ) (s : List α)
    (hw₀ : M ≤ w₀) (hstep_ge : ∀ w a, M ≤ w → a ∈ s → M ≤ step w a) :
    M ≤ s.foldl step w₀ := by
  induction s generalizing w₀ with
  | nil => exact hw₀
  | cons a t ih =>
    apply ih (step w₀ a) (hstep_ge w₀ a hw₀ List.mem_cons_self)
    intro w b hw hb
    exact hstep_ge w b hw (List.mem_cons_of_mem a hb)

/-- The sum of `B a` mapped over a sequence `s : List (Fin σ)` equals the frequency-weighted sum
`∑_{a : Fin σ} f_a · B(a)`. -/
theorem sum_map_eq_sum_seqFreq_mul {σ : ℕ} (s : List (Fin σ)) (B : Fin σ → ℝ) :
    (s.map B).sum = ∑ a : Fin σ, (seqFreq s a : ℝ) * B a := by
  induction s with
  | nil => simp
  | cons b t ih =>
    simp only [List.map_cons, List.sum_cons, ih, seqFreq_cons, Nat.cast_add, add_mul,
      Finset.sum_add_distrib]
    rw [add_comm (B b)]
    congr 1
    have hsum :
        ∑ x : Fin σ, ((if b = x then 1 else 0 : ℕ) : ℝ) * B x =
          ∑ x : Fin σ, if b = x then B x else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp
    rw [hsum, Finset.sum_ite_eq]
    simp

/-- State-telescoping upper bound (Equation `(7)`, `\label{eq:wn}`): if an encoding step function
`step` maintains `w ≥ M > 0` and satisfies `log₂(step w a) - log₂ w ≤ B a` at every step along a
sequence `s`, then the final state `w_n = s.foldl step w₀` satisfies
`log₂ w_n ≤ (s.map B).sum + log₂ w₀`. -/
theorem logb_two_foldl_le_sum_add {σ : ℕ} (step : ℕ → Fin σ → ℕ) (w₀ M : ℕ)
    (B : Fin σ → ℝ) (s : List (Fin σ)) (hw₀ : M ≤ w₀) (hM : 0 < M)
    (hstep_ge : ∀ w a, M ≤ w → a ∈ s → M ≤ step w a)
    (hstep_bound : ∀ w a, M ≤ w → a ∈ s →
      Real.logb 2 (step w a : ℝ) - Real.logb 2 (w : ℝ) ≤ B a) :
    Real.logb 2 ((s.foldl step w₀ : ℕ) : ℝ) ≤ (s.map B).sum + Real.logb 2 (w₀ : ℝ) := by
  induction s generalizing w₀ with
  | nil =>
    have hw₀_pos : (0 : ℝ) < (w₀ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hM hw₀)
    rw [List.foldl_nil, List.map_nil, List.sum_nil, zero_add, ← sub_nonpos,
      ← Real.logb_div hw₀_pos.ne' hw₀_pos.ne', div_self hw₀_pos.ne', Real.logb_one]
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hw₁ : M ≤ step w₀ a := hstep_ge w₀ a hw₀ List.mem_cons_self
    have hstep₀ : Real.logb 2 (step w₀ a : ℝ) - Real.logb 2 (w₀ : ℝ) ≤ B a :=
      hstep_bound w₀ a hw₀ List.mem_cons_self
    have hih := ih (step w₀ a) hw₁
      (fun w b hw hb ↦ hstep_ge w b hw (List.mem_cons_of_mem a hb))
      (fun w b hw hb ↦ hstep_bound w b hw (List.mem_cons_of_mem a hb))
    linarith

/-- Frequency-weighted form of the state-telescoping upper bound (Equation `(7)`,
`\label{eq:wn}`): `log₂(s.foldl step w₀) ≤ ∑_a f_a · B(a) + log₂ w₀`. -/
theorem logb_two_foldl_le_sum_seqFreq_mul_add {σ : ℕ} (step : ℕ → Fin σ → ℕ) (w₀ M : ℕ)
    (B : Fin σ → ℝ) (s : List (Fin σ)) (hw₀ : M ≤ w₀) (hM : 0 < M)
    (hstep_ge : ∀ w a, M ≤ w → a ∈ s → M ≤ step w a)
    (hstep_bound : ∀ w a, M ≤ w → a ∈ s →
      Real.logb 2 (step w a : ℝ) - Real.logb 2 (w : ℝ) ≤ B a) :
    Real.logb 2 ((s.foldl step w₀ : ℕ) : ℝ) ≤
      (∑ a : Fin σ, (seqFreq s a : ℝ) * B a) + Real.logb 2 (w₀ : ℝ) := by
  rw [← sum_map_eq_sum_seqFreq_mul]
  exact logb_two_foldl_le_sum_add step w₀ M B s hw₀ hM hstep_ge hstep_bound

/-! ### Empirical PMF Bridge to `SourceCoding` and Bit-Length Ceiling Helpers -/

/-- The empirical probability mass function on `Fin σ` associated to symbol frequencies
`f : Fin σ → ℕ` summing to `n > 0`. -/
noncomputable def empiricalPMF {σ n : ℕ} (hn : 0 < n) (f : Fin σ → ℕ)
    (hf : ∑ a : Fin σ, f a = n) : PMF (Fin σ) :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (empiricalProb n f a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ empiricalProb_nonneg n f a),
      sum_empiricalProb_eq_one hn hf, ENNReal.ofReal_one])

theorem empiricalPMF_def {σ n : ℕ} (hn : 0 < n) (f : Fin σ → ℕ) (hf : ∑ a : Fin σ, f a = n) :
    (empiricalPMF hn f hf : Fin σ → ℝ≥0∞) =
      fun a ↦ ENNReal.ofReal (empiricalProb n f a) := by
  unfold empiricalPMF; rfl

@[simp, grind =]
theorem empiricalPMF_apply {σ n : ℕ} (hn : 0 < n) (f : Fin σ → ℕ) (hf : ∑ a : Fin σ, f a = n)
    (a : Fin σ) :
    empiricalPMF hn f hf a = ENNReal.ofReal (empiricalProb n f a) := by
  unfold empiricalPMF; rfl

theorem toReal_empiricalPMF {σ n : ℕ} (hn : 0 < n) (f : Fin σ → ℕ) (hf : ∑ a : Fin σ, f a = n)
    (a : Fin σ) :
    (empiricalPMF hn f hf a).toReal = empiricalProb n f a := by
  rw [empiricalPMF_apply, ENNReal.toReal_ofReal (empiricalProb_nonneg n f a)]

/-- Exact equivalence between Equation `(1)` (`entropyFormula n f`) and `n · H₂(empiricalPMF)`,
where `H₂` is base-2 discrete Shannon entropy `InformationTheory.pmfEntropyBase 2` from
`PaperLib.InformationTheory.Entropy.SourceCoding`. -/
theorem entropyFormula_eq_mul_pmfEntropyBase {σ n : ℕ} (hn : 0 < n) (f : Fin σ → ℕ)
    (hf : ∑ a : Fin σ, f a = n) :
    entropyFormula n f = (n : ℝ) * InformationTheory.pmfEntropyBase 2 (empiricalPMF hn f hf) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [entropyFormula_def, InformationTheory.pmfEntropyBase_def, mul_div_assoc', Finset.mul_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [toReal_empiricalPMF, empiricalProb_def]
  by_cases hfa : f a = 0
  · simp [hfa]
  · have hfa_pos : (0 : ℝ) < (f a : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hfa)
    rw [Real.negMulLog_def]
    dsimp only
    rw [Real.logb, Real.log_div hfa_pos.ne' hn_pos.ne', Real.log_div hn_pos.ne' hfa_pos.ne']
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hl2_ne : Real.log 2 ≠ 0 := hlog2.ne'
    field_simp [hn_ne, hl2_ne]
    ring

/-- Base-2 logarithm of `2^r` equals `r`. -/
theorem logb_two_two_pow (r : ℕ) :
    Real.logb 2 ((2 ^ r : ℕ) : ℝ) = (r : ℝ) := by
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- Base-2 logarithm of `e` is strictly positive. -/
theorem logb_two_exp_one_pos :
    0 < Real.logb 2 (Real.exp 1) := by
  rw [Real.logb, Real.log_exp]
  exact div_pos zero_lt_one (Real.log_pos (by norm_num))

/-- For every positive natural state `w ≥ 1`, the bit-length ceiling `⌈log₂ w⌉` satisfies
`⌈log₂ w⌉ < log₂ w + 1` (Section 4). -/
theorem ceil_logb_two_lt_logb_two_add_one {w : ℕ} (hw : 1 ≤ w) :
    (Nat.ceil (Real.logb 2 (w : ℝ)) : ℝ) < Real.logb 2 (w : ℝ) + 1 := by
  have hw_le : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hnn : 0 ≤ Real.logb 2 (w : ℝ) := Real.logb_nonneg (by norm_num) hw_le
  exact Nat.ceil_lt_add_one hnn

end Papers.arxiv_2201_02514
