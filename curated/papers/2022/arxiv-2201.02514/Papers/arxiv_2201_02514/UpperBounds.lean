module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Kosolobov, "Efficiency of ANS Entropy Encoders", arXiv:2201.02514 (v4),
https://arxiv.org/abs/2201.02514. Original paper copyright (c) 2022 Dmitry Kosolobov, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2201_02514.DudaInit
public import PaperLib.InformationTheory.Entropy.Shannon

/-!
# Redundancy Upper Bounds for Tabled ANS with Duda's Initialization

This module formalizes Section 4.1 ("Upper Bounds", `\label{sec:analysis-upper-bound}`) including
the Section 4.1 Kullback–Leibler divergence corollary right after Theorem 2 of Dmitry Kosolobov's
paper *"Efficiency of ANS Entropy Encoders"* (`arXiv:2201.02514v4`).

Using the priority-queue inequalities for general arbitrary-tie-breaking PQ initialization
(`IsDudaPQRange offset` for `offset ∈ [0, 1)`), simplified Duda initialization
(`IsSimpleDudaRange`, Algorithm 1, Equation `(9)`), and Duda's original precise initialization
(`IsPreciseDudaRange`) together with the single-step bit-growth bound (Equation `(8)`) and
state-telescoping inequality (Equation `(7)`), we prove:
* unified occurrence-index upper bounds `k ≤ (δ + offset) · (n / f_a) + σ · (1 - offset)` for
  `IsDudaPQRange`, specializing to `k ≤ δ · (n / f_a) + σ` for simplified Duda initialization and
  `k ≤ (δ + 1 / 2) · (n / f_a) + σ / 2` for Duda's original precise initialization;
* single-step logarithmic bit-increase upper bounds for `tansEncodeTop` and `tansPush` under
  `IsDudaPQRange`, `IsSimpleDudaRange`, and `IsPreciseDudaRange`;
* the main redundancy upper bound for exact empirical frequencies summing to `n = 2^r`
  (Section 4.1, `\label{thm:upper-bound}`), bounding `log₂ w_n` by
  `∑_a f_a log₂(n / f_a) + σ log₂ e + log₂ w₀` for every initial state `w₀ ≥ 2^r` (and `+ r` at
  `w₀ = 2^r`, using `σ · offset + σ · (1 - offset) = σ` for every `offset ∈ [0, 1)`), together
  with ceiling bit-length bounds `⌈log₂ w_n⌉ < ... + 1` and direct `alg1Range`/`alg1Shuffle`
  specializations for Algorithm 1;
* the main redundancy upper bound for sequences of arbitrary length `m` encoded using approximate
  frequencies `f̂_a` summing to `n = 2^r` (Section 4.1, `\label{thm:upper-bound2}`), for arbitrary
  `w₀ ≥ 2^r` as well as `w₀ = 2^r` and `⌈log₂ w_m⌉`;
* the Section 4.1 Kullback–Leibler divergence corollary (right after Theorem 2) decomposing
  `∑_a f_a log₂(2^r / f̂_a)` as `entropyFormula m f + m log₂ e · discreteKLDiv p q` via
  `InformationTheory.discreteKLDiv` from `PaperLib.InformationTheory.Entropy.Shannon`, proving
  non-negativity of the divergence term via `InformationTheory.discreteKLDiv_nonneg` and combining
  it with Theorem 2.

## Main declarations

* Single-step bounds: `Papers.arxiv_2201_02514.IsDudaPQRange.rangeCountBefore_nthOccurrence_le`,
  `Papers.arxiv_2201_02514.IsDudaPQRange.nthOccurrence_le`,
  `Papers.arxiv_2201_02514.IsDudaPQRange.logb_two_tansEncodeTop_sub_le`,
  `Papers.arxiv_2201_02514.IsDudaPQRange.logb_two_tansPush_sub_le`,
  `Papers.arxiv_2201_02514.IsSimpleDudaRange.nthOccurrence_le`,
  `Papers.arxiv_2201_02514.IsSimpleDudaRange.logb_two_tansEncodeTop_sub_le`,
  `Papers.arxiv_2201_02514.IsSimpleDudaRange.logb_two_tansPush_sub_le`,
  `Papers.arxiv_2201_02514.IsPreciseDudaRange.nthOccurrence_le`,
  `Papers.arxiv_2201_02514.IsPreciseDudaRange.logb_two_tansEncodeTop_sub_le`,
  `Papers.arxiv_2201_02514.IsPreciseDudaRange.logb_two_tansPush_sub_le`
* Sequence bounds (Theorems 1 & 2, `w₀ ≥ 2^r` and `w₀ = 2^r`):
  `Papers.arxiv_2201_02514.IsDudaPQRange.tansEncodeSeq_approx_logb_le_of_le`,
  `Papers.arxiv_2201_02514.IsDudaPQRange.tansEncodeSeq_approx_logb_le`,
  `Papers.arxiv_2201_02514.IsDudaPQRange.tansEncodeSeq_logb_le_of_le`,
  `Papers.arxiv_2201_02514.IsDudaPQRange.tansEncodeSeq_logb_le`,
  `Papers.arxiv_2201_02514.IsDudaPQRange.tansEncodeSeq_redundancy_le`,
  `Papers.arxiv_2201_02514.IsSimpleDudaRange.tansEncodeSeq_approx_logb_le_of_le`,
  `Papers.arxiv_2201_02514.IsSimpleDudaRange.tansEncodeSeq_approx_logb_le`,
  `Papers.arxiv_2201_02514.IsSimpleDudaRange.tansEncodeSeq_logb_le_of_le`,
  `Papers.arxiv_2201_02514.IsSimpleDudaRange.tansEncodeSeq_logb_le`,
  `Papers.arxiv_2201_02514.IsSimpleDudaRange.tansEncodeSeq_redundancy_le`,
  `Papers.arxiv_2201_02514.simpleDudaRange_tansEncodeSeq_approx_logb_le`,
  `Papers.arxiv_2201_02514.simpleDudaRange_tansEncodeSeq_logb_le`,
  `Papers.arxiv_2201_02514.simpleDudaRange_tansEncodeSeq_redundancy_le`,
  `Papers.arxiv_2201_02514.IsPreciseDudaRange.tansEncodeSeq_approx_logb_le_of_le`,
  `Papers.arxiv_2201_02514.IsPreciseDudaRange.tansEncodeSeq_approx_logb_le`,
  `Papers.arxiv_2201_02514.IsPreciseDudaRange.tansEncodeSeq_logb_le_of_le`,
  `Papers.arxiv_2201_02514.IsPreciseDudaRange.tansEncodeSeq_logb_le`,
  `Papers.arxiv_2201_02514.IsPreciseDudaRange.tansEncodeSeq_redundancy_le`,
  `Papers.arxiv_2201_02514.preciseDudaRange_tansEncodeSeq_approx_logb_le`,
  `Papers.arxiv_2201_02514.preciseDudaRange_tansEncodeSeq_logb_le`,
  `Papers.arxiv_2201_02514.preciseDudaRange_tansEncodeSeq_redundancy_le`
* Ceiling bounds and `alg1Shuffle` specializations:
  `Papers.arxiv_2201_02514.IsDudaPQRange.ceil_logb_two_tansEncodeSeq_lt`,
  `Papers.arxiv_2201_02514.IsSimpleDudaRange.ceil_logb_two_tansEncodeSeq_lt`,
  `Papers.arxiv_2201_02514.simpleDudaRange_ceil_logb_two_tansEncodeSeq_lt`,
  `Papers.arxiv_2201_02514.IsPreciseDudaRange.ceil_logb_two_tansEncodeSeq_lt`,
  `Papers.arxiv_2201_02514.preciseDudaRange_ceil_logb_two_tansEncodeSeq_lt`,
  `Papers.arxiv_2201_02514.isDudaPQRange_alg1Range`,
  `Papers.arxiv_2201_02514.alg1Range_zero_isSimpleDudaRange`,
  `Papers.arxiv_2201_02514.alg1Shuffle_tansEncodeSeq_logb_le`,
  `Papers.arxiv_2201_02514.alg1Shuffle_zero_tansEncodeSeq_logb_le`,
  `Papers.arxiv_2201_02514.alg1Shuffle_zero_tansEncodeSeq_approx_logb_le`
* Section 4.1 Kullback–Leibler divergence corollary:
  `Papers.arxiv_2201_02514.sum_seqFreq_mul_logb_eq_entropyFormula_add_klDiv`,
  `Papers.arxiv_2201_02514.discreteKLDiv_empiricalProb_nonneg`,
  `Papers.arxiv_2201_02514.entropyFormula_le_sum_seqFreq_mul_logb`,
  `Papers.arxiv_2201_02514.IsSimpleDudaRange.tansEncodeSeq_approx_logb_le_add_klDiv`,
  `Papers.arxiv_2201_02514.IsPreciseDudaRange.tansEncodeSeq_approx_logb_le_add_klDiv`,
  `Papers.arxiv_2201_02514.IsDudaPQRange.tansEncodeSeq_approx_logb_le_add_klDiv`

## Source correspondence

* Section 3.3 and Section 4.1 (`\label{sec:analysis-upper-bound}`), PQ, Equation `(9)`
  (`\label{eq:kb-inequality}`), and Duda half-step single-step bounds:
  `Papers.arxiv_2201_02514.IsDudaPQRange.rangeCountBefore_nthOccurrence_le`,
  `Papers.arxiv_2201_02514.IsDudaPQRange.nthOccurrence_le`,
  `Papers.arxiv_2201_02514.IsDudaPQRange.logb_two_tansPush_sub_le`,
  `Papers.arxiv_2201_02514.IsSimpleDudaRange.nthOccurrence_le`,
  `Papers.arxiv_2201_02514.IsSimpleDudaRange.logb_two_tansPush_sub_le`,
  `Papers.arxiv_2201_02514.IsPreciseDudaRange.nthOccurrence_le`,
  `Papers.arxiv_2201_02514.IsPreciseDudaRange.logb_two_tansPush_sub_le`
* Section 4.1, Theorem 1 (`\label{thm:upper-bound}`) and `⌈log₂ w_n⌉` bit-length bounds:
  `Papers.arxiv_2201_02514.IsDudaPQRange.tansEncodeSeq_logb_le`,
  `Papers.arxiv_2201_02514.IsDudaPQRange.tansEncodeSeq_logb_le_of_le`,
  `Papers.arxiv_2201_02514.IsDudaPQRange.tansEncodeSeq_redundancy_le`,
  `Papers.arxiv_2201_02514.IsDudaPQRange.ceil_logb_two_tansEncodeSeq_lt`,
  `Papers.arxiv_2201_02514.IsSimpleDudaRange.tansEncodeSeq_logb_le`,
  `Papers.arxiv_2201_02514.IsSimpleDudaRange.tansEncodeSeq_logb_le_of_le`,
  `Papers.arxiv_2201_02514.IsSimpleDudaRange.tansEncodeSeq_redundancy_le`,
  `Papers.arxiv_2201_02514.IsSimpleDudaRange.ceil_logb_two_tansEncodeSeq_lt`,
  `Papers.arxiv_2201_02514.simpleDudaRange_tansEncodeSeq_logb_le`,
  `Papers.arxiv_2201_02514.simpleDudaRange_tansEncodeSeq_logb_le_of_le`,
  `Papers.arxiv_2201_02514.simpleDudaRange_tansEncodeSeq_redundancy_le`,
  `Papers.arxiv_2201_02514.simpleDudaRange_ceil_logb_two_tansEncodeSeq_lt`,
  `Papers.arxiv_2201_02514.alg1Shuffle_tansEncodeSeq_logb_le`,
  `Papers.arxiv_2201_02514.alg1Shuffle_zero_tansEncodeSeq_logb_le`,
  `Papers.arxiv_2201_02514.IsPreciseDudaRange.tansEncodeSeq_logb_le`,
  `Papers.arxiv_2201_02514.IsPreciseDudaRange.tansEncodeSeq_logb_le_of_le`,
  `Papers.arxiv_2201_02514.IsPreciseDudaRange.tansEncodeSeq_redundancy_le`,
  `Papers.arxiv_2201_02514.IsPreciseDudaRange.ceil_logb_two_tansEncodeSeq_lt`,
  `Papers.arxiv_2201_02514.preciseDudaRange_tansEncodeSeq_logb_le`,
  `Papers.arxiv_2201_02514.preciseDudaRange_tansEncodeSeq_logb_le_of_le`,
  `Papers.arxiv_2201_02514.preciseDudaRange_tansEncodeSeq_redundancy_le`,
  `Papers.arxiv_2201_02514.preciseDudaRange_ceil_logb_two_tansEncodeSeq_lt`
* Section 4.1, Theorem 2 (`\label{thm:upper-bound2}`):
  `Papers.arxiv_2201_02514.IsDudaPQRange.tansEncodeSeq_approx_logb_le`,
  `Papers.arxiv_2201_02514.IsDudaPQRange.tansEncodeSeq_approx_logb_le_of_le`,
  `Papers.arxiv_2201_02514.IsDudaPQRange.ceil_logb_two_tansEncodeSeq_approx_lt`,
  `Papers.arxiv_2201_02514.IsSimpleDudaRange.tansEncodeSeq_approx_logb_le`,
  `Papers.arxiv_2201_02514.IsSimpleDudaRange.tansEncodeSeq_approx_logb_le_of_le`,
  `Papers.arxiv_2201_02514.IsSimpleDudaRange.ceil_logb_two_tansEncodeSeq_approx_lt`,
  `Papers.arxiv_2201_02514.simpleDudaRange_tansEncodeSeq_approx_logb_le`,
  `Papers.arxiv_2201_02514.simpleDudaRange_tansEncodeSeq_approx_logb_le_of_le`,
  `Papers.arxiv_2201_02514.simpleDudaRange_ceil_logb_two_tansEncodeSeq_approx_lt`,
  `Papers.arxiv_2201_02514.alg1Shuffle_tansEncodeSeq_approx_logb_le`,
  `Papers.arxiv_2201_02514.alg1Shuffle_zero_tansEncodeSeq_approx_logb_le`,
  `Papers.arxiv_2201_02514.IsPreciseDudaRange.tansEncodeSeq_approx_logb_le`,
  `Papers.arxiv_2201_02514.IsPreciseDudaRange.tansEncodeSeq_approx_logb_le_of_le`,
  `Papers.arxiv_2201_02514.IsPreciseDudaRange.ceil_logb_two_tansEncodeSeq_approx_lt`,
  `Papers.arxiv_2201_02514.preciseDudaRange_tansEncodeSeq_approx_logb_le`,
  `Papers.arxiv_2201_02514.preciseDudaRange_tansEncodeSeq_approx_logb_le_of_le`,
  `Papers.arxiv_2201_02514.preciseDudaRange_ceil_logb_two_tansEncodeSeq_approx_lt`
* Section 4.1, Kullback–Leibler divergence corollary (right after Theorem 2):
  `Papers.arxiv_2201_02514.sum_seqFreq_mul_logb_eq_entropyFormula_add_klDiv`,
  `Papers.arxiv_2201_02514.discreteKLDiv_empiricalProb_nonneg`,
  `Papers.arxiv_2201_02514.entropyFormula_le_sum_seqFreq_mul_logb`,
  `Papers.arxiv_2201_02514.IsSimpleDudaRange.tansEncodeSeq_approx_logb_le_add_klDiv`,
  `Papers.arxiv_2201_02514.simpleDudaRange_tansEncodeSeq_approx_logb_le_add_klDiv`,
  `Papers.arxiv_2201_02514.IsPreciseDudaRange.tansEncodeSeq_approx_logb_le_add_klDiv`,
  `Papers.arxiv_2201_02514.preciseDudaRange_tansEncodeSeq_approx_logb_le_add_klDiv`,
  `Papers.arxiv_2201_02514.IsDudaPQRange.tansEncodeSeq_approx_logb_le_add_klDiv`
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2201_02514

/-! ### Helper Lemmas on Range Tables and Frequency Sums -/

/-- Dot-notation alias for `sum_freq_eq_two_pow_of_isValidRangeTable`. -/
theorem IsValidRangeTable.sum_freq_eq_two_pow {σ r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsValidRangeTable r f rangeArr) : ∑ a : Fin σ, f a = 2 ^ r :=
  sum_freq_eq_two_pow_of_isValidRangeTable h

/-- For `0 ≤ offset` and `f : Fin σ → ℕ`, `∑_a f_a · (offset / f_a) ≤ σ · offset` (terms with
`f_a = 0` contribute `0 ≤ offset`, Section 4.1). -/
theorem sum_mul_div_self_le {σ : ℕ} {offset : ℝ} (hoff0 : 0 ≤ offset) (f : Fin σ → ℕ) :
    ∑ a : Fin σ, (f a : ℝ) * (offset / (f a : ℝ)) ≤ (σ : ℝ) * offset := by
  calc
    ∑ a : Fin σ, (f a : ℝ) * (offset / (f a : ℝ)) ≤ ∑ _a : Fin σ, offset := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      by_cases hfa : f a = 0
      · simp [hfa, hoff0]
      · have hne : (f a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hfa
        have heq : (f a : ℝ) * (offset / (f a : ℝ)) = offset := by field_simp [hne]
        exact heq.le
    _ = (σ : ℝ) * offset := by simp

/-- For any frequency function `f : Fin σ → ℕ`, `∑_a f_a / (2 f_a) ≤ σ / 2` (Section 4.1). -/
theorem sum_div_two_mul_self_le {σ : ℕ} (f : Fin σ → ℕ) :
    ∑ a : Fin σ, (f a : ℝ) / (2 * (f a : ℝ)) ≤ (σ : ℝ) / 2 := by
  calc
    ∑ a : Fin σ, (f a : ℝ) / (2 * (f a : ℝ)) ≤ ∑ _a : Fin σ, (1 / 2 : ℝ) := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      by_cases hfa : f a = 0
      · simp [hfa]
      · have hne : (f a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hfa
        have heq : (f a : ℝ) / (2 * (f a : ℝ)) = 1 / 2 := by field_simp [hne]
        exact heq.le
    _ = (σ : ℝ) / 2 := by simp [div_eq_mul_inv]

/-! ### Private Unified Machinery for `(offset, 1 - offset)` Priority-Queue Bounds -/

private theorem nthOccurrence_le_of_bound {σ r : ℕ} {f : Fin σ → ℕ} {rangeArr : ℕ → Fin σ}
    (hvalid : IsValidRangeTable r f rangeArr) {a : Fin σ} {δ : ℕ} {offset c : ℝ}
    (hbound : ∀ b : Fin σ, (rangeCountBefore rangeArr b (nthOccurrence rangeArr a δ) : ℝ) ≤
      ((δ : ℝ) + offset) * (f b : ℝ) / (f a : ℝ) + c) :
    (nthOccurrence rangeArr a δ : ℝ) ≤
      ((δ : ℝ) + offset) * (2 ^ r : ℝ) / (f a : ℝ) + (σ : ℝ) * c := by
  have hsum_k : (nthOccurrence rangeArr a δ : ℝ) =
      ∑ b : Fin σ, (rangeCountBefore rangeArr b (nthOccurrence rangeArr a δ) : ℝ) := by
    exact_mod_cast eq_sum_rangeCountBefore rangeArr (nthOccurrence rangeArr a δ)
  have hsum_f : (∑ b : Fin σ, (f b : ℝ)) = (2 ^ r : ℝ) := by
    exact_mod_cast hvalid.sum_freq_eq_two_pow
  rw [hsum_k]
  calc
    ∑ b : Fin σ, (rangeCountBefore rangeArr b (nthOccurrence rangeArr a δ) : ℝ) ≤
        ∑ b : Fin σ, (((δ : ℝ) + offset) * (f b : ℝ) / (f a : ℝ) + c) :=
      Finset.sum_le_sum (fun b _ ↦ hbound b)
    _ = (((δ : ℝ) + offset) / (f a : ℝ)) * (∑ b : Fin σ, (f b : ℝ)) + (σ : ℝ) * c := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun b _ ↦ by ring
    _ = ((δ : ℝ) + offset) * (2 ^ r : ℝ) / (f a : ℝ) + (σ : ℝ) * c := by rw [hsum_f]; ring

private theorem tansEncodeTop_le_of_bound {σ r : ℕ} {f : Fin σ → ℕ} {rangeArr : ℕ → Fin σ}
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {a : Fin σ} {x : ℕ} (hx1 : f a ≤ x) (hx2 : x < 2 * f a)
    {offset c : ℝ}
    (hshuf : (shuffleFromRange r f hf rangeArr (cumFreq f a + x % f a) : ℝ) ≤
      (((x % f a : ℕ) : ℝ) + offset) * (2 ^ r : ℝ) / (f a : ℝ) + c) :
    (tansEncodeTop r f (shuffleFromRange r f hf rangeArr) a x : ℝ) ≤
      ((2 ^ r : ℝ) / (f a : ℝ)) * (x : ℝ) + offset * (2 ^ r : ℝ) / (f a : ℝ) + c := by
  have hfa : 0 < f a := by omega
  have hfa_r : (0 : ℝ) < (f a : ℝ) := Nat.cast_pos.mpr hfa
  have hmod_eq : x % f a = x - f a := by
    rw [Nat.mod_eq_sub_mod hx1, Nat.mod_eq_of_lt (by omega)]
  have hx_add : (f a : ℝ) + ((x % f a : ℕ) : ℝ) = (x : ℝ) := by
    rw [hmod_eq, Nat.cast_sub hx1, add_sub_cancel]
  rw [tansEncodeTop_def]; push_cast
  calc
    (2 ^ r : ℝ) + (shuffleFromRange r f hf rangeArr (cumFreq f a + x % f a) : ℝ) ≤
        (2 ^ r : ℝ) + ((((x % f a : ℕ) : ℝ) + offset) * (2 ^ r : ℝ) / (f a : ℝ) + c) := by
      linarith
    _ = ((2 ^ r : ℝ) / (f a : ℝ)) * ((f a : ℝ) + ((x % f a : ℕ) : ℝ)) +
          offset * (2 ^ r : ℝ) / (f a : ℝ) + c := by
      have hne : (f a : ℝ) ≠ 0 := hfa_r.ne'; field_simp [hne]; ring
    _ = ((2 ^ r : ℝ) / (f a : ℝ)) * (x : ℝ) + offset * (2 ^ r : ℝ) / (f a : ℝ) + c := by
      rw [hx_add]

private theorem logb_two_tansEncodeTop_sub_le_of_bound {σ r : ℕ} {f : Fin σ → ℕ}
    {shuffle : ℕ → ℕ} {a : Fin σ} {x : ℕ} (hx1 : f a ≤ x) (_hx2 : x < 2 * f a)
    {offset c : ℝ} (hoff0 : 0 ≤ offset) (hc0 : 0 ≤ c)
    (htop : (tansEncodeTop r f shuffle a x : ℝ) ≤
      ((2 ^ r : ℝ) / (f a : ℝ)) * (x : ℝ) + offset * (2 ^ r : ℝ) / (f a : ℝ) + c) :
    Real.logb 2 ((tansEncodeTop r f shuffle a x : ℕ) : ℝ) - Real.logb 2 (x : ℝ) ≤
      Real.logb 2 ((2 ^ r : ℝ) / (f a : ℝ)) +
        (offset / (f a : ℝ) + c / (2 ^ r : ℝ)) * Real.logb 2 (Real.exp 1) := by
  set x' := tansEncodeTop r f shuffle a x
  have hfa : 0 < f a := by omega
  have hx_pos : 0 < x := lt_of_lt_of_le hfa hx1
  have hx'_pos : 0 < x' := lt_of_lt_of_le (Nat.two_pow_pos r) (two_pow_le_tansEncodeTop r f _ a x)
  have hfa_r : (0 : ℝ) < (f a : ℝ) := Nat.cast_pos.mpr hfa
  have hx_r : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx_pos
  have hx'_r : (0 : ℝ) < (x' : ℝ) := Nat.cast_pos.mpr hx'_pos
  have hpow_r : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
  have hratio_pos : 0 < (2 ^ r : ℝ) / (f a : ℝ) := div_pos hpow_r hfa_r
  set ε := offset / (f a : ℝ) + c / (2 ^ r : ℝ)
  have hε_nonneg : 0 ≤ ε := by positivity
  have h1_pos : 0 < 1 + ε := by linarith
  have hdiv_ge : 1 ≤ (x : ℝ) / (f a : ℝ) := (one_le_div hfa_r).mpr (Nat.cast_le.mpr hx1)
  have hterm1 : offset * (2 ^ r : ℝ) / (f a : ℝ) ≤
      ((2 ^ r : ℝ) / (f a : ℝ)) * (offset / (f a : ℝ)) * (x : ℝ) := by
    calc
      offset * (2 ^ r : ℝ) / (f a : ℝ) =
          (offset * (2 ^ r : ℝ) / (f a : ℝ)) * 1 := (mul_one _).symm
      _ ≤ (offset * (2 ^ r : ℝ) / (f a : ℝ)) * ((x : ℝ) / (f a : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv_ge (by positivity)
      _ = ((2 ^ r : ℝ) / (f a : ℝ)) * (offset / (f a : ℝ)) * (x : ℝ) := by ring
  have hterm2 : c ≤ ((2 ^ r : ℝ) / (f a : ℝ)) * (c / (2 ^ r : ℝ)) * (x : ℝ) := by
    calc
      c = c * 1 := (mul_one _).symm
      _ ≤ c * ((x : ℝ) / (f a : ℝ)) := mul_le_mul_of_nonneg_left hdiv_ge hc0
      _ = ((2 ^ r : ℝ) / (f a : ℝ)) * (c / (2 ^ r : ℝ)) * (x : ℝ) := by
        have hne : (2 ^ r : ℝ) ≠ 0 := hpow_r.ne'; field_simp [hne]
  have hx'_le2 : (x' : ℝ) ≤ (((2 ^ r : ℝ) / (f a : ℝ)) * (1 + ε)) * (x : ℝ) := by
    dsimp only [ε]; linarith
  have hdiv_le : (x' : ℝ) / (x : ℝ) ≤ ((2 ^ r : ℝ) / (f a : ℝ)) * (1 + ε) :=
    (div_le_iff₀ hx_r).mpr hx'_le2
  rw [← Real.logb_div hx'_r.ne' hx_r.ne']
  calc
    Real.logb 2 ((x' : ℝ) / (x : ℝ)) ≤
        Real.logb 2 (((2 ^ r : ℝ) / (f a : ℝ)) * (1 + ε)) :=
      Real.logb_le_logb_of_le (by norm_num) (div_pos hx'_r hx_r) hdiv_le
    _ = Real.logb 2 ((2 ^ r : ℝ) / (f a : ℝ)) + Real.logb 2 (1 + ε) :=
      Real.logb_mul hratio_pos.ne' h1_pos.ne'
    _ ≤ Real.logb 2 ((2 ^ r : ℝ) / (f a : ℝ)) + ε * Real.logb 2 (Real.exp 1) := by
      have hlog := logb_two_one_add_le (x := ε) (by linarith); linarith

private theorem logb_two_tansPush_sub_le_of_bound {σ r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (hvalid : IsValidRangeTable r f rangeArr)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {w : ℕ} {a : Fin σ} (hfa : 0 < f a) (hw : 2 ^ r ≤ w)
    {B : ℝ}
    (htop : ∀ {x : ℕ}, f a ≤ x → x < 2 * f a →
      Real.logb 2 ((tansEncodeTop r f (shuffleFromRange r f hf rangeArr) a x : ℕ) : ℝ) -
        Real.logb 2 (x : ℝ) ≤ B) :
    Real.logb 2 ((tansPush r f (shuffleFromRange r f hf rangeArr) w a : ℕ) : ℝ) -
        Real.logb 2 (w : ℝ) ≤ B := by
  have hshuf : IsValidShuffle r f (shuffleFromRange r f hf rangeArr) :=
    isValidShuffle_shuffleFromRange hf hvalid
  have hfar : f a ≤ 2 ^ r := by
    rw [← hf]; exact Finset.single_le_sum (fun b _ ↦ Nat.zero_le (f b)) (Finset.mem_univ a)
  have hfw : f a ≤ w := hfar.trans hw
  exact (Papers.arxiv_2201_02514.logb_two_tansPush_sub_le hshuf hfa hfar hw).trans
    (htop (le_extractTopBits hfa hfw) (extractTopBits_lt_two_mul hfa hfw))

private theorem tansEncodeSeq_approx_logb_le_of_bound {σ r : ℕ} {fHat : Fin σ → ℕ}
    (shuffle : ℕ → ℕ) {w₀ : ℕ} (hw₀ : 2 ^ r ≤ w₀) {s : List (Fin σ)}
    (hs : ∀ a ∈ s, 0 < fHat a) {offset c : ℝ}
    (hpush : ∀ {w : ℕ} {a : Fin σ}, 0 < fHat a → 2 ^ r ≤ w →
      Real.logb 2 ((tansPush r fHat shuffle w a : ℕ) : ℝ) - Real.logb 2 (w : ℝ) ≤
        Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ)) +
          (offset / (fHat a : ℝ) + c / (2 ^ r : ℝ)) * Real.logb 2 (Real.exp 1)) :
    Real.logb 2 ((tansEncodeSeq r fHat shuffle w₀ s : ℕ) : ℝ) ≤
      (∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ))) +
        ((∑ a : Fin σ, (seqFreq s a : ℝ) * (offset / (fHat a : ℝ))) +
          c * (s.length : ℝ) / (2 ^ r : ℝ)) * Real.logb 2 (Real.exp 1) +
            Real.logb 2 (w₀ : ℝ) := by
  set B : Fin σ → ℝ := fun a ↦ Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ)) +
    (offset / (fHat a : ℝ) + c / (2 ^ r : ℝ)) * Real.logb 2 (Real.exp 1)
  have htele := logb_two_foldl_le_sum_seqFreq_mul_add
    (tansPush r fHat shuffle) w₀ (2 ^ r) B s hw₀ (Nat.two_pow_pos r)
    (fun w a _ _ ↦ two_pow_le_tansPush r fHat shuffle w a) (fun w a hw ha ↦ hpush (hs a ha) hw)
  rw [← tansEncodeSeq_def] at htele
  have hsum_freq : (∑ a : Fin σ, (seqFreq s a : ℝ)) = (s.length : ℝ) := by
    exact_mod_cast sum_seqFreq_eq_length s
  have hsum_B : ∑ a : Fin σ, (seqFreq s a : ℝ) * B a =
      (∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ))) +
        ((∑ a : Fin σ, (seqFreq s a : ℝ) * (offset / (fHat a : ℝ))) +
          c * (s.length : ℝ) / (2 ^ r : ℝ)) * Real.logb 2 (Real.exp 1) := by
    calc
      ∑ a : Fin σ, (seqFreq s a : ℝ) * B a = ∑ a : Fin σ,
          ((seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ)) +
            ((seqFreq s a : ℝ) * (offset / (fHat a : ℝ)) * Real.logb 2 (Real.exp 1) +
              (seqFreq s a : ℝ) * (c / (2 ^ r : ℝ) * Real.logb 2 (Real.exp 1)))) :=
        Finset.sum_congr rfl fun a _ ↦ by dsimp only [B]; ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
          hsum_freq]; ring
  linarith

private theorem tansEncodeSeq_logb_le_of_offset {σ : ℕ} {offset : ℝ} (hoff0 : 0 ≤ offset)
    {r : ℕ} {s : List (Fin σ)} (hf : ∑ b : Fin σ, seqFreq s b = 2 ^ r) {w₀ : ℕ}
    {shuffle : ℕ → ℕ}
    (hstep : Real.logb 2 ((tansEncodeSeq r (seqFreq s) shuffle w₀ s : ℕ) : ℝ) ≤
      (∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (seqFreq s a : ℝ))) +
        ((∑ a : Fin σ, (seqFreq s a : ℝ) * (offset / (seqFreq s a : ℝ))) +
          (σ : ℝ) * (1 - offset) * (s.length : ℝ) / (2 ^ r : ℝ)) *
            Real.logb 2 (Real.exp 1) + Real.logb 2 (w₀ : ℝ)) :
    Real.logb 2 ((tansEncodeSeq r (seqFreq s) shuffle w₀ s : ℕ) : ℝ) ≤
      entropyFormula (2 ^ r) (seqFreq s) +
        (σ : ℝ) * Real.logb 2 (Real.exp 1) + Real.logb 2 (w₀ : ℝ) := by
  have hlen : s.length = 2 ^ r := (sum_seqFreq_eq_length s).symm.trans hf
  have hent : entropyFormula (2 ^ r) (seqFreq s) =
      ∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (seqFreq s a : ℝ)) := by
    rw [entropyFormula_def]; push_cast; rfl
  rw [← hent, hlen] at hstep
  have hpow_ne : (2 ^ r : ℝ) ≠ 0 := by positivity
  have hcancel : (σ : ℝ) * (1 - offset) * ((2 ^ r : ℕ) : ℝ) / (2 ^ r : ℝ) =
      (σ : ℝ) * (1 - offset) := by push_cast; field_simp [hpow_ne]
  have hcoeff : (∑ a : Fin σ, (seqFreq s a : ℝ) * (offset / (seqFreq s a : ℝ))) +
      (σ : ℝ) * (1 - offset) * ((2 ^ r : ℕ) : ℝ) / (2 ^ r : ℝ) ≤ (σ : ℝ) := by
    have h1 := sum_mul_div_self_le hoff0 (seqFreq s); linarith
  have hmul : ((∑ a : Fin σ, (seqFreq s a : ℝ) * (offset / (seqFreq s a : ℝ))) +
      (σ : ℝ) * (1 - offset) * ((2 ^ r : ℕ) : ℝ) / (2 ^ r : ℝ)) * Real.logb 2 (Real.exp 1) ≤
      (σ : ℝ) * Real.logb 2 (Real.exp 1) :=
    mul_le_mul_of_nonneg_right hcoeff logb_two_exp_one_pos.le
  linarith

/-! ### Section 3.3 & 4.1: Arbitrary-Tie-Breaking PQ Single-Step Upper Bounds -/

/-- Rearranged form `k_b ≤ (δ + offset) · (f_b / f_a) + (1 - offset)` of the PQ inequality for
`IsDudaPQRange offset r f rangeArr`, valid for every `b : Fin σ` (Section 3.3 and 4.1). -/
theorem IsDudaPQRange.rangeCountBefore_nthOccurrence_le {σ : ℕ} {offset : ℝ} {r : ℕ}
    {f : Fin σ → ℕ} {rangeArr : ℕ → Fin σ} (h : IsDudaPQRange offset r f rangeArr)
    {a : Fin σ} {δ : ℕ} (hδ : δ < f a) (b : Fin σ) :
    (rangeCountBefore rangeArr b (nthOccurrence rangeArr a δ) : ℝ) ≤
      ((δ : ℝ) + offset) * (f b : ℝ) / (f a : ℝ) + (1 - offset) := by
  have hoff1 : offset < 1 := ((isDudaPQRange_def offset r f rangeArr).mp h).2.1
  have hvalid : IsValidRangeTable r f rangeArr := h.isValidRangeTable
  have hk : nthOccurrence rangeArr a δ < 2 ^ r := hvalid.nthOccurrence_lt_two_pow hδ
  rcases Nat.eq_zero_or_pos (f b) with hfb0 | hfb
  · have hcnt0 : rangeCountBefore rangeArr b (nthOccurrence rangeArr a δ) = 0 := by
      have hle := hvalid.rangeCountBefore_le_freq b hk.le; omega
    simp only [hcnt0, Nat.cast_zero, hfb0, mul_zero, zero_div, zero_add]; linarith
  · have hstep := h.priority_inequality hk hfb
    rw [hvalid.rangeArr_nthOccurrence hδ, hvalid.rangeCountBefore_nthOccurrence hδ] at hstep
    have hpow : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
    have hfb_r : (0 : ℝ) < (f b : ℝ) := Nat.cast_pos.mpr hfb
    have h1 : ((rangeCountBefore rangeArr b (nthOccurrence rangeArr a δ) : ℝ) - 1 + offset) /
          (f b : ℝ) ≤ ((δ : ℝ) + offset) / (f a : ℝ) := by
      have hmul : ((rangeCountBefore rangeArr b (nthOccurrence rangeArr a δ) : ℝ) - 1 + offset) /
            (f b : ℝ) * (2 ^ r : ℝ) ≤ ((δ : ℝ) + offset) / (f a : ℝ) * (2 ^ r : ℝ) := by
        calc
          ((rangeCountBefore rangeArr b (nthOccurrence rangeArr a δ) : ℝ) - 1 + offset) /
                (f b : ℝ) * (2 ^ r : ℝ) =
              ((rangeCountBefore rangeArr b (nthOccurrence rangeArr a δ) : ℝ) - 1 + offset) *
                ((2 ^ r : ℝ) / (f b : ℝ)) := by ring
          _ ≤ ((δ : ℝ) + offset) * ((2 ^ r : ℝ) / (f a : ℝ)) := hstep
          _ = ((δ : ℝ) + offset) / (f a : ℝ) * (2 ^ r : ℝ) := by ring
      exact le_of_mul_le_mul_right hmul hpow
    have h2 : (rangeCountBefore rangeArr b (nthOccurrence rangeArr a δ) : ℝ) - 1 + offset ≤
        ((δ : ℝ) + offset) / (f a : ℝ) * (f b : ℝ) := (div_le_iff₀ hfb_r).mp h1
    linarith [show ((δ : ℝ) + offset) / (f a : ℝ) * (f b : ℝ) =
      ((δ : ℝ) + offset) * (f b : ℝ) / (f a : ℝ) by ring]

/-- Occurrence-index upper bound `k ≤ (δ + offset) · (2^r / f_a) + σ · (1 - offset)` under
`IsDudaPQRange` (Section 3.3 and Section 4.1). -/
theorem IsDudaPQRange.nthOccurrence_le {σ : ℕ} {offset : ℝ} {r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsDudaPQRange offset r f rangeArr) {a : Fin σ} {δ : ℕ}
    (hδ : δ < f a) :
    (nthOccurrence rangeArr a δ : ℝ) ≤
      ((δ : ℝ) + offset) * (2 ^ r : ℝ) / (f a : ℝ) + (σ : ℝ) * (1 - offset) :=
  nthOccurrence_le_of_bound h.isValidRangeTable (h.rangeCountBefore_nthOccurrence_le hδ)

/-- Shuffle-table upper bound `shuffle[c_a + δ] ≤ (δ + offset) · (2^r / f_a) + σ · (1 - offset)`
under `IsDudaPQRange` (Section 4.1). -/
theorem IsDudaPQRange.shuffleFromRange_cumFreq_add_le {σ : ℕ} {offset : ℝ} {r : ℕ}
    {f : Fin σ → ℕ} {rangeArr : ℕ → Fin σ} (h : IsDudaPQRange offset r f rangeArr)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {a : Fin σ} {δ : ℕ} (hδ : δ < f a) :
    (shuffleFromRange r f hf rangeArr (cumFreq f a + δ) : ℝ) ≤
      ((δ : ℝ) + offset) * (2 ^ r : ℝ) / (f a : ℝ) + (σ : ℝ) * (1 - offset) := by
  rw [shuffleFromRange_cumFreq_add hf rangeArr hδ]; exact h.nthOccurrence_le hδ

/-- Top-bit upper bound `x' ≤ (2^r / f_a) · x + offset · (2^r / f_a) + σ · (1 - offset)` under
`IsDudaPQRange` when `f a ≤ x < 2 · f a` (Section 4.1). -/
theorem IsDudaPQRange.tansEncodeTop_le_add {σ : ℕ} {offset : ℝ} {r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsDudaPQRange offset r f rangeArr)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {a : Fin σ} {x : ℕ}
    (hx1 : f a ≤ x) (hx2 : x < 2 * f a) :
    (tansEncodeTop r f (shuffleFromRange r f hf rangeArr) a x : ℝ) ≤
      ((2 ^ r : ℝ) / (f a : ℝ)) * (x : ℝ) +
        offset * (2 ^ r : ℝ) / (f a : ℝ) + (σ : ℝ) * (1 - offset) :=
  tansEncodeTop_le_of_bound hf hx1 hx2
    (h.shuffleFromRange_cumFreq_add_le hf (Nat.mod_lt x (by omega)))

/-- Single-step top-bit logarithmic bound under `IsDudaPQRange` (Section 4.1). -/
theorem IsDudaPQRange.logb_two_tansEncodeTop_sub_le {σ : ℕ} {offset : ℝ} {r : ℕ}
    {f : Fin σ → ℕ} {rangeArr : ℕ → Fin σ} (h : IsDudaPQRange offset r f rangeArr)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {a : Fin σ} {x : ℕ}
    (hx1 : f a ≤ x) (hx2 : x < 2 * f a) :
    Real.logb 2 ((tansEncodeTop r f (shuffleFromRange r f hf rangeArr) a x : ℕ) : ℝ) -
        Real.logb 2 (x : ℝ) ≤
      Real.logb 2 ((2 ^ r : ℝ) / (f a : ℝ)) +
        (offset / (f a : ℝ) + (σ : ℝ) * (1 - offset) / (2 ^ r : ℝ)) *
          Real.logb 2 (Real.exp 1) := by
  have hdef := (isDudaPQRange_def offset r f rangeArr).mp h
  have hc0 : 0 ≤ (σ : ℝ) * (1 - offset) :=
    mul_nonneg (Nat.cast_nonneg σ) (sub_nonneg.mpr hdef.2.1.le)
  exact logb_two_tansEncodeTop_sub_le_of_bound hx1 hx2 hdef.1 hc0
    (h.tansEncodeTop_le_add hf hx1 hx2)

/-- Single-step state logarithmic bound for `tansPush` under `IsDudaPQRange` (Section 4.1). -/
theorem IsDudaPQRange.logb_two_tansPush_sub_le {σ : ℕ} {offset : ℝ} {r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsDudaPQRange offset r f rangeArr)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {w : ℕ} {a : Fin σ}
    (hfa : 0 < f a) (hw : 2 ^ r ≤ w) :
    Real.logb 2 ((tansPush r f (shuffleFromRange r f hf rangeArr) w a : ℕ) : ℝ) -
        Real.logb 2 (w : ℝ) ≤
      Real.logb 2 ((2 ^ r : ℝ) / (f a : ℝ)) +
        (offset / (f a : ℝ) + (σ : ℝ) * (1 - offset) / (2 ^ r : ℝ)) *
          Real.logb 2 (Real.exp 1) :=
  logb_two_tansPush_sub_le_of_bound h.isValidRangeTable hf hfa hw
    (fun hx1 hx2 ↦ h.logb_two_tansEncodeTop_sub_le hf hx1 hx2)

/-! ### Section 4.1: Simplified Duda's Initialization Single-Step Upper Bounds -/

/-- Summing `k_b ≤ δ · (f_b / f_a) + 1` (Equation `(9)`, `\label{eq:kb-inequality}`) yields
`k ≤ δ · (2^r / f_a) + σ` for `k = nthOccurrence rangeArr a δ` (Section 4.1). -/
theorem IsSimpleDudaRange.nthOccurrence_le {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsSimpleDudaRange r f rangeArr) {a : Fin σ} {δ : ℕ}
    (hδ : δ < f a) :
    (nthOccurrence rangeArr a δ : ℝ) ≤ (δ : ℝ) * (2 ^ r : ℝ) / (f a : ℝ) + (σ : ℝ) := by
  have hvalid : IsValidRangeTable r f rangeArr := ((isSimpleDudaRange_def r f rangeArr).mp h).1
  have h1 := nthOccurrence_le_of_bound (offset := 0) (c := 1) hvalid (fun b ↦ by
    simpa only [add_zero] using h.rangeCountBefore_nthOccurrence_le hδ b)
  simpa only [add_zero, mul_one] using h1

/-- Upper bound `shuffle[c_a + δ] ≤ δ · (2^r / f_a) + σ` under `IsSimpleDudaRange` (Section 4.1).
-/
theorem IsSimpleDudaRange.shuffleFromRange_cumFreq_add_le {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsSimpleDudaRange r f rangeArr)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {a : Fin σ} {δ : ℕ} (hδ : δ < f a) :
    (shuffleFromRange r f hf rangeArr (cumFreq f a + δ) : ℝ) ≤
      (δ : ℝ) * (2 ^ r : ℝ) / (f a : ℝ) + (σ : ℝ) := by
  rw [shuffleFromRange_cumFreq_add hf rangeArr hδ]; exact h.nthOccurrence_le hδ

/-- Upper bound `x' ≤ (2^r / f_a) · x + σ` on `tansEncodeTop` under `IsSimpleDudaRange` when
`f a ≤ x < 2 · f a` (Section 4.1). -/
theorem IsSimpleDudaRange.tansEncodeTop_le_add_sigma {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsSimpleDudaRange r f rangeArr)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {a : Fin σ} {x : ℕ}
    (hx1 : f a ≤ x) (hx2 : x < 2 * f a) :
    (tansEncodeTop r f (shuffleFromRange r f hf rangeArr) a x : ℝ) ≤
      ((2 ^ r : ℝ) / (f a : ℝ)) * (x : ℝ) + (σ : ℝ) := by
  have h1 := tansEncodeTop_le_of_bound (offset := 0) (c := (σ : ℝ)) hf hx1 hx2 (by
    simpa only [add_zero] using h.shuffleFromRange_cumFreq_add_le hf (Nat.mod_lt x (by omega)))
  simpa only [zero_mul, zero_div, add_zero] using h1

/-- Single-step top-bit logarithmic upper bound under simplified Duda's initialization
(Section 4.1). -/
theorem IsSimpleDudaRange.logb_two_tansEncodeTop_sub_le {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsSimpleDudaRange r f rangeArr)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {a : Fin σ} {x : ℕ}
    (hx1 : f a ≤ x) (hx2 : x < 2 * f a) :
    Real.logb 2 ((tansEncodeTop r f (shuffleFromRange r f hf rangeArr) a x : ℕ) : ℝ) -
        Real.logb 2 (x : ℝ) ≤
      Real.logb 2 ((2 ^ r : ℝ) / (f a : ℝ)) +
        (σ : ℝ) / (2 ^ r : ℝ) * Real.logb 2 (Real.exp 1) := by
  have h1 := logb_two_tansEncodeTop_sub_le_of_bound (offset := 0) (c := (σ : ℝ)) hx1 hx2 le_rfl
    (Nat.cast_nonneg σ) (by
      simpa only [zero_mul, zero_div, add_zero] using h.tansEncodeTop_le_add_sigma hf hx1 hx2)
  simpa only [zero_div, zero_add] using h1

/-- Single-step state logarithmic upper bound for `tansPush` under simplified Duda
initialization (Section 4.1). -/
theorem IsSimpleDudaRange.logb_two_tansPush_sub_le {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsSimpleDudaRange r f rangeArr)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {w : ℕ} {a : Fin σ} (hfa : 0 < f a) (hw : 2 ^ r ≤ w) :
    Real.logb 2 ((tansPush r f (shuffleFromRange r f hf rangeArr) w a : ℕ) : ℝ) -
        Real.logb 2 (w : ℝ) ≤
      Real.logb 2 ((2 ^ r : ℝ) / (f a : ℝ)) + (σ : ℝ) / (2 ^ r : ℝ) * Real.logb 2 (Real.exp 1) :=
  logb_two_tansPush_sub_le_of_bound ((isSimpleDudaRange_def r f rangeArr).mp h).1 hf hfa hw
    (fun hx1 hx2 ↦ h.logb_two_tansEncodeTop_sub_le hf hx1 hx2)

/-! ### Section 4.1: Duda's Original Precise Initialization Single-Step Upper Bounds -/

/-- Summing `k_b ≤ (δ + 1 / 2) · (f_b / f_a) + 1 / 2` yields
`k ≤ (δ + 1 / 2) · (2^r / f_a) + σ / 2` under `IsPreciseDudaRange` (Section 4.1). -/
theorem IsPreciseDudaRange.nthOccurrence_le {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsPreciseDudaRange r f rangeArr) {a : Fin σ} {δ : ℕ}
    (hδ : δ < f a) :
    (nthOccurrence rangeArr a δ : ℝ) ≤
      ((δ : ℝ) + 1 / 2) * (2 ^ r : ℝ) / (f a : ℝ) + (σ : ℝ) / 2 := by
  have hvalid : IsValidRangeTable r f rangeArr := ((isPreciseDudaRange_def r f rangeArr).mp h).1
  have h1 := nthOccurrence_le_of_bound (offset := 1 / 2) (c := 1 / 2) hvalid
    (h.rangeCountBefore_nthOccurrence_le hδ)
  linarith

/-- Upper bound `shuffle[c_a + δ] ≤ (δ + 1 / 2) · (2^r / f_a) + σ / 2` under `IsPreciseDudaRange`
(Section 4.1). -/
theorem IsPreciseDudaRange.shuffleFromRange_cumFreq_add_le {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsPreciseDudaRange r f rangeArr)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {a : Fin σ} {δ : ℕ} (hδ : δ < f a) :
    (shuffleFromRange r f hf rangeArr (cumFreq f a + δ) : ℝ) ≤
      ((δ : ℝ) + 1 / 2) * (2 ^ r : ℝ) / (f a : ℝ) + (σ : ℝ) / 2 := by
  rw [shuffleFromRange_cumFreq_add hf rangeArr hδ]; exact h.nthOccurrence_le hδ

/-- Upper bound `x' ≤ (2^r / f_a) · x + 2^r / (2 f_a) + σ / 2` on `tansEncodeTop` under
`IsPreciseDudaRange` when `f a ≤ x < 2 · f a` (Section 4.1). -/
theorem IsPreciseDudaRange.tansEncodeTop_le_add_half {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsPreciseDudaRange r f rangeArr)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {a : Fin σ} {x : ℕ}
    (hx1 : f a ≤ x) (hx2 : x < 2 * f a) :
    (tansEncodeTop r f (shuffleFromRange r f hf rangeArr) a x : ℝ) ≤
      ((2 ^ r : ℝ) / (f a : ℝ)) * (x : ℝ) + (2 ^ r : ℝ) / (2 * (f a : ℝ)) + (σ : ℝ) / 2 := by
  have h1 := tansEncodeTop_le_of_bound (offset := 1 / 2) (c := (σ : ℝ) / 2) hf hx1 hx2
    (h.shuffleFromRange_cumFreq_add_le hf (Nat.mod_lt x (by omega)))
  have heq : (1 / 2 : ℝ) * (2 ^ r : ℝ) / (f a : ℝ) = (2 ^ r : ℝ) / (2 * (f a : ℝ)) := by ring
  linarith

/-- Single-step top-bit logarithmic upper bound under Duda's original precise initialization
(Section 4.1). -/
theorem IsPreciseDudaRange.logb_two_tansEncodeTop_sub_le {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsPreciseDudaRange r f rangeArr)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {a : Fin σ} {x : ℕ}
    (hx1 : f a ≤ x) (hx2 : x < 2 * f a) :
    Real.logb 2 ((tansEncodeTop r f (shuffleFromRange r f hf rangeArr) a x : ℕ) : ℝ) -
        Real.logb 2 (x : ℝ) ≤
      Real.logb 2 ((2 ^ r : ℝ) / (f a : ℝ)) +
        (1 / (2 * (f a : ℝ)) + (σ : ℝ) / (2 * (2 ^ r : ℝ))) * Real.logb 2 (Real.exp 1) := by
  have htop : (tansEncodeTop r f (shuffleFromRange r f hf rangeArr) a x : ℝ) ≤
      ((2 ^ r : ℝ) / (f a : ℝ)) * (x : ℝ) + (1 / 2 : ℝ) * (2 ^ r : ℝ) / (f a : ℝ) +
        (σ : ℝ) / 2 := by
    have h1 := h.tansEncodeTop_le_add_half hf hx1 hx2
    linarith [show (1 / 2 : ℝ) * (2 ^ r : ℝ) / (f a : ℝ) =
      (2 ^ r : ℝ) / (2 * (f a : ℝ)) by ring]
  have hlog := logb_two_tansEncodeTop_sub_le_of_bound (offset := 1 / 2) (c := (σ : ℝ) / 2)
    hx1 hx2 (by norm_num) (by positivity) htop
  have heq : (1 / 2 : ℝ) / (f a : ℝ) + ((σ : ℝ) / 2) / (2 ^ r : ℝ) =
      1 / (2 * (f a : ℝ)) + (σ : ℝ) / (2 * (2 ^ r : ℝ)) := by ring
  rw [heq] at hlog
  exact hlog

/-- Single-step state logarithmic upper bound for `tansPush` under Duda's original precise
initialization (Section 4.1). -/
theorem IsPreciseDudaRange.logb_two_tansPush_sub_le {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsPreciseDudaRange r f rangeArr)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {w : ℕ} {a : Fin σ} (hfa : 0 < f a) (hw : 2 ^ r ≤ w) :
    Real.logb 2 ((tansPush r f (shuffleFromRange r f hf rangeArr) w a : ℕ) : ℝ) -
        Real.logb 2 (w : ℝ) ≤
      Real.logb 2 ((2 ^ r : ℝ) / (f a : ℝ)) +
        (1 / (2 * (f a : ℝ)) + (σ : ℝ) / (2 * (2 ^ r : ℝ))) * Real.logb 2 (Real.exp 1) :=
  logb_two_tansPush_sub_le_of_bound ((isPreciseDudaRange_def r f rangeArr).mp h).1 hf hfa hw
    (fun hx1 hx2 ↦ h.logb_two_tansEncodeTop_sub_le hf hx1 hx2)

/-! ### Section 4.1: Arbitrary-Tie-Breaking PQ Sequence Upper Bounds (Theorems 1 & 2) -/

/-- General `w₀ ≥ 2^r` approximate-frequency upper bound (`\label{thm:upper-bound2}`) under
`IsDudaPQRange` (Section 4.1). -/
theorem IsDudaPQRange.tansEncodeSeq_approx_logb_le_of_le {σ : ℕ} {offset : ℝ} {r : ℕ}
    {fHat : Fin σ → ℕ} {rangeArr : ℕ → Fin σ} (h : IsDudaPQRange offset r fHat rangeArr)
    (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {w₀ : ℕ} (hw₀ : 2 ^ r ≤ w₀)
    {s : List (Fin σ)} (hs : ∀ a ∈ s, 0 < fHat a) :
    Real.logb 2 ((tansEncodeSeq r fHat (shuffleFromRange r fHat hfHat rangeArr)
        w₀ s : ℕ) : ℝ) ≤
      (∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ))) +
        ((∑ a : Fin σ, (seqFreq s a : ℝ) * (offset / (fHat a : ℝ))) +
          (σ : ℝ) * (1 - offset) * (s.length : ℝ) / (2 ^ r : ℝ)) *
            Real.logb 2 (Real.exp 1) + Real.logb 2 (w₀ : ℝ) :=
  tansEncodeSeq_approx_logb_le_of_bound (shuffleFromRange r fHat hfHat rangeArr) hw₀ hs
    (fun hfa hw ↦ h.logb_two_tansPush_sub_le hfHat hfa hw)

/-- Approximate-frequency upper bound (`\label{thm:upper-bound2}`, `w₀ = 2^r`) under
`IsDudaPQRange`. -/
theorem IsDudaPQRange.tansEncodeSeq_approx_logb_le {σ : ℕ} {offset : ℝ} {r : ℕ}
    {fHat : Fin σ → ℕ} {rangeArr : ℕ → Fin σ} (h : IsDudaPQRange offset r fHat rangeArr)
    (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {s : List (Fin σ)} (hs : ∀ a ∈ s, 0 < fHat a) :
    Real.logb 2 ((tansEncodeSeq r fHat (shuffleFromRange r fHat hfHat rangeArr)
        (2 ^ r) s : ℕ) : ℝ) ≤
      (∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ))) +
        ((∑ a : Fin σ, (seqFreq s a : ℝ) * (offset / (fHat a : ℝ))) +
          (σ : ℝ) * (1 - offset) * (s.length : ℝ) / (2 ^ r : ℝ)) *
            Real.logb 2 (Real.exp 1) + (r : ℝ) := by
  have hstep := h.tansEncodeSeq_approx_logb_le_of_le hfHat le_rfl hs
  rwa [logb_two_two_pow] at hstep

/-- General `w₀ ≥ 2^r` Theorem 1 upper bound (`\label{thm:upper-bound}`) under `IsDudaPQRange`:
since `σ · offset + σ · (1 - offset) = σ`, every `offset ∈ [0, 1)` yields `σ log₂ e + log₂ w₀`. -/
theorem IsDudaPQRange.tansEncodeSeq_logb_le_of_le {σ : ℕ} {offset : ℝ} {r : ℕ}
    {s : List (Fin σ)} {rangeArr : ℕ → Fin σ} (h : IsDudaPQRange offset r (seqFreq s) rangeArr)
    (hf : ∑ b : Fin σ, seqFreq s b = 2 ^ r) {w₀ : ℕ} (hw₀ : 2 ^ r ≤ w₀) :
    Real.logb 2 ((tansEncodeSeq r (seqFreq s)
        (shuffleFromRange r (seqFreq s) hf rangeArr) w₀ s : ℕ) : ℝ) ≤
      entropyFormula (2 ^ r) (seqFreq s) + (σ : ℝ) * Real.logb 2 (Real.exp 1) +
        Real.logb 2 (w₀ : ℝ) :=
  tansEncodeSeq_logb_le_of_offset
    ((isDudaPQRange_def offset r (seqFreq s) rangeArr).mp h).1 hf
    (h.tansEncodeSeq_approx_logb_le_of_le hf hw₀ (fun _ ha ↦ seqFreq_pos_of_mem ha))

/-- Main upper bound (`\label{thm:upper-bound}`, `w₀ = 2^r`) under `IsDudaPQRange`. -/
theorem IsDudaPQRange.tansEncodeSeq_logb_le {σ : ℕ} {offset : ℝ} {r : ℕ}
    {s : List (Fin σ)} {rangeArr : ℕ → Fin σ} (h : IsDudaPQRange offset r (seqFreq s) rangeArr)
    (hf : ∑ b : Fin σ, seqFreq s b = 2 ^ r) :
    Real.logb 2 ((tansEncodeSeq r (seqFreq s)
        (shuffleFromRange r (seqFreq s) hf rangeArr) (2 ^ r) s : ℕ) : ℝ) ≤
      entropyFormula (2 ^ r) (seqFreq s) + (σ : ℝ) * Real.logb 2 (Real.exp 1) + (r : ℝ) := by
  have hstep := h.tansEncodeSeq_logb_le_of_le hf le_rfl
  rwa [logb_two_two_pow] at hstep

/-- Redundancy form of the main upper bound (`\label{thm:upper-bound}`) under `IsDudaPQRange`. -/
theorem IsDudaPQRange.tansEncodeSeq_redundancy_le {σ : ℕ} {offset : ℝ} {r : ℕ}
    {s : List (Fin σ)} {rangeArr : ℕ → Fin σ} (h : IsDudaPQRange offset r (seqFreq s) rangeArr)
    (hf : ∑ b : Fin σ, seqFreq s b = 2 ^ r) :
    redundancy (Real.logb 2 ((tansEncodeSeq r (seqFreq s)
        (shuffleFromRange r (seqFreq s) hf rangeArr) (2 ^ r) s : ℕ) : ℝ))
      (2 ^ r) (seqFreq s) ≤ (σ : ℝ) * Real.logb 2 (Real.exp 1) + (r : ℝ) := by
  rw [redundancy_def]; have hlog := h.tansEncodeSeq_logb_le hf; linarith

/-! ### Section 4.1: Simplified & Precise Duda Sequence Upper Bounds (Theorems 1 & 2) -/

/-- General `w₀ ≥ 2^r` approximate-frequency upper bound (`\label{thm:upper-bound2}`) for
simplified Duda initialization. -/
theorem IsSimpleDudaRange.tansEncodeSeq_approx_logb_le_of_le {σ : ℕ} {r : ℕ}
    {fHat : Fin σ → ℕ} {rangeArr : ℕ → Fin σ} (h : IsSimpleDudaRange r fHat rangeArr)
    (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {w₀ : ℕ} (hw₀ : 2 ^ r ≤ w₀)
    {s : List (Fin σ)} (hs : ∀ a ∈ s, 0 < fHat a) :
    Real.logb 2 ((tansEncodeSeq r fHat (shuffleFromRange r fHat hfHat rangeArr)
        w₀ s : ℕ) : ℝ) ≤
      (∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ))) +
        (σ : ℝ) * (s.length : ℝ) / (2 ^ r : ℝ) * Real.logb 2 (Real.exp 1) +
          Real.logb 2 (w₀ : ℝ) := by
  have h1 := tansEncodeSeq_approx_logb_le_of_bound (shuffleFromRange r fHat hfHat rangeArr)
    (offset := 0) (c := (σ : ℝ)) hw₀ hs (fun hfa hw ↦ by
      simpa only [zero_div, zero_add] using h.logb_two_tansPush_sub_le hfHat hfa hw)
  simpa only [zero_div, mul_zero, Finset.sum_const_zero, zero_add] using h1

/-- Approximate-frequency upper bound (`\label{thm:upper-bound2}`, `w₀ = 2^r`) for simplified
Duda initialization. -/
theorem IsSimpleDudaRange.tansEncodeSeq_approx_logb_le {σ : ℕ} {r : ℕ} {fHat : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsSimpleDudaRange r fHat rangeArr)
    (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {s : List (Fin σ)} (hs : ∀ a ∈ s, 0 < fHat a) :
    Real.logb 2 ((tansEncodeSeq r fHat (shuffleFromRange r fHat hfHat rangeArr)
        (2 ^ r) s : ℕ) : ℝ) ≤
      (∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ))) +
        (σ : ℝ) * (s.length : ℝ) / (2 ^ r : ℝ) * Real.logb 2 (Real.exp 1) + (r : ℝ) := by
  have hstep := h.tansEncodeSeq_approx_logb_le_of_le hfHat le_rfl hs
  rwa [logb_two_two_pow] at hstep

/-- General `w₀ ≥ 2^r` approximate-frequency upper bound (`\label{thm:upper-bound2}`) for
`simpleDudaRange fHat`. -/
theorem simpleDudaRange_tansEncodeSeq_approx_logb_le_of_le {σ : ℕ} [NeZero σ] {r : ℕ}
    {fHat : Fin σ → ℕ} (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {w₀ : ℕ} (hw₀ : 2 ^ r ≤ w₀)
    {s : List (Fin σ)} (hs : ∀ a ∈ s, 0 < fHat a) :
    Real.logb 2 ((tansEncodeSeq r fHat
        (shuffleFromRange r fHat hfHat (simpleDudaRange fHat)) w₀ s : ℕ) : ℝ) ≤
      (∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ))) +
        (σ : ℝ) * (s.length : ℝ) / (2 ^ r : ℝ) * Real.logb 2 (Real.exp 1) +
          Real.logb 2 (w₀ : ℝ) :=
  (isSimpleDudaRange_simpleDudaRange hfHat).tansEncodeSeq_approx_logb_le_of_le hfHat hw₀ hs

/-- Unconditional approximate-frequency upper bound (`\label{thm:upper-bound2}`) for
`simpleDudaRange fHat` (Algorithm 1). -/
theorem simpleDudaRange_tansEncodeSeq_approx_logb_le {σ : ℕ} [NeZero σ] {r : ℕ}
    {fHat : Fin σ → ℕ} (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {s : List (Fin σ)}
    (hs : ∀ a ∈ s, 0 < fHat a) :
    Real.logb 2 ((tansEncodeSeq r fHat
        (shuffleFromRange r fHat hfHat (simpleDudaRange fHat)) (2 ^ r) s : ℕ) : ℝ) ≤
      (∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ))) +
        (σ : ℝ) * (s.length : ℝ) / (2 ^ r : ℝ) * Real.logb 2 (Real.exp 1) + (r : ℝ) :=
  (isSimpleDudaRange_simpleDudaRange hfHat).tansEncodeSeq_approx_logb_le hfHat hs

/-- General `w₀ ≥ 2^r` approximate-frequency upper bound for Duda's original precise
initialization (Section 4.1). -/
theorem IsPreciseDudaRange.tansEncodeSeq_approx_logb_le_of_le {σ : ℕ} {r : ℕ}
    {fHat : Fin σ → ℕ} {rangeArr : ℕ → Fin σ} (h : IsPreciseDudaRange r fHat rangeArr)
    (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {w₀ : ℕ} (hw₀ : 2 ^ r ≤ w₀)
    {s : List (Fin σ)} (hs : ∀ a ∈ s, 0 < fHat a) :
    Real.logb 2 ((tansEncodeSeq r fHat (shuffleFromRange r fHat hfHat rangeArr)
        w₀ s : ℕ) : ℝ) ≤
      (∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ))) +
        ((∑ a : Fin σ, (seqFreq s a : ℝ) / (2 * (fHat a : ℝ))) +
          (σ : ℝ) * (s.length : ℝ) / (2 * (2 ^ r : ℝ))) * Real.logb 2 (Real.exp 1) +
            Real.logb 2 (w₀ : ℝ) := by
  have h1 := tansEncodeSeq_approx_logb_le_of_bound (shuffleFromRange r fHat hfHat rangeArr)
    (offset := 1 / 2) (c := (σ : ℝ) / 2) hw₀ hs (fun {w} {a} hfa hw ↦ by
      have hsub := h.logb_two_tansPush_sub_le hfHat hfa hw
      have heq : (1 / 2 : ℝ) / (fHat a : ℝ) + ((σ : ℝ) / 2) / (2 ^ r : ℝ) =
          1 / (2 * (fHat a : ℝ)) + (σ : ℝ) / (2 * (2 ^ r : ℝ)) := by ring
      rw [heq]; exact hsub)
  have hsum_eq : ∑ a : Fin σ, (seqFreq s a : ℝ) * ((1 / 2 : ℝ) / (fHat a : ℝ)) =
      ∑ a : Fin σ, (seqFreq s a : ℝ) / (2 * (fHat a : ℝ)) :=
    Finset.sum_congr rfl fun a _ ↦ by ring
  have heq : ((σ : ℝ) / 2) * (s.length : ℝ) / (2 ^ r : ℝ) =
      (σ : ℝ) * (s.length : ℝ) / (2 * (2 ^ r : ℝ)) := by ring
  rw [hsum_eq, heq] at h1
  exact h1

/-- Approximate-frequency upper bound (`w₀ = 2^r`) for Duda's original precise initialization
(Section 4.1). -/
theorem IsPreciseDudaRange.tansEncodeSeq_approx_logb_le {σ : ℕ} {r : ℕ} {fHat : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsPreciseDudaRange r fHat rangeArr)
    (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {s : List (Fin σ)} (hs : ∀ a ∈ s, 0 < fHat a) :
    Real.logb 2 ((tansEncodeSeq r fHat (shuffleFromRange r fHat hfHat rangeArr)
        (2 ^ r) s : ℕ) : ℝ) ≤
      (∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ))) +
        ((∑ a : Fin σ, (seqFreq s a : ℝ) / (2 * (fHat a : ℝ))) +
          (σ : ℝ) * (s.length : ℝ) / (2 * (2 ^ r : ℝ))) * Real.logb 2 (Real.exp 1) + (r : ℝ) := by
  have hstep := h.tansEncodeSeq_approx_logb_le_of_le hfHat le_rfl hs
  rwa [logb_two_two_pow] at hstep

/-- General `w₀ ≥ 2^r` approximate-frequency upper bound for `preciseDudaRange fHat`. -/
theorem preciseDudaRange_tansEncodeSeq_approx_logb_le_of_le {σ : ℕ} [NeZero σ] {r : ℕ}
    {fHat : Fin σ → ℕ} (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {w₀ : ℕ} (hw₀ : 2 ^ r ≤ w₀)
    {s : List (Fin σ)} (hs : ∀ a ∈ s, 0 < fHat a) :
    Real.logb 2 ((tansEncodeSeq r fHat
        (shuffleFromRange r fHat hfHat (preciseDudaRange fHat)) w₀ s : ℕ) : ℝ) ≤
      (∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ))) +
        ((∑ a : Fin σ, (seqFreq s a : ℝ) / (2 * (fHat a : ℝ))) +
          (σ : ℝ) * (s.length : ℝ) / (2 * (2 ^ r : ℝ))) * Real.logb 2 (Real.exp 1) +
            Real.logb 2 (w₀ : ℝ) :=
  (isPreciseDudaRange_preciseDudaRange hfHat).tansEncodeSeq_approx_logb_le_of_le hfHat hw₀ hs

/-- Unconditional approximate-frequency upper bound for `preciseDudaRange fHat`. -/
theorem preciseDudaRange_tansEncodeSeq_approx_logb_le {σ : ℕ} [NeZero σ] {r : ℕ}
    {fHat : Fin σ → ℕ} (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {s : List (Fin σ)}
    (hs : ∀ a ∈ s, 0 < fHat a) :
    Real.logb 2 ((tansEncodeSeq r fHat
        (shuffleFromRange r fHat hfHat (preciseDudaRange fHat)) (2 ^ r) s : ℕ) : ℝ) ≤
      (∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ))) +
        ((∑ a : Fin σ, (seqFreq s a : ℝ) / (2 * (fHat a : ℝ))) +
          (σ : ℝ) * (s.length : ℝ) / (2 * (2 ^ r : ℝ))) * Real.logb 2 (Real.exp 1) + (r : ℝ) :=
  (isPreciseDudaRange_preciseDudaRange hfHat).tansEncodeSeq_approx_logb_le hfHat hs

/-- General `w₀ ≥ 2^r` main upper bound (`\label{thm:upper-bound}`) for simplified Duda
initialization. -/
theorem IsSimpleDudaRange.tansEncodeSeq_logb_le_of_le {σ : ℕ} {r : ℕ} {s : List (Fin σ)}
    {rangeArr : ℕ → Fin σ} (h : IsSimpleDudaRange r (seqFreq s) rangeArr)
    (hf : ∑ b : Fin σ, seqFreq s b = 2 ^ r) {w₀ : ℕ} (hw₀ : 2 ^ r ≤ w₀) :
    Real.logb 2 ((tansEncodeSeq r (seqFreq s)
        (shuffleFromRange r (seqFreq s) hf rangeArr) w₀ s : ℕ) : ℝ) ≤
      entropyFormula (2 ^ r) (seqFreq s) +
        (σ : ℝ) * Real.logb 2 (Real.exp 1) + Real.logb 2 (w₀ : ℝ) := by
  refine tansEncodeSeq_logb_le_of_offset (offset := 0) le_rfl hf ?_
  have h1 := h.tansEncodeSeq_approx_logb_le_of_le hf hw₀ (fun _ ha ↦ seqFreq_pos_of_mem ha)
  simpa only [zero_div, mul_zero, Finset.sum_const_zero, zero_add, sub_zero, mul_one] using h1

/-- Main redundancy upper bound (`\label{thm:upper-bound}`, `w₀ = 2^r`) for simplified Duda
initialization. -/
theorem IsSimpleDudaRange.tansEncodeSeq_logb_le {σ : ℕ} {r : ℕ} {s : List (Fin σ)}
    {rangeArr : ℕ → Fin σ} (h : IsSimpleDudaRange r (seqFreq s) rangeArr)
    (hf : ∑ b : Fin σ, seqFreq s b = 2 ^ r) :
    Real.logb 2 ((tansEncodeSeq r (seqFreq s)
        (shuffleFromRange r (seqFreq s) hf rangeArr) (2 ^ r) s : ℕ) : ℝ) ≤
      entropyFormula (2 ^ r) (seqFreq s) + (σ : ℝ) * Real.logb 2 (Real.exp 1) + (r : ℝ) := by
  have hstep := h.tansEncodeSeq_logb_le_of_le hf le_rfl
  rwa [logb_two_two_pow] at hstep

/-- Redundancy form (`\label{thm:upper-bound}`) for simplified Duda initialization. -/
theorem IsSimpleDudaRange.tansEncodeSeq_redundancy_le {σ : ℕ} {r : ℕ} {s : List (Fin σ)}
    {rangeArr : ℕ → Fin σ} (h : IsSimpleDudaRange r (seqFreq s) rangeArr)
    (hf : ∑ b : Fin σ, seqFreq s b = 2 ^ r) :
    redundancy (Real.logb 2 ((tansEncodeSeq r (seqFreq s)
        (shuffleFromRange r (seqFreq s) hf rangeArr) (2 ^ r) s : ℕ) : ℝ))
      (2 ^ r) (seqFreq s) ≤ (σ : ℝ) * Real.logb 2 (Real.exp 1) + (r : ℝ) := by
  rw [redundancy_def]; have hlog := h.tansEncodeSeq_logb_le hf; linarith

/-- General `w₀ ≥ 2^r` main upper bound (`\label{thm:upper-bound}`) for `simpleDudaRange`. -/
theorem simpleDudaRange_tansEncodeSeq_logb_le_of_le {σ : ℕ} [NeZero σ] {r : ℕ}
    {s : List (Fin σ)} (hlen : s.length = 2 ^ r) {w₀ : ℕ} (hw₀ : 2 ^ r ≤ w₀) :
    Real.logb 2 ((tansEncodeSeq r (seqFreq s)
        (shuffleFromRange r (seqFreq s) ((sum_seqFreq_eq_length s).trans hlen)
          (simpleDudaRange (seqFreq s))) w₀ s : ℕ) : ℝ) ≤
      entropyFormula (2 ^ r) (seqFreq s) +
        (σ : ℝ) * Real.logb 2 (Real.exp 1) + Real.logb 2 (w₀ : ℝ) :=
  (isSimpleDudaRange_simpleDudaRange
    ((sum_seqFreq_eq_length s).trans hlen)).tansEncodeSeq_logb_le_of_le _ hw₀

/-- Unconditional main upper bound (`\label{thm:upper-bound}`) for `simpleDudaRange`. -/
theorem simpleDudaRange_tansEncodeSeq_logb_le {σ : ℕ} [NeZero σ] {r : ℕ} {s : List (Fin σ)}
    (hlen : s.length = 2 ^ r) :
    Real.logb 2 ((tansEncodeSeq r (seqFreq s)
        (shuffleFromRange r (seqFreq s) ((sum_seqFreq_eq_length s).trans hlen)
          (simpleDudaRange (seqFreq s))) (2 ^ r) s : ℕ) : ℝ) ≤
      entropyFormula (2 ^ r) (seqFreq s) + (σ : ℝ) * Real.logb 2 (Real.exp 1) + (r : ℝ) :=
  (isSimpleDudaRange_simpleDudaRange
    ((sum_seqFreq_eq_length s).trans hlen)).tansEncodeSeq_logb_le _

/-- Unconditional redundancy upper bound (`\label{thm:upper-bound}`) for `simpleDudaRange`. -/
theorem simpleDudaRange_tansEncodeSeq_redundancy_le {σ : ℕ} [NeZero σ] {r : ℕ}
    {s : List (Fin σ)} (hlen : s.length = 2 ^ r) :
    redundancy (Real.logb 2 ((tansEncodeSeq r (seqFreq s)
        (shuffleFromRange r (seqFreq s) ((sum_seqFreq_eq_length s).trans hlen)
          (simpleDudaRange (seqFreq s))) (2 ^ r) s : ℕ) : ℝ))
      (2 ^ r) (seqFreq s) ≤ (σ : ℝ) * Real.logb 2 (Real.exp 1) + (r : ℝ) :=
  (isSimpleDudaRange_simpleDudaRange
    ((sum_seqFreq_eq_length s).trans hlen)).tansEncodeSeq_redundancy_le _

/-- General `w₀ ≥ 2^r` main upper bound (`\label{thm:upper-bound}`) for `IsPreciseDudaRange`. -/
theorem IsPreciseDudaRange.tansEncodeSeq_logb_le_of_le {σ : ℕ} {r : ℕ} {s : List (Fin σ)}
    {rangeArr : ℕ → Fin σ} (h : IsPreciseDudaRange r (seqFreq s) rangeArr)
    (hf : ∑ b : Fin σ, seqFreq s b = 2 ^ r) {w₀ : ℕ} (hw₀ : 2 ^ r ≤ w₀) :
    Real.logb 2 ((tansEncodeSeq r (seqFreq s)
        (shuffleFromRange r (seqFreq s) hf rangeArr) w₀ s : ℕ) : ℝ) ≤
      entropyFormula (2 ^ r) (seqFreq s) +
        (σ : ℝ) * Real.logb 2 (Real.exp 1) + Real.logb 2 (w₀ : ℝ) := by
  refine tansEncodeSeq_logb_le_of_offset (offset := 1 / 2) (by norm_num) hf ?_
  have h1 := h.tansEncodeSeq_approx_logb_le_of_le hf hw₀ (fun _ ha ↦ seqFreq_pos_of_mem ha)
  have hsum_eq : ∑ a : Fin σ, (seqFreq s a : ℝ) * ((1 / 2 : ℝ) / (seqFreq s a : ℝ)) =
      ∑ a : Fin σ, (seqFreq s a : ℝ) / (2 * (seqFreq s a : ℝ)) :=
    Finset.sum_congr rfl fun a _ ↦ by ring
  have heq : (σ : ℝ) * (1 - (1 / 2 : ℝ)) * (s.length : ℝ) / (2 ^ r : ℝ) =
      (σ : ℝ) * (s.length : ℝ) / (2 * (2 ^ r : ℝ)) := by ring
  rw [hsum_eq, heq]; exact h1

/-- Main redundancy upper bound (`\label{thm:upper-bound}`, `w₀ = 2^r`) for `IsPreciseDudaRange`.
-/
theorem IsPreciseDudaRange.tansEncodeSeq_logb_le {σ : ℕ} {r : ℕ} {s : List (Fin σ)}
    {rangeArr : ℕ → Fin σ} (h : IsPreciseDudaRange r (seqFreq s) rangeArr)
    (hf : ∑ b : Fin σ, seqFreq s b = 2 ^ r) :
    Real.logb 2 ((tansEncodeSeq r (seqFreq s)
        (shuffleFromRange r (seqFreq s) hf rangeArr) (2 ^ r) s : ℕ) : ℝ) ≤
      entropyFormula (2 ^ r) (seqFreq s) + (σ : ℝ) * Real.logb 2 (Real.exp 1) + (r : ℝ) := by
  have hstep := h.tansEncodeSeq_logb_le_of_le hf le_rfl
  rwa [logb_two_two_pow] at hstep

/-- Redundancy form (`\label{thm:upper-bound}`) for `IsPreciseDudaRange`. -/
theorem IsPreciseDudaRange.tansEncodeSeq_redundancy_le {σ : ℕ} {r : ℕ} {s : List (Fin σ)}
    {rangeArr : ℕ → Fin σ} (h : IsPreciseDudaRange r (seqFreq s) rangeArr)
    (hf : ∑ b : Fin σ, seqFreq s b = 2 ^ r) :
    redundancy (Real.logb 2 ((tansEncodeSeq r (seqFreq s)
        (shuffleFromRange r (seqFreq s) hf rangeArr) (2 ^ r) s : ℕ) : ℝ))
      (2 ^ r) (seqFreq s) ≤ (σ : ℝ) * Real.logb 2 (Real.exp 1) + (r : ℝ) := by
  rw [redundancy_def]; have hlog := h.tansEncodeSeq_logb_le hf; linarith

/-- General `w₀ ≥ 2^r` main upper bound (`\label{thm:upper-bound}`) for `preciseDudaRange`. -/
theorem preciseDudaRange_tansEncodeSeq_logb_le_of_le {σ : ℕ} [NeZero σ] {r : ℕ}
    {s : List (Fin σ)} (hlen : s.length = 2 ^ r) {w₀ : ℕ} (hw₀ : 2 ^ r ≤ w₀) :
    Real.logb 2 ((tansEncodeSeq r (seqFreq s)
        (shuffleFromRange r (seqFreq s) ((sum_seqFreq_eq_length s).trans hlen)
          (preciseDudaRange (seqFreq s))) w₀ s : ℕ) : ℝ) ≤
      entropyFormula (2 ^ r) (seqFreq s) +
        (σ : ℝ) * Real.logb 2 (Real.exp 1) + Real.logb 2 (w₀ : ℝ) :=
  (isPreciseDudaRange_preciseDudaRange
    ((sum_seqFreq_eq_length s).trans hlen)).tansEncodeSeq_logb_le_of_le _ hw₀

/-- Unconditional main upper bound (`\label{thm:upper-bound}`) for `preciseDudaRange`. -/
theorem preciseDudaRange_tansEncodeSeq_logb_le {σ : ℕ} [NeZero σ] {r : ℕ} {s : List (Fin σ)}
    (hlen : s.length = 2 ^ r) :
    Real.logb 2 ((tansEncodeSeq r (seqFreq s)
        (shuffleFromRange r (seqFreq s) ((sum_seqFreq_eq_length s).trans hlen)
          (preciseDudaRange (seqFreq s))) (2 ^ r) s : ℕ) : ℝ) ≤
      entropyFormula (2 ^ r) (seqFreq s) + (σ : ℝ) * Real.logb 2 (Real.exp 1) + (r : ℝ) :=
  (isPreciseDudaRange_preciseDudaRange
    ((sum_seqFreq_eq_length s).trans hlen)).tansEncodeSeq_logb_le _

/-- Unconditional redundancy upper bound (`\label{thm:upper-bound}`) for `preciseDudaRange`. -/
theorem preciseDudaRange_tansEncodeSeq_redundancy_le {σ : ℕ} [NeZero σ] {r : ℕ}
    {s : List (Fin σ)} (hlen : s.length = 2 ^ r) :
    redundancy (Real.logb 2 ((tansEncodeSeq r (seqFreq s)
        (shuffleFromRange r (seqFreq s) ((sum_seqFreq_eq_length s).trans hlen)
          (preciseDudaRange (seqFreq s))) (2 ^ r) s : ℕ) : ℝ))
      (2 ^ r) (seqFreq s) ≤ (σ : ℝ) * Real.logb 2 (Real.exp 1) + (r : ℝ) :=
  (isPreciseDudaRange_preciseDudaRange
    ((sum_seqFreq_eq_length s).trans hlen)).tansEncodeSeq_redundancy_le _

/-! ### Section 4 & 4.1: Ceiling Bit-Length (`⌈log₂ w_m⌉`) Upper Bounds -/

private theorem ceil_logb_two_tansEncodeSeq_lt_of_bound {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ)
    (shuffle : ℕ → ℕ) {w₀ : ℕ} (hw₀ : 2 ^ r ≤ w₀) (s : List (Fin σ)) {B : ℝ}
    (hlog : Real.logb 2 ((tansEncodeSeq r f shuffle w₀ s : ℕ) : ℝ) ≤ B) :
    (Nat.ceil (Real.logb 2 ((tansEncodeSeq r f shuffle w₀ s : ℕ) : ℝ)) : ℝ) < B + 1 := by
  have hw_ge : 1 ≤ tansEncodeSeq r f shuffle w₀ s :=
    (Nat.one_le_two_pow).trans (two_pow_le_tansEncodeSeq r f shuffle hw₀ s)
  have hceil := ceil_logb_two_lt_logb_two_add_one hw_ge
  linarith

/-- Ceiling bit-length bound for Theorem 2 (`\label{thm:upper-bound2}`, `w₀ ≥ 2^r`) under
`IsDudaPQRange`. -/
theorem IsDudaPQRange.ceil_logb_two_tansEncodeSeq_approx_lt_of_le {σ : ℕ} {offset : ℝ} {r : ℕ}
    {fHat : Fin σ → ℕ} {rangeArr : ℕ → Fin σ} (h : IsDudaPQRange offset r fHat rangeArr)
    (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {w₀ : ℕ} (hw₀ : 2 ^ r ≤ w₀) {s : List (Fin σ)}
    (hs : ∀ a ∈ s, 0 < fHat a) :
    (Nat.ceil (Real.logb 2 ((tansEncodeSeq r fHat
        (shuffleFromRange r fHat hfHat rangeArr) w₀ s : ℕ) : ℝ)) : ℝ) <
      (∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ))) +
        ((∑ a : Fin σ, (seqFreq s a : ℝ) * (offset / (fHat a : ℝ))) +
          (σ : ℝ) * (1 - offset) * (s.length : ℝ) / (2 ^ r : ℝ)) *
            Real.logb 2 (Real.exp 1) + Real.logb 2 (w₀ : ℝ) + 1 :=
  ceil_logb_two_tansEncodeSeq_lt_of_bound r fHat _ hw₀ s
    (h.tansEncodeSeq_approx_logb_le_of_le hfHat hw₀ hs)

/-- Ceiling bit-length bound for Theorem 2 (`w₀ = 2^r`) under `IsDudaPQRange`. -/
theorem IsDudaPQRange.ceil_logb_two_tansEncodeSeq_approx_lt {σ : ℕ} {offset : ℝ} {r : ℕ}
    {fHat : Fin σ → ℕ} {rangeArr : ℕ → Fin σ} (h : IsDudaPQRange offset r fHat rangeArr)
    (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {s : List (Fin σ)} (hs : ∀ a ∈ s, 0 < fHat a) :
    (Nat.ceil (Real.logb 2 ((tansEncodeSeq r fHat
        (shuffleFromRange r fHat hfHat rangeArr) (2 ^ r) s : ℕ) : ℝ)) : ℝ) <
      (∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ))) +
        ((∑ a : Fin σ, (seqFreq s a : ℝ) * (offset / (fHat a : ℝ))) +
          (σ : ℝ) * (1 - offset) * (s.length : ℝ) / (2 ^ r : ℝ)) *
            Real.logb 2 (Real.exp 1) + (r : ℝ) + 1 :=
  ceil_logb_two_tansEncodeSeq_lt_of_bound r fHat _ le_rfl s
    (h.tansEncodeSeq_approx_logb_le hfHat hs)

/-- Ceiling bit-length bound for Theorem 1 (`w₀ ≥ 2^r`) under `IsDudaPQRange`. -/
theorem IsDudaPQRange.ceil_logb_two_tansEncodeSeq_lt_of_le {σ : ℕ} {offset : ℝ} {r : ℕ}
    {s : List (Fin σ)} {rangeArr : ℕ → Fin σ} (h : IsDudaPQRange offset r (seqFreq s) rangeArr)
    (hf : ∑ b : Fin σ, seqFreq s b = 2 ^ r) {w₀ : ℕ} (hw₀ : 2 ^ r ≤ w₀) :
    (Nat.ceil (Real.logb 2 ((tansEncodeSeq r (seqFreq s)
        (shuffleFromRange r (seqFreq s) hf rangeArr) w₀ s : ℕ) : ℝ)) : ℝ) <
      entropyFormula (2 ^ r) (seqFreq s) +
        (σ : ℝ) * Real.logb 2 (Real.exp 1) + Real.logb 2 (w₀ : ℝ) + 1 :=
  ceil_logb_two_tansEncodeSeq_lt_of_bound r (seqFreq s) _ hw₀ s
    (h.tansEncodeSeq_logb_le_of_le hf hw₀)

/-- Ceiling bit-length bound for Theorem 1 (`w₀ = 2^r`) under `IsDudaPQRange`. -/
theorem IsDudaPQRange.ceil_logb_two_tansEncodeSeq_lt {σ : ℕ} {offset : ℝ} {r : ℕ}
    {s : List (Fin σ)} {rangeArr : ℕ → Fin σ} (h : IsDudaPQRange offset r (seqFreq s) rangeArr)
    (hf : ∑ b : Fin σ, seqFreq s b = 2 ^ r) :
    (Nat.ceil (Real.logb 2 ((tansEncodeSeq r (seqFreq s)
        (shuffleFromRange r (seqFreq s) hf rangeArr) (2 ^ r) s : ℕ) : ℝ)) : ℝ) <
      entropyFormula (2 ^ r) (seqFreq s) + (σ : ℝ) * Real.logb 2 (Real.exp 1) + (r : ℝ) + 1 :=
  ceil_logb_two_tansEncodeSeq_lt_of_bound r (seqFreq s) _ le_rfl s (h.tansEncodeSeq_logb_le hf)

/-- Ceiling bit-length bound for Theorem 2 (`w₀ ≥ 2^r`) under `IsSimpleDudaRange`. -/
theorem IsSimpleDudaRange.ceil_logb_two_tansEncodeSeq_approx_lt_of_le {σ r : ℕ}
    {fHat : Fin σ → ℕ} {rangeArr : ℕ → Fin σ} (h : IsSimpleDudaRange r fHat rangeArr)
    (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {w₀ : ℕ} (hw₀ : 2 ^ r ≤ w₀) {s : List (Fin σ)}
    (hs : ∀ a ∈ s, 0 < fHat a) :
    (Nat.ceil (Real.logb 2 ((tansEncodeSeq r fHat
        (shuffleFromRange r fHat hfHat rangeArr) w₀ s : ℕ) : ℝ)) : ℝ) <
      (∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ))) +
        (σ : ℝ) * (s.length : ℝ) / (2 ^ r : ℝ) * Real.logb 2 (Real.exp 1) +
          Real.logb 2 (w₀ : ℝ) + 1 :=
  ceil_logb_two_tansEncodeSeq_lt_of_bound r fHat _ hw₀ s
    (h.tansEncodeSeq_approx_logb_le_of_le hfHat hw₀ hs)

/-- Ceiling bit-length bound for Theorem 2 (`w₀ = 2^r`) under `IsSimpleDudaRange`. -/
theorem IsSimpleDudaRange.ceil_logb_two_tansEncodeSeq_approx_lt {σ r : ℕ}
    {fHat : Fin σ → ℕ} {rangeArr : ℕ → Fin σ} (h : IsSimpleDudaRange r fHat rangeArr)
    (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {s : List (Fin σ)} (hs : ∀ a ∈ s, 0 < fHat a) :
    (Nat.ceil (Real.logb 2 ((tansEncodeSeq r fHat
        (shuffleFromRange r fHat hfHat rangeArr) (2 ^ r) s : ℕ) : ℝ)) : ℝ) <
      (∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ))) +
        (σ : ℝ) * (s.length : ℝ) / (2 ^ r : ℝ) * Real.logb 2 (Real.exp 1) + (r : ℝ) + 1 :=
  ceil_logb_two_tansEncodeSeq_lt_of_bound r fHat _ le_rfl s
    (h.tansEncodeSeq_approx_logb_le hfHat hs)

/-- Ceiling bit-length bound for Theorem 1 (`w₀ ≥ 2^r`) under `IsSimpleDudaRange`. -/
theorem IsSimpleDudaRange.ceil_logb_two_tansEncodeSeq_lt_of_le {σ r : ℕ}
    {s : List (Fin σ)} {rangeArr : ℕ → Fin σ} (h : IsSimpleDudaRange r (seqFreq s) rangeArr)
    (hf : ∑ b : Fin σ, seqFreq s b = 2 ^ r) {w₀ : ℕ} (hw₀ : 2 ^ r ≤ w₀) :
    (Nat.ceil (Real.logb 2 ((tansEncodeSeq r (seqFreq s)
        (shuffleFromRange r (seqFreq s) hf rangeArr) w₀ s : ℕ) : ℝ)) : ℝ) <
      entropyFormula (2 ^ r) (seqFreq s) +
        (σ : ℝ) * Real.logb 2 (Real.exp 1) + Real.logb 2 (w₀ : ℝ) + 1 :=
  ceil_logb_two_tansEncodeSeq_lt_of_bound r (seqFreq s) _ hw₀ s
    (h.tansEncodeSeq_logb_le_of_le hf hw₀)

/-- Ceiling bit-length bound for Theorem 1 (`w₀ = 2^r`) under `IsSimpleDudaRange`. -/
theorem IsSimpleDudaRange.ceil_logb_two_tansEncodeSeq_lt {σ r : ℕ}
    {s : List (Fin σ)} {rangeArr : ℕ → Fin σ} (h : IsSimpleDudaRange r (seqFreq s) rangeArr)
    (hf : ∑ b : Fin σ, seqFreq s b = 2 ^ r) :
    (Nat.ceil (Real.logb 2 ((tansEncodeSeq r (seqFreq s)
        (shuffleFromRange r (seqFreq s) hf rangeArr) (2 ^ r) s : ℕ) : ℝ)) : ℝ) <
      entropyFormula (2 ^ r) (seqFreq s) + (σ : ℝ) * Real.logb 2 (Real.exp 1) + (r : ℝ) + 1 :=
  ceil_logb_two_tansEncodeSeq_lt_of_bound r (seqFreq s) _ le_rfl s (h.tansEncodeSeq_logb_le hf)

/-- Unconditional ceiling bit-length bound for Theorem 2 on `simpleDudaRange fHat`. -/
theorem simpleDudaRange_ceil_logb_two_tansEncodeSeq_approx_lt {σ : ℕ} [NeZero σ] {r : ℕ}
    {fHat : Fin σ → ℕ} (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {s : List (Fin σ)}
    (hs : ∀ a ∈ s, 0 < fHat a) :
    (Nat.ceil (Real.logb 2 ((tansEncodeSeq r fHat
        (shuffleFromRange r fHat hfHat (simpleDudaRange fHat)) (2 ^ r) s : ℕ) : ℝ)) : ℝ) <
      (∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ))) +
        (σ : ℝ) * (s.length : ℝ) / (2 ^ r : ℝ) * Real.logb 2 (Real.exp 1) + (r : ℝ) + 1 :=
  (isSimpleDudaRange_simpleDudaRange hfHat).ceil_logb_two_tansEncodeSeq_approx_lt hfHat hs

/-- Unconditional ceiling bit-length bound for Theorem 1 on `simpleDudaRange (seqFreq s)`. -/
theorem simpleDudaRange_ceil_logb_two_tansEncodeSeq_lt {σ : ℕ} [NeZero σ] {r : ℕ}
    {s : List (Fin σ)} (hlen : s.length = 2 ^ r) :
    (Nat.ceil (Real.logb 2 ((tansEncodeSeq r (seqFreq s)
        (shuffleFromRange r (seqFreq s) ((sum_seqFreq_eq_length s).trans hlen)
          (simpleDudaRange (seqFreq s))) (2 ^ r) s : ℕ) : ℝ)) : ℝ) <
      entropyFormula (2 ^ r) (seqFreq s) + (σ : ℝ) * Real.logb 2 (Real.exp 1) + (r : ℝ) + 1 :=
  (isSimpleDudaRange_simpleDudaRange
    ((sum_seqFreq_eq_length s).trans hlen)).ceil_logb_two_tansEncodeSeq_lt _

/-- Ceiling bit-length bound for Theorem 2 (`w₀ ≥ 2^r`) under `IsPreciseDudaRange`. -/
theorem IsPreciseDudaRange.ceil_logb_two_tansEncodeSeq_approx_lt_of_le {σ r : ℕ}
    {fHat : Fin σ → ℕ} {rangeArr : ℕ → Fin σ} (h : IsPreciseDudaRange r fHat rangeArr)
    (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {w₀ : ℕ} (hw₀ : 2 ^ r ≤ w₀) {s : List (Fin σ)}
    (hs : ∀ a ∈ s, 0 < fHat a) :
    (Nat.ceil (Real.logb 2 ((tansEncodeSeq r fHat
        (shuffleFromRange r fHat hfHat rangeArr) w₀ s : ℕ) : ℝ)) : ℝ) <
      (∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ))) +
        ((∑ a : Fin σ, (seqFreq s a : ℝ) / (2 * (fHat a : ℝ))) +
          (σ : ℝ) * (s.length : ℝ) / (2 * (2 ^ r : ℝ))) * Real.logb 2 (Real.exp 1) +
            Real.logb 2 (w₀ : ℝ) + 1 :=
  ceil_logb_two_tansEncodeSeq_lt_of_bound r fHat _ hw₀ s
    (h.tansEncodeSeq_approx_logb_le_of_le hfHat hw₀ hs)

/-- Ceiling bit-length bound for Theorem 2 (`w₀ = 2^r`) under `IsPreciseDudaRange`. -/
theorem IsPreciseDudaRange.ceil_logb_two_tansEncodeSeq_approx_lt {σ r : ℕ}
    {fHat : Fin σ → ℕ} {rangeArr : ℕ → Fin σ} (h : IsPreciseDudaRange r fHat rangeArr)
    (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {s : List (Fin σ)} (hs : ∀ a ∈ s, 0 < fHat a) :
    (Nat.ceil (Real.logb 2 ((tansEncodeSeq r fHat
        (shuffleFromRange r fHat hfHat rangeArr) (2 ^ r) s : ℕ) : ℝ)) : ℝ) <
      (∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ))) +
        ((∑ a : Fin σ, (seqFreq s a : ℝ) / (2 * (fHat a : ℝ))) +
          (σ : ℝ) * (s.length : ℝ) / (2 * (2 ^ r : ℝ))) * Real.logb 2 (Real.exp 1) +
            (r : ℝ) + 1 :=
  ceil_logb_two_tansEncodeSeq_lt_of_bound r fHat _ le_rfl s
    (h.tansEncodeSeq_approx_logb_le hfHat hs)

/-- Ceiling bit-length bound for Theorem 1 (`w₀ ≥ 2^r`) under `IsPreciseDudaRange`. -/
theorem IsPreciseDudaRange.ceil_logb_two_tansEncodeSeq_lt_of_le {σ r : ℕ}
    {s : List (Fin σ)} {rangeArr : ℕ → Fin σ} (h : IsPreciseDudaRange r (seqFreq s) rangeArr)
    (hf : ∑ b : Fin σ, seqFreq s b = 2 ^ r) {w₀ : ℕ} (hw₀ : 2 ^ r ≤ w₀) :
    (Nat.ceil (Real.logb 2 ((tansEncodeSeq r (seqFreq s)
        (shuffleFromRange r (seqFreq s) hf rangeArr) w₀ s : ℕ) : ℝ)) : ℝ) <
      entropyFormula (2 ^ r) (seqFreq s) +
        (σ : ℝ) * Real.logb 2 (Real.exp 1) + Real.logb 2 (w₀ : ℝ) + 1 :=
  ceil_logb_two_tansEncodeSeq_lt_of_bound r (seqFreq s) _ hw₀ s
    (h.tansEncodeSeq_logb_le_of_le hf hw₀)

/-- Ceiling bit-length bound for Theorem 1 (`w₀ = 2^r`) under `IsPreciseDudaRange`. -/
theorem IsPreciseDudaRange.ceil_logb_two_tansEncodeSeq_lt {σ r : ℕ}
    {s : List (Fin σ)} {rangeArr : ℕ → Fin σ} (h : IsPreciseDudaRange r (seqFreq s) rangeArr)
    (hf : ∑ b : Fin σ, seqFreq s b = 2 ^ r) :
    (Nat.ceil (Real.logb 2 ((tansEncodeSeq r (seqFreq s)
        (shuffleFromRange r (seqFreq s) hf rangeArr) (2 ^ r) s : ℕ) : ℝ)) : ℝ) <
      entropyFormula (2 ^ r) (seqFreq s) + (σ : ℝ) * Real.logb 2 (Real.exp 1) + (r : ℝ) + 1 :=
  ceil_logb_two_tansEncodeSeq_lt_of_bound r (seqFreq s) _ le_rfl s (h.tansEncodeSeq_logb_le hf)

/-- Unconditional ceiling bit-length bound for Theorem 2 on `preciseDudaRange fHat`. -/
theorem preciseDudaRange_ceil_logb_two_tansEncodeSeq_approx_lt {σ : ℕ} [NeZero σ] {r : ℕ}
    {fHat : Fin σ → ℕ} (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {s : List (Fin σ)}
    (hs : ∀ a ∈ s, 0 < fHat a) :
    (Nat.ceil (Real.logb 2 ((tansEncodeSeq r fHat
        (shuffleFromRange r fHat hfHat (preciseDudaRange fHat)) (2 ^ r) s : ℕ) : ℝ)) : ℝ) <
      (∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ))) +
        ((∑ a : Fin σ, (seqFreq s a : ℝ) / (2 * (fHat a : ℝ))) +
          (σ : ℝ) * (s.length : ℝ) / (2 * (2 ^ r : ℝ))) * Real.logb 2 (Real.exp 1) +
            (r : ℝ) + 1 :=
  (isPreciseDudaRange_preciseDudaRange hfHat).ceil_logb_two_tansEncodeSeq_approx_lt hfHat hs

/-- Unconditional ceiling bit-length bound for Theorem 1 on `preciseDudaRange (seqFreq s)`. -/
theorem preciseDudaRange_ceil_logb_two_tansEncodeSeq_lt {σ : ℕ} [NeZero σ] {r : ℕ}
    {s : List (Fin σ)} (hlen : s.length = 2 ^ r) :
    (Nat.ceil (Real.logb 2 ((tansEncodeSeq r (seqFreq s)
        (shuffleFromRange r (seqFreq s) ((sum_seqFreq_eq_length s).trans hlen)
          (preciseDudaRange (seqFreq s))) (2 ^ r) s : ℕ) : ℝ)) : ℝ) <
      entropyFormula (2 ^ r) (seqFreq s) + (σ : ℝ) * Real.logb 2 (Real.exp 1) + (r : ℝ) + 1 :=
  (isPreciseDudaRange_preciseDudaRange
    ((sum_seqFreq_eq_length s).trans hlen)).ceil_logb_two_tansEncodeSeq_lt _

/-! ### Section 3.3 & 4.1: Direct Algorithm 1 (`alg1Range` / `alg1Shuffle`) Specializations -/

private theorem rangeCountBefore_eq_of_lt {σ : ℕ} (r₁ r₂ : ℕ → Fin σ) {N : ℕ}
    (h : ∀ i < N, r₁ i = r₂ i) (a : Fin σ) {k : ℕ} (hk : k ≤ N) :
    rangeCountBefore r₁ a k = rangeCountBefore r₂ a k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < N := Nat.lt_of_succ_le hk
    rw [rangeCountBefore_succ, rangeCountBefore_succ, h k hk_lt, ih hk_lt.le]

/-- Two shuffle tables agreeing on `[0, 2^r)` yield identical `tansEncodeSeq` outputs. -/
theorem tansEncodeSeq_eq_of_eqOn_lt {σ r : ℕ} {f : Fin σ → ℕ} (hf : ∑ b : Fin σ, f b = 2 ^ r)
    {shuf₁ shuf₂ : ℕ → ℕ} (hshuf : ∀ z < 2 ^ r, shuf₁ z = shuf₂ z) (w₀ : ℕ)
    {s : List (Fin σ)} (hs : ∀ a ∈ s, 0 < f a) :
    tansEncodeSeq r f shuf₁ w₀ s = tansEncodeSeq r f shuf₂ w₀ s := by
  induction s generalizing w₀ with
  | nil => rfl
  | cons a t ih =>
    have hfa : 0 < f a := hs a List.mem_cons_self
    have hz : cumFreq f a + extractTopBits w₀ (f a) % f a < 2 ^ r :=
      cumFreq_add_mod_lt_two_pow hfa hf _
    have hpush : tansPush r f shuf₁ w₀ a = tansPush r f shuf₂ w₀ a := by
      rw [tansPush_def, tansPush_def, tansEncodeTop_def, tansEncodeTop_def, hshuf _ hz]
    simp only [tansEncodeSeq_cons, hpush]
    exact ih _ (fun b hb ↦ hs b (List.mem_cons_of_mem a hb))

/-- Algorithm 1's `alg1Shuffle offset r f` yields the same `tansEncodeSeq` output as
`shuffleFromRange r f hf (dudaGreedyRange offset f)` (`\label{alg:init}`). -/
theorem tansEncodeSeq_alg1Shuffle_eq {σ : ℕ} [NeZero σ] {offset : ℚ} (hoff0 : 0 ≤ offset)
    (hoff1 : offset < 1) {r : ℕ} {f : Fin σ → ℕ} (hf : ∑ b : Fin σ, f b = 2 ^ r)
    (w₀ : ℕ) {s : List (Fin σ)} (hs : ∀ a ∈ s, 0 < f a) :
    tansEncodeSeq r f (alg1Shuffle offset r f) w₀ s =
      tansEncodeSeq r f (shuffleFromRange r f hf (dudaGreedyRange offset f)) w₀ s :=
  tansEncodeSeq_eq_of_eqOn_lt hf (fun _ hz ↦ alg1Shuffle_eq_shuffleFromRange hoff0 hoff1 hf hz)
    w₀ hs

/-- At `offset = 0`, `alg1Shuffle 0 r f` yields the same `tansEncodeSeq` output as
`shuffleFromRange r f hf (simpleDudaRange f)` (`\label{alg:init}`). -/
theorem tansEncodeSeq_alg1Shuffle_zero_eq {σ : ℕ} [NeZero σ] {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ b : Fin σ, f b = 2 ^ r) (w₀ : ℕ) {s : List (Fin σ)} (hs : ∀ a ∈ s, 0 < f a) :
    tansEncodeSeq r f (alg1Shuffle 0 r f) w₀ s =
      tansEncodeSeq r f (shuffleFromRange r f hf (simpleDudaRange f)) w₀ s :=
  tansEncodeSeq_eq_of_eqOn_lt hf (fun _ hz ↦ alg1Shuffle_zero_eq_shuffleFromRange hf hz) w₀ hs

/-- Algorithm 1's `alg1Range offset r f` satisfies `IsDudaPQRange` when `0 ≤ offset < 1`
(Section 3.3, `\label{alg:init}`). -/
theorem isDudaPQRange_alg1Range {σ : ℕ} [NeZero σ] {offset : ℚ} (hoff0 : 0 ≤ offset)
    (hoff1 : offset < 1) {r : ℕ} {f : Fin σ → ℕ} (hf : ∑ a : Fin σ, f a = 2 ^ r) :
    IsDudaPQRange (offset : ℝ) r f (alg1Range offset r f) := by
  have hpq := (isDudaPQRange_def (offset : ℝ) r f (dudaGreedyRange offset f)).mp
    (isDudaPQRange_dudaGreedyRange hoff0 hoff1 hf)
  rw [isDudaPQRange_def]
  refine ⟨hpq.1, hpq.2.1, hpq.2.2.1, ?_, ?_⟩
  · intro k hk
    rw [alg1Range_eq_dudaGreedyRange hoff0 hoff1 hf hk]; exact hpq.2.2.2.1 k hk
  · intro k hk b hfb
    have h1 := alg1Range_eq_dudaGreedyRange hoff0 hoff1 hf hk
    have hcnt₁ := rangeCountBefore_eq_of_lt (alg1Range offset r f) (dudaGreedyRange offset f)
      (fun i hi ↦ alg1Range_eq_dudaGreedyRange hoff0 hoff1 hf hi)
      (dudaGreedyRange offset f k) hk.le
    have hcnt₂ := rangeCountBefore_eq_of_lt (alg1Range offset r f) (dudaGreedyRange offset f)
      (fun i hi ↦ alg1Range_eq_dudaGreedyRange hoff0 hoff1 hf hi) b hk.le
    rw [h1, hcnt₁, hcnt₂]; exact hpq.2.2.2.2 k hk b hfb

/-- At `offset = 0`, `alg1Range 0 r f` satisfies `IsSimpleDudaRange` (`\label{alg:init}`). -/
theorem alg1Range_zero_isSimpleDudaRange {σ : ℕ} [NeZero σ] {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ a : Fin σ, f a = 2 ^ r) : IsSimpleDudaRange r f (alg1Range 0 r f) := by
  have h := isDudaPQRange_alg1Range (offset := (0 : ℚ)) (by norm_num) (by norm_num) hf
  rw [show ((0 : ℚ) : ℝ) = 0 by norm_num] at h
  exact h.isSimpleDudaRange

/-- Approximate-frequency upper bound (`\label{thm:upper-bound2}`) directly on
`alg1Shuffle offset r fHat` for any `0 ≤ offset < 1`. -/
theorem alg1Shuffle_tansEncodeSeq_approx_logb_le {σ : ℕ} [NeZero σ] {offset : ℚ}
    (hoff0 : 0 ≤ offset) (hoff1 : offset < 1) {r : ℕ} {fHat : Fin σ → ℕ}
    (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {s : List (Fin σ)} (hs : ∀ a ∈ s, 0 < fHat a) :
    Real.logb 2 ((tansEncodeSeq r fHat (alg1Shuffle offset r fHat) (2 ^ r) s : ℕ) : ℝ) ≤
      (∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ))) +
        ((∑ a : Fin σ, (seqFreq s a : ℝ) * ((offset : ℝ) / (fHat a : ℝ))) +
          (σ : ℝ) * (1 - (offset : ℝ)) * (s.length : ℝ) / (2 ^ r : ℝ)) *
            Real.logb 2 (Real.exp 1) + (r : ℝ) := by
  rw [tansEncodeSeq_alg1Shuffle_eq hoff0 hoff1 hfHat (2 ^ r) hs]
  exact (isDudaPQRange_dudaGreedyRange hoff0 hoff1 hfHat).tansEncodeSeq_approx_logb_le hfHat hs

/-- Main upper bound (`\label{thm:upper-bound}`) directly on `alg1Shuffle offset r (seqFreq s)`
when `s.length = 2^r` and `0 ≤ offset < 1`. -/
theorem alg1Shuffle_tansEncodeSeq_logb_le {σ : ℕ} [NeZero σ] {offset : ℚ} (hoff0 : 0 ≤ offset)
    (hoff1 : offset < 1) {r : ℕ} {s : List (Fin σ)} (hlen : s.length = 2 ^ r) :
    Real.logb 2 ((tansEncodeSeq r (seqFreq s) (alg1Shuffle offset r (seqFreq s))
        (2 ^ r) s : ℕ) : ℝ) ≤
      entropyFormula (2 ^ r) (seqFreq s) + (σ : ℝ) * Real.logb 2 (Real.exp 1) + (r : ℝ) := by
  have hf : ∑ b : Fin σ, seqFreq s b = 2 ^ r := (sum_seqFreq_eq_length s).trans hlen
  rw [tansEncodeSeq_alg1Shuffle_eq hoff0 hoff1 hf (2 ^ r) (fun _ ha ↦ seqFreq_pos_of_mem ha)]
  exact (isDudaPQRange_dudaGreedyRange hoff0 hoff1 hf).tansEncodeSeq_logb_le hf

/-- Approximate-frequency upper bound (`\label{thm:upper-bound2}`) directly on
`alg1Shuffle 0 r fHat`. -/
theorem alg1Shuffle_zero_tansEncodeSeq_approx_logb_le {σ : ℕ} [NeZero σ] {r : ℕ}
    {fHat : Fin σ → ℕ} (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {s : List (Fin σ)}
    (hs : ∀ a ∈ s, 0 < fHat a) :
    Real.logb 2 ((tansEncodeSeq r fHat (alg1Shuffle 0 r fHat) (2 ^ r) s : ℕ) : ℝ) ≤
      (∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ))) +
        (σ : ℝ) * (s.length : ℝ) / (2 ^ r : ℝ) * Real.logb 2 (Real.exp 1) + (r : ℝ) := by
  rw [tansEncodeSeq_alg1Shuffle_zero_eq hfHat (2 ^ r) hs]
  exact simpleDudaRange_tansEncodeSeq_approx_logb_le hfHat hs

/-- Main upper bound (`\label{thm:upper-bound}`) directly on `alg1Shuffle 0 r (seqFreq s)` when
`s.length = 2^r`. -/
theorem alg1Shuffle_zero_tansEncodeSeq_logb_le {σ : ℕ} [NeZero σ] {r : ℕ} {s : List (Fin σ)}
    (hlen : s.length = 2 ^ r) :
    Real.logb 2 ((tansEncodeSeq r (seqFreq s) (alg1Shuffle 0 r (seqFreq s))
        (2 ^ r) s : ℕ) : ℝ) ≤
      entropyFormula (2 ^ r) (seqFreq s) + (σ : ℝ) * Real.logb 2 (Real.exp 1) + (r : ℝ) := by
  have hf : ∑ b : Fin σ, seqFreq s b = 2 ^ r := (sum_seqFreq_eq_length s).trans hlen
  rw [tansEncodeSeq_alg1Shuffle_zero_eq hf (2 ^ r) (fun _ ha ↦ seqFreq_pos_of_mem ha)]
  exact simpleDudaRange_tansEncodeSeq_logb_le hlen

/-- Redundancy upper bound (`\label{thm:upper-bound}`) directly on `alg1Shuffle 0 r (seqFreq s)`
when `s.length = 2^r`. -/
theorem alg1Shuffle_zero_tansEncodeSeq_redundancy_le {σ : ℕ} [NeZero σ] {r : ℕ}
    {s : List (Fin σ)} (hlen : s.length = 2 ^ r) :
    redundancy (Real.logb 2 ((tansEncodeSeq r (seqFreq s) (alg1Shuffle 0 r (seqFreq s))
        (2 ^ r) s : ℕ) : ℝ))
      (2 ^ r) (seqFreq s) ≤ (σ : ℝ) * Real.logb 2 (Real.exp 1) + (r : ℝ) := by
  rw [redundancy_def]; have hlog := alg1Shuffle_zero_tansEncodeSeq_logb_le hlen; linarith

/-! ### Section 4.1: Kullback–Leibler Divergence Corollary for Approximate Frequencies -/

/-- Exact Kullback–Leibler divergence identity for approximate frequencies (Section 4.1):
`∑_a f_a log₂(2^r / f̂_a) = entropyFormula m f + m log₂ e · discreteKLDiv p q`. -/
theorem sum_seqFreq_mul_logb_eq_entropyFormula_add_klDiv {σ r : ℕ} {fHat : Fin σ → ℕ}
    {s : List (Fin σ)} (hs : ∀ a ∈ s, 0 < fHat a) :
    (∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ))) =
      entropyFormula s.length (seqFreq s) +
        (s.length : ℝ) * Real.logb 2 (Real.exp 1) *
          InformationTheory.discreteKLDiv (empiricalProb s.length (seqFreq s))
            (empiricalProb (2 ^ r) fHat) := by
  rcases Nat.eq_zero_or_pos s.length with hlen0 | hm
  · have hs_nil : s = [] := List.length_eq_zero_iff.mp hlen0
    subst hs_nil
    rw [List.length_nil, entropyFormula_def, InformationTheory.discreteKLDiv_eq_sum]
    simp only [seqFreq_nil, empiricalProb_def, Nat.cast_zero, zero_mul, zero_div,
      Finset.sum_const_zero, mul_zero, zero_add]
  · rw [entropyFormula_def, InformationTheory.discreteKLDiv_eq_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hfa : seqFreq s a = 0
    · simp [hfa, empiricalProb_def]
    · have ha_mem : a ∈ s := List.count_pos_iff.mp (Nat.pos_of_ne_zero hfa)
      have hfa_r : (0 : ℝ) < (seqFreq s a : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hfa)
      have hfHat_r : (0 : ℝ) < (fHat a : ℝ) := Nat.cast_pos.mpr (hs a ha_mem)
      have hm_r : (0 : ℝ) < (s.length : ℝ) := Nat.cast_pos.mpr hm
      have h2r_r : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      rw [empiricalProb_def, empiricalProb_def]; push_cast
      rw [Real.logb, Real.logb, Real.logb, Real.log_exp,
        Real.log_div h2r_r.ne' hfHat_r.ne', Real.log_div hm_r.ne' hfa_r.ne',
        Real.log_div (div_pos hfa_r hm_r).ne' (div_pos hfHat_r h2r_r).ne',
        Real.log_div hfa_r.ne' hm_r.ne', Real.log_div hfHat_r.ne' h2r_r.ne']
      have hm_ne : (s.length : ℝ) ≠ 0 := hm_r.ne'
      field_simp [hm_ne, hlog2]; ring

/-- Non-negativity of `discreteKLDiv` on empirical probabilities via
`InformationTheory.discreteKLDiv_nonneg` (Section 4.1). -/
theorem discreteKLDiv_empiricalProb_nonneg {σ r : ℕ} {fHat : Fin σ → ℕ}
    (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {s : List (Fin σ)} (hs : ∀ a ∈ s, 0 < fHat a) :
    0 ≤ InformationTheory.discreteKLDiv (empiricalProb s.length (seqFreq s))
      (empiricalProb (2 ^ r) fHat) := by
  rcases Nat.eq_zero_or_pos s.length with hlen0 | hm
  · have hs_nil : s = [] := List.length_eq_zero_iff.mp hlen0
    subst hs_nil
    rw [InformationTheory.discreteKLDiv_eq_sum]
    simp only [seqFreq_nil, empiricalProb_def, Nat.cast_zero, zero_div, zero_mul,
      Finset.sum_const_zero, le_rfl]
  · refine InformationTheory.discreteKLDiv_nonneg
      (fun a ↦ empiricalProb_nonneg s.length (seqFreq s) a)
      (fun a ↦ empiricalProb_nonneg (2 ^ r) fHat a)
      (sum_empiricalProb_eq_one hm (sum_seqFreq_eq_length s))
      (sum_empiricalProb_eq_one (Nat.two_pow_pos r) hfHat) fun a ha ↦ ?_
    rw [empiricalProb_def] at ha ⊢
    have h2r_ne : ((2 ^ r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos r).ne'
    have hfHat_zero : fHat a = 0 :=
      Nat.cast_eq_zero.mp ((div_eq_zero_iff.mp ha).resolve_right h2r_ne)
    have hcnt0 : seqFreq s a = 0 := by
      by_contra hne
      exact (hs a (List.count_pos_iff.mp (Nat.pos_of_ne_zero hne))).ne' hfHat_zero
    simp [hcnt0]

/-- Gibbs' inequality for approximate frequencies: `entropyFormula m (seqFreq s)` is at most the
cross-entropy sum `∑_a f_a log₂(2^r / f̂_a)` (Section 4.1). -/
theorem entropyFormula_le_sum_seqFreq_mul_logb {σ r : ℕ} {fHat : Fin σ → ℕ}
    (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {s : List (Fin σ)} (hs : ∀ a ∈ s, 0 < fHat a) :
    entropyFormula s.length (seqFreq s) ≤
      ∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ)) := by
  rw [sum_seqFreq_mul_logb_eq_entropyFormula_add_klDiv hs]
  have hmul :
      0 ≤ (s.length : ℝ) * Real.logb 2 (Real.exp 1) *
        InformationTheory.discreteKLDiv (empiricalProb s.length (seqFreq s))
          (empiricalProb (2 ^ r) fHat) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg s.length) logb_two_exp_one_pos.le)
      (discreteKLDiv_empiricalProb_nonneg hfHat hs)
  linarith

/-- Theorem 2 (`\label{thm:upper-bound2}`) with the Section 4.1 KL corollary for
`IsSimpleDudaRange` and `w₀ ≥ 2^r`. -/
theorem IsSimpleDudaRange.tansEncodeSeq_approx_logb_le_add_klDiv_of_le {σ r : ℕ}
    {fHat : Fin σ → ℕ} {rangeArr : ℕ → Fin σ} (h : IsSimpleDudaRange r fHat rangeArr)
    (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {w₀ : ℕ} (hw₀ : 2 ^ r ≤ w₀) {s : List (Fin σ)}
    (hs : ∀ a ∈ s, 0 < fHat a) :
    Real.logb 2 ((tansEncodeSeq r fHat (shuffleFromRange r fHat hfHat rangeArr)
        w₀ s : ℕ) : ℝ) ≤
      entropyFormula s.length (seqFreq s) +
        (s.length : ℝ) * Real.logb 2 (Real.exp 1) *
          InformationTheory.discreteKLDiv (empiricalProb s.length (seqFreq s))
            (empiricalProb (2 ^ r) fHat) +
        (σ : ℝ) * (s.length : ℝ) / (2 ^ r : ℝ) * Real.logb 2 (Real.exp 1) +
          Real.logb 2 (w₀ : ℝ) := by
  have hstep := h.tansEncodeSeq_approx_logb_le_of_le hfHat hw₀ hs
  rwa [sum_seqFreq_mul_logb_eq_entropyFormula_add_klDiv hs] at hstep

/-- Theorem 2 (`\label{thm:upper-bound2}`) with the Section 4.1 KL corollary for
`IsSimpleDudaRange` (`w₀ = 2^r`). -/
theorem IsSimpleDudaRange.tansEncodeSeq_approx_logb_le_add_klDiv {σ r : ℕ}
    {fHat : Fin σ → ℕ} {rangeArr : ℕ → Fin σ} (h : IsSimpleDudaRange r fHat rangeArr)
    (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {s : List (Fin σ)} (hs : ∀ a ∈ s, 0 < fHat a) :
    Real.logb 2 ((tansEncodeSeq r fHat (shuffleFromRange r fHat hfHat rangeArr)
        (2 ^ r) s : ℕ) : ℝ) ≤
      entropyFormula s.length (seqFreq s) +
        (s.length : ℝ) * Real.logb 2 (Real.exp 1) *
          InformationTheory.discreteKLDiv (empiricalProb s.length (seqFreq s))
            (empiricalProb (2 ^ r) fHat) +
        (σ : ℝ) * (s.length : ℝ) / (2 ^ r : ℝ) * Real.logb 2 (Real.exp 1) + (r : ℝ) := by
  have hstep := h.tansEncodeSeq_approx_logb_le hfHat hs
  rwa [sum_seqFreq_mul_logb_eq_entropyFormula_add_klDiv hs] at hstep

/-- Unconditional Section 4.1 KL divergence upper bound for `simpleDudaRange fHat`. -/
theorem simpleDudaRange_tansEncodeSeq_approx_logb_le_add_klDiv {σ : ℕ} [NeZero σ] {r : ℕ}
    {fHat : Fin σ → ℕ} (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {s : List (Fin σ)}
    (hs : ∀ a ∈ s, 0 < fHat a) :
    Real.logb 2 ((tansEncodeSeq r fHat
        (shuffleFromRange r fHat hfHat (simpleDudaRange fHat)) (2 ^ r) s : ℕ) : ℝ) ≤
      entropyFormula s.length (seqFreq s) +
        (s.length : ℝ) * Real.logb 2 (Real.exp 1) *
          InformationTheory.discreteKLDiv (empiricalProb s.length (seqFreq s))
            (empiricalProb (2 ^ r) fHat) +
        (σ : ℝ) * (s.length : ℝ) / (2 ^ r : ℝ) * Real.logb 2 (Real.exp 1) + (r : ℝ) :=
  (isSimpleDudaRange_simpleDudaRange hfHat).tansEncodeSeq_approx_logb_le_add_klDiv hfHat hs

/-- Theorem 2 (`\label{thm:upper-bound2}`) with the Section 4.1 KL corollary for
`IsPreciseDudaRange` and `w₀ ≥ 2^r`. -/
theorem IsPreciseDudaRange.tansEncodeSeq_approx_logb_le_add_klDiv_of_le {σ r : ℕ}
    {fHat : Fin σ → ℕ} {rangeArr : ℕ → Fin σ} (h : IsPreciseDudaRange r fHat rangeArr)
    (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {w₀ : ℕ} (hw₀ : 2 ^ r ≤ w₀) {s : List (Fin σ)}
    (hs : ∀ a ∈ s, 0 < fHat a) :
    Real.logb 2 ((tansEncodeSeq r fHat (shuffleFromRange r fHat hfHat rangeArr)
        w₀ s : ℕ) : ℝ) ≤
      entropyFormula s.length (seqFreq s) +
        (s.length : ℝ) * Real.logb 2 (Real.exp 1) *
          InformationTheory.discreteKLDiv (empiricalProb s.length (seqFreq s))
            (empiricalProb (2 ^ r) fHat) +
        ((∑ a : Fin σ, (seqFreq s a : ℝ) / (2 * (fHat a : ℝ))) +
          (σ : ℝ) * (s.length : ℝ) / (2 * (2 ^ r : ℝ))) * Real.logb 2 (Real.exp 1) +
            Real.logb 2 (w₀ : ℝ) := by
  have hstep := h.tansEncodeSeq_approx_logb_le_of_le hfHat hw₀ hs
  rwa [sum_seqFreq_mul_logb_eq_entropyFormula_add_klDiv hs] at hstep

/-- Theorem 2 (`\label{thm:upper-bound2}`) with the Section 4.1 KL corollary for
`IsPreciseDudaRange` (`w₀ = 2^r`). -/
theorem IsPreciseDudaRange.tansEncodeSeq_approx_logb_le_add_klDiv {σ r : ℕ}
    {fHat : Fin σ → ℕ} {rangeArr : ℕ → Fin σ} (h : IsPreciseDudaRange r fHat rangeArr)
    (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {s : List (Fin σ)} (hs : ∀ a ∈ s, 0 < fHat a) :
    Real.logb 2 ((tansEncodeSeq r fHat (shuffleFromRange r fHat hfHat rangeArr)
        (2 ^ r) s : ℕ) : ℝ) ≤
      entropyFormula s.length (seqFreq s) +
        (s.length : ℝ) * Real.logb 2 (Real.exp 1) *
          InformationTheory.discreteKLDiv (empiricalProb s.length (seqFreq s))
            (empiricalProb (2 ^ r) fHat) +
        ((∑ a : Fin σ, (seqFreq s a : ℝ) / (2 * (fHat a : ℝ))) +
          (σ : ℝ) * (s.length : ℝ) / (2 * (2 ^ r : ℝ))) * Real.logb 2 (Real.exp 1) + (r : ℝ) := by
  have hstep := h.tansEncodeSeq_approx_logb_le hfHat hs
  rwa [sum_seqFreq_mul_logb_eq_entropyFormula_add_klDiv hs] at hstep

/-- Unconditional Section 4.1 KL divergence upper bound for `preciseDudaRange fHat`. -/
theorem preciseDudaRange_tansEncodeSeq_approx_logb_le_add_klDiv {σ : ℕ} [NeZero σ] {r : ℕ}
    {fHat : Fin σ → ℕ} (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {s : List (Fin σ)}
    (hs : ∀ a ∈ s, 0 < fHat a) :
    Real.logb 2 ((tansEncodeSeq r fHat
        (shuffleFromRange r fHat hfHat (preciseDudaRange fHat)) (2 ^ r) s : ℕ) : ℝ) ≤
      entropyFormula s.length (seqFreq s) +
        (s.length : ℝ) * Real.logb 2 (Real.exp 1) *
          InformationTheory.discreteKLDiv (empiricalProb s.length (seqFreq s))
            (empiricalProb (2 ^ r) fHat) +
        ((∑ a : Fin σ, (seqFreq s a : ℝ) / (2 * (fHat a : ℝ))) +
          (σ : ℝ) * (s.length : ℝ) / (2 * (2 ^ r : ℝ))) * Real.logb 2 (Real.exp 1) + (r : ℝ) :=
  (isPreciseDudaRange_preciseDudaRange hfHat).tansEncodeSeq_approx_logb_le_add_klDiv hfHat hs

/-- Theorem 2 (`\label{thm:upper-bound2}`) with the Section 4.1 KL corollary for `IsDudaPQRange`
and `w₀ ≥ 2^r`. -/
theorem IsDudaPQRange.tansEncodeSeq_approx_logb_le_add_klDiv_of_le {σ : ℕ} {offset : ℝ} {r : ℕ}
    {fHat : Fin σ → ℕ} {rangeArr : ℕ → Fin σ} (h : IsDudaPQRange offset r fHat rangeArr)
    (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {w₀ : ℕ} (hw₀ : 2 ^ r ≤ w₀) {s : List (Fin σ)}
    (hs : ∀ a ∈ s, 0 < fHat a) :
    Real.logb 2 ((tansEncodeSeq r fHat (shuffleFromRange r fHat hfHat rangeArr)
        w₀ s : ℕ) : ℝ) ≤
      entropyFormula s.length (seqFreq s) +
        (s.length : ℝ) * Real.logb 2 (Real.exp 1) *
          InformationTheory.discreteKLDiv (empiricalProb s.length (seqFreq s))
            (empiricalProb (2 ^ r) fHat) +
        ((∑ a : Fin σ, (seqFreq s a : ℝ) * (offset / (fHat a : ℝ))) +
          (σ : ℝ) * (1 - offset) * (s.length : ℝ) / (2 ^ r : ℝ)) *
            Real.logb 2 (Real.exp 1) + Real.logb 2 (w₀ : ℝ) := by
  have hstep := h.tansEncodeSeq_approx_logb_le_of_le hfHat hw₀ hs
  rwa [sum_seqFreq_mul_logb_eq_entropyFormula_add_klDiv hs] at hstep

/-- Theorem 2 (`\label{thm:upper-bound2}`) with the Section 4.1 KL corollary for `IsDudaPQRange`
(`w₀ = 2^r`). -/
theorem IsDudaPQRange.tansEncodeSeq_approx_logb_le_add_klDiv {σ : ℕ} {offset : ℝ} {r : ℕ}
    {fHat : Fin σ → ℕ} {rangeArr : ℕ → Fin σ} (h : IsDudaPQRange offset r fHat rangeArr)
    (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {s : List (Fin σ)} (hs : ∀ a ∈ s, 0 < fHat a) :
    Real.logb 2 ((tansEncodeSeq r fHat (shuffleFromRange r fHat hfHat rangeArr)
        (2 ^ r) s : ℕ) : ℝ) ≤
      entropyFormula s.length (seqFreq s) +
        (s.length : ℝ) * Real.logb 2 (Real.exp 1) *
          InformationTheory.discreteKLDiv (empiricalProb s.length (seqFreq s))
            (empiricalProb (2 ^ r) fHat) +
        ((∑ a : Fin σ, (seqFreq s a : ℝ) * (offset / (fHat a : ℝ))) +
          (σ : ℝ) * (1 - offset) * (s.length : ℝ) / (2 ^ r : ℝ)) *
            Real.logb 2 (Real.exp 1) + (r : ℝ) := by
  have hstep := h.tansEncodeSeq_approx_logb_le hfHat hs
  rwa [sum_seqFreq_mul_logb_eq_entropyFormula_add_klDiv hs] at hstep

end Papers.arxiv_2201_02514
