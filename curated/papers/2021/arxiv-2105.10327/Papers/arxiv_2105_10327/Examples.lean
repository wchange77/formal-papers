module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aharon Fruchtman, Yoav Gross, Shmuel T.
   Klein, Dana Shapira, "Weighted Burrows-Wheeler Compression", arXiv:2105.10327,
   https://arxiv.org/abs/2105.10327. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10327.Comparison

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Examples, Non-Invariance of Weighted Coding, and Non-Vacuity Witnesses

This module formalizes concrete examples and witnesses from Sections 2, 3, and 4.2 of Fruchtman,
Gross, Klein, and Shapira, *Weighted Burrows-Wheeler Compression* (`arXiv:2105.10327`,
`main.tex` lines 217–268, 315–320, 359, 681–686):

1. **Strict BWT improvement for weighted coding (`b-2` and `b-weight`)**: proves that unlike
   `static`, `b-adp`, and `f-adp`, neither `b-2` nor `b-weight` is invariant under `bwtLast`,
   exhibiting an explicit alternating word whose `bwtLast` achieves strictly smaller compressed
   size under both `b-2` and `b-weight` (for nontrivial block parameter `k = 2`), while cutting
   `NNR` in half.
2. **Section 4.2 run-count example (`main.tex` line 683)**: verifies that `aaabaacccc` has `4`
   runs and `NNR = 2 / 5`.
3. **Section 2 running example (`main.tex` lines 218, 220, 267) and joint non-vacuity witness**:
   verifies `T = (at)⁷(cg)¹¹(at)⁷` of length `50` over a 4-symbol alphabet (`occ = 14, 11, 11, 14`,
   `numRuns = 50`, `NNR = 1`) and exercises all headline theorems jointly on this non-degenerate
   intended-domain instance.

## Main results

* `Papers.arxiv_2105_10327.b2_not_bwt_invariant`: strict `b-2` improvement after `bwtLast`
  (`k = 2 > 1`).
* `Papers.arxiv_2105_10327.bWeight_not_bwt_invariant`: strict `b-weight` improvement after
  `bwtLast` (`k = 2 > 1`).
* `Papers.arxiv_2105_10327.nnrExampleWord_numRuns`,
  `Papers.arxiv_2105_10327.nnrExampleWord_normalizedNumRuns`: Section 4.2 `aaabaacccc` example.
* `Papers.arxiv_2105_10327.runningExampleWord_joint_witness`: joint non-vacuity witness on
  `T = (at)⁷(cg)¹¹(at)⁷` over `Fin 4`.
-/

public section

namespace Papers.arxiv_2105_10327

open scoped BigOperators

section WeightedNonInvariance

/-- Alternating binary word `0101` used to demonstrate strict BWT improvement for `b-2` and
`b-weight`. -/
def altWord : List (Fin 2) :=
  [0, 1, 0, 1]

/-- Sorted Burrows–Wheeler last column `1100` of `altWord`. -/
def altWordBwt : List (Fin 2) :=
  [1, 1, 0, 0]

private theorem bwtMatrix_altWord :
    Cslib.Algorithms.Lean.BurrowsWheeler.bwtMatrix altWord =
      [[0, 1, 0, 1], [0, 1, 0, 1], [1, 0, 1, 0], [1, 0, 1, 0]] := by
  have hcyc : altWord.cyclicPermutations =
      [[0, 1, 0, 1], [1, 0, 1, 0], [0, 1, 0, 1], [1, 0, 1, 0]] := by
    decide
  have hperm_cyc :
      ([[0, 1, 0, 1], [1, 0, 1, 0], [0, 1, 0, 1], [1, 0, 1, 0]] : List (List (Fin 2))).Perm
        [[0, 1, 0, 1], [0, 1, 0, 1], [1, 0, 1, 0], [1, 0, 1, 0]] := by
    refine List.Perm.cons _ ?_
    exact List.Perm.swap _ _ _
  have hperm : (Cslib.Algorithms.Lean.BurrowsWheeler.bwtMatrix altWord).Perm
      [[0, 1, 0, 1], [0, 1, 0, 1], [1, 0, 1, 0], [1, 0, 1, 0]] := by
    refine (Cslib.Algorithms.Lean.BurrowsWheeler.bwtMatrix_perm altWord).trans ?_
    rw [hcyc]
    exact hperm_cyc
  have hsorted₁ := Cslib.Algorithms.Lean.BurrowsWheeler.pairwise_bwtMatrix altWord
  have hsorted₂ :
      ([[0, 1, 0, 1], [0, 1, 0, 1], [1, 0, 1, 0], [1, 0, 1, 0]] : List (List (Fin 2))).Pairwise
        (· ≤ ·) := by
    decide
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) hsorted₁ hsorted₂

/-- The Burrows–Wheeler last column of `[0, 1, 0, 1]` is `[1, 1, 0, 0]`. -/
theorem bwtLast_altWord : bwtLast altWord = altWordBwt := by
  apply List.ext_getElem?
  intro r
  rw [Cslib.Algorithms.Lean.BurrowsWheeler.getElem?_bwtLast, bwtMatrix_altWord, altWordBwt]
  rcases r with _ | _ | _ | _ | r <;> rfl

/-- `altWord` has `4` runs (`NNR = 1`) while `bwtLast altWord` has `2` runs (`NNR = 1 / 2`). -/
theorem altWord_runs_improved :
    numRuns altWord = 4 ∧ numRuns (bwtLast altWord) = 2 ∧
      normalizedNumRuns (bwtLast altWord) < normalizedNumRuns altWord := by
  have h1 : numRuns altWord = 4 := by
    rw [numRuns_eq_destutter_length]
    decide
  have h2' : numRuns altWordBwt = 2 := by
    rw [numRuns_eq_destutter_length]
    decide
  have h2 : numRuns (bwtLast altWord) = 2 := by
    rw [bwtLast_altWord]
    exact h2'
  refine ⟨h1, h2, ?_⟩
  rw [normalizedNumRuns_eq, normalizedNumRuns_eq, bwtLast_altWord, h1, h2']
  norm_num [altWord, altWordBwt]

private theorem backwardWeightedRange_four {α : Type*} [DecidableEq α] [Fintype α]
    (a b c d : α) (g : ℕ → ℝ) :
    backwardWeightedRange [a, b, c, d] g =
      backwardWeightedProb ([] : List α) g 0 a *
        backwardWeightedProb [a] g 1 b *
        backwardWeightedProb [a, b] g 2 c *
        backwardWeightedProb [a, b, c] g 3 d := by
  have h4 := backwardWeightedRange_snoc [a, b, c] d g
  have h3 := backwardWeightedRange_snoc [a, b] c g
  have h2 := backwardWeightedRange_snoc [a] b g
  have h1 := backwardWeightedRange_snoc ([] : List α) a g
  simp only [List.nil_append, List.cons_append, List.length_cons, List.length_nil, zero_add,
    backwardWeightedRange_nil, one_mul] at h1 h2 h3 h4
  rw [h4, h3, h2, h1]

private theorem backwardWeight_one_list {α : Type*} [DecidableEq α] (a σ : α) (g : ℕ → ℝ) :
    backwardWeight [a] g σ 1 = if a = σ then g 0 else 0 := by
  have h := backwardWeight_succ [a] g σ (i := 0) (by simp)
  simpa using h

private theorem backwardWeight_two_list {α : Type*} [DecidableEq α] (a b σ : α) (g : ℕ → ℝ) :
    backwardWeight [a, b] g σ 2 =
      (if a = σ then g 0 else 0) + (if b = σ then g 1 else 0) := by
  have h1 := backwardWeight_succ [a, b] g σ (i := 1) (by simp)
  have h0 := backwardWeight_succ [a, b] g σ (i := 0) (by simp)
  simp only [backwardWeight_zero, zero_add, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
  rw [h1, h0]

private theorem backwardWeight_three_list {α : Type*} [DecidableEq α] (a b c σ : α) (g : ℕ → ℝ) :
    backwardWeight [a, b, c] g σ 3 =
      (if a = σ then g 0 else 0) + (if b = σ then g 1 else 0) + (if c = σ then g 2 else 0) := by
  have h2 := backwardWeight_succ [a, b, c] g σ (i := 2) (by simp)
  have h1 := backwardWeight_succ [a, b, c] g σ (i := 1) (by simp)
  have h0 := backwardWeight_succ [a, b, c] g σ (i := 0) (by simp)
  simp only [backwardWeight_zero, zero_add, List.getElem_cons_zero,
    List.getElem_cons_succ] at h0 h1 h2
  rw [h2, h1, h0]

private theorem backwardWeightedRange_altWord (g : ℕ → ℝ) :
    backwardWeightedRange altWord g =
      (1 / 2) * (1 / (2 + g 0)) * ((g 0 + 1) / (2 + g 0 + g 1)) *
        ((g 1 + 1) / (2 + g 0 + g 1 + g 2)) := by
  rw [altWord, backwardWeightedRange_four]
  simp only [backwardWeightedProb_eq, backwardWeight_nil, backwardWeight_one_list,
    backwardWeight_two_list, backwardWeight_three_list, Fintype.card_fin, Nat.cast_ofNat,
    Finset.sum_range_zero, Finset.sum_range_succ]
  norm_num [add_assoc]

private theorem backwardWeightedRange_altWordBwt (g : ℕ → ℝ) :
    backwardWeightedRange altWordBwt g =
      (1 / 2) * ((g 0 + 1) / (2 + g 0)) * (1 / (2 + g 0 + g 1)) *
        ((g 2 + 1) / (2 + g 0 + g 1 + g 2)) := by
  rw [altWordBwt, backwardWeightedRange_four]
  simp only [backwardWeightedProb_eq, backwardWeight_nil, backwardWeight_one_list,
    backwardWeight_two_list, backwardWeight_three_list, Fintype.card_fin, Nat.cast_ofNat,
    Finset.sum_range_zero, Finset.sum_range_succ]
  norm_num [add_assoc]

/-- Exact `b-2` (block size `k = 2`) final interval width on `altWord` is `1 / 36`. -/
theorem backwardWeightedRange_altWord_b2 :
    backwardWeightedRange altWord (b2Weight 2) = 1 / 36 := by
  rw [backwardWeightedRange_altWord]
  have h0 : b2Weight 2 0 = 1 := by rw [b2Weight_eq_pow]; norm_num
  have h1 : b2Weight 2 1 = 1 := by rw [b2Weight_eq_pow]; norm_num
  have h2 : b2Weight 2 2 = 2 := by rw [b2Weight_eq_pow]; norm_num
  rw [h0, h1, h2]
  norm_num

/-- Exact `b-2` (block size `k = 2`) final interval width on `bwtLast altWord` is `1 / 24`. -/
theorem backwardWeightedRange_bwtLast_altWord_b2 :
    backwardWeightedRange (bwtLast altWord) (b2Weight 2) = 1 / 24 := by
  rw [bwtLast_altWord, backwardWeightedRange_altWordBwt]
  have h0 : b2Weight 2 0 = 1 := by rw [b2Weight_eq_pow]; norm_num
  have h1 : b2Weight 2 1 = 1 := by rw [b2Weight_eq_pow]; norm_num
  have h2 : b2Weight 2 2 = 2 := by rw [b2Weight_eq_pow]; norm_num
  rw [h0, h1, h2]
  norm_num

/-- Unlike `static`, `b-adp`, and `f-adp`, the block-doubling weighted method `b-2` is **not**
invariant under the Burrows–Wheeler transform: there exists a word and nontrivial block size
`k > 1` for which `bwtLast w` achieves strictly smaller `b-2` compressed size (`main.tex`
lines 317, 359, 821). -/
theorem b2_not_bwt_invariant :
    ∃ (w : List (Fin 2)) (k : ℕ), 1 < k ∧
      backwardWeightedSize (bwtLast w) (b2Weight k) < backwardWeightedSize w (b2Weight k) := by
  refine ⟨altWord, 2, by decide, ?_⟩
  rw [backwardWeightedSize_eq_neg_logb, backwardWeightedSize_eq_neg_logb,
    backwardWeightedRange_altWord_b2, backwardWeightedRange_bwtLast_altWord_b2, neg_lt_neg_iff]
  exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

/-- Unlike `static`, `b-adp`, and `f-adp`, the smooth exponential weighted method `b-weight` is
**not** invariant under the Burrows–Wheeler transform: for `altWord` and parameter `k = 2`,
`bwtLast altWord` achieves strictly smaller `b-weight` compressed size (`main.tex` lines 317,
359, 821). -/
theorem bWeight_not_bwt_invariant :
    ∃ (w : List (Fin 2)) (k : ℕ), 1 < k ∧
      backwardWeightedSize (bwtLast w) (bWeight k) < backwardWeightedSize w (bWeight k) := by
  refine ⟨altWord, 2, by decide, ?_⟩
  rw [backwardWeightedSize_eq_neg_logb, backwardWeightedSize_eq_neg_logb, neg_lt_neg_iff]
  have hr_pos : 0 < backwardWeightedRange altWord (bWeight 2) :=
    backwardWeightedRange_pos altWord (fun j _ ↦ bWeight_nonneg 2 j)
  apply Real.logb_lt_logb (by norm_num) hr_pos
  rw [bwtLast_altWord, backwardWeightedRange_altWord, backwardWeightedRange_altWordBwt]
  have h0 : bWeight 2 0 = 1 := bWeight_zero 2
  have h2 : bWeight 2 2 = 2 := by
    have h := bWeight_add_block (k := 2) (by decide) 0
    simpa [h0] using h
  have h1_pos : 0 < bWeight 2 1 := bWeight_pos 2 1
  have h1_lt : bWeight 2 1 < 2 := by
    have hmono : bWeight 2 1 < bWeight 2 2 := bWeight_strictMono (k := 2) (by decide) (by decide)
    linarith
  rw [h0, h2]
  have hd1 : (0 : ℝ) < 2 + 1 := by norm_num
  have hd2 : (0 : ℝ) < 2 + 1 + bWeight 2 1 := by linarith
  have hd3 : (0 : ℝ) < 2 + 1 + bWeight 2 1 + 2 := by linarith
  have hprod_den : (0 : ℝ) < 2 * (2 + 1) * (2 + 1 + bWeight 2 1) * (2 + 1 + bWeight 2 1 + 2) := by
    positivity
  have hnum_lt :
      (1 * 1 * (1 + 1) * (bWeight 2 1 + 1) : ℝ) < 1 * (1 + 1) * 1 * (2 + 1) := by
    linarith
  have hdiv := div_lt_div_of_pos_right hnum_lt hprod_den
  have hlhs :
      (1 / 2) * (1 / (2 + 1)) * ((1 + 1) / (2 + 1 + bWeight 2 1)) *
          ((bWeight 2 1 + 1) / (2 + 1 + bWeight 2 1 + 2)) =
        (1 * 1 * (1 + 1) * (bWeight 2 1 + 1)) /
          (2 * (2 + 1) * (2 + 1 + bWeight 2 1) * (2 + 1 + bWeight 2 1 + 2)) := by
    field_simp [hd1.ne', hd2.ne', hd3.ne']
  have hrhs :
      (1 / 2) * ((1 + 1) / (2 + 1)) * (1 / (2 + 1 + bWeight 2 1)) *
          ((2 + 1) / (2 + 1 + bWeight 2 1 + 2)) =
        (1 * (1 + 1) * 1 * (2 + 1)) /
          (2 * (2 + 1) * (2 + 1 + bWeight 2 1) * (2 + 1 + bWeight 2 1 + 2)) := by
    field_simp [hd1.ne', hd2.ne', hd3.ne']
  rw [hlhs, hrhs]
  exact hdiv

end WeightedNonInvariance

section PaperExamplesAndWitness

/-- Section 4.2 run-length example `aaabaacccc` over `Fin 3` (`0 = a, 1 = b, 2 = c`, `main.tex`
line 683). -/
def nnrExampleWord : List (Fin 3) :=
  [0, 0, 0, 1, 0, 0, 2, 2, 2, 2]

/-- `aaabaacccc` consists of `4` runs (`main.tex` line 683). -/
theorem nnrExampleWord_numRuns : numRuns nnrExampleWord = 4 := by
  rw [numRuns_eq_destutter_length]
  decide

/-- The normalized number of runs of `aaabaacccc` is `4 / 10 = 2 / 5` (`main.tex`
lines 683–685). -/
theorem nnrExampleWord_normalizedNumRuns : normalizedNumRuns nnrExampleWord = 2 / 5 := by
  rw [normalizedNumRuns_eq, nnrExampleWord_numRuns]
  norm_num [nnrExampleWord]

/-- Section 2 running example `T = (at)⁷(cg)¹¹(at)⁷` of length `50` over the 4-letter DNA alphabet
`Fin 4` (`0 = a, 1 = c, 2 = g, 3 = t`, `main.tex` line 218). -/
def runningExampleWord : List (Fin 4) :=
  (List.replicate 7 [(0 : Fin 4), 3]).flatten ++
    (List.replicate 11 [(1 : Fin 4), 2]).flatten ++
    (List.replicate 7 [(0 : Fin 4), 3]).flatten

/-- The running example `T` has length `50` (`main.tex` line 217). -/
theorem runningExampleWord_length : runningExampleWord.length = 50 := by
  decide

/-- The running example `T` is nonempty. -/
theorem runningExampleWord_ne_nil : runningExampleWord ≠ [] := by
  decide

/-- Symbol frequencies of `T = (at)⁷(cg)¹¹(at)⁷`: `14` for `a` and `t`, `11` for `c` and `g`
(`main.tex` line 220). -/
theorem runningExampleWord_occ :
    occ runningExampleWord 0 = 14 ∧ occ runningExampleWord 1 = 11 ∧
      occ runningExampleWord 2 = 11 ∧ occ runningExampleWord 3 = 14 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [occ_eq_count] <;> decide

/-- `T = (at)⁷(cg)¹¹(at)⁷` has no adjacent equal characters, so `numRuns(T) = 50` and `NNR(T) = 1`
(`main.tex` line 267). -/
theorem runningExampleWord_numRuns :
    numRuns runningExampleWord = 50 ∧ normalizedNumRuns runningExampleWord = 1 := by
  have hruns : numRuns runningExampleWord = 50 := by
    rw [numRuns_eq_destutter_length]
    decide
  refine ⟨hruns, ?_⟩
  rw [normalizedNumRuns_eq, hruns, runningExampleWord_length]
  norm_num

/-- **Joint non-vacuity witness**: exercises all headline invariance, comparison, header-cost,
empirical-entropy, BWT-invertibility, and arithmetic-coding dyadic-point theorems jointly on the
paper's non-degenerate 4-symbol, length-50 running example `T = (at)⁷(cg)¹¹(at)⁷`. -/
theorem runningExampleWord_joint_witness :
    staticSize (bwtLast runningExampleWord) = staticSize runningExampleWord ∧
    backwardAdaptiveSize (bwtLast runningExampleWord) = backwardAdaptiveSize runningExampleWord ∧
    forwardAdaptiveSize (bwtLast runningExampleWord) = forwardAdaptiveSize runningExampleWord ∧
    backwardAdaptiveSize runningExampleWord - forwardAdaptiveSize runningExampleWord =
      Real.logb 2 23426 ∧
    forwardAdaptiveSize runningExampleWord < backwardAdaptiveSize runningExampleWord ∧
    forwardAdaptiveSize runningExampleWord +
        Real.logb 2 (Nat.card {f : Fin 4 → ℕ // ∑ σ : Fin 4, f σ = 50} : ℝ) =
      backwardAdaptiveSize runningExampleWord ∧
    staticSize runningExampleWord =
      50 * Cslib.Probability.PMF.entropy
        (empiricalPMF runningExampleWord runningExampleWord_ne_nil) ∧
    inverseBwt (bwt runningExampleWord) = runningExampleWord ∧
    bwtIndex runningExampleWord < 50 ∧
    (∃ k : Fin (2 ^ ⌈-Real.logb 2 (backwardAdaptiveRange runningExampleWord)⌉₊),
      ((k.1 : ℝ) / (2 : ℝ) ^ ⌈-Real.logb 2 (backwardAdaptiveRange runningExampleWord)⌉₊) ∈
        acInterval backwardAdaptiveModel runningExampleWord) := by
  have hlen := runningExampleWord_length
  have hchoose : Nat.choose (Fintype.card (Fin 4) + runningExampleWord.length - 1)
      runningExampleWord.length = 23426 := by
    rw [Fintype.card_fin, hlen]
    decide
  refine ⟨staticSize_bwtLast runningExampleWord,
    backwardAdaptiveSize_bwtLast runningExampleWord,
    forwardAdaptiveSize_bwtLast runningExampleWord,
    ?_,
    forwardAdaptiveSize_lt_backwardAdaptiveSize (by decide) runningExampleWord_ne_nil,
    ?_,
    ?_,
    inverseBwt_bwt runningExampleWord,
    by rw [← hlen]; exact bwtIndex_lt_length runningExampleWord_ne_nil,
    ?_⟩
  · rw [backwardAdaptiveSize_sub_forwardAdaptiveSize, hchoose]
    norm_num
  · simpa [hlen] using forwardAdaptiveSize_add_header_eq_backwardAdaptiveSize runningExampleWord
  · simpa [hlen] using staticSize_eq_length_mul_entropy runningExampleWord runningExampleWord_ne_nil
  · rw [← acWidth_backwardAdaptiveModel]
    exact exists_dyadic_mem_acInterval
      (isValidModelAlong_backwardAdaptiveModel runningExampleWord)
      (by rw [acWidth_backwardAdaptiveModel]; exact backwardAdaptiveRange_pos runningExampleWord)

end PaperExamplesAndWitness

end Papers.arxiv_2105_10327
