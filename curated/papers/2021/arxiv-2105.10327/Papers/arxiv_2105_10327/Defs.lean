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

public import CslibFrontier.Algorithms.Lean.BurrowsWheeler.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Destutter

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.List.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Burrows–Wheeler Compression: Core Definitions

This module formalizes the weighted frequency framework, arithmetic coding models (`static`,
`b-adp`, `f-adp`, general backward-weighted coding, `b-2`, and `b-weight`), upstream
Burrows–Wheeler transform recalls, and the normalized number of runs (`NNR`) from Sections 2, 3,
and 4.2 of Fruchtman, Gross, Klein, and Shapira, *Weighted Burrows-Wheeler Compression*
(`arXiv:2105.10327`, `main.tex` lines 106–432, 566–573, 680–687).

## Main definitions

* `Papers.arxiv_2105_10327.intervalWeight`: general position-weighted frequency `W(g, σ, l, u)`
  over the half-open 0-indexed range `[l, u)` (corresponding to 1-indexed `[l + 1, u]` in
  `main.tex` line 127).
* `Papers.arxiv_2105_10327.backwardWeight`: backward-weighted prefix frequency
  `W(g, σ, 0, i)` (`main.tex` line 130).
* `Papers.arxiv_2105_10327.occ`: symbol occurrence count `occ(σ)` (`main.tex` line 377).
* `Papers.arxiv_2105_10327.staticProb`, `staticRange`, `staticSize`: static arithmetic coding
  step probability, final interval width `r`, and compressed size `-log₂ r` (`main.tex`
  lines 134, 374–385).
* `Papers.arxiv_2105_10327.backwardAdaptiveProb`, `backwardAdaptiveRange`,
  `backwardAdaptiveSize`: backward adaptive arithmetic coding (`b-adp`, `main.tex` lines 226–230,
  396–408).
* `Papers.arxiv_2105_10327.forwardAdaptiveProb`, `forwardAdaptiveRange`,
  `forwardAdaptiveSize`: forward adaptive arithmetic coding (`f-adp`, `main.tex` lines 233–235,
  420–431).
* `Papers.arxiv_2105_10327.backwardWeightedTotal`, `backwardWeightedProb`,
  `backwardWeightedRange`, `backwardWeightedSize`: general backward-weighted arithmetic coding
  with initial unit weights (`main.tex` lines 129–130, 188–200, 238–256).
* `Papers.arxiv_2105_10327.b2Weight`, `bWeight`: the `b-2` block-doubling and `b-weight`
  smooth exponential weight functions (`main.tex` lines 240–248).
* `Papers.arxiv_2105_10327.bwt`, `bwtLast`, `bwtIndex`, `inverseBwt`, `iterBwtLast`:
  Burrows–Wheeler transform recalls from `CslibFrontier.Algorithms.Lean.BurrowsWheeler.Basic` and
  iterated BWT `BWT^k(T)` (`main.tex` line 573).
* `Papers.arxiv_2105_10327.numRuns`, `normalizedNumRuns`: run count and normalized number of
  runs `NNR(T)` built on `List.destutter (· ≠ ·)` (`main.tex` lines 681–685).
-/

public section

namespace Papers.arxiv_2105_10327

open scoped BigOperators

section Weights

variable {α : Type*} [DecidableEq α]

/-- General position-weighted frequency `W(g, σ, l, u)` of symbol `σ` in text `T` over the
0-indexed half-open interval `[l, u)`, corresponding to the 1-indexed closed interval `[l + 1, u]`
in Section 2 of `arXiv:2105.10327` (`main.tex` line 127). -/
def intervalWeight (T : List α) (g : ℕ → ℝ) (σ : α) (l u : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin T.length ↦ l ≤ j.1 ∧ j.1 < u ∧ T[j] = σ), g j.1

/-- Backward-weighted frequency `W(g, σ, 0, i)` over the already processed prefix of `T` before
0-indexed position `i`, corresponding to `W(g, σ, 1, i - 1)` in 1-indexed notation (`main.tex`
line 130). -/
def backwardWeight (T : List α) (g : ℕ → ℝ) (σ : α) (i : ℕ) : ℝ :=
  intervalWeight T g σ 0 i

/-- Number of occurrences `occ(σ)` of symbol `σ` in `T` (`main.tex` line 377). -/
def occ (T : List α) (σ : α) : ℕ :=
  T.count σ

/-- The interval weight of the empty word is `0`. -/
@[simp]
theorem intervalWeight_nil (g : ℕ → ℝ) (σ : α) (l u : ℕ) :
    intervalWeight ([] : List α) g σ l u = 0 := by
  simp [intervalWeight]

/-- The interval weight vanishes whenever the half-open interval `[l, u)` is empty (`u ≤ l`). -/
theorem intervalWeight_eq_zero_of_ge (T : List α) (g : ℕ → ℝ) (σ : α) {l u : ℕ} (h : u ≤ l) :
    intervalWeight T g σ l u = 0 := by
  unfold intervalWeight
  apply Finset.sum_eq_zero
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  omega

/-- The backward weight of the empty word is `0`. -/
@[simp]
theorem backwardWeight_nil (g : ℕ → ℝ) (σ : α) (i : ℕ) :
    backwardWeight ([] : List α) g σ i = 0 :=
  intervalWeight_nil g σ 0 i

/-- The backward weight before position `0` is `0`. -/
@[simp]
theorem backwardWeight_zero (T : List α) (g : ℕ → ℝ) (σ : α) :
    backwardWeight T g σ 0 = 0 :=
  intervalWeight_eq_zero_of_ge T g σ le_rfl

/-- The empty word has zero occurrences of every symbol. -/
@[simp]
theorem occ_nil (σ : α) : occ ([] : List α) σ = 0 := by
  simp [occ]

/-- Prepending a symbol increases its occurrence count by `1` and leaves other counts unchanged. -/
theorem occ_cons (a : α) (T : List α) (σ : α) :
    occ (a :: T) σ = occ T σ + if a = σ then 1 else 0 := by
  unfold occ
  rw [List.count_cons]
  by_cases h : a = σ
  · subst h
    simp
  · simp [h]

/-- Occurrence counts are additive under list concatenation. -/
theorem occ_append (T₁ T₂ : List α) (σ : α) :
    occ (T₁ ++ T₂) σ = occ T₁ σ + occ T₂ σ := by
  simp [occ, List.count_append]

/-- Occurrence count in a singleton list `[a]` is `1` if `a = σ` and `0` otherwise. -/
theorem occ_singleton (a σ : α) : occ [a] σ = if a = σ then 1 else 0 := by
  rw [occ_cons, occ_nil, zero_add]

/-- A symbol not appearing in `T` has occurrence count `0`. -/
theorem occ_eq_zero_of_not_mem {T : List α} {σ : α} (h : σ ∉ T) : occ T σ = 0 :=
  List.count_eq_zero.mpr h

/-- `occ T σ` coincides with `List.count σ T`. -/
theorem occ_eq_count (T : List α) (σ : α) : occ T σ = T.count σ := by
  rw [occ]

/-- Permutations preserve symbol occurrence counts. -/
theorem occ_eq_of_perm {T₁ T₂ : List α} (h : T₁.Perm T₂) (σ : α) :
    occ T₁ σ = occ T₂ σ :=
  h.count_eq σ

/-- Every symbol appearing in `T` has strictly positive occurrence count. -/
theorem occ_pos_of_mem {T : List α} {σ : α} (h : σ ∈ T) : 0 < occ T σ :=
  List.count_pos_iff.mpr h

/-- The symbol at any valid index `i` of `T` has strictly positive occurrence count. -/
theorem occ_getElem_pos (T : List α) (i : Fin T.length) : 0 < occ T T[i] :=
  occ_pos_of_mem (List.getElem_mem i.2)

/-- The occurrence counts of all symbols in a finite alphabet sum to `T.length`. -/
theorem sum_occ [Fintype α] (T : List α) :
    ∑ σ : α, occ T σ = T.length := by
  induction T with
  | nil => simp [occ]
  | cons a tl ih =>
    simp only [occ_cons, Finset.sum_add_distrib, ih, List.length_cons, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]

/-- Interval weight is nonnegative whenever `g` is nonnegative on `[l, u)`. -/
theorem intervalWeight_nonneg (T : List α) {g : ℕ → ℝ} {l u : ℕ}
    (hg : ∀ j, l ≤ j → j < u → 0 ≤ g j) (σ : α) : 0 ≤ intervalWeight T g σ l u := by
  apply Finset.sum_nonneg
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact hg j.1 hj.1 hj.2.1

/-- Backward weight is nonnegative whenever `g` is nonnegative on `[0, i)`. -/
theorem backwardWeight_nonneg (T : List α) {g : ℕ → ℝ} {i : ℕ} (hg : ∀ j < i, 0 ≤ g j) (σ : α) :
    0 ≤ backwardWeight T g σ i :=
  intervalWeight_nonneg T (fun j _ hj ↦ hg j hj) σ

/-- Interval weight with constant weight `1` equals the number of matching positions in `[l, u)`. -/
theorem intervalWeight_const_one_eq_card (T : List α) (σ : α) (l u : ℕ) :
    intervalWeight T (fun _ ↦ 1) σ l u =
      ((Finset.univ.filter (fun j : Fin T.length ↦ l ≤ j.1 ∧ j.1 < u ∧ T[j] = σ)).card : ℝ) := by
  simp [intervalWeight]

private theorem card_filter_fin_eq_count (T : List α) (σ : α) :
    (Finset.univ.filter (fun j : Fin T.length ↦ T[j] = σ)).card = T.count σ := by
  induction T with
  | nil => simp
  | cons a tl ih =>
    have hsplit :
        (Finset.univ.filter (fun j : Fin (a :: tl).length ↦ (a :: tl)[j] = σ)).card =
          (if a = σ then 1 else 0) +
            (Finset.univ.filter (fun j : Fin tl.length ↦ tl[j] = σ)).card := by
      rw [Finset.card_filter, Finset.card_filter]
      let e : Fin (a :: tl).length ≃ Fin (tl.length + 1) := finCongr List.length_cons
      rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ]
      rfl
    rw [hsplit, ih, List.count_cons]
    by_cases h : a = σ
    · subst h
      simp [add_comm]
    · simp [h]

/-- Evaluating `W(1, σ, 0, n)` on the full text recovers `occ(σ)` (`main.tex` line 377). -/
theorem intervalWeight_const_one_full (T : List α) (σ : α) :
    intervalWeight T (fun _ ↦ 1) σ 0 T.length = (occ T σ : ℝ) := by
  rw [intervalWeight_const_one_eq_card]
  have hfilt :
      Finset.univ.filter (fun j : Fin T.length ↦ 0 ≤ j.1 ∧ j.1 < T.length ∧ T[j] = σ) =
        Finset.univ.filter (fun j : Fin T.length ↦ T[j] = σ) := by
    ext j
    simp
  rw [hfilt, card_filter_fin_eq_count, occ]

/-- Evaluating `W(1, σ, 0, i)` on a prefix recovers `(T.take i).count σ` (`main.tex` line 227). -/
theorem intervalWeight_const_one_prefix (T : List α) (σ : α) (i : ℕ) :
    intervalWeight T (fun _ ↦ 1) σ 0 i = ((T.take i).count σ : ℝ) := by
  rw [intervalWeight_const_one_eq_card, ← card_filter_fin_eq_count]
  congr 1
  refine Finset.card_bij
    (fun j hj ↦ ⟨j.1, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [List.length_take]
      exact Nat.lt_min.mpr ⟨hj.2.1, j.2⟩⟩)
    (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa [List.getElem_take] using hj.2.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hk_lt : k.1 < i ∧ k.1 < T.length := Nat.lt_min.mp (by simpa [List.length_take] using k.2)
    refine ⟨⟨k.1, hk_lt.2⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, hk_lt.1]
    simpa [List.getElem_take] using hk

/-- Backward weight with constant unit weights equals the prefix occurrence count. -/
theorem backwardWeight_const_one (T : List α) (σ : α) (i : ℕ) :
    backwardWeight T (fun _ ↦ 1) σ i = ((T.take i).count σ : ℝ) :=
  intervalWeight_const_one_prefix T σ i

/-- Evaluating `W(1, σ, i, n)` on a suffix recovers `(T.drop i).count σ` (`main.tex` line 233). -/
theorem intervalWeight_const_one_suffix (T : List α) (σ : α) (i : ℕ) :
    intervalWeight T (fun _ ↦ 1) σ i T.length = ((T.drop i).count σ : ℝ) := by
  rw [intervalWeight_const_one_eq_card, ← card_filter_fin_eq_count]
  congr 1
  refine Finset.card_bij
    (fun j hj ↦ ⟨j.1 - i, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [List.length_drop]
      omega⟩)
    (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have hidx : i + (j.1 - i) = j.1 := Nat.add_sub_cancel' hj.1
    simpa [List.getElem_drop, hidx] using hj.2.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    have hv : j₁.1 - i = j₂.1 - i := Fin.mk.inj h
    exact Fin.ext (by omega)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hk_lt : i + k.1 < T.length := by
      have hk' : k.1 < T.length - i := by simpa [List.length_drop] using k.2
      omega
    refine ⟨⟨i + k.1, hk_lt⟩, ?_, Fin.ext (Nat.add_sub_cancel_left i k.1)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.le_add_right, hk_lt]
    simpa [List.getElem_drop] using hk

/-- Summing `W(g, σ, l, u)` over all symbols `σ` yields the total position weight in
`[l, u) ∩ [0, n)`. -/
theorem sum_intervalWeight [Fintype α] (T : List α) (g : ℕ → ℝ) (l u : ℕ) :
    ∑ σ : α, intervalWeight T g σ l u =
      ∑ j ∈ Finset.univ.filter (fun j : Fin T.length ↦ l ≤ j.1 ∧ j.1 < u), g j.1 := by
  unfold intervalWeight
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun j : Fin T.length ↦ T[j])
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  congr 1
  ext σ
  congr 1
  ext j
  simp [and_assoc]

/-- Summing backward weights `W(g, σ, 0, i)` over `σ` for `i ≤ T.length` gives the prefix sum of
index weights `∑ j ∈ range i, g j`. -/
theorem sum_backwardWeight [Fintype α] (T : List α) (g : ℕ → ℝ) {i : ℕ} (hi : i ≤ T.length) :
    ∑ σ : α, backwardWeight T g σ i = ∑ j ∈ Finset.range i, g j := by
  unfold backwardWeight
  rw [sum_intervalWeight]
  refine Finset.sum_bij (fun j _ ↦ j.1) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_range.mpr hj.2
  · have hk' : k < i := Finset.mem_range.mp hk
    exact ⟨⟨k, Nat.lt_of_lt_of_le hk' hi⟩, by simp [hk'], rfl⟩

/-- Step recurrence for `backwardWeight` when advancing by one position `i < T.length`. -/
theorem backwardWeight_succ (T : List α) (g : ℕ → ℝ) (σ : α) {i : ℕ} (hi : i < T.length) :
    backwardWeight T g σ (i + 1) =
      backwardWeight T g σ i + if T[i] = σ then g i else 0 := by
  unfold backwardWeight intervalWeight
  by_cases hTi : T[i] = σ
  · have hEq :
        Finset.univ.filter (fun j : Fin T.length ↦ 0 ≤ j.1 ∧ j.1 < i + 1 ∧ T[j] = σ) =
          insert ⟨i, hi⟩
            (Finset.univ.filter (fun j : Fin T.length ↦ 0 ≤ j.1 ∧ j.1 < i ∧ T[j] = σ)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, Finset.mem_insert]
      constructor
      · rintro ⟨hj, hT⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact Or.inr ⟨hlt, hT⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨hlt, hT⟩)
        · exact ⟨Nat.lt_succ_self i, hTi⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, hT⟩
    rw [hEq, Finset.sum_insert, add_comm]
    · simp only [hTi, ↓reduceIte]
    · simp
  · have hEq :
        Finset.univ.filter (fun j : Fin T.length ↦ 0 ≤ j.1 ∧ j.1 < i + 1 ∧ T[j] = σ) =
          Finset.univ.filter (fun j : Fin T.length ↦ 0 ≤ j.1 ∧ j.1 < i ∧ T[j] = σ) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le]
      constructor
      · rintro ⟨hj, hT⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact ⟨hlt, hT⟩
        · exfalso
          exact hTi (by simpa [heq] using hT)
      · rintro ⟨hlt, hT⟩
        exact ⟨Nat.lt_succ_of_lt hlt, hT⟩
    rw [hEq]
    simp only [hTi, ↓reduceIte, add_zero]

/-- Appending a suffix does not change `backwardWeight` at indices `i ≤ T₁.length`. -/
theorem backwardWeight_append_of_le (T₁ T₂ : List α) (g : ℕ → ℝ) (σ : α) {i : ℕ}
    (hi : i ≤ T₁.length) :
    backwardWeight (T₁ ++ T₂) g σ i = backwardWeight T₁ g σ i := by
  unfold backwardWeight intervalWeight
  refine Finset.sum_bij
    (fun j hj ↦ ⟨j.1, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Nat.lt_of_lt_of_le hj.2.1 hi⟩)
    (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    refine ⟨hj.1, hj.2.1, ?_⟩
    have hlt : j.1 < T₁.length := Nat.lt_of_lt_of_le hj.2.1 hi
    simpa [List.getElem_append_left hlt] using hj.2.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp)⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, hk.2.1]
    simpa [List.getElem_append_left k.2] using hk.2.2

end Weights

section WeightFunctions

/-- Block-doubling weight function `g_{b-2}(i) = 2 ^ ⌊i / k⌋` for block size `k` in 0-indexed
positions (`main.tex` line 240). -/
def b2Weight (k i : ℕ) : ℝ :=
  (2 : ℝ) ^ (i / k)

/-- Smooth exponential weight function `g_{b-weight}(i) = (2 ^ (1 / k)) ^ i` for parameter `k` in
0-indexed positions, corresponding to `(k-th root of 2) ^ (i - 1)` in 1-indexed notation
(`main.tex` line 245). -/
noncomputable def bWeight (k i : ℕ) : ℝ :=
  ((2 : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ i

/-- `b2Weight` takes strictly positive values. -/
theorem b2Weight_pos (k i : ℕ) : 0 < b2Weight k i := by
  unfold b2Weight
  positivity

/-- `b2Weight` is nonnegative. -/
theorem b2Weight_nonneg (k i : ℕ) : 0 ≤ b2Weight k i :=
  (b2Weight_pos k i).le

/-- Block-doubling identity `g_{b-2}(i + k) = 2 * g_{b-2}(i)` for `k > 0` (`main.tex` line 240). -/
theorem b2Weight_add_block {k : ℕ} (hk : 0 < k) (i : ℕ) :
    b2Weight k (i + k) = 2 * b2Weight k i := by
  unfold b2Weight
  rw [Nat.add_div_right i hk, pow_succ, mul_comm]

/-- `b2Weight` is monotone nondecreasing in the position index. -/
theorem b2Weight_mono (k : ℕ) : Monotone (b2Weight k) := by
  intro i j hij
  unfold b2Weight
  exact pow_le_pow_right₀ (by norm_num) (Nat.div_le_div_right hij)

/-- `bWeight` takes strictly positive values. -/
theorem bWeight_pos (k i : ℕ) : 0 < bWeight k i := by
  unfold bWeight
  positivity

/-- `bWeight` is nonnegative. -/
theorem bWeight_nonneg (k i : ℕ) : 0 ≤ bWeight k i :=
  (bWeight_pos k i).le

/-- Smooth doubling identity `g_{b-weight}(i + k) = 2 * g_{b-weight}(i)` for `k > 0`
(`main.tex` lines 247–248). -/
theorem bWeight_add_block {k : ℕ} (hk : 0 < k) (i : ℕ) :
    bWeight k (i + k) = 2 * bWeight k i := by
  unfold bWeight
  rw [pow_add, mul_comm]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [one_div_mul_cancel hk0, Real.rpow_one]

/-- `bWeight` is strictly increasing in the position index whenever `k > 0`. -/
theorem bWeight_strictMono {k : ℕ} (hk : 0 < k) : StrictMono (bWeight k) := by
  intro i j hij
  unfold bWeight
  have hbase : (1 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
    Real.one_lt_rpow (by norm_num) (by positivity)
  exact pow_lt_pow_right₀ hbase hij

/-- For `k = 1`, `b2Weight 1 i` equals `2 ^ i`. -/
theorem b2Weight_one (i : ℕ) : b2Weight 1 i = (2 : ℝ) ^ i := by
  simp [b2Weight]

/-- Explicit power formula for `b2Weight k i`. -/
theorem b2Weight_eq_pow (k i : ℕ) : b2Weight k i = (2 : ℝ) ^ (i / k) := by
  rw [b2Weight]

/-- At position `0`, `bWeight k 0 = 1`. -/
@[simp]
theorem bWeight_zero (k : ℕ) : bWeight k 0 = 1 := by
  simp [bWeight]

/-- For `k = 1`, `bWeight 1 i` equals `2 ^ i`. -/
theorem bWeight_one (i : ℕ) : bWeight 1 i = (2 : ℝ) ^ i := by
  simp [bWeight]

end WeightFunctions

section BackwardTotal

variable {α : Type*}

/-- Total cumulative backward weight `TotIndx(i) = |α| + ∑_{j < i} g(j)` including initial unit
weights for each symbol in `α` (`main.tex` lines 178, 191, 198, 229). -/
def backwardWeightedTotal [Fintype α] (g : ℕ → ℝ) (i : ℕ) : ℝ :=
  (Fintype.card α : ℝ) + ∑ j ∈ Finset.range i, g j

/-- For unit weights, the cumulative backward weight total equals `|α| + i`. -/
theorem backwardWeightedTotal_const_one [Fintype α] (i : ℕ) :
    backwardWeightedTotal (α := α) (fun _ ↦ 1) i = ((Fintype.card α + i : ℕ) : ℝ) := by
  simp [backwardWeightedTotal]

/-- Cumulative backward weight total is strictly positive on any nonempty finite alphabet when
weights are nonnegative. -/
theorem backwardWeightedTotal_pos [Fintype α] [Nonempty α] {g : ℕ → ℝ} {i : ℕ}
    (hg : ∀ j < i, 0 ≤ g j) : 0 < backwardWeightedTotal (α := α) g i := by
  unfold backwardWeightedTotal
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : 0 ≤ ∑ j ∈ Finset.range i, g j :=
    Finset.sum_nonneg fun j hj ↦ hg j (Finset.mem_range.mp hj)
  linarith

end BackwardTotal

section CodingModels

variable {α : Type*} [DecidableEq α]

/-- Step probability `W(1, σ, 0, n) / n` used by static arithmetic coding (`main.tex` line 379). -/
noncomputable def staticProb (T : List α) (σ : α) : ℝ :=
  intervalWeight T (fun _ ↦ 1) σ 0 T.length / (T.length : ℝ)

/-- Final interval width `r` of static arithmetic coding (`main.tex` line 381). -/
noncomputable def staticRange (T : List α) : ℝ :=
  ∏ i : Fin T.length, staticProb T T[i]

/-- Compressed size `-log₂ r` (in bits) of static arithmetic coding (`main.tex` line 385). -/
noncomputable def staticSize (T : List α) : ℝ :=
  -Real.logb 2 (staticRange T)

/-- Step probability `(W(g, σ, 0, i) + 1) / TotIndx(i)` of general backward-weighted arithmetic
coding (`main.tex` lines 130, 188–200, 240–256). -/
noncomputable def backwardWeightedProb [Fintype α] (T : List α) (g : ℕ → ℝ) (i : ℕ) (σ : α) : ℝ :=
  (backwardWeight T g σ i + 1) / backwardWeightedTotal (α := α) g i

/-- Final interval width `r` of general backward-weighted arithmetic coding. -/
noncomputable def backwardWeightedRange [Fintype α] (T : List α) (g : ℕ → ℝ) : ℝ :=
  ∏ i : Fin T.length, backwardWeightedProb T g i.1 T[i]

/-- Compressed size `-log₂ r` (in bits) of general backward-weighted arithmetic coding. -/
noncomputable def backwardWeightedSize [Fintype α] (T : List α) (g : ℕ → ℝ) : ℝ :=
  -Real.logb 2 (backwardWeightedRange T g)

/-- Step probability `(W(1, σ, 0, i) + 1) / (|α| + i)` of backward adaptive arithmetic coding
(`b-adp`, `main.tex` line 398). -/
noncomputable def backwardAdaptiveProb [Fintype α] (T : List α) (i : ℕ) (σ : α) : ℝ :=
  (backwardWeight T (fun _ ↦ 1) σ i + 1) / ((Fintype.card α + i : ℕ) : ℝ)

/-- Final interval width `r_b` of backward adaptive arithmetic coding (`b-adp`, `main.tex`
line 403). -/
noncomputable def backwardAdaptiveRange [Fintype α] (T : List α) : ℝ :=
  ∏ i : Fin T.length, backwardAdaptiveProb T i.1 T[i]

/-- Compressed size `-log₂ r_b` (in bits) of backward adaptive arithmetic coding (`b-adp`,
`main.tex` line 408). -/
noncomputable def backwardAdaptiveSize [Fintype α] (T : List α) : ℝ :=
  -Real.logb 2 (backwardAdaptiveRange T)

/-- Step probability `W(1, σ, i, n) / (n - i)` of forward adaptive arithmetic coding (`f-adp`,
`main.tex` line 421). -/
noncomputable def forwardAdaptiveProb (T : List α) (i : ℕ) (σ : α) : ℝ :=
  intervalWeight T (fun _ ↦ 1) σ i T.length / ((T.length - i : ℕ) : ℝ)

/-- Final interval width `r_f` of forward adaptive arithmetic coding (`f-adp`, `main.tex`
line 430). -/
noncomputable def forwardAdaptiveRange (T : List α) : ℝ :=
  ∏ i : Fin T.length, forwardAdaptiveProb T i.1 T[i]

/-- Compressed size `-log₂ r_f` (in bits) of forward adaptive arithmetic coding (`f-adp`,
`main.tex` line 431). -/
noncomputable def forwardAdaptiveSize (T : List α) : ℝ :=
  -Real.logb 2 (forwardAdaptiveRange T)

/-! ### Semantic equations, probability normalization, positivity, and recurrences -/

/-- The static step probability equals `occ(T, σ) / |T|`. -/
theorem staticProb_eq_occ_div (T : List α) (σ : α) :
    staticProb T σ = (occ T σ : ℝ) / (T.length : ℝ) := by
  rw [staticProb, intervalWeight_const_one_full]

/-- Static step probabilities are nonnegative. -/
theorem staticProb_nonneg (T : List α) (σ : α) : 0 ≤ staticProb T σ := by
  rw [staticProb_eq_occ_div]
  positivity

/-- The static step probability of every symbol occurring at index `i` is strictly positive. -/
theorem staticProb_pos (T : List α) (i : Fin T.length) : 0 < staticProb T T[i] := by
  rw [staticProb_eq_occ_div]
  have hocc : 0 < occ T T[i] := occ_getElem_pos T i
  have hlen : 0 < T.length := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
  positivity

/-- Static step probabilities are at most `1`. -/
theorem staticProb_le_one (T : List α) (σ : α) : staticProb T σ ≤ 1 := by
  rw [staticProb_eq_occ_div]
  rcases eq_or_ne T.length 0 with h0 | hne
  · simp [h0]
  · rw [div_le_one (by positivity)]
    exact_mod_cast List.count_le_length

/-- Static step probabilities form a probability distribution on `α` for any nonempty word. -/
theorem sum_staticProb [Fintype α] {T : List α} (hT : T ≠ []) :
    ∑ σ : α, staticProb T σ = 1 := by
  have hlen : (T.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil hT).ne'
  simp only [staticProb_eq_occ_div, ← Finset.sum_div]
  have hsum : (∑ σ : α, (occ T σ : ℝ)) = (T.length : ℝ) := by
    exact_mod_cast sum_occ T
  rw [hsum, div_self hlen]

/-- The static final interval width of the empty word is `1`. -/
@[simp]
theorem staticRange_nil : staticRange ([] : List α) = 1 := by
  simp [staticRange]

/-- The static compressed size of the empty word is `0`. -/
@[simp]
theorem staticSize_nil : staticSize ([] : List α) = 0 := by
  simp [staticSize]

/-- The static final interval width equals the product of `(occ T T[i]) / |T|`. -/
theorem staticRange_eq_prod_occ (T : List α) :
    staticRange T = ∏ i : Fin T.length, (occ T T[i] : ℝ) / (T.length : ℝ) := by
  unfold staticRange
  exact Finset.prod_congr rfl fun i _ ↦ staticProb_eq_occ_div T T[i]

/-- The static compressed size equals `-log₂ (staticRange T)`. -/
theorem staticSize_eq_neg_logb (T : List α) :
    staticSize T = -Real.logb 2 (staticRange T) := by
  rw [staticSize]

/-- The static final interval width is strictly positive. -/
theorem staticRange_pos (T : List α) : 0 < staticRange T :=
  Finset.prod_pos fun i _ ↦ staticProb_pos T i

/-- The static final interval width is at most `1`. -/
theorem staticRange_le_one (T : List α) : staticRange T ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ ↦ staticProb_nonneg T T[i]) (fun i _ ↦ staticProb_le_one T T[i])

/-- The static compressed size is nonnegative. -/
theorem staticSize_nonneg (T : List α) : 0 ≤ staticSize T := by
  rw [staticSize, neg_nonneg]
  exact Real.logb_nonpos (by norm_num) (staticRange_pos T).le (staticRange_le_one T)

/-- Static compressed size equals the sum of per-position information contents (`main.tex`
lines 223–224). -/
theorem staticSize_eq_sum_infoContent (T : List α) :
    staticSize T = ∑ i : Fin T.length, -Real.logb 2 (staticProb T T[i]) := by
  rw [staticSize, staticRange,
    Real.logb_prod Finset.univ (fun i : Fin T.length ↦ staticProb T T[i])
      (fun i _ ↦ (staticProb_pos T i).ne'),
    ← Finset.sum_neg_distrib]

/-- `b-adp` step probability is the unit-weight specialization of backward-weighted coding
(`main.tex` lines 132, 226). -/
theorem backwardAdaptiveProb_eq_backwardWeightedProb_const_one [Fintype α] (T : List α) (i : ℕ)
    (σ : α) :
    backwardAdaptiveProb T i σ = backwardWeightedProb T (fun _ ↦ 1) i σ := by
  rw [backwardAdaptiveProb, backwardWeightedProb, backwardWeightedTotal_const_one]

/-- `b-adp` final interval width is the unit-weight specialization of backward-weighted coding. -/
theorem backwardAdaptiveRange_eq_backwardWeightedRange_const_one [Fintype α] (T : List α) :
    backwardAdaptiveRange T = backwardWeightedRange T (fun _ ↦ 1) := by
  simp only [backwardAdaptiveRange, backwardWeightedRange,
    backwardAdaptiveProb_eq_backwardWeightedProb_const_one]

/-- `b-adp` compressed size is the unit-weight specialization of backward-weighted coding. -/
theorem backwardAdaptiveSize_eq_backwardWeightedSize_const_one [Fintype α] (T : List α) :
    backwardAdaptiveSize T = backwardWeightedSize T (fun _ ↦ 1) := by
  rw [backwardAdaptiveSize, backwardWeightedSize,
    backwardAdaptiveRange_eq_backwardWeightedRange_const_one]

/-- Backward-weighted step probability is strictly positive on any nonempty finite alphabet when
weights are nonnegative. -/
theorem backwardWeightedProb_pos [Fintype α] [Nonempty α] (T : List α) {g : ℕ → ℝ} {i : ℕ}
    (hg : ∀ j < i, 0 ≤ g j) (σ : α) : 0 < backwardWeightedProb T g i σ := by
  unfold backwardWeightedProb
  have hnum : 0 < backwardWeight T g σ i + 1 := by
    have := backwardWeight_nonneg T hg σ
    linarith
  exact div_pos hnum (backwardWeightedTotal_pos hg)

/-- Backward-weighted step probabilities sum to `1` over the alphabet at every step `i ≤ |T|`. -/
theorem sum_backwardWeightedProb [Fintype α] [Nonempty α] (T : List α) {g : ℕ → ℝ} {i : ℕ}
    (hi : i ≤ T.length) (hg : ∀ j < i, 0 ≤ g j) :
    ∑ σ : α, backwardWeightedProb T g i σ = 1 := by
  simp only [backwardWeightedProb, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, sum_backwardWeight T g hi]
  rw [add_comm, ← backwardWeightedTotal, div_self (backwardWeightedTotal_pos hg).ne']

/-- Backward-weighted step probabilities are at most `1` at every step `i ≤ |T|`. -/
theorem backwardWeightedProb_le_one [Fintype α] [Nonempty α] (T : List α) {g : ℕ → ℝ} {i : ℕ}
    (hi : i ≤ T.length) (hg : ∀ j < i, 0 ≤ g j) (σ : α) :
    backwardWeightedProb T g i σ ≤ 1 := by
  rw [← sum_backwardWeightedProb T hi hg]
  exact Finset.single_le_sum (fun τ _ ↦ (backwardWeightedProb_pos T hg τ).le) (Finset.mem_univ σ)

/-- The backward-weighted final interval width of the empty word is `1`. -/
@[simp]
theorem backwardWeightedRange_nil [Fintype α] (g : ℕ → ℝ) :
    backwardWeightedRange ([] : List α) g = 1 := by
  simp [backwardWeightedRange]

/-- The backward-weighted compressed size of the empty word is `0`. -/
@[simp]
theorem backwardWeightedSize_nil [Fintype α] (g : ℕ → ℝ) :
    backwardWeightedSize ([] : List α) g = 0 := by
  simp [backwardWeightedSize]

/-- The backward-weighted compressed size equals `-log₂ (backwardWeightedRange T g)`. -/
theorem backwardWeightedSize_eq_neg_logb [Fintype α] (T : List α) (g : ℕ → ℝ) :
    backwardWeightedSize T g = -Real.logb 2 (backwardWeightedRange T g) := by
  rw [backwardWeightedSize]

/-- The backward-weighted final interval width is strictly positive for nonnegative weights. -/
theorem backwardWeightedRange_pos [Fintype α] (T : List α) {g : ℕ → ℝ}
    (hg : ∀ j < T.length, 0 ≤ g j) : 0 < backwardWeightedRange T g := by
  rcases T with _ | ⟨a, tl⟩
  · simp
  · have : Nonempty α := ⟨a⟩
    exact Finset.prod_pos fun i _ ↦
      backwardWeightedProb_pos (a :: tl) (fun j hj ↦ hg j (Nat.lt_trans hj i.2)) _

/-- The backward-weighted final interval width is at most `1` for nonnegative weights. -/
theorem backwardWeightedRange_le_one [Fintype α] (T : List α) {g : ℕ → ℝ}
    (hg : ∀ j < T.length, 0 ≤ g j) : backwardWeightedRange T g ≤ 1 := by
  rcases T with _ | ⟨a, tl⟩
  · simp
  · have : Nonempty α := ⟨a⟩
    exact Finset.prod_le_one₀
      (fun i _ ↦ (backwardWeightedProb_pos (a :: tl) (fun j hj ↦ hg j (Nat.lt_trans hj i.2)) _).le)
      (fun i _ ↦ backwardWeightedProb_le_one (a :: tl) i.2.le
        (fun j hj ↦ hg j (Nat.lt_trans hj i.2)) _)

/-- The backward-weighted compressed size is nonnegative for nonnegative weights. -/
theorem backwardWeightedSize_nonneg [Fintype α] (T : List α) {g : ℕ → ℝ}
    (hg : ∀ j < T.length, 0 ≤ g j) : 0 ≤ backwardWeightedSize T g := by
  rw [backwardWeightedSize, neg_nonneg]
  exact Real.logb_nonpos (by norm_num) (backwardWeightedRange_pos T hg).le
    (backwardWeightedRange_le_one T hg)

/-- Backward-weighted compressed size equals the sum of per-position information contents. -/
theorem backwardWeightedSize_eq_sum_infoContent [Fintype α] (T : List α) {g : ℕ → ℝ}
    (hg : ∀ j < T.length, 0 ≤ g j) :
    backwardWeightedSize T g =
      ∑ i : Fin T.length, -Real.logb 2 (backwardWeightedProb T g i.1 T[i]) := by
  rcases T with _ | ⟨a, tl⟩
  · simp
  · have : Nonempty α := ⟨a⟩
    rw [backwardWeightedSize, backwardWeightedRange,
      Real.logb_prod Finset.univ
        (fun i : Fin (a :: tl).length ↦ backwardWeightedProb (a :: tl) g i.1 (a :: tl)[i])
        (fun i _ ↦
          (backwardWeightedProb_pos (a :: tl) (fun j hj ↦ hg j (Nat.lt_trans hj i.2)) _).ne'),
      ← Finset.sum_neg_distrib]

/-- Snoc recurrence for `backwardWeightedRange`: appending a symbol `a` multiplies the interval
width by `backwardWeightedProb T g T.length a`. -/
theorem backwardWeightedRange_snoc [Fintype α] (T : List α) (a : α) (g : ℕ → ℝ) :
    backwardWeightedRange (T ++ [a]) g =
      backwardWeightedRange T g * backwardWeightedProb T g T.length a := by
  unfold backwardWeightedRange
  have hlen : (T ++ [a]).length = T.length + 1 := by simp
  let e : Fin (T ++ [a]).length ≃ Fin (T.length + 1) := finCongr hlen
  rw [← Equiv.prod_comp e.symm, Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    have hidx : (e.symm i.castSucc).1 = i.1 := rfl
    have hget : (T ++ [a])[e.symm i.castSucc] = T[i] := by
      simp [e, List.getElem_append_left i.2]
    rw [hidx, hget]
    unfold backwardWeightedProb
    rw [backwardWeight_append_of_le T [a] g T[i] i.2.le]
  · have hidx : (e.symm (Fin.last T.length)).1 = T.length := rfl
    have hget : (T ++ [a])[e.symm (Fin.last T.length)] = a := by
      simp [e]
    rw [hidx, hget]
    unfold backwardWeightedProb
    rw [backwardWeight_append_of_le T [a] g a le_rfl]

/-- Evaluation of `backwardWeightedProb` via `backwardWeight` and cumulative index weights. -/
theorem backwardWeightedProb_eq [Fintype α] (T : List α) (g : ℕ → ℝ) (i : ℕ) (σ : α) :
    backwardWeightedProb T g i σ =
      (backwardWeight T g σ i + 1) / ((Fintype.card α : ℝ) + ∑ j ∈ Finset.range i, g j) := by
  rw [backwardWeightedProb, backwardWeightedTotal]

/-- `b-adp` step probability expressed via prefix counts `(T.take i).count σ`. -/
theorem backwardAdaptiveProb_eq_take_count [Fintype α] (T : List α) (i : ℕ) (σ : α) :
    backwardAdaptiveProb T i σ =
      (((T.take i).count σ + 1 : ℕ) : ℝ) / ((Fintype.card α + i : ℕ) : ℝ) := by
  rw [backwardAdaptiveProb, backwardWeight_const_one]
  push_cast
  rfl

/-- The `b-adp` final interval width of the empty word is `1`. -/
@[simp]
theorem backwardAdaptiveRange_nil [Fintype α] :
    backwardAdaptiveRange ([] : List α) = 1 := by
  simp [backwardAdaptiveRange]

/-- The `b-adp` compressed size of the empty word is `0`. -/
@[simp]
theorem backwardAdaptiveSize_nil [Fintype α] :
    backwardAdaptiveSize ([] : List α) = 0 := by
  simp [backwardAdaptiveSize]

/-- The `b-adp` compressed size equals `-log₂ (backwardAdaptiveRange T)`. -/
theorem backwardAdaptiveSize_eq_neg_logb [Fintype α] (T : List α) :
    backwardAdaptiveSize T = -Real.logb 2 (backwardAdaptiveRange T) := by
  rw [backwardAdaptiveSize]

/-- The `b-adp` final interval width is strictly positive. -/
theorem backwardAdaptiveRange_pos [Fintype α] (T : List α) :
    0 < backwardAdaptiveRange T := by
  rw [backwardAdaptiveRange_eq_backwardWeightedRange_const_one]
  exact backwardWeightedRange_pos T (fun _ _ ↦ zero_le_one)

/-- The `b-adp` final interval width is at most `1`. -/
theorem backwardAdaptiveRange_le_one [Fintype α] (T : List α) :
    backwardAdaptiveRange T ≤ 1 := by
  rw [backwardAdaptiveRange_eq_backwardWeightedRange_const_one]
  exact backwardWeightedRange_le_one T (fun _ _ ↦ zero_le_one)

/-- The `b-adp` compressed size is nonnegative. -/
theorem backwardAdaptiveSize_nonneg [Fintype α] (T : List α) :
    0 ≤ backwardAdaptiveSize T := by
  rw [backwardAdaptiveSize_eq_backwardWeightedSize_const_one]
  exact backwardWeightedSize_nonneg T (fun _ _ ↦ zero_le_one)

/-- `b-adp` step probabilities sum to `1` over the alphabet at every step `i ≤ |T|`. -/
theorem sum_backwardAdaptiveProb [Fintype α] [Nonempty α] (T : List α) {i : ℕ} (hi : i ≤ T.length) :
    ∑ σ : α, backwardAdaptiveProb T i σ = 1 := by
  simp only [backwardAdaptiveProb_eq_backwardWeightedProb_const_one]
  exact sum_backwardWeightedProb T hi (fun _ _ ↦ zero_le_one)

/-- Snoc recurrence for `backwardAdaptiveRange`. -/
theorem backwardAdaptiveRange_snoc [Fintype α] (T : List α) (a : α) :
    backwardAdaptiveRange (T ++ [a]) =
      backwardAdaptiveRange T * (((occ T a + 1 : ℕ) : ℝ) / ((Fintype.card α + T.length : ℕ) : ℝ))
      := by
  rw [backwardAdaptiveRange_eq_backwardWeightedRange_const_one,
    backwardWeightedRange_snoc, ← backwardAdaptiveRange_eq_backwardWeightedRange_const_one,
    ← backwardAdaptiveProb_eq_backwardWeightedProb_const_one,
    backwardAdaptiveProb_eq_take_count, List.take_length, occ]

/-- `f-adp` step probability expressed via suffix counts `(T.drop i).count σ`. -/
theorem forwardAdaptiveProb_eq_drop_count (T : List α) (i : ℕ) (σ : α) :
    forwardAdaptiveProb T i σ = ((T.drop i).count σ : ℝ) / ((T.length - i : ℕ) : ℝ) := by
  rw [forwardAdaptiveProb, intervalWeight_const_one_suffix]

/-- `f-adp` step probabilities are nonnegative. -/
theorem forwardAdaptiveProb_nonneg (T : List α) (i : ℕ) (σ : α) :
    0 ≤ forwardAdaptiveProb T i σ := by
  rw [forwardAdaptiveProb_eq_drop_count]
  positivity

/-- The `f-adp` step probability of the symbol `T[i]` at step `i` is strictly positive. -/
theorem forwardAdaptiveProb_pos (T : List α) (i : Fin T.length) :
    0 < forwardAdaptiveProb T i.1 T[i] := by
  rw [forwardAdaptiveProb_eq_drop_count]
  have hmem : T[i] ∈ T.drop i.1 := by
    have hlt : 0 < (T.drop i.1).length := by rw [List.length_drop]; omega
    have hget : (T.drop i.1)[0]'hlt = T[i] := by simp
    rw [← hget]
    exact List.getElem_mem hlt
  have hcnt : 0 < (T.drop i.1).count T[i] := List.count_pos_iff.mpr hmem
  have hden : 0 < T.length - i.1 := Nat.sub_pos_of_lt i.2
  positivity

/-- `f-adp` step probabilities are at most `1`. -/
theorem forwardAdaptiveProb_le_one (T : List α) (i : ℕ) (σ : α) :
    forwardAdaptiveProb T i σ ≤ 1 := by
  rw [forwardAdaptiveProb_eq_drop_count]
  rcases le_or_gt T.length i with hle | hlt
  · have h0 : T.length - i = 0 := Nat.sub_eq_zero_of_le hle
    simp [h0]
  · have hpos : (0 : ℝ) < ((T.length - i : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt hlt
    rw [div_le_one hpos]
    have hle : (T.drop i).count σ ≤ (T.drop i).length := List.count_le_length
    rw [List.length_drop] at hle
    exact_mod_cast hle

/-- `f-adp` step probabilities sum to `1` over the alphabet at every step `i < |T|`. -/
theorem sum_forwardAdaptiveProb [Fintype α] (T : List α) {i : ℕ} (hi : i < T.length) :
    ∑ σ : α, forwardAdaptiveProb T i σ = 1 := by
  have hden : ((T.length - i : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hi).ne'
  simp only [forwardAdaptiveProb_eq_drop_count, ← Finset.sum_div]
  have hsum : (∑ σ : α, ((T.drop i).count σ : ℝ)) = ((T.length - i : ℕ) : ℝ) := by
    have h := sum_occ (T.drop i)
    rw [List.length_drop] at h
    exact_mod_cast h
  rw [hsum, div_self hden]

/-- The `f-adp` final interval width of the empty word is `1`. -/
@[simp]
theorem forwardAdaptiveRange_nil : forwardAdaptiveRange ([] : List α) = 1 := by
  simp [forwardAdaptiveRange]

/-- The `f-adp` compressed size of the empty word is `0`. -/
@[simp]
theorem forwardAdaptiveSize_nil : forwardAdaptiveSize ([] : List α) = 0 := by
  simp [forwardAdaptiveSize]

/-- The `f-adp` compressed size equals `-log₂ (forwardAdaptiveRange T)`. -/
theorem forwardAdaptiveSize_eq_neg_logb (T : List α) :
    forwardAdaptiveSize T = -Real.logb 2 (forwardAdaptiveRange T) := by
  rw [forwardAdaptiveSize]

/-- The `f-adp` final interval width is strictly positive. -/
theorem forwardAdaptiveRange_pos (T : List α) : 0 < forwardAdaptiveRange T :=
  Finset.prod_pos fun i _ ↦ forwardAdaptiveProb_pos T i

/-- The `f-adp` final interval width is at most `1`. -/
theorem forwardAdaptiveRange_le_one (T : List α) : forwardAdaptiveRange T ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ ↦ forwardAdaptiveProb_nonneg T i.1 T[i])
    (fun i _ ↦ forwardAdaptiveProb_le_one T i.1 T[i])

/-- The `f-adp` compressed size is nonnegative. -/
theorem forwardAdaptiveSize_nonneg (T : List α) : 0 ≤ forwardAdaptiveSize T := by
  rw [forwardAdaptiveSize, neg_nonneg]
  exact Real.logb_nonpos (by norm_num) (forwardAdaptiveRange_pos T).le
    (forwardAdaptiveRange_le_one T)

/-- `f-adp` compressed size equals the sum of per-position information contents. -/
theorem forwardAdaptiveSize_eq_sum_infoContent (T : List α) :
    forwardAdaptiveSize T = ∑ i : Fin T.length, -Real.logb 2 (forwardAdaptiveProb T i.1 T[i]) := by
  rw [forwardAdaptiveSize, forwardAdaptiveRange,
    Real.logb_prod Finset.univ
      (fun i : Fin T.length ↦ forwardAdaptiveProb T i.1 T[i])
      (fun i _ ↦ (forwardAdaptiveProb_pos T i).ne'),
    ← Finset.sum_neg_distrib]

/-- The `f-adp` final interval width equals the product of `(T.drop i).count T[i] / (|T| - i)`. -/
theorem forwardAdaptiveRange_eq_prod_drop (T : List α) :
    forwardAdaptiveRange T =
      ∏ i : Fin T.length, ((T.drop i.1).count T[i] : ℝ) / ((T.length - i.1 : ℕ) : ℝ) := by
  unfold forwardAdaptiveRange
  exact Finset.prod_congr rfl fun i _ ↦ forwardAdaptiveProb_eq_drop_count T i.1 T[i]

/-- Cons recurrence for `forwardAdaptiveRange`: prepending `a` multiplies the interval width by
`(occ T a + 1) / (T.length + 1)`. -/
theorem forwardAdaptiveRange_cons (a : α) (T : List α) :
    forwardAdaptiveRange (a :: T) =
      (((occ T a + 1 : ℕ) : ℝ) / ((T.length + 1 : ℕ) : ℝ)) * forwardAdaptiveRange T := by
  unfold forwardAdaptiveRange
  let e : Fin (a :: T).length ≃ Fin (T.length + 1) := finCongr (List.length_cons)
  rw [← Equiv.prod_comp e.symm, Fin.prod_univ_succ]
  congr 1
  · rw [forwardAdaptiveProb_eq_drop_count]
    have h0 : (e.symm 0).1 = 0 := rfl
    have hget : (a :: T)[e.symm 0] = a := rfl
    rw [h0, hget]
    simp [occ]
  · apply Finset.prod_congr rfl
    intro i _
    rw [forwardAdaptiveProb_eq_drop_count, forwardAdaptiveProb_eq_drop_count]
    have hs : (e.symm i.succ).1 = i.1 + 1 := rfl
    have hget : (a :: T)[e.symm i.succ] = T[i] := rfl
    rw [hs, hget]
    simp

end CodingModels

section BWTAndRuns

variable {α : Type*}

/-- The Burrows–Wheeler transform `(L, I)` recalled from
`CslibFrontier.Algorithms.Lean.BurrowsWheeler.Basic`. -/
public abbrev bwt [LinearOrder α] (w : List α) : List α × ℕ :=
  Cslib.Algorithms.Lean.BurrowsWheeler.bwt w

/-- The last column `L` of the Burrows–Wheeler matrix recalled from
`CslibFrontier.Algorithms.Lean.BurrowsWheeler.Basic`. -/
public abbrev bwtLast [LinearOrder α] (w : List α) : List α :=
  Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast w

/-- The original-row index `I` of the Burrows–Wheeler matrix recalled from
`CslibFrontier.Algorithms.Lean.BurrowsWheeler.Basic`. -/
public abbrev bwtIndex [LinearOrder α] (w : List α) : ℕ :=
  Cslib.Algorithms.Lean.BurrowsWheeler.bwtIndex w

/-- The inverse Burrows–Wheeler transform recalled from
`CslibFrontier.Algorithms.Lean.BurrowsWheeler.Basic`. -/
public abbrev inverseBwt [LinearOrder α] (p : List α × ℕ) : List α :=
  Cslib.Algorithms.Lean.BurrowsWheeler.inverseBwt p

/-- Iterated Burrows–Wheeler transform `BWT^k(T)` (`main.tex` line 573). -/
def iterBwtLast [LinearOrder α] (k : ℕ) (w : List α) : List α :=
  bwtLast^[k] w

/-- Zero iterations of `bwtLast` leave the word unchanged (`main.tex` line 573). -/
@[simp]
theorem iterBwtLast_zero [LinearOrder α] (w : List α) : iterBwtLast 0 w = w := by
  rw [iterBwtLast]
  rfl

/-- Successor step for `iterBwtLast`. -/
theorem iterBwtLast_succ [LinearOrder α] (k : ℕ) (w : List α) :
    iterBwtLast (k + 1) w = bwtLast (iterBwtLast k w) := by
  rw [iterBwtLast, iterBwtLast]
  exact Function.iterate_succ_apply' bwtLast k w

/-- Applying `bwtLast` produces a permutation of the input word (`main.tex` line 80). -/
theorem bwtLast_perm [LinearOrder α] (w : List α) : (bwtLast w).Perm w :=
  Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast_perm w

/-- Applying `iterBwtLast k` produces a permutation of the input word for every `k ≥ 0`. -/
theorem iterBwtLast_perm [LinearOrder α] (k : ℕ) (w : List α) :
    (iterBwtLast k w).Perm w := by
  induction k with
  | zero =>
    rw [iterBwtLast_zero]
  | succ k ih =>
    rw [iterBwtLast_succ]
    exact (bwtLast_perm _).trans ih

/-- The Burrows–Wheeler transform together with the row pointer `bwtIndex` is invertible
(`main.tex` line 300). -/
theorem inverseBwt_bwt [LinearOrder α] (w : List α) : inverseBwt (bwt w) = w :=
  Cslib.Algorithms.Lean.BurrowsWheeler.inverseBwt_bwt w

/-- For any nonempty word `w`, the BWT starting-row pointer satisfies `bwtIndex w < w.length`
(`main.tex` line 300). -/
theorem bwtIndex_lt_length [LinearOrder α] {w : List α} (hw : w ≠ []) :
    bwtIndex w < w.length := by
  rw [← Cslib.Algorithms.Lean.BurrowsWheeler.length_bwtMatrix hw]
  exact Cslib.Algorithms.Lean.BurrowsWheeler.bwtIndex_lt_length w

/-- Number of maximal consecutive constant runs of `T`, defined via Mathlib's
`List.destutter (· ≠ ·)` (`main.tex` lines 681–683). -/
def numRuns [DecidableEq α] (T : List α) : ℕ :=
  (T.destutter (· ≠ ·)).length

/-- The empty word has zero runs. -/
@[simp]
theorem numRuns_nil [DecidableEq α] : numRuns ([] : List α) = 0 := by
  simp [numRuns]

/-- The number of runs of `T` never exceeds `T.length`. -/
theorem numRuns_le_length [DecidableEq α] (T : List α) : numRuns T ≤ T.length :=
  (List.destutter_sublist (R := (· ≠ ·)) T).length_le

/-- A word has zero runs if and only if it is empty. -/
theorem numRuns_eq_zero_iff [DecidableEq α] (T : List α) : numRuns T = 0 ↔ T = [] := by
  simp [numRuns, List.destutter_eq_nil]

/-- `numRuns T` equals the length of `T.destutter (· ≠ ·)`. -/
theorem numRuns_eq_destutter_length [DecidableEq α] (T : List α) :
    numRuns T = (T.destutter (· ≠ ·)).length := by
  rw [numRuns]

/-- Normalized number of runs `NNR(T) = numRuns(T) / |T|` (`main.tex` line 685). -/
noncomputable def normalizedNumRuns [DecidableEq α] (T : List α) : ℝ :=
  (numRuns T : ℝ) / (T.length : ℝ)

/-- Ratio formula for `normalizedNumRuns T`. -/
theorem normalizedNumRuns_eq [DecidableEq α] (T : List α) :
    normalizedNumRuns T = (numRuns T : ℝ) / (T.length : ℝ) := by
  rw [normalizedNumRuns]

/-- The normalized number of runs of the empty word is `0`. -/
@[simp]
theorem normalizedNumRuns_nil [DecidableEq α] :
    normalizedNumRuns ([] : List α) = 0 := by
  simp [normalizedNumRuns]

/-- The normalized number of runs is nonnegative. -/
theorem normalizedNumRuns_nonneg [DecidableEq α] (T : List α) :
    0 ≤ normalizedNumRuns T := by
  unfold normalizedNumRuns
  positivity

/-- The normalized number of runs lies in `[0, 1]` (`main.tex` line 685). -/
theorem normalizedNumRuns_le_one [DecidableEq α] (T : List α) :
    normalizedNumRuns T ≤ 1 := by
  unfold normalizedNumRuns
  rcases eq_or_ne T.length 0 with h0 | hne
  · simp [h0]
  · rw [div_le_one (by positivity)]
    exact_mod_cast numRuns_le_length T

/-- Any nonempty word has strictly positive normalized number of runs. -/
theorem normalizedNumRuns_pos [DecidableEq α] {T : List α} (hT : T ≠ []) :
    0 < normalizedNumRuns T := by
  unfold normalizedNumRuns
  have hruns : 0 < numRuns T := Nat.pos_of_ne_zero (mt (numRuns_eq_zero_iff T).mp hT)
  have hlen : 0 < T.length := List.length_pos_of_ne_nil hT
  positivity

end BWTAndRuns

end Papers.arxiv_2105_10327
