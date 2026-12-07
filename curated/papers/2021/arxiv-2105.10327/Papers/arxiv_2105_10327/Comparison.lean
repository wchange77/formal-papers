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

public import Mathlib.Data.Sym.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2105_10327.Invariance

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Sym.NatCard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forward vs. Backward Adaptive Coding, Header Combinatorics, and Arithmetic Coding Intervals

This module formalizes Corollary 1 (``), the stars-and-bars frequency-vector count
for the forward-adaptive header, and the proportional interval-narrowing model of arithmetic coding
from Sections 2–3 of Fruchtman, Gross, Klein, and Shapira, *Weighted Burrows-Wheeler Compression*
(`arXiv:2105.10327`, `main.tex` lines 317–320, 361–362, 448–500).

## Main results

* `Papers.arxiv_2105_10327.forwardAdaptiveRange_div_backwardAdaptiveRange`,
  `backwardAdaptiveSize_sub_forwardAdaptiveSize`: Corollary 1 (``, `main.tex`
  lines 453–477) showing that `f-adp` improves over `b-adp` by exactly
  `log₂ (Nat.choose (m + n - 1) n)` bits, independently of text content.
* `Papers.arxiv_2105_10327.forwardAdaptiveSize_le_backwardAdaptiveSize`,
  `forwardAdaptiveSize_lt_backwardAdaptiveSize`: nonnegativity and strict positivity (for
  `|α| > 1` and nonempty `T`) of the `f-adp` savings over `b-adp`.
* `Papers.arxiv_2105_10327.frequencyVectorEquivSym`, `natCard_frequencyVector`,
  `forwardAdaptiveSize_add_header_eq_backwardAdaptiveSize`: the number of symbol frequency vectors
  summing to `n` is `Nat.choose (m + n - 1) n`, and adding the header information content
  `log₂ (Nat.choose (m + n - 1) n)` to `f-adp` reproduces the exact compressed size of `b-adp`
  (`main.tex` lines 317–320, 487–500).
* `Papers.arxiv_2105_10327.acWidth`, `acBase`, `acInterval`, `acInterval_subset_Ico`,
  `acInterval_disjoint`, `exists_dyadic_mem_acInterval`: proportional unit-interval narrowing for
  sequential probability models (`main.tex` lines 361–362), instantiated to `static`, `b-adp`,
  `f-adp`, and general backward-weighted coding (`b-2`, `b-weight`).
-/

public section

namespace Papers.arxiv_2105_10327

open scoped BigOperators Nat

section ForwardVsBackward

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Exact ratio of the final interval widths `r_f / r_b = (m + n - 1).choose n` (`main.tex`
lines 469–472). -/
theorem forwardAdaptiveRange_div_backwardAdaptiveRange (T : List α) :
    forwardAdaptiveRange T / backwardAdaptiveRange T =
      ((Nat.choose (Fintype.card α + T.length - 1) T.length : ℕ) : ℝ) := by
  rw [forwardAdaptiveRange_eq, backwardAdaptiveRange_eq]
  have hprod_ne : (∏ σ : α, (((occ T σ)! : ℕ) : ℝ)) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun σ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_n : ((T.length ! : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_m1 : (((Fintype.card α - 1)! : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_mn1 : (((Fintype.card α + T.length - 1)! : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rcases T with _ | ⟨a, tl⟩
  · simp [hfac_m1]
  · have hm : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
    have hle : (a :: tl).length ≤ Fintype.card α + (a :: tl).length - 1 := by omega
    have hsub : Fintype.card α + (a :: tl).length - 1 - (a :: tl).length = Fintype.card α - 1 := by
      omega
    have hchoose_nat :
        Nat.choose (Fintype.card α + (a :: tl).length - 1) (a :: tl).length *
            (a :: tl).length ! * (Fintype.card α - 1)! =
          (Fintype.card α + (a :: tl).length - 1)! := by
      have h := Nat.choose_mul_factorial_mul_factorial hle
      rwa [hsub] at h
    have hchoose :
        ((Nat.choose (Fintype.card α + (a :: tl).length - 1) (a :: tl).length : ℕ) : ℝ) *
            (((a :: tl).length ! : ℕ) : ℝ) * (((Fintype.card α - 1)! : ℕ) : ℝ) =
          (((Fintype.card α + (a :: tl).length - 1)! : ℕ) : ℝ) := by
      exact_mod_cast hchoose_nat
    field_simp [hprod_ne, hfac_n, hfac_m1, hfac_mn1]
    linarith

/-- **Corollary 1 (``, `main.tex` lines 453–477)**: Forward adaptive arithmetic
coding (`f-adp`) saves exactly `log₂ (Nat.choose (m + n - 1) n)` bits compared to backward
adaptive arithmetic coding (`b-adp`), where `m = |α|` and `n = |T|`. -/
theorem backwardAdaptiveSize_sub_forwardAdaptiveSize (T : List α) :
    backwardAdaptiveSize T - forwardAdaptiveSize T =
      Real.logb 2 ((Nat.choose (Fintype.card α + T.length - 1) T.length : ℕ) : ℝ) := by
  rw [backwardAdaptiveSize_eq_neg_logb, forwardAdaptiveSize_eq_neg_logb]
  have hrf : forwardAdaptiveRange T ≠ 0 := (forwardAdaptiveRange_pos T).ne'
  have hrb : backwardAdaptiveRange T ≠ 0 := (backwardAdaptiveRange_pos T).ne'
  calc
    -Real.logb 2 (backwardAdaptiveRange T) - -Real.logb 2 (forwardAdaptiveRange T)
      = Real.logb 2 (forwardAdaptiveRange T) - Real.logb 2 (backwardAdaptiveRange T) := by ring
    _ = Real.logb 2 (forwardAdaptiveRange T / backwardAdaptiveRange T) := by
        rw [Real.logb_div hrf hrb]
    _ = Real.logb 2 ((Nat.choose (Fintype.card α + T.length - 1) T.length : ℕ) : ℝ) := by
        rw [forwardAdaptiveRange_div_backwardAdaptiveRange]

/-- The bit difference between `b-adp` and `f-adp` depends only on the alphabet size and text
length, and is independent of the text content (`main.tex` line 480). -/
theorem backwardAdaptiveSize_sub_forwardAdaptiveSize_eq_of_length_eq {T₁ T₂ : List α}
    (hlen : T₁.length = T₂.length) :
    backwardAdaptiveSize T₁ - forwardAdaptiveSize T₁ =
      backwardAdaptiveSize T₂ - forwardAdaptiveSize T₂ := by
  rw [backwardAdaptiveSize_sub_forwardAdaptiveSize, backwardAdaptiveSize_sub_forwardAdaptiveSize,
    hlen]

/-- Forward adaptive coding (`f-adp`) never uses more bits than backward adaptive coding
(`b-adp`). -/
theorem forwardAdaptiveSize_le_backwardAdaptiveSize (T : List α) :
    forwardAdaptiveSize T ≤ backwardAdaptiveSize T := by
  suffices h : 0 ≤ backwardAdaptiveSize T - forwardAdaptiveSize T by linarith
  rw [backwardAdaptiveSize_sub_forwardAdaptiveSize]
  have hpos : 1 ≤ Nat.choose (Fintype.card α + T.length - 1) T.length := by
    rcases T with _ | ⟨a, tl⟩
    · simp
    · have hm : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
      exact Nat.choose_pos (by omega)
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hpos)

/-- For any nontrivial alphabet (`|α| > 1`) and nonempty text `T`, forward adaptive coding
(`f-adp`) uses strictly fewer bits than backward adaptive coding (`b-adp`) (`main.tex`
lines 449, 454–456). -/
theorem forwardAdaptiveSize_lt_backwardAdaptiveSize {T : List α}
    (hm : 1 < Fintype.card α) (hT : T ≠ []) :
    forwardAdaptiveSize T < backwardAdaptiveSize T := by
  suffices h : 0 < backwardAdaptiveSize T - forwardAdaptiveSize T by linarith
  rw [backwardAdaptiveSize_sub_forwardAdaptiveSize]
  have hlen : 0 < T.length := List.length_pos_of_ne_nil hT
  have hgt : 1 < Nat.choose (Fintype.card α + T.length - 1) T.length := by
    have hlt_top : T.length < Fintype.card α + T.length - 1 := by omega
    have hstep :
        Nat.choose (T.length + 1) T.length ≤
          Nat.choose (Fintype.card α + T.length - 1) T.length :=
      Nat.choose_le_choose T.length (by omega)
    have hsucc : Nat.choose (T.length + 1) T.length = T.length + 1 := by
      rw [Nat.choose_succ_self_right]
    omega
  exact Real.logb_pos (by norm_num) (by exact_mod_cast hgt)

end ForwardVsBackward

section HeaderCombinatorics

/-- Explicit bijection between symbol frequency vectors `{f : α → ℕ // ∑ σ, f σ = n}` and
size-`n` multisets `Sym α n` (`main.tex` lines 487–488). -/
def frequencyVectorEquivSym (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) :
    {f : α → ℕ // ∑ σ : α, f σ = n} ≃ Sym α n where
  toFun f :=
    ⟨∑ σ : α, Multiset.replicate (f.1 σ) σ, by
      simp [f.2]⟩
  invFun s :=
    ⟨fun σ ↦ s.1.count σ, by
      have hsum : ∑ σ : α, s.1.count σ = Multiset.card s.1 := by simp
      rw [hsum, s.2]⟩
  left_inv f := by
    ext σ
    simp only [Multiset.count_sum', Multiset.count_replicate, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  right_inv s := by
    apply Subtype.ext
    ext σ
    simp only [Multiset.count_sum', Multiset.count_replicate, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]

/-- **Header combinatorics (`main.tex` lines 487–488)**: The number of occurrence-count vectors
`(occ(σ₁), …, occ(σ_m))` summing to `n` equals `Nat.choose (m + n - 1) n`. -/
theorem natCard_frequencyVector (α : Type*) [Fintype α] (n : ℕ) :
    Nat.card {f : α → ℕ // ∑ σ : α, f σ = n} = Nat.choose (Fintype.card α + n - 1) n := by
  classical
  rw [Nat.card_congr (frequencyVectorEquivSym α n), Sym.natCard_sym_eq_choose,
    Nat.card_eq_fintype_card]

/-- **Total-cost identity (`main.tex` lines 317–320, 497–500)**: Adding the exact-frequency header
information content `log₂ |{f : α → ℕ // ∑ σ, f σ = n}|` to the `f-adp` compressed size gives the
exact `b-adp` compressed size. -/
theorem forwardAdaptiveSize_add_header_eq_backwardAdaptiveSize {α : Type*} [DecidableEq α]
    [Fintype α] (T : List α) :
    forwardAdaptiveSize T +
        Real.logb 2 (Nat.card {f : α → ℕ // ∑ σ : α, f σ = T.length} : ℝ) =
      backwardAdaptiveSize T := by
  rw [natCard_frequencyVector, ← backwardAdaptiveSize_sub_forwardAdaptiveSize]
  ring

end HeaderCombinatorics

section ArithmeticCodingIntervals

variable {α : Type*}

/-- Sequential arithmetic coding interval width after `t` steps for a prefix-dependent symbol
probability model `prob : ℕ → List α → α → ℝ` (`main.tex` lines 361–362). -/
def acWidthAt (prob : ℕ → List α → α → ℝ) (T : List α) : ℕ → ℝ
  | 0 => 1
  | t + 1 =>
    if ht : t < T.length then
      acWidthAt prob T t * prob t (T.take t) (T[t]'ht)
    else acWidthAt prob T t

/-- Final arithmetic coding interval width after processing all symbols of `T`. -/
def acWidth (prob : ℕ → List α → α → ℝ) (T : List α) : ℝ :=
  acWidthAt prob T T.length

/-- Sequential arithmetic coding interval lower endpoint after `t` steps (`main.tex`
lines 361–362). -/
def acBaseAt [Fintype α] [LinearOrder α] (prob : ℕ → List α → α → ℝ) (T : List α) : ℕ → ℝ
  | 0 => 0
  | t + 1 =>
    if ht : t < T.length then
      acBaseAt prob T t +
        acWidthAt prob T t *
          ∑ c ∈ Finset.univ.filter (· < T[t]'ht), prob t (T.take t) c
    else acBaseAt prob T t

/-- Final arithmetic coding interval lower endpoint after processing all symbols of `T`. -/
def acBase [Fintype α] [LinearOrder α] (prob : ℕ → List α → α → ℝ) (T : List α) : ℝ :=
  acBaseAt prob T T.length

/-- Half-open subinterval `[acBase prob T, acBase prob T + acWidth prob T)` of `[0, 1)` assigned
to `T` by sequential arithmetic coding (`main.tex` lines 361–362). -/
def acInterval [Fintype α] [LinearOrder α] (prob : ℕ → List α → α → ℝ) (T : List α) : Set ℝ :=
  Set.Ico (acBase prob T) (acBase prob T + acWidth prob T)

/-- Predicate stating that `prob` assigns valid probability distributions along all prefixes of `T`
of length `< T.length`. -/
def IsValidModelAlong [Fintype α] (prob : ℕ → List α → α → ℝ) (T : List α) : Prop :=
  ∀ t < T.length, (∀ c : α, 0 ≤ prob t (T.take t) c) ∧ ∑ c : α, prob t (T.take t) c = 1

/-- Chain-rule product formula for `acWidthAt` at any step `t ≤ T.length`. -/
theorem acWidthAt_eq_prod (prob : ℕ → List α → α → ℝ) (T : List α) {t : ℕ} (ht : t ≤ T.length) :
    acWidthAt prob T t =
      ∏ i : Fin t, prob i.1 (T.take i.1) (T[i.1]'(Nat.lt_of_lt_of_le i.2 ht)) := by
  induction t with
  | zero => simp [acWidthAt]
  | succ t ih =>
    have ht_lt : t < T.length := ht
    simp only [acWidthAt, ht_lt, ↓reduceDIte]
    rw [ih ht_lt.le, Fin.prod_univ_castSucc]
    rfl

/-- Chain-rule product formula for the final arithmetic coding interval width `acWidth`. -/
theorem acWidth_eq_prod (prob : ℕ → List α → α → ℝ) (T : List α) :
    acWidth prob T = ∏ i : Fin T.length, prob i.1 (T.take i.1) T[i] :=
  acWidthAt_eq_prod prob T le_rfl

/-- Nonnegativity of `acWidthAt` under a valid probability model along `T`. -/
theorem acWidthAt_nonneg [Fintype α] {prob : ℕ → List α → α → ℝ} {T : List α}
    (hvalid : IsValidModelAlong prob T) (t : ℕ) : 0 ≤ acWidthAt prob T t := by
  induction t with
  | zero => simp [acWidthAt]
  | succ t ih =>
    by_cases ht : t < T.length
    · simp only [acWidthAt, ht, ↓reduceDIte]
      exact mul_nonneg ih ((hvalid t ht).1 _)
    · simp only [acWidthAt, ht, ↓reduceDIte]
      exact ih

/-- Nonnegativity of `acBaseAt` under a valid probability model along `T`. -/
theorem acBaseAt_nonneg [Fintype α] [LinearOrder α] {prob : ℕ → List α → α → ℝ} {T : List α}
    (hvalid : IsValidModelAlong prob T) (t : ℕ) : 0 ≤ acBaseAt prob T t := by
  induction t with
  | zero => simp [acBaseAt]
  | succ t ih =>
    by_cases ht : t < T.length
    · simp only [acBaseAt, ht, ↓reduceDIte]
      exact add_nonneg ih (mul_nonneg (acWidthAt_nonneg hvalid t)
        (Finset.sum_nonneg fun c _ ↦ (hvalid t ht).1 c))
    · simp only [acBaseAt, ht, ↓reduceDIte]
      exact ih

private theorem acInterval_step_nested [Fintype α] [LinearOrder α] {prob : ℕ → List α → α → ℝ}
    {T : List α} (hvalid : IsValidModelAlong prob T) (t : ℕ) :
    acBaseAt prob T t ≤ acBaseAt prob T (t + 1) ∧
      acBaseAt prob T (t + 1) + acWidthAt prob T (t + 1) ≤
        acBaseAt prob T t + acWidthAt prob T t := by
  by_cases ht : t < T.length
  · simp only [acBaseAt, acWidthAt, ht, ↓reduceDIte]
    have hw : 0 ≤ acWidthAt prob T t := acWidthAt_nonneg hvalid t
    have hnonneg := (hvalid t ht).1
    have hsum := (hvalid t ht).2
    have hsum_lt_nonneg :
        0 ≤ ∑ c ∈ Finset.univ.filter (· < T[t]'ht), prob t (T.take t) c :=
      Finset.sum_nonneg fun c _ ↦ hnonneg c
    have hsum_le :
        (∑ c ∈ Finset.univ.filter (· < T[t]'ht), prob t (T.take t) c) +
            prob t (T.take t) (T[t]'ht) ≤ 1 := by
      rw [← hsum]
      have hdisj : T[t]'ht ∉ Finset.univ.filter (· < T[t]'ht) := by simp
      rw [add_comm, ← Finset.sum_insert hdisj]
      exact Finset.sum_le_univ_sum_of_nonneg hnonneg
    constructor
    · linarith [mul_nonneg hw hsum_lt_nonneg]
    · have hmul :
          acWidthAt prob T t *
              ((∑ c ∈ Finset.univ.filter (· < T[t]'ht), prob t (T.take t) c) +
                prob t (T.take t) (T[t]'ht)) ≤ acWidthAt prob T t * 1 :=
        mul_le_mul_of_nonneg_left hsum_le hw
      linarith
  · simp only [acBaseAt, acWidthAt, ht, ↓reduceDIte]
    exact ⟨le_rfl, le_rfl⟩

private theorem acInterval_le_nested [Fintype α] [LinearOrder α] {prob : ℕ → List α → α → ℝ}
    {T : List α} (hvalid : IsValidModelAlong prob T) {s t : ℕ} (hst : s ≤ t) :
    acBaseAt prob T s ≤ acBaseAt prob T t ∧
      acBaseAt prob T t + acWidthAt prob T t ≤ acBaseAt prob T s + acWidthAt prob T s := by
  induction t with
  | zero =>
    have hs : s = 0 := Nat.eq_zero_of_le_zero hst
    subst hs
    exact ⟨le_rfl, le_rfl⟩
  | succ t ih =>
    rcases Nat.le_succ_iff_eq_or_le.mp hst with rfl | hle
    · exact ⟨le_rfl, le_rfl⟩
    · have ⟨h1, h2⟩ := ih hle
      have ⟨h3, h4⟩ := acInterval_step_nested hvalid t
      exact ⟨h1.trans h3, h4.trans h2⟩

/-- Every arithmetic coding subinterval lies inside `[0, 1)` (`main.tex` line 361). -/
theorem acInterval_subset_Ico [Fintype α] [LinearOrder α] {prob : ℕ → List α → α → ℝ} {T : List α}
    (hvalid : IsValidModelAlong prob T) :
    acInterval prob T ⊆ Set.Ico (0 : ℝ) 1 := by
  intro y hy
  simp only [acInterval, Set.mem_Ico] at hy ⊢
  have ⟨hlo, hhi⟩ := acInterval_le_nested hvalid (Nat.zero_le T.length)
  simp only [acBaseAt, acWidthAt, zero_add] at hlo hhi
  exact ⟨hlo.trans hy.1, lt_of_lt_of_le hy.2 hhi⟩

private theorem acWidthAt_eq_of_take_eq {prob : ℕ → List α → α → ℝ} {T₁ T₂ : List α} {t : ℕ}
    (ht₁ : t ≤ T₁.length) (ht₂ : t ≤ T₂.length) (htake : T₁.take t = T₂.take t) :
    acWidthAt prob T₁ t = acWidthAt prob T₂ t := by
  rw [acWidthAt_eq_prod prob T₁ ht₁, acWidthAt_eq_prod prob T₂ ht₂]
  apply Finset.prod_congr rfl
  intro i _
  have htake_i : T₁.take i.1 = T₂.take i.1 := by
    have h1 : (T₁.take t).take i.1 = T₁.take i.1 := by
      rw [List.take_take, Nat.min_eq_left i.2.le]
    have h2 : (T₂.take t).take i.1 = T₂.take i.1 := by
      rw [List.take_take, Nat.min_eq_left i.2.le]
    rw [← h1, htake, h2]
  have hget : T₁[i.1]'(Nat.lt_of_lt_of_le i.2 ht₁) = T₂[i.1]'(Nat.lt_of_lt_of_le i.2 ht₂) := by
    have hi₁ : i.1 < (T₁.take t).length := by
      rw [List.length_take]
      exact Nat.lt_min.mpr ⟨i.2, by omega⟩
    have hi₂ : i.1 < (T₂.take t).length := by
      rw [List.length_take]
      exact Nat.lt_min.mpr ⟨i.2, by omega⟩
    have h1 : (T₁.take t)[i.1]'hi₁ = T₁[i.1]'(Nat.lt_of_lt_of_le i.2 ht₁) := List.getElem_take
    have h2 : (T₂.take t)[i.1]'hi₂ = T₂[i.1]'(Nat.lt_of_lt_of_le i.2 ht₂) := List.getElem_take
    rw [← h1, ← h2]
    congr 1
  rw [htake_i, hget]

private theorem acBaseAt_eq_of_take_eq [Fintype α] [LinearOrder α] {prob : ℕ → List α → α → ℝ}
    {T₁ T₂ : List α} {t : ℕ} (ht₁ : t ≤ T₁.length) (ht₂ : t ≤ T₂.length)
    (htake : T₁.take t = T₂.take t) :
    acBaseAt prob T₁ t = acBaseAt prob T₂ t := by
  induction t with
  | zero => simp [acBaseAt]
  | succ t ih =>
    have ht₁' : t < T₁.length := ht₁
    have ht₂' : t < T₂.length := ht₂
    have htake_t : T₁.take t = T₂.take t := by
      have h1 : (T₁.take (t + 1)).take t = T₁.take t := by
        rw [List.take_take, Nat.min_eq_left (Nat.le_succ t)]
      have h2 : (T₂.take (t + 1)).take t = T₂.take t := by
        rw [List.take_take, Nat.min_eq_left (Nat.le_succ t)]
      rw [← h1, htake, h2]
    have hget : T₁[t]'ht₁' = T₂[t]'ht₂' := by
      have hi₁ : t < (T₁.take (t + 1)).length := by
        rw [List.length_take]; exact Nat.lt_min.mpr ⟨Nat.lt_succ_self t, ht₁'⟩
      have hi₂ : t < (T₂.take (t + 1)).length := by
        rw [List.length_take]; exact Nat.lt_min.mpr ⟨Nat.lt_succ_self t, ht₂'⟩
      have h1 : (T₁.take (t + 1))[t]'hi₁ = T₁[t]'ht₁' := List.getElem_take
      have h2 : (T₂.take (t + 1))[t]'hi₂ = T₂[t]'ht₂' := List.getElem_take
      rw [← h1, ← h2]
      congr 1
    simp only [acBaseAt, ht₁', ht₂', ↓reduceDIte]
    rw [ih ht₁'.le ht₂'.le htake_t, acWidthAt_eq_of_take_eq ht₁'.le ht₂'.le htake_t, htake_t, hget]

private theorem exists_first_diff {T₁ T₂ : List α} (hlen : T₁.length = T₂.length) (hne : T₁ ≠ T₂) :
    ∃ t : ℕ, ∃ ht₁ : t < T₁.length, ∃ ht₂ : t < T₂.length,
      T₁.take t = T₂.take t ∧ T₁[t]'ht₁ ≠ T₂[t]'ht₂ := by
  classical
  have hex : ∃ i : ℕ, ∃ h : i < T₁.length, T₁[i]'h ≠ T₂[i]'(hlen ▸ h) := by
    by_contra hall
    push Not at hall
    apply hne
    exact List.ext_getElem hlen fun i h₁ _ ↦ hall i h₁
  let t := Nat.find hex
  have hspec := Nat.find_spec hex
  rcases hspec with ⟨ht₁, hdiff⟩
  have ht₂ : t < T₂.length := hlen ▸ ht₁
  refine ⟨t, ht₁, ht₂, ?_, hdiff⟩
  refine List.ext_getElem (by simp [List.length_take, hlen]) fun i hi₁ _ ↦ ?_
  have hi_lt : i < t := (Nat.lt_min.mp (by simpa [List.length_take] using hi₁)).1
  have hi₁' : i < T₁.length := Nat.lt_trans hi_lt ht₁
  have hmin := Nat.find_min hex hi_lt
  push Not at hmin
  simpa [List.getElem_take] using hmin hi₁'

private theorem acInterval_disjoint_of_lt [Fintype α] [LinearOrder α] {prob : ℕ → List α → α → ℝ}
    {T₁ T₂ : List α} (hvalid₁ : IsValidModelAlong prob T₁) (hvalid₂ : IsValidModelAlong prob T₂)
    {t : ℕ} (ht₁ : t < T₁.length) (ht₂ : t < T₂.length)
    (htake : T₁.take t = T₂.take t) (hlt : T₁[t]'ht₁ < T₂[t]'ht₂) :
    Disjoint (acInterval prob T₁) (acInterval prob T₂) := by
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  simp only [acInterval, Set.mem_Ico] at hy₁ hy₂
  have hnest₁ := (acInterval_le_nested hvalid₁ (Nat.succ_le_of_lt ht₁)).2
  have hnest₂ := (acInterval_le_nested hvalid₂ (Nat.succ_le_of_lt ht₂)).1
  have hbase_eq := acBaseAt_eq_of_take_eq (prob := prob) ht₁.le ht₂.le htake
  have hwid_eq := acWidthAt_eq_of_take_eq (prob := prob) ht₁.le ht₂.le htake
  have hw : 0 ≤ acWidthAt prob T₁ t := acWidthAt_nonneg hvalid₁ t
  have hnonneg := (hvalid₁ t ht₁).1
  have hstep_le : acBaseAt prob T₁ (t + 1) + acWidthAt prob T₁ (t + 1) ≤ acBaseAt prob T₂ (t + 1) :=
    by
    simp only [acBaseAt, acWidthAt, ht₁, ht₂, ↓reduceDIte]
    rw [← hbase_eq, ← hwid_eq, ← htake]
    have hdisj : T₁[t]'ht₁ ∉ Finset.univ.filter (· < T₁[t]'ht₁) := by simp
    have hsub :
        insert (T₁[t]'ht₁) (Finset.univ.filter (· < T₁[t]'ht₁)) ⊆
          Finset.univ.filter (· < T₂[t]'ht₂) := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rcases hc with rfl | hc'
      · exact hlt
      · exact hc'.trans hlt
    have hsum_le :
        (∑ c ∈ Finset.univ.filter (· < T₁[t]'ht₁), prob t (T₁.take t) c) +
            prob t (T₁.take t) (T₁[t]'ht₁) ≤
          ∑ c ∈ Finset.univ.filter (· < T₂[t]'ht₂), prob t (T₁.take t) c := by
      rw [add_comm, ← Finset.sum_insert hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ ↦ hnonneg c
    have hmul := mul_le_mul_of_nonneg_left hsum_le hw
    linarith
  have h1 : y < acBaseAt prob T₁ (t + 1) + acWidthAt prob T₁ (t + 1) :=
    lt_of_lt_of_le hy₁.2 hnest₁
  have h2 : acBaseAt prob T₂ (t + 1) ≤ y := hnest₂.trans hy₂.1
  linarith

/-- Distinct words of the same length receive disjoint arithmetic coding subintervals of `[0, 1)`,
ensuring unique decodability (`main.tex` line 361). -/
theorem acInterval_disjoint [Fintype α] [LinearOrder α] {prob : ℕ → List α → α → ℝ}
    {T₁ T₂ : List α} (hvalid₁ : IsValidModelAlong prob T₁) (hvalid₂ : IsValidModelAlong prob T₂)
    (hlen : T₁.length = T₂.length) (hne : T₁ ≠ T₂) :
    Disjoint (acInterval prob T₁) (acInterval prob T₂) := by
  rcases exists_first_diff hlen hne with ⟨t, ht₁, ht₂, htake, hdiff⟩
  rcases lt_or_gt_of_ne hdiff with hlt | hgt
  · exact acInterval_disjoint_of_lt hvalid₁ hvalid₂ ht₁ ht₂ htake hlt
  · exact (acInterval_disjoint_of_lt hvalid₂ hvalid₁ ht₂ ht₁ htake.symm hgt).symm

/-- Every positive-width arithmetic coding subinterval contains a dyadic code point
`k / 2 ^ L ∈ acInterval prob T` using `L = ⌈-log₂ (acWidth prob T)⌉₊` bits (`main.tex`
lines 361, 385, 408, 431). -/
theorem exists_dyadic_mem_acInterval [Fintype α] [LinearOrder α] {prob : ℕ → List α → α → ℝ}
    {T : List α} (hvalid : IsValidModelAlong prob T) (hw : 0 < acWidth prob T) :
    ∃ k : Fin (2 ^ ⌈-Real.logb 2 (acWidth prob T)⌉₊),
      ((k.1 : ℝ) / (2 : ℝ) ^ ⌈-Real.logb 2 (acWidth prob T)⌉₊) ∈ acInterval prob T := by
  set L : ℕ := ⌈-Real.logb 2 (acWidth prob T)⌉₊
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hbase_nonneg : 0 ≤ acBase prob T := acBaseAt_nonneg hvalid T.length
  have hhi_le_one : acBase prob T + acWidth prob T ≤ 1 := by
    have h := (acInterval_le_nested hvalid (Nat.zero_le T.length)).2
    simpa [acBase, acWidth, acBaseAt, acWidthAt] using h
  have hpow_le_w : (1 : ℝ) / (2 : ℝ) ^ L ≤ acWidth prob T := by
    have hceil : -Real.logb 2 (acWidth prob T) ≤ (L : ℝ) := Nat.le_ceil _
    have hneg : -(L : ℝ) ≤ Real.logb 2 (acWidth prob T) := by linarith
    have hrpow : (2 : ℝ) ^ (-(L : ℝ)) ≤ (2 : ℝ) ^ (Real.logb 2 (acWidth prob T)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hneg
    rw [Real.rpow_logb (by norm_num) (by norm_num) hw, Real.rpow_neg (by norm_num),
      Real.rpow_natCast, ← one_div] at hrpow
    exact hrpow
  let kNat : ℕ := ⌈acBase prob T * (2 : ℝ) ^ L⌉₊
  have hk_ge : acBase prob T ≤ (kNat : ℝ) / (2 : ℝ) ^ L := by
    rw [le_div_iff₀ h2pow_pos]
    exact Nat.le_ceil _
  have hk_lt : (kNat : ℝ) / (2 : ℝ) ^ L < acBase prob T + acWidth prob T := by
    have hlt1 : (kNat : ℝ) < acBase prob T * (2 : ℝ) ^ L + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hbase_nonneg h2pow_pos.le)
    have hdiv : (kNat : ℝ) / (2 : ℝ) ^ L < acBase prob T + 1 / (2 : ℝ) ^ L := by
      rw [div_lt_iff₀ h2pow_pos]
      have hmul : (acBase prob T + 1 / (2 : ℝ) ^ L) * (2 : ℝ) ^ L =
          acBase prob T * (2 : ℝ) ^ L + 1 := by
        field_simp [h2pow_pos.ne']
      linarith
    linarith
  have hk_bound : kNat < 2 ^ L := by
    have hlt_one : (kNat : ℝ) / (2 : ℝ) ^ L < 1 := lt_of_lt_of_le hk_lt hhi_le_one
    have hlt_real : (kNat : ℝ) < ((2 ^ L : ℕ) : ℝ) := by
      have h := (div_lt_one h2pow_pos).mp hlt_one
      simpa using h
    exact_mod_cast hlt_real
  exact ⟨⟨kNat, hk_bound⟩, hk_ge, hk_lt⟩

/-! ### Instantiation to `static`, `b-adp`, `f-adp`, and backward-weighted models -/

/-- Sequential probability model corresponding to static arithmetic coding of `T`. -/
noncomputable def staticModel [DecidableEq α] (T : List α) : ℕ → List α → α → ℝ :=
  fun _ _ σ ↦ staticProb T σ

/-- Sequential probability model corresponding to general backward-weighted arithmetic coding with
weight function `g`. -/
noncomputable def backwardWeightedModel [DecidableEq α] [Fintype α] (g : ℕ → ℝ) :
    ℕ → List α → α → ℝ :=
  fun t pref σ ↦ backwardWeightedProb pref g t σ

/-- Sequential probability model corresponding to backward adaptive arithmetic coding (`b-adp`). -/
noncomputable def backwardAdaptiveModel [DecidableEq α] [Fintype α] : ℕ → List α → α → ℝ :=
  backwardWeightedModel (fun _ ↦ 1)

/-- Sequential probability model corresponding to forward adaptive arithmetic coding (`f-adp`)
parameterized by the header frequency vector `occ₀` and total length `n`. -/
noncomputable def forwardAdaptiveModel [DecidableEq α] (occ₀ : α → ℕ) (n : ℕ) :
    ℕ → List α → α → ℝ :=
  fun t pref σ ↦ ((occ₀ σ - occ pref σ : ℕ) : ℝ) / ((n - t : ℕ) : ℝ)

/-- Static arithmetic coding defines a valid sequential probability model for any nonempty `T`. -/
theorem isValidModelAlong_staticModel [DecidableEq α] [Fintype α] {T : List α} (hT : T ≠ []) :
    IsValidModelAlong (staticModel T) T := by
  intro t _
  exact ⟨fun c ↦ staticProb_nonneg T c, sum_staticProb hT⟩

/-- Static arithmetic coding interval width `acWidth` equals `staticRange T`. -/
theorem acWidth_staticModel [DecidableEq α] (T : List α) :
    acWidth (staticModel T) T = staticRange T := by
  rw [acWidth_eq_prod, staticRange_eq_prod_occ]
  apply Finset.prod_congr rfl
  intro i _
  exact staticProb_eq_occ_div T T[i]

/-- General backward-weighted coding defines a valid sequential probability model for any
nonnegative weight function `g`. -/
theorem isValidModelAlong_backwardWeightedModel [DecidableEq α] [Fintype α] (T : List α)
    {g : ℕ → ℝ} (hg : ∀ j < T.length, 0 ≤ g j) :
    IsValidModelAlong (backwardWeightedModel g) T := by
  intro t ht
  have : Nonempty α := ⟨T[t]'ht⟩
  have hlen : t ≤ (T.take t).length := by rw [List.length_take]; omega
  have hgt : ∀ j < t, 0 ≤ g j := fun j hj ↦ hg j (Nat.lt_trans hj ht)
  exact ⟨fun c ↦ (backwardWeightedProb_pos (T.take t) hgt c).le,
    sum_backwardWeightedProb (T.take t) hlen hgt⟩

/-- General backward-weighted arithmetic coding interval width `acWidth` equals
`backwardWeightedRange T g`. -/
theorem acWidth_backwardWeightedModel [DecidableEq α] [Fintype α] (T : List α) (g : ℕ → ℝ) :
    acWidth (backwardWeightedModel g) T = backwardWeightedRange T g := by
  induction T using List.reverseRecOn with
  | nil => simp [acWidth, acWidthAt]
  | append_singleton tl a ih =>
    rw [backwardWeightedRange_snoc, ← ih, acWidth, acWidth, List.length_append,
      List.length_singleton]
    have hlt : tl.length < (tl ++ [a]).length := by simp
    simp only [acWidthAt, hlt, ↓reduceDIte]
    have htake : (tl ++ [a]).take tl.length = tl := by simp
    have hwidth_eq : acWidthAt (backwardWeightedModel g) (tl ++ [a]) tl.length =
        acWidthAt (backwardWeightedModel g) tl tl.length :=
      acWidthAt_eq_of_take_eq hlt.le le_rfl (by simp)
    have hget : (tl ++ [a])[tl.length]'hlt = a := by simp
    rw [hwidth_eq, htake, hget]
    rfl

/-- Backward adaptive coding (`b-adp`) defines a valid sequential probability model for every
word `T`. -/
theorem isValidModelAlong_backwardAdaptiveModel [DecidableEq α] [Fintype α] (T : List α) :
    IsValidModelAlong (backwardAdaptiveModel (α := α)) T :=
  isValidModelAlong_backwardWeightedModel T (fun _ _ ↦ zero_le_one)

/-- Backward adaptive arithmetic coding interval width `acWidth` equals
`backwardAdaptiveRange T`. -/
theorem acWidth_backwardAdaptiveModel [DecidableEq α] [Fintype α] (T : List α) :
    acWidth (backwardAdaptiveModel (α := α)) T = backwardAdaptiveRange T := by
  rw [backwardAdaptiveModel, acWidth_backwardWeightedModel,
    backwardAdaptiveRange_eq_backwardWeightedRange_const_one]

/-- Forward adaptive coding (`f-adp`) parameterized by `occ T` and `T.length` defines a valid
sequential probability model along `T`. -/
theorem isValidModelAlong_forwardAdaptiveModel [DecidableEq α] [Fintype α] (T : List α) :
    IsValidModelAlong (forwardAdaptiveModel (occ T) T.length) T := by
  intro t ht
  have heq : ∀ c : α,
      forwardAdaptiveModel (occ T) T.length t (T.take t) c = forwardAdaptiveProb T t c := by
    intro c
    rw [forwardAdaptiveModel, forwardAdaptiveProb_eq_drop_count]
    have hsplit : occ T c = occ (T.take t) c + occ (T.drop t) c := by
      rw [← occ_append, List.take_append_drop]
    have hsub : occ T c - occ (T.take t) c = (T.drop t).count c := by
      rw [← occ_eq_count]
      omega
    rw [hsub]
  simp_rw [heq]
  exact ⟨fun c ↦ forwardAdaptiveProb_nonneg T t c, sum_forwardAdaptiveProb T ht⟩

/-- Forward adaptive arithmetic coding interval width `acWidth` equals `forwardAdaptiveRange T`. -/
theorem acWidth_forwardAdaptiveModel [DecidableEq α] (T : List α) :
    acWidth (forwardAdaptiveModel (occ T) T.length) T = forwardAdaptiveRange T := by
  rw [acWidth_eq_prod, forwardAdaptiveRange_eq_prod_drop]
  apply Finset.prod_congr rfl
  intro i _
  rw [forwardAdaptiveModel]
  have hsplit : occ T T[i] = occ (T.take i.1) T[i] + occ (T.drop i.1) T[i] := by
    rw [← occ_append, List.take_append_drop]
  have hsub : occ T T[i] - occ (T.take i.1) T[i] = (T.drop i.1).count T[i] := by
    rw [← occ_eq_count]
    omega
  rw [hsub]

end ArithmeticCodingIntervals

end Papers.arxiv_2105_10327
