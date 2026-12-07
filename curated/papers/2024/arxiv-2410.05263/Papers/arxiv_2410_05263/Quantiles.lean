module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Y. Cheung, Tucker J. Netherton,
   Laurence E. Court, Ashok Veeraraghavan, Guha Balakrishnan, "Bias-Aware Conformal Prediction
   for Metric-Based Imaging Pipelines", arXiv:2410.05263 (v2), https://arxiv.org/abs/2410.05263.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.WithBot
public import TauCeti.Probability.Process.EmpiricalMeasure
public import TauCeti.Probability.Quantile.Finite

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith

/-!
# Order Statistics and Finite-Sample Empirical Quantiles

This module defines finite-sample order statistics (`orderStat`), empirical quantiles
(`empiricalQuantile`), finite-sample adjusted miscoverage rates (`adjustedMiscoverage`), and
extended conformal prediction quantiles (`conformalQuantile` in `WithTop ℝ`) on finite families of
real numbers, and establishes their monotonicity, additive shift-equivariance, insertion-rank
equivalence, and identification with the generalized inverse cumulative distribution function of
`TauCeti.Probability.empiricalFiniteMeasure`.

## Main declarations

- `Papers.arxiv_2410_05263.orderStat`: `k`-th smallest value of a finite real tuple
  `s : Fin n → ℝ`.
- `Papers.arxiv_2410_05263.orderStat_mono`, `Papers.arxiv_2410_05263.orderStat_add_const`:
  monotonicity and additive shift-equivariance of order statistics.
- `Papers.arxiv_2410_05263.le_orderStat_init_iff_le_orderStat`: insertion-rank characterization
  comparing the test score `s (Fin.last n)` against calibration vs. pooled order statistics.
- `Papers.arxiv_2410_05263.adjustedMiscoverage`,
  `Papers.arxiv_2410_05263.conformalQuantileRank`: finite-sample adjusted miscoverage rate
  `⌊α (n + 1)⌋₊ / (n + 1)` and rank `⌈(1 - α)(n + 1)⌉₊`.
- `Papers.arxiv_2410_05263.empiricalQuantile`,
  `Papers.arxiv_2410_05263.conformalQuantile`: empirical quantile `Q_p(S)` and extended
  conformal quantile in `WithTop ℝ`.
- `Papers.arxiv_2410_05263.empiricalQuantile_eq_measure_quantile`: identification of
  `empiricalQuantile` at interior levels `p ∈ Set.Ioo 0 1` with the quantile function of
  `TauCeti.Probability.empiricalFiniteMeasure`.

## Source correspondence

From `notemplate.tex` (`arXiv:2410.05263v2`):

- Section 2 (Background: Split CP, Lemma 1) and Section 3 (Theoretical Analysis):
  `adjustedMiscoverage`, `conformalQuantileRank`, `empiricalQuantile`, `conformalQuantile`.
- Section 3 (Theoretical Analysis, translation equivariance of the empirical quantile operator):
  `orderStat_add_const`, `empiricalQuantile_add_const` (`Q_α(\hat{Y} + b) = Q_α(\hat{Y}) + b`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2410_05263

open Finset MeasureTheory ProbabilityTheory

/-! ### Order statistics on `Fin n → ℝ` -/

/-- The `j`-th order statistic (`0`-indexed) of a finite real tuple `s : Fin n → ℝ`, defined by
sorting `s` in nondecreasing order via `Tuple.sort`. -/
def orderStat {n : ℕ} (s : Fin n → ℝ) (j : Fin n) : ℝ :=
  s (Tuple.sort s j)

/-- Unfolding lemma for `orderStat`. -/
theorem orderStat_def {n : ℕ} (s : Fin n → ℝ) (j : Fin n) :
    orderStat s j = s (Tuple.sort s j) :=
  rfl

/-- Order statistics are monotone in the index `j : Fin n`. -/
theorem monotone_orderStat {n : ℕ} (s : Fin n → ℝ) : Monotone (orderStat s) :=
  Tuple.monotone_sort s

/-- When `s : Fin n → ℝ` is injective, its order statistics are strictly increasing. -/
theorem strictMono_orderStat {n : ℕ} {s : Fin n → ℝ} (hs : Function.Injective s) :
    StrictMono (orderStat s) :=
  (monotone_orderStat s).strictMono_of_injective (hs.comp (Tuple.sort s).injective)

private lemma card_filter_comp_equiv {n : ℕ} (e : Equiv.Perm (Fin n)) (p : Fin n → Prop)
    [DecidablePred p] [DecidablePred (fun i ↦ p (e i))] :
    #{i : Fin n | p (e i)} = #{i : Fin n | p i} := by
  refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_
  · intro i hi
    rw [mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, hi.2⟩
  · intro i₁ _ i₂ _ h
    exact e.injective h
  · intro i hi
    rw [mem_filter] at hi
    refine ⟨e.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply i⟩
    simpa only [Equiv.apply_symm_apply] using hi.2

/-- Rank characterization of order statistics: `orderStat s j ≤ a` holds if and only if strictly
more than `j.val` entries of `s` are at most `a`. -/
theorem orderStat_le_iff_lt_card {n : ℕ} (s : Fin n → ℝ) (j : Fin n) (a : ℝ) :
    orderStat s j ≤ a ↔ j.val < #{i : Fin n | s i ≤ a} := by
  classical
  rw [← card_filter_comp_equiv (Tuple.sort s) (fun i ↦ s i ≤ a)]
  exact (Tuple.lt_card_le_iff_apply_le_of_monotone (monotone_orderStat s)).symm

/-- Strict-below rank characterization: `orderStat s j < a` holds if and only if strictly more
than `j.val` entries of `s` are strictly less than `a`. -/
theorem orderStat_lt_iff_lt_card {n : ℕ} (s : Fin n → ℝ) (j : Fin n) (a : ℝ) :
    orderStat s j < a ↔ j.val < #{i : Fin n | s i < a} := by
  classical
  rw [← card_filter_comp_equiv (Tuple.sort s) (fun i ↦ s i < a)]
  exact (Tuple.lt_card_lt_iff_apply_lt_of_monotone (monotone_orderStat s)).symm

/-- Pointwise monotonicity of order statistics: if `s i ≤ t i` for all `i`, then
`orderStat s j ≤ orderStat t j` for every rank `j`. -/
theorem orderStat_mono {n : ℕ} {s t : Fin n → ℝ} (hst : ∀ i, s i ≤ t i) (j : Fin n) :
    orderStat s j ≤ orderStat t j := by
  classical
  rw [orderStat_le_iff_lt_card]
  have hj : j.val < #{i : Fin n | t i ≤ orderStat t j} :=
    (orderStat_le_iff_lt_card t j (orderStat t j)).1 le_rfl
  refine hj.trans_le (Finset.card_le_card fun i hi ↦ ?_)
  rw [mem_filter] at hi ⊢
  exact ⟨Finset.mem_univ _, (hst i).trans hi.2⟩

/-- Additive shift-equivariance of order statistics: shifting every coordinate by `b : ℝ` shifts
every order statistic by `b`. -/
@[simp]
theorem orderStat_add_const {n : ℕ} (s : Fin n → ℝ) (b : ℝ) (j : Fin n) :
    orderStat (fun i ↦ s i + b) j = orderStat s j + b := by
  have hmono : Monotone ((fun i ↦ s i + b) ∘ Tuple.sort s) :=
    fun i₁ i₂ hle ↦ add_le_add_left (monotone_orderStat s hle) b
  have heq := Tuple.unique_monotone (Tuple.monotone_sort (fun i ↦ s i + b)) hmono
  exact congrFun heq j

/-- Subtracting a constant shifts every order statistic by `-b`. -/
@[simp]
theorem orderStat_sub_const {n : ℕ} (s : Fin n → ℝ) (b : ℝ) (j : Fin n) :
    orderStat (fun i ↦ s i - b) j = orderStat s j - b := by
  simpa only [sub_eq_add_neg] using orderStat_add_const s (-b) j

/-- For any tuple `s : Fin n → ℝ` and index `j : Fin n`, at least `j.val + 1` entries of `s` are
at most `orderStat s j`. -/
theorem succ_le_card_le_orderStat {n : ℕ} (s : Fin n → ℝ) (j : Fin n) :
    j.val + 1 ≤ #{i : Fin n | s i ≤ orderStat s j} :=
  Nat.succ_le_of_lt ((orderStat_le_iff_lt_card s j (orderStat s j)).1 le_rfl)

/-- When `s : Fin n → ℝ` is injective (no ties), exactly `j.val + 1` entries of `s` are at most
`orderStat s j`. -/
theorem card_le_orderStat_of_injective {n : ℕ} {s : Fin n → ℝ}
    (hs : Function.Injective s) (j : Fin n) :
    #{i : Fin n | s i ≤ orderStat s j} = j.val + 1 := by
  classical
  rw [← card_filter_comp_equiv (Tuple.sort s) (fun i ↦ s i ≤ orderStat s j)]
  have hset : Finset.univ.filter (fun i : Fin n ↦ s (Tuple.sort s i) ≤ orderStat s j) =
      Finset.Iic j := by
    ext i
    simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    exact (strictMono_orderStat hs).le_iff_le
  rw [hset, Fin.card_Iic]

/-- **Insertion-rank equivalence** for split conformal prediction: for a sequence
`s : Fin (n + 1) → ℝ` and any calibration rank `j : Fin n`, the test score `s (Fin.last n)` is
at most the `j`-th calibration order statistic `orderStat (Fin.init s) j` if and only if it is
at most the `j.castSucc`-th pooled order statistic `orderStat s j.castSucc`. -/
theorem le_orderStat_init_iff_le_orderStat {n : ℕ} (s : Fin (n + 1) → ℝ) (j : Fin n) :
    s (Fin.last n) ≤ orderStat (Fin.init s) j ↔ s (Fin.last n) ≤ orderStat s j.castSucc := by
  classical
  rw [← not_lt, orderStat_lt_iff_lt_card, ← not_lt, orderStat_lt_iff_lt_card]
  have hcard : #{i : Fin n | Fin.init s i < s (Fin.last n)} =
      #{i : Fin (n + 1) | s i < s (Fin.last n)} := by
    refine Finset.card_bij (fun i _ ↦ i.castSucc) ?_ ?_ ?_
    · intro i hi
      rw [mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, hi.2⟩
    · intro i₁ _ i₂ _ h
      exact Fin.castSucc_injective n h
    · intro i hi
      cases i using Fin.lastCases with
      | last =>
        rw [mem_filter] at hi
        exact absurd hi.2 (lt_irrefl _)
      | cast k =>
        rw [mem_filter] at hi
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩, rfl⟩
  simp only [hcard, Fin.val_castSucc]

/-! ### Finite-sample miscoverage rate and empirical quantiles -/

/-- The finite-sample adjusted miscoverage rate `⌊α (n + 1)⌋₊ / (n + 1)`. -/
def adjustedMiscoverage (α : ℝ) (n : ℕ) : ℝ :=
  (⌊α * (n + 1 : ℝ)⌋₊ : ℝ) / (n + 1 : ℝ)

/-- Unfolding lemma for `adjustedMiscoverage`. -/
theorem adjustedMiscoverage_def (α : ℝ) (n : ℕ) :
    adjustedMiscoverage α n = (⌊α * (n + 1 : ℝ)⌋₊ : ℝ) / (n + 1 : ℝ) :=
  rfl

/-- The `1`-based conformal quantile rank `⌈(1 - α) (n + 1)⌉₊`. -/
def conformalQuantileRank (α : ℝ) (n : ℕ) : ℕ :=
  ⌈(1 - α) * (n + 1 : ℝ)⌉₊

/-- Unfolding lemma for `conformalQuantileRank`. -/
theorem conformalQuantileRank_def (α : ℝ) (n : ℕ) :
    conformalQuantileRank α n = ⌈(1 - α) * (n + 1 : ℝ)⌉₊ :=
  rfl

/-- For `α ∈ Set.Ioo 0 1`, the conformal quantile rank satisfies `1 ≤ conformalQuantileRank α n`
and `conformalQuantileRank α n ≤ n + 1`. -/
theorem one_le_conformalQuantileRank_and_le_succ {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (n : ℕ) :
    1 ≤ conformalQuantileRank α n ∧ conformalQuantileRank α n ≤ n + 1 := by
  have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  constructor
  · rw [conformalQuantileRank_def, Nat.one_le_iff_ne_zero]
    exact (Nat.ceil_pos.mpr (mul_pos (sub_pos.mpr h1) hn)).ne'
  · rw [conformalQuantileRank_def, Nat.ceil_le, Nat.cast_add, Nat.cast_one]
    nlinarith

/-- Whenever `1 / (n + 1 : ℝ) ≤ α` and `α < 1`, the conformal quantile rank satisfies
`1 ≤ conformalQuantileRank α n ≤ n`. -/
theorem conformalQuantileRank_mem_Icc {n : ℕ} {α : ℝ} (hlo : 1 / (n + 1 : ℝ) ≤ α) (hhi : α < 1) :
    1 ≤ conformalQuantileRank α n ∧ conformalQuantileRank α n ≤ n := by
  refine ⟨(one_le_conformalQuantileRank_and_le_succ
    (lt_of_lt_of_le (by positivity) hlo) hhi n).1, ?_⟩
  rw [conformalQuantileRank_def, Nat.ceil_le]
  have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have h1 : 1 ≤ α * (n + 1 : ℝ) := (div_le_iff₀ hn).mp hlo
  nlinarith

/-- Lower bound `(1 - α) ≤ conformalQuantileRank α n / (n + 1)`. -/
theorem one_sub_le_conformalQuantileRank_div (α : ℝ) (n : ℕ) :
    1 - α ≤ (conformalQuantileRank α n : ℝ) / (n + 1 : ℝ) := by
  have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  rw [le_div_iff₀ hn, conformalQuantileRank_def]
  exact Nat.le_ceil _

/-- Strict upper bound `conformalQuantileRank α n / (n + 1) < 1 - α + 1 / (n + 1)` for `α < 1`. -/
theorem conformalQuantileRank_div_lt {α : ℝ} (h1 : α < 1) (n : ℕ) :
    (conformalQuantileRank α n : ℝ) / (n + 1 : ℝ) < 1 - α + 1 / (n + 1 : ℝ) := by
  have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hpos : 0 < (1 - α) * (n + 1 : ℝ) := mul_pos (sub_pos.mpr h1) hn
  have hceil : (conformalQuantileRank α n : ℝ) < (1 - α) * (n + 1 : ℝ) + 1 :=
    Nat.ceil_lt_add_one hpos.le
  rw [div_lt_iff₀ hn]
  have hmul : (1 - α + 1 / (n + 1 : ℝ)) * (n + 1 : ℝ) = (1 - α) * (n + 1 : ℝ) + 1 := by
    field_simp
  linarith

/-- The empirical quantile `Q_p(s)` of a nonempty finite sample `s : Fin n → ℝ` (`0 < n`) at
probability level `p : ℝ`, defined as the `min (max ⌈p * n⌉₊ 1) n`-th order statistic. -/
def empiricalQuantile {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ) (p : ℝ) : ℝ :=
  orderStat s ⟨min (Nat.ceil (p * n) - 1) (n - 1),
    Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hn Nat.one_pos)⟩

/-- Unfolding lemma for `empiricalQuantile`. -/
theorem empiricalQuantile_def {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ) (p : ℝ) :
    empiricalQuantile hn s p =
      orderStat s ⟨min (Nat.ceil (p * n) - 1) (n - 1),
        Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hn Nat.one_pos)⟩ :=
  rfl

/-- `empiricalQuantile` is monotone in the sample values. -/
theorem empiricalQuantile_mono {n : ℕ} (hn : 0 < n) {s t : Fin n → ℝ}
    (hst : ∀ i, s i ≤ t i) (p : ℝ) :
    empiricalQuantile hn s p ≤ empiricalQuantile hn t p :=
  orderStat_mono hst _

/-- `empiricalQuantile` is monotone in the quantile level `p`. -/
theorem empiricalQuantile_level_mono {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ) {p₁ p₂ : ℝ}
    (hp : p₁ ≤ p₂) :
    empiricalQuantile hn s p₁ ≤ empiricalQuantile hn s p₂ := by
  apply monotone_orderStat s
  rw [Fin.mk_le_mk]
  have hceil : Nat.ceil (p₁ * n) ≤ Nat.ceil (p₂ * n) :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg n))
  exact min_le_min_right _ (Nat.sub_le_sub_right hceil 1)

/-- Shift-equivariance of empirical quantiles (`Q_p(\hat{Y} + b) = Q_p(\hat{Y}) + b`). -/
@[simp]
theorem empiricalQuantile_add_const {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ) (b p : ℝ) :
    empiricalQuantile hn (fun i ↦ s i + b) p = empiricalQuantile hn s p + b :=
  orderStat_add_const s b _

/-- Subtracting a constant shifts `empiricalQuantile` by `-b`. -/
@[simp]
theorem empiricalQuantile_sub_const {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ) (b p : ℝ) :
    empiricalQuantile hn (fun i ↦ s i - b) p = empiricalQuantile hn s p - b :=
  orderStat_sub_const s b _

/-- Identification of `empiricalQuantile` at interior levels `p ∈ Set.Ioo 0 1` with the quantile
function of `TauCeti.Probability.empiricalFiniteMeasure`. -/
theorem empiricalQuantile_eq_measure_quantile {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    empiricalQuantile hn s p =
      (TauCeti.Probability.empiricalFiniteMeasure s : Measure ℝ).quantile p := by
  classical
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hceil_pos : 1 ≤ Nat.ceil (p * n) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hp.1 hn_pos)).ne'
  have hceil_le : Nat.ceil (p * n) ≤ n := by
    rw [Nat.ceil_le]
    nlinarith [hp.2]
  have hmin_eq : min (Nat.ceil (p * n) - 1) (n - 1) = Nat.ceil (p * n) - 1 :=
    min_eq_left (Nat.sub_le_sub_right hceil_le 1)
  let j : Fin n :=
    ⟨Nat.ceil (p * n) - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hceil_pos Nat.one_pos) hceil_le⟩
  have hq_eq : empiricalQuantile hn s p = orderStat s j := by
    rw [empiricalQuantile_def]
    congr 1
    exact Fin.ext hmin_eq
  rw [hq_eq]
  have hmap : (TauCeti.Probability.empiricalFiniteMeasure s : Measure ℝ) =
      (TauCeti.Probability.empiricalFiniteMeasure (id : Fin n → Fin n) :
        Measure (Fin n)).map s := by
    have hm := congrArg (fun μ : FiniteMeasure ℝ ↦ (μ : Measure ℝ))
      (TauCeti.Probability.map_empiricalFiniteMeasure
        (measurable_of_finite s) (id : Fin n → Fin n))
    rw [FiniteMeasure.toMeasure_map, Function.comp_id] at hm
    exact hm.symm
  rw [hmap]
  symm
  rw [MeasureTheory.Measure.quantile_map_finite_eq_iff _ s hp]
  have hreal : ∀ (A : Set (Fin n)),
      (TauCeti.Probability.empiricalFiniteMeasure (id : Fin n → Fin n) : Measure (Fin n)).real A =
        ((Finset.univ.filter (fun i : Fin n ↦ i ∈ A)).card : ℝ) / n := by
    intro A
    rw [measureReal_def,
      TauCeti.Probability.empiricalFiniteMeasure_apply (MeasurableSet.of_discrete)]
    simp only [Fintype.card_fin, Set.indicator, Pi.one_apply, sum_boole, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, id_eq]
    ring
  rw [hreal, hreal]
  have hlt_card : #{i : Fin n | s i < orderStat s j} ≤ j.val := by
    rw [← not_lt, ← orderStat_lt_iff_lt_card]
    exact lt_irrefl _
  have hle_card : j.val + 1 ≤ #{i : Fin n | s i ≤ orderStat s j} :=
    succ_le_card_le_orderStat s j
  have hj_val : j.val + 1 = Nat.ceil (p * n) := Nat.sub_add_cancel hceil_pos
  constructor
  · rw [div_lt_iff₀ hn_pos]
    have h1 : ((Finset.univ.filter (fun i : Fin n ↦ i ∈ s ⁻¹' Set.Iio (orderStat s j))).card : ℝ) ≤
        (j.val : ℝ) := by
      exact_mod_cast hlt_card
    have h2 : (j.val : ℝ) < p * n := by
      have : (j.val : ℝ) + 1 = (Nat.ceil (p * n) : ℝ) := by exact_mod_cast hj_val
      have : (Nat.ceil (p * n) : ℝ) < p * n + 1 := Nat.ceil_lt_add_one (mul_pos hp.1 hn_pos).le
      linarith
    exact h1.trans_lt h2
  · rw [le_div_iff₀ hn_pos]
    have h1 : (Nat.ceil (p * n) : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin n ↦ i ∈ s ⁻¹' Set.Iic (orderStat s j))).card : ℝ) := by
      have : Nat.ceil (p * n) ≤ #{i : Fin n | s i ≤ orderStat s j} := hj_val ▸ hle_card
      exact_mod_cast this
    exact (Nat.le_ceil (p * n)).trans h1

/-- Extended conformal quantile in `WithTop ℝ`: returns the `conformalQuantileRank α n`-th
smallest calibration score when `1 ≤ conformalQuantileRank α n ≤ n`, and `⊤` (`+∞`) otherwise. -/
def conformalQuantile {n : ℕ} (s : Fin n → ℝ) (α : ℝ) : WithTop ℝ :=
  let k := conformalQuantileRank α n
  if hk : 1 ≤ k ∧ k ≤ n then
    (orderStat s ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk.1 Nat.one_pos) hk.2⟩ : ℝ)
  else
    ⊤

/-- Unfolding lemma for `conformalQuantile`. -/
theorem conformalQuantile_def {n : ℕ} (s : Fin n → ℝ) (α : ℝ) :
    conformalQuantile s α =
      let k := conformalQuantileRank α n
      if hk : 1 ≤ k ∧ k ≤ n then
        ((orderStat s ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk.1 Nat.one_pos) hk.2⟩ : ℝ) :
          WithTop ℝ)
      else
        ⊤ :=
  rfl

/-- When `1 / (n + 1 : ℝ) ≤ α` and `α < 1`, `conformalQuantile s α` is the finite real order
statistic at rank `conformalQuantileRank α n - 1`. -/
theorem conformalQuantile_of_mem_Ico {n : ℕ} (s : Fin n → ℝ) {α : ℝ}
    (hlo : 1 / (n + 1 : ℝ) ≤ α) (hhi : α < 1) :
    conformalQuantile s α =
      (orderStat s ⟨conformalQuantileRank α n - 1,
        Nat.lt_of_lt_of_le
          (Nat.sub_lt (conformalQuantileRank_mem_Icc hlo hhi).1 Nat.one_pos)
          (conformalQuantileRank_mem_Icc hlo hhi).2⟩ : ℝ) := by
  have hk := conformalQuantileRank_mem_Icc hlo hhi
  simp [conformalQuantile, hk]

end Papers.arxiv_2410_05263
