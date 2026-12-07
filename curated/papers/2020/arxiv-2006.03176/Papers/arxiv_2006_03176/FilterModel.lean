module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kapil Vaidya, Eric Knorr, Tim Kraska,
   Michael Mitzenmacher, "Partitioned Learned Bloom Filter", arXiv:2006.03176,
   https://arxiv.org/abs/2006.03176. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Card
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Bloom Filter Models, Score Partitions, and PLBF Objectives

This module formalizes the foundational data structures and optimization objectives of
Vaidya, Knorr, Kraska, and Mitzenmacher, *Partitioned Learned Bloom Filters*
(`arXiv:2006.03176`, Sections 2.1–2.2 and 3.1–3.2):

- Standard Bloom filters (`StandardBloomFilter`), zero-false-negative correctness, exact
  single-bit zero probability `(1 - 1/m)^(k n)` under uniform independent hashes, the
  asymptotic false-positive-rate formula (Eq. `eq:bf`, `main.tex:210`), and the optimal
  standard Bloom filter space constant `c = log₂ e` (`main.tex:214, 323, 844`).
- Score-space partitions (`ScorePartition`) and Partitioned Learned Bloom Filters
  (`PartitionedLearnedBloomFilter`) with zero false negatives and exact overall false
  positive rate law of total probability (Eq. `eq:cons_1`, `main.tex:295`).
- The PLBF backup-filter space, total space, feasibility predicates for the general and
  relaxed problems (Eq. `eq:general`–`eq:relaxed`, `main.tex:280–346`), and base-2 discrete
  Kullback–Leibler divergence (`klDivBits`), bridged directly to Mathlib's canonical
  `InformationTheory.klDiv` via `TauCeti.klDiv_eq_ofReal_sum_log_singleton`.

## Main definitions

- `StandardBloomFilter`: a bit array of length `m` with `k` hash functions.
- `standardBloomAsymptoticFPR`, `standardBloomOptimalConst`: Eq. `eq:bf` and `log₂ e`.
- `ScorePartition`, `PartitionedLearnedBloomFilter`: `k`-region score partition and PLBF.
- `backupSpace`, `totalSpace`, `overallFPR`, `klDivBits`: PLBF optimization objectives.
- `IsRelaxedFeasible`, `IsGeneralFeasible`: feasibility predicates for Eqs. `eq:relaxed`
  and `eq:cons_1`–`eq:cons_2`.

## Main results

- `StandardBloomFilter.query_build_of_mem`: standard Bloom filters have zero false negatives.
- `card_hashAssignments_bit_zero`: exact count `(m - 1)^(k * n)` of hash assignments leaving
  a given bit unset, yielding `(1 - 1/m)^(k * n)`.
- `tendsto_standardBloomAsymptoticFPR`: `(1 - (1 - 1/(ρ n))^(k n))^k → (1 - exp(-k/ρ))^k`.
- `standardBloom_optimal_bits_per_key`: at `k = ρ log 2`, the asymptotic space per key is
  `log₂(e) * log₂(1/F)`.
- `PartitionedLearnedBloomFilter.query_of_mem`, `PartitionedLearnedBloomFilter.weightedFPR_eq`:
  zero false negatives and exact overall false positive rate `∑ i, h i * f i`.
- `klDivBits_eq_klDiv_toReal_div_log_two`: exact bridge to `InformationTheory.klDiv`.
- `klDivBits_nonneg`, `klDivBits_eq_zero_iff`: Gibbs' inequality in bits.
-/

public section

namespace Papers.arxiv_2006_03176

open Filter Topology MeasureTheory InformationTheory
open scoped BigOperators ENNReal

/-! ### Standard Bloom Filters (Section 2.1, Eq. `eq:bf`) -/

/-- A standard Bloom filter with an `m`-bit array and `k` hash functions (`main.tex:202–206`). -/
@[ext]
structure StandardBloomFilter (α : Type*) (m k : ℕ) where
  /-- The `m`-bit array of the Bloom filter. -/
  bits : Fin m → Bool
  /-- The `k` hash functions mapping keys into `{0, ..., m - 1}`. -/
  hashes : Fin k → α → Fin m

namespace StandardBloomFilter

/-- Build a standard Bloom filter from a finite key set `S` by setting bits `hashes i x` to `true`
for all `x ∈ S` and `i : Fin k` (`main.tex:204`). -/
def build {α : Type*} (S : Finset α) {m k : ℕ} (hashes : Fin k → α → Fin m) :
    StandardBloomFilter α m k where
  bits j := decide (∃ x ∈ S, ∃ i, hashes i x = j)
  hashes := hashes

/-- Membership query on a standard Bloom filter: returns `true` iff every hashed bit is `true`
(`main.tex:206`). -/
def query {α : Type*} {m k : ℕ} (bf : StandardBloomFilter α m k) (y : α) : Bool :=
  decide (∀ i : Fin k, bf.bits (bf.hashes i y) = true)

/-- Standard Bloom filters have zero false negatives: every inserted key `y ∈ S` is accepted
(`main.tex:206`). -/
theorem query_build_of_mem {α : Type*} {S : Finset α} {m k : ℕ}
    (hashes : Fin k → α → Fin m) {y : α} (hy : y ∈ S) :
    (build S hashes).query y = true := by
  simp only [query, build, decide_eq_true_eq]
  intro i
  exact ⟨y, hy, i, rfl⟩

/-- A standard Bloom filter rejects a query `y` whenever some hash position `hashes i y` was not
set by any inserted key `x ∈ S`. -/
theorem query_build_eq_false_of_exists {α : Type*} {S : Finset α} {m k : ℕ}
    (hashes : Fin k → α → Fin m) {y : α}
    (hmiss : ∃ i : Fin k, ∀ x ∈ S, ∀ j : Fin k, hashes j x ≠ hashes i y) :
    (build S hashes).query y = false := by
  simp only [query, build, decide_eq_false_iff_not, not_forall, decide_eq_true_eq, not_exists,
    not_and]
  exact hmiss

end StandardBloomFilter

/-- Exact count of hash-value assignments `(Fin n → Fin k → Fin m)` under which a fixed bit `j`
remains unset (all `k * n` hashes avoid `j`), giving `(m - 1)^(k * n)` (`main.tex:204–210`). -/
theorem card_hashAssignments_bit_zero (m k n : ℕ) (j : Fin m) :
    (Finset.univ.filter (fun H : Fin n → Fin k → Fin m ↦ ∀ x i, H x i ≠ j)).card =
      (m - 1) ^ (k * n) := by
  let e : {H : Fin n → Fin k → Fin m // ∀ x i, H x i ≠ j} ≃
      (Fin n × Fin k → {r : Fin m // r ≠ j}) :=
    { toFun := fun H p ↦ ⟨H.1 p.1 p.2, H.2 p.1 p.2⟩
      invFun := fun f ↦ ⟨fun x i ↦ (f (x, i)).1, fun x i ↦ (f (x, i)).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard : (Finset.univ.filter (fun H : Fin n → Fin k → Fin m ↦ ∀ x i, H x i ≠ j)).card =
      Fintype.card {H : Fin n → Fin k → Fin m // ∀ x i, H x i ≠ j} := by
    rw [Fintype.card_subtype]
  rw [hcard, Fintype.card_congr e, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique,
    Nat.mul_comm n k]

/-- Exact probability that a fixed bit remains `0` after inserting `n` keys with `k` uniform
independent hash functions into an `m`-bit array is `(1 - 1/m)^(k * n)` (`main.tex:210`). -/
theorem prob_bit_zero_eq (m k n : ℕ) (hm : 0 < m) (j : Fin m) :
    ((Finset.univ.filter (fun H : Fin n → Fin k → Fin m ↦ ∀ x i, H x i ≠ j)).card : ℝ) /
      (Fintype.card (Fin n → Fin k → Fin m) : ℝ) = (1 - (m : ℝ)⁻¹) ^ (k * n) := by
  rw [card_hashAssignments_bit_zero m k n j]
  have htot : Fintype.card (Fin n → Fin k → Fin m) = m ^ (k * n) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul]
  rw [htot, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (Nat.succ_le_of_lt hm), Nat.cast_one,
    ← div_pow]
  congr 1
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  field_simp

/-- Asymptotic false positive rate formula for a standard Bloom filter of `m` bits, `k` hash
functions, and `n` keys (Eq. `eq:bf`, `main.tex:210`). -/
noncomputable def standardBloomAsymptoticFPR (m : ℝ) (k n : ℕ) : ℝ :=
  (1 - (1 - m⁻¹) ^ (k * n)) ^ k

/-- As `n → ∞` with fixed bits-per-key ratio `ρ = m / n > 0` and `k` hash functions, the
asymptotic Bloom filter FPR converges to `(1 - exp(-k / ρ))^k` (`main.tex:207–214`). -/
theorem tendsto_standardBloomAsymptoticFPR (ρ : ℝ) (hρ : 0 < ρ) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ standardBloomAsymptoticFPR (ρ * n) k n) atTop
      (𝓝 ((1 - Real.exp (-(k : ℝ) / ρ)) ^ k)) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 + (-ρ⁻¹) / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-ρ⁻¹))) :=
    Real.tendsto_one_add_div_pow_exp (-ρ⁻¹)
  have h2 : Tendsto (fun n : ℕ ↦ ((1 + (-ρ⁻¹) / (n : ℝ)) ^ n) ^ k) atTop
      (𝓝 ((Real.exp (-ρ⁻¹)) ^ k)) :=
    (continuous_pow k).continuousAt.tendsto.comp h1
  have h3 : Tendsto (fun n : ℕ ↦ (1 - ((1 + (-ρ⁻¹) / (n : ℝ)) ^ n) ^ k) ^ k) atTop
      (𝓝 ((1 - (Real.exp (-ρ⁻¹)) ^ k) ^ k)) :=
    ((continuous_const.sub continuous_id).pow k).continuousAt.tendsto.comp h2
  have hexp : (Real.exp (-ρ⁻¹)) ^ k = Real.exp (-(k : ℝ) / ρ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp] at h3
  refine h3.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  unfold standardBloomAsymptoticFPR
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hρ0 : ρ ≠ 0 := ne_of_gt hρ
  congr 2
  rw [Nat.mul_comm k n, pow_mul]
  congr 1
  field_simp
  ring

/-- The standard Bloom filter space-overhead constant `c = log₂(e) ≈ 1.44` relative to the
information-theoretic lower bound `|S| log₂(1/F)` (`main.tex:214, 323, 844`). -/
noncomputable def standardBloomOptimalConst : ℝ :=
  Real.logb 2 (Real.exp 1)

/-- `standardBloomOptimalConst = (Real.log 2)⁻¹`. -/
theorem standardBloomOptimalConst_eq_inv_log_two :
    standardBloomOptimalConst = (Real.log 2)⁻¹ := by
  rw [standardBloomOptimalConst, Real.logb, Real.log_exp, one_div]

/-- The standard Bloom filter constant satisfies `1 < log₂(e)` (`main.tex:214, 868`). -/
theorem one_lt_standardBloomOptimalConst : 1 < standardBloomOptimalConst := by
  rw [standardBloomOptimalConst, Real.lt_logb_iff_rpow_lt (by norm_num) (Real.exp_pos 1),
    Real.rpow_one]
  exact Real.exp_one_gt_two

/-- At the optimal hash count `k = ρ ln 2`, the asymptotic standard Bloom filter FPR
`F = (1 - exp(-k / ρ))^k` satisfies `ρ = log₂(e) * log₂(1 / F)` (`main.tex:214`). -/
theorem standardBloom_optimal_bits_per_key {ρ : ℝ} (hρ : 0 < ρ) :
    let k : ℝ := ρ * Real.log 2
    let F : ℝ := (1 - Real.exp (-k / ρ)) ^ k
    ρ = standardBloomOptimalConst * Real.logb 2 (1 / F) := by
  intro k F
  have hρ0 : ρ ≠ 0 := ne_of_gt hρ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbase : 1 - Real.exp (-k / ρ) = (2 : ℝ)⁻¹ := by
    have hk : -k / ρ = -Real.log 2 := by
      dsimp only [k]
      field_simp
    rw [hk, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hF : F = (2 : ℝ) ^ (-k) := by
    dsimp only [F]
    rw [hbase, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
  have hlogbF : Real.logb 2 (1 / F) = k := by
    rw [hF, one_div, ← Real.rpow_neg (by norm_num), neg_neg, Real.logb_rpow (by norm_num)
      (by norm_num)]
  rw [hlogbF, standardBloomOptimalConst_eq_inv_log_two]
  dsimp only [k]
  field_simp

/-! ### Score Partitions and Partitioned Learned Bloom Filters (Sections 3.1–3.2) -/

/-- A partition of the normalized score interval `[0, 1]` into `k ≥ 1` regions by monotone
thresholds `0 = t_0 ≤ t_1 ≤ ... ≤ t_k = 1` (Eq. `eq:cons_3`, `main.tex:278, 317`). -/
@[ext]
structure ScorePartition (k : ℕ) where
  /-- Positivity of the number of regions. -/
  pos : 0 < k
  /-- Monotone threshold boundaries `t_0, ..., t_k`. -/
  t : Fin (k + 1) → ℝ
  /-- Left endpoint `t_0 = 0`. -/
  t_zero : t 0 = 0
  /-- Right endpoint `t_k = 1`. -/
  t_last : t (Fin.last k) = 1
  /-- Thresholds are nondecreasing. -/
  mono : Monotone t

namespace ScorePartition

/-- Every threshold lies in `[0, 1]`. -/
theorem t_mem_Icc {k : ℕ} (P : ScorePartition k) (i : Fin (k + 1)) :
    0 ≤ P.t i ∧ P.t i ≤ 1 := by
  constructor
  · rw [← P.t_zero]
    exact P.mono (Fin.zero_le i)
  · rw [← P.t_last]
    exact P.mono (Fin.le_last i)

/-- Assign a score `s : ℝ` to its region index `i : Fin k` in `P`: the least `i` with
`s ≤ P.t i.succ` (or the last region if `1 < s`). For `s ∈ [0, 1]`, region `0` is `[t_0, t_1]`
and region `i > 0` is `(t_i, t_{i+1}]` (`main.tex:278`). -/
noncomputable def regionOf {k : ℕ} (P : ScorePartition k) (s : ℝ) : Fin k := by
  classical
  exact if h : (Finset.univ.filter fun i : Fin k ↦ s ≤ P.t i.succ).Nonempty then
    (Finset.univ.filter fun i : Fin k ↦ s ≤ P.t i.succ).min' h
  else
    ⟨k - 1, Nat.sub_lt P.pos Nat.one_pos⟩

/-- For any score `s ≤ 1`, its assigned region `i = P.regionOf s` satisfies `s ≤ P.t i.succ`. -/
theorem le_t_succ_regionOf {k : ℕ} (P : ScorePartition k) {s : ℝ} (hs : s ≤ 1) :
    s ≤ P.t (P.regionOf s).succ := by
  classical
  have hpos : 0 < k := P.pos
  have hne : (Finset.univ.filter fun i : Fin k ↦ s ≤ P.t i.succ).Nonempty := by
    refine ⟨⟨k - 1, Nat.sub_lt hpos Nat.one_pos⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlast : (⟨k - 1, Nat.sub_lt hpos Nat.one_pos⟩ : Fin k).succ = Fin.last k := by
      ext
      simp only [Fin.val_succ, Fin.val_last]
      omega
    rw [hlast, P.t_last]
    exact hs
  simp only [regionOf, hne, ↓reduceDIte]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

/-- For any score `s ≥ 0` with `s ≤ 1`, its assigned region `i = P.regionOf s` satisfies
`P.t i.castSucc ≤ s`, with strict inequality when `0 < i.val`. -/
theorem t_castSucc_le_of_regionOf {k : ℕ} (P : ScorePartition k) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    P.t (P.regionOf s).castSucc ≤ s := by
  classical
  have hpos : 0 < k := P.pos
  have hne : (Finset.univ.filter fun i : Fin k ↦ s ≤ P.t i.succ).Nonempty := by
    refine ⟨⟨k - 1, Nat.sub_lt hpos Nat.one_pos⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlast : (⟨k - 1, Nat.sub_lt hpos Nat.one_pos⟩ : Fin k).succ = Fin.last k := by
      ext
      simp only [Fin.val_succ, Fin.val_last]
      omega
    rw [hlast, P.t_last]
    exact hs1
  set i := P.regionOf s
  by_cases hi0 : i.val = 0
  · have : i.castSucc = 0 := by ext; exact hi0
    rw [this, P.t_zero]
    exact hs0
  · let j : Fin k := ⟨i.val - 1, by omega⟩
    have hjlt : j < i := by
      change i.val - 1 < i.val
      omega
    have hjnot : j ∉ Finset.univ.filter (fun r : Fin k ↦ s ≤ P.t r.succ) := by
      intro hmem
      have hmin : i ≤ j := by
        dsimp only [i, regionOf]
        simp only [hne, ↓reduceDIte]
        exact Finset.min'_le _ j hmem
      exact not_lt_of_ge hmin hjlt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hjnot
    have hjsucc : j.succ = i.castSucc := by
      ext
      simp only [Fin.val_succ, Fin.val_castSucc, j]
      omega
    rw [← hjsucc]
    exact le_of_lt hjnot

/-- Region probability mass `F(t_i) - F(t_{i-1})` induced by a cumulative distribution function
`F : ℝ → ℝ` on partition `P` (`main.tex:284, 295, 364`). -/
def regionMass {k : ℕ} (F : ℝ → ℝ) (P : ScorePartition k) (i : Fin k) : ℝ :=
  F (P.t i.succ) - F (P.t i.castSucc)

/-- Region masses induced by a monotone CDF are nonnegative. -/
theorem regionMass_nonneg {k : ℕ} {F : ℝ → ℝ} (hF : Monotone F) (P : ScorePartition k)
    (i : Fin k) : 0 ≤ P.regionMass F i := by
  unfold regionMass
  have hle : P.t i.castSucc ≤ P.t i.succ := P.mono (Fin.castSucc_le_succ i)
  linarith [hF hle]

private theorem sum_fin_telescope :
    ∀ {k : ℕ} (u : Fin (k + 1) → ℝ),
      ∑ i : Fin k, (u i.succ - u i.castSucc) = u (Fin.last k) - u 0
  | 0, u => by simp
  | k + 1, u => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_fin_telescope (fun j : Fin (k + 1) ↦ u j.castSucc)
    have hstep : ∑ i : Fin k, (u i.castSucc.succ - u i.castSucc.castSucc) =
        u (Fin.last k).castSucc - u 0 := ih
    have hlast : (Fin.last k).succ = Fin.last (k + 1) := rfl
    rw [show (∑ i : Fin k, (u i.castSucc.succ - u i.castSucc.castSucc)) =
        u (Fin.last k).castSucc - u 0 from hstep, hlast]
    ring

/-- Region masses telescope to `F(1) - F(0)`. In particular, when `F(0) = 0` and `F(1) = 1`,
they sum to `1` (`main.tex:594`). -/
theorem sum_regionMass {k : ℕ} (F : ℝ → ℝ) (P : ScorePartition k) :
    ∑ i : Fin k, P.regionMass F i = F 1 - F 0 := by
  unfold regionMass
  rw [sum_fin_telescope (fun j : Fin (k + 1) ↦ F (P.t j)), P.t_last, P.t_zero]

/-- For a normalized CDF with `F(0) = 0` and `F(1) = 1`, the region masses form a discrete
probability distribution summing to `1`. -/
theorem sum_regionMass_eq_one {k : ℕ} {F : ℝ → ℝ} (h0 : F 0 = 0) (h1 : F 1 = 1)
    (P : ScorePartition k) : ∑ i : Fin k, P.regionMass F i = 1 := by
  rw [P.sum_regionMass, h1, h0, sub_zero]

end ScorePartition

/-- A Partitioned Learned Bloom Filter (PLBF) with `k` score regions: a learned model assigns
scores `score : α → ℝ`, `partition` maps each score to a region `i : Fin k`, and `backup i` is
the backup Bloom filter used in region `i` (Section 3.1, `main.tex:254–265`). -/
@[ext]
structure PartitionedLearnedBloomFilter (α : Type*) (k : ℕ) where
  /-- Learned scoring function `s : α → ℝ`. -/
  score : α → ℝ
  /-- Score-space partition into `k` regions. -/
  partition : ScorePartition k
  /-- Per-region backup Bloom filter query predicate (`fun _ ↦ true` corresponds to `f_i = 1`). -/
  backup : Fin k → α → Bool

namespace PartitionedLearnedBloomFilter

/-- Query an element `x` in a PLBF by routing it to the backup filter of its score region
(`main.tex:254–258`). -/
noncomputable def query {α : Type*} {k : ℕ} (bf : PartitionedLearnedBloomFilter α k) (x : α) :
    Bool :=
  bf.backup (bf.partition.regionOf (bf.score x)) x

/-- Evaluation formula for `PartitionedLearnedBloomFilter.query`. -/
theorem query_eq {α : Type*} {k : ℕ} (bf : PartitionedLearnedBloomFilter α k) (x : α) :
    bf.query x = bf.backup (bf.partition.regionOf (bf.score x)) x := by rfl

/-- A PLBF has zero false negatives whenever every backup filter accepts all keys falling in its
region (`main.tex:148, 254`). -/
theorem query_of_mem {α : Type*} {k : ℕ} (bf : PartitionedLearnedBloomFilter α k)
    {S : Set α} (hbak : ∀ x ∈ S, bf.backup (bf.partition.regionOf (bf.score x)) x = true)
    {x : α} (hx : x ∈ S) : bf.query x = true :=
  hbak x hx

/-- Law of total probability for the overall false positive rate of a PLBF over a finite weighted
non-key query set `Q`: if region `i` has non-key probability mass `h i` and conditional false
positive rate `f i`, then the overall false positive rate equals `∑ i, h i * f i`
(Eq. `eq:cons_1`, `main.tex:295, 325`). -/
theorem weightedFPR_eq {α : Type*} {k : ℕ}
    (bf : PartitionedLearnedBloomFilter α k) (Q : Finset α) (w : α → ℝ)
    (h f : Fin k → ℝ)
    (hreg : ∀ i : Fin k,
      ∑ x ∈ Q with bf.partition.regionOf (bf.score x) = i,
        (if bf.backup i x = true then w x else 0) = h i * f i) :
    ∑ x ∈ Q, (if bf.query x = true then w x else 0) = ∑ i : Fin k, h i * f i := by
  classical
  have hpart := Finset.sum_fiberwise_of_maps_to (s := Q) (t := (Finset.univ : Finset (Fin k)))
    (g := fun x ↦ bf.partition.regionOf (bf.score x))
    (f := fun x ↦ if bf.query x = true then w x else 0) (fun _ _ ↦ Finset.mem_univ _)
  rw [← hpart]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hreg i]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hri : bf.partition.regionOf (bf.score x) = i := (Finset.mem_filter.mp hx).2
  simp only [query, hri]

end PartitionedLearnedBloomFilter

/-! ### PLBF Optimization Objectives and KL Divergence (Sections 3.2–3.3.1) -/

/-- Overall false positive rate `∑_{i=1}^k h_i f_i` across `k` regions
(Eq. `eq:cons_1`, `main.tex:295`). -/
def overallFPR {k : ℕ} (h f : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, h i * f i

/-- Sum formula for `overallFPR`. -/
theorem overallFPR_eq_sum {k : ℕ} (h f : Fin k → ℝ) :
    overallFPR h f = ∑ i : Fin k, h i * f i := by rfl

/-- Total backup Bloom filter bit budget `∑_{i=1}^k |S| · g_i · c · log₂(1 / f_i)`
(Eq. `eq:general`, `main.tex:284`). -/
noncomputable def backupSpace {k : ℕ} (S_size c : ℝ) (g f : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, S_size * g i * (c * Real.logb 2 (1 / f i))

/-- Sum formula for `backupSpace`. -/
theorem backupSpace_eq_sum {k : ℕ} (S_size c : ℝ) (g f : Fin k → ℝ) :
    backupSpace S_size c g f = ∑ i : Fin k, S_size * g i * (c * Real.logb 2 (1 / f i)) := by rfl

/-- Total PLBF space including the learned model size (Eq. `eq:general`, `main.tex:284`). -/
noncomputable def totalSpace {k : ℕ} (S_size c modelSize : ℝ) (g f : Fin k → ℝ) : ℝ :=
  backupSpace S_size c g f + modelSize

/-- Decomposition of `totalSpace` into backup-filter space plus learned model size. -/
theorem totalSpace_eq_add {k : ℕ} (S_size c modelSize : ℝ) (g f : Fin k → ℝ) :
    totalSpace S_size c modelSize g f = backupSpace S_size c g f + modelSize := by rfl

/-- Space of a single baseline Bloom filter without a learned model: `c · |S| · log₂(1 / F)`
(`main.tex:392`). -/
noncomputable def baselineBloomSpace (S_size c F : ℝ) : ℝ :=
  c * S_size * Real.logb 2 (1 / F)

/-- Explicit formula for `baselineBloomSpace`. -/
theorem baselineBloomSpace_eq_mul (S_size c F : ℝ) :
    baselineBloomSpace S_size c F = c * S_size * Real.logb 2 (1 / F) := by rfl

/-- Base-2 discrete Kullback–Leibler divergence `D_KL(ĝ, ĥ) = ∑_i g_i log₂(g_i / h_i)`
between region key and non-key distributions (Eq. `eq:div`, `main.tex:373, 413`). -/
noncomputable def klDivBits {k : ℕ} (g h : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, g i * Real.logb 2 (g i / h i)

/-- Sum formula for `klDivBits`. -/
theorem klDivBits_eq_sum {k : ℕ} (g h : Fin k → ℝ) :
    klDivBits g h = ∑ i : Fin k, g i * Real.logb 2 (g i / h i) := by rfl

/-- Feasibility for the relaxed optimization problem (Eq. `eq:relaxed`, `main.tex:339–346`):
strictly positive per-region false positive rates meeting the overall target `F`. -/
structure IsRelaxedFeasible {k : ℕ} (h : Fin k → ℝ) (F : ℝ) (f : Fin k → ℝ) : Prop where
  /-- Every region false positive rate is strictly positive. -/
  pos : ∀ i, 0 < f i
  /-- Weighted overall false positive rate does not exceed `F`. -/
  fpr_le : overallFPR h f ≤ F

/-- Feasibility for the general optimization problem (Eqs. `eq:cons_1`–`eq:cons_2`,
`main.tex:295, 307`): per-region false positive rates in `(0, 1]` meeting the overall target `F`. -/
structure IsGeneralFeasible {k : ℕ} (h : Fin k → ℝ) (F : ℝ) (f : Fin k → ℝ) : Prop where
  /-- Every region false positive rate is strictly positive. -/
  pos : ∀ i, 0 < f i
  /-- Every region false positive rate is at most `1`. -/
  le_one : ∀ i, f i ≤ 1
  /-- Weighted overall false positive rate does not exceed `F`. -/
  fpr_le : overallFPR h f ≤ F

/-- Every general-feasible FPR vector is relaxed-feasible. -/
theorem IsGeneralFeasible.toRelaxed {k : ℕ} {h f : Fin k → ℝ} {F : ℝ}
    (hf : IsGeneralFeasible h F f) : IsRelaxedFeasible h F f :=
  ⟨hf.pos, hf.fpr_le⟩

/-- Scaling property of `backupSpace`: factoring out `S_size * c`. -/
theorem backupSpace_eq_mul_sum {k : ℕ} (S_size c : ℝ) (g f : Fin k → ℝ) :
    backupSpace S_size c g f = S_size * c * ∑ i : Fin k, g i * Real.logb 2 (1 / f i) := by
  unfold backupSpace
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- `backupSpace` expressed in terms of natural logarithms `Real.log`. -/
theorem backupSpace_eq_mul_sum_log {k : ℕ} (S_size c : ℝ) (g f : Fin k → ℝ) :
    backupSpace S_size c g f =
      (S_size * c / Real.log 2) * ∑ i : Fin k, g i * Real.log (1 / f i) := by
  rw [backupSpace_eq_mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.logb]
  ring

/-- `backupSpace` is nonnegative when `S_size ≥ 0`, `c ≥ 0`, `g_i ≥ 0`, and `0 < f_i ≤ 1`. -/
theorem backupSpace_nonneg {k : ℕ} {S_size c : ℝ} {g f : Fin k → ℝ}
    (hS : 0 ≤ S_size) (hc : 0 ≤ c) (hg : ∀ i, 0 ≤ g i)
    (hf0 : ∀ i, 0 < f i) (hf1 : ∀ i, f i ≤ 1) :
    0 ≤ backupSpace S_size c g f := by
  unfold backupSpace
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have h1 : 1 ≤ 1 / f i := (one_le_div (hf0 i)).mpr (hf1 i)
  have hlog : 0 ≤ Real.logb 2 (1 / f i) := Real.logb_nonneg (by norm_num) h1
  have hmul : 0 ≤ S_size * g i := mul_nonneg hS (hg i)
  have hmul2 : 0 ≤ c * Real.logb 2 (1 / f i) := mul_nonneg hc hlog
  exact mul_nonneg hmul hmul2

/-- Discrete finite measure on `Fin k` assigning mass `ENNReal.ofReal (w i)` to each atom `i`. -/
noncomputable def discreteMeasure {k : ℕ} (w : Fin k → ℝ) : Measure (Fin k) :=
  ∑ i : Fin k, ENNReal.ofReal (w i) • Measure.dirac i

private theorem measure_finset_sum_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty, FunLike.coe_zero, Pi.zero_apply]
  · intro a t ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]

private theorem discreteMeasure_singleton {k : ℕ} (w : Fin k → ℝ) (i : Fin k) :
    discreteMeasure w {i} = ENNReal.ofReal (w i) := by
  unfold discreteMeasure
  rw [measure_finset_sum_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton i)]
  rw [Finset.sum_eq_single i]
  · simp only [Set.indicator_of_mem (Set.mem_singleton i), Pi.one_apply, mul_one]
  · intro j _ hji
    have hnot : j ∉ ({i} : Set (Fin k)) := hji
    simp only [Set.indicator_of_notMem hnot, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private theorem discreteMeasure_real_singleton {k : ℕ} {w : Fin k → ℝ}
    (hw : ∀ i, 0 ≤ w i) (i : Fin k) :
    (discreteMeasure w).real {i} = w i := by
  rw [Measure.real, discreteMeasure_singleton, ENNReal.toReal_ofReal (hw i)]

private theorem discreteMeasure_real_univ {k : ℕ} {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (discreteMeasure w).real Set.univ = ∑ i : Fin k, w i := by
  unfold discreteMeasure
  rw [Measure.real, measure_finset_sum_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (hw i)

private theorem discreteMeasure_isFiniteMeasure {k : ℕ} (w : Fin k → ℝ) :
    IsFiniteMeasure (discreteMeasure w) := by
  refine ⟨?_⟩
  unfold discreteMeasure
  rw [measure_finset_sum_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

/-- Bridge between the paper's base-2 discrete KL divergence `klDivBits` and Mathlib's canonical
measure-theoretic `InformationTheory.klDiv`, via `TauCeti.klDiv_eq_ofReal_sum_log_singleton`. -/
theorem klDivBits_eq_klDiv_toReal_div_log_two {k : ℕ} {g h : Fin k → ℝ}
    (hg0 : ∀ i, 0 ≤ g i) (hh0 : ∀ i, 0 < h i)
    (hsumg : ∑ i : Fin k, g i = 1) (hsumh : ∑ i : Fin k, h i = 1) :
    klDivBits g h = (klDiv (discreteMeasure g) (discreteMeasure h)).toReal / Real.log 2 := by
  have : IsFiniteMeasure (discreteMeasure g) := discreteMeasure_isFiniteMeasure g
  have : IsFiniteMeasure (discreteMeasure h) := discreteMeasure_isFiniteMeasure h
  have hhne : ∀ i : Fin k, discreteMeasure h {i} ≠ 0 := by
    intro i
    rw [discreteMeasure_singleton]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (hh0 i))
  have hkl := TauCeti.klDiv_eq_ofReal_sum_log_singleton (μ := discreteMeasure g)
    (ν := discreteMeasure h) hhne
  have hreal_g : ∀ i, (discreteMeasure g).real {i} = g i := discreteMeasure_real_singleton hg0
  have hreal_h : ∀ i, (discreteMeasure h).real {i} = h i :=
    discreteMeasure_real_singleton (fun i ↦ le_of_lt (hh0 i))
  have huniv_g : (discreteMeasure g).real Set.univ = 1 := by
    rw [discreteMeasure_real_univ hg0, hsumg]
  have huniv_h : (discreteMeasure h).real Set.univ = 1 := by
    rw [discreteMeasure_real_univ (fun i ↦ le_of_lt (hh0 i)), hsumh]
  have hnonneg : 0 ≤ ∑ i : Fin k, g i * Real.log (g i / h i) := by
    have h1 : ∀ i : Fin k, g i - h i ≤ g i * Real.log (g i / h i) := by
      intro i
      by_cases hgi : g i = 0
      · rw [hgi, zero_mul, zero_sub]
        linarith [hh0 i]
      · have hgpos : 0 < g i := lt_of_le_of_ne (hg0 i) (Ne.symm hgi)
        have hpos : 0 < h i / g i := div_pos (hh0 i) hgpos
        have hle := Real.log_le_sub_one_of_pos hpos
        have hneg : Real.log (h i / g i) = -Real.log (g i / h i) := by
          rw [Real.log_div (ne_of_gt (hh0 i)) (ne_of_gt hgpos),
            Real.log_div (ne_of_gt hgpos) (ne_of_gt (hh0 i))]
          ring
        rw [hneg] at hle
        have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hgpos)
        have hcancel : g i * (h i / g i - 1) = h i - g i := by
          field_simp [ne_of_gt hgpos]
        rw [hcancel] at hmul
        linarith
    calc
      0 = ∑ i : Fin k, (g i - h i) := by
        rw [Finset.sum_sub_distrib, hsumg, hsumh, sub_self]
      _ ≤ ∑ i : Fin k, g i * Real.log (g i / h i) := Finset.sum_le_sum fun i _ ↦ h1 i
  rw [hkl]
  have hsum_eq :
      (∑ x : Fin k, (discreteMeasure g).real {x} *
        Real.log ((discreteMeasure g).real {x} / (discreteMeasure h).real {x})) +
        (discreteMeasure h).real Set.univ - (discreteMeasure g).real Set.univ =
      ∑ i : Fin k, g i * Real.log (g i / h i) := by
    rw [huniv_h, huniv_g, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [hreal_g i, hreal_h i]
  rw [hsum_eq, ENNReal.toReal_ofReal hnonneg]
  unfold klDivBits
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.logb]
  ring

/-- Gibbs' inequality in bits: `0 ≤ klDivBits g h` for discrete probability distributions
`g, h` with full-support `h` (`main.tex:373–403`). -/
theorem klDivBits_nonneg {k : ℕ} {g h : Fin k → ℝ}
    (hg0 : ∀ i, 0 ≤ g i) (hh0 : ∀ i, 0 < h i)
    (hsumg : ∑ i : Fin k, g i = 1) (hsumh : ∑ i : Fin k, h i = 1) :
    0 ≤ klDivBits g h := by
  rw [klDivBits_eq_klDiv_toReal_div_log_two hg0 hh0 hsumg hsumh]
  exact div_nonneg ENNReal.toReal_nonneg (le_of_lt (Real.log_pos (by norm_num)))

/-- Equality in Gibbs' inequality: `klDivBits g h = 0 ↔ g = h`. -/
theorem klDivBits_eq_zero_iff {k : ℕ} {g h : Fin k → ℝ}
    (hg0 : ∀ i, 0 ≤ g i) (hh0 : ∀ i, 0 < h i)
    (hsumg : ∑ i : Fin k, g i = 1) (hsumh : ∑ i : Fin k, h i = 1) :
    klDivBits g h = 0 ↔ g = h := by
  constructor
  · intro hzero
    have : IsFiniteMeasure (discreteMeasure g) := discreteMeasure_isFiniteMeasure g
    have : IsFiniteMeasure (discreteMeasure h) := discreteMeasure_isFiniteMeasure h
    have hhne : ∀ i : Fin k, discreteMeasure h {i} ≠ 0 := by
      intro i
      rw [discreteMeasure_singleton]
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (hh0 i))
    have hkl_ne_top : klDiv (discreteMeasure g) (discreteMeasure h) ≠ ∞ := by
      rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hhne]
      exact ENNReal.ofReal_ne_top
    rw [klDivBits_eq_klDiv_toReal_div_log_two hg0 hh0 hsumg hsumh] at hzero
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have htoReal : (klDiv (discreteMeasure g) (discreteMeasure h)).toReal = 0 := by
      exact (div_eq_zero_iff.mp hzero).resolve_right hlog2
    have hkl0 : klDiv (discreteMeasure g) (discreteMeasure h) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp htoReal |>.resolve_right hkl_ne_top
    have hmeq : discreteMeasure g = discreteMeasure h :=
      (InformationTheory.klDiv_eq_zero_iff).mp hkl0
    funext i
    have hi := congrArg (fun μ : Measure (Fin k) ↦ μ.real {i}) hmeq
    simpa only [discreteMeasure_real_singleton hg0,
      discreteMeasure_real_singleton (fun j ↦ le_of_lt (hh0 j))] using hi
  · rintro rfl
    unfold klDivBits
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [div_self (ne_of_gt (hh0 i)), Real.logb_one, mul_zero]

end Papers.arxiv_2006_03176
