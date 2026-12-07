module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Albers, G. Wessel van der Heijden,
   "Scheduling to Maximize Weighted Throughput with an Active-Time Budget", arXiv:2608.29418,
   https://arxiv.org/abs/2608.29418. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29418.CanonicalSlots
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

/-!
# Section 2: Bucketing, Block Greedy Algorithm & Polynomial-Time Primitives

Formalizes processing-time bucketing (`q ∈ Q`), Lemma 2 (`lem:general_unbounded_schedule_jobs`),
the greedy block algorithm for each regular bucket, Lemma 3 (`(1 - e^{-1/8}) OPT_q`), and
multi-tape Turing-machine polynomial-time computability of the bucketed greedy subroutines from
`arXiv:2608.29418`, Section 2.

## Main definitions

* `qMax`, `bucketSizesList`, `jobBucket`: partition of regular jobs into buckets `q ∈ Q`.
* `block`, `blockList`, `isFeasibleJobBool`, `inWindowBool`, `hitWeight`, `bestCenter`,
  `greedyStep`, `greedyCenters`, `bucketJobsList`, `greedyBucketActiveSet`: computable regular
  bucket greedy algorithm.

## Main results

* `card_block_inter_window_ge` (Lemma 2 / `lem:general_unbounded_schedule_jobs`): if `j ∈ J_q`
  and `t ∈ W_j`, then `|B_q(t) ∩ W_j| ≥ p_j`.
* `greedyBucket_card_le`, `greedyBucket_weight_ge` (Lemma 3): the greedy algorithm for bucket `q`
  returns a feasible active set of weight at least `(1 - e^{-1/8}) OPT_q`.
* `computableInPolyTime_bucketSizesList`, `computableInPolyTime_greedyBucketActiveSet`:
  polynomial-time Turing-machine computability in `(n, K)`.
-/

public section

namespace Papers.arxiv_2608_29418

open Finset Turing.MultiTapeTM
open scoped List

/-! ### Bucketing by processing time and Lemma 2 (`lem:general_unbounded_schedule_jobs`) -/

/-- Maximum regular bucket size `q_max = ⌊K / 2⌋`. -/
def qMax (K : ℕ) : ℕ := K / 2

/-- Powers of two `cur * 2^i` up to `bound` generated iteratively from a unary fuel count. -/
def powersUpToAux : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, cur, bound =>
      if cur ≤ bound then cur :: powersUpToAux fuel (2 * cur) bound else []

/-- Sorted list of regular bucket sizes `Q = {2^i : 2^i ≤ ⌊K/2⌋} ∪ {⌊K/2⌋}` (empty for `K < 2`). -/
def bucketSizesList (K : ℕ) : List ℕ :=
  let qm := K / 2
  if qm = 0 then []
  else
    let pows := powersUpToAux (qm + 1) 1 qm
    if pows.contains qm then pows else pows ++ [qm]

private lemma mem_powersUpToAux_iff :
    ∀ (fuel cur bound q : ℕ), 0 < cur → cur + fuel > bound →
      (q ∈ powersUpToAux fuel cur bound ↔ ∃ i, q = cur * 2 ^ i ∧ q ≤ bound) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur bound q hcur hfuel
    simp only [powersUpToAux, List.not_mem_nil, false_iff, not_exists, not_and]
    intro i hq hqb
    have : cur ≤ cur * 2 ^ i := Nat.le_mul_of_pos_right cur (Nat.two_pow_pos i)
    omega
  | succ f ih =>
    intro cur bound q hcur hfuel
    unfold powersUpToAux
    split_ifs with hle
    · simp only [List.mem_cons]
      have hfuel' : 2 * cur + f > bound := by omega
      rw [ih (2 * cur) bound q (by omega) hfuel']
      constructor
      · rintro (rfl | ⟨i, rfl, hqb⟩)
        · exact ⟨0, by ring, hle⟩
        · exact ⟨i + 1, by ring, hqb⟩
      · rintro ⟨i, rfl, hqb⟩
        cases i with
        | zero => left; ring
        | succ j => right; exact ⟨j, by ring, hqb⟩
    · simp only [List.not_mem_nil, false_iff, not_exists, not_and]
      intro i hq hqb
      have : cur ≤ cur * 2 ^ i := Nat.le_mul_of_pos_right cur (Nat.two_pow_pos i)
      omega

private lemma powersUpToAux_strictlySorted :
    ∀ (fuel cur bound : ℕ), 0 < cur → (powersUpToAux fuel cur bound).Pairwise (· < ·) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; exact List.Pairwise.nil
  | succ f ih =>
    intro cur bound hcur
    unfold powersUpToAux
    split_ifs with hle
    · refine List.pairwise_cons.mpr ⟨?_, ih (2 * cur) bound (by omega)⟩
      intro y hy
      have hge : ∀ (f' c' b' z : ℕ), 0 < c' → z ∈ powersUpToAux f' c' b' → c' ≤ z := by
        intro f'
        induction f' with
        | zero => intro _ _ _ _ h; simp [powersUpToAux] at h
        | succ g ihg =>
          intro c' b' z hc' hz
          unfold powersUpToAux at hz
          split_ifs at hz with hle'
          · rcases List.mem_cons.mp hz with rfl | hz'
            · exact le_rfl
            · exact (by omega : c' ≤ 2 * c').trans (ihg (2 * c') b' z (by omega) hz')
          · simp at hz
      have := hge f (2 * cur) bound y (by omega) hy
      omega
    · exact List.Pairwise.nil

private lemma length_powersUpToAux :
    ∀ (fuel cur bound : ℕ), 0 < cur → cur + fuel > bound →
      (powersUpToAux fuel cur bound).length =
        if cur ≤ bound then Nat.log 2 (bound / cur) + 1 else 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur bound hcur hfuel
    have : ¬ cur ≤ bound := by omega
    simp [powersUpToAux, this]
  | succ f ih =>
    intro cur bound hcur hfuel
    unfold powersUpToAux
    split_ifs with hle
    · rw [List.length_cons, ih (2 * cur) bound (by omega) (by omega)]
      split_ifs with hle2
      · have hdiv : bound / (2 * cur) = (bound / cur) / 2 := by
          rw [Nat.div_div_eq_div_mul, mul_comm]
        rw [hdiv]
        have hpos : 2 ≤ bound / cur := by
          rw [Nat.le_div_iff_mul_le hcur]
          omega
        rw [Nat.log_of_one_lt_of_le (by omega) hpos]
      · have hlt : bound / cur < 2 := by
          rw [Nat.div_lt_iff_lt_mul hcur]
          omega
        have hge1 : 1 ≤ bound / cur := (Nat.le_div_iff_mul_le hcur).mpr (by omega)
        have heq1 : bound / cur = 1 := by omega
        simp [heq1]
    · simp

/-- Exact membership characterization of `bucketSizesList K` for `K ≥ 2`. -/
theorem mem_bucketSizesList {K q : ℕ} (hK : 2 ≤ K) :
    q ∈ bucketSizesList K ↔ (∃ i, q = 2 ^ i ∧ q ≤ K / 2) ∨ q = K / 2 := by
  have hqm : K / 2 ≠ 0 := by omega
  simp only [bucketSizesList, hqm, ↓reduceIte]
  have hmem := mem_powersUpToAux_iff (K / 2 + 1) 1 (K / 2) q (by omega) (by omega)
  simp only [one_mul] at hmem
  split_ifs with hcont
  · rw [hmem]
    have hqm_in : K / 2 ∈ powersUpToAux (K / 2 + 1) 1 (K / 2) := by simpa using hcont
    constructor
    · exact Or.inl
    · rintro (h | rfl)
      · exact h
      · exact (mem_powersUpToAux_iff (K / 2 + 1) 1 (K / 2) (K / 2) (by omega) (by omega)).mp
          hqm_in |>.imp fun i hi ↦ by simpa using hi
  · simp only [List.mem_append, List.mem_singleton, hmem]

/-- `bucketSizesList K` is strictly increasing (and hence duplicate-free). -/
theorem bucketSizesList_pairwise_lt (K : ℕ) : (bucketSizesList K).Pairwise (· < ·) := by
  unfold bucketSizesList
  dsimp only
  split_ifs with hqm hcont
  · exact List.Pairwise.nil
  · exact powersUpToAux_strictlySorted _ 1 (K / 2) (by omega)
  · rw [List.pairwise_append]
    refine ⟨powersUpToAux_strictlySorted _ 1 (K / 2) (by omega), List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    have hle : a ≤ K / 2 := by
      have := (mem_powersUpToAux_iff (K / 2 + 1) 1 (K / 2) a (by omega) (by omega)).mp ha
      rcases this with ⟨_, _, h⟩
      exact h
    have hne : a ≠ K / 2 := by
      intro heq
      subst heq
      exact hcont (by simpa using ha)
    omega

/-- `bucketSizesList K` has no duplicates. -/
theorem bucketSizesList_nodup (K : ℕ) : (bucketSizesList K).Nodup :=
  (bucketSizesList_pairwise_lt K).imp fun h ↦ ne_of_lt h

/-- Every regular bucket size satisfies `1 ≤ q ≤ K / 2`. -/
theorem bucketSizesList_bounds {K q : ℕ} (hq : q ∈ bucketSizesList K) :
    1 ≤ q ∧ q ≤ K / 2 := by
  have hK : 2 ≤ K := by
    by_contra hlt
    have h0 : K / 2 = 0 := by omega
    simp [bucketSizesList, h0] at hq
  rcases (mem_bucketSizesList hK).mp hq with ⟨i, rfl, hle⟩ | rfl
  · exact ⟨Nat.one_le_two_pow, hle⟩
  · omega

/-- Total number of regular buckets is at most `⌈log₂ K⌉`. -/
theorem length_bucketSizesList_le_clog (K : ℕ) :
    (bucketSizesList K).length ≤ Nat.clog 2 K := by
  by_cases hK : K < 2
  · have h0 : K / 2 = 0 := by omega
    simp [bucketSizesList, h0]
  · push Not at hK
    have hqm : K / 2 ≠ 0 := by omega
    unfold bucketSizesList
    dsimp only
    simp only [hqm, ↓reduceIte]
    have hlen := length_powersUpToAux (K / 2 + 1) 1 (K / 2) (by omega) (by omega)
    have h1 : 1 ≤ K / 2 := by omega
    simp only [h1, ↓reduceIte, Nat.div_one] at hlen
    split_ifs with hcont
    · rw [hlen]
      have hpow : 2 ^ Nat.log 2 (K / 2) ≤ K / 2 := Nat.pow_log_le_self 2 hqm
      have hlt : 2 ^ Nat.log 2 (K / 2) < K := by omega
      exact (Nat.lt_clog_iff_pow_lt (by omega)).mpr hlt
    · rw [List.length_append, List.length_singleton, hlen]
      have hnotpow : 2 ^ Nat.log 2 (K / 2) < K / 2 := by
        have hle := Nat.pow_log_le_self 2 hqm
        refine lt_of_le_of_ne hle fun heq ↦ hcont ?_
        have hmem := (mem_powersUpToAux_iff (K / 2 + 1) 1 (K / 2) (K / 2)
          (by omega) (by omega)).mpr ⟨Nat.log 2 (K / 2), by rw [one_mul, heq], le_rfl⟩
        simpa using hmem
      have hlt : 2 ^ (Nat.log 2 (K / 2) + 1) < K := by
        rw [Nat.pow_succ]; omega
      have hclog : Nat.log 2 (K / 2) + 1 < Nat.clog 2 K :=
        (Nat.lt_clog_iff_pow_lt (by omega)).mpr hlt
      omega

/-- For `K ≥ 1`, `Nat.clog 2 K = ⌈Real.logb 2 K⌉₊`. -/
theorem natClog_two_eq_ceil_logb {K : ℕ} (hK : 1 ≤ K) :
    Nat.clog 2 K = ⌈Real.logb 2 (K : ℝ)⌉₊ := by
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by omega : 1 < 2)]
    have hceil : Real.logb 2 (K : ℝ) ≤ (⌈Real.logb 2 (K : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
    have hpow : (K : ℝ) ≤ (2 : ℝ) ^ (⌈Real.logb 2 (K : ℝ)⌉₊ : ℝ) := by
      calc (K : ℝ) = (2 : ℝ) ^ Real.logb 2 (K : ℝ) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hKpos).symm
        _ ≤ (2 : ℝ) ^ (⌈Real.logb 2 (K : ℝ)⌉₊ : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
    rw [Real.rpow_natCast] at hpow
    exact_mod_cast hpow
  · rw [Nat.ceil_le]
    have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
    rw [Real.logb_le_iff_le_rpow (by norm_num) hKpos, Real.rpow_natCast]
    exact_mod_cast Nat.le_pow_clog (by omega : 1 < 2) K

/-- Assigns a regular job processing time `p ≤ ⌊K/2⌋` to its bucket
`q = min {q' ∈ Q : p ≤ q'}`. -/
def jobBucket (K p : ℕ) : ℕ :=
  ((bucketSizesList K).filter (fun q ↦ decide (p ≤ q))).headD (K / 2)

/-- For every valid regular job (`1 ≤ p ≤ ⌊K/2⌋`), `jobBucket K p` lies in `bucketSizesList K`
and satisfies `q / 2 < p ≤ q` (equivalently `q < 2 * p ∧ p ≤ q`). -/
theorem jobBucket_spec {K p : ℕ} (hp1 : 1 ≤ p) (hp2 : p ≤ K / 2) :
    jobBucket K p ∈ bucketSizesList K ∧ p ≤ jobBucket K p ∧ jobBucket K p < 2 * p := by
  have hK : 2 ≤ K := by omega
  have hqm_mem : K / 2 ∈ bucketSizesList K := (mem_bucketSizesList hK).mpr (Or.inr rfl)
  set fl := (bucketSizesList K).filter (fun q ↦ decide (p ≤ q))
  have hne : fl ≠ [] := by
    intro hemp
    have hmem : K / 2 ∈ fl := List.mem_filter.mpr ⟨hqm_mem, by simpa using hp2⟩
    simp [hemp] at hmem
  cases hfl : fl with
  | nil => exact absurd hfl hne
  | cons q qs =>
    have hjb : jobBucket K p = q := by simp [jobBucket, fl, hfl]
    rw [hjb]
    have hq_fl : q ∈ fl := by simp [hfl]
    have hq_mem : q ∈ bucketSizesList K := (List.mem_filter.mp hq_fl).1
    have hpq : p ≤ q := of_decide_eq_true (List.mem_filter.mp hq_fl).2
    refine ⟨hq_mem, hpq, ?_⟩
    by_contra hnot
    push Not at hnot
    have hmin : ∀ q' ∈ bucketSizesList K, p ≤ q' → q ≤ q' := by
      intro q' hq' hpq'
      have hq'_fl : q' ∈ fl := List.mem_filter.mpr ⟨hq', decide_eq_true hpq'⟩
      rw [hfl] at hq'_fl
      rcases List.mem_cons.mp hq'_fl with rfl | htail
      · exact le_rfl
      · have hpw : fl.Pairwise (· < ·) := (bucketSizesList_pairwise_lt K).filter _
        rw [hfl, List.pairwise_cons] at hpw
        exact (hpw.1 q' htail).le
    have hk : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 (by omega)
    have hk2 : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by omega) p
    have hpow_le : 2 ^ (Nat.log 2 p + 1) ≤ 2 * p := by rw [Nat.pow_succ]; omega
    have hpow_le_qm : 2 ^ (Nat.log 2 p + 1) ≤ K / 2 := by
      have := (bucketSizesList_bounds hq_mem).2
      omega
    have hpow_mem : 2 ^ (Nat.log 2 p + 1) ∈ bucketSizesList K :=
      (mem_bucketSizesList hK).mpr (Or.inl ⟨Nat.log 2 p + 1, rfl, hpow_le_qm⟩)
    have hq_le := hmin (2 ^ (Nat.log 2 p + 1)) hpow_mem hk2.le
    by_cases hpow_lt : 2 ^ (Nat.log 2 p + 1) < 2 * p
    · omega
    · have hpow_eq : 2 ^ (Nat.log 2 p + 1) = 2 * p := by omega
      have hp_eq : p = 2 ^ Nat.log 2 p := by rw [Nat.pow_succ] at hpow_eq; omega
      have hp_mem : p ∈ bucketSizesList K :=
        (mem_bucketSizesList hK).mpr (Or.inl ⟨Nat.log 2 p, hp_eq, hp2⟩)
      have hqp := hmin p hp_mem le_rfl
      omega

/-- The activated block `B_q(t) = {t - q + 1, ..., t + q}` of size `2q` around center `t`. -/
def block (q : ℕ) (t : ℤ) : Finset ℤ :=
  Finset.Icc (t - q + 1) (t + q)

/-- Computable list version of `block q t`. -/
def blockList (q : ℕ) (t : ℤ) : List ℤ :=
  (List.range (2 * q)).map fun i : ℕ ↦ t - (q : ℤ) + 1 + (i : ℤ)

/-- `blockList q t` has elements matching `block q t`. -/
theorem mem_blockList_iff (q : ℕ) (t s : ℤ) :
    s ∈ blockList q t ↔ s ∈ block q t := by
  simp only [blockList, block, List.mem_map, Finset.mem_Icc]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨(s - (t - (q : ℤ) + 1)).toNat, ?_, ?_⟩
    · rw [List.mem_range]; omega
    · omega

/-- `(blockList q t).toFinset = block q t`. -/
theorem toFinset_blockList (q : ℕ) (t : ℤ) : (blockList q t).toFinset = block q t := by
  ext s
  simp [mem_blockList_iff]

/-- The block `B_q(t)` has cardinality `2q`. -/
theorem card_block (q : ℕ) (t : ℤ) : (block q t).card = 2 * q := by
  simp only [block, Int.card_Icc]
  omega

/-- **Lemma 2 (`lem:general_unbounded_schedule_jobs`)**: If job `j` has `p_j ≤ q`,
`p_j ≤ |W_j|`, and `t ∈ W_j`, then `|B_q(t) ∩ W_j| ≥ p_j`. -/
theorem card_block_inter_window_ge {j : Job} {q : ℕ} {t : ℤ}
    (hpq : j.processingTime ≤ q) (hpW : j.processingTime ≤ j.window.card) (ht : t ∈ j.window) :
    j.processingTime ≤ (block q t ∩ j.window).card := by
  rw [Job.mem_window] at ht
  rw [Job.card_window_nat] at hpW
  have hinter : block q t ∩ j.window =
      Finset.Icc (max (t - q + 1) j.release) (min (t + q) j.deadline) := by
    ext s
    simp only [block, Finset.mem_inter, Finset.mem_Icc, Job.mem_window, max_le_iff, le_min_iff]
    omega
  rw [hinter, Int.card_Icc]
  omega

/-! ### Greedy algorithm for bucket `q` and Lemma 3 -/

/-- Decidable check whether a job is feasible within budget `K` (`0 < p_j ≤ min K |W_j|`). -/
def isFeasibleJobBool (K : ℕ) (j : Job) : Bool :=
  decide (0 < j.processingTime) &&
    decide (j.processingTime ≤ K) &&
    decide (j.release ≤ j.deadline) &&
    decide ((j.processingTime : ℤ) ≤ j.deadline - j.release + 1)

/-- `isFeasibleJobBool` decides `Job.IsFeasibleWithin`. -/
theorem isFeasibleJobBool_eq_true_iff (K : ℕ) (j : Job) :
    isFeasibleJobBool K j = true ↔ j.IsFeasibleWithin K := by
  simp only [isFeasibleJobBool, Bool.and_eq_true, decide_eq_true_eq, Job.isFeasibleWithin_iff,
    Job.card_window_nat]
  omega

/-- Executable window membership predicate `r_j ≤ t ∧ t ≤ d_j`. -/
def inWindowBool (t : ℤ) (j : Job) : Bool :=
  decide (j.release ≤ t) && decide (t ≤ j.deadline)

/-- Characterization of `inWindowBool`. -/
@[simp]
theorem inWindowBool_eq_true_iff (t : ℤ) (j : Job) :
    inWindowBool t j = true ↔ t ∈ j.window := by
  simp [inWindowBool, Job.mem_window]

/-- Total weight of jobs in `unhit` whose window contains time slot `t`. -/
def hitWeight (unhit : List Job) (t : ℤ) : ℕ :=
  ((unhit.filter (inWindowBool t)).map Job.weight).sum

/-- Picks a time slot maximizing `hitWeight unhit t` among release times of `unhit`. -/
def bestCenter (unhit : List Job) : ℤ :=
  (unhit.map Job.release).foldl
    (fun best t ↦ if hitWeight unhit best < hitWeight unhit t then t else best)
    (unhit.headD ⟨0, 0, 0, 0⟩).release

private lemma hitWeight_foldl_ge (unhit : List Job) (cands : List ℤ) (init : ℤ) :
    hitWeight unhit init ≤
      hitWeight unhit (cands.foldl
        (fun best t ↦ if hitWeight unhit best < hitWeight unhit t then t else best) init) ∧
    ∀ t ∈ cands, hitWeight unhit t ≤
      hitWeight unhit (cands.foldl
        (fun best t ↦ if hitWeight unhit best < hitWeight unhit t then t else best) init) := by
  induction cands generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    set next := if hitWeight unhit init < hitWeight unhit x then x else init
    have h1 : hitWeight unhit init ≤ hitWeight unhit next := by
      dsimp [next]; split_ifs <;> omega
    have h2 : hitWeight unhit x ≤ hitWeight unhit next := by
      dsimp [next]; split_ifs <;> omega
    obtain ⟨hinit, hrest⟩ := ih next
    refine ⟨h1.trans hinit, fun t ht ↦ ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact h2.trans hinit
    · exact hrest t ht'

/-- `bestCenter unhit` maximizes `hitWeight unhit t` over ALL integer time slots `t : ℤ`. -/
theorem hitWeight_le_bestCenter (unhit : List Job) (t : ℤ) :
    hitWeight unhit t ≤ hitWeight unhit (bestCenter unhit) := by
  classical
  set hit := unhit.filter (inWindowBool t)
  by_cases hne : hit = []
  · simp [hitWeight, hit, hne]
  · have hS : (hit.map Job.release).toFinset.Nonempty := by
      cases hh : hit with
      | nil => exact absurd hh hne
      | cons j _ => exact ⟨j.release, by simp⟩
    set t' := (hit.map Job.release).toFinset.max' hS
    obtain ⟨j₀, hj₀_hit, hj₀_rel⟩ : ∃ j ∈ hit, j.release = t' := by
      simpa using Finset.max'_mem _ hS
    have hj₀_unhit : j₀ ∈ unhit := (List.mem_filter.mp hj₀_hit).1
    have ht'_le_t : t' ≤ t := by
      rw [← hj₀_rel]
      exact (Job.mem_window.mp
        ((inWindowBool_eq_true_iff t j₀).mp (List.mem_filter.mp hj₀_hit).2)).1
    have hle_t' : hitWeight unhit t ≤ hitWeight unhit t' := by
      unfold hitWeight
      have hsub : ∀ l : List Job,
          (∀ j ∈ l, inWindowBool t j = true → inWindowBool t' j = true) →
          ((l.filter (inWindowBool t)).map Job.weight).sum ≤
          ((l.filter (inWindowBool t')).map Job.weight).sum := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons x xs ih =>
          intro hpred
          have ih' := ih fun j hj ↦ hpred j (List.mem_cons_of_mem _ hj)
          cases hx : inWindowBool t x
          · cases hx' : inWindowBool t' x
            · simp [hx, hx', ih']
            · simp only [List.filter_cons, hx, hx', Bool.false_eq_true, ↓reduceIte,
                List.map_cons, List.sum_cons]
              omega
          · have hx' := hpred x List.mem_cons_self hx
            simp only [List.filter_cons, hx, hx', ↓reduceIte, List.map_cons, List.sum_cons]
            omega
      refine hsub unhit fun j hj hjt ↦ ?_
      have hj_hit : j ∈ hit := List.mem_filter.mpr ⟨hj, hjt⟩
      have hrel : j.release ≤ t' :=
        Finset.le_max' _ j.release
          (by simp only [List.mem_toFinset, List.mem_map]; exact ⟨j, hj_hit, rfl⟩)
      have hdead : t' ≤ j.deadline :=
        ht'_le_t.trans (Job.mem_window.mp ((inWindowBool_eq_true_iff t j).mp hjt)).2
      exact (inWindowBool_eq_true_iff t' j).mpr (Job.mem_window.mpr ⟨hrel, hdead⟩)
    have ht'_cand : t' ∈ unhit.map Job.release :=
      List.mem_map.mpr ⟨j₀, hj₀_unhit, hj₀_rel⟩
    have hge := (hitWeight_foldl_ge unhit (unhit.map Job.release)
      (unhit.headD ⟨0, 0, 0, 0⟩).release).2 t' ht'_cand
    exact hle_t'.trans hge

/-- Performs one greedy center-selection step, returning `(remaining unhit jobs, centers)`. -/
def greedyStep (st : List Job × List ℤ) : List Job × List ℤ :=
  let t := bestCenter st.1
  (st.1.filter fun j ↦ !inWindowBool t j, t :: st.2)

/-- Runs `steps` greedy center selections starting from `bucketJobs`. -/
def greedyCenters (bucketJobs : List Job) (steps : ℕ) : List ℤ :=
  ((List.range steps).foldl (fun st _ ↦ greedyStep st) (bucketJobs, [])).2

/-- The jobs in `jobs` belonging to regular bucket `q`. -/
def bucketJobsList (jobs : List Job) (K q : ℕ) : List Job :=
  jobs.filter fun j ↦
    isFeasibleJobBool K j && decide (j.processingTime ≤ K / 2) &&
      decide (jobBucket K j.processingTime = q)

/-- Active slot list returned by the greedy algorithm for regular bucket `q`. -/
def greedyBucketActiveSet (jobs : List Job) (K q : ℕ) : List ℤ :=
  if q = 0 then []
  else (greedyCenters (bucketJobsList jobs K q) (K / (2 * q))).flatMap (blockList q)

/-- The greedy algorithm for bucket `q` uses at most `K` active time slots. -/
theorem greedyBucket_card_le (jobs : List Job) (K q : ℕ) :
    (greedyBucketActiveSet jobs K q).toFinset.card ≤ K := by
  unfold greedyBucketActiveSet
  split_ifs with hq
  · simp
  · have hlen_centers : ∀ (l : List Job) (s : ℕ), (greedyCenters l s).length = s := by
      intro l s
      unfold greedyCenters
      have hfold : ∀ (r : List ℕ) (st : List Job × List ℤ),
          (r.foldl (fun st _ ↦ greedyStep st) st).2.length = st.2.length + r.length := by
        intro r
        induction r with
        | nil => intro st; simp
        | cons _ rs ih =>
          intro st
          simp only [List.foldl_cons, List.length_cons]
          rw [ih (greedyStep st)]
          simp [greedyStep]
          omega
      simpa using hfold (List.range s) (l, [])
    have hlen_flat :
        ((greedyCenters (bucketJobsList jobs K q) (K / (2 * q))).flatMap (blockList q)).length =
          K / (2 * q) * (2 * q) := by
      have hbl : ∀ t : ℤ, (blockList q t).length = 2 * q := fun _ ↦ by simp [blockList]
      rw [List.length_flatMap]
      have hmap : ((greedyCenters (bucketJobsList jobs K q) (K / (2 * q))).map
          fun t ↦ (blockList q t).length) =
          List.replicate (K / (2 * q)) (2 * q) := by
        rw [List.map_congr_left (fun t _ ↦ hbl t), List.map_const', hlen_centers]
      rw [hmap, List.sum_replicate, smul_eq_mul]
    set out := (greedyCenters (bucketJobsList jobs K q) (K / (2 * q))).flatMap (blockList q)
    calc out.toFinset.card
        ≤ out.length := List.toFinset_card_le _
      _ = K / (2 * q) * (2 * q) := hlen_flat
      _ ≤ K := by
          rw [mul_comm]
          exact Nat.mul_div_le K (2 * q)

/-- Weight of jobs in bucket `q` completed by an active set `A`. -/
def optBucketWeight (jobs : List Job) (A : Finset ℤ) (K q : ℕ) : ℕ :=
  ∑ i ∈ (unboundedCompleted jobs A).filter
      (fun i ↦ isFeasibleJobBool K (jobs[i]) = true ∧
        (jobs[i]).processingTime ≤ K / 2 ∧
        jobBucket K (jobs[i]).processingTime = q),
    (jobs[i]).weight

/-- Sum characterization of `optBucketWeight`. -/
theorem optBucketWeight_eq_sum (jobs : List Job) (A : Finset ℤ) (K q : ℕ) :
    optBucketWeight jobs A K q =
      ∑ i ∈ (unboundedCompleted jobs A).filter
          (fun i ↦ isFeasibleJobBool K (jobs[i]) = true ∧
            (jobs[i]).processingTime ≤ K / 2 ∧
            jobBucket K (jobs[i]).processingTime = q),
        (jobs[i]).weight := by
  rfl

/-- Sum of weights of jobs in a `List Job`. -/
private def listWeight (l : List Job) : ℕ := (l.map Job.weight).sum

private lemma listWeight_filter_add (l : List Job) (p : Job → Bool) :
    listWeight (l.filter p) + listWeight (l.filter fun j ↦ !p j) = listWeight l := by
  induction l with
  | nil => simp [listWeight]
  | cons x xs ih =>
    unfold listWeight at ih ⊢
    cases h : p x <;> simp only [List.filter_cons, h, Bool.not_false, Bool.not_true,
      ↓reduceIte, Bool.false_eq_true, List.map_cons, List.sum_cons] <;> omega

private lemma listWeight_sublist_le {l₁ l₂ : List Job} (h : l₁ <+ l₂) :
    listWeight l₁ ≤ listWeight l₂ := by
  induction h with
  | slnil => exact le_rfl
  | cons _ _ ih => unfold listWeight at ih ⊢; simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons _ _ ih => unfold listWeight at ih ⊢; simp only [List.map_cons, List.sum_cons]; omega

/-- Filtered job index sum equals the sum of weights of `jobs.filter P`. -/
theorem sum_filter_eq_weight_sum (jobs : List Job) (P : Job → Bool) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin jobs.length ↦ P (jobs[i]) = true), (jobs[i]).weight =
      ((jobs.filter P).map Job.weight).sum := by
  induction jobs with
  | nil => simp
  | cons x xs ih =>
    rw [Finset.sum_filter]
    simp only [List.length_cons, Fin.getElem_fin]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
      List.filter_cons]
    have ih' : ∑ i : Fin xs.length, (if P xs[i.val] = true then xs[i.val].weight else 0) =
        ((xs.filter P).map Job.weight).sum := by
      simpa [Finset.sum_filter] using ih
    rw [ih']
    by_cases hP : P x = true
    · simp only [hP, ↓reduceIte, List.map_cons, List.sum_cons]
    · simp [hP]

private lemma sum_filter_eq_listWeight_filter (jobs : List Job) (P : Job → Bool) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin jobs.length ↦ P (jobs[i]) = true), (jobs[i]).weight =
      listWeight (jobs.filter P) :=
  sum_filter_eq_weight_sum jobs P

private lemma averaging_hitWeight_bound {U : List Job} {Astar : Finset ℤ} {K q : ℕ}
    (hK : 1 ≤ K) (hAstar : Astar.card ≤ K)
    (hU : ∀ j ∈ U, (q : ℝ) / 2 < ((Astar ∩ j.window).card : ℝ)) :
    ∃ t : ℤ, ((q : ℝ) / (2 * (K : ℝ))) * (listWeight U : ℝ) ≤ (hitWeight U t : ℝ) := by
  by_cases hAempty : Astar = ∅
  · refine ⟨0, ?_⟩
    have hUempty : U = [] := by
      cases U with
      | nil => rfl
      | cons j _ =>
        have hj := hU j List.mem_cons_self
        have hq0 : (0 : ℝ) ≤ (q : ℝ) / 2 := by positivity
        simp [hAempty] at hj
        linarith
    simp [hUempty, listWeight, hitWeight]
  · have hAne : Astar.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAempty
    have hdouble :
        ∑ t ∈ Astar, (hitWeight U t : ℝ) =
          (U.map fun j ↦ (j.weight : ℝ) * ((Astar ∩ j.window).card : ℝ)).sum := by
      clear hU
      induction U with
      | nil => simp [hitWeight]
      | cons j js ih =>
        have hstep : ∀ t : ℤ, (hitWeight (j :: js) t : ℝ) =
            (if t ∈ j.window then (j.weight : ℝ) else 0) + (hitWeight js t : ℝ) := by
          intro t
          unfold hitWeight
          by_cases ht : t ∈ j.window
          · have hdt : inWindowBool t j = true := (inWindowBool_eq_true_iff t j).mpr ht
            simp [ht, hdt]
          · have hdf : inWindowBool t j = false :=
              Bool.eq_false_iff.mpr fun h ↦ ht ((inWindowBool_eq_true_iff t j).mp h)
            simp [ht, hdf]
        simp_rw [hstep]
        rw [Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
        congr 1
        rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hlow : ((q : ℝ) / 2) * (listWeight U : ℝ) ≤ ∑ t ∈ Astar, (hitWeight U t : ℝ) := by
      rw [hdouble]
      clear hdouble
      induction U with
      | nil => simp [listWeight]
      | cons j js ih =>
        have ih' := ih fun x hx ↦ hU x (List.mem_cons_of_mem _ hx)
        have hj := hU j List.mem_cons_self
        have hw : (0 : ℝ) ≤ (j.weight : ℝ) := Nat.cast_nonneg _
        have hmul : (q : ℝ) / 2 * (j.weight : ℝ) ≤
            (j.weight : ℝ) * ((Astar ∩ j.window).card : ℝ) := by
          nlinarith
        simp only [listWeight, List.map_cons, List.sum_cons, Nat.cast_add] at ih' ⊢
        linarith
    obtain ⟨t₀, _, ht₀max⟩ := Finset.exists_max_image Astar (fun t ↦ (hitWeight U t : ℝ)) hAne
    refine ⟨t₀, ?_⟩
    have hsum_le : ∑ t ∈ Astar, (hitWeight U t : ℝ) ≤ (K : ℝ) * (hitWeight U t₀ : ℝ) := by
      calc ∑ t ∈ Astar, (hitWeight U t : ℝ)
          ≤ ∑ _t ∈ Astar, (hitWeight U t₀ : ℝ) := Finset.sum_le_sum ht₀max
        _ = (Astar.card : ℝ) * (hitWeight U t₀ : ℝ) := by simp
        _ ≤ (K : ℝ) * (hitWeight U t₀ : ℝ) := by
            gcongr
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (K : ℝ))]
    nlinarith

private lemma greedyStep_foldl_spec (l : List Job) :
    ∀ (steps : ℕ),
      let st := (List.range steps).foldl (fun st _ ↦ greedyStep st) (l, [])
      st.1 = l.filter (fun j ↦ st.2.all fun t ↦ !inWindowBool t j) ∧
      st.2.length = steps := by
  intro steps
  induction steps with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    set st := (List.range k).foldl (fun st _ ↦ greedyStep st) (l, [])
    obtain ⟨hst1, hst2⟩ := ih
    refine ⟨?_, by simp [greedyStep, hst2]⟩
    dsimp only [greedyStep]
    rw [hst1, List.filter_filter]
    congr 1

/-- **Lemma 3 (unlabeled, `main.tex:311–313`)**: For every regular bucket `q ∈ bucketSizesList K`
and every feasible active set `A*` with `|A*| ≤ K`, the greedy algorithm for bucket `q` returns
a feasible active set `A_q` of weight at least `(1 - e^{-1/8}) OPT_q`. -/
theorem greedyBucket_weight_ge (jobs : List Job) (K q : ℕ) {Astar : Finset ℤ}
    (hAstar : Astar.card ≤ K) (hq : q ∈ bucketSizesList K) :
    (1 - Real.exp (-1 / 8 : ℝ)) * (optBucketWeight jobs Astar K q : ℝ) ≤
      (unboundedThroughput jobs (greedyBucketActiveSet jobs K q).toFinset : ℝ) := by
  have ⟨hq1, hq_le⟩ := bucketSizesList_bounds hq
  have hK1 : 1 ≤ K := by omega
  set B := bucketJobsList jobs K q
  set Lq := K / (2 * q)
  let isOpt : Job → Bool := fun j ↦ decide (j.processingTime ≤ (Astar ∩ j.window).card)
  set Sstar := B.filter isOpt
  have hopt_eq : optBucketWeight jobs Astar K q = listWeight Sstar := by
    unfold optBucketWeight
    let P : Job → Bool := fun j ↦
      (isFeasibleJobBool K j && decide (j.processingTime ≤ K / 2) &&
        decide (jobBucket K j.processingTime = q)) && isOpt j
    have hfilt : (unboundedCompleted jobs Astar).filter
        (fun i ↦ isFeasibleJobBool K (jobs[i]) = true ∧
          (jobs[i]).processingTime ≤ K / 2 ∧
          jobBucket K (jobs[i]).processingTime = q) =
        Finset.univ.filter (fun i : Fin jobs.length ↦ P (jobs[i]) = true) := by
      ext i
      simp [P, isOpt, and_assoc, and_left_comm, and_comm]
    rw [hfilt, sum_filter_eq_listWeight_filter jobs P]
    simp only [Sstar, B, bucketJobsList, List.filter_filter, P]
    congr 2
    funext j
    simp [Bool.and_comm]
  let st : ℕ → List Job × List ℤ := fun i ↦
    (List.range i).foldl (fun st _ ↦ greedyStep st) (B, [])
  let alg : ℕ → ℕ := fun i ↦ listWeight B - listWeight (st i).1
  have hrem_sub : ∀ i, (st i).1 <+ B := by
    intro i
    rw [(greedyStep_foldl_spec B i).1]
    exact List.filter_sublist
  have hrem_le : ∀ i, listWeight (st i).1 ≤ listWeight B :=
    fun i ↦ listWeight_sublist_le (hrem_sub i)
  have hstep_alg : ∀ i, alg (i + 1) = alg i + hitWeight (st i).1 (bestCenter (st i).1) := by
    intro i
    have hst_succ : (st (i + 1)).1 =
        (st i).1.filter fun j ↦ !inWindowBool (bestCenter (st i).1) j := by
      simp [st, List.range_succ, List.foldl_append, greedyStep]
    have hsplit := listWeight_filter_add (st i).1 (inWindowBool (bestCenter (st i).1))
    have hhit : listWeight ((st i).1.filter (inWindowBool (bestCenter (st i).1))) =
        hitWeight (st i).1 (bestCenter (st i).1) := rfl
    have hle1 := hrem_le i
    have hle2 := hrem_le (i + 1)
    dsimp only [alg]
    rw [hst_succ] at hle2 ⊢
    omega
  have hind : ∀ i,
      (optBucketWeight jobs Astar K q : ℝ) - (alg i : ℝ) ≤
        (1 - (q : ℝ) / (2 * (K : ℝ))) ^ i * (optBucketWeight jobs Astar K q : ℝ) := by
    intro i
    induction i with
    | zero =>
      have h0 : alg 0 = 0 := by simp [alg, st]
      simp [h0]
    | succ i ih =>
      have hfrac_nonneg : (0 : ℝ) ≤ (q : ℝ) / (2 * (K : ℝ)) := by positivity
      have hfrac_le1 : (q : ℝ) / (2 * (K : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity : (0 : ℝ) < 2 * (K : ℝ))]
        exact_mod_cast (by omega : q ≤ 2 * K)
      let unhitPred : Job → Bool := fun j ↦ (st i).2.all fun t ↦ !inWindowBool t j
      set Ui := Sstar.filter unhitPred
      have hUi_sub : Ui <+ (st i).1 := by
        rw [(greedyStep_foldl_spec B i).1]
        have hEq : Ui = (B.filter unhitPred).filter isOpt := by
          simp only [Ui, Sstar, List.filter_filter]
          congr 1; funext j; exact Bool.and_comm _ _
        rw [hEq]
        exact List.filter_sublist
      have hUi_hit_le : ∀ t, hitWeight Ui t ≤ hitWeight (st i).1 t := fun t ↦
        listWeight_sublist_le (hUi_sub.filter _)
      have hUi_large : ∀ j ∈ Ui, (q : ℝ) / 2 < ((Astar ∩ j.window).card : ℝ) := by
        intro j hj
        have hjS : j ∈ Sstar := (List.mem_filter.mp hj).1
        have hjB : j ∈ B := (List.mem_filter.mp hjS).1
        have hjOpt : j.processingTime ≤ (Astar ∩ j.window).card :=
          of_decide_eq_true (List.mem_filter.mp hjS).2
        simp only [B, bucketJobsList, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
          isFeasibleJobBool_eq_true_iff, Job.isFeasibleWithin_iff] at hjB
        rcases hjB with ⟨_, ⟨⟨hp1, _, _⟩, hple⟩, hbq⟩
        have hspec := jobBucket_spec hp1 hple
        rw [hbq] at hspec
        have hlt : q < 2 * (Astar ∩ j.window).card := by omega
        have hltR : (q : ℝ) < 2 * ((Astar ∩ j.window).card : ℝ) := by exact_mod_cast hlt
        linarith
      obtain ⟨t₀, ht₀⟩ := averaging_hitWeight_bound hK1 hAstar hUi_large
      have hbest : ((q : ℝ) / (2 * (K : ℝ))) * (listWeight Ui : ℝ) ≤
          (hitWeight (st i).1 (bestCenter (st i).1) : ℝ) := by
        calc ((q : ℝ) / (2 * (K : ℝ))) * (listWeight Ui : ℝ)
            ≤ (hitWeight Ui t₀ : ℝ) := ht₀
          _ ≤ (hitWeight (st i).1 t₀ : ℝ) := by exact_mod_cast hUi_hit_le t₀
          _ ≤ (hitWeight (st i).1 (bestCenter (st i).1) : ℝ) := by
              exact_mod_cast hitWeight_le_bestCenter (st i).1 t₀
      have hUi_ge : (optBucketWeight jobs Astar K q : ℝ) - (alg i : ℝ) ≤ (listWeight Ui : ℝ) := by
        have hSsplit := listWeight_filter_add Sstar unhitPred
        have hBsplit := listWeight_filter_add B unhitPred
        have hhit_sub : Sstar.filter (fun j ↦ !unhitPred j) <+ B.filter (fun j ↦ !unhitPred j) :=
          (List.filter_sublist : Sstar <+ B).filter _
        have hhit_le : listWeight (Sstar.filter fun j ↦ !unhitPred j) ≤
            listWeight (B.filter fun j ↦ !unhitPred j) := listWeight_sublist_le hhit_sub
        have hst1_eq : (st i).1 = B.filter unhitPred := (greedyStep_foldl_spec B i).1
        have halg_eq : alg i = listWeight (B.filter fun j ↦ !unhitPred j) := by
          dsimp only [alg]; rw [hst1_eq]; omega
        rw [hopt_eq, halg_eq]
        have hnat : listWeight Sstar ≤
            listWeight Ui + listWeight (B.filter fun j ↦ !unhitPred j) := by
          dsimp only [Ui]; omega
        have hreal : (listWeight Sstar : ℝ) ≤
            (listWeight Ui : ℝ) + (listWeight (B.filter fun j ↦ !unhitPred j) : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hstepR : (alg (i + 1) : ℝ) =
          (alg i : ℝ) + (hitWeight (st i).1 (bestCenter (st i).1) : ℝ) := by
        exact_mod_cast hstep_alg i
      have hgain : ((q : ℝ) / (2 * (K : ℝ))) *
          ((optBucketWeight jobs Astar K q : ℝ) - (alg i : ℝ)) ≤
          (alg (i + 1) : ℝ) - (alg i : ℝ) := by
        rw [hstepR]
        have : ((q : ℝ) / (2 * (K : ℝ))) *
            ((optBucketWeight jobs Astar K q : ℝ) - (alg i : ℝ)) ≤
            ((q : ℝ) / (2 * (K : ℝ))) * (listWeight Ui : ℝ) :=
          mul_le_mul_of_nonneg_left hUi_ge hfrac_nonneg
        linarith
      calc (optBucketWeight jobs Astar K q : ℝ) - (alg (i + 1) : ℝ)
          ≤ (1 - (q : ℝ) / (2 * (K : ℝ))) *
              ((optBucketWeight jobs Astar K q : ℝ) - (alg i : ℝ)) := by linarith
        _ ≤ (1 - (q : ℝ) / (2 * (K : ℝ))) *
              ((1 - (q : ℝ) / (2 * (K : ℝ))) ^ i * (optBucketWeight jobs Astar K q : ℝ)) := by
            exact mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - (q : ℝ) / (2 * (K : ℝ))) ^ (i + 1) * (optBucketWeight jobs Astar K q : ℝ) := by
            rw [pow_succ']; ring
  have hexp_bound : (1 - (q : ℝ) / (2 * (K : ℝ))) ^ Lq ≤ Real.exp (-1 / 8 : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ 1 - (q : ℝ) / (2 * (K : ℝ)) := by
      have hle1 : (q : ℝ) / (2 * (K : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity : (0 : ℝ) < 2 * (K : ℝ))]
        exact_mod_cast (by omega : q ≤ 2 * K)
      linarith
    have h1 : 1 - (q : ℝ) / (2 * (K : ℝ)) ≤ Real.exp (-(q : ℝ) / (2 * (K : ℝ))) := by
      have := Real.add_one_le_exp (-(q : ℝ) / (2 * (K : ℝ)))
      rw [neg_div] at this ⊢
      linarith
    have hLq_ge : (K : ℝ) / (4 * (q : ℝ)) ≤ (Lq : ℝ) := by
      have hdiv_ge1 : 1 ≤ K / (2 * q) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hnat : K ≤ 4 * q * Lq := by
        have hrem := Nat.div_add_mod K (2 * q)
        have hmod := Nat.mod_lt K (by omega : 0 < 2 * q)
        have : 2 * q * 1 ≤ 2 * q * Lq := Nat.mul_le_mul_left _ hdiv_ge1
        dsimp only [Lq] at *
        nlinarith
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (q : ℝ))]
      have hnatR : (K : ℝ) ≤ (4 * (q : ℝ)) * (Lq : ℝ) := by exact_mod_cast hnat
      linarith
    have hpow_le : (1 - (q : ℝ) / (2 * (K : ℝ))) ^ Lq ≤
        Real.exp (-((Lq : ℝ) * ((q : ℝ) / (2 * (K : ℝ))))) := by
      calc (1 - (q : ℝ) / (2 * (K : ℝ))) ^ Lq
          ≤ (Real.exp (-(q : ℝ) / (2 * (K : ℝ)))) ^ Lq := pow_le_pow_left₀ hnonneg h1 Lq
        _ = Real.exp ((Lq : ℝ) * (-(q : ℝ) / (2 * (K : ℝ)))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-((Lq : ℝ) * ((q : ℝ) / (2 * (K : ℝ))))) := by congr 1; ring
    have hexp_arg : -((Lq : ℝ) * ((q : ℝ) / (2 * (K : ℝ)))) ≤ -1 / 8 := by
      have hprod : (1 / 8 : ℝ) ≤ (Lq : ℝ) * ((q : ℝ) / (2 * (K : ℝ))) := by
        have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
        have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
        calc (1 / 8 : ℝ) = ((K : ℝ) / (4 * (q : ℝ))) * ((q : ℝ) / (2 * (K : ℝ))) := by
              field_simp; ring
          _ ≤ (Lq : ℝ) * ((q : ℝ) / (2 * (K : ℝ))) :=
              mul_le_mul_of_nonneg_right hLq_ge (by positivity)
      linarith
    exact hpow_le.trans (Real.exp_le_exp.mpr hexp_arg)
  have halg_le_thr :
      alg Lq ≤ unboundedThroughput jobs (greedyBucketActiveSet jobs K q).toFinset := by
    set centers := greedyCenters B Lq
    have hqne : q ≠ 0 := by omega
    have hAq : (greedyBucketActiveSet jobs K q).toFinset =
        centers.toFinset.biUnion (block q) := by
      ext s
      simp only [greedyBucketActiveSet, hqne, ↓reduceIte, List.mem_toFinset, List.mem_flatMap,
        Finset.mem_biUnion, mem_blockList_iff]
      rfl
    let hitByCenters : Job → Bool := fun j ↦ centers.any fun t ↦ inWindowBool t j
    have halg_eq : alg Lq = listWeight (B.filter hitByCenters) := by
      have hspec := (greedyStep_foldl_spec B Lq).1
      have hst_eq : (st Lq).2 = centers := rfl
      have hcompl : ∀ j, hitByCenters j = !((st Lq).2.all fun t ↦ !inWindowBool t j) := by
        intro j
        simp [hitByCenters, hst_eq, List.any_eq_not_all_not]
      have hsplit := listWeight_filter_add B (fun j ↦ (st Lq).2.all fun t ↦ !inWindowBool t j)
      have hfilt_eq : B.filter hitByCenters =
          B.filter (fun j ↦ !((st Lq).2.all fun t ↦ !inWindowBool t j)) := by
        congr 1; funext j; exact hcompl j
      dsimp only [alg, st] at hsplit hfilt_eq ⊢
      rw [hfilt_eq, hspec]
      omega
    rw [halg_eq]
    let Q : Job → Bool := fun j ↦
      (isFeasibleJobBool K j && decide (j.processingTime ≤ K / 2) &&
        decide (jobBucket K j.processingTime = q)) && hitByCenters j
    have hsub_comp :
        Finset.univ.filter (fun i : Fin jobs.length ↦ Q (jobs[i]) = true) ⊆
        unboundedCompleted jobs (greedyBucketActiveSet jobs K q).toFinset := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q, Bool.and_eq_true,
        decide_eq_true_eq, isFeasibleJobBool_eq_true_iff, Job.isFeasibleWithin_iff] at hi
      rcases hi with ⟨⟨⟨⟨hp1, _, hpW⟩, hple⟩, hbq⟩, hhit⟩
      simp only [hitByCenters, List.any_eq_true, inWindowBool_eq_true_iff] at hhit
      obtain ⟨t, htC, htW⟩ := hhit
      have hpq : (jobs[i]).processingTime ≤ q := by
        have := (jobBucket_spec hp1 hple).2.1
        rwa [hbq] at this
      rw [mem_unboundedCompleted, hAq]
      have hsubB : block q t ⊆ centers.toFinset.biUnion (block q) :=
        Finset.subset_biUnion_of_mem (block q) (List.mem_toFinset.mpr htC)
      exact (card_block_inter_window_ge hpq hpW htW).trans
        (Finset.card_le_card (Finset.inter_subset_inter_right hsubB))
    have hsum_eq : listWeight (B.filter hitByCenters) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin jobs.length ↦ Q (jobs[i]) = true),
          (jobs[i]).weight := by
      rw [sum_filter_eq_listWeight_filter jobs Q]
      simp only [B, bucketJobsList, List.filter_filter, Q]
      congr 2; funext j; simp [Bool.and_comm]
    rw [hsum_eq, unboundedThroughput_eq_sum]
    exact Finset.sum_le_sum_of_subset hsub_comp
  have hindLq := hind Lq
  have hopt_nonneg : (0 : ℝ) ≤ (optBucketWeight jobs Astar K q : ℝ) := Nat.cast_nonneg _
  have hbound1 : (1 - Real.exp (-1 / 8 : ℝ)) * (optBucketWeight jobs Astar K q : ℝ) ≤
      (alg Lq : ℝ) := by
    have : (1 - (q : ℝ) / (2 * (K : ℝ))) ^ Lq * (optBucketWeight jobs Astar K q : ℝ) ≤
        Real.exp (-1 / 8 : ℝ) * (optBucketWeight jobs Astar K q : ℝ) :=
      mul_le_mul_of_nonneg_right hexp_bound hopt_nonneg
    linarith
  exact hbound1.trans (by exact_mod_cast halg_le_thr)

/-! ### Polynomial-time computability of regular-bucket subroutines -/

/-- `List.range` is polynomial-time from unary input to a list of unary naturals. -/
theorem computableInPolyTime_listRange :
    ComputableInPolyTime List.range encUnary (encList encUnary) := by
  have hrep :
      ComputableInPolyTime (fun n : ℕ ↦ List.replicate n false) encUnary (encList encBool) :=
    ComputableInPolyTime.replicate ComputableInPolyTime.id' (ComputableInPolyTime.const false)
  have hzip : ComputableInPolyTime (fun n : ℕ ↦ (List.replicate n false).zipIdx)
      encUnary (encList (encPair encBool encUnary)) :=
    (ComputableInPolyTime.zipIdx encBool).comp hrep
  have hmap : ComputableInPolyTime (fun n : ℕ ↦ ((List.replicate n false).zipIdx).map Prod.snd)
      encUnary (encList encUnary) :=
    ComputableInPolyTime.mapWith
      ((ComputableInPolyTime.snd encBool encUnary).comp
        (ComputableInPolyTime.snd encBool (encPair encBool encUnary)))
      (ComputableInPolyTime.const false) hzip
  refine hmap.of_enc_eq fun n ↦ congrArg (encList encUnary) ?_
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp

/-- Division of two unary naturals is polynomial-time with unary output. -/
theorem computableInPolyTime_unary_div :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1 / p.2) (encPair encUnary encUnary) encUnary := by
  have h1 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.fst encUnary encUnary
  have h2 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.snd encUnary encUnary
  have hdiv : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1 / p.2) (encPair encUnary encUnary) encNat :=
    ComputableInPolyTime.binary_div.comp
      ((ComputableInPolyTime.unary_to_binary.comp h1).prod
        (ComputableInPolyTime.unary_to_binary.comp h2))
  have hmin := ComputableInPolyTime.binary_min_unary' h1 hdiv
  exact hmin.of_enc_eq fun p ↦ congrArg encUnary (Nat.min_eq_right (Nat.div_le_self p.1 p.2)).symm

/-- Binary natural `≤` is polynomial-time. -/
theorem computableInPolyTime_binary_le' {α : Type} {encIn : α ↪ List Bool}
    {left right : α → ℕ} (hleft : ComputableInPolyTime left encIn encNat)
    (hright : ComputableInPolyTime right encIn encNat) :
    ComputableInPolyTime (fun a ↦ decide (left a ≤ right a)) encIn encBool := by
  have hlt := ComputableInPolyTime.binary_lt' hright hleft
  have hnot := ComputableInPolyTime.bool_not.comp hlt
  exact hnot.of_enc_eq fun a ↦ congrArg encBool (by
    by_cases h : left a ≤ right a
    · simp [h]
    · simp [h, not_le.mp h])

/-- `List.contains` is polynomial-time for any lawful `BEq` type. -/
theorem computableInPolyTime_listContains {α : Type} [BEq α] [LawfulBEq α]
    (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun p : List α × α ↦ p.1.contains p.2)
      (encPair (encList enc) enc) encBool := by
  have hany := ComputableInPolyTime.anyWithInput
    (encIn := encPair (encList enc) enc) (encA := enc)
    (list := fun p : List α × α ↦ p.1)
    (test := fun (p : List α × α) (y : α) ↦ p.2 == y)
    (ComputableInPolyTime.fst (encList enc) enc)
    (ComputableInPolyTime.beq
      ((ComputableInPolyTime.snd (encList enc) enc).comp
        (ComputableInPolyTime.fst (encPair (encList enc) enc) enc))
      (ComputableInPolyTime.snd (encPair (encList enc) enc) enc))
  refine hany.of_enc_eq fun p ↦ congrArg encBool (Bool.eq_iff_iff.mpr ?_)
  simp only [List.contains_eq_mem, decide_eq_true_eq, List.any_eq_true, beq_iff_eq]
  exact ⟨fun h ↦ ⟨p.2, h, rfl⟩, fun ⟨_, hy, h⟩ ↦ h ▸ hy⟩

/-- A selection fold (`argmax` / `argmin`) that always retains either `init x` or an element of
`list x` is polynomial-time whenever its components are polynomial-time. -/
theorem computableInPolyTime_foldl_choose {γ α π : Type}
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {encP : π ↪ List Bool}
    {par : γ → π} {list : γ → List α} {init : γ → α} {pick : π → α → α → Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hinit : ComputableInPolyTime init encIn encA)
    (hpick : ComputableInPolyTime (fun p : (π × α) × α ↦ pick p.1.1 p.1.2 p.2)
      (encPair (encPair encP encA) encA) encBool) :
    ComputableInPolyTime
      (fun x ↦ (list x).foldl (fun best cur ↦ if pick (par x) best cur then cur else best) (init x))
      encIn encA := by
  have hstep : ComputableInPolyTime
      (fun p : (π × α) × α ↦ if pick p.1.1 p.1.2 p.2 then p.2 else p.1.2)
      (encPair (encPair encP encA) encA) encA :=
    hpick.ite
      (ComputableInPolyTime.snd (encPair encP encA) encA)
      ((ComputableInPolyTime.snd encP encA).comp
        (ComputableInPolyTime.fst (encPair encP encA) encA))
  refine (ComputableInPolyTime.foldlWith_spec
    (encL := encList encA) (step := fun p best cur ↦ if pick p best cur then cur else best)
    hpar hlist hinit hstep
    (invariant := fun x _ st ↦ st = init x ∨ st ∈ list x)
    (hbase := fun _ ↦ Or.inl rfl)
    (hpreserve := fun x consumed st val hpref hst ↦ by
      split_ifs
      · exact Or.inr (hpref.subset (by simp))
      · exact hst)
    (size := fun x ↦ (encA (init x)).length + (encList encA (list x)).length)
    (hsize := hinit.polyBounded_length.add hlist.polyBounded_length)
    (hbound := fun x _ st _ hst ↦ by
      rcases hst with rfl | hmem
      · omega
      · have hle := SizedListEncoding.length_elem_le (encA := encA) (encL := encList encA)
          (list x) st hmem
        omega)).1

private def powersIterStep (bound : ℕ) (st : ℕ × List ℕ) : ℕ × List ℕ :=
  if st.1 ≤ bound then (2 * st.1, st.1 :: st.2) else st

private lemma powersIterStep_iterate_snd :
    ∀ (fuel cur bound : ℕ) (acc : List ℕ),
      ((powersIterStep bound)^[fuel] (cur, acc)).2 =
        (powersUpToAux fuel cur bound).reverse ++ acc := by
  intro fuel
  induction fuel with
  | zero => intro cur bound acc; simp [powersUpToAux]
  | succ f ih =>
    intro cur bound acc
    rw [Function.iterate_succ_apply]
    unfold powersUpToAux
    have hstep_eq : powersIterStep bound (cur, acc) =
        if cur ≤ bound then (2 * cur, cur :: acc) else (cur, acc) := rfl
    rw [hstep_eq]
    split_ifs with hle
    · rw [ih (2 * cur) bound (cur :: acc)]
      simp
    · have hid : ∀ k, (powersIterStep bound)^[k] (cur, acc) = (cur, acc) := by
        intro k
        induction k with
        | zero => rfl
        | succ m ihm =>
          rw [Function.iterate_succ_apply', ihm]
          simp [powersIterStep, hle]
      rw [hid f]
      simp

/-- `bucketSizesList` is polynomial-time from unary `K` to unary bucket sizes. -/
theorem computableInPolyTime_bucketSizesList :
    ComputableInPolyTime bucketSizesList encUnary (encList encUnary) := by
  have hqm : ComputableInPolyTime (fun K : ℕ ↦ K / 2) encUnary encUnary :=
    computableInPolyTime_unary_div.comp
      (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 2))
  have hstep : ComputableInPolyTime (fun p : ℕ × (ℕ × List ℕ) ↦ powersIterStep p.1 p.2)
      (encPair encUnary (encPair encUnary (encList encUnary)))
      (encPair encUnary (encList encUnary)) := by
    let p1 := ComputableInPolyTime.fst encUnary (encPair encUnary (encList encUnary))
    let p2 := ComputableInPolyTime.snd encUnary (encPair encUnary (encList encUnary))
    let cur := (ComputableInPolyTime.fst encUnary (encList encUnary)).comp p2
    let acc := (ComputableInPolyTime.snd encUnary (encList encUnary)).comp p2
    have hcond : ComputableInPolyTime (fun p : ℕ × (ℕ × List ℕ) ↦ decide (p.2.1 ≤ p.1))
        (encPair encUnary (encPair encUnary (encList encUnary))) encBool :=
      ComputableInPolyTime.unary_le' cur p1
    have hnext : ComputableInPolyTime
        (fun p : ℕ × (ℕ × List ℕ) ↦ (2 * p.2.1, p.2.1 :: p.2.2))
        (encPair encUnary (encPair encUnary (encList encUnary)))
        (encPair encUnary (encList encUnary)) :=
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) cur).prod
        ((ComputableInPolyTime.cons encUnary).comp (cur.prod acc))
    exact hcond.ite_decide hnext p2
  have hiter := (ComputableInPolyTime.iterateWith_spec
    (encIn := encUnary) (encState := encPair encUnary (encList encUnary)) (encPar := encUnary)
    (par := fun qm : ℕ ↦ qm) (count := fun qm : ℕ ↦ qm + 1)
    (init := fun _ : ℕ ↦ (1, ([] : List ℕ))) (step := powersIterStep)
    ComputableInPolyTime.id'
    (ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.const (1, []))
    hstep
    (invariant := fun qm i st ↦ st.1 ≤ 2 * (qm + 1) ∧ st.2.length ≤ i ∧ ∀ x ∈ st.2, x ≤ qm)
    (hbase := fun qm ↦ ⟨by omega, le_rfl, by simp⟩)
    (hpreserve := fun qm i st _ ⟨h1, h2, h3⟩ ↦ by
      unfold powersIterStep
      split_ifs with hle
      · refine ⟨by omega, by simp; omega, fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hle
        · exact h3 x hx'
      · exact ⟨h1, by omega, h3⟩)
    (size := fun qm ↦ 4 * (qm + 1) + 1 + (qm + 1) * (2 * qm + 1))
    (hsize := by
      have hid : PolyBounded (fun qm : ℕ ↦ (encUnary qm).length) (fun qm ↦ qm) := by
        simpa [encUnary_apply] using
          (PolyBounded.self (size := fun qm : ℕ ↦ (encUnary qm).length))
      exact (((PolyBounded.const 4).mul (hid.add (PolyBounded.const 1))).add
        (PolyBounded.const 1)).add
        ((hid.add (PolyBounded.const 1)).mul
          (((PolyBounded.const 2).mul hid).add (PolyBounded.const 1))))
    (hbound := fun qm i st hi ⟨h1, h2, h3⟩ ↦ by
      rw [length_encPair]
      have hlen1 : (encUnary st.1).length = st.1 := by simp [encUnary_apply]
      have hlen2 : (encList encUnary st.2).length ≤ st.2.length * (2 * qm + 1) :=
        length_encList_le encUnary st.2 fun x hx ↦ by
          simpa [encUnary_apply] using h3 x hx
      have hmul : st.2.length * (2 * qm + 1) ≤ (qm + 1) * (2 * qm + 1) :=
        Nat.mul_le_mul_right _ (h2.trans hi)
      omega)).1
  have hpows_qm : ComputableInPolyTime (fun qm : ℕ ↦ powersUpToAux (qm + 1) 1 qm)
      encUnary (encList encUnary) := by
    have hrev := (ComputableInPolyTime.listReverse encUnary).comp
      ((ComputableInPolyTime.snd encUnary (encList encUnary)).comp hiter)
    exact hrev.of_enc_eq fun qm ↦ congrArg (encList encUnary) (by
      have := powersIterStep_iterate_snd (qm + 1) 1 qm []
      simp only [List.append_nil] at this
      change powersUpToAux (qm + 1) 1 qm = (((powersIterStep qm)^[qm + 1] (1, [])).2).reverse
      rw [this, List.reverse_reverse])
  have hpows : ComputableInPolyTime (fun K : ℕ ↦ powersUpToAux (K / 2 + 1) 1 (K / 2))
      encUnary (encList encUnary) := hpows_qm.comp hqm
  have hcont : ComputableInPolyTime
      (fun K : ℕ ↦ (powersUpToAux (K / 2 + 1) 1 (K / 2)).contains (K / 2)) encUnary encBool :=
    (computableInPolyTime_listContains encUnary).comp (hpows.prod hqm)
  have hsing : ComputableInPolyTime (fun K : ℕ ↦ [K / 2]) encUnary (encList encUnary) :=
    (ComputableInPolyTime.cons encUnary).comp (hqm.prod (ComputableInPolyTime.const []))
  have happ : ComputableInPolyTime
      (fun K : ℕ ↦ powersUpToAux (K / 2 + 1) 1 (K / 2) ++ [K / 2]) encUnary (encList encUnary) :=
    (ComputableInPolyTime.listAppend encUnary).comp (hpows.prod hsing)
  have hnonempty := hcont.ite hpows happ
  have hzero : ComputableInPolyTime (fun K : ℕ ↦ decide (K / 2 = 0)) encUnary encBool :=
    ComputableInPolyTime.decide_eq' hqm (ComputableInPolyTime.const 0)
  exact hzero.ite_decide (ComputableInPolyTime.const []) hnonempty

/-- `jobBucket` is polynomial-time for unary `K` and binary `p`. -/
theorem computableInPolyTime_jobBucket :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ jobBucket p.1 p.2)
      (encPair encUnary encNat) encUnary := by
  have hK := ComputableInPolyTime.fst encUnary encNat
  have hp := ComputableInPolyTime.snd encUnary encNat
  have hlist := computableInPolyTime_bucketSizesList.comp hK
  have hfilt : ComputableInPolyTime
      (fun x : ℕ × ℕ ↦ (bucketSizesList x.1).filter fun q ↦ decide (x.2 ≤ q))
      (encPair encUnary encNat) (encList encUnary) :=
    ComputableInPolyTime.filterWithInput hlist
      (computableInPolyTime_binary_le'
        (hp.comp (ComputableInPolyTime.fst (encPair encUnary encNat) encUnary))
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.snd (encPair encUnary encNat) encUnary)))
  have hfall : ComputableInPolyTime (fun x : ℕ × ℕ ↦ x.1 / 2) (encPair encUnary encNat) encUnary :=
    computableInPolyTime_unary_div.comp (hK.prod (ComputableInPolyTime.const 2))
  exact ComputableInPolyTime.listHeadDWithInput hfilt hfall

/-- `isFeasibleJobBool` is polynomial-time for unary `K` and binary `Job`. -/
theorem computableInPolyTime_isFeasibleJobBool :
    ComputableInPolyTime (fun p : ℕ × Job ↦ isFeasibleJobBool p.1 p.2)
      (encPair encUnary encJob) encBool := by
  have hK := ComputableInPolyTime.fst encUnary encJob
  have hj := ComputableInPolyTime.snd encUnary encJob
  have hr := computableInPolyTime_job_release.comp hj
  have hd := computableInPolyTime_job_deadline.comp hj
  have hp := computableInPolyTime_job_processingTime.comp hj
  have h1 : ComputableInPolyTime (fun p : ℕ × Job ↦ decide (0 < p.2.processingTime))
      (encPair encUnary encJob) encBool :=
    ComputableInPolyTime.binary_pos.comp hp
  have h2 : ComputableInPolyTime (fun p : ℕ × Job ↦ decide (p.2.processingTime ≤ p.1))
      (encPair encUnary encJob) encBool :=
    computableInPolyTime_binary_le' hp (ComputableInPolyTime.unary_to_binary.comp hK)
  have h3 : ComputableInPolyTime (fun p : ℕ × Job ↦ decide (p.2.release ≤ p.2.deadline))
      (encPair encUnary encJob) encBool :=
    ComputableInPolyTime.intBin_le' hr hd
  have h4 : ComputableInPolyTime
      (fun p : ℕ × Job ↦ decide ((p.2.processingTime : ℤ) ≤ p.2.deadline - p.2.release + 1))
      (encPair encUnary encJob) encBool :=
    ComputableInPolyTime.intBin_le'
      (ComputableInPolyTime.intBin_natCast.comp hp)
      (ComputableInPolyTime.intBin_add'
        (ComputableInPolyTime.intBin_sub' hd hr) (ComputableInPolyTime.const 1))
  exact ((h1.bool_and' h2).bool_and' h3).bool_and' h4

/-- `inWindowBool` is polynomial-time. -/
theorem computableInPolyTime_inWindowBool :
    ComputableInPolyTime (fun p : ℤ × Job ↦ inWindowBool p.1 p.2)
      (encPair encIntBin encJob) encBool := by
  have ht := ComputableInPolyTime.fst encIntBin encJob
  have hj := ComputableInPolyTime.snd encIntBin encJob
  exact (ComputableInPolyTime.intBin_le' (computableInPolyTime_job_release.comp hj) ht).bool_and'
    (ComputableInPolyTime.intBin_le' ht (computableInPolyTime_job_deadline.comp hj))

/-- `hitWeight` is polynomial-time. -/
theorem computableInPolyTime_hitWeight :
    ComputableInPolyTime (fun p : List Job × ℤ ↦ hitWeight p.1 p.2)
      (encPair (encList encJob) encIntBin) encNat := by
  have hl := ComputableInPolyTime.fst (encList encJob) encIntBin
  have ht := ComputableInPolyTime.snd (encList encJob) encIntBin
  have hfilt : ComputableInPolyTime
      (fun p : List Job × ℤ ↦ p.1.filter (inWindowBool p.2))
      (encPair (encList encJob) encIntBin) (encList encJob) :=
    ComputableInPolyTime.filterWithInput hl
      (computableInPolyTime_inWindowBool.comp
        ((ht.comp (ComputableInPolyTime.fst (encPair (encList encJob) encIntBin) encJob)).prod
          (ComputableInPolyTime.snd (encPair (encList encJob) encIntBin) encJob)))
  have hweights : ComputableInPolyTime
      (fun p : List Job × ℤ ↦ (p.1.filter (inWindowBool p.2)).map Job.weight)
      (encPair (encList encJob) encIntBin) (encList encNat) :=
    ComputableInPolyTime.mapWith
      (computableInPolyTime_job_weight.comp (ComputableInPolyTime.snd encBool encJob))
      (ComputableInPolyTime.const false) hfilt
  exact ComputableInPolyTime.binary_sum.comp hweights

/-- `bestCenter` is polynomial-time. -/
theorem computableInPolyTime_bestCenter :
    ComputableInPolyTime bestCenter (encList encJob) encIntBin := by
  have hcands : ComputableInPolyTime (fun l : List Job ↦ l.map Job.release)
      (encList encJob) (encList encIntBin) :=
    ComputableInPolyTime.mapWith
      (computableInPolyTime_job_release.comp (ComputableInPolyTime.snd encBool encJob))
      (ComputableInPolyTime.const false) ComputableInPolyTime.id'
  have hhead : ComputableInPolyTime (fun l : List Job ↦ l.headD ⟨0, 0, 0, 0⟩)
      (encList encJob) encJob :=
    ComputableInPolyTime.headD (encA := encJob) (encL := encList encJob) (⟨0, 0, 0, 0⟩ : Job)
  have hinit : ComputableInPolyTime (fun l : List Job ↦ (l.headD ⟨0, 0, 0, 0⟩).release)
      (encList encJob) encIntBin :=
    (computableInPolyTime_job_release.comp hhead).of_enc_eq fun _ ↦ congrArg encIntBin rfl
  let encQ := encPair (encPair (encList encJob) encIntBin) encIntBin
  have hleft : ComputableInPolyTime (fun p : (List Job × ℤ) × ℤ ↦ hitWeight p.1.1 p.1.2)
      encQ encNat :=
    (computableInPolyTime_hitWeight.comp
      (ComputableInPolyTime.fst (encPair (encList encJob) encIntBin) encIntBin)).of_enc_eq
      fun _ ↦ congrArg encNat rfl
  have hpairR : ComputableInPolyTime (fun p : (List Job × ℤ) × ℤ ↦ (p.1.1, p.2))
      encQ (encPair (encList encJob) encIntBin) :=
    (((ComputableInPolyTime.fst (encList encJob) encIntBin).comp
      (ComputableInPolyTime.fst (encPair (encList encJob) encIntBin) encIntBin)).prod
      (ComputableInPolyTime.snd (encPair (encList encJob) encIntBin) encIntBin)).of_enc_eq
      fun _ ↦ congrArg (encPair (encList encJob) encIntBin) rfl
  have hright : ComputableInPolyTime (fun p : (List Job × ℤ) × ℤ ↦ hitWeight p.1.1 p.2)
      encQ encNat :=
    (computableInPolyTime_hitWeight.comp hpairR).of_enc_eq fun _ ↦ congrArg encNat rfl
  have hpick : ComputableInPolyTime
      (fun p : (List Job × ℤ) × ℤ ↦ decide (hitWeight p.1.1 p.1.2 < hitWeight p.1.1 p.2))
      encQ encBool :=
    ComputableInPolyTime.binary_lt' hleft hright
  have hres := computableInPolyTime_foldl_choose
    (pick := fun l best cur ↦ decide (hitWeight l best < hitWeight l cur))
    ComputableInPolyTime.id' hcands hinit hpick
  refine hres.of_enc_eq fun l ↦ congrArg encIntBin ?_
  unfold bestCenter
  simp only [decide_eq_true_eq]

/-- `greedyStep` is polynomial-time. -/
theorem computableInPolyTime_greedyStep :
    ComputableInPolyTime greedyStep
      (encPair (encList encJob) (encList encIntBin))
      (encPair (encList encJob) (encList encIntBin)) := by
  let encSt := encPair (encList encJob) (encList encIntBin)
  have h1 := ComputableInPolyTime.fst (encList encJob) (encList encIntBin)
  have h2 := ComputableInPolyTime.snd (encList encJob) (encList encIntBin)
  have ht : ComputableInPolyTime (fun st : List Job × List ℤ ↦ bestCenter st.1)
      encSt encIntBin :=
    (computableInPolyTime_bestCenter.comp h1).of_enc_eq fun _ ↦ congrArg encIntBin rfl
  have hrem : ComputableInPolyTime
      (fun st : List Job × List ℤ ↦ st.1.filter fun j ↦ !inWindowBool (bestCenter st.1) j)
      encSt (encList encJob) := by
    have hpred : ComputableInPolyTime
        (fun p : (List Job × List ℤ) × Job ↦ !inWindowBool (bestCenter p.1.1) p.2)
        (encPair encSt encJob) encBool :=
      (ComputableInPolyTime.bool_not.comp
        (computableInPolyTime_inWindowBool.comp
          ((ht.comp (ComputableInPolyTime.fst encSt encJob)).prod
            (ComputableInPolyTime.snd encSt encJob)))).of_enc_eq fun _ ↦ congrArg encBool rfl
    exact ComputableInPolyTime.filterWithInput h1 hpred
  have hcons : ComputableInPolyTime
      (fun st : List Job × List ℤ ↦ bestCenter st.1 :: st.2)
      encSt (encList encIntBin) :=
    ((ComputableInPolyTime.cons encIntBin).comp (ht.prod h2)).of_enc_eq
      fun _ ↦ congrArg (encList encIntBin) rfl
  exact (hrem.prod hcons).of_enc_eq fun _ ↦ congrArg encSt (by unfold greedyStep; rfl)

private lemma bestCenter_mem_or_zero (l : List Job) :
    bestCenter l = 0 ∨ ∃ j ∈ l, bestCenter l = j.release := by
  unfold bestCenter
  have hfold : ∀ (cands : List ℤ) (init : ℤ),
      cands.foldl
        (fun best t ↦ if hitWeight l best < hitWeight l t then t else best) init = init ∨
      cands.foldl
        (fun best t ↦ if hitWeight l best < hitWeight l t then t else best) init ∈ cands := by
    intro cands
    induction cands with
    | nil => intro init; exact Or.inl rfl
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, List.mem_cons]
      rcases ih (if hitWeight l init < hitWeight l x then x else init) with h | h
      · rw [h]; split_ifs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · exact Or.inr (Or.inr h)
  rcases hfold (l.map Job.release) (l.headD ⟨0, 0, 0, 0⟩).release with h | h
  · rw [h]
    cases l with
    | nil => exact Or.inl rfl
    | cons j _ => exact Or.inr ⟨j, List.mem_cons_self, rfl⟩
  · obtain ⟨j, hj, heq⟩ := List.mem_map.mp h
    exact Or.inr ⟨j, hj, heq.symm⟩

/-- `greedyCenters` is polynomial-time for binary jobs and unary step count. -/
theorem computableInPolyTime_greedyCenters :
    ComputableInPolyTime (fun p : List Job × ℕ ↦ greedyCenters p.1 p.2)
      (encPair (encList encJob) encUnary) (encList encIntBin) := by
  have hrels : ComputableInPolyTime (fun p : List Job × ℕ ↦ p.1.map Job.release)
      (encPair (encList encJob) encUnary) (encList encIntBin) :=
    ComputableInPolyTime.mapWith
      (computableInPolyTime_job_release.comp (ComputableInPolyTime.snd encBool encJob))
      (ComputableInPolyTime.const false) (ComputableInPolyTime.fst (encList encJob) encUnary)
  have hB : PolyBounded (fun p : List Job × ℕ ↦ (encPair (encList encJob) encUnary p).length)
      (fun p ↦ (encIntBin 0).length + (encList encIntBin (p.1.map Job.release)).length) :=
    (PolyBounded.const _).add hrels.polyBounded_length
  have hstepsPB : PolyBounded (fun p : List Job × ℕ ↦ (encPair (encList encJob) encUnary p).length)
      (fun p ↦ p.2) :=
    (ComputableInPolyTime.snd (encList encJob) encUnary).polyBounded
  have hjobsPB : PolyBounded (fun p : List Job × ℕ ↦ (encPair (encList encJob) encUnary p).length)
      (fun p ↦ (encList encJob p.1).length) :=
    (ComputableInPolyTime.fst (encList encJob) encUnary).polyBounded_length
  have hiter := (ComputableInPolyTime.iterate_spec
    (encIn := encPair (encList encJob) encUnary)
    (encState := encPair (encList encJob) (encList encIntBin))
    (count := fun p : List Job × ℕ ↦ p.2)
    (init := fun p : List Job × ℕ ↦ (p.1, ([] : List ℤ)))
    (step := greedyStep)
    (ComputableInPolyTime.snd (encList encJob) encUnary)
    ((ComputableInPolyTime.fst (encList encJob) encUnary).prod (ComputableInPolyTime.const []))
    computableInPolyTime_greedyStep
    (invariant := fun p i st ↦
      st.1 <+ p.1 ∧ st.2.length ≤ i ∧
      ∀ t ∈ st.2, (encIntBin t).length ≤
        (encIntBin 0).length + (encList encIntBin (p.1.map Job.release)).length)
    (hbase := fun _ ↦ ⟨List.Sublist.refl _, le_rfl, by simp⟩)
    (hpreserve := fun p i st _ ⟨hsub, hlen, hmem⟩ ↦ by
      refine ⟨List.filter_sublist.trans hsub, by simp [greedyStep]; omega, fun t ht ↦ ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht'
      · rcases bestCenter_mem_or_zero st.1 with h0 | ⟨j, hj, heq⟩
        · rw [h0]; omega
        · rw [heq]
          have hj_rel : j.release ∈ p.1.map Job.release :=
            List.mem_map.mpr ⟨j, hsub.subset hj, rfl⟩
          have hle := SizedListEncoding.length_elem_le (encA := encIntBin)
            (encL := encList encIntBin) (p.1.map Job.release) j.release hj_rel
          omega
      · exact hmem t ht')
    (size := fun p ↦ 2 * (encList encJob p.1).length + 1 +
      p.2 * (2 * ((encIntBin 0).length + (encList encIntBin (p.1.map Job.release)).length) + 1))
    (hsize := (((PolyBounded.const 2).mul hjobsPB).add (PolyBounded.const 1)).add
      (hstepsPB.mul (((PolyBounded.const 2).mul hB).add (PolyBounded.const 1))))
    (hbound := fun p i st hi ⟨hsub, hlen, hmem⟩ ↦ by
      rw [length_encPair]
      have h1 : (encList encJob st.1).length ≤ (encList encJob p.1).length :=
        length_encList_sublist encJob hsub
      have h2 := length_encList_le encIntBin st.2 hmem
      have h3 := Nat.mul_le_mul_right
        (2 * ((encIntBin 0).length + (encList encIntBin (p.1.map Job.release)).length) + 1)
        (hlen.trans hi)
      omega)).1
  have hsnd := (ComputableInPolyTime.snd (encList encJob) (encList encIntBin)).comp hiter
  refine hsnd.of_enc_eq fun p ↦ congrArg (encList encIntBin) ?_
  have hfold_iter : ∀ (s : ℕ) (st : List Job × List ℤ),
      (List.range s).foldl (fun st _ ↦ greedyStep st) st = greedyStep^[s] st := by
    intro s
    induction s with
    | zero => intro st; rfl
    | succ k ih =>
      intro st
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, Function.iterate_succ_apply', ih]
  dsimp only [greedyCenters]
  rw [hfold_iter]
  rfl

/-- `blockList` is polynomial-time for unary `q` and binary integer center `t`. -/
theorem computableInPolyTime_blockList :
    ComputableInPolyTime (fun p : ℕ × ℤ ↦ blockList p.1 p.2)
      (encPair encUnary encIntBin) (encList encIntBin) := by
  have hq := ComputableInPolyTime.fst encUnary encIntBin
  have ht := ComputableInPolyTime.snd encUnary encIntBin
  have hrange : ComputableInPolyTime (fun p : ℕ × ℤ ↦ List.range (2 * p.1))
      (encPair encUnary encIntBin) (encList encUnary) :=
    computableInPolyTime_listRange.comp
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hq)
  exact ComputableInPolyTime.mapWith
    (ComputableInPolyTime.intBin_add'
      (ComputableInPolyTime.intBin_add'
        (ComputableInPolyTime.intBin_sub'
          (ht.comp (ComputableInPolyTime.fst (encPair encUnary encIntBin) encUnary))
          (ComputableInPolyTime.intBin_natCast_unary.comp
            (hq.comp (ComputableInPolyTime.fst (encPair encUnary encIntBin) encUnary))))
        (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.intBin_natCast_unary.comp
        (ComputableInPolyTime.snd (encPair encUnary encIntBin) encUnary)))
    ComputableInPolyTime.id' hrange

/-- `bucketJobsList` is polynomial-time for binary jobs, unary `K`, and unary `q`. -/
theorem computableInPolyTime_bucketJobsList :
    ComputableInPolyTime (fun p : (List Job × ℕ) × ℕ ↦ bucketJobsList p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encJob) encUnary) encUnary) (encList encJob) := by
  let encP := encPair (encPair (encList encJob) encUnary) encUnary
  have hjobs : ComputableInPolyTime (fun p : (List Job × ℕ) × ℕ ↦ p.1.1) encP (encList encJob) :=
    (ComputableInPolyTime.fst (encList encJob) encUnary).comp
      (ComputableInPolyTime.fst (encPair (encList encJob) encUnary) encUnary)
  have hK : ComputableInPolyTime (fun p : (List Job × ℕ) × ℕ ↦ p.1.2) encP encUnary :=
    (ComputableInPolyTime.snd (encList encJob) encUnary).comp
      (ComputableInPolyTime.fst (encPair (encList encJob) encUnary) encUnary)
  have hq : ComputableInPolyTime (fun p : (List Job × ℕ) × ℕ ↦ p.2) encP encUnary :=
    ComputableInPolyTime.snd (encPair (encList encJob) encUnary) encUnary
  have hP := ComputableInPolyTime.fst encP encJob
  have hj := ComputableInPolyTime.snd encP encJob
  have hfeas := computableInPolyTime_isFeasibleJobBool.comp ((hK.comp hP).prod hj)
  have hleHalf := computableInPolyTime_binary_le'
    (computableInPolyTime_job_processingTime.comp hj)
    (ComputableInPolyTime.unary_to_binary.comp
      (computableInPolyTime_unary_div.comp ((hK.comp hP).prod (ComputableInPolyTime.const 2))))
  have hbuck := ComputableInPolyTime.decide_eq'
    (computableInPolyTime_jobBucket.comp
      ((hK.comp hP).prod (computableInPolyTime_job_processingTime.comp hj)))
    (hq.comp hP)
  exact ComputableInPolyTime.filterWithInput hjobs ((hfeas.bool_and' hleHalf).bool_and' hbuck)

/-- `greedyBucketActiveSet` is polynomial-time for binary jobs, unary `K`, and unary `q`. -/
theorem computableInPolyTime_greedyBucketActiveSet :
    ComputableInPolyTime (fun p : (List Job × ℕ) × ℕ ↦ greedyBucketActiveSet p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encJob) encUnary) encUnary) (encList encIntBin) := by
  let encP := encPair (encPair (encList encJob) encUnary) encUnary
  have hK : ComputableInPolyTime (fun p : (List Job × ℕ) × ℕ ↦ p.1.2) encP encUnary :=
    (ComputableInPolyTime.snd (encList encJob) encUnary).comp
      (ComputableInPolyTime.fst (encPair (encList encJob) encUnary) encUnary)
  have hq : ComputableInPolyTime (fun p : (List Job × ℕ) × ℕ ↦ p.2) encP encUnary :=
    ComputableInPolyTime.snd (encPair (encList encJob) encUnary) encUnary
  have hsteps : ComputableInPolyTime (fun p : (List Job × ℕ) × ℕ ↦ p.1.2 / (2 * p.2))
      encP encUnary :=
    computableInPolyTime_unary_div.comp
      (hK.prod (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hq))
  have hcenters : ComputableInPolyTime
      (fun p : (List Job × ℕ) × ℕ ↦
        greedyCenters (bucketJobsList p.1.1 p.1.2 p.2) (p.1.2 / (2 * p.2)))
      encP (encList encIntBin) :=
    computableInPolyTime_greedyCenters.comp (computableInPolyTime_bucketJobsList.prod hsteps)
  have hflat : ComputableInPolyTime
      (fun p : (List Job × ℕ) × ℕ ↦
        (greedyCenters (bucketJobsList p.1.1 p.1.2 p.2) (p.1.2 / (2 * p.2))).flatMap
          (blockList p.2))
      encP (encList encIntBin) :=
    ComputableInPolyTime.flatMapWithInput hcenters
      (computableInPolyTime_blockList.comp
        ((hq.comp (ComputableInPolyTime.fst encP encIntBin)).prod
          (ComputableInPolyTime.snd encP encIntBin)))
  have hq0 : ComputableInPolyTime (fun p : (List Job × ℕ) × ℕ ↦ decide (p.2 = 0)) encP encBool :=
    ComputableInPolyTime.decide_eq' hq (ComputableInPolyTime.const 0)
  exact hq0.ite_decide (ComputableInPolyTime.const []) hflat

end Papers.arxiv_2608_29418
