module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Berger, Arman Rouhani, Marc Schröder,
   "Fixed Order Scheduling with Deadlines", arXiv:2412.10760, https://arxiv.org/abs/2412.10760.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10760.Defs
public import CslibFrontier.Algorithms.Lean.SetCover.Greedy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
import CslibFrontier.Foundations.NumberTheory.Harmonic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Logarithmic Approximation for Arbitrary Job Orders (Section 3.4)

This module formalizes Section 3.4 (**Theorem 7**, `main.tex:426-461`)
of Berger, Rouhani, and Schröder (*Fixed Order Scheduling with Deadlines*, `arXiv:2412.10760`).

For an arbitrary fixed job order, the scheduling problem is cast as unweighted Set Cover over the
family of single-machine-feasible job subsets. Rather than enumerating exponentially many subsets,
each greedy round solves a polynomial-time `O(n²)` dynamic program `D(i, k)` (`dpMinCompletion`)
that finds the minimum completion time for scheduling `k` jobs from `{0, …, i - 1}` on a single
machine without violating deadlines, and selects a maximum-cardinality feasible subset of the
remaining unscheduled jobs. Bridging the resulting DP-driven greedy execution directly to
`Cslib.Algorithms.Lean.SetCover.greedy` yields the `H_n ≤ 1 + log n = O(log n)` approximation
ratio in `O(n³)` total DP states (`dpGreedySteps I ≤ n * (n + 1) ^ 2`).

## Main definitions

* `Papers.arxiv_2412_10760.SingleMachineFeasible`: predicate stating that a subset `S` of jobs
  can be scheduled on a single machine in fixed order without violating deadlines.
* `Papers.arxiv_2412_10760.dpMinCompletion`: the `O(n²)` dynamic programming table `D(i, k)`
  from `main.tex:441-459`.
* `Papers.arxiv_2412_10760.dpSubset`, `Papers.arxiv_2412_10760.dpBestCard`,
  `Papers.arxiv_2412_10760.dpMaxFeasible`, `Papers.arxiv_2412_10760.dpMaxSubset`:
  backtracking reconstruction of a maximum-cardinality single-machine-feasible subset.
* `Papers.arxiv_2412_10760.dpGreedySets`, `Papers.arxiv_2412_10760.dpGreedySchedule`,
  `Papers.arxiv_2412_10760.dpGreedyCount`, `Papers.arxiv_2412_10760.dpGreedySteps`:
  the DP-driven greedy set-cover algorithm, induced schedule, machine count, and DP state count.

## Main results

* `Papers.arxiv_2412_10760.dpMinCompletion_le_sum` and `dpSubset_spec`: exactness and
  optimality of the DP recurrence `D(i, k)`.
* `Papers.arxiv_2412_10760.card_inter_le_dpMaxSubset`: maximality of `dpMaxSubset` over all
  single-machine-feasible subsets.
* `Papers.arxiv_2412_10760.dpGreedySchedule_isFeasible`,
  `Papers.arxiv_2412_10760.dpGreedyCount_eq_length`, and
  `Papers.arxiv_2412_10760.dpGreedySteps_le`: feasibility and `O(n³)` DP complexity.
* `Papers.arxiv_2412_10760.greedy_eq_dpGreedySets`: exact equivalence between `dpGreedySets`
  and `Cslib.Algorithms.Lean.SetCover.greedy`.
* `Papers.arxiv_2412_10760.dpGreedyCount_le_harmonic_mul_opt`,
  `Papers.arxiv_2412_10760.dpGreedyCount_le_one_add_log_mul_opt`, and
  `Papers.arxiv_2412_10760.dpGreedy_log_approx` (**Theorem 7**): `H_n`, `1 + log n`, and
  `O(log n)` approximation guarantees.
-/

public section

namespace Papers.arxiv_2412_10760

/-! ### Single-machine feasibility -/

/-- A subset `S` of jobs is single-machine feasible if scheduling all jobs in `S` on one machine
in the fixed order satisfies every job's deadline (`main.tex:436`). -/
def SingleMachineFeasible {n : ℕ} (I : Instance n) (S : Finset (Fin n)) : Prop :=
  ∀ j ∈ S, (∑ k ∈ S.filter (· ≤ j), I.p k) ≤ I.d j

/-- Explicit characterization of `SingleMachineFeasible`. -/
theorem singleMachineFeasible_iff {n : ℕ} {I : Instance n} {S : Finset (Fin n)} :
    SingleMachineFeasible I S ↔ ∀ j ∈ S, (∑ k ∈ S.filter (· ≤ j), I.p k) ≤ I.d j := by
  rfl

/-- The empty set of jobs is single-machine feasible. -/
theorem singleMachineFeasible_empty {n : ℕ} (I : Instance n) :
    SingleMachineFeasible I ∅ := by
  intro j hj
  exact absurd hj (Finset.notMem_empty j)

/-- Every singleton job subset `{j}` is single-machine feasible because `p_j ≤ d_j`. -/
theorem singleMachineFeasible_singleton {n : ℕ} (I : Instance n) (j : Fin n) :
    SingleMachineFeasible I {j} := by
  intro x hx
  rw [Finset.mem_singleton] at hx
  subst x
  have hf : ({j} : Finset (Fin n)).filter (· ≤ j) = {j} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
    intro hk
    exact hk.le
  rw [hf, Finset.sum_singleton]
  exact I.p_le_d j

/-- Single-machine feasibility is downward closed under subsets. -/
theorem singleMachineFeasible_subset {n : ℕ} {I : Instance n} {S T : Finset (Fin n)}
    (hST : S ⊆ T) (hT : SingleMachineFeasible I T) : SingleMachineFeasible I S := by
  intro j hj
  have hsub : S.filter (· ≤ j) ⊆ T.filter (· ≤ j) :=
    Finset.filter_subset_filter (· ≤ j) hST
  exact (Finset.sum_le_sum_of_subset (f := I.p) hsub).trans (hT j (hST hj))

/-- Every machine's job set in a feasible schedule is single-machine feasible. -/
theorem singleMachineFeasible_machineJobs {n : ℕ} {α : Type*} [DecidableEq α]
    {I : Instance n} {τ : Fin n → α} (hfeas : IsFeasibleSchedule I τ) (m : α) :
    SingleMachineFeasible I (machineJobs τ m) := by
  intro j hj
  have hτj : τ j = m := mem_machineJobs.1 hj
  have hle := hfeas.le_deadline j
  rw [completionTime_eq_sum] at hle
  have hfilt : (machineJobs τ m).filter (· ≤ j) =
      Finset.univ.filter (fun k : Fin n => k ≤ j ∧ τ k = τ j) := by
    ext k
    simp only [Finset.mem_filter, mem_machineJobs, Finset.mem_univ, true_and, hτj, and_comm]
  rw [hfilt]
  exact hle

/-- Single-machine feasibility is preserved along order-preserving embeddings
`e : Fin m ↪o Fin n`. -/
theorem singleMachineFeasible_map_iff {n m : ℕ} {I : Instance n} (e : Fin m ↪o Fin n)
    (T : Finset (Fin m)) :
    SingleMachineFeasible I (T.map e.toEmbedding) ↔ SingleMachineFeasible (I.sub e) T := by
  have hfilt_eq : ∀ j : Fin m,
      (T.map e.toEmbedding).filter (· ≤ e j) = (T.filter (· ≤ j)).map e.toEmbedding := by
    intro j
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, hkj⟩
      exact ⟨k, ⟨hk, e.le_iff_le.1 hkj⟩, rfl⟩
    · rintro ⟨k, ⟨hk, hkj⟩, rfl⟩
      exact ⟨⟨k, hk, rfl⟩, e.le_iff_le.2 hkj⟩
  constructor
  · intro h j hj
    have hmem : e j ∈ T.map e.toEmbedding := Finset.mem_map.2 ⟨j, hj, rfl⟩
    have hle := h (e j) hmem
    rw [hfilt_eq j, Finset.sum_map] at hle
    simpa only [RelEmbedding.coe_toEmbedding, Instance.sub_p, Instance.sub_d] using hle
  · intro h x hx
    rcases Finset.mem_map.1 hx with ⟨j, hj, rfl⟩
    have hle := h j hj
    change (∑ k ∈ (T.map e.toEmbedding).filter (· ≤ e j), I.p k) ≤ I.d (e j)
    rw [hfilt_eq j, Finset.sum_map]
    simpa only [RelEmbedding.coe_toEmbedding, Instance.sub_p, Instance.sub_d] using hle

/-! ### Dynamic programming table `D(i, k)` (`main.tex:441-459`) -/

/-- Dynamic programming table `D(i, k)` (`main.tex:441-459`): the minimum completion time (or
`⊤ = +∞` if infeasible) for scheduling `k` jobs from `{j : Fin n | j.val < i}` on a single
machine in the fixed order without violating deadlines. -/
noncomputable def dpMinCompletion {n : ℕ} (I : Instance n) : ℕ → ℕ → ENat
  | 0, 0 => 0
  | 0, _ + 1 => ⊤
  | _ + 1, 0 => 0
  | i + 1, k + 1 =>
    if hi : i < n then
      let skip := dpMinCompletion I i (k + 1)
      let take := dpMinCompletion I i k + (I.p ⟨i, hi⟩ : ENat)
      if take ≤ (I.d ⟨i, hi⟩ : ENat) then min skip take else skip
    else
      dpMinCompletion I i (k + 1)

/-- Boundary condition `D(i, 0) = 0` for all `i` (`main.tex:459`). -/
@[simp]
theorem dpMinCompletion_zero_right {n : ℕ} (I : Instance n) (i : ℕ) :
    dpMinCompletion I i 0 = 0 := by
  cases i <;> rfl

/-- Boundary condition `D(0, k + 1) = ⊤` for all `k` (`main.tex:459`). -/
@[simp]
theorem dpMinCompletion_zero_succ {n : ℕ} (I : Instance n) (k : ℕ) :
    dpMinCompletion I 0 (k + 1) = ⊤ := by
  rfl

/-- Exact DP recurrence for `i < n` (`main.tex:453-458`). -/
theorem dpMinCompletion_succ_succ {n : ℕ} (I : Instance n) {i : ℕ} (hi : i < n) (k : ℕ) :
    dpMinCompletion I (i + 1) (k + 1) =
      if dpMinCompletion I i k + (I.p ⟨i, hi⟩ : ENat) ≤ (I.d ⟨i, hi⟩ : ENat) then
        min (dpMinCompletion I i (k + 1)) (dpMinCompletion I i k + (I.p ⟨i, hi⟩ : ENat))
      else
        dpMinCompletion I i (k + 1) := by
  simp only [dpMinCompletion, hi, ↓reduceDIte]

/-- Skipping job `i` gives `D(i + 1, k + 1) ≤ D(i, k + 1)`. -/
theorem dpMinCompletion_le_skip {n : ℕ} (I : Instance n) (i k : ℕ) :
    dpMinCompletion I (i + 1) (k + 1) ≤ dpMinCompletion I i (k + 1) := by
  by_cases hi : i < n
  · rw [dpMinCompletion_succ_succ I hi k]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  · simp only [dpMinCompletion, hi, ↓reduceDIte, le_rfl]

/-- **DP lower bound (optimality)**: for every single-machine-feasible `k`-subset `S` of
`{j : Fin n | j.val < i}` (with `i ≤ n`), `D(i, k) ≤ ∑_{j ∈ S} p_j`. -/
theorem dpMinCompletion_le_sum {n : ℕ} (I : Instance n) :
    ∀ (i : ℕ), i ≤ n → ∀ (k : ℕ) (S : Finset (Fin n)),
      (∀ j ∈ S, j.val < i) → S.card = k → SingleMachineFeasible I S →
      dpMinCompletion I i k ≤ ((∑ j ∈ S, I.p j : ℕ) : ENat)
  | 0, _, k, S, hlt, hcard, _ => by
    have hS : S = ∅ := by
      ext j
      simp only [Finset.notMem_empty, iff_false]
      intro hj
      exact Nat.not_lt_zero j.val (hlt j hj)
    subst hS
    rw [Finset.card_empty] at hcard
    subst hcard
    simp only [dpMinCompletion_zero_right, Finset.sum_empty, Nat.cast_zero, le_rfl]
  | i + 1, hi_le, 0, S, _, _, _ => by
    simp only [dpMinCompletion_zero_right, zero_le]
  | i + 1, hi_le, k + 1, S, hlt, hcard, hfeas => by
    have hi : i < n := by omega
    let j₀ : Fin n := ⟨i, hi⟩
    by_cases hj₀ : j₀ ∈ S
    · let S' := S.erase j₀
      have hlt' : ∀ j ∈ S', j.val < i := by
        intro j hj
        have hmem := Finset.mem_erase.1 hj
        have hji := hlt j hmem.2
        have hne : j.val ≠ i := fun heq => hmem.1 (Fin.ext heq)
        omega
      have hcard' : S'.card = k := by
        rw [Finset.card_erase_of_mem hj₀, hcard]
        omega
      have hfeas' : SingleMachineFeasible I S' :=
        singleMachineFeasible_subset (Finset.erase_subset j₀ S) hfeas
      have hih := dpMinCompletion_le_sum I i (by omega) k S' hlt' hcard' hfeas'
      have hsum_split : (∑ j ∈ S, I.p j) = (∑ j ∈ S', I.p j) + I.p j₀ := by
        rw [add_comm]
        exact (Finset.add_sum_erase S I.p hj₀).symm
      have hsum_le_d : ∑ j ∈ S, I.p j ≤ I.d j₀ := by
        have hfilt : S.filter (· ≤ j₀) = S := by
          ext j
          simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hj
          have hji := hlt j hj
          exact show j.val ≤ i by omega
        have hd := hfeas j₀ hj₀
        rw [hfilt] at hd
        exact hd
      have htake_le_sum : dpMinCompletion I i k + (I.p j₀ : ENat) ≤
          ((∑ j ∈ S, I.p j : ℕ) : ENat) := by
        rw [hsum_split, Nat.cast_add]
        exact add_le_add_left hih (I.p j₀ : ENat)
      have htake_le_d : dpMinCompletion I i k + (I.p j₀ : ENat) ≤ (I.d j₀ : ENat) :=
        htake_le_sum.trans (ENat.natCast_le_natCast.2 hsum_le_d)
      rw [dpMinCompletion_succ_succ I hi k]
      change (if dpMinCompletion I i k + (I.p j₀ : ENat) ≤ (I.d j₀ : ENat) then
          min (dpMinCompletion I i (k + 1)) (dpMinCompletion I i k + (I.p j₀ : ENat))
        else dpMinCompletion I i (k + 1)) ≤ ((∑ j ∈ S, I.p j : ℕ) : ENat)
      simp only [htake_le_d, ↓reduceIte]
      exact (min_le_right _ _).trans htake_le_sum
    · have hlt' : ∀ j ∈ S, j.val < i := by
        intro j hj
        have hji := hlt j hj
        have hne : j.val ≠ i := fun heq => hj₀ (by convert hj; exact Fin.ext heq.symm)
        omega
      have hih := dpMinCompletion_le_sum I i (by omega) (k + 1) S hlt' hcard hfeas
      exact (dpMinCompletion_le_skip I i k).trans hih

/-- Backtracking reconstruction of a subset achieving `dpMinCompletion I i k` whenever it is
finite. -/
noncomputable def dpSubset {n : ℕ} (I : Instance n) : ℕ → ℕ → Finset (Fin n)
  | 0, _ => ∅
  | _ + 1, 0 => ∅
  | i + 1, k + 1 =>
    if hi : i < n then
      let skip := dpMinCompletion I i (k + 1)
      let take := dpMinCompletion I i k + (I.p ⟨i, hi⟩ : ENat)
      if take ≤ (I.d ⟨i, hi⟩ : ENat) ∧ take < skip then
        insert ⟨i, hi⟩ (dpSubset I i k)
      else
        dpSubset I i (k + 1)
    else
      dpSubset I i (k + 1)

/-- **DP upper bound (witness soundness)**: whenever `D(i, k) ≠ ⊤` (with `i ≤ n`), `dpSubset I i k`
is a single-machine-feasible `k`-subset of `{j : Fin n | j.val < i}` whose total processing time
equals `D(i, k)`. -/
theorem dpSubset_spec {n : ℕ} (I : Instance n) :
    ∀ (i : ℕ), i ≤ n → ∀ (k : ℕ), dpMinCompletion I i k ≠ ⊤ →
      (∀ j ∈ dpSubset I i k, j.val < i) ∧
      (dpSubset I i k).card = k ∧
      SingleMachineFeasible I (dpSubset I i k) ∧
      ((∑ j ∈ dpSubset I i k, I.p j : ℕ) : ENat) = dpMinCompletion I i k
  | 0, _, 0, _ => by
    refine ⟨?_, ?_, singleMachineFeasible_empty I, ?_⟩
    · intro j hj; exact absurd hj (Finset.notMem_empty j)
    · rfl
    · simp only [dpSubset, Finset.sum_empty, Nat.cast_zero, dpMinCompletion_zero_right]
  | 0, _, k + 1, hne => absurd (dpMinCompletion_zero_succ I k) hne
  | i + 1, _, 0, _ => by
    refine ⟨?_, ?_, singleMachineFeasible_empty I, ?_⟩
    · intro j hj; exact absurd hj (Finset.notMem_empty j)
    · rfl
    · simp only [dpSubset, Finset.sum_empty, Nat.cast_zero, dpMinCompletion_zero_right]
  | i + 1, hi_le, k + 1, hne => by
    have hi : i < n := by omega
    set j₀ : Fin n := ⟨i, hi⟩ with hj₀_def
    set skip := dpMinCompletion I i (k + 1) with hskip_def
    set take := dpMinCompletion I i k + (I.p j₀ : ENat) with htake_def
    have hrec : dpMinCompletion I (i + 1) (k + 1) =
        if take ≤ (I.d j₀ : ENat) then min skip take else skip :=
      dpMinCompletion_succ_succ I hi k
    have hsub_rec : dpSubset I (i + 1) (k + 1) =
        if take ≤ (I.d j₀ : ENat) ∧ take < skip then insert j₀ (dpSubset I i k)
        else dpSubset I i (k + 1) := by
      simp only [dpSubset, hi, ↓reduceDIte]
      rfl
    by_cases hcond : take ≤ (I.d j₀ : ENat) ∧ take < skip
    · have hsub_eq : dpSubset I (i + 1) (k + 1) = insert j₀ (dpSubset I i k) := by
        rw [hsub_rec]
        simp only [hcond, and_self, ↓reduceIte]
      have hdp_eq : dpMinCompletion I (i + 1) (k + 1) = take := by
        rw [hrec]
        simp only [hcond.1, ↓reduceIte, min_eq_right hcond.2.le]
      have hprev_ne : dpMinCompletion I i k ≠ ⊤ := by
        intro htop
        have : take = ⊤ := by rw [htake_def, htop, top_add]
        rw [this] at hcond
        exact absurd hcond.1 (not_le.2 (ENat.natCast_lt_top (I.d j₀)))
      obtain ⟨hlt, hcard, hfeas, hsum⟩ := dpSubset_spec I i (by omega) k hprev_ne
      have hj₀_not : j₀ ∉ dpSubset I i k := fun hmem =>
        Nat.lt_irrefl i (hlt j₀ hmem)
      rw [hsub_eq, hdp_eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj'
        · exact Nat.lt_succ_self i
        · exact Nat.lt_succ_of_lt (hlt j hj')
      · rw [Finset.card_insert_of_notMem hj₀_not, hcard]
      · intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj'
        · have hfilt : (insert j₀ (dpSubset I i k)).filter (· ≤ j₀) =
              insert j₀ (dpSubset I i k) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_insert, and_iff_left_iff_imp]
            rintro (rfl | hx)
            · exact le_rfl
            · exact le_of_lt (hlt x hx)
          rw [hfilt, Finset.sum_insert hj₀_not]
          have htake_eq : ((I.p j₀ + ∑ x ∈ dpSubset I i k, I.p x : ℕ) : ENat) = take := by
            rw [Nat.cast_add, hsum, add_comm, htake_def]
          exact ENat.natCast_le_natCast.1 (htake_eq.symm ▸ hcond.1)
        · have hfilt : (insert j₀ (dpSubset I i k)).filter (· ≤ j) =
              (dpSubset I i k).filter (· ≤ j) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hx, hxj⟩
              · exact absurd (hlt j hj') (not_lt.2 hxj)
              · exact ⟨hx, hxj⟩
            · rintro ⟨hx, hxj⟩
              exact ⟨Or.inr hx, hxj⟩
          rw [hfilt]
          exact hfeas j hj'
      · rw [Finset.sum_insert hj₀_not, Nat.cast_add, hsum, add_comm, htake_def]
    · have hsub_eq : dpSubset I (i + 1) (k + 1) = dpSubset I i (k + 1) := by
        rw [hsub_rec]
        simp only [hcond, ↓reduceIte]
      have hdp_eq : dpMinCompletion I (i + 1) (k + 1) = skip := by
        rw [hrec]
        by_cases htd : take ≤ (I.d j₀ : ENat)
        · have hst : skip ≤ take := not_lt.1 (fun hlt => hcond ⟨htd, hlt⟩)
          simp only [htd, ↓reduceIte, min_eq_left hst]
        · simp only [htd, ↓reduceIte]
      have hskip_ne : skip ≠ ⊤ := hdp_eq ▸ hne
      obtain ⟨hlt, hcard, hfeas, hsum⟩ := dpSubset_spec I i (by omega) (k + 1) hskip_ne
      rw [hsub_eq, hdp_eq]
      exact ⟨fun j hj => Nat.lt_succ_of_lt (hlt j hj), hcard, hfeas, hsum⟩

/-! ### Maximum-cardinality single-machine-feasible subset via DP -/

/-- Auxiliary scan finding the largest `k ≤ m` with `dpMinCompletion I n k ≠ ⊤`. -/
noncomputable def dpBestCardAux {n : ℕ} (I : Instance n) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if dpMinCompletion I n (k + 1) ≠ ⊤ then k + 1 else dpBestCardAux I k

/-- Largest cardinality `k ≤ n` for which `D(n, k) < +∞` (`main.tex:459`). -/
noncomputable def dpBestCard {n : ℕ} (I : Instance n) : ℕ :=
  dpBestCardAux I n

private theorem dpBestCardAux_le {n : ℕ} (I : Instance n) : ∀ m, dpBestCardAux I m ≤ m
  | 0 => le_rfl
  | m + 1 => by
    unfold dpBestCardAux
    split_ifs
    · exact le_rfl
    · exact (dpBestCardAux_le I m).trans (Nat.le_succ m)

private theorem dpMinCompletion_dpBestCardAux_ne_top {n : ℕ} (I : Instance n) :
    ∀ m, dpMinCompletion I n (dpBestCardAux I m) ≠ ⊤
  | 0 => by
    simp only [dpBestCardAux, dpMinCompletion_zero_right, ne_eq, ENat.zero_ne_top,
      not_false_eq_true]
  | m + 1 => by
    unfold dpBestCardAux
    split_ifs with h
    · exact h
    · exact dpMinCompletion_dpBestCardAux_ne_top I m

private theorem le_dpBestCardAux {n : ℕ} (I : Instance n) :
    ∀ m k, k ≤ m → dpMinCompletion I n k ≠ ⊤ → k ≤ dpBestCardAux I m
  | 0, k, hk, _ => by omega
  | m + 1, k, hk, hne => by
    unfold dpBestCardAux
    split_ifs with h
    · exact hk
    · have hk' : k ≠ m + 1 := fun heq => h (heq ▸ hne)
      exact le_dpBestCardAux I m k (by omega) hne

/-- `D(n, dpBestCard I)` is finite. -/
theorem dpMinCompletion_dpBestCard_ne_top {n : ℕ} (I : Instance n) :
    dpMinCompletion I n (dpBestCard I) ≠ ⊤ :=
  dpMinCompletion_dpBestCardAux_ne_top I n

/-- Every single-machine-feasible subset of `I` has cardinality at most `dpBestCard I`. -/
theorem card_le_dpBestCard {n : ℕ} {I : Instance n} {S : Finset (Fin n)}
    (hfeas : SingleMachineFeasible I S) : S.card ≤ dpBestCard I := by
  have hle := dpMinCompletion_le_sum I n le_rfl S.card S (fun j _ => j.isLt) rfl hfeas
  have hne : dpMinCompletion I n S.card ≠ ⊤ := by
    intro htop
    rw [htop] at hle
    exact absurd hle (not_le.2 (ENat.natCast_lt_top _))
  exact le_dpBestCardAux I n S.card ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n)) hne

/-- A maximum-cardinality single-machine-feasible subset of all jobs in `I`, reconstructed from
the DP table `D(n, k)`. -/
noncomputable def dpMaxFeasible {n : ℕ} (I : Instance n) : Finset (Fin n) :=
  dpSubset I n (dpBestCard I)

/-- `dpMaxFeasible I` is single-machine feasible. -/
theorem dpMaxFeasible_feasible {n : ℕ} (I : Instance n) :
    SingleMachineFeasible I (dpMaxFeasible I) :=
  (dpSubset_spec I n le_rfl (dpBestCard I) (dpMinCompletion_dpBestCard_ne_top I)).2.2.1

/-- `dpMaxFeasible I` has cardinality `dpBestCard I`. -/
theorem card_dpMaxFeasible {n : ℕ} (I : Instance n) :
    (dpMaxFeasible I).card = dpBestCard I :=
  (dpSubset_spec I n le_rfl (dpBestCard I) (dpMinCompletion_dpBestCard_ne_top I)).2.1

/-- Every single-machine-feasible subset of `I` has cardinality at most `(dpMaxFeasible I).card`. -/
theorem card_le_dpMaxFeasible {n : ℕ} {I : Instance n} {S : Finset (Fin n)}
    (hfeas : SingleMachineFeasible I S) : S.card ≤ (dpMaxFeasible I).card := by
  rw [card_dpMaxFeasible]
  exact card_le_dpBestCard hfeas

/-- A maximum-cardinality single-machine-feasible subset of the remaining unscheduled jobs `R`,
computed by running the `O(|R|²)` DP on the induced subinstance on `R`. -/
noncomputable def dpMaxSubset {n : ℕ} (I : Instance n) (R : Finset (Fin n)) : Finset (Fin n) :=
  (dpMaxFeasible (I.sub (R.orderEmbOfFin rfl))).map (R.orderEmbOfFin rfl).toEmbedding

/-- `dpMaxSubset I R` is a subset of `R`. -/
theorem dpMaxSubset_subset {n : ℕ} (I : Instance n) (R : Finset (Fin n)) :
    dpMaxSubset I R ⊆ R := by
  intro x hx
  rcases Finset.mem_map.1 hx with ⟨y, _, rfl⟩
  exact Finset.orderEmbOfFin_mem R rfl y

/-- `dpMaxSubset I R` is single-machine feasible. -/
theorem dpMaxSubset_feasible {n : ℕ} (I : Instance n) (R : Finset (Fin n)) :
    SingleMachineFeasible I (dpMaxSubset I R) := by
  rw [dpMaxSubset, singleMachineFeasible_map_iff]
  exact dpMaxFeasible_feasible _

/-- **Maximality of `dpMaxSubset`**: for every single-machine-feasible job set `S`,
`|S ∩ R| ≤ |dpMaxSubset I R|`. -/
theorem card_inter_le_dpMaxSubset {n : ℕ} (I : Instance n) (R S : Finset (Fin n))
    (hfeas : SingleMachineFeasible I S) : (S ∩ R).card ≤ (dpMaxSubset I R).card := by
  let e : Fin R.card ↪o Fin n := R.orderEmbOfFin rfl
  let T : Finset (Fin R.card) := Finset.univ.filter (fun y => e y ∈ S ∩ R)
  have hmap : T.map e.toEmbedding = S ∩ R := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, T,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      have hxR : x ∈ R := (Finset.mem_inter.1 hx).2
      have hrange : x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hxR
      rcases hrange with ⟨y, rfl⟩
      exact ⟨y, hx, rfl⟩
  have hfeas_inter : SingleMachineFeasible I (S ∩ R) :=
    singleMachineFeasible_subset Finset.inter_subset_left hfeas
  have hfeas_T : SingleMachineFeasible (I.sub e) T := by
    rw [← singleMachineFeasible_map_iff e T, hmap]
    exact hfeas_inter
  calc (S ∩ R).card = (T.map e.toEmbedding).card := by rw [hmap]
    _ = T.card := Finset.card_map _
    _ ≤ (dpMaxFeasible (I.sub e)).card := card_le_dpMaxFeasible hfeas_T
    _ = (dpMaxSubset I R).card := by
      rw [dpMaxSubset, Finset.card_map]

/-- Whenever `R` is nonempty, `dpMaxSubset I R` is nonempty. -/
theorem dpMaxSubset_nonempty {n : ℕ} (I : Instance n) {R : Finset (Fin n)} (hR : R.Nonempty) :
    (dpMaxSubset I R).Nonempty := by
  rcases hR with ⟨j, hj⟩
  have h1 : ({j} ∩ R : Finset (Fin n)).card = 1 := by
    have heq : ({j} ∩ R : Finset (Fin n)) = {j} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl
      exact hj
    rw [heq, Finset.card_singleton]
  have hle := card_inter_le_dpMaxSubset I R {j} (singleMachineFeasible_singleton I j)
  rw [h1] at hle
  exact Finset.card_pos.1 (by omega)

/-! ### DP-driven greedy set-cover algorithm and induced schedule -/

/-- Greedy set-cover loop driven by `dpMaxSubset`: while unscheduled jobs remain in `R`, choose
`S = dpMaxSubset I R` and recurse on `R \ S` (`main.tex:436-440`). -/
noncomputable def dpGreedyLoop {n : ℕ} (I : Instance n) :
    ℕ → Finset (Fin n) → List (Finset (Fin n))
  | 0, _ => []
  | fuel + 1, R =>
    if R = ∅ then []
    else
      let S := dpMaxSubset I R
      S :: dpGreedyLoop I fuel (R \ S)

/-- The ordered list of single-machine job sets chosen by the DP-driven greedy set-cover algorithm
on `I` (`main.tex:436-460`). -/
noncomputable def dpGreedySets {n : ℕ} (I : Instance n) : List (Finset (Fin n)) :=
  dpGreedyLoop I n Finset.univ

/-- Total number of DP states `(i, k)` (`0 ≤ i, k ≤ |R|`) evaluated across all rounds of
`dpGreedyLoop` (`main.tex:459`). -/
noncomputable def dpGreedyStepsLoop {n : ℕ} (I : Instance n) : ℕ → Finset (Fin n) → ℕ
  | 0, _ => 0
  | fuel + 1, R =>
    if R = ∅ then 0
    else
      let S := dpMaxSubset I R
      (R.card + 1) * (R.card + 1) + dpGreedyStepsLoop I fuel (R \ S)

/-- Total number of DP states evaluated by the greedy DP algorithm on `I`. -/
noncomputable def dpGreedySteps {n : ℕ} (I : Instance n) : ℕ :=
  dpGreedyStepsLoop I n Finset.univ

private theorem dpGreedyStepsLoop_le {n : ℕ} (I : Instance n) :
    ∀ (fuel : ℕ) (R : Finset (Fin n)),
      dpGreedyStepsLoop I fuel R ≤ fuel * (R.card + 1) ^ 2
  | 0, _ => by simp only [dpGreedyStepsLoop, zero_mul, le_rfl]
  | fuel + 1, R => by
    unfold dpGreedyStepsLoop
    split_ifs
    · exact Nat.zero_le _
    · have hsub : (R \ dpMaxSubset I R).card ≤ R.card :=
        Finset.card_le_card Finset.sdiff_subset
      have hih := dpGreedyStepsLoop_le I fuel (R \ dpMaxSubset I R)
      have hsq : (R \ dpMaxSubset I R).card + 1 ≤ R.card + 1 := by omega
      have hmul : fuel * ((R \ dpMaxSubset I R).card + 1) ^ 2 ≤ fuel * (R.card + 1) ^ 2 :=
        Nat.mul_le_mul_left fuel (Nat.pow_le_pow_left hsq 2)
      have hstep : dpGreedyStepsLoop I fuel (R \ dpMaxSubset I R) ≤ fuel * (R.card + 1) ^ 2 :=
        hih.trans hmul
      calc (R.card + 1) * (R.card + 1) + dpGreedyStepsLoop I fuel (R \ dpMaxSubset I R)
          ≤ (R.card + 1) * (R.card + 1) + fuel * (R.card + 1) ^ 2 :=
            Nat.add_le_add_left hstep _
        _ = (fuel + 1) * (R.card + 1) ^ 2 := by ring

/-- **Polynomial DP state count (`O(n³)`)** (`main.tex:459`):
`dpGreedySteps I ≤ n * (n + 1) ^ 2`. -/
theorem dpGreedySteps_le {n : ℕ} (I : Instance n) :
    dpGreedySteps I ≤ n * (n + 1) ^ 2 := by
  have h := dpGreedyStepsLoop_le I n Finset.univ
  simpa only [dpGreedySteps, Finset.card_univ, Fintype.card_fin] using h

private theorem dpGreedyLoop_mem_spec {n : ℕ} (I : Instance n) :
    ∀ (fuel : ℕ) (R : Finset (Fin n)) (S : Finset (Fin n)),
      S ∈ dpGreedyLoop I fuel R → S ⊆ R ∧ S.Nonempty ∧ SingleMachineFeasible I S
  | 0, _, _, h => absurd h List.not_mem_nil
  | fuel + 1, R, S, h => by
    unfold dpGreedyLoop at h
    split_ifs at h with hR
    · exact absurd h List.not_mem_nil
    · rcases List.mem_cons.1 h with rfl | htail
      · exact ⟨dpMaxSubset_subset I R,
          dpMaxSubset_nonempty I (Finset.nonempty_iff_ne_empty.2 hR),
          dpMaxSubset_feasible I R⟩
      · obtain ⟨hsub, hne, hfeas⟩ := dpGreedyLoop_mem_spec I fuel (R \ dpMaxSubset I R) S htail
        exact ⟨hsub.trans Finset.sdiff_subset, hne, hfeas⟩

private theorem dpGreedyLoop_pairwise_disjoint {n : ℕ} (I : Instance n) :
    ∀ (fuel : ℕ) (R : Finset (Fin n)), (dpGreedyLoop I fuel R).Pairwise Disjoint
  | 0, _ => List.Pairwise.nil
  | fuel + 1, R => by
    unfold dpGreedyLoop
    split_ifs
    · exact List.Pairwise.nil
    · refine List.pairwise_cons.2 ⟨?_, dpGreedyLoop_pairwise_disjoint I fuel _⟩
      intro T hT
      have hsub := (dpGreedyLoop_mem_spec I fuel (R \ dpMaxSubset I R) T hT).1
      exact Disjoint.mono_right hsub Finset.disjoint_sdiff

private theorem dpGreedyLoop_covers {n : ℕ} (I : Instance n) :
    ∀ (fuel : ℕ) (R : Finset (Fin n)), R.card ≤ fuel →
      ∀ j ∈ R, ∃ S ∈ dpGreedyLoop I fuel R, j ∈ S
  | 0, R, hR, j, hj => by
    have hcard0 : R.card = 0 := Nat.le_zero.1 hR
    rw [Finset.card_eq_zero.1 hcard0] at hj
    exact absurd hj (Finset.notMem_empty j)
  | fuel + 1, R, hR, j, hj => by
    have hRne : R ≠ ∅ := Finset.nonempty_iff_ne_empty.1 ⟨j, hj⟩
    unfold dpGreedyLoop
    simp only [hRne, ↓reduceIte]
    set S := dpMaxSubset I R
    by_cases hjS : j ∈ S
    · exact ⟨S, List.mem_cons_self, hjS⟩
    · have hSne : S.Nonempty := dpMaxSubset_nonempty I ⟨j, hj⟩
      have hSsub : S ⊆ R := dpMaxSubset_subset I R
      have hcard_lt : (R \ S).card ≤ fuel := by
        have hsplit := Finset.card_sdiff_add_card_eq_card hSsub
        have hpos := hSne.card_pos
        omega
      obtain ⟨T, hT, hjT⟩ := dpGreedyLoop_covers I fuel (R \ S) hcard_lt j
        (Finset.mem_sdiff.2 ⟨hj, hjS⟩)
      exact ⟨T, List.mem_cons_of_mem S hT, hjT⟩

/-- Every set in `dpGreedySets I` is nonempty and single-machine feasible. -/
theorem dpGreedySets_mem_spec {n : ℕ} (I : Instance n) {S : Finset (Fin n)}
    (hS : S ∈ dpGreedySets I) : S.Nonempty ∧ SingleMachineFeasible I S :=
  let ⟨_, hne, hfeas⟩ := dpGreedyLoop_mem_spec I n Finset.univ S hS
  ⟨hne, hfeas⟩

/-- The sets in `dpGreedySets I` are pairwise disjoint. -/
theorem dpGreedySets_pairwise_disjoint {n : ℕ} (I : Instance n) :
    (dpGreedySets I).Pairwise Disjoint :=
  dpGreedyLoop_pairwise_disjoint I n Finset.univ

/-- The sets in `dpGreedySets I` cover every job `j : Fin n`. -/
theorem dpGreedySets_covers {n : ℕ} (I : Instance n) (j : Fin n) :
    ∃ S ∈ dpGreedySets I, j ∈ S :=
  dpGreedyLoop_covers I n Finset.univ (by simp only [Finset.card_univ, Fintype.card_fin, le_rfl])
    j (Finset.mem_univ j)

/-- The schedule induced by `dpGreedySets I`: each job `j` is assigned to the index of the unique
machine set in `dpGreedySets I` containing `j`. -/
noncomputable def dpGreedySchedule {n : ℕ} (I : Instance n) (j : Fin n) : ℕ :=
  (dpGreedySets I).findIdx (fun S => decide (j ∈ S))

/-- The number of open machines used by `dpGreedySchedule I`. -/
noncomputable def dpGreedyCount {n : ℕ} (I : Instance n) : ℕ :=
  openMachineCount (dpGreedySchedule I)

private theorem findIdx_eq_of_pairwise_disjoint {n : ℕ} (j : Fin n) :
    ∀ (L : List (Finset (Fin n))), L.Pairwise Disjoint →
      ∀ (m : ℕ) (hm : m < L.length), j ∈ L[m] →
        L.findIdx (fun S => decide (j ∈ S)) = m
  | [], _, m, hm, _ => absurd hm (Nat.not_lt_zero m)
  | S :: L, hpair, 0, _, hj => by
    simp only [List.getElem_cons_zero] at hj
    simp only [List.findIdx_cons, hj, decide_true, ↓reduceIte]
  | S :: L, hpair, m + 1, hm, hj => by
    have hm' : m < L.length := by
      simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hm
    simp only [List.getElem_cons_succ] at hj
    have hdisj_all := (List.pairwise_cons.1 hpair).1
    have hpair_tail := (List.pairwise_cons.1 hpair).2
    have hdisj : Disjoint S L[m] := hdisj_all L[m] (List.getElem_mem hm')
    have hjS : j ∉ S := fun hmem => Finset.disjoint_left.1 hdisj hmem hj
    simp only [List.findIdx_cons, hjS, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [findIdx_eq_of_pairwise_disjoint j L hpair_tail m hm' hj]

private theorem findIdx_lt_and_mem {n : ℕ} (j : Fin n) :
    ∀ (L : List (Finset (Fin n))), (∃ S ∈ L, j ∈ S) →
      ∃ hlt : L.findIdx (fun S => decide (j ∈ S)) < L.length,
        j ∈ L[L.findIdx (fun S => decide (j ∈ S))]'hlt
  | [], ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | S :: L, hcov => by
    by_cases hjS : j ∈ S
    · refine ⟨by simp only [List.findIdx_cons, hjS, decide_true, ↓reduceIte,
        List.length_cons, Nat.zero_lt_succ], ?_⟩
      simp only [List.findIdx_cons, hjS, decide_true, ↓reduceIte, List.getElem_cons_zero]
    · have hcov' : ∃ T ∈ L, j ∈ T := by
        rcases hcov with ⟨T, hT, hjT⟩
        rcases List.mem_cons.1 hT with rfl | hT'
        · exact absurd hjT hjS
        · exact ⟨T, hT', hjT⟩
      obtain ⟨hlt, hmem⟩ := findIdx_lt_and_mem j L hcov'
      refine ⟨by simp only [List.findIdx_cons, hjS, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.length_cons]; omega, ?_⟩
      simpa only [List.findIdx_cons, hjS, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.getElem_cons_succ] using hmem

/-- For each machine index `m < (dpGreedySets I).length`, the jobs scheduled on machine `m` by
`dpGreedySchedule I` are precisely `(dpGreedySets I)[m]`. -/
theorem machineJobs_dpGreedySchedule {n : ℕ} (I : Instance n) {m : ℕ}
    (hm : m < (dpGreedySets I).length) :
    machineJobs (dpGreedySchedule I) m = (dpGreedySets I)[m] := by
  ext j
  rw [mem_machineJobs, dpGreedySchedule]
  constructor
  · intro heq
    obtain ⟨hlt, hmem⟩ := findIdx_lt_and_mem j (dpGreedySets I) (dpGreedySets_covers I j)
    simpa only [heq] using hmem
  · intro hj
    exact findIdx_eq_of_pairwise_disjoint j (dpGreedySets I)
      (dpGreedySets_pairwise_disjoint I) m hm hj

/-- `dpGreedySchedule I` is a feasible schedule for `I`. -/
theorem dpGreedySchedule_isFeasible {n : ℕ} (I : Instance n) :
    IsFeasibleSchedule I (dpGreedySchedule I) := by
  rw [isFeasibleSchedule_iff]
  intro j
  obtain ⟨hlt, hmem⟩ := findIdx_lt_and_mem j (dpGreedySets I) (dpGreedySets_covers I j)
  set m := dpGreedySchedule I j with hm_def
  have hm_lt : m < (dpGreedySets I).length := hlt
  have hfeas : SingleMachineFeasible I (dpGreedySets I)[m] :=
    (dpGreedySets_mem_spec I (List.getElem_mem hm_lt)).2
  have hj_mem : j ∈ (dpGreedySets I)[m] := hmem
  have hmj : machineJobs (dpGreedySchedule I) m = (dpGreedySets I)[m] :=
    machineJobs_dpGreedySchedule I hm_lt
  have hd := hfeas j hj_mem
  rw [completionTime_eq_sum]
  have hfilt : ((dpGreedySets I)[m]).filter (· ≤ j) =
      Finset.univ.filter (fun k : Fin n => k ≤ j ∧ dpGreedySchedule I k = m) := by
    ext k
    rw [← hmj]
    simp only [Finset.mem_filter, mem_machineJobs, Finset.mem_univ, true_and, and_comm]
  rw [hfilt] at hd
  simpa only [hm_def] using hd

/-- The open machines of `dpGreedySchedule I` are `Finset.range (dpGreedySets I).length`. -/
theorem openMachines_dpGreedySchedule {n : ℕ} (I : Instance n) :
    openMachines (dpGreedySchedule I) = Finset.range (dpGreedySets I).length := by
  ext m
  rw [mem_openMachines, Finset.mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    exact (findIdx_lt_and_mem j (dpGreedySets I) (dpGreedySets_covers I j)).1
  · intro hm
    have hne : ((dpGreedySets I)[m]).Nonempty :=
      (dpGreedySets_mem_spec I (List.getElem_mem hm)).1
    rcases hne with ⟨j, hj⟩
    exact ⟨j, findIdx_eq_of_pairwise_disjoint j (dpGreedySets I)
      (dpGreedySets_pairwise_disjoint I) m hm hj⟩

/-- `dpGreedyCount I` equals the number of sets chosen by `dpGreedySets I`. -/
theorem dpGreedyCount_eq_length {n : ℕ} (I : Instance n) :
    dpGreedyCount I = (dpGreedySets I).length := by
  rw [dpGreedyCount, openMachineCount_eq_card, openMachines_dpGreedySchedule, Finset.card_range]

/-! ### Exact bridge to `Cslib.Algorithms.Lean.SetCover.greedy` and Theorem 7 -/

/-- The list of all single-machine-feasible job subsets of `I`. -/
noncomputable def allFeasibleSubsets {n : ℕ} (I : Instance n) : List (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powerset.toList.filter
    (fun S => decide (∀ j ∈ S, (∑ k ∈ S.filter (· ≤ j), I.p k) ≤ I.d j))

/-- `allFeasibleSubsets I` contains precisely the single-machine-feasible subsets of `I`. -/
theorem mem_allFeasibleSubsets_iff {n : ℕ} (I : Instance n) (S : Finset (Fin n)) :
    S ∈ allFeasibleSubsets I ↔ SingleMachineFeasible I S := by
  simp only [allFeasibleSubsets, List.mem_filter, Finset.mem_toList, Finset.mem_powerset,
    Finset.subset_univ, true_and, decide_eq_true_eq, singleMachineFeasible_iff]

private theorem greedyLoop_eq_dpGreedyLoop {n : ℕ} (I : Instance n) :
    ∀ (fuel : ℕ) (R : Finset (Fin n)) (P : List (Finset (Fin n))),
      (∀ T ∈ P, Disjoint T R) →
      (∀ T ∈ P, SingleMachineFeasible I T) →
      Cslib.Algorithms.Lean.SetCover.greedyLoop id (fun _ => (1 : ℝ))
        (P ++ dpGreedyLoop I fuel R ++ allFeasibleSubsets I) fuel R =
        dpGreedyLoop I fuel R
  | 0, _, _, _, _ => by
    simp only [Cslib.Algorithms.Lean.SetCover.greedyLoop, dpGreedyLoop]
  | fuel + 1, R, P, hPdisj, hPfeas => by
    set L := dpGreedyLoop I (fuel + 1) R
    set J := P ++ L ++ allFeasibleSubsets I
    by_cases hR : R = ∅
    · subst hR
      have hnone : Cslib.Algorithms.Lean.SetCover.bestSet id (fun _ => (1 : ℝ)) J ∅ = none :=
        Cslib.Algorithms.Lean.SetCover.bestSet_eq_none_iff.2 (fun T _ => Finset.inter_empty T)
      simp only [Cslib.Algorithms.Lean.SetCover.greedyLoop, hnone, L, dpGreedyLoop, ↓reduceIte]
    · set S := dpMaxSubset I R with hS_def
      set L' := dpGreedyLoop I fuel (R \ S) with hL'_def
      have hL_eq : L = S :: L' := by
        simp only [L, dpGreedyLoop, hR, ↓reduceIte, hS_def, hL'_def]
      have hSne : S.Nonempty := dpMaxSubset_nonempty I (Finset.nonempty_iff_ne_empty.2 hR)
      have hSsub : S ⊆ R := dpMaxSubset_subset I R
      have hSinter : S ∩ R = S := Finset.inter_eq_left.2 hSsub
      have hSfeas : SingleMachineFeasible I S := dpMaxSubset_feasible I R
      have hPfilt : P.filter (fun T => decide ((T ∩ R).Nonempty)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro T hT
        simp only [decide_eq_true_eq, Finset.not_nonempty_iff_eq_empty]
        exact Finset.disjoint_iff_inter_eq_empty.1 (hPdisj T hT)
      have hJfilt : J.filter (fun T => decide ((T ∩ R).Nonempty)) =
          S :: (L' ++ allFeasibleSubsets I).filter (fun T => decide ((T ∩ R).Nonempty)) := by
        have hJeq : J = P ++ (S :: (L' ++ allFeasibleSubsets I)) := by
          simp only [J, hL_eq, List.append_assoc, List.cons_append]
        rw [hJeq, List.filter_append, hPfilt, List.nil_append, List.filter_cons]
        have hSn : (S ∩ R).Nonempty := by rw [hSinter]; exact hSne
        simp only [hSn, decide_true, ↓reduceIte]
      have hJfeas : ∀ T ∈ J, SingleMachineFeasible I T := by
        intro T hT
        simp only [J, List.mem_append] at hT
        rcases hT with (hTP | hTL) | hTA
        · exact hPfeas T hTP
        · exact (dpGreedyLoop_mem_spec I (fuel + 1) R T hTL).2.2
        · exact (mem_allFeasibleSubsets_iff I T).1 hTA
      have hbest : Cslib.Algorithms.Lean.SetCover.bestSet id (fun _ => (1 : ℝ)) J R = some S := by
        unfold Cslib.Algorithms.Lean.SetCover.bestSet
        rw [show (fun j : Finset (Fin n) => decide ((id j ∩ R).Nonempty)) =
            (fun T : Finset (Fin n) => decide ((T ∩ R).Nonempty)) from rfl, hJfilt]
        rw [List.argmin_eq_some_iff]
        refine ⟨List.mem_cons_self, ?_, fun a _ _ => by simp only [List.idxOf_cons_self, zero_le]⟩
        intro T hT
        have hTmem_filt : T ∈ J.filter (fun T => decide ((T ∩ R).Nonempty)) := by
          rw [hJfilt]; exact hT
        obtain ⟨hTJ, hTne_dec⟩ := List.mem_filter.1 hTmem_filt
        have hTne : (T ∩ R).Nonempty := of_decide_eq_true hTne_dec
        have hTfeas : SingleMachineFeasible I T := hJfeas T hTJ
        have hcard_le : (T ∩ R).card ≤ (S ∩ R).card := by
          rw [hSinter]
          exact card_inter_le_dpMaxSubset I R T hTfeas
        have hTpos : (0 : ℝ) < ((T ∩ R).card : ℝ) := by exact_mod_cast hTne.card_pos
        have hle_real : ((T ∩ R).card : ℝ) ≤ ((S ∩ R).card : ℝ) := by exact_mod_cast hcard_le
        unfold Cslib.Algorithms.Lean.SetCover.costPerUncovered
        exact one_div_le_one_div_of_le hTpos hle_real
      have hJ_reassoc : J = (P ++ [S]) ++ L' ++ allFeasibleSubsets I := by
        simp only [J, hL_eq, List.append_assoc, List.cons_append, List.nil_append]
      have hP'disj : ∀ T ∈ P ++ [S], Disjoint T (R \ S) := by
        intro T hT
        rcases List.mem_append.1 hT with hTP | hTS
        · exact Disjoint.mono_right Finset.sdiff_subset (hPdisj T hTP)
        · rw [List.mem_singleton.1 hTS]
          exact Finset.disjoint_sdiff
      have hP'feas : ∀ T ∈ P ++ [S], SingleMachineFeasible I T := by
        intro T hT
        rcases List.mem_append.1 hT with hTP | hTS
        · exact hPfeas T hTP
        · rw [List.mem_singleton.1 hTS]
          exact hSfeas
      have hih := greedyLoop_eq_dpGreedyLoop I fuel (R \ S) (P ++ [S]) hP'disj hP'feas
      rw [← hJ_reassoc] at hih
      rw [Cslib.Algorithms.Lean.SetCover.greedyLoop, hbest, hL_eq]
      exact congrArg (S :: ·) hih

/-- **Exact bridge to `Cslib.Algorithms.Lean.SetCover.greedy`**: over the full collection of
single-machine-feasible subsets (with `dpGreedySets I` placed first for deterministic tie-breaking),
`Cslib.Algorithms.Lean.SetCover.greedy` returns the exact sequence `dpGreedySets I`. -/
theorem greedy_eq_dpGreedySets {n : ℕ} (I : Instance n) :
    Cslib.Algorithms.Lean.SetCover.greedy id (fun _ => (1 : ℝ))
      (dpGreedySets I ++ allFeasibleSubsets I) Finset.univ = dpGreedySets I := by
  unfold Cslib.Algorithms.Lean.SetCover.greedy
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by
    simp only [Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  simpa only [List.nil_append, dpGreedySets] using
    greedyLoop_eq_dpGreedyLoop I n Finset.univ [] (fun _ h => absurd h List.not_mem_nil)
      (fun _ h => absurd h List.not_mem_nil)

/-- **Harmonic bound for the DP-driven greedy algorithm** (via
`Cslib.Algorithms.Lean.SetCover.sum_greedy_le_harmonic_card_mul`):
`dpGreedyCount I ≤ H_n · OPT(I)`. -/
theorem dpGreedyCount_le_harmonic_mul_opt {n : ℕ} (I : Instance n) :
    (dpGreedyCount I : ℝ) ≤ (harmonic n : ℝ) * (opt I : ℝ) := by
  obtain ⟨τ, hfeas, -⟩ := exists_optimal_surjective_schedule I
  let J := dpGreedySets I ++ allFeasibleSubsets I
  let C : Finset (Finset (Fin n)) := Finset.univ.image (fun m : Fin (opt I) => machineJobs τ m)
  have hw : ∀ T ∈ J, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) T := fun _ _ => zero_le_one
  have hCJ : ∀ T ∈ C, T ∈ J := by
    intro T hT
    rcases Finset.mem_image.1 hT with ⟨m, _, rfl⟩
    exact List.mem_append_right _
      ((mem_allFeasibleSubsets_iff I _).2 (singleMachineFeasible_machineJobs hfeas m))
  have hcov : ∀ j ∈ (Finset.univ : Finset (Fin n)), ∃ T ∈ C, j ∈ id T := by
    intro j _
    refine ⟨machineJobs τ (τ j), Finset.mem_image.2 ⟨τ j, Finset.mem_univ _, rfl⟩, ?_⟩
    exact mem_machineJobs.2 rfl
  have hbound := Cslib.Algorithms.Lean.SetCover.sum_greedy_le_harmonic_card_mul
    (S := id) (w := fun _ => (1 : ℝ)) (J := J) (U := (Finset.univ : Finset (Fin n))) (C := C)
    hw hCJ hcov
  have hcardU : (Finset.univ : Finset (Fin n)).card = n := by
    simp only [Finset.card_univ, Fintype.card_fin]
  rw [greedy_eq_dpGreedySets I, hcardU] at hbound
  have hlhs : ((dpGreedySets I).map (fun _ => (1 : ℝ))).sum = (dpGreedyCount I : ℝ) := by
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one, dpGreedyCount_eq_length]
  have hrhs : ∑ T ∈ C, (1 : ℝ) ≤ (opt I : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hle : C.card ≤ opt I :=
      Finset.card_image_le.trans (by simp only [Finset.card_univ, Fintype.card_fin, le_rfl])
    exact_mod_cast hle
  rw [hlhs] at hbound
  exact hbound.trans
    (mul_le_mul_of_nonneg_left hrhs (Rat.cast_nonneg.2 (harmonic_nonneg n)))

/-- **Logarithmic `(1 + log n)` bound for the DP-driven greedy algorithm** (via
`Cslib.Algorithms.Lean.SetCover.sum_greedy_le_one_add_log_mul`):
`dpGreedyCount I ≤ (1 + log n) · OPT(I)`. -/
theorem dpGreedyCount_le_one_add_log_mul_opt {n : ℕ} (I : Instance n) :
    (dpGreedyCount I : ℝ) ≤ (1 + Real.log n) * (opt I : ℝ) := by
  obtain ⟨τ, hfeas, -⟩ := exists_optimal_surjective_schedule I
  let J := dpGreedySets I ++ allFeasibleSubsets I
  let C : Finset (Finset (Fin n)) := Finset.univ.image (fun m : Fin (opt I) => machineJobs τ m)
  have hw : ∀ T ∈ J, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) T := fun _ _ => zero_le_one
  have hCJ : ∀ T ∈ C, T ∈ J := by
    intro T hT
    rcases Finset.mem_image.1 hT with ⟨m, _, rfl⟩
    exact List.mem_append_right _
      ((mem_allFeasibleSubsets_iff I _).2 (singleMachineFeasible_machineJobs hfeas m))
  have hcov : ∀ j ∈ (Finset.univ : Finset (Fin n)), ∃ T ∈ C, j ∈ id T := by
    intro j _
    refine ⟨machineJobs τ (τ j), Finset.mem_image.2 ⟨τ j, Finset.mem_univ _, rfl⟩, ?_⟩
    exact mem_machineJobs.2 rfl
  have hd : ∀ T ∈ C, (id T ∩ (Finset.univ : Finset (Fin n))).card ≤ n := fun T _ => by
    simp only [id_eq, Finset.inter_univ]
    exact (Finset.card_le_univ T).trans_eq (Fintype.card_fin n)
  have hbound := Cslib.Algorithms.Lean.SetCover.sum_greedy_le_one_add_log_mul
    (S := id) (w := fun _ => (1 : ℝ)) (J := J) (U := (Finset.univ : Finset (Fin n))) (C := C)
    (d := n) hw hCJ hcov hd
  rw [greedy_eq_dpGreedySets I] at hbound
  have hlhs : ((dpGreedySets I).map (fun _ => (1 : ℝ))).sum = (dpGreedyCount I : ℝ) := by
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one, dpGreedyCount_eq_length]
  have hrhs : ∑ T ∈ C, (1 : ℝ) ≤ (opt I : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hle : C.card ≤ opt I :=
      Finset.card_image_le.trans (by simp only [Finset.card_univ, Fintype.card_fin, le_rfl])
    exact_mod_cast hle
  have h1log : 0 ≤ 1 + Real.log n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, Real.log_zero, add_zero, zero_le_one]
    · have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
      linarith
  rw [hlhs] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left hrhs h1log)

/-- **Theorem 7 (Concrete `O(log n)`-Approximation)** (`\label{th:lognApprox}`,
`main.tex:430-461`): for every instance `I` with `n ≥ 2` jobs in an arbitrary fixed order, the
DP-driven greedy set-cover algorithm computes a feasible schedule in at most `n * (n + 1) ^ 2` DP
states using at most `3 * Real.log n * OPT(I)` machines. -/
theorem dpGreedy_log_approx {n : ℕ} (hn : 2 ≤ n) (I : Instance n) :
    IsFeasibleSchedule I (dpGreedySchedule I) ∧
    (dpGreedyCount I : ℝ) ≤ 3 * Real.log n * (opt I : ℝ) ∧
    dpGreedySteps I ≤ n * (n + 1) ^ 2 := by
  refine ⟨dpGreedySchedule_isFeasible I, ?_, dpGreedySteps_le I⟩
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_mono : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have h1_le : 1 + Real.log n ≤ 3 * Real.log n := by linarith
  exact (dpGreedyCount_le_one_add_log_mul_opt I).trans
    (mul_le_mul_of_nonneg_right h1_le (Nat.cast_nonneg _))

/-- **Theorem 7 (`O(log n)`-Approximation, existential form)** (`\label{th:lognApprox}`,
`main.tex:430-461`): there exists an absolute constant `C > 0` such that for all `n ≥ 2` and all
instances `I : Instance n`, the polynomial-time DP-driven greedy set-cover algorithm produces a
feasible schedule using at most `C * Real.log n * OPT(I)` machines. -/
theorem dpGreedy_O_log_approx :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ (I : Instance n),
      IsFeasibleSchedule I (dpGreedySchedule I) ∧
      (dpGreedyCount I : ℝ) ≤ C * Real.log n * (opt I : ℝ) ∧
      dpGreedySteps I ≤ n * (n + 1) ^ 2 :=
  ⟨3, by norm_num, fun _ hn I => dpGreedy_log_approx hn I⟩

end Papers.arxiv_2412_10760
