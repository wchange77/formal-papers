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

public import Papers.arxiv_2608_29418.UnboundedBuckets
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-!
# Section 2: Large-Job Contiguous Block & $\Omega(1/\log K)$-Approximation (Theorem 2)

Formalizes Lemma 4 (`lem:general_unbounded_large_contiguous`), the exact large-job stabbing
algorithm, and Theorem 2 (`unboundedApproxAlg_feasible`, `unboundedApproxAlg_approx`,
`unboundedApproxAlg_approx_logb`, `computableInPolyTime_unboundedApproxAlg`) for weighted
throughput active-time scheduling with unbounded parallelism (`m = ∞`) from `arXiv:2608.29418`,
Section 2.

## Main definitions

* `largeJobsList`, `largeStabBool`, `largeStabWeight`, `largeBestStart`, `largeBucketActiveSet`:
  exact algorithm for large jobs (`p_j > ⌊K/2⌋`).
* `dedupInt`, `unboundedThroughputList`, `unboundedApproxAlg`: complete $\Omega(1/\log K)$
  approximation algorithm.

## Main results

* `exists_contiguousBlock_of_large_feasible` (Lemma 4 / `lem:general_unbounded_large_contiguous`):
  every feasible subset `S ⊆ J_large` is completed by some contiguous block of `K` slots.
* `unboundedApproxAlg_feasible`, `unboundedApproxAlg_approx`, `unboundedApproxAlg_approx_logb`,
  `computableInPolyTime_unboundedApproxAlg` (Theorem 2): feasibility, approximation ratio
  `(1 - e^{-1/8}) / (⌈log₂ K⌉ + 1)`, and polynomial running time in `(n, K)`.
-/

public section

namespace Papers.arxiv_2608_29418

open Finset Turing.MultiTapeTM
open scoped List

/-! ### Lemma 4 (`lem:general_unbounded_large_contiguous`) and large-bucket algorithm -/

/-- **Lemma 4 (`lem:general_unbounded_large_contiguous`)**: Let `S` be a subset of large jobs
(`p_j > ⌊K/2⌋`) feasible using at most `K` active slots. Then there exists a contiguous block
`I = [s, s + K - 1]` of `K` time slots such that `|I ∩ W_j| ≥ p_j` for every `j ∈ S`. -/
theorem exists_contiguousBlock_of_large_feasible {jobs : List Job} {K : ℕ}
    {S : Finset (Fin jobs.length)}
    (hlarge : ∀ i ∈ S, K / 2 < (jobs[i]).processingTime)
    (hfeas : ∃ A : Finset ℤ, A.card ≤ K ∧
      ∀ i ∈ S, (jobs[i]).processingTime ≤ (A ∩ (jobs[i]).window).card) :
    ∃ s : ℤ, ∀ i ∈ S,
      (jobs[i]).processingTime ≤ (Finset.Icc s (s + K - 1) ∩ (jobs[i]).window).card := by
  by_cases hS : S.Nonempty
  · obtain ⟨A, hAK, hAcomp⟩ := hfeas
    obtain ⟨i₀, hi₀S, hi₀max⟩ := Finset.exists_max_image S (fun i ↦ (jobs[i]).release) hS
    set τ : ℤ := (jobs[i₀]).release
    have hτ_mem : ∀ i ∈ S, τ ∈ (jobs[i]).window := by
      intro i hi
      rw [Job.mem_window]
      refine ⟨hi₀max i hi, ?_⟩
      have h1 := hAcomp i₀ hi₀S
      have h2 := hAcomp i hi
      have h3 := hlarge i₀ hi₀S
      have h4 := hlarge i hi
      have hne : ((A ∩ (jobs[i₀]).window) ∩ (A ∩ (jobs[i]).window)).Nonempty := by
        by_contra hemp
        have hdisj : Disjoint (A ∩ (jobs[i₀]).window) (A ∩ (jobs[i]).window) :=
          Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
        have hsum : (A ∩ (jobs[i₀]).window).card + (A ∩ (jobs[i]).window).card =
            ((A ∩ (jobs[i₀]).window) ∪ (A ∩ (jobs[i]).window)).card :=
          (Finset.card_union_of_disjoint hdisj).symm
        have hleA : ((A ∩ (jobs[i₀]).window) ∪ (A ∩ (jobs[i]).window)).card ≤ A.card :=
          Finset.card_le_card
            (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
        omega
      obtain ⟨t, ht⟩ := hne
      simp only [Finset.mem_inter, Job.mem_window] at ht
      omega
    set AL := A.filter (· < τ)
    set AR := A.filter (τ ≤ ·)
    have hLR : AL.card + AR.card = A.card := by
      have hcompl : AR = A.filter (fun a ↦ ¬ a < τ) := by
        ext a; simp only [AR, Finset.mem_filter, not_lt]
      rw [hcompl]
      exact Finset.card_filter_add_card_filter_not _
    let s : ℤ := τ - (AL.card : ℤ)
    refine ⟨s, fun i hi ↦ ?_⟩
    have hτW := Job.mem_window.mp (hτ_mem i hi)
    have hsplit : (A ∩ (jobs[i]).window).card =
        ((A ∩ (jobs[i]).window).filter (· < τ)).card +
        ((A ∩ (jobs[i]).window).filter (τ ≤ ·)).card := by
      have hcompl : (A ∩ (jobs[i]).window).filter (τ ≤ ·) =
          (A ∩ (jobs[i]).window).filter (fun a ↦ ¬ a < τ) := by
        ext a; simp only [Finset.mem_filter, not_lt]
      rw [hcompl]
      exact (Finset.card_filter_add_card_filter_not _).symm
    have hL_le1 : ((A ∩ (jobs[i]).window).filter (· < τ)).card ≤ AL.card :=
      Finset.card_le_card fun a ha ↦ by
        simp only [Finset.mem_filter, Finset.mem_inter, AL] at ha ⊢
        exact ⟨ha.1.1, ha.2⟩
    have hL_le2 : (((A ∩ (jobs[i]).window).filter (· < τ)).card : ℤ) ≤ τ - (jobs[i]).release := by
      have hsub : (A ∩ (jobs[i]).window).filter (· < τ) ⊆ Finset.Ico (jobs[i]).release τ := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_inter, Job.mem_window, Finset.mem_Ico] at ha ⊢
        exact ⟨ha.1.2.1, ha.2⟩
      have hc := Finset.card_le_card hsub
      have hIco : ((Finset.Ico (jobs[i]).release τ).card : ℤ) = τ - (jobs[i]).release := by
        simp only [Int.card_Ico]; omega
      omega
    have hR_le1 : ((A ∩ (jobs[i]).window).filter (τ ≤ ·)).card ≤ AR.card :=
      Finset.card_le_card fun a ha ↦ by
        simp only [Finset.mem_filter, Finset.mem_inter, AR] at ha ⊢
        exact ⟨ha.1.1, ha.2⟩
    have hR_le2 : (((A ∩ (jobs[i]).window).filter (τ ≤ ·)).card : ℤ) ≤
        (jobs[i]).deadline - τ + 1 := by
      have hsub : (A ∩ (jobs[i]).window).filter (τ ≤ ·) ⊆ Finset.Icc τ (jobs[i]).deadline := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_inter, Job.mem_window, Finset.mem_Icc] at ha ⊢
        exact ⟨ha.2, ha.1.2.2⟩
      have hc := Finset.card_le_card hsub
      have hIcc : ((Finset.Icc τ (jobs[i]).deadline).card : ℤ) = (jobs[i]).deadline - τ + 1 := by
        simp only [Int.card_Icc]; omega
      omega
    have hinter : Finset.Icc s (s + K - 1) ∩ (jobs[i]).window =
        Finset.Icc (max s (jobs[i]).release) (min (s + K - 1) (jobs[i]).deadline) := by
      ext t
      simp only [Finset.mem_inter, Finset.mem_Icc, Job.mem_window, max_le_iff, le_min_iff]
      omega
    rw [hinter, Int.card_Icc]
    have hcomp := hAcomp i hi
    omega
  · refine ⟨0, fun i hi ↦ absurd ⟨i, hi⟩ hS⟩

/-- Exact stabbing-interval characterization for a contiguous block `I_s = [s, s + K - 1]`
(Section 2, line 368). -/
theorem card_contiguousBlock_inter_window_ge_iff {j : Job} {K : ℕ} (hj : j.IsFeasibleWithin K)
    (s : ℤ) :
    j.processingTime ≤ (Finset.Icc s (s + K - 1) ∩ j.window).card ↔
      j.release + j.processingTime - K ≤ s ∧ s ≤ j.deadline - j.processingTime + 1 := by
  have hinter : Finset.Icc s (s + K - 1) ∩ j.window =
      Finset.Icc (max s j.release) (min (s + K - 1) j.deadline) := by
    ext t
    simp only [Finset.mem_inter, Finset.mem_Icc, Job.mem_window, max_le_iff, le_min_iff]
    omega
  rw [hinter, Int.card_Icc]
  rcases Job.isFeasibleWithin_iff.mp hj with ⟨hp1, hpK, hpW⟩
  rw [Job.card_window_nat] at hpW
  omega

/-- Large jobs in `jobs`: feasible jobs with `p_j > ⌊K/2⌋`. -/
def largeJobsList (jobs : List Job) (K : ℕ) : List Job :=
  jobs.filter fun j ↦ isFeasibleJobBool K j && decide (K / 2 < j.processingTime)

/-- Executable stabbing predicate for start position `s` and large job `j`. -/
def largeStabBool (K : ℕ) (s : ℤ) (j : Job) : Bool :=
  decide (j.release + (j.processingTime : ℤ) - (K : ℤ) ≤ s) &&
    decide (s ≤ j.deadline - (j.processingTime : ℤ) + 1)

/-- Characterization of `largeStabBool`. -/
@[simp]
theorem largeStabBool_eq_true_iff (K : ℕ) (s : ℤ) (j : Job) :
    largeStabBool K s j = true ↔
      j.release + (j.processingTime : ℤ) - (K : ℤ) ≤ s ∧
        s ≤ j.deadline - (j.processingTime : ℤ) + 1 := by
  simp [largeStabBool]

/-- Total weight of large jobs stabbed by start position `s`. -/
def largeStabWeight (large : List Job) (K : ℕ) (s : ℤ) : ℕ :=
  ((large.filter (largeStabBool K s)).map Job.weight).sum

/-- Optimal start slot for the large-job stabbing problem, checking left endpoints
`r_j + p_j - K`. -/
def largeBestStart (large : List Job) (K : ℕ) : ℤ :=
  let cands := large.map fun j ↦ j.release + (j.processingTime : ℤ) - (K : ℤ)
  cands.foldl
    (fun best s ↦ if largeStabWeight large K best < largeStabWeight large K s then s else best)
    (cands.headD 0)

/-- Active slot list `[s*, ..., s* + K - 1]` returned for the large bucket. -/
def largeBucketActiveSet (jobs : List Job) (K : ℕ) : List ℤ :=
  let s := largeBestStart (largeJobsList jobs K) K
  (List.range K).map fun i : ℕ ↦ s + (i : ℤ)

/-- `largeBucketActiveSet` activates at most `K` time slots. -/
theorem largeBucket_card_le (jobs : List Job) (K : ℕ) :
    (largeBucketActiveSet jobs K).toFinset.card ≤ K := by
  calc (largeBucketActiveSet jobs K).toFinset.card
      ≤ (largeBucketActiveSet jobs K).length := List.toFinset_card_le _
    _ = K := by simp [largeBucketActiveSet]

/-- Weight of large jobs completed by an active set `A`. -/
def optLargeWeight (jobs : List Job) (A : Finset ℤ) (K : ℕ) : ℕ :=
  ∑ i ∈ (unboundedCompleted jobs A).filter
      (fun i ↦ isFeasibleJobBool K (jobs[i]) = true ∧ K / 2 < (jobs[i]).processingTime),
    (jobs[i]).weight

private lemma largeStabWeight_foldl_ge (large : List Job) (K : ℕ) (cands : List ℤ) (init : ℤ) :
    largeStabWeight large K init ≤
      largeStabWeight large K (cands.foldl
        (fun best s ↦ if largeStabWeight large K best < largeStabWeight large K s then s else best)
        init) ∧
    ∀ s ∈ cands, largeStabWeight large K s ≤
      largeStabWeight large K (cands.foldl
        (fun best s ↦ if largeStabWeight large K best < largeStabWeight large K s then s else best)
        init) := by
  induction cands generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    set next := if largeStabWeight large K init < largeStabWeight large K x then x else init
    have h1 : largeStabWeight large K init ≤ largeStabWeight large K next := by
      dsimp [next]; split_ifs <;> omega
    have h2 : largeStabWeight large K x ≤ largeStabWeight large K next := by
      dsimp [next]; split_ifs <;> omega
    obtain ⟨hinit, hrest⟩ := ih next
    refine ⟨h1.trans hinit, fun s hs ↦ ?_⟩
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact h2.trans hinit
    · exact hrest s hs'

/-- `largeBestStart` maximizes `largeStabWeight` over ALL `s : ℤ`. -/
theorem largeStabWeight_le_bestStart (large : List Job) (K : ℕ) (s : ℤ) :
    largeStabWeight large K s ≤ largeStabWeight large K (largeBestStart large K) := by
  classical
  set hit := large.filter (largeStabBool K s)
  by_cases hne : hit = []
  · simp [largeStabWeight, hit, hne]
  · have hS : (hit.map fun j ↦ j.release + (j.processingTime : ℤ) - (K : ℤ)).toFinset.Nonempty := by
      cases hh : hit with
      | nil => exact absurd hh hne
      | cons j _ => exact ⟨j.release + (j.processingTime : ℤ) - (K : ℤ), by simp⟩
    set s' := (hit.map fun j ↦ j.release + (j.processingTime : ℤ) - (K : ℤ)).toFinset.max' hS
    obtain ⟨j₀, hj₀_hit, hj₀_eq⟩ :
        ∃ j ∈ hit, j.release + (j.processingTime : ℤ) - (K : ℤ) = s' := by
      simpa using Finset.max'_mem _ hS
    have hj₀_large : j₀ ∈ large := (List.mem_filter.mp hj₀_hit).1
    have hs'_le_s : s' ≤ s := by
      rw [← hj₀_eq]
      exact ((largeStabBool_eq_true_iff K s j₀).mp (List.mem_filter.mp hj₀_hit).2).1
    have hle_s' : largeStabWeight large K s ≤ largeStabWeight large K s' := by
      unfold largeStabWeight
      have hsub : ∀ l : List Job,
          (∀ j ∈ l, largeStabBool K s j = true → largeStabBool K s' j = true) →
          ((l.filter (largeStabBool K s)).map Job.weight).sum ≤
          ((l.filter (largeStabBool K s')).map Job.weight).sum := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons x xs ih =>
          intro hp
          have ih' := ih fun j hj ↦ hp j (List.mem_cons_of_mem _ hj)
          cases hx : largeStabBool K s x
          · cases hx' : largeStabBool K s' x
            · simp [hx, hx', ih']
            · simp only [List.filter_cons, hx, hx', Bool.false_eq_true, ↓reduceIte,
                List.map_cons, List.sum_cons]
              omega
          · have hx' := hp x List.mem_cons_self hx
            simp only [List.filter_cons, hx, hx', ↓reduceIte, List.map_cons, List.sum_cons]
            omega
      refine hsub large fun j hj hjs ↦ ?_
      have hj_hit : j ∈ hit := List.mem_filter.mpr ⟨hj, hjs⟩
      have hleft : j.release + (j.processingTime : ℤ) - (K : ℤ) ≤ s' :=
        Finset.le_max' _ _
          (by simp only [List.mem_toFinset, List.mem_map]; exact ⟨j, hj_hit, rfl⟩)
      have hright : s' ≤ j.deadline - (j.processingTime : ℤ) + 1 :=
        hs'_le_s.trans ((largeStabBool_eq_true_iff K s j).mp hjs).2
      exact (largeStabBool_eq_true_iff K s' j).mpr ⟨hleft, hright⟩
    have hs'_cand : s' ∈ large.map fun j ↦ j.release + (j.processingTime : ℤ) - (K : ℤ) :=
      List.mem_map.mpr ⟨j₀, hj₀_large, hj₀_eq⟩
    have hge := (largeStabWeight_foldl_ge large K
      (large.map fun j ↦ j.release + (j.processingTime : ℤ) - (K : ℤ))
      ((large.map fun j ↦ j.release + (j.processingTime : ℤ) - (K : ℤ)).headD 0)).2 s' hs'_cand
    exact hle_s'.trans hge

/-- The large-bucket algorithm achieves throughput at least `OPT_large`. -/
theorem largeBucket_weight_ge (jobs : List Job) (K : ℕ) {Astar : Finset ℤ}
    (hAstar : Astar.card ≤ K) :
    optLargeWeight jobs Astar K ≤
      unboundedThroughput jobs (largeBucketActiveSet jobs K).toFinset := by
  set Slarge := (unboundedCompleted jobs Astar).filter
    (fun i ↦ isFeasibleJobBool K (jobs[i]) = true ∧ K / 2 < (jobs[i]).processingTime)
  obtain ⟨s, hs⟩ := exists_contiguousBlock_of_large_feasible
    (jobs := jobs) (K := K) (S := Slarge)
    (fun i hi ↦ (Finset.mem_filter.mp hi).2.2)
    ⟨Astar, hAstar, fun i hi ↦ mem_unboundedCompleted.mp (Finset.mem_filter.mp hi).1⟩
  have h1 : optLargeWeight jobs Astar K ≤ largeStabWeight (largeJobsList jobs K) K s := by
    let pred : Job → Bool := fun j ↦
      isFeasibleJobBool K j && decide (K / 2 < j.processingTime) && largeStabBool K s j
    have hsub : Slarge ⊆ Finset.univ.filter fun i : Fin jobs.length ↦ pred (jobs[i]) = true := by
      intro i hi
      have hmem := Finset.mem_filter.mp hi
      have hfeas := (isFeasibleJobBool_eq_true_iff K (jobs[i])).mp hmem.2.1
      have hstab := (card_contiguousBlock_inter_window_ge_iff hfeas s).mp (hs i hi)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, pred, Bool.and_eq_true,
        decide_eq_true_eq, largeStabBool_eq_true_iff]
      exact ⟨⟨hmem.2.1, hmem.2.2⟩, hstab⟩
    have hfilt_eq : jobs.filter pred = (largeJobsList jobs K).filter (largeStabBool K s) := by
      simp only [largeJobsList, List.filter_filter, pred]
      congr 1; funext j; exact Bool.and_comm _ _
    calc optLargeWeight jobs Astar K
        = ∑ i ∈ Slarge, (jobs[i]).weight := rfl
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin jobs.length ↦ pred (jobs[i]) = true),
            (jobs[i]).weight := Finset.sum_le_sum_of_subset hsub
      _ = ((jobs.filter pred).map Job.weight).sum := sum_filter_eq_weight_sum jobs pred
      _ = largeStabWeight (largeJobsList jobs K) K s := by
          rw [hfilt_eq]; rfl
  have h2 := largeStabWeight_le_bestStart (largeJobsList jobs K) K s
  set sBest := largeBestStart (largeJobsList jobs K) K
  have hIcc : (largeBucketActiveSet jobs K).toFinset = Finset.Icc sBest (sBest + K - 1) := by
    ext t
    simp only [largeBucketActiveSet, sBest, List.mem_toFinset, List.mem_map, Finset.mem_Icc]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      omega
    · rintro ⟨hlo, hhi⟩
      refine ⟨(t - sBest).toNat, ?_, ?_⟩
      · rw [List.mem_range]; omega
      · omega
  have h3 : largeStabWeight (largeJobsList jobs K) K sBest ≤
      unboundedThroughput jobs (largeBucketActiveSet jobs K).toFinset := by
    let pred : Job → Bool := fun j ↦
      isFeasibleJobBool K j && decide (K / 2 < j.processingTime) && largeStabBool K sBest j
    have hfilt_eq : jobs.filter pred = (largeJobsList jobs K).filter (largeStabBool K sBest) := by
      simp only [largeJobsList, List.filter_filter, pred]
      congr 1; funext j; exact Bool.and_comm _ _
    have hEq : largeStabWeight (largeJobsList jobs K) K sBest =
        ∑ i ∈ Finset.univ.filter (fun i : Fin jobs.length ↦ pred (jobs[i]) = true),
          (jobs[i]).weight := by
      rw [sum_filter_eq_weight_sum, hfilt_eq]; rfl
    rw [hEq, unboundedThroughput_eq_sum, hIcc]
    refine Finset.sum_le_sum_of_subset fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pred, Bool.and_eq_true,
      decide_eq_true_eq, isFeasibleJobBool_eq_true_iff, largeStabBool_eq_true_iff] at hi
    rw [mem_unboundedCompleted]
    exact (card_contiguousBlock_inter_window_ge_iff hi.1.1 sBest).mpr hi.2
  exact h1.trans (h2.trans h3)

/-! ### Theorem 2: Overall $\Omega(1/\log K)$-approximation algorithm -/

/-- Deduplicates a list of integers preserving first occurrences. -/
def dedupInt (l : List ℤ) : List ℤ :=
  l.foldl (fun acc x ↦ if acc.contains x then acc else acc ++ [x]) []

private lemma mem_dedupInt_aux (l acc : List ℤ) (x : ℤ) :
    x ∈ l.foldl (fun a y ↦ if a.contains y then a else a ++ [y]) acc ↔ x ∈ acc ∨ x ∈ l := by
  induction l generalizing acc with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    split_ifs with hc
    · have hy : y ∈ acc := by simpa using hc
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hy
        · exact Or.inr h
    · simp only [List.mem_append, List.mem_singleton]
      tauto

private lemma nodup_dedupInt_aux (l acc : List ℤ) (hacc : acc.Nodup) :
    (l.foldl (fun a y ↦ if a.contains y then a else a ++ [y]) acc).Nodup := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons y ys ih =>
    simp only [List.foldl_cons]
    split_ifs with hc
    · exact ih acc hacc
    · refine ih _ ?_
      rw [List.nodup_append]
      refine ⟨hacc, List.nodup_singleton y, fun a ha b hb ↦ ?_⟩
      rw [List.mem_singleton] at hb
      subst hb
      intro heq
      subst heq
      exact hc (by simpa using ha)

/-- `dedupInt l` has the same elements as `l`. -/
theorem mem_dedupInt {l : List ℤ} {x : ℤ} : x ∈ dedupInt l ↔ x ∈ l := by
  unfold dedupInt
  simpa using mem_dedupInt_aux l [] x

/-- `dedupInt l` has no duplicate elements. -/
theorem nodup_dedupInt (l : List ℤ) : (dedupInt l).Nodup :=
  nodup_dedupInt_aux l [] List.nodup_nil

/-- Computable weighted throughput of a candidate active-slot list `A` for unbounded parallelism. -/
def unboundedThroughputList (jobs : List Job) (A : List ℤ) : ℕ :=
  let Ad := dedupInt A
  ((jobs.filter fun j ↦
      decide (j.processingTime ≤ Ad.countP fun t ↦ inWindowBool t j)).map Job.weight).sum

/-- `unboundedThroughputList jobs A` equals `unboundedThroughput jobs A.toFinset`. -/
theorem unboundedThroughputList_eq (jobs : List Job) (A : List ℤ) :
    unboundedThroughputList jobs A = unboundedThroughput jobs A.toFinset := by
  have hcount : ∀ j : Job,
      (dedupInt A).countP (fun t ↦ inWindowBool t j) = (A.toFinset ∩ j.window).card := by
    intro j
    rw [List.countP_eq_length_filter]
    have hnd : ((dedupInt A).filter fun t ↦ inWindowBool t j).Nodup :=
      (nodup_dedupInt A).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext t
    simp [mem_dedupInt]
  have hpred : ∀ j : Job,
      decide (j.processingTime ≤ (dedupInt A).countP fun t ↦ inWindowBool t j) =
      decide (j.processingTime ≤ (A.toFinset ∩ j.window).card) := fun j ↦ by rw [hcount j]
  unfold unboundedThroughputList
  rw [unboundedThroughput_eq_sum]
  dsimp only
  simp_rw [hpred]
  change ((jobs.filter
      fun j ↦ decide (j.processingTime ≤ (A.toFinset ∩ j.window).card)).map Job.weight).sum = _
  rw [← sum_filter_eq_weight_sum jobs
      (fun j ↦ decide (j.processingTime ≤ (A.toFinset ∩ j.window).card))]
  congr 1
  ext i
  simp [mem_unboundedCompleted]

/-- The complete $\Omega(1/\log K)$-approximation algorithm of Section 2 (Theorem 2):
evaluates the large-job contiguous block and the greedy block solution for every regular bucket
`q ∈ Q`, returning the active-slot list of maximum weighted throughput. -/
def unboundedApproxAlg (x : UnboundedOptInstance) : List ℤ :=
  let largeSol := largeBucketActiveSet x.jobs x.budget
  let regSols := (bucketSizesList x.budget).map (greedyBucketActiveSet x.jobs x.budget)
  regSols.foldl
    (fun best cur ↦
      if unboundedThroughputList x.jobs best < unboundedThroughputList x.jobs cur
      then cur else best)
    largeSol

private lemma foldl_best_sol (jobs : List Job) (K : ℕ) (cands : List (List ℤ)) (init : List ℤ)
    (hinit : init.toFinset.card ≤ K) (hcands : ∀ A ∈ cands, A.toFinset.card ≤ K) :
    let res := cands.foldl
      (fun best cur ↦
        if unboundedThroughputList jobs best < unboundedThroughputList jobs cur
        then cur else best) init
    res.toFinset.card ≤ K ∧
    unboundedThroughput jobs init.toFinset ≤ unboundedThroughput jobs res.toFinset ∧
    ∀ A ∈ cands, unboundedThroughput jobs A.toFinset ≤ unboundedThroughput jobs res.toFinset := by
  induction cands generalizing init with
  | nil => simp [hinit]
  | cons x xs ih =>
    simp only [List.foldl_cons]
    set next :=
      if unboundedThroughputList jobs init < unboundedThroughputList jobs x then x else init
    have hnext_card : next.toFinset.card ≤ K := by
      dsimp [next]; split_ifs
      · exact hcands x List.mem_cons_self
      · exact hinit
    have h1 : unboundedThroughput jobs init.toFinset ≤ unboundedThroughput jobs next.toFinset := by
      rw [← unboundedThroughputList_eq, ← unboundedThroughputList_eq]
      dsimp [next]; split_ifs <;> omega
    have h2 : unboundedThroughput jobs x.toFinset ≤ unboundedThroughput jobs next.toFinset := by
      rw [← unboundedThroughputList_eq, ← unboundedThroughputList_eq]
      dsimp [next]; split_ifs <;> omega
    obtain ⟨hcard, hinit', hrest⟩ := ih next hnext_card fun A hA ↦
      hcands A (List.mem_cons_of_mem _ hA)
    refine ⟨hcard, h1.trans hinit', fun A hA ↦ ?_⟩
    rcases List.mem_cons.mp hA with rfl | hA'
    · exact h2.trans hinit'
    · exact hrest A hA'

/-- **Theorem 2 (feasibility)**: `unboundedApproxAlg x` activates at most `K` time slots. -/
theorem unboundedApproxAlg_feasible (x : UnboundedOptInstance) :
    (unboundedApproxAlg x).toFinset.card ≤ x.budget := by
  unfold unboundedApproxAlg
  refine (foldl_best_sol x.jobs x.budget _ _ (largeBucket_card_le x.jobs x.budget) ?_).1
  intro A hA
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hA
  exact greedyBucket_card_le x.jobs x.budget q

/-- Partitioning optimal weight across the large bucket and all regular buckets (`main.tex:285`). -/
theorem opt_eq_optLarge_add_sum_optBucket {jobs : List Job} {K : ℕ} {Astar : Finset ℤ}
    (hpos : ∀ j ∈ jobs, 0 < j.processingTime) (hAstar : Astar.card ≤ K) :
    unboundedThroughput jobs Astar =
      optLargeWeight jobs Astar K +
      ∑ q ∈ (bucketSizesList K).toFinset, optBucketWeight jobs Astar K q := by
  classical
  have hcomp_feas : ∀ i ∈ unboundedCompleted jobs Astar, isFeasibleJobBool K (jobs[i]) = true := by
    intro i hi
    rw [mem_unboundedCompleted] at hi
    rw [isFeasibleJobBool_eq_true_iff, Job.isFeasibleWithin_iff]
    refine ⟨hpos _ (List.getElem_mem i.isLt), ?_, ?_⟩
    · exact hi.trans ((Finset.card_le_card Finset.inter_subset_left).trans hAstar)
    · exact hi.trans (Finset.card_le_card Finset.inter_subset_right)
  let Slarge := (unboundedCompleted jobs Astar).filter
    fun i ↦ isFeasibleJobBool K (jobs[i]) = true ∧ K / 2 < (jobs[i]).processingTime
  let Sreg := (unboundedCompleted jobs Astar).filter
    fun i ↦ isFeasibleJobBool K (jobs[i]) = true ∧ (jobs[i]).processingTime ≤ K / 2
  have hunion : unboundedCompleted jobs Astar = Slarge ∪ Sreg := by
    ext i
    simp only [Finset.mem_union, Slarge, Sreg, Finset.mem_filter]
    constructor
    · intro hi
      have hf := hcomp_feas i hi
      by_cases h : K / 2 < (jobs[i]).processingTime
      · exact Or.inl ⟨hi, hf, h⟩
      · exact Or.inr ⟨hi, hf, by omega⟩
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
  have hdisj : Disjoint Slarge Sreg := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Slarge, Sreg, Finset.mem_filter] at h1 h2
    omega
  rw [unboundedThroughput_eq_sum, hunion, Finset.sum_union hdisj]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin jobs.length ↦
      jobBucket K (jobs[i]).processingTime) (t := (bucketSizesList K).toFinset)]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [optBucketWeight_eq_sum]
    congr 1
    ext i
    simp only [Sreg, Finset.mem_filter]
    tauto
  · intro i hi
    simp only [Sreg, Finset.mem_filter] at hi
    have hfeas := Job.isFeasibleWithin_iff.mp ((isFeasibleJobBool_eq_true_iff K _).mp hi.2.1)
    exact List.mem_toFinset.mpr (jobBucket_spec hfeas.1 hi.2.2).1

/-- **Theorem 2 (approximation ratio, `main.tex:372–377`)**: For general intervals with unbounded
parallelism (positive processing times), `unboundedApproxAlg` returns a feasible schedule
of value at least `((1 - e^{-1/8}) / (⌈log₂ K⌉ + 1)) OPT`. -/
theorem unboundedApproxAlg_approx (x : UnboundedOptInstance)
    (hpos : ∀ j ∈ x.jobs, 0 < j.processingTime) :
    ((1 - Real.exp (-1 / 8 : ℝ)) / ((Nat.clog 2 x.budget : ℝ) + 1)) *
        (unboundedOptThroughput x.jobs x.budget : ℝ) ≤
      (unboundedThroughput x.jobs (unboundedApproxAlg x).toFinset : ℝ) := by
  obtain ⟨Astar, hAstar, hOptEq⟩ := exists_unbounded_optimal x.jobs x.budget
  rw [← hOptEq]
  set α : ℝ := 1 - Real.exp (-1 / 8 : ℝ)
  have hα_pos : 0 < α := by
    have : Real.exp (-1 / 8 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    dsimp only [α]; linarith
  have hα_le1 : α ≤ 1 := by
    have : 0 < Real.exp (-1 / 8 : ℝ) := Real.exp_pos _
    dsimp only [α]; linarith
  have hbest := foldl_best_sol x.jobs x.budget
    ((bucketSizesList x.budget).map (greedyBucketActiveSet x.jobs x.budget))
    (largeBucketActiveSet x.jobs x.budget)
    (largeBucket_card_le x.jobs x.budget)
    (by
      intro A hA
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hA
      exact greedyBucket_card_le x.jobs x.budget q)
  set ALG : ℝ := (unboundedThroughput x.jobs (unboundedApproxAlg x).toFinset : ℝ)
  have hlarge_le : α * (optLargeWeight x.jobs Astar x.budget : ℝ) ≤ ALG := by
    have h1 : (optLargeWeight x.jobs Astar x.budget : ℝ) ≤ ALG := by
      have := (largeBucket_weight_ge x.jobs x.budget hAstar).trans hbest.2.1
      dsimp only [ALG, unboundedApproxAlg]
      exact_mod_cast this
    have h2 : α * (optLargeWeight x.jobs Astar x.budget : ℝ) ≤
        1 * (optLargeWeight x.jobs Astar x.budget : ℝ) :=
      mul_le_mul_of_nonneg_right hα_le1 (Nat.cast_nonneg _)
    linarith
  have hreg_le : ∀ q ∈ (bucketSizesList x.budget).toFinset,
      α * (optBucketWeight x.jobs Astar x.budget q : ℝ) ≤ ALG := by
    intro q hq
    have hq' := List.mem_toFinset.mp hq
    have h1 := greedyBucket_weight_ge x.jobs x.budget q hAstar hq'
    have h2 : (unboundedThroughput x.jobs (greedyBucketActiveSet x.jobs x.budget q).toFinset : ℝ) ≤
        ALG := by
      dsimp only [ALG, unboundedApproxAlg]
      exact_mod_cast hbest.2.2 _ (List.mem_map.mpr ⟨q, hq', rfl⟩)
    exact h1.trans h2
  have hsum_le :
      α * (unboundedThroughput x.jobs Astar : ℝ) ≤
        (((bucketSizesList x.budget).toFinset.card : ℝ) + 1) * ALG := by
    rw [opt_eq_optLarge_add_sum_optBucket hpos hAstar]
    push_cast
    rw [mul_add, Finset.mul_sum]
    have hsum_reg :
        ∑ q ∈ (bucketSizesList x.budget).toFinset,
          α * (optBucketWeight x.jobs Astar x.budget q : ℝ) ≤
        ((bucketSizesList x.budget).toFinset.card : ℝ) * ALG := by
      calc ∑ q ∈ (bucketSizesList x.budget).toFinset,
              α * (optBucketWeight x.jobs Astar x.budget q : ℝ)
          ≤ ∑ _q ∈ (bucketSizesList x.budget).toFinset, ALG := Finset.sum_le_sum hreg_le
        _ = ((bucketSizesList x.budget).toFinset.card : ℝ) * ALG := by simp
    linarith
  have hcard_le : ((bucketSizesList x.budget).toFinset.card : ℝ) + 1 ≤
      (Nat.clog 2 x.budget : ℝ) + 1 := by
    have h1 : (bucketSizesList x.budget).toFinset.card ≤ Nat.clog 2 x.budget :=
      (List.toFinset_card_le _).trans (length_bucketSizesList_le_clog x.budget)
    exact_mod_cast Nat.add_le_add_right h1 1
  have hALG_nonneg : 0 ≤ ALG := Nat.cast_nonneg _
  have hden_pos : (0 : ℝ) < (Nat.clog 2 x.budget : ℝ) + 1 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  calc α * (unboundedThroughput x.jobs Astar : ℝ)
      ≤ (((bucketSizesList x.budget).toFinset.card : ℝ) + 1) * ALG := hsum_le
    _ ≤ ((Nat.clog 2 x.budget : ℝ) + 1) * ALG := mul_le_mul_of_nonneg_right hcard_le hALG_nonneg
    _ = ALG * ((Nat.clog 2 x.budget : ℝ) + 1) := mul_comm _ _

/-- Equivalent `⌈Real.logb 2 K⌉₊ + 1` form of Theorem 2 for `K ≥ 1`. -/
theorem unboundedApproxAlg_approx_logb (x : UnboundedOptInstance)
    (hK : 1 ≤ x.budget) (hpos : ∀ j ∈ x.jobs, 0 < j.processingTime) :
    ((1 - Real.exp (-1 / 8 : ℝ)) / ((⌈Real.logb 2 (x.budget : ℝ)⌉₊ : ℝ) + 1)) *
        (unboundedOptThroughput x.jobs x.budget : ℝ) ≤
      (unboundedThroughput x.jobs (unboundedApproxAlg x).toFinset : ℝ) := by
  rw [← natClog_two_eq_ceil_logb hK]
  exact unboundedApproxAlg_approx x hpos

/-! ### Polynomial-time computability of the overall approximation algorithm (Theorem 2) -/

/-- `largeJobsList` is polynomial-time for binary jobs and unary `K`. -/
theorem computableInPolyTime_largeJobsList :
    ComputableInPolyTime (fun p : List Job × ℕ ↦ largeJobsList p.1 p.2)
      (encPair (encList encJob) encUnary) (encList encJob) := by
  let encP := encPair (encList encJob) encUnary
  have hjobs := ComputableInPolyTime.fst (encList encJob) encUnary
  have hK := ComputableInPolyTime.snd (encList encJob) encUnary
  have hP := ComputableInPolyTime.fst encP encJob
  have hj := ComputableInPolyTime.snd encP encJob
  have hfeas := computableInPolyTime_isFeasibleJobBool.comp ((hK.comp hP).prod hj)
  have hgtHalf : ComputableInPolyTime
      (fun p : (List Job × ℕ) × Job ↦ decide (p.1.2 / 2 < p.2.processingTime))
      (encPair encP encJob) encBool :=
    ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.unary_to_binary.comp
        (computableInPolyTime_unary_div.comp ((hK.comp hP).prod (ComputableInPolyTime.const 2))))
      (computableInPolyTime_job_processingTime.comp hj)
  exact ComputableInPolyTime.filterWithInput hjobs (hfeas.bool_and' hgtHalf)

/-- `largeStabBool` is polynomial-time for unary `K`, binary integer `s`, and binary `Job`. -/
theorem computableInPolyTime_largeStabBool :
    ComputableInPolyTime (fun p : (ℕ × ℤ) × Job ↦ largeStabBool p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encIntBin) encJob) encBool := by
  let encP := encPair (encPair encUnary encIntBin) encJob
  have hK : ComputableInPolyTime (fun p : (ℕ × ℤ) × Job ↦ p.1.1) encP encUnary :=
    (ComputableInPolyTime.fst encUnary encIntBin).comp
      (ComputableInPolyTime.fst (encPair encUnary encIntBin) encJob)
  have hs : ComputableInPolyTime (fun p : (ℕ × ℤ) × Job ↦ p.1.2) encP encIntBin :=
    (ComputableInPolyTime.snd encUnary encIntBin).comp
      (ComputableInPolyTime.fst (encPair encUnary encIntBin) encJob)
  have hj : ComputableInPolyTime (fun p : (ℕ × ℤ) × Job ↦ p.2) encP encJob :=
    ComputableInPolyTime.snd (encPair encUnary encIntBin) encJob
  have hr := computableInPolyTime_job_release.comp hj
  have hd := computableInPolyTime_job_deadline.comp hj
  have hp := ComputableInPolyTime.intBin_natCast.comp
    (computableInPolyTime_job_processingTime.comp hj)
  have hKZ := ComputableInPolyTime.intBin_natCast_unary.comp hK
  have h1 := ComputableInPolyTime.intBin_le'
    (ComputableInPolyTime.intBin_sub' (ComputableInPolyTime.intBin_add' hr hp) hKZ) hs
  have h2 := ComputableInPolyTime.intBin_le' hs
    (ComputableInPolyTime.intBin_add' (ComputableInPolyTime.intBin_sub' hd hp)
      (ComputableInPolyTime.const 1))
  exact h1.bool_and' h2

/-- `largeStabWeight` is polynomial-time. -/
theorem computableInPolyTime_largeStabWeight :
    ComputableInPolyTime (fun p : (List Job × ℕ) × ℤ ↦ largeStabWeight p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encJob) encUnary) encIntBin) encNat := by
  let encP := encPair (encPair (encList encJob) encUnary) encIntBin
  have hl : ComputableInPolyTime (fun p : (List Job × ℕ) × ℤ ↦ p.1.1) encP (encList encJob) :=
    (ComputableInPolyTime.fst (encList encJob) encUnary).comp
      (ComputableInPolyTime.fst (encPair (encList encJob) encUnary) encIntBin)
  have hK : ComputableInPolyTime (fun p : (List Job × ℕ) × ℤ ↦ p.1.2) encP encUnary :=
    (ComputableInPolyTime.snd (encList encJob) encUnary).comp
      (ComputableInPolyTime.fst (encPair (encList encJob) encUnary) encIntBin)
  have hs : ComputableInPolyTime (fun p : (List Job × ℕ) × ℤ ↦ p.2) encP encIntBin :=
    ComputableInPolyTime.snd (encPair (encList encJob) encUnary) encIntBin
  have hP := ComputableInPolyTime.fst encP encJob
  have hj := ComputableInPolyTime.snd encP encJob
  have hfilt : ComputableInPolyTime
      (fun p : (List Job × ℕ) × ℤ ↦ p.1.1.filter (largeStabBool p.1.2 p.2))
      encP (encList encJob) :=
    ComputableInPolyTime.filterWithInput hl
      (computableInPolyTime_largeStabBool.comp (((hK.comp hP).prod (hs.comp hP)).prod hj))
  have hweights : ComputableInPolyTime
      (fun p : (List Job × ℕ) × ℤ ↦ (p.1.1.filter (largeStabBool p.1.2 p.2)).map Job.weight)
      encP (encList encNat) :=
    ComputableInPolyTime.mapWith
      (computableInPolyTime_job_weight.comp (ComputableInPolyTime.snd encBool encJob))
      (ComputableInPolyTime.const false) hfilt
  exact ComputableInPolyTime.binary_sum.comp hweights

/-- `largeBestStart` is polynomial-time. -/
theorem computableInPolyTime_largeBestStart :
    ComputableInPolyTime (fun p : List Job × ℕ ↦ largeBestStart p.1 p.2)
      (encPair (encList encJob) encUnary) encIntBin := by
  let encP := encPair (encList encJob) encUnary
  have hl := ComputableInPolyTime.fst (encList encJob) encUnary
  have hK := ComputableInPolyTime.snd (encList encJob) encUnary
  have hcands : ComputableInPolyTime
      (fun p : List Job × ℕ ↦
        p.1.map fun j ↦ j.release + (j.processingTime : ℤ) - (p.2 : ℤ))
      encP (encList encIntBin) :=
    ComputableInPolyTime.mapWith
      (ComputableInPolyTime.intBin_sub'
        (ComputableInPolyTime.intBin_add'
          (computableInPolyTime_job_release.comp' (ComputableInPolyTime.snd encUnary encJob))
          (ComputableInPolyTime.intBin_natCast.comp'
            (computableInPolyTime_job_processingTime.comp'
              (ComputableInPolyTime.snd encUnary encJob))))
        (ComputableInPolyTime.intBin_natCast_unary.comp'
          (ComputableInPolyTime.fst encUnary encJob)))
      hK hl
  have hinit : ComputableInPolyTime
      (fun p : List Job × ℕ ↦
        (p.1.map fun j ↦ j.release + (j.processingTime : ℤ) - (p.2 : ℤ)).headD 0)
      encP encIntBin :=
    (ComputableInPolyTime.headD (encA := encIntBin) (encL := encList encIntBin) (0 : ℤ)).comp'
      hcands
  let encQ := encPair (encPair encP encIntBin) encIntBin
  have hleft : ComputableInPolyTime
      (fun p : ((List Job × ℕ) × ℤ) × ℤ ↦ largeStabWeight p.1.1.1 p.1.1.2 p.1.2) encQ encNat :=
    (computableInPolyTime_largeStabWeight.comp'
      (ComputableInPolyTime.fst (encPair encP encIntBin) encIntBin)).of_enc_eq
      fun _ ↦ congrArg encNat rfl
  have hright : ComputableInPolyTime
      (fun p : ((List Job × ℕ) × ℤ) × ℤ ↦ largeStabWeight p.1.1.1 p.1.1.2 p.2) encQ encNat :=
    (computableInPolyTime_largeStabWeight.comp'
      (((ComputableInPolyTime.fst encP encIntBin).comp'
        (ComputableInPolyTime.fst (encPair encP encIntBin) encIntBin)).prod
        (ComputableInPolyTime.snd (encPair encP encIntBin) encIntBin))).of_enc_eq
      fun _ ↦ congrArg encNat rfl
  have hpick : ComputableInPolyTime
      (fun p : ((List Job × ℕ) × ℤ) × ℤ ↦
        decide (largeStabWeight p.1.1.1 p.1.1.2 p.1.2 < largeStabWeight p.1.1.1 p.1.1.2 p.2))
      encQ encBool :=
    ComputableInPolyTime.binary_lt' hleft hright
  have hres := computableInPolyTime_foldl_choose
    (pick := fun (par : List Job × ℕ) (best s : ℤ) ↦
      decide (largeStabWeight par.1 par.2 best < largeStabWeight par.1 par.2 s))
    ComputableInPolyTime.id' hcands hinit hpick
  refine hres.of_enc_eq fun p ↦ congrArg encIntBin ?_
  unfold largeBestStart
  simp only [decide_eq_true_eq]

/-- `largeBucketActiveSet` is polynomial-time for binary jobs and unary `K`. -/
theorem computableInPolyTime_largeBucketActiveSet :
    ComputableInPolyTime (fun p : List Job × ℕ ↦ largeBucketActiveSet p.1 p.2)
      (encPair (encList encJob) encUnary) (encList encIntBin) := by
  let encP := encPair (encList encJob) encUnary
  have hK := ComputableInPolyTime.snd (encList encJob) encUnary
  have hs : ComputableInPolyTime
      (fun p : List Job × ℕ ↦ largeBestStart (largeJobsList p.1 p.2) p.2) encP encIntBin :=
    (computableInPolyTime_largeBestStart.comp'
      (computableInPolyTime_largeJobsList.prod hK)).of_enc_eq fun _ ↦ congrArg encIntBin rfl
  have hrange : ComputableInPolyTime (fun p : List Job × ℕ ↦ List.range p.2)
      encP (encList encUnary) :=
    computableInPolyTime_listRange.comp' hK
  have hres := ComputableInPolyTime.mapWith
    (ComputableInPolyTime.intBin_add'
      (ComputableInPolyTime.fst encIntBin encUnary)
      (ComputableInPolyTime.intBin_natCast_unary.comp'
        (ComputableInPolyTime.snd encIntBin encUnary)))
    hs hrange
  exact hres.of_enc_eq fun _ ↦ congrArg (encList encIntBin) (by unfold largeBucketActiveSet; rfl)

/-- `dedupInt` is polynomial-time on binary integer lists. -/
theorem computableInPolyTime_dedupInt :
    ComputableInPolyTime dedupInt (encList encIntBin) (encList encIntBin) := by
  have h1 := ComputableInPolyTime.fst (encList encIntBin) encIntBin
  have h2 := ComputableInPolyTime.snd (encList encIntBin) encIntBin
  have hcont := computableInPolyTime_listContains encIntBin
  have hsing : ComputableInPolyTime (fun p : List ℤ × ℤ ↦ [p.2])
      (encPair (encList encIntBin) encIntBin) (encList encIntBin) :=
    (ComputableInPolyTime.cons encIntBin).comp' (h2.prod (ComputableInPolyTime.const []))
  have happ : ComputableInPolyTime (fun p : List ℤ × ℤ ↦ p.1 ++ [p.2])
      (encPair (encList encIntBin) encIntBin) (encList encIntBin) :=
    (ComputableInPolyTime.listAppend encIntBin).comp' (h1.prod hsing)
  have hstep : ComputableInPolyTime
      (fun p : List ℤ × ℤ ↦ if p.1.contains p.2 then p.1 else p.1 ++ [p.2])
      (encPair (encList encIntBin) encIntBin) (encList encIntBin) :=
    hcont.ite h1 happ
  refine (ComputableInPolyTime.foldl_spec (encL := encList encIntBin)
    ComputableInPolyTime.id' (ComputableInPolyTime.const []) hstep
    (invariant := fun l consumed st ↦ st.length ≤ consumed.length ∧ ∀ y ∈ st, y ∈ l)
    (hbase := fun _ ↦ ⟨le_rfl, by simp⟩)
    (hpreserve := fun l consumed st val hpref ⟨hlen, hmem⟩ ↦ by
      split_ifs
      · exact ⟨by simp; omega, hmem⟩
      · refine ⟨by simp; omega, fun y hy ↦ ?_⟩
        rcases List.mem_append.mp hy with hy1 | hy2
        · exact hmem y hy1
        · rw [List.mem_singleton] at hy2
          subst hy2
          exact hpref.subset (by simp))
    (size := fun l ↦ l.length * (2 * (encList encIntBin l).length + 1))
    (hsize := (ComputableInPolyTime.length_list encIntBin).polyBounded.mul
      (((PolyBounded.const 2).mul PolyBounded.self).add (PolyBounded.const 1)))
    (hbound := fun l consumed st hpref ⟨hlen, hmem⟩ ↦ by
      have h1 := length_encList_le encIntBin st fun y hy ↦
        SizedListEncoding.length_elem_le (encA := encIntBin) (encL := encList encIntBin)
          l y (hmem y hy)
      have h2 := Nat.mul_le_mul_right (2 * (encList encIntBin l).length + 1)
        (hlen.trans hpref.length_le)
      exact h1.trans h2)).1

/-- `unboundedThroughputList` is polynomial-time. -/
theorem computableInPolyTime_unboundedThroughputList :
    ComputableInPolyTime (fun p : List Job × List ℤ ↦ unboundedThroughputList p.1 p.2)
      (encPair (encList encJob) (encList encIntBin)) encNat := by
  let encP := encPair (encList encJob) (encList encIntBin)
  have hjobs : ComputableInPolyTime (fun p : List Job × List ℤ ↦ p.1) encP (encList encJob) :=
    ComputableInPolyTime.fst (encList encJob) (encList encIntBin)
  have hAd : ComputableInPolyTime (fun p : List Job × List ℤ ↦ dedupInt p.2)
      encP (encList encIntBin) :=
    computableInPolyTime_dedupInt.comp'
      (ComputableInPolyTime.snd (encList encJob) (encList encIntBin))
  have hP := ComputableInPolyTime.fst encP encJob
  have hj := ComputableInPolyTime.snd encP encJob
  have hcnt : ComputableInPolyTime
      (fun q : (List Job × List ℤ) × Job ↦ (dedupInt q.1.2).countP fun t ↦ inWindowBool t q.2)
      (encPair encP encJob) encUnary :=
    ComputableInPolyTime.countPWithInput (hAd.comp' hP)
      (computableInPolyTime_inWindowBool.comp'
        ((ComputableInPolyTime.snd (encPair encP encJob) encIntBin).prod
          (hj.comp' (ComputableInPolyTime.fst (encPair encP encJob) encIntBin))))
  have hpred : ComputableInPolyTime
      (fun q : (List Job × List ℤ) × Job ↦
        decide (q.2.processingTime ≤ (dedupInt q.1.2).countP fun t ↦ inWindowBool t q.2))
      (encPair encP encJob) encBool :=
    computableInPolyTime_binary_le'
      (computableInPolyTime_job_processingTime.comp' hj)
      (ComputableInPolyTime.unary_to_binary.comp' hcnt)
  have hfilt := ComputableInPolyTime.filterWithInput
    (test := fun (p : List Job × List ℤ) (j : Job) ↦
      decide (j.processingTime ≤ (dedupInt p.2).countP fun t ↦ inWindowBool t j))
    hjobs hpred
  have hweights : ComputableInPolyTime
      (fun p : List Job × List ℤ ↦
        (p.1.filter fun j ↦
          decide (j.processingTime ≤ (dedupInt p.2).countP fun t ↦ inWindowBool t j)).map
            Job.weight)
      encP (encList encNat) :=
    ComputableInPolyTime.mapWith
      (computableInPolyTime_job_weight.comp' (ComputableInPolyTime.snd encBool encJob))
      (ComputableInPolyTime.const false) hfilt
  exact (ComputableInPolyTime.binary_sum.comp' hweights).of_enc_eq fun _ ↦
    congrArg encNat (by unfold unboundedThroughputList; rfl)

/-- **Theorem 2 (polynomial running time in `n` and `K`)**: `unboundedApproxAlg` is computable
in deterministic polynomial time on a multi-tape Turing machine under `encUnboundedOptUnaryK`. -/
theorem computableInPolyTime_unboundedApproxAlg :
    ComputableInPolyTime unboundedApproxAlg encUnboundedOptUnaryK (encList encIntBin) := by
  have hjobs := computableInPolyTime_unboundedOpt_jobs
  have hK := computableInPolyTime_unboundedOpt_budget
  have hlarge : ComputableInPolyTime (fun x : UnboundedOptInstance ↦
      largeBucketActiveSet x.jobs x.budget) encUnboundedOptUnaryK (encList encIntBin) :=
    (computableInPolyTime_largeBucketActiveSet.comp' (hjobs.prod hK)).of_enc_eq
      fun _ ↦ congrArg (encList encIntBin) rfl
  have hqs : ComputableInPolyTime (fun x : UnboundedOptInstance ↦ bucketSizesList x.budget)
      encUnboundedOptUnaryK (encList encUnary) :=
    computableInPolyTime_bucketSizesList.comp' hK
  have hreg : ComputableInPolyTime
      (fun x : UnboundedOptInstance ↦
        (bucketSizesList x.budget).map (greedyBucketActiveSet x.jobs x.budget))
      encUnboundedOptUnaryK (encList (encList encIntBin)) :=
    ComputableInPolyTime.mapWith computableInPolyTime_greedyBucketActiveSet (hjobs.prod hK) hqs
  let encQ := encPair (encPair (encList encJob) (encList encIntBin)) (encList encIntBin)
  have hleft : ComputableInPolyTime
      (fun p : (List Job × List ℤ) × List ℤ ↦ unboundedThroughputList p.1.1 p.1.2)
      encQ encNat :=
    (computableInPolyTime_unboundedThroughputList.comp'
      (ComputableInPolyTime.fst (encPair (encList encJob) (encList encIntBin))
        (encList encIntBin))).of_enc_eq fun _ ↦ congrArg encNat rfl
  have hright : ComputableInPolyTime
      (fun p : (List Job × List ℤ) × List ℤ ↦ unboundedThroughputList p.1.1 p.2)
      encQ encNat :=
    (computableInPolyTime_unboundedThroughputList.comp'
      (((ComputableInPolyTime.fst (encList encJob) (encList encIntBin)).comp'
        (ComputableInPolyTime.fst (encPair (encList encJob) (encList encIntBin))
          (encList encIntBin))).prod
        (ComputableInPolyTime.snd (encPair (encList encJob) (encList encIntBin))
          (encList encIntBin)))).of_enc_eq fun _ ↦ congrArg encNat rfl
  have hpick : ComputableInPolyTime
      (fun p : (List Job × List ℤ) × List ℤ ↦
        decide (unboundedThroughputList p.1.1 p.1.2 < unboundedThroughputList p.1.1 p.2))
      encQ encBool :=
    ComputableInPolyTime.binary_lt' hleft hright
  have hres := computableInPolyTime_foldl_choose
    (pick := fun (jobs : List Job) (best cur : List ℤ) ↦
      decide (unboundedThroughputList jobs best < unboundedThroughputList jobs cur))
    hjobs hreg hlarge hpick
  refine hres.of_enc_eq fun x ↦ congrArg (encList encIntBin) ?_
  unfold unboundedApproxAlg
  simp only [decide_eq_true_eq]

end Papers.arxiv_2608_29418
