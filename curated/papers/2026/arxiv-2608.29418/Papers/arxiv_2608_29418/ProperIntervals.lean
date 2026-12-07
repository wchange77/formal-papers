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

public import Papers.arxiv_2608_29418.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Section 3: Canonical Structure of Proper-Interval Schedules

Formalizes the structural definitions and lemmas for weighted-throughput active-time scheduling on
proper intervals from `arXiv:2608.29418`, Section 3 (`def:proper_inversion_pair`,
`lem:proper_exchange`, `lem:proper_canonical_monotonicity`, `lem:proper_few_splits`,
`lem:proper_consecutive_fully_scheduled`).

## Main definitions

* `IsProperOrder`: jobs ordered so `i < j` implies `r_i ≤ r_j` and `d_i ≤ d_j`.
* `IsProperFamily`: no job window strictly contains another.
* `IsInversionPair` (`def:proper_inversion_pair`): `(i, j)` with `i < j` and `t < t'` such that
  `j ∈ A(t) \ A(t')` and `i ∈ A(t') \ A(t)`.
* `IsCanonical`: a schedule with no inversion pairs.
* `IsSplitAt`, `splitJobs`: jobs processed both at or before boundary `h` and strictly after `h`.
* `liveJobs`: jobs with `r_j ≤ h < d_j`.

## Main results

* `exists_perm_isProperOrder`: every proper interval family with nonempty windows can be permuted
  into proper order `IsProperOrder`.
* `exists_canonical_schedule_eq`, `exists_optimal_canonical_schedule` (Lemma 5 /
  `lem:proper_exchange`): every feasible schedule on proper intervals transforms into a canonical
  schedule with the same active slots and completed jobs.
* `canonical_monotonicity` (Lemma 6 / `lem:proper_canonical_monotonicity`): in a canonical
  schedule, if `i < j`, `j ∈ A(t)`, and `i ∉ A(t)`, then for all `t' > t`, `i ∈ A(t') → j ∈ A(t')`.
* `card_splitJobs_le` (Lemma 7 / `lem:proper_few_splits`): in every canonical schedule, at most
  `2m - 1` jobs are split across any boundary `h`.
* `exists_cut_index_nonSplit` (Lemma 8 / `lem:proper_consecutive_fully_scheduled`): accepted
  non-split live jobs at boundary `h` are separated by a single index cut `c`.
-/

public section

namespace Papers.arxiv_2608_29418

open Finset

/-! ### Proper interval ordering -/

/-- Jobs are in *proper order* when `i < j` implies `r_i ≤ r_j` and `d_i ≤ d_j`. -/
def IsProperOrder (jobs : List Job) : Prop :=
  ∀ i j : Fin jobs.length, i < j →
    (jobs[i]).release ≤ (jobs[j]).release ∧ (jobs[i]).deadline ≤ (jobs[j]).deadline

/-- Characterization of `IsProperOrder`. -/
theorem isProperOrder_iff {jobs : List Job} :
    IsProperOrder jobs ↔
      ∀ i j : Fin jobs.length, i < j →
        (jobs[i]).release ≤ (jobs[j]).release ∧ (jobs[i]).deadline ≤ (jobs[j]).deadline :=
  Iff.rfl

/-- A family of job windows is *proper* when no window strictly contains another. -/
def IsProperFamily (jobs : List Job) : Prop :=
  ∀ i j : Fin jobs.length, ¬ ((jobs[i]).window ⊂ (jobs[j]).window)

/-- Characterization of `IsProperFamily`. -/
theorem isProperFamily_iff {jobs : List Job} :
    IsProperFamily jobs ↔ ∀ i j : Fin jobs.length, ¬ ((jobs[i]).window ⊂ (jobs[j]).window) :=
  Iff.rfl

/-- Comparator sorting jobs lexicographically by `(release, deadline)`. -/
def properLe (a b : Job) : Bool :=
  decide (a.release < b.release ∨ (a.release = b.release ∧ a.deadline ≤ b.deadline))

/-- Characterization of `properLe`. -/
theorem properLe_eq_true_iff (a b : Job) :
    properLe a b = true ↔
      a.release < b.release ∨ (a.release = b.release ∧ a.deadline ≤ b.deadline) := by
  simp [properLe]

/-- Sorting a proper family of nonempty-window jobs by `(release, deadline)` yields a permutation
in `IsProperOrder`. -/
theorem exists_perm_isProperOrder {jobs : List Job}
    (hnonempty : ∀ j ∈ jobs, j.release ≤ j.deadline)
    (hproper : IsProperFamily jobs) :
    ∃ jobs' : List Job, List.Perm jobs' jobs ∧ IsProperOrder jobs' := by
  let jobs' := jobs.mergeSort properLe
  have hperm : jobs'.Perm jobs := List.mergeSort_perm jobs properLe
  refine ⟨jobs', hperm, ?_⟩
  have htotal : ∀ a b : Job, (properLe a b || properLe b a) = true := by
    intro a b
    simp only [properLe, Bool.or_eq_true, decide_eq_true_eq]
    omega
  have htrans : ∀ a b c : Job, properLe a b = true → properLe b c = true → properLe a c = true := by
    intro a b c hab hbc
    simp only [properLe, decide_eq_true_eq] at hab hbc ⊢
    omega
  have hpair : jobs'.Pairwise (fun a b ↦ properLe a b = true) :=
    List.pairwise_mergeSort htrans htotal jobs
  intro i j hij
  have hle : properLe jobs'[i] jobs'[j] = true :=
    List.pairwise_iff_getElem.mp hpair i.val j.val i.isLt j.isLt hij
  simp only [properLe, decide_eq_true_eq] at hle
  rcases hle with hrlt | ⟨hreq, hdle⟩
  · refine ⟨hrlt.le, ?_⟩
    by_contra hdgt
    push Not at hdgt
    have hi_mem : jobs'[i] ∈ jobs := hperm.subset (List.getElem_mem i.isLt)
    have hj_mem : jobs'[j] ∈ jobs := hperm.subset (List.getElem_mem j.isLt)
    obtain ⟨i₀, hi₀lt, hi₀⟩ := List.mem_iff_getElem.mp hi_mem
    obtain ⟨j₀, hj₀lt, hj₀⟩ := List.mem_iff_getElem.mp hj_mem
    have hss : (jobs[j₀]'hj₀lt).window ⊂ (jobs[i₀]'hi₀lt).window := by
      rw [hi₀, hj₀, Finset.ssubset_iff_subset_ne]
      refine ⟨fun t ht ↦ ?_, fun hEq ↦ ?_⟩
      · rw [Job.mem_window] at ht ⊢; omega
      · have hrel_in : jobs'[i].release ∈ jobs'[i].window := by
          rw [Job.mem_window]; exact ⟨le_rfl, hnonempty _ hi_mem⟩
        rw [← hEq, Job.mem_window] at hrel_in
        omega
    exact hproper ⟨j₀, hj₀lt⟩ ⟨i₀, hi₀lt⟩ hss
  · exact ⟨hreq.le, hdle⟩

/-! ### Definition 1 (`def:proper_inversion_pair`) and Lemma 5 (`lem:proper_exchange`) -/

/-- **Definition 1 (`def:proper_inversion_pair`)**: For jobs `i < j`, the pair `(i, j)` is an
inversion pair in schedule `S` if there exist slots `t < t'` with `j ∈ A(t)`, `i ∉ A(t)`,
`i ∈ A(t')`, and `j ∉ A(t')`. -/
def IsInversionPair {n : ℕ} (S : Schedule n) (i j : Fin n) : Prop :=
  i < j ∧ ∃ t t' : ℤ, t < t' ∧
    j ∈ S.slotJobs t ∧ i ∉ S.slotJobs t ∧
    i ∈ S.slotJobs t' ∧ j ∉ S.slotJobs t'

/-- A schedule is *canonical* when it contains no inversion pairs. -/
def IsCanonical {n : ℕ} (S : Schedule n) : Prop :=
  ∀ i j : Fin n, ¬IsInversionPair S i j

/-- Swapping the unit of job `j` at slot `t` with the unit of job `i` at slot `t'`. -/
private def swapUnits {n : ℕ} (S : Schedule n) (i j : Fin n) (t t' : ℤ) : Schedule n :=
  ⟨fun k ↦
    if k = i then insert t ((S.slots i).erase t')
    else if k = j then insert t' ((S.slots j).erase t)
    else S.slots k⟩

private lemma swapUnits_spec {jobs : List Job} {K m : ℕ}
    (hprop : IsProperOrder jobs) {S : Schedule jobs.length} (hS : S.IsFeasible jobs K m)
    {i j : Fin jobs.length} {t t' : ℤ} (hij : i < j) (htt' : t < t')
    (hjt : j ∈ S.slotJobs t) (hit : i ∉ S.slotJobs t)
    (hit' : i ∈ S.slotJobs t') (hjt' : j ∉ S.slotJobs t') :
    let S' := swapUnits S i j t t'
    S'.IsFeasible jobs K m ∧
    S'.activeSlots = S.activeSlots ∧
    (∀ k, (S'.slots k).card = (S.slots k).card) ∧
    S'.completed jobs = S.completed jobs ∧
    S'.throughput jobs = S.throughput jobs := by
  classical
  have hne_ij : i ≠ j := ne_of_lt hij
  have hne_tt' : t ≠ t' := ne_of_lt htt'
  have hjt_s : t ∈ S.slots j := Schedule.mem_slotJobs.mp hjt
  have hit_s : t ∉ S.slots i := fun h ↦ hit (Schedule.mem_slotJobs.mpr h)
  have hit'_s : t' ∈ S.slots i := Schedule.mem_slotJobs.mp hit'
  have hjt'_s : t' ∉ S.slots j := fun h ↦ hjt' (Schedule.mem_slotJobs.mpr h)
  have hord := hprop i j hij
  have ht_Wj : t ∈ (jobs[j]).window := hS.in_window j hjt_s
  have ht'_Wi : t' ∈ (jobs[i]).window := hS.in_window i hit'_s
  rw [Job.mem_window] at ht_Wj ht'_Wi
  have ht_Wi : t ∈ (jobs[i]).window :=
    Job.mem_window.mpr ⟨hord.1.trans ht_Wj.1, htt'.le.trans ht'_Wi.2⟩
  have ht'_Wj : t' ∈ (jobs[j]).window :=
    Job.mem_window.mpr ⟨ht_Wj.1.trans htt'.le, ht'_Wi.2.trans hord.2⟩
  set S' := swapUnits S i j t t'
  have hwin : ∀ k, S'.slots k ⊆ (jobs[k]).window := by
    intro k s hs
    simp only [S', swapUnits] at hs
    split_ifs at hs with hki hkj
    · subst hki
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact ht_Wi
      · exact hS.in_window k (Finset.mem_of_mem_erase hs')
    · subst hkj
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact ht'_Wj
      · exact hS.in_window k (Finset.mem_of_mem_erase hs')
    · exact hS.in_window k hs
  have hslotJobs : ∀ s : ℤ,
      S'.slotJobs s =
        if s = t then insert i ((S.slotJobs t).erase j)
        else if s = t' then insert j ((S.slotJobs t').erase i)
        else S.slotJobs s := by
    intro s
    ext k
    simp only [Schedule.mem_slotJobs, S', swapUnits]
    split_ifs with hst hki hkj hst' hki' hkj' hki'' hkj'' <;> simp_all
  have hcap : ∀ s : ℤ, (S'.slotJobs s).card ≤ m := by
    intro s
    rw [hslotJobs s]
    split_ifs with hst hst'
    · subst hst
      have h1 : i ∉ (S.slotJobs s).erase j := fun h ↦ hit (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem h1, Finset.card_erase_of_mem hjt]
      have hpos : 1 ≤ (S.slotJobs s).card := Finset.card_pos.mpr ⟨j, hjt⟩
      have := hS.card_slotJobs_le s
      omega
    · subst hst'
      have h1 : j ∉ (S.slotJobs s).erase i := fun h ↦ hjt' (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem h1, Finset.card_erase_of_mem hit']
      have hpos : 1 ≤ (S.slotJobs s).card := Finset.card_pos.mpr ⟨i, hit'⟩
      have := hS.card_slotJobs_le s
      omega
    · exact hS.card_slotJobs_le s
  have hact : S'.activeSlots = S.activeSlots := by
    ext s
    rw [Schedule.mem_activeSlots, Schedule.mem_activeSlots, hslotJobs s]
    split_ifs with hst hst'
    · subst hst
      exact ⟨fun _ ↦ ⟨j, hjt⟩, fun _ ↦ ⟨i, Finset.mem_insert_self _ _⟩⟩
    · subst hst'
      exact ⟨fun _ ↦ ⟨i, hit'⟩, fun _ ↦ ⟨j, Finset.mem_insert_self _ _⟩⟩
    · rfl
  have hcard : ∀ k, (S'.slots k).card = (S.slots k).card := by
    intro k
    simp only [S', swapUnits]
    split_ifs with hki hkj
    · subst hki
      have h1 : t ∉ (S.slots k).erase t' := fun h ↦ hit_s (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem h1, Finset.card_erase_of_mem hit'_s]
      have hpos : 1 ≤ (S.slots k).card := Finset.card_pos.mpr ⟨t', hit'_s⟩
      omega
    · subst hkj
      have h1 : t' ∉ (S.slots k).erase t := fun h ↦ hjt'_s (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem h1, Finset.card_erase_of_mem hjt_s]
      have hpos : 1 ≤ (S.slots k).card := Finset.card_pos.mpr ⟨t, hjt_s⟩
      omega
    · rfl
  have hcomp : S'.completed jobs = S.completed jobs := by
    ext k; simp [Schedule.mem_completed, hcard k]
  exact ⟨⟨hwin, hcap, hact ▸ hS.card_activeSlots_le⟩, hact, hcard, hcomp,
    Schedule.throughput_congr hcomp⟩

/-- Potential function `Φ(S) = ∑_k k * ∑_{t ∈ S.slots k} (M - t).toNat` strictly decreasing
under every inversion swap. -/
private def inversionPotential {n : ℕ} (M : ℤ) (S : Schedule n) : ℕ :=
  ∑ k : Fin n, k.val * ∑ s ∈ S.slots k, (M - s).toNat

private lemma inversionPotential_swapUnits_lt {n : ℕ} (M : ℤ) (S : Schedule n)
    {i j : Fin n} {t t' : ℤ} (hij : i < j) (htt' : t < t') (ht'M : t' ≤ M)
    (hjt : j ∈ S.slotJobs t) (hit : i ∉ S.slotJobs t)
    (hit' : i ∈ S.slotJobs t') (hjt' : j ∉ S.slotJobs t') :
    inversionPotential M (swapUnits S i j t t') < inversionPotential M S := by
  classical
  have hne_ij : i ≠ j := ne_of_lt hij
  have hjt_s : t ∈ S.slots j := Schedule.mem_slotJobs.mp hjt
  have hit_s : t ∉ S.slots i := fun h ↦ hit (Schedule.mem_slotJobs.mpr h)
  have hit'_s : t' ∈ S.slots i := Schedule.mem_slotJobs.mp hit'
  have hjt'_s : t' ∉ S.slots j := fun h ↦ hjt' (Schedule.mem_slotJobs.mpr h)
  let f : ℤ → ℕ := fun s ↦ (M - s).toNat
  have hdiff : f t' < f t := by dsimp [f]; omega
  set S' := swapUnits S i j t t'
  have hi_sum : ∑ s ∈ S'.slots i, f s + f t' = ∑ s ∈ S.slots i, f s + f t := by
    have hslot : S'.slots i = insert t ((S.slots i).erase t') := by simp [S', swapUnits]
    have hnot : t ∉ (S.slots i).erase t' := fun h ↦ hit_s (Finset.mem_of_mem_erase h)
    rw [hslot, Finset.sum_insert hnot]
    have her := Finset.add_sum_erase (S.slots i) f hit'_s
    omega
  have hj_sum : ∑ s ∈ S'.slots j, f s + f t = ∑ s ∈ S.slots j, f s + f t' := by
    have hslot : S'.slots j = insert t' ((S.slots j).erase t) := by
      simp [S', swapUnits, hne_ij.symm]
    have hnot : t' ∉ (S.slots j).erase t := fun h ↦ hjt'_s (Finset.mem_of_mem_erase h)
    rw [hslot, Finset.sum_insert hnot]
    have her := Finset.add_sum_erase (S.slots j) f hjt_s
    omega
  have hother : ∀ k : Fin n, k ≠ i → k ≠ j → S'.slots k = S.slots k := by
    intro k hki hkj; simp [S', swapUnits, hki, hkj]
  -- Split both sums into `{i, j}` and the complement.
  let P : Finset (Fin n) := {i, j}
  have hsplit : ∀ T : Schedule n,
      inversionPotential M T =
        i.val * ∑ s ∈ T.slots i, f s + j.val * ∑ s ∈ T.slots j, f s +
        ∑ k ∈ Pᶜ, k.val * ∑ s ∈ T.slots k, f s := by
    intro T
    unfold inversionPotential
    rw [← Finset.sum_add_sum_compl P]
    congr 1
    simp [P, Finset.sum_pair hne_ij, f]
  rw [hsplit S', hsplit S]
  have hcompl_eq :
      ∑ k ∈ Pᶜ, k.val * ∑ s ∈ S'.slots k, f s = ∑ k ∈ Pᶜ, k.val * ∑ s ∈ S.slots k, f s := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_compl, P, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [hother k hk.1 hk.2]
  rw [hcompl_eq]
  have hij_val : i.val < j.val := hij
  nlinarith

/-- **Lemma 5 (`lem:proper_exchange`)**: Every feasible schedule on proper intervals can be
transformed, without activating additional time slots and without changing the completed jobs (or
per-job processing counts), into a canonical schedule (no inversion pairs). -/
theorem exists_canonical_schedule_eq {jobs : List Job} {K m : ℕ}
    (hprop : IsProperOrder jobs) {S : Schedule jobs.length} (hS : S.IsFeasible jobs K m) :
    ∃ S' : Schedule jobs.length,
      S'.IsFeasible jobs K m ∧
      IsCanonical S' ∧
      S'.activeSlots = S.activeSlots ∧
      (∀ k, (S'.slots k).card = (S.slots k).card) ∧
      S'.completed jobs = S.completed jobs ∧
      S'.throughput jobs = S.throughput jobs := by
  classical
  by_cases hact : S.activeSlots.Nonempty
  · set M : ℤ := S.activeSlots.max' hact
    -- Strong induction on `inversionPotential M T` among schedules with the same `activeSlots`.
    suffices h : ∀ p : ℕ, ∀ T : Schedule jobs.length,
        inversionPotential M T = p →
        T.IsFeasible jobs K m →
        T.activeSlots = S.activeSlots →
        ∃ S' : Schedule jobs.length,
          S'.IsFeasible jobs K m ∧
          IsCanonical S' ∧
          S'.activeSlots = S.activeSlots ∧
          (∀ k, (S'.slots k).card = (T.slots k).card) ∧
          S'.completed jobs = T.completed jobs ∧
          S'.throughput jobs = T.throughput jobs by
      exact h (inversionPotential M S) S rfl hS rfl
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro T hp hT hTact
      by_cases hcan : IsCanonical T
      · exact ⟨T, hT, hcan, hTact, fun _ ↦ rfl, rfl, rfl⟩
      · unfold IsCanonical at hcan
        push Not at hcan
        obtain ⟨i, j, hij, t, t', htt', hjt, hit, hit', hjt'⟩ := hcan
        have ht'M : t' ≤ M := by
          have ht'Act : t' ∈ T.activeSlots := Schedule.mem_activeSlots.mpr ⟨i, hit'⟩
          rw [hTact] at ht'Act
          exact Finset.le_max' S.activeSlots t' ht'Act
        obtain ⟨hT'feas, hT'act, hT'card, hT'comp, hT'thr⟩ :=
          swapUnits_spec hprop hT hij htt' hjt hit hit' hjt'
        have hlt : inversionPotential M (swapUnits T i j t t') < p :=
          hp ▸ inversionPotential_swapUnits_lt M T hij htt' ht'M hjt hit hit' hjt'
        obtain ⟨S', hS'feas, hS'can, hS'act, hS'card, hS'comp, hS'thr⟩ :=
          ih _ hlt (swapUnits T i j t t') rfl hT'feas (hT'act.trans hTact)
        exact ⟨S', hS'feas, hS'can, hS'act, fun k ↦ (hS'card k).trans (hT'card k),
          hS'comp.trans hT'comp, hS'thr.trans hT'thr⟩
  · have hemp : S.activeSlots = ∅ := Finset.not_nonempty_iff_eq_empty.mp hact
    refine ⟨S, hS, ?_, rfl, fun _ ↦ rfl, rfl, rfl⟩
    rintro i j ⟨_, t, _, _, hjt, _⟩
    have : t ∈ S.activeSlots := Schedule.mem_activeSlots.mpr ⟨j, hjt⟩
    simp [hemp] at this

/-- Every proper-interval instance has a normalized optimal canonical schedule. -/
theorem exists_optimal_canonical_schedule {jobs : List Job} {K m : ℕ}
    (hprop : IsProperOrder jobs) :
    ∃ S : Schedule jobs.length,
      S.IsFeasible jobs K m ∧
      S.IsNormalized jobs ∧
      IsCanonical S ∧
      S.throughput jobs = optThroughput jobs K m := by
  obtain ⟨S₀, hS₀feas, hS₀opt⟩ := exists_optimal_schedule jobs K m
  obtain ⟨S₁, hS₁feas, hS₁norm, _, _, hS₁thr⟩ :=
    Schedule.exists_normalized_of_isFeasible hS₀feas
  obtain ⟨S₂, hS₂feas, hS₂can, _, hS₂card, hS₂comp, hS₂thr⟩ :=
    exists_canonical_schedule_eq hprop hS₁feas
  refine ⟨S₂, hS₂feas, Schedule.isNormalized_iff.mpr fun k ↦ ?_, hS₂can,
    hS₂thr.trans (hS₁thr.trans hS₀opt)⟩
  have hk := Schedule.isNormalized_iff.mp hS₁norm k
  rw [hS₂comp]
  split_ifs with hcomp
  · simp only [hcomp, ↓reduceIte] at hk
    rw [hS₂card k, hk]
  · simp only [hcomp, ↓reduceIte] at hk
    have h0 : (S₂.slots k).card = 0 := by rw [hS₂card k, hk]; simp
    exact Finset.card_eq_zero.mp h0

/-! ### Lemma 6 (`lem:proper_canonical_monotonicity`) -/

/-- **Lemma 6 (`lem:proper_canonical_monotonicity`)**: In a canonical schedule, for `i < j`, if
`j ∈ A(t)` and `i ∉ A(t)` for some slot `t`, then for every later slot `t' > t`, `i ∈ A(t')`
implies `j ∈ A(t')`. -/
theorem canonical_monotonicity {n : ℕ} {S : Schedule n} (hcan : IsCanonical S)
    {i j : Fin n} (hij : i < j) {t t' : ℤ} (htt' : t < t')
    (hjt : j ∈ S.slotJobs t) (hit : i ∉ S.slotJobs t) (hit' : i ∈ S.slotJobs t') :
    j ∈ S.slotJobs t' := by
  by_contra hjt'
  exact hcan i j ⟨hij, t, t', htt', hjt, hit, hit', hjt'⟩

/-! ### Lemma 7 (`lem:proper_few_splits`) -/

/-- A job `j` is *split* at boundary `h` if it is processed both at some slot `≤ h` and at some
slot `> h` (i.e. `≥ h + 1`). -/
def IsSplitAt {n : ℕ} (S : Schedule n) (h : ℤ) (j : Fin n) : Prop :=
  (∃ τ : ℤ, τ ≤ h ∧ j ∈ S.slotJobs τ) ∧ (∃ t : ℤ, h < t ∧ j ∈ S.slotJobs t)

/-- Characterization of `IsSplitAt`. -/
theorem isSplitAt_iff {n : ℕ} {S : Schedule n} {h : ℤ} {j : Fin n} :
    IsSplitAt S h j ↔
      (∃ τ : ℤ, τ ≤ h ∧ j ∈ S.slotJobs τ) ∧ (∃ t : ℤ, h < t ∧ j ∈ S.slotJobs t) :=
  Iff.rfl

/-- The finite set of jobs split across boundary `h`. -/
noncomputable def splitJobs {n : ℕ} (S : Schedule n) (h : ℤ) : Finset (Fin n) :=
  by classical exact Finset.univ.filter (IsSplitAt S h)

/-- Membership in `splitJobs`. -/
theorem mem_splitJobs {n : ℕ} {S : Schedule n} {h : ℤ} {j : Fin n} :
    j ∈ splitJobs S h ↔ IsSplitAt S h j := by
  classical
  simp [splitJobs]

/-- **Lemma 7 (`lem:proper_few_splits`)**: In every canonical schedule with capacity `m`, at most
`2m - 1` jobs are split at any boundary `h`. -/
theorem card_splitJobs_le {n m : ℕ} {S : Schedule n} (hcan : IsCanonical S)
    (hcap : ∀ t : ℤ, (S.slotJobs t).card ≤ m) (h : ℤ) :
    (splitJobs S h).card ≤ 2 * m - 1 := by
  classical
  by_cases hm : m = 0
  · subst hm
    have hemp : splitJobs S h = ∅ := by
      ext j
      simp only [mem_splitJobs, IsSplitAt, Finset.notMem_empty, iff_false, not_and, not_exists]
      intro ⟨τ, _, hjτ⟩ _ _ _
      have h0 : (S.slotJobs τ).card = 0 := Nat.eq_zero_of_le_zero (hcap τ)
      have hpos : 0 < (S.slotJobs τ).card := Finset.card_pos.mpr ⟨j, hjτ⟩
      omega
    simp [hemp]
  · have hm1 : 1 ≤ m := by omega
    by_contra hgt
    push Not at hgt
    set q := (splitJobs S h).card
    have hq : 2 * m ≤ q := by omega
    -- Enumerate split jobs in strictly increasing order `s : Fin q ↪o Fin n`.
    let s : Fin q ↪o Fin n := (splitJobs S h).orderEmbOfFin rfl
    have hs_mem : ∀ k : Fin q, IsSplitAt S h (s k) := fun k ↦
      mem_splitJobs.mp (Finset.orderEmbOfFin_mem (splitJobs S h) rfl k)
    -- Crossing rule: for `τ ≤ h < t` and `a < b`,
    -- `s a ∈ A(t) \ A(τ)` and `s b ∈ A(τ)` implies `s b ∈ A(t)`.
    have hcross : ∀ (τ t : ℤ) (a b : Fin q),
        τ ≤ h → h < t → a < b →
        s a ∈ S.slotJobs t → s a ∉ S.slotJobs τ → s b ∈ S.slotJobs τ →
        s b ∈ S.slotJobs t := by
      intro τ t a b hτ ht hab hsa_t hsa_τ hsb_τ
      exact canonical_monotonicity hcan (s.strictMono hab) (lt_of_le_of_lt hτ ht)
        hsb_τ hsa_τ hsa_t
    -- Prefix set `{s 0, ..., s (r - 1)}` for `r ≤ q`.
    let pref : ℕ → Finset (Fin n) := fun r ↦
      (Finset.univ.filter fun k : Fin q ↦ k.val < r).image s
    have hpref_card_inter : ∀ (t : ℤ) (r : ℕ),
        (S.slotJobs t ∩ pref r).card =
          (Finset.univ.filter fun k : Fin q ↦ k.val < r ∧ s k ∈ S.slotJobs t).card := by
      intro t r
      have hEq : S.slotJobs t ∩ pref r =
          (Finset.univ.filter fun k : Fin q ↦ k.val < r ∧ s k ∈ S.slotJobs t).image s := by
        ext x
        simp only [Finset.mem_inter, pref, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨hx, k, hk, rfl⟩; exact ⟨k, ⟨hk, hx⟩, rfl⟩
        · rintro ⟨k, ⟨hk, hx⟩, rfl⟩; exact ⟨hx, k, hk, rfl⟩
      rw [hEq, Finset.card_image_of_injective _ s.injective]
    -- Strong induction for `1 ≤ i ≤ m`: `∃ t > h`, `s (m + i - 1) ∈ A(t)` and
    -- `|A(t) ∩ {s 0, ..., s (m + i - 1)}| ≥ i + 1`.
    have hind : ∀ i : ℕ, (hi1 : 1 ≤ i) → (him : i ≤ m) →
        ∃ t : ℤ, h < t ∧
          s ⟨m + i - 1, by omega⟩ ∈ S.slotJobs t ∧
          i + 1 ≤ (S.slotJobs t ∩ pref (m + i)).card := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi1 him
        let yIdx : Fin q := ⟨m + i - 1, by omega⟩
        obtain ⟨⟨τ, hτ, hyτ⟩, _⟩ := hs_mem yIdx
        -- Check whether all of `s m, ..., s (m + i - 1)` belong to `S.slotJobs τ`.
        by_cases hall : ∀ j : ℕ, (hj1 : 1 ≤ j) → (hji : j ≤ i) →
            s ⟨m + j - 1, by omega⟩ ∈ S.slotJobs τ
        · -- Subcase 1: `s m, ..., s (m + i - 1)` are all in `A(τ)`.
          -- Since `|A(τ)| ≤ m` and `s m ∈ A(τ)`, some `s a` with `a < m` is missing from `A(τ)`.
          have hex_missing : ∃ a : Fin q, a.val < m ∧ s a ∉ S.slotJobs τ := by
            by_contra hall_low
            push Not at hall_low
            have hsub : insert (s ⟨m, by omega⟩) (pref m) ⊆ S.slotJobs τ := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hall 1 le_rfl hi1
              · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx'
                exact hall_low a (Finset.mem_filter.mp ha).2
            have hnotmem : s ⟨m, by omega⟩ ∉ pref m := by
              intro hmem
              obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hmem
              have hval : a.val = m := congrArg Fin.val (s.injective heq)
              have hal : a.val < m := (Finset.mem_filter.mp ha).2
              omega
            have hprefm_card : (pref m).card = m := by
              rw [Finset.card_image_of_injective _ s.injective]
              have hbij : (Finset.univ.filter fun k : Fin q ↦ k.val < m) =
                  (Finset.univ : Finset (Fin m)).image (fun r : Fin m ↦ ⟨r.val, by omega⟩) := by
                ext k
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                constructor
                · intro hk; exact ⟨⟨k.val, hk⟩, rfl⟩
                · rintro ⟨r, rfl⟩; exact r.isLt
              rw [hbij, Finset.card_image_of_injective]
              · simp
              · intro r₁ r₂ heq
                exact Fin.ext (by simpa using congrArg Fin.val heq)
            have hle := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hnotmem, hprefm_card] at hle
            have hcapτ := hcap τ
            omega
          obtain ⟨a, ha_lt, ha_notτ⟩ := hex_missing
          obtain ⟨_, ⟨t, ht, ha_t⟩⟩ := hs_mem a
          -- By crossing rule, every `s (m + j - 1)` for `1 ≤ j ≤ i` lies in `S.slotJobs t`.
          have hhi_t : ∀ j : ℕ, (hj1 : 1 ≤ j) → (hji : j ≤ i) →
              s ⟨m + j - 1, by omega⟩ ∈ S.slotJobs t := by
            intro j hj1 hji
            exact hcross τ t a ⟨m + j - 1, by omega⟩ hτ ht
              (by change a.val < m + j - 1; omega) ha_t ha_notτ (hall j hj1 hji)
          refine ⟨t, ht, hhi_t i hi1 le_rfl, ?_⟩
          rw [hpref_card_inter]
          let topSet : Finset (Fin q) :=
            (Finset.univ : Finset (Fin i)).image fun r ↦ ⟨m + r.val, by omega⟩
          have hsub : insert a topSet ⊆
              Finset.univ.filter fun k : Fin q ↦ k.val < m + i ∧ s k ∈ S.slotJobs t := by
            intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases Finset.mem_insert.mp hk with rfl | hk'
            · exact ⟨by omega, ha_t⟩
            · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hk'
              refine ⟨by change m + r.val < m + i; omega, ?_⟩
              have := hhi_t (r.val + 1) (by omega) (by omega)
              simpa [Nat.add_sub_cancel] using this
          have ha_not_top : a ∉ topSet := by
            intro hmem
            obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
            have : a.val = m + r.val := congrArg Fin.val hr.symm
            omega
          have htop_card : topSet.card = i := by
            rw [Finset.card_image_of_injective]
            · simp
            · intro r₁ r₂ heq
              exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem ha_not_top, htop_card] at hle
          omega
        · -- Subcase 2: some `j ∈ {1, ..., i - 1}` has `s (m + j - 1) ∉ A(τ)`.
          push Not at hall
          let missing : Finset ℕ :=
            (Finset.Icc 1 i).filter fun j ↦
              ∃ hlt : m + j - 1 < q, s ⟨m + j - 1, hlt⟩ ∉ S.slotJobs τ
          have hmiss_ne : missing.Nonempty := by
            obtain ⟨j₀, hj₀1, hj₀i, hj₀not⟩ := hall
            exact ⟨j₀, Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨hj₀1, hj₀i⟩, ⟨by omega, hj₀not⟩⟩⟩
          set j := missing.max' hmiss_ne
          have hj_mem := Finset.mem_filter.mp (Finset.max'_mem missing hmiss_ne)
          have hj_bounds := Finset.mem_Icc.mp hj_mem.1
          obtain ⟨hjlt, hj_notτ⟩ := hj_mem.2
          have hj_lt_i : j < i := by
            by_contra hge
            have hjeq : j = i := by omega
            have hidx : (⟨m + j - 1, hjlt⟩ : Fin q) = yIdx := Fin.ext (by simp [yIdx, hjeq])
            rw [hidx] at hj_notτ
            exact hj_notτ hyτ
          -- By maximality of `j`, every `k ∈ {j + 1, ..., i}` has `s (m + k - 1) ∈ A(τ)`.
          have habove_τ : ∀ k : ℕ, (hjk : j < k) → (hki : k ≤ i) →
              s ⟨m + k - 1, by omega⟩ ∈ S.slotJobs τ := by
            intro k hjk hki
            by_contra hnot
            have hk_miss : k ∈ missing :=
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hki⟩, ⟨by omega, hnot⟩⟩
            have := Finset.le_max' missing k hk_miss
            omega
          -- Apply strong IH at `j < i`.
          obtain ⟨tj, htj, hj_tj, hj_card⟩ := ih j hj_lt_i hj_bounds.1 (by omega)
          have habove_tj : ∀ k : ℕ, (hjk : j < k) → (hki : k ≤ i) →
              s ⟨m + k - 1, by omega⟩ ∈ S.slotJobs tj := by
            intro k hjk hki
            exact hcross τ tj ⟨m + j - 1, by omega⟩ ⟨m + k - 1, by omega⟩ hτ htj
              (by change m + j - 1 < m + k - 1; omega) hj_tj hj_notτ (habove_τ k hjk hki)
          refine ⟨tj, htj, habove_tj i hj_lt_i le_rfl, ?_⟩
          rw [hpref_card_inter] at hj_card ⊢
          let lowSet := Finset.univ.filter fun k : Fin q ↦ k.val < m + j ∧ s k ∈ S.slotJobs tj
          let hiSet : Finset (Fin q) :=
            (Finset.univ : Finset (Fin (i - j))).image fun r ↦ ⟨m + j + r.val, by omega⟩
          have hdisj : Disjoint lowSet hiSet := by
            rw [Finset.disjoint_left]
            intro k hk1 hk2
            have h1 := (Finset.mem_filter.mp hk1).2.1
            obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hk2
            have : k.val = m + j + r.val := congrArg Fin.val hr.symm
            omega
          have hsub : lowSet ∪ hiSet ⊆
              Finset.univ.filter fun k : Fin q ↦ k.val < m + i ∧ s k ∈ S.slotJobs tj := by
            intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases Finset.mem_union.mp hk with hk1 | hk2
            · have h1 := (Finset.mem_filter.mp hk1).2
              exact ⟨by omega, h1.2⟩
            · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hk2
              refine ⟨by change m + j + r.val < m + i; omega, ?_⟩
              have h := habove_tj (j + r.val + 1) (by omega) (by omega)
              have hidx :
                  (⟨m + (j + r.val + 1) - 1, by omega⟩ : Fin q) = ⟨m + j + r.val, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              exact hidx ▸ h
          have hhi_card : hiSet.card = i - j := by
            rw [Finset.card_image_of_injective]
            · simp
            · intro r₁ r₂ heq
              exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
          have hlow_card : j + 1 ≤ lowSet.card := hj_card
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj, hhi_card] at hle
          omega
    -- Taking `i = m` gives a post-boundary slot with at least `m + 1` jobs,
    -- contradicting capacity `m`.
    obtain ⟨tm, _, _, hcard_tm⟩ := hind m hm1 le_rfl
    have hle_cap : (S.slotJobs tm ∩ pref (m + m)).card ≤ m :=
      (Finset.card_le_card Finset.inter_subset_left).trans (hcap tm)
    omega

/-! ### Lemma 8 (`lem:proper_consecutive_fully_scheduled`) and monotone cuts -/

/-- Live jobs across boundary `h`: `L_h = {j ∈ J : r_j ≤ h < d_j}`. -/
def liveJobs (jobs : List Job) (h : ℤ) : Finset (Fin jobs.length) :=
  Finset.univ.filter fun i ↦ (jobs[i]).release ≤ h ∧ h < (jobs[i]).deadline

/-- Membership in `liveJobs`. -/
@[simp]
theorem mem_liveJobs {jobs : List Job} {h : ℤ} {i : Fin jobs.length} :
    i ∈ liveJobs jobs h ↔ (jobs[i]).release ≤ h ∧ h < (jobs[i]).deadline := by
  simp [liveJobs]

/-- **Lemma 8 (`lem:proper_consecutive_fully_scheduled`)**: Fix a boundary `h` and a canonical
schedule `S` (with positive processing times so accepted jobs use at least one slot). Let
`S_h = splitJobs S h`, `L_h = liveJobs jobs h`, and `X_h = L_h \ S_h`. Then there exists a cut
index `c ≤ jobs.length` such that every accepted job `i ∈ X_h` scheduled entirely `≤ h` satisfies
`i.val < c` (equivalently `i.val + 1 ≤ c` in 1-based indexing), and every accepted job `i ∈ X_h`
scheduled entirely `> h` satisfies `c ≤ i.val` (equivalently `c < i.val + 1`). -/
theorem exists_cut_index_nonSplit {jobs : List Job} (hpos : ∀ j ∈ jobs, 0 < j.processingTime)
    {S : Schedule jobs.length} (hcan : IsCanonical S) (h : ℤ) :
    ∃ c : ℕ, c ≤ jobs.length ∧
      (∀ i ∈ liveJobs jobs h \ splitJobs S h,
        i ∈ S.completed jobs → (∀ t ∈ S.slots i, t ≤ h) → i.val < c) ∧
      (∀ i ∈ liveJobs jobs h \ splitJobs S h,
        i ∈ S.completed jobs → (∀ t ∈ S.slots i, h < t) → c ≤ i.val) := by
  classical
  -- Choose `c` as the maximum 1-based index of an accepted job scheduled entirely `≤ h` (or `0`).
  let leftJobs : Finset (Fin jobs.length) :=
    (S.completed jobs).filter fun i ↦ ∀ t ∈ S.slots i, t ≤ h
  let c : ℕ := if hne : leftJobs.Nonempty then (leftJobs.max' hne).val + 1 else 0
  refine ⟨c, ?_, ?_, ?_⟩
  · dsimp only [c]
    split_ifs with hne
    · exact (leftJobs.max' hne).isLt
    · exact Nat.zero_le _
  · intro i _ hi_comp hi_le
    have hi_left : i ∈ leftJobs := Finset.mem_filter.mpr ⟨hi_comp, hi_le⟩
    have hne : leftJobs.Nonempty := ⟨i, hi_left⟩
    dsimp only [c]
    simp only [hne, ↓reduceDIte]
    have hle : i ≤ leftJobs.max' hne := Finset.le_max' leftJobs i hi_left
    exact Nat.lt_succ_of_le hle
  · intro j _ hj_comp hj_gt
    dsimp only [c]
    split_ifs with hne
    · set i := leftJobs.max' hne
      have hi_mem := Finset.mem_filter.mp (Finset.max'_mem leftJobs hne)
      have hi_comp : i ∈ S.completed jobs := hi_mem.1
      have hi_le : ∀ t ∈ S.slots i, t ≤ h := hi_mem.2
      -- Both `i` and `j` have at least one slot since `p > 0`.
      have hi_ne : (S.slots i).Nonempty := Finset.card_pos.mp <| by
        have hp := hpos (jobs[i]) (List.getElem_mem i.isLt)
        have hc := Schedule.mem_completed.mp hi_comp
        omega
      have hj_ne : (S.slots j).Nonempty := Finset.card_pos.mp <| by
        have hp := hpos (jobs[j]) (List.getElem_mem j.isLt)
        have hc := Schedule.mem_completed.mp hj_comp
        omega
      obtain ⟨t, ht⟩ := hi_ne
      obtain ⟨t', ht'⟩ := hj_ne
      have htt' : t < t' := lt_of_le_of_lt (hi_le t ht) (hj_gt t' ht')
      have hj_nott : j ∉ S.slotJobs t := by
        intro hmem
        have := hj_gt t (Schedule.mem_slotJobs.mp hmem)
        have := hi_le t ht
        omega
      have hi_nott' : i ∉ S.slotJobs t' := by
        intro hmem
        have := hi_le t' (Schedule.mem_slotJobs.mp hmem)
        have := hj_gt t' ht'
        omega
      by_contra hlt
      push Not at hlt
      have hji : j < i := by
        change j.val < i.val
        by_contra hge
        have heq : j = i := Fin.ext (by omega)
        subst heq
        exact hi_nott' (Schedule.mem_slotJobs.mpr ht')
      exact hcan j i ⟨hji, t, t', htt', Schedule.mem_slotJobs.mpr ht, hj_nott,
        Schedule.mem_slotJobs.mpr ht', hi_nott'⟩
    · exact Nat.zero_le _

/-- Canonical monotone cut index at boundary `h`: the maximum 1-based index of an accepted job
scheduled entirely at or before `h` (or `0` if none). Used to verify Section 3 DP completeness. -/
noncomputable def canonicalCut (jobs : List Job) (S : Schedule jobs.length) (h : ℤ) : ℕ :=
  by
    classical
    exact
      let leftJobs := (S.completed jobs).filter fun i ↦ ∀ t ∈ S.slots i, t ≤ h
      if hne : leftJobs.Nonempty then (leftJobs.max' hne).val + 1 else 0

/-- `canonicalCut` is bounded by `jobs.length`. -/
theorem canonicalCut_le (jobs : List Job) (S : Schedule jobs.length) (h : ℤ) :
    canonicalCut jobs S h ≤ jobs.length := by
  classical
  unfold canonicalCut
  dsimp only
  split_ifs with hne
  · exact (Finset.max' _ hne).isLt
  · exact Nat.zero_le _

/-- `canonicalCut` is monotone nondecreasing in the boundary `h`. -/
theorem canonicalCut_mono (jobs : List Job) (S : Schedule jobs.length) {h₁ h₂ : ℤ}
    (hh : h₁ ≤ h₂) :
    canonicalCut jobs S h₁ ≤ canonicalCut jobs S h₂ := by
  classical
  unfold canonicalCut
  dsimp only
  split_ifs with hne1 hne2
  · have hsub : ((S.completed jobs).filter fun i ↦ ∀ t ∈ S.slots i, t ≤ h₁) ⊆
        ((S.completed jobs).filter fun i ↦ ∀ t ∈ S.slots i, t ≤ h₂) := by
      intro i hi
      simp only [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, fun t ht ↦ (hi.2 t ht).trans hh⟩
    have hm : Finset.max' _ hne1 ∈ (S.completed jobs).filter fun i ↦ ∀ t ∈ S.slots i, t ≤ h₂ :=
      hsub (Finset.max'_mem _ hne1)
    have hle := Finset.le_max' _ _ hm
    exact Nat.add_le_add_right hle 1
  · exfalso
    obtain ⟨i, hi⟩ := hne1
    simp only [Finset.mem_filter] at hi
    exact hne2 ⟨i, Finset.mem_filter.mpr ⟨hi.1, fun t ht ↦ (hi.2 t ht).trans hh⟩⟩
  · exact Nat.zero_le _
  · exact le_rfl

/-- Every completed job scheduled entirely `≤ h` lies on the closed side
(`i.val < canonicalCut`). -/
theorem lt_canonicalCut_of_le {jobs : List Job} {S : Schedule jobs.length} {h : ℤ}
    {i : Fin jobs.length} (hcomp : i ∈ S.completed jobs) (hle : ∀ t ∈ S.slots i, t ≤ h) :
    i.val < canonicalCut jobs S h := by
  classical
  unfold canonicalCut
  dsimp only
  have hi : i ∈ (S.completed jobs).filter fun k ↦ ∀ t ∈ S.slots k, t ≤ h :=
    Finset.mem_filter.mpr ⟨hcomp, hle⟩
  have hne : ((S.completed jobs).filter fun k ↦ ∀ t ∈ S.slots k, t ≤ h).Nonempty := ⟨i, hi⟩
  simp only [hne, ↓reduceDIte]
  exact Nat.lt_succ_of_le (Finset.le_max' _ i hi)

/-- Every completed job scheduled entirely `> h` lies on the open side (`canonicalCut ≤ j.val`). -/
theorem canonicalCut_le_of_gt {jobs : List Job} (hpos : ∀ j ∈ jobs, 0 < j.processingTime)
    {S : Schedule jobs.length} (hcan : IsCanonical S) {h : ℤ} {j : Fin jobs.length}
    (hcomp : j ∈ S.completed jobs) (hgt : ∀ t ∈ S.slots j, h < t) :
    canonicalCut jobs S h ≤ j.val := by
  classical
  unfold canonicalCut
  dsimp only
  split_ifs with hne
  · set i := Finset.max' _ hne
    have hi_mem := Finset.mem_filter.mp (Finset.max'_mem _ hne)
    have hi_comp : i ∈ S.completed jobs := hi_mem.1
    have hi_le : ∀ t ∈ S.slots i, t ≤ h := hi_mem.2
    have hi_ne : (S.slots i).Nonempty := Finset.card_pos.mp <| by
      have hp := hpos (jobs[i]) (List.getElem_mem i.isLt)
      have hc := Schedule.mem_completed.mp hi_comp
      omega
    have hj_ne : (S.slots j).Nonempty := Finset.card_pos.mp <| by
      have hp := hpos (jobs[j]) (List.getElem_mem j.isLt)
      have hc := Schedule.mem_completed.mp hcomp
      omega
    obtain ⟨t, ht⟩ := hi_ne
    obtain ⟨t', ht'⟩ := hj_ne
    have htt' : t < t' := lt_of_le_of_lt (hi_le t ht) (hgt t' ht')
    have hj_nott : j ∉ S.slotJobs t := by
      intro hmem
      have := hgt t (Schedule.mem_slotJobs.mp hmem)
      have := hi_le t ht
      omega
    have hi_nott' : i ∉ S.slotJobs t' := by
      intro hmem
      have := hi_le t' (Schedule.mem_slotJobs.mp hmem)
      have := hgt t' ht'
      omega
    by_contra hlt
    push Not at hlt
    have hji : j < i := by
      change j.val < i.val
      by_contra hge
      have heq : j = i := Fin.ext (by omega)
      subst heq
      exact hi_nott' (Schedule.mem_slotJobs.mpr ht')
    exact hcan j i ⟨hji, t, t', htt', Schedule.mem_slotJobs.mpr ht, hj_nott,
      Schedule.mem_slotJobs.mpr ht', hi_nott'⟩
  · exact Nat.zero_le _

end Papers.arxiv_2608_29418
