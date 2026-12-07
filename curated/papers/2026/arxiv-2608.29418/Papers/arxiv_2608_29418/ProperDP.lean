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

public import Papers.arxiv_2608_29418.ProperIntervals
public import Papers.arxiv_2608_29418.UnboundedHardness
import Mathlib.Tactic.Linarith

/-!
# Section 3: Proper-Interval Dynamic Program & Combinatorial Invariants (Theorem 3)

Defines the left-to-right dynamic program for weighted-throughput active-time scheduling on proper
intervals (`arXiv:2608.29418`, Section 3, `main.tex:515–600`) together with its table-capped
variant `properDPCapped` and all list, permutation, sublist, and merge invariants. Exact soundness
and completeness live in `ProperDPCorrect.lean`, and the `(nK)^{O(m)}` state-space bound plus
Turing-machine `XP` membership live in `ProperXP.lean`.

## Main definitions

* `insertInto`, `insertSort`, `sortProperJobs`, `sortedCanonicalSlots`: non-recursive insertion
  and insertion sort preserving permutation and pairwise ordering.
* `ProperDPState`, `encProperDPState`: DP state `(S, ρ, c, b)` carrying unfinished split jobs,
  cut index, and active-time budget usage.
* `sublistsUpTo`, `sublistsUpToCapped`, `properStepOne`, `mergeMaxTable`, `mergeMaxTableCapped`,
  `properDPStep`, `properDPTable`, `properDPTablePrefix`, `properDP`, `properDPCapped`: the exact
  and table-capped Section 3 dynamic program.

## Main results

* `sortProperJobs_spec`, `sortedCanonicalSlots_spec`, `optThroughput_perm`,
  `optThroughput_min_length`: ordering and canonical-slot normalization invariants.
* `mem_sublistsUpTo_iff`, `length_sublistsUpTo_le`: exact sublist enumeration and `(n + 1)^r`
  bound.
* `mergeMaxTable_nodup`, `mergeMaxTable_subset`, `exists_ge_mem_mergeMaxTable`: table-merge
  invariants.
* `properDPCapped_eq_of_ge`: exact agreement between `properDPCapped` and `properDP` whenever the
  cap dominates the table and sublist bounds.
-/

public section

namespace Papers.arxiv_2608_29418

open Finset Turing.MultiTapeTM
open scoped List

/-- Default sentinel job used for totalized out-of-bounds `List.getD` lookups. -/
def defaultJob : Job := ⟨0, 0, 0, 0⟩

/-! ### Non-recursive insertion sort for jobs (proper order) and canonical slots -/

/-- Inserts `x` into a sorted list `l` by partitioning `l` around comparator `le`. -/
def insertInto {α : Type} (le : α → α → Bool) (x : α) (l : List α) : List α :=
  (l.filter fun y ↦ !(le x y)) ++ x :: (l.filter fun y ↦ le x y)

/-- Equation lemma for `insertInto`. -/
theorem insertInto_eq {α : Type} (le : α → α → Bool) (x : α) (l : List α) :
    insertInto le x l = (l.filter fun y ↦ !(le x y)) ++ x :: (l.filter fun y ↦ le x y) := by
  unfold insertInto; rfl

/-- Insertion sort on lists using comparator `le`. -/
def insertSort {α : Type} (le : α → α → Bool) (l : List α) : List α :=
  l.foldl (fun acc x ↦ insertInto le x acc) []

/-- Equation lemma for `insertSort`. -/
theorem insertSort_eq {α : Type} (le : α → α → Bool) (l : List α) :
    insertSort le l = l.foldl (fun acc x ↦ insertInto le x acc) [] := by
  unfold insertSort; rfl

/-- `insertInto` yields a permutation of `x :: l`. -/
theorem insertInto_perm {α : Type} (le : α → α → Bool) (x : α) (l : List α) :
    (insertInto le x l).Perm (x :: l) := by
  unfold insertInto
  have h1 : ((l.filter fun y ↦ !(le x y)) ++ x :: (l.filter fun y ↦ le x y)).Perm
      (x :: ((l.filter fun y ↦ !(le x y)) ++ (l.filter fun y ↦ le x y))) :=
    List.perm_middle
  have h2 : ∀ xs : List α,
      ((xs.filter fun y ↦ !(le x y)) ++ (xs.filter fun y ↦ le x y)).Perm xs := by
    intro xs
    induction xs with
    | nil => simp
    | cons y ys ih =>
      simp only [List.filter_cons]
      cases h : le x y
      · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.cons_append]
        exact List.Perm.cons y ih
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact List.perm_middle.trans (List.Perm.cons y ih)
  exact h1.trans (List.Perm.cons x (h2 l))

/-- `insertSort` yields a permutation of the input list. -/
theorem insertSort_perm {α : Type} (le : α → α → Bool) (l : List α) :
    (insertSort le l).Perm l := by
  have haux : ∀ (xs acc : List α),
      (xs.foldl (fun a x ↦ insertInto le x a) acc).Perm (xs ++ acc) := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x rest ih =>
      intro acc
      simp only [List.foldl_cons]
      refine (ih (insertInto le x acc)).trans ?_
      have h1 : (rest ++ insertInto le x acc).Perm (rest ++ (x :: acc)) :=
        List.Perm.append_left rest (insertInto_perm le x acc)
      exact h1.trans List.perm_middle
  simpa [insertSort] using haux l []

/-- `insertInto` preserves `Pairwise` for a total transitive comparator `le`. -/
theorem insertInto_pairwise {α : Type} {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (x : α) {l : List α} (hl : l.Pairwise fun a b ↦ le a b = true) :
    (insertInto le x l).Pairwise fun a b ↦ le a b = true := by
  unfold insertInto
  rw [List.pairwise_append]
  refine ⟨hl.filter _, ?_, ?_⟩
  · rw [List.pairwise_cons]
    refine ⟨fun b hb ↦ (List.mem_filter.mp hb).2, hl.filter _⟩
  · intro a ha b hb
    have hnot : le x a = false := by
      have := (List.mem_filter.mp ha).2
      simpa using this
    have hax : le a x = true := (htotal a x).resolve_right (by simp [hnot])
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact hax
    · exact htrans a x b hax (List.mem_filter.mp hb').2

/-- `insertSort` produces a sorted list for any total transitive comparator `le`. -/
theorem insertSort_pairwise {α : Type} {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, le a b = true ∨ le b a = true) (l : List α) :
    (insertSort le l).Pairwise fun a b ↦ le a b = true := by
  have haux : ∀ (xs acc : List α), (acc.Pairwise fun a b ↦ le a b = true) →
      (xs.foldl (fun a x ↦ insertInto le x a) acc).Pairwise fun a b ↦ le a b = true := by
    intro xs
    induction xs with
    | nil => intro acc hacc; exact hacc
    | cons x rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      exact ih _ (insertInto_pairwise htrans htotal x hacc)
  exact haux l [] List.Pairwise.nil

/-- Sorts jobs by `(release, deadline)` into proper order. -/
def sortProperJobs (jobs : List Job) : List Job :=
  insertSort properLe jobs

/-- Equation lemma for `sortProperJobs`. -/
theorem sortProperJobs_eq (jobs : List Job) :
    sortProperJobs jobs = insertSort properLe jobs := by
  unfold sortProperJobs; rfl

/-- `sortProperJobs` is a permutation of `jobs` and satisfies `IsProperOrder` on any proper family
with nonempty windows. -/
theorem sortProperJobs_spec {jobs : List Job}
    (hnonempty : ∀ j ∈ jobs, j.release ≤ j.deadline)
    (hproper : IsProperFamily jobs) :
    (sortProperJobs jobs).Perm jobs ∧ IsProperOrder (sortProperJobs jobs) := by
  have hperm : (sortProperJobs jobs).Perm jobs := insertSort_perm properLe jobs
  refine ⟨hperm, isProperOrder_iff.mpr ?_⟩
  have htrans : ∀ a b c : Job, properLe a b = true → properLe b c = true → properLe a c = true := by
    intro a b c hab hbc
    rw [properLe_eq_true_iff] at hab hbc ⊢
    omega
  have htotal : ∀ a b : Job, properLe a b = true ∨ properLe b a = true := by
    intro a b
    rw [properLe_eq_true_iff, properLe_eq_true_iff]
    omega
  have hpair := insertSort_pairwise htrans htotal jobs
  intro i j hij
  have hle : properLe (sortProperJobs jobs)[i] (sortProperJobs jobs)[j] = true :=
    List.pairwise_iff_getElem.mp hpair i.val j.val i.isLt j.isLt hij
  rw [properLe_eq_true_iff] at hle
  rcases hle with hrlt | ⟨hreq, hdle⟩
  · refine ⟨hrlt.le, ?_⟩
    by_contra hdgt
    push Not at hdgt
    have hi_mem : (sortProperJobs jobs)[i] ∈ jobs := hperm.subset (List.getElem_mem i.isLt)
    have hj_mem : (sortProperJobs jobs)[j] ∈ jobs := hperm.subset (List.getElem_mem j.isLt)
    obtain ⟨i₀, hi₀lt, hi₀⟩ := List.mem_iff_getElem.mp hi_mem
    obtain ⟨j₀, hj₀lt, hj₀⟩ := List.mem_iff_getElem.mp hj_mem
    have hss : (jobs[j₀]'hj₀lt).window ⊂ (jobs[i₀]'hi₀lt).window := by
      rw [hi₀, hj₀, Finset.ssubset_iff_subset_ne]
      refine ⟨fun t ht ↦ ?_, fun hEq ↦ ?_⟩
      · rw [Job.mem_window] at ht ⊢; omega
      · have hrel_in : (sortProperJobs jobs)[i].release ∈ (sortProperJobs jobs)[i].window := by
          rw [Job.mem_window]; exact ⟨le_rfl, hnonempty _ hi_mem⟩
        rw [← hEq, Job.mem_window] at hrel_in
        omega
    exact (isProperFamily_iff.mp hproper) ⟨j₀, hj₀lt⟩ ⟨i₀, hi₀lt⟩ hss
  · exact ⟨hreq.le, hdle⟩

/-- Sorted duplicate-free list of canonical time slots for `(jobs, K)`. -/
def sortedCanonicalSlots (jobs : List Job) (K : ℕ) : List ℤ :=
  insertSort (fun a b : ℤ ↦ decide (a ≤ b)) (dedupInt (canonicalSlotsList jobs K))

/-- Equation lemma for `sortedCanonicalSlots`. -/
theorem sortedCanonicalSlots_eq (jobs : List Job) (K : ℕ) :
    sortedCanonicalSlots jobs K =
      insertSort (fun a b : ℤ ↦ decide (a ≤ b)) (dedupInt (canonicalSlotsList jobs K)) := by
  unfold sortedCanonicalSlots; rfl

/-- `sortedCanonicalSlots jobs K` is strictly increasing and has the same elements as
`canonicalSlots jobs K`. -/
theorem sortedCanonicalSlots_spec (jobs : List Job) (K : ℕ) :
    (sortedCanonicalSlots jobs K).Pairwise (· < ·) ∧
    (sortedCanonicalSlots jobs K).toFinset = canonicalSlots jobs K := by
  have hperm : (sortedCanonicalSlots jobs K).Perm (dedupInt (canonicalSlotsList jobs K)) :=
    insertSort_perm _ _
  have hle : (sortedCanonicalSlots jobs K).Pairwise fun a b : ℤ ↦ decide (a ≤ b) = true :=
    insertSort_pairwise (fun _ _ _ h1 h2 ↦ by simp only [decide_eq_true_eq] at *; omega)
      (fun a b ↦ by simp only [decide_eq_true_eq]; omega) _
  have hnd : (sortedCanonicalSlots jobs K).Nodup :=
    hperm.nodup_iff.mpr (nodup_dedupInt _)
  refine ⟨?_, ?_⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have h1 := List.pairwise_iff_getElem.mp hle i j hi hj hij
    simp only [decide_eq_true_eq] at h1
    have hne : (sortedCanonicalSlots jobs K)[i] ≠ (sortedCanonicalSlots jobs K)[j] :=
      fun heq ↦ (ne_of_lt hij) ((List.Nodup.getElem_inj_iff hnd).mp heq)
    omega
  · ext t
    simp only [List.mem_toFinset, hperm.mem_iff, mem_dedupInt, mem_canonicalSlotsList_iff]

/-- Every list permutation induces an index equivalence preserving elements. -/
private lemma exists_equiv_of_perm {α : Type*} {l₁ l₂ : List α} (hperm : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i] = l₂[e i] := by
  induction hperm with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨e, he⟩ := ih
    let e' : Fin (x :: l₁).length ≃ Fin (x :: l₂).length :=
      { toFun := Fin.cases 0 (fun i ↦ (e i).succ)
        invFun := Fin.cases 0 (fun i ↦ (e.symm i).succ)
        left_inv := fun i ↦ by cases i using Fin.cases <;> simp
        right_inv := fun i ↦ by cases i using Fin.cases <;> simp }
    refine ⟨e', fun i ↦ ?_⟩
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact he i
  | @swap x y l =>
    let e' : Fin (y :: x :: l).length ≃ Fin (x :: y :: l).length :=
      Equiv.swap ⟨0, by simp⟩ ⟨1, by simp⟩
    refine ⟨e', fun i ↦ ?_⟩
    rcases i with ⟨k, hk⟩
    cases k with
    | zero => simp [e']
    | succ k' =>
      cases k' with
      | zero => simp [e']
      | succ k'' =>
        have hne0 : (⟨k'' + 2, hk⟩ : Fin (y :: x :: l).length) ≠ ⟨0, by simp⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        have hne1 : (⟨k'' + 2, hk⟩ : Fin (y :: x :: l).length) ≠ ⟨1, by simp⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        have hfix : e' ⟨k'' + 2, hk⟩ = ⟨k'' + 2, by simpa using hk⟩ :=
          Equiv.swap_apply_of_ne_of_ne hne0 hne1
        simp [hfix]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁
    obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i ↦ (he₁ i).trans (he₂ (e₁ i))⟩

/-- Permutation of `jobs` preserves `optThroughput`. -/
theorem optThroughput_perm {jobs₁ jobs₂ : List Job} (hperm : jobs₁.Perm jobs₂) (K m : ℕ) :
    optThroughput jobs₁ K m = optThroughput jobs₂ K m := by
  obtain ⟨e, he⟩ := exists_equiv_of_perm hperm
  have htrans : ∀ (l₁ l₂ : List Job) (eqv : Fin l₁.length ≃ Fin l₂.length),
      (∀ i, l₁[i] = l₂[eqv i]) → optThroughput l₁ K m ≤ optThroughput l₂ K m := by
    intro l₁ l₂ eqv heqv
    obtain ⟨S, hSfeas, hSopt⟩ := exists_optimal_schedule l₁ K m
    let S' : Schedule l₂.length := ⟨fun j ↦ S.slots (eqv.symm j)⟩
    have hS'feas : S'.IsFeasible l₂ K m := by
      refine ⟨fun j t ht ↦ ?_, fun t ↦ ?_, ?_⟩
      · have := hSfeas.in_window (eqv.symm j) ht
        rw [heqv (eqv.symm j)] at this
        simpa using this
      · have hcard : (S'.slotJobs t).card = (S.slotJobs t).card := by
          refine Finset.card_bij (fun j _ ↦ eqv.symm j) ?_ ?_ ?_
          · intro j hj
            exact Schedule.mem_slotJobs.mpr (by simpa [S'] using Schedule.mem_slotJobs.mp hj)
          · intro a _ b _ hab; exact eqv.symm.injective hab
          · intro i hi
            exact ⟨eqv i,
              Schedule.mem_slotJobs.mpr (by simpa [S'] using Schedule.mem_slotJobs.mp hi),
              eqv.symm_apply_apply i⟩
        rw [hcard]; exact hSfeas.card_slotJobs_le t
      · have hact : S'.activeSlots = S.activeSlots := by
          ext t
          simp only [Schedule.mem_activeSlots, Finset.Nonempty, Schedule.mem_slotJobs, S']
          exact ⟨fun ⟨j, hj⟩ ↦ ⟨eqv.symm j, hj⟩, fun ⟨i, hi⟩ ↦ ⟨eqv i, by simpa using hi⟩⟩
        rw [hact]; exact hSfeas.card_activeSlots_le
    have hthr : S'.throughput l₂ = S.throughput l₁ := by
      rw [Schedule.throughput_eq_sum, Schedule.throughput_eq_sum]
      refine Finset.sum_bij (fun j _ ↦ eqv.symm j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Schedule.mem_completed] at hj ⊢
        simpa [S', heqv (eqv.symm j)] using hj
      · intro a _ b _ hab; exact eqv.symm.injective hab
      · intro i hi
        refine ⟨eqv i, ?_, eqv.symm_apply_apply i⟩
        rw [Schedule.mem_completed] at hi ⊢
        simpa [S', heqv i] using hi
      · intro j _
        simp [heqv (eqv.symm j)]
    rw [← hSopt, ← hthr]
    exact Schedule.throughput_le_optThroughput hS'feas
  exact le_antisymm (htrans jobs₁ jobs₂ e he)
    (htrans jobs₂ jobs₁ e.symm (fun j ↦ by simpa using (he (e.symm j)).symm))

/-- Capping capacity `m` at `jobs.length` leaves `optThroughput` unchanged. -/
theorem optThroughput_min_length (jobs : List Job) (K m : ℕ) :
    optThroughput jobs K (min m jobs.length) = optThroughput jobs K m := by
  by_cases hm : m ≤ jobs.length
  · rw [Nat.min_eq_left hm]
  · rw [Nat.min_eq_right (Nat.le_of_not_le hm)]
    rw [← unboundedOptThroughput_eq_optThroughput_of_le le_rfl,
      ← unboundedOptThroughput_eq_optThroughput_of_le (Nat.le_of_not_le hm)]

/-! ### Section 3 DP state, subset enumeration, and transition function -/

/-- State `(S, ρ, c, b)` of the Section 3 dynamic program at a time boundary:
* `carried`: strictly index-sorted list of `(j, ρ(j))` for split jobs `j ∈ S` (`|S| ≤ 2m - 1`,
  `1 ≤ ρ(j) < p_j`),
* `cut`: cut index `c ∈ {0, ..., n}` separating closed (`j < c`) from open (`j ≥ c`) live
  non-carried jobs,
* `usedBudget`: number of active time slots `b ∈ {0, ..., K}` used in the prefix. -/
@[ext]
structure ProperDPState where
  /-- Carried unfinished jobs `(j, ρ(j))` sorted strictly by job index `j`. -/
  carried : List (ℕ × ℕ)
  /-- Cut index `c ∈ {0, ..., n}` separating closed (`j < c`) from open (`j ≥ c`) live jobs. -/
  cut : ℕ
  /-- Active time slots `b ∈ {0, ..., K}` used so far. -/
  usedBudget : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Unary-field encoding of `ProperDPState`. -/
def encProperDPState : ProperDPState ↪ List Bool :=
  ⟨fun st ↦ encPair (encList (encPair encUnary encUnary)) (encPair encUnary encUnary)
      (st.carried, (st.cut, st.usedBudget)),
    fun a b h ↦ by
      have h' := (encPair (encList (encPair encUnary encUnary))
        (encPair encUnary encUnary)).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at h'
      rcases h' with ⟨rfl, rfl, rfl⟩
      rfl⟩

/-- Encoding length identity for `encProperDPState`. -/
theorem length_encProperDPState (st : ProperDPState) :
    (encProperDPState st).length =
      2 * (encList (encPair encUnary encUnary) st.carried).length + 1 +
        (2 * st.cut + 1 + st.usedBudget) := by
  change (encPair (encList (encPair encUnary encUnary)) (encPair encUnary encUnary)
    (st.carried, (st.cut, st.usedBudget))).length = _
  simp only [length_encPair, encUnary_apply, List.length_replicate]

private theorem computableInPolyTime_properDPState_toTuple :
    ComputableInPolyTime
      (fun st : ProperDPState ↦ (st.carried, (st.cut, st.usedBudget)))
      encProperDPState
      (encPair (encList (encPair encUnary encUnary)) (encPair encUnary encUnary)) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

private theorem computableInPolyTime_properDPState_ofTuple :
    ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × (ℕ × ℕ) ↦ (⟨p.1, p.2.1, p.2.2⟩ : ProperDPState))
      (encPair (encList (encPair encUnary encUnary)) (encPair encUnary encUnary))
      encProperDPState :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-- `ProperDPState.carried` is polynomial-time under `encProperDPState`. -/
@[fun_prop]
theorem computableInPolyTime_properDPState_carried :
    ComputableInPolyTime ProperDPState.carried encProperDPState
      (encList (encPair encUnary encUnary)) :=
  (ComputableInPolyTime.fst _ _).comp computableInPolyTime_properDPState_toTuple

/-- `ProperDPState.cut` is polynomial-time under `encProperDPState`. -/
@[fun_prop]
theorem computableInPolyTime_properDPState_cut :
    ComputableInPolyTime ProperDPState.cut encProperDPState encUnary :=
  ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp
    computableInPolyTime_properDPState_toTuple

/-- `ProperDPState.usedBudget` is polynomial-time under `encProperDPState`. -/
@[fun_prop]
theorem computableInPolyTime_properDPState_usedBudget :
    ComputableInPolyTime ProperDPState.usedBudget encProperDPState encUnary :=
  ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)).comp
    computableInPolyTime_properDPState_toTuple

/-- `ProperDPState.mk` is polynomial-time under `encProperDPState`. -/
theorem computableInPolyTime_properDPState_mk {α : Type} {encIn : α ↪ List Bool}
    {carried : α → List (ℕ × ℕ)} {cut budget : α → ℕ}
    (hc : ComputableInPolyTime carried encIn (encList (encPair encUnary encUnary)))
    (hcut : ComputableInPolyTime cut encIn encUnary)
    (hb : ComputableInPolyTime budget encIn encUnary) :
    ComputableInPolyTime (fun a ↦ (⟨carried a, cut a, budget a⟩ : ProperDPState))
      encIn encProperDPState :=
  computableInPolyTime_properDPState_ofTuple.comp (hc.prod (hcut.prod hb))

/-- Enumerates all sublists of `l` of length at most `r` (preserving relative order). -/
def sublistsUpTo (r : ℕ) : List ℕ → List (List ℕ)
  | [] => [[]]
  | x :: xs =>
    let rest := sublistsUpTo r xs
    rest ++ (rest.filter fun s ↦ decide (s.length < r)).map fun s ↦ x :: s

/-- Membership characterization of `sublistsUpTo`. -/
theorem mem_sublistsUpTo_iff (r : ℕ) (l s : List ℕ) :
    s ∈ sublistsUpTo r l ↔ s <+ l ∧ s.length ≤ r := by
  induction l generalizing s with
  | nil =>
    simp only [sublistsUpTo, List.mem_singleton, List.sublist_nil]
    constructor
    · rintro rfl; exact ⟨rfl, Nat.zero_le _⟩
    · rintro ⟨rfl, _⟩; rfl
  | cons x xs ih =>
    simp only [sublistsUpTo, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq, ih]
    constructor
    · rintro (⟨hsub, hlen⟩ | ⟨t, ⟨⟨hsub, _⟩, hlt⟩, rfl⟩)
      · exact ⟨hsub.cons x, hlen⟩
      · exact ⟨hsub.cons_cons x, by simp; omega⟩
    · rintro ⟨hsub, hlen⟩
      cases hsub with
      | cons _ hsub' => exact Or.inl ⟨hsub', hlen⟩
      | cons_cons _ hsub' =>
        simp only [List.length_cons] at hlen
        exact Or.inr ⟨_, ⟨⟨hsub', by omega⟩, by omega⟩, rfl⟩

/-- Filtering `sublistsUpTo (r + 1) l` to length `≤ r` recovers `sublistsUpTo r l` identically. -/
theorem sublistsUpTo_filter_le (r : ℕ) (l : List ℕ) :
    (sublistsUpTo (r + 1) l).filter (fun s ↦ decide (s.length ≤ r)) = sublistsUpTo r l := by
  induction l with
  | nil => simp [sublistsUpTo]
  | cons x xs ih =>
    simp only [sublistsUpTo, List.filter_append, ih, List.filter_map]
    congr 1
    rw [List.filter_filter]
    congr 1
    rw [← ih, List.filter_filter]
    refine List.filter_congr fun s _ ↦ ?_
    by_cases h1 : s.length < r <;> by_cases h2 : s.length ≤ r <;>
      by_cases h3 : s.length < r + 1 <;> simp [h1, h2, h3] <;> omega

/-- Exact binomial-sum cardinality of `sublistsUpTo r l`. -/
theorem length_sublistsUpTo (r : ℕ) (l : List ℕ) :
    (sublistsUpTo r l).length = ∑ k ∈ Finset.range (r + 1), Nat.choose l.length k := by
  induction l generalizing r with
  | nil =>
    simp only [sublistsUpTo, List.length_singleton, List.length_nil]
    rw [Finset.sum_range_succ']
    simp
  | cons x xs ih =>
    cases r with
    | zero =>
      simp only [sublistsUpTo, List.length_append, List.length_map, List.length_cons]
      have hnil : ((sublistsUpTo 0 xs).filter fun s ↦ decide (s.length < 0)) = [] := by simp
      rw [hnil, List.length_nil, add_zero, ih 0]
      simp
    | succ r =>
      have hfilt : ((sublistsUpTo (r + 1) xs).filter fun s ↦ decide (s.length < r + 1)) =
          sublistsUpTo r xs := by
        simpa [Nat.lt_succ_iff] using sublistsUpTo_filter_le r xs
      simp only [sublistsUpTo, List.length_append, List.length_map, hfilt, ih (r + 1), ih r,
        List.length_cons]
      rw [Finset.sum_range_succ' (fun k ↦ Nat.choose (xs.length + 1) k) (r + 1),
        Finset.sum_range_succ' (fun k ↦ Nat.choose xs.length k) (r + 1)]
      simp only [Nat.choose_zero_right, Nat.choose_succ_succ, Nat.succ_eq_add_one]
      rw [Finset.sum_add_distrib]
      omega

/-- Explicit `(l.length + 1) ^ r` upper bound on the number of sublists of size at most `r`. -/
theorem length_sublistsUpTo_le (r : ℕ) (l : List ℕ) :
    (sublistsUpTo r l).length ≤ (l.length + 1) ^ r := by
  rw [length_sublistsUpTo]
  set n := l.length
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ']
    have hstep : ∀ k, Nat.choose n (k + 1) ≤ n * Nat.choose n k := by
      intro k
      have h1 := Nat.choose_succ_right_eq n k
      have h2 : n.choose (k + 1) ≤ n.choose (k + 1) * (k + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
      have h3 : n.choose k * (n - k) ≤ n.choose k * n := Nat.mul_le_mul_left _ (Nat.sub_le n k)
      rw [mul_comm (n.choose k) n] at h3
      omega
    have hsum_le : ∑ k ∈ Finset.range (r + 1), Nat.choose n (k + 1) ≤
        n * ∑ k ∈ Finset.range (r + 1), Nat.choose n k := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ hstep k
    have hge1 : 1 ≤ ∑ k ∈ Finset.range (r + 1), Nat.choose n k := by
      have h0 : 0 ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.succ_pos r)
      simpa using Finset.single_le_sum (f := fun k ↦ Nat.choose n k) (fun _ _ ↦ Nat.zero_le _) h0
    calc (∑ k ∈ Finset.range (r + 1), Nat.choose n (k + 1)) + Nat.choose n 0
        ≤ n * (∑ k ∈ Finset.range (r + 1), Nat.choose n k) + 1 := by simp; omega
      _ ≤ (n + 1) * (∑ k ∈ Finset.range (r + 1), Nat.choose n k) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ (n + 1) * (n + 1) ^ r := Nat.mul_le_mul_left (n + 1) ih
      _ = (n + 1) ^ (r + 1) := by rw [pow_succ']

/-- Capped sublist enumerator truncating every intermediate list to at most `cap` entries. -/
def sublistsUpToCapped (r cap : ℕ) (l : List ℕ) : List (List ℕ) :=
  l.reverse.foldl
    (fun acc x ↦ (acc ++ (acc.filter fun s ↦ decide (s.length < r)).map fun s ↦ x :: s).take cap)
    ([[]].take cap)

/-- Equation lemma for `sublistsUpToCapped`. -/
theorem sublistsUpToCapped_eq (r cap : ℕ) (l : List ℕ) :
    sublistsUpToCapped r cap l =
      l.reverse.foldl
        (fun acc x ↦
          (acc ++ (acc.filter fun s ↦ decide (s.length < r)).map fun s ↦ x :: s).take cap)
        ([[]].take cap) := by
  unfold sublistsUpToCapped; rfl

/-- When `(l.length + 1) ^ r ≤ cap`, `sublistsUpToCapped r cap l = sublistsUpTo r l`. -/
theorem sublistsUpToCapped_eq_of_le (r cap : ℕ) (l : List ℕ) (hcap : (l.length + 1) ^ r ≤ cap) :
    sublistsUpToCapped r cap l = sublistsUpTo r l := by
  induction l with
  | nil =>
    have h1 : ([[]] : List (List ℕ)).length ≤ cap := by simpa using hcap
    simp [sublistsUpToCapped, sublistsUpTo, List.take_of_length_le h1]
  | cons x xs ih =>
    have hxs : (xs.length + 1) ^ r ≤ cap :=
      (Nat.pow_le_pow_left (by simp) r).trans hcap
    have ih' := ih hxs
    unfold sublistsUpToCapped at ih' ⊢
    rw [List.reverse_cons, List.foldl_append, ih']
    simp only [List.foldl_cons, List.foldl_nil, sublistsUpTo]
    exact List.take_of_length_le ((length_sublistsUpTo_le r (x :: xs)).trans hcap)

/-- Looks up the carried progress `ρ(j)` of job `j` in `carried` (or `0` if absent). -/
def lookupCarried (carried : List (ℕ × ℕ)) (j : ℕ) : ℕ :=
  ((carried.filter fun p ↦ p.1 == j).headD (0, 0)).2

/-- Equation lemma for `lookupCarried`. -/
theorem lookupCarried_eq (carried : List (ℕ × ℕ)) (j : ℕ) :
    lookupCarried carried j = ((carried.filter fun p ↦ p.1 == j).headD (0, 0)).2 := by
  unfold lookupCarried; rfl

/-- If `carried` has strictly increasing keys and `(j, r) ∈ carried`, `lookupCarried` returns
`r`. -/
theorem lookupCarried_eq_of_mem {carried : List (ℕ × ℕ)}
    (hsort : carried.Pairwise fun a b ↦ a.1 < b.1) {j r : ℕ} (hmem : (j, r) ∈ carried) :
    lookupCarried carried j = r := by
  induction carried with
  | nil => simp at hmem
  | cons p ps ih =>
    rw [List.pairwise_cons] at hsort
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp [lookupCarried]
    · have hlt : p.1 < j := hsort.1 (j, r) hmem'
      have hne : (p.1 == j) = false := beq_false_of_ne (ne_of_lt hlt)
      simpa [lookupCarried, hne] using ih hsort.2 hmem'

/-- If `j` is not a key in `carried`, `lookupCarried carried j = 0`. -/
theorem lookupCarried_eq_zero_of_not_mem {carried : List (ℕ × ℕ)} {j : ℕ}
    (hnot : j ∉ carried.map Prod.fst) :
    lookupCarried carried j = 0 := by
  have hnil : (carried.filter fun p ↦ p.1 == j) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp heq
    have hpeq : p.1 = j := beq_iff_eq.mp heq
    exact hnot (List.mem_map.mpr ⟨p, hp, hpeq⟩)
  simp [lookupCarried, hnil]

/-- `lookupCarried carried j` is bounded by the maximum second coordinate in `carried`. -/
theorem lookupCarried_le_of_forall {carried : List (ℕ × ℕ)} {B : ℕ}
    (hB : ∀ p ∈ carried, p.2 ≤ B) (j : ℕ) : lookupCarried carried j ≤ B := by
  unfold lookupCarried
  cases h : carried.filter (fun p ↦ p.1 == j) with
  | nil => simp
  | cons p ps =>
    have hmem : p ∈ carried := (List.mem_filter.mp (h ▸ List.mem_cons_self)).1
    simpa using hB p hmem

/-- Eligible job indices at time slot `t`: jobs whose window contains `t` with `0 < p_j ≤ K`. -/
def eligibleAtSlot (jobs : List Job) (K : ℕ) (t : ℤ) : List ℕ :=
  (List.range jobs.length).filter fun j ↦
    inWindowBool t (jobs.getD j defaultJob) &&
    decide (0 < (jobs.getD j defaultJob).processingTime) &&
    decide ((jobs.getD j defaultJob).processingTime ≤ K)

/-- Equation lemma for `eligibleAtSlot`. -/
theorem eligibleAtSlot_eq (jobs : List Job) (K : ℕ) (t : ℤ) :
    eligibleAtSlot jobs K t =
      (List.range jobs.length).filter fun j ↦
        inWindowBool t (jobs.getD j defaultJob) &&
        decide (0 < (jobs.getD j defaultJob).processingTime) &&
        decide ((jobs.getD j defaultJob).processingTime ≤ K) := by
  unfold eligibleAtSlot; rfl

/-- Membership characterization of `eligibleAtSlot`. -/
theorem mem_eligibleAtSlot_iff (jobs : List Job) (K : ℕ) (t : ℤ) (j : ℕ) :
    j ∈ eligibleAtSlot jobs K t ↔
      j < jobs.length ∧ t ∈ (jobs.getD j defaultJob).window ∧
      0 < (jobs.getD j defaultJob).processingTime ∧
      (jobs.getD j defaultJob).processingTime ≤ K := by
  simp only [eligibleAtSlot, List.mem_filter, List.mem_range, Bool.and_eq_true,
    inWindowBool_eq_true_iff, decide_eq_true_eq, and_assoc]

/-- `eligibleAtSlot` is duplicate-free and has length at most `jobs.length`. -/
theorem eligibleAtSlot_spec (jobs : List Job) (K : ℕ) (t : ℤ) :
    (eligibleAtSlot jobs K t).Nodup ∧ (eligibleAtSlot jobs K t).length ≤ jobs.length := by
  refine ⟨List.nodup_range.filter _, ?_⟩
  exact (List.length_filter_le _ _).trans (by simp)

/-- Single DP transition from state `(st, val)` at slot `t` (with optional previous boundary
`hPrev` when `hasPrev = true`) guessing the subset `X` of at most `m` eligible jobs scheduled at
slot `t`, returning all valid successor `(st', val')` pairs (`main.tex:540–564`). -/
def properStepOne (jobs : List Job) (K m : ℕ) (hasPrev : Bool) (hPrev t : ℤ)
    (st : ProperDPState) (val : ℕ) (X : List ℕ) : List (ProperDPState × ℕ) :=
  let n := jobs.length
  let b' := if X.isEmpty then st.usedBudget else st.usedBudget + 1
  if !(decide (b' ≤ K)) then []
  else
    let carriedKeys := st.carried.map Prod.fst
    let closedOk := X.all fun j ↦
      carriedKeys.contains j || !hasPrev ||
      !(decide ((jobs.getD j defaultJob).release ≤ hPrev) &&
        decide (hPrev < (jobs.getD j defaultJob).deadline)) ||
      decide (st.cut ≤ j)
    if !closedOk then []
    else
      let active := (List.range n).filter fun j ↦ carriedKeys.contains j || X.contains j
      let prog : ℕ → ℕ := fun j ↦ lookupCarried st.carried j + if X.contains j then 1 else 0
      let boundOk := active.all fun j ↦ decide (prog j ≤ (jobs.getD j defaultJob).processingTime)
      if !boundOk then []
      else
        let completed := active.filter fun j ↦
          decide (prog j = (jobs.getD j defaultJob).processingTime)
        let unfinished := (active.filter fun j ↦
          decide (0 < prog j) && decide (prog j < (jobs.getD j defaultJob).processingTime)).map
          fun j ↦ (j, prog j)
        let unfinOk := decide (unfinished.length ≤ 2 * m - 1) &&
          unfinished.all fun p ↦ decide (t < (jobs.getD p.1 defaultJob).deadline)
        if !unfinOk then []
        else
          let gain := (completed.map fun j ↦ (jobs.getD j defaultJob).weight).sum
          let validCuts := (List.range (n + 1)).filter fun c' ↦
            decide (st.cut ≤ c') &&
            completed.all fun j ↦
              !decide (t < (jobs.getD j defaultJob).deadline) || decide (j < c')
          validCuts.map fun c' ↦ (⟨unfinished, c', b'⟩, val + gain)

/-- Equation lemma unfolding `properStepOne` for cross-module proofs. -/
theorem properStepOne_eq (jobs : List Job) (K m : ℕ) (hasPrev : Bool) (hPrev t : ℤ)
    (st : ProperDPState) (val : ℕ) (X : List ℕ) :
    properStepOne jobs K m hasPrev hPrev t st val X =
      let n := jobs.length
      let b' := if X.isEmpty then st.usedBudget else st.usedBudget + 1
      if !(decide (b' ≤ K)) then []
      else
        let carriedKeys := st.carried.map Prod.fst
        let closedOk := X.all fun j ↦
          carriedKeys.contains j || !hasPrev ||
          !(decide ((jobs.getD j defaultJob).release ≤ hPrev) &&
            decide (hPrev < (jobs.getD j defaultJob).deadline)) ||
          decide (st.cut ≤ j)
        if !closedOk then []
        else
          let active := (List.range n).filter fun j ↦ carriedKeys.contains j || X.contains j
          let prog : ℕ → ℕ := fun j ↦ lookupCarried st.carried j + if X.contains j then 1 else 0
          let boundOk := active.all fun j ↦
            decide (prog j ≤ (jobs.getD j defaultJob).processingTime)
          if !boundOk then []
          else
            let completed := active.filter fun j ↦
              decide (prog j = (jobs.getD j defaultJob).processingTime)
            let unfinished := (active.filter fun j ↦
              decide (0 < prog j) &&
                decide (prog j < (jobs.getD j defaultJob).processingTime)).map
              fun j ↦ (j, prog j)
            let unfinOk := decide (unfinished.length ≤ 2 * m - 1) &&
              unfinished.all fun p ↦ decide (t < (jobs.getD p.1 defaultJob).deadline)
            if !unfinOk then []
            else
              let gain := (completed.map fun j ↦ (jobs.getD j defaultJob).weight).sum
              let validCuts := (List.range (n + 1)).filter fun c' ↦
                decide (st.cut ≤ c') &&
                completed.all fun j ↦
                  !decide (t < (jobs.getD j defaultJob).deadline) || decide (j < c')
              validCuts.map fun c' ↦ (⟨unfinished, c', b'⟩, val + gain) := by
  unfold properStepOne; rfl

/-- Unconditional size and value bounds preserved by every output of `properStepOne`. -/
theorem properStepOne_bounds {jobs : List Job} {K m : ℕ} {hasPrev : Bool} {hPrev t : ℤ}
    {st : ProperDPState} {val : ℕ} {X : List ℕ}
    (hcarried : ∀ p ∈ st.carried, p.2 ≤ st.usedBudget)
    {st' : ProperDPState} {val' : ℕ}
    (hmem : (st', val') ∈ properStepOne jobs K m hasPrev hPrev t st val X) :
    st'.carried.length ≤ jobs.length ∧
    (∀ p ∈ st'.carried, p.1 < jobs.length ∧ p.2 ≤ st'.usedBudget) ∧
    st'.cut ≤ jobs.length ∧
    st'.usedBudget ≤ K ∧
    val' ≤ val + (jobs.map Job.weight).sum := by
  unfold properStepOne at hmem
  dsimp only at hmem
  set b' := if X.isEmpty then st.usedBudget else st.usedBudget + 1
  by_cases hb' : (!decide (b' ≤ K)) = true
  · simp only [hb', ↓reduceIte, List.not_mem_nil] at hmem
  have hb'f : (!decide (b' ≤ K)) = false := Bool.eq_false_iff.mpr hb'
  simp only [hb'f, Bool.false_eq_true, ↓reduceIte] at hmem
  have hb'K : b' ≤ K := of_decide_eq_true (by simpa using hb'f)
  set carriedKeys := st.carried.map Prod.fst
  set closedOk := X.all fun j ↦
    carriedKeys.contains j || !hasPrev ||
    !(decide ((jobs.getD j defaultJob).release ≤ hPrev) &&
      decide (hPrev < (jobs.getD j defaultJob).deadline)) ||
    decide (st.cut ≤ j)
  by_cases hcl : (!closedOk) = true
  · simp only [hcl, ↓reduceIte, List.not_mem_nil] at hmem
  simp only [show (!closedOk) = false from Bool.eq_false_iff.mpr hcl,
    Bool.false_eq_true, ↓reduceIte] at hmem
  set active := (List.range jobs.length).filter fun j ↦ carriedKeys.contains j || X.contains j
  let prog : ℕ → ℕ := fun j ↦ lookupCarried st.carried j + if X.contains j then 1 else 0
  set boundOk := active.all fun j ↦ decide (prog j ≤ (jobs.getD j defaultJob).processingTime)
  by_cases hbd : (!boundOk) = true
  · simp only [hbd, ↓reduceIte, List.not_mem_nil] at hmem
  simp only [show (!boundOk) = false from Bool.eq_false_iff.mpr hbd,
    Bool.false_eq_true, ↓reduceIte] at hmem
  set completed := active.filter fun j ↦ decide (prog j = (jobs.getD j defaultJob).processingTime)
  set unfinished := (active.filter fun j ↦
    decide (0 < prog j) && decide (prog j < (jobs.getD j defaultJob).processingTime)).map
    fun j ↦ (j, prog j)
  set unfinOk := decide (unfinished.length ≤ 2 * m - 1) &&
    unfinished.all fun p ↦ decide (t < (jobs.getD p.1 defaultJob).deadline)
  by_cases huf : (!unfinOk) = true
  · simp only [huf, ↓reduceIte, List.not_mem_nil] at hmem
  simp only [show (!unfinOk) = false from Bool.eq_false_iff.mpr huf,
    Bool.false_eq_true, ↓reduceIte] at hmem
  obtain ⟨c', hc', hpair⟩ := List.mem_map.mp hmem
  have hst' : st' = ⟨unfinished, c', b'⟩ := (Prod.mk.inj hpair).1.symm
  have hval' : val' = val + (completed.map fun j ↦ (jobs.getD j defaultJob).weight).sum :=
    (Prod.mk.inj hpair).2.symm
  subst hst'; subst hval'
  have hc'lt : c' ≤ jobs.length :=
    Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_filter.mp hc').1)
  have hulen : unfinished.length ≤ jobs.length := by
    simp only [unfinished, List.length_map]
    exact (List.length_filter_le _ _).trans ((List.length_filter_le _ _).trans (by simp))
  have hup : ∀ p ∈ unfinished, p.1 < jobs.length ∧ p.2 ≤ b' := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hjlt : j < jobs.length :=
      List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp hj).1).1
    refine ⟨hjlt, ?_⟩
    have hlook : lookupCarried st.carried j ≤ st.usedBudget :=
      lookupCarried_le_of_forall hcarried j
    dsimp only [prog, b']
    by_cases hXe : X.isEmpty = true
    · have hnil : X = [] := List.isEmpty_iff.mp hXe
      simp [hnil, hlook]
    · simp only [hXe, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega
  have hgain : (completed.map fun j ↦ (jobs.getD j defaultJob).weight).sum ≤
      (jobs.map Job.weight).sum := by
    have hsub : completed <+ List.range jobs.length :=
      (List.filter_sublist).trans List.filter_sublist
    have hle1 := (hsub.map fun j ↦ (jobs.getD j defaultJob).weight).sum_le_sum
      (fun _ _ ↦ Nat.zero_le _)
    have heq : ((List.range jobs.length).map fun j ↦ (jobs.getD j defaultJob).weight) =
        jobs.map Job.weight := by
      refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
      have hi : i < jobs.length := by simpa using h2
      simp [List.getD_eq_getElem?_getD, hi]
    rwa [heq] at hle1
  exact ⟨hulen, hup, hc'lt, hb'K, Nat.add_le_add_left hgain val⟩

/-- Inserts or updates `(st, val)` in a state-value table keeping the maximum value per state. -/
def mergeMaxEntry (acc : List (ProperDPState × ℕ)) (entry : ProperDPState × ℕ) :
    List (ProperDPState × ℕ) :=
  if acc.any fun p ↦ p.1 == entry.1 then
    acc.map fun p ↦ if p.1 == entry.1 then (p.1, max p.2 entry.2) else p
  else
    acc ++ [entry]

/-- Equation lemma for `mergeMaxEntry`. -/
theorem mergeMaxEntry_eq (acc : List (ProperDPState × ℕ)) (entry : ProperDPState × ℕ) :
    mergeMaxEntry acc entry =
      if acc.any fun p ↦ p.1 == entry.1 then
        acc.map fun p ↦ if p.1 == entry.1 then (p.1, max p.2 entry.2) else p
      else
        acc ++ [entry] := by
  unfold mergeMaxEntry; rfl

/-- Deduplicates a list of `(state, value)` pairs by keeping the maximum value for each state. -/
def mergeMaxTable (l : List (ProperDPState × ℕ)) : List (ProperDPState × ℕ) :=
  l.foldl mergeMaxEntry []

/-- Capped table merge keeping at most `cap` entries at every step. -/
def mergeMaxTableCapped (cap : ℕ) (l : List (ProperDPState × ℕ)) : List (ProperDPState × ℕ) :=
  l.foldl (fun acc e ↦ (mergeMaxEntry acc e).take cap) []

/-- Equation lemma for `mergeMaxTableCapped`. -/
theorem mergeMaxTableCapped_eq (cap : ℕ) (l : List (ProperDPState × ℕ)) :
    mergeMaxTableCapped cap l = l.foldl (fun acc e ↦ (mergeMaxEntry acc e).take cap) [] := by
  unfold mergeMaxTableCapped; rfl

private lemma mergeMaxEntry_nodup {acc : List (ProperDPState × ℕ)} (hnd : (acc.map Prod.fst).Nodup)
    (entry : ProperDPState × ℕ) : ((mergeMaxEntry acc entry).map Prod.fst).Nodup := by
  unfold mergeMaxEntry
  split_ifs with hany
  · have heq : ((acc.map fun p ↦ if p.1 == entry.1 then (p.1, max p.2 entry.2) else p).map
        Prod.fst) = acc.map Prod.fst := by
      rw [List.map_map]
      refine List.map_congr_left fun p _ ↦ ?_
      dsimp only [Function.comp_def]
      split_ifs <;> rfl
    rwa [heq]
  · rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨hnd, List.nodup_singleton _, fun a ha b hb heq ↦ ?_⟩
    rw [List.mem_singleton] at hb
    subst hb; subst heq
    obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp ha
    exact hany (List.any_eq_true.mpr ⟨p, hp, beq_iff_eq.mpr hpeq⟩)

/-- Every entry in `mergeMaxEntry acc entry` came from `acc` or equals `entry`. -/
theorem mergeMaxEntry_mem_subset (acc : List (ProperDPState × ℕ)) (entry : ProperDPState × ℕ)
    {p : ProperDPState × ℕ} (hp : p ∈ mergeMaxEntry acc entry) :
    p ∈ acc ∨ p = entry := by
  unfold mergeMaxEntry at hp
  split_ifs at hp with hany
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    split_ifs with heq
    · have hqeq : q.1 = entry.1 := beq_iff_eq.mp heq
      rcases le_total q.2 entry.2 with hle | hle
      · right; rw [max_eq_right hle, hqeq]
      · left; rw [max_eq_left hle]; exact hq
    · exact Or.inl hq
  · rcases List.mem_append.mp hp with hp1 | hp2
    · exact Or.inl hp1
    · rw [List.mem_singleton] at hp2; exact Or.inr hp2

private lemma mergeMaxEntry_length_ge (acc : List (ProperDPState × ℕ)) (entry : ProperDPState × ℕ) :
    acc.length ≤ (mergeMaxEntry acc entry).length := by
  unfold mergeMaxEntry
  split_ifs <;> simp

private lemma mergeMaxEntry_ge_existing (acc : List (ProperDPState × ℕ)) (entry : ProperDPState × ℕ)
    {st : ProperDPState} {v : ℕ} (hmem : (st, v) ∈ acc) :
    ∃ v', (st, v') ∈ mergeMaxEntry acc entry ∧ v ≤ v' := by
  unfold mergeMaxEntry
  split_ifs with hany
  · refine ⟨if st == entry.1 then max v entry.2 else v, ?_, by split_ifs <;> omega⟩
    exact List.mem_map.mpr ⟨(st, v), hmem, by split_ifs <;> rfl⟩
  · exact ⟨v, List.mem_append_left _ hmem, le_rfl⟩

private lemma mergeMaxEntry_ge_new (acc : List (ProperDPState × ℕ)) (entry : ProperDPState × ℕ) :
    ∃ v', (entry.1, v') ∈ mergeMaxEntry acc entry ∧ entry.2 ≤ v' := by
  unfold mergeMaxEntry
  split_ifs with hany
  · obtain ⟨q, hq, hqeq⟩ := List.any_eq_true.mp hany
    have hq1 : q.1 = entry.1 := beq_iff_eq.mp hqeq
    refine ⟨max q.2 entry.2, ?_, le_max_right _ _⟩
    refine List.mem_map.mpr ⟨q, hq, ?_⟩
    simp [hq1]
  · exact ⟨entry.2, List.mem_append_right _ (List.mem_singleton.mpr rfl), le_rfl⟩

/-- `mergeMaxTable l` has duplicate-free state keys. -/
theorem mergeMaxTable_nodup (l : List (ProperDPState × ℕ)) :
    ((mergeMaxTable l).map Prod.fst).Nodup := by
  have haux : ∀ (xs acc : List (ProperDPState × ℕ)), (acc.map Prod.fst).Nodup →
      ((xs.foldl mergeMaxEntry acc).map Prod.fst).Nodup := by
    intro xs
    induction xs with
    | nil => intro acc h; exact h
    | cons x rest ih =>
      intro acc h
      exact ih _ (mergeMaxEntry_nodup h x)
  exact haux l [] List.nodup_nil

/-- Every `(st, v)` in `mergeMaxTable l` is an actual element of `l`. -/
theorem mergeMaxTable_subset {l : List (ProperDPState × ℕ)} {p : ProperDPState × ℕ}
    (hp : p ∈ mergeMaxTable l) : p ∈ l := by
  have haux : ∀ (xs acc : List (ProperDPState × ℕ)),
      p ∈ xs.foldl mergeMaxEntry acc → p ∈ acc ∨ p ∈ xs := by
    intro xs
    induction xs with
    | nil => intro acc h; exact Or.inl h
    | cons x rest ih =>
      intro acc h
      rcases ih (mergeMaxEntry acc x) h with h1 | h2
      · rcases mergeMaxEntry_mem_subset acc x h1 with ha | rfl
        · exact Or.inl ha
        · exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ h2)
  rcases haux l [] hp with h | h
  · simp at h
  · exact h

/-- Every `(st, v) ∈ mergeMaxTableCapped cap l` is an element of `l`, and its length is `≤ cap`. -/
theorem mergeMaxTableCapped_spec (cap : ℕ) (l : List (ProperDPState × ℕ)) :
    (mergeMaxTableCapped cap l).length ≤ cap ∧ ∀ p ∈ mergeMaxTableCapped cap l, p ∈ l := by
  have haux : ∀ (xs acc : List (ProperDPState × ℕ)),
      acc.length ≤ cap → (∀ p ∈ acc, p ∈ l) → (∀ p ∈ xs, p ∈ l) →
      (xs.foldl (fun a e ↦ (mergeMaxEntry a e).take cap) acc).length ≤ cap ∧
      ∀ p ∈ xs.foldl (fun a e ↦ (mergeMaxEntry a e).take cap) acc, p ∈ l := by
    intro xs
    induction xs with
    | nil => intro acc hlen hacc _; exact ⟨hlen, hacc⟩
    | cons x rest ih =>
      intro acc _ hacc hxs
      refine ih ((mergeMaxEntry acc x).take cap) (List.length_take_le _ _) (fun p hp ↦ ?_)
        (fun p hp ↦ hxs p (List.mem_cons_of_mem _ hp))
      rcases mergeMaxEntry_mem_subset acc x (List.mem_of_mem_take hp) with h1 | rfl
      · exact hacc p h1
      · exact hxs p List.mem_cons_self
  exact haux l [] (Nat.zero_le _) (by simp) (fun _ h ↦ h)

/-- When `(mergeMaxTable l).length ≤ cap`, `mergeMaxTableCapped cap l = mergeMaxTable l`. -/
theorem mergeMaxTableCapped_eq_of_length_le (cap : ℕ) (l : List (ProperDPState × ℕ))
    (hle : (mergeMaxTable l).length ≤ cap) :
    mergeMaxTableCapped cap l = mergeMaxTable l := by
  have hmono : ∀ (xs acc : List (ProperDPState × ℕ)),
      acc.length ≤ (xs.foldl mergeMaxEntry acc).length := by
    intro xs
    induction xs with
    | nil => intro acc; exact le_rfl
    | cons x rest ih =>
      intro acc
      exact (mergeMaxEntry_length_ge acc x).trans (ih (mergeMaxEntry acc x))
  have haux : ∀ (xs acc : List (ProperDPState × ℕ)),
      (xs.foldl mergeMaxEntry acc).length ≤ cap →
      xs.foldl (fun a e ↦ (mergeMaxEntry a e).take cap) acc = xs.foldl mergeMaxEntry acc := by
    intro xs
    induction xs with
    | nil => intro acc _; rfl
    | cons x rest ih =>
      intro acc hcap
      simp only [List.foldl_cons] at hcap ⊢
      have hlen1 : (mergeMaxEntry acc x).length ≤ cap :=
        (hmono rest (mergeMaxEntry acc x)).trans hcap
      rw [List.take_of_length_le hlen1]
      exact ih (mergeMaxEntry acc x) hcap
  exact haux l [] hle

/-- Every `(st, v) ∈ l` is dominated by an entry `(st, v') ∈ mergeMaxTable l` with `v ≤ v'`. -/
theorem exists_ge_mem_mergeMaxTable {l : List (ProperDPState × ℕ)} {st : ProperDPState} {v : ℕ}
    (hmem : (st, v) ∈ l) : ∃ v', (st, v') ∈ mergeMaxTable l ∧ v ≤ v' := by
  have hpres : ∀ (xs acc : List (ProperDPState × ℕ)) (s : ProperDPState) (w : ℕ),
      (s, w) ∈ acc → ∃ w', (s, w') ∈ xs.foldl mergeMaxEntry acc ∧ w ≤ w' := by
    intro xs
    induction xs with
    | nil => intro acc s w h; exact ⟨w, h, le_rfl⟩
    | cons x rest ih =>
      intro acc s w h
      obtain ⟨w1, hw1, hle1⟩ := mergeMaxEntry_ge_existing acc x h
      obtain ⟨w2, hw2, hle2⟩ := ih (mergeMaxEntry acc x) s w1 hw1
      exact ⟨w2, hw2, hle1.trans hle2⟩
  have haux : ∀ (xs acc : List (ProperDPState × ℕ)),
      (st, v) ∈ xs → ∃ v', (st, v') ∈ xs.foldl mergeMaxEntry acc ∧ v ≤ v' := by
    intro xs
    induction xs with
    | nil => intro _ h; simp at h
    | cons x rest ih =>
      intro acc h
      rcases List.mem_cons.mp h with rfl | hrest
      · obtain ⟨v1, hv1, hle1⟩ := mergeMaxEntry_ge_new acc (st, v)
        obtain ⟨v2, hv2, hle2⟩ := hpres rest (mergeMaxEntry acc (st, v)) st v1 hv1
        exact ⟨v2, hv2, hle1.trans hle2⟩
      · exact ih (mergeMaxEntry acc x) hrest
  exact haux l [] hmem

/-- One boundary step of the Section 3 DP across slot `t`. -/
def properDPStep (jobs : List Job) (K m : ℕ) (hasPrev : Bool) (hPrev t : ℤ)
    (table : List (ProperDPState × ℕ)) : List (ProperDPState × ℕ) :=
  let subs := sublistsUpTo m (eligibleAtSlot jobs K t)
  let raw := table.flatMap fun entry ↦
    subs.flatMap fun X ↦ properStepOne jobs K m hasPrev hPrev t entry.1 entry.2 X
  mergeMaxTable raw

/-- Capped boundary step of the Section 3 DP across slot `t`. -/
def properDPStepCapped (jobs : List Job) (K m cap : ℕ) (hasPrev : Bool) (hPrev t : ℤ)
    (table : List (ProperDPState × ℕ)) : List (ProperDPState × ℕ) :=
  let subs := sublistsUpToCapped m cap (eligibleAtSlot jobs K t)
  let raw := table.flatMap fun entry ↦
    subs.flatMap fun X ↦ properStepOne jobs K m hasPrev hPrev t entry.1 entry.2 X
  mergeMaxTableCapped cap raw

/-- Equation lemma for `properDPStepCapped`. -/
theorem properDPStepCapped_eq (jobs : List Job) (K m cap : ℕ) (hasPrev : Bool) (hPrev t : ℤ)
    (table : List (ProperDPState × ℕ)) :
    properDPStepCapped jobs K m cap hasPrev hPrev t table =
      mergeMaxTableCapped cap (table.flatMap fun entry ↦
        (sublistsUpToCapped m cap (eligibleAtSlot jobs K t)).flatMap fun X ↦
          properStepOne jobs K m hasPrev hPrev t entry.1 entry.2 X) := by
  unfold properDPStepCapped; rfl

/-- Full left-to-right DP scan over the sorted canonical slot list `slots`. -/
def properDPTable (jobs : List Job) (K m : ℕ) (slots : List ℤ) : List (ProperDPState × ℕ) :=
  slots.zipIdx.foldl
    (fun tbl tk ↦ properDPStep jobs K m (decide (0 < tk.2)) (slots.getD (tk.2 - 1) 0) tk.1 tbl)
    [(⟨[], 0, 0⟩, 0)]

/-- Prefix DP table after scanning the first `k` slots of `slots`. -/
def properDPTablePrefix (jobs : List Job) (K m : ℕ) (slots : List ℤ) (k : ℕ) :
    List (ProperDPState × ℕ) :=
  (slots.zipIdx.take k).foldl
    (fun tbl tk ↦ properDPStep jobs K m (decide (0 < tk.2)) (slots.getD (tk.2 - 1) 0) tk.1 tbl)
    [(⟨[], 0, 0⟩, 0)]

/-- Capped left-to-right DP scan over `slots` keeping at most `cap` entries at every step. -/
def properDPTableCapped (jobs : List Job) (K m cap : ℕ) (slots : List ℤ) :
    List (ProperDPState × ℕ) :=
  slots.zipIdx.foldl
    (fun tbl tk ↦
      properDPStepCapped jobs K m cap (decide (0 < tk.2)) (slots.getD (tk.2 - 1) 0) tk.1 tbl)
    ([(⟨[], 0, 0⟩, 0)].take cap)

/-- Equation lemma for `properDPTableCapped`. -/
theorem properDPTableCapped_eq (jobs : List Job) (K m cap : ℕ) (slots : List ℤ) :
    properDPTableCapped jobs K m cap slots =
      slots.zipIdx.foldl
        (fun tbl tk ↦
          properDPStepCapped jobs K m cap (decide (0 < tk.2)) (slots.getD (tk.2 - 1) 0) tk.1 tbl)
        ([(⟨[], 0, 0⟩, 0)].take cap) := by
  unfold properDPTableCapped; rfl

/-- Complete Section 3 dynamic programming algorithm computing the exact maximum weighted
throughput on a proper family of intervals. -/
def properDP (jobs : List Job) (K m : ℕ) : ℕ :=
  let m' := min m jobs.length
  if m' = 0 || K = 0 then 0
  else
    let jobs' := sortProperJobs jobs
    let slots := sortedCanonicalSlots jobs' K
    let finalTbl := (properDPTable jobs' K m' slots).filter fun p ↦ p.1.carried.isEmpty
    finalTbl.foldl (fun best p ↦ max best p.2) 0

/-- Capped evaluator of `properDP` with unary table cap `cap` for `XP` membership. -/
def properDPCapped (x : DecisionInstance) (cap : ℕ) : ℕ :=
  let jobs := x.inst.jobs
  let K := x.inst.budget
  let m' := min x.inst.capacity jobs.length
  if m' = 0 || K = 0 then 0
  else
    let jobs' := sortProperJobs jobs
    let slots := sortedCanonicalSlots jobs' K
    let finalTbl := (properDPTableCapped jobs' K m' cap slots).filter fun p ↦ p.1.carried.isEmpty
    finalTbl.foldl (fun best p ↦ max best p.2) 0

/-- Equation lemma for `properDPCapped`. -/
theorem properDPCapped_eq (x : DecisionInstance) (cap : ℕ) :
    properDPCapped x cap =
      if decide (min x.inst.capacity x.inst.jobs.length = 0) || decide (x.inst.budget = 0) then 0
      else
        ((properDPTableCapped (sortProperJobs x.inst.jobs) x.inst.budget
          (min x.inst.capacity x.inst.jobs.length) cap
          (sortedCanonicalSlots (sortProperJobs x.inst.jobs) x.inst.budget)).filter
          fun p ↦ p.1.carried.isEmpty).foldl (fun best p ↦ max best p.2) 0 := by
  unfold properDPCapped; rfl

/-! ### Equation lemmas and cap-equivalence for `ProperDPCorrect.lean` and `ProperXP.lean` -/

/-- Base equation `k = 0` for `properDPTablePrefix`. -/
theorem properDPTablePrefix_zero (jobs : List Job) (K m : ℕ) (slots : List ℤ) :
    properDPTablePrefix jobs K m slots 0 = [(⟨[], 0, 0⟩, 0)] := by
  simp [properDPTablePrefix]

/-- Step equation `k → k + 1` for `properDPTablePrefix`. -/
theorem properDPTablePrefix_succ (jobs : List Job) (K m : ℕ) (slots : List ℤ) {k : ℕ}
    (hk : k < slots.length) :
    properDPTablePrefix jobs K m slots (k + 1) =
      properDPStep jobs K m (decide (0 < k)) (slots.getD (k - 1) 0) slots[k]
        (properDPTablePrefix jobs K m slots k) := by
  have htake : slots.zipIdx.take (k + 1) = slots.zipIdx.take k ++ [(slots[k], k)] := by
    have hlt : k < slots.zipIdx.length := by simpa using hk
    rw [List.take_succ_eq_append_getElem hlt]; simp
  unfold properDPTablePrefix
  rw [htake, List.foldl_append]; simp

/-- Unfolding equation for `properDPStep`. -/
theorem properDPStep_eq (jobs : List Job) (K m : ℕ) (hasPrev : Bool) (hPrev t : ℤ)
    (table : List (ProperDPState × ℕ)) :
    properDPStep jobs K m hasPrev hPrev t table =
      mergeMaxTable (table.flatMap fun entry ↦
        (sublistsUpTo m (eligibleAtSlot jobs K t)).flatMap fun X ↦
          properStepOne jobs K m hasPrev hPrev t entry.1 entry.2 X) := by
  unfold properDPStep; rfl

/-- `properDPTable` coincides with `properDPTablePrefix` at `k = slots.length`. -/
theorem properDPTable_eq_prefix (jobs : List Job) (K m : ℕ) (slots : List ℤ) :
    properDPTable jobs K m slots = properDPTablePrefix jobs K m slots slots.length := by
  unfold properDPTable properDPTablePrefix
  have hlen : slots.zipIdx.length = slots.length := List.length_zipIdx
  rw [← hlen, List.take_length]

/-- Every prefix table `properDPTablePrefix` has duplicate-free state keys. -/
theorem properDPTablePrefix_nodup (jobs : List Job) (K m : ℕ) (slots : List ℤ)
    {k : ℕ} (hk : k ≤ slots.length) :
    ((properDPTablePrefix jobs K m slots k).map Prod.fst).Nodup := by
  cases k with
  | zero => rw [properDPTablePrefix_zero]; simp
  | succ k =>
    rw [properDPTablePrefix_succ _ _ _ _ (by omega), properDPStep_eq]
    exact mergeMaxTable_nodup _

/-- Unfolding equation for `properDP` in the non-trivial regime `0 < min m jobs.length` and
`0 < K`. -/
theorem properDP_eq_of_pos (jobs : List Job) (K m : ℕ)
    (hm : 0 < min m jobs.length) (hK : 0 < K) :
    properDP jobs K m =
      let m' := min m jobs.length
      let jobs' := sortProperJobs jobs
      let slots := sortedCanonicalSlots jobs' K
      ((properDPTable jobs' K m' slots).filter fun p ↦ p.1.carried.isEmpty).foldl
        (fun best p ↦ max best p.2) 0 := by
  unfold properDP
  dsimp only
  have hf : (decide (min m jobs.length = 0) || decide (K = 0)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [hf, Bool.false_eq_true, ↓reduceIte]

/-- `properDP` vanishes when `min m jobs.length = 0` or `K = 0`. -/
theorem properDP_eq_zero_of_zero (jobs : List Job) (K m : ℕ)
    (h : min m jobs.length = 0 ∨ K = 0) :
    properDP jobs K m = 0 := by
  unfold properDP
  dsimp only
  have ht : (decide (min m jobs.length = 0) || decide (K = 0)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]; exact h
  simp only [ht, ↓reduceIte]

/-- Exact cap-equivalence: if `cap ≥ 1`, `cap ≥ (n + 1) ^ m'`, and `cap` bounds the length of every
uncapped prefix table, then `properDPCapped x cap = properDP x.inst.jobs x.inst.budget
x.inst.capacity`. -/
theorem properDPCapped_eq_of_ge (x : DecisionInstance) (cap : ℕ)
    (h1 : 1 ≤ cap)
    (hsub : (x.inst.jobs.length + 1) ^ (min x.inst.capacity x.inst.jobs.length) ≤ cap)
    (htbl : ∀ k ≤ (sortedCanonicalSlots (sortProperJobs x.inst.jobs) x.inst.budget).length,
      (properDPTablePrefix (sortProperJobs x.inst.jobs) x.inst.budget
        (min x.inst.capacity x.inst.jobs.length)
        (sortedCanonicalSlots (sortProperJobs x.inst.jobs) x.inst.budget) k).length ≤ cap) :
    properDPCapped x cap = properDP x.inst.jobs x.inst.budget x.inst.capacity := by
  unfold properDPCapped properDP
  dsimp only
  split_ifs with htriv
  · rfl
  · set jobs' := sortProperJobs x.inst.jobs
    set K := x.inst.budget
    set m' := min x.inst.capacity x.inst.jobs.length
    set slots := sortedCanonicalSlots jobs' K
    have hjlen : jobs'.length = x.inst.jobs.length := (insertSort_perm properLe _).length_eq
    have hpref : ∀ k ≤ slots.length,
        (slots.zipIdx.take k).foldl
          (fun tbl tk ↦ properDPStepCapped jobs' K m' cap
            (decide (0 < tk.2)) (slots.getD (tk.2 - 1) 0) tk.1 tbl)
          ([(⟨[], 0, 0⟩, 0)].take cap) =
        properDPTablePrefix jobs' K m' slots k := by
      intro k hk
      induction k with
      | zero =>
        have h1' : ([(⟨[], 0, 0⟩, 0)] : List (ProperDPState × ℕ)).length ≤ cap := by simpa using h1
        simp [properDPTablePrefix_zero, List.take_of_length_le h1']
      | succ k ih =>
        have htake : slots.zipIdx.take (k + 1) =
            slots.zipIdx.take k ++ [(slots[k]'(by omega), k)] := by
          have hlt : k < slots.zipIdx.length := by simpa using hk
          rw [List.take_succ_eq_append_getElem hlt]; simp
        rw [htake, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil,
          properDPTablePrefix_succ _ _ _ _ (by omega)]
        unfold properDPStepCapped properDPStep
        dsimp only
        have helig_len :
            (eligibleAtSlot jobs' K (slots[k]'(by omega))).length ≤ x.inst.jobs.length :=
          (eligibleAtSlot_spec jobs' K _).2.trans hjlen.le
        have hsubs_eq : sublistsUpToCapped m' cap (eligibleAtSlot jobs' K (slots[k]'(by omega))) =
            sublistsUpTo m' (eligibleAtSlot jobs' K (slots[k]'(by omega))) :=
          sublistsUpToCapped_eq_of_le m' cap _
            ((Nat.pow_le_pow_left (Nat.add_le_add_right helig_len 1) m').trans hsub)
        rw [hsubs_eq]
        have hlen_next := htbl (k + 1) hk
        rw [properDPTablePrefix_succ _ _ _ _ (by omega), properDPStep_eq] at hlen_next
        exact mergeMaxTableCapped_eq_of_length_le cap _ hlen_next
    have hfull : properDPTableCapped jobs' K m' cap slots = properDPTable jobs' K m' slots := by
      rw [properDPTable_eq_prefix]
      have hlen : slots.zipIdx.length = slots.length := List.length_zipIdx
      simpa only [properDPTableCapped, ← hlen, List.take_length] using hpref slots.length le_rfl
    rw [hfull]

end Papers.arxiv_2608_29418
