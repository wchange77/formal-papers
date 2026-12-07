module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Fu, Yumei Huo, Hairong Zhao, "Streaming
   Algorithms for Multitasking Scheduling with Shared Processing", arXiv:2204.01970,
   https://arxiv.org/abs/2204.01970. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01970.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Small-Job Scheduler for Step 3 and Second-Pass Streaming

Implements the $O(1)$-per-job online small-job scheduler (`SmallSchedState`, `initSmallSchedState`,
`smallSchedStepT`, `runSmallSchedAuxT`) used in Algorithm 1 Step 3 (`main.tex:224-232`) and Pass 2
of the two-pass streaming algorithms (Theorems 5 & 8 and Corollary 6, `main.tex:431-451, 583-598`).

## Main definitions

* `SmallSchedState`, `initSmallSchedState`, `smallSchedStepT`, `runSmallSchedAuxT`,
  `smallSchedSpaceWords`.

## Main results

* `smallSchedStepT_time_le`: each job takes at most `4` ticks (`O(1)` worst-case time).
* `runSmallSchedAuxT_time_le`: full pass over `n` jobs takes at most `5 * n + 1` ticks.
* `smallSchedStepT_space_le`, `initSmallSchedState_space_le`: working space stays bounded by
  `2 * |JS| + 2 * m + 1`.
* `runSmallSched_makespan_le`: the emitted assignment has makespan at most
  `t + ⌈(m - 1) / m₁⌉ * (1 / e₀) * sBound`.
-/

public section

namespace Papers.arxiv_2204_01970

open Finset
open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.Scheduling (load)

/-! ### Bounded working state and `O(1)`-per-job step -/

/-- Bounded working state for scheduling small jobs in a single pass (used by Algorithm 1 Step 3
and Pass 2 of the two-pass streaming algorithms). -/
@[ext]
structure SmallSchedState (m : ℕ) where
  /-- Remaining `(jobIdx, machine)` assignments for large jobs, sorted by `jobIdx`. -/
  remLarge : List (ℕ × Fin m)
  /-- Open machines with strictly positive remaining slack `(i, A_i(t) - curLoad_i)`. -/
  openStack : List (Fin m × ℝ)
  /-- Count of overflow small jobs assigned so far. -/
  ovfCount : ℕ

/-- Initialize `SmallSchedState` after Pass 1 / Step 2 in `O(m)` time. -/
noncomputable def initSmallSchedState {m : ℕ} (cfg : MachineConfig m) (t : ℝ)
    (largeAssign : List (ℕ × Fin m)) (largeLoads : Fin m → ℝ) : SmallSchedState m where
  remLarge := largeAssign
  openStack := (List.finRange m).filterMap fun i =>
    let rem := (cfg.machines i).capacity t - largeLoads i
    if 0 < rem then some (i, rem) else none
  ovfCount := 0

/-- Unfolding identity for `initSmallSchedState`. -/
theorem initSmallSchedState_eq {m : ℕ} (cfg : MachineConfig m) (t : ℝ)
    (largeAssign : List (ℕ × Fin m)) (largeLoads : Fin m → ℝ) :
    initSmallSchedState cfg t largeAssign largeLoads =
      { remLarge := largeAssign
        openStack := (List.finRange m).filterMap fun i =>
          let rem := (cfg.machines i).capacity t - largeLoads i
          if 0 < rem then some (i, rem) else none
        ovfCount := 0 } := by rfl

/-- Helper handling a small job `(pj)` against `st.openStack` in `≤ 4` ticks. -/
noncomputable def smallSchedStepSmallT {m : ℕ} (m₁ : ℕ) (hm₁ : 0 < m₁) (hle : m₁ ≤ m)
    (st : SmallSchedState m) (pj : ℝ) : TimeM ℕ (Fin m × SmallSchedState m) :=
  match st.openStack with
  | [] => ⟨(⟨0, lt_of_lt_of_le hm₁ hle⟩, st), 1⟩
  | (i, rem) :: restO =>
    if pj < rem then
      ⟨(i, { st with openStack := (i, rem - pj) :: restO }), 3⟩
    else if pj = rem then
      ⟨(i, { st with openStack := restO }), 3⟩
    else
      ⟨(⟨st.ovfCount % m₁, lt_of_lt_of_le (Nat.mod_lt _ hm₁) hle⟩,
        { st with openStack := restO, ovfCount := st.ovfCount + 1 }), 4⟩

/-- Process a single job `(idx, pj)` in Pass 2 / Step 3 in universal `O(1)` time (`≤ 4` ticks),
emitting its machine assignment and updating the bounded `SmallSchedState`. -/
noncomputable def smallSchedStepT {m : ℕ} (m₁ : ℕ) (hm₁ : 0 < m₁) (hle : m₁ ≤ m)
    (st : SmallSchedState m) (idx : ℕ) (pj : ℝ) : TimeM ℕ (Fin m × SmallSchedState m) :=
  match st.remLarge with
  | (j, mi) :: restL =>
    if j == idx then
      ⟨(mi, { st with remLarge := restL }), 2⟩
    else
      smallSchedStepSmallT m₁ hm₁ hle st pj
  | [] => smallSchedStepSmallT m₁ hm₁ hle st pj

private theorem smallSchedStepSmallT_time_le {m : ℕ} (m₁ : ℕ) (hm₁ : 0 < m₁) (hle : m₁ ≤ m)
    (st : SmallSchedState m) (pj : ℝ) :
    (smallSchedStepSmallT m₁ hm₁ hle st pj).time ≤ 4 := by
  unfold smallSchedStepSmallT
  cases ho : st.openStack with
  | nil => simp
  | cons hd tl =>
    rcases hd with ⟨i, rem⟩
    by_cases h1 : pj < rem
    · simp [h1]
    · by_cases h2 : pj = rem <;> simp [h1, h2]

/-- Every single job step of `smallSchedStepT` takes at most `4` ticks (`O(1)` worst-case time,
independent of `n`, `ñ`, and `m`). -/
theorem smallSchedStepT_time_le {m : ℕ} (m₁ : ℕ) (hm₁ : 0 < m₁) (hle : m₁ ≤ m)
    (st : SmallSchedState m) (idx : ℕ) (pj : ℝ) :
    (smallSchedStepT m₁ hm₁ hle st idx pj).time ≤ 4 := by
  unfold smallSchedStepT
  cases hL : st.remLarge with
  | nil => exact smallSchedStepSmallT_time_le m₁ hm₁ hle st pj
  | cons hdL tlL =>
    rcases hdL with ⟨j, mi⟩
    by_cases hjeq : (j == idx) = true
    · simp [hjeq]
    · simp only [hjeq]
      exact smallSchedStepSmallT_time_le m₁ hm₁ hle st pj

/-- Run `smallSchedStepT` across a stream `jobs : List ℝ` starting at stream index `idx` in
`TimeM ℕ`, emitting the machine assignment list and final state. -/
noncomputable def runSmallSchedAuxT {m : ℕ} (m₁ : ℕ) (hm₁ : 0 < m₁) (hle : m₁ ≤ m) :
    SmallSchedState m → ℕ → List ℝ → TimeM ℕ (List (Fin m) × SmallSchedState m)
  | st, _, [] => ⟨([], st), 1⟩
  | st, idx, pj :: rest => do
    let step ← smallSchedStepT m₁ hm₁ hle st idx pj
    let tail ← runSmallSchedAuxT m₁ hm₁ hle step.2 (idx + 1) rest
    ⟨(step.1 :: tail.1, tail.2), 1⟩

/-- Empty-stream unfolding equation for `runSmallSchedAuxT`. -/
theorem runSmallSchedAuxT_nil {m : ℕ} (m₁ : ℕ) (hm₁ : 0 < m₁) (hle : m₁ ≤ m)
    (st : SmallSchedState m) (idx : ℕ) :
    runSmallSchedAuxT m₁ hm₁ hle st idx [] = ⟨([], st), 1⟩ := by rfl

/-- Cons unfolding equation for `runSmallSchedAuxT`. -/
theorem runSmallSchedAuxT_cons {m : ℕ} (m₁ : ℕ) (hm₁ : 0 < m₁) (hle : m₁ ≤ m)
    (st : SmallSchedState m) (idx : ℕ) (pj : ℝ) (rest : List ℝ) :
    runSmallSchedAuxT m₁ hm₁ hle st idx (pj :: rest) = (do
      let step ← smallSchedStepT m₁ hm₁ hle st idx pj
      let tail ← runSmallSchedAuxT m₁ hm₁ hle step.2 (idx + 1) rest
      ⟨(step.1 :: tail.1, tail.2), 1⟩) := by rfl

/-- Length of emitted schedule matches the number of jobs. -/
theorem runSmallSchedAuxT_length {m : ℕ} (m₁ : ℕ) (hm₁ : 0 < m₁) (hle : m₁ ≤ m)
    (st : SmallSchedState m) (idx : ℕ) (jobs : List ℝ) :
    (runSmallSchedAuxT m₁ hm₁ hle st idx jobs).ret.1.length = jobs.length := by
  induction jobs generalizing st idx with
  | nil => rfl
  | cons pj rest ih =>
    simp only [runSmallSchedAuxT, TimeM.ret_bind, List.length_cons]
    exact congrArg Nat.succ (ih _ _)

/-- Total time of `runSmallSchedAuxT` is at most `5 * jobs.length + 1` (`O(n)`). -/
theorem runSmallSchedAuxT_time_le {m : ℕ} (m₁ : ℕ) (hm₁ : 0 < m₁) (hle : m₁ ≤ m)
    (st : SmallSchedState m) (idx : ℕ) (jobs : List ℝ) :
    (runSmallSchedAuxT m₁ hm₁ hle st idx jobs).time ≤ 5 * jobs.length + 1 := by
  induction jobs generalizing st idx with
  | nil => simp [runSmallSchedAuxT]
  | cons pj rest ih =>
    simp only [runSmallSchedAuxT, TimeM.time_bind, List.length_cons]
    have h1 := smallSchedStepT_time_le m₁ hm₁ hle st idx pj
    have h2 := ih (smallSchedStepT m₁ hm₁ hle st idx pj).ret.2 (idx + 1)
    omega

/-- Working space (in words) of `SmallSchedState`: remaining large-job assignments, open-machine
slack stack, and scalar overflow counter. -/
def smallSchedSpaceWords {m : ℕ} (st : SmallSchedState m) : ℕ :=
  2 * st.remLarge.length + 2 * st.openStack.length + 1

/-- Unfolding identity for `smallSchedSpaceWords`. -/
theorem smallSchedSpaceWords_eq {m : ℕ} (st : SmallSchedState m) :
    smallSchedSpaceWords st = 2 * st.remLarge.length + 2 * st.openStack.length + 1 := by rfl

private theorem smallSchedStepSmallT_space_le {m : ℕ} (m₁ : ℕ) (hm₁ : 0 < m₁) (hle : m₁ ≤ m)
    (st : SmallSchedState m) (pj : ℝ) :
    smallSchedSpaceWords (smallSchedStepSmallT m₁ hm₁ hle st pj).ret.2 ≤
      smallSchedSpaceWords st := by
  unfold smallSchedStepSmallT smallSchedSpaceWords
  cases ho : st.openStack with
  | nil => simp [ho]
  | cons hd tl =>
    rcases hd with ⟨i, rem⟩
    by_cases h1 : pj < rem
    · simp [h1]
    · by_cases h2 : pj = rem
      · simp [h2]
      · simp [h1, h2]

/-- Space of `SmallSchedState` never increases during Pass 2. -/
theorem smallSchedStepT_space_le {m : ℕ} (m₁ : ℕ) (hm₁ : 0 < m₁) (hle : m₁ ≤ m)
    (st : SmallSchedState m) (idx : ℕ) (pj : ℝ) :
    smallSchedSpaceWords (smallSchedStepT m₁ hm₁ hle st idx pj).ret.2 ≤
      smallSchedSpaceWords st := by
  unfold smallSchedStepT
  cases hL : st.remLarge with
  | nil => exact smallSchedStepSmallT_space_le m₁ hm₁ hle st pj
  | cons hdL tlL =>
    rcases hdL with ⟨j, mi⟩
    by_cases hjeq : (j == idx) = true
    · simp only [hjeq, ↓reduceIte, smallSchedSpaceWords, hL, List.length_cons]
      omega
    · simp only [hjeq]
      exact smallSchedStepSmallT_space_le m₁ hm₁ hle st pj

private theorem filterMap_length_le {α β : Type*} (f : α → Option β) (l : List α) :
    (l.filterMap f).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filterMap_cons, List.length_cons]
    cases f a <;> simp <;> omega

/-- Initial working space of `initSmallSchedState` is at most `2 * |JS| + 2 * m + 1`. -/
theorem initSmallSchedState_space_le {m : ℕ} (cfg : MachineConfig m) (t : ℝ)
    (largeAssign : List (ℕ × Fin m)) (largeLoads : Fin m → ℝ) :
    smallSchedSpaceWords (initSmallSchedState cfg t largeAssign largeLoads) ≤
      2 * largeAssign.length + 2 * m + 1 := by
  have hlen : (initSmallSchedState cfg t largeAssign largeLoads).openStack.length ≤ m := by
    simpa [initSmallSchedState, List.length_finRange] using
      filterMap_length_le (fun i =>
        let rem := (cfg.machines i).capacity t - largeLoads i
        if 0 < rem then some (i, rem) else none) (List.finRange m)
  dsimp only [smallSchedSpaceWords, initSmallSchedState] at hlen ⊢
  omega

/-! ### Invariant and makespan bound for `runSmallSchedAuxT` -/

private theorem mem_of_lookup_eq_some {α β : Type*} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k : α} {v : β} (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.lookup] at h
    by_cases hka : (k == a) = true
    · simp only [hka, Option.some.injEq] at h
      have h1 : k = a := beq_iff_eq.1 hka
      subst h1; subst h; simp
    · simp only [Bool.not_eq_true] at hka
      simp only [hka] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem lookup_eq_none_of_not_mem {α β : Type*} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k : α} (h : k ∉ l.map Prod.fst) : l.lookup k = none := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    have hne : k ≠ a := fun heq => h (by simp [heq])
    have hnt : k ∉ tl.map Prod.fst := fun hm => h (by simp [hm])
    simp [List.lookup, beq_eq_false_iff_ne.2 hne, ih hnt]

private theorem mem_zipIdx_bounds {α : Type*} {l : List α} {idx : ℕ} {p : α × ℕ}
    (hp : p ∈ List.zipIdx l idx) : p.1 ∈ l ∧ idx ≤ p.2 := by
  induction l generalizing idx with
  | nil => simp at hp
  | cons a tl ih =>
    simp only [List.zipIdx_cons, List.mem_cons] at hp
    rcases hp with rfl | htl
    · exact ⟨by simp, le_rfl⟩
    · obtain ⟨h1, h2⟩ := ih htl
      exact ⟨List.mem_cons_of_mem _ h1, by omega⟩

private theorem smallSchedStepSmallT_ovf_le {m : ℕ} (m₁ : ℕ) (hm₁ : 0 < m₁) (hle : m₁ ≤ m)
    (st : SmallSchedState m) (pj : ℝ) :
    st.ovfCount ≤ (smallSchedStepSmallT m₁ hm₁ hle st pj).ret.2.ovfCount := by
  unfold smallSchedStepSmallT
  cases ho : st.openStack with
  | nil => exact le_rfl
  | cons hd tl =>
    rcases hd with ⟨i, rem⟩
    by_cases h1 : pj < rem
    · simp [h1]
    · by_cases h2 : pj = rem <;> simp [h1, h2]

private theorem runSmallSchedAuxT_ovf_le {m : ℕ} (m₁ : ℕ) (hm₁ : 0 < m₁) (hle : m₁ ≤ m)
    (st : SmallSchedState m) (idx : ℕ) (jobs : List ℝ) :
    st.ovfCount ≤ (runSmallSchedAuxT m₁ hm₁ hle st idx jobs).ret.2.ovfCount := by
  induction jobs generalizing st idx with
  | nil => exact le_rfl
  | cons a tl ih =>
    simp only [runSmallSchedAuxT, TimeM.ret_bind]
    have h1 : st.ovfCount ≤ (smallSchedStepT m₁ hm₁ hle st idx a).ret.2.ovfCount := by
      unfold smallSchedStepT
      cases hL : st.remLarge with
      | nil => exact smallSchedStepSmallT_ovf_le m₁ hm₁ hle st a
      | cons hdL tlL =>
        rcases hdL with ⟨j, mi⟩
        by_cases hjeq : (j == idx) = true
        · simp [hjeq]
        · simp only [hjeq]
          exact smallSchedStepSmallT_ovf_le m₁ hm₁ hle st a
    exact h1.trans (ih _ _)

private def countModRange (m₁ i lo hi : ℕ) : ℕ :=
  ((List.range (hi - lo)).filter fun d => (lo + d) % m₁ == i).length

private theorem countModRange_succ_start (m₁ i lo hi : ℕ) (hle : lo < hi) :
    countModRange m₁ i lo hi =
      countModRange m₁ i (lo + 1) hi + if lo % m₁ = i then 1 else 0 := by
  unfold countModRange
  have hlen : hi - lo = (hi - (lo + 1)) + 1 := by omega
  rw [hlen, List.range_succ_eq_map, List.filter_cons, List.filter_map]
  have hfilt : ((List.range (hi - (lo + 1))).filter
      ((fun d => (lo + d) % m₁ == i) ∘ Nat.succ)).length =
      ((List.range (hi - (lo + 1))).filter (fun d => (lo + 1 + d) % m₁ == i)).length := by
    congr 1; congr 1; funext d; simp only [Function.comp_apply]
    rw [show lo + (d + 1) = lo + 1 + d by omega]
  by_cases hmod : lo % m₁ = i
  · simp [hmod, hfilt]
  · simp [hmod, hfilt]

private theorem countModRange_le_ceil {m m₁ : ℕ} (hm₁ : 0 < m₁) (i : ℕ) {r : ℕ} (hr : r ≤ m - 1) :
    countModRange m₁ i 0 r ≤ Nat.ceil (((m - 1 : ℕ) : ℝ) / (m₁ : ℝ)) := by
  rw [nat_ceil_div_eq hm₁]
  have hle : countModRange m₁ i 0 r ≤ (r + m₁ - 1) / m₁ := by
    suffices ∀ k : ℕ, countModRange m₁ i 0 k ≤ (k + m₁ - 1) / m₁ from this r
    intro k
    have hbij : countModRange m₁ i 0 k = ((Finset.range k).filter fun d => d % m₁ = i).card := by
      unfold countModRange
      rw [Nat.sub_zero]
      have hndf : ((List.range k).filter fun d => (0 + d) % m₁ == i).Nodup :=
        List.nodup_range.filter _
      rw [← List.toFinset_card_of_nodup hndf]
      congr 1
      ext x
      simp
    rw [hbij]
    by_cases hi : i < m₁
    · let f : ℕ → ℕ := fun d => d / m₁
      have hinj : Set.InjOn f ((Finset.range k).filter fun d => d % m₁ = i) := by
        intro a ha b hb hab
        have ha' : a % m₁ = i := (Finset.mem_filter.1 ha).2
        have hb' : b % m₁ = i := (Finset.mem_filter.1 hb).2
        have hda := Nat.div_add_mod a m₁
        have hdb := Nat.div_add_mod b m₁
        dsimp only [f] at hab
        rw [hab, ha'] at hda
        omega
      have hmaps : Set.MapsTo f ((Finset.range k).filter fun d => d % m₁ = i)
          (Finset.range ((k + m₁ - 1) / m₁)) := by
        intro d hd
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hd ⊢
        rcases hd with ⟨hdk, hdmod⟩
        dsimp only [f]
        have hdm := Nat.div_add_mod d m₁
        have hcomm : m₁ * (d / m₁) = d / m₁ * m₁ := Nat.mul_comm _ _
        have hdiv : (d / m₁ + 1) * m₁ ≤ k + m₁ - 1 := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have hq := (Nat.le_div_iff_mul_le hm₁).2 hdiv
        omega
      have hcard := Finset.card_le_card_of_injOn f hmaps hinj
      simpa using hcard
    · have hempty : (Finset.range k).filter (fun d => d % m₁ = i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro d _ hmod
        have := Nat.mod_lt d hm₁
        omega
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  exact hle.trans (Nat.div_le_div_right (by omega))

private theorem runSmallSchedAuxT_inv {m : ℕ} (cfg : MachineConfig m) (sBound : ℝ)
    (hsBound : 0 ≤ sBound)
    (st : SmallSchedState m) (idx : ℕ) (jobs : List ℝ)
    (hpos : ∀ x ∈ jobs, 0 < x)
    (hsortedL : (st.remLarge.map Prod.fst).Pairwise (· < ·))
    (hgeL : ∀ x ∈ st.remLarge, idx ≤ x.1 ∧ x.1 < idx + jobs.length)
    (hsmallBound : ∀ (d : ℕ) (hd : d < jobs.length),
      (∀ x ∈ st.remLarge, x.1 ≠ idx + d) → jobs[d] ≤ sBound)
    (hndO : (st.openStack.map Prod.fst).Nodup)
    (hposO : ∀ x ∈ st.openStack, 0 < x.2)
    (hslack : (st.openStack.map Prod.snd).sum ≥
      (List.zipIdx jobs idx).foldr
        (fun p acc => if st.remLarge.any (fun x => x.1 == p.2) then acc else p.1 + acc) 0)
    (hstrict : 0 < st.ovfCount →
      (st.openStack.map Prod.snd).sum >
        (List.zipIdx jobs idx).foldr
          (fun p acc => if st.remLarge.any (fun x => x.1 == p.2) then acc else p.1 + acc) 0)
    (hcap_cnt : st.openStack.length + st.ovfCount ≤ m) :
    let res := runSmallSchedAuxT cfg.m₁ cfg.m₁_pos cfg.m₁_le st idx jobs
    res.ret.2.ovfCount ≤ m - 1 ∧
    (∀ i : Fin m,
      let assignedLoad :=
        (List.zip res.ret.1 jobs).foldr
          (fun p acc => if p.1 = i then p.2 + acc else acc) 0
      let largeAssignedLoad :=
        (List.zip (List.zipIdx jobs idx) res.ret.1).foldr
          (fun p acc =>
            if st.remLarge.any (fun x => x.1 == p.1.2) ∧ p.2 = i then p.1.1 + acc else acc) 0
      let initSlack :=
        match st.openStack.lookup i with
        | some rem => rem
        | none => 0
      assignedLoad ≤
        largeAssignedLoad + initSlack +
          (if i.val < cfg.m₁ then
            (countModRange cfg.m₁ i.val st.ovfCount res.ret.2.ovfCount : ℝ) * sBound
           else 0)) ∧
    (∀ (k : ℕ) (hk : k < jobs.length) (mi : Fin m),
      (idx + k, mi) ∈ st.remLarge →
      res.ret.1[k]'(by rw [runSmallSchedAuxT_length]; exact hk) = mi) := by
  induction jobs generalizing st idx with
  | nil =>
    simp only [runSmallSchedAuxT, List.zipIdx_nil, List.foldr_nil,
      List.zip_nil_right] at hslack hstrict ⊢
    have hovf : st.ovfCount ≤ m - 1 := by
      by_cases hz : st.ovfCount = 0
      · omega
      · have hgt := hstrict (Nat.pos_of_ne_zero hz)
        have hlen_pos : 0 < st.openStack.length := by
          cases ho : st.openStack with
          | nil => simp [ho] at hgt
          | cons _ _ => simp
        omega
    refine ⟨hovf, fun i => ?_, fun k hk => by cases hk⟩
    have hslack_nn : 0 ≤ match st.openStack.lookup i with | some rem => rem | none => 0 := by
      cases hl : st.openStack.lookup i with
      | none => exact le_rfl
      | some rem => exact le_of_lt (hposO (i, rem) (mem_of_lookup_eq_some hl))
    have hovf_nn : 0 ≤ if i.val < cfg.m₁ then
        (countModRange cfg.m₁ i.val st.ovfCount st.ovfCount : ℝ) * sBound else 0 := by
      split_ifs <;> positivity
    linarith
  | cons pj rest ih =>
    have hpj : 0 < pj := hpos pj (by simp)
    have hrest_pos : ∀ x ∈ rest, 0 < x := fun x hx => hpos x (by simp [hx])
    have hnot_in_tail : ∀ (hdL : ℕ × Fin m) (tlL : List (ℕ × Fin m)),
        st.remLarge = hdL :: tlL → ∀ x ∈ tlL, x.1 ≠ idx := by
      intro hdL tlL hEq x hx
      have hcons := hsortedL
      rw [hEq, List.map_cons, List.pairwise_cons] at hcons
      have hge_hd := (hgeL hdL (by simp [hEq])).1
      have hlt_x : hdL.1 < x.1 := hcons.1 x.1 (List.mem_map_of_mem hx)
      omega
    have hzip_step :
        (List.zipIdx (pj :: rest) idx).foldr
          (fun p acc => if st.remLarge.any (fun x => x.1 == p.2) then acc else p.1 + acc) 0 =
        (if st.remLarge.any (fun x => x.1 == idx) then 0 else pj) +
        (List.zipIdx rest (idx + 1)).foldr
          (fun p acc => if st.remLarge.any (fun x => x.1 == p.2) then acc else p.1 + acc) 0 := by
      simp only [List.zipIdx_cons, List.foldr_cons]
      split_ifs <;> ring
    have hsum_tail_eq : ∀ (hdL : ℕ × Fin m) (tlL : List (ℕ × Fin m)),
        st.remLarge = hdL :: tlL → hdL.1 = idx →
        (List.zipIdx rest (idx + 1)).foldr
          (fun p acc => if st.remLarge.any (fun x => x.1 == p.2) then acc else p.1 + acc) 0 =
        (List.zipIdx rest (idx + 1)).foldr
          (fun p acc => if tlL.any (fun x => x.1 == p.2) then acc else p.1 + acc) 0 := by
      intro hdL tlL hEq hhd
      have hcongr : ∀ (l : List (ℝ × ℕ)), (∀ p ∈ l, idx + 1 ≤ p.2) →
          l.foldr (fun p acc =>
            if st.remLarge.any (fun x => x.1 == p.2) then acc else p.1 + acc) 0 =
          l.foldr (fun p acc =>
            if tlL.any (fun x => x.1 == p.2) then acc else p.1 + acc) 0 := by
        intro l hl
        induction l with
        | nil => rfl
        | cons a tl ihl =>
          simp only [List.foldr_cons]
          have ha : idx + 1 ≤ a.2 := hl a (by simp)
          have hne : (hdL.1 == a.2) = false := beq_eq_false_iff_ne.2 (by omega)
          have hhead : st.remLarge.any (fun x => x.1 == a.2) = tlL.any (fun x => x.1 == a.2) := by
            rw [hEq, List.any_cons, hne, Bool.false_or]
          rw [hhead, ihl (fun p hp => hl p (by simp [hp]))]
      exact hcongr (List.zipIdx rest (idx + 1)) (fun p hp => (mem_zipIdx_bounds hp).2)
    have hnot_large_case :
        (∀ x ∈ st.remLarge, x.1 ≠ idx) →
        smallSchedStepT cfg.m₁ cfg.m₁_pos cfg.m₁_le st idx pj =
          smallSchedStepSmallT cfg.m₁ cfg.m₁_pos cfg.m₁_le st pj →
        let res := runSmallSchedAuxT cfg.m₁ cfg.m₁_pos cfg.m₁_le st idx (pj :: rest)
        res.ret.2.ovfCount ≤ m - 1 ∧
        (∀ i : Fin m,
          let assignedLoad :=
            (List.zip res.ret.1 (pj :: rest)).foldr
              (fun p acc => if p.1 = i then p.2 + acc else acc) 0
          let largeAssignedLoad :=
            (List.zip (List.zipIdx (pj :: rest) idx) res.ret.1).foldr
              (fun p acc =>
                if st.remLarge.any (fun x => x.1 == p.1.2) ∧ p.2 = i then p.1.1 + acc else acc) 0
          let initSlack :=
            match st.openStack.lookup i with
            | some rem => rem
            | none => 0
          assignedLoad ≤
            largeAssignedLoad + initSlack +
              (if i.val < cfg.m₁ then
                (countModRange cfg.m₁ i.val st.ovfCount res.ret.2.ovfCount : ℝ) * sBound
               else 0)) ∧
        (∀ (k : ℕ) (hk : k < (pj :: rest).length) (mi : Fin m),
          (idx + k, mi) ∈ st.remLarge →
          res.ret.1[k]'(by rw [runSmallSchedAuxT_length]; exact hk) = mi) := by
      intro hnoneL hstep_small
      have hany_false : st.remLarge.any (fun x => x.1 == idx) = false := by
        simp only [List.any_eq_false, beq_iff_eq]
        exact hnoneL
      have hpj_small : pj ≤ sBound := hsmallBound 0 (by simp) (by simpa using hnoneL)
      have hgeL' : ∀ x ∈ st.remLarge, idx + 1 ≤ x.1 ∧ x.1 < (idx + 1) + rest.length := by
        intro x hx
        have h1 := hgeL x hx
        have h2 := hnoneL x hx
        simp only [List.length_cons] at h1
        omega
      have htail_nn : 0 ≤ (List.zipIdx rest (idx + 1)).foldr
          (fun p acc => if st.remLarge.any (fun x => x.1 == p.2) then acc else p.1 + acc) 0 := by
        have haux : ∀ (l : List (ℝ × ℕ)), (∀ p ∈ l, 0 ≤ p.1) →
            0 ≤ l.foldr (fun p acc =>
              if st.remLarge.any (fun x => x.1 == p.2) then acc else p.1 + acc) 0 := by
          intro l hl
          induction l with
          | nil => exact le_rfl
          | cons a tl ihl =>
            simp only [List.foldr_cons]
            split_ifs
            · exact ihl (fun p hp => hl p (by simp [hp]))
            · exact add_nonneg (hl a (by simp)) (ihl (fun p hp => hl p (by simp [hp])))
        exact haux (List.zipIdx rest (idx + 1)) (fun p hp =>
          le_of_lt (hrest_pos p.1 (mem_zipIdx_bounds hp).1))
      rw [hzip_step, hany_false] at hslack hstrict
      simp only [Bool.false_eq_true, ↓reduceIte] at hslack hstrict
      cases ho : st.openStack with
      | nil =>
        simp only [ho, List.map_nil, List.sum_nil] at hslack
        linarith
      | cons top restO =>
        rcases top with ⟨iTop, remTop⟩
        have hrem_pos : 0 < remTop := hposO (iTop, remTop) (by simp [ho])
        have hndO_cons := hndO
        rw [ho, List.map_cons, List.nodup_cons] at hndO_cons
        have hiTop_not_rest : iTop ∉ restO.map Prod.fst := hndO_cons.1
        have hnd_restO : (restO.map Prod.fst).Nodup := hndO_cons.2
        have hlookup_top : ((iTop, remTop) :: restO).lookup iTop = some remTop := by
          simp [List.lookup]
        have hlookup_other : ∀ i, i ≠ iTop →
            ((iTop, remTop) :: restO).lookup i = restO.lookup i := by
          intro i hne
          simp [List.lookup, beq_eq_false_iff_ne.2 hne]
        have hsumO : (st.openStack.map Prod.snd).sum = remTop + (restO.map Prod.snd).sum := by
          simp [ho]
        have hsmallB' : ∀ (d : ℕ) (hd : d < rest.length),
            (∀ x ∈ st.remLarge, x.1 ≠ idx + 1 + d) → rest[d] ≤ sBound :=
          fun d hd hne => hsmallBound (d + 1) (by simp; omega) (fun x hx => by
            have := hne x hx; omega)
        by_cases hlt_rem : pj < remTop
        · let st' : SmallSchedState m := { st with openStack := (iTop, remTop - pj) :: restO }
          have hstep' :
              (smallSchedStepT cfg.m₁ cfg.m₁_pos cfg.m₁_le st idx pj).ret = (iTop, st') := by
            rw [hstep_small]; simp [smallSchedStepSmallT, ho, hlt_rem, st']
          have hrec := ih st' (idx + 1) hrest_pos hsortedL hgeL' hsmallB'
            (by simpa [st', ho] using hndO)
            (fun x hx => by
              rcases List.mem_cons.1 hx with rfl | hx'
              · linarith
              · exact hposO x (by simp [ho, hx']))
            (by simp only [st', List.map_cons, List.sum_cons]; linarith)
            (fun hovf => by
              have hs := hstrict hovf
              simp only [st', List.map_cons, List.sum_cons]; linarith)
            (by simpa [st', ho] using hcap_cnt)
          rcases hrec with ⟨hovf_le, hload_le, hlarge_ok⟩
          simp only [runSmallSchedAuxT, TimeM.ret_bind, hstep']
          refine ⟨hovf_le, fun i => ?_, fun k hk mi hmem => ?_⟩
          · simp only [List.zip_cons_cons, List.zipIdx_cons, List.foldr_cons, hany_false,
              Bool.false_eq_true, false_and, ↓reduceIte]
            have hi := hload_le i
            dsimp only [st'] at hi
            by_cases hii : iTop = i
            · subst hii
              have hl' : ((iTop, remTop - pj) :: restO).lookup iTop = some (remTop - pj) := by
                simp [List.lookup]
              rw [hlookup_top]
              rw [hl'] at hi
              simp only [↓reduceIte]
              linarith
            · have hl' : ((iTop, remTop - pj) :: restO).lookup i = restO.lookup i := by
                simp [List.lookup, beq_eq_false_iff_ne.2 (Ne.symm hii)]
              rw [hlookup_other i (Ne.symm hii)]
              rw [hl'] at hi
              simp only [hii, ↓reduceIte]
              exact hi
          · cases k with
            | zero => exfalso; exact hnoneL (idx, mi) (by simpa using hmem) rfl
            | succ k' =>
              have hk' : k' < rest.length := by simpa using hk
              have hmem' : (idx + 1 + k', mi) ∈ st'.remLarge := by
                simpa [st', Nat.add_assoc, Nat.add_comm 1 k'] using hmem
              simpa using hlarge_ok k' hk' mi hmem'
        · by_cases heq_rem : pj = remTop
          · let st' : SmallSchedState m := { st with openStack := restO }
            have hstep' :
                (smallSchedStepT cfg.m₁ cfg.m₁_pos cfg.m₁_le st idx pj).ret = (iTop, st') := by
              rw [hstep_small]; simp [smallSchedStepSmallT, ho, heq_rem, st']
            have hrec := ih st' (idx + 1) hrest_pos hsortedL hgeL' hsmallB'
              hnd_restO (fun x hx => by
                dsimp only [st'] at hx
                exact hposO x (by simp [ho, hx]))
              (by dsimp only [st']; linarith)
              (fun hovf => by have hs := hstrict hovf; dsimp only [st']; linarith)
              (by simp only [st', ho, List.length_cons] at hcap_cnt ⊢; omega)
            rcases hrec with ⟨hovf_le, hload_le, hlarge_ok⟩
            simp only [runSmallSchedAuxT, TimeM.ret_bind, hstep']
            refine ⟨hovf_le, fun i => ?_, fun k hk mi hmem => ?_⟩
            · simp only [List.zip_cons_cons, List.zipIdx_cons, List.foldr_cons, hany_false,
                Bool.false_eq_true, false_and, ↓reduceIte]
              have hi := hload_le i
              dsimp only [st'] at hi
              by_cases hii : iTop = i
              · subst hii
                have hl' : restO.lookup iTop = none := lookup_eq_none_of_not_mem hiTop_not_rest
                rw [hlookup_top]
                rw [hl'] at hi
                simp only [↓reduceIte]
                linarith
              · rw [hlookup_other i (Ne.symm hii)]
                simp only [hii, ↓reduceIte]
                exact hi
            · cases k with
              | zero => exfalso; exact hnoneL (idx, mi) (by simpa using hmem) rfl
              | succ k' =>
                have hk' : k' < rest.length := by simpa using hk
                have hmem' : (idx + 1 + k', mi) ∈ st'.remLarge := by
                  simpa [st', Nat.add_assoc, Nat.add_comm 1 k'] using hmem
                simpa using hlarge_ok k' hk' mi hmem'
          · have hgt_rem : remTop < pj := lt_of_le_of_ne (le_of_not_gt hlt_rem) (Ne.symm heq_rem)
            let ovfM : Fin m :=
              ⟨st.ovfCount % cfg.m₁, lt_of_lt_of_le (Nat.mod_lt _ cfg.m₁_pos) cfg.m₁_le⟩
            let st' : SmallSchedState m :=
              { st with openStack := restO, ovfCount := st.ovfCount + 1 }
            have hstep' :
                (smallSchedStepT cfg.m₁ cfg.m₁_pos cfg.m₁_le st idx pj).ret = (ovfM, st') := by
              rw [hstep_small]; simp [smallSchedStepSmallT, ho, hlt_rem, heq_rem, ovfM, st']
            have hrec := ih st' (idx + 1) hrest_pos hsortedL hgeL' hsmallB'
              hnd_restO (fun x hx => by
                dsimp only [st'] at hx
                exact hposO x (by simp [ho, hx]))
              (by dsimp only [st']; linarith)
              (fun _ => by dsimp only [st']; linarith)
              (by simp only [st', ho, List.length_cons] at hcap_cnt ⊢; omega)
            rcases hrec with ⟨hovf_le, hload_le, hlarge_ok⟩
            simp only [runSmallSchedAuxT, TimeM.ret_bind, hstep']
            refine ⟨hovf_le, fun i => ?_, fun k hk mi hmem => ?_⟩
            · simp only [List.zip_cons_cons, List.zipIdx_cons, List.foldr_cons, hany_false,
                Bool.false_eq_true, false_and, ↓reduceIte]
              have hi := hload_le i
              have hovf_lt : st.ovfCount <
                  (runSmallSchedAuxT cfg.m₁ cfg.m₁_pos cfg.m₁_le
                    st' (idx + 1) rest).ret.2.ovfCount := by
                have hle_ovf := runSmallSchedAuxT_ovf_le cfg.m₁ cfg.m₁_pos cfg.m₁_le
                  st' (idx + 1) rest
                have hst_ovf : st'.ovfCount = st.ovfCount + 1 := rfl
                omega
              have hcnt_step := countModRange_succ_start cfg.m₁ i.val st.ovfCount
                (runSmallSchedAuxT cfg.m₁ cfg.m₁_pos cfg.m₁_le st' (idx + 1) rest).ret.2.ovfCount
                hovf_lt
              have hslack_le :
                  (match restO.lookup i with | some rem => rem | none => 0) ≤
                  (match ((iTop, remTop) :: restO).lookup i with
                    | some rem => rem | none => 0) := by
                by_cases hii : i = iTop
                · subst hii
                  rw [lookup_eq_none_of_not_mem hiTop_not_rest, hlookup_top]
                  exact le_of_lt hrem_pos
                · rw [hlookup_other i hii]
              dsimp only [st'] at hi
              by_cases hovf_eq : ovfM = i
              · have hi_lt : i.val < cfg.m₁ := by
                  rw [← hovf_eq]; exact Nat.mod_lt _ cfg.m₁_pos
                have hmod_eq : st.ovfCount % cfg.m₁ = i.val := by
                  simpa [ovfM, Fin.ext_iff] using hovf_eq
                rw [ite_eq_left hovf_eq, ite_eq_left hi_lt, hcnt_step, ite_eq_left hmod_eq]
                rw [ite_eq_left hi_lt] at hi
                push_cast
                linarith
              · have hmod_ne : st.ovfCount % cfg.m₁ ≠ i.val := fun h => hovf_eq (Fin.ext h)
                rw [ite_eq_right hovf_eq, hcnt_step, ite_eq_right hmod_ne, add_zero]
                split_ifs at hi ⊢ <;> linarith
            · cases k with
              | zero => exfalso; exact hnoneL (idx, mi) (by simpa using hmem) rfl
              | succ k' =>
                have hk' : k' < rest.length := by simpa using hk
                have hmem' : (idx + 1 + k', mi) ∈ st'.remLarge := by
                  simpa [st', Nat.add_assoc, Nat.add_comm 1 k'] using hmem
                simpa using hlarge_ok k' hk' mi hmem'
    rcases (show st.remLarge = [] ∨ ∃ hd tl, st.remLarge = hd :: tl by
        cases st.remLarge <;> simp) with hL | ⟨⟨j, mi0⟩, tlL, hL⟩
    · exact hnot_large_case (fun _ h => by simp [hL] at h) (by simp [smallSchedStepT, hL])
    · by_cases hhd : j = idx
      · let st' : SmallSchedState m := { st with remLarge := tlL }
        have hstep' : (smallSchedStepT cfg.m₁ cfg.m₁_pos cfg.m₁_le st idx pj).ret = (mi0, st') := by
          simp [smallSchedStepT, hL, hhd, st']
        have hsorted_cons := hsortedL
        rw [hL, List.map_cons, List.pairwise_cons] at hsorted_cons
        have hsorted_tl : (tlL.map Prod.fst).Pairwise (· < ·) := hsorted_cons.2
        have hge_tl : ∀ x ∈ tlL, idx + 1 ≤ x.1 ∧ x.1 < (idx + 1) + rest.length := by
          intro x hx
          have h1 := hgeL x (by simp [hL, hx])
          have hlt := hsorted_cons.1 x.1 (List.mem_map_of_mem hx)
          simp only [List.length_cons] at h1
          omega
        have hany_true : st.remLarge.any (fun x => x.1 == idx) = true := by
          simp [hL, hhd]
        rw [hzip_step, hany_true, hsum_tail_eq (j, mi0) tlL hL hhd] at hslack hstrict
        simp only [↓reduceIte, zero_add] at hslack hstrict
        have hrec := ih st' (idx + 1) hrest_pos hsorted_tl hge_tl
          (fun d hd hne => hsmallBound (d + 1) (by simp; omega) (fun x hx => by
            rw [hL] at hx
            rcases List.mem_cons.1 hx with rfl | hx'
            · omega
            · have := hne x hx'; omega))
          hndO hposO hslack hstrict hcap_cnt
        rcases hrec with ⟨hovf_le, hload_le, hlarge_ok⟩
        simp only [runSmallSchedAuxT, TimeM.ret_bind, hstep']
        refine ⟨hovf_le, fun i => ?_, fun k hk mi hmem => ?_⟩
        · simp only [List.zip_cons_cons, List.zipIdx_cons, List.foldr_cons, hany_true, true_and]
          have hi := hload_le i
          have htail_large_eq :
              (List.zip (List.zipIdx rest (idx + 1))
                (runSmallSchedAuxT cfg.m₁ cfg.m₁_pos cfg.m₁_le st' (idx + 1) rest).ret.1).foldr
                (fun p acc =>
                  if st.remLarge.any (fun x => x.1 == p.1.2) ∧ p.2 = i
                  then p.1.1 + acc else acc) 0 =
              (List.zip (List.zipIdx rest (idx + 1))
                (runSmallSchedAuxT cfg.m₁ cfg.m₁_pos cfg.m₁_le st' (idx + 1) rest).ret.1).foldr
                (fun p acc =>
                  if tlL.any (fun x => x.1 == p.1.2) ∧ p.2 = i
                  then p.1.1 + acc else acc) 0 := by
            have hcongr : ∀ (l : List ((ℝ × ℕ) × Fin m)), (∀ p ∈ l, idx + 1 ≤ p.1.2) →
                l.foldr (fun p acc =>
                  if st.remLarge.any (fun x => x.1 == p.1.2) ∧ p.2 = i
                  then p.1.1 + acc else acc) 0 =
                l.foldr (fun p acc =>
                  if tlL.any (fun x => x.1 == p.1.2) ∧ p.2 = i
                  then p.1.1 + acc else acc) 0 := by
              intro l hl
              induction l with
              | nil => rfl
              | cons a tl ihl =>
                simp only [List.foldr_cons]
                have ha : idx + 1 ≤ a.1.2 := hl a (by simp)
                have hne : (j == a.1.2) = false := beq_eq_false_iff_ne.2 (by omega)
                have hhead : st.remLarge.any (fun x => x.1 == a.1.2) =
                    tlL.any (fun x => x.1 == a.1.2) := by
                  rw [hL, List.any_cons, hne, Bool.false_or]
                rw [hhead, ihl (fun p hp => hl p (by simp [hp]))]
            exact hcongr _ (fun p hp => (mem_zipIdx_bounds (List.of_mem_zip hp).1).2)
          rw [htail_large_eq]
          dsimp only [st'] at hi
          by_cases hmi : mi0 = i
          · rw [ite_eq_left hmi, ite_eq_left hmi]; linarith
          · rw [ite_eq_right hmi, ite_eq_right hmi]; exact hi
        · cases k with
          | zero =>
            rw [hL] at hmem
            rcases List.mem_cons.1 hmem with hhead | htail
            · have : mi = mi0 := by simpa using congrArg Prod.snd hhead
              simp [this]
            · exfalso; exact hnot_in_tail (j, mi0) tlL hL (idx + 0, mi) htail (by simp)
          | succ k' =>
            rw [hL] at hmem
            rcases List.mem_cons.1 hmem with hhead | htail
            · exfalso
              have : idx + (k' + 1) = j := by simpa using congrArg Prod.fst hhead
              omega
            · have hk' : k' < rest.length := by simpa using hk
              have hmem' : (idx + 1 + k', mi) ∈ st'.remLarge := by
                simpa [st', Nat.add_assoc, Nat.add_comm 1 k'] using htail
              simpa using hlarge_ok k' hk' mi hmem'
      · have hnoneL : ∀ x ∈ st.remLarge, x.1 ≠ idx := by
          intro x hx
          rw [hL] at hx
          rcases List.mem_cons.1 hx with rfl | hx'
          · exact hhd
          · exact hnot_in_tail (j, mi0) tlL hL x hx'
        exact hnot_large_case hnoneL (by simp [smallSchedStepT, hL, beq_eq_false_iff_ne.2 hhd])

private theorem foldr_zip_eq_load {m : ℕ} (jobs : List ℝ) (asgn : List (Fin m))
    (hlen : asgn.length = jobs.length) (i : Fin m) :
    (List.zip asgn jobs).foldr (fun p acc => if p.1 = i then p.2 + acc else acc) 0 =
      load (fun j : Fin jobs.length => jobs[j.val])
        (fun j : Fin jobs.length => asgn[j.val]'(by omega)) i := by
  rw [Cslib.Algorithms.Lean.Scheduling.load_def, Finset.sum_filter]
  induction jobs generalizing asgn with
  | nil =>
    cases asgn with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons pj rest ih =>
    cases asgn with
    | nil => simp at hlen
    | cons mi restA =>
      have hlen' : restA.length = rest.length := by simpa using hlen
      simp only [List.zip_cons_cons, List.foldr_cons, List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      rw [ih restA hlen']
      by_cases hmi : mi = i <;> simp [hmi]

/-- Complete Step 3 / Pass 2 theorem: running `runSmallSchedAuxT` from `initSmallSchedState`
produces a valid assignment of all jobs whose `assignmentMakespan` is bounded by
`t + ⌈(m - 1) / m₁⌉ * (1 / e₀) * sBound` (`main.tex:252`). -/
theorem runSmallSched_makespan_le {m : ℕ} (cfg : MachineConfig m) (jobs : List ℝ)
    (hpos : ∀ x ∈ jobs, 0 < x) {t sBound : ℝ} (ht : 0 ≤ t) (hsBound : 0 ≤ sBound)
    (largeAssign : List (ℕ × Fin m))
    (hsortedL : (largeAssign.map Prod.fst).Pairwise (· < ·))
    (hltL : ∀ x ∈ largeAssign, x.1 < jobs.length)
    (hsmallBound : ∀ (j : ℕ) (hj : j < jobs.length),
      (∀ x ∈ largeAssign, x.1 ≠ j) → jobs[j] ≤ sBound)
    (largeLoads : Fin m → ℝ)
    (hlargeLoads_eq : ∀ i : Fin m,
      largeLoads i = ∑ j : Fin jobs.length with (j.val, i) ∈ largeAssign, jobs[j.val])
    (hcond_a : jobs.sum ≤ cfg.totalCapacity t)
    (hcond_b : ∀ i : Fin m, largeLoads i ≤ (cfg.machines i).capacity t) :
    let st0 := initSmallSchedState cfg t largeAssign largeLoads
    let res := runSmallSchedAuxT cfg.m₁ cfg.m₁_pos cfg.m₁_le st0 0 jobs
    let σ : Fin jobs.length → Fin m := fun j =>
      res.ret.1[j.val]'(by rw [runSmallSchedAuxT_length]; exact j.isLt)
    assignmentMakespan cfg (fun j : Fin jobs.length => jobs[j.val]) σ ≤
      t + (Nat.ceil (((m - 1 : ℕ) : ℝ) / (cfg.m₁ : ℝ)) : ℝ) * (1 / cfg.e₀) * sBound := by
  set st0 := initSmallSchedState cfg t largeAssign largeLoads
  set res := runSmallSchedAuxT cfg.m₁ cfg.m₁_pos cfg.m₁_le st0 0 jobs
  set p : Fin jobs.length → ℝ := fun j => jobs[j.val]
  set σ : Fin jobs.length → Fin m := fun j =>
    res.ret.1[j.val]'(by rw [runSmallSchedAuxT_length]; exact j.isLt)
  have hslack_sum : (st0.openStack.map Prod.snd).sum =
      cfg.totalCapacity t - ∑ i : Fin m, largeLoads i := by
    have haux : ∀ (ms : List (Fin m)),
        ((ms.filterMap fun i =>
            let rem := (cfg.machines i).capacity t - largeLoads i
            if 0 < rem then some (i, rem) else none).map Prod.snd).sum =
        (ms.map fun i => (cfg.machines i).capacity t - largeLoads i).sum := by
      intro ms
      induction ms with
      | nil => simp
      | cons i tl ihms =>
        simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
        have hnn : 0 ≤ (cfg.machines i).capacity t - largeLoads i := sub_nonneg.2 (hcond_b i)
        by_cases hp : 0 < (cfg.machines i).capacity t - largeLoads i
        · rw [ite_eq_left hp]
          simp only [List.map_cons, List.sum_cons, ihms]
        · have hz : (cfg.machines i).capacity t - largeLoads i = 0 :=
            le_antisymm (le_of_not_gt hp) hnn
          rw [ite_eq_right hp]
          linarith [ihms]
    have hfin := haux (List.finRange m)
    have hsum_fin : ((List.finRange m).map fun i =>
        (cfg.machines i).capacity t - largeLoads i).sum =
        cfg.totalCapacity t - ∑ i : Fin m, largeLoads i := by
      rw [← Fin.sum_univ_def, Finset.sum_sub_distrib, cfg.totalCapacity_eq t]
    exact hfin.trans hsum_fin
  have hsplit_sum :
      (∑ i : Fin m, largeLoads i) +
      (List.zipIdx jobs 0).foldr
        (fun q acc => if largeAssign.any (fun x => x.1 == q.2) then acc else q.1 + acc) 0 =
      jobs.sum := by
    have hfold_eq :
        (List.zipIdx jobs 0).foldr
          (fun q acc => if largeAssign.any (fun x => x.1 == q.2) then acc else q.1 + acc) 0 =
        ∑ j : Fin jobs.length,
          if largeAssign.any (fun x => x.1 == j.val) then 0 else jobs[j.val] := by
      suffices ∀ (k : ℕ) (l : List ℝ),
          (List.zipIdx l k).foldr
            (fun q acc => if largeAssign.any (fun x => x.1 == q.2) then acc else q.1 + acc) 0 =
          ∑ j : Fin l.length,
            if largeAssign.any (fun x => x.1 == k + j.val) then 0 else l[j.val] by
        simpa using this 0 jobs
      intro k l
      induction l generalizing k with
      | nil => simp
      | cons a tl ihl =>
        simp only [List.zipIdx_cons, List.foldr_cons, List.length_cons]
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.add_zero, List.getElem_cons_zero, Fin.val_succ,
          List.getElem_cons_succ]
        rw [ihl (k + 1)]
        have hcongr : ∀ j : Fin tl.length, k + 1 + j.val = k + (j.val + 1) := fun j => by omega
        simp only [hcongr]
        by_cases hc : (largeAssign.any fun x => x.1 == k) = true <;> simp [hc]
    have hlarge_sum :
        ∑ i : Fin m, largeLoads i =
        ∑ j : Fin jobs.length,
          if largeAssign.any (fun x => x.1 == j.val) then jobs[j.val] else 0 := by
      have huniq : ∀ j : Fin jobs.length, ∀ i₁ i₂ : Fin m,
          (j.val, i₁) ∈ largeAssign → (j.val, i₂) ∈ largeAssign → i₁ = i₂ := by
        intro j i₁ i₂ h1 h2
        have hnd : (largeAssign.map Prod.fst).Nodup := hsortedL.imp (fun h => ne_of_lt h)
        rw [List.mem_iff_getElem] at h1 h2
        obtain ⟨u, hu, heq1⟩ := h1
        obtain ⟨v, hv, heq2⟩ := h2
        have huv : u = v := by
          have hget : (largeAssign.map Prod.fst)[u]'(by simpa using hu) =
              (largeAssign.map Prod.fst)[v]'(by simpa using hv) := by
            simp [heq1, heq2]
          exact Fin.mk.inj ((List.nodup_iff_injective_getElem.1 hnd)
            (a₁ := ⟨u, by simpa using hu⟩) (a₂ := ⟨v, by simpa using hv⟩) hget)
        subst huv
        exact (Prod.mk.inj (heq1.symm.trans heq2)).2
      calc ∑ i : Fin m, largeLoads i
          = ∑ i : Fin m, ∑ j : Fin jobs.length,
              if (j.val, i) ∈ largeAssign then jobs[j.val] else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hlargeLoads_eq i, Finset.sum_filter]
        _ = ∑ j : Fin jobs.length, ∑ i : Fin m,
              if (j.val, i) ∈ largeAssign then jobs[j.val] else 0 :=
              Finset.sum_comm
        _ = ∑ j : Fin jobs.length,
              if largeAssign.any (fun x => x.1 == j.val) then jobs[j.val] else 0 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hex : ∃ i : Fin m, (j.val, i) ∈ largeAssign
              · obtain ⟨i0, hi0⟩ := hex
                have hany : largeAssign.any (fun x => x.1 == j.val) = true :=
                  List.any_eq_true.2 ⟨(j.val, i0), hi0, by simp⟩
                simp only [hany, ↓reduceIte]
                rw [Finset.sum_eq_single i0]
                · simp [hi0]
                · intro i _ hne
                  have hnot : (j.val, i) ∉ largeAssign := fun hi => hne (huniq j i i0 hi hi0)
                  simp [hnot]
                · intro h; exact absurd (mem_univ i0) h
              · push Not at hex
                have hany : largeAssign.any (fun x => x.1 == j.val) = false := by
                  simp only [List.any_eq_false, beq_iff_eq]
                  rintro ⟨a, b⟩ hmem rfl
                  exact hex b hmem
                simp [hany, hex]
    rw [hfold_eq, hlarge_sum, ← Finset.sum_add_distrib]
    have hsum_jobs : jobs.sum = ∑ j : Fin jobs.length, jobs[j.val] := by
      suffices ∀ l : List ℝ, l.sum = ∑ j : Fin l.length, l[j.val] from this jobs
      intro l
      induction l with
      | nil => simp
      | cons a tl ihj =>
        simp only [List.sum_cons, List.length_cons]
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
          List.getElem_cons_succ, ← ihj]
    rw [hsum_jobs]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hndO : (st0.openStack.map Prod.fst).Nodup := by
    have haux : ∀ (ms : List (Fin m)), ms.Nodup →
        ((ms.filterMap fun i =>
            let rem := (cfg.machines i).capacity t - largeLoads i
            if 0 < rem then some (i, rem) else none).map Prod.fst).Nodup := by
      intro ms hnd
      induction ms with
      | nil => simp
      | cons i tl ihms =>
        obtain ⟨hni, hnd'⟩ := List.nodup_cons.1 hnd
        simp only [List.filterMap_cons]
        split_ifs
        · simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, ihms hnd'⟩
          intro hmem
          rw [List.mem_map] at hmem
          obtain ⟨⟨k, r⟩, hkr, rfl⟩ := hmem
          rw [List.mem_filterMap] at hkr
          obtain ⟨j, hj, hopt⟩ := hkr
          split_ifs at hopt
          simp only [Option.some.injEq, Prod.mk.injEq] at hopt
          exact hni (hopt.1 ▸ hj)
        · exact ihms hnd'
    exact haux (List.finRange m) (List.nodup_finRange m)
  have hposO : ∀ x ∈ st0.openStack, 0 < x.2 := by
    intro x hx
    dsimp only [st0, initSmallSchedState] at hx
    rw [List.mem_filterMap] at hx
    obtain ⟨i, _, hi⟩ := hx
    split_ifs at hi with hgt
    simp only [Option.some.injEq] at hi
    rw [← hi]
    exact hgt
  have hinv := runSmallSchedAuxT_inv cfg sBound hsBound st0 0 jobs hpos hsortedL
    (fun x hx => ⟨Nat.zero_le _, by simpa [st0, initSmallSchedState] using hltL x hx⟩)
    (fun d hd hne => hsmallBound d hd (by simpa [st0, initSmallSchedState] using hne))
    hndO hposO
    (by
      rw [hslack_sum]
      simp only [st0, initSmallSchedState]
      linarith)
    (fun h => by simp [st0, initSmallSchedState] at h)
    (by
      have hlen : st0.openStack.length ≤ m := by
        simpa [st0, initSmallSchedState, List.length_finRange] using
          filterMap_length_le _ (List.finRange m)
      simpa [st0, initSmallSchedState] using hlen)
  rcases hinv with ⟨hovf_le, hload_le, hlarge_ok⟩
  rw [assignmentMakespan_le_iff]
  intro i
  have hlen : res.ret.1.length = jobs.length :=
    runSmallSchedAuxT_length cfg.m₁ cfg.m₁_pos cfg.m₁_le st0 0 jobs
  have hload_eq : load p σ i =
      (List.zip res.ret.1 jobs).foldr (fun q acc => if q.1 = i then q.2 + acc else acc) 0 :=
    (foldr_zip_eq_load jobs res.ret.1 hlen i).symm
  have hlarge_fold_eq :
      (List.zip (List.zipIdx jobs 0) res.ret.1).foldr
        (fun q acc =>
          if largeAssign.any (fun x => x.1 == q.1.2) ∧ q.2 = i then q.1.1 + acc else acc) 0 =
      largeLoads i := by
    have haux : ∀ (l1 : List (ℝ × ℕ)) (l2 : List (Fin m)) (hl : l2.length = l1.length),
        (List.zip l1 l2).foldr
          (fun q acc =>
            if largeAssign.any (fun x => x.1 == q.1.2) ∧ q.2 = i then q.1.1 + acc else acc) 0 =
        ∑ j : Fin l1.length,
          if largeAssign.any (fun x => x.1 == l1[j.val].2) ∧ l2[j.val]'(by omega) = i
          then l1[j.val].1 else 0 := by
      intro l1 l2 hl
      induction l1 generalizing l2 with
      | nil => cases l2 with | nil => simp | cons _ _ => simp at hl
      | cons a tl1 ihl =>
        cases l2 with
        | nil => simp at hl
        | cons b tl2 =>
          simp only [List.zip_cons_cons, List.foldr_cons, List.length_cons]
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
          rw [ihl tl2 (by simpa using hl)]
          by_cases hc : (largeAssign.any fun x => x.1 == a.2) = true ∧ b = i
          · simp only [hc, and_self, ↓reduceIte]
          · simp only [hc, ↓reduceIte, zero_add]
    rw [haux _ _ (by simp [hlen]), hlargeLoads_eq i, Finset.sum_filter]
    have hlenZ : (List.zipIdx jobs 0).length = jobs.length := List.length_zipIdx
    refine Finset.sum_bij (fun j _ => ⟨j.val, hlenZ ▸ j.isLt⟩) (fun _ _ => mem_univ _)
      (fun a₁ _ a₂ _ h => Fin.ext (by simpa using h))
      (fun b _ => ⟨⟨b.val, hlenZ.symm ▸ b.isLt⟩, mem_univ _, rfl⟩) (fun j _ => ?_)
    have hget : (List.zipIdx jobs 0)[j.val]'(j.isLt) = (jobs[j.val]'(hlenZ ▸ j.isLt), j.val) := by
      simp [List.getElem_zipIdx]
    rw [hget]
    dsimp only
    have hiff : (largeAssign.any (fun x => x.1 == j.val) ∧
        res.ret.1[j.val]'(by omega) = i) ↔ (j.val, i) ∈ largeAssign := by
      constructor
      · rintro ⟨hany, hmi⟩
        obtain ⟨⟨j', mi'⟩, hmem, hjeq⟩ := List.any_eq_true.1 hany
        have hj' : j' = j.val := beq_iff_eq.1 hjeq
        subst hj'
        have hok := hlarge_ok j.val (hlenZ ▸ j.isLt) mi'
          (by simpa [st0, initSmallSchedState] using hmem)
        have hmi_eq : mi' = i := hok.symm.trans hmi
        rwa [← hmi_eq]
      · intro hmem
        have hany : largeAssign.any (fun x => x.1 == j.val) = true :=
          List.any_eq_true.2 ⟨(j.val, i), hmem, by simp⟩
        have hok := hlarge_ok j.val (hlenZ ▸ j.isLt) i
          (by simpa [st0, initSmallSchedState] using hmem)
        exact ⟨hany, hok⟩
    by_cases hcond : (j.val, i) ∈ largeAssign
    · rw [ite_eq_left hcond, ite_eq_left (hiff.2 hcond)]
    · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond (hiff.1 h))]
  have hinit_slack_eq :
      largeLoads i + (match st0.openStack.lookup i with | some rem => rem | none => 0) =
      (cfg.machines i).capacity t := by
    have hlookup_iff : ∀ (ms : List (Fin m)), ms.Nodup → i ∈ ms →
        (ms.filterMap fun k =>
          let rem := (cfg.machines k).capacity t - largeLoads k
          if 0 < rem then some (k, rem) else none).lookup i =
        if 0 < (cfg.machines i).capacity t - largeLoads i then
          some ((cfg.machines i).capacity t - largeLoads i)
        else none := by
      intro ms hnd hmem
      induction ms with
      | nil => cases hmem
      | cons k tl ihms =>
        obtain ⟨hnk, hnd'⟩ := List.nodup_cons.1 hnd
        simp only [List.filterMap_cons]
        rcases List.mem_cons.1 hmem with rfl | hmem'
        · by_cases hgt : 0 < (cfg.machines i).capacity t - largeLoads i
          · simp [hgt]
          · simp only [hgt, ↓reduceIte]
            exact lookup_eq_none_of_not_mem fun hm => by
              rw [List.mem_map] at hm
              obtain ⟨⟨a, r⟩, har, rfl⟩ := hm
              rw [List.mem_filterMap] at har
              obtain ⟨j, hj, hjopt⟩ := har
              split_ifs at hjopt
              simp only [Option.some.injEq, Prod.mk.injEq] at hjopt
              exact hnk (hjopt.1 ▸ hj)
        · have hki : i ≠ k := fun h => hnk (h ▸ hmem')
          by_cases hgt : 0 < (cfg.machines k).capacity t - largeLoads k
          · simp only [hgt, ↓reduceIte, List.lookup, beq_eq_false_iff_ne.2 hki]
            exact ihms hnd' hmem'
          · simp only [hgt, ↓reduceIte]
            exact ihms hnd' hmem'
    have hlk := hlookup_iff (List.finRange m) (List.nodup_finRange m) (List.mem_finRange i)
    change largeLoads i + (match ((List.finRange m).filterMap _).lookup i with
      | some rem => rem | none => 0) = _
    rw [hlk]
    by_cases hgt : 0 < (cfg.machines i).capacity t - largeLoads i
    · rw [ite_eq_left hgt]; ring
    · rw [ite_eq_right hgt]
      have hge : 0 ≤ (cfg.machines i).capacity t - largeLoads i := sub_nonneg.2 (hcond_b i)
      linarith
  have hi_bound := hload_le i
  have hst0_rem : st0.remLarge = largeAssign := rfl
  have hst0_ovf : st0.ovfCount = 0 := rfl
  dsimp only at hi_bound
  rw [hst0_rem, hst0_ovf, ← hload_eq, hlarge_fold_eq] at hi_bound
  have hload_nn : 0 ≤ load p σ i := by
    rw [Cslib.Algorithms.Lean.Scheduling.load_def]
    exact Finset.sum_nonneg fun j _ => le_of_lt (hpos (jobs[j.val]) (List.getElem_mem _))
  have hadd_nn : 0 ≤ (Nat.ceil (((m - 1 : ℕ) : ℝ) / (cfg.m₁ : ℝ)) : ℝ) * (1 / cfg.e₀) * sBound := by
    have := cfg.e₀_pos; positivity
  by_cases hi_lt : i.val < cfg.m₁
  · simp only [hi_lt, ↓reduceIte] at hi_bound
    have hcnt : (countModRange cfg.m₁ i.val 0 res.ret.2.ovfCount : ℝ) ≤
        (Nat.ceil (((m - 1 : ℕ) : ℝ) / (cfg.m₁ : ℝ)) : ℝ) := by
      exact_mod_cast countModRange_le_ceil cfg.m₁_pos i.val hovf_le
    have hbound' : load p σ i ≤ (cfg.machines i).capacity t +
        (Nat.ceil (((m - 1 : ℕ) : ℝ) / (cfg.m₁ : ℝ)) : ℝ) * sBound := by
      have hmul : (countModRange cfg.m₁ i.val 0 res.ret.2.ovfCount : ℝ) * sBound ≤
          (Nat.ceil (((m - 1 : ℕ) : ℝ) / (cfg.m₁ : ℝ)) : ℝ) * sBound :=
        mul_le_mul_of_nonneg_right hcnt hsBound
      linarith
    have hinv := (cfg.shared_lower_bound i hi_lt).invCapacity_le_add_div cfg.e₀_pos
      hload_nn ht (mul_nonneg (Nat.cast_nonneg _) hsBound) hbound'
    have hrhs : t + (Nat.ceil (((m - 1 : ℕ) : ℝ) / (cfg.m₁ : ℝ)) : ℝ) * sBound / cfg.e₀ =
        t + (Nat.ceil (((m - 1 : ℕ) : ℝ) / (cfg.m₁ : ℝ)) : ℝ) * (1 / cfg.e₀) * sBound := by ring
    linarith
  · simp only [hi_lt, ↓reduceIte, add_zero] at hi_bound
    have hle_t : (cfg.machines i).invCapacity (load p σ i) ≤ t :=
      ((cfg.machines i).invCapacity_le_iff hload_nn ht).2 (by linarith)
    linarith

end Papers.arxiv_2204_01970
