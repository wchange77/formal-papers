module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Gawrychowski, Karol Pokorski,
   "Sublinear Dynamic Interval Scheduling (on one or multiple machines)", arXiv:2203.14310,
   https://arxiv.org/abs/2203.14310. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14310.Defs
import Mathlib.Tactic.Linarith

/-!
# Optimality of Greedy Interval Scheduling for One and Multiple Machines

This module proves the folklore greedy optimality theorems invoked throughout
`arXiv:2203.14310`:

- One-machine greedy optimality (`main.tex:252-256`): starting from `earliestInterval S` and
  iterating `leftmostCompatible S` produces a maximum-size pairwise compatible subset (`optIS S`).
- Multi-machine greedy optimality (`main.tex:759-765`): processing intervals in increasing finish
  order and assigning each interval to the available machine that was busy at the latest time
  produces a maximum-size `m`-machine schedule (`optISPlus m S`), proved via the exchange argument.

## Main definitions

- `machineEnd`: latest finish time of intervals assigned to a machine (`WithBot α`).
- `latestAvailMachine`: computable selection of an available machine with maximum `machineEnd`.
- `greedyISPlusStep`, `greedyISPlusList`, `greedyISPlus`: the `m`-machine greedy algorithm.

## Main results

- `greedyIS_eq_optIS`: `(greedyIS S).length = optIS S`.
- `greedyISPlus_isMultiSchedule`: `greedyISPlus m S` is a valid `m`-machine schedule.
- `greedyISPlus_eq_optISPlus`: `multiScheduleSize (greedyISPlus m S) = optISPlus m S`.
-/

public section

namespace Papers.arxiv_2203_14310

universe u

section OneMachineGreedy

variable {α : Type u} [LinearOrder α]

/-- Elements of `greedyChain S I` are pairwise separated by `finish ≤ start` in chain order. -/
theorem greedyChain_pairwise_compatible (S : Finset (Interval α)) (I : Interval α) :
    (greedyChain S I).Pairwise (fun A B => A.finish ≤ B.start) := by
  induction hcard : (S.filter (fun K => I.finish < K.finish)).card using Nat.strongRecOn
    generalizing I with
  | ind n ih =>
    cases h : leftmostCompatible S I with
    | none =>
      rw [greedyChain_of_none h]; simp
    | some J =>
      rw [greedyChain_of_some h]
      have hlt : (S.filter (fun K => J.finish < K.finish)).card < n := by
        rw [← hcard]
        have hf := leftmostCompatible_finish_lt h
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
        · intro K hK; rw [Finset.mem_filter] at hK ⊢; exact ⟨hK.1, lt_trans hf hK.2⟩
        · exact ⟨J, Finset.mem_filter.mpr ⟨leftmostCompatible_mem h, hf⟩, by simp⟩
      have hpw := ih _ hlt J rfl
      refine List.pairwise_cons.mpr ⟨?_, hpw⟩
      intro K hK
      cases hgj : greedyChain S J with
      | nil =>
        have := greedyChain_head? S J; rw [hgj] at this; cases this
      | cons hd tl =>
        have hhd : hd = J := Option.some.inj (by rw [← greedyChain_head? S J, hgj]; rfl)
        rw [hhd] at hgj
        rw [hgj] at hK hpw
        rcases List.mem_cons.mp hK with rfl | htl
        · exact leftmostCompatible_start_ge h
        · have hJK : J.finish ≤ K.start := (List.pairwise_cons.mp hpw).1 K htl
          exact le_trans (le_of_lt (leftmostCompatible_finish_lt h)) hJK

/-- All elements of `greedyChain S I` belong to `S` whenever `I ∈ S`. -/
theorem greedyChain_subset {S : Finset (Interval α)} {I : Interval α} (hI : I ∈ S) :
    ∀ K ∈ greedyChain S I, K ∈ S := by
  induction hcard : (S.filter (fun K => I.finish < K.finish)).card using Nat.strongRecOn
    generalizing I with
  | ind n ih =>
    cases h : leftmostCompatible S I with
    | none =>
      rw [greedyChain_of_none h]; simp [hI]
    | some J =>
      rw [greedyChain_of_some h]
      intro K hK
      rcases List.mem_cons.mp hK with rfl | htl
      · exact hI
      · have hlt : (S.filter (fun M => J.finish < M.finish)).card < n := by
          rw [← hcard]
          have hf := leftmostCompatible_finish_lt h
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
          · intro M hM; rw [Finset.mem_filter] at hM ⊢; exact ⟨hM.1, lt_trans hf hM.2⟩
          · exact ⟨J, Finset.mem_filter.mpr ⟨leftmostCompatible_mem h, hf⟩, by simp⟩
        exact ih _ hlt (leftmostCompatible_mem h) rfl K htl

/-- `greedyChain S I` has no duplicate elements. -/
theorem greedyChain_nodup (S : Finset (Interval α)) (I : Interval α) :
    (greedyChain S I).Nodup := by
  refine (greedyChain_pairwise_compatible S I).imp ?_
  intro A B hAB heq
  subst heq
  exact not_le_of_gt A.lt hAB

private theorem card_le_greedyChain_of_le_finish (S : Finset (Interval α)) (I : Interval α) :
    ∀ T : Finset (Interval α), T ⊆ S → IsCompatibleSet T →
      (∀ K ∈ T, I.finish ≤ K.start) → T.card + 1 ≤ (greedyChain S I).length := by
  induction hcard : (S.filter (fun K => I.finish < K.finish)).card using Nat.strongRecOn
    generalizing I with
  | ind n ih =>
    intro T hTS hTc hTst
    by_cases hTe : T = ∅
    · subst hTe; simp only [Finset.card_empty, zero_add]
      exact one_le_greedyDepth S I
    · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTe
      let K₀ := T.min' hTne
      have hK₀T : K₀ ∈ T := Finset.min'_mem T hTne
      have hK₀S : K₀ ∈ S := hTS hK₀T
      have hK₀st : I.finish ≤ K₀.start := hTst K₀ hK₀T
      cases h : leftmostCompatible S I with
      | none =>
        exact absurd hK₀st (not_le_of_gt ((leftmostCompatible_eq_none_iff.mp h) K₀ hK₀S))
      | some J =>
        rw [greedyChain_of_some h, List.length_cons]
        have hJK₀ : J ≤ K₀ := leftmostCompatible_le h hK₀S hK₀st
        have hJK₀f : J.finish ≤ K₀.finish := Interval.finish_le_of_le hJK₀
        let T' := T.erase K₀
        have hT'S : T' ⊆ S := Finset.Subset.trans (Finset.erase_subset K₀ T) hTS
        have hT'c : IsCompatibleSet T' :=
          fun A hA B hB hne => hTc (Finset.mem_of_mem_erase hA) (Finset.mem_of_mem_erase hB) hne
        have hT'st : ∀ K ∈ T', J.finish ≤ K.start := by
          intro K hK
          have hKT : K ∈ T := Finset.mem_of_mem_erase hK
          have hne : K ≠ K₀ := Finset.ne_of_mem_erase hK
          have hcompat : Compatible K₀ K := hTc hK₀T hKT hne.symm
          have hK₀leK : K₀ ≤ K := Finset.min'_le T K hKT
          rcases hcompat with h1 | h2
          · exact le_trans hJK₀f h1
          · exfalso
            have hKlt : K.finish < K₀.finish := lt_of_le_of_lt h2 K₀.lt
            exact not_lt_of_ge (Interval.finish_le_of_le hK₀leK) hKlt
        have hlt : (S.filter (fun M => J.finish < M.finish)).card < n := by
          rw [← hcard]
          have hf := leftmostCompatible_finish_lt h
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
          · intro M hM; rw [Finset.mem_filter] at hM ⊢; exact ⟨hM.1, lt_trans hf hM.2⟩
          · exact ⟨J, Finset.mem_filter.mpr ⟨leftmostCompatible_mem h, hf⟩, by simp⟩
        have hind := ih _ hlt J rfl T' hT'S hT'c hT'st
        have hcardT : T'.card + 1 = T.card := Finset.card_erase_add_one hK₀T
        omega

/-- Folklore 1-machine greedy optimality (`main.tex:252-256`): `(greedyIS S).length = optIS S`. -/
theorem greedyIS_eq_optIS (S : Finset (Interval α)) :
    (greedyIS S).length = optIS S := by
  cases h : earliestInterval S with
  | none =>
    rw [earliestInterval_eq_none_iff] at h
    subst h
    simp only [greedyIS_empty, optIS_empty, List.length_nil]
  | some I₀ =>
    rw [greedyIS_of_some h]
    apply le_antisymm
    · have hnodup := greedyChain_nodup S I₀
      have hpw := greedyChain_pairwise_compatible S I₀
      have hsub : (greedyChain S I₀).toFinset ⊆ S := by
        intro K hK
        exact greedyChain_subset (earliestInterval_mem h) K (List.mem_toFinset.mp hK)
      have hcomp : IsCompatibleSet (greedyChain S I₀).toFinset := by
        intro A hA B hB hne
        rw [Finset.mem_coe, List.mem_toFinset] at hA hB
        have hget := List.pairwise_iff_getElem.mp hpw
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hB
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact Or.inl (hget i j hi hj hij)
        · exact absurd rfl hne
        · exact Or.inr (hget j i hj hi hji)
      have hlen : (greedyChain S I₀).length = (greedyChain S I₀).toFinset.card :=
        (List.toFinset_card_of_nodup hnodup).symm
      rw [hlen]
      exact card_le_optIS hsub hcomp
    · obtain ⟨T, hTS, hTc, hTcard⟩ := exists_isCompatibleSet_card_eq_optIS S
      rw [← hTcard]
      by_cases hTe : T = ∅
      · subst hTe; simp
      · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTe
        let K₀ := T.min' hTne
        have hK₀T : K₀ ∈ T := Finset.min'_mem T hTne
        have hI₀K₀ : I₀ ≤ K₀ := earliestInterval_le h (hTS hK₀T)
        let T' := T.erase K₀
        have hT'S : T' ⊆ S := Finset.Subset.trans (Finset.erase_subset K₀ T) hTS
        have hT'c : IsCompatibleSet T' :=
          fun A hA B hB hne => hTc (Finset.mem_of_mem_erase hA) (Finset.mem_of_mem_erase hB) hne
        have hT'st : ∀ K ∈ T', I₀.finish ≤ K.start := by
          intro K hK
          have hKT : K ∈ T := Finset.mem_of_mem_erase hK
          have hne : K ≠ K₀ := Finset.ne_of_mem_erase hK
          have hcompat : Compatible K₀ K := hTc hK₀T hKT hne.symm
          have hK₀leK : K₀ ≤ K := Finset.min'_le T K hKT
          rcases hcompat with h1 | h2
          · exact le_trans (Interval.finish_le_of_le hI₀K₀) h1
          · exfalso
            have hKlt : K.finish < K₀.finish := lt_of_le_of_lt h2 K₀.lt
            exact not_lt_of_ge (Interval.finish_le_of_le hK₀leK) hKlt
        have hbound := card_le_greedyChain_of_le_finish S I₀ T' hT'S hT'c hT'st
        have hcardT : T'.card + 1 = T.card := Finset.card_erase_add_one hK₀T
        exact hcardT ▸ hbound

end OneMachineGreedy

/-! ### Multi-Machine Greedy Algorithm (`IS+`) and Exchange-Argument Optimality -/

section MultiMachineGreedy

variable {α : Type u} [LinearOrder α]

/-- Machine busy-end time of a partial schedule (ordered as `WithBot α`, with `⊥` meaning idle). -/
@[expose] def machineEnd (T : Finset (Interval α)) : WithBot α :=
  if h : T.Nonempty then ((T.max' h).finish : WithBot α) else ⊥

/-- `machineEnd` of an empty machine schedule is `⊥`. -/
theorem machineEnd_empty : machineEnd (∅ : Finset (Interval α)) = ⊥ := by
  simp [machineEnd]

/-- `machineEnd` of a nonempty machine schedule equals the finish time of its maximum interval. -/
theorem machineEnd_of_nonempty {T : Finset (Interval α)} (h : T.Nonempty) :
    machineEnd T = ((T.max' h).finish : WithBot α) := by
  simp [machineEnd, h]

/-- `machineEnd T ≤ x` iff every interval in `T` finishes by `x`. -/
theorem machineEnd_le_coe_iff {T : Finset (Interval α)} {x : α} :
    machineEnd T ≤ (x : WithBot α) ↔ ∀ K ∈ T, K.finish ≤ x := by
  unfold machineEnd
  split_ifs with hne
  · simp only [WithBot.coe_le_coe]
    constructor
    · intro h K hK
      exact le_trans (Interval.finish_le_of_le (Finset.le_max' T K hK)) h
    · intro h
      exact h (T.max' hne) (Finset.max'_mem T hne)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- Pick an element of a nonempty list maximizing a key function `f`. -/
@[expose] def listArgmax {ι β : Type*} [LinearOrder β] (f : ι → β) :
    List ι → Option ι
  | [] => none
  | x :: xs =>
    some (xs.foldl (fun best y => if f best < f y then y else best) x)

/-- `listArgmax` on the empty list is `none`. -/
theorem listArgmax_nil {ι β : Type*} [LinearOrder β] (f : ι → β) :
    listArgmax f ([] : List ι) = none := rfl

/-- `listArgmax` on a nonempty list folds `f`-comparison from the head. -/
theorem listArgmax_cons {ι β : Type*} [LinearOrder β] (f : ι → β) (x : ι) (xs : List ι) :
    listArgmax f (x :: xs) =
      some (xs.foldl (fun best y => if f best < f y then y else best) x) := rfl

private theorem listArgmax_foldl_spec {ι β : Type*} [LinearOrder β] (f : ι → β)
    (init : ι) (xs : List ι) :
    let res := xs.foldl (fun best y => if f best < f y then y else best) init
    (res = init ∨ res ∈ xs) ∧ f init ≤ f res ∧ ∀ y ∈ xs, f y ≤ f res := by
  induction xs generalizing init with
  | nil => exact ⟨Or.inl rfl, le_rfl, fun _ h => by cases h⟩
  | cons y ys ih =>
    dsimp only [List.foldl]
    let nxt := if f init < f y then y else init
    obtain ⟨hmem, hle_nxt, hall⟩ := ih nxt
    have hinit_le_nxt : f init ≤ f nxt := by
      dsimp only [nxt]; split_ifs with h <;> [exact le_of_lt h; exact le_rfl]
    have hy_le_nxt : f y ≤ f nxt := by
      dsimp only [nxt]; split_ifs with h <;> [exact le_rfl; exact le_of_not_gt h]
    refine ⟨?_, le_trans hinit_le_nxt hle_nxt, ?_⟩
    · rcases hmem with h | h
      · rw [h]; dsimp only [nxt]; split_ifs
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem y h)
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hys
      · exact le_trans hy_le_nxt hle_nxt
      · exact hall z hys

private theorem listArgmax_eq_none_iff {ι β : Type*} [LinearOrder β] (f : ι → β) (l : List ι) :
    listArgmax f l = none ↔ l = [] := by
  cases l <;> simp [listArgmax]

private theorem listArgmax_mem {ι β : Type*} [LinearOrder β] {f : ι → β} {l : List ι} {x : ι}
    (h : listArgmax f l = some x) : x ∈ l := by
  cases l with
  | nil => simp [listArgmax] at h
  | cons a tl =>
    simp only [listArgmax, Option.some.injEq] at h
    rcases (listArgmax_foldl_spec f a tl).1 with heq | hmem
    · rw [← h, heq]; exact List.mem_cons_self ..
    · rw [← h]; exact List.mem_cons_of_mem a hmem

private theorem le_listArgmax {ι β : Type*} [LinearOrder β] {f : ι → β} {l : List ι} {x y : ι}
    (h : listArgmax f l = some x) (hy : y ∈ l) : f y ≤ f x := by
  cases l with
  | nil => cases hy
  | cons a tl =>
    simp only [listArgmax, Option.some.injEq] at h
    rw [← h]
    rcases List.mem_cons.mp hy with hya | htl
    · rw [hya]; exact (listArgmax_foldl_spec f a tl).2.1
    · exact (listArgmax_foldl_spec f a tl).2.2 y htl

/-- Select an available machine with maximum `machineEnd`, or `none` if no machine is free. -/
@[expose] def latestAvailMachine (m : ℕ) (sched : Fin m → Finset (Interval α)) (I : Interval α) :
    Option (Fin m) :=
  listArgmax (fun j => machineEnd (sched j))
    ((List.finRange m).filter (fun j => decide (machineEnd (sched j) ≤ (I.start : WithBot α))))

/-- One step of the `m`-machine greedy algorithm (`main.tex:759-765`). -/
@[expose] def greedyISPlusStep (m : ℕ) (sched : Fin m → Finset (Interval α)) (I : Interval α) :
    Fin m → Finset (Interval α) :=
  match latestAvailMachine m sched I with
  | none => sched
  | some jstar => Function.update sched jstar (insert I (sched jstar))

/-- `greedyISPlusStep` leaves `sched` unchanged when no machine is available. -/
theorem greedyISPlusStep_of_none {m : ℕ} {sched : Fin m → Finset (Interval α)} {I : Interval α}
    (h : latestAvailMachine m sched I = none) : greedyISPlusStep m sched I = sched := by
  simp [greedyISPlusStep, h]

/-- `greedyISPlusStep` assigns `I` to `jstar` when `latestAvailMachine = some jstar`. -/
theorem greedyISPlusStep_of_some {m : ℕ} {sched : Fin m → Finset (Interval α)} {I : Interval α}
    {jstar : Fin m} (h : latestAvailMachine m sched I = some jstar) :
    greedyISPlusStep m sched I = Function.update sched jstar (insert I (sched jstar)) := by
  simp [greedyISPlusStep, h]

/-- Run `greedyISPlusStep` over a list of intervals. -/
@[expose] def greedyISPlusList (m : ℕ) (L : List (Interval α)) : Fin m → Finset (Interval α) :=
  L.foldl (greedyISPlusStep m) (fun _ => ∅)

/-- `greedyISPlusList` on `[]` returns empty schedules on every machine. -/
theorem greedyISPlusList_nil (m : ℕ) :
    greedyISPlusList m ([] : List (Interval α)) = fun _ => ∅ := rfl

/-- `greedyISPlusList` appends a single interval via `greedyISPlusStep`. -/
theorem greedyISPlusList_append_singleton (m : ℕ) (xs : List (Interval α)) (a : Interval α) :
    greedyISPlusList m (xs ++ [a]) = greedyISPlusStep m (greedyISPlusList m xs) a := by
  simp [greedyISPlusList, List.foldl_append]

/-- `greedyISPlusList` distributes over list concatenation as a `foldl` from the prefix schedule. -/
theorem greedyISPlusList_append (m : ℕ) (xs ys : List (Interval α)) :
    greedyISPlusList m (xs ++ ys) = ys.foldl (greedyISPlusStep m) (greedyISPlusList m xs) := by
  simp [greedyISPlusList, List.foldl_append]

/-- The folklore greedy algorithm for `IS+` on `m` machines: sort `S` by increasing finish time and
apply `greedyISPlusStep`. -/
@[expose] def greedyISPlus (m : ℕ) (S : Finset (Interval α)) : Fin m → Finset (Interval α) :=
  greedyISPlusList m (S.sort (· ≤ ·))

/-- Express `greedyISPlus` via `greedyISPlusList` on the finish-sorted list of `S`. -/
theorem greedyISPlus_eq_list (m : ℕ) (S : Finset (Interval α)) :
    greedyISPlus m S = greedyISPlusList m (S.sort (· ≤ ·)) := rfl

private theorem machineEnd_le_iff {T : Finset (Interval α)} {x : α} :
    machineEnd T ≤ (x : WithBot α) ↔ ∀ K ∈ T, K.finish ≤ x := by
  unfold machineEnd
  split_ifs with hne
  · simp only [WithBot.coe_le_coe]
    constructor
    · intro h K hK
      exact le_trans (Interval.finish_le_of_le (Finset.le_max' T K hK)) h
    · intro h
      exact h (T.max' hne) (Finset.max'_mem T hne)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

private theorem exists_gt_of_not_machineEnd_le {T : Finset (Interval α)} {x : α}
    (h : ¬ machineEnd T ≤ (x : WithBot α)) : ∃ K ∈ T, x < K.finish := by
  rw [machineEnd_le_iff] at h
  push Not at h
  exact h

private theorem latestAvailMachine_eq_none_iff (m : ℕ) (sched : Fin m → Finset (Interval α))
    (I : Interval α) :
    latestAvailMachine m sched I = none ↔
      ∀ j : Fin m, ¬ machineEnd (sched j) ≤ (I.start : WithBot α) := by
  rw [latestAvailMachine, listArgmax_eq_none_iff, List.filter_eq_nil_iff]
  simp [List.mem_finRange]

private theorem latestAvailMachine_spec {m : ℕ} {sched : Fin m → Finset (Interval α)}
    {I : Interval α} {jstar : Fin m} (h : latestAvailMachine m sched I = some jstar) :
    machineEnd (sched jstar) ≤ (I.start : WithBot α) ∧
      ∀ j : Fin m, machineEnd (sched j) ≤ (I.start : WithBot α) →
        machineEnd (sched j) ≤ machineEnd (sched jstar) := by
  have hmem := listArgmax_mem h
  rw [List.mem_filter] at hmem
  refine ⟨of_decide_eq_true hmem.2, fun j hj => ?_⟩
  exact le_listArgmax (f := fun k => machineEnd (sched k)) h
    (List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hj⟩)

private theorem greedyISPlusList_subset_and_valid (m : ℕ) {L : List (Interval α)}
    (hnd : L.Nodup) :
    IsMultiSchedule m L.toFinset (greedyISPlusList m L) := by
  induction L using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ => Finset.empty_subset _, fun _ _ h => by simp [greedyISPlusList] at h,
      fun _ _ _ => Finset.disjoint_empty_left _⟩
  | append_singleton xs I ih =>
    have hnd_xs : xs.Nodup := (List.nodup_append.mp hnd).1
    have hI_not_xs : I ∉ xs := by
      intro hmem
      exact (List.nodup_append.mp hnd).2.2 I hmem I (List.mem_singleton_self I) rfl
    have ih' := ih hnd_xs
    simp only [greedyISPlusList, List.foldl_append, List.foldl_cons, List.foldl_nil]
    let sched := greedyISPlusList m xs
    change IsMultiSchedule m (xs ++ [I]).toFinset (greedyISPlusStep m sched I)
    unfold greedyISPlusStep
    cases hbm : latestAvailMachine m sched I with
    | none =>
      simp only
      refine ⟨fun j K hK => List.mem_toFinset.mpr (List.mem_append_left [I]
        (List.mem_toFinset.mp (ih'.1 j hK))), ih'.2.1, ih'.2.2⟩
    | some jstar =>
      simp only
      have hcomp_j : ∀ K ∈ sched jstar, K.finish ≤ I.start :=
        machineEnd_le_iff.mp (latestAvailMachine_spec hbm).1
      refine ⟨?_, ?_, ?_⟩
      · intro j
        by_cases hj : j = jstar
        · subst hj
          rw [Function.update_self]
          intro K hK
          rcases Finset.mem_insert.mp hK with rfl | hK'
          · simp
          · have hKxs := List.mem_toFinset.mp (ih'.1 j hK')
            exact List.mem_toFinset.mpr (List.mem_append_left [I] hKxs)
        · rw [Function.update_of_ne hj]
          intro K hK
          have hKxs := List.mem_toFinset.mp (ih'.1 j hK)
          exact List.mem_toFinset.mpr (List.mem_append_left [I] hKxs)
      · intro j
        by_cases hj : j = jstar
        · subst hj
          rw [Function.update_self]
          intro A hA B hB hne
          rw [Finset.mem_coe, Finset.mem_insert] at hA hB
          rcases hA with rfl | hA <;> rcases hB with rfl | hB
          · exact absurd rfl hne
          · exact Or.inr (hcomp_j B hB)
          · exact Or.inl (hcomp_j A hA)
          · exact ih'.2.1 j hA hB hne
        · rw [Function.update_of_ne hj]
          exact ih'.2.1 j
      · intro j₁ j₂ hne
        have hInot : ∀ j, I ∉ sched j := fun j hI =>
          hI_not_xs (List.mem_toFinset.mp (ih'.1 j hI))
        by_cases h1 : j₁ = jstar
        · subst h1
          rw [Function.update_self, Function.update_of_ne hne.symm]
          exact Finset.disjoint_insert_left.mpr ⟨hInot j₂, ih'.2.2 hne⟩
        · by_cases h2 : j₂ = jstar
          · subst h2
            rw [Function.update_of_ne h1, Function.update_self]
            exact Finset.disjoint_insert_right.mpr ⟨hInot j₁, ih'.2.2 hne⟩
          · rw [Function.update_of_ne h1, Function.update_of_ne h2]
            exact ih'.2.2 hne

/-- Prefix-agreement exchange lemma for `m`-machine greedy scheduling (`main.tex:764-765`). -/
private theorem greedyISPlus_exchange (m : ℕ) (S : Finset (Interval α))
    (L : List (Interval α)) (hLset : L.toFinset = S) (hnd : L.Nodup)
    (hsort : L.Pairwise (· ≤ ·)) :
    ∀ t ≤ L.length, ∃ sched : Fin m → Finset (Interval α),
      IsMultiSchedule m S sched ∧
      multiScheduleSize sched = optISPlus m S ∧
      ∀ j, sched j ∩ (L.take t).toFinset = greedyISPlusList m (L.take t) j := by
  intro t
  induction t with
  | zero =>
    intro _
    obtain ⟨opt, hopt, hsz⟩ := exists_isMultiSchedule_size_eq_optISPlus m S
    exact ⟨opt, hopt, hsz, fun j => by simp [greedyISPlusList]⟩
  | succ t ih =>
    intro ht
    have ht_lt : t < L.length := Nat.lt_of_succ_le ht
    obtain ⟨opt, hopt, hsz, hagree⟩ := ih (Nat.le_of_lt ht_lt)
    let I := L[t]
    have htake_eq : L.take (t + 1) = L.take t ++ [I] := by
      rw [List.take_add_one]
      simp [I, List.getElem?_eq_getElem ht_lt]
    have hI_S : I ∈ S := hLset ▸ List.mem_toFinset.mpr (List.getElem_mem ht_lt)
    have hI_not_take : I ∉ L.take t := by
      intro hmem
      obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hmem
      have hkt : k < t := (List.length_take_of_le (Nat.le_of_lt ht_lt)) ▸ hk
      have hkL : k < L.length := lt_trans hkt ht_lt
      have heq' : L[k] = L[t] := by simpa [List.getElem_take] using heq
      have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨k, hkL⟩) (a₂ := ⟨t, ht_lt⟩) heq'
      have : k = t := congrArg Fin.val this
      omega
    have hle_take : ∀ K ∈ L.take t, K ≤ I := by
      intro K hK
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hK
      have hkt : k < t := (List.length_take_of_le (Nat.le_of_lt ht_lt)) ▸ hk
      have hkL : k < L.length := lt_trans hkt ht_lt
      simpa [List.getElem_take] using (List.pairwise_iff_getElem.mp hsort) k t hkL ht_lt hkt
    have hgt_tail : ∀ K ∈ S, K ∉ L.take (t + 1) → I ≤ K := by
      intro K hKS hnot
      have hKL : K ∈ L := List.mem_toFinset.mp (hLset.symm ▸ hKS)
      obtain ⟨k, hkL, rfl⟩ := List.getElem_of_mem hKL
      by_cases hkt : k < t + 1
      · exfalso; apply hnot
        have hk' : k < (L.take (t + 1)).length := by
          rw [List.length_take_of_le ht]; exact hkt
        have : L[k] = (L.take (t + 1))[k]'hk' := by simp
        rw [this]; exact List.getElem_mem hk'
      · have htk : t < k := by omega
        exact (List.pairwise_iff_getElem.mp hsort) t k ht_lt hkL htk
    let G := greedyISPlusList m (L.take t)
    have hGstep : greedyISPlusList m (L.take (t + 1)) = greedyISPlusStep m G I := by
      simp [greedyISPlusList, htake_eq, G]
    have hmem_G : ∀ j K, K ∈ L.take t → (K ∈ opt j ↔ K ∈ G j) := by
      intro j K hK
      have := congrArg (K ∈ ·) (hagree j)
      simpa [Finset.mem_inter, List.mem_toFinset, hK] using this
    have hG_sub_take : ∀ j, G j ⊆ (L.take t).toFinset :=
      fun j => (greedyISPlusList_subset_and_valid m hnd.take).1 j
    have hG_sub_opt : ∀ j, G j ⊆ opt j := fun j K hK =>
      (hmem_G j K (List.mem_toFinset.mp (hG_sub_take j hK))).mpr hK
    have htail_ge_end : ∀ j K, K ∈ opt j → K ∉ L.take t →
        machineEnd (G j) ≤ (K.start : WithBot α) := by
      intro j K hKopt hKnot
      rw [machineEnd_le_iff]
      intro M hMG
      have hMopt : M ∈ opt j := hG_sub_opt j hMG
      have hMt : M ∈ L.take t := List.mem_toFinset.mp (hG_sub_take j hMG)
      have hne : M ≠ K := fun heq => hKnot (heq ▸ hMt)
      have hcompat : Compatible M K := hopt.2.1 j hMopt hKopt hne
      have hMleK : M ≤ K := by
        by_cases hKI : K = I
        · subst hKI; exact hle_take M hMt
        · have hKnot1 : K ∉ L.take (t + 1) := by
            rw [htake_eq, List.mem_append, List.mem_singleton]
            push Not; exact ⟨hKnot, hKI⟩
          exact le_trans (hle_take M hMt) (hgt_tail K (hopt.1 j hKopt) hKnot1)
      rcases hcompat with h1 | h2
      · exact h1
      · exfalso
        have hKlt : K.finish < M.finish := lt_of_le_of_lt h2 M.lt
        exact not_lt_of_ge (Interval.finish_le_of_le hMleK) hKlt
    have htoFinset_take : (L.take (t + 1)).toFinset = (L.take t).toFinset ∪ {I} := by
      ext x; simp [htake_eq]
    rw [hGstep]
    unfold greedyISPlusStep
    cases hbm : latestAvailMachine m G I with
    | none =>
      have hno_avail := (latestAvailMachine_eq_none_iff m G I).mp hbm
      have hno_opt_I : ∀ j, I ∉ opt j := by
        intro j hIj
        obtain ⟨K, hKG, hKf⟩ := exists_gt_of_not_machineEnd_le (hno_avail j)
        have hKopt : K ∈ opt j := hG_sub_opt j hKG
        have hKt : K ∈ L.take t := List.mem_toFinset.mp (hG_sub_take j hKG)
        have hne : K ≠ I := fun heq => hI_not_take (heq ▸ hKt)
        have hcompat : Compatible K I := hopt.2.1 j hKopt hIj hne
        have hKleI : K ≤ I := hle_take K hKt
        rcases hcompat with h1 | h2
        · exact not_lt_of_ge h1 hKf
        · exact not_lt_of_ge (Interval.finish_le_of_le hKleI) (lt_of_le_of_lt h2 K.lt)
      refine ⟨opt, hopt, hsz, fun j => ?_⟩
      rw [htoFinset_take]
      ext K
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨hKopt, hKt | rfl⟩
        · exact (hmem_G j K (List.mem_toFinset.mp hKt)).mp hKopt
        · exact absurd hKopt (hno_opt_I j)
      · intro hKG
        exact ⟨hG_sub_opt j hKG, Or.inl (hG_sub_take j hKG)⟩
    | some jstar =>
      obtain ⟨hend_jstar, hmax_jstar⟩ := latestAvailMachine_spec hbm
      by_cases hoptI : ∃ j₁ : Fin m, I ∈ opt j₁
      · obtain ⟨j₁, hIj₁⟩ := hoptI
        by_cases hjj : j₁ = jstar
        · subst hjj
          refine ⟨opt, hopt, hsz, fun j => ?_⟩
          rw [htoFinset_take]
          ext K
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
          by_cases hj : j = j₁
          · subst hj
            rw [Function.update_self, Finset.mem_insert]
            constructor
            · rintro ⟨hKopt, hKt | rfl⟩
              · exact Or.inr ((hmem_G j K (List.mem_toFinset.mp hKt)).mp hKopt)
              · exact Or.inl rfl
            · rintro (rfl | hKG)
              · exact ⟨hIj₁, Or.inr rfl⟩
              · exact ⟨hG_sub_opt j hKG, Or.inl (hG_sub_take j hKG)⟩
          · rw [Function.update_of_ne hj]
            have hInotj : I ∉ opt j := fun hIj =>
              Finset.disjoint_left.mp (hopt.2.2 hj) hIj hIj₁
            constructor
            · rintro ⟨hKopt, hKt | rfl⟩
              · exact (hmem_G j K (List.mem_toFinset.mp hKt)).mp hKopt
              · exact absurd hKopt hInotj
            · intro hKG
              exact ⟨hG_sub_opt j hKG, Or.inl (hG_sub_take j hKG)⟩
        · have hend_j1 : machineEnd (G j₁) ≤ (I.start : WithBot α) :=
            htail_ge_end j₁ I hIj₁ hI_not_take
          have hend_le : machineEnd (G j₁) ≤ machineEnd (G jstar) := hmax_jstar j₁ hend_j1
          let tail₁ := opt j₁ \ G j₁
          let tail₂ := opt jstar \ G jstar
          let opt' : Fin m → Finset (Interval α) := fun j =>
            if j = jstar then G jstar ∪ tail₁
            else if j = j₁ then G j₁ ∪ tail₂
            else opt j
          have hopt_split : ∀ j, opt j = G j ∪ (opt j \ G j) :=
            fun j => (Finset.union_sdiff_of_subset (hG_sub_opt j)).symm
          have hdisj_G_tail : ∀ j, Disjoint (G j) (opt j \ G j) :=
            fun _ => Finset.disjoint_sdiff
          have htail_not_take : ∀ j K, K ∈ opt j \ G j → K ∉ L.take t := by
            intro j K hK hKt
            rw [Finset.mem_sdiff] at hK
            exact hK.2 ((hmem_G j K hKt).mp hK.1)
          have htail1_ge_jstar : ∀ K ∈ tail₁, ∀ M ∈ G jstar, M.finish ≤ K.start := by
            intro K hK M hM
            have hKopt : K ∈ opt j₁ := (Finset.mem_sdiff.mp hK).1
            by_cases hKI : K = I
            · subst hKI; exact machineEnd_le_iff.mp hend_jstar M hM
            · have hcompat : Compatible I K := hopt.2.1 j₁ hIj₁ hKopt (Ne.symm hKI)
              have hKnot1 : K ∉ L.take (t + 1) := by
                rw [htake_eq, List.mem_append, List.mem_singleton]
                push Not; exact ⟨htail_not_take j₁ K hK, hKI⟩
              have hIleK : I ≤ K := hgt_tail K (hopt.1 j₁ hKopt) hKnot1
              have hIK : I.finish ≤ K.start := by
                rcases hcompat with h1 | h2
                · exact h1
                · exfalso
                  have hKlt : K.finish < I.finish := lt_of_le_of_lt h2 I.lt
                  exact not_lt_of_ge (Interval.finish_le_of_le hIleK) hKlt
              exact le_trans (machineEnd_le_iff.mp hend_jstar M hM) (le_trans (le_of_lt I.lt) hIK)
          have htail2_ge_j1 : ∀ K ∈ tail₂, ∀ M ∈ G j₁, M.finish ≤ K.start := by
            intro K hK M hM
            have hKopt : K ∈ opt jstar := (Finset.mem_sdiff.mp hK).1
            have hge : machineEnd (G jstar) ≤ (K.start : WithBot α) :=
              htail_ge_end jstar K hKopt (htail_not_take jstar K hK)
            exact machineEnd_le_iff.mp (le_trans hend_le hge) M hM
          have hdisj_Gstar_t1 : Disjoint (G jstar) tail₁ :=
            Finset.disjoint_left.mpr fun M hM hMt1 =>
              Finset.disjoint_left.mp (hopt.2.2 (Ne.symm hjj)) (hG_sub_opt jstar hM)
                (Finset.mem_sdiff.mp hMt1).1
          have hdisj_G1_t2 : Disjoint (G j₁) tail₂ :=
            Finset.disjoint_left.mpr fun M hM hMt2 =>
              Finset.disjoint_left.mp (hopt.2.2 hjj) (hG_sub_opt j₁ hM)
                (Finset.mem_sdiff.mp hMt2).1
          have hopt'_valid : IsMultiSchedule m S opt' := by
            refine ⟨?_, ?_, ?_⟩
            · intro j
              dsimp only [opt']
              split_ifs
              · exact Finset.union_subset (Finset.Subset.trans (hG_sub_opt jstar) (hopt.1 jstar))
                  (Finset.Subset.trans Finset.sdiff_subset (hopt.1 j₁))
              · exact Finset.union_subset (Finset.Subset.trans (hG_sub_opt j₁) (hopt.1 j₁))
                  (Finset.Subset.trans Finset.sdiff_subset (hopt.1 jstar))
              · exact hopt.1 j
            · intro j
              dsimp only [opt']
              split_ifs
              · intro A hA B hB hne
                rw [Finset.mem_coe, Finset.mem_union] at hA hB
                rcases hA with hA | hA <;> rcases hB with hB | hB
                · exact hopt.2.1 jstar (hG_sub_opt jstar hA) (hG_sub_opt jstar hB) hne
                · exact Or.inl (htail1_ge_jstar B hB A hA)
                · exact Or.inr (htail1_ge_jstar A hA B hB)
                · exact hopt.2.1 j₁ (Finset.mem_sdiff.mp hA).1 (Finset.mem_sdiff.mp hB).1 hne
              · intro A hA B hB hne
                rw [Finset.mem_coe, Finset.mem_union] at hA hB
                rcases hA with hA | hA <;> rcases hB with hB | hB
                · exact hopt.2.1 j₁ (hG_sub_opt j₁ hA) (hG_sub_opt j₁ hB) hne
                · exact Or.inl (htail2_ge_j1 B hB A hA)
                · exact Or.inr (htail2_ge_j1 A hA B hB)
                · exact hopt.2.1 jstar (Finset.mem_sdiff.mp hA).1 (Finset.mem_sdiff.mp hB).1 hne
              · exact hopt.2.1 j
            · intro a b hab
              have hdisj_orig : ∀ x y, x ≠ y → Disjoint (opt x) (opt y) := hopt.2.2
              dsimp only [opt']
              by_cases ha1 : a = jstar <;> by_cases hb1 : b = jstar
              · exact absurd (ha1.trans hb1.symm) hab
              · subst ha1
                by_cases hb2 : b = j₁
                · subst hb2
                  simp only [↓reduceIte, hb1]
                  refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
                  · exact Finset.disjoint_union_right.mpr
                      ⟨(hdisj_orig a b hab).mono (hG_sub_opt a) (hG_sub_opt b),
                       Finset.disjoint_sdiff⟩
                  · exact Finset.disjoint_union_right.mpr
                      ⟨Finset.disjoint_sdiff.symm,
                       (hdisj_orig b a hab.symm).mono Finset.sdiff_subset Finset.sdiff_subset⟩
                · simp only [↓reduceIte, hb1, hb2]
                  refine Finset.disjoint_union_left.mpr
                    ⟨Finset.disjoint_of_subset_left (hG_sub_opt a) (hdisj_orig a b hab),
                     Finset.disjoint_of_subset_left Finset.sdiff_subset
                       (hdisj_orig j₁ b (Ne.symm hb2))⟩
              · subst hb1
                by_cases ha2 : a = j₁
                · subst ha2
                  simp only [↓reduceIte, ha1]
                  refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
                  · exact Finset.disjoint_union_right.mpr
                      ⟨(hdisj_orig a b hab).mono (hG_sub_opt a) (hG_sub_opt b),
                       Finset.disjoint_sdiff⟩
                  · exact Finset.disjoint_union_right.mpr
                      ⟨Finset.disjoint_sdiff.symm,
                       (hdisj_orig b a hab.symm).mono Finset.sdiff_subset Finset.sdiff_subset⟩
                · simp only [↓reduceIte, ha1, ha2]
                  refine Finset.disjoint_union_right.mpr
                    ⟨Finset.disjoint_of_subset_right (hG_sub_opt b) (hdisj_orig a b hab),
                     Finset.disjoint_of_subset_right Finset.sdiff_subset
                       (hdisj_orig a j₁ ha2)⟩
              · by_cases ha2 : a = j₁ <;> by_cases hb2 : b = j₁
                · exact absurd (ha2.trans hb2.symm) hab
                · subst ha2
                  simp only [↓reduceIte, ha1, hb1, hb2]
                  refine Finset.disjoint_union_left.mpr
                    ⟨Finset.disjoint_of_subset_left (hG_sub_opt a) (hdisj_orig a b hab),
                     Finset.disjoint_of_subset_left Finset.sdiff_subset
                       (hdisj_orig jstar b (Ne.symm hb1))⟩
                · subst hb2
                  simp only [↓reduceIte, ha1, ha2, hb1]
                  refine Finset.disjoint_union_right.mpr
                    ⟨Finset.disjoint_of_subset_right (hG_sub_opt b) (hdisj_orig a b hab),
                     Finset.disjoint_of_subset_right Finset.sdiff_subset
                       (hdisj_orig a jstar ha1)⟩
                · simp only [↓reduceIte, ha1, ha2, hb1, hb2]
                  exact hdisj_orig a b hab
          have hopt'_size : multiScheduleSize opt' = optISPlus m S := by
            rw [← hsz, multiScheduleSize_eq_sum, multiScheduleSize_eq_sum]
            have hcard_pair : (opt' jstar).card + (opt' j₁).card =
                (opt jstar).card + (opt j₁).card := by
              have h1 : (opt' jstar).card = (G jstar).card + tail₁.card := by
                simp [opt', Finset.card_union_of_disjoint hdisj_Gstar_t1]
              have h2 : (opt' j₁).card = (G j₁).card + tail₂.card := by
                simp [opt', hjj, Finset.card_union_of_disjoint hdisj_G1_t2]
              have h3 : (opt jstar).card = (G jstar).card + tail₂.card := by
                rw [hopt_split jstar, Finset.card_union_of_disjoint (hdisj_G_tail jstar)]
              have h4 : (opt j₁).card = (G j₁).card + tail₁.card := by
                rw [hopt_split j₁, Finset.card_union_of_disjoint (hdisj_G_tail j₁)]
              omega
            have hsum_eq : ∑ j ∈ (Finset.univ.erase jstar).erase j₁, (opt' j).card =
                ∑ j ∈ (Finset.univ.erase jstar).erase j₁, (opt j).card := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hj1 : j ≠ j₁ := Finset.ne_of_mem_erase hj
              have hj2 : j ≠ jstar := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
              simp [opt', hj1, hj2]
            have hm1 : j₁ ∈ (Finset.univ : Finset (Fin m)).erase jstar :=
              Finset.mem_erase.mpr ⟨hjj, Finset.mem_univ j₁⟩
            have hL := Finset.add_sum_erase Finset.univ (fun j => (opt' j).card)
              (Finset.mem_univ jstar)
            have hL2 := Finset.add_sum_erase _ (fun j => (opt' j).card) hm1
            have hR := Finset.add_sum_erase Finset.univ (fun j => (opt j).card)
              (Finset.mem_univ jstar)
            have hR2 := Finset.add_sum_erase _ (fun j => (opt j).card) hm1
            omega
          refine ⟨opt', hopt'_valid, hopt'_size, fun j => ?_⟩
          rw [htoFinset_take]
          ext K
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
          by_cases hjs : j = jstar
          · subst hjs
            rw [Function.update_self, Finset.mem_insert]
            simp only [opt', ↓reduceIte, Finset.mem_union]
            constructor
            · rintro ⟨hKG | hKt1, hKt | rfl⟩
              · exact Or.inr hKG
              · exact Or.inl rfl
              · exact absurd (List.mem_toFinset.mp hKt) (htail_not_take j₁ K hKt1)
              · exact Or.inl rfl
            · rintro (rfl | hKG)
              · exact ⟨Or.inr (Finset.mem_sdiff.mpr ⟨hIj₁, fun h => hI_not_take
                  (List.mem_toFinset.mp (hG_sub_take j₁ h))⟩), Or.inr rfl⟩
              · exact ⟨Or.inl hKG, Or.inl (hG_sub_take j hKG)⟩
          · rw [Function.update_of_ne hjs]
            by_cases hj1 : j = j₁
            · subst hj1
              simp only [opt', hjs, ↓reduceIte, Finset.mem_union]
              constructor
              · rintro ⟨hKG | hKt2, hKt | rfl⟩
                · exact hKG
                · exact absurd (List.mem_toFinset.mp (hG_sub_take j hKG)) hI_not_take
                · exact absurd (List.mem_toFinset.mp hKt) (htail_not_take jstar K hKt2)
                · exact absurd (Finset.mem_sdiff.mp hKt2).1
                    (fun hIjs => Finset.disjoint_left.mp (hopt.2.2 hjs) hIj₁ hIjs)
              · intro hKG
                exact ⟨Or.inl hKG, Or.inl (hG_sub_take j hKG)⟩
            · simp only [opt', hjs, hj1, ↓reduceIte]
              have hInotj : I ∉ opt j := fun hIj =>
                Finset.disjoint_left.mp (hopt.2.2 hj1) hIj hIj₁
              constructor
              · rintro ⟨hKopt, hKt | rfl⟩
                · exact (hmem_G j K (List.mem_toFinset.mp hKt)).mp hKopt
                · exact absurd hKopt hInotj
              · intro hKG
                exact ⟨hG_sub_opt j hKG, Or.inl (hG_sub_take j hKG)⟩
      · push Not at hoptI
        let tail := opt jstar \ G jstar
        have htail_ne : tail.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hopt_eq_G : opt jstar = G jstar := by
            have := Finset.union_sdiff_of_subset (hG_sub_opt jstar)
            rw [show opt jstar \ G jstar = ∅ from hempty, Finset.union_empty] at this
            exact this.symm
          let opt' := Function.update opt jstar (insert I (opt jstar))
          have hopt'_valid : IsMultiSchedule m S opt' := by
            refine ⟨?_, ?_, ?_⟩
            · intro j
              dsimp only [opt']
              by_cases hj : j = jstar
              · subst hj; rw [Function.update_self]; exact Finset.insert_subset hI_S (hopt.1 j)
              · rw [Function.update_of_ne hj]; exact hopt.1 j
            · intro j
              dsimp only [opt']
              by_cases hj : j = jstar
              · subst hj
                rw [Function.update_self]
                intro A hA B hB hne
                rw [Finset.mem_coe, Finset.mem_insert] at hA hB
                rcases hA with rfl | hA <;> rcases hB with rfl | hB
                · exact absurd rfl hne
                · rw [hopt_eq_G] at hB
                  exact Or.inr (machineEnd_le_iff.mp hend_jstar B hB)
                · rw [hopt_eq_G] at hA
                  exact Or.inl (machineEnd_le_iff.mp hend_jstar A hA)
                · exact hopt.2.1 j hA hB hne
              · rw [Function.update_of_ne hj]; exact hopt.2.1 j
            · intro a b hab
              dsimp only [opt']
              by_cases ha : a = jstar
              · subst ha
                rw [Function.update_self, Function.update_of_ne hab.symm]
                exact Finset.disjoint_insert_left.mpr ⟨hoptI b, hopt.2.2 hab⟩
              · by_cases hb : b = jstar
                · subst hb
                  rw [Function.update_of_ne ha, Function.update_self]
                  exact Finset.disjoint_insert_right.mpr ⟨hoptI a, hopt.2.2 hab⟩
                · rw [Function.update_of_ne ha, Function.update_of_ne hb]; exact hopt.2.2 hab
          have hstrict : multiScheduleSize opt + 1 = multiScheduleSize opt' := by
            rw [multiScheduleSize_eq_sum, multiScheduleSize_eq_sum]
            have h1 := Finset.add_sum_erase Finset.univ (fun j => (opt j).card)
              (Finset.mem_univ jstar)
            have h2 := Finset.add_sum_erase Finset.univ (fun j => (opt' j).card)
              (Finset.mem_univ jstar)
            have hrest : ∑ j ∈ Finset.univ.erase jstar, (opt' j).card =
                ∑ j ∈ Finset.univ.erase jstar, (opt j).card :=
              Finset.sum_congr rfl fun j hj => by
                dsimp only [opt']
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            have hcard_ins : (opt' jstar).card = (opt jstar).card + 1 := by
              simp [opt', Finset.card_insert_of_notMem (hoptI jstar)]
            omega
          have hle := multiScheduleSize_le_optISPlus hopt'_valid
          omega
        let J := tail.min' htail_ne
        have hJtail : J ∈ tail := Finset.min'_mem tail htail_ne
        have hJopt : J ∈ opt jstar := (Finset.mem_sdiff.mp hJtail).1
        have hJnotG : J ∉ G jstar := (Finset.mem_sdiff.mp hJtail).2
        have hJnot_take : J ∉ L.take t := fun hJt => hJnotG ((hmem_G jstar J hJt).mp hJopt)
        have hJneI : J ≠ I := fun heq => hoptI jstar (heq ▸ hJopt)
        have hJnot_take1 : J ∉ L.take (t + 1) := by
          rw [htake_eq, List.mem_append, List.mem_singleton]
          push Not; exact ⟨hJnot_take, hJneI⟩
        have hIleJ : I ≤ J := hgt_tail J (hopt.1 jstar hJopt) hJnot_take1
        let opt' := Function.update opt jstar (insert I ((opt jstar).erase J))
        have hopt'_valid : IsMultiSchedule m S opt' := by
          refine ⟨?_, ?_, ?_⟩
          · intro j
            dsimp only [opt']
            by_cases hj : j = jstar
            · subst hj; rw [Function.update_self]
              exact Finset.insert_subset hI_S (Finset.Subset.trans (Finset.erase_subset J _)
                (hopt.1 j))
            · rw [Function.update_of_ne hj]; exact hopt.1 j
          · intro j
            dsimp only [opt']
            by_cases hj : j = jstar
            · subst hj
              rw [Function.update_self]
              intro A hA B hB hne
              rw [Finset.mem_coe, Finset.mem_insert] at hA hB
              have hcomp_I : ∀ K ∈ (opt j).erase J, Compatible I K := by
                intro K hK
                have hKopt : K ∈ opt j := Finset.mem_of_mem_erase hK
                have hKneJ : K ≠ J := Finset.ne_of_mem_erase hK
                by_cases hKG : K ∈ G j
                · exact Or.inr (machineEnd_le_iff.mp hend_jstar K hKG)
                · have hKtail : K ∈ tail := Finset.mem_sdiff.mpr ⟨hKopt, hKG⟩
                  have hJleK : J ≤ K := Finset.min'_le tail K hKtail
                  have hJK : Compatible J K := hopt.2.1 j hJopt hKopt hKneJ.symm
                  rcases hJK with h1 | h2
                  · exact Or.inl (le_trans (Interval.finish_le_of_le hIleJ) h1)
                  · exfalso
                    have hKlt : K.finish < J.finish := lt_of_le_of_lt h2 J.lt
                    exact not_lt_of_ge (Interval.finish_le_of_le hJleK) hKlt
              rcases hA with rfl | hA <;> rcases hB with rfl | hB
              · exact absurd rfl hne
              · exact hcomp_I B hB
              · exact (hcomp_I A hA).symm
              · exact hopt.2.1 j (Finset.mem_of_mem_erase hA) (Finset.mem_of_mem_erase hB) hne
            · rw [Function.update_of_ne hj]; exact hopt.2.1 j
          · intro a b hab
            dsimp only [opt']
            by_cases ha : a = jstar
            · subst ha
              rw [Function.update_self, Function.update_of_ne hab.symm]
              exact Finset.disjoint_insert_left.mpr ⟨hoptI b,
                Finset.disjoint_of_subset_left (Finset.erase_subset J _) (hopt.2.2 hab)⟩
            · by_cases hb : b = jstar
              · subst hb
                rw [Function.update_of_ne ha, Function.update_self]
                exact Finset.disjoint_insert_right.mpr ⟨hoptI a,
                  Finset.disjoint_of_subset_right (Finset.erase_subset J _) (hopt.2.2 hab)⟩
              · rw [Function.update_of_ne ha, Function.update_of_ne hb]; exact hopt.2.2 hab
        have hopt'_size : multiScheduleSize opt' = optISPlus m S := by
          rw [← hsz, multiScheduleSize_eq_sum, multiScheduleSize_eq_sum]
          have h1 := Finset.add_sum_erase Finset.univ (fun j => (opt j).card)
            (Finset.mem_univ jstar)
          have h2 := Finset.add_sum_erase Finset.univ (fun j => (opt' j).card)
            (Finset.mem_univ jstar)
          have hrest : ∑ j ∈ Finset.univ.erase jstar, (opt' j).card =
              ∑ j ∈ Finset.univ.erase jstar, (opt j).card :=
            Finset.sum_congr rfl fun j hj => by
              dsimp only [opt']
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          have hInot_er : I ∉ (opt jstar).erase J :=
            fun h => hoptI jstar (Finset.mem_of_mem_erase h)
          have hcard_eq : (opt' jstar).card = (opt jstar).card := by
            simp only [opt', Function.update_self, Finset.card_insert_of_notMem hInot_er]
            exact Finset.card_erase_add_one hJopt
          omega
        refine ⟨opt', hopt'_valid, hopt'_size, fun j => ?_⟩
        rw [htoFinset_take]
        ext K
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
        by_cases hjs : j = jstar
        · subst hjs
          simp only [opt', Function.update_self, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hKneJ, hKopt⟩, hKt | hKI⟩
            · exact Or.inl rfl
            · exact Or.inl rfl
            · exact Or.inr ((hmem_G j K (List.mem_toFinset.mp hKt)).mp hKopt)
            · exact Or.inl hKI
          · rintro (rfl | hKG)
            · exact ⟨Or.inl rfl, Or.inr rfl⟩
            · have hKneJ : K ≠ J := fun heq => hJnotG (heq ▸ hKG)
              exact ⟨Or.inr ⟨hKneJ, hG_sub_opt j hKG⟩, Or.inl (hG_sub_take j hKG)⟩
        · simp only [opt', Function.update_of_ne hjs]
          constructor
          · rintro ⟨hKopt, hKt | rfl⟩
            · exact (hmem_G j K (List.mem_toFinset.mp hKt)).mp hKopt
            · exact absurd hKopt (hoptI j)
          · intro hKG
            exact ⟨hG_sub_opt j hKG, Or.inl (hG_sub_take j hKG)⟩

/-- Validity of `greedyISPlus m S`. -/
theorem greedyISPlus_isMultiSchedule (m : ℕ) (S : Finset (Interval α)) :
    IsMultiSchedule m S (greedyISPlus m S) := by
  have hLset : (S.sort (· ≤ ·)).toFinset = S := by ext x; simp
  have hvalid := greedyISPlusList_subset_and_valid m (Finset.sort_nodup S (· ≤ ·))
  rwa [hLset] at hvalid

/-- Folklore `m`-machine greedy optimality (`main.tex:759-765`): `greedyISPlus m S` achieves
`optISPlus m S`. -/
theorem greedyISPlus_eq_optISPlus (m : ℕ) (S : Finset (Interval α)) :
    multiScheduleSize (greedyISPlus m S) = optISPlus m S := by
  let L := S.sort (· ≤ ·)
  have hLset : L.toFinset = S := by ext x; simp [L]
  obtain ⟨opt, hopt, hsz, hagree⟩ := greedyISPlus_exchange m S L hLset
    (Finset.sort_nodup S (· ≤ ·)) (Finset.pairwise_sort S (· ≤ ·)) L.length le_rfl
  rw [List.take_length, hLset] at hagree
  have heq : greedyISPlus m S = opt := by
    funext j
    have hj := hagree j
    rw [Finset.inter_eq_left.mpr (hopt.1 j)] at hj
    exact hj.symm
  rw [heq, hsz]

end MultiMachineGreedy

end Papers.arxiv_2203_14310
