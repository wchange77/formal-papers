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

public import Papers.arxiv_2203_14310.GreedyOptimality

/-!
# Multi-Machine Greedy Vector Simulation & Exact Part Rounding/Unrounding (§3)

This module formalizes the state-vector simulation and finish-time part rounding/unrounding
invariance for Section 3 of `arXiv:2203.14310` (`main.tex:759-863`):

1. **Vector simulation & multiset invariance**: `simStep` and `simList` track the `m`-machine
   greedy algorithm purely via machine busy-end times `Fin m → WithBot α`, matching
   `greedyISPlus` and `optISPlus` (`optISPlus_eq_simList`), and depending only on the multiset
   of machine end times (`simList_multiset`).
2. **Finish-time part rounding & unrounding (`main.tex:775-788, 834-854`)**: `Slot α` distinguishes
   rounded external entries (`Slot.orig u`) from intervals accepted inside the current part
   (`Slot.real I`), ensuring strict priority `orig u < real I`. `round_unround_exact` proves that
   rounding entry times into a finish-time part `P`, running `slotSimList`, and unrounding
   untouched `orig` slots reproduces `simList` exactly.

## Main definitions

- `simStep`, `simList`, `endsMultiset`: vector simulation of `IS+` greedy scheduling.
- `Slot`, `roundEnd`, `unroundEnds`, `slotStep`, `slotSimList`, `slotsMultiset`: part-local
  rounded greedy states.

## Main results

- `greedyISPlusList_eq_simList`, `optISPlus_eq_simList`, `simList_multiset`.
- `roundEnd_le_iff`, `slotSimList_multiset`, `unroundEnds_perm`, `round_unround_exact`.
-/

public section

namespace Papers.arxiv_2203_14310

universe u

section VectorSim

variable {α : Type u} [LinearOrder α]

/-- Pick the available machine with maximum `ends j` (`latestAvailMachine` on end-time vectors). -/
@[expose] def latestAvailEnd (m : ℕ) (ends : Fin m → WithBot α) (I : Interval α) :
    Option (Fin m) :=
  listArgmax (fun j => ends j)
    ((List.finRange m).filter (fun j => decide (ends j ≤ (I.start : WithBot α))))

/-- One step of the `m`-machine greedy algorithm tracked by end-time vector + accepted count. -/
@[expose] def simStep (m : ℕ) (ends : Fin m → WithBot α) (I : Interval α) :
    (Fin m → WithBot α) × ℕ :=
  match latestAvailEnd m ends I with
  | none => (ends, 0)
  | some jstar => (Function.update ends jstar (I.finish : WithBot α), 1)

/-- `simStep` leaves `ends` unchanged with `0` accepted when no machine is available. -/
theorem simStep_of_none {m : ℕ} {ends : Fin m → WithBot α} {I : Interval α}
    (h : latestAvailEnd m ends I = none) : simStep m ends I = (ends, 0) := by
  simp [simStep, h]

/-- `simStep` updates `jstar` to `I.finish` with `1` accepted when available. -/
theorem simStep_of_some {m : ℕ} {ends : Fin m → WithBot α} {I : Interval α} {jstar : Fin m}
    (h : latestAvailEnd m ends I = some jstar) :
    simStep m ends I = (Function.update ends jstar (I.finish : WithBot α), 1) := by
  simp [simStep, h]

/-- Run `simStep` across a list of intervals, returning final end times and accepted count. -/
@[expose] def simList (m : ℕ) (ends : Fin m → WithBot α) :
    List (Interval α) → (Fin m → WithBot α) × ℕ
  | [] => (ends, 0)
  | I :: rest =>
    let st := simStep m ends I
    let tail := simList m st.1 rest
    (tail.1, st.2 + tail.2)

theorem simList_nil (m : ℕ) (ends : Fin m → WithBot α) :
    simList m ends [] = (ends, 0) := rfl

theorem simList_cons (m : ℕ) (ends : Fin m → WithBot α) (I : Interval α)
    (rest : List (Interval α)) :
    simList m ends (I :: rest) =
      let st := simStep m ends I
      let tail := simList m st.1 rest
      (tail.1, st.2 + tail.2) := rfl

/-- `simList` composes cleanly across list concatenation. -/
theorem simList_append (m : ℕ) (ends : Fin m → WithBot α)
    (L₁ L₂ : List (Interval α)) :
    simList m ends (L₁ ++ L₂) =
      let r₁ := simList m ends L₁
      let r₂ := simList m r₁.1 L₂
      (r₂.1, r₁.2 + r₂.2) := by
  induction L₁ generalizing ends with
  | nil => simp [simList]
  | cons I rest ih =>
    simp only [List.cons_append, simList]
    rw [ih]
    dsimp only
    ext1
    · rfl
    · omega

private theorem listArgmax_foldl_spec' {ι β : Type*} [LinearOrder β] (f : ι → β)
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

theorem listArgmax_eq_none_iff' {ι β : Type*} [LinearOrder β] (f : ι → β) (l : List ι) :
    listArgmax f l = none ↔ l = [] := by
  cases l <;> simp [listArgmax_nil, listArgmax_cons]

theorem listArgmax_mem' {ι β : Type*} [LinearOrder β] {f : ι → β} {l : List ι} {x : ι}
    (h : listArgmax f l = some x) : x ∈ l := by
  cases l with
  | nil => simp [listArgmax_nil] at h
  | cons a tl =>
    simp only [listArgmax_cons, Option.some.injEq] at h
    rcases (listArgmax_foldl_spec' f a tl).1 with heq | hmem
    · rw [← h, heq]; exact List.mem_cons_self ..
    · rw [← h]; exact List.mem_cons_of_mem a hmem

theorem le_listArgmax' {ι β : Type*} [LinearOrder β] {f : ι → β} {l : List ι} {x y : ι}
    (h : listArgmax f l = some x) (hy : y ∈ l) : f y ≤ f x := by
  cases l with
  | nil => cases hy
  | cons a tl =>
    simp only [listArgmax_cons, Option.some.injEq] at h
    rw [← h]
    rcases List.mem_cons.mp hy with hya | htl
    · rw [hya]; exact (listArgmax_foldl_spec' f a tl).2.1
    · exact (listArgmax_foldl_spec' f a tl).2.2 y htl

theorem latestAvailEnd_eq_none_iff {m : ℕ} {ends : Fin m → WithBot α} {I : Interval α} :
    latestAvailEnd m ends I = none ↔ ∀ j : Fin m, ¬ ends j ≤ (I.start : WithBot α) := by
  rw [latestAvailEnd, listArgmax_eq_none_iff', List.filter_eq_nil_iff]
  simp [List.mem_finRange]

theorem latestAvailEnd_spec {m : ℕ} {ends : Fin m → WithBot α} {I : Interval α} {jstar : Fin m}
    (h : latestAvailEnd m ends I = some jstar) :
    ends jstar ≤ (I.start : WithBot α) ∧
      ∀ j : Fin m, ends j ≤ (I.start : WithBot α) → ends j ≤ ends jstar := by
  have hmem := listArgmax_mem' h
  rw [List.mem_filter] at hmem
  refine ⟨of_decide_eq_true hmem.2, fun j hj => ?_⟩
  exact le_listArgmax' (f := ends) h
    (List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hj⟩)

private theorem machineEnd_le_iff' {T : Finset (Interval α)} {x : α} :
    machineEnd T ≤ (x : WithBot α) ↔ ∀ K ∈ T, K.finish ≤ x :=
  machineEnd_le_coe_iff

private theorem machineEnd_insert_of_le {T : Finset (Interval α)} {I : Interval α}
    (h : machineEnd T ≤ (I.start : WithBot α)) :
    machineEnd (insert I T) = (I.finish : WithBot α) := by
  have hne : (insert I T).Nonempty := Finset.insert_nonempty I T
  rw [machineEnd_of_nonempty hne]
  congr 1
  have hmax : (insert I T).max' hne = I := by
    apply le_antisymm
    · rw [Finset.max'_le_iff]
      intro K hK
      rcases Finset.mem_insert.mp hK with rfl | hKT
      · exact le_rfl
      · have hKf : K.finish < I.finish :=
          lt_of_le_of_lt (machineEnd_le_iff'.mp h K hKT) I.lt
        exact le_of_lt (Or.inl hKf)
    · exact Finset.le_max' _ _ (Finset.mem_insert_self I T)
  rw [hmax]

/-- One step of `greedyISPlusStep` matches `simStep` in both `machineEnd` and schedule size. -/
theorem greedyISPlusStep_eq_simStep (m : ℕ) (sched : Fin m → Finset (Interval α))
    (I : Interval α) :
    (fun j => machineEnd (greedyISPlusStep m sched I j)) =
      (simStep m (fun j => machineEnd (sched j)) I).1 ∧
    multiScheduleSize (greedyISPlusStep m sched I) =
      multiScheduleSize sched + (simStep m (fun j => machineEnd (sched j)) I).2 := by
  have hlat : latestAvailMachine m sched I =
      latestAvailEnd m (fun j => machineEnd (sched j)) I := rfl
  cases h : latestAvailEnd m (fun j => machineEnd (sched j)) I with
  | none =>
    rw [greedyISPlusStep_of_none (hlat.trans h), simStep_of_none h]
    simp
  | some jstar =>
    rw [greedyISPlusStep_of_some (hlat.trans h), simStep_of_some h]
    dsimp only
    have hle : machineEnd (sched jstar) ≤ (I.start : WithBot α) := (latestAvailEnd_spec h).1
    have hnot : I ∉ sched jstar := by
      intro hmem
      exact not_lt_of_ge (machineEnd_le_iff'.mp hle I hmem) I.lt
    refine ⟨funext fun j => ?_, ?_⟩
    · by_cases hj : j = jstar
      · subst hj
        rw [Function.update_self, Function.update_self]
        exact machineEnd_insert_of_le hle
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    · simp only [multiScheduleSize_eq_sum]
      have h1 := Finset.add_sum_erase Finset.univ
        (fun j => (Function.update sched jstar (insert I (sched jstar)) j).card)
        (Finset.mem_univ jstar)
      have h2 := Finset.add_sum_erase Finset.univ (fun j => (sched j).card)
        (Finset.mem_univ jstar)
      have hrest : ∑ j ∈ Finset.univ.erase jstar,
          (Function.update sched jstar (insert I (sched jstar)) j).card =
          ∑ j ∈ Finset.univ.erase jstar, (sched j).card :=
        Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [Function.update_self, Finset.card_insert_of_notMem hnot, hrest] at h1
      omega

/-- Running `greedyISPlusList` from an arbitrary initial schedule matches `simList`. -/
theorem greedyISPlusList_foldl_eq_simList (m : ℕ) (sched : Fin m → Finset (Interval α))
    (L : List (Interval α)) :
    (fun j => machineEnd (L.foldl (greedyISPlusStep m) sched j)) =
      (simList m (fun j => machineEnd (sched j)) L).1 ∧
    multiScheduleSize (L.foldl (greedyISPlusStep m) sched) =
      multiScheduleSize sched + (simList m (fun j => machineEnd (sched j)) L).2 := by
  induction L generalizing sched with
  | nil => simp [simList]
  | cons I rest ih =>
    simp only [List.foldl_cons, simList]
    have hst := greedyISPlusStep_eq_simStep m sched I
    have hih := ih (greedyISPlusStep m sched I)
    rw [hst.1] at hih
    refine ⟨hih.1, ?_⟩
    rw [hih.2, hst.2]
    omega

/-- `greedyISPlusList` matches `simList` starting from idle machines `⊥`. -/
theorem greedyISPlusList_eq_simList (m : ℕ) (L : List (Interval α)) :
    (fun j => machineEnd (greedyISPlusList m L j)) = (simList m (fun _ => ⊥) L).1 ∧
    multiScheduleSize (greedyISPlusList m L) = (simList m (fun _ => ⊥) L).2 := by
  have hinit : (fun _ : Fin m => machineEnd (∅ : Finset (Interval α))) = fun _ => ⊥ := by
    funext _; exact machineEnd_empty
  have hsz0 : multiScheduleSize (fun _ : Fin m => (∅ : Finset (Interval α))) = 0 :=
    multiScheduleSize_empty m
  have h := greedyISPlusList_foldl_eq_simList m (fun _ => ∅) L
  rw [hinit, hsz0, zero_add] at h
  exact h

/-- `optISPlus m S` equals the accepted count of `simList m (fun _ => ⊥) (S.sort (· ≤ ·))`. -/
theorem optISPlus_eq_simList (m : ℕ) (S : Finset (Interval α)) :
    optISPlus m S = (simList m (fun _ => ⊥) (S.sort (· ≤ ·))).2 := by
  rw [← greedyISPlus_eq_optISPlus m S, greedyISPlus_eq_list]
  exact (greedyISPlusList_eq_simList m (S.sort (· ≤ ·))).2

/-- Multiset of machine end times represented by a vector `ends : Fin m → WithBot α`. -/
@[expose] def endsMultiset {m : ℕ} (ends : Fin m → WithBot α) : Multiset (WithBot α) :=
  ((List.finRange m).map ends : Multiset (WithBot α))

omit [LinearOrder α] in
/-- Expand `endsMultiset` as the multiset of `List.finRange m` mapped by `ends`. -/
theorem endsMultiset_eq_map {m : ℕ} (ends : Fin m → WithBot α) :
    endsMultiset ends = ((List.finRange m).map ends : Multiset (WithBot α)) := rfl

omit [LinearOrder α] in
private theorem mem_endsMultiset {m : ℕ} {ends : Fin m → WithBot α} {x : WithBot α} :
    x ∈ endsMultiset ends ↔ ∃ j : Fin m, ends j = x := by
  simp [endsMultiset, List.mem_finRange]

private theorem endsMultiset_update {m : ℕ} (ends : Fin m → WithBot α) (jstar : Fin m)
    (v : WithBot α) :
    endsMultiset (Function.update ends jstar v) =
      (endsMultiset ends).erase (ends jstar) + {v} := by
  unfold endsMultiset
  have hperm : ∀ (l : List (Fin m)), l.Nodup → jstar ∈ l →
      ((l.map (Function.update ends jstar v) : List (WithBot α)) : Multiset (WithBot α)) =
        (((l.map ends : List (WithBot α)) : Multiset (WithBot α)).erase (ends jstar)) + {v} := by
    intro l hnd hmem
    induction l with
    | nil => cases hmem
    | cons a tl ih =>
      obtain ⟨ha_not, htl_nd⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hmem with rfl | htl
      · have hmap : tl.map (Function.update ends jstar v) = tl.map ends :=
          List.map_congr_left fun k hk =>
            Function.update_of_ne (fun (h : k = jstar) => ha_not (h ▸ hk)) v ends
        simp only [List.map_cons, Function.update_self, hmap]
        change v ::ₘ (tl.map ends : Multiset (WithBot α)) =
          (ends jstar ::ₘ (tl.map ends : Multiset (WithBot α))).erase (ends jstar) + {v}
        rw [Multiset.erase_cons_head, add_comm]
        rfl
      · have hne : a ≠ jstar := fun h => ha_not (h ▸ htl)
        simp only [List.map_cons, Function.update_of_ne hne]
        change ends a ::ₘ (tl.map (Function.update ends jstar v) : Multiset (WithBot α)) =
          (ends a ::ₘ (tl.map ends : Multiset (WithBot α))).erase (ends jstar) + {v}
        rw [ih htl_nd htl]
        have hmem_tl : ends jstar ∈ ((tl.map ends : List (WithBot α)) : Multiset (WithBot α)) :=
          Multiset.mem_coe.mpr (List.mem_map.mpr ⟨jstar, htl, rfl⟩)
        by_cases heq : ends a = ends jstar
        · rw [heq, Multiset.erase_cons_head]
          rw [← Multiset.cons_add, Multiset.cons_erase hmem_tl]
        · rw [Multiset.erase_cons_tail _ heq]
          rw [← Multiset.cons_add]
  exact hperm (List.finRange m) (List.nodup_finRange m) (List.mem_finRange jstar)

/-- One step of `simStep` depends only on the multiset of machine end times. -/
theorem simStep_multiset {m : ℕ} {ends₁ ends₂ : Fin m → WithBot α}
    (hm : endsMultiset ends₁ = endsMultiset ends₂) (I : Interval α) :
    (simStep m ends₁ I).2 = (simStep m ends₂ I).2 ∧
    endsMultiset (simStep m ends₁ I).1 = endsMultiset (simStep m ends₂ I).1 := by
  unfold simStep
  cases h1 : latestAvailEnd m ends₁ I with
  | none =>
    have hnone2 : latestAvailEnd m ends₂ I = none := by
      rw [latestAvailEnd_eq_none_iff]
      intro j hj
      have hmem : ends₂ j ∈ endsMultiset ends₁ := by
        rw [hm]; exact mem_endsMultiset.mpr ⟨j, rfl⟩
      obtain ⟨j₁, hj₁⟩ := mem_endsMultiset.mp hmem
      exact (latestAvailEnd_eq_none_iff.mp h1 j₁) (hj₁.symm ▸ hj)
    rw [hnone2]
    exact ⟨rfl, hm⟩
  | some j₁ =>
    obtain ⟨hj₁_le, hj₁_max⟩ := latestAvailEnd_spec h1
    have hex2 : ∃ j₂, ends₂ j₂ ≤ (I.start : WithBot α) := by
      have hmem : ends₁ j₁ ∈ endsMultiset ends₂ := by
        rw [← hm]; exact mem_endsMultiset.mpr ⟨j₁, rfl⟩
      obtain ⟨j₂, hj₂⟩ := mem_endsMultiset.mp hmem
      exact ⟨j₂, hj₂.symm ▸ hj₁_le⟩
    cases h2 : latestAvailEnd m ends₂ I with
    | none =>
      obtain ⟨j₂, hj₂⟩ := hex2
      exact absurd hj₂ (latestAvailEnd_eq_none_iff.mp h2 j₂)
    | some j₂ =>
      obtain ⟨hj₂_le, hj₂_max⟩ := latestAvailEnd_spec h2
      have hval_eq : ends₁ j₁ = ends₂ j₂ := by
        apply le_antisymm
        · have hmem : ends₁ j₁ ∈ endsMultiset ends₂ := by
            rw [← hm]; exact mem_endsMultiset.mpr ⟨j₁, rfl⟩
          obtain ⟨k₂, hk₂⟩ := mem_endsMultiset.mp hmem
          exact hk₂ ▸ hj₂_max k₂ (hk₂.symm ▸ hj₁_le)
        · have hmem : ends₂ j₂ ∈ endsMultiset ends₁ := by
            rw [hm]; exact mem_endsMultiset.mpr ⟨j₂, rfl⟩
          obtain ⟨k₁, hk₁⟩ := mem_endsMultiset.mp hmem
          exact hk₁ ▸ hj₁_max k₁ (hk₁.symm ▸ hj₂_le)
      refine ⟨rfl, ?_⟩
      rw [endsMultiset_update, endsMultiset_update, hm, hval_eq]

/-- `simList` depends only on the multiset of starting machine end times. -/
theorem simList_multiset {m : ℕ} {ends₁ ends₂ : Fin m → WithBot α}
    (hm : endsMultiset ends₁ = endsMultiset ends₂) (L : List (Interval α)) :
    (simList m ends₁ L).2 = (simList m ends₂ L).2 ∧
    endsMultiset (simList m ends₁ L).1 = endsMultiset (simList m ends₂ L).1 := by
  induction L generalizing ends₁ ends₂ with
  | nil => exact ⟨rfl, hm⟩
  | cons I rest ih =>
    simp only [simList]
    have hst := simStep_multiset hm I
    have hih := ih hst.2
    exact ⟨by omega, hih.2⟩

end VectorSim

/-! ### Part-Local Rounded Greedy States (`Slot α`) & Exact Rounding/Unrounding -/

section SlotRounding

/-- A machine entry inside a finish-time part `P`: either `orig u` (a machine whose last accepted
interval came from an earlier part, rounded up to the earliest start time `u ∈ WithTop α` in `P`
not preceding its real end time, corresponding to `\overline{I}` in `main.tex:779-788`), or
`real I` (an interval `I ∈ P` accepted inside `P`). -/
inductive Slot (α : Type u) [LinearOrder α] where
  | orig (u : WithTop α)
  | real (I : Interval α)
  deriving DecidableEq

variable {α : Type u} [LinearOrder α]

/-- Priority order on `Slot α`: `orig u₁ ≤ orig u₂ ↔ u₁ ≤ u₂`, every `orig u < real I`, and
`real I₁ ≤ real I₂ ↔ I₁ ≤ I₂`. -/
@[expose] def Slot.le : Slot α → Slot α → Prop
  | .orig u₁, .orig u₂ => u₁ ≤ u₂
  | .orig _, .real _ => True
  | .real _, .orig _ => False
  | .real I₁, .real I₂ => I₁ ≤ I₂

/-- Strict priority order on `Slot α`. -/
@[expose] def Slot.lt : Slot α → Slot α → Prop
  | .orig u₁, .orig u₂ => u₁ < u₂
  | .orig _, .real _ => True
  | .real _, .orig _ => False
  | .real I₁, .real I₂ => I₁ < I₂

instance instLinearOrderSlot : LinearOrder (Slot α) where
  le := Slot.le
  lt := Slot.lt
  le_refl a := by cases a <;> simp [Slot.le]
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c
    · exact le_trans hab hbc
    · trivial
    · exact False.elim hbc
    · trivial
    · exact False.elim hab
    · exact False.elim hab
    · exact False.elim hbc
    · exact le_trans hab hbc
  lt_iff_le_not_ge a b := by
    cases a <;> cases b
    · exact lt_iff_le_not_ge
    · simp [Slot.le, Slot.lt]
    · simp [Slot.le, Slot.lt]
    · exact lt_iff_le_not_ge
  le_antisymm a b hab hba := by
    cases a <;> cases b
    · exact congrArg Slot.orig (le_antisymm hab hba)
    · exact False.elim hba
    · exact False.elim hab
    · exact congrArg Slot.real (le_antisymm hab hba)
  le_total a b := by
    cases a <;> cases b
    · exact le_total _ _
    · exact Or.inl trivial
    · exact Or.inr trivial
    · exact le_total _ _
  toDecidableLE a b := by
    cases a <;> cases b
    · unfold Slot.le; infer_instance
    · exact isTrue trivial
    · exact isFalse id
    · unfold Slot.le; infer_instance

/-- Availability of a `Slot` for an interval `J ∈ P`. -/
@[expose] def Slot.avail : Slot α → Interval α → Prop
  | .orig u, J => u ≤ (J.start : WithTop α)
  | .real I, J => I.finish ≤ J.start

/-- Availability of an external rounded slot `orig u` for `J`. -/
theorem Slot.avail_orig (u : WithTop α) (J : Interval α) :
    Slot.avail (.orig u) J ↔ u ≤ (J.start : WithTop α) := Iff.rfl

/-- Availability of an internal real slot `real I` for `J`. -/
theorem Slot.avail_real (I J : Interval α) :
    Slot.avail (.real I) J ↔ I.finish ≤ J.start := Iff.rfl

instance instDecidableSlotAvail (s : Slot α) (J : Interval α) : Decidable (Slot.avail s J) := by
  cases s <;> unfold Slot.avail <;> infer_instance

/-- Round an external end time `t : WithBot α` up to the smallest start time in `P` that is
`≥ t` (or `⊤` if no interval in `P` starts at or after `t`), implementing `main.tex:843-850`. -/
@[expose] def roundEnd (P : Finset (Interval α)) (t : WithBot α) : WithTop α :=
  let cands := (P.filter (fun J => t ≤ (J.start : WithBot α))).image Interval.start
  if h : cands.Nonempty then (cands.min' h : WithTop α) else ⊤

/-- Explicit branch formula for `roundEnd`. -/
theorem roundEnd_eq_dite (P : Finset (Interval α)) (t : WithBot α) :
    roundEnd P t =
      let cands := (P.filter (fun J => t ≤ (J.start : WithBot α))).image Interval.start
      if h : cands.Nonempty then (cands.min' h : WithTop α) else ⊤ := rfl

/-- Exact availability equivalence for `roundEnd`: for every `J ∈ P`, `roundEnd P t ≤ J.start` iff
`t ≤ J.start`. -/
theorem roundEnd_le_iff {P : Finset (Interval α)} {t : WithBot α} {J : Interval α}
    (hJ : J ∈ P) :
    roundEnd P t ≤ (J.start : WithTop α) ↔ t ≤ (J.start : WithBot α) := by
  unfold roundEnd
  dsimp only
  set cands := (P.filter (fun K => t ≤ (K.start : WithBot α))).image Interval.start
  split_ifs with hne
  · simp only [WithTop.coe_le_coe]
    constructor
    · intro hle
      have hmem := Finset.min'_mem cands hne
      rw [Finset.mem_image] at hmem
      obtain ⟨K, hKf, hKs⟩ := hmem
      rw [Finset.mem_filter] at hKf
      rw [← hKs] at hle
      exact le_trans hKf.2 (WithBot.coe_le_coe.mpr hle)
    · intro ht
      have hmem : J.start ∈ cands :=
        Finset.mem_image.mpr ⟨J, Finset.mem_filter.mpr ⟨hJ, ht⟩, rfl⟩
      exact Finset.min'_le cands J.start hmem
  · simp only [top_le_iff, WithTop.coe_ne_top, false_iff]
    intro ht
    exact hne ⟨J.start, Finset.mem_image.mpr ⟨J, Finset.mem_filter.mpr ⟨hJ, ht⟩, rfl⟩⟩

/-- `roundEnd P` is monotone in `t`. -/
theorem roundEnd_mono (P : Finset (Interval α)) {t₁ t₂ : WithBot α} (h : t₁ ≤ t₂) :
    roundEnd P t₁ ≤ roundEnd P t₂ := by
  unfold roundEnd
  dsimp only
  set c₁ := (P.filter (fun K => t₁ ≤ (K.start : WithBot α))).image Interval.start
  set c₂ := (P.filter (fun K => t₂ ≤ (K.start : WithBot α))).image Interval.start
  have hsub : c₂ ⊆ c₁ := by
    intro s hs
    rw [Finset.mem_image] at hs ⊢
    obtain ⟨K, hK, rfl⟩ := hs
    rw [Finset.mem_filter] at hK
    exact ⟨K, Finset.mem_filter.mpr ⟨hK.1, le_trans h hK.2⟩, rfl⟩
  by_cases h1 : c₁.Nonempty <;> by_cases h2 : c₂.Nonempty
  · simp only [h1, h2, ↓reduceDIte, WithTop.coe_le_coe]
    exact Finset.min'_le c₁ _ (hsub (Finset.min'_mem c₂ h2))
  · simp only [h1, h2, ↓reduceDIte]; exact le_top
  · exact False.elim (h1 (Finset.Nonempty.mono hsub h2))
  · simp only [h1, h2, ↓reduceDIte]; exact le_rfl

/-- Pick the available machine maximizing `slots j`, breaking ties in favor of the **largest**
machine index (by scanning `(List.finRange m).reverse`). -/
@[expose] def latestAvailSlot (m : ℕ) (slots : Fin m → Slot α) (J : Interval α) :
    Option (Fin m) :=
  listArgmax (fun j => slots j)
    ((List.finRange m).reverse.filter (fun j => decide (Slot.avail (slots j) J)))

/-- Expand `latestAvailSlot` as `listArgmax` over available machines in reverse index order. -/
theorem latestAvailSlot_eq_listArgmax (m : ℕ) (slots : Fin m → Slot α) (J : Interval α) :
    latestAvailSlot m slots J =
      listArgmax (fun j => slots j)
        ((List.finRange m).reverse.filter (fun j => decide (Slot.avail (slots j) J))) := rfl

/-- One step of the part-local `Slot` greedy algorithm. -/
@[expose] def slotStep (m : ℕ) (slots : Fin m → Slot α) (J : Interval α) :
    (Fin m → Slot α) × ℕ :=
  match latestAvailSlot m slots J with
  | none => (slots, 0)
  | some jstar => (Function.update slots jstar (.real J), 1)

/-- `slotStep` leaves `slots` unchanged with `0` accepted when no slot is available. -/
theorem slotStep_of_none {m : ℕ} {slots : Fin m → Slot α} {J : Interval α}
    (h : latestAvailSlot m slots J = none) : slotStep m slots J = (slots, 0) := by
  simp [slotStep, h]

/-- `slotStep` updates `jstar` to `.real J` with `1` accepted when available. -/
theorem slotStep_of_some {m : ℕ} {slots : Fin m → Slot α} {J : Interval α} {jstar : Fin m}
    (h : latestAvailSlot m slots J = some jstar) :
    slotStep m slots J = (Function.update slots jstar (.real J), 1) := by
  simp [slotStep, h]

/-- Run `slotStep` across a list of intervals. -/
@[expose] def slotSimList (m : ℕ) (slots : Fin m → Slot α) :
    List (Interval α) → (Fin m → Slot α) × ℕ
  | [] => (slots, 0)
  | J :: rest =>
    let st := slotStep m slots J
    let tail := slotSimList m st.1 rest
    (tail.1, st.2 + tail.2)

/-- `slotSimList` on `[]` returns `(slots, 0)`. -/
theorem slotSimList_nil (m : ℕ) (slots : Fin m → Slot α) :
    slotSimList m slots [] = (slots, 0) := rfl

/-- `slotSimList` recurrence on `J :: rest`. -/
theorem slotSimList_cons (m : ℕ) (slots : Fin m → Slot α) (J : Interval α)
    (rest : List (Interval α)) :
    slotSimList m slots (J :: rest) =
      let st := slotStep m slots J
      let tail := slotSimList m st.1 rest
      (tail.1, st.2 + tail.2) := rfl

/-- Multiset of slots represented by `slots : Fin m → Slot α`. -/
@[expose] def slotsMultiset {m : ℕ} (slots : Fin m → Slot α) : Multiset (Slot α) :=
  ((List.finRange m).map slots : Multiset (Slot α))

/-- Expand `slotsMultiset` as the multiset of `List.finRange m` mapped by `slots`. -/
theorem slotsMultiset_eq_map {m : ℕ} (slots : Fin m → Slot α) :
    slotsMultiset slots = ((List.finRange m).map slots : Multiset (Slot α)) := rfl

private theorem mem_slotsMultiset {m : ℕ} {slots : Fin m → Slot α} {x : Slot α} :
    x ∈ slotsMultiset slots ↔ ∃ j : Fin m, slots j = x := by
  simp [slotsMultiset, List.mem_finRange]

private theorem slotsMultiset_update {m : ℕ} (slots : Fin m → Slot α) (jstar : Fin m)
    (v : Slot α) :
    slotsMultiset (Function.update slots jstar v) =
      (slotsMultiset slots).erase (slots jstar) + {v} := by
  unfold slotsMultiset
  have hperm : ∀ (l : List (Fin m)), l.Nodup → jstar ∈ l →
      ((l.map (Function.update slots jstar v) : List (Slot α)) : Multiset (Slot α)) =
        (((l.map slots : List (Slot α)) : Multiset (Slot α)).erase (slots jstar)) + {v} := by
    intro l hnd hmem
    induction l with
    | nil => cases hmem
    | cons a tl ih =>
      obtain ⟨ha_not, htl_nd⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hmem with rfl | htl
      · have hmap : tl.map (Function.update slots jstar v) = tl.map slots :=
          List.map_congr_left fun k hk =>
            Function.update_of_ne (fun (h : k = jstar) => ha_not (h ▸ hk)) v slots
        simp only [List.map_cons, Function.update_self, hmap]
        change v ::ₘ (tl.map slots : Multiset (Slot α)) =
          (slots jstar ::ₘ (tl.map slots : Multiset (Slot α))).erase (slots jstar) + {v}
        rw [Multiset.erase_cons_head, add_comm]
        rfl
      · have hne : a ≠ jstar := fun h => ha_not (h ▸ htl)
        simp only [List.map_cons, Function.update_of_ne hne]
        change slots a ::ₘ (tl.map (Function.update slots jstar v) : Multiset (Slot α)) =
          (slots a ::ₘ (tl.map slots : Multiset (Slot α))).erase (slots jstar) + {v}
        rw [ih htl_nd htl]
        have hmem_tl : slots jstar ∈ ((tl.map slots : List (Slot α)) : Multiset (Slot α)) :=
          Multiset.mem_coe.mpr (List.mem_map.mpr ⟨jstar, htl, rfl⟩)
        by_cases heq : slots a = slots jstar
        · rw [heq, Multiset.erase_cons_head]
          rw [← Multiset.cons_add, Multiset.cons_erase hmem_tl]
        · rw [Multiset.erase_cons_tail _ heq]
          rw [← Multiset.cons_add]
  exact hperm (List.finRange m) (List.nodup_finRange m) (List.mem_finRange jstar)

theorem latestAvailSlot_eq_none_iff {m : ℕ} {slots : Fin m → Slot α} {J : Interval α} :
    latestAvailSlot m slots J = none ↔ ∀ j : Fin m, ¬ Slot.avail (slots j) J := by
  rw [latestAvailSlot, listArgmax_eq_none_iff', List.filter_eq_nil_iff]
  simp [List.mem_finRange]

theorem latestAvailSlot_spec {m : ℕ} {slots : Fin m → Slot α} {J : Interval α} {jstar : Fin m}
    (h : latestAvailSlot m slots J = some jstar) :
    Slot.avail (slots jstar) J ∧
      ∀ j : Fin m, Slot.avail (slots j) J → slots j ≤ slots jstar := by
  have hmem := listArgmax_mem' h
  rw [List.mem_filter] at hmem
  refine ⟨of_decide_eq_true hmem.2, fun j hj => ?_⟩
  exact le_listArgmax' (f := slots) h
    (List.mem_filter.mpr ⟨List.mem_reverse.mpr (List.mem_finRange j), decide_eq_true hj⟩)

private theorem listArgmax_reverse_largest {m : ℕ} {β : Type*} [LinearOrder β]
    (f : Fin m → β) (p : Fin m → Bool) {jstar : Fin m}
    (h : listArgmax f ((List.finRange m).reverse.filter p) = some jstar) :
    ∀ j : Fin m, p j = true → f j = f jstar → j ≤ jstar := by
  have hdec : ((List.finRange m).reverse.filter p).Pairwise (· > ·) := by
    refine List.Pairwise.filter p ?_
    rw [List.pairwise_reverse]
    have hp := List.pairwise_lt_finRange m
    exact hp.imp fun hab => hab
  have hgen : ∀ (l : List (Fin m)), l.Pairwise (· > ·) →
      ∀ {x : Fin m}, listArgmax f l = some x → ∀ y ∈ l, f y = f x → y ≤ x := by
    intro l hpw
    induction l with
    | nil => intro x hx; simp [listArgmax_nil] at hx
    | cons a tl ih =>
      intro x hx y hy hfeq
      obtain ⟨ha_gt, htl_pw⟩ := List.pairwise_cons.mp hpw
      simp only [listArgmax_cons, Option.some.injEq] at hx
      by_cases hmax : ∀ z ∈ tl, f z ≤ f a
      · have hfold : ∀ (ts : List (Fin m)), (∀ z ∈ ts, f z ≤ f a) →
            ts.foldl (fun best z => if f best < f z then z else best) a = a := by
          intro ts hts
          induction ts with
          | nil => rfl
          | cons b bs ihb =>
            simp only [List.foldl_cons]
            have hnot : ¬ f a < f b := not_lt_of_ge (hts b (List.mem_cons_self ..))
            simp only [hnot, ↓reduceIte]
            exact ihb (fun z hz => hts z (List.mem_cons_of_mem b hz))
        have hxa : x = a := by rw [← hx, hfold tl hmax]
        subst hxa
        rcases List.mem_cons.mp hy with rfl | hytl
        · exact le_rfl
        · exact le_of_lt (ha_gt y hytl)
      · push Not at hmax
        obtain ⟨z₀, hz₀_tl, hz₀_gt⟩ := hmax
        have hfx_gt : f a < f x := by
          have hz_le := le_listArgmax' (f := f) (l := a :: tl) (x := x)
            (by simp only [listArgmax_cons, hx]) (List.mem_cons_of_mem a hz₀_tl)
          exact lt_of_lt_of_le hz₀_gt hz_le
        rcases List.mem_cons.mp hy with rfl | hytl
        · exact absurd hfeq (ne_of_lt hfx_gt)
        · cases htl_eq : tl with
          | nil => rw [htl_eq] at hz₀_tl; cases hz₀_tl
          | cons b bs =>
            subst htl_eq
            have hrec : ∀ (u v : Fin m) (rs : List (Fin m)),
                f u ≤ f v → (∃ w ∈ rs, f v < f w) →
                rs.foldl (fun best z => if f best < f z then z else best) u =
                  rs.foldl (fun best z => if f best < f z then z else best) v := by
              intro u v rs huv
              induction rs generalizing u v with
              | nil => rintro ⟨_, h, _⟩; cases h
              | cons d ds ihd =>
                intro hexv
                simp only [List.foldl_cons]
                by_cases hvd : f v < f d
                · have hud : f u < f d := lt_of_le_of_lt huv hvd
                  simp only [hud, hvd, ↓reduceIte]
                · simp only [hvd, ↓reduceIte]
                  have hexv' : ∃ w ∈ ds, f v < f w := by
                    obtain ⟨w, hw, hlt⟩ := hexv
                    rcases List.mem_cons.mp hw with rfl | hw'
                    · exact absurd hlt hvd
                    · exact ⟨w, hw', hlt⟩
                  by_cases hud : f u < f d
                  · simp only [hud, ↓reduceIte]
                    exact ihd d v (le_of_not_gt hvd) hexv'
                  · simp only [hud, ↓reduceIte]
                    exact ihd u v huv hexv'
            have hfold_eq : (b :: bs).foldl (fun best z => if f best < f z then z else best) a =
                bs.foldl (fun best z => if f best < f z then z else best) b := by
              simp only [List.foldl_cons]
              by_cases hab : f a < f b
              · simp only [hab, ↓reduceIte]
              · simp only [hab, ↓reduceIte]
                have hex' : ∃ w ∈ bs, f a < f w := by
                  rcases List.mem_cons.mp hz₀_tl with rfl | hw'
                  · exact absurd hz₀_gt hab
                  · exact ⟨z₀, hw', hz₀_gt⟩
                exact (hrec b a bs (le_of_not_gt hab) hex').symm
            rw [hfold_eq] at hx
            exact ih htl_pw (by simp [listArgmax_cons, ← hx]) y hytl hfeq
  intro j hj hfeq
  exact hgen _ hdec h j (List.mem_filter.mpr ⟨List.mem_reverse.mpr (List.mem_finRange j), hj⟩) hfeq

/-- `slotStep` depends only on the multiset of slots. -/
theorem slotStep_multiset {m : ℕ} {s₁ s₂ : Fin m → Slot α}
    (hm : slotsMultiset s₁ = slotsMultiset s₂) (J : Interval α) :
    (slotStep m s₁ J).2 = (slotStep m s₂ J).2 ∧
    slotsMultiset (slotStep m s₁ J).1 = slotsMultiset (slotStep m s₂ J).1 := by
  unfold slotStep
  cases h1 : latestAvailSlot m s₁ J with
  | none =>
    have hnone2 : latestAvailSlot m s₂ J = none := by
      rw [latestAvailSlot_eq_none_iff]
      intro j hj
      have hmem : s₂ j ∈ slotsMultiset s₁ := by rw [hm]; exact mem_slotsMultiset.mpr ⟨j, rfl⟩
      obtain ⟨j₁, hj₁⟩ := mem_slotsMultiset.mp hmem
      exact (latestAvailSlot_eq_none_iff.mp h1 j₁) (hj₁.symm ▸ hj)
    rw [hnone2]; exact ⟨rfl, hm⟩
  | some j₁ =>
    obtain ⟨hj₁_av, hj₁_max⟩ := latestAvailSlot_spec h1
    have hex2 : ∃ j₂, Slot.avail (s₂ j₂) J := by
      have hmem : s₁ j₁ ∈ slotsMultiset s₂ := by rw [← hm]; exact mem_slotsMultiset.mpr ⟨j₁, rfl⟩
      obtain ⟨j₂, hj₂⟩ := mem_slotsMultiset.mp hmem
      exact ⟨j₂, hj₂.symm ▸ hj₁_av⟩
    cases h2 : latestAvailSlot m s₂ J with
    | none =>
      obtain ⟨j₂, hj₂⟩ := hex2
      exact absurd hj₂ (latestAvailSlot_eq_none_iff.mp h2 j₂)
    | some j₂ =>
      obtain ⟨hj₂_av, hj₂_max⟩ := latestAvailSlot_spec h2
      have hval_eq : s₁ j₁ = s₂ j₂ := by
        apply le_antisymm
        · have hmem : s₁ j₁ ∈ slotsMultiset s₂ := by
            rw [← hm]; exact mem_slotsMultiset.mpr ⟨j₁, rfl⟩
          obtain ⟨k₂, hk₂⟩ := mem_slotsMultiset.mp hmem
          exact hk₂ ▸ hj₂_max k₂ (hk₂.symm ▸ hj₁_av)
        · have hmem : s₂ j₂ ∈ slotsMultiset s₁ := by
            rw [hm]; exact mem_slotsMultiset.mpr ⟨j₂, rfl⟩
          obtain ⟨k₁, hk₁⟩ := mem_slotsMultiset.mp hmem
          exact hk₁ ▸ hj₁_max k₁ (hk₁.symm ▸ hj₂_av)
      refine ⟨rfl, ?_⟩
      rw [slotsMultiset_update, slotsMultiset_update, hm, hval_eq]

/-- `slotSimList` depends only on the multiset of initial slots. -/
theorem slotSimList_multiset {m : ℕ} {s₁ s₂ : Fin m → Slot α}
    (hm : slotsMultiset s₁ = slotsMultiset s₂) (L : List (Interval α)) :
    (slotSimList m s₁ L).2 = (slotSimList m s₂ L).2 ∧
    slotsMultiset (slotSimList m s₁ L).1 = slotsMultiset (slotSimList m s₂ L).1 := by
  induction L generalizing s₁ s₂ with
  | nil => exact ⟨rfl, hm⟩
  | cons J rest ih =>
    simp only [slotSimList]
    have hst := slotStep_multiset hm J
    have hih := ih hst.2
    exact ⟨by omega, hih.2⟩

/-- Recover real exit end times from sorted entry times `ends` and the exit `Slot` list `sOut`
of part `P` (`main.tex:851-853`). For each `t ∈ ends` in increasing order, if a copy of
`Slot.orig (roundEnd P t)` remains in `sOut`, keep `t` and consume one copy; also keep
`(I.finish : WithBot α)` for every `Slot.real I ∈ sOut`. -/
@[expose] def unroundEnds (P : Finset (Interval α)) :
    List (WithBot α) → List (Slot α) → List (WithBot α)
  | [], sOut =>
    sOut.filterMap fun
      | .real I => some (I.finish : WithBot α)
      | .orig _ => none
  | t :: ts, sOut =>
    let key := Slot.orig (roundEnd P t)
    if key ∈ sOut then
      t :: unroundEnds P ts (sOut.erase key)
    else
      unroundEnds P ts sOut

/-- `unroundEnds` on an empty original-end list retains only the `.real` slot finish times. -/
theorem unroundEnds_nil (P : Finset (Interval α)) (sOut : List (Slot α)) :
    unroundEnds P [] sOut =
      sOut.filterMap (fun | .real I => some (I.finish : WithBot α) | .orig _ => none) := rfl

/-- `unroundEnds` step equation on `t :: ts`. -/
theorem unroundEnds_cons (P : Finset (Interval α)) (t : WithBot α) (ts : List (WithBot α))
    (sOut : List (Slot α)) :
    unroundEnds P (t :: ts) sOut =
      let key := Slot.orig (roundEnd P t)
      if key ∈ sOut then t :: unroundEnds P ts (sOut.erase key)
      else unroundEnds P ts sOut := rfl

/-- Multiset characterization of `unroundEnds`: invariant under any permutation of `sOut`. -/
theorem unroundEnds_perm (P : Finset (Interval α)) (ts : List (WithBot α))
    {s₁ s₂ : List (Slot α)} (hperm : (s₁ : Multiset (Slot α)) = (s₂ : Multiset (Slot α))) :
    (unroundEnds P ts s₁ : Multiset (WithBot α)) =
      (unroundEnds P ts s₂ : Multiset (WithBot α)) := by
  induction ts generalizing s₁ s₂ with
  | nil =>
    unfold unroundEnds
    have h1 : ∀ l : List (Slot α),
        ((l.filterMap fun | .real I => some (I.finish : WithBot α) | .orig _ => none :
            List (WithBot α)) : Multiset (WithBot α)) =
          (l : Multiset (Slot α)).filterMap
            (fun | .real I => some (I.finish : WithBot α) | .orig _ => none) := fun l => by
      induction l with
      | nil => rfl
      | cons a rest ih =>
        cases a with
        | orig u => exact ih
        | real I => exact congrArg (Multiset.cons (I.finish : WithBot α)) ih
    rw [h1 s₁, h1 s₂, hperm]
  | cons t ts ih =>
    unfold unroundEnds
    have hmem_iff : Slot.orig (roundEnd P t) ∈ s₁ ↔ Slot.orig (roundEnd P t) ∈ s₂ := by
      rw [← Multiset.mem_coe, ← Multiset.mem_coe, hperm]
    by_cases h : Slot.orig (roundEnd P t) ∈ s₁
    · have h2 : Slot.orig (roundEnd P t) ∈ s₂ := hmem_iff.mp h
      simp only [h, h2, ↓reduceIte]
      change t ::ₘ (unroundEnds P ts _ : Multiset (WithBot α)) =
        t ::ₘ (unroundEnds P ts _ : Multiset (WithBot α))
      congr 1
      apply ih
      rw [← Multiset.coe_erase, ← Multiset.coe_erase, hperm]
    · have h2 : Slot.orig (roundEnd P t) ∉ s₂ := fun hm => h (hmem_iff.mpr hm)
      simp only [h, h2, ↓reduceIte]
      exact ih hperm

/-- Exact step-level coupling between real end times `cur` and rounded slots `slots` inside part
`P`, with original sorted entry times `initEnds`. -/
private def SlotCoupledExact (P : Finset (Interval α)) {m : ℕ}
    (initEnds cur : Fin m → WithBot α) (slots : Fin m → Slot α) : Prop :=
  (∀ j, match slots j with
    | .orig u => cur j = initEnds j ∧ u = roundEnd P (initEnds j)
    | .real I => cur j = (I.finish : WithBot α) ∧ I ∈ P) ∧
  (∀ i j : Fin m, i < j →
    roundEnd P (initEnds i) = roundEnd P (initEnds j) →
    (∃ u, slots j = .orig u) → (∃ u, slots i = .orig u))

private theorem slotStep_coupled_simStep {P : Finset (Interval α)} (hd : DistinctEndpoints P)
    {m : ℕ} {initEnds cur : Fin m → WithBot α} {slots : Fin m → Slot α}
    (hmono : Monotone initEnds)
    (hlt_P : ∀ j, ∀ K ∈ P, initEnds j < (K.finish : WithBot α))
    (hc : SlotCoupledExact P initEnds cur slots) {J : Interval α} (hJP : J ∈ P) :
    let stS := slotStep m slots J
    let stR := simStep m cur J
    stS.2 = stR.2 ∧
    ∃ cur' : Fin m → WithBot α,
      endsMultiset cur' = endsMultiset stR.1 ∧
      SlotCoupledExact P initEnds cur' stS.1 := by
  obtain ⟨hmatch, hpref⟩ := hc
  have hav_iff : ∀ j : Fin m, Slot.avail (slots j) J ↔ cur j ≤ (J.start : WithBot α) := by
    intro j
    have hj := hmatch j
    cases hs : slots j with
    | orig u =>
      rw [hs] at hj
      rw [Slot.avail, hj.1, hj.2]
      exact roundEnd_le_iff hJP
    | real I =>
      rw [hs] at hj
      rw [Slot.avail, hj.1, WithBot.coe_le_coe]
  have hcur_le_of_slot : ∀ j₁ j₂ : Fin m,
      slots j₁ < slots j₂ → cur j₁ < cur j₂ := by
    intro j₁ j₂ hlt
    have h1 := hmatch j₁; have h2 := hmatch j₂
    cases hs1 : slots j₁ <;> cases hs2 : slots j₂ <;> rw [hs1] at h1 hlt <;> rw [hs2] at h2 hlt
    · change _ < _ at hlt
      rw [h1.1, h2.1]
      rw [h1.2, h2.2] at hlt
      by_contra hge
      exact not_le_of_gt hlt (roundEnd_mono P (le_of_not_gt hge))
    · rw [h1.1, h2.1]; exact hlt_P j₁ _ h2.2
    · exact False.elim hlt
    · rw [h1.1, h2.1, WithBot.coe_lt_coe]
      exact (hd.lt_iff_finish_lt h1.2 h2.2).mp hlt
  unfold slotStep simStep
  cases hS : latestAvailSlot m slots J with
  | none =>
    have hR : latestAvailEnd m cur J = none := by
      rw [latestAvailEnd_eq_none_iff]
      intro j hj
      exact (latestAvailSlot_eq_none_iff.mp hS j) ((hav_iff j).mpr hj)
    rw [hR]
    exact ⟨rfl, cur, rfl, hmatch, hpref⟩
  | some jS =>
    obtain ⟨hjS_av, hjS_max⟩ := latestAvailSlot_spec hS
    have hjS_cur : cur jS ≤ (J.start : WithBot α) := (hav_iff jS).mp hjS_av
    cases hR : latestAvailEnd m cur J with
    | none =>
      exact absurd hjS_cur (latestAvailEnd_eq_none_iff.mp hR jS)
    | some jR =>
      dsimp only
      obtain ⟨hjR_cur, hjR_max⟩ := latestAvailEnd_spec hR
      have hjR_av : Slot.avail (slots jR) J := (hav_iff jR).mpr hjR_cur
      have hcur_eq : cur jS = cur jR := by
        apply le_antisymm
        · exact hjR_max jS hjS_cur
        · have hle_s : slots jR ≤ slots jS := hjS_max jR hjR_av
          rcases eq_or_lt_of_le hle_s with heq | hlt
          · have hlarge : jR ≤ jS :=
              listArgmax_reverse_largest slots _ hS jR (decide_eq_true hjR_av) heq
            have h1 := hmatch jR; have h2 := hmatch jS
            cases hsR : slots jR <;> cases hsS : slots jS <;>
              rw [hsR] at h1 heq <;> rw [hsS] at h2 heq
            · rw [h1.1, h2.1]; exact hmono hlarge
            · cases heq
            · cases heq
            · cases heq; rw [h1.1, h2.1]
          · exact le_of_lt (hcur_le_of_slot jR jS hlt)
      refine ⟨rfl, Function.update cur jS (J.finish : WithBot α), ?_, ?_, ?_⟩
      · rw [endsMultiset_update, endsMultiset_update, hcur_eq]
      · intro j
        by_cases hj : j = jS
        · subst hj
          simp only [Function.update_self]
          exact ⟨trivial, hJP⟩
        · simp only [Function.update_of_ne hj]
          exact hmatch j
      · intro i j hij hreq ⟨u, hsj⟩
        have hj_ne : j ≠ jS := by
          rintro rfl
          rw [Function.update_self] at hsj
          cases hsj
        rw [Function.update_of_ne hj_ne] at hsj
        have hsi_orig : ∃ u', slots i = .orig u' := hpref i j hij hreq ⟨u, hsj⟩
        obtain ⟨u', hsi⟩ := hsi_orig
        have hi_ne : i ≠ jS := by
          rintro rfl
          have hsj_eq : slots j = .orig (roundEnd P (initEnds j)) := by
            have hj_m := hmatch j; rw [hsj] at hj_m; rw [hsj, hj_m.2]
          have hsi_eq : slots i = .orig (roundEnd P (initEnds i)) := by
            have hi_m := hmatch i; rw [hsi] at hi_m; rw [hsi, hi_m.2]
          have hsame : slots j = slots i := by rw [hsj_eq, hsi_eq, hreq]
          have hj_av : Slot.avail (slots j) J := hsame ▸ hjS_av
          have hle_ij : j ≤ i :=
            listArgmax_reverse_largest slots _ hS j (decide_eq_true hj_av) hsame
          exact not_le_of_gt hij hle_ij
        rw [Function.update_of_ne hi_ne]
        exact ⟨u', hsi⟩

private theorem unroundEnds_of_coupled {P : Finset (Interval α)} {m : ℕ}
    {initEnds cur : Fin m → WithBot α} {slots : Fin m → Slot α}
    (hc : SlotCoupledExact P initEnds cur slots) :
    (unroundEnds P ((List.finRange m).map initEnds) ((List.finRange m).map slots) :
      Multiset (WithBot α)) = endsMultiset cur := by
  obtain ⟨hmatch, hpref⟩ := hc
  -- Prove a generalized prefix statement over arbitrary index lists `idxs` sorted strictly `<`
  have hgen : ∀ (idxs : List (Fin m)) (sRem : List (Slot α)),
      idxs.Pairwise (· < ·) →
      (∀ i ∈ idxs, ∀ j ∈ idxs, i < j →
        roundEnd P (initEnds i) = roundEnd P (initEnds j) →
        (∃ u, slots j = .orig u) → (∃ u, slots i = .orig u)) →
      (sRem : Multiset (Slot α)) = ((idxs.map slots : List (Slot α)) : Multiset (Slot α)) →
      (unroundEnds P (idxs.map initEnds) sRem : Multiset (WithBot α)) =
        ((idxs.map cur : List (WithBot α)) : Multiset (WithBot α)) := by
    intro idxs
    induction idxs with
    | nil =>
      intro sRem _ _ hEq
      have hs0 : sRem = [] := by
        simpa using hEq
      subst hs0
      rfl
    | cons a tl ih =>
      intro sRem hpw hpr hEq
      obtain ⟨ha_lt, htl_pw⟩ := List.pairwise_cons.mp hpw
      simp only [List.map_cons, unroundEnds]
      have hpr_tl : ∀ i ∈ tl, ∀ j ∈ tl, i < j →
          roundEnd P (initEnds i) = roundEnd P (initEnds j) →
          (∃ u, slots j = .orig u) → (∃ u, slots i = .orig u) :=
        fun i hi j hj => hpr i (List.mem_cons_of_mem a hi) j (List.mem_cons_of_mem a hj)
      have hm_a := hmatch a
      cases hsa : slots a with
      | orig u =>
        rw [hsa] at hm_a
        have hu_eq : u = roundEnd P (initEnds a) := hm_a.2
        have hmem_s : Slot.orig (roundEnd P (initEnds a)) ∈ sRem := by
          rw [← Multiset.mem_coe, hEq, List.map_cons, hsa, hu_eq]
          exact Multiset.mem_coe.mpr (List.mem_cons_self ..)
        simp only [hmem_s, ↓reduceIte]
        rw [hm_a.1]
        change initEnds a ::ₘ (unroundEnds P _ _ : Multiset (WithBot α)) =
          initEnds a ::ₘ (tl.map cur : Multiset (WithBot α))
        congr 1
        apply ih (sRem.erase (Slot.orig (roundEnd P (initEnds a)))) htl_pw hpr_tl
        rw [← Multiset.coe_erase, hEq, List.map_cons, hsa, hu_eq]
        exact Multiset.erase_cons_head (Slot.orig (roundEnd P (initEnds a)))
          (tl.map slots : Multiset (Slot α))
      | real I =>
        rw [hsa] at hm_a
        have hnot_s : Slot.orig (roundEnd P (initEnds a)) ∉ sRem := by
          intro hmem
          rw [← Multiset.mem_coe, hEq, Multiset.mem_coe, List.mem_map] at hmem
          obtain ⟨j, hj_mem, hj_eq⟩ := hmem
          rcases List.mem_cons.mp hj_mem with rfl | hj_tl
          · rw [hsa] at hj_eq; cases hj_eq
          · have hjm := hmatch j
            rw [hj_eq] at hjm
            have hreq : roundEnd P (initEnds a) = roundEnd P (initEnds j) := hjm.2
            have ha_orig := hpr a (List.mem_cons_self ..) j (List.mem_cons_of_mem a hj_tl)
              (ha_lt j hj_tl) hreq ⟨_, hj_eq⟩
            obtain ⟨_, ha_o⟩ := ha_orig
            rw [hsa] at ha_o; cases ha_o
        simp only [hnot_s, ↓reduceIte]
        have hperm_rem : (sRem : Multiset (Slot α)) =
            (Slot.real I :: tl.map slots : Multiset (Slot α)) := by
          rw [hEq, List.map_cons, hsa]
        -- Pass `Slot.real I` untouched through the remaining `ts` to the base `filterMap`
        have hpass : ∀ (ts : List (WithBot α)) (rs : List (Slot α)),
            (unroundEnds P ts (Slot.real I :: rs) : Multiset (WithBot α)) =
              (I.finish : WithBot α) ::ₘ (unroundEnds P ts rs : Multiset (WithBot α)) := by
          intro ts
          induction ts with
          | nil =>
            intro rs
            simp [unroundEnds, List.filterMap]
          | cons b bs ihb =>
            intro rs
            simp only [unroundEnds]
            have hne : Slot.orig (roundEnd P b) ≠ Slot.real I := by intro h; cases h
            have hmem_iff : Slot.orig (roundEnd P b) ∈ Slot.real I :: rs ↔
                Slot.orig (roundEnd P b) ∈ rs := by
              simp [hne]
            by_cases hb : Slot.orig (roundEnd P b) ∈ rs
            · have hb' : Slot.orig (roundEnd P b) ∈ Slot.real I :: rs := hmem_iff.mpr hb
              have her : (Slot.real I :: rs).erase (Slot.orig (roundEnd P b)) =
                  Slot.real I :: rs.erase (Slot.orig (roundEnd P b)) := by
                simp [hne.symm]
              simp only [hb, hb', ↓reduceIte, her]
              change b ::ₘ (unroundEnds P bs (Slot.real I :: _) : Multiset (WithBot α)) =
                (I.finish : WithBot α) ::ₘ b ::ₘ (unroundEnds P bs _ : Multiset (WithBot α))
              rw [ihb, Multiset.cons_swap]
            · have hb' : Slot.orig (roundEnd P b) ∉ Slot.real I :: rs := fun h => hb (hmem_iff.mp h)
              simp only [hb, hb', ↓reduceIte]
              exact ihb rs
        rw [unroundEnds_perm P (tl.map initEnds) hperm_rem, hpass,
          ih (tl.map slots) htl_pw hpr_tl rfl, hm_a.1]
        rfl
  exact hgen (List.finRange m) ((List.finRange m).map slots)
    (List.pairwise_lt_finRange m) (fun i _ j _ => hpref i j) rfl

/-- **Exact finish-time part rounding & unrounding (`main.tex:834-854`)**:
For any finish-time part `P` with distinct endpoints, any monotone entry vector `ends` strictly
before every finish time in `P`, and any list `L` of elements of `P`, rounding `ends` via
`roundEnd P`, running `slotSimList`, and unrounding via `unroundEnds` reproduces the EXACT
accepted count and EXACT exit end-time multiset of `simList`. -/
theorem round_unround_exact {P : Finset (Interval α)} (hd : DistinctEndpoints P)
    {m : ℕ} (ends : Fin m → WithBot α) (hmono : Monotone ends)
    (hlt_P : ∀ j, ∀ K ∈ P, ends j < (K.finish : WithBot α))
    (L : List (Interval α)) (hLP : ∀ K ∈ L, K ∈ P) :
    let initSlots : Fin m → Slot α := fun j => Slot.orig (roundEnd P (ends j))
    let resS := slotSimList m initSlots L
    let resR := simList m ends L
    resS.2 = resR.2 ∧
    (unroundEnds P ((List.finRange m).map ends) ((List.finRange m).map resS.1) :
      Multiset (WithBot α)) = endsMultiset resR.1 := by
  have hgen : ∀ (L : List (Interval α)), (∀ K ∈ L, K ∈ P) →
      ∀ (cur : Fin m → WithBot α) (slots : Fin m → Slot α),
        SlotCoupledExact P ends cur slots →
        (slotSimList m slots L).2 = (simList m cur L).2 ∧
        ∃ curOut : Fin m → WithBot α,
          endsMultiset curOut = endsMultiset (simList m cur L).1 ∧
          SlotCoupledExact P ends curOut (slotSimList m slots L).1 := by
    intro L
    induction L with
    | nil =>
      intro _ cur slots hc
      exact ⟨rfl, cur, rfl, hc⟩
    | cons J rest ih =>
      intro hmem cur slots hc
      have hJP : J ∈ P := hmem J (List.mem_cons_self ..)
      have hrestP : ∀ K ∈ rest, K ∈ P := fun K hK => hmem K (List.mem_cons_of_mem J hK)
      obtain ⟨hst_c, cur₁, hms₁, hc₁⟩ := slotStep_coupled_simStep hd hmono hlt_P hc hJP
      obtain ⟨hrest_c, cur₂, hms₂, hc₂⟩ := ih hrestP cur₁ (slotStep m slots J).1 hc₁
      have hms_sim := simList_multiset hms₁ rest
      refine ⟨?_, cur₂, hms₂.trans hms_sim.2, hc₂⟩
      simp only [slotSimList, simList]
      omega
  have hc0 : SlotCoupledExact P ends ends (fun j => Slot.orig (roundEnd P (ends j))) :=
    ⟨fun j => ⟨rfl, rfl⟩, fun i _ _ _ _ => ⟨roundEnd P (ends i), rfl⟩⟩
  obtain ⟨hcnt, curOut, hmsOut, hcOut⟩ := hgen L hLP ends _ hc0
  exact ⟨hcnt, (unroundEnds_of_coupled hcOut).trans hmsOut⟩

end SlotRounding

end Papers.arxiv_2203_14310
