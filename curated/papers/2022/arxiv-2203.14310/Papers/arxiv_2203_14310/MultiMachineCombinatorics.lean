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

public import Papers.arxiv_2203_14310.MultiMachineSlot
import Mathlib.Tactic.Linarith

/-!
# Multi-Machine Inactive Containment & Greedy-Tree Skipping (§3)

This module formalizes:

1. **Inactive containment (`lemma:inactive_active_inside`, `main.tex:877-893`)**: if an inactive
   interval `I` is accepted, both the latest interval inside `I` and the latest active interval
   inside `I` remain in the greedy state at time `I.finish`.
2. **Greedy-tree skipping (`lemma:greedy_tree_skip`, `main.tex:895-911`)**:
   - Public Case-1 disproofs `lemma_greedy_tree_skip_counterexample_m2` and
     `lemma_greedy_tree_skip_counterexample_m3` refuting the literal statement without pairwise
     overlap on reachable all-active states for `m = 2` and `m = 3`.
   - Repaired theorem `lemma_greedy_tree_skip` under the pairwise-overlapping hypothesis, plus
     `lemma_greedy_tree_skip_at_star` describing the acceptance of `I_*`.

## Main definitions

- `greedyPrefix`, `InGreedyState`.
- `earliestCommonAnc`, `beforeAnc`, `skipChainPrefix`, `skipChainLast`.

## Main results

- `lemma_inactive_active_inside`.
- `lemma_greedy_tree_skip_counterexample_m2`, `lemma_greedy_tree_skip_counterexample_m3`.
- `lemma_greedy_tree_skip`, `lemma_greedy_tree_skip_at_star`.
-/

public section

namespace Papers.arxiv_2203_14310

universe u

section InactiveInside

variable {α : Type u} [LinearOrder α]

/-- Prefix of `greedyISPlus m S` up to and including interval `I` (all intervals `K ∈ S` with
`K ≤ I` in finish order). -/
@[expose] def greedyPrefix (m : ℕ) (S : Finset (Interval α)) (I : Interval α) :
    Fin m → Finset (Interval α) :=
  greedyISPlusList m ((S.filter (fun K => K ≤ I)).sort (· ≤ ·))

/-- Membership in the greedy state `G_I` at time `I.finish`: some machine's latest accepted
interval up to time `I.finish` is `K`. -/
@[expose] def InGreedyState (m : ℕ) (S : Finset (Interval α)) (I K : Interval α) : Prop :=
  ∃ j : Fin m, machineEnd (greedyPrefix m S I j) = (K.finish : WithBot α) ∧
    K ∈ greedyPrefix m S I j

instance instDecidableInGreedyState (m : ℕ) (S : Finset (Interval α)) (I K : Interval α) :
    Decidable (InGreedyState m S I K) := by
  unfold InGreedyState; infer_instance

private theorem list_eq_of_multiset_of_le {L₁ L₂ : List (Interval α)}
    (hperm : (L₁ : Multiset (Interval α)) = (L₂ : Multiset (Interval α)))
    (h1 : L₁.Pairwise (· ≤ ·)) (h2 : L₂.Pairwise (· ≤ ·)) : L₁ = L₂ :=
  (Multiset.coe_eq_coe.mp hperm).eq_of_pairwise (fun _ _ _ _ a b => le_antisymm a b) h1 h2

private theorem sort_filter_le_split (S : Finset (Interval α)) {I : Interval α} (hI : I ∈ S) :
    (S.filter (fun K => K ≤ I)).sort (· ≤ ·) =
      (S.filter (fun K => K < I)).sort (· ≤ ·) ++ [I] := by
  apply list_eq_of_multiset_of_le
  · have hnd1 : ((S.filter (fun K => K ≤ I)).sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
    have hnd2 : ((S.filter (fun K => K < I)).sort (· ≤ ·) ++ [I]).Nodup := by
      rw [List.nodup_append]
      refine ⟨Finset.sort_nodup _ _, List.nodup_singleton I, fun a ha b hb heq => ?_⟩
      rw [List.mem_singleton] at hb; subst hb; subst heq
      rw [Finset.mem_sort, Finset.mem_filter] at ha
      exact lt_irrefl _ ha.2
    have hiff : ∀ x, x ∈ (S.filter (fun K => K ≤ I)).sort (· ≤ ·) ↔
        x ∈ (S.filter (fun K => K < I)).sort (· ≤ ·) ++ [I] := by
      intro x
      simp only [Finset.mem_sort, Finset.mem_filter, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨hxS, hle⟩
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl ⟨hxS, hlt⟩
      · rintro (⟨hxS, hlt⟩ | rfl)
        · exact ⟨hxS, le_of_lt hlt⟩
        · exact ⟨hI, le_rfl⟩
    exact Multiset.coe_eq_coe.mpr ((List.perm_ext_iff_of_nodup hnd1 hnd2).mpr hiff)
  · exact Finset.pairwise_sort _ _
  · rw [List.pairwise_append]
    refine ⟨Finset.pairwise_sort _ _, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    rw [List.mem_singleton] at hb; subst hb
    rw [Finset.mem_sort, Finset.mem_filter] at ha
    exact le_of_lt ha.2

private theorem sort_filter_le_append (S : Finset (Interval α)) {J I : Interval α} (hJI : J ≤ I) :
    (S.filter (fun K => K ≤ I)).sort (· ≤ ·) =
      (S.filter (fun K => K ≤ J)).sort (· ≤ ·) ++
      (S.filter (fun K => J < K ∧ K ≤ I)).sort (· ≤ ·) := by
  apply list_eq_of_multiset_of_le
  · have hnd1 := Finset.sort_nodup (S.filter (fun K => K ≤ I)) (· ≤ ·)
    have hnd2 : ((S.filter (fun K => K ≤ J)).sort (· ≤ ·) ++
        (S.filter (fun K => J < K ∧ K ≤ I)).sort (· ≤ ·)).Nodup := by
      rw [List.nodup_append]
      refine ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, fun a ha b hb heq => ?_⟩
      subst heq
      rw [Finset.mem_sort, Finset.mem_filter] at ha hb
      exact not_lt_of_ge ha.2 hb.2.1
    have hiff : ∀ x, x ∈ (S.filter (fun K => K ≤ I)).sort (· ≤ ·) ↔
        x ∈ (S.filter (fun K => K ≤ J)).sort (· ≤ ·) ++
          (S.filter (fun K => J < K ∧ K ≤ I)).sort (· ≤ ·) := by
      intro x
      simp only [Finset.mem_sort, Finset.mem_filter, List.mem_append]
      constructor
      · rintro ⟨hxS, hxI⟩
        by_cases hxJ : x ≤ J
        · exact Or.inl ⟨hxS, hxJ⟩
        · exact Or.inr ⟨hxS, lt_of_not_ge hxJ, hxI⟩
      · rintro (⟨hxS, hxJ⟩ | ⟨hxS, _, hxI⟩)
        · exact ⟨hxS, le_trans hxJ hJI⟩
        · exact ⟨hxS, hxI⟩
    exact Multiset.coe_eq_coe.mpr ((List.perm_ext_iff_of_nodup hnd1 hnd2).mpr hiff)
  · exact Finset.pairwise_sort _ _
  · rw [List.pairwise_append]
    refine ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _, fun a ha b hb => ?_⟩
    rw [Finset.mem_sort, Finset.mem_filter] at ha hb
    exact le_of_lt (lt_of_le_of_lt ha.2 hb.2.1)

private theorem machineEnd_foldl_mono (m : ℕ) (sched : Fin m → Finset (Interval α))
    (L : List (Interval α)) (j : Fin m) :
    machineEnd (sched j) ≤ machineEnd (L.foldl (greedyISPlusStep m) sched j) := by
  induction L generalizing sched with
  | nil => exact le_rfl
  | cons K rest ih =>
    simp only [List.foldl_cons]
    refine le_trans ?_ (ih (greedyISPlusStep m sched K))
    have hst := (greedyISPlusStep_eq_simStep m sched K).1
    have hst_j := congrFun hst j
    rw [hst_j]
    cases h : latestAvailEnd m (fun k => machineEnd (sched k)) K with
    | none => rw [simStep_of_none h]
    | some jstar =>
      rw [simStep_of_some h]
      dsimp only
      by_cases hj : j = jstar
      · subst hj
        rw [Function.update_self]
        exact le_trans (latestAvailEnd_spec h).1 (WithBot.coe_le_coe.mpr (le_of_lt K.lt))
      · rw [Function.update_of_ne hj]

private theorem machineEnd_insert_of_le_aux {T : Finset (Interval α)} {I : Interval α}
    (h : machineEnd T ≤ (I.start : WithBot α)) :
    machineEnd (insert I T) = (I.finish : WithBot α) := by
  have hne : (insert I T).Nonempty := Finset.insert_nonempty I T
  rw [machineEnd_of_nonempty hne]
  congr 1
  apply congrArg Interval.finish
  apply le_antisymm
  · rw [Finset.max'_le_iff]
    intro K hK
    rcases Finset.mem_insert.mp hK with rfl | hKT
    · exact le_rfl
    · have hle : ∀ X ∈ T, X.finish ≤ I.start := machineEnd_le_coe_iff.mp h
      exact le_of_lt (Or.inl (lt_of_le_of_lt (hle K hKT) I.lt))
  · exact Finset.le_max' _ _ (Finset.mem_insert_self I T)

/-- **Lemma (`lemma:inactive_active_inside`, `main.tex:877-893`)**:
If an inactive interval `I ∈ S` is accepted in the `m`-machine greedy algorithm (`I ∈ G_I`), then:
1. the latest (maximum in `· ≤ ·`) interval `J` strictly contained inside `I` belongs to `G_I`;
2. the latest active interval `J_act ∈ activeSet S` strictly contained inside `I` ALSO belongs
   to `G_I` (used for form `(c)` in §3.1 and compressible type `(a)` in §3.2). -/
theorem lemma_inactive_active_inside {S : Finset (Interval α)} {m : ℕ} {I J : Interval α}
    (hIS : I ∈ S) (hJS : J ∈ S) (hJne : J ≠ I)
    (hJs : I.start ≤ J.start) (hJf : J.finish ≤ I.finish)
    (hI_in : InGreedyState m S I I)
    (hJ_latest : ∀ K ∈ S, K ≠ I → I.start ≤ K.start → K.finish ≤ I.finish →
      (J ∈ activeSet S → K ∈ activeSet S) → K ≤ J) :
    InGreedyState m S I J := by
  have hJltI : J < I := by
    rcases eq_or_lt_of_le hJf with hfeq | hflt
    · right
      refine ⟨hfeq, ?_⟩
      rcases eq_or_lt_of_le hJs with hseq | hslt
      · exfalso; exact hJne (Interval.ext hseq.symm hfeq)
      · exact hslt
    · exact Or.inl hflt
  have hex_avail_I : ∃ j_I : Fin m,
      machineEnd (greedyISPlusList m ((S.filter (fun K => K < I)).sort (· ≤ ·)) j_I) ≤
        (I.start : WithBot α) := by
    obtain ⟨j₀, _, hI_mem⟩ := hI_in
    unfold greedyPrefix at hI_mem
    rw [sort_filter_le_split S hIS, greedyISPlusList_append_singleton] at hI_mem
    set prev := greedyISPlusList m ((S.filter (fun K => K < I)).sort (· ≤ ·))
    have hInot_prev : I ∉ prev j₀ := by
      intro hm
      have hsub : ∀ L : List (Interval α), ∀ j K, K ∈ greedyISPlusList m L j → K ∈ L := by
        intro L
        induction L using List.reverseRecOn with
        | nil => intro j K hK; simp [greedyISPlusList_nil] at hK
        | append_singleton xs a ih =>
          intro j K hK
          rw [greedyISPlusList_append_singleton] at hK
          cases hlat : latestAvailMachine m (greedyISPlusList m xs) a with
          | none =>
            rw [greedyISPlusStep_of_none hlat] at hK
            exact List.mem_append_left [a] (ih j K hK)
          | some jstar =>
            rw [greedyISPlusStep_of_some hlat] at hK
            by_cases hj : j = jstar
            · subst hj; rw [Function.update_self, Finset.mem_insert] at hK
              rcases hK with rfl | hK'
              · exact List.mem_append_right _ (List.mem_singleton_self _)
              · exact List.mem_append_left _ (ih j K hK')
            · rw [Function.update_of_ne hj] at hK
              exact List.mem_append_left _ (ih j K hK)
      have hIm := hsub _ j₀ I hm
      rw [Finset.mem_sort, Finset.mem_filter] at hIm
      exact lt_irrefl _ hIm.2
    cases hlat : latestAvailMachine m prev I with
    | none => rw [greedyISPlusStep_of_none hlat] at hI_mem; exact absurd hI_mem hInot_prev
    | some jstar => exact ⟨jstar, (latestAvailEnd_spec hlat).1⟩
  obtain ⟨j_I, hjI_le⟩ := hex_avail_I
  have hprefix_JI : (S.filter (fun K => K < I)).sort (· ≤ ·) =
      (S.filter (fun K => K < J)).sort (· ≤ ·) ++
      (S.filter (fun K => J ≤ K ∧ K < I)).sort (· ≤ ·) := by
    apply list_eq_of_multiset_of_le
    · have hnd1 := Finset.sort_nodup (S.filter (fun K => K < I)) (· ≤ ·)
      have hnd2 : ((S.filter (fun K => K < J)).sort (· ≤ ·) ++
          (S.filter (fun K => J ≤ K ∧ K < I)).sort (· ≤ ·)).Nodup := by
        rw [List.nodup_append]
        refine ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, fun a ha b hb heq => ?_⟩
        subst heq; rw [Finset.mem_sort, Finset.mem_filter] at ha hb
        exact not_le_of_gt ha.2 hb.2.1
      have hiff : ∀ x, x ∈ (S.filter (fun K => K < I)).sort (· ≤ ·) ↔
          x ∈ (S.filter (fun K => K < J)).sort (· ≤ ·) ++
            (S.filter (fun K => J ≤ K ∧ K < I)).sort (· ≤ ·) := by
        intro x
        simp only [Finset.mem_sort, Finset.mem_filter, List.mem_append]
        constructor
        · rintro ⟨hxS, hxI⟩
          by_cases hxJ : x < J
          · exact Or.inl ⟨hxS, hxJ⟩
          · exact Or.inr ⟨hxS, le_of_not_gt hxJ, hxI⟩
        · rintro (⟨hxS, hxJ⟩ | ⟨hxS, _, hxI⟩)
          · exact ⟨hxS, lt_trans hxJ hJltI⟩
          · exact ⟨hxS, hxI⟩
      exact Multiset.coe_eq_coe.mpr ((List.perm_ext_iff_of_nodup hnd1 hnd2).mpr hiff)
    · exact Finset.pairwise_sort _ _
    · rw [List.pairwise_append]
      refine ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _, fun a ha b hb => ?_⟩
      rw [Finset.mem_sort, Finset.mem_filter] at ha hb
      exact le_of_lt (lt_of_lt_of_le ha.2 hb.2.1)
  have hjI_beforeJ :
      machineEnd (greedyISPlusList m ((S.filter (fun K => K < J)).sort (· ≤ ·)) j_I) ≤
        (J.start : WithBot α) := by
    have hmono := machineEnd_foldl_mono m
      (greedyISPlusList m ((S.filter (fun K => K < J)).sort (· ≤ ·)))
      ((S.filter (fun K => J ≤ K ∧ K < I)).sort (· ≤ ·)) j_I
    rw [← greedyISPlusList_append, ← hprefix_JI] at hmono
    exact le_trans hmono (le_trans hjI_le (WithBot.coe_le_coe.mpr hJs))
  set prevJ := greedyISPlusList m ((S.filter (fun K => K < J)).sort (· ≤ ·))
  cases hlatJ : latestAvailMachine m prevJ J with
  | none =>
    exact absurd hjI_beforeJ (latestAvailEnd_eq_none_iff.mp hlatJ j_I)
  | some jJ =>
    have hJ_at_J : machineEnd (greedyPrefix m S J jJ) = (J.finish : WithBot α) ∧
        J ∈ greedyPrefix m S J jJ := by
      unfold greedyPrefix
      rw [sort_filter_le_split S hJS, greedyISPlusList_append_singleton,
        greedyISPlusStep_of_some hlatJ, Function.update_self]
      exact ⟨machineEnd_insert_of_le_aux (latestAvailEnd_spec hlatJ).1, Finset.mem_insert_self J _⟩
    have hstay : ∀ (L : List (Interval α)) (sched : Fin m → Finset (Interval α)),
        machineEnd (sched jJ) = (J.finish : WithBot α) →
        J ∈ sched jJ →
        (∀ M ∈ L, M ∈ S ∧ J < M ∧ M ≤ I) →
        machineEnd (L.foldl (greedyISPlusStep m) sched jJ) = (J.finish : WithBot α) ∧
          J ∈ L.foldl (greedyISPlusStep m) sched jJ := by
      intro L
      induction L with
      | nil => intro sched h1 h2 _; exact ⟨h1, h2⟩
      | cons M rest ih =>
        intro sched h1 h2 hall
        obtain ⟨hMS, hJltM, hMleI⟩ := hall M (List.mem_cons_self ..)
        simp only [List.foldl_cons]
        have hstep : greedyISPlusStep m sched M jJ = sched jJ := by
          cases hlatM : latestAvailMachine m sched M with
          | none => rw [greedyISPlusStep_of_none hlatM]
          | some jM =>
            rw [greedyISPlusStep_of_some hlatM]
            by_cases heq : jJ = jM
            · exfalso
              subst heq
              have hJM : J.finish ≤ M.start := by
                have := (latestAvailEnd_spec hlatM).1
                rw [h1, WithBot.coe_le_coe] at this; exact this
              have hMs : I.start < M.start := lt_of_le_of_lt hJs (lt_of_lt_of_le J.lt hJM)
              have hMf : M.finish ≤ I.finish := Interval.finish_le_of_le hMleI
              have hMneI : M ≠ I := fun h => ne_of_lt hMs (congrArg Interval.start h).symm
              by_cases hJact : J ∈ activeSet S
              · obtain ⟨M', hM'act, hM'c⟩ := exists_active_containedIn hMS
                have hM'S : M' ∈ S := activeSet_subset S hM'act
                have hM'sI : I.start < M'.start := lt_of_lt_of_le hMs hM'c.1
                have hM'neI : M' ≠ I := fun h => ne_of_lt hM'sI (congrArg Interval.start h).symm
                have hM'leJ : M' ≤ J :=
                  hJ_latest M' hM'S hM'neI (le_of_lt hM'sI) (le_trans hM'c.2 hMf) (fun _ => hM'act)
                have hM'f_gt : J.finish < M'.finish :=
                  lt_of_le_of_lt (le_trans hJM hM'c.1) M'.lt
                exact not_lt_of_ge (Interval.finish_le_of_le hM'leJ) hM'f_gt
              · have hMleJ : M ≤ J :=
                  hJ_latest M hMS hMneI (le_of_lt hMs) hMf (fun h => absurd h hJact)
                exact not_lt_of_ge hMleJ hJltM
            · exact Function.update_of_ne heq _ _
        refine ih (greedyISPlusStep m sched M) ?_ ?_
          (fun K hK => hall K (List.mem_cons_of_mem M hK))
        · rw [hstep]; exact h1
        · rw [hstep]; exact h2
    refine ⟨jJ, ?_⟩
    unfold greedyPrefix
    rw [sort_filter_le_append S (le_of_lt hJltI), greedyISPlusList_append]
    exact hstay _ _ hJ_at_J.1 hJ_at_J.2 fun M hM => by
      rw [Finset.mem_sort, Finset.mem_filter] at hM; exact ⟨hM.1, hM.2.1, hM.2.2⟩

end InactiveInside

/-! ### `lemma:greedy_tree_skip` (`main.tex:895-911`): Disproofs & Repaired Theorem -/

section GreedyTreeSkip

/-- **Case-1 Disproof (`m = 2`)** of the unguarded literal statement of `lemma:greedy_tree_skip`
(`main.tex:895-911`): on the 5-interval all-active instance
`S = {(0,2), (1,4), (5,6), (7,8), (10,12)}`, the reachable 2-machine greedy state at time `f₄ = 8`
is `G = {(0,2), (7,8)}` (both active, but non-overlapping). The earliest common ancestor in the
greedy tree is `I_* = (7,8)`, yet `(5,6) ∈ N((0,2), (7,8))` finishes before time `8` and is
never scheduled when resuming greedy from `G` after time `8`. -/
private theorem inGreedyState_of_simList {α : Type u} [LinearOrder α]
    {S : Finset (Interval α)} (hd : DistinctEndpoints S)
    {m : ℕ} {I K : Interval α} (hKS : K ∈ S) (j : Fin m)
    (heq : (simList m (fun _ => ⊥) ((S.filter (fun X => X ≤ I)).sort (· ≤ ·))).1 j =
      (K.finish : WithBot α)) :
    InGreedyState m S I K := by
  have hme : machineEnd (greedyPrefix m S I j) = (K.finish : WithBot α) := by
    unfold greedyPrefix
    have h1 := congrFun (greedyISPlusList_eq_simList m
      ((S.filter (fun X => X ≤ I)).sort (· ≤ ·))).1 j
    exact h1.trans heq
  refine ⟨j, hme, ?_⟩
  by_cases hne : (greedyPrefix m S I j).Nonempty
  · rw [machineEnd_of_nonempty hne, WithBot.coe_eq_coe] at hme
    have hmax_mem : (greedyPrefix m S I j).max' hne ∈ greedyPrefix m S I j :=
      Finset.max'_mem _ hne
    have hsub : greedyPrefix m S I j ⊆ S := by
      intro X hX
      have hL : ∀ (L : List (Interval α)) (k : Fin m) (Y : Interval α),
          Y ∈ greedyISPlusList m L k → Y ∈ L := by
        intro L
        induction L using List.reverseRecOn with
        | nil => intro k Y hY; simp [greedyISPlusList_nil] at hY
        | append_singleton xs a ih =>
          intro k Y hY
          rw [greedyISPlusList_append_singleton] at hY
          cases hlat : latestAvailMachine m (greedyISPlusList m xs) a with
          | none =>
            rw [greedyISPlusStep_of_none hlat] at hY
            exact List.mem_append_left [a] (ih k Y hY)
          | some jstar =>
            rw [greedyISPlusStep_of_some hlat] at hY
            by_cases hk : k = jstar
            · subst hk; rw [Function.update_self, Finset.mem_insert] at hY
              rcases hY with rfl | hY'
              · exact List.mem_append_right _ (List.mem_singleton_self _)
              · exact List.mem_append_left _ (ih k Y hY')
            · rw [Function.update_of_ne hk] at hY
              exact List.mem_append_left _ (ih k Y hY)
      have hXm := hL _ j X hX
      rw [Finset.mem_sort, Finset.mem_filter] at hXm
      exact hXm.1
    have hEq : (greedyPrefix m S I j).max' hne = K :=
      hd.2.1 _ (hsub hmax_mem) K hKS hme
    exact hEq ▸ hmax_mem
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, machineEnd_empty] at hme
    exact absurd hme (WithBot.bot_ne_coe)

/-- **Case-1 Disproof (`m = 2`)** of the unguarded literal statement of `lemma:greedy_tree_skip`
(`main.tex:895-911`): on the 5-interval all-active instance
`S = {(0,2), (1,4), (5,6), (7,8), (10,12)}`, the reachable 2-machine greedy state at time `f₄ = 8`
is `G = {(0,2), (7,8)}` (both active, but non-overlapping). The earliest common ancestor in the
greedy tree is `I_* = (7,8)`, yet `(5,6) ∈ N((0,2), (7,8))` finishes before time `8` and is
never scheduled when resuming greedy from `G` after time `8`. -/
theorem lemma_greedy_tree_skip_counterexample_m2 :
    let I₁ : Interval ℕ := ⟨0, 2, by omega⟩
    let I₂ : Interval ℕ := ⟨1, 4, by omega⟩
    let I₃ : Interval ℕ := ⟨5, 6, by omega⟩
    let I₄ : Interval ℕ := ⟨7, 8, by omega⟩
    let I₅ : Interval ℕ := ⟨10, 12, by omega⟩
    let S : Finset (Interval ℕ) := {I₁, I₂, I₃, I₄, I₅}
    DistinctEndpoints S ∧
    activeSet S = S ∧
    InGreedyState 2 S I₄ I₁ ∧
    InGreedyState 2 S I₄ I₄ ∧
    leftmostCompatible S I₁ = some I₃ ∧
    leftmostCompatible S I₃ = some I₄ ∧
    I₃ < I₄ ∧
    I₃ ∉ (S.filter (fun K => I₄ < K)) := by
  let I₁ : Interval ℕ := ⟨0, 2, by omega⟩
  let I₂ : Interval ℕ := ⟨1, 4, by omega⟩
  let I₃ : Interval ℕ := ⟨5, 6, by omega⟩
  let I₄ : Interval ℕ := ⟨7, 8, by omega⟩
  let I₅ : Interval ℕ := ⟨10, 12, by omega⟩
  let S : Finset (Interval ℕ) := {I₁, I₂, I₃, I₄, I₅}
  have hd : DistinctEndpoints S := by
    refine ⟨?_, ?_, ?_⟩ <;> intro A hA B hB <;>
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hA hB <;>
      rcases hA with rfl | rfl | rfl | rfl | rfl <;>
      rcases hB with rfl | rfl | rfl | rfl | rfl <;>
      first | (intro _; rfl) | (intro h; exact absurd h (by decide))
  have hsort : (S.filter (fun K => K ≤ I₄)).sort (· ≤ ·) = [I₁, I₂, I₃, I₄] := by
    apply list_eq_of_multiset_of_le
    · have hnd1 := Finset.sort_nodup (S.filter (fun K => K ≤ I₄)) (· ≤ ·)
      have hnd2 : ([I₁, I₂, I₃, I₄] : List (Interval ℕ)).Nodup := by
        simp [I₁, I₂, I₃, I₄, Interval.ext_iff]
      apply Multiset.coe_eq_coe.mpr ((List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x => ?_)
      simp only [S, Finset.mem_sort, Finset.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl, hle⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact absurd (Interval.finish_le_of_le hle) (by decide)
      · rintro (rfl | rfl | rfl | rfl) <;> refine ⟨by simp, ?_⟩
        · exact le_of_lt (Interval.lt_of_finish_lt (by decide))
        · exact le_of_lt (Interval.lt_of_finish_lt (by decide))
        · exact le_of_lt (Interval.lt_of_finish_lt (by decide))
        · exact le_rfl
    · exact Finset.pairwise_sort _ _
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil,
        and_true]
      refine ⟨?_, ?_, ?_, fun _ h => False.elim h⟩
      · rintro _ (rfl | rfl | rfl) <;> exact le_of_lt (Interval.lt_of_finish_lt (by decide))
      · rintro _ (rfl | rfl) <;> exact le_of_lt (Interval.lt_of_finish_lt (by decide))
      · rintro _ rfl; exact le_of_lt (Interval.lt_of_finish_lt (by decide))
  refine ⟨hd, ?_, ?_, ?_, ?_, ?_, Interval.lt_of_finish_lt (by decide), ?_⟩
  · ext X
    simp only [mem_activeSet_iff, isActive_iff, containedIn_iff, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨And.left, fun hX => ⟨hX, fun J hJ hne hc => ?_⟩⟩
    rcases hX with rfl | rfl | rfl | rfl | rfl <;>
      rcases hJ with rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | exact absurd hc (by decide)
  · exact inGreedyState_of_simList hd (by simp [S, I₁]) ⟨0, by omega⟩ (by rw [hsort]; decide)
  · exact inGreedyState_of_simList hd (by simp [S, I₄]) ⟨1, by omega⟩ (by rw [hsort]; decide)
  · rw [leftmostCompatible_eq_some_iff]
    refine ⟨by simp, by decide, fun K hK hs => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hK
    rcases hK with rfl | rfl | rfl | rfl | rfl
    · exact absurd hs (by decide)
    · exact absurd hs (by decide)
    · exact le_rfl
    · exact le_of_lt (Interval.lt_of_finish_lt (by decide))
    · exact le_of_lt (Interval.lt_of_finish_lt (by decide))
  · rw [leftmostCompatible_eq_some_iff]
    refine ⟨by simp, by decide, fun K hK hs => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hK
    rcases hK with rfl | rfl | rfl | rfl | rfl
    · exact absurd hs (by decide)
    · exact absurd hs (by decide)
    · exact absurd hs (by decide)
    · exact le_rfl
    · exact le_of_lt (Interval.lt_of_finish_lt (by decide))
  · simp only [Finset.mem_filter, not_and]
    intro _ hlt
    exact not_le_of_gt hlt (le_of_lt (Interval.lt_of_finish_lt (by decide)))

/-- **Case-1 Disproof (`m = 3`)** of the unguarded literal statement of `lemma:greedy_tree_skip`
(`main.tex:895-911` & `main.tex:1216-1219`): on the 6-interval all-active instance
`S = {(0,10), (2,15), (4,20), (25,30), (35,40), (50,60)}`, the reachable 3-machine greedy state at
time `f₅ = 40` is `G = {(0,10), (2,15), (35,40)}` (all three active, but `(35,40)` does not overlap
`(0,10)` or `(2,15)`). The earliest common ancestor of any pair in `G` is `I_* = (25,30)`, which
finishes strictly before `f₅ = 40`. -/
theorem lemma_greedy_tree_skip_counterexample_m3 :
    let I₁ : Interval ℕ := ⟨0, 10, by omega⟩
    let I₂ : Interval ℕ := ⟨2, 15, by omega⟩
    let I₃ : Interval ℕ := ⟨4, 20, by omega⟩
    let I₄ : Interval ℕ := ⟨25, 30, by omega⟩
    let I₅ : Interval ℕ := ⟨35, 40, by omega⟩
    let I₆ : Interval ℕ := ⟨50, 60, by omega⟩
    let S : Finset (Interval ℕ) := {I₁, I₂, I₃, I₄, I₅, I₆}
    DistinctEndpoints S ∧
    activeSet S = S ∧
    InGreedyState 3 S I₅ I₁ ∧
    InGreedyState 3 S I₅ I₂ ∧
    InGreedyState 3 S I₅ I₅ ∧
    leftmostCompatible S I₁ = some I₄ ∧
    leftmostCompatible S I₂ = some I₄ ∧
    I₄ < I₅ := by
  let I₁ : Interval ℕ := ⟨0, 10, by omega⟩
  let I₂ : Interval ℕ := ⟨2, 15, by omega⟩
  let I₃ : Interval ℕ := ⟨4, 20, by omega⟩
  let I₄ : Interval ℕ := ⟨25, 30, by omega⟩
  let I₅ : Interval ℕ := ⟨35, 40, by omega⟩
  let I₆ : Interval ℕ := ⟨50, 60, by omega⟩
  let S : Finset (Interval ℕ) := {I₁, I₂, I₃, I₄, I₅, I₆}
  have hd : DistinctEndpoints S := by
    refine ⟨?_, ?_, ?_⟩ <;> intro A hA B hB <;>
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hA hB <;>
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (intro _; rfl) | (intro h; exact absurd h (by decide))
  have hsort : (S.filter (fun K => K ≤ I₅)).sort (· ≤ ·) = [I₁, I₂, I₃, I₄, I₅] := by
    apply list_eq_of_multiset_of_le
    · have hnd1 := Finset.sort_nodup (S.filter (fun K => K ≤ I₅)) (· ≤ ·)
      have hnd2 : ([I₁, I₂, I₃, I₄, I₅] : List (Interval ℕ)).Nodup := by
        simp [I₁, I₂, I₃, I₄, I₅, Interval.ext_iff]
      apply Multiset.coe_eq_coe.mpr ((List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x => ?_)
      simp only [S, Finset.mem_sort, Finset.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hle⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        · exact absurd (Interval.finish_le_of_le hle) (by decide)
      · rintro (rfl | rfl | rfl | rfl | rfl) <;> refine ⟨by simp, ?_⟩
        · exact le_of_lt (Interval.lt_of_finish_lt (by decide))
        · exact le_of_lt (Interval.lt_of_finish_lt (by decide))
        · exact le_of_lt (Interval.lt_of_finish_lt (by decide))
        · exact le_of_lt (Interval.lt_of_finish_lt (by decide))
        · exact le_rfl
    · exact Finset.pairwise_sort _ _
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil,
        and_true]
      refine ⟨?_, ?_, ?_, ?_, fun _ h => False.elim h⟩
      · rintro _ (rfl | rfl | rfl | rfl) <;> exact le_of_lt (Interval.lt_of_finish_lt (by decide))
      · rintro _ (rfl | rfl | rfl) <;> exact le_of_lt (Interval.lt_of_finish_lt (by decide))
      · rintro _ (rfl | rfl) <;> exact le_of_lt (Interval.lt_of_finish_lt (by decide))
      · rintro _ rfl; exact le_of_lt (Interval.lt_of_finish_lt (by decide))
  refine ⟨hd, ?_, ?_, ?_, ?_, ?_, ?_, Interval.lt_of_finish_lt (by decide)⟩
  · ext X
    simp only [mem_activeSet_iff, isActive_iff, containedIn_iff, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨And.left, fun hX => ⟨hX, fun J hJ hne hc => ?_⟩⟩
    rcases hX with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hJ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | exact absurd hc (by decide)
  · exact inGreedyState_of_simList hd (by simp [S, I₁]) ⟨0, by omega⟩ (by rw [hsort]; decide)
  · exact inGreedyState_of_simList hd (by simp [S, I₂]) ⟨1, by omega⟩ (by rw [hsort]; decide)
  · exact inGreedyState_of_simList hd (by simp [S, I₅]) ⟨2, by omega⟩ (by rw [hsort]; decide)
  · rw [leftmostCompatible_eq_some_iff]
    refine ⟨by simp, by decide, fun K hK hs => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hK
    rcases hK with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hs (by decide)
    · exact absurd hs (by decide)
    · exact absurd hs (by decide)
    · exact le_rfl
    · exact le_of_lt (Interval.lt_of_finish_lt (by decide))
    · exact le_of_lt (Interval.lt_of_finish_lt (by decide))
  · rw [leftmostCompatible_eq_some_iff]
    refine ⟨by simp, by decide, fun K hK hs => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hK
    rcases hK with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hs (by decide)
    · exact absurd hs (by decide)
    · exact absurd hs (by decide)
    · exact le_rfl
    · exact le_of_lt (Interval.lt_of_finish_lt (by decide))
    · exact le_of_lt (Interval.lt_of_finish_lt (by decide))

section RepairedSkip

variable {α : Type u} [LinearOrder α]

/-- Earliest common ancestor `I_*` in `greedyChain (activeSet P)` shared by two distinct machines
in `I : Fin m → Interval α`, or `none` if all `m` greedy-tree paths are pairwise disjoint. -/
@[expose] noncomputable def earliestCommonAnc (P : Finset (Interval α)) {m : ℕ}
    (I : Fin m → Interval α) : Option (Interval α) := by
  classical
  let A := activeSet P
  let common := A.filter fun K =>
    ∃ j₁ j₂ : Fin m, j₁ ≠ j₂ ∧ K ∈ greedyChain A (I j₁) ∧ K ∈ greedyChain A (I j₂)
  exact if h : common.Nonempty then some (common.min' h) else none

/-- Characterization of `earliestCommonAnc P I = none`. -/
theorem earliestCommonAnc_eq_none_iff {P : Finset (Interval α)} {m : ℕ} {I : Fin m → Interval α} :
    earliestCommonAnc P I = none ↔
      ∀ K ∈ activeSet P, ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
        K ∈ greedyChain (activeSet P) (I j₁) → K ∉ greedyChain (activeSet P) (I j₂) := by
  classical
  unfold earliestCommonAnc
  dsimp only
  split_ifs with h
  · constructor
    · intro heq; cases heq
    · intro hall
      obtain ⟨K, hKm⟩ := h
      rw [Finset.mem_filter] at hKm
      obtain ⟨j₁, j₂, hne, h1, h2⟩ := hKm.2
      exact absurd h2 (hall K hKm.1 j₁ j₂ hne h1)
  · constructor
    · intro _ K hKA j₁ j₂ hne h1 h2
      exact h ⟨K, Finset.mem_filter.mpr ⟨hKA, j₁, j₂, hne, h1, h2⟩⟩
    · intro _; rfl

/-- Characterization of `earliestCommonAnc P I = some Kstar`. -/
theorem earliestCommonAnc_eq_some_iff {P : Finset (Interval α)} {m : ℕ} {I : Fin m → Interval α}
    {Kstar : Interval α} :
    earliestCommonAnc P I = some Kstar ↔
      Kstar ∈ activeSet P ∧
      (∃ j₁ j₂ : Fin m, j₁ ≠ j₂ ∧
        Kstar ∈ greedyChain (activeSet P) (I j₁) ∧ Kstar ∈ greedyChain (activeSet P) (I j₂)) ∧
      ∀ K ∈ activeSet P,
        (∃ j₁ j₂ : Fin m, j₁ ≠ j₂ ∧
          K ∈ greedyChain (activeSet P) (I j₁) ∧ K ∈ greedyChain (activeSet P) (I j₂)) →
        Kstar ≤ K := by
  classical
  unfold earliestCommonAnc
  dsimp only
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      have hm := Finset.mem_filter.mp (Finset.min'_mem _ h)
      exact ⟨hm.1, hm.2, fun K hKA hpair => Finset.min'_le _ K (Finset.mem_filter.mpr ⟨hKA, hpair⟩)⟩
    · rintro ⟨hKA, hpair, hmin⟩
      have hm := Finset.mem_filter.mp (Finset.min'_mem _ h)
      exact le_antisymm (Finset.min'_le _ Kstar (Finset.mem_filter.mpr ⟨hKA, hpair⟩))
        (hmin _ hm.1 hm.2)
  · constructor
    · intro heq; cases heq
    · rintro ⟨hKA, hpair, _⟩
      exact absurd ⟨Kstar, Finset.mem_filter.mpr ⟨hKA, hpair⟩⟩ h

/-- Predicate `K < I_*` (always true when `I_* = none`, representing the virtual root). -/
@[expose] def beforeAnc (Istar : Option (Interval α)) (K : Interval α) : Prop :=
  ∀ Kstar, Istar = some Kstar → K < Kstar

/-- `beforeAnc none K` always holds. -/
theorem beforeAnc_none (K : Interval α) : beforeAnc none K := fun _ h => by cases h

/-- `beforeAnc (some Kstar) K` holds iff `K < Kstar`. -/
theorem beforeAnc_some (Kstar K : Interval α) : beforeAnc (some Kstar) K ↔ K < Kstar :=
  ⟨fun h => h Kstar rfl, fun h _ heq => by cases heq; exact h⟩

instance instDecidableBeforeAnc (Istar : Option (Interval α)) (K : Interval α) :
    Decidable (beforeAnc Istar K) := by
  cases Istar with
  | none => exact isTrue (fun _ h => by cases h)
  | some Kstar =>
    by_cases h : K < Kstar
    · exact isTrue (fun _ heq => by cases heq; exact h)
    · exact isFalse (fun hf => h (hf Kstar rfl))

/-- Prefix `N(I_j, I_*)`: elements of `greedyChain (activeSet P) (I j)` strictly preceding `I_*`. -/
@[expose] def skipChainPrefix (P : Finset (Interval α)) (Istar : Option (Interval α))
    (I₀ : Interval α) : List (Interval α) :=
  (greedyChain (activeSet P) I₀).filter (fun K => decide (beforeAnc Istar K))

/-- Expand `skipChainPrefix` as filtering `greedyChain (activeSet P) I₀` by `beforeAnc Istar`. -/
theorem skipChainPrefix_eq_filter (P : Finset (Interval α)) (Istar : Option (Interval α))
    (I₀ : Interval α) :
    skipChainPrefix P Istar I₀ =
      (greedyChain (activeSet P) I₀).filter (fun K => decide (beforeAnc Istar K)) := rfl

/-- Latest element `S(I_j, I_*)` of `skipChainPrefix P Istar I₀` (defaulting to `I₀` if empty). -/
@[expose] def skipChainLast (P : Finset (Interval α)) (Istar : Option (Interval α))
    (I₀ : Interval α) : Interval α :=
  (skipChainPrefix P Istar I₀).getLast?.getD I₀

/-- Expand `skipChainLast` as `(skipChainPrefix P Istar I₀).getLast?.getD I₀`. -/
theorem skipChainLast_eq_getLastD (P : Finset (Interval α)) (Istar : Option (Interval α))
    (I₀ : Interval α) :
    skipChainLast P Istar I₀ = (skipChainPrefix P Istar I₀).getLast?.getD I₀ := rfl

private theorem greedyChain_pairwise_lt (A : Finset (Interval α)) (I₀ : Interval α) :
    (greedyChain A I₀).Pairwise (· < ·) :=
  (greedyChain_pairwise_compatible A I₀).imp fun h => Or.inl (lt_of_le_of_lt h (Interval.lt _))

private theorem greedyChain_mem_self (A : Finset (Interval α)) (I₀ : Interval α) :
    I₀ ∈ greedyChain A I₀ := by
  cases h : greedyChain A I₀ with
  | nil => have := greedyChain_head? A I₀; rw [h] at this; cases this
  | cons hd tl =>
    have hhd : hd = I₀ := Option.some.inj (by rw [← greedyChain_head? A I₀, h]; rfl)
    rw [hhd]; exact List.mem_cons_self ..

private theorem greedyChain_mem_le_self {A : Finset (Interval α)} {I₀ K : Interval α}
    (hK : K ∈ greedyChain A I₀) : I₀ ≤ K := by
  cases h : greedyChain A I₀ with
  | nil => rw [h] at hK; cases hK
  | cons hd tl =>
    have hhd : hd = I₀ := Option.some.inj (by rw [← greedyChain_head? A I₀, h]; rfl)
    subst hhd; rw [h] at hK
    rcases List.mem_cons.mp hK with rfl | htl
    · exact le_rfl
    · have hpw := greedyChain_pairwise_lt A hd
      rw [h] at hpw
      exact le_of_lt ((List.pairwise_cons.mp hpw).1 K htl)

private theorem greedyChain_mem_next {A : Finset (Interval α)} {I₀ X Y : Interval α}
    (hX : X ∈ greedyChain A I₀) (hlc : leftmostCompatible A X = some Y) :
    Y ∈ greedyChain A I₀ := by
  induction hcard : (A.filter (fun K => I₀.finish < K.finish)).card using Nat.strongRecOn
    generalizing I₀ with
  | ind n ih =>
    cases h : leftmostCompatible A I₀ with
    | none =>
      rw [greedyChain_of_none h, List.mem_singleton] at hX
      subst hX; rw [h] at hlc; cases hlc
    | some J =>
      rw [greedyChain_of_some h] at hX ⊢
      rcases List.mem_cons.mp hX with rfl | htl
      · rw [h] at hlc
        have hJY : J = Y := Option.some.inj hlc
        subst hJY
        exact List.mem_cons_of_mem _ (greedyChain_mem_self A J)
      · have hlt : (A.filter (fun M => J.finish < M.finish)).card < n := by
          rw [← hcard]
          have hf := leftmostCompatible_finish_lt h
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
          · intro M hM; rw [Finset.mem_filter] at hM ⊢; exact ⟨hM.1, lt_trans hf hM.2⟩
          · exact ⟨J, Finset.mem_filter.mpr ⟨leftmostCompatible_mem h, hf⟩, by simp⟩
        exact List.mem_cons_of_mem _ (ih _ hlt htl rfl)

private theorem greedyChain_mem_gt_imp_compat {A : Finset (Interval α)} {I₀ X Y : Interval α}
    (hX : X ∈ greedyChain A I₀) (hY : Y ∈ greedyChain A I₀) (hXY : X < Y) :
    X.finish ≤ Y.start := by
  have hpw := greedyChain_pairwise_compatible A I₀
  have hlt := greedyChain_pairwise_lt A I₀
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hX
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hY
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact List.pairwise_iff_getElem.mp hpw i j hi hj hij
  · exact absurd hXY (lt_irrefl _)
  · exact absurd hXY (not_lt_of_gt (List.pairwise_iff_getElem.mp hlt j i hj hi hji))

/-- **Repaired Lemma (`lemma:greedy_tree_skip`, `main.tex:895-911`)**:
Let `G : Fin m → Interval α` consist of `m ≥ 1` pairwise distinct, **pairwise overlapping** active
intervals in `P` (`∀ j₁ j₂, Overlaps (I j₁) (I j₂)`). Let `I_* = earliestCommonAnc P I` and let
`L_before` be the finish-sorted list of all intervals in `P` strictly after `max_j (I j)` and
strictly before `I_*`. Then running `slotSimList` from `fun j => Slot.real (I j)` across
`L_before`:
1. lands on the exact greedy state `fun j => Slot.real (skipChainLast P I_* (I j))`;
2. accepts exactly `∑ j : Fin m, ((skipChainPrefix P I_* (I j)).length - 1)` intervals! -/
theorem lemma_greedy_tree_skip {P : Finset (Interval α)} {m : ℕ} (hm : 1 ≤ m)
    (I : Fin m → Interval α)
    (hact : ∀ j, I j ∈ activeSet P)
    (hinj : Function.Injective I)
    (hov : ∀ j₁ j₂ : Fin m, Overlaps (I j₁) (I j₂)) :
    let Istar := earliestCommonAnc P I
    let Imax := (Finset.univ.image I).max'
      (Finset.image_nonempty.mpr ⟨⟨0, hm⟩, Finset.mem_univ _⟩)
    let L_before := (P.filter (fun K => Imax < K ∧ beforeAnc Istar K)).sort (· ≤ ·)
    let res := slotSimList m (fun j => Slot.real (I j)) L_before
    (∀ j : Fin m, res.1 j = Slot.real (skipChainLast P Istar (I j))) ∧
    res.2 = ∑ j : Fin m, ((skipChainPrefix P Istar (I j)).length - 1) := by
  classical
  set A := activeSet P
  set Istar := earliestCommonAnc P I
  have hneU : (Finset.univ.image I).Nonempty :=
    Finset.image_nonempty.mpr ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  set Imax := (Finset.univ.image I).max' hneU
  have hImax_mem : Imax ∈ Finset.univ.image I := Finset.max'_mem _ hneU
  obtain ⟨jMax, _, hjMax_eq⟩ := Finset.mem_image.mp hImax_mem
  have hImax_act : Imax ∈ A := hjMax_eq ▸ hact jMax
  have hIle_max : ∀ j : Fin m, I j ≤ Imax := fun j =>
    Finset.le_max' _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  have hcompat_gt_max : ∀ (j : Fin m) (X : Interval α), X ∈ P → (I j).finish ≤ X.start →
      Imax < X := by
    intro j X hXP hcompat
    have hov_mj : Imax.start < (I j).finish := (overlaps_iff Imax (I j)).mp
      (hjMax_eq ▸ hov jMax j) |>.1
    have hst : Imax.start < X.start := lt_of_lt_of_le hov_mj hcompat
    by_contra hle
    have hXle : X ≤ Imax := le_of_not_gt hle
    have hXf : X.finish ≤ Imax.finish := Interval.finish_le_of_le hXle
    have hXne : X ≠ Imax := fun h => ne_of_lt hst (congrArg Interval.start h).symm
    exact (mem_activeSet_iff.mp hImax_act).2 X hXP hXne ⟨le_of_lt hst, hXf⟩
  have hI_before : ∀ j : Fin m, beforeAnc Istar (I j) := by
    intro j Kstar hKstar
    unfold Istar earliestCommonAnc at hKstar
    dsimp only at hKstar
    split_ifs at hKstar with hne
    · simp only [Option.some.injEq] at hKstar
      have hmem := Finset.min'_mem _ hne
      rw [hKstar, Finset.mem_filter] at hmem
      obtain ⟨hKA, j₁, j₂, hj12, hK1, hK2⟩ := hmem
      have hle1 : I j₁ ≤ Kstar := greedyChain_mem_le_self hK1
      have hle2 : I j₂ ≤ Kstar := greedyChain_mem_le_self hK2
      have hne_one : Kstar ≠ I j₁ ∨ Kstar ≠ I j₂ := by
        by_contra hboth; push Not at hboth
        exact hj12 (hinj (hboth.1.symm.trans hboth.2))
      have hcompat_j : ∃ j₀, (I j₀).finish ≤ Kstar.start := by
        rcases hne_one with hne1 | hne2
        · exact ⟨j₁, greedyChain_mem_gt_imp_compat (greedyChain_mem_self A _) hK1
            (lt_of_le_of_ne hle1 hne1.symm)⟩
        · exact ⟨j₂, greedyChain_mem_gt_imp_compat (greedyChain_mem_self A _) hK2
            (lt_of_le_of_ne hle2 hne2.symm)⟩
      obtain ⟨j₀, hcomp0⟩ := hcompat_j
      exact lt_of_le_of_lt (hIle_max j) (hcompat_gt_max j₀ Kstar (activeSet_subset P hKA) hcomp0)
  have hdisj_before : ∀ (j₁ j₂ : Fin m) (K : Interval α),
      j₁ ≠ j₂ → K ∈ greedyChain A (I j₁) → K ∈ greedyChain A (I j₂) →
      ¬ beforeAnc Istar K := by
    intro j₁ j₂ K hne h1 h2 hbef
    have hKA : K ∈ A := greedyChain_subset (hact j₁) K h1
    let common := A.filter (fun X =>
        ∃ a b : Fin m, a ≠ b ∧ X ∈ greedyChain A (I a) ∧ X ∈ greedyChain A (I b))
    have hcm : K ∈ common := Finset.mem_filter.mpr ⟨hKA, j₁, j₂, hne, h1, h2⟩
    have hneC : common.Nonempty := ⟨K, hcm⟩
    have hIs_eq : Istar = some (common.min' hneC) := by
      unfold Istar earliestCommonAnc
      dsimp only
      change (if h : common.Nonempty then some (common.min' h) else none) = some (common.min' hneC)
      simp only [hneC, ↓reduceDIte]
    have hlt := hbef _ hIs_eq
    exact not_lt_of_ge (Finset.min'_le common K hcm) hlt
  set L_before := (P.filter (fun K => Imax < K ∧ beforeAnc Istar K)).sort (· ≤ ·)
  have hinv : ∀ (rest : List (Interval α)) (cur : Fin m → Interval α),
      rest.Pairwise (· < ·) →
      (∀ K ∈ rest, K ∈ P ∧ Imax < K ∧ beforeAnc Istar K) →
      (∀ j : Fin m, cur j ∈ skipChainPrefix P Istar (I j)) →
      (∀ (j : Fin m) (X : Interval α), X ∈ P → (cur j).finish ≤ X.start → beforeAnc Istar X →
        X ∈ rest) →
      let res := slotSimList m (fun j => Slot.real (cur j)) rest
      (∀ j : Fin m, res.1 j = Slot.real (skipChainLast P Istar (I j))) ∧
      res.2 = ∑ j : Fin m, ((skipChainPrefix P Istar (I j)).filter
        (fun X => decide (cur j < X))).length := by
    intro rest
    induction rest with
    | nil =>
      intro cur _ _ hcur_in hnext_in
      simp only [slotSimList_nil]
      have hlast : ∀ j : Fin m, cur j = skipChainLast P Istar (I j) ∧
          ((skipChainPrefix P Istar (I j)).filter (fun X => decide (cur j < X))).length = 0 := by
        intro j
        have hno_gt : ∀ X ∈ skipChainPrefix P Istar (I j), X ≤ cur j := by
          intro X hX
          by_contra hlt
          have hgt : cur j < X := lt_of_not_ge hlt
          rw [skipChainPrefix, List.mem_filter] at hX
          have hXch := hX.1
          have hXbef : beforeAnc Istar X := of_decide_eq_true hX.2
          have hcur_ch : cur j ∈ greedyChain A (I j) := (List.mem_filter.mp (hcur_in j)).1
          have hcompat : (cur j).finish ≤ X.start :=
            greedyChain_mem_gt_imp_compat hcur_ch hXch hgt
          have hXP : X ∈ P := activeSet_subset P (greedyChain_subset (hact j) X hXch)
          have := hnext_in j X hXP hcompat hXbef
          cases this
        have hfilt0 :
            (skipChainPrefix P Istar (I j)).filter (fun X => decide (cur j < X)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro X hX
          simp [not_lt_of_ge (hno_gt X hX)]
        refine ⟨?_, by rw [hfilt0]; rfl⟩
        unfold skipChainLast
        set pre := skipChainPrefix P Istar (I j)
        have hpw_pre : pre.Pairwise (· < ·) := (greedyChain_pairwise_lt A (I j)).filter _
        have hne_pre : pre ≠ [] := by
          intro h0; have hm : cur j ∈ pre := hcur_in j; rw [h0] at hm; cases hm
        obtain ⟨lst, hlst⟩ := Option.ne_none_iff_exists'.mp
          (List.getLast?_eq_none_iff.not.mpr hne_pre)
        rw [hlst, Option.getD_some]
        have hlst_mem : lst ∈ pre := List.mem_of_getLast? hlst
        apply le_antisymm
        · obtain ⟨a, ha, ha_eq⟩ := List.getElem_of_mem (show cur j ∈ pre from hcur_in j)
          have hpos : 0 < pre.length := List.length_pos_of_ne_nil hne_pre
          have hlast_eq : pre[pre.length - 1]'(by omega) = lst := by
            have h1 := List.getLast?_eq_getElem? (l := pre)
            rw [hlst, List.getElem?_eq_getElem (by omega)] at h1
            exact Option.some.inj h1.symm
          rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt ha) with heq | hlt
          · rw [← ha_eq, ← hlast_eq]; simp [heq]
          · rw [← ha_eq, ← hlast_eq]
            exact le_of_lt (List.pairwise_iff_getElem.mp hpw_pre _ _ _ _ hlt)
        · exact hno_gt lst hlst_mem
      exact ⟨fun j => congrArg Slot.real (hlast j).1, by simp [fun j => (hlast j).2]⟩
    | cons K tl ih =>
      intro cur hpw_rest hrest_ok hcur_in hnext_in
      obtain ⟨hK_lt_tl, htl_pw⟩ := List.pairwise_cons.mp hpw_rest
      obtain ⟨hKP, hKgt, hKbef⟩ := hrest_ok K (List.mem_cons_self ..)
      have htl_ok : ∀ X ∈ tl, X ∈ P ∧ Imax < X ∧ beforeAnc Istar X :=
        fun X hX => hrest_ok X (List.mem_cons_of_mem K hX)
      have hK_le_cand : ∀ (j : Fin m) (X : Interval α), X ∈ P → (cur j).finish ≤ X.start →
          beforeAnc Istar X → K ≤ X := by
        intro j X hXP hcomp hXbef
        rcases List.mem_cons.mp (hnext_in j X hXP hcomp hXbef) with rfl | hXtl
        · exact le_rfl
        · exact le_of_lt (hK_lt_tl X hXtl)
      simp only [slotSimList_cons]
      by_cases hex : ∃ j : Fin m, (cur j).finish ≤ K.start
      · obtain ⟨j₀, hj₀_comp⟩ := hex
        have hlc_of_av : ∀ j : Fin m, (cur j).finish ≤ K.start →
            leftmostCompatible A (cur j) = some K := by
          intro j hjcomp
          rw [leftmostCompatible_activeSet, leftmostCompatible_eq_some_iff]
          refine ⟨hKP, hjcomp, fun X hXP hXcomp => ?_⟩
          by_cases hXbef : beforeAnc Istar X
          · exact hK_le_cand j X hXP hXcomp hXbef
          · unfold beforeAnc at hXbef; push Not at hXbef
            obtain ⟨Kstar, hIs, hge⟩ := hXbef
            exact le_of_lt (lt_of_lt_of_le (hKbef Kstar hIs) hge)
        have huniq : ∀ j : Fin m, (cur j).finish ≤ K.start → j = j₀ := by
          intro j hjcomp
          by_contra hne
          have h1 : K ∈ greedyChain A (I j) :=
            greedyChain_mem_next (List.mem_filter.mp (hcur_in j)).1 (hlc_of_av j hjcomp)
          have h2 : K ∈ greedyChain A (I j₀) :=
            greedyChain_mem_next (List.mem_filter.mp (hcur_in j₀)).1 (hlc_of_av j₀ hj₀_comp)
          exact hdisj_before j j₀ K hne h1 h2 hKbef
        have hlat_eq : latestAvailSlot m (fun j => Slot.real (cur j)) K = some j₀ := by
          cases hlat : latestAvailSlot m (fun j => Slot.real (cur j)) K with
          | none =>
            exact absurd hj₀_comp (latestAvailSlot_eq_none_iff.mp hlat j₀)
          | some jstar =>
            have hjstar_av : (cur jstar).finish ≤ K.start := (latestAvailSlot_spec hlat).1
            rw [huniq jstar hjstar_av]
        have hstep_eq : slotStep m (fun j => Slot.real (cur j)) K =
            (fun j => Slot.real (Function.update cur j₀ K j), 1) := by
          rw [slotStep_of_some hlat_eq]
          refine Prod.ext ?_ rfl
          funext j
          by_cases hj : j = j₀
          · subst hj; simp
          · simp [hj]
        rw [hstep_eq]
        dsimp only
        set cur' := Function.update cur j₀ K
        have hcur'_in : ∀ j : Fin m, cur' j ∈ skipChainPrefix P Istar (I j) := by
          intro j
          by_cases hj : j = j₀
          · subst hj; simp only [cur', Function.update_self, skipChainPrefix, List.mem_filter]
            exact ⟨greedyChain_mem_next (List.mem_filter.mp (hcur_in j)).1
              (hlc_of_av j hj₀_comp), decide_eq_true hKbef⟩
          · simp only [cur', Function.update_of_ne hj]; exact hcur_in j
        have hnext'_in : ∀ (j : Fin m) (X : Interval α), X ∈ P → (cur' j).finish ≤ X.start →
            beforeAnc Istar X → X ∈ tl := by
          intro j X hXP hcomp hXbef
          by_cases hj : j = j₀
          · subst hj; simp only [cur', Function.update_self] at hcomp
            have hKltX : K < X := Or.inl (lt_of_le_of_lt hcomp X.lt)
            have hXmem := hnext_in j X hXP
              (le_trans (le_of_lt (lt_of_le_of_lt hj₀_comp K.lt)) hcomp) hXbef
            rcases List.mem_cons.mp hXmem with rfl | hXtl
            · exact absurd hKltX (lt_irrefl _)
            · exact hXtl
          · simp only [cur', Function.update_of_ne hj] at hcomp
            have hXmem := hnext_in j X hXP hcomp hXbef
            rcases List.mem_cons.mp hXmem with rfl | hXtl
            · exact absurd (huniq j hcomp) hj
            · exact hXtl
        obtain ⟨hih1, hih2⟩ := ih cur' htl_pw htl_ok hcur'_in hnext'_in
        refine ⟨hih1, ?_⟩
        rw [hih2]
        have hlen_j0 : ((skipChainPrefix P Istar (I j₀)).filter
            (fun X => decide (cur j₀ < X))).length =
            1 + ((skipChainPrefix P Istar (I j₀)).filter
              (fun X => decide (K < X))).length := by
          have hcur_lt_K : cur j₀ < K := Or.inl (lt_of_le_of_lt hj₀_comp K.lt)
          have hno_between : ∀ X ∈ skipChainPrefix P Istar (I j₀),
              cur j₀ < X → K ≤ X := by
            intro X hX hgt
            rw [skipChainPrefix, List.mem_filter] at hX
            have hcomp := greedyChain_mem_gt_imp_compat (List.mem_filter.mp (hcur_in j₀)).1 hX.1 hgt
            exact hK_le_cand j₀ X (activeSet_subset P (greedyChain_subset (hact j₀) X hX.1))
              hcomp (of_decide_eq_true hX.2)
          have hK_pre : K ∈ skipChainPrefix P Istar (I j₀) := by
            have := hcur'_in j₀; simpa [cur'] using this
          have hnd_pre : (skipChainPrefix P Istar (I j₀)).Nodup :=
            ((greedyChain_nodup A (I j₀)).filter _)
          have h1 := List.toFinset_card_of_nodup (hnd_pre.filter (fun X => decide (cur j₀ < X)))
          have h2 := List.toFinset_card_of_nodup (hnd_pre.filter (fun X => decide (K < X)))
          have hfeq : ((skipChainPrefix P Istar (I j₀)).filter
              (fun X => decide (cur j₀ < X))).toFinset =
              insert K (((skipChainPrefix P Istar (I j₀)).filter
                (fun X => decide (K < X))).toFinset) := by
            ext X
            simp only [List.mem_toFinset, List.mem_filter, Finset.mem_insert, decide_eq_true_eq]
            constructor
            · rintro ⟨hXp, hgt⟩
              rcases eq_or_lt_of_le (hno_between X hXp hgt) with rfl | hKlt
              · exact Or.inl rfl
              · exact Or.inr ⟨hXp, hKlt⟩
            · rintro (rfl | ⟨hXp, hKlt⟩)
              · exact ⟨hK_pre, hcur_lt_K⟩
              · exact ⟨hXp, lt_trans hcur_lt_K hKlt⟩
          have hKnot : K ∉ ((skipChainPrefix P Istar (I j₀)).filter
              (fun X => decide (K < X))).toFinset := by
            simp
          rw [← h1, ← h2, hfeq, Finset.card_insert_of_notMem hKnot]; omega
        have hsum1 := Finset.add_sum_erase Finset.univ
          (fun j => ((skipChainPrefix P Istar (I j)).filter (fun X => decide (cur' j < X))).length)
          (Finset.mem_univ j₀)
        have hsum2 := Finset.add_sum_erase Finset.univ
          (fun j => ((skipChainPrefix P Istar (I j)).filter (fun X => decide (cur j < X))).length)
          (Finset.mem_univ j₀)
        have hrest_eq : ∑ j ∈ Finset.univ.erase j₀,
            ((skipChainPrefix P Istar (I j)).filter (fun X => decide (cur' j < X))).length =
            ∑ j ∈ Finset.univ.erase j₀,
              ((skipChainPrefix P Istar (I j)).filter (fun X => decide (cur j < X))).length :=
          Finset.sum_congr rfl fun j hj => by
            simp [cur', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hrest_eq] at hsum1
        have hcur'_j0 : cur' j₀ = K := Function.update_self j₀ K cur
        rw [hcur'_j0] at hsum1
        omega
      · push Not at hex
        have hlat_none : latestAvailSlot m (fun j => Slot.real (cur j)) K = none :=
          latestAvailSlot_eq_none_iff.mpr (fun j => not_le_of_gt (hex j))
        have hstep_eq : slotStep m (fun j => Slot.real (cur j)) K =
            (fun j => Slot.real (cur j), 0) :=
          slotStep_of_none hlat_none
        rw [hstep_eq]; dsimp only
        have hnext'_in : ∀ (j : Fin m) (X : Interval α), X ∈ P → (cur j).finish ≤ X.start →
            beforeAnc Istar X → X ∈ tl := by
          intro j X hXP hcomp hXbef
          rcases List.mem_cons.mp (hnext_in j X hXP hcomp hXbef) with rfl | hXtl
          · exact absurd hcomp (not_le_of_gt (hex j))
          · exact hXtl
        obtain ⟨hih1, hih2⟩ := ih cur htl_pw htl_ok hcur_in hnext'_in
        exact ⟨hih1, by omega⟩
  have hL_pw : L_before.Pairwise (· < ·) := by
    have h1 := Finset.pairwise_sort (P.filter (fun K => Imax < K ∧ beforeAnc Istar K)) (· ≤ ·)
    have hnd := Finset.sort_nodup (P.filter (fun K => Imax < K ∧ beforeAnc Istar K)) (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      have hle := List.pairwise_iff_getElem.mp h1 i j hi hj hij
      have hne : L_before[i] ≠ L_before[j] := fun heq =>
        absurd (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)) (ne_of_lt hij)
      exact lt_of_le_of_ne hle hne
  have hL_ok : ∀ K ∈ L_before, K ∈ P ∧ Imax < K ∧ beforeAnc Istar K := fun K hK => by
    rw [Finset.mem_sort, Finset.mem_filter] at hK; exact ⟨hK.1, hK.2.1, hK.2.2⟩
  have hI_in_pre : ∀ j : Fin m, I j ∈ skipChainPrefix P Istar (I j) := fun j =>
    List.mem_filter.mpr ⟨greedyChain_mem_self A (I j), decide_eq_true (hI_before j)⟩
  have hnext0 : ∀ (j : Fin m) (X : Interval α), X ∈ P → (I j).finish ≤ X.start →
      beforeAnc Istar X → X ∈ L_before := fun j X hXP hcomp hXbef =>
    (Finset.mem_sort _).mpr (Finset.mem_filter.mpr ⟨hXP, hcompat_gt_max j X hXP hcomp, hXbef⟩)
  obtain ⟨h1, h2⟩ := hinv L_before I hL_pw hL_ok hI_in_pre hnext0
  refine ⟨h1, ?_⟩
  rw [h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hnd_pre : (skipChainPrefix P Istar (I j)).Nodup :=
    (greedyChain_nodup A (I j)).filter _
  have hc1 := List.toFinset_card_of_nodup (hnd_pre.filter (fun X => decide (I j < X)))
  have hc2 := List.toFinset_card_of_nodup hnd_pre
  have hfeq : ((skipChainPrefix P Istar (I j)).filter (fun X => decide (I j < X))).toFinset =
      (skipChainPrefix P Istar (I j)).toFinset.erase (I j) := by
    ext X
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_erase, decide_eq_true_eq]
    constructor
    · rintro ⟨hXp, hgt⟩; exact ⟨ne_of_gt hgt, hXp⟩
    · rintro ⟨hne, hXp⟩
      refine ⟨hXp, lt_of_le_of_ne (greedyChain_mem_le_self (List.mem_filter.mp hXp).1) hne.symm⟩
  rw [← hc1, ← hc2, hfeq, Finset.card_erase_of_mem (List.mem_toFinset.mpr (hI_in_pre j))]

/-- **Acceptance of `I_*` right after `lemma_greedy_tree_skip`**:
When `I_* = some Kstar`, running one further step `slotStep` at `Kstar` from
`fun j => Slot.real (skipChainLast P I_* (I j))` ACCEPTS `Kstar` (count `1`), and leaves at least
one other machine holding a child `J_p ∈ activeSet P` with `leftmostCompatible P J_p = some Kstar`
(proving the compressible-type-`(b)` guarantee of `main.tex:1218-1219` and the form-`(a)` guarantee
of `main.tex:1079-1080`). -/
theorem lemma_greedy_tree_skip_at_star {P : Finset (Interval α)} {m : ℕ} (hm : 1 ≤ m)
    (I : Fin m → Interval α)
    (hact : ∀ j, I j ∈ activeSet P)
    (hinj : Function.Injective I)
    (hov : ∀ j₁ j₂ : Fin m, Overlaps (I j₁) (I j₂))
    {Kstar : Interval α} (hstar : earliestCommonAnc P I = some Kstar) :
    let S_end : Fin m → Interval α := fun j => skipChainLast P (some Kstar) (I j)
    let st := slotStep m (fun j => Slot.real (S_end j)) Kstar
    st.2 = 1 ∧
    (∃ jK : Fin m, st.1 jK = Slot.real Kstar) ∧
    (∃ jP : Fin m, ∃ Jp ∈ activeSet P,
      st.1 jP = Slot.real Jp ∧ leftmostCompatible P Jp = some Kstar) := by
  classical
  set A := activeSet P
  have hpair : ∃ j₁ j₂ : Fin m, j₁ ≠ j₂ ∧
      Kstar ∈ greedyChain A (I j₁) ∧ Kstar ∈ greedyChain A (I j₂) := by
    unfold earliestCommonAnc at hstar
    dsimp only at hstar
    split_ifs at hstar with hne
    · simp only [Option.some.injEq] at hstar
      have hmem := Finset.min'_mem _ hne
      rw [hstar, Finset.mem_filter] at hmem
      exact hmem.2
  obtain ⟨j₁, j₂, hj12, hK1, hK2⟩ := hpair
  have hneU : (Finset.univ.image I).Nonempty :=
    Finset.image_nonempty.mpr ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hchild : ∀ j : Fin m, Kstar ∈ greedyChain A (I j) →
      skipChainLast P (some Kstar) (I j) ∈ A ∧
      leftmostCompatible P (skipChainLast P (some Kstar) (I j)) = some Kstar := by
    intro j hKj
    have hIlt : I j < Kstar := by
      have hle := greedyChain_mem_le_self hKj
      rcases eq_or_lt_of_le hle with heq | hlt
      · exfalso
        have hex_other : ∃ j' : Fin m, j' ≠ j ∧ Kstar ∈ greedyChain A (I j') := by
          by_cases h1 : j₁ = j
          · exact ⟨j₂, fun h => hj12 (h1.trans h.symm), hK2⟩
          · exact ⟨j₁, h1, hK1⟩
        obtain ⟨j', hj'ne, hKj'⟩ := hex_other
        have hlt' : I j' < I j := by
          have hle' := greedyChain_mem_le_self (heq ▸ hKj')
          exact lt_of_le_of_ne hle' (fun h => hj'ne (hinj h))
        have hcomp := greedyChain_mem_gt_imp_compat (greedyChain_mem_self A _) (heq ▸ hKj') hlt'
        exact (hov j' j) (Or.inl hcomp)
      · exact hlt
    set pre := skipChainPrefix P (some Kstar) (I j)
    have hI_in : I j ∈ pre :=
      List.mem_filter.mpr ⟨greedyChain_mem_self A (I j), decide_eq_true (fun _ h => by
        cases h; exact hIlt)⟩
    have hne_pre : pre ≠ [] := by
      intro h0; rw [h0] at hI_in; cases hI_in
    obtain ⟨S, hSlast⟩ := Option.ne_none_iff_exists'.mp
      (List.getLast?_eq_none_iff.not.mpr hne_pre)
    have hSeq : skipChainLast P (some Kstar) (I j) = S := by
      unfold skipChainLast; change pre.getLast?.getD (I j) = S; rw [hSlast]; rfl
    rw [hSeq]
    have hSmem := List.mem_of_getLast? hSlast
    rw [show pre = skipChainPrefix P (some Kstar) (I j) from rfl, skipChainPrefix,
      List.mem_filter] at hSmem
    have hSch : S ∈ greedyChain A (I j) := hSmem.1
    have hSlt : S < Kstar := (of_decide_eq_true hSmem.2) Kstar rfl
    have hSA : S ∈ A := greedyChain_subset (hact j) S hSch
    refine ⟨hSA, ?_⟩
    rw [← leftmostCompatible_activeSet P S]
    cases hlc : leftmostCompatible A S with
    | none =>
      have hcomp := greedyChain_mem_gt_imp_compat hSch hKj hSlt
      have hKA : Kstar ∈ A := greedyChain_subset (hact j) Kstar hKj
      exact absurd hcomp (not_le_of_gt (leftmostCompatible_eq_none_iff.mp hlc Kstar hKA))
    | some Y =>
      have hYch : Y ∈ greedyChain A (I j) := greedyChain_mem_next hSch hlc
      have hSltY : S < Y := leftmostCompatible_lt hlc
      have hYleK : Y ≤ Kstar := leftmostCompatible_le hlc
        (greedyChain_subset (hact j) Kstar hKj) (greedyChain_mem_gt_imp_compat hSch hKj hSlt)
      rcases eq_or_lt_of_le hYleK with rfl | hYltK
      · rfl
      · exfalso
        have hYpre : Y ∈ pre :=
          List.mem_filter.mpr ⟨hYch, decide_eq_true (fun _ h => by cases h; exact hYltK)⟩
        have hpw_pre : pre.Pairwise (· < ·) := (greedyChain_pairwise_lt A (I j)).filter _
        obtain ⟨a, ha, ha_eq⟩ := List.getElem_of_mem hYpre
        have hlen_pos : 0 < pre.length := List.length_pos_of_ne_nil hne_pre
        have hS_at_end : pre[pre.length - 1]'(by omega) = S := by
          have h1 := List.getLast?_eq_getElem? (l := pre)
          rw [hSlast, List.getElem?_eq_getElem (by omega)] at h1
          exact Option.some.inj h1.symm
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt ha) with heq | hlt
        · have hYS : Y = S := by rw [← ha_eq, ← hS_at_end]; simp [heq]
          exact lt_irrefl _ (hYS ▸ hSltY)
        · have hYltS : Y < S := by
            rw [← ha_eq, ← hS_at_end]
            exact List.pairwise_iff_getElem.mp hpw_pre _ _ _ _ hlt
          exact lt_asymm hSltY hYltS
  obtain ⟨hS1A, hlc1⟩ := hchild j₁ hK1
  obtain ⟨hS2A, hlc2⟩ := hchild j₂ hK2
  have hav1 : (skipChainLast P (some Kstar) (I j₁)).finish ≤ Kstar.start :=
    leftmostCompatible_start_ge hlc1
  dsimp only
  cases hlat : latestAvailSlot m
      (fun j => Slot.real (skipChainLast P (some Kstar) (I j))) Kstar with
  | none =>
    exact absurd hav1 (latestAvailSlot_eq_none_iff.mp hlat j₁)
  | some jstar =>
    rw [slotStep_of_some hlat]
    dsimp only
    refine ⟨rfl, ⟨jstar, by simp⟩, ?_⟩
    by_cases h1 : j₁ = jstar
    · exact ⟨j₂, skipChainLast P (some Kstar) (I j₂), hS2A,
        by rw [Function.update_of_ne (fun h => hj12 (h1.trans h.symm))], hlc2⟩
    · exact ⟨j₁, skipChainLast P (some Kstar) (I j₁), hS1A,
        by rw [Function.update_of_ne h1], hlc1⟩

end RepairedSkip

end GreedyTreeSkip

end Papers.arxiv_2203_14310
