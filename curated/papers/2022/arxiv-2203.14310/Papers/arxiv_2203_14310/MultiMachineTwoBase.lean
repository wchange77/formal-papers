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

public import Papers.arxiv_2203_14310.MultiMachineSkip
public import Papers.arxiv_2203_14310.MultiMachineFMR
public import Papers.arxiv_2203_14310.OneMachineMonotoneDis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Machine Part Base Structures & Form-(a) Evaluation (§3.1)

This module builds the per-part auxiliary structures for the `O(√n log² n)` two-machine dynamic
interval scheduling algorithm (`main.tex:1025-1084`):

1. **Exact `slotSimList` step decomposition**: `slotSimList_partTail_none` and
   `slotSimList_partTail_some` relate `slotSimList` on `partTail` directly to `nextAcceptedInPart`.
2. **Linear active/inactive sweep (`splitActivePartWithCost`)**: sweeps `P.sort (· ≤ ·)` in
   `O(|P|)` visits to produce the sorted active list `activeSet P`, sorted inactive list
   `P \ activeSet P`, and for each interval `I ∈ P` the latest active interval `< I`.
3. **Off-chain DP (`buildFirstOffWithCost`)**: reverse sweep over `(activeSet P).sort (· ≤ ·)` in
   `O(|P| log |P|)` visits computing for each active `I` the earliest active interval `K_a > I`
   not on `greedyChain (activeSet P) I`, its immediate active predecessor `X_a` on the chain,
   and the number of chain steps from `I` to `X_a`.
4. **Form-(a) evaluation (`evalFormAWithCost`)**: answers any form-(a) 2-machine part query in
   `O(log² |P|)` visits using `TwoPartBase` and precomputed `tblB`/`tblC` tables.

## Main definitions

- `pairSlots`, `TwoPartBase`, `TwoPartBase.Rep`, `TwoPartBase.buildWithCost`.
- `TwoPartTblRep`, `evalFormAWithCost`.

## Main results

- `slotSimList_partTail_none`, `slotSimList_partTail_some`, `slotSimList_append`.
- `splitActivePartWithCost_spec`, `buildFirstOffWithCost_spec`, `TwoPartBase.buildWithCost_spec`.
- `evalFormAWithCost_spec`.
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

section SlotSimHelpers

variable {α : Type} [LinearOrder α]

/-- Convert a pair of slots into a `Fin 2 → Slot α` vector. -/
@[expose] def pairSlots (p : Slot α × Slot α) : Fin 2 → Slot α := ![p.1, p.2]

/-- First entry of `pairSlots p`. -/
theorem pairSlots_zero (p : Slot α × Slot α) : pairSlots p 0 = p.1 := rfl

/-- Second entry of `pairSlots p`. -/
theorem pairSlots_one (p : Slot α × Slot α) : pairSlots p 1 = p.2 := rfl

/-- Coordinate expansion of `pairSlots p`. -/
theorem pairSlots_eq (p : Slot α × Slot α) : pairSlots p = ![p.1, p.2] := rfl

theorem slotSimList_append {m : ℕ} (s : Fin m → Slot α) (L₁ L₂ : List (Interval α)) :
    slotSimList m s (L₁ ++ L₂) =
      let r₁ := slotSimList m s L₁
      let r₂ := slotSimList m r₁.1 L₂
      (r₂.1, r₁.2 + r₂.2) := by
  induction L₁ generalizing s with
  | nil => simp [slotSimList_nil]
  | cons a tl ih =>
    simp only [List.cons_append, slotSimList_cons, ih]
    exact Prod.ext rfl (by omega)

theorem slotStep_eq_self_of_not_avail {m : ℕ} (s : Fin m → Slot α) {K : Interval α}
    (h : ∀ j : Fin m, ¬ Slot.avail (s j) K) :
    slotStep m s K = (s, 0) :=
  slotStep_of_none (latestAvailSlot_eq_none_iff.mpr h)

theorem slotSimList_eq_self_of_not_avail {m : ℕ} (s : Fin m → Slot α) {L : List (Interval α)}
    (h : ∀ K ∈ L, ∀ j : Fin m, ¬ Slot.avail (s j) K) :
    slotSimList m s L = (s, 0) := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    simp only [slotSimList_cons]
    rw [slotStep_eq_self_of_not_avail s (h a (List.mem_cons_self ..))]
    dsimp only
    rw [ih (fun K hK => h K (List.mem_cons_of_mem a hK))]
    simp

theorem slotSimList_partTail_none {P : Finset (Interval α)} {m : ℕ} (hm : 1 ≤ m)
    {G : Fin m → Slot α} (hnone : nextAcceptedInPart P hm G = none) :
    slotSimList m G (partTail P hm G) = (G, 0) := by
  apply slotSimList_eq_self_of_not_avail
  intro K hK j hj
  rw [nextAcceptedInPart_eq, List.head?_eq_none_iff, List.filter_eq_nil_iff] at hnone
  have := hnone K hK
  simp only [decide_eq_true_eq, not_exists] at this
  exact this j hj

theorem stateMaxReal_le {m : ℕ} (hm : 1 ≤ m) (G : Fin m → Slot α) :
    (stateMaxReal hm G = none → ∀ j, ∃ u, G j = Slot.orig u) ∧
    (∀ Imax, stateMaxReal hm G = some Imax →
      (∃ j, G j = Slot.real Imax) ∧ ∀ j, G j ≤ Slot.real Imax) := by
  rw [stateMaxReal_eq]
  have hne : List.finRange m ≠ [] := by
    intro h0
    have := List.mem_finRange (⟨0, hm⟩ : Fin m)
    rw [h0] at this; cases this
  cases harg : listArgmax G (List.finRange m) with
  | none =>
    exact absurd (listArgmax_eq_none_iff' G (List.finRange m) |>.mp harg) hne
  | some jstar =>
    dsimp only
    have hmax : ∀ j, G j ≤ G jstar := fun j => le_listArgmax' harg (List.mem_finRange j)
    cases hGj : G jstar with
    | orig u =>
      refine ⟨fun _ j => ?_, fun _ h => by cases h⟩
      have hle := hmax j
      rw [hGj] at hle
      cases hGj' : G j with
      | orig v => exact ⟨v, rfl⟩
      | real I => rw [hGj'] at hle; exact False.elim hle
    | real I =>
      refine ⟨fun h => (by cases h), fun Imax heq => ?_⟩
      simp only [Option.some.injEq] at heq; subst heq
      exact ⟨⟨jstar, hGj⟩, fun j => hGj ▸ hmax j⟩

theorem stateMaxReal_slotStep {m : ℕ} (hm : 1 ≤ m) (G : Fin m → Slot α) {K : Interval α}
    (hav : ∃ j, Slot.avail (G j) K)
    (hgt : ∀ Imax, stateMaxReal hm G = some Imax → Imax < K) :
    stateMaxReal hm (slotStep m G K).1 = some K ∧ (slotStep m G K).2 = 1 := by
  have hne_la : latestAvailSlot m G K ≠ none := by
    intro h0
    obtain ⟨j, hj⟩ := hav
    exact latestAvailSlot_eq_none_iff.mp h0 j hj
  obtain ⟨jstar, hjstar⟩ := Option.ne_none_iff_exists'.mp hne_la
  have hstep1 : (slotStep m G K).1 = Function.update G jstar (Slot.real K) := by
    rw [slotStep_of_some hjstar]
  have hstep2 : (slotStep m G K).2 = 1 := by
    rw [slotStep_of_some hjstar]
  refine ⟨?_, hstep2⟩
  rw [hstep1]
  set G' := Function.update G jstar (Slot.real K)
  have hG'le : ∀ j, G' j ≤ Slot.real K := by
    intro j
    by_cases hj : j = jstar
    · subst hj; simp [G']
    · simp only [G', Function.update_of_ne hj]
      cases hmr : stateMaxReal hm G with
      | none =>
        obtain ⟨u, hu⟩ := (stateMaxReal_le hm G).1 hmr j
        rw [hu]; trivial
      | some Imax =>
        exact le_trans (((stateMaxReal_le hm G).2 Imax hmr).2 j) (le_of_lt (hgt Imax hmr))
  have hG'j : G' jstar = Slot.real K := Function.update_self jstar (Slot.real K) G
  rw [stateMaxReal_eq]
  have hne : List.finRange m ≠ [] := by
    intro h0
    have := List.mem_finRange (⟨0, hm⟩ : Fin m)
    rw [h0] at this; cases this
  cases harg : listArgmax G' (List.finRange m) with
  | none =>
    exact absurd ((listArgmax_eq_none_iff' G' (List.finRange m)).mp harg) hne
  | some jmax =>
    dsimp only
    have hle1 : G' jmax ≤ Slot.real K := hG'le jmax
    have hle2 : Slot.real K ≤ G' jmax := hG'j ▸ le_listArgmax' harg (List.mem_finRange jstar)
    rw [le_antisymm hle1 hle2]

theorem slotSimList_partTail_some {P : Finset (Interval α)} {m : ℕ} (hm : 1 ≤ m)
    {G : Fin m → Slot α} {K : Interval α}
    (hsome : nextAcceptedInPart P hm G = some K) :
    K ∈ P ∧
    (∃ j : Fin m, Slot.avail (G j) K) ∧
    (∀ Imax, stateMaxReal hm G = some Imax → Imax < K) ∧
    (∀ J ∈ P, (∀ Imax, stateMaxReal hm G = some Imax → Imax < J) → J < K →
      ∀ j : Fin m, ¬ Slot.avail (G j) J) ∧
    stateMaxReal hm (slotStep m G K).1 = some K ∧
    slotSimList m G (partTail P hm G) =
      let r := slotSimList m (slotStep m G K).1 ((P.filter (fun J => K < J)).sort (· ≤ ·))
      (r.1, 1 + r.2) := by
  have hmem_filt : K ∈ (partTail P hm G).filter (fun J => decide (∃ j, Slot.avail (G j) J)) :=
    List.mem_of_head? hsome
  obtain ⟨hK_tail, hK_av_d⟩ := List.mem_filter.mp hmem_filt
  have hK_av : ∃ j, Slot.avail (G j) K := of_decide_eq_true hK_av_d
  have hK_P : K ∈ P := by
    cases hmr : stateMaxReal hm G with
    | none => rw [partTail_of_none P hmr] at hK_tail; exact (Finset.mem_sort (· ≤ ·)).mp hK_tail
    | some Imax =>
      rw [partTail_of_some P hmr] at hK_tail
      exact (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hK_tail)).1
  have hK_gt : ∀ Imax, stateMaxReal hm G = some Imax → Imax < K := by
    intro Imax hmr
    rw [partTail_of_some P hmr] at hK_tail
    exact (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hK_tail)).2
  have htail_pw : (partTail P hm G).Pairwise (· ≤ ·) := by
    cases hmr : stateMaxReal hm G with
    | none => rw [partTail_of_none P hmr]; exact Finset.pairwise_sort _ (· ≤ ·)
    | some _ => rw [partTail_of_some P hmr]; exact Finset.pairwise_sort _ (· ≤ ·)
  have htail_nd : (partTail P hm G).Nodup := by
    cases hmr : stateMaxReal hm G with
    | none => rw [partTail_of_none P hmr]; exact Finset.sort_nodup _ _
    | some _ => rw [partTail_of_some P hmr]; exact Finset.sort_nodup _ _
  have hJ_in_tail : ∀ J ∈ P, (∀ Imax, stateMaxReal hm G = some Imax → Imax < J) →
      J ∈ partTail P hm G := by
    intro J hJP hJgt
    cases hmr : stateMaxReal hm G with
    | none => rw [partTail_of_none P hmr]; exact (Finset.mem_sort (· ≤ ·)).mpr hJP
    | some Imax =>
      rw [partTail_of_some P hmr]
      exact (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨hJP, hJgt Imax hmr⟩)
  have hmin : ∀ J ∈ partTail P hm G, J < K → ∀ j, ¬ Slot.avail (G j) J := by
    intro J hJ hJlt j hj
    have hJf : J ∈ (partTail P hm G).filter (fun X => decide (∃ i, Slot.avail (G i) X)) :=
      List.mem_filter.mpr ⟨hJ, decide_eq_true ⟨j, hj⟩⟩
    have hpw_f := htail_pw.filter (fun X => decide (∃ i, Slot.avail (G i) X))
    cases hf : (partTail P hm G).filter (fun X => decide (∃ i, Slot.avail (G i) X)) with
    | nil => rw [hf] at hJf; cases hJf
    | cons a tl =>
      have haK : a = K := by
        rw [nextAcceptedInPart_eq, hf] at hsome; exact Option.some.inj hsome
      subst haK
      rw [hf] at hpw_f hJf
      rcases List.mem_cons.mp hJf with rfl | hJtl
      · exact lt_irrefl _ hJlt
      · exact not_le_of_gt hJlt ((List.pairwise_cons.mp hpw_f).1 J hJtl)
  obtain ⟨hmr', hst2⟩ := stateMaxReal_slotStep hm G hK_av hK_gt
  refine ⟨hK_P, hK_av, hK_gt, fun J hJP hJgt hJlt => hmin J (hJ_in_tail J hJP hJgt) hJlt, hmr', ?_⟩
  set Lpre := (partTail P hm G).filter (fun J => decide (J < K))
  set Lpost := (P.filter (fun J => K < J)).sort (· ≤ ·)
  have hsplit : partTail P hm G = Lpre ++ K :: Lpost := by
    have hnd2 : (Lpre ++ K :: Lpost).Nodup := by
      rw [List.nodup_append]
      refine ⟨htail_nd.filter _, List.nodup_cons.mpr ⟨?_, Finset.sort_nodup _ _⟩, ?_⟩
      · intro hKm
        exact lt_irrefl K (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hKm)).2
      · intro x hx y hy heq; subst heq
        have hxlt : x < K := of_decide_eq_true (List.mem_filter.mp hx).2
        rcases List.mem_cons.mp hy with rfl | hyp
        · exact lt_irrefl _ hxlt
        · exact lt_asymm hxlt (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hyp)).2
    have hperm : (partTail P hm G).Perm (Lpre ++ K :: Lpost) :=
      (List.perm_ext_iff_of_nodup htail_nd hnd2).mpr fun x => by
        rw [List.mem_append, List.mem_cons, List.mem_filter, Finset.mem_sort, Finset.mem_filter]
        constructor
        · intro hx
          rcases lt_trichotomy x K with hlt | rfl | hgt
          · exact Or.inl ⟨hx, decide_eq_true hlt⟩
          · exact Or.inr (Or.inl rfl)
          · have hxP : x ∈ P := by
              cases hmr : stateMaxReal hm G with
              | none => rw [partTail_of_none P hmr] at hx; exact (Finset.mem_sort (· ≤ ·)).mp hx
              | some _ =>
                rw [partTail_of_some P hmr] at hx
                exact (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hx)).1
            exact Or.inr (Or.inr ⟨hxP, hgt⟩)
        · rintro (⟨hx, _⟩ | rfl | ⟨hxP, hxgt⟩)
          · exact hx
          · exact hK_tail
          · exact hJ_in_tail x hxP fun Imax hmr => lt_trans (hK_gt Imax hmr) hxgt
    have hpw2 : (Lpre ++ K :: Lpost).Pairwise (· ≤ ·) := by
      rw [List.pairwise_append]
      refine ⟨htail_pw.filter _, List.pairwise_cons.mpr ⟨?_, Finset.pairwise_sort _ _⟩, ?_⟩
      · intro y hy
        exact le_of_lt (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hy)).2
      · intro x hx y hy
        have hxlt : x < K := of_decide_eq_true (List.mem_filter.mp hx).2
        rcases List.mem_cons.mp hy with rfl | hyp
        · exact le_of_lt hxlt
        · exact le_of_lt (lt_trans hxlt (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hyp)).2)
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) htail_pw hpw2
  rw [hsplit, slotSimList_append]
  have hpre0 : slotSimList m G Lpre = (G, 0) :=
    slotSimList_eq_self_of_not_avail G fun J hJ =>
      hmin J (List.mem_filter.mp hJ).1 (of_decide_eq_true (List.mem_filter.mp hJ).2)
  rw [hpre0]
  simp only [slotSimList_cons, hst2, zero_add]

theorem stateMaxReal_pair_real {s : Slot α} {I : Interval α} (h : s < Slot.real I) :
    stateMaxReal (by omega : 1 ≤ 2) (pairSlots (s, Slot.real I)) = some I := by
  rw [stateMaxReal_eq]
  have hfin : List.finRange 2 = [0, 1] := by decide
  rw [hfin]
  simp only [listArgmax_cons, List.foldl_cons, List.foldl_nil, pairSlots_zero, pairSlots_one, h,
    ↓reduceIte]

theorem stateMaxReal_pair_orig (u₁ u₂ : WithTop α) :
    stateMaxReal (by omega : 1 ≤ 2) (pairSlots (Slot.orig u₁, Slot.orig u₂)) = none := by
  rw [stateMaxReal_eq]
  have hfin : List.finRange 2 = [0, 1] := by decide
  rw [hfin]
  simp only [listArgmax_cons, List.foldl_cons, List.foldl_nil, pairSlots_zero, pairSlots_one]
  by_cases h : Slot.orig u₁ < Slot.orig u₂ <;> simp [h, pairSlots_zero, pairSlots_one]

theorem greedyChain_mem_self_two (A : Finset (Interval α)) (I : Interval α) :
    I ∈ greedyChain A I := by
  cases h : greedyChain A I with
  | nil => have := greedyChain_head? A I; rw [h] at this; cases this
  | cons hd tl =>
    have hhd : hd = I := Option.some.inj (by rw [← greedyChain_head? A I, h]; rfl)
    rw [hhd]; exact List.mem_cons_self ..

theorem greedyChain_mem_le_self_two {A : Finset (Interval α)} {I K : Interval α}
    (hK : K ∈ greedyChain A I) : I ≤ K := by
  cases h : greedyChain A I with
  | nil => rw [h] at hK; cases hK
  | cons hd tl =>
    have hhd : hd = I := Option.some.inj (by rw [← greedyChain_head? A I, h]; rfl)
    subst hhd; rw [h] at hK
    rcases List.mem_cons.mp hK with rfl | htl
    · exact le_rfl
    · have hpw : (greedyChain A hd).Pairwise (· < ·) :=
        (greedyChain_pairwise_compatible A hd).imp fun hc =>
          Or.inl (lt_of_le_of_lt hc (Interval.lt _))
      rw [h] at hpw
      exact le_of_lt ((List.pairwise_cons.mp hpw).1 K htl)

theorem greedyChain_mem_next_two {A : Finset (Interval α)} {I X Y : Interval α}
    (hX : X ∈ greedyChain A I) (hlc : leftmostCompatible A X = some Y) :
    Y ∈ greedyChain A I := by
  induction hn : (A.filter (fun K => I.finish < K.finish)).card using Nat.strongRecOn
    generalizing I with
  | ind n ih =>
    cases h : leftmostCompatible A I with
    | none =>
      rw [greedyChain_of_none h, List.mem_singleton] at hX
      subst hX; rw [h] at hlc; cases hlc
    | some J =>
      rw [greedyChain_of_some h] at hX ⊢
      rcases List.mem_cons.mp hX with rfl | htl
      · rw [h] at hlc; cases hlc; exact List.mem_cons_of_mem _ (greedyChain_mem_self_two A Y)
      · have hlt : I.finish < J.finish := leftmostCompatible_finish_lt h
        have hcard : (A.filter (fun K => J.finish < K.finish)).card < n := by
          rw [← hn]
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
          · intro K hK
            rw [Finset.mem_filter] at hK ⊢
            exact ⟨hK.1, lt_trans hlt hK.2⟩
          · exact ⟨J, Finset.mem_filter.mpr ⟨(leftmostCompatible_eq_some_iff.mp h).1, hlt⟩,
              by simp⟩
        exact List.mem_cons_of_mem I (ih _ hcard htl rfl)

theorem greedyChain_suffix_two {A : Finset (Interval α)} {I X Y : Interval α}
    (hX : X ∈ greedyChain A I) (hY : Y ∈ greedyChain A I) (hXY : X ≤ Y) :
    Y ∈ greedyChain A X := by
  induction hn : (A.filter (fun K => I.finish < K.finish)).card using Nat.strongRecOn
    generalizing I with
  | ind n ih =>
    cases h : leftmostCompatible A I with
    | none =>
      rw [greedyChain_of_none h, List.mem_singleton] at hX hY
      rw [hX, hY]; exact greedyChain_mem_self_two A I
    | some J =>
      rw [greedyChain_of_some h] at hX hY
      rcases List.mem_cons.mp hX with hXI | hXtl
      · rw [hXI, greedyChain_of_some h]; exact hY
      · rcases List.mem_cons.mp hY with hYI | hYtl
        · have hJleX := greedyChain_mem_le_self_two hXtl
          have hIltJ : I < J := Or.inl (leftmostCompatible_finish_lt h)
          rw [hYI] at hXY
          exact False.elim (not_lt_of_ge hXY (lt_of_lt_of_le hIltJ hJleX))
        · have hlt : I.finish < J.finish := leftmostCompatible_finish_lt h
          have hcard : (A.filter (fun K => J.finish < K.finish)).card < n := by
            rw [← hn]
            refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
            · intro K hK; rw [Finset.mem_filter] at hK ⊢; exact ⟨hK.1, lt_trans hlt hK.2⟩
            · exact ⟨J, Finset.mem_filter.mpr ⟨(leftmostCompatible_eq_some_iff.mp h).1, hlt⟩,
                by simp⟩
          exact ih _ hcard hXtl hYtl rfl

theorem partTail_pair_real (P : Finset (Interval α)) {s : Slot α} {I : Interval α}
    (h : s < Slot.real I) :
    partTail P (by omega : 1 ≤ 2) (pairSlots (s, Slot.real I)) =
      (P.filter (fun K => I < K)).sort (· ≤ ·) :=
  partTail_of_some P (stateMaxReal_pair_real h)

theorem slotsMultiset_pair_comm (a b : Slot α) :
    slotsMultiset (pairSlots (a, b)) = slotsMultiset (pairSlots (b, a)) := by
  rw [slotsMultiset_eq_map, slotsMultiset_eq_map]
  have hfin : List.finRange 2 = [0, 1] := by decide
  rw [hfin]
  simp only [List.map_cons, List.map_nil, pairSlots_zero, pairSlots_one]
  exact Multiset.coe_eq_coe.mpr (List.Perm.swap b a [])

end SlotSimHelpers

/-! ### Linear Active/Inactive Partition Sweep -/

section SplitActivePart

/-- State of the linear forward sweep over `P.sort (· ≤ ·)` separating active from inactive
intervals while recording the previous active interval for every interval in `P`. -/
structure ActiveSplitResult (α : Type) [LinearOrder α] where
  /-- Active intervals discovered so far in descending finish-time order. -/
  activeRev : List (Interval α)
  /-- Inactive intervals discovered so far in descending finish-time order. -/
  inactRev : List (Interval α)
  /-- Map storing the immediately preceding active interval for each scanned interval. -/
  prevAct : AVLMap (Interval α) (Interval α)
  /-- Maximum start time observed so far in the forward finish-time sweep. -/
  maxStart : Option α
  /-- Most recent active interval observed so far. -/
  lastAct : Option (Interval α)

variable {α : Type} [LinearOrder α]

/-- Linear sweep over `P.sort (· ≤ ·)` producing `activeSet P`, `P \ activeSet P`, and
`prevAct[I] = max { J ∈ activeSet P | J < I }` in `O(|P| log |P|)` visits. -/
@[expose] def splitActivePartWithCost (P : Finset (Interval α)) :
    ActiveSplitResult α × ℕ :=
  let sortedP := P.sort (· ≤ ·)
  sortedP.foldl
    (fun (acc : ActiveSplitResult α × ℕ) I =>
      let st := acc.1
      let isAct := match st.maxStart with
        | none => true
        | some ms => decide (ms < I.start)
      let insRes := match st.lastAct with
        | none => (st.prevAct, 1)
        | some la => st.prevAct.insertWithCost I la
      if isAct then
        (⟨I :: st.activeRev, st.inactRev, insRes.1, some I.start, some I⟩,
          acc.2 + insRes.2 + 1)
      else
        (⟨st.activeRev, I :: st.inactRev, insRes.1, st.maxStart, st.lastAct⟩,
          acc.2 + insRes.2 + 1))
    (⟨[], [], .nil, none, none⟩, 1)

theorem mem_activeSet_iff_lt_start {P : Finset (Interval α)} (hd : DistinctEndpoints P)
    {I : Interval α} (hIP : I ∈ P) :
    I ∈ activeSet P ↔ ∀ J ∈ P, J < I → J.start < I.start := by
  rw [mem_activeSet_iff]
  constructor
  · intro ⟨_, hno⟩ J hJP hJlt
    by_contra hge
    have hIJ : I.start ≤ J.start := le_of_not_gt hge
    have hJf : J.finish ≤ I.finish := Interval.finish_le_of_le (le_of_lt hJlt)
    exact hno J hJP (ne_of_lt hJlt) ⟨hIJ, hJf⟩
  · intro hall
    refine ⟨hIP, fun J hJP hJne hc => ?_⟩
    have hJlt : J < I := by
      rcases eq_or_lt_of_le hc.2 with hfeq | hflt
      · exact absurd (hd.2.1 J hJP I hIP hfeq) hJne
      · exact Or.inl hflt
    exact not_le_of_gt (hall J hJP hJlt) hc.1

theorem splitActivePartWithCost_spec {P : Finset (Interval α)} (hd : DistinctEndpoints P) :
    let res := splitActivePartWithCost P
    res.1.activeRev = ((activeSet P).sort (· ≤ ·)).reverse ∧
    res.1.inactRev = ((P \ activeSet P).sort (· ≤ ·)).reverse ∧
    res.1.prevAct.Valid ∧
    AVLMap.keys res.1.prevAct ⊆ P ∧
    (∀ I ∈ P, ∀ la, (res.1.prevAct.findWithCost I).1 = some la ↔
      la ∈ activeSet P ∧ la < I ∧ ∀ J ∈ activeSet P, J < I → J ≤ la) ∧
    (∀ I ∈ P, I ∉ activeSet P → ∃ la, (res.1.prevAct.findWithCost I).1 = some la) ∧
    res.2 ≤ 5 * (P.card + 1) * (Nat.log 2 (P.card + 1) + 2) := by
  set sortedP := P.sort (· ≤ ·)
  have hpw : sortedP.Pairwise (· < ·) := by
    have h1 := Finset.pairwise_sort P (· ≤ ·)
    have hnd := Finset.sort_nodup P (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      have hle := List.pairwise_iff_getElem.mp h1 i j hi hj hij
      have hne : sortedP[i] ≠ sortedP[j] := fun heq =>
        absurd (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)) (ne_of_lt hij)
      exact lt_of_le_of_ne hle hne
  set L := Nat.log 2 (P.card + 1) + 2
  set stepFn : ActiveSplitResult α × ℕ → Interval α → ActiveSplitResult α × ℕ :=
    fun acc I =>
      let st := acc.1
      let isAct := match st.maxStart with
        | none => true
        | some ms => decide (ms < I.start)
      let insRes := match st.lastAct with
        | none => (st.prevAct, 1)
        | some la => st.prevAct.insertWithCost I la
      if isAct then
        (⟨I :: st.activeRev, st.inactRev, insRes.1, some I.start, some I⟩,
          acc.2 + insRes.2 + 1)
      else
        (⟨st.activeRev, I :: st.inactRev, insRes.1, st.maxStart, st.lastAct⟩,
          acc.2 + insRes.2 + 1)
  have hinv : ∀ (pre rest : List (Interval α)) (st : ActiveSplitResult α) (c0 : ℕ),
      pre ++ rest = sortedP →
      st.activeRev = (pre.filter (fun K => decide (K ∈ activeSet P))).reverse →
      st.inactRev = (pre.filter (fun K => decide (K ∉ activeSet P))).reverse →
      st.prevAct.Valid →
      AVLMap.keys st.prevAct ⊆ pre.toFinset →
      (∀ I ∈ pre, ∀ la, (st.prevAct.findWithCost I).1 = some la ↔
        la ∈ activeSet P ∧ la < I ∧ ∀ J ∈ activeSet P, J < I → J ≤ la) →
      (∀ ms, st.maxStart = some ms ↔
        (∃ J ∈ pre, J.start = ms) ∧ ∀ J ∈ pre, J.start ≤ ms) →
      (st.maxStart = none ↔ pre = []) →
      (∀ la, st.lastAct = some la ↔
        la ∈ pre ∧ la ∈ activeSet P ∧ ∀ J ∈ pre, J ∈ activeSet P → J ≤ la) →
      (st.lastAct = none ↔ ∀ J ∈ pre, J ∉ activeSet P) →
      let res := rest.foldl stepFn (st, c0)
      res.1.activeRev = (sortedP.filter (fun K => decide (K ∈ activeSet P))).reverse ∧
      res.1.inactRev = (sortedP.filter (fun K => decide (K ∉ activeSet P))).reverse ∧
      res.1.prevAct.Valid ∧
      AVLMap.keys res.1.prevAct ⊆ P ∧
      (∀ I ∈ sortedP, ∀ la, (res.1.prevAct.findWithCost I).1 = some la ↔
        la ∈ activeSet P ∧ la < I ∧ ∀ J ∈ activeSet P, J < I → J ≤ la) ∧
      res.2 ≤ c0 + rest.length * (3 * L) := by
    intro pre rest
    induction rest generalizing pre with
    | nil =>
      intro st c0 hcat ha hi hv hkeys hfind _ _ _ _
      rw [List.append_nil] at hcat; subst hcat
      have hsubP : AVLMap.keys st.prevAct ⊆ P := fun k hk =>
        (Finset.mem_sort (· ≤ ·)).mp (List.mem_toFinset.mp (hkeys hk))
      exact ⟨ha, hi, hv, hsubP, hfind, by simp⟩
    | cons I tl ih =>
      intro st c0 hcat ha hi hv hkeys hfind hms_s hms_n hla_s hla_n
      have hpw_cat := hcat ▸ hpw
      have hpre_lt_I : ∀ J ∈ pre, J < I := fun J hJ =>
        (List.pairwise_append.mp hpw_cat).2.2 J hJ I (List.mem_cons_self ..)
      have hI_lt_tl : ∀ J ∈ tl, I < J := fun J hJ =>
        (List.pairwise_cons.mp (List.pairwise_append.mp hpw_cat).2.1).1 J hJ
      have hI_mem : I ∈ P :=
        (Finset.mem_sort (· ≤ ·)).mp
          (show I ∈ sortedP from hcat ▸ List.mem_append_right pre (List.mem_cons_self ..))
      have hlt_iff_pre : ∀ J ∈ P, J < I ↔ J ∈ pre := by
        intro J hJP
        have hJ_s : J ∈ pre ++ I :: tl := hcat ▸ (Finset.mem_sort (· ≤ ·)).mpr hJP
        constructor
        · intro hJlt
          rcases List.mem_append.mp hJ_s with hp | hcons
          · exact hp
          · rcases List.mem_cons.mp hcons with rfl | htl
            · exact absurd hJlt (lt_irrefl _)
            · exact absurd (lt_trans hJlt (hI_lt_tl J htl)) (lt_irrefl _)
        · exact hpre_lt_I J
      have hpre_sub : pre.toFinset ⊆ P := fun J hJ =>
        (Finset.mem_sort (· ≤ ·)).mp
          (show J ∈ sortedP from hcat ▸ List.mem_append_left _ (List.mem_toFinset.mp hJ))
      have hact_iff : (match st.maxStart with
          | none => true | some ms => decide (ms < I.start)) = decide (I ∈ activeSet P) := by
        cases hms : st.maxStart with
        | none =>
          have hp0 : pre = [] := hms_n.mp hms
          have hIA : I ∈ activeSet P := by
            rw [mem_activeSet_iff_lt_start hd hI_mem]
            intro J hJP hJlt
            have := (hlt_iff_pre J hJP).mp hJlt; rw [hp0] at this; cases this
          simp [hIA]
        | some ms =>
          obtain ⟨⟨J₀, hJ₀p, hJ₀s⟩, hms_max⟩ := (hms_s ms).mp hms
          rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
            mem_activeSet_iff_lt_start hd hI_mem]
          constructor
          · intro hlt J hJP hJlt
            exact lt_of_le_of_lt (hms_max J ((hlt_iff_pre J hJP).mp hJlt)) hlt
          · intro hall
            rw [← hJ₀s]
            exact hall J₀ (hpre_sub (List.mem_toFinset.mpr hJ₀p)) (hpre_lt_I J₀ hJ₀p)
      have hI_not_keys : I ∉ AVLMap.keys st.prevAct := by
        intro hk
        exact lt_irrefl I (hpre_lt_I I (List.mem_toFinset.mp (hkeys hk)))
      have hk_card : (AVLMap.keys st.prevAct).card ≤ P.card :=
        Finset.card_le_card (hkeys.trans hpre_sub)
      have hht_le : st.prevAct.cachedHeight ≤ 2 * Nat.log 2 (P.card + 1) := by
        have h1 := hv.cachedHeight_le_two_mul_log
        have h2 := Nat.log_mono_right (b := 2)
          (show (AVLMap.keys st.prevAct).card + 1 ≤ P.card + 1 by omega)
        omega
      set insRes := match st.lastAct with
        | none => (st.prevAct, 1)
        | some la => st.prevAct.insertWithCost I la
      have hins_spec : insRes.1.Valid ∧
          AVLMap.keys insRes.1 ⊆ (pre ++ [I]).toFinset ∧
          (∀ K ∈ pre ++ [I], ∀ la, (insRes.1.findWithCost K).1 = some la ↔
            la ∈ activeSet P ∧ la < K ∧ ∀ J ∈ activeSet P, J < K → J ≤ la) ∧
          insRes.2 + 1 ≤ 3 * L := by
        cases hla : st.lastAct with
        | none =>
          simp only [insRes, hla]
          have hnoA : ∀ J ∈ pre, J ∉ activeSet P := hla_n.mp hla
          refine ⟨hv, fun k hk => by simp [List.mem_toFinset.mp (hkeys hk)],
            fun K hK la => ?_, by omega⟩
          rw [List.mem_append, List.mem_singleton] at hK
          rcases hK with hKp | hKI
          · exact hfind K hKp la
          · rw [hKI]
            constructor
            · intro hfs
              have hnone := (AVLMap.findWithCost_spec I hv).1.mpr hI_not_keys
              rw [hnone] at hfs; cases hfs
            · rintro ⟨hlaA, hlalt, _⟩
              exact absurd hlaA (hnoA la ((hlt_iff_pre la (activeSet_subset P hlaA)).mp hlalt))
        | some la0 =>
          simp only [insRes, hla]
          obtain ⟨hla0_p, hla0_A, hla0_max⟩ := (hla_s la0).mp hla
          obtain ⟨hv', hkeys', hfI, hfoth, hc_ins⟩ := st.prevAct.insertWithCost_spec I la0 hv
          refine ⟨hv', ?_, fun K hK la => ?_, by omega⟩
          · intro k hk
            rw [hkeys', Finset.mem_insert] at hk
            rcases hk with rfl | hkp
            · simp
            · simp [List.mem_toFinset.mp (hkeys hkp)]
          · rw [List.mem_append, List.mem_singleton] at hK
            rcases hK with hKp | rfl
            · have hne : K ≠ I := ne_of_lt (hpre_lt_I K hKp)
              rw [hfoth K hne]
              exact hfind K hKp la
            · rw [hfI, Option.some.injEq]
              constructor
              · rintro rfl
                refine ⟨hla0_A, hpre_lt_I la0 hla0_p, fun J hJA hJlt =>
                  hla0_max J ((hlt_iff_pre J (activeSet_subset P hJA)).mp hJlt) hJA⟩
              · rintro ⟨hlaA, hlalt, hlamax⟩
                exact le_antisymm
                  (hlamax la0 hla0_A (hpre_lt_I la0 hla0_p))
                  (hla0_max la ((hlt_iff_pre la (activeSet_subset P hlaA)).mp hlalt) hlaA)
      have hcat' : (pre ++ [I]) ++ tl = sortedP := by simpa [List.append_assoc] using hcat
      rw [List.foldl_cons]
      by_cases hIA : I ∈ activeSet P
      · have hstep_eq : stepFn (st, c0) I =
            (⟨I :: st.activeRev, st.inactRev, insRes.1, some I.start, some I⟩,
              c0 + (insRes.2 + 1)) := by
          dsimp only [stepFn]
          rw [hact_iff]
          simp only [hIA, decide_true, ↓reduceIte, insRes]
          exact Prod.ext rfl (by omega)
        rw [hstep_eq]
        have ha' : I :: st.activeRev =
            ((pre ++ [I]).filter (fun K => decide (K ∈ activeSet P))).reverse := by
          rw [List.filter_append, List.reverse_append, ha]
          simp [hIA]
        have hi' : st.inactRev =
            ((pre ++ [I]).filter (fun K => decide (K ∉ activeSet P))).reverse := by
          rw [List.filter_append, List.reverse_append, hi]
          simp [hIA]
        have hms_s' : ∀ ms, some I.start = some ms ↔
            (∃ J ∈ pre ++ [I], J.start = ms) ∧ ∀ J ∈ pre ++ [I], J.start ≤ ms := by
          intro ms
          have hI_gt_pre : ∀ J ∈ pre, J.start < I.start := fun J hJ =>
            (mem_activeSet_iff_lt_start hd hI_mem).mp hIA J
              (hpre_sub (List.mem_toFinset.mpr hJ)) (hpre_lt_I J hJ)
          constructor
          · intro h; cases h
            refine ⟨⟨I, by simp, rfl⟩, fun J hJ => ?_⟩
            rw [List.mem_append, List.mem_singleton] at hJ
            rcases hJ with hJp | rfl
            · exact le_of_lt (hI_gt_pre J hJp)
            · exact le_rfl
          · rintro ⟨⟨J, hJ, rfl⟩, hmax⟩
            congr 1
            apply le_antisymm (hmax I (by simp))
            rw [List.mem_append, List.mem_singleton] at hJ
            rcases hJ with hJp | rfl
            · exact le_of_lt (hI_gt_pre J hJp)
            · exact le_rfl
        have hla_s' : ∀ la, some I = some la ↔
            la ∈ pre ++ [I] ∧ la ∈ activeSet P ∧ ∀ J ∈ pre ++ [I], J ∈ activeSet P → J ≤ la := by
          intro la
          constructor
          · intro h; cases h
            refine ⟨by simp, hIA, fun J hJ _ => ?_⟩
            rw [List.mem_append, List.mem_singleton] at hJ
            rcases hJ with hJp | rfl
            · exact le_of_lt (hpre_lt_I J hJp)
            · exact le_rfl
          · rintro ⟨hla_m, _, hmax⟩
            congr 1
            apply le_antisymm (hmax I (by simp) hIA)
            rw [List.mem_append, List.mem_singleton] at hla_m
            rcases hla_m with hJp | rfl
            · exact le_of_lt (hpre_lt_I la hJp)
            · exact le_rfl
        obtain ⟨r1, r2, r3, r3k, r4, r5⟩ := ih (pre ++ [I])
          ⟨I :: st.activeRev, st.inactRev, insRes.1, some I.start, some I⟩
          (c0 + (insRes.2 + 1)) hcat' ha' hi'
          hins_spec.1 hins_spec.2.1 hins_spec.2.2.1 hms_s' (by simp) hla_s'
          ⟨fun h => (by cases h), fun h => absurd hIA (h I (by simp))⟩
        refine ⟨r1, r2, r3, r3k, r4, ?_⟩
        rw [List.length_cons, Nat.succ_mul]
        have hc := hins_spec.2.2.2
        omega
      · have hstep_eq : stepFn (st, c0) I =
            (⟨st.activeRev, I :: st.inactRev, insRes.1, st.maxStart, st.lastAct⟩,
              c0 + (insRes.2 + 1)) := by
          dsimp only [stepFn]
          rw [hact_iff]
          simp only [hIA, decide_false, Bool.false_eq_true, ↓reduceIte, insRes]
          exact Prod.ext rfl (by omega)
        rw [hstep_eq]
        have ha' : st.activeRev =
            ((pre ++ [I]).filter (fun K => decide (K ∈ activeSet P))).reverse := by
          rw [List.filter_append, List.reverse_append, ha]; simp [hIA]
        have hi' : I :: st.inactRev =
            ((pre ++ [I]).filter (fun K => decide (K ∉ activeSet P))).reverse := by
          rw [List.filter_append, List.reverse_append, hi]; simp [hIA]
        have hI_le_ms : ∃ J ∈ pre, I.start ≤ J.start := by
          by_contra hno; push Not at hno
          apply hIA
          rw [mem_activeSet_iff_lt_start hd hI_mem]
          intro J hJP hJlt
          exact hno J ((hlt_iff_pre J hJP).mp hJlt)
        have hms_s' : ∀ ms, st.maxStart = some ms ↔
            (∃ J ∈ pre ++ [I], J.start = ms) ∧ ∀ J ∈ pre ++ [I], J.start ≤ ms := by
          intro ms
          rw [hms_s]
          constructor
          · rintro ⟨⟨J, hJp, hJs⟩, hmax⟩
            refine ⟨⟨J, List.mem_append_left _ hJp, hJs⟩, fun K hK => ?_⟩
            rw [List.mem_append, List.mem_singleton] at hK
            rcases hK with hKp | rfl
            · exact hmax K hKp
            · obtain ⟨J₁, hJ₁p, hIJ₁⟩ := hI_le_ms
              exact le_trans hIJ₁ (hmax J₁ hJ₁p)
          · rintro ⟨⟨J, hJm, hJeq⟩, hmax⟩
            have hJp_all : ∀ K ∈ pre, K.start ≤ ms := fun K hK =>
              hmax K (List.mem_append_left _ hK)
            rw [List.mem_append, List.mem_singleton] at hJm
            rcases hJm with hJp | hJI
            · exact ⟨⟨J, hJp, hJeq⟩, hJp_all⟩
            · obtain ⟨J₁, hJ₁p, hIJ₁⟩ := hI_le_ms
              rw [hJI] at hJeq
              have heq : J₁.start = ms := le_antisymm (hJp_all J₁ hJ₁p) (hJeq ▸ hIJ₁)
              exact ⟨⟨J₁, hJ₁p, heq⟩, hJp_all⟩
        have hms_n' : st.maxStart = none ↔ pre ++ [I] = [] := by
          obtain ⟨J₁, hJ₁p, _⟩ := hI_le_ms
          have hne_pre : pre ≠ [] := fun h0 => by rw [h0] at hJ₁p; cases hJ₁p
          simp [hms_n, hne_pre]
        have hla_s' : ∀ la, st.lastAct = some la ↔
            la ∈ pre ++ [I] ∧ la ∈ activeSet P ∧ ∀ J ∈ pre ++ [I], J ∈ activeSet P → J ≤ la := by
          intro la
          rw [hla_s]
          constructor
          · rintro ⟨hlap, hlaA, hmax⟩
            refine ⟨List.mem_append_left _ hlap, hlaA, fun J hJ hJA => ?_⟩
            rw [List.mem_append, List.mem_singleton] at hJ
            rcases hJ with hJp | rfl
            · exact hmax J hJp hJA
            · exact absurd hJA hIA
          · rintro ⟨hlam, hlaA, hmax⟩
            rw [List.mem_append, List.mem_singleton] at hlam
            rcases hlam with hlap | rfl
            · exact ⟨hlap, hlaA, fun J hJp hJA => hmax J (List.mem_append_left _ hJp) hJA⟩
            · exact absurd hlaA hIA
        have hla_n' : st.lastAct = none ↔ ∀ J ∈ pre ++ [I], J ∉ activeSet P := by
          rw [hla_n]
          constructor
          · intro h J hJ
            rw [List.mem_append, List.mem_singleton] at hJ
            rcases hJ with hJp | rfl
            · exact h J hJp
            · exact hIA
          · intro h J hJp; exact h J (List.mem_append_left _ hJp)
        obtain ⟨r1, r2, r3, r3k, r4, r5⟩ := ih (pre ++ [I])
          ⟨st.activeRev, I :: st.inactRev, insRes.1, st.maxStart, st.lastAct⟩
          (c0 + (insRes.2 + 1)) hcat' ha' hi'
          hins_spec.1 hins_spec.2.1 hins_spec.2.2.1 hms_s' hms_n' hla_s' hla_n'
        refine ⟨r1, r2, r3, r3k, r4, ?_⟩
        rw [List.length_cons, Nat.succ_mul]
        have hc := hins_spec.2.2.2
        omega
  obtain ⟨h1, h2, h3, h3k, h4, h5⟩ := hinv [] sortedP ⟨[], [], .nil, none, none⟩ 1 rfl rfl rfl
    AVLMap.valid_nil (by simp [AVLMap.keys_nil])
    (fun _ h => by cases h) (fun _ => by simp) (by simp) (fun _ => by simp) (by simp)
  have hfilt_act : sortedP.filter (fun K => decide (K ∈ activeSet P)) =
      (activeSet P).sort (· ≤ ·) := by
    have hnd1 : (sortedP.filter (fun K => decide (K ∈ activeSet P))).Nodup :=
      (Finset.sort_nodup P (· ≤ ·)).filter _
    have hnd2 : ((activeSet P).sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
    have hperm : (sortedP.filter (fun K => decide (K ∈ activeSet P))).Perm
        ((activeSet P).sort (· ≤ ·)) :=
      (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x => by
        rw [List.mem_filter, Finset.mem_sort, Finset.mem_sort, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨activeSet_subset P h, h⟩⟩
    exact hperm.eq_of_pairwise (fun _ _ _ _ a b => le_antisymm a b)
      ((Finset.pairwise_sort P (· ≤ ·)).filter _) (Finset.pairwise_sort _ _)
  have hfilt_inact : sortedP.filter (fun K => decide (K ∉ activeSet P)) =
      (P \ activeSet P).sort (· ≤ ·) := by
    have hnd1 : (sortedP.filter (fun K => decide (K ∉ activeSet P))).Nodup :=
      (Finset.sort_nodup P (· ≤ ·)).filter _
    have hnd2 : ((P \ activeSet P).sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
    have hperm : (sortedP.filter (fun K => decide (K ∉ activeSet P))).Perm
        ((P \ activeSet P).sort (· ≤ ·)) :=
      (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x => by
        rw [List.mem_filter, Finset.mem_sort, Finset.mem_sort, Finset.mem_sdiff, decide_eq_true_eq]
    exact hperm.eq_of_pairwise (fun _ _ _ _ a b => le_antisymm a b)
      ((Finset.pairwise_sort P (· ≤ ·)).filter _) (Finset.pairwise_sort _ _)
  refine ⟨by rw [← hfilt_act]; exact h1, by rw [← hfilt_inact]; exact h2, h3, h3k,
    fun I hIP => h4 I ((Finset.mem_sort (· ≤ ·)).mpr hIP), fun I hIP hInA => ?_, ?_⟩
  · have hex_sub : ∃ J ∈ activeSet P, J < I := by
      have hne : (P.filter (fun J => J ≠ I ∧ ContainedIn J I)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hInA
        rw [mem_activeSet_iff]
        refine ⟨hIP, fun J hJP hne hc => ?_⟩
        have : J ∈ P.filter (fun K => K ≠ I ∧ ContainedIn K I) :=
          Finset.mem_filter.mpr ⟨hJP, hne, hc⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
      obtain ⟨J₀, hJ₀A, hJ₀c⟩ := exists_active_containedIn hIP
      have hJ₀ne : J₀ ≠ I := fun heq => hInA (heq ▸ hJ₀A)
      have hJ₀lt : J₀ < I := by
        rcases eq_or_lt_of_le hJ₀c.2 with hfeq | hflt
        · exact absurd (hd.2.1 J₀ (activeSet_subset P hJ₀A) I hIP hfeq) hJ₀ne
        · exact Or.inl hflt
      exact ⟨J₀, hJ₀A, hJ₀lt⟩
    have hne_lt : ((activeSet P).filter (fun J => J < I)).Nonempty := by
      obtain ⟨J₀, hJ₀A, hJ₀lt⟩ := hex_sub
      exact ⟨J₀, Finset.mem_filter.mpr ⟨hJ₀A, hJ₀lt⟩⟩
    set la := ((activeSet P).filter (fun J => J < I)).max' hne_lt
    have hla_f := Finset.mem_filter.mp (Finset.max'_mem _ hne_lt)
    refine ⟨la, (h4 I ((Finset.mem_sort (· ≤ ·)).mpr hIP) la).mpr
      ⟨hla_f.1, hla_f.2, fun J hJA hJlt => ?_⟩⟩
    exact Finset.le_max' _ J (Finset.mem_filter.mpr ⟨hJA, hJlt⟩)
  · have hlen : sortedP.length = P.card := Finset.length_sort (· ≤ ·)
    change (sortedP.foldl stepFn (⟨[], [], .nil, none, none⟩, 1)).2 ≤ 5 * (P.card + 1) * L
    rw [hlen] at h5
    have hL2 : 2 ≤ L := by omega
    nlinarith only [h5, hL2]

end SplitActivePart

/-! ### Off-Chain DP (`firstOff`, `main.tex:1048-1054`) -/

section FirstOffDP

variable {α : Type} [LinearOrder α]

/-- Semantic specification of `firstOff`: for an active interval `I ∈ A = activeSet P`,
- `none` means every active interval `K ∈ A` with `I ≤ K` lies on `greedyChain A I`;
- `some (K_a, X_a, steps)` means `K_a` is the earliest active interval `> I` NOT on
  `greedyChain A I`, `X_a ∈ greedyChain A I` is the immediate predecessor of `K_a` in `A`
  (so `activeSucc A X_a = some K_a` and `Overlaps X_a K_a`), every active interval in `[I, K_a)`
  lies on `greedyChain A I` up to `X_a`, and `steps = greedyDepth A I - greedyDepth A X_a`. -/
@[expose] def FirstOffSpec (P : Finset (Interval α)) (I : Interval α) :
    Option (Interval α × Interval α × ℕ) → Prop
  | none => ∀ K ∈ activeSet P, I ≤ K → K ∈ greedyChain (activeSet P) I
  | some (K_a, X_a, steps) =>
    K_a ∈ activeSet P ∧ I < K_a ∧ K_a ∉ greedyChain (activeSet P) I ∧
    X_a ∈ greedyChain (activeSet P) I ∧
    X_a < K_a ∧ K_a.start < X_a.finish ∧
    (∀ J ∈ activeSet P, I ≤ J → J < K_a → J ∈ greedyChain (activeSet P) I ∧ J ≤ X_a) ∧
    steps = greedyDepth (activeSet P) I - greedyDepth (activeSet P) X_a

/-- Compute the `firstOff` table over `activeRev = ((activeSet P).sort (· ≤ ·)).reverse` in
`O(|A| log |A|)` visits via a single reverse sweep (`main.tex:1048-1054`). -/
@[expose] def buildFirstOffWithCost (activeRev : List (Interval α)) :
    AVLMap (Interval α) (Option (Interval α × Interval α × ℕ)) × ℕ :=
  let res := activeRev.foldl
    (fun (acc : AVLMap (Interval α) (Option (Interval α × Interval α × ℕ)) ×
          Option (Interval α) × ℕ) I =>
      let tbl := acc.1
      let nextOpt := acc.2.1
      let cost := acc.2.2
      match nextOpt with
      | none =>
        let ins := tbl.insertWithCost I none
        (ins.1, some I, cost + ins.2 + 1)
      | some K_next =>
        if I.finish ≤ K_next.start then
          let lk := tbl.findWithCost K_next
          let val := match lk.1 with
            | some (some (Ka, Xa, st)) => some (Ka, Xa, st + 1)
            | _ => none
          let ins := tbl.insertWithCost I val
          (ins.1, some I, cost + lk.2 + ins.2 + 1)
        else
          let ins := tbl.insertWithCost I (some (K_next, I, 0))
          (ins.1, some I, cost + ins.2 + 1))
    (.nil, none, 1)
  (res.1, res.2.2)

private theorem leftmostCompatible_eq_next_of_le {A : Finset (Interval α)}
    {I K : Interval α} (hKA : K ∈ A)
    (hsucc : ∀ J ∈ A, I < J → K ≤ J) (hcomp : I.finish ≤ K.start) :
    leftmostCompatible A I = some K := by
  rw [leftmostCompatible_eq_some_iff]
  refine ⟨hKA, hcomp, fun J hJA hIJ => ?_⟩
  have hIltJ : I < J := by
    have hIf : I.finish < J.finish := lt_of_le_of_lt hIJ J.lt
    exact Or.inl hIf
  exact hsucc J hJA hIltJ

theorem buildFirstOffWithCost_spec {P : Finset (Interval α)} :
    let activeRev := ((activeSet P).sort (· ≤ ·)).reverse
    let res := buildFirstOffWithCost activeRev
    res.1.Valid ∧
    AVLMap.keys res.1 = activeSet P ∧
    (∀ I ∈ activeSet P, ∃ v, (res.1.findWithCost I).1 = some v ∧ FirstOffSpec P I v) ∧
    res.2 ≤ 6 * (P.card + 1) * (Nat.log 2 (P.card + 1) + 2) := by
  set A := activeSet P
  have hmono : activeSet A = A := activeSet_idempotent P
  set activeRev := (A.sort (· ≤ ·)).reverse
  have hpw_rev : activeRev.Pairwise (· > ·) := by
    rw [List.pairwise_reverse]
    have h1 := Finset.pairwise_sort A (· ≤ ·)
    have hnd := Finset.sort_nodup A (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      have hle := List.pairwise_iff_getElem.mp h1 i j hi hj hij
      have hne : (A.sort (· ≤ ·))[i] ≠ (A.sort (· ≤ ·))[j] := fun heq =>
        absurd (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)) (ne_of_lt hij)
      exact lt_of_le_of_ne hle hne
  set L := Nat.log 2 (P.card + 1) + 2
  set stepFn :
      AVLMap (Interval α) (Option (Interval α × Interval α × ℕ)) × Option (Interval α) × ℕ →
      Interval α →
      AVLMap (Interval α) (Option (Interval α × Interval α × ℕ)) × Option (Interval α) × ℕ :=
    fun acc I =>
      let tbl := acc.1
      let nextOpt := acc.2.1
      let cost := acc.2.2
      match nextOpt with
      | none =>
        let ins := tbl.insertWithCost I none
        (ins.1, some I, cost + ins.2 + 1)
      | some K_next =>
        if I.finish ≤ K_next.start then
          let lk := tbl.findWithCost K_next
          let val := match lk.1 with
            | some (some (Ka, Xa, st)) => some (Ka, Xa, st + 1)
            | _ => none
          let ins := tbl.insertWithCost I val
          (ins.1, some I, cost + lk.2 + ins.2 + 1)
        else
          let ins := tbl.insertWithCost I (some (K_next, I, 0))
          (ins.1, some I, cost + ins.2 + 1)
  have hinv : ∀ (rest : List (Interval α))
      (tbl : AVLMap (Interval α) (Option (Interval α × Interval α × ℕ)))
      (nextOpt : Option (Interval α)) (c0 : ℕ),
      rest.Pairwise (· > ·) →
      tbl.Valid →
      AVLMap.keys tbl ∪ rest.toFinset = A →
      (∀ x ∈ rest, ∀ k ∈ AVLMap.keys tbl, x < k) →
      (nextOpt = none ↔ AVLMap.keys tbl = ∅) →
      (∀ Kn, nextOpt = some Kn → Kn ∈ AVLMap.keys tbl ∧ ∀ k ∈ AVLMap.keys tbl, Kn ≤ k) →
      (∀ I ∈ AVLMap.keys tbl, ∃ v, (tbl.findWithCost I).1 = some v ∧ FirstOffSpec P I v) →
      let res := rest.foldl stepFn (tbl, nextOpt, c0)
      res.1.Valid ∧
      AVLMap.keys res.1 = A ∧
      (∀ I ∈ A, ∃ v, (res.1.findWithCost I).1 = some v ∧ FirstOffSpec P I v) ∧
      res.2.2 ≤ c0 + rest.length * (5 * L) := by
    intro rest
    induction rest with
    | nil =>
      intro tbl nextOpt c0 _ hv hpart _ _ _ hok
      have hkA : AVLMap.keys tbl = A := by simpa using hpart
      refine ⟨hv, hkA, fun I hIA => hok I (hkA ▸ hIA), by simp⟩
    | cons I tl ih =>
      intro tbl nextOpt c0 hpw hv hpart hgt hnn hns hok
      obtain ⟨hI_gt_tl, htl_pw⟩ := List.pairwise_cons.mp hpw
      have hIA : I ∈ A := by
        rw [← hpart, Finset.mem_union, List.mem_toFinset]
        exact Or.inr (List.mem_cons_self ..)
      have hsubA : AVLMap.keys tbl ⊆ A := by
        intro k hk; rw [← hpart]; exact Finset.mem_union_left _ hk
      have hcard_le : (AVLMap.keys tbl).card ≤ P.card :=
        (Finset.card_le_card hsubA).trans (Finset.card_le_card (activeSet_subset P))
      have hht_le : tbl.cachedHeight ≤ 2 * Nat.log 2 (P.card + 1) := by
        have h1 := hv.cachedHeight_le_two_mul_log
        have h2 := Nat.log_mono_right (b := 2)
          (show (AVLMap.keys tbl).card + 1 ≤ P.card + 1 by omega)
        omega
      have hgt_all : ∀ J ∈ A, I < J ↔ J ∈ AVLMap.keys tbl := by
        intro J hJA
        constructor
        · intro hlt
          rw [← hpart, Finset.mem_union, List.mem_toFinset, List.mem_cons] at hJA
          rcases hJA with hk | rfl | htl
          · exact hk
          · exact absurd hlt (lt_irrefl _)
          · exact absurd (lt_trans hlt (hI_gt_tl J htl)) (lt_irrefl _)
        · exact fun hk => hgt I (List.mem_cons_self ..) J hk
      have hfinish : ∀ (val : Option (Interval α × Interval α × ℕ)) (cadd : ℕ),
          cadd ≤ 5 * L → FirstOffSpec P I val →
          let ins := tbl.insertWithCost I val
          let r := tl.foldl stepFn (ins.1, some I, c0 + cadd)
          r.1.Valid ∧ AVLMap.keys r.1 = A ∧
          (∀ K ∈ A, ∃ v, (r.1.findWithCost K).1 = some v ∧ FirstOffSpec P K v) ∧
          r.2.2 ≤ c0 + (I :: tl).length * (5 * L) := by
        intro val cadd hcadd hspec
        obtain ⟨hv', hkeys', hfI, hfoth, _⟩ := tbl.insertWithCost_spec I val hv
        have hpart' : AVLMap.keys (tbl.insertWithCost I val).1 ∪ tl.toFinset = A := by
          rw [hkeys', ← hpart]; ext x; simp [Finset.mem_insert]
        have hgt' : ∀ x ∈ tl, ∀ k ∈ AVLMap.keys (tbl.insertWithCost I val).1, x < k := by
          intro x hx k hk
          rw [hkeys', Finset.mem_insert] at hk
          rcases hk with rfl | hk0
          · exact hI_gt_tl x hx
          · exact hgt x (List.mem_cons_of_mem I hx) k hk0
        have hnn' : some I = none ↔ AVLMap.keys (tbl.insertWithCost I val).1 = ∅ := by
          constructor
          · intro h; cases h
          · intro h0
            have : I ∈ AVLMap.keys (tbl.insertWithCost I val).1 := by rw [hkeys']; simp
            rw [h0] at this; exact False.elim (Finset.notMem_empty _ this)
        have hns' : ∀ Kn, some I = some Kn →
            Kn ∈ AVLMap.keys (tbl.insertWithCost I val).1 ∧
            ∀ k ∈ AVLMap.keys (tbl.insertWithCost I val).1, Kn ≤ k := by
          intro Kn heq; cases heq
          refine ⟨by rw [hkeys']; simp, fun k hk => ?_⟩
          rw [hkeys', Finset.mem_insert] at hk
          rcases hk with rfl | hk0
          · exact le_rfl
          · exact le_of_lt (hgt I (List.mem_cons_self ..) k hk0)
        have hok' : ∀ K ∈ AVLMap.keys (tbl.insertWithCost I val).1,
            ∃ v, ((tbl.insertWithCost I val).1.findWithCost K).1 = some v ∧ FirstOffSpec P K v := by
          intro K hK
          rw [hkeys', Finset.mem_insert] at hK
          by_cases hKI : K = I
          · subst hKI; exact ⟨val, hfI, hspec⟩
          · rw [hfoth K hKI]; exact hok K (hK.resolve_left hKI)
        obtain ⟨r1, r2, r3, r4⟩ := ih _ (some I) (c0 + cadd) htl_pw hv' hpart' hgt' hnn' hns' hok'
        refine ⟨r1, r2, r3, ?_⟩
        rw [List.length_cons, Nat.succ_mul]
        omega
      dsimp only
      rw [List.foldl_cons]
      cases nextOpt with
      | none =>
        have hstep_eq : stepFn (tbl, none, c0) I =
            ((tbl.insertWithCost I none).1, some I,
              c0 + ((tbl.insertWithCost I none).2 + 1)) := by
          simp only [stepFn]; exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
        rw [hstep_eq]
        have hemp : AVLMap.keys tbl = ∅ := hnn.mp rfl
        have hspec : FirstOffSpec P I none := by
          intro K hKA hIK
          rcases eq_or_lt_of_le hIK with rfl | hlt
          · exact greedyChain_mem_self_two A I
          · have hk := (hgt_all K hKA).mp hlt
            rw [hemp] at hk; exact False.elim (Finset.notMem_empty _ hk)
        have hins_c := (tbl.insertWithCost_spec I none hv).2.2.2.2
        exact hfinish none ((tbl.insertWithCost I none).2 + 1) (by omega) hspec
      | some K_next =>
        obtain ⟨hKn_k, hKn_min⟩ := hns K_next rfl
        have hKn_A : K_next ∈ A := hsubA hKn_k
        have hI_lt_Kn : I < K_next := (hgt_all K_next hKn_A).mpr hKn_k
        have hsucc : ∀ J ∈ A, I < J → K_next ≤ J := fun J hJA hlt =>
          hKn_min J ((hgt_all J hJA).mp hlt)
        by_cases hcomp : I.finish ≤ K_next.start
        · have hlc : leftmostCompatible A I = some K_next :=
            leftmostCompatible_eq_next_of_le hKn_A hsucc hcomp
          have hch_eq : greedyChain A I = I :: greedyChain A K_next := greedyChain_of_some hlc
          have hd_eq : greedyDepth A I = greedyDepth A K_next + 1 := greedyDepth_of_some hlc
          set lk := tbl.findWithCost K_next
          have hlk_c : lk.2 ≤ tbl.cachedHeight + 1 := (AVLMap.findWithCost_spec K_next hv).2.2
          obtain ⟨vKn, hlk_eq, hKn_spec⟩ := hok K_next hKn_k
          set val : Option (Interval α × Interval α × ℕ) :=
            match lk.1 with
            | some (some (Ka, Xa, st)) => some (Ka, Xa, st + 1)
            | _ => none
          have hstep_eq : stepFn (tbl, some K_next, c0) I =
              ((tbl.insertWithCost I val).1, some I,
                c0 + (lk.2 + (tbl.insertWithCost I val).2 + 1)) := by
            simp only [stepFn, hcomp, ↓reduceIte, lk, val]
            exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
          rw [hstep_eq]
          have hspec : FirstOffSpec P I val := by
            cases hvKn : vKn with
            | none =>
              have hval_n : val = none := by
                dsimp only [val]; rw [hlk_eq, hvKn]
              rw [hval_n]; rw [hvKn] at hKn_spec
              intro K hKA hIK
              rcases eq_or_lt_of_le hIK with rfl | hlt
              · exact greedyChain_mem_self_two A I
              · rw [hch_eq]
                exact List.mem_cons_of_mem I (hKn_spec K hKA (hsucc K hKA hlt))
            | some triple =>
              rcases triple with ⟨Ka, Xa, st⟩
              have hval_s : val = some (Ka, Xa, st + 1) := by
                dsimp only [val]; rw [hlk_eq, hvKn]
              rw [hval_s]; rw [hvKn] at hKn_spec
              obtain ⟨hKaA, hKnKa, hKa_not, hXa_ch, hXaKa, hov, hall, hst⟩ := hKn_spec
              have hXa_le_d : greedyDepth A Xa ≤ greedyDepth A K_next := by
                have hle := greedyChain_mem_le_self_two hXa_ch
                rcases eq_or_lt_of_le hle with rfl | hlt
                · exact le_rfl
                · exact le_of_lt ((greedyChain_lt_iff_depth_gt
                    (greedyChain_mem_self_two A K_next) hXa_ch).mp hlt)
              refine ⟨hKaA, lt_trans hI_lt_Kn hKnKa, ?_, ?_, hXaKa, hov, ?_, ?_⟩
              · rw [hch_eq, List.mem_cons]
                rintro (rfl | hmem)
                · exact lt_asymm hI_lt_Kn hKnKa
                · exact hKa_not hmem
              · rw [hch_eq]; exact List.mem_cons_of_mem I hXa_ch
              · intro J hJA hIJ hJKa
                rcases eq_or_lt_of_le hIJ with rfl | hIltJ
                · exact ⟨greedyChain_mem_self_two A I,
                    le_of_lt (lt_of_lt_of_le hI_lt_Kn (greedyChain_mem_le_self_two hXa_ch))⟩
                · obtain ⟨hJch, hJle⟩ := hall J hJA (hsucc J hJA hIltJ) hJKa
                  exact ⟨by rw [hch_eq]; exact List.mem_cons_of_mem I hJch, hJle⟩
              · change st + 1 = greedyDepth A I - greedyDepth A Xa
                change st = greedyDepth A K_next - greedyDepth A Xa at hst
                rw [hd_eq, hst]; omega
          have hins_c := (tbl.insertWithCost_spec I val hv).2.2.2.2
          exact hfinish val (lk.2 + (tbl.insertWithCost I val).2 + 1) (by omega) hspec
        · have hov : K_next.start < I.finish := lt_of_not_ge hcomp
          have hstep_eq : stepFn (tbl, some K_next, c0) I =
              ((tbl.insertWithCost I (some (K_next, I, 0))).1, some I,
                c0 + ((tbl.insertWithCost I (some (K_next, I, 0))).2 + 1)) := by
            simp only [stepFn, hcomp, ↓reduceIte]
            exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
          rw [hstep_eq]
          have hspec : FirstOffSpec P I (some (K_next, I, 0)) := by
            refine ⟨hKn_A, hI_lt_Kn, ?_, greedyChain_mem_self_two A I, hI_lt_Kn, hov, ?_, by omega⟩
            · intro hmem
              cases hlc : leftmostCompatible A I with
              | none =>
                rw [greedyChain_of_none hlc, List.mem_singleton] at hmem
                exact ne_of_lt hI_lt_Kn hmem.symm
              | some Y =>
                rw [greedyChain_of_some hlc, List.mem_cons] at hmem
                rcases hmem with heq | htail
                · exact ne_of_lt hI_lt_Kn heq.symm
                · have hIY : I.finish ≤ Y.start := (leftmostCompatible_eq_some_iff.mp hlc).2.1
                  have hYleK : Y ≤ K_next := greedyChain_mem_le_self_two htail
                  have hY_A : Y ∈ A := (leftmostCompatible_eq_some_iff.mp hlc).1
                  have hYs : Y.start ≤ K_next.start := by
                    rcases eq_or_lt_of_le hYleK with rfl | hlt
                    · exact le_rfl
                    · exact le_of_lt ((activeSet_order_equiv hY_A hKn_A).1.mp hlt)
                  exact not_le_of_gt hov (le_trans hIY hYs)
            · intro J hJA hIJ hJKn
              rcases eq_or_lt_of_le hIJ with rfl | hIltJ
              · exact ⟨greedyChain_mem_self_two A I, le_rfl⟩
              · exact absurd (hsucc J hJA hIltJ) (not_le_of_gt hJKn)
          have hins_c := (tbl.insertWithCost_spec I (some (K_next, I, 0)) hv).2.2.2.2
          exact hfinish (some (K_next, I, 0))
            ((tbl.insertWithCost I (some (K_next, I, 0))).2 + 1) (by omega) hspec
  obtain ⟨r1, r2, r3, r4⟩ := hinv activeRev .nil none 1 hpw_rev AVLMap.valid_nil
    (by ext x; simp [AVLMap.keys_nil, activeRev])
    (fun _ _ _ hk => by simp [AVLMap.keys_nil] at hk)
    (by simp [AVLMap.keys_nil])
    (fun _ h => by cases h)
    (fun _ hk => by simp [AVLMap.keys_nil] at hk)
  refine ⟨r1, r2, r3, ?_⟩
  have hlen : activeRev.length ≤ P.card := by
    rw [List.length_reverse, Finset.length_sort]
    exact Finset.card_le_card (activeSet_subset P)
  have hL2 : 2 ≤ L := by omega
  change (activeRev.foldl stepFn (.nil, none, 1)).2.2 ≤ 6 * (P.card + 1) * L
  have hm := Nat.mul_le_mul_right (5 * L) hlen
  nlinarith only [r4, hm, hL2]

end FirstOffDP

/-! ### `TwoPartBase` Structure & Form-(a) Evaluation -/

section TwoPartBaseSec

/-- Static auxiliary structures per part `P` for the 2-machine algorithm (`main.tex:1027-1055`). -/
structure TwoPartBase (α : Type) [LinearOrder α] where
  /-- 2D orthogonal range tree over all intervals in `P`. -/
  t2 : RangeTree2D α α (Interval α)
  /-- 1D range-minimum tree over `P` keyed by start endpoint. -/
  t1 : RangeMinTree α (Interval α)
  /-- 2D orthogonal range tree over the inactive intervals `P \ activeSet P`. -/
  t2Inact : RangeTree2D α α (Interval α)
  /-- Euler-tour representation of the greedy tree on `activeSet P`. -/
  ett : GreedyETT α
  /-- Precomputed first-off-chain transition lookup for Form-A states. -/
  firstOff : AVLMap (Interval α) (Option (Interval α × Interval α × ℕ))
  /-- Map from each interval in `P` to its immediately preceding active interval. -/
  prevAct : AVLMap (Interval α) (Interval α)
  /-- Active intervals of `P` in descending finish-time order. -/
  activeRev : List (Interval α)
  /-- Inactive intervals of `P` in descending finish-time order. -/
  inactRev : List (Interval α)

variable {α : Type} [LinearOrder α]

/-- Representation invariant for `TwoPartBase` on a part `P` with distinct endpoints. -/
@[expose] def TwoPartBase.Rep (P : Finset (Interval α)) (b : TwoPartBase α) : Prop :=
  b.t2 = (buildPartNextTreeWithCost P).1 ∧
  b.t1 = (buildPartStartTreeWithCost P).1 ∧
  b.t2Inact = (buildPartNextTreeWithCost (P \ activeSet P)).1 ∧
  b.ett.Rep (activeSet P) ∧
  b.ett.tour.nextId = 2 * (activeSet P).card ∧
  b.firstOff.Valid ∧
  AVLMap.keys b.firstOff = activeSet P ∧
  (∀ I ∈ activeSet P, ∃ v, (b.firstOff.findWithCost I).1 = some v ∧ FirstOffSpec P I v) ∧
  b.prevAct.Valid ∧
  AVLMap.keys b.prevAct ⊆ P ∧
  (∀ I ∈ P, ∀ la, (b.prevAct.findWithCost I).1 = some la ↔
    la ∈ activeSet P ∧ la < I ∧ ∀ J ∈ activeSet P, J < I → J ≤ la) ∧
  (∀ I ∈ P, I ∉ activeSet P → ∃ la, (b.prevAct.findWithCost I).1 = some la) ∧
  b.activeRev = ((activeSet P).sort (· ≤ ·)).reverse ∧
  b.inactRev = ((P \ activeSet P).sort (· ≤ ·)).reverse

/-- Build `TwoPartBase` for part `P` in `O(|P| log² |P|)` visits. -/
@[expose] def TwoPartBase.buildWithCost (P : Finset (Interval α)) : TwoPartBase α × ℕ :=
  let r2 := buildPartNextTreeWithCost P
  let r1 := buildPartStartTreeWithCost P
  let rIn := buildPartNextTreeWithCost (P \ activeSet P)
  let rSp := splitActivePartWithCost P
  let actList := rSp.1.activeRev.reverse
  let rEtt := ettInsertListWithCost actList GreedyETT.empty
  let rFo := buildFirstOffWithCost rSp.1.activeRev
  (⟨r2.1, r1.1, rIn.1, rEtt.1, rFo.1, rSp.1.prevAct, rSp.1.activeRev, rSp.1.inactRev⟩,
    r2.2 + r1.2 + rIn.2 + rSp.2 + rEtt.2 + rFo.2 + P.card + 1)

theorem TwoPartBase.buildWithCost_spec {P : Finset (Interval α)} (hd : DistinctEndpoints P) :
    let res := TwoPartBase.buildWithCost P
    res.1.Rep P ∧
    res.2 ≤ 3500 * (P.card + 1) * (Nat.log 2 (2 * P.card + 4) + 5) ^ 2 := by
  set A := activeSet P
  have h2 := partNextTree_spec hd
  have h1 := partStartTree_spec P
  have hd_in : DistinctEndpoints (P \ A) := hd.subset Finset.sdiff_subset
  have hIn := partNextTree_spec hd_in
  obtain ⟨hsp_a, hsp_i, hsp_v, hsp_k, hsp_f, hsp_ex, hsp_c⟩ := splitActivePartWithCost_spec hd
  have hact_rev_eq : (splitActivePartWithCost P).1.activeRev.reverse = A.sort (· ≤ ·) := by
    rw [hsp_a, List.reverse_reverse]
  have hfo := buildFirstOffWithCost_spec (P := P)
  have hfo_rw : buildFirstOffWithCost (splitActivePartWithCost P).1.activeRev =
      buildFirstOffWithCost (A.sort (· ≤ ·)).reverse := by
    rw [hsp_a]
  have hett_spec := ettInsertListWithCost_spec (A.sort (· ≤ ·))
    GreedyETT.rep_empty (Finset.sort_nodup A (· ≤ ·))
    (fun _ _ => Finset.notMem_empty _)
    (by
      have hu : (∅ : Finset (Interval α)) ∪ (A.sort (· ≤ ·)).toFinset = A := by
        ext x; simp
      rw [hu]; exact activeSet_idempotent P)
  have huA : (∅ : Finset (Interval α)) ∪ (A.sort (· ≤ ·)).toFinset = A := by
    ext x; simp
  rw [huA, Finset.length_sort] at hett_spec
  have hett_rw : ettInsertListWithCost
      (splitActivePartWithCost P).1.activeRev.reverse GreedyETT.empty =
      ettInsertListWithCost (A.sort (· ≤ ·)) GreedyETT.empty := by
    rw [hact_rev_eq]
  have hcardA : A.card ≤ P.card := Finset.card_le_card (activeSet_subset P)
  have hcardIn : (P \ A).card ≤ P.card := Finset.card_le_card Finset.sdiff_subset
  have hnid0 : (GreedyETT.empty : GreedyETT α).tour.nextId = 0 := rfl
  refine ⟨?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, hsp_v, hsp_k, hsp_f, hsp_ex, hsp_a, hsp_i⟩
    · dsimp only [TwoPartBase.buildWithCost]; rw [hett_rw]; exact hett_spec.1
    · dsimp only [TwoPartBase.buildWithCost]; rw [hett_rw]; rw [hett_spec.2.1, hnid0]
      change 0 + 2 * A.card = 2 * A.card; omega
    · dsimp only [TwoPartBase.buildWithCost]; rw [hfo_rw]; exact hfo.1
    · dsimp only [TwoPartBase.buildWithCost]; rw [hfo_rw]; exact hfo.2.1
    · dsimp only [TwoPartBase.buildWithCost]; rw [hfo_rw]; exact hfo.2.2.1
  · dsimp only [TwoPartBase.buildWithCost]
    rw [hett_rw, hfo_rw]
    set L := Nat.log 2 (2 * P.card + 4) + 5
    have hL : 5 ≤ L := by omega
    have hLsq : L ≤ L ^ 2 := by nlinarith only [hL]
    have hlogP : Nat.log 2 (P.card + 1) ≤ Nat.log 2 (2 * P.card + 4) :=
      Nat.log_mono_right (by omega)
    have hlogIn : Nat.log 2 ((P \ A).card + 1) ≤ Nat.log 2 (2 * P.card + 4) :=
      Nat.log_mono_right (by omega)
    have hlogA : Nat.log 2 (0 + 2 * A.card + 4) ≤ Nat.log 2 (2 * P.card + 4) :=
      Nat.log_mono_right (by omega)
    have hc2 : (buildPartNextTreeWithCost P).2 ≤ 20 * (P.card + 1) * L ^ 2 :=
      h2.2.2.2.2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
    have hc1 : (buildPartStartTreeWithCost P).2 ≤ 10 * (P.card + 1) * L ^ 2 :=
      h1.2.2.2.trans (Nat.mul_le_mul_left _ (le_trans (by omega) hLsq))
    have hcIn : (buildPartNextTreeWithCost (P \ A)).2 ≤ 20 * (P.card + 1) * L ^ 2 := by
      have ha : 20 * ((P \ A).card + 1) ≤ 20 * (P.card + 1) := by omega
      have hb : (Nat.log 2 ((P \ A).card + 1) + 4) ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left (by omega) 2
      exact hIn.2.2.2.2.trans (Nat.mul_le_mul ha hb)
    have hcSp : (splitActivePartWithCost P).2 ≤ 5 * (P.card + 1) * L ^ 2 :=
      hsp_c.trans (Nat.mul_le_mul_left _ (le_trans (by omega) hLsq))
    have hcFo : (buildFirstOffWithCost (A.sort (· ≤ ·)).reverse).2 ≤ 6 * (P.card + 1) * L ^ 2 :=
      hfo.2.2.2.trans (Nat.mul_le_mul_left _ (le_trans (by omega) hLsq))
    have hcEtt : (ettInsertListWithCost (A.sort (· ≤ ·)) GreedyETT.empty).2 ≤
        3000 * (P.card + 1) * L ^ 2 := by
      have h0 := hett_spec.2.2
      rw [hnid0] at h0
      have hb : (Nat.log 2 (0 + 2 * A.card + 4) + 1) ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hm := Nat.mul_le_mul hcardA (Nat.mul_le_mul_left 3000 hb)
      have h3 : A.card * (3000 * (Nat.log 2 (0 + 2 * A.card + 4) + 1) ^ 2) ≤
          3000 * (P.card + 1) * L ^ 2 := by
        calc A.card * (3000 * (Nat.log 2 (0 + 2 * A.card + 4) + 1) ^ 2)
            ≤ P.card * (3000 * L ^ 2) := hm
          _ = 3000 * P.card * L ^ 2 := by ring
          _ ≤ 3000 * (P.card + 1) * L ^ 2 := Nat.mul_le_mul_right _ (by omega)
      exact h0.trans h3
    have hP_le : P.card + 1 ≤ (P.card + 1) * L ^ 2 := by
      have h1L : 1 ≤ L ^ 2 := by nlinarith only [hL]
      exact Nat.le_mul_of_pos_right (P.card + 1) (by omega)
    nlinarith only [hc2, hc1, hcIn, hcSp, hcFo, hcEtt, hP_le]

/-- Helper: querying `t2Inact` at `(u, I.finish)` returns the earliest inactive interval `K ∈ P \ A`
with `I < K` and `u ≤ K.start` (`O(log² |P|)` visits). -/
theorem inactNextTree_query_spec {P : Finset (Interval α)} (hd : DistinctEndpoints P)
    (u : α) {I : Interval α} (hIP : I ∈ P) :
    let t2In := (buildPartNextTreeWithCost (P \ activeSet P)).1
    let q := RangeTree2D.quadrantMinGeGt u I.finish t2In
    q.1 = (((P \ activeSet P).filter (fun K => I < K)).sort (· ≤ ·) |>.filter
      (fun K => decide (u ≤ K.start))).head? ∧
    q.2 ≤ (Nat.log 2 (P.card + 1) + 5) ^ 2 := by
  set Q := P \ activeSet P
  have hdQ : DistinctEndpoints Q := hd.subset Finset.sdiff_subset
  set ss := (Q.image StartOrd.mk).sort (· ≤ ·)
  set pts := ss.map fun s => (s.val.start, s.val.finish, s.val)
  have hQcard : Q.card ≤ P.card := Finset.card_le_card Finset.sdiff_subset
  have hlen_pts : pts.length = Q.card := by
    rw [List.length_map, Finset.length_sort,
      Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
  have hpw_pts : pts.Pairwise (fun a b => a.1 < b.1) := by
    rw [List.pairwise_map]
    have h1 := Finset.pairwise_sort (Q.image StartOrd.mk) (· ≤ ·)
    have hnd := Finset.sort_nodup (Q.image StartOrd.mk) (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      have hle := List.pairwise_iff_getElem.mp h1 i j hi hj hij
      have hne : ss[i] ≠ ss[j] := fun heq =>
        absurd (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)) (ne_of_lt hij)
      have hlt : ss[i] < ss[j] := lt_of_le_of_ne hle hne
      have him : ss[i].val ∈ Q := by
        have hm := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
        rw [Finset.mem_image] at hm; obtain ⟨K, hKQ, hKeq⟩ := hm; rw [← hKeq]; exact hKQ
      have hjm : ss[j].val ∈ Q := by
        have hm := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)
        rw [Finset.mem_image] at hm; obtain ⟨K, hKQ, hKeq⟩ := hm; rw [← hKeq]; exact hKQ
      rcases hlt with hslt | ⟨hseq, _⟩
      · exact hslt
      · exact absurd (by cases ss[i]; cases ss[j]; simp_all [hdQ.1 _ him _ hjm hseq]) hne
  have hbuilt := RangeTree2D.build_spec pts hpw_pts
  have hh_bd := RangeTree2D.height_build_le pts
  obtain ⟨hq1, hq2⟩ := RangeTree2D.quadrantMinGeGt_spec u I.finish hbuilt.1
  have hq_eq : (buildPartNextTreeWithCost Q).1 = RangeTree2D.build pts := rfl
  dsimp only
  rw [hq_eq]
  refine ⟨?_, ?_⟩
  · rw [hq1, hbuilt.2.1]
    have hlist_min : ∀ (L : List (Interval α)) (p : Interval α → Bool), L.Pairwise (· ≤ ·) →
        listOptMin ((L.filter p).map some) = (L.filter p).head? := by
      intro L p hsort
      have hp := hsort.filter p
      cases hf : L.filter p with
      | nil => rfl
      | cons a tl =>
        rw [hf] at hp
        obtain ⟨ha, _⟩ := List.pairwise_cons.mp hp
        simp only [List.map_cons, List.head?_cons]
        have hfold : ∀ (ts : List (Interval α)), (∀ x ∈ ts, a ≤ x) →
            listOptMin (some a :: ts.map some) = some a := by
          intro ts
          induction ts with
          | nil => intro _; rfl
          | cons b bs ihb =>
            intro hts
            simp only [List.map_cons, listOptMin_cons]
            have hab : a ≤ b := hts b (List.mem_cons_self ..)
            have hih := ihb (fun x hx => hts x (List.mem_cons_of_mem b hx))
            rw [listOptMin_cons] at hih
            rw [← optMin_assoc, show optMin (some a) (some b) = some a from by
              simp [optMin_some_some, min_eq_left hab]]
            exact hih
        exact hfold tl ha
    rw [← hlist_min _ _ (Finset.pairwise_sort _ (· ≤ ·))]
    have hperm_opt : ∀ {a b : List (Option (Interval α))},
        a.Perm b → listOptMin a = listOptMin b := by
      intro a b hp
      induction hp with
      | nil => rfl
      | cons x _ ih => simp only [listOptMin_cons, ih]
      | swap x y l =>
        simp only [listOptMin_cons]; rw [← optMin_assoc, optMin_comm y x, optMin_assoc]
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    apply hperm_opt
    have hnd_ss : ss.Nodup := Finset.sort_nodup _ _
    have hnd1 : ((pts.filter (fun p => decide (u ≤ p.1 ∧ I.finish < p.2.1))).map
        (fun p => some p.2.2)).Nodup := by
      have hmap_eq : (pts.filter (fun p => decide (u ≤ p.1 ∧ I.finish < p.2.1))).map
          (fun p => some p.2.2) =
        (ss.filter (fun s => decide (u ≤ s.val.start ∧ I.finish < s.val.finish))).map
          (fun s => some s.val) := by
        simp [pts, List.filter_map, List.map_map, Function.comp_def]
      rw [hmap_eq]
      exact (hnd_ss.filter _).map fun a b h => by
        cases a; cases b; simp only [Option.some.injEq] at h; subst h; rfl
    have hnd2 : ((((Q.filter (fun K => I < K)).sort (· ≤ ·)).filter
        (fun K => decide (u ≤ K.start))).map some).Nodup :=
      ((Finset.sort_nodup _ _).filter _).map (fun _ _ h => Option.some.inj h)
    refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x => ?_
    simp only [pts, ss, List.mem_map, List.mem_filter, Finset.mem_sort, Finset.mem_filter,
      Finset.mem_image, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨⟨s, ⟨K, hKQ, rfl⟩, rfl⟩, huK, hfK⟩, rfl⟩
      exact ⟨K, ⟨⟨hKQ, (hd.lt_iff_finish_lt hIP (Finset.sdiff_subset hKQ)).mpr hfK⟩, huK⟩, rfl⟩
    · rintro ⟨K, ⟨⟨hKQ, hlt⟩, huK⟩, rfl⟩
      exact ⟨(K.start, K.finish, K),
        ⟨⟨StartOrd.mk K, ⟨K, hKQ, rfl⟩, rfl⟩, huK,
          (hd.lt_iff_finish_lt hIP (Finset.sdiff_subset hKQ)).mp hlt⟩, rfl⟩
  · rw [hbuilt.2.1] at hq2
    have hlog : Nat.log 2 pts.length ≤ Nat.log 2 (P.card + 1) :=
      Nat.log_mono_right (by omega)
    have h1 : (RangeTree2D.build pts).height + 1 ≤ Nat.log 2 (P.card + 1) + 5 := by omega
    have h2 : Nat.log 2 pts.length + 5 ≤ Nat.log 2 (P.card + 1) + 5 := by omega
    have hm := Nat.mul_le_mul h1 h2
    nlinarith only [hq2, hm]

end TwoPartBaseSec

end Papers.arxiv_2203_14310
