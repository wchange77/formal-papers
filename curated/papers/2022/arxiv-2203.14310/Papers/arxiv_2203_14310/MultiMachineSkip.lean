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

public import Papers.arxiv_2203_14310.GreedyTreeETT
public import Papers.arxiv_2203_14310.MultiMachineCombinatorics
public import Papers.arxiv_2203_14310.RangeMinTree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Machine Greedy-Tree LCA & Skip Algorithm (`prop:greedy_tree_skip`, §3)

This module implements `O(log² nextId)` lowest common ancestor queries (`GreedyETT.lcaWithCost`),
`O(log² nextId)` direct ancestor skip (`GreedyETT.skipChainToAncWithCost`), `O(log³ nextId)`
binary-search skip (`GreedyETT.skipChainWithCost`), and the `O(m² log² nextId + m log³ nextId)`
algorithm `greedyTreeSkipWithCost` proving `prop:greedy_tree_skip` (`main.tex:946-953`).

## Main definitions

- `greedyLca`, `GreedyETT.lcaWithCost`, `GreedyETT.skipBinSearchWithCost`,
  `GreedyETT.skipChainWithCost`, `GreedyETT.skipChainToAncWithCost`,
  `GreedyETT.earliestCommonAncWithCost`, `greedyTreeSkipWithCost`.

## Main results

- `greedyFullTour_lca_minPref`, `GreedyETT.lcaWithCost_spec`,
  `GreedyETT.skipChainWithCost_spec`, `GreedyETT.skipChainToAncWithCost_spec`,
  `GreedyETT.earliestCommonAncWithCost_spec`, `prop_greedy_tree_skip`.
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

section GreedyLca

variable {α : Type} [LinearOrder α]

/-- Lowest common ancestor `LCA(I, J)` in the greedy forest of `A`, or `none` if `I` and `J` lie
in disjoint greedy trees. -/
@[expose] noncomputable def greedyLca (A : Finset (Interval α)) (I J : Interval α) :
    Option (Interval α) := by
  classical
  let common := A.filter (fun K => K ∈ greedyChain A I ∧ K ∈ greedyChain A J)
  exact if h : common.Nonempty then some (common.min' h) else none

theorem greedyLca_comm (A : Finset (Interval α)) (I J : Interval α) :
    greedyLca A I J = greedyLca A J I := by
  classical
  unfold greedyLca
  have hfeq : A.filter (fun K => K ∈ greedyChain A I ∧ K ∈ greedyChain A J) =
      A.filter (fun K => K ∈ greedyChain A J ∧ K ∈ greedyChain A I) := by
    ext K; simp only [Finset.mem_filter]; tauto
  simp only [hfeq]

private theorem greedyChain_mem_self' (A : Finset (Interval α)) (I : Interval α) :
    I ∈ greedyChain A I := by
  cases h : greedyChain A I with
  | nil => have := greedyChain_head? A I; rw [h] at this; cases this
  | cons hd tl =>
    have hhd : hd = I := Option.some.inj (by rw [← greedyChain_head? A I, h]; rfl)
    rw [hhd]; exact List.mem_cons_self ..

private theorem greedyChain_pairwise_lt' (A : Finset (Interval α)) (I : Interval α) :
    (greedyChain A I).Pairwise (· < ·) :=
  (greedyChain_pairwise_compatible A I).imp fun h => Or.inl (lt_of_le_of_lt h (Interval.lt _))

private theorem greedyChain_mem_le_self' {A : Finset (Interval α)} {I K : Interval α}
    (hK : K ∈ greedyChain A I) : I ≤ K := by
  cases h : greedyChain A I with
  | nil => rw [h] at hK; cases hK
  | cons hd tl =>
    have hhd : hd = I := Option.some.inj (by rw [← greedyChain_head? A I, h]; rfl)
    subst hhd; rw [h] at hK
    rcases List.mem_cons.mp hK with rfl | htl
    · exact le_rfl
    · have hpw := greedyChain_pairwise_lt' A hd
      rw [h] at hpw
      exact le_of_lt ((List.pairwise_cons.mp hpw).1 K htl)

private theorem greedyChain_mem_next' {A : Finset (Interval α)} {I X Y : Interval α}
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
      · rw [h] at hlc; cases hlc
        exact List.mem_cons_of_mem _ (greedyChain_mem_self' A Y)
      · have hlt : (A.filter (fun M => J.finish < M.finish)).card < n := by
          rw [← hn]
          have hf := leftmostCompatible_finish_lt h
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
          · intro M hM; rw [Finset.mem_filter] at hM ⊢; exact ⟨hM.1, lt_trans hf hM.2⟩
          · exact ⟨J, Finset.mem_filter.mpr ⟨leftmostCompatible_mem h, hf⟩, by simp⟩
        exact List.mem_cons_of_mem _ (ih _ hlt htl rfl)

private theorem greedyChain_suffix_of_mem {A : Finset (Interval α)} {I X Y : Interval α}
    (hX : X ∈ greedyChain A I) (hY : Y ∈ greedyChain A I) (hXY : X ≤ Y) :
    Y ∈ greedyChain A X := by
  induction hn : (A.filter (fun K => I.finish < K.finish)).card using Nat.strongRecOn
    generalizing I with
  | ind n ih =>
    cases h : leftmostCompatible A I with
    | none =>
      rw [greedyChain_of_none h, List.mem_singleton] at hX hY
      rw [hX, hY]; exact greedyChain_mem_self' A I
    | some J =>
      rw [greedyChain_of_some h] at hX hY
      rcases List.mem_cons.mp hX with rfl | hXtl
      · rcases List.mem_cons.mp hY with rfl | hYtl
        · exact greedyChain_mem_self' A _
        · rw [greedyChain_of_some h]; exact List.mem_cons_of_mem _ hYtl
      · rcases List.mem_cons.mp hY with rfl | hYtl
        · have hle : J ≤ X := greedyChain_mem_le_self' hXtl
          have hlt := leftmostCompatible_lt h
          exact absurd (lt_of_lt_of_le hlt hle) (not_lt_of_ge hXY)
        · have hlt : (A.filter (fun M => J.finish < M.finish)).card < n := by
            rw [← hn]
            have hf := leftmostCompatible_finish_lt h
            refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
            · intro M hM; rw [Finset.mem_filter] at hM ⊢; exact ⟨hM.1, lt_trans hf hM.2⟩
            · exact ⟨J, Finset.mem_filter.mpr ⟨leftmostCompatible_mem h, hf⟩, by simp⟩
          exact ih _ hlt hXtl hYtl rfl

theorem greedyChain_lt_iff_depth_gt {A : Finset (Interval α)} {I X Y : Interval α}
    (hX : X ∈ greedyChain A I) (hY : Y ∈ greedyChain A I) :
    X < Y ↔ greedyDepth A Y < greedyDepth A X := by
  have hfwd : ∀ {U V : Interval α}, U ∈ greedyChain A I → V ∈ greedyChain A I → U < V →
      greedyDepth A V < greedyDepth A U := by
    intro U V hU hV hUV
    have hVch : V ∈ greedyChain A U := greedyChain_suffix_of_mem hU hV (le_of_lt hUV)
    cases hlc : leftmostCompatible A U with
    | none =>
      rw [greedyChain_of_none hlc, List.mem_singleton] at hVch
      exact absurd hVch.symm (ne_of_lt hUV)
    | some W =>
      rw [greedyChain_of_some hlc, List.mem_cons] at hVch
      rcases hVch with rfl | hVtl
      · exact absurd rfl (ne_of_lt hUV)
      · rw [greedyDepth_of_some hlc]
        have hle := greedyDepth_le_of_mem_greedyChain hVtl
        omega
  constructor
  · exact hfwd hX hY
  · intro hgt
    rcases lt_trichotomy X Y with h | rfl | h
    · exact h
    · omega
    · have := hfwd hY hX h; omega

theorem greedyLca_self {A : Finset (Interval α)} {I : Interval α} (hIA : I ∈ A) :
    greedyLca A I I = some I := by
  classical
  unfold greedyLca
  set common := A.filter (fun K => K ∈ greedyChain A I ∧ K ∈ greedyChain A I)
  have hI : I ∈ common := Finset.mem_filter.mpr ⟨hIA, greedyChain_mem_self' A I,
    greedyChain_mem_self' A I⟩
  have hne : common.Nonempty := ⟨I, hI⟩
  simp only [hne, ↓reduceDIte, Option.some.injEq]
  apply le_antisymm (Finset.min'_le common I hI)
  have hm := Finset.mem_filter.mp (Finset.min'_mem common hne)
  exact greedyChain_mem_le_self' hm.2.1

theorem greedyLca_eq_none_iff {A : Finset (Interval α)} {I J : Interval α} :
    greedyLca A I J = none ↔
      ∀ K ∈ A, ¬ (K ∈ greedyChain A I ∧ K ∈ greedyChain A J) := by
  classical
  unfold greedyLca
  dsimp only
  split_ifs with hne
  · constructor
    · intro h; cases h
    · intro hall
      obtain ⟨K, hK⟩ := hne
      rw [Finset.mem_filter] at hK
      exact absurd hK.2 (hall K hK.1)
  · exact ⟨fun _ K hKA hboth => hne ⟨K, Finset.mem_filter.mpr ⟨hKA, hboth⟩⟩, fun _ => rfl⟩

theorem greedyLca_eq_some_iff {A : Finset (Interval α)} {I J L : Interval α} :
    greedyLca A I J = some L ↔
      L ∈ A ∧ L ∈ greedyChain A I ∧ L ∈ greedyChain A J ∧
      ∀ K ∈ A, K ∈ greedyChain A I → K ∈ greedyChain A J → L ≤ K := by
  classical
  unfold greedyLca
  dsimp only
  set common := A.filter (fun K => K ∈ greedyChain A I ∧ K ∈ greedyChain A J)
  constructor
  · intro h
    split_ifs at h with hne
    · simp only [Option.some.injEq] at h
      have hm := Finset.min'_mem common hne
      rw [h, Finset.mem_filter] at hm
      exact ⟨hm.1, hm.2.1, hm.2.2, fun K hKA h1 h2 =>
        h ▸ Finset.min'_le common K (Finset.mem_filter.mpr ⟨hKA, h1, h2⟩)⟩
  · rintro ⟨hLA, hL1, hL2, hmin⟩
    have hL : L ∈ common := Finset.mem_filter.mpr ⟨hLA, hL1, hL2⟩
    have hne : common.Nonempty := ⟨L, hL⟩
    simp only [hne, ↓reduceDIte, Option.some.injEq]
    apply le_antisymm
    · exact Finset.min'_le common L hL
    · have hm := Finset.mem_filter.mp (Finset.min'_mem common hne)
      exact hmin _ hm.1 hm.2.1 hm.2.2

/-- Helper: every prefix of `greedyFullTour A` has nonnegative `ettDelta` sum. -/
theorem greedyFullTour_prefSum_nonneg (A : Finset (Interval α)) (k : ℕ) :
    0 ≤ (((greedyFullTour A).take k).map ettDelta).sum := by
  have hgen : ∀ (l : List (Interval α)) (k : ℕ),
      0 ≤ (((l.flatMap (greedySubtreeTour A)).take k).map ettDelta).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro k
      rw [List.flatMap_cons, List.take_append, List.map_append, List.sum_append]
      have hsub_bal := greedySubtreeTour_balanced A x
      by_cases hk : k ≤ (greedySubtreeTour A x).length
      · have h0 : k - (greedySubtreeTour A x).length = 0 := by omega
        rw [h0, List.take_zero, List.map_nil, List.sum_nil, add_zero]
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp
        · rcases eq_or_lt_of_le hk with rfl | hlt
          · rw [List.take_length, hsub_bal.1]
          · exact le_of_lt (hsub_bal.2.1 k hpos hlt)
      · rw [List.take_of_length_le (le_of_not_ge hk), hsub_bal.1, zero_add]
        exact ih _
  exact hgen (greedyRoots A) k

/-- Helper: prefix sum at `pre + 1` where `(greedyFullTour A)[pre]? = some (.enter I)` equals
`greedyDepth A I`. -/
private theorem greedyFullTour_take_succ_enter {A : Finset (Interval α)} {I : Interval α}
    (hIA : I ∈ A) {pre : ℕ} (hpre : (greedyFullTour A)[pre]? = some (.enter I)) :
    (((greedyFullTour A).take (pre + 1)).map ettDelta).sum = (greedyDepth A I : ℤ) := by
  have hpre_lt : pre < (greedyFullTour A).length := by
    by_contra h; rw [List.getElem?_eq_none (le_of_not_gt h)] at hpre; cases hpre
  have hget : (greedyFullTour A)[pre]'hpre_lt = EttToken.enter I :=
    Option.some.inj (by rw [← List.getElem?_eq_getElem hpre_lt]; exact hpre)
  have hpost_mem : EttToken.exit I ∈ greedyFullTour A :=
    (mem_greedyFullTour_iff (A := A) _).mpr ⟨I, hIA, Or.inr rfl⟩
  obtain ⟨post, hpost_lt, hpost_eq⟩ := List.getElem_of_mem hpost_mem
  have hpost : (greedyFullTour A)[post]? = some (.exit I) := by
    rw [List.getElem?_eq_getElem hpost_lt, hpost_eq]
  have hsum := (greedyFullTour_enter_exit_spec hIA hpre hpost).1
  rw [List.take_succ_eq_append_getElem hpre_lt, hget, List.map_append, List.map_singleton,
    List.sum_append, List.sum_singleton, ettDelta_enter, hsum]
  omega

/-- Helper: prefix sum at `post + 1` where `(greedyFullTour A)[post]? = some (.exit U)` equals
`greedyDepth A U - 1`. -/
private theorem greedyFullTour_take_succ_exit {A : Finset (Interval α)} {U : Interval α}
    (hUA : U ∈ A) {pre post : ℕ}
    (hpre : (greedyFullTour A)[pre]? = some (.enter U))
    (hpost : (greedyFullTour A)[post]? = some (.exit U)) :
    (((greedyFullTour A).take (post + 1)).map ettDelta).sum = (greedyDepth A U : ℤ) - 1 := by
  obtain ⟨hsum, hlt, hslice⟩ := greedyFullTour_enter_exit_spec hUA hpre hpost
  have hsplit : (greedyFullTour A).take (post + 1) =
      (greedyFullTour A).take pre ++ ((greedyFullTour A).take (post + 1)).drop pre := by
    conv_lhs => rw [← List.take_append_drop pre ((greedyFullTour A).take (post + 1))]
    rw [List.take_take, Nat.min_eq_left (by omega)]
  rw [hsplit, hslice, List.map_append, List.sum_append, hsum,
    (greedySubtreeTour_balanced A U).1, add_zero]

/-- **Euler-tour LCA minimum-prefix-sum theorem**: for `I, J ∈ A` with `preI < preJ` in
`greedyFullTour A`, let `mid = ((greedyFullTour A).take preJ).drop (preI + 1)` and
`dMin = greedyDepth A I + listMinPref (mid.map ettDelta)`. Then `0 ≤ dMin`, `dMin = 0` iff
`greedyLca A I J = none`, and `greedyLca A I J = some L` implies `dMin = greedyDepth A L`. -/
theorem greedyFullTour_lca_minPref {A : Finset (Interval α)} {I J : Interval α}
    (hIA : I ∈ A) (hJA : J ∈ A) {preI preJ : ℕ}
    (hpreI : (greedyFullTour A)[preI]? = some (.enter I))
    (hpreJ : (greedyFullTour A)[preJ]? = some (.enter J))
    (hlt : preI < preJ) :
    let mid := ((greedyFullTour A).take preJ).drop (preI + 1)
    let dMin : ℤ := (greedyDepth A I : ℤ) + listMinPref (mid.map ettDelta)
    0 ≤ dMin ∧
    (dMin = 0 ↔ greedyLca A I J = none) ∧
    (∀ L, greedyLca A I J = some L → dMin = (greedyDepth A L : ℤ)) := by
  set T := greedyFullTour A
  set mid := (T.take preJ).drop (preI + 1)
  set dMin : ℤ := (greedyDepth A I : ℤ) + listMinPref (mid.map ettDelta)
  have hpreJ_lt : preJ < T.length := by
    by_contra h; rw [List.getElem?_eq_none (le_of_not_gt h)] at hpreJ; cases hpreJ
  have hmid_len : mid.length = preJ - (preI + 1) := by
    simp only [mid, List.length_drop, List.length_take]; omega
  have hsum_at : ∀ r ≤ mid.length,
      ((T.take (preI + 1 + r)).map ettDelta).sum =
        (greedyDepth A I : ℤ) + ((mid.take r).map ettDelta).sum := by
    intro r hr
    have hle_j : preI + 1 + r ≤ preJ := by omega
    have hsplit : T.take (preI + 1 + r) = T.take (preI + 1) ++ mid.take r := by
      have h1 : T.take (preI + 1 + r) = (T.take preJ).take (preI + 1 + r) := by
        rw [List.take_take, Nat.min_eq_left hle_j]
      rw [h1, List.take_add, List.take_take, Nat.min_eq_left (by omega)]
    rw [hsplit, List.map_append, List.sum_append, greedyFullTour_take_succ_enter hIA hpreI]
  obtain ⟨rStar, hrStar_le, hrStar_eq⟩ := exists_take_eq_listMinPref (mid.map ettDelta)
  rw [List.length_map] at hrStar_le
  have hdMin_eq_take : dMin = ((T.take (preI + 1 + rStar)).map ettDelta).sum := by
    rw [hsum_at rStar hrStar_le, List.map_take, hrStar_eq]
  have hdMin_nonneg : 0 ≤ dMin := by
    rw [hdMin_eq_take]; exact greedyFullTour_prefSum_nonneg A _
  have hdMin_le_at : ∀ k, preI + 1 ≤ k → k ≤ preJ →
      dMin ≤ ((T.take k).map ettDelta).sum := by
    intro k hk1 hk2
    have hr : k - (preI + 1) ≤ mid.length := by omega
    have hka : preI + 1 + (k - (preI + 1)) = k := by omega
    have h1 := hsum_at (k - (preI + 1)) hr
    rw [hka] at h1
    rw [h1]
    have hmp := listMinPref_le_take (mid.map ettDelta) (k - (preI + 1))
    rw [← List.map_take] at hmp
    change (greedyDepth A I : ℤ) + listMinPref (mid.map ettDelta) ≤ _
    omega
  have hanc_le_dMin : ∀ K ∈ A, K ∈ greedyChain A I → K ∈ greedyChain A J →
      (greedyDepth A K : ℤ) ≤ dMin := by
    intro K hKA hKI hKJ
    have hKmem : EttToken.enter K ∈ T :=
      (mem_greedyFullTour_iff (A := A) _).mpr ⟨K, hKA, Or.inl rfl⟩
    obtain ⟨preK, hpreK_lt, hpreK_eq⟩ := List.getElem_of_mem hKmem
    have hpreK : T[preK]? = some (.enter K) := by
      rw [List.getElem?_eq_getElem hpreK_lt, hpreK_eq]
    have h1 := (greedyFullTour_levelAncestor hIA hKA hKI hpreI hpreK).1
    have h2 := (greedyFullTour_levelAncestor hJA hKA hKJ hpreJ hpreK).2.2
      (preI + 1 + rStar) (by omega) (by omega)
    rw [hdMin_eq_take]; exact h2
  -- Now prove the exact characterization by splitting on `I ∈ greedyChain A J`.
  have hmain : (dMin = 0 ∧ greedyLca A I J = none) ∨
      (∃ L, greedyLca A I J = some L ∧ dMin = (greedyDepth A L : ℤ)) := by
    by_cases hIJ : I ∈ greedyChain A J
    · right
      refine ⟨I, ?_, ?_⟩
      · rw [greedyLca_eq_some_iff]
        exact ⟨hIA, greedyChain_mem_self' A I, hIJ, fun K _ hKI _ => greedyChain_mem_le_self' hKI⟩
      · apply le_antisymm
        · have h1 := hdMin_le_at (preI + 1) le_rfl (by omega)
          rw [greedyFullTour_take_succ_enter hIA hpreI] at h1; exact h1
        · exact hanc_le_dMin I hIA (greedyChain_mem_self' A I) hIJ
    · classical
      let sNot := (greedyChain A I).filter (fun X => decide (X ∉ greedyChain A J))
      have hI_in : I ∈ sNot :=
        List.mem_filter.mpr ⟨greedyChain_mem_self' A I, decide_eq_true hIJ⟩
      have hne : sNot ≠ [] := by intro h0; rw [h0] at hI_in; cases hI_in
      obtain ⟨U, hUlast⟩ := Option.ne_none_iff_exists'.mp
        (List.getLast?_eq_none_iff.not.mpr hne)
      have hUmem := List.mem_of_getLast? hUlast
      have hUchI : U ∈ greedyChain A I := (List.mem_filter.mp hUmem).1
      have hUnotJ : U ∉ greedyChain A J := of_decide_eq_true (List.mem_filter.mp hUmem).2
      have hUA : U ∈ A := greedyChain_subset hIA U hUchI
      obtain ⟨preU, hpreU_lt, hpreU_eq⟩ :=
        List.getElem_of_mem ((mem_greedyFullTour_iff (A := A) _).mpr ⟨U, hUA, Or.inl rfl⟩)
      have hpreU : T[preU]? = some (.enter U) := by rw [List.getElem?_eq_getElem hpreU_lt, hpreU_eq]
      obtain ⟨postU, hpostU_lt, hpostU_eq⟩ :=
        List.getElem_of_mem ((mem_greedyFullTour_iff (A := A) _).mpr ⟨U, hUA, Or.inr rfl⟩)
      have hpostU : T[postU]? = some (.exit U) := by
        rw [List.getElem?_eq_getElem hpostU_lt, hpostU_eq]
      have hU_subI := (greedyFullTour_subtree_iff hUA hIA hpreU hpostU hpreI).mp hUchI
      have hU_notJ_sub : ¬ (preU ≤ preJ ∧ preJ ≤ postU) :=
        fun h => hUnotJ ((greedyFullTour_subtree_iff hUA hJA hpreU hpostU hpreJ).mpr h)
      have hpostU_lt_preJ : postU < preJ := by omega
      have hdMin_le_U : dMin ≤ (greedyDepth A U : ℤ) - 1 := by
        have h1 := hdMin_le_at (postU + 1) (by omega) (by omega)
        rw [greedyFullTour_take_succ_exit hUA hpreU hpostU] at h1
        exact h1
      cases hlcU : leftmostCompatible A U with
      | none =>
        have hdepthU : greedyDepth A U = 1 := greedyDepth_of_none hlcU
        have hd0 : dMin = 0 := by omega
        left
        refine ⟨hd0, greedyLca_eq_none_iff.mpr fun K hKA ⟨hKI, hKJ⟩ => ?_⟩
        have h1 := hanc_le_dMin K hKA hKI hKJ
        have h2 := one_le_greedyDepth A K
        omega
      | some L =>
        have hLA : L ∈ A := leftmostCompatible_mem hlcU
        have hLchI : L ∈ greedyChain A I := greedyChain_mem_next' hUchI hlcU
        have hUltL : U < L := leftmostCompatible_lt hlcU
        have hLchJ : L ∈ greedyChain A J := by
          by_contra hnot
          have hL_in : L ∈ sNot := List.mem_filter.mpr ⟨hLchI, decide_eq_true hnot⟩
          have hpw : sNot.Pairwise (· < ·) := (greedyChain_pairwise_lt' A I).filter _
          obtain ⟨a, ha, ha_eq⟩ := List.getElem_of_mem hL_in
          have hlen_pos : 0 < sNot.length := List.length_pos_of_ne_nil hne
          have hU_end : sNot[sNot.length - 1]'(by omega) = U := by
            have h1 := List.getLast?_eq_getElem? (l := sNot)
            rw [hUlast, List.getElem?_eq_getElem (by omega)] at h1
            exact Option.some.inj h1.symm
          rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt ha) with heq | hlt'
          · have hLU : L = U := by rw [← ha_eq, ← hU_end]; simp [heq]
            exact lt_irrefl _ (hLU ▸ hUltL)
          · have hLltU : L < U := by
              rw [← ha_eq, ← hU_end]; exact List.pairwise_iff_getElem.mp hpw _ _ _ _ hlt'
            exact lt_asymm hUltL hLltU
        have hdepthU : greedyDepth A U = greedyDepth A L + 1 := greedyDepth_of_some hlcU
        have hdEq : dMin = (greedyDepth A L : ℤ) := by
          have h1 := hanc_le_dMin L hLA hLchI hLchJ
          omega
        right
        refine ⟨L, ?_, hdEq⟩
        rw [greedyLca_eq_some_iff]
        refine ⟨hLA, hLchI, hLchJ, fun K hKA hKI hKJ => ?_⟩
        have hK_d := hanc_le_dMin K hKA hKI hKJ
        have hK_dle : greedyDepth A K ≤ greedyDepth A L := by omega
        by_contra hlt'
        have hKltL : K < L := lt_of_not_ge hlt'
        have hgt := (greedyChain_lt_iff_depth_gt hKI hLchI).mp hKltL
        omega
  refine ⟨hdMin_nonneg, ?_, ?_⟩
  · rcases hmain with ⟨h0, hnone⟩ | ⟨L, hsome, heq⟩
    · exact ⟨fun _ => hnone, fun _ => h0⟩
    · have hLpos : 1 ≤ greedyDepth A L := one_le_greedyDepth A L
      constructor
      · intro h0; omega
      · intro hnone; rw [hsome] at hnone; cases hnone
  · intro L hL
    rcases hmain with ⟨_, hnone⟩ | ⟨L', hsome, heq⟩
    · rw [hnone] at hL; cases hL
    · rw [hsome] at hL; cases hL; exact heq

/-- Helper: `listMinPref` of `map (liftWeight ettDelta)` equals `listMinPref` of
`map ettDelta` on `map Prod.snd`. -/
private theorem listMinPref_liftWeight_eq (l : List (ℕ × EttToken α)) :
    listMinPref (l.map (liftWeight ettDelta)) = listMinPref ((l.map Prod.snd).map ettDelta) := by
  rw [List.map_map]; rfl

/-- Executable `O(log² nextId)` lowest-common-ancestor query on `GreedyETT`: splits `g.tour.tree`
at `(preI + 1, preJ)` to read the range minimum depth `dMin`, then performs one `levelAncestor`
query at depth `dMin`. -/
@[expose] def GreedyETT.lcaWithCost (I J : Interval α) (g : GreedyETT α) :
    Option (Interval α) × ℕ :=
  let fI := g.ids.findWithCost I
  let fJ := g.ids.findWithCost J
  match fI.1, fJ.1 with
  | some (eI, _), some (eJ, _) =>
    let rI := g.tour.rankAndPrefWithCost eI
    let rJ := g.tour.rankAndPrefWithCost eJ
    let baseCost := fI.2 + fJ.2 + rI.2 + rJ.2
    match rI.1, rJ.1 with
    | some (preI, prefI), some (preJ, prefJ) =>
      if preI = preJ then
        (some I, baseCost)
      else if preI < preJ then
        let sp1 := SeqAVL.splitAtWithCost (liftWeight ettDelta) preJ g.tour.tree
        let sp2 := SeqAVL.splitAtWithCost (liftWeight ettDelta) (preI + 1) sp1.1
        let dMin : ℤ := (prefI + 1) + sp2.2.1.minPref
        let midCost := baseCost + sp1.2.2 + sp2.2.2
        if dMin ≤ 0 then
          (none, midCost)
        else
          let la := g.levelAncestorWithCost I dMin.toNat
          (la.1, midCost + la.2)
      else
        let sp1 := SeqAVL.splitAtWithCost (liftWeight ettDelta) preI g.tour.tree
        let sp2 := SeqAVL.splitAtWithCost (liftWeight ettDelta) (preJ + 1) sp1.1
        let dMin : ℤ := (prefJ + 1) + sp2.2.1.minPref
        let midCost := baseCost + sp1.2.2 + sp2.2.2
        if dMin ≤ 0 then
          (none, midCost)
        else
          let la := g.levelAncestorWithCost J dMin.toNat
          (la.1, midCost + la.2)
    | _, _ => (none, baseCost)
  | _, _ => (none, fI.2 + fJ.2)

private theorem sum_liftWeight_eq' (l : List (ℕ × EttToken α)) (k : ℕ) :
    ((l.take k).map (liftWeight ettDelta)).sum =
      (((l.map Prod.snd).take k).map ettDelta).sum := by
  rw [← List.map_take, List.map_map]; rfl

/-- Exact specification and `O(log² nextId)` visit bound for `GreedyETT.lcaWithCost`. -/
theorem GreedyETT.lcaWithCost_spec {A : Finset (Interval α)} {g : GreedyETT α}
    (hr : g.Rep A) {I J : Interval α} (hIA : I ∈ A) (hJA : J ∈ A) :
    let res := g.lcaWithCost I J
    res.1 = greedyLca A I J ∧
    res.2 ≤ 90 * (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2 := by
  have ⟨_, _, _, htv, hmap, hids_v, hids_card, hids_mem⟩ := hr
  obtain ⟨eI, _, hfI, heI_mem, _⟩ := hids_mem I hIA
  obtain ⟨eJ, _, hfJ, heJ_mem, _⟩ := hids_mem J hJA
  obtain ⟨preI, prefI, hrI, _, hgetI, hprefI, hcI⟩ := g.tour.rankAndPrefWithCost_spec htv heI_mem
  obtain ⟨preJ, prefJ, hrJ, _, hgetJ, hprefJ, hcJ⟩ := g.tour.rankAndPrefWithCost_spec htv heJ_mem
  have hpreI : (greedyFullTour A)[preI]? = some (.enter I) := hmap ▸ getElem?_map_snd hgetI
  have hpreJ : (greedyFullTour A)[preJ]? = some (.enter J) := hmap ▸ getElem?_map_snd hgetJ
  have hprefI_eq : prefI + 1 = (greedyDepth A I : ℤ) := by
    have hpost_mem := (mem_greedyFullTour_iff (A := A) _).mpr ⟨I, hIA, Or.inr rfl⟩
    obtain ⟨post, hpost_lt, hpost_eq⟩ := List.getElem_of_mem hpost_mem
    have hpost : (greedyFullTour A)[post]? = some (.exit I) := by
      rw [List.getElem?_eq_getElem hpost_lt, hpost_eq]
    have hsum := (greedyFullTour_enter_exit_spec hIA hpreI hpost).1
    rw [hprefI, sum_liftWeight_eq', hmap, hsum]; omega
  have hprefJ_eq : prefJ + 1 = (greedyDepth A J : ℤ) := by
    have hpost_mem := (mem_greedyFullTour_iff (A := A) _).mpr ⟨J, hJA, Or.inr rfl⟩
    obtain ⟨post, hpost_lt, hpost_eq⟩ := List.getElem_of_mem hpost_mem
    have hpost : (greedyFullTour A)[post]? = some (.exit J) := by
      rw [List.getElem?_eq_getElem hpost_lt, hpost_eq]
    have hsum := (greedyFullTour_enter_exit_spec hJA hpreJ hpost).1
    rw [hprefJ, sum_liftWeight_eq', hmap, hsum]; omega
  have hfcI := (AVLMap.findWithCost_spec I hids_v).2.2
  have hfcJ := (AVLMap.findWithCost_spec J hids_v).2.2
  have hih : g.ids.cachedHeight ≤ 2 * Nat.log 2 (g.tour.nextId + 2) :=
    hids_v.cachedHeight_le_two_mul_log.trans
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  have hsz := hr.size_le_nextId
  have hth : g.tour.tree.cachedHeight ≤ 2 * Nat.log 2 (g.tour.nextId + 2) :=
    htv.1.cachedHeight_le_two_mul_log.trans
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  have hlog1 : Nat.log 2 (g.tour.tree.size + 1) ≤ Nat.log 2 (g.tour.nextId + 2) :=
    Nat.log_mono_right (by omega)
  have hlog2 : Nat.log 2 (g.tour.nextId + 1) ≤ Nat.log 2 (g.tour.nextId + 2) :=
    Nat.log_mono_right (by omega)
  set L := Nat.log 2 (g.tour.nextId + 2) + 1
  have hL : 1 ≤ L := by omega
  have hLsq : L ≤ L ^ 2 := by nlinarith only [hL]
  have hsq : (2 * Nat.log 2 (g.tour.tree.size + 1) + 1) * (2 * Nat.log 2 (g.tour.nextId + 1) + 1) ≤
      4 * L ^ 2 := by
    have ha : 2 * Nat.log 2 (g.tour.tree.size + 1) + 1 ≤ 2 * L := by omega
    have hb : 2 * Nat.log 2 (g.tour.nextId + 1) + 1 ≤ 2 * L := by omega
    have hm := Nat.mul_le_mul ha hb
    nlinarith only [hm]
  -- Helper handling the ordered branch `preX < preY`
  have hord : ∀ {X Y : Interval α} (hXA : X ∈ A) (hYA : Y ∈ A) {preX preY : ℕ} {prefX : ℤ},
      (greedyFullTour A)[preX]? = some (.enter X) →
      (greedyFullTour A)[preY]? = some (.enter Y) →
      preX < preY →
      prefX + 1 = (greedyDepth A X : ℤ) →
      let sp1 := SeqAVL.splitAtWithCost (liftWeight ettDelta) preY g.tour.tree
      let sp2 := SeqAVL.splitAtWithCost (liftWeight ettDelta) (preX + 1) sp1.1
      let dMin : ℤ := (prefX + 1) + sp2.2.1.minPref
      (if dMin ≤ 0 then none else (g.levelAncestorWithCost X dMin.toNat).1) = greedyLca A X Y ∧
      sp1.2.2 + sp2.2.2 +
        (if dMin ≤ 0 then 0 else (g.levelAncestorWithCost X dMin.toNat).2) ≤ 60 * L ^ 2 := by
    intro X Y hXA hYA preX preY prefX hpreX hpreY hltXY hprefX
    dsimp only
    set sp1 := SeqAVL.splitAtWithCost (liftWeight ettDelta) preY g.tour.tree
    set sp2 := SeqAVL.splitAtWithCost (liftWeight ettDelta) (preX + 1) sp1.1
    obtain ⟨hsp1v, _, hsp1_tl, _, hsp1_c⟩ := SeqAVL.splitAtWithCost_spec htv.1 preY
    obtain ⟨_, hsp2r_v, _, hsp2r_tl, hsp2_c⟩ := SeqAVL.splitAtWithCost_spec hsp1v (preX + 1)
    have hsp1_sz : sp1.1.size ≤ g.tour.tree.size := by
      rw [hsp1v.2.2.size_eq_length, hsp1_tl, List.length_take, ← htv.1.2.2.size_eq_length]
      exact Nat.min_le_right _ _
    have hsp1_h : sp1.1.cachedHeight ≤ 2 * Nat.log 2 (g.tour.nextId + 2) :=
      hsp1v.cachedHeight_le_two_mul_log.trans
        (Nat.mul_le_mul_left 2
          (Nat.log_mono_right (b := 2) (show sp1.1.size + 1 ≤ g.tour.nextId + 2 by omega)))
    have hsp1_hL : sp1.1.cachedHeight ≤ 2 * L := by omega
    have hthL : g.tour.tree.cachedHeight ≤ 2 * L := by omega
    have hmid_map : sp2.2.1.toList.map Prod.snd =
        ((greedyFullTour A).take preY).drop (preX + 1) := by
      rw [hsp2r_tl, hsp1_tl, List.map_drop, List.map_take, hmap]
    have hmp_eq : sp2.2.1.minPref =
        listMinPref ((((greedyFullTour A).take preY).drop (preX + 1)).map ettDelta) := by
      rw [hsp2r_v.2.2.minPref_eq, listMinPref_liftWeight_eq, hmid_map]
    obtain ⟨hd_nn, hd0_iff, hd_some⟩ :=
      greedyFullTour_lca_minPref hXA hYA hpreX hpreY hltXY
    have hdMin_eq : (prefX + 1) + sp2.2.1.minPref =
        (greedyDepth A X : ℤ) +
          listMinPref ((((greedyFullTour A).take preY).drop (preX + 1)).map ettDelta) := by
      rw [hprefX, hmp_eq]
    split_ifs with hle0
    · have h0 : (greedyDepth A X : ℤ) +
          listMinPref ((((greedyFullTour A).take preY).drop (preX + 1)).map ettDelta) = 0 := by
        omega
      refine ⟨(hd0_iff.mp h0).symm, ?_⟩
      nlinarith only [hsp1_c, hsp2_c, hthL, hsp1_hL, hL, hLsq]
    · have hpos : 0 < (greedyDepth A X : ℤ) +
          listMinPref ((((greedyFullTour A).take preY).drop (preX + 1)).map ettDelta) := by omega
      cases hlca : greedyLca A X Y with
      | none => exact absurd (hd0_iff.mpr hlca) (by omega)
      | some Anc =>
        have hAnc_d := hd_some Anc hlca
        have hAnc_spec := greedyLca_eq_some_iff.mp hlca
        have hd_toNat : ((prefX + 1) + sp2.2.1.minPref).toNat = greedyDepth A Anc := by omega
        have hd1 : 1 ≤ greedyDepth A Anc := one_le_greedyDepth A Anc
        have hdle : greedyDepth A Anc ≤ greedyDepth A X :=
          greedyDepth_le_of_mem_greedyChain hAnc_spec.2.1
        obtain ⟨Anc', hAnc'A, hla_eq, hAnc'_ch, hAnc'_d, hla_c⟩ :=
          g.levelAncestorWithCost_spec hr hXA hd1 hdle
        have hAnc_eq : Anc' = Anc := by
          rcases lt_trichotomy Anc' Anc with h | h | h
          · have := (greedyChain_lt_iff_depth_gt hAnc'_ch hAnc_spec.2.1).mp h; omega
          · exact h
          · have := (greedyChain_lt_iff_depth_gt hAnc_spec.2.1 hAnc'_ch).mp h; omega
        rw [hd_toNat, hla_eq, hAnc_eq]
        refine ⟨rfl, ?_⟩
        have hla_cL : (g.levelAncestorWithCost X (greedyDepth A Anc)).2 ≤ 35 * L ^ 2 := hla_c
        nlinarith only [hsp1_c, hsp2_c, hthL, hsp1_hL, hla_cL, hL, hLsq]
  have hihL : g.ids.cachedHeight ≤ 2 * L := by omega
  have hbase_c : (g.ids.findWithCost I).2 + (g.ids.findWithCost J).2 +
      (g.tour.rankAndPrefWithCost eI).2 + (g.tour.rankAndPrefWithCost eJ).2 ≤ 30 * L ^ 2 := by
    nlinarith only [hfcI, hfcJ, hihL, hcI, hcJ, hsq, hL, hLsq]
  simp only [GreedyETT.lcaWithCost, hfI, hfJ, hrI, hrJ]
  by_cases heq : preI = preJ
  · simp only [heq, ↓reduceIte]
    subst heq
    have hIJ : I = J := by
      rw [hpreI] at hpreJ; exact EttToken.enter.inj (Option.some.inj hpreJ)
    subst hIJ
    exact ⟨(greedyLca_self hIA).symm, by omega⟩
  · simp only [heq, ↓reduceIte]
    by_cases hlt : preI < preJ
    · simp only [hlt, ↓reduceIte]
      obtain ⟨h1, h2⟩ := hord hIA hJA hpreI hpreJ hlt hprefI_eq
      split_ifs at h1 h2 ⊢
      · exact ⟨h1, by dsimp only; omega⟩
      · exact ⟨h1, by dsimp only; omega⟩
    · simp only [hlt, ↓reduceIte]
      have hgt : preJ < preI := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
      obtain ⟨h1, h2⟩ := hord hJA hIA hpreJ hpreI hgt hprefJ_eq
      rw [greedyLca_comm A I J]
      split_ifs at h1 h2 ⊢
      · exact ⟨h1, by dsimp only; omega⟩
      · exact ⟨h1, by dsimp only; omega⟩

/-! ### `O(log³ nextId)` Skip-Chain Binary Search & `prop_greedy_tree_skip` (`main.tex:946-953`) -/

/-- Binary search over depths `[lo, hi]` along `greedyChain A I₀` to find the smallest depth
`d_last ∈ [lo, hi]` whose ancestor is strictly `< Kstar`. -/
@[expose] def GreedyETT.skipBinSearchWithCost (I₀ Kstar : Interval α) (g : GreedyETT α) :
    ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, hi => (hi, 1)
  | fuel + 1, lo, hi =>
    if hi ≤ lo then (hi, 1)
    else
      let mid := (lo + hi) / 2
      let q := g.levelAncestorWithCost I₀ mid
      match q.1 with
      | some Anc =>
        if Anc < Kstar then
          let r := g.skipBinSearchWithCost I₀ Kstar fuel lo mid
          (r.1, q.2 + r.2 + 1)
        else
          let r := g.skipBinSearchWithCost I₀ Kstar fuel (mid + 1) hi
          (r.1, q.2 + r.2 + 1)
      | none => (hi, q.2 + 1)

private theorem skipBinSearchWithCost_spec {A : Finset (Interval α)} {g : GreedyETT α}
    (hr : g.Rep A) {I₀ Kstar : Interval α} (hI₀ : I₀ ∈ A) :
    ∀ (fuel lo hi : ℕ),
      1 ≤ lo → lo ≤ hi → hi ≤ greedyDepth A I₀ →
      hi - lo < 2 ^ fuel →
      (∀ Anc ∈ greedyChain A I₀, greedyDepth A Anc = hi → Anc < Kstar) →
      (∀ Anc ∈ greedyChain A I₀, 1 ≤ greedyDepth A Anc → greedyDepth A Anc < lo → Kstar ≤ Anc) →
      let res := g.skipBinSearchWithCost I₀ Kstar fuel lo hi
      lo ≤ res.1 ∧ res.1 ≤ hi ∧
      (∀ Anc ∈ greedyChain A I₀, greedyDepth A Anc = res.1 → Anc < Kstar) ∧
      (∀ Anc ∈ greedyChain A I₀, 1 ≤ greedyDepth A Anc → greedyDepth A Anc < res.1 →
        Kstar ≤ Anc) ∧
      res.2 ≤ fuel * (35 * (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2 + 1) + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi h1 hle hhi hdiff hhi_ok hlo_ok
    have heq : lo = hi := by simp at hdiff; omega
    subst heq
    exact ⟨le_rfl, le_rfl, hhi_ok, hlo_ok, by simp [GreedyETT.skipBinSearchWithCost]⟩
  | succ f ih =>
    intro lo hi h1 hle hhi hdiff hhi_ok hlo_ok
    simp only [GreedyETT.skipBinSearchWithCost]
    split_ifs with hstop
    · have heq : lo = hi := by omega
      subst heq
      exact ⟨le_rfl, le_rfl, hhi_ok, hlo_ok, by omega⟩
    · set mid := (lo + hi) / 2
      have hmid_ge : lo ≤ mid := by omega
      have hmid_lt : mid < hi := by omega
      obtain ⟨Anc, _, hq_eq, hAnc_ch, hAnc_d, hq_c⟩ :=
        g.levelAncestorWithCost_spec hr hI₀ (d' := mid) (by omega) (by omega)
      rw [hq_eq]
      dsimp only
      split_ifs with hlt
      · have hhi_mid : ∀ X ∈ greedyChain A I₀, greedyDepth A X = mid → X < Kstar := by
          intro X hXch hXd
          have hXA : X = Anc := by
            rcases lt_trichotomy X Anc with h | h | h
            · have := (greedyChain_lt_iff_depth_gt hXch hAnc_ch).mp h; omega
            · exact h
            · have := (greedyChain_lt_iff_depth_gt hAnc_ch hXch).mp h; omega
          exact hXA ▸ hlt
        have hdiff' : mid - lo < 2 ^ f := by rw [pow_succ] at hdiff; omega
        obtain ⟨r1, r2, r3, r4, r5⟩ := ih lo mid h1 hmid_ge (by omega) hdiff' hhi_mid hlo_ok
        refine ⟨r1, by omega, r3, r4, ?_⟩
        rw [Nat.succ_mul]; omega
      · have hlo_mid : ∀ X ∈ greedyChain A I₀, 1 ≤ greedyDepth A X →
            greedyDepth A X < mid + 1 → Kstar ≤ X := by
          intro X hXch hX1 hXlt
          have hK_le_Anc : Kstar ≤ Anc := le_of_not_gt hlt
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hXlt) with hXd | hXlt_m
          · have hXA : X = Anc := by
              rcases lt_trichotomy X Anc with h | h | h
              · have := (greedyChain_lt_iff_depth_gt hXch hAnc_ch).mp h; omega
              · exact h
              · have := (greedyChain_lt_iff_depth_gt hAnc_ch hXch).mp h; omega
            exact hXA ▸ hK_le_Anc
          · have hAnc_lt_X : Anc < X :=
              (greedyChain_lt_iff_depth_gt hAnc_ch hXch).mpr (by omega)
            exact le_trans hK_le_Anc (le_of_lt hAnc_lt_X)
        have hdiff' : hi - (mid + 1) < 2 ^ f := by rw [pow_succ] at hdiff; omega
        obtain ⟨r1, r2, r3, r4, r5⟩ :=
          ih (mid + 1) hi (by omega) (by omega) hhi hdiff' hhi_ok hlo_mid
        refine ⟨by omega, r2, r3, r4, ?_⟩
        rw [Nat.succ_mul]; omega

/-- Compute `(skipChainLast P Istar I₀, (skipChainPrefix P Istar I₀).length - 1)` in
`O(log³ nextId)` visits (or `O(log² nextId)` when `Istar = none`). -/
@[expose] def GreedyETT.skipChainWithCost (Istar : Option (Interval α)) (I₀ : Interval α)
    (g : GreedyETT α) : (Interval α × ℕ) × ℕ :=
  let dRes := g.depthWithCost I₀
  let d₀ := dRes.1.getD 1
  match Istar with
  | none =>
    let ex := g.exitWithCost I₀
    ((ex.1.getD I₀, d₀ - 1), dRes.2 + ex.2)
  | some Kstar =>
    let fuel := Nat.log 2 (d₀ + 1) + 1
    let bs := g.skipBinSearchWithCost I₀ Kstar fuel 1 d₀
    let la := g.levelAncestorWithCost I₀ bs.1
    ((la.1.getD I₀, d₀ - bs.1), dRes.2 + bs.2 + la.2)

private theorem skipChainPrefix_eq_of_lastDepth {P : Finset (Interval α)}
    {I₀ Kstar S : Interval α} (hI₀ : I₀ ∈ activeSet P)
    (hSch : S ∈ greedyChain (activeSet P) I₀) (hSlt : S < Kstar)
    (hmin : ∀ X ∈ greedyChain (activeSet P) I₀, 1 ≤ greedyDepth (activeSet P) X →
      greedyDepth (activeSet P) X < greedyDepth (activeSet P) S → Kstar ≤ X) :
    skipChainLast P (some Kstar) I₀ = S ∧
    (skipChainPrefix P (some Kstar) I₀).length - 1 =
      greedyDepth (activeSet P) I₀ - greedyDepth (activeSet P) S := by
  set A := activeSet P
  set pre := skipChainPrefix P (some Kstar) I₀
  have hmem_iff : ∀ X, X ∈ pre ↔ X ∈ greedyChain A I₀ ∧ X ≤ S := by
    intro X
    simp only [pre, skipChainPrefix_eq_filter, List.mem_filter]
    constructor
    · rintro ⟨hXch, hXlt⟩
      have hXbef : beforeAnc (some Kstar) X := of_decide_eq_true hXlt
      refine ⟨hXch, ?_⟩
      by_contra hgt
      have hSgt : S < X := lt_of_not_ge hgt
      have hXd := (greedyChain_lt_iff_depth_gt hSch hXch).mp hSgt
      have hKX := hmin X hXch (one_le_greedyDepth A X) hXd
      exact not_le_of_gt (hXbef Kstar rfl) hKX
    · rintro ⟨hXch, hXle⟩
      exact ⟨hXch, decide_eq_true (fun _ h => by cases h; exact lt_of_le_of_lt hXle hSlt)⟩
  have hS_pre : S ∈ pre := (hmem_iff S).mpr ⟨hSch, le_rfl⟩
  have hne : pre ≠ [] := by intro h0; rw [h0] at hS_pre; cases hS_pre
  obtain ⟨lst, hlst⟩ := Option.ne_none_iff_exists'.mp (List.getLast?_eq_none_iff.not.mpr hne)
  have hlast_eq : skipChainLast P (some Kstar) I₀ = S := by
    rw [skipChainLast_eq_getLastD]
    change pre.getLast?.getD I₀ = S
    rw [hlst, Option.getD_some]
    have hlst_mem := List.mem_of_getLast? hlst
    apply le_antisymm ((hmem_iff lst).mp hlst_mem).2
    have hpw : pre.Pairwise (· < ·) := (greedyChain_pairwise_lt' A I₀).filter _
    obtain ⟨a, ha, ha_eq⟩ := List.getElem_of_mem hS_pre
    have hlen_pos : 0 < pre.length := List.length_pos_of_ne_nil hne
    have hlst_end : pre[pre.length - 1]'(by omega) = lst := by
      have h1 := List.getLast?_eq_getElem? (l := pre)
      rw [hlst, List.getElem?_eq_getElem (by omega)] at h1
      exact Option.some.inj h1.symm
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt ha) with heq | hlt'
    · rw [← ha_eq, ← hlst_end]; simp [heq]
    · rw [← ha_eq, ← hlst_end]
      exact le_of_lt (List.pairwise_iff_getElem.mp hpw _ _ _ _ hlt')
  -- Count `pre.length`: the depth map bijects `pre.toFinset` with `Icc (depth S) (depth I₀)`.
  have hS_le_d : greedyDepth A S ≤ greedyDepth A I₀ := greedyDepth_le_of_mem_greedyChain hSch
  have hcard_eq : pre.length = greedyDepth A I₀ - greedyDepth A S + 1 := by
    have hnd : pre.Nodup := (greedyChain_nodup A I₀).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    have himg : pre.toFinset.image (greedyDepth A) =
        Finset.Icc (greedyDepth A S) (greedyDepth A I₀) := by
      ext d
      simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_Icc]
      constructor
      · rintro ⟨X, hXp, rfl⟩
        obtain ⟨hXch, hXle⟩ := (hmem_iff X).mp hXp
        refine ⟨?_, greedyDepth_le_of_mem_greedyChain hXch⟩
        rcases eq_or_lt_of_le hXle with rfl | hXlt
        · exact le_rfl
        · exact le_of_lt ((greedyChain_lt_iff_depth_gt hXch hSch).mp hXlt)
      · rintro ⟨hd1, hd2⟩
        have hpos : 1 ≤ d := le_trans (one_le_greedyDepth A S) hd1
        obtain ⟨X, _, hXch, hXd⟩ := exists_ancestor_at_depth hI₀ hpos hd2
        refine ⟨X, (hmem_iff X).mpr ⟨hXch, ?_⟩, hXd⟩
        by_contra hgt
        have := (greedyChain_lt_iff_depth_gt hSch hXch).mp (lt_of_not_ge hgt)
        omega
    have hinj : Set.InjOn (greedyDepth A) (pre.toFinset : Set (Interval α)) := by
      intro X hX Y hY hdeq
      have hXch := ((hmem_iff X).mp (List.mem_toFinset.mp hX)).1
      have hYch := ((hmem_iff Y).mp (List.mem_toFinset.mp hY)).1
      rcases lt_trichotomy X Y with h | h | h
      · have := (greedyChain_lt_iff_depth_gt hXch hYch).mp h; omega
      · exact h
      · have := (greedyChain_lt_iff_depth_gt hYch hXch).mp h; omega
    rw [← Finset.card_image_of_injOn hinj, himg, Nat.card_Icc]
    omega
  exact ⟨hlast_eq, by omega⟩

/-- Exact specification and `O(log³ nextId)` visit bound for `GreedyETT.skipChainWithCost`. -/
theorem GreedyETT.skipChainWithCost_spec {P : Finset (Interval α)} {g : GreedyETT α}
    (hr : g.Rep (activeSet P)) (Istar : Option (Interval α)) {I₀ : Interval α}
    (hI₀ : I₀ ∈ activeSet P) (hbef : beforeAnc Istar I₀) :
    let res := g.skipChainWithCost Istar I₀
    res.1.1 = skipChainLast P Istar I₀ ∧
    res.1.2 = (skipChainPrefix P Istar I₀).length - 1 ∧
    res.2 ≤ 85 * (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 3 := by
  set A := activeSet P
  obtain ⟨hd_eq, hd_c⟩ := g.depthWithCost_spec hr hI₀
  set d₀ := greedyDepth A I₀
  have hd₀_pos : 1 ≤ d₀ := one_le_greedyDepth A I₀
  have hd₀_le_card : d₀ ≤ A.card := by
    have hnd := greedyChain_nodup A I₀
    have hsub : (greedyChain A I₀).toFinset ⊆ A := fun X hX =>
      greedyChain_subset hI₀ X (List.mem_toFinset.mp hX)
    calc d₀ = (greedyChain A I₀).length := rfl
      _ = (greedyChain A I₀).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ A.card := Finset.card_le_card hsub
  have hd₀_le_nid : d₀ ≤ g.tour.nextId := hd₀_le_card.trans hr.card_le_nextId
  set L := Nat.log 2 (g.tour.nextId + 2) + 1
  have hL : 1 ≤ L := by omega
  have hLsq : L ≤ L ^ 2 := by nlinarith only [hL]
  have hLcb : L ^ 2 ≤ L ^ 3 := by nlinarith only [hL, hLsq]
  cases Istar with
  | none =>
    obtain ⟨R, _, hex_eq, hRch, hRlc, hex_c⟩ := g.exitWithCost_spec hr hI₀
    have hpre_eq : skipChainPrefix P none I₀ = greedyChain A I₀ := by
      rw [skipChainPrefix_eq_filter, List.filter_eq_self]
      intro K _; exact decide_eq_true (fun _ h => by cases h)
    have hlast_R : skipChainLast P none I₀ = R := by
      rw [skipChainLast_eq_getLastD, hpre_eq]
      have hne : greedyChain A I₀ ≠ [] := by
        intro h0; have := greedyChain_mem_self' A I₀; rw [h0] at this; cases this
      obtain ⟨lst, hlst⟩ := Option.ne_none_iff_exists'.mp (List.getLast?_eq_none_iff.not.mpr hne)
      rw [hlst, Option.getD_some]
      have hlst_mem := List.mem_of_getLast? hlst
      have hpw := greedyChain_pairwise_lt' A I₀
      have hR_le : ∀ X ∈ greedyChain A I₀, X ≤ R := by
        intro X hX
        by_contra hgt
        have hRltX : R < X := lt_of_not_ge hgt
        have hXch := greedyChain_suffix_of_mem hRch hX (le_of_lt hRltX)
        rw [greedyChain_of_none hRlc, List.mem_singleton] at hXch
        exact ne_of_lt hRltX hXch.symm
      apply le_antisymm (hR_le lst hlst_mem)
      obtain ⟨a, ha, ha_eq⟩ := List.getElem_of_mem hRch
      have hlen_pos : 0 < (greedyChain A I₀).length := List.length_pos_of_ne_nil hne
      have hlst_end : (greedyChain A I₀)[(greedyChain A I₀).length - 1]'(by omega) = lst := by
        have h1 := List.getLast?_eq_getElem? (l := greedyChain A I₀)
        rw [hlst, List.getElem?_eq_getElem (by omega)] at h1
        exact Option.some.inj h1.symm
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt ha) with heq | hlt'
      · rw [← ha_eq, ← hlst_end]; simp [heq]
      · rw [← ha_eq, ← hlst_end]
        exact le_of_lt (List.pairwise_iff_getElem.mp hpw _ _ _ _ hlt')
    simp only [GreedyETT.skipChainWithCost, hd_eq, Option.getD_some, hex_eq]
    refine ⟨hlast_R.symm, by rw [hpre_eq]; rfl, ?_⟩
    have hd_cL : (g.depthWithCost I₀).2 ≤ 12 * L ^ 2 := hd_c
    have hex_cL : (g.exitWithCost I₀).2 ≤ 35 * L ^ 2 := hex_c
    change (g.depthWithCost I₀).2 + (g.exitWithCost I₀).2 ≤ 85 * L ^ 3
    nlinarith only [hd_cL, hex_cL, hLcb]
  | some Kstar =>
    have hI₀_lt : I₀ < Kstar := hbef Kstar rfl
    set fuel := Nat.log 2 (d₀ + 1) + 1
    have hdiff : d₀ - 1 < 2 ^ fuel := by
      have hpow : d₀ + 1 < 2 ^ (Nat.log 2 (d₀ + 1) + 1) :=
        Nat.lt_pow_succ_log_self Nat.one_lt_two (d₀ + 1)
      have : 2 ^ (Nat.log 2 (d₀ + 1) + 1) = 2 ^ fuel := rfl
      omega
    have hhi_ok : ∀ Anc ∈ greedyChain A I₀, greedyDepth A Anc = d₀ → Anc < Kstar := by
      intro Anc hAnc hAd
      have hAI : Anc = I₀ := by
        rcases lt_trichotomy Anc I₀ with h | h | h
        · exact absurd (greedyChain_mem_le_self' hAnc) (not_le_of_gt h)
        · exact h
        · have := (greedyChain_lt_iff_depth_gt (greedyChain_mem_self' A I₀) hAnc).mp h; omega
      exact hAI ▸ hI₀_lt
    obtain ⟨hb1, hb2, hb_lt, hb_min, hbs_c⟩ :=
      skipBinSearchWithCost_spec hr hI₀ fuel 1 d₀ le_rfl hd₀_pos le_rfl hdiff hhi_ok
        (fun _ _ h1 h2 => by omega)
    set dLast := (g.skipBinSearchWithCost I₀ Kstar fuel 1 d₀).1
    obtain ⟨S, _, hla_eq, hSch, hSd, hla_c⟩ := g.levelAncestorWithCost_spec hr hI₀ hb1 hb2
    have hSlt : S < Kstar := hb_lt S hSch hSd
    have hSmin : ∀ X ∈ greedyChain A I₀, 1 ≤ greedyDepth A X →
        greedyDepth A X < greedyDepth A S → Kstar ≤ X := fun X hX h1 hlt =>
      hb_min X hX h1 (by omega)
    obtain ⟨hlast, hlen⟩ := skipChainPrefix_eq_of_lastDepth hI₀ hSch hSlt hSmin
    have hfuel_le : fuel ≤ L := by
      have := Nat.log_mono_right (b := 2) (show d₀ + 1 ≤ g.tour.nextId + 2 by omega)
      omega
    simp only [GreedyETT.skipChainWithCost, hd_eq, Option.getD_some]
    change ((g.levelAncestorWithCost I₀ dLast).1.getD I₀ = _ ∧ _ ∧ _)
    rw [hla_eq, Option.getD_some]
    refine ⟨hlast.symm, by rw [hlen, hSd], ?_⟩
    have h1 : fuel * (35 * L ^ 2 + 1) ≤ L * (36 * L ^ 2) := by
      have ha : 35 * L ^ 2 + 1 ≤ 36 * L ^ 2 := by nlinarith only [hL, hLsq]
      exact Nat.mul_le_mul hfuel_le ha
    have h2 : L * (36 * L ^ 2) = 36 * L ^ 3 := by ring
    have hd_cL : (g.depthWithCost I₀).2 ≤ 12 * L ^ 2 := hd_c
    have hbs_cL : (g.skipBinSearchWithCost I₀ Kstar fuel 1 d₀).2 ≤
        fuel * (35 * L ^ 2 + 1) + 1 := hbs_c
    have hla_cL : (g.levelAncestorWithCost I₀ dLast).2 ≤ 35 * L ^ 2 := hla_c
    change (g.depthWithCost I₀).2 + (g.skipBinSearchWithCost I₀ Kstar fuel 1 d₀).2 +
        (g.levelAncestorWithCost I₀ dLast).2 ≤ 85 * L ^ 3
    nlinarith only [hd_cL, hbs_cL, hla_cL, h1, h2, hL, hLsq, hLcb]

/-- Fast `O(log² nextId)` ancestor skip when `Kstar ∈ greedyChain (activeSet P) I₀`
(with `I₀ < Kstar`): jumps straight to depth `greedyDepth Kstar + 1` without binary search
(used in §3.1 so two-machine queries run in `O(log² n)` instead of `O(log³ n)`). -/
@[expose] def GreedyETT.skipChainToAncWithCost (Kstar I₀ : Interval α) (g : GreedyETT α) :
    (Interval α × ℕ) × ℕ :=
  let d0 := g.depthWithCost I₀
  let dK := g.depthWithCost Kstar
  let dChild := dK.1.getD 0 + 1
  let la := g.levelAncestorWithCost I₀ dChild
  ((la.1.getD I₀, d0.1.getD 0 - dChild), d0.2 + dK.2 + la.2)

/-- Exact specification and `O(log² nextId)` bound for `GreedyETT.skipChainToAncWithCost`. -/
theorem GreedyETT.skipChainToAncWithCost_spec {P : Finset (Interval α)} {g : GreedyETT α}
    (hr : g.Rep (activeSet P)) {Kstar I₀ : Interval α}
    (hI₀ : I₀ ∈ activeSet P) (hK_ch : Kstar ∈ greedyChain (activeSet P) I₀)
    (hIlt : I₀ < Kstar) :
    let res := g.skipChainToAncWithCost Kstar I₀
    res.1.1 = skipChainLast P (some Kstar) I₀ ∧
    res.1.2 = (skipChainPrefix P (some Kstar) I₀).length - 1 ∧
    leftmostCompatible P res.1.1 = some Kstar ∧
    res.2 ≤ 65 * (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2 := by
  set A := activeSet P
  have hKA : Kstar ∈ A := greedyChain_subset hI₀ Kstar hK_ch
  obtain ⟨hd0_eq, hd0_c⟩ := g.depthWithCost_spec hr hI₀
  obtain ⟨hdK_eq, hdK_c⟩ := g.depthWithCost_spec hr hKA
  have hd_lt : greedyDepth A Kstar < greedyDepth A I₀ :=
    (greedyChain_lt_iff_depth_gt (greedyChain_mem_self' A I₀) hK_ch).mp hIlt
  obtain ⟨S, _, hla_eq, hSch, hSd, hla_c⟩ :=
    g.levelAncestorWithCost_spec hr hI₀ (d' := greedyDepth A Kstar + 1) (by omega) (by omega)
  have hSlt : S < Kstar := (greedyChain_lt_iff_depth_gt hSch hK_ch).mpr (by omega)
  have hSmin : ∀ X ∈ greedyChain A I₀, 1 ≤ greedyDepth A X →
      greedyDepth A X < greedyDepth A S → Kstar ≤ X := by
    intro X hXch _ hXd
    by_contra hgt
    have := (greedyChain_lt_iff_depth_gt hXch hK_ch).mp (lt_of_not_ge hgt)
    omega
  obtain ⟨hlast, hlen⟩ := skipChainPrefix_eq_of_lastDepth hI₀ hSch hSlt hSmin
  have hlc : leftmostCompatible P S = some Kstar := by
    rw [← leftmostCompatible_activeSet P S]
    cases h : leftmostCompatible A S with
    | none =>
      have := greedyDepth_of_none h; have := one_le_greedyDepth A Kstar; omega
    | some Y =>
      have hYd : greedyDepth A S = greedyDepth A Y + 1 := greedyDepth_of_some h
      have hYch : Y ∈ greedyChain A I₀ := greedyChain_mem_next' hSch h
      have hYK : Y = Kstar := by
        rcases lt_trichotomy Y Kstar with hlt | heq | hgt
        · have := (greedyChain_lt_iff_depth_gt hYch hK_ch).mp hlt; omega
        · exact heq
        · have := (greedyChain_lt_iff_depth_gt hK_ch hYch).mp hgt; omega
      rw [hYK]
  simp only [GreedyETT.skipChainToAncWithCost, hd0_eq, hdK_eq, Option.getD_some, hla_eq]
  refine ⟨hlast.symm, by rw [hlen, hSd], hlc, ?_⟩
  omega

/-- Compute `earliestCommonAnc P I` by checking `GreedyETT.lcaWithCost` over all pairs `j₁ < j₂`
in `O(m² * log² nextId)` visits. -/
@[expose] def GreedyETT.earliestCommonAncWithCost {m : ℕ} (I : Fin m → Interval α)
    (g : GreedyETT α) : Option (Interval α) × ℕ :=
  let pairs := (List.finRange m).flatMap fun j₁ =>
    ((List.finRange m).filter (fun j₂ => decide (j₁ < j₂))).map fun j₂ => (j₁, j₂)
  pairs.foldl
    (fun (acc : Option (Interval α) × ℕ) (p : Fin m × Fin m) =>
      let q := g.lcaWithCost (I p.1) (I p.2)
      (optMin acc.1 q.1, acc.2 + q.2 + 1))
    (none, 1)

theorem GreedyETT.earliestCommonAncWithCost_spec {P : Finset (Interval α)} {g : GreedyETT α}
    (hr : g.Rep (activeSet P)) {m : ℕ} (I : Fin m → Interval α)
    (hact : ∀ j, I j ∈ activeSet P) :
    let res := g.earliestCommonAncWithCost I
    res.1 = earliestCommonAnc P I ∧
    res.2 ≤ 95 * m ^ 2 * (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2 + 1 := by
  classical
  set A := activeSet P
  set pairs := (List.finRange m).flatMap fun j₁ =>
    ((List.finRange m).filter (fun j₂ => decide (j₁ < j₂))).map fun j₂ => (j₁, j₂)
  set L := Nat.log 2 (g.tour.nextId + 2) + 1
  have hL : 1 ≤ L := by omega
  have hLsq : 1 ≤ L ^ 2 := by nlinarith only [hL]
  have hp_len : pairs.length ≤ m ^ 2 := by
    have h1 : ∀ (l : List (Fin m)),
        (l.flatMap fun j₁ =>
          ((List.finRange m).filter (fun j₂ => decide (j₁ < j₂))).map fun j₂ => (j₁, j₂)).length ≤
        l.length * m := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
          Nat.add_mul, one_mul]
        have hf : ((List.finRange m).filter (fun j₂ => decide (a < j₂))).length ≤ m :=
          (List.length_filter_le _ _).trans (by simp)
        omega
    have := h1 (List.finRange m)
    rw [List.length_finRange, ← sq] at this
    exact this
  -- Track foldl result and cost
  have hfold : ∀ (ps : List (Fin m × Fin m)) (init : Option (Interval α)) (c0 : ℕ),
      let r := ps.foldl (fun (acc : Option (Interval α) × ℕ) (p : Fin m × Fin m) =>
        let q := g.lcaWithCost (I p.1) (I p.2)
        (optMin acc.1 q.1, acc.2 + q.2 + 1)) (init, c0)
      r.1 = optMin init (listOptMin (ps.map fun p => greedyLca A (I p.1) (I p.2))) ∧
      r.2 ≤ c0 + ps.length * (90 * L ^ 2 + 1) := by
    intro ps
    induction ps with
    | nil =>
      intro init c0
      simp only [List.foldl_nil, List.map_nil, listOptMin_nil, List.length_nil, zero_mul, add_zero]
      exact ⟨by cases init <;> rfl, le_rfl⟩
    | cons p tl ih =>
      intro init c0
      simp only [List.foldl_cons, List.map_cons, listOptMin_cons, List.length_cons]
      obtain ⟨hq_eq, hq_c⟩ := g.lcaWithCost_spec hr (hact p.1) (hact p.2)
      have hq_cL : (g.lcaWithCost (I p.1) (I p.2)).2 ≤ 90 * L ^ 2 := hq_c
      obtain ⟨h1, h2⟩ := ih (optMin init (g.lcaWithCost (I p.1) (I p.2)).1)
        (c0 + (g.lcaWithCost (I p.1) (I p.2)).2 + 1)
      refine ⟨?_, ?_⟩
      · rw [h1, hq_eq, optMin_assoc]
      · dsimp only at h2 ⊢; rw [Nat.succ_mul]; omega
  obtain ⟨hf1, hf2⟩ := hfold pairs none 1
  have hnone_l : ∀ o : Option (Interval α), optMin none o = o := fun o => by cases o <;> rfl
  rw [hnone_l] at hf1
  refine ⟨?_, ?_⟩
  · change (pairs.foldl _ (none, 1)).1 = earliestCommonAnc P I
    rw [hf1]
    -- Show `listOptMin (pairs.map (fun p => greedyLca A (I p.1) (I p.2))) = earliestCommonAnc P I`
    set lcas := pairs.map fun p => greedyLca A (I p.1) (I p.2)
    set common := A.filter fun K =>
      ∃ j₁ j₂ : Fin m, j₁ ≠ j₂ ∧ K ∈ greedyChain A (I j₁) ∧ K ∈ greedyChain A (I j₂)
    have hmem_pair : ∀ (a b : Fin m), a < b → (a, b) ∈ pairs := fun a b hab => by
      simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
        decide_eq_true_eq, true_and]
      exact ⟨a, b, hab, rfl⟩
    cases hres : listOptMin lcas with
    | none =>
      symm
      rw [earliestCommonAnc_eq_none_iff]
      intro K hKA j₁ j₂ hj12 h1 h2
      rcases lt_or_gt_of_ne hj12 with hlt | hgt
      · have hlca_ne : greedyLca A (I j₁) (I j₂) ≠ none := fun h0 =>
          greedyLca_eq_none_iff.mp h0 K hKA ⟨h1, h2⟩
        have hmem_l : greedyLca A (I j₁) (I j₂) ∈ lcas :=
          List.mem_map.mpr ⟨(j₁, j₂), hmem_pair j₁ j₂ hlt, rfl⟩
        exact hlca_ne (listOptMin_eq_none_iff.mp hres _ hmem_l)
      · have hlca_ne : greedyLca A (I j₂) (I j₁) ≠ none := fun h0 =>
          greedyLca_eq_none_iff.mp h0 K hKA ⟨h2, h1⟩
        have hmem_l : greedyLca A (I j₂) (I j₁) ∈ lcas :=
          List.mem_map.mpr ⟨(j₂, j₁), hmem_pair j₂ j₁ hgt, rfl⟩
        exact hlca_ne (listOptMin_eq_none_iff.mp hres _ hmem_l)
    | some Kstar =>
      obtain ⟨hKm, hKmin⟩ := listOptMin_eq_some_iff.mp hres
      rw [List.mem_map] at hKm
      obtain ⟨⟨a, b⟩, hab_in, hab_eq⟩ := hKm
      have hab_lt : a < b := by
        simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
          decide_eq_true_eq, true_and, Prod.mk.injEq] at hab_in
        obtain ⟨_, _, hlt, rfl, rfl⟩ := hab_in; exact hlt
      obtain ⟨hKA, hK1, hK2, _⟩ := greedyLca_eq_some_iff.mp hab_eq
      symm
      rw [earliestCommonAnc_eq_some_iff]
      refine ⟨hKA, ⟨a, b, ne_of_lt hab_lt, hK1, hK2⟩, fun M hMA ⟨j₁, j₂, hj12, hm1, hm2⟩ => ?_⟩
      rcases lt_or_gt_of_ne hj12 with hlt | hgt
      · cases hq : greedyLca A (I j₁) (I j₂) with
        | none => exact absurd ⟨hm1, hm2⟩ (greedyLca_eq_none_iff.mp hq _ hMA)
        | some M' =>
          have hM_le := (greedyLca_eq_some_iff.mp hq).2.2.2 _ hMA hm1 hm2
          have hKm_le := hKmin M' (List.mem_map.mpr ⟨(j₁, j₂), hmem_pair j₁ j₂ hlt, hq⟩)
          exact le_trans hKm_le hM_le
      · cases hq : greedyLca A (I j₂) (I j₁) with
        | none => exact absurd ⟨hm2, hm1⟩ (greedyLca_eq_none_iff.mp hq _ hMA)
        | some M' =>
          have hM_le := (greedyLca_eq_some_iff.mp hq).2.2.2 _ hMA hm2 hm1
          have hKm_le := hKmin M' (List.mem_map.mpr ⟨(j₂, j₁), hmem_pair j₂ j₁ hgt, hq⟩)
          exact le_trans hKm_le hM_le
  · change (pairs.foldl _ (none, 1)).2 ≤ _
    have h1 : pairs.length * (90 * L ^ 2 + 1) ≤ m ^ 2 * (95 * L ^ 2) :=
      Nat.mul_le_mul hp_len (by nlinarith only [hLsq])
    have h2 : m ^ 2 * (95 * L ^ 2) = 95 * m ^ 2 * L ^ 2 := by ring
    omega

/-- Executable algorithm for `prop:greedy_tree_skip` (`main.tex:946-953`): given `m` pairwise
overlapping active intervals `I : Fin m → Interval α` and `GreedyETT` `g`, computes
`(G_out, k_out, I_*)` in `O(m² log² nextId + m log³ nextId)` visits.
* When `I_* = some Kstar`, `G_out = NextG^{k_out}(I)` is the first state reaching `Kstar`.
* When `I_* = none`, `G_out` is the exit state at the end of `P` with count `k_out`. -/
@[expose] def greedyTreeSkipWithCost {m : ℕ} (I : Fin m → Interval α) (g : GreedyETT α) :
    ((Fin m → Slot α) × ℕ × Option (Interval α)) × ℕ :=
  let ancRes := g.earliestCommonAncWithCost I
  let Istar := ancRes.1
  let skipVec : Fin m → (Interval α × ℕ) × ℕ := fun j => g.skipChainWithCost Istar (I j)
  let S_end : Fin m → Slot α := fun j => Slot.real (skipVec j).1.1
  let k_before : ℕ := ∑ j : Fin m, (skipVec j).1.2
  let skipCost : ℕ := ∑ j : Fin m, (skipVec j).2
  match Istar with
  | none => ((S_end, k_before, none), ancRes.2 + skipCost + m + 1)
  | some Kstar =>
    let st := slotStep m S_end Kstar
    ((st.1, k_before + st.2, some Kstar), ancRes.2 + skipCost + 2 * m + 1)

/-- **Corollary (`prop:greedy_tree_skip`, `main.tex:946-953`)**: Under the repaired pairwise-overlap
hypotheses of `lemma_greedy_tree_skip`, `greedyTreeSkipWithCost` computes in
`O(m² log² nextId + m log³ nextId)` visits:
1. `I_* = earliestCommonAnc P I`,
2. when `I_* = some Kstar`, the exact greedy state `G_star` and smallest step count `k_star`
   reaching `Kstar` (equal to `slotSimList` on `L_le_star = {K ∈ P | Imax < K ≤ Kstar}`, with
   `Kstar` and at least one active child `Jp` with `leftmostCompatible P Jp = some Kstar` in
   `G_star`),
3. when `I_* = none`, the exact exit state and count across the entire remaining tail
   `{K ∈ P | Imax < K}`. -/
theorem prop_greedy_tree_skip {P : Finset (Interval α)} {g : GreedyETT α}
    (hr : g.Rep (activeSet P)) {m : ℕ} (hm : 1 ≤ m)
    (I : Fin m → Interval α)
    (hact : ∀ j, I j ∈ activeSet P)
    (hinj : Function.Injective I)
    (hov : ∀ j₁ j₂ : Fin m, Overlaps (I j₁) (I j₂)) :
    let Istar := earliestCommonAnc P I
    let Imax := (Finset.univ.image I).max'
      (Finset.image_nonempty.mpr ⟨⟨0, hm⟩, Finset.mem_univ _⟩)
    let res := greedyTreeSkipWithCost I g
    res.1.2.2 = Istar ∧
    (∀ Kstar, Istar = some Kstar →
      let L_le := (P.filter (fun K => Imax < K ∧ K ≤ Kstar)).sort (· ≤ ·)
      let sim := slotSimList m (fun j => Slot.real (I j)) L_le
      res.1.1 = sim.1 ∧
      res.1.2.1 = sim.2 ∧
      (∃ jK : Fin m, res.1.1 jK = Slot.real Kstar) ∧
      (∃ jP : Fin m, ∃ Jp ∈ activeSet P,
        res.1.1 jP = Slot.real Jp ∧ leftmostCompatible P Jp = some Kstar)) ∧
    (Istar = none →
      let L_tail := (P.filter (fun K => Imax < K)).sort (· ≤ ·)
      let sim := slotSimList m (fun j => Slot.real (I j)) L_tail
      res.1.1 = sim.1 ∧ res.1.2.1 = sim.2) ∧
    res.2 ≤ 100 * m ^ 2 * (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2 +
      90 * m * (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 3 + 2 := by
  classical
  set A := activeSet P
  set Istar := earliestCommonAnc P I
  have hneU : (Finset.univ.image I).Nonempty :=
    Finset.image_nonempty.mpr ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  set Imax := (Finset.univ.image I).max' hneU
  have hIle_max : ∀ j : Fin m, I j ≤ Imax := fun j =>
    Finset.le_max' _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  obtain ⟨jMax, _, hjMax_eq⟩ := Finset.mem_image.mp (Finset.max'_mem _ hneU)
  have hImax_eq : I jMax = Imax := hjMax_eq
  have hImax_act : Imax ∈ A := hImax_eq ▸ hact jMax
  have hI_bef : ∀ j : Fin m, beforeAnc Istar (I j) := by
    intro j Kstar hKstar
    obtain ⟨hKA, ⟨j₁, j₂, hj12, hK1, hK2⟩, _⟩ :=
      earliestCommonAnc_eq_some_iff.mp (show earliestCommonAnc P I = some Kstar from hKstar)
    have hne_one : Kstar ≠ I j₁ ∨ Kstar ≠ I j₂ := by
      by_contra hboth; push Not at hboth
      exact hj12 (hinj (hboth.1.symm.trans hboth.2))
    have hcompat_j : ∃ j₀, (I j₀).finish ≤ Kstar.start := by
      rcases hne_one with hne1 | hne2
      · have hlt := lt_of_le_of_ne (greedyChain_mem_le_self' hK1) hne1.symm
        obtain ⟨a, ha, ha_eq⟩ := List.getElem_of_mem (greedyChain_mem_self' A (I j₁))
        obtain ⟨b, hb, hb_eq⟩ := List.getElem_of_mem hK1
        have hab : a < b := by
          rcases lt_trichotomy a b with h | rfl | h
          · exact h
          · exact absurd (ha_eq.symm.trans hb_eq) (ne_of_lt hlt)
          · have := List.pairwise_iff_getElem.mp (greedyChain_pairwise_lt' A (I j₁)) b a hb ha h
            rw [ha_eq, hb_eq] at this; exact absurd hlt (not_lt_of_gt this)
        have hpw := List.pairwise_iff_getElem.mp (greedyChain_pairwise_compatible A (I j₁))
          a b ha hb hab
        rw [ha_eq, hb_eq] at hpw; exact ⟨j₁, hpw⟩
      · have hlt := lt_of_le_of_ne (greedyChain_mem_le_self' hK2) hne2.symm
        obtain ⟨a, ha, ha_eq⟩ := List.getElem_of_mem (greedyChain_mem_self' A (I j₂))
        obtain ⟨b, hb, hb_eq⟩ := List.getElem_of_mem hK2
        have hab : a < b := by
          rcases lt_trichotomy a b with h | rfl | h
          · exact h
          · exact absurd (ha_eq.symm.trans hb_eq) (ne_of_lt hlt)
          · have := List.pairwise_iff_getElem.mp (greedyChain_pairwise_lt' A (I j₂)) b a hb ha h
            rw [ha_eq, hb_eq] at this; exact absurd hlt (not_lt_of_gt this)
        have hpw := List.pairwise_iff_getElem.mp (greedyChain_pairwise_compatible A (I j₂))
          a b ha hb hab
        rw [ha_eq, hb_eq] at hpw; exact ⟨j₂, hpw⟩
    obtain ⟨j₀, hcomp0⟩ := hcompat_j
    have hov_mj : Imax.start < (I j₀).finish :=
      ((overlaps_iff Imax (I j₀)).mp (hImax_eq ▸ hov jMax j₀)).1
    have hst : Imax.start < Kstar.start := lt_of_lt_of_le hov_mj hcomp0
    have hImax_lt_K : Imax < Kstar := by
      by_contra hle
      have hKle : Kstar ≤ Imax := le_of_not_gt hle
      have hKne : Kstar ≠ Imax := fun h => ne_of_lt hst (congrArg Interval.start h).symm
      exact (mem_activeSet_iff.mp hImax_act).2 Kstar (activeSet_subset P hKA) hKne
        ⟨le_of_lt hst, Interval.finish_le_of_le hKle⟩
    exact lt_of_le_of_lt (hIle_max j) hImax_lt_K
  obtain ⟨hanc_eq, hanc_c⟩ := g.earliestCommonAncWithCost_spec hr I hact
  obtain ⟨hskip1, hskip2⟩ := lemma_greedy_tree_skip hm I hact hinj hov
  have hvec : ∀ j : Fin m,
      (g.skipChainWithCost Istar (I j)).1.1 = skipChainLast P Istar (I j) ∧
      (g.skipChainWithCost Istar (I j)).1.2 = (skipChainPrefix P Istar (I j)).length - 1 ∧
      (g.skipChainWithCost Istar (I j)).2 ≤ 85 * (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 3 :=
    fun j => g.skipChainWithCost_spec hr Istar (hact j) (hI_bef j)
  set L := Nat.log 2 (g.tour.nextId + 2) + 1
  have hL : 1 ≤ L := by omega
  have hLsq : L ≤ L ^ 2 := by nlinarith only [hL]
  have hLcb : L ^ 2 ≤ L ^ 3 := by nlinarith only [hL, hLsq]
  have hsum_cost : ∑ j : Fin m, (g.skipChainWithCost Istar (I j)).2 ≤ 85 * m * L ^ 3 := by
    calc ∑ j : Fin m, (g.skipChainWithCost Istar (I j)).2
        ≤ ∑ _j : Fin m, (85 * L ^ 3) := Finset.sum_le_sum fun j _ => (hvec j).2.2
      _ = m * (85 * L ^ 3) := by simp
      _ = 85 * m * L ^ 3 := by ring
  have hS_fun : (fun j => Slot.real (g.skipChainWithCost Istar (I j)).1.1) =
      (fun j => Slot.real (skipChainLast P Istar (I j))) :=
    funext fun j => congrArg Slot.real (hvec j).1
  have hk_eq : (∑ j : Fin m, (g.skipChainWithCost Istar (I j)).1.2) =
      ∑ j : Fin m, ((skipChainPrefix P Istar (I j)).length - 1) :=
    Finset.sum_congr rfl fun j _ => (hvec j).2.1
  have hanc_cL : (g.earliestCommonAncWithCost I).2 ≤ 95 * m ^ 2 * L ^ 2 + 1 := hanc_c
  dsimp only
  by_cases hnone : Istar = none
  · have hanc_n : (g.earliestCommonAncWithCost I).1 = none := hanc_eq.trans hnone
    have hres_n : greedyTreeSkipWithCost I g =
        ((fun j => Slot.real (g.skipChainWithCost none (I j)).1.1,
          ∑ j : Fin m, (g.skipChainWithCost none (I j)).1.2, none),
          (g.earliestCommonAncWithCost I).2 +
            (∑ j : Fin m, (g.skipChainWithCost none (I j)).2) + m + 1) := by
      unfold greedyTreeSkipWithCost; dsimp only; rw [hanc_n]
    rw [hres_n, ← hnone, hS_fun, hk_eq]
    refine ⟨rfl, fun _ h => (by rw [hnone] at h; cases h), fun _ => ?_, ?_⟩
    · have hfilt_eq : P.filter (fun K => (Finset.image I Finset.univ).max' hneU < K ∧
          beforeAnc none K) =
          P.filter (fun K => (Finset.image I Finset.univ).max' hneU < K) := by
        ext K; simp [beforeAnc_none]
      have hnone' : earliestCommonAnc P I = none := hnone
      rw [hnone', hfilt_eq] at hskip1 hskip2
      dsimp only
      rw [hnone]
      exact ⟨(funext fun j => (hskip1 j).symm), hskip2.symm⟩
    · have hm_le : m ≤ m * L ^ 3 := by
        have h1 : 1 ≤ L ^ 3 := by nlinarith only [hL, hLsq, hLcb]
        exact Nat.le_mul_of_pos_right m (by omega)
      have h100 : 95 * m ^ 2 * L ^ 2 ≤ 100 * m ^ 2 * L ^ 2 := by
        have : 0 ≤ m ^ 2 * L ^ 2 := Nat.zero_le _; nlinarith only [this]
      have h90 : 85 * m * L ^ 3 + m * L ^ 3 ≤ 90 * m * L ^ 3 := by
        have : 0 ≤ m * L ^ 3 := Nat.zero_le _; nlinarith only [this]
      dsimp only
      omega
  · obtain ⟨Kstar, hIs⟩ := Option.ne_none_iff_exists'.mp hnone
    have hanc_s : (g.earliestCommonAncWithCost I).1 = some Kstar := hanc_eq.trans hIs
    have hres_s : greedyTreeSkipWithCost I g =
        let S_end := fun j => Slot.real (g.skipChainWithCost (some Kstar) (I j)).1.1
        let st := slotStep m S_end Kstar
        ((st.1, (∑ j : Fin m, (g.skipChainWithCost (some Kstar) (I j)).1.2) + st.2, some Kstar),
          (g.earliestCommonAncWithCost I).2 +
            (∑ j : Fin m, (g.skipChainWithCost (some Kstar) (I j)).2) + 2 * m + 1) := by
      unfold greedyTreeSkipWithCost; dsimp only; rw [hanc_s]
    rw [hres_s, ← hIs, hS_fun, hk_eq]
    refine ⟨rfl, fun Kstar' hKeq => ?_, fun h => absurd h hnone, ?_⟩
    · rw [hIs, Option.some.injEq] at hKeq; subst hKeq
      obtain ⟨hst_c, hst_K, hst_P⟩ := lemma_greedy_tree_skip_at_star hm I hact hinj hov hIs
      have hK_mem_P : Kstar ∈ P :=
        activeSet_subset P (earliestCommonAnc_eq_some_iff.mp hIs).1
      have hImax_lt_K : Imax < Kstar := by
        have := hI_bef jMax Kstar hIs; exact hImax_eq ▸ this
      have hL_split : (P.filter (fun K => Imax < K ∧ K ≤ Kstar)).sort (· ≤ ·) =
          (P.filter (fun K => Imax < K ∧ beforeAnc (some Kstar) K)).sort (· ≤ ·) ++ [Kstar] := by
        set L1 := (P.filter (fun K => Imax < K ∧ K ≤ Kstar)).sort (· ≤ ·)
        set L2 := (P.filter (fun K => Imax < K ∧ beforeAnc (some Kstar) K)).sort (· ≤ ·)
        have hnd1 : L1.Nodup := Finset.sort_nodup _ _
        have hnd2 : (L2 ++ [Kstar]).Nodup := by
          rw [List.nodup_append]
          refine ⟨Finset.sort_nodup _ _, List.nodup_singleton Kstar, fun x hx y hy heq => ?_⟩
          rw [List.mem_singleton] at hy
          have hxK : x = Kstar := heq.trans hy
          rw [hxK, Finset.mem_sort, Finset.mem_filter] at hx
          exact lt_irrefl _ (hx.2.2 Kstar rfl)
        have hperm : L1.Perm (L2 ++ [Kstar]) :=
          (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x => by
            dsimp only [L1, L2]
            rw [List.mem_append, List.mem_singleton, Finset.mem_sort, Finset.mem_sort,
              Finset.mem_filter, Finset.mem_filter]
            constructor
            · rintro ⟨hxP, hxgt, hxle⟩
              rcases eq_or_lt_of_le hxle with rfl | hxlt
              · exact Or.inr rfl
              · exact Or.inl ⟨hxP, hxgt, fun _ h => by cases h; exact hxlt⟩
            · rintro (⟨hxP, hxgt, hxb⟩ | rfl)
              · exact ⟨hxP, hxgt, le_of_lt (hxb Kstar rfl)⟩
              · exact ⟨hK_mem_P, hImax_lt_K, le_rfl⟩
        have hpw2 : (L2 ++ [Kstar]).Pairwise (· ≤ ·) := by
          rw [List.pairwise_append]
          refine ⟨Finset.pairwise_sort _ _, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
          rw [List.mem_singleton] at hy
          rw [hy]
          rw [Finset.mem_sort, Finset.mem_filter] at hx
          exact le_of_lt (hx.2.2 Kstar rfl)
        exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
          (Finset.pairwise_sort _ _) hpw2
      have hsim_app : ∀ (L₁ L₂ : List (Interval α)) (s : Fin m → Slot α),
          slotSimList m s (L₁ ++ L₂) =
            let r₁ := slotSimList m s L₁
            let r₂ := slotSimList m r₁.1 L₂
            (r₂.1, r₁.2 + r₂.2) := by
        intro L₁ L₂
        induction L₁ with
        | nil => intro s; simp [slotSimList_nil]
        | cons a tl ih =>
          intro s
          simp only [List.cons_append, slotSimList_cons, ih]
          ext1
          · rfl
          · omega
      have hIs' : earliestCommonAnc P I = some Kstar := hIs
      rw [hIs'] at hskip1 hskip2
      have hsim1 : (slotSimList m (fun j => Slot.real (I j))
          ((P.filter (fun K => Imax < K ∧ beforeAnc (some Kstar) K)).sort (· ≤ ·))).1 =
          fun j => Slot.real (skipChainLast P (some Kstar) (I j)) := funext hskip1
      have hskip2' : (slotSimList m (fun j => Slot.real (I j))
          ((P.filter (fun K => Imax < K ∧ beforeAnc (some Kstar) K)).sort (· ≤ ·))).2 =
          ∑ j : Fin m, ((skipChainPrefix P (some Kstar) (I j)).length - 1) := hskip2
      dsimp only
      rw [hIs, hL_split, hsim_app]
      dsimp only
      rw [hsim1, hskip2']
      simp only [slotSimList_cons, slotSimList_nil, add_zero, true_and]
      exact ⟨hst_K, hst_P⟩
    · have hm_le : 2 * m ≤ 2 * m * L ^ 3 := by
        have h1 : 1 ≤ L ^ 3 := by nlinarith only [hL, hLsq, hLcb]
        exact Nat.le_mul_of_pos_right (2 * m) (by omega)
      have h100 : 95 * m ^ 2 * L ^ 2 ≤ 100 * m ^ 2 * L ^ 2 := by
        have : 0 ≤ m ^ 2 * L ^ 2 := Nat.zero_le _; nlinarith only [this]
      have h90 : 85 * m * L ^ 3 + 2 * m * L ^ 3 ≤ 90 * m * L ^ 3 := by
        have : 0 ≤ m * L ^ 3 := Nat.zero_le _; nlinarith only [this]
      dsimp only
      omega

end GreedyLca

end Papers.arxiv_2203_14310
