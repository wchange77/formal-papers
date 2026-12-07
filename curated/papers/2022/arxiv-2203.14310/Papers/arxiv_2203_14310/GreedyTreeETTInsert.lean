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
import Mathlib.Tactic.Linarith

/-!
# Atomic Active-Interval Insertion for `GreedyETT` (§2.2 & Remark 9)

This module proves `GreedyETT.ettInsertActiveWithCost` and `GreedyETT.ettInsertActiveWithCost_spec`:
inserting a new active interval `I ∉ A` (with `activeSet (insert I A) = insert I A`) into a
dynamic Euler-tour greedy tree `GreedyETT` in `O(log² (nextId + 4))` worst-case visits.
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

section GreedyETTInsert

variable {α : Type} [LinearOrder α]

/-- Helper: if `l.getLast? = some a`, then `l = init ++ [a]` for some `init`. -/
private theorem exists_concat_of_getLast? {β : Type} {l : List β} {a : β}
    (h : l.getLast? = some a) : ∃ init, l = init ++ [a] := by
  induction l with
  | nil => simp at h
  | cons x tl ih =>
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at h
      exact ⟨[], by simp [h]⟩
    | cons y tl' =>
      rw [List.getLast?_cons_cons] at h
      obtain ⟨init, hinit⟩ := ih h
      exact ⟨x :: init, by simp [hinit]⟩

/-- Helper: find `(usePrev, cCheck)` and `(insPos, cSlot)` for `ettInsertActiveWithCost`. -/
@[expose] def ettInsertSlotWithCost (I : Interval α) (lcI : Option (Interval α))
    (prev : Option (StartOrd α)) (g : GreedyETT α) : ℕ × ℕ :=
  let (usePrev, cCheck) := match prev with
    | none => (false, 0)
    | some q =>
      if I.start < q.val.finish then
        let lcQ := avlFirstStartGeWithCost q.val.finish g.front
        (decide (lcQ.1 = lcI), lcQ.2)
      else (false, 0)
  let (insPos, cSlot) :=
    if usePrev then
      match prev with
      | none => (0, 0)
      | some q =>
        let fQ := g.ids.findWithCost q.val
        match fQ.1 with
        | none => (0, fQ.2)
        | some (_, qXId) =>
          let rQ := g.tour.rankAndPrefWithCost qXId
          match rQ.1 with
          | none => (0, fQ.2 + rQ.2)
          | some (postQ, _) => (postQ + 1, fQ.2 + rQ.2)
    else
      match lcI with
      | none => (0, 0)
      | some P =>
        let fP := g.ids.findWithCost P
        match fP.1 with
        | none => (0, fP.2)
        | some (pEId, _) =>
          let rP := g.tour.rankAndPrefWithCost pEId
          match rP.1 with
          | none => (0, fP.2 + rP.2)
          | some (preP, _) => (preP + 1, fP.2 + rP.2)
  (insPos, cCheck + cSlot)

/-- Helper: compute the child-range lower bound `qLo` in `ettInsertActiveWithCost`. -/
@[expose] def ettInsertChildLoWithCost (prev : Option (StartOrd α))
    (front : AVLTree (StartOrd α)) : Option (Interval α) × ℕ :=
  match prev with
  | none =>
    let m := avlMinWithCost front
    (m.1.map StartOrd.val, m.2)
  | some q => avlFirstFinishGtWithCost q.val.start front

/-- Helper: move the contiguous child range `[cLo, cHi]` into `[.enter I, .exit I]`. -/
@[expose] def ettInsertMoveChildrenWithCost (eId : ℕ)
    (qLo qHi : Option (Interval α)) (ids1 : AVLMap (Interval α) (ℕ × ℕ))
    (t2 : TrackedSeqAVL (EttToken α)) : TrackedSeqAVL (EttToken α) × ℕ :=
  match qLo, qHi with
  | some cLo, some cHi =>
    if cLo ≤ cHi then
      let fLo := ids1.findWithCost cLo
      let fHi := ids1.findWithCost cHi
      match fLo.1, fHi.1 with
      | some (loEId, _), some (_, hiXId) =>
        let rLo := t2.rankAndPrefWithCost loEId
        let rHi := t2.rankAndPrefWithCost hiXId
        let rI := t2.rankAndPrefWithCost eId
        match rLo.1, rHi.1, rI.1 with
        | some (loIdx, _), some (hiIdx, _), some (preI, _) =>
          let hi := hiIdx + 1
          let dest := if hi ≤ preI then preI + 1 - (hi - loIdx) else preI + 1
          let mv := t2.moveRangeM ettDelta loIdx hi dest
          (mv.1, fLo.2 + fHi.2 + rLo.2 + rHi.2 + rI.2 + mv.2)
        | _, _, _ => (t2, fLo.2 + fHi.2 + rLo.2 + rHi.2 + rI.2)
      | _, _ => (t2, fLo.2 + fHi.2)
    else (t2, 0)
  | _, _ => (t2, 0)

/-- Atomically insert a new active interval `I ∉ A` (with `activeSet (insert I A) = insert I A`)
into `GreedyETT` in `O(log² (nextId + 4))` worst-case visits, increasing `nextId` by `2`. -/
@[expose] def GreedyETT.ettInsertActiveWithCost (I : Interval α) (g : GreedyETT α) :
    GreedyETT α × ℕ :=
  let lcI := avlFirstStartGeWithCost I.finish g.front
  let prev := avlPredWithCost ⟨I⟩ g.front
  let slot := ettInsertSlotWithCost I lcI.1 prev.1 g
  let i1 := g.tour.insertAtM ettDelta slot.1 (.enter I)
  let eId := i1.1.2
  let i2 := i1.1.1.insertAtM ettDelta (slot.1 + 1) (.exit I)
  let xId := i2.1.2
  let ids1 := g.ids.insertWithCost I (eId, xId)
  let qLo := ettInsertChildLoWithCost prev.1 g.front
  let qHi := avlLastFinishLeWithCost I.start g.front
  let mv := ettInsertMoveChildrenWithCost eId qLo.1 qHi.1 ids1.1 i2.1.1
  let f' := AVLTree.insert ⟨I⟩ g.front
  let cF := AVLTree.searchVisits ⟨I⟩ g.front + 1
  (⟨f', mv.1, ids1.1⟩,
    lcI.2 + prev.2 + slot.2 + i1.2 + i2.2 + ids1.2 + qLo.2 + qHi.2 + mv.2 + cF)

/-- Pure list-splicing lemma powering `ettInsertActiveWithCost`. -/
private theorem move_C_into_pair {β : Type} (M L₁ C L₂ : List β) (e x : β) (lo hi preI : ℕ)
    (hcase :
      (∃ X₁ W, X₁ ++ W = L₁ ∧ M = X₁ ++ C ++ W ++ [e, x] ++ L₂ ∧
        lo = X₁.length ∧ hi = lo + C.length ∧ preI = hi + W.length) ∨
      (∃ W X₂, W ++ X₂ = L₂ ∧ M = L₁ ++ [e, x] ++ W ++ C ++ X₂ ∧
        lo = L₁.length + 2 + W.length ∧ hi = lo + C.length ∧ preI = L₁.length)) :
    let pref := (M.take hi).take lo
    let mid := (M.take hi).drop lo
    let suff := M.drop hi
    let rem := pref ++ suff
    let dest := if hi ≤ preI then preI + 1 - (hi - lo) else preI + 1
    rem.take dest ++ mid ++ rem.drop dest = L₁ ++ [e] ++ C ++ [x] ++ L₂ := by
  rcases hcase with ⟨X₁, W, hL1, hM, rfl, rfl, rfl⟩ | ⟨W, X₂, hL2, hM, rfl, rfl, rfl⟩
  · have hle : X₁.length + C.length ≤ X₁.length + C.length + W.length := by omega
    have hM1 : M = (X₁ ++ C) ++ (W ++ [e, x] ++ L₂) := by rw [hM]; simp [List.append_assoc]
    have htk : M.take (X₁.length + C.length) = X₁ ++ C := by
      rw [hM1, ← List.length_append, List.take_left]
    have hdr : M.drop (X₁.length + C.length) = W ++ [e, x] ++ L₂ := by
      rw [hM1, ← List.length_append, List.drop_left]
    have hpref : (M.take (X₁.length + C.length)).take X₁.length = X₁ := by
      rw [htk, List.take_left]
    have hmid : (M.take (X₁.length + C.length)).drop X₁.length = C := by
      rw [htk, List.drop_left]
    have hrem : X₁ ++ (W ++ [e, x] ++ L₂) = (L₁ ++ [e]) ++ (x :: L₂) := by
      rw [← hL1]; simp [List.append_assoc]
    have hdest : (if X₁.length + C.length ≤ X₁.length + C.length + W.length then
        X₁.length + C.length + W.length + 1 - (X₁.length + C.length - X₁.length)
        else X₁.length + C.length + W.length + 1) = (L₁ ++ [e]).length := by
      simp only [hle, ↓reduceIte]; rw [← hL1]; simp; omega
    dsimp only
    rw [hpref, hmid, hdr, hdest, hrem, List.take_left, List.drop_left]
    simp [List.append_assoc]
  · have hnotle : ¬ (L₁.length + 2 + W.length + C.length ≤ L₁.length) := by omega
    have hM1 : M = ((L₁ ++ [e, x] ++ W) ++ C) ++ X₂ := by rw [hM]
    have hlen1 : (L₁ ++ [e, x] ++ W).length = L₁.length + 2 + W.length := by simp; omega
    have htk : M.take (L₁.length + 2 + W.length + C.length) = (L₁ ++ [e, x] ++ W) ++ C := by
      rw [hM1, ← hlen1, ← List.length_append, List.take_left]
    have hdr : M.drop (L₁.length + 2 + W.length + C.length) = X₂ := by
      rw [hM1, ← hlen1, ← List.length_append, List.drop_left]
    have hpref : (M.take (L₁.length + 2 + W.length + C.length)).take (L₁.length + 2 + W.length) =
        L₁ ++ [e, x] ++ W := by
      rw [htk, ← hlen1, List.take_left]
    have hmid : (M.take (L₁.length + 2 + W.length + C.length)).drop (L₁.length + 2 + W.length) =
        C := by
      rw [htk, ← hlen1, List.drop_left]
    have hrem : (L₁ ++ [e, x] ++ W) ++ X₂ = (L₁ ++ [e]) ++ (x :: L₂) := by
      rw [← hL2]; simp [List.append_assoc]
    have hdest : (if L₁.length + 2 + W.length + C.length ≤ L₁.length then
        L₁.length + 1 - (L₁.length + 2 + W.length + C.length - (L₁.length + 2 + W.length))
        else L₁.length + 1) = (L₁ ++ [e]).length := by
      simp only [hnotle, ↓reduceIte]; simp
    dsimp only
    rw [hpref, hmid, hdr, hdest, hrem, List.take_left, List.drop_left]
    simp [List.append_assoc]

/-- Helper 1: predecessor characterization of `avlPredWithCost ⟨I⟩ g.front`. -/
private theorem ettInsert_prev_char {A : Finset (Interval α)} {g : GreedyETT α} (hr : g.Rep A)
    {I : Interval α} (hmono' : activeSet (insert I A) = insert I A) :
    let prev := (avlPredWithCost ⟨I⟩ g.front).1
    (prev = none → ∀ J ∈ A, ¬ J < I) ∧
    (∀ q, prev = some q → q.val ∈ A ∧ q.val < I ∧ ∀ J ∈ A, J < I → J ≤ q.val) := by
  have ⟨_, hfv, hfel, _, _, _, _, _⟩ := hr
  obtain ⟨hprev_none, hprev_some, _⟩ := avlPredWithCost_spec ⟨I⟩ hfv
  have hI_act : I ∈ activeSet (insert I A) := by
    rw [hmono']; exact Finset.mem_insert_self I A
  constructor
  · intro hn J hJA hJI
    have h1 := hprev_none hn ⟨J⟩ (hfel ▸ Finset.mem_image.mpr ⟨J, hJA, rfl⟩)
    have hJ_act : J ∈ activeSet (insert I A) := by
      rw [hmono']; exact Finset.mem_insert_of_mem hJA
    have heq := activeSet_order_equiv hJ_act hI_act
    exact not_lt_of_ge h1 (heq.2.1.mpr (heq.1.mp hJI))
  · intro q hq
    obtain ⟨hq_el, hq_lt, hq_max⟩ := hprev_some q hq
    rw [hfel, Finset.mem_image] at hq_el
    obtain ⟨q', hq'A, hq'eq⟩ := hq_el
    subst hq'eq
    have hq_act : q' ∈ activeSet (insert I A) := by
      rw [hmono']; exact Finset.mem_insert_of_mem hq'A
    have heqI := activeSet_order_equiv hq_act hI_act
    refine ⟨hq'A, heqI.1.mpr (heqI.2.1.mp hq_lt), fun J hJA hJI => ?_⟩
    have hJ_act : J ∈ activeSet (insert I A) := by
      rw [hmono']; exact Finset.mem_insert_of_mem hJA
    have heqJ := activeSet_order_equiv hJ_act hI_act
    have hle := hq_max ⟨J⟩ (hfel ▸ Finset.mem_image.mpr ⟨J, hJA, rfl⟩)
      (heqJ.2.1.mpr (heqJ.1.mp hJI))
    rcases eq_or_lt_of_le hle with h | h
    · cases h; exact le_rfl
    · exact le_of_lt ((hr.order_iff hJA hq'A).mpr h)

/-- Helper 2: exact specification and `O(log² (nextId + 4))` bound for `ettInsertSlotWithCost`. -/
private theorem ettInsert_slot_spec {A : Finset (Interval α)} {g : GreedyETT α} (hr : g.Rep A)
    {I : Interval α} (hmono' : activeSet (insert I A) = insert I A) {L₁ : List (EttToken α)}
    (hslot_prev : ∀ prev ∈ A, prev < I → (∀ J ∈ A, J < I → J ≤ prev) →
      I.start < prev.finish → leftmostCompatible A prev = leftmostCompatible A I →
      ∃ L₁', L₁ = L₁' ++ [.exit prev])
    (hslot_noprev : (∀ prev ∈ A, prev < I → (∀ J ∈ A, J < I → J ≤ prev) →
        ¬ (I.start < prev.finish ∧ leftmostCompatible A prev = leftmostCompatible A I)) →
      match leftmostCompatible A I with
      | none => L₁ = []
      | some P => ∃ L₁', L₁ = L₁' ++ [.enter P]) :
    let lcI := (avlFirstStartGeWithCost I.finish g.front).1
    let prev := (avlPredWithCost ⟨I⟩ g.front).1
    let slot := ettInsertSlotWithCost I lcI prev g
    slot.2 ≤ 15 * (Nat.log 2 (g.tour.nextId + 4) + 1) ^ 2 ∧
    ((L₁ = [] ∧ slot.1 = 0) ∨
     ∃ tok L₁', L₁ = L₁' ++ [tok] ∧ 0 < slot.1 ∧
       (greedyFullTour A)[slot.1 - 1]? = some tok) := by
  have ⟨hmono, hfv, hfel, htv, hmap, hids_v, hids_card, hids_mem⟩ := hr
  have hlcI_eq : (avlFirstStartGeWithCost I.finish g.front).1 = leftmostCompatible A I :=
    avlFirstStartGeWithCost_eq_leftmostCompatible hmono hfv hfel I
  have hprev_char := ettInsert_prev_char hr hmono'
  have hsz := hr.size_le_nextId
  have hfh : g.front.cachedHeight ≤ 2 * Nat.log 2 (g.tour.nextId + 4) := by
    have h1 := avl_cachedHeight_le_two_mul_log hfv
    have h2 : g.front.elements.card ≤ g.tour.nextId := by
      rw [hfel, Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
      exact hr.card_le_nextId
    exact h1.trans (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  have hih : g.ids.cachedHeight ≤ 2 * Nat.log 2 (g.tour.nextId + 4) :=
    hids_v.cachedHeight_le_two_mul_log.trans
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  have hL : 1 ≤ Nat.log 2 (g.tour.nextId + 4) + 1 := by omega
  have hLsq : Nat.log 2 (g.tour.nextId + 4) + 1 ≤ (Nat.log 2 (g.tour.nextId + 4) + 1) ^ 2 := by
    nlinarith only [hL]
  have hlog_sz : Nat.log 2 (g.tour.tree.size + 1) ≤ Nat.log 2 (g.tour.nextId + 4) :=
    Nat.log_mono_right (by omega)
  have hlog_id1 : Nat.log 2 (g.tour.nextId + 1) ≤ Nat.log 2 (g.tour.nextId + 4) :=
    Nat.log_mono_right (by omega)
  have hsq : (2 * Nat.log 2 (g.tour.tree.size + 1) + 1) * (2 * Nat.log 2 (g.tour.nextId + 1) + 1) ≤
      4 * (Nat.log 2 (g.tour.nextId + 4) + 1) ^ 2 := by
    have ha : 2 * Nat.log 2 (g.tour.tree.size + 1) + 1 ≤
        2 * (Nat.log 2 (g.tour.nextId + 4) + 1) := by omega
    have hb : 2 * Nat.log 2 (g.tour.nextId + 1) + 1 ≤
        2 * (Nat.log 2 (g.tour.nextId + 4) + 1) := by omega
    have hm := Nat.mul_le_mul ha hb; nlinarith only [hm]
  dsimp only
  unfold ettInsertSlotWithCost
  cases hp : (avlPredWithCost ⟨I⟩ g.front).1 with
  | none =>
    have hnoprev : ∀ p ∈ A, p < I → (∀ J ∈ A, J < I → J ≤ p) →
        ¬ (I.start < p.finish ∧ leftmostCompatible A p = leftmostCompatible A I) := fun p hpA hpI =>
      False.elim (hprev_char.1 hp p hpA hpI)
    have hnp := hslot_noprev hnoprev
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    cases hlc : (avlFirstStartGeWithCost I.finish g.front).1 with
    | none =>
      have hlc' : leftmostCompatible A I = none := hlcI_eq.symm.trans hlc
      rw [hlc'] at hnp
      exact ⟨Nat.zero_le _, Or.inl ⟨hnp, rfl⟩⟩
    | some P =>
      have hlc' : leftmostCompatible A I = some P := hlcI_eq.symm.trans hlc
      rw [hlc'] at hnp
      obtain ⟨L₁', hL1⟩ := hnp
      have hPA : P ∈ A := leftmostCompatible_mem hlc'
      obtain ⟨pEId, _, hfP, hpE_mem, _⟩ := hids_mem P hPA
      obtain ⟨preP, _, hrP, _, hgetP, _, hcP⟩ := g.tour.rankAndPrefWithCost_spec htv hpE_mem
      have hfcP := (AVLMap.findWithCost_spec P hids_v).2.2
      simp only [hfP, hrP]
      refine ⟨by nlinarith only [hfcP, hih, hcP, hsq, hLsq],
        Or.inr ⟨.enter P, L₁', hL1, by omega, ?_⟩⟩
      simpa using (hmap ▸ getElem?_map_snd hgetP)
  | some q =>
    have hq_info := hprev_char.2 q hp
    dsimp only
    by_cases hst : I.start < q.val.finish
    · have hlcQ_eq := avlFirstStartGeWithCost_eq_leftmostCompatible hmono hfv hfel q.val
      have hlcQ_c := (avlFirstStartGeWithCost_spec hfv q.val.finish).2.2
      simp only [hst, ↓reduceIte]
      by_cases heq_lc : (avlFirstStartGeWithCost q.val.finish g.front).1 =
          (avlFirstStartGeWithCost I.finish g.front).1
      · have hlc_same : leftmostCompatible A q.val = leftmostCompatible A I :=
          hlcQ_eq.symm.trans (heq_lc.trans hlcI_eq)
        obtain ⟨L₁', hL1⟩ := hslot_prev q.val hq_info.1 hq_info.2.1 hq_info.2.2 hst hlc_same
        obtain ⟨_, qXId, hfQ, _, hqX_mem⟩ := hids_mem q.val hq_info.1
        obtain ⟨postQ, _, hrQ, _, hgetQ, _, hcQ⟩ := g.tour.rankAndPrefWithCost_spec htv hqX_mem
        have hfcQ := (AVLMap.findWithCost_spec q.val hids_v).2.2
        simp only [heq_lc, decide_true, ↓reduceIte, hfQ, hrQ]
        refine ⟨by nlinarith only [hlcQ_c, hfh, hfcQ, hih, hcQ, hsq, hLsq],
          Or.inr ⟨.exit q.val, L₁', hL1, by omega, ?_⟩⟩
        simpa using (hmap ▸ getElem?_map_snd hgetQ)
      · have hnoprev : ∀ p ∈ A, p < I → (∀ J ∈ A, J < I → J ≤ p) →
            ¬ (I.start < p.finish ∧ leftmostCompatible A p = leftmostCompatible A I) := by
          intro p hpA hpI hpmax ⟨_, hlc_same⟩
          have hqp : p = q.val := le_antisymm (hq_info.2.2 p hpA hpI)
            (hpmax q.val hq_info.1 hq_info.2.1)
          rw [hqp] at hlc_same
          exact heq_lc (hlcQ_eq.trans (hlc_same.trans hlcI_eq.symm))
        have hnp := hslot_noprev hnoprev
        simp only [heq_lc, decide_false, Bool.false_eq_true, ↓reduceIte]
        cases hlc : (avlFirstStartGeWithCost I.finish g.front).1 with
        | none =>
          have hlc' : leftmostCompatible A I = none := hlcI_eq.symm.trans hlc
          rw [hlc'] at hnp
          exact ⟨by nlinarith only [hlcQ_c, hfh, hLsq], Or.inl ⟨hnp, rfl⟩⟩
        | some P =>
          have hlc' : leftmostCompatible A I = some P := hlcI_eq.symm.trans hlc
          rw [hlc'] at hnp
          obtain ⟨L₁', hL1⟩ := hnp
          have hPA : P ∈ A := leftmostCompatible_mem hlc'
          obtain ⟨pEId, _, hfP, hpE_mem, _⟩ := hids_mem P hPA
          obtain ⟨preP, _, hrP, _, hgetP, _, hcP⟩ := g.tour.rankAndPrefWithCost_spec htv hpE_mem
          have hfcP := (AVLMap.findWithCost_spec P hids_v).2.2
          simp only [hfP, hrP]
          refine ⟨by nlinarith only [hlcQ_c, hfh, hfcP, hih, hcP, hsq, hLsq],
            Or.inr ⟨.enter P, L₁', hL1, by omega, ?_⟩⟩
          simpa using (hmap ▸ getElem?_map_snd hgetP)
    · have hnoprev : ∀ p ∈ A, p < I → (∀ J ∈ A, J < I → J ≤ p) →
          ¬ (I.start < p.finish ∧ leftmostCompatible A p = leftmostCompatible A I) := by
        intro p hpA hpI hpmax ⟨hpst, _⟩
        have hqp : p = q.val := le_antisymm (hq_info.2.2 p hpA hpI)
          (hpmax q.val hq_info.1 hq_info.2.1)
        exact hst (hqp ▸ hpst)
      have hnp := hslot_noprev hnoprev
      simp only [hst, ↓reduceIte, Bool.false_eq_true, zero_add]
      cases hlc : (avlFirstStartGeWithCost I.finish g.front).1 with
      | none =>
        have hlc' : leftmostCompatible A I = none := hlcI_eq.symm.trans hlc
        rw [hlc'] at hnp
        exact ⟨Nat.zero_le _, Or.inl ⟨hnp, rfl⟩⟩
      | some P =>
        have hlc' : leftmostCompatible A I = some P := hlcI_eq.symm.trans hlc
        rw [hlc'] at hnp
        obtain ⟨L₁', hL1⟩ := hnp
        have hPA : P ∈ A := leftmostCompatible_mem hlc'
        obtain ⟨pEId, _, hfP, hpE_mem, _⟩ := hids_mem P hPA
        obtain ⟨preP, _, hrP, _, hgetP, _, hcP⟩ := g.tour.rankAndPrefWithCost_spec htv hpE_mem
        have hfcP := (AVLMap.findWithCost_spec P hids_v).2.2
        simp only [hfP, hrP]
        refine ⟨by nlinarith only [hfcP, hih, hcP, hsq, hLsq],
          Or.inr ⟨.enter P, L₁', hL1, by omega, ?_⟩⟩
        simpa using (hmap ▸ getElem?_map_snd hgetP)

/-- Helper 3: characterize `qLo` and `qHi` as the head and last elements of
`greedyChildren (insert I A) I`. -/
private theorem ettInsert_children_bounds {A : Finset (Interval α)} {g : GreedyETT α}
    (hr : g.Rep A) {I : Interval α} (hInot : I ∉ A)
    (hmono' : activeSet (insert I A) = insert I A) :
    let prev := (avlPredWithCost ⟨I⟩ g.front).1
    let qLo := ettInsertChildLoWithCost prev g.front
    let qHi := avlLastFinishLeWithCost I.start g.front
    qLo.2 ≤ g.front.cachedHeight + 1 ∧
    qHi.2 ≤ g.front.cachedHeight + 1 ∧
    (∀ cLo cHi, qLo.1 = some cLo → qHi.1 = some cHi → cLo ≤ cHi →
      cLo ∈ A ∧ cHi ∈ A ∧
      (greedyChildren (insert I A) I).head? = some cLo ∧
      (greedyChildren (insert I A) I).getLast? = some cHi) ∧
    ((∀ cLo cHi, qLo.1 = some cLo → qHi.1 = some cHi → ¬ cLo ≤ cHi) →
      greedyChildren (insert I A) I = []) := by
  have ⟨hmono, hfv, hfel, _, _, _, _, _⟩ := hr
  have hprev_char := ettInsert_prev_char hr hmono'
  dsimp only at hprev_char ⊢
  generalize hprev_eq : (avlPredWithCost ⟨I⟩ g.front).1 = prev
  rw [hprev_eq] at hprev_char
  clear hprev_eq
  have hqLo_c : (ettInsertChildLoWithCost prev g.front).2 ≤ g.front.cachedHeight + 1 := by
    dsimp only [ettInsertChildLoWithCost]
    cases prev with
    | none => exact (avlMinWithCost_spec hfv).2.2
    | some q => exact (avlFirstFinishGtWithCost_spec hfv hr.front_finish_mono q.val.start).2.2
  have hqHi_c : (avlLastFinishLeWithCost I.start g.front).2 ≤ g.front.cachedHeight + 1 :=
    (avlLastFinishLeWithCost_spec hfv hr.front_finish_mono I.start).2.2
  have hchild_iff : ∀ c, c ∈ greedyChildren (insert I A) I ↔
      c ∈ A ∧ c.finish ≤ I.start ∧
      (Option.elim prev True (fun q => q.val.start < c.finish)) := by
    intro c
    rw [mem_greedyChildren_insert_iff hmono' hInot c]
    cases prev with
    | none =>
      constructor
      · rintro ⟨hcA, hcf, _⟩; exact ⟨hcA, hcf, trivial⟩
      · rintro ⟨hcA, hcf, _⟩
        exact ⟨hcA, hcf, fun J hJA hJI => False.elim (hprev_char.1 rfl J hJA hJI)⟩
    | some q =>
      have hq_info := hprev_char.2 q rfl
      constructor
      · rintro ⟨hcA, hcf, hall⟩
        exact ⟨hcA, hcf, hall q.val hq_info.1 hq_info.2.1⟩
      · rintro ⟨hcA, hcf, hqlt⟩
        refine ⟨hcA, hcf, fun J hJA hJI => ?_⟩
        have hle := hq_info.2.2 J hJA hJI
        have hst : J.start ≤ q.val.start := by
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact le_rfl
          · have hJa : J ∈ activeSet A := by rw [hmono]; exact hJA
            have hqa : q.val ∈ activeSet A := by rw [hmono]; exact hq_info.1
            exact le_of_lt ((activeSet_order_equiv hJa hqa).1.mp hlt)
        exact lt_of_le_of_lt hst hqlt
  have hqLo_spec :
      ((ettInsertChildLoWithCost prev g.front).1 = none → ∀ c ∈ A,
        ¬ (Option.elim prev True (fun q => q.val.start < c.finish))) ∧
      (∀ cLo, (ettInsertChildLoWithCost prev g.front).1 = some cLo → cLo ∈ A ∧
        (Option.elim prev True (fun q => q.val.start < cLo.finish)) ∧
        ∀ c ∈ A, (Option.elim prev True (fun q => q.val.start < c.finish)) → cLo ≤ c) := by
    dsimp only [ettInsertChildLoWithCost]
    cases prev with
    | none =>
      obtain ⟨hmn, hms, _⟩ := avlMinWithCost_spec hfv
      constructor
      · intro hnone c hcA _
        cases hm : (avlMinWithCost g.front).1 with
        | none =>
          have hemp := hmn.mp hm
          rw [hfel] at hemp
          exact Finset.notMem_empty (StartOrd.mk c)
            (hemp ▸ Finset.mem_image.mpr ⟨c, hcA, rfl⟩)
        | some _ => rw [hm] at hnone; cases hnone
      · intro cLo hm
        cases hmv : (avlMinWithCost g.front).1 with
        | none => rw [hmv] at hm; cases hm
        | some s =>
          rw [hmv] at hm; simp only [Option.map_some, Option.some.injEq] at hm
          obtain ⟨hs_el, hs_min⟩ := hms s hmv
          rw [hfel, Finset.mem_image] at hs_el
          obtain ⟨x, hxA, hxeq⟩ := hs_el
          subst hxeq; cases hm
          refine ⟨hxA, trivial, fun c hcA _ => ?_⟩
          have hle := hs_min ⟨c⟩ (hfel ▸ Finset.mem_image.mpr ⟨c, hcA, rfl⟩)
          rcases eq_or_lt_of_le hle with h | h
          · cases h; exact le_rfl
          · exact le_of_lt ((hr.order_iff hxA hcA).mpr h)
    | some q =>
      obtain ⟨hfn, hfs, _⟩ := avlFirstFinishGtWithCost_spec hfv hr.front_finish_mono q.val.start
      constructor
      · intro hnone c hcA hlt
        exact not_lt_of_ge (hfn.mp hnone ⟨c⟩ (hfel ▸ Finset.mem_image.mpr ⟨c, hcA, rfl⟩)) hlt
      · intro cLo hm
        obtain ⟨hm_el, hm_gt, hm_min⟩ := hfs cLo hm
        rw [hfel, Finset.mem_image] at hm_el
        obtain ⟨x, hxA, hxeq⟩ := hm_el
        cases hxeq
        refine ⟨hxA, hm_gt, fun c hcA hlt => ?_⟩
        have hle := hm_min ⟨c⟩ (hfel ▸ Finset.mem_image.mpr ⟨c, hcA, rfl⟩) hlt
        rcases eq_or_lt_of_le hle with h | h
        · cases h; exact le_rfl
        · exact le_of_lt ((hr.order_iff hxA hcA).mpr h)
  obtain ⟨hhi_none, hhi_some, _⟩ := avlLastFinishLeWithCost_spec hfv hr.front_finish_mono I.start
  have hqHi_spec :
      ((avlLastFinishLeWithCost I.start g.front).1 = none → ∀ c ∈ A, ¬ c.finish ≤ I.start) ∧
      (∀ cHi, (avlLastFinishLeWithCost I.start g.front).1 = some cHi →
        cHi ∈ A ∧ cHi.finish ≤ I.start ∧
        ∀ c ∈ A, c.finish ≤ I.start → c ≤ cHi) := by
    constructor
    · intro hn c hcA hle
      exact not_le_of_gt (hhi_none.mp hn ⟨c⟩ (hfel ▸ Finset.mem_image.mpr ⟨c, hcA, rfl⟩)) hle
    · intro cHi hm
      obtain ⟨hm_el, hm_le, hm_max⟩ := hhi_some cHi hm
      rw [hfel, Finset.mem_image] at hm_el
      obtain ⟨x, hxA, hxeq⟩ := hm_el
      cases hxeq
      refine ⟨hxA, hm_le, fun c hcA hle => ?_⟩
      have hle' := hm_max ⟨c⟩ (hfel ▸ Finset.mem_image.mpr ⟨c, hcA, rfl⟩) hle
      rcases eq_or_lt_of_le hle' with h | h
      · cases h; exact le_rfl
      · exact le_of_lt ((hr.order_iff hcA hxA).mpr h)
  refine ⟨hqLo_c, hqHi_c, ?_, ?_⟩
  · intro cLo cHi hLo hHi hle
    obtain ⟨hLoA, hLo_lb, hLo_min⟩ := hqLo_spec.2 cLo hLo
    obtain ⟨hHiA, hHi_ub, hHi_max⟩ := hqHi_spec.2 cHi hHi
    have hLo_ub : cLo.finish ≤ I.start := le_trans (Interval.finish_le_of_le hle) hHi_ub
    have hHi_lb : Option.elim prev True (fun q => q.val.start < cHi.finish) := by
      cases prev with
      | none => trivial
      | some q =>
        exact lt_of_lt_of_le hLo_lb (Interval.finish_le_of_le hle)
    have hLo_mem : cLo ∈ greedyChildren (insert I A) I :=
      (hchild_iff cLo).mpr ⟨hLoA, hLo_ub, hLo_lb⟩
    have hHi_mem : cHi ∈ greedyChildren (insert I A) I :=
      (hchild_iff cHi).mpr ⟨hHiA, hHi_ub, hHi_lb⟩
    have hpw := greedyChildren_pairwise_lt (insert I A) I
    refine ⟨hLoA, hHiA, ?_, ?_⟩
    · cases hch : greedyChildren (insert I A) I with
      | nil => rw [hch] at hLo_mem; cases hLo_mem
      | cons hd tl =>
        simp only [List.head?_cons, Option.some.injEq]
        rw [hch] at hLo_mem hpw
        have hhd_mem : hd ∈ greedyChildren (insert I A) I := by rw [hch]; simp
        obtain ⟨hhdA, _, hhd_lb⟩ := (hchild_iff hd).mp hhd_mem
        have h1 : cLo ≤ hd := hLo_min hd hhdA hhd_lb
        rcases List.mem_cons.mp hLo_mem with rfl | htl
        · rfl
        · exact absurd h1 (not_le_of_gt ((List.pairwise_cons.mp hpw).1 cLo htl))
    · cases hch : (greedyChildren (insert I A) I).getLast? with
      | none =>
        rw [List.getLast?_eq_none_iff] at hch
        rw [hch] at hHi_mem; cases hHi_mem
      | some lst =>
        simp only [Option.some.injEq]
        have hlst_mem : lst ∈ greedyChildren (insert I A) I := List.mem_of_getLast? hch
        obtain ⟨hlstA, hlst_ub, _⟩ := (hchild_iff lst).mp hlst_mem
        have h1 : lst ≤ cHi := hHi_max lst hlstA hlst_ub
        obtain ⟨init, hinit⟩ := exists_concat_of_getLast? hch
        rw [hinit] at hHi_mem hpw
        rcases List.mem_append.mp hHi_mem with hin | hlast
        · have hlt := (List.pairwise_append.mp hpw).2.2 cHi hin lst (List.mem_singleton_self _)
          exact absurd h1 (not_le_of_gt hlt)
        · exact (List.mem_singleton.mp hlast).symm
  · intro hno
    cases hch : greedyChildren (insert I A) I with
    | nil => rfl
    | cons c _ =>
      have hc_mem : c ∈ greedyChildren (insert I A) I := by rw [hch]; simp
      obtain ⟨hcA, hcub, hclb⟩ := (hchild_iff c).mp hc_mem
      cases hLo : (ettInsertChildLoWithCost prev g.front).1 with
      | none => exact False.elim (hqLo_spec.1 hLo c hcA hclb)
      | some cLo =>
        cases hHi : (avlLastFinishLeWithCost I.start g.front).1 with
        | none => exact False.elim (hqHi_spec.1 hHi c hcA hcub)
        | some cHi =>
          have h1 := (hqLo_spec.2 cLo hLo).2.2 c hcA hclb
          have h2 := (hqHi_spec.2 cHi hHi).2.2 c hcA hcub
          exact False.elim (hno cLo cHi hLo hHi (le_trans h1 h2))

/-- Helper 4: structural decomposition of `xs.take insPos ++ [(eId, .enter I), (xId, .exit I)] ++
xs.drop insPos` relative to `(L₁, C_tour, L₂)`. -/
private theorem ettInsert_pair_decomp {A : Finset (Interval α)} {I : Interval α}
    {xs : List (ℕ × EttToken α)} (hmap : xs.map Prod.snd = greedyFullTour A)
    {L₁ C_tour L₂ : List (EttToken α)} {insPos eId xId : ℕ}
    (hA_eq : match activeSucc (insert I A) I with
      | none => greedyFullTour A = C_tour ++ (L₁ ++ L₂)
      | some S =>
        ∃ U V, L₁ ++ L₂ = U ++ [.enter S] ++ V ∧
          greedyFullTour A = U ++ [.enter S] ++ C_tour ++ V)
    (hpos : (L₁ = [] ∧ insPos = 0) ∨
      ∃ tok L₁', L₁ = L₁' ++ [tok] ∧ 0 < insPos ∧
        (greedyFullTour A)[insPos - 1]? = some tok) :
    let M := xs.take insPos ++ [(eId, EttToken.enter I), (xId, EttToken.exit I)] ++ xs.drop insPos
    (C_tour = [] ∧ M.map Prod.snd = L₁ ++ [.enter I] ++ C_tour ++ [.exit I] ++ L₂) ∨
    (C_tour ≠ [] ∧
      ∃ (X₁ W : List (ℕ × EttToken α)),
        (X₁ ++ W).map Prod.snd = L₁ ∧
        ∃ (Cm L₂t : List (ℕ × EttToken α)),
          Cm.map Prod.snd = C_tour ∧ L₂t.map Prod.snd = L₂ ∧
          M = X₁ ++ Cm ++ W ++ [(eId, EttToken.enter I), (xId, EttToken.exit I)] ++ L₂t) ∨
    (C_tour ≠ [] ∧
      ∃ (L₁t W Cm X₂ : List (ℕ × EttToken α)),
        L₁t.map Prod.snd = L₁ ∧ Cm.map Prod.snd = C_tour ∧ (W ++ X₂).map Prod.snd = L₂ ∧
        M = L₁t ++ [(eId, EttToken.enter I), (xId, EttToken.exit I)] ++ W ++ Cm ++ X₂) := by
  intro M
  have hM_map : M.map Prod.snd =
      (greedyFullTour A).take insPos ++ [.enter I, .exit I] ++ (greedyFullTour A).drop insPos := by
    simp only [M, List.map_append, List.map_take, List.map_drop, hmap]; rfl
  have hsplit_tag : ∀ (l : List (ℕ × EttToken α)) (A1 A2 : List (EttToken α)),
      l.map Prod.snd = A1 ++ A2 →
      ∃ T1 T2, l = T1 ++ T2 ∧ T1.map Prod.snd = A1 ∧ T2.map Prod.snd = A2 := by
    intro l A1 A2 h
    refine ⟨l.take A1.length, l.drop A1.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
    · rw [List.map_take, h, List.take_left]
    · rw [List.map_drop, h, List.drop_left]
  have hpos_rel :
      (greedyFullTour A = C_tour ++ (L₁ ++ L₂) ∧
        ((L₁ = [] ∧ insPos = 0) ∨ (L₁ ≠ [] ∧ insPos = C_tour.length + L₁.length))) ∨
      (∃ U V S, L₁ ++ L₂ = U ++ [.enter S] ++ V ∧
        greedyFullTour A = U ++ [.enter S] ++ C_tour ++ V ∧
        ((insPos = L₁.length ∧ L₁.length ≤ U.length + 1) ∨
         (insPos = L₁.length + C_tour.length ∧ U.length + 1 < L₁.length))) := by
    cases hsu : activeSucc (insert I A) I with
    | none =>
      rw [hsu] at hA_eq
      left
      refine ⟨hA_eq, ?_⟩
      rcases hpos with ⟨hL1, h0⟩ | ⟨tok, L₁', hL1, hgt, hget⟩
      · exact Or.inl ⟨hL1, h0⟩
      · right
        refine ⟨by rw [hL1]; simp, ?_⟩
        have htok_at : (greedyFullTour A)[C_tour.length + L₁'.length]? = some tok := by
          have h1 : greedyFullTour A = (C_tour ++ L₁') ++ (tok :: L₂) := by
            rw [hA_eq, hL1]; simp [List.append_assoc]
          have hlen : (C_tour ++ L₁').length = C_tour.length + L₁'.length := List.length_append
          rw [h1, ← hlen, List.getElem?_append_right le_rfl]; simp
        have heq := idx_unique_of_nodup (greedyFullTour_nodup A) hget htok_at
        rw [hL1]; simp; omega
    | some S =>
      rw [hsu] at hA_eq
      obtain ⟨U, V, hUV, hfull⟩ := hA_eq
      right
      refine ⟨U, V, S, hUV, hfull, ?_⟩
      rcases hpos with ⟨hL1, h0⟩ | ⟨tok, L₁', hL1, hgt, hget⟩
      · left; rw [hL1]; simp [h0]
      · by_cases hle : L₁.length ≤ U.length + 1
        · left
          refine ⟨?_, hle⟩
          have hL1_lt : L₁'.length < U.length + 1 := by rw [hL1] at hle; simp at hle; omega
          have htok_at : (greedyFullTour A)[L₁'.length]? = some tok := by
            have h1 : (L₁ ++ L₂)[L₁'.length]? = some tok := by
              rw [hL1, List.append_assoc, List.getElem?_append_right le_rfl]; simp
            have hlenU : (U ++ [EttToken.enter S]).length = U.length + 1 := by simp
            rw [hUV, List.getElem?_append_left (by omega)] at h1
            have hfull1 : greedyFullTour A = (U ++ [EttToken.enter S]) ++ (C_tour ++ V) := by
              rw [hfull]; simp [List.append_assoc]
            rw [hfull1, List.getElem?_append_left (by omega)]
            exact h1
          have heq := idx_unique_of_nodup (greedyFullTour_nodup A) hget htok_at
          rw [hL1]; simp; omega
        · right
          have hgtU : U.length + 1 < L₁.length := lt_of_not_ge hle
          refine ⟨?_, hgtU⟩
          have htok_at : (greedyFullTour A)[L₁'.length + C_tour.length]? = some tok := by
            have h1 : (L₁ ++ L₂)[L₁'.length]? = some tok := by
              rw [hL1, List.append_assoc, List.getElem?_append_right le_rfl]; simp
            have hge' : U.length + 1 ≤ L₁'.length := by rw [hL1] at hgtU; simp at hgtU; omega
            have hlenU : (U ++ [EttToken.enter S]).length = U.length + 1 := by simp
            rw [hUV, List.getElem?_append_right (by omega)] at h1
            have hlenUC : (U ++ [EttToken.enter S] ++ C_tour).length =
                U.length + 1 + C_tour.length := by simp; omega
            rw [hfull, List.getElem?_append_right (by omega)]
            have hsub : L₁'.length + C_tour.length - (U ++ [EttToken.enter S] ++ C_tour).length =
                L₁'.length - (U ++ [EttToken.enter S]).length := by omega
            rw [hsub]; exact h1
          have heq := idx_unique_of_nodup (greedyFullTour_nodup A) hget htok_at
          rw [hL1]; simp; omega
  by_cases hCnil : C_tour = []
  · left
    refine ⟨hCnil, ?_⟩
    rcases hpos_rel with ⟨hA0, ⟨hL1, h0⟩ | ⟨_, hisc⟩⟩ | ⟨U, V, S, hUV, hfull, h1 | h2⟩
    · rw [hCnil, hL1, List.nil_append, List.nil_append] at hA0
      rw [hM_map, h0, hL1, hCnil, hA0]; simp
    · rw [hM_map, hisc, hCnil, List.length_nil, Nat.zero_add, hA0, hCnil, List.nil_append,
        List.take_left, List.drop_left]
      simp [List.append_assoc]
    · rw [hM_map, h1.1, hfull, hCnil, List.append_nil, ← hUV, List.take_left, List.drop_left]
      simp [List.append_assoc]
    · rw [hM_map, h2.1, hCnil, List.length_nil, Nat.add_zero, hfull, hCnil, List.append_nil,
        ← hUV, List.take_left, List.drop_left]
      simp [List.append_assoc]
  · right
    rcases hpos_rel with ⟨hA0, ⟨hL1, h0⟩ | ⟨_, hisc⟩⟩ | ⟨U, V, S, hUV, hfull, h1 | h2⟩
    · right
      obtain ⟨Cm, L₂t, hxs, hCm, hL2t⟩ := hsplit_tag xs C_tour L₂
        (by rw [hmap, hA0, hL1, List.nil_append])
      refine ⟨hCnil, [], [], Cm, L₂t, by simp [hL1], hCm, by simp [hL2t], ?_⟩
      simp only [M, h0, List.take_zero, List.drop_zero, hxs]; simp
    · left
      obtain ⟨Cm, R12, hxs1, hCm, hR12⟩ := hsplit_tag xs C_tour (L₁ ++ L₂) (by rw [hmap, hA0])
      obtain ⟨L₁t, L₂t, hR, hL1t, hL2t⟩ := hsplit_tag R12 L₁ L₂ hR12
      have hlenC : Cm.length = C_tour.length := by rw [← hCm, List.length_map]
      have hlenL1 : L₁t.length = L₁.length := by rw [← hL1t, List.length_map]
      refine ⟨hCnil, [], L₁t, by simp [hL1t], Cm, L₂t, hCm, hL2t, ?_⟩
      simp only [M, hxs1, hR, hisc]
      rw [← hlenC, ← hlenL1, ← List.append_assoc, ← List.length_append, List.take_left,
        List.drop_left]
      simp [List.append_assoc]
    · right
      set W₀ := (U ++ [EttToken.enter S]).drop L₁.length
      have hlenUS : (U ++ [EttToken.enter S]).length = U.length + 1 := by simp
      have hUS_eq : U ++ [EttToken.enter S] = L₁ ++ W₀ := by
        have htk : (U ++ [EttToken.enter S]).take L₁.length = L₁ := by
          have := congrArg (List.take L₁.length) hUV
          rw [List.take_left, List.take_append_of_le_length (by omega)] at this
          exact this.symm
        conv_lhs => rw [← List.take_append_drop L₁.length (U ++ [EttToken.enter S]), htk]
      have hL2_eq : L₂ = W₀ ++ V := by
        have := congrArg (List.drop L₁.length) hUV
        rw [List.drop_left, List.drop_append_of_le_length (by omega)] at this
        exact this
      have hfull' : greedyFullTour A = L₁ ++ (W₀ ++ (C_tour ++ V)) := by
        rw [hfull, hUS_eq]; simp [List.append_assoc]
      obtain ⟨L₁t, R1, hxs1, hL1t, hR1⟩ := hsplit_tag xs L₁ _ (hmap.trans hfull')
      obtain ⟨Wt, R2, hR1e, hWt, hR2⟩ := hsplit_tag R1 W₀ _ hR1
      obtain ⟨Cm, Vt, hR2e, hCm, hVt⟩ := hsplit_tag R2 C_tour V hR2
      have hlenL1 : L₁t.length = L₁.length := by rw [← hL1t, List.length_map]
      refine ⟨hCnil, L₁t, Wt, Cm, Vt, hL1t, hCm, by rw [List.map_append, hWt, hVt, hL2_eq], ?_⟩
      simp only [M, hxs1, hR1e, hR2e, h1.1]
      rw [← hlenL1, List.take_left, List.drop_left]
      simp [List.append_assoc]
    · left
      set W₀ := L₁.drop (U.length + 1)
      have hL1_eq : L₁ = (U ++ [EttToken.enter S]) ++ W₀ := by
        have htk : L₁.take (U.length + 1) = U ++ [EttToken.enter S] := by
          have := congrArg (List.take (U.length + 1)) hUV
          rw [List.take_append_of_le_length (by omega), List.take_left' (by simp)] at this
          exact this
        conv_lhs => rw [← List.take_append_drop (U.length + 1) L₁, htk]
      have hV_eq : V = W₀ ++ L₂ := by
        have := congrArg (List.drop (U.length + 1)) hUV
        rw [List.drop_append_of_le_length (by omega), List.drop_left' (by simp)] at this
        exact this.symm
      have hfull' : greedyFullTour A = (U ++ [EttToken.enter S]) ++ (C_tour ++ (W₀ ++ L₂)) := by
        rw [hfull, hV_eq]; simp [List.append_assoc]
      obtain ⟨X₁, R1, hxs1, hX1, hR1⟩ :=
        hsplit_tag xs (U ++ [EttToken.enter S]) _ (hmap.trans hfull')
      obtain ⟨Cm, R2, hR1e, hCm, hR2⟩ := hsplit_tag R1 C_tour _ hR1
      obtain ⟨Wt, L₂t, hR2e, hWt, hL2t⟩ := hsplit_tag R2 W₀ L₂ hR2
      have hlenX1 : X₁.length = U.length + 1 := by rw [← List.length_map Prod.snd, hX1]; simp
      have hlenC : Cm.length = C_tour.length := by rw [← hCm, List.length_map]
      have hlenW : Wt.length = W₀.length := by rw [← hWt, List.length_map]
      have hlenL1 : L₁.length = U.length + 1 + W₀.length := by
        have := congrArg List.length hL1_eq; simp at this; omega
      have hlen_pre : (X₁ ++ Cm ++ Wt).length = L₁.length + C_tour.length := by
        simp [hlenX1, hlenC, hlenW, hlenL1]; omega
      refine ⟨hCnil, X₁, Wt, by rw [List.map_append, hX1, hWt, hL1_eq], Cm, L₂t, hCm, hL2t, ?_⟩
      simp only [M, hxs1, hR1e, hR2e, h2.1]
      have heq_xs : X₁ ++ (Cm ++ (Wt ++ L₂t)) = (X₁ ++ Cm ++ Wt) ++ L₂t := by
        simp [List.append_assoc]
      rw [heq_xs, ← hlen_pre, List.take_left, List.drop_left]

/-- Helper: `moveRangeM` preserves membership of every element in the list. -/
private theorem mem_moveRange {β : Type} (l : List β) (lo hi dest : ℕ) (p : β) (hp : p ∈ l) :
    let rem := (l.take hi).take lo ++ l.drop hi
    p ∈ rem.take dest ++ (l.take hi).drop lo ++ rem.drop dest := by
  intro rem
  have hdecomp : p ∈ rem ∨ p ∈ (l.take hi).drop lo := by
    have h1 := List.take_append_drop hi l
    have h2 := List.take_append_drop lo (l.take hi)
    rw [← h1, List.mem_append] at hp
    rcases hp with htk | hdr
    · rw [← h2, List.mem_append] at htk
      rcases htk with h11 | h12
      · exact Or.inl (List.mem_append_left _ h11)
      · exact Or.inr h12
    · exact Or.inl (List.mem_append_right _ hdr)
  rcases hdecomp with hr1 | hm1
  · rw [← List.take_append_drop dest rem, List.mem_append] at hr1
    simp only [List.mem_append]; tauto
  · simp only [List.mem_append]; exact Or.inl (Or.inr hm1)

/-- Helper 5: exact specification and `O(log² (nextId + 4))` bound for
`ettInsertMoveChildrenWithCost`. -/
private theorem ettInsert_move_spec {A : Finset (Interval α)} {I : Interval α} (_hInot : I ∉ A)
    {eId xId baseN : ℕ} {qLo qHi : Option (Interval α)}
    {ids1 : AVLMap (Interval α) (ℕ × ℕ)} {t2 : TrackedSeqAVL (EttToken α)}
    {L₁ L₂ : List (EttToken α)}
    (hids1_v : ids1.Valid)
    (hids1_card : (AVLMap.keys ids1).card ≤ baseN + 1)
    (ht2_v : t2.Valid ettDelta)
    (ht2_sz : t2.tree.size ≤ baseN + 2)
    (ht2_nid : t2.nextId = baseN + 2)
    (hnd_snd : (t2.tree.toList.map Prod.snd).Nodup)
    (he_mem : (eId, EttToken.enter I) ∈ t2.tree.toList)
    (hids_A : ∀ J ∈ A, ∃ je jx, (ids1.findWithCost J).1 = some (je, jx) ∧
      (je, EttToken.enter J) ∈ t2.tree.toList ∧ (jx, EttToken.exit J) ∈ t2.tree.toList)
    (hdec' : greedyFullTour (insert I A) = L₁ ++ [.enter I] ++
      (greedyChildren (insert I A) I).flatMap (greedySubtreeTour (insert I A)) ++ [.exit I] ++ L₂)
    (hq_bounds :
      (∀ cLo cHi, qLo = some cLo → qHi = some cHi → cLo ≤ cHi →
        cLo ∈ A ∧ cHi ∈ A ∧
        (greedyChildren (insert I A) I).head? = some cLo ∧
        (greedyChildren (insert I A) I).getLast? = some cHi) ∧
      ((∀ cLo cHi, qLo = some cLo → qHi = some cHi → ¬ cLo ≤ cHi) →
        greedyChildren (insert I A) I = []))
    (ht2_struct :
      let C_tour := (greedyChildren (insert I A) I).flatMap (greedySubtreeTour (insert I A))
      (C_tour = [] ∧ t2.tree.toList.map Prod.snd = L₁ ++ [.enter I] ++ C_tour ++ [.exit I] ++ L₂) ∨
      (C_tour ≠ [] ∧
        ∃ (X₁ W : List (ℕ × EttToken α)),
          (X₁ ++ W).map Prod.snd = L₁ ∧
          ∃ (Cm L₂t : List (ℕ × EttToken α)),
            Cm.map Prod.snd = C_tour ∧ L₂t.map Prod.snd = L₂ ∧
            t2.tree.toList = X₁ ++ Cm ++ W ++
              [(eId, EttToken.enter I), (xId, EttToken.exit I)] ++ L₂t) ∨
      (C_tour ≠ [] ∧
        ∃ (L₁t W Cm X₂ : List (ℕ × EttToken α)),
          L₁t.map Prod.snd = L₁ ∧ Cm.map Prod.snd = C_tour ∧ (W ++ X₂).map Prod.snd = L₂ ∧
          t2.tree.toList = L₁t ++
            [(eId, EttToken.enter I), (xId, EttToken.exit I)] ++ W ++ Cm ++ X₂)) :
    let mv := ettInsertMoveChildrenWithCost eId qLo qHi ids1 t2
    mv.1.Valid ettDelta ∧
    mv.1.nextId = baseN + 2 ∧
    mv.1.tree.toList.map Prod.snd = greedyFullTour (insert I A) ∧
    (∀ p, p ∈ t2.tree.toList → p ∈ mv.1.tree.toList) ∧
    mv.2 ≤ 1600 * (Nat.log 2 (baseN + 4) + 1) ^ 2 := by
  set A' := insert I A
  set C_tour := (greedyChildren A' I).flatMap (greedySubtreeTour A')
  have hL : 1 ≤ Nat.log 2 (baseN + 4) + 1 := by omega
  have hLsq : Nat.log 2 (baseN + 4) + 1 ≤ (Nat.log 2 (baseN + 4) + 1) ^ 2 := by
    nlinarith only [hL]
  have hids1_ih : ids1.cachedHeight ≤ 2 * Nat.log 2 (baseN + 4) :=
    hids1_v.cachedHeight_le_two_mul_log.trans
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  have ht2_log1 : Nat.log 2 (t2.tree.size + 1) ≤ Nat.log 2 (baseN + 4) :=
    Nat.log_mono_right (by omega)
  have ht2_log2 : Nat.log 2 (t2.nextId + 1) ≤ Nat.log 2 (baseN + 4) :=
    Nat.log_mono_right (by omega)
  have ht2_log3 : Nat.log 2 (t2.nextId + 2) ≤ Nat.log 2 (baseN + 4) :=
    Nat.log_mono_right (by omega)
  have hsq2 : (2 * Nat.log 2 (t2.tree.size + 1) + 1) * (2 * Nat.log 2 (t2.nextId + 1) + 1) ≤
      4 * (Nat.log 2 (baseN + 4) + 1) ^ 2 := by
    have ha : 2 * Nat.log 2 (t2.tree.size + 1) + 1 ≤ 2 * (Nat.log 2 (baseN + 4) + 1) := by omega
    have hb : 2 * Nat.log 2 (t2.nextId + 1) + 1 ≤ 2 * (Nat.log 2 (baseN + 4) + 1) := by omega
    have hm := Nat.mul_le_mul ha hb; nlinarith only [hm]
  by_cases hnonempty : ∃ cLo cHi, qLo = some cLo ∧ qHi = some cHi ∧ cLo ≤ cHi
  · obtain ⟨cLo, cHi, hLo, hHi, hle⟩ := hnonempty
    obtain ⟨hLoA, hHiA, hhead, hlast⟩ := hq_bounds.1 cLo cHi hLo hHi hle
    have hC_head : C_tour.head? = some (.enter cLo) := by
      cases hch : greedyChildren A' I with
      | nil => rw [hch] at hhead; cases hhead
      | cons hd tl =>
        rw [hch] at hhead; cases hhead
        simp only [C_tour, hch, List.flatMap_cons, greedySubtreeTour_eq A' cLo]
        rfl
    have hC_last : C_tour.getLast? = some (.exit cHi) := by
      obtain ⟨init, hinit⟩ := exists_concat_of_getLast? hlast
      have hct : C_tour = init.flatMap (greedySubtreeTour A') ++
          (EttToken.enter cHi :: (greedyChildren A' cHi).flatMap (greedySubtreeTour A') ++
            [EttToken.exit cHi]) := by
        simp only [C_tour, hinit, List.flatMap_append, List.flatMap_singleton,
          greedySubtreeTour_eq A' cHi]
      rw [hct, ← List.append_assoc, List.getLast?_append_of_ne_nil _ (by simp),
        List.getLast?_singleton]
    have hC_ne : C_tour ≠ [] := by intro h0; rw [h0] at hC_head; cases hC_head
    obtain ⟨loEId, loXId, hfLo, hlo_mem, _⟩ := hids_A cLo hLoA
    obtain ⟨hiEId, hiXId, hfHi, _, hhi_mem⟩ := hids_A cHi hHiA
    obtain ⟨loIdx, _, hrLo, _, hgetLo, _, hcLo⟩ := t2.rankAndPrefWithCost_spec ht2_v hlo_mem
    obtain ⟨hiIdx, _, hrHi, _, hgetHi, _, hcHi⟩ := t2.rankAndPrefWithCost_spec ht2_v hhi_mem
    obtain ⟨preI, _, hrI, _, hgetI, _, hcI⟩ := t2.rankAndPrefWithCost_spec ht2_v he_mem
    set hi := hiIdx + 1
    set dest := if hi ≤ preI then preI + 1 - (hi - loIdx) else preI + 1
    have hmv_spec := t2.moveRangeM_spec ht2_v loIdx hi dest
    rcases hmv_def : t2.moveRangeM ettDelta loIdx hi dest with ⟨mvT, mvC⟩
    dsimp only at hmv_spec
    rw [hmv_def] at hmv_spec
    obtain ⟨hmv_v, hmv_nid, hmv_tl, hmv_c⟩ := hmv_spec
    have hmv_eq : ettInsertMoveChildrenWithCost eId qLo qHi ids1 t2 =
        (mvT, (ids1.findWithCost cLo).2 + (ids1.findWithCost cHi).2 +
          (t2.rankAndPrefWithCost loEId).2 + (t2.rankAndPrefWithCost hiXId).2 +
          (t2.rankAndPrefWithCost eId).2 + mvC) := by
      unfold ettInsertMoveChildrenWithCost
      simp only [hLo, hHi, hle, ↓reduceIte, hfLo, hfHi, hrLo, hrHi, hrI]
      change ((t2.moveRangeM ettDelta loIdx hi dest).1,
        (ids1.findWithCost cLo).2 + (ids1.findWithCost cHi).2 +
          (t2.rankAndPrefWithCost loEId).2 + (t2.rankAndPrefWithCost hiXId).2 +
          (t2.rankAndPrefWithCost eId).2 + (t2.moveRangeM ettDelta loIdx hi dest).2) = _
      rw [hmv_def]
    have hmv_map : mvT.tree.toList.map Prod.snd = greedyFullTour A' := by
      rw [hmv_tl, hdec']
      simp only [List.map_append, List.map_take, List.map_drop]
      exact move_C_into_pair (t2.tree.toList.map Prod.snd) L₁ C_tour L₂ (.enter I) (.exit I)
        loIdx hi preI (by
      rcases ht2_struct with ⟨h0, _⟩ | ⟨_, X₁, W, hL1, Cm, L₂t, hCm, hL2t, hM⟩ |
          ⟨_, L₁t, W, Cm, X₂, hL1t, hCm, hL2, hM⟩
      · exact absurd h0 hC_ne
      · left
        have hM_snd : t2.tree.toList.map Prod.snd =
            X₁.map Prod.snd ++ C_tour ++ W.map Prod.snd ++ [.enter I, .exit I] ++ L₂ := by
          rw [hM]; simp [List.map_append, hCm, hL2t]
        have hlo_eq : loIdx = (X₁.map Prod.snd).length := by
          apply idx_unique_of_nodup hnd_snd (getElem?_map_snd hgetLo)
          have hC_hd : ∃ Ctl, C_tour = .enter cLo :: Ctl := by
            cases hc : C_tour with
            | nil => rw [hc] at hC_head; cases hC_head
            | cons t tl => rw [hc] at hC_head; cases hC_head; exact ⟨tl, rfl⟩
          obtain ⟨Ctl, hCtl⟩ := hC_hd
          rw [hM_snd, hCtl]; simp only [List.append_assoc]
          rw [List.getElem?_append_right le_rfl]; simp
        have hhi_eq : hi = loIdx + C_tour.length := by
          have hhiIdx_eq : hiIdx = (X₁.map Prod.snd).length + C_tour.length - 1 := by
            apply idx_unique_of_nodup hnd_snd (getElem?_map_snd hgetHi)
            obtain ⟨Cinit, hCinit⟩ := exists_concat_of_getLast? hC_last
            have hlen_ci : Cinit.length = C_tour.length - 1 := by rw [hCinit]; simp
            have hM1 : t2.tree.toList.map Prod.snd =
                (X₁.map Prod.snd ++ Cinit) ++
                (.exit cHi :: (W.map Prod.snd ++ [.enter I, .exit I] ++ L₂)) := by
              rw [hM_snd, hCinit]; simp [List.append_assoc]
            have hlen1 : (X₁.map Prod.snd ++ Cinit).length =
                (X₁.map Prod.snd).length + C_tour.length - 1 := by
              rw [List.length_append, hlen_ci]
              have : 1 ≤ C_tour.length := List.length_pos_iff.mpr hC_ne
              omega
            rw [hM1, ← hlen1, List.getElem?_append_right le_rfl]; simp
          have : 1 ≤ C_tour.length := List.length_pos_iff.mpr hC_ne
          omega
        have hpreI_eq : preI = hi + (W.map Prod.snd).length := by
          apply idx_unique_of_nodup hnd_snd (getElem?_map_snd hgetI)
          have hM1 : t2.tree.toList.map Prod.snd =
              (X₁.map Prod.snd ++ C_tour ++ W.map Prod.snd) ++ (.enter I :: .exit I :: L₂) := by
            rw [hM_snd]; simp [List.append_assoc]
          have hlen1 : (X₁.map Prod.snd ++ C_tour ++ W.map Prod.snd).length =
              hi + (W.map Prod.snd).length := by
            simp [hhi_eq, hlo_eq]; omega
          rw [hM1, ← hlen1, List.getElem?_append_right le_rfl]; simp
        exact ⟨X₁.map Prod.snd, W.map Prod.snd, by rw [← List.map_append, hL1], hM_snd,
          hlo_eq, hhi_eq, hpreI_eq⟩
      · right
        have hM_snd : t2.tree.toList.map Prod.snd =
            L₁ ++ [.enter I, .exit I] ++ W.map Prod.snd ++ C_tour ++ X₂.map Prod.snd := by
          rw [hM]; simp [List.map_append, hL1t, hCm]
        have hlo_eq : loIdx = L₁.length + 2 + (W.map Prod.snd).length := by
          apply idx_unique_of_nodup hnd_snd (getElem?_map_snd hgetLo)
          have hC_hd : ∃ Ctl, C_tour = .enter cLo :: Ctl := by
            cases hc : C_tour with
            | nil => rw [hc] at hC_head; cases hC_head
            | cons t tl => rw [hc] at hC_head; cases hC_head; exact ⟨tl, rfl⟩
          obtain ⟨Ctl, hCtl⟩ := hC_hd
          have hM1 : t2.tree.toList.map Prod.snd =
              (L₁ ++ [.enter I, .exit I] ++ W.map Prod.snd) ++
              (.enter cLo :: (Ctl ++ X₂.map Prod.snd)) := by
            rw [hM_snd, hCtl]; simp [List.append_assoc]
          have hlen1 : (L₁ ++ [EttToken.enter I, EttToken.exit I] ++ W.map Prod.snd).length =
              L₁.length + 2 + (W.map Prod.snd).length := by simp; omega
          rw [hM1, ← hlen1, List.getElem?_append_right le_rfl]; simp
        have hhi_eq : hi = loIdx + C_tour.length := by
          have hhiIdx_eq : hiIdx = loIdx + C_tour.length - 1 := by
            apply idx_unique_of_nodup hnd_snd (getElem?_map_snd hgetHi)
            obtain ⟨Cinit, hCinit⟩ := exists_concat_of_getLast? hC_last
            have hlen_ci : Cinit.length = C_tour.length - 1 := by rw [hCinit]; simp
            have hM1 : t2.tree.toList.map Prod.snd =
                (L₁ ++ [.enter I, .exit I] ++ W.map Prod.snd ++ Cinit) ++
                (.exit cHi :: X₂.map Prod.snd) := by
              rw [hM_snd, hCinit]; simp [List.append_assoc]
            have hlen1 : (L₁ ++ [EttToken.enter I, EttToken.exit I] ++
                W.map Prod.snd ++ Cinit).length = loIdx + C_tour.length - 1 := by
              have : 1 ≤ C_tour.length := List.length_pos_iff.mpr hC_ne
              simp [hlo_eq, hlen_ci]; omega
            rw [hM1, ← hlen1, List.getElem?_append_right le_rfl]; simp
          have : 1 ≤ C_tour.length := List.length_pos_iff.mpr hC_ne
          omega
        have hpreI_eq : preI = L₁.length := by
          apply idx_unique_of_nodup hnd_snd (getElem?_map_snd hgetI)
          rw [hM_snd]; simp only [List.append_assoc]
          rw [List.getElem?_append_right le_rfl]; simp
        exact ⟨W.map Prod.snd, X₂.map Prod.snd, by rw [← List.map_append, hL2], hM_snd,
          hlo_eq, hhi_eq, hpreI_eq⟩)
    have hmv_mem : ∀ p, p ∈ t2.tree.toList → p ∈ mvT.tree.toList := fun p hp => by
      rw [hmv_tl]
      exact mem_moveRange t2.tree.toList loIdx hi dest p hp
    have hfcLo := (AVLMap.findWithCost_spec cLo hids1_v).2.2
    have hfcHi := (AVLMap.findWithCost_spec cHi hids1_v).2.2
    have hmv_c' : mvC ≤ 1500 * (Nat.log 2 (baseN + 4) + 1) ^ 2 := by
      have h1 := Nat.mul_le_mul (Nat.add_le_add_right ht2_log1 1) (Nat.add_le_add_right ht2_log3 1)
      have h2 := Nat.mul_le_mul_left 1500 h1
      nlinarith only [hmv_c, h2]
    dsimp only
    rw [hmv_eq]
    refine ⟨hmv_v, hmv_nid.trans ht2_nid, hmv_map, hmv_mem, ?_⟩
    nlinarith only [hfcLo, hfcHi, hids1_ih, hcLo, hcHi, hcI, hsq2, hmv_c', hLsq]
  · have hno : ∀ cLo cHi, qLo = some cLo → qHi = some cHi → ¬ cLo ≤ cHi :=
      fun cLo cHi h1 h2 h3 => hnonempty ⟨cLo, cHi, h1, h2, h3⟩
    have hch_nil : greedyChildren A' I = [] := hq_bounds.2 hno
    have hC_nil : C_tour = [] := by simp [C_tour, hch_nil]
    have hmv_eq : ettInsertMoveChildrenWithCost eId qLo qHi ids1 t2 = (t2, 0) := by
      dsimp only [ettInsertMoveChildrenWithCost]
      cases hLo : qLo with
      | none => rfl
      | some cLo =>
        cases hHi : qHi with
        | none => rfl
        | some cHi => simp only [hno cLo cHi hLo hHi, ↓reduceIte]
    have ht2_final : t2.tree.toList.map Prod.snd = greedyFullTour A' := by
      rcases ht2_struct with ⟨_, hEq⟩ | ⟨hNe, _⟩ | ⟨hNe, _⟩
      · exact hEq.trans hdec'.symm
      · exact absurd hC_nil hNe
      · exact absurd hC_nil hNe
    dsimp only
    rw [hmv_eq]
    exact ⟨ht2_v, ht2_nid, ht2_final, fun _ h => h, Nat.zero_le _⟩

/-- Exact specification and `O(log² (nextId + 4))` worst-case bound for
`GreedyETT.ettInsertActiveWithCost`. Increases `nextId` by exactly `2`. -/
theorem GreedyETT.ettInsertActiveWithCost_spec {A : Finset (Interval α)} {g : GreedyETT α}
    (hr : g.Rep A) {I : Interval α} (hInot : I ∉ A)
    (hmono' : activeSet (insert I A) = insert I A) :
    let res := g.ettInsertActiveWithCost I
    res.1.Rep (insert I A) ∧
    res.1.tour.nextId = g.tour.nextId + 2 ∧
    res.2 ≤ 3000 * (Nat.log 2 (g.tour.nextId + 4) + 1) ^ 2 := by
  have ⟨hmono, hfv, hfel, htv, hmap, hids_v, hids_card, hids_mem⟩ := hr
  obtain ⟨L₁, L₂, hdec', hA_eq, hslot_prev, hslot_noprev⟩ :=
    greedyFullTour_insert_slot hmono' hInot
  have hsz := hr.size_le_nextId
  have hfh : g.front.cachedHeight ≤ 2 * Nat.log 2 (g.tour.nextId + 4) := by
    have h1 := avl_cachedHeight_le_two_mul_log hfv
    have h2 : g.front.elements.card ≤ g.tour.nextId := by
      rw [hfel, Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
      exact hr.card_le_nextId
    exact h1.trans (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  have hih : g.ids.cachedHeight ≤ 2 * Nat.log 2 (g.tour.nextId + 4) :=
    hids_v.cachedHeight_le_two_mul_log.trans
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  have hL : 1 ≤ Nat.log 2 (g.tour.nextId + 4) + 1 := by omega
  have hLsq : Nat.log 2 (g.tour.nextId + 4) + 1 ≤ (Nat.log 2 (g.tour.nextId + 4) + 1) ^ 2 := by
    nlinarith only [hL]
  have hlcI_c := (avlFirstStartGeWithCost_spec hfv I.finish).2.2
  have hprev_c := (avlPredWithCost_spec ⟨I⟩ hfv).2.2
  have hslot_spec := ettInsert_slot_spec hr hmono' hslot_prev hslot_noprev
  rcases hslot_def : ettInsertSlotWithCost I (avlFirstStartGeWithCost I.finish g.front).1
      (avlPredWithCost ⟨I⟩ g.front).1 g with ⟨insPos, cSlot⟩
  dsimp only at hslot_spec
  rw [hslot_def] at hslot_spec
  obtain ⟨hslot_c, hslot_pos⟩ := hslot_spec
  have hi1_spec := g.tour.insertAtM_spec htv insPos (.enter I)
  rcases hi1_def : g.tour.insertAtM ettDelta insPos (.enter I) with ⟨⟨t1, eId⟩, c1⟩
  dsimp only at hi1_spec
  rw [hi1_def] at hi1_spec
  dsimp only at hi1_spec
  obtain ⟨hi1_v, _, hi1_nid, hi1_tl, hi1_c⟩ := hi1_spec
  have hi2_spec := t1.insertAtM_spec hi1_v (insPos + 1) (.exit I)
  rcases hi2_def : t1.insertAtM ettDelta (insPos + 1) (.exit I) with ⟨⟨t2, xId⟩, c2⟩
  dsimp only at hi2_spec
  rw [hi2_def] at hi2_spec
  dsimp only at hi2_spec
  obtain ⟨hi2_v, _, hi2_nid, hi2_tl, hi2_c⟩ := hi2_spec
  have hids1_spec := g.ids.insertWithCost_spec I (eId, xId) hids_v
  rcases hids1_def : g.ids.insertWithCost I (eId, xId) with ⟨ids1Map, cIds1⟩
  dsimp only at hids1_spec
  rw [hids1_def] at hids1_spec
  dsimp only at hids1_spec
  obtain ⟨hids1_v, hids1_keys, hids1_findI, hids1_other, hids1_c⟩ := hids1_spec
  have hslot_le : insPos ≤ g.tour.tree.toList.length := by
    rcases hslot_pos with ⟨_, h0⟩ | ⟨_, _, _, hgt, hget⟩
    · omega
    · by_contra hgt2
      have hlen : (greedyFullTour A).length = g.tour.tree.toList.length := by
        rw [← hmap, List.length_map]
      rw [List.getElem?_eq_none (by omega)] at hget; cases hget
  have hi2_list : t2.tree.toList = g.tour.tree.toList.take insPos ++
      [(eId, EttToken.enter I), (xId, EttToken.exit I)] ++ g.tour.tree.toList.drop insPos := by
    rw [hi2_tl, hi1_tl]
    have hlen : (g.tour.tree.toList.take insPos).length = insPos := by
      rw [List.length_take]; omega
    have hle1 : (g.tour.tree.toList.take insPos).length ≤ insPos + 1 := by omega
    rw [List.take_append, List.take_of_length_le hle1,
      List.drop_append, List.drop_of_length_le hle1, List.nil_append]
    have hsub : insPos + 1 - (g.tour.tree.toList.take insPos).length = 1 := by omega
    rw [hsub, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
    simp [List.append_assoc]
  have hi1_sz : t1.tree.size = g.tour.tree.size + 1 := by
    rw [hi1_v.1.2.2.size_eq_length, htv.1.2.2.size_eq_length, hi1_tl, List.length_append,
      List.length_cons, List.length_take, List.length_drop]; omega
  have hi2_sz : t2.tree.size = g.tour.tree.size + 2 := by
    rw [hi2_v.1.2.2.size_eq_length, htv.1.2.2.size_eq_length, hi2_list, List.length_append,
      List.length_append, List.length_take, List.length_drop]; simp; omega
  have hnd_i2_snd : (t2.tree.toList.map Prod.snd).Nodup := by
    have hmap2 : t2.tree.toList.map Prod.snd =
        (greedyFullTour A).take insPos ++ [.enter I, .exit I] ++
          (greedyFullTour A).drop insPos := by
      rw [hi2_list, List.map_append, List.map_append, List.map_take, List.map_drop, hmap]; rfl
    rw [hmap2]
    have hnotE : EttToken.enter I ∉ greedyFullTour A := by
      rw [mem_greedyFullTour_iff]; rintro ⟨J, hJA, h | h⟩
      · exact hInot (EttToken.enter.inj h ▸ hJA)
      · cases h
    have hnotX : EttToken.exit I ∉ greedyFullTour A := by
      rw [mem_greedyFullTour_iff]; rintro ⟨J, hJA, h | h⟩
      · cases h
      · exact hInot (EttToken.exit.inj h ▸ hJA)
    have hnd_sp : ((greedyFullTour A).take insPos ++ (greedyFullTour A).drop insPos).Nodup := by
      rw [List.take_append_drop]; exact greedyFullTour_nodup A
    rw [List.nodup_append] at hnd_sp
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hnd_sp.1, by simp, fun a ha b hb heq => ?_⟩, hnd_sp.2.1, fun a ha b hb heq => ?_⟩
    · subst heq
      have ha' : a ∈ greedyFullTour A := List.mem_of_mem_take ha
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
      rcases hb with rfl | rfl
      · exact hnotE ha'
      · exact hnotX ha'
    · subst heq
      have hb' : a ∈ greedyFullTour A := List.mem_of_mem_drop hb
      rw [List.mem_append] at ha
      rcases ha with h1 | h2
      · exact hnd_sp.2.2 a h1 a hb rfl
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h2
        rcases h2 with rfl | rfl
        · exact hnotE hb'
        · exact hnotX hb'
  have hmem_i2 : ∀ p ∈ g.tour.tree.toList, p ∈ t2.tree.toList := by
    intro p hp
    rw [hi2_list]
    have := List.take_append_drop insPos g.tour.tree.toList
    rw [← this, List.mem_append] at hp
    simp only [List.mem_append]
    rcases hp with htk | hdr
    · exact Or.inl (Or.inl htk)
    · exact Or.inr hdr
  obtain ⟨hqLo_c, hqHi_c, hq_b1, hq_b2⟩ := ettInsert_children_bounds hr hInot hmono'
  have ht2_struct := ettInsert_pair_decomp (I := I) (eId := eId) (xId := xId) hmap hA_eq hslot_pos
  rw [← hi2_list] at ht2_struct
  have hids1_card' : (AVLMap.keys ids1Map).card ≤ g.tour.nextId + 1 := by
    rw [hids1_keys]; exact (Finset.card_insert_le _ _).trans (by omega)
  have hids_A : ∀ J ∈ A, ∃ je jx, (ids1Map.findWithCost J).1 = some (je, jx) ∧
      (je, EttToken.enter J) ∈ t2.tree.toList ∧
      (jx, EttToken.exit J) ∈ t2.tree.toList := by
    intro J hJA
    have hJI : J ≠ I := fun h => hInot (h ▸ hJA)
    obtain ⟨je, jx, hfj, hje, hjx⟩ := hids_mem J hJA
    exact ⟨je, jx, by rw [hids1_other J hJI, hfj], hmem_i2 _ hje, hmem_i2 _ hjx⟩
  have htm_spec := ettInsert_move_spec hInot hids1_v hids1_card' hi2_v (by omega) (by omega)
    hnd_i2_snd (by rw [hi2_list]; simp) hids_A hdec' ⟨hq_b1, hq_b2⟩ ht2_struct
  rcases htm_def : ettInsertMoveChildrenWithCost eId
      (ettInsertChildLoWithCost (avlPredWithCost ⟨I⟩ g.front).1 g.front).1
      (avlLastFinishLeWithCost I.start g.front).1 ids1Map t2 with ⟨tmT, tmC⟩
  dsimp only at htm_spec
  rw [htm_def] at htm_spec
  dsimp only at htm_spec
  obtain ⟨htm_v, htm_nid, htm_map, htm_mem, htm_c⟩ := htm_spec
  have hres_eq : g.ettInsertActiveWithCost I =
      (⟨AVLTree.insert ⟨I⟩ g.front, tmT, ids1Map⟩,
        (avlFirstStartGeWithCost I.finish g.front).2 + (avlPredWithCost ⟨I⟩ g.front).2 +
          cSlot + c1 + c2 + cIds1 +
          (ettInsertChildLoWithCost (avlPredWithCost ⟨I⟩ g.front).1 g.front).2 +
          (avlLastFinishLeWithCost I.start g.front).2 + tmC +
          (AVLTree.searchVisits ⟨I⟩ g.front + 1)) := by
    dsimp only [GreedyETT.ettInsertActiveWithCost]
    rw [hslot_def]; dsimp only
    rw [hi1_def]; dsimp only
    rw [hi2_def]; dsimp only
    rw [hids1_def]; dsimp only
    rw [htm_def]
  dsimp only
  rw [hres_eq]
  dsimp only
  refine ⟨⟨hmono', AVLTree.valid_insert hfv ⟨I⟩, ?_, htm_v, htm_map, hids1_v, ?_, ?_⟩,
    htm_nid, ?_⟩
  · rw [AVLTree.elements_insert, hfel, Finset.image_insert]
  · change (AVLMap.keys ids1Map).card ≤ tmT.nextId
    rw [htm_nid]; omega
  · intro J hJA'
    rcases Finset.mem_insert.mp hJA' with rfl | hJA
    · refine ⟨eId, xId, hids1_findI, htm_mem _ (by rw [hi2_list]; simp),
        htm_mem _ (by rw [hi2_list]; simp)⟩
    · obtain ⟨je, jx, hfj, hje, hjx⟩ := hids_A J hJA
      exact ⟨je, jx, hfj, htm_mem _ hje, htm_mem _ hjx⟩
  · have hi1_c' : c1 ≤ 400 * (Nat.log 2 (g.tour.nextId + 4) + 1) ^ 2 := by
      have h1 : Nat.log 2 (g.tour.tree.size + 1) ≤ Nat.log 2 (g.tour.nextId + 4) :=
        Nat.log_mono_right (by omega)
      have h2 : Nat.log 2 (g.tour.nextId + 2) ≤ Nat.log 2 (g.tour.nextId + 4) :=
        Nat.log_mono_right (by omega)
      have h3 := Nat.mul_le_mul (Nat.add_le_add_right h1 1) (Nat.add_le_add_right h2 1)
      have h4 := Nat.mul_le_mul_left 400 h3
      nlinarith only [hi1_c, h4]
    have hi2_c' : c2 ≤ 400 * (Nat.log 2 (g.tour.nextId + 4) + 1) ^ 2 := by
      have h1 : Nat.log 2 (t1.tree.size + 1) ≤ Nat.log 2 (g.tour.nextId + 4) :=
        Nat.log_mono_right (by omega)
      have h2 : Nat.log 2 (t1.nextId + 2) ≤ Nat.log 2 (g.tour.nextId + 4) :=
        Nat.log_mono_right (by omega)
      have h3 := Nat.mul_le_mul (Nat.add_le_add_right h1 1) (Nat.add_le_add_right h2 1)
      have h4 := Nat.mul_le_mul_left 400 h3
      nlinarith only [hi2_c, h4]
    have hcF : AVLTree.searchVisits ⟨I⟩ g.front + 1 ≤ 2 * Nat.log 2 (g.tour.nextId + 4) + 1 := by
      have := AVLTree.searchVisits_le_cachedHeight hfv.heightConsistent ⟨I⟩
      omega
    nlinarith only [hlcI_c, hprev_c, hfh, hslot_c, hi1_c', hi2_c', hids1_c, hih,
      hqLo_c, hqHi_c, htm_c, hcF, hLsq]

end GreedyETTInsert

end Papers.arxiv_2203_14310
