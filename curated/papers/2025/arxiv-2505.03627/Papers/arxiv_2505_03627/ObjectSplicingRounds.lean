module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Ryabinin, Alexey Gotsman, Pierre
   Sutra, "Revisiting Lower Bounds for Two-Step Consensus", arXiv:2505.03627,
   https://arxiv.org/abs/2505.03627. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03627.ObjectExtract

/-!
# Rounds 1–2 of the Two-Run Object Splicing Construction

Defines the spliced consensus object run `objSplicedRun` and verifies its Round 1 (`t = 1 .. Δ`)
and Round 2 (`t = Δ .. 2 * Δ`) invariants and `ObjAliveAgree` preservation, supporting
`ObjectSplicing.lean` (Appendix B.2, `main.tex:657-720`).

## Main definitions

* `objSplicedRec`, `objSplicedRun`: recursive definition of the two spliced partially synchronous
  consensus object runs.

## Main results

* `obj_onlyProposes_proposed_eq`: every recorded proposal in a solo-proposer object run matches
  the unique proposer and value.
* `objSpliced_round1`, `objSpliced_at_Δ`, `objSpliced_round2`: exact local-state and `Alive`
  indistinguishability invariants over timestamps `0 .. 2 * Δ`.
-/

public section

namespace Papers.arxiv_2505_03627

/-! ### Solo-Proposer Validity & Helper Lemmas -/

/-- In any object run satisfying `OnlyProposes p v`, every recorded proposal in every reachable
prefix has process `p` and value `v`. -/
theorem obj_onlyProposes_proposed_eq {P V S M : Type*} [DecidableEq P]
    {π : ObjectProtocol P V S M} {r : ObjectRun P V} {p : P} {v : V}
    (hsolo : r.OnlyProposes p v) :
    ∀ t q w, (r.stateBefore π t).proposed q = some w → q = p ∧ w = v := by
  intro t
  induction t with
  | zero => intro q w h; simp [ObjectRun.stateBefore_zero] at h
  | succ k ih =>
    have hgo : ∀ (acts : List (ObjectAction P V)) (u : ObjectState P S M V),
        (∀ q w, .propose q w ∈ acts → q = p ∧ w = v) →
        (∀ q w, u.proposed q = some w → q = p ∧ w = v) →
        ∀ q w, (π.stepList k u acts).proposed q = some w → q = p ∧ w = v := by
      intro acts
      induction acts with
      | nil => intro u _ hu; exact hu
      | cons a rest iha =>
        intro u honly hu
        apply iha _ (fun q w hm => honly q w (List.mem_cons_of_mem _ hm))
        intro q w hq
        cases a with
        | tick _ | crash _ => exact hu q w hq
        | deliver id =>
          cases hg : u.sent[id]? with
          | none =>
            rw [ObjectProtocol.stepAction_deliver_none π hg] at hq
            exact hu q w hq
          | some pkt =>
            rw [ObjectProtocol.stepAction_deliver_some π hg, ObjectState.applyOut_proposed] at hq
            exact hu q w hq
        | propose q' w' =>
          obtain ⟨hq', hw'⟩ := honly q' w' List.mem_cons_self
          rw [ObjectProtocol.stepAction_propose, ObjectState.applyOut_proposed] at hq
          rw [hq', hw'] at hq
          by_cases hqp : q = p
          · rw [hqp] at hq; simp only [↓reduceIte, Option.some.injEq] at hq
            exact ⟨hqp, hq.symm⟩
          · simp only [hqp, ↓reduceIte] at hq; exact hu q w hq
    exact hgo (r.events k) (r.stateBefore π k)
      (fun q w hm => ⟨(hsolo.2 k q w hm).2.1, (hsolo.2 k q w hm).2.2⟩) ih

/-- Congruence for `List.filterMap` over elements of a list. -/
theorem obj_list_filterMap_congr {α β : Type*} {l : List α} {f g : α → Option β}
    (h : ∀ x ∈ l, f x = g x) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filterMap_cons, h a List.mem_cons_self]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem obj_list_flatMap_congr {α β : Type*} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, h a List.mem_cons_self]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem obj_stepList_keep_proc_local {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (t : ℕ) (p : P) (s : ObjectState P S M V)
    (acts : List (ObjectAction P V))
    (hnod : ∀ id, .deliver id ∉ acts) (hnot : .tick p ∉ acts) (hnop : ∀ w, .propose p w ∉ acts) :
    (π.stepList t s acts).proc p = s.proc p ∧
    (sentBy (π.stepList t s acts).sent p).map Prod.snd = (sentBy s.sent p).map Prod.snd ∧
    (π.stepList t s acts).proposed p = s.proposed p ∧
    (π.stepList t s acts).returned p = s.returned p := by
  induction acts generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons a rest ih =>
    have hih := ih (π.stepAction t s a) (fun id hm => hnod id (List.mem_cons_of_mem _ hm))
      (fun hm => hnot (List.mem_cons_of_mem _ hm))
      (fun w hm => hnop w (List.mem_cons_of_mem _ hm))
    rw [ObjectProtocol.stepList_cons]
    cases a with
    | deliver id => exact False.elim (hnod id List.mem_cons_self)
    | crash _ => exact hih
    | tick q =>
      have hne : p ≠ q := fun h => hnot (h ▸ List.mem_cons_self)
      refine ⟨hih.1.trans (by simp [ObjectProtocol.stepAction_tick, hne]),
        hih.2.1.trans (congrArg (List.map Prod.snd) (obj_sentBy_applyOut_ne s hne t _)),
        hih.2.2.1,
        hih.2.2.2.trans (by simp [ObjectProtocol.stepAction_tick, hne])⟩
    | propose q w =>
      have hne : p ≠ q := fun h => hnop w (h ▸ List.mem_cons_self)
      refine ⟨hih.1.trans (by simp [ObjectProtocol.stepAction_propose, hne]),
        hih.2.1.trans (congrArg (List.map Prod.snd) (obj_sentBy_applyOut_ne _ hne t _)),
        hih.2.2.1.trans (by simp [ObjectProtocol.stepAction_propose, hne]),
        hih.2.2.2.trans (by simp [ObjectProtocol.stepAction_propose, hne])⟩

private theorem obj_stepList_proposerAt0 {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (p : P) (v : V) (propFirst : Bool)
    (s : ObjectState P S M V) (hnotc : p ∉ s.crashed)
    (hinit : s.proc p = π.init p ∧ (sentBy s.sent p).map Prod.snd = [] ∧
      s.proposed p = none ∧ s.returned p = none) :
    let s' := π.stepList 0 s (objProposerAt0 p v propFirst)
    let loc := objInitSolo0 π p v propFirst
    π.ListEnabled 0 s (objProposerAt0 p v propFirst) ∧
    s'.proc p = loc.1 ∧ (sentBy s'.sent p).map Prod.snd = loc.2.1 ∧
    s'.proposed p = loc.2.2.1 ∧ s'.returned p = loc.2.2.2 ∧
    (∀ q, q ≠ p → s'.proc q = s.proc q ∧ sentBy s'.sent q = sentBy s.sent q ∧
      s'.proposed q = s.proposed q ∧ s'.returned q = s.returned q) ∧
    s'.crashed = s.crashed ∧ s'.delivered = s.delivered := by
  cases propFirst with
  | true =>
    have hen : π.ListEnabled 0 s [.propose p v, .tick p] :=
      ⟨⟨hnotc, hinit.2.2.1⟩, hnotc, trivial⟩
    refine ⟨hen, ?_, ?_, ?_, ?_, fun q hne => ?_, rfl, rfl⟩
    · simp [objProposerAt0_eq, objInitSolo0_eq, objTickLocal_eq, objProposeLocal_eq,
        objApplyOutLocal_eq, ObjectProtocol.stepList_cons, ObjectProtocol.stepList_nil,
        ObjectProtocol.stepAction_propose, ObjectProtocol.stepAction_tick, hinit.1]
    · simp only [objProposerAt0_eq, ↓reduceIte, ObjectProtocol.stepList_cons,
        ObjectProtocol.stepList_nil, ObjectProtocol.stepAction_propose,
        ObjectProtocol.stepAction_tick]
      rw [obj_sentBy_applyOut_self, obj_sentBy_applyOut_self, hinit.2.1]
      simp [objInitSolo0_eq, objTickLocal_eq, objProposeLocal_eq, objApplyOutLocal_eq, hinit.1]
    · simp [objProposerAt0_eq, objInitSolo0_eq, objTickLocal_eq, objProposeLocal_eq,
        objApplyOutLocal_eq, ObjectProtocol.stepList_cons, ObjectProtocol.stepList_nil,
        ObjectProtocol.stepAction_propose, ObjectProtocol.stepAction_tick]
    · simp only [objProposerAt0_eq, ↓reduceIte, objInitSolo0_eq, objTickLocal_eq,
        objProposeLocal_eq, objApplyOutLocal_eq, ObjectProtocol.stepList_cons,
        ObjectProtocol.stepList_nil, ObjectProtocol.stepAction_propose,
        ObjectProtocol.stepAction_tick, ObjectState.applyOut_returned,
        ObjectState.applyOut_proposed, ObjectState.applyOut_proc, hinit.1, hinit.2.2.2]
      cases (π.onPropose p 0 v (π.init p)).decideVal <;>
        cases (π.onTick p 0 (π.onPropose p 0 v (π.init p)).nextState).decideVal <;> rfl
    · refine ⟨by simp [objProposerAt0_eq, ObjectProtocol.stepList_cons,
            ObjectProtocol.stepList_nil, ObjectProtocol.stepAction_propose,
            ObjectProtocol.stepAction_tick, hne], ?_,
        by simp [objProposerAt0_eq, ObjectProtocol.stepList_cons, ObjectProtocol.stepList_nil,
            ObjectProtocol.stepAction_propose, ObjectProtocol.stepAction_tick, hne],
        by simp [objProposerAt0_eq, ObjectProtocol.stepList_cons, ObjectProtocol.stepList_nil,
            ObjectProtocol.stepAction_propose, ObjectProtocol.stepAction_tick, hne]⟩
      simp only [objProposerAt0_eq, ↓reduceIte, ObjectProtocol.stepList_cons,
        ObjectProtocol.stepList_nil, ObjectProtocol.stepAction_propose,
        ObjectProtocol.stepAction_tick]
      rw [obj_sentBy_applyOut_ne _ hne, obj_sentBy_applyOut_ne _ hne]
  | false =>
    have hen : π.ListEnabled 0 s [.tick p, .propose p v] :=
      ⟨hnotc, ⟨hnotc, hinit.2.2.1⟩, trivial⟩
    refine ⟨hen, ?_, ?_, ?_, ?_, fun q hne => ?_, rfl, rfl⟩
    · simp [objProposerAt0_eq, objInitSolo0_eq, objTickLocal_eq, objProposeLocal_eq,
        objApplyOutLocal_eq, ObjectProtocol.stepList_cons, ObjectProtocol.stepList_nil,
        ObjectProtocol.stepAction_propose, ObjectProtocol.stepAction_tick, hinit.1]
    · simp only [objProposerAt0_eq, Bool.false_eq_true, ↓reduceIte, ObjectProtocol.stepList_cons,
        ObjectProtocol.stepList_nil, ObjectProtocol.stepAction_propose,
        ObjectProtocol.stepAction_tick]
      rw [obj_sentBy_applyOut_self, obj_sentBy_applyOut_self, hinit.2.1]
      simp [objInitSolo0_eq, objTickLocal_eq, objProposeLocal_eq, objApplyOutLocal_eq, hinit.1]
    · simp [objProposerAt0_eq, objInitSolo0_eq, objTickLocal_eq, objProposeLocal_eq,
        objApplyOutLocal_eq, ObjectProtocol.stepList_cons, ObjectProtocol.stepList_nil,
        ObjectProtocol.stepAction_propose, ObjectProtocol.stepAction_tick]
    · simp only [objProposerAt0_eq, Bool.false_eq_true, ↓reduceIte, objInitSolo0_eq,
        objTickLocal_eq, objProposeLocal_eq, objApplyOutLocal_eq, ObjectProtocol.stepList_cons,
        ObjectProtocol.stepList_nil, ObjectProtocol.stepAction_propose,
        ObjectProtocol.stepAction_tick, ObjectState.applyOut_returned,
        ObjectState.applyOut_proposed, ObjectState.applyOut_proc, hinit.1, hinit.2.2.1,
        hinit.2.2.2]
      cases (π.onPropose p 0 v (π.onTick p 0 (π.init p)).nextState).decideVal <;> rfl
    · refine ⟨by simp [objProposerAt0_eq, ObjectProtocol.stepList_cons,
            ObjectProtocol.stepList_nil, ObjectProtocol.stepAction_propose,
            ObjectProtocol.stepAction_tick, hne], ?_,
        by simp [objProposerAt0_eq, ObjectProtocol.stepList_cons, ObjectProtocol.stepList_nil,
            ObjectProtocol.stepAction_propose, ObjectProtocol.stepAction_tick, hne],
        by simp [objProposerAt0_eq, ObjectProtocol.stepList_cons, ObjectProtocol.stepList_nil,
            ObjectProtocol.stepAction_propose, ObjectProtocol.stepAction_tick, hne]⟩
      simp only [objProposerAt0_eq, Bool.false_eq_true, ↓reduceIte, ObjectProtocol.stepList_cons,
        ObjectProtocol.stepList_nil, ObjectProtocol.stepAction_propose,
        ObjectProtocol.stepAction_tick]
      rw [obj_sentBy_applyOut_ne _ hne, obj_sentBy_applyOut_ne _ hne]

/-! ### Two-Run Spliced Object Run Definition & Count Helpers -/

/-- Recursive step generator for the two spliced partially synchronous object runs
(`side = false` lets `p` return `v₀`, `side = true` lets `q` return `v₁`). -/
@[expose] def objSplicedRec {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (Δ : ℕ) (p q r_surv : P) (v₀ v₁ : V)
    (propFirst₀ propFirst₁ : Bool) (E₀ E₁ : Finset P)
    (orderE0Star orderE1Star orderF : List P)
    (keys1_r0 keys1_r1 keys2_r0 keys2_r1 : P → List (P × ℕ))
    (side : Bool) : ℕ → ObjectState P S M V × List (ObjectAction P V)
  | 0 =>
    let acts0 : List (ObjectAction P V) :=
      (orderE0Star ++ orderE1Star ++ orderF).map ObjectAction.tick ++
        objProposerAt0 p v₀ propFirst₀ ++ objProposerAt0 q v₁ propFirst₁
    (π.initState, acts0)
  | t + 1 =>
    let prev := objSplicedRec π Δ p q r_surv v₀ v₁ propFirst₀ propFirst₁ E₀ E₁
      orderE0Star orderE1Star orderF keys1_r0 keys1_r1 keys2_r0 keys2_r1 side t
    let s' := π.stepList t prev.1 prev.2
    let orderAlive := orderE0Star ++ orderE1Star
    let orderCrash := orderF ++ [p, q]
    let orderAll := orderAlive ++ orderCrash
    let acts :=
      if t + 1 < Δ then
        orderAll.map ObjectAction.tick
      else if t + 1 = Δ then
        let dsAlive :=
          orderE0Star.flatMap (fun x =>
            (resolveKeyIds s'.sent (keys1_r0 x)).map ObjectAction.deliver) ++
          orderE1Star.flatMap (fun x =>
            (resolveKeyIds s'.sent (keys1_r1 x)).map ObjectAction.deliver)
        let dsCrash :=
          orderCrash.flatMap (fun x =>
            let ks :=
              if side then (if x ∈ E₁ then keys1_r1 x else [])
              else (if x ∈ E₀ then keys1_r0 x else [])
            (resolveKeyIds s'.sent ks).map ObjectAction.deliver)
        dsAlive ++ dsCrash ++ orderAlive.map ObjectAction.tick ++ orderCrash.map ObjectAction.tick
      else if t + 1 < 2 * Δ then
        orderAll.map ObjectAction.tick
      else if t + 1 = 2 * Δ then
        let pSide := if side then q else p
        let ks2 := if side then keys2_r1 q else keys2_r0 p
        let preDec : List (ObjectAction P V) :=
          (resolveKeyIds s'.sent ks2).map ObjectAction.deliver ++
            [.tick pSide] ++ objCrashList orderCrash
        let sMid := π.stepList (2 * Δ) s' preDec
        let sProp := π.stepAction (2 * Δ) sMid (.propose r_surv v₀)
        let Alive := (orderE0Star ++ orderE1Star).toFinset
        preDec ++ [.propose r_surv v₀] ++ canonicalObjSyncEvents Alive orderAlive sProp
      else
        let Alive := (orderE0Star ++ orderE1Star).toFinset
        canonicalObjSyncEvents Alive orderAlive s'
    (s', acts)

/-- Step recursion equation for `objSplicedRec`. -/
theorem objSplicedRec_succ {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (Δ : ℕ) (p q r_surv : P) (v₀ v₁ : V)
    (propFirst₀ propFirst₁ : Bool) (E₀ E₁ : Finset P)
    (orderE0Star orderE1Star orderF : List P)
    (keys1_r0 keys1_r1 keys2_r0 keys2_r1 : P → List (P × ℕ))
    (side : Bool) (t : ℕ) :
    objSplicedRec π Δ p q r_surv v₀ v₁ propFirst₀ propFirst₁ E₀ E₁
      orderE0Star orderE1Star orderF keys1_r0 keys1_r1 keys2_r0 keys2_r1 side (t + 1) =
      let prev := objSplicedRec π Δ p q r_surv v₀ v₁ propFirst₀ propFirst₁ E₀ E₁
        orderE0Star orderE1Star orderF keys1_r0 keys1_r1 keys2_r0 keys2_r1 side t
      let s' := π.stepList t prev.1 prev.2
      let orderAlive := orderE0Star ++ orderE1Star
      let orderCrash := orderF ++ [p, q]
      let orderAll := orderAlive ++ orderCrash
      let acts :=
        if t + 1 < Δ then
          orderAll.map ObjectAction.tick
        else if t + 1 = Δ then
          let dsAlive :=
            orderE0Star.flatMap (fun x =>
              (resolveKeyIds s'.sent (keys1_r0 x)).map ObjectAction.deliver) ++
            orderE1Star.flatMap (fun x =>
              (resolveKeyIds s'.sent (keys1_r1 x)).map ObjectAction.deliver)
          let dsCrash :=
            orderCrash.flatMap (fun x =>
              let ks :=
                if side then (if x ∈ E₁ then keys1_r1 x else [])
                else (if x ∈ E₀ then keys1_r0 x else [])
              (resolveKeyIds s'.sent ks).map ObjectAction.deliver)
          dsAlive ++ dsCrash ++ orderAlive.map ObjectAction.tick ++ orderCrash.map ObjectAction.tick
        else if t + 1 < 2 * Δ then
          orderAll.map ObjectAction.tick
        else if t + 1 = 2 * Δ then
          let pSide := if side then q else p
          let ks2 := if side then keys2_r1 q else keys2_r0 p
          let preDec : List (ObjectAction P V) :=
            (resolveKeyIds s'.sent ks2).map ObjectAction.deliver ++
              [.tick pSide] ++ objCrashList orderCrash
          let sMid := π.stepList (2 * Δ) s' preDec
          let sProp := π.stepAction (2 * Δ) sMid (.propose r_surv v₀)
          let Alive := (orderE0Star ++ orderE1Star).toFinset
          preDec ++ [.propose r_surv v₀] ++ canonicalObjSyncEvents Alive orderAlive sProp
        else
          let Alive := (orderE0Star ++ orderE1Star).toFinset
          canonicalObjSyncEvents Alive orderAlive s'
      (s', acts) := rfl

/-- The spliced partially synchronous object run built from `objSplicedRec`. -/
@[expose] def objSplicedRun {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (Δ : ℕ) (p q r_surv : P) (v₀ v₁ : V)
    (propFirst₀ propFirst₁ : Bool) (E₀ E₁ : Finset P)
    (orderE0Star orderE1Star orderF : List P)
    (keys1_r0 keys1_r1 keys2_r0 keys2_r1 : P → List (P × ℕ))
    (side : Bool) : ObjectRun P V where
  events t := (objSplicedRec π Δ p q r_surv v₀ v₁ propFirst₀ propFirst₁ E₀ E₁
    orderE0Star orderE1Star orderF keys1_r0 keys1_r1 keys2_r0 keys2_r1 side t).2

/-- State-before projection lemma for `objSplicedRun`. -/
theorem objSplicedRun_stateBefore {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (Δ : ℕ) (p q r_surv : P) (v₀ v₁ : V)
    (propFirst₀ propFirst₁ : Bool) (E₀ E₁ : Finset P)
    (orderE0Star orderE1Star orderF : List P)
    (keys1_r0 keys1_r1 keys2_r0 keys2_r1 : P → List (P × ℕ))
    (side : Bool) (t : ℕ) :
    (objSplicedRun π Δ p q r_surv v₀ v₁ propFirst₀ propFirst₁ E₀ E₁
      orderE0Star orderE1Star orderF keys1_r0 keys1_r1 keys2_r0 keys2_r1 side).stateBefore π t =
      (objSplicedRec π Δ p q r_surv v₀ v₁ propFirst₀ propFirst₁ E₀ E₁
        orderE0Star orderE1Star orderF keys1_r0 keys1_r1 keys2_r0 keys2_r1 side t).1 := by
  induction t with
  | zero => rfl
  | succ k ih => rw [ObjectRun.stateBefore_succ, ih]; rfl

private theorem obj_tickList_nodup_countP {P V : Type*} [DecidableEq P]
    {qs : List P} (hnd : qs.Nodup) (hmem : ∀ x, x ∈ qs) (x : P) :
    (qs.map (ObjectAction.tick (V := V))).countP (ObjectAction.isTick x) = 1 := by
  have hle := countP_isTick_map_tick_le_one (V := V) hnd x
  have hpos : 0 < (qs.map (ObjectAction.tick (V := V))).countP (ObjectAction.isTick x) :=
    List.countP_pos_iff.mpr ⟨.tick x, List.mem_map.mpr ⟨x, hmem x, rfl⟩,
      by simp [ObjectAction.isTick_tick]⟩
  omega

private theorem obj_proposerAt0_countP {P V : Type*} [DecidableEq P]
    (p : P) (v : V) (propFirst : Bool) (x : P) :
    (objProposerAt0 p v propFirst).countP (ObjectAction.isTick x) = if x = p then 1 else 0 := by
  cases propFirst <;> by_cases h : x = p <;>
    simp [objProposerAt0_eq, ObjectAction.isTick_propose, ObjectAction.isTick_tick, h, Ne.symm]

/-- Delivering packets contributes zero `tick` actions. -/
theorem obj_deliver_list_countP_zero {P V : Type*} [DecidableEq P]
    (ids : List ℕ) (x : P) :
    (ids.map (ObjectAction.deliver (P := P) (V := V))).countP (ObjectAction.isTick x) = 0 := by
  rw [List.countP_eq_zero]; intro a ha; obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  simp [ObjectAction.isTick_deliver]

private theorem obj_flatMap_deliver_countP_zero {P V α : Type*} [DecidableEq P]
    (l : List α) (f : α → List ℕ) (x : P) :
    (l.flatMap fun a => (f a).map (ObjectAction.deliver (P := P) (V := V))).countP
      (ObjectAction.isTick x) = 0 := by
  rw [List.countP_eq_zero]; intro a ha
  obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp ha
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
  simp [ObjectAction.isTick_deliver]

/-- Crashing processes contributes zero `tick` actions. -/
theorem obj_crashList_countP_zero {P V : Type*} [DecidableEq P]
    (l : List P) (x : P) :
    (objCrashList (V := V) l).countP (ObjectAction.isTick x) = 0 := by
  rw [List.countP_eq_zero]; intro a ha
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  simp [ObjectAction.isTick_crash]

private theorem obj_no_crash_preserves_crashed {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (t : ℕ) (acts : List (ObjectAction P V))
    (u : ObjectState P S M V) (hnc : ∀ r, .crash r ∉ acts) :
    (π.stepList t u acts).crashed = u.crashed := by
  induction acts generalizing u with
  | nil => rfl
  | cons a rest ih =>
    rw [ObjectProtocol.stepList_cons, ih _ (fun r hm => hnc r (List.mem_cons_of_mem _ hm))]
    cases a with
    | crash r => exact False.elim (hnc r List.mem_cons_self)
    | tick _ | propose _ _ => rfl
    | deliver id =>
      cases h0 : u.sent[id]? with
      | none => rw [ObjectProtocol.stepAction_deliver_none π h0]
      | some pkt => rw [ObjectProtocol.stepAction_deliver_some π h0, ObjectState.applyOut_crashed]

/-- An action list without `propose` leaves the `proposed` map unchanged. -/
theorem obj_no_propose_preserves_proposed {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (t : ℕ) (acts : List (ObjectAction P V))
    (u : ObjectState P S M V) (hnp : ∀ x w, .propose x w ∉ acts) :
    (π.stepList t u acts).proposed = u.proposed := by
  induction acts generalizing u with
  | nil => rfl
  | cons a rest ih =>
    rw [ObjectProtocol.stepList_cons, ih _ (fun x w hm => hnp x w (List.mem_cons_of_mem _ hm))]
    cases a with
    | propose x w => exact False.elim (hnp x w List.mem_cons_self)
    | tick _ | crash _ => rfl
    | deliver id =>
      cases h0 : u.sent[id]? with
      | none => rw [ObjectProtocol.stepAction_deliver_none π h0]
      | some pkt => rw [ObjectProtocol.stepAction_deliver_some π h0]; rfl

/-! ### Phase 1 Lemma (`t = 1 .. Δ`) -/

/-- Round-1 local-state and side-invariance summary for `objSplicedRun` over `1 ≤ t ≤ Δ`. -/
theorem objSpliced_round1 {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) {Δ : ℕ} (p q r_surv : P) (hpq : p ≠ q) (v₀ v₁ : V)
    (propFirst₀ propFirst₁ : Bool) (E₀ E₁ : Finset P)
    (orderE0Star orderE1Star orderF : List P)
    (keys1_r0 keys1_r1 keys2_r0 keys2_r1 : P → List (P × ℕ))
    (hndIdle : (orderE0Star ++ orderE1Star ++ orderF).Nodup)
    (hmemIdle : ∀ x, x ∈ orderE0Star ++ orderE1Star ++ orderF ↔ x ≠ p ∧ x ≠ q)
    (hndAll : ((orderE0Star ++ orderE1Star) ++ (orderF ++ [p, q])).Nodup)
    (hmemAll : ∀ x, x ∈ (orderE0Star ++ orderE1Star) ++ (orderF ++ [p, q]))
    (side : Bool) (t : ℕ) (ht1 : 1 ≤ t) (htΔ : t ≤ Δ) :
    let σ := objSplicedRun π Δ p q r_surv v₀ v₁ propFirst₀ propFirst₁ E₀ E₁
      orderE0Star orderE1Star orderF keys1_r0 keys1_r1 keys2_r0 keys2_r1
    (∀ x,
      let loc :=
        if x = p then objRound1Solo π p v₀ propFirst₀ t
        else if x = q then objRound1Solo π q v₁ propFirst₁ t
        else objRound1Idle π x t
      ((σ side).stateBefore π t).proc x = loc.1 ∧
      (sentBy ((σ side).stateBefore π t).sent x).map Prod.snd = loc.2.1 ∧
      ((σ side).stateBefore π t).proposed x = loc.2.2.1 ∧
      ((σ side).stateBefore π t).returned x = loc.2.2.2) ∧
    ((σ side).stateBefore π t).crashed = ∅ ∧
    ((σ side).stateBefore π t).delivered = ∅ ∧
    (∀ k < t, π.ListEnabled k ((σ side).stateBefore π k) ((σ side).events k) ∧
      ∀ x, ((σ side).events k).countP (ObjectAction.isTick x) = 1) ∧
    (σ side).stateBefore π t = (σ false).stateBefore π t := by
  intro σ
  let orderAll := (orderE0Star ++ orderE1Star) ++ (orderF ++ [p, q])
  induction t with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      let idleList := orderE0Star ++ orderE1Star ++ orderF
      have hev0 : (σ side).events 0 =
          idleList.map ObjectAction.tick ++ objProposerAt0 p v₀ propFirst₀ ++
            objProposerAt0 q v₁ propFirst₁ := rfl
      have htkIdle := obj_tickList_enabled π 0 π.initState idleList (by simp)
      set sA := π.stepList 0 π.initState (idleList.map ObjectAction.tick)
      have hsA_p : sA.proc p = π.init p ∧ (sentBy sA.sent p).map Prod.snd = [] ∧
          sA.proposed p = none ∧ sA.returned p = none := by
        have hk := obj_stepList_keep_proc_local π 0 p π.initState (idleList.map ObjectAction.tick)
          (fun id hm => by obtain ⟨_, _, h⟩ := List.mem_map.mp hm; cases h)
          (fun hm => by
            obtain ⟨x, hx, h⟩ := List.mem_map.mp hm; injection h with hxp
            exact ((hmemIdle x).mp hx).1 hxp)
          (fun w hm => by obtain ⟨_, _, h⟩ := List.mem_map.mp hm; cases h)
        exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2⟩
      have hsA_q : sA.proc q = π.init q ∧ (sentBy sA.sent q).map Prod.snd = [] ∧
          sA.proposed q = none ∧ sA.returned q = none := by
        have hk := obj_stepList_keep_proc_local π 0 q π.initState (idleList.map ObjectAction.tick)
          (fun id hm => by obtain ⟨_, _, h⟩ := List.mem_map.mp hm; cases h)
          (fun hm => by
            obtain ⟨x, hx, h⟩ := List.mem_map.mp hm; injection h with hxq
            exact ((hmemIdle x).mp hx).2 hxq)
          (fun w hm => by obtain ⟨_, _, h⟩ := List.mem_map.mp hm; cases h)
        exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2⟩
      have hp_step := obj_stepList_proposerAt0 π p v₀ propFirst₀ sA
        (by rw [htkIdle.2.1]; simp) hsA_p
      set sB := π.stepList 0 sA (objProposerAt0 p v₀ propFirst₀)
      have hsB_q : sB.proc q = π.init q ∧ (sentBy sB.sent q).map Prod.snd = [] ∧
          sB.proposed q = none ∧ sB.returned q = none := by
        have hq := hp_step.2.2.2.2.2.1 q hpq.symm
        exact ⟨hq.1.trans hsA_q.1, (congrArg (List.map Prod.snd) hq.2.1).trans hsA_q.2.1,
          hq.2.2.1.trans hsA_q.2.2.1, hq.2.2.2.trans hsA_q.2.2.2⟩
      have hq_step := obj_stepList_proposerAt0 π q v₁ propFirst₁ sB
        (by rw [hp_step.2.2.2.2.2.2.1, htkIdle.2.1]; simp) hsB_q
      have hs1_eq : (σ side).stateBefore π 1 =
          π.stepList 0 sB (objProposerAt0 q v₁ propFirst₁) := by
        rw [ObjectRun.stateBefore_succ, ObjectRun.stateBefore_zero, hev0,
          ObjectProtocol.stepList_append, ObjectProtocol.stepList_append]
      have hen0 : π.ListEnabled 0 π.initState ((σ side).events 0) := by
        rw [hev0, ObjectProtocol.listEnabled_append, ObjectProtocol.listEnabled_append,
          ObjectProtocol.stepList_append]
        exact ⟨⟨htkIdle.1, hp_step.1⟩, hq_step.1⟩
      have hcnt0 : ∀ x, ((σ side).events 0).countP (ObjectAction.isTick x) = 1 := by
        intro x
        rw [hev0, List.countP_append, List.countP_append,
          obj_proposerAt0_countP, obj_proposerAt0_countP]
        by_cases hxp : x = p
        · rw [hxp]
          have h0 : (idleList.map (ObjectAction.tick (V := V))).countP
              (ObjectAction.isTick p) = 0 := by
            rw [List.countP_eq_zero]; intro a ha
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
            simp [ObjectAction.isTick_tick, ((hmemIdle y).mp hy).1]
          simp [h0, hpq]
        · by_cases hxq : x = q
          · rw [hxq]
            have h0 : (idleList.map (ObjectAction.tick (V := V))).countP
                (ObjectAction.isTick q) = 0 := by
              rw [List.countP_eq_zero]; intro a ha
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
              simp [ObjectAction.isTick_tick, ((hmemIdle y).mp hy).2]
            simp [h0, hpq.symm]
          · have hle : (idleList.map (ObjectAction.tick (V := V))).countP
                (ObjectAction.isTick x) ≤ 1 := countP_isTick_map_tick_le_one (V := V) hndIdle x
            have hpos : 0 < (idleList.map (ObjectAction.tick (V := V))).countP
                (ObjectAction.isTick x) :=
              List.countP_pos_iff.mpr ⟨.tick x,
                List.mem_map.mpr ⟨x, (hmemIdle x).mpr ⟨hxp, hxq⟩, rfl⟩,
                by simp [ObjectAction.isTick_tick]⟩
            simp only [hxp, hxq, ↓reduceIte, Nat.add_zero]; omega
      refine ⟨fun x => ?_, ?_, ?_, fun j hj => ?_, rfl⟩
      · rw [hs1_eq]
        by_cases hxp : x = p
        · rw [hxp]
          have hkp := hq_step.2.2.2.2.2.1 p hpq
          simp only [↓reduceIte, objRound1Solo_eq, Nat.sub_self, objTickRangeLocal_zero]
          exact ⟨hkp.1.trans hp_step.2.1,
            (congrArg (List.map Prod.snd) hkp.2.1).trans hp_step.2.2.1,
            hkp.2.2.1.trans hp_step.2.2.2.1, hkp.2.2.2.trans hp_step.2.2.2.2.1⟩
        · by_cases hxq : x = q
          · rw [hxq]
            simp only [hpq.symm, ↓reduceIte, objRound1Solo_eq, Nat.sub_self, objTickRangeLocal_zero]
            exact ⟨hq_step.2.1, hq_step.2.2.1, hq_step.2.2.2.1, hq_step.2.2.2.2.1⟩
          · simp only [hxp, hxq, ↓reduceIte, objRound1Idle_eq, objTickRangeLocal_succ,
              objTickRangeLocal_zero, Nat.add_zero]
            have hkq := hq_step.2.2.2.2.2.1 x hxq
            have hkp := hp_step.2.2.2.2.2.1 x hxp
            have htkx := obj_stepList_tick_only_proc π 0 x (s := π.initState)
              (acts := idleList.map ObjectAction.tick)
              (fun id hm => by obtain ⟨_, _, h⟩ := List.mem_map.mp hm; cases h)
              (fun w hm => by obtain ⟨_, _, h⟩ := List.mem_map.mp hm; cases h)
              (by
                have hle : (idleList.map (ObjectAction.tick (V := V))).countP
                    (ObjectAction.isTick x) ≤ 1 := countP_isTick_map_tick_le_one (V := V) hndIdle x
                have hpos : 0 < (idleList.map (ObjectAction.tick (V := V))).countP
                    (ObjectAction.isTick x) :=
                  List.countP_pos_iff.mpr ⟨.tick x,
                    List.mem_map.mpr ⟨x, (hmemIdle x).mpr ⟨hxp, hxq⟩, rfl⟩,
                    by simp [ObjectAction.isTick_tick]⟩
                omega)
            exact ⟨hkq.1.trans (hkp.1.trans htkx.1),
              (congrArg (List.map Prod.snd) (hkq.2.1.trans hkp.2.1)).trans htkx.2.1,
              hkq.2.2.1.trans (hkp.2.2.1.trans htkx.2.2.1),
              hkq.2.2.2.trans (hkp.2.2.2.trans htkx.2.2.2)⟩
      · rw [hs1_eq, hq_step.2.2.2.2.2.2.1, hp_step.2.2.2.2.2.2.1, htkIdle.2.1]; rfl
      · rw [hs1_eq, hq_step.2.2.2.2.2.2.2, hp_step.2.2.2.2.2.2.2, htkIdle.2.2.1]; rfl
      · have hj0 : j = 0 := by omega
        subst hj0; exact ⟨hen0, hcnt0⟩
    | succ m =>
      obtain ⟨hloc, hcr, hdel, hen, hsame⟩ := ih (by omega) (by omega)
      have hm1_lt : m + 1 < Δ := by omega
      have hev : (σ side).events (m + 1) = orderAll.map ObjectAction.tick := by
        change (objSplicedRec π Δ p q r_surv v₀ v₁ propFirst₀ propFirst₁ E₀ E₁
          orderE0Star orderE1Star orderF keys1_r0 keys1_r1 keys2_r0 keys2_r1 side (m + 1)).2 = _
        dsimp only [objSplicedRec]; simp [hm1_lt, orderAll]
      have hev_f : (σ false).events (m + 1) = orderAll.map ObjectAction.tick := by
        change (objSplicedRec π Δ p q r_surv v₀ v₁ propFirst₀ propFirst₁ E₀ E₁
          orderE0Star orderE1Star orderF keys1_r0 keys1_r1 keys2_r0 keys2_r1 false (m + 1)).2 = _
        dsimp only [objSplicedRec]; simp [hm1_lt, orderAll]
      have htk := obj_tickList_enabled π (m + 1) ((σ side).stateBefore π (m + 1)) orderAll
        (by simp [hcr])
      have hcnt : ∀ x, ((σ side).events (m + 1)).countP (ObjectAction.isTick x) = 1 := fun x => by
        rw [hev]; exact obj_tickList_nodup_countP hndAll hmemAll x
      refine ⟨fun x => ?_, ?_, ?_, fun j hj => ?_, ?_⟩
      · have hstep := obj_stepList_tick_only_proc π (m + 1) x
          (s := (σ side).stateBefore π (m + 1)) (acts := orderAll.map ObjectAction.tick)
          (fun id hm => by obtain ⟨_, _, h⟩ := List.mem_map.mp hm; cases h)
          (fun w hm => by obtain ⟨_, _, h⟩ := List.mem_map.mp hm; cases h)
          (obj_tickList_nodup_countP hndAll hmemAll x)
        rw [ObjectRun.stateBefore_succ, hev]
        obtain ⟨hp, hs, hpr, hrt⟩ := hloc x
        by_cases hxp : x = p
        · rw [hxp] at hp hs hpr hrt hstep ⊢
          simp only [↓reduceIte] at hp hs hpr hrt ⊢
          have hsub : m + 1 + 1 - 1 = (m + 1 - 1) + 1 := by omega
          have hadd : 1 + (m + 1 - 1) = m + 1 := by omega
          simp only [objRound1Solo_eq, hsub, objTickRangeLocal_succ, hadd]
          exact ⟨hstep.1.trans (by rw [hp, hs, hpr, hrt]; rfl),
            hstep.2.1.trans (by rw [hp, hs, hpr, hrt]; rfl),
            hstep.2.2.1.trans (by rw [hp, hs, hpr, hrt]; rfl),
            hstep.2.2.2.trans (by rw [hp, hs, hpr, hrt]; rfl)⟩
        · by_cases hxq : x = q
          · rw [hxq] at hp hs hpr hrt hstep ⊢
            simp only [hpq.symm, ↓reduceIte] at hp hs hpr hrt ⊢
            have hsub : m + 1 + 1 - 1 = (m + 1 - 1) + 1 := by omega
            have hadd : 1 + (m + 1 - 1) = m + 1 := by omega
            simp only [objRound1Solo_eq, hsub, objTickRangeLocal_succ, hadd]
            exact ⟨hstep.1.trans (by rw [hp, hs, hpr, hrt]; rfl),
              hstep.2.1.trans (by rw [hp, hs, hpr, hrt]; rfl),
              hstep.2.2.1.trans (by rw [hp, hs, hpr, hrt]; rfl),
              hstep.2.2.2.trans (by rw [hp, hs, hpr, hrt]; rfl)⟩
          · simp only [hxp, hxq, ↓reduceIte] at hp hs hpr hrt ⊢
            have hstep_idle : objRound1Idle π x (m + 1 + 1) =
                objTickLocal π x (m + 1) (objRound1Idle π x (m + 1)) := by
              simp [objRound1Idle_eq, objTickRangeLocal_succ]
            rw [hstep_idle]
            exact ⟨hstep.1.trans (by rw [hp, hs, hpr, hrt]),
              hstep.2.1.trans (by rw [hp, hs, hpr, hrt]),
              hstep.2.2.1.trans (by rw [hp, hs, hpr, hrt]),
              hstep.2.2.2.trans (by rw [hp, hs, hpr, hrt])⟩
      · rw [ObjectRun.stateBefore_succ, hev, htk.2.1, hcr]
      · rw [ObjectRun.stateBefore_succ, hev, htk.2.2.1, hdel]
      · by_cases hlt : j < m + 1
        · exact hen j hlt
        · have hjeq : j = m + 1 := by omega
          subst hjeq; exact ⟨hev ▸ htk.1, hcnt⟩
      · conv_lhs => rw [ObjectRun.stateBefore_succ]
        conv_rhs => rw [ObjectRun.stateBefore_succ]
        rw [hsame, hev, hev_f]

/-! ### Phase 2 Lemmas (`t = Δ` and `t = Δ + 1 .. 2 * Δ`) -/

/-- Exact transition and `Alive` indistinguishability at `t = Δ` for `objSplicedRun`. -/
theorem objSpliced_at_Δ {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) {Δ : ℕ} (hΔ : 0 < Δ)
    (p q r_surv : P) (hpq : p ≠ q) (v₀ v₁ : V) (propFirst₀ propFirst₁ : Bool)
    (F E₀Star E₁Star : Finset P)
    (hpF : p ∉ F) (hpE0 : p ∉ E₀Star) (hpE1 : p ∉ E₁Star)
    (hqF : q ∉ F) (hqE0 : q ∉ E₀Star) (hqE1 : q ∉ E₁Star)
    (hFE0 : Disjoint F E₀Star) (hFE1 : Disjoint F E₁Star) (hE01 : Disjoint E₀Star E₁Star)
    (orderE0Star orderE1Star orderF : List P)
    (hmemE0S : ∀ x, x ∈ orderE0Star ↔ x ∈ E₀Star)
    (hmemE1S : ∀ x, x ∈ orderE1Star ↔ x ∈ E₁Star)
    (hmemF : ∀ x, x ∈ orderF ↔ x ∈ F)
    (hndIdle : (orderE0Star ++ orderE1Star ++ orderF).Nodup)
    (hmemIdle : ∀ x, x ∈ orderE0Star ++ orderE1Star ++ orderF ↔ x ≠ p ∧ x ≠ q)
    (hndAll : ((orderE0Star ++ orderE1Star) ++ (orderF ++ [p, q])).Nodup)
    (hmemAll : ∀ x, x ∈ (orderE0Star ++ orderE1Star) ++ (orderF ++ [p, q]))
    (keys1_r0 keys1_r1 keys2_r0 keys2_r1 : P → List (P × ℕ))
    (hk1_r0 : ∀ x, x ∈ F ∪ E₀Star ∪ {p} →
      (keys1_r0 x).Nodup ∧
      ∀ sj ∈ keys1_r0 x, sj.1 ∈ F ∪ E₀Star ∪ {p} ∧
        ∃ pkt, (if sj.1 = p then objRound1Solo π p v₀ propFirst₀ Δ
                else objRound1Idle π sj.1 Δ).2.1[sj.2]? = some pkt ∧
          pkt.pkt.dest = x ∧ pkt.sendTime < Δ)
    (hk1_r1 : ∀ x, x ∈ F ∪ E₁Star ∪ {q} →
      (keys1_r1 x).Nodup ∧
      ∀ sj ∈ keys1_r1 x, sj.1 ∈ F ∪ E₁Star ∪ {q} ∧
        ∃ pkt, (if sj.1 = q then objRound1Solo π q v₁ propFirst₁ Δ
                else objRound1Idle π sj.1 Δ).2.1[sj.2]? = some pkt ∧
          pkt.pkt.dest = x ∧ pkt.sendTime < Δ)
    (side : Bool) :
    let E₀ := F ∪ E₀Star ∪ {p}
    let E₁ := F ∪ E₁Star ∪ {q}
    let Alive := E₀Star ∪ E₁Star
    let orderAlive := orderE0Star ++ orderE1Star
    let σ := objSplicedRun π Δ p q r_surv v₀ v₁ propFirst₀ propFirst₁ E₀ E₁
      orderE0Star orderE1Star orderF keys1_r0 keys1_r1 keys2_r0 keys2_r1
    let keys1Choice : P → List (P × ℕ) := fun x =>
      if x ∈ E₀Star then keys1_r0 x
      else if x ∈ E₁Star then keys1_r1 x
      else if side then (if x ∈ E₁ then keys1_r1 x else [])
      else (if x ∈ E₀ then keys1_r0 x else [])
    let sΔ := (σ side).stateBefore π Δ
    let sΔ_after := (σ side).stateAfter π Δ
    π.ListEnabled Δ sΔ ((σ side).events Δ) ∧
    (∀ x, ((σ side).events Δ).countP (ObjectAction.isTick x) = 1) ∧
    sΔ_after.crashed = ∅ ∧
    (∀ id ∈ sΔ_after.delivered, id < sΔ_after.sent.length) ∧
    (∀ id ∈ sΔ_after.delivered, ∃ pkt, sΔ.sent[id]? = some pkt ∧ pkt.sendTime < Δ) ∧
    (∀ x,
      let loc1 :=
        if x = p then objRound1Solo π p v₀ propFirst₀ Δ
        else if x = q then objRound1Solo π q v₁ propFirst₁ Δ
        else objRound1Idle π x Δ
      let locR := objRecvListLocal π x Δ loc1 (resolveKeyPkts sΔ.sent (keys1Choice x))
      let locA := objTickLocal π x Δ locR
      sΔ_after.proc x = locA.1 ∧
      (sentBy sΔ_after.sent x).map Prod.snd = locA.2.1 ∧
      sΔ_after.proposed x = locA.2.2.1 ∧
      sΔ_after.returned x = locA.2.2.2) ∧
    (∃ sMid : ObjectState P S M V,
      (∀ x ∈ Alive, sΔ_after.proc x = sMid.proc x ∧
        sΔ_after.proposed x = sMid.proposed x ∧ sΔ_after.returned x = sMid.returned x) ∧
      objPendingAlivePkts sΔ_after Alive = objPendingAlivePkts sMid Alive ∧
      sMid = π.stepList Δ ((σ false).stateBefore π Δ)
        ((orderE0Star.flatMap fun x =>
            (resolveKeyIds ((σ false).stateBefore π Δ).sent (keys1_r0 x)).map
              ObjectAction.deliver) ++
          (orderE1Star.flatMap fun x =>
            (resolveKeyIds ((σ false).stateBefore π Δ).sent (keys1_r1 x)).map
              ObjectAction.deliver) ++
          orderAlive.map ObjectAction.tick)) := by
  intro E₀ E₁ Alive orderAlive σ keys1Choice sΔ sΔ_after
  let Crash : Finset P := F ∪ {p, q}
  let orderCrash := orderF ++ [p, q]
  let orderAll := orderAlive ++ orderCrash
  have hmemAlive : ∀ x, x ∈ orderAlive ↔ x ∈ Alive := by
    intro x; simp [orderAlive, Alive, hmemE0S, hmemE1S]
  have hmemCrash : ∀ x, x ∈ orderCrash ↔ x ∈ Crash := by
    intro x
    simp only [orderCrash, Crash, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      hmemF, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  have hdisj_AC : Disjoint Alive Crash := by
    rw [Finset.disjoint_left]; intro x hxA hxC
    rcases Finset.mem_union.mp hxC with hxF | hxPQ
    · rcases Finset.mem_union.mp hxA with h0 | h1
      · exact Finset.disjoint_left.mp hFE0 hxF h0
      · exact Finset.disjoint_left.mp hFE1 hxF h1
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxPQ
      rcases hxPQ with hxp | hxq
      · rw [hxp] at hxA
        rcases Finset.mem_union.mp hxA with h | h
        · exact hpE0 h
        · exact hpE1 h
      · rw [hxq] at hxA
        rcases Finset.mem_union.mp hxA with h | h
        · exact hqE0 h
        · exact hqE1 h
  have hloc1_r0 : ∀ x ∈ E₀,
      (if x = p then objRound1Solo π p v₀ propFirst₀ Δ
       else if x = q then objRound1Solo π q v₁ propFirst₁ Δ
       else objRound1Idle π x Δ) =
      (if x = p then objRound1Solo π p v₀ propFirst₀ Δ else objRound1Idle π x Δ) := by
    intro x hx; by_cases hxp : x = p
    · simp [hxp]
    · have hxq : x ≠ q := by
        rintro rfl; simp only [E₀, Finset.mem_union, Finset.mem_singleton] at hx
        rcases hx with (hF | h0) | hqp
        · exact hqF hF
        · exact hqE0 h0
        · exact hpq hqp.symm
      simp [hxp, hxq]
  have hloc1_r1 : ∀ x ∈ E₁,
      (if x = p then objRound1Solo π p v₀ propFirst₀ Δ
       else if x = q then objRound1Solo π q v₁ propFirst₁ Δ
       else objRound1Idle π x Δ) =
      (if x = q then objRound1Solo π q v₁ propFirst₁ Δ else objRound1Idle π x Δ) := by
    intro x hx; by_cases hxq : x = q
    · simp [hxq, hpq.symm]
    · have hxp : x ≠ p := by
        rintro rfl; simp only [E₁, Finset.mem_union, Finset.mem_singleton] at hx
        rcases hx with (hF | h1) | hpq'
        · exact hpF hF
        · exact hpE1 h1
        · exact hpq hpq'
      simp [hxp, hxq]
  obtain ⟨h1loc, h1cr, h1del, _, h1same⟩ := objSpliced_round1 π p q r_surv hpq v₀ v₁
    propFirst₀ propFirst₁ E₀ E₁ orderE0Star orderE1Star orderF keys1_r0 keys1_r1 keys2_r0 keys2_r1
    hndIdle hmemIdle hndAll hmemAll side Δ hΔ (Nat.le_refl Δ)
  let dsAlive : List (ObjectAction P V) :=
    orderE0Star.flatMap (fun x =>
      (resolveKeyIds sΔ.sent (keys1_r0 x)).map ObjectAction.deliver) ++
    orderE1Star.flatMap (fun x =>
      (resolveKeyIds sΔ.sent (keys1_r1 x)).map ObjectAction.deliver)
  let dsCrash : List (ObjectAction P V) :=
    orderCrash.flatMap (fun x =>
      let ks :=
        if side then (if x ∈ E₁ then keys1_r1 x else [])
        else (if x ∈ E₀ then keys1_r0 x else [])
      (resolveKeyIds sΔ.sent ks).map ObjectAction.deliver)
  have hevΔ : (σ side).events Δ =
      dsAlive ++ dsCrash ++ orderAlive.map ObjectAction.tick ++
        orderCrash.map ObjectAction.tick := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hΔ)
    have hm' : m + 1 = Δ := hm.symm
    have heq : (σ side).events Δ =
        (objSplicedRec π Δ p q r_surv v₀ v₁ propFirst₀ propFirst₁ E₀ E₁
          orderE0Star orderE1Star orderF keys1_r0 keys1_r1 keys2_r0 keys2_r1 side (m + 1)).2 := by
      rw [hm']; rfl
    have hsΔ_eq : sΔ =
        π.stepList m
          (objSplicedRec π Δ p q r_surv v₀ v₁ propFirst₀ propFirst₁ E₀ E₁
            orderE0Star orderE1Star orderF keys1_r0 keys1_r1 keys2_r0 keys2_r1 side m).1
          (objSplicedRec π Δ p q r_surv v₀ v₁ propFirst₀ propFirst₁ E₀ E₁
            orderE0Star orderE1Star orderF keys1_r0 keys1_r1 keys2_r0 keys2_r1 side m).2 := by
      dsimp only [sΔ]; conv_lhs => rw [hm]
      rw [ObjectRun.stateBefore_succ, objSplicedRun_stateBefore]; rfl
    rw [heq]; dsimp only [objSplicedRec]
    simp only [hm', lt_irrefl, ↓reduceIte, ← hsΔ_eq]; rfl
  have hds_eq : dsAlive ++ dsCrash =
      orderAll.flatMap (fun x =>
        (resolveKeyIds sΔ.sent (keys1Choice x)).map ObjectAction.deliver) := by
    dsimp only [dsAlive, dsCrash, orderAll, orderAlive]
    simp only [List.flatMap_append]
    apply congrArg₂ (· ++ ·)
    · apply congrArg₂ (· ++ ·)
      · apply obj_list_flatMap_congr; intro x hx
        simp [keys1Choice, (hmemE0S x).mp hx]
      · apply obj_list_flatMap_congr; intro x hx
        have hx1 := (hmemE1S x).mp hx
        simp [keys1Choice, hx1, Finset.disjoint_right.mp hE01 hx1]
    · apply obj_list_flatMap_congr; intro x hx
      have hxC := (hmemCrash x).mp hx
      have hn0 : x ∉ E₀Star := fun h =>
        Finset.disjoint_left.mp hdisj_AC (Finset.mem_union_left _ h) hxC
      have hn1 : x ∉ E₁Star := fun h =>
        Finset.disjoint_left.mp hdisj_AC (Finset.mem_union_right _ h) hxC
      simp [keys1Choice, hn0, hn1]
  have hnd_k : ∀ x ∈ orderAll, (keys1Choice x).Nodup := by
    intro x _; dsimp only [keys1Choice]
    by_cases h0 : x ∈ E₀Star
    · simp only [h0, ↓reduceIte]
      exact (hk1_r0 x (Finset.mem_union_left _ (Finset.mem_union_right _ h0))).1
    · by_cases h1 : x ∈ E₁Star
      · simp only [h0, h1, ↓reduceIte]
        exact (hk1_r1 x (Finset.mem_union_left _ (Finset.mem_union_right _ h1))).1
      · simp only [h0, h1, ↓reduceIte]
        cases side with
        | true =>
          by_cases hE1 : x ∈ E₁
          · simp only [hE1, ↓reduceIte]; exact (hk1_r1 x hE1).1
          · simp [hE1]
        | false =>
          by_cases hE0 : x ∈ E₀
          · simp only [hE0, ↓reduceIte]; exact (hk1_r0 x hE0).1
          · simp [hE0]
  have hok_k : ∀ x ∈ orderAll, ∀ sj ∈ keys1Choice x,
      ∃ id pkt, (sentBy sΔ.sent sj.1)[sj.2]? = some (id, pkt) ∧
        pkt.pkt.dest = x ∧ id ∉ sΔ.delivered ∧ pkt.sendTime < Δ := by
    intro x _ sj hsj
    have hfrom0 : x ∈ E₀ → sj ∈ keys1_r0 x →
        ∃ id pkt, (sentBy sΔ.sent sj.1)[sj.2]? = some (id, pkt) ∧
          pkt.pkt.dest = x ∧ id ∉ sΔ.delivered ∧ pkt.sendTime < Δ := by
      intro hx0 hsj0
      obtain ⟨hsj_in, pkt, hpkt, hdest, hlt⟩ := (hk1_r0 x hx0).2 sj hsj0
      have hsent_eq : (sentBy sΔ.sent sj.1).map Prod.snd =
          (if sj.1 = p then objRound1Solo π p v₀ propFirst₀ Δ
           else objRound1Idle π sj.1 Δ).2.1 :=
        (h1loc sj.1).2.1.trans (congrArg (fun l => l.2.1) (hloc1_r0 sj.1 hsj_in))
      rw [← hsent_eq, List.getElem?_map] at hpkt
      cases hby : (sentBy sΔ.sent sj.1)[sj.2]? with
      | none => simp [hby] at hpkt
      | some pr =>
        rcases pr with ⟨id, pkt'⟩
        simp only [hby, Option.map_some, Option.some.injEq] at hpkt
        exact ⟨id, pkt', rfl, hpkt.symm ▸ hdest, by rw [h1del]; simp, hpkt.symm ▸ hlt⟩
    have hfrom1 : x ∈ E₁ → sj ∈ keys1_r1 x →
        ∃ id pkt, (sentBy sΔ.sent sj.1)[sj.2]? = some (id, pkt) ∧
          pkt.pkt.dest = x ∧ id ∉ sΔ.delivered ∧ pkt.sendTime < Δ := by
      intro hx1 hsj1
      obtain ⟨hsj_in, pkt, hpkt, hdest, hlt⟩ := (hk1_r1 x hx1).2 sj hsj1
      have hsent_eq : (sentBy sΔ.sent sj.1).map Prod.snd =
          (if sj.1 = q then objRound1Solo π q v₁ propFirst₁ Δ
           else objRound1Idle π sj.1 Δ).2.1 :=
        (h1loc sj.1).2.1.trans (congrArg (fun l => l.2.1) (hloc1_r1 sj.1 hsj_in))
      rw [← hsent_eq, List.getElem?_map] at hpkt
      cases hby : (sentBy sΔ.sent sj.1)[sj.2]? with
      | none => simp [hby] at hpkt
      | some pr =>
        rcases pr with ⟨id, pkt'⟩
        simp only [hby, Option.map_some, Option.some.injEq] at hpkt
        exact ⟨id, pkt', rfl, hpkt.symm ▸ hdest, by rw [h1del]; simp, hpkt.symm ▸ hlt⟩
    dsimp only [keys1Choice] at hsj
    by_cases h0 : x ∈ E₀Star
    · simp only [h0, ↓reduceIte] at hsj
      exact hfrom0 (Finset.mem_union_left _ (Finset.mem_union_right _ h0)) hsj
    · by_cases h1 : x ∈ E₁Star
      · simp only [h0, h1, ↓reduceIte] at hsj
        exact hfrom1 (Finset.mem_union_left _ (Finset.mem_union_right _ h1)) hsj
      · simp only [h0, h1, ↓reduceIte] at hsj
        cases side with
        | true =>
          by_cases hE1 : x ∈ E₁
          · simp only [hE1, ↓reduceIte] at hsj; exact hfrom1 hE1 hsj
          · simp [hE1] at hsj
        | false =>
          by_cases hE0 : x ∈ E₀
          · simp only [hE0, ↓reduceIte] at hsj; exact hfrom0 hE0 hsj
          · simp [hE0] at hsj
  have hrep := obj_replayKeys_over_list π Δ sΔ orderAll keys1Choice hndAll
    (fun x _ => by rw [h1cr]; simp) hnd_k
    (fun x hx sj hsj => by
      obtain ⟨id, pkt, hby, hdest, hnd, _⟩ := hok_k x hx sj hsj
      exact ⟨id, pkt, hby, hdest, hnd⟩)
  set sΔ_del := π.stepList Δ sΔ (dsAlive ++ dsCrash)
  have hsΔ_del_eq : sΔ_del = π.stepList Δ sΔ
      (orderAll.flatMap fun x =>
        (resolveKeyIds sΔ.sent (keys1Choice x)).map ObjectAction.deliver) := by
    dsimp only [sΔ_del]; rw [hds_eq]
  have htkAll := obj_tickList_enabled π Δ sΔ_del orderAll
    (by rw [hsΔ_del_eq, hrep.2.2.2.1, h1cr]; simp)
  have hevΔ_alt : (σ side).events Δ =
      (dsAlive ++ dsCrash) ++ orderAll.map ObjectAction.tick := by
    rw [hevΔ, show orderAll = orderAlive ++ orderCrash from rfl]
    simp only [List.map_append, List.append_assoc]
  have henΔ : π.ListEnabled Δ sΔ ((σ side).events Δ) := by
    rw [hevΔ_alt, ObjectProtocol.listEnabled_append]
    exact ⟨hds_eq ▸ hrep.1, htkAll.1⟩
  have hcntΔ : ∀ x, ((σ side).events Δ).countP (ObjectAction.isTick x) = 1 := by
    intro x
    rw [hevΔ_alt, hds_eq, List.countP_append, obj_flatMap_deliver_countP_zero, Nat.zero_add]
    exact obj_tickList_nodup_countP hndAll hmemAll x
  have hcr_after : sΔ_after.crashed = ∅ := by
    dsimp only [sΔ_after]
    rw [ObjectRun.stateAfter_eq, hevΔ_alt, ObjectProtocol.stepList_append, htkAll.2.1,
      hsΔ_del_eq, hrep.2.2.2.1, h1cr]
  have hlt_after : ∀ id ∈ sΔ_after.delivered, id < sΔ_after.sent.length := by
    dsimp only [sΔ_after]; rw [ObjectRun.stateAfter_eq]
    exact obj_stepList_delivered_lt π Δ henΔ (by rw [h1del]; simp)
  have hdel_ltΔ : ∀ id ∈ sΔ_after.delivered, ∃ pkt, sΔ.sent[id]? = some pkt ∧ pkt.sendTime < Δ := by
    intro id hid
    dsimp only [sΔ_after] at hid
    rw [ObjectRun.stateAfter_eq, hevΔ_alt, ObjectProtocol.stepList_append, htkAll.2.2.1,
      hsΔ_del_eq, hrep.2.2.2.2] at hid
    rcases hid with h0 | ⟨x, hx, hid_res⟩
    · rw [h1del] at h0; cases h0
    · rw [resolveKeyIds_eq, List.mem_filterMap] at hid_res
      obtain ⟨sj, hsj, hmap⟩ := hid_res
      obtain ⟨id', pkt, hby, _, _, hlt⟩ := hok_k x hx sj hsj
      rw [hby] at hmap; simp only [Option.map_some, Option.some.injEq] at hmap
      subst hmap; exact ⟨pkt, (sentBy_getElem?_spec hby).1, hlt⟩
  have hloc_after : ∀ x,
      let loc1 :=
        if x = p then objRound1Solo π p v₀ propFirst₀ Δ
        else if x = q then objRound1Solo π q v₁ propFirst₁ Δ
        else objRound1Idle π x Δ
      let locR := objRecvListLocal π x Δ loc1 (resolveKeyPkts sΔ.sent (keys1Choice x))
      let locA := objTickLocal π x Δ locR
      sΔ_after.proc x = locA.1 ∧ (sentBy sΔ_after.sent x).map Prod.snd = locA.2.1 ∧
      sΔ_after.proposed x = locA.2.2.1 ∧ sΔ_after.returned x = locA.2.2.2 := by
    intro x
    have htkx := obj_stepList_tick_only_proc π Δ x (s := sΔ_del)
      (acts := orderAll.map ObjectAction.tick)
      (fun id hm => by obtain ⟨_, _, h⟩ := List.mem_map.mp hm; cases h)
      (fun w hm => by obtain ⟨_, _, h⟩ := List.mem_map.mp hm; cases h)
      (obj_tickList_nodup_countP hndAll hmemAll x)
    have hx_rep := hrep.2.1 x (hmemAll x)
    obtain ⟨hp1, hs1, hpr1, hrt1⟩ := h1loc x
    dsimp only [sΔ_after]
    rw [ObjectRun.stateAfter_eq, hevΔ_alt, ObjectProtocol.stepList_append]
    dsimp only [] at htkx hx_rep
    have h4 : sΔ_del.proc x = (objRecvListLocal π x Δ
        (if x = p then objRound1Solo π p v₀ propFirst₀ Δ
         else if x = q then objRound1Solo π q v₁ propFirst₁ Δ
         else objRound1Idle π x Δ)
        (resolveKeyPkts sΔ.sent (keys1Choice x))).1 ∧
        (sentBy sΔ_del.sent x).map Prod.snd = (objRecvListLocal π x Δ
        (if x = p then objRound1Solo π p v₀ propFirst₀ Δ
         else if x = q then objRound1Solo π q v₁ propFirst₁ Δ
         else objRound1Idle π x Δ)
        (resolveKeyPkts sΔ.sent (keys1Choice x))).2.1 ∧
        sΔ_del.proposed x = (objRecvListLocal π x Δ
        (if x = p then objRound1Solo π p v₀ propFirst₀ Δ
         else if x = q then objRound1Solo π q v₁ propFirst₁ Δ
         else objRound1Idle π x Δ)
        (resolveKeyPkts sΔ.sent (keys1Choice x))).2.2.1 ∧
        sΔ_del.returned x = (objRecvListLocal π x Δ
        (if x = p then objRound1Solo π p v₀ propFirst₀ Δ
         else if x = q then objRound1Solo π q v₁ propFirst₁ Δ
         else objRound1Idle π x Δ)
        (resolveKeyPkts sΔ.sent (keys1Choice x))).2.2.2 := by
      rw [hsΔ_del_eq, hx_rep.1, hx_rep.2.1, hx_rep.2.2.1, hx_rep.2.2.2, hp1, hs1, hpr1, hrt1]
      exact ⟨rfl, rfl, rfl, rfl⟩
    rw [h4.1, h4.2.1, h4.2.2.1, h4.2.2.2] at htkx
    exact htkx
  -- `Alive` agreement via `obj_stepList_outside_preserves`.
  have hds_en_split : π.ListEnabled Δ sΔ dsAlive ∧
      π.ListEnabled Δ (π.stepList Δ sΔ dsAlive) dsCrash :=
    (ObjectProtocol.listEnabled_append (π := π)).mp (hds_eq ▸ hrep.1)
  set s1 := π.stepList Δ sΔ dsAlive
  set s2 := π.stepList Δ s1 dsCrash
  set s3 := π.stepList Δ s2 (orderAlive.map ObjectAction.tick)
  have hlt_s1 : ∀ id ∈ s1.delivered, id < s1.sent.length :=
    obj_stepList_delivered_lt π Δ hds_en_split.1 (by rw [h1del]; simp)
  have hkeep_dsCrash := obj_stepList_outside_preserves π Alive Δ s1 dsCrash
    hds_en_split.2 hlt_s1 (fun a ha => by
      obtain ⟨x, hx, ha_x⟩ := List.mem_flatMap.mp ha
      obtain ⟨id, hid, rfl⟩ := List.mem_map.mp ha_x
      have hxC := (hmemCrash x).mp hx
      have hx_notA : x ∉ Alive := Finset.disjoint_right.mp hdisj_AC hxC
      have hkx_eq : (if side then (if x ∈ E₁ then keys1_r1 x else [])
          else (if x ∈ E₀ then keys1_r0 x else [])) = keys1Choice x := by
        have hn0 : x ∉ E₀Star := fun h => hx_notA (Finset.mem_union_left _ h)
        have hn1 : x ∉ E₁Star := fun h => hx_notA (Finset.mem_union_right _ h)
        simp [keys1Choice, hn0, hn1]
      rw [hkx_eq, resolveKeyIds_eq, List.mem_filterMap] at hid
      obtain ⟨sj, hsj, hmap⟩ := hid
      obtain ⟨id', pkt, hby, hdest, _, _⟩ := hok_k x (hmemAll x) sj hsj
      rw [hby] at hmap; simp only [Option.map_some, Option.some.injEq] at hmap; subst hmap
      exact ⟨pkt, list_prefix_getElem?_eq_some (π.stepList_sent_prefix Δ sΔ dsAlive)
        (sentBy_getElem?_spec hby).1, hdest.symm ▸ hx_notA⟩)
  have hlt_s2 : ∀ id ∈ s2.delivered, id < s2.sent.length :=
    obj_stepList_delivered_lt π Δ hds_en_split.2 hlt_s1
  have hs1_cr : s1.crashed = ∅ :=
    (obj_no_crash_preserves_crashed π Δ dsAlive sΔ fun r hm => by
      rcases List.mem_append.mp hm with h1 | h2
      · obtain ⟨_, _, h1'⟩ := List.mem_flatMap.mp h1
        obtain ⟨_, _, h⟩ := List.mem_map.mp h1'; cases h
      · obtain ⟨_, _, h2'⟩ := List.mem_flatMap.mp h2
        obtain ⟨_, _, h⟩ := List.mem_map.mp h2'; cases h).trans h1cr
  have hs2_cr : s2.crashed = ∅ := by
    have h2_eq : s2 = sΔ_del := by
      dsimp only [s2, s1, sΔ_del]; rw [← ObjectProtocol.stepList_append]
    rw [h2_eq, hsΔ_del_eq, hrep.2.2.2.1, h1cr]
  have hag_s2_s1 : ObjAliveAgree Alive s2 s1 := {
    proc_eq := hkeep_dsCrash.1
    proposed_eq := hkeep_dsCrash.2.1
    returned_eq := hkeep_dsCrash.2.2.1
    pending_eq := hkeep_dsCrash.2.2.2
    crashed_disj₁ := fun _ _ => by simp [hs2_cr]
    crashed_disj₂ := fun _ _ => by simp [hs1_cr] }
  have htkAlive_ag := obj_tickAlive_agree π Alive Δ orderAlive
    (fun x hx => (hmemAlive x).mp hx) hag_s2_s1 hlt_s2 hlt_s1
  have htkAlive_en := obj_tickList_enabled π Δ s2 orderAlive (by simp [hs2_cr])
  have hlt_s3 : ∀ id ∈ s3.delivered, id < s3.sent.length :=
    obj_stepList_delivered_lt π Δ htkAlive_en.1 hlt_s2
  have htkCrash_en := obj_tickList_enabled π Δ s3 orderCrash
    (by rw [htkAlive_en.2.1, hs2_cr]; simp)
  have hkeep_tkCrash := obj_stepList_outside_preserves π Alive Δ s3
    (orderCrash.map ObjectAction.tick) htkCrash_en.1 hlt_s3 (fun a ha => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact Finset.disjoint_right.mp hdisj_AC ((hmemCrash x).mp hx))
  have hafter_eq : sΔ_after = π.stepList Δ s3 (orderCrash.map ObjectAction.tick) := by
    dsimp only [sΔ_after]
    rw [ObjectRun.stateAfter_eq, hevΔ, ObjectProtocol.stepList_append,
      ObjectProtocol.stepList_append, ObjectProtocol.stepList_append]
  set sMid := π.stepList Δ s1 (orderAlive.map ObjectAction.tick)
  have hsMid_eq : sMid = π.stepList Δ ((σ false).stateBefore π Δ)
      ((orderE0Star.flatMap fun x =>
          (resolveKeyIds ((σ false).stateBefore π Δ).sent (keys1_r0 x)).map
            ObjectAction.deliver) ++
        (orderE1Star.flatMap fun x =>
          (resolveKeyIds ((σ false).stateBefore π Δ).sent (keys1_r1 x)).map
            ObjectAction.deliver) ++
        orderAlive.map ObjectAction.tick) := by
    dsimp only [sMid, s1, dsAlive]
    rw [← ObjectProtocol.stepList_append, show sΔ = (σ false).stateBefore π Δ from h1same]
  refine ⟨henΔ, hcntΔ, hcr_after, hlt_after, hdel_ltΔ, hloc_after, sMid, ?_, ?_, hsMid_eq⟩
  · intro x hx; rw [hafter_eq]
    exact ⟨(hkeep_tkCrash.1 x hx).trans (htkAlive_ag.proc_eq x hx),
      (hkeep_tkCrash.2.1 x hx).trans (htkAlive_ag.proposed_eq x hx),
      (hkeep_tkCrash.2.2.1 x hx).trans (htkAlive_ag.returned_eq x hx)⟩
  · rw [hafter_eq]; exact hkeep_tkCrash.2.2.2.trans htkAlive_ag.pending_eq

/-- Round-2 local-state and `Alive` indistinguishability invariants for `objSplicedRun` over
`Δ + 1 ≤ Δ + k + 1 ≤ 2 * Δ`. -/
theorem objSpliced_round2 {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) {Δ : ℕ} (hΔ : 0 < Δ)
    (p q r_surv : P) (hpq : p ≠ q) (v₀ v₁ : V) (propFirst₀ propFirst₁ : Bool)
    (F E₀Star E₁Star : Finset P)
    (hpF : p ∉ F) (hpE0 : p ∉ E₀Star) (hpE1 : p ∉ E₁Star)
    (hqF : q ∉ F) (hqE0 : q ∉ E₀Star) (hqE1 : q ∉ E₁Star)
    (hFE0 : Disjoint F E₀Star) (hFE1 : Disjoint F E₁Star) (hE01 : Disjoint E₀Star E₁Star)
    (orderE0Star orderE1Star orderF : List P)
    (hmemE0S : ∀ x, x ∈ orderE0Star ↔ x ∈ E₀Star)
    (hmemE1S : ∀ x, x ∈ orderE1Star ↔ x ∈ E₁Star)
    (hmemF : ∀ x, x ∈ orderF ↔ x ∈ F)
    (hndIdle : (orderE0Star ++ orderE1Star ++ orderF).Nodup)
    (hmemIdle : ∀ x, x ∈ orderE0Star ++ orderE1Star ++ orderF ↔ x ≠ p ∧ x ≠ q)
    (hndAll : ((orderE0Star ++ orderE1Star) ++ (orderF ++ [p, q])).Nodup)
    (hmemAll : ∀ x, x ∈ (orderE0Star ++ orderE1Star) ++ (orderF ++ [p, q]))
    (keys1_r0 keys1_r1 keys2_r0 keys2_r1 : P → List (P × ℕ))
    (hk1_r0 : ∀ x, x ∈ F ∪ E₀Star ∪ {p} →
      (keys1_r0 x).Nodup ∧
      ∀ sj ∈ keys1_r0 x, sj.1 ∈ F ∪ E₀Star ∪ {p} ∧
        ∃ pkt, (if sj.1 = p then objRound1Solo π p v₀ propFirst₀ Δ
                else objRound1Idle π sj.1 Δ).2.1[sj.2]? = some pkt ∧
          pkt.pkt.dest = x ∧ pkt.sendTime < Δ)
    (hk1_r1 : ∀ x, x ∈ F ∪ E₁Star ∪ {q} →
      (keys1_r1 x).Nodup ∧
      ∀ sj ∈ keys1_r1 x, sj.1 ∈ F ∪ E₁Star ∪ {q} ∧
        ∃ pkt, (if sj.1 = q then objRound1Solo π q v₁ propFirst₁ Δ
                else objRound1Idle π sj.1 Δ).2.1[sj.2]? = some pkt ∧
          pkt.pkt.dest = x ∧ pkt.sendTime < Δ) :
    let E₀ := F ∪ E₀Star ∪ {p}
    let E₁ := F ∪ E₁Star ∪ {q}
    let Alive := E₀Star ∪ E₁Star
    let σ := objSplicedRun π Δ p q r_surv v₀ v₁ propFirst₀ propFirst₁ E₀ E₁
      orderE0Star orderE1Star orderF keys1_r0 keys1_r1 keys2_r0 keys2_r1
    let keys1Choice : Bool → P → List (P × ℕ) := fun side x =>
      if x ∈ E₀Star then keys1_r0 x
      else if x ∈ E₁Star then keys1_r1 x
      else if side then (if x ∈ E₁ then keys1_r1 x else [])
      else (if x ∈ E₀ then keys1_r0 x else [])
    ∀ k < Δ,
      (∀ side : Bool,
        let st := (σ side).stateBefore π (Δ + k + 1)
        st.crashed = ∅ ∧
        (∀ id ∈ st.delivered, id < st.sent.length) ∧
        (∀ id ∈ st.delivered, ∃ pkt, ((σ side).stateBefore π Δ).sent[id]? = some pkt ∧
          pkt.sendTime < Δ) ∧
        (∀ j, j ≤ Δ + k → π.ListEnabled j ((σ side).stateBefore π j) ((σ side).events j) ∧
          ∀ x, ((σ side).events j).countP (ObjectAction.isTick x) = 1) ∧
        (∀ x,
          let loc1 :=
            if x = p then objRound1Solo π p v₀ propFirst₀ Δ
            else if x = q then objRound1Solo π q v₁ propFirst₁ Δ
            else objRound1Idle π x Δ
          let locR := objRecvListLocal π x Δ loc1
            (resolveKeyPkts ((σ side).stateBefore π Δ).sent (keys1Choice side x))
          let loc2 := objTickRangeLocal π x Δ (k + 1) locR
          st.proc x = loc2.1 ∧ (sentBy st.sent x).map Prod.snd = loc2.2.1 ∧
          st.proposed x = loc2.2.2.1 ∧ st.returned x = loc2.2.2.2)) ∧
      ObjAliveAgree Alive ((σ true).stateBefore π (Δ + k + 1))
        ((σ false).stateBefore π (Δ + k + 1)) := by
  intro E₀ E₁ Alive σ keys1Choice k
  let Crash : Finset P := F ∪ {p, q}
  let orderAlive := orderE0Star ++ orderE1Star
  let orderCrash := orderF ++ [p, q]
  let orderAll := orderAlive ++ orderCrash
  have hmemAlive : ∀ x, x ∈ orderAlive ↔ x ∈ Alive := by
    intro x; simp [orderAlive, Alive, hmemE0S, hmemE1S]
  have hmemCrash : ∀ x, x ∈ orderCrash ↔ x ∈ Crash := by
    intro x
    simp only [orderCrash, Crash, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      hmemF, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  have hdisj_AC : Disjoint Alive Crash := by
    rw [Finset.disjoint_left]; intro x hxA hxC
    rcases Finset.mem_union.mp hxC with hxF | hxPQ
    · rcases Finset.mem_union.mp hxA with h0 | h1
      · exact Finset.disjoint_left.mp hFE0 hxF h0
      · exact Finset.disjoint_left.mp hFE1 hxF h1
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxPQ
      rcases hxPQ with hxp | hxq
      · rw [hxp] at hxA
        rcases Finset.mem_union.mp hxA with h | h
        · exact hpE0 h
        · exact hpE1 h
      · rw [hxq] at hxA
        rcases Finset.mem_union.mp hxA with h | h
        · exact hqE0 h
        · exact hqE1 h
  induction k with
  | zero =>
    intro _
    have ht := objSpliced_at_Δ π hΔ p q r_surv hpq v₀ v₁ propFirst₀ propFirst₁ F E₀Star E₁Star
      hpF hpE0 hpE1 hqF hqE0 hqE1 hFE0 hFE1 hE01 orderE0Star orderE1Star orderF
      hmemE0S hmemE1S hmemF hndIdle hmemIdle hndAll hmemAll keys1_r0 keys1_r1 keys2_r0 keys2_r1
      hk1_r0 hk1_r1 true
    have hf := objSpliced_at_Δ π hΔ p q r_surv hpq v₀ v₁ propFirst₀ propFirst₁ F E₀Star E₁Star
      hpF hpE0 hpE1 hqF hqE0 hqE1 hFE0 hFE1 hE01 orderE0Star orderE1Star orderF
      hmemE0S hmemE1S hmemF hndIdle hmemIdle hndAll hmemAll keys1_r0 keys1_r1 keys2_r0 keys2_r1
      hk1_r0 hk1_r1 false
    obtain ⟨sMid_t, hMt1, hMt2, hMt3⟩ := ht.2.2.2.2.2.2
    obtain ⟨sMid_f, hMf1, hMf2, hMf3⟩ := hf.2.2.2.2.2.2
    have hsMid_eq : sMid_t = sMid_f := hMt3.trans hMf3.symm
    refine ⟨fun side => ?_, {
      proc_eq := fun x hx => (hMt1 x hx).1.trans (hsMid_eq ▸ (hMf1 x hx).1.symm)
      proposed_eq := fun x hx => (hMt1 x hx).2.1.trans (hsMid_eq ▸ (hMf1 x hx).2.1.symm)
      returned_eq := fun x hx => (hMt1 x hx).2.2.trans (hsMid_eq ▸ (hMf1 x hx).2.2.symm)
      pending_eq := hMt2.trans (hsMid_eq ▸ hMf2.symm)
      crashed_disj₁ := fun _ _ => by
        rw [show (σ true).stateBefore π (Δ + 0 + 1) = (σ true).stateAfter π Δ from rfl,
          ht.2.2.1]; simp
      crashed_disj₂ := fun _ _ => by
        rw [show (σ false).stateBefore π (Δ + 0 + 1) = (σ false).stateAfter π Δ from rfl,
          hf.2.2.1]; simp }⟩
    have hs := objSpliced_at_Δ π hΔ p q r_surv hpq v₀ v₁ propFirst₀ propFirst₁ F E₀Star E₁Star
      hpF hpE0 hpE1 hqF hqE0 hqE1 hFE0 hFE1 hE01 orderE0Star orderE1Star orderF
      hmemE0S hmemE1S hmemF hndIdle hmemIdle hndAll hmemAll keys1_r0 keys1_r1 keys2_r0 keys2_r1
      hk1_r0 hk1_r1 side
    obtain ⟨_, _, _, h1en, _⟩ := objSpliced_round1 π p q r_surv hpq v₀ v₁
      propFirst₀ propFirst₁ E₀ E₁ orderE0Star orderE1Star orderF keys1_r0 keys1_r1 keys2_r0 keys2_r1
      hndIdle hmemIdle hndAll hmemAll side Δ hΔ (Nat.le_refl Δ)
    refine ⟨hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, fun j hj => ?_, fun x => ?_⟩
    · by_cases hlt : j < Δ
      · exact h1en j hlt
      · have hjΔ : j = Δ := by omega
        subst hjΔ; exact ⟨hs.1, hs.2.1⟩
    · exact hs.2.2.2.2.2.1 x
  | succ m ih =>
    intro hm
    obtain ⟨hprev, hag_prev⟩ := ih (by omega)
    have hev_step : ∀ side : Bool,
        (σ side).events (Δ + m + 1) = orderAll.map ObjectAction.tick := by
      intro side
      change (objSplicedRec π Δ p q r_surv v₀ v₁ propFirst₀ propFirst₁ E₀ E₁
        orderE0Star orderE1Star orderF keys1_r0 keys1_r1 keys2_r0 keys2_r1 side
        ((Δ + m) + 1)).2 = _
      dsimp only [objSplicedRec]
      have h1 : ¬ (Δ + m + 1 < Δ) := by omega
      have h2 : ¬ (Δ + m + 1 = Δ) := by omega
      have h3 : Δ + m + 1 < 2 * Δ := by omega
      simp [h1, h2, h3, orderAll, orderAlive, orderCrash]
    refine ⟨fun side => ?_, ?_⟩
    · obtain ⟨hcr, hlt, hdel_lt, hen, hloc⟩ := hprev side
      have htk := obj_tickList_enabled π (Δ + m + 1) ((σ side).stateBefore π (Δ + m + 1))
        orderAll (by simp [hcr])
      have hcnt : ∀ x, ((σ side).events (Δ + m + 1)).countP (ObjectAction.isTick x) = 1 :=
        fun x => by rw [hev_step side]; exact obj_tickList_nodup_countP hndAll hmemAll x
      have hst_eq : (σ side).stateBefore π (Δ + (m + 1) + 1) =
          π.stepList (Δ + m + 1) ((σ side).stateBefore π (Δ + m + 1))
            (orderAll.map ObjectAction.tick) := by
        rw [show Δ + (m + 1) + 1 = (Δ + m + 1) + 1 by omega, ObjectRun.stateBefore_succ,
          hev_step side]
      refine ⟨by rw [hst_eq, htk.2.1, hcr],
        by rw [hst_eq]; exact obj_stepList_delivered_lt π _ htk.1 hlt,
        by rw [hst_eq, htk.2.2.1]; exact hdel_lt,
        fun j hj => ?_, fun x => ?_⟩
      · by_cases hjle : j ≤ Δ + m
        · exact hen j hjle
        · have hjeq : j = Δ + m + 1 := by omega
          subst hjeq; exact ⟨hev_step side ▸ htk.1, hcnt⟩
      · have htkx := obj_stepList_tick_only_proc π (Δ + m + 1) x
          (s := (σ side).stateBefore π (Δ + m + 1)) (acts := orderAll.map ObjectAction.tick)
          (fun id hm => by obtain ⟨_, _, h⟩ := List.mem_map.mp hm; cases h)
          (fun w hm => by obtain ⟨_, _, h⟩ := List.mem_map.mp hm; cases h)
          (obj_tickList_nodup_countP hndAll hmemAll x)
        obtain ⟨hp, hs, hpr, hrt⟩ := hloc x
        rw [hst_eq]
        rw [hp, hs, hpr, hrt] at htkx
        simpa only [objTickRangeLocal_succ, Nat.add_assoc] using htkx
    · have hev_split : ∀ side : Bool, (σ side).stateBefore π (Δ + (m + 1) + 1) =
          π.stepList (Δ + m + 1)
            (π.stepList (Δ + m + 1) ((σ side).stateBefore π (Δ + m + 1))
              (orderAlive.map ObjectAction.tick))
            (orderCrash.map ObjectAction.tick) := by
        intro side
        rw [show Δ + (m + 1) + 1 = (Δ + m + 1) + 1 by omega, ObjectRun.stateBefore_succ,
          hev_step side, show orderAll = orderAlive ++ orderCrash from rfl, List.map_append,
          ObjectProtocol.stepList_append]
      have hstepA := obj_tickAlive_agree π Alive (Δ + m + 1) orderAlive
        (fun x hx => (hmemAlive x).mp hx) hag_prev (hprev true).2.1 (hprev false).2.1
      have hkeepC : ∀ side : Bool,
          let sA := π.stepList (Δ + m + 1) ((σ side).stateBefore π (Δ + m + 1))
            (orderAlive.map ObjectAction.tick)
          (∀ x ∈ Alive, (π.stepList (Δ + m + 1) sA (orderCrash.map ObjectAction.tick)).proc x =
            sA.proc x) ∧
          (∀ x ∈ Alive, (π.stepList (Δ + m + 1) sA
              (orderCrash.map ObjectAction.tick)).proposed x = sA.proposed x) ∧
          (∀ x ∈ Alive, (π.stepList (Δ + m + 1) sA
              (orderCrash.map ObjectAction.tick)).returned x = sA.returned x) ∧
          objPendingAlivePkts (π.stepList (Δ + m + 1) sA (orderCrash.map ObjectAction.tick))
            Alive = objPendingAlivePkts sA Alive ∧
          (π.stepList (Δ + m + 1) sA (orderCrash.map ObjectAction.tick)).crashed = ∅ := by
        intro side
        have htkA := obj_tickList_enabled π (Δ + m + 1) ((σ side).stateBefore π (Δ + m + 1))
          orderAlive (by simp [(hprev side).1])
        have hltA := obj_stepList_delivered_lt π _ htkA.1 (hprev side).2.1
        have htkC := obj_tickList_enabled π (Δ + m + 1)
          (π.stepList (Δ + m + 1) ((σ side).stateBefore π (Δ + m + 1))
            (orderAlive.map ObjectAction.tick))
          orderCrash (by rw [htkA.2.1, (hprev side).1]; simp)
        have hk := obj_stepList_outside_preserves π Alive (Δ + m + 1) _
          (orderCrash.map ObjectAction.tick) htkC.1 hltA (fun a ha => by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
            exact Finset.disjoint_right.mp hdisj_AC ((hmemCrash x).mp hx))
        exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, by rw [htkC.2.1, htkA.2.1, (hprev side).1]⟩
      rw [hev_split true, hev_split false]
      exact {
        proc_eq := fun x hx =>
          ((hkeepC true).1 x hx).trans ((hstepA.proc_eq x hx).trans ((hkeepC false).1 x hx).symm)
        proposed_eq := fun x hx =>
          ((hkeepC true).2.1 x hx).trans
            ((hstepA.proposed_eq x hx).trans ((hkeepC false).2.1 x hx).symm)
        returned_eq := fun x hx =>
          ((hkeepC true).2.2.1 x hx).trans
            ((hstepA.returned_eq x hx).trans ((hkeepC false).2.2.1 x hx).symm)
        pending_eq :=
          (hkeepC true).2.2.2.1.trans (hstepA.pending_eq.trans (hkeepC false).2.2.2.1.symm)
        crashed_disj₁ := fun _ _ => by rw [(hkeepC true).2.2.2.2]; simp
        crashed_disj₂ := fun _ _ => by rw [(hkeepC false).2.2.2.2]; simp }

end Papers.arxiv_2505_03627
