module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panagiota Fatourou, Eric Ruppert, Ioannis
   Xiradakis, "Concurrent Double-Ended Priority Queues", arXiv:2508.13399,
   https://arxiv.org/abs/2508.13399. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13399.ListLinearizability
public import Papers.arxiv_2508_13399.ComplexityBounds
public import Papers.arxiv_2508_13399.AmortizedBounds

/-!
# Section 5 Examples & Intended-Domain Witnesses (`arXiv:2508.13399`)

This module constructs concrete reachable executions serving two roles:

1. **Figure 1 Twist Example (`figure1_twist_example`, `main.tex:969–992`)**:
   An explicit finite execution of Algorithm 3 (`list-code`) with distinct inserted keys whose
   final configuration reproduces Figure 1(a)→(b)→(c) node-for-node: `L_min` holds keys
   `[1, 2, 3, 4, 5]` while `L_max` holds `[5, 3, 4, 2, 1]` (not the reverse of `L_min`), and yet
   the history is linearizable by `listDEPQ_dual_isLinearizable`.
2. **Intended-Domain Joint Non-Vacuity Witnesses**:
   - `listDEPQ_combined_nonvacuous_witness`: a multi-consumer `CombiningExec (listDualSystem
     (Fin 3) ℕ)` satisfying `CombinedDistinctKeys` in which two concurrent `ExtractMin` callers are
     combined by a single combiner while a third process inserts, witnessing Theorem 2.
   - `genericDEPQ_nonvacuous_witness`: a multi-process `GenericExec (Fin 2) ℕ true true` satisfying
     `∀ t, NoLateMaxInsert exec t` with non-trivial `Insert`, `ExtractMin`, and `ExtractMax` steps,
     jointly witnessing Theorem 1 and the Section 3.2 space and amortized bounds.

## Main results

* `Papers.arxiv_2508_13399.figure1_twist_example`: concrete witness for Figure 1.
* `Papers.arxiv_2508_13399.listDEPQ_combined_nonvacuous_witness`: joint non-vacuity witness for
  Theorem 2 (`listDEPQ_isLinearizable`).
* `Papers.arxiv_2508_13399.genericDEPQ_nonvacuous_witness`: joint non-vacuity witness for
  Theorem 1 (`genericDEPQ_isLinearizable`) and Section 3.2 bounds.
-/

public section

namespace Papers.arxiv_2508_13399

open Cslib.Distributed.ConcurrentObjects

universe u

/-! ### 1. Checked Trace Builders for `ListExec` and `CombiningExec` -/

private def ListExec.snoc {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    (e : ListExec P Key) (a : ListAction P Key) (s' : ListState P Key)
    (hstep : ListStep e.finalState a s') : ListExec P Key where
  len := e.len + 1
  states i := if h : i.1 < e.len + 1 then e.states ⟨i.1, h⟩ else s'
  actions i := if h : i.1 < e.len then e.actions ⟨i.1, h⟩ else a
  init_eq := by simp only [Nat.zero_lt_succ, ↓reduceDIte]; exact e.init_eq
  valid i := by
    by_cases hi : i.1 < e.len
    · have hi1 : i.1 + 1 < e.len + 1 := Nat.succ_lt_succ hi
      have hi0 : i.1 < e.len + 1 := Nat.lt_succ_of_lt hi
      simp only [hi, hi0, hi1, ↓reduceDIte]
      exact e.valid ⟨i.1, hi⟩
    · have heq : i.1 = e.len := by omega
      have hi0 : i.1 < e.len + 1 := by omega
      have hi1 : ¬ i.1 + 1 < e.len + 1 := by omega
      simp only [hi, hi0, hi1, ↓reduceDIte]
      have hs : e.states ⟨i.1, hi0⟩ = e.finalState := by
        rw [ListExec.finalState_eq_states_last]; congr 1; exact Fin.ext heq
      rw [hs]; exact hstep

private theorem ListExec.snoc_finalState {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    (e : ListExec P Key) (a : ListAction P Key) (s' : ListState P Key)
    (hstep : ListStep e.finalState a s') :
    (e.snoc a s' hstep).finalState = s' := by
  rw [ListExec.finalState_eq_states_last]; simp [ListExec.snoc]

private def ListExec.empty (P Key : Type u) [DecidableEq P] [LinearOrder Key] :
    ListExec P Key where
  len := 0
  states _ := listInit P Key
  actions i := Fin.elim0 i
  init_eq := rfl
  valid i := Fin.elim0 i

private theorem distinctInsertedKeys_empty (P Key : Type u) [DecidableEq P] [LinearOrder Key] :
    DistinctInsertedKeys (ListExec.empty P Key) := fun t => Fin.elim0 t

private theorem distinctInsertedKeys_snoc_nonAlloc {P Key : Type u} [DecidableEq P]
    [LinearOrder Key] {e : ListExec P Key} (hdist : DistinctInsertedKeys e)
    {a : ListAction P Key} {s' : ListState P Key} (hstep : ListStep e.finalState a s')
    (hnot : ∀ p k nid, a ≠ .insAlloc p k nid) :
    DistinctInsertedKeys (e.snoc a s' hstep) := by
  intro t₁ t₂ p₁ p₂ k₁ k₂ id₁ id₂ h₁ h₂ hkeq
  have h1lt : t₁.1 < e.len := by
    by_contra hge; simp only [ListExec.snoc, hge, ↓reduceDIte] at h₁; exact hnot p₁ k₁ id₁ h₁
  have h2lt : t₂.1 < e.len := by
    by_contra hge; simp only [ListExec.snoc, hge, ↓reduceDIte] at h₂; exact hnot p₂ k₂ id₂ h₂
  simp only [ListExec.snoc, h1lt, ↓reduceDIte] at h₁
  simp only [ListExec.snoc, h2lt, ↓reduceDIte] at h₂
  exact Fin.ext (congrArg (Fin.val : Fin e.len → ℕ)
    (hdist ⟨t₁.1, h1lt⟩ ⟨t₂.1, h2lt⟩ p₁ p₂ k₁ k₂ id₁ id₂ h₁ h₂ hkeq))

private theorem distinctInsertedKeys_snoc_alloc {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {e : ListExec P Key} (hdist : DistinctInsertedKeys e) {p : P} {k : Key} {nid : ℕ}
    {s' : ListState P Key} (hstep : ListStep e.finalState (.insAlloc p k nid) s')
    (hfresh : ∀ (t : Fin e.len) q k' nid', e.actions t = .insAlloc q k' nid' → k' ≠ k) :
    DistinctInsertedKeys (e.snoc (.insAlloc p k nid) s' hstep) := by
  intro t₁ t₂ p₁ p₂ k₁ k₂ id₁ id₂ h₁ h₂ hkeq
  by_cases h1lt : t₁.1 < e.len <;> by_cases h2lt : t₂.1 < e.len
  · simp only [ListExec.snoc, h1lt, ↓reduceDIte] at h₁
    simp only [ListExec.snoc, h2lt, ↓reduceDIte] at h₂
    exact Fin.ext (congrArg (Fin.val : Fin e.len → ℕ)
      (hdist ⟨t₁.1, h1lt⟩ ⟨t₂.1, h2lt⟩ p₁ p₂ k₁ k₂ id₁ id₂ h₁ h₂ hkeq))
  · simp only [ListExec.snoc, h1lt, ↓reduceDIte] at h₁
    simp only [ListExec.snoc, h2lt, ↓reduceDIte, ListAction.insAlloc.injEq] at h₂
    exact absurd (hkeq.trans h₂.2.1.symm) (hfresh ⟨t₁.1, h1lt⟩ p₁ k₁ id₁ h₁)
  · simp only [ListExec.snoc, h1lt, ↓reduceDIte, ListAction.insAlloc.injEq] at h₁
    simp only [ListExec.snoc, h2lt, ↓reduceDIte] at h₂
    exact absurd (hkeq.symm.trans h₁.2.1.symm) (hfresh ⟨t₂.1, h2lt⟩ p₂ k₂ id₂ h₂)
  · have h1b : t₁.1 < e.len + 1 := t₁.2
    have h2b : t₂.1 < e.len + 1 := t₂.2
    exact Fin.ext (by omega)

/-- Inductive trace of valid `ListStep`s tracking all allocated keys (with optional state
normalization via `cast` so long traces avoid nested `Function.update` blowup). -/
private inductive ListTrace (P Key : Type u) [DecidableEq P] [LinearOrder Key] :
    ListState P Key → List Key → Type u where
  | nil : ListTrace P Key (listInit P Key) []
  | cast {s₁ s₂ : ListState P Key} {ks : List Key}
      (tr : ListTrace P Key s₁ ks) (heq : s₁ = s₂) : ListTrace P Key s₂ ks
  | snoc {s s' : ListState P Key} {ks : List Key} (tr : ListTrace P Key s ks)
      (a : ListAction P Key) (hstep : ListStep s a s')
      (hnot : ∀ p k nid, a ≠ .insAlloc p k nid) : ListTrace P Key s' ks
  | snocAlloc {s s' : ListState P Key} {ks : List Key} (tr : ListTrace P Key s ks)
      (p : P) (k : Key) (nid : ℕ) (hstep : ListStep s (.insAlloc p k nid) s')
      (hfresh : k ∉ ks) : ListTrace P Key s' (k :: ks)

private def ListTrace.toExec {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {s : ListState P Key} {ks : List Key} :
    ListTrace P Key s ks →
      { e : ListExec P Key //
          e.finalState = s ∧ DistinctInsertedKeys e ∧
          ∀ (t : Fin e.len) q k' nid', e.actions t = .insAlloc q k' nid' → k' ∈ ks }
  | .nil => ⟨ListExec.empty P Key, rfl, distinctInsertedKeys_empty P Key, fun t => Fin.elim0 t⟩
  | .cast tr heq => by
    obtain ⟨e, hf, hd, hm⟩ := tr.toExec
    exact ⟨e, hf.trans heq, hd, hm⟩
  | .snoc tr a hstep hnot => by
    obtain ⟨e, he, hd, hmem⟩ := tr.toExec
    refine ⟨e.snoc a _ (he.symm ▸ hstep), ListExec.snoc_finalState ..,
      distinctInsertedKeys_snoc_nonAlloc hd _ hnot, ?_⟩
    intro t q k' nid' hact
    by_cases ht : t.1 < e.len
    · simp only [ListExec.snoc, ht, ↓reduceDIte] at hact
      exact hmem ⟨t.1, ht⟩ q k' nid' hact
    · simp only [ListExec.snoc, ht, ↓reduceDIte] at hact
      exact absurd hact (hnot q k' nid')
  | .snocAlloc tr p k nid hstep hfresh => by
    obtain ⟨e, he, hd, hmem⟩ := tr.toExec
    refine ⟨e.snoc (.insAlloc p k nid) _ (he.symm ▸ hstep), ListExec.snoc_finalState ..,
      distinctInsertedKeys_snoc_alloc hd _ (fun t q k' nid' ha heq =>
        hfresh (heq ▸ hmem t q k' nid' ha)), ?_⟩
    intro t q k' nid' hact
    by_cases ht : t.1 < e.len
    · simp only [ListExec.snoc, ht, ↓reduceDIte] at hact
      exact List.mem_cons_of_mem k (hmem ⟨t.1, ht⟩ q k' nid' hact)
    · simp only [ListExec.snoc, ht, ↓reduceDIte, ListAction.insAlloc.injEq] at hact
      exact hact.2.1 ▸ List.mem_cons_self

/-! ### 2. Figure 1 Twist Example (`\label{twist}`, `main.tex:969–992`) -/

private def mkNode (k : Option ℕ) (res : Bool)
    (nMin nMax : Option ℕ × Bool) : ListNode ℕ where
  key := k
  reserved := res
  next e := match e with | .min => nMin | .max => nMax

private def fin3Fun {α : Type u} (a0 a1 a2 : α) : Fin 3 → α
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2

private theorem fin3_ext {α : Type u} {f g : Fin 3 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g := by
  funext ⟨i, hi⟩
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2

private theorem end_ext {α : Type u} {f g : End → α}
    (hmin : f .min = g .min) (hmax : f .max = g .max) : f = g := by
  funext e; cases e <;> assumption

private theorem node_ext {n₁ n₂ : ListNode ℕ}
    (hk : n₁.key = n₂.key) (hr : n₁.reserved = n₂.reserved)
    (hmin : n₁.next .min = n₂.next .min) (hmax : n₁.next .max = n₂.next .max) :
    n₁ = n₂ := by
  cases n₁; cases n₂; dsimp only at hk hr hmin hmax
  subst hk; subst hr; congr 1; exact end_ext hmin hmax

private abbrev TwistHist :=
  History (Fin 3) (fun _ : Unit => DEPQOp ℕ) (fun _ : Unit => DEPQResp ℕ)

private def histA : TwistHist :=
  [ .inv 0 () (.insert 1), .resp 0 () .insertAck,
    .inv 0 () (.insert 2), .resp 0 () .insertAck,
    .inv 0 () (.insert 5), .resp 0 () .insertAck,
    .inv 0 () (.extract .min), .resp 0 () (.extractRet (some 1)),
    .inv 0 () (.extract .max), .resp 0 () (.extractRet (some 5)) ]

private def histC : TwistHist :=
  histA ++
  [ .inv 0 () (.insert 3), .resp 0 () .insertAck,
    .inv 1 () (.insert 4), .inv 2 () (.extract .max) ]

/-- Flat checkpoint state for Figure 1(a): nodes 1, 2, 3 hold keys 1, 2, 5; node 1 is logically
deleted in `L_min` (`Head[.min] = LastDeleted[.min] = 1`, `L_min = [1, 2, 3]`) and node 3 is
logically deleted in `L_max` (`Head[.max] = LastDeleted[.max] = 3`, `L_max = [3, 2, 1]`). -/
private def twistStateA : ListState (Fin 3) ℕ where
  nodes
    | 0 => mkNode none false (some 1, true) (some 3, true)
    | 1 => mkNode (some 1) true (some 2, false) (none, false)
    | 2 => mkNode (some 2) false (some 3, false) (some 1, false)
    | 3 => mkNode (some 5) true (none, false) (some 2, false)
    | _ => dummyNode ℕ
  nextId := 4
  head e := match e with | .min => 1 | .max => 3
  lastDeleted e := match e with | .min => 1 | .max => 3
  logDeleted e := match e with | .min => {0, 1} | .max => {0, 3}
  inserted _ := {1, 2, 3}
  threads := fun _ => .idle
  completed := fin3Fun 5 0 0
  history := histA

/-- Flat final state for Figure 1(c): `L_min = [1, 2, 4, 5, 3]` (keys `[1, 2, 3, 4, 5]`) and
`L_max = [3, 4, 5, 2, 1]` (keys `[5, 3, 4, 2, 1]`). -/
private def twistStateC : ListState (Fin 3) ℕ where
  nodes
    | 0 => mkNode none false (some 1, true) (some 3, true)
    | 1 => mkNode (some 1) true (some 2, false) (none, false)
    | 2 => mkNode (some 2) false (some 4, false) (some 1, false)
    | 3 => mkNode (some 5) true (none, false) (some 4, true)
    | 4 => mkNode (some 3) false (some 5, false) (some 5, false)
    | 5 => mkNode (some 4) false (some 3, false) (some 2, false)
    | _ => dummyNode ℕ
  nextId := 6
  head e := match e with | .min => 1 | .max => 3
  lastDeleted e := match e with | .min => 1 | .max => 3
  logDeleted e := match e with | .min => {0, 1} | .max => {0, 3, 4}
  inserted _ := {1, 2, 3, 4, 5}
  threads := fin3Fun .idle (.returning (.insert 4) .insertAck) (.exWriteLast .max 4)
  completed := fin3Fun 6 0 0
  history := histC

private def twistPartA : ListTrace (Fin 3) ℕ twistStateA [5, 2, 1] := by
  let sN {s s' : ListState (Fin 3) ℕ} {ks : List ℕ}
      (tr : ListTrace (Fin 3) ℕ s ks) (a : ListAction (Fin 3) ℕ)
      (h : ListStep s a s') (hnot : ∀ p k nid, a ≠ .insAlloc p k nid) :
      ListTrace (Fin 3) ℕ s' ks := .snoc tr a h hnot
  -- 1. Insert key 1 (node 1) by process 0.
  let t0 : ListTrace (Fin 3) ℕ (listInit (Fin 3) ℕ) [] := .nil
  let t1 := sN t0 _ (.invokeInsert _ 0 1 rfl) (by intro _ _ _; simp)
  let t2 := ListTrace.snocAlloc t1 0 1 1 (.insAlloc _ 0 1 rfl) (by simp)
  let t3 := sN t2 _ (.insInitPred _ 0 .min 1 1 rfl) (by intro _ _ _; simp)
  let t4 := sN t3 _ (.insRead1 _ 0 .min 1 1 0 rfl) (by intro _ _ _; simp)
  let t5 := sN t4 _ (.insExitWhile _ 0 .min 1 1 0 none rfl rfl) (by intro _ _ _; simp)
  let t6 := sN t5 _ (.insNewSucc _ 0 .min 1 1 0 none rfl) (by intro _ _ _; simp)
  let t7 := sN t6 _ (.insCASSucc _ 0 .min 1 1 0 none rfl rfl) (by intro _ _ _; simp)
  let t8 := sN t7 _ (.insInitPred _ 0 .max 1 1 rfl) (by intro _ _ _; simp)
  let t9 := sN t8 _ (.insRead1 _ 0 .max 1 1 0 rfl) (by intro _ _ _; simp)
  let t10 := sN t9 _ (.insExitWhile _ 0 .max 1 1 0 none rfl rfl) (by intro _ _ _; simp)
  let t11 := sN t10 _ (.insNewSucc _ 0 .max 1 1 0 none rfl) (by intro _ _ _; simp)
  let t12 := sN t11 _ (.insCASSucc _ 0 .max 1 1 0 none rfl rfl) (by intro _ _ _; simp)
  let t13 := sN t12 _ (.ret _ 0 (.insert 1) .insertAck rfl) (by intro _ _ _; simp)
  let s1 : ListState (Fin 3) ℕ := {
    nodes := fun | 0 => mkNode none false (some 1, false) (some 1, false)
                 | 1 => mkNode (some 1) false (none, false) (none, false)
                 | _ => dummyNode ℕ
    nextId := 2
    head := fun _ => 0
    lastDeleted := fun _ => 0
    logDeleted := fun _ => {0}
    inserted := fun _ => {1}
    threads := fun _ => .idle
    completed := fin3Fun 1 0 0
    history := [.inv 0 () (.insert 1), .resp 0 () .insertAck] }
  let c1 : ListTrace (Fin 3) ℕ s1 [1] := t13.cast (by
    congr 1
    · funext u; rcases u with _ | _ | u
      · exact node_ext rfl rfl rfl rfl
      · exact node_ext rfl rfl rfl rfl
      · simp [updateNodeNext_of_ne, Function.update]
    · exact end_ext (by decide) (by decide)
    · exact fin3_ext rfl rfl rfl
    · exact fin3_ext rfl rfl rfl)
  -- 2. Insert key 2 (node 2) by process 0.
  let t14 := sN c1 _ (.invokeInsert _ 0 2 rfl) (by intro _ _ _; simp)
  let t15 := ListTrace.snocAlloc t14 0 2 2 (.insAlloc _ 0 2 rfl) (by decide)
  let t16 := sN t15 _ (.insInitPred _ 0 .min 2 2 rfl) (by intro _ _ _; simp)
  let t17 := sN t16 _ (.insRead1 _ 0 .min 2 2 0 rfl) (by intro _ _ _; simp)
  let t18 := sN t17 _
    (.insAdvance _ 0 .min 2 2 0 1 false rfl (Or.inl rfl)) (by intro _ _ _; simp)
  let t19 := sN t18 _ (.insExitWhile _ 0 .min 2 2 1 none rfl rfl) (by intro _ _ _; simp)
  let t20 := sN t19 _ (.insNewSucc _ 0 .min 2 2 1 none rfl) (by intro _ _ _; simp)
  let t21 := sN t20 _ (.insCASSucc _ 0 .min 2 2 1 none rfl rfl) (by intro _ _ _; simp)
  let t22 := sN t21 _ (.insInitPred _ 0 .max 2 2 rfl) (by intro _ _ _; simp)
  let t23 := sN t22 _ (.insRead1 _ 0 .max 2 2 0 rfl) (by intro _ _ _; simp)
  let t24 := sN t23 _ (.insExitWhile _ 0 .max 2 2 0 (some 1) rfl rfl) (by intro _ _ _; simp)
  let t25 := sN t24 _ (.insNewSucc _ 0 .max 2 2 0 (some 1) rfl) (by intro _ _ _; simp)
  let t26 := sN t25 _ (.insCASSucc _ 0 .max 2 2 0 (some 1) rfl rfl) (by intro _ _ _; simp)
  let t27 := sN t26 _ (.ret _ 0 (.insert 2) .insertAck rfl) (by intro _ _ _; simp)
  let s2 : ListState (Fin 3) ℕ := {
    nodes := fun | 0 => mkNode none false (some 1, false) (some 2, false)
                 | 1 => mkNode (some 1) false (some 2, false) (none, false)
                 | 2 => mkNode (some 2) false (none, false) (some 1, false)
                 | _ => dummyNode ℕ
    nextId := 3
    head := fun _ => 0
    lastDeleted := fun _ => 0
    logDeleted := fun _ => {0}
    inserted := fun _ => {1, 2}
    threads := fun _ => .idle
    completed := fin3Fun 2 0 0
    history :=
      [.inv 0 () (.insert 1), .resp 0 () .insertAck,
       .inv 0 () (.insert 2), .resp 0 () .insertAck] }
  let c2 : ListTrace (Fin 3) ℕ s2 [2, 1] := t27.cast (by
    congr 1
    · funext u; rcases u with _ | _ | _ | u
      · exact node_ext rfl rfl rfl rfl
      · exact node_ext rfl rfl rfl rfl
      · exact node_ext rfl rfl rfl rfl
      · simp [s1, updateNodeNext_of_ne, Function.update]
    · exact end_ext (by decide) (by decide)
    · exact fin3_ext rfl rfl rfl
    · exact fin3_ext rfl rfl rfl)
  -- 3. Insert key 5 (node 3) by process 0.
  let t28 := sN c2 _ (.invokeInsert _ 0 5 rfl) (by intro _ _ _; simp)
  let t29 := ListTrace.snocAlloc t28 0 5 3 (.insAlloc _ 0 5 rfl) (by decide)
  let t30 := sN t29 _ (.insInitPred _ 0 .min 3 5 rfl) (by intro _ _ _; simp)
  let t31 := sN t30 _ (.insRead1 _ 0 .min 3 5 0 rfl) (by intro _ _ _; simp)
  let t32 := sN t31 _
    (.insAdvance _ 0 .min 3 5 0 1 false rfl (Or.inl rfl)) (by intro _ _ _; simp)
  let t33 := sN t32 _
    (.insAdvance _ 0 .min 3 5 1 2 false rfl (Or.inl rfl)) (by intro _ _ _; simp)
  let t34 := sN t33 _ (.insExitWhile _ 0 .min 3 5 2 none rfl rfl) (by intro _ _ _; simp)
  let t35 := sN t34 _ (.insNewSucc _ 0 .min 3 5 2 none rfl) (by intro _ _ _; simp)
  let t36 := sN t35 _ (.insCASSucc _ 0 .min 3 5 2 none rfl rfl) (by intro _ _ _; simp)
  let t37 := sN t36 _ (.insInitPred _ 0 .max 3 5 rfl) (by intro _ _ _; simp)
  let t38 := sN t37 _ (.insRead1 _ 0 .max 3 5 0 rfl) (by intro _ _ _; simp)
  let t39 := sN t38 _ (.insExitWhile _ 0 .max 3 5 0 (some 2) rfl rfl) (by intro _ _ _; simp)
  let t40 := sN t39 _ (.insNewSucc _ 0 .max 3 5 0 (some 2) rfl) (by intro _ _ _; simp)
  let t41 := sN t40 _ (.insCASSucc _ 0 .max 3 5 0 (some 2) rfl rfl) (by intro _ _ _; simp)
  let t42 := sN t41 _ (.ret _ 0 (.insert 5) .insertAck rfl) (by intro _ _ _; simp)
  let s3 : ListState (Fin 3) ℕ := {
    nodes := fun | 0 => mkNode none false (some 1, false) (some 3, false)
                 | 1 => mkNode (some 1) false (some 2, false) (none, false)
                 | 2 => mkNode (some 2) false (some 3, false) (some 1, false)
                 | 3 => mkNode (some 5) false (none, false) (some 2, false)
                 | _ => dummyNode ℕ
    nextId := 4
    head := fun _ => 0
    lastDeleted := fun _ => 0
    logDeleted := fun _ => {0}
    inserted := fun _ => {1, 2, 3}
    threads := fun _ => .idle
    completed := fin3Fun 3 0 0
    history :=
      [.inv 0 () (.insert 1), .resp 0 () .insertAck,
       .inv 0 () (.insert 2), .resp 0 () .insertAck,
       .inv 0 () (.insert 5), .resp 0 () .insertAck] }
  let c3 : ListTrace (Fin 3) ℕ s3 [5, 2, 1] := t42.cast (by
    congr 1
    · funext u; rcases u with _ | _ | _ | _ | u
      · exact node_ext rfl rfl rfl rfl
      · exact node_ext rfl rfl rfl rfl
      · exact node_ext rfl rfl rfl rfl
      · exact node_ext rfl rfl rfl rfl
      · simp [s2, updateNodeNext_of_ne, Function.update]
    · exact end_ext (by decide) (by decide)
    · exact fin3_ext rfl rfl rfl
    · exact fin3_ext rfl rfl rfl)
  -- 4. ExtractMin removes node 1 (key 1) and updateHead .min sets Head[.min] = 1.
  let t43 := sN c3 _ (.invokeExtract _ 0 .min rfl (fun _ h => h)) (by intro _ _ _; simp)
  let t44 := sN t43 _ (.exReadLast _ 0 .min rfl) (by intro _ _ _; simp)
  let t45 := sN t44 _ (.exReadNextSome _ 0 .min 0 1 rfl rfl) (by intro _ _ _; simp)
  let t46 := sN t45 _ (.exMark _ 0 .min 0 1 rfl rfl) (by intro _ _ _; simp)
  let t47 := sN t46 _ (.exWriteLast _ 0 .min 1 rfl) (by intro _ _ _; simp)
  let t48 := sN t47 _ (.exReserveSucc _ 0 .min 1 1 rfl rfl rfl) (by intro _ _ _; simp)
  let t49 := sN t48 _ (.ret _ 0 (.extract .min) (.extractRet (some 1)) rfl) (by intro _ _ _; simp)
  let t50 := sN t49 _
    (.updateHead _ .min (fun q => by
      rcases q with ⟨i, hi⟩; match i with | 0 | 1 | 2 => exact id)) (by intro _ _ _; simp)
  -- 5. ExtractMax removes node 3 (key 5) and updateHead .max sets Head[.max] = 3. [Fig 1(a)]
  let t51 := sN t50 _
    (.invokeExtract _ 0 .max rfl (fun q => by
      rcases q with ⟨i, hi⟩; match i with | 0 | 1 | 2 => exact id)) (by intro _ _ _; simp)
  let t52 := sN t51 _ (.exReadLast _ 0 .max rfl) (by intro _ _ _; simp)
  let t53 := sN t52 _ (.exReadNextSome _ 0 .max 0 3 rfl rfl) (by intro _ _ _; simp)
  let t54 := sN t53 _ (.exMark _ 0 .max 0 3 rfl rfl) (by intro _ _ _; simp)
  let t55 := sN t54 _ (.exWriteLast _ 0 .max 3 rfl) (by intro _ _ _; simp)
  let t56 := sN t55 _ (.exReserveSucc _ 0 .max 3 5 rfl rfl rfl) (by intro _ _ _; simp)
  let t57 := sN t56 _ (.ret _ 0 (.extract .max) (.extractRet (some 5)) rfl) (by intro _ _ _; simp)
  let t58 := sN t57 _
    (.updateHead _ .max (fun q => by
      rcases q with ⟨i, hi⟩; match i with | 0 | 1 | 2 => exact id)) (by intro _ _ _; simp)
  exact t58.cast (by
    congr 1
    · funext u; rcases u with _ | _ | _ | _ | u
      · exact node_ext rfl rfl rfl rfl
      · exact node_ext rfl rfl rfl rfl
      · exact node_ext rfl rfl rfl rfl
      · exact node_ext rfl rfl rfl rfl
      · simp [s3, updateNodeNext_of_ne, updateNodeReserved_of_ne]
    · exact end_ext rfl rfl
    · exact end_ext rfl rfl
    · exact end_ext (by decide) (by decide)
    · exact fin3_ext rfl rfl rfl
    · exact fin3_ext rfl rfl rfl)

private def twistPartC : ListTrace (Fin 3) ℕ twistStateC [4, 3, 5, 2, 1] := by
  let sN {s s' : ListState (Fin 3) ℕ} {ks : List ℕ}
      (tr : ListTrace (Fin 3) ℕ s ks) (a : ListAction (Fin 3) ℕ)
      (h : ListStep s a s') (hnot : ∀ p k nid, a ≠ .insAlloc p k nid) :
      ListTrace (Fin 3) ℕ s' ks := .snoc tr a h hnot
  -- 6. Process 0 inserts key 3 (node 4) into L_min (between 2 and 3) and L_max (between 3 and 2).
  let t59 := sN twistPartA _ (.invokeInsert _ 0 3 rfl) (by intro _ _ _; simp)
  let t60 := ListTrace.snocAlloc t59 0 3 4 (.insAlloc _ 0 3 rfl) (by decide)
  let t61 := sN t60 _ (.insInitPred _ 0 .min 4 3 rfl) (by intro _ _ _; simp)
  let t62 := sN t61 _ (.insRead1 _ 0 .min 4 3 1 rfl) (by intro _ _ _; simp)
  let t63 := sN t62 _
    (.insAdvance _ 0 .min 4 3 1 2 false rfl (Or.inl rfl)) (by intro _ _ _; simp)
  let t64 := sN t63 _ (.insExitWhile _ 0 .min 4 3 2 (some 3) rfl rfl) (by intro _ _ _; simp)
  let t65 := sN t64 _ (.insNewSucc _ 0 .min 4 3 2 (some 3) rfl) (by intro _ _ _; simp)
  let t66 := sN t65 _ (.insCASSucc _ 0 .min 4 3 2 (some 3) rfl rfl) (by intro _ _ _; simp)
  let t67 := sN t66 _ (.insInitPred _ 0 .max 4 3 rfl) (by intro _ _ _; simp)
  let t68 := sN t67 _ (.insRead1 _ 0 .max 4 3 3 rfl) (by intro _ _ _; simp)
  let t69 := sN t68 _ (.insExitWhile _ 0 .max 4 3 3 (some 2) rfl rfl) (by intro _ _ _; simp)
  let t70 := sN t69 _ (.insNewSucc _ 0 .max 4 3 3 (some 2) rfl) (by intro _ _ _; simp)
  let t71 := sN t70 _ (.insCASSucc _ 0 .max 4 3 3 (some 2) rfl rfl) (by intro _ _ _; simp)
  let t72 := sN t71 _ (.ret _ 0 (.insert 3) .insertAck rfl) (by intro _ _ _; simp)
  let s4 : ListState (Fin 3) ℕ := {
    nodes := fun | 0 => mkNode none false (some 1, true) (some 3, true)
                 | 1 => mkNode (some 1) true (some 2, false) (none, false)
                 | 2 => mkNode (some 2) false (some 4, false) (some 1, false)
                 | 3 => mkNode (some 5) true (none, false) (some 4, false)
                 | 4 => mkNode (some 3) false (some 3, false) (some 2, false)
                 | _ => dummyNode ℕ
    nextId := 5
    head := fun | .min => 1 | .max => 3
    lastDeleted := fun | .min => 1 | .max => 3
    logDeleted := fun | .min => {0, 1} | .max => {0, 3}
    inserted := fun _ => {1, 2, 3, 4}
    threads := fun _ => .idle
    completed := fin3Fun 6 0 0
    history := histA ++ [.inv 0 () (.insert 3), .resp 0 () .insertAck] }
  let c4 : ListTrace (Fin 3) ℕ s4 [3, 5, 2, 1] := t72.cast (by
    congr 1
    · funext u; rcases u with _ | _ | _ | _ | _ | u
      · exact node_ext rfl rfl rfl rfl
      · exact node_ext rfl rfl rfl rfl
      · exact node_ext rfl rfl rfl rfl
      · exact node_ext rfl rfl rfl rfl
      · exact node_ext rfl rfl rfl rfl
      · simp [twistStateA, updateNodeNext_of_ne, Function.update]
    · exact end_ext (by decide) (by decide)
    · exact fin3_ext rfl rfl rfl
    · exact fin3_ext rfl rfl rfl)
  -- 7. Process 1 inserts key 4 (node 5) into L_min (between 4 and 3), pausing before L_max.
  let t73 := sN c4 _ (.invokeInsert _ 1 4 rfl) (by intro _ _ _; simp)
  let t74 := ListTrace.snocAlloc t73 1 4 5 (.insAlloc _ 1 4 rfl) (by decide)
  let t75 := sN t74 _ (.insInitPred _ 1 .min 5 4 rfl) (by intro _ _ _; simp)
  let t76 := sN t75 _ (.insRead1 _ 1 .min 5 4 1 rfl) (by intro _ _ _; simp)
  let t77 := sN t76 _
    (.insAdvance _ 1 .min 5 4 1 2 false rfl (Or.inl rfl)) (by intro _ _ _; simp)
  let t78 := sN t77 _
    (.insAdvance _ 1 .min 5 4 2 4 false rfl (Or.inl rfl)) (by intro _ _ _; simp)
  let t79 := sN t78 _ (.insExitWhile _ 1 .min 5 4 4 (some 3) rfl rfl) (by intro _ _ _; simp)
  let t80 := sN t79 _ (.insNewSucc _ 1 .min 5 4 4 (some 3) rfl) (by intro _ _ _; simp)
  let t81 := sN t80 _ (.insCASSucc _ 1 .min 5 4 4 (some 3) rfl rfl) (by intro _ _ _; simp)
  -- 8. Process 2 invokes ExtractMax and logically deletes node 4 (key 3) in L_max. [Fig 1(b)]
  let t82 := sN t81 _
    (.invokeExtract _ 2 .max rfl (fun q => by
      rcases q with ⟨i, hi⟩; match i with | 0 | 1 | 2 => exact id)) (by intro _ _ _; simp)
  let t83 := sN t82 _ (.exReadLast _ 2 .max rfl) (by intro _ _ _; simp)
  let t84 := sN t83 _ (.exReadNextSome _ 2 .max 3 4 rfl rfl) (by intro _ _ _; simp)
  let t85 := sN t84 _ (.exMark _ 2 .max 3 4 rfl rfl) (by intro _ _ _; simp)
  -- 9. Process 1 inserts node 5 (key 4) into L_max: passes marked 3->4, links between 4 and 2.
  let t86 := sN t85 _ (.insInitPred _ 1 .max 5 4 rfl) (by intro _ _ _; simp)
  let t87 := sN t86 _ (.insRead1 _ 1 .max 5 4 3 rfl) (by intro _ _ _; simp)
  let t88 := sN t87 _
    (.insAdvance _ 1 .max 5 4 3 4 true rfl (Or.inr rfl)) (by intro _ _ _; simp)
  let t89 := sN t88 _ (.insExitWhile _ 1 .max 5 4 4 (some 2) rfl rfl) (by intro _ _ _; simp)
  let t90 := sN t89 _ (.insNewSucc _ 1 .max 5 4 4 (some 2) rfl) (by intro _ _ _; simp)
  let t91 := sN t90 _ (.insCASSucc _ 1 .max 5 4 4 (some 2) rfl rfl) (by intro _ _ _; simp)
  exact t91.cast (by
    congr 1
    · funext u; rcases u with _ | _ | _ | _ | _ | _ | u
      · exact node_ext rfl rfl rfl rfl
      · exact node_ext rfl rfl rfl rfl
      · exact node_ext rfl rfl rfl rfl
      · exact node_ext rfl rfl rfl rfl
      · exact node_ext rfl rfl rfl rfl
      · exact node_ext rfl rfl rfl rfl
      · simp [s4, updateNodeNext_of_ne, Function.update]
    · exact end_ext (by decide) (by decide)
    · exact end_ext (by decide) (by decide)
    · exact fin3_ext rfl rfl rfl)

/-- **Figure 1 Twist Example (`\label{twist}`, `main.tex:969–992`)**: there exists a reachable
execution of Algorithm 3 (`list-code`) with distinct inserted keys whose final configuration has
`L_min` in key order `[1, 2, 3, 4, 5]` and `L_max` in key order `[5, 3, 4, 2, 1]` (demonstrating
that the two lists are not always reverses of one another), yet the execution's history is
linearizable with respect to `depqSeqSpec`. -/
theorem figure1_twist_example :
    ∃ (exec : ListExec (Fin 3) ℕ) (Lmin Lmax : List ℕ),
      DistinctInsertedKeys exec ∧
      IsListChain exec.finalState .min Lmin ∧
      IsListChain exec.finalState .max Lmax ∧
      Lmin.map (fun u => (exec.finalState.nodes u).key) =
        [some 1, some 2, some 3, some 4, some 5] ∧
      Lmax.map (fun u => (exec.finalState.nodes u).key) =
        [some 5, some 3, some 4, some 2, some 1] ∧
      Lmax.map (fun u => (exec.finalState.nodes u).key) ≠
        (Lmin.map (fun u => (exec.finalState.nodes u).key)).reverse ∧
      IsLinearizable (fun _ : Unit => depqSeqSpec (P := Fin 3) ℕ) exec.finalState.history := by
  obtain ⟨exec, hfin, hdist, _⟩ := twistPartC.toExec
  refine ⟨exec, [1, 2, 4, 5, 3], [3, 4, 5, 2, 1], hdist, ?_, ?_, ?_, ?_, ?_,
    listDEPQ_dual_isLinearizable exec hdist⟩
  · rw [hfin]
    refine ⟨by decide, by decide, rfl, fun i hi => ?_, fun w hw => ?_⟩
    · simp only [List.length_cons, List.length_nil] at hi
      rcases i with _ | _ | _ | _ | i <;> first | rfl | omega
    · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hw
      subst hw; rfl
  · rw [hfin]
    refine ⟨by decide, by decide, rfl, fun i hi => ?_, fun w hw => ?_⟩
    · simp only [List.length_cons, List.length_nil] at hi
      rcases i with _ | _ | _ | _ | i <;> first | rfl | omega
    · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hw
      subst hw; rfl
  · rw [hfin]; rfl
  · rw [hfin]; rfl
  · rw [hfin]; decide

/-! ### 3. Joint Non-Vacuity Witness for Multi-Consumer Combined Algorithm 3 (Theorem 2) -/

private inductive CombListTrace (P Key : Type u) [DecidableEq P] [LinearOrder Key] :
    CombiningState P Key (listDualSystem P Key).State → List Key → Type u where
  | nil : CombListTrace P Key (combiningInit (listDualSystem P Key)) []
  | cast {s₁ s₂ : CombiningState P Key (listDualSystem P Key).State} {ks : List Key}
      (tr : CombListTrace P Key s₁ ks) (heq : s₁ = s₂) : CombListTrace P Key s₂ ks
  | snoc {s s' : CombiningState P Key (listDualSystem P Key).State} {ks : List Key}
      (tr : CombListTrace P Key s ks)
      (a : CombiningAction P Key (listDualSystem P Key).Act)
      (hstep : CombiningStep (listDualSystem P Key) s a s')
      (hnot : ∀ p k nid, a ≠ .innerInternal (.insAlloc p k nid)) : CombListTrace P Key s' ks
  | snocAlloc {s s' : CombiningState P Key (listDualSystem P Key).State} {ks : List Key}
      (tr : CombListTrace P Key s ks) (p : P) (k : Key) (nid : ℕ)
      (hstep : CombiningStep (listDualSystem P Key) s (.innerInternal (.insAlloc p k nid)) s')
      (hfresh : k ∉ ks) : CombListTrace P Key s' (k :: ks)

private def CombListTrace.toExec {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {s : CombiningState P Key (listDualSystem P Key).State} {ks : List Key} :
    CombListTrace P Key s ks →
      { e : CombiningExec (listDualSystem P Key) //
          e.finalState = s ∧ CombinedDistinctKeys e ∧
          ∀ (t : Fin e.len) q k' nid',
            e.actions t = .innerInternal (.insAlloc q k' nid') → k' ∈ ks }
  | .nil =>
    ⟨{ len := 0
       states := fun _ => combiningInit (listDualSystem P Key)
       actions := fun i => Fin.elim0 i
       init_eq := rfl
       valid := fun i => Fin.elim0 i },
      rfl, fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩
  | .cast tr heq => by
    obtain ⟨e, hf, hd, hm⟩ := tr.toExec
    exact ⟨e, hf.trans heq, hd, hm⟩
  | .snoc (s' := s_next) tr a hstep hnot => by
    obtain ⟨e, he, hd, hmem⟩ := tr.toExec
    let e' : CombiningExec (listDualSystem P Key) := {
      len := e.len + 1
      states := fun i => if h : i.1 < e.len + 1 then e.states ⟨i.1, h⟩ else s_next
      actions := fun i => if h : i.1 < e.len then e.actions ⟨i.1, h⟩ else a
      init_eq := by simp only [Nat.zero_lt_succ, ↓reduceDIte]; exact e.init_eq
      valid := fun i => by
        by_cases hi : i.1 < e.len
        · have hi1 : i.1 + 1 < e.len + 1 := Nat.succ_lt_succ hi
          have hi0 : i.1 < e.len + 1 := Nat.lt_succ_of_lt hi
          simp only [hi, hi0, hi1, ↓reduceDIte]; exact e.valid ⟨i.1, hi⟩
        · have heq : i.1 = e.len := by omega
          have hi0 : i.1 < e.len + 1 := by omega
          have hi1 : ¬ i.1 + 1 < e.len + 1 := by omega
          simp only [hi, hi0, hi1, ↓reduceDIte]
          have hs : e.states ⟨i.1, hi0⟩ = e.finalState := by
            rw [CombiningExec.finalState_eq_states_last]; congr 1; exact Fin.ext heq
          rw [hs, he]; exact hstep }
    refine ⟨e', by rw [CombiningExec.finalState_eq_states_last]; simp only [e', lt_irrefl,
      ↓reduceDIte], ?_, ?_⟩
    · intro t₁ t₂ p₁ p₂ k₁ k₂ id₁ id₂ h₁ h₂ hkeq
      have h1lt : t₁.1 < e.len := by
        by_contra hge; simp only [e', hge, ↓reduceDIte] at h₁; exact hnot p₁ k₁ id₁ h₁
      have h2lt : t₂.1 < e.len := by
        by_contra hge; simp only [e', hge, ↓reduceDIte] at h₂; exact hnot p₂ k₂ id₂ h₂
      simp only [e', h1lt, ↓reduceDIte] at h₁
      simp only [e', h2lt, ↓reduceDIte] at h₂
      exact Fin.ext (congrArg (Fin.val : Fin e.len → ℕ)
        (hd ⟨t₁.1, h1lt⟩ ⟨t₂.1, h2lt⟩ p₁ p₂ k₁ k₂ id₁ id₂ h₁ h₂ hkeq))
    · intro t q k' nid' hact
      by_cases ht : t.1 < e.len
      · simp only [e', ht, ↓reduceDIte] at hact; exact hmem ⟨t.1, ht⟩ q k' nid' hact
      · simp only [e', ht, ↓reduceDIte] at hact; exact absurd hact (hnot q k' nid')
  | .snocAlloc (s' := s_next) tr p k nid hstep hfresh => by
    obtain ⟨e, he, hd, hmem⟩ := tr.toExec
    let e' : CombiningExec (listDualSystem P Key) := {
      len := e.len + 1
      states := fun i => if h : i.1 < e.len + 1 then e.states ⟨i.1, h⟩ else s_next
      actions := fun i =>
        if h : i.1 < e.len then e.actions ⟨i.1, h⟩ else .innerInternal (.insAlloc p k nid)
      init_eq := by simp only [Nat.zero_lt_succ, ↓reduceDIte]; exact e.init_eq
      valid := fun i => by
        by_cases hi : i.1 < e.len
        · have hi1 : i.1 + 1 < e.len + 1 := Nat.succ_lt_succ hi
          have hi0 : i.1 < e.len + 1 := Nat.lt_succ_of_lt hi
          simp only [hi, hi0, hi1, ↓reduceDIte]; exact e.valid ⟨i.1, hi⟩
        · have heq : i.1 = e.len := by omega
          have hi0 : i.1 < e.len + 1 := by omega
          have hi1 : ¬ i.1 + 1 < e.len + 1 := by omega
          simp only [hi, hi0, hi1, ↓reduceDIte]
          have hs : e.states ⟨i.1, hi0⟩ = e.finalState := by
            rw [CombiningExec.finalState_eq_states_last]; congr 1; exact Fin.ext heq
          rw [hs, he]; exact hstep }
    refine ⟨e', by rw [CombiningExec.finalState_eq_states_last]; simp only [e', lt_irrefl,
      ↓reduceDIte], ?_, ?_⟩
    · intro t₁ t₂ p₁ p₂ k₁ k₂ id₁ id₂ h₁ h₂ hkeq
      by_cases h1lt : t₁.1 < e.len <;> by_cases h2lt : t₂.1 < e.len
      · simp only [e', h1lt, ↓reduceDIte] at h₁
        simp only [e', h2lt, ↓reduceDIte] at h₂
        exact Fin.ext (congrArg (Fin.val : Fin e.len → ℕ)
          (hd ⟨t₁.1, h1lt⟩ ⟨t₂.1, h2lt⟩ p₁ p₂ k₁ k₂ id₁ id₂ h₁ h₂ hkeq))
      · simp only [e', h1lt, ↓reduceDIte] at h₁
        simp only [e', h2lt, ↓reduceDIte] at h₂
        have hk2 : k = k₂ := (ListAction.insAlloc.inj (CombiningAction.innerInternal.inj h₂)).2.1
        have hm := hmem ⟨t₁.1, h1lt⟩ p₁ k₁ id₁ h₁
        rw [hkeq, ← hk2] at hm; exact absurd hm hfresh
      · simp only [e', h1lt, ↓reduceDIte] at h₁
        simp only [e', h2lt, ↓reduceDIte] at h₂
        have hk1 : k = k₁ := (ListAction.insAlloc.inj (CombiningAction.innerInternal.inj h₁)).2.1
        have hm := hmem ⟨t₂.1, h2lt⟩ p₂ k₂ id₂ h₂
        rw [← hkeq, ← hk1] at hm; exact absurd hm hfresh
      · have h1b : t₁.1 < e.len + 1 := t₁.2
        have h2b : t₂.1 < e.len + 1 := t₂.2
        exact Fin.ext (by omega)
    · intro t q k' nid' hact
      by_cases ht : t.1 < e.len
      · simp only [e', ht, ↓reduceDIte] at hact
        exact List.mem_cons_of_mem k (hmem ⟨t.1, ht⟩ q k' nid' hact)
      · simp only [e', ht, ↓reduceDIte] at hact
        have hk' : k = k' := (ListAction.insAlloc.inj (CombiningAction.innerInternal.inj hact)).2.1
        exact hk' ▸ List.mem_cons_self

private def combinedWitnessTrace :
    Σ (s : CombiningState (Fin 3) ℕ (listDualSystem (Fin 3) ℕ).State),
      { _tr : CombListTrace (Fin 3) ℕ s [7] //
        s.extHist =
          [ .inv 0 () (.insert 7), .resp 0 () .insertAck,
            .inv 1 () (.extract .min), .inv 2 () (.extract .min),
            .resp 1 () (.extractRet (some 7)), .resp 2 () (.extractRet none) ] } := by
  let stepN {s s' : CombiningState (Fin 3) ℕ (listDualSystem (Fin 3) ℕ).State} {ks : List ℕ}
      (tr : CombListTrace (Fin 3) ℕ s ks)
      (a : CombiningAction (Fin 3) ℕ (listDualSystem (Fin 3) ℕ).Act)
      (h : CombiningStep (listDualSystem (Fin 3) ℕ) s a s')
      (hnot : ∀ p k nid, a ≠ .innerInternal (.insAlloc p k nid)) :
      CombListTrace (Fin 3) ℕ s' ks := .snoc tr a h hnot
  let stepInt {s : CombiningState (Fin 3) ℕ (listDualSystem (Fin 3) ℕ).State}
      {si' : ListState (Fin 3) ℕ} {ks : List ℕ}
      (tr : CombListTrace (Fin 3) ℕ s ks) (la : ListAction (Fin 3) ℕ)
      (h1 : ∀ p op, la ≠ .invoke p op) (h2 : ∀ p r, la ≠ .ret p r)
      (hl : ListStep s.inner la si')
      (hnot : ∀ p k nid, la ≠ .insAlloc p k nid) :
      CombListTrace (Fin 3) ℕ { s with inner := si' } ks :=
    .snoc tr (.innerInternal la) (.innerInternal s la si' ⟨h1, h2, hl⟩)
      (fun p k nid h => hnot p k nid (CombiningAction.innerInternal.inj h))
  let c0 : CombListTrace (Fin 3) ℕ (combiningInit (listDualSystem (Fin 3) ℕ)) [] := .nil
  let c1 := stepN c0 _ (.extInvokeInsert _ 0 7 rfl) (by intro _ _ _; simp)
  let c2 := stepN c1 _ (.innerInvokeInsert _ 0 7 _ rfl (.invokeInsert _ 0 7 rfl))
    (by intro _ _ _; simp)
  let c3 := CombListTrace.snocAlloc c2 0 7 1
    (.innerInternal _ _ _ ⟨by intro _ _; simp, by intro _ _; simp, .insAlloc _ 0 7 rfl⟩) (by simp)
  let c4 := stepInt c3 _ (by intro _ _; simp) (by intro _ _; simp)
    (.insInitPred _ 0 .min 1 7 rfl) (by intro _ _ _; simp)
  let c5 := stepInt c4 _ (by intro _ _; simp) (by intro _ _; simp)
    (.insRead1 _ 0 .min 1 7 0 rfl) (by intro _ _ _; simp)
  let c6 := stepInt c5 _ (by intro _ _; simp) (by intro _ _; simp)
    (.insExitWhile _ 0 .min 1 7 0 none rfl rfl) (by intro _ _ _; simp)
  let c7 := stepInt c6 _ (by intro _ _; simp) (by intro _ _; simp)
    (.insNewSucc _ 0 .min 1 7 0 none rfl) (by intro _ _ _; simp)
  let c8 := stepInt c7 _ (by intro _ _; simp) (by intro _ _; simp)
    (.insCASSucc _ 0 .min 1 7 0 none rfl rfl) (by intro _ _ _; simp)
  let c9 := stepInt c8 _ (by intro _ _; simp) (by intro _ _; simp)
    (.insInitPred _ 0 .max 1 7 rfl) (by intro _ _ _; simp)
  let c10 := stepInt c9 _ (by intro _ _; simp) (by intro _ _; simp)
    (.insRead1 _ 0 .max 1 7 0 rfl) (by intro _ _ _; simp)
  let c11 := stepInt c10 _ (by intro _ _; simp) (by intro _ _; simp)
    (.insExitWhile _ 0 .max 1 7 0 none rfl rfl) (by intro _ _ _; simp)
  let c12 := stepInt c11 _ (by intro _ _; simp) (by intro _ _; simp)
    (.insNewSucc _ 0 .max 1 7 0 none rfl) (by intro _ _ _; simp)
  let c13 := stepInt c12 _ (by intro _ _; simp) (by intro _ _; simp)
    (.insCASSucc _ 0 .max 1 7 0 none rfl rfl) (by intro _ _ _; simp)
  let c14 := stepN c13 _
    (.innerRetInsert _ 0 7 .insertAck _ rfl (.ret _ 0 (.insert 7) .insertAck rfl))
    (by intro _ _ _; simp)
  let c15 := stepN c14 _ (.extRetInsert _ 0 .insertAck rfl) (by intro _ _ _; simp)
  let sMid : CombiningState (Fin 3) ℕ (listDualSystem (Fin 3) ℕ).State := {
    inner := {
      nodes := fun | 0 => mkNode none false (some 1, false) (some 1, false)
                   | 1 => mkNode (some 7) false (none, false) (none, false)
                   | _ => dummyNode ℕ
      nextId := 2
      head := fun _ => 0
      lastDeleted := fun _ => 0
      logDeleted := fun _ => {0}
      inserted := fun _ => {1}
      threads := fun _ => .idle
      completed := fin3Fun 1 0 0
      history := [.inv 0 () (.insert 7), .resp 0 () .insertAck] }
    innerHist := [.inv 0 () (.insert 7), .resp 0 () .insertAck]
    extHist := [.inv 0 () (.insert 7), .resp 0 () .insertAck]
    procPhase := fun _ => .idle
    queue := fun _ => []
    combiner := fun _ => none }
  let cMid : CombListTrace (Fin 3) ℕ sMid [7] := c15.cast (by
    have hst : ∀ {s₁ s₂ : CombiningState (Fin 3) ℕ (listDualSystem (Fin 3) ℕ).State},
        s₁.inner = s₂.inner → s₁.innerHist = s₂.innerHist → s₁.extHist = s₂.extHist →
        s₁.procPhase = s₂.procPhase → s₁.queue = s₂.queue → s₁.combiner = s₂.combiner →
        s₁ = s₂ := by
      intro s₁ s₂ h1 h2 h3 h4 h5 h6
      cases s₁; cases s₂; dsimp only at h1 h2 h3 h4 h5 h6
      subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; rfl
    have hli : ∀ {l₁ l₂ : ListState (Fin 3) ℕ},
        l₁.nodes = l₂.nodes → l₁.nextId = l₂.nextId → l₁.head = l₂.head →
        l₁.lastDeleted = l₂.lastDeleted → l₁.logDeleted = l₂.logDeleted →
        l₁.inserted = l₂.inserted → l₁.threads = l₂.threads →
        l₁.completed = l₂.completed → l₁.history = l₂.history → l₁ = l₂ := by
      intro l₁ l₂ h1 h2 h3 h4 h5 h6 h7 h8 h9
      cases l₁; cases l₂; dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9
      subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; subst h8; subst h9; rfl
    refine hst (hli ?_ rfl rfl rfl rfl ?_ ?_ ?_ rfl) rfl rfl ?_ rfl rfl
    · funext u; rcases u with _ | _ | u
      · exact node_ext rfl rfl rfl rfl
      · exact node_ext rfl rfl rfl rfl
      · simp [sMid, updateNodeNext_of_ne, Function.update]
    · exact end_ext (by decide) (by decide)
    · exact fin3_ext rfl rfl rfl
    · exact fin3_ext rfl rfl rfl
    · exact fin3_ext rfl rfl rfl)
  -- Processes 1 and 2 concurrently invoke ExtractMin; process 1 acquires C_min and serves both.
  let c16 := stepN cMid _ (.extInvokeExtract _ 1 .min rfl) (by intro _ _ _; simp)
  let c17 := stepN c16 _ (.extInvokeExtract _ 2 .min rfl) (by intro _ _ _; simp)
  let c18 := stepN c17 _
    (.acquireCombiner _ 1 .min [2] rfl rfl) (by intro _ _ _; simp)
  let c19 := stepN c18 _
    (.beginCombineExtract _ 1 1 .min [2] _ rfl rfl rfl
      (.invokeExtract _ 1 .min rfl (fun _ h => h))) (by intro _ _ _; simp)
  let c20 := stepInt c19 _ (by intro _ _; simp) (by intro _ _; simp)
    (.exReadLast _ 1 .min rfl) (by intro _ _ _; simp)
  let c21 := stepInt c20 _ (by intro _ _; simp) (by intro _ _; simp)
    (.exReadNextSome _ 1 .min 0 1 rfl rfl) (by intro _ _ _; simp)
  let c22 := stepInt c21 _ (by intro _ _; simp) (by intro _ _; simp)
    (.exMark _ 1 .min 0 1 rfl rfl) (by intro _ _ _; simp)
  let c23 := stepInt c22 _ (by intro _ _; simp) (by intro _ _; simp)
    (.exWriteLast _ 1 .min 1 rfl) (by intro _ _ _; simp)
  let c24 := stepInt c23 _ (by intro _ _; simp) (by intro _ _; simp)
    (.exReserveSucc _ 1 .min 1 7 rfl rfl rfl) (by intro _ _ _; simp)
  let c25 := stepN c24 _
    (.finishCombineExtract _ 1 1 .min (.extractRet (some 7)) _ rfl rfl
      (.ret _ 1 (.extract .min) (.extractRet (some 7)) rfl)) (by intro _ _ _; simp)
  let c26 := stepN c25 _
    (.beginCombineExtract _ 1 2 .min [] _ rfl rfl rfl
      (.invokeExtract _ 2 .min rfl (fun q => by
        rcases q with ⟨i, hi⟩; match i with | 0 | 1 | 2 => exact id))) (by intro _ _ _; simp)
  let c27 := stepInt c26 _ (by intro _ _; simp) (by intro _ _; simp)
    (.exReadLast _ 2 .min rfl) (by intro _ _ _; simp)
  let c28 := stepInt c27 _ (by intro _ _; simp) (by intro _ _; simp)
    (.exReadNextEmpty _ 2 .min 1 rfl rfl) (by intro _ _ _; simp)
  let c29 := stepN c28 _
    (.finishCombineExtract _ 1 2 .min (.extractRet none) _ rfl rfl
      (.ret _ 2 (.extract .min) (.extractRet none) rfl)) (by intro _ _ _; simp)
  let c30 := stepN c29 _ (.releaseCombiner _ 1 .min rfl) (by intro _ _ _; simp)
  let c31 := stepN c30 _
    (.extRetExtract _ 1 .min (.extractRet (some 7)) rfl) (by intro _ _ _; simp)
  let c32 := stepN c31 _
    (.extRetExtract _ 2 .min (.extractRet none) rfl) (by intro _ _ _; simp)
  exact ⟨_, ⟨c32, rfl⟩⟩

/-- **Joint Non-Vacuity Witness for Theorem 2**: there exists a concrete multi-consumer combined
execution of Algorithm 3 (`Fin 3`, keys in `ℕ`) satisfying `CombinedDistinctKeys` in which two
concurrent `ExtractMin` operations are combined and served (`some 7` and `none`), and its external
history is linearizable by `listDEPQ_isLinearizable`. -/
theorem listDEPQ_combined_nonvacuous_witness :
    ∃ exec : CombiningExec (listDualSystem (Fin 3) ℕ),
      CombinedDistinctKeys exec ∧
      exec.finalState.extHist =
        [ .inv 0 () (.insert 7), .resp 0 () .insertAck,
          .inv 1 () (.extract .min), .inv 2 () (.extract .min),
          .resp 1 () (.extractRet (some 7)), .resp 2 () (.extractRet none) ] ∧
      IsLinearizable (fun _ : Unit => depqSeqSpec (P := Fin 3) ℕ) exec.finalState.extHist := by
  obtain ⟨s, ⟨tr, hhist⟩⟩ := combinedWitnessTrace
  obtain ⟨exec, hfin, hdist, _⟩ := tr.toExec
  exact ⟨exec, hdist, by rw [hfin]; exact hhist, listDEPQ_isLinearizable exec hdist⟩

/-! ### 4. Joint Non-Vacuity Witness for Algorithm 1 (Theorem 1 & Section 3.2 Bounds) -/

private inductive GenTrace (P Key : Type u) [DecidableEq P] [LinearOrder Key] :
    GenericState P Key → Prop → Type u where
  | nil : GenTrace P Key (genericInit P Key) True
  | cast {s₁ s₂ : GenericState P Key} {hasDel : Prop}
      (tr : GenTrace P Key s₁ hasDel) (heq : s₁ = s₂) : GenTrace P Key s₂ hasDel
  | snocPre {s s' : GenericState P Key} (tr : GenTrace P Key s True)
      (a : GenericAction P Key) (h : GenericStep true true s a s')
      (hnd : ∀ p x, a ≠ .exDelete p .min x) : GenTrace P Key s' True
  | snocPost {s s' : GenericState P Key} {P0 : Prop} (tr : GenTrace P Key s P0)
      (a : GenericAction P Key) (h : GenericStep true true s a s')
      (hni : ∀ p x, a ≠ .insPQ p .max x) : GenTrace P Key s' False

private def GenTrace.toExec {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {s : GenericState P Key} {noDelYet : Prop} :
    GenTrace P Key s noDelYet →
      { e : GenericExec P Key true true //
          e.finalState = s ∧
          (noDelYet → ∀ t p x, e.actions t ≠ .exDelete p .min x) ∧
          (∀ t_del t_ins p q x,
            e.actions t_del = .exDelete p .min x →
            e.actions t_ins = .insPQ q .max x →
            t_ins.1 < t_del.1) }
  | .nil =>
    ⟨{ len := 0
       states := fun _ => genericInit P Key
       actions := fun i => Fin.elim0 i
       init_eq := rfl
       valid := fun i => Fin.elim0 i },
      rfl, fun _ t => Fin.elim0 t, fun t => Fin.elim0 t⟩
  | .cast tr heq => by
    obtain ⟨e, hf, hnd, hord⟩ := tr.toExec
    exact ⟨e, hf.trans heq, hnd, hord⟩
  | .snocPre (s' := s_next) tr a hstep hnd_a => by
    obtain ⟨e, he, hnd, hord⟩ := tr.toExec
    let e' : GenericExec P Key true true := {
      len := e.len + 1
      states := fun i => if h : i.1 < e.len + 1 then e.states ⟨i.1, h⟩ else s_next
      actions := fun i => if h : i.1 < e.len then e.actions ⟨i.1, h⟩ else a
      init_eq := by simp only [Nat.zero_lt_succ, ↓reduceDIte]; exact e.init_eq
      valid := fun i => by
        by_cases hi : i.1 < e.len
        · have hi1 : i.1 + 1 < e.len + 1 := Nat.succ_lt_succ hi
          have hi0 : i.1 < e.len + 1 := Nat.lt_succ_of_lt hi
          simp only [hi, hi0, hi1, ↓reduceDIte]; exact e.valid ⟨i.1, hi⟩
        · have heq : i.1 = e.len := by omega
          have hi0 : i.1 < e.len + 1 := by omega
          have hi1 : ¬ i.1 + 1 < e.len + 1 := by omega
          simp only [hi, hi0, hi1, ↓reduceDIte]
          have hs : e.states ⟨i.1, hi0⟩ = e.finalState := by
            rw [GenericExec.finalState_eq_states_last]; congr 1; exact Fin.ext heq
          rw [hs, he]; exact hstep }
    have hnd' : ∀ t p x, e'.actions t ≠ .exDelete p .min x := fun t p x => by
      by_cases ht : t.1 < e.len
      · simp only [e', ht, ↓reduceDIte]; exact hnd trivial ⟨t.1, ht⟩ p x
      · simp only [e', ht, ↓reduceDIte]; exact hnd_a p x
    exact ⟨e', by rw [GenericExec.finalState_eq_states_last]; simp only [e', lt_irrefl,
      ↓reduceDIte],
      fun _ => hnd', fun td _ p _ x h => absurd h (hnd' td p x)⟩
  | .snocPost (s' := s_next) tr a hstep hni_a => by
    obtain ⟨e, he, _, hord⟩ := tr.toExec
    let e' : GenericExec P Key true true := {
      len := e.len + 1
      states := fun i => if h : i.1 < e.len + 1 then e.states ⟨i.1, h⟩ else s_next
      actions := fun i => if h : i.1 < e.len then e.actions ⟨i.1, h⟩ else a
      init_eq := by simp only [Nat.zero_lt_succ, ↓reduceDIte]; exact e.init_eq
      valid := fun i => by
        by_cases hi : i.1 < e.len
        · have hi1 : i.1 + 1 < e.len + 1 := Nat.succ_lt_succ hi
          have hi0 : i.1 < e.len + 1 := Nat.lt_succ_of_lt hi
          simp only [hi, hi0, hi1, ↓reduceDIte]; exact e.valid ⟨i.1, hi⟩
        · have heq : i.1 = e.len := by omega
          have hi0 : i.1 < e.len + 1 := by omega
          have hi1 : ¬ i.1 + 1 < e.len + 1 := by omega
          simp only [hi, hi0, hi1, ↓reduceDIte]
          have hs : e.states ⟨i.1, hi0⟩ = e.finalState := by
            rw [GenericExec.finalState_eq_states_last]; congr 1; exact Fin.ext heq
          rw [hs, he]; exact hstep }
    refine ⟨e', by rw [GenericExec.finalState_eq_states_last]; simp only [e', lt_irrefl,
      ↓reduceDIte],
      fun hf => hf.elim, ?_⟩
    intro td ti p q x hd hi
    have hilt : ti.1 < e.len := by
      by_contra hge; simp only [e', hge, ↓reduceDIte] at hi; exact hni_a q x hi
    simp only [e', hilt, ↓reduceDIte] at hi
    by_cases hdlt : td.1 < e.len
    · simp only [e', hdlt, ↓reduceDIte] at hd
      exact hord ⟨td.1, hdlt⟩ ⟨ti.1, hilt⟩ p q x hd hi
    · omega

private def fin2Fun {α : Type u} (a0 a1 : α) : Fin 2 → α
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1

private theorem fin2_ext {α : Type u} {f g : Fin 2 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) : f = g := by
  funext ⟨i, hi⟩
  match i with
  | 0 => exact h0
  | 1 => exact h1

/-- **Joint Non-Vacuity Witness for Algorithm 1**: concrete two-process dual-consumer execution
(`withDelete = true`) performing concurrent `Insert(10)`, `Insert(3)`, `ExtractMin → some 3`, and
`ExtractMax → some 10`, witnessing `genericDEPQ_isLinearizable`, `genericDEPQ_minPQ_size_bound`,
`genericDEPQ_maxPQ_size_bound_of_no_overtake`, and `genericDEPQ_amortized_pq_ops`. -/
theorem genericDEPQ_nonvacuous_witness :
    ∃ exec : GenericExec (Fin 2) ℕ true true,
      (∀ t, NoLateMaxInsert exec t) ∧
      exec.finalState.history =
        [ .inv 0 () (.insert 10), .resp 0 () .insertAck,
          .inv 1 () (.insert 3), .resp 1 () .insertAck,
          .inv 0 () (.extract .min), .inv 1 () (.extract .max),
          .resp 0 () (.extractRet (some 3)), .resp 1 () (.extractRet (some 10)) ] ∧
      IsLinearizable (fun _ : Unit => depqSeqSpec (P := Fin 2) ℕ) exec.finalState.history ∧
      pqOpCount exec ≤ 2 * insertCount exec + 3 * extractCount exec := by
  let g0 : GenTrace (Fin 2) ℕ (genericInit (Fin 2) ℕ) True := .nil
  let g1 := g0.snocPre _ (.invokeInsert _ 0 10 rfl) (by intro _ _; simp)
  let g2 := g1.snocPre _ (.insAlloc _ 0 10 rfl) (by intro _ _; simp)
  let g3 := g2.snocPre _ (.insMin _ 0 ⟨0, 10⟩ rfl) (by intro _ _; simp)
  let g4 := g3.snocPre _ (.insMax _ 0 ⟨0, 10⟩ rfl) (by intro _ _; simp)
  let g5 := g4.snocPre _ (.ret _ 0 (.insert 10) .insertAck rfl) (by intro _ _; simp)
  let g6 := g5.snocPre _ (.invokeInsert _ 1 3 rfl) (by intro _ _; simp)
  let g7 := g6.snocPre _ (.insAlloc _ 1 3 rfl) (by intro _ _; simp)
  let g8 := g7.snocPre _ (.insMin _ 1 ⟨1, 3⟩ rfl) (by intro _ _; simp)
  let g9 := g8.snocPre _ (.insMax _ 1 ⟨1, 3⟩ rfl) (by intro _ _; simp)
  let g10 := g9.snocPre _ (.ret _ 1 (.insert 3) .insertAck rfl) (by intro _ _; simp)
  let sMid : GenericState (Fin 2) ℕ := {
    pq := fun _ => {⟨0, 10⟩, ⟨1, 3⟩}
    reserved := fun _ => false
    nextId := 2
    threads := fun _ => .idle
    completed := fin2Fun 1 1
    history :=
      [ .inv 0 () (.insert 10), .resp 0 () .insertAck,
        .inv 1 () (.insert 3), .resp 1 () .insertAck ] }
  let gMid : GenTrace (Fin 2) ℕ sMid True := g10.cast (by
    congr 1
    · exact end_ext (by ext x; simp; tauto) (by ext x; simp; tauto)
    · exact fin2_ext rfl rfl
    · exact fin2_ext rfl rfl)
  let g11 := gMid.snocPost _
    (.invokeExtract _ 0 .min rfl (fun _ _ h => h)) (by intro _ _; simp)
  let g12 := g11.snocPost _
    (.invokeExtract _ 1 .max rfl (fun _ q => by
      rcases q with ⟨i, hi⟩
      match i with
      | 0 => intro h; cases h
      | 1 => exact id)) (by intro _ _; simp)
  let g13 := g12.snocPost _
    (.exPQSome _ 0 .min ⟨1, 3⟩ rfl (by simp [sMid]) (by
      intro y hy
      simp only [sMid, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> simp)) (by intro _ _; simp)
  let g14 := g13.snocPost _ (.exTASSucc _ 0 .min ⟨1, 3⟩ rfl rfl) (by intro _ _; simp)
  let g15 := g14.snocPost _ (.exDelete _ 0 .min ⟨1, 3⟩ rfl) (by intro _ _; simp)
  let g16 := g15.snocPost _
    (.exPQSome _ 1 .max ⟨0, 10⟩ rfl (by simp [sMid]) (by
      intro y hy
      simp only [sMid, End.other_min, Function.update_self,
        Function.update_of_ne (by decide : End.max ≠ End.min),
        Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy.1 with rfl | rfl
      · simp
      · exact absurd rfl hy.2)) (by intro _ _; simp)
  let g17 := g16.snocPost _ (.exTASSucc _ 1 .max ⟨0, 10⟩ rfl rfl) (by intro _ _; simp)
  let g18 := g17.snocPost _ (.exDelete _ 1 .max ⟨0, 10⟩ rfl) (by intro _ _; simp)
  let g19 := g18.snocPost _
    (.ret _ 0 (.extract .min) (.extractRet (some 3)) rfl) (by intro _ _; simp)
  let g20 := g19.snocPost _
    (.ret _ 1 (.extract .max) (.extractRet (some 10)) rfl) (by intro _ _; simp)
  obtain ⟨exec, hfin, _, hord⟩ := g20.toExec
  exact ⟨exec, fun t x _ td ti p q _ _ hd hi => hord td ti p q x hd hi,
    by rw [hfin]; rfl, genericDEPQ_isLinearizable exec, genericDEPQ_amortized_pq_ops exec⟩

end Papers.arxiv_2508_13399
