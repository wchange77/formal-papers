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

public import Papers.arxiv_2508_13399.ListInvariants

/-!
# Section 5: Linearizability of the List-Based Multi-Consumer DEPQ (`arXiv:2508.13399`)

This module completes the linearizability proof of Section 5 (`main.tex:1148–1195`):

1. **Simulation to Algorithm 1 (`listDEPQ_dual_isLinearizable`, `main.tex:1148–1190`)**:
   Every execution of the dual-consumer list-based core (`ListExec P Key`) with distinct inserted
   keys simulates an execution of Algorithm 1 (`GenericExec P Key false true`) at the exact
   linearization points specified in `main.tex:1174–1190` (`L:ins0-cas`, `L:readLastNext`,
   `L:mark`, and `L:reserve`), and is therefore linearizable by Theorem 1.
2. **Theorem 2 (`listDEPQ_isLinearizable`, `main.tex:1192–1194`)**:
   Wrapping Algorithm 3's dual-consumer core with the Section 4 two-combiner CC-Synch wrapper
   (`CombiningExec (listDualSystem P Key)`) yields a linearizable multi-consumer DEPQ whenever
   inserted keys are distinct (`CombinedDistinctKeys`).

## Main results

* `Papers.arxiv_2508_13399.listDEPQ_dual_isLinearizable`: linearizability of the dual-consumer
  list-based core under `DistinctInsertedKeys`.
* `Papers.arxiv_2508_13399.listDEPQ_isLinearizable`: **Theorem 2** (`main.tex:1192–1194`),
  linearizability of the full multi-consumer list-based DEPQ with combining.
-/

public section

namespace Papers.arxiv_2508_13399

open Cslib.Distributed.ConcurrentObjects

universe u

/-! ### 1. Uniqueness of the `L_e = del ++ act` Decomposition & Simulation Projection -/

/-- Any two `Nodup` decompositions `del₁ ++ act₁ = del₂ ++ act₂` whose prefixes are characterized
by the same predicate `P` must coincide (`del₁ = del₂ ∧ act₁ = act₂`). -/
private theorem del_act_eq_of_chain_eq {del₁ act₁ del₂ act₂ : List ℕ} {P : ℕ → Prop}
    (hcat : del₁ ++ act₁ = del₂ ++ act₂)
    (hnd₁ : (del₁ ++ act₁).Nodup) (hnd₂ : (del₂ ++ act₂).Nodup)
    (h₁ : ∀ u ∈ del₁ ++ act₁, P u ↔ u ∈ del₁)
    (h₂ : ∀ u ∈ del₂ ++ act₂, P u ↔ u ∈ del₂) :
    del₁ = del₂ ∧ act₁ = act₂ := by
  have hlen : del₁.length = del₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt2 : del₁.length < (del₂ ++ act₂).length := by rw [List.length_append]; omega
      have hlt1 : del₁.length < (del₁ ++ act₁).length := hcat.symm ▸ hlt2
      set x := (del₁ ++ act₁)[del₁.length]'hlt1
      have hx_eq : x = (del₂ ++ act₂)[del₁.length]'hlt2 := by
        have hget := congrArg (fun L => L[del₁.length]?) hcat
        rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hget
        exact Option.some.inj hget
      have hx_del₂ : x ∈ del₂ := by
        rw [hx_eq, List.getElem_append_left hlt]; exact List.getElem_mem _
      have hx_P : P x := (h₂ x (hx_eq ▸ List.getElem_mem _)).mpr hx_del₂
      have hx_del₁ : x ∈ del₁ := (h₁ x (List.getElem_mem _)).mp hx_P
      have hx_act₁ : x ∈ act₁ := by
        change (del₁ ++ act₁)[del₁.length]'hlt1 ∈ act₁
        rw [List.getElem_append_right (le_refl _)]; exact List.getElem_mem _
      exact (List.nodup_append.mp hnd₁).2.2 x hx_del₁ x hx_act₁ rfl
    · have hlt1 : del₂.length < (del₁ ++ act₁).length := by rw [List.length_append]; omega
      have hlt2 : del₂.length < (del₂ ++ act₂).length := hcat ▸ hlt1
      set x := (del₂ ++ act₂)[del₂.length]'hlt2
      have hx_eq : x = (del₁ ++ act₁)[del₂.length]'hlt1 := by
        have hget := congrArg (fun L => L[del₂.length]?) hcat.symm
        rw [List.getElem?_eq_getElem hlt2, List.getElem?_eq_getElem hlt1] at hget
        exact Option.some.inj hget
      have hx_del₁ : x ∈ del₁ := by
        rw [hx_eq, List.getElem_append_left hgt]; exact List.getElem_mem _
      have hx_P : P x := (h₁ x (hx_eq ▸ List.getElem_mem _)).mpr hx_del₁
      have hx_del₂ : x ∈ del₂ := (h₂ x (List.getElem_mem _)).mp hx_P
      have hx_act₂ : x ∈ act₂ := by
        change (del₂ ++ act₂)[del₂.length]'hlt2 ∈ act₂
        rw [List.getElem_append_right (le_refl _)]; exact List.getElem_mem _
      exact (List.nodup_append.mp hnd₂).2.2 x hx_del₂ x hx_act₂ rfl
  have hdel : del₁ = del₂ := by
    have h1 := congrArg (List.take del₁.length) hcat
    rw [List.take_left, hlen, List.take_left] at h1; exact h1
  subst hdel
  exact ⟨rfl, List.append_cancel_left hcat⟩

private theorem endListInvWith_unique {P Key : Type u} [LinearOrder Key]
    {s : ListState P Key} {e : End} {del₁ act₁ del₂ act₂ : List ℕ}
    (h₁ : EndListInvWith s e del₁ act₁) (h₂ : EndListInvWith s e del₂ act₂) :
    del₁ = del₂ ∧ act₁ = act₂ :=
  del_act_eq_of_chain_eq (h₁.chain.unique h₂.chain) h₁.chain.2.1 h₂.chain.2.1 h₁.del_eq h₂.del_eq

private noncomputable def listAct {P Key : Type u} [LinearOrder Key]
    (s : ListState P Key) (e : End) (h : ListStateInv s) : List ℕ :=
  (h.endInv e).choose_spec.choose

private theorem listAct_eq_of {P Key : Type u} [LinearOrder Key]
    {s : ListState P Key} {e : End} (h : ListStateInv s) {del act : List ℕ}
    (he : EndListInvWith s e del act) : listAct s e h = act :=
  (endListInvWith_unique (h.endInv e).choose_spec.choose_spec he).2

private noncomputable def activeItems {P Key : Type u} [LinearOrder Key]
    (s : ListState P Key) (e : End) (h : ListStateInv s) : Finset (PQItem Key) :=
  ((listAct s e h).filterMap fun nid =>
    ((s.nodes nid).key).map fun k => (⟨nid - 1, k⟩ : PQItem Key)).toFinset

private theorem mem_activeItems_iff {P Key : Type u} [LinearOrder Key]
    {s : ListState P Key} {e : End} (h : ListStateInv s) {del act : List ℕ}
    (he : EndListInvWith s e del act) (it : PQItem Key) :
    it ∈ activeItems s e h ↔
      ∃ nid ∈ act, nid - 1 = it.id ∧ (s.nodes nid).key = some it.key := by
  rw [activeItems, listAct_eq_of h he, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨nid, hmem, hmap⟩
    cases hkey : (s.nodes nid).key with
    | none => rw [hkey] at hmap; nomatch hmap
    | some k =>
      rw [hkey] at hmap
      simp only [Option.map_some, Option.some.injEq] at hmap
      cases hmap
      exact ⟨nid, hmem, rfl, hkey⟩
  · rintro ⟨nid, hmem, hid, hkey⟩
    refine ⟨nid, hmem, ?_⟩
    rw [hkey]
    simp only [Option.map_some, Option.some.injEq]
    cases it; simp only at hid; subst hid; rfl

private def projPhase {Key : Type u} (nodes : ℕ → ListNode Key) :
    ListPhase Key → GenericPhase Key
  | .idle => .idle
  | .insAlloc k => .insAlloc k
  | .insInit .min nid k | .insRead1 .min nid k _ | .insWhile .min nid k _ _ _
  | .insNewSucc .min nid k _ _ | .insCAS .min nid k _ _ => .insMin ⟨nid - 1, k⟩
  | .insInit .max nid k | .insRead1 .max nid k _ | .insWhile .max nid k _ _ _
  | .insNewSucc .max nid k _ _ | .insCAS .max nid k _ _ => .insMax ⟨nid - 1, k⟩
  | .exReadLast e | .exReadNext e _ | .exMark e _ => .exLoop e
  | .exWriteLast e nxt | .exReserve e nxt =>
    match (nodes nxt).key with
    | some k => .exTAS e ⟨nxt - 1, k⟩
    | none => .exLoop e
  | .returning op resp => .returning op resp

private theorem projPhase_isActiveExtract {Key : Type u} {nodes : ℕ → ListNode Key}
    {ph : ListPhase Key} {e : End} :
    (projPhase nodes ph).isActiveExtract e ↔ ph.isActiveExtract e := by
  cases ph with
  | insInit d _ _ | insRead1 d _ _ _ | insWhile d _ _ _ _ _
  | insNewSucc d _ _ _ _ | insCAS d _ _ _ _ =>
    cases d <;> simp [projPhase]
  | exWriteLast d nxt | exReserve d nxt =>
    dsimp only [projPhase]
    cases (nodes nxt).key <;>
      simp
  | returning op resp =>
    cases op <;> simp [projPhase]
  | _ => simp [projPhase]

private theorem projPhase_congr_keys {P Key : Type u} [LinearOrder Key]
    {s₁ : ListState P Key} {nodes₂ : ℕ → ListNode Key} (hinv : ListStateInv s₁) (p : P)
    (hkeys : ∀ u, u < s₁.nextId → (nodes₂ u).key = (s₁.nodes u).key) :
    projPhase nodes₂ (s₁.threads p) = projPhase s₁.nodes (s₁.threads p) := by
  cases hth : s₁.threads p with
  | exWriteLast e nxt =>
    obtain ⟨del, act, he⟩ := hinv.endInv e
    obtain ⟨_, _, _, _, hnxt⟩ := he.lastDel_postMark p nxt hth
    simp [projPhase, hkeys nxt (hinv.inserted_bounds e nxt hnxt).2]
  | exReserve e nxt =>
    obtain ⟨del, act, he⟩ := hinv.endInv e
    have hnxt := (he.exReserve_var p nxt hth).2
    simp [projPhase, hkeys nxt (hinv.inserted_bounds e nxt hnxt).2]
  | insInit d _ _ | insRead1 d _ _ _ | insWhile d _ _ _ _ _
  | insNewSucc d _ _ _ _ | insCAS d _ _ _ _ => cases d <;> rfl
  | _ => rfl

/-- Simulation projection from a valid `ListState` to a `GenericState` (with `withDelete = false`,
`dualConsumer = true`). -/
private noncomputable def projListState {P Key : Type u} [LinearOrder Key]
    (s : ListState P Key) (h : ListStateInv s) : GenericState P Key where
  pq e := activeItems s e h
  reserved id := if id + 1 < s.nextId then (s.nodes (id + 1)).reserved else false
  nextId := s.nextId - 1
  threads p := projPhase s.nodes (s.threads p)
  completed := s.completed
  history := s.history

private theorem projListState_eq_of_eq {P Key : Type u} [LinearOrder Key]
    {s₁ s₂ : ListState P Key} (heq : s₁ = s₂)
    (h₁ : ListStateInv s₁) (h₂ : ListStateInv s₂) :
    projListState s₁ h₁ = projListState s₂ h₂ := by
  subst heq; rfl

private theorem projListState_init {P Key : Type u} [LinearOrder Key]
    (h : ListStateInv (listInit P Key)) :
    projListState (listInit P Key) h = genericInit P Key := by
  have hpq : (fun e => activeItems (listInit P Key) e h) = fun _ => ∅ := by
    funext e; ext it
    have hinit : EndListInvWith (listInit P Key) e [0] [] := {
      del_ne := List.cons_ne_nil _ _
      chain := ⟨List.cons_ne_nil _ _, List.nodup_singleton 0, rfl,
        fun i hi => by simp at hi,
        fun w hw => by simp only [List.append_nil, List.getLast?_singleton,
          Option.some.injEq] at hw; subst hw; rfl⟩
      chain_nodes := fun u hu => by
        simp only [List.append_nil, List.mem_singleton] at hu; exact Or.inl hu
      del_eq := fun u hu => by simp at hu ⊢
      act_sorted := List.Pairwise.nil
      act_real := fun _ hm => nomatch hm
      del_internal_marked := fun i hi => by simp at hi
      del_last_unmarked := rfl
      act_unmarked := fun _ hm => nomatch hm
      unreached_marked := fun u hu hnot => by
        simp only [listInit_inserted, Finset.notMem_empty, or_false] at hu
        simp only [List.append_nil, List.mem_singleton] at hnot
        exact absurd hu hnot
      lastDel_postMark := fun _ _ h' => by simp at h'
      lastDel_normal := fun _ => rfl
      exReadNext_var := fun _ _ h' => by simp at h'
      exMark_var := fun _ _ h' => by simp at h'
      exReserve_var := fun _ _ h' => by simp at h' }
    simp [mem_activeItems_iff h hinit]
  have hres : (fun id => if id + 1 < (listInit P Key).nextId then
      ((listInit P Key).nodes (id + 1)).reserved else false) = fun _ => false := by
    funext id; simp
  unfold projListState
  change GenericState.mk _ _ _ _ _ _ =
    GenericState.mk (fun _ => ∅) (fun _ => false) 0 (fun _ => .idle) (fun _ => 0) []
  congr 1

private theorem activeItems_eq_of_same_act {P Key : Type u} [LinearOrder Key]
    {s s' : ListState P Key} {e : End} (h : ListStateInv s) (h' : ListStateInv s')
    (hhead : s'.head e = s.head e)
    (hlog : s'.logDeleted e = s.logDeleted e)
    (hnext : ∀ u, (u = 0 ∨ u ∈ s.inserted e) → ((s'.nodes u).next e).1 = ((s.nodes u).next e).1)
    (hkeys : ∀ u, u ∈ s.inserted e → (s'.nodes u).key = (s.nodes u).key) :
    activeItems s' e h' = activeItems s e h := by
  obtain ⟨del, act, he⟩ := h.endInv e
  obtain ⟨del', act', he'⟩ := h'.endInv e
  have hch' : IsListChain s' e (del ++ act) :=
    isListChain_update_unreached he.chain hhead (fun u hu => hnext u (he.chain_nodes u hu))
  obtain ⟨hdel, hact⟩ := del_act_eq_of_chain_eq (he'.chain.unique hch')
    he'.chain.2.1 he.chain.2.1 he'.del_eq (fun u hu => hlog ▸ he.del_eq u hu)
  subst hdel; subst hact
  ext it
  rw [mem_activeItems_iff h' he', mem_activeItems_iff h he]
  constructor
  · rintro ⟨nid, hm, hid, hk⟩
    exact ⟨nid, hm, hid, (hkeys nid (he.act_real nid hm)).symm.trans hk⟩
  · rintro ⟨nid, hm, hid, hk⟩
    exact ⟨nid, hm, hid, (hkeys nid (he.act_real nid hm)).trans hk⟩

private theorem projListState_stutter_of_eq {P Key : Type u} [LinearOrder Key]
    {s s' : ListState P Key} (hinv : ListStateInv s) (hinv' : ListStateInv s')
    (hpq : ∀ e, activeItems s' e hinv' = activeItems s e hinv)
    (hres : ∀ id, (if id + 1 < s'.nextId then (s'.nodes (id + 1)).reserved else false) =
      (if id + 1 < s.nextId then (s.nodes (id + 1)).reserved else false))
    (hnid : s'.nextId = s.nextId)
    (hth : ∀ p, projPhase s'.nodes (s'.threads p) = projPhase s.nodes (s.threads p))
    (hcomp : s'.completed = s.completed) (hhist : s'.history = s.history) :
    projListState s' hinv' = projListState s hinv := by
  unfold projListState
  congr 1
  · funext e; exact hpq e
  · funext id; exact hres id
  · exact congrArg (· - 1) hnid
  · funext p; exact hth p

private theorem listStep_simulates {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {s s' : ListState P Key} {a : ListAction P Key} (hstep : ListStep s a s')
    (hinv : ListStateInv s) (hinv' : ListStateInv s') :
    projListState s' hinv' = projListState s hinv ∨
      ∃ ga, GenericStep false true (projListState s hinv) ga (projListState s' hinv') := by
  cases hstep with
  | invokeInsert p k hph =>
    let s1 : ListState P Key :=
      { s with
        threads := Function.update s.threads p (.insAlloc k)
        history := s.history ++ [.inv p () (.insert k)] }
    right; refine ⟨.invoke p (.insert k), ?_⟩
    have hgs := GenericStep.invokeInsert (withDelete := false) (dualConsumer := true)
      (projListState s hinv) p k (by simp [projListState, hph, projPhase])
    have heq : projListState s1 hinv' =
        { projListState s hinv with
          threads := Function.update (projListState s hinv).threads p (.insAlloc k)
          history := (projListState s hinv).history ++ [.inv p () (.insert k)] } := by
      unfold projListState
      congr 1
      · funext e
        exact activeItems_eq_of_same_act hinv hinv' rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
      · funext q; by_cases hqp : q = p
        · subst hqp; simp [s1, Function.update_self, projPhase]
        · simp [s1, Function.update_of_ne hqp]
    exact heq ▸ hgs
  | invokeExtract p e hph hdc =>
    let s1 : ListState P Key :=
      { s with
        threads := Function.update s.threads p (.exReadLast e)
        history := s.history ++ [.inv p () (.extract e)] }
    right; refine ⟨.invoke p (.extract e), ?_⟩
    have hgs := GenericStep.invokeExtract (withDelete := false) (dualConsumer := true)
      (projListState s hinv) p e (by simp [projListState, hph, projPhase])
      (fun _ q hq => hdc q (projPhase_isActiveExtract.mp hq))
    have heq : projListState s1 hinv' =
        { projListState s hinv with
          threads := Function.update (projListState s hinv).threads p (.exLoop e)
          history := (projListState s hinv).history ++ [.inv p () (.extract e)] } := by
      unfold projListState
      congr 1
      · funext d
        exact activeItems_eq_of_same_act hinv hinv' rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
      · funext q; by_cases hqp : q = p
        · subst hqp; simp [s1, Function.update_self, projPhase]
        · simp [s1, Function.update_of_ne hqp]
    exact heq ▸ hgs
  | insAlloc p k hph =>
    let s1 : ListState P Key :=
      { s with
        nodes := Function.update s.nodes s.nextId (newListNode k)
        nextId := s.nextId + 1
        threads := Function.update s.threads p (.insInit .min s.nextId k) }
    right; refine ⟨.insAlloc p k (s.nextId - 1), ?_⟩
    have hgs := GenericStep.insAlloc (withDelete := false) (dualConsumer := true)
      (projListState s hinv) p k (by simp [projListState, hph, projPhase])
    have hpos := hinv.nextId_pos
    have hnode_old : ∀ u, u < s.nextId →
        Function.update s.nodes s.nextId (newListNode k) u = s.nodes u := fun u hu =>
      Function.update_of_ne (Nat.ne_of_lt hu) ..
    have heq : projListState s1 hinv' =
        { projListState s hinv with
          nextId := (projListState s hinv).nextId + 1
          threads := Function.update (projListState s hinv).threads p
            (.insMin ⟨(projListState s hinv).nextId, k⟩) } := by
      unfold projListState
      congr 1
      · funext d
        refine activeItems_eq_of_same_act hinv hinv' rfl rfl ?_ ?_
        · intro u hu
          have hne : u ≠ s.nextId := hu.elim (fun h0 => by omega)
            (fun hi => Nat.ne_of_lt (hinv.inserted_bounds d u hi).2)
          simp [Function.update_of_ne hne]
        · intro u hu; simp [hnode_old u (hinv.inserted_bounds d u hu).2]
      · funext id
        by_cases hlt : id + 1 < s.nextId
        · have hlt' : id + 1 < s.nextId + 1 := Nat.lt_succ_of_lt hlt
          simp only [s1, hlt, hlt', ↓reduceIte, hnode_old (id + 1) hlt]
        · by_cases heq' : id + 1 = s.nextId
          · simp [s1, heq']
          · have hgt : ¬ id + 1 < s.nextId + 1 := by omega
            simp [s1, hlt, hgt]
      · dsimp only [s1]; omega
      · funext q; by_cases hqp : q = p
        · subst hqp; simp [s1, Function.update_self, projPhase]
        · simp only [s1, Function.update_of_ne hqp]
          exact projPhase_congr_keys hinv q (fun u hu => by simp [hnode_old u hu])
    exact heq ▸ hgs
  | insInitPred p e nid k hph =>
    left
    refine projListState_stutter_of_eq hinv hinv'
      (fun d => activeItems_eq_of_same_act hinv hinv' rfl rfl (fun _ _ => rfl) (fun _ _ => rfl))
      (fun _ => rfl) rfl (fun q => ?_) rfl rfl
    by_cases hqp : q = p
    · subst hqp; simp only [Function.update_self, hph]; cases e <;> rfl
    · simp [Function.update_of_ne hqp]
  | insRead1 p e nid k pred hph =>
    left
    refine projListState_stutter_of_eq hinv hinv'
      (fun d => activeItems_eq_of_same_act hinv hinv' rfl rfl (fun _ _ => rfl) (fun _ _ => rfl))
      (fun _ => rfl) rfl (fun q => ?_) rfl rfl
    by_cases hqp : q = p
    · subst hqp; simp only [Function.update_self, hph]; cases e <;> rfl
    · simp [Function.update_of_ne hqp]
  | insAdvance p e nid k pred cid marked hph _ =>
    left
    refine projListState_stutter_of_eq hinv hinv'
      (fun d => activeItems_eq_of_same_act hinv hinv' rfl rfl (fun _ _ => rfl) (fun _ _ => rfl))
      (fun _ => rfl) rfl (fun q => ?_) rfl rfl
    by_cases hqp : q = p
    · subst hqp; simp only [Function.update_self, hph]; cases e <;> rfl
    · simp [Function.update_of_ne hqp]
  | insExitWhile p e nid k pred curr hph _ =>
    left
    refine projListState_stutter_of_eq hinv hinv'
      (fun d => activeItems_eq_of_same_act hinv hinv' rfl rfl (fun _ _ => rfl) (fun _ _ => rfl))
      (fun _ => rfl) rfl (fun q => ?_) rfl rfl
    by_cases hqp : q = p
    · subst hqp; simp only [Function.update_self, hph]; cases e <;> rfl
    · simp [Function.update_of_ne hqp]
  | insNewSucc p e nid k pred curr hph =>
    left
    have hp_inv := hinv.ins_phase p; rw [hph] at hp_inv
    have hnid1 := hp_inv.1; have hnotins := hp_inv.2.2.2.1
    have hkey_same : ∀ u, (updateNodeNext s.nodes nid e (curr, false) u).key = (s.nodes u).key :=
      fun _ => by simp
    refine projListState_stutter_of_eq hinv hinv' (fun d => ?_) (fun _ => by simp)
      rfl (fun q => ?_) rfl rfl
    · refine activeItems_eq_of_same_act hinv hinv' rfl rfl ?_ (fun u _ => hkey_same u)
      intro u hu
      by_cases hde : d = e
      · subst hde
        have hne : u ≠ nid := fun heq => hu.elim (fun h0 => by omega) (fun hi => hnotins (heq ▸ hi))
        simp [updateNodeNext_of_ne _ hne]
      · by_cases hu' : u = nid
        · subst hu'; simp [updateNodeNext_next_of_ne_end _ _ _ hde]
        · simp [updateNodeNext_of_ne _ hu']
    · by_cases hqp : q = p
      · subst hqp; simp only [Function.update_self, hph]; cases e <;> rfl
      · simp only [Function.update_of_ne hqp]
        exact projPhase_congr_keys hinv q (fun u _ => hkey_same u)
  | insCASSucc p e nid k pred curr hph hcas =>
    let s1 : ListState P Key :=
      { s with
        nodes := updateNodeNext s.nodes pred e (some nid, false)
        inserted := Function.update s.inserted e (insert nid (s.inserted e))
        threads := Function.update s.threads p
          (match e with
           | .min => .insInit .max nid k
           | .max => .returning (.insert k) .insertAck) }
    have hinv1 : ListStateInv s1 := by cases e <;> exact hinv'
    right
    have hp_inv := hinv.ins_phase p; rw [hph] at hp_inv
    obtain ⟨hnid1, _, hnid_key, hnid_notins, _, hvp, _, _, hnid_next⟩ := hp_inv
    have hkey_same : ∀ u, (updateNodeNext s.nodes pred e (some nid, false) u).key =
        (s.nodes u).key := fun _ => by
      simp
    have hpq_e : activeItems s1 e hinv1 = insert ⟨nid - 1, k⟩ (activeItems s e hinv) := by
      obtain ⟨del, act, he⟩ := hinv.endInv e
      obtain ⟨del', act', he'⟩ := hinv1.endInv e
      have hpred_mem : pred ∈ del ++ act := by
        by_contra hnot
        have hmk := he.unreached_marked pred hvp.1 hnot
        rw [hcas] at hmk; cases hmk
      have hnid_not_mem : nid ∉ del ++ act := fun hm =>
        (he.chain_nodes nid hm).elim (fun h0 => by omega) hnid_notins
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hpred_mem
      have hpred_ge : del.length - 1 ≤ idx := by
        by_contra hlt
        have hmk := he.del_internal_marked idx (by omega)
        have hget : (del ++ act)[idx] = del[idx]'(by omega) := List.getElem_append_left (by omega)
        rw [hget] at hidx_eq; rw [hidx_eq, hcas] at hmk; cases hmk
      have hnew_ch : IsListChain s1 e
          ((del ++ act).take (idx + 1) ++ nid :: (del ++ act).drop (idx + 1)) := by
        refine isListChain_insert_after (s' := s1) he.chain rfl hidx_lt hnid_not_mem ?_ ?_ ?_
        · rw [hidx_eq]; simp [s1]
        · have hne : nid ≠ pred := fun h => hnid_not_mem (h ▸ hpred_mem)
          rw [hidx_eq]; simp [s1, updateNodeNext_of_ne _ hne, hnid_next, hcas]
        · intro u _ hne; rw [hidx_eq] at hne; simp [s1, updateNodeNext_of_ne _ hne]
      set k_off := idx + 1 - del.length
      have hdel_pos : 0 < del.length := List.length_pos_iff.mpr he.del_ne
      set act_new := act.take k_off ++ nid :: act.drop k_off
      have hch_eq : (del ++ act).take (idx + 1) ++ nid :: (del ++ act).drop (idx + 1) =
          del ++ act_new := by
        rw [List.take_append, List.take_of_length_le (by omega),
          List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, List.append_assoc]
      rw [hch_eq] at hnew_ch
      have hmem_new : ∀ u, u ∈ act_new ↔ u = nid ∨ u ∈ act := fun u => by
        simp only [act_new, List.mem_append, List.mem_cons]
        have hsp : act = act.take k_off ++ act.drop k_off := (List.take_append_drop k_off act).symm
        constructor
        · rintro (h | rfl | h)
          · exact Or.inr (List.mem_of_mem_take h)
          · exact Or.inl rfl
          · exact Or.inr (List.mem_of_mem_drop h)
        · rintro (rfl | h)
          · exact Or.inr (Or.inl rfl)
          · rw [hsp, List.mem_append] at h; exact h.elim Or.inl (fun h2 => Or.inr (Or.inr h2))
      have hdel_eq_new : ∀ u ∈ del ++ act_new, u ∈ s1.logDeleted e ↔ u ∈ del := fun u hu => by
        rcases List.mem_append.mp hu with hd | ha
        · exact he.del_eq u (List.mem_append_left _ hd)
        · rcases (hmem_new u).mp ha with hu_eq | hi
          · rw [hu_eq]
            exact ⟨fun hld => (hinv.logDel_subset e nid hld).elim
              (fun h0 => by omega) (fun hi' => absurd hi' hnid_notins),
              fun hm => absurd (List.mem_append_left _ hm) hnid_not_mem⟩
          · exact he.del_eq u (List.mem_append_right _ hi)
      obtain ⟨hdel_eq, hact_eq⟩ := del_act_eq_of_chain_eq (he'.chain.unique hnew_ch)
        he'.chain.2.1 hnew_ch.2.1 he'.del_eq hdel_eq_new
      subst hdel_eq; subst hact_eq
      ext it
      rw [mem_activeItems_iff hinv1 he', Finset.mem_insert, mem_activeItems_iff hinv he]
      constructor
      · rintro ⟨u, hu, hid, hk⟩
        dsimp only [s1] at hk; rw [hkey_same u] at hk
        rcases (hmem_new u).mp hu with hu_eq | hu_act
        · left; rw [hu_eq] at hid hk; rw [hnid_key] at hk; injection hk with hkeq
          cases it; dsimp only at hid hkeq; subst hid; subst hkeq; rfl
        · exact Or.inr ⟨u, hu_act, hid, hk⟩
      · rintro (rfl | ⟨u, hu, hid, hk⟩)
        · exact ⟨nid, (hmem_new nid).mpr (Or.inl rfl), rfl, (hkey_same nid).trans hnid_key⟩
        · exact ⟨u, (hmem_new u).mpr (Or.inr hu), hid, (hkey_same u).trans hk⟩
    have hpq_ne : ∀ d, d ≠ e → activeItems s1 d hinv1 = activeItems s d hinv := fun d hde => by
      refine activeItems_eq_of_same_act hinv hinv1 rfl rfl ?_ (fun u _ => hkey_same u)
      intro u _
      by_cases hup : u = pred
      · subst hup; simp [s1, updateNodeNext_next_of_ne_end _ _ _ hde]
      · simp [s1, updateNodeNext_of_ne _ hup]
    cases e with
    | min =>
      refine ⟨.insPQ p .min ⟨nid - 1, k⟩, ?_⟩
      have hgs := GenericStep.insMin (withDelete := false) (dualConsumer := true)
        (projListState s hinv) p ⟨nid - 1, k⟩ (by simp [projListState, hph, projPhase])
      have heq : projListState s1 hinv1 =
          { projListState s hinv with
            pq := Function.update (projListState s hinv).pq .min
              (insert ⟨nid - 1, k⟩ ((projListState s hinv).pq .min))
            threads := Function.update (projListState s hinv).threads p
              (.insMax ⟨nid - 1, k⟩) } := by
        unfold projListState
        congr 1
        · funext d; cases d
          · simp [Function.update_self, hpq_e]
          · simp [hpq_ne .max (by decide)]
        · funext id; simp [s1]
        · funext q; by_cases hqp : q = p
          · subst hqp; simp [s1, Function.update_self, projPhase]
          · simp only [s1, Function.update_of_ne hqp]
            exact projPhase_congr_keys hinv q (fun u _ => hkey_same u)
      exact heq ▸ hgs
    | max =>
      refine ⟨.insPQ p .max ⟨nid - 1, k⟩, ?_⟩
      have hgs := GenericStep.insMax (withDelete := false) (dualConsumer := true)
        (projListState s hinv) p ⟨nid - 1, k⟩ (by simp [projListState, hph, projPhase])
      have heq : projListState s1 hinv1 =
          { projListState s hinv with
            pq := Function.update (projListState s hinv).pq .max
              (insert ⟨nid - 1, k⟩ ((projListState s hinv).pq .max))
            threads := Function.update (projListState s hinv).threads p
              (.returning (.insert k) .insertAck) } := by
        unfold projListState
        congr 1
        · funext d; cases d
          · simp [hpq_ne .min (by decide)]
          · simp [Function.update_self, hpq_e]
        · funext id; simp [s1]
        · funext q; by_cases hqp : q = p
          · subst hqp; simp [s1, Function.update_self, projPhase]
          · simp only [s1, Function.update_of_ne hqp]
            exact projPhase_congr_keys hinv q (fun u _ => hkey_same u)
      exact heq ▸ hgs
  | insCASFail p e nid k pred curr hph _ =>
    left
    refine projListState_stutter_of_eq hinv hinv'
      (fun d => activeItems_eq_of_same_act hinv hinv' rfl rfl (fun _ _ => rfl) (fun _ _ => rfl))
      (fun _ => rfl) rfl (fun q => ?_) rfl rfl
    by_cases hqp : q = p
    · subst hqp; simp only [Function.update_self, hph]; cases e <;> rfl
    · simp [Function.update_of_ne hqp]
  | exReadLast p e hph =>
    left
    refine projListState_stutter_of_eq hinv hinv'
      (fun d => activeItems_eq_of_same_act hinv hinv' rfl rfl (fun _ _ => rfl) (fun _ _ => rfl))
      (fun _ => rfl) rfl (fun q => ?_) rfl rfl
    by_cases hqp : q = p
    · subst hqp; simp [Function.update_self, hph, projPhase]
    · simp [Function.update_of_ne hqp]
  | exReadNextEmpty p e last hph hnone =>
    let s1 : ListState P Key :=
      { s with threads := Function.update s.threads p (.returning (.extract e) (.extractRet none)) }
    right; refine ⟨.exPQEmpty p e, ?_⟩
    have hempty : activeItems s e hinv = ∅ := by
      obtain ⟨del, act, he⟩ := hinv.endInv e
      have hlast_eq := he.exReadNext_var p last hph
      have hno_post : ∀ q nxt, s.threads q ≠ .exWriteLast e nxt := fun q nxt hq => by
        have hqp := hinv.dual_ex e p q (by rw [hph]; rfl) (by rw [hq]; rfl)
        subst hqp; rw [hph] at hq; nomatch hq
      have hlast_gl : last = del.getLast he.del_ne := hlast_eq.trans (he.lastDel_normal hno_post)
      have hact_nil : act = [] := by
        cases hact : act with
        | nil => rfl
        | cons a as =>
          have hpos := List.length_pos_iff.mpr he.del_ne
          have hlt : del.length - 1 + 1 < (del ++ act).length := by
            rw [hact, List.length_append, List.length_cons]; omega
          have hptr := he.chain.2.2.2.1 (del.length - 1) hlt
          have hlhs : (del ++ act)[del.length - 1]'(Nat.lt_of_succ_lt hlt) = last := by
            rw [List.getElem_append_left (by omega : del.length - 1 < del.length),
              ← List.getLast_eq_getElem he.del_ne, ← hlast_gl]
          rw [hlhs, hnone] at hptr; nomatch hptr
      ext it; simp [mem_activeItems_iff hinv he, hact_nil]
    have hgs := GenericStep.exPQEmpty (withDelete := false) (dualConsumer := true)
      (projListState s hinv) p e (by simp [projListState, hph, projPhase]) hempty
    have heq : projListState s1 hinv' =
        { projListState s hinv with
          threads := Function.update (projListState s hinv).threads p
            (.returning (.extract e) (.extractRet none)) } := by
      unfold projListState
      congr 1
      · funext d
        exact activeItems_eq_of_same_act hinv hinv' rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
      · funext q; by_cases hqp : q = p
        · subst hqp; simp [s1, Function.update_self, projPhase]
        · simp [s1, Function.update_of_ne hqp]
    exact heq ▸ hgs
  | exReadNextSome p e last nxt hph _ =>
    left
    refine projListState_stutter_of_eq hinv hinv'
      (fun d => activeItems_eq_of_same_act hinv hinv' rfl rfl (fun _ _ => rfl) (fun _ _ => rfl))
      (fun _ => rfl) rfl (fun q => ?_) rfl rfl
    by_cases hqp : q = p
    · subst hqp; simp [Function.update_self, hph, projPhase]
    · simp [Function.update_of_ne hqp]
  | exMark p e last nxt hph hptr =>
    let s1 : ListState P Key :=
      { s with
        nodes := updateNodeNext s.nodes last e (some nxt, true)
        logDeleted := Function.update s.logDeleted e (insert nxt (s.logDeleted e))
        threads := Function.update s.threads p (.exWriteLast e nxt) }
    right
    obtain ⟨del, act, he⟩ := hinv.endInv e
    obtain ⟨hlast_eq, hact_ne⟩ := he.exMark_var p last hph
    have hno_post : ∀ q nxt', s.threads q ≠ .exWriteLast e nxt' := fun q nxt' hq => by
      have hqp := hinv.dual_ex e p q (by rw [hph]; rfl) (by rw [hq]; rfl)
      subst hqp; rw [hph] at hq; nomatch hq
    have hlast_gl : last = del.getLast he.del_ne := hlast_eq.trans (he.lastDel_normal hno_post)
    cases hact_eq : act with
    | nil => exact absurd hact_eq hact_ne
    | cons a act_tail =>
      have hpos := List.length_pos_iff.mpr he.del_ne
      have hlast_idx : del.length - 1 + 1 < (del ++ act).length := by
        rw [hact_eq, List.length_append, List.length_cons]; omega
      have hnext_a : ((s.nodes last).next e).1 = some a := by
        have h1 := he.chain.2.2.2.1 (del.length - 1) hlast_idx
        have hlhs : (del ++ act)[del.length - 1]'(Nat.lt_of_succ_lt hlast_idx) = last := by
          rw [List.getElem_append_left (by omega : del.length - 1 < del.length),
            ← List.getLast_eq_getElem he.del_ne, ← hlast_gl]
        have hrhs : (del ++ act)[del.length - 1 + 1]'hlast_idx = a := by
          have : del.length - 1 + 1 = del.length := by omega
          simp only [this, hact_eq, List.getElem_append_right (le_refl _), Nat.sub_self,
            List.getElem_cons_zero]
        rw [hlhs, hrhs] at h1; exact h1
      have ha_eq : a = nxt := Option.some.inj (hnext_a.symm.trans hptr)
      rw [ha_eq] at hact_eq
      have hnxt_ins : nxt ∈ s.inserted e := he.act_real nxt (hact_eq ▸ List.mem_cons_self)
      obtain ⟨hnxt1, hnxt2⟩ := hinv.inserted_bounds e nxt hnxt_ins
      obtain ⟨k, hnxt_key⟩ := hinv.alloc_key nxt hnxt1 hnxt2
      let it : PQItem Key := ⟨nxt - 1, k⟩
      have hit_mem : it ∈ activeItems s e hinv :=
        (mem_activeItems_iff hinv he it).mpr ⟨nxt, hact_eq ▸ List.mem_cons_self, rfl, hnxt_key⟩
      have hit_ext : ∀ y ∈ activeItems s e hinv, beforeLe it.key y.key e := by
        intro y hy
        obtain ⟨u, hu, _, huk⟩ := (mem_activeItems_iff hinv he y).mp hy
        rw [hact_eq, List.mem_cons] at hu
        rcases hu with hu_eq | hu_tail
        · rw [hu_eq, hnxt_key] at huk; injection huk with hkeq
          rw [← hkeq]; exact beforeLe_refl _ e
        · have hpw := he.act_sorted; rw [hact_eq, List.pairwise_cons] at hpw
          obtain ⟨k1, k2, hk1, hk2, hb⟩ := hpw.1 u hu_tail
          rw [hnxt_key] at hk1; injection hk1 with h1
          rw [huk] at hk2; injection hk2 with h2
          rw [← h1, ← h2] at hb
          exact beforeLe_of_before hb
      have hkey_same : ∀ u, (updateNodeNext s.nodes last e (some nxt, true) u).key =
          (s.nodes u).key := fun _ => by
        simp
      have hpq_e : activeItems s1 e hinv' = (activeItems s e hinv).erase it := by
        obtain ⟨del', act', he'⟩ := hinv'.endInv e
        have hs'_fst : ∀ u, ((s1.nodes u).next e).1 = ((s.nodes u).next e).1 := fun u => by
          by_cases hul : u = last
          · subst hul; simp [s1, hptr]
          · simp [s1, updateNodeNext_of_ne _ hul]
        have hlist_eq : (del ++ [nxt]) ++ act_tail = del ++ act := by
          rw [hact_eq]; simp [List.append_assoc]
        have hch_new : IsListChain s1 e ((del ++ [nxt]) ++ act_tail) :=
          hlist_eq.symm ▸ isListChain_update_unreached he.chain rfl (fun u _ => hs'_fst u)
        have hdel_eq_new : ∀ u ∈ (del ++ [nxt]) ++ act_tail,
            u ∈ s1.logDeleted e ↔ u ∈ del ++ [nxt] := fun u hu => by
          simp only [s1, Function.update_self, Finset.mem_insert, List.mem_append,
            List.mem_singleton]
          rw [he.del_eq u (hlist_eq ▸ hu)]; tauto
        obtain ⟨hdel_eq, hact_eq'⟩ := del_act_eq_of_chain_eq (he'.chain.unique hch_new)
          he'.chain.2.1 hch_new.2.1 he'.del_eq hdel_eq_new
        have hnd_act : (nxt :: act_tail).Nodup := by
          have hnd := (List.nodup_append.mp he.chain.2.1).2.1
          rwa [hact_eq] at hnd
        have hnxt_not_tail : nxt ∉ act_tail := (List.nodup_cons.mp hnd_act).1
        ext y
        rw [mem_activeItems_iff hinv' he', hact_eq', Finset.mem_erase, mem_activeItems_iff hinv he]
        constructor
        · rintro ⟨u, hu, hid, hk⟩
          dsimp only [s1] at hk; rw [hkey_same u] at hk
          have hu_ne : u ≠ nxt := fun heq => hnxt_not_tail (heq ▸ hu)
          have hu1 : 1 ≤ u :=
            (hinv.inserted_bounds e u (he.act_real u (hact_eq ▸ List.mem_cons_of_mem _ hu))).1
          have hy_ne : y ≠ it := fun heq => by
            have hid_eq : u - 1 = nxt - 1 := by rw [hid, heq]
            exact hu_ne (by omega)
          exact ⟨hy_ne, u, hact_eq ▸ List.mem_cons_of_mem _ hu, hid, hk⟩
        · rintro ⟨hy_ne, u, hu, hid, hk⟩
          rw [hact_eq, List.mem_cons] at hu
          rcases hu with hu_eq | hu_tail
          · rw [hu_eq, hnxt_key] at hk; injection hk with hkeq
            rw [hu_eq] at hid
            exact absurd (by cases y; dsimp only at hid hkeq; subst hid; subst hkeq; rfl) hy_ne
          · exact ⟨u, hu_tail, hid, (hkey_same u).trans hk⟩
      have hpq_ne : ∀ d, d ≠ e → activeItems s1 d hinv' = activeItems s d hinv := fun d hde => by
        refine activeItems_eq_of_same_act hinv hinv' rfl (Function.update_of_ne hde ..)
          ?_ (fun u _ => hkey_same u)
        intro u _
        by_cases hul : u = last
        · subst hul; simp [updateNodeNext_next_of_ne_end _ _ _ hde]
        · simp [updateNodeNext_of_ne _ hul]
      refine ⟨.exPQSome p e it, ?_⟩
      have hgs := GenericStep.exPQSome (withDelete := false) (dualConsumer := true)
        (projListState s hinv) p e it (by simp [projListState, hph, projPhase]) hit_mem hit_ext
      have heq : projListState s1 hinv' =
          { projListState s hinv with
            pq := Function.update (projListState s hinv).pq e
              ((projListState s hinv).pq e |>.erase it)
            threads := Function.update (projListState s hinv).threads p (.exTAS e it) } := by
        unfold projListState
        congr 1
        · funext d; by_cases hde : d = e
          · subst hde; simp [Function.update_self, hpq_e]
          · simp [Function.update_of_ne hde, hpq_ne d hde]
        · funext id; simp [s1]
        · funext q; by_cases hqp : q = p
          · subst hqp
            simp only [s1, Function.update_self, projPhase, hkey_same nxt, hnxt_key, it]
          · simp only [s1, Function.update_of_ne hqp]
            exact projPhase_congr_keys hinv q (fun u _ => hkey_same u)
      exact heq ▸ hgs
  | exWriteLast p e nxt hph =>
    left
    refine projListState_stutter_of_eq hinv hinv'
      (fun d => activeItems_eq_of_same_act hinv hinv' rfl rfl (fun _ _ => rfl) (fun _ _ => rfl))
      (fun _ => rfl) rfl (fun q => ?_) rfl rfl
    by_cases hqp : q = p
    · subst hqp; simp [Function.update_self, hph, projPhase]
    · simp [Function.update_of_ne hqp]
  | exReserveSucc p e nxt k hph hkey hres =>
    let s1 : ListState P Key :=
      { s with
        nodes := updateNodeReserved s.nodes nxt
        threads := Function.update s.threads p (.returning (.extract e) (.extractRet (some k))) }
    right
    obtain ⟨del, act, he⟩ := hinv.endInv e
    have hnxt_ins := (he.exReserve_var p nxt hph).2
    obtain ⟨hnxt1, hnxt2⟩ := hinv.inserted_bounds e nxt hnxt_ins
    let it : PQItem Key := ⟨nxt - 1, k⟩
    have hkey_same : ∀ u, (updateNodeReserved s.nodes nxt u).key = (s.nodes u).key := fun u => by
      simp
    have hnext_same : ∀ d u, (updateNodeReserved s.nodes nxt u).next d = (s.nodes u).next d :=
      fun d u => by simp
    have hunres : (projListState s hinv).reserved it.id = false := by
      dsimp only [projListState, it]
      have hadd : nxt - 1 + 1 = nxt := by omega
      simp [hadd, hnxt2, hres]
    refine ⟨.exTASSucc p e it, ?_⟩
    have hgs := GenericStep.exTASSucc (withDelete := false) (dualConsumer := true)
      (projListState s hinv) p e it (by simp [projListState, hph, projPhase, hkey, it]) hunres
    have heq : projListState s1 hinv' =
        { projListState s hinv with
          reserved := Function.update (projListState s hinv).reserved it.id true
          threads := Function.update (projListState s hinv).threads p
            (.returning (.extract e) (.extractRet (some it.key))) } := by
      unfold projListState
      congr 1
      · funext d
        exact activeItems_eq_of_same_act hinv hinv' rfl rfl
          (fun u _ => congrArg Prod.fst (hnext_same d u)) (fun u _ => hkey_same u)
      · funext id
        by_cases hid : id = nxt - 1
        · subst hid
          have hadd : nxt - 1 + 1 = nxt := by omega
          simp [s1, it, Function.update_self, hadd, hnxt2]
        · have hne_n : id + 1 ≠ nxt := by omega
          simp [s1, it, Function.update_of_ne hid, updateNodeReserved_of_ne _ hne_n]
      · funext q; by_cases hqp : q = p
        · subst hqp; simp [s1, Function.update_self, projPhase, it]
        · simp only [s1, Function.update_of_ne hqp]
          exact projPhase_congr_keys hinv q (fun u _ => hkey_same u)
    exact heq ▸ hgs
  | exReserveFail p e nxt hph hres =>
    let s1 : ListState P Key := { s with threads := Function.update s.threads p (.exReadLast e) }
    right
    obtain ⟨del, act, he⟩ := hinv.endInv e
    have hnxt_ins := (he.exReserve_var p nxt hph).2
    obtain ⟨hnxt1, hnxt2⟩ := hinv.inserted_bounds e nxt hnxt_ins
    obtain ⟨k, hkey⟩ := hinv.alloc_key nxt hnxt1 hnxt2
    let it : PQItem Key := ⟨nxt - 1, k⟩
    have hres_it : (projListState s hinv).reserved it.id = true := by
      dsimp only [projListState, it]
      have hadd : nxt - 1 + 1 = nxt := by omega
      simp [hadd, hnxt2, hres]
    refine ⟨.exTASFail p e it, ?_⟩
    have hgs := GenericStep.exTASFail (withDelete := false) (dualConsumer := true)
      (projListState s hinv) p e it (by simp [projListState, hph, projPhase, hkey, it]) hres_it
    have heq : projListState s1 hinv' =
        { projListState s hinv with
          threads := Function.update (projListState s hinv).threads p (.exLoop e) } := by
      unfold projListState
      congr 1
      · funext d
        exact activeItems_eq_of_same_act hinv hinv' rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
      · funext q; by_cases hqp : q = p
        · subst hqp; simp [s1, Function.update_self, projPhase]
        · simp [s1, Function.update_of_ne hqp]
    exact heq ▸ hgs
  | updateHead e hno_ex =>
    let s1 : ListState P Key := { s with head := Function.update s.head e (s.lastDeleted e) }
    left
    refine projListState_stutter_of_eq (s' := s1) hinv hinv' (fun d => ?_) (fun _ => rfl) rfl
      (fun _ => rfl) rfl rfl
    by_cases hde : d = e
    · subst hde
      obtain ⟨del, act, he⟩ := hinv.endInv d
      obtain ⟨del', act', he'⟩ := hinv'.endInv d
      have hno_post : ∀ q nxt, s.threads q ≠ .exWriteLast d nxt := fun q nxt hq =>
        hno_ex q (by rw [hq]; rfl)
      have hld_eq := he.lastDel_normal hno_post
      have hch_drop : IsListChain s1 d ([del.getLast he.del_ne] ++ act) :=
        isListChain_drop_prefix he.del_ne he.chain
          (by simp [s1, Function.update_self, hld_eq]) (fun _ => rfl)
      have hdel_eq_drop : ∀ u ∈ [del.getLast he.del_ne] ++ act,
          u ∈ s1.logDeleted d ↔ u ∈ [del.getLast he.del_ne] := fun u hu => by
        rcases List.mem_append.mp hu with hd | ha
        · simp only [List.mem_singleton] at hd; subst hd
          simp [s1, (he.del_eq _ (List.mem_append_left _ (List.getLast_mem he.del_ne))).mpr
            (List.getLast_mem he.del_ne)]
        · exact ⟨fun hld => absurd rfl ((List.nodup_append.mp he.chain.2.1).2.2 u
            ((he.del_eq u (List.mem_append_right _ ha)).mp hld) u ha),
            fun hm => by
              simp only [List.mem_singleton] at hm; subst hm
              exact absurd rfl ((List.nodup_append.mp he.chain.2.1).2.2
                _ (List.getLast_mem he.del_ne) _ ha)⟩
      obtain ⟨hdel_eq, hact_eq⟩ := del_act_eq_of_chain_eq (he'.chain.unique hch_drop)
        he'.chain.2.1 hch_drop.2.1 he'.del_eq hdel_eq_drop
      subst hdel_eq; subst hact_eq
      ext it; rw [mem_activeItems_iff hinv' he', mem_activeItems_iff hinv he]
    · exact activeItems_eq_of_same_act hinv hinv' (Function.update_of_ne hde ..) rfl
        (fun _ _ => rfl) (fun _ _ => rfl)
  | ret p op resp hph =>
    let s1 : ListState P Key :=
      { s with
        threads := Function.update s.threads p .idle
        completed := Function.update s.completed p (s.completed p + 1)
        history := s.history ++ [.resp p () resp] }
    right; refine ⟨.ret p resp, ?_⟩
    have hgs := GenericStep.ret (withDelete := false) (dualConsumer := true)
      (projListState s hinv) p op resp (by simp [projListState, hph, projPhase])
    have heq : projListState s1 hinv' =
        { projListState s hinv with
          threads := Function.update (projListState s hinv).threads p .idle
          completed := Function.update (projListState s hinv).completed p
            ((projListState s hinv).completed p + 1)
          history := (projListState s hinv).history ++ [.resp p () resp] } := by
      unfold projListState
      congr 1
      · funext d
        exact activeItems_eq_of_same_act hinv hinv' rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
      · funext q; by_cases hqp : q = p
        · subst hqp; simp [s1, Function.update_self, projPhase]
        · simp [s1, Function.update_of_ne hqp]
    exact heq ▸ hgs

/-! ### 2. Linearizability of Dual-Consumer and Multi-Consumer Algorithm 3 (Theorem 2) -/

/-- Project any `ListExec P Key` with distinct inserted keys to a valid `GenericExec P Key false
true` with the exact same final projected state and history (`main.tex:1171–1190`). -/
private noncomputable def projectListToGeneric {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    (exec : ListExec P Key) (hdist : DistinctInsertedKeys exec) :
    { g : GenericExec P Key false true //
        g.finalState = projListState exec.finalState
          (listStateInv_at exec hdist ⟨exec.len, Nat.lt_succ_self exec.len⟩) } := by
  have aux : ∀ (n : ℕ) (hn : n ≤ exec.len),
      { g : GenericExec P Key false true //
          g.finalState = projListState (exec.states ⟨n, Nat.lt_succ_of_le hn⟩)
            (listStateInv_at exec hdist ⟨n, Nat.lt_succ_of_le hn⟩) } := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨{
        len := 0
        states := fun _ => genericInit P Key
        actions := fun i => Fin.elim0 i
        init_eq := rfl
        valid := fun i => Fin.elim0 i }, ?_⟩
      change genericInit P Key = projListState (exec.states ⟨0, _⟩) _
      have hinv0 : ListStateInv (listInit P Key) :=
        exec.init_eq ▸ listStateInv_at exec hdist ⟨0, Nat.zero_lt_succ exec.len⟩
      exact (projListState_init hinv0).symm.trans
        (projListState_eq_of_eq exec.init_eq.symm hinv0 _)
    | succ k ih =>
      intro hk
      have hk_lt : k < exec.len := Nat.lt_of_succ_le hk
      obtain ⟨g, hg⟩ := ih (Nat.le_of_lt hk_lt)
      have hinv_k := listStateInv_at exec hdist ⟨k, Nat.lt_succ_of_lt hk_lt⟩
      have hinv_k1 := listStateInv_at exec hdist ⟨k + 1, Nat.lt_succ_of_le hk⟩
      have hsim := listStep_simulates (exec.valid ⟨k, hk_lt⟩) hinv_k hinv_k1
      by_cases hstut :
          projListState (exec.states ⟨k + 1, Nat.lt_succ_of_le hk⟩) hinv_k1 =
          projListState (exec.states ⟨k, Nat.lt_succ_of_lt hk_lt⟩) hinv_k
      · exact ⟨g, hg.trans hstut.symm⟩
      · have hex : ∃ ga, GenericStep false true
            (projListState (exec.states ⟨k, Nat.lt_succ_of_lt hk_lt⟩) hinv_k) ga
            (projListState (exec.states ⟨k + 1, Nat.lt_succ_of_le hk⟩) hinv_k1) :=
          hsim.resolve_left hstut
        let ga := Classical.choose hex
        have hga := Classical.choose_spec hex
        let s_next := projListState (exec.states ⟨k + 1, Nat.lt_succ_of_le hk⟩) hinv_k1
        refine ⟨{
          len := g.len + 1
          states := fun i => if h : i.1 < g.len + 1 then g.states ⟨i.1, h⟩ else s_next
          actions := fun i => if h : i.1 < g.len then g.actions ⟨i.1, h⟩ else ga
          init_eq := by simp only [Nat.zero_lt_succ, ↓reduceDIte]; exact g.init_eq
          valid := fun i => by
            by_cases hi : i.1 < g.len
            · have hi1 : i.1 + 1 < g.len + 1 := Nat.succ_lt_succ hi
              have hi0 : i.1 < g.len + 1 := Nat.lt_succ_of_lt hi
              simp only [hi, hi0, hi1, ↓reduceDIte]
              exact g.valid ⟨i.1, hi⟩
            · have heq : i.1 = g.len := by omega
              have hi0 : i.1 < g.len + 1 := by omega
              have hi1 : ¬ i.1 + 1 < g.len + 1 := by omega
              simp only [hi, hi0, hi1, ↓reduceDIte]
              have hg_eq : g.states ⟨i.1, hi0⟩ =
                  projListState (exec.states ⟨k, Nat.lt_succ_of_lt hk_lt⟩) hinv_k := by
                have : (⟨i.1, hi0⟩ : Fin (g.len + 1)) = ⟨g.len, Nat.lt_succ_self g.len⟩ :=
                  Fin.ext heq
                rw [this]; exact hg
              rw [hg_eq]; exact hga }, ?_⟩
        rw [GenericExec.finalState_eq_states_last]; simp only [lt_irrefl, ↓reduceDIte, s_next]
  exact aux exec.len (le_refl exec.len)

/-- **Dual-Consumer Linearizability of Algorithm 3 (`main.tex:1171–1190`)**: every finite execution
of the dual-consumer core of Algorithm 3 (`list-code`) with distinct inserted keys is linearizable
with respect to the sequential DEPQ specification `depqSeqSpec`. -/
theorem listDEPQ_dual_isLinearizable {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    (exec : ListExec P Key) (hdist : DistinctInsertedKeys exec) :
    IsLinearizable (fun _ : Unit => depqSeqSpec (P := P) Key) exec.finalState.history := by
  obtain ⟨g, hg⟩ := projectListToGeneric exec hdist
  have hhist : g.finalState.history = exec.finalState.history := by rw [hg]; rfl
  rw [← hhist]
  exact genericDEPQ_isLinearizable g

private def listInnerActionOf {P Key : Type u} [DecidableEq P] [LinearOrder Key] :
    CombiningAction P Key (listDualSystem P Key).Act → Option (ListAction P Key)
  | .innerInvokeInsert p k => some (.invoke p (.insert k))
  | .innerRetInsert p r => some (.ret p r)
  | .beginCombineExtract _ q e => some (.invoke q (.extract e))
  | .finishCombineExtract _ q _ r => some (.ret q r)
  | .innerInternal a => some a
  | _ => none

private theorem listStep_invoke_hist {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {s s' : ListState P Key} {p : P} {op : DEPQOp Key}
    (h : ListStep s (.invoke p op) s') :
    s'.history = s.history ++ [.inv p () op] := by
  cases h <;> rfl

private theorem listStep_ret_hist {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {s s' : ListState P Key} {p : P} {r : DEPQResp Key}
    (h : ListStep s (.ret p r) s') :
    s'.history = s.history ++ [.resp p () r] := by
  cases h; rfl

private theorem listStep_internal_hist {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {s s' : ListState P Key} {a : ListAction P Key}
    (h1 : ∀ p op, a ≠ .invoke p op) (h2 : ∀ p r, a ≠ .ret p r)
    (h : ListStep s a s') : s'.history = s.history := by
  cases h with
  | invokeInsert p k _ => exact absurd rfl (h1 p (.insert k))
  | invokeExtract p e _ _ => exact absurd rfl (h1 p (.extract e))
  | ret p _ r _ => exact absurd rfl (h2 p r)
  | insAlloc _ _ _ | insInitPred _ _ _ _ _ | insRead1 _ _ _ _ _ _
  | insAdvance _ _ _ _ _ _ _ _ _ | insExitWhile _ _ _ _ _ _ _ _ | insNewSucc _ _ _ _ _ _ _
  | insCASSucc _ _ _ _ _ _ _ _ | insCASFail _ _ _ _ _ _ _ _ | exReadLast _ _ _
  | exReadNextEmpty _ _ _ _ _ | exReadNextSome _ _ _ _ _ _ | exMark _ _ _ _ _ _
  | exWriteLast _ _ _ _ | exReserveSucc _ _ _ _ _ _ _ | exReserveFail _ _ _ _ _
  | updateHead _ _ => rfl

private theorem combining_list_inner_step {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {s s' : CombiningState P Key (listDualSystem P Key).State}
    {a : CombiningAction P Key (listDualSystem P Key).Act}
    (h : CombiningStep (listDualSystem P Key) s a s') :
    (match listInnerActionOf a with
     | none => s'.inner = s.inner
     | some la => ListStep s.inner la s'.inner) ∧
    (s.inner.history = s.innerHist → s'.inner.history = s'.innerHist) := by
  cases h with
  | extInvokeInsert _ _ _ | extRetInsert _ _ _ | extInvokeExtract _ _ _
  | acquireCombiner _ _ _ _ _ | releaseCombiner _ _ _ | extRetExtract _ _ _ _ =>
    exact ⟨rfl, id⟩
  | innerInvokeInsert p k _ _ hstep =>
    exact ⟨hstep, fun heq => (listStep_invoke_hist hstep).trans (by rw [heq])⟩
  | innerRetInsert p k r _ _ hstep =>
    exact ⟨hstep, fun heq => (listStep_ret_hist hstep).trans (by rw [heq])⟩
  | beginCombineExtract c q e _ _ _ _ _ hstep =>
    exact ⟨hstep, fun heq => (listStep_invoke_hist hstep).trans (by rw [heq])⟩
  | finishCombineExtract c q e r _ _ _ hstep =>
    exact ⟨hstep, fun heq => (listStep_ret_hist hstep).trans (by rw [heq])⟩
  | innerInternal la _ hstep =>
    obtain ⟨h1, h2, hl⟩ := hstep
    exact ⟨hl, fun heq => (listStep_internal_hist h1 h2 hl).trans heq⟩

private theorem combining_list_hist_eq {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    (exec : CombiningExec (listDualSystem P Key)) (t : Fin (exec.len + 1)) :
    (exec.states t).inner.history = (exec.states t).innerHist := by
  rcases t with ⟨n, hn⟩
  induction n with
  | zero => rw [exec.init_eq]; rfl
  | succ k ih =>
    have hk : k < exec.len := Nat.lt_of_succ_lt_succ hn
    exact (combining_list_inner_step (exec.valid ⟨k, hk⟩)).2 (ih (Nat.lt_succ_of_lt hk))

/-- Project any `CombiningExec (listDualSystem P Key)` to a `ListExec P Key` together with a
step embedding `f : Fin l.len → Fin exec.len` mapping projected actions back to `exec`. -/
private theorem projectListExec {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    (exec : CombiningExec (listDualSystem P Key)) :
    ∃ (l : ListExec P Key) (f : Fin l.len → Fin exec.len),
      l.finalState = exec.finalState.inner ∧ Function.Injective f ∧
      ∀ i, listInnerActionOf (exec.actions (f i)) = some (l.actions i) := by
  have aux : ∀ (n : ℕ) (hn : n ≤ exec.len),
      ∃ (l : ListExec P Key) (f : Fin l.len → Fin exec.len),
        l.finalState = (exec.states ⟨n, Nat.lt_succ_of_le hn⟩).inner ∧
        Function.Injective f ∧ (∀ i, (f i).1 < n) ∧
        ∀ i, listInnerActionOf (exec.actions (f i)) = some (l.actions i) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨{
        len := 0
        states := fun _ => listInit P Key
        actions := fun i => Fin.elim0 i
        init_eq := rfl
        valid := fun i => Fin.elim0 i }, fun i => Fin.elim0 i, ?_,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      change listInit P Key = (exec.states ⟨0, _⟩).inner
      rw [exec.init_eq]; rfl
    | succ k ih =>
      intro hk
      have hk_lt : k < exec.len := Nat.lt_of_succ_le hk
      obtain ⟨l, f, hl, hfinj, hflt, hfact⟩ := ih (Nat.le_of_lt hk_lt)
      have hst := (combining_list_inner_step (exec.valid ⟨k, hk_lt⟩)).1
      cases ha : listInnerActionOf (exec.actions ⟨k, hk_lt⟩) with
      | none =>
        rw [ha] at hst
        exact ⟨l, f, hl.trans hst.symm, hfinj, fun i => Nat.lt_succ_of_lt (hflt i), hfact⟩
      | some la =>
        rw [ha] at hst
        let s_next := (exec.states ⟨k + 1, Nat.lt_succ_of_le hk⟩).inner
        let l' : ListExec P Key := {
          len := l.len + 1
          states := fun i => if h : i.1 < l.len + 1 then l.states ⟨i.1, h⟩ else s_next
          actions := fun i => if h : i.1 < l.len then l.actions ⟨i.1, h⟩ else la
          init_eq := by simp only [Nat.zero_lt_succ, ↓reduceDIte]; exact l.init_eq
          valid := fun i => by
            by_cases hi : i.1 < l.len
            · have hi1 : i.1 + 1 < l.len + 1 := Nat.succ_lt_succ hi
              have hi0 : i.1 < l.len + 1 := Nat.lt_succ_of_lt hi
              simp only [hi, hi0, hi1, ↓reduceDIte]
              exact l.valid ⟨i.1, hi⟩
            · have heq : i.1 = l.len := by omega
              have hi0 : i.1 < l.len + 1 := by omega
              have hi1 : ¬ i.1 + 1 < l.len + 1 := by omega
              simp only [hi, hi0, hi1, ↓reduceDIte]
              have hl_eq : l.states ⟨i.1, hi0⟩ =
                  (exec.states ⟨k, Nat.lt_succ_of_lt hk_lt⟩).inner := by
                have : (⟨i.1, hi0⟩ : Fin (l.len + 1)) = ⟨l.len, Nat.lt_succ_self l.len⟩ :=
                  Fin.ext heq
                rw [this]; exact hl
              rw [hl_eq]; exact hst }
        let f' : Fin l'.len → Fin exec.len := fun i =>
          if h : i.1 < l.len then f ⟨i.1, h⟩ else ⟨k, hk_lt⟩
        refine ⟨l', f', by rw [ListExec.finalState_eq_states_last]; simp only [l', lt_irrefl,
          ↓reduceDIte, s_next]; rfl,
          ?_, ?_, ?_⟩
        · intro i j hij
          by_cases hi : i.1 < l.len <;> by_cases hj : j.1 < l.len
          · simp only [f', hi, hj, ↓reduceDIte] at hij
            exact Fin.ext (congrArg (Fin.val : Fin l.len → ℕ) (hfinj hij))
          · simp only [f', hi, hj, ↓reduceDIte] at hij
            have hlt_k := hflt ⟨i.1, hi⟩
            rw [hij] at hlt_k; exact absurd hlt_k (Nat.lt_irrefl _)
          · simp only [f', hi, hj, ↓reduceDIte] at hij
            have hlt_k := hflt ⟨j.1, hj⟩
            rw [← hij] at hlt_k; exact absurd hlt_k (Nat.lt_irrefl _)
          · have hi' : i.1 < l.len + 1 := i.2
            have hj' : j.1 < l.len + 1 := j.2
            exact Fin.ext (by omega)
        · intro i
          by_cases hi : i.1 < l.len
          · simp only [f', hi, ↓reduceDIte]; exact Nat.lt_succ_of_lt (hflt ⟨i.1, hi⟩)
          · simp only [f', hi, ↓reduceDIte]; exact Nat.lt_succ_self k
        · intro i
          by_cases hi : i.1 < l.len
          · simp only [f', l', hi, ↓reduceDIte]; exact hfact ⟨i.1, hi⟩
          · simp only [f', l', hi, ↓reduceDIte]; exact ha
  obtain ⟨l, f, hl, hfinj, _, hfact⟩ := aux exec.len (le_refl exec.len)
  exact ⟨l, f, hl, hfinj, hfact⟩

/-- **Theorem 2 (`main.tex:1192–1194`)**: Algorithm 3 (`list-code`) combined with the Section 4
two-combiner CC-Synch wrapper (`CombiningExec (listDualSystem P Key)`) is a linearizable
multi-consumer DEPQ (under the paper's standing distinct-keys hypothesis `CombinedDistinctKeys`). -/
theorem listDEPQ_isLinearizable {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    (exec : CombiningExec (listDualSystem P Key)) (hdist : CombinedDistinctKeys exec) :
    IsLinearizable (fun _ : Unit => depqSeqSpec (P := P) Key) exec.finalState.extHist := by
  obtain ⟨l, f, hl, hfinj, hfact⟩ := projectListExec exec
  have hdist_l : DistinctInsertedKeys l := by
    intro t₁ t₂ p₁ p₂ k₁ k₂ id₁ id₂ h₁ h₂ hkeq
    have hact1 : exec.actions (f t₁) = .innerInternal (.insAlloc p₁ k₁ id₁) := by
      have h := hfact t₁; rw [h₁] at h
      cases hfa : exec.actions (f t₁) with
      | innerInternal a =>
        rw [hfa] at h; exact congrArg CombiningAction.innerInternal (Option.some.inj h)
      | _ => rw [hfa] at h; simp [listInnerActionOf] at h
    have hact2 : exec.actions (f t₂) = .innerInternal (.insAlloc p₂ k₂ id₂) := by
      have h := hfact t₂; rw [h₂] at h
      cases hfa : exec.actions (f t₂) with
      | innerInternal a =>
        rw [hfa] at h; exact congrArg CombiningAction.innerInternal (Option.some.inj h)
      | _ => rw [hfa] at h; simp [listInnerActionOf] at h
    exact hfinj (hdist (f t₁) (f t₂) p₁ p₂ k₁ k₂ id₁ id₂ hact1 hact2 hkeq)
  have hlin_in :
      IsLinearizable (fun _ : Unit => depqSeqSpec (P := P) Key) exec.finalState.innerHist := by
    have hhist : l.finalState.history = exec.finalState.innerHist := by
      rw [hl]; exact combining_list_hist_eq exec ⟨exec.len, Nat.lt_succ_self exec.len⟩
    rw [← hhist]
    exact listDEPQ_dual_isLinearizable l hdist_l
  exact exec.combining_preserves_linearizability hlin_in

end Papers.arxiv_2508_13399
