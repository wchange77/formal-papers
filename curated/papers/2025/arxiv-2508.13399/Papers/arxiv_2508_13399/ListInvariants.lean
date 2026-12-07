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

public import Papers.arxiv_2508_13399.ListInvariantsDefs

/-!
# Section 5: Structural Invariants & Lemmas for the List-Based DEPQ (`arXiv:2508.13399`)

This module proves step preservation of `ListStateInv` for Algorithm 3 (`list-code`,
`main.tex:994–1147`) and exports all four structural results of Section 5.2:

1. **Invariant 1 (`invariant_head_deleted`, `main.tex:1008–1017`)**:
   `Head[e]` and `LastDeleted[e]` always point to logically deleted nodes.
2. **Invariant 2 (`invariant_big_inv`, `main.tex:1067–1136`)**:
   all five claims characterizing the finite linked list `L_e = del ++ act`, its logically deleted
   prefix `del`, its strictly sorted active suffix `act`, the position of `LastDeleted[e]`, and
   membership of `SL-Extract`'s local `last` pointer in `del`.
3. **Lemma 3 (`lemma_unmarked_reachable`, `main.tex:1138–1146`)**:
   any node inserted into `L_e` that is no longer reachable from `Head[e]` has a marked `next[e]`
   field.
4. **Lemma 2 (`lemma_pred_curr`, `main.tex:1022–1051`)**:
   all four claims for `(pr, cr)` when `SL-Insert`'s `while` loop exits, evaluated at the last
   preceding execution of `L:readcurr1` or `L:readcurr2` (including item 4: `cr->next[e]` is
   unmarked, proved without circularity from Invariant 2 and Lemma 3).

## Main results

* `Papers.arxiv_2508_13399.listStateInv_at`: `ListStateInv` holds at every configuration of a
  `ListExec` with distinct inserted keys.
* `Papers.arxiv_2508_13399.invariant_head_deleted`: Invariant 1.
* `Papers.arxiv_2508_13399.invariant_big_inv`: Invariant 2.
* `Papers.arxiv_2508_13399.lemma_unmarked_reachable`: Lemma 3.
* `Papers.arxiv_2508_13399.lemma_pred_curr`: Lemma 2.
-/

public section

namespace Papers.arxiv_2508_13399

universe u

/-! ### 1. Initial State & Single-Step Preservation of `ListStateInv` -/

private theorem listStateInv_init {P Key : Type u} [LinearOrder Key] :
    ListStateInv (listInit P Key) where
  nextId_pos := le_refl 1
  dummy_key := rfl
  alloc_key u h1 h2 := by rw [listInit_nextId] at h2; omega
  distinct_keys u _ _ _ h1 h2 := by rw [listInit_nextId] at h2; omega
  inserted_bounds _ u hu := by simp at hu
  max_sub_min u hu := by simp at hu
  logDel_subset _ u hu := by
    simp only [listInit_logDeleted, Finset.mem_singleton] at hu; exact Or.inl hu
  zero_logDel _ := by simp
  edge_target_inserted _ _ _ _ h := by simp at h
  marked_target_logDel _ _ _ h := by simp at h
  dual_ex _ _ _ h := by simp at h
  endInv e := ⟨[0], [], {
    del_ne := List.cons_ne_nil _ _
    chain := ⟨List.cons_ne_nil _ _, List.nodup_singleton 0, rfl,
      fun i hi => by simp at hi,
      fun w hw => by simp only [List.append_nil, List.getLast?_singleton,
        Option.some.injEq] at hw; subst hw; rfl⟩
    chain_nodes := fun u hu => by
      simp only [List.append_nil, List.mem_singleton] at hu; exact Or.inl hu
    del_eq := fun u hu => by simp at hu ⊢
    act_sorted := List.Pairwise.nil
    act_real := fun _ h => nomatch h
    del_internal_marked := fun i hi => by simp at hi
    del_last_unmarked := rfl
    act_unmarked := fun _ h => nomatch h
    unreached_marked := fun u hu hnot => by
      simp only [listInit_inserted, Finset.notMem_empty, or_false] at hu
      simp only [List.append_nil, List.mem_singleton] at hnot
      exact absurd hu hnot
    lastDel_postMark := fun _ _ h => by simp at h
    lastDel_normal := fun _ => rfl
    exReadNext_var := fun _ _ h => by simp at h
    exMark_var := fun _ _ h => by simp at h
    exReserve_var := fun _ _ h => by simp at h }⟩
  owner_inj _ _ _ h := by simp at h
  ins_phase _ := trivial

/-- Single-step preservation of `ListStateInv` given key freshness at `insAlloc`. -/
private theorem listStateInv_step {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {s s' : ListState P Key} {a : ListAction P Key} (hstep : ListStep s a s')
    (hinv : ListStateInv s)
    (hfresh : ∀ p k nid, a = .insAlloc p k nid →
      ∀ u, 1 ≤ u → u < s.nextId → (s.nodes u).key ≠ some k) :
    ListStateInv s' := by
  cases hstep with
  | invokeInsert p k hph =>
    exact listStateInv_update_thread hinv p (.insAlloc k) rfl rfl rfl rfl rfl rfl rfl
      (dual_ex_update_nonex hinv.dual_ex p _ fun _ h => h)
      (fun _ h => nomatch h) trivial
      (fun _ _ h => nomatch h) (fun _ _ h => by rw [hph] at h; nomatch h)
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
  | invokeExtract p e hph hdc =>
    refine listStateInv_update_thread hinv p (.exReadLast e) rfl rfl rfl rfl rfl rfl rfl ?_
      (fun _ h => nomatch h) trivial
      (fun _ _ h => nomatch h) (fun _ _ h => by rw [hph] at h; nomatch h)
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
    intro d q₁ q₂ h1 h2
    by_cases hd : d = e
    · subst hd
      by_cases h1p : q₁ = p
      · subst h1p
        by_cases h2p : q₂ = q₁
        · exact h2p.symm
        · simp only [Function.update_of_ne h2p] at h2; exact absurd h2 (hdc q₂)
      · simp only [Function.update_of_ne h1p] at h1; exact absurd h1 (hdc q₁)
    · have h1p : q₁ ≠ p := fun h => by
        subst h; simp [Function.update_self, Ne.symm hd] at h1
      have h2p : q₂ ≠ p := fun h => by
        subst h; simp [Function.update_self, Ne.symm hd] at h2
      simp only [Function.update_of_ne h1p] at h1; simp only [Function.update_of_ne h2p] at h2
      exact hinv.dual_ex d q₁ q₂ h1 h2
  | insAlloc p k hph =>
    have hfk := hfresh p k s.nextId rfl
    have hne0 : (0 : ℕ) ≠ s.nextId := by have := hinv.nextId_pos; omega
    let nodes' := Function.update s.nodes s.nextId (newListNode k)
    have hnode_old : ∀ u, u < s.nextId → nodes' u = s.nodes u := fun u hu =>
      Function.update_of_ne (Nat.ne_of_lt hu) ..
    have hnode_ins : ∀ e u, (u = 0 ∨ u ∈ s.inserted e) → nodes' u = s.nodes u := fun e u hu =>
      hu.elim (fun h0 => h0 ▸ Function.update_of_ne hne0 ..)
        (fun hi => hnode_old u (hinv.inserted_bounds e u hi).2)
    refine {
      nextId_pos := by dsimp only; have := hinv.nextId_pos; omega
      dummy_key := by
        change (nodes' 0).key = none; rw [hnode_old 0 hinv.nextId_pos]; exact hinv.dummy_key
      alloc_key := fun u h1 h2 => by
        dsimp only at h2
        change ∃ k', (nodes' u).key = some k'
        by_cases hu : u = s.nextId
        · subst hu; exact ⟨k, by simp [nodes']⟩
        · rw [hnode_old u (by omega)]; exact hinv.alloc_key u h1 (by omega)
      distinct_keys := fun u v ku kv hu1 hu2 hv1 hv2 hku hkv heq => by
        dsimp only at hu2 hv2
        subst heq
        change (nodes' u).key = some ku at hku
        change (nodes' v).key = some ku at hkv
        by_cases hu : u = s.nextId
        · subst hu; simp only [nodes', Function.update_self, newListNode_key,
          Option.some.injEq] at hku
          subst hku
          by_cases hv : v = s.nextId
          · exact hv.symm
          · rw [hnode_old v (by omega)] at hkv; exact absurd hkv (hfk v hv1 (by omega))
        · by_cases hv : v = s.nextId
          · subst hv
            simp only [nodes', Function.update_self, newListNode_key, Option.some.injEq] at hkv
            subst hkv; rw [hnode_old u (by omega)] at hku; exact absurd hku (hfk u hu1 (by omega))
          · rw [hnode_old u (by omega)] at hku; rw [hnode_old v (by omega)] at hkv
            exact hinv.distinct_keys u v ku ku hu1 (by omega) hv1 (by omega) hku hkv rfl
      inserted_bounds := fun e u hu =>
        ⟨(hinv.inserted_bounds e u hu).1, Nat.lt_succ_of_lt (hinv.inserted_bounds e u hu).2⟩
      max_sub_min := hinv.max_sub_min
      logDel_subset := hinv.logDel_subset
      zero_logDel := hinv.zero_logDel
      edge_target_inserted := fun e u cid hu h => by
        change ((nodes' u).next e).1 = some cid at h
        rw [hnode_ins e u hu] at h; exact hinv.edge_target_inserted e u cid hu h
      marked_target_logDel := fun e u hu h => by
        change ((nodes' u).next e).2 = true at h
        rw [hnode_ins e u hu] at h
        obtain ⟨cid, h1, h2⟩ := hinv.marked_target_logDel e u hu h
        exact ⟨cid, by change ((nodes' u).next e).1 = some cid; rw [hnode_ins e u hu]; exact h1, h2⟩
      dual_ex := dual_ex_update_nonex hinv.dual_ex p _ fun _ h => h
      endInv := fun e => by
        obtain ⟨del, act, he⟩ := hinv.endInv e
        exact ⟨del, act, endListInvWith_frame he
          (fun u hu => by
            change (nodes' u).key = _ ∧ (nodes' u).next e = _
            rw [hnode_ins e u hu]; exact ⟨rfl, rfl⟩)
          rfl rfl rfl rfl
          (fun q nxt hq => by
            have hqp : q ≠ p := fun h => by subst h; simp [Function.update_self] at hq
            simpa [Function.update_of_ne hqp] using hq)
          (fun hno q nxt hq => by
            have hqp : q ≠ p := fun h => by subst h; rw [hph] at hq; nomatch hq
            exact hno q nxt (by simp [Function.update_of_ne hqp, hq]))
          (fun q l hq => by
            have hqp : q ≠ p := fun h => by subst h; simp [Function.update_self] at hq
            simpa [Function.update_of_ne hqp] using hq)
          (fun q l hq => by
            have hqp : q ≠ p := fun h => by subst h; simp [Function.update_self] at hq
            simpa [Function.update_of_ne hqp] using hq)
          (fun q nxt hq => by
            have hqp : q ≠ p := fun h => by subst h; simp [Function.update_self] at hq
            simpa [Function.update_of_ne hqp] using hq)⟩
      owner_inj := fun q₁ q₂ nid h1 h2 => by
        have hlt_old : ∀ q nid', ownedNode (s.threads q) = some nid' → nid' < s.nextId := by
          intro q nid' hq
          have hpq := hinv.ins_phase q
          cases hth : s.threads q <;> rw [hth] at hq hpq <;> cases hq
          all_goals exact hpq.2.1
        by_cases h1p : q₁ = p
        · subst h1p; simp only [Function.update_self, ownedNode_insInit,
          Option.some.injEq] at h1; subst h1
          by_cases h2p : q₂ = q₁
          · exact h2p.symm
          · simp only [Function.update_of_ne h2p] at h2
            exact absurd (hlt_old q₂ s.nextId h2) (Nat.lt_irrefl _)
        · simp only [Function.update_of_ne h1p] at h1
          by_cases h2p : q₂ = p
          · subst h2p
            simp only [Function.update_self, ownedNode_insInit, Option.some.injEq] at h2; subst h2
            exact absurd (hlt_old q₁ s.nextId h1) (Nat.lt_irrefl _)
          · simp only [Function.update_of_ne h2p] at h2; exact hinv.owner_inj q₁ q₂ nid h1 h2
      ins_phase := fun q => by
        by_cases hqp : q = p
        · subst hqp; simp only [Function.update_self]
          exact insPhaseInv_insInit_mk hinv.nextId_pos (Nat.lt_succ_self _) (by simp)
            (fun hi => Nat.lt_irrefl _ (hinv.inserted_bounds .min s.nextId hi).2)
              (fun h => nomatch h)
        · simp only [Function.update_of_ne hqp]
          refine insPhaseInv_mono (hinv.ins_phase q) (Nat.le_succ _)
            (fun u hu => by change (nodes' u).key = _; rw [hnode_old u hu])
            (fun _ _ => id) (fun _ _ _ => id) (fun _ _ => id)
            (fun e nid' _ _ _ hcas_q => by
              have hq_inv := hinv.ins_phase q; rw [hcas_q] at hq_inv
              change (nodes' nid').next e = _; rw [hnode_old nid' hq_inv.2.1])
            hinv.inserted_bounds hinv.nextId_pos }
  | insInitPred p e nid k hph =>
    have hp_inv := hinv.ins_phase p; rw [hph] at hp_inv
    obtain ⟨del, act, he⟩ := hinv.endInv e
    have hhd_mem : s.head e ∈ del := by
      have hhd := he.chain.2.2.1; rw [List.head?_append_of_ne_nil _ he.del_ne] at hhd
      exact List.mem_of_head? hhd
    have hvp_hd : ValidPred s e k (s.head e) :=
      ⟨he.chain_nodes _ (List.mem_append_left _ hhd_mem),
        Or.inl ((he.del_eq _ (List.mem_append_left _ hhd_mem)).mpr hhd_mem)⟩
    exact listStateInv_update_thread hinv p (.insRead1 e nid k (s.head e))
      rfl rfl rfl rfl rfl rfl rfl
      (dual_ex_update_nonex hinv.dual_ex p _ fun _ h => h)
      (fun _ h => by simp at h; simp [hph, h])
      ⟨hp_inv.1, hp_inv.2.1, hp_inv.2.2.1, hp_inv.2.2.2.1, hp_inv.2.2.2.2, hvp_hd⟩
      (fun _ _ h => nomatch h) (fun _ _ h => by rw [hph] at h; nomatch h)
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
  | insRead1 p e nid k pred hph =>
    have hp_inv := hinv.ins_phase p; rw [hph] at hp_inv
    obtain ⟨h1, h2, h3, h4, h5, hvp⟩ := hp_inv
    refine listStateInv_update_thread hinv p
      (.insWhile e nid k pred ((s.nodes pred).next e).1 ((s.nodes pred).next e).2)
      rfl rfl rfl rfl rfl rfl rfl
      (dual_ex_update_nonex hinv.dual_ex p _ fun _ h => h)
      (fun _ h => by simp at h; simp [hph, h])
      ⟨h1, h2, h3, h4, h5, hvp, fun hmk => ?_, fun cid hcid =>
        hinv.edge_target_inserted e pred cid hvp.1 hcid⟩
      (fun _ _ h => nomatch h) (fun _ _ h => by rw [hph] at h; nomatch h)
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
    obtain ⟨cid, hptr, hld⟩ := hinv.marked_target_logDel e pred hvp.1 hmk
    exact ⟨cid, hptr, hld, hinv.edge_target_inserted e pred cid hvp.1 hptr⟩
  | insAdvance p e nid k pred cid marked hph hcond =>
    have hp_inv := hinv.ins_phase p; rw [hph] at hp_inv
    obtain ⟨h1, h2, h3, h4, h5, _, hmk_imp, hcid_ins⟩ := hp_inv
    have hcid_in : cid ∈ s.inserted e := hcid_ins cid rfl
    have hvp_cid : ValidPred s e k cid := by
      refine ⟨Or.inr hcid_in, ?_⟩
      rcases hcond with hbef | hmk
      · right
        obtain ⟨hb1, hb2⟩ := hinv.inserted_bounds e cid hcid_in
        obtain ⟨ck, hck⟩ := hinv.alloc_key cid hb1 hb2
        rw [beforeCurr_some_some hck] at hbef
        exact ⟨ck, hck, hbef⟩
      · obtain ⟨cid', hEq, hld, _⟩ := hmk_imp hmk
        injection hEq with hce; subst hce; exact Or.inl hld
    refine listStateInv_update_thread hinv p
      (.insWhile e nid k cid ((s.nodes cid).next e).1 ((s.nodes cid).next e).2)
      rfl rfl rfl rfl rfl rfl rfl
      (dual_ex_update_nonex hinv.dual_ex p _ fun _ h => h)
      (fun _ h => by simp at h; simp [hph, h])
      ⟨h1, h2, h3, h4, h5, hvp_cid, fun hmk => ?_, fun cid' hcid' =>
        hinv.edge_target_inserted e cid cid' (Or.inr hcid_in) hcid'⟩
      (fun _ _ h => nomatch h) (fun _ _ h => by rw [hph] at h; nomatch h)
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
    obtain ⟨cid', hptr, hld⟩ := hinv.marked_target_logDel e cid (Or.inr hcid_in) hmk
    exact ⟨cid', hptr, hld, hinv.edge_target_inserted e cid cid' (Or.inr hcid_in) hptr⟩
  | insExitWhile p e nid k pred curr hph hcond =>
    have hp_inv := hinv.ins_phase p; rw [hph] at hp_inv
    obtain ⟨h1, h2, h3, h4, h5, hvp, _, hcid_ins⟩ := hp_inv
    have hafter : afterCurr s.nodes k curr e := by
      cases curr with
      | none => trivial
      | some cid =>
        have hci := hcid_ins cid rfl
        obtain ⟨hb1, hb2⟩ := hinv.inserted_bounds e cid hci
        obtain ⟨ck, hck⟩ := hinv.alloc_key cid hb1 hb2
        have hne_cn : cid ≠ nid := fun heq => h4 (heq ▸ hci)
        have hne_k : ck ≠ k := fun heq =>
          hne_cn (hinv.distinct_keys cid nid ck k hb1 hb2 h1 h2 hck h3 heq)
        refine ⟨ck, hck, ?_⟩
        exact before_of_false_of_ne (by rwa [beforeCurr_some_some hck] at hcond) hne_k
    exact listStateInv_update_thread hinv p (.insNewSucc e nid k pred curr)
      rfl rfl rfl rfl rfl rfl rfl
      (dual_ex_update_nonex hinv.dual_ex p _ fun _ h => h)
      (fun _ h => by simp at h; simp [hph, h])
      ⟨h1, h2, h3, h4, h5, hvp, hafter, hcid_ins⟩
      (fun _ _ h => nomatch h) (fun _ _ h => by rw [hph] at h; nomatch h)
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
  | insNewSucc p e nid k pred curr hph =>
    have hp_inv := hinv.ins_phase p; rw [hph] at hp_inv
    obtain ⟨h1, h2, h3, h4, h5, hvp, hafter, hcid_ins⟩ := hp_inv
    have hkey_same : ∀ u, (updateNodeNext s.nodes nid e (curr, false) u).key = (s.nodes u).key :=
      fun _ => by simp
    have hnext_same : ∀ d u, (u = 0 ∨ u ∈ s.inserted d) →
        (updateNodeNext s.nodes nid e (curr, false) u).next d = (s.nodes u).next d := by
      intro d u hu
      by_cases hde : d = e
      · subst hde
        have hne : u ≠ nid := by rintro rfl; exact hu.elim (fun h0 => by omega) h4
        simp [updateNodeNext_of_ne _ hne]
      · by_cases hu' : u = nid
        · subst hu'; simp [updateNodeNext_next_of_ne_end _ _ _ hde]
        · simp [updateNodeNext_of_ne _ hu']
    let s1 : ListState P Key :=
      { s with
        nodes := updateNodeNext s.nodes nid e (curr, false)
        threads := Function.update s.threads p (.insCAS e nid k pred curr) }
    change ListStateInv s1
    refine {
      nextId_pos := hinv.nextId_pos
      dummy_key := (hkey_same 0).trans hinv.dummy_key
      alloc_key := fun u hu1 hu2 => by rw [hkey_same u]; exact hinv.alloc_key u hu1 hu2
      distinct_keys := fun u v ku kv hu1 hu2 hv1 hv2 hku hkv => by
        rw [hkey_same u] at hku; rw [hkey_same v] at hkv
        exact hinv.distinct_keys u v ku kv hu1 hu2 hv1 hv2 hku hkv
      inserted_bounds := hinv.inserted_bounds
      max_sub_min := hinv.max_sub_min
      logDel_subset := hinv.logDel_subset
      zero_logDel := hinv.zero_logDel
      edge_target_inserted := fun d u cid hu h => by
        rw [hnext_same d u hu] at h; exact hinv.edge_target_inserted d u cid hu h
      marked_target_logDel := fun d u hu h => by
        rw [hnext_same d u hu] at h
        obtain ⟨cid, h1', h2'⟩ := hinv.marked_target_logDel d u hu h
        exact ⟨cid, by rw [hnext_same d u hu]; exact h1', h2'⟩
      dual_ex := dual_ex_update_nonex hinv.dual_ex p _ fun _ h => h
      endInv := fun d => by
        obtain ⟨del, act, hd⟩ := hinv.endInv d
        exact ⟨del, act, endListInvWith_frame hd (fun u hu => ⟨hkey_same u, hnext_same d u hu⟩)
          rfl rfl rfl rfl
          (fun q nxt hq => by
            have hqp : q ≠ p := fun h => by subst h; simp [s1, Function.update_self] at hq
            simpa [s1, Function.update_of_ne hqp] using hq)
          (fun hno q nxt hq => by
            have hqp : q ≠ p := fun h => by subst h; rw [hph] at hq; nomatch hq
            exact hno q nxt (by simp [s1, Function.update_of_ne hqp, hq]))
          (fun q l hq => by
            have hqp : q ≠ p := fun h => by subst h; simp [s1, Function.update_self] at hq
            simpa [s1, Function.update_of_ne hqp] using hq)
          (fun q l hq => by
            have hqp : q ≠ p := fun h => by subst h; simp [s1, Function.update_self] at hq
            simpa [s1, Function.update_of_ne hqp] using hq)
          (fun q nxt hq => by
            have hqp : q ≠ p := fun h => by subst h; simp [s1, Function.update_self] at hq
            simpa [s1, Function.update_of_ne hqp] using hq)⟩
      owner_inj := fun q₁ q₂ nid' h1' h2' => by
        have hsame : ∀ q, ownedNode (s1.threads q) = ownedNode (s.threads q) := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp [s1, Function.update_self, hph]
          · simp [s1, Function.update_of_ne hqp]
        rw [hsame q₁] at h1'; rw [hsame q₂] at h2'; exact hinv.owner_inj q₁ q₂ nid' h1' h2'
      ins_phase := fun q => by
        by_cases hqp : q = p
        · subst hqp; simp only [s1, Function.update_self]
          have h1' : InsPhaseInv s1 (.insNewSucc e nid k pred curr) :=
            insPhaseInv_mono (s₁ := s) (s₂ := s1)
              (by rw [← hph]; exact hinv.ins_phase q) (le_refl _)
              (fun u _ => hkey_same u) (fun _ _ => id) (fun _ _ _ => id) (fun _ _ => id)
              (fun _ _ _ _ _ h => nomatch h) hinv.inserted_bounds hinv.nextId_pos
          exact insPhaseInv_insCAS_of_insNewSucc h1' (by simp)
        · simp only [s1, Function.update_of_ne hqp]
          refine insPhaseInv_mono (hinv.ins_phase q) (le_refl _) (fun u _ => hkey_same u)
            (fun _ _ => id) (fun _ _ _ => id) (fun _ _ => id)
            (fun d nid' _ _ _ hcas_q => ?_) hinv.inserted_bounds hinv.nextId_pos
          have hne_n : nid' ≠ nid := fun heq => hqp (hinv.owner_inj q p nid
            (by rw [hcas_q]; simp [heq]) (by rw [hph]; rfl))
          simp [updateNodeNext_of_ne _ hne_n] }
  | insCASSucc p e nid k pred curr hph hcas =>
    have hp_inv := hinv.ins_phase p; rw [hph] at hp_inv
    obtain ⟨h1, h2, h3, h4, h5, hvp, _, hcid_ins, hnid_next⟩ := hp_inv
    have hkey_same : ∀ u, (updateNodeNext s.nodes pred e (some nid, false) u).key =
        (s.nodes u).key := fun u => by
      simp
    have hins_mono : ∀ d u, u ∈ s.inserted d →
        u ∈ Function.update s.inserted e (insert nid (s.inserted e)) d := fun d u hu => by
      by_cases hde : d = e
      · subst hde; simp [Function.update_self, hu]
      · simp [Function.update_of_ne hde, hu]
    refine {
      nextId_pos := hinv.nextId_pos
      dummy_key := (hkey_same 0).trans hinv.dummy_key
      alloc_key := fun u hu1 hu2 => by rw [hkey_same u]; exact hinv.alloc_key u hu1 hu2
      distinct_keys := fun u v ku kv hu1 hu2 hv1 hv2 hku hkv => by
        rw [hkey_same u] at hku; rw [hkey_same v] at hkv
        exact hinv.distinct_keys u v ku kv hu1 hu2 hv1 hv2 hku hkv
      inserted_bounds := fun d u hu => by
        by_cases hde : d = e
        · subst hde; simp only [Function.update_self, Finset.mem_insert] at hu
          exact hu.elim (fun h => h.symm ▸ ⟨h1, h2⟩) (hinv.inserted_bounds d u)
        · simp only [Function.update_of_ne hde] at hu; exact hinv.inserted_bounds d u hu
      max_sub_min := fun u hu => by
        cases e with
        | min =>
          simp only [Function.update_of_ne (by decide : End.max ≠ End.min)] at hu
          simp [Function.update_self, hinv.max_sub_min u hu]
        | max =>
          simp only [Function.update_self, Finset.mem_insert] at hu
          simp only [Function.update_of_ne (by decide : End.min ≠ End.max)]
          exact hu.elim (fun h => h ▸ h5 rfl) (hinv.max_sub_min u)
      logDel_subset := fun d u hu =>
        (hinv.logDel_subset d u hu).elim Or.inl (fun hi => Or.inr (hins_mono d u hi))
      zero_logDel := hinv.zero_logDel
      edge_target_inserted := fun d u cid hu h => by
        by_cases hde : d = e
        · subst hde; simp only [Function.update_self, Finset.mem_insert] at hu ⊢
          by_cases hup : u = pred
          · subst hup; simp only [updateNodeNext_self_next_self, Option.some.injEq] at h
            exact Or.inl h.symm
          · simp only [updateNodeNext_of_ne _ hup] at h
            rcases hu with h0 | hu_eq | hi
            · exact Or.inr (hinv.edge_target_inserted d u cid (Or.inl h0) h)
            · rw [hu_eq, hnid_next] at h; exact Or.inr (hcid_ins cid h)
            · exact Or.inr (hinv.edge_target_inserted d u cid (Or.inr hi) h)
        · simp only [Function.update_of_ne hde] at hu ⊢
          have hnx : (updateNodeNext s.nodes pred e (some nid, false) u).next d =
              (s.nodes u).next d := by
            by_cases hup : u = pred
            · subst hup; simp [updateNodeNext_next_of_ne_end _ _ _ hde]
            · simp [updateNodeNext_of_ne _ hup]
          rw [hnx] at h; exact hinv.edge_target_inserted d u cid hu h
      marked_target_logDel := fun d u hu h => by
        by_cases hde : d = e
        · subst hde; simp only [Function.update_self, Finset.mem_insert] at hu
          by_cases hup : u = pred
          · subst hup; simp only [updateNodeNext_self_next_self] at h; exact Bool.noConfusion h
          · simp only [updateNodeNext_of_ne _ hup] at h ⊢
            rcases hu with h0 | hu_eq | hi
            · exact hinv.marked_target_logDel d u (Or.inl h0) h
            · rw [hu_eq, hnid_next] at h; cases h
            · exact hinv.marked_target_logDel d u (Or.inr hi) h
        · simp only [Function.update_of_ne hde] at hu
          have hnx : (updateNodeNext s.nodes pred e (some nid, false) u).next d =
              (s.nodes u).next d := by
            by_cases hup : u = pred
            · subst hup; simp [updateNodeNext_next_of_ne_end _ _ _ hde]
            · simp [updateNodeNext_of_ne _ hup]
          rw [hnx] at h ⊢; exact hinv.marked_target_logDel d u hu h
      dual_ex := dual_ex_update_nonex hinv.dual_ex p _ fun d h => by
        cases e <;> simp at h
      endInv := fun d => by
        by_cases hde : d = e
        · subst hde
          cases d with
          | min => exact endListInv_insCASSucc hinv hph hcas
          | max => exact endListInv_insCASSucc hinv hph hcas
        · obtain ⟨del, act, hd⟩ := hinv.endInv d
          refine ⟨del, act, endListInvWith_frame hd (fun u _ => ⟨hkey_same u, ?_⟩)
            rfl rfl rfl (Function.update_of_ne hde ..)
            (fun q nxt hq => by
              have hqp : q ≠ p := fun h => by
                subst h; simp only [Function.update_self] at hq; cases e <;> nomatch hq
              simpa [Function.update_of_ne hqp] using hq)
            (fun hno q nxt hq => by
              have hqp : q ≠ p := fun h => by subst h; rw [hph] at hq; nomatch hq
              exact hno q nxt (by simp [Function.update_of_ne hqp, hq]))
            (fun q l hq => by
              have hqp : q ≠ p := fun h => by
                subst h; simp only [Function.update_self] at hq; cases e <;> nomatch hq
              simpa [Function.update_of_ne hqp] using hq)
            (fun q l hq => by
              have hqp : q ≠ p := fun h => by
                subst h; simp only [Function.update_self] at hq; cases e <;> nomatch hq
              simpa [Function.update_of_ne hqp] using hq)
            (fun q nxt hq => by
              have hqp : q ≠ p := fun h => by
                subst h; simp only [Function.update_self] at hq; cases e <;> nomatch hq
              simpa [Function.update_of_ne hqp] using hq)⟩
          by_cases hup : u = pred
          · subst hup; simp [updateNodeNext_next_of_ne_end _ _ _ hde]
          · simp [updateNodeNext_of_ne _ hup]
      owner_inj := fun q₁ q₂ nid' h1' h2' => by
        have hsub : ∀ q, ownedNode
            (Function.update s.threads p
              (match e, hph, hcas with
               | .min, _, _ => .insInit .max nid k
               | .max, _, _ => .returning (.insert k) .insertAck) q) = some nid' →
            ownedNode (s.threads q) = some nid' := fun q hq => by
          by_cases hqp : q = p
          · subst hqp; simp only [Function.update_self] at hq
            cases e with
            | min => simp at hq; simp [hph, hq]
            | max => simp at hq
          · simpa [Function.update_of_ne hqp] using hq
        exact hinv.owner_inj q₁ q₂ nid' (hsub q₁ h1') (hsub q₂ h2')
      ins_phase := fun q => by
        by_cases hqp : q = p
        · subst hqp; simp only [Function.update_self]
          cases e with
          | min =>
            have hnot_max : nid ∉ s.inserted .max := fun hm => h4 (hinv.max_sub_min nid hm)
            exact ⟨h1, h2, (hkey_same nid).trans h3, by simp [hnot_max],
              fun _ => by simp [Function.update_self]⟩
          | max => trivial
        · simp only [Function.update_of_ne hqp]
          refine insPhaseInv_mono (hinv.ins_phase q) (le_refl _) (fun u _ => hkey_same u)
            hins_mono (fun d nid' ho hnot hm => ?_) (fun _ _ => id)
            (fun d nid' _ _ _ hcas_q => ?_) hinv.inserted_bounds hinv.nextId_pos
          · by_cases hde : d = e
            · subst hde; simp only [Function.update_self, Finset.mem_insert] at hm
              rcases hm with hEq | hi
              · exact hqp (hinv.owner_inj q p nid (hEq ▸ ho) (by rw [hph]; rfl))
              · exact hnot hi
            · simp only [Function.update_of_ne hde] at hm; exact hnot hm
          · have hq_inv := hinv.ins_phase q; rw [hcas_q] at hq_inv
            by_cases hde : d = e
            · subst hde
              have hne_p : nid' ≠ pred := fun heq => by
                rw [heq] at hq_inv
                have hpos := hq_inv.1
                exact hvp.1.elim (fun h0 => by omega) hq_inv.2.2.2.1
              simp [updateNodeNext_of_ne _ hne_p]
            · by_cases hp' : nid' = pred
              · rw [hp']; simp [updateNodeNext_next_of_ne_end _ _ _ hde]
              · simp [updateNodeNext_of_ne _ hp'] }
  | insCASFail p e nid k pred curr hph _ =>
    have hp_inv := hinv.ins_phase p; rw [hph] at hp_inv
    obtain ⟨h1, h2, h3, h4, h5, hvp, _, _, _⟩ := hp_inv
    exact listStateInv_update_thread hinv p (.insRead1 e nid k pred)
      rfl rfl rfl rfl rfl rfl rfl
      (dual_ex_update_nonex hinv.dual_ex p _ fun _ h => h)
      (fun _ h => by simp at h; simp [hph, h])
      ⟨h1, h2, h3, h4, h5, hvp⟩
      (fun _ _ h => nomatch h) (fun _ _ h => by rw [hph] at h; nomatch h)
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
  | exReadLast p e hph =>
    exact listStateInv_update_thread hinv p (.exReadNext e (s.lastDeleted e))
      rfl rfl rfl rfl rfl rfl rfl
      (dual_ex_update_same hinv.dual_ex p _ fun d => by simp [hph])
      (fun _ h => nomatch h) trivial
      (fun _ _ h => nomatch h) (fun _ _ h => by rw [hph] at h; nomatch h)
      (fun d last h => by cases h; rfl) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
  | exReadNextEmpty p e last hph _ =>
    exact listStateInv_update_thread hinv p (.returning (.extract e) (.extractRet none))
      rfl rfl rfl rfl rfl rfl rfl
      (dual_ex_update_same hinv.dual_ex p _ fun d => by simp [hph])
      (fun _ h => nomatch h) trivial
      (fun _ _ h => nomatch h) (fun _ _ h => by rw [hph] at h; nomatch h)
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
  | exReadNextSome p e last nxt hph hsome =>
    refine listStateInv_update_thread hinv p (.exMark e last) rfl rfl rfl rfl rfl rfl rfl
      (dual_ex_update_same hinv.dual_ex p _ fun d => by simp [hph])
      (fun _ h => nomatch h) trivial
      (fun _ _ h => nomatch h) (fun _ _ h => by rw [hph] at h; nomatch h)
      (fun _ _ h => nomatch h) (fun d l h del act hd => ?_) (fun _ _ h => nomatch h)
    cases h
    have hlast_eq := hd.exReadNext_var p last hph
    have hno_post : ∀ q nxt', s.threads q ≠ .exWriteLast e nxt' := fun q nxt' hq => by
      have hqp := hinv.dual_ex e p q (by rw [hph]; rfl) (by rw [hq]; rfl)
      subst hqp; rw [hph] at hq; nomatch hq
    have hlast_gl : last = del.getLast hd.del_ne := hlast_eq.trans (hd.lastDel_normal hno_post)
    refine ⟨hlast_eq, fun hnil => ?_⟩
    have hgl : (del ++ act).getLast? = some last := by
      rw [hnil, List.append_nil, List.getLast?_eq_some_getLast hd.del_ne, hlast_gl]
    have hnone := hd.chain.2.2.2.2 last hgl
    rw [hsome] at hnone; nomatch hnone
  | exMark p e last nxt hph hptr =>
    obtain ⟨del, act, he⟩ := hinv.endInv e
    have hlast_eq := (he.exMark_var p last hph).1
    have hno_post : ∀ q nxt', s.threads q ≠ .exWriteLast e nxt' := fun q nxt' hq => by
      have hqp := hinv.dual_ex e p q (by rw [hph]; rfl) (by rw [hq]; rfl)
      subst hqp; rw [hph] at hq; nomatch hq
    have hlast_gl : last = del.getLast he.del_ne := hlast_eq.trans (he.lastDel_normal hno_post)
    have hlast_in : last = 0 ∨ last ∈ s.inserted e :=
      he.chain_nodes last (List.mem_append_left _ (hlast_gl ▸ List.getLast_mem he.del_ne))
    have hnxt_ins : nxt ∈ s.inserted e := hinv.edge_target_inserted e last nxt hlast_in hptr
    have hkey_same : ∀ u, (updateNodeNext s.nodes last e (some nxt, true) u).key =
        (s.nodes u).key := fun u => by
      simp
    have hlog_mono : ∀ d u, u ∈ s.logDeleted d →
        u ∈ Function.update s.logDeleted e (insert nxt (s.logDeleted e)) d := fun d u hu => by
      by_cases hde : d = e
      · subst hde; simp [Function.update_self, hu]
      · simp [Function.update_of_ne hde, hu]
    refine {
      nextId_pos := hinv.nextId_pos
      dummy_key := (hkey_same 0).trans hinv.dummy_key
      alloc_key := fun u hu1 hu2 => by rw [hkey_same u]; exact hinv.alloc_key u hu1 hu2
      distinct_keys := fun u v ku kv hu1 hu2 hv1 hv2 hku hkv => by
        rw [hkey_same u] at hku; rw [hkey_same v] at hkv
        exact hinv.distinct_keys u v ku kv hu1 hu2 hv1 hv2 hku hkv
      inserted_bounds := hinv.inserted_bounds
      max_sub_min := hinv.max_sub_min
      logDel_subset := fun d u hu => by
        by_cases hde : d = e
        · subst hde; simp only [Function.update_self, Finset.mem_insert] at hu
          exact hu.elim (fun h => Or.inr (h ▸ hnxt_ins)) (hinv.logDel_subset d u)
        · simp only [Function.update_of_ne hde] at hu; exact hinv.logDel_subset d u hu
      zero_logDel := fun d => hlog_mono d 0 (hinv.zero_logDel d)
      edge_target_inserted := fun d u cid hu h => by
        by_cases hde : d = e
        · subst hde
          by_cases hul : u = last
          · subst hul; simp only [updateNodeNext_self_next_self, Option.some.injEq] at h
            exact h ▸ hnxt_ins
          · simp only [updateNodeNext_of_ne _ hul] at h
            exact hinv.edge_target_inserted d u cid hu h
        · have hnx : (updateNodeNext s.nodes last e (some nxt, true) u).next d =
              (s.nodes u).next d := by
            by_cases hul : u = last
            · subst hul; simp [updateNodeNext_next_of_ne_end _ _ _ hde]
            · simp [updateNodeNext_of_ne _ hul]
          rw [hnx] at h; exact hinv.edge_target_inserted d u cid hu h
      marked_target_logDel := fun d u hu h => by
        by_cases hde : d = e
        · subst hde
          by_cases hul : u = last
          · subst hul
            exact ⟨nxt, by simp,
              by simp [Function.update_self]⟩
          · simp only [updateNodeNext_of_ne _ hul] at h ⊢
            obtain ⟨cid, h1, h2⟩ := hinv.marked_target_logDel d u hu h
            exact ⟨cid, h1, by simp [Function.update_self, h2]⟩
        · have hnx : (updateNodeNext s.nodes last e (some nxt, true) u).next d =
              (s.nodes u).next d := by
            by_cases hul : u = last
            · subst hul; simp [updateNodeNext_next_of_ne_end _ _ _ hde]
            · simp [updateNodeNext_of_ne _ hul]
          rw [hnx] at h ⊢
          obtain ⟨cid, h1, h2⟩ := hinv.marked_target_logDel d u hu h
          exact ⟨cid, h1, by simp [Function.update_of_ne hde, h2]⟩
      dual_ex := dual_ex_update_same hinv.dual_ex p _ fun d => by
        simp [hph]
      endInv := fun d => by
        by_cases hde : d = e
        · subst hde; exact endListInv_exMark hinv hph hptr
        · obtain ⟨del', act', hd⟩ := hinv.endInv d
          refine ⟨del', act', endListInvWith_frame hd (fun u _ => ⟨hkey_same u, ?_⟩)
            rfl rfl (Function.update_of_ne hde ..) rfl
            (fun q nxt' hq => by
              have hqp : q ≠ p := fun h => by
                subst h; simp only [Function.update_self, ListPhase.exWriteLast.injEq] at hq
                exact hde hq.1.symm
              simpa [Function.update_of_ne hqp] using hq)
            (fun hno q nxt' hq => by
              have hqp : q ≠ p := fun h => by subst h; rw [hph] at hq; nomatch hq
              exact hno q nxt' (by simp [Function.update_of_ne hqp, hq]))
            (fun q l hq => by
              have hqp : q ≠ p := fun h => by subst h; simp [Function.update_self] at hq
              simpa [Function.update_of_ne hqp] using hq)
            (fun q l hq => by
              have hqp : q ≠ p := fun h => by subst h; simp [Function.update_self] at hq
              simpa [Function.update_of_ne hqp] using hq)
            (fun q nxt' hq => by
              have hqp : q ≠ p := fun h => by subst h; simp [Function.update_self] at hq
              simpa [Function.update_of_ne hqp] using hq)⟩
          by_cases hul : u = last
          · subst hul; simp [updateNodeNext_next_of_ne_end _ _ _ hde]
          · simp [updateNodeNext_of_ne _ hul]
      owner_inj := fun q₁ q₂ nid h1 h2 => by
        have h1p : q₁ ≠ p := fun h => by subst h; simp [Function.update_self] at h1
        have h2p : q₂ ≠ p := fun h => by subst h; simp [Function.update_self] at h2
        simp only [Function.update_of_ne h1p] at h1; simp only [Function.update_of_ne h2p] at h2
        exact hinv.owner_inj q₁ q₂ nid h1 h2
      ins_phase := fun q => by
        by_cases hqp : q = p
        · subst hqp; simp [Function.update_self]
        · simp only [Function.update_of_ne hqp]
          refine insPhaseInv_mono (hinv.ins_phase q) (le_refl _) (fun u _ => hkey_same u)
            (fun _ _ => id) (fun _ _ _ => id) hlog_mono (fun d nid' _ _ _ hcas_q => ?_)
            hinv.inserted_bounds hinv.nextId_pos
          have hq_inv := hinv.ins_phase q; rw [hcas_q] at hq_inv
          by_cases hde : d = e
          · subst hde
            have hne_l : nid' ≠ last := fun heq => by
              rw [heq] at hq_inv
              have hpos := hq_inv.1
              exact hlast_in.elim (fun h0 => by omega) hq_inv.2.2.2.1
            simp [updateNodeNext_of_ne _ hne_l]
          · by_cases hl : nid' = last
            · rw [hl]; simp [updateNodeNext_next_of_ne_end _ _ _ hde]
            · simp [updateNodeNext_of_ne _ hl] }
  | exWriteLast p e nxt hph =>
    obtain ⟨del, act, he⟩ := hinv.endInv e
    obtain ⟨init, last₂, hdel, _, hnxt_ins⟩ := he.lastDel_postMark p nxt hph
    refine { hinv with
      dual_ex := dual_ex_update_same hinv.dual_ex p _ fun d => by
        simp [hph]
      endInv := fun d => by
        by_cases hde : d = e
        · subst hde
          refine ⟨del, act, { he with
            lastDel_postMark := fun q nxt' hq => by
              by_cases hqp : q = p
              · subst hqp; simp [Function.update_self] at hq
              · simp only [Function.update_of_ne hqp] at hq
                exact absurd (hinv.dual_ex d p q (by rw [hph]; rfl) (by rw [hq]; rfl)).symm hqp
            lastDel_normal := fun _ => by
              simp only [Function.update_self]
              have hgl : del.getLast he.del_ne = nxt := by simp [hdel]
              exact hgl.symm
            exReadNext_var := fun q l hq => by
              by_cases hqp : q = p
              · subst hqp; simp [Function.update_self] at hq
              · simp only [Function.update_of_ne hqp] at hq
                exact absurd (hinv.dual_ex d p q (by rw [hph]; rfl) (by rw [hq]; rfl)).symm hqp
            exMark_var := fun q l hq => by
              by_cases hqp : q = p
              · subst hqp; simp [Function.update_self] at hq
              · simp only [Function.update_of_ne hqp] at hq
                exact absurd (hinv.dual_ex d p q (by rw [hph]; rfl) (by rw [hq]; rfl)).symm hqp
            exReserve_var := fun q nxt' hq => by
              by_cases hqp : q = p
              · subst hqp; simp only [Function.update_self, ListPhase.exReserve.injEq,
                  true_and] at hq
                subst hq; exact ⟨by simp [Function.update_self], hnxt_ins⟩
              · simp only [Function.update_of_ne hqp] at hq
                exact absurd (hinv.dual_ex d p q (by rw [hph]; rfl) (by rw [hq]; rfl)).symm hqp }⟩
        · obtain ⟨del', act', hd⟩ := hinv.endInv d
          exact ⟨del', act', endListInvWith_frame hd (fun _ _ => ⟨rfl, rfl⟩)
            rfl (Function.update_of_ne hde ..) rfl rfl
            (fun q nxt' hq => by
              have hqp : q ≠ p := fun h => by subst h; simp [Function.update_self] at hq
              simpa [Function.update_of_ne hqp] using hq)
            (fun hno q nxt' hq => by
              have hqp : q ≠ p := fun h => by
                subst h; rw [hph] at hq; exact hde (ListPhase.exWriteLast.inj hq).1.symm
              exact hno q nxt' (by simp [Function.update_of_ne hqp, hq]))
            (fun q l hq => by
              have hqp : q ≠ p := fun h => by subst h; simp [Function.update_self] at hq
              simpa [Function.update_of_ne hqp] using hq)
            (fun q l hq => by
              have hqp : q ≠ p := fun h => by subst h; simp [Function.update_self] at hq
              simpa [Function.update_of_ne hqp] using hq)
            (fun q nxt' hq => by
              have hqp : q ≠ p := fun h => by
                subst h; simp only [Function.update_self, ListPhase.exReserve.injEq] at hq
                exact hde hq.1.symm
              simpa [Function.update_of_ne hqp] using hq)⟩
      owner_inj := fun q₁ q₂ nid h1 h2 => by
        have h1p : q₁ ≠ p := fun h => by subst h; simp [Function.update_self] at h1
        have h2p : q₂ ≠ p := fun h => by subst h; simp [Function.update_self] at h2
        simp only [Function.update_of_ne h1p] at h1; simp only [Function.update_of_ne h2p] at h2
        exact hinv.owner_inj q₁ q₂ nid h1 h2
      ins_phase := fun q => by
        by_cases hqp : q = p
        · subst hqp; simp [Function.update_self]
        · simp only [Function.update_of_ne hqp]
          exact insPhaseInv_mono (hinv.ins_phase q) (le_refl _) (fun _ _ => rfl)
            (fun _ _ => id) (fun _ _ _ => id) (fun _ _ => id) (fun _ _ _ _ _ _ => rfl)
            hinv.inserted_bounds hinv.nextId_pos }
  | exReserveSucc p e nxt k hph _ _ =>
    have hkey_same : ∀ u, (updateNodeReserved s.nodes nxt u).key = (s.nodes u).key := fun u => by
      simp
    have hnext_same : ∀ d u, (updateNodeReserved s.nodes nxt u).next d = (s.nodes u).next d :=
      fun d u => by simp
    refine {
      nextId_pos := hinv.nextId_pos
      dummy_key := (hkey_same 0).trans hinv.dummy_key
      alloc_key := fun u hu1 hu2 => by rw [hkey_same u]; exact hinv.alloc_key u hu1 hu2
      distinct_keys := fun u v ku kv hu1 hu2 hv1 hv2 hku hkv => by
        rw [hkey_same u] at hku; rw [hkey_same v] at hkv
        exact hinv.distinct_keys u v ku kv hu1 hu2 hv1 hv2 hku hkv
      inserted_bounds := hinv.inserted_bounds
      max_sub_min := hinv.max_sub_min
      logDel_subset := hinv.logDel_subset
      zero_logDel := hinv.zero_logDel
      edge_target_inserted := fun d u cid hu h => by
        rw [hnext_same d u] at h; exact hinv.edge_target_inserted d u cid hu h
      marked_target_logDel := fun d u hu h => by
        rw [hnext_same d u] at h
        obtain ⟨cid, h1, h2⟩ := hinv.marked_target_logDel d u hu h
        exact ⟨cid, by rw [hnext_same d u]; exact h1, h2⟩
      dual_ex := dual_ex_update_same hinv.dual_ex p _ fun d => by
        simp [hph]
      endInv := fun d => by
        obtain ⟨del, act, hd⟩ := hinv.endInv d
        exact ⟨del, act, endListInvWith_frame hd (fun u _ => ⟨hkey_same u, hnext_same d u⟩)
          rfl rfl rfl rfl
          (fun q nxt' hq => by
            have hqp : q ≠ p := fun h => by subst h; simp [Function.update_self] at hq
            simpa [Function.update_of_ne hqp] using hq)
          (fun hno q nxt' hq => by
            have hqp : q ≠ p := fun h => by subst h; rw [hph] at hq; nomatch hq
            exact hno q nxt' (by simp [Function.update_of_ne hqp, hq]))
          (fun q l hq => by
            have hqp : q ≠ p := fun h => by subst h; simp [Function.update_self] at hq
            simpa [Function.update_of_ne hqp] using hq)
          (fun q l hq => by
            have hqp : q ≠ p := fun h => by subst h; simp [Function.update_self] at hq
            simpa [Function.update_of_ne hqp] using hq)
          (fun q nxt' hq => by
            have hqp : q ≠ p := fun h => by subst h; simp [Function.update_self] at hq
            simpa [Function.update_of_ne hqp] using hq)⟩
      owner_inj := fun q₁ q₂ nid h1 h2 => by
        have h1p : q₁ ≠ p := fun h => by subst h; simp [Function.update_self] at h1
        have h2p : q₂ ≠ p := fun h => by subst h; simp [Function.update_self] at h2
        simp only [Function.update_of_ne h1p] at h1; simp only [Function.update_of_ne h2p] at h2
        exact hinv.owner_inj q₁ q₂ nid h1 h2
      ins_phase := fun q => by
        by_cases hqp : q = p
        · subst hqp; simp [Function.update_self]
        · simp only [Function.update_of_ne hqp]
          exact insPhaseInv_mono (hinv.ins_phase q) (le_refl _) (fun u _ => hkey_same u)
            (fun _ _ => id) (fun _ _ _ => id) (fun _ _ => id) (fun d u _ _ _ _ => hnext_same d u)
            hinv.inserted_bounds hinv.nextId_pos }
  | exReserveFail p e nxt hph _ =>
    exact listStateInv_update_thread hinv p (.exReadLast e) rfl rfl rfl rfl rfl rfl rfl
      (dual_ex_update_same hinv.dual_ex p _ fun d => by simp [hph])
      (fun _ h => nomatch h) trivial
      (fun _ _ h => nomatch h) (fun _ _ h => by rw [hph] at h; nomatch h)
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
  | updateHead e hno_ex =>
    obtain ⟨del, act, he⟩ := hinv.endInv e
    have hno_post : ∀ q nxt, s.threads q ≠ .exWriteLast e nxt := fun q nxt hq =>
      hno_ex q (by rw [hq]; rfl)
    have hld_eq : s.lastDeleted e = del.getLast he.del_ne := he.lastDel_normal hno_post
    refine { hinv with
      endInv := fun d => by
        by_cases hde : d = e
        · subst hde
          refine ⟨[del.getLast he.del_ne], act, {
            del_ne := List.cons_ne_nil _ _
            chain := isListChain_drop_prefix he.del_ne he.chain
              (by simp [Function.update_self, hld_eq]) (fun _ => rfl)
            chain_nodes := fun u hu => by
              rcases List.mem_append.mp hu with hd | ha
              · simp only [List.mem_singleton] at hd; subst hd
                exact he.chain_nodes _ (List.mem_append_left _ (List.getLast_mem he.del_ne))
              · exact he.chain_nodes u (List.mem_append_right _ ha)
            del_eq := fun u hu => by
              rcases List.mem_append.mp hu with hd | ha
              · simp only [List.mem_singleton] at hd; subst hd
                simp [(he.del_eq _ (List.mem_append_left _ (List.getLast_mem he.del_ne))).mpr
                  (List.getLast_mem he.del_ne)]
              · exact ⟨fun hld => absurd rfl ((List.nodup_append.mp he.chain.2.1).2.2 u
                  ((he.del_eq u (List.mem_append_right _ ha)).mp hld) u ha),
                  fun hm => by
                    simp only [List.mem_singleton] at hm; subst hm
                    exact absurd rfl ((List.nodup_append.mp he.chain.2.1).2.2
                      _ (List.getLast_mem he.del_ne) _ ha)⟩
            act_sorted := he.act_sorted
            act_real := he.act_real
            del_internal_marked := fun i hi => by simp at hi
            del_last_unmarked := by simpa using he.del_last_unmarked
            act_unmarked := he.act_unmarked
            unreached_marked := fun u hu hnot => by
              by_cases hm : u ∈ del ++ act
              · rcases List.mem_append.mp hm with hd | ha
                · obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hd
                  have hi_ne : i + 1 < del.length := by
                    by_contra hge
                    have hi_last : i = del.length - 1 := by omega
                    have hu_last : u = del.getLast he.del_ne := by
                      rw [← hi_eq, List.getLast_eq_getElem he.del_ne]; congr 1
                    exact hnot (List.mem_append_left _ (by simp [hu_last]))
                  exact hi_eq ▸ he.del_internal_marked i hi_ne
                · exact absurd (List.mem_append_right _ ha) hnot
              · exact he.unreached_marked u hu hm
            lastDel_postMark := fun q nxt hq => absurd hq (hno_post q nxt)
            lastDel_normal := fun _ => by simpa using hld_eq
            exReadNext_var := fun q l hq => absurd (by rw [hq]; rfl) (hno_ex q)
            exMark_var := fun q l hq => absurd (by rw [hq]; rfl) (hno_ex q)
            exReserve_var := fun q nxt hq => absurd (by rw [hq]; rfl) (hno_ex q) }⟩
        · obtain ⟨del', act', hd⟩ := hinv.endInv d
          exact ⟨del', act', endListInvWith_frame hd (fun _ _ => ⟨rfl, rfl⟩)
            (Function.update_of_ne hde ..) rfl rfl rfl
            (fun _ _ => id) (fun h => h) (fun _ _ => id) (fun _ _ => id) (fun _ _ => id)⟩
      ins_phase := fun q => insPhaseInv_mono (hinv.ins_phase q) (le_refl _) (fun _ _ => rfl)
        (fun _ _ => id) (fun _ _ _ => id) (fun _ _ => id) (fun _ _ _ _ _ _ => rfl)
        hinv.inserted_bounds hinv.nextId_pos }
  | ret p op resp hph =>
    exact listStateInv_update_thread hinv p .idle rfl rfl rfl rfl rfl rfl rfl
      (dual_ex_update_nonex hinv.dual_ex p _ fun _ h => h)
      (fun _ h => nomatch h) trivial
      (fun _ _ h => nomatch h) (fun _ _ h => by rw [hph] at h; nomatch h)
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)

/-! ### 2. Reachability & Paper Invariants / Lemmas (Section 5.2) -/

/-- `ListStateInv` holds at every configuration `t` of any `ListExec` satisfying
`DistinctInsertedKeys`. -/
theorem listStateInv_at {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    (exec : ListExec P Key) (hdist : DistinctInsertedKeys exec) (t : Fin (exec.len + 1)) :
    ListStateInv (exec.states t) := by
  rcases t with ⟨n, hn⟩
  induction n with
  | zero => exact exec.init_eq ▸ listStateInv_init
  | succ m ih =>
    have hm : m < exec.len := Nat.lt_of_succ_lt_succ hn
    refine listStateInv_step (exec.valid ⟨m, hm⟩) (ih (Nat.lt_succ_of_lt hm)) ?_
    intro p k nid hact u hu1 hu2 hku
    obtain ⟨s, q, k', hslt, hsact, hskey⟩ := exists_insAlloc_of_lt_nextId exec hu1 hu2
    rw [hku] at hskey; injection hskey with hkeq
    have hteq := hdist s ⟨m, hm⟩ q p k' k u nid hsact hact hkeq.symm
    have : s.1 = m := congrArg Fin.val hteq
    dsimp only at hslt; omega

/-- **Invariant 1 (`\label{head-deleted}`, `main.tex:1008–1017`)**: in every reachable configuration
of Algorithm 3, `Head[e]` and `LastDeleted[e]` point to logically deleted nodes in `L_e`. -/
theorem invariant_head_deleted {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    (exec : ListExec P Key) (hdist : DistinctInsertedKeys exec)
    (t : Fin (exec.len + 1)) (e : End) :
    (exec.states t).head e ∈ (exec.states t).logDeleted e ∧
    (exec.states t).lastDeleted e ∈ (exec.states t).logDeleted e := by
  obtain ⟨del, act, he⟩ := (listStateInv_at exec hdist t).endInv e
  have hhd_mem : (exec.states t).head e ∈ del := by
    have hhd := he.chain.2.2.1; rw [List.head?_append_of_ne_nil _ he.del_ne] at hhd
    exact List.mem_of_head? hhd
  have hhd_del : (exec.states t).head e ∈ (exec.states t).logDeleted e :=
    (he.del_eq _ (List.mem_append_left _ hhd_mem)).mpr hhd_mem
  have hld_mem : (exec.states t).lastDeleted e ∈ del := by
    by_cases hpost : ∃ p nxt, (exec.states t).threads p = .exWriteLast e nxt
    · obtain ⟨p, nxt, hp⟩ := hpost
      obtain ⟨init, last₂, hdel, hld, _⟩ := he.lastDel_postMark p nxt hp
      rw [hld, hdel]; simp
    · push Not at hpost
      rw [he.lastDel_normal hpost]; exact List.getLast_mem he.del_ne
  exact ⟨hhd_del, (he.del_eq _ (List.mem_append_left _ hld_mem)).mpr hld_mem⟩

/-- **Invariant 2 (`\label{big-inv}`, `main.tex:1067–1136`)**: in every reachable configuration of
Algorithm 3 and for each end `e`, the list `L_e = del ++ act` satisfies all five structural
invariants:
1. `del ++ act` is the finite cycle-free linked list starting from `Head[e]`,
2. `L_e^{del} = del` is a nonempty prefix of `L_e`,
3. the non-deleted suffix `act` is strictly sorted by `Before(·, ·, e)`,
4. `LastDeleted[e]` is the second-last node of `del` iff an active `SL-Extract(e)` is between
   `L:mark` and `L:writeLastDel`, and the last node of `del` otherwise, and
5. every active `SL-Extract(e)` holding a local `last` pointer points into `del` (`L_e^{del}`). -/
theorem invariant_big_inv {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    (exec : ListExec P Key) (hdist : DistinctInsertedKeys exec)
    (t : Fin (exec.len + 1)) (e : End) :
    ∃ (del act : List ℕ) (hne : del ≠ []),
      IsListChain (exec.states t) e (del ++ act) ∧
      (∀ u ∈ del ++ act, u ∈ (exec.states t).logDeleted e ↔ u ∈ del) ∧
      (act.Pairwise fun u v =>
        ∃ ku kv, ((exec.states t).nodes u).key = some ku ∧
          ((exec.states t).nodes v).key = some kv ∧ before ku kv e) ∧
      ((∀ p nxt, (exec.states t).threads p = .exWriteLast e nxt →
          ∃ init last₂, del = init ++ [last₂, nxt] ∧ (exec.states t).lastDeleted e = last₂) ∧
       ((∀ p nxt, (exec.states t).threads p ≠ .exWriteLast e nxt) →
          (exec.states t).lastDeleted e = del.getLast hne)) ∧
      (∀ p last, extractLastVar e ((exec.states t).threads p) = some last → last ∈ del) := by
  obtain ⟨del, act, he⟩ := (listStateInv_at exec hdist t).endInv e
  refine ⟨del, act, he.del_ne, he.chain, he.del_eq, he.act_sorted,
    ⟨fun p nxt hp => by
        obtain ⟨init, last₂, hdel, hld, _⟩ := he.lastDel_postMark p nxt hp
        exact ⟨init, last₂, hdel, hld⟩,
      he.lastDel_normal⟩, ?_⟩
  intro p last hvar
  have hld_in : (exec.states t).lastDeleted e ∈ del := by
    by_cases hpost : ∃ q nxt, (exec.states t).threads q = .exWriteLast e nxt
    · obtain ⟨q, nxt, hq⟩ := hpost
      obtain ⟨init, last₂, hdel, hld, _⟩ := he.lastDel_postMark q nxt hq
      rw [hld, hdel]; simp
    · push Not at hpost
      rw [he.lastDel_normal hpost]; exact List.getLast_mem he.del_ne
  cases hth : (exec.states t).threads p with
  | exReadNext e' l =>
    rw [hth] at hvar; simp only [extractLastVar_exReadNext] at hvar
    split_ifs at hvar with hde
    subst hde; injection hvar with hl; subst hl
    rw [he.exReadNext_var p l hth]; exact hld_in
  | exMark e' l =>
    rw [hth] at hvar; simp only [extractLastVar_exMark] at hvar
    split_ifs at hvar with hde
    subst hde; injection hvar with hl; subst hl
    rw [(he.exMark_var p l hth).1]; exact hld_in
  | exWriteLast e' l =>
    rw [hth] at hvar; simp only [extractLastVar_exWriteLast] at hvar
    split_ifs at hvar with hde
    subst hde; injection hvar with hl; subst hl
    obtain ⟨init, last₂, hdel, _, _⟩ := he.lastDel_postMark p l hth
    rw [hdel]; simp
  | exReserve e' l =>
    rw [hth] at hvar; simp only [extractLastVar_exReserve] at hvar
    split_ifs at hvar with hde
    subst hde; injection hvar with hl; subst hl
    rw [(he.exReserve_var p l hth).1]; exact hld_in
  | _ => rw [hth] at hvar; simp at hvar

/-- **Lemma 3 (`\label{unmarked-reachable}`, `main.tex:1138–1146`)**: if a node `u` was inserted
into `L_e` before configuration `t` (`u ∈ (states t).inserted e`), and `u` is not in the finite
linked list `L` reachable from `Head[e]` at `t`, then `u->next[e]` is marked. -/
theorem lemma_unmarked_reachable {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    (exec : ListExec P Key) (hdist : DistinctInsertedKeys exec)
    (t : Fin (exec.len + 1)) (e : End) {L : List ℕ} (hchain : IsListChain (exec.states t) e L)
    {u : ℕ} (hins : u ∈ (exec.states t).inserted e) (hnot : u ∉ L) :
    (((exec.states t).nodes u).next e).2 = true := by
  obtain ⟨del, act, he⟩ := (listStateInv_at exec hdist t).endInv e
  have hLeq : L = del ++ act := hchain.unique he.chain
  exact he.unreached_marked u (Or.inr hins) (hLeq ▸ hnot)

private theorem exists_last_read_before_insWhile {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    (exec : ListExec P Key) {t : Fin (exec.len + 1)} {p : P} {e : End} {nid : ℕ} {k : Key}
    {pred : ℕ} {curr : Option ℕ}
    (hph : (exec.states t).threads p = .insWhile e nid k pred curr false) :
    ∃ t_r : Fin exec.len,
      t_r.1 < t.1 ∧
      (exec.actions t_r = .insRead1 p e nid pred curr false ∨
        ∃ prev, exec.actions t_r = .insAdvance p e nid prev pred curr false) ∧
      ((exec.states ⟨t_r.1 + 1, Nat.succ_lt_succ t_r.2⟩).threads p =
        .insWhile e nid k pred curr false) ∧
      (((exec.states ⟨t_r.1, Nat.lt_succ_of_lt t_r.2⟩).nodes pred).next e = (curr, false)) := by
  rcases t with ⟨n, hn⟩
  induction n with
  | zero => rw [exec.init_eq] at hph; nomatch hph
  | succ m ih =>
    have hm : m < exec.len := Nat.lt_of_succ_lt_succ hn
    have hstep := exec.valid ⟨m, hm⟩
    have aux : ∀ {s s' : ListState P Key} {a : ListAction P Key},
        ListStep s a s' → s'.threads p = .insWhile e nid k pred curr false →
        s.threads p = .insWhile e nid k pred curr false ∨
        ((a = .insRead1 p e nid pred curr false ∨
            ∃ prev, a = .insAdvance p e nid prev pred curr false) ∧
          (s.nodes pred).next e = (curr, false)) := by
      intro s s' a hst hp'
      cases hst with
      | insRead1 q e' nid' k' pred' hq =>
        by_cases hqp : p = q
        · subst hqp
          simp only [Function.update_self, ListPhase.insWhile.injEq] at hp'
          obtain ⟨rfl, rfl, rfl, rfl, h1, h2⟩ := hp'
          exact Or.inr ⟨Or.inl (by rw [h1, h2]), Prod.ext h1 h2⟩
        · left; simpa [Function.update_of_ne hqp] using hp'
      | insAdvance q e' nid' k' prev' cid' mk' hq _ =>
        by_cases hqp : p = q
        · subst hqp
          simp only [Function.update_self, ListPhase.insWhile.injEq] at hp'
          obtain ⟨rfl, rfl, rfl, rfl, h1, h2⟩ := hp'
          exact Or.inr ⟨Or.inr ⟨prev', by rw [h1, h2]⟩, Prod.ext h1 h2⟩
        · left; simpa [Function.update_of_ne hqp] using hp'
      | invokeInsert q _ _ | invokeExtract q _ _ _ | insAlloc q _ _ | insInitPred q _ _ _ _
      | insExitWhile q _ _ _ _ _ _ _ | insNewSucc q _ _ _ _ _ _ | insCASFail q _ _ _ _ _ _ _
      | exReadLast q _ _ | exReadNextEmpty q _ _ _ _ | exReadNextSome q _ _ _ _ _
      | exMark q _ _ _ _ _ | exWriteLast q _ _ _ | exReserveSucc q _ _ _ _ _ _
      | exReserveFail q _ _ _ _ | ret q _ _ _ =>
        have hqp : p ≠ q := fun h => by subst h; simp [Function.update_self] at hp'
        left; simpa [Function.update_of_ne hqp] using hp'
      | insCASSucc q e' _ _ _ _ _ _ =>
        have hqp : p ≠ q := fun h => by
          subst h; simp only [Function.update_self] at hp'; cases e' <;> nomatch hp'
        left; simpa [Function.update_of_ne hqp] using hp'
      | updateHead _ _ => exact Or.inl hp'
    rcases aux hstep hph with hprev | ⟨hact, hnext⟩
    · obtain ⟨t_r, hlt, ha, hp1, hnx⟩ := ih (Nat.lt_succ_of_lt hm) hprev
      exact ⟨t_r, Nat.lt_succ_of_lt hlt, ha, hp1, hnx⟩
    · exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, hact, hph, hnext⟩

/-- **Lemma 2 (`\label{pred-curr}`, `main.tex:1022–1051`)**: whenever an invocation of
`SL-Insert(nid, e)` with key `k` exits the `while` loop at line `L:ins-while` (`insExitWhile`)
with local variables `pred = pr` and `curr = cr`, at the last preceding execution `t_r < t` of
line `L:readcurr1` (`insRead1`) or `L:readcurr2` (`insAdvance`), ALL FOUR claims hold:
1. `Before(pr->key, k, e)` or `pr` is logically deleted in `L_e`,
2. `Before(k, cr->key, e)` (`afterCurr`, holding vacuously for tail sentinel `cr = none`),
3. `pr->next[e] = (cr, false)`, and
4. `cr->next[e]` is unmarked (for every non-nil `cr = some cid`). -/
theorem lemma_pred_curr {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    (exec : ListExec P Key) (hdist : DistinctInsertedKeys exec)
    {t : Fin exec.len} {p : P} {e : End} {nid : ℕ} {pr : ℕ} {cr : Option ℕ}
    (hexit : exec.actions t = .insExitWhile p e nid pr cr) :
    ∃ (k : Key) (t_r : Fin exec.len),
      t_r.1 < t.1 ∧
      ((exec.states ⟨t.1, Nat.lt_succ_of_lt t.2⟩).nodes nid).key = some k ∧
      (exec.actions t_r = .insRead1 p e nid pr cr false ∨
        ∃ prev, exec.actions t_r = .insAdvance p e nid prev pr cr false) ∧
      ((∃ kp, ((exec.states ⟨t_r.1, Nat.lt_succ_of_lt t_r.2⟩).nodes pr).key = some kp ∧
          before kp k e) ∨ pr ∈ (exec.states ⟨t_r.1, Nat.lt_succ_of_lt t_r.2⟩).logDeleted e) ∧
      afterCurr (exec.states ⟨t_r.1, Nat.lt_succ_of_lt t_r.2⟩).nodes k cr e ∧
      ((exec.states ⟨t_r.1, Nat.lt_succ_of_lt t_r.2⟩).nodes pr).next e = (cr, false) ∧
      (∀ cid, cr = some cid →
        (((exec.states ⟨t_r.1, Nat.lt_succ_of_lt t_r.2⟩).nodes cid).next e).2 = false) := by
  have hexit_spec : ∀ {s s' : ListState P Key}, ListStep s (.insExitWhile p e nid pr cr) s' →
      ∃ k, s.threads p = .insWhile e nid k pr cr false ∧ beforeCurr s.nodes cr k e = false := by
    intro s s' hst; cases hst with
    | insExitWhile _ _ _ k _ _ hph hcond => exact ⟨k, hph, hcond⟩
  obtain ⟨k, hph_t, hcond_t⟩ := hexit_spec (hexit ▸ exec.valid t)
  have hinv_t := listStateInv_at exec hdist ⟨t.1, Nat.lt_succ_of_lt t.2⟩
  have hp_t := hinv_t.ins_phase p; rw [hph_t] at hp_t
  obtain ⟨t_r, hlt_r, hact_r, hph_r1, hnext_r⟩ :=
    exists_last_read_before_insWhile exec (t := ⟨t.1, Nat.lt_succ_of_lt t.2⟩) hph_t
  have hinv_r := listStateInv_at exec hdist ⟨t_r.1, Nat.lt_succ_of_lt t_r.2⟩
  have hinv_r1 := listStateInv_at exec hdist ⟨t_r.1 + 1, Nat.succ_lt_succ t_r.2⟩
  have hp_r1 := hinv_r1.ins_phase p; rw [hph_r1] at hp_r1
  have hsame_r : ∀ {s s' : ListState P Key} {a : ListAction P Key}, ListStep s a s' →
      (a = .insRead1 p e nid pr cr false ∨
        ∃ prev, a = .insAdvance p e nid prev pr cr false) →
      s'.nodes = s.nodes ∧ s'.inserted = s.inserted ∧ s'.logDeleted = s.logDeleted ∧
      s'.nextId = s.nextId := by
    intro s s' a hst ha
    cases hst <;> simp only [ListAction.insRead1.injEq, ListAction.insAdvance.injEq,
      exists_false, or_self, or_false, false_or, reduceCtorEq] at ha
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hnd_eq, hins_eq, hlog_eq, hnid_eq⟩ := hsame_r (exec.valid t_r) hact_r
  have hvp_r : ValidPred (exec.states ⟨t_r.1, Nat.lt_succ_of_lt t_r.2⟩) e k pr := by
    have hvp1 := hp_r1.2.2.2.2.2.1
    exact ⟨hins_eq ▸ hvp1.1, by
      rcases hvp1.2 with hld | ⟨kp, hkp, hb⟩
      · exact Or.inl (hlog_eq ▸ hld)
      · exact Or.inr ⟨kp, hnd_eq ▸ hkp, hb⟩⟩
  have hafter_r : afterCurr (exec.states ⟨t_r.1, Nat.lt_succ_of_lt t_r.2⟩).nodes k cr e := by
    cases cr with
    | none => trivial
    | some cid =>
      have hcid_ins_r : cid ∈ (exec.states ⟨t_r.1, Nat.lt_succ_of_lt t_r.2⟩).inserted e :=
        hins_eq ▸ hp_r1.2.2.2.2.2.2.2 cid rfl
      obtain ⟨hb1, hb2⟩ := hinv_r.inserted_bounds e cid hcid_ins_r
      obtain ⟨ck, hck_r⟩ := hinv_r.alloc_key cid hb1 hb2
      have hck_t : ((exec.states ⟨t.1, Nat.lt_succ_of_lt t.2⟩).nodes cid).key = some ck :=
        ((nextId_mono exec (Nat.le_of_lt hlt_r)).2 cid hb2).trans hck_r
      have hne_cn : cid ≠ nid := fun heq => hp_r1.2.2.2.1 (hins_eq.symm ▸ heq ▸ hcid_ins_r)
      have hnid1 : 1 ≤ nid := hp_r1.1
      have hnid2 : nid < (exec.states ⟨t_r.1, Nat.lt_succ_of_lt t_r.2⟩).nextId :=
        hnid_eq ▸ hp_r1.2.1
      have hnid_k : ((exec.states ⟨t_r.1, Nat.lt_succ_of_lt t_r.2⟩).nodes nid).key = some k :=
        hnd_eq ▸ hp_r1.2.2.1
      have hne_k : ck ≠ k := fun heq =>
        hne_cn (hinv_r.distinct_keys cid nid ck k hb1 hb2 hnid1 hnid2 hck_r hnid_k heq)
      refine ⟨ck, hck_r, ?_⟩
      exact before_of_false_of_ne (by rwa [beforeCurr_some_some hck_t] at hcond_t) hne_k
  have hcr_unmarked : ∀ cid, cr = some cid →
      (((exec.states ⟨t_r.1, Nat.lt_succ_of_lt t_r.2⟩).nodes cid).next e).2 = false := by
    intro cid hcr_eq
    obtain ⟨del, act, he⟩ := hinv_r.endInv e
    have hpr_mem : pr ∈ del ++ act := by
      by_contra hnot
      have hmk := he.unreached_marked pr hvp_r.1 hnot
      rw [hnext_r] at hmk; cases hmk
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hpr_mem
    have hidx_ge : del.length - 1 ≤ idx := by
      by_contra hlt
      have hmk := he.del_internal_marked idx (by omega)
      have hget : (del ++ act)[idx] = del[idx]'(by omega) := List.getElem_append_left (by omega)
      rw [hget] at hidx_eq; rw [hidx_eq, hnext_r] at hmk; cases hmk
    have hidx1_lt : idx + 1 < (del ++ act).length := by
      by_contra hge
      have hlast : (del ++ act).getLast? = some pr := by
        rw [List.getLast?_eq_getElem?, show (del ++ act).length - 1 = idx by omega,
          List.getElem?_eq_getElem hidx_lt, hidx_eq]
      have hnone := he.chain.2.2.2.2 pr hlast
      rw [hnext_r, hcr_eq] at hnone; nomatch hnone
    have hptr := he.chain.2.2.2.1 idx hidx1_lt
    rw [hidx_eq, hnext_r, hcr_eq] at hptr
    injection hptr with hcid_eq
    have hcid_act : cid ∈ act := by
      have hpos := List.length_pos_iff.mpr he.del_ne
      have hget : (del ++ act)[idx + 1]'hidx1_lt = act[idx + 1 - del.length]'(by
          rw [List.length_append] at hidx1_lt; omega) :=
        List.getElem_append_right (by omega : del.length ≤ idx + 1)
      rw [hcid_eq, hget]; exact List.getElem_mem _
    exact he.act_unmarked cid hcid_act
  exact ⟨k, t_r, hlt_r, hp_t.2.2.1, hact_r, hvp_r.2.symm, hafter_r, hnext_r, hcr_unmarked⟩

end Papers.arxiv_2508_13399
