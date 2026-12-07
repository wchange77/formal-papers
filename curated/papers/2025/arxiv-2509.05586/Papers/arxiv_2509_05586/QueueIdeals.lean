module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lee Zheng Han, Umang Mathur, "Fixed
   Parameter Tractable Linearizability Monitoring", arXiv:2509.05586,
   https://arxiv.org/abs/2509.05586, DOI: https://doi.org/10.1145/3808315. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05586.Queue

import Mathlib.Tactic.Linarith

/-!
# Queue Relations over Ideals and Appendix C.2 (Section 6.2 Part 1 & Appendix C.2)

Formalization of Definition 6.1 (`queue-language-reachability.tex:140-207`) and Appendix C.2
(`app/app_queue_reachability.tex`) of *Fixed Parameter Tractable Linearizability Monitoring*
(`arXiv:2509.05586`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Queue Relations over Ideals (Definition 6.1)**:
   `QueueIdealRel H v_bot I₁ I₂` (`queue-language-reachability.tex:140-188`).
2. **Appendix C.2 Lemmas (Lemmas C.2, C.3, C.4, C.5) & Lemma 6.2**:
   - **Lemma C.2 (`lem_C_2_enabled_edge_commutation`)**: enabled-edge commutation on
     `frontierGraph H`;
   - **Lemma C.3 (`lem_C_3_queue_sequence_split`)**: interval-order sequence split between two
     concurrent operations;
   - **Lemma C.4 (`lem_C_4_queue_ideal_rel_sound`)**: soundness of `QueueIdealRel` via
     enqueue-commutation normal forms;
   - **Lemma C.5 (`lem_C_5_queue_ideal_rel_complete`)**: completeness of `QueueIdealRel` from
     `QueueRewrite`;
   - **Lemma 6.2 (`lem_6_2_queue_reachability_correctness`)**: exact equivalence between
     `(queueSpec V).seqSpec`-reachability on `frontierGraph H` and `QueueIdealRel`.
-/

public section

namespace Papers.arxiv_2509_05586

open PaperLib
open PaperLib.IntervalOrder
open PaperLib.FormalLanguage

section QueueIdealRelationsAndLemmasC2ToC5

variable {Id P V : Type*}

/-- **Definition 6.1 (Queue relations over ideals $\mathcal{Q}^{\mathsf{ideals}}_{v_\bot}$)**
(`queue-language-reachability.tex:140-188`). -/
inductive QueueIdealRel (H : History Id P QueueMethod (Option V) (QueueRet V)) :
    Option V → Finset (Operation Id P QueueMethod (Option V) (QueueRet V)) →
      Finset (Operation Id P QueueMethod (Option V) (QueueRet V)) → Prop where
  | base : QueueIdealRel H none ∅ ∅
  | deq_fail {I₁ I₂} :
      QueueIdealRel H none I₁ I₁ →
      (I₁, mkDeqFail, I₂) ∈ (frontierGraph H).edges →
      QueueIdealRel H none I₁ I₂
  | peek_fail {I₁ I₂} :
      QueueIdealRel H none I₁ I₁ →
      (I₁, mkQPeekFail, I₂) ∈ (frontierGraph H).edges →
      QueueIdealRel H none I₁ I₂
  | peek_front {v I₁ I₂ I₃} :
      QueueIdealRel H (some v) I₁ I₂ →
      I₁ ⊆ I₂ → I₂ ⊆ I₃ →
      (I₂, mkQPeek v, I₃) ∈ (frontierGraph H).edges →
      QueueIdealRel H (some v) I₁ I₃
  | deq_front {v I₁ I₂ I₃} :
      QueueIdealRel H (some v) I₁ I₂ →
      I₁ ⊆ I₂ → I₂ ⊆ I₃ →
      (I₂, mkDeq v, I₃) ∈ (frontierGraph H).edges →
      QueueIdealRel H none I₁ I₃
  | enq_defer {v_bot v I₁ I₂ I₃} :
      QueueIdealRel H v_bot I₁ I₂ →
      I₁ ⊆ I₂ → I₂ ⊆ I₃ →
      (I₂, mkEnq v, I₃) ∈ (frontierGraph H).edges →
      QueueIdealRel H v_bot I₁ I₃
  | enq_reg {v I₁ I₂ I₃} :
      QueueIdealRel H none I₁ I₃ →
      I₁ ⊆ I₂ → I₂ ⊆ I₃ →
      (I₁, mkEnq v, I₂) ∈ (frontierGraph H).edges →
      QueueIdealRel H (some v) I₂ I₃
  | peek_skip_val {v_bot u I₁ I₂ I₃} :
      QueueIdealRel H v_bot I₁ I₃ →
      I₁ ⊆ I₂ → I₂ ⊆ I₃ →
      (I₁, mkQPeek u, I₂) ∈ (frontierGraph H).edges →
      QueueIdealRel H v_bot I₂ I₃
  | peek_skip_fail {v_bot I₁ I₂ I₃} :
      QueueIdealRel H v_bot I₁ I₃ →
      I₁ ⊆ I₂ → I₂ ⊆ I₃ →
      (I₁, mkQPeekFail, I₂) ∈ (frontierGraph H).edges →
      QueueIdealRel H v_bot I₂ I₃
  | deq_skip_val {v_bot u I₁ I₂ I₃} :
      QueueIdealRel H v_bot I₁ I₃ →
      I₁ ⊆ I₂ → I₂ ⊆ I₃ →
      (I₁, mkDeq u, I₂) ∈ (frontierGraph H).edges →
      QueueIdealRel H v_bot I₂ I₃
  | deq_skip_fail {v_bot I₁ I₂ I₃} :
      QueueIdealRel H v_bot I₁ I₃ →
      I₁ ⊆ I₂ → I₂ ⊆ I₃ →
      (I₁, mkDeqFail, I₂) ∈ (frontierGraph H).edges →
      QueueIdealRel H v_bot I₂ I₃

/-- Every derived pair `(I₁, I₂)` in `QueueIdealRel H v_bot` consists of ideals of `H` with
`I₁ ⊆ I₂`. -/
theorem QueueIdealRel.nodes_and_subset
    {H : History Id P QueueMethod (Option V) (QueueRet V)}
    {v_bot : Option V} {I₁ I₂ : Finset (Operation Id P QueueMethod (Option V) (QueueRet V))}
    (hr : QueueIdealRel H v_bot I₁ I₂) :
    I₁ ∈ (frontierGraph H).nodes ∧ I₂ ∈ (frontierGraph H).nodes ∧ I₁ ⊆ I₂ := by
  induction hr with
  | base =>
    have h0 : ∅ ∈ (frontierGraph H).nodes :=
      mem_frontierGraph_nodes.mpr (isFinsetIdeal_empty happensBefore H)
    exact ⟨h0, h0, Finset.Subset.refl _⟩
  | deq_fail _ he ih =>
    obtain ⟨_, heo, _⟩ := mem_frontierGraph_edges.mp he
    obtain ⟨_, hI₂, _, hmem⟩ := mem_idealEdges.mp heo
    exact ⟨ih.1, mem_frontierGraph_nodes.mpr hI₂, fun z hz ↦ (hmem z).mpr (Or.inr hz)⟩
  | peek_fail _ he ih =>
    obtain ⟨_, heo, _⟩ := mem_frontierGraph_edges.mp he
    obtain ⟨_, hI₂, _, hmem⟩ := mem_idealEdges.mp heo
    exact ⟨ih.1, mem_frontierGraph_nodes.mpr hI₂, fun z hz ↦ (hmem z).mpr (Or.inr hz)⟩
  | peek_front _ h12 h23 he ih =>
    exact ⟨ih.1, (frontierGraph H).target_mem _ he, h12.trans h23⟩
  | deq_front _ h12 h23 he ih =>
    exact ⟨ih.1, (frontierGraph H).target_mem _ he, h12.trans h23⟩
  | enq_defer _ h12 h23 he ih =>
    exact ⟨ih.1, (frontierGraph H).target_mem _ he, h12.trans h23⟩
  | enq_reg _ _ h23 he ih =>
    exact ⟨(frontierGraph H).target_mem _ he, ih.2.1, h23⟩
  | peek_skip_val _ _ h23 he ih =>
    exact ⟨(frontierGraph H).target_mem _ he, ih.2.1, h23⟩
  | peek_skip_fail _ _ h23 he ih =>
    exact ⟨(frontierGraph H).target_mem _ he, ih.2.1, h23⟩
  | deq_skip_val _ _ h23 he ih =>
    exact ⟨(frontierGraph H).target_mem _ he, ih.2.1, h23⟩
  | deq_skip_fail _ _ h23 he ih =>
    exact ⟨(frontierGraph H).target_mem _ he, ih.2.1, h23⟩

/-- Every non-`none` control value `v_bot = some v` in `QueueIdealRel H v_bot I₁ I₂` belongs to
`queueHistoryValues H`. -/
theorem QueueIdealRel.val_mem [DecidableEq V]
    {H : History Id P QueueMethod (Option V) (QueueRet V)}
    {v_bot : Option V} {I₁ I₂ : Finset (Operation Id P QueueMethod (Option V) (QueueRet V))}
    (hr : QueueIdealRel H v_bot I₁ I₂) :
    ∀ v, v_bot = some v → v ∈ queueHistoryValues H := by
  induction hr with
  | base | deq_fail _ _ | peek_fail _ _ | deq_front _ _ _ _ =>
    intro _ h; simp at h
  | peek_front _ _ _ _ ih | enq_defer _ _ _ _ ih | peek_skip_val _ _ _ _ ih
  | peek_skip_fail _ _ _ _ ih | deq_skip_val _ _ _ _ ih | deq_skip_fail _ _ _ _ ih =>
    exact ih
  | @enq_reg w _ _ _ _ _ _ he _ =>
    intro v hv
    simp only [Option.some.injEq] at hv
    subst hv
    obtain ⟨o, heo, habs⟩ := mem_frontierGraph_edges.mp he
    obtain ⟨_, hI₂, _, hmem⟩ := mem_idealEdges.mp heo
    have hoH : o ∈ H := (isFinsetIdeal_iff.mp hI₂).1 ((hmem o).mpr (Or.inl rfl))
    have harg : o.arg = some w := congrArg AbstractOp.arg habs
    exact mem_queueHistoryValues_iff.mpr ⟨o, hoH, Or.inl harg⟩

private def walkCastEq {Node α : Type*} {G : FinLabeledDigraph Node α} {s₁ s₂ t₁ t₂ : Node}
    (hs : s₁ = s₂) (ht : t₁ = t₂) (π : G.Walk s₁ t₁) : G.Walk s₂ t₂ :=
  hs ▸ ht ▸ π

private theorem walkCastEq_label {Node α : Type*} {G : FinLabeledDigraph Node α}
    {s₁ s₂ t₁ t₂ : Node} (hs : s₁ = s₂) (ht : t₁ = t₂) (π : G.Walk s₁ t₁) :
    (walkCastEq hs ht π).label = π.label := by
  subst hs ht; rfl

/-- **Lemma C.2 (Enabled-edge commutation)** (`app_queue_reachability.tex:6-11`):
if `(I₁, o, I₂) ∈ idealEdges happensBefore H` and `I₂ ⊆ I₃`, then for every walk
`π : (frontierGraph H).Walk I₁ I₃`, there exist words `u, v` such that
`π.label = u ++ [o.abs] ++ v` and a walk `π' : (frontierGraph H).Walk I₂ I₃` with
`π'.label = u ++ v`. -/
theorem lem_C_2_enabled_edge_commutation {M Arg Ret : Type*}
    {H : History Id P M Arg Ret}
    {I₁ I₂ I₃ : Finset (Operation Id P M Arg Ret)}
    {o : Operation Id P M Arg Ret}
    (he : (I₁, o, I₂) ∈ idealEdges happensBefore H)
    (hI₂₃ : I₂ ⊆ I₃)
    (π : (frontierGraph H).Walk I₁ I₃) :
    ∃ (u v : List (AbstractOp M Arg Ret)) (π' : (frontierGraph H).Walk I₂ I₃),
      π.label = u ++ [o.abs] ++ v ∧ π'.label = u ++ v := by
  classical
  obtain ⟨hI₁_id, hI₂_id, hoI₁, hI₂_mem⟩ := mem_idealEdges.mp he
  obtain ⟨_, ops, hnodup, hI₃_mem, hops_disj, hpair, hlbl⟩ := frontierWalk_to_ops π
  have hI₃_id : IsFinsetIdeal happensBefore H I₃ := mem_frontierGraph_nodes.mp π.target_mem
  have hI₃_sub : I₃ ⊆ H := (isFinsetIdeal_iff.mp hI₃_id).1
  have hoI₃ : o ∈ I₃ := hI₂₃ ((hI₂_mem o).mpr (Or.inl rfl))
  have ho_ops : o ∈ ops := by
    rcases (hI₃_mem o).mp hoI₃ with ho_in | ho_in
    · exact False.elim (hoI₁ ho_in)
    · exact ho_in
  obtain ⟨ops₁, ops₂, hops_eq⟩ := List.append_of_mem ho_ops
  subst hops_eq
  have hsub : (ops₁ ++ ops₂).Sublist (ops₁ ++ o :: ops₂) :=
    (List.Sublist.refl ops₁).append (List.sublist_cons_self o ops₂)
  have hnd' : (ops₁ ++ ops₂).Nodup := hnodup.sublist hsub
  have hpair' : List.Pairwise (fun x y ↦ ¬ happensBefore y x) (ops₁ ++ ops₂) :=
    hpair.sublist hsub
  have ho_not_rem : o ∉ ops₁ ++ ops₂ := by
    rw [List.nodup_append] at hnodup
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hnodup.2.2 o h1 o List.mem_cons_self rfl
    · exact (List.nodup_cons.mp hnodup.2.1).1 h2
  have hrem_in : ∀ z ∈ ops₁ ++ ops₂, z ∈ H ∧ z ∉ I₂ := by
    intro z hz
    have hz_orig : z ∈ ops₁ ++ o :: ops₂ := hsub.subset hz
    refine ⟨hI₃_sub ((hI₃_mem z).mpr (Or.inr hz_orig)), fun hzI₂ ↦ ?_⟩
    rcases (hI₂_mem z).mp hzI₂ with rfl | hzI₁
    · exact ho_not_rem hz
    · exact hops_disj z hz_orig hzI₁
  have hdown : ∀ x ∈ H, ∀ y ∈ ops₁ ++ ops₂,
      happensBefore x y → x ∈ I₂ ∨ x ∈ ops₁ ++ ops₂ := by
    intro x hx y hy hxy
    have hyI₃ : y ∈ I₃ := (hI₃_mem y).mpr (Or.inr (hsub.subset hy))
    have hxI₃ : x ∈ I₃ := (isFinsetIdeal_iff.mp hI₃_id).2 x hx y hyI₃ hxy
    rcases (hI₃_mem x).mp hxI₃ with hxI₁ | hx_ops
    · exact Or.inl ((hI₂_mem x).mpr (Or.inr hxI₁))
    · rcases List.mem_append.mp hx_ops with hx₁ | hx_cons
      · exact Or.inr (List.mem_append_left _ hx₁)
      · rcases List.mem_cons.mp hx_cons with rfl | hx₂
        · exact Or.inl ((hI₂_mem x).mpr (Or.inl rfl))
        · exact Or.inr (List.mem_append_right _ hx₂)
  obtain ⟨π₀, hlbl₀⟩ := ops_to_frontierWalk (ops₁ ++ ops₂) I₂ hI₂_id hnd' hrem_in hdown hpair'
  have hunion : I₂ ∪ (ops₁ ++ ops₂).toFinset = I₃ := by
    ext z
    simp only [Finset.mem_union, List.mem_toFinset, hI₂_mem z, hI₃_mem z, List.mem_append,
      List.mem_cons]
    tauto
  refine ⟨ops₁.map Operation.abs, ops₂.map Operation.abs, walkCastEq rfl hunion π₀, ?_, ?_⟩
  · simp [hlbl, List.append_assoc]
  · rw [walkCastEq_label, hlbl₀, List.map_append]

/-- Concurrency predicate between two operations: neither happens before the other. -/
@[expose]
def ConcurrentOps {M Arg Ret : Type*} (o₁ o₂ : Operation Id P M Arg Ret) : Prop :=
  ¬ happensBefore o₁ o₂ ∧ ¬ happensBefore o₂ o₁

/-- **Lemma C.3 (Sequence split)** (`app_queue_reachability.tex:59-67`):
in any `<_H`-compatible operation sequence containing `o :: (β ++ [o'])` where `o` and `o'` are
concurrent, `β` decomposes as `β = β₁ ++ β₂` such that every operation in `β₁` is concurrent with
`o` and every operation in `β₂` is concurrent with `o'`. -/
theorem lem_C_3_queue_sequence_split {M Arg Ret : Type*}
    {o o' : Operation Id P M Arg Ret} {β : List (Operation Id P M Arg Ret)}
    (hpair : List.Pairwise (fun x y ↦ ¬ happensBefore y x) (o :: (β ++ [o'])))
    (hconc : ConcurrentOps o o') :
    ∃ β₁ β₂ : List (Operation Id P M Arg Ret),
      β = β₁ ++ β₂ ∧
      (∀ x ∈ β₁, ConcurrentOps x o) ∧
      (∀ y ∈ β₂, ConcurrentOps y o') := by
  obtain ⟨_, hpair_rest⟩ := List.pairwise_cons.mp hpair
  have hno_cross : ∀ {p₁ p₂ : List (Operation Id P M Arg Ret)}
      {x y : Operation Id P M Arg Ret},
      β = p₁ ++ x :: p₂ → (y = x ∨ y ∈ p₂) →
      happensBefore o x → happensBefore y o' → False := by
    intro p₁ p₂ x y hβ hy hox hyo'
    have hyx : happensBefore y x := by
      rw [happensBefore_iff] at hox hyo' ⊢
      have hno_oo' : ¬ (o.res < o'.inv) := by simpa [happensBefore_iff] using hconc.1
      linarith
    rcases hy with rfl | hy_p₂
    · exact happensBefore_irrefl y hyx
    · have hp_split : List.Pairwise (fun a b ↦ ¬ happensBefore b a)
          (p₁ ++ (x :: (p₂ ++ [o']))) := by
        simpa [hβ, List.append_assoc] using hpair_rest
      have hp_x := (List.pairwise_cons.mp (List.pairwise_append.mp hp_split).2.1).1
      exact hp_x y (List.mem_append_left [o'] hy_p₂) hyx
  have hind : ∀ (l : List (Operation Id P M Arg Ret)),
      List.Pairwise (fun x y ↦ ¬ happensBefore y x) (o :: (l ++ [o'])) →
      (∀ p₁ x p₂ y, l = p₁ ++ x :: p₂ → (y = x ∨ y ∈ p₂) →
        happensBefore o x → ¬ happensBefore y o') →
      ∃ l₁ l₂, l = l₁ ++ l₂ ∧
        (∀ x ∈ l₁, ConcurrentOps x o) ∧ (∀ y ∈ l₂, ConcurrentOps y o') := by
    intro l
    induction l with
    | nil =>
      intro _ _
      exact ⟨[], [], rfl, fun _ h ↦ False.elim (List.not_mem_nil h),
        fun _ h ↦ False.elim (List.not_mem_nil h)⟩
    | cons z zs ih =>
      intro hp hnc
      obtain ⟨hp_head, hp_tail⟩ := List.pairwise_cons.mp hp
      obtain ⟨hp_z, hp_zs⟩ := List.pairwise_cons.mp hp_tail
      by_cases hoz : happensBefore o z
      · refine ⟨[], z :: zs, rfl, fun _ h ↦ False.elim (List.not_mem_nil h), fun y hy ↦ ?_⟩
        have hnot_yo' : ¬ happensBefore y o' := by
          rcases List.mem_cons.mp hy with rfl | hy_zs
          · exact hnc [] y zs y rfl (Or.inl rfl) hoz
          · exact hnc [] z zs y rfl (Or.inr hy_zs) hoz
        have hnot_o'y : ¬ happensBefore o' y := by
          rcases List.mem_cons.mp hy with rfl | hy_zs
          · exact hp_z o' (List.mem_append_right _ (List.mem_singleton.mpr rfl))
          · exact (List.pairwise_append.mp hp_zs).2.2 y hy_zs o' (List.mem_singleton.mpr rfl)
        exact ⟨hnot_yo', hnot_o'y⟩
      · have hp_rec : List.Pairwise (fun x y ↦ ¬ happensBefore y x) (o :: (zs ++ [o'])) :=
          List.pairwise_cons.mpr
            ⟨fun w hw ↦ hp_head w (List.mem_cons_of_mem z hw), hp_zs⟩
        have hnc_rec : ∀ p₁ x p₂ y, zs = p₁ ++ x :: p₂ → (y = x ∨ y ∈ p₂) →
            happensBefore o x → ¬ happensBefore y o' :=
          fun p₁ x p₂ y hzs hy hox ↦ hnc (z :: p₁) x p₂ y (by simp [hzs]) hy hox
        obtain ⟨l₁, l₂, hl_eq, hl₁, hl₂⟩ := ih hp_rec hnc_rec
        have hnot_zo : ¬ happensBefore z o := hp_head z List.mem_cons_self
        refine ⟨z :: l₁, l₂, by simp [hl_eq], fun x hx ↦ ?_, hl₂⟩
        rcases List.mem_cons.mp hx with rfl | hx₁
        · exact ⟨hnot_zo, hoz⟩
        · exact hl₁ x hx₁
  exact hind β hpair (fun p₁ x p₂ y hβ hy hox hyo' ↦ hno_cross hβ hy hox hyo')

/-- Reordering `pre ++ (e' :: (δ₁ ++ δ₂) ++ [e]) ++ post` to
`pre ++ (δ₁ ++ [e, e'] ++ δ₂) ++ post` preserves `List.Pairwise (fun x y ↦ ¬ happensBefore y x)`
when `ConcurrentOps e' e`, `∀ x ∈ δ₁, ConcurrentOps x e'`, and `∀ y ∈ δ₂, ConcurrentOps y e`. -/
private theorem pairwise_swap_enqueues {M Arg Ret : Type*}
    {pre δ₁ δ₂ post : List (Operation Id P M Arg Ret)}
    {e' e : Operation Id P M Arg Ret}
    (hpair : List.Pairwise (fun x y ↦ ¬ happensBefore y x)
      (pre ++ (e' :: (δ₁ ++ δ₂) ++ [e]) ++ post))
    (hee' : ConcurrentOps e' e)
    (hδ₁ : ∀ x ∈ δ₁, ConcurrentOps x e')
    (hδ₂ : ∀ y ∈ δ₂, ConcurrentOps y e) :
    List.Pairwise (fun x y ↦ ¬ happensBefore y x)
      (pre ++ (δ₁ ++ [e, e'] ++ δ₂) ++ post) := by
  have hmid_mem : ∀ z, z ∈ δ₁ ++ [e, e'] ++ δ₂ ↔ z ∈ e' :: (δ₁ ++ δ₂) ++ [e] := by
    intro z; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto
  rw [List.append_assoc, List.pairwise_append] at hpair ⊢
  obtain ⟨hp_pre, hp_rest, hrel_pre⟩ := hpair
  refine ⟨hp_pre, ?_, fun a ha b hb ↦ hrel_pre a ha b ?_⟩
  · rw [List.pairwise_append] at hp_rest ⊢
    obtain ⟨hp_seg, hp_post, hrel_post⟩ := hp_rest
    refine ⟨?_, hp_post, fun a ha b hb ↦ hrel_post a ((hmid_mem a).mp ha) b hb⟩
    simp only [List.cons_append] at hp_seg
    obtain ⟨he'_head, hp_after_e'⟩ := List.pairwise_cons.mp hp_seg
    rw [List.append_assoc, List.pairwise_append] at hp_after_e'
    obtain ⟨hp_δ₁, hp_δ₂e, hrel_δ₁_δ₂e⟩ := hp_after_e'
    rw [List.pairwise_append] at hp_δ₂e
    obtain ⟨hp_δ₂, _, _⟩ := hp_δ₂e
    rw [List.append_assoc, List.pairwise_append]
    refine ⟨hp_δ₁, ?_, ?_⟩
    · simp only [List.cons_append, List.nil_append, List.pairwise_cons]
      refine ⟨?_, ?_, hp_δ₂⟩
      · intro y hy
        rcases List.mem_cons.mp hy with hye' | hy₂
        · rw [hye']; exact hee'.1
        · exact (hδ₂ y hy₂).1
      · intro y hy₂
        exact he'_head y (List.mem_append_left [e] (List.mem_append_right δ₁ hy₂))
    · intro x hx₁ y hy
      simp only [List.cons_append, List.nil_append, List.mem_cons] at hy
      rcases hy with hye | hye' | hy₂
      · rw [hye]; exact hrel_δ₁_δ₂e x hx₁ e (List.mem_append_right δ₂ (List.mem_singleton.mpr rfl))
      · rw [hye']; exact (hδ₁ x hx₁).2
      · exact hrel_δ₁_δ₂e x hx₁ y (List.mem_append_left [e] hy₂)
  · rw [List.mem_append] at hb ⊢
    exact hb.imp_left (hmid_mem b).mp

/-- Reconstructing a full suffix `queueSpec V` run from its enqueue-free projection `nonEnq β`
whenever all failed operations occur strictly before the first enqueue of `β`. -/
private theorem queue_mtr_of_nonEnq_mtr :
    ∀ (β : List (QueueAlpha V)) (p s s_out : List V),
      (∀ x ∈ β, IsQueueAlpha x) →
      (queueSpec V).lts.MTr s (nonEnq β) s_out →
      (p ≠ [] → ∀ y ∈ β, isQueueFailOp y = false) →
      (∀ b₁ y b₂, β = b₁ ++ y :: b₂ → enqVals b₁ ≠ [] → isQueueFailOp y = false) →
      (queueSpec V).lts.MTr (p ++ s) β ((enqVals β).reverse ++ p ++ s_out) := by
  intro β
  induction β with
  | nil =>
    intro p s s_out _ hm _ _
    have hs : s = s_out := Cslib.LTS.MTr.nil_eq (queueSpec V).lts hm
    subst hs
    simp
  | cons op rest ih =>
    intro p s s_out hval hm_non hp_nf hbf
    have hop_q : IsQueueAlpha op := hval op List.mem_cons_self
    have hrest_q : ∀ x ∈ rest, IsQueueAlpha x :=
      fun x hx ↦ hval x (List.mem_cons_of_mem _ hx)
    have hp_nf_rest : p ≠ [] → ∀ y ∈ rest, isQueueFailOp y = false :=
      fun hp y hy ↦ hp_nf hp y (List.mem_cons_of_mem _ hy)
    have hbf_rest : ∀ b₁ y b₂, rest = b₁ ++ y :: b₂ → enqVals b₁ ≠ [] →
        isQueueFailOp y = false := by
      intro b₁ y b₂ hrest he_ne
      refine hbf (op :: b₁) y b₂ (by simp [hrest]) ?_
      intro hnil
      have h1 : enqVals (op :: b₁) = enqVals [op] ++ enqVals b₁ :=
        enqVals_append [op] b₁
      rw [hnil] at h1
      exact he_ne (List.append_eq_nil_iff.mp h1.symm).2
    rcases hop_q with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ | rfl | rfl
    · have hnon : nonEnq (mkEnq u :: rest) = nonEnq rest := by simp
      rw [hnon] at hm_non
      have hall_nf : u :: p ≠ [] → ∀ y ∈ rest, isQueueFailOp y = false := by
        intro _ y hy
        obtain ⟨r₁, r₂, hrest_eq⟩ := List.append_of_mem hy
        exact hbf (mkEnq u :: r₁) y r₂ (by simp [hrest_eq]) (by simp)
      have hm_rest := ih (u :: p) s s_out hrest_q hm_non hall_nf hbf_rest
      have hstep : (queueSpec V).lts.Tr (p ++ s) (mkEnq u) ((u :: p) ++ s) := rfl
      have heq_end : (enqVals rest).reverse ++ (u :: p) ++ s_out =
          (enqVals (mkEnq u :: rest)).reverse ++ p ++ s_out := by
        simp [List.append_assoc]
      rw [heq_end] at hm_rest
      exact .stepL hstep hm_rest
    · have hnon : nonEnq (mkDeq u :: rest) = mkDeq u :: nonEnq rest := by simp
      rw [hnon] at hm_non
      cases hm_non with
      | @stepL _ _ s₁ _ _ htr hm_rest_non =>
        have hs_eq : s = s₁ ++ [u] := htr
        have hstep : (queueSpec V).lts.Tr (p ++ s) (mkDeq u) (p ++ s₁) := by
          change p ++ s = (p ++ s₁) ++ [u]
          rw [hs_eq, List.append_assoc]
        have hm_rest := ih p s₁ s_out hrest_q hm_rest_non hp_nf_rest hbf_rest
        have henq : enqVals (mkDeq u :: rest) = enqVals rest := by simp
        rw [henq]
        exact .stepL hstep hm_rest
    · have hnon : nonEnq (mkQPeek u :: rest) = mkQPeek u :: nonEnq rest := by simp
      rw [hnon] at hm_non
      cases hm_non with
      | @stepL _ _ s₁ _ _ htr hm_rest_non =>
        rcases htr with ⟨hs₁, s'', hs''⟩
        rw [hs₁] at hm_rest_non
        have hstep : (queueSpec V).lts.Tr (p ++ s) (mkQPeek u) (p ++ s) :=
          ⟨rfl, p ++ s'', by rw [hs'', List.append_assoc]⟩
        have hm_rest := ih p s s_out hrest_q hm_rest_non hp_nf_rest hbf_rest
        have henq : enqVals (mkQPeek u :: rest) = enqVals rest := by simp
        rw [henq]
        exact .stepL hstep hm_rest
    · have hp_nil : p = [] := by
        by_contra hne
        have := hp_nf hne mkDeqFail List.mem_cons_self
        simp at this
      subst hp_nil
      have hnon : nonEnq (mkDeqFail :: rest) = mkDeqFail :: nonEnq rest := by simp
      rw [hnon] at hm_non
      cases hm_non with
      | @stepL _ _ s₁ _ _ htr hm_rest_non =>
        rcases htr with ⟨hs0, hs₁0⟩
        rw [hs₁0] at hm_rest_non
        have hstep0 : (queueSpec V).lts.Tr ([] ++ s) mkDeqFail [] := ⟨by simpa using hs0, rfl⟩
        have hm_rest := ih [] [] s_out hrest_q hm_rest_non (fun h ↦ False.elim (h rfl)) hbf_rest
        have henq : enqVals (mkDeqFail :: rest) = enqVals rest := by simp
        rw [henq]
        exact .stepL hstep0 hm_rest
    · have hp_nil : p = [] := by
        by_contra hne
        have := hp_nf hne mkQPeekFail List.mem_cons_self
        simp at this
      subst hp_nil
      have hnon : nonEnq (mkQPeekFail :: rest) = mkQPeekFail :: nonEnq rest := by simp
      rw [hnon] at hm_non
      cases hm_non with
      | @stepL _ _ s₁ _ _ htr hm_rest_non =>
        rcases htr with ⟨hs0, hs₁0⟩
        rw [hs₁0] at hm_rest_non
        have hstep0 : (queueSpec V).lts.Tr ([] ++ s) mkQPeekFail [] := ⟨by simpa using hs0, rfl⟩
        have hm_rest := ih [] [] s_out hrest_q hm_rest_non (fun h ↦ False.elim (h rfl)) hbf_rest
        have henq : enqVals (mkQPeekFail :: rest) = enqVals rest := by simp
        rw [henq]
        exact .stepL hstep0 hm_rest

/-- In any suffix run `s_α →^β s_end` with `s_α →^(nonEnq β) (optToList v_bot)`, no failed
operation can occur after any enqueue operation in `β`. -/
private theorem no_fail_after_enq_of_mtr {v_bot : Option V} {s_α s_end : List V}
    {β : List (QueueAlpha V)}
    (hm_β : (queueSpec V).lts.MTr s_α β s_end)
    (hm_non : (queueSpec V).lts.MTr s_α (nonEnq β) (optToList v_bot)) :
    ∀ b₁ y b₂, β = b₁ ++ y :: b₂ → enqVals b₁ ≠ [] → isQueueFailOp y = false := by
  intro b₁ y b₂ hβ henq_ne
  rw [hβ] at hm_β hm_non
  obtain ⟨s_mid, hm_b₁, hm_yb₂⟩ := hm_β.split
  have hfifo₁ := queue_mtr_fifo hm_b₁
  have hfifo_non := queue_mtr_fifo hm_non
  rw [enqVals_nonEnq_eq_nil, List.append_nil, deqVals_nonEnq_eq] at hfifo_non
  have hlen₁ := congrArg List.length hfifo₁
  have hlen_non := congrArg List.length hfifo_non
  simp only [List.length_append, List.length_reverse, deqVals_append] at hlen₁ hlen_non
  have henq_pos : 1 ≤ (enqVals b₁).length := List.length_pos_iff_ne_nil.mpr henq_ne
  have hmid_pos : 1 ≤ s_mid.length := by omega
  cases hm_yb₂ with
  | @stepL _ _ s_next _ _ htr_y _ =>
    rw [queueSpec_tr_iff] at htr_y
    rcases y with ⟨m, arg, ret⟩
    cases m <;> cases arg <;> cases ret <;> try exact False.elim htr_y
    · rfl
    · exfalso; rw [htr_y.1] at hmid_pos; simp at hmid_pos
    · rfl
    · exfalso; rw [htr_y.1] at hmid_pos; simp at hmid_pos
    · rfl

/-- Witness invariant for **Lemma C.4** (`app_queue_reachability.tex:80-99`). -/
@[expose]
def QueueIdealWitness (H : History Id P QueueMethod (Option V) (QueueRet V))
    (v_bot : Option V)
    (I₁ I₂ : Finset (Operation Id P QueueMethod (Option V) (QueueRet V))) : Prop :=
  I₁ ∈ (frontierGraph H).nodes ∧
  I₂ ∈ (frontierGraph H).nodes ∧
  I₁ ⊆ I₂ ∧
  ∃ (ops_α ops_β : List (Operation Id P QueueMethod (Option V) (QueueRet V)))
    (s_α s_end : List V),
    (ops_α ++ ops_β).Nodup ∧
    (∀ z, z ∈ I₂ ↔ z ∈ ops_α ++ ops_β) ∧
    List.Pairwise (fun x y ↦ ¬ happensBefore y x) (ops_α ++ ops_β) ∧
    (∀ o, (o ∈ ops_α ∧ isEnqOp o.abs = true) ↔ (o ∈ I₁ ∧ isEnqOp o.abs = true)) ∧
    (queueSpec V).lts.MTr [] (ops_α.map Operation.abs) s_α ∧
    (queueSpec V).lts.MTr s_α (ops_β.map Operation.abs) s_end ∧
    (queueSpec V).lts.MTr s_α (nonEnq (ops_β.map Operation.abs)) (optToList v_bot) ∧
    s_end = (enqVals (ops_β.map Operation.abs)).reverse ++ optToList v_bot

/-- Extending a `QueueIdealWitness` by a single enabled frontier-graph edge `(I₂, a, I₃)` at the
end of `ops_β`. -/
private theorem extend_witness_right
    {H : History Id P QueueMethod (Option V) (QueueRet V)}
    {I₁ I₂ I₃ : Finset (Operation Id P QueueMethod (Option V) (QueueRet V))}
    {ops_α ops_β : List (Operation Id P QueueMethod (Option V) (QueueRet V))}
    {a : QueueAlpha V}
    (hI₁₂ : I₁ ⊆ I₂)
    (he : (I₂, a, I₃) ∈ (frontierGraph H).edges)
    (hnd : (ops_α ++ ops_β).Nodup)
    (hmem₂ : ∀ z, z ∈ I₂ ↔ z ∈ ops_α ++ ops_β)
    (hpair : List.Pairwise (fun x y ↦ ¬ happensBefore y x) (ops_α ++ ops_β))
    (henq_I₁ : ∀ o, (o ∈ ops_α ∧ isEnqOp o.abs = true) ↔ (o ∈ I₁ ∧ isEnqOp o.abs = true)) :
    ∃ o : Operation Id P QueueMethod (Option V) (QueueRet V),
      o.abs = a ∧ o ∉ I₂ ∧ I₃ ∈ (frontierGraph H).nodes ∧ I₁ ⊆ I₃ ∧
      (ops_α ++ (ops_β ++ [o])).Nodup ∧
      (∀ z, z ∈ I₃ ↔ z ∈ ops_α ++ (ops_β ++ [o])) ∧
      List.Pairwise (fun x y ↦ ¬ happensBefore y x) (ops_α ++ (ops_β ++ [o])) ∧
      (∀ z, (z ∈ ops_α ∧ isEnqOp z.abs = true) ↔ (z ∈ I₁ ∧ isEnqOp z.abs = true)) := by
  obtain ⟨o, heo, habs⟩ := mem_frontierGraph_edges.mp he
  obtain ⟨hI₂_id, hI₃_id, hoI₂, hI₃_mem⟩ := mem_idealEdges.mp heo
  have hI₂₃ : I₂ ⊆ I₃ := fun z hz ↦ (hI₃_mem z).mpr (Or.inr hz)
  have ho_not_ops : o ∉ ops_α ++ ops_β := fun h ↦ hoI₂ ((hmem₂ o).mpr h)
  have hnd' : (ops_α ++ (ops_β ++ [o])).Nodup := by
    rw [← List.append_assoc]
    exact hnd.append (List.nodup_singleton o) (fun z hz₁ hz₂ ↦ by
      simp only [List.mem_singleton] at hz₂; rw [hz₂] at hz₁; exact ho_not_ops hz₁)
  have hmem₃ : ∀ z, z ∈ I₃ ↔ z ∈ ops_α ++ (ops_β ++ [o]) := by
    intro z
    rw [hI₃_mem z, hmem₂ z]
    simp only [List.mem_append, List.mem_singleton]
    tauto
  have hpair' : List.Pairwise (fun x y ↦ ¬ happensBefore y x) (ops_α ++ (ops_β ++ [o])) := by
    rw [← List.append_assoc, List.pairwise_append]
    refine ⟨hpair, List.pairwise_singleton _ o, fun x hx y hy ↦ ?_⟩
    simp only [List.mem_singleton] at hy
    rw [hy]
    intro hox
    have hxI₂ : x ∈ I₂ := (hmem₂ x).mpr hx
    have hoH : o ∈ H := (isFinsetIdeal_iff.mp hI₃_id).1 ((hI₃_mem o).mpr (Or.inl rfl))
    exact hoI₂ ((isFinsetIdeal_iff.mp hI₂_id).2 o hoH x hxI₂ hox)
  exact ⟨o, habs, hoI₂, mem_frontierGraph_nodes.mpr hI₃_id, hI₁₂.trans hI₂₃, hnd', hmem₃, hpair',
    henq_I₁⟩

private theorem take_append_singleton {α : Type*} (l₁ : List α) (y : α) (l₂ : List α) :
    List.take (l₁.length + 1) (l₁ ++ y :: l₂) = l₁ ++ [y] := by
  induction l₁ with
  | nil => rfl
  | cons z zs ih => exact congrArg (z :: ·) ih

/-- Core induction for **Lemma C.4**
(`QueueIdealRel H v_bot I₁ I₂ → QueueIdealWitness H v_bot I₁ I₂`). -/
theorem queueIdealWitness_of_rel
    {H : History Id P QueueMethod (Option V) (QueueRet V)}
    {v_bot : Option V} {I₁ I₂ : Finset (Operation Id P QueueMethod (Option V) (QueueRet V))}
    (hr : QueueIdealRel H v_bot I₁ I₂) :
    QueueIdealWitness H v_bot I₁ I₂ := by
  induction hr with
  | base =>
    have h0 : ∅ ∈ (frontierGraph H).nodes :=
      mem_frontierGraph_nodes.mpr (isFinsetIdeal_empty happensBefore H)
    exact ⟨h0, h0, Finset.Subset.refl _, [], [], [], [], List.nodup_nil,
      by simp, List.Pairwise.nil, by simp, .refl, .refl, .refl, rfl⟩
  | @deq_fail I₁ I₂ _ he ih =>
    obtain ⟨hI₁_n, _, _, ops_α, ops_β, s_α, s_end, hnd, hmem₁, hpair, henq₁,
      hm_α, hm_β, hm_non, hs_end⟩ := ih
    obtain ⟨o, habs, _, hI₂_n, hI₁₂, hnd', hmem₂, hpair', henq'⟩ :=
      extend_witness_right (Finset.Subset.refl I₁) he hnd hmem₁ hpair henq₁
    have hno_enq_β : enqVals (ops_β.map Operation.abs) = [] := by
      rw [enqVals_eq_nil_iff]
      intro a ha
      obtain ⟨z, hz_β, rfl⟩ := List.mem_map.mp ha
      by_cases hez : isEnqOp z.abs = true
      · have hzI₁ : z ∈ I₁ := (hmem₁ z).mpr (List.mem_append_right _ hz_β)
        have hz_α : z ∈ ops_α := ((henq₁ z).mpr ⟨hzI₁, hez⟩).1
        rw [List.nodup_append] at hnd
        exact False.elim (hnd.2.2 z hz_α z hz_β rfl)
      · exact Bool.eq_false_iff.mpr hez
    rw [hno_enq_β] at hs_end
    simp only [List.reverse_nil, optToList_none, List.nil_append] at hs_end
    subst hs_end
    have hstep : (queueSpec V).lts.MTr [] [mkDeqFail] [] := .stepL ⟨rfl, rfl⟩ .refl
    refine ⟨hI₁_n, hI₂_n, hI₁₂, ops_α, ops_β ++ [o], s_α, [], hnd', hmem₂, hpair', henq', hm_α,
      ?_, ?_, ?_⟩
    · rw [List.map_append, List.map_singleton, habs]
      exact hm_β.comp (queueSpec V).lts hstep
    · rw [List.map_append, List.map_singleton, habs, nonEnq_append]
      have h1 : nonEnq ([mkDeqFail] : List (QueueAlpha V)) = [mkDeqFail] := by simp
      rw [h1]
      exact hm_non.comp (queueSpec V).lts hstep
    · rw [List.map_append, List.map_singleton, habs, enqVals_append, hno_enq_β]
      simp
  | @peek_fail I₁ I₂ _ he ih =>
    obtain ⟨hI₁_n, _, _, ops_α, ops_β, s_α, s_end, hnd, hmem₁, hpair, henq₁,
      hm_α, hm_β, hm_non, hs_end⟩ := ih
    obtain ⟨o, habs, _, hI₂_n, hI₁₂, hnd', hmem₂, hpair', henq'⟩ :=
      extend_witness_right (Finset.Subset.refl I₁) he hnd hmem₁ hpair henq₁
    have hno_enq_β : enqVals (ops_β.map Operation.abs) = [] := by
      rw [enqVals_eq_nil_iff]
      intro a ha
      obtain ⟨z, hz_β, rfl⟩ := List.mem_map.mp ha
      by_cases hez : isEnqOp z.abs = true
      · have hzI₁ : z ∈ I₁ := (hmem₁ z).mpr (List.mem_append_right _ hz_β)
        have hz_α : z ∈ ops_α := ((henq₁ z).mpr ⟨hzI₁, hez⟩).1
        rw [List.nodup_append] at hnd
        exact False.elim (hnd.2.2 z hz_α z hz_β rfl)
      · exact Bool.eq_false_iff.mpr hez
    rw [hno_enq_β] at hs_end
    simp only [List.reverse_nil, optToList_none, List.nil_append] at hs_end
    subst hs_end
    have hstep : (queueSpec V).lts.MTr [] [mkQPeekFail] [] := .stepL ⟨rfl, rfl⟩ .refl
    refine ⟨hI₁_n, hI₂_n, hI₁₂, ops_α, ops_β ++ [o], s_α, [], hnd', hmem₂, hpair', henq', hm_α,
      ?_, ?_, ?_⟩
    · rw [List.map_append, List.map_singleton, habs]
      exact hm_β.comp (queueSpec V).lts hstep
    · rw [List.map_append, List.map_singleton, habs, nonEnq_append]
      have h1 : nonEnq ([mkQPeekFail] : List (QueueAlpha V)) = [mkQPeekFail] := by simp
      rw [h1]
      exact hm_non.comp (queueSpec V).lts hstep
    · rw [List.map_append, List.map_singleton, habs, enqVals_append, hno_enq_β]
      simp
  | @peek_front v I₁ I₂ I₃ _ h12 _ he ih =>
    obtain ⟨hI₁_n, _, _, ops_α, ops_β, s_α, s_end, hnd, hmem₂, hpair, henq₁,
      hm_α, hm_β, hm_non, hs_end⟩ := ih
    obtain ⟨o, habs, _, hI₃_n, hI₁₃, hnd', hmem₃, hpair', henq'⟩ :=
      extend_witness_right h12 he hnd hmem₂ hpair henq₁
    have hstep_end : (queueSpec V).lts.MTr s_end [mkQPeek v] s_end :=
      .stepL ⟨rfl, (enqVals (ops_β.map Operation.abs)).reverse, hs_end⟩ .refl
    have hstep_v : (queueSpec V).lts.MTr [v] [mkQPeek v] [v] :=
      .stepL ⟨rfl, [], rfl⟩ .refl
    refine ⟨hI₁_n, hI₃_n, hI₁₃, ops_α, ops_β ++ [o], s_α, s_end, hnd', hmem₃, hpair', henq', hm_α,
      ?_, ?_, ?_⟩
    · rw [List.map_append, List.map_singleton, habs]
      exact hm_β.comp (queueSpec V).lts hstep_end
    · rw [List.map_append, List.map_singleton, habs, nonEnq_append]
      have h1 : nonEnq ([mkQPeek v] : List (QueueAlpha V)) = [mkQPeek v] := by simp
      rw [h1]
      exact hm_non.comp (queueSpec V).lts hstep_v
    · rw [List.map_append, List.map_singleton, habs, enqVals_append]
      simpa using hs_end
  | @deq_front v I₁ I₂ I₃ _ h12 _ he ih =>
    obtain ⟨hI₁_n, _, _, ops_α, ops_β, s_α, s_end, hnd, hmem₂, hpair, henq₁,
      hm_α, hm_β, hm_non, hs_end⟩ := ih
    obtain ⟨o, habs, _, hI₃_n, hI₁₃, hnd', hmem₃, hpair', henq'⟩ :=
      extend_witness_right h12 he hnd hmem₂ hpair henq₁
    have hstep_end : (queueSpec V).lts.MTr s_end [mkDeq v]
        (enqVals (ops_β.map Operation.abs)).reverse :=
      .stepL hs_end .refl
    have htr_v : (queueSpec V).lts.Tr [v] (mkDeq v) [] := rfl
    have hstep_v : (queueSpec V).lts.MTr [v] [mkDeq v] [] := .stepL htr_v .refl
    refine ⟨hI₁_n, hI₃_n, hI₁₃, ops_α, ops_β ++ [o], s_α,
      (enqVals (ops_β.map Operation.abs)).reverse, hnd', hmem₃, hpair', henq', hm_α, ?_, ?_, ?_⟩
    · rw [List.map_append, List.map_singleton, habs]
      exact hm_β.comp (queueSpec V).lts hstep_end
    · rw [List.map_append, List.map_singleton, habs, nonEnq_append]
      have h1 : nonEnq ([mkDeq v] : List (QueueAlpha V)) = [mkDeq v] := by simp
      rw [h1]
      exact hm_non.comp (queueSpec V).lts hstep_v
    · rw [List.map_append, List.map_singleton, habs, enqVals_append]
      simp
  | @enq_defer v_bot v I₁ I₂ I₃ _ h12 _ he ih =>
    obtain ⟨hI₁_n, _, _, ops_α, ops_β, s_α, s_end, hnd, hmem₂, hpair, henq₁,
      hm_α, hm_β, hm_non, hs_end⟩ := ih
    obtain ⟨o, habs, _, hI₃_n, hI₁₃, hnd', hmem₃, hpair', henq'⟩ :=
      extend_witness_right h12 he hnd hmem₂ hpair henq₁
    have hstep_end : (queueSpec V).lts.MTr s_end [mkEnq v] (v :: s_end) := .stepL rfl .refl
    refine ⟨hI₁_n, hI₃_n, hI₁₃, ops_α, ops_β ++ [o], s_α, v :: s_end, hnd', hmem₃, hpair', henq',
      hm_α, ?_, ?_, ?_⟩
    · rw [List.map_append, List.map_singleton, habs]
      exact hm_β.comp (queueSpec V).lts hstep_end
    · rw [List.map_append, List.map_singleton, habs, nonEnq_append]
      have h1 : nonEnq ([mkEnq v] : List (QueueAlpha V)) = [] := by simp
      rwa [h1, List.append_nil]
    · rw [List.map_append, List.map_singleton, habs, enqVals_append]
      have h1 : enqVals ([mkEnq v] : List (QueueAlpha V)) = [v] := by simp
      rw [h1, List.reverse_append, List.reverse_singleton, List.singleton_append, hs_end,
        List.cons_append]
  | @peek_skip_val v_bot u I₁ I₂ I₃ _ _ h23 he ih =>
    obtain ⟨_, hI₃_n, _, ops_α, ops_β, s_α, s_end, hnd, hmem₃, hpair, henq₁,
      hm_α, hm_β, hm_non, hs_end⟩ := ih
    obtain ⟨o, heo, habs⟩ := mem_frontierGraph_edges.mp he
    obtain ⟨_, hI₂_id, _, hI₂_mem⟩ := mem_idealEdges.mp heo
    refine ⟨mem_frontierGraph_nodes.mpr hI₂_id, hI₃_n, h23, ops_α, ops_β, s_α, s_end,
      hnd, hmem₃, hpair, fun z ↦ ?_, hm_α, hm_β, hm_non, hs_end⟩
    rw [henq₁ z, hI₂_mem z]
    have hno : isEnqOp o.abs = false := by rw [habs]; rfl
    constructor
    · rintro ⟨hz₁, hez⟩; exact ⟨Or.inr hz₁, hez⟩
    · rintro ⟨rfl | hz₁, hez⟩
      · rw [hno] at hez; simp at hez
      · exact ⟨hz₁, hez⟩
  | @peek_skip_fail v_bot I₁ I₂ I₃ _ _ h23 he ih =>
    obtain ⟨_, hI₃_n, _, ops_α, ops_β, s_α, s_end, hnd, hmem₃, hpair, henq₁,
      hm_α, hm_β, hm_non, hs_end⟩ := ih
    obtain ⟨o, heo, habs⟩ := mem_frontierGraph_edges.mp he
    obtain ⟨_, hI₂_id, _, hI₂_mem⟩ := mem_idealEdges.mp heo
    refine ⟨mem_frontierGraph_nodes.mpr hI₂_id, hI₃_n, h23, ops_α, ops_β, s_α, s_end,
      hnd, hmem₃, hpair, fun z ↦ ?_, hm_α, hm_β, hm_non, hs_end⟩
    rw [henq₁ z, hI₂_mem z]
    have hno : isEnqOp o.abs = false := by rw [habs]; rfl
    constructor
    · rintro ⟨hz₁, hez⟩; exact ⟨Or.inr hz₁, hez⟩
    · rintro ⟨rfl | hz₁, hez⟩
      · rw [hno] at hez; simp at hez
      · exact ⟨hz₁, hez⟩
  | @deq_skip_val v_bot u I₁ I₂ I₃ _ _ h23 he ih =>
    obtain ⟨_, hI₃_n, _, ops_α, ops_β, s_α, s_end, hnd, hmem₃, hpair, henq₁,
      hm_α, hm_β, hm_non, hs_end⟩ := ih
    obtain ⟨o, heo, habs⟩ := mem_frontierGraph_edges.mp he
    obtain ⟨_, hI₂_id, _, hI₂_mem⟩ := mem_idealEdges.mp heo
    refine ⟨mem_frontierGraph_nodes.mpr hI₂_id, hI₃_n, h23, ops_α, ops_β, s_α, s_end,
      hnd, hmem₃, hpair, fun z ↦ ?_, hm_α, hm_β, hm_non, hs_end⟩
    rw [henq₁ z, hI₂_mem z]
    have hno : isEnqOp o.abs = false := by rw [habs]; rfl
    constructor
    · rintro ⟨hz₁, hez⟩; exact ⟨Or.inr hz₁, hez⟩
    · rintro ⟨rfl | hz₁, hez⟩
      · rw [hno] at hez; simp at hez
      · exact ⟨hz₁, hez⟩
  | @deq_skip_fail v_bot I₁ I₂ I₃ _ _ h23 he ih =>
    obtain ⟨_, hI₃_n, _, ops_α, ops_β, s_α, s_end, hnd, hmem₃, hpair, henq₁,
      hm_α, hm_β, hm_non, hs_end⟩ := ih
    obtain ⟨o, heo, habs⟩ := mem_frontierGraph_edges.mp he
    obtain ⟨_, hI₂_id, _, hI₂_mem⟩ := mem_idealEdges.mp heo
    refine ⟨mem_frontierGraph_nodes.mpr hI₂_id, hI₃_n, h23, ops_α, ops_β, s_α, s_end,
      hnd, hmem₃, hpair, fun z ↦ ?_, hm_α, hm_β, hm_non, hs_end⟩
    rw [henq₁ z, hI₂_mem z]
    have hno : isEnqOp o.abs = false := by rw [habs]; rfl
    constructor
    · rintro ⟨hz₁, hez⟩; exact ⟨Or.inr hz₁, hez⟩
    · rintro ⟨rfl | hz₁, hez⟩
      · rw [hno] at hez; simp at hez
      · exact ⟨hz₁, hez⟩
  | @enq_reg v I₁ I₂ I₃ _ _ h23 he ih =>
    obtain ⟨_, hI₃_n, _, ops_α, ops_β, s_α, s_end, hnd, hmem₃, hpair, henq₁,
      hm_α, hm_β, hm_non, hs_end⟩ := ih
    obtain ⟨e, heo, habs_e⟩ := mem_frontierGraph_edges.mp he
    obtain ⟨_, hI₂_id, he_not_I₁, hI₂_mem⟩ := mem_idealEdges.mp heo
    have hI₃_sub : I₃ ⊆ H := (isFinsetIdeal_iff.mp (mem_frontierGraph_nodes.mp hI₃_n)).1
    have he_enq : isEnqOp e.abs = true := by rw [habs_e]; rfl
    have he_preds_in_I₁ : ∀ x ∈ H, happensBefore x e → x ∈ I₁ := by
      intro x hx hxe
      have heI₂ : e ∈ I₂ := (hI₂_mem e).mpr (Or.inl rfl)
      have hxI₂ : x ∈ I₂ := (isFinsetIdeal_iff.mp hI₂_id).2 x hx e heI₂ hxe
      rcases (hI₂_mem x).mp hxI₂ with rfl | hxI₁
      · exact False.elim (happensBefore_irrefl _ hxe)
      · exact hxI₁
    have he_in_I₃ : e ∈ I₃ := h23 ((hI₂_mem e).mpr (Or.inl rfl))
    have he_not_α : e ∉ ops_α := fun h ↦ he_not_I₁ ((henq₁ e).mp ⟨h, he_enq⟩).1
    have he_in_β : e ∈ ops_β := by
      rcases List.mem_append.mp ((hmem₃ e).mp he_in_I₃) with hα | hβ
      · exact False.elim (he_not_α hα)
      · exact hβ
    obtain ⟨b_pre₀, b_post₀, hβ_split₀⟩ := List.append_of_mem he_in_β
    have hcommute : ∀ (cnt : ℕ)
        (b_pre b_post : List (Operation Id P QueueMethod (Option V) (QueueRet V)))
        (s_end' : List V),
        (b_pre.filter fun z ↦ isEnqOp z.abs).length = cnt →
        (ops_α ++ (b_pre ++ e :: b_post)).Nodup →
        (∀ z, z ∈ I₃ ↔ z ∈ ops_α ++ (b_pre ++ e :: b_post)) →
        List.Pairwise (fun x y ↦ ¬ happensBefore y x) (ops_α ++ (b_pre ++ e :: b_post)) →
        (queueSpec V).lts.MTr s_α ((b_pre ++ e :: b_post).map Operation.abs) s_end' →
        (queueSpec V).lts.MTr s_α (nonEnq ((b_pre ++ e :: b_post).map Operation.abs)) [] →
        s_end' = (enqVals ((b_pre ++ e :: b_post).map Operation.abs)).reverse →
        QueueIdealWitness H (some v) I₂ I₃ := by
      intro cnt
      induction cnt using Nat.strong_induction_on with
      | ind cnt ih_cnt =>
        intro b_pre b_post s_end' hcnt hnd_c hmem_c hpair_c hm_β_c hm_non_c hs_end_c
        by_cases hcnt0 : cnt = 0
        · rw [hcnt0] at hcnt
          have hb_pre_no_enq : ∀ z ∈ b_pre, isEnqOp z.abs = false := by
            intro z hz
            by_contra htrue
            have htr : isEnqOp z.abs = true := Bool.eq_true_of_not_eq_false htrue
            have hmem_f : z ∈ b_pre.filter (fun w ↦ isEnqOp w.abs) :=
              List.mem_filter.mpr ⟨hz, htr⟩
            have hpos := List.length_pos_of_mem hmem_f
            omega
          let ops_α' := ops_α ++ b_pre ++ [e]
          let ops_β' := b_post
          have hall_eq : ops_α' ++ ops_β' = ops_α ++ (b_pre ++ e :: b_post) := by
            simp [ops_α', ops_β', List.append_assoc]
          have hnon_pre : nonEnq (b_pre.map Operation.abs) = b_pre.map Operation.abs := by
            rw [nonEnq_eq_self_iff]
            intro a ha
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
            exact hb_pre_no_enq z hz
          have henq_pre : enqVals (b_pre.map Operation.abs) = [] := by
            rw [enqVals_eq_nil_iff]
            intro a ha
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
            exact hb_pre_no_enq z hz
          have hm_β_orig := hm_β_c
          have hm_non_orig :
              (queueSpec V).lts.MTr s_α
                (nonEnq ((b_pre ++ e :: b_post).map Operation.abs)) (optToList none) :=
            hm_non_c
          have hnf := no_fail_after_enq_of_mtr hm_β_orig hm_non_orig
          have hmap_split : (b_pre ++ e :: b_post).map Operation.abs =
              b_pre.map Operation.abs ++ (mkEnq v :: b_post.map Operation.abs) := by
            simp [habs_e]
          rw [hmap_split] at hm_β_c
          obtain ⟨s_pre, hm_pre, hm_e_post⟩ := hm_β_c.split
          cases hm_e_post with
          | @stepL _ _ s_after_e _ _ htr_e hm_post =>
            have hs_after : s_after_e = v :: s_pre := htr_e
            rw [hs_after] at hm_post
            have hnon_split : nonEnq ((b_pre ++ e :: b_post).map Operation.abs) =
                b_pre.map Operation.abs ++ nonEnq (b_post.map Operation.abs) := by
              rw [hmap_split, nonEnq_append, hnon_pre]
              simp
            rw [hnon_split] at hm_non_c
            obtain ⟨s_pre₂, hm_pre₂, hm_post_non⟩ := hm_non_c.split
            have hsp_eq : s_pre₂ = s_pre :=
              Cslib.LTS.Deterministic.eq_of_mTr hm_pre₂ hm_pre
            rw [hsp_eq] at hm_post_non
            have hno_fail_post : ∀ y ∈ b_post.map Operation.abs, isQueueFailOp y = false := by
              intro y hy
              obtain ⟨r₁, r₂, hr_eq⟩ := List.append_of_mem hy
              refine hnf (b_pre.map Operation.abs ++ [mkEnq v] ++ r₁) y r₂ ?_ ?_
              · simp [hmap_split, hr_eq, List.append_assoc]
              · simp
            have hnon_no_enq : ∀ y ∈ nonEnq (b_post.map Operation.abs), isEnqOp y = false :=
              enqVals_eq_nil_iff.mp (enqVals_nonEnq_eq_nil _)
            have hnon_no_fail : ∀ y ∈ nonEnq (b_post.map Operation.abs),
                isQueueFailOp y = false :=
              fun y hy ↦ hno_fail_post y (mem_of_mem_nonEnq hy)
            have hm_post_v :=
              queue_mtr_prepend_of_no_enq_no_fail [v] hm_post_non hnon_no_enq hnon_no_fail
            simp only [List.singleton_append, List.append_nil] at hm_post_v
            have hm_α' : (queueSpec V).lts.MTr [] (ops_α'.map Operation.abs) (v :: s_pre) := by
              have hmap_α' : ops_α'.map Operation.abs =
                  ops_α.map Operation.abs ++ b_pre.map Operation.abs ++ [mkEnq v] := by
                simp [ops_α', habs_e, List.append_assoc]
              rw [hmap_α']
              exact (hm_α.comp (queueSpec V).lts hm_pre).comp (queueSpec V).lts (.stepL rfl .refl)
            have henq_α' : ∀ z, (z ∈ ops_α' ∧ isEnqOp z.abs = true) ↔
                (z ∈ I₂ ∧ isEnqOp z.abs = true) := by
              intro z
              rw [hI₂_mem z]
              simp only [ops_α', List.mem_append, List.mem_singleton]
              constructor
              · rintro ⟨(hzα | hzb) | rfl, hez⟩
                · exact ⟨Or.inr ((henq₁ z).mp ⟨hzα, hez⟩).1, hez⟩
                · rw [hb_pre_no_enq z hzb] at hez; simp at hez
                · exact ⟨Or.inl rfl, hez⟩
              · rintro ⟨rfl | hz₁, hez⟩
                · exact ⟨Or.inr rfl, hez⟩
                · exact ⟨Or.inl (Or.inl ((henq₁ z).mpr ⟨hz₁, hez⟩).1), hez⟩
            have hs_end_v : s_end' =
                (enqVals (ops_β'.map Operation.abs)).reverse ++ optToList (some v) := by
              rw [hs_end_c, hmap_split, enqVals_append, henq_pre, List.nil_append]
              simp [ops_β']
            exact ⟨mem_frontierGraph_nodes.mpr hI₂_id, hI₃_n, h23, ops_α', ops_β',
              v :: s_pre, s_end', hall_eq.symm ▸ hnd_c,
              fun z ↦ (hmem_c z).trans (by rw [hall_eq]),
              hall_eq.symm ▸ hpair_c, henq_α', hm_α', hm_post, hm_post_v, hs_end_v⟩
        · have hlast_enq : ∀ l : List (Operation Id P QueueMethod (Option V) (QueueRet V)),
              (l.filter fun z ↦ isEnqOp z.abs) ≠ [] →
              ∃ p₀ e' δ, l = p₀ ++ e' :: δ ∧ isEnqOp e'.abs = true ∧
                ∀ z ∈ δ, isEnqOp z.abs = false := by
            intro l
            induction l using List.reverseRecOn with
            | nil => intro h; exact False.elim (h rfl)
            | append_singleton init last ih_l =>
              intro hne_f
              by_cases hlast : isEnqOp last.abs = true
              · exact ⟨init, last, [], by simp, hlast,
                  fun _ h ↦ False.elim (List.not_mem_nil h)⟩
              · have hfl : isEnqOp last.abs = false := Bool.eq_false_iff.mpr hlast
                rw [List.filter_append] at hne_f
                simp only [List.filter_cons, hfl, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
                  List.append_nil] at hne_f
                obtain ⟨p₀, e', δ, hinit_eq, he', hδ⟩ := ih_l hne_f
                refine ⟨p₀, e', δ ++ [last], by simp [hinit_eq, List.append_assoc], he',
                  fun z hz ↦ ?_⟩
                rcases List.mem_append.mp hz with hzδ | hzl
                · exact hδ z hzδ
                · simp only [List.mem_singleton] at hzl; subst hzl; exact hfl
          have hne_flt : (b_pre.filter fun z ↦ isEnqOp z.abs) ≠ [] := by
            intro hnil; rw [hnil, List.length_nil] at hcnt; exact hcnt0 hcnt.symm
          obtain ⟨p₀, e', δ, hb_pre_eq, he'_enq, hδ_no_enq⟩ := hlast_enq b_pre hne_flt
          subst hb_pre_eq
          have hp_mid : List.Pairwise (fun x y ↦ ¬ happensBefore y x)
              (e' :: (δ ++ [e]) ++ b_post) := by
            have hp_eq : List.Pairwise (fun x y ↦ ¬ happensBefore y x)
                ((ops_α ++ p₀) ++ ((e' :: (δ ++ [e])) ++ b_post)) := by
              simpa [List.append_assoc] using hpair_c
            exact (List.pairwise_append.mp hp_eq).2.1
          have hpair_seg : List.Pairwise (fun x y ↦ ¬ happensBefore y x) (e' :: (δ ++ [e])) :=
            (List.pairwise_append.mp hp_mid).1
          have hee'_conc : ConcurrentOps e' e := by
            refine ⟨?_, ?_⟩
            · intro he'e
              have he'H : e' ∈ H := hI₃_sub ((hmem_c e').mpr (by simp))
              have he'I₁ : e' ∈ I₁ := he_preds_in_I₁ e' he'H he'e
              have he'_α : e' ∈ ops_α := ((henq₁ e').mpr ⟨he'I₁, he'_enq⟩).1
              rw [List.nodup_append] at hnd_c
              exact hnd_c.2.2 e' he'_α e' (by simp) rfl
            · exact (List.pairwise_cons.mp hpair_seg).1 e
                (List.mem_append_right δ (List.mem_singleton.mpr rfl))
          obtain ⟨δ₁, δ₂, hδ_eq, hδ₁_conc, hδ₂_conc⟩ :=
            lem_C_3_queue_sequence_split hpair_seg hee'_conc
          subst hδ_eq
          let b_pre_new := p₀ ++ δ₁
          let b_post_new := e' :: (δ₂ ++ b_post)
          have hmid_p : (δ₁ ++ [e, e'] ++ δ₂).Perm (e' :: (δ₁ ++ δ₂) ++ [e]) := by
            have hp1 : ((δ₁ ++ [e]) ++ e' :: δ₂).Perm (e' :: ((δ₁ ++ [e]) ++ δ₂)) :=
              List.perm_middle
            have hp2 : (e :: δ₂).Perm (δ₂ ++ [e]) := by
              have h0 : (δ₂ ++ e :: []).Perm (e :: (δ₂ ++ [])) := List.perm_middle
              simpa using h0.symm
            have hp3 : (e' :: (δ₁ ++ e :: δ₂)).Perm (e' :: (δ₁ ++ (δ₂ ++ [e]))) :=
              ((List.Perm.refl δ₁).append hp2).cons e'
            have hl : δ₁ ++ [e, e'] ++ δ₂ = (δ₁ ++ [e]) ++ e' :: δ₂ := by
              simp [List.append_assoc]
            have hm : e' :: ((δ₁ ++ [e]) ++ δ₂) = e' :: (δ₁ ++ e :: δ₂) := by
              simp [List.append_assoc]
            have hr : e' :: (δ₁ ++ (δ₂ ++ [e])) = e' :: (δ₁ ++ δ₂) ++ [e] := by
              simp [List.append_assoc]
            rw [hl, ← hr]
            exact hp1.trans (hm ▸ hp3)
          have hperm_all :
              (ops_α ++ (b_pre_new ++ e :: b_post_new)).Perm
                (ops_α ++ ((p₀ ++ e' :: (δ₁ ++ δ₂)) ++ e :: b_post)) := by
            have heq_l : ops_α ++ (b_pre_new ++ e :: b_post_new) =
                (ops_α ++ p₀) ++ (δ₁ ++ [e, e'] ++ δ₂) ++ b_post := by
              simp [b_pre_new, b_post_new, List.append_assoc]
            have heq_r : ops_α ++ ((p₀ ++ e' :: (δ₁ ++ δ₂)) ++ e :: b_post) =
                (ops_α ++ p₀) ++ (e' :: (δ₁ ++ δ₂) ++ [e]) ++ b_post := by
              simp [List.append_assoc]
            rw [heq_l, heq_r]
            exact ((List.Perm.refl (ops_α ++ p₀)).append hmid_p).append_right b_post
          have hnd_new : (ops_α ++ (b_pre_new ++ e :: b_post_new)).Nodup :=
            hperm_all.nodup_iff.mpr hnd_c
          have hmem_new : ∀ z, z ∈ I₃ ↔ z ∈ ops_α ++ (b_pre_new ++ e :: b_post_new) :=
            fun z ↦ (hmem_c z).trans hperm_all.mem_iff.symm
          have hpair_new :
              List.Pairwise (fun x y ↦ ¬ happensBefore y x)
                (ops_α ++ (b_pre_new ++ e :: b_post_new)) := by
            have heq_l : ops_α ++ (b_pre_new ++ e :: b_post_new) =
                (ops_α ++ p₀) ++ (δ₁ ++ [e, e'] ++ δ₂) ++ b_post := by
              simp [b_pre_new, b_post_new, List.append_assoc]
            have heq_r : ops_α ++ ((p₀ ++ e' :: (δ₁ ++ δ₂)) ++ e :: b_post) =
                (ops_α ++ p₀) ++ (e' :: (δ₁ ++ δ₂) ++ [e]) ++ b_post := by
              simp [List.append_assoc]
            rw [heq_l]
            exact pairwise_swap_enqueues (heq_r ▸ hpair_c) hee'_conc hδ₁_conc hδ₂_conc
          have hnon_eq_swap :
              nonEnq ((b_pre_new ++ e :: b_post_new).map Operation.abs) =
                nonEnq (((p₀ ++ e' :: (δ₁ ++ δ₂)) ++ e :: b_post).map Operation.abs) := by
            simp only [b_pre_new, b_post_new, List.map_append, List.map_cons, nonEnq_append]
            have he_f : nonEnq (e.abs :: (e'.abs :: (δ₂.map Operation.abs ++
                b_post.map Operation.abs))) =
                nonEnq (δ₂.map Operation.abs) ++ nonEnq (b_post.map Operation.abs) := by
              simp [he_enq, he'_enq]
            have he'_f : nonEnq (e'.abs :: (δ₁.map Operation.abs ++ δ₂.map Operation.abs)) =
                nonEnq (δ₁.map Operation.abs) ++ nonEnq (δ₂.map Operation.abs) := by
              simp [he'_enq]
            have he2_f : nonEnq (e.abs :: b_post.map Operation.abs) =
                nonEnq (b_post.map Operation.abs) := by
              simp [he_enq]
            rw [he_f, he'_f, he2_f]
            simp [List.append_assoc]
          have hm_non_new :
              (queueSpec V).lts.MTr s_α
                (nonEnq ((b_pre_new ++ e :: b_post_new).map Operation.abs)) [] := by
            rwa [hnon_eq_swap]
          have hall_valid : ∀ x ∈ ((p₀ ++ e' :: (δ₁ ++ δ₂)) ++ e :: b_post).map Operation.abs,
              IsQueueAlpha x := by
            have h1 : ∀ {s₁ s₂} {w : List (QueueAlpha V)},
                (queueSpec V).lts.MTr s₁ w s₂ → ∀ x ∈ w, IsQueueAlpha x := by
              intro s₁ s₂ w hm
              induction hm with
              | refl => intro _ hx; cases hx
              | stepL ht _ ih_w =>
                intro x hx
                rcases List.mem_cons.mp hx with rfl | hxr
                · exact isQueueAlpha_of_tr ht
                · exact ih_w x hxr
            exact h1 hm_β_c
          have hperm_β :
              ((b_pre_new ++ e :: b_post_new).map Operation.abs).Perm
                (((p₀ ++ e' :: (δ₁ ++ δ₂)) ++ e :: b_post).map Operation.abs) := by
            have heq_l : b_pre_new ++ e :: b_post_new =
                p₀ ++ (δ₁ ++ [e, e'] ++ δ₂) ++ b_post := by
              simp [b_pre_new, b_post_new, List.append_assoc]
            have heq_r : (p₀ ++ e' :: (δ₁ ++ δ₂)) ++ e :: b_post =
                p₀ ++ (e' :: (δ₁ ++ δ₂) ++ [e]) ++ b_post := by
              simp [List.append_assoc]
            rw [heq_l, heq_r]
            exact (((List.Perm.refl p₀).append hmid_p).append_right b_post).map Operation.abs
          have hall_valid_new :
              ∀ x ∈ (b_pre_new ++ e :: b_post_new).map Operation.abs, IsQueueAlpha x :=
            fun x hx ↦ hall_valid x (hperm_β.mem_iff.mp hx)
          have hm_non_c_opt :
              (queueSpec V).lts.MTr s_α
                (nonEnq (((p₀ ++ e' :: (δ₁ ++ δ₂)) ++ e :: b_post).map Operation.abs))
                (optToList none) := hm_non_c
          have hnf_old := no_fail_after_enq_of_mtr hm_β_c hm_non_c_opt
          have he'_enq_val : enqVals [e'.abs] ≠ [] := by
            rcases hall_valid e'.abs (by simp) with ⟨w, hw⟩ | ⟨w, hw⟩ | ⟨w, hw⟩ | hw | hw
            · simp [hw]
            · rw [hw] at he'_enq; simp at he'_enq
            · rw [hw] at he'_enq; simp at he'_enq
            · rw [hw] at he'_enq; simp at he'_enq
            · rw [hw] at he'_enq; simp at he'_enq
          have henq_ne_of_right :
              ∀ {u v : List (QueueAlpha V)}, enqVals v ≠ [] → enqVals (u ++ v) ≠ [] := by
            intro u v hv hnil
            exact hv (List.append_eq_nil_iff.mp (enqVals_append u v ▸ hnil)).2
          have henq_ne_of_left :
              ∀ {u v : List (QueueAlpha V)}, enqVals u ≠ [] → enqVals (u ++ v) ≠ [] := by
            intro u v hu hnil
            exact hu (List.append_eq_nil_iff.mp (enqVals_append u v ▸ hnil)).1
          have hW_eq : ((p₀ ++ e' :: (δ₁ ++ δ₂)) ++ e :: b_post).map Operation.abs =
              p₀.map Operation.abs ++ [e'.abs] ++ δ₁.map Operation.abs ++
                δ₂.map Operation.abs ++ [e.abs] ++ b_post.map Operation.abs := by
            simp [List.append_assoc]
          have hafter_p₀_nf :
              ∀ y ∈ (δ₁ ++ ([e, e'] ++ (δ₂ ++ b_post))).map Operation.abs,
                isQueueFailOp y = false := by
            intro y hy
            rw [List.map_append, List.mem_append] at hy
            rcases hy with hy₁ | hy_rest1
            · obtain ⟨r₁, r₂, hr_eq⟩ := List.append_of_mem hy₁
              refine hnf_old (p₀.map Operation.abs ++ [e'.abs] ++ r₁) y
                (r₂ ++ δ₂.map Operation.abs ++ [e.abs] ++ b_post.map Operation.abs) ?_ ?_
              · rw [hW_eq, hr_eq]; simp [List.append_assoc]
              · exact henq_ne_of_left (henq_ne_of_right he'_enq_val)
            · rw [List.map_append, List.mem_append] at hy_rest1
              rcases hy_rest1 with hy_ee' | hy_rest2
              · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
                  or_false] at hy_ee'
                rcases hy_ee' with rfl | rfl
                · rw [habs_e]; rfl
                · rcases hall_valid e'.abs (by simp) with ⟨w, hw⟩ | ⟨w, hw⟩ | ⟨w, hw⟩ | hw | hw
                  · rw [hw]; rfl
                  · rw [hw] at he'_enq; simp at he'_enq
                  · rw [hw] at he'_enq; simp at he'_enq
                  · rw [hw] at he'_enq; simp at he'_enq
                  · rw [hw] at he'_enq; simp at he'_enq
              · rw [List.map_append, List.mem_append] at hy_rest2
                rcases hy_rest2 with hy₂ | hy_post
                · obtain ⟨r₁, r₂, hr_eq⟩ := List.append_of_mem hy₂
                  refine hnf_old (p₀.map Operation.abs ++ [e'.abs] ++ δ₁.map Operation.abs ++ r₁)
                    y (r₂ ++ [e.abs] ++ b_post.map Operation.abs) ?_ ?_
                  · rw [hW_eq, hr_eq]; simp [List.append_assoc]
                  · exact henq_ne_of_left (henq_ne_of_left (henq_ne_of_right he'_enq_val))
                · obtain ⟨r₁, r₂, hr_eq⟩ := List.append_of_mem hy_post
                  refine hnf_old
                    (p₀.map Operation.abs ++ [e'.abs] ++ δ₁.map Operation.abs ++
                      δ₂.map Operation.abs ++ [e.abs] ++ r₁) y r₂ ?_ ?_
                  · rw [hW_eq, hr_eq]; simp [List.append_assoc]
                  · exact henq_ne_of_left (henq_ne_of_right (by simp [habs_e]))
          have hnf_new : ∀ b₁ y b₂,
              (b_pre_new ++ e :: b_post_new).map Operation.abs = b₁ ++ y :: b₂ →
              enqVals b₁ ≠ [] → isQueueFailOp y = false := by
            have heq_m : (b_pre_new ++ e :: b_post_new).map Operation.abs =
                p₀.map Operation.abs ++ (δ₁ ++ ([e, e'] ++ (δ₂ ++ b_post))).map Operation.abs := by
              simp [b_pre_new, b_post_new, List.append_assoc]
            intro b₁ y b₂ hsplit_b henq_b₁
            rw [heq_m] at hsplit_b
            rcases le_or_gt (p₀.map Operation.abs).length b₁.length with hge | hlt
            · have hy_in : y ∈ (δ₁ ++ ([e, e'] ++ (δ₂ ++ b_post))).map Operation.abs := by
                have hdrop := congrArg (List.drop (p₀.map Operation.abs).length) hsplit_b
                rw [List.drop_left] at hdrop
                have hdrop_r : List.drop (p₀.map Operation.abs).length (b₁ ++ y :: b₂) =
                    List.drop (p₀.map Operation.abs).length b₁ ++ y :: b₂ :=
                  List.drop_append_of_le_length hge
                rw [hdrop_r] at hdrop
                rw [hdrop]
                exact List.mem_append_right _ List.mem_cons_self
              exact hafter_p₀_nf y hy_in
            · have htake := congrArg (List.take (b₁.length + 1)) hsplit_b
              have htake_l : List.take (b₁.length + 1)
                  (p₀.map Operation.abs ++
                    (δ₁ ++ ([e, e'] ++ (δ₂ ++ b_post))).map Operation.abs) =
                  List.take (b₁.length + 1) (p₀.map Operation.abs) :=
                List.take_append_of_le_length (by omega)
              rw [htake_l, take_append_singleton] at htake
              have hp₀_eq : p₀.map Operation.abs =
                  b₁ ++ y :: List.drop (b₁.length + 1) (p₀.map Operation.abs) := by
                have htd := (List.take_append_drop (b₁.length + 1) (p₀.map Operation.abs)).symm
                rw [htake] at htd
                simpa [List.append_assoc] using htd
              refine hnf_old b₁ y
                (List.drop (b₁.length + 1) (p₀.map Operation.abs) ++
                  ((e' :: (δ₁ ++ δ₂)) ++ e :: b_post).map Operation.abs) ?_ henq_b₁
              calc
                ((p₀ ++ e' :: (δ₁ ++ δ₂)) ++ e :: b_post).map Operation.abs
                  = p₀.map Operation.abs ++
                      ((e' :: (δ₁ ++ δ₂)) ++ e :: b_post).map Operation.abs := by
                    simp [List.append_assoc]
                _ = b₁ ++ y :: (List.drop (b₁.length + 1) (p₀.map Operation.abs) ++
                      ((e' :: (δ₁ ++ δ₂)) ++ e :: b_post).map Operation.abs) := by
                    rw [hp₀_eq]; simp [List.append_assoc]
          have hm_β_new := queue_mtr_of_nonEnq_mtr
            ((b_pre_new ++ e :: b_post_new).map Operation.abs) [] s_α []
            hall_valid_new hm_non_new (fun h ↦ False.elim (h rfl)) hnf_new
          simp only [List.nil_append, List.append_nil] at hm_β_new
          have hδ₁_flt : (δ₁.filter fun z ↦ isEnqOp z.abs) = [] := by
            rw [List.filter_eq_nil_iff]
            intro z hz
            simp [hδ_no_enq z (List.mem_append_left δ₂ hz)]
          have hδ₂_flt : (δ₂.filter fun z ↦ isEnqOp z.abs) = [] := by
            rw [List.filter_eq_nil_iff]
            intro z hz
            simp [hδ_no_enq z (List.mem_append_right δ₁ hz)]
          have hcnt_lt : (b_pre_new.filter fun z ↦ isEnqOp z.abs).length < cnt := by
            rw [← hcnt]
            dsimp only [b_pre_new]
            simp only [List.filter_append, List.filter_cons, he'_enq, ↓reduceIte, hδ₁_flt,
              hδ₂_flt, List.append_nil, List.length_append, List.length_cons]
            omega
          exact ih_cnt _ hcnt_lt b_pre_new b_post_new _ rfl hnd_new hmem_new hpair_new
            hm_β_new hm_non_new rfl
    rw [hβ_split₀] at hnd hmem₃ hpair hm_β hm_non hs_end
    simp only [optToList_none, List.append_nil] at hm_non hs_end
    exact hcommute _ b_pre₀ b_post₀ s_end rfl hnd hmem₃ hpair hm_β hm_non hs_end

/-- **Lemma C.4 (Soundness of queue ideal relations)** (`app_queue_reachability.tex:80-99`):
if `QueueIdealRel H v_bot I₁ I₂`, then there exist a frontier-graph walk
`π : (frontierGraph H).Walk ∅ I₂` and a decomposition `π.label = α ++ β` into operation lists
`ops_α, ops_β` (`α = ops_α.map abs`, `β = ops_β.map abs`) satisfying all 5 surviving-enqueue
conditions of Lemma C.4 (and in particular `π.label ∈ (queueSpec V).seqSpec`). -/
theorem lem_C_4_queue_ideal_rel_sound
    {H : History Id P QueueMethod (Option V) (QueueRet V)}
    {v_bot : Option V} {I₁ I₂ : Finset (Operation Id P QueueMethod (Option V) (QueueRet V))}
    (hr : QueueIdealRel H v_bot I₁ I₂) :
    ∃ (π : (frontierGraph H).Walk ∅ I₂)
      (ops_α ops_β : List (Operation Id P QueueMethod (Option V) (QueueRet V)))
      (s_α s_end : List V),
      π.label = ops_α.map Operation.abs ++ ops_β.map Operation.abs ∧
      (∀ z, z ∈ I₂ ↔ z ∈ ops_α ++ ops_β) ∧
      (∀ o, (o ∈ ops_α ∧ isEnqOp o.abs = true) ↔ (o ∈ I₁ ∧ isEnqOp o.abs = true)) ∧
      (queueSpec V).lts.MTr [] (ops_α.map Operation.abs) s_α ∧
      (queueSpec V).lts.MTr s_α (ops_β.map Operation.abs) s_end ∧
      (queueSpec V).lts.MTr s_α (nonEnq (ops_β.map Operation.abs)) (optToList v_bot) ∧
      s_end = (enqVals (ops_β.map Operation.abs)).reverse ++ optToList v_bot ∧
      π.label ∈ (queueSpec V).seqSpec := by
  classical
  obtain ⟨_, hI₂_n, _, ops_α, ops_β, s_α, s_end, hnd, hmem₂, hpair, henq₁,
    hm_α, hm_β, hm_non, hs_end⟩ := queueIdealWitness_of_rel hr
  have hI₂_id : IsFinsetIdeal happensBefore H I₂ := mem_frontierGraph_nodes.mp hI₂_n
  have hI₂_sub : I₂ ⊆ H := (isFinsetIdeal_iff.mp hI₂_id).1
  obtain ⟨π₀, hlbl₀⟩ := ops_to_frontierWalk (ops_α ++ ops_β) ∅
    (isFinsetIdeal_empty happensBefore H) hnd
    (fun z hz ↦ ⟨hI₂_sub ((hmem₂ z).mpr hz), Finset.notMem_empty z⟩)
    (fun x hx y hy hxy ↦ Or.inr ((hmem₂ x).mp
      ((isFinsetIdeal_iff.mp hI₂_id).2 x hx y ((hmem₂ y).mpr hy) hxy)))
    hpair
  have hunion : (∅ : Finset _) ∪ (ops_α ++ ops_β).toFinset = I₂ := by
    ext z; simp [hmem₂ z]
  let π : (frontierGraph H).Walk ∅ I₂ := walkCastEq rfl hunion π₀
  have hlbl : π.label = ops_α.map Operation.abs ++ ops_β.map Operation.abs := by
    rw [walkCastEq_label, hlbl₀, List.map_append]
  have hseq : π.label ∈ (queueSpec V).seqSpec := by
    rw [hlbl]
    exact ⟨s_end, hm_α.comp (queueSpec V).lts hm_β⟩
  exact ⟨π, ops_α, ops_β, s_α, s_end, hlbl, hmem₂, henq₁, hm_α, hm_β, hm_non, hs_end, hseq⟩

private theorem walk_single_edge {Node α : Type*} {G : FinLabeledDigraph Node α}
    {u w : Node} {a : α} (π : G.Walk u w) (hlbl : π.label = [a]) :
    (u, a, w) ∈ G.edges := by
  cases π with
  | nil _ => simp at hlbl
  | @cons _ mid _ b he rest =>
    simp only [FinLabeledDigraph.Walk.label_cons, List.cons.injEq] at hlbl
    rcases hlbl with ⟨rfl, hnil⟩
    cases rest with
    | cons _ _ => simp at hnil
    | nil _ => exact he

private theorem walk_nil_eq {M Arg Ret : Type*}
    {H : History Id P M Arg Ret} {I₁ I₂ : Finset (Operation Id P M Arg Ret)}
    (π : (frontierGraph H).Walk I₁ I₂) (hlbl : π.label = []) :
    I₁ = I₂ := by
  cases π with
  | nil _ => rfl
  | cons _ _ => simp at hlbl

/-- **Lemma C.5 (Completeness of queue ideal relations)** (`app_queue_reachability.tex:330-341`):
if `π₁ : (frontierGraph H).Walk ∅ I₁` has label `α`, `π₂ : (frontierGraph H).Walk I₁ I₂` has label
`β`, and `QueueRewrite v_bot α β`, then `QueueIdealRel H v_bot I₁ I₂`. -/
theorem lem_C_5_queue_ideal_rel_complete
    {H : History Id P QueueMethod (Option V) (QueueRet V)}
    {v_bot : Option V} {α β : List (QueueAlpha V)}
    (hr : QueueRewrite v_bot α β) :
    ∀ {I₁ I₂ : Finset (Operation Id P QueueMethod (Option V) (QueueRet V))}
      (π₁ : (frontierGraph H).Walk ∅ I₁) (π₂ : (frontierGraph H).Walk I₁ I₂),
      π₁.label = α → π₂.label = β →
      QueueIdealRel H v_bot I₁ I₂ := by
  induction hr with
  | base =>
    intro I₁ I₂ π₁ π₂ h₁ h₂
    have hI₁ : ∅ = I₁ := walk_nil_eq π₁ h₁
    have hI₂ : I₁ = I₂ := walk_nil_eq π₂ h₂
    subst hI₁ hI₂
    exact .base
  | peek_fail _ ih =>
    intro I₁ I₂ π₁ π₂ h₁ h₂
    have hr₁ := ih π₁ (.nil π₁.target_mem) h₁ rfl
    exact .peek_fail hr₁ (walk_single_edge π₂ h₂)
  | deq_fail _ ih =>
    intro I₁ I₂ π₁ π₂ h₁ h₂
    have hr₁ := ih π₁ (.nil π₁.target_mem) h₁ rfl
    exact .deq_fail hr₁ (walk_single_edge π₂ h₂)
  | peek_front _ ih =>
    intro I₁ I₃ π₁ π₂ h₁ h₂
    obtain ⟨I₂, π₂₀, π_last, hlbl₀, hlbl_last⟩ := π₂.split_of_label_append h₂
    exact .peek_front (ih π₁ π₂₀ h₁ hlbl₀) (frontierWalk_to_ops π₂₀).1
      (frontierWalk_to_ops π_last).1 (walk_single_edge π_last hlbl_last)
  | deq_front _ ih =>
    intro I₁ I₃ π₁ π₂ h₁ h₂
    obtain ⟨I₂, π₂₀, π_last, hlbl₀, hlbl_last⟩ := π₂.split_of_label_append h₂
    exact .deq_front (ih π₁ π₂₀ h₁ hlbl₀) (frontierWalk_to_ops π₂₀).1
      (frontierWalk_to_ops π_last).1 (walk_single_edge π_last hlbl_last)
  | enq_defer _ ih =>
    intro I₁ I₃ π₁ π₂ h₁ h₂
    obtain ⟨I₂, π₂₀, π_last, hlbl₀, hlbl_last⟩ := π₂.split_of_label_append h₂
    exact .enq_defer (ih π₁ π₂₀ h₁ hlbl₀) (frontierWalk_to_ops π₂₀).1
      (frontierWalk_to_ops π_last).1 (walk_single_edge π_last hlbl_last)
  | enq_reg _ ih =>
    intro I₂ I₃ π₁ π₂ h₁ h₂
    obtain ⟨I₁, π₁₀, π_last, hlbl₀, hlbl_last⟩ := π₁.split_of_label_append h₁
    have he := walk_single_edge π_last hlbl_last
    have hr₀ := ih π₁₀ (.cons he π₂) hlbl₀ (by simp [h₂])
    exact .enq_reg hr₀ (frontierWalk_to_ops π_last).1 (frontierWalk_to_ops π₂).1 he
  | peek_skip_val _ ih =>
    intro I₂ I₃ π₁ π₂ h₁ h₂
    obtain ⟨I₁, π₁₀, π_last, hlbl₀, hlbl_last⟩ := π₁.split_of_label_append h₁
    have he := walk_single_edge π_last hlbl_last
    have hr₀ := ih π₁₀ (.cons he π₂) hlbl₀ (by simp [h₂])
    exact .peek_skip_val hr₀ (frontierWalk_to_ops π_last).1 (frontierWalk_to_ops π₂).1 he
  | peek_skip_fail _ ih =>
    intro I₂ I₃ π₁ π₂ h₁ h₂
    obtain ⟨I₁, π₁₀, π_last, hlbl₀, hlbl_last⟩ := π₁.split_of_label_append h₁
    have he := walk_single_edge π_last hlbl_last
    have hr₀ := ih π₁₀ (.cons he π₂) hlbl₀ (by simp [h₂])
    exact .peek_skip_fail hr₀ (frontierWalk_to_ops π_last).1 (frontierWalk_to_ops π₂).1 he
  | deq_skip_val _ ih =>
    intro I₂ I₃ π₁ π₂ h₁ h₂
    obtain ⟨I₁, π₁₀, π_last, hlbl₀, hlbl_last⟩ := π₁.split_of_label_append h₁
    have he := walk_single_edge π_last hlbl_last
    have hr₀ := ih π₁₀ (.cons he π₂) hlbl₀ (by simp [h₂])
    exact .deq_skip_val hr₀ (frontierWalk_to_ops π_last).1 (frontierWalk_to_ops π₂).1 he
  | deq_skip_fail _ ih =>
    intro I₂ I₃ π₁ π₂ h₁ h₂
    obtain ⟨I₁, π₁₀, π_last, hlbl₀, hlbl_last⟩ := π₁.split_of_label_append h₁
    have he := walk_single_edge π_last hlbl_last
    have hr₀ := ih π₁₀ (.cons he π₂) hlbl₀ (by simp [h₂])
    exact .deq_skip_fail hr₀ (frontierWalk_to_ops π_last).1 (frontierWalk_to_ops π₂).1 he

/-- **Lemma 6.2 (Queue reachability correctness)** (`queue-language-reachability.tex:201-207`):
`(frontierGraph H, ∅, H)` satisfies `(queueSpec V).seqSpec`-reachability iff there exist
`I' ∈ (frontierGraph H).nodes` and `v_bot ∈ {none} ∪ {some v | v ∈ queueHistoryValues H}` such that
`QueueIdealRel H v_bot I' H`. -/
theorem lem_6_2_queue_reachability_correctness [DecidableEq V]
    (H : History Id P QueueMethod (Option V) (QueueRet V)) :
    LanguageReachable (frontierGraph H) (queueSpec V).seqSpec ∅ H ↔
      ∃ I' ∈ (frontierGraph H).nodes, ∃ v_bot : Option V,
        (∀ v, v_bot = some v → v ∈ queueHistoryValues H) ∧
        QueueIdealRel H v_bot I' H := by
  rw [languageReachable_iff]
  constructor
  · rintro ⟨π, hπ⟩
    have halpha : π.label ∈ wordsOver H.alpha := frontierWalk_label_mem_wordsOver_alpha π
    obtain ⟨v_bot, α, β, hv_mem, hsplit, hr⟩ := lem_6_1_queue_rewrite_values hπ halpha
    obtain ⟨I', π₁, π₂, h₁, h₂⟩ := π.split_of_label_append hsplit
    exact ⟨I', π₁.target_mem, v_bot, hv_mem, lem_C_5_queue_ideal_rel_complete hr π₁ π₂ h₁ h₂⟩
  · rintro ⟨_, _, _, _, hrel⟩
    obtain ⟨π, _, _, _, _, _, _, _, _, _, _, _, hseq⟩ := lem_C_4_queue_ideal_rel_sound hrel
    exact ⟨π, hseq⟩

end QueueIdealRelationsAndLemmasC2ToC5

end Papers.arxiv_2509_05586
