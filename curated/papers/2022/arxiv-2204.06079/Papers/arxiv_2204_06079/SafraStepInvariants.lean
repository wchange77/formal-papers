module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michaël Cadilhac, Guillermo A. Pérez,
   "Acacia-Bonsai: A Modern Implementation of Downset-Based LTL Realizability",
   arXiv:2204.06079, https://arxiv.org/abs/2204.06079. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06079.SafraTreeTracking
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Step Invariants for Deterministic Safra Runs

Defines `safraRun` and proves the per-step structural, marking, and child-tracking invariants on
`SafraTree.step` used in `Papers.arxiv_2204_06079.SafraDeterminization`.

All proofs in this module use only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2204_06079

open Computability

/-! ## Deterministic Safra Run -/

/-- Deterministic sequence of Safra trees induced by transition map `succ`, initial states
`Q_in`, accepting states `accept`, and infinite word `w : ℕ → α`. -/
def safraRun {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (succ : α → Q → Finset Q) (Q_in accept : Finset Q) (w : ℕ → α) : ℕ → SafraTree Q
  | 0 => SafraTree.init Q_in
  | n + 1 => (safraRun succ Q_in accept w n).step (succ (w n)) accept

@[simp]
theorem safraRun_zero {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (succ : α → Q → Finset Q) (Q_in accept : Finset Q) (w : ℕ → α) :
    safraRun succ Q_in accept w 0 = SafraTree.init Q_in := by rw [safraRun]

@[simp]
theorem safraRun_succ {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (succ : α → Q → Finset Q) (Q_in accept : Finset Q) (w : ℕ → α) (n : ℕ) :
    safraRun succ Q_in accept w (n + 1) =
      (safraRun succ Q_in accept w n).step (succ (w n)) accept := by rw [safraRun]

/-! ## Step Invariants on `SafraTree.step` -/

section SafraStepInvariants

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] [DecidableEq Q] in
private theorem unmark_name_label (t : SafraNode Q) :
    t.unmark.name = t.name ∧ t.unmark.label = t.label ∧
      t.unmark.children = t.children.map .unmark := by
  cases t; rw [SafraNode.unmark_mk]; exact ⟨rfl, rfl, rfl⟩

omit [Fintype Q] in
private theorem powersetStep_name_label (succ : Q → Finset Q) (t : SafraNode Q) :
    (t.powersetStep succ).name = t.name ∧
      (t.powersetStep succ).label = t.label.biUnion succ ∧
      (t.powersetStep succ).children = t.children.map (SafraNode.powersetStep succ) := by
  cases t; rw [SafraNode.powersetStep_mk]; exact ⟨rfl, rfl, rfl⟩

omit [Fintype Q] in
private theorem removeStates_name (S : Finset Q) (t : SafraNode Q) :
    (SafraNode.removeStates S t).name = t.name := by
  cases t; rw [SafraNode.removeStates_mk]

omit [Fintype Q] [DecidableEq Q] in
theorem allMarkedFalse_nodeOf? {t u : SafraNode Q} {j : ℕ}
    (hm : AllMarkedFalse t) (hu : nodeOf? t j = some u) : AllMarkedFalse u := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [nodeOf?_mk] at hu
    rw [allMarkedFalse_iff] at hm
    by_cases hnj : n = j
    · rcases hnj with rfl
      simp only [↓reduceIte, Option.some.injEq] at hu
      subst hu
      exact allMarkedFalse_iff.mpr hm
    · simp only [hnj, ↓reduceIte] at hu
      obtain ⟨c, hcmem, hcu⟩ := List.exists_of_findSome?_eq_some hu
      exact ih c hcmem (hm.2 c hcmem) hcu

omit [Fintype Q] [DecidableEq Q] in
theorem nodeOf?_label_subset {t u : SafraNode Q} {j : ℕ}
    (hcs : ChildSubset t) (hu : nodeOf? t j = some u) : u.label ⊆ t.label := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [nodeOf?_mk] at hu
    rw [childSubset_iff] at hcs
    by_cases hnj : n = j
    · rcases hnj with rfl
      simp only [↓reduceIte, Option.some.injEq] at hu
      subst hu
      exact Finset.Subset.rfl
    · simp only [hnj, ↓reduceIte] at hu
      obtain ⟨c, hcmem, hcu⟩ := List.exists_of_findSome?_eq_some hu
      exact (ih c hcmem (hcs.2 c hcmem) hcu).trans (hcs.1 c hcmem)

theorem safraRun_root_name_one {α : Type*} (succ : α → Q → Finset Q)
    (Q_in accept : Finset Q) (w : ℕ → α) (t : ℕ) (r : SafraNode Q)
    (hr : (safraRun succ Q_in accept w t).root? = some r) : r.name = 1 := by
  induction t generalizing r with
  | zero =>
    rw [safraRun_zero, SafraTree.init_def] at hr
    split_ifs at hr with hne
    injection hr with hr; rw [← hr]
  | succ m ihm =>
    rw [safraRun_succ, SafraTree.root?_step] at hr
    cases hm : (safraRun succ Q_in accept w m).root? with
    | none => simp [hm] at hr
    | some rm =>
      simp only [hm, Option.bind_some, Option.map_eq_some_iff] at hr
      rcases hr with ⟨rm', hrm', rfl⟩
      rw [(verticalMerge_name_label rm').1, (pruneEmpty_spec_ext _ rm' hrm').1,
        (horizMerge_props _).2.1]
      have hs := spawnAux_name_label_marked (2 * Fintype.card Q) accept
        rm.unmark.names.toFinset rm.unmark
      rw [← SafraNode.spawn_def] at hs
      rw [(powersetStep_name_label _ _).1, hs.1, (unmark_name_label rm).1]
      exact ihm rm hm

private theorem step_stages_inv (succ : Q → Finset Q) (accept : Finset Q)
    {t t₅ : SafraNode Q} (hw : t.IsWellFormed (2 * Fintype.card Q))
    (hp : (((t.unmark.spawn (2 * Fintype.card Q) accept).powersetStep
      succ).horizontalMerge).pruneEmpty = some t₅) :
    let t₁ := t.unmark
    let t₂ := t₁.spawn (2 * Fintype.card Q) accept
    let t₃ := t₂.powersetStep succ
    let t₄ := t₃.horizontalMerge
    t₂.names.Nodup ∧ ChildSubset t₂ ∧
      (∀ j ∈ t₁.names, ∀ u, nodeOf? t₁ j = some u → ∃ u', nodeOf? t₂ j = some u' ∧
        u'.name = u.name ∧ u'.label = u.label ∧
        u'.childrenUnion = u.childrenUnion ∪ (u.label ∩ accept) ∧
        u.children.length ≤ u'.children.length ∧
        ∀ (i : ℕ) (_ : i < u.children.length) (_ : i < u'.children.length),
          u'.children[i].name = u.children[i].name ∧
          u'.children[i].label = u.children[i].label) ∧
      t₃.names.Nodup ∧ ChildSubset t₃ ∧
      t₄.names.Nodup ∧ ChildSubset t₄ ∧
      t₅.names.Nodup ∧ AllMarkedFalse t₅ := by
  have hnd_t : t.names.Nodup := (SafraNode.isWellFormed_iff.mp hw).2.2.1
  have hcs_t : ChildSubset t := childSubset_of_isWellFormed hw
  set t₁ := t.unmark
  set t₂ := t₁.spawn (2 * Fintype.card Q) accept
  set t₃ := t₂.powersetStep succ
  set t₄ := t₃.horizontalMerge
  have hnd₁ : t₁.names.Nodup := by rw [names_unmark]; exact hnd_t
  have hm₁ : AllMarkedFalse t₁ := allMarkedFalse_unmark t
  have hcs₁ : ChildSubset t₁ := childSubset_unmark t hcs_t
  have hcard₁ : t₁.names.toFinset.card + t₁.nodeCount ≤ 2 * Fintype.card Q := by
    have hnc : t₁.nodeCount = t.nodeCount := by
      rw [SafraNode.nodeCount_eq_names_length, names_unmark, ← SafraNode.nodeCount_eq_names_length]
    have hcard_le : t₁.names.toFinset.card ≤ t₁.names.length := List.toFinset_card_le _
    have hnc_le : t.nodeCount ≤ Fintype.card Q := hw.nodeCount_le_card
    rw [← SafraNode.nodeCount_eq_names_length] at hcard_le
    omega
  have hsp := spawnAux_inv_and_spec (2 * Fintype.card Q) accept t₁ t₁.names.toFinset
    (fun k hk ↦ List.mem_toFinset.mpr hk) hnd₁ hcard₁ hm₁ hcs₁
  dsimp only at hsp
  rcases hsp with ⟨_, _, hnd₂, _, _, hm₂, hcs₂, hnode₂⟩
  rw [← SafraNode.spawn_def] at hnd₂ hm₂ hcs₂ hnode₂
  have hnd₃ : t₃.names.Nodup := by rw [names_powersetStep]; exact hnd₂
  have hm₃ : AllMarkedFalse t₃ := allMarkedFalse_powersetStep succ t₂ hm₂
  have hcs₃ : ChildSubset t₃ := childSubset_powersetStep succ t₂ hcs₂
  have hh := horizMerge_props t₃
  have hnd₄ : t₄.names.Nodup := by rw [hh.1]; exact hnd₃
  have hm₄ : AllMarkedFalse t₄ := hh.2.2.2.2.1 hm₃
  have hcs₄ : ChildSubset t₄ := hh.2.2.2.2.2.1 hcs₃
  have hp_spec := pruneEmpty_spec_ext t₄ t₅ hp
  exact ⟨hnd₂, hcs₂, hnode₂, hnd₃, hcs₃, hnd₄, hcs₄,
    hnd₄.sublist hp_spec.2.2.2.2.1, hp_spec.2.2.2.2.2.1 hm₄⟩

theorem safraTree_step_isMarked_childrenUnion_eq_empty
    (succ : Q → Finset Q) (accept : Finset Q) (T : SafraTree Q) {j : ℕ}
    (hm : (T.step succ accept).isMarked j = true) :
    childrenUnionOf (T.step succ accept) j = ∅ := by
  cases hr : T.root? with
  | none =>
    have hstep : T.step succ accept = SafraTree.empty := by
      apply SafraTree.ext
      rw [SafraTree.root?_step, hr, SafraTree.root?_empty]
      rfl
    rw [hstep] at hm
    simp at hm
  | some t =>
    have hw := SafraTree.isWellFormed_root hr
    set t₁ := t.unmark
    set t₂ := t₁.spawn (2 * Fintype.card Q) accept
    set t₃ := t₂.powersetStep succ
    set t₄ := t₃.horizontalMerge
    cases hp : t₄.pruneEmpty with
    | none =>
      have hnone : (T.step succ accept).root? = none := by
        rw [SafraTree.root?_step, hr, Option.bind_some]
        change (t₄.pruneEmpty.map SafraNode.verticalMerge) = none
        rw [hp]; rfl
      rw [isMarked_tree_eq, hnone] at hm
      simp at hm
    | some t₅ =>
      have hr' : (T.step succ accept).root? = some t₅.verticalMerge := by
        rw [SafraTree.root?_step, hr, Option.bind_some]
        change (t₄.pruneEmpty.map SafraNode.verticalMerge) = some t₅.verticalMerge
        rw [hp, Option.map_some]
      obtain ⟨_, _, _, _, _, _, _, hnd₅, hm₅⟩ := step_stages_inv succ accept hw hp
      rw [isMarked_tree_eq, hr'] at hm
      dsimp only at hm
      cases hu₆ : nodeOf? t₅.verticalMerge j with
      | none => simp [hu₆] at hm
      | some u₆ =>
        rw [hu₆] at hm
        dsimp only at hm
        obtain ⟨u₅, hu₅, rfl⟩ := nodeOf?_verticalMerge t₅ hnd₅ j u₆ hu₆
        have hm₅_u : AllMarkedFalse u₅ := allMarkedFalse_nodeOf? hm₅ hu₅
        cases hu₅_eq : u₅ with
        | mk n₅ l₅ m₅ cs₅ =>
          rw [hu₅_eq, allMarkedFalse_iff] at hm₅_u
          have hm₅_f : m₅ = false := hm₅_u.1
          rw [hu₅_eq, SafraNode.verticalMerge_mk] at hm
          dsimp only at hm
          split_ifs at hm with hcond
          · rw [childrenUnionOf_def, hr']
            dsimp only
            rw [hu₆, hu₅_eq]
            dsimp only
            rw [SafraNode.verticalMerge_mk]
            dsimp only
            simp only [hcond, ↓reduceIte]
            exact SafraNode.childrenUnion_leaf _ _ _
          · simp [hm₅_f] at hm

theorem safraTree_step_root_one (succ : Q → Finset Q) (accept : Finset Q)
    (T : SafraTree Q) (t : SafraNode Q) (ht : T.root? = some t) (hname : t.name = 1)
    (hne : (t.label.biUnion succ).Nonempty) :
    ∃ t', (T.step succ accept).root? = some t' ∧ t'.name = 1 ∧ t'.label = t.label.biUnion succ := by
  let t₁ := t.unmark
  let t₂ := t₁.spawn (2 * Fintype.card Q) accept
  let t₃ := t₂.powersetStep succ
  let t₄ := t₃.horizontalMerge
  have ht₄_name : t₄.name = 1 := by
    have h4 : t₄.name = t₃.name := (horizMerge_props t₃).2.1
    have h3 : t₃.name = t₂.name := (powersetStep_name_label succ t₂).1
    have h2 : t₂.name = t₁.name := by
      dsimp only [t₂]; rw [SafraNode.spawn_def]
      exact (spawnAux_name_label_marked _ _ _ _).1
    have h1 : t₁.name = t.name := (unmark_name_label t).1
    rw [h4, h3, h2, h1, hname]
  have ht₄_lab : t₄.label = t.label.biUnion succ := by
    have h4 : t₄.label = t₃.label := SafraNode.label_horizontalMerge t₃
    have h3 : t₃.label = t₂.label.biUnion succ := (powersetStep_name_label succ t₂).2.1
    have h2 : t₂.label = t₁.label := SafraNode.label_spawn _ _ _
    have h1 : t₁.label = t.label := (unmark_name_label t).2.1
    rw [h4, h3, h2, h1]
  have hne₄ : t₄.label.Nonempty := ht₄_lab ▸ hne
  obtain ⟨t₅, ht₅⟩ : ∃ t₅, t₄.pruneEmpty = some t₅ := by
    cases h4eq : t₄ with
    | mk n l m cs =>
      rw [h4eq] at hne₄
      exact ⟨⟨n, l, m, cs.filterMap SafraNode.pruneEmpty⟩,
        by rw [SafraNode.pruneEmpty_mk]; simp [hne₄]⟩
  have ht₅_spec := pruneEmpty_spec_ext t₄ t₅ ht₅
  refine ⟨t₅.verticalMerge, ?_, ?_, ?_⟩
  · rw [SafraTree.root?_step, ht, Option.bind_some]
    change (((t₄.pruneEmpty).map SafraNode.verticalMerge)) = some t₅.verticalMerge
    rw [ht₅, Option.map_some]
  · rw [(verticalMerge_name_label t₅).1, ht₅_spec.1, ht₄_name]
  · rw [(verticalMerge_name_label t₅).2, ht₅_spec.2.1, ht₄_lab]

theorem safraTree_step_surviving_node (succ : Q → Finset Q) (accept : Finset Q)
    (T : SafraTree Q) {j : ℕ}
    (h1 : T.containsName j = true) (h2 : (T.step succ accept).containsName j = true) :
    (T.step succ accept).labelOf j ⊆ (T.labelOf j).biUnion succ ∧
    childrenUnionOf (T.step succ accept) j ⊆
      (childrenUnionOf T j ∪ (T.labelOf j ∩ accept)).biUnion succ ∧
    ((T.step succ accept).isMarked j = true →
      (T.step succ accept).labelOf j ⊆
        (childrenUnionOf T j ∪ (T.labelOf j ∩ accept)).biUnion succ ∧
      childrenUnionOf (T.step succ accept) j = ∅) := by
  rw [containsName_tree_eq] at h1 h2
  cases hr : T.root? with
  | none => simp [hr] at h1
  | some t =>
    rw [hr] at h1
    cases hr' : (T.step succ accept).root? with
    | none => simp [hr'] at h2
    | some t' =>
      rw [hr'] at h2
      dsimp only at h1 h2
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h1
      obtain ⟨u₆, hu₆⟩ := Option.isSome_iff_exists.mp h2
      have hw := SafraTree.isWellFormed_root hr
      have hw_if := SafraNode.isWellFormed_iff.mp hw
      have hnd_t : t.names.Nodup := hw_if.2.2.1
      have hcs_t : ChildSubset t := childSubset_of_isWellFormed hw
      have hr'_eq := hr'
      rw [SafraTree.root?_step, hr, Option.bind_some] at hr'_eq
      set t₁ := t.unmark
      set t₂ := t₁.spawn (2 * Fintype.card Q) accept
      set t₃ := t₂.powersetStep succ
      set t₄ := t₃.horizontalMerge
      change (t₄.pruneEmpty.map SafraNode.verticalMerge) = some t' at hr'_eq
      cases hp : t₄.pruneEmpty with
      | none => simp [hp] at hr'_eq
      | some t₅ =>
        simp only [hp, Option.map_some, Option.some.injEq] at hr'_eq
        have hr_step : (T.step succ accept).root? = some t₅.verticalMerge := by
          rw [hr', ← hr'_eq]
        subst hr'_eq
        obtain ⟨hnd₂, hcs₂, hnode₂, hnd₃, hcs₃, hnd₄, hcs₄, hnd₅, hm₅⟩ :=
          step_stages_inv succ accept hw hp
        have hh := horizMerge_props t₃
        have hp_spec := pruneEmpty_spec_ext t₄ t₅ hp
        obtain ⟨u₅, hu₅, rfl⟩ := nodeOf?_verticalMerge t₅ hnd₅ j u₆ hu₆
        have hu₄_bind := hp_spec.2.2.2.2.2.2.2.2 hnd₄ hcs₄ j
        rw [hu₅] at hu₄_bind
        cases hu₄_eq : nodeOf? t₄ j with
        | none => simp [hu₄_eq] at hu₄_bind
        | some u₄ =>
          rw [hu₄_eq, Option.bind_some] at hu₄_bind
          have hu₅_spec := pruneEmpty_spec_ext u₄ u₅ hu₄_bind.symm
          have hj_t₄ : j ∈ t₄.names := (nodeOf?_isSome_iff t₄ j).mp (by simp [hu₄_eq])
          have hj_t₃ : j ∈ t₃.names := hh.1 ▸ hj_t₄
          obtain ⟨u₃, hu₃⟩ := Option.isSome_iff_exists.mp ((nodeOf?_isSome_iff t₃ j).mpr hj_t₃)
          obtain ⟨S_anc, u₄', hu₄', heq_u₄⟩ := hh.2.2.2.2.2.2 hnd₃ j hj_t₃ u₃ hu₃
          rw [hu₄_eq] at hu₄'; injection hu₄' with htmp; subst htmp
          have hj_t₁ : j ∈ t₁.names := by
            have hj_t : j ∈ t.names := (nodeOf?_isSome_iff t j).mp (by simp [hu])
            exact names_unmark t ▸ hj_t
          have hu₁ : nodeOf? t₁ j = some u.unmark := by rw [nodeOf?_unmark, hu, Option.map_some]
          obtain ⟨u₂, hu₂, _, hu₂_lab, hu₂_cu, _⟩ := hnode₂ j hj_t₁ u.unmark hu₁
          have hu₃_eq : nodeOf? t₃ j = some (u₂.powersetStep succ) := by
            rw [nodeOf?_powersetStep, hu₂, Option.map_some]
          rw [hu₃] at hu₃_eq; injection hu₃_eq with htmp; subst htmp
          have hu₁_lab : u.unmark.label = u.label := (unmark_name_label u).2.1
          have hu₁_cu : u.unmark.childrenUnion = u.childrenUnion := childrenUnion_unmark u
          have hu₄_lab : u₄.label = (u₂.label.biUnion succ) \ S_anc := by
            rw [heq_u₄, SafraNode.label_removeStates, SafraNode.label_horizontalMerge,
              (powersetStep_name_label succ u₂).2.1]
          have hu₄_cu : u₄.childrenUnion = (u₂.childrenUnion.biUnion succ) \ S_anc := by
            rw [heq_u₄, childrenUnion_removeStates, (horizMerge_props _).2.2.2.1,
              childrenUnion_powersetStep]
          have hT_lab : T.labelOf j = u.label := by
            rw [labelOf_tree_eq, hr]; dsimp only; rw [hu]
          have hT_cu : childrenUnionOf T j = u.childrenUnion := by
            rw [childrenUnionOf_def, hr]; dsimp only; rw [hu]
          have hT'_lab : (T.step succ accept).labelOf j = u₅.verticalMerge.label := by
            rw [labelOf_tree_eq, hr_step]; dsimp only; rw [hu₆]
          have hT'_cu :
              childrenUnionOf (T.step succ accept) j = u₅.verticalMerge.childrenUnion := by
            rw [childrenUnionOf_def, hr_step]; dsimp only; rw [hu₆]
          have hlab_sub : u₅.verticalMerge.label ⊆ (u.label).biUnion succ := by
            rw [(verticalMerge_name_label u₅).2, hu₅_spec.2.1, hu₄_lab, hu₂_lab, hu₁_lab]
            exact Finset.sdiff_subset
          have hcu_sub :
              u₄.childrenUnion ⊆ (u.childrenUnion ∪ (u.label ∩ accept)).biUnion succ := by
            rw [hu₄_cu, hu₂_cu, hu₁_cu, hu₁_lab]
            exact Finset.sdiff_subset
          have hvm_cu_sub : u₅.verticalMerge.childrenUnion ⊆ u₅.childrenUnion := by
            cases hu₅_eq : u₅ with
            | mk n₅ l₅ m₅ cs₅ =>
              rw [SafraNode.verticalMerge_mk]; dsimp only
              split_ifs
              · rw [SafraNode.childrenUnion_leaf]; exact Finset.empty_subset _
              · intro q hq
                rw [SafraNode.childrenUnion_mk, mem_foldl_union] at hq
                rcases hq with ⟨d, hd, hqd⟩
                rcases List.mem_map.mp hd with ⟨c, hc, rfl⟩
                rw [(verticalMerge_name_label c).2] at hqd
                exact SafraNode.mem_childrenUnion_iff.mpr ⟨c, hc, hqd⟩
          refine ⟨by rw [hT'_lab, hT_lab]; exact hlab_sub,
            by
              rw [hT'_cu, hT_cu, hT_lab]
              exact hvm_cu_sub.trans (hu₅_spec.2.2.2.2.2.2.2.1 ▸ hcu_sub), ?_⟩
          intro hmk
          rw [isMarked_tree_eq, hr_step] at hmk
          dsimp only at hmk
          rw [hu₆] at hmk
          dsimp only at hmk
          have hm₅_u : AllMarkedFalse u₅ := allMarkedFalse_nodeOf? hm₅ hu₅
          cases hu₅_eq : u₅ with
          | mk n₅ l₅ m₅ cs₅ =>
            rw [hu₅_eq] at hm₅_u hmk hu₅_spec
            have hm₅_f : m₅ = false := (allMarkedFalse_iff.mp hm₅_u).1
            rw [SafraNode.verticalMerge_mk] at hmk
            dsimp only at hmk
            split_ifs at hmk with hcond
            · have hfold : (cs₅.map SafraNode.verticalMerge).foldl (fun acc c ↦ acc ∪ c.label) ∅ =
                  (⟨n₅, l₅, m₅, cs₅⟩ : SafraNode Q).childrenUnion := by
                ext q
                simp only [mem_foldl_union, List.mem_map, SafraNode.childrenUnion_mk]
                constructor
                · rintro ⟨d, ⟨c, hc, rfl⟩, hqd⟩
                  exact ⟨c, hc, (verticalMerge_name_label c).2 ▸ hqd⟩
                · rintro ⟨c, hc, hqc⟩
                  exact ⟨c.verticalMerge, ⟨c, hc, rfl⟩, (verticalMerge_name_label c).2.symm ▸ hqc⟩
              have hl_eq : l₅ = (⟨n₅, l₅, m₅, cs₅⟩ : SafraNode Q).childrenUnion := by
                have h2 := ((Bool.and_eq_true _ _).mp hcond).2
                simp only [beq_iff_eq] at h2
                rw [hfold] at h2
                exact h2.symm
              have hvm_eq : (⟨n₅, l₅, m₅, cs₅⟩ : SafraNode Q).verticalMerge =
                  ⟨n₅, l₅, true, []⟩ := by
                rw [SafraNode.verticalMerge_mk]; dsimp only
                simp only [hcond, ↓reduceIte]
              refine ⟨?_, ?_⟩
              · rw [hT'_lab, hu₅_eq, hvm_eq, hT_cu, hT_lab]
                change l₅ ⊆ _
                rw [hl_eq, hu₅_spec.2.2.2.2.2.2.2.1]
                exact hcu_sub
              · rw [hT'_cu, hu₅_eq, hvm_eq]
                exact SafraNode.childrenUnion_leaf _ _ _
            · simp [hm₅_f] at hmk

theorem safraTree_step_child_track (succ : Q → Finset Q) (accept : Finset Q)
    (T : SafraTree Q) {j : ℕ}
    (h1 : T.containsName j = true) (h2 : (T.step succ accept).containsName j = true)
    (hnotm : (T.step succ accept).isMarked j = false)
    {p q : Q} (hp : p ∈ T.labelOf j) (hqp : q ∈ succ p)
    (hq : q ∈ (T.step succ accept).labelOf j) :
    (p ∈ accept → q ∈ childrenUnionOf (T.step succ accept) j) ∧
    (∀ (k : ℕ) (hk : k < (childrenOf T j).length),
      p ∈ (childrenOf T j)[k].label →
      ∃ (k' : ℕ) (_ : k' ≤ k) (hk' : k' < (childrenOf (T.step succ accept) j).length),
        q ∈ (childrenOf (T.step succ accept) j)[k'].label ∧
        (k' = k → (childrenOf (T.step succ accept) j)[k'].name = (childrenOf T j)[k].name)) := by
  rw [containsName_tree_eq] at h1 h2
  cases hr : T.root? with
  | none => simp [hr] at h1
  | some t =>
    rw [hr] at h1
    cases hr' : (T.step succ accept).root? with
    | none => simp [hr'] at h2
    | some t' =>
      rw [hr'] at h2
      dsimp only at h1 h2
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h1
      obtain ⟨u₆, hu₆⟩ := Option.isSome_iff_exists.mp h2
      have hw := SafraTree.isWellFormed_root hr
      have hw_if := SafraNode.isWellFormed_iff.mp hw
      have hnd_t : t.names.Nodup := hw_if.2.2.1
      have hcs_t : ChildSubset t := childSubset_of_isWellFormed hw
      have hr'_eq := hr'
      rw [SafraTree.root?_step, hr, Option.bind_some] at hr'_eq
      set t₁ := t.unmark
      set t₂ := t₁.spawn (2 * Fintype.card Q) accept
      set t₃ := t₂.powersetStep succ
      set t₄ := t₃.horizontalMerge
      change (t₄.pruneEmpty.map SafraNode.verticalMerge) = some t' at hr'_eq
      cases hp_root : t₄.pruneEmpty with
      | none => simp [hp_root] at hr'_eq
      | some t₅ =>
        simp only [hp_root, Option.map_some, Option.some.injEq] at hr'_eq
        have hr_step : (T.step succ accept).root? = some t₅.verticalMerge := by
          rw [hr', ← hr'_eq]
        subst hr'_eq
        obtain ⟨hnd₂, hcs₂, hnode₂, hnd₃, hcs₃, hnd₄, hcs₄, hnd₅, hm₅⟩ :=
          step_stages_inv succ accept hw hp_root
        have hh := horizMerge_props t₃
        have hp_spec := pruneEmpty_spec_ext t₄ t₅ hp_root
        obtain ⟨u₅, hu₅, rfl⟩ := nodeOf?_verticalMerge t₅ hnd₅ j u₆ hu₆
        have hu₄_bind := hp_spec.2.2.2.2.2.2.2.2 hnd₄ hcs₄ j
        rw [hu₅] at hu₄_bind
        cases hu₄_eq : nodeOf? t₄ j with
        | none => simp [hu₄_eq] at hu₄_bind
        | some u₄ =>
          rw [hu₄_eq, Option.bind_some] at hu₄_bind
          have hu₅_spec := pruneEmpty_spec_ext u₄ u₅ hu₄_bind.symm
          have hj_t₄ : j ∈ t₄.names := (nodeOf?_isSome_iff t₄ j).mp (by simp [hu₄_eq])
          have hj_t₃ : j ∈ t₃.names := hh.1 ▸ hj_t₄
          obtain ⟨u₃, hu₃⟩ := Option.isSome_iff_exists.mp ((nodeOf?_isSome_iff t₃ j).mpr hj_t₃)
          obtain ⟨S_anc, u₄', hu₄', heq_u₄⟩ := hh.2.2.2.2.2.2 hnd₃ j hj_t₃ u₃ hu₃
          rw [hu₄_eq] at hu₄'; injection hu₄' with htmp; subst htmp
          have hj_t₁ : j ∈ t₁.names :=
            names_unmark t ▸ (nodeOf?_isSome_iff t j).mp (by simp [hu])
          have hu₁ : nodeOf? t₁ j = some u.unmark := by rw [nodeOf?_unmark, hu, Option.map_some]
          obtain ⟨u₂, hu₂, _, hu₂_lab, hu₂_cu, hu₂_len, hu₂_get⟩ := hnode₂ j hj_t₁ u.unmark hu₁
          have hu₃_eq : nodeOf? t₃ j = some (u₂.powersetStep succ) := by
            rw [nodeOf?_powersetStep, hu₂, Option.map_some]
          rw [hu₃] at hu₃_eq; injection hu₃_eq with htmp; subst htmp
          have hm₅_u : AllMarkedFalse u₅ := allMarkedFalse_nodeOf? hm₅ hu₅
          have hnotm_u : u₅.verticalMerge.marked = false := by
            rw [isMarked_tree_eq, hr_step] at hnotm
            dsimp only at hnotm
            rw [hu₆] at hnotm
            exact hnotm
          have hvm_cs : ∃ n₅ l₅ m₅ cs₅, u₅ = ⟨n₅, l₅, m₅, cs₅⟩ ∧
              u₅.verticalMerge = ⟨n₅, l₅, m₅, cs₅.map SafraNode.verticalMerge⟩ := by
            cases hu₅_eq : u₅ with
            | mk n₅ l₅ m₅ cs₅ =>
              refine ⟨n₅, l₅, m₅, cs₅, rfl, ?_⟩
              rw [SafraNode.verticalMerge_mk]; dsimp only
              split_ifs with hcond
              · rw [hu₅_eq, SafraNode.verticalMerge_mk] at hnotm_u; dsimp only at hnotm_u
                simp only [hcond, ↓reduceIte] at hnotm_u; simp at hnotm_u
              · rfl
          rcases hvm_cs with ⟨n₅, l₅, m₅, cs₅, hu₅_eq, hvm_eq⟩
          have hq_not_S : q ∉ S_anc := by
            rw [labelOf_tree_eq, hr_step] at hq
            dsimp only at hq
            rw [hu₆] at hq
            dsimp only at hq
            rw [(verticalMerge_name_label u₅).2, hu₅_spec.2.1,
              heq_u₄, SafraNode.label_removeStates, SafraNode.label_horizontalMerge,
              Finset.mem_sdiff] at hq
            exact hq.2
          have hvm_cu_eq : u₅.verticalMerge.childrenUnion = u₅.childrenUnion := by
            rw [hvm_eq, hu₅_eq]
            ext x
            simp only [SafraNode.childrenUnion_mk, mem_foldl_union, List.mem_map]
            constructor
            · rintro ⟨d, ⟨c, hc, rfl⟩, hxd⟩
              exact ⟨c, hc, (verticalMerge_name_label c).2 ▸ hxd⟩
            · rintro ⟨c, hc, hxc⟩
              exact ⟨c.verticalMerge, ⟨c, hc, rfl⟩, (verticalMerge_name_label c).2.symm ▸ hxc⟩
          have hchildren_T : childrenOf T j = u.children := by
            rw [childrenOf_def, hr]; dsimp only; rw [hu]
          have hchildren_T' :
              childrenOf (T.step succ accept) j = cs₅.map SafraNode.verticalMerge := by
            rw [childrenOf_def, hr_step]; dsimp only; rw [hu₆, hvm_eq]
          refine ⟨?_, ?_⟩
          · intro hp_acc
            have hp_u : p ∈ u.label := by
              rw [labelOf_tree_eq, hr] at hp; dsimp only at hp; rw [hu] at hp; exact hp
            have hq_u₂_cu : q ∈ (u₂.childrenUnion).biUnion succ := by
              rw [Finset.mem_biUnion]
              refine ⟨p, ?_, hqp⟩
              rw [hu₂_cu, Finset.mem_union, Finset.mem_inter]
              exact Or.inr ⟨by rw [(unmark_name_label u).2.1]; exact hp_u, hp_acc⟩
            have hq_u₃_cu : q ∈ (u₂.powersetStep succ).childrenUnion := by
              rw [childrenUnion_powersetStep]; exact hq_u₂_cu
            have hq_u₄_cu : q ∈ u₄.childrenUnion := by
              rw [heq_u₄, childrenUnion_removeStates, (horizMerge_props _).2.2.2.1,
                Finset.mem_sdiff]
              exact ⟨hq_u₃_cu, hq_not_S⟩
            rw [childrenUnionOf_def, hr_step]; dsimp only; rw [hu₆]
            dsimp only
            rw [hvm_cu_eq, hu₅_spec.2.2.2.2.2.2.2.1]
            exact hq_u₄_cu
          · intro k hk hp_ck
            have hk_u : k < u.children.length := by simpa [hchildren_T] using hk
            have hp_uk : p ∈ u.children[k].label := by simpa [hchildren_T] using hp_ck
            have hu1_cs : u.unmark.children = u.children.map SafraNode.unmark :=
              (unmark_name_label u).2.2
            have hk_u₁ : k < u.unmark.children.length := by simp [hu1_cs, hk_u]
            have hp_u₁k : p ∈ u.unmark.children[k].label := by
              simp only [hu1_cs, List.getElem_map]
              rw [(unmark_name_label u.children[k]).2.1]
              exact hp_uk
            have hname_u₁k : u.unmark.children[k].name = u.children[k].name := by
              simp only [hu1_cs, List.getElem_map]
              exact (unmark_name_label u.children[k]).1
            have hk_u₂ : k < u₂.children.length := Nat.lt_of_lt_of_le hk_u₁ hu₂_len
            have hget₂ := hu₂_get k hk_u₁ hk_u₂
            have hp_u₂k : p ∈ u₂.children[k].label := hget₂.2 ▸ hp_u₁k
            have hname_u₂k : u₂.children[k].name = u.children[k].name := hget₂.1.trans hname_u₁k
            have hps_cs : (u₂.powersetStep succ).children =
                u₂.children.map (SafraNode.powersetStep succ) :=
              (powersetStep_name_label succ u₂).2.2
            cases hu₃_mk : u₂.powersetStep succ with
            | mk n₃ l₃ m₃ cs₃ =>
              have hcs3_eq : cs₃ = u₂.children.map (SafraNode.powersetStep succ) := by
                have h : (u₂.powersetStep succ).children = cs₃ := by rw [hu₃_mk]
                exact h.symm.trans hps_cs
              have hk_u₃ : k < cs₃.length := by rw [hcs3_eq, List.length_map]; exact hk_u₂
              have hq_u₃k : q ∈ cs₃[k].label := by
                simp only [hcs3_eq, List.getElem_map, (powersetStep_name_label succ _).2.1,
                  Finset.mem_biUnion]
                exact ⟨p, hp_u₂k, hqp⟩
              have hname_u₃k : cs₃[k].name = u.children[k].name := by
                simp only [hcs3_eq, List.getElem_map, (powersetStep_name_label succ _).1]
                exact hname_u₂k
              have hu₄_eq_mk : u₄ = ⟨n₃, l₃ \ S_anc, m₃,
                  (SafraNode.horizMergeAux ∅ cs₃).map (SafraNode.removeStates S_anc)⟩ := by
                rw [heq_u₄, hu₃_mk, SafraNode.horizontalMerge_mk, SafraNode.removeStates_mk]
              have hu₄_cs : u₄.children =
                  (SafraNode.horizMergeAux ∅ cs₃).map (SafraNode.removeStates S_anc) := by
                rw [hu₄_eq_mk]
              obtain ⟨i, hi_le, hqi⟩ := horizMergeAux_prefix_mem cs₃ ∅ k hk_u₃ hq_u₃k (by simp)
              have hi_len_cs : i < (SafraNode.horizMergeAux ∅ cs₃).length := by
                rw [(horizMergeAux_getElem ∅ cs₃).1]; omega
              have hi_len : i < u₄.children.length := by
                rw [hu₄_cs, List.length_map]; exact hi_len_cs
              have hget_u₄i : u₄.children[i] =
                  SafraNode.removeStates S_anc (SafraNode.horizMergeAux ∅ cs₃)[i] := by
                simp only [hu₄_cs, List.getElem_map]
              have hq_u₄i : q ∈ u₄.children[i].label := by
                rw [hget_u₄i, SafraNode.label_removeStates, Finset.mem_sdiff]
                exact ⟨hqi, hq_not_S⟩
              have hname_u₄i : u₄.children[i].name = (cs₃[i]'(by omega)).name := by
                rw [hget_u₄i, removeStates_name]
                exact ((horizMergeAux_getElem ∅ cs₃).2 i (by omega)).1
              have hne_u₄i : (u₄.children[i]).label.Nonempty := ⟨q, hq_u₄i⟩
              obtain ⟨c₅, hc₅⟩ : ∃ c₅, (u₄.children[i]).pruneEmpty = some c₅ := by
                cases hci : u₄.children[i] with
                | mk cn cl cm ccs =>
                  rw [hci] at hne_u₄i
                  exact ⟨⟨cn, cl, cm, ccs.filterMap SafraNode.pruneEmpty⟩,
                    by rw [SafraNode.pruneEmpty_mk]; simp [hne_u₄i]⟩
              have hc₅_spec := pruneEmpty_spec_ext (u₄.children[i]) c₅ hc₅
              obtain ⟨k', hk'le, hk'len, hk'get⟩ :=
                filterMap_getElem_of_eq_some SafraNode.pruneEmpty u₄.children i hi_len c₅ hc₅
              have hcs5_eq : cs₅ = u₄.children.filterMap SafraNode.pruneEmpty := by
                have h := hu₅_spec.2.2.2.1
                rw [hu₅_eq] at h
                exact h
              have hk'len_cs5 : k' < cs₅.length := hcs5_eq ▸ hk'len
              have hget_cs5 : cs₅[k'] = c₅ := by
                simp only [hcs5_eq] at hk'get ⊢; exact hk'get
              have hk'len_vm : k' < (childrenOf (T.step succ accept) j).length := by
                rw [hchildren_T', List.length_map]; exact hk'len_cs5
              have hget_vm : (childrenOf (T.step succ accept) j)[k'] = c₅.verticalMerge := by
                simp only [hchildren_T', List.getElem_map, hget_cs5]
              refine ⟨k', le_trans hk'le hi_le, hk'len_vm, ?_, ?_⟩
              · rw [hget_vm, (verticalMerge_name_label c₅).2, hc₅_spec.2.1]
                exact hq_u₄i
              · intro heq_k
                have heq_ik : i = k := by omega
                rw [hget_vm, (verticalMerge_name_label c₅).1, hc₅_spec.1, hname_u₄i]
                have hcs3_eq' : cs₃[i]'(by omega) = cs₃[k]'hk_u₃ := by congr 1
                rw [hcs3_eq']
                simpa [hchildren_T] using hname_u₃k

end SafraStepInvariants

attribute [nolint defsWithUnderscore] safraRun

end Papers.arxiv_2204_06079
