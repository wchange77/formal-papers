module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun, and Zaiwen Wen, "A Learning Method with
Gap-Aware Generation for Heterogeneous DAG Scheduling", arXiv:2603.23249 (v2),
https://arxiv.org/abs/2603.23249v2. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2603_23249.Problem
public import Mathlib.Data.Finset.Sort

/-!
# Action Sequences and Commutation Equivalence

Formalization of compatible task-pool actions, valid action sequences $\Omega_{\mathrm{action}}$,
cross-pool adjacent transpositions, the equivalence relation $\sim$, and canonical pool-sorted
action sequences from Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun, and Zaiwen Wen,
*A Learning Method with Gap-Aware Generation for Heterogeneous DAG Scheduling*,
`arXiv:2603.23249v2` (`https://arxiv.org/abs/2603.23249v2`):

- **Action space and sequences**: `IsActionCompatible`, `IsActionSeq`, `IsActionSeq.length_eq`,
  `IsActionSeq.compatible`, `IsActionSeq.nodup`, `IsActionSeq.exists_mem_of_vertex`,
  `IsActionSeq.eq_of_mem_of_mem`.
- **Cross-pool commutation equivalence**: `ActionSeqAdjSwap`, `ActionSeqRel`,
  `actionSeqRel_equivalence`, `ActionSeqRel.perm`, `ActionSeqRel.isActionSeq_iff`,
  `ActionSeqRel.filter_pool_eq`.
- **Canonical forms**: `canonicalActionSeq`, `actionSeqRel_canonicalActionSeq`,
  `actionSeqRel_iff_canonicalActionSeq_eq`, `isActionSeq_canonicalActionSeq_iff`,
  `actionSeqSetoid`.

## Main declarations

- `Papers.arxiv_2603_23249.IsActionCompatible`, `Papers.arxiv_2603_23249.IsActionSeq`
- `Papers.arxiv_2603_23249.ActionSeqAdjSwap`, `Papers.arxiv_2603_23249.ActionSeqRel`
- `Papers.arxiv_2603_23249.canonicalActionSeq`,
  `Papers.arxiv_2603_23249.actionSeqRel_iff_canonicalActionSeq_eq`,
  `Papers.arxiv_2603_23249.actionSeqSetoid`

## Source correspondence

- `DAG_scheduling-arxiv.tex`:
  - Section 2.2 (lines 184–188): `IsActionCompatible`.
  - Section 3.1 (lines 220–230) & Proposition 1 (`\label{prop:canical-representation-action-seq}`,
    parts (a)–(b)): `IsActionSeq`, `ActionSeqAdjSwap`, `ActionSeqRel`, `canonicalActionSeq`,
    `actionSeqRel_canonicalActionSeq`, `actionSeqRel_iff_canonicalActionSeq_eq`, `actionSeqSetoid`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_23249

open Finset Function Relation

section ActionSpaceAndCommutation

variable {V C : Type*} {r : ℕ}

/-- A task-pool action `(v, c)` is compatible with instance `P` if pool `c` meets all resource
demands of task `v` and `P.compat v c > 0`. -/
@[expose] def IsActionCompatible (P : Problem V C r) (a : V × C) : Prop :=
  (∀ l : Fin r, P.demand a.1 l ≤ P.capacity a.2 l) ∧ 0 < P.compat a.1 a.2

lemma isActionCompatible_def (P : Problem V C r) (a : V × C) :
    IsActionCompatible P a =
      ((∀ l : Fin r, P.demand a.1 l ≤ P.capacity a.2 l) ∧ 0 < P.compat a.1 a.2) := rfl

@[simp, grind =] theorem isActionCompatible_iff {P : Problem V C r} {a : V × C} :
    IsActionCompatible P a ↔
      (∀ l : Fin r, P.demand a.1 l ≤ P.capacity a.2 l) ∧ 0 < P.compat a.1 a.2 := .rfl

/-- An action sequence `ω` is valid for instance `P` if it schedules `Fintype.card V` actions,
every action in `ω` is compatible with `P`, and each task appears at most once. -/
@[expose] def IsActionSeq [Fintype V] (P : Problem V C r) (ω : List (V × C)) : Prop :=
  ω.length = Fintype.card V ∧ (∀ a ∈ ω, IsActionCompatible P a) ∧ (ω.map Prod.fst).Nodup

lemma isActionSeq_def [Fintype V] (P : Problem V C r) (ω : List (V × C)) :
    IsActionSeq P ω =
      (ω.length = Fintype.card V ∧ (∀ a ∈ ω, IsActionCompatible P a) ∧
        (ω.map Prod.fst).Nodup) := rfl

@[simp, grind =] theorem isActionSeq_iff [Fintype V] {P : Problem V C r} {ω : List (V × C)} :
    IsActionSeq P ω ↔
      ω.length = Fintype.card V ∧ (∀ a ∈ ω, IsActionCompatible P a) ∧
        (ω.map Prod.fst).Nodup := .rfl

/-- Length of a valid action sequence equals `Fintype.card V`. -/
theorem IsActionSeq.length_eq [Fintype V] {P : Problem V C r} {ω : List (V × C)}
    (hω : IsActionSeq P ω) : ω.length = Fintype.card V := hω.1

/-- Every action in a valid action sequence is compatible with `P`. -/
theorem IsActionSeq.compatible [Fintype V] {P : Problem V C r} {ω : List (V × C)}
    (hω : IsActionSeq P ω) {a : V × C} (ha : a ∈ ω) : IsActionCompatible P a := hω.2.1 a ha

/-- Task identifiers in a valid action sequence have no duplicates. -/
theorem IsActionSeq.nodup [Fintype V] {P : Problem V C r} {ω : List (V × C)}
    (hω : IsActionSeq P ω) : (ω.map Prod.fst).Nodup := hω.2.2

/-- Every task appears in a valid action sequence. -/
theorem IsActionSeq.exists_mem_of_vertex [Fintype V] {P : Problem V C r}
    {ω : List (V × C)} (hω : IsActionSeq P ω) (v : V) : ∃ c : C, (v, c) ∈ ω := by
  classical
  have hcard : (ω.map Prod.fst).toFinset.card = (Finset.univ : Finset V).card := by
    rw [List.toFinset_card_of_nodup hω.nodup, List.length_map, hω.length_eq, Finset.card_univ]
  have huniv : (ω.map Prod.fst).toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
  obtain ⟨⟨u, c⟩, hmem, rfl⟩ :=
    List.mem_map.mp (List.mem_toFinset.mp (huniv ▸ Finset.mem_univ v))
  exact ⟨c, hmem⟩

private lemma eq_of_nodup_map_fst {ω : List (V × C)} (hnodup : (ω.map Prod.fst).Nodup)
    {v : V} {c₁ c₂ : C} (h₁ : (v, c₁) ∈ ω) (h₂ : (v, c₂) ∈ ω) : c₁ = c₂ := by
  induction ω with
  | nil => simp at h₁
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp h₁ with h₁' | h₁' <;> rcases List.mem_cons.mp h₂ with h₂' | h₂'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁'; obtain ⟨-, rfl⟩ := Prod.mk.inj h₂'; rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁'
      exact (hnodup.1 (List.mem_map.mpr ⟨(hd.1, c₂), h₂', rfl⟩)).elim
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂'
      exact (hnodup.1 (List.mem_map.mpr ⟨(hd.1, c₁), h₁', rfl⟩)).elim
    · exact ih hnodup.2 h₁' h₂'

/-- A task appears with a unique assigned pool in a valid action sequence. -/
theorem IsActionSeq.eq_of_mem_of_mem [Fintype V] {P : Problem V C r} {ω : List (V × C)}
    (hω : IsActionSeq P ω) {v : V} {c₁ c₂ : C} (h₁ : (v, c₁) ∈ ω) (h₂ : (v, c₂) ∈ ω) :
    c₁ = c₂ := eq_of_nodup_map_fst hω.nodup h₁ h₂

/-- Single adjacent transposition on action sequences, swapping `(v₁, c₁)` and `(v₂, c₂)` when
they target distinct resource pools (`c₁ ≠ c₂`). -/
inductive ActionSeqAdjSwap (P : Problem V C r) :
    List (V × C) → List (V × C) → Prop where
  | swap (l₁ l₂ : List (V × C)) (v₁ v₂ : V) (c₁ c₂ : C) (hne : c₁ ≠ c₂) :
      ActionSeqAdjSwap P (l₁ ++ (v₁, c₁) :: (v₂, c₂) :: l₂)
        (l₁ ++ (v₂, c₂) :: (v₁, c₁) :: l₂)

/-- Adjacent cross-pool transposition is symmetric. -/
theorem ActionSeqAdjSwap.symm {P : Problem V C r} {ω₁ ω₂ : List (V × C)}
    (h : ActionSeqAdjSwap P ω₁ ω₂) : ActionSeqAdjSwap P ω₂ ω₁ := by
  rcases h with ⟨l₁, l₂, v₁, v₂, c₁, c₂, hne⟩; exact .swap l₁ l₂ v₂ v₁ c₂ c₁ hne.symm

/-- Adjacent cross-pool transposition is a list permutation. -/
theorem ActionSeqAdjSwap.perm {P : Problem V C r} {ω₁ ω₂ : List (V × C)}
    (h : ActionSeqAdjSwap P ω₁ ω₂) : ω₁.Perm ω₂ := by
  rcases h with ⟨l₁, l₂, v₁, v₂, c₁, c₂, -⟩
  exact List.Perm.append_left l₁ (List.Perm.swap (v₂, c₂) (v₁, c₁) l₂)

/-- Adjacent cross-pool transposition preserves `IsActionSeq P`. -/
theorem ActionSeqAdjSwap.isActionSeq_iff [Fintype V] {P : Problem V C r}
    {ω₁ ω₂ : List (V × C)} (h : ActionSeqAdjSwap P ω₁ ω₂) :
    IsActionSeq P ω₁ ↔ IsActionSeq P ω₂ := by
  have hp := h.perm
  rw [isActionSeq_def, isActionSeq_def, hp.length_eq, (hp.map Prod.fst).nodup_iff]
  simp only [hp.mem_iff]

/-- Adjacent cross-pool transposition preserves the subsequence of actions on any fixed pool `c`.
-/
theorem ActionSeqAdjSwap.filter_pool_eq [DecidableEq C] {P : Problem V C r}
    {ω₁ ω₂ : List (V × C)} (h : ActionSeqAdjSwap P ω₁ ω₂) (c : C) :
    ω₁.filter (fun a ↦ decide (a.2 = c)) = ω₂.filter (fun a ↦ decide (a.2 = c)) := by
  rcases h with ⟨l₁, l₂, v₁, v₂, c₁, c₂, hne⟩
  simp only [List.filter_append, List.filter_cons, decide_eq_true_eq]
  by_cases h1 : c₁ = c <;> by_cases h2 : c₂ = c
  · exact (hne (h1.trans h2.symm)).elim
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Equivalence relation on action sequences generated by adjacent swaps of actions on distinct
resource pools. -/
@[expose] def ActionSeqRel (P : Problem V C r) : List (V × C) → List (V × C) → Prop :=
  Relation.EqvGen (ActionSeqAdjSwap P)

lemma actionSeqRel_def (P : Problem V C r) :
    ActionSeqRel P = Relation.EqvGen (ActionSeqAdjSwap P) := rfl

/-- `ActionSeqRel P` is an equivalence relation on `List (V × C)`. -/
theorem actionSeqRel_equivalence (P : Problem V C r) : Equivalence (ActionSeqRel P) :=
  Relation.EqvGen.is_equivalence _

/-- Reflexivity of `ActionSeqRel P`. -/
theorem ActionSeqRel.refl {P : Problem V C r} (ω : List (V × C)) : ActionSeqRel P ω ω :=
  Relation.EqvGen.refl ω

/-- Symmetry of `ActionSeqRel P`. -/
theorem ActionSeqRel.symm {P : Problem V C r} {ω₁ ω₂ : List (V × C)}
    (h : ActionSeqRel P ω₁ ω₂) : ActionSeqRel P ω₂ ω₁ := Relation.EqvGen.symm _ _ h

/-- Transitivity of `ActionSeqRel P`. -/
theorem ActionSeqRel.trans {P : Problem V C r} {ω₁ ω₂ ω₃ : List (V × C)}
    (h₁ : ActionSeqRel P ω₁ ω₂) (h₂ : ActionSeqRel P ω₂ ω₃) : ActionSeqRel P ω₁ ω₃ :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

/-- Prepending an action preserves `ActionSeqRel P`. -/
theorem ActionSeqRel.cons {P : Problem V C r} {ω₁ ω₂ : List (V × C)}
    (h : ActionSeqRel P ω₁ ω₂) (a : V × C) : ActionSeqRel P (a :: ω₁) (a :: ω₂) := by
  induction h with
  | rel _ _ hxy =>
    rcases hxy with ⟨l₁, l₂, v₁, v₂, c₁, c₂, hne⟩
    exact Relation.EqvGen.rel _ _ (.swap (a :: l₁) l₂ v₁ v₂ c₁ c₂ hne)
  | refl x => exact ActionSeqRel.refl (a :: x)
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- `ActionSeqRel P`-equivalent action sequences are permutations of each other. -/
theorem ActionSeqRel.perm {P : Problem V C r} {ω₁ ω₂ : List (V × C)}
    (h : ActionSeqRel P ω₁ ω₂) : ω₁.Perm ω₂ := by
  induction h with
  | rel _ _ hxy => exact hxy.perm
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- `ActionSeqRel P` preserves membership of task-pool actions. -/
theorem ActionSeqRel.mem_iff {P : Problem V C r} {ω₁ ω₂ : List (V × C)}
    (h : ActionSeqRel P ω₁ ω₂) (a : V × C) : a ∈ ω₁ ↔ a ∈ ω₂ := h.perm.mem_iff

/-- `ActionSeqRel P` preserves and reflects `IsActionSeq P`. -/
theorem ActionSeqRel.isActionSeq_iff [Fintype V] {P : Problem V C r} {ω₁ ω₂ : List (V × C)}
    (h : ActionSeqRel P ω₁ ω₂) : IsActionSeq P ω₁ ↔ IsActionSeq P ω₂ := by
  induction h with
  | rel _ _ hxy => exact hxy.isActionSeq_iff
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- `ActionSeqRel P` preserves `IsActionSeq P`. -/
theorem ActionSeqRel.isActionSeq [Fintype V] {P : Problem V C r} {ω₁ ω₂ : List (V × C)}
    (h : ActionSeqRel P ω₁ ω₂) (h₁ : IsActionSeq P ω₁) : IsActionSeq P ω₂ :=
  h.isActionSeq_iff.mp h₁

/-- `ActionSeqRel P` preserves the subsequence of actions assigned to any pool `c`. -/
theorem ActionSeqRel.filter_pool_eq [DecidableEq C] {P : Problem V C r} {ω₁ ω₂ : List (V × C)}
    (h : ActionSeqRel P ω₁ ω₂) (c : C) :
    ω₁.filter (fun a ↦ decide (a.2 = c)) = ω₂.filter (fun a ↦ decide (a.2 = c)) := by
  induction h with
  | rel _ _ hxy => exact hxy.filter_pool_eq c
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Canonical pool-sorted action sequence obtained by extracting each pool's subsequence from `ω`
(preserving relative order within each pool) and concatenating them in increasing pool order. -/
@[expose] def canonicalActionSeq [Fintype C] [LinearOrder C] (ω : List (V × C)) : List (V × C) :=
  ((Finset.univ : Finset C).sort (· ≤ ·)).flatMap fun c ↦ ω.filter fun a ↦ decide (a.2 = c)

lemma canonicalActionSeq_def [Fintype C] [LinearOrder C] (ω : List (V × C)) :
    canonicalActionSeq ω =
      ((Finset.univ : Finset C).sort (· ≤ ·)).flatMap
        fun c ↦ ω.filter fun a ↦ decide (a.2 = c) := rfl

private lemma actionSeqRel_append_left {P : Problem V C r} :
    ∀ (L : List (V × C)) {ω₁ ω₂ : List (V × C)},
      ActionSeqRel P ω₁ ω₂ → ActionSeqRel P (L ++ ω₁) (L ++ ω₂)
  | [], _, _, h => h
  | a :: L, _, _, h => (actionSeqRel_append_left L h).cons a

private lemma actionSeqRel_append_right {P : Problem V C r} {ω₁ ω₂ : List (V × C)}
    (h : ActionSeqRel P ω₁ ω₂) (L₂ : List (V × C)) : ActionSeqRel P (ω₁ ++ L₂) (ω₂ ++ L₂) := by
  induction h with
  | rel _ _ hxy =>
    rcases hxy with ⟨l₁, l₂, v₁, v₂, c₁, c₂, hne⟩
    have h0 : ActionSeqRel P (l₁ ++ (v₁, c₁) :: (v₂, c₂) :: (l₂ ++ L₂))
        (l₁ ++ (v₂, c₂) :: (v₁, c₁) :: (l₂ ++ L₂)) :=
      Relation.EqvGen.rel _ _ (.swap l₁ (l₂ ++ L₂) v₁ v₂ c₁ c₂ hne)
    simpa only [List.append_assoc, List.cons_append] using h0
  | refl _ => exact ActionSeqRel.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma actionSeqRel_cons_append_of_ne {P : Problem V C r} (v : V) (c : C) :
    ∀ {L : List (V × C)}, (∀ a ∈ L, a.2 ≠ c) → ActionSeqRel P ((v, c) :: L) (L ++ [(v, c)])
  | [], _ => ActionSeqRel.refl [(v, c)]
  | (u, c') :: L, hne => by
    have hcc' : c ≠ c' := (hne (u, c') List.mem_cons_self).symm
    exact ActionSeqRel.trans
      (Relation.EqvGen.rel _ _ (ActionSeqAdjSwap.swap [] L v u c c' hcc'))
      ((actionSeqRel_cons_append_of_ne v c fun a ha ↦ hne a (List.mem_cons_of_mem _ ha)).cons
        (u, c'))

private lemma actionSeqRel_partition_pool [DecidableEq C] (P : Problem V C r) (c : C) :
    ∀ ω : List (V × C),
      ActionSeqRel P ω
        (ω.filter (fun a ↦ decide (a.2 = c)) ++ ω.filter (fun a ↦ !decide (a.2 = c)))
  | [] => ActionSeqRel.refl []
  | (v, c') :: t => by
    simp only [List.filter_cons]
    by_cases hc : c' = c
    · simp only [decide_eq_true hc, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      exact (actionSeqRel_partition_pool P c t).cons (v, c')
    · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      have hmove := actionSeqRel_cons_append_of_ne (P := P) v c'
        (L := t.filter (fun a ↦ decide (a.2 = c))) (fun a ha ↦ by
          have hac : a.2 = c := of_decide_eq_true (List.mem_filter.mp ha).2
          exact hac.symm ▸ Ne.symm hc)
      simpa only [List.cons_append, List.append_assoc, List.nil_append] using
        ((actionSeqRel_partition_pool P c t).cons (v, c')).trans
          (actionSeqRel_append_right hmove (t.filter (fun a ↦ !decide (a.2 = c))))

private lemma actionSeqRel_flatMap_pools [DecidableEq C] (P : Problem V C r) :
    ∀ (cs : List C) (ω : List (V × C)), cs.Nodup → (∀ a ∈ ω, a.2 ∈ cs) →
      ActionSeqRel P ω (cs.flatMap fun c ↦ ω.filter fun a ↦ decide (a.2 = c))
  | [], [], _, _ => ActionSeqRel.refl []
  | [], a :: _, _, hmem => by have := hmem a List.mem_cons_self; simp at this
  | c :: cs', ω, hnd, hmem => by
    rw [List.nodup_cons] at hnd; rw [List.flatMap_cons]
    let ω' := ω.filter (fun a ↦ !decide (a.2 = c))
    have hmem' : ∀ a ∈ ω', a.2 ∈ cs' := by
      intro a ha; obtain ⟨haω, hne⟩ := List.mem_filter.mp ha
      rcases List.mem_cons.mp (hmem a haω) with h1 | h2
      · simp [h1] at hne
      · exact h2
    have hfilt : ∀ c' ∈ cs',
        ω'.filter (fun a ↦ decide (a.2 = c')) = ω.filter (fun a ↦ decide (a.2 = c')) := by
      intro c' hc'; have hne : c' ≠ c := fun h ↦ hnd.1 (h ▸ hc')
      dsimp only [ω']; rw [List.filter_filter]
      refine List.filter_congr fun a _ ↦ ?_
      by_cases heq : a.2 = c' <;> simp [heq, hne]
    have hrec : ActionSeqRel P ω' (cs'.flatMap fun c' ↦ ω.filter fun a ↦ decide (a.2 = c')) := by
      rw [← List.flatMap_congr hfilt]; exact actionSeqRel_flatMap_pools P cs' ω' hnd.2 hmem'
    exact (actionSeqRel_partition_pool P c ω).trans (actionSeqRel_append_left _ hrec)

/-- Every action sequence is `ActionSeqRel P`-equivalent to its canonical pool-sorted form. -/
theorem actionSeqRel_canonicalActionSeq [Fintype C] [LinearOrder C] (P : Problem V C r)
    (ω : List (V × C)) : ActionSeqRel P ω (canonicalActionSeq ω) :=
  actionSeqRel_flatMap_pools P ((Finset.univ : Finset C).sort (· ≤ ·)) ω
    (Finset.sort_nodup Finset.univ (· ≤ ·)) (fun a _ ↦ by simp)

/-- Two action sequences are `ActionSeqRel P`-equivalent if and only if they have the same
canonical pool-sorted form. -/
theorem actionSeqRel_iff_canonicalActionSeq_eq [Fintype C] [LinearOrder C] (P : Problem V C r)
    (ω₁ ω₂ : List (V × C)) :
    ActionSeqRel P ω₁ ω₂ ↔ canonicalActionSeq ω₁ = canonicalActionSeq ω₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [canonicalActionSeq_def, canonicalActionSeq_def]
    exact List.flatMap_congr fun c _ ↦ h.filter_pool_eq c
  · exact (actionSeqRel_canonicalActionSeq P ω₁).trans
      (h ▸ (actionSeqRel_canonicalActionSeq P ω₂).symm)

/-- Canonicalization preserves and reflects `IsActionSeq P`. -/
theorem isActionSeq_canonicalActionSeq_iff [Fintype V] [Fintype C] [LinearOrder C]
    (P : Problem V C r) (ω : List (V × C)) :
    IsActionSeq P (canonicalActionSeq ω) ↔ IsActionSeq P ω :=
  (actionSeqRel_canonicalActionSeq P ω).isActionSeq_iff.symm

/-- Setoid on valid action sequences `{ω // IsActionSeq P ω}` induced by `ActionSeqRel P`. -/
@[expose] def actionSeqSetoid [Fintype V] (P : Problem V C r) :
    Setoid {ω : List (V × C) // IsActionSeq P ω} where
  r ω₁ ω₂ := ActionSeqRel P ω₁.1 ω₂.1
  iseqv :=
    { refl := fun ω ↦ ActionSeqRel.refl ω.1
      symm := fun h ↦ h.symm
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }

end ActionSpaceAndCommutation

end Papers.arxiv_2603_23249
