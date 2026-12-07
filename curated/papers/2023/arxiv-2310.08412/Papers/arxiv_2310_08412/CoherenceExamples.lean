module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Basile, "Non-reducible Modal
   Transition Systems", arXiv:2310.08412, https://arxiv.org/abs/2310.08412. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08412.Defs

/-!
# Incompleteness of Modal Refinement and Coherence Examples (Figures 1, 2, and 4)

This module formalizes Figures 1, 2, and 4 of Davide Basile, *Non-reducible Modal Transition
Systems* (`arXiv:2310.08412`, Sections 2–3):

- **Figure 1** (`fig:mtsrefinement`): incompleteness of modal refinement `⪯ₘ`, exhibiting MTSs
  `S` and `T` with `Impl_m(S) ⊆ Impl_m(T)` and `S ⋠ₘ T`.
- **Figure 2** (`fig:needCoherence`): non-NMTS systems `S` and `T` preserving non-deterministic
  choices with `Impl_m(S) ⊆ Impl_m(T)` and `S ⋠ₘ T`, demonstrating that NMTS is a strict subset
  of MTS.
- **Figure 4** (`fig:ConsistentNotSufficient`): pointed LTSs `I` and `I'` implementing Figure 2's
  `S` and `T`, the exact strong-bisimilarity characterization `J ∈ Impl_n(S) ↔ J ~ I ∨ J ~ I'`,
  and `Impl_n(S) ⊆ Impl_n(T)` with `S ⋠ₙ T` when `⪯ₙ` is applied to non-NMTS MTSs.
-/

public section

namespace Papers.arxiv_2310_08412

open Cslib

universe v w

/-! ### Figure 1 (`fig:mtsrefinement`): Incompleteness of Modal Refinement -/

section Figure1

/-- States of the left MTS `S` in Figure 1 (`fig:mtsrefinement`). -/
inductive Fig1SState : Type
  /-- Initial state `s̄`. -/
  | s0
  /-- Second state `s₁`. -/
  | s1
  deriving DecidableEq

/-- States of the right MTS `T` in Figure 1 (`fig:mtsrefinement`). -/
inductive Fig1TState : Type
  /-- Initial state `t̄`. -/
  | t0
  /-- Branch state `t₁` with necessary return transition. -/
  | t1
  /-- Terminal branch state `t₂`. -/
  | t2
  deriving DecidableEq

/-- The left MTS `S` of Figure 1 (`fig:mtsrefinement`): `s̄ —a→_∘ s₁ —a→_∘ s̄`. -/
def fig1S {Action : Type v} (a : Action) : MTS Fig1SState Action where
  init := .s0
  optTr s x s' :=
    match s, s' with
    | .s0, .s1 | .s1, .s0 => x = a
    | _, _ => False
  mustTr _ _ _ := False
  disjoint_opt_must _ _ _ h := h.2

/-- The right MTS `T` of Figure 1 (`fig:mtsrefinement`):
`t̄ —a→_∘ t₁ —a→_□ t̄` and `t̄ —a→_∘ t₂`. -/
def fig1T {Action : Type v} (a : Action) : MTS Fig1TState Action where
  init := .t0
  optTr t x t' :=
    match t, t' with
    | .t0, .t1 | .t0, .t2 => x = a
    | _, _ => False
  mustTr t x t' :=
    match t, t' with
    | .t1, .t0 => x = a
    | _, _ => False
  disjoint_opt_must s _ s' := by
    cases s <;> cases s' <;> simp

/-- In Figure 1, `S` does not modally refine `T` (`S ⋠ₘ T`). -/
theorem fig1_not_modalRefines {Action : Type v} (a : Action) :
    ¬ ModalRefines (fig1S a) (fig1T a) := by
  rw [modalRefines_iff]
  rintro ⟨R, hR⟩
  rw [isModalRefinementRel_iff] at hR
  obtain ⟨hinit, hmust, htr⟩ := hR
  obtain ⟨t, htTr, hRs1t⟩ := htr .s0 .t0 hinit a .s1 (MTS.Tr.of_opt rfl)
  rw [MTS.tr_iff] at htTr
  cases t with
  | t0 => exact htTr.elim id id
  | t1 =>
    obtain ⟨s', hsMust, _⟩ := hmust .s1 .t1 hRs1t a .t0 rfl
    exact hsMust
  | t2 =>
    obtain ⟨t', ht2Tr, _⟩ := htr .s1 .t2 hRs1t a .s0 (MTS.Tr.of_opt rfl)
    rw [MTS.tr_iff] at ht2Tr
    cases t' <;> exact ht2Tr.elim id id

/-- In Figure 1, every modal implementation of `S` is a modal implementation of `T`
(`Impl_m(S) ⊆ Impl_m(T)`). -/
theorem fig1_modalImplSubset {Action : Type v} (a : Action) :
    ModalImplSubset.{w, 0, 0, v} (fig1S a) (fig1T a) := by
  rw [modalImplSubset_iff]
  intro StateI I hI
  rw [isModalImpl_iff, modalRefines_iff] at hI ⊢
  obtain ⟨RS, hRS⟩ := hI
  rw [isModalRefinementRel_iff] at hRS
  obtain ⟨hSinit, _, hStr⟩ := hRS
  let RT : StateI → Fig1TState → Prop := fun q t ↦
    match t with
    | .t0 => ∃ s, RS q s
    | .t1 => (∃ s, RS q s) ∧ ∃ q', I.lts.Tr q a q'
    | .t2 => (∃ s, RS q s) ∧ ¬ ∃ q', I.lts.Tr q a q'
  have hstep : ∀ {q q' : StateI} {x : Action}, (∃ s, RS q s) → I.lts.Tr q x q' →
      x = a ∧ ∃ s', RS q' s' := by
    intro q q' x ⟨s, hqs⟩ hq
    obtain ⟨s', hsTr, hRs'⟩ := hStr q s hqs x q' ((I.toMTS_tr q x q').mpr hq)
    rw [MTS.tr_iff] at hsTr
    cases s <;> cases s'
    · exact False.elim (hsTr.elim id id)
    · exact ⟨hsTr.elim id False.elim, .s1, hRs'⟩
    · exact ⟨hsTr.elim id False.elim, .s0, hRs'⟩
    · exact False.elim (hsTr.elim id id)
  refine ⟨RT, (isModalRefinementRel_iff I.toMTS (fig1T a) RT).mpr ⟨⟨.s0, hSinit⟩, ?_, ?_⟩⟩
  · intro q t hqt x t' htmust
    cases t <;> cases t'
    · exact False.elim htmust
    · exact False.elim htmust
    · exact False.elim htmust
    · have hx : x = a := htmust
      subst hx
      obtain ⟨hreach, q', hqq'⟩ := hqt
      obtain ⟨_, hreach'⟩ := hstep hreach hqq'
      exact ⟨q', (I.toMTS_mustTr q x q').mpr hqq', hreach'⟩
    · exact False.elim htmust
    · exact False.elim htmust
    · exact False.elim htmust
    · exact False.elim htmust
    · exact False.elim htmust
  · intro q t hqt x q' hqTr
    have hqq' : I.lts.Tr q x q' := (I.toMTS_tr q x q').mp hqTr
    cases t with
    | t0 =>
      obtain ⟨hx, hreach'⟩ := hstep hqt hqq'
      subst hx
      by_cases hen : ∃ q'', I.lts.Tr q' x q''
      · exact ⟨.t1, MTS.Tr.of_opt rfl, hreach', hen⟩
      · exact ⟨.t2, MTS.Tr.of_opt rfl, hreach', hen⟩
    | t1 =>
      obtain ⟨rfl, hreach'⟩ := hstep hqt.1 hqq'
      exact ⟨.t0, MTS.Tr.of_must rfl, hreach'⟩
    | t2 =>
      obtain ⟨rfl, _⟩ := hstep hqt.1 hqq'
      exact False.elim (hqt.2 ⟨q', hqq'⟩)

/-- Modal refinement is not complete with respect to modal implementations
(Section 2 and Figure 1 of `arXiv:2310.08412`). -/
theorem modalRefines_not_complete {Action : Type v} (a : Action) :
    ∃ (S : MTS Fig1SState Action) (T : MTS Fig1TState Action),
      ModalImplSubset.{w, 0, 0, v} S T ∧ ¬ ModalRefines S T :=
  ⟨fig1S a, fig1T a, fig1_modalImplSubset a, fig1_not_modalRefines a⟩

end Figure1

/-! ### Figures 2 and 4 (`fig:needCoherence` and `fig:ConsistentNotSufficient`) -/

section Figures2And4

/-- States of the left MTS `S` in Figure 2 (`fig:needCoherence`). -/
inductive Fig2SState : Type
  /-- Initial state `s̄`. -/
  | s0
  /-- State `s₁` reached via `c`, with optional `a`. -/
  | s1
  /-- State `s₂` reached via `c`, with necessary `a`. -/
  | s2
  /-- State `s₃` reached via `ca`, with optional `b`. -/
  | s3
  /-- Terminal state `s₄` reached via `ca`. -/
  | s4
  /-- Terminal state `s₅` reached via `cab`. -/
  | s5
  deriving DecidableEq

/-- States of the right MTS `T` in Figure 2 (`fig:needCoherence`). -/
inductive Fig2TState : Type
  /-- Initial state `t̄`. -/
  | t0
  /-- State `t₁` reached via `c`, with optional `a`. -/
  | t1
  /-- State `t₂` reached via `c`, with necessary `a`. -/
  | t2
  /-- Terminal state `t₃` reached via `ca`. -/
  | t3
  /-- State `t₄` reached via `ca`, with optional `b`. -/
  | t4
  /-- Terminal state `t₅` reached via `cab`. -/
  | t5
  deriving DecidableEq

/-- States of the implementation LTS `I` in Figure 4 (`fig:ConsistentNotSufficient`). -/
inductive Fig4IState : Type
  /-- Initial state `ī`. -/
  | i0
  /-- State `i₁`. -/
  | i1
  /-- State `i₂`. -/
  | i2
  /-- State `i₃`. -/
  | i3
  /-- State `i₄`. -/
  | i4
  /-- State `i₅`. -/
  | i5
  deriving DecidableEq

/-- States of the implementation LTS `I'` in Figure 4 (`fig:ConsistentNotSufficient`). -/
inductive Fig4I'State : Type
  /-- Initial state `ī'`. -/
  | i0'
  /-- State `i₁'`. -/
  | i1'
  /-- State `i₂'`. -/
  | i2'
  /-- State `i₃'`. -/
  | i3'
  /-- State `i₄'`. -/
  | i4'
  deriving DecidableEq

/-- The left MTS `S` of Figure 2 (`fig:needCoherence`). -/
def fig2S {Action : Type v} (a b c : Action) : MTS Fig2SState Action where
  init := .s0
  optTr s x s' :=
    match s, s' with
    | .s1, .s3 => x = a
    | .s3, .s5 => x = b
    | _, _ => False
  mustTr s x s' :=
    match s, s' with
    | .s0, .s1 | .s0, .s2 => x = c
    | .s2, .s4 => x = a
    | _, _ => False
  disjoint_opt_must s _ s' := by
    cases s <;> cases s' <;> simp

/-- The right MTS `T` of Figure 2 (`fig:needCoherence`). -/
def fig2T {Action : Type v} (a b c : Action) : MTS Fig2TState Action where
  init := .t0
  optTr t x t' :=
    match t, t' with
    | .t1, .t3 => x = a
    | .t4, .t5 => x = b
    | _, _ => False
  mustTr t x t' :=
    match t, t' with
    | .t0, .t1 | .t0, .t2 => x = c
    | .t2, .t4 => x = a
    | _, _ => False
  disjoint_opt_must t _ t' := by
    cases t <;> cases t' <;> simp

/-- The first LTS `I` of Figure 4 (`fig:ConsistentNotSufficient`). -/
def fig4I {Action : Type v} (a b c : Action) : PointedLTS Fig4IState Action where
  init := .i0
  lts :=
    { Tr := fun s x s' ↦
        match s, s' with
        | .i0, .i1 | .i0, .i2 => x = c
        | .i1, .i3 | .i2, .i4 => x = a
        | .i3, .i5 => x = b
        | _, _ => False }

/-- The second LTS `I'` of Figure 4 (`fig:ConsistentNotSufficient`). -/
def fig4I' {Action : Type v} (a c : Action) : PointedLTS Fig4I'State Action where
  init := .i0'
  lts :=
    { Tr := fun s x s' ↦
        match s, s' with
        | .i0', .i1' | .i0', .i2' => x = c
        | .i1', .i3' | .i2', .i4' => x = a
        | _, _ => False }

/-- In Figure 2, `S` is not an NMTS (`s₁` and `s₂` are both reached by `[c]`, with `s₂ —a→_□`
and `s₁ —a→_∘`). -/
theorem fig2S_not_isNMTS {Action : Type v} (a b c : Action) : ¬ (fig2S a b c).IsNMTS := by
  rw [MTS.isNMTS_iff]
  intro hnmts
  have hc1 : [c] ∈ (fig2S a b c).reachTraces .s1 :=
    MTS.single_mem_reachTraces (MTS.Tr.of_must rfl)
  have hc2 : [c] ∈ (fig2S a b c).reachTraces .s2 :=
    MTS.single_mem_reachTraces (MTS.Tr.of_must rfl)
  exact hnmts .s2 .s1 [c] hc2 hc1 a
    ⟨(MTS.mustEnabled_iff _ _ _).mpr ⟨.s4, rfl⟩, (MTS.optEnabled_iff _ _ _).mpr ⟨.s3, rfl⟩⟩

/-- In Figure 2, `T` is not an NMTS (`t₁` and `t₂` are both reached by `[c]`, with `t₂ —a→_□`
and `t₁ —a→_∘`). -/
theorem fig2T_not_isNMTS {Action : Type v} (a b c : Action) : ¬ (fig2T a b c).IsNMTS := by
  rw [MTS.isNMTS_iff]
  intro hnmts
  have hc1 : [c] ∈ (fig2T a b c).reachTraces .t1 :=
    MTS.single_mem_reachTraces (MTS.Tr.of_must rfl)
  have hc2 : [c] ∈ (fig2T a b c).reachTraces .t2 :=
    MTS.single_mem_reachTraces (MTS.Tr.of_must rfl)
  exact hnmts .t2 .t1 [c] hc2 hc1 a
    ⟨(MTS.mustEnabled_iff _ _ _).mpr ⟨.t4, rfl⟩, (MTS.optEnabled_iff _ _ _).mpr ⟨.t3, rfl⟩⟩

/-- NMTS is a strict subset of MTS (Section 3, line 305 of `arXiv:2310.08412`). -/
theorem nmts_strict_subset_mts {Action : Type v} (a b c : Action) :
    ∃ S : MTS Fig2SState Action, ¬ S.IsNMTS :=
  ⟨fig2S a b c, fig2S_not_isNMTS a b c⟩

/-- In Figure 2, `S` does not modally refine `T` (`S ⋠ₘ T`). -/
theorem fig2_not_modalRefines {Action : Type v} (a b c : Action) :
    ¬ ModalRefines (fig2S a b c) (fig2T a b c) := by
  rw [modalRefines_iff]
  rintro ⟨R, hR⟩
  rw [isModalRefinementRel_iff] at hR
  obtain ⟨hinit, hmust, htr⟩ := hR
  obtain ⟨t, htTr, hRs1t⟩ := htr .s0 .t0 hinit c .s1 (MTS.Tr.of_must rfl)
  rw [MTS.tr_iff] at htTr
  cases t with
  | t1 =>
    obtain ⟨t', ht'Tr, hRs3t'⟩ := htr .s1 .t1 hRs1t a .s3 (MTS.Tr.of_opt rfl)
    rw [MTS.tr_iff] at ht'Tr
    cases t' with
    | t3 =>
      obtain ⟨t'', ht3Tr, _⟩ := htr .s3 .t3 hRs3t' b .s5 (MTS.Tr.of_opt rfl)
      rw [MTS.tr_iff] at ht3Tr
      cases t'' <;> exact ht3Tr.elim id id
    | _ => exact ht'Tr.elim id id
  | t2 =>
    obtain ⟨s', hs1Must, _⟩ := hmust .s1 .t2 hRs1t a .t4 rfl
    cases s' <;> exact hs1Must
  | _ => exact htTr.elim id id

/-- In Figure 2, `S` is not an NMTS refinement of `T` (`S ⋠ₙ T`, even when `⪯ₙ` is applied to
non-NMTS MTSs; Figure 4 caption). -/
theorem fig4_not_nmtsRefines_fig2 {Action : Type v} (a b c : Action) :
    ¬ NMTSRefines (fig2S a b c) (fig2T a b c) :=
  fun h ↦ fig2_not_modalRefines a b c h.modalRefines

/-- In Figure 2, every modal implementation of `S` is a modal implementation of `T`
(`Impl_m(S) ⊆ Impl_m(T)`). -/
theorem fig2_modalImplSubset {Action : Type v} (a b c : Action) :
    ModalImplSubset.{w, 0, 0, v} (fig2S a b c) (fig2T a b c) := by
  rw [modalImplSubset_iff]
  intro StateI I hI
  rw [isModalImpl_iff, modalRefines_iff] at hI ⊢
  obtain ⟨RS, hRS⟩ := hI
  rw [isModalRefinementRel_iff] at hRS
  obtain ⟨hSinit, hSmust, hStr⟩ := hRS
  let RT : StateI → Fig2TState → Prop := fun q t ↦
    match t with
    | .t0 => RS q .s0
    | .t1 => RS q .s2 ∨ (RS q .s1 ∧ ¬ ∃ q', I.lts.Tr q a q')
    | .t2 => RS q .s2 ∨ (RS q .s1 ∧ ∃ q', I.lts.Tr q a q')
    | .t3 => RS q .s4
    | .t4 => RS q .s4 ∨ RS q .s3
    | .t5 => RS q .s5
  refine ⟨RT, (isModalRefinementRel_iff I.toMTS (fig2T a b c) RT).mpr ⟨hSinit, ?_, ?_⟩⟩
  · intro q t hqt x t' htmust
    cases t <;> cases t'
    all_goals try exact False.elim htmust
    · cases htmust
      obtain ⟨q2, hq2, hRs2⟩ := hSmust q .s0 hqt c .s2 rfl
      exact ⟨q2, hq2, Or.inl hRs2⟩
    · cases htmust
      obtain ⟨q2, hq2, hRs2⟩ := hSmust q .s0 hqt c .s2 rfl
      exact ⟨q2, hq2, Or.inl hRs2⟩
    · cases htmust
      rcases hqt with hRs2 | ⟨hRs1, q', hqq'⟩
      · obtain ⟨q4, hq4, hRs4⟩ := hSmust q .s2 hRs2 a .s4 rfl
        exact ⟨q4, hq4, Or.inl hRs4⟩
      · obtain ⟨s', hsTr, hRs'⟩ := hStr q .s1 hRs1 a q' ((I.toMTS_tr q a q').mpr hqq')
        rw [MTS.tr_iff] at hsTr
        cases s' with
        | s3 => exact ⟨q', (I.toMTS_mustTr q a q').mpr hqq', Or.inr hRs'⟩
        | _ => exact False.elim (hsTr.elim id id)
  · intro q t hqt x q' hqTr
    have hqq' : I.lts.Tr q x q' := (I.toMTS_tr q x q').mp hqTr
    cases t with
    | t0 =>
      obtain ⟨s', hsTr, hRs'⟩ := hStr q .s0 hqt x q' hqTr
      rw [MTS.tr_iff] at hsTr
      cases s' with
      | s1 =>
        cases hsTr.elim False.elim id
        by_cases hen : ∃ q'', I.lts.Tr q' a q''
        · exact ⟨.t2, MTS.Tr.of_must rfl, Or.inr ⟨hRs', hen⟩⟩
        · exact ⟨.t1, MTS.Tr.of_must rfl, Or.inr ⟨hRs', hen⟩⟩
      | s2 =>
        cases hsTr.elim False.elim id
        exact ⟨.t2, MTS.Tr.of_must rfl, Or.inl hRs'⟩
      | _ => exact False.elim (hsTr.elim id id)
    | t1 =>
      rcases hqt with hRs2 | ⟨hRs1, hnoa⟩
      · obtain ⟨s', hsTr, hRs'⟩ := hStr q .s2 hRs2 x q' hqTr
        rw [MTS.tr_iff] at hsTr
        cases s' with
        | s4 =>
          cases hsTr.elim False.elim id
          exact ⟨.t3, MTS.Tr.of_opt rfl, hRs'⟩
        | _ => exact False.elim (hsTr.elim id id)
      · obtain ⟨s', hsTr, _⟩ := hStr q .s1 hRs1 x q' hqTr
        rw [MTS.tr_iff] at hsTr
        cases s' with
        | s3 =>
          cases hsTr.elim id False.elim
          exact False.elim (hnoa ⟨q', hqq'⟩)
        | _ => exact False.elim (hsTr.elim id id)
    | t2 =>
      rcases hqt with hRs2 | ⟨hRs1, _⟩
      · obtain ⟨s', hsTr, hRs'⟩ := hStr q .s2 hRs2 x q' hqTr
        rw [MTS.tr_iff] at hsTr
        cases s' with
        | s4 =>
          cases hsTr.elim False.elim id
          exact ⟨.t4, MTS.Tr.of_must rfl, Or.inl hRs'⟩
        | _ => exact False.elim (hsTr.elim id id)
      · obtain ⟨s', hsTr, hRs'⟩ := hStr q .s1 hRs1 x q' hqTr
        rw [MTS.tr_iff] at hsTr
        cases s' with
        | s3 =>
          cases hsTr.elim id False.elim
          exact ⟨.t4, MTS.Tr.of_must rfl, Or.inr hRs'⟩
        | _ => exact False.elim (hsTr.elim id id)
    | t3 =>
      obtain ⟨s', hsTr, _⟩ := hStr q .s4 hqt x q' hqTr
      rw [MTS.tr_iff] at hsTr
      cases s' <;> exact False.elim (hsTr.elim id id)
    | t4 =>
      rcases hqt with hRs4 | hRs3
      · obtain ⟨s', hsTr, _⟩ := hStr q .s4 hRs4 x q' hqTr
        rw [MTS.tr_iff] at hsTr
        cases s' <;> exact False.elim (hsTr.elim id id)
      · obtain ⟨s', hsTr, hRs'⟩ := hStr q .s3 hRs3 x q' hqTr
        rw [MTS.tr_iff] at hsTr
        cases s' with
        | s5 =>
          cases hsTr.elim id False.elim
          exact ⟨.t5, MTS.Tr.of_opt rfl, hRs'⟩
        | _ => exact False.elim (hsTr.elim id id)
    | t5 =>
      obtain ⟨s', hsTr, _⟩ := hStr q .s5 hqt x q' hqTr
      rw [MTS.tr_iff] at hsTr
      cases s' <;> exact False.elim (hsTr.elim id id)

/-- Helper: any state `q` bisimilar to `i₃'` or `i₄'` in `fig4I'` has no outgoing transitions,
and every state reachable by a shared trace with `q` is also terminal. -/
private theorem fig4I'_terminal_of_bisim_shared {Action : Type v} {StateJ : Type w}
    {a c : Action} {J : PointedLTS StateJ Action} {B : StateJ → Fig4I'State → Prop}
    (hBinit : B J.init .i0') (hB : LTS.IsBisimulation J.lts (fig4I' a c).lts B)
    {q q' : StateJ} {w : List Action}
    (hq : B q .i3' ∨ B q .i4') (hwq : J.lts.MTr J.init w q) (hwq' : J.lts.MTr J.init w q') :
    ∀ x q'', ¬ J.lts.Tr q' x q'' := by
  have hterm : ∀ {p : StateJ} {k : Fig4I'State},
      B p k → (k = .i3' ∨ k = .i4') → ∀ x p', ¬ J.lts.Tr p x p' := by
    intro p k hpk hk x p' hp
    obtain ⟨k', hkTr, _⟩ := hB.follow_fst hpk hp
    rcases hk with rfl | rfl <;> cases k' <;> exact hkTr
  obtain ⟨k, hwk, hBk⟩ := hB.isSimulation.sim_trace hBinit w q hwq
  have hno_c : ∀ p', ¬ J.lts.Tr q c p' :=
    hq.elim (fun h ↦ hterm h (Or.inl rfl) c) (fun h ↦ hterm h (Or.inr rfl) c)
  have hno_a : ∀ p', ¬ J.lts.Tr q a p' :=
    hq.elim (fun h ↦ hterm h (Or.inl rfl) a) (fun h ↦ hterm h (Or.inr rfl) a)
  have hw_len : w = [c, a] := by
    cases hwk with
    | refl =>
      obtain ⟨p1, hp1, _⟩ := hB.follow_snd hBk (show (fig4I' a c).lts.Tr .i0' c .i1' from rfl)
      exact False.elim (hno_c p1 hp1)
    | @stepL _ x k1 w1 _ h1 hrest =>
      cases k1 with
      | i1' =>
        cases h1
        cases hrest with
        | refl =>
          obtain ⟨p1, hp1, _⟩ := hB.follow_snd hBk (show (fig4I' a c).lts.Tr .i1' a .i3' from rfl)
          exact False.elim (hno_a p1 hp1)
        | @stepL _ y k2 w2 _ h2 hrest2 =>
          cases k2 with
          | i3' =>
            cases h2
            cases hrest2 with
            | refl => rfl
            | @stepL _ _ k3 _ _ h3 _ => cases k3 <;> exact False.elim h3
          | _ => exact False.elim h2
      | i2' =>
        cases h1
        cases hrest with
        | refl =>
          obtain ⟨p1, hp1, _⟩ := hB.follow_snd hBk (show (fig4I' a c).lts.Tr .i2' a .i4' from rfl)
          exact False.elim (hno_a p1 hp1)
        | @stepL _ y k2 w2 _ h2 hrest2 =>
          cases k2 with
          | i4' =>
            cases h2
            cases hrest2 with
            | refl => rfl
            | @stepL _ _ k3 _ _ h3 _ => cases k3 <;> exact False.elim h3
          | _ => exact False.elim h2
      | _ => exact False.elim h1
  subst hw_len
  obtain ⟨k', hwk', hBk'⟩ := hB.isSimulation.sim_trace hBinit [c, a] q' hwq'
  rcases LTS.MTr.cons_iff.mp hwk' with ⟨k1, hk1, hwk2⟩
  rcases LTS.MTr.cons_iff.mp hwk2 with ⟨k2, hk2, hwk3⟩
  have hk2_eq : k2 = k' := hwk3.nil_eq
  subst hk2_eq
  cases k1 with
  | i1' =>
    cases k2 with
    | i3' => exact hterm hBk' (Or.inl rfl)
    | _ => exact False.elim hk2
  | i2' =>
    cases k2 with
    | i4' => exact hterm hBk' (Or.inr rfl)
    | _ => exact False.elim hk2
  | _ => exact False.elim hk1

/-- Any LTS strongly bisimilar to `fig4I` is an NMTS implementation of Figure 2's `S`. -/
private theorem isNMTSImpl_fig2S_of_bisim_fig4I {Action : Type v} {StateJ : Type w}
    {a b c : Action} {J : PointedLTS StateJ Action}
    (hbis : J.StronglyBisimilar (fig4I a b c)) : IsNMTSImpl J (fig2S a b c) := by
  rw [PointedLTS.stronglyBisimilar_iff] at hbis
  obtain ⟨B, hBinit, hB⟩ := hbis
  let R : StateJ → Fig2SState → Prop := fun q s ↦
    match s with
    | .s0 => B q .i0
    | .s1 => B q .i1
    | .s2 => B q .i2
    | .s3 => B q .i3
    | .s4 => B q .i4
    | .s5 => B q .i5
  rw [isNMTSImpl_iff, nmtsRefines_iff]
  refine ⟨R, (isNMTSRefinementRel_iff J.toMTS (fig2S a b c) R).mpr
    ⟨(isModalRefinementRel_iff _ _ _).mpr ⟨J.toMTS_init.symm ▸ hBinit, ?_, ?_⟩, ?_⟩⟩
  · intro q s hqs x s' hmust
    cases s <;> cases s'
    all_goals try exact False.elim hmust
    · cases hmust
      obtain ⟨q', hqq', hBq'⟩ := hB.follow_snd hqs (show (fig4I a b c).lts.Tr .i0 c .i1 from rfl)
      exact ⟨q', (J.toMTS_mustTr _ _ _).mpr hqq', hBq'⟩
    · cases hmust
      obtain ⟨q', hqq', hBq'⟩ := hB.follow_snd hqs (show (fig4I a b c).lts.Tr .i0 c .i2 from rfl)
      exact ⟨q', (J.toMTS_mustTr _ _ _).mpr hqq', hBq'⟩
    · cases hmust
      obtain ⟨q', hqq', hBq'⟩ := hB.follow_snd hqs (show (fig4I a b c).lts.Tr .i2 a .i4 from rfl)
      exact ⟨q', (J.toMTS_mustTr _ _ _).mpr hqq', hBq'⟩
  · intro q s hqs x q' hqTr
    have hqq' : J.lts.Tr q x q' := (J.toMTS_tr q x q').mp hqTr
    cases s with
    | s0 =>
      obtain ⟨k, hkTr, hBk⟩ := hB.follow_fst hqs hqq'
      cases k with
      | i1 => cases hkTr; exact ⟨.s1, MTS.Tr.of_must rfl, hBk⟩
      | i2 => cases hkTr; exact ⟨.s2, MTS.Tr.of_must rfl, hBk⟩
      | _ => exact False.elim hkTr
    | s1 =>
      obtain ⟨k, hkTr, hBk⟩ := hB.follow_fst hqs hqq'
      cases k with
      | i3 => cases hkTr; exact ⟨.s3, MTS.Tr.of_opt rfl, hBk⟩
      | _ => exact False.elim hkTr
    | s2 =>
      obtain ⟨k, hkTr, hBk⟩ := hB.follow_fst hqs hqq'
      cases k with
      | i4 => cases hkTr; exact ⟨.s4, MTS.Tr.of_must rfl, hBk⟩
      | _ => exact False.elim hkTr
    | s3 =>
      obtain ⟨k, hkTr, hBk⟩ := hB.follow_fst hqs hqq'
      cases k with
      | i5 => cases hkTr; exact ⟨.s5, MTS.Tr.of_opt rfl, hBk⟩
      | _ => exact False.elim hkTr
    | s4 =>
      obtain ⟨k, hkTr, _⟩ := hB.follow_fst hqs hqq'
      cases k <;> exact False.elim hkTr
    | s5 =>
      obtain ⟨k, hkTr, _⟩ := hB.follow_fst hqs hqq'
      cases k <;> exact False.elim hkTr
  · intro q s hqs x s' hopt _
    cases s <;> cases s'
    all_goals try exact False.elim hopt
    · cases hopt
      obtain ⟨q', hqq', hBq'⟩ := hB.follow_snd hqs (show (fig4I a b c).lts.Tr .i1 a .i3 from rfl)
      exact Or.inr ⟨q', (J.toMTS_tr _ _ _).mpr hqq', hBq'⟩
    · cases hopt
      obtain ⟨q', hqq', hBq'⟩ := hB.follow_snd hqs (show (fig4I a b c).lts.Tr .i3 b .i5 from rfl)
      exact Or.inr ⟨q', (J.toMTS_tr _ _ _).mpr hqq', hBq'⟩

/-- Any LTS strongly bisimilar to `fig4I'` is an NMTS implementation of Figure 2's `S`. -/
private theorem isNMTSImpl_fig2S_of_bisim_fig4I' {Action : Type v} {StateJ : Type w}
    {a b c : Action} {J : PointedLTS StateJ Action}
    (hbis : J.StronglyBisimilar (fig4I' a c)) : IsNMTSImpl J (fig2S a b c) := by
  rw [PointedLTS.stronglyBisimilar_iff] at hbis
  obtain ⟨B, hBinit, hB⟩ := hbis
  let R : StateJ → Fig2SState → Prop := fun q s ↦
    match s with
    | .s0 => B q .i0'
    | .s1 | .s2 => B q .i1' ∨ B q .i2'
    | .s3 | .s4 => B q .i3' ∨ B q .i4'
    | .s5 => False
  have ha_of_12 : ∀ {q : StateJ}, (B q .i1' ∨ B q .i2') →
      ∃ q', J.lts.Tr q a q' ∧ (B q' .i3' ∨ B q' .i4') := by
    rintro q (h1 | h2)
    · obtain ⟨q', hqq', hBq'⟩ := hB.follow_snd h1 (show (fig4I' a c).lts.Tr .i1' a .i3' from rfl)
      exact ⟨q', hqq', Or.inl hBq'⟩
    · obtain ⟨q', hqq', hBq'⟩ := hB.follow_snd h2 (show (fig4I' a c).lts.Tr .i2' a .i4' from rfl)
      exact ⟨q', hqq', Or.inr hBq'⟩
  have hstep_12 : ∀ {q q' : StateJ} {x : Action}, (B q .i1' ∨ B q .i2') → J.lts.Tr q x q' →
      x = a ∧ (B q' .i3' ∨ B q' .i4') := by
    rintro q q' x (h1 | h2) hqq'
    · obtain ⟨k, hkTr, hBk⟩ := hB.follow_fst h1 hqq'
      cases k with
      | i3' => exact ⟨hkTr, Or.inl hBk⟩
      | _ => exact False.elim hkTr
    · obtain ⟨k, hkTr, hBk⟩ := hB.follow_fst h2 hqq'
      cases k with
      | i4' => exact ⟨hkTr, Or.inr hBk⟩
      | _ => exact False.elim hkTr
  have hterm_34 : ∀ {q q' : StateJ} {x : Action}, (B q .i3' ∨ B q .i4') → ¬ J.lts.Tr q x q' := by
    rintro q q' x (h3 | h4) hqq'
    · obtain ⟨k, hkTr, _⟩ := hB.follow_fst h3 hqq'
      cases k <;> exact hkTr
    · obtain ⟨k, hkTr, _⟩ := hB.follow_fst h4 hqq'
      cases k <;> exact hkTr
  rw [isNMTSImpl_iff, nmtsRefines_iff]
  refine ⟨R, (isNMTSRefinementRel_iff J.toMTS (fig2S a b c) R).mpr
    ⟨(isModalRefinementRel_iff _ _ _).mpr ⟨J.toMTS_init.symm ▸ hBinit, ?_, ?_⟩, ?_⟩⟩
  · intro q s hqs x s' hmust
    cases s <;> cases s'
    all_goals try exact False.elim hmust
    · cases hmust
      obtain ⟨q', hqq', hBq'⟩ := hB.follow_snd hqs (show (fig4I' a c).lts.Tr .i0' c .i1' from rfl)
      exact ⟨q', (J.toMTS_mustTr _ _ _).mpr hqq', Or.inl hBq'⟩
    · cases hmust
      obtain ⟨q', hqq', hBq'⟩ := hB.follow_snd hqs (show (fig4I' a c).lts.Tr .i0' c .i2' from rfl)
      exact ⟨q', (J.toMTS_mustTr _ _ _).mpr hqq', Or.inr hBq'⟩
    · cases hmust
      obtain ⟨q', hqq', hBq'⟩ := ha_of_12 hqs
      exact ⟨q', (J.toMTS_mustTr _ _ _).mpr hqq', hBq'⟩
  · intro q s hqs x q' hqTr
    have hqq' : J.lts.Tr q x q' := (J.toMTS_tr q x q').mp hqTr
    cases s with
    | s0 =>
      obtain ⟨k, hkTr, hBk⟩ := hB.follow_fst hqs hqq'
      cases k with
      | i1' => cases hkTr; exact ⟨.s1, MTS.Tr.of_must rfl, Or.inl hBk⟩
      | i2' => cases hkTr; exact ⟨.s2, MTS.Tr.of_must rfl, Or.inr hBk⟩
      | _ => exact False.elim hkTr
    | s1 =>
      obtain ⟨rfl, h34⟩ := hstep_12 hqs hqq'
      exact ⟨.s3, MTS.Tr.of_opt rfl, h34⟩
    | s2 =>
      obtain ⟨rfl, h34⟩ := hstep_12 hqs hqq'
      exact ⟨.s4, MTS.Tr.of_must rfl, h34⟩
    | s3 => exact False.elim (hterm_34 hqs hqq')
    | s4 => exact False.elim (hterm_34 hqs hqq')
    | s5 => exact False.elim hqs
  · intro q s hqs x s' hopt _
    cases s <;> cases s'
    all_goals try exact False.elim hopt
    · cases hopt
      obtain ⟨q', hqq', h34⟩ := ha_of_12 hqs
      exact Or.inr ⟨q', (J.toMTS_tr _ _ _).mpr hqq', h34⟩
    · cases hopt
      left
      intro q' w hwq hwq' hen
      rw [MTS.enabled_iff] at hen
      obtain ⟨q'', hq''⟩ := hen
      rw [J.mem_toMTS_reachTraces_iff] at hwq hwq'
      exact fig4I'_terminal_of_bisim_shared hBinit hB hqs hwq hwq' b q''
        ((J.toMTS_tr q' b q'').mp hq'')

/-- Any LTS strongly bisimilar to `fig4I` is an NMTS implementation of Figure 2's `T`. -/
private theorem isNMTSImpl_fig2T_of_bisim_fig4I {Action : Type v} {StateJ : Type w}
    {a b c : Action} {J : PointedLTS StateJ Action}
    (hbis : J.StronglyBisimilar (fig4I a b c)) : IsNMTSImpl J (fig2T a b c) := by
  rw [PointedLTS.stronglyBisimilar_iff] at hbis
  obtain ⟨B, hBinit, hB⟩ := hbis
  let R : StateJ → Fig2TState → Prop := fun q t ↦
    match t with
    | .t0 => B q .i0
    | .t1 => B q .i2
    | .t2 => B q .i1
    | .t3 => B q .i4
    | .t4 => B q .i3
    | .t5 => B q .i5
  rw [isNMTSImpl_iff, nmtsRefines_iff]
  refine ⟨R, (isNMTSRefinementRel_iff J.toMTS (fig2T a b c) R).mpr
    ⟨(isModalRefinementRel_iff _ _ _).mpr ⟨J.toMTS_init.symm ▸ hBinit, ?_, ?_⟩, ?_⟩⟩
  · intro q t hqt x t' hmust
    cases t <;> cases t'
    all_goals try exact False.elim hmust
    · cases hmust
      obtain ⟨q', hqq', hBq'⟩ := hB.follow_snd hqt (show (fig4I a b c).lts.Tr .i0 c .i2 from rfl)
      exact ⟨q', (J.toMTS_mustTr _ _ _).mpr hqq', hBq'⟩
    · cases hmust
      obtain ⟨q', hqq', hBq'⟩ := hB.follow_snd hqt (show (fig4I a b c).lts.Tr .i0 c .i1 from rfl)
      exact ⟨q', (J.toMTS_mustTr _ _ _).mpr hqq', hBq'⟩
    · cases hmust
      obtain ⟨q', hqq', hBq'⟩ := hB.follow_snd hqt (show (fig4I a b c).lts.Tr .i1 a .i3 from rfl)
      exact ⟨q', (J.toMTS_mustTr _ _ _).mpr hqq', hBq'⟩
  · intro q t hqt x q' hqTr
    have hqq' : J.lts.Tr q x q' := (J.toMTS_tr q x q').mp hqTr
    cases t with
    | t0 =>
      obtain ⟨k, hkTr, hBk⟩ := hB.follow_fst hqt hqq'
      cases k with
      | i1 => cases hkTr; exact ⟨.t2, MTS.Tr.of_must rfl, hBk⟩
      | i2 => cases hkTr; exact ⟨.t1, MTS.Tr.of_must rfl, hBk⟩
      | _ => exact False.elim hkTr
    | t1 =>
      obtain ⟨k, hkTr, hBk⟩ := hB.follow_fst hqt hqq'
      cases k with
      | i4 => cases hkTr; exact ⟨.t3, MTS.Tr.of_opt rfl, hBk⟩
      | _ => exact False.elim hkTr
    | t2 =>
      obtain ⟨k, hkTr, hBk⟩ := hB.follow_fst hqt hqq'
      cases k with
      | i3 => cases hkTr; exact ⟨.t4, MTS.Tr.of_must rfl, hBk⟩
      | _ => exact False.elim hkTr
    | t3 =>
      obtain ⟨k, hkTr, _⟩ := hB.follow_fst hqt hqq'
      cases k <;> exact False.elim hkTr
    | t4 =>
      obtain ⟨k, hkTr, hBk⟩ := hB.follow_fst hqt hqq'
      cases k with
      | i5 => cases hkTr; exact ⟨.t5, MTS.Tr.of_opt rfl, hBk⟩
      | _ => exact False.elim hkTr
    | t5 =>
      obtain ⟨k, hkTr, _⟩ := hB.follow_fst hqt hqq'
      cases k <;> exact False.elim hkTr
  · intro q t hqt x t' hopt _
    cases t <;> cases t'
    all_goals try exact False.elim hopt
    · cases hopt
      obtain ⟨q', hqq', hBq'⟩ := hB.follow_snd hqt (show (fig4I a b c).lts.Tr .i2 a .i4 from rfl)
      exact Or.inr ⟨q', (J.toMTS_tr _ _ _).mpr hqq', hBq'⟩
    · cases hopt
      obtain ⟨q', hqq', hBq'⟩ := hB.follow_snd hqt (show (fig4I a b c).lts.Tr .i3 b .i5 from rfl)
      exact Or.inr ⟨q', (J.toMTS_tr _ _ _).mpr hqq', hBq'⟩

/-- Any LTS strongly bisimilar to `fig4I'` is an NMTS implementation of Figure 2's `T`. -/
private theorem isNMTSImpl_fig2T_of_bisim_fig4I' {Action : Type v} {StateJ : Type w}
    {a b c : Action} {J : PointedLTS StateJ Action}
    (hbis : J.StronglyBisimilar (fig4I' a c)) : IsNMTSImpl J (fig2T a b c) := by
  rw [PointedLTS.stronglyBisimilar_iff] at hbis
  obtain ⟨B, hBinit, hB⟩ := hbis
  let R : StateJ → Fig2TState → Prop := fun q t ↦
    match t with
    | .t0 => B q .i0'
    | .t1 | .t2 => B q .i1' ∨ B q .i2'
    | .t3 | .t4 => B q .i3' ∨ B q .i4'
    | .t5 => False
  have ha_of_12 : ∀ {q : StateJ}, (B q .i1' ∨ B q .i2') →
      ∃ q', J.lts.Tr q a q' ∧ (B q' .i3' ∨ B q' .i4') := by
    rintro q (h1 | h2)
    · obtain ⟨q', hqq', hBq'⟩ := hB.follow_snd h1 (show (fig4I' a c).lts.Tr .i1' a .i3' from rfl)
      exact ⟨q', hqq', Or.inl hBq'⟩
    · obtain ⟨q', hqq', hBq'⟩ := hB.follow_snd h2 (show (fig4I' a c).lts.Tr .i2' a .i4' from rfl)
      exact ⟨q', hqq', Or.inr hBq'⟩
  have hstep_12 : ∀ {q q' : StateJ} {x : Action}, (B q .i1' ∨ B q .i2') → J.lts.Tr q x q' →
      x = a ∧ (B q' .i3' ∨ B q' .i4') := by
    rintro q q' x (h1 | h2) hqq'
    · obtain ⟨k, hkTr, hBk⟩ := hB.follow_fst h1 hqq'
      cases k with
      | i3' => exact ⟨hkTr, Or.inl hBk⟩
      | _ => exact False.elim hkTr
    · obtain ⟨k, hkTr, hBk⟩ := hB.follow_fst h2 hqq'
      cases k with
      | i4' => exact ⟨hkTr, Or.inr hBk⟩
      | _ => exact False.elim hkTr
  have hterm_34 : ∀ {q q' : StateJ} {x : Action}, (B q .i3' ∨ B q .i4') → ¬ J.lts.Tr q x q' := by
    rintro q q' x (h3 | h4) hqq'
    · obtain ⟨k, hkTr, _⟩ := hB.follow_fst h3 hqq'
      cases k <;> exact hkTr
    · obtain ⟨k, hkTr, _⟩ := hB.follow_fst h4 hqq'
      cases k <;> exact hkTr
  rw [isNMTSImpl_iff, nmtsRefines_iff]
  refine ⟨R, (isNMTSRefinementRel_iff J.toMTS (fig2T a b c) R).mpr
    ⟨(isModalRefinementRel_iff _ _ _).mpr ⟨J.toMTS_init.symm ▸ hBinit, ?_, ?_⟩, ?_⟩⟩
  · intro q t hqt x t' hmust
    cases t <;> cases t'
    all_goals try exact False.elim hmust
    · cases hmust
      obtain ⟨q', hqq', hBq'⟩ := hB.follow_snd hqt (show (fig4I' a c).lts.Tr .i0' c .i1' from rfl)
      exact ⟨q', (J.toMTS_mustTr _ _ _).mpr hqq', Or.inl hBq'⟩
    · cases hmust
      obtain ⟨q', hqq', hBq'⟩ := hB.follow_snd hqt (show (fig4I' a c).lts.Tr .i0' c .i2' from rfl)
      exact ⟨q', (J.toMTS_mustTr _ _ _).mpr hqq', Or.inr hBq'⟩
    · cases hmust
      obtain ⟨q', hqq', hBq'⟩ := ha_of_12 hqt
      exact ⟨q', (J.toMTS_mustTr _ _ _).mpr hqq', hBq'⟩
  · intro q t hqt x q' hqTr
    have hqq' : J.lts.Tr q x q' := (J.toMTS_tr q x q').mp hqTr
    cases t with
    | t0 =>
      obtain ⟨k, hkTr, hBk⟩ := hB.follow_fst hqt hqq'
      cases k with
      | i1' => cases hkTr; exact ⟨.t1, MTS.Tr.of_must rfl, Or.inl hBk⟩
      | i2' => cases hkTr; exact ⟨.t2, MTS.Tr.of_must rfl, Or.inr hBk⟩
      | _ => exact False.elim hkTr
    | t1 =>
      obtain ⟨rfl, h34⟩ := hstep_12 hqt hqq'
      exact ⟨.t3, MTS.Tr.of_opt rfl, h34⟩
    | t2 =>
      obtain ⟨rfl, h34⟩ := hstep_12 hqt hqq'
      exact ⟨.t4, MTS.Tr.of_must rfl, h34⟩
    | t3 => exact False.elim (hterm_34 hqt hqq')
    | t4 => exact False.elim (hterm_34 hqt hqq')
    | t5 => exact False.elim hqt
  · intro q t hqt x t' hopt _
    cases t <;> cases t'
    all_goals try exact False.elim hopt
    · cases hopt
      obtain ⟨q', hqq', h34⟩ := ha_of_12 hqt
      exact Or.inr ⟨q', (J.toMTS_tr _ _ _).mpr hqq', h34⟩
    · cases hopt
      left
      intro q' w hwq hwq' hen
      rw [MTS.enabled_iff] at hen
      obtain ⟨q'', hq''⟩ := hen
      rw [J.mem_toMTS_reachTraces_iff] at hwq hwq'
      exact fig4I'_terminal_of_bisim_shared hBinit hB hqt hwq hwq' b q''
        ((J.toMTS_tr q' b q'').mp hq'')

/-- `I` from Figure 4 is an NMTS implementation of `S` from Figure 2. -/
theorem fig4I_isNMTSImpl_fig2S {Action : Type v} (a b c : Action) :
    IsNMTSImpl (fig4I a b c) (fig2S a b c) :=
  isNMTSImpl_fig2S_of_bisim_fig4I (PointedLTS.stronglyBisimilar_refl _)

/-- `I'` from Figure 4 is an NMTS implementation of `S` from Figure 2. -/
theorem fig4I'_isNMTSImpl_fig2S {Action : Type v} (a b c : Action) :
    IsNMTSImpl (fig4I' a c) (fig2S a b c) :=
  isNMTSImpl_fig2S_of_bisim_fig4I' (PointedLTS.stronglyBisimilar_refl _)

/-- `I` from Figure 4 is an NMTS implementation of `T` from Figure 2. -/
theorem fig4I_isNMTSImpl_fig2T {Action : Type v} (a b c : Action) :
    IsNMTSImpl (fig4I a b c) (fig2T a b c) :=
  isNMTSImpl_fig2T_of_bisim_fig4I (PointedLTS.stronglyBisimilar_refl _)

/-- `I'` from Figure 4 is an NMTS implementation of `T` from Figure 2. -/
theorem fig4I'_isNMTSImpl_fig2T {Action : Type v} (a b c : Action) :
    IsNMTSImpl (fig4I' a c) (fig2T a b c) :=
  isNMTSImpl_fig2T_of_bisim_fig4I' (PointedLTS.stronglyBisimilar_refl _)

/-- Exact characterization of `Impl_n(S)` for Figure 2's `S` (Figure 4 caption):
a pointed LTS `J` belongs to `Impl_n(S)` if and only if `J` is strongly bisimilar to
either `I` or `I'` of Figure 4. -/
theorem fig4_nmtsImpl_fig2S_iff {Action : Type v} {StateJ : Type w}
    (a b c : Action) (J : PointedLTS StateJ Action) :
    IsNMTSImpl J (fig2S a b c) ↔
      J.StronglyBisimilar (fig4I a b c) ∨ J.StronglyBisimilar (fig4I' a c) := by
  constructor
  · intro hJ
    rw [isNMTSImpl_iff, nmtsRefines_iff] at hJ
    obtain ⟨R, hR⟩ := hJ
    rcases (isNMTSRefinementRel_iff J.toMTS (fig2S a b c) R).mp hR with ⟨hmod, hopt⟩
    rw [isModalRefinementRel_iff] at hmod
    obtain ⟨hinit, hmust, htr⟩ := hmod
    rw [J.toMTS_init] at hinit
    obtain ⟨q2, hq2_tr, hRq2⟩ := hmust J.init .s0 hinit c .s2 rfl
    obtain ⟨q4, hq4_tr, _⟩ := hmust q2 .s2 hRq2 a .s4 rfl
    have hq2_c : J.lts.Tr J.init c q2 := (J.toMTS_mustTr J.init c q2).mp hq2_tr
    have hq2_ena : J.toMTS.Enabled q2 a := (MTS.enabled_iff _ _ _).mpr ⟨q4, MTS.Tr.of_must hq4_tr⟩
    have hc_s1 : [c] ∈ (fig2S a b c).reachTraces .s1 :=
      MTS.single_mem_reachTraces (MTS.Tr.of_must rfl)
    have hca_s3 : [c, a] ∈ (fig2S a b c).reachTraces .s3 :=
      MTS.reachTraces_step hc_s1 (MTS.Tr.of_opt rfl)
    have ha_s1 : ∀ {q : StateJ}, J.lts.Tr J.init c q → R q .s1 →
        ∃ q', J.lts.Tr q a q' ∧ R q' .s3 := by
      intro q hqc hRs1
      have hcq : [c] ∈ J.toMTS.reachTraces q :=
        (J.mem_toMTS_reachTraces_iff q [c]).mpr (LTS.MTr.single J.lts hqc)
      have hcq2 : [c] ∈ J.toMTS.reachTraces q2 :=
        (J.mem_toMTS_reachTraces_iff q2 [c]).mpr (LTS.MTr.single J.lts hq2_c)
      rcases hopt q .s1 hRs1 a .s3 rfl ⟨[c], hcq, hc_s1⟩ with hdeact | ⟨q', hqq', hRq'⟩
      · exact False.elim (hdeact q2 [c] hcq hcq2 hq2_ena)
      · exact ⟨q', (J.toMTS_tr q a q').mp hqq', hRq'⟩
    by_cases hhasB : ∃ q3 q5, J.lts.MTr J.init [c, a] q3 ∧ J.lts.Tr q3 b q5
    · left
      rcases hhasB with ⟨q3w, q5w, hq3w_mtr, hq3w_b⟩
      let B : StateJ → Fig4IState → Prop := fun q k ↦
        match k with
        | .i0 => q = J.init
        | .i1 => J.lts.Tr J.init c q ∧ R q .s1
        | .i2 => J.lts.Tr J.init c q ∧ R q .s2
        | .i3 => J.lts.MTr J.init [c, a] q ∧ R q .s3
        | .i4 => J.lts.MTr J.init [c, a] q ∧ R q .s4
        | .i5 => J.lts.MTr J.init [c, a, b] q ∧ R q .s5
      rw [PointedLTS.stronglyBisimilar_iff]
      refine ⟨B, rfl, ?_⟩
      intro q k hqk x
      cases k with
      | i0 =>
        subst hqk
        constructor
        · intro q' hqq'
          obtain ⟨s', hsTr, hRs'⟩ := htr J.init .s0 hinit x q' ((J.toMTS_tr _ _ _).mpr hqq')
          rw [MTS.tr_iff] at hsTr
          cases s' with
          | s1 => cases hsTr.elim False.elim id; exact ⟨.i1, rfl, hqq', hRs'⟩
          | s2 => cases hsTr.elim False.elim id; exact ⟨.i2, rfl, hqq', hRs'⟩
          | _ => exact False.elim (hsTr.elim id id)
        · intro k' hk'
          cases k' with
          | i1 =>
            cases hk'
            obtain ⟨q', hqq', hRq'⟩ := hmust J.init .s0 hinit c .s1 rfl
            have hqq'' : J.lts.Tr J.init c q' := (J.toMTS_mustTr _ _ _).mp hqq'
            exact ⟨q', hqq'', hqq'', hRq'⟩
          | i2 =>
            cases hk'
            obtain ⟨q', hqq', hRq'⟩ := hmust J.init .s0 hinit c .s2 rfl
            have hqq'' : J.lts.Tr J.init c q' := (J.toMTS_mustTr _ _ _).mp hqq'
            exact ⟨q', hqq'', hqq'', hRq'⟩
          | _ => exact False.elim hk'
      | i1 =>
        obtain ⟨hqc, hRs1⟩ := hqk
        constructor
        · intro q' hqq'
          obtain ⟨s', hsTr, hRs'⟩ := htr q .s1 hRs1 x q' ((J.toMTS_tr _ _ _).mpr hqq')
          rw [MTS.tr_iff] at hsTr
          cases s' with
          | s3 =>
            cases hsTr.elim id False.elim
            exact ⟨.i3, rfl, LTS.MTr.stepL hqc (LTS.MTr.single J.lts hqq'), hRs'⟩
          | _ => exact False.elim (hsTr.elim id id)
        · intro k' hk'
          cases k' with
          | i3 =>
            cases hk'
            obtain ⟨q', hqq', hRs3⟩ := ha_s1 hqc hRs1
            exact ⟨q', hqq', LTS.MTr.stepL hqc (LTS.MTr.single J.lts hqq'), hRs3⟩
          | _ => exact False.elim hk'
      | i2 =>
        obtain ⟨hqc, hRs2⟩ := hqk
        constructor
        · intro q' hqq'
          obtain ⟨s', hsTr, hRs'⟩ := htr q .s2 hRs2 x q' ((J.toMTS_tr _ _ _).mpr hqq')
          rw [MTS.tr_iff] at hsTr
          cases s' with
          | s4 =>
            cases hsTr.elim False.elim id
            exact ⟨.i4, rfl, LTS.MTr.stepL hqc (LTS.MTr.single J.lts hqq'), hRs'⟩
          | _ => exact False.elim (hsTr.elim id id)
        · intro k' hk'
          cases k' with
          | i4 =>
            cases hk'
            obtain ⟨q', hqq', hRs4⟩ := hmust q .s2 hRs2 a .s4 rfl
            have hqq'' : J.lts.Tr q a q' := (J.toMTS_mustTr _ _ _).mp hqq'
            exact ⟨q', hqq'', LTS.MTr.stepL hqc (LTS.MTr.single J.lts hqq''), hRs4⟩
          | _ => exact False.elim hk'
      | i3 =>
        obtain ⟨hqca, hRs3⟩ := hqk
        constructor
        · intro q' hqq'
          obtain ⟨s', hsTr, hRs'⟩ := htr q .s3 hRs3 x q' ((J.toMTS_tr _ _ _).mpr hqq')
          rw [MTS.tr_iff] at hsTr
          cases s' with
          | s5 =>
            cases hsTr.elim id False.elim
            exact ⟨.i5, rfl, LTS.MTr.stepR J.lts hqca hqq', hRs'⟩
          | _ => exact False.elim (hsTr.elim id id)
        · intro k' hk'
          cases k' with
          | i5 =>
            cases hk'
            have hcaq : [c, a] ∈ J.toMTS.reachTraces q :=
              (J.mem_toMTS_reachTraces_iff q [c, a]).mpr hqca
            have hcaqw : [c, a] ∈ J.toMTS.reachTraces q3w :=
              (J.mem_toMTS_reachTraces_iff q3w [c, a]).mpr hq3w_mtr
            have henqw : J.toMTS.Enabled q3w b :=
              (MTS.enabled_iff _ _ _).mpr ⟨q5w, (J.toMTS_tr _ _ _).mpr hq3w_b⟩
            rcases hopt q .s3 hRs3 b .s5 rfl ⟨[c, a], hcaq, hca_s3⟩ with
              hdeact | ⟨q', hqq', hRs5⟩
            · exact False.elim (hdeact q3w [c, a] hcaq hcaqw henqw)
            · have hqq'' : J.lts.Tr q b q' := (J.toMTS_tr _ _ _).mp hqq'
              exact ⟨q', hqq'', LTS.MTr.stepR J.lts hqca hqq'', hRs5⟩
          | _ => exact False.elim hk'
      | i4 =>
        obtain ⟨_, hRs4⟩ := hqk
        constructor
        · intro q' hqq'
          obtain ⟨s', hsTr, _⟩ := htr q .s4 hRs4 x q' ((J.toMTS_tr _ _ _).mpr hqq')
          rw [MTS.tr_iff] at hsTr
          cases s' <;> exact False.elim (hsTr.elim id id)
        · intro k' hk'
          cases k' <;> exact False.elim hk'
      | i5 =>
        obtain ⟨_, hRs5⟩ := hqk
        constructor
        · intro q' hqq'
          obtain ⟨s', hsTr, _⟩ := htr q .s5 hRs5 x q' ((J.toMTS_tr _ _ _).mpr hqq')
          rw [MTS.tr_iff] at hsTr
          cases s' <;> exact False.elim (hsTr.elim id id)
        · intro k' hk'
          cases k' <;> exact False.elim hk'
    · right
      let B' : StateJ → Fig4I'State → Prop := fun q k ↦
        match k with
        | .i0' => q = J.init
        | .i1' | .i2' => J.lts.Tr J.init c q ∧ (R q .s1 ∨ R q .s2)
        | .i3' | .i4' => J.lts.MTr J.init [c, a] q ∧ (R q .s3 ∨ R q .s4)
      have hstep12 : ∀ {q q' : StateJ} {x : Action},
          J.lts.Tr J.init c q → (R q .s1 ∨ R q .s2) → J.lts.Tr q x q' →
          x = a ∧ J.lts.MTr J.init [c, a] q' ∧ (R q' .s3 ∨ R q' .s4) := by
        rintro q q' x hqc (hRs1 | hRs2) hqq'
        · obtain ⟨s', hsTr, hRs'⟩ := htr q .s1 hRs1 x q' ((J.toMTS_tr _ _ _).mpr hqq')
          rw [MTS.tr_iff] at hsTr
          cases s' with
          | s3 =>
            cases hsTr.elim id False.elim
            exact ⟨rfl, LTS.MTr.stepL hqc (LTS.MTr.single J.lts hqq'), Or.inl hRs'⟩
          | _ => exact False.elim (hsTr.elim id id)
        · obtain ⟨s', hsTr, hRs'⟩ := htr q .s2 hRs2 x q' ((J.toMTS_tr _ _ _).mpr hqq')
          rw [MTS.tr_iff] at hsTr
          cases s' with
          | s4 =>
            cases hsTr.elim False.elim id
            exact ⟨rfl, LTS.MTr.stepL hqc (LTS.MTr.single J.lts hqq'), Or.inr hRs'⟩
          | _ => exact False.elim (hsTr.elim id id)
      have hex12 : ∀ {q : StateJ},
          J.lts.Tr J.init c q → (R q .s1 ∨ R q .s2) →
          ∃ q', J.lts.Tr q a q' ∧ J.lts.MTr J.init [c, a] q' ∧ (R q' .s3 ∨ R q' .s4) := by
        rintro q hqc (hRs1 | hRs2)
        · obtain ⟨q', hqq', hRs3⟩ := ha_s1 hqc hRs1
          exact ⟨q', hqq', LTS.MTr.stepL hqc (LTS.MTr.single J.lts hqq'), Or.inl hRs3⟩
        · obtain ⟨q', hqq', hRs4⟩ := hmust q .s2 hRs2 a .s4 rfl
          have hqq'' : J.lts.Tr q a q' := (J.toMTS_mustTr _ _ _).mp hqq'
          exact ⟨q', hqq'', LTS.MTr.stepL hqc (LTS.MTr.single J.lts hqq''), Or.inr hRs4⟩
      have hterm34 : ∀ {q q' : StateJ} {x : Action},
          J.lts.MTr J.init [c, a] q → (R q .s3 ∨ R q .s4) → ¬ J.lts.Tr q x q' := by
        rintro q q' x hqca (hRs3 | hRs4) hqq'
        · obtain ⟨s', hsTr, _⟩ := htr q .s3 hRs3 x q' ((J.toMTS_tr _ _ _).mpr hqq')
          rw [MTS.tr_iff] at hsTr
          cases s' with
          | s5 => cases hsTr.elim id False.elim; exact hhasB ⟨q, q', hqca, hqq'⟩
          | _ => exact hsTr.elim id id
        · obtain ⟨s', hsTr, _⟩ := htr q .s4 hRs4 x q' ((J.toMTS_tr _ _ _).mpr hqq')
          rw [MTS.tr_iff] at hsTr
          cases s' <;> exact hsTr.elim id id
      rw [PointedLTS.stronglyBisimilar_iff]
      refine ⟨B', rfl, ?_⟩
      intro q k hqk x
      cases k with
      | i0' =>
        subst hqk
        constructor
        · intro q' hqq'
          obtain ⟨s', hsTr, hRs'⟩ := htr J.init .s0 hinit x q' ((J.toMTS_tr _ _ _).mpr hqq')
          rw [MTS.tr_iff] at hsTr
          cases s' with
          | s1 => cases hsTr.elim False.elim id; exact ⟨.i1', rfl, hqq', Or.inl hRs'⟩
          | s2 => cases hsTr.elim False.elim id; exact ⟨.i2', rfl, hqq', Or.inr hRs'⟩
          | _ => exact False.elim (hsTr.elim id id)
        · intro k' hk'
          cases k' with
          | i1' => cases hk'; exact ⟨q2, hq2_c, hq2_c, Or.inr hRq2⟩
          | i2' => cases hk'; exact ⟨q2, hq2_c, hq2_c, Or.inr hRq2⟩
          | _ => exact False.elim hk'
      | i1' =>
        obtain ⟨hqc, hR12⟩ := hqk
        constructor
        · intro q' hqq'
          obtain ⟨rfl, hca, h34⟩ := hstep12 hqc hR12 hqq'
          exact ⟨.i3', rfl, hca, h34⟩
        · intro k' hk'
          cases k' with
          | i3' => cases hk'; exact hex12 hqc hR12
          | _ => exact False.elim hk'
      | i2' =>
        obtain ⟨hqc, hR12⟩ := hqk
        constructor
        · intro q' hqq'
          obtain ⟨rfl, hca, h34⟩ := hstep12 hqc hR12 hqq'
          exact ⟨.i4', rfl, hca, h34⟩
        · intro k' hk'
          cases k' with
          | i4' => cases hk'; exact hex12 hqc hR12
          | _ => exact False.elim hk'
      | i3' =>
        obtain ⟨hqca, h34⟩ := hqk
        constructor
        · intro q' hqq'
          exact False.elim (hterm34 hqca h34 hqq')
        · intro k' hk'
          cases k' <;> exact False.elim hk'
      | i4' =>
        obtain ⟨hqca, h34⟩ := hqk
        constructor
        · intro q' hqq'
          exact False.elim (hterm34 hqca h34 hqq')
        · intro k' hk'
          cases k' <;> exact False.elim hk'
  · rintro (hI | hI')
    · exact isNMTSImpl_fig2S_of_bisim_fig4I hI
    · exact isNMTSImpl_fig2S_of_bisim_fig4I' hI'

/-- In Figure 4 (for the non-NMTS systems `S` and `T` of Figure 2),
`Impl_n(S) ⊆ Impl_n(T)` even though `S ⋠ₙ T`. -/
theorem fig4_nmtsImplSubset_fig2 {Action : Type v} (a b c : Action) :
    NMTSImplSubset.{w, 0, 0, v} (fig2S a b c) (fig2T a b c) := by
  rw [nmtsImplSubset_iff]
  intro _ J hJS
  rcases (fig4_nmtsImpl_fig2S_iff a b c J).mp hJS with hI | hI'
  · exact isNMTSImpl_fig2T_of_bisim_fig4I hI
  · exact isNMTSImpl_fig2T_of_bisim_fig4I' hI'

end Figures2And4

end Papers.arxiv_2310_08412
