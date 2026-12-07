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
# Consistency Examples: Necessity of Both Definitions 3 and 4 (Figures 3 and 5)

This module formalizes Figures 3 and 5 of Davide Basile, *Non-reducible Modal Transition Systems*
(`arXiv:2310.08412`, Section 3):

- **Figure 3** (`fig:needConsistence`): NMTS systems `S` and `T` with `Impl_m(S) ⊆ Impl_m(T)`
  and `S ⋠ₘ T`, `S ⋠ₙ T`, together with implementation `I` showing `I ⪯ₙ S`, `I ⋠ₙ T`,
  `I ⪯ₘ T`, and hence `Impl_n(S) ⊈ Impl_n(T)`.
- **Figure 5** (`fig:NonCoherentFinal`): MTSs `S` (not NMTS) and `T` (LTS/NMTS) satisfying
  `Impl_n(S) ⊆ Impl_n(T)` and `S ⋠ₙ T` (when `⪯ₙ` is applied to non-NMTS MTSs), while
  `Impl_m(S) ⊈ Impl_m(T)` and `S ⋠ₘ T`.
-/

public section

namespace Papers.arxiv_2310_08412

open Cslib

universe v w

/-! ### Figure 3 (`fig:needConsistence`): NMTS Alone Is Insufficient for Completeness of `⪯ₘ` -/

section Figure3

/-- States of the top-left NMTS `S` and bottom LTS `I` in Figure 3 (`fig:needConsistence`). -/
inductive Fig3SState : Type
  /-- Initial state `s̄` / `ī`. -/
  | s0
  /-- State `s₁` / `i₁`. -/
  | s1
  /-- State `s₂` / `i₂`. -/
  | s2
  /-- State `s₃` / `i₃`. -/
  | s3
  /-- State `s₄` / `i₄`. -/
  | s4
  /-- State `s₅` / `i₅`. -/
  | s5
  deriving DecidableEq

/-- States of the top-right NMTS `T` in Figure 3 (`fig:needConsistence`). -/
inductive Fig3TState : Type
  /-- Initial state `t̄`. -/
  | t0
  /-- State `t₁`. -/
  | t1
  /-- State `t₂`. -/
  | t2
  /-- State `t₃`. -/
  | t3
  /-- State `t₄`. -/
  | t4
  /-- State `t₅`. -/
  | t5
  /-- State `t₆`. -/
  | t6
  deriving DecidableEq

/-- The top-left NMTS `S` of Figure 3 (`fig:needConsistence`). -/
def fig3S {Action : Type v} (a b c : Action) : MTS Fig3SState Action where
  init := .s0
  optTr s x s' :=
    match s, s' with
    | .s1, .s3 | .s1, .s4 => x = a
    | .s3, .s5 => x = b
    | _, _ => False
  mustTr s x s' :=
    match s, s' with
    | .s0, .s1 | .s0, .s2 => x = c
    | _, _ => False
  disjoint_opt_must s _ s' := by
    cases s <;> cases s' <;> simp

/-- The top-right NMTS `T` of Figure 3 (`fig:needConsistence`). -/
def fig3T {Action : Type v} (a b c : Action) : MTS Fig3TState Action where
  init := .t0
  optTr t x t' :=
    match t, t' with
    | .t1, .t3 | .t1, .t4 | .t2, .t5 => x = a
    | _, _ => False
  mustTr t x t' :=
    match t, t' with
    | .t0, .t1 | .t0, .t2 => x = c
    | .t3, .t6 => x = b
    | _, _ => False
  disjoint_opt_must t _ t' := by
    cases t <;> cases t' <;> simp

/-- The bottom implementation LTS `I` of Figure 3 (`fig:needConsistence`). -/
def fig3I {Action : Type v} (a b c : Action) : PointedLTS Fig3SState Action where
  init := .s0
  lts :=
    { Tr := fun s x s' ↦
        match s, s' with
        | .s0, .s1 | .s0, .s2 => x = c
        | .s1, .s3 | .s1, .s4 => x = a
        | .s3, .s5 => x = b
        | _, _ => False }

private def fig3SDepth : Fig3SState → ℕ
  | .s0 => 0
  | .s1 | .s2 => 1
  | .s3 | .s4 => 2
  | .s5 => 3

private theorem fig3S_mtr_length {Action : Type v} {a b c : Action} {u1 u2 : Fig3SState}
    {w : List Action} (h : (fig3S a b c).toLTS.MTr u1 w u2) :
    fig3SDepth u2 = fig3SDepth u1 + w.length := by
  induction h with
  | refl => simp
  | @stepL p x q ws r htr _ ih =>
    rw [MTS.toLTS_tr, MTS.tr_iff] at htr
    have hd : fig3SDepth q = fig3SDepth p + 1 := by
      cases p <;> cases q <;> first | rfl | exact False.elim (htr.elim id id)
    simp only [List.length_cons]
    omega

private def fig3TDepth : Fig3TState → ℕ
  | .t0 => 0
  | .t1 | .t2 => 1
  | .t3 | .t4 | .t5 => 2
  | .t6 => 3

private theorem fig3T_mtr_length {Action : Type v} {a b c : Action} {u1 u2 : Fig3TState}
    {w : List Action} (h : (fig3T a b c).toLTS.MTr u1 w u2) :
    fig3TDepth u2 = fig3TDepth u1 + w.length := by
  induction h with
  | refl => simp
  | @stepL p x q ws r htr _ ih =>
    rw [MTS.toLTS_tr, MTS.tr_iff] at htr
    have hd : fig3TDepth q = fig3TDepth p + 1 := by
      cases p <;> cases q <;> first | rfl | exact False.elim (htr.elim id id)
    simp only [List.length_cons]
    omega

/-- `S` in Figure 3 is an NMTS. -/
theorem fig3S_isNMTS {Action : Type v} (a b c : Action) : (fig3S a b c).IsNMTS := by
  rw [MTS.isNMTS_iff]
  intro s s' w hw hw' x ⟨hm, ho⟩
  rw [MTS.mustEnabled_iff] at hm
  rw [MTS.optEnabled_iff] at ho
  obtain ⟨u1, hmust⟩ := hm
  obtain ⟨u2, hopt⟩ := ho
  rw [MTS.mem_reachTraces_iff] at hw hw'
  have h1 := fig3S_mtr_length hw
  have h2 := fig3S_mtr_length hw'
  have hlen : fig3SDepth s = fig3SDepth s' := by omega
  cases s <;> cases u1 <;> cases s' <;> cases u2 <;>
    first | exact False.elim hmust | exact False.elim hopt | simp [fig3SDepth] at hlen

/-- `T` in Figure 3 is an NMTS. -/
theorem fig3T_isNMTS {Action : Type v} (a b c : Action) : (fig3T a b c).IsNMTS := by
  rw [MTS.isNMTS_iff]
  intro t t' w hw hw' x ⟨hm, ho⟩
  rw [MTS.mustEnabled_iff] at hm
  rw [MTS.optEnabled_iff] at ho
  obtain ⟨u1, hmust⟩ := hm
  obtain ⟨u2, hopt⟩ := ho
  rw [MTS.mem_reachTraces_iff] at hw hw'
  have h1 := fig3T_mtr_length hw
  have h2 := fig3T_mtr_length hw'
  have hlen : fig3TDepth t = fig3TDepth t' := by omega
  cases t <;> cases u1 <;> cases t' <;> cases u2 <;>
    first | exact False.elim hmust | exact False.elim hopt | simp [fig3TDepth] at hlen

/-- In Figure 3, `S` does not modally refine `T` (`S ⋠ₘ T`). -/
theorem fig3_not_modalRefines {Action : Type v} (a b c : Action) :
    ¬ ModalRefines (fig3S a b c) (fig3T a b c) := by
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
      obtain ⟨s', hs3Must, _⟩ := hmust .s3 .t3 hRs3t' b .t6 rfl
      cases s' <;> exact hs3Must
    | t4 =>
      obtain ⟨t'', ht4Tr, _⟩ := htr .s3 .t4 hRs3t' b .s5 (MTS.Tr.of_opt rfl)
      rw [MTS.tr_iff] at ht4Tr
      cases t'' <;> exact ht4Tr.elim id id
    | _ => exact ht'Tr.elim id id
  | t2 =>
    obtain ⟨t', ht'Tr, hRs3t'⟩ := htr .s1 .t2 hRs1t a .s3 (MTS.Tr.of_opt rfl)
    rw [MTS.tr_iff] at ht'Tr
    cases t' with
    | t5 =>
      obtain ⟨t'', ht5Tr, _⟩ := htr .s3 .t5 hRs3t' b .s5 (MTS.Tr.of_opt rfl)
      rw [MTS.tr_iff] at ht5Tr
      cases t'' <;> exact ht5Tr.elim id id
    | _ => exact ht'Tr.elim id id
  | _ => exact htTr.elim id id

/-- In Figure 3, `S` is not an NMTS refinement of `T` (`S ⋠ₙ T`). -/
theorem fig3_not_nmtsRefines {Action : Type v} (a b c : Action) :
    ¬ NMTSRefines (fig3S a b c) (fig3T a b c) :=
  fun h ↦ fig3_not_modalRefines a b c h.modalRefines

/-- In Figure 3, every modal implementation of `S` is a modal implementation of `T`
(`Impl_m(S) ⊆ Impl_m(T)`). -/
theorem fig3_modalImplSubset {Action : Type v} (a b c : Action) :
    ModalImplSubset.{w, 0, 0, v} (fig3S a b c) (fig3T a b c) := by
  rw [modalImplSubset_iff]
  intro StateI I hI
  rw [isModalImpl_iff, modalRefines_iff] at hI ⊢
  obtain ⟨RS, hRS⟩ := hI
  rw [isModalRefinementRel_iff] at hRS
  obtain ⟨hSinit, hSmust, hStr⟩ := hRS
  let RT : StateI → Fig3TState → Prop := fun q t ↦
    match t with
    | .t0 => RS q .s0
    | .t1 => RS q .s1 ∨ RS q .s2
    | .t2 => RS q .s2
    | .t3 => RS q .s3 ∧ ∃ q', I.lts.Tr q b q'
    | .t4 => (RS q .s3 ∧ ¬ ∃ q', I.lts.Tr q b q') ∨ RS q .s4
    | .t5 => False
    | .t6 => RS q .s5
  refine ⟨RT, (isModalRefinementRel_iff I.toMTS (fig3T a b c) RT).mpr ⟨hSinit, ?_, ?_⟩⟩
  · intro q t hqt x t' htmust
    cases t <;> cases t'
    all_goals try exact False.elim htmust
    · cases htmust
      obtain ⟨q2, hq2, hRs2⟩ := hSmust q .s0 hqt c .s2 rfl
      exact ⟨q2, hq2, Or.inr hRs2⟩
    · cases htmust
      obtain ⟨q2, hq2, hRs2⟩ := hSmust q .s0 hqt c .s2 rfl
      exact ⟨q2, hq2, hRs2⟩
    · cases htmust
      obtain ⟨hRs3, q', hqq'⟩ := hqt
      obtain ⟨s', hsTr, hRs'⟩ := hStr q .s3 hRs3 b q' ((I.toMTS_tr _ _ _).mpr hqq')
      rw [MTS.tr_iff] at hsTr
      cases s' with
      | s5 => exact ⟨q', (I.toMTS_mustTr _ _ _).mpr hqq', hRs'⟩
      | _ => exact False.elim (hsTr.elim id id)
  · intro q t hqt x q' hqTr
    have hqq' : I.lts.Tr q x q' := (I.toMTS_tr _ _ _).mp hqTr
    cases t with
    | t0 =>
      obtain ⟨s', hsTr, hRs'⟩ := hStr q .s0 hqt x q' hqTr
      rw [MTS.tr_iff] at hsTr
      cases s' with
      | s1 => cases hsTr.elim False.elim id; exact ⟨.t1, MTS.Tr.of_must rfl, Or.inl hRs'⟩
      | s2 => cases hsTr.elim False.elim id; exact ⟨.t2, MTS.Tr.of_must rfl, hRs'⟩
      | _ => exact False.elim (hsTr.elim id id)
    | t1 =>
      rcases hqt with hRs1 | hRs2
      · obtain ⟨s', hsTr, hRs'⟩ := hStr q .s1 hRs1 x q' hqTr
        rw [MTS.tr_iff] at hsTr
        cases s' with
        | s3 =>
          cases hsTr.elim id False.elim
          by_cases hen : ∃ q'', I.lts.Tr q' b q''
          · exact ⟨.t3, MTS.Tr.of_opt rfl, hRs', hen⟩
          · exact ⟨.t4, MTS.Tr.of_opt rfl, Or.inl ⟨hRs', hen⟩⟩
        | s4 =>
          cases hsTr.elim id False.elim
          exact ⟨.t4, MTS.Tr.of_opt rfl, Or.inr hRs'⟩
        | _ => exact False.elim (hsTr.elim id id)
      · obtain ⟨s', hsTr, _⟩ := hStr q .s2 hRs2 x q' hqTr
        rw [MTS.tr_iff] at hsTr
        cases s' <;> exact False.elim (hsTr.elim id id)
    | t2 =>
      obtain ⟨s', hsTr, _⟩ := hStr q .s2 hqt x q' hqTr
      rw [MTS.tr_iff] at hsTr
      cases s' <;> exact False.elim (hsTr.elim id id)
    | t3 =>
      obtain ⟨s', hsTr, hRs'⟩ := hStr q .s3 hqt.1 x q' hqTr
      rw [MTS.tr_iff] at hsTr
      cases s' with
      | s5 => cases hsTr.elim id False.elim; exact ⟨.t6, MTS.Tr.of_must rfl, hRs'⟩
      | _ => exact False.elim (hsTr.elim id id)
    | t4 =>
      rcases hqt with ⟨hRs3, hnob⟩ | hRs4
      · obtain ⟨s', hsTr, _⟩ := hStr q .s3 hRs3 x q' hqTr
        rw [MTS.tr_iff] at hsTr
        cases s' with
        | s5 => cases hsTr.elim id False.elim; exact False.elim (hnob ⟨q', hqq'⟩)
        | _ => exact False.elim (hsTr.elim id id)
      · obtain ⟨s', hsTr, _⟩ := hStr q .s4 hRs4 x q' hqTr
        rw [MTS.tr_iff] at hsTr
        cases s' <;> exact False.elim (hsTr.elim id id)
    | t5 => exact False.elim hqt
    | t6 =>
      obtain ⟨s', hsTr, _⟩ := hStr q .s5 hqt x q' hqTr
      rw [MTS.tr_iff] at hsTr
      cases s' <;> exact False.elim (hsTr.elim id id)

/-- In Figure 3, the bottom LTS `I` is an NMTS implementation of `S` (`I ⪯ₙ S`). -/
theorem fig3I_isNMTSImpl_fig3S {Action : Type v} (a b c : Action) :
    IsNMTSImpl (fig3I a b c) (fig3S a b c) := by
  rw [isNMTSImpl_iff, nmtsRefines_iff]
  refine ⟨Eq, (isNMTSRefinementRel_iff (fig3I a b c).toMTS (fig3S a b c) Eq).mpr
    ⟨(isModalRefinementRel_iff _ _ _).mpr ⟨(fig3I a b c).toMTS_init, ?_, ?_⟩, ?_⟩⟩
  · intro s t hst x t' hmust
    subst hst
    cases s <;> cases t'
    all_goals try exact False.elim hmust
    · cases hmust; exact ⟨.s1, (fig3I a b c).toMTS_mustTr _ _ _ |>.mpr rfl, rfl⟩
    · cases hmust; exact ⟨.s2, (fig3I a b c).toMTS_mustTr _ _ _ |>.mpr rfl, rfl⟩
  · intro s t hst x s' hsTr
    subst hst
    have htr : (fig3I a b c).lts.Tr s x s' := (fig3I a b c).toMTS_tr _ _ _ |>.mp hsTr
    cases s <;> cases s'
    all_goals try exact False.elim htr
    · cases htr; exact ⟨.s1, MTS.Tr.of_must rfl, rfl⟩
    · cases htr; exact ⟨.s2, MTS.Tr.of_must rfl, rfl⟩
    · cases htr; exact ⟨.s3, MTS.Tr.of_opt rfl, rfl⟩
    · cases htr; exact ⟨.s4, MTS.Tr.of_opt rfl, rfl⟩
    · cases htr; exact ⟨.s5, MTS.Tr.of_opt rfl, rfl⟩
  · intro s t hst x t' hopt _
    subst hst
    cases s <;> cases t'
    all_goals try exact False.elim hopt
    · cases hopt; exact Or.inr ⟨.s3, (fig3I a b c).toMTS_tr _ _ _ |>.mpr rfl, rfl⟩
    · cases hopt; exact Or.inr ⟨.s4, (fig3I a b c).toMTS_tr _ _ _ |>.mpr rfl, rfl⟩
    · cases hopt; exact Or.inr ⟨.s5, (fig3I a b c).toMTS_tr _ _ _ |>.mpr rfl, rfl⟩

/-- In Figure 3, `I` is a modal implementation of `T` (`I ⪯ₘ T`). -/
theorem fig3I_isModalImpl_fig3T {Action : Type v} (a b c : Action) :
    IsModalImpl (fig3I a b c) (fig3T a b c) :=
  (modalImplSubset_iff (fig3S a b c) (fig3T a b c)).mp (fig3_modalImplSubset a b c)
    (fig3I a b c) (fig3I_isNMTSImpl_fig3S a b c).isModalImpl

/-- In Figure 3, `I` is not an NMTS implementation of `T` (`I ⋠ₙ T`). -/
theorem fig3I_not_isNMTSImpl_fig3T {Action : Type v} (a b c : Action) :
    ¬ IsNMTSImpl (fig3I a b c) (fig3T a b c) := by
  rw [isNMTSImpl_iff, nmtsRefines_iff]
  rintro ⟨R, hR⟩
  rcases (isNMTSRefinementRel_iff (fig3I a b c).toMTS (fig3T a b c) R).mp hR with ⟨hmod, hopt⟩
  rw [isModalRefinementRel_iff] at hmod
  obtain ⟨hinit, hmust, htr⟩ := hmod
  rw [(fig3I a b c).toMTS_init] at hinit
  obtain ⟨q, hqMust, hRqt2⟩ := hmust .s0 .t0 hinit c .t2 rfl
  have hqc : (fig3I a b c).lts.Tr .s0 c q := (fig3I a b c).toMTS_mustTr _ _ _ |>.mp hqMust
  cases q with
  | s1 =>
    have hs13 : (fig3I a b c).toMTS.Tr .s1 a .s3 := (fig3I a b c).toMTS_tr _ _ _ |>.mpr rfl
    obtain ⟨t', ht'Tr, hRs3t'⟩ := htr .s1 .t2 hRqt2 a .s3 hs13
    rw [MTS.tr_iff] at ht'Tr
    cases t' with
    | t5 =>
      have hs35 : (fig3I a b c).toMTS.Tr .s3 b .s5 := (fig3I a b c).toMTS_tr _ _ _ |>.mpr rfl
      obtain ⟨t'', ht5Tr, _⟩ := htr .s3 .t5 hRs3t' b .s5 hs35
      rw [MTS.tr_iff] at ht5Tr
      cases t'' <;> exact ht5Tr.elim id id
    | _ => exact ht'Tr.elim id id
  | s2 =>
    have hc_s2 : [c] ∈ (fig3I a b c).toMTS.reachTraces .s2 :=
      ((fig3I a b c).mem_toMTS_reachTraces_iff .s2 [c]).mpr (LTS.MTr.single _ rfl)
    have hc_s1 : [c] ∈ (fig3I a b c).toMTS.reachTraces .s1 :=
      ((fig3I a b c).mem_toMTS_reachTraces_iff .s1 [c]).mpr (LTS.MTr.single _ rfl)
    have hc_t2 : [c] ∈ (fig3T a b c).reachTraces .t2 :=
      MTS.single_mem_reachTraces (MTS.Tr.of_must rfl)
    have hs1_ena : (fig3I a b c).toMTS.Enabled .s1 a :=
      (MTS.enabled_iff _ _ _).mpr ⟨.s3, (fig3I a b c).toMTS_tr _ _ _ |>.mpr rfl⟩
    rcases hopt .s2 .t2 hRqt2 a .t5 rfl ⟨[c], hc_s2, hc_t2⟩ with hdeact | ⟨q', hs2a, _⟩
    · exact hdeact .s1 [c] hc_s2 hc_s1 hs1_ena
    · have htr2 : (fig3I a b c).lts.Tr .s2 a q' := (fig3I a b c).toMTS_tr _ _ _ |>.mp hs2a
      cases q' <;> exact htr2
  | _ => exact hqc

/-- In Figure 3, `Impl_n(S) ⊈ Impl_n(T)` (witnessed by `I`). -/
theorem fig3_not_nmtsImplSubset {Action : Type v} (a b c : Action) :
    ¬ NMTSImplSubset.{0, 0, 0, v} (fig3S a b c) (fig3T a b c) := by
  rw [nmtsImplSubset_iff]
  intro hsub
  exact fig3I_not_isNMTSImpl_fig3T a b c (hsub (fig3I a b c) (fig3I_isNMTSImpl_fig3S a b c))

end Figure3

/-! ### Figure 5 (`fig:NonCoherentFinal`): Definition 4 Alone Is Insufficient Without NMTS -/

section Figure5

/-- States of the MTSs `S` and `T` in Figure 5 (`fig:NonCoherentFinal`). -/
inductive Fig5State : Type
  /-- Initial state `s̄` / `t̄`. -/
  | q0
  /-- Upper state `s₁` / `t₁`. -/
  | q1
  /-- Lower state `s₂` / `t₂`. -/
  | q2
  /-- Upper leaf `s₃` / `t₃`. -/
  | q3
  /-- Lower leaf `s₄` / `t₄`. -/
  | q4
  deriving DecidableEq

/-- The left MTS `S` of Figure 5 (`fig:NonCoherentFinal`): `q0 —c→_□ q1, q2`, `q1 —a→_∘ q3`,
`q2 —a→_□ q4`. -/
def fig5S {Action : Type v} (a c : Action) : MTS Fig5State Action where
  init := .q0
  optTr s x s' :=
    match s, s' with
    | .q1, .q3 => x = a
    | _, _ => False
  mustTr s x s' :=
    match s, s' with
    | .q0, .q1 | .q0, .q2 => x = c
    | .q2, .q4 => x = a
    | _, _ => False
  disjoint_opt_must s _ s' := by
    cases s <;> cases s' <;> simp

/-- The right MTS `T` of Figure 5 (`fig:NonCoherentFinal`): all four transitions are necessary
(so `T` is an LTS/NMTS). -/
def fig5T {Action : Type v} (a c : Action) : MTS Fig5State Action where
  init := .q0
  optTr _ _ _ := False
  mustTr t x t' :=
    match t, t' with
    | .q0, .q1 | .q0, .q2 => x = c
    | .q1, .q3 | .q2, .q4 => x = a
    | _, _ => False
  disjoint_opt_must _ _ _ h := h.1

/-- `S` in Figure 5 is not an NMTS. -/
theorem fig5S_not_isNMTS {Action : Type v} (a c : Action) : ¬ (fig5S a c).IsNMTS := by
  rw [MTS.isNMTS_iff]
  intro hnmts
  have hc1 : [c] ∈ (fig5S a c).reachTraces .q1 :=
    MTS.single_mem_reachTraces (MTS.Tr.of_must rfl)
  have hc2 : [c] ∈ (fig5S a c).reachTraces .q2 :=
    MTS.single_mem_reachTraces (MTS.Tr.of_must rfl)
  exact hnmts .q2 .q1 [c] hc2 hc1 a
    ⟨(MTS.mustEnabled_iff _ _ _).mpr ⟨.q4, rfl⟩, (MTS.optEnabled_iff _ _ _).mpr ⟨.q3, rfl⟩⟩

/-- `T` in Figure 5 is an LTS (and hence an NMTS). -/
theorem fig5T_isNMTS {Action : Type v} (a c : Action) : (fig5T a c).IsNMTS :=
  MTS.IsLTS.isNMTS ((MTS.isLTS_iff _).mpr (fun _ _ _ h ↦ h))

/-- In Figure 5, `S` does not modally refine `T` (`S ⋠ₘ T`). -/
theorem fig5_not_modalRefines {Action : Type v} (a c : Action) :
    ¬ ModalRefines (fig5S a c) (fig5T a c) := by
  rw [modalRefines_iff]
  rintro ⟨R, hR⟩
  rw [isModalRefinementRel_iff] at hR
  obtain ⟨hinit, hmust, htr⟩ := hR
  obtain ⟨t, htTr, hRq1t⟩ := htr .q0 .q0 hinit c .q1 (MTS.Tr.of_must rfl)
  rw [MTS.tr_iff] at htTr
  cases t with
  | q1 =>
    obtain ⟨s', hq1Must, _⟩ := hmust .q1 .q1 hRq1t a .q3 rfl
    cases s' <;> exact hq1Must
  | q2 =>
    obtain ⟨s', hq1Must, _⟩ := hmust .q1 .q2 hRq1t a .q4 rfl
    cases s' <;> exact hq1Must
  | _ => exact htTr.elim id id

/-- In Figure 5, `S` is not an NMTS refinement of `T` (`S ⋠ₙ T`). -/
theorem fig5_not_nmtsRefines {Action : Type v} (a c : Action) :
    ¬ NMTSRefines (fig5S a c) (fig5T a c) :=
  fun h ↦ fig5_not_modalRefines a c h.modalRefines

/-- In Figure 5, `Impl_m(S) ⊈ Impl_m(T)` (witnessed by discarding the optional `a`-transition
from `q1`). -/
theorem fig5_not_modalImplSubset {Action : Type v} (a c : Action) :
    ¬ ModalImplSubset.{0, 0, 0, v} (fig5S a c) (fig5T a c) := by
  rw [modalImplSubset_iff]
  intro hsub
  let I : PointedLTS Fig5State Action :=
    { init := .q0
      lts :=
        { Tr := fun s x s' ↦
            match s, s' with
            | .q0, .q1 | .q0, .q2 => x = c
            | .q2, .q4 => x = a
            | _, _ => False } }
  have hIS : IsModalImpl I (fig5S a c) := by
    rw [isModalImpl_iff, modalRefines_iff]
    refine ⟨Eq, (isModalRefinementRel_iff _ _ _).mpr ⟨I.toMTS_init, ?_, ?_⟩⟩
    · intro s t hst x t' hmust
      subst hst
      exact ⟨t', (I.toMTS_mustTr _ _ _).mpr hmust, rfl⟩
    · intro s t hst x s' hsTr
      subst hst
      exact ⟨s', MTS.Tr.of_must ((I.toMTS_tr _ _ _).mp hsTr), rfl⟩
  have hIT := hsub I hIS
  rw [isModalImpl_iff, modalRefines_iff] at hIT
  obtain ⟨R, hR⟩ := hIT
  rw [isModalRefinementRel_iff] at hR
  obtain ⟨hinit, hmust, htr⟩ := hR
  rw [I.toMTS_init] at hinit
  obtain ⟨t, htTr, hRq1t⟩ := htr .q0 .q0 hinit c .q1 ((I.toMTS_tr _ _ _).mpr rfl)
  rw [MTS.tr_iff] at htTr
  cases t with
  | q1 =>
    obtain ⟨s', hq1Must, _⟩ := hmust .q1 .q1 hRq1t a .q3 rfl
    have htr1 : I.lts.Tr .q1 a s' := (I.toMTS_mustTr _ _ _).mp hq1Must
    cases s' <;> exact htr1
  | q2 =>
    obtain ⟨s', hq1Must, _⟩ := hmust .q1 .q2 hRq1t a .q4 rfl
    have htr1 : I.lts.Tr .q1 a s' := (I.toMTS_mustTr _ _ _).mp hq1Must
    cases s' <;> exact htr1
  | _ => exact htTr.elim id id

/-- In Figure 5, `Impl_n(S) ⊆ Impl_n(T)` (under the assumption that `⪯ₙ` is applied to MTS `S`). -/
theorem fig5_nmtsImplSubset {Action : Type v} (a c : Action) :
    NMTSImplSubset.{w, 0, 0, v} (fig5S a c) (fig5T a c) := by
  rw [nmtsImplSubset_iff]
  intro StateI I hI
  rw [isNMTSImpl_iff, nmtsRefines_iff] at hI
  obtain ⟨RS, hRS⟩ := hI
  rcases (isNMTSRefinementRel_iff I.toMTS (fig5S a c) RS).mp hRS with ⟨hSmod, hSopt⟩
  rw [isModalRefinementRel_iff] at hSmod
  obtain ⟨hSinit, hSmust, hStr⟩ := hSmod
  rw [I.toMTS_init] at hSinit
  obtain ⟨q2, hq2_tr, hRq2⟩ := hSmust I.init .q0 hSinit c .q2 rfl
  obtain ⟨q4, hq4_tr, _⟩ := hSmust q2 .q2 hRq2 a .q4 rfl
  have hq2_c : I.lts.Tr I.init c q2 := (I.toMTS_mustTr _ _ _).mp hq2_tr
  have hq2_ena : I.toMTS.Enabled q2 a := (MTS.enabled_iff _ _ _).mpr ⟨q4, MTS.Tr.of_must hq4_tr⟩
  have hc_q1 : [c] ∈ (fig5S a c).reachTraces .q1 :=
    MTS.single_mem_reachTraces (MTS.Tr.of_must rfl)
  let RT : StateI → Fig5State → Prop := fun q t ↦
    match t with
    | .q0 => q = I.init
    | .q1 | .q2 => I.lts.Tr I.init c q ∧ (RS q .q1 ∨ RS q .q2)
    | .q3 | .q4 => RS q .q3 ∨ RS q .q4
  have hex_a : ∀ {q : StateI}, I.lts.Tr I.init c q → (RS q .q1 ∨ RS q .q2) →
      ∃ q', I.toMTS.mustTr q a q' ∧ (RS q' .q3 ∨ RS q' .q4) := by
    rintro q hqc (hRq1 | hRq2')
    · have hcq : [c] ∈ I.toMTS.reachTraces q :=
        (I.mem_toMTS_reachTraces_iff q [c]).mpr (LTS.MTr.single I.lts hqc)
      have hcq2 : [c] ∈ I.toMTS.reachTraces q2 :=
        (I.mem_toMTS_reachTraces_iff q2 [c]).mpr (LTS.MTr.single I.lts hq2_c)
      rcases hSopt q .q1 hRq1 a .q3 rfl ⟨[c], hcq, hc_q1⟩ with hdeact | ⟨q', hqq', hRq3⟩
      · exact False.elim (hdeact q2 [c] hcq hcq2 hq2_ena)
      · exact ⟨q', (I.toMTS_mustTr _ _ _).mpr ((I.toMTS_tr _ _ _).mp hqq'), Or.inl hRq3⟩
    · obtain ⟨q', hqq', hRq4⟩ := hSmust q .q2 hRq2' a .q4 rfl
      exact ⟨q', hqq', Or.inr hRq4⟩
  have hstep_12 : ∀ {q q' : StateI} {x : Action}, (RS q .q1 ∨ RS q .q2) → I.toMTS.Tr q x q' →
      x = a ∧ (RS q' .q3 ∨ RS q' .q4) := by
    rintro q q' x (hRq1 | hRq2') hqTr
    · obtain ⟨s', hsTr, hRs'⟩ := hStr q .q1 hRq1 x q' hqTr
      rw [MTS.tr_iff] at hsTr
      cases s' with
      | q3 => exact ⟨hsTr.elim id False.elim, Or.inl hRs'⟩
      | _ => exact False.elim (hsTr.elim id id)
    · obtain ⟨s', hsTr, hRs'⟩ := hStr q .q2 hRq2' x q' hqTr
      rw [MTS.tr_iff] at hsTr
      cases s' with
      | q4 => exact ⟨hsTr.elim False.elim id, Or.inr hRs'⟩
      | _ => exact False.elim (hsTr.elim id id)
  have hterm_34 : ∀ {q q' : StateI} {x : Action}, (RS q .q3 ∨ RS q .q4) → ¬ I.toMTS.Tr q x q' := by
    rintro q q' x (hRq3 | hRq4) hqTr
    · obtain ⟨s', hsTr, _⟩ := hStr q .q3 hRq3 x q' hqTr
      rw [MTS.tr_iff] at hsTr
      cases s' <;> exact hsTr.elim id id
    · obtain ⟨s', hsTr, _⟩ := hStr q .q4 hRq4 x q' hqTr
      rw [MTS.tr_iff] at hsTr
      cases s' <;> exact hsTr.elim id id
  have hT_lts : (fig5T a c).IsLTS := (MTS.isLTS_iff _).mpr (fun _ _ _ h ↦ h)
  rw [isNMTSImpl_iff, nmtsRefines_iff_modalRefines_of_isLTS hT_lts, modalRefines_iff]
  refine ⟨RT, (isModalRefinementRel_iff _ _ _).mpr ⟨I.toMTS_init, ?_, ?_⟩⟩
  · intro q t hqt x t' htmust
    cases t <;> cases t'
    all_goals try exact False.elim htmust
    · cases htmust; subst hqt; exact ⟨q2, hq2_tr, hq2_c, Or.inr hRq2⟩
    · cases htmust; subst hqt; exact ⟨q2, hq2_tr, hq2_c, Or.inr hRq2⟩
    · cases htmust; exact hex_a hqt.1 hqt.2
    · cases htmust; exact hex_a hqt.1 hqt.2
  · intro q t hqt x q' hqTr
    cases t with
    | q0 =>
      subst hqt
      obtain ⟨s', hsTr, hRs'⟩ := hStr I.init .q0 hSinit x q' hqTr
      rw [MTS.tr_iff] at hsTr
      cases s' with
      | q1 =>
        cases hsTr.elim False.elim id
        exact ⟨.q1, MTS.Tr.of_must rfl, (I.toMTS_tr _ _ _).mp hqTr, Or.inl hRs'⟩
      | q2 =>
        cases hsTr.elim False.elim id
        exact ⟨.q2, MTS.Tr.of_must rfl, (I.toMTS_tr _ _ _).mp hqTr, Or.inr hRs'⟩
      | _ => exact False.elim (hsTr.elim id id)
    | q1 =>
      obtain ⟨rfl, h34⟩ := hstep_12 hqt.2 hqTr
      exact ⟨.q3, MTS.Tr.of_must rfl, h34⟩
    | q2 =>
      obtain ⟨rfl, h34⟩ := hstep_12 hqt.2 hqTr
      exact ⟨.q4, MTS.Tr.of_must rfl, h34⟩
    | q3 => exact False.elim (hterm_34 hqt hqTr)
    | q4 => exact False.elim (hterm_34 hqt hqTr)

end Figure5

end Papers.arxiv_2310_08412
