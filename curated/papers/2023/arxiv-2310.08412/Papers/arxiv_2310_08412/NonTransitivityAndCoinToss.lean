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
# Comparison of `⪯ₘ` and `⪯ₙ`, Non-Transitivity, Unsoundness, and Coin Toss Game (Figures 6–8)

This module formalizes Figures 6–8 and Sections 3–5 of Davide Basile, *Non-reducible Modal
Transition Systems* (`arXiv:2310.08412`):

- **Figure 6** (`fig:example`): two NMTSs `S` and `T` with `S ⪯ₘ T` and `T ⪯ₘ S`, yet `S ⋠ₙ T`
  and `T ⋠ₙ S`; together with `I_T` satisfying `I_T ⪯ₙ T`, `I_T ⪯ₘ S`, and `I_T ⋠ₙ S`.
- **Figure 7** (`fig:notransitivity`): three NMTSs `U`, `T`, and `S` (with `S` an LTS
  implementation) satisfying `T ⪯ₙ U` and `S ⪯ₙ T`, yet `S ⋠ₙ U`, proving that `⪯ₙ` is
  neither transitive (`nmtsRefines_not_transitive`) nor sound (`nmtsRefines_not_sound`).
- **Figure 8** (`fig:cointoss`, Section 4): the coin toss NMTS `C`, valid NMTS implementations
  (`I_∞` infinite plays, `I_1` single play, `I_0` zero plays), invalid biased modal
  implementations (`I_head`, `I_tail`) rejected by `⪯ₙ`, and the general theorem
  `coinToss_nonReducibleNondeterminism` showing that every reachable state of every NMTS
  implementation enabling `toss` preserves both `win` and `lose` branches.
- **Section 5**: strict inclusion of Coherent MTS (CMTS) inside NMTS (`cmts_strict_subset_nmts`),
  plus a joint non-vacuity witness (`nonVacuity_nmts_refinement`).
-/

public section

namespace Papers.arxiv_2310_08412

open Cslib

universe v w

/-! ### Figure 6 (`fig:example`): Separating Modal Refinement and NMTS Refinement -/

section Figure6

/-- States of the left MTS `S` in Figure 6 (`fig:example`). -/
inductive Fig6SState : Type
  /-- Initial state `s̄`. -/
  | s0
  /-- Branch state `s₁` with optional `b`. -/
  | s1
  /-- Terminal branch state `s₂`. -/
  | s2
  /-- Terminal state `s₃` reached via `ab`. -/
  | s3
  deriving DecidableEq

/-- States of the right MTS `T` and LTS `I_T` in Figure 6 (`fig:example`). -/
inductive Fig6TState : Type
  /-- Initial state `t̄`. -/
  | t0
  /-- Intermediate state `t₁`. -/
  | t1
  /-- Terminal state `t₂`. -/
  | t2
  deriving DecidableEq

/-- The left MTS `S` of Figure 6 (`fig:example`). -/
def fig6S {Action : Type v} (a b : Action) : MTS Fig6SState Action where
  init := .s0
  optTr s x s' :=
    match s, s' with
    | .s0, .s1 | .s0, .s2 => x = a
    | .s1, .s3 => x = b
    | _, _ => False
  mustTr _ _ _ := False
  disjoint_opt_must _ _ _ h := h.2

/-- The right MTS `T` of Figure 6 (`fig:example`). -/
def fig6T {Action : Type v} (a b : Action) : MTS Fig6TState Action where
  init := .t0
  optTr t x t' :=
    match t, t' with
    | .t0, .t1 => x = a
    | .t1, .t2 => x = b
    | _, _ => False
  mustTr _ _ _ := False
  disjoint_opt_must _ _ _ h := h.2

/-- The LTS `I_T` obtained by switching all transitions of `T` in Figure 6 to necessary
(Section 3, lines 545–546 of `arXiv:2310.08412`). -/
def fig6IT {Action : Type v} (a b : Action) : PointedLTS Fig6TState Action where
  init := .t0
  lts :=
    { Tr := fun t x t' ↦
        match t, t' with
        | .t0, .t1 => x = a
        | .t1, .t2 => x = b
        | _, _ => False }

/-- `S` in Figure 6 is an NMTS (it has no necessary transitions). -/
theorem fig6S_isNMTS {Action : Type v} (a b : Action) : (fig6S a b).IsNMTS := by
  rw [MTS.isNMTS_iff]
  intro _ _ _ _ _ _ ⟨hm, _⟩
  rw [MTS.mustEnabled_iff] at hm
  obtain ⟨_, hfalse⟩ := hm
  exact hfalse

/-- `T` in Figure 6 is an NMTS (it has no necessary transitions). -/
theorem fig6T_isNMTS {Action : Type v} (a b : Action) : (fig6T a b).IsNMTS := by
  rw [MTS.isNMTS_iff]
  intro _ _ _ _ _ _ ⟨hm, _⟩
  rw [MTS.mustEnabled_iff] at hm
  obtain ⟨_, hfalse⟩ := hm
  exact hfalse

/-- In Figure 6, `S ⪯ₘ T`. -/
theorem fig6_modalRefines_ST {Action : Type v} (a b : Action) :
    ModalRefines (fig6S a b) (fig6T a b) := by
  let R : Fig6SState → Fig6TState → Prop := fun s t ↦
    match s, t with
    | .s0, .t0 | .s1, .t1 | .s2, .t1 | .s3, .t2 => True
    | _, _ => False
  rw [modalRefines_iff]
  refine ⟨R, (isModalRefinementRel_iff _ _ _).mpr ⟨trivial, ?_, ?_⟩⟩
  · intro _ _ _ _ _ hmust
    exact False.elim hmust
  · intro s t hst x s' hsTr
    rw [MTS.tr_iff] at hsTr
    cases s <;> cases t <;> cases s'
    all_goals first
      | exact False.elim hst
      | exact False.elim (hsTr.elim id id)
      | (cases hsTr.elim id False.elim; exact ⟨.t1, MTS.Tr.of_opt rfl, trivial⟩)
      | (cases hsTr.elim id False.elim; exact ⟨.t2, MTS.Tr.of_opt rfl, trivial⟩)

/-- In Figure 6, `T ⪯ₘ S`. -/
theorem fig6_modalRefines_TS {Action : Type v} (a b : Action) :
    ModalRefines (fig6T a b) (fig6S a b) := by
  let R : Fig6TState → Fig6SState → Prop := fun t s ↦
    match t, s with
    | .t0, .s0 | .t1, .s1 | .t2, .s3 => True
    | _, _ => False
  rw [modalRefines_iff]
  refine ⟨R, (isModalRefinementRel_iff _ _ _).mpr ⟨trivial, ?_, ?_⟩⟩
  · intro _ _ _ _ _ hmust
    exact False.elim hmust
  · intro t s hts x t' htTr
    rw [MTS.tr_iff] at htTr
    cases t <;> cases s <;> cases t'
    all_goals first
      | exact False.elim hts
      | exact False.elim (htTr.elim id id)
      | (cases htTr.elim id False.elim; exact ⟨.s1, MTS.Tr.of_opt rfl, trivial⟩)
      | (cases htTr.elim id False.elim; exact ⟨.s3, MTS.Tr.of_opt rfl, trivial⟩)

/-- In Figure 6, `S ⋠ₙ T`. -/
theorem fig6_not_nmtsRefines_ST {Action : Type v} (a b : Action) :
    ¬ NMTSRefines (fig6S a b) (fig6T a b) := by
  rw [nmtsRefines_iff]
  rintro ⟨R, hR⟩
  rcases (isNMTSRefinementRel_iff (fig6S a b) (fig6T a b) R).mp hR with ⟨hmod, hopt⟩
  rw [isModalRefinementRel_iff] at hmod
  obtain ⟨hinit, _, htr⟩ := hmod
  obtain ⟨t, htTr, hRs2t⟩ := htr .s0 .t0 hinit a .s2 (MTS.Tr.of_opt rfl)
  rw [MTS.tr_iff] at htTr
  cases t with
  | t1 =>
    have ha_s2 : [a] ∈ (fig6S a b).reachTraces .s2 :=
      MTS.single_mem_reachTraces (MTS.Tr.of_opt rfl)
    have ha_s1 : [a] ∈ (fig6S a b).reachTraces .s1 :=
      MTS.single_mem_reachTraces (MTS.Tr.of_opt rfl)
    have ha_t1 : [a] ∈ (fig6T a b).reachTraces .t1 :=
      MTS.single_mem_reachTraces (MTS.Tr.of_opt rfl)
    have hs1_enb : (fig6S a b).Enabled .s1 b :=
      (MTS.enabled_iff _ _ _).mpr ⟨.s3, MTS.Tr.of_opt rfl⟩
    rcases hopt .s2 .t1 hRs2t b .t2 rfl ⟨[a], ha_s2, ha_t1⟩ with hdeact | ⟨s', hs2b, _⟩
    · exact hdeact .s1 [a] ha_s2 ha_s1 hs1_enb
    · rw [MTS.tr_iff] at hs2b
      cases s' <;> exact hs2b.elim id id
  | _ => exact htTr.elim id id

/-- In Figure 6, `T ⋠ₙ S`. -/
theorem fig6_not_nmtsRefines_TS {Action : Type v} (a b : Action) :
    ¬ NMTSRefines (fig6T a b) (fig6S a b) := by
  rw [nmtsRefines_iff]
  rintro ⟨R, hR⟩
  rcases (isNMTSRefinementRel_iff (fig6T a b) (fig6S a b) R).mp hR with ⟨hmod, hopt⟩
  rw [isModalRefinementRel_iff] at hmod
  obtain ⟨hinit, _, htr⟩ := hmod
  have hnilT : [] ∈ (fig6T a b).reachTraces .t0 := MTS.nil_mem_reachTraces_init _
  have hnilS : [] ∈ (fig6S a b).reachTraces .s0 := MTS.nil_mem_reachTraces_init _
  have ht0_ena : (fig6T a b).Enabled .t0 a :=
    (MTS.enabled_iff _ _ _).mpr ⟨.t1, MTS.Tr.of_opt rfl⟩
  rcases hopt .t0 .s0 hinit a .s2 rfl ⟨[], hnilT, hnilS⟩ with hdeact | ⟨t', ht0a, hRt's2⟩
  · exact hdeact .t0 [] hnilT hnilT ht0_ena
  · rw [MTS.tr_iff] at ht0a
    cases t' with
    | t1 =>
      obtain ⟨s', hs2b, _⟩ := htr .t1 .s2 hRt's2 b .t2 (MTS.Tr.of_opt rfl)
      rw [MTS.tr_iff] at hs2b
      cases s' <;> exact hs2b.elim id id
    | _ => exact ht0a.elim id id

/-- In Figure 6, `I_T ⪯ₙ T` (Section 3, line 546). -/
theorem fig6IT_isNMTSImpl_T {Action : Type v} (a b : Action) :
    IsNMTSImpl (fig6IT a b) (fig6T a b) := by
  rw [isNMTSImpl_iff, nmtsRefines_iff]
  refine ⟨Eq, (isNMTSRefinementRel_iff (fig6IT a b).toMTS (fig6T a b) Eq).mpr
    ⟨(isModalRefinementRel_iff _ _ _).mpr ⟨(fig6IT a b).toMTS_init, ?_, ?_⟩, ?_⟩⟩
  · intro _ _ _ _ _ hmust
    exact False.elim hmust
  · intro s t hst x s' hsTr
    subst hst
    have htr : (fig6IT a b).lts.Tr s x s' := (fig6IT a b).toMTS_tr _ _ _ |>.mp hsTr
    cases s <;> cases s'
    all_goals first
      | exact False.elim htr
      | (cases htr; exact ⟨.t1, MTS.Tr.of_opt rfl, rfl⟩)
      | (cases htr; exact ⟨.t2, MTS.Tr.of_opt rfl, rfl⟩)
  · intro s t hst x t' hopt _
    subst hst
    cases s <;> cases t'
    all_goals first
      | exact False.elim hopt
      | (cases hopt; exact Or.inr ⟨.t1, (fig6IT a b).toMTS_tr _ _ _ |>.mpr rfl, rfl⟩)
      | (cases hopt; exact Or.inr ⟨.t2, (fig6IT a b).toMTS_tr _ _ _ |>.mpr rfl, rfl⟩)

/-- In Figure 6, `I_T ⪯ₘ S` (Section 3, line 546). -/
theorem fig6IT_isModalImpl_S {Action : Type v} (a b : Action) :
    IsModalImpl (fig6IT a b) (fig6S a b) :=
  (modalImplSubset_iff _ _).mp (modalRefines_sound (fig6_modalRefines_TS a b))
    (fig6IT a b) (fig6IT_isNMTSImpl_T a b).isModalImpl

/-- In Figure 6, `I_T ⋠ₙ S` (Section 3, line 546). -/
theorem fig6IT_not_isNMTSImpl_S {Action : Type v} (a b : Action) :
    ¬ IsNMTSImpl (fig6IT a b) (fig6S a b) := by
  rw [isNMTSImpl_iff, nmtsRefines_iff]
  rintro ⟨R, hR⟩
  rcases (isNMTSRefinementRel_iff (fig6IT a b).toMTS (fig6S a b) R).mp hR with ⟨hmod, hopt⟩
  rw [isModalRefinementRel_iff] at hmod
  obtain ⟨hinit, _, htr⟩ := hmod
  rw [(fig6IT a b).toMTS_init] at hinit
  have hnilI : [] ∈ (fig6IT a b).toMTS.reachTraces .t0 :=
    ((fig6IT a b).mem_toMTS_reachTraces_iff .t0 []).mpr LTS.MTr.refl
  have hnilS : [] ∈ (fig6S a b).reachTraces .s0 := MTS.nil_mem_reachTraces_init _
  have ht0_ena : (fig6IT a b).toMTS.Enabled .t0 a :=
    (MTS.enabled_iff _ _ _).mpr ⟨.t1, (fig6IT a b).toMTS_tr _ _ _ |>.mpr rfl⟩
  rcases hopt .t0 .s0 hinit a .s2 rfl ⟨[], hnilI, hnilS⟩ with hdeact | ⟨t', ht0a, hRt's2⟩
  · exact hdeact .t0 [] hnilI hnilI ht0_ena
  · have htr' : (fig6IT a b).lts.Tr .t0 a t' := (fig6IT a b).toMTS_tr _ _ _ |>.mp ht0a
    cases t' with
    | t1 =>
      obtain ⟨s', hs2b, _⟩ := htr .t1 .s2 hRt's2 b .t2 ((fig6IT a b).toMTS_tr _ _ _ |>.mpr rfl)
      rw [MTS.tr_iff] at hs2b
      cases s' <;> exact hs2b.elim id id
    | _ => exact htr'

end Figure6

/-! ### Figure 7 (`fig:notransitivity`): Non-Transitivity and Unsoundness of `⪯ₙ` -/

section Figure7

/-- States of the left NMTS `U` in Figure 7 (`fig:notransitivity`). -/
inductive Fig7UState : Type
  /-- Initial state `ū`. -/
  | u0
  /-- State `u` reached via `b` or `c`, with optional `a`. -/
  | u
  /-- Terminal state `u₁` reached via `c`. -/
  | u1
  /-- Terminal state `u₂` reached via `ba` or `ca`. -/
  | u2
  deriving DecidableEq

/-- States of the middle NMTS `T` in Figure 7 (`fig:notransitivity`). -/
inductive Fig7TState : Type
  /-- Initial state `t̄`. -/
  | t0
  /-- Terminal state `t` reached via `b`. -/
  | t
  /-- State `t₁` reached via `c`, with optional `a`. -/
  | t1
  /-- Terminal state `t₂` reached via `c`. -/
  | t2
  /-- Terminal state `t₃` reached via `ca`. -/
  | t3
  deriving DecidableEq

/-- States of the right implementation LTS `S` in Figure 7 (`fig:notransitivity`). -/
inductive Fig7SState : Type
  /-- Initial state `s̄`. -/
  | s0
  /-- Terminal state `s` reached via `b` or `c`. -/
  | s
  /-- State `s₁` reached via `c`, with necessary `a`. -/
  | s1
  /-- Terminal state `s₂` reached via `ca`. -/
  | s2
  deriving DecidableEq

/-- The left NMTS `U` of Figure 7 (`fig:notransitivity`). -/
def fig7U {Action : Type v} (a b c : Action) : MTS Fig7UState Action where
  init := .u0
  optTr s x s' :=
    match s, s' with
    | .u, .u2 => x = a
    | _, _ => False
  mustTr s x s' :=
    match s, s' with
    | .u0, .u1 => x = c
    | .u0, .u => x = b ∨ x = c
    | _, _ => False
  disjoint_opt_must s _ s' := by
    cases s <;> cases s' <;> simp

/-- The middle NMTS `T` of Figure 7 (`fig:notransitivity`). -/
def fig7T {Action : Type v} (a b c : Action) : MTS Fig7TState Action where
  init := .t0
  optTr s x s' :=
    match s, s' with
    | .t1, .t3 => x = a
    | _, _ => False
  mustTr s x s' :=
    match s, s' with
    | .t0, .t => x = b
    | .t0, .t1 | .t0, .t2 => x = c
    | _, _ => False
  disjoint_opt_must s _ s' := by
    cases s <;> cases s' <;> simp

/-- The right implementation LTS `S` of Figure 7 (`fig:notransitivity`). -/
def fig7S {Action : Type v} (a b c : Action) : PointedLTS Fig7SState Action where
  init := .s0
  lts :=
    { Tr := fun p x p' ↦
        match p, p' with
        | .s0, .s => x = b ∨ x = c
        | .s0, .s1 => x = c
        | .s1, .s2 => x = a
        | _, _ => False }

private def fig7UDepth : Fig7UState → ℕ
  | .u0 => 0
  | .u | .u1 => 1
  | .u2 => 2

private theorem fig7U_mtr_length {Action : Type v} {a b c : Action} {p1 p2 : Fig7UState}
    {w : List Action} (h : (fig7U a b c).toLTS.MTr p1 w p2) :
    fig7UDepth p2 = fig7UDepth p1 + w.length := by
  induction h with
  | refl => simp
  | @stepL p x q ws r htr _ ih =>
    rw [MTS.toLTS_tr, MTS.tr_iff] at htr
    have hd : fig7UDepth q = fig7UDepth p + 1 := by
      cases p <;> cases q <;> first | rfl | exact False.elim (htr.elim id id)
    simp only [List.length_cons]
    omega

private def fig7TDepth : Fig7TState → ℕ
  | .t0 => 0
  | .t | .t1 | .t2 => 1
  | .t3 => 2

private theorem fig7T_mtr_length {Action : Type v} {a b c : Action} {p1 p2 : Fig7TState}
    {w : List Action} (h : (fig7T a b c).toLTS.MTr p1 w p2) :
    fig7TDepth p2 = fig7TDepth p1 + w.length := by
  induction h with
  | refl => simp
  | @stepL p x q ws r htr _ ih =>
    rw [MTS.toLTS_tr, MTS.tr_iff] at htr
    have hd : fig7TDepth q = fig7TDepth p + 1 := by
      cases p <;> cases q <;> first | rfl | exact False.elim (htr.elim id id)
    simp only [List.length_cons]
    omega

/-- `U` in Figure 7 is an NMTS. -/
theorem fig7U_isNMTS {Action : Type v} (a b c : Action) : (fig7U a b c).IsNMTS := by
  refine MTS.isNMTS_of_traceInvariant (fig7U a b c) fig7UDepth ?_ ?_
  · intro p p' w hw hw'
    have h1 := fig7U_mtr_length ((MTS.mem_reachTraces_iff _ _ _).mp hw)
    have h2 := fig7U_mtr_length ((MTS.mem_reachTraces_iff _ _ _).mp hw')
    omega
  · intro p p' _ hlen ⟨hm, ho⟩
    obtain ⟨q1, hmust⟩ := (MTS.mustEnabled_iff _ _ _).mp hm
    obtain ⟨q2, hopt⟩ := (MTS.optEnabled_iff _ _ _).mp ho
    cases p <;> cases q1 <;> cases p' <;> cases q2 <;>
      first | exact False.elim hmust | exact False.elim hopt | simp [fig7UDepth] at hlen

/-- `T` in Figure 7 is an NMTS. -/
theorem fig7T_isNMTS {Action : Type v} (a b c : Action) : (fig7T a b c).IsNMTS := by
  refine MTS.isNMTS_of_traceInvariant (fig7T a b c) fig7TDepth ?_ ?_
  · intro p p' w hw hw'
    have h1 := fig7T_mtr_length ((MTS.mem_reachTraces_iff _ _ _).mp hw)
    have h2 := fig7T_mtr_length ((MTS.mem_reachTraces_iff _ _ _).mp hw')
    omega
  · intro p p' _ hlen ⟨hm, ho⟩
    obtain ⟨q1, hmust⟩ := (MTS.mustEnabled_iff _ _ _).mp hm
    obtain ⟨q2, hopt⟩ := (MTS.optEnabled_iff _ _ _).mp ho
    cases p <;> cases q1 <;> cases p' <;> cases q2 <;>
      first | exact False.elim hmust | exact False.elim hopt | simp [fig7TDepth] at hlen

/-- `S` in Figure 7 is an LTS and hence an NMTS. -/
theorem fig7S_isNMTS {Action : Type v} (a b c : Action) : (fig7S a b c).toMTS.IsNMTS :=
  (fig7S a b c).toMTS_isNMTS

/-- Helper: in `fig7T a b c`, the only trace reaching `.t` is `[b]`. -/
private theorem fig7T_reachTraces_t_eq {Action : Type v} {a b c : Action} {w : List Action}
    (hw : w ∈ (fig7T a b c).reachTraces .t) : w = [b] := by
  rw [MTS.mem_reachTraces_iff] at hw
  cases hw with
  | @stepL _ x q ws _ h1 hrest =>
    rw [MTS.toLTS_tr, MTS.tr_iff] at h1
    cases q with
    | t =>
      cases h1.elim False.elim id
      cases hrest with
      | refl => rfl
      | @stepL _ _ q2 _ _ h2 _ =>
        rw [MTS.toLTS_tr, MTS.tr_iff] at h2
        cases q2 <;> exact False.elim (h2.elim id id)
    | t1 =>
      cases hrest with
      | @stepL _ _ q2 _ _ h2 hrest2 =>
        rw [MTS.toLTS_tr, MTS.tr_iff] at h2
        cases q2 with
        | t3 =>
          cases hrest2 with
          | @stepL _ _ q3 _ _ h3 _ =>
            rw [MTS.toLTS_tr, MTS.tr_iff] at h3
            cases q3 <;> exact False.elim (h3.elim id id)
        | _ => exact False.elim (h2.elim id id)
    | t2 =>
      cases hrest with
      | @stepL _ _ q2 _ _ h2 _ =>
        rw [MTS.toLTS_tr, MTS.tr_iff] at h2
        cases q2 <;> exact False.elim (h2.elim id id)
    | _ => exact False.elim (h1.elim id id)

/-- In Figure 7, `T ⪯ₙ U` (when `b ≠ c`), witnessed by the exact relation
`R_{T ⪯ₙ U} = {(t̄, ū), (t₂, u₁), (t, u), (t₁, u), (t₃, u₂)}` of the caption. -/
theorem fig7_nmtsRefines_TU {Action : Type v} (a b c : Action) (hbc : b ≠ c) :
    NMTSRefines (fig7T a b c) (fig7U a b c) := by
  let R : Fig7TState → Fig7UState → Prop := fun p q ↦
    match p, q with
    | .t0, .u0 | .t2, .u1 | .t, .u | .t1, .u | .t3, .u2 => True
    | _, _ => False
  rw [nmtsRefines_iff]
  refine ⟨R, (isNMTSRefinementRel_iff (fig7T a b c) (fig7U a b c) R).mpr
    ⟨(isModalRefinementRel_iff _ _ _).mpr ⟨trivial, ?_, ?_⟩, ?_⟩⟩
  · intro p q hpq x q' hmust
    cases p <;> cases q <;> cases q'
    all_goals try exact False.elim hpq
    all_goals try exact False.elim hmust
    · rcases hmust with rfl | rfl
      · exact ⟨.t, rfl, trivial⟩
      · exact ⟨.t1, rfl, trivial⟩
    · cases hmust
      exact ⟨.t2, rfl, trivial⟩
  · intro p q hpq x p' hpTr
    rw [MTS.tr_iff] at hpTr
    cases p <;> cases q <;> cases p'
    all_goals try exact False.elim hpq
    all_goals try exact False.elim (hpTr.elim id id)
    · cases hpTr.elim False.elim id
      exact ⟨.u, MTS.Tr.of_must (Or.inl rfl), trivial⟩
    · cases hpTr.elim False.elim id
      exact ⟨.u, MTS.Tr.of_must (Or.inr rfl), trivial⟩
    · cases hpTr.elim False.elim id
      exact ⟨.u1, MTS.Tr.of_must rfl, trivial⟩
    · cases hpTr.elim id False.elim
      exact ⟨.u2, MTS.Tr.of_opt rfl, trivial⟩
  · intro p q hpq x q' hopt _
    cases p <;> cases q <;> cases q'
    all_goals try exact False.elim hpq
    all_goals try exact False.elim hopt
    · cases hopt
      left
      intro p' w hwp hwp' hen
      have hw : w = [b] := fig7T_reachTraces_t_eq hwp
      subst hw
      rw [MTS.single_mem_reachTraces_iff, MTS.tr_iff] at hwp'
      rw [MTS.enabled_iff] at hen
      obtain ⟨p'', hp''⟩ := hen
      rw [MTS.tr_iff] at hp''
      cases p' with
      | t => cases p'' <;> exact hp''.elim id id
      | t1 => exact hbc (hwp'.elim False.elim id)
      | t2 => exact hbc (hwp'.elim False.elim id)
      | _ => exact hwp'.elim id id
    · cases hopt
      exact Or.inr ⟨.t3, MTS.Tr.of_opt rfl, trivial⟩

/-- In Figure 7, `S ⪯ₙ T`, witnessed by the exact relation
`R_{S ⪯ₙ T} = {(s̄, t̄), (s, t), (s, t₂), (s₁, t₁), (s₂, t₃)}` of the caption. -/
theorem fig7_nmtsRefines_ST {Action : Type v} (a b c : Action) :
    IsNMTSImpl (fig7S a b c) (fig7T a b c) := by
  let R : Fig7SState → Fig7TState → Prop := fun p q ↦
    match p, q with
    | .s0, .t0 | .s, .t | .s, .t2 | .s1, .t1 | .s2, .t3 => True
    | _, _ => False
  rw [isNMTSImpl_iff, nmtsRefines_iff]
  refine ⟨R, (isNMTSRefinementRel_iff (fig7S a b c).toMTS (fig7T a b c) R).mpr
    ⟨(isModalRefinementRel_iff _ _ _).mpr ⟨(fig7S a b c).toMTS_init.symm ▸ trivial, ?_, ?_⟩, ?_⟩⟩
  · intro p q hpq x q' hmust
    cases p <;> cases q <;> cases q'
    all_goals try exact False.elim hpq
    all_goals try exact False.elim hmust
    · cases hmust
      exact ⟨.s, (fig7S a b c).toMTS_mustTr _ _ _ |>.mpr (Or.inl rfl), trivial⟩
    · cases hmust
      exact ⟨.s1, (fig7S a b c).toMTS_mustTr _ _ _ |>.mpr rfl, trivial⟩
    · cases hmust
      exact ⟨.s, (fig7S a b c).toMTS_mustTr _ _ _ |>.mpr (Or.inr rfl), trivial⟩
  · intro p q hpq x p' hpTr
    have htr : (fig7S a b c).lts.Tr p x p' := (fig7S a b c).toMTS_tr _ _ _ |>.mp hpTr
    cases p <;> cases q <;> cases p'
    all_goals try exact False.elim hpq
    all_goals try exact False.elim htr
    · rcases htr with rfl | rfl
      · exact ⟨.t, MTS.Tr.of_must rfl, trivial⟩
      · exact ⟨.t2, MTS.Tr.of_must rfl, trivial⟩
    · cases htr
      exact ⟨.t1, MTS.Tr.of_must rfl, trivial⟩
    · cases htr
      exact ⟨.t3, MTS.Tr.of_opt rfl, trivial⟩
  · intro p q hpq x q' hopt _
    cases p <;> cases q <;> cases q'
    all_goals try exact False.elim hpq
    all_goals try exact False.elim hopt
    · cases hopt
      exact Or.inr ⟨.s2, (fig7S a b c).toMTS_tr _ _ _ |>.mpr rfl, trivial⟩

/-- In Figure 7, `S ⋠ₙ U` (when `b ≠ c`). -/
theorem fig7_not_nmtsRefines_SU {Action : Type v} (a b c : Action) (hbc : b ≠ c) :
    ¬ IsNMTSImpl (fig7S a b c) (fig7U a b c) := by
  rw [isNMTSImpl_iff, nmtsRefines_iff]
  rintro ⟨R, hR⟩
  rcases (isNMTSRefinementRel_iff (fig7S a b c).toMTS (fig7U a b c) R).mp hR with ⟨hmod, hopt⟩
  rw [isModalRefinementRel_iff] at hmod
  obtain ⟨hinit, hmust, _⟩ := hmod
  rw [(fig7S a b c).toMTS_init] at hinit
  obtain ⟨p, hpMust, hRpu⟩ := hmust .s0 .u0 hinit b .u (Or.inl rfl)
  have htr : (fig7S a b c).lts.Tr .s0 b p := (fig7S a b c).toMTS_mustTr _ _ _ |>.mp hpMust
  cases p with
  | s =>
    have hc_s : [c] ∈ (fig7S a b c).toMTS.reachTraces .s :=
      ((fig7S a b c).mem_toMTS_reachTraces_iff .s [c]).mpr (LTS.MTr.single _ (Or.inr rfl))
    have hc_s1 : [c] ∈ (fig7S a b c).toMTS.reachTraces .s1 :=
      ((fig7S a b c).mem_toMTS_reachTraces_iff .s1 [c]).mpr (LTS.MTr.single _ rfl)
    have hc_u : [c] ∈ (fig7U a b c).reachTraces .u :=
      MTS.single_mem_reachTraces (MTS.Tr.of_must (Or.inr rfl))
    have hs1_ena : (fig7S a b c).toMTS.Enabled .s1 a :=
      (MTS.enabled_iff _ _ _).mpr ⟨.s2, (fig7S a b c).toMTS_tr _ _ _ |>.mpr rfl⟩
    rcases hopt .s .u hRpu a .u2 rfl ⟨[c], hc_s, hc_u⟩ with hdeact | ⟨p', hsa, _⟩
    · exact hdeact .s1 [c] hc_s hc_s1 hs1_ena
    · have hsa' : (fig7S a b c).lts.Tr .s a p' := (fig7S a b c).toMTS_tr _ _ _ |>.mp hsa
      cases p' <;> exact hsa'
  | s1 => exact hbc htr
  | _ => exact htr

/-- In Figure 7, `Impl_n(T) ⊈ Impl_n(U)` even though `T ⪯ₙ U` (when `b ≠ c`), witnessed by `S`. -/
theorem fig7_not_nmtsImplSubset_TU {Action : Type v} (a b c : Action) (hbc : b ≠ c) :
    ¬ NMTSImplSubset.{0, 0, 0, v} (fig7T a b c) (fig7U a b c) := by
  rw [nmtsImplSubset_iff]
  intro hsub
  exact fig7_not_nmtsRefines_SU a b c hbc (hsub (fig7S a b c) (fig7_nmtsRefines_ST a b c))

/-- NMTS refinement `⪯ₙ` is not transitive (Section 1 contribution 5 and Figure 7 of
`arXiv:2310.08412`). -/
theorem nmtsRefines_not_transitive :
    ∃ (U : NMTS Fig7UState (Fin 3)) (T : NMTS Fig7TState (Fin 3)) (S : NMTS Fig7SState (Fin 3)),
      NMTSRefines S.toMTS T.toMTS ∧ NMTSRefines T.toMTS U.toMTS ∧
        ¬ NMTSRefines S.toMTS U.toMTS := by
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  refine ⟨⟨fig7U 0 1 2, fig7U_isNMTS 0 1 2⟩, ⟨fig7T 0 1 2, fig7T_isNMTS 0 1 2⟩,
    (fig7S 0 1 2).toNMTS, ?_, fig7_nmtsRefines_TU 0 1 2 h12, ?_⟩
  · simpa only [PointedLTS.toNMTS_toMTS] using (isNMTSImpl_iff _ _).mp (fig7_nmtsRefines_ST 0 1 2)
  · simpa only [PointedLTS.toNMTS_toMTS] using
      (mt (isNMTSImpl_iff _ _).mpr) (fig7_not_nmtsRefines_SU 0 1 2 h12)

/-- NMTS refinement `⪯ₙ` is not sound with respect to `Impl_n` (Section 3, line 551 and Figure 7
of `arXiv:2310.08412`): there exist NMTSs `T` and `U` with `T ⪯ₙ U` yet
`Impl_n(T) ⊈ Impl_n(U)`. -/
theorem nmtsRefines_not_sound :
    ∃ (T : NMTS Fig7TState (Fin 3)) (U : NMTS Fig7UState (Fin 3)),
      NMTSRefines T.toMTS U.toMTS ∧ ¬ NMTSImplSubset.{0, 0, 0, 0} T.toMTS U.toMTS := by
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  exact ⟨⟨fig7T 0 1 2, fig7T_isNMTS 0 1 2⟩, ⟨fig7U 0 1 2, fig7U_isNMTS 0 1 2⟩,
    fig7_nmtsRefines_TU 0 1 2 h12, fig7_not_nmtsImplSubset_TU 0 1 2 h12⟩

end Figure7

/-! ### Section 4 & Figure 8 (`fig:cointoss`): Coin Toss Game and Non-Reducible Non-Determinism -/

section Figure8CoinToss

/-- States of the coin toss NMTS `C` and infinite-play / biased LTSs in Figure 8
(`fig:cointoss`). -/
inductive CoinState : Type
  /-- Initial state `gō`. -/
  | go
  /-- Heads outcome state `head`. -/
  | head
  /-- Tails outcome state `tail`. -/
  | tail
  deriving DecidableEq

/-- States of the single-play LTS implementation in Figure 8 (`fig:cointoss`, right). -/
inductive CoinOnePlayState : Type
  /-- Initial state `gō`. -/
  | go
  /-- Heads outcome state `head`. -/
  | head
  /-- Tails outcome state `tail`. -/
  | tail
  /-- Terminal state `game over`. -/
  | gameover
  deriving DecidableEq

/-- The coin toss game NMTS `C` (Figure 8, left): `gō —toss→_∘ head, tail`,
`head —win→_□ gō`, `tail —lose→_□ gō`. -/
def coinTossNMTS {Action : Type v} (toss win lose : Action) : MTS CoinState Action where
  init := .go
  optTr s x s' :=
    match s, s' with
    | .go, .head | .go, .tail => x = toss
    | _, _ => False
  mustTr s x s' :=
    match s, s' with
    | .head, .go => x = win
    | .tail, .go => x = lose
    | _, _ => False
  disjoint_opt_must s _ s' := by
    cases s <;> cases s' <;> simp

/-- The infinite-play implementation LTS `I_∞` of Figure 8 (center). -/
def coinTossInfImpl {Action : Type v} (toss win lose : Action) : PointedLTS CoinState Action where
  init := .go
  lts :=
    { Tr := fun s x s' ↦
        match s, s' with
        | .go, .head | .go, .tail => x = toss
        | .head, .go => x = win
        | .tail, .go => x = lose
        | _, _ => False }

/-- The single-play implementation LTS `I_1` of Figure 8 (right). -/
def coinTossOnePlayImpl {Action : Type v} (toss win lose : Action) :
    PointedLTS CoinOnePlayState Action where
  init := .go
  lts :=
    { Tr := fun s x s' ↦
        match s, s' with
        | .go, .head | .go, .tail => x = toss
        | .head, .gameover => x = win
        | .tail, .gameover => x = lose
        | _, _ => False }

/-- The zero-play implementation LTS `I_0` disabling `toss` (Section 4, line 690). -/
def coinTossZeroPlayImpl {Action : Type v} : PointedLTS PUnit Action where
  init := .unit
  lts := { Tr := fun _ _ _ ↦ False }

/-- An invalid biased implementation LTS forcing the coin to only return heads
(Section 4, lines 691 and 697). -/
def coinTossHeadOnlyImpl {Action : Type v} (toss win : Action) : PointedLTS CoinState Action where
  init := .go
  lts :=
    { Tr := fun s x s' ↦
        match s, s' with
        | .go, .head => x = toss
        | .head, .go => x = win
        | _, _ => False }

/-- An invalid biased implementation LTS forcing the coin to only return tails
(Section 4, lines 691 and 697). -/
def coinTossTailOnlyImpl {Action : Type v} (toss lose : Action) : PointedLTS CoinState Action where
  init := .go
  lts :=
    { Tr := fun s x s' ↦
        match s, s' with
        | .go, .tail => x = toss
        | .tail, .go => x = lose
        | _, _ => False }

private def coinParity : CoinState → ℕ
  | .go => 0
  | .head | .tail => 1

private theorem coinToss_mtr_parity {Action : Type v} {toss win lose : Action}
    {p1 p2 : CoinState} {w : List Action} (h : (coinTossNMTS toss win lose).toLTS.MTr p1 w p2) :
    coinParity p2 % 2 = (coinParity p1 + w.length) % 2 := by
  induction h with
  | refl => simp
  | @stepL p x q ws r htr _ ih =>
    rw [MTS.toLTS_tr, MTS.tr_iff] at htr
    have hp : (coinParity q + 1) % 2 = coinParity p % 2 := by
      cases p <;> cases q <;> first | rfl | exact False.elim (htr.elim id id)
    simp only [List.length_cons]
    omega

/-- The coin toss system of Figure 8 is an NMTS. -/
theorem coinTossNMTS_isNMTS {Action : Type v} (toss win lose : Action) :
    (coinTossNMTS toss win lose).IsNMTS := by
  refine MTS.isNMTS_of_traceInvariant (coinTossNMTS toss win lose) (fun q ↦ coinParity q % 2) ?_ ?_
  · intro p p' w hw hw'
    have h1 := coinToss_mtr_parity ((MTS.mem_reachTraces_iff _ _ _).mp hw)
    have h2 := coinToss_mtr_parity ((MTS.mem_reachTraces_iff _ _ _).mp hw')
    omega
  · intro p p' _ hpar ⟨hm, ho⟩
    obtain ⟨q1, hmust⟩ := (MTS.mustEnabled_iff _ _ _).mp hm
    obtain ⟨q2, hopt⟩ := (MTS.optEnabled_iff _ _ _).mp ho
    cases p <;> cases q1 <;> cases p' <;> cases q2 <;>
      first | exact False.elim hmust | exact False.elim hopt | simp [coinParity] at hpar

/-- The infinite-play LTS `I_∞` is a valid NMTS implementation of the coin toss NMTS
(Figure 8, center). -/
theorem coinTossInfImpl_isNMTSImpl {Action : Type v} (toss win lose : Action) :
    IsNMTSImpl (coinTossInfImpl toss win lose) (coinTossNMTS toss win lose) := by
  rw [isNMTSImpl_iff, nmtsRefines_iff]
  refine ⟨Eq, (isNMTSRefinementRel_iff _ _ Eq).mpr
    ⟨(isModalRefinementRel_iff _ _ _).mpr ⟨(coinTossInfImpl toss win lose).toMTS_init, ?_, ?_⟩,
      ?_⟩⟩
  · intro s t hst x t' hmust
    subst hst
    cases s <;> cases t'
    all_goals first
      | exact False.elim hmust
      | (cases hmust; exact ⟨.go, (coinTossInfImpl toss win lose).toMTS_mustTr _ _ _ |>.mpr rfl,
          rfl⟩)
  · intro s t hst x s' hsTr
    subst hst
    have htr : (coinTossInfImpl toss win lose).lts.Tr s x s' :=
      (coinTossInfImpl toss win lose).toMTS_tr _ _ _ |>.mp hsTr
    cases s <;> cases s'
    all_goals first
      | exact False.elim htr
      | (cases htr; exact ⟨.head, MTS.Tr.of_opt rfl, rfl⟩)
      | (cases htr; exact ⟨.tail, MTS.Tr.of_opt rfl, rfl⟩)
      | (cases htr; exact ⟨.go, MTS.Tr.of_must rfl, rfl⟩)
  · intro s t hst x t' hopt _
    subst hst
    cases s <;> cases t'
    all_goals first
      | exact False.elim hopt
      | (cases hopt; exact Or.inr ⟨.head, (coinTossInfImpl toss win lose).toMTS_tr _ _ _ |>.mpr rfl,
          rfl⟩)
      | (cases hopt; exact Or.inr ⟨.tail, (coinTossInfImpl toss win lose).toMTS_tr _ _ _ |>.mpr rfl,
          rfl⟩)

private def onePlayDepth : CoinOnePlayState → ℕ
  | .go => 0
  | .head | .tail => 1
  | .gameover => 2

private theorem onePlay_mtr_length {Action : Type v} {toss win lose : Action}
    {p1 p2 : CoinOnePlayState} {w : List Action}
    (h : (coinTossOnePlayImpl toss win lose).lts.MTr p1 w p2) :
    onePlayDepth p2 = onePlayDepth p1 + w.length := by
  induction h with
  | refl => simp
  | @stepL p x q ws r htr _ ih =>
    have hd : onePlayDepth q = onePlayDepth p + 1 := by
      cases p <;> cases q <;> first | rfl | exact False.elim htr
    simp only [List.length_cons]
    omega

/-- The single-play LTS `I_1` is a valid NMTS implementation of the coin toss NMTS
(Figure 8, right). -/
theorem coinTossOnePlayImpl_isNMTSImpl {Action : Type v} (toss win lose : Action) :
    IsNMTSImpl (coinTossOnePlayImpl toss win lose) (coinTossNMTS toss win lose) := by
  let R : CoinOnePlayState → CoinState → Prop := fun p q ↦
    match p, q with
    | .go, .go | .head, .head | .tail, .tail | .gameover, .go => True
    | _, _ => False
  have hgo_no_toss : ∀ p' w,
      w ∈ (coinTossOnePlayImpl toss win lose).toMTS.reachTraces .gameover →
      w ∈ (coinTossOnePlayImpl toss win lose).toMTS.reachTraces p' →
      ¬ (coinTossOnePlayImpl toss win lose).toMTS.Enabled p' toss := by
    intro p' w hwg hwp' hen
    rw [(coinTossOnePlayImpl toss win lose).mem_toMTS_reachTraces_iff] at hwg hwp'
    have h1 := onePlay_mtr_length hwg
    have h2 := onePlay_mtr_length hwp'
    have hdep : onePlayDepth p' = 2 := by
      change 2 = 0 + w.length at h1
      change onePlayDepth p' = 0 + w.length at h2
      omega
    rw [MTS.enabled_iff] at hen
    obtain ⟨p'', hp''⟩ := hen
    have htr : (coinTossOnePlayImpl toss win lose).lts.Tr p' toss p'' :=
      (coinTossOnePlayImpl toss win lose).toMTS_tr _ _ _ |>.mp hp''
    cases p' with
    | gameover => cases p'' <;> exact htr
    | _ => simp [onePlayDepth] at hdep
  rw [isNMTSImpl_iff, nmtsRefines_iff]
  refine ⟨R, (isNMTSRefinementRel_iff _ _ R).mpr
    ⟨(isModalRefinementRel_iff _ _ _).mpr
      ⟨(coinTossOnePlayImpl toss win lose).toMTS_init.symm ▸ trivial, ?_, ?_⟩, ?_⟩⟩
  · intro p q hpq x q' hmust
    cases p <;> cases q <;> cases q'
    all_goals try exact False.elim hpq
    all_goals try exact False.elim hmust
    · cases hmust
      exact ⟨.gameover, (coinTossOnePlayImpl toss win lose).toMTS_mustTr _ _ _ |>.mpr rfl, trivial⟩
    · cases hmust
      exact ⟨.gameover, (coinTossOnePlayImpl toss win lose).toMTS_mustTr _ _ _ |>.mpr rfl, trivial⟩
  · intro p q hpq x p' hpTr
    have htr : (coinTossOnePlayImpl toss win lose).lts.Tr p x p' :=
      (coinTossOnePlayImpl toss win lose).toMTS_tr _ _ _ |>.mp hpTr
    cases p <;> cases q <;> cases p'
    all_goals try exact False.elim hpq
    all_goals try exact False.elim htr
    · cases htr; exact ⟨.head, MTS.Tr.of_opt rfl, trivial⟩
    · cases htr; exact ⟨.tail, MTS.Tr.of_opt rfl, trivial⟩
    · cases htr; exact ⟨.go, MTS.Tr.of_must rfl, trivial⟩
    · cases htr; exact ⟨.go, MTS.Tr.of_must rfl, trivial⟩
  · intro p q hpq x q' hopt _
    cases p <;> cases q <;> cases q'
    all_goals try exact False.elim hpq
    all_goals try exact False.elim hopt
    · cases hopt
      exact Or.inr ⟨.head, (coinTossOnePlayImpl toss win lose).toMTS_tr _ _ _ |>.mpr rfl, trivial⟩
    · cases hopt
      exact Or.inr ⟨.tail, (coinTossOnePlayImpl toss win lose).toMTS_tr _ _ _ |>.mpr rfl, trivial⟩
    · cases hopt
      exact Or.inl hgo_no_toss
    · cases hopt
      exact Or.inl hgo_no_toss

/-- The zero-play LTS `I_0` (disabling `toss` completely) is a valid NMTS implementation of the
coin toss NMTS (Section 4, line 690). -/
theorem coinTossZeroPlayImpl_isNMTSImpl {Action : Type v} (toss win lose : Action) :
    IsNMTSImpl (coinTossZeroPlayImpl (Action := Action)) (coinTossNMTS toss win lose) := by
  let R : PUnit → CoinState → Prop := fun _ q ↦ q = .go
  rw [isNMTSImpl_iff, nmtsRefines_iff]
  refine ⟨R, (isNMTSRefinementRel_iff _ _ R).mpr
    ⟨(isModalRefinementRel_iff _ _ _).mpr ⟨rfl, ?_, ?_⟩, ?_⟩⟩
  · intro _ q hq _ q' hmust
    subst hq
    cases q' <;> exact False.elim hmust
  · intro p _ _ x p' hpTr
    exact False.elim ((coinTossZeroPlayImpl.toMTS_tr p x p').mp hpTr)
  · intro _ _ _ x _ _ _
    left
    intro p' _ _ _ hen
    rw [MTS.enabled_iff] at hen
    obtain ⟨p'', hp''⟩ := hen
    exact (coinTossZeroPlayImpl.toMTS_tr p' x p'').mp hp''

/-- The head-only biased LTS is accepted by modal refinement `⪯ₘ` (Section 4, line 691). -/
theorem coinTossHeadOnlyImpl_isModalImpl {Action : Type v} (toss win lose : Action) :
    IsModalImpl (coinTossHeadOnlyImpl toss win) (coinTossNMTS toss win lose) := by
  let R : CoinState → CoinState → Prop := fun p q ↦
    match p, q with
    | .go, .go | .head, .head => True
    | _, _ => False
  rw [isModalImpl_iff, modalRefines_iff]
  refine ⟨R, (isModalRefinementRel_iff _ _ _).mpr
    ⟨(coinTossHeadOnlyImpl toss win).toMTS_init.symm ▸ trivial, ?_, ?_⟩⟩
  · intro p q hpq x q' hmust
    cases p <;> cases q <;> cases q'
    all_goals try exact False.elim hpq
    all_goals try exact False.elim hmust
    · cases hmust
      exact ⟨.go, (coinTossHeadOnlyImpl toss win).toMTS_mustTr _ _ _ |>.mpr rfl, trivial⟩
  · intro p q hpq x p' hpTr
    have htr : (coinTossHeadOnlyImpl toss win).lts.Tr p x p' :=
      (coinTossHeadOnlyImpl toss win).toMTS_tr _ _ _ |>.mp hpTr
    cases p <;> cases q <;> cases p'
    all_goals try exact False.elim hpq
    all_goals try exact False.elim htr
    · cases htr; exact ⟨.head, MTS.Tr.of_opt rfl, trivial⟩
    · cases htr; exact ⟨.go, MTS.Tr.of_must rfl, trivial⟩

/-- The tail-only biased LTS is accepted by modal refinement `⪯ₘ` (Section 4, line 691). -/
theorem coinTossTailOnlyImpl_isModalImpl {Action : Type v} (toss win lose : Action) :
    IsModalImpl (coinTossTailOnlyImpl toss lose) (coinTossNMTS toss win lose) := by
  let R : CoinState → CoinState → Prop := fun p q ↦
    match p, q with
    | .go, .go | .tail, .tail => True
    | _, _ => False
  rw [isModalImpl_iff, modalRefines_iff]
  refine ⟨R, (isModalRefinementRel_iff _ _ _).mpr
    ⟨(coinTossTailOnlyImpl toss lose).toMTS_init.symm ▸ trivial, ?_, ?_⟩⟩
  · intro p q hpq x q' hmust
    cases p <;> cases q <;> cases q'
    all_goals try exact False.elim hpq
    all_goals try exact False.elim hmust
    · cases hmust
      exact ⟨.go, (coinTossTailOnlyImpl toss lose).toMTS_mustTr _ _ _ |>.mpr rfl, trivial⟩
  · intro p q hpq x p' hpTr
    have htr : (coinTossTailOnlyImpl toss lose).lts.Tr p x p' :=
      (coinTossTailOnlyImpl toss lose).toMTS_tr _ _ _ |>.mp hpTr
    cases p <;> cases q <;> cases p'
    all_goals try exact False.elim hpq
    all_goals try exact False.elim htr
    · cases htr; exact ⟨.tail, MTS.Tr.of_opt rfl, trivial⟩
    · cases htr; exact ⟨.go, MTS.Tr.of_must rfl, trivial⟩

/-- General non-reducible non-determinism for the coin toss game (Section 4 of `arXiv:2310.08412`):
in any NMTS implementation `J ∈ Impl_n(C)`, every reachable state `q` that enables `toss` must
have both a `toss`-successor enabling `win` and a `toss`-successor enabling `lose`. -/
theorem coinToss_nonReducibleNondeterminism {Action : Type v} {StateJ : Type w}
    {toss win lose : Action} (htw : toss ≠ win) (htl : toss ≠ lose)
    {J : PointedLTS StateJ Action} (hJ : IsNMTSImpl J (coinTossNMTS toss win lose))
    {q : StateJ} {w : List Action} (hreach : J.lts.MTr J.init w q)
    (htoss : J.toMTS.Enabled q toss) :
    (∃ qh qh', J.lts.Tr q toss qh ∧ J.lts.Tr qh win qh') ∧
      (∃ qt qt', J.lts.Tr q toss qt ∧ J.lts.Tr qt lose qt') := by
  rw [isNMTSImpl_iff, nmtsRefines_iff] at hJ
  obtain ⟨R, hR⟩ := hJ
  have hmod := hR.isModalRefinementRel
  have hnr := nonReducibleNondeterminism_of_nmtsRefines hR
  rw [satisfiesNonReducibleNondeterminism_iff] at hnr
  rw [isModalRefinementRel_iff] at hmod
  obtain ⟨_, hmust, htr⟩ := hmod
  have hwJ : w ∈ J.toMTS.reachTraces q := (J.mem_toMTS_reachTraces_iff q w).mpr hreach
  obtain ⟨c, hwc, hRqc⟩ := hR.isModalRefinementRel.reachTraces_exists hwJ
  rw [MTS.enabled_iff] at htoss
  obtain ⟨q0, hq0⟩ := htoss
  obtain ⟨c', hcTr, _⟩ := htr q c hRqc toss q0 hq0
  rw [MTS.tr_iff] at hcTr
  have hc_go : c = .go := by
    cases c with
    | go => rfl
    | head =>
      cases c' with
      | go => exact False.elim (htw (hcTr.elim False.elim id))
      | _ => exact False.elim (hcTr.elim id id)
    | tail =>
      cases c' with
      | go => exact False.elim (htl (hcTr.elim False.elim id))
      | _ => exact False.elim (hcTr.elim id id)
  subst hc_go
  have henq : J.toMTS.Enabled q toss := (MTS.enabled_iff _ _ _).mpr ⟨q0, hq0⟩
  obtain ⟨qh, hqqh, hRqh⟩ := hnr q .go hRqc w hwJ hwc q w hwJ hwJ toss henq .head rfl
  obtain ⟨qh', hqh', _⟩ := hmust qh .head hRqh win .go rfl
  obtain ⟨qt, hqqt, hRqt⟩ := hnr q .go hRqc w hwJ hwc q w hwJ hwJ toss henq .tail rfl
  obtain ⟨qt', hqt', _⟩ := hmust qt .tail hRqt lose .go rfl
  exact ⟨⟨qh, qh', (J.toMTS_tr _ _ _).mp hqqh, (J.toMTS_mustTr _ _ _).mp hqh'⟩,
    ⟨qt, qt', (J.toMTS_tr _ _ _).mp hqqt, (J.toMTS_mustTr _ _ _).mp hqt'⟩⟩

/-- The head-only biased LTS is rejected by NMTS refinement `⪯ₙ` (Section 4, line 697). -/
theorem coinTossHeadOnlyImpl_not_isNMTSImpl {Action : Type v} {toss win lose : Action}
    (hwl : win ≠ lose) :
    ¬ IsNMTSImpl (coinTossHeadOnlyImpl toss win) (coinTossNMTS toss win lose) := by
  rw [isNMTSImpl_iff, nmtsRefines_iff]
  rintro ⟨R, hR⟩
  have hmod := hR.isModalRefinementRel
  have hnr := nonReducibleNondeterminism_of_nmtsRefines hR
  rw [satisfiesNonReducibleNondeterminism_iff] at hnr
  rw [isModalRefinementRel_iff] at hmod
  obtain ⟨hinit, hmust, _⟩ := hmod
  rw [(coinTossHeadOnlyImpl toss win).toMTS_init] at hinit
  have hnilI : [] ∈ (coinTossHeadOnlyImpl toss win).toMTS.reachTraces .go :=
    ((coinTossHeadOnlyImpl toss win).mem_toMTS_reachTraces_iff .go []).mpr LTS.MTr.refl
  have hnilC : [] ∈ (coinTossNMTS toss win lose).reachTraces .go :=
    MTS.nil_mem_reachTraces_init _
  have hentoss : (coinTossHeadOnlyImpl toss win).toMTS.Enabled .go toss :=
    (MTS.enabled_iff _ _ _).mpr ⟨.head, (coinTossHeadOnlyImpl toss win).toMTS_tr _ _ _ |>.mpr rfl⟩
  obtain ⟨qt, hqt, hRqt⟩ := hnr .go .go hinit [] hnilI hnilC .go [] hnilI hnilI toss hentoss
    .tail rfl
  have hqt' : (coinTossHeadOnlyImpl toss win).lts.Tr .go toss qt :=
    (coinTossHeadOnlyImpl toss win).toMTS_tr _ _ _ |>.mp hqt
  cases qt with
  | head =>
    obtain ⟨q', hq', _⟩ := hmust .head .tail hRqt lose .go rfl
    have hq'' : (coinTossHeadOnlyImpl toss win).lts.Tr .head lose q' :=
      (coinTossHeadOnlyImpl toss win).toMTS_mustTr _ _ _ |>.mp hq'
    cases q' with
    | go => exact hwl hq''.symm
    | _ => exact hq''
  | _ => exact hqt'

/-- The tail-only biased LTS is rejected by NMTS refinement `⪯ₙ` (Section 4, line 697). -/
theorem coinTossTailOnlyImpl_not_isNMTSImpl {Action : Type v} {toss win lose : Action}
    (hwl : win ≠ lose) :
    ¬ IsNMTSImpl (coinTossTailOnlyImpl toss lose) (coinTossNMTS toss win lose) := by
  rw [isNMTSImpl_iff, nmtsRefines_iff]
  rintro ⟨R, hR⟩
  have hmod := hR.isModalRefinementRel
  have hnr := nonReducibleNondeterminism_of_nmtsRefines hR
  rw [satisfiesNonReducibleNondeterminism_iff] at hnr
  rw [isModalRefinementRel_iff] at hmod
  obtain ⟨hinit, hmust, _⟩ := hmod
  rw [(coinTossTailOnlyImpl toss lose).toMTS_init] at hinit
  have hnilI : [] ∈ (coinTossTailOnlyImpl toss lose).toMTS.reachTraces .go :=
    ((coinTossTailOnlyImpl toss lose).mem_toMTS_reachTraces_iff .go []).mpr LTS.MTr.refl
  have hnilC : [] ∈ (coinTossNMTS toss win lose).reachTraces .go :=
    MTS.nil_mem_reachTraces_init _
  have hentoss : (coinTossTailOnlyImpl toss lose).toMTS.Enabled .go toss :=
    (MTS.enabled_iff _ _ _).mpr ⟨.tail, (coinTossTailOnlyImpl toss lose).toMTS_tr _ _ _ |>.mpr rfl⟩
  obtain ⟨qh, hqh, hRqh⟩ := hnr .go .go hinit [] hnilI hnilC .go [] hnilI hnilI toss hentoss
    .head rfl
  have hqh' : (coinTossTailOnlyImpl toss lose).lts.Tr .go toss qh :=
    (coinTossTailOnlyImpl toss lose).toMTS_tr _ _ _ |>.mp hqh
  cases qh with
  | tail =>
    obtain ⟨q', hq', _⟩ := hmust .tail .head hRqh win .go rfl
    have hq'' : (coinTossTailOnlyImpl toss lose).lts.Tr .tail win q' :=
      (coinTossTailOnlyImpl toss lose).toMTS_mustTr _ _ _ |>.mp hq'
    cases q' with
    | go => exact hwl hq''
    | _ => exact hq''
  | _ => exact hqh'

end Figure8CoinToss

/-! ### Section 5: NMTS Strictly Generalizes CMTS & Joint Non-Vacuity -/

section CMTSAndNonVacuity

/-- States of the 4-state witness separating NMTS from CMTS (Section 5, line 742). -/
inductive CMTSWitnessState : Type
  /-- Initial state. -/
  | q0
  /-- Branch reached via `b`, with necessary `a`. -/
  | q1
  /-- Branch reached via `c`, with optional `a`. -/
  | q2
  /-- Terminal state. -/
  | q3
  deriving DecidableEq

/-- An NMTS that is not a CMTS when `b ≠ c`: action `a` is necessary after `b` and optional
after `c`. -/
def nmtsNotCMTS {Action : Type v} (a b c : Action) : MTS CMTSWitnessState Action where
  init := .q0
  optTr s x s' :=
    match s, s' with
    | .q2, .q3 => x = a
    | _, _ => False
  mustTr s x s' :=
    match s, s' with
    | .q0, .q1 => x = b
    | .q0, .q2 => x = c
    | .q1, .q3 => x = a
    | _, _ => False
  disjoint_opt_must s _ s' := by
    cases s <;> cases s' <;> simp

/-- NMTS strictly includes CMTS (Section 5, lines 740–742 of `arXiv:2310.08412`): every CMTS
is an NMTS (`MTS.IsCMTS.isNMTS`), and there exists an NMTS that is not a CMTS. -/
theorem cmts_strict_subset_nmts {Action : Type v} (a b c : Action) (hbc : b ≠ c) :
    (nmtsNotCMTS a b c).IsNMTS ∧ ¬ (nmtsNotCMTS a b c).IsCMTS := by
  constructor
  · rw [MTS.isNMTS_iff]
    intro p p' w hw hw' x ⟨hm, ho⟩
    rw [MTS.mustEnabled_iff] at hm
    rw [MTS.optEnabled_iff] at ho
    obtain ⟨u1, hmust⟩ := hm
    obtain ⟨u2, hopt⟩ := ho
    cases p' with
    | q2 =>
      rw [MTS.mem_reachTraces_iff] at hw hw'
      have hwc : w = [c] := by
        cases hw' with
        | @stepL _ y r ws _ h1 hrest =>
          rw [MTS.toLTS_tr, MTS.tr_iff] at h1
          cases r with
          | q1 =>
            cases hrest with
            | @stepL _ _ r2 _ _ h2 hrest2 =>
              rw [MTS.toLTS_tr, MTS.tr_iff] at h2
              cases r2 with
              | q3 =>
                cases hrest2 with
                | @stepL _ _ r3 _ _ h3 _ =>
                  rw [MTS.toLTS_tr, MTS.tr_iff] at h3
                  cases r3 <;> exact False.elim (h3.elim id id)
              | _ => exact False.elim (h2.elim id id)
          | q2 =>
            cases h1.elim False.elim id
            cases hrest with
            | refl => rfl
            | @stepL _ _ r2 _ _ h2 hrest2 =>
              rw [MTS.toLTS_tr, MTS.tr_iff] at h2
              cases r2 with
              | q3 =>
                cases hrest2 with
                | @stepL _ _ r3 _ _ h3 _ =>
                  rw [MTS.toLTS_tr, MTS.tr_iff] at h3
                  cases r3 <;> exact False.elim (h3.elim id id)
              | _ => exact False.elim (h2.elim id id)
          | _ => exact False.elim (h1.elim id id)
      subst hwc
      have hp1 : (nmtsNotCMTS a b c).Tr .q0 c p :=
        (MTS.single_mem_reachTraces_iff _ c p).mp ((MTS.mem_reachTraces_iff _ _ _).mpr hw)
      rw [MTS.tr_iff] at hp1
      cases p with
      | q1 => exact hbc (hp1.elim False.elim id).symm
      | q2 => cases u1 <;> exact hmust
      | _ => exact hp1.elim id id
    | _ => cases u2 <;> exact hopt
  · rw [MTS.isCMTS_iff]
    intro hcmts
    exact hcmts .q1 .q2 a
      ⟨(MTS.mustEnabled_iff _ _ _).mpr ⟨.q3, rfl⟩, (MTS.optEnabled_iff _ _ _).mpr ⟨.q3, rfl⟩⟩

/-- Joint non-vacuity witness on non-degenerate multi-state non-deterministic systems:
the coin toss NMTS and its single-play implementation simultaneously inhabit `NMTS`,
`IsNMTSRefinementRel`, `IsModalRefinementRel`, `SatisfiesNonReducibleNondeterminism`, and
`PointedLTS.StronglyBisimilar` (reflexively on a 4-state non-deterministic LTS). -/
theorem nonVacuity_nmts_refinement :
    ∃ (C : NMTS CoinState (Fin 3)) (I : PointedLTS CoinOnePlayState (Fin 3))
      (R : CoinOnePlayState → CoinState → Prop),
      IsNMTSRefinementRel I.toMTS C.toMTS R ∧
      IsModalRefinementRel I.toMTS C.toMTS R ∧
      SatisfiesNonReducibleNondeterminism I.toMTS C.toMTS R ∧
      I.StronglyBisimilar I := by
  let C : NMTS CoinState (Fin 3) := ⟨coinTossNMTS 0 1 2, coinTossNMTS_isNMTS 0 1 2⟩
  let I : PointedLTS CoinOnePlayState (Fin 3) := coinTossOnePlayImpl 0 1 2
  obtain ⟨R, hR⟩ := (nmtsRefines_iff _ _).mp
    ((isNMTSImpl_iff _ _).mp (coinTossOnePlayImpl_isNMTSImpl (0 : Fin 3) 1 2))
  exact ⟨C, I, R, hR, hR.isModalRefinementRel, nonReducibleNondeterminism_of_nmtsRefines hR,
    PointedLTS.stronglyBisimilar_refl I⟩

end CMTSAndNonVacuity

end Papers.arxiv_2310_08412

