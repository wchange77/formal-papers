module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Xu, Martin Odersky, "Agentic Proof
   Automation: A Case Study", arXiv:2601.03768, https://arxiv.org/abs/2601.03768. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_03768.FreeVars

/-!
# System Capless: Context and Type Well-Formedness

This module formalizes the well-formedness judgments `Γ ⊢ C, B, S, T, E wf` and context
well-formedness `EnvWf Γ` used in the typing rules of System Capless (`fig:all-typing`,
`main.tex:1056-1205`).

## Main definitions

* `Capture.Wf`, `CaptureSet.Wf`, `CaptureBound.Wf`: capture well-formedness in context `Γ`.
* `ShapeType.Wf`, `CaptType.Wf`, `ExistType.Wf`: well-formedness (local closure plus sort-correct
  free-variable membership in `Γ`).
* `EnvWf`: acyclic context well-formedness (`NodupKeys` + each binding well-formed in its prefix).

## Main results

* Weakening, narrowing, and substitution preservation of well-formedness for types and contexts.
* Binder introduction and opening well-formedness for `allTerm`, `allType`, `allCapt`, and `ex`.
-/

public section

namespace Papers.arxiv_2601_03768

open Cslib.LambdaCalculus.LocallyNameless

universe u

variable {Var : Type u}

/-! ### `NodupKeys` and Context Lookup Helpers -/

theorem nodupKeys_append_iff {α : Type*} {β : α → Type*} {l₁ l₂ : List (Sigma β)} :
    (l₁ ++ l₂).NodupKeys ↔
      l₁.NodupKeys ∧ l₂.NodupKeys ∧ ∀ x ∈ l₁.keys, x ∉ l₂.keys := by
  simp only [List.NodupKeys, List.keys_append, List.nodup_append]
  constructor
  · rintro ⟨h₁, h₂, hd⟩
    exact ⟨h₁, h₂, fun x hx₁ hx₂ => hd x hx₁ x hx₂ rfl⟩
  · rintro ⟨h₁, h₂, hd⟩
    refine ⟨h₁, h₂, fun x hx₁ y hy₂ hxy => hd x hx₁ (hxy ▸ hy₂)⟩

theorem nodupKeys_mapVal {Γ : Env Var} (f : Binding Var → Binding Var)
    (h : Γ.NodupKeys) : (Context.mapVal f Γ).NodupKeys := by
  unfold List.NodupKeys at h ⊢
  rwa [← Context.mapVal_keys (Γ := Γ) f]

theorem nodupKeys_mapVal_drop {Γ Δ : Env Var} {k : Var} {bk : Binding Var}
    (f : Binding Var → Binding Var) (hnd : (Γ ++ ⟨k, bk⟩ :: Δ).NodupKeys) :
    (Context.mapVal f Γ ++ Δ).NodupKeys := by
  rw [nodupKeys_append_iff] at hnd ⊢
  rcases hnd with ⟨h₁, h₂, hd⟩
  rw [List.nodupKeys_cons] at h₂
  refine ⟨nodupKeys_mapVal f h₁, h₂.2, ?_⟩
  intro y hy₁ hy₂
  rw [← Context.mapVal_keys (Γ := Γ) f] at hy₁
  exact hd y hy₁ (List.mem_cons_of_mem _ hy₂)

section DecEqWellFormed

variable [DecidableEq Var]

/-- Context lookup preservation predicate: every variable bound in `Γ` with sort `ty`, `sub`, or
`capt` remains bound with the same sort in `Δ`. -/
@[expose] def EnvKindLe (Γ Δ : Env Var) : Prop :=
  (∀ x T, Binding.ty T ∈ Γ.dlookup x → ∃ T', Binding.ty T' ∈ Δ.dlookup x) ∧
  (∀ X S, Binding.sub S ∈ Γ.dlookup X → ∃ S', Binding.sub S' ∈ Δ.dlookup X) ∧
  (∀ c B, Binding.capt B ∈ Γ.dlookup c → ∃ B', Binding.capt B' ∈ Δ.dlookup c)

theorem dlookup_weaken {Γ Δ Θ : Env Var} {x : Var} {b : Binding Var}
    (hmem : b ∈ (Γ ++ Θ).dlookup x) (hnodup : (Γ ++ Δ ++ Θ).NodupKeys) :
    b ∈ (Γ ++ Δ ++ Θ).dlookup x := by
  have hnd_sub : (Γ ++ Θ).NodupKeys := by
    rw [nodupKeys_append_iff] at hnodup ⊢
    rcases hnodup with ⟨hΓΔ, hΘ, hd⟩
    rw [nodupKeys_append_iff] at hΓΔ
    refine ⟨hΓΔ.1, hΘ, fun y hyΓ hyΘ => hd y ?_ hyΘ⟩
    rw [List.keys_append]
    exact List.mem_append_left _ hyΓ
  have hmem_list : ⟨x, b⟩ ∈ Γ ++ Θ := (List.mem_dlookup_iff hnd_sub).mp hmem
  rw [List.mem_dlookup_iff hnodup]
  rcases List.mem_append.mp hmem_list with h | h
  · exact List.mem_append_left _ (List.mem_append_left _ h)
  · exact List.mem_append_right _ h

theorem envKindLe_weaken {Γ Δ Θ : Env Var} (hnodup : (Γ ++ Δ ++ Θ).NodupKeys) :
    EnvKindLe (Γ ++ Θ) (Γ ++ Δ ++ Θ) :=
  ⟨fun _ T h => ⟨T, dlookup_weaken h hnodup⟩,
   fun _ S h => ⟨S, dlookup_weaken h hnodup⟩,
   fun _ B h => ⟨B, dlookup_weaken h hnodup⟩⟩

theorem dlookup_append_left_or_right {Γ₁ Γ₂ : Env Var} {x : Var} {b : Binding Var}
    (hnd : (Γ₁ ++ Γ₂).NodupKeys) (hmem : b ∈ (Γ₁ ++ Γ₂).dlookup x) :
    b ∈ Γ₁.dlookup x ∨ (x ∉ Context.dom Γ₁ ∧ b ∈ Γ₂.dlookup x) := by
  rw [List.mem_dlookup_iff hnd] at hmem
  have hnd' := nodupKeys_append_iff.mp hnd
  rcases List.mem_append.mp hmem with h₁ | h₂
  · exact Or.inl ((List.mem_dlookup_iff hnd'.1).mpr h₁)
  · refine Or.inr ⟨?_, (List.mem_dlookup_iff hnd'.2.1).mpr h₂⟩
    intro hx
    have hx₁ : x ∈ Γ₁.keys := List.mem_toFinset.mp hx
    have hx₂ : x ∈ Γ₂.keys := List.mem_keys_of_mem h₂
    exact hnd'.2.2 x hx₁ hx₂

theorem dlookup_append_cons_cases {Γ₁ Γ₂ : Env Var} {k x : Var} {bk b : Binding Var}
    (hnd : (Γ₁ ++ ⟨k, bk⟩ :: Γ₂).NodupKeys)
    (hmem : b ∈ (Γ₁ ++ ⟨k, bk⟩ :: Γ₂).dlookup x) :
    (x = k ∧ b = bk) ∨ (x ≠ k ∧ b ∈ (Γ₁ ++ Γ₂).dlookup x) := by
  have hnd_sub : (Γ₁ ++ Γ₂).NodupKeys := by
    rw [nodupKeys_append_iff] at hnd ⊢
    rcases hnd with ⟨h₁, h₂, hd⟩
    rw [List.nodupKeys_cons] at h₂
    exact ⟨h₁, h₂.2, fun y hy₁ hy₂ => hd y hy₁ (List.mem_cons_of_mem _ hy₂)⟩
  rw [List.mem_dlookup_iff hnd] at hmem
  by_cases hxk : x = k
  · subst hxk
    have hmem_k : bk ∈ (Γ₁ ++ ⟨x, bk⟩ :: Γ₂).dlookup x :=
      (List.mem_dlookup_iff hnd).mpr (List.mem_append_right _ (List.mem_cons_self ..))
    have hmem_b : b ∈ (Γ₁ ++ ⟨x, bk⟩ :: Γ₂).dlookup x :=
      (List.mem_dlookup_iff hnd).mpr hmem
    rw [Option.mem_def] at hmem_k hmem_b
    rw [hmem_k] at hmem_b
    exact Or.inl ⟨rfl, Option.some.inj hmem_b.symm⟩
  · refine Or.inr ⟨hxk, (List.mem_dlookup_iff hnd_sub).mpr ?_⟩
    rcases List.mem_append.mp hmem with h₁ | h₂
    · exact List.mem_append_left _ h₁
    · rcases List.mem_cons.mp h₂ with heq | h₂'
      · cases heq; exact absurd rfl hxk
      · exact List.mem_append_right _ h₂'

theorem dlookup_mapVal_append_of_ne {Γ Δ : Env Var} {k z : Var}
    {bk b : Binding Var} {f : Binding Var → Binding Var}
    (hnd : (Γ ++ ⟨k, bk⟩ :: Δ).NodupKeys)
    (hmem : b ∈ (Γ ++ ⟨k, bk⟩ :: Δ).dlookup z) (hne : z ≠ k) :
    (f b ∈ (Context.mapVal f Γ ++ Δ).dlookup z ∧ b ∈ Γ.dlookup z) ∨
    (b ∈ (Context.mapVal f Γ ++ Δ).dlookup z ∧ b ∈ Δ.dlookup z) := by
  have hnd_sub := nodupKeys_mapVal_drop f hnd
  rcases dlookup_append_cons_cases hnd hmem with ⟨rfl, _⟩ | ⟨_, hsub⟩
  · exact absurd rfl hne
  · have hnd' : (Γ ++ Δ).NodupKeys := by
      rw [nodupKeys_append_iff] at hnd ⊢
      rcases hnd with ⟨h₁, h₂, hd⟩
      rw [List.nodupKeys_cons] at h₂
      exact ⟨h₁, h₂.2, fun y hy₁ hy₂ => hd y hy₁ (List.mem_cons_of_mem _ hy₂)⟩
    rcases dlookup_append_left_or_right hnd' hsub with hΓ | ⟨_, hΔ⟩
    · left
      have hmap : f b ∈ (Context.mapVal f Γ).dlookup z := Context.mapVal_mem hΓ f
      have hnd_m : (Context.mapVal f Γ).NodupKeys := (nodupKeys_append_iff.mp hnd_sub).1
      exact ⟨(List.mem_dlookup_iff hnd_sub).mpr
        (List.mem_append_left _ ((List.mem_dlookup_iff hnd_m).mp hmap)), hΓ⟩
    · right
      have hnd_d : Δ.NodupKeys := (nodupKeys_append_iff.mp hnd_sub).2.1
      exact ⟨(List.mem_dlookup_iff hnd_sub).mpr
        (List.mem_append_right _ ((List.mem_dlookup_iff hnd_d).mp hΔ)), hΔ⟩

theorem dlookup_mapVal_append_right {Γ Δ : Env Var} {z : Var} {b : Binding Var}
    {f : Binding Var → Binding Var}
    (hnd : (Context.mapVal f Γ ++ Δ).NodupKeys) (hmem : b ∈ Δ.dlookup z) :
    b ∈ (Context.mapVal f Γ ++ Δ).dlookup z := by
  have hnd_d : Δ.NodupKeys := (nodupKeys_append_iff.mp hnd).2.1
  exact (List.mem_dlookup_iff hnd).mpr
    (List.mem_append_right _ ((List.mem_dlookup_iff hnd_d).mp hmem))

/-- Membership characterization for `Cslib`'s `Context.dom` on a cons context. -/
theorem mem_ctxDom_cons {β : Type*} {x k : Var} {v : β} {Γ : Context Var β} :
    x ∈ Context.dom (⟨k, v⟩ :: Γ) ↔ x = k ∨ x ∈ Context.dom Γ := by
  simp

/-- Membership characterization for `Cslib`'s `Context.dom` on an appended context. -/
theorem mem_ctxDom_append {β : Type*} {x : Var} {Γ Δ : Context Var β} :
    x ∈ Context.dom (Γ ++ Δ) ↔ x ∈ Context.dom Γ ∨ x ∈ Context.dom Δ := by
  simp

/-- Mapping values over a `Cslib` context preserves `Context.dom`. -/
theorem ctxDom_mapVal {β : Type*} (f : β → β) (Γ : Context Var β) :
    Context.dom (Context.mapVal f Γ) = Context.dom Γ := by
  change (Context.mapVal f Γ).keys.toFinset = Γ.keys.toFinset
  rw [← Context.mapVal_keys]

theorem notMem_dom_mapVal_drop {Γ Δ : Env Var} {k z : Var} {bk : Binding Var}
    {f : Binding Var → Binding Var} (hz : z ∉ Context.dom (Γ ++ ⟨k, bk⟩ :: Δ)) :
    z ∉ Context.dom (Context.mapVal f Γ ++ Δ) := by
  intro hm
  rw [mem_ctxDom_append, ctxDom_mapVal] at hm
  apply hz
  rw [mem_ctxDom_append, mem_ctxDom_cons]
  rcases hm with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

/-! ### Well-Formedness Judgments -/

/-- Well-formedness of a single capture element `θ` in `Γ` (`fig:all-typing`). -/
@[expose] def Capture.Wf (Γ : Env Var) : Capture Var → Prop
  | .tvar x => ∃ T, Binding.ty T ∈ Γ.dlookup x
  | .cvar c => ∃ B, Binding.capt B ∈ Γ.dlookup c
  | .tbvar _ => False
  | .cbvar _ => False

/-- Well-formedness of a capture set `Γ ⊢ C wf` (`fig:all-typing`). -/
@[expose] def CaptureSet.Wf (Γ : Env Var) (C : CaptureSet Var) : Prop :=
  ∀ θ ∈ C, θ.Wf Γ

/-- Well-formedness of a capture bound `Γ ⊢ B wf` (`fig:all-typing`). -/
@[expose] def CaptureBound.Wf (Γ : Env Var) : CaptureBound Var → Prop
  | .star => True
  | .set C => C.Wf Γ

/-- Well-formedness of a shape type `Γ ⊢ S wf` (`fig:all-typing`). -/
@[expose] def ShapeType.Wf (Γ : Env Var) (S : ShapeType Var) : Prop :=
  S.LC ∧
  (∀ x ∈ S.fvTm, ∃ T, Binding.ty T ∈ Γ.dlookup x) ∧
  (∀ X ∈ S.fvTy, ∃ S', Binding.sub S' ∈ Γ.dlookup X) ∧
  (∀ c ∈ S.fvCapt, ∃ B, Binding.capt B ∈ Γ.dlookup c)

/-- Well-formedness of a capturing type `Γ ⊢ T wf` (`fig:all-typing`). -/
@[expose] def CaptType.Wf (Γ : Env Var) (T : CaptType Var) : Prop :=
  T.LC ∧
  (∀ x ∈ T.fvTm, ∃ T', Binding.ty T' ∈ Γ.dlookup x) ∧
  (∀ X ∈ T.fvTy, ∃ S', Binding.sub S' ∈ Γ.dlookup X) ∧
  (∀ c ∈ T.fvCapt, ∃ B, Binding.capt B ∈ Γ.dlookup c)

/-- Well-formedness of an existential type `Γ ⊢ E wf` (`fig:all-typing`). -/
@[expose] def ExistType.Wf (Γ : Env Var) (E : ExistType Var) : Prop :=
  E.LC ∧
  (∀ x ∈ E.fvTm, ∃ T', Binding.ty T' ∈ Γ.dlookup x) ∧
  (∀ X ∈ E.fvTy, ∃ S', Binding.sub S' ∈ Γ.dlookup X) ∧
  (∀ c ∈ E.fvCapt, ∃ B, Binding.capt B ∈ Γ.dlookup c)

/-- Well-formedness of a typing context `Γ` (`fig:all-typing`): distinct keys and each binding
well-formed in its prefix. -/
inductive EnvWf : Env Var → Prop
  /-- Empty context `∅`. -/
  | nil : EnvWf []
  /-- Term binding `Γ, x : T`. -/
  | ty {Γ : Env Var} {x : Var} {T : CaptType Var} :
      EnvWf Γ → T.Wf Γ → x ∉ Context.dom Γ → EnvWf (⟨x, .ty T⟩ :: Γ)
  /-- Type binding `Γ, X <: S`. -/
  | sub {Γ : Env Var} {X : Var} {S : ShapeType Var} :
      EnvWf Γ → S.Wf Γ → X ∉ Context.dom Γ → EnvWf (⟨X, .sub S⟩ :: Γ)
  /-- Capture binding `Γ, c <: B`. -/
  | capt {Γ : Env Var} {c : Var} {B : CaptureBound Var} :
      EnvWf Γ → B.Wf Γ → c ∉ Context.dom Γ → EnvWf (⟨c, .capt B⟩ :: Γ)

/-! ### Basic Properties of Well-Formedness -/

theorem CaptureSet.wf_empty (Γ : Env Var) : (∅ : CaptureSet Var).Wf Γ :=
  fun _ h => absurd h (Finset.notMem_empty _)

theorem CaptureSet.wf_union {Γ : Env Var} {C₁ C₂ : CaptureSet Var}
    (h₁ : C₁.Wf Γ) (h₂ : C₂.Wf Γ) : (C₁ ∪ C₂).Wf Γ := by
  intro θ hθ
  rcases Finset.mem_union.mp hθ with h | h
  · exact h₁ θ h
  · exact h₂ θ h

theorem CaptureSet.wf_subset {Γ : Env Var} {C₁ C₂ : CaptureSet Var}
    (hsub : C₁ ⊆ C₂) (h₂ : C₂.Wf Γ) : C₁.Wf Γ :=
  fun θ hθ => h₂ θ (hsub hθ)

theorem CaptureSet.wf_singleton_tvar {Γ : Env Var} {x : Var} {T : CaptType Var}
    (h : Binding.ty T ∈ Γ.dlookup x) : ({.tvar x} : CaptureSet Var).Wf Γ := by
  intro θ hθ
  simp only [Finset.mem_singleton] at hθ
  subst hθ; exact ⟨T, h⟩

theorem CaptureSet.wf_singleton_cvar {Γ : Env Var} {c : Var} {B : CaptureBound Var}
    (h : Binding.capt B ∈ Γ.dlookup c) : ({.cvar c} : CaptureSet Var).Wf Γ := by
  intro θ hθ
  simp only [Finset.mem_singleton] at hθ
  subst hθ; exact ⟨B, h⟩

theorem CaptureSet.wf_insert_tvar {Γ : Env Var} {x : Var} {T : CaptType Var} {C : CaptureSet Var}
    (hx : Binding.ty T ∈ Γ.dlookup x) (hC : C.Wf Γ) : (insert (.tvar x) C).Wf Γ := by
  rw [Finset.insert_eq]
  exact wf_union (wf_singleton_tvar hx) hC

theorem CaptureSet.wf_lc {Γ : Env Var} {C : CaptureSet Var} (h : C.Wf Γ) : C.LC := by
  intro θ hθ
  have hw := h θ hθ
  cases θ with
  | tvar _ | cvar _ => trivial
  | tbvar _ | cbvar _ => exact False.elim hw

theorem CaptureSet.wf_iff_lc_fv {Γ : Env Var} {C : CaptureSet Var} :
    C.Wf Γ ↔ C.LC ∧ (∀ x ∈ C.fvTm, ∃ T, Binding.ty T ∈ Γ.dlookup x) ∧
      (∀ c ∈ C.fvCapt, ∃ B, Binding.capt B ∈ Γ.dlookup c) := by
  constructor
  · intro h
    refine ⟨CaptureSet.wf_lc h, ?_, ?_⟩
    · intro x hx; exact h (.tvar x) (mem_fvTm_iff.mp hx)
    · intro c hc; exact h (.cvar c) (mem_fvCapt_iff.mp hc)
  · rintro ⟨hlc, htm, hcapt⟩ θ hθ
    cases θ with
    | tvar x => exact htm x (mem_fvTm_iff.mpr hθ)
    | cvar c => exact hcapt c (mem_fvCapt_iff.mpr hθ)
    | tbvar i => exact absurd (hlc _ hθ) (Nat.not_lt_zero i)
    | cbvar i => exact absurd (hlc _ hθ) (Nat.not_lt_zero i)

theorem CaptureSet.wf_mono_env {Γ Δ : Env Var} {C : CaptureSet Var}
    (hC : C.Wf Γ) (hle : EnvKindLe Γ Δ) : C.Wf Δ := by
  intro θ hθ
  have hw := hC θ hθ
  cases θ with
  | tvar x => rcases hw with ⟨T, hT⟩; exact hle.1 x T hT
  | cvar c => rcases hw with ⟨B, hB⟩; exact hle.2.2 c B hB
  | tbvar _ | cbvar _ => exact False.elim hw

theorem CaptureBound.wf_lc {Γ : Env Var} {B : CaptureBound Var} (h : B.Wf Γ) : B.LC := by
  cases B with
  | star => trivial
  | set C => exact CaptureSet.wf_lc h

theorem CaptureBound.wf_mono_env {Γ Δ : Env Var} {B : CaptureBound Var}
    (hB : B.Wf Γ) (hle : EnvKindLe Γ Δ) : B.Wf Δ := by
  cases B with
  | star => trivial
  | set C => exact CaptureSet.wf_mono_env hB hle

theorem ShapeType.wf_mono_env {Γ Δ : Env Var} {S : ShapeType Var}
    (hS : S.Wf Γ) (hle : EnvKindLe Γ Δ) : S.Wf Δ :=
  ⟨hS.1,
   fun x hx => let ⟨T, hT⟩ := hS.2.1 x hx; hle.1 x T hT,
   fun X hX => let ⟨S', hS'⟩ := hS.2.2.1 X hX; hle.2.1 X S' hS',
   fun c hc => let ⟨B, hB⟩ := hS.2.2.2 c hc; hle.2.2 c B hB⟩

theorem CaptType.wf_mono_env {Γ Δ : Env Var} {T : CaptType Var}
    (hT : T.Wf Γ) (hle : EnvKindLe Γ Δ) : T.Wf Δ :=
  ⟨hT.1,
   fun x hx => let ⟨T', hT'⟩ := hT.2.1 x hx; hle.1 x T' hT',
   fun X hX => let ⟨S', hS'⟩ := hT.2.2.1 X hX; hle.2.1 X S' hS',
   fun c hc => let ⟨B, hB⟩ := hT.2.2.2 c hc; hle.2.2 c B hB⟩

theorem ExistType.wf_mono_env {Γ Δ : Env Var} {E : ExistType Var}
    (hE : E.Wf Γ) (hle : EnvKindLe Γ Δ) : E.Wf Δ :=
  ⟨hE.1,
   fun x hx => let ⟨T', hT'⟩ := hE.2.1 x hx; hle.1 x T' hT',
   fun X hX => let ⟨S', hS'⟩ := hE.2.2.1 X hX; hle.2.1 X S' hS',
   fun c hc => let ⟨B, hB⟩ := hE.2.2.2 c hc; hle.2.2 c B hB⟩

theorem CaptType.wf_mk_iff {Γ : Env Var} {S : ShapeType Var} {C : CaptureSet Var} :
    (CaptType.mk S C).Wf Γ ↔ S.Wf Γ ∧ C.Wf Γ := by
  constructor
  · intro h
    refine ⟨⟨h.1.1, fun x hx => h.2.1 x (Finset.mem_union_left _ hx), h.2.2.1,
      fun c hc => h.2.2.2 c (Finset.mem_union_left _ hc)⟩, ?_⟩
    rw [CaptureSet.wf_iff_lc_fv]
    exact ⟨h.1.2, fun x hx => h.2.1 x (Finset.mem_union_right _ hx),
      fun c hc => h.2.2.2 c (Finset.mem_union_right _ hc)⟩
  · rintro ⟨hS, hC⟩
    rw [CaptureSet.wf_iff_lc_fv] at hC
    refine ⟨⟨hS.1, hC.1⟩, ?_, hS.2.2.1, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact hS.2.1 x h
      · exact hC.2.1 x h
    · intro c hc
      rcases Finset.mem_union.mp hc with h | h
      · exact hS.2.2.2 c h
      · exact hC.2.2 c h

theorem ExistType.wf_ty_iff {Γ : Env Var} {T : CaptType Var} :
    (ExistType.ty T).Wf Γ ↔ T.Wf Γ := Iff.rfl

theorem ShapeType.wf_top (Γ : Env Var) : (ShapeType.top : ShapeType Var).Wf Γ := by
  refine ⟨trivial, ?_, ?_, ?_⟩ <;> simp

theorem ShapeType.wf_fvar {Γ : Env Var} {X : Var} {S : ShapeType Var}
    (h : Binding.sub S ∈ Γ.dlookup X) : (ShapeType.fvar X).Wf Γ := by
  refine ⟨trivial, by simp, ?_, by simp⟩
  intro Y hY
  simp only [ShapeType.fvTy, Finset.mem_singleton] at hY
  subst hY; exact ⟨S, h⟩

/-- Well-formed environments have distinct keys (`NodupKeys`). -/
theorem EnvWf.nodupKeys {Γ : Env Var} (h : EnvWf Γ) : Γ.NodupKeys := by
  induction h with
  | nil => exact List.nodupKeys_nil
  | ty _ _ hx ih =>
    exact List.nodupKeys_cons.mpr ⟨fun hmem => hx (List.mem_toFinset.mpr hmem), ih⟩
  | sub _ _ hX ih =>
    exact List.nodupKeys_cons.mpr ⟨fun hmem => hX (List.mem_toFinset.mpr hmem), ih⟩
  | capt _ _ hc ih =>
    exact List.nodupKeys_cons.mpr ⟨fun hmem => hc (List.mem_toFinset.mpr hmem), ih⟩

/-- If `x ∉ Γ.dom`, then `Γ.dlookup x = none`. -/
theorem dlookup_none_of_notMem_dom {Γ : Env Var} {x : Var} (hx : x ∉ Context.dom Γ) :
    Γ.dlookup x = none :=
  List.dlookup_eq_none.mpr fun hmem => hx (List.mem_toFinset.mpr hmem)

theorem CaptureSet.notMem_fv_of_wf {Γ : Env Var} {C : CaptureSet Var} {z : Var}
    (hC : C.Wf Γ) (hz : z ∉ Context.dom Γ) : z ∉ C.fvTm ∧ z ∉ C.fvCapt := by
  have hnone := dlookup_none_of_notMem_dom hz
  rw [CaptureSet.wf_iff_lc_fv] at hC
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases hC.2.1 z h with ⟨_, hmem⟩; simp [hnone] at hmem
  · rcases hC.2.2 z h with ⟨_, hmem⟩; simp [hnone] at hmem

theorem CaptureBound.notMem_fv_of_wf {Γ : Env Var} {B : CaptureBound Var} {z : Var}
    (hB : B.Wf Γ) (hz : z ∉ Context.dom Γ) : z ∉ B.fvTm ∧ z ∉ B.fvCapt := by
  cases B with
  | star => simp
  | set C => exact CaptureSet.notMem_fv_of_wf hB hz

theorem ShapeType.notMem_fv_of_wf {Γ : Env Var} {S : ShapeType Var} {z : Var}
    (hS : S.Wf Γ) (hz : z ∉ Context.dom Γ) : z ∉ S.fvTm ∧ z ∉ S.fvTy ∧ z ∉ S.fvCapt := by
  have hnone := dlookup_none_of_notMem_dom hz
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases hS.2.1 z h with ⟨_, hmem⟩; simp [hnone] at hmem
  · rcases hS.2.2.1 z h with ⟨_, hmem⟩; simp [hnone] at hmem
  · rcases hS.2.2.2 z h with ⟨_, hmem⟩; simp [hnone] at hmem

theorem CaptType.notMem_fv_of_wf {Γ : Env Var} {T : CaptType Var} {z : Var}
    (hT : T.Wf Γ) (hz : z ∉ Context.dom Γ) : z ∉ T.fvTm ∧ z ∉ T.fvTy ∧ z ∉ T.fvCapt := by
  have hnone := dlookup_none_of_notMem_dom hz
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases hT.2.1 z h with ⟨_, hmem⟩; simp [hnone] at hmem
  · rcases hT.2.2.1 z h with ⟨_, hmem⟩; simp [hnone] at hmem
  · rcases hT.2.2.2 z h with ⟨_, hmem⟩; simp [hnone] at hmem

theorem ExistType.notMem_fv_of_wf {Γ : Env Var} {E : ExistType Var} {z : Var}
    (hE : E.Wf Γ) (hz : z ∉ Context.dom Γ) : z ∉ E.fvTm ∧ z ∉ E.fvTy ∧ z ∉ E.fvCapt := by
  have hnone := dlookup_none_of_notMem_dom hz
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases hE.2.1 z h with ⟨_, hmem⟩; simp [hnone] at hmem
  · rcases hE.2.2.1 z h with ⟨_, hmem⟩; simp [hnone] at hmem
  · rcases hE.2.2.2 z h with ⟨_, hmem⟩; simp [hnone] at hmem

private theorem envKindLe_cons {Γ : Env Var} {x : Var} {b : Binding Var}
    (hnd : (⟨x, b⟩ :: Γ).NodupKeys) : EnvKindLe Γ (⟨x, b⟩ :: Γ) := by
  simpa using envKindLe_weaken (Γ := []) (Δ := [⟨x, b⟩]) (Θ := Γ) hnd

private theorem dlookup_cons_of_ne {Γ : Env Var} {x y : Var} {b : Binding Var} (hne : x ≠ y) :
    (⟨y, b⟩ :: Γ).dlookup x = Γ.dlookup x := by
  simp [List.dlookup, Ne.symm hne]

/-- Lookup of a term binding in a well-formed environment yields a well-formed capturing type. -/
theorem EnvWf.lookup_ty_wf {Γ : Env Var} {x : Var} {T : CaptType Var}
    (hΓ : EnvWf Γ) (hmem : Binding.ty T ∈ Γ.dlookup x) : T.Wf Γ := by
  induction hΓ with
  | nil => simp at hmem
  | @ty Γ' y T' hΓ' hT' hy ih =>
    have hle := envKindLe_cons (EnvWf.ty hΓ' hT' hy).nodupKeys
    by_cases hxy : x = y
    · subst hxy
      simp only [List.dlookup_cons_eq, Option.mem_def, Option.some.injEq, Binding.ty.injEq] at hmem
      subst hmem; exact CaptType.wf_mono_env hT' hle
    · rw [dlookup_cons_of_ne hxy] at hmem
      exact CaptType.wf_mono_env (ih hmem) hle
  | @sub Γ' Y S' hΓ' hS' hY ih =>
    have hle := envKindLe_cons (EnvWf.sub hΓ' hS' hY).nodupKeys
    by_cases hxy : x = Y
    · subst hxy; simp at hmem
    · rw [dlookup_cons_of_ne hxy] at hmem
      exact CaptType.wf_mono_env (ih hmem) hle
  | @capt Γ' c B' hΓ' hB' hc ih =>
    have hle := envKindLe_cons (EnvWf.capt hΓ' hB' hc).nodupKeys
    by_cases hxy : x = c
    · subst hxy; simp at hmem
    · rw [dlookup_cons_of_ne hxy] at hmem
      exact CaptType.wf_mono_env (ih hmem) hle

/-- Lookup of a type binding in a well-formed environment yields a well-formed shape type. -/
theorem EnvWf.lookup_sub_wf {Γ : Env Var} {X : Var} {S : ShapeType Var}
    (hΓ : EnvWf Γ) (hmem : Binding.sub S ∈ Γ.dlookup X) : S.Wf Γ := by
  induction hΓ with
  | nil => simp at hmem
  | @ty Γ' y T' hΓ' hT' hy ih =>
    have hle := envKindLe_cons (EnvWf.ty hΓ' hT' hy).nodupKeys
    by_cases hxy : X = y
    · subst hxy; simp at hmem
    · rw [dlookup_cons_of_ne hxy] at hmem
      exact ShapeType.wf_mono_env (ih hmem) hle
  | @sub Γ' Y S' hΓ' hS' hY ih =>
    have hle := envKindLe_cons (EnvWf.sub hΓ' hS' hY).nodupKeys
    by_cases hxy : X = Y
    · subst hxy
      simp only [List.dlookup_cons_eq, Option.mem_def, Option.some.injEq, Binding.sub.injEq] at hmem
      subst hmem; exact ShapeType.wf_mono_env hS' hle
    · rw [dlookup_cons_of_ne hxy] at hmem
      exact ShapeType.wf_mono_env (ih hmem) hle
  | @capt Γ' c B' hΓ' hB' hc ih =>
    have hle := envKindLe_cons (EnvWf.capt hΓ' hB' hc).nodupKeys
    by_cases hxy : X = c
    · subst hxy; simp at hmem
    · rw [dlookup_cons_of_ne hxy] at hmem
      exact ShapeType.wf_mono_env (ih hmem) hle

/-- Lookup of a capture binding in a well-formed environment yields a well-formed capture bound. -/
theorem EnvWf.lookup_capt_wf {Γ : Env Var} {c : Var} {B : CaptureBound Var}
    (hΓ : EnvWf Γ) (hmem : Binding.capt B ∈ Γ.dlookup c) : B.Wf Γ := by
  induction hΓ with
  | nil => simp at hmem
  | @ty Γ' y T' hΓ' hT' hy ih =>
    have hle := envKindLe_cons (EnvWf.ty hΓ' hT' hy).nodupKeys
    by_cases hxy : c = y
    · subst hxy; simp at hmem
    · rw [dlookup_cons_of_ne hxy] at hmem
      exact CaptureBound.wf_mono_env (ih hmem) hle
  | @sub Γ' Y S' hΓ' hS' hY ih =>
    have hle := envKindLe_cons (EnvWf.sub hΓ' hS' hY).nodupKeys
    by_cases hxy : c = Y
    · subst hxy; simp at hmem
    · rw [dlookup_cons_of_ne hxy] at hmem
      exact CaptureBound.wf_mono_env (ih hmem) hle
  | @capt Γ' d B' hΓ' hB' hd ih =>
    have hle := envKindLe_cons (EnvWf.capt hΓ' hB' hd).nodupKeys
    by_cases hxy : c = d
    · subst hxy
      simp only [List.dlookup_cons_eq, Option.mem_def, Option.some.injEq,
        Binding.capt.injEq] at hmem
      subst hmem; exact CaptureBound.wf_mono_env hB' hle
    · rw [dlookup_cons_of_ne hxy] at hmem
      exact CaptureBound.wf_mono_env (ih hmem) hle

/-! ### Binder Introduction and Opening Well-Formedness -/

theorem ShapeType.wf_allTerm_of_open {Γ : Env Var} {T : CaptType Var} {E : ExistType Var}
    {x : Var} (hT : T.Wf Γ) (hE : (E.openTmVar 0 x).Wf (⟨x, .ty T⟩ :: Γ))
    (hxfv : x ∉ E.fvTm) : (ShapeType.allTerm T E).Wf Γ := by
  refine ⟨⟨hT.1, ExistType.lcAt_of_openTmVar hE.1⟩, ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact hT.2.1 z h
    · have hzx : z ≠ x := fun heq => hxfv (heq ▸ h)
      rcases hE.2.1 z (E.subset_fvTm_openTmVar 0 x h) with ⟨T', hmem⟩
      rw [dlookup_cons_of_ne hzx] at hmem; exact ⟨T', hmem⟩
  · intro X hX
    rcases Finset.mem_union.mp hX with h | h
    · exact hT.2.2.1 X h
    · rcases hE.2.2.1 X (by rw [E.fvTy_openTmVar_eq]; exact h) with ⟨S', hmem⟩
      by_cases hXx : X = x
      · subst hXx; simp at hmem
      · rw [dlookup_cons_of_ne hXx] at hmem; exact ⟨S', hmem⟩
  · intro c hc
    rcases Finset.mem_union.mp hc with h | h
    · exact hT.2.2.2 c h
    · rcases hE.2.2.2 c (by rw [E.fvCapt_openTmVar_eq]; exact h) with ⟨B', hmem⟩
      by_cases hcx : c = x
      · subst hcx; simp at hmem
      · rw [dlookup_cons_of_ne hcx] at hmem; exact ⟨B', hmem⟩

theorem ShapeType.wf_allTerm_open {Γ : Env Var} {T : CaptType Var} {E : ExistType Var} {y : Var}
    (hall : (ShapeType.allTerm T E).Wf Γ) (hy : ∃ T', Binding.ty T' ∈ Γ.dlookup y) :
    (E.openTmVar 0 y).Wf Γ := by
  refine ⟨ExistType.openTmVar_lcAt hall.1.2, ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp (E.fvTm_openTmVar_subset 0 y hz) with rfl | h'
    · exact hy
    · exact hall.2.1 z (Finset.mem_union_right _ h')
  · intro X hX
    rw [E.fvTy_openTmVar_eq] at hX
    exact hall.2.2.1 X (Finset.mem_union_right _ hX)
  · intro c hc
    rw [E.fvCapt_openTmVar_eq] at hc
    exact hall.2.2.2 c (Finset.mem_union_right _ hc)

theorem ShapeType.wf_allType_of_open {Γ : Env Var} {S : ShapeType Var} {E : ExistType Var}
    {X : Var} (hS : S.Wf Γ) (hE : (E.openTyVar 0 X).Wf (⟨X, .sub S⟩ :: Γ))
    (hXfv : X ∉ E.fvTy) : (ShapeType.allType S E).Wf Γ := by
  refine ⟨⟨hS.1, ExistType.lcAt_of_openTyVar hE.1⟩, ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact hS.2.1 z h
    · rcases hE.2.1 z (E.subset_fvTm_openTy (.fvar X) 0 h) with ⟨T', hmem⟩
      by_cases hzX : z = X
      · subst hzX; simp at hmem
      · rw [dlookup_cons_of_ne hzX] at hmem; exact ⟨T', hmem⟩
  · intro Y hY
    rcases Finset.mem_union.mp hY with h | h
    · exact hS.2.2.1 Y h
    · have hYX : Y ≠ X := fun heq => hXfv (heq ▸ h)
      rcases hE.2.2.1 Y (E.subset_fvTy_openTy (.fvar X) 0 h) with ⟨S', hmem⟩
      rw [dlookup_cons_of_ne hYX] at hmem; exact ⟨S', hmem⟩
  · intro c hc
    rcases Finset.mem_union.mp hc with h | h
    · exact hS.2.2.2 c h
    · rcases hE.2.2.2 c (E.subset_fvCapt_openTy (.fvar X) 0 h) with ⟨B', hmem⟩
      by_cases hcX : c = X
      · subst hcX; simp at hmem
      · rw [dlookup_cons_of_ne hcX] at hmem; exact ⟨B', hmem⟩

theorem ShapeType.wf_allType_open {Γ : Env Var} {S S₀ : ShapeType Var} {E : ExistType Var}
    (hall : (ShapeType.allType S E).Wf Γ) (hS₀ : S₀.Wf Γ) :
    (E.openTy 0 S₀).Wf Γ := by
  refine ⟨ExistType.openTy_lcAt hall.1.2 hS₀.1, ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp (E.fvTm_openTy_subset S₀ 0 hz) with h | h
    · exact hall.2.1 z (Finset.mem_union_right _ h)
    · exact hS₀.2.1 z h
  · intro Y hY
    rcases Finset.mem_union.mp (E.fvTy_openTy_subset S₀ 0 hY) with h | h
    · exact hall.2.2.1 Y (Finset.mem_union_right _ h)
    · exact hS₀.2.2.1 Y h
  · intro c hc
    rcases Finset.mem_union.mp (E.fvCapt_openTy_subset S₀ 0 hc) with h | h
    · exact hall.2.2.2 c (Finset.mem_union_right _ h)
    · exact hS₀.2.2.2 c h

theorem ShapeType.wf_allCapt_of_open {Γ : Env Var} {B : CaptureBound Var} {E : ExistType Var}
    {c : Var} (hB : B.Wf Γ) (hE : (E.openCaptVar 0 c).Wf (⟨c, .capt B⟩ :: Γ))
    (hcfv : c ∉ E.fvCapt) : (ShapeType.allCapt B E).Wf Γ := by
  refine ⟨⟨CaptureBound.wf_lc hB, ExistType.lcAt_of_openCaptVar hE.1⟩, ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · cases B with
      | star => simp at h
      | set C =>
        simp only [CaptureBound.Wf, CaptureSet.wf_iff_lc_fv] at hB
        exact hB.2.1 z h
    · rcases hE.2.1 z (E.subset_fvTm_openCapt {.cvar c} 0 h) with ⟨T', hmem⟩
      by_cases hzc : z = c
      · subst hzc; simp at hmem
      · rw [dlookup_cons_of_ne hzc] at hmem; exact ⟨T', hmem⟩
  · intro X hX
    rcases hE.2.2.1 X (by rw [E.fvTy_openCapt_eq]; exact hX) with ⟨S', hmem⟩
    by_cases hXc : X = c
    · subst hXc; simp at hmem
    · rw [dlookup_cons_of_ne hXc] at hmem; exact ⟨S', hmem⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with h | h
    · cases B with
      | star => simp at h
      | set C =>
        simp only [CaptureBound.Wf, CaptureSet.wf_iff_lc_fv] at hB
        exact hB.2.2 d h
    · have hdc : d ≠ c := fun heq => hcfv (heq ▸ h)
      rcases hE.2.2.2 d (E.subset_fvCapt_openCapt {.cvar c} 0 h) with ⟨B', hmem⟩
      rw [dlookup_cons_of_ne hdc] at hmem; exact ⟨B', hmem⟩

theorem ShapeType.wf_allCapt_open {Γ : Env Var} {B : CaptureBound Var} {E : ExistType Var}
    {C₀ : CaptureSet Var} (hall : (ShapeType.allCapt B E).Wf Γ) (hC₀ : C₀.Wf Γ) :
    (E.openCapt 0 C₀).Wf Γ := by
  rw [CaptureSet.wf_iff_lc_fv] at hC₀
  refine ⟨ExistType.openCapt_lcAt hall.1.2 hC₀.1, ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp (E.fvTm_openCapt_subset C₀ 0 hz) with h | h
    · exact hall.2.1 z (Finset.mem_union_right _ h)
    · exact hC₀.2.1 z h
  · intro X hX
    rw [E.fvTy_openCapt_eq] at hX
    exact hall.2.2.1 X hX
  · intro d hd
    rcases Finset.mem_union.mp (E.fvCapt_openCapt_subset C₀ 0 hd) with h | h
    · exact hall.2.2.2 d (Finset.mem_union_right _ h)
    · exact hC₀.2.2 d h

theorem ExistType.wf_ex_of_open {Γ : Env Var} {T : CaptType Var} {c : Var}
    (hT : (T.openCaptVar 0 c).Wf (⟨c, .capt .star⟩ :: Γ)) (hcfv : c ∉ T.fvCapt) :
    (ExistType.ex T).Wf Γ := by
  refine ⟨CaptType.lcAt_of_openCaptVar hT.1, ?_, ?_, ?_⟩
  · intro z hz
    rcases hT.2.1 z (T.subset_fvTm_openCapt {.cvar c} 0 hz) with ⟨T', hmem⟩
    by_cases hzc : z = c
    · subst hzc; simp at hmem
    · rw [dlookup_cons_of_ne hzc] at hmem; exact ⟨T', hmem⟩
  · intro X hX
    rcases hT.2.2.1 X (by rw [T.fvTy_openCapt_eq]; exact hX) with ⟨S', hmem⟩
    by_cases hXc : X = c
    · subst hXc; simp at hmem
    · rw [dlookup_cons_of_ne hXc] at hmem; exact ⟨S', hmem⟩
  · intro d hd
    have hdc : d ≠ c := fun heq => hcfv (heq ▸ hd)
    rcases hT.2.2.2 d (T.subset_fvCapt_openCapt {.cvar c} 0 hd) with ⟨B', hmem⟩
    rw [dlookup_cons_of_ne hdc] at hmem; exact ⟨B', hmem⟩

theorem ExistType.wf_ex_open {Γ : Env Var} {T : CaptType Var} {C₀ : CaptureSet Var}
    (hex : (ExistType.ex T).Wf Γ) (hC₀ : C₀.Wf Γ) :
    (T.openCapt 0 C₀).Wf Γ := by
  rw [CaptureSet.wf_iff_lc_fv] at hC₀
  refine ⟨CaptType.openCapt_lcAt hex.1 hC₀.1, ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp (T.fvTm_openCapt_subset C₀ 0 hz) with h | h
    · exact hex.2.1 z h
    · exact hC₀.2.1 z h
  · intro X hX
    rw [T.fvTy_openCapt_eq] at hX
    exact hex.2.2.1 X hX
  · intro d hd
    rcases Finset.mem_union.mp (T.fvCapt_openCapt_subset C₀ 0 hd) with h | h
    · exact hex.2.2.2 d h
    · exact hC₀.2.2 d h

/-! ### Narrowing and Substitution Preservation of Well-Formedness -/

theorem envKindLe_narrow_ty {Γ Δ : Env Var} {x : Var} {T₁ T₂ : CaptType Var}
    (hnd : (Γ ++ ⟨x, .ty T₂⟩ :: Δ).NodupKeys) :
    EnvKindLe (Γ ++ ⟨x, .ty T₂⟩ :: Δ) (Γ ++ ⟨x, .ty T₁⟩ :: Δ) := by
  have hnd₁ : (Γ ++ ⟨x, .ty T₁⟩ :: Δ).NodupKeys := by
    rw [nodupKeys_append_iff] at hnd ⊢
    rcases hnd with ⟨h₁, h₂, hd⟩
    rw [List.nodupKeys_cons] at h₂ ⊢
    exact ⟨h₁, h₂, hd⟩
  have hnd₁' : (Γ ++ [Sigma.mk x (Binding.ty T₁)] ++ Δ).NodupKeys := by simpa using hnd₁
  refine ⟨?_, ?_, ?_⟩
  · intro z T h
    rcases dlookup_append_cons_cases hnd h with ⟨rfl, _⟩ | ⟨_, hmem⟩
    · exact ⟨T₁, (List.mem_dlookup_iff hnd₁).mpr (List.mem_append_right _ (List.mem_cons_self ..))⟩
    · exact ⟨T, by simpa using dlookup_weaken hmem hnd₁'⟩
  · intro X S h
    rcases dlookup_append_cons_cases hnd h with ⟨_, hbad⟩ | ⟨_, hmem⟩
    · cases hbad
    · exact ⟨S, by simpa using dlookup_weaken hmem hnd₁'⟩
  · intro c B h
    rcases dlookup_append_cons_cases hnd h with ⟨_, hbad⟩ | ⟨_, hmem⟩
    · cases hbad
    · exact ⟨B, by simpa using dlookup_weaken hmem hnd₁'⟩

theorem envKindLe_narrow_sub {Γ Δ : Env Var} {X : Var} {S₁ S₂ : ShapeType Var}
    (hnd : (Γ ++ ⟨X, .sub S₂⟩ :: Δ).NodupKeys) :
    EnvKindLe (Γ ++ ⟨X, .sub S₂⟩ :: Δ) (Γ ++ ⟨X, .sub S₁⟩ :: Δ) := by
  have hnd₁ : (Γ ++ ⟨X, .sub S₁⟩ :: Δ).NodupKeys := by
    rw [nodupKeys_append_iff] at hnd ⊢
    rcases hnd with ⟨h₁, h₂, hd⟩
    rw [List.nodupKeys_cons] at h₂ ⊢
    exact ⟨h₁, h₂, hd⟩
  have hnd₁' : (Γ ++ [Sigma.mk X (Binding.sub S₁)] ++ Δ).NodupKeys := by simpa using hnd₁
  refine ⟨?_, ?_, ?_⟩
  · intro z T h
    rcases dlookup_append_cons_cases hnd h with ⟨_, hbad⟩ | ⟨_, hmem⟩
    · cases hbad
    · exact ⟨T, by simpa using dlookup_weaken hmem hnd₁'⟩
  · intro Y S h
    rcases dlookup_append_cons_cases hnd h with ⟨rfl, _⟩ | ⟨_, hmem⟩
    · exact ⟨S₁, (List.mem_dlookup_iff hnd₁).mpr (List.mem_append_right _ (List.mem_cons_self ..))⟩
    · exact ⟨S, by simpa using dlookup_weaken hmem hnd₁'⟩
  · intro c B h
    rcases dlookup_append_cons_cases hnd h with ⟨_, hbad⟩ | ⟨_, hmem⟩
    · cases hbad
    · exact ⟨B, by simpa using dlookup_weaken hmem hnd₁'⟩

theorem envKindLe_narrow_capt {Γ Δ : Env Var} {c : Var} {B₁ B₂ : CaptureBound Var}
    (hnd : (Γ ++ ⟨c, .capt B₂⟩ :: Δ).NodupKeys) :
    EnvKindLe (Γ ++ ⟨c, .capt B₂⟩ :: Δ) (Γ ++ ⟨c, .capt B₁⟩ :: Δ) := by
  have hnd₁ : (Γ ++ ⟨c, .capt B₁⟩ :: Δ).NodupKeys := by
    rw [nodupKeys_append_iff] at hnd ⊢
    rcases hnd with ⟨h₁, h₂, hd⟩
    rw [List.nodupKeys_cons] at h₂ ⊢
    exact ⟨h₁, h₂, hd⟩
  have hnd₁' : (Γ ++ [Sigma.mk c (Binding.capt B₁)] ++ Δ).NodupKeys := by simpa using hnd₁
  refine ⟨?_, ?_, ?_⟩
  · intro z T h
    rcases dlookup_append_cons_cases hnd h with ⟨_, hbad⟩ | ⟨_, hmem⟩
    · cases hbad
    · exact ⟨T, by simpa using dlookup_weaken hmem hnd₁'⟩
  · intro Y S h
    rcases dlookup_append_cons_cases hnd h with ⟨_, hbad⟩ | ⟨_, hmem⟩
    · cases hbad
    · exact ⟨S, by simpa using dlookup_weaken hmem hnd₁'⟩
  · intro d B h
    rcases dlookup_append_cons_cases hnd h with ⟨rfl, _⟩ | ⟨_, hmem⟩
    · exact ⟨B₁, (List.mem_dlookup_iff hnd₁).mpr (List.mem_append_right _ (List.mem_cons_self ..))⟩
    · exact ⟨B, by simpa using dlookup_weaken hmem hnd₁'⟩

theorem EnvWf.narrow_ty {Γ Δ : Env Var} {x : Var} {T₁ T₂ : CaptType Var}
    (hΓ : EnvWf (Γ ++ ⟨x, .ty T₂⟩ :: Δ)) (hT₁ : T₁.Wf Δ) :
    EnvWf (Γ ++ ⟨x, .ty T₁⟩ :: Δ) := by
  induction Γ with
  | nil =>
    cases hΓ with
    | ty hΔ _ hx => exact EnvWf.ty hΔ hT₁ hx
  | cons hd tl ih =>
    have hdom : Context.dom (tl ++ ⟨x, .ty T₁⟩ :: Δ) = Context.dom (tl ++ ⟨x, .ty T₂⟩ :: Δ) := by
      simp
    cases hΓ with
    | @ty _ z T htl hT hz =>
      exact EnvWf.ty (ih htl)
        (CaptType.wf_mono_env hT (envKindLe_narrow_ty htl.nodupKeys)) (hdom ▸ hz)
    | @sub _ Y S htl hS hY =>
      exact EnvWf.sub (ih htl)
        (ShapeType.wf_mono_env hS (envKindLe_narrow_ty htl.nodupKeys)) (hdom ▸ hY)
    | @capt _ d B htl hB hd =>
      exact EnvWf.capt (ih htl)
        (CaptureBound.wf_mono_env hB (envKindLe_narrow_ty htl.nodupKeys)) (hdom ▸ hd)

theorem EnvWf.narrow_sub {Γ Δ : Env Var} {X : Var} {S₁ S₂ : ShapeType Var}
    (hΓ : EnvWf (Γ ++ ⟨X, .sub S₂⟩ :: Δ)) (hS₁ : S₁.Wf Δ) :
    EnvWf (Γ ++ ⟨X, .sub S₁⟩ :: Δ) := by
  induction Γ with
  | nil =>
    cases hΓ with
    | sub hΔ _ hX => exact EnvWf.sub hΔ hS₁ hX
  | cons hd tl ih =>
    have hdom : Context.dom (tl ++ ⟨X, .sub S₁⟩ :: Δ) = Context.dom (tl ++ ⟨X, .sub S₂⟩ :: Δ) := by
      simp
    cases hΓ with
    | @ty _ z T htl hT hz =>
      exact EnvWf.ty (ih htl)
        (CaptType.wf_mono_env hT (envKindLe_narrow_sub htl.nodupKeys)) (hdom ▸ hz)
    | @sub _ Y S htl hS hY =>
      exact EnvWf.sub (ih htl)
        (ShapeType.wf_mono_env hS (envKindLe_narrow_sub htl.nodupKeys)) (hdom ▸ hY)
    | @capt _ d B htl hB hd =>
      exact EnvWf.capt (ih htl)
        (CaptureBound.wf_mono_env hB (envKindLe_narrow_sub htl.nodupKeys)) (hdom ▸ hd)

theorem EnvWf.narrow_capt {Γ Δ : Env Var} {c : Var} {B₁ B₂ : CaptureBound Var}
    (hΓ : EnvWf (Γ ++ ⟨c, .capt B₂⟩ :: Δ)) (hB₁ : B₁.Wf Δ) :
    EnvWf (Γ ++ ⟨c, .capt B₁⟩ :: Δ) := by
  induction Γ with
  | nil =>
    cases hΓ with
    | capt hΔ _ hc => exact EnvWf.capt hΔ hB₁ hc
  | cons hd tl ih =>
    have hdom :
        Context.dom (tl ++ ⟨c, .capt B₁⟩ :: Δ) = Context.dom (tl ++ ⟨c, .capt B₂⟩ :: Δ) := by
      simp
    cases hΓ with
    | @ty _ z T htl hT hz =>
      exact EnvWf.ty (ih htl)
        (CaptType.wf_mono_env hT (envKindLe_narrow_capt htl.nodupKeys)) (hdom ▸ hz)
    | @sub _ Y S htl hS hY =>
      exact EnvWf.sub (ih htl)
        (ShapeType.wf_mono_env hS (envKindLe_narrow_capt htl.nodupKeys)) (hdom ▸ hY)
    | @capt _ d B htl hB hd =>
      exact EnvWf.capt (ih htl)
        (CaptureBound.wf_mono_env hB (envKindLe_narrow_capt htl.nodupKeys)) (hdom ▸ hd)

private theorem ne_of_dlookup_ne_binding {Γ Δ : Env Var} {x y : Var} {b₁ b₂ : Binding Var}
    (hnd : (Γ ++ ⟨x, b₁⟩ :: Δ).NodupKeys) (hmem : b₂ ∈ (Γ ++ ⟨x, b₁⟩ :: Δ).dlookup y)
    (hne : b₂ ≠ b₁) : y ≠ x := by
  intro heq; subst heq
  rcases dlookup_append_cons_cases hnd hmem with ⟨_, hbad⟩ | ⟨hn, _⟩
  · exact hne hbad
  · exact hn rfl

theorem CaptureSet.wf_substTmVar {Γ Δ : Env Var} {x y : Var} {Tₓ Tᵧ : CaptType Var}
    {C : CaptureSet Var} (hnd : (Γ ++ ⟨x, .ty Tₓ⟩ :: Δ).NodupKeys)
    (hC : C.Wf (Γ ++ ⟨x, .ty Tₓ⟩ :: Δ)) (hy : Binding.ty Tᵧ ∈ Δ.dlookup y) :
    (C.substTmVar x y).Wf (Context.mapVal (·.substTmVar x y) Γ ++ Δ) := by
  have hnd' := nodupKeys_mapVal_drop (·.substTmVar x y) hnd
  rw [CaptureSet.wf_iff_lc_fv] at hC ⊢
  refine ⟨C.substTmVar_lcAt hC.1, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp (C.fvTm_substTmVar_subset x y hz) with rfl | hz'
    · exact ⟨Tᵧ, dlookup_mapVal_append_right hnd' hy⟩
    · rw [Finset.mem_erase] at hz'
      rcases hC.2.1 z hz'.2 with ⟨Tz, hmem⟩
      rcases dlookup_mapVal_append_of_ne (f := (·.substTmVar x y)) hnd hmem hz'.1 with
        ⟨hm, _⟩ | ⟨hm, _⟩
      · exact ⟨Tz.substTmVar x y, hm⟩
      · exact ⟨Tz, hm⟩
  · intro c hc
    rw [C.fvCapt_substTmVar_eq] at hc
    rcases hC.2.2 c hc with ⟨Bc, hmem⟩
    have hne : c ≠ x := ne_of_dlookup_ne_binding hnd hmem (by simp)
    rcases dlookup_mapVal_append_of_ne (f := (·.substTmVar x y)) hnd hmem hne with
      ⟨hm, _⟩ | ⟨hm, _⟩
    · exact ⟨Bc.substTmVar x y, hm⟩
    · exact ⟨Bc, hm⟩

theorem CaptureBound.wf_substTmVar {Γ Δ : Env Var} {x y : Var} {Tₓ Tᵧ : CaptType Var}
    {B : CaptureBound Var} (hnd : (Γ ++ ⟨x, .ty Tₓ⟩ :: Δ).NodupKeys)
    (hB : B.Wf (Γ ++ ⟨x, .ty Tₓ⟩ :: Δ)) (hy : Binding.ty Tᵧ ∈ Δ.dlookup y) :
    (B.substTmVar x y).Wf (Context.mapVal (·.substTmVar x y) Γ ++ Δ) := by
  cases B with
  | star => trivial
  | set C => exact CaptureSet.wf_substTmVar hnd hB hy

theorem ShapeType.wf_substTmVar {Γ Δ : Env Var} {x y : Var} {Tₓ Tᵧ : CaptType Var}
    {S : ShapeType Var} (hnd : (Γ ++ ⟨x, .ty Tₓ⟩ :: Δ).NodupKeys)
    (hS : S.Wf (Γ ++ ⟨x, .ty Tₓ⟩ :: Δ)) (hy : Binding.ty Tᵧ ∈ Δ.dlookup y) :
    (S.substTmVar x y).Wf (Context.mapVal (·.substTmVar x y) Γ ++ Δ) := by
  have hnd' := nodupKeys_mapVal_drop (·.substTmVar x y) hnd
  refine ⟨S.substTmVar_lcAt hS.1, ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp (S.fvTm_substTmVar_subset x y hz) with rfl | hz'
    · exact ⟨Tᵧ, dlookup_mapVal_append_right hnd' hy⟩
    · rw [Finset.mem_erase] at hz'
      rcases hS.2.1 z hz'.2 with ⟨Tz, hmem⟩
      rcases dlookup_mapVal_append_of_ne (f := (·.substTmVar x y)) hnd hmem hz'.1 with
        ⟨hm, _⟩ | ⟨hm, _⟩
      · exact ⟨Tz.substTmVar x y, hm⟩
      · exact ⟨Tz, hm⟩
  · intro X hX
    rw [S.fvTy_substTmVar_eq] at hX
    rcases hS.2.2.1 X hX with ⟨SX, hmem⟩
    have hne : X ≠ x := ne_of_dlookup_ne_binding hnd hmem (by simp)
    rcases dlookup_mapVal_append_of_ne (f := (·.substTmVar x y)) hnd hmem hne with
      ⟨hm, _⟩ | ⟨hm, _⟩
    · exact ⟨SX.substTmVar x y, hm⟩
    · exact ⟨SX, hm⟩
  · intro c hc
    rw [S.fvCapt_substTmVar_eq] at hc
    rcases hS.2.2.2 c hc with ⟨Bc, hmem⟩
    have hne : c ≠ x := ne_of_dlookup_ne_binding hnd hmem (by simp)
    rcases dlookup_mapVal_append_of_ne (f := (·.substTmVar x y)) hnd hmem hne with
      ⟨hm, _⟩ | ⟨hm, _⟩
    · exact ⟨Bc.substTmVar x y, hm⟩
    · exact ⟨Bc, hm⟩

theorem CaptType.wf_substTmVar {Γ Δ : Env Var} {x y : Var} {Tₓ Tᵧ : CaptType Var}
    {T : CaptType Var} (hnd : (Γ ++ ⟨x, .ty Tₓ⟩ :: Δ).NodupKeys)
    (hT : T.Wf (Γ ++ ⟨x, .ty Tₓ⟩ :: Δ)) (hy : Binding.ty Tᵧ ∈ Δ.dlookup y) :
    (T.substTmVar x y).Wf (Context.mapVal (·.substTmVar x y) Γ ++ Δ) := by
  cases T with
  | mk S C =>
    simp only [CaptType.substTmVar, CaptType.wf_mk_iff] at hT ⊢
    exact ⟨ShapeType.wf_substTmVar hnd hT.1 hy, CaptureSet.wf_substTmVar hnd hT.2 hy⟩

theorem ExistType.wf_substTmVar {Γ Δ : Env Var} {x y : Var} {Tₓ Tᵧ : CaptType Var}
    {E : ExistType Var} (hnd : (Γ ++ ⟨x, .ty Tₓ⟩ :: Δ).NodupKeys)
    (hE : E.Wf (Γ ++ ⟨x, .ty Tₓ⟩ :: Δ)) (hy : Binding.ty Tᵧ ∈ Δ.dlookup y) :
    (E.substTmVar x y).Wf (Context.mapVal (·.substTmVar x y) Γ ++ Δ) := by
  have hnd' := nodupKeys_mapVal_drop (·.substTmVar x y) hnd
  refine ⟨E.substTmVar_lcAt hE.1, ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp (E.fvTm_substTmVar_subset x y hz) with rfl | hz'
    · exact ⟨Tᵧ, dlookup_mapVal_append_right hnd' hy⟩
    · rw [Finset.mem_erase] at hz'
      rcases hE.2.1 z hz'.2 with ⟨Tz, hmem⟩
      rcases dlookup_mapVal_append_of_ne (f := (·.substTmVar x y)) hnd hmem hz'.1 with
        ⟨hm, _⟩ | ⟨hm, _⟩
      · exact ⟨Tz.substTmVar x y, hm⟩
      · exact ⟨Tz, hm⟩
  · intro X hX
    rw [E.fvTy_substTmVar_eq] at hX
    rcases hE.2.2.1 X hX with ⟨SX, hmem⟩
    have hne : X ≠ x := ne_of_dlookup_ne_binding hnd hmem (by simp)
    rcases dlookup_mapVal_append_of_ne (f := (·.substTmVar x y)) hnd hmem hne with
      ⟨hm, _⟩ | ⟨hm, _⟩
    · exact ⟨SX.substTmVar x y, hm⟩
    · exact ⟨SX, hm⟩
  · intro c hc
    rw [E.fvCapt_substTmVar_eq] at hc
    rcases hE.2.2.2 c hc with ⟨Bc, hmem⟩
    have hne : c ≠ x := ne_of_dlookup_ne_binding hnd hmem (by simp)
    rcases dlookup_mapVal_append_of_ne (f := (·.substTmVar x y)) hnd hmem hne with
      ⟨hm, _⟩ | ⟨hm, _⟩
    · exact ⟨Bc.substTmVar x y, hm⟩
    · exact ⟨Bc, hm⟩

theorem EnvWf.substTmVar {Γ Δ : Env Var} {x y : Var} {Tₓ Tᵧ : CaptType Var}
    (hΓ : EnvWf (Γ ++ ⟨x, .ty Tₓ⟩ :: Δ)) (hy : Binding.ty Tᵧ ∈ Δ.dlookup y) :
    EnvWf (Context.mapVal (·.substTmVar x y) Γ ++ Δ) := by
  induction Γ with
  | nil =>
    cases hΓ with
    | ty hΔ _ _ => exact hΔ
  | cons hd tl ih =>
    cases hΓ with
    | @ty _ z T htl hT hz =>
      exact EnvWf.ty (ih htl) (CaptType.wf_substTmVar htl.nodupKeys hT hy)
        (notMem_dom_mapVal_drop (f := (·.substTmVar x y)) hz)
    | @sub _ Y S htl hS hY =>
      exact EnvWf.sub (ih htl) (ShapeType.wf_substTmVar htl.nodupKeys hS hy)
        (notMem_dom_mapVal_drop (f := (·.substTmVar x y)) hY)
    | @capt _ d B htl hB hd =>
      exact EnvWf.capt (ih htl) (CaptureBound.wf_substTmVar htl.nodupKeys hB hy)
        (notMem_dom_mapVal_drop (f := (·.substTmVar x y)) hd)

theorem CaptureSet.wf_substTy {Γ Δ : Env Var} {X : Var} {Sₓ S₀ : ShapeType Var}
    {C : CaptureSet Var} (hnd : (Γ ++ ⟨X, .sub Sₓ⟩ :: Δ).NodupKeys)
    (hC : C.Wf (Γ ++ ⟨X, .sub Sₓ⟩ :: Δ)) :
    C.Wf (Context.mapVal (·.substTy X S₀) Γ ++ Δ) := by
  intro θ hθ
  have hw := hC θ hθ
  cases θ with
  | tvar z =>
    rcases hw with ⟨Tz, hmem⟩
    have hne : z ≠ X := by
      intro heq; subst heq
      rcases dlookup_append_cons_cases hnd hmem with ⟨_, hbad⟩ | ⟨hn, _⟩
      · cases hbad
      · exact hn rfl
    rcases dlookup_mapVal_append_of_ne (f := (·.substTy X S₀)) hnd hmem hne with ⟨hm, _⟩ | ⟨hm, _⟩
    · exact ⟨Tz.substTy X S₀, hm⟩
    · exact ⟨Tz, hm⟩
  | cvar c =>
    rcases hw with ⟨Bc, hmem⟩
    have hne : c ≠ X := by
      intro heq; subst heq
      rcases dlookup_append_cons_cases hnd hmem with ⟨_, hbad⟩ | ⟨hn, _⟩
      · cases hbad
      · exact hn rfl
    rcases dlookup_mapVal_append_of_ne (f := (·.substTy X S₀)) hnd hmem hne with ⟨hm, _⟩ | ⟨hm, _⟩
    · exact ⟨Bc, hm⟩
    · exact ⟨Bc, hm⟩
  | tbvar _ | cbvar _ => exact False.elim hw

theorem CaptureBound.wf_substTy {Γ Δ : Env Var} {X : Var} {Sₓ S₀ : ShapeType Var}
    {B : CaptureBound Var} (hnd : (Γ ++ ⟨X, .sub Sₓ⟩ :: Δ).NodupKeys)
    (hB : B.Wf (Γ ++ ⟨X, .sub Sₓ⟩ :: Δ)) :
    B.Wf (Context.mapVal (·.substTy X S₀) Γ ++ Δ) := by
  cases B with
  | star => trivial
  | set C => exact CaptureSet.wf_substTy hnd hB

theorem ShapeType.wf_substTy {Γ Δ : Env Var} {X : Var} {Sₓ S₀ S : ShapeType Var}
    (hnd : (Γ ++ ⟨X, .sub Sₓ⟩ :: Δ).NodupKeys)
    (hS : S.Wf (Γ ++ ⟨X, .sub Sₓ⟩ :: Δ)) (hS₀ : S₀.Wf Δ) :
    (S.substTy X S₀).Wf (Context.mapVal (·.substTy X S₀) Γ ++ Δ) := by
  have hnd' := nodupKeys_mapVal_drop (·.substTy X S₀) hnd
  refine ⟨S.substTy_lcAt hS.1 hS₀.1, ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp (S.fvTm_substTy_subset S₀ X hz) with h | h
    · rcases hS.2.1 z h with ⟨Tz, hmem⟩
      have hne : z ≠ X := by
        intro heq; subst heq
        rcases dlookup_append_cons_cases hnd hmem with ⟨_, hbad⟩ | ⟨hn, _⟩
        · cases hbad
        · exact hn rfl
      rcases dlookup_mapVal_append_of_ne (f := (·.substTy X S₀)) hnd hmem hne with
        ⟨hm, _⟩ | ⟨hm, _⟩
      · exact ⟨Tz.substTy X S₀, hm⟩
      · exact ⟨Tz, hm⟩
    · rcases hS₀.2.1 z h with ⟨Tz, hmem⟩
      exact ⟨Tz, dlookup_mapVal_append_right hnd' hmem⟩
  · intro Y hY
    rcases Finset.mem_union.mp (S.fvTy_substTy_subset S₀ X hY) with h | h
    · rw [Finset.mem_erase] at h
      rcases hS.2.2.1 Y h.2 with ⟨SY, hmem⟩
      rcases dlookup_mapVal_append_of_ne (f := (·.substTy X S₀)) hnd hmem h.1 with
        ⟨hm, _⟩ | ⟨hm, _⟩
      · exact ⟨SY.substTy X S₀, hm⟩
      · exact ⟨SY, hm⟩
    · rcases hS₀.2.2.1 Y h with ⟨SY, hmem⟩
      exact ⟨SY, dlookup_mapVal_append_right hnd' hmem⟩
  · intro c hc
    rcases Finset.mem_union.mp (S.fvCapt_substTy_subset S₀ X hc) with h | h
    · rcases hS.2.2.2 c h with ⟨Bc, hmem⟩
      have hne : c ≠ X := by
        intro heq; subst heq
        rcases dlookup_append_cons_cases hnd hmem with ⟨_, hbad⟩ | ⟨hn, _⟩
        · cases hbad
        · exact hn rfl
      rcases dlookup_mapVal_append_of_ne (f := (·.substTy X S₀)) hnd hmem hne with
        ⟨hm, _⟩ | ⟨hm, _⟩
      · exact ⟨Bc, hm⟩
      · exact ⟨Bc, hm⟩
    · rcases hS₀.2.2.2 c h with ⟨Bc, hmem⟩
      exact ⟨Bc, dlookup_mapVal_append_right hnd' hmem⟩

theorem CaptType.wf_substTy {Γ Δ : Env Var} {X : Var} {Sₓ S₀ : ShapeType Var}
    {T : CaptType Var} (hnd : (Γ ++ ⟨X, .sub Sₓ⟩ :: Δ).NodupKeys)
    (hT : T.Wf (Γ ++ ⟨X, .sub Sₓ⟩ :: Δ)) (hS₀ : S₀.Wf Δ) :
    (T.substTy X S₀).Wf (Context.mapVal (·.substTy X S₀) Γ ++ Δ) := by
  cases T with
  | mk S C =>
    simp only [CaptType.substTy, CaptType.wf_mk_iff] at hT ⊢
    exact ⟨ShapeType.wf_substTy hnd hT.1 hS₀, CaptureSet.wf_substTy hnd hT.2⟩

theorem ExistType.wf_substTy {Γ Δ : Env Var} {X : Var} {Sₓ S₀ : ShapeType Var}
    {E : ExistType Var} (hnd : (Γ ++ ⟨X, .sub Sₓ⟩ :: Δ).NodupKeys)
    (hE : E.Wf (Γ ++ ⟨X, .sub Sₓ⟩ :: Δ)) (hS₀ : S₀.Wf Δ) :
    (E.substTy X S₀).Wf (Context.mapVal (·.substTy X S₀) Γ ++ Δ) := by
  have hnd' := nodupKeys_mapVal_drop (·.substTy X S₀) hnd
  refine ⟨E.substTy_lcAt hE.1 hS₀.1, ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp (E.fvTm_substTy_subset S₀ X hz) with h | h
    · rcases hE.2.1 z h with ⟨Tz, hmem⟩
      have hne : z ≠ X := by
        intro heq; subst heq
        rcases dlookup_append_cons_cases hnd hmem with ⟨_, hbad⟩ | ⟨hn, _⟩
        · cases hbad
        · exact hn rfl
      rcases dlookup_mapVal_append_of_ne (f := (·.substTy X S₀)) hnd hmem hne with
        ⟨hm, _⟩ | ⟨hm, _⟩
      · exact ⟨Tz.substTy X S₀, hm⟩
      · exact ⟨Tz, hm⟩
    · rcases hS₀.2.1 z h with ⟨Tz, hmem⟩
      exact ⟨Tz, dlookup_mapVal_append_right hnd' hmem⟩
  · intro Y hY
    rcases Finset.mem_union.mp (E.fvTy_substTy_subset S₀ X hY) with h | h
    · rw [Finset.mem_erase] at h
      rcases hE.2.2.1 Y h.2 with ⟨SY, hmem⟩
      rcases dlookup_mapVal_append_of_ne (f := (·.substTy X S₀)) hnd hmem h.1 with
        ⟨hm, _⟩ | ⟨hm, _⟩
      · exact ⟨SY.substTy X S₀, hm⟩
      · exact ⟨SY, hm⟩
    · rcases hS₀.2.2.1 Y h with ⟨SY, hmem⟩
      exact ⟨SY, dlookup_mapVal_append_right hnd' hmem⟩
  · intro c hc
    rcases Finset.mem_union.mp (E.fvCapt_substTy_subset S₀ X hc) with h | h
    · rcases hE.2.2.2 c h with ⟨Bc, hmem⟩
      have hne : c ≠ X := by
        intro heq; subst heq
        rcases dlookup_append_cons_cases hnd hmem with ⟨_, hbad⟩ | ⟨hn, _⟩
        · cases hbad
        · exact hn rfl
      rcases dlookup_mapVal_append_of_ne (f := (·.substTy X S₀)) hnd hmem hne with
        ⟨hm, _⟩ | ⟨hm, _⟩
      · exact ⟨Bc, hm⟩
      · exact ⟨Bc, hm⟩
    · rcases hS₀.2.2.2 c h with ⟨Bc, hmem⟩
      exact ⟨Bc, dlookup_mapVal_append_right hnd' hmem⟩

theorem EnvWf.substTy {Γ Δ : Env Var} {X : Var} {Sₓ S₀ : ShapeType Var}
    (hΓ : EnvWf (Γ ++ ⟨X, .sub Sₓ⟩ :: Δ)) (hS₀ : S₀.Wf Δ) :
    EnvWf (Context.mapVal (·.substTy X S₀) Γ ++ Δ) := by
  induction Γ with
  | nil =>
    cases hΓ with
    | sub hΔ _ _ => exact hΔ
  | cons hd tl ih =>
    cases hΓ with
    | @ty _ z T htl hT hz =>
      exact EnvWf.ty (ih htl) (CaptType.wf_substTy htl.nodupKeys hT hS₀)
        (notMem_dom_mapVal_drop (f := (·.substTy X S₀)) hz)
    | @sub _ Y S htl hS hY =>
      exact EnvWf.sub (ih htl) (ShapeType.wf_substTy htl.nodupKeys hS hS₀)
        (notMem_dom_mapVal_drop (f := (·.substTy X S₀)) hY)
    | @capt _ d B htl hB hd =>
      exact EnvWf.capt (ih htl) (CaptureBound.wf_substTy htl.nodupKeys hB)
        (notMem_dom_mapVal_drop (f := (·.substTy X S₀)) hd)

theorem CaptureSet.wf_substCapt {Γ Δ : Env Var} {c : Var} {B_c : CaptureBound Var}
    {C₀ C : CaptureSet Var} (hnd : (Γ ++ ⟨c, .capt B_c⟩ :: Δ).NodupKeys)
    (hC : C.Wf (Γ ++ ⟨c, .capt B_c⟩ :: Δ)) (hC₀ : C₀.Wf Δ) :
    (C.substCapt c C₀).Wf (Context.mapVal (·.substCapt c C₀) Γ ++ Δ) := by
  have hnd' := nodupKeys_mapVal_drop (·.substCapt c C₀) hnd
  rw [CaptureSet.wf_iff_lc_fv] at hC hC₀ ⊢
  refine ⟨C.substCapt_lcAt hC.1 hC₀.1, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp (C.fvTm_substCapt_subset C₀ c hz) with h | h
    · rcases hC.2.1 z h with ⟨Tz, hmem⟩
      have hne : z ≠ c := ne_of_dlookup_ne_binding hnd hmem (by simp)
      rcases dlookup_mapVal_append_of_ne (f := (·.substCapt c C₀)) hnd hmem hne with
        ⟨hm, _⟩ | ⟨hm, _⟩
      · exact ⟨Tz.substCapt c C₀, hm⟩
      · exact ⟨Tz, hm⟩
    · rcases hC₀.2.1 z h with ⟨Tz, hmem⟩
      exact ⟨Tz, dlookup_mapVal_append_right hnd' hmem⟩
  · intro d hd
    rcases Finset.mem_union.mp (C.fvCapt_substCapt_subset C₀ c hd) with h | h
    · rw [Finset.mem_erase] at h
      rcases hC.2.2 d h.2 with ⟨Bd, hmem⟩
      rcases dlookup_mapVal_append_of_ne (f := (·.substCapt c C₀)) hnd hmem h.1 with
        ⟨hm, _⟩ | ⟨hm, _⟩
      · exact ⟨Bd.substCapt c C₀, hm⟩
      · exact ⟨Bd, hm⟩
    · rcases hC₀.2.2 d h with ⟨Bd, hmem⟩
      exact ⟨Bd, dlookup_mapVal_append_right hnd' hmem⟩

theorem CaptureBound.wf_substCapt {Γ Δ : Env Var} {c : Var} {B_c : CaptureBound Var}
    {C₀ : CaptureSet Var} {B : CaptureBound Var}
    (hnd : (Γ ++ ⟨c, .capt B_c⟩ :: Δ).NodupKeys)
    (hB : B.Wf (Γ ++ ⟨c, .capt B_c⟩ :: Δ)) (hC₀ : C₀.Wf Δ) :
    (B.substCapt c C₀).Wf (Context.mapVal (·.substCapt c C₀) Γ ++ Δ) := by
  cases B with
  | star => trivial
  | set C => exact CaptureSet.wf_substCapt hnd hB hC₀

theorem ShapeType.wf_substCapt {Γ Δ : Env Var} {c : Var} {B_c : CaptureBound Var}
    {C₀ : CaptureSet Var} {S : ShapeType Var}
    (hnd : (Γ ++ ⟨c, .capt B_c⟩ :: Δ).NodupKeys)
    (hS : S.Wf (Γ ++ ⟨c, .capt B_c⟩ :: Δ)) (hC₀ : C₀.Wf Δ) :
    (S.substCapt c C₀).Wf (Context.mapVal (·.substCapt c C₀) Γ ++ Δ) := by
  have hnd' := nodupKeys_mapVal_drop (·.substCapt c C₀) hnd
  rw [CaptureSet.wf_iff_lc_fv] at hC₀
  refine ⟨S.substCapt_lcAt hS.1 hC₀.1, ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp (S.fvTm_substCapt_subset C₀ c hz) with h | h
    · rcases hS.2.1 z h with ⟨Tz, hmem⟩
      have hne : z ≠ c := ne_of_dlookup_ne_binding hnd hmem (by simp)
      rcases dlookup_mapVal_append_of_ne (f := (·.substCapt c C₀)) hnd hmem hne with
        ⟨hm, _⟩ | ⟨hm, _⟩
      · exact ⟨Tz.substCapt c C₀, hm⟩
      · exact ⟨Tz, hm⟩
    · rcases hC₀.2.1 z h with ⟨Tz, hmem⟩
      exact ⟨Tz, dlookup_mapVal_append_right hnd' hmem⟩
  · intro Y hY
    rw [S.fvTy_substCapt_eq] at hY
    rcases hS.2.2.1 Y hY with ⟨SY, hmem⟩
    have hne : Y ≠ c := ne_of_dlookup_ne_binding hnd hmem (by simp)
    rcases dlookup_mapVal_append_of_ne (f := (·.substCapt c C₀)) hnd hmem hne with
      ⟨hm, _⟩ | ⟨hm, _⟩
    · exact ⟨SY.substCapt c C₀, hm⟩
    · exact ⟨SY, hm⟩
  · intro d hd
    rcases Finset.mem_union.mp (S.fvCapt_substCapt_subset C₀ c hd) with h | h
    · rw [Finset.mem_erase] at h
      rcases hS.2.2.2 d h.2 with ⟨Bd, hmem⟩
      rcases dlookup_mapVal_append_of_ne (f := (·.substCapt c C₀)) hnd hmem h.1 with
        ⟨hm, _⟩ | ⟨hm, _⟩
      · exact ⟨Bd.substCapt c C₀, hm⟩
      · exact ⟨Bd, hm⟩
    · rcases hC₀.2.2 d h with ⟨Bd, hmem⟩
      exact ⟨Bd, dlookup_mapVal_append_right hnd' hmem⟩

theorem CaptType.wf_substCapt {Γ Δ : Env Var} {c : Var} {B_c : CaptureBound Var}
    {C₀ : CaptureSet Var} {T : CaptType Var}
    (hnd : (Γ ++ ⟨c, .capt B_c⟩ :: Δ).NodupKeys)
    (hT : T.Wf (Γ ++ ⟨c, .capt B_c⟩ :: Δ)) (hC₀ : C₀.Wf Δ) :
    (T.substCapt c C₀).Wf (Context.mapVal (·.substCapt c C₀) Γ ++ Δ) := by
  cases T with
  | mk S C =>
    simp only [CaptType.substCapt, CaptType.wf_mk_iff] at hT ⊢
    exact ⟨ShapeType.wf_substCapt hnd hT.1 hC₀, CaptureSet.wf_substCapt hnd hT.2 hC₀⟩

theorem ExistType.wf_substCapt {Γ Δ : Env Var} {c : Var} {B_c : CaptureBound Var}
    {C₀ : CaptureSet Var} {E : ExistType Var}
    (hnd : (Γ ++ ⟨c, .capt B_c⟩ :: Δ).NodupKeys)
    (hE : E.Wf (Γ ++ ⟨c, .capt B_c⟩ :: Δ)) (hC₀ : C₀.Wf Δ) :
    (E.substCapt c C₀).Wf (Context.mapVal (·.substCapt c C₀) Γ ++ Δ) := by
  have hnd' := nodupKeys_mapVal_drop (·.substCapt c C₀) hnd
  rw [CaptureSet.wf_iff_lc_fv] at hC₀
  refine ⟨E.substCapt_lcAt hE.1 hC₀.1, ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp (E.fvTm_substCapt_subset C₀ c hz) with h | h
    · rcases hE.2.1 z h with ⟨Tz, hmem⟩
      have hne : z ≠ c := ne_of_dlookup_ne_binding hnd hmem (by simp)
      rcases dlookup_mapVal_append_of_ne (f := (·.substCapt c C₀)) hnd hmem hne with
        ⟨hm, _⟩ | ⟨hm, _⟩
      · exact ⟨Tz.substCapt c C₀, hm⟩
      · exact ⟨Tz, hm⟩
    · rcases hC₀.2.1 z h with ⟨Tz, hmem⟩
      exact ⟨Tz, dlookup_mapVal_append_right hnd' hmem⟩
  · intro Y hY
    rw [E.fvTy_substCapt_eq] at hY
    rcases hE.2.2.1 Y hY with ⟨SY, hmem⟩
    have hne : Y ≠ c := ne_of_dlookup_ne_binding hnd hmem (by simp)
    rcases dlookup_mapVal_append_of_ne (f := (·.substCapt c C₀)) hnd hmem hne with
      ⟨hm, _⟩ | ⟨hm, _⟩
    · exact ⟨SY.substCapt c C₀, hm⟩
    · exact ⟨SY, hm⟩
  · intro d hd
    rcases Finset.mem_union.mp (E.fvCapt_substCapt_subset C₀ c hd) with h | h
    · rw [Finset.mem_erase] at h
      rcases hE.2.2.2 d h.2 with ⟨Bd, hmem⟩
      rcases dlookup_mapVal_append_of_ne (f := (·.substCapt c C₀)) hnd hmem h.1 with
        ⟨hm, _⟩ | ⟨hm, _⟩
      · exact ⟨Bd.substCapt c C₀, hm⟩
      · exact ⟨Bd, hm⟩
    · rcases hC₀.2.2 d h with ⟨Bd, hmem⟩
      exact ⟨Bd, dlookup_mapVal_append_right hnd' hmem⟩

theorem EnvWf.substCapt {Γ Δ : Env Var} {c : Var} {B_c : CaptureBound Var}
    {C₀ : CaptureSet Var} (hΓ : EnvWf (Γ ++ ⟨c, .capt B_c⟩ :: Δ)) (hC₀ : C₀.Wf Δ) :
    EnvWf (Context.mapVal (·.substCapt c C₀) Γ ++ Δ) := by
  induction Γ with
  | nil =>
    cases hΓ with
    | capt hΔ _ _ => exact hΔ
  | cons hd tl ih =>
    cases hΓ with
    | @ty _ z T htl hT hz =>
      exact EnvWf.ty (ih htl) (CaptType.wf_substCapt htl.nodupKeys hT hC₀)
        (notMem_dom_mapVal_drop (f := (·.substCapt c C₀)) hz)
    | @sub _ Y S htl hS hY =>
      exact EnvWf.sub (ih htl) (ShapeType.wf_substCapt htl.nodupKeys hS hC₀)
        (notMem_dom_mapVal_drop (f := (·.substCapt c C₀)) hY)
    | @capt _ d B htl hB hd =>
      exact EnvWf.capt (ih htl) (CaptureBound.wf_substCapt htl.nodupKeys hB hC₀)
        (notMem_dom_mapVal_drop (f := (·.substCapt c C₀)) hd)

end DecEqWellFormed

end Papers.arxiv_2601_03768
