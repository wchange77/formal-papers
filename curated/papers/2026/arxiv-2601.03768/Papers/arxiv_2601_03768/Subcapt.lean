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

public import Papers.arxiv_2601_03768.WellFormed

/-!
# System Capless: Subcapturing and Bound Subtyping

This module formalizes the subcapturing relation `Γ ⊢ C₁ <: C₂` (`sc-trans`, `sc-var`,
`sc-bound`, `sc-elem`, `sc-set`) and bound subtyping `Γ ⊢ B₁ <: B₂` from Appendix A.2
(`fig:all-typing`, `main.tex:1121-1152`) of `arXiv:2601.03768`.

## Main definitions

* `Subcapt`: subcapturing judgment `Γ ⊢ C₁ <: C₂`.
* `SubBound`: capture-bound subtyping `Γ ⊢ B₁ <: B₂`.

## Main results

* Well-formedness regularity (`Subcapt.wf`, `SubBound.wf`), reflexivity, transitivity, weakening,
  narrowing, and term/type/capture substitution preservation.
* `Subcapt.elim_tvar`: if `Γ ⊢ {x} <: D` with `x : S ∧ Cₓ ∈ Γ` and `x ∉ D`, then `Γ ⊢ Cₓ <: D`
  (key capture-unfolding lemma for store-lookup soundness).
-/

public section

namespace Papers.arxiv_2601_03768

open Cslib.LambdaCalculus.LocallyNameless

universe u

variable {Var : Type u} [DecidableEq Var]

/-! ### Acyclicity Helpers for `EnvWf` -/

/-- In a well-formed environment, a term variable `x` does not occur free in its own bound type. -/
theorem EnvWf.lookup_ty_notMem_self {Γ : Env Var} {x : Var} {T : CaptType Var}
    (hΓ : EnvWf Γ) (hmem : Binding.ty T ∈ Γ.dlookup x) : x ∉ T.fvTm := by
  induction hΓ with
  | nil => simp at hmem
  | @ty Γ' y T' hΓ' hT' hy ih =>
    by_cases hxy : x = y
    · subst hxy
      simp only [List.dlookup_cons_eq, Option.mem_def, Option.some.injEq, Binding.ty.injEq] at hmem
      subst hmem
      exact (CaptType.notMem_fv_of_wf hT' hy).1
    · rw [show (⟨y, Binding.ty T'⟩ :: Γ').dlookup x = Γ'.dlookup x by
        simp [List.dlookup, Ne.symm hxy]] at hmem
      exact ih hmem
  | @sub Γ' Y S' hΓ' _ _ ih =>
    by_cases hxy : x = Y
    · subst hxy; simp at hmem
    · rw [show (⟨Y, Binding.sub S'⟩ :: Γ').dlookup x = Γ'.dlookup x by
        simp [List.dlookup, Ne.symm hxy]] at hmem
      exact ih hmem
  | @capt Γ' c B' hΓ' _ _ ih =>
    by_cases hxy : x = c
    · subst hxy; simp at hmem
    · rw [show (⟨c, Binding.capt B'⟩ :: Γ').dlookup x = Γ'.dlookup x by
        simp [List.dlookup, Ne.symm hxy]] at hmem
      exact ih hmem

/-- Suffix of a well-formed environment is well-formed. -/
theorem EnvWf.of_append {Γ Δ : Env Var} (h : EnvWf (Γ ++ Δ)) : EnvWf Δ := by
  induction Γ with
  | nil => exact h
  | cons _ _ ih =>
    cases h with
    | ty htl _ _ => exact ih htl
    | sub htl _ _ => exact ih htl
    | capt htl _ _ => exact ih htl

/-- In a well-formed split environment `Γ ++ ⟨k, bk⟩ :: Δ`, `k ∉ Context.dom Δ`. -/
theorem EnvWf.notMem_dom_right {Γ Δ : Env Var} {k : Var} {bk : Binding Var}
    (h : EnvWf (Γ ++ ⟨k, bk⟩ :: Δ)) : k ∉ Context.dom Δ := by
  have hcons : EnvWf (⟨k, bk⟩ :: Δ) := EnvWf.of_append h
  cases hcons with
  | ty _ _ hk => exact hk
  | sub _ _ hk => exact hk
  | capt _ _ hk => exact hk

/-! ### Subcapturing and Bound Subtyping Definitions -/

/-- Subcapturing judgment `Γ ⊢ C₁ <: C₂` (`fig:all-typing`, `main.tex:1121-1146`). -/
inductive Subcapt : Env Var → CaptureSet Var → CaptureSet Var → Prop
  /-- Transitivity (`sc-trans`). -/
  | trans {Γ C₁ C₂ C₃} : Subcapt Γ C₁ C₂ → Subcapt Γ C₂ C₃ → Subcapt Γ C₁ C₃
  /-- Term-variable subcapturing (`sc-var`): `x : S ∧ C ∈ Γ ⟹ Γ ⊢ {x} <: C`. -/
  | var {Γ x S C} : EnvWf Γ → Binding.ty (.mk S C) ∈ Γ.dlookup x → Subcapt Γ {.tvar x} C
  /-- Capture-variable bound (`sc-bound`): `c <: C ∈ Γ ⟹ Γ ⊢ {c} <: C`. -/
  | bound {Γ c C} : EnvWf Γ → Binding.capt (.set C) ∈ Γ.dlookup c → Subcapt Γ {.cvar c} C
  /-- Subset inclusion (`sc-elem`): `C₁ ⊆ C₂ ⟹ Γ ⊢ C₁ <: C₂`. -/
  | elem {Γ C₁ C₂} : EnvWf Γ → C₁ ⊆ C₂ → C₂.Wf Γ → Subcapt Γ C₁ C₂
  /-- Union introduction on the left (`sc-set`). -/
  | set {Γ C₁ C₂ C} : Subcapt Γ C₁ C → Subcapt Γ C₂ C → Subcapt Γ (C₁ ∪ C₂) C

/-- Capture-bound subtyping `Γ ⊢ B₁ <: B₂` (`fig:all-typing`, `main.tex:1151`):
same as subcapturing on sets plus `Γ ⊢ B <: *`. -/
inductive SubBound : Env Var → CaptureBound Var → CaptureBound Var → Prop
  /-- Universal bound `*` is top (`Γ ⊢ B <: *`). -/
  | star {Γ B} : EnvWf Γ → B.Wf Γ → SubBound Γ B .star
  /-- Concrete capture-set bounds compare via `Subcapt`. -/
  | set {Γ C₁ C₂} : Subcapt Γ C₁ C₂ → SubBound Γ (.set C₁) (.set C₂)

/-! ### Basic Properties of `Subcapt` and `SubBound` -/

namespace Subcapt

/-- Every `Subcapt` derivation entails well-formedness of its context and both capture sets. -/
theorem wf {Γ : Env Var} {C₁ C₂ : CaptureSet Var} (h : Subcapt Γ C₁ C₂) :
    EnvWf Γ ∧ C₁.Wf Γ ∧ C₂.Wf Γ := by
  induction h with
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₁.2.1, ih₂.2.2⟩
  | var hΓ hmem =>
    exact ⟨hΓ, CaptureSet.wf_singleton_tvar hmem,
      (CaptType.wf_mk_iff.mp (hΓ.lookup_ty_wf hmem)).2⟩
  | bound hΓ hmem =>
    exact ⟨hΓ, CaptureSet.wf_singleton_cvar hmem, hΓ.lookup_capt_wf hmem⟩
  | elem hΓ hsub hC₂ => exact ⟨hΓ, CaptureSet.wf_subset hsub hC₂, hC₂⟩
  | set _ _ ih₁ ih₂ => exact ⟨ih₁.1, CaptureSet.wf_union ih₁.2.1 ih₂.2.1, ih₁.2.2⟩

theorem refl {Γ : Env Var} {C : CaptureSet Var} (hΓ : EnvWf Γ) (hC : C.Wf Γ) :
    Subcapt Γ C C :=
  .elem hΓ Finset.Subset.rfl hC

theorem empty {Γ : Env Var} {C : CaptureSet Var} (hΓ : EnvWf Γ) (hC : C.Wf Γ) :
    Subcapt Γ ∅ C :=
  .elem hΓ (Finset.empty_subset C) hC

theorem union_mono {Γ : Env Var} {C₁ C₂ D₁ D₂ : CaptureSet Var}
    (h₁ : Subcapt Γ C₁ D₁) (h₂ : Subcapt Γ C₂ D₂) :
    Subcapt Γ (C₁ ∪ C₂) (D₁ ∪ D₂) := by
  have hw₁ := h₁.wf
  have hw₂ := h₂.wf
  have hU := CaptureSet.wf_union hw₁.2.2 hw₂.2.2
  exact .set
    (.trans h₁ (.elem hw₁.1 Finset.subset_union_left hU))
    (.trans h₂ (.elem hw₁.1 Finset.subset_union_right hU))

theorem insert_mono {Γ : Env Var} {θ : Capture Var} {C₁ C₂ : CaptureSet Var}
    (hθ : θ.Wf Γ) (h : Subcapt Γ C₁ C₂) :
    Subcapt Γ (insert θ C₁) (insert θ C₂) := by
  rw [Finset.insert_eq, Finset.insert_eq]
  have hsing : ({θ} : CaptureSet Var).Wf Γ := by
    intro θ' h'; simp only [Finset.mem_singleton] at h'; subst h'; exact hθ
  exact union_mono (refl h.wf.1 hsing) h

theorem weaken_aux {Γ Δ Θ : Env Var} {C₁ C₂ : CaptureSet Var}
    (h : Subcapt (Γ ++ Θ) C₁ C₂) (hEnv : EnvWf (Γ ++ Δ ++ Θ)) :
    Subcapt (Γ ++ Δ ++ Θ) C₁ C₂ := by
  generalize heq : Γ ++ Θ = E at h
  induction h generalizing Γ with
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ hEnv heq) (ih₂ hEnv heq)
  | var _ hmem =>
    subst heq
    exact .var hEnv (dlookup_weaken hmem hEnv.nodupKeys)
  | bound _ hmem =>
    subst heq
    exact .bound hEnv (dlookup_weaken hmem hEnv.nodupKeys)
  | elem _ hsub hC₂ =>
    subst heq
    exact .elem hEnv hsub (CaptureSet.wf_mono_env hC₂ (envKindLe_weaken hEnv.nodupKeys))
  | set _ _ ih₁ ih₂ => exact .set (ih₁ hEnv heq) (ih₂ hEnv heq)

theorem weaken_head {Γ Δ : Env Var} {C₁ C₂ : CaptureSet Var}
    (h : Subcapt Δ C₁ C₂) (hEnv : EnvWf (Γ ++ Δ)) :
    Subcapt (Γ ++ Δ) C₁ C₂ := by
  simpa using weaken_aux (Γ := []) (Δ := Γ) (Θ := Δ) h (by simpa using hEnv)

theorem weaken_cons {Γ : Env Var} {x : Var} {b : Binding Var} {C₁ C₂ : CaptureSet Var}
    (h : Subcapt Γ C₁ C₂) (hEnv : EnvWf (⟨x, b⟩ :: Γ)) :
    Subcapt (⟨x, b⟩ :: Γ) C₁ C₂ :=
  weaken_head (Γ := [⟨x, b⟩]) h hEnv

/-! ### Narrowing for `Subcapt` -/

theorem narrow_ty {Γ Δ : Env Var} {x : Var} {S₁ S₂ : ShapeType Var}
    {C₁ C₂ A B : CaptureSet Var}
    (h : Subcapt (Γ ++ ⟨x, .ty (.mk S₂ C₂)⟩ :: Δ) A B)
    (hS₁ : S₁.Wf Δ) (hCsub : Subcapt Δ C₁ C₂) :
    Subcapt (Γ ++ ⟨x, .ty (.mk S₁ C₁)⟩ :: Δ) A B := by
  have hT₁ : (CaptType.mk S₁ C₁).Wf Δ := CaptType.wf_mk_iff.mpr ⟨hS₁, hCsub.wf.2.1⟩
  generalize heq : Γ ++ ⟨x, .ty (.mk S₂ C₂)⟩ :: Δ = E at h
  induction h generalizing Γ with
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ heq) (ih₂ heq)
  | @var z S C hE hmem =>
    subst heq
    have hE' := hE.narrow_ty hT₁
    rcases dlookup_append_cons_cases hE.nodupKeys hmem with ⟨rfl, hbind⟩ | ⟨_, hsub⟩
    · cases hbind
      have hx : Binding.ty (.mk S₁ C₁) ∈ (Γ ++ ⟨z, .ty (.mk S₁ C₁)⟩ :: Δ).dlookup z :=
        (List.mem_dlookup_iff hE'.nodupKeys).mpr (List.mem_append_right _ (List.mem_cons_self ..))
      have hweak : Subcapt (Γ ++ ⟨z, .ty (.mk S₁ C₁)⟩ :: Δ) C₁ C₂ := by
        have hw := weaken_head (Γ := Γ ++ [Sigma.mk z (Binding.ty (.mk S₁ C₁))]) hCsub
          (by simpa using hE')
        simpa using hw
      exact .trans (.var hE' hx) hweak
    · have hnd' : (Γ ++ [Sigma.mk x (Binding.ty (.mk S₁ C₁))] ++ Δ).NodupKeys := by
        simpa using hE'.nodupKeys
      exact .var hE' (by simpa using dlookup_weaken hsub hnd')
  | @bound c C hE hmem =>
    subst heq
    have hE' := hE.narrow_ty hT₁
    rcases dlookup_append_cons_cases hE.nodupKeys hmem with ⟨_, hbad⟩ | ⟨_, hsub⟩
    · cases hbad
    · have hnd' : (Γ ++ [Sigma.mk x (Binding.ty (.mk S₁ C₁))] ++ Δ).NodupKeys := by
        simpa using hE'.nodupKeys
      exact .bound hE' (by simpa using dlookup_weaken hsub hnd')
  | elem hE hsub hC₂ =>
    subst heq
    have hE' := hE.narrow_ty hT₁
    exact .elem hE' hsub (CaptureSet.wf_mono_env hC₂ (envKindLe_narrow_ty hE.nodupKeys))
  | set _ _ ih₁ ih₂ => exact .set (ih₁ heq) (ih₂ heq)

theorem narrow_sub {Γ Δ : Env Var} {X : Var} {S₁ S₂ : ShapeType Var}
    {A B : CaptureSet Var}
    (h : Subcapt (Γ ++ ⟨X, .sub S₂⟩ :: Δ) A B) (hS₁ : S₁.Wf Δ) :
    Subcapt (Γ ++ ⟨X, .sub S₁⟩ :: Δ) A B := by
  generalize heq : Γ ++ ⟨X, .sub S₂⟩ :: Δ = E at h
  induction h generalizing Γ with
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ heq) (ih₂ heq)
  | @var z S C hE hmem =>
    subst heq
    have hE' := hE.narrow_sub hS₁
    rcases dlookup_append_cons_cases hE.nodupKeys hmem with ⟨_, hbad⟩ | ⟨_, hsub⟩
    · cases hbad
    · have hnd' : (Γ ++ [Sigma.mk X (Binding.sub S₁)] ++ Δ).NodupKeys := by
        simpa using hE'.nodupKeys
      exact .var hE' (by simpa using dlookup_weaken hsub hnd')
  | @bound c C hE hmem =>
    subst heq
    have hE' := hE.narrow_sub hS₁
    rcases dlookup_append_cons_cases hE.nodupKeys hmem with ⟨_, hbad⟩ | ⟨_, hsub⟩
    · cases hbad
    · have hnd' : (Γ ++ [Sigma.mk X (Binding.sub S₁)] ++ Δ).NodupKeys := by
        simpa using hE'.nodupKeys
      exact .bound hE' (by simpa using dlookup_weaken hsub hnd')
  | elem hE hsub hC₂ =>
    subst heq
    have hE' := hE.narrow_sub hS₁
    exact .elem hE' hsub (CaptureSet.wf_mono_env hC₂ (envKindLe_narrow_sub hE.nodupKeys))
  | set _ _ ih₁ ih₂ => exact .set (ih₁ heq) (ih₂ heq)

theorem narrow_capt {Γ Δ : Env Var} {c : Var} {B₁ B₂ : CaptureBound Var}
    {A B : CaptureSet Var}
    (h : Subcapt (Γ ++ ⟨c, .capt B₂⟩ :: Δ) A B) (hB : SubBound Δ B₁ B₂) :
    Subcapt (Γ ++ ⟨c, .capt B₁⟩ :: Δ) A B := by
  have hB₁ : B₁.Wf Δ := by
    cases hB with
    | star _ hw => exact hw
    | set hsc => exact hsc.wf.2.1
  generalize heq : Γ ++ ⟨c, .capt B₂⟩ :: Δ = E at h
  induction h generalizing Γ with
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ heq) (ih₂ heq)
  | @var z S C hE hmem =>
    subst heq
    have hE' := hE.narrow_capt hB₁
    rcases dlookup_append_cons_cases hE.nodupKeys hmem with ⟨_, hbad⟩ | ⟨_, hsub⟩
    · cases hbad
    · have hnd' : (Γ ++ [Sigma.mk c (Binding.capt B₁)] ++ Δ).NodupKeys := by
        simpa using hE'.nodupKeys
      exact .var hE' (by simpa using dlookup_weaken hsub hnd')
  | @bound d C hE hmem =>
    subst heq
    have hE' := hE.narrow_capt hB₁
    rcases dlookup_append_cons_cases hE.nodupKeys hmem with ⟨rfl, hbind⟩ | ⟨_, hsub⟩
    · cases hbind
      cases hB with
      | @set C₁ _ hsc =>
        have hd : Binding.capt (.set C₁) ∈ (Γ ++ ⟨d, .capt (.set C₁)⟩ :: Δ).dlookup d :=
          (List.mem_dlookup_iff hE'.nodupKeys).mpr
            (List.mem_append_right _ (List.mem_cons_self ..))
        have hweak : Subcapt (Γ ++ ⟨d, .capt (.set C₁)⟩ :: Δ) C₁ C := by
          have hw := weaken_head (Γ := Γ ++ [Sigma.mk d (Binding.capt (.set C₁))]) hsc
            (by simpa using hE')
          simpa using hw
        exact .trans (.bound hE' hd) hweak
    · have hnd' : (Γ ++ [Sigma.mk c (Binding.capt B₁)] ++ Δ).NodupKeys := by
        simpa using hE'.nodupKeys
      exact .bound hE' (by simpa using dlookup_weaken hsub hnd')
  | elem hE hsub hC₂ =>
    subst heq
    have hE' := hE.narrow_capt hB₁
    exact .elem hE' hsub (CaptureSet.wf_mono_env hC₂ (envKindLe_narrow_capt hE.nodupKeys))
  | set _ _ ih₁ ih₂ => exact .set (ih₁ heq) (ih₂ heq)

/-! ### Substitution Preservation for `Subcapt` -/

theorem substTmVar {Γ Δ : Env Var} {x y : Var} {Sₓ : ShapeType Var} {Cₓ : CaptureSet Var}
    {Tᵧ : CaptType Var} {A B : CaptureSet Var}
    (h : Subcapt (Γ ++ ⟨x, .ty (.mk Sₓ Cₓ)⟩ :: Δ) A B)
    (hy : Binding.ty Tᵧ ∈ Δ.dlookup y) (hsub : Subcapt Δ {.tvar y} Cₓ) :
    Subcapt (Context.mapVal (·.substTmVar x y) Γ ++ Δ) (A.substTmVar x y) (B.substTmVar x y) := by
  generalize heq : Γ ++ ⟨x, .ty (.mk Sₓ Cₓ)⟩ :: Δ = E at h
  induction h generalizing Γ with
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ heq) (ih₂ heq)
  | @var z S C hE hmem =>
    subst heq
    have hE' := hE.substTmVar hy
    have hxΔ : x ∉ Context.dom Δ := hE.notMem_dom_right
    simp only [CaptureSet.substTmVar_singleton_tvar]
    by_cases hzx : z = x
    · subst hzx
      simp only [↓reduceIte]
      rcases dlookup_append_cons_cases hE.nodupKeys hmem with ⟨_, hbind⟩ | ⟨hne, _⟩
      · cases hbind
        have hCwf : Cₓ.Wf Δ := hsub.wf.2.2
        rw [CaptureSet.substTmVar_of_notMem_fvTm (CaptureSet.notMem_fv_of_wf hCwf hxΔ).1]
        exact weaken_head hsub hE'
      · exact absurd rfl hne
    · simp only [hzx, ↓reduceIte]
      rcases dlookup_mapVal_append_of_ne (f := (·.substTmVar x y)) hE.nodupKeys hmem hzx with
        ⟨hmap, _⟩ | ⟨hmap, hΔ⟩
      · exact .var hE' hmap
      · have hΔwf : EnvWf Δ := EnvWf.of_append hE |>.of_append (Γ := [⟨x, .ty (.mk Sₓ Cₓ)⟩])
        have hCwf : C.Wf Δ := (CaptType.wf_mk_iff.mp (hΔwf.lookup_ty_wf hΔ)).2
        rw [CaptureSet.substTmVar_of_notMem_fvTm (CaptureSet.notMem_fv_of_wf hCwf hxΔ).1]
        exact .var hE' hmap
  | @bound c C hE hmem =>
    subst heq
    have hE' := hE.substTmVar hy
    have hxΔ : x ∉ Context.dom Δ := hE.notMem_dom_right
    have hne : c ≠ x := by
      intro heq'; subst heq'
      rcases dlookup_append_cons_cases hE.nodupKeys hmem with ⟨_, hbad⟩ | ⟨hn, _⟩
      · cases hbad
      · exact hn rfl
    simp only [CaptureSet.substTmVar_singleton_cvar]
    rcases dlookup_mapVal_append_of_ne (f := (·.substTmVar x y)) hE.nodupKeys hmem hne with
      ⟨hmap, _⟩ | ⟨hmap, hΔ⟩
    · exact .bound hE' hmap
    · have hΔwf : EnvWf Δ := EnvWf.of_append hE |>.of_append (Γ := [⟨x, .ty (.mk Sₓ Cₓ)⟩])
      have hCwf : C.Wf Δ := hΔwf.lookup_capt_wf hΔ
      rw [CaptureSet.substTmVar_of_notMem_fvTm (CaptureSet.notMem_fv_of_wf hCwf hxΔ).1]
      exact .bound hE' hmap
  | elem hE hinc hC₂ =>
    subst heq
    have hE' := hE.substTmVar hy
    exact .elem hE' (CaptureSet.substTmVar_mono hinc x y)
      (CaptureSet.wf_substTmVar hE.nodupKeys hC₂ hy)
  | set _ _ ih₁ ih₂ =>
    rw [CaptureSet.substTmVar_union]
    exact .set (ih₁ heq) (ih₂ heq)

theorem substTy {Γ Δ : Env Var} {X : Var} {Sₓ S₀ : ShapeType Var} {A B : CaptureSet Var}
    (h : Subcapt (Γ ++ ⟨X, .sub Sₓ⟩ :: Δ) A B) (hS₀ : S₀.Wf Δ) :
    Subcapt (Context.mapVal (·.substTy X S₀) Γ ++ Δ) A B := by
  generalize heq : Γ ++ ⟨X, .sub Sₓ⟩ :: Δ = E at h
  induction h generalizing Γ with
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ heq) (ih₂ heq)
  | @var z S C hE hmem =>
    subst heq
    have hE' := hE.substTy hS₀
    have hne : z ≠ X := by
      intro heq'; subst heq'
      rcases dlookup_append_cons_cases hE.nodupKeys hmem with ⟨_, hbad⟩ | ⟨hn, _⟩
      · cases hbad
      · exact hn rfl
    rcases dlookup_mapVal_append_of_ne (f := (·.substTy X S₀)) hE.nodupKeys hmem hne with
      ⟨hmap, _⟩ | ⟨hmap, _⟩
    · exact .var hE' hmap
    · exact .var hE' hmap
  | @bound c C hE hmem =>
    subst heq
    have hE' := hE.substTy hS₀
    have hne : c ≠ X := by
      intro heq'; subst heq'
      rcases dlookup_append_cons_cases hE.nodupKeys hmem with ⟨_, hbad⟩ | ⟨hn, _⟩
      · cases hbad
      · exact hn rfl
    rcases dlookup_mapVal_append_of_ne (f := (·.substTy X S₀)) hE.nodupKeys hmem hne with
      ⟨hmap, _⟩ | ⟨hmap, _⟩
    · exact .bound hE' hmap
    · exact .bound hE' hmap
  | elem hE hinc hC₂ =>
    subst heq
    exact .elem (hE.substTy hS₀) hinc (CaptureSet.wf_substTy hE.nodupKeys hC₂)
  | set _ _ ih₁ ih₂ => exact .set (ih₁ heq) (ih₂ heq)

theorem substCapt {Γ Δ : Env Var} {c : Var} {B_c : CaptureBound Var}
    {C₀ A B : CaptureSet Var}
    (h : Subcapt (Γ ++ ⟨c, .capt B_c⟩ :: Δ) A B) (hB : SubBound Δ (.set C₀) B_c) :
    Subcapt (Context.mapVal (·.substCapt c C₀) Γ ++ Δ) (A.substCapt c C₀) (B.substCapt c C₀) := by
  have hC₀ : C₀.Wf Δ := by
    cases hB with
    | star _ hw => exact hw
    | set hsc => exact hsc.wf.2.1
  generalize heq : Γ ++ ⟨c, .capt B_c⟩ :: Δ = E at h
  induction h generalizing Γ with
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ heq) (ih₂ heq)
  | @var z S C hE hmem =>
    subst heq
    have hE' := hE.substCapt hC₀
    have hcΔ : c ∉ Context.dom Δ := hE.notMem_dom_right
    have hne : z ≠ c := by
      intro heq'; subst heq'
      rcases dlookup_append_cons_cases hE.nodupKeys hmem with ⟨_, hbad⟩ | ⟨hn, _⟩
      · cases hbad
      · exact hn rfl
    simp only [CaptureSet.substCapt_singleton_tvar]
    rcases dlookup_mapVal_append_of_ne (f := (·.substCapt c C₀)) hE.nodupKeys hmem hne with
      ⟨hmap, _⟩ | ⟨hmap, hΔ⟩
    · exact .var hE' hmap
    · have hΔwf : EnvWf Δ := EnvWf.of_append hE |>.of_append (Γ := [⟨c, .capt B_c⟩])
      have hCwf : C.Wf Δ := (CaptType.wf_mk_iff.mp (hΔwf.lookup_ty_wf hΔ)).2
      rw [CaptureSet.substCapt_of_notMem_fvCapt (CaptureSet.notMem_fv_of_wf hCwf hcΔ).2]
      exact .var hE' hmap
  | @bound d C hE hmem =>
    subst heq
    have hE' := hE.substCapt hC₀
    have hcΔ : c ∉ Context.dom Δ := hE.notMem_dom_right
    simp only [CaptureSet.substCapt_singleton_cvar]
    by_cases hdc : d = c
    · subst hdc
      simp only [↓reduceIte]
      rcases dlookup_append_cons_cases hE.nodupKeys hmem with ⟨_, hbind⟩ | ⟨hne, _⟩
      · cases hbind
        cases hB with
        | set hsc =>
          have hCwf : C.Wf Δ := hsc.wf.2.2
          rw [CaptureSet.substCapt_of_notMem_fvCapt (CaptureSet.notMem_fv_of_wf hCwf hcΔ).2]
          exact weaken_head hsc hE'
      · exact absurd rfl hne
    · simp only [hdc, ↓reduceIte]
      rcases dlookup_mapVal_append_of_ne (f := (·.substCapt c C₀)) hE.nodupKeys hmem hdc with
        ⟨hmap, _⟩ | ⟨hmap, hΔ⟩
      · exact .bound hE' hmap
      · have hΔwf : EnvWf Δ := EnvWf.of_append hE |>.of_append (Γ := [⟨c, .capt B_c⟩])
        have hCwf : C.Wf Δ := hΔwf.lookup_capt_wf hΔ
        rw [CaptureSet.substCapt_of_notMem_fvCapt (CaptureSet.notMem_fv_of_wf hCwf hcΔ).2]
        exact .bound hE' hmap
  | elem hE hinc hC₂ =>
    subst heq
    exact .elem (hE.substCapt hC₀) (CaptureSet.substCapt_mono hinc c C₀)
      (CaptureSet.wf_substCapt hE.nodupKeys hC₂ hC₀)
  | set _ _ ih₁ ih₂ =>
    rw [CaptureSet.substCapt_union]
    exact .set (ih₁ heq) (ih₂ heq)

/-! ### Variable-Expansion Inversion (`Subcapt.elim_tvar`) -/

private def expandTvar (x : Var) (Cₓ A : CaptureSet Var) : CaptureSet Var :=
  if Capture.tvar x ∈ A then A.erase (.tvar x) ∪ Cₓ else A

private theorem expandTvar_wf {Γ : Env Var} {x : Var} {Cₓ A : CaptureSet Var}
    (hCₓ : Cₓ.Wf Γ) (hA : A.Wf Γ) : (expandTvar x Cₓ A).Wf Γ := by
  unfold expandTvar
  split_ifs
  · exact CaptureSet.wf_union (CaptureSet.wf_subset (Finset.erase_subset ..) hA) hCₓ
  · exact hA

private theorem expandTvar_mono {x : Var} {Cₓ A B : CaptureSet Var} (h : A ⊆ B) :
    expandTvar x Cₓ A ⊆ expandTvar x Cₓ B := by
  unfold expandTvar
  split_ifs with hA hB
  · exact Finset.union_subset_union_left (Finset.erase_subset_erase _ h)
  · exact absurd (h hA) hB
  · intro θ hθ
    have hne : θ ≠ .tvar x := fun heq => hA (heq ▸ hθ)
    exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, h hθ⟩)
  · exact h

private theorem expandTvar_union_subset {x : Var} {Cₓ A₁ A₂ : CaptureSet Var} :
    expandTvar x Cₓ (A₁ ∪ A₂) ⊆ expandTvar x Cₓ A₁ ∪ expandTvar x Cₓ A₂ := by
  intro θ hθ
  unfold expandTvar at hθ ⊢
  split_ifs at hθ with hU
  · rcases Finset.mem_union.mp hθ with her | hC
    · rw [Finset.mem_erase, Finset.mem_union] at her
      rcases her.2 with h₁ | h₂
      · refine Finset.mem_union_left _ ?_
        split_ifs
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨her.1, h₁⟩)
        · exact h₁
      · refine Finset.mem_union_right _ ?_
        split_ifs
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨her.1, h₂⟩)
        · exact h₂
    · rcases Finset.mem_union.mp hU with h₁ | h₂
      · refine Finset.mem_union_left _ ?_
        simp only [h₁, ↓reduceIte]; exact Finset.mem_union_right _ hC
      · refine Finset.mem_union_right _ ?_
        simp only [h₂, ↓reduceIte]; exact Finset.mem_union_right _ hC
  · rcases Finset.mem_union.mp hθ with h₁ | h₂
    · have hn₁ : Capture.tvar x ∉ A₁ := fun h => hU (Finset.mem_union_left _ h)
      refine Finset.mem_union_left _ ?_; simp [hn₁, h₁]
    · have hn₂ : Capture.tvar x ∉ A₂ := fun h => hU (Finset.mem_union_right _ h)
      refine Finset.mem_union_right _ ?_; simp [hn₂, h₂]

private theorem subcapt_expandTvar_right {Γ : Env Var} {x : Var} {S : ShapeType Var}
    {Cₓ A : CaptureSet Var} (hΓ : EnvWf Γ) (hx : Binding.ty (.mk S Cₓ) ∈ Γ.dlookup x)
    (hA : A.Wf Γ) : Subcapt Γ A (expandTvar x Cₓ A) := by
  have hCₓ : Cₓ.Wf Γ := (CaptType.wf_mk_iff.mp (hΓ.lookup_ty_wf hx)).2
  unfold expandTvar
  split_ifs with hmem
  · have hdecomp : A = A.erase (.tvar x) ∪ {.tvar x} := by
      ext θ
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · intro h; by_cases hθ : θ = .tvar x <;> simp [hθ, h]
      · rintro (⟨_, h⟩ | rfl) <;> assumption
    conv_lhs => rw [hdecomp]
    exact union_mono (refl hΓ (CaptureSet.wf_subset (Finset.erase_subset ..) hA)) (.var hΓ hx)
  · exact refl hΓ hA

private theorem subcapt_expandTvar {Γ : Env Var} {x : Var} {S : ShapeType Var}
    {Cₓ A B : CaptureSet Var} (hx : Binding.ty (.mk S Cₓ) ∈ Γ.dlookup x)
    (h : Subcapt Γ A B) : Subcapt Γ (expandTvar x Cₓ A) (expandTvar x Cₓ B) := by
  have hΓ := h.wf.1
  have hCₓ : Cₓ.Wf Γ := (CaptType.wf_mk_iff.mp (hΓ.lookup_ty_wf hx)).2
  have hxnot : Capture.tvar x ∉ Cₓ := by
    have hfv := hΓ.lookup_ty_notMem_self hx
    intro hm
    exact hfv (Finset.mem_union_right _ (CaptureSet.mem_fvTm_iff.mpr hm))
  induction h with
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | @var z S' C' hΓ' hmem =>
    have hC' : C'.Wf Γ := (CaptType.wf_mk_iff.mp (hΓ'.lookup_ty_wf hmem)).2
    by_cases hzx : z = x
    · subst hzx
      rw [Option.mem_def] at hx hmem
      rw [hx] at hmem
      cases Option.some.inj hmem
      have hleft : expandTvar z Cₓ {.tvar z} = Cₓ := by
        simp [expandTvar]
      have hright : expandTvar z Cₓ Cₓ = Cₓ := by
        simp [expandTvar, hxnot]
      rw [hleft, hright]
      exact refl hΓ' hCₓ
    · have hleft : expandTvar x Cₓ {.tvar z} = {.tvar z} := by
        simp [expandTvar, Ne.symm hzx]
      rw [hleft]
      exact .trans (.var hΓ' hmem) (subcapt_expandTvar_right hΓ' hx hC')
  | @bound c C' hΓ' hmem =>
    have hC' : C'.Wf Γ := hΓ'.lookup_capt_wf hmem
    have hleft : expandTvar x Cₓ {.cvar c} = {.cvar c} := by
      simp [expandTvar]
    rw [hleft]
    exact .trans (.bound hΓ' hmem) (subcapt_expandTvar_right hΓ' hx hC')
  | elem hΓ' hsub hB =>
    exact .elem hΓ' (expandTvar_mono hsub) (expandTvar_wf hCₓ hB)
  | @set A₁ A₂ B h₁ h₂ ih₁ ih₂ =>
    have hUwf : (expandTvar x Cₓ A₁ ∪ expandTvar x Cₓ A₂).Wf Γ :=
      CaptureSet.wf_union (expandTvar_wf hCₓ h₁.wf.2.1) (expandTvar_wf hCₓ h₂.wf.2.1)
    exact .trans (.elem hΓ expandTvar_union_subset hUwf) (.set ih₁ ih₂)

/-- Capture-unfolding inversion: if `Γ ⊢ {x} <: D` where `x : S ∧ Cₓ ∈ Γ` and `x ∉ D`, then
`Γ ⊢ Cₓ <: D`. -/
theorem elim_tvar {Γ : Env Var} {x : Var} {S : ShapeType Var} {Cₓ D : CaptureSet Var}
    (hx : Binding.ty (.mk S Cₓ) ∈ Γ.dlookup x) (hsub : Subcapt Γ {.tvar x} D)
    (hnot : Capture.tvar x ∉ D) : Subcapt Γ Cₓ D := by
  have hexp := subcapt_expandTvar hx hsub
  have hleft : expandTvar x Cₓ {.tvar x} = Cₓ := by simp [expandTvar]
  have hright : expandTvar x Cₓ D = D := by simp [expandTvar, hnot]
  rwa [hleft, hright] at hexp

end Subcapt

/-! ### Properties of `SubBound` -/

namespace SubBound

theorem wf {Γ : Env Var} {B₁ B₂ : CaptureBound Var} (h : SubBound Γ B₁ B₂) :
    EnvWf Γ ∧ B₁.Wf Γ ∧ B₂.Wf Γ := by
  cases h with
  | star hΓ hB => exact ⟨hΓ, hB, trivial⟩
  | set hsc => exact ⟨hsc.wf.1, hsc.wf.2.1, hsc.wf.2.2⟩

theorem refl {Γ : Env Var} {B : CaptureBound Var} (hΓ : EnvWf Γ) (hB : B.Wf Γ) :
    SubBound Γ B B := by
  cases B with
  | star => exact .star hΓ trivial
  | set C => exact .set (.refl hΓ hB)

theorem trans {Γ : Env Var} {B₁ B₂ B₃ : CaptureBound Var}
    (h₁ : SubBound Γ B₁ B₂) (h₂ : SubBound Γ B₂ B₃) : SubBound Γ B₁ B₃ := by
  cases h₂ with
  | star hΓ _ => exact .star hΓ h₁.wf.2.1
  | set hsc₂ =>
    cases h₁ with
    | set hsc₁ => exact .set (.trans hsc₁ hsc₂)

theorem weaken_aux {Γ Δ Θ : Env Var} {B₁ B₂ : CaptureBound Var}
    (h : SubBound (Γ ++ Θ) B₁ B₂) (hEnv : EnvWf (Γ ++ Δ ++ Θ)) :
    SubBound (Γ ++ Δ ++ Θ) B₁ B₂ := by
  cases h with
  | star _ hB =>
    exact .star hEnv (CaptureBound.wf_mono_env hB (envKindLe_weaken hEnv.nodupKeys))
  | set hsc => exact .set (hsc.weaken_aux hEnv)

theorem weaken_head {Γ Δ : Env Var} {B₁ B₂ : CaptureBound Var}
    (h : SubBound Δ B₁ B₂) (hEnv : EnvWf (Γ ++ Δ)) : SubBound (Γ ++ Δ) B₁ B₂ := by
  simpa using weaken_aux (Γ := []) (Δ := Γ) (Θ := Δ) h (by simpa using hEnv)

theorem narrow_ty {Γ Δ : Env Var} {x : Var} {S₁ S₂ : ShapeType Var}
    {C₁ C₂ : CaptureSet Var} {B₁ B₂ : CaptureBound Var}
    (h : SubBound (Γ ++ ⟨x, .ty (.mk S₂ C₂)⟩ :: Δ) B₁ B₂)
    (hS₁ : S₁.Wf Δ) (hCsub : Subcapt Δ C₁ C₂) :
    SubBound (Γ ++ ⟨x, .ty (.mk S₁ C₁)⟩ :: Δ) B₁ B₂ := by
  have hT₁ : (CaptType.mk S₁ C₁).Wf Δ := CaptType.wf_mk_iff.mpr ⟨hS₁, hCsub.wf.2.1⟩
  cases h with
  | star hE hB =>
    exact .star (hE.narrow_ty hT₁)
      (CaptureBound.wf_mono_env hB (envKindLe_narrow_ty hE.nodupKeys))
  | set hsc => exact .set (hsc.narrow_ty hS₁ hCsub)

theorem narrow_sub {Γ Δ : Env Var} {X : Var} {S₁ S₂ : ShapeType Var}
    {B₁ B₂ : CaptureBound Var}
    (h : SubBound (Γ ++ ⟨X, .sub S₂⟩ :: Δ) B₁ B₂) (hS₁ : S₁.Wf Δ) :
    SubBound (Γ ++ ⟨X, .sub S₁⟩ :: Δ) B₁ B₂ := by
  cases h with
  | star hE hB =>
    exact .star (hE.narrow_sub hS₁)
      (CaptureBound.wf_mono_env hB (envKindLe_narrow_sub hE.nodupKeys))
  | set hsc => exact .set (hsc.narrow_sub hS₁)

theorem narrow_capt {Γ Δ : Env Var} {c : Var} {B₁' B₂' B₁ B₂ : CaptureBound Var}
    (h : SubBound (Γ ++ ⟨c, .capt B₂'⟩ :: Δ) B₁ B₂) (hB' : SubBound Δ B₁' B₂') :
    SubBound (Γ ++ ⟨c, .capt B₁'⟩ :: Δ) B₁ B₂ := by
  cases h with
  | star hE hB =>
    exact .star (hE.narrow_capt hB'.wf.2.1)
      (CaptureBound.wf_mono_env hB (envKindLe_narrow_capt hE.nodupKeys))
  | set hsc => exact .set (hsc.narrow_capt hB')

theorem substTmVar {Γ Δ : Env Var} {x y : Var} {Sₓ : ShapeType Var} {Cₓ : CaptureSet Var}
    {Tᵧ : CaptType Var} {B₁ B₂ : CaptureBound Var}
    (h : SubBound (Γ ++ ⟨x, .ty (.mk Sₓ Cₓ)⟩ :: Δ) B₁ B₂)
    (hy : Binding.ty Tᵧ ∈ Δ.dlookup y) (hsub : Subcapt Δ {.tvar y} Cₓ) :
    SubBound (Context.mapVal (·.substTmVar x y) Γ ++ Δ)
      (B₁.substTmVar x y) (B₂.substTmVar x y) := by
  cases h with
  | star hE hB =>
    exact .star (hE.substTmVar hy) (CaptureBound.wf_substTmVar hE.nodupKeys hB hy)
  | set hsc => exact .set (hsc.substTmVar hy hsub)

theorem substTy {Γ Δ : Env Var} {X : Var} {Sₓ S₀ : ShapeType Var}
    {B₁ B₂ : CaptureBound Var}
    (h : SubBound (Γ ++ ⟨X, .sub Sₓ⟩ :: Δ) B₁ B₂) (hS₀ : S₀.Wf Δ) :
    SubBound (Context.mapVal (·.substTy X S₀) Γ ++ Δ) B₁ B₂ := by
  cases h with
  | star hE hB => exact .star (hE.substTy hS₀) (CaptureBound.wf_substTy hE.nodupKeys hB)
  | set hsc => exact .set (hsc.substTy hS₀)

theorem substCapt {Γ Δ : Env Var} {c : Var} {B_c : CaptureBound Var}
    {C₀ : CaptureSet Var} {B₁ B₂ : CaptureBound Var}
    (h : SubBound (Γ ++ ⟨c, .capt B_c⟩ :: Δ) B₁ B₂) (hB : SubBound Δ (.set C₀) B_c) :
    SubBound (Context.mapVal (·.substCapt c C₀) Γ ++ Δ)
      (B₁.substCapt c C₀) (B₂.substCapt c C₀) := by
  have hC₀ : C₀.Wf Δ := hB.wf.2.1
  cases h with
  | star hE hB₁ =>
    exact .star (hE.substCapt hC₀) (CaptureBound.wf_substCapt hE.nodupKeys hB₁ hC₀)
  | set hsc => exact .set (hsc.substCapt hB)

end SubBound

end Papers.arxiv_2601_03768
