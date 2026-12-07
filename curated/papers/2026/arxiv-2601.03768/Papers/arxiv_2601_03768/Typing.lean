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

public import Papers.arxiv_2601_03768.Subtyping

/-!
# System Capless: Typing Judgment and Metatheory

This module formalizes the typing judgment `C; Γ ⊢ t : E` of System Capless (`fig:all-typing`,
`main.tex:1059-1117`) with all eleven typing rules (`var`, `pack`, `sub`, `abs`, `app`, `tabs`,
`tapp`, `cabs`, `capp`, `let`, `let-e`).

## Main definitions

* `Typing`: capture-tracked typing judgment `C; Γ ⊢ t : E`.

## Main results

* Regularity (`Typing.wf`), weakening (`Typing.weaken_eq`, `Typing.weaken_head`,
  `Typing.weaken_cons`), narrowing (`Typing.narrow_ty_eq`, `Typing.narrow_sub_eq`,
  `Typing.narrow_capt_eq`), and substitution preservation (`Typing.substTmVar`,
  `Typing.substTy`, `Typing.substCapt`).
* Value purity (`Typing.value_empty_use`), typing inversion lemmas (`var_inv`, `abs_inv`,
  `tabs_inv`, `cabs_inv`, `pack_inv`, `app_inv`, `tapp_inv`, `capp_inv`, `letin_inv`,
  `unpack_inv`), and canonical forms (`canonical_form_fun`, `canonical_form_tfun`,
  `canonical_form_cfun`, `canonical_form_exist`).
-/

public section

namespace Papers.arxiv_2601_03768

open Cslib Cslib.LambdaCalculus.LocallyNameless

universe u

variable {Var : Type u} [DecidableEq Var]

/-! ### Typing Judgment -/

/-- Typing judgment `C; Γ ⊢ t : E` of System Capless (`fig:all-typing`, `main.tex:1059-1117`). -/
inductive Typing : CaptureSet Var → Env Var → Term Var → ExistType Var → Prop
  /-- Variable rule (`var`): `x : S ∧ C ∈ Γ ⟹ {x}; Γ ⊢ x : S ∧ {x}`. -/
  | var {Γ x S C} :
      EnvWf Γ → Binding.ty (.mk S C) ∈ Γ.dlookup x →
      Typing {.tvar x} Γ (.var (.fvar x)) (.ty (.mk S {.tvar x}))
  /-- Existential packing (`pack`): `C'; Γ ⊢ x : [c := C]T ⟹ ∅; Γ ⊢ ⟨C, x⟩ : ∃ c. T`. -/
  | pack {C C' Γ x T} :
      C.Wf Γ → (ExistType.ex T).Wf Γ →
      Typing C' Γ (.var (.fvar x)) (.ty (T.openCapt 0 C)) →
      Typing ∅ Γ (.pack C (.fvar x)) (.ex T)
  /-- Subsumption (`sub`): widens both type and use-set. -/
  | sub {C C' Γ t E F} :
      Typing C Γ t E → SubExist Γ E F → Subcapt Γ C C' →
      Typing C' Γ t F
  /-- Term abstraction (`abs`): cofinite locally nameless form of `C \ x`. -/
  | abs {C Γ T t E} (L : Finset Var) :
      T.Wf Γ → C.Wf Γ →
      (∀ x ∉ L,
        Typing (insert (.tvar x) C) (⟨x, .ty T⟩ :: Γ) (t.openTmVar 0 x) (E.openTmVar 0 x)) →
      Typing ∅ Γ (.abs T t) (.ty (.mk (.allTerm T E) C))
  /-- Term application (`app`): `C'; Γ ⊢ x : (∀(z : T) E) ∧ C` and `C'; Γ ⊢ y : T`. -/
  | app {C C' Γ x y T E} :
      Typing C' Γ (.var (.fvar x)) (.ty (.mk (.allTerm T E) C)) →
      Typing C' Γ (.var (.fvar y)) (.ty T) →
      Typing C' Γ (.app (.fvar x) (.fvar y)) (E.openTmVar 0 y)
  /-- Type abstraction (`tabs`). -/
  | tabs {C Γ S t E} (L : Finset Var) :
      S.Wf Γ → C.Wf Γ →
      (∀ X ∉ L, Typing C (⟨X, .sub S⟩ :: Γ) (t.openTyVar 0 X) (E.openTyVar 0 X)) →
      Typing ∅ Γ (.tabs S t) (.ty (.mk (.allType S E) C))
  /-- Type application (`tapp`). -/
  | tapp {C C' Γ x S E} :
      Typing C' Γ (.var (.fvar x)) (.ty (.mk (.allType S E) C)) →
      Typing C' Γ (.tapp (.fvar x) S) (E.openTy 0 S)
  /-- Capture abstraction (`cabs`). -/
  | cabs {C Γ B t E} (L : Finset Var) :
      B.Wf Γ → C.Wf Γ →
      (∀ c ∉ L, Typing C (⟨c, .capt B⟩ :: Γ) (t.openCaptVar 0 c) (E.openCaptVar 0 c)) →
      Typing ∅ Γ (.cabs B t) (.ty (.mk (.allCapt B E) C))
  /-- Capture application (`capp`). -/
  | capp {C C' Γ x D E} :
      Typing C' Γ (.var (.fvar x)) (.ty (.mk (.allCapt (.set D) E) C)) →
      Typing C' Γ (.capp (.fvar x) D) (E.openCapt 0 D)
  /-- Let-binding (`let`). -/
  | letin {C Γ t u T E} (L : Finset Var) :
      Typing C Γ t (.ty T) →
      (∀ x ∉ L, Typing C (⟨x, .ty T⟩ :: Γ) (u.openTmVar 0 x) E) →
      E.Wf Γ →
      Typing C Γ (.letin t u) E
  /-- Existential unpack (`let-e`). -/
  | unpack {C Γ t u T F} (L : Finset Var) :
      Typing C Γ t (.ex T) →
      (∀ c ∉ L, ∀ x ∉ insert c L,
        Typing C (⟨x, .ty (T.openCaptVar 0 c)⟩ :: ⟨c, .capt .star⟩ :: Γ)
          ((u.openCaptVar 0 c).openTmVar 0 x) F) →
      F.Wf Γ →
      Typing C Γ (.unpack t u) F

/-! ### Auxiliary Capture-Set Substitution Identities -/

private theorem captureSet_substTmVar_empty (x y : Var) :
    (∅ : CaptureSet Var).substTmVar x y = ∅ := by
  simp

private theorem captureSet_substCapt_empty (c : Var) (C₀ : CaptureSet Var) :
    (∅ : CaptureSet Var).substCapt c C₀ = ∅ := by
  simp

private theorem captureSet_substTmVar_insert_tvar {z x y : Var} {C : CaptureSet Var}
    (hne : z ≠ x) :
    (insert (.tvar z) C).substTmVar x y = insert (.tvar z) (C.substTmVar x y) := by
  simp [hne]

private theorem captureSet_substCapt_insert_tvar {z c : Var} {C C₀ : CaptureSet Var} :
    (insert (.tvar z) C).substCapt c C₀ = insert (.tvar z) (C.substCapt c C₀) :=
  CaptureSet.substCapt_insert_tvar z C c C₀

private theorem captureSet_substTmVar_singleton_tvar (z x y : Var) :
    ({Capture.tvar z} : CaptureSet Var).substTmVar x y =
      {Capture.tvar (if z = x then y else z)} := by
  by_cases h : z = x <;> simp [h]

private theorem captureSet_substTmVar_singleton_cvar (c x y : Var) :
    ({Capture.cvar c} : CaptureSet Var).substTmVar x y = {Capture.cvar c} := by
  simp

private theorem captureSet_substCapt_singleton_tvar (z c : Var) (C₀ : CaptureSet Var) :
    ({Capture.tvar z} : CaptureSet Var).substCapt c C₀ = {Capture.tvar z} := by
  simp

private theorem captureSet_substCapt_singleton_cvar_ne {d c : Var} {C₀ : CaptureSet Var}
    (hne : d ≠ c) :
    ({Capture.cvar d} : CaptureSet Var).substCapt c C₀ = {Capture.cvar d} := by
  simp [hne]

private theorem envWf_of_cons {Γ : Env Var} {x : Var} {b : Binding Var}
    (h : EnvWf (⟨x, b⟩ :: Γ)) : EnvWf Γ := by
  cases h <;> assumption

/-! ### Variable Membership, Value Purity, and Regularity -/

/-- Any typed free variable must have a term binding in the context. -/
theorem Typing.var_mem {C : CaptureSet Var} {Γ : Env Var} {x : Var} {E : ExistType Var}
    (h : Typing C Γ (.var (.fvar x)) E) :
    ∃ T, Binding.ty T ∈ Γ.dlookup x := by
  generalize heq : Term.var (.fvar x) = t at h
  induction h with
  | var _ hmem => cases heq; exact ⟨_, hmem⟩
  | sub _ _ _ ih => exact ih heq
  | pack | abs | app | tabs | tapp | cabs | capp | letin | unpack => cases heq

/-- Every well-typed value can be typed under the empty use-set. -/
theorem Typing.value_empty_use {C : CaptureSet Var} {Γ : Env Var} {v : Term Var}
    {E : ExistType Var} (h : Typing C Γ v E) (hv : v.IsVal) :
    Typing ∅ Γ v E := by
  induction h with
  | pack hC hE hx => exact .pack hC hE hx
  | abs L hT hC hbody => exact .abs L hT hC hbody
  | tabs L hS hC hbody => exact .tabs L hS hC hbody
  | cabs L hB hC hbody => exact .cabs L hB hC hbody
  | sub _ hsub hC ih =>
    exact .sub (ih hv) hsub (Subcapt.empty hC.wf.1 (CaptureSet.wf_empty _))
  | var | app | tapp | capp | letin | unpack => cases hv

section WithFresh

variable [HasFresh Var]

/-- Regularity: every typing derivation establishes well-formedness of context, use-set,
term local closure, and type. -/
theorem Typing.wf {C : CaptureSet Var} {Γ : Env Var} {t : Term Var} {E : ExistType Var}
    (h : Typing C Γ t E) :
    EnvWf Γ ∧ C.Wf Γ ∧ t.LC ∧ E.Wf Γ := by
  induction h with
  | @var Γ' x S C hΓ hmem =>
    have hx : ({Capture.tvar x} : CaptureSet Var).Wf Γ' :=
      CaptureSet.wf_singleton_tvar hmem
    exact ⟨hΓ, hx, trivial, CaptType.wf_mk_iff.mpr ⟨(CaptType.wf_mk_iff.mp
      (hΓ.lookup_ty_wf hmem)).1, hx⟩⟩
  | pack hC hE _ ih =>
    exact ⟨ih.1, CaptureSet.wf_empty _, ⟨CaptureSet.wf_lc hC, trivial⟩, hE⟩
  | sub _ hsub hC ih =>
    exact ⟨ih.1, hC.wf.2.2, ih.2.2.1, (SubExist.wf hsub).2.2⟩
  | @abs C Γ T t E L hT hC _ ih =>
    obtain ⟨x, hx⟩ := HasFresh.fresh_exists (L ∪ E.fvTm ∪ Context.dom Γ)
    simp only [Finset.mem_union, not_or] at hx
    have hwx := ih x hx.1.1
    have hΓ : EnvWf Γ := envWf_of_cons hwx.1
    exact ⟨hΓ, CaptureSet.wf_empty _, ⟨hT.1, Term.lcAt_of_openTmVar hwx.2.2.1⟩,
      CaptType.wf_mk_iff.mpr ⟨ShapeType.wf_allTerm_of_open hT hwx.2.2.2 hx.1.2, hC⟩⟩
  | app _ hy ih₁ _ =>
    have hAll : (ShapeType.allTerm _ _).Wf _ := (CaptType.wf_mk_iff.mp ih₁.2.2.2).1
    exact ⟨ih₁.1, ih₁.2.1, ⟨trivial, trivial⟩, ShapeType.wf_allTerm_open hAll hy.var_mem⟩
  | @tabs C Γ S t E L hS hC _ ih =>
    obtain ⟨X, hX⟩ := HasFresh.fresh_exists (L ∪ E.fvTy ∪ Context.dom Γ)
    simp only [Finset.mem_union, not_or] at hX
    have hwX := ih X hX.1.1
    have hΓ : EnvWf Γ := envWf_of_cons hwX.1
    exact ⟨hΓ, CaptureSet.wf_empty _, ⟨hS.1, Term.lcAt_of_openTyVar hwX.2.2.1⟩,
      CaptType.wf_mk_iff.mpr ⟨ShapeType.wf_allType_of_open hS hwX.2.2.2 hX.1.2, hC⟩⟩
  | tapp _ ih =>
    have hAll : (ShapeType.allType _ _).Wf _ := (CaptType.wf_mk_iff.mp ih.2.2.2).1
    have hS : ShapeType.Wf _ _ := ⟨hAll.1.1, fun z hz => hAll.2.1 z (Finset.mem_union_left _ hz),
      fun X hX => hAll.2.2.1 X (Finset.mem_union_left _ hX),
      fun c hc => hAll.2.2.2 c (Finset.mem_union_left _ hc)⟩
    exact ⟨ih.1, ih.2.1, ⟨trivial, hS.1⟩, ShapeType.wf_allType_open hAll hS⟩
  | @cabs C Γ B t E L hB hC _ ih =>
    obtain ⟨c, hc⟩ := HasFresh.fresh_exists (L ∪ E.fvCapt ∪ Context.dom Γ)
    simp only [Finset.mem_union, not_or] at hc
    have hwc := ih c hc.1.1
    have hΓ : EnvWf Γ := envWf_of_cons hwc.1
    exact ⟨hΓ, CaptureSet.wf_empty _,
      ⟨CaptureBound.wf_lc hB, Term.lcAt_of_openCaptVar hwc.2.2.1⟩,
      CaptType.wf_mk_iff.mpr ⟨ShapeType.wf_allCapt_of_open hB hwc.2.2.2 hc.1.2, hC⟩⟩
  | @capp C C' Γ x D E _ ih =>
    have hAll : (ShapeType.allCapt (.set D) E).Wf Γ := (CaptType.wf_mk_iff.mp ih.2.2.2).1
    have hD : D.Wf Γ := by
      rw [CaptureSet.wf_iff_lc_fv]
      exact ⟨hAll.1.1, fun z hz => hAll.2.1 z (Finset.mem_union_left _ hz),
        fun c hc => hAll.2.2.2 c (Finset.mem_union_left _ hc)⟩
    exact ⟨ih.1, ih.2.1, ⟨trivial, CaptureSet.wf_lc hD⟩, ShapeType.wf_allCapt_open hAll hD⟩
  | @letin C Γ t u T E L _ _ hE ih₁ ih₂ =>
    obtain ⟨x, hx⟩ := HasFresh.fresh_exists L
    exact ⟨ih₁.1, ih₁.2.1, ⟨ih₁.2.2.1, Term.lcAt_of_openTmVar (ih₂ x hx).2.2.1⟩, hE⟩
  | @unpack C Γ t u T F L _ _ hF ih₁ ih₂ =>
    obtain ⟨c, hc⟩ := HasFresh.fresh_exists L
    obtain ⟨x, hx⟩ := HasFresh.fresh_exists (insert c L)
    have hlc : ((u.openCaptVar 0 c).openTmVar 0 x).LC := (ih₂ c hc x hx).2.2.1
    exact ⟨ih₁.1, ih₁.2.1,
      ⟨ih₁.2.2.1, Term.lcAt_of_openCaptVar (Term.lcAt_of_openTmVar hlc)⟩, hF⟩

/-! ### Weakening -/

/-- Generalized context weakening for `Typing`. -/
theorem Typing.weaken_eq {C : CaptureSet Var} {E_ctx : Env Var} {t : Term Var} {E : ExistType Var}
    (h : Typing C E_ctx t E) :
    ∀ {Γ Δ Θ : Env Var}, E_ctx = Γ ++ Θ → EnvWf (Γ ++ Δ ++ Θ) →
      Typing C (Γ ++ Δ ++ Θ) t E := by
  induction h with
  | var _ hmem =>
    intro Γ Δ Θ heq hEnv; subst heq
    exact .var hEnv (dlookup_weaken hmem hEnv.nodupKeys)
  | pack hC hE _ ih =>
    intro Γ Δ Θ heq hEnv; subst heq
    exact .pack
      (CaptureSet.wf_mono_env hC (envKindLe_weaken hEnv.nodupKeys))
      (ExistType.wf_mono_env hE (envKindLe_weaken hEnv.nodupKeys))
      (ih rfl hEnv)
  | sub _ hsub hC ih =>
    intro Γ Δ Θ heq hEnv; subst heq
    exact .sub (ih rfl hEnv) (hsub.weaken_eq rfl hEnv) (hC.weaken_aux hEnv)
  | @abs C _ T t E L hT hC _ ih =>
    intro Γ Δ Θ heq hEnv; subst heq
    have hTw : T.Wf (Γ ++ Δ ++ Θ) :=
      CaptType.wf_mono_env hT (envKindLe_weaken hEnv.nodupKeys)
    have hCw : C.Wf (Γ ++ Δ ++ Θ) :=
      CaptureSet.wf_mono_env hC (envKindLe_weaken hEnv.nodupKeys)
    refine .abs (L ∪ Context.dom (Γ ++ Δ ++ Θ)) hTw hCw fun x hx => ?_
    simp only [Finset.mem_union, not_or] at hx
    exact ih x hx.1 (Γ := ⟨x, .ty T⟩ :: Γ) rfl (EnvWf.ty hEnv hTw hx.2)
  | app _ _ ih₁ ih₂ =>
    intro Γ Δ Θ heq hEnv
    exact .app (ih₁ heq hEnv) (ih₂ heq hEnv)
  | @tabs C _ S t E L hS hC _ ih =>
    intro Γ Δ Θ heq hEnv; subst heq
    have hSw : S.Wf (Γ ++ Δ ++ Θ) :=
      ShapeType.wf_mono_env hS (envKindLe_weaken hEnv.nodupKeys)
    have hCw : C.Wf (Γ ++ Δ ++ Θ) :=
      CaptureSet.wf_mono_env hC (envKindLe_weaken hEnv.nodupKeys)
    refine .tabs (L ∪ Context.dom (Γ ++ Δ ++ Θ)) hSw hCw fun X hX => ?_
    simp only [Finset.mem_union, not_or] at hX
    exact ih X hX.1 (Γ := ⟨X, .sub S⟩ :: Γ) rfl (EnvWf.sub hEnv hSw hX.2)
  | tapp _ ih =>
    intro Γ Δ Θ heq hEnv; exact .tapp (ih heq hEnv)
  | @cabs C _ B t E L hB hC _ ih =>
    intro Γ Δ Θ heq hEnv; subst heq
    have hBw : B.Wf (Γ ++ Δ ++ Θ) :=
      CaptureBound.wf_mono_env hB (envKindLe_weaken hEnv.nodupKeys)
    have hCw : C.Wf (Γ ++ Δ ++ Θ) :=
      CaptureSet.wf_mono_env hC (envKindLe_weaken hEnv.nodupKeys)
    refine .cabs (L ∪ Context.dom (Γ ++ Δ ++ Θ)) hBw hCw fun c hc => ?_
    simp only [Finset.mem_union, not_or] at hc
    exact ih c hc.1 (Γ := ⟨c, .capt B⟩ :: Γ) rfl (EnvWf.capt hEnv hBw hc.2)
  | capp _ ih =>
    intro Γ Δ Θ heq hEnv; exact .capp (ih heq hEnv)
  | @letin C _ t u T E L _ _ hE ih₁ ih₂ =>
    intro Γ Δ Θ heq hEnv; subst heq
    have htw := ih₁ rfl hEnv
    have hTw : T.Wf (Γ ++ Δ ++ Θ) := htw.wf.2.2.2
    have hEw : E.Wf (Γ ++ Δ ++ Θ) :=
      ExistType.wf_mono_env hE (envKindLe_weaken hEnv.nodupKeys)
    refine .letin (L ∪ Context.dom (Γ ++ Δ ++ Θ)) htw (fun x hx => ?_) hEw
    simp only [Finset.mem_union, not_or] at hx
    exact ih₂ x hx.1 (Γ := ⟨x, .ty T⟩ :: Γ) rfl (EnvWf.ty hEnv hTw hx.2)
  | @unpack C _ t u T F L _ _ hF ih₁ ih₂ =>
    intro Γ Δ Θ heq hEnv; subst heq
    have htw := ih₁ rfl hEnv
    have hExw : (ExistType.ex T).Wf (Γ ++ Δ ++ Θ) := htw.wf.2.2.2
    have hFw : F.Wf (Γ ++ Δ ++ Θ) :=
      ExistType.wf_mono_env hF (envKindLe_weaken hEnv.nodupKeys)
    refine .unpack (L ∪ Context.dom (Γ ++ Δ ++ Θ)) htw (fun c hc x hx => ?_) hFw
    simp only [Finset.mem_union, not_or] at hc
    simp only [Finset.mem_insert, Finset.mem_union, not_or] at hx
    have hEnv_c : EnvWf (⟨c, .capt .star⟩ :: (Γ ++ Δ ++ Θ)) := EnvWf.capt hEnv trivial hc.2
    have hEx_c : (ExistType.ex T).Wf (⟨c, .capt .star⟩ :: (Γ ++ Δ ++ Θ)) :=
      ExistType.wf_mono_env hExw (by
        simpa using envKindLe_weaken (Γ := []) (Δ := [⟨c, .capt .star⟩])
          (Θ := Γ ++ Δ ++ Θ) hEnv_c.nodupKeys)
    have hTc : (T.openCaptVar 0 c).Wf (⟨c, .capt .star⟩ :: (Γ ++ Δ ++ Θ)) :=
      ExistType.wf_ex_open hEx_c
        (CaptureSet.wf_singleton_cvar (B := .star) (by simp [List.dlookup]))
    have hx_dom : x ∉ Context.dom (⟨c, .capt .star⟩ :: (Γ ++ Δ ++ Θ)) := by
      simp only [mem_ctxDom_cons, not_or]
      exact ⟨hx.1, hx.2.2⟩
    exact ih₂ c hc.1 x (by simp [hx.1, hx.2.1])
      (Γ := ⟨x, .ty (T.openCaptVar 0 c)⟩ :: ⟨c, .capt .star⟩ :: Γ) rfl
      (EnvWf.ty hEnv_c hTc hx_dom)

/-- Head weakening for `Typing`. -/
theorem Typing.weaken_head {C : CaptureSet Var} {Γ Δ : Env Var} {t : Term Var}
    {E : ExistType Var} (h : Typing C Δ t E) (hEnv : EnvWf (Γ ++ Δ)) :
    Typing C (Γ ++ Δ) t E := by
  simpa using h.weaken_eq (Γ := []) (Δ := Γ) (Θ := Δ) rfl (by simpa using hEnv)

/-- Single-binding weakening for `Typing`. -/
theorem Typing.weaken_cons {C : CaptureSet Var} {Γ : Env Var} {x : Var} {b : Binding Var}
    {t : Term Var} {E : ExistType Var} (h : Typing C Γ t E) (hEnv : EnvWf (⟨x, b⟩ :: Γ)) :
    Typing C (⟨x, b⟩ :: Γ) t E :=
  h.weaken_head (Γ := [⟨x, b⟩]) hEnv

/-! ### Narrowing -/

/-- Term-binding narrowing for `Typing`. -/
theorem Typing.narrow_ty_eq {C : CaptureSet Var} {E_ctx : Env Var} {t : Term Var}
    {E : ExistType Var} (h : Typing C E_ctx t E) :
    ∀ {Γ Δ : Env Var} {x : Var} {T₁ T₂ : CaptType Var},
      E_ctx = Γ ++ ⟨x, .ty T₂⟩ :: Δ → SubCaptTy Δ T₁ T₂ →
      Typing C (Γ ++ ⟨x, .ty T₁⟩ :: Δ) t E := by
  induction h with
  | @var _ z S Cz hE hmem =>
    intro Γ Δ x T₁ T₂ heq hT; subst heq
    have hE' := hE.narrow_ty hT.wf.2.1
    rcases dlookup_append_cons_cases hE.nodupKeys hmem with ⟨rfl, hbind⟩ | ⟨_, hsub⟩
    · cases hbind
      cases T₁ with | mk S₁ C₁ =>
      have hmem' : Binding.ty (.mk S₁ C₁) ∈ (Γ ++ ⟨z, .ty (.mk S₁ C₁)⟩ :: Δ).dlookup z :=
        (List.mem_dlookup_iff hE'.nodupKeys).mpr
          (List.mem_append_right _ (List.mem_cons_self ..))
      have hS_sub : SubShape (Γ ++ ⟨z, .ty (.mk S₁ C₁)⟩ :: Δ) S₁ S := by
        have hw' := SubShape.weaken_head hT.1
          (Γ := Γ ++ [Sigma.mk z (Binding.ty (.mk S₁ C₁))]) (by simpa using hE')
        simpa using hw'
      have hz_refl : Subcapt (Γ ++ ⟨z, .ty (.mk S₁ C₁)⟩ :: Δ) {.tvar z} {.tvar z} :=
        Subcapt.refl hE' (CaptureSet.wf_singleton_tvar hmem')
      exact .sub (.var hE' hmem') (.capt hS_sub hz_refl) hz_refl
    · have hnd' : (Γ ++ [Sigma.mk x (Binding.ty T₁)] ++ Δ).NodupKeys := by
        simpa using hE'.nodupKeys
      exact .var hE' (by simpa using dlookup_weaken hsub hnd')
  | pack hC hE hx ih =>
    intro Γ Δ x T₁ T₂ heq hT; subst heq
    have hkl := envKindLe_narrow_ty (T₁ := T₁) hx.wf.1.nodupKeys
    exact .pack (CaptureSet.wf_mono_env hC hkl) (ExistType.wf_mono_env hE hkl) (ih rfl hT)
  | sub _ hsub hC ih =>
    intro Γ Δ x T₁ T₂ heq hT; subst heq
    cases T₁ with | mk ST₁ CT₁ =>
    cases T₂ with | mk ST₂ CT₂ =>
    exact .sub (ih rfl hT) (hsub.narrow_ty_eq rfl hT)
      (hC.narrow_ty (SubShape.wf hT.1).2.1 hT.2)
  | @abs C _ A t B L hA hC hbody ih =>
    intro Γ Δ x T₁ T₂ heq hT; subst heq
    obtain ⟨z, hz⟩ := HasFresh.fresh_exists L
    have hkl := envKindLe_narrow_ty (T₁ := T₁) (envWf_of_cons (hbody z hz).wf.1).nodupKeys
    refine .abs L (CaptType.wf_mono_env hA hkl) (CaptureSet.wf_mono_env hC hkl) fun w hw => ?_
    exact ih w hw (Γ := ⟨w, .ty A⟩ :: Γ) rfl hT
  | app _ _ ih₁ ih₂ =>
    intro Γ Δ x T₁ T₂ heq hT; exact .app (ih₁ heq hT) (ih₂ heq hT)
  | @tabs C _ S t B L hS hC hbody ih =>
    intro Γ Δ x T₁ T₂ heq hT; subst heq
    obtain ⟨X, hX⟩ := HasFresh.fresh_exists L
    have hkl := envKindLe_narrow_ty (T₁ := T₁) (envWf_of_cons (hbody X hX).wf.1).nodupKeys
    refine .tabs L (ShapeType.wf_mono_env hS hkl) (CaptureSet.wf_mono_env hC hkl) fun Y hY => ?_
    exact ih Y hY (Γ := ⟨Y, .sub S⟩ :: Γ) rfl hT
  | tapp _ ih =>
    intro Γ Δ x T₁ T₂ heq hT; exact .tapp (ih heq hT)
  | @cabs C _ A t B L hA hC hbody ih =>
    intro Γ Δ x T₁ T₂ heq hT; subst heq
    obtain ⟨c, hc⟩ := HasFresh.fresh_exists L
    have hkl := envKindLe_narrow_ty (T₁ := T₁) (envWf_of_cons (hbody c hc).wf.1).nodupKeys
    refine .cabs L (CaptureBound.wf_mono_env hA hkl) (CaptureSet.wf_mono_env hC hkl) fun d hd => ?_
    exact ih d hd (Γ := ⟨d, .capt A⟩ :: Γ) rfl hT
  | capp _ ih =>
    intro Γ Δ x T₁ T₂ heq hT; exact .capp (ih heq hT)
  | @letin C _ t u A B L ht _ hB ih₁ ih₂ =>
    intro Γ Δ x T₁ T₂ heq hT; subst heq
    have hkl := envKindLe_narrow_ty (T₁ := T₁) ht.wf.1.nodupKeys
    refine .letin L (ih₁ rfl hT) (fun z hz => ?_) (ExistType.wf_mono_env hB hkl)
    exact ih₂ z hz (Γ := ⟨z, .ty A⟩ :: Γ) rfl hT
  | @unpack C _ t u A F L ht _ hF ih₁ ih₂ =>
    intro Γ Δ x T₁ T₂ heq hT; subst heq
    have hkl := envKindLe_narrow_ty (T₁ := T₁) ht.wf.1.nodupKeys
    refine .unpack L (ih₁ rfl hT) (fun c hc z hz => ?_) (ExistType.wf_mono_env hF hkl)
    exact ih₂ c hc z hz (Γ := ⟨z, .ty (A.openCaptVar 0 c)⟩ :: ⟨c, .capt .star⟩ :: Γ) rfl hT

/-- Type-binding narrowing for `Typing`. -/
theorem Typing.narrow_sub_eq {C : CaptureSet Var} {E_ctx : Env Var} {t : Term Var}
    {E : ExistType Var} (h : Typing C E_ctx t E) :
    ∀ {Γ Δ : Env Var} {X : Var} {U₁ U₂ : ShapeType Var},
      E_ctx = Γ ++ ⟨X, .sub U₂⟩ :: Δ → SubShape Δ U₁ U₂ →
      Typing C (Γ ++ ⟨X, .sub U₁⟩ :: Δ) t E := by
  induction h with
  | var hE hmem =>
    intro Γ Δ X U₁ U₂ heq hU; subst heq
    have hE' := hE.narrow_sub (SubShape.wf hU).2.1
    rcases dlookup_append_cons_cases hE.nodupKeys hmem with ⟨_, hbad⟩ | ⟨_, hsub⟩
    · cases hbad
    · have hnd' : (Γ ++ [Sigma.mk X (Binding.sub U₁)] ++ Δ).NodupKeys := by
        simpa using hE'.nodupKeys
      exact .var hE' (by simpa using dlookup_weaken hsub hnd')
  | pack hC hE hx ih =>
    intro Γ Δ X U₁ U₂ heq hU; subst heq
    have hkl := envKindLe_narrow_sub (S₁ := U₁) hx.wf.1.nodupKeys
    exact .pack (CaptureSet.wf_mono_env hC hkl) (ExistType.wf_mono_env hE hkl) (ih rfl hU)
  | sub _ hsub hC ih =>
    intro Γ Δ X U₁ U₂ heq hU; subst heq
    exact .sub (ih rfl hU) (hsub.narrow_sub_eq rfl hU) (hC.narrow_sub (SubShape.wf hU).2.1)
  | @abs C _ A t B L hA hC hbody ih =>
    intro Γ Δ X U₁ U₂ heq hU; subst heq
    obtain ⟨z, hz⟩ := HasFresh.fresh_exists L
    have hkl := envKindLe_narrow_sub (S₁ := U₁) (envWf_of_cons (hbody z hz).wf.1).nodupKeys
    refine .abs L (CaptType.wf_mono_env hA hkl) (CaptureSet.wf_mono_env hC hkl) fun w hw => ?_
    exact ih w hw (Γ := ⟨w, .ty A⟩ :: Γ) rfl hU
  | app _ _ ih₁ ih₂ =>
    intro Γ Δ X U₁ U₂ heq hU; exact .app (ih₁ heq hU) (ih₂ heq hU)
  | @tabs C _ S t B L hS hC hbody ih =>
    intro Γ Δ X U₁ U₂ heq hU; subst heq
    obtain ⟨Y, hY⟩ := HasFresh.fresh_exists L
    have hkl := envKindLe_narrow_sub (S₁ := U₁) (envWf_of_cons (hbody Y hY).wf.1).nodupKeys
    refine .tabs L (ShapeType.wf_mono_env hS hkl) (CaptureSet.wf_mono_env hC hkl) fun Z hZ => ?_
    exact ih Z hZ (Γ := ⟨Z, .sub S⟩ :: Γ) rfl hU
  | tapp _ ih =>
    intro Γ Δ X U₁ U₂ heq hU; exact .tapp (ih heq hU)
  | @cabs C _ A t B L hA hC hbody ih =>
    intro Γ Δ X U₁ U₂ heq hU; subst heq
    obtain ⟨c, hc⟩ := HasFresh.fresh_exists L
    have hkl := envKindLe_narrow_sub (S₁ := U₁) (envWf_of_cons (hbody c hc).wf.1).nodupKeys
    refine .cabs L (CaptureBound.wf_mono_env hA hkl) (CaptureSet.wf_mono_env hC hkl) fun d hd => ?_
    exact ih d hd (Γ := ⟨d, .capt A⟩ :: Γ) rfl hU
  | capp _ ih =>
    intro Γ Δ X U₁ U₂ heq hU; exact .capp (ih heq hU)
  | @letin C _ t u A B L ht _ hB ih₁ ih₂ =>
    intro Γ Δ X U₁ U₂ heq hU; subst heq
    have hkl := envKindLe_narrow_sub (S₁ := U₁) ht.wf.1.nodupKeys
    refine .letin L (ih₁ rfl hU) (fun z hz => ?_) (ExistType.wf_mono_env hB hkl)
    exact ih₂ z hz (Γ := ⟨z, .ty A⟩ :: Γ) rfl hU
  | @unpack C _ t u A F L ht _ hF ih₁ ih₂ =>
    intro Γ Δ X U₁ U₂ heq hU; subst heq
    have hkl := envKindLe_narrow_sub (S₁ := U₁) ht.wf.1.nodupKeys
    refine .unpack L (ih₁ rfl hU) (fun c hc z hz => ?_) (ExistType.wf_mono_env hF hkl)
    exact ih₂ c hc z hz (Γ := ⟨z, .ty (A.openCaptVar 0 c)⟩ :: ⟨c, .capt .star⟩ :: Γ) rfl hU

/-- Capture-binding narrowing for `Typing`. -/
theorem Typing.narrow_capt_eq {C : CaptureSet Var} {E_ctx : Env Var} {t : Term Var}
    {E : ExistType Var} (h : Typing C E_ctx t E) :
    ∀ {Γ Δ : Env Var} {c : Var} {B₁ B₂ : CaptureBound Var},
      E_ctx = Γ ++ ⟨c, .capt B₂⟩ :: Δ → SubBound Δ B₁ B₂ →
      Typing C (Γ ++ ⟨c, .capt B₁⟩ :: Δ) t E := by
  induction h with
  | var hE hmem =>
    intro Γ Δ c B₁ B₂ heq hB; subst heq
    have hE' := hE.narrow_capt hB.wf.2.1
    rcases dlookup_append_cons_cases hE.nodupKeys hmem with ⟨_, hbad⟩ | ⟨_, hsub⟩
    · cases hbad
    · have hnd' : (Γ ++ [Sigma.mk c (Binding.capt B₁)] ++ Δ).NodupKeys := by
        simpa using hE'.nodupKeys
      exact .var hE' (by simpa using dlookup_weaken hsub hnd')
  | pack hC hE hx ih =>
    intro Γ Δ c B₁ B₂ heq hB; subst heq
    have hkl := envKindLe_narrow_capt (B₁ := B₁) hx.wf.1.nodupKeys
    exact .pack (CaptureSet.wf_mono_env hC hkl) (ExistType.wf_mono_env hE hkl) (ih rfl hB)
  | sub _ hsub hC ih =>
    intro Γ Δ c B₁ B₂ heq hB; subst heq
    exact .sub (ih rfl hB) (hsub.narrow_capt_eq rfl hB) (hC.narrow_capt hB)
  | @abs C _ A t B L hA hC hbody ih =>
    intro Γ Δ c B₁ B₂ heq hB; subst heq
    obtain ⟨z, hz⟩ := HasFresh.fresh_exists L
    have hkl := envKindLe_narrow_capt (B₁ := B₁) (envWf_of_cons (hbody z hz).wf.1).nodupKeys
    refine .abs L (CaptType.wf_mono_env hA hkl) (CaptureSet.wf_mono_env hC hkl) fun w hw => ?_
    exact ih w hw (Γ := ⟨w, .ty A⟩ :: Γ) rfl hB
  | app _ _ ih₁ ih₂ =>
    intro Γ Δ c B₁ B₂ heq hB; exact .app (ih₁ heq hB) (ih₂ heq hB)
  | @tabs C _ S t B L hS hC hbody ih =>
    intro Γ Δ c B₁ B₂ heq hB; subst heq
    obtain ⟨Y, hY⟩ := HasFresh.fresh_exists L
    have hkl := envKindLe_narrow_capt (B₁ := B₁) (envWf_of_cons (hbody Y hY).wf.1).nodupKeys
    refine .tabs L (ShapeType.wf_mono_env hS hkl) (CaptureSet.wf_mono_env hC hkl) fun Z hZ => ?_
    exact ih Z hZ (Γ := ⟨Z, .sub S⟩ :: Γ) rfl hB
  | tapp _ ih =>
    intro Γ Δ c B₁ B₂ heq hB; exact .tapp (ih heq hB)
  | @cabs C _ A t B L hA hC hbody ih =>
    intro Γ Δ c B₁ B₂ heq hB; subst heq
    obtain ⟨d, hd⟩ := HasFresh.fresh_exists L
    have hkl := envKindLe_narrow_capt (B₁ := B₁) (envWf_of_cons (hbody d hd).wf.1).nodupKeys
    refine .cabs L (CaptureBound.wf_mono_env hA hkl) (CaptureSet.wf_mono_env hC hkl) fun e he => ?_
    exact ih e he (Γ := ⟨e, .capt A⟩ :: Γ) rfl hB
  | capp _ ih =>
    intro Γ Δ c B₁ B₂ heq hB; exact .capp (ih heq hB)
  | @letin C _ t u A B L ht _ hB' ih₁ ih₂ =>
    intro Γ Δ c B₁ B₂ heq hB; subst heq
    have hkl := envKindLe_narrow_capt (B₁ := B₁) ht.wf.1.nodupKeys
    refine .letin L (ih₁ rfl hB) (fun z hz => ?_) (ExistType.wf_mono_env hB' hkl)
    exact ih₂ z hz (Γ := ⟨z, .ty A⟩ :: Γ) rfl hB
  | @unpack C _ t u A F L ht _ hF ih₁ ih₂ =>
    intro Γ Δ c B₁ B₂ heq hB; subst heq
    have hkl := envKindLe_narrow_capt (B₁ := B₁) ht.wf.1.nodupKeys
    refine .unpack L (ih₁ rfl hB) (fun d hd z hz => ?_) (ExistType.wf_mono_env hF hkl)
    exact ih₂ d hd z hz (Γ := ⟨z, .ty (A.openCaptVar 0 d)⟩ :: ⟨d, .capt .star⟩ :: Γ) rfl hB

/-! ### Substitution Preservation -/

/-- Generalized term-variable substitution preservation for `Typing`. -/
theorem Typing.substTmVar_eq {C : CaptureSet Var} {E_ctx : Env Var} {t : Term Var}
    {E : ExistType Var} (h : Typing C E_ctx t E) :
    ∀ {Γ Δ : Env Var} {x y : Var} {Sₓ Sᵧ : ShapeType Var} {Cₓ Cᵧ : CaptureSet Var},
      E_ctx = Γ ++ ⟨x, .ty (.mk Sₓ Cₓ)⟩ :: Δ →
      Binding.ty (.mk Sᵧ Cᵧ) ∈ Δ.dlookup y →
      SubShape Δ Sᵧ Sₓ → Subcapt Δ {.tvar y} Cₓ →
      Typing (C.substTmVar x y) (Context.mapVal (·.substTmVar x y) Γ ++ Δ)
        (t.substTmVar x y) (E.substTmVar x y) := by
  induction h with
  | @var _ z S Cz hE hmem =>
    intro Γ Δ x y Sₓ Sᵧ Cₓ Cᵧ heq hy hSsub hCsub; subst heq
    have hE' := hE.substTmVar hy
    have hxΔ : x ∉ Context.dom Δ := hE.notMem_dom_right
    change Typing (({Capture.tvar z} : CaptureSet Var).substTmVar x y) _
      (.var (if z = x then .fvar y else .fvar z))
      (.ty (.mk (S.substTmVar x y) (({Capture.tvar z} : CaptureSet Var).substTmVar x y)))
    rw [captureSet_substTmVar_singleton_tvar]
    by_cases hzx : z = x
    · subst hzx
      simp only [↓reduceIte]
      rcases dlookup_append_cons_cases hE.nodupKeys hmem with ⟨_, hbind⟩ | ⟨hne, _⟩
      · cases hbind
        have hΔwf : EnvWf Δ := EnvWf.of_append hE |>.of_append (Γ := [⟨z, .ty (.mk S Cz)⟩])
        have hSₓwf : S.Wf Δ := (SubShape.wf hSsub).2.2
        rw [ShapeType.substTmVar_of_notMem_fvTm (ShapeType.notMem_fv_of_wf hSₓwf hxΔ).1]
        have hy' : Binding.ty (.mk Sᵧ Cᵧ) ∈
            (Context.mapVal (·.substTmVar z y) Γ ++ Δ).dlookup y := by
          exact (List.mem_dlookup_iff hE'.nodupKeys).mpr
            (List.mem_append_right _ ((List.mem_dlookup_iff hΔwf.nodupKeys).mp hy))
        have hy_refl : Subcapt (Context.mapVal (·.substTmVar z y) Γ ++ Δ) {.tvar y} {.tvar y} :=
          Subcapt.refl hE' (CaptureSet.wf_singleton_tvar hy')
        exact .sub (.var hE' hy') (.capt (SubShape.weaken_head hSsub hE') hy_refl) hy_refl
      · exact absurd rfl hne
    · simp only [hzx, ↓reduceIte]
      rcases dlookup_mapVal_append_of_ne (f := (·.substTmVar x y)) hE.nodupKeys hmem hzx with
        ⟨hmap, _⟩ | ⟨hmap, hΔ⟩
      · exact .var hE' hmap
      · have hΔwf : EnvWf Δ := EnvWf.of_append hE |>.of_append (Γ := [⟨x, .ty (.mk Sₓ Cₓ)⟩])
        have hSwf : S.Wf Δ := (CaptType.wf_mk_iff.mp (hΔwf.lookup_ty_wf hΔ)).1
        rw [ShapeType.substTmVar_of_notMem_fvTm (ShapeType.notMem_fv_of_wf hSwf hxΔ).1]
        exact .var hE' hmap
  | @pack Cₚ C' _ z T hCₚ hEx hz ih =>
    intro Γ Δ x y Sₓ Sᵧ Cₓ Cᵧ heq hy hSsub hCsub; subst heq
    have hnd := hz.wf.1.nodupKeys
    have hCₚ' := CaptureSet.wf_substTmVar hnd hCₚ hy
    have hEx' : (ExistType.ex (T.substTmVar x y)).Wf
        (Context.mapVal (·.substTmVar x y) Γ ++ Δ) := ExistType.wf_substTmVar hnd hEx hy
    have hz' := ih rfl hy hSsub hCsub
    rw [captureSet_substTmVar_empty]
    change Typing _ _ (.var (if z = x then .fvar y else .fvar z))
      (.ty ((T.openCapt 0 Cₚ).substTmVar x y)) at hz'
    change Typing _ _ (.pack (Cₚ.substTmVar x y) (if z = x then .fvar y else .fvar z))
      (.ex (T.substTmVar x y))
    rw [CaptType.substTmVar_openCapt_comm] at hz'
    by_cases hzx : z = x <;> simp only [hzx, ↓reduceIte] at hz' ⊢ <;> exact .pack hCₚ' hEx' hz'
  | sub _ hsub hC ih =>
    intro Γ Δ x y Sₓ Sᵧ Cₓ Cᵧ heq hy hSsub hCsub; subst heq
    exact .sub (ih rfl hy hSsub hCsub) (SubExist.substTmVar hsub hy hCsub)
      (hC.substTmVar hy hCsub)
  | @abs C _ T t E L hT hC hbody ih =>
    intro Γ Δ x y Sₓ Sᵧ Cₓ Cᵧ heq hy hSsub hCsub; subst heq
    obtain ⟨w, hw⟩ := HasFresh.fresh_exists L
    have hnd := (envWf_of_cons (hbody w hw).wf.1).nodupKeys
    rw [captureSet_substTmVar_empty]
    refine .abs (insert x L) (CaptType.wf_substTmVar hnd hT hy)
      (CaptureSet.wf_substTmVar hnd hC hy) fun z hz => ?_
    simp only [Finset.mem_insert, not_or] at hz
    have hih := ih z hz.2 (Γ := ⟨z, .ty T⟩ :: Γ) rfl hy hSsub hCsub
    simpa [captureSet_substTmVar_insert_tvar hz.1, Term.substTmVar_openTmVar_comm,
      ExistType.substTmVar_openTmVar_comm, hz.1] using hih
  | @app C C' _ w z T E _ _ ih₁ ih₂ =>
    intro Γ Δ x y Sₓ Sᵧ Cₓ Cᵧ heq hy hSsub hCsub; subst heq
    have h₁ := ih₁ rfl hy hSsub hCsub
    have h₂ := ih₂ rfl hy hSsub hCsub
    change Typing _ _ (.var (if w = x then .fvar y else .fvar w))
      (.ty (.mk (.allTerm (T.substTmVar x y) (E.substTmVar x y)) (C.substTmVar x y))) at h₁
    change Typing _ _ (.var (if z = x then .fvar y else .fvar z)) (.ty (T.substTmVar x y)) at h₂
    change Typing _ _
      (.app (if w = x then .fvar y else .fvar w) (if z = x then .fvar y else .fvar z)) _
    rw [ExistType.substTmVar_openTmVar_comm]
    by_cases hwx : w = x <;> by_cases hzx : z = x <;>
      simp only [hwx, hzx, ↓reduceIte] at h₁ h₂ ⊢ <;> exact .app h₁ h₂
  | @tabs C _ S t E L hS hC hbody ih =>
    intro Γ Δ x y Sₓ Sᵧ Cₓ Cᵧ heq hy hSsub hCsub; subst heq
    obtain ⟨Y, hY⟩ := HasFresh.fresh_exists L
    have hnd := (envWf_of_cons (hbody Y hY).wf.1).nodupKeys
    rw [captureSet_substTmVar_empty]
    refine .tabs (insert x L) (ShapeType.wf_substTmVar hnd hS hy)
      (CaptureSet.wf_substTmVar hnd hC hy) fun X hX => ?_
    simp only [Finset.mem_insert, not_or] at hX
    have hih := ih X hX.2 (Γ := ⟨X, .sub S⟩ :: Γ) rfl hy hSsub hCsub
    simpa [Term.substTmVar_openTy_comm, ExistType.substTmVar_openTy_comm] using hih
  | @tapp C C' _ w S E _ ih =>
    intro Γ Δ x y Sₓ Sᵧ Cₓ Cᵧ heq hy hSsub hCsub; subst heq
    have h₁ := ih rfl hy hSsub hCsub
    change Typing _ _ (.var (if w = x then .fvar y else .fvar w))
      (.ty (.mk (.allType (S.substTmVar x y) (E.substTmVar x y)) (C.substTmVar x y))) at h₁
    change Typing _ _ (.tapp (if w = x then .fvar y else .fvar w) (S.substTmVar x y)) _
    rw [ExistType.substTmVar_openTy_comm]
    by_cases hwx : w = x <;> simp only [hwx, ↓reduceIte] at h₁ ⊢ <;> exact .tapp h₁
  | @cabs C _ B t E L hB hC hbody ih =>
    intro Γ Δ x y Sₓ Sᵧ Cₓ Cᵧ heq hy hSsub hCsub; subst heq
    obtain ⟨d, hd⟩ := HasFresh.fresh_exists L
    have hnd := (envWf_of_cons (hbody d hd).wf.1).nodupKeys
    rw [captureSet_substTmVar_empty]
    refine .cabs (insert x L) (CaptureBound.wf_substTmVar hnd hB hy)
      (CaptureSet.wf_substTmVar hnd hC hy) fun c hc => ?_
    simp only [Finset.mem_insert, not_or] at hc
    have hih := ih c hc.2 (Γ := ⟨c, .capt B⟩ :: Γ) rfl hy hSsub hCsub
    simpa [Term.substTmVar_openCapt_comm, ExistType.substTmVar_openCapt_comm,
      captureSet_substTmVar_singleton_cvar] using hih
  | @capp C C' _ w D E _ ih =>
    intro Γ Δ x y Sₓ Sᵧ Cₓ Cᵧ heq hy hSsub hCsub; subst heq
    have h₁ := ih rfl hy hSsub hCsub
    change Typing _ _ (.var (if w = x then .fvar y else .fvar w))
      (.ty (.mk (.allCapt (.set (D.substTmVar x y)) (E.substTmVar x y))
        (C.substTmVar x y))) at h₁
    change Typing _ _ (.capp (if w = x then .fvar y else .fvar w) (D.substTmVar x y)) _
    rw [ExistType.substTmVar_openCapt_comm]
    by_cases hwx : w = x <;> simp only [hwx, ↓reduceIte] at h₁ ⊢ <;> exact .capp h₁
  | @letin C _ t u T E L ht _ hE ih₁ ih₂ =>
    intro Γ Δ x y Sₓ Sᵧ Cₓ Cᵧ heq hy hSsub hCsub; subst heq
    have hnd := ht.wf.1.nodupKeys
    refine .letin (insert x L) (ih₁ rfl hy hSsub hCsub) (fun z hz => ?_)
      (ExistType.wf_substTmVar hnd hE hy)
    simp only [Finset.mem_insert, not_or] at hz
    have hih := ih₂ z hz.2 (Γ := ⟨z, .ty T⟩ :: Γ) rfl hy hSsub hCsub
    simpa [Term.substTmVar_openTmVar_comm, hz.1] using hih
  | @unpack C _ t u T F L ht _ hF ih₁ ih₂ =>
    intro Γ Δ x y Sₓ Sᵧ Cₓ Cᵧ heq hy hSsub hCsub; subst heq
    have hnd := ht.wf.1.nodupKeys
    refine .unpack (insert x L) (ih₁ rfl hy hSsub hCsub) (fun c hc z hz => ?_)
      (ExistType.wf_substTmVar hnd hF hy)
    simp only [Finset.mem_insert, not_or] at hc hz
    have hih := ih₂ c hc.2 z (by simp [hz.1, hz.2.2])
      (Γ := ⟨z, .ty (T.openCaptVar 0 c)⟩ :: ⟨c, .capt .star⟩ :: Γ) rfl hy hSsub hCsub
    simpa [CaptType.substTmVar_openCapt_comm, Term.substTmVar_openTmVar_comm,
      Term.substTmVar_openCapt_comm, captureSet_substTmVar_singleton_cvar, hz.2.1] using hih

/-- Generalized type substitution preservation for `Typing`. -/
theorem Typing.substTy_eq {C : CaptureSet Var} {E_ctx : Env Var} {t : Term Var}
    {E : ExistType Var} (h : Typing C E_ctx t E) :
    ∀ {Γ Δ : Env Var} {X : Var} {Sₓ S₀ : ShapeType Var},
      E_ctx = Γ ++ ⟨X, .sub Sₓ⟩ :: Δ → SubShape Δ S₀ Sₓ →
      Typing C (Context.mapVal (·.substTy X S₀) Γ ++ Δ)
        (t.substTy X S₀) (E.substTy X S₀) := by
  induction h with
  | @var _ z S Cz hE hmem =>
    intro Γ Δ X Sₓ S₀ heq hS₀; subst heq
    have hwS₀ := SubShape.wf hS₀
    have hE' := hE.substTy hwS₀.2.1
    have hXΔ : X ∉ Context.dom Δ := hE.notMem_dom_right
    have hne : z ≠ X := by
      intro hzx; subst hzx
      rcases dlookup_append_cons_cases hE.nodupKeys hmem with ⟨_, hbad⟩ | ⟨hn, _⟩
      · cases hbad
      · exact hn rfl
    change Typing _ _ (.var (.fvar z)) (.ty (.mk (S.substTy X S₀) {.tvar z}))
    rcases dlookup_mapVal_append_of_ne (f := (·.substTy X S₀)) hE.nodupKeys hmem hne with
      ⟨hmap, _⟩ | ⟨hmap, hΔ⟩
    · exact .var hE' hmap
    · have hΔwf : EnvWf Δ := EnvWf.of_append hE |>.of_append (Γ := [⟨X, .sub Sₓ⟩])
      have hSwf : S.Wf Δ := (CaptType.wf_mk_iff.mp (hΔwf.lookup_ty_wf hΔ)).1
      rw [ShapeType.substTy_of_notMem_fvTy (ShapeType.notMem_fv_of_wf hSwf hXΔ).2.1]
      exact .var hE' hmap
  | @pack Cₚ C' _ z T hCₚ hEx hz ih =>
    intro Γ Δ X Sₓ S₀ heq hS₀; subst heq
    have hwS₀ := SubShape.wf hS₀
    have hnd := hz.wf.1.nodupKeys
    have hCₚ' := CaptureSet.wf_substTy (S₀ := S₀) hnd hCₚ
    have hEx' : (ExistType.ex (T.substTy X S₀)).Wf
        (Context.mapVal (·.substTy X S₀) Γ ++ Δ) := ExistType.wf_substTy hnd hEx hwS₀.2.1
    have hz' := ih rfl hS₀
    change Typing _ _ (.var (.fvar z)) (.ty ((T.openCapt 0 Cₚ).substTy X S₀)) at hz'
    rw [CaptType.substTy_openCapt_comm _ _ _ _ hwS₀.2.1.1] at hz'
    exact .pack hCₚ' hEx' hz'
  | sub _ hsub hC ih =>
    intro Γ Δ X Sₓ S₀ heq hS₀; subst heq
    exact .sub (ih rfl hS₀) (SubExist.substTy hsub hS₀)
      (hC.substTy (SubShape.wf hS₀).2.1)
  | @abs C _ T t E L hT hC hbody ih =>
    intro Γ Δ X Sₓ S₀ heq hS₀; subst heq
    have hwS₀ := SubShape.wf hS₀
    obtain ⟨w, hw⟩ := HasFresh.fresh_exists L
    have hnd := (envWf_of_cons (hbody w hw).wf.1).nodupKeys
    refine .abs (insert X L) (CaptType.wf_substTy hnd hT hwS₀.2.1)
      (CaptureSet.wf_substTy (S₀ := S₀) hnd hC) fun z hz => ?_
    simp only [Finset.mem_insert, not_or] at hz
    have hih := ih z hz.2 (Γ := ⟨z, .ty T⟩ :: Γ) rfl hS₀
    simpa [Term.substTy_openTmVar_comm _ _ _ _ hwS₀.2.1.1,
      ExistType.substTy_openTmVar_comm _ _ _ _ hwS₀.2.1.1] using hih
  | @app C C' _ w z T E _ _ ih₁ ih₂ =>
    intro Γ Δ X Sₓ S₀ heq hS₀; subst heq
    have hwS₀ := SubShape.wf hS₀
    have h₁ := ih₁ rfl hS₀
    have h₂ := ih₂ rfl hS₀
    rw [ExistType.substTy_openTmVar_comm _ _ _ _ hwS₀.2.1.1]
    exact .app h₁ h₂
  | @tabs C _ S t E L hS hC hbody ih =>
    intro Γ Δ X Sₓ S₀ heq hS₀; subst heq
    have hwS₀ := SubShape.wf hS₀
    obtain ⟨Y, hY⟩ := HasFresh.fresh_exists L
    have hnd := (envWf_of_cons (hbody Y hY).wf.1).nodupKeys
    refine .tabs (insert X L) (ShapeType.wf_substTy hnd hS hwS₀.2.1)
      (CaptureSet.wf_substTy (S₀ := S₀) hnd hC) fun Z hZ => ?_
    simp only [Finset.mem_insert, not_or] at hZ
    have hih := ih Z hZ.2 (Γ := ⟨Z, .sub S⟩ :: Γ) rfl hS₀
    simpa [Term.substTy_openTy_comm _ _ _ _ hwS₀.2.1.1,
      ExistType.substTy_openTy_comm _ _ _ _ hwS₀.2.1.1, hZ.1] using hih
  | @tapp C C' _ w S E _ ih =>
    intro Γ Δ X Sₓ S₀ heq hS₀; subst heq
    have hwS₀ := SubShape.wf hS₀
    have h₁ := ih rfl hS₀
    rw [ExistType.substTy_openTy_comm _ _ _ _ hwS₀.2.1.1]
    exact .tapp h₁
  | @cabs C _ B t E L hB hC hbody ih =>
    intro Γ Δ X Sₓ S₀ heq hS₀; subst heq
    have hwS₀ := SubShape.wf hS₀
    obtain ⟨d, hd⟩ := HasFresh.fresh_exists L
    have hnd := (envWf_of_cons (hbody d hd).wf.1).nodupKeys
    refine .cabs (insert X L) (CaptureBound.wf_substTy (S₀ := S₀) hnd hB)
      (CaptureSet.wf_substTy (S₀ := S₀) hnd hC) fun c hc => ?_
    simp only [Finset.mem_insert, not_or] at hc
    have hih := ih c hc.2 (Γ := ⟨c, .capt B⟩ :: Γ) rfl hS₀
    simpa [Term.substTy_openCapt_comm _ _ _ _ hwS₀.2.1.1,
      ExistType.substTy_openCapt_comm _ _ _ _ hwS₀.2.1.1] using hih
  | @capp C C' _ w D E _ ih =>
    intro Γ Δ X Sₓ S₀ heq hS₀; subst heq
    have hwS₀ := SubShape.wf hS₀
    have h₁ := ih rfl hS₀
    rw [ExistType.substTy_openCapt_comm _ _ _ _ hwS₀.2.1.1]
    exact .capp h₁
  | @letin C _ t u T E L ht _ hE ih₁ ih₂ =>
    intro Γ Δ X Sₓ S₀ heq hS₀; subst heq
    have hwS₀ := SubShape.wf hS₀
    have hnd := ht.wf.1.nodupKeys
    refine .letin (insert X L) (ih₁ rfl hS₀) (fun z hz => ?_)
      (ExistType.wf_substTy hnd hE hwS₀.2.1)
    simp only [Finset.mem_insert, not_or] at hz
    have hih := ih₂ z hz.2 (Γ := ⟨z, .ty T⟩ :: Γ) rfl hS₀
    simpa [Term.substTy_openTmVar_comm _ _ _ _ hwS₀.2.1.1] using hih
  | @unpack C _ t u T F L ht _ hF ih₁ ih₂ =>
    intro Γ Δ X Sₓ S₀ heq hS₀; subst heq
    have hwS₀ := SubShape.wf hS₀
    have hnd := ht.wf.1.nodupKeys
    refine .unpack (insert X L) (ih₁ rfl hS₀) (fun c hc z hz => ?_)
      (ExistType.wf_substTy hnd hF hwS₀.2.1)
    simp only [Finset.mem_insert, not_or] at hc hz
    have hih := ih₂ c hc.2 z (by simp [hz.1, hz.2.2])
      (Γ := ⟨z, .ty (T.openCaptVar 0 c)⟩ :: ⟨c, .capt .star⟩ :: Γ) rfl hS₀
    simpa [CaptType.substTy_openCapt_comm _ _ _ _ hwS₀.2.1.1,
      Term.substTy_openTmVar_comm _ _ _ _ hwS₀.2.1.1,
      Term.substTy_openCapt_comm _ _ _ _ hwS₀.2.1.1] using hih

/-- Generalized capture-set substitution preservation for `Typing`. -/
theorem Typing.substCapt_eq {C : CaptureSet Var} {E_ctx : Env Var} {t : Term Var}
    {E : ExistType Var} (h : Typing C E_ctx t E) :
    ∀ {Γ Δ : Env Var} {c : Var} {B_c : CaptureBound Var} {C₀ : CaptureSet Var},
      E_ctx = Γ ++ ⟨c, .capt B_c⟩ :: Δ → SubBound Δ (.set C₀) B_c →
      Typing (C.substCapt c C₀) (Context.mapVal (·.substCapt c C₀) Γ ++ Δ)
        (t.substCapt c C₀) (E.substCapt c C₀) := by
  induction h with
  | @var _ z S Cz hE hmem =>
    intro Γ Δ c B_c C₀ heq hB; subst heq
    have hE' := hE.substCapt hB.wf.2.1
    have hcΔ : c ∉ Context.dom Δ := hE.notMem_dom_right
    have hne : z ≠ c := by
      intro hzc; subst hzc
      rcases dlookup_append_cons_cases hE.nodupKeys hmem with ⟨_, hbad⟩ | ⟨hn, _⟩
      · cases hbad
      · exact hn rfl
    rw [captureSet_substCapt_singleton_tvar]
    change Typing _ _ (.var (.fvar z))
      (.ty (.mk (S.substCapt c C₀) (({Capture.tvar z} : CaptureSet Var).substCapt c C₀)))
    rw [captureSet_substCapt_singleton_tvar]
    rcases dlookup_mapVal_append_of_ne (f := (·.substCapt c C₀)) hE.nodupKeys hmem hne with
      ⟨hmap, _⟩ | ⟨hmap, hΔ⟩
    · exact .var hE' hmap
    · have hΔwf : EnvWf Δ := EnvWf.of_append hE |>.of_append (Γ := [⟨c, .capt B_c⟩])
      have hSwf : S.Wf Δ := (CaptType.wf_mk_iff.mp (hΔwf.lookup_ty_wf hΔ)).1
      rw [ShapeType.substCapt_of_notMem_fvCapt (ShapeType.notMem_fv_of_wf hSwf hcΔ).2.2]
      exact .var hE' hmap
  | @pack Cₚ C' _ z T hCₚ hEx hz ih =>
    intro Γ Δ c B_c C₀ heq hB; subst heq
    have hC₀lc : C₀.LC := CaptureSet.wf_lc hB.wf.2.1
    have hnd := hz.wf.1.nodupKeys
    have hCₚ' := CaptureSet.wf_substCapt hnd hCₚ hB.wf.2.1
    have hEx' : (ExistType.ex (T.substCapt c C₀)).Wf
        (Context.mapVal (·.substCapt c C₀) Γ ++ Δ) := ExistType.wf_substCapt hnd hEx hB.wf.2.1
    have hz' := ih rfl hB
    rw [captureSet_substCapt_empty]
    change Typing _ _ (.var (.fvar z)) (.ty ((T.openCapt 0 Cₚ).substCapt c C₀)) at hz'
    rw [CaptType.substCapt_openCapt_comm _ _ _ _ hC₀lc] at hz'
    exact .pack hCₚ' hEx' hz'
  | sub _ hsub hC ih =>
    intro Γ Δ c B_c C₀ heq hB; subst heq
    exact .sub (ih rfl hB) (SubExist.substCapt hsub hB) (hC.substCapt hB)
  | @abs C _ T t E L hT hC hbody ih =>
    intro Γ Δ c B_c C₀ heq hB; subst heq
    have hC₀lc : C₀.LC := CaptureSet.wf_lc hB.wf.2.1
    obtain ⟨w, hw⟩ := HasFresh.fresh_exists L
    have hnd := (envWf_of_cons (hbody w hw).wf.1).nodupKeys
    rw [captureSet_substCapt_empty]
    refine .abs (insert c L) (CaptType.wf_substCapt hnd hT hB.wf.2.1)
      (CaptureSet.wf_substCapt hnd hC hB.wf.2.1) fun z hz => ?_
    simp only [Finset.mem_insert, not_or] at hz
    have hih := ih z hz.2 (Γ := ⟨z, .ty T⟩ :: Γ) rfl hB
    simpa [captureSet_substCapt_insert_tvar, Term.substCapt_openTmVar_comm _ _ _ _ hC₀lc,
      ExistType.substCapt_openTmVar_comm _ _ _ _ hC₀lc] using hih
  | @app C C' _ w z T E _ _ ih₁ ih₂ =>
    intro Γ Δ c B_c C₀ heq hB; subst heq
    have hC₀lc : C₀.LC := CaptureSet.wf_lc hB.wf.2.1
    have h₁ := ih₁ rfl hB
    have h₂ := ih₂ rfl hB
    rw [ExistType.substCapt_openTmVar_comm _ _ _ _ hC₀lc]
    exact .app h₁ h₂
  | @tabs C _ S t E L hS hC hbody ih =>
    intro Γ Δ c B_c C₀ heq hB; subst heq
    obtain ⟨Y, hY⟩ := HasFresh.fresh_exists L
    have hnd := (envWf_of_cons (hbody Y hY).wf.1).nodupKeys
    rw [captureSet_substCapt_empty]
    refine .tabs (insert c L) (ShapeType.wf_substCapt hnd hS hB.wf.2.1)
      (CaptureSet.wf_substCapt hnd hC hB.wf.2.1) fun X hX => ?_
    simp only [Finset.mem_insert, not_or] at hX
    have hih := ih X hX.2 (Γ := ⟨X, .sub S⟩ :: Γ) rfl hB
    simpa [Term.substCapt_openTy_comm, ExistType.substCapt_openTy_comm] using hih
  | @tapp C C' _ w S E _ ih =>
    intro Γ Δ c B_c C₀ heq hB; subst heq
    have h₁ := ih rfl hB
    rw [ExistType.substCapt_openTy_comm]
    exact .tapp h₁
  | @cabs C _ B t E L hB' hC hbody ih =>
    intro Γ Δ c B_c C₀ heq hB; subst heq
    have hC₀lc : C₀.LC := CaptureSet.wf_lc hB.wf.2.1
    obtain ⟨e, he⟩ := HasFresh.fresh_exists L
    have hnd := (envWf_of_cons (hbody e he).wf.1).nodupKeys
    rw [captureSet_substCapt_empty]
    refine .cabs (insert c L) (CaptureBound.wf_substCapt hnd hB' hB.wf.2.1)
      (CaptureSet.wf_substCapt hnd hC hB.wf.2.1) fun d hd => ?_
    simp only [Finset.mem_insert, not_or] at hd
    have hih := ih d hd.2 (Γ := ⟨d, .capt B⟩ :: Γ) rfl hB
    simpa [Term.substCapt_openCapt_comm _ _ _ _ hC₀lc,
      ExistType.substCapt_openCapt_comm _ _ _ _ hC₀lc,
      captureSet_substCapt_singleton_cvar_ne hd.1] using hih
  | @capp C C' _ w D E _ ih =>
    intro Γ Δ c B_c C₀ heq hB; subst heq
    have hC₀lc : C₀.LC := CaptureSet.wf_lc hB.wf.2.1
    have h₁ := ih rfl hB
    rw [ExistType.substCapt_openCapt_comm _ _ _ _ hC₀lc]
    exact .capp h₁
  | @letin C _ t u T E L ht _ hE ih₁ ih₂ =>
    intro Γ Δ c B_c C₀ heq hB; subst heq
    have hC₀lc : C₀.LC := CaptureSet.wf_lc hB.wf.2.1
    have hnd := ht.wf.1.nodupKeys
    refine .letin (insert c L) (ih₁ rfl hB) (fun z hz => ?_)
      (ExistType.wf_substCapt hnd hE hB.wf.2.1)
    simp only [Finset.mem_insert, not_or] at hz
    have hih := ih₂ z hz.2 (Γ := ⟨z, .ty T⟩ :: Γ) rfl hB
    simpa [Term.substCapt_openTmVar_comm _ _ _ _ hC₀lc] using hih
  | @unpack C _ t u T F L ht _ hF ih₁ ih₂ =>
    intro Γ Δ c B_c C₀ heq hB; subst heq
    have hC₀lc : C₀.LC := CaptureSet.wf_lc hB.wf.2.1
    have hnd := ht.wf.1.nodupKeys
    refine .unpack (insert c L) (ih₁ rfl hB) (fun d hd z hz => ?_)
      (ExistType.wf_substCapt hnd hF hB.wf.2.1)
    simp only [Finset.mem_insert, not_or] at hd hz
    have hih := ih₂ d hd.2 z (by simp [hz.1, hz.2.2])
      (Γ := ⟨z, .ty (T.openCaptVar 0 d)⟩ :: ⟨d, .capt .star⟩ :: Γ) rfl hB
    simpa [CaptType.substCapt_openCapt_comm _ _ _ _ hC₀lc,
      Term.substCapt_openTmVar_comm _ _ _ _ hC₀lc,
      Term.substCapt_openCapt_comm _ _ _ _ hC₀lc,
      captureSet_substCapt_singleton_cvar_ne hd.1] using hih

/-- Head term-variable substitution preservation for `Typing`. -/
theorem Typing.substTmVar {C : CaptureSet Var} {Γ : Env Var} {x y : Var}
    {Sₓ Sᵧ : ShapeType Var} {Cₓ Cᵧ : CaptureSet Var} {t : Term Var} {E : ExistType Var}
    (h : Typing C (⟨x, .ty (.mk Sₓ Cₓ)⟩ :: Γ) t E)
    (hy : Binding.ty (.mk Sᵧ Cᵧ) ∈ Γ.dlookup y)
    (hSsub : SubShape Γ Sᵧ Sₓ) (hCsub : Subcapt Γ {.tvar y} Cₓ) :
    Typing (C.substTmVar x y) Γ (t.substTmVar x y) (E.substTmVar x y) := by
  simpa using h.substTmVar_eq (Γ := []) rfl hy hSsub hCsub

/-- Head type substitution preservation for `Typing`. -/
theorem Typing.substTy {C : CaptureSet Var} {Γ : Env Var} {X : Var}
    {Sₓ S₀ : ShapeType Var} {t : Term Var} {E : ExistType Var}
    (h : Typing C (⟨X, .sub Sₓ⟩ :: Γ) t E) (hS₀ : SubShape Γ S₀ Sₓ) :
    Typing C Γ (t.substTy X S₀) (E.substTy X S₀) := by
  simpa using h.substTy_eq (Γ := []) rfl hS₀

/-- Head capture-set substitution preservation for `Typing`. -/
theorem Typing.substCapt {C : CaptureSet Var} {Γ : Env Var} {c : Var}
    {B_c : CaptureBound Var} {C₀ : CaptureSet Var} {t : Term Var} {E : ExistType Var}
    (h : Typing C (⟨c, .capt B_c⟩ :: Γ) t E) (hB : SubBound Γ (.set C₀) B_c) :
    Typing (C.substCapt c C₀) Γ (t.substCapt c C₀) (E.substCapt c C₀) := by
  simpa using h.substCapt_eq (Γ := []) rfl hB

/-! ### Typing Inversion Lemmas -/

omit [HasFresh Var] in
/-- Inversion for variable typing (`var`). -/
theorem Typing.var_inv {C : CaptureSet Var} {Γ : Env Var} {x : Var} {E : ExistType Var}
    (h : Typing C Γ (.var (.fvar x)) E) :
    ∃ S Cₓ, Binding.ty (.mk S Cₓ) ∈ Γ.dlookup x ∧
      Subcapt Γ {.tvar x} C ∧ SubExist Γ (.ty (.mk S {.tvar x})) E := by
  generalize heq : Term.var (.fvar x) = t at h
  induction h with
  | var hΓ hmem =>
    cases heq
    have hx := CaptureSet.wf_singleton_tvar hmem
    have hS := (CaptType.wf_mk_iff.mp (hΓ.lookup_ty_wf hmem)).1
    exact ⟨_, _, hmem, .refl hΓ hx, .capt (.refl hΓ hS) (.refl hΓ hx)⟩
  | sub _ hsub hC ih =>
    rcases ih heq with ⟨S, Cₓ, hmem, hCx, hE⟩
    exact ⟨S, Cₓ, hmem, .trans hCx hC, SubExist.trans hE hsub⟩
  | pack | abs | app | tabs | tapp | cabs | capp | letin | unpack => cases heq

/-- Inversion for term abstraction (`abs`). -/
theorem Typing.abs_inv {C : CaptureSet Var} {Γ : Env Var} {T : CaptType Var} {t : Term Var}
    {E : ExistType Var} (h : Typing C Γ (.abs T t) E) :
    ∃ C_f E_f, T.Wf Γ ∧ C_f.Wf Γ ∧
      (∃ L : Finset Var, ∀ x ∉ L,
        Typing (insert (.tvar x) C_f) (⟨x, .ty T⟩ :: Γ) (t.openTmVar 0 x) (E_f.openTmVar 0 x)) ∧
      SubExist Γ (.ty (.mk (.allTerm T E_f) C_f)) E := by
  generalize heq : Term.abs T t = s at h
  induction h with
  | abs L hT hC hbody =>
    cases heq
    have hw := (Typing.abs L hT hC hbody).wf
    exact ⟨_, _, hT, hC, ⟨L, hbody⟩, SubExist.refl hw.1 hw.2.2.2⟩
  | sub _ hsub _ ih =>
    rcases ih heq with ⟨C_f, E_f, hT, hCf, hbody, hE⟩
    exact ⟨C_f, E_f, hT, hCf, hbody, SubExist.trans hE hsub⟩
  | var | pack | app | tabs | tapp | cabs | capp | letin | unpack => cases heq

/-- Inversion for type abstraction (`tabs`). -/
theorem Typing.tabs_inv {C : CaptureSet Var} {Γ : Env Var} {S : ShapeType Var} {t : Term Var}
    {E : ExistType Var} (h : Typing C Γ (.tabs S t) E) :
    ∃ C_f E_f, S.Wf Γ ∧ C_f.Wf Γ ∧
      (∃ L : Finset Var, ∀ X ∉ L,
        Typing C_f (⟨X, .sub S⟩ :: Γ) (t.openTyVar 0 X) (E_f.openTyVar 0 X)) ∧
      SubExist Γ (.ty (.mk (.allType S E_f) C_f)) E := by
  generalize heq : Term.tabs S t = s at h
  induction h with
  | tabs L hS hC hbody =>
    cases heq
    have hw := (Typing.tabs L hS hC hbody).wf
    exact ⟨_, _, hS, hC, ⟨L, hbody⟩, SubExist.refl hw.1 hw.2.2.2⟩
  | sub _ hsub _ ih =>
    rcases ih heq with ⟨C_f, E_f, hS, hCf, hbody, hE⟩
    exact ⟨C_f, E_f, hS, hCf, hbody, SubExist.trans hE hsub⟩
  | var | pack | abs | app | tapp | cabs | capp | letin | unpack => cases heq

/-- Inversion for capture abstraction (`cabs`). -/
theorem Typing.cabs_inv {C : CaptureSet Var} {Γ : Env Var} {B : CaptureBound Var} {t : Term Var}
    {E : ExistType Var} (h : Typing C Γ (.cabs B t) E) :
    ∃ C_f E_f, B.Wf Γ ∧ C_f.Wf Γ ∧
      (∃ L : Finset Var, ∀ c ∉ L,
        Typing C_f (⟨c, .capt B⟩ :: Γ) (t.openCaptVar 0 c) (E_f.openCaptVar 0 c)) ∧
      SubExist Γ (.ty (.mk (.allCapt B E_f) C_f)) E := by
  generalize heq : Term.cabs B t = s at h
  induction h with
  | cabs L hB hC hbody =>
    cases heq
    have hw := (Typing.cabs L hB hC hbody).wf
    exact ⟨_, _, hB, hC, ⟨L, hbody⟩, SubExist.refl hw.1 hw.2.2.2⟩
  | sub _ hsub _ ih =>
    rcases ih heq with ⟨C_f, E_f, hB, hCf, hbody, hE⟩
    exact ⟨C_f, E_f, hB, hCf, hbody, SubExist.trans hE hsub⟩
  | var | pack | abs | app | tabs | tapp | capp | letin | unpack => cases heq

/-- Inversion for existential packing (`pack`). -/
theorem Typing.pack_inv {C Cₚ : CaptureSet Var} {Γ : Env Var} {y : Var} {E : ExistType Var}
    (h : Typing C Γ (.pack Cₚ (.fvar y)) E) :
    ∃ T C', Cₚ.Wf Γ ∧ (ExistType.ex T).Wf Γ ∧
      Typing C' Γ (.var (.fvar y)) (.ty (T.openCapt 0 Cₚ)) ∧
      SubExist Γ (.ex T) E := by
  generalize heq : Term.pack Cₚ (.fvar y) = s at h
  induction h with
  | pack hCₚ hEx hy =>
    cases heq
    exact ⟨_, _, hCₚ, hEx, hy, SubExist.refl hy.wf.1 hEx⟩
  | sub _ hsub _ ih =>
    rcases ih heq with ⟨T, C', hCₚ, hEx, hy, hE⟩
    exact ⟨T, C', hCₚ, hEx, hy, SubExist.trans hE hsub⟩
  | var | abs | app | tabs | tapp | cabs | capp | letin | unpack => cases heq

/-- Inversion for term application (`app`). -/
theorem Typing.app_inv {C : CaptureSet Var} {Γ : Env Var} {x y : Var} {E : ExistType Var}
    (h : Typing C Γ (.app (.fvar x) (.fvar y)) E) :
    ∃ C' T E_r C_f,
      Typing C' Γ (.var (.fvar x)) (.ty (.mk (.allTerm T E_r) C_f)) ∧
      Typing C' Γ (.var (.fvar y)) (.ty T) ∧
      Subcapt Γ C' C ∧ SubExist Γ (E_r.openTmVar 0 y) E := by
  generalize heq : Term.app (.fvar x) (.fvar y) = s at h
  induction h with
  | app hx hy =>
    cases heq
    have hw := (Typing.app hx hy).wf
    exact ⟨_, _, _, _, hx, hy, .refl hw.1 hw.2.1, SubExist.refl hw.1 hw.2.2.2⟩
  | sub _ hsub hC ih =>
    rcases ih heq with ⟨C', T, E_r, C_f, hx, hy, hC', hE⟩
    exact ⟨C', T, E_r, C_f, hx, hy, .trans hC' hC, SubExist.trans hE hsub⟩
  | var | pack | abs | tabs | tapp | cabs | capp | letin | unpack => cases heq

/-- Inversion for type application (`tapp`). -/
theorem Typing.tapp_inv {C : CaptureSet Var} {Γ : Env Var} {x : Var} {S : ShapeType Var}
    {E : ExistType Var} (h : Typing C Γ (.tapp (.fvar x) S) E) :
    ∃ C' E_r C_f,
      Typing C' Γ (.var (.fvar x)) (.ty (.mk (.allType S E_r) C_f)) ∧
      Subcapt Γ C' C ∧ SubExist Γ (E_r.openTy 0 S) E := by
  generalize heq : Term.tapp (.fvar x) S = s at h
  induction h with
  | tapp hx =>
    cases heq
    have hw := (Typing.tapp hx).wf
    exact ⟨_, _, _, hx, .refl hw.1 hw.2.1, SubExist.refl hw.1 hw.2.2.2⟩
  | sub _ hsub hC ih =>
    rcases ih heq with ⟨C', E_r, C_f, hx, hC', hE⟩
    exact ⟨C', E_r, C_f, hx, .trans hC' hC, SubExist.trans hE hsub⟩
  | var | pack | abs | app | tabs | cabs | capp | letin | unpack => cases heq

/-- Inversion for capture application (`capp`). -/
theorem Typing.capp_inv {C D : CaptureSet Var} {Γ : Env Var} {x : Var} {E : ExistType Var}
    (h : Typing C Γ (.capp (.fvar x) D) E) :
    ∃ C' E_r C_f,
      Typing C' Γ (.var (.fvar x)) (.ty (.mk (.allCapt (.set D) E_r) C_f)) ∧
      Subcapt Γ C' C ∧ SubExist Γ (E_r.openCapt 0 D) E := by
  generalize heq : Term.capp (.fvar x) D = s at h
  induction h with
  | capp hx =>
    cases heq
    have hw := (Typing.capp hx).wf
    exact ⟨_, _, _, hx, .refl hw.1 hw.2.1, SubExist.refl hw.1 hw.2.2.2⟩
  | sub _ hsub hC ih =>
    rcases ih heq with ⟨C', E_r, C_f, hx, hC', hE⟩
    exact ⟨C', E_r, C_f, hx, .trans hC' hC, SubExist.trans hE hsub⟩
  | var | pack | abs | app | tabs | tapp | cabs | letin | unpack => cases heq

/-- Inversion for let-binding (`let`). -/
theorem Typing.letin_inv {C : CaptureSet Var} {Γ : Env Var} {t u : Term Var} {E : ExistType Var}
    (h : Typing C Γ (.letin t u) E) :
    ∃ C' T E', Typing C' Γ t (.ty T) ∧
      (∃ L : Finset Var, ∀ x ∉ L, Typing C' (⟨x, .ty T⟩ :: Γ) (u.openTmVar 0 x) E') ∧
      E'.Wf Γ ∧ Subcapt Γ C' C ∧ SubExist Γ E' E := by
  generalize heq : Term.letin t u = s at h
  induction h with
  | letin L ht hu hE =>
    cases heq
    have hw := ht.wf
    exact ⟨_, _, _, ht, ⟨L, hu⟩, hE, .refl hw.1 hw.2.1, SubExist.refl hw.1 hE⟩
  | sub _ hsub hC ih =>
    rcases ih heq with ⟨C', T, E', ht, hu, hE', hC', hE⟩
    exact ⟨C', T, E', ht, hu, hE', .trans hC' hC, SubExist.trans hE hsub⟩
  | var | pack | abs | app | tabs | tapp | cabs | capp | unpack => cases heq

/-- Inversion for existential unpack (`let-e`). -/
theorem Typing.unpack_inv {C : CaptureSet Var} {Γ : Env Var} {t u : Term Var} {E : ExistType Var}
    (h : Typing C Γ (.unpack t u) E) :
    ∃ C' T F', Typing C' Γ t (.ex T) ∧
      (∃ L : Finset Var, ∀ c ∉ L, ∀ x ∉ insert c L,
        Typing C' (⟨x, .ty (T.openCaptVar 0 c)⟩ :: ⟨c, .capt .star⟩ :: Γ)
          ((u.openCaptVar 0 c).openTmVar 0 x) F') ∧
      F'.Wf Γ ∧ Subcapt Γ C' C ∧ SubExist Γ F' E := by
  generalize heq : Term.unpack t u = s at h
  induction h with
  | unpack L ht hu hF =>
    cases heq
    have hw := ht.wf
    exact ⟨_, _, _, ht, ⟨L, hu⟩, hF, .refl hw.1 hw.2.1, SubExist.refl hw.1 hF⟩
  | sub _ hsub hC ih =>
    rcases ih heq with ⟨C', T, F', ht, hu, hF', hC', hE⟩
    exact ⟨C', T, F', ht, hu, hF', .trans hC' hC, SubExist.trans hE hsub⟩
  | var | pack | abs | app | tabs | tapp | cabs | capp | letin => cases heq

/-! ### Canonical Forms and Disjointness -/

omit [HasFresh Var] in
/-- A variable can never be typed with an existential type. -/
theorem Typing.not_var_ex {C : CaptureSet Var} {Γ : Env Var} {x : Var} {T : CaptType Var}
    (h : Typing C Γ (.var (.fvar x)) (.ex T)) : False := by
  rcases h.var_inv with ⟨_, _, _, _, hsub⟩
  exact SubExist.not_ty_ex hsub

/-- An existential pack can never be typed with a non-existential capturing type. -/
theorem Typing.not_pack_ty {C Cₚ : CaptureSet Var} {Γ : Env Var} {y : TmVar Var}
    {T : CaptType Var} (h : Typing C Γ (.pack Cₚ y) (.ty T)) : False := by
  cases y with
  | bvar i => exact absurd h.wf.2.2.1.2 (by simp)
  | fvar z =>
    rcases h.pack_inv with ⟨_, _, _, _, _, hsub⟩
    exact SubExist.not_ex_ty hsub

/-- Canonical form for values of dependent term-function type. -/
theorem Typing.canonical_form_fun {C C_f : CaptureSet Var} {Γ : Env Var} {v : Term Var}
    {T : CaptType Var} {E : ExistType Var}
    (h : Typing C Γ v (.ty (.mk (.allTerm T E) C_f))) (hv : v.IsVal) :
    ∃ T₁ t, v = .abs T₁ t := by
  cases hv with
  | abs T₁ t => exact ⟨T₁, t, rfl⟩
  | tabs S₁ t =>
    rcases h.tabs_inv with ⟨_, _, _, _, _, hsub⟩
    rcases SubShape.allType_left_inv (SubExist.ty_inv hsub).1 with hbad | ⟨_, _, hbad, _⟩ <;>
      cases hbad
  | cabs B₁ t =>
    rcases h.cabs_inv with ⟨_, _, _, _, _, hsub⟩
    rcases SubShape.allCapt_left_inv (SubExist.ty_inv hsub).1 with hbad | ⟨_, _, hbad, _⟩ <;>
      cases hbad
  | pack Cₚ y => exact False.elim h.not_pack_ty

/-- Canonical form for values of type-polymorphic function type. -/
theorem Typing.canonical_form_tfun {C C_f : CaptureSet Var} {Γ : Env Var} {v : Term Var}
    {S : ShapeType Var} {E : ExistType Var}
    (h : Typing C Γ v (.ty (.mk (.allType S E) C_f))) (hv : v.IsVal) :
    ∃ S₁ t, v = .tabs S₁ t := by
  cases hv with
  | tabs S₁ t => exact ⟨S₁, t, rfl⟩
  | abs T₁ t =>
    rcases h.abs_inv with ⟨_, _, _, _, _, hsub⟩
    rcases SubShape.allTerm_left_inv (SubExist.ty_inv hsub).1 with hbad | ⟨_, _, hbad, _⟩ <;>
      cases hbad
  | cabs B₁ t =>
    rcases h.cabs_inv with ⟨_, _, _, _, _, hsub⟩
    rcases SubShape.allCapt_left_inv (SubExist.ty_inv hsub).1 with hbad | ⟨_, _, hbad, _⟩ <;>
      cases hbad
  | pack Cₚ y => exact False.elim h.not_pack_ty

/-- Canonical form for values of capture-polymorphic function type. -/
theorem Typing.canonical_form_cfun {C C_f : CaptureSet Var} {Γ : Env Var} {v : Term Var}
    {B : CaptureBound Var} {E : ExistType Var}
    (h : Typing C Γ v (.ty (.mk (.allCapt B E) C_f))) (hv : v.IsVal) :
    ∃ B₁ t, v = .cabs B₁ t := by
  cases hv with
  | cabs B₁ t => exact ⟨B₁, t, rfl⟩
  | abs T₁ t =>
    rcases h.abs_inv with ⟨_, _, _, _, _, hsub⟩
    rcases SubShape.allTerm_left_inv (SubExist.ty_inv hsub).1 with hbad | ⟨_, _, hbad, _⟩ <;>
      cases hbad
  | tabs S₁ t =>
    rcases h.tabs_inv with ⟨_, _, _, _, _, hsub⟩
    rcases SubShape.allType_left_inv (SubExist.ty_inv hsub).1 with hbad | ⟨_, _, hbad, _⟩ <;>
      cases hbad
  | pack Cₚ y => exact False.elim h.not_pack_ty

/-- Canonical form for values of existential type. -/
theorem Typing.canonical_form_exist {C : CaptureSet Var} {Γ : Env Var} {v : Term Var}
    {T : CaptType Var} (h : Typing C Γ v (.ex T)) (hv : v.IsVal) :
    ∃ Cₚ y, v = .pack Cₚ (.fvar y) := by
  cases hv with
  | pack Cₚ y =>
    cases y with
    | bvar i => exact absurd h.wf.2.2.1.2 (by simp)
    | fvar z => exact ⟨Cₚ, z, rfl⟩
  | abs T₁ t =>
    rcases h.abs_inv with ⟨_, _, _, _, _, hsub⟩
    exact absurd hsub SubExist.not_ty_ex
  | tabs S₁ t =>
    rcases h.tabs_inv with ⟨_, _, _, _, _, hsub⟩
    exact absurd hsub SubExist.not_ty_ex
  | cabs B₁ t =>
    rcases h.cabs_inv with ⟨_, _, _, _, _, hsub⟩
    exact absurd hsub SubExist.not_ty_ex

end WithFresh

end Papers.arxiv_2601_03768
