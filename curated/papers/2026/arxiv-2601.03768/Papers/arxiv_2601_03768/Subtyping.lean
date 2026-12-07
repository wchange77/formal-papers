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

public import Cslib.Foundations.Data.HasFresh
public import Papers.arxiv_2601_03768.Subcapt

/-!
# System Capless: Subtyping Metatheory

This module formalizes the subtyping judgments of System Capless (`fig:all-typing`,
`main.tex:1153-1200`) for shape types (`SubShape`), capturing types (`SubCaptTy`), and
existential types (`SubExist`), reusing `Cslib.HasFresh` for cofinite binder freshness.

## Main definitions

* `Sub`: unified subtyping judgment over shape types (`Sum.inl`) and existential types (`Sum.inr`),
  implementing all nine rules (`top`, `refl`, `trans`, `tvar`, `fun`, `tfun`, `cfun`, `capt`,
  `exist`).
* `SubShape`: shape-type subtyping `Γ ⊢ S₁ <: S₂`.
* `SubExist`: existential-type subtyping `Γ ⊢ E₁ <: E₂`.
* `SubCaptTy`: capturing-type subtyping `Γ ⊢ S₁ ∧ C₁ <: S₂ ∧ C₂`.

## Main results

* Regularity (`wf`), reflexivity, transitivity, weakening, narrowing (`narrow_ty`, `narrow_sub`,
  `narrow_capt`), and substitution preservation (`substTmVar`, `substTy`, `substCapt`).
* Subtyping inversion (`top_inv`, `fun_inv`, `tfun_inv`, `cfun_inv`, `ty_inv`, `ex_inv`).
-/

public section

namespace Papers.arxiv_2601_03768

open Cslib Cslib.LambdaCalculus.LocallyNameless

universe u

variable {Var : Type u} [DecidableEq Var]

/-! ### Subtyping Definitions -/

/-- Unified subtyping judgment for shape types (`Sum.inl`) and existential types (`Sum.inr`),
matching all nine subtyping rules of `fig:all-typing` (`main.tex:1153-1200`). -/
inductive Sub : Env Var → Sum (ShapeType Var) (ExistType Var) →
    Sum (ShapeType Var) (ExistType Var) → Prop
  /-- Top rule (`top`): `Γ ⊢ S <: ⊤`. -/
  | top {Γ S} : EnvWf Γ → S.Wf Γ → Sub Γ (.inl S) (.inl .top)
  /-- Reflexivity (`refl`): `Γ ⊢ S <: S`. -/
  | refl {Γ S} : EnvWf Γ → S.Wf Γ → Sub Γ (.inl S) (.inl S)
  /-- Transitivity (`trans`): `Γ ⊢ S₁ <: S₂` and `Γ ⊢ S₂ <: S₃` imply `Γ ⊢ S₁ <: S₃`. -/
  | trans {Γ S₁ S₂ S₃} :
      Sub Γ (.inl S₁) (.inl S₂) → Sub Γ (.inl S₂) (.inl S₃) → Sub Γ (.inl S₁) (.inl S₃)
  /-- Type-variable upper bound (`tvar`): `X <: S ∈ Γ ⟹ Γ ⊢ X <: S`. -/
  | tvar {Γ X S} : EnvWf Γ → Binding.sub S ∈ Γ.dlookup X → Sub Γ (.inl (.fvar X)) (.inl S)
  /-- Dependent term-function subtyping (`fun`). -/
  | func {Γ T₁ T₂ E₁ E₂} (L : Finset Var) :
      Sub Γ (.inl T₂.shape) (.inl T₁.shape) →
      Subcapt Γ T₂.capt T₁.capt →
      (∀ x ∉ L, Sub (⟨x, .ty T₂⟩ :: Γ) (.inr (E₁.openTmVar 0 x)) (.inr (E₂.openTmVar 0 x))) →
      Sub Γ (.inl (.allTerm T₁ E₁)) (.inl (.allTerm T₂ E₂))
  /-- Type-polymorphic function subtyping (`tfun`). -/
  | tfun {Γ S₁ S₂ E₁ E₂} (L : Finset Var) :
      Sub Γ (.inl S₂) (.inl S₁) →
      (∀ X ∉ L, Sub (⟨X, .sub S₂⟩ :: Γ) (.inr (E₁.openTyVar 0 X)) (.inr (E₂.openTyVar 0 X))) →
      Sub Γ (.inl (.allType S₁ E₁)) (.inl (.allType S₂ E₂))
  /-- Capture-polymorphic function subtyping (`cfun`). -/
  | cfun {Γ B₁ B₂ E₁ E₂} (L : Finset Var) :
      SubBound Γ B₂ B₁ →
      (∀ c ∉ L, Sub (⟨c, .capt B₂⟩ :: Γ) (.inr (E₁.openCaptVar 0 c)) (.inr (E₂.openCaptVar 0 c))) →
      Sub Γ (.inl (.allCapt B₁ E₁)) (.inl (.allCapt B₂ E₂))
  /-- Capturing-type subtyping (`capt`): `Γ ⊢ S₁ ∧ C₁ <: S₂ ∧ C₂`. -/
  | capt {Γ S₁ S₂ C₁ C₂} :
      Sub Γ (.inl S₁) (.inl S₂) →
      Subcapt Γ C₁ C₂ →
      Sub Γ (.inr (.ty (.mk S₁ C₁))) (.inr (.ty (.mk S₂ C₂)))
  /-- Existential subtyping (`exist`): `(Γ, c <: *) ⊢ T₁ <: T₂ ⟹ Γ ⊢ ∃ c. T₁ <: ∃ c. T₂`. -/
  | exist {Γ T₁ T₂} (L : Finset Var) :
      EnvWf Γ →
      (∀ c ∉ L, Sub (⟨c, .capt .star⟩ :: Γ)
        (.inr (.ty (T₁.openCaptVar 0 c))) (.inr (.ty (T₂.openCaptVar 0 c)))) →
      Sub Γ (.inr (.ex T₁)) (.inr (.ex T₂))

/-- Shape-type subtyping `Γ ⊢ S₁ <: S₂`. -/
abbrev SubShape (Γ : Env Var) (S₁ S₂ : ShapeType Var) : Prop :=
  Sub Γ (.inl S₁) (.inl S₂)

/-- Existential-type subtyping `Γ ⊢ E₁ <: E₂`. -/
abbrev SubExist (Γ : Env Var) (E₁ E₂ : ExistType Var) : Prop :=
  Sub Γ (.inr E₁) (.inr E₂)

/-- Capturing-type subtyping `Γ ⊢ T₁ <: T₂` (`capt`). -/
@[expose] def SubCaptTy (Γ : Env Var) (T₁ T₂ : CaptType Var) : Prop :=
  SubShape Γ T₁.shape T₂.shape ∧ Subcapt Γ T₁.capt T₂.capt

/-- Well-formedness predicate lifted to `Sum (ShapeType Var) (ExistType Var)`. -/
@[expose] def SumTypeWf (Γ : Env Var) : Sum (ShapeType Var) (ExistType Var) → Prop
  | .inl S => S.Wf Γ
  | .inr E => E.Wf Γ

/-- Term-variable substitution lifted to `Sum (ShapeType Var) (ExistType Var)`. -/
@[expose] def sumSubstTmVar (x y : Var) :
    Sum (ShapeType Var) (ExistType Var) → Sum (ShapeType Var) (ExistType Var)
  | .inl S => .inl (S.substTmVar x y)
  | .inr E => .inr (E.substTmVar x y)

/-- Type-variable substitution lifted to `Sum (ShapeType Var) (ExistType Var)`. -/
@[expose] def sumSubstTy (X : Var) (S₀ : ShapeType Var) :
    Sum (ShapeType Var) (ExistType Var) → Sum (ShapeType Var) (ExistType Var)
  | .inl S => .inl (S.substTy X S₀)
  | .inr E => .inr (E.substTy X S₀)

/-- Capture-variable substitution lifted to `Sum (ShapeType Var) (ExistType Var)`. -/
@[expose] def sumSubstCapt (c : Var) (C₀ : CaptureSet Var) :
    Sum (ShapeType Var) (ExistType Var) → Sum (ShapeType Var) (ExistType Var)
  | .inl S => .inl (S.substCapt c C₀)
  | .inr E => .inr (E.substCapt c C₀)

/-! ### Reflexivity, Transitivity, and Basic Inversion -/

/-- Reflexivity of capturing-type subtyping. -/
theorem SubCaptTy.refl {Γ : Env Var} {T : CaptType Var} (hΓ : EnvWf Γ) (hT : T.Wf Γ) :
    SubCaptTy Γ T T := by
  cases T with
  | mk S C =>
    rw [CaptType.wf_mk_iff] at hT
    exact ⟨.refl hΓ hT.1, .refl hΓ hT.2⟩

/-- Transitivity of capturing-type subtyping. -/
theorem SubCaptTy.trans {Γ : Env Var} {T₁ T₂ T₃ : CaptType Var}
    (h₁ : SubCaptTy Γ T₁ T₂) (h₂ : SubCaptTy Γ T₂ T₃) : SubCaptTy Γ T₁ T₃ :=
  ⟨.trans h₁.1 h₂.1, .trans h₁.2 h₂.2⟩

/-- Lifting `SubCaptTy` into `SubExist`. -/
theorem SubCaptTy.toSubExist {Γ : Env Var} {T₁ T₂ : CaptType Var} (h : SubCaptTy Γ T₁ T₂) :
    SubExist Γ (.ty T₁) (.ty T₂) := by
  cases T₁; cases T₂; exact .capt h.1 h.2

/-- Inversion of `SubExist` on two capturing types. -/
theorem SubExist.ty_inv {Γ : Env Var} {T₁ T₂ : CaptType Var}
    (h : SubExist Γ (.ty T₁) (.ty T₂)) : SubCaptTy Γ T₁ T₂ := by
  cases h with
  | capt hS hC => exact ⟨hS, hC⟩

/-- Inversion of `SubExist` on two existential types. -/
theorem SubExist.ex_inv {Γ : Env Var} {T₁ T₂ : CaptType Var}
    (h : SubExist Γ (.ex T₁) (.ex T₂)) :
    ∃ L : Finset Var, ∀ c ∉ L,
      SubCaptTy (⟨c, .capt .star⟩ :: Γ) (T₁.openCaptVar 0 c) (T₂.openCaptVar 0 c) := by
  cases h with
  | exist L _ hT => exact ⟨L, fun c hc => SubExist.ty_inv (hT c hc)⟩

/-- No capturing type is a subtype of an existential type. -/
theorem SubExist.not_ty_ex {Γ : Env Var} {T₁ T₂ : CaptType Var}
    (h : SubExist Γ (.ty T₁) (.ex T₂)) : False := by
  cases h

/-- No existential type is a subtype of a capturing type. -/
theorem SubExist.not_ex_ty {Γ : Env Var} {T₁ T₂ : CaptType Var}
    (h : SubExist Γ (.ex T₁) (.ty T₂)) : False := by
  cases h

/-- Reflexivity of existential subtyping (`refl`). -/
theorem SubExist.refl {Γ : Env Var} {E : ExistType Var} (hΓ : EnvWf Γ) (hE : E.Wf Γ) :
    SubExist Γ E E := by
  cases E with
  | ty T => exact (SubCaptTy.refl hΓ hE).toSubExist
  | ex T =>
    refine .exist (Context.dom Γ) hΓ fun c hc => ?_
    have hΓ' : EnvWf (⟨c, .capt .star⟩ :: Γ) := EnvWf.capt hΓ trivial hc
    have hT' : (T.openCaptVar 0 c).Wf (⟨c, .capt .star⟩ :: Γ) := by
      have hex' : (ExistType.ex T).Wf (⟨c, .capt .star⟩ :: Γ) :=
        ExistType.wf_mono_env hE (by
          simpa using envKindLe_weaken (Γ := []) (Δ := [⟨c, .capt .star⟩]) (Θ := Γ) hΓ'.nodupKeys)
      exact ExistType.wf_ex_open hex'
        (CaptureSet.wf_singleton_cvar (B := .star) (by simp [List.dlookup]))
    exact (SubCaptTy.refl hΓ' hT').toSubExist

/-- Transitivity of existential subtyping (`trans`). -/
theorem SubExist.trans {Γ : Env Var} {E₁ E₂ E₃ : ExistType Var}
    (h₁ : SubExist Γ E₁ E₂) (h₂ : SubExist Γ E₂ E₃) : SubExist Γ E₁ E₃ := by
  cases h₁ with
  | capt hS₁ hC₁ =>
    cases h₂ with
    | capt hS₂ hC₂ => exact .capt (.trans hS₁ hS₂) (.trans hC₁ hC₂)
  | exist L₁ hΓ hT₁ =>
    cases h₂ with
    | exist L₂ _ hT₂ =>
      refine .exist (L₁ ∪ L₂) hΓ fun c hc => ?_
      simp only [Finset.mem_union, not_or] at hc
      exact ((SubExist.ty_inv (hT₁ c hc.1)).trans (SubExist.ty_inv (hT₂ c hc.2))).toSubExist

/-- Only `⊤` can be a supertype of `⊤`. -/
theorem SubShape.top_inv {Γ : Env Var} {S : ShapeType Var} (h : SubShape Γ .top S) :
    S = .top := by
  change Sub Γ (.inl .top) (.inl S) at h
  generalize heq₁ : Sum.inl (ShapeType.top : ShapeType Var) = a at h
  generalize heq₂ : Sum.inl S = b at h
  induction h generalizing S with
  | top => cases heq₂; rfl
  | refl => cases heq₁; cases heq₂; rfl
  | trans _ _ ih₁ ih₂ =>
    cases heq₁; cases heq₂
    have hm := ih₁ rfl rfl
    subst hm
    exact ih₂ rfl rfl
  | tvar | func | tfun | cfun | capt | exist => cases heq₁

/-! ### Regularity, Weakening, Narrowing, and Substitution -/

section WithFresh

variable [HasFresh Var]

/-- Every `Sub` derivation implies well-formedness of context and both types. -/
theorem Sub.wf {Γ : Env Var} {a b : Sum (ShapeType Var) (ExistType Var)} (h : Sub Γ a b) :
    EnvWf Γ ∧ SumTypeWf Γ a ∧ SumTypeWf Γ b := by
  induction h with
  | top hΓ hS => exact ⟨hΓ, hS, ShapeType.wf_top _⟩
  | refl hΓ hS => exact ⟨hΓ, hS, hS⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₁.2.1, ih₂.2.2⟩
  | tvar hΓ hmem => exact ⟨hΓ, ShapeType.wf_fvar hmem, hΓ.lookup_sub_wf hmem⟩
  | @func Γ T₁ T₂ E₁ E₂ L _ hC _ ihS ihE =>
    have hwC := hC.wf
    have hT₁ : T₁.Wf Γ := by
      cases T₁; exact CaptType.wf_mk_iff.mpr ⟨ihS.2.2, hwC.2.2⟩
    have hT₂ : T₂.Wf Γ := by
      cases T₂; exact CaptType.wf_mk_iff.mpr ⟨ihS.2.1, hwC.2.1⟩
    obtain ⟨x, hx⟩ := HasFresh.fresh_exists (L ∪ E₁.fvTm ∪ E₂.fvTm ∪ Context.dom Γ)
    simp only [Finset.mem_union, not_or] at hx
    have hwE := ihE x hx.1.1.1
    exact ⟨ihS.1,
      ShapeType.wf_allTerm_of_open hT₁
        (ExistType.wf_mono_env hwE.2.1
          (envKindLe_narrow_ty (Γ := []) (EnvWf.ty ihS.1 hT₂ hx.2).nodupKeys)) hx.1.1.2,
      ShapeType.wf_allTerm_of_open hT₂ hwE.2.2 hx.1.2⟩
  | @tfun Γ S₁ S₂ E₁ E₂ L _ _ ihS ihE =>
    obtain ⟨X, hX⟩ := HasFresh.fresh_exists (L ∪ E₁.fvTy ∪ E₂.fvTy ∪ Context.dom Γ)
    simp only [Finset.mem_union, not_or] at hX
    have hwE := ihE X hX.1.1.1
    exact ⟨ihS.1,
      ShapeType.wf_allType_of_open ihS.2.2
        (ExistType.wf_mono_env hwE.2.1
          (envKindLe_narrow_sub (Γ := []) (EnvWf.sub ihS.1 ihS.2.1 hX.2).nodupKeys)) hX.1.1.2,
      ShapeType.wf_allType_of_open ihS.2.1 hwE.2.2 hX.1.2⟩
  | @cfun Γ B₁ B₂ E₁ E₂ L hB _ ihE =>
    have hwB := hB.wf
    obtain ⟨c, hc⟩ := HasFresh.fresh_exists (L ∪ E₁.fvCapt ∪ E₂.fvCapt ∪ Context.dom Γ)
    simp only [Finset.mem_union, not_or] at hc
    have hwE := ihE c hc.1.1.1
    exact ⟨hwB.1,
      ShapeType.wf_allCapt_of_open hwB.2.2
        (ExistType.wf_mono_env hwE.2.1
          (envKindLe_narrow_capt (Γ := []) (EnvWf.capt hwB.1 hwB.2.1 hc.2).nodupKeys)) hc.1.1.2,
      ShapeType.wf_allCapt_of_open hwB.2.1 hwE.2.2 hc.1.2⟩
  | capt _ hC ihS =>
    have hwC := hC.wf
    exact ⟨ihS.1,
      CaptType.wf_mk_iff.mpr ⟨ihS.2.1, hwC.2.1⟩,
      CaptType.wf_mk_iff.mpr ⟨ihS.2.2, hwC.2.2⟩⟩
  | @exist Γ T₁ T₂ L hΓ _ ihT =>
    obtain ⟨c, hc⟩ := HasFresh.fresh_exists (L ∪ T₁.fvCapt ∪ T₂.fvCapt)
    simp only [Finset.mem_union, not_or] at hc
    have hwT := ihT c hc.1.1
    exact ⟨hΓ,
      ExistType.wf_ex_of_open hwT.2.1 hc.1.2,
      ExistType.wf_ex_of_open hwT.2.2 hc.2⟩

/-- Regularity for `SubShape`. -/
theorem SubShape.wf {Γ : Env Var} {S₁ S₂ : ShapeType Var} (h : SubShape Γ S₁ S₂) :
    EnvWf Γ ∧ S₁.Wf Γ ∧ S₂.Wf Γ :=
  Sub.wf h

/-- Regularity for `SubExist`. -/
theorem SubExist.wf {Γ : Env Var} {E₁ E₂ : ExistType Var} (h : SubExist Γ E₁ E₂) :
    EnvWf Γ ∧ E₁.Wf Γ ∧ E₂.Wf Γ :=
  Sub.wf h

/-- Regularity for `SubCaptTy`. -/
theorem SubCaptTy.wf {Γ : Env Var} {T₁ T₂ : CaptType Var} (h : SubCaptTy Γ T₁ T₂) :
    EnvWf Γ ∧ T₁.Wf Γ ∧ T₂.Wf Γ := by
  cases T₁; cases T₂
  have hwS := SubShape.wf h.1
  have hwC := h.2.wf
  exact ⟨hwS.1,
    CaptType.wf_mk_iff.mpr ⟨hwS.2.1, hwC.2.1⟩,
    CaptType.wf_mk_iff.mpr ⟨hwS.2.2, hwC.2.2⟩⟩

/-! ### Weakening -/

/-- Generalized weakening for `Sub`. -/
theorem Sub.weaken_eq {E : Env Var} {a b : Sum (ShapeType Var) (ExistType Var)} (h : Sub E a b) :
    ∀ {Γ Δ Θ : Env Var}, E = Γ ++ Θ → EnvWf (Γ ++ Δ ++ Θ) → Sub (Γ ++ Δ ++ Θ) a b := by
  induction h with
  | top _ hS =>
    intro Γ Δ Θ heq hEnv; subst heq
    exact .top hEnv (ShapeType.wf_mono_env hS (envKindLe_weaken hEnv.nodupKeys))
  | refl _ hS =>
    intro Γ Δ Θ heq hEnv; subst heq
    exact .refl hEnv (ShapeType.wf_mono_env hS (envKindLe_weaken hEnv.nodupKeys))
  | trans _ _ ih₁ ih₂ =>
    intro Γ Δ Θ heq hEnv
    exact .trans (ih₁ heq hEnv) (ih₂ heq hEnv)
  | tvar _ hmem =>
    intro Γ Δ Θ heq hEnv; subst heq
    exact .tvar hEnv (dlookup_weaken hmem hEnv.nodupKeys)
  | @func _ T₁ T₂ E₁ E₂ L _ hC _ ihS ihE =>
    intro Γ Δ Θ heq hEnv; subst heq
    have hSw := ihS rfl hEnv
    have hCw := hC.weaken_aux hEnv
    have hT₂w : T₂.Wf (Γ ++ Δ ++ Θ) := by
      cases T₂; exact CaptType.wf_mk_iff.mpr ⟨(SubShape.wf hSw).2.1, hCw.wf.2.1⟩
    refine .func (L ∪ Context.dom (Γ ++ Δ ++ Θ)) hSw hCw fun x hx => ?_
    simp only [Finset.mem_union, not_or] at hx
    exact ihE x hx.1 (Γ := ⟨x, .ty T₂⟩ :: Γ) rfl (EnvWf.ty hEnv hT₂w hx.2)
  | @tfun _ S₁ S₂ E₁ E₂ L _ _ ihS ihE =>
    intro Γ Δ Θ heq hEnv; subst heq
    have hSw := ihS rfl hEnv
    refine .tfun (L ∪ Context.dom (Γ ++ Δ ++ Θ)) hSw fun X hX => ?_
    simp only [Finset.mem_union, not_or] at hX
    exact ihE X hX.1 (Γ := ⟨X, .sub S₂⟩ :: Γ) rfl (EnvWf.sub hEnv (SubShape.wf hSw).2.1 hX.2)
  | @cfun _ B₁ B₂ E₁ E₂ L hB _ ihE =>
    intro Γ Δ Θ heq hEnv; subst heq
    have hBw := hB.weaken_aux hEnv
    refine .cfun (L ∪ Context.dom (Γ ++ Δ ++ Θ)) hBw fun c hc => ?_
    simp only [Finset.mem_union, not_or] at hc
    exact ihE c hc.1 (Γ := ⟨c, .capt B₂⟩ :: Γ) rfl (EnvWf.capt hEnv hBw.wf.2.1 hc.2)
  | capt _ hC ihS =>
    intro Γ Δ Θ heq hEnv; subst heq
    exact .capt (ihS rfl hEnv) (hC.weaken_aux hEnv)
  | exist L _ _ ihT =>
    intro Γ Δ Θ heq hEnv; subst heq
    refine .exist (L ∪ Context.dom (Γ ++ Δ ++ Θ)) hEnv fun c hc => ?_
    simp only [Finset.mem_union, not_or] at hc
    exact ihT c hc.1 (Γ := ⟨c, .capt .star⟩ :: Γ) rfl (EnvWf.capt hEnv trivial hc.2)

/-- Head weakening for `SubShape`. -/
theorem SubShape.weaken_head {Γ Δ : Env Var} {S₁ S₂ : ShapeType Var}
    (h : SubShape Δ S₁ S₂) (hEnv : EnvWf (Γ ++ Δ)) : SubShape (Γ ++ Δ) S₁ S₂ := by
  simpa using h.weaken_eq (Γ := []) (Δ := Γ) (Θ := Δ) rfl (by simpa using hEnv)

/-- Head weakening for `SubExist`. -/
theorem SubExist.weaken_head {Γ Δ : Env Var} {E₁ E₂ : ExistType Var}
    (h : SubExist Δ E₁ E₂) (hEnv : EnvWf (Γ ++ Δ)) : SubExist (Γ ++ Δ) E₁ E₂ := by
  simpa using h.weaken_eq (Γ := []) (Δ := Γ) (Θ := Δ) rfl (by simpa using hEnv)

/-- Head weakening for `SubCaptTy`. -/
theorem SubCaptTy.weaken_head {Γ Δ : Env Var} {T₁ T₂ : CaptType Var}
    (h : SubCaptTy Δ T₁ T₂) (hEnv : EnvWf (Γ ++ Δ)) : SubCaptTy (Γ ++ Δ) T₁ T₂ :=
  ⟨SubShape.weaken_head h.1 hEnv, h.2.weaken_head hEnv⟩

/-- Single-binding weakening for `SubShape`. -/
theorem SubShape.weaken_cons {Γ : Env Var} {x : Var} {b : Binding Var} {S₁ S₂ : ShapeType Var}
    (h : SubShape Γ S₁ S₂) (hEnv : EnvWf (⟨x, b⟩ :: Γ)) : SubShape (⟨x, b⟩ :: Γ) S₁ S₂ :=
  SubShape.weaken_head h (Γ := [⟨x, b⟩]) hEnv

/-- Single-binding weakening for `SubExist`. -/
theorem SubExist.weaken_cons {Γ : Env Var} {x : Var} {b : Binding Var} {E₁ E₂ : ExistType Var}
    (h : SubExist Γ E₁ E₂) (hEnv : EnvWf (⟨x, b⟩ :: Γ)) : SubExist (⟨x, b⟩ :: Γ) E₁ E₂ :=
  SubExist.weaken_head h (Γ := [⟨x, b⟩]) hEnv

/-- Single-binding weakening for `SubCaptTy`. -/
theorem SubCaptTy.weaken_cons {Γ : Env Var} {x : Var} {b : Binding Var} {T₁ T₂ : CaptType Var}
    (h : SubCaptTy Γ T₁ T₂) (hEnv : EnvWf (⟨x, b⟩ :: Γ)) : SubCaptTy (⟨x, b⟩ :: Γ) T₁ T₂ :=
  h.weaken_head (Γ := [⟨x, b⟩]) hEnv

/-! ### Narrowing -/

/-- Term-binding narrowing for `Sub`. -/
theorem Sub.narrow_ty_eq {E : Env Var} {a b : Sum (ShapeType Var) (ExistType Var)} (h : Sub E a b) :
    ∀ {Γ Δ : Env Var} {x : Var} {T₁ T₂ : CaptType Var},
      E = Γ ++ ⟨x, .ty T₂⟩ :: Δ → SubCaptTy Δ T₁ T₂ →
      Sub (Γ ++ ⟨x, .ty T₁⟩ :: Δ) a b := by
  induction h with
  | top hE hS =>
    intro Γ Δ x T₁ T₂ heq hT; subst heq
    exact .top (hE.narrow_ty hT.wf.2.1)
      (ShapeType.wf_mono_env hS (envKindLe_narrow_ty hE.nodupKeys))
  | refl hE hS =>
    intro Γ Δ x T₁ T₂ heq hT; subst heq
    exact .refl (hE.narrow_ty hT.wf.2.1)
      (ShapeType.wf_mono_env hS (envKindLe_narrow_ty hE.nodupKeys))
  | trans _ _ ih₁ ih₂ =>
    intro Γ Δ x T₁ T₂ heq hT
    exact .trans (ih₁ heq hT) (ih₂ heq hT)
  | tvar hE hmem =>
    intro Γ Δ x T₁ T₂ heq hT; subst heq
    have hE' := hE.narrow_ty hT.wf.2.1
    rcases dlookup_append_cons_cases hE.nodupKeys hmem with ⟨_, hbad⟩ | ⟨_, hsub⟩
    · cases hbad
    · have hnd' : (Γ ++ [Sigma.mk x (Binding.ty T₁)] ++ Δ).NodupKeys := by
        simpa using hE'.nodupKeys
      exact .tvar hE' (by simpa using dlookup_weaken hsub hnd')
  | @func _ A₁ A₂ B₁ B₂ L _ hC _ ihS ihE =>
    intro Γ Δ x T₁ T₂ heq hT; subst heq
    cases T₁ with | mk ST₁ CT₁ =>
    cases T₂ with | mk ST₂ CT₂ =>
    refine .func L (ihS rfl hT) (hC.narrow_ty (SubShape.wf hT.1).2.1 hT.2) fun z hz => ?_
    exact ihE z hz (Γ := ⟨z, .ty A₂⟩ :: Γ) rfl hT
  | @tfun _ A₁ A₂ B₁ B₂ L _ _ ihS ihE =>
    intro Γ Δ x T₁ T₂ heq hT; subst heq
    refine .tfun L (ihS rfl hT) fun X hX => ?_
    exact ihE X hX (Γ := ⟨X, .sub A₂⟩ :: Γ) rfl hT
  | @cfun _ A₁ A₂ B₁ B₂ L hB _ ihE =>
    intro Γ Δ x T₁ T₂ heq hT; subst heq
    cases T₁ with | mk ST₁ CT₁ =>
    cases T₂ with | mk ST₂ CT₂ =>
    refine .cfun L (hB.narrow_ty (SubShape.wf hT.1).2.1 hT.2) fun c hc => ?_
    exact ihE c hc (Γ := ⟨c, .capt A₂⟩ :: Γ) rfl hT
  | capt _ hC ihS =>
    intro Γ Δ x T₁ T₂ heq hT; subst heq
    cases T₁ with | mk ST₁ CT₁ =>
    cases T₂ with | mk ST₂ CT₂ =>
    exact .capt (ihS rfl hT) (hC.narrow_ty (SubShape.wf hT.1).2.1 hT.2)
  | exist L hE _ ihT =>
    intro Γ Δ x T₁ T₂ heq hT; subst heq
    refine .exist L (hE.narrow_ty hT.wf.2.1) fun c hc => ?_
    exact ihT c hc (Γ := ⟨c, .capt .star⟩ :: Γ) rfl hT

/-- Type-binding narrowing for `Sub`. -/
theorem Sub.narrow_sub_eq {E : Env Var} {a b : Sum (ShapeType Var) (ExistType Var)}
    (h : Sub E a b) :
    ∀ {Γ Δ : Env Var} {X : Var} {U₁ U₂ : ShapeType Var},
      E = Γ ++ ⟨X, .sub U₂⟩ :: Δ → SubShape Δ U₁ U₂ →
      Sub (Γ ++ ⟨X, .sub U₁⟩ :: Δ) a b := by
  induction h with
  | top hE hS =>
    intro Γ Δ X U₁ U₂ heq hU; subst heq
    exact .top (hE.narrow_sub (SubShape.wf hU).2.1)
      (ShapeType.wf_mono_env hS (envKindLe_narrow_sub hE.nodupKeys))
  | refl hE hS =>
    intro Γ Δ X U₁ U₂ heq hU; subst heq
    exact .refl (hE.narrow_sub (SubShape.wf hU).2.1)
      (ShapeType.wf_mono_env hS (envKindLe_narrow_sub hE.nodupKeys))
  | trans _ _ ih₁ ih₂ =>
    intro Γ Δ X U₁ U₂ heq hU
    exact .trans (ih₁ heq hU) (ih₂ heq hU)
  | @tvar _ Y S hE hmem =>
    intro Γ Δ X U₁ U₂ heq hU; subst heq
    have hE' := hE.narrow_sub (SubShape.wf hU).2.1
    rcases dlookup_append_cons_cases hE.nodupKeys hmem with ⟨rfl, hbind⟩ | ⟨_, hsub⟩
    · cases hbind
      have hY : Binding.sub U₁ ∈ (Γ ++ ⟨Y, .sub U₁⟩ :: Δ).dlookup Y :=
        (List.mem_dlookup_iff hE'.nodupKeys).mpr
          (List.mem_append_right _ (List.mem_cons_self ..))
      have hw : SubShape (Γ ++ ⟨Y, .sub U₁⟩ :: Δ) U₁ S := by
        have hw' := SubShape.weaken_head hU
          (Γ := Γ ++ [Sigma.mk Y (Binding.sub U₁)]) (by simpa using hE')
        simpa using hw'
      exact .trans (.tvar hE' hY) hw
    · have hnd' : (Γ ++ [Sigma.mk X (Binding.sub U₁)] ++ Δ).NodupKeys := by
        simpa using hE'.nodupKeys
      exact .tvar hE' (by simpa using dlookup_weaken hsub hnd')
  | @func _ A₁ A₂ B₁ B₂ L _ hC _ ihS ihE =>
    intro Γ Δ X U₁ U₂ heq hU; subst heq
    refine .func L (ihS rfl hU) (hC.narrow_sub (SubShape.wf hU).2.1) fun z hz => ?_
    exact ihE z hz (Γ := ⟨z, .ty A₂⟩ :: Γ) rfl hU
  | @tfun _ A₁ A₂ B₁ B₂ L _ _ ihS ihE =>
    intro Γ Δ X U₁ U₂ heq hU; subst heq
    refine .tfun L (ihS rfl hU) fun Y hY => ?_
    exact ihE Y hY (Γ := ⟨Y, .sub A₂⟩ :: Γ) rfl hU
  | @cfun _ A₁ A₂ B₁ B₂ L hB _ ihE =>
    intro Γ Δ X U₁ U₂ heq hU; subst heq
    refine .cfun L (hB.narrow_sub (SubShape.wf hU).2.1) fun c hc => ?_
    exact ihE c hc (Γ := ⟨c, .capt A₂⟩ :: Γ) rfl hU
  | capt _ hC ihS =>
    intro Γ Δ X U₁ U₂ heq hU; subst heq
    exact .capt (ihS rfl hU) (hC.narrow_sub (SubShape.wf hU).2.1)
  | exist L hE _ ihT =>
    intro Γ Δ X U₁ U₂ heq hU; subst heq
    refine .exist L (hE.narrow_sub (SubShape.wf hU).2.1) fun c hc => ?_
    exact ihT c hc (Γ := ⟨c, .capt .star⟩ :: Γ) rfl hU

omit [HasFresh Var] in
/-- Capture-binding narrowing for `Sub`. -/
theorem Sub.narrow_capt_eq {E : Env Var} {a b : Sum (ShapeType Var) (ExistType Var)}
    (h : Sub E a b) :
    ∀ {Γ Δ : Env Var} {c : Var} {B₁ B₂ : CaptureBound Var},
      E = Γ ++ ⟨c, .capt B₂⟩ :: Δ → SubBound Δ B₁ B₂ →
      Sub (Γ ++ ⟨c, .capt B₁⟩ :: Δ) a b := by
  induction h with
  | top hE hS =>
    intro Γ Δ c B₁ B₂ heq hB; subst heq
    exact .top (hE.narrow_capt hB.wf.2.1)
      (ShapeType.wf_mono_env hS (envKindLe_narrow_capt hE.nodupKeys))
  | refl hE hS =>
    intro Γ Δ c B₁ B₂ heq hB; subst heq
    exact .refl (hE.narrow_capt hB.wf.2.1)
      (ShapeType.wf_mono_env hS (envKindLe_narrow_capt hE.nodupKeys))
  | trans _ _ ih₁ ih₂ =>
    intro Γ Δ c B₁ B₂ heq hB
    exact .trans (ih₁ heq hB) (ih₂ heq hB)
  | tvar hE hmem =>
    intro Γ Δ c B₁ B₂ heq hB; subst heq
    have hE' := hE.narrow_capt hB.wf.2.1
    rcases dlookup_append_cons_cases hE.nodupKeys hmem with ⟨_, hbad⟩ | ⟨_, hsub⟩
    · cases hbad
    · have hnd' : (Γ ++ [Sigma.mk c (Binding.capt B₁)] ++ Δ).NodupKeys := by
        simpa using hE'.nodupKeys
      exact .tvar hE' (by simpa using dlookup_weaken hsub hnd')
  | @func _ A₁ A₂ D₁ D₂ L _ hC _ ihS ihE =>
    intro Γ Δ c B₁ B₂ heq hB; subst heq
    refine .func L (ihS rfl hB) (hC.narrow_capt hB) fun z hz => ?_
    exact ihE z hz (Γ := ⟨z, .ty A₂⟩ :: Γ) rfl hB
  | @tfun _ A₁ A₂ D₁ D₂ L _ _ ihS ihE =>
    intro Γ Δ c B₁ B₂ heq hB; subst heq
    refine .tfun L (ihS rfl hB) fun Y hY => ?_
    exact ihE Y hY (Γ := ⟨Y, .sub A₂⟩ :: Γ) rfl hB
  | @cfun _ A₁ A₂ D₁ D₂ L hB' _ ihE =>
    intro Γ Δ c B₁ B₂ heq hB; subst heq
    refine .cfun L (hB'.narrow_capt hB) fun d hd => ?_
    exact ihE d hd (Γ := ⟨d, .capt A₂⟩ :: Γ) rfl hB
  | capt _ hC ihS =>
    intro Γ Δ c B₁ B₂ heq hB; subst heq
    exact .capt (ihS rfl hB) (hC.narrow_capt hB)
  | exist L hE _ ihT =>
    intro Γ Δ c B₁ B₂ heq hB; subst heq
    refine .exist L (hE.narrow_capt hB.wf.2.1) fun d hd => ?_
    exact ihT d hd (Γ := ⟨d, .capt .star⟩ :: Γ) rfl hB

/-! ### Substitution Preservation -/

omit [HasFresh Var] in
/-- Term-variable substitution preserves `Sub`. -/
theorem Sub.substTmVar_eq {E : Env Var} {a b : Sum (ShapeType Var) (ExistType Var)}
    (h : Sub E a b) :
    ∀ {Γ Δ : Env Var} {x y : Var} {Sₓ : ShapeType Var} {Cₓ : CaptureSet Var} {Tᵧ : CaptType Var},
      E = Γ ++ ⟨x, .ty (.mk Sₓ Cₓ)⟩ :: Δ →
      Binding.ty Tᵧ ∈ Δ.dlookup y → Subcapt Δ {.tvar y} Cₓ →
      Sub (Context.mapVal (·.substTmVar x y) Γ ++ Δ)
        (sumSubstTmVar x y a) (sumSubstTmVar x y b) := by
  induction h with
  | top hE hS =>
    intro Γ Δ x y Sₓ Cₓ Tᵧ heq hy _; subst heq
    exact .top (hE.substTmVar hy) (ShapeType.wf_substTmVar hE.nodupKeys hS hy)
  | refl hE hS =>
    intro Γ Δ x y Sₓ Cₓ Tᵧ heq hy _; subst heq
    exact .refl (hE.substTmVar hy) (ShapeType.wf_substTmVar hE.nodupKeys hS hy)
  | trans _ _ ih₁ ih₂ =>
    intro Γ Δ x y Sₓ Cₓ Tᵧ heq hy hsub
    exact .trans (ih₁ heq hy hsub) (ih₂ heq hy hsub)
  | @tvar _ X S hE hmem =>
    intro Γ Δ x y Sₓ Cₓ Tᵧ heq hy _; subst heq
    have hE' := hE.substTmVar hy
    have hxΔ : x ∉ Context.dom Δ := hE.notMem_dom_right
    have hne : X ≠ x := by
      intro heq'; subst heq'
      rcases dlookup_append_cons_cases hE.nodupKeys hmem with ⟨_, hbad⟩ | ⟨hn, _⟩
      · cases hbad
      · exact hn rfl
    rcases dlookup_mapVal_append_of_ne (f := (·.substTmVar x y)) hE.nodupKeys hmem hne with
      ⟨hmap, _⟩ | ⟨hmap, hΔ⟩
    · exact .tvar hE' hmap
    · have hΔwf : EnvWf Δ := EnvWf.of_append hE |>.of_append (Γ := [⟨x, .ty (.mk Sₓ Cₓ)⟩])
      have hSwf : S.Wf Δ := hΔwf.lookup_sub_wf hΔ
      simpa [sumSubstTmVar,
        ShapeType.substTmVar_of_notMem_fvTm (ShapeType.notMem_fv_of_wf hSwf hxΔ).1] using
        Sub.tvar hE' hmap
  | @func _ A₁ A₂ B₁ B₂ L _ hC _ ihS ihE =>
    intro Γ Δ x y Sₓ Cₓ Tᵧ heq hy hsub; subst heq
    cases A₁ with | mk SA₁ CA₁ =>
    cases A₂ with | mk SA₂ CA₂ =>
    refine .func (insert x L) (ihS rfl hy hsub) (hC.substTmVar hy hsub) fun z hz => ?_
    simp only [Finset.mem_insert, not_or] at hz
    have ih := ihE z hz.2 (Γ := ⟨z, .ty (.mk SA₂ CA₂)⟩ :: Γ) rfl hy hsub
    simpa [sumSubstTmVar, ExistType.substTmVar_openTmVar_comm, hz.1] using ih
  | @tfun _ A₁ A₂ B₁ B₂ L _ _ ihS ihE =>
    intro Γ Δ x y Sₓ Cₓ Tᵧ heq hy hsub; subst heq
    refine .tfun (insert x L) (ihS rfl hy hsub) fun X hX => ?_
    simp only [Finset.mem_insert, not_or] at hX
    have ih := ihE X hX.2 (Γ := ⟨X, .sub A₂⟩ :: Γ) rfl hy hsub
    simpa [sumSubstTmVar, ExistType.substTmVar_openTy_comm] using ih
  | @cfun _ A₁ A₂ B₁ B₂ L hB _ ihE =>
    intro Γ Δ x y Sₓ Cₓ Tᵧ heq hy hsub; subst heq
    refine .cfun (insert x L) (hB.substTmVar hy hsub) fun c hc => ?_
    simp only [Finset.mem_insert, not_or] at hc
    have ih := ihE c hc.2 (Γ := ⟨c, .capt A₂⟩ :: Γ) rfl hy hsub
    simpa [sumSubstTmVar, ExistType.substTmVar_openCapt_comm] using ih
  | capt _ hC ihS =>
    intro Γ Δ x y Sₓ Cₓ Tᵧ heq hy hsub; subst heq
    exact .capt (ihS rfl hy hsub) (hC.substTmVar hy hsub)
  | exist L hE _ ihT =>
    intro Γ Δ x y Sₓ Cₓ Tᵧ heq hy hsub; subst heq
    refine .exist (insert x L) (hE.substTmVar hy) fun c hc => ?_
    simp only [Finset.mem_insert, not_or] at hc
    have ih := ihT c hc.2 (Γ := ⟨c, .capt .star⟩ :: Γ) rfl hy hsub
    simpa [sumSubstTmVar, CaptType.substTmVar_openCapt_comm] using ih

/-- Type substitution preserves `Sub`. -/
theorem Sub.substTy_eq {E : Env Var} {a b : Sum (ShapeType Var) (ExistType Var)} (h : Sub E a b) :
    ∀ {Γ Δ : Env Var} {X : Var} {Sₓ S₀ : ShapeType Var},
      E = Γ ++ ⟨X, .sub Sₓ⟩ :: Δ → SubShape Δ S₀ Sₓ →
      Sub (Context.mapVal (·.substTy X S₀) Γ ++ Δ)
        (sumSubstTy X S₀ a) (sumSubstTy X S₀ b) := by
  induction h with
  | top hE hS =>
    intro Γ Δ X Sₓ S₀ heq hS₀; subst heq
    exact .top (hE.substTy (SubShape.wf hS₀).2.1)
      (ShapeType.wf_substTy hE.nodupKeys hS (SubShape.wf hS₀).2.1)
  | refl hE hS =>
    intro Γ Δ X Sₓ S₀ heq hS₀; subst heq
    exact .refl (hE.substTy (SubShape.wf hS₀).2.1)
      (ShapeType.wf_substTy hE.nodupKeys hS (SubShape.wf hS₀).2.1)
  | trans _ _ ih₁ ih₂ =>
    intro Γ Δ X Sₓ S₀ heq hS₀
    exact .trans (ih₁ heq hS₀) (ih₂ heq hS₀)
  | @tvar _ Y S hE hmem =>
    intro Γ Δ X Sₓ S₀ heq hS₀; subst heq
    have hwS₀ := SubShape.wf hS₀
    have hE' := hE.substTy hwS₀.2.1
    have hXΔ : X ∉ Context.dom Δ := hE.notMem_dom_right
    simp only [sumSubstTy, ShapeType.substTy]
    by_cases hYX : Y = X
    · subst hYX
      simp only [↓reduceIte]
      rcases dlookup_append_cons_cases hE.nodupKeys hmem with ⟨_, hbind⟩ | ⟨hne, _⟩
      · cases hbind
        rw [ShapeType.substTy_of_notMem_fvTy (ShapeType.notMem_fv_of_wf hwS₀.2.2 hXΔ).2.1]
        exact SubShape.weaken_head hS₀ hE'
      · exact absurd rfl hne
    · simp only [hYX, ↓reduceIte]
      rcases dlookup_mapVal_append_of_ne (f := (·.substTy X S₀)) hE.nodupKeys hmem hYX with
        ⟨hmap, _⟩ | ⟨hmap, hΔ⟩
      · exact .tvar hE' hmap
      · have hΔwf : EnvWf Δ := EnvWf.of_append hE |>.of_append (Γ := [⟨X, .sub Sₓ⟩])
        have hSwf : S.Wf Δ := hΔwf.lookup_sub_wf hΔ
        rw [ShapeType.substTy_of_notMem_fvTy (ShapeType.notMem_fv_of_wf hSwf hXΔ).2.1]
        exact .tvar hE' hmap
  | @func _ A₁ A₂ B₁ B₂ L _ hC _ ihS ihE =>
    intro Γ Δ X Sₓ S₀ heq hS₀; subst heq
    cases A₁ with | mk SA₁ CA₁ =>
    cases A₂ with | mk SA₂ CA₂ =>
    have hwS₀ := SubShape.wf hS₀
    refine .func (insert X L) (ihS rfl hS₀) (hC.substTy hwS₀.2.1) fun z hz => ?_
    simp only [Finset.mem_insert, not_or] at hz
    have ih := ihE z hz.2 (Γ := ⟨z, .ty (.mk SA₂ CA₂)⟩ :: Γ) rfl hS₀
    simpa [sumSubstTy, ExistType.substTy_openTmVar_comm _ _ _ _ hwS₀.2.1.1] using ih
  | @tfun _ A₁ A₂ B₁ B₂ L _ _ ihS ihE =>
    intro Γ Δ X Sₓ S₀ heq hS₀; subst heq
    have hwS₀ := SubShape.wf hS₀
    refine .tfun (insert X L) (ihS rfl hS₀) fun Y hY => ?_
    simp only [Finset.mem_insert, not_or] at hY
    have ih := ihE Y hY.2 (Γ := ⟨Y, .sub A₂⟩ :: Γ) rfl hS₀
    simpa [sumSubstTy, ExistType.substTy_openTy_comm _ _ _ _ hwS₀.2.1.1, hY.1] using ih
  | @cfun _ A₁ A₂ B₁ B₂ L hB _ ihE =>
    intro Γ Δ X Sₓ S₀ heq hS₀; subst heq
    have hwS₀ := SubShape.wf hS₀
    refine .cfun (insert X L) (hB.substTy hwS₀.2.1) fun c hc => ?_
    simp only [Finset.mem_insert, not_or] at hc
    have ih := ihE c hc.2 (Γ := ⟨c, .capt A₂⟩ :: Γ) rfl hS₀
    simpa [sumSubstTy, ExistType.substTy_openCapt_comm _ _ _ _ hwS₀.2.1.1] using ih
  | capt _ hC ihS =>
    intro Γ Δ X Sₓ S₀ heq hS₀; subst heq
    exact .capt (ihS rfl hS₀) (hC.substTy (SubShape.wf hS₀).2.1)
  | exist L hE _ ihT =>
    intro Γ Δ X Sₓ S₀ heq hS₀; subst heq
    have hwS₀ := SubShape.wf hS₀
    refine .exist (insert X L) (hE.substTy hwS₀.2.1) fun c hc => ?_
    simp only [Finset.mem_insert, not_or] at hc
    have ih := ihT c hc.2 (Γ := ⟨c, .capt .star⟩ :: Γ) rfl hS₀
    simpa [sumSubstTy, CaptType.substTy_openCapt_comm _ _ _ _ hwS₀.2.1.1] using ih

omit [HasFresh Var] in
/-- Capture-set substitution preserves `Sub`. -/
theorem Sub.substCapt_eq {E : Env Var} {a b : Sum (ShapeType Var) (ExistType Var)}
    (h : Sub E a b) :
    ∀ {Γ Δ : Env Var} {c : Var} {B_c : CaptureBound Var} {C₀ : CaptureSet Var},
      E = Γ ++ ⟨c, .capt B_c⟩ :: Δ → SubBound Δ (.set C₀) B_c →
      Sub (Context.mapVal (·.substCapt c C₀) Γ ++ Δ)
        (sumSubstCapt c C₀ a) (sumSubstCapt c C₀ b) := by
  induction h with
  | top hE hS =>
    intro Γ Δ c B_c C₀ heq hB; subst heq
    exact .top (hE.substCapt hB.wf.2.1) (ShapeType.wf_substCapt hE.nodupKeys hS hB.wf.2.1)
  | refl hE hS =>
    intro Γ Δ c B_c C₀ heq hB; subst heq
    exact .refl (hE.substCapt hB.wf.2.1) (ShapeType.wf_substCapt hE.nodupKeys hS hB.wf.2.1)
  | trans _ _ ih₁ ih₂ =>
    intro Γ Δ c B_c C₀ heq hB
    exact .trans (ih₁ heq hB) (ih₂ heq hB)
  | @tvar _ X S hE hmem =>
    intro Γ Δ c B_c C₀ heq hB; subst heq
    have hE' := hE.substCapt hB.wf.2.1
    have hcΔ : c ∉ Context.dom Δ := hE.notMem_dom_right
    have hne : X ≠ c := by
      intro heq'; subst heq'
      rcases dlookup_append_cons_cases hE.nodupKeys hmem with ⟨_, hbad⟩ | ⟨hn, _⟩
      · cases hbad
      · exact hn rfl
    rcases dlookup_mapVal_append_of_ne (f := (·.substCapt c C₀)) hE.nodupKeys hmem hne with
      ⟨hmap, _⟩ | ⟨hmap, hΔ⟩
    · exact .tvar hE' hmap
    · have hΔwf : EnvWf Δ := EnvWf.of_append hE |>.of_append (Γ := [⟨c, .capt B_c⟩])
      have hSwf : S.Wf Δ := hΔwf.lookup_sub_wf hΔ
      simpa [sumSubstCapt,
        ShapeType.substCapt_of_notMem_fvCapt (ShapeType.notMem_fv_of_wf hSwf hcΔ).2.2] using
        Sub.tvar hE' hmap
  | @func _ A₁ A₂ D₁ D₂ L _ hC _ ihS ihE =>
    intro Γ Δ c B_c C₀ heq hB; subst heq
    cases A₁ with | mk SA₁ CA₁ =>
    cases A₂ with | mk SA₂ CA₂ =>
    have hC₀lc : C₀.LC := CaptureSet.wf_lc hB.wf.2.1
    refine .func (insert c L) (ihS rfl hB) (hC.substCapt hB) fun z hz => ?_
    simp only [Finset.mem_insert, not_or] at hz
    have ih := ihE z hz.2 (Γ := ⟨z, .ty (.mk SA₂ CA₂)⟩ :: Γ) rfl hB
    simpa [sumSubstCapt, ExistType.substCapt_openTmVar_comm _ _ _ _ hC₀lc] using ih
  | @tfun _ A₁ A₂ D₁ D₂ L _ _ ihS ihE =>
    intro Γ Δ c B_c C₀ heq hB; subst heq
    refine .tfun (insert c L) (ihS rfl hB) fun Y hY => ?_
    simp only [Finset.mem_insert, not_or] at hY
    have ih := ihE Y hY.2 (Γ := ⟨Y, .sub A₂⟩ :: Γ) rfl hB
    simpa [sumSubstCapt, ExistType.substCapt_openTy_comm] using ih
  | @cfun _ A₁ A₂ D₁ D₂ L hB' _ ihE =>
    intro Γ Δ c B_c C₀ heq hB; subst heq
    have hC₀lc : C₀.LC := CaptureSet.wf_lc hB.wf.2.1
    refine .cfun (insert c L) (hB'.substCapt hB) fun d hd => ?_
    simp only [Finset.mem_insert, not_or] at hd
    have ih := ihE d hd.2 (Γ := ⟨d, .capt A₂⟩ :: Γ) rfl hB
    simpa [sumSubstCapt, ExistType.substCapt_openCapt_comm _ _ _ _ hC₀lc, hd.1] using ih
  | capt _ hC ihS =>
    intro Γ Δ c B_c C₀ heq hB; subst heq
    exact .capt (ihS rfl hB) (hC.substCapt hB)
  | exist L hE _ ihT =>
    intro Γ Δ c B_c C₀ heq hB; subst heq
    have hC₀lc : C₀.LC := CaptureSet.wf_lc hB.wf.2.1
    refine .exist (insert c L) (hE.substCapt hB.wf.2.1) fun d hd => ?_
    simp only [Finset.mem_insert, not_or] at hd
    have ih := ihT d hd.2 (Γ := ⟨d, .capt .star⟩ :: Γ) rfl hB
    simpa [sumSubstCapt, CaptType.substCapt_openCapt_comm _ _ _ _ hC₀lc, hd.1] using ih

omit [HasFresh Var] in
/-- Term-variable substitution preserves `SubShape`. -/
theorem SubShape.substTmVar {Γ Δ : Env Var} {x y : Var} {Sₓ : ShapeType Var}
    {Cₓ : CaptureSet Var} {Tᵧ : CaptType Var} {S₁ S₂ : ShapeType Var}
    (h : SubShape (Γ ++ ⟨x, .ty (.mk Sₓ Cₓ)⟩ :: Δ) S₁ S₂)
    (hy : Binding.ty Tᵧ ∈ Δ.dlookup y) (hsub : Subcapt Δ {.tvar y} Cₓ) :
    SubShape (Context.mapVal (·.substTmVar x y) Γ ++ Δ)
      (S₁.substTmVar x y) (S₂.substTmVar x y) :=
  h.substTmVar_eq rfl hy hsub

omit [HasFresh Var] in
/-- Term-variable substitution preserves `SubExist`. -/
theorem SubExist.substTmVar {Γ Δ : Env Var} {x y : Var} {Sₓ : ShapeType Var}
    {Cₓ : CaptureSet Var} {Tᵧ : CaptType Var} {E₁ E₂ : ExistType Var}
    (h : SubExist (Γ ++ ⟨x, .ty (.mk Sₓ Cₓ)⟩ :: Δ) E₁ E₂)
    (hy : Binding.ty Tᵧ ∈ Δ.dlookup y) (hsub : Subcapt Δ {.tvar y} Cₓ) :
    SubExist (Context.mapVal (·.substTmVar x y) Γ ++ Δ)
      (E₁.substTmVar x y) (E₂.substTmVar x y) :=
  h.substTmVar_eq rfl hy hsub

omit [HasFresh Var] in
/-- Term-variable substitution preserves `SubCaptTy`. -/
theorem SubCaptTy.substTmVar {Γ Δ : Env Var} {x y : Var} {Sₓ : ShapeType Var}
    {Cₓ : CaptureSet Var} {Tᵧ T₁ T₂ : CaptType Var}
    (h : SubCaptTy (Γ ++ ⟨x, .ty (.mk Sₓ Cₓ)⟩ :: Δ) T₁ T₂)
    (hy : Binding.ty Tᵧ ∈ Δ.dlookup y) (hsub : Subcapt Δ {.tvar y} Cₓ) :
    SubCaptTy (Context.mapVal (·.substTmVar x y) Γ ++ Δ)
      (T₁.substTmVar x y) (T₂.substTmVar x y) := by
  cases T₁; cases T₂
  exact ⟨SubShape.substTmVar h.1 hy hsub, h.2.substTmVar hy hsub⟩

/-- Type substitution preserves `SubShape`. -/
theorem SubShape.substTy {Γ Δ : Env Var} {X : Var} {Sₓ S₀ S₁ S₂ : ShapeType Var}
    (h : SubShape (Γ ++ ⟨X, .sub Sₓ⟩ :: Δ) S₁ S₂) (hS₀ : SubShape Δ S₀ Sₓ) :
    SubShape (Context.mapVal (·.substTy X S₀) Γ ++ Δ) (S₁.substTy X S₀) (S₂.substTy X S₀) :=
  h.substTy_eq rfl hS₀

/-- Type substitution preserves `SubExist`. -/
theorem SubExist.substTy {Γ Δ : Env Var} {X : Var} {Sₓ S₀ : ShapeType Var}
    {E₁ E₂ : ExistType Var}
    (h : SubExist (Γ ++ ⟨X, .sub Sₓ⟩ :: Δ) E₁ E₂) (hS₀ : SubShape Δ S₀ Sₓ) :
    SubExist (Context.mapVal (·.substTy X S₀) Γ ++ Δ) (E₁.substTy X S₀) (E₂.substTy X S₀) :=
  h.substTy_eq rfl hS₀

/-- Type substitution preserves `SubCaptTy`. -/
theorem SubCaptTy.substTy {Γ Δ : Env Var} {X : Var} {Sₓ S₀ : ShapeType Var}
    {T₁ T₂ : CaptType Var}
    (h : SubCaptTy (Γ ++ ⟨X, .sub Sₓ⟩ :: Δ) T₁ T₂) (hS₀ : SubShape Δ S₀ Sₓ) :
    SubCaptTy (Context.mapVal (·.substTy X S₀) Γ ++ Δ) (T₁.substTy X S₀) (T₂.substTy X S₀) := by
  cases T₁; cases T₂
  exact ⟨SubShape.substTy h.1 hS₀, h.2.substTy (SubShape.wf hS₀).2.1⟩

omit [HasFresh Var] in
/-- Capture-set substitution preserves `SubShape`. -/
theorem SubShape.substCapt {Γ Δ : Env Var} {c : Var} {B_c : CaptureBound Var}
    {C₀ : CaptureSet Var} {S₁ S₂ : ShapeType Var}
    (h : SubShape (Γ ++ ⟨c, .capt B_c⟩ :: Δ) S₁ S₂) (hB : SubBound Δ (.set C₀) B_c) :
    SubShape (Context.mapVal (·.substCapt c C₀) Γ ++ Δ)
      (S₁.substCapt c C₀) (S₂.substCapt c C₀) :=
  h.substCapt_eq rfl hB

omit [HasFresh Var] in
/-- Capture-set substitution preserves `SubExist`. -/
theorem SubExist.substCapt {Γ Δ : Env Var} {c : Var} {B_c : CaptureBound Var}
    {C₀ : CaptureSet Var} {E₁ E₂ : ExistType Var}
    (h : SubExist (Γ ++ ⟨c, .capt B_c⟩ :: Δ) E₁ E₂) (hB : SubBound Δ (.set C₀) B_c) :
    SubExist (Context.mapVal (·.substCapt c C₀) Γ ++ Δ)
      (E₁.substCapt c C₀) (E₂.substCapt c C₀) :=
  h.substCapt_eq rfl hB

omit [HasFresh Var] in
/-- Capture-set substitution preserves `SubCaptTy`. -/
theorem SubCaptTy.substCapt {Γ Δ : Env Var} {c : Var} {B_c : CaptureBound Var}
    {C₀ : CaptureSet Var} {T₁ T₂ : CaptType Var}
    (h : SubCaptTy (Γ ++ ⟨c, .capt B_c⟩ :: Δ) T₁ T₂) (hB : SubBound Δ (.set C₀) B_c) :
    SubCaptTy (Context.mapVal (·.substCapt c C₀) Γ ++ Δ)
      (T₁.substCapt c C₀) (T₂.substCapt c C₀) := by
  cases T₁; cases T₂
  exact ⟨SubShape.substCapt h.1 hB, h.2.substCapt hB⟩

/-! ### Subtyping Inversion Lemmas -/

/-- Left inversion for `allTerm`: a supertype of `∀(x : T₁) E₁` is either `⊤` or `∀(x : T₂) E₂`
with contravariant domain and covariant codomain. -/
theorem SubShape.allTerm_left_inv {Γ : Env Var} {T₁ : CaptType Var} {E₁ : ExistType Var}
    {S : ShapeType Var} (h : SubShape Γ (.allTerm T₁ E₁) S) :
    S = .top ∨
    ∃ T₂ E₂, S = .allTerm T₂ E₂ ∧ SubCaptTy Γ T₂ T₁ ∧
      ∃ L : Finset Var, ∀ x ∉ L,
        SubExist (⟨x, .ty T₂⟩ :: Γ) (E₁.openTmVar 0 x) (E₂.openTmVar 0 x) := by
  change Sub Γ (.inl (.allTerm T₁ E₁)) (.inl S) at h
  generalize heq₁ : Sum.inl (ShapeType.allTerm T₁ E₁) = a at h
  generalize heq₂ : Sum.inl S = b at h
  induction h generalizing T₁ E₁ S with
  | top => cases heq₂; exact Or.inl rfl
  | @refl Γ' _ hΓ hS =>
    cases heq₁; cases heq₂
    have hT₁ : T₁.Wf Γ' := ⟨hS.1.1, fun z hz => hS.2.1 z (Finset.mem_union_left _ hz),
      fun X hX => hS.2.2.1 X (Finset.mem_union_left _ hX),
      fun c hc => hS.2.2.2 c (Finset.mem_union_left _ hc)⟩
    refine Or.inr ⟨T₁, E₁, rfl, SubCaptTy.refl hΓ hT₁, Context.dom Γ', fun x hx => ?_⟩
    have hΓ' : EnvWf (⟨x, .ty T₁⟩ :: Γ') := EnvWf.ty hΓ hT₁ hx
    have hSw : (ShapeType.allTerm T₁ E₁).Wf (⟨x, .ty T₁⟩ :: Γ') :=
      ShapeType.wf_mono_env hS (by
        simpa using envKindLe_weaken (Γ := []) (Δ := [⟨x, .ty T₁⟩]) (Θ := Γ') hΓ'.nodupKeys)
    exact SubExist.refl hΓ' (ShapeType.wf_allTerm_open hSw ⟨T₁, by simp [List.dlookup]⟩)
  | trans _ h₂ ih₁ ih₂ =>
    cases heq₁; cases heq₂
    rcases ih₁ rfl rfl with rfl | ⟨Tm, Em, rfl, hTm, L₁, hE₁⟩
    · exact Or.inl (SubShape.top_inv h₂)
    · rcases ih₂ rfl rfl with rfl | ⟨T₂, E₂, rfl, hT₂, L₂, hE₂⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨T₂, E₂, rfl, hT₂.trans hTm, L₁ ∪ L₂, fun x hx => ?_⟩
        simp only [Finset.mem_union, not_or] at hx
        exact SubExist.trans ((hE₁ x hx.1).narrow_ty_eq (Γ := []) rfl hT₂) (hE₂ x hx.2)
  | tvar | tfun | cfun | capt | exist => cases heq₁
  | func L hS hC hE =>
    cases heq₁; cases heq₂
    exact Or.inr ⟨_, _, rfl, ⟨hS, hC⟩, L, hE⟩

/-- Inversion for `allTerm` subtyping (`fun`). -/
theorem SubShape.fun_inv {Γ : Env Var} {T₁ T₂ : CaptType Var} {E₁ E₂ : ExistType Var}
    (h : SubShape Γ (.allTerm T₁ E₁) (.allTerm T₂ E₂)) :
    SubCaptTy Γ T₂ T₁ ∧
    ∃ L : Finset Var, ∀ x ∉ L,
      SubExist (⟨x, .ty T₂⟩ :: Γ) (E₁.openTmVar 0 x) (E₂.openTmVar 0 x) := by
  rcases SubShape.allTerm_left_inv h with hbad | ⟨_, _, heq, hT, L, hE⟩
  · cases hbad
  · cases heq; exact ⟨hT, L, hE⟩

/-- Left inversion for `allType`. -/
theorem SubShape.allType_left_inv {Γ : Env Var} {S₁ : ShapeType Var} {E₁ : ExistType Var}
    {S : ShapeType Var} (h : SubShape Γ (.allType S₁ E₁) S) :
    S = .top ∨
    ∃ S₂ E₂, S = .allType S₂ E₂ ∧ SubShape Γ S₂ S₁ ∧
      ∃ L : Finset Var, ∀ X ∉ L,
        SubExist (⟨X, .sub S₂⟩ :: Γ) (E₁.openTyVar 0 X) (E₂.openTyVar 0 X) := by
  change Sub Γ (.inl (.allType S₁ E₁)) (.inl S) at h
  generalize heq₁ : Sum.inl (ShapeType.allType S₁ E₁) = a at h
  generalize heq₂ : Sum.inl S = b at h
  induction h generalizing S₁ E₁ S with
  | top => cases heq₂; exact Or.inl rfl
  | @refl Γ' _ hΓ hS =>
    cases heq₁; cases heq₂
    have hS₁ : S₁.Wf Γ' := ⟨hS.1.1, fun z hz => hS.2.1 z (Finset.mem_union_left _ hz),
      fun X hX => hS.2.2.1 X (Finset.mem_union_left _ hX),
      fun c hc => hS.2.2.2 c (Finset.mem_union_left _ hc)⟩
    refine Or.inr ⟨S₁, E₁, rfl, .refl hΓ hS₁, Context.dom Γ', fun X hX => ?_⟩
    have hΓ' : EnvWf (⟨X, .sub S₁⟩ :: Γ') := EnvWf.sub hΓ hS₁ hX
    have hSw : (ShapeType.allType S₁ E₁).Wf (⟨X, .sub S₁⟩ :: Γ') :=
      ShapeType.wf_mono_env hS (by
        simpa using envKindLe_weaken (Γ := []) (Δ := [⟨X, .sub S₁⟩]) (Θ := Γ') hΓ'.nodupKeys)
    exact SubExist.refl hΓ'
      (ShapeType.wf_allType_open hSw (ShapeType.wf_fvar (S := S₁) (by simp [List.dlookup])))
  | trans _ h₂ ih₁ ih₂ =>
    cases heq₁; cases heq₂
    rcases ih₁ rfl rfl with rfl | ⟨Sm, Em, rfl, hSm, L₁, hE₁⟩
    · exact Or.inl (SubShape.top_inv h₂)
    · rcases ih₂ rfl rfl with rfl | ⟨S₂, E₂, rfl, hS₂, L₂, hE₂⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨S₂, E₂, rfl, .trans hS₂ hSm, L₁ ∪ L₂, fun X hX => ?_⟩
        simp only [Finset.mem_union, not_or] at hX
        exact SubExist.trans ((hE₁ X hX.1).narrow_sub_eq (Γ := []) rfl hS₂) (hE₂ X hX.2)
  | tvar | func | cfun | capt | exist => cases heq₁
  | tfun L hS hE =>
    cases heq₁; cases heq₂
    exact Or.inr ⟨_, _, rfl, hS, L, hE⟩

/-- Inversion for `allType` subtyping (`tfun`). -/
theorem SubShape.tfun_inv {Γ : Env Var} {S₁ S₂ : ShapeType Var} {E₁ E₂ : ExistType Var}
    (h : SubShape Γ (.allType S₁ E₁) (.allType S₂ E₂)) :
    SubShape Γ S₂ S₁ ∧
    ∃ L : Finset Var, ∀ X ∉ L,
      SubExist (⟨X, .sub S₂⟩ :: Γ) (E₁.openTyVar 0 X) (E₂.openTyVar 0 X) := by
  rcases SubShape.allType_left_inv h with hbad | ⟨_, _, heq, hS, L, hE⟩
  · cases hbad
  · cases heq; exact ⟨hS, L, hE⟩

omit [HasFresh Var] in
/-- Left inversion for `allCapt`. -/
theorem SubShape.allCapt_left_inv {Γ : Env Var} {B₁ : CaptureBound Var} {E₁ : ExistType Var}
    {S : ShapeType Var} (h : SubShape Γ (.allCapt B₁ E₁) S) :
    S = .top ∨
    ∃ B₂ E₂, S = .allCapt B₂ E₂ ∧ SubBound Γ B₂ B₁ ∧
      ∃ L : Finset Var, ∀ c ∉ L,
        SubExist (⟨c, .capt B₂⟩ :: Γ) (E₁.openCaptVar 0 c) (E₂.openCaptVar 0 c) := by
  change Sub Γ (.inl (.allCapt B₁ E₁)) (.inl S) at h
  generalize heq₁ : Sum.inl (ShapeType.allCapt B₁ E₁) = a at h
  generalize heq₂ : Sum.inl S = b at h
  induction h generalizing B₁ E₁ S with
  | top => cases heq₂; exact Or.inl rfl
  | @refl Γ' _ hΓ hS =>
    cases heq₁; cases heq₂
    have hB₁ : B₁.Wf Γ' := by
      cases B₁ with
      | star => trivial
      | set C =>
        change CaptureSet.Wf Γ' C
        rw [CaptureSet.wf_iff_lc_fv]
        exact ⟨hS.1.1, fun z hz => hS.2.1 z (Finset.mem_union_left _ hz),
          fun c hc => hS.2.2.2 c (Finset.mem_union_left _ hc)⟩
    refine Or.inr ⟨B₁, E₁, rfl, SubBound.refl hΓ hB₁, Context.dom Γ', fun c hc => ?_⟩
    have hΓ' : EnvWf (⟨c, .capt B₁⟩ :: Γ') := EnvWf.capt hΓ hB₁ hc
    have hSw : (ShapeType.allCapt B₁ E₁).Wf (⟨c, .capt B₁⟩ :: Γ') :=
      ShapeType.wf_mono_env hS (by
        simpa using envKindLe_weaken (Γ := []) (Δ := [⟨c, .capt B₁⟩]) (Θ := Γ') hΓ'.nodupKeys)
    exact SubExist.refl hΓ'
      (ShapeType.wf_allCapt_open hSw
        (CaptureSet.wf_singleton_cvar (B := B₁) (by simp [List.dlookup])))
  | trans _ h₂ ih₁ ih₂ =>
    cases heq₁; cases heq₂
    rcases ih₁ rfl rfl with rfl | ⟨Bm, Em, rfl, hBm, L₁, hE₁⟩
    · exact Or.inl (SubShape.top_inv h₂)
    · rcases ih₂ rfl rfl with rfl | ⟨B₂, E₂, rfl, hB₂, L₂, hE₂⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨B₂, E₂, rfl, hB₂.trans hBm, L₁ ∪ L₂, fun c hc => ?_⟩
        simp only [Finset.mem_union, not_or] at hc
        exact SubExist.trans ((hE₁ c hc.1).narrow_capt_eq (Γ := []) rfl hB₂) (hE₂ c hc.2)
  | tvar | func | tfun | capt | exist => cases heq₁
  | cfun L hB hE =>
    cases heq₁; cases heq₂
    exact Or.inr ⟨_, _, rfl, hB, L, hE⟩

omit [HasFresh Var] in
/-- Inversion for `allCapt` subtyping (`cfun`). -/
theorem SubShape.cfun_inv {Γ : Env Var} {B₁ B₂ : CaptureBound Var} {E₁ E₂ : ExistType Var}
    (h : SubShape Γ (.allCapt B₁ E₁) (.allCapt B₂ E₂)) :
    SubBound Γ B₂ B₁ ∧
    ∃ L : Finset Var, ∀ c ∉ L,
      SubExist (⟨c, .capt B₂⟩ :: Γ) (E₁.openCaptVar 0 c) (E₂.openCaptVar 0 c) := by
  rcases SubShape.allCapt_left_inv h with hbad | ⟨_, _, heq, hB, L, hE⟩
  · cases hbad
  · cases heq; exact ⟨hB, L, hE⟩

end WithFresh

end Papers.arxiv_2601_03768
