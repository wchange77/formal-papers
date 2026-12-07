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

public import Papers.arxiv_2601_03768.Reduction

/-!
# System Capless: Syntactic Type Soundness and Capability Upper-Bounding

This module proves syntactic type soundness and capability upper-bounding for System Capless
under the store-based small-step operational semantics of `fig:reduction` (`main.tex:1220-1267`):

## Main results

* `Typing.evalCtx_decompose`: decomposes `C₀; Γ ⊢ Ψ[e] : E` into a well-typed redex and a
  store-extension-preserving replacement property.
* `preservation` & `preservation_closed`: every store-fresh reduction step preserves typing and
  the top-level capability bound `C₀` while extending the store typing context monotonically.
* `progress` & `progress_closed`: over any capability-only base context `Γ₀`, every well-typed
  configuration is either an answer (`a ::= x | v`) or can take a store-fresh reduction step.
* `app_deref_subcapt`, `tapp_deref_subcapt`, `capp_deref_subcapt`: every application redex
  dereferences only capabilities subcaptured by the program's static use-set `C₀`.
* `type_safety`, `type_safety_closed`, `type_safety_steps`: multi-step type safety and
  capability upper-bounding (`§2.2`, `main.tex:370-375`).
-/

public section

namespace Papers.arxiv_2601_03768

open Cslib Cslib.LambdaCalculus.LocallyNameless

universe u

variable {Var : Type u} [DecidableEq Var] [HasFresh Var]

/-! ### Evaluation Context Decomposition and Replacement -/

/-- Decompose typing of a plugged evaluation context `Ψ[e]` into typing of `e` under the same
use-set `C₀`, together with replacement under arbitrary well-formed context extensions `Δ`. -/
theorem Typing.evalCtx_decompose {C₀ : CaptureSet Var} {Γ : Env Var} {Ψ : EvalCtx Var}
    {e : Term Var} {E : ExistType Var} (h : Typing C₀ Γ (Ψ.fill e) E) :
    ∃ E_in : ExistType Var, Typing C₀ Γ e E_in ∧
      ∀ {Δ : Env Var} {e' : Term Var}, EnvWf (Δ ++ Γ) →
        Typing C₀ (Δ ++ Γ) e' E_in → Typing C₀ (Δ ++ Γ) (Ψ.fill e') E := by
  induction Ψ generalizing E with
  | hole => exact ⟨E, h, fun _ he' => he'⟩
  | letin Ψ u ih =>
    rcases h.letin_inv with ⟨C', T, E', ht, ⟨L, hu⟩, hE', hC', hSub⟩
    have ht₀ : Typing C₀ Γ (Ψ.fill e) (.ty T) :=
      .sub ht (SubExist.refl ht.wf.1 ht.wf.2.2.2) hC'
    rcases ih ht₀ with ⟨E_in, he, hrep⟩
    refine ⟨E_in, he, fun {Δ e'} hEnv he' => ?_⟩
    have ht' : Typing C₀ (Δ ++ Γ) (Ψ.fill e') (.ty T) := hrep hEnv he'
    have hTw : T.Wf (Δ ++ Γ) := ht'.wf.2.2.2
    have hE'w : E'.Wf (Δ ++ Γ) :=
      ExistType.wf_mono_env hE' (by simpa using envKindLe_weaken (Γ := []) hEnv.nodupKeys)
    have hletin : Typing C₀ (Δ ++ Γ) (.letin (Ψ.fill e') u) E' := by
      refine .letin (L ∪ Context.dom (Δ ++ Γ)) ht' (fun x hx => ?_) hE'w
      simp only [Finset.mem_union, not_or] at hx
      have hEnv_x : EnvWf (⟨x, .ty T⟩ :: (Δ ++ Γ)) := EnvWf.ty hEnv hTw hx.2
      have hux := (hu x hx.1).weaken_eq (Γ := [⟨x, .ty T⟩]) (Δ := Δ) (Θ := Γ) rfl
        (by simpa using hEnv_x)
      have hC'_x : Subcapt (⟨x, .ty T⟩ :: (Δ ++ Γ)) C' C₀ :=
        (hC'.weaken_head hEnv).weaken_cons hEnv_x
      exact .sub (by simpa using hux) (SubExist.refl hEnv_x (by simpa using hux.wf.2.2.2)) hC'_x
    exact .sub hletin (hSub.weaken_head hEnv) (Subcapt.refl hEnv ht'.wf.2.1)
  | unpack Ψ u ih =>
    rcases h.unpack_inv with ⟨C', T, F', ht, ⟨L, hu⟩, hF', hC', hSub⟩
    have ht₀ : Typing C₀ Γ (Ψ.fill e) (.ex T) :=
      .sub ht (SubExist.refl ht.wf.1 ht.wf.2.2.2) hC'
    rcases ih ht₀ with ⟨E_in, he, hrep⟩
    refine ⟨E_in, he, fun {Δ e'} hEnv he' => ?_⟩
    have ht' : Typing C₀ (Δ ++ Γ) (Ψ.fill e') (.ex T) := hrep hEnv he'
    have hExw : (ExistType.ex T).Wf (Δ ++ Γ) := ht'.wf.2.2.2
    have hF'w : F'.Wf (Δ ++ Γ) :=
      ExistType.wf_mono_env hF' (by simpa using envKindLe_weaken (Γ := []) hEnv.nodupKeys)
    have hunp : Typing C₀ (Δ ++ Γ) (.unpack (Ψ.fill e') u) F' := by
      refine .unpack (L ∪ Context.dom (Δ ++ Γ)) ht' (fun c hc x hx => ?_) hF'w
      simp only [Finset.mem_union, not_or] at hc
      simp only [Finset.mem_insert, Finset.mem_union, not_or] at hx
      have hEnv_c : EnvWf (⟨c, .capt .star⟩ :: (Δ ++ Γ)) := EnvWf.capt hEnv trivial hc.2
      have hEx_c : (ExistType.ex T).Wf (⟨c, .capt .star⟩ :: (Δ ++ Γ)) :=
        ExistType.wf_mono_env hExw (by
          simpa using envKindLe_weaken (Γ := []) (Δ := [⟨c, .capt .star⟩])
            (Θ := Δ ++ Γ) hEnv_c.nodupKeys)
      have hTc : (T.openCaptVar 0 c).Wf (⟨c, .capt .star⟩ :: (Δ ++ Γ)) :=
        ExistType.wf_ex_open hEx_c
          (CaptureSet.wf_singleton_cvar (B := .star) (by simp [List.dlookup]))
      have hx_dom : x ∉ Context.dom (⟨c, .capt .star⟩ :: (Δ ++ Γ)) := by
        simp only [mem_ctxDom_cons, not_or]
        exact ⟨hx.1, hx.2.2⟩
      have hEnv_xc : EnvWf (⟨x, .ty (T.openCaptVar 0 c)⟩ :: ⟨c, .capt .star⟩ :: (Δ ++ Γ)) :=
        EnvWf.ty hEnv_c hTc hx_dom
      have hux := (hu c hc.1 x (by simp [hx.1, hx.2.1])).weaken_eq
        (Γ := [⟨x, .ty (T.openCaptVar 0 c)⟩, ⟨c, .capt .star⟩]) (Δ := Δ) (Θ := Γ) rfl
        (by simpa using hEnv_xc)
      have hC'_xc : Subcapt (⟨x, .ty (T.openCaptVar 0 c)⟩ :: ⟨c, .capt .star⟩ :: (Δ ++ Γ))
          C' C₀ :=
        ((hC'.weaken_head hEnv).weaken_cons hEnv_c).weaken_cons hEnv_xc
      exact .sub (by simpa using hux) (SubExist.refl hEnv_xc (by simpa using hux.wf.2.2.2)) hC'_xc
    exact .sub hunp (hSub.weaken_head hEnv) (Subcapt.refl hEnv ht'.wf.2.1)

/-! ### Preservation of Typing and Capability Use-Sets -/

omit [HasFresh Var] in
private theorem mem_dom_of_mem_dlookup {α : Type u} {l : Context Var α} {x : Var} {v : α}
    (h : v ∈ l.dlookup x) : x ∈ Context.dom l := by
  induction l with
  | nil => simp [List.dlookup] at h
  | cons p tl ih =>
    rcases p with ⟨k, val⟩
    by_cases hxk : x = k
    · subst hxk; simp
    · have h' : v ∈ tl.dlookup x := by simpa [List.dlookup, Ne.symm hxk] using h
      exact mem_ctxDom_cons.mpr (Or.inr (ih h'))

omit [HasFresh Var] in
private theorem notMem_base_captureSet {Γ₀ Γ : Env Var} {σ : Store Var} {C₀ : CaptureSet Var}
    {x : Var} (hst : StoreTyping Γ₀ σ Γ) (hC₀ : C₀.Wf Γ₀) (hx : x ∈ Context.dom σ) :
    Capture.tvar x ∉ C₀ := by
  intro hmem
  have hdom : x ∉ Context.dom Γ₀ := hst.disjoint_base hx
  obtain ⟨T, hT⟩ := (CaptureSet.wf_iff_lc_fv.mp hC₀).2.1 x (CaptureSet.mem_fvTm_iff.mpr hmem)
  exact hdom (mem_dom_of_mem_dlookup hT)

omit [HasFresh Var] in
private theorem captureSet_substTmVar_insert_self {z y : Var} {C : CaptureSet Var}
    (hz : z ∉ C.fvTm) :
    (insert (.tvar z) C).substTmVar z y = insert (.tvar y) C := by
  simp [CaptureSet.substTmVar_of_notMem_fvTm hz]

private theorem preservation_apply {Γ₀ Γ : Env Var} {σ : Store Var} {C₀ : CaptureSet Var}
    {x y : Var} {T₁ : CaptType Var} {t₁ : Term Var} {E : ExistType Var}
    (hst : StoreTyping Γ₀ σ Γ) (hC₀ : C₀.Wf Γ₀)
    (ht : Typing C₀ Γ (.app (.fvar x) (.fvar y)) E)
    (hmem : Term.abs T₁ t₁ ∈ σ.dlookup x) :
    Typing C₀ Γ (t₁.openTmVar 0 y) E := by
  rcases ht.app_inv with ⟨C', T₂, E₂, C_f, hx, hy, hC', hE⟩
  rcases hx.var_inv with ⟨Sₓ, Cₓ, hx_mem, hx_use, hx_sub⟩
  rcases hst.lookup_store hmem with ⟨_, T_s, hTs_mem, hv_ty⟩
  have hTs_eq : T_s = .mk Sₓ Cₓ := by
    have heq := Option.mem_unique hTs_mem hx_mem
    cases heq; rfl
  subst hTs_eq
  rcases hv_ty.abs_inv with ⟨C_abs, E₁, _, hC_abs, ⟨L₁, hbody⟩, habs_sub⟩
  have hFunSub : SubShape Γ (.allTerm T₁ E₁) (.allTerm T₂ E₂) :=
    .trans (SubExist.ty_inv habs_sub).1 (SubExist.ty_inv hx_sub).1
  rcases SubShape.fun_inv hFunSub with ⟨hDom, L₂, hCod⟩
  rcases hy.var_inv with ⟨Sᵧ, Cᵧ, hy_mem, hy_use, hy_sub⟩
  have hy_T₂ : SubCaptTy Γ (.mk Sᵧ {.tvar y}) T₂ := SubExist.ty_inv hy_sub
  have hy_T₁ : SubCaptTy Γ (.mk Sᵧ {.tvar y}) T₁ := hy_T₂.trans hDom
  obtain ⟨z, hz⟩ := HasFresh.fresh_exists
    (L₁ ∪ L₂ ∪ t₁.fvTm ∪ E₁.fvTm ∪ E₂.fvTm ∪ C_abs.fvTm)
  simp only [Finset.mem_union, not_or] at hz
  cases T₁ with | mk ST₁ CT₁ =>
  cases T₂ with | mk ST₂ CT₂ =>
  have hbody_sub := (hbody z hz.1.1.1.1.1).substTmVar hy_mem hy_T₁.1 hy_T₁.2
  rw [Term.substTmVar_openTmVar_intro hz.1.1.1.2,
      ExistType.substTmVar_openTmVar_intro hz.1.1.2,
      captureSet_substTmVar_insert_self hz.2] at hbody_sub
  have hcod_sub := (hCod z hz.1.1.1.1.2).substTmVar (Γ := []) hy_mem hy_T₂.2
  simp only [ExistType.substTmVar_openTmVar_intro hz.1.1.2,
    ExistType.substTmVar_openTmVar_intro hz.1.2] at hcod_sub
  have hx_dom : x ∈ Context.dom σ := mem_dom_of_mem_dlookup hmem
  have hx_not_C₀ : Capture.tvar x ∉ C₀ := notMem_base_captureSet hst hC₀ hx_dom
  have hCₓ_C₀ : Subcapt Γ Cₓ C₀ := Subcapt.elim_tvar hx_mem (.trans hx_use hC') hx_not_C₀
  have hC_abs_C₀ : Subcapt Γ C_abs C₀ := .trans (SubExist.ty_inv habs_sub).2 hCₓ_C₀
  have hy_C₀ : Subcapt Γ {.tvar y} C₀ := .trans hy_use hC'
  have hUse : Subcapt Γ (insert (.tvar y) C_abs) C₀ := by
    rw [Finset.insert_eq]
    exact .set hy_C₀ hC_abs_C₀
  exact .sub hbody_sub (SubExist.trans hcod_sub hE) hUse

private theorem preservation_tapply {Γ₀ Γ : Env Var} {σ : Store Var} {C₀ : CaptureSet Var}
    {x : Var} {S₁ S' : ShapeType Var} {t₁ : Term Var} {E : ExistType Var}
    (hst : StoreTyping Γ₀ σ Γ) (hC₀ : C₀.Wf Γ₀)
    (ht : Typing C₀ Γ (.tapp (.fvar x) S') E)
    (hmem : Term.tabs S₁ t₁ ∈ σ.dlookup x) :
    Typing C₀ Γ (t₁.openTy 0 S') E := by
  rcases ht.tapp_inv with ⟨C', E₂, C_f, hx, hC', hE⟩
  rcases hx.var_inv with ⟨Sₓ, Cₓ, hx_mem, hx_use, hx_sub⟩
  rcases hst.lookup_store hmem with ⟨_, T_s, hTs_mem, hv_ty⟩
  have hTs_eq : T_s = .mk Sₓ Cₓ := by
    cases Option.mem_unique hTs_mem hx_mem; rfl
  subst hTs_eq
  rcases hv_ty.tabs_inv with ⟨C_tabs, E₁, _, _, ⟨L₁, hbody⟩, htabs_sub⟩
  have hFunSub : SubShape Γ (.allType S₁ E₁) (.allType S' E₂) :=
    .trans (SubExist.ty_inv htabs_sub).1 (SubExist.ty_inv hx_sub).1
  rcases SubShape.tfun_inv hFunSub with ⟨hBound, L₂, hCod⟩
  obtain ⟨X, hX⟩ := HasFresh.fresh_exists (L₁ ∪ L₂ ∪ t₁.fvTy ∪ E₁.fvTy ∪ E₂.fvTy)
  simp only [Finset.mem_union, not_or] at hX
  have hbody_sub := (hbody X hX.1.1.1.1).substTy hBound
  rw [Term.substTy_openTyVar_intro hX.1.1.2,
      ExistType.substTy_openTyVar_intro hX.1.2] at hbody_sub
  have hS'_refl : SubShape Γ S' S' := .refl hst.envWf (SubShape.wf hBound).2.1
  have hcod_sub := (hCod X hX.1.1.1.2).substTy (Γ := []) hS'_refl
  simp only [ExistType.substTy_openTyVar_intro hX.1.2,
    ExistType.substTy_openTyVar_intro hX.2] at hcod_sub
  have hx_dom : x ∈ Context.dom σ := mem_dom_of_mem_dlookup hmem
  have hx_not_C₀ : Capture.tvar x ∉ C₀ := notMem_base_captureSet hst hC₀ hx_dom
  have hC_tabs_C₀ : Subcapt Γ C_tabs C₀ :=
    .trans (SubExist.ty_inv htabs_sub).2 (Subcapt.elim_tvar hx_mem (.trans hx_use hC') hx_not_C₀)
  exact .sub hbody_sub (SubExist.trans hcod_sub hE) hC_tabs_C₀

private theorem preservation_capply {Γ₀ Γ : Env Var} {σ : Store Var} {C₀ D : CaptureSet Var}
    {x : Var} {B₁ : CaptureBound Var} {t₁ : Term Var} {E : ExistType Var}
    (hst : StoreTyping Γ₀ σ Γ) (hC₀ : C₀.Wf Γ₀)
    (ht : Typing C₀ Γ (.capp (.fvar x) D) E)
    (hmem : Term.cabs B₁ t₁ ∈ σ.dlookup x) :
    Typing C₀ Γ (t₁.openCapt 0 D) E := by
  rcases ht.capp_inv with ⟨C', E₂, C_f, hx, hC', hE⟩
  rcases hx.var_inv with ⟨Sₓ, Cₓ, hx_mem, hx_use, hx_sub⟩
  rcases hst.lookup_store hmem with ⟨_, T_s, hTs_mem, hv_ty⟩
  have hTs_eq : T_s = .mk Sₓ Cₓ := by
    cases Option.mem_unique hTs_mem hx_mem; rfl
  subst hTs_eq
  rcases hv_ty.cabs_inv with ⟨C_cabs, E₁, _, _, ⟨L₁, hbody⟩, hcabs_sub⟩
  have hFunSub : SubShape Γ (.allCapt B₁ E₁) (.allCapt (.set D) E₂) :=
    .trans (SubExist.ty_inv hcabs_sub).1 (SubExist.ty_inv hx_sub).1
  rcases SubShape.cfun_inv hFunSub with ⟨hBound, L₂, hCod⟩
  obtain ⟨c, hc⟩ := HasFresh.fresh_exists
    (L₁ ∪ L₂ ∪ t₁.fvCapt ∪ E₁.fvCapt ∪ E₂.fvCapt ∪ C_cabs.fvCapt)
  simp only [Finset.mem_union, not_or] at hc
  have hbody_sub := (hbody c hc.1.1.1.1.1).substCapt hBound
  rw [Term.substCapt_openCaptVar_intro hc.1.1.1.2,
      ExistType.substCapt_openCaptVar_intro hc.1.1.2,
      CaptureSet.substCapt_of_notMem_fvCapt hc.2] at hbody_sub
  have hD_refl : SubBound Γ (.set D) (.set D) := SubBound.refl hst.envWf hBound.wf.2.1
  have hcod_sub := (hCod c hc.1.1.1.1.2).substCapt (Γ := []) hD_refl
  simp only [ExistType.substCapt_openCaptVar_intro hc.1.1.2,
    ExistType.substCapt_openCaptVar_intro hc.1.2] at hcod_sub
  have hx_dom : x ∈ Context.dom σ := mem_dom_of_mem_dlookup hmem
  have hx_not_C₀ : Capture.tvar x ∉ C₀ := notMem_base_captureSet hst hC₀ hx_dom
  have hC_cabs_C₀ : Subcapt Γ C_cabs C₀ :=
    .trans (SubExist.ty_inv hcabs_sub).2 (Subcapt.elim_tvar hx_mem (.trans hx_use hC') hx_not_C₀)
  exact .sub hbody_sub (SubExist.trans hcod_sub hE) hC_cabs_C₀

private theorem preservation_rename {Γ : Env Var} {C₀ : CaptureSet Var} {y : Var} {u : Term Var}
    {E : ExistType Var} (ht : Typing C₀ Γ (.letin (.var (.fvar y)) u) E) :
    Typing C₀ Γ (u.openTmVar 0 y) E := by
  rcases ht.letin_inv with ⟨C', T, E', hy, ⟨L, hu⟩, hE', hC', hSub⟩
  rcases hy.var_inv with ⟨Sᵧ, Cᵧ, hy_mem, _, hy_sub⟩
  have hy_T : SubCaptTy Γ (.mk Sᵧ {.tvar y}) T := SubExist.ty_inv hy_sub
  obtain ⟨x, hx⟩ := HasFresh.fresh_exists (L ∪ u.fvTm ∪ C'.fvTm ∪ E'.fvTm)
  simp only [Finset.mem_union, not_or] at hx
  cases T with | mk ST CT =>
  have hsub := (hu x hx.1.1.1).substTmVar hy_mem hy_T.1 hy_T.2
  rw [Term.substTmVar_openTmVar_intro hx.1.1.2,
      CaptureSet.substTmVar_of_notMem_fvTm hx.1.2,
      ExistType.substTmVar_of_notMem_fvTm hx.2] at hsub
  exact .sub hsub hSub hC'

private theorem preservation_rename_e {Γ : Env Var} {C₀ Cₚ : CaptureSet Var} {y : Var}
    {u : Term Var} {E : ExistType Var}
    (ht : Typing C₀ Γ (.unpack (.pack Cₚ (.fvar y)) u) E) :
    Typing C₀ Γ ((u.openCapt 0 Cₚ).openTmVar 0 y) E := by
  rcases ht.unpack_inv with ⟨C', T, F', hp, ⟨L, hu⟩, hF', hC', hSub⟩
  rcases hp.pack_inv with ⟨T₀, C'', hCₚ, _, hy, hExSub⟩
  rcases hExSub.ex_inv with ⟨L₂, hT_sub⟩
  have hΓ : EnvWf Γ := ht.wf.1
  have hCₚ_lc : Cₚ.LC := CaptureSet.wf_lc hCₚ
  have hStar : SubBound Γ (.set Cₚ) .star := .star hΓ hCₚ
  obtain ⟨c, hc⟩ := HasFresh.fresh_exists
    (L ∪ L₂ ∪ u.fvCapt ∪ T₀.fvCapt ∪ T.fvCapt ∪ C'.fvCapt ∪ F'.fvCapt)
  simp only [Finset.mem_union, not_or] at hc
  have hT_open_sub : SubCaptTy Γ (T₀.openCapt 0 Cₚ) (T.openCapt 0 Cₚ) := by
    have hsub := (hT_sub c hc.1.1.1.1.1.2).substCapt (Γ := []) hStar
    simpa [CaptType.substCapt_openCaptVar_intro hc.1.1.1.2,
      CaptType.substCapt_openCaptVar_intro hc.1.1.2] using hsub
  rcases hy.var_inv with ⟨Sᵧ, Cᵧ, hy_mem, _, hy_sub⟩
  have hy_T : SubCaptTy Γ (.mk Sᵧ {.tvar y}) (T.openCapt 0 Cₚ) :=
    (SubExist.ty_inv hy_sub).trans hT_open_sub
  obtain ⟨x, hx⟩ := HasFresh.fresh_exists
    (insert c L ∪ (u.openCapt 0 Cₚ).fvTm ∪ C'.fvTm ∪ F'.fvTm)
  simp only [Finset.mem_union, not_or] at hx
  have h1 := (hu c hc.1.1.1.1.1.1 x hx.1.1.1).substCapt_eq
    (Γ := [⟨x, .ty (T.openCaptVar 0 c)⟩]) rfl hStar
  have h1' : Typing C' (⟨x, .ty (T.openCapt 0 Cₚ)⟩ :: Γ)
      ((u.openCapt 0 Cₚ).openTmVar 0 x) F' := by
    simpa [CaptType.substCapt_openCaptVar_intro hc.1.1.2,
      CaptureSet.substCapt_of_notMem_fvCapt hc.1.2,
      ExistType.substCapt_of_notMem_fvCapt hc.2,
      Term.substCapt_openTmVar_comm _ _ _ _ hCₚ_lc,
      Term.substCapt_openCaptVar_intro hc.1.1.1.1.2] using h1
  generalize hTopen : T.openCapt 0 Cₚ = Tc at h1' hy_T
  cases Tc with | mk STc CTc =>
  have h2 := h1'.substTmVar hy_mem hy_T.1 hy_T.2
  rw [Term.substTmVar_openTmVar_intro hx.1.1.2,
      CaptureSet.substTmVar_of_notMem_fvTm hx.1.2,
      ExistType.substTmVar_of_notMem_fvTm hx.2] at h2
  exact .sub h2 hSub hC'

private theorem preservation_lift {Γ₀ Γ : Env Var} {σ : Store Var} {C₀ : CaptureSet Var}
    {v u : Term Var} {l : Var} {E : ExistType Var}
    (hst : StoreTyping Γ₀ σ Γ) (ht : Typing C₀ Γ (.letin v u) E)
    (hv : v.IsVal) (hl : l ∉ Context.dom Γ) :
    ∃ T : CaptType Var,
      StoreTyping Γ₀ (⟨l, v⟩ :: σ) (⟨l, .ty T⟩ :: Γ) ∧
      Typing C₀ (⟨l, .ty T⟩ :: Γ) (u.openTmVar 0 l) E := by
  rcases ht.letin_inv with ⟨C', T, E', hv_ty, ⟨L, hu⟩, _, hC', hSub⟩
  have hv_empty : Typing ∅ Γ v (.ty T) := hv_ty.value_empty_use hv
  have hst' : StoreTyping Γ₀ (⟨l, v⟩ :: σ) (⟨l, .ty T⟩ :: Γ) :=
    StoreTyping.cons hst hv hl hv_empty
  have hEnv' : EnvWf (⟨l, .ty T⟩ :: Γ) := hst'.envWf
  have hTw : T.Wf (⟨l, .ty T⟩ :: Γ) :=
    CaptType.wf_mono_env hv_empty.wf.2.2.2
      (by simpa using envKindLe_weaken (Γ := []) (Δ := [⟨l, .ty T⟩]) (Θ := Γ) hEnv'.nodupKeys)
  obtain ⟨x, hx⟩ := HasFresh.fresh_exists
    (L ∪ u.fvTm ∪ C'.fvTm ∪ E'.fvTm ∪ Context.dom (⟨l, .ty T⟩ :: Γ))
  simp only [Finset.mem_union, not_or] at hx
  have hEnv_xl : EnvWf (⟨x, .ty T⟩ :: ⟨l, .ty T⟩ :: Γ) := EnvWf.ty hEnv' hTw hx.2
  have hux := (hu x hx.1.1.1.1).weaken_eq (Γ := [⟨x, .ty T⟩]) (Δ := [⟨l, .ty T⟩]) (Θ := Γ) rfl
    (by simpa using hEnv_xl)
  cases T with | mk ST CT =>
  have hl_mem : Binding.ty (.mk ST CT) ∈ (⟨l, .ty (.mk ST CT)⟩ :: Γ).dlookup l := by
    simp [List.dlookup]
  have hST_wf : ST.Wf (⟨l, .ty (.mk ST CT)⟩ :: Γ) := (CaptType.wf_mk_iff.mp hTw).1
  have hsub := (by simpa using hux : Typing C' (⟨x, .ty (.mk ST CT)⟩ :: ⟨l, .ty (.mk ST CT)⟩ :: Γ)
      (u.openTmVar 0 x) E').substTmVar hl_mem
    (.refl hEnv' hST_wf) (.var hEnv' hl_mem)
  rw [Term.substTmVar_openTmVar_intro hx.1.1.1.2,
      CaptureSet.substTmVar_of_notMem_fvTm hx.1.1.2,
      ExistType.substTmVar_of_notMem_fvTm hx.1.2] at hsub
  exact ⟨.mk ST CT, hst', .sub hsub (hSub.weaken_cons hEnv') (hC'.weaken_cons hEnv')⟩

/-- Type and capability-bound preservation for System Capless (`fig:reduction`). -/
theorem preservation {Γ₀ Γ : Env Var} {σ σ' : Store Var} {C₀ : CaptureSet Var}
    {t t' : Term Var} {E : ExistType Var}
    (hst : StoreTyping Γ₀ σ Γ) (hC₀ : C₀.Wf Γ₀)
    (ht : Typing C₀ Γ t E) (hred : Red σ t σ' t') (hfresh : StoreFresh Γ₀ σ σ') :
    ∃ Δ : Env Var, StoreTyping Γ₀ σ' (Δ ++ Γ) ∧ Typing C₀ (Δ ++ Γ) t' E := by
  cases hred with
  | @apply Ψ x y T₁ t₁ hmem =>
    rcases ht.evalCtx_decompose with ⟨E_in, he, hrep⟩
    have he' := preservation_apply hst hC₀ he hmem
    exact ⟨[], hst, hrep hst.envWf he'⟩
  | @tapply Ψ x S₁ S' t₁ hmem =>
    rcases ht.evalCtx_decompose with ⟨E_in, he, hrep⟩
    have he' := preservation_tapply hst hC₀ he hmem
    exact ⟨[], hst, hrep hst.envWf he'⟩
  | @capply Ψ x B₁ D t₁ hmem =>
    rcases ht.evalCtx_decompose with ⟨E_in, he, hrep⟩
    have he' := preservation_capply hst hC₀ he hmem
    exact ⟨[], hst, hrep hst.envWf he'⟩
  | @rename Ψ y u =>
    rcases ht.evalCtx_decompose with ⟨E_in, he, hrep⟩
    have he' := preservation_rename he
    exact ⟨[], hst, hrep hst.envWf he'⟩
  | @rename_e Ψ Cₚ y u =>
    rcases ht.evalCtx_decompose with ⟨E_in, he, hrep⟩
    have he' := preservation_rename_e he
    exact ⟨[], hst, hrep hst.envWf he'⟩
  | @lift Ψ v u l hv hl_store =>
    have hl_base : l ∉ Context.dom Γ₀ :=
      hfresh l (by simp) hl_store
    have hl_Γ : l ∉ Context.dom Γ := by
      rw [hst.dom_eq, Finset.mem_union, not_or]
      exact ⟨hl_store, hl_base⟩
    rcases ht.evalCtx_decompose with ⟨E_in, he, hrep⟩
    rcases preservation_lift hst he hv hl_Γ with ⟨T, hst', he'⟩
    exact ⟨[⟨l, .ty T⟩], hst', hrep hst'.envWf he'⟩

/-- Closed-program preservation (`Γ₀ = []`), requiring no external freshness side condition. -/
theorem preservation_closed {Γ : Env Var} {σ σ' : Store Var} {C₀ : CaptureSet Var}
    {t t' : Term Var} {E : ExistType Var}
    (hst : StoreTyping [] σ Γ) (hC₀ : C₀.Wf [])
    (ht : Typing C₀ Γ t E) (hred : Red σ t σ' t') :
    ∃ Δ : Env Var, StoreTyping [] σ' (Δ ++ Γ) ∧ Typing C₀ (Δ ++ Γ) t' E :=
  preservation hst hC₀ ht hred (storeFresh_nil σ σ')

/-! ### Progress -/

/-- Progress: over any capability-only base context `Γ₀`, every well-typed configuration is
either an answer (`a ::= x | v`) or can take a store-fresh reduction step. -/
theorem progress {Γ₀ Γ : Env Var} {σ : Store Var} {C₀ : CaptureSet Var}
    {t : Term Var} {E : ExistType Var}
    (hcap : CapOnlyCtx Γ₀) (hst : StoreTyping Γ₀ σ Γ) (ht : Typing C₀ Γ t E) :
    t.IsAns ∨ ∃ σ' t', Red σ t σ' t' ∧ StoreFresh Γ₀ σ σ' := by
  induction ht with
  | var _ _ => exact Or.inl (.var _)
  | pack _ _ _ => exact Or.inl (.val (.pack _ _))
  | abs _ _ _ _ => exact Or.inl (.val (.abs _ _))
  | tabs _ _ _ _ => exact Or.inl (.val (.tabs _ _))
  | cabs _ _ _ _ => exact Or.inl (.val (.cabs _ _))
  | sub _ _ _ ih => exact ih hst
  | @app C C' Γ x y T E hx _ _ _ =>
    rcases hx.var_inv with ⟨Sₓ, Cₓ, hx_mem, _, hx_sub⟩
    have hne : Sₓ ≠ .top := by
      intro heq; subst heq
      cases SubShape.top_inv (SubExist.ty_inv hx_sub).1
    rcases hst.lookup_non_top_in_store hcap hx_mem hne with ⟨v, hv_mem, hv_val, hv_ty⟩
    have hv_fun : Typing ∅ Γ v (.ty (.mk (.allTerm T E) Cₓ)) :=
      .sub hv_ty (.capt (SubExist.ty_inv hx_sub).1
        (Subcapt.refl hst.envWf (CaptType.wf_mk_iff.mp hv_ty.wf.2.2.2).2))
        (Subcapt.empty hst.envWf (CaptureSet.wf_empty _))
    rcases hv_fun.canonical_form_fun hv_val with ⟨T₁, t₁, rfl⟩
    exact Or.inr ⟨σ, t₁.openTmVar 0 y, .apply (Ψ := .hole) hv_mem, storeFresh_refl Γ₀ σ⟩
  | @tapp C C' Γ x S E hx _ =>
    rcases hx.var_inv with ⟨Sₓ, Cₓ, hx_mem, _, hx_sub⟩
    have hne : Sₓ ≠ .top := by
      intro heq; subst heq
      cases SubShape.top_inv (SubExist.ty_inv hx_sub).1
    rcases hst.lookup_non_top_in_store hcap hx_mem hne with ⟨v, hv_mem, hv_val, hv_ty⟩
    have hv_tfun : Typing ∅ Γ v (.ty (.mk (.allType S E) Cₓ)) :=
      .sub hv_ty (.capt (SubExist.ty_inv hx_sub).1
        (Subcapt.refl hst.envWf (CaptType.wf_mk_iff.mp hv_ty.wf.2.2.2).2))
        (Subcapt.empty hst.envWf (CaptureSet.wf_empty _))
    rcases hv_tfun.canonical_form_tfun hv_val with ⟨S₁, t₁, rfl⟩
    exact Or.inr ⟨σ, t₁.openTy 0 S, .tapply (Ψ := .hole) hv_mem, storeFresh_refl Γ₀ σ⟩
  | @capp C C' Γ x D E hx _ =>
    rcases hx.var_inv with ⟨Sₓ, Cₓ, hx_mem, _, hx_sub⟩
    have hne : Sₓ ≠ .top := by
      intro heq; subst heq
      cases SubShape.top_inv (SubExist.ty_inv hx_sub).1
    rcases hst.lookup_non_top_in_store hcap hx_mem hne with ⟨v, hv_mem, hv_val, hv_ty⟩
    have hv_cfun : Typing ∅ Γ v (.ty (.mk (.allCapt (.set D) E) Cₓ)) :=
      .sub hv_ty (.capt (SubExist.ty_inv hx_sub).1
        (Subcapt.refl hst.envWf (CaptType.wf_mk_iff.mp hv_ty.wf.2.2.2).2))
        (Subcapt.empty hst.envWf (CaptureSet.wf_empty _))
    rcases hv_cfun.canonical_form_cfun hv_val with ⟨B₁, t₁, rfl⟩
    exact Or.inr ⟨σ, t₁.openCapt 0 D, .capply (Ψ := .hole) hv_mem, storeFresh_refl Γ₀ σ⟩
  | @letin C Γ t u T E L ht_sub _ _ ih₁ _ =>
    rcases ih₁ hst with hans | ⟨σ', t', hred, hfr⟩
    · cases hans with
      | var z =>
        cases z with
        | bvar i => exact absurd ht_sub.wf.2.2.1 (by simp)
        | fvar y =>
          exact Or.inr ⟨σ, u.openTmVar 0 y, .rename (Ψ := .hole), storeFresh_refl Γ₀ σ⟩
      | val hv =>
        obtain ⟨l, hl⟩ := HasFresh.fresh_exists (Context.dom Γ)
        have hl_split : l ∉ Context.dom σ ∧ l ∉ Context.dom Γ₀ := by
          rw [hst.dom_eq, Finset.mem_union, not_or] at hl
          exact hl
        refine Or.inr ⟨⟨l, t⟩ :: σ, u.openTmVar 0 l, .lift (Ψ := .hole) hv hl_split.1, ?_⟩
        intro k hk1 hk2
        simp only [mem_ctxDom_cons] at hk1
        rcases hk1 with rfl | hk'
        · exact hl_split.2
        · exact absurd hk' hk2
    · exact Or.inr ⟨σ', .letin t' u, hred.lift_letin u, hfr⟩
  | @unpack C Γ t u T F L ht_sub _ _ ih₁ _ =>
    rcases ih₁ hst with hans | ⟨σ', t', hred, hfr⟩
    · cases hans with
      | var z =>
        cases z with
        | bvar i => exact absurd ht_sub.wf.2.2.1 (by simp)
        | fvar y => exact False.elim ht_sub.not_var_ex
      | val hv =>
        rcases ht_sub.canonical_form_exist hv with ⟨Cₚ, y, rfl⟩
        exact Or.inr ⟨σ, (u.openCapt 0 Cₚ).openTmVar 0 y,
          .rename_e (Ψ := .hole), storeFresh_refl Γ₀ σ⟩
    · exact Or.inr ⟨σ', .unpack t' u, hred.lift_unpack u, hfr⟩

/-- Closed-program progress (`Γ₀ = []`). -/
theorem progress_closed {Γ : Env Var} {σ : Store Var} {C₀ : CaptureSet Var}
    {t : Term Var} {E : ExistType Var}
    (hst : StoreTyping [] σ Γ) (ht : Typing C₀ Γ t E) :
    t.IsAns ∨ ∃ σ' t', Red σ t σ' t' := by
  rcases progress capOnlyCtx_nil hst ht with hans | ⟨σ', t', hred, _⟩
  · exact Or.inl hans
  · exact Or.inr ⟨σ', t', hred⟩

/-! ### Capability Access Upper-Bounding -/

/-- Any term-application redex `Ψ[x y]` well-typed under use-set `C₀` only accesses capabilities
`{x}` and `{y}` subcaptured by `C₀`. -/
theorem app_deref_subcapt {Γ : Env Var} {C₀ : CaptureSet Var} {Ψ : EvalCtx Var}
    {x y : Var} {E : ExistType Var}
    (ht : Typing C₀ Γ (Ψ.fill (.app (.fvar x) (.fvar y))) E) :
    Subcapt Γ {.tvar x} C₀ ∧ Subcapt Γ {.tvar y} C₀ := by
  rcases ht.evalCtx_decompose with ⟨E_in, he, _⟩
  rcases he.app_inv with ⟨C', _, _, _, hx, hy, hC', _⟩
  rcases hx.var_inv with ⟨_, _, _, hx_use, _⟩
  rcases hy.var_inv with ⟨_, _, _, hy_use, _⟩
  exact ⟨.trans hx_use hC', .trans hy_use hC'⟩

/-- Any type-application redex `Ψ[x[S]]` well-typed under use-set `C₀` only accesses capability
`{x}` subcaptured by `C₀`. -/
theorem tapp_deref_subcapt {Γ : Env Var} {C₀ : CaptureSet Var} {Ψ : EvalCtx Var}
    {x : Var} {S : ShapeType Var} {E : ExistType Var}
    (ht : Typing C₀ Γ (Ψ.fill (.tapp (.fvar x) S)) E) :
    Subcapt Γ {.tvar x} C₀ := by
  rcases ht.evalCtx_decompose with ⟨E_in, he, _⟩
  rcases he.tapp_inv with ⟨C', _, _, hx, hC', _⟩
  rcases hx.var_inv with ⟨_, _, _, hx_use, _⟩
  exact .trans hx_use hC'

/-- Any capture-application redex `Ψ[x[D]]` well-typed under use-set `C₀` only accesses
capability `{x}` subcaptured by `C₀`. -/
theorem capp_deref_subcapt {Γ : Env Var} {C₀ D : CaptureSet Var} {Ψ : EvalCtx Var}
    {x : Var} {E : ExistType Var}
    (ht : Typing C₀ Γ (Ψ.fill (.capp (.fvar x) D)) E) :
    Subcapt Γ {.tvar x} C₀ := by
  rcases ht.evalCtx_decompose with ⟨E_in, he, _⟩
  rcases he.capp_inv with ⟨C', _, _, hx, hC', _⟩
  rcases hx.var_inv with ⟨_, _, _, hx_use, _⟩
  exact .trans hx_use hC'

/-! ### Multi-Step Type Safety and Capability Upper-Bounding -/

/-- Multi-step preservation along `FreshRedStar Γ₀`. -/
theorem preservation_multi {Γ₀ Γ : Env Var} {σ σ' : Store Var} {C₀ : CaptureSet Var}
    {t t' : Term Var} {E : ExistType Var}
    (hst : StoreTyping Γ₀ σ Γ) (hC₀ : C₀.Wf Γ₀)
    (ht : Typing C₀ Γ t E) (hstar : FreshRedStar Γ₀ (σ, t) (σ', t')) :
    ∃ Γ' : Env Var, StoreTyping Γ₀ σ' Γ' ∧ Typing C₀ Γ' t' E := by
  generalize hc₁ : (σ, t) = c₁ at hstar
  generalize hc₂ : (σ', t') = c₂ at hstar
  induction hstar generalizing σ t σ' t' Γ with
  | refl =>
    cases hc₁.trans hc₂.symm
    exact ⟨Γ, hst, ht⟩
  | @tail c_mid c_end _ hstep ih =>
    subst hc₁; subst hc₂
    rcases ih hst ht rfl rfl with ⟨Γ_mid, hst_mid, ht_mid⟩
    rcases preservation hst_mid hC₀ ht_mid hstep.1 hstep.2 with ⟨Δ, hst', ht'⟩
    exact ⟨Δ ++ Γ_mid, hst', ht'⟩

/-- Multi-step type safety and capability upper-bounding for System Capless (`§2.2`,
`main.tex:370-375`): starting from a well-typed term over a capability-only base context `Γ₀`,
every reachable configuration is well-typed under the same static capability bound `C₀`, never
gets stuck, and accesses only capabilities subcaptured by `C₀`. -/
theorem type_safety {Γ₀ : Env Var} {C₀ : CaptureSet Var} {t₀ t : Term Var}
    {σ : Store Var} {E : ExistType Var}
    (hcap : CapOnlyCtx Γ₀) (ht₀ : Typing C₀ Γ₀ t₀ E)
    (hstar : FreshRedStar Γ₀ ([], t₀) (σ, t)) :
    ∃ Γ : Env Var, StoreTyping Γ₀ σ Γ ∧ Typing C₀ Γ t E ∧
      (t.IsAns ∨ ∃ σ' t', Red σ t σ' t' ∧ StoreFresh Γ₀ σ σ') ∧
      (∀ (Ψ : EvalCtx Var) x y, t = Ψ.fill (.app (.fvar x) (.fvar y)) →
        Subcapt Γ {.tvar x} C₀ ∧ Subcapt Γ {.tvar y} C₀) ∧
      (∀ (Ψ : EvalCtx Var) x S, t = Ψ.fill (.tapp (.fvar x) S) → Subcapt Γ {.tvar x} C₀) ∧
      (∀ (Ψ : EvalCtx Var) x D, t = Ψ.fill (.capp (.fvar x) D) → Subcapt Γ {.tvar x} C₀) := by
  rcases preservation_multi (StoreTyping.nil hcap.1) ht₀.wf.2.1 ht₀ hstar with ⟨Γ, hst, ht⟩
  refine ⟨Γ, hst, ht, progress hcap hst ht, ?_, ?_, ?_⟩
  · intro Ψ x y heq; subst heq; exact app_deref_subcapt ht
  · intro Ψ x S heq; subst heq; exact tapp_deref_subcapt ht
  · intro Ψ x D heq; subst heq; exact capp_deref_subcapt ht

/-- Closed-program multi-step type safety (`Γ₀ = []`, using raw `RedStar`). -/
theorem type_safety_closed {C₀ : CaptureSet Var} {t₀ t : Term Var}
    {σ : Store Var} {E : ExistType Var}
    (ht₀ : Typing C₀ [] t₀ E) (hstar : RedStar ([], t₀) (σ, t)) :
    ∃ Γ : Env Var, StoreTyping [] σ Γ ∧ Typing C₀ Γ t E ∧
      (t.IsAns ∨ ∃ σ' t', Red σ t σ' t') := by
  rcases type_safety capOnlyCtx_nil ht₀ (freshRedStar_nil_iff.mpr hstar) with
    ⟨Γ, hst, ht, hprog, _, _, _⟩
  refine ⟨Γ, hst, ht, ?_⟩
  rcases hprog with hans | ⟨σ', t', hred, _⟩
  · exact Or.inl hans
  · exact Or.inr ⟨σ', t', hred⟩

/-- Indexed `n`-step closed-program type safety via `Cslib`'s `Relation.RelatesInSteps`. -/
theorem type_safety_steps {C₀ : CaptureSet Var} {t₀ t : Term Var}
    {σ : Store Var} {E : ExistType Var} {n : ℕ}
    (ht₀ : Typing C₀ [] t₀ E) (hsteps : RedSteps ([], t₀) (σ, t) n) :
    ∃ Γ : Env Var, StoreTyping [] σ Γ ∧ Typing C₀ Γ t E ∧
      (t.IsAns ∨ ∃ σ' t', Red σ t σ' t') :=
  type_safety_closed ht₀ hsteps.reflTransGen

end Papers.arxiv_2601_03768
