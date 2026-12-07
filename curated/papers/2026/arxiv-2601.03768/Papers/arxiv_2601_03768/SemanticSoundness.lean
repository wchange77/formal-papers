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

public import Papers.arxiv_2601_03768.LogicalRelation

/-!
# System Capless: Logical-Relations Semantic Type Soundness (§2.2)

This module formalizes semantic context satisfaction (`SemCtx`), semantic typing (`SemTyping`),
the fundamental theorems for subcapturing, bound subtyping, subtyping, and typing, and the
semantic adequacy theorems for System Capless (`§2.2`, `main.tex:361-400`).

## Main definitions

* `SemCtx`: semantic context satisfaction `SemCtx m ρ Γ`.
* `SemTyping`: semantic typing judgment `SemTyping C Γ t E`.

## Main results

* `fundamental_subcapt`, `fundamental_subbound`, `fundamental_sub`, `fundamental_subShape`,
  `fundamental_subExist`: semantic soundness of subcapturing and subtyping.
* `fundamental_theorem`: syntactic typing implies semantic typing (`main.tex:366-368`).
* `semantic_adequacy`, `semantic_adequacy_closed`: combining `fundamental_theorem`,
  `eval_exists_answer_steps`, and `stepStar_masked` to establish termination, no-stuck safety,
  and capability upper-bounding (`main.tex:369-375`).
-/

public section

namespace Papers.arxiv_2601_03768

open Cslib Cslib.LambdaCalculus.LocallyNameless

universe u

variable {Var : Type u} [DecidableEq Var]

/-! ### Semantic Context Satisfaction and Semantic Typing -/

/-- Semantic context satisfaction `SemCtx m ρ Γ`: every binding in `Γ` is validly interpreted
by `ρ` in memory `m`. -/
inductive SemCtx (m : Memory Var) (ρ : SemEnv Var) : Env Var → Prop
  /-- Empty context is always satisfied. -/
  | nil : SemCtx m ρ []
  /-- Term-variable binding `x : S ∧ C`. -/
  | ty {Γ x S C} :
      SemCtx m ρ Γ →
      x ∉ Context.dom Γ →
      ρ.tmCap x ⊆ ρ.evalCapt C →
      (interpShape S ρ).pred (ρ.tmCap x) m (.var (.fvar (ρ.tm x))) →
      SemCtx m ρ (⟨x, .ty (.mk S C)⟩ :: Γ)
  /-- Type-variable binding `X <: S`. -/
  | sub {Γ X S} :
      SemCtx m ρ Γ →
      X ∉ Context.dom Γ →
      (∀ R m' v, m'.subsumes m → (ρ.ty X).pred R m' v → (interpShape S ρ).pred R m' v) →
      SemCtx m ρ (⟨X, .sub S⟩ :: Γ)
  /-- Capture-variable binding `c <: B`. -/
  | capt {Γ c B} :
      SemCtx m ρ Γ →
      c ∉ Context.dom Γ →
      interpBound ρ B (ρ.capt c) →
      SemCtx m ρ (⟨c, .capt B⟩ :: Γ)

/-- `SemCtx` is monotonic in heap extensions (`Memory.subsumes`). -/
theorem SemCtx.mono_mem {m₁ m₂ : Memory Var} {ρ : SemEnv Var} {Γ : Env Var}
    (hm : m₂.subsumes m₁) (h : SemCtx m₁ ρ Γ) : SemCtx m₂ ρ Γ := by
  induction h with
  | nil => exact .nil
  | ty _ hx hC hS ih => exact .ty ih hx hC ((interpShape _ _).mono_mem hm hS)
  | sub _ hX hS ih =>
    exact .sub ih hX fun R m' v hm' => hS R m' v (Memory.subsumes_trans hm' hm)
  | capt _ hc hB ih => exact .capt ih hc hB

private theorem mem_dom_of_dlookup_env {Γ : Env Var} {x : Var} {b : Binding Var}
    (h : b ∈ Γ.dlookup x) : x ∈ Context.dom Γ := by
  induction Γ with
  | nil => simp [List.dlookup] at h
  | cons p tl ih =>
    rcases p with ⟨k, val⟩
    by_cases hxk : x = k
    · subst hxk; simp
    · have h' : b ∈ tl.dlookup x := by simpa [List.dlookup, Ne.symm hxk] using h
      exact mem_ctxDom_cons.mpr (Or.inr (ih h'))

private theorem wf_fv_subset_dom_capt {Γ : Env Var} {C : CaptureSet Var} (h : C.Wf Γ) :
    C.fvTm ⊆ Context.dom Γ ∧ C.fvCapt ⊆ Context.dom Γ := by
  rw [CaptureSet.wf_iff_lc_fv] at h
  exact ⟨fun x hx => let ⟨_, hm⟩ := h.2.1 x hx; mem_dom_of_dlookup_env hm,
    fun c hc => let ⟨_, hm⟩ := h.2.2 c hc; mem_dom_of_dlookup_env hm⟩

private theorem wf_fv_subset_dom_bound {Γ : Env Var} {B : CaptureBound Var} (h : B.Wf Γ) :
    B.fvTm ⊆ Context.dom Γ ∧ B.fvCapt ⊆ Context.dom Γ := by
  cases B with
  | star => exact ⟨Finset.empty_subset _, Finset.empty_subset _⟩
  | set C => exact wf_fv_subset_dom_capt h

private theorem wf_fv_subset_dom_shape {Γ : Env Var} {S : ShapeType Var} (h : S.Wf Γ) :
    S.fvTm ⊆ Context.dom Γ ∧ S.fvTy ⊆ Context.dom Γ ∧ S.fvCapt ⊆ Context.dom Γ :=
  ⟨fun x hx => let ⟨_, hm⟩ := h.2.1 x hx; mem_dom_of_dlookup_env hm,
    fun X hX => let ⟨_, hm⟩ := h.2.2.1 X hX; mem_dom_of_dlookup_env hm,
    fun c hc => let ⟨_, hm⟩ := h.2.2.2 c hc; mem_dom_of_dlookup_env hm⟩

/-- `SemCtx` depends only on `ρ`'s values on `Context.dom Γ`. -/
theorem SemCtx.agree {m : Memory Var} {ρ₁ ρ₂ : SemEnv Var} {Γ : Env Var}
    (hΓ : EnvWf Γ)
    (hag : SemEnv.AgreeOn ρ₁ ρ₂ (Context.dom Γ) (Context.dom Γ) (Context.dom Γ))
    (h : SemCtx m ρ₁ Γ) : SemCtx m ρ₂ Γ := by
  induction h with
  | nil => exact .nil
  | @ty Γ_tl x S C _ hx hC hS ih =>
    cases hΓ with | ty hΓ_tl hT _ =>
    have hdom_sub : Context.dom Γ_tl ⊆ Context.dom (⟨x, .ty (.mk S C)⟩ :: Γ_tl) :=
      fun _ hz => mem_ctxDom_cons.mpr (Or.inr hz)
    have hx_mem : x ∈ Context.dom (⟨x, .ty (.mk S C)⟩ :: Γ_tl) := by simp
    have htl_ag := hag.mono hdom_sub hdom_sub hdom_sub
    have hS_fv := wf_fv_subset_dom_shape (CaptType.wf_mk_iff.mp hT).1
    have hC_fv := wf_fv_subset_dom_capt (CaptType.wf_mk_iff.mp hT).2
    have hS_eq := interpShape_agree (htl_ag.mono hS_fv.1 hS_fv.2.1 hS_fv.2.2)
    have hC_eq := SemEnv.evalCapt_agree
      (fun z hz => (htl_ag.1 z (hC_fv.1 hz)).2) (fun c hc => htl_ag.2.2 c (hC_fv.2 hc))
    have hx_ag := hag.1 x hx_mem
    exact .ty (ih hΓ_tl htl_ag) hx (by rw [← hx_ag.2, ← hC_eq]; exact hC)
      (by rw [← hx_ag.1, ← hx_ag.2, ← hS_eq]; exact hS)
  | @sub Γ_tl X S _ hX hS ih =>
    cases hΓ with | sub hΓ_tl hSwf _ =>
    have hdom_sub : Context.dom Γ_tl ⊆ Context.dom (⟨X, .sub S⟩ :: Γ_tl) :=
      fun _ hz => mem_ctxDom_cons.mpr (Or.inr hz)
    have hX_mem : X ∈ Context.dom (⟨X, .sub S⟩ :: Γ_tl) := by simp
    have htl_ag := hag.mono hdom_sub hdom_sub hdom_sub
    have hS_fv := wf_fv_subset_dom_shape hSwf
    have hS_eq := interpShape_agree (htl_ag.mono hS_fv.1 hS_fv.2.1 hS_fv.2.2)
    have hX_eq := hag.2.1 X hX_mem
    exact .sub (ih hΓ_tl htl_ag) hX (by rw [← hX_eq, ← hS_eq]; exact hS)
  | @capt Γ_tl c B _ hc hB ih =>
    cases hΓ with | capt hΓ_tl hBwf _ =>
    have hdom_sub : Context.dom Γ_tl ⊆ Context.dom (⟨c, .capt B⟩ :: Γ_tl) :=
      fun _ hz => mem_ctxDom_cons.mpr (Or.inr hz)
    have hc_mem : c ∈ Context.dom (⟨c, .capt B⟩ :: Γ_tl) := by simp
    have htl_ag := hag.mono hdom_sub hdom_sub hdom_sub
    have hB_fv := wf_fv_subset_dom_bound hBwf
    have hB_iff := interpBound_agree (D := ρ₁.capt c)
      (fun z hz => (htl_ag.1 z (hB_fv.1 hz)).2) (fun d hd => htl_ag.2.2 d (hB_fv.2 hd))
    have hc_eq := hag.2.2 c hc_mem
    exact .capt (ih hΓ_tl htl_ag) hc (by rw [← hc_eq]; exact hB_iff.mp hB)

/-- Term-binding lookup from `SemCtx`. -/
theorem SemCtx.lookup_ty {m : Memory Var} {ρ : SemEnv Var} {Γ : Env Var}
    (h : SemCtx m ρ Γ) {x : Var} {S : ShapeType Var} {C : CaptureSet Var}
    (hmem : Binding.ty (.mk S C) ∈ Γ.dlookup x) :
    ρ.tmCap x ⊆ ρ.evalCapt C ∧ (interpShape S ρ).pred (ρ.tmCap x) m (.var (.fvar (ρ.tm x))) := by
  induction h with
  | nil => simp [List.dlookup] at hmem
  | @ty Γ_tl y Sy Cy _ _ hC hS ih =>
    by_cases hxy : x = y
    · subst hxy
      simp only [List.dlookup_cons_eq, Option.mem_def, Option.some.injEq, Binding.ty.injEq,
        CaptType.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      exact ⟨hC, hS⟩
    · exact ih (by simpa [List.dlookup, Ne.symm hxy] using hmem)
  | @sub Γ_tl Y Sy _ _ _ ih =>
    by_cases hxY : x = Y
    · subst hxY; simp [List.dlookup] at hmem
    · exact ih (by simpa [List.dlookup, Ne.symm hxY] using hmem)
  | @capt Γ_tl c B _ _ _ ih =>
    by_cases hxc : x = c
    · subst hxc; simp [List.dlookup] at hmem
    · exact ih (by simpa [List.dlookup, Ne.symm hxc] using hmem)

/-- Type-binding lookup from `SemCtx`. -/
theorem SemCtx.lookup_sub {m : Memory Var} {ρ : SemEnv Var} {Γ : Env Var}
    (h : SemCtx m ρ Γ) {X : Var} {S : ShapeType Var}
    (hmem : Binding.sub S ∈ Γ.dlookup X) :
    ∀ R m' v, m'.subsumes m → (ρ.ty X).pred R m' v → (interpShape S ρ).pred R m' v := by
  induction h with
  | nil => simp [List.dlookup] at hmem
  | @ty Γ_tl y Sy Cy _ _ _ _ ih =>
    by_cases hXy : X = y
    · subst hXy; simp [List.dlookup] at hmem
    · exact ih (by simpa [List.dlookup, Ne.symm hXy] using hmem)
  | @sub Γ_tl Y Sy _ _ hS ih =>
    by_cases hXY : X = Y
    · subst hXY
      simp only [List.dlookup_cons_eq, Option.mem_def, Option.some.injEq,
        Binding.sub.injEq] at hmem
      subst hmem; exact hS
    · exact ih (by simpa [List.dlookup, Ne.symm hXY] using hmem)
  | @capt Γ_tl c B _ _ _ ih =>
    by_cases hXc : X = c
    · subst hXc; simp [List.dlookup] at hmem
    · exact ih (by simpa [List.dlookup, Ne.symm hXc] using hmem)

/-- Capture-binding lookup from `SemCtx`. -/
theorem SemCtx.lookup_capt {m : Memory Var} {ρ : SemEnv Var} {Γ : Env Var}
    (h : SemCtx m ρ Γ) {c : Var} {C : CaptureSet Var}
    (hmem : Binding.capt (.set C) ∈ Γ.dlookup c) :
    ρ.capt c ⊆ ρ.evalCapt C := by
  induction h with
  | nil => simp [List.dlookup] at hmem
  | @ty Γ_tl y Sy Cy _ _ _ _ ih =>
    by_cases hcy : c = y
    · subst hcy; simp [List.dlookup] at hmem
    · exact ih (by simpa [List.dlookup, Ne.symm hcy] using hmem)
  | @sub Γ_tl Y Sy _ _ _ ih =>
    by_cases hcY : c = Y
    · subst hcY; simp [List.dlookup] at hmem
    · exact ih (by simpa [List.dlookup, Ne.symm hcY] using hmem)
  | @capt Γ_tl d B _ _ hB ih =>
    by_cases hcd : c = d
    · subst hcd
      simp only [List.dlookup_cons_eq, Option.mem_def, Option.some.injEq,
        Binding.capt.injEq] at hmem
      subst hmem; exact hB
    · exact ih (by simpa [List.dlookup, Ne.symm hcd] using hmem)

private theorem semCtx_extend_tm {m : Memory Var} {ρ : SemEnv Var} {Γ : Env Var}
    {x y : Var} {R_y : CaptureSet Var} {S : ShapeType Var} {C : CaptureSet Var}
    (hΓ : EnvWf Γ) (hctx : SemCtx m ρ Γ) (hx : x ∉ Context.dom Γ)
    (hT : (CaptType.mk S C).Wf Γ) (hRy : R_y ⊆ ρ.evalCapt C)
    (hS : (interpShape S ρ).pred R_y m (.var (.fvar y))) :
    SemCtx m (ρ.setTm x y R_y) (⟨x, .ty (.mk S C)⟩ :: Γ) := by
  have hag : SemEnv.AgreeOn ρ (ρ.setTm x y R_y)
      (Context.dom Γ) (Context.dom Γ) (Context.dom Γ) := by
    refine ⟨fun z hz => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    have hzx : z ≠ x := fun heq => hx (heq ▸ hz)
    simp [Function.update, hzx]
  have hS_fv := wf_fv_subset_dom_shape (CaptType.wf_mk_iff.mp hT).1
  have hC_fv := wf_fv_subset_dom_capt (CaptType.wf_mk_iff.mp hT).2
  have hS_eq := interpShape_agree (hag.mono hS_fv.1 hS_fv.2.1 hS_fv.2.2)
  have hC_eq := SemEnv.evalCapt_agree
    (fun z hz => (hag.1 z (hC_fv.1 hz)).2) (fun c hc => hag.2.2 c (hC_fv.2 hc))
  exact .ty (hctx.agree hΓ hag) hx
    (by rw [← hC_eq]; simp [Function.update, hRy])
    (by rw [← hS_eq]; simp [Function.update, hS])

private theorem semCtx_extend_ty {m : Memory Var} {ρ : SemEnv Var} {Γ : Env Var}
    {X : Var} {D : ShapeDenot Var} {S S_syn : ShapeType Var} (hS_syn : S_syn.LC)
    (hΓ : EnvWf Γ) (hctx : SemCtx m ρ Γ) (hX : X ∉ Context.dom Γ) (hSwf : S.Wf Γ)
    (hD : ∀ R' m' v', m'.subsumes m → D.pred R' m' v' → (interpShape S ρ).pred R' m' v') :
    SemCtx m (ρ.setTy X D S_syn hS_syn) (⟨X, .sub S⟩ :: Γ) := by
  have hag : SemEnv.AgreeOn ρ (ρ.setTy X D S_syn hS_syn)
      (Context.dom Γ) (Context.dom Γ) (Context.dom Γ) := by
    refine ⟨fun _ _ => ⟨rfl, rfl⟩, fun Z hZ => ?_, fun _ _ => rfl⟩
    have hZX : Z ≠ X := fun heq => hX (heq ▸ hZ)
    simp [Function.update, hZX]
  have hS_fv := wf_fv_subset_dom_shape hSwf
  have hS_eq := interpShape_agree (hag.mono hS_fv.1 hS_fv.2.1 hS_fv.2.2)
  exact .sub (hctx.agree hΓ hag) hX (by rw [← hS_eq]; simpa using hD)

private theorem semCtx_extend_capt {m : Memory Var} {ρ : SemEnv Var} {Γ : Env Var}
    {c : Var} {B : CaptureBound Var} {D_sem D_syn : CaptureSet Var} (hD_syn : D_syn.LC)
    (hΓ : EnvWf Γ) (hctx : SemCtx m ρ Γ) (hc : c ∉ Context.dom Γ) (hBwf : B.Wf Γ)
    (hB : interpBound ρ B D_sem) :
    SemCtx m (ρ.setCapt c D_sem D_syn hD_syn) (⟨c, .capt B⟩ :: Γ) := by
  have hag : SemEnv.AgreeOn ρ (ρ.setCapt c D_sem D_syn hD_syn)
      (Context.dom Γ) (Context.dom Γ) (Context.dom Γ) := by
    refine ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun d hd => ?_⟩
    have hdc : d ≠ c := fun heq => hc (heq ▸ hd)
    simp [Function.update, hdc]
  have hB_fv := wf_fv_subset_dom_bound hBwf
  have hB_iff := interpBound_agree (D := D_sem)
    (fun z hz => (hag.1 z (hB_fv.1 hz)).2) (fun d hd => hag.2.2 d (hB_fv.2 hd))
  exact .capt (hctx.agree hΓ hag) hc (by
    have hcap : (ρ.setCapt c D_sem D_syn hD_syn).capt c = D_sem := by
      simp [Function.update]
    rw [hcap]
    exact hB_iff.mp hB)

/-- Semantic typing judgment `SemTyping C Γ t E`: under every memory `m` and semantic
environment `ρ` satisfying `Γ`, the closed term `ρ.msubstTerm t` evaluates under capability
budget `ρ.evalCapt C` to an answer satisfying `interpExist ρ E`. -/
@[expose] def SemTyping (C : CaptureSet Var) (Γ : Env Var) (t : Term Var)
    (E : ExistType Var) : Prop :=
  ∀ m ρ, SemCtx m ρ Γ → Eval (ρ.evalCapt C) m (ρ.msubstTerm t) (interpExist ρ E)

/-! ### Fundamental Theorems (Subcapturing, Subtyping, and Typing) -/

/-- Fundamental theorem for subcapturing: syntactic subcapturing implies ground capability
set inclusion under every valid semantic environment. -/
theorem fundamental_subcapt {Γ : Env Var} {C₁ C₂ : CaptureSet Var}
    (h : Subcapt Γ C₁ C₂) {m : Memory Var} {ρ : SemEnv Var} (hctx : SemCtx m ρ Γ) :
    ρ.evalCapt C₁ ⊆ ρ.evalCapt C₂ := by
  induction h with
  | trans _ _ ih₁ ih₂ => exact Finset.Subset.trans ih₁ ih₂
  | var _ hmem =>
    rw [SemEnv.evalCapt_singleton_tvar]
    exact (hctx.lookup_ty hmem).1
  | bound _ hmem =>
    rw [SemEnv.evalCapt_singleton_cvar]
    exact hctx.lookup_capt hmem
  | elem _ hsub _ => exact ρ.evalCapt_mono hsub
  | set _ _ ih₁ ih₂ =>
    rw [SemEnv.evalCapt_union]
    exact Finset.union_subset ih₁ ih₂

/-- Fundamental theorem for capture-bound subtyping. -/
theorem fundamental_subbound {Γ : Env Var} {B₁ B₂ : CaptureBound Var}
    (h : SubBound Γ B₁ B₂) {m : Memory Var} {ρ : SemEnv Var} (hctx : SemCtx m ρ Γ)
    {D : CaptureSet Var} (hD : interpBound ρ B₁ D) : interpBound ρ B₂ D := by
  cases h with
  | star _ _ => trivial
  | set hsc => exact Finset.Subset.trans hD (fundamental_subcapt hsc hctx)

section FundamentalWithFresh

variable [HasFresh Var]

/-- Fundamental theorem for unified subtyping `Sub`: syntactic subtyping implies semantic
denotation inclusion across all subsuming memories. -/
theorem fundamental_sub {Γ : Env Var} {a b : Sum (ShapeType Var) (ExistType Var)}
    (h : Sub Γ a b) :
    ∀ {m : Memory Var} {ρ : SemEnv Var}, SemCtx m ρ Γ →
      match a, b with
      | .inl S₁, .inl S₂ =>
          ∀ R m' v, m'.subsumes m → (interpShape S₁ ρ).pred R m' v →
            (interpShape S₂ ρ).pred R m' v
      | .inr E₁, .inr E₂ =>
          ∀ e m', m'.subsumes m → interpExist ρ E₁ e m' → interpExist ρ E₂ e m'
      | _, _ => True := by
  induction h with
  | top _ _ =>
    intro m ρ _ R m' v _ hS
    rw [interpShape_top]; exact (interpShape _ ρ).is_lc_ans hS
  | refl _ _ => intro _ _ _ _ _ _ _ hS; exact hS
  | trans _ _ ih₁ ih₂ =>
    intro m ρ hctx R m' v hm hS
    exact ih₂ hctx R m' v hm (ih₁ hctx R m' v hm hS)
  | tvar _ hmem =>
    intro m ρ hctx R m' v hm hS
    rw [interpShape_fvar] at hS
    exact hctx.lookup_sub hmem R m' v hm hS
  | @func Γ T₁ T₂ E₁ E₂ L hS_dom hC_dom _ ihS ihE =>
    intro m ρ hctx R m' v hm hfun
    have hΓ := hC_dom.wf.1
    have hT₂wf : T₂.Wf Γ := by
      cases T₂; exact CaptType.wf_mk_iff.mpr ⟨(SubShape.wf hS_dom).2.1, hC_dom.wf.2.1⟩
    rw [interpShape_allTerm_pred] at hfun ⊢
    rcases hfun with ⟨hans, hlc, hbody⟩
    refine ⟨hans, hlc, ?_⟩
    have hCsub : ρ.evalCapt T₂.capt ⊆ ρ.evalCapt T₁.capt := fundamental_subcapt hC_dom hctx
    have hstep : ∀ {m'' y R_y C_run} {e_body : Term Var}, m''.subsumes m' →
        R_y ⊆ ρ.evalCapt T₂.capt → (interpShape T₂.shape ρ).pred R_y m'' (.var (.fvar y)) →
        (∃ L₁ : Finset Var, ∀ x ∉ L₁,
          Eval C_run m'' e_body (interpExist (ρ.setTm x y R_y) (E₁.openTmVar 0 x))) →
        ∃ L' : Finset Var, ∀ x ∉ L',
          Eval C_run m'' e_body (interpExist (ρ.setTm x y R_y) (E₂.openTmVar 0 x)) := by
      intro m'' y R_y C_run e_body hm'' hRy hdom' ⟨L₁, hL₁⟩
      refine ⟨L ∪ L₁ ∪ Context.dom Γ, fun x hx => ?_⟩
      simp only [Finset.mem_union, not_or] at hx
      cases T₂ with | mk ST₂ CT₂ =>
      have hctx_x := semCtx_extend_tm hΓ (hctx.mono_mem (Memory.subsumes_trans hm'' hm))
        hx.2 hT₂wf hRy hdom'
      exact (hL₁ x hx.1.2).mono_post fun a m''' hm''' => ihE x hx.1.1 hctx_x a m''' hm'''
    rcases hbody with ⟨l, rfl, hf⟩ | ⟨T', t', rfl, hf⟩
    · refine Or.inl ⟨l, rfl, fun m'' y R_y C_run hm'' hRy hdom' hC => hstep hm'' hRy hdom' ?_⟩
      exact hf m'' y R_y C_run hm'' (Finset.Subset.trans hRy hCsub)
        (ihS hctx R_y m'' _ (Memory.subsumes_trans hm'' hm) hdom') hC
    · refine Or.inr ⟨T', t', rfl, fun m'' y R_y C_run hm'' hRy hdom' hC => hstep hm'' hRy hdom' ?_⟩
      exact hf m'' y R_y C_run hm'' (Finset.Subset.trans hRy hCsub)
        (ihS hctx R_y m'' _ (Memory.subsumes_trans hm'' hm) hdom') hC
  | @tfun Γ S₁ S₂ E₁ E₂ L hS_bnd _ ihS ihE =>
    intro m ρ hctx R m' v hm hfun
    have hΓ := (SubShape.wf hS_bnd).1
    have hS₂wf := (SubShape.wf hS_bnd).2.1
    rw [interpShape_allType_pred] at hfun ⊢
    rcases hfun with ⟨hans, hlc, hbody⟩
    refine ⟨hans, hlc, ?_⟩
    have hstep : ∀ {m'' D S_syn} (hS_syn : S_syn.LC) {C_run} {e_body : Term Var}, m''.subsumes m' →
        (∀ R' m''' v', m'''.subsumes m'' → D.pred R' m''' v' →
          (interpShape S₂ ρ).pred R' m''' v') →
        (∃ L₁ : Finset Var, ∀ X ∉ L₁,
          Eval C_run m'' e_body (interpExist (ρ.setTy X D S_syn hS_syn) (E₁.openTyVar 0 X))) →
        ∃ L' : Finset Var, ∀ X ∉ L',
          Eval C_run m'' e_body (interpExist (ρ.setTy X D S_syn hS_syn) (E₂.openTyVar 0 X)) := by
      intro m'' D S_syn hS_syn C_run e_body hm'' hD ⟨L₁, hL₁⟩
      refine ⟨L ∪ L₁ ∪ Context.dom Γ, fun X hX => ?_⟩
      simp only [Finset.mem_union, not_or] at hX
      have hctx_X := semCtx_extend_ty hS_syn hΓ (hctx.mono_mem (Memory.subsumes_trans hm'' hm))
        hX.2 hS₂wf hD
      exact (hL₁ X hX.1.2).mono_post fun a m''' hm''' => ihE X hX.1.1 hctx_X a m''' hm'''
    rcases hbody with ⟨l, rfl, hf⟩ | ⟨S', t', rfl, hf⟩
    · refine Or.inl ⟨l, rfl, fun m'' D S_syn hS_syn C_run hm'' hD hC =>
        hstep hS_syn hm'' hD ?_⟩
      exact hf m'' D S_syn hS_syn C_run hm''
        (fun R' m''' v' hm''' hd => ihS hctx R' m''' v'
          (Memory.subsumes_trans hm''' (Memory.subsumes_trans hm'' hm))
          (hD R' m''' v' hm''' hd)) hC
    · refine Or.inr ⟨S', t', rfl, fun m'' D S_syn hS_syn C_run hm'' hD hC =>
        hstep hS_syn hm'' hD ?_⟩
      exact hf m'' D S_syn hS_syn C_run hm''
        (fun R' m''' v' hm''' hd => ihS hctx R' m''' v'
          (Memory.subsumes_trans hm''' (Memory.subsumes_trans hm'' hm))
          (hD R' m''' v' hm''' hd)) hC
  | @cfun Γ B₁ B₂ E₁ E₂ L hB_bnd _ ihE =>
    intro m ρ hctx R m' v hm hfun
    have hΓ := hB_bnd.wf.1
    have hB₂wf := hB_bnd.wf.2.1
    rw [interpShape_allCapt_pred] at hfun ⊢
    rcases hfun with ⟨hans, hlc, hbody⟩
    refine ⟨hans, hlc, ?_⟩
    have hstep : ∀ {m'' D_sem D_syn} (hD_syn : D_syn.LC) {C_run} {e_body : Term Var},
        m''.subsumes m' → interpBound ρ B₂ D_sem →
        (∃ L₁ : Finset Var, ∀ c ∉ L₁,
          Eval C_run m'' e_body
            (interpExist (ρ.setCapt c D_sem D_syn hD_syn) (E₁.openCaptVar 0 c))) →
        ∃ L' : Finset Var, ∀ c ∉ L',
          Eval C_run m'' e_body
            (interpExist (ρ.setCapt c D_sem D_syn hD_syn) (E₂.openCaptVar 0 c)) := by
      intro m'' D_sem D_syn hD_syn C_run e_body hm'' hB₂ ⟨L₁, hL₁⟩
      refine ⟨L ∪ L₁ ∪ Context.dom Γ, fun c hc => ?_⟩
      simp only [Finset.mem_union, not_or] at hc
      have hctx_c := semCtx_extend_capt hD_syn hΓ (hctx.mono_mem (Memory.subsumes_trans hm'' hm))
        hc.2 hB₂wf hB₂
      exact (hL₁ c hc.1.2).mono_post fun a m''' hm''' => ihE c hc.1.1 hctx_c a m''' hm'''
    rcases hbody with ⟨l, rfl, hf⟩ | ⟨B', t', rfl, hf⟩
    · refine Or.inl ⟨l, rfl, fun m'' D_sem D_syn hD_syn C_run hm'' hB₂ hC =>
        hstep hD_syn hm'' hB₂ ?_⟩
      exact hf m'' D_sem D_syn hD_syn C_run hm'' (fundamental_subbound hB_bnd hctx hB₂) hC
    · refine Or.inr ⟨B', t', rfl, fun m'' D_sem D_syn hD_syn C_run hm'' hB₂ hC =>
        hstep hD_syn hm'' hB₂ ?_⟩
      exact hf m'' D_sem D_syn hD_syn C_run hm'' (fundamental_subbound hB_bnd hctx hB₂) hC
  | capt _ hC ihS =>
    intro m ρ hctx e m' hm ⟨R, hR, hS⟩
    exact ⟨R, Finset.Subset.trans hR (fundamental_subcapt hC hctx), ihS hctx R m' e hm hS⟩
  | @exist Γ T₁ T₂ L hΓ _ ihT =>
    intro m ρ hctx e m' hm ⟨Cₚ, y, D_sem, hCₚ, heq, L₁, hL₁⟩
    subst heq
    refine ⟨Cₚ, y, D_sem, hCₚ, rfl, L ∪ L₁ ∪ Context.dom Γ, fun c hc => ?_⟩
    simp only [Finset.mem_union, not_or] at hc
    have hctx_c := semCtx_extend_capt (B := .star) (D_sem := D_sem) hCₚ hΓ
      (hctx.mono_mem hm) hc.2 trivial trivial
    exact ihT c hc.1.1 hctx_c (.var (.fvar y)) m' (Memory.subsumes_refl _) (hL₁ c hc.1.2)

/-- Fundamental theorem for `SubShape`. -/
theorem fundamental_subShape {Γ : Env Var} {S₁ S₂ : ShapeType Var} (h : SubShape Γ S₁ S₂)
    {m : Memory Var} {ρ : SemEnv Var} (hctx : SemCtx m ρ Γ)
    {R : CaptureSet Var} {m' : Memory Var} {v : Term Var}
    (hm : m'.subsumes m) (hS : (interpShape S₁ ρ).pred R m' v) :
    (interpShape S₂ ρ).pred R m' v :=
  fundamental_sub h hctx R m' v hm hS

/-- Fundamental theorem for `SubExist`. -/
theorem fundamental_subExist {Γ : Env Var} {E₁ E₂ : ExistType Var} (h : SubExist Γ E₁ E₂)
    {m : Memory Var} {ρ : SemEnv Var} (hctx : SemCtx m ρ Γ)
    {e : Term Var} {m' : Memory Var} (hm : m'.subsumes m) (hE : interpExist ρ E₁ e m') :
    interpExist ρ E₂ e m' :=
  fundamental_sub h hctx e m' hm hE

/-- The Fundamental Theorem of Logical Relations for System Capless (`§2.2`, `main.tex:366-368`):
every syntactically well-typed term `C; Γ ⊢ t : E` is semantically well-typed
(`SemTyping C Γ t E`). -/
theorem fundamental_theorem {C : CaptureSet Var} {Γ : Env Var} {t : Term Var}
    {E : ExistType Var} (h : Typing C Γ t E) : SemTyping C Γ t E := by
  induction h with
  | @var Γ x S Cₓ _ hmem =>
    intro m ρ hctx
    refine .eval_var ?_
    refine ⟨ρ.tmCap x, by simp [SemEnv.evalCapt_singleton_tvar], (hctx.lookup_ty hmem).2⟩
  | @pack Cₚ C' Γ x T hCₚ hEx hx _ =>
    intro m ρ hctx
    rcases hx.var_inv with ⟨Sₓ, Cₓ, hx_mem, _, hx_sub⟩
    have hCₚ_lc : (ρ.msubstCapt Cₚ).LC :=
      CaptureSet.msubst_lcAt (CaptureSet.wf_lc hCₚ) ρ.captSyn_lc
    have hT_open : interpCapt ρ (T.openCapt 0 Cₚ) (.var (.fvar (ρ.tm x))) m := by
      have h0 : interpExist ρ (.ty (.mk Sₓ {.tvar x})) (.var (.fvar (ρ.tm x))) m :=
        ⟨ρ.tmCap x, by simp [SemEnv.evalCapt_singleton_tvar], (hctx.lookup_ty hx_mem).2⟩
      exact fundamental_subExist hx_sub hctx (Memory.subsumes_refl _) h0
    refine .eval_val (.pack _ _) ?_
    refine ⟨ρ.msubstCapt Cₚ, ρ.tm x, ρ.evalCapt Cₚ, hCₚ_lc, rfl, T.fvCapt, fun c hc => ?_⟩
    have hsub := interpCapt_substCapt (T.openCaptVar 0 c) ρ c Cₚ (CaptureSet.wf_lc hCₚ)
    rw [CaptType.substCapt_openCaptVar_intro hc] at hsub
    have hag : SemEnv.AgreeOn (ρ.setCapt c (ρ.evalCapt Cₚ) (ρ.msubstCapt Cₚ) hCₚ_lc)
        (ρ.setCapt c (ρ.evalCapt Cₚ) Cₚ (CaptureSet.wf_lc hCₚ))
        (T.openCaptVar 0 c).fvTm (T.openCaptVar 0 c).fvTy (T.openCaptVar 0 c).fvCapt :=
      ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩
    rw [interpCapt_agree hag, ← hsub]
    exact hT_open
  | sub _ hsub hC ih =>
    intro m ρ hctx
    exact ((ih m ρ hctx).mono_cap (fundamental_subcapt hC hctx)).mono_post
      fun a m' hm' => fundamental_subExist hsub hctx hm'
  | @abs C Γ T t E L hT hC hbody ih =>
    have hwf := (Typing.abs L hT hC hbody).wf
    intro m ρ hctx
    have hlc : (ρ.msubstTerm (.abs T t)).LC :=
      Term.msubst_lcAt hwf.2.2.1 ρ.tySyn_lc ρ.captSyn_lc
    refine .eval_val (.abs _ _) ⟨ρ.evalCapt C, Finset.Subset.rfl, ?_⟩
    change (interpShape (.allTerm T E) ρ).pred _ _ _
    rw [interpShape_allTerm_pred]
    refine ⟨.val (.abs _ _), hlc,
      Or.inr ⟨_, _, rfl, fun m' y R_y C_run hm' hRy hdom hCrun => ?_⟩⟩
    refine ⟨L ∪ Context.dom Γ ∪ t.fvTm ∪ C.fvTm, fun x hx => ?_⟩
    simp only [Finset.mem_union, not_or] at hx
    cases T with | mk ST CT =>
    have hctx_x := semCtx_extend_tm hwf.1 (hctx.mono_mem hm') hx.1.1.2 hT hRy hdom
    have hev := ih x hx.1.1.1 m' (ρ.setTm x y R_y) hctx_x
    have hC_eq : (ρ.setTm x y R_y).evalCapt (insert (.tvar x) C) = R_y ∪ ρ.evalCapt C := by
      rw [SemEnv.evalCapt_insert_tvar]
      simp only [SemEnv.setTm_tmCap, Function.update_self]
      congr 1
      apply SemEnv.evalCapt_agree
      · intro z hz
        have hzx : z ≠ x := fun heq => hx.2 (heq ▸ hz)
        simp [Function.update, hzx]
      · intro _ _; rfl
    have ht_eq : (ρ.setTm x y R_y).msubstTerm (t.openTmVar 0 x) =
        (ρ.msubstTerm t).openTmVar 0 y :=
      Term.msubst_openTmVar_intro hx.1.2 ρ.tySyn_lc ρ.captSyn_lc
    rw [hC_eq, ht_eq] at hev
    exact hev.mono_cap (by rw [Finset.union_comm]; exact hCrun)
  | @app C C' Γ x y T E hx hy _ _ =>
    intro m ρ hctx
    rcases hx.var_inv with ⟨Sₓ, Cₓ, hx_mem, hx_use, hx_sub⟩
    rcases hy.var_inv with ⟨Sᵧ, Cᵧ, hy_mem, hy_use, hy_sub⟩
    have hx_cap : ρ.tmCap x ⊆ ρ.evalCapt C' := by
      simpa [SemEnv.evalCapt_singleton_tvar] using fundamental_subcapt hx_use hctx
    have hy_cap : ρ.tmCap y ⊆ ρ.evalCapt C' := by
      simpa [SemEnv.evalCapt_singleton_tvar] using fundamental_subcapt hy_use hctx
    have hx_fun : (interpShape (.allTerm T E) ρ).pred (ρ.tmCap x) m (.var (.fvar (ρ.tm x))) :=
      fundamental_subShape (SubExist.ty_inv hx_sub).1 hctx (Memory.subsumes_refl _)
        (hctx.lookup_ty hx_mem).2
    have hy_dom : (interpShape T.shape ρ).pred (ρ.tmCap y) m (.var (.fvar (ρ.tm y))) :=
      fundamental_subShape (SubExist.ty_inv hy_sub).1 hctx (Memory.subsumes_refl _)
        (hctx.lookup_ty hy_mem).2
    have hy_Tcap : ρ.tmCap y ⊆ ρ.evalCapt T.capt := by
      simpa [SemEnv.evalCapt_singleton_tvar] using
        fundamental_subcapt (SubExist.ty_inv hy_sub).2 hctx
    rw [interpShape_allTerm_pred] at hx_fun
    rcases hx_fun.2.2 with ⟨l, hl, hf⟩ | ⟨_, _, hbad, _⟩
    · cases hl
      rcases hf m (ρ.tm y) (ρ.tmCap y) (ρ.evalCapt C') (Memory.subsumes_refl _) hy_Tcap hy_dom
        (Finset.union_subset hx_cap hy_cap) with ⟨L, hL⟩
      obtain ⟨z, hz⟩ := HasFresh.fresh_exists (L ∪ E.fvTm)
      simp only [Finset.mem_union, not_or] at hz
      have hev := hL z hz.1
      have hpost := interpExist_substTmVar (E.openTmVar 0 z) ρ z y
      rw [ExistType.substTmVar_openTmVar_intro hz.2] at hpost
      rw [← hpost] at hev
      exact hev
    · cases hbad
  | @tabs C Γ S t E L hS hC hbody ih =>
    have hwf := (Typing.tabs L hS hC hbody).wf
    intro m ρ hctx
    have hlc : (ρ.msubstTerm (.tabs S t)).LC :=
      Term.msubst_lcAt hwf.2.2.1 ρ.tySyn_lc ρ.captSyn_lc
    refine .eval_val (.tabs _ _) ⟨ρ.evalCapt C, Finset.Subset.rfl, ?_⟩
    change (interpShape (.allType S E) ρ).pred _ _ _
    rw [interpShape_allType_pred]
    refine ⟨.val (.tabs _ _), hlc,
      Or.inr ⟨_, _, rfl, fun m' D S_syn hS_syn C_run hm' hD hCrun => ?_⟩⟩
    refine ⟨L ∪ Context.dom Γ ∪ t.fvTy, fun X hX => ?_⟩
    simp only [Finset.mem_union, not_or] at hX
    have hctx_X := semCtx_extend_ty hS_syn hwf.1 (hctx.mono_mem hm') hX.1.2 hS hD
    have hev := ih X hX.1.1 m' (ρ.setTy X D S_syn hS_syn) hctx_X
    have ht_eq : (ρ.setTy X D S_syn hS_syn).msubstTerm (t.openTyVar 0 X) =
        (ρ.msubstTerm t).openTy 0 S_syn :=
      Term.msubst_openTyVar_intro hX.2 ρ.tySyn_lc
    rw [ht_eq] at hev
    exact hev.mono_cap hCrun
  | @tapp C C' Γ x S E hx _ =>
    have hwf := (Typing.tapp hx).wf
    intro m ρ hctx
    rcases hx.var_inv with ⟨Sₓ, Cₓ, hx_mem, hx_use, hx_sub⟩
    have hx_cap : ρ.tmCap x ⊆ ρ.evalCapt C' := by
      simpa [SemEnv.evalCapt_singleton_tvar] using fundamental_subcapt hx_use hctx
    have hx_fun : (interpShape (.allType S E) ρ).pred (ρ.tmCap x) m (.var (.fvar (ρ.tm x))) :=
      fundamental_subShape (SubExist.ty_inv hx_sub).1 hctx (Memory.subsumes_refl _)
        (hctx.lookup_ty hx_mem).2
    have hS_lc : S.LC := hwf.2.2.1.2
    have hS_syn_lc : (ρ.msubstShape S).LC :=
      ShapeType.msubst_lcAt hS_lc ρ.tySyn_lc ρ.captSyn_lc
    rw [interpShape_allType_pred] at hx_fun
    rcases hx_fun.2.2 with ⟨l, hl, hf⟩ | ⟨_, _, hbad, _⟩
    · cases hl
      rcases hf m (interpShape S ρ) (ρ.msubstShape S) hS_syn_lc (ρ.evalCapt C')
        (Memory.subsumes_refl _) (fun _ _ _ _ hd => hd) hx_cap with ⟨L, hL⟩
      obtain ⟨X, hX⟩ := HasFresh.fresh_exists (L ∪ E.fvTy)
      simp only [Finset.mem_union, not_or] at hX
      have hev := hL X hX.1
      have hpost := interpExist_substTy (E.openTyVar 0 X) ρ X S hS_lc
      rw [ExistType.substTy_openTyVar_intro hX.2] at hpost
      have hag : SemEnv.AgreeOn (ρ.setTy X (interpShape S ρ) (ρ.msubstShape S) hS_syn_lc)
          (ρ.setTy X (interpShape S ρ) S hS_lc)
          (E.openTyVar 0 X).fvTm (E.openTyVar 0 X).fvTy (E.openTyVar 0 X).fvCapt :=
        ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩
      rw [interpExist_agree hag, ← hpost] at hev
      exact hev
    · cases hbad
  | @cabs C Γ B t E L hB hC hbody ih =>
    have hwf := (Typing.cabs L hB hC hbody).wf
    intro m ρ hctx
    have hlc : (ρ.msubstTerm (.cabs B t)).LC :=
      Term.msubst_lcAt hwf.2.2.1 ρ.tySyn_lc ρ.captSyn_lc
    refine .eval_val (.cabs _ _) ⟨ρ.evalCapt C, Finset.Subset.rfl, ?_⟩
    change (interpShape (.allCapt B E) ρ).pred _ _ _
    rw [interpShape_allCapt_pred]
    refine ⟨.val (.cabs _ _), hlc,
      Or.inr ⟨_, _, rfl, fun m' D_sem D_syn hD_syn C_run hm' hB' hCrun => ?_⟩⟩
    refine ⟨L ∪ Context.dom Γ ∪ t.fvCapt ∪ C.fvCapt, fun c hc => ?_⟩
    simp only [Finset.mem_union, not_or] at hc
    have hctx_c := semCtx_extend_capt hD_syn hwf.1 (hctx.mono_mem hm') hc.1.1.2 hB hB'
    have hev := ih c hc.1.1.1 m' (ρ.setCapt c D_sem D_syn hD_syn) hctx_c
    have hC_eq : (ρ.setCapt c D_sem D_syn hD_syn).evalCapt C = ρ.evalCapt C := by
      apply SemEnv.evalCapt_agree
      · intro _ _; rfl
      · intro d hd
        have hdc : d ≠ c := fun heq => hc.2 (heq ▸ hd)
        simp [Function.update, hdc]
    have ht_eq : (ρ.setCapt c D_sem D_syn hD_syn).msubstTerm (t.openCaptVar 0 c) =
        (ρ.msubstTerm t).openCapt 0 D_syn :=
      Term.msubst_openCaptVar_intro hc.1.2 ρ.tySyn_lc ρ.captSyn_lc
    rw [hC_eq, ht_eq] at hev
    exact hev.mono_cap hCrun
  | @capp C C' Γ x D E hx _ =>
    have hwf := (Typing.capp hx).wf
    intro m ρ hctx
    rcases hx.var_inv with ⟨Sₓ, Cₓ, hx_mem, hx_use, hx_sub⟩
    have hx_cap : ρ.tmCap x ⊆ ρ.evalCapt C' := by
      simpa [SemEnv.evalCapt_singleton_tvar] using fundamental_subcapt hx_use hctx
    have hx_fun :
        (interpShape (.allCapt (.set D) E) ρ).pred (ρ.tmCap x) m (.var (.fvar (ρ.tm x))) :=
      fundamental_subShape (SubExist.ty_inv hx_sub).1 hctx (Memory.subsumes_refl _)
        (hctx.lookup_ty hx_mem).2
    have hD_lc : D.LC := hwf.2.2.1.2
    have hD_syn_lc : (ρ.msubstCapt D).LC := CaptureSet.msubst_lcAt hD_lc ρ.captSyn_lc
    rw [interpShape_allCapt_pred] at hx_fun
    rcases hx_fun.2.2 with ⟨l, hl, hf⟩ | ⟨_, _, hbad, _⟩
    · cases hl
      rcases hf m (ρ.evalCapt D) (ρ.msubstCapt D) hD_syn_lc (ρ.evalCapt C')
        (Memory.subsumes_refl _) Finset.Subset.rfl hx_cap with ⟨L, hL⟩
      obtain ⟨c, hc⟩ := HasFresh.fresh_exists (L ∪ E.fvCapt)
      simp only [Finset.mem_union, not_or] at hc
      have hev := hL c hc.1
      have hpost := interpExist_substCapt (E.openCaptVar 0 c) ρ c D hD_lc
      rw [ExistType.substCapt_openCaptVar_intro hc.2] at hpost
      have hag : SemEnv.AgreeOn (ρ.setCapt c (ρ.evalCapt D) (ρ.msubstCapt D) hD_syn_lc)
          (ρ.setCapt c (ρ.evalCapt D) D hD_lc)
          (E.openCaptVar 0 c).fvTm (E.openCaptVar 0 c).fvTy (E.openCaptVar 0 c).fvCapt :=
        ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩
      rw [interpExist_agree hag, ← hpost] at hev
      exact hev
    · cases hbad
  | @letin C Γ t u T E L ht _ hE ih₁ ih₂ =>
    have htw := ht.wf
    intro m ρ hctx
    refine .eval_letin (ih₁ m ρ hctx)
      (fun m' a _ _ ⟨R, _, hS⟩ => ((interpShape _ _).is_lc_ans hS).2)
      (fun m' v hm' hv ⟨R_v, hRv, hSv⟩ l hl => ?_)
      (fun m' y hm' ⟨R_y, hRy, hSy⟩ => ?_)
    · obtain ⟨x, hx⟩ := HasFresh.fresh_exists (L ∪ Context.dom Γ ∪ u.fvTm ∪ C.fvTm ∪ E.fvTm)
      simp only [Finset.mem_union, not_or] at hx
      have hS_l := (interpShape T.shape ρ).lift_val hv hl hSv
      cases T with | mk ST CT =>
      have hctx_x := semCtx_extend_tm htw.1
        (hctx.mono_mem (Memory.subsumes_trans (Memory.subsumes_extendVal hl) hm'))
        hx.1.1.1.2 htw.2.2.2 hRv hS_l
      have hev := ih₂ x hx.1.1.1.1 (m'.extendVal l v) (ρ.setTm x l R_v) hctx_x
      have hC_eq : (ρ.setTm x l R_v).evalCapt C = ρ.evalCapt C := by
        apply SemEnv.evalCapt_agree
        · intro z hz; have hzx : z ≠ x := fun heq => hx.1.2 (heq ▸ hz)
          simp [Function.update, hzx]
        · intro _ _; rfl
      have hE_eq : interpExist (ρ.setTm x l R_v) E = interpExist ρ E := by
        apply interpExist_agree
        refine ⟨fun z hz => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
        have hzx : z ≠ x := fun heq => hx.2 (heq ▸ hz)
        simp [Function.update, hzx]
      have hu_eq : (ρ.setTm x l R_v).msubstTerm (u.openTmVar 0 x) =
          (ρ.msubstTerm u).openTmVar 0 l :=
        Term.msubst_openTmVar_intro hx.1.1.2 ρ.tySyn_lc ρ.captSyn_lc
      rwa [hC_eq, hE_eq, hu_eq] at hev
    · obtain ⟨x, hx⟩ := HasFresh.fresh_exists (L ∪ Context.dom Γ ∪ u.fvTm ∪ C.fvTm ∪ E.fvTm)
      simp only [Finset.mem_union, not_or] at hx
      cases T with | mk ST CT =>
      have hctx_x := semCtx_extend_tm htw.1 (hctx.mono_mem hm') hx.1.1.1.2 htw.2.2.2 hRy hSy
      have hev := ih₂ x hx.1.1.1.1 m' (ρ.setTm x y R_y) hctx_x
      have hC_eq : (ρ.setTm x y R_y).evalCapt C = ρ.evalCapt C := by
        apply SemEnv.evalCapt_agree
        · intro z hz; have hzx : z ≠ x := fun heq => hx.1.2 (heq ▸ hz)
          simp [Function.update, hzx]
        · intro _ _; rfl
      have hE_eq : interpExist (ρ.setTm x y R_y) E = interpExist ρ E := by
        apply interpExist_agree
        refine ⟨fun z hz => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
        have hzx : z ≠ x := fun heq => hx.2 (heq ▸ hz)
        simp [Function.update, hzx]
      have hu_eq : (ρ.setTm x y R_y).msubstTerm (u.openTmVar 0 x) =
          (ρ.msubstTerm u).openTmVar 0 y :=
        Term.msubst_openTmVar_intro hx.1.1.2 ρ.tySyn_lc ρ.captSyn_lc
      rwa [hC_eq, hE_eq, hu_eq] at hev
  | @unpack C Γ t u T F L ht _ hF ih₁ ih₂ =>
    have htw := ht.wf
    intro m ρ hctx
    refine .eval_unpack (ih₁ m ρ hctx)
      (fun _ _ _ _ ⟨D, y, _, _, heq, _⟩ => ⟨D, y, heq⟩)
      (fun m' D_syn y hm' ⟨_, _, D_sem, hD_lc, heq, L_ex, hL_ex⟩ => ?_)
    cases heq
    obtain ⟨c, hc⟩ := HasFresh.fresh_exists
      (L ∪ L_ex ∪ Context.dom Γ ∪ u.fvCapt ∪ C.fvCapt ∪ F.fvCapt)
    simp only [Finset.mem_union, not_or] at hc
    obtain ⟨x, hx⟩ := HasFresh.fresh_exists
      (insert c L ∪ Context.dom (⟨c, .capt .star⟩ :: Γ) ∪ u.fvTm ∪ C.fvTm ∪ F.fvTm)
    simp only [Finset.mem_union, not_or] at hx
    rcases hL_ex c hc.1.1.1.1.2 with ⟨R_y, hRy, hSy⟩
    have hΓ_c : EnvWf (⟨c, .capt .star⟩ :: Γ) := EnvWf.capt htw.1 trivial hc.1.1.1.2
    have hEx_c : (ExistType.ex T).Wf (⟨c, .capt .star⟩ :: Γ) :=
      ExistType.wf_mono_env htw.2.2.2 (by
        simpa using envKindLe_weaken (Γ := []) (Δ := [⟨c, .capt .star⟩]) (Θ := Γ) hΓ_c.nodupKeys)
    have hTc : (T.openCaptVar 0 c).Wf (⟨c, .capt .star⟩ :: Γ) :=
      ExistType.wf_ex_open hEx_c
        (CaptureSet.wf_singleton_cvar (B := .star) (by simp [List.dlookup]))
    have hctx_c := semCtx_extend_capt (B := .star) (D_sem := D_sem) hD_lc htw.1
      (hctx.mono_mem hm') hc.1.1.1.2 trivial trivial
    have hctx_xc : SemCtx m' ((ρ.setCapt c D_sem D_syn hD_lc).setTm x y R_y)
        (⟨x, .ty (T.openCaptVar 0 c)⟩ :: ⟨c, .capt .star⟩ :: Γ) := by
      generalize hTc_eq : T.openCaptVar 0 c = Tc at hTc hRy hSy ⊢
      cases Tc with | mk STc CTc =>
      exact semCtx_extend_tm hΓ_c hctx_c hx.1.1.1.2 hTc hRy hSy
    have hev := ih₂ c hc.1.1.1.1.1 x hx.1.1.1.1 m'
      ((ρ.setCapt c D_sem D_syn hD_lc).setTm x y R_y) hctx_xc
    have hC_eq : ((ρ.setCapt c D_sem D_syn hD_lc).setTm x y R_y).evalCapt C = ρ.evalCapt C := by
      apply SemEnv.evalCapt_agree
      · intro z hz; have hzx : z ≠ x := fun heq => hx.1.2 (heq ▸ hz)
        simp [Function.update, hzx]
      · intro d hd; have hdc : d ≠ c := fun heq => hc.1.2 (heq ▸ hd)
        simp [Function.update, hdc]
    have hF_eq : interpExist ((ρ.setCapt c D_sem D_syn hD_lc).setTm x y R_y) F =
        interpExist ρ F := by
      apply interpExist_agree
      refine ⟨fun z hz => ?_, fun _ _ => rfl, fun d hd => ?_⟩
      · have hzx : z ≠ x := fun heq => hx.2 (heq ▸ hz)
        simp [Function.update, hzx]
      · have hdc : d ≠ c := fun heq => hc.2 (heq ▸ hd)
        simp [Function.update, hdc]
    have hx_uc : x ∉ (u.openCaptVar 0 c).fvTm := by
      rw [Term.fvTm_openCaptVar]; exact hx.1.1.2
    have hu_eq : ((ρ.setCapt c D_sem D_syn hD_lc).setTm x y R_y).msubstTerm
        ((u.openCaptVar 0 c).openTmVar 0 x) =
          ((ρ.msubstTerm u).openCapt 0 D_syn).openTmVar 0 y := by
      change ((u.openCaptVar 0 c).openTmVar 0 x).msubst
        (Function.update ρ.tm x y) ρ.tySyn (Function.update ρ.captSyn c D_syn) = _
      have hfc : ∀ d, (Function.update ρ.captSyn c D_syn d).LC :=
        (ρ.setCapt c D_sem D_syn hD_lc).captSyn_lc
      rw [Term.msubst_openTmVar_intro hx_uc ρ.tySyn_lc hfc]
      rw [Term.msubst_openCaptVar_intro hc.1.1.2 ρ.tySyn_lc ρ.captSyn_lc]
      rfl
    rwa [hC_eq, hF_eq, hu_eq] at hev

/-! ### Semantic Adequacy: Termination, Type Safety, and Capability Masking -/

/-- Semantic adequacy (`§2.2`, `main.tex:369-375`): every well-typed term evaluates under its
static capability bound `ρ.evalCapt C` in finitely many `Step` steps to an answer inhabiting
`interpExist ρ E`, AND the exact same execution succeeds after masking out all capabilities
outside `ρ.evalCapt C`. -/
theorem semantic_adequacy {C : CaptureSet Var} {Γ : Env Var} {t : Term Var} {E : ExistType Var}
    (ht : Typing C Γ t E) {m : Memory Var} {ρ : SemEnv Var} (hctx : SemCtx m ρ Γ) :
    ∃ m' a, a.IsAns ∧ m'.subsumes m ∧
      StepStar (ρ.evalCapt C) (m, ρ.msubstTerm t) (m', a) ∧
      StepStar (ρ.evalCapt C)
        (m.masked_caps (ρ.evalCapt C), ρ.msubstTerm t)
        (m'.masked_caps (ρ.evalCapt C), a) ∧
      interpExist ρ E a m' := by
  rcases eval_exists_answer_steps (fundamental_theorem ht m ρ hctx) with
    ⟨m', a, hans, hsub, hstar, hpost⟩
  exact ⟨m', a, hans, hsub, hstar, stepStar_masked hstar, hpost⟩

/-- Closed-program semantic adequacy: every well-typed closed program `∅; [] ⊢ t : E` terminates
from the empty memory in finitely many steps (both in `StepStar ∅` and in Appendix A's `RedStar`)
at an answer satisfying `interpExist SemEnv.id E`. -/
theorem semantic_adequacy_closed {t : Term Var} {E : ExistType Var}
    (ht : Typing ∅ [] t E) :
    ∃ m' a, a.IsAns ∧ m'.IsPureVal ∧
      StepStar ∅ (Memory.empty, t) (m', a) ∧
      RedStar ([], t) (m'.toStore, a) ∧
      interpExist SemEnv.id E a m' := by
  rcases semantic_adequacy ht (m := Memory.empty) SemCtx.nil with
    ⟨m', a, hans, _, hstar, _, hpost⟩
  have hid : SemEnv.id.msubstTerm t = t := Term.msubst_id t
  rw [SemEnv.evalCapt_empty, hid] at hstar
  have hp : (Memory.empty (Var := Var)).IsPureVal := trivial
  rcases hstar.toRedStar hp with ⟨hp', hred⟩
  exact ⟨m', a, hans, hp', hstar, hred, hpost⟩

end FundamentalWithFresh

end Papers.arxiv_2601_03768
