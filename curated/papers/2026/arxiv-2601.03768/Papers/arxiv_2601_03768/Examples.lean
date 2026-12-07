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

public import Papers.arxiv_2601_03768.SemanticSoundness

/-!
# System Capless: Concrete Non-Degenerate Witnesses and Case Studies

This module instantiates the System Capless syntax, typing, small-step reduction (`Red`, `Step`),
big-step evaluation (`Eval`), syntactic type safety (`type_safety`), and logical-relations
semantic adequacy (`semantic_adequacy`) on concrete `Var = ℕ` programs (using `Cslib.HasFresh ℕ`),
establishing unconditional joint non-vacuity across all main definitions and theorems.

## Main definitions

* `closedIdVal`, `constPureVal`: concrete closed closures on `Var = ℕ`.
* `loggerFactoryTerm`, `loggerFactoryType`: dependent logger factory (`main.tex:382-384`),
  `λ(f : ⊤ ∧ {c}) λ(s : ⊤ ∧ ∅) f`.
* `polyIdTerm`, `polyIdAppProg`: capture-polymorphic identity applied to a concrete closure.
* `packUnpackProg`: existential packing and unpacking exercising `pack`, `unpack`, and `rename-e`.

## Main results

* `example_logger_factory_typed`, `example_logger_factory_adequate`: dependent capture-tracking
  witness for `main.tex:382-384` under a non-empty capability context and memory.
* `example_polyIdTerm_typed`, `example_polyIdAppProg_typed`, `example_poly_id_closed_sound`:
  closed multi-step program witnessing `Typing`, 5-step `RedSteps`, `type_safety_closed`, and
  `semantic_adequacy_closed`.
* `example_packUnpackProg_typed`, `example_pack_unpack_closed_sound`: existential pack/unpack
  program witnessing `Typing.pack`, `Typing.unpack`, `Red.rename_e`, `Step.step_rename_e`, and
  `semantic_adequacy_closed`.
* `example_capability_masking_separation`: concrete two-capability heap separation witness for
  `step_masked` and `step_preserves_eval` (`§2.3.1–§2.3.2`).
* `example_store_typing_safety`: non-empty `CapOnlyCtx`, `StoreTyping`, and `type_safety` witness.
-/

public section

namespace Papers.arxiv_2601_03768

open Cslib Cslib.LambdaCalculus.LocallyNameless

/-! ### Reusable Closed Values and Helpers on `Var = ℕ` -/

/-- Simple closed identity closure `λ(x : ⊤ ∧ ∅) x`. -/
@[expose] def closedIdVal : Term ℕ :=
  .abs (.mk .top ∅) (.var (.bvar 0))

/-- Constant closure `λ(z : ⊤ ∧ ∅) λ(w : ⊤ ∧ ∅) w` returning a pure value of shape `⊤`. -/
@[expose] def constPureVal : Term ℕ :=
  .abs (.mk .top ∅) closedIdVal

private theorem wf_empty_capt (Γ : Env ℕ) : (∅ : CaptureSet ℕ).Wf Γ :=
  fun _ h => absurd h (Finset.notMem_empty _)

private theorem wf_top_empty (Γ : Env ℕ) : (CaptType.mk .top (∅ : CaptureSet ℕ)).Wf Γ :=
  CaptType.wf_mk_iff.mpr ⟨⟨trivial, fun _ h => by simp at h,
    fun _ h => by simp at h, fun _ h => by simp at h⟩,
    wf_empty_capt Γ⟩

private theorem sub_top_empty {Γ : Env ℕ} (hΓ : EnvWf Γ) {S : ShapeType ℕ}
    (hS : S.Wf Γ) : SubExist Γ (.ty (.mk S ∅)) (.ty (.mk .top ∅)) :=
  .capt (.top hΓ hS) (.elem hΓ (Finset.Subset.refl _) (wf_empty_capt Γ))

private theorem typing_closedIdVal {Γ : Env ℕ} (hΓ : EnvWf Γ) :
    Typing ∅ Γ closedIdVal (.ty (.mk (.allTerm (.mk .top ∅) (.ty (.mk .top {.tbvar 0}))) ∅)) := by
  refine Typing.abs (Context.dom Γ) (wf_top_empty Γ) (wf_empty_capt Γ) fun x hx => ?_
  have hΓx : EnvWf (⟨x, .ty (.mk .top ∅)⟩ :: Γ) := EnvWf.ty hΓ (wf_top_empty Γ) hx
  have hvar : Typing {.tvar x} (⟨x, .ty (.mk .top ∅)⟩ :: Γ) (.var (.fvar x))
      (.ty (.mk .top {.tvar x})) :=
    Typing.var (C := ∅) hΓx (by simp [List.dlookup])
  simpa [closedIdVal, Finset.insert_empty] using hvar

private theorem typing_closedIdVal_top {Γ : Env ℕ} (hΓ : EnvWf Γ) :
    Typing ∅ Γ closedIdVal (.ty (.mk .top ∅)) := by
  have h := typing_closedIdVal hΓ
  have hS := (CaptType.wf_mk_iff.mp h.wf.2.2.2).1
  exact Typing.sub h (sub_top_empty hΓ hS) (.elem hΓ (Finset.Subset.refl _) (wf_empty_capt Γ))

private theorem typing_constPureVal {Γ : Env ℕ} (hΓ : EnvWf Γ) :
    Typing ∅ Γ constPureVal (.ty (.mk (.allTerm (.mk .top ∅) (.ty (.mk .top ∅))) ∅)) := by
  refine Typing.abs (Context.dom Γ) (wf_top_empty Γ) (wf_empty_capt Γ) fun x hx => ?_
  have hΓx : EnvWf (⟨x, .ty (.mk .top ∅)⟩ :: Γ) := EnvWf.ty hΓ (wf_top_empty Γ) hx
  have hinner := typing_closedIdVal_top hΓx
  have hsc : Subcapt (⟨x, .ty (.mk .top ∅)⟩ :: Γ) ∅ (insert (.tvar x) ∅) :=
    .elem hΓx (Finset.empty_subset _) (by
      intro θ hθ
      simp only [Finset.insert_empty, Finset.mem_singleton] at hθ
      subst hθ
      exact ⟨.mk .top ∅, by simp [List.dlookup]⟩)
  have hsub := Typing.sub hinner (SubExist.refl hΓx (wf_top_empty _)) hsc
  simpa [constPureVal, closedIdVal] using hsub

/-! ### Case Study 1: Dependent Logger Factory (`main.tex:382-384`) -/

/-- Dependent logger factory `λ(f : ⊤ ∧ {c}) λ(s : ⊤ ∧ ∅) f` (`main.tex:382-384`) with free
capture variable `c = 0`. -/
@[expose] def loggerFactoryTerm : Term ℕ :=
  .abs (.mk .top {.cvar 0}) (.abs (.mk .top ∅) (.var (.bvar 1)))

/-- Type `(∀(f : ⊤ ∧ {c}) (∀(s : ⊤ ∧ ∅) ⊤ ∧ {f}) ∧ {f}) ∧ ∅` of `loggerFactoryTerm`. -/
@[expose] def loggerFactoryType : ExistType ℕ :=
  .ty (.mk
    (.allTerm (.mk .top {.cvar 0})
      (.ty (.mk (.allTerm (.mk .top ∅) (.ty (.mk .top {.tbvar 1}))) {.tbvar 0})))
    ∅)

/-- The dependent logger factory of `main.tex:382-384` is well-typed in `[c <: *]`. -/
theorem example_logger_factory_typed :
    Typing ∅ [⟨0, .capt .star⟩] loggerFactoryTerm loggerFactoryType := by
  have hΓ₀ : EnvWf ([⟨0, .capt .star⟩] : Env ℕ) :=
    EnvWf.capt .nil trivial (by simp)
  have hc0 : ({Capture.cvar 0} : CaptureSet ℕ).Wf [⟨0, .capt .star⟩] :=
    CaptureSet.wf_singleton_cvar (B := .star) (by simp [List.dlookup])
  have hTf : (CaptType.mk .top ({.cvar 0} : CaptureSet ℕ)).Wf [⟨0, .capt .star⟩] :=
    CaptType.wf_mk_iff.mpr ⟨(CaptType.wf_mk_iff.mp (wf_top_empty _)).1, hc0⟩
  refine Typing.abs {0} hTf (wf_empty_capt _) fun f hf => ?_
  have hf0 : f ≠ 0 := by simpa using hf
  let Γf : Env ℕ := ⟨f, .ty (.mk .top {.cvar 0})⟩ :: [⟨0, .capt .star⟩]
  have hΓf : EnvWf Γf := EnvWf.ty hΓ₀ hTf (by simp [hf0])
  have hcf : ({Capture.tvar f} : CaptureSet ℕ).Wf Γf :=
    CaptureSet.wf_singleton_tvar (T := .mk .top {.cvar 0}) (by simp [Γf, List.dlookup])
  have hinner : Typing ∅ Γf (.abs (.mk .top ∅) (.var (.fvar f)))
      (.ty (.mk (.allTerm (.mk .top ∅) (.ty (.mk .top {.tvar f}))) {.tvar f})) := by
    refine Typing.abs {0, f} (wf_top_empty _) hcf fun s hs => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    let Γfs : Env ℕ := ⟨s, .ty (.mk .top ∅)⟩ :: Γf
    have hΓfs : EnvWf Γfs := EnvWf.ty hΓf (wf_top_empty _) (by simp [Γf, hs.1, hs.2])
    have hf_mem : Binding.ty (.mk .top {.cvar 0}) ∈ Γfs.dlookup f := by
      simp [Γfs, Γf, List.dlookup, hs.2]
    have hvar : Typing {.tvar f} Γfs (.var (.fvar f)) (.ty (.mk .top {.tvar f})) :=
      Typing.var (C := {.cvar 0}) hΓfs hf_mem
    have hsc : Subcapt Γfs {.tvar f} (insert (.tvar s) {.tvar f}) := by
      refine .elem hΓfs (Finset.subset_insert _ _) ?_
      intro θ hθ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hθ
      rcases hθ with rfl | rfl
      · exact ⟨.mk .top ∅, by simp [Γfs, List.dlookup]⟩
      · exact ⟨.mk .top {.cvar 0}, hf_mem⟩
    have hsub := Typing.sub hvar (SubExist.refl hΓfs hvar.wf.2.2.2) hsc
    simpa using hsub
  have hsc_outer : Subcapt Γf ∅ (insert (.tvar f) ∅) :=
    .elem hΓf (Finset.empty_subset _) (by simpa [Finset.insert_empty] using hcf)
  have hbody := Typing.sub hinner (SubExist.refl hΓf hinner.wf.2.2.2) hsc_outer
  simpa [loggerFactoryTerm, loggerFactoryType] using hbody

/-- Joint non-vacuity witness for `SemCtx`, `fundamental_theorem`, and `semantic_adequacy` on
`loggerFactoryTerm` in a non-empty capability heap containing capability `1`. -/
theorem example_logger_factory_adequate :
    let m : Memory ℕ := Memory.empty.extendCap 1
    let ρ : SemEnv ℕ := SemEnv.id.setCapt 0 {.tvar 1} {.tvar 1}
      (fun _ h => by simp only [Finset.mem_singleton] at h; subst h; trivial)
    SemCtx m ρ [⟨0, .capt .star⟩] ∧
      ∃ m' a, a.IsAns ∧ m'.subsumes m ∧
        StepStar ∅ (m, ρ.msubstTerm loggerFactoryTerm) (m', a) ∧
        interpExist ρ loggerFactoryType a m' := by
  intro m ρ
  have hctx : SemCtx m ρ [⟨0, .capt .star⟩] :=
    SemCtx.capt SemCtx.nil (by simp) trivial
  refine ⟨hctx, ?_⟩
  rcases semantic_adequacy example_logger_factory_typed hctx with
    ⟨m', a, hans, hsub, hstar, _, hpost⟩
  rw [SemEnv.evalCapt_empty] at hstar
  exact ⟨m', a, hans, hsub, hstar, hpost⟩

/-! ### Case Study 2: Closed Capture-Polymorphic Identity Program (5-Step Execution) -/

/-- Capture-polymorphic identity `λ[c <: *] λ(x : ⊤ ∧ {c}) x`. -/
@[expose] def polyIdTerm : Term ℕ :=
  .cabs .star (.abs (.mk .top {.cbvar 0}) (.var (.bvar 0)))

/-- Closed 5-step program `let f = polyIdTerm in let g = f[∅] in let u = closedIdVal in g u`. -/
@[expose] def polyIdAppProg : Term ℕ :=
  .letin polyIdTerm
    (.letin (.capp (.bvar 0) ∅)
      (.letin closedIdVal (.app (.bvar 1) (.bvar 0))))

/-- `polyIdTerm` has type `(∀[c <: *] (∀(x : ⊤ ∧ {c}) ⊤ ∧ {x}) ∧ ∅) ∧ ∅`. -/
theorem example_polyIdTerm_typed :
    Typing ∅ ([] : Env ℕ) polyIdTerm
      (.ty (.mk (.allCapt .star
        (.ty (.mk (.allTerm (.mk .top {.cbvar 0}) (.ty (.mk .top {.tbvar 0}))) ∅))) ∅)) := by
  refine Typing.cabs ∅ trivial (wf_empty_capt []) fun c _ => ?_
  let Γc : Env ℕ := [⟨c, .capt .star⟩]
  have hΓc : EnvWf Γc := EnvWf.capt .nil trivial (by simp)
  have hcc : ({Capture.cvar c} : CaptureSet ℕ).Wf Γc :=
    CaptureSet.wf_singleton_cvar (B := .star) (by simp [Γc, List.dlookup])
  have hTc : (CaptType.mk .top ({.cvar c} : CaptureSet ℕ)).Wf Γc :=
    CaptType.wf_mk_iff.mpr ⟨(CaptType.wf_mk_iff.mp (wf_top_empty _)).1, hcc⟩
  have habs : Typing ∅ Γc (.abs (.mk .top {.cvar c}) (.var (.bvar 0)))
      (.ty (.mk (.allTerm (.mk .top {.cvar c}) (.ty (.mk .top {.tbvar 0}))) ∅)) := by
    refine Typing.abs {c} hTc (wf_empty_capt _) fun x hx => ?_
    have hxc : x ≠ c := by simpa using hx
    have hΓcx : EnvWf (⟨x, .ty (.mk .top {.cvar c})⟩ :: Γc) :=
      EnvWf.ty hΓc hTc (by simp [Γc, hxc])
    have hvar : Typing {.tvar x} (⟨x, .ty (.mk .top {.cvar c})⟩ :: Γc)
        (.var (.fvar x)) (.ty (.mk .top {.tvar x})) :=
      Typing.var (C := {.cvar c}) hΓcx (by simp [List.dlookup])
    simpa [Finset.insert_empty] using hvar
  simpa [polyIdTerm] using habs

/-- `polyIdAppProg` is well-typed in the empty context with type `⊤ ∧ ∅`. -/
theorem example_polyIdAppProg_typed :
    Typing ∅ ([] : Env ℕ) polyIdAppProg (.ty (.mk .top ∅)) := by
  let S_poly : ShapeType ℕ :=
    .allCapt .star (.ty (.mk (.allTerm (.mk .top {.cbvar 0}) (.ty (.mk .top {.tbvar 0}))) ∅))
  let S_poly0 : ShapeType ℕ :=
    .allCapt (.set ∅) (.ty (.mk (.allTerm (.mk .top {.cbvar 0}) (.ty (.mk .top {.tbvar 0}))) ∅))
  let S_id : ShapeType ℕ := .allTerm (.mk .top ∅) (.ty (.mk .top {.tbvar 0}))
  refine Typing.letin ∅ example_polyIdTerm_typed (fun f _ => ?_) (wf_top_empty [])
  let Γf : Env ℕ := [⟨f, .ty (.mk S_poly ∅)⟩]
  have hΓf : EnvWf Γf :=
    EnvWf.ty .nil example_polyIdTerm_typed.wf.2.2.2 (by simp)
  have hf_var : Typing {.tvar f} Γf (.var (.fvar f)) (.ty (.mk S_poly {.tvar f})) :=
    Typing.var (C := ∅) hΓf (by simp [Γf, List.dlookup])
  have hsc_f : Subcapt Γf {.tvar f} ∅ :=
    .var (S := S_poly) hΓf (by simp [Γf, List.dlookup])
  have hsub_f : SubExist Γf (.ty (.mk S_poly {.tvar f})) (.ty (.mk S_poly0 ∅)) := by
    refine .capt (.cfun (Context.dom Γf) (.star hΓf (wf_empty_capt Γf)) fun c hc => ?_) hsc_f
    let Γfc : Env ℕ := ⟨c, .capt (.set ∅)⟩ :: Γf
    have hΓfc : EnvWf Γfc := EnvWf.capt hΓf (wf_empty_capt Γf) hc
    have hwf_cod : (ExistType.ty (.mk (.allTerm (.mk .top {.cvar c})
        (.ty (.mk .top {.tbvar 0}))) ∅)).Wf Γfc := by
      refine CaptType.wf_mk_iff.mpr ⟨⟨⟨⟨trivial, fun θ hθ => by
          simp only [Finset.mem_singleton] at hθ; subst hθ; trivial⟩,
        ⟨trivial, fun θ hθ => by
          simp only [Finset.mem_singleton] at hθ; subst hθ; exact Nat.zero_lt_one⟩⟩,
        ?_, ?_, ?_⟩, wf_empty_capt _⟩
      · intro z hz
        simp at hz
      · intro z hz
        simp at hz
      · intro z hz
        have hzc : z = c := by
          simpa using hz
        subst hzc
        exact ⟨.set ∅, by simp [Γfc, List.dlookup]⟩
    simpa using SubExist.refl hΓfc hwf_cod
  have hf_sub : Typing ∅ Γf (.var (.fvar f)) (.ty (.mk S_poly0 ∅)) :=
    Typing.sub hf_var hsub_f hsc_f
  have hcapp : Typing ∅ Γf (.capp (.fvar f) ∅) (.ty (.mk S_id ∅)) := by
    have h := Typing.capp hf_sub
    simpa [S_id] using h
  have hbody1 : Typing ∅ Γf
      (.letin (.capp (.fvar f) ∅) (.letin closedIdVal (.app (.bvar 1) (.bvar 0))))
      (.ty (.mk .top ∅)) := by
    refine Typing.letin {f} hcapp (fun g hg => ?_) (wf_top_empty _)
    have hgf : g ≠ f := by simpa using hg
    let Γfg : Env ℕ := ⟨g, .ty (.mk S_id ∅)⟩ :: Γf
    have hΓfg : EnvWf Γfg := EnvWf.ty hΓf hcapp.wf.2.2.2 (by simp [Γf, hgf])
    have hbody2 : Typing ∅ Γfg (.letin closedIdVal (.app (.fvar g) (.bvar 0)))
        (.ty (.mk .top ∅)) := by
      refine Typing.letin {f, g} (typing_closedIdVal_top hΓfg) (fun u hu => ?_) (wf_top_empty _)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      let Γfgu : Env ℕ := ⟨u, .ty (.mk .top ∅)⟩ :: Γfg
      have hΓfgu : EnvWf Γfgu :=
        EnvWf.ty hΓfg (wf_top_empty _) (by simp [Γfg, Γf, hu.1, hu.2])
      have hg_mem : Binding.ty (.mk S_id ∅) ∈ Γfgu.dlookup g := by
        simp [Γfgu, Γfg, List.dlookup, hu.2]
      have hg_var : Typing {.tvar g} Γfgu (.var (.fvar g)) (.ty (.mk S_id {.tvar g})) :=
        Typing.var (C := ∅) hΓfgu hg_mem
      have hsc_g : Subcapt Γfgu {.tvar g} ∅ := .var (S := S_id) hΓfgu hg_mem
      have hg_sub : Typing ∅ Γfgu (.var (.fvar g)) (.ty (.mk S_id ∅)) :=
        Typing.sub hg_var (.capt (.refl hΓfgu (CaptType.wf_mk_iff.mp hg_var.wf.2.2.2).1) hsc_g)
          hsc_g
      have hu_var : Typing {.tvar u} Γfgu (.var (.fvar u)) (.ty (.mk .top {.tvar u})) :=
        Typing.var (C := ∅) hΓfgu (by simp [Γfgu, List.dlookup])
      have hsc_u : Subcapt Γfgu {.tvar u} ∅ :=
        .var (S := .top) hΓfgu (by simp [Γfgu, List.dlookup])
      have hu_sub : Typing ∅ Γfgu (.var (.fvar u)) (.ty (.mk .top ∅)) :=
        Typing.sub hu_var (.capt (.refl hΓfgu (CaptType.wf_mk_iff.mp hu_var.wf.2.2.2).1) hsc_u)
          hsc_u
      have happ : Typing ∅ Γfgu (.app (.fvar g) (.fvar u)) (.ty (.mk .top {.tvar u})) := by
        have h := Typing.app hg_sub hu_sub
        simpa using h
      have happ_top : Typing ∅ Γfgu (.app (.fvar g) (.fvar u)) (.ty (.mk .top ∅)) :=
        Typing.sub happ (.capt (.refl hΓfgu (CaptType.wf_mk_iff.mp happ.wf.2.2.2).1) hsc_u)
          (.elem hΓfgu (Finset.Subset.refl _) (wf_empty_capt _))
      simpa using happ_top
    simpa [closedIdVal] using hbody2
  simpa [polyIdAppProg, closedIdVal] using hbody1

/-- Concrete 5-step execution, syntactic safety, and semantic adequacy witness for
`polyIdAppProg`. -/
theorem example_poly_id_closed_sound :
    let σ_final : Store ℕ := [⟨2, closedIdVal⟩, ⟨1, closedIdVal⟩, ⟨0, polyIdTerm⟩]
    RedSteps ([], polyIdAppProg) (σ_final, .var (.fvar 2)) 5 ∧
      (∀ σ' t', RedStar ([], polyIdAppProg) (σ', t') →
        t'.IsAns ∨ ∃ σ'' t'', Red σ' t' σ'' t'') ∧
      ∃ m' a, a.IsAns ∧ m'.IsPureVal ∧
        StepStar ∅ (Memory.empty, polyIdAppProg) (m', a) ∧
        RedStar ([], polyIdAppProg) (m'.toStore, a) ∧
        interpExist SemEnv.id (.ty (.mk .top ∅)) a m' := by
  intro σ_final
  have hs1 : RedStep (([], polyIdAppProg) : Config ℕ)
      ([⟨0, polyIdTerm⟩],
        .letin (.capp (.fvar 0) ∅) (.letin closedIdVal (.app (.bvar 1) (.bvar 0)))) := by
    have h := Red.lift (σ := ([] : Store ℕ)) (Ψ := .hole) (l := (0 : ℕ))
      (v := polyIdTerm) (t := .letin (.capp (.bvar 0) ∅)
        (.letin closedIdVal (.app (.bvar 1) (.bvar 0))))
      (.cabs _ _) (by simp)
    change Red _ _ _ _
    simpa [polyIdAppProg, closedIdVal] using h
  have hs2 : RedStep
      (([⟨0, polyIdTerm⟩],
        .letin (.capp (.fvar 0) ∅) (.letin closedIdVal (.app (.bvar 1) (.bvar 0)))) : Config ℕ)
      ([⟨0, polyIdTerm⟩],
        .letin closedIdVal (.letin closedIdVal (.app (.bvar 1) (.bvar 0)))) := by
    have h := Red.capply (σ := [⟨0, polyIdTerm⟩])
      (Ψ := .letin .hole (.letin closedIdVal (.app (.bvar 1) (.bvar 0))))
      (x := (0 : ℕ)) (B := .star) (C := ∅) (t := .abs (.mk .top {.cbvar 0}) (.var (.bvar 0)))
      (by simp [polyIdTerm, List.dlookup])
    change Red _ _ _ _
    simpa [closedIdVal] using h
  have hs3 : RedStep
      (([⟨0, polyIdTerm⟩],
        .letin closedIdVal (.letin closedIdVal (.app (.bvar 1) (.bvar 0)))) : Config ℕ)
      ([⟨1, closedIdVal⟩, ⟨0, polyIdTerm⟩],
        .letin closedIdVal (.app (.fvar 1) (.bvar 0))) := by
    have h := Red.lift (σ := [⟨0, polyIdTerm⟩]) (Ψ := .hole) (l := (1 : ℕ))
      (v := closedIdVal) (t := .letin closedIdVal (.app (.bvar 1) (.bvar 0)))
      (.abs _ _) (by simp)
    change Red _ _ _ _
    simpa [closedIdVal] using h
  have hs4 : RedStep
      (([⟨1, closedIdVal⟩, ⟨0, polyIdTerm⟩],
        .letin closedIdVal (.app (.fvar 1) (.bvar 0))) : Config ℕ)
      (σ_final, .app (.fvar 1) (.fvar 2)) := by
    have h := Red.lift (σ := [⟨1, closedIdVal⟩, ⟨0, polyIdTerm⟩]) (Ψ := .hole) (l := (2 : ℕ))
      (v := closedIdVal) (t := .app (.fvar 1) (.bvar 0))
      (.abs _ _) (by simp)
    change Red _ _ _ _
    simpa [σ_final] using h
  have hs5 : RedStep ((σ_final, .app (.fvar 1) (.fvar 2)) : Config ℕ)
      (σ_final, .var (.fvar 2)) := by
    have h := Red.apply (σ := σ_final) (Ψ := .hole) (x := (1 : ℕ)) (y := (2 : ℕ))
      (T := .mk .top ∅) (t := .var (.bvar 0))
      (by simp [σ_final, closedIdVal, List.dlookup])
    change Red _ _ _ _
    simpa using h
  have h5 : RedSteps ([], polyIdAppProg) (σ_final, .var (.fvar 2)) 5 :=
    .tail _ _ _ 4 (.tail _ _ _ 3 (.tail _ _ _ 2 (.tail _ _ _ 1
      (.tail _ _ _ 0 (.refl _) hs1) hs2) hs3) hs4) hs5
  refine ⟨h5, fun σ' t' hred => ?_, semantic_adequacy_closed example_polyIdAppProg_typed⟩
  rcases type_safety_closed example_polyIdAppProg_typed hred with ⟨_, _, _, hprog⟩
  exact hprog

/-! ### Case Study 3: Existential Pack and Unpack (`pack`, `unpack`, `rename-e`) -/

/-- Closed existential pack/unpack program `let f = constPureVal in let ⟨c, x⟩ = ⟨∅, f⟩ in x`. -/
@[expose] def packUnpackProg : Term ℕ :=
  .letin constPureVal (.unpack (.pack ∅ (.bvar 0)) (.var (.bvar 0)))

/-- `packUnpackProg` is well-typed with type `⊤ ∧ ∅`, exercising `Typing.pack` and
`Typing.unpack` over a non-trivial existential `∃ c. (∀(z : ⊤ ∧ {c}) ⊤ ∧ ∅) ∧ ∅`. -/
theorem example_packUnpackProg_typed :
    Typing ∅ ([] : Env ℕ) packUnpackProg (.ty (.mk .top ∅)) := by
  let T_ex : CaptType ℕ := .mk (.allTerm (.mk .top {.cbvar 0}) (.ty (.mk .top ∅))) ∅
  refine Typing.letin ∅ (typing_constPureVal .nil) (fun f _ => ?_) (wf_top_empty [])
  let Γf : Env ℕ := [⟨f, .ty (.mk (.allTerm (.mk .top ∅) (.ty (.mk .top ∅))) ∅)⟩]
  have hΓf : EnvWf Γf :=
    EnvWf.ty .nil (typing_constPureVal .nil).wf.2.2.2 (by simp)
  have hf_var : Typing {.tvar f} Γf (.var (.fvar f))
      (.ty (.mk (.allTerm (.mk .top ∅) (.ty (.mk .top ∅))) {.tvar f})) :=
    Typing.var (C := ∅) hΓf (by simp [Γf, List.dlookup])
  have hsc_f : Subcapt Γf {.tvar f} ∅ :=
    .var (S := .allTerm (.mk .top ∅) (.ty (.mk .top ∅))) hΓf (by simp [Γf, List.dlookup])
  have hf_sub : Typing ∅ Γf (.var (.fvar f)) (.ty (T_ex.openCapt 0 ∅)) := by
    have h := Typing.sub hf_var
      (.capt (.refl hΓf (CaptType.wf_mk_iff.mp hf_var.wf.2.2.2).1) hsc_f) hsc_f
    simpa [T_ex] using h
  have hEx_wf : (ExistType.ex T_ex).Wf Γf := by
    refine ⟨⟨⟨⟨trivial, fun θ hθ => by
        simp only [Finset.mem_singleton] at hθ; subst hθ; exact Nat.zero_lt_one⟩,
      ⟨trivial, fun _ h => absurd h (Finset.notMem_empty _)⟩⟩,
      fun _ h => absurd h (Finset.notMem_empty _)⟩, ?_, ?_, ?_⟩
    · intro z hz
      simp [T_ex] at hz
    · intro z hz
      simp [T_ex] at hz
    · intro z hz
      simp [T_ex] at hz
  have hpack : Typing ∅ Γf (.pack ∅ (.fvar f)) (.ex T_ex) :=
    Typing.pack (wf_empty_capt _) hEx_wf hf_sub
  have hunpack : Typing ∅ Γf (.unpack (.pack ∅ (.fvar f)) (.var (.bvar 0))) (.ty (.mk .top ∅)) := by
    refine Typing.unpack {f} hpack (fun c hc x hx => ?_) (wf_top_empty _)
    have hcf : c ≠ f := by simpa using hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    let Γfc : Env ℕ := ⟨c, .capt .star⟩ :: Γf
    have hΓfc : EnvWf Γfc := EnvWf.capt hΓf trivial (by simp [Γf, hcf])
    have hEx_c : (ExistType.ex T_ex).Wf Γfc :=
      ExistType.wf_mono_env hEx_wf (by
        simpa [Γfc] using envKindLe_weaken (Γ := []) (Δ := [⟨c, .capt .star⟩])
          (Θ := Γf) hΓfc.nodupKeys)
    have hTc : (T_ex.openCaptVar 0 c).Wf Γfc :=
      ExistType.wf_ex_open hEx_c
        (CaptureSet.wf_singleton_cvar (B := .star) (by simp [Γfc, List.dlookup]))
    let Γfcx : Env ℕ := ⟨x, .ty (T_ex.openCaptVar 0 c)⟩ :: Γfc
    have hΓfcx : EnvWf Γfcx :=
      EnvWf.ty hΓfc hTc (by simp [Γfc, Γf, hx.1, hx.2])
    have hx_mem : Binding.ty (.mk (T_ex.openCaptVar 0 c).shape ∅) ∈ Γfcx.dlookup x := by
      simp [Γfcx, T_ex, List.dlookup]
    have hx_var : Typing {.tvar x} Γfcx (.var (.fvar x))
        (.ty (.mk (T_ex.openCaptVar 0 c).shape {.tvar x})) :=
      Typing.var (C := ∅) hΓfcx hx_mem
    have hsc_x : Subcapt Γfcx {.tvar x} ∅ :=
      .var (S := (T_ex.openCaptVar 0 c).shape) hΓfcx hx_mem
    have hx_top : Typing ∅ Γfcx (.var (.fvar x)) (.ty (.mk .top ∅)) :=
      Typing.sub hx_var (.capt (.top hΓfcx (CaptType.wf_mk_iff.mp hx_var.wf.2.2.2).1) hsc_x) hsc_x
    simpa using hx_top
  simpa [packUnpackProg] using hunpack

/-- Concrete 2-step execution (`lift` + `rename-e`) and semantic adequacy witness for
`packUnpackProg`. -/
theorem example_pack_unpack_closed_sound :
    let σ₁ : Store ℕ := [⟨0, constPureVal⟩]
    RedSteps ([], packUnpackProg) (σ₁, .var (.fvar 0)) 2 ∧
      StepStar ∅ (Memory.empty, packUnpackProg) (Memory.empty.extendVal 0 constPureVal,
        .var (.fvar 0)) ∧
      ∃ m' a, a.IsAns ∧ m'.IsPureVal ∧
        StepStar ∅ (Memory.empty, packUnpackProg) (m', a) ∧
        RedStar ([], packUnpackProg) (m'.toStore, a) ∧
        interpExist SemEnv.id (.ty (.mk .top ∅)) a m' := by
  intro σ₁
  have hr1 : RedStep (([], packUnpackProg) : Config ℕ)
      (σ₁, .unpack (.pack ∅ (.fvar 0)) (.var (.bvar 0))) := by
    have h := Red.lift (σ := ([] : Store ℕ)) (Ψ := .hole) (l := (0 : ℕ))
      (v := constPureVal) (t := .unpack (.pack ∅ (.bvar 0)) (.var (.bvar 0)))
      (.abs _ _) (by simp)
    change Red _ _ _ _
    simpa [packUnpackProg, σ₁] using h
  have hr2 : RedStep ((σ₁, .unpack (.pack ∅ (.fvar 0)) (.var (.bvar 0))) : Config ℕ)
      (σ₁, .var (.fvar 0)) := by
    have h := Red.rename_e (σ := σ₁) (Ψ := .hole) (C := ∅) (y := (0 : ℕ)) (t := .var (.bvar 0))
    change Red _ _ _ _
    simpa using h
  have hs1 : Step ∅ (Memory.empty : Memory ℕ) packUnpackProg
      (Memory.empty.extendVal 0 constPureVal)
      (.unpack (.pack ∅ (.fvar 0)) (.var (.bvar 0))) := by
    have h := Step.step_lift (C := (∅ : CaptureSet ℕ)) (m := Memory.empty) (l := (0 : ℕ))
      (v := constPureVal) (u := .unpack (.pack ∅ (.bvar 0)) (.var (.bvar 0)))
      (.abs _ _) (by simp)
    simpa [packUnpackProg] using h
  have hs2 : Step ∅ (Memory.empty.extendVal 0 constPureVal)
      (.unpack (.pack ∅ (.fvar 0)) (.var (.bvar 0)))
      (Memory.empty.extendVal 0 constPureVal) (.var (.fvar 0)) := by
    have h := Step.step_rename_e (C := (∅ : CaptureSet ℕ))
      (m := Memory.empty.extendVal 0 constPureVal) (D := ∅) (y := (0 : ℕ)) (u := .var (.bvar 0))
    simpa using h
  have hstepStar : StepStar ∅ (Memory.empty, packUnpackProg)
      (Memory.empty.extendVal 0 constPureVal, .var (.fvar 0)) :=
    Relation.ReflTransGen.head
      (b := (Memory.empty.extendVal 0 constPureVal, .unpack (.pack ∅ (.fvar 0)) (.var (.bvar 0))))
      hs1 (Relation.ReflTransGen.head hs2 .refl)
  exact ⟨.tail _ _ _ 1 (.tail _ _ _ 0 (.refl _) hr1) hr2, hstepStar,
    semantic_adequacy_closed example_packUnpackProg_typed⟩

/-! ### Case Study 4: Capability Masking Separation Witness (`§2.3.1–§2.3.2`) -/

/-- Concrete two-capability memory witness proving non-vacuity and separation of `Step`,
`Eval`, `step_preserves_eval`, `Memory.masked_caps`, and `step_masked`:
capability `0` is authorized under budget `{0}` (both before and after masking), while
unauthorized capability `1` is blocked by `Step {0}` and replaced by `MemCell.maskedCap`. -/
theorem example_capability_masking_separation :
    let m : Memory ℕ := (Memory.empty.extendCap 0).extendCap 1
    let C : CaptureSet ℕ := {.tvar 0}
    let Q : Post ℕ := fun a m' => a = .var (.fvar 2) ∧ m' = m
    Step C m (.app (.fvar 0) (.fvar 2)) m (.var (.fvar 2)) ∧
      Step C (m.masked_caps C) (.app (.fvar 0) (.fvar 2)) (m.masked_caps C) (.var (.fvar 2)) ∧
      Eval C m (.var (.fvar 2)) Q ∧
      (¬ ∃ m' e', Step C m (.app (.fvar 1) (.fvar 2)) m' e') ∧
      MemCell.cap ∈ (m.masked_caps C).dlookup 0 ∧
      MemCell.cap ∉ (m.masked_caps C).dlookup 1 ∧
      MemCell.maskedCap ∈ (m.masked_caps C).dlookup 1 := by
  intro m C Q
  have hk0 : MemCell.cap ∈ m.dlookup 0 := by
    change MemCell.cap ∈ ((Memory.empty.extendCap 0).extendCap 1).dlookup 0
    rw [Memory.dlookup_extendCap_ne _ (by decide)]
    simp
  have hC0 : Capture.tvar 0 ∈ C := by simp [C]
  have hstep0 : Step C m (.app (.fvar 0) (.fvar 2)) m (.var (.fvar 2)) :=
    .step_invoke hk0 hC0
  have heval0 : Eval C m (.app (.fvar 0) (.fvar 2)) Q :=
    .eval_invoke hk0 hC0 ⟨rfl, rfl⟩
  have hno1 : ¬ ∃ m' e', Step C m (.app (.fvar 1) (.fvar 2)) m' e' := by
    rintro ⟨m', e', hst⟩
    cases hst with
    | step_apply hval =>
      simp [m] at hval
    | step_invoke _ hC1 =>
      simp [C] at hC1
  refine ⟨hstep0, step_masked hstep0, step_preserves_eval heval0 hstep0, hno1, ?_, ?_, ?_⟩
  · exact Memory.dlookup_cap_masked_caps.mpr ⟨hk0, hC0⟩
  · intro hbad
    have hC1 : Capture.tvar 1 ∈ C := (Memory.dlookup_cap_masked_caps.mp hbad).2
    simp [C] at hC1
  · exact Memory.dlookup_maskedCap_masked_caps (by simp [m]) (by simp [C])

/-! ### Case Study 5: Open Capability-Context Store Typing and Type Safety -/

/-- Concrete non-empty witness for `CapOnlyCtx`, `StoreTyping`, `preservation_multi`, `progress`,
and `type_safety` on an open capability context `Γ₀ = [0 <: *]` with a non-empty store
`σ = [1 ↦ closedIdVal]`. -/
theorem example_store_typing_safety :
    let Γ₀ : Env ℕ := [⟨0, .capt .star⟩]
    let T₁ : CaptType ℕ := .mk (.allTerm (.mk .top ∅) (.ty (.mk .top {.tbvar 0}))) ∅
    let Γ : Env ℕ := ⟨1, .ty T₁⟩ :: Γ₀
    let σ : Store ℕ := [⟨1, closedIdVal⟩]
    CapOnlyCtx Γ₀ ∧ StoreTyping Γ₀ σ Γ ∧
      (∀ σ' t', FreshRedStar Γ₀ ([], loggerFactoryTerm) (σ', t') →
        t'.IsAns ∨ ∃ σ'' t'', Red σ' t' σ'' t'' ∧ StoreFresh Γ₀ σ' σ'') ∧
      (∀ σ' t', FreshRedStar Γ₀ (σ, .var (.fvar 1)) (σ', t') →
        t'.IsAns ∨ ∃ σ'' t'', Red σ' t' σ'' t'' ∧ StoreFresh Γ₀ σ' σ'') := by
  intro Γ₀ T₁ Γ σ
  have hΓ₀ : EnvWf Γ₀ := EnvWf.capt .nil trivial (by simp)
  have hcap : CapOnlyCtx Γ₀ := ⟨hΓ₀, fun x S C h => by
    by_cases hx : x = 0 <;> simp [Γ₀, List.dlookup, hx] at h⟩
  have hst : StoreTyping Γ₀ σ Γ :=
    StoreTyping.cons (StoreTyping.nil hΓ₀) (.abs _ _) (by simp [Γ₀])
      (typing_closedIdVal hΓ₀)
  have hty_v : Typing ∅ Γ (.var (.fvar 1)) (.ty (.mk T₁.shape ∅)) := by
    have hv : Typing {.tvar 1} Γ (.var (.fvar 1)) (.ty (.mk T₁.shape {.tvar 1})) :=
      Typing.var (C := ∅) hst.envWf (by simp [Γ, T₁, List.dlookup])
    have hsc : Subcapt Γ {.tvar 1} ∅ :=
      .var (S := T₁.shape) hst.envWf (by simp [Γ, T₁, List.dlookup])
    exact Typing.sub hv (.capt (.refl hst.envWf (CaptType.wf_mk_iff.mp hv.wf.2.2.2).1) hsc) hsc
  refine ⟨hcap, hst, fun σ' t' hred => ?_, fun σ' t' hred => ?_⟩
  · rcases type_safety hcap example_logger_factory_typed hred with ⟨_, _, _, hprog, _, _, _⟩
    exact hprog
  · rcases preservation_multi hst (wf_empty_capt Γ₀) hty_v hred with ⟨Γ', hst', ht'⟩
    exact progress hcap hst' ht'

end Papers.arxiv_2601_03768
