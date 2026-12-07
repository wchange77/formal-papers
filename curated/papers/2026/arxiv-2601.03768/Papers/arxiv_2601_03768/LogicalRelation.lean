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

public import Papers.arxiv_2601_03768.Subst

/-!
# System Capless: Logical-Relations Type Denotations (§2.2)

This module defines the impredicative logical-relations type denotations for System Capless
(`§2.2`, `main.tex:361-400`) and proves their semantic agreement and substitution laws.

## Main definitions

* `ShapeDenot`: semantic denotation of a shape type (`pred`, `mono_cap`, `mono_mem`, `is_lc_ans`,
  `lift_val`).
* `SemEnv`: semantic interpretation environment mapping free term, type, and capture variables to
  runtime variables, capability footprints, shape denotations, and ground capture sets.
* `interpBound`, `interpShape`, `interpCapt`, `interpExist`: logical-relations denotations of
  capture bounds, shape types, capturing types, and existential types.

## Main results

* `interpShape_top`, `interpShape_bvar`, `interpShape_fvar`, `interpShape_allTerm_pred`,
  `interpShape_allType_pred`, `interpShape_allCapt_pred`: unfolding equations for `interpShape`.
* `interpShape_agree`, `interpCapt_agree`, `interpExist_agree`: environment agreement lemmas.
* `interpShape_substTmVar`, `interpExist_substTmVar`, `interpShape_substTy`,
  `interpExist_substTy`, `interpShape_substCapt`, `interpCapt_substCapt`,
  `interpExist_substCapt`: substitution laws for type denotations.
-/

public section

namespace Papers.arxiv_2601_03768

open Cslib Cslib.LambdaCalculus.LocallyNameless

universe u

/-! ### Semantic Shape Denotations and Interpretation Environments -/

/-- Semantic denotation of a shape type: a predicate over capability footprints, memories, and
terms, monotonic in capability budgets and heap extensions, inhabiting only locally closed
answers, and closed under heap allocation (`main.tex:363-365`). -/
@[ext] structure ShapeDenot (Var : Type u) [DecidableEq Var] : Type (u + 1) where
  /-- Predicate `pred R m v`: answer `v` inhabits this shape in memory `m` within footprint `R`. -/
  pred : CaptureSet Var → Memory Var → Term Var → Prop
  /-- Monotonicity in capability footprints. -/
  mono_cap : ∀ {R₁ R₂ m v}, R₁ ⊆ R₂ → pred R₁ m v → pred R₂ m v
  /-- Monotonicity in heap extensions (`Memory.subsumes`). -/
  mono_mem : ∀ {R m₁ m₂ v}, m₂.subsumes m₁ → pred R m₁ v → pred R m₂ v
  /-- Inhabitants are locally closed answers. -/
  is_lc_ans : ∀ {R m v}, pred R m v → v.IsAns ∧ v.LC
  /-- Closure under allocating a value `v` at a fresh heap location `l`. -/
  lift_val : ∀ {R m v l}, v.IsVal → l ∉ m.dom → pred R m v →
    pred R (m.extendVal l v) (.var (.fvar l))

namespace ShapeDenot

variable {Var : Type u} [DecidableEq Var]

/-- Semantic denotation of the top shape `⊤`: all locally closed answers. -/
@[expose] def top : ShapeDenot Var where
  pred _ _ v := v.IsAns ∧ v.LC
  mono_cap _ h := h
  mono_mem _ h := h
  is_lc_ans h := h
  lift_val _ _ _ := ⟨.var _, trivial⟩

/-- Empty shape denotation (used for dangling bound type indices). -/
@[expose] def bot : ShapeDenot Var where
  pred _ _ _ := False
  mono_cap _ h := h
  mono_mem _ h := h
  is_lc_ans h := False.elim h
  lift_val _ _ h := False.elim h

end ShapeDenot

/-- Semantic environment interpreting free term, type, and capture variables. -/
@[ext] structure SemEnv (Var : Type u) [DecidableEq Var] : Type (u + 1) where
  /-- Runtime variable assigned to each free term variable. -/
  tm : Var → Var
  /-- Ground capability footprint assigned to each free term variable. -/
  tmCap : Var → CaptureSet Var
  /-- Semantic shape denotation assigned to each free type variable. -/
  ty : Var → ShapeDenot Var
  /-- Syntactic shape type substitution for closing terms under type application. -/
  tySyn : Var → ShapeType Var
  /-- Ground capability set assigned to each free capture variable. -/
  capt : Var → CaptureSet Var
  /-- Syntactic capture-set substitution for closing terms under capture application. -/
  captSyn : Var → CaptureSet Var
  /-- All syntactic shape substitutions are locally closed. -/
  tySyn_lc : ∀ X, (tySyn X).LC
  /-- All syntactic capture-set substitutions are locally closed. -/
  captSyn_lc : ∀ c, (captSyn c).LC

variable {Var : Type u} [DecidableEq Var]

namespace SemEnv

/-- Identity semantic environment (used for closed-program adequacy). -/
@[expose] def id : SemEnv Var where
  tm := _root_.id
  tmCap := fun x => {.tvar x}
  ty := fun _ => ShapeDenot.top
  tySyn := ShapeType.fvar
  capt := fun c => {.cvar c}
  captSyn := fun c => {.cvar c}
  tySyn_lc := fun _ => trivial
  captSyn_lc := fun _ _ h => by simp only [Finset.mem_singleton] at h; subst h; trivial

/-- Update the binding of free term variable `x` with runtime variable `y` and footprint `R`. -/
@[simps, expose] def setTm (ρ : SemEnv Var) (x y : Var) (R : CaptureSet Var) : SemEnv Var where
  tm := Function.update ρ.tm x y
  tmCap := Function.update ρ.tmCap x R
  ty := ρ.ty
  tySyn := ρ.tySyn
  capt := ρ.capt
  captSyn := ρ.captSyn
  tySyn_lc := ρ.tySyn_lc
  captSyn_lc := ρ.captSyn_lc

/-- Update the binding of free type variable `X` with denotation `D` and `LC` shape `S₀`. -/
@[simps, expose] def setTy (ρ : SemEnv Var) (X : Var) (D : ShapeDenot Var)
    (S₀ : ShapeType Var) (hS₀ : S₀.LC) : SemEnv Var where
  tm := ρ.tm
  tmCap := ρ.tmCap
  ty := Function.update ρ.ty X D
  tySyn := Function.update ρ.tySyn X S₀
  capt := ρ.capt
  captSyn := ρ.captSyn
  tySyn_lc := fun Z => by
    by_cases h : Z = X
    · subst h; simp [Function.update, hS₀]
    · simp [Function.update, h, ρ.tySyn_lc Z]
  captSyn_lc := ρ.captSyn_lc

/-- Update the binding of free capture variable `c` with ground set `D` and `LC` set `C₀`. -/
@[simps, expose] def setCapt (ρ : SemEnv Var) (c : Var) (D C₀ : CaptureSet Var) (hC₀ : C₀.LC) :
    SemEnv Var where
  tm := ρ.tm
  tmCap := ρ.tmCap
  ty := ρ.ty
  tySyn := ρ.tySyn
  capt := Function.update ρ.capt c D
  captSyn := Function.update ρ.captSyn c C₀
  tySyn_lc := ρ.tySyn_lc
  captSyn_lc := fun d => by
    by_cases h : d = c
    · subst h; simp [Function.update, hC₀]
    · simp [Function.update, h, ρ.captSyn_lc d]

/-- Evaluate a syntactic capture set to its ground capability set under `ρ`. -/
@[expose] def evalCapt (ρ : SemEnv Var) (C : CaptureSet Var) : CaptureSet Var :=
  C.biUnion fun θ =>
    match θ with
    | .tvar x => ρ.tmCap x
    | .cvar c => ρ.capt c
    | _ => ∅

/-- Apply `ρ`'s syntactic substitution to a term. -/
@[expose] def msubstTerm (ρ : SemEnv Var) (t : Term Var) : Term Var :=
  t.msubst ρ.tm ρ.tySyn ρ.captSyn

/-- Apply `ρ`'s syntactic substitution to a shape type. -/
@[expose] def msubstShape (ρ : SemEnv Var) (S : ShapeType Var) : ShapeType Var :=
  S.msubst ρ.tm ρ.tySyn ρ.captSyn

/-- Apply `ρ`'s syntactic substitution to a capture set. -/
@[expose] def msubstCapt (ρ : SemEnv Var) (C : CaptureSet Var) : CaptureSet Var :=
  C.msubst ρ.tm ρ.captSyn

/-- Semantic agreement between two environments on given sets of free term, type, and capture
variables (ignoring purely syntactic `tySyn`/`captSyn`). -/
@[expose] def AgreeOn (ρ₁ ρ₂ : SemEnv Var) (ftm fty fcapt : Finset Var) : Prop :=
  (∀ x ∈ ftm, ρ₁.tm x = ρ₂.tm x ∧ ρ₁.tmCap x = ρ₂.tmCap x) ∧
  (∀ X ∈ fty, ρ₁.ty X = ρ₂.ty X) ∧
  (∀ c ∈ fcapt, ρ₁.capt c = ρ₂.capt c)

/-- Evaluating the empty capture set yields `∅`. -/
theorem evalCapt_empty (ρ : SemEnv Var) : ρ.evalCapt ∅ = ∅ := by
  simp [evalCapt]

/-- Evaluating a singleton term variable yields its footprint `ρ.tmCap x`. -/
theorem evalCapt_singleton_tvar (ρ : SemEnv Var) (x : Var) :
    ρ.evalCapt {.tvar x} = ρ.tmCap x := by
  simp [evalCapt]

/-- Evaluating a singleton capture variable yields `ρ.capt c`. -/
theorem evalCapt_singleton_cvar (ρ : SemEnv Var) (c : Var) :
    ρ.evalCapt {.cvar c} = ρ.capt c := by
  simp [evalCapt]

/-- `evalCapt` distributes over `∪`. -/
theorem evalCapt_union (ρ : SemEnv Var) (C₁ C₂ : CaptureSet Var) :
    ρ.evalCapt (C₁ ∪ C₂) = ρ.evalCapt C₁ ∪ ρ.evalCapt C₂ := by
  simp [evalCapt, Finset.union_biUnion]

/-- `evalCapt` distributes over `insert (.tvar x)`. -/
theorem evalCapt_insert_tvar (ρ : SemEnv Var) (x : Var) (C : CaptureSet Var) :
    ρ.evalCapt (insert (.tvar x) C) = ρ.tmCap x ∪ ρ.evalCapt C := by
  rw [Finset.insert_eq, evalCapt_union, evalCapt_singleton_tvar]

/-- `evalCapt` is monotone in `⊆`. -/
theorem evalCapt_mono (ρ : SemEnv Var) {C₁ C₂ : CaptureSet Var} (h : C₁ ⊆ C₂) :
    ρ.evalCapt C₁ ⊆ ρ.evalCapt C₂ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

/-- Agreement lemma for `evalCapt`. -/
theorem evalCapt_agree {ρ₁ ρ₂ : SemEnv Var} {C : CaptureSet Var}
    (htm : ∀ x ∈ C.fvTm, ρ₁.tmCap x = ρ₂.tmCap x)
    (hcapt : ∀ c ∈ C.fvCapt, ρ₁.capt c = ρ₂.capt c) :
    ρ₁.evalCapt C = ρ₂.evalCapt C := by
  apply Finset.biUnion_congr rfl
  intro θ hθ
  cases θ with
  | tvar x => exact htm x (CaptureSet.mem_fvTm_iff.mpr hθ)
  | cvar c => exact hcapt c (CaptureSet.mem_fvCapt_iff.mpr hθ)
  | tbvar _ | cbvar _ => rfl

/-- Term-variable substitution law for `evalCapt`. -/
theorem evalCapt_substTmVar (ρ : SemEnv Var) (C : CaptureSet Var) (x y : Var) :
    ρ.evalCapt (C.substTmVar x y) = (ρ.setTm x (ρ.tm y) (ρ.tmCap y)).evalCapt C := by
  unfold evalCapt
  rw [CaptureSet.biUnion_substTmVar]
  apply Finset.biUnion_congr rfl
  intro θ _
  cases θ with
  | tvar z =>
    by_cases h : z = x <;> simp [Function.update, h]
  | tbvar _ | cvar _ | cbvar _ => simp

/-- Capture-set substitution law for `evalCapt`. -/
theorem evalCapt_substCapt (ρ : SemEnv Var) (C C₀ : CaptureSet Var) (c : Var) (hC₀ : C₀.LC) :
    ρ.evalCapt (C.substCapt c C₀) = (ρ.setCapt c (ρ.evalCapt C₀) C₀ hC₀).evalCapt C := by
  unfold evalCapt
  rw [CaptureSet.biUnion_substCapt]
  apply Finset.biUnion_congr rfl
  intro θ _
  cases θ with
  | cvar d =>
    by_cases h : d = c <;> simp [Function.update, h]
  | tvar _ | tbvar _ | cbvar _ => simp

/-- Monotonicity of `AgreeOn` in variable-set inclusions. -/
theorem AgreeOn.mono {ρ₁ ρ₂ : SemEnv Var} {ftm₁ ftm₂ fty₁ fty₂ fcapt₁ fcapt₂ : Finset Var}
    (htm : ftm₁ ⊆ ftm₂) (hty : fty₁ ⊆ fty₂) (hcapt : fcapt₁ ⊆ fcapt₂)
    (h : AgreeOn ρ₁ ρ₂ ftm₂ fty₂ fcapt₂) :
    AgreeOn ρ₁ ρ₂ ftm₁ fty₁ fcapt₁ :=
  ⟨fun x hx => h.1 x (htm hx), fun X hX => h.2.1 X (hty hX), fun c hc => h.2.2 c (hcapt hc)⟩

/-- `AgreeOn` is preserved by `setTm`. -/
theorem AgreeOn.setTm {ρ₁ ρ₂ : SemEnv Var} {ftm fty fcapt : Finset Var} {x y : Var}
    {R : CaptureSet Var} (h : AgreeOn ρ₁ ρ₂ ftm fty fcapt) :
    AgreeOn (ρ₁.setTm x y R) (ρ₂.setTm x y R) (insert x ftm) fty fcapt := by
  refine ⟨fun z hz => ?_, h.2.1, h.2.2⟩
  by_cases hzx : z = x
  · subst hzx; simp [SemEnv.setTm, Function.update]
  · simp only [Finset.mem_insert, hzx, false_or] at hz
    simp [SemEnv.setTm, Function.update, hzx, h.1 z hz]

/-- `AgreeOn` is preserved by `setTy`. -/
theorem AgreeOn.setTy {ρ₁ ρ₂ : SemEnv Var} {ftm fty fcapt : Finset Var} {X : Var}
    {D : ShapeDenot Var} {S₀ : ShapeType Var} (hS₀ : S₀.LC)
    (h : AgreeOn ρ₁ ρ₂ ftm fty fcapt) :
    AgreeOn (ρ₁.setTy X D S₀ hS₀) (ρ₂.setTy X D S₀ hS₀) ftm (insert X fty) fcapt := by
  refine ⟨h.1, fun Z hZ => ?_, h.2.2⟩
  by_cases hZX : Z = X
  · subst hZX; simp [SemEnv.setTy, Function.update]
  · simp only [Finset.mem_insert, hZX, false_or] at hZ
    simp [SemEnv.setTy, Function.update, hZX, h.2.1 Z hZ]

/-- `AgreeOn` is preserved by `setCapt`. -/
theorem AgreeOn.setCapt {ρ₁ ρ₂ : SemEnv Var} {ftm fty fcapt : Finset Var} {c : Var}
    {D C₀ : CaptureSet Var} (hC₀ : C₀.LC) (h : AgreeOn ρ₁ ρ₂ ftm fty fcapt) :
    AgreeOn (ρ₁.setCapt c D C₀ hC₀) (ρ₂.setCapt c D C₀ hC₀) ftm fty (insert c fcapt) := by
  refine ⟨h.1, h.2.1, fun d hd => ?_⟩
  by_cases hdc : d = c
  · subst hdc; simp [SemEnv.setCapt, Function.update]
  · simp only [Finset.mem_insert, hdc, false_or] at hd
    simp [SemEnv.setCapt, Function.update, hdc, h.2.2 d hd]

end SemEnv

/-! ### Logical-Relations Type Denotations (`interpBound`, `interpShape`, `interpCapt`,
`interpExist`) -/

/-- Semantic bound satisfaction `interpBound ρ B D`: either `B = *` (unbounded) or
`D ⊆ ρ.evalCapt C`. -/
@[expose] def interpBound (ρ : SemEnv Var) (B : CaptureBound Var) (D : CaptureSet Var) : Prop :=
  match B with
  | .star => True
  | .set C => D ⊆ ρ.evalCapt C

/-- Agreement lemma for `interpBound`. -/
theorem interpBound_agree {ρ₁ ρ₂ : SemEnv Var} {B : CaptureBound Var} {D : CaptureSet Var}
    (htm : ∀ x ∈ B.fvTm, ρ₁.tmCap x = ρ₂.tmCap x)
    (hcapt : ∀ c ∈ B.fvCapt, ρ₁.capt c = ρ₂.capt c) :
    interpBound ρ₁ B D ↔ interpBound ρ₂ B D := by
  cases B with
  | star => rfl
  | set C =>
    simp only [interpBound]
    rw [SemEnv.evalCapt_agree htm hcapt]

omit [DecidableEq Var] in
private theorem shapeType_size_pos (S : ShapeType Var) : 0 < S.size := by
  cases S <;> simp [ShapeType.size]

omit [DecidableEq Var] in
private theorem existType_size_pos (E : ExistType Var) : 0 < E.size := by
  cases E <;> simp [ExistType.size]

private theorem captType_openCaptVar_shape_size_le {T : CaptType Var} {n : ℕ}
    (hle : (ExistType.ex T).size ≤ n + 1) (c : Var) :
    (T.openCaptVar 0 c).shape.size ≤ n := by
  cases T with | mk Se Ce =>
  change (Se.openCapt 0 {.cvar c}).size ≤ n
  rw [ShapeType.openCapt_size]
  simp [ExistType.size, CaptType.size] at hle; omega

private def existPostFrom (ρ : SemEnv Var) (E : ExistType Var)
    (f : ∀ S' : ShapeType Var, S'.size < E.size → SemEnv Var → ShapeDenot Var) :
    Post Var :=
  match E with
  | .ty (.mk S_e C_e) => fun e m =>
      ∃ R, R ⊆ ρ.evalCapt C_e ∧
        (f S_e (by simp [ExistType.size, CaptType.size]; omega) ρ).pred R m e
  | .ex (.mk S_e C_e) => fun e m =>
      ∃ Cₚ y D_sem, ∃ hCₚ : Cₚ.LC, e = .pack Cₚ (.fvar y) ∧
        ∃ L : Finset Var, ∀ c ∉ L,
          ∃ R, R ⊆ (ρ.setCapt c D_sem Cₚ hCₚ).evalCapt (C_e.openCaptVar 0 c) ∧
            (f (S_e.openCaptVar 0 c)
              (by
                rw [ShapeType.openCapt_size]
                simp [ExistType.size, CaptType.size]
                omega)
              (ρ.setCapt c D_sem Cₚ hCₚ)).pred R m (.var (.fvar y))

private def mkAllTermDenot (ρ : SemEnv Var) (C_dom : CaptureSet Var) (domD : ShapeDenot Var)
    (codPost : Var → CaptureSet Var → Var → Post Var) : ShapeDenot Var where
  pred R m v := v.IsAns ∧ v.LC ∧
    ((∃ l, v = .var (.fvar l) ∧
      ∀ m' y R_y C_run, m'.subsumes m → R_y ⊆ ρ.evalCapt C_dom →
        domD.pred R_y m' (.var (.fvar y)) → R ∪ R_y ⊆ C_run →
        ∃ L : Finset Var, ∀ x ∉ L,
          Eval C_run m' (.app (.fvar l) (.fvar y)) (codPost y R_y x))
    ∨ (∃ T' t', v = .abs T' t' ∧
      ∀ m' y R_y C_run, m'.subsumes m → R_y ⊆ ρ.evalCapt C_dom →
        domD.pred R_y m' (.var (.fvar y)) → R ∪ R_y ⊆ C_run →
        ∃ L : Finset Var, ∀ x ∉ L,
          Eval C_run m' (t'.openTmVar 0 y) (codPost y R_y x)))
  mono_cap := fun {R₁ R₂ m v} hR ⟨hans, hlc, hbody⟩ => by
    refine ⟨hans, hlc, ?_⟩
    rcases hbody with ⟨l, rfl, hf⟩ | ⟨T', t', rfl, hf⟩
    · exact Or.inl ⟨l, rfl, fun m' y R_y C_run hm hRy hdom' hC =>
        hf m' y R_y C_run hm hRy hdom'
          (Finset.Subset.trans (Finset.union_subset_union_left hR) hC)⟩
    · exact Or.inr ⟨T', t', rfl, fun m' y R_y C_run hm hRy hdom' hC =>
        hf m' y R_y C_run hm hRy hdom'
          (Finset.Subset.trans (Finset.union_subset_union_left hR) hC)⟩
  mono_mem := fun {R m₁ m₂ v} hm ⟨hans, hlc, hbody⟩ => by
    refine ⟨hans, hlc, ?_⟩
    rcases hbody with ⟨l, rfl, hf⟩ | ⟨T', t', rfl, hf⟩
    · exact Or.inl ⟨l, rfl, fun m' y R_y C_run hm' =>
        hf m' y R_y C_run (Memory.subsumes_trans hm' hm)⟩
    · exact Or.inr ⟨T', t', rfl, fun m' y R_y C_run hm' =>
        hf m' y R_y C_run (Memory.subsumes_trans hm' hm)⟩
  is_lc_ans := fun h => ⟨h.1, h.2.1⟩
  lift_val := fun {R m v l} hv hl ⟨_, _, hbody⟩ => by
    refine ⟨.var _, trivial, Or.inl ⟨l, rfl, ?_⟩⟩
    rcases hbody with ⟨_, rfl, _⟩ | ⟨T', t', rfl, hf⟩
    · cases hv
    · intro m' y R_y C_run hm' hRy hdom' hC
      have hsub_m := Memory.subsumes_trans hm' (Memory.subsumes_extendVal hl)
      rcases hf m' y R_y C_run hsub_m hRy hdom' hC with ⟨L, hL⟩
      have hmem : MemCell.val (.abs T' t') ∈ m'.dlookup l :=
        hm' l (.val (.abs T' t')) (by simp)
      exact ⟨L, fun x hx => .eval_apply hmem (hL x hx)⟩

private def mkAllTypeDenot (bndD : ShapeDenot Var)
    (codPost : ShapeDenot Var → (S_syn : ShapeType Var) → S_syn.LC → Var → Post Var) :
    ShapeDenot Var where
  pred R m v := v.IsAns ∧ v.LC ∧
    ((∃ l, v = .var (.fvar l) ∧
      ∀ m' (D : ShapeDenot Var) (S_syn : ShapeType Var) (hS_syn : S_syn.LC) C_run,
        m'.subsumes m →
        (∀ R' m'' v', m''.subsumes m' → D.pred R' m'' v' → bndD.pred R' m'' v') →
        R ⊆ C_run →
        ∃ L : Finset Var, ∀ X ∉ L,
          Eval C_run m' (.tapp (.fvar l) S_syn) (codPost D S_syn hS_syn X))
    ∨ (∃ S' t', v = .tabs S' t' ∧
      ∀ m' (D : ShapeDenot Var) (S_syn : ShapeType Var) (hS_syn : S_syn.LC) C_run,
        m'.subsumes m →
        (∀ R' m'' v', m''.subsumes m' → D.pred R' m'' v' → bndD.pred R' m'' v') →
        R ⊆ C_run →
        ∃ L : Finset Var, ∀ X ∉ L,
          Eval C_run m' (t'.openTy 0 S_syn) (codPost D S_syn hS_syn X)))
  mono_cap := fun {R₁ R₂ m v} hR ⟨hans, hlc, hbody⟩ => by
    refine ⟨hans, hlc, ?_⟩
    rcases hbody with ⟨l, rfl, hf⟩ | ⟨S', t', rfl, hf⟩
    · exact Or.inl ⟨l, rfl, fun m' D S_syn hS_syn C_run hm hD hC =>
        hf m' D S_syn hS_syn C_run hm hD (Finset.Subset.trans hR hC)⟩
    · exact Or.inr ⟨S', t', rfl, fun m' D S_syn hS_syn C_run hm hD hC =>
        hf m' D S_syn hS_syn C_run hm hD (Finset.Subset.trans hR hC)⟩
  mono_mem := fun {R m₁ m₂ v} hm ⟨hans, hlc, hbody⟩ => by
    refine ⟨hans, hlc, ?_⟩
    rcases hbody with ⟨l, rfl, hf⟩ | ⟨S', t', rfl, hf⟩
    · exact Or.inl ⟨l, rfl, fun m' D S_syn hS_syn C_run hm' =>
        hf m' D S_syn hS_syn C_run (Memory.subsumes_trans hm' hm)⟩
    · exact Or.inr ⟨S', t', rfl, fun m' D S_syn hS_syn C_run hm' =>
        hf m' D S_syn hS_syn C_run (Memory.subsumes_trans hm' hm)⟩
  is_lc_ans := fun h => ⟨h.1, h.2.1⟩
  lift_val := fun {R m v l} hv hl ⟨_, _, hbody⟩ => by
    refine ⟨.var _, trivial, Or.inl ⟨l, rfl, ?_⟩⟩
    rcases hbody with ⟨_, rfl, _⟩ | ⟨S', t', rfl, hf⟩
    · cases hv
    · intro m' D S_syn hS_syn C_run hm' hD hC
      have hsub_m := Memory.subsumes_trans hm' (Memory.subsumes_extendVal hl)
      rcases hf m' D S_syn hS_syn C_run hsub_m hD hC with ⟨L, hL⟩
      have hmem : MemCell.val (.tabs S' t') ∈ m'.dlookup l :=
        hm' l (.val (.tabs S' t')) (by simp)
      exact ⟨L, fun X hX => .eval_tapply hmem (hL X hX)⟩

private def mkAllCaptDenot (ρ : SemEnv Var) (B : CaptureBound Var)
    (codPost : CaptureSet Var → (D_syn : CaptureSet Var) → D_syn.LC → Var → Post Var) :
    ShapeDenot Var where
  pred R m v := v.IsAns ∧ v.LC ∧
    ((∃ l, v = .var (.fvar l) ∧
      ∀ m' (D_sem D_syn : CaptureSet Var) (hD_syn : D_syn.LC) C_run,
        m'.subsumes m → interpBound ρ B D_sem → R ⊆ C_run →
        ∃ L : Finset Var, ∀ c ∉ L,
          Eval C_run m' (.capp (.fvar l) D_syn) (codPost D_sem D_syn hD_syn c))
    ∨ (∃ B' t', v = .cabs B' t' ∧
      ∀ m' (D_sem D_syn : CaptureSet Var) (hD_syn : D_syn.LC) C_run,
        m'.subsumes m → interpBound ρ B D_sem → R ⊆ C_run →
        ∃ L : Finset Var, ∀ c ∉ L,
          Eval C_run m' (t'.openCapt 0 D_syn) (codPost D_sem D_syn hD_syn c)))
  mono_cap := fun {R₁ R₂ m v} hR ⟨hans, hlc, hbody⟩ => by
    refine ⟨hans, hlc, ?_⟩
    rcases hbody with ⟨l, rfl, hf⟩ | ⟨B', t', rfl, hf⟩
    · exact Or.inl ⟨l, rfl, fun m' D_sem D_syn hD_syn C_run hm hB hC =>
        hf m' D_sem D_syn hD_syn C_run hm hB (Finset.Subset.trans hR hC)⟩
    · exact Or.inr ⟨B', t', rfl, fun m' D_sem D_syn hD_syn C_run hm hB hC =>
        hf m' D_sem D_syn hD_syn C_run hm hB (Finset.Subset.trans hR hC)⟩
  mono_mem := fun {R m₁ m₂ v} hm ⟨hans, hlc, hbody⟩ => by
    refine ⟨hans, hlc, ?_⟩
    rcases hbody with ⟨l, rfl, hf⟩ | ⟨B', t', rfl, hf⟩
    · exact Or.inl ⟨l, rfl, fun m' D_sem D_syn hD_syn C_run hm' =>
        hf m' D_sem D_syn hD_syn C_run (Memory.subsumes_trans hm' hm)⟩
    · exact Or.inr ⟨B', t', rfl, fun m' D_sem D_syn hD_syn C_run hm' =>
        hf m' D_sem D_syn hD_syn C_run (Memory.subsumes_trans hm' hm)⟩
  is_lc_ans := fun h => ⟨h.1, h.2.1⟩
  lift_val := fun {R m v l} hv hl ⟨_, _, hbody⟩ => by
    refine ⟨.var _, trivial, Or.inl ⟨l, rfl, ?_⟩⟩
    rcases hbody with ⟨_, rfl, _⟩ | ⟨B', t', rfl, hf⟩
    · cases hv
    · intro m' D_sem D_syn hD_syn C_run hm' hB hC
      have hsub_m := Memory.subsumes_trans hm' (Memory.subsumes_extendVal hl)
      rcases hf m' D_sem D_syn hD_syn C_run hsub_m hB hC with ⟨L, hL⟩
      have hmem : MemCell.val (.cabs B' t') ∈ m'.dlookup l :=
        hm' l (.val (.cabs B' t')) (by simp)
      exact ⟨L, fun c hc => .eval_capply hmem (hL c hc)⟩

/-- Logical-relations denotation of a shape type, defined by well-founded recursion on
`ShapeType.size`. -/
def interpShape (S : ShapeType Var) (ρ : SemEnv Var) : ShapeDenot Var :=
  match S with
  | .top => ShapeDenot.top
  | .bvar _ => ShapeDenot.bot
  | .fvar X => ρ.ty X
  | .allTerm (.mk S_dom C_dom) E =>
    have hdom : S_dom.size < (ShapeType.allTerm (.mk S_dom C_dom) E).size := by
      simp [ShapeType.size, CaptType.size]; omega
    mkAllTermDenot ρ C_dom (interpShape S_dom ρ) fun y R_y x =>
      existPostFrom (ρ.setTm x y R_y) (E.openTmVar 0 x) fun S' hlt ρ' =>
        have hsub : S'.size < (ShapeType.allTerm (.mk S_dom C_dom) E).size := by
          rw [ExistType.openTmVar_size] at hlt; simp [ShapeType.size]; omega
        interpShape S' ρ'
  | .allType S_bnd E =>
    have hbnd : S_bnd.size < (ShapeType.allType S_bnd E).size := by
      simp [ShapeType.size]; omega
    mkAllTypeDenot (interpShape S_bnd ρ) fun D S_syn hS_syn X =>
      existPostFrom (ρ.setTy X D S_syn hS_syn) (E.openTyVar 0 X) fun S' hlt ρ' =>
        have hsub : S'.size < (ShapeType.allType S_bnd E).size := by
          rw [ExistType.openTyVar_size] at hlt; simp [ShapeType.size]; omega
        interpShape S' ρ'
  | .allCapt B E =>
    mkAllCaptDenot ρ B fun D_sem D_syn hD_syn c =>
      existPostFrom (ρ.setCapt c D_sem D_syn hD_syn) (E.openCaptVar 0 c) fun S' hlt ρ' =>
        have hsub : S'.size < (ShapeType.allCapt B E).size := by
          rw [ExistType.openCapt_size] at hlt; simp [ShapeType.size]; omega
        interpShape S' ρ'
termination_by S.size

/-- Logical-relations denotation of a capturing type `S ∧ C`. -/
@[expose] def interpCapt (ρ : SemEnv Var) (T : CaptType Var) : Post Var :=
  fun e m => ∃ R : CaptureSet Var, R ⊆ ρ.evalCapt T.capt ∧ (interpShape T.shape ρ).pred R m e

/-- Logical-relations denotation of an existential type `E`. -/
@[expose] def interpExist (ρ : SemEnv Var) : ExistType Var → Post Var
  | .ty T => interpCapt ρ T
  | .ex T => fun e m =>
      ∃ Cₚ y D_sem, ∃ hCₚ : Cₚ.LC, e = .pack Cₚ (.fvar y) ∧
        ∃ L : Finset Var, ∀ c ∉ L,
          interpCapt (ρ.setCapt c D_sem Cₚ hCₚ) (T.openCaptVar 0 c) (.var (.fvar y)) m

private theorem existPostFrom_eq_interpExist (ρ : SemEnv Var) (E : ExistType Var) :
    existPostFrom ρ E (fun S' _ ρ' => interpShape S' ρ') = interpExist ρ E := by
  cases E with
  | ty T => cases T; rfl
  | ex T => cases T; rfl

/-- Unfolding lemma for `interpShape .top`. -/
theorem interpShape_top (ρ : SemEnv Var) : interpShape .top ρ = ShapeDenot.top := by
  rw [interpShape]

/-- Unfolding lemma for `interpShape (.bvar i)`. -/
theorem interpShape_bvar (i : ℕ) (ρ : SemEnv Var) :
    interpShape (.bvar i) ρ = ShapeDenot.bot := by
  rw [interpShape]

/-- Unfolding lemma for `interpShape (.fvar X)`. -/
theorem interpShape_fvar (X : Var) (ρ : SemEnv Var) : interpShape (.fvar X) ρ = ρ.ty X := by
  rw [interpShape]

/-- Unfolding lemma for `(interpShape (.allTerm T E) ρ).pred`. -/
theorem interpShape_allTerm_pred (T : CaptType Var) (E : ExistType Var) (ρ : SemEnv Var)
    (R : CaptureSet Var) (m : Memory Var) (v : Term Var) :
    (interpShape (.allTerm T E) ρ).pred R m v ↔ v.IsAns ∧ v.LC ∧
      ((∃ l, v = .var (.fvar l) ∧
        ∀ m' y R_y C_run, m'.subsumes m → R_y ⊆ ρ.evalCapt T.capt →
          (interpShape T.shape ρ).pred R_y m' (.var (.fvar y)) → R ∪ R_y ⊆ C_run →
          ∃ L : Finset Var, ∀ x ∉ L,
            Eval C_run m' (.app (.fvar l) (.fvar y))
              (interpExist (ρ.setTm x y R_y) (E.openTmVar 0 x)))
      ∨ (∃ T' t', v = .abs T' t' ∧
        ∀ m' y R_y C_run, m'.subsumes m → R_y ⊆ ρ.evalCapt T.capt →
          (interpShape T.shape ρ).pred R_y m' (.var (.fvar y)) → R ∪ R_y ⊆ C_run →
          ∃ L : Finset Var, ∀ x ∉ L,
            Eval C_run m' (t'.openTmVar 0 y)
              (interpExist (ρ.setTm x y R_y) (E.openTmVar 0 x)))) := by
  cases T with | mk S_dom C_dom =>
  rw [interpShape]
  simp only [mkAllTermDenot, existPostFrom_eq_interpExist]
  exact Iff.rfl

/-- Unfolding lemma for `(interpShape (.allType S E) ρ).pred`. -/
theorem interpShape_allType_pred (S : ShapeType Var) (E : ExistType Var) (ρ : SemEnv Var)
    (R : CaptureSet Var) (m : Memory Var) (v : Term Var) :
    (interpShape (.allType S E) ρ).pred R m v ↔ v.IsAns ∧ v.LC ∧
      ((∃ l, v = .var (.fvar l) ∧
        ∀ m' (D : ShapeDenot Var) (S_syn : ShapeType Var) (hS_syn : S_syn.LC) C_run,
          m'.subsumes m →
          (∀ R' m'' v', m''.subsumes m' → D.pred R' m'' v' →
            (interpShape S ρ).pred R' m'' v') →
          R ⊆ C_run →
          ∃ L : Finset Var, ∀ X ∉ L,
            Eval C_run m' (.tapp (.fvar l) S_syn)
              (interpExist (ρ.setTy X D S_syn hS_syn) (E.openTyVar 0 X)))
      ∨ (∃ S' t', v = .tabs S' t' ∧
        ∀ m' (D : ShapeDenot Var) (S_syn : ShapeType Var) (hS_syn : S_syn.LC) C_run,
          m'.subsumes m →
          (∀ R' m'' v', m''.subsumes m' → D.pred R' m'' v' →
            (interpShape S ρ).pred R' m'' v') →
          R ⊆ C_run →
          ∃ L : Finset Var, ∀ X ∉ L,
            Eval C_run m' (t'.openTy 0 S_syn)
              (interpExist (ρ.setTy X D S_syn hS_syn) (E.openTyVar 0 X)))) := by
  rw [interpShape]
  simp only [mkAllTypeDenot, existPostFrom_eq_interpExist]

/-- Unfolding lemma for `(interpShape (.allCapt B E) ρ).pred`. -/
theorem interpShape_allCapt_pred (B : CaptureBound Var) (E : ExistType Var) (ρ : SemEnv Var)
    (R : CaptureSet Var) (m : Memory Var) (v : Term Var) :
    (interpShape (.allCapt B E) ρ).pred R m v ↔ v.IsAns ∧ v.LC ∧
      ((∃ l, v = .var (.fvar l) ∧
        ∀ m' (D_sem D_syn : CaptureSet Var) (hD_syn : D_syn.LC) C_run,
          m'.subsumes m → interpBound ρ B D_sem → R ⊆ C_run →
          ∃ L : Finset Var, ∀ c ∉ L,
            Eval C_run m' (.capp (.fvar l) D_syn)
              (interpExist (ρ.setCapt c D_sem D_syn hD_syn) (E.openCaptVar 0 c)))
      ∨ (∃ B' t', v = .cabs B' t' ∧
        ∀ m' (D_sem D_syn : CaptureSet Var) (hD_syn : D_syn.LC) C_run,
          m'.subsumes m → interpBound ρ B D_sem → R ⊆ C_run →
          ∃ L : Finset Var, ∀ c ∉ L,
            Eval C_run m' (t'.openCapt 0 D_syn)
              (interpExist (ρ.setCapt c D_sem D_syn hD_syn) (E.openCaptVar 0 c)))) := by
  rw [interpShape]
  simp only [mkAllCaptDenot, existPostFrom_eq_interpExist]

/-! ### Helper Combinators for Cofinite Denotation Congruence -/

private theorem cofinite_iff_of_eq {α : Type u} {P Q : α → Prop}
    {S : Finset α} (heq : ∀ x ∉ S, P x ↔ Q x) :
    (∃ L : Finset α, ∀ x ∉ L, P x) ↔ (∃ L : Finset α, ∀ x ∉ L, Q x) := by
  classical
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨L ∪ S, fun x hx =>
      let ⟨h1, h2⟩ := not_or.mp (by simpa [Finset.mem_union] using hx)
      (heq x h2).mp (hL x h1)⟩
  · rintro ⟨L, hL⟩
    exact ⟨L ∪ S, fun x hx =>
      let ⟨h1, h2⟩ := not_or.mp (by simpa [Finset.mem_union] using hx)
      (heq x h2).mpr (hL x h1)⟩

private theorem interpExist_ex_eq {ρ₁ ρ₂ : SemEnv Var} {T₁ T₂ : CaptType Var}
    (hstep : ∀ D_sem Cₚ (hCₚ : Cₚ.LC), ∃ S : Finset Var, ∀ c ∉ S,
      interpCapt (ρ₁.setCapt c D_sem Cₚ hCₚ) (T₁.openCaptVar 0 c) =
        interpCapt (ρ₂.setCapt c D_sem Cₚ hCₚ) (T₂.openCaptVar 0 c)) :
    interpExist ρ₁ (.ex T₁) = interpExist ρ₂ (.ex T₂) := by
  funext e m
  apply propext
  simp only [interpExist]
  refine exists_congr fun Cₚ => exists_congr fun y => exists_congr fun D_sem =>
    exists_congr fun hCₚ => and_congr_right fun _ => ?_
  rcases hstep D_sem Cₚ hCₚ with ⟨S, hS⟩
  exact cofinite_iff_of_eq fun c hc => by rw [hS c hc]

private theorem allTerm_pred_eq {T₁ T₂ : CaptType Var} {E₁ E₂ : ExistType Var}
    {ρ₁ ρ₂ : SemEnv Var}
    (hdom : interpShape T₁.shape ρ₁ = interpShape T₂.shape ρ₂)
    (hCdom : ρ₁.evalCapt T₁.capt = ρ₂.evalCapt T₂.capt)
    (hcod : ∀ y R_y, ∃ S : Finset Var, ∀ x ∉ S,
      interpExist (ρ₁.setTm x y R_y) (E₁.openTmVar 0 x) =
        interpExist (ρ₂.setTm x y R_y) (E₂.openTmVar 0 x)) :
    interpShape (.allTerm T₁ E₁) ρ₁ = interpShape (.allTerm T₂ E₂) ρ₂ := by
  ext R m v
  simp only [interpShape_allTerm_pred, hdom, hCdom]
  refine and_congr_right fun _ => and_congr_right fun _ => or_congr ?_ ?_
  · refine exists_congr fun l => and_congr_right fun _ =>
      forall_congr' fun m' => forall_congr' fun y => forall_congr' fun R_y =>
      forall_congr' fun C_run => imp_congr_right fun _ => imp_congr_right fun _ =>
      imp_congr_right fun _ => imp_congr_right fun _ => ?_
    rcases hcod y R_y with ⟨S, hS⟩
    exact cofinite_iff_of_eq fun x hx => by rw [hS x hx]
  · refine exists_congr fun T' => exists_congr fun t' => and_congr_right fun _ =>
      forall_congr' fun m' => forall_congr' fun y => forall_congr' fun R_y =>
      forall_congr' fun C_run => imp_congr_right fun _ => imp_congr_right fun _ =>
      imp_congr_right fun _ => imp_congr_right fun _ => ?_
    rcases hcod y R_y with ⟨S, hS⟩
    exact cofinite_iff_of_eq fun x hx => by rw [hS x hx]

private theorem allType_pred_eq {S₁ S₂ : ShapeType Var} {E₁ E₂ : ExistType Var}
    {ρ₁ ρ₂ : SemEnv Var}
    (hbnd : interpShape S₁ ρ₁ = interpShape S₂ ρ₂)
    (hcod : ∀ D S_syn (hS_syn : S_syn.LC), ∃ S : Finset Var, ∀ X ∉ S,
      interpExist (ρ₁.setTy X D S_syn hS_syn) (E₁.openTyVar 0 X) =
        interpExist (ρ₂.setTy X D S_syn hS_syn) (E₂.openTyVar 0 X)) :
    interpShape (.allType S₁ E₁) ρ₁ = interpShape (.allType S₂ E₂) ρ₂ := by
  ext R m v
  simp only [interpShape_allType_pred, hbnd]
  refine and_congr_right fun _ => and_congr_right fun _ => or_congr ?_ ?_
  · refine exists_congr fun l => and_congr_right fun _ =>
      forall_congr' fun m' => forall_congr' fun D => forall_congr' fun S_syn =>
      forall_congr' fun hS_syn => forall_congr' fun C_run =>
      imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => ?_
    rcases hcod D S_syn hS_syn with ⟨S, hS⟩
    exact cofinite_iff_of_eq fun X hX => by rw [hS X hX]
  · refine exists_congr fun S' => exists_congr fun t' => and_congr_right fun _ =>
      forall_congr' fun m' => forall_congr' fun D => forall_congr' fun S_syn =>
      forall_congr' fun hS_syn => forall_congr' fun C_run =>
      imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => ?_
    rcases hcod D S_syn hS_syn with ⟨S, hS⟩
    exact cofinite_iff_of_eq fun X hX => by rw [hS X hX]

private theorem allCapt_pred_eq {B₁ B₂ : CaptureBound Var} {E₁ E₂ : ExistType Var}
    {ρ₁ ρ₂ : SemEnv Var}
    (hbnd : ∀ D_sem, interpBound ρ₁ B₁ D_sem ↔ interpBound ρ₂ B₂ D_sem)
    (hcod : ∀ D_sem D_syn (hD_syn : D_syn.LC), ∃ S : Finset Var, ∀ c ∉ S,
      interpExist (ρ₁.setCapt c D_sem D_syn hD_syn) (E₁.openCaptVar 0 c) =
        interpExist (ρ₂.setCapt c D_sem D_syn hD_syn) (E₂.openCaptVar 0 c)) :
    interpShape (.allCapt B₁ E₁) ρ₁ = interpShape (.allCapt B₂ E₂) ρ₂ := by
  ext R m v
  simp only [interpShape_allCapt_pred, hbnd]
  refine and_congr_right fun _ => and_congr_right fun _ => or_congr ?_ ?_
  · refine exists_congr fun l => and_congr_right fun _ =>
      forall_congr' fun m' => forall_congr' fun D_sem => forall_congr' fun D_syn =>
      forall_congr' fun hD_syn => forall_congr' fun C_run =>
      imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => ?_
    rcases hcod D_sem D_syn hD_syn with ⟨S, hS⟩
    exact cofinite_iff_of_eq fun c hc => by rw [hS c hc]
  · refine exists_congr fun B' => exists_congr fun t' => and_congr_right fun _ =>
      forall_congr' fun m' => forall_congr' fun D_sem => forall_congr' fun D_syn =>
      forall_congr' fun hD_syn => forall_congr' fun C_run =>
      imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => ?_
    rcases hcod D_sem D_syn hD_syn with ⟨S, hS⟩
    exact cofinite_iff_of_eq fun c hc => by rw [hS c hc]

/-! ### Agreement Lemmas for Type Denotations -/

private theorem interp_agree_aux (n : ℕ) :
    (∀ (S : ShapeType Var), S.size ≤ n → ∀ {ρ₁ ρ₂ : SemEnv Var},
      SemEnv.AgreeOn ρ₁ ρ₂ S.fvTm S.fvTy S.fvCapt → interpShape S ρ₁ = interpShape S ρ₂) ∧
    (∀ (E : ExistType Var), E.size ≤ n → ∀ {ρ₁ ρ₂ : SemEnv Var},
      SemEnv.AgreeOn ρ₁ ρ₂ E.fvTm E.fvTy E.fvCapt → interpExist ρ₁ E = interpExist ρ₂ E) := by
  induction n with
  | zero =>
    exact ⟨fun S h => absurd h (Nat.not_le_of_gt (shapeType_size_pos S)),
      fun E h => absurd h (Nat.not_le_of_gt (existType_size_pos E))⟩
  | succ n ih =>
    rcases ih with ⟨ihS, ihE⟩
    have hCapt : ∀ (T : CaptType Var), T.shape.size ≤ n → ∀ {ρ₁ ρ₂ : SemEnv Var},
        SemEnv.AgreeOn ρ₁ ρ₂ T.fvTm T.fvTy T.fvCapt → interpCapt ρ₁ T = interpCapt ρ₂ T := by
      intro T hTsz ρ₁ ρ₂ hag
      cases T with | mk Se Ce =>
      simp only [CaptType.fvTm, CaptType.fvTy, CaptType.fvCapt] at hag
      have hS := ihS Se hTsz
        (hag.mono Finset.subset_union_left Finset.Subset.rfl Finset.subset_union_left)
      have hC := SemEnv.evalCapt_agree
        (fun x hx => (hag.1 x (Finset.mem_union_right _ hx)).2)
        (fun c hc => hag.2.2 c (Finset.mem_union_right _ hc))
      funext e m; exact propext (by simp [interpCapt, hS, hC])
    refine ⟨?_, ?_⟩
    · intro S hle ρ₁ ρ₂ hag
      cases S with
      | top => rw [interpShape_top, interpShape_top]
      | bvar i => rw [interpShape_bvar, interpShape_bvar]
      | fvar X =>
        rw [interpShape_fvar, interpShape_fvar]
        exact hag.2.1 X (by simp)
      | allTerm T E =>
        cases T with | mk S_dom C_dom =>
        simp only [ShapeType.size, CaptType.size] at hle
        simp only [ShapeType.fvTm, ShapeType.fvTy, ShapeType.fvCapt, CaptType.fvTm,
          CaptType.fvTy, CaptType.fvCapt] at hag
        refine allTerm_pred_eq
          (ihS S_dom (by omega) (hag.mono
            (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
            Finset.subset_union_left
            (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)))
          (SemEnv.evalCapt_agree
            (fun x hx => (hag.1 x (Finset.mem_union_left _ (Finset.mem_union_right _ hx))).2)
            (fun c hc => hag.2.2 c (Finset.mem_union_left _ (Finset.mem_union_right _ hc))))
          fun y R_y => ⟨∅, fun x _ => ?_⟩
        have hagE := (hag.mono Finset.subset_union_right Finset.subset_union_right
          Finset.subset_union_right).setTm (x := x) (y := y) (R := R_y)
        exact ihE _ (by rw [ExistType.openTmVar_size]; omega) (hagE.mono
          (ExistType.fvTm_openTmVar_subset E 0 x)
          (ExistType.fvTy_openTmVar_eq E 0 x).subset
          (ExistType.fvCapt_openTmVar_eq E 0 x).subset)
      | allType S₁ E =>
        simp only [ShapeType.size] at hle
        simp only [ShapeType.fvTm, ShapeType.fvTy, ShapeType.fvCapt] at hag
        refine allType_pred_eq
          (ihS S₁ (by omega) (hag.mono Finset.subset_union_left Finset.subset_union_left
            Finset.subset_union_left))
          fun D S_syn hS_syn => ⟨∅, fun X _ => ?_⟩
        have hagE := (hag.mono Finset.subset_union_right Finset.subset_union_right
          Finset.subset_union_right).setTy (X := X) (D := D) hS_syn
        exact ihE _ (by rw [ExistType.openTyVar_size]; omega) (hagE.mono
          (by simpa using ExistType.fvTm_openTy_subset E (.fvar X) 0)
          (Finset.Subset.trans (ExistType.fvTy_openTy_subset E (.fvar X) 0)
            (fun Z hZ => by
              simp only [ShapeType.fvTy, Finset.mem_union, Finset.mem_singleton,
                Finset.mem_insert] at hZ ⊢
              exact hZ.symm))
          (by simpa using ExistType.fvCapt_openTy_subset E (.fvar X) 0))
      | allCapt B E =>
        simp only [ShapeType.size] at hle
        simp only [ShapeType.fvTm, ShapeType.fvTy, ShapeType.fvCapt] at hag
        refine allCapt_pred_eq
          (fun D_sem => interpBound_agree
            (fun x hx => (hag.1 x (Finset.mem_union_left _ hx)).2)
            (fun c hc => hag.2.2 c (Finset.mem_union_left _ hc)))
          fun D_sem D_syn hD_syn => ⟨∅, fun c _ => ?_⟩
        have hagE := (hag.mono Finset.subset_union_right Finset.Subset.rfl
          Finset.subset_union_right).setCapt (c := c) (D := D_sem) hD_syn
        have hcc : ({Capture.cvar c} : CaptureSet Var).fvCapt = {c} := by
          simp
        exact ihE _ (by rw [ExistType.openCapt_size]; omega) (hagE.mono
          (by simpa using
            ExistType.fvTm_openCapt_subset E {.cvar c} 0)
          (ExistType.fvTy_openCapt_eq E {.cvar c} 0).subset
          (Finset.Subset.trans (ExistType.fvCapt_openCapt_subset E {.cvar c} 0)
            (fun d hd => by
              rw [hcc] at hd
              simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hd ⊢
              exact hd.symm)))
    · intro E hle ρ₁ ρ₂ hag
      cases E with
      | ty T =>
        cases T with | mk Se Ce =>
        exact hCapt _
          (by change Se.size ≤ n; simp [ExistType.size, CaptType.size] at hle; omega) hag
      | ex T =>
        refine interpExist_ex_eq fun D_sem Cₚ hCₚ => ⟨∅, fun c _ => ?_⟩
        have hsz := captType_openCaptVar_shape_size_le hle c
        have hag' := hag.setCapt (c := c) (D := D_sem) hCₚ
        have hcc : ({Capture.cvar c} : CaptureSet Var).fvCapt = {c} := by
          simp
        exact hCapt _ hsz (hag'.mono
          (by
            change (T.openCapt 0 {.cvar c}).fvTm ⊆ T.fvTm
            simpa using
              CaptType.fvTm_openCapt_subset T {.cvar c} 0)
          (CaptType.fvTy_openCapt_eq T {.cvar c} 0).subset
          (Finset.Subset.trans (CaptType.fvCapt_openCapt_subset T {.cvar c} 0)
            (fun d hd => by
              rw [hcc] at hd
              simp only [ExistType.fvCapt, Finset.mem_union, Finset.mem_singleton,
                Finset.mem_insert] at hd ⊢
              exact hd.symm)))

/-- Semantic agreement lemma for `interpShape`. -/
theorem interpShape_agree {S : ShapeType Var} {ρ₁ ρ₂ : SemEnv Var}
    (h : SemEnv.AgreeOn ρ₁ ρ₂ S.fvTm S.fvTy S.fvCapt) :
    interpShape S ρ₁ = interpShape S ρ₂ :=
  (interp_agree_aux S.size).1 S le_rfl h

/-- Semantic agreement lemma for `interpCapt`. -/
theorem interpCapt_agree {T : CaptType Var} {ρ₁ ρ₂ : SemEnv Var}
    (h : SemEnv.AgreeOn ρ₁ ρ₂ T.fvTm T.fvTy T.fvCapt) :
    interpCapt ρ₁ T = interpCapt ρ₂ T := by
  cases T with | mk S C =>
  simp only [CaptType.fvTm, CaptType.fvTy, CaptType.fvCapt] at h
  have hS := interpShape_agree
    (h.mono Finset.subset_union_left Finset.Subset.rfl Finset.subset_union_left)
  have hC := SemEnv.evalCapt_agree
    (fun x hx => (h.1 x (Finset.mem_union_right _ hx)).2)
    (fun c hc => h.2.2 c (Finset.mem_union_right _ hc))
  funext e m; exact propext (by simp [interpCapt, hS, hC])

/-- Semantic agreement lemma for `interpExist`. -/
theorem interpExist_agree {E : ExistType Var} {ρ₁ ρ₂ : SemEnv Var}
    (h : SemEnv.AgreeOn ρ₁ ρ₂ E.fvTm E.fvTy E.fvCapt) :
    interpExist ρ₁ E = interpExist ρ₂ E :=
  (interp_agree_aux E.size).2 E le_rfl h

/-! ### Substitution Lemmas for Type Denotations -/

private theorem interp_substTmVar_aux (n : ℕ) :
    (∀ (S : ShapeType Var), S.size ≤ n → ∀ (ρ : SemEnv Var) (x y : Var),
      interpShape (S.substTmVar x y) ρ = interpShape S (ρ.setTm x (ρ.tm y) (ρ.tmCap y))) ∧
    (∀ (E : ExistType Var), E.size ≤ n → ∀ (ρ : SemEnv Var) (x y : Var),
      interpExist ρ (E.substTmVar x y) = interpExist (ρ.setTm x (ρ.tm y) (ρ.tmCap y)) E) := by
  induction n with
  | zero =>
    exact ⟨fun S h => absurd h (Nat.not_le_of_gt (shapeType_size_pos S)),
      fun E h => absurd h (Nat.not_le_of_gt (existType_size_pos E))⟩
  | succ n ih =>
    rcases ih with ⟨ihS, ihE⟩
    have hCapt : ∀ (T : CaptType Var), T.shape.size ≤ n → ∀ (ρ : SemEnv Var) (x y : Var),
        interpCapt ρ (T.substTmVar x y) = interpCapt (ρ.setTm x (ρ.tm y) (ρ.tmCap y)) T := by
      intro T hTsz ρ x y
      cases T with | mk Se Ce =>
      funext e m
      exact propext (by
        simp [interpCapt, SemEnv.evalCapt_substTmVar, ihS Se hTsz ρ x y])
    refine ⟨?_, ?_⟩
    · intro S hle ρ x y
      cases S with
      | top => simp [interpShape_top]
      | bvar i => simp [interpShape_bvar]
      | fvar X => simp [interpShape_fvar, SemEnv.setTm]
      | allTerm T E =>
        cases T with | mk S_dom C_dom =>
        simp only [ShapeType.size, CaptType.size] at hle
        refine allTerm_pred_eq (ihS S_dom (by omega) ρ x y) (SemEnv.evalCapt_substTmVar ρ C_dom x y)
          fun z R_z => ⟨{x, y}, fun w hw => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        have hE_eq : (E.substTmVar x y).openTmVar 0 w = (E.openTmVar 0 w).substTmVar x y := by
          simpa [hw.1] using (ExistType.substTmVar_openTmVar_comm E 0 x y w).symm
        rw [hE_eq, ihE _ (by rw [ExistType.openTmVar_size]; omega)]
        apply interpExist_agree
        refine ⟨fun u _ => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
        by_cases huw : u = w
        · subst huw; simp [SemEnv.setTm, Function.update, hw.1]
        · by_cases hux : u = x
          · subst hux; simp [SemEnv.setTm, Function.update, huw, Ne.symm hw.2]
          · simp [SemEnv.setTm, Function.update, huw, hux]
      | allType S₁ E =>
        simp only [ShapeType.size] at hle
        refine allType_pred_eq (ihS S₁ (by omega) ρ x y) fun D S_syn hS_syn => ⟨∅, fun X _ => ?_⟩
        have hE_eq : (E.substTmVar x y).openTyVar 0 X = (E.openTyVar 0 X).substTmVar x y := by
          simpa using
            (ExistType.substTmVar_openTy_comm E (.fvar X) 0 x y).symm
        rw [hE_eq, ihE _ (by rw [ExistType.openTyVar_size]; omega)]
        rfl
      | allCapt B E =>
        simp only [ShapeType.size] at hle
        refine allCapt_pred_eq
          (fun D_sem => by
            cases B with
            | star => rfl
            | set C => simp [interpBound, SemEnv.evalCapt_substTmVar])
          fun D_sem D_syn hD_syn => ⟨∅, fun c _ => ?_⟩
        have hE_eq : (E.substTmVar x y).openCaptVar 0 c = (E.openCaptVar 0 c).substTmVar x y := by
          simpa using
            (ExistType.substTmVar_openCapt_comm E {.cvar c} 0 x y).symm
        rw [hE_eq, ihE _ (by rw [ExistType.openCapt_size]; omega)]
        rfl
    · intro E hle ρ x y
      cases E with
      | ty T =>
        cases T with | mk Se Ce =>
        exact hCapt _ (by change Se.size ≤ n; simp [ExistType.size, CaptType.size] at hle; omega)
          ρ x y
      | ex T =>
        refine interpExist_ex_eq fun D_sem Cₚ hCₚ => ⟨∅, fun c _ => ?_⟩
        have hT_eq :
            (T.substTmVar x y).openCaptVar 0 c = (T.openCaptVar 0 c).substTmVar x y := by
          cases T with | mk Se Ce =>
          exact congrArg₂ CaptType.mk
            (by simpa using (ShapeType.substTmVar_openCapt_comm Se {.cvar c} 0 x y).symm)
            (by simpa using (CaptureSet.substTmVar_openCapt_comm Ce {.cvar c} 0 x y).symm)
        have hsz := captType_openCaptVar_shape_size_le hle c
        rw [hT_eq, hCapt _ hsz]
        rfl

/-- Term-variable substitution lemma for `interpShape`. -/
theorem interpShape_substTmVar (S : ShapeType Var) (ρ : SemEnv Var) (x y : Var) :
    interpShape (S.substTmVar x y) ρ = interpShape S (ρ.setTm x (ρ.tm y) (ρ.tmCap y)) :=
  (interp_substTmVar_aux S.size).1 S le_rfl ρ x y

/-- Term-variable substitution lemma for `interpExist`. -/
theorem interpExist_substTmVar (E : ExistType Var) (ρ : SemEnv Var) (x y : Var) :
    interpExist ρ (E.substTmVar x y) = interpExist (ρ.setTm x (ρ.tm y) (ρ.tmCap y)) E :=
  (interp_substTmVar_aux E.size).2 E le_rfl ρ x y

private theorem interp_substTy_aux (n : ℕ) :
    (∀ (S : ShapeType Var), S.size ≤ n → ∀ (ρ : SemEnv Var) (X : Var) (S₀ : ShapeType Var)
      (hS₀ : S₀.LC),
      interpShape (S.substTy X S₀) ρ = interpShape S (ρ.setTy X (interpShape S₀ ρ) S₀ hS₀)) ∧
    (∀ (E : ExistType Var), E.size ≤ n → ∀ (ρ : SemEnv Var) (X : Var) (S₀ : ShapeType Var)
      (hS₀ : S₀.LC),
      interpExist ρ (E.substTy X S₀) = interpExist (ρ.setTy X (interpShape S₀ ρ) S₀ hS₀) E) := by
  induction n with
  | zero =>
    exact ⟨fun S h => absurd h (Nat.not_le_of_gt (shapeType_size_pos S)),
      fun E h => absurd h (Nat.not_le_of_gt (existType_size_pos E))⟩
  | succ n ih =>
    rcases ih with ⟨ihS, ihE⟩
    have hCapt : ∀ (T : CaptType Var), T.shape.size ≤ n → ∀ (ρ : SemEnv Var) (X : Var)
        (S₀ : ShapeType Var) (hS₀ : S₀.LC),
        interpCapt ρ (T.substTy X S₀) = interpCapt (ρ.setTy X (interpShape S₀ ρ) S₀ hS₀) T := by
      intro T hTsz ρ X S₀ hS₀
      cases T with | mk Se Ce =>
      funext e m
      exact propext (by
        simp [interpCapt, ihS Se hTsz ρ X S₀ hS₀, SemEnv.evalCapt, SemEnv.setTy])
    refine ⟨?_, ?_⟩
    · intro S hle ρ X S₀ hS₀
      cases S with
      | top => simp [interpShape_top]
      | bvar i => simp [interpShape_bvar]
      | fvar Y =>
        by_cases hYX : Y = X
        · subst hYX; simp [interpShape_fvar, SemEnv.setTy, Function.update]
        · simp [hYX, interpShape_fvar, SemEnv.setTy, Function.update]
      | allTerm T E =>
        cases T with | mk S_dom C_dom =>
        simp only [ShapeType.size, CaptType.size] at hle
        refine allTerm_pred_eq (ihS S_dom (by omega) ρ X S₀ hS₀) rfl
          fun y R_y => ⟨S₀.fvTm, fun x hx => ?_⟩
        have hE_eq : (E.substTy X S₀).openTmVar 0 x = (E.openTmVar 0 x).substTy X S₀ :=
          (ExistType.substTy_openTmVar_comm E 0 X x hS₀).symm
        rw [hE_eq, ihE _ (by rw [ExistType.openTmVar_size]; omega) _ X S₀ hS₀]
        have hS₀_ag : interpShape S₀ (ρ.setTm x y R_y) = interpShape S₀ ρ := by
          apply interpShape_agree
          refine ⟨fun z hz => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
          have hzx : z ≠ x := fun heq => hx (heq ▸ hz)
          simp [SemEnv.setTm, Function.update, hzx]
        rw [hS₀_ag]; rfl
      | allType S₁ E =>
        simp only [ShapeType.size] at hle
        refine allType_pred_eq (ihS S₁ (by omega) ρ X S₀ hS₀)
          fun D S_syn hS_syn => ⟨insert X S₀.fvTy, fun Y hY => ?_⟩
        simp only [Finset.mem_insert, not_or] at hY
        have hE_eq : (E.substTy X S₀).openTyVar 0 Y = (E.openTyVar 0 Y).substTy X S₀ := by
          simpa [hY.1] using
            (ExistType.substTy_openTy_comm E (.fvar Y) 0 X hS₀).symm
        rw [hE_eq, ihE _ (by rw [ExistType.openTyVar_size]; omega) _ X S₀ hS₀]
        have hS₀_ag : interpShape S₀ (ρ.setTy Y D S_syn hS_syn) = interpShape S₀ ρ := by
          apply interpShape_agree
          refine ⟨fun _ _ => ⟨rfl, rfl⟩, fun Z hZ => ?_, fun _ _ => rfl⟩
          have hZY : Z ≠ Y := fun heq => hY.2 (heq ▸ hZ)
          simp [SemEnv.setTy, Function.update, hZY]
        rw [hS₀_ag]
        apply interpExist_agree
        refine ⟨fun _ _ => ⟨rfl, rfl⟩, fun Z _ => ?_, fun _ _ => rfl⟩
        by_cases hZY : Z = Y
        · subst hZY; simp [SemEnv.setTy, Function.update, hY.1]
        · by_cases hZX : Z = X
          · subst hZX; simp [SemEnv.setTy, Function.update, hZY]
          · simp [SemEnv.setTy, Function.update, hZY, hZX]
      | allCapt B E =>
        simp only [ShapeType.size] at hle
        refine allCapt_pred_eq
          (fun D_sem => by cases B <;> simp [interpBound, SemEnv.evalCapt, SemEnv.setTy])
          fun D_sem D_syn hD_syn => ⟨S₀.fvCapt, fun c hc => ?_⟩
        have hE_eq : (E.substTy X S₀).openCaptVar 0 c = (E.openCaptVar 0 c).substTy X S₀ := by
          simpa using
            (ExistType.substTy_openCapt_comm E {.cvar c} 0 X hS₀).symm
        rw [hE_eq, ihE _ (by rw [ExistType.openCapt_size]; omega) _ X S₀ hS₀]
        have hS₀_ag : interpShape S₀ (ρ.setCapt c D_sem D_syn hD_syn) = interpShape S₀ ρ := by
          apply interpShape_agree
          refine ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun d hd => ?_⟩
          have hdc : d ≠ c := fun heq => hc (heq ▸ hd)
          simp [SemEnv.setCapt, Function.update, hdc]
        rw [hS₀_ag]; rfl
    · intro E hle ρ X S₀ hS₀
      cases E with
      | ty T =>
        cases T with | mk Se Ce =>
        exact hCapt _ (by change Se.size ≤ n; simp [ExistType.size, CaptType.size] at hle; omega)
          ρ X S₀ hS₀
      | ex T =>
        refine interpExist_ex_eq fun D_sem Cₚ hCₚ => ⟨S₀.fvCapt, fun c hc => ?_⟩
        have hT_eq : (T.substTy X S₀).openCaptVar 0 c = (T.openCaptVar 0 c).substTy X S₀ := by
          cases T with | mk Se Ce =>
          exact congrArg₂ CaptType.mk
            (ShapeType.substTy_openCapt_comm Se {.cvar c} 0 X hS₀).symm rfl
        have hsz := captType_openCaptVar_shape_size_le hle c
        rw [hT_eq, hCapt _ hsz _ X S₀ hS₀]
        have hS₀_ag : interpShape S₀ (ρ.setCapt c D_sem Cₚ hCₚ) = interpShape S₀ ρ := by
          apply interpShape_agree
          refine ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun d hd => ?_⟩
          have hdc : d ≠ c := fun heq => hc (heq ▸ hd)
          simp [SemEnv.setCapt, Function.update, hdc]
        rw [hS₀_ag]; rfl

/-- Type-substitution lemma for `interpShape`. -/
theorem interpShape_substTy (S : ShapeType Var) (ρ : SemEnv Var) (X : Var)
    (S₀ : ShapeType Var) (hS₀ : S₀.LC) :
    interpShape (S.substTy X S₀) ρ = interpShape S (ρ.setTy X (interpShape S₀ ρ) S₀ hS₀) :=
  (interp_substTy_aux S.size).1 S le_rfl ρ X S₀ hS₀

/-- Type-substitution lemma for `interpExist`. -/
theorem interpExist_substTy (E : ExistType Var) (ρ : SemEnv Var) (X : Var)
    (S₀ : ShapeType Var) (hS₀ : S₀.LC) :
    interpExist ρ (E.substTy X S₀) = interpExist (ρ.setTy X (interpShape S₀ ρ) S₀ hS₀) E :=
  (interp_substTy_aux E.size).2 E le_rfl ρ X S₀ hS₀

private theorem interp_substCapt_aux (n : ℕ) :
    (∀ (S : ShapeType Var), S.size ≤ n → ∀ (ρ : SemEnv Var) (c : Var) (C₀ : CaptureSet Var)
      (hC₀ : C₀.LC),
      interpShape (S.substCapt c C₀) ρ =
        interpShape S (ρ.setCapt c (ρ.evalCapt C₀) C₀ hC₀)) ∧
    (∀ (E : ExistType Var), E.size ≤ n → ∀ (ρ : SemEnv Var) (c : Var) (C₀ : CaptureSet Var)
      (hC₀ : C₀.LC),
      interpExist ρ (E.substCapt c C₀) =
        interpExist (ρ.setCapt c (ρ.evalCapt C₀) C₀ hC₀) E) := by
  induction n with
  | zero =>
    exact ⟨fun S h => absurd h (Nat.not_le_of_gt (shapeType_size_pos S)),
      fun E h => absurd h (Nat.not_le_of_gt (existType_size_pos E))⟩
  | succ n ih =>
    rcases ih with ⟨ihS, ihE⟩
    have hCapt : ∀ (T : CaptType Var), T.shape.size ≤ n → ∀ (ρ : SemEnv Var) (c : Var)
        (C₀ : CaptureSet Var) (hC₀ : C₀.LC),
        interpCapt ρ (T.substCapt c C₀) =
          interpCapt (ρ.setCapt c (ρ.evalCapt C₀) C₀ hC₀) T := by
      intro T hTsz ρ c C₀ hC₀
      cases T with | mk Se Ce =>
      funext e m
      exact propext (by
        simp [interpCapt, SemEnv.evalCapt_substCapt _ _ _ _ hC₀, ihS Se hTsz ρ c C₀ hC₀])
    refine ⟨?_, ?_⟩
    · intro S hle ρ c C₀ hC₀
      cases S with
      | top => simp [interpShape_top]
      | bvar i => simp [interpShape_bvar]
      | fvar X => simp [interpShape_fvar, SemEnv.setCapt]
      | allTerm T E =>
        cases T with | mk S_dom C_dom =>
        simp only [ShapeType.size, CaptType.size] at hle
        refine allTerm_pred_eq (ihS S_dom (by omega) ρ c C₀ hC₀)
          (SemEnv.evalCapt_substCapt ρ C_dom C₀ c hC₀)
          fun y R_y => ⟨C₀.fvTm, fun x hx => ?_⟩
        have hE_eq : (E.substCapt c C₀).openTmVar 0 x = (E.openTmVar 0 x).substCapt c C₀ :=
          (ExistType.substCapt_openTmVar_comm E 0 c x hC₀).symm
        rw [hE_eq, ihE _ (by rw [ExistType.openTmVar_size]; omega) _ c C₀ hC₀]
        have hC₀_ag : (ρ.setTm x y R_y).evalCapt C₀ = ρ.evalCapt C₀ := by
          apply SemEnv.evalCapt_agree
          · intro z hz
            have hzx : z ≠ x := fun heq => hx (heq ▸ hz)
            simp [SemEnv.setTm, Function.update, hzx]
          · intro _ _; rfl
        rw [hC₀_ag]; rfl
      | allType S₁ E =>
        simp only [ShapeType.size] at hle
        refine allType_pred_eq (ihS S₁ (by omega) ρ c C₀ hC₀)
          fun D S_syn hS_syn => ⟨∅, fun X _ => ?_⟩
        have hE_eq : (E.substCapt c C₀).openTyVar 0 X = (E.openTyVar 0 X).substCapt c C₀ := by
          simpa using
            (ExistType.substCapt_openTy_comm E (.fvar X) 0 c C₀).symm
        rw [hE_eq, ihE _ (by rw [ExistType.openTyVar_size]; omega) _ c C₀ hC₀]
        rfl
      | allCapt B E =>
        simp only [ShapeType.size] at hle
        refine allCapt_pred_eq
          (fun D_sem => by
            cases B with
            | star => rfl
            | set C =>
              simp [interpBound, SemEnv.evalCapt_substCapt _ _ _ _ hC₀])
          fun D_sem D_syn hD_syn => ⟨insert c C₀.fvCapt, fun d hd => ?_⟩
        simp only [Finset.mem_insert, not_or] at hd
        have hE_eq : (E.substCapt c C₀).openCaptVar 0 d = (E.openCaptVar 0 d).substCapt c C₀ := by
          simpa [hd.1] using
            (ExistType.substCapt_openCapt_comm E {.cvar d} 0 c hC₀).symm
        rw [hE_eq, ihE _ (by rw [ExistType.openCapt_size]; omega) _ c C₀ hC₀]
        have hC₀_ag : (ρ.setCapt d D_sem D_syn hD_syn).evalCapt C₀ = ρ.evalCapt C₀ := by
          apply SemEnv.evalCapt_agree
          · intro _ _; rfl
          · intro e he
            have hed : e ≠ d := fun heq => hd.2 (heq ▸ he)
            simp [SemEnv.setCapt, Function.update, hed]
        rw [hC₀_ag]
        apply interpExist_agree
        refine ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun e _ => ?_⟩
        by_cases hed : e = d
        · subst hed; simp [SemEnv.setCapt, Function.update, hd.1]
        · by_cases hec : e = c
          · subst hec; simp [SemEnv.setCapt, Function.update, hed]
          · simp [SemEnv.setCapt, Function.update, hed, hec]
    · intro E hle ρ c C₀ hC₀
      cases E with
      | ty T =>
        cases T with | mk Se Ce =>
        exact hCapt _ (by change Se.size ≤ n; simp [ExistType.size, CaptType.size] at hle; omega)
          ρ c C₀ hC₀
      | ex T =>
        refine interpExist_ex_eq fun D_sem Cₚ hCₚ => ⟨insert c C₀.fvCapt, fun d hd => ?_⟩
        simp only [Finset.mem_insert, not_or] at hd
        have hT_eq : (T.substCapt c C₀).openCaptVar 0 d = (T.openCaptVar 0 d).substCapt c C₀ := by
          cases T with | mk Se Ce =>
          exact congrArg₂ CaptType.mk
            (by simpa [hd.1] using (ShapeType.substCapt_openCapt_comm Se {.cvar d} 0 c hC₀).symm)
            (by simpa [hd.1] using (CaptureSet.substCapt_openCapt_comm Ce {.cvar d} 0 c hC₀).symm)
        have hsz := captType_openCaptVar_shape_size_le hle d
        rw [hT_eq, hCapt _ hsz _ c C₀ hC₀]
        have hC₀_ag : (ρ.setCapt d D_sem Cₚ hCₚ).evalCapt C₀ = ρ.evalCapt C₀ := by
          apply SemEnv.evalCapt_agree
          · intro _ _; rfl
          · intro e he
            have hed : e ≠ d := fun heq => hd.2 (heq ▸ he)
            simp [SemEnv.setCapt, Function.update, hed]
        rw [hC₀_ag]
        apply interpCapt_agree
        refine ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun e _ => ?_⟩
        by_cases hed : e = d
        · subst hed; simp [SemEnv.setCapt, Function.update, hd.1]
        · by_cases hec : e = c
          · subst hec; simp [SemEnv.setCapt, Function.update, hed]
          · simp [SemEnv.setCapt, Function.update, hed, hec]

/-- Capture-substitution lemma for `interpShape`. -/
theorem interpShape_substCapt (S : ShapeType Var) (ρ : SemEnv Var) (c : Var)
    (C₀ : CaptureSet Var) (hC₀ : C₀.LC) :
    interpShape (S.substCapt c C₀) ρ =
      interpShape S (ρ.setCapt c (ρ.evalCapt C₀) C₀ hC₀) :=
  (interp_substCapt_aux S.size).1 S le_rfl ρ c C₀ hC₀

/-- Capture-substitution lemma for `interpCapt`. -/
theorem interpCapt_substCapt (T : CaptType Var) (ρ : SemEnv Var) (c : Var)
    (C₀ : CaptureSet Var) (hC₀ : C₀.LC) :
    interpCapt ρ (T.substCapt c C₀) =
      interpCapt (ρ.setCapt c (ρ.evalCapt C₀) C₀ hC₀) T := by
  cases T with | mk S C =>
  funext e m
  exact propext (by
    simp [interpCapt, interpShape_substCapt _ _ _ _ hC₀, SemEnv.evalCapt_substCapt _ _ _ _ hC₀])

/-- Capture-substitution lemma for `interpExist`. -/
theorem interpExist_substCapt (E : ExistType Var) (ρ : SemEnv Var) (c : Var)
    (C₀ : CaptureSet Var) (hC₀ : C₀.LC) :
    interpExist ρ (E.substCapt c C₀) =
      interpExist (ρ.setCapt c (ρ.evalCapt C₀) C₀ hC₀) E :=
  (interp_substCapt_aux E.size).2 E le_rfl ρ c C₀ hC₀

end Papers.arxiv_2601_03768
