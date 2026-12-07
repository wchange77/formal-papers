module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Kent, Ugur Y. Yavuz, Siddhartha
   Jayanti, Stephanie Balzer, Guy Blelloch, "Mechanized Metatheory of Forward Reasoning for
   End-to-End Linearizability Proofs", arXiv:2509.06872, https://arxiv.org/abs/2509.06872.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06872.Model

/-!
# Metaconfiguration Tracking Technique and Adequacy Metatheory

This module formalizes Section 4 of Kent, Yavuz, Jayanti, Balzer, and
Blelloch (`arXiv:2509.06872`): metaconfigurations, the multistep linearization relation `δ*`,
the tracker transition operators `linearizePending`, `evolveInv`, `evolveRet`, and `evolve`,
augmented configurations and runs, the embedding/projection isomorphism between implementation
runs and augmented runs, and the soundness, completeness, and adequacy theorems.

## Main definitions

* `Papers.arxiv_2509_06872.MetaConfig` — set of atomic configurations represented as a binary
  predicate on `(σ, f)`.
* `Papers.arxiv_2509_06872.Multistep` — multistep pending-operation linearization relation `δ*`.
* `Papers.arxiv_2509_06872.linearizePending`, `Papers.arxiv_2509_06872.evolveInv`,
  `Papers.arxiv_2509_06872.evolveRet`, and `Papers.arxiv_2509_06872.evolve` — tracker update
  operators.
* `Papers.arxiv_2509_06872.AugConfig`, `Papers.arxiv_2509_06872.initialTracker`,
  `Papers.arxiv_2509_06872.AugStep`, and `Papers.arxiv_2509_06872.WFAug` — augmented
  configurations and well-formed augmented runs.
* `Papers.arxiv_2509_06872.embed` and `Papers.arxiv_2509_06872.project` — mutually inverse
  maps between implementation runs and augmented runs.

## Main results

* `Papers.arxiv_2509_06872.soundness` (Lemma `\label{lem:soundness}`) — every atomic
  configuration in the final tracker of a well-formed augmented run is the final configuration of
  some linearization of that run.
* `Papers.arxiv_2509_06872.completeness` (Lemma `\label{lem:completeness}`) — the final
  configuration of every linearization of a well-formed augmented run belongs to its final
  tracker.
* `Papers.arxiv_2509_06872.adequacy` (Theorem `Adequacy`) — an implementation is linearizable
  if and only if the final tracker of every well-formed augmented run is inhabited.
-/

public section

namespace Papers.arxiv_2509_06872

universe u v w v₁ w₁ v₂ w₂ r s t

/-! ### Metaconfigurations and Multistep Linearization (§4) -/

/-- A metaconfiguration is a set of atomic configurations `(σ, f)` represented as a relation
`ObjState Proc ω → (Proc → Status Proc ω) → Prop` (`meta_configuration` in `main.tex`, §4). -/
abbrev MetaConfig (Proc : Type u) {Obj : Type t} [Object.{u, v, w, t} Proc Obj] (ω : Obj) :=
  ObjState Proc ω → (Proc → Status Proc ω) → Prop

/-- Multistep linearization relation `δ*`: `Multistep σ f πs σ' f'` holds when atomic
configuration `(σ', f')` is obtained from `(σ, f)` by linearizing the sequence of pending
processes `πs` (`main.tex`, §4). -/
inductive Multistep {Proc : Type u} {Obj : Type t} [Object.{u, v, w, t} Proc Obj] {ω : Obj} :
    ObjState Proc ω → (Proc → Status Proc ω) → List Proc →
    ObjState Proc ω → (Proc → Status Proc ω) → Prop where
  /-- Linearizing zero processes leaves the atomic configuration unchanged. -/
  | nil (σ : ObjState Proc ω) (f : Proc → Status Proc ω) :
      Multistep σ f [] σ f
  /-- Linearizing one additional pending process `π` after `πs`. -/
  | snoc {σ σ' σ'' : ObjState Proc ω} {f f' f'' : Proc → Status Proc ω}
      {πs : List Proc} {π : Proc} {op : ObjOp Proc ω} {arg res : Val} :
      Multistep σ f πs σ' f' →
      f' π = .pending op arg →
      objDelta ω σ' π op arg σ'' res →
      IsUpdate f' π (.linearized res) f'' →
      Multistep σ f (πs ++ [π]) σ'' f''

/-- A single pending process linearization is a one-element `Multistep`. -/
theorem Multistep.single {Proc : Type u} {Obj : Type t} [Object.{u, v, w, t} Proc Obj] {ω : Obj}
    {σ σ' : ObjState Proc ω} {f f' : Proc → Status Proc ω}
    {π : Proc} {op : ObjOp Proc ω} {arg res : Val}
    (hpend : f π = .pending op arg)
    (hdelta : objDelta ω σ π op arg σ' res)
    (hupd : IsUpdate f π (.linearized res) f') :
    Multistep (ω := ω) σ f [π] σ' f' :=
  Multistep.snoc (Multistep.nil σ f) hpend hdelta hupd

/-- Sequential composition (transitivity) of `Multistep` linearizations. -/
theorem Multistep.trans {Proc : Type u} {Obj : Type t} [Object.{u, v, w, t} Proc Obj] {ω : Obj}
    {σ₁ σ₂ σ₃ : ObjState Proc ω} {f₁ f₂ f₃ : Proc → Status Proc ω}
    {πs₁ πs₂ : List Proc}
    (h₁ : Multistep (ω := ω) σ₁ f₁ πs₁ σ₂ f₂)
    (h₂ : Multistep (ω := ω) σ₂ f₂ πs₂ σ₃ f₃) :
    Multistep (ω := ω) σ₁ f₁ (πs₁ ++ πs₂) σ₃ f₃ := by
  induction h₂ with
  | nil =>
    simpa using h₁
  | snoc _ hpend hdelta hupd ih =>
    rw [← List.append_assoc]
    exact Multistep.snoc (ih h₁) hpend hdelta hupd

/-! ### Tracker Evolution Operators (§4) -/

/-- Close a metaconfiguration under linearizing any finite sequence of pending operations
(`linearize_pending` in `main.tex`, §4). -/
def linearizePending {Proc : Type u} {Obj : Type t} [Object.{u, v, w, t} Proc Obj] {ω : Obj}
    (C : MetaConfig Proc ω) : MetaConfig Proc ω :=
  fun σ' f' ↦ ∃ σ f πs, C σ f ∧ Multistep (ω := ω) σ f πs σ' f'

/-- Characterization of membership in `linearizePending C`. -/
theorem linearizePending_iff {Proc : Type u} {Obj : Type t} [Object.{u, v, w, t} Proc Obj]
    {ω : Obj} {C : MetaConfig Proc ω} {σ' : ObjState Proc ω} {f' : Proc → Status Proc ω} :
    linearizePending C σ' f' ↔ ∃ σ f πs, C σ f ∧ Multistep (ω := ω) σ f πs σ' f' :=
  Iff.rfl

/-- Every atomic configuration in `C` remains in `linearizePending C`. -/
theorem mem_linearizePending_of_mem {Proc : Type u} {Obj : Type t} [Object.{u, v, w, t} Proc Obj]
    {ω : Obj} {C : MetaConfig Proc ω} {σ : ObjState Proc ω} {f : Proc → Status Proc ω}
    (h : C σ f) : linearizePending C σ f :=
  ⟨σ, f, [], h, Multistep.nil σ f⟩

/-- `linearizePending C` is closed under multistep linearizations. -/
theorem linearizePending_multistep {Proc : Type u} {Obj : Type t} [Object.{u, v, w, t} Proc Obj]
    {ω : Obj} {C : MetaConfig Proc ω}
    {σ σ' : ObjState Proc ω} {f f' : Proc → Status Proc ω} {πs : List Proc}
    (h : linearizePending C σ f) (hms : Multistep (ω := ω) σ f πs σ' f') :
    linearizePending C σ' f' := by
  rcases h with ⟨σ₀, f₀, πs₀, h₀, hms₀⟩
  exact ⟨σ₀, f₀, πs₀ ++ πs, h₀, hms₀.trans hms⟩

/-- `linearizePending C` is closed under a single pending linearization step. -/
theorem linearizePending_snoc {Proc : Type u} {Obj : Type t} [Object.{u, v, w, t} Proc Obj]
    {ω : Obj} {C : MetaConfig Proc ω}
    {σ σ' : ObjState Proc ω} {f f' : Proc → Status Proc ω}
    {π : Proc} {op : ObjOp Proc ω} {arg res : Val}
    (h : linearizePending C σ f)
    (hpend : f π = .pending op arg)
    (hdelta : objDelta ω σ π op arg σ' res)
    (hupd : IsUpdate f π (.linearized res) f') :
    linearizePending C σ' f' :=
  linearizePending_multistep h (Multistep.single hpend hdelta hupd)

/-- Monotonicity of `linearizePending`. -/
theorem linearizePending_mono {Proc : Type u} {Obj : Type t} [Object.{u, v, w, t} Proc Obj]
    {ω : Obj} {C₁ C₂ : MetaConfig Proc ω}
    (hsub : ∀ σ f, C₁ σ f → C₂ σ f) {σ : ObjState Proc ω} {f : Proc → Status Proc ω}
    (h : linearizePending C₁ σ f) :
    linearizePending C₂ σ f := by
  rcases h with ⟨σ₀, f₀, πs, h₀, hms⟩
  exact ⟨σ₀, f₀, πs, hsub σ₀ f₀ h₀, hms⟩

/-- Update a metaconfiguration upon process `π` invoking `op(arg)` (`evolve_inv` in
`main.tex`, §4). -/
def evolveInv {Proc : Type u} {Obj : Type t} [Object.{u, v, w, t} Proc Obj] {ω : Obj}
    (π : Proc) (op : ObjOp Proc ω) (arg : Val) (C : MetaConfig Proc ω) : MetaConfig Proc ω :=
  fun σ f' ↦ ∃ f, C σ f ∧ f π = .idle ∧ IsUpdate f π (.pending op arg) f'

/-- Characterization of membership in `evolveInv`. -/
theorem evolveInv_iff {Proc : Type u} {Obj : Type t} [Object.{u, v, w, t} Proc Obj] {ω : Obj}
    {π : Proc} {op : ObjOp Proc ω} {arg : Val} {C : MetaConfig Proc ω}
    {σ : ObjState Proc ω} {f' : Proc → Status Proc ω} :
    evolveInv π op arg C σ f' ↔
      ∃ f, C σ f ∧ f π = .idle ∧ IsUpdate f π (.pending op arg) f' :=
  Iff.rfl

/-- Update a metaconfiguration upon process `π` returning value `v` (`evolve_ret` in
`main.tex`, §4). -/
def evolveRet {Proc : Type u} {Obj : Type t} [Object.{u, v, w, t} Proc Obj] {ω : Obj}
    (π : Proc) (v : Val) (C : MetaConfig Proc ω) : MetaConfig Proc ω :=
  fun σ f' ↦ ∃ f, C σ f ∧ f π = .linearized v ∧ IsUpdate f π .idle f'

/-- Characterization of membership in `evolveRet`. -/
theorem evolveRet_iff {Proc : Type u} {Obj : Type t} [Object.{u, v, w, t} Proc Obj] {ω : Obj}
    {π : Proc} {v : Val} {C : MetaConfig Proc ω}
    {σ : ObjState Proc ω} {f' : Proc → Status Proc ω} :
    evolveRet π v C σ f' ↔
      ∃ f, C σ f ∧ f π = .linearized v ∧ IsUpdate f π .idle f' :=
  Iff.rfl

/-- Metaconfiguration transition function `evolve π l C` upon process `π` executing line `l`
(`evolve` in `main.tex`, §4). -/
@[expose]
def evolve {Proc : Type u} {Obj : Type t} [Object.{u, v, w, t} Proc Obj] {ω : Obj}
    (π : Proc) (l : Line Proc ω) (C : MetaConfig Proc ω) : MetaConfig Proc ω :=
  match l with
  | .invoke op arg => linearizePending (evolveInv π op arg C)
  | .intermediate => linearizePending C
  | .response v => linearizePending (evolveRet π v C)

@[simp]
theorem evolve_invoke {Proc : Type u} {Obj : Type t} [Object.{u, v, w, t} Proc Obj] {ω : Obj}
    (π : Proc) (op : ObjOp Proc ω) (arg : Val) (C : MetaConfig Proc ω) :
    evolve π (.invoke op arg) C = linearizePending (evolveInv π op arg C) :=
  rfl

@[simp]
theorem evolve_intermediate {Proc : Type u} {Obj : Type t} [Object.{u, v, w, t} Proc Obj] {ω : Obj}
    (π : Proc) (C : MetaConfig Proc ω) :
    evolve π .intermediate C = linearizePending C :=
  rfl

@[simp]
theorem evolve_response {Proc : Type u} {Obj : Type t} [Object.{u, v, w, t} Proc Obj] {ω : Obj}
    (π : Proc) (v : Val) (C : MetaConfig Proc ω) :
    evolve π (.response v) C = linearizePending (evolveRet π v C) :=
  rfl

/-! ### Augmented Configurations and Runs (§4.1) -/

/-- Augmented configuration pairing a concrete implementation configuration with its
metaconfiguration tracker (`configuration` in `main.tex`, §4.1). -/
@[ext]
structure AugConfig (Proc : Type u) (BaseObj : Type r) {Obj : Type t} (Var : Type s)
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] (ω : Obj) where
  /-- Concrete base configuration of the implementation. -/
  base : ImplConfig Proc BaseObj Var ω
  /-- Ghost metaconfiguration tracking all valid linearizations so far. -/
  tracker : MetaConfig Proc ω

/-- Initial tracker containing only the initial atomic configuration `(σ₀, fun _ ↦ .idle)`
(`main.tex`, §4.1). -/
def initialTracker {Proc : Type u} {Obj : Type t} [Object.{u, v, w, t} Proc Obj] {ω : Obj}
    (σ₀ : ObjState Proc ω) : MetaConfig Proc ω :=
  fun σ f ↦ σ = σ₀ ∧ f = fun _ ↦ .idle

/-- Characterization of membership in `initialTracker`. -/
theorem initialTracker_iff {Proc : Type u} {Obj : Type t} [Object.{u, v, w, t} Proc Obj] {ω : Obj}
    {σ₀ σ : ObjState Proc ω} {f : Proc → Status Proc ω} :
    initialTracker (ω := ω) σ₀ σ f ↔ σ = σ₀ ∧ f = fun _ ↦ .idle :=
  Iff.rfl

/-- The initial atomic configuration belongs to `initialTracker σ₀`. -/
theorem initialTracker_self {Proc : Type u} {Obj : Type t} [Object.{u, v, w, t} Proc Obj] {ω : Obj}
    (σ₀ : ObjState Proc ω) :
    initialTracker (ω := ω) σ₀ σ₀ (fun _ ↦ .idle) :=
  ⟨rfl, rfl⟩

/-- Initial augmented configuration of an implementation (`main.tex`, §4.1). -/
@[expose]
def initialAugConfig {Proc : Type u} {BaseObj : Type r} {Obj : Type t} {Var : Type s}
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    (impl : Implementation Proc BaseObj Var ω) : AugConfig Proc BaseObj Var ω where
  base := impl.initialConfig
  tracker := initialTracker impl.initialState

@[simp]
theorem initialAugConfig_base {Proc : Type u} {BaseObj : Type r} {Obj : Type t} {Var : Type s}
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    (impl : Implementation Proc BaseObj Var ω) :
    (initialAugConfig impl).base = impl.initialConfig :=
  rfl

@[simp]
theorem initialAugConfig_tracker {Proc : Type u} {BaseObj : Type r} {Obj : Type t} {Var : Type s}
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    (impl : Implementation Proc BaseObj Var ω) :
    (initialAugConfig impl).tracker = initialTracker impl.initialState :=
  rfl

/-- Small-step semantics for augmented configurations (`main.tex`, §4.1): the base
configuration steps via `ImplStep impl` and the tracker deterministically evolves via `evolve`. -/
def AugStep {Proc : Type u} {BaseObj : Type r} {Obj : Type t} {Var : Type s}
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    (impl : Implementation Proc BaseObj Var ω)
    (c : AugConfig Proc BaseObj Var ω) (π : Proc) (l : Line Proc ω)
    (c' : AugConfig Proc BaseObj Var ω) : Prop :=
  ImplStep impl c.base π l c'.base ∧ c'.tracker = evolve π l c.tracker

/-- Characterization of `AugStep`. -/
theorem augStep_iff {Proc : Type u} {BaseObj : Type r} {Obj : Type t} {Var : Type s}
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    {impl : Implementation Proc BaseObj Var ω}
    {c c' : AugConfig Proc BaseObj Var ω} {π : Proc} {l : Line Proc ω} :
    AugStep impl c π l c' ↔ ImplStep impl c.base π l c'.base ∧ c'.tracker = evolve π l c.tracker :=
  Iff.rfl

/-- Well-formed augmented runs of an implementation (`WF_aug` in `main.tex`, §4.1). -/
abbrev WFAug {Proc : Type u} {BaseObj : Type r} {Obj : Type t} {Var : Type s}
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    (impl : Implementation Proc BaseObj Var ω) :
    Run (AugConfig Proc BaseObj Var ω) Proc ω → Prop :=
  WellFormedRun (initialAugConfig impl) (AugStep impl)

/-! ### Embedding and Projection Between Implementation and Augmented Runs (§4.1) -/

/-- Embed an implementation run into an augmented run by deterministically attaching the
tracker ghost state at each step (`embed` in `main.tex`, §4.1). -/
@[expose]
def embed {Proc : Type u} {BaseObj : Type r} {Obj : Type t} {Var : Type s}
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    (impl : Implementation Proc BaseObj Var ω) :
    Run (ImplConfig Proc BaseObj Var ω) Proc ω → Run (AugConfig Proc BaseObj Var ω) Proc ω
  | .initial c => .initial ⟨c, initialTracker impl.initialState⟩
  | .step r π l c =>
      let r' := embed impl r
      .step r' π l ⟨c, evolve π l r'.final.tracker⟩

/-- Project an augmented run back to an implementation run by erasing the tracker ghost state
(`project` in `main.tex`, §4.1). -/
@[expose]
def project {Proc : Type u} {BaseObj : Type r} {Obj : Type t} {Var : Type s}
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj} :
    Run (AugConfig Proc BaseObj Var ω) Proc ω → Run (ImplConfig Proc BaseObj Var ω) Proc ω
  | .initial c => .initial c.base
  | .step r π l c => .step (project r) π l c.base

@[simp]
theorem embed_initial {Proc : Type u} {BaseObj : Type r} {Obj : Type t} {Var : Type s}
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    (impl : Implementation Proc BaseObj Var ω) (c : ImplConfig Proc BaseObj Var ω) :
    embed impl (.initial c) = .initial ⟨c, initialTracker impl.initialState⟩ :=
  rfl

@[simp]
theorem embed_step {Proc : Type u} {BaseObj : Type r} {Obj : Type t} {Var : Type s}
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    (impl : Implementation Proc BaseObj Var ω)
    (r : Run (ImplConfig Proc BaseObj Var ω) Proc ω) (π : Proc) (l : Line Proc ω)
    (c : ImplConfig Proc BaseObj Var ω) :
    embed impl (.step r π l c) =
      .step (embed impl r) π l ⟨c, evolve π l (embed impl r).final.tracker⟩ :=
  rfl

@[simp]
theorem project_initial {Proc : Type u} {BaseObj : Type r} {Obj : Type t} {Var : Type s}
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    (c : AugConfig Proc BaseObj Var ω) :
    project (.initial c) = .initial c.base :=
  rfl

@[simp]
theorem project_step {Proc : Type u} {BaseObj : Type r} {Obj : Type t} {Var : Type s}
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    (r : Run (AugConfig Proc BaseObj Var ω) Proc ω) (π : Proc) (l : Line Proc ω)
    (c : AugConfig Proc BaseObj Var ω) :
    project (.step r π l c) = .step (project r) π l c.base :=
  rfl

/-- The base component of the final configuration of `embed impl r` is `r.final`. -/
@[simp]
theorem embed_final_base {Proc : Type u} {BaseObj : Type r} {Obj : Type t} {Var : Type s}
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    (impl : Implementation Proc BaseObj Var ω)
    (r : Run (ImplConfig Proc BaseObj Var ω) Proc ω) :
    (embed impl r).final.base = r.final := by
  cases r <;> rfl

/-- The final configuration of `project r` is the base component of `r.final`. -/
@[simp]
theorem project_final {Proc : Type u} {BaseObj : Type r} {Obj : Type t} {Var : Type s}
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    (r : Run (AugConfig Proc BaseObj Var ω) Proc ω) :
    (project r).final = r.final.base := by
  cases r <;> rfl

/-- Embedding preserves observable behavior. -/
@[simp]
theorem embed_behavior {Proc : Type u} {BaseObj : Type r} {Obj : Type t} {Var : Type s}
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    (impl : Implementation Proc BaseObj Var ω)
    (r : Run (ImplConfig Proc BaseObj Var ω) Proc ω) :
    (embed impl r).behavior = r.behavior := by
  induction r with
  | initial _ => rfl
  | step _ _ l _ ih =>
    cases l <;> simp [ih]

/-- Projection preserves observable behavior. -/
@[simp]
theorem project_behavior {Proc : Type u} {BaseObj : Type r} {Obj : Type t} {Var : Type s}
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    (r : Run (AugConfig Proc BaseObj Var ω) Proc ω) :
    (project r).behavior = r.behavior := by
  induction r with
  | initial _ => rfl
  | step _ _ l _ ih =>
    cases l <;> simp [ih]

/-- Projecting an embedded implementation run recovers the original run. -/
theorem project_embed {Proc : Type u} {BaseObj : Type r} {Obj : Type t} {Var : Type s}
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    (impl : Implementation Proc BaseObj Var ω)
    (r : Run (ImplConfig Proc BaseObj Var ω) Proc ω) :
    project (embed impl r) = r := by
  induction r with
  | initial _ => rfl
  | step _ _ _ _ ih =>
    simp [ih]

/-- Embedding the projection of a well-formed augmented run recovers the original run. -/
theorem embed_project_of_wfAug {Proc : Type u} {BaseObj : Type r} {Obj : Type t} {Var : Type s}
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    {impl : Implementation Proc BaseObj Var ω}
    {r : Run (AugConfig Proc BaseObj Var ω) Proc ω} (hr : WFAug impl r) :
    embed impl (project r) = r := by
  induction hr with
  | initial => rfl
  | step _ hstep ih =>
    rcases hstep with ⟨_, htrk⟩
    simp only [project_step, embed_step, ih, ← htrk]

/-- Embedding preserves well-formedness (`WF_impl → WF_aug`). -/
theorem wfAug_embed {Proc : Type u} {BaseObj : Type r} {Obj : Type t} {Var : Type s}
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    {impl : Implementation Proc BaseObj Var ω}
    {r : Run (ImplConfig Proc BaseObj Var ω) Proc ω} (hr : WFImpl impl r) :
    WFAug impl (embed impl r) := by
  induction hr with
  | initial => exact .initial
  | step _ hstep ih =>
    exact .step ih ⟨by simpa using hstep, rfl⟩

/-- Projection preserves well-formedness (`WF_aug → WF_impl`). -/
theorem wfImpl_project {Proc : Type u} {BaseObj : Type r} {Obj : Type t} {Var : Type s}
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    {impl : Implementation Proc BaseObj Var ω}
    {r : Run (AugConfig Proc BaseObj Var ω) Proc ω} (hr : WFAug impl r) :
    WFImpl impl (project r) := by
  induction hr with
  | initial => exact .initial
  | step _ hstep ih =>
    exact .step ih (by simpa using hstep.1)

/-! ### Soundness, Completeness, and Adequacy Metatheory (§4.1) -/

/-- Extending a well-formed atomic run along a `Multistep` linearization preserves well-formedness
and observable behavior while advancing the final atomic configuration. -/
private theorem multistep_extends_atomic {Proc : Type u} {Obj : Type t}
    [Object.{u, v, w, t} Proc Obj] {ω : Obj}
    {σ₀ σ σ' : ObjState Proc ω} {f f' : Proc → Status Proc ω} {πs : List Proc}
    {rAtomic : Run (AtomicConfig Proc ω) Proc ω}
    (hat : WFAtomic (ω := ω) σ₀ rAtomic)
    (hfin : rAtomic.final = ⟨σ, f⟩)
    (hms : Multistep (ω := ω) σ f πs σ' f') :
    ∃ rAtomic',
      WFAtomic (ω := ω) σ₀ rAtomic' ∧
      rAtomic'.behavior = rAtomic.behavior ∧
      rAtomic'.final = ⟨σ', f'⟩ := by
  induction hms with
  | nil =>
    exact ⟨rAtomic, hat, rfl, hfin⟩
  | snoc _ hpend hdelta hupd ih =>
    rcases ih hfin with ⟨rMid, hatMid, hbehMid, hfinMid⟩
    have hstep := AtomicStep.linearize (c := ⟨_, _⟩) (c' := ⟨_, _⟩) hpend hdelta hupd
    rw [← hfinMid] at hstep
    exact ⟨.step rMid _ .intermediate _, .step hatMid hstep, by simp [hbehMid], rfl⟩

/-- **Lemma (Soundness)** (`\label{lem:soundness}`, `main.tex:877–879`):
for every well-formed augmented run `r` and every atomic configuration `(σ, f)` contained in the
tracker of `r.final`, `(σ, f)` is the final configuration of some linearization of `r`. -/
theorem soundness {Proc : Type u} {BaseObj : Type r} {Obj : Type t} {Var : Type s}
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    (impl : Implementation Proc BaseObj Var ω)
    {r : Run (AugConfig Proc BaseObj Var ω) Proc ω} (hr : WFAug impl r)
    {σ : ObjState Proc ω} {f : Proc → Status Proc ω}
    (hmem : r.final.tracker σ f) :
    ∃ rAtomic : Run (AtomicConfig Proc ω) Proc ω,
      IsLinearization impl.initialState r rAtomic ∧ rAtomic.final = ⟨σ, f⟩ := by
  induction hr generalizing σ f with
  | initial =>
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨.initial (initialAtomicConfig impl.initialState),
      isLinearization_iff.mpr ⟨.initial, rfl⟩, rfl⟩
  | @step r' π l c _ hstep ih =>
    simp only [Run.final_step] at hmem
    rw [hstep.2] at hmem
    cases l with
    | invoke op arg =>
      rcases hmem with ⟨σ₁, f₁, πs, ⟨f₀, hmem₀, hidle, hupd⟩, hms⟩
      rcases ih hmem₀ with ⟨r₀, hlin₀, hfin₀⟩
      rcases isLinearization_iff.mp hlin₀ with ⟨hat₀, hbeh₀⟩
      have hat₁ : WFAtomic impl.initialState
          (.step r₀ π (.invoke op arg) ⟨σ₁, f₁⟩) := by
        refine .step hat₀ ?_
        rw [hfin₀]
        exact .invoke hidle rfl hupd
      rcases multistep_extends_atomic hat₁ rfl hms with ⟨rAtomic, hat, hbeh, hfin⟩
      exact ⟨rAtomic, isLinearization_iff.mpr ⟨hat, by simp [hbeh, hbeh₀]⟩, hfin⟩
    | intermediate =>
      rcases hmem with ⟨σ₁, f₁, πs, hmem₁, hms⟩
      rcases ih hmem₁ with ⟨r₀, hlin₀, hfin₀⟩
      rcases isLinearization_iff.mp hlin₀ with ⟨hat₀, hbeh₀⟩
      rcases multistep_extends_atomic hat₀ hfin₀ hms with ⟨rAtomic, hat, hbeh, hfin⟩
      exact ⟨rAtomic, isLinearization_iff.mpr ⟨hat, by simp [hbeh, hbeh₀]⟩, hfin⟩
    | response v =>
      rcases hmem with ⟨σ₁, f₁, πs, ⟨f₀, hmem₀, hlin, hupd⟩, hms⟩
      rcases ih hmem₀ with ⟨r₀, hlin₀, hfin₀⟩
      rcases isLinearization_iff.mp hlin₀ with ⟨hat₀, hbeh₀⟩
      have hat₁ : WFAtomic impl.initialState
          (.step r₀ π (.response v) ⟨σ₁, f₁⟩) := by
        refine .step hat₀ ?_
        rw [hfin₀]
        exact .response hlin rfl hupd
      rcases multistep_extends_atomic hat₁ rfl hms with ⟨rAtomic, hat, hbeh, hfin⟩
      exact ⟨rAtomic, isLinearization_iff.mpr ⟨hat, by simp [hbeh, hbeh₀]⟩, hfin⟩

/-- Any well-formed atomic run with empty observable behavior remains at the initial atomic
configuration (no intermediate linearization can fire before an invocation). -/
private theorem wfAtomic_final_of_behavior_nil {Proc : Type u} {Obj : Type t}
    [Object.{u, v, w, t} Proc Obj] {ω : Obj}
    {σ₀ : ObjState Proc ω} {rAtomic : Run (AtomicConfig Proc ω) Proc ω}
    (hat : WFAtomic (ω := ω) σ₀ rAtomic) (hbeh : rAtomic.behavior = []) :
    rAtomic.final = initialAtomicConfig σ₀ := by
  induction hat with
  | initial => rfl
  | @step r' π l c _ hstep ih =>
    cases l with
    | invoke op arg =>
      simp at hbeh
    | response v =>
      simp at hbeh
    | intermediate =>
      simp only [Run.behavior_step_intermediate] at hbeh
      have hfin := ih hbeh
      rw [hfin] at hstep
      cases hstep with
      | linearize hpend _ _ =>
        simp only [initialAtomicConfig_status] at hpend
        cases hpend

/-- Helper for the `invoke` case of `completeness`: induction over trailing linearizations in
`rAtomic`. -/
private theorem completeness_invoke_aux {Proc : Type u} {Obj : Type t}
    [Object.{u, v, w, t} Proc Obj] {ω : Obj}
    {σ₀ : ObjState Proc ω} {hist : List (Proc × Line Proc ω)}
    {C : MetaConfig Proc ω} {π : Proc} {op : ObjOp Proc ω} {arg : Val}
    (hprev : ∀ rPrev : Run (AtomicConfig Proc ω) Proc ω,
      WFAtomic (ω := ω) σ₀ rPrev → hist = rPrev.behavior →
      C rPrev.final.state rPrev.final.status)
    {rAtomic : Run (AtomicConfig Proc ω) Proc ω}
    (hat : WFAtomic (ω := ω) σ₀ rAtomic)
    (hbeh : hist ++ [(π, .invoke op arg)] = rAtomic.behavior) :
    linearizePending (evolveInv π op arg C) rAtomic.final.state rAtomic.final.status := by
  induction hat with
  | initial =>
    simp at hbeh
  | @step rPrev πAt lAt cAt hatPrev hstep ih =>
    cases lAt with
    | invoke op' arg' =>
      simp only [Run.behavior_step_invoke] at hbeh
      have hsplit := List.append_inj_right' hbeh rfl
      have hpref := List.append_inj_left' hbeh rfl
      simp only [List.cons.injEq, Prod.mk.injEq, Line.invoke.injEq, and_true] at hsplit
      rcases hsplit with ⟨hπ, hop, harg⟩
      subst hπ hop harg
      have hC := hprev rPrev hatPrev hpref
      cases hstep with
      | invoke hidle hstate hupd =>
        refine mem_linearizePending_of_mem ?_
        simp only [Run.final_step]
        rw [hstate]
        exact ⟨rPrev.final.status, hC, hidle, hupd⟩
    | intermediate =>
      simp only [Run.behavior_step_intermediate] at hbeh
      have hPrevMem := ih hbeh
      cases hstep with
      | linearize hpend hdelta hupd =>
        exact linearizePending_snoc hPrevMem hpend hdelta hupd
    | response v' =>
      simp only [Run.behavior_step_response] at hbeh
      have hsplit := List.append_inj_right' hbeh rfl
      simp at hsplit

/-- Helper for the `response` case of `completeness`: induction over trailing linearizations in
`rAtomic`. -/
private theorem completeness_response_aux {Proc : Type u} {Obj : Type t}
    [Object.{u, v, w, t} Proc Obj] {ω : Obj}
    {σ₀ : ObjState Proc ω} {hist : List (Proc × Line Proc ω)}
    {C : MetaConfig Proc ω} {π : Proc} {v : Val}
    (hprev : ∀ rPrev : Run (AtomicConfig Proc ω) Proc ω,
      WFAtomic (ω := ω) σ₀ rPrev → hist = rPrev.behavior →
      C rPrev.final.state rPrev.final.status)
    {rAtomic : Run (AtomicConfig Proc ω) Proc ω}
    (hat : WFAtomic (ω := ω) σ₀ rAtomic)
    (hbeh : hist ++ [(π, .response v)] = rAtomic.behavior) :
    linearizePending (evolveRet π v C) rAtomic.final.state rAtomic.final.status := by
  induction hat with
  | initial =>
    simp at hbeh
  | @step rPrev πAt lAt cAt hatPrev hstep ih =>
    cases lAt with
    | invoke op' arg' =>
      simp only [Run.behavior_step_invoke] at hbeh
      have hsplit := List.append_inj_right' hbeh rfl
      simp at hsplit
    | intermediate =>
      simp only [Run.behavior_step_intermediate] at hbeh
      have hPrevMem := ih hbeh
      cases hstep with
      | linearize hpend hdelta hupd =>
        exact linearizePending_snoc hPrevMem hpend hdelta hupd
    | response v' =>
      simp only [Run.behavior_step_response] at hbeh
      have hsplit := List.append_inj_right' hbeh rfl
      have hpref := List.append_inj_left' hbeh rfl
      simp only [List.cons.injEq, Prod.mk.injEq, Line.response.injEq, and_true] at hsplit
      rcases hsplit with ⟨hπ, hv⟩
      subst hπ hv
      have hC := hprev rPrev hatPrev hpref
      cases hstep with
      | response hlin hstate hupd =>
        refine mem_linearizePending_of_mem ?_
        simp only [Run.final_step]
        rw [hstate]
        exact ⟨rPrev.final.status, hC, hlin, hupd⟩

/-- **Lemma (Completeness)** (`\label{lem:completeness}`, `main.tex:919–922`):
for every well-formed augmented run `r` and every linearization `rAtomic` of `r`, the final
configuration of `rAtomic` is contained in the tracker of `r.final`. -/
theorem completeness {Proc : Type u} {BaseObj : Type r} {Obj : Type t} {Var : Type s}
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    (impl : Implementation Proc BaseObj Var ω)
    {r : Run (AugConfig Proc BaseObj Var ω) Proc ω} (hr : WFAug impl r)
    {rAtomic : Run (AtomicConfig Proc ω) Proc ω}
    (hlin : IsLinearization impl.initialState r rAtomic) :
    r.final.tracker rAtomic.final.state rAtomic.final.status := by
  rcases isLinearization_iff.mp hlin with ⟨hat, hbeh⟩
  induction hr generalizing rAtomic with
  | initial =>
    have hfin := wfAtomic_final_of_behavior_nil hat hbeh.symm
    rw [hfin]
    exact initialTracker_self impl.initialState
  | @step r' π l c _ hstep ih =>
    simp only [Run.final_step]
    rw [hstep.2]
    cases l with
    | invoke op arg =>
      simp only [Run.behavior_step_invoke] at hbeh
      exact completeness_invoke_aux
        (fun rPrev hatPrev hpref ↦ ih (isLinearization_iff.mpr ⟨hatPrev, hpref⟩) hatPrev hpref)
        hat hbeh
    | intermediate =>
      simp only [Run.behavior_step_intermediate] at hbeh
      exact mem_linearizePending_of_mem
        (ih (isLinearization_iff.mpr ⟨hat, hbeh⟩) hat hbeh)
    | response v =>
      simp only [Run.behavior_step_response] at hbeh
      exact completeness_response_aux
        (fun rPrev hatPrev hpref ↦ ih (isLinearization_iff.mpr ⟨hatPrev, hpref⟩) hatPrev hpref)
        hat hbeh

/-- **Theorem (Adequacy)** (`Theorem (Adequacy)`, `main.tex:860–868, 954–966`):
an implementation `impl` is linearizable if and only if the tracker of the final configuration
of every well-formed augmented run admitted by `impl` is inhabited. -/
theorem adequacy {Proc : Type u} {BaseObj : Type r} {Obj : Type t} {Var : Type s}
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    (impl : Implementation Proc BaseObj Var ω) :
    Linearizable impl ↔
      ∀ r : Run (AugConfig Proc BaseObj Var ω) Proc ω,
        WFAug impl r → ∃ σ f, r.final.tracker σ f := by
  constructor
  · intro hlin r hr
    rcases (linearizable_iff impl).mp hlin (project r) (wfImpl_project hr) with
      ⟨rAtomic, hat, hbeh⟩
    rw [project_behavior] at hbeh
    exact ⟨rAtomic.final.state, rAtomic.final.status,
      completeness impl hr (isLinearization_iff.mpr ⟨hat, hbeh⟩)⟩
  · intro htrk
    rw [linearizable_iff]
    intro r hr
    have haug : WFAug impl (embed impl r) := wfAug_embed hr
    rcases htrk (embed impl r) haug with ⟨σ, f, hmem⟩
    rcases soundness impl haug hmem with ⟨rAtomic, hlin, _⟩
    rcases isLinearization_iff.mp hlin with ⟨hat, hbeh⟩
    rw [embed_behavior] at hbeh
    exact ⟨rAtomic, hat, hbeh⟩

/-- Soundness direction of `adequacy`: to prove `Linearizable impl`, it suffices to show that
every well-formed augmented run has a nonempty final tracker. -/
theorem linearizable_of_tracker_nonempty {Proc : Type u} {BaseObj : Type r} {Obj : Type t}
    {Var : Type s} [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    (impl : Implementation Proc BaseObj Var ω)
    (htrk : ∀ r : Run (AugConfig Proc BaseObj Var ω) Proc ω,
      WFAug impl r → ∃ σ f, r.final.tracker σ f) :
    Linearizable impl :=
  (adequacy impl).mpr htrk

/-- Completeness direction of `adequacy`: every well-formed augmented run of a linearizable
implementation has a nonempty final tracker. -/
theorem tracker_nonempty_of_linearizable {Proc : Type u} {BaseObj : Type r} {Obj : Type t}
    {Var : Type s} [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    (impl : Implementation Proc BaseObj Var ω) (hlin : Linearizable impl)
    {r : Run (AugConfig Proc BaseObj Var ω) Proc ω} (hr : WFAug impl r) :
    ∃ σ f, r.final.tracker σ f :=
  (adequacy impl).mp hlin r hr

end Papers.arxiv_2509_06872

end
