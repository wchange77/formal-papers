module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Derrick, Simon Doherty, Brijesh
   Dongol, Gerhard Schellhorn, Heike Wehrheim, "On Strong Observational Refinement and Forward
   Simulation", arXiv:2107.14509, https://arxiv.org/abs/2107.14509. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Papers.arxiv_2107_14509.Trace
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.List.Infix

/-!
# Pointed LTSs, Schedulers, Strong Observational Refinement, and Forward Simulation

Core definitions from Sections 3–4 of `arXiv:2107.14509`:

## Main definitions

- `PointedLTS`: an LTS `A = (Q, Σ, s₀, δ)` extending `Cslib.LTS` with an initial state `init`.
- `PointedLTS.Traces`: the set `T(A)` of finite and infinite traces of `A`.
- `PointedLTS.IsDeterministic`: determinism of a pointed LTS (unique reached state per finite
  trace).
- `ProgAct`, `ObjAct`, `ProdAct`, `syncProd`: program/object alphabets and synchronized product
  `P × O` over call/return actions `C ∪ R`.
- `Scheduler`, `IsConsistent`, `schedTraces`, `IsAdmitted`, `IsDeterministicScheduler`:
  adversarial schedulers, consistency, `T(A, S)`, admissibility, and scheduler determinism.
- `StrongObsRefines`: strong observational refinement `O₁ ≤_S O₂` (Definition, Section 3).
- `IsForwardSimulation`: `Γ`-forward simulation (Definition, Section 3).
- `IsProgressiveForwardSimulation`: progressive `Γ`-forward simulation with a well-founded order
  `≪` disallowing infinite stuttering (Definition, Section 4).

## Main results

- `syncProd_mTr_iff`: multistep transitions of `P × O` decompose into multistep transitions of `P`
  and `O` along projected traces.
- `syncProd_isDeterministic`: the synchronized product of deterministic LTSs is deterministic.
- `exists_inf_extends_fin`: every finite trace consistent with an admitted scheduler extends to an
  infinite trace consistent with that scheduler.
- `projProgSet_eq_of_projExtSet_eq`: equality of `Γ_P`-projected trace sets implies equality of
  `Σ_P`-projected trace sets.
-/

public section

namespace Papers.arxiv_2107_14509

open Cslib

universe u u₁ u₂ uP uO v v₁ v₂ vP vO vC vR vΓ

/-- A pointed labelled transition system `A = (Q, Σ, s₀, δ)` extending `Cslib.LTS` with an
initial state `init`. -/
@[ext]
structure PointedLTS (State : Type u) (Label : Type v) extends Cslib.LTS State Label where
  /-- The initial state `s₀`. -/
  init : State

namespace PointedLTS

variable {State : Type u} {Label : Type v}

/-- A pointed LTS `A` is deterministic if for every finite trace `σ` there is at most one state
`s'` with `A.init →[σ] s'`. -/
def IsDeterministic (A : PointedLTS State Label) : Prop :=
  ∀ (σ : List Label) (s₁ s₂ : State),
    A.toLTS.MTr A.init σ s₁ → A.toLTS.MTr A.init σ s₂ → s₁ = s₂

/-- Characterization of `PointedLTS.IsDeterministic`. -/
theorem isDeterministic_iff (A : PointedLTS State Label) :
    A.IsDeterministic ↔
      ∀ (σ : List Label) (s₁ s₂ : State),
        A.toLTS.MTr A.init σ s₁ → A.toLTS.MTr A.init σ s₂ → s₁ = s₂ := by rfl

/-- Any `Cslib.LTS.Deterministic` pointed LTS satisfies `PointedLTS.IsDeterministic`. -/
theorem isDeterministic_of_lts (A : PointedLTS State Label) [A.toLTS.Deterministic] :
    A.IsDeterministic :=
  fun _ _ _ h₁ h₂ ↦ Cslib.LTS.Deterministic.eq_of_mTr h₁ h₂

/-- In a deterministic pointed LTS, a multistep transition from any reachable state reaches a
unique target state. -/
theorem IsDeterministic.eq_of_mTr_reachable {A : PointedLTS State Label}
    (hdet : A.IsDeterministic) {σ α : List Label} {s s₁ s₂ : State}
    (hr : A.toLTS.MTr A.init σ s)
    (h₁ : A.toLTS.MTr s α s₁) (h₂ : A.toLTS.MTr s α s₂) : s₁ = s₂ :=
  hdet (σ ++ α) s₁ s₂ (hr.comp _ h₁) (hr.comp _ h₂)

/-- In a deterministic pointed LTS, a single transition from any reachable state reaches a unique
target state. -/
theorem IsDeterministic.eq_of_tr_reachable {A : PointedLTS State Label}
    (hdet : A.IsDeterministic) {σ : List Label} {a : Label} {s s₁ s₂ : State}
    (hr : A.toLTS.MTr A.init σ s)
    (h₁ : A.Tr s a s₁) (h₂ : A.Tr s a s₂) : s₁ = s₂ :=
  hdet.eq_of_mTr_reachable hr (Cslib.LTS.MTr.single _ h₁) (Cslib.LTS.MTr.single _ h₂)

/-- The set `T(A)` of finite and infinite traces of a pointed LTS `A`. -/
def Traces (A : PointedLTS State Label) : Set (Trace Label) :=
  { t | match t with
    | .fin σ => σ ∈ A.toLTS.traces A.init
    | .inf τ => ∃ ss : ωSequence State, ss 0 = A.init ∧ A.toLTS.OmegaExecution ss τ }

/-- Membership of a finite trace in `A.Traces`. -/
theorem mem_traces_fin_iff (A : PointedLTS State Label) (σ : List Label) :
    Trace.fin σ ∈ A.Traces ↔ ∃ s', A.toLTS.MTr A.init σ s' := by rfl

/-- Membership of an infinite trace in `A.Traces`. -/
theorem mem_traces_inf_iff (A : PointedLTS State Label) (τ : ωSequence Label) :
    Trace.inf τ ∈ A.Traces ↔
      ∃ ss : ωSequence State, ss 0 = A.init ∧ A.toLTS.OmegaExecution ss τ := by rfl

/-- The empty trace `ε` is always a trace of `A`. -/
theorem nil_mem_traces (A : PointedLTS State Label) : Trace.fin [] ∈ A.Traces := by
  exact ⟨A.init, Cslib.LTS.MTr.refl⟩

/-- `A.Traces` is prefix-closed. -/
theorem mem_traces_of_isPrefix {A : PointedLTS State Label} {t₁ t₂ : Trace Label}
    (ht₂ : t₂ ∈ A.Traces) (hpref : t₁.IsPrefix t₂) : t₁ ∈ A.Traces := by
  cases t₁ with
  | fin σ₁ =>
    cases t₂ with
    | fin σ₂ =>
      obtain ⟨s', hmtr⟩ := ht₂
      rw [Trace.isPrefix_fin_fin] at hpref
      rcases hpref with ⟨r, rfl⟩
      obtain ⟨s, hm₁, _⟩ := hmtr.split
      exact ⟨s, hm₁⟩
    | inf τ₂ =>
      obtain ⟨ss, hs0, hex⟩ := ht₂
      rw [Trace.isPrefix_fin_inf] at hpref
      refine ⟨ss σ₁.length, ?_⟩
      have h1 := hex.extract_mTr (Nat.zero_le σ₁.length)
      rwa [hs0, ωSequence.extract_eq_take, hpref] at h1
  | inf τ₁ =>
    cases t₂ with
    | fin σ₂ =>
      rw [Trace.isPrefix_inf_fin] at hpref
      exact False.elim hpref
    | inf τ₂ =>
      rw [Trace.isPrefix_inf_inf] at hpref
      rwa [hpref]

/-- In a deterministic pointed LTS, an infinite sequence `τ` is a trace iff every finite prefix
`τ.take n` is a finite trace. -/
theorem mem_traces_inf_iff_forall_take {A : PointedLTS State Label}
    (hdet : A.IsDeterministic) (τ : ωSequence Label) :
    Trace.inf τ ∈ A.Traces ↔ ∀ n, Trace.fin (τ.take n) ∈ A.Traces := by
  constructor
  · intro h n
    have hp := Trace.isPrefix_take (.inf τ) n
    rw [Trace.take_inf] at hp
    exact mem_traces_of_isPrefix h hp
  · intro h
    classical
    let ss : ωSequence State := ⟨fun n ↦ (h n).choose⟩
    refine ⟨ss, ?_, ?_⟩
    · have h0 : A.toLTS.MTr A.init [] (ss 0) := (h 0).choose_spec
      exact h0.nil_eq.symm
    · intro i
      have hi : A.toLTS.MTr A.init (τ.take i) (ss i) := (h i).choose_spec
      have hi1 : A.toLTS.MTr A.init (τ.take (i + 1)) (ss (i + 1)) := (h (i + 1)).choose_spec
      rw [ωSequence.take_succ'] at hi1
      obtain ⟨smid, hmid, hstep⟩ := hi1.split
      have heq : smid = ss i := hdet (τ.take i) smid (ss i) hmid hi
      rw [heq] at hstep
      exact Cslib.LTS.MTr.single_invert _ _ _ _ hstep

/-- The state `state(σ)` reached after a finite trace `σ` of `A`. -/
noncomputable def stateOf (A : PointedLTS State Label) (σ : List Label)
    (h : Trace.fin σ ∈ A.Traces) : State :=
  h.choose

/-- `A` reaches `A.stateOf σ h` via `σ` from `A.init`. -/
theorem mTr_stateOf (A : PointedLTS State Label) (σ : List Label) (h : Trace.fin σ ∈ A.Traces) :
    A.toLTS.MTr A.init σ (A.stateOf σ h) := by
  exact h.choose_spec

/-- In a deterministic pointed LTS, `stateOf σ h` equals any state reached via `σ`. -/
theorem stateOf_eq_of_mTr {A : PointedLTS State Label} (hdet : A.IsDeterministic)
    {σ : List Label} {s : State} (h : Trace.fin σ ∈ A.Traces)
    (hm : A.toLTS.MTr A.init σ s) : A.stateOf σ h = s := by
  exact hdet σ _ s (A.mTr_stateOf σ h) hm

/-- In a deterministic pointed LTS, `stateOf []` is `A.init`. -/
theorem stateOf_nil {A : PointedLTS State Label} (hdet : A.IsDeterministic)
    (h : Trace.fin [] ∈ A.Traces) : A.stateOf [] h = A.init := by
  exact A.stateOf_eq_of_mTr hdet h Cslib.LTS.MTr.refl

end PointedLTS

/-- Alphabet `Γ_P = Σ_P ∪ C ∪ R` of a client program. -/
abbrev ProgAct (ActP : Type vP) (C : Type vC) (R : Type vR) := ActP ⊕ (C ⊕ R)

/-- Alphabet `Σ_O ∪ C ∪ R` of an object. -/
abbrev ObjAct (ActO : Type vO) (C : Type vC) (R : Type vR) := ActO ⊕ (C ⊕ R)

/-- Alphabet `Σ_P ∪ Σ_O ∪ C ∪ R` of the synchronized product `P × O`. -/
inductive ProdAct (ActP : Type vP) (ActO : Type vO) (C : Type vC) (R : Type vR) where
  /-- A program-internal action in `Σ_P`. -/
  | prog (a : ActP)
  /-- An object-internal action in `Σ_O`. -/
  | obj (a : ActO)
  /-- A synchronized call or return action in `C ∪ R`. -/
  | cr (a : C ⊕ R)
  deriving DecidableEq

namespace ProdAct

variable {ActP : Type vP} {ActO : Type vO} {C : Type vC} {R : Type vR}

/-- Partial projection from `ProdAct` onto the program alphabet `Γ_P = Σ_P ∪ C ∪ R`. -/
def toProg? : ProdAct ActP ActO C R → Option (ProgAct ActP C R)
  | .prog p => some (.inl p)
  | .obj _ => none
  | .cr c => some (.inr c)

/-- Partial projection from `ProdAct` onto program-only actions `Σ_P`. -/
def toProgOnly? : ProdAct ActP ActO C R → Option ActP
  | .prog p => some p
  | .obj _ => none
  | .cr _ => none

/-- Partial projection from `ProdAct` onto the object alphabet `Σ_O ∪ C ∪ R`. -/
def toObj? : ProdAct ActP ActO C R → Option (ObjAct ActO C R)
  | .prog _ => none
  | .obj o => some (.inl o)
  | .cr c => some (.inr c)

/-- Embedding of an object action `Σ_O ∪ C ∪ R` into `ProdAct`. -/
def ofObj : ObjAct ActO C R → ProdAct ActP ActO C R
  | .inl o => .obj o
  | .inr c => .cr c

@[simp] theorem toProg?_prog (p : ActP) :
    (ProdAct.prog p : ProdAct ActP ActO C R).toProg? = some (.inl p) := by rfl

@[simp] theorem toProg?_obj (o : ActO) :
    (ProdAct.obj o : ProdAct ActP ActO C R).toProg? = none := by rfl

@[simp] theorem toProg?_cr (c : C ⊕ R) :
    (ProdAct.cr c : ProdAct ActP ActO C R).toProg? = some (.inr c) := by rfl

@[simp] theorem toProgOnly?_prog (p : ActP) :
    (ProdAct.prog p : ProdAct ActP ActO C R).toProgOnly? = some p := by rfl

@[simp] theorem toProgOnly?_obj (o : ActO) :
    (ProdAct.obj o : ProdAct ActP ActO C R).toProgOnly? = none := by rfl

@[simp] theorem toProgOnly?_cr (c : C ⊕ R) :
    (ProdAct.cr c : ProdAct ActP ActO C R).toProgOnly? = none := by rfl

@[simp] theorem toObj?_prog (p : ActP) :
    (ProdAct.prog p : ProdAct ActP ActO C R).toObj? = none := by rfl

@[simp] theorem toObj?_obj (o : ActO) :
    (ProdAct.obj o : ProdAct ActP ActO C R).toObj? = some (.inl o) := by rfl

@[simp] theorem toObj?_cr (c : C ⊕ R) :
    (ProdAct.cr c : ProdAct ActP ActO C R).toObj? = some (.inr c) := by rfl

@[simp] theorem ofObj_inl (o : ActO) :
    (ProdAct.ofObj (.inl o) : ProdAct ActP ActO C R) = .obj o := by rfl

@[simp] theorem ofObj_inr (c : C ⊕ R) :
    (ProdAct.ofObj (.inr c) : ProdAct ActP ActO C R) = .cr c := by rfl

@[simp] theorem toObj?_ofObj (a : ObjAct ActO C R) :
    (ProdAct.ofObj a : ProdAct ActP ActO C R).toObj? = some a := by
  cases a <;> rfl

@[simp] theorem toProg?_ofObj (a : ObjAct ActO C R) :
    (ProdAct.ofObj a : ProdAct ActP ActO C R).toProg? = (Sum.getRight? a).map Sum.inr := by
  cases a <;> rfl

@[simp] theorem toProgOnly?_ofObj (a : ObjAct ActO C R) :
    (ProdAct.ofObj a : ProdAct ActP ActO C R).toProgOnly? = none := by
  cases a <;> rfl

/-- Projecting `ProdAct` to `Γ_P` and then to `Σ_P` equals direct projection to `Σ_P`. -/
@[simp]
theorem toProg?_bind_getLeft? (a : ProdAct ActP ActO C R) :
    a.toProg?.bind Sum.getLeft? = a.toProgOnly? := by
  cases a <;> rfl

/-- Projecting an embedded list of object actions to `Γ_P` maps its `C ∪ R` projection via
`Sum.inr`. -/
theorem filterMap_toProg?_map_ofObj (α : List (ObjAct ActO C R)) :
    (α.map (ProdAct.ofObj (ActP := ActP))).filterMap ProdAct.toProg? =
      (α.filterMap Sum.getRight?).map Sum.inr := by
  induction α with
  | nil => rfl
  | cons a α ih =>
    cases a with
    | inl o => simp [List.filterMap_cons, ih]
    | inr c => simp [ih]

/-- Projecting an embedded list of object actions back to object actions recovers the list. -/
theorem filterMap_toObj?_map_ofObj (α : List (ObjAct ActO C R)) :
    (α.map (ProdAct.ofObj (ActP := ActP))).filterMap ProdAct.toObj? = α := by
  simp [List.filterMap_map]

end ProdAct

/-- The synchronized product `P × O` of a program `P` and an object `O`, synchronizing on call
and return actions `C ∪ R` and interleaving `Σ_P` and `Σ_O`. -/
def syncProd {QP : Type uP} {QO : Type uO}
    {ActP : Type vP} {ActO : Type vO} {C : Type vC} {R : Type vR}
    (P : PointedLTS QP (ProgAct ActP C R)) (O : PointedLTS QO (ObjAct ActO C R)) :
    PointedLTS (QP × QO) (ProdAct ActP ActO C R) where
  init := (P.init, O.init)
  Tr s a s' :=
    match a with
    | .prog p => P.Tr s.1 (.inl p) s'.1 ∧ s'.2 = s.2
    | .obj o => s'.1 = s.1 ∧ O.Tr s.2 (.inl o) s'.2
    | .cr c => P.Tr s.1 (.inr c) s'.1 ∧ O.Tr s.2 (.inr c) s'.2

/-- Initial state of `syncProd P O`. -/
@[simp]
theorem syncProd_init {QP : Type uP} {QO : Type uO}
    {ActP : Type vP} {ActO : Type vO} {C : Type vC} {R : Type vR}
    (P : PointedLTS QP (ProgAct ActP C R)) (O : PointedLTS QO (ObjAct ActO C R)) :
    (syncProd P O).init = (P.init, O.init) := by rfl

/-- Program-action transition in `syncProd P O`. -/
@[simp]
theorem syncProd_tr_prog {QP : Type uP} {QO : Type uO}
    {ActP : Type vP} {ActO : Type vO} {C : Type vC} {R : Type vR}
    (P : PointedLTS QP (ProgAct ActP C R)) (O : PointedLTS QO (ObjAct ActO C R))
    (s s' : QP × QO) (p : ActP) :
    (syncProd P O).Tr s (.prog p) s' ↔ P.Tr s.1 (.inl p) s'.1 ∧ s'.2 = s.2 := by rfl

/-- Object-internal transition in `syncProd P O`. -/
@[simp]
theorem syncProd_tr_obj {QP : Type uP} {QO : Type uO}
    {ActP : Type vP} {ActO : Type vO} {C : Type vC} {R : Type vR}
    (P : PointedLTS QP (ProgAct ActP C R)) (O : PointedLTS QO (ObjAct ActO C R))
    (s s' : QP × QO) (o : ActO) :
    (syncProd P O).Tr s (.obj o) s' ↔ s'.1 = s.1 ∧ O.Tr s.2 (.inl o) s'.2 := by rfl

/-- Call/return synchronized transition in `syncProd P O`. -/
@[simp]
theorem syncProd_tr_cr {QP : Type uP} {QO : Type uO}
    {ActP : Type vP} {ActO : Type vO} {C : Type vC} {R : Type vR}
    (P : PointedLTS QP (ProgAct ActP C R)) (O : PointedLTS QO (ObjAct ActO C R))
    (s s' : QP × QO) (c : C ⊕ R) :
    (syncProd P O).Tr s (.cr c) s' ↔ P.Tr s.1 (.inr c) s'.1 ∧ O.Tr s.2 (.inr c) s'.2 := by rfl

/-- Multistep transitions in `P × O` decompose into multistep transitions of `P` and `O` along
their projected traces. -/
theorem syncProd_mTr_iff {QP : Type uP} {QO : Type uO}
    {ActP : Type vP} {ActO : Type vO} {C : Type vC} {R : Type vR}
    (P : PointedLTS QP (ProgAct ActP C R)) (O : PointedLTS QO (ObjAct ActO C R))
    (s s' : QP × QO) (σ : List (ProdAct ActP ActO C R)) :
    (syncProd P O).toLTS.MTr s σ s' ↔
      P.toLTS.MTr s.1 (σ.filterMap ProdAct.toProg?) s'.1 ∧
      O.toLTS.MTr s.2 (σ.filterMap ProdAct.toObj?) s'.2 := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨Cslib.LTS.MTr.refl, Cslib.LTS.MTr.refl⟩
    | @stepL s₁ a s₂ σ s₃ htr _ ih =>
      cases a with
      | prog p =>
        rw [syncProd_tr_prog] at htr
        rcases htr with ⟨hp, ho⟩
        simp only [List.filterMap_cons, ProdAct.toProg?_prog, ProdAct.toObj?_prog]
        exact ⟨Cslib.LTS.MTr.stepL hp ih.1, ho ▸ ih.2⟩
      | obj o =>
        rw [syncProd_tr_obj] at htr
        rcases htr with ⟨hp, ho⟩
        simp only [List.filterMap_cons, ProdAct.toProg?_obj, ProdAct.toObj?_obj]
        exact ⟨hp ▸ ih.1, Cslib.LTS.MTr.stepL ho ih.2⟩
      | cr c =>
        rw [syncProd_tr_cr] at htr
        rcases htr with ⟨hp, ho⟩
        simp only [List.filterMap_cons, ProdAct.toProg?_cr, ProdAct.toObj?_cr]
        exact ⟨Cslib.LTS.MTr.stepL hp ih.1, Cslib.LTS.MTr.stepL ho ih.2⟩
  · induction σ generalizing s with
    | nil =>
      rintro ⟨hp, ho⟩
      have h1 := hp.nil_eq
      have h2 := ho.nil_eq
      have hss : s = s' := Prod.ext h1 h2
      rw [hss]
      exact Cslib.LTS.MTr.refl
    | cons a σ ih =>
      rintro ⟨hp, ho⟩
      cases a with
      | prog p =>
        simp only [List.filterMap_cons, ProdAct.toProg?_prog, ProdAct.toObj?_prog] at hp ho
        rw [Cslib.LTS.MTr.cons_iff] at hp
        obtain ⟨ps₁, htrP, hmP⟩ := hp
        exact Cslib.LTS.MTr.stepL (s2 := (ps₁, s.2)) ((syncProd_tr_prog ..).mpr ⟨htrP, rfl⟩)
          (ih (ps₁, s.2) ⟨hmP, ho⟩)
      | obj o =>
        simp only [List.filterMap_cons, ProdAct.toProg?_obj, ProdAct.toObj?_obj] at hp ho
        rw [Cslib.LTS.MTr.cons_iff] at ho
        obtain ⟨os₁, htrO, hmO⟩ := ho
        exact Cslib.LTS.MTr.stepL (s2 := (s.1, os₁)) ((syncProd_tr_obj ..).mpr ⟨rfl, htrO⟩)
          (ih (s.1, os₁) ⟨hp, hmO⟩)
      | cr c =>
        simp only [List.filterMap_cons, ProdAct.toProg?_cr, ProdAct.toObj?_cr] at hp ho
        rw [Cslib.LTS.MTr.cons_iff] at hp ho
        obtain ⟨ps₁, htrP, hmP⟩ := hp
        obtain ⟨os₁, htrO, hmO⟩ := ho
        exact Cslib.LTS.MTr.stepL (s2 := (ps₁, os₁)) ((syncProd_tr_cr ..).mpr ⟨htrP, htrO⟩)
          (ih (ps₁, os₁) ⟨hmP, hmO⟩)

/-- The synchronized product of deterministic pointed LTSs is deterministic. -/
theorem syncProd_isDeterministic {QP : Type uP} {QO : Type uO}
    {ActP : Type vP} {ActO : Type vO} {C : Type vC} {R : Type vR}
    {P : PointedLTS QP (ProgAct ActP C R)} {O : PointedLTS QO (ObjAct ActO C R)}
    (hP : P.IsDeterministic) (hO : O.IsDeterministic) :
    (syncProd P O).IsDeterministic := by
  intro σ s₁ s₂ h₁ h₂
  rw [syncProd_mTr_iff] at h₁ h₂
  exact Prod.ext (hP _ _ _ h₁.1 h₂.1) (hO _ _ _ h₁.2 h₂.2)

/-- Lifting an internal object multistep transition (no `C ∪ R` actions) into `P × O`. -/
theorem syncProd_mTr_of_obj_internal {QP : Type uP} {QO : Type uO}
    {ActP : Type vP} {ActO : Type vO} {C : Type vC} {R : Type vR}
    {P : PointedLTS QP (ProgAct ActP C R)} {O : PointedLTS QO (ObjAct ActO C R)}
    {ps : QP} {os os' : QO} {α : List (ObjAct ActO C R)}
    (hO : O.toLTS.MTr os α os') (hint : α.filterMap Sum.getRight? = []) :
    (syncProd P O).toLTS.MTr (ps, os) (α.map ProdAct.ofObj) (ps, os') := by
  rw [syncProd_mTr_iff]
  refine ⟨?_, ?_⟩
  · rw [ProdAct.filterMap_toProg?_map_ofObj, hint]
    exact Cslib.LTS.MTr.refl
  · simpa using hO

/-- Lifting an object multistep transition with a single `C ∪ R` action `c` matched by `P` into
`P × O`. -/
theorem syncProd_mTr_of_obj_cr {QP : Type uP} {QO : Type uO}
    {ActP : Type vP} {ActO : Type vO} {C : Type vC} {R : Type vR}
    {P : PointedLTS QP (ProgAct ActP C R)} {O : PointedLTS QO (ObjAct ActO C R)}
    {ps ps' : QP} {os os' : QO} {α : List (ObjAct ActO C R)} {c : C ⊕ R}
    (hP : P.Tr ps (.inr c) ps') (hO : O.toLTS.MTr os α os')
    (hcr : α.filterMap Sum.getRight? = [c]) :
    (syncProd P O).toLTS.MTr (ps, os) (α.map ProdAct.ofObj) (ps', os') := by
  rw [syncProd_mTr_iff]
  refine ⟨?_, ?_⟩
  · rw [ProdAct.filterMap_toProg?_map_ofObj, hcr]
    exact Cslib.LTS.MTr.single _ hP
  · simpa using hO

/-- A scheduler `S : Σ* → 2^Σ` prescribes the set of next actions allowed after each finite
history. -/
abbrev Scheduler (Label : Type v) := List Label → Set Label

/-- A (finite or infinite) trace `t` is consistent with a scheduler `S` if every action `t[n]`
lies in `S (t | n)`. -/
def IsConsistent {Label : Type v} (S : Scheduler Label) (t : Trace Label) : Prop :=
  ∀ (n : ℕ) (a : Label), t.get? n = some a → a ∈ S (t.take n)

/-- Consistency of a finite trace with a scheduler `S`. -/
theorem isConsistent_fin_iff {Label : Type v} (S : Scheduler Label) (σ : List Label) :
    IsConsistent S (.fin σ) ↔ ∀ (n : ℕ) (hn : n < σ.length), σ[n] ∈ S (σ.take n) := by
  constructor
  · intro h n hn
    have h1 := h n σ[n] (by rw [Trace.get?_fin]; exact List.getElem?_eq_getElem hn)
    rwa [Trace.take_fin] at h1
  · intro h n a ha
    rw [Trace.get?_fin] at ha
    have hlt : n < σ.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at ha
      cases ha
    rw [List.getElem?_eq_getElem hlt] at ha
    injection ha with ha'
    simpa [ha'] using h n hlt

/-- Consistency of an infinite trace with a scheduler `S`. -/
theorem isConsistent_inf_iff {Label : Type v} (S : Scheduler Label) (τ : ωSequence Label) :
    IsConsistent S (.inf τ) ↔ ∀ n, τ n ∈ S (τ.take n) := by
  constructor
  · intro h n
    have h1 := h n (τ n) (Trace.get?_inf τ n)
    rwa [Trace.take_inf] at h1
  · intro h n a ha
    rw [Trace.get?_inf] at ha
    injection ha with ha'
    simpa [ha'] using h n

/-- The empty trace `ε` is consistent with every scheduler. -/
theorem isConsistent_nil {Label : Type v} (S : Scheduler Label) :
    IsConsistent S (.fin []) := by
  rw [isConsistent_fin_iff]
  intro n hn
  cases hn

/-- Consistency of an extended finite trace `σ ++ [a]`. -/
theorem isConsistent_fin_append_singleton {Label : Type v} (S : Scheduler Label)
    (σ : List Label) (a : Label) :
    IsConsistent S (.fin (σ ++ [a])) ↔ IsConsistent S (.fin σ) ∧ a ∈ S σ := by
  simp only [isConsistent_fin_iff, List.length_append, List.length_singleton]
  constructor
  · intro h
    refine ⟨fun n hn ↦ ?_, ?_⟩
    · have h1 := h n (Nat.lt_succ_of_lt hn)
      rw [List.getElem_append_left hn, List.take_append_of_le_length (Nat.le_of_lt hn)] at h1
      exact h1
    · have h2 := h σ.length (Nat.lt_succ_self _)
      simpa using h2
  · rintro ⟨hσ, ha⟩ n hn
    by_cases hlt : n < σ.length
    · rw [List.getElem_append_left hlt, List.take_append_of_le_length (Nat.le_of_lt hlt)]
      exact hσ n hlt
    · have heq : n = σ.length := by omega
      subst heq
      simpa using ha

/-- Consistency with `S` is downward-closed under `Trace.IsPrefix`. -/
theorem isConsistent_of_isPrefix {Label : Type v} {S : Scheduler Label}
    {t₁ t₂ : Trace Label} (ht₂ : IsConsistent S t₂) (hpref : t₁.IsPrefix t₂) :
    IsConsistent S t₁ := by
  intro n a ha
  have ha₂ : t₂.get? n = some a := Trace.isPrefix_iff_get?.mp hpref n a ha
  have htake : t₁.take n = t₂.take n := by
    have hlt : ∀ k < n, t₁.get? k = t₂.get? k := by
      intro k hk
      cases h1 : t₁.get? k with
      | some b => exact (Trace.isPrefix_iff_get?.mp hpref k b h1).symm
      | none =>
        cases t₁ with
        | fin σ =>
          rw [Trace.get?_fin, List.getElem?_eq_none_iff] at h1
          rw [Trace.get?_fin] at ha
          have hlt' : n < σ.length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at ha
            cases ha
          omega
        | inf τ => simp at h1
    have hlen₁ : (t₁.take n).length = n := by
      cases t₁ with
      | fin σ =>
        rw [Trace.get?_fin] at ha
        have hlt' : n < σ.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at ha
          cases ha
        simp [Nat.le_of_lt hlt']
      | inf τ => simp
    have hlen₂ : (t₂.take n).length = n := by
      cases t₂ with
      | fin σ =>
        rw [Trace.get?_fin] at ha₂
        have hlt' : n < σ.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at ha₂
          cases ha₂
        simp [Nat.le_of_lt hlt']
      | inf τ => simp
    apply List.ext_getElem?
    intro k
    by_cases hk : k < n
    · have g1 : (t₁.take n)[k]? = t₁.get? k := by
        cases t₁ with
        | fin σ => simp [List.getElem?_take_of_lt hk]
        | inf τ => simp [ωSequence.getElem?_take hk]
      have g2 : (t₂.take n)[k]? = t₂.get? k := by
        cases t₂ with
        | fin σ => simp [List.getElem?_take_of_lt hk]
        | inf τ => simp [ωSequence.getElem?_take hk]
      rw [g1, g2, hlt k hk]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  rw [htake]
  exact ht₂ n a ha₂

/-- The set `T(A, S)` of finite and infinite traces of `A` consistent with scheduler `S`. -/
def schedTraces {State : Type u} {Label : Type v}
    (A : PointedLTS State Label) (S : Scheduler Label) : Set (Trace Label) :=
  { t | t ∈ A.Traces ∧ IsConsistent S t }

/-- Membership in `schedTraces A S`. -/
theorem mem_schedTraces_iff {State : Type u} {Label : Type v}
    (A : PointedLTS State Label) (S : Scheduler Label) (t : Trace Label) :
    t ∈ schedTraces A S ↔ t ∈ A.Traces ∧ IsConsistent S t := by rfl

/-- Any trace in `T(A, S)` is a trace of `A`. -/
theorem mem_traces_of_mem_schedTraces {State : Type u} {Label : Type v}
    {A : PointedLTS State Label} {S : Scheduler Label} {t : Trace Label}
    (h : t ∈ schedTraces A S) : t ∈ A.Traces :=
  ((mem_schedTraces_iff A S t).mp h).1

/-- Any trace in `T(A, S)` is consistent with `S`. -/
theorem isConsistent_of_mem_schedTraces {State : Type u} {Label : Type v}
    {A : PointedLTS State Label} {S : Scheduler Label} {t : Trace Label}
    (h : t ∈ schedTraces A S) : IsConsistent S t :=
  ((mem_schedTraces_iff A S t).mp h).2

/-- Constructor for membership in `T(A, S)`. -/
theorem mem_schedTraces_mk {State : Type u} {Label : Type v}
    {A : PointedLTS State Label} {S : Scheduler Label} {t : Trace Label}
    (ht : t ∈ A.Traces) (hc : IsConsistent S t) : t ∈ schedTraces A S :=
  (mem_schedTraces_iff A S t).mpr ⟨ht, hc⟩

/-- `schedTraces A S` is prefix-closed. -/
theorem mem_schedTraces_of_isPrefix {State : Type u} {Label : Type v}
    {A : PointedLTS State Label} {S : Scheduler Label} {t₁ t₂ : Trace Label}
    (ht₂ : t₂ ∈ schedTraces A S) (hpref : t₁.IsPrefix t₂) : t₁ ∈ schedTraces A S :=
  ⟨PointedLTS.mem_traces_of_isPrefix ht₂.1 hpref, isConsistent_of_isPrefix ht₂.2 hpref⟩

/-- A scheduler `S` is admitted by `A` if for every finite trace `σ` of `A` consistent with `S`,
`S σ` is nonempty and every action in `S σ` is enabled at the reached state `state(σ)`. -/
def IsAdmitted {State : Type u} {Label : Type v}
    (A : PointedLTS State Label) (S : Scheduler Label) : Prop :=
  ∀ (σ : List Label) (s : State),
    A.toLTS.MTr A.init σ s → IsConsistent S (.fin σ) →
      (S σ).Nonempty ∧ ∀ a ∈ S σ, A.toLTS.HasOutLabel s a

/-- Characterization of `IsAdmitted`. -/
theorem isAdmitted_iff {State : Type u} {Label : Type v}
    (A : PointedLTS State Label) (S : Scheduler Label) :
    IsAdmitted A S ↔
      ∀ (σ : List Label) (s : State),
        A.toLTS.MTr A.init σ s → IsConsistent S (.fin σ) →
          (S σ).Nonempty ∧ ∀ a ∈ S σ, A.toLTS.HasOutLabel s a := by rfl

/-- Every finite trace in `T(A, S)` for an admitted scheduler `S` extends to an infinite trace in
`T(A, S)`. -/
theorem exists_inf_extends_fin {State : Type u} {Label : Type v}
    {A : PointedLTS State Label} {S : Scheduler Label}
    (hadm : IsAdmitted A S) {σ : List Label} (hσ : Trace.fin σ ∈ schedTraces A S) :
    ∃ τ : ωSequence Label,
      Trace.inf τ ∈ schedTraces A S ∧ (Trace.fin σ).IsPrefix (.inf τ) := by
  classical
  obtain ⟨⟨s₀, hm₀⟩, hcons₀⟩ := hσ
  let StepType :=
    { p : List Label × State // A.toLTS.MTr A.init p.1 p.2 ∧ IsConsistent S (.fin p.1) }
  let next : StepType → Label × StepType := fun ⟨(ρ, s), hm, hc⟩ ↦
    let hne := (hadm ρ s hm hc).1
    let a := hne.choose
    let ha : a ∈ S ρ := hne.choose_spec
    let hout := (hadm ρ s hm hc).2 a ha
    let s' := hout.choose
    let htr : A.Tr s a s' := hout.choose_spec
    (a, ⟨(ρ ++ [a], s'), hm.stepR _ htr, (isConsistent_fin_append_singleton S ρ a).mpr ⟨hc, ha⟩⟩)
  let chain : ℕ → StepType :=
    Nat.rec ⟨(σ, s₀), hm₀, hcons₀⟩ (fun _ prev ↦ (next prev).2)
  let tailAct : ωSequence Label := ⟨fun k ↦ (next (chain k)).1⟩
  let tailSt : ωSequence State := ⟨fun k ↦ (chain k).1.2⟩
  have hchain_tr : ∀ k, A.Tr (tailSt k) (tailAct k) (tailSt (k + 1)) := by
    intro k
    change A.Tr (chain k).1.2 (next (chain k)).1 (next (chain k)).2.1.2
    rcases chain k with ⟨⟨ρ, s⟩, hm, hc⟩
    exact ((hadm ρ s hm hc).2 _ (hadm ρ s hm hc).1.choose_spec).choose_spec
  have hchain_hist : ∀ k, (chain k).1.1 = σ ++ tailAct.take k := by
    intro k
    induction k with
    | zero => simp [chain]
    | succ k ih =>
      rw [ωSequence.take_succ', ← List.append_assoc, ← ih]
      change (next (chain k)).2.1.1 = (chain k).1.1 ++ [(next (chain k)).1]
      rcases chain k with ⟨⟨ρ, s⟩, hm, hc⟩
      rfl
  let τ : ωSequence Label := σ ++ω tailAct
  refine ⟨τ, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨ss', hex, hs0', _, _⟩ :=
      Cslib.LTS.OmegaExecution.append hm₀ hchain_tr rfl
    exact ⟨ss', hs0', hex⟩
  · rw [isConsistent_inf_iff]
    intro n
    by_cases hn : n < σ.length
    · rw [ωSequence.get_append_left (h := hn),
        ωSequence.take_append_of_le_length n σ tailAct (Nat.le_of_lt hn)]
      exact (isConsistent_fin_iff S σ).mp hcons₀ n hn
    · obtain ⟨k, rfl⟩ : ∃ k, n = σ.length + k := ⟨n - σ.length, by omega⟩
      rw [ωSequence.get_append_right, ← ωSequence.append_take, ← hchain_hist k]
      change (next (chain k)).1 ∈ S (chain k).1.1
      rcases chain k with ⟨⟨ρ, s⟩, hm, hc⟩
      exact (hadm ρ s hm hc).1.choose_spec
  · rw [Trace.isPrefix_fin_inf]
    simpa [τ] using ωSequence.take_append_of_le_length σ.length σ tailAct (Nat.le_refl _)

/-- A scheduler `S` of `P × O` is deterministic if for every history `σ`, either `S σ ⊆ Σ_P` or
`|S σ| = 1`. -/
def IsDeterministicScheduler {ActP : Type vP} {ActO : Type vO} {C : Type vC} {R : Type vR}
    (S : Scheduler (ProdAct ActP ActO C R)) : Prop :=
  ∀ σ : List (ProdAct ActP ActO C R),
    (∀ a ∈ S σ, ∃ p : ActP, a = .prog p) ∨ ∃ a, S σ = {a}

/-- Characterization of `IsDeterministicScheduler`. -/
theorem isDeterministicScheduler_iff {ActP : Type vP} {ActO : Type vO} {C : Type vC} {R : Type vR}
    (S : Scheduler (ProdAct ActP ActO C R)) :
    IsDeterministicScheduler S ↔
      ∀ σ, (∀ a ∈ S σ, ∃ p : ActP, a = .prog p) ∨ ∃ a, S σ = {a} := by rfl

/-- Case split for a deterministic scheduler at history `σ`. -/
theorem IsDeterministicScheduler.cases {ActP : Type vP} {ActO : Type vO} {C : Type vC} {R : Type vR}
    {S : Scheduler (ProdAct ActP ActO C R)} (hdet : IsDeterministicScheduler S)
    (σ : List (ProdAct ActP ActO C R)) :
    (∀ a ∈ S σ, ∃ p : ActP, a = .prog p) ∨ ∃ a, S σ = {a} :=
  (isDeterministicScheduler_iff S).mp hdet σ

/-- If a deterministic scheduler schedules a non-program action `a`, then `S σ = {a}`. -/
theorem IsDeterministicScheduler.eq_singleton_of_not_prog
    {ActP : Type vP} {ActO : Type vO} {C : Type vC} {R : Type vR}
    {S : Scheduler (ProdAct ActP ActO C R)} (hdet : IsDeterministicScheduler S)
    {σ : List (ProdAct ActP ActO C R)} {a : ProdAct ActP ActO C R}
    (ha : a ∈ S σ) (hnot : ∀ p : ActP, a ≠ .prog p) : S σ = {a} := by
  rcases hdet σ with hprog | ⟨b, hb⟩
  · obtain ⟨p, hp⟩ := hprog a ha
    exact absurd hp (hnot p)
  · rw [hb] at ha ⊢
    simp only [Set.mem_singleton_iff] at ha
    rw [ha]

/-- Projection of a set of `P × O` traces onto `Γ_P = Σ_P ∪ C ∪ R`. -/
noncomputable def projExtSet {ActP : Type vP} {ActO : Type vO} {C : Type vC} {R : Type vR}
    (T : Set (Trace (ProdAct ActP ActO C R))) : Set (Trace (ProgAct ActP C R)) :=
  (fun t ↦ t.filterMap ProdAct.toProg?) '' T

/-- Membership in `projExtSet T`. -/
theorem mem_projExtSet_iff {ActP : Type vP} {ActO : Type vO} {C : Type vC} {R : Type vR}
    (T : Set (Trace (ProdAct ActP ActO C R))) (y : Trace (ProgAct ActP C R)) :
    y ∈ projExtSet T ↔ ∃ t ∈ T, t.filterMap ProdAct.toProg? = y := by rfl

/-- Projection of a set of `P × O` traces onto `Σ_P`. -/
noncomputable def projProgSet {ActP : Type vP} {ActO : Type vO} {C : Type vC} {R : Type vR}
    (T : Set (Trace (ProdAct ActP ActO C R))) : Set (Trace ActP) :=
  (fun t ↦ t.filterMap ProdAct.toProgOnly?) '' T

/-- Membership in `projProgSet T`. -/
theorem mem_projProgSet_iff {ActP : Type vP} {ActO : Type vO} {C : Type vC} {R : Type vR}
    (T : Set (Trace (ProdAct ActP ActO C R))) (y : Trace ActP) :
    y ∈ projProgSet T ↔ ∃ t ∈ T, t.filterMap ProdAct.toProgOnly? = y := by rfl

/-- Equality of `Γ_P`-projected trace sets implies equality of `Σ_P`-projected trace sets. -/
theorem projProgSet_eq_of_projExtSet_eq
    {ActP : Type vP} {Act₁ : Type v₁} {Act₂ : Type v₂} {C : Type vC} {R : Type vR}
    {T₁ : Set (Trace (ProdAct ActP Act₁ C R))} {T₂ : Set (Trace (ProdAct ActP Act₂ C R))}
    (h : projExtSet T₁ = projExtSet T₂) : projProgSet T₁ = projProgSet T₂ := by
  have hmap : (fun t : Trace (ProgAct ActP C R) ↦ t.filterMap Sum.getLeft?) '' projExtSet T₁ =
      (fun t : Trace (ProgAct ActP C R) ↦ t.filterMap Sum.getLeft?) '' projExtSet T₂ :=
    congrArg _ h
  have hcomp₁ : (fun t : Trace (ProgAct ActP C R) ↦ t.filterMap Sum.getLeft?) '' projExtSet T₁ =
      projProgSet T₁ := by
    rw [projExtSet, projProgSet, Set.image_image]
    congr 1
    funext t
    rw [Trace.filterMap_filterMap]
    congr 1
    funext a
    exact ProdAct.toProg?_bind_getLeft? a
  have hcomp₂ : (fun t : Trace (ProgAct ActP C R) ↦ t.filterMap Sum.getLeft?) '' projExtSet T₂ =
      projProgSet T₂ := by
    rw [projExtSet, projProgSet, Set.image_image]
    congr 1
    funext t
    rw [Trace.filterMap_filterMap]
    congr 1
    funext a
    exact ProdAct.toProg?_bind_getLeft? a
  rw [hcomp₁, hcomp₂] at hmap
  exact hmap

/-- Strong observational refinement `O₁ ≤_S O₂` (Definition, Section 3 of `arXiv:2107.14509`):
for every deterministic program `P` over `Γ_P = Σ_P ∪ C ∪ R` and every deterministic scheduler
`S₁` admitted by `P × O₁`, there exists a deterministic scheduler `S₂` admitted by `P × O₂`
with `T(P × O₁, S₁) | Σ_P = T(P × O₂, S₂) | Σ_P`. -/
def StrongObsRefines.{uP', vP', u₁', u₂', v₁', v₂', vC', vR'}
    {Q₁ : Type u₁'} {Q₂ : Type u₂'}
    {Act₁ : Type v₁'} {Act₂ : Type v₂'} {C : Type vC'} {R : Type vR'}
    (O₁ : PointedLTS Q₁ (ObjAct Act₁ C R))
    (O₂ : PointedLTS Q₂ (ObjAct Act₂ C R)) : Prop :=
  ∀ (QP : Type uP') (ActP : Type vP') (P : PointedLTS QP (ProgAct ActP C R)),
    P.IsDeterministic →
    ∀ (S₁ : Scheduler (ProdAct ActP Act₁ C R)),
      IsDeterministicScheduler S₁ → IsAdmitted (syncProd P O₁) S₁ →
      ∃ (S₂ : Scheduler (ProdAct ActP Act₂ C R)),
        IsDeterministicScheduler S₂ ∧ IsAdmitted (syncProd P O₂) S₂ ∧
        projProgSet (schedTraces (syncProd P O₁) S₁) =
          projProgSet (schedTraces (syncProd P O₂) S₂)

/-- Characterization of `StrongObsRefines`. -/
theorem strongObsRefines_iff.{uP', vP', u₁', u₂', v₁', v₂', vC', vR'}
    {Q₁ : Type u₁'} {Q₂ : Type u₂'}
    {Act₁ : Type v₁'} {Act₂ : Type v₂'} {C : Type vC'} {R : Type vR'}
    (O₁ : PointedLTS Q₁ (ObjAct Act₁ C R))
    (O₂ : PointedLTS Q₂ (ObjAct Act₂ C R)) :
    StrongObsRefines.{uP', vP'} O₁ O₂ ↔
      ∀ (QP : Type uP') (ActP : Type vP') (P : PointedLTS QP (ProgAct ActP C R)),
        P.IsDeterministic →
        ∀ (S₁ : Scheduler (ProdAct ActP Act₁ C R)),
          IsDeterministicScheduler S₁ → IsAdmitted (syncProd P O₁) S₁ →
          ∃ (S₂ : Scheduler (ProdAct ActP Act₂ C R)),
            IsDeterministicScheduler S₂ ∧ IsAdmitted (syncProd P O₂) S₂ ∧
            projProgSet (schedTraces (syncProd P O₁) S₁) =
              projProgSet (schedTraces (syncProd P O₂) S₂) := by rfl

/-- A `Γ`-forward simulation from `A₁` to `A₂` (Definition, Section 3 of `arXiv:2107.14509`). -/
structure IsForwardSimulation {Q₁ : Type u₁} {Q₂ : Type u₂}
    {Act₁ : Type v₁} {Act₂ : Type v₂} {Γ : Type vΓ}
    (A₁ : PointedLTS Q₁ (Act₁ ⊕ Γ)) (A₂ : PointedLTS Q₂ (Act₂ ⊕ Γ))
    (F : Q₁ → Q₂ → Prop) : Prop where
  /-- The initial states are related by `F`. -/
  init_rel : F A₁.init A₂.init
  /-- Every single step of `A₁` from related states is matched by a finite multistep of `A₂`
  with identical `Γ`-projection, preserving `F`. -/
  step : ∀ s₁ s₂, F s₁ s₂ → ∀ a s₁', A₁.Tr s₁ a s₁' →
    ∃ (α : List (Act₂ ⊕ Γ)) (s₂' : Q₂),
      [a].filterMap Sum.getRight? = α.filterMap Sum.getRight? ∧
      A₂.toLTS.MTr s₂ α s₂' ∧
      F s₁' s₂'

/-- A progressive `Γ`-forward simulation from `A₁` to `A₂` (Definition, Section 4 of
`arXiv:2107.14509`): a `Γ`-forward simulation paired with a well-founded relation `lt` (`≪`) on
`Q₁` that strictly decreases on every stuttering (`α = ε`) step. -/
structure IsProgressiveForwardSimulation {Q₁ : Type u₁} {Q₂ : Type u₂}
    {Act₁ : Type v₁} {Act₂ : Type v₂} {Γ : Type vΓ}
    (A₁ : PointedLTS Q₁ (Act₁ ⊕ Γ)) (A₂ : PointedLTS Q₂ (Act₂ ⊕ Γ))
    (F : Q₁ → Q₂ → Prop) (lt : Q₁ → Q₁ → Prop) : Prop where
  /-- The ordering `≪` on `Q₁` is well-founded. -/
  wf : WellFounded lt
  /-- The initial states are related by `F`. -/
  init_rel : F A₁.init A₂.init
  /-- Every step of `A₁` is matched by a multistep `α` of `A₂` with the same `Γ`-projection
  preserving `F`, and if `α = ε` then the concrete state decreases under `lt`. -/
  step : ∀ s₁ s₂, F s₁ s₂ → ∀ a s₁', A₁.Tr s₁ a s₁' →
    ∃ (α : List (Act₂ ⊕ Γ)) (s₂' : Q₂),
      [a].filterMap Sum.getRight? = α.filterMap Sum.getRight? ∧
      A₂.toLTS.MTr s₂ α s₂' ∧
      F s₁' s₂' ∧
      (α = [] → lt s₁' s₁)

/-- Every progressive `Γ`-forward simulation is in particular a `Γ`-forward simulation. -/
theorem IsProgressiveForwardSimulation.toForwardSimulation {Q₁ : Type u₁} {Q₂ : Type u₂}
    {Act₁ : Type v₁} {Act₂ : Type v₂} {Γ : Type vΓ}
    {A₁ : PointedLTS Q₁ (Act₁ ⊕ Γ)} {A₂ : PointedLTS Q₂ (Act₂ ⊕ Γ)}
    {F : Q₁ → Q₂ → Prop} {lt : Q₁ → Q₁ → Prop}
    (h : IsProgressiveForwardSimulation A₁ A₂ F lt) :
    IsForwardSimulation A₁ A₂ F where
  init_rel := h.init_rel
  step s₁ s₂ hF a s₁' htr := by
    obtain ⟨α, s₂', hproj, hmtr, hF', _⟩ := h.step s₁ s₂ hF a s₁' htr
    exact ⟨α, s₂', hproj, hmtr, hF'⟩

end Papers.arxiv_2107_14509
