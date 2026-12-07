module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago Soares, Mário Pereira, "A Framework
   for the Automated Verification of Algebraic Effects and Handlers (extended version)",
   arXiv:2302.01265, https://arxiv.org/abs/2302.01265. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Control.Monad.Free
public import Cslib.Foundations.Control.Monad.Free.Effects
public import Cslib.Foundations.Control.Monad.Free.Fold
public import CslibFrontier.DataStructure.StateTransition
public import CslibFrontier.DataStructure.StateTransition.Hoare

/-!
# Core Definitions for Automated Verification of Algebraic Effects and Handlers

This module defines the semantic framework underlying Tiago Soares and Mário Pereira,
*A Framework for the Automated Verification of Algebraic Effects and Handlers (extended version)*
(`arXiv:2302.01265`), built directly on `Cslib.FreeM`, `Cslib.FreeM.StateF`,
`Cslib.FreeM.foldFreeM`, and `Cslib.DataStructure.StateTransitionSpec`.

## Main definitions

- `StateEff`, `EffComp`: stateful computations performing algebraic effects, built as
  `Cslib.FreeM (StateEff σ E) α` combining `Cslib.FreeM.StateF σ` with effect signature `E`.
- `EmptyEff`, `runClosed`: closed computations with no unhandled algebraic effects.
- `Protocol`: effect protocols with client preconditions `pre` and server postconditions `post`
  (Sections 3.1 and 4.1, Appendix A Fig. 8).
- `Protocol.toStateTransitionSpec`, `toStateClient`: canonical bridge from effect protocols and
  `EffComp` trees to `Cslib.DataStructure.StateTransitionSpec` and its Hoare logic.
- `ClientWP`, `ClientVerifies`: weakest-precondition client verification against a protocol
  (Section 4.1).
- `HandlerError`, `ContEff`, `HandlerEff`, `HandlerBranch`, `DeepHandler`: deep effect handlers
  with ambient mutable state, outer effects, and one-shot delimited continuations (`continue`).
- `runBranch`, `handleDeep`: operational semantics of deep handlers via `Cslib.FreeM.foldFreeM`,
  enforcing one-shot continuation linearity (`HandlerError.continuationAlreadyResumed`).
- `ContSpec`, `BranchVerifies`, `DeepHandlerVerifies`: WhyML defunctionalized continuation
  verification conditions (`_valid`, `pre`, `post`, `try_ensures`; Sections 4.3–4.4, Fig. 3).
-/

public section

namespace Papers.arxiv_2302_01265

universe u v v' w

/-! ### Stateful Algebraic Effect Computations -/

/-- The combined effect signature of ambient mutable state `Cslib.FreeM.StateF σ` and a
user-declared algebraic effect signature `E : Type u → Type v`. -/
inductive StateEff (σ : Type u) (E : Type u → Type v) (ι : Type u) : Type (max u v) where
  /-- Read or write the ambient mutable state `σ`. -/
  | state : Cslib.FreeM.StateF σ ι → StateEff σ E ι
  /-- Perform an algebraic effect operation in `E`. -/
  | eff : E ι → StateEff σ E ι

/-- A stateful computation over ambient state `σ` and algebraic effect signature `E`,
represented as a `Cslib.FreeM` computation tree. -/
abbrev EffComp (σ : Type u) (E : Type u → Type v) (α : Type w) :
    Type (max (u + 1) v w) :=
  Cslib.FreeM (StateEff σ E) α

/-- The empty algebraic effect signature (no unhandled effects). -/
inductive EmptyEff : Type u → Type u where

/-- Read the ambient mutable state. -/
def getState {σ : Type u} {E : Type u → Type v} : EffComp σ E σ :=
  Cslib.FreeM.lift (.state .get)

/-- Overwrite the ambient mutable state. -/
def setState {σ : Type u} {E : Type u → Type v} (s : σ) : EffComp σ E PUnit :=
  Cslib.FreeM.lift (.state (.set s))

/-- Update the ambient mutable state via a pure transition function. -/
def modifyState {σ : Type u} {E : Type u → Type v} (f : σ → σ) : EffComp σ E PUnit :=
  getState.bind fun s => setState (f s)

/-- Perform an algebraic effect operation `op : E ι` (`perform E x` in OCaml). -/
def perform {σ : Type u} {E : Type u → Type v} {ι : Type u} (op : E ι) :
    EffComp σ E ι :=
  Cslib.FreeM.lift (.eff op)

@[simp]
theorem foldFreeM_getState {σ : Type u} {E : Type u → Type v} {β : Type w}
    (onVal : σ → β)
    (onEff : {ι : Type u} → StateEff σ E ι → (ι → β) → β) :
    Cslib.FreeM.foldFreeM onVal onEff (getState (σ := σ) (E := E)) =
      onEff (.state .get) onVal := by rfl

@[simp]
theorem foldFreeM_setState {σ : Type u} {E : Type u → Type v} {β : Type w}
    (s : σ) (onVal : PUnit → β)
    (onEff : {ι : Type u} → StateEff σ E ι → (ι → β) → β) :
    Cslib.FreeM.foldFreeM onVal onEff (setState (σ := σ) (E := E) s) =
      onEff (.state (.set s)) onVal := by rfl

@[simp]
theorem foldFreeM_modifyState {σ : Type u} {E : Type u → Type v} {β : Type w}
    (f : σ → σ) (onVal : PUnit → β)
    (onEff : {ι : Type u} → StateEff σ E ι → (ι → β) → β) :
    Cslib.FreeM.foldFreeM onVal onEff (modifyState (σ := σ) (E := E) f) =
      onEff (.state .get) (fun s => onEff (.state (.set (f s))) onVal) := by rfl

@[simp]
theorem foldFreeM_perform {σ : Type u} {E : Type u → Type v} {ι : Type u} {β : Type w}
    (op : E ι) (onVal : ι → β)
    (onEff : {ι' : Type u} → StateEff σ E ι' → (ι' → β) → β) :
    Cslib.FreeM.foldFreeM onVal onEff (perform (σ := σ) op) =
      onEff (.eff op) onVal := by rfl

/-- Execute a closed stateful computation (`E = EmptyEff`) from an initial state `s₀`,
returning the final value and final state. -/
def runClosed {σ : Type u} {α : Type w} : EffComp σ EmptyEff α → σ → α × σ
  | .pure a, s => (a, s)
  | .liftBind (.state .get) k, s => runClosed (k s) s
  | .liftBind (.state (.set s')) k, _ => runClosed (k .unit) s'
  | .liftBind (.eff e) _, _ => nomatch e

@[simp]
theorem runClosed_pure {σ : Type u} {α : Type w} (a : α) (s : σ) :
    runClosed (pure a : EffComp σ EmptyEff α) s = (a, s) := by rfl

@[simp]
theorem runClosed_getState {σ : Type u} (s : σ) :
    runClosed (getState (E := EmptyEff)) s = (s, s) := by rfl

@[simp]
theorem runClosed_setState {σ : Type u} (s' s : σ) :
    runClosed (setState (E := EmptyEff) s') s = (.unit, s') := by rfl

@[simp]
theorem runClosed_bind {σ : Type u} {α β : Type w}
    (c : EffComp σ EmptyEff α) (f : α → EffComp σ EmptyEff β) (s : σ) :
    runClosed (c >>= f) s =
      let p := runClosed c s
      runClosed (f p.1) p.2 := by
  induction c generalizing s with
  | pure a => rfl
  | liftBind op k ih =>
    cases op with
    | state sop =>
      cases sop with
      | get => exact ih s s
      | set s' => exact ih .unit s'
    | eff e => cases e

@[simp]
theorem runClosed_map {σ : Type u} {α β : Type w}
    (f : α → β) (c : EffComp σ EmptyEff α) (s : σ) :
    runClosed (f <$> c) s = (f (runClosed c s).1, (runClosed c s).2) := by
  change runClosed (c.map f) s = _
  rw [← Cslib.FreeM.bind_pure_comp, Cslib.FreeM.bind_eq_bind, runClosed_bind]
  rfl

@[simp]
theorem runClosed_modifyState {σ : Type u} (f : σ → σ) (s : σ) :
    runClosed (modifyState (E := EmptyEff) f) s = (.unit, f s) := by
  unfold modifyState
  rw [Cslib.FreeM.bind_eq_bind, runClosed_bind]
  simp

/-! ### Effect Protocols and Client Verification (Sections 3.1, 4.1, Fig. 8) -/

/-- A protocol governing communication between `Client` (`perform`) and `Server` (`continue`)
for an effect signature `E` over ambient state `σ`.

- `pre op s` is the protocol precondition that `Client` must establish before performing `op`
  in state `s`.
- `post op effState resumeState reply` is the protocol postcondition (including any `modifies`
  frame constraints) that `Server` must establish when resuming the continuation with `reply`
  in state `resumeState`, given that `op` was performed in state `effState`. -/
@[ext]
structure Protocol (σ : Type u) (E : Type u → Type v) where
  /-- Precondition checked at `perform op` in state `s`. -/
  pre : {ι : Type u} → E ι → σ → Prop
  /-- Postcondition checked at `continue k reply`, relating `effState`, `resumeState`,
  and `reply`. -/
  post : {ι : Type u} → E ι → σ → σ → ι → Prop

/-- The trivial protocol for `EmptyEff`. -/
def emptyProtocol (σ : Type u) : Protocol σ EmptyEff where
  pre e _ := nomatch e
  post e _ _ _ := nomatch e

/-- Conjoin an unmodified-state frame invariant `frame : σ → σ → Prop` onto a protocol's
postcondition (corresponding to the `modifies` clause in GOSPEL protocols). -/
def Protocol.withFrame {σ : Type u} {E : Type u → Type v} (P : Protocol σ E)
    (frame : σ → σ → Prop) : Protocol σ E where
  pre op s := P.pre op s
  post op s s' r := P.post op s s' r ∧ frame s s'

@[simp]
theorem Protocol.withFrame_pre {σ : Type u} {E : Type u → Type v} {ι : Type u}
    (P : Protocol σ E) (frame : σ → σ → Prop) (op : E ι) (s : σ) :
    (P.withFrame frame).pre op s ↔ P.pre op s := by rfl

theorem Protocol.withFrame_post_iff {σ : Type u} {E : Type u → Type v} {ι : Type u}
    (P : Protocol σ E) (frame : σ → σ → Prop) (op : E ι) (s s' : σ) (r : ι) :
    (P.withFrame frame).post op s s' r ↔ P.post op s s' r ∧ frame s s' := by rfl

/-- Weakest-precondition verification of a stateful client computation `c : EffComp σ E α`
against protocol `P` and postcondition `Post : σ → α → Prop` (Section 4.1).

Each `perform e` is replaced by its protocol specification (`val perform_E`): `P.pre e s`
must hold at the call site, and the continuation must satisfy `ClientWP` for every
`Server`-supplied `(s', reply)` satisfying `P.post e s s' reply`. -/
def ClientWP {σ : Type u} {E : Type u → Type v} {α : Type w}
    (P : Protocol σ E) (Post : σ → α → Prop) : EffComp σ E α → σ → Prop
  | .pure a, s => Post s a
  | .liftBind (.state .get) k, s => ClientWP P Post (k s) s
  | .liftBind (.state (.set s')) k, _ => ClientWP P Post (k .unit) s'
  | .liftBind (.eff e) k, s =>
      P.pre e s ∧ ∀ s' reply, P.post e s s' reply → ClientWP P Post (k reply) s'

@[simp]
theorem clientWP_pure {σ : Type u} {E : Type u → Type v} {α : Type w}
    (P : Protocol σ E) (Post : σ → α → Prop) (a : α) (s : σ) :
    ClientWP P Post (pure a) s ↔ Post s a := by rfl

@[simp]
theorem clientWP_getState {σ : Type u} {E : Type u → Type v}
    (P : Protocol σ E) (Post : σ → σ → Prop) (s : σ) :
    ClientWP P Post getState s ↔ Post s s := by rfl

@[simp]
theorem clientWP_setState {σ : Type u} {E : Type u → Type v}
    (P : Protocol σ E) (Post : σ → PUnit → Prop) (s' s : σ) :
    ClientWP P Post (setState s') s ↔ Post s' .unit := by rfl

@[simp]
theorem clientWP_modifyState {σ : Type u} {E : Type u → Type v}
    (P : Protocol σ E) (Post : σ → PUnit → Prop) (f : σ → σ) (s : σ) :
    ClientWP P Post (modifyState f) s ↔ Post (f s) .unit := by rfl

theorem clientWP_perform_iff {σ : Type u} {E : Type u → Type v} {ι : Type u}
    (P : Protocol σ E) (Post : σ → ι → Prop) (e : E ι) (s : σ) :
    ClientWP P Post (perform e) s ↔
      P.pre e s ∧ ∀ s' reply, P.post e s s' reply → Post s' reply := by rfl

theorem clientWP_liftBind_get {σ : Type u} {E : Type u → Type v} {α : Type w}
    (P : Protocol σ E) (Post : σ → α → Prop) (k : σ → EffComp σ E α) (s : σ) :
    ClientWP P Post (.liftBind (.state .get) k) s ↔ ClientWP P Post (k s) s := by rfl

theorem clientWP_liftBind_set {σ : Type u} {E : Type u → Type v} {α : Type w}
    (P : Protocol σ E) (Post : σ → α → Prop) (s' : σ) (k : PUnit → EffComp σ E α) (s : σ) :
    ClientWP P Post (.liftBind (.state (.set s')) k) s ↔ ClientWP P Post (k .unit) s' := by rfl

theorem clientWP_liftBind_eff_iff {σ : Type u} {E : Type u → Type v} {α : Type w}
    {ι : Type u} (P : Protocol σ E) (Post : σ → α → Prop)
    (e : E ι) (k : ι → EffComp σ E α) (s : σ) :
    ClientWP P Post (.liftBind (.eff e) k) s ↔
      P.pre e s ∧ ∀ s' reply, P.post e s s' reply → ClientWP P Post (k reply) s' := by rfl

@[simp]
theorem clientWP_bind_getState {σ : Type u} {E : Type u → Type v} {α : Type u}
    (P : Protocol σ E) (Post : σ → α → Prop) (k : σ → EffComp σ E α) (s : σ) :
    ClientWP P Post (getState >>= k) s ↔ ClientWP P Post (k s) s := by rfl

@[simp]
theorem clientWP_bind_setState {σ : Type u} {E : Type u → Type v} {α : Type u}
    (P : Protocol σ E) (Post : σ → α → Prop) (s' : σ) (k : PUnit → EffComp σ E α) (s : σ) :
    ClientWP P Post (setState s' >>= k) s ↔ ClientWP P Post (k .unit) s' := by rfl

@[simp]
theorem clientWP_bind_modifyState {σ : Type u} {E : Type u → Type v} {α : Type u}
    (P : Protocol σ E) (Post : σ → α → Prop) (f : σ → σ) (k : PUnit → EffComp σ E α) (s : σ) :
    ClientWP P Post (modifyState f >>= k) s ↔ ClientWP P Post (k .unit) (f s) := by rfl

theorem clientWP_bind_perform_iff {σ : Type u} {E : Type u → Type v} {ι α : Type u}
    (P : Protocol σ E) (Post : σ → α → Prop)
    (e : E ι) (k : ι → EffComp σ E α) (s : σ) :
    ClientWP P Post (perform e >>= k) s ↔
      P.pre e s ∧ ∀ s' reply, P.post e s s' reply → ClientWP P Post (k reply) s' := by rfl

/-- Postcondition monotonicity (rule of consequence) for `ClientWP`. -/
theorem ClientWP.mono {σ : Type u} {E : Type u → Type v} {α : Type w}
    {P : Protocol σ E} {Post Post' : σ → α → Prop} {c : EffComp σ E α} {s : σ}
    (h : ClientWP P Post c s) (himp : ∀ s' a, Post s' a → Post' s' a) :
    ClientWP P Post' c s := by
  induction c generalizing s with
  | pure a => exact himp s a h
  | liftBind op k ih =>
    cases op with
    | state sop =>
      cases sop with
      | get => exact ih s h
      | set s' => exact ih .unit h
    | eff e =>
      exact ⟨h.1, fun s' r hpost => ih r (h.2 s' r hpost)⟩

/-- Sequential composition (`bind`) rule for `ClientWP`. -/
theorem ClientWP.bind {σ : Type u} {E : Type u → Type v} {α β : Type w}
    {P : Protocol σ E} {Mid : σ → α → Prop} {Post : σ → β → Prop}
    {c : EffComp σ E α} {f : α → EffComp σ E β} {s : σ}
    (hc : ClientWP P Mid c s) (hf : ∀ s' a, Mid s' a → ClientWP P Post (f a) s') :
    ClientWP P Post (c.bind f) s := by
  induction c generalizing s with
  | pure a => exact hf s a hc
  | liftBind op k ih =>
    cases op with
    | state sop =>
      cases sop with
      | get => exact ih s hc
      | set s' => exact ih .unit hc
    | eff e =>
      exact ⟨hc.1, fun s' r hpost => ih r (hc.2 s' r hpost)⟩

/-- Functor `map` rule for `ClientWP`. -/
theorem ClientWP.map {σ : Type u} {E : Type u → Type v} {α β : Type w}
    {P : Protocol σ E} {Post : σ → β → Prop} {f : α → β} {c : EffComp σ E α} {s : σ}
    (h : ClientWP P (fun s' a => Post s' (f a)) c s) :
    ClientWP P Post (c.map f) s := by
  rw [← Cslib.FreeM.bind_pure_comp]
  exact h.bind fun _ _ ha => ha

/-- Protocol weakening (strengthening `pre` / weakening `post`) for `ClientWP`. -/
theorem ClientWP.weakenProtocol {σ : Type u} {E : Type u → Type v} {α : Type w}
    {P P' : Protocol σ E} {Post : σ → α → Prop} {c : EffComp σ E α} {s : σ}
    (h : ClientWP P Post c s)
    (hpre : ∀ {ι} (e : E ι) s', P.pre e s' → P'.pre e s')
    (hpost : ∀ {ι} (e : E ι) s₁ s₂ (r : ι), P.pre e s₁ → P'.post e s₁ s₂ r → P.post e s₁ s₂ r) :
    ClientWP P' Post c s := by
  induction c generalizing s with
  | pure a => exact h
  | liftBind op k ih =>
    cases op with
    | state sop =>
      cases sop with
      | get => exact ih s h
      | set s' => exact ih .unit h
    | eff e =>
      exact ⟨hpre e s h.1, fun s' r hp' => ih r (h.2 s' r (hpost e s s' r h.1 hp'))⟩

/-- Closed-computation soundness of `ClientWP`: for `E = EmptyEff`, `ClientWP` holds iff
the actual execution `runClosed c s` satisfies `Post`. -/
theorem clientWP_empty_iff_runClosed {σ : Type u} {α : Type w}
    (Post : σ → α → Prop) (c : EffComp σ EmptyEff α) (s : σ) :
    ClientWP (emptyProtocol σ) Post c s ↔ Post (runClosed c s).2 (runClosed c s).1 := by
  induction c generalizing s with
  | pure a => rfl
  | liftBind op k ih =>
    cases op with
    | state sop =>
      cases sop with
      | get => exact ih s s
      | set s' => exact ih .unit s'
    | eff e => cases e

/-- Full client contract verification parameterized by the initial state `s₀` (`old` state
in GOSPEL/WhyML), supporting both global protocols (`fun _ => P`) and local protocols that
reference the enclosing function's entry state `old` (as in Koda-Ruskey, Fig. 2). -/
def ClientVerifies {σ : Type u} {E : Type u → Type v} {α : Type w}
    (P : σ → Protocol σ E) (Pre : σ → Prop) (c : EffComp σ E α)
    (Post : σ → σ → α → Prop) : Prop :=
  ∀ s₀, Pre s₀ → ClientWP (P s₀) (Post s₀) c s₀

theorem clientVerifies_iff {σ : Type u} {E : Type u → Type v} {α : Type w}
    (P : σ → Protocol σ E) (Pre : σ → Prop) (c : EffComp σ E α)
    (Post : σ → σ → α → Prop) :
    ClientVerifies P Pre c Post ↔ ∀ s₀, Pre s₀ → ClientWP (P s₀) (Post s₀) c s₀ := by rfl

/-! ### Bridge to `Cslib.DataStructure.StateTransitionSpec` -/

/-- Packed operations for viewing a stateful effect signature `StateEff σ E` as a
`Cslib.DataStructure.StateTransitionSpec`. -/
inductive StateEffOp (σ : Type u) (E : Type u → Type v) : Type (max (u + 1) v) where
  /-- Ambient state read operation. -/
  | get : StateEffOp σ E
  /-- Ambient state write operation. -/
  | set : σ → StateEffOp σ E
  /-- Algebraic effect operation paired with its reply type. -/
  | eff (ι : Type u) (op : E ι) : StateEffOp σ E

/-- Reply type of each packed `StateEffOp`. -/
@[expose]
def StateEffOp.Result {σ : Type u} {E : Type u → Type v} : StateEffOp σ E → Type u
  | .get => σ
  | .set _ => PUnit
  | .eff ι _ => ι

/-- View a stateful effect protocol `P : Protocol σ E` as a canonical
`Cslib.DataStructure.StateTransitionSpec` from `CslibFrontier`. -/
@[expose]
def Protocol.toStateTransitionSpec {σ : Type u} {E : Type u → Type v}
    (P : Protocol σ E) : Cslib.DataStructure.StateTransitionSpec.{u, max (u + 1) v, u} where
  State := σ
  Op := StateEffOp σ E
  Result := StateEffOp.Result
  valid s
    | .get => True
    | .set _ => True
    | .eff _ op => P.pre op s
  step s
    | .get, s', a => s' = s ∧ a = s
    | .set s₁, s', a => s' = s₁ ∧ a = .unit
    | .eff _ op, s', a => P.post op s s' a

/-- Embed an `EffComp σ E α` tree into the adaptive client monad
`(P.toStateTransitionSpec).Client α` via `Cslib.FreeM.foldFreeM`. -/
def toStateClient {σ : Type u} {E : Type u → Type v} {α : Type w}
    (P : Protocol σ E) (c : EffComp σ E α) :
    (P.toStateTransitionSpec).Client α :=
  Cslib.FreeM.foldFreeM
    (fun a => .pure a)
    (fun {ι} op k =>
      match op with
      | .state sop =>
        match sop with
        | .get => .liftBind (StateEffOp.get : P.toStateTransitionSpec.Op) k
        | .set s' => .liftBind (StateEffOp.set s' : P.toStateTransitionSpec.Op) k
      | .eff e => .liftBind (StateEffOp.eff ι e : P.toStateTransitionSpec.Op) k)
    c

@[simp]
theorem toStateClient_pure {σ : Type u} {E : Type u → Type v} {α : Type w}
    (P : Protocol σ E) (a : α) :
    toStateClient P (pure a : EffComp σ E α) = .pure a := by rfl

theorem toStateClient_liftBind_get {σ : Type u} {E : Type u → Type v} {α : Type w}
    (P : Protocol σ E) (k : σ → EffComp σ E α) :
    toStateClient P (.liftBind (.state .get) k) =
      .liftBind (StateEffOp.get : P.toStateTransitionSpec.Op) (fun s => toStateClient P (k s)) := by
  rfl

theorem toStateClient_liftBind_set {σ : Type u} {E : Type u → Type v} {α : Type w}
    (P : Protocol σ E) (s' : σ) (k : PUnit → EffComp σ E α) :
    toStateClient P (.liftBind (.state (.set s')) k) =
      .liftBind (StateEffOp.set s' : P.toStateTransitionSpec.Op)
        (fun u => toStateClient P (k u)) := by
  rfl

theorem toStateClient_liftBind_eff {σ : Type u} {E : Type u → Type v} {α : Type w}
    {ι : Type u} (P : Protocol σ E) (e : E ι) (k : ι → EffComp σ E α) :
    toStateClient P (.liftBind (.eff e) k) =
      .liftBind (StateEffOp.eff ι e : P.toStateTransitionSpec.Op)
        (fun r => toStateClient P (k r)) := by
  rfl

/-! ### Deep Handlers and Defunctionalized One-Shot Continuations (Sections 4.2–4.4, Fig. 3) -/

/-- Runtime error raised if a handler attempts to resume a one-shot continuation more than once
(modeling OCaml 5's `Effect.Continuation_already_resumed` exception, Section 4.3). -/
inductive HandlerError : Type where
  /-- Attempted second invocation of `continue` on an already-resumed continuation. -/
  | continuationAlreadyResumed : HandlerError
  deriving DecidableEq, Repr

/-- Single-operation signature for invoking `continue k reply` inside a handler branch. -/
inductive ContEff (ι : Type u) (β : Type u) : Type u → Type u where
  /-- Resume the suspended continuation `k` with reply value `reply : ι`, returning `β`. -/
  | continueOp : ι → ContEff ι β β

/-- Operations available inside an effect handler branch for an effect with reply type `ι`
and handler return type `β`, producing outer effects in `G` over ambient state `σ`. -/
inductive HandlerEff (σ : Type u) (G : Type u → Type v') (ι : Type u) (β : Type u) (γ : Type u) :
    Type (max u v') where
  /-- Read or write the ambient mutable state `σ`. -/
  | state : Cslib.FreeM.StateF σ γ → HandlerEff σ G ι β γ
  /-- Perform an outer algebraic effect in `G` (propagating beyond this handler). -/
  | outer : G γ → HandlerEff σ G ι β γ
  /-- Invoke `continue k reply` on the suspended delimited continuation `k`. -/
  | cont : ContEff ι β γ → HandlerEff σ G ι β γ

/-- Computations inside a handler branch for an effect returning `ι` and handler returning `β`. -/
abbrev HandlerComp (σ : Type u) (G : Type u → Type v') (ι : Type u) (β : Type u) :=
  Cslib.FreeM (HandlerEff σ G ι β)

/-- A handler branch body for an effect returning `ι`, inside a deep handler returning `β`. -/
abbrev HandlerBranch (σ : Type u) (G : Type u → Type v') (ι : Type u) (β : Type u) :
    Type (max (u + 1) v') :=
  HandlerComp σ G ι β β

/-- Read the ambient mutable state inside a handler branch. -/
def branchGet {σ : Type u} {G : Type u → Type v'} {ι β : Type u} :
    HandlerComp σ G ι β σ :=
  Cslib.FreeM.lift (.state .get)

/-- Overwrite the ambient mutable state inside a handler branch. -/
def branchSet {σ : Type u} {G : Type u → Type v'} {ι β : Type u} (s : σ) :
    HandlerComp σ G ι β PUnit :=
  Cslib.FreeM.lift (.state (.set s))

/-- Resume the suspended one-shot continuation with `reply` (`continue k reply`). -/
def continueK {σ : Type u} {G : Type u → Type v'} {ι β : Type u} (reply : ι) :
    HandlerComp σ G ι β β :=
  Cslib.FreeM.lift (.cont (.continueOp reply))

/-- Embed an outer-effectful computation `EffComp σ G γ` inside a handler branch
(used, for example, by `enum_eff r baton` inside the `Yield` handler of Fig. 2). -/
def embedInBranch {σ : Type u} {G : Type u → Type v'} {ι β : Type u} {γ : Type w}
    (c : EffComp σ G γ) : HandlerComp σ G ι β γ :=
  Cslib.FreeM.foldFreeM
    (fun a => .pure a)
    (fun op k =>
      match op with
      | .state sop => .liftBind (.state sop) k
      | .eff g => .liftBind (.outer g) k)
    c

@[simp]
theorem embedInBranch_pure {σ : Type u} {G : Type u → Type v'} {ι β : Type u} {γ : Type w}
    (a : γ) :
    embedInBranch (σ := σ) (G := G) (ι := ι) (β := β) (pure a) = pure a := by rfl

theorem embedInBranch_liftBind_state {σ : Type u} {G : Type u → Type v'} {ι β γ' : Type u}
    {γ : Type w} (sop : Cslib.FreeM.StateF σ γ') (k : γ' → EffComp σ G γ) :
    embedInBranch (σ := σ) (G := G) (ι := ι) (β := β) (.liftBind (.state sop) k) =
      .liftBind (.state sop)
        (fun x => embedInBranch (σ := σ) (G := G) (ι := ι) (β := β) (k x)) := by rfl

theorem embedInBranch_liftBind_eff {σ : Type u} {G : Type u → Type v'} {ι β γ' : Type u}
    {γ : Type w} (g : G γ') (k : γ' → EffComp σ G γ) :
    embedInBranch (σ := σ) (G := G) (ι := ι) (β := β) (.liftBind (.eff g) k) =
      .liftBind (.outer g)
        (fun x => embedInBranch (σ := σ) (G := G) (ι := ι) (β := β) (k x)) := by rfl

/-- A deep effect handler transforming computations with effects `E` and result type `α`
into computations with outer effects `G` and result type `β`, sharing ambient state `σ`. -/
structure DeepHandler (σ : Type u) (E : Type u → Type v) (G : Type u → Type v')
    (α : Type w) (β : Type u) where
  /-- Value branch executed when the handled computation returns normally without effects. -/
  onValue : α → EffComp σ G β
  /-- Effect branch executed when the handled computation performs `op : E ι`. -/
  onEffect : {ι : Type u} → E ι → HandlerComp σ G ι β β

/-- Execute a handler branch `b` against a concrete one-shot continuation `k`, with `valid`
tracking whether `k` has not yet been resumed (`k._valid` in Section 4.3).

On the first `.cont (.continueOp reply)`, `k reply` is executed and `valid` becomes `false`;
any subsequent `.cont (.continueOp _)` fails with `HandlerError.continuationAlreadyResumed`. -/
def runBranch {σ : Type u} {G : Type u → Type v'} {ι β : Type u}
    (b : HandlerComp σ G ι β β)
    (k : ι → EffComp σ G (Except HandlerError β)) (valid : Bool) :
    EffComp σ G (Except HandlerError β) :=
  match b with
  | .pure r => .pure (.ok r)
  | .liftBind (.state sop) rest =>
      .liftBind (.state sop) fun x => runBranch (rest x) k valid
  | .liftBind (.outer g) rest =>
      .liftBind (.eff g) fun x => runBranch (rest x) k valid
  | .liftBind (.cont (.continueOp reply)) rest =>
      if valid then
        (k reply).bind fun
          | .ok res => runBranch (rest res) k false
          | .error err => .pure (.error err)
      else
        .pure (.error .continuationAlreadyResumed)

@[simp]
theorem runBranch_pure {σ : Type u} {G : Type u → Type v'} {ι β : Type u}
    (r : β) (k : ι → EffComp σ G (Except HandlerError β)) (v : Bool) :
    runBranch (pure r : HandlerComp σ G ι β β) k v = pure (.ok r) := by rfl

theorem runBranch_liftBind_state {σ : Type u} {G : Type u → Type v'} {ι β γ : Type u}
    (sop : Cslib.FreeM.StateF σ γ) (rest : γ → HandlerBranch σ G ι β)
    (k : ι → EffComp σ G (Except HandlerError β)) (v : Bool) :
    runBranch (.liftBind (.state sop) rest) k v =
      .liftBind (.state sop) (fun x => runBranch (rest x) k v) := by rfl

theorem runBranch_liftBind_outer {σ : Type u} {G : Type u → Type v'} {ι β γ : Type u}
    (g : G γ) (rest : γ → HandlerBranch σ G ι β)
    (k : ι → EffComp σ G (Except HandlerError β)) (v : Bool) :
    runBranch (.liftBind (.outer g) rest) k v =
      .liftBind (.eff g) (fun x => runBranch (rest x) k v) := by rfl

theorem runBranch_liftBind_continue_true {σ : Type u} {G : Type u → Type v'} {ι β : Type u}
    (reply : ι) (rest : β → HandlerBranch σ G ι β)
    (k : ι → EffComp σ G (Except HandlerError β)) :
    runBranch (.liftBind (.cont (.continueOp reply)) rest) k true =
      (k reply) >>= (fun
        | .ok res => runBranch (rest res) k false
        | .error err => pure (.error err)) := by
  conv_lhs => unfold runBranch
  rfl

theorem runBranch_liftBind_continue_false {σ : Type u} {G : Type u → Type v'} {ι β : Type u}
    (reply : ι) (rest : β → HandlerBranch σ G ι β)
    (k : ι → EffComp σ G (Except HandlerError β)) :
    runBranch (.liftBind (.cont (.continueOp reply)) rest) k false =
      pure (.error .continuationAlreadyResumed) := by
  conv_lhs => unfold runBranch
  rfl

@[simp]
theorem runBranch_bind_get {σ : Type u} {G : Type u → Type v'} {ι β : Type u}
    (rest : σ → HandlerComp σ G ι β β)
    (k : ι → EffComp σ G (Except HandlerError β)) (v : Bool) :
    runBranch (branchGet >>= rest) k v = getState >>= fun x => runBranch (rest x) k v := by rfl

@[simp]
theorem runBranch_bind_set {σ : Type u} {G : Type u → Type v'} {ι β : Type u}
    (s' : σ) (rest : PUnit → HandlerComp σ G ι β β)
    (k : ι → EffComp σ G (Except HandlerError β)) (v : Bool) :
    runBranch (branchSet s' >>= rest) k v =
      setState s' >>= fun x => runBranch (rest x) k v := by rfl

@[simp]
theorem runBranch_continueK_true {σ : Type u} {G : Type u → Type v'} {ι β : Type u}
    (reply : ι) (k : ι → EffComp σ G (Except HandlerError β)) :
    runBranch (continueK reply) k true =
      (k reply) >>= (fun
        | .ok res => pure (.ok res)
        | .error err => pure (.error err)) := by
  conv_lhs => unfold continueK runBranch
  rfl

@[simp]
theorem runBranch_bind_continueK_true {σ : Type u} {G : Type u → Type v'} {ι β : Type u}
    (reply : ι) (rest : β → HandlerComp σ G ι β β)
    (k : ι → EffComp σ G (Except HandlerError β)) :
    runBranch (continueK reply >>= rest) k true =
      (k reply) >>= (fun
        | .ok res => runBranch (rest res) k false
        | .error err => pure (.error err)) := by
  conv_lhs => unfold continueK runBranch
  rfl

@[simp]
theorem runBranch_bind_continueK_false {σ : Type u} {G : Type u → Type v'} {ι β : Type u}
    (reply : ι) (rest : β → HandlerComp σ G ι β β)
    (k : ι → EffComp σ G (Except HandlerError β)) :
    runBranch (continueK reply >>= rest) k false =
      pure (.error .continuationAlreadyResumed) := by
  conv_lhs => unfold continueK runBranch
  rfl

/-- Deep-handler operational semantics defined via `Cslib.FreeM.foldFreeM`.

Because `foldFreeM` recursively wraps `k` with `handleDeep H`, the handler `H` remains
installed whenever a branch resumes `k` via `continue`. Each invocation of an effect branch
receives a fresh one-shot continuation token (`valid = true`). -/
def handleDeep {σ : Type u} {E : Type u → Type v} {G : Type u → Type v'}
    {α : Type w} {β : Type u}
    (H : DeepHandler σ E G α β) (c : EffComp σ E α) :
    EffComp σ G (Except HandlerError β) :=
  Cslib.FreeM.foldFreeM
    (fun a => (H.onValue a).map Except.ok)
    (fun op k =>
      match op with
      | .state sop => .liftBind (.state sop) k
      | .eff e => runBranch (H.onEffect e) k true)
    c

@[simp]
theorem handleDeep_pure {σ : Type u} {E : Type u → Type v} {G : Type u → Type v'}
    {α : Type w} {β : Type u} (H : DeepHandler σ E G α β) (a : α) :
    handleDeep H (pure a) = Except.ok <$> H.onValue a := by rfl

theorem handleDeep_liftBind_state {σ : Type u} {E : Type u → Type v} {G : Type u → Type v'}
    {α : Type w} {β γ : Type u} (H : DeepHandler σ E G α β)
    (sop : Cslib.FreeM.StateF σ γ) (k : γ → EffComp σ E α) :
    handleDeep H (.liftBind (.state sop) k) =
      .liftBind (.state sop) (fun x => handleDeep H (k x)) := by rfl

theorem handleDeep_liftBind_eff {σ : Type u} {E : Type u → Type v} {G : Type u → Type v'}
    {α : Type w} {β ι : Type u} (H : DeepHandler σ E G α β)
    (e : E ι) (k : ι → EffComp σ E α) :
    handleDeep H (.liftBind (.eff e) k) =
      runBranch (H.onEffect e) (fun x => handleDeep H (k x)) true := by rfl

@[simp]
theorem handleDeep_bind_perform {σ : Type u} {E : Type u → Type v} {G : Type u → Type v'}
    {α β ι : Type u} (H : DeepHandler σ E G α β)
    (e : E ι) (k : ι → EffComp σ E α) :
    handleDeep H (perform e >>= k) =
      runBranch (H.onEffect e) (fun x => handleDeep H (k x)) true := by rfl

@[simp]
theorem handleDeep_perform {σ : Type u} {E : Type u → Type v} {G : Type u → Type v'}
    {β ι : Type u} (H : DeepHandler σ E G ι β) (e : E ι) :
    handleDeep H (perform e) =
      runBranch (H.onEffect e) (fun x => Except.ok <$> H.onValue x) true := by rfl

/-! ### Defunctionalized Continuation Contract & WhyML Handler Verification (Sections 4.3–4.4) -/

/-- Defunctionalized specification of a WhyML `continuation 'a 'b` value
(`type continuation 'a 'b = abstract { mutable _valid : bool }` with axiomatized `pre` and
`post` predicates, Section 4.3). -/
@[ext]
structure ContSpec (σ : Type u) (ι : Type u) (β : Type u) where
  /-- Continuation precondition `pre k arg state`. -/
  pre : ι → σ → Prop
  /-- Continuation postcondition `post k arg old_state state result`. -/
  post : ι → σ → σ → β → Prop

/-- WhyML verification condition semantics for a handler branch `b : HandlerBranch σ G ι β`,
given outer protocol `Q`, defunctionalized continuation specification `kspec`, handler
postcondition `BPost`, current continuation validity flag `valid : Bool`, and current state `s`.

At `.cont (.continueOp reply)`, this enforces the exact `val continue` contract of Section 4.3:
1. `valid = true` (`requires { k._valid }`),
2. `kspec.pre reply s` (`requires { pre k arg state }`),
3. invalidation of `k._valid` (`valid := false`, `writes { k._valid, p }`), and
4. continuation of the branch for every `(s', res)` satisfying `kspec.post reply s s' res`. -/
def BranchVerifies {σ : Type u} {G : Type u → Type v'} {ι β : Type u}
    (Q : Protocol σ G) (kspec : ContSpec σ ι β) (BPost : σ → β → Prop) :
    HandlerComp σ G ι β β → Bool → σ → Prop
  | .pure r, _, s => BPost s r
  | .liftBind (.state .get) rest, v, s => BranchVerifies Q kspec BPost (rest s) v s
  | .liftBind (.state (.set s')) rest, v, _ => BranchVerifies Q kspec BPost (rest .unit) v s'
  | .liftBind (.outer g) rest, v, s =>
      Q.pre g s ∧ ∀ s' reply, Q.post g s s' reply →
        BranchVerifies Q kspec BPost (rest reply) v s'
  | .liftBind (.cont (.continueOp reply)) rest, v, s =>
      v = true ∧ kspec.pre reply s ∧
      ∀ s' res, kspec.post reply s s' res →
        BranchVerifies Q kspec BPost (rest res) false s'

@[simp]
theorem branchVerifies_pure {σ : Type u} {G : Type u → Type v'} {ι β : Type u}
    (Q : Protocol σ G) (kspec : ContSpec σ ι β) (BPost : σ → β → Prop)
    (r : β) (v : Bool) (s : σ) :
    BranchVerifies Q kspec BPost (pure r : HandlerComp σ G ι β β) v s ↔ BPost s r := by rfl

@[simp]
theorem branchVerifies_bind_get {σ : Type u} {G : Type u → Type v'} {ι β : Type u}
    (Q : Protocol σ G) (kspec : ContSpec σ ι β) (BPost : σ → β → Prop)
    (rest : σ → HandlerComp σ G ι β β) (v : Bool) (s : σ) :
    BranchVerifies Q kspec BPost (branchGet >>= rest) v s ↔
      BranchVerifies Q kspec BPost (rest s) v s := by rfl

@[simp]
theorem branchVerifies_bind_set {σ : Type u} {G : Type u → Type v'} {ι β : Type u}
    (Q : Protocol σ G) (kspec : ContSpec σ ι β) (BPost : σ → β → Prop)
    (s' : σ) (rest : PUnit → HandlerComp σ G ι β β) (v : Bool) (s : σ) :
    BranchVerifies Q kspec BPost (branchSet s' >>= rest) v s ↔
      BranchVerifies Q kspec BPost (rest .unit) v s' := by rfl

theorem branchVerifies_continueK_iff {σ : Type u} {G : Type u → Type v'} {ι β : Type u}
    (Q : Protocol σ G) (kspec : ContSpec σ ι β) (BPost : σ → β → Prop)
    (reply : ι) (v : Bool) (s : σ) :
    BranchVerifies Q kspec BPost (continueK reply) v s ↔
      v = true ∧ kspec.pre reply s ∧
        ∀ s' res, kspec.post reply s s' res → BPost s' res := by rfl

theorem branchVerifies_bind_continueK_iff {σ : Type u} {G : Type u → Type v'} {ι β : Type u}
    (Q : Protocol σ G) (kspec : ContSpec σ ι β) (BPost : σ → β → Prop)
    (reply : ι) (rest : β → HandlerComp σ G ι β β) (v : Bool) (s : σ) :
    BranchVerifies Q kspec BPost (continueK reply >>= rest) v s ↔
      v = true ∧ kspec.pre reply s ∧
        ∀ s' res, kspec.post reply s s' res →
          BranchVerifies Q kspec BPost (rest res) false s' := by rfl

theorem branchVerifies_liftBind_get {σ : Type u} {G : Type u → Type v'} {ι β : Type u}
    (Q : Protocol σ G) (kspec : ContSpec σ ι β) (BPost : σ → β → Prop)
    (rest : σ → HandlerBranch σ G ι β) (v : Bool) (s : σ) :
    BranchVerifies Q kspec BPost (.liftBind (.state .get) rest) v s ↔
      BranchVerifies Q kspec BPost (rest s) v s := by rfl

theorem branchVerifies_liftBind_set {σ : Type u} {G : Type u → Type v'} {ι β : Type u}
    (Q : Protocol σ G) (kspec : ContSpec σ ι β) (BPost : σ → β → Prop)
    (s' : σ) (rest : PUnit → HandlerBranch σ G ι β) (v : Bool) (s : σ) :
    BranchVerifies Q kspec BPost (.liftBind (.state (.set s')) rest) v s ↔
      BranchVerifies Q kspec BPost (rest .unit) v s' := by rfl

theorem branchVerifies_liftBind_outer_iff {σ : Type u} {G : Type u → Type v'}
    {ι β γ : Type u} (Q : Protocol σ G) (kspec : ContSpec σ ι β) (BPost : σ → β → Prop)
    (g : G γ) (rest : γ → HandlerBranch σ G ι β) (v : Bool) (s : σ) :
    BranchVerifies Q kspec BPost (.liftBind (.outer g) rest) v s ↔
      Q.pre g s ∧ ∀ s' reply, Q.post g s s' reply →
        BranchVerifies Q kspec BPost (rest reply) v s' := by rfl

theorem branchVerifies_liftBind_continue_iff {σ : Type u} {G : Type u → Type v'}
    {ι β : Type u} (Q : Protocol σ G) (kspec : ContSpec σ ι β) (BPost : σ → β → Prop)
    (reply : ι) (rest : β → HandlerBranch σ G ι β) (v : Bool) (s : σ) :
    BranchVerifies Q kspec BPost (.liftBind (.cont (.continueOp reply)) rest) v s ↔
      v = true ∧ kspec.pre reply s ∧
        ∀ s' res, kspec.post reply s s' res →
          BranchVerifies Q kspec BPost (rest res) false s' := by rfl

/-- Construct the defunctionalized continuation contract generated by `gen_k` in Section 4.4
and Appendix A Fig. 3 (`fig:try-trans`):
- `pre reply s := P.post op effState s reply` (the protocol's postcondition),
- `post _ _ s' res := HInv initState s' res` (the handler invariant `try_ensures`). -/
def handlerContSpec {σ : Type u} {E : Type u → Type v} {ι β : Type u}
    (P : Protocol σ E) (HInv : σ → σ → β → Prop)
    (op : E ι) (initState effState : σ) : ContSpec σ ι β where
  pre reply s := P.post op effState s reply
  post _ _ s' res := HInv initState s' res

@[simp]
theorem handlerContSpec_pre {σ : Type u} {E : Type u → Type v} {ι β : Type u}
    (P : Protocol σ E) (HInv : σ → σ → β → Prop)
    (op : E ι) (initState effState s : σ) (reply : ι) :
    (handlerContSpec P HInv op initState effState).pre reply s ↔
      P.post op effState s reply := by rfl

@[simp]
theorem handlerContSpec_post {σ : Type u} {E : Type u → Type v} {ι β : Type u}
    (P : Protocol σ E) (HInv : σ → σ → β → Prop)
    (op : E ι) (initState effState oldS s' : σ) (reply : ι) (res : β) :
    (handlerContSpec P HInv op initState effState).post reply oldS s' res ↔
      HInv initState s' res := by rfl

/-- Complete WhyML verification conditions for a deep handler `H` handling client
specification `(Pre, ClientPost)` under inner protocol `P` into outer protocol `Q` with
handler invariant `HInv` (`try_ensures`, Sections 4.2–4.4 and Fig. 3):

1. `valueVC`: normal-exit VC — when the client finishes with `(s, a)` satisfying
   `ClientPost initState s a`, `H.onValue a` establishes `HInv initState`.
2. `effectVC`: exceptional-branch VCs — for every effect `op` performed in any state `effState`
   satisfying `(P initState).pre op effState`, `H.onEffect op` verifies with a fresh valid
   one-shot continuation (`valid = true`) whose `ContSpec` is `handlerContSpec`. -/
structure DeepHandlerVerifies {σ : Type u} {E : Type u → Type v} {G : Type u → Type v'}
    {α : Type w} {β : Type u}
    (P : σ → Protocol σ E) (Q : σ → Protocol σ G)
    (Pre : σ → Prop) (ClientPost : σ → σ → α → Prop)
    (HInv : σ → σ → β → Prop) (H : DeepHandler σ E G α β) : Prop where
  /-- Normal-exit VC (Section 4.4, VC 1). -/
  valueVC :
    ∀ initState s a, Pre initState → ClientPost initState s a →
      ClientWP (Q initState) (HInv initState) (H.onValue a) s
  /-- Effect-branch VCs (Section 4.4, VCs 2–4; Fig. 3). -/
  effectVC :
    ∀ initState effState {ι : Type u} (op : E ι),
      Pre initState → (P initState).pre op effState →
      BranchVerifies (Q initState)
        (handlerContSpec (P initState) HInv op initState effState)
        (HInv initState) (H.onEffect op) true effState

end Papers.arxiv_2302_01265
