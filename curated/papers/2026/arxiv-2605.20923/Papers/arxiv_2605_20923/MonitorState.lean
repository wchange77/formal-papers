module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Bollig, "Causal Past Logic for
   Runtime Verification of Distributed LLM Agent Workflows", arXiv:2605.20923,
   https://arxiv.org/abs/2605.20923. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.VectorClock.Clocks
public import Papers.arxiv_2605_20923.MSC
public import Papers.arxiv_2605_20923.CPLSyntax
public import Papers.arxiv_2605_20923.CPLSemantics

/-!
# Online Monitor State, Event Update, and Formula Evaluation

This module formalizes Section 5 (`def:monitor-state`, `alg:event-update`,
`alg:formula-eval`, `main.tex:670-772, 989-991`) of Benedikt Bollig, *Causal Past Logic
for Runtime Verification of Distributed LLM Agent Workflows* (`arXiv:2605.20923`).
Vector clocks reuse the canonical `Cslib.Distributed.VectorClock` carrier from
`CslibFrontier`.

## Main definitions

* `Papers.arxiv_2605_20923.MonitorState` — Definition 4 (`main.tex:670-690`), per-lifeline
  online monitor state (`vc`, `view`, `var`, `store`, `old`).
* `Papers.arxiv_2605_20923.MonitorMessage` — piggybacked metadata `(vc, view, var)`
  carried by sent messages (`main.tex:739-741`).
* `Papers.arxiv_2605_20923.DistributedState` — global distributed monitor configuration
  collecting all per-lifeline monitor states and emitted message snapshots.
* `Papers.arxiv_2605_20923.evalFormula` — Algorithm 2 (`alg:formula-eval`,
  `main.tex:753-772`), local bottom-up formula evaluator `Eval_A`.
* `Papers.arxiv_2605_20923.mergeMessage`, `preparePreEval`, `finishEvent`, `onEvent`,
  `stepEvent`, `runMonitor` — Algorithm 1 (`alg:event-update`, `main.tex:704-743`) and its
  execution along a sequence of MSC events.
* `Papers.arxiv_2605_20923.EffectConsistent` — operational compatibility between a
  store-update function `effect` (with initial store `initStore`) and the MSC valuations
  `M.val` (`main.tex:701, 727, 927-928`).
* `Papers.arxiv_2605_20923.evalAtStep`, `evalAtEvent` — runtime truth value
  `val_A^e(φ)` computed for `φ` during the update for `e` (`main.tex:989-991`).
-/

public section

namespace Papers.arxiv_2605_20923

universe u v w z p

/-- **Definition 4 (Monitor state, `main.tex:670-690`)**.
Per-lifeline online monitor state maintaining a vector clock `vc`, partial Boolean
latest-value view `view`, partial variable view `var`, local store `store`, and total
previous-local copy `old`. -/
@[ext]
structure MonitorState (L : Type u) (Var : Type w) (Pred : Type p) (Val : Type z) where
  /-- Vector clock `vc_A : L → ℕ` (canonical `Cslib.Distributed.VectorClock`). -/
  vc : Cslib.Distributed.VectorClock L
  /-- Partial Boolean latest-value view `view_A : L × sub(Φ) ⇀ {0, 1}`. -/
  view : L → Formula L Var Pred → Option Bool
  /-- Partial variable view `var_A : L × Vars(Φ) ⇀ Val`. -/
  var : L → Var → Option Val
  /-- Local store `σ_A` for the current event valuation. -/
  store : Var → Val
  /-- Total previous-local copy `old_A : sub(Φ) → {0, 1}`. -/
  old : Formula L Var Pred → Bool

/-- Message metadata piggybacked on a sent message in Algorithm 1 (`main.tex:739-741`):
the sender's vector clock, Boolean latest-value view, and variable view immediately after
the send event. -/
@[ext]
structure MonitorMessage (L : Type u) (Var : Type w) (Pred : Type p) (Val : Type z) where
  /-- Sender's vector clock `μ.vc`. -/
  vc : Cslib.Distributed.VectorClock L
  /-- Sender's Boolean latest-value view `μ.view`. -/
  view : L → Formula L Var Pred → Option Bool
  /-- Sender's variable view `μ.var`. -/
  var : L → Var → Option Val

/-- Distributed monitor configuration across all lifelines together with the metadata
emitted by already-processed send events. -/
@[ext]
structure DistributedState (L : Type u) (E : Type v) (Var : Type w)
    (Pred : Type p) (Val : Type z) where
  /-- Local monitor state at each lifeline `A : L`. -/
  localState : L → MonitorState L Var Pred Val
  /-- Emitted message metadata recorded for each processed send event. -/
  sentMessages : E → Option (MonitorMessage L Var Pred Val)

namespace MonitorState

variable {L : Type u} {Var : Type w} {Pred : Type p} {Val : Type z}

/-- Initial monitor state of a lifeline before processing any events (`main.tex:901-905`):
zero vector clock, empty latest-value tables, initial local store, and `false` previous copy. -/
@[expose] def init (initStore : Var → Val) : MonitorState L Var Pred Val where
  vc := fun _ ↦ 0
  view := fun _ _ ↦ none
  var := fun _ _ ↦ none
  store := initStore
  old := fun _ ↦ false

/-- Extract the piggybacked message metadata `(vc, view, var)` emitted at a send event. -/
@[expose] def toMessage (st : MonitorState L Var Pred Val) : MonitorMessage L Var Pred Val where
  vc := st.vc
  view := st.view
  var := st.var

end MonitorState

namespace DistributedState

variable {L : Type u} {E : Type v} {Var : Type w} {Pred : Type p} {Val : Type z}

/-- Initial distributed monitor configuration before any event is processed. -/
@[expose] def init (initStore : L → Var → Val) : DistributedState L E Var Pred Val where
  localState := fun A ↦ MonitorState.init (initStore A)
  sentMessages := fun _ ↦ none

end DistributedState

section Algorithms

variable {L : Type u} {E : Type v} {Var : Type w} {Pred : Type p} {Val : Type z}

/-- Runtime variable-term evaluator reading unqualified variables from `store` and
cross-lifeline terms `@B.x` from `varView B x` (`main.tex:748-750`). -/
@[expose] def runtimeEvalTerm (store : Var → Val) (varView : L → Var → Option Val) :
    VarTerm L Var → Option Val
  | .localVar x => some (store x)
  | .atField B x => varView B x

/-- Runtime evaluation of an unqualified local variable term. -/
@[simp]
theorem runtimeEvalTerm_localVar (store : Var → Val) (varView : L → Var → Option Val) (x : Var) :
    runtimeEvalTerm store varView (.localVar x) = some (store x) :=
  rfl

/-- Runtime evaluation of a cross-lifeline variable term `@B.x`. -/
@[simp]
theorem runtimeEvalTerm_atField (store : Var → Val) (varView : L → Var → Option Val)
    (B : L) (x : Var) :
    runtimeEvalTerm store varView (.atField B x) = varView B x :=
  rfl

/-- **Algorithm 2 (`alg:formula-eval`, `main.tex:753-772`)**:
Local formula evaluator `Eval_A(ψ, e, old_A)` computed bottom-up on the pre-evaluation
monitor state `st` of lifeline `A`. -/
@[expose] def evalFormula [DecidableEq L] (interp : Pred → List Val → Bool)
    (A : L) (st : MonitorState L Var Pred Val) : Formula L Var Pred → Bool
  | .atom α => evalAtom interp (runtimeEvalTerm st.store st.var) α
  | .prev θ => decide (st.vc A > 1) && st.old θ
  | .atLifeline B θ =>
      if B = A then evalFormula interp A st θ
      else if st.vc B = 0 then false
      else (st.view B θ).getD false
  | .since θ₁ θ₂ =>
      let prevVal := decide (st.vc A > 1) && st.old (.since θ₁ θ₂)
      evalFormula interp A st θ₂ || (evalFormula interp A st θ₁ && prevVal)
  | .not θ => !evalFormula interp A st θ
  | .and θ₁ θ₂ => evalFormula interp A st θ₁ && evalFormula interp A st θ₂
  | .or θ₁ θ₂ => evalFormula interp A st θ₁ || evalFormula interp A st θ₂

/-- Equation lemma for `evalFormula` on an atomic condition. -/
@[simp]
theorem evalFormula_atom [DecidableEq L] (interp : Pred → List Val → Bool)
    (A : L) (st : MonitorState L Var Pred Val) (α : Atom L Var Pred) :
    evalFormula interp A st (.atom α) = evalAtom interp (runtimeEvalTerm st.store st.var) α :=
  rfl

/-- Equation lemma for `evalFormula` on `Y θ`. -/
@[simp]
theorem evalFormula_prev [DecidableEq L] (interp : Pred → List Val → Bool)
    (A : L) (st : MonitorState L Var Pred Val) (θ : Formula L Var Pred) :
    evalFormula interp A st (.prev θ) = (decide (st.vc A > 1) && st.old θ) :=
  rfl

/-- Equation lemma for `evalFormula` on `@B(θ)`. -/
@[simp]
theorem evalFormula_atLifeline [DecidableEq L] (interp : Pred → List Val → Bool)
    (A : L) (st : MonitorState L Var Pred Val) (B : L) (θ : Formula L Var Pred) :
    evalFormula interp A st (.atLifeline B θ) =
      (if B = A then evalFormula interp A st θ
       else if st.vc B = 0 then false
       else (st.view B θ).getD false) :=
  rfl

/-- Equation lemma for `evalFormula` on `θ₁ S θ₂`. -/
@[simp]
theorem evalFormula_since [DecidableEq L] (interp : Pred → List Val → Bool)
    (A : L) (st : MonitorState L Var Pred Val) (θ₁ θ₂ : Formula L Var Pred) :
    evalFormula interp A st (.since θ₁ θ₂) =
      (evalFormula interp A st θ₂ ||
        (evalFormula interp A st θ₁ && (decide (st.vc A > 1) && st.old (.since θ₁ θ₂)))) :=
  rfl

/-- Equation lemma for `evalFormula` on `¬θ`. -/
@[simp]
theorem evalFormula_not [DecidableEq L] (interp : Pred → List Val → Bool)
    (A : L) (st : MonitorState L Var Pred Val) (θ : Formula L Var Pred) :
    evalFormula interp A st (.not θ) = !evalFormula interp A st θ :=
  rfl

/-- Equation lemma for `evalFormula` on `θ₁ ∧ θ₂`. -/
@[simp]
theorem evalFormula_and [DecidableEq L] (interp : Pred → List Val → Bool)
    (A : L) (st : MonitorState L Var Pred Val) (θ₁ θ₂ : Formula L Var Pred) :
    evalFormula interp A st (.and θ₁ θ₂) =
      (evalFormula interp A st θ₁ && evalFormula interp A st θ₂) :=
  rfl

/-- Equation lemma for `evalFormula` on `θ₁ ∨ θ₂`. -/
@[simp]
theorem evalFormula_or [DecidableEq L] (interp : Pred → List Val → Bool)
    (A : L) (st : MonitorState L Var Pred Val) (θ₁ θ₂ : Formula L Var Pred) :
    evalFormula interp A st (.or θ₁ θ₂) =
      (evalFormula interp A st θ₁ || evalFormula interp A st θ₂) :=
  rfl

/-- Receive-merge phase of Algorithm 1 (`main.tex:707-720`): for each lifeline `B`, copy
Boolean and variable views from `μ` whenever `μ.vc B > st.vc B`, and merge vector clocks
via coordinatewise `⊔` (`max`). -/
@[expose] def mergeMessage [DecidableEq L] [DecidableEq Var] [DecidableEq Pred]
    (Φ : Finset (Formula L Var Pred)) (μ : MonitorMessage L Var Pred Val)
    (st : MonitorState L Var Pred Val) : MonitorState L Var Pred Val where
  vc := st.vc ⊔ μ.vc
  view := fun B ψ ↦ if μ.vc B > st.vc B ∧ ψ ∈ sub Φ then μ.view B ψ else st.view B ψ
  var := fun B x ↦ if μ.vc B > st.vc B ∧ x ∈ crossVars Φ then μ.var B x else st.var B x
  store := st.store
  old := st.old

/-- Pre-evaluation phase of Algorithm 1 (`main.tex:707-730`): optionally merge an incoming
message `msg?`, snapshot the previous-local view into `old`, increment `vc(A)`, update the
local store via `effect`, and refresh owner variable views `var(A, x)` for `x ∈ Vars(Φ)`. -/
@[expose] def preparePreEval [DecidableEq L] [DecidableEq Var] [DecidableEq Pred]
    (Φ : Finset (Formula L Var Pred)) (A : L) (e : E)
    (effect : E → (Var → Val) → (Var → Val))
    (msg? : Option (MonitorMessage L Var Pred Val))
    (st : MonitorState L Var Pred Val) : MonitorState L Var Pred Val :=
  let st₁ := match msg? with
    | some μ => mergeMessage Φ μ st
    | none => st
  let old' := fun ψ ↦ if ψ ∈ sub Φ then (st₁.view A ψ).getD false else false
  let vc' : Cslib.Distributed.VectorClock L := fun B ↦ if B = A then st₁.vc A + 1 else st₁.vc B
  let store' := effect e st₁.store
  let var' := fun B x ↦ if B = A ∧ x ∈ crossVars Φ then some (store' x) else st₁.var B x
  { vc := vc', view := st₁.view, var := var', store := store', old := old' }

/-- Vector clock after `preparePreEval` with no incoming message. -/
theorem preparePreEval_none_vc [DecidableEq L] [DecidableEq Var] [DecidableEq Pred]
    (Φ : Finset (Formula L Var Pred)) (A : L) (e : E)
    (effect : E → (Var → Val) → (Var → Val)) (st : MonitorState L Var Pred Val) (B : L) :
    (preparePreEval Φ A e effect none st).vc B =
      if B = A then st.vc A + 1 else st.vc B :=
  rfl

/-- Boolean view after `preparePreEval` with no incoming message. -/
theorem preparePreEval_none_view [DecidableEq L] [DecidableEq Var] [DecidableEq Pred]
    (Φ : Finset (Formula L Var Pred)) (A : L) (e : E)
    (effect : E → (Var → Val) → (Var → Val)) (st : MonitorState L Var Pred Val)
    (B : L) (ψ : Formula L Var Pred) :
    (preparePreEval Φ A e effect none st).view B ψ = st.view B ψ :=
  rfl

/-- Variable view after `preparePreEval` with no incoming message. -/
theorem preparePreEval_none_var [DecidableEq L] [DecidableEq Var] [DecidableEq Pred]
    (Φ : Finset (Formula L Var Pred)) (A : L) (e : E)
    (effect : E → (Var → Val) → (Var → Val)) (st : MonitorState L Var Pred Val)
    (B : L) (x : Var) :
    (preparePreEval Φ A e effect none st).var B x =
      if B = A ∧ x ∈ crossVars Φ then some (effect e st.store x) else st.var B x :=
  rfl

/-- Local store after `preparePreEval` (for any incoming message option `msg?`). -/
theorem preparePreEval_store [DecidableEq L] [DecidableEq Var] [DecidableEq Pred]
    (Φ : Finset (Formula L Var Pred)) (A : L) (e : E)
    (effect : E → (Var → Val) → (Var → Val))
    (msg? : Option (MonitorMessage L Var Pred Val)) (st : MonitorState L Var Pred Val) :
    (preparePreEval Φ A e effect msg? st).store = effect e st.store := by
  cases msg? <;> rfl

/-- Previous-local snapshot `old` after `preparePreEval` with no incoming message. -/
theorem preparePreEval_none_old [DecidableEq L] [DecidableEq Var] [DecidableEq Pred]
    (Φ : Finset (Formula L Var Pred)) (A : L) (e : E)
    (effect : E → (Var → Val) → (Var → Val)) (st : MonitorState L Var Pred Val)
    (ψ : Formula L Var Pred) :
    (preparePreEval Φ A e effect none st).old ψ =
      if ψ ∈ sub Φ then (st.view A ψ).getD false else false :=
  rfl

/-- Vector clock after `preparePreEval` with incoming message `μ`. -/
theorem preparePreEval_some_vc [DecidableEq L] [DecidableEq Var] [DecidableEq Pred]
    (Φ : Finset (Formula L Var Pred)) (A : L) (e : E)
    (effect : E → (Var → Val) → (Var → Val)) (μ : MonitorMessage L Var Pred Val)
    (st : MonitorState L Var Pred Val) (B : L) :
    (preparePreEval Φ A e effect (some μ) st).vc B =
      if B = A then max (st.vc A) (μ.vc A) + 1 else max (st.vc B) (μ.vc B) :=
  rfl

/-- Boolean view after `preparePreEval` with incoming message `μ`. -/
theorem preparePreEval_some_view [DecidableEq L] [DecidableEq Var] [DecidableEq Pred]
    (Φ : Finset (Formula L Var Pred)) (A : L) (e : E)
    (effect : E → (Var → Val) → (Var → Val)) (μ : MonitorMessage L Var Pred Val)
    (st : MonitorState L Var Pred Val) (B : L) (ψ : Formula L Var Pred) :
    (preparePreEval Φ A e effect (some μ) st).view B ψ =
      if μ.vc B > st.vc B ∧ ψ ∈ sub Φ then μ.view B ψ else st.view B ψ :=
  rfl

/-- Variable view after `preparePreEval` with incoming message `μ`. -/
theorem preparePreEval_some_var [DecidableEq L] [DecidableEq Var] [DecidableEq Pred]
    (Φ : Finset (Formula L Var Pred)) (A : L) (e : E)
    (effect : E → (Var → Val) → (Var → Val)) (μ : MonitorMessage L Var Pred Val)
    (st : MonitorState L Var Pred Val) (B : L) (x : Var) :
    (preparePreEval Φ A e effect (some μ) st).var B x =
      if B = A ∧ x ∈ crossVars Φ then some (effect e st.store x)
      else if μ.vc B > st.vc B ∧ x ∈ crossVars Φ then μ.var B x else st.var B x :=
  rfl

/-- Previous-local snapshot `old` after `preparePreEval` with incoming message `μ`. -/
theorem preparePreEval_some_old [DecidableEq L] [DecidableEq Var] [DecidableEq Pred]
    (Φ : Finset (Formula L Var Pred)) (A : L) (e : E)
    (effect : E → (Var → Val) → (Var → Val)) (μ : MonitorMessage L Var Pred Val)
    (st : MonitorState L Var Pred Val) (ψ : Formula L Var Pred) :
    (preparePreEval Φ A e effect (some μ) st).old ψ =
      if ψ ∈ sub Φ then
        (if μ.vc A > st.vc A ∧ ψ ∈ sub Φ then μ.view A ψ else st.view A ψ).getD false
      else false :=
  rfl

/-- Post-evaluation phase of Algorithm 1 (`main.tex:732-737`): evaluate all monitored
subformulas bottom-up using Algorithm 2 and record the results in `view(A, ψ)`. -/
@[expose] def finishEvent [DecidableEq L] [DecidableEq Var] [DecidableEq Pred]
    (Φ : Finset (Formula L Var Pred)) (interp : Pred → List Val → Bool)
    (A : L) (stPre : MonitorState L Var Pred Val) : MonitorState L Var Pred Val where
  vc := stPre.vc
  view := fun B ψ ↦
    if B = A ∧ ψ ∈ sub Φ then some (evalFormula interp A stPre ψ) else stPre.view B ψ
  var := stPre.var
  store := stPre.store
  old := stPre.old

/-- Vector clock is preserved by `finishEvent`. -/
@[simp]
theorem finishEvent_vc [DecidableEq L] [DecidableEq Var] [DecidableEq Pred]
    (Φ : Finset (Formula L Var Pred)) (interp : Pred → List Val → Bool)
    (A : L) (stPre : MonitorState L Var Pred Val) :
    (finishEvent Φ interp A stPre).vc = stPre.vc :=
  rfl

/-- Variable view is preserved by `finishEvent`. -/
@[simp]
theorem finishEvent_var [DecidableEq L] [DecidableEq Var] [DecidableEq Pred]
    (Φ : Finset (Formula L Var Pred)) (interp : Pred → List Val → Bool)
    (A : L) (stPre : MonitorState L Var Pred Val) :
    (finishEvent Φ interp A stPre).var = stPre.var :=
  rfl

/-- Local store is preserved by `finishEvent`. -/
@[simp]
theorem finishEvent_store [DecidableEq L] [DecidableEq Var] [DecidableEq Pred]
    (Φ : Finset (Formula L Var Pred)) (interp : Pred → List Val → Bool)
    (A : L) (stPre : MonitorState L Var Pred Val) :
    (finishEvent Φ interp A stPre).store = stPre.store :=
  rfl

/-- Boolean view on owner lifeline `A` after `finishEvent` for `ψ ∈ sub Φ`. -/
theorem finishEvent_view_self [DecidableEq L] [DecidableEq Var] [DecidableEq Pred]
    (Φ : Finset (Formula L Var Pred)) (interp : Pred → List Val → Bool)
    (A : L) (stPre : MonitorState L Var Pred Val) {ψ : Formula L Var Pred} (hψ : ψ ∈ sub Φ) :
    (finishEvent Φ interp A stPre).view A ψ = some (evalFormula interp A stPre ψ) := by
  simp [finishEvent, hψ]

/-- Boolean view on remote lifeline `B ≠ A` is preserved by `finishEvent`. -/
theorem finishEvent_view_ne [DecidableEq L] [DecidableEq Var] [DecidableEq Pred]
    (Φ : Finset (Formula L Var Pred)) (interp : Pred → List Val → Bool)
    (A : L) (stPre : MonitorState L Var Pred Val) {B : L} (hBA : B ≠ A)
    (ψ : Formula L Var Pred) :
    (finishEvent Φ interp A stPre).view B ψ = stPre.view B ψ := by
  simp [finishEvent, hBA]

/-- **Algorithm 1 (`alg:event-update`, `main.tex:704-743`)**:
Single-event local monitor update on lifeline `A` for event `e` with incoming message
`msg?`, returning both the updated local monitor state and the runtime valuation function
`val_A^e : Formula → Bool` computed during the update. -/
@[expose] def onEvent [DecidableEq L] [DecidableEq Var] [DecidableEq Pred]
    (Φ : Finset (Formula L Var Pred)) (interp : Pred → List Val → Bool)
    (A : L) (e : E) (effect : E → (Var → Val) → (Var → Val))
    (msg? : Option (MonitorMessage L Var Pred Val))
    (st : MonitorState L Var Pred Val) :
    MonitorState L Var Pred Val × (Formula L Var Pred → Bool) :=
  let stPre := preparePreEval Φ A e effect msg? st
  (finishEvent Φ interp A stPre, evalFormula interp A stPre)

/-- Updated monitor state returned by `onEvent`. -/
theorem onEvent_fst [DecidableEq L] [DecidableEq Var] [DecidableEq Pred]
    (Φ : Finset (Formula L Var Pred)) (interp : Pred → List Val → Bool)
    (A : L) (e : E) (effect : E → (Var → Val) → (Var → Val))
    (msg? : Option (MonitorMessage L Var Pred Val)) (st : MonitorState L Var Pred Val) :
    (onEvent Φ interp A e effect msg? st).1 =
      finishEvent Φ interp A (preparePreEval Φ A e effect msg? st) :=
  rfl

/-- Local store of the updated monitor state returned by `onEvent`. -/
theorem onEvent_fst_store [DecidableEq L] [DecidableEq Var] [DecidableEq Pred]
    (Φ : Finset (Formula L Var Pred)) (interp : Pred → List Val → Bool)
    (A : L) (e : E) (effect : E → (Var → Val) → (Var → Val))
    (msg? : Option (MonitorMessage L Var Pred Val)) (st : MonitorState L Var Pred Val) :
    (onEvent Φ interp A e effect msg? st).1.store = effect e st.store := by
  rw [onEvent_fst, finishEvent_store, preparePreEval_store]

/-- Operational compatibility of an agent store-update function `effect` (starting from
`initStore`) with the MSC event valuations `M.val` (`main.tex:701, 727, 927-928`):
at every event `e`, applying `effect e` to the local store of the previous local event
(or `initStore (pid e)` when `e` is first on its lifeline) yields `M.val e`. -/
def EffectConsistent (M : MSC L E Var Val) (initStore : L → Var → Val)
    (effect : E → (Var → Val) → (Var → Val)) : Prop :=
  ∀ e : E,
    match M.lastLocal e with
    | some f => effect e (M.val f) = M.val e
    | none => effect e (initStore (M.pid e)) = M.val e

/-- Characterization of `EffectConsistent`. -/
theorem effectConsistent_iff {M : MSC L E Var Val} {initStore : L → Var → Val}
    {effect : E → (Var → Val) → (Var → Val)} :
    EffectConsistent M initStore effect ↔
      ∀ e : E,
        match M.lastLocal e with
        | some f => effect e (M.val f) = M.val e
        | none => effect e (initStore (M.pid e)) = M.val e :=
  Iff.rfl

/-- Applying `EffectConsistent` when `e` has a previous local event `f`. -/
theorem EffectConsistent.apply_some {M : MSC L E Var Val} {initStore : L → Var → Val}
    {effect : E → (Var → Val) → (Var → Val)} (h : EffectConsistent M initStore effect)
    {e f : E} (hf : M.lastLocal e = some f) :
    effect e (M.val f) = M.val e := by
  have he := h e
  rw [hf] at he
  exact he

/-- Applying `EffectConsistent` when `e` is the first event on its lifeline. -/
theorem EffectConsistent.apply_none {M : MSC L E Var Val} {initStore : L → Var → Val}
    {effect : E → (Var → Val) → (Var → Val)} (h : EffectConsistent M initStore effect)
    {e : E} (hn : M.lastLocal e = none) :
    effect e (initStore (M.pid e)) = M.val e := by
  have he := h e
  rw [hn] at he
  exact he

/-- The direct MSC-valuation store effect `fun e _ ↦ M.val e` is always `EffectConsistent`
with respect to any initial store. -/
theorem effectConsistent_val (M : MSC L E Var Val) (initStore : L → Var → Val) :
    EffectConsistent M initStore (fun e _ ↦ M.val e) := by
  intro e
  cases M.lastLocal e <;> rfl

/-- Look up the piggybacked message metadata for event `e` in the distributed configuration:
for a receive event `e`, retrieves the message emitted by its unique matching send event;
for all other event kinds, returns `none`. -/
noncomputable def incomingMessage (M : MSC L E Var Val)
    (cfg : DistributedState L E Var Pred Val) (e : E) :
    Option (MonitorMessage L Var Pred Val) := by
  classical
  exact if h : M.kind e = .recv then cfg.sentMessages (M.matchingSend e h) else none

/-- For a receive event `e` with `h : M.kind e = .recv`, `incomingMessage` looks up
`cfg.sentMessages (M.matchingSend e h)`. -/
theorem incomingMessage_of_recv (M : MSC L E Var Val)
    (cfg : DistributedState L E Var Pred Val) {e : E} (h : M.kind e = .recv) :
    incomingMessage M cfg e = cfg.sentMessages (M.matchingSend e h) := by
  classical
  unfold incomingMessage
  simp [h]

/-- For a non-receive event `e`, `incomingMessage` returns `none`. -/
theorem incomingMessage_of_ne_recv (M : MSC L E Var Val)
    (cfg : DistributedState L E Var Pred Val) {e : E} (h : M.kind e ≠ .recv) :
    incomingMessage M cfg e = none := by
  classical
  unfold incomingMessage
  simp [h]

/-- Advance the distributed monitor configuration by processing a single event `e` on its
owner lifeline `M.pid e` (`alg:event-update`, `main.tex:704-743`), emitting message
metadata if `e` is a send event. -/
noncomputable def stepEvent [DecidableEq L] [DecidableEq E] [DecidableEq Var] [DecidableEq Pred]
    (M : MSC L E Var Val) (Φ : Finset (Formula L Var Pred))
    (interp : Pred → List Val → Bool)
    (effect : E → (Var → Val) → (Var → Val))
    (cfg : DistributedState L E Var Pred Val) (e : E) :
    DistributedState L E Var Pred Val :=
  let A := M.pid e
  let msg? := incomingMessage M cfg e
  let stPost := (onEvent Φ interp A e effect msg? (cfg.localState A)).1
  { localState := fun B ↦ if B = A then stPost else cfg.localState B
    sentMessages := fun s ↦
      if s = e then
        match M.kind e with
        | .send _ => some stPost.toMessage
        | _ => cfg.sentMessages s
      else cfg.sentMessages s }

/-- Run the distributed monitors along an ordered sequence `events` of MSC events starting
from `DistributedState.init initStore`. -/
noncomputable def runMonitor [DecidableEq L] [DecidableEq E] [DecidableEq Var] [DecidableEq Pred]
    (M : MSC L E Var Val) (Φ : Finset (Formula L Var Pred))
    (interp : Pred → List Val → Bool)
    (initStore : L → Var → Val)
    (effect : E → (Var → Val) → (Var → Val))
    (events : List E) : DistributedState L E Var Pred Val :=
  events.foldl (stepEvent M Φ interp effect) (DistributedState.init initStore)

/-- Running the monitor over the empty prefix yields the initial distributed configuration. -/
@[simp]
theorem runMonitor_nil [DecidableEq L] [DecidableEq E] [DecidableEq Var] [DecidableEq Pred]
    (M : MSC L E Var Val) (Φ : Finset (Formula L Var Pred))
    (interp : Pred → List Val → Bool) (initStore : L → Var → Val)
    (effect : E → (Var → Val) → (Var → Val)) :
    runMonitor M Φ interp initStore effect [] = DistributedState.init initStore := by
  unfold runMonitor
  rfl

/-- Appending one event to the processed prefix advances `runMonitor` by one `stepEvent`. -/
theorem runMonitor_append_singleton
    [DecidableEq L] [DecidableEq E] [DecidableEq Var] [DecidableEq Pred]
    (M : MSC L E Var Val) (Φ : Finset (Formula L Var Pred))
    (interp : Pred → List Val → Bool) (initStore : L → Var → Val)
    (effect : E → (Var → Val) → (Var → Val))
    (pre : List E) (e : E) :
    runMonitor M Φ interp initStore effect (pre ++ [e]) =
      stepEvent M Φ interp effect (runMonitor M Φ interp initStore effect pre) e := by
  unfold runMonitor
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Local state at the owner lifeline `M.pid e` after `stepEvent`. -/
theorem stepEvent_localState_self
    [DecidableEq L] [DecidableEq E] [DecidableEq Var] [DecidableEq Pred]
    (M : MSC L E Var Val) (Φ : Finset (Formula L Var Pred))
    (interp : Pred → List Val → Bool) (effect : E → (Var → Val) → (Var → Val))
    (cfg : DistributedState L E Var Pred Val) (e : E) :
    (stepEvent M Φ interp effect cfg e).localState (M.pid e) =
      (onEvent Φ interp (M.pid e) e effect (incomingMessage M cfg e)
        (cfg.localState (M.pid e))).1 := by
  unfold stepEvent
  simp

/-- Local state at any other lifeline `B ≠ M.pid e` is unchanged by `stepEvent`. -/
theorem stepEvent_localState_ne
    [DecidableEq L] [DecidableEq E] [DecidableEq Var] [DecidableEq Pred]
    (M : MSC L E Var Val) (Φ : Finset (Formula L Var Pred))
    (interp : Pred → List Val → Bool) (effect : E → (Var → Val) → (Var → Val))
    (cfg : DistributedState L E Var Pred Val) (e : E) {B : L} (hne : B ≠ M.pid e) :
    (stepEvent M Φ interp effect cfg e).localState B = cfg.localState B := by
  unfold stepEvent
  simp [hne]

/-- Emitted message metadata for a previously processed event `s ≠ e` is preserved by
`stepEvent`. -/
theorem stepEvent_sentMessages_ne
    [DecidableEq L] [DecidableEq E] [DecidableEq Var] [DecidableEq Pred]
    (M : MSC L E Var Val) (Φ : Finset (Formula L Var Pred))
    (interp : Pred → List Val → Bool) (effect : E → (Var → Val) → (Var → Val))
    (cfg : DistributedState L E Var Pred Val) (e : E) {s : E} (hne : s ≠ e) :
    (stepEvent M Φ interp effect cfg e).sentMessages s = cfg.sentMessages s := by
  unfold stepEvent
  simp [hne]

/-- When `e` is a send event (`M.kind e = .send recvL`), `stepEvent` records its post-event
monitor snapshot in `sentMessages e`. -/
theorem stepEvent_sentMessages_send
    [DecidableEq L] [DecidableEq E] [DecidableEq Var] [DecidableEq Pred]
    (M : MSC L E Var Val) (Φ : Finset (Formula L Var Pred))
    (interp : Pred → List Val → Bool) (effect : E → (Var → Val) → (Var → Val))
    (cfg : DistributedState L E Var Pred Val) {e : E} {recvL : L}
    (hsend : M.kind e = .send recvL) :
    (stepEvent M Φ interp effect cfg e).sentMessages e =
      some ((stepEvent M Φ interp effect cfg e).localState (M.pid e)).toMessage := by
  unfold stepEvent
  simp [hsend]

/-- The runtime truth value `val_A^e(φ)` computed by Algorithm 1 during step `i` of a
linear extension `ord` (`main.tex:989-991`). -/
noncomputable def evalAtStep
    [DecidableEq L] [DecidableEq E] [DecidableEq Var] [DecidableEq Pred]
    (M : MSC L E Var Val) (Φ : Finset (Formula L Var Pred))
    (interp : Pred → List Val → Bool) (initStore : L → Var → Val)
    (effect : E → (Var → Val) → (Var → Val))
    (ord : List E) (i : Fin ord.length) : Formula L Var Pred → Bool :=
  let cfgPre := runMonitor M Φ interp initStore effect (ord.take i.1)
  let e := ord[i]
  (onEvent Φ interp (M.pid e) e effect (incomingMessage M cfgPre e)
    (cfgPre.localState (M.pid e))).2

/-- Immediately after step `i` of `ord`, the owner lifeline's `view` stores `evalAtStep`
for every monitored subformula `ψ ∈ sub Φ` (`main.tex:1008-1009, 1018-1019`). -/
theorem view_after_step_eq_evalAtStep
    [DecidableEq L] [DecidableEq E] [DecidableEq Var] [DecidableEq Pred]
    (M : MSC L E Var Val) (Φ : Finset (Formula L Var Pred))
    (interp : Pred → List Val → Bool) (initStore : L → Var → Val)
    (effect : E → (Var → Val) → (Var → Val))
    (ord : List E) (i : Fin ord.length) {ψ : Formula L Var Pred} (hψ : ψ ∈ sub Φ) :
    ((runMonitor M Φ interp initStore effect (ord.take (i.1 + 1))).localState
      (M.pid ord[i])).view (M.pid ord[i]) ψ =
      some (evalAtStep M Φ interp initStore effect ord i ψ) := by
  rw [List.take_add_one, List.getElem?_eq_getElem i.isLt, Option.toList_some,
    runMonitor_append_singleton]
  change ((stepEvent M Φ interp effect
    (runMonitor M Φ interp initStore effect (ord.take i.1)) ord[i]).localState
      (M.pid ord[i])).view (M.pid ord[i]) ψ =
    some (evalAtStep M Φ interp initStore effect ord i ψ)
  rw [stepEvent_localState_self]
  unfold evalAtStep onEvent finishEvent
  simp [hψ]

/-- The runtime truth value `val_A^e(φ)` computed for a given event `e : E` during execution
along a linear extension `ord` of `M` (`main.tex:989-991`). -/
noncomputable def evalAtEvent
    [DecidableEq L] [DecidableEq E] [DecidableEq Var] [DecidableEq Pred]
    (M : MSC L E Var Val) (Φ : Finset (Formula L Var Pred))
    (interp : Pred → List Val → Bool) (initStore : L → Var → Val)
    (effect : E → (Var → Val) → (Var → Val))
    (ord : List E) (hord : M.IsLinearExtension ord) (e : E) :
    Formula L Var Pred → Bool :=
  let idx := ord.idxOf e
  have hlt : idx < ord.length := List.idxOf_lt_length_of_mem (hord.mem e)
  evalAtStep M Φ interp initStore effect ord ⟨idx, hlt⟩

/-- Relating `evalAtEvent` to `evalAtStep` at the position `ord.idxOf e`. -/
theorem evalAtEvent_eq_evalAtStep
    [DecidableEq L] [DecidableEq E] [DecidableEq Var] [DecidableEq Pred]
    (M : MSC L E Var Val) (Φ : Finset (Formula L Var Pred))
    (interp : Pred → List Val → Bool) (initStore : L → Var → Val)
    (effect : E → (Var → Val) → (Var → Val))
    (ord : List E) (hord : M.IsLinearExtension ord) (e : E) (φ : Formula L Var Pred) :
    evalAtEvent M Φ interp initStore effect ord hord e φ =
      evalAtStep M Φ interp initStore effect ord
        ⟨ord.idxOf e, List.idxOf_lt_length_of_mem (hord.mem e)⟩ φ := by
  unfold evalAtEvent
  rfl

end Algorithms

end Papers.arxiv_2605_20923
