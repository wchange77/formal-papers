module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michaël Cadilhac, Guillermo A. Pérez,
   "Acacia-Bonsai: A Modern Implementation of Downset-Based LTL Realizability",
   arXiv:2204.06079, https://arxiv.org/abs/2204.06079. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.NA.Basic
public import Mathlib.Order.Atoms
public import Mathlib.Order.FixedPoints
public import Mathlib.Order.UpperLower.Closure
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Antichain
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Acacia-Bonsai Downset-Based LTL Realizability

Core mathematical definitions from Sections 2, 3, and 4 of Cadilhac and Pérez,
*"Acacia-Bonsai: A Modern Implementation of Downset-Based LTL Realizability"* (`arXiv:2204.06079`):

- Boolean combinations of input and output alphabets (`InputExpr`, `OutputExpr`, `IOExpr`),
  syntactic propositional formulas (`BoolFormula`) with their finite-alphabet semantic equivalence,
  purity (`IsPureInput`, `IsPureOutput`, `IsPureIO`), compatibility (`Compatible`), and quantifier
  projections (`existsInput`, `existsOutput`, `forallInput`, `inputSlice`).
- Symbolic IO-labeled Büchi automata (`SymbolicBuchi`) and their canonical bridge
  (`SymbolicBuchi.toBuchi`) to `Cslib.Automata.NA.Buchi`.
- Bounded integer vectors (`BoundedVal k`, `Vec Q k`) over `{-1, 0, ..., k}` with `-1`-clamped
  subtraction (`clampedSub`), backward transition operators (`bwdAction`, `bwdVec`), both literal
  and downward-closed controllable predecessors (`bwdImage`, `cpreLiteral`, `bwdDownAction`,
  `bwdDown`, `cpreDownAction`, `cpreDown`), the greatest fixed point `cpreStar`, and the decision
  problem `BackwardRealizability`.
- IO-actions (`ioact`), input-actions (`iact`, `iactPure`), validity (`IsValidIO`, `IsValidInput`),
  sufficiency (`IsSufficientIOs`, `IsSufficientInputs`), and terminality (`IsTerminalIO`,
  `IsTerminalInput`).

All proofs in this module use only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2204_06079

open Cslib Cslib.Automata

/-! ## Section 2: Alphabets, Boolean Expressions, Purity, and Compatibility -/

/-- Truth assignment to symbols in an input alphabet `I`. -/
public abbrev InputVal (I : Type*) := I → Bool

/-- Truth assignment to symbols in an output alphabet `O`. -/
public abbrev OutputVal (O : Type*) := O → Bool

/-- Combined truth assignment to symbols in `I ∪ O`. -/
public abbrev IOVal (I O : Type*) := InputVal I × OutputVal O

/-- An input expression over `I`, represented semantically by its set of satisfying assignments
in the Lindenbaum–Tarski Boolean algebra over `I` (`main.tex:109-113`). -/
public abbrev InputExpr (I : Type*) := Set (InputVal I)

/-- An output expression over `O`, represented semantically by its set of satisfying assignments
(`main.tex:109-111`). -/
public abbrev OutputExpr (O : Type*) := Set (OutputVal O)

/-- An IO expression over `I ∪ O`, represented semantically by its set of satisfying assignments
(`main.tex:114-116`). -/
public abbrev IOExpr (I O : Type*) := Set (IOVal I O)

/-- Syntactic Boolean combinations of symbols from an alphabet `α` (`main.tex:109-115`). -/
public inductive BoolFormula (α : Type*) : Type _
  | top : BoolFormula α
  | bot : BoolFormula α
  | var : α → BoolFormula α
  | not : BoolFormula α → BoolFormula α
  | and : BoolFormula α → BoolFormula α → BoolFormula α
  | or : BoolFormula α → BoolFormula α → BoolFormula α

/-- Truth evaluation of a syntactic Boolean combination at a valuation `v : α → Bool`. -/
public def BoolFormula.eval {α : Type*} (v : α → Bool) : BoolFormula α → Bool
  | .top => true
  | .bot => false
  | .var a => v a
  | .not φ => !(φ.eval v)
  | .and φ ψ => φ.eval v && ψ.eval v
  | .or φ ψ => φ.eval v || ψ.eval v

/-- Denotation of a syntactic Boolean combination as its set of satisfying valuations. -/
public def BoolFormula.denote {α : Type*} (φ : BoolFormula α) : Set (α → Bool) :=
  {v | φ.eval v = true}

/-- Complete conjunction (minterm) matching a finite valuation `v : α → Bool` on every symbol. -/
noncomputable def BoolFormula.minterm {α : Type*} [Fintype α] (v : α → Bool) : BoolFormula α :=
  (Finset.univ : Finset α).toList.foldr
    (fun a acc ↦ BoolFormula.and (if v a then BoolFormula.var a else BoolFormula.not (.var a)) acc)
    BoolFormula.top

private theorem eval_foldr_minterm {α : Type*} (l : List α) (v w : α → Bool) :
    (l.foldr
      (fun a acc ↦
        BoolFormula.and (if v a then BoolFormula.var a else BoolFormula.not (.var a)) acc)
      BoolFormula.top).eval w = true ↔
      ∀ a ∈ l, w a = v a := by
  induction l with
  | nil => simp [BoolFormula.eval]
  | cons a t ih =>
    simp only [List.foldr_cons, BoolFormula.eval, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp,
      ih]
    cases hv : v a <;> cases hw : w a <;> simp [BoolFormula.eval, hw]

/-- A complete minterm denotes the singleton `{v}` (`main.tex:110-115`). -/
theorem BoolFormula.denote_minterm {α : Type*} [Fintype α] (v : α → Bool) :
    (BoolFormula.minterm v).denote = {v} := by
  ext w
  simp only [BoolFormula.denote, Set.mem_ofPred_eq, BoolFormula.minterm, eval_foldr_minterm,
    Finset.mem_toList, Finset.mem_univ, forall_const, Set.mem_singleton_iff]
  exact ⟨funext, fun h a ↦ congrFun h a⟩

private def bigOr {α : Type*} : List (BoolFormula α) → BoolFormula α
  | [] => .bot
  | φ :: l => .or φ (bigOr l)

private theorem eval_bigOr {α : Type*} (l : List (BoolFormula α)) (v : α → Bool) :
    (bigOr l).eval v = true ↔ ∃ φ ∈ l, φ.eval v = true := by
  induction l with
  | nil => simp [bigOr, BoolFormula.eval]
  | cons φ t ih =>
    simp only [bigOr, BoolFormula.eval, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp, ih]

/-- Over a finite alphabet, every semantic expression is the denotation of a syntactic Boolean
combination (`main.tex:109-115`). -/
theorem exists_boolFormula_denote {α : Type*} [Finite α] (s : Set (α → Bool)) :
    ∃ φ : BoolFormula α, φ.denote = s := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  let l : List (α → Bool) := (Finset.univ.filter (fun v ↦ v ∈ s)).toList
  refine ⟨bigOr (l.map BoolFormula.minterm), ?_⟩
  ext w
  simp only [BoolFormula.denote, Set.mem_ofPred_eq, eval_bigOr, List.mem_map]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, hev⟩
    have hw : w ∈ (BoolFormula.minterm v).denote := hev
    rw [BoolFormula.denote_minterm, Set.mem_singleton_iff] at hw
    subst hw
    simpa [l] using hv
  · intro hw
    refine ⟨BoolFormula.minterm w, ⟨w, ?_, rfl⟩, ?_⟩
    · simpa [l] using hw
    · change w ∈ (BoolFormula.minterm w).denote
      rw [BoolFormula.denote_minterm]
      exact Set.mem_singleton w

/-- Embed an input expression over `I` as an IO expression over `I ∪ O` independent of `O`. -/
public def liftInput {I O : Type*} (i : InputExpr I) : IOExpr I O :=
  i ×ˢ Set.univ

/-- Embed an output expression over `O` as an IO expression over `I ∪ O` independent of `I`. -/
public def liftOutput {I O : Type*} (o : OutputExpr O) : IOExpr I O :=
  Set.univ ×ˢ o

/-- Existential projection `∃ I. x` of an IO expression onto outputs (`main.tex:558`). -/
public def existsInput {I O : Type*} (x : IOExpr I O) : OutputExpr O :=
  Prod.snd '' x

/-- Existential projection `∃ O. x` of an IO expression onto inputs. -/
public def existsOutput {I O : Type*} (x : IOExpr I O) : InputExpr I :=
  Prod.fst '' x

/-- Universal projection `∀ I. (i → y)` giving the maximal output `o` with `i ∧ o ≤ y`. -/
public def forallInput {I O : Type*} (i : InputExpr I) (y : IOExpr I O) : OutputExpr O :=
  {β | ∀ α ∈ i, (α, β) ∈ y}

/-- The input slice `{α | (α, β) ∈ y}` of an IO expression `y` at a fixed output valuation `β`. -/
public def inputSlice {I O : Type*} (y : IOExpr I O) (β : OutputVal O) : InputExpr I :=
  {α | (α, β) ∈ y}

@[simp]
public theorem mem_liftInput {I O : Type*} {i : InputExpr I} {w : IOVal I O} :
    w ∈ liftInput (O := O) i ↔ w.1 ∈ i := by
  simp [liftInput]

@[simp]
public theorem mem_liftOutput {I O : Type*} {o : OutputExpr O} {w : IOVal I O} :
    w ∈ liftOutput (I := I) o ↔ w.2 ∈ o := by
  simp [liftOutput]

@[simp]
public theorem liftInput_univ {I O : Type*} :
    liftInput (I := I) (O := O) Set.univ = Set.univ := by
  ext w; simp

@[simp]
public theorem liftInput_empty {I O : Type*} :
    liftInput (I := I) (O := O) ∅ = ∅ := by
  ext w; simp

@[simp]
public theorem liftOutput_univ {I O : Type*} :
    liftOutput (I := I) (O := O) Set.univ = Set.univ := by
  ext w; simp

@[simp]
public theorem liftOutput_empty {I O : Type*} :
    liftOutput (I := I) (O := O) ∅ = ∅ := by
  ext w; simp

@[simp]
public theorem liftInput_inter {I O : Type*} (i j : InputExpr I) :
    liftInput (O := O) (i ∩ j) = liftInput i ∩ liftInput j := by
  ext w; simp

@[simp]
public theorem liftOutput_inter {I O : Type*} (o₁ o₂ : OutputExpr O) :
    liftOutput (I := I) (o₁ ∩ o₂) = liftOutput o₁ ∩ liftOutput o₂ := by
  ext w; simp

@[simp]
public theorem mem_existsInput {I O : Type*} {x : IOExpr I O} {β : OutputVal O} :
    β ∈ existsInput x ↔ ∃ α, (α, β) ∈ x := by
  simp [existsInput]

@[simp]
public theorem mem_existsOutput {I O : Type*} {x : IOExpr I O} {α : InputVal I} :
    α ∈ existsOutput x ↔ ∃ β, (α, β) ∈ x := by
  simp [existsOutput]

@[simp]
public theorem mem_forallInput {I O : Type*} {i : InputExpr I} {y : IOExpr I O}
    {β : OutputVal O} :
    β ∈ forallInput i y ↔ ∀ α ∈ i, (α, β) ∈ y :=
  Iff.rfl

@[simp]
public theorem mem_inputSlice {I O : Type*} {y : IOExpr I O} {β : OutputVal O}
    {α : InputVal I} :
    α ∈ inputSlice y β ↔ (α, β) ∈ y :=
  Iff.rfl

/-- An input is *pure* if it is an atom of the input Boolean algebra, i.e., a singleton valuation
corresponding to a complete conjunction of all symbols in `I` (`main.tex:110-113`). -/
public def IsPureInput {I : Type*} (i : InputExpr I) : Prop :=
  IsAtom i

/-- An output is *pure* if it is an atom of the output Boolean algebra (`main.tex:110-111`). -/
public def IsPureOutput {O : Type*} (o : OutputExpr O) : Prop :=
  IsAtom o

/-- An IO is *pure* if it is an atom of the IO Boolean algebra (`main.tex:114-116`). -/
public def IsPureIO {I O : Type*} (x : IOExpr I O) : Prop :=
  IsAtom x

/-- Characterization of pure inputs as singletons. -/
public theorem isPureInput_iff {I : Type*} {i : InputExpr I} :
    IsPureInput i ↔ ∃ α : InputVal I, i = {α} :=
  Set.isAtom_iff

/-- Characterization of pure outputs as singletons. -/
public theorem isPureOutput_iff {O : Type*} {o : OutputExpr O} :
    IsPureOutput o ↔ ∃ β : OutputVal O, o = {β} :=
  Set.isAtom_iff

/-- Characterization of pure IOs as singletons. -/
public theorem isPureIO_iff {I O : Type*} {x : IOExpr I O} :
    IsPureIO x ↔ ∃ w : IOVal I O, x = {w} :=
  Set.isAtom_iff

/-- Two Boolean expressions (inputs, outputs, or IOs) are *compatible* if their conjunction is
satisfiable, i.e., `x ∧ y ≠ ⊥` (`main.tex:116-117`). -/
def Compatible {α : Type*} (x y : Set α) : Prop :=
  (x ∩ y).Nonempty

/-- Characterization of `Compatible` via nonempty intersection. -/
theorem compatible_iff {α : Type*} {x y : Set α} :
    Compatible x y ↔ (x ∩ y).Nonempty :=
  Iff.rfl

/-- Compatibility characterization as `x ⊓ y ≠ ⊥`. -/
public theorem compatible_iff_inf_ne_bot {α : Type*} {x y : Set α} :
    Compatible x y ↔ x ⊓ y ≠ ⊥ := by
  simp [Compatible, Set.nonempty_iff_ne_empty, Set.bot_eq_empty]

/-- Compatibility is symmetric. -/
public theorem Compatible.symm {α : Type*} {x y : Set α} (h : Compatible x y) :
    Compatible y x := by
  simpa [Compatible, Set.inter_comm] using h

/-- Compatibility is monotone in both arguments. -/
theorem Compatible.mono {α : Type*} {x x' y y' : Set α}
    (h : Compatible x y) (hx : x ⊆ x') (hy : y ⊆ y') :
    Compatible x' y' :=
  Set.Nonempty.mono (Set.inter_subset_inter hx hy) h

/-- An IO `x` is compatible with an input `i` iff `(liftInput i) ∧ x ≠ ⊥`. -/
public def InputCompatibleIO {I O : Type*} (i : InputExpr I) (x : IOExpr I O) : Prop :=
  Compatible (liftInput i) x

/-- Characterization of `InputCompatibleIO` via valuations. -/
public theorem inputCompatibleIO_iff {I O : Type*} {i : InputExpr I} {x : IOExpr I O} :
    InputCompatibleIO i x ↔ ∃ w ∈ x, w.1 ∈ i := by
  constructor
  · rintro ⟨w, hwi, hwx⟩
    exact ⟨w, hwx, mem_liftInput.mp hwi⟩
  · rintro ⟨w, hwx, hwi⟩
    exact ⟨w, mem_liftInput.mpr hwi, hwx⟩

/-- A pure IO `{w}` is compatible with `y` iff `w ∈ y`. -/
public theorem compatible_singleton_left {α : Type*} {w : α} {y : Set α} :
    Compatible ({w} : Set α) y ↔ w ∈ y := by
  simp [Compatible]

/-- A pure IO `{w}` is compatible with input `i` iff `w.1 ∈ i`. -/
public theorem inputCompatibleIO_singleton {I O : Type*} {i : InputExpr I} {w : IOVal I O} :
    InputCompatibleIO i ({w} : IOExpr I O) ↔ w.1 ∈ i := by
  simp [inputCompatibleIO_iff]

/-! ## Section 2: Symbolic IO-Labeled Büchi Automata and Bridge to `Cslib` -/

/-- A symbolic Büchi automaton `A = (Q, q₀, δ, B)` with transitions labeled by IO expressions
(`main.tex:119-125`). -/
@[ext]
public structure SymbolicBuchi (I O Q : Type*) where
  /-- Initial state `q₀`. -/
  init : Q
  /-- Transition relation `δ` using IO expressions as labels. -/
  transitions : Set (Q × IOExpr I O × Q)
  /-- Set `B ⊆ Q` of Büchi accepting states. -/
  buchi : Set Q

/-- Canonical concrete `Cslib.Automata.NA.Buchi` automaton induced by a `SymbolicBuchi` automaton
over concrete letter valuations `IOVal I O` (`main.tex:119-124`). -/
def SymbolicBuchi.toBuchi {I O Q : Type*} (A : SymbolicBuchi I O Q) :
    NA.Buchi Q (IOVal I O) where
  Tr p w q := ∃ y, (p, y, q) ∈ A.transitions ∧ w ∈ y
  start := {A.init}
  accept := A.buchi

/-- Transition relation of `A.toBuchi`. -/
theorem SymbolicBuchi.toBuchi_tr_iff {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {p q : Q} {w : IOVal I O} :
    A.toBuchi.Tr p w q ↔ ∃ y, (p, y, q) ∈ A.transitions ∧ w ∈ y := by rfl

/-- Initial states of `A.toBuchi`. -/
@[simp]
theorem SymbolicBuchi.toBuchi_start {I O Q : Type*} (A : SymbolicBuchi I O Q) :
    A.toBuchi.start = {A.init} := by rfl

/-- Accepting states of `A.toBuchi`. -/
@[simp]
theorem SymbolicBuchi.toBuchi_accept {I O Q : Type*} (A : SymbolicBuchi I O Q) :
    A.toBuchi.accept = A.buchi := by rfl

/-- Characteristic function `χ_B(q) ∈ {0, 1}` of the Büchi state set (`main.tex:137-138`). -/
public noncomputable def SymbolicBuchi.chiB {I O Q : Type*} (A : SymbolicBuchi I O Q)
    (q : Q) : ℤ := by
  classical
  exact if q ∈ A.buchi then 1 else 0

/-- `chiB` evaluates to `1` on Büchi states. -/
public theorem SymbolicBuchi.chiB_of_mem {I O Q : Type*} (A : SymbolicBuchi I O Q) {q : Q}
    (hq : q ∈ A.buchi) : A.chiB q = 1 := by
  classical
  change (if q ∈ A.buchi then (1 : ℤ) else 0) = 1
  simp only [hq, ↓reduceIte]

/-- `chiB` evaluates to `0` on non-Büchi states. -/
public theorem SymbolicBuchi.chiB_of_not_mem {I O Q : Type*} (A : SymbolicBuchi I O Q) {q : Q}
    (hq : q ∉ A.buchi) : A.chiB q = 0 := by
  classical
  change (if q ∈ A.buchi then (1 : ℤ) else 0) = 0
  simp only [hq, ↓reduceIte]

/-! ## Section 3.2–3.3 & 4.4: IO-Actions, Input-Actions, Validity, Sufficiency, Terminality -/

/-- An IO-action is a set of state pairs `(p, q) ∈ Q × Q` (`main.tex:234-238`). -/
public abbrev IOAction (Q : Type*) := Set (Q × Q)

/-- The IO-action `ioact(x)` of an IO expression `x` (`main.tex:236-238`). -/
public def SymbolicBuchi.ioact {I O Q : Type*} (A : SymbolicBuchi I O Q)
    (x : IOExpr I O) : IOAction Q :=
  {pq | ∃ y, (pq.1, y, pq.2) ∈ A.transitions ∧ Compatible x y}

/-- Membership characterization of `ioact`. -/
public theorem SymbolicBuchi.mem_ioact_iff {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {x : IOExpr I O} {p q : Q} :
    (p, q) ∈ A.ioact x ↔ ∃ y, (p, y, q) ∈ A.transitions ∧ Compatible x y := by rfl

/-- `ioact` is monotone with respect to inclusion of IO expressions. -/
theorem SymbolicBuchi.ioact_mono {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {x y : IOExpr I O} (h : x ⊆ y) :
    A.ioact x ⊆ A.ioact y := by
  rintro ⟨p, q⟩ ⟨z, htr, hcomp⟩
  exact ⟨z, htr, hcomp.mono h Set.Subset.rfl⟩

/-- The literal input-action `iact(i)` of an input `i`, collecting `ioact(x)` over all IOs `x`
compatible with `i` (`main.tex:241-244`). -/
def SymbolicBuchi.iact {I O Q : Type*} (A : SymbolicBuchi I O Q)
    (i : InputExpr I) : Set (IOAction Q) :=
  {a | ∃ x : IOExpr I O, InputCompatibleIO i x ∧ a = A.ioact x}

/-- Membership characterization of `iact`. -/
theorem SymbolicBuchi.mem_iact_iff {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {i : InputExpr I} {a : IOAction Q} :
    a ∈ A.iact i ↔ ∃ x : IOExpr I O, InputCompatibleIO i x ∧ a = A.ioact x := by rfl

/-- The pure-IO input-action `iactPure(i)`, collecting `ioact(x)` over pure IOs `x` compatible
with `i` (matching the union index of `cpre_i` at `main.tex:146`). -/
def SymbolicBuchi.iactPure {I O Q : Type*} (A : SymbolicBuchi I O Q)
    (i : InputExpr I) : Set (IOAction Q) :=
  {a | ∃ x : IOExpr I O, IsPureIO x ∧ InputCompatibleIO i x ∧ a = A.ioact x}

/-- Membership characterization of `iactPure`. -/
theorem SymbolicBuchi.mem_iactPure_iff {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {i : InputExpr I} {a : IOAction Q} :
    a ∈ A.iactPure i ↔
      ∃ x : IOExpr I O, IsPureIO x ∧ InputCompatibleIO i x ∧ a = A.ioact x := by rfl

/-- An IO `x` is *valid* if there is a pure IO with the same IO-action (`main.tex:264-266`). -/
def SymbolicBuchi.IsValidIO {I O Q : Type*} (A : SymbolicBuchi I O Q)
    (x : IOExpr I O) : Prop :=
  ∃ y : IOExpr I O, IsPureIO y ∧ A.ioact x = A.ioact y

/-- Characterization of `IsValidIO`. -/
theorem SymbolicBuchi.isValidIO_iff {I O Q : Type*} (A : SymbolicBuchi I O Q) {x : IOExpr I O} :
    A.IsValidIO x ↔ ∃ y : IOExpr I O, IsPureIO y ∧ A.ioact x = A.ioact y := by rfl

/-- An input `i` is *valid* (with respect to `iact`) if there is a pure input with the same
input-action (`main.tex:264-266`). -/
def SymbolicBuchi.IsValidInput {I O Q : Type*} (A : SymbolicBuchi I O Q)
    (i : InputExpr I) : Prop :=
  ∃ j : InputExpr I, IsPureInput j ∧ A.iact i = A.iact j

/-- Characterization of `IsValidInput`. -/
theorem SymbolicBuchi.isValidInput_iff {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {i : InputExpr I} :
    A.IsValidInput i ↔ ∃ j : InputExpr I, IsPureInput j ∧ A.iact i = A.iact j := by rfl

/-- An input `i` is *pure-valid* if there is a pure input with the same pure-IO input-action. -/
def SymbolicBuchi.IsValidInputPure {I O Q : Type*} (A : SymbolicBuchi I O Q)
    (i : InputExpr I) : Prop :=
  ∃ j : InputExpr I, IsPureInput j ∧ A.iactPure i = A.iactPure j

/-- Characterization of `IsValidInputPure`. -/
theorem SymbolicBuchi.isValidInputPure_iff {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {i : InputExpr I} :
    A.IsValidInputPure i ↔
      ∃ j : InputExpr I, IsPureInput j ∧ A.iactPure i = A.iactPure j := by rfl

/-- A set `X` of IOs is *sufficient* if every element of `X` is valid and `X` realizes all
IO-actions of pure IOs (`main.tex:266-269`). -/
def SymbolicBuchi.IsSufficientIOs {I O Q : Type*} (A : SymbolicBuchi I O Q)
    (X : Set (IOExpr I O)) : Prop :=
  (∀ x ∈ X, A.IsValidIO x) ∧
    (A.ioact '' X = A.ioact '' {x : IOExpr I O | IsPureIO x})

/-- Characterization of `IsSufficientIOs`. -/
theorem SymbolicBuchi.isSufficientIOs_iff {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {X : Set (IOExpr I O)} :
    A.IsSufficientIOs X ↔
      (∀ x ∈ X, A.IsValidIO x) ∧
        (A.ioact '' X = A.ioact '' {x : IOExpr I O | IsPureIO x}) := by rfl

/-- A set `E` of inputs is *sufficient* if every element of `E` is valid and `E` realizes all
input-actions of pure inputs (`main.tex:269-270`). -/
def SymbolicBuchi.IsSufficientInputs {I O Q : Type*} (A : SymbolicBuchi I O Q)
    (E : Set (InputExpr I)) : Prop :=
  (∀ i ∈ E, A.IsValidInput i) ∧
    (A.iact '' E = A.iact '' {i : InputExpr I | IsPureInput i})

/-- Characterization of `IsSufficientInputs`. -/
theorem SymbolicBuchi.isSufficientInputs_iff {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {E : Set (InputExpr I)} :
    A.IsSufficientInputs E ↔
      (∀ i ∈ E, A.IsValidInput i) ∧
        (A.iact '' E = A.iact '' {i : InputExpr I | IsPureInput i}) := by rfl

/-- Pure-IO variant of a sufficient set of inputs. -/
def SymbolicBuchi.IsSufficientInputsPure {I O Q : Type*} (A : SymbolicBuchi I O Q)
    (E : Set (InputExpr I)) : Prop :=
  (∀ i ∈ E, A.IsValidInputPure i) ∧
    (A.iactPure '' E = A.iactPure '' {i : InputExpr I | IsPureInput i})

/-- Characterization of `IsSufficientInputsPure`. -/
theorem SymbolicBuchi.isSufficientInputsPure_iff {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {E : Set (InputExpr I)} :
    A.IsSufficientInputsPure E ↔
      (∀ i ∈ E, A.IsValidInputPure i) ∧
        (A.iactPure '' E = A.iactPure '' {i : InputExpr I | IsPureInput i}) := by rfl

/-- An IO `x` is *terminal* if for every compatible IO `y`, `ioact(x) ⊆ ioact(y)`
(`main.tex:389-391`). -/
def SymbolicBuchi.IsTerminalIO {I O Q : Type*} (A : SymbolicBuchi I O Q)
    (x : IOExpr I O) : Prop :=
  ∀ y : IOExpr I O, Compatible x y → A.ioact x ⊆ A.ioact y

/-- Characterization of `IsTerminalIO`. -/
theorem SymbolicBuchi.isTerminalIO_iff {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {x : IOExpr I O} :
    A.IsTerminalIO x ↔ ∀ y : IOExpr I O, Compatible x y → A.ioact x ⊆ A.ioact y := by rfl

/-- An input `i` is *terminal* if for every compatible input `j`, `iact(i) ⊆ iact(j)`
(`main.tex:391-394`). -/
def SymbolicBuchi.IsTerminalInput {I O Q : Type*} (A : SymbolicBuchi I O Q)
    (i : InputExpr I) : Prop :=
  ∀ j : InputExpr I, Compatible i j → A.iact i ⊆ A.iact j

/-- Characterization of `IsTerminalInput`. -/
theorem SymbolicBuchi.isTerminalInput_iff {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {i : InputExpr I} :
    A.IsTerminalInput i ↔ ∀ j : InputExpr I, Compatible i j → A.iact i ⊆ A.iact j := by rfl

/-- Pure-IO variant of a terminal input. -/
def SymbolicBuchi.IsTerminalInputPure {I O Q : Type*} (A : SymbolicBuchi I O Q)
    (i : InputExpr I) : Prop :=
  ∀ j : InputExpr I, Compatible i j → A.iactPure i ⊆ A.iactPure j

/-- Characterization of `IsTerminalInputPure`. -/
theorem SymbolicBuchi.isTerminalInputPure_iff {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {i : InputExpr I} :
    A.IsTerminalInputPure i ↔
      ∀ j : InputExpr I, Compatible i j → A.iactPure i ⊆ A.iactPure j := by rfl

/-! ## Section 2: Bounded Vectors, Clamped Subtraction, `bwd`, `cpre`, `cpre*` -/

/-- Bounded integer valuation in `{-1, 0, ..., k}` (`main.tex:131-133`), with `-1` as the
implicit minimum value and `k` as the upper bound. -/
@[ext]
public structure BoundedVal (k : ℕ) where
  /-- Underlying integer value in `[-1, k]`. -/
  val : ℤ
  /-- Implicit lower bound `-1`. -/
  neg_one_le : -1 ≤ val
  /-- Problem upper bound `k`. -/
  le_bound : val ≤ k

public instance (k : ℕ) : DecidableEq (BoundedVal k) := fun a b ↦
  decidable_of_iff (a.val = b.val) (BoundedVal.ext_iff.symm)

public instance (k : ℕ) : LinearOrder (BoundedVal k) :=
  LinearOrder.lift' BoundedVal.val (fun _ _ h ↦ BoundedVal.ext h)

@[simp]
public theorem BoundedVal.le_iff {k : ℕ} {a b : BoundedVal k} :
    a ≤ b ↔ a.val ≤ b.val :=
  Iff.rfl

@[simp]
public theorem BoundedVal.lt_iff {k : ℕ} {a b : BoundedVal k} :
    a < b ↔ a.val < b.val :=
  Iff.rfl

/-- Minimum bounded value `-1`. -/
def BoundedVal.botVal (k : ℕ) : BoundedVal k :=
  ⟨-1, le_rfl, by omega⟩

/-- Maximum bounded value `k`. -/
def BoundedVal.topVal (k : ℕ) : BoundedVal k :=
  ⟨k, by omega, le_rfl⟩

/-- Zero bounded value `0`. -/
def BoundedVal.zeroVal (k : ℕ) : BoundedVal k :=
  ⟨0, by omega, by omega⟩

instance (k : ℕ) : BoundedOrder (BoundedVal k) where
  bot := BoundedVal.botVal k
  bot_le a := by exact a.neg_one_le
  top := BoundedVal.topVal k
  le_top a := by exact a.le_bound

instance (k : ℕ) : Inhabited (BoundedVal k) := ⟨⊥⟩

@[simp]
theorem BoundedVal.bot_val {k : ℕ} : (⊥ : BoundedVal k).val = -1 := by rfl

@[simp]
theorem BoundedVal.top_val {k : ℕ} : (⊤ : BoundedVal k).val = k := by rfl

@[simp]
theorem BoundedVal.zeroVal_val {k : ℕ} : (BoundedVal.zeroVal k).val = 0 := by rfl

/-- Equivalence between `BoundedVal k` and `Fin (k + 2)`. -/
def BoundedVal.equivFin (k : ℕ) : BoundedVal k ≃ Fin (k + 2) where
  toFun x := ⟨(x.val + 1).toNat, by
    have h1 := x.neg_one_le
    have h2 := x.le_bound
    omega⟩
  invFun n := ⟨(n.val : ℤ) - 1, by omega, by omega⟩
  left_inv x := by
    apply BoundedVal.ext
    dsimp
    have h1 := x.neg_one_le
    omega
  right_inv n := by
    apply Fin.ext
    dsimp
    omega

instance (k : ℕ) : Fintype (BoundedVal k) :=
  Fintype.ofEquiv (Fin (k + 2)) (BoundedVal.equivFin k).symm

/-- Cardinality of `BoundedVal k` is `k + 2`. -/
theorem BoundedVal.card (k : ℕ) : Fintype.card (BoundedVal k) = k + 2 := by
  rw [Fintype.card_congr (BoundedVal.equivFin k), Fintype.card_fin]

/-- Infimum of a set of bounded values in `{-1, 0, ..., k}`, returning `⊤ = k` on the empty set. -/
noncomputable def BoundedVal.setInf {k : ℕ} (S : Set (BoundedVal k)) : BoundedVal k := by
  classical
  exact if h : S.Nonempty then
    (Set.toFinite S).toFinset.min' ((Set.Finite.toFinset_nonempty _).mpr h)
  else ⊤

/-- Lower-bound characterization of `BoundedVal.setInf`. -/
theorem BoundedVal.le_setInf_iff {k : ℕ} {S : Set (BoundedVal k)} {x : BoundedVal k} :
    x ≤ BoundedVal.setInf S ↔ ∀ y ∈ S, x ≤ y := by
  classical
  by_cases h : S.Nonempty
  · simp only [BoundedVal.setInf, h, ↓reduceDIte, Finset.le_min'_iff, Set.Finite.mem_toFinset]
  · rw [Set.not_nonempty_iff_eq_empty] at h
    subst h
    simp [BoundedVal.setInf]

/-- Every element of `S` dominates `BoundedVal.setInf S`. -/
theorem BoundedVal.setInf_le {k : ℕ} {S : Set (BoundedVal k)} {y : BoundedVal k}
    (hy : y ∈ S) : BoundedVal.setInf S ≤ y :=
  (BoundedVal.le_setInf_iff.mp le_rfl) y hy

/-- `BoundedVal.setInf` of the empty set is `⊤ = k`. -/
@[simp]
theorem BoundedVal.setInf_empty {k : ℕ} :
    BoundedVal.setInf (∅ : Set (BoundedVal k)) = ⊤ := by
  classical
  simp [BoundedVal.setInf]

/-- `BoundedVal.setInf` is antitone in the set argument. -/
theorem BoundedVal.setInf_anti {k : ℕ} {S T : Set (BoundedVal k)} (h : S ⊆ T) :
    BoundedVal.setInf T ≤ BoundedVal.setInf S :=
  BoundedVal.le_setInf_iff.mpr fun _ hy ↦ BoundedVal.setInf_le (h hy)

/-- Clamped subtraction `v - b` with `-1` as the implicit floor (`(-1) - 1 = -1`,
`main.tex:132-133, 140`). -/
def clampedSub {k : ℕ} (v : BoundedVal k) (dec : Bool) : BoundedVal k :=
  if dec then
    ⟨max (-1) (v.val - 1), le_max_left _ _, max_le (by omega) (by have := v.le_bound; omega)⟩
  else v

@[simp]
theorem clampedSub_false {k : ℕ} (v : BoundedVal k) : clampedSub v false = v := by rfl

@[simp]
public theorem clampedSub_bot {k : ℕ} (dec : Bool) : clampedSub (⊥ : BoundedVal k) dec = ⊥ := by
  cases dec <;> apply BoundedVal.ext <;> simp [clampedSub]

/-- Monotonicity of `clampedSub`. -/
public theorem clampedSub_mono {k : ℕ} {u v : BoundedVal k} (h : u ≤ v) (dec : Bool) :
    clampedSub u dec ≤ clampedSub v dec := by
  cases dec
  · exact h
  · change max (-1) (u.val - 1) ≤ max (-1) (v.val - 1)
    exact max_le_max_left (-1) (Int.sub_le_sub_right h 1)

/-- Arithmetic characterization of `0 ≤ u ≤ clampedSub v dec`. -/
public theorem le_clampedSub_of_nonneg {k : ℕ} {u v : BoundedVal k} {dec : Bool}
    (hu : 0 ≤ u.val) (h : u ≤ clampedSub v dec) :
    u.val + (if dec then 1 else 0) ≤ v.val := by
  cases dec with
  | false =>
    change u.val ≤ v.val at h
    simpa using h
  | true =>
    change u.val ≤ max (-1) (v.val - 1) at h
    have h1 : u.val ≤ v.val - 1 := by
      rcases le_max_iff.mp h with hneg | hsub
      · omega
      · exact hsub
    simpa using (by omega : u.val + 1 ≤ v.val)

/-- Converse arithmetic bound for `clampedSub`. -/
public theorem le_clampedSub_iff_of_nonneg {k : ℕ} {u v : BoundedVal k} {dec : Bool}
    (hu : 0 ≤ u.val) :
    u ≤ clampedSub v dec ↔ u.val + (if dec then 1 else 0) ≤ v.val := by
  constructor
  · exact le_clampedSub_of_nonneg hu
  · intro h
    cases dec with
    | false =>
      change u.val ≤ v.val
      simpa using h
    | true =>
      change u.val ≤ max (-1) (v.val - 1)
      have hsub : u.val ≤ v.val - 1 := by
        simp only [ite_true] at h
        omega
      exact le_max_of_le_right hsub

/-- Vectors over `A` with bound `k`, i.e., elements of `{-1, 0, ..., k}^Q` ordered pointwise
by domination (`v ≤ u` means `u` dominates `v`, `main.tex:129-133, 152-155`). -/
public abbrev Vec (Q : Type*) (k : ℕ) := Q → BoundedVal k

/-- Backward step `bwd(v, a)` induced by an IO-action `a : IOAction Q` (`main.tex:138-141, 236`). -/
noncomputable def SymbolicBuchi.bwdAction {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} (v : Vec Q k) (a : IOAction Q) : Vec Q k := by
  classical
  exact fun p ↦
    BoundedVal.setInf {x | ∃ q, (p, q) ∈ a ∧ x = clampedSub (v q) (decide (q ∈ A.buchi))}

/-- Lower-bound characterization of `bwdAction` at a state `p`. -/
theorem SymbolicBuchi.le_bwdAction_iff {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} {x : BoundedVal k} {v : Vec Q k} {a : IOAction Q} {p : Q} :
    x ≤ A.bwdAction v a p ↔
      ∀ q, (p, q) ∈ a → x ≤ clampedSub (v q) (by classical exact decide (q ∈ A.buchi)) := by
  classical
  simp only [SymbolicBuchi.bwdAction, BoundedVal.le_setInf_iff, Set.mem_ofPred_eq]
  constructor
  · intro h q hpq
    exact h _ ⟨q, hpq, rfl⟩
  · rintro h _ ⟨q, hpq, rfl⟩
    exact h q hpq

/-- Vector-level lower-bound characterization of `bwdAction`. -/
public theorem SymbolicBuchi.vec_le_bwdAction_iff {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} {u v : Vec Q k} {a : IOAction Q} :
    u ≤ A.bwdAction v a ↔
      ∀ p q, (p, q) ∈ a → u p ≤ clampedSub (v q) (by classical exact decide (q ∈ A.buchi)) := by
  constructor
  · intro h p q hpq
    exact (A.le_bwdAction_iff.mp (h p)) q hpq
  · intro h p
    exact A.le_bwdAction_iff.mpr fun q hpq ↦ h p q hpq

/-- `bwdAction` is monotone in the vector `v`. -/
public theorem SymbolicBuchi.bwdAction_mono_vec {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} {u v : Vec Q k} (h : u ≤ v) (a : IOAction Q) :
    A.bwdAction u a ≤ A.bwdAction v a := by
  classical
  rw [A.vec_le_bwdAction_iff]
  intro p q hpq
  exact le_trans ((A.le_bwdAction_iff.mp le_rfl) q hpq) (clampedSub_mono (h q) _)

/-- `bwdAction` is antitone in the IO-action `a`. -/
public theorem SymbolicBuchi.bwdAction_anti_action {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} (v : Vec Q k) {a₁ a₂ : IOAction Q} (h : a₁ ⊆ a₂) :
    A.bwdAction v a₂ ≤ A.bwdAction v a₁ := by
  classical
  rw [A.vec_le_bwdAction_iff]
  intro p q hpq
  exact (A.le_bwdAction_iff.mp le_rfl) q (h hpq)

/-- Backward step `bwd(v, x)` for an IO expression `x` (`main.tex:138-141`). -/
noncomputable def SymbolicBuchi.bwdVec {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} (v : Vec Q k) (x : IOExpr I O) : Vec Q k :=
  A.bwdAction v (A.ioact x)

/-- Equality connecting `bwdVec` to `bwdAction` via `ioact`. -/
theorem SymbolicBuchi.bwdVec_eq_bwdAction {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} (v : Vec Q k) (x : IOExpr I O) :
    A.bwdVec v x = A.bwdAction v (A.ioact x) := by rfl

/-- `bwdVec` is monotone in `v`. -/
theorem SymbolicBuchi.bwdVec_mono {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} {u v : Vec Q k} (h : u ≤ v) (x : IOExpr I O) :
    A.bwdVec u x ≤ A.bwdVec v x :=
  A.bwdAction_mono_vec h (A.ioact x)

/-- Literal pointwise image `bwd_lit(S, x) = {bwd(v, x) | v ∈ S}` (`main.tex:142-143`). -/
noncomputable def SymbolicBuchi.bwdImage {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} (S : Set (Vec Q k)) (x : IOExpr I O) : Set (Vec Q k) :=
  (fun v ↦ A.bwdVec v x) '' S

/-- Membership characterization of `bwdImage`. -/
theorem SymbolicBuchi.mem_bwdImage_iff {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} {S : Set (Vec Q k)} {x : IOExpr I O} {u : Vec Q k} :
    u ∈ A.bwdImage S x ↔ ∃ v ∈ S, A.bwdVec v x = u := by rfl

/-- Literal controllable predecessor `cpre_lit_i(S)` without downward closure (`main.tex:146`). -/
noncomputable def SymbolicBuchi.cpreLiteral {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} (i : InputExpr I) (S : Set (Vec Q k)) : Set (Vec Q k) :=
  S ∩ ⋃ (x : IOExpr I O) (_ : IsPureIO x) (_ : InputCompatibleIO i x), A.bwdImage S x

/-- Membership characterization of `cpreLiteral`. -/
theorem SymbolicBuchi.mem_cpreLiteral_iff {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} {i : InputExpr I} {S : Set (Vec Q k)} {u : Vec Q k} :
    u ∈ A.cpreLiteral i S ↔
      u ∈ S ∧ ∃ x : IOExpr I O, IsPureIO x ∧ InputCompatibleIO i x ∧ u ∈ A.bwdImage S x := by
  change u ∈ S ∩ ⋃ (x : IOExpr I O) (_ : IsPureIO x) (_ : InputCompatibleIO i x),
    A.bwdImage S x ↔ _
  simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]

/-- Downward-closed backward image `bwd(S, a)` on downsets for an IO-action `a`. -/
public noncomputable def SymbolicBuchi.bwdDownAction {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} (S : LowerSet (Vec Q k)) (a : IOAction Q) : LowerSet (Vec Q k) :=
  lowerClosure ((fun v ↦ A.bwdAction v a) '' (S : Set (Vec Q k)))

/-- Membership characterization of `bwdDownAction`. -/
public theorem SymbolicBuchi.mem_bwdDownAction_iff {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} {S : LowerSet (Vec Q k)} {a : IOAction Q} {u : Vec Q k} :
    u ∈ A.bwdDownAction S a ↔ ∃ v ∈ S, u ≤ A.bwdAction v a := by
  simp only [SymbolicBuchi.bwdDownAction, mem_lowerClosure, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, huv⟩
    exact ⟨v, hv, huv⟩
  · rintro ⟨v, hv, huv⟩
    exact ⟨A.bwdAction v a, ⟨v, hv, rfl⟩, huv⟩

/-- `bwdDownAction` is monotone in the downset `S`. -/
public theorem SymbolicBuchi.bwdDownAction_mono {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} {S T : LowerSet (Vec Q k)} (h : S ≤ T) (a : IOAction Q) :
    A.bwdDownAction S a ≤ A.bwdDownAction T a := by
  intro u hu
  rcases A.mem_bwdDownAction_iff.mp hu with ⟨v, hv, huv⟩
  exact A.mem_bwdDownAction_iff.mpr ⟨v, h hv, huv⟩

/-- `bwdDownAction` is antitone in the IO-action `a`. -/
public theorem SymbolicBuchi.bwdDownAction_anti_action {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} (S : LowerSet (Vec Q k)) {a₁ a₂ : IOAction Q} (h : a₁ ⊆ a₂) :
    A.bwdDownAction S a₂ ≤ A.bwdDownAction S a₁ := by
  intro u hu
  rcases A.mem_bwdDownAction_iff.mp hu with ⟨v, hv, huv⟩
  exact A.mem_bwdDownAction_iff.mpr ⟨v, hv, le_trans huv (A.bwdAction_anti_action v h)⟩

/-- Downward-closed backward image `bwd(S, x)` on downsets for an IO expression `x`. -/
noncomputable def SymbolicBuchi.bwdDown {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} (S : LowerSet (Vec Q k)) (x : IOExpr I O) : LowerSet (Vec Q k) :=
  A.bwdDownAction S (A.ioact x)

/-- Equality connecting `bwdDown` to `bwdDownAction` via `ioact`. -/
theorem SymbolicBuchi.bwdDown_eq_bwdDownAction {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} (S : LowerSet (Vec Q k)) (x : IOExpr I O) :
    A.bwdDown S x = A.bwdDownAction S (A.ioact x) := by rfl

/-- Membership characterization of `bwdDown`. -/
public theorem SymbolicBuchi.mem_bwdDown_iff {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} {S : LowerSet (Vec Q k)} {x : IOExpr I O} {u : Vec Q k} :
    u ∈ A.bwdDown S x ↔ ∃ v ∈ S, u ≤ A.bwdVec v x :=
  A.mem_bwdDownAction_iff

/-- Action-based controllable predecessor `cpre_act(S)` (`main.tex:302, 313-317`). -/
public noncomputable def SymbolicBuchi.cpreDownAction {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} (act : Set (IOAction Q)) (S : LowerSet (Vec Q k)) : LowerSet (Vec Q k) :=
  S ⊓ ⨆ a ∈ act, A.bwdDownAction S a

/-- Membership characterization of `cpreDownAction`. -/
theorem SymbolicBuchi.mem_cpreDownAction_iff {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} {act : Set (IOAction Q)} {S : LowerSet (Vec Q k)} {u : Vec Q k} :
    u ∈ A.cpreDownAction act S ↔ u ∈ S ∧ ∃ a ∈ act, ∃ v ∈ S, u ≤ A.bwdAction v a := by
  simp only [SymbolicBuchi.cpreDownAction, LowerSet.mem_inf_iff, LowerSet.mem_iSup_iff,
    A.mem_bwdDownAction_iff, exists_prop]

/-- `cpreDownAction` is monotone in `S`. -/
public theorem SymbolicBuchi.cpreDownAction_mono {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} (act : Set (IOAction Q)) :
    Monotone (A.cpreDownAction (k := k) act) := by
  intro S T hST u hu
  rcases A.mem_cpreDownAction_iff.mp hu with ⟨huS, a, ha, v, hvS, huv⟩
  exact A.mem_cpreDownAction_iff.mpr ⟨hST huS, a, ha, v, hST hvS, huv⟩

/-- `cpreDownAction` is deflationary: `cpre_act(S) ≤ S`. -/
public theorem SymbolicBuchi.cpreDownAction_le {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} (act : Set (IOAction Q)) (S : LowerSet (Vec Q k)) :
    A.cpreDownAction act S ≤ S :=
  fun _ hu ↦ (A.mem_cpreDownAction_iff.mp hu).1

/-- Downset controllable predecessor `cpre_i(S)` for an input `i` (`main.tex:146, 152`). -/
noncomputable def SymbolicBuchi.cpreDown {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} (i : InputExpr I) (S : LowerSet (Vec Q k)) : LowerSet (Vec Q k) :=
  A.cpreDownAction (A.iactPure i) S

/-- Equality connecting `cpreDown` to `cpreDownAction` via `iactPure`. -/
theorem SymbolicBuchi.cpreDown_eq_cpreDownAction_iactPure {I O Q : Type*}
    (A : SymbolicBuchi I O Q) {k : ℕ} (i : InputExpr I) (S : LowerSet (Vec Q k)) :
    A.cpreDown i S = A.cpreDownAction (A.iactPure i) S := by rfl

/-- Membership characterization of `cpreDown`. -/
public theorem SymbolicBuchi.mem_cpreDown_iff {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} {i : InputExpr I} {S : LowerSet (Vec Q k)} {u : Vec Q k} :
    u ∈ A.cpreDown i S ↔
      u ∈ S ∧ ∃ x : IOExpr I O, IsPureIO x ∧ InputCompatibleIO i x ∧
        ∃ v ∈ S, u ≤ A.bwdVec v x := by
  rw [SymbolicBuchi.cpreDown, A.mem_cpreDownAction_iff]
  constructor
  · rintro ⟨huS, a, ⟨x, hxp, hix, rfl⟩, v, hvS, huv⟩
    exact ⟨huS, x, hxp, hix, v, hvS, huv⟩
  · rintro ⟨huS, x, hxp, hix, v, hvS, huv⟩
    exact ⟨huS, A.ioact x, ⟨x, hxp, hix, rfl⟩, v, hvS, huv⟩

/-- `cpreDown i` is monotone in `S`. -/
public theorem SymbolicBuchi.cpreDown_mono {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} (i : InputExpr I) :
    Monotone (A.cpreDown (k := k) i) :=
  A.cpreDownAction_mono (A.iactPure i)

/-- `cpreDown i` is deflationary: `cpre_i(S) ≤ S`. -/
public theorem SymbolicBuchi.cpreDown_le {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} (i : InputExpr I) (S : LowerSet (Vec Q k)) :
    A.cpreDown i S ≤ S :=
  A.cpreDownAction_le (A.iactPure i) S

/-- Simultaneous controllable predecessor across all pure inputs. -/
public noncomputable def SymbolicBuchi.cpreAll {I O Q : Type*} (A : SymbolicBuchi I O Q)
    (k : ℕ) : LowerSet (Vec Q k) →o LowerSet (Vec Q k) where
  toFun S := ⨅ (i : InputExpr I) (_ : IsPureInput i), A.cpreDown i S
  monotone' _ _ h := iInf₂_mono fun i _ ↦ A.cpreDown_mono i h

/-- Membership characterization of `cpreAll`. -/
theorem SymbolicBuchi.mem_cpreAll_iff {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} {S : LowerSet (Vec Q k)} {u : Vec Q k} :
    u ∈ A.cpreAll k S ↔ ∀ i : InputExpr I, IsPureInput i → u ∈ A.cpreDown i S := by
  change u ∈ ⨅ (i : InputExpr I) (_ : IsPureInput i), A.cpreDown i S ↔ _
  simp only [LowerSet.mem_iInf_iff]

/-- `cpreAll` is deflationary (`cpreAll S ≤ S`, using the existence of a pure input). -/
public theorem SymbolicBuchi.cpreAll_le {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} (S : LowerSet (Vec Q k)) :
    A.cpreAll k S ≤ S := by
  let i₀ : InputExpr I := {fun _ ↦ false}
  have hi₀ : IsPureInput i₀ := isPureInput_iff.mpr ⟨fun _ ↦ false, rfl⟩
  exact le_trans (iInf₂_le i₀ hi₀) (A.cpreDown_le i₀ S)

/-- Greatest fixed point `cpre*(S₀)` below `S₀` with respect to all pure inputs
(`main.tex:148-150`). -/
public noncomputable def SymbolicBuchi.cpreStar {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} (S₀ : LowerSet (Vec Q k)) : LowerSet (Vec Q k) :=
  OrderHom.gfp ⟨fun T ↦ S₀ ⊓ A.cpreAll k T,
    fun _ _ h ↦ inf_le_inf_left S₀ ((A.cpreAll k).monotone h)⟩

/-- `cpre*(S₀) ≤ S₀`. -/
public theorem SymbolicBuchi.cpreStar_le {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} (S₀ : LowerSet (Vec Q k)) :
    A.cpreStar S₀ ≤ S₀ := by
  let F : LowerSet (Vec Q k) →o LowerSet (Vec Q k) :=
    ⟨fun T ↦ S₀ ⊓ A.cpreAll k T, fun _ _ h ↦ inf_le_inf_left S₀ ((A.cpreAll k).monotone h)⟩
  change F.gfp ≤ S₀
  rw [← F.map_gfp]
  exact inf_le_left

/-- `cpre*(S₀)` is a fixed point of `cpre_i` for every pure input `i`. -/
public theorem SymbolicBuchi.cpreDown_cpreStar_eq {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} (S₀ : LowerSet (Vec Q k)) {i : InputExpr I} (hi : IsPureInput i) :
    A.cpreDown i (A.cpreStar S₀) = A.cpreStar S₀ := by
  apply le_antisymm (A.cpreDown_le i _)
  let F : LowerSet (Vec Q k) →o LowerSet (Vec Q k) :=
    ⟨fun T ↦ S₀ ⊓ A.cpreAll k T, fun _ _ h ↦ inf_le_inf_left S₀ ((A.cpreAll k).monotone h)⟩
  have hfix : F.gfp ≤ A.cpreAll k F.gfp := by
    calc F.gfp = S₀ ⊓ A.cpreAll k F.gfp := (F.map_gfp).symm
      _ ≤ A.cpreAll k F.gfp := inf_le_right
  exact le_trans hfix (iInf₂_le i hi)

/-- Coinduction principle for `cpre*(S₀)`: any downset `T ≤ S₀` invariant under `cpre_i` for all
pure inputs `i` satisfies `T ≤ cpre*(S₀)`. -/
public theorem SymbolicBuchi.le_cpreStar {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} {S₀ T : LowerSet (Vec Q k)} (hS₀ : T ≤ S₀)
    (hinv : ∀ i : InputExpr I, IsPureInput i → T ≤ A.cpreDown i T) :
    T ≤ A.cpreStar S₀ := by
  apply OrderHom.le_gfp
  exact le_inf hS₀ (show T ≤ A.cpreAll k T from le_iInf₂ fun i hi ↦ hinv i hi)

/-- Initial downset `safe_k`, the smallest downset containing the all-`k` vector
(`main.tex:161-162`). -/
public def safeSet (Q : Type*) (k : ℕ) : LowerSet (Vec Q k) :=
  LowerSet.Iic (fun _ ↦ (⊤ : BoundedVal k))

/-- Every vector in `Vec Q k` belongs to `safeSet Q k` (so `safeSet Q k = ⊤`). -/
theorem safeSet_eq_top (Q : Type*) (k : ℕ) : safeSet Q k = ⊤ := by
  ext v
  change v ≤ (fun _ ↦ (⊤ : BoundedVal k)) ↔ True
  exact ⟨fun _ ↦ trivial, fun _ _ ↦ le_top⟩

/-- The **BackwardRealizability** decision problem (`main.tex:164-170`): given a Büchi automaton
`A` and an integer `k > 0`, is there a vector `v ∈ cpre*(safe_k)` with `v_{q₀} ≥ 0`? -/
def SymbolicBuchi.BackwardRealizability {I O Q : Type*} (A : SymbolicBuchi I O Q)
    (k : ℕ) : Prop :=
  0 < k ∧ ∃ v ∈ A.cpreStar (safeSet Q k), 0 ≤ (v A.init).val

/-- Characterization of `BackwardRealizability`. -/
theorem SymbolicBuchi.backwardRealizability_iff {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} :
    A.BackwardRealizability k ↔
      0 < k ∧ ∃ v ∈ A.cpreStar (safeSet Q k), 0 ≤ (v A.init).val := by rfl

/-- Characterization of `cpreAll` as the infimum of `cpreDown` over all pure inputs. -/
theorem SymbolicBuchi.cpreAll_apply {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} (S : LowerSet (Vec Q k)) :
    A.cpreAll k S = ⨅ (i : InputExpr I) (_ : IsPureInput i), A.cpreDown i S := by rfl

/-- `clampedSub` with `dec = true` subtracts `1` clamped at `-1`. -/
theorem clampedSub_true_val {k : ℕ} (v : BoundedVal k) :
    (clampedSub v true).val = max (-1) (v.val - 1) := by rfl

attribute [nolint defsWithUnderscore]
  BoolFormula.denote BoolFormula.eval BoolFormula.minterm
  BoundedVal.botVal BoundedVal.equivFin BoundedVal.setInf BoundedVal.topVal BoundedVal.val
  BoundedVal.zeroVal Compatible IOAction IOExpr IOVal InputCompatibleIO InputExpr InputVal
  IsPureIO IsPureInput IsPureOutput OutputExpr OutputVal
  SymbolicBuchi.BackwardRealizability SymbolicBuchi.IsSufficientIOs
  SymbolicBuchi.IsSufficientInputs SymbolicBuchi.IsSufficientInputsPure SymbolicBuchi.IsTerminalIO
  SymbolicBuchi.IsTerminalInput SymbolicBuchi.IsTerminalInputPure SymbolicBuchi.IsValidIO
  SymbolicBuchi.IsValidInput SymbolicBuchi.IsValidInputPure SymbolicBuchi.buchi
  SymbolicBuchi.bwdAction SymbolicBuchi.bwdDown SymbolicBuchi.bwdDownAction
  SymbolicBuchi.bwdImage SymbolicBuchi.bwdVec SymbolicBuchi.chiB SymbolicBuchi.cpreAll
  SymbolicBuchi.cpreDown SymbolicBuchi.cpreDownAction SymbolicBuchi.cpreLiteral
  SymbolicBuchi.cpreStar SymbolicBuchi.iact SymbolicBuchi.iactPure SymbolicBuchi.init
  SymbolicBuchi.ioact SymbolicBuchi.toBuchi SymbolicBuchi.transitions Vec clampedSub
  existsInput existsOutput forallInput inputSlice instBoundedOrderBoundedVal
  instDecidableEqBoundedVal instFintypeBoundedVal instInhabitedBoundedVal
  instLinearOrderBoundedVal liftInput liftOutput safeSet

end Papers.arxiv_2204_06079
