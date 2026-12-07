module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher A. Esterhuyse, Tim Müller, L.
   Thomas van Binsbergen, "JustAct: A Framework for Auditable Multi-Agent Systems Regulated by
   Inter-Organisational Policies", arXiv:2502.00138v5, https://arxiv.org/abs/2502.00138v5, DOI:
   https://doi.org/10.46298/lmcs-22(3:9)2026. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs

/-!
# Core JustAct Ontology, Slick Policy Language, and Runtime System Definitions

This module formalizes the foundational types, relations, computable decision procedures, and
operational state-transition relations of the JustAct framework for auditable multi-agent systems
regulated by inter-organisational policies, under standard Lean axioms.

The development is organized into three parts matching `arXiv:2502.00138v5`:

1. **Abstract JustAct ontology**: the universe-polymorphic `Ontology` record together with
   configuration growth (`Ontology.Growing`), action effects (`Ontology.EffectOf`,
   `Ontology.EnactedEffect`), action permission criteria (`Ontology.ValidAct`, `Ontology.Sourced`,
   `Ontology.WeakBased`, `Ontology.Based`, `Ontology.Permitted`, `Ontology.Prohibited`),
   computable operator types (`Ontology.EnumEffectsOf`, `Ontology.DecPermitted`), and effect
   justification (`Ontology.Justifies`).
2. **Slick policy language**: rose-tree syntax for ground facts and pattern atoms (`RoseTree`,
   `Fact`, `Constant`, `Atom`), rule schemas (`Sign`, `Cond`, `Rule`), variable occurrence and
   rule safety (`HasVar`, `Atom.vars`, `Rule.Safe`), constructive safety decidability (`decSafe`),
   safe rules and policies (`SafeRule`, `Policy`), parameterized truth and validity (`slickTruth`,
   `slickValid`, `decValid`), and authorship reflection (`reflectAuthor`, `reflectAuthor_safe`,
   `reflectAuthorSafe`).
3. **Generic data-exchange runtime**: data-plane read/write effects (`Affects`), control messages
   and reflective policy extraction (`Message`, `extractOne`, `extract`), actor-reflective actions
   (`reflectActor`, `factRule`, `actorMessage`, `Action`), dynamic configurations (`Config`), the
   concrete ontology instantiation (`runtimeOntology`), elementary reconfigurations
   (`Reconfiguration`, `reconfigure`), local agent views and asynchronous transition steps
   (`Views`, `System`, `UpdateStep`, `UpdateChain`, `LiteralUpdateStep`, `LiteralUpdateChain`),
   view accuracy (`Accurate`), and the empty initial state (`initialConfig`, `initialSystem`).

## Main declarations

* `Papers.arxiv_2502_00138.Ontology`: abstract JustAct ontology signature.
* `Papers.arxiv_2502_00138.Ontology.Permitted`: action permission predicate combining validity,
  sourcing, and agreement basis.
* `Papers.arxiv_2502_00138.RoseTree`: finitely branching rose-tree syntax for Slick facts and
  atoms, equipped with computable `DecidableEq`.
* `Papers.arxiv_2502_00138.decSafe`: constructive decision procedure for Slick rule safety.
* `Papers.arxiv_2502_00138.decValid`: constructive decision procedure for Slick policy validity.
* `Papers.arxiv_2502_00138.reflectAuthor_safe`: preservation of rule safety under authorship
  reflection.
* `Papers.arxiv_2502_00138.runtimeOntology`: instantiation of `Ontology` with Slick policies and
  generic data-exchange runtime configurations.
* `Papers.arxiv_2502_00138.UpdateStep` and `Papers.arxiv_2502_00138.UpdateChain`: single-step
  and multi-step runtime transition relations matching Definition 5.16 (`payload(a) ⊆ v(α)` on
  `enact`), together with `UpdateStep.enactActor` specializing `α` to `a.actor` per Section 5.5's
  prose.
* `Papers.arxiv_2502_00138.LiteralUpdateStep` and
  `Papers.arxiv_2502_00138.LiteralUpdateChain`: counterpart transition relations with a reversed
  subset premise (`v α ⊆ a.payload` for an arbitrary agent `α`) on `enact`, retained for
  comparison against `UpdateStep`.

## Source correspondence

* Abstract ontology and parameters: Section 3 of `arXiv:2502.00138v5` (Figure 3, Definitions
  3.4–3.26, and Parameters 3.21–3.23).
* Slick syntax, safety, validity, and authorship reflection: Section 4 of `arXiv:2502.00138v5`
  (Definitions 4.1–4.17, Theorem 4.5, Lemmas 4.8, 4.13, 4.15, and Parameter 4.10).
* Generic data-exchange runtime carriers and transition system: Section 5 of `arXiv:2502.00138v5`
  (Definitions 5.1–5.19).
-/

public section

namespace Papers.arxiv_2502_00138

/-! ### Abstract JustAct Framework Ontology and Predicates -/

/-- Pointwise implication (inclusion) between unary predicates on a type `α`. -/
@[expose] def predSubset {α : Type*} (P Q : α → Prop) : Prop := ∀ x, P x → Q x

/-- Pointwise characterization of predicate inclusion `predSubset`. -/
theorem predSubset_iff {α : Type*} {P Q : α → Prop} : predSubset P Q ↔ ∀ x, P x → Q x := Iff.rfl

/-- Predicate inclusion on set-membership predicates coincides with set inclusion. -/
@[simp] theorem predSubset_mem_iff {α : Type*} (s t : Set α) :
    predSubset (· ∈ s) (· ∈ t) ↔ s ⊆ t := Iff.rfl

/-- Constructive decision witness for a proposition `P` (`P` or `¬ P`). -/
abbrev Decision (P : Prop) : Type := Decidable P

/-- Relational ontology signature parameterizing an instance of the JustAct framework across its
policy language, communication statics, policy-communication bridge, and configuration dynamics. -/
structure Ontology.{u₁, u₂, u₃, u₄, u₅, u₆} where
  /-- Syntactic carrier of policies. -/
  Policy : Type u₁
  /-- Carrier of evaluable Boolean policy queries (facts). -/
  Fact : Type u₂
  /-- Static truth semantics assigning to each policy the set of facts it entails. -/
  truth : Policy → Set Fact
  /-- Set of valid policies. -/
  valid : Set Policy
  /-- Carrier of autonomous agents participating in the multi-agent system. -/
  Agent : Type u₃
  /-- Carrier of static agent actions. -/
  Action : Type u₄
  /-- Carrier of static policy-carrying messages. -/
  Message : Type u₅
  /-- Authoring agent of a message. -/
  author : Message → Agent
  /-- Acting agent associated with an action. -/
  actor : Action → Agent
  /-- Designated agreement message serving as the basis of an action. -/
  basis : Action → Message
  /-- Finite list of payload messages carried by an action. -/
  payload : Action → List Message
  /-- Static relation associating each agent (affector) with the facts it affects. -/
  affects : Agent → Set Fact
  /-- Policy extracted from a message list. -/
  extract : List Message → Policy
  /-- Carrier of dynamic runtime configurations (system snapshots). -/
  Config : Type u₆
  /-- Set of actions enacted in a given configuration. -/
  enacted : Config → Set Action
  /-- Set of messages stated in a given configuration. -/
  stated : Config → Set Message
  /-- Set of messages agreed upon in a given configuration. -/
  agreed : Config → Set Message

namespace Ontology

/-- An effect in ontology `O` is an affector-fact pair `(α, f)`. -/
abbrev Effect (O : Ontology) : Type _ := O.Agent × O.Fact

/-- Configuration `c'` grows `c` when stated messages and enacted actions of `c` persist in `c'`. -/
@[expose] def Growing (O : Ontology) (c c' : O.Config) : Prop :=
  O.stated c ⊆ O.stated c' ∧ O.enacted c ⊆ O.enacted c'
/-- Unfolding characterization of configuration growth `Ontology.Growing`. -/
theorem growing_iff {O : Ontology} {c c' : O.Config} :
    O.Growing c c' ↔ O.stated c ⊆ O.stated c' ∧ O.enacted c ⊆ O.enacted c' := Iff.rfl
/-- Configuration growth preserves stated messages. -/
theorem Growing.stated_subset {O : Ontology} {c c' : O.Config} (h : O.Growing c c') :
    O.stated c ⊆ O.stated c' := h.1
/-- Configuration growth preserves enacted actions. -/
theorem Growing.enacted_subset {O : Ontology} {c c' : O.Config} (h : O.Growing c c') :
    O.enacted c ⊆ O.enacted c' := h.2

/-- Pair `e = (α, f)` is an effect of action `a` when `f` is true in the policy extracted from
`a`'s payload and agent `α` affects `f`. -/
@[expose] def EffectOf (O : Ontology) (a : O.Action) (e : O.Effect) : Prop :=
  e.2 ∈ O.truth (O.extract (O.payload a)) ∧ e.2 ∈ O.affects e.1
/-- Unfolding characterization of `Ontology.EffectOf` on an arbitrary effect pair. -/
theorem effectOf_iff {O : Ontology} {a : O.Action} {e : O.Effect} :
    O.EffectOf a e ↔ e.2 ∈ O.truth (O.extract (O.payload a)) ∧ e.2 ∈ O.affects e.1 := Iff.rfl
/-- Unfolding characterization of `Ontology.EffectOf` on an explicit pair `(α, f)`. -/
theorem effectOf_mk_iff {O : Ontology} {a : O.Action} {α : O.Agent} {f : O.Fact} :
    O.EffectOf a (α, f) ↔ f ∈ O.truth (O.extract (O.payload a)) ∧ f ∈ O.affects α := Iff.rfl

/-- Effect `e` is enacted in configuration `c` when some action enacted in `c` has effect `e`. -/
@[expose] def EnactedEffect (O : Ontology) (c : O.Config) (e : O.Effect) : Prop :=
  ∃ a, a ∈ O.enacted c ∧ O.EffectOf a e
/-- Unfolding characterization of `Ontology.EnactedEffect`. -/
theorem enactedEffect_iff {O : Ontology} {c : O.Config} {e : O.Effect} :
    O.EnactedEffect c e ↔ ∃ a, a ∈ O.enacted c ∧ O.EffectOf a e := Iff.rfl

/-- Action `a` is statically valid when the policy extracted from its payload lies in `O.valid`. -/
@[expose] def ValidAct (O : Ontology) (a : O.Action) : Prop := O.extract (O.payload a) ∈ O.valid
/-- Unfolding characterization of `Ontology.ValidAct`. -/
theorem validAct_iff {O : Ontology} {a : O.Action} :
    O.ValidAct a ↔ O.extract (O.payload a) ∈ O.valid := Iff.rfl

/-- Action `a` is sourced in `c` when every message in `O.payload a` is stated in `c`. -/
@[expose] def Sourced (O : Ontology) (c : O.Config) (a : O.Action) : Prop :=
  ∀ m ∈ O.payload a, m ∈ O.stated c
/-- Unfolding characterization of `Ontology.Sourced`. -/
theorem sourced_iff {O : Ontology} {c : O.Config} {a : O.Action} :
    O.Sourced c a ↔ ∀ m ∈ O.payload a, m ∈ O.stated c := Iff.rfl

/-- Action `a` is weakly based in `c` when some message in its payload is agreed in `c`. -/
@[expose] def WeakBased (O : Ontology) (c : O.Config) (a : O.Action) : Prop :=
  ∃ m ∈ O.payload a, m ∈ O.agreed c
/-- Unfolding characterization of `Ontology.WeakBased`. -/
theorem weakBased_iff {O : Ontology} {c : O.Config} {a : O.Action} :
    O.WeakBased c a ↔ ∃ m ∈ O.payload a, m ∈ O.agreed c := Iff.rfl

/-- Action `a` is based in `c` when `O.basis a` lies in `O.payload a` and is agreed in `c`. -/
@[expose] def Based (O : Ontology) (c : O.Config) (a : O.Action) : Prop :=
  O.basis a ∈ O.payload a ∧ O.basis a ∈ O.agreed c
/-- Unfolding characterization of `Ontology.Based`. -/
theorem based_iff {O : Ontology} {c : O.Config} {a : O.Action} :
    O.Based c a ↔ O.basis a ∈ O.payload a ∧ O.basis a ∈ O.agreed c := Iff.rfl

/-- Action `a` is permitted in `c` when it is valid, sourced in `c`, and based in `c`. -/
@[expose] def Permitted (O : Ontology) (c : O.Config) (a : O.Action) : Prop :=
  O.ValidAct a ∧ O.Sourced c a ∧ O.Based c a
/-- Unfolding characterization of `Ontology.Permitted`. -/
theorem permitted_iff {O : Ontology} {c : O.Config} {a : O.Action} :
    O.Permitted c a ↔ O.ValidAct a ∧ O.Sourced c a ∧ O.Based c a := Iff.rfl

/-- Action `a` is prohibited in configuration `c` when it is not permitted in `c`. -/
@[expose] def Prohibited (O : Ontology) (c : O.Config) (a : O.Action) : Prop := ¬ O.Permitted c a
/-- Unfolding characterization of `Ontology.Prohibited`. -/
theorem prohibited_iff {O : Ontology} {c : O.Config} {a : O.Action} :
    O.Prohibited c a ↔ ¬ O.Permitted c a := Iff.rfl

/-- Computable operator type enumerating, for every action `a`, a finite list of its effects. -/
@[expose] def EnumEffectsOf (O : Ontology) : Type _ :=
  ∀ a : O.Action, { l : List O.Effect // ∀ e, e ∈ l ↔ O.EffectOf a e }
/-- Membership in the list produced by an `EnumEffectsOf` operator coincides with `EffectOf`. -/
@[simp] theorem EnumEffectsOf.mem_iff {O : Ontology} (enum : O.EnumEffectsOf) (a : O.Action)
    (e : O.Effect) : e ∈ (enum a).1 ↔ O.EffectOf a e := (enum a).2 e

/-- Computable operator type deciding permission for every action enacted in a configuration. -/
@[expose] def DecPermitted (O : Ontology) : Type _ :=
  ∀ (c : O.Config) (a : O.Action), a ∈ O.enacted c → Decision (O.Permitted c a)

/-- Configuration `c` and action `a` justify effect `e` when `e` is an effect of `a` and `a` is
permitted in `c`. -/
@[expose] def Justifies (O : Ontology) (c : O.Config) (a : O.Action) (e : O.Effect) : Prop :=
  O.EffectOf a e ∧ O.Permitted c a
/-- Unfolding characterization of `Ontology.Justifies`. -/
theorem justifies_iff {O : Ontology} {c : O.Config} {a : O.Action} {e : O.Effect} :
    O.Justifies c a e ↔ O.EffectOf a e ∧ O.Permitted c a := Iff.rfl

end Ontology

/-! ### Slick Policy Language Syntax, Safety, Validity, and Authorship Reflection -/

/-- Finitely branching rose tree with leaves in `α` and ordered child lists at internal nodes. -/
inductive RoseTree.{u} (α : Type u) : Type u
  /-- Leaf carrying a single value of type `α`. -/
  | leaf : α → RoseTree α
  /-- Internal node carrying an ordered list of child rose trees. -/
  | node : List (RoseTree α) → RoseTree α

/-- Computable equality decision instance for rose trees over a type with decidable equality. -/
instance instDecidableEqRoseTree.{u} {α : Type u} [DecidableEq α] :
    DecidableEq (RoseTree α) :=
  decTree
where
  /-- Structural equality decision helper on rose trees. -/
  decTree : (t₁ t₂ : RoseTree α) → Decidable (t₁ = t₂)
    | .leaf x, .leaf y =>
      if h : x = y then .isTrue (congrArg RoseTree.leaf h)
      else .isFalse fun hEq ↦ h (RoseTree.leaf.inj hEq)
    | .leaf _, .node _ => .isFalse nofun
    | .node _, .leaf _ => .isFalse nofun
    | .node l₁, .node l₂ =>
      match decList l₁ l₂ with
      | .isTrue h => .isTrue (congrArg RoseTree.node h)
      | .isFalse h => .isFalse fun hEq ↦ h (RoseTree.node.inj hEq)
  /-- Structural equality decision helper across lists of rose trees. -/
  decList : (l₁ l₂ : List (RoseTree α)) → Decidable (l₁ = l₂)
    | [], [] => .isTrue rfl
    | [], _ :: _ => .isFalse nofun
    | _ :: _, [] => .isFalse nofun
    | t₁ :: ts₁, t₂ :: ts₂ =>
      match decTree t₁ t₂, decList ts₁ ts₂ with
      | .isTrue h₁, .isTrue h₂ => .isTrue (by subst h₁ h₂; rfl)
      | .isFalse h₁, _ => .isFalse fun hEq ↦ h₁ (List.cons.inj hEq).1
      | _, .isFalse h₂ => .isFalse fun hEq ↦ h₂ (List.cons.inj hEq).2

/-- Maps a function over every leaf of a rose tree while preserving its branching structure. -/
@[expose] def RoseTree.map.{u, v} {α : Type u} {β : Type v} (f : α → β) :
    RoseTree α → RoseTree β
  | .leaf x => .leaf (f x)
  | .node l => .node (mapList f l)
where
  /-- Structural helper mapping `RoseTree.map f` across a list of child rose trees. -/
  mapList (f : α → β) : List (RoseTree α) → List (RoseTree β)
    | [] => []
    | t :: ts => RoseTree.map f t :: mapList f ts

private theorem RoseTree.mapList_eq_map.{u, v} {α : Type u} {β : Type v} (f : α → β) :
    ∀ l : List (RoseTree α), RoseTree.map.mapList f l = l.map (RoseTree.map f)
  | [] => rfl
  | _ :: ts => congrArg (_ :: ·) (RoseTree.mapList_eq_map f ts)

/-- Mapping a function over a rose-tree leaf applies the function to its value. -/
@[simp] theorem RoseTree.map_leaf.{u, v} {α : Type u} {β : Type v} (f : α → β) (x : α) :
    RoseTree.map f (.leaf x) = .leaf (f x) := rfl

/-- Mapping a function over an internal rose-tree node maps recursively over its child list. -/
@[simp] theorem RoseTree.map_node.{u, v} {α : Type u} {β : Type v} (f : α → β)
    (l : List (RoseTree α)) : RoseTree.map f (.node l) = .node (l.map (RoseTree.map f)) :=
  congrArg RoseTree.node (RoseTree.mapList_eq_map f l)

/-- Ground Slick fact: a rose tree of string literals. -/
abbrev Fact : Type := RoseTree String

/-- Slick atom leaf constant: either a pattern variable or a concrete string literal. -/
inductive Constant : Type
  /-- Pattern variable identified by its string name. -/
  | var : String → Constant
  /-- Concrete string literal. -/
  | lit : String → Constant
  deriving Repr

/-- Computable equality decision instance for `Constant`. -/
instance instDecidableEqConstant : DecidableEq Constant
  | .var x, .var y =>
    if h : x = y then .isTrue (h ▸ rfl) else .isFalse fun e ↦ h (Constant.var.inj e)
  | .var _, .lit _ => .isFalse nofun
  | .lit _, .var _ => .isFalse nofun
  | .lit x, .lit y =>
    if h : x = y then .isTrue (h ▸ rfl) else .isFalse fun e ↦ h (Constant.lit.inj e)

/-- Slick syntactic atom: a rose tree whose leaves are variables or string literals. -/
abbrev Atom : Type := RoseTree Constant

/-- Embeds a ground Slick fact as a variable-free atom by wrapping leaves in `Constant.lit`. -/
@[expose] def Fact.toAtom (f : Fact) : Atom := f.map Constant.lit

/-- Embedding a leaf fact yields a literal leaf atom. -/
@[simp] theorem Fact.toAtom_leaf (s : String) : Fact.toAtom (.leaf s) = .leaf (.lit s) := rfl

/-- Embedding an internal node fact embeds each child fact in its list. -/
@[simp] theorem Fact.toAtom_node (l : List Fact) :
    Fact.toAtom (.node l) = .node (l.map Fact.toAtom) := by
  change (RoseTree.node l).map Constant.lit = .node (l.map Fact.toAtom)
  rw [RoseTree.map_node]; rfl

/-- Polarity sign of a condition in the body of a Slick rule. -/
inductive Sign : Type
  /-- Positive polarity requiring the condition to hold. -/
  | pos : Sign
  /-- Negative polarity requiring the condition not to hold. -/
  | neg : Sign
  deriving Repr

/-- Computable equality decision instance for `Sign`. -/
instance instDecidableEqSign : DecidableEq Sign
  | .pos, .pos => .isTrue rfl
  | .pos, .neg => .isFalse nofun
  | .neg, .pos => .isFalse nofun
  | .neg, .neg => .isTrue rfl

/-- Body condition of an unrestricted Slick rule schema. -/
inductive Cond : Type
  /-- Truth-check condition on an atom. -/
  | trueAtom : Atom → Cond
  /-- Pairwise equality condition across a list of atoms. -/
  | same : List Atom → Cond
  /-- Pairwise distinctness condition across a list of atoms. -/
  | diff : List Atom → Cond

/-- Computable equality decision instance for `Cond`. -/
instance instDecidableEqCond : DecidableEq Cond
  | .trueAtom a, .trueAtom b =>
    if h : a = b then .isTrue (h ▸ rfl) else .isFalse fun e ↦ h (Cond.trueAtom.inj e)
  | .same l₁, .same l₂ =>
    if h : l₁ = l₂ then .isTrue (h ▸ rfl) else .isFalse fun e ↦ h (Cond.same.inj e)
  | .diff l₁, .diff l₂ =>
    if h : l₁ = l₂ then .isTrue (h ▸ rfl) else .isFalse fun e ↦ h (Cond.diff.inj e)
  | .trueAtom _, .same _ | .trueAtom _, .diff _ | .same _, .trueAtom _ | .same _, .diff _
  | .diff _, .trueAtom _ | .diff _, .same _ => .isFalse nofun

/-- Unrestricted Slick rule schema consisting of a head atom and signed body conditions. -/
@[ext]
structure Rule : Type where
  /-- Consequent atom derived when the rule fires. -/
  head : Atom
  /-- Signed antecedent conditions guarding rule application. -/
  body : List (Sign × Cond)

/-- Computable equality decision instance for `Rule`. -/
instance instDecidableEqRule : DecidableEq Rule
  | ⟨h₁, b₁⟩, ⟨h₂, b₂⟩ =>
    if hh : h₁ = h₂ then
      if hb : b₁ = b₂ then .isTrue (by subst hh hb; rfl)
      else .isFalse fun e ↦ hb (congrArg Rule.body e)
    else .isFalse fun e ↦ hh (congrArg Rule.head e)

/-- Inductive relation asserting that variable name `v` occurs inside Slick atom `a`. -/
inductive HasVar (v : String) : Atom → Prop
  /-- Variable `v` occurs in the variable leaf `.leaf (.var v)`. -/
  | var : HasVar v (.leaf (.var v))
  /-- Variable `v` occurs in `.node l` whenever it occurs in some member `a ∈ l`. -/
  | node {l : List Atom} {a : Atom} : a ∈ l → HasVar v a → HasVar v (.node l)

/-- Enumerates all variable names occurring in a Slick atom in left-to-right order. -/
@[expose] def Atom.vars : Atom → List String
  | .leaf (.var v) => [v]
  | .leaf (.lit _) => []
  | .node l => varsList l
where
  /-- Structural helper concatenating variable lists across a list of child atoms. -/
  varsList : List Atom → List String
    | [] => []
    | a :: as => Atom.vars a ++ varsList as

private theorem Atom.varsList_eq_flatMap :
    ∀ l : List Atom, Atom.vars.varsList l = l.flatMap Atom.vars
  | [] => rfl
  | a :: as => congrArg (Atom.vars a ++ ·) (Atom.varsList_eq_flatMap as)

/-- Variables of a variable leaf consist of that single variable name. -/
@[simp] theorem Atom.vars_var (v : String) : Atom.vars (.leaf (.var v)) = [v] := rfl

/-- A literal leaf contains no variables. -/
@[simp] theorem Atom.vars_lit (s : String) : Atom.vars (.leaf (.lit s)) = [] := rfl

/-- Variables of an internal node are the concatenation of variables of its children. -/
@[simp] theorem Atom.vars_node (l : List Atom) : Atom.vars (.node l) = l.flatMap Atom.vars :=
  Atom.varsList_eq_flatMap l

/-- No variable occurs in a literal leaf atom. -/
@[simp] theorem not_hasVar_lit (v s : String) : ¬ HasVar v (.leaf (.lit s)) := nofun

/-- Variable `v` occurs in `.leaf (.var w)` if and only if `v = w`. -/
@[simp] theorem hasVar_var_iff (v w : String) : HasVar v (.leaf (.var w)) ↔ v = w :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ HasVar.var⟩

/-- Variable `v` occurs in `.node l` if and only if it occurs in at least one child `a ∈ l`. -/
@[simp] theorem hasVar_node_iff (v : String) (l : List Atom) :
    HasVar v (.node l) ↔ ∃ a ∈ l, HasVar v a :=
  ⟨fun h ↦ by cases h with | node hm hv => exact ⟨_, hm, hv⟩,
   fun ⟨_, hm, hv⟩ ↦ HasVar.node hm hv⟩

private theorem mem_varsList_iff_exists (v : String) :
    ∀ l : List Atom, v ∈ Atom.vars.varsList l ↔ ∃ a ∈ l, v ∈ Atom.vars a
  | [] => by simp [Atom.vars.varsList]
  | a :: as => by
    simp only [Atom.vars.varsList, List.mem_append, List.mem_cons, mem_varsList_iff_exists v as]
    exact ⟨fun | .inl hv => ⟨a, .inl rfl, hv⟩ | .inr ⟨b, hb, hv⟩ => ⟨b, .inr hb, hv⟩,
      fun | ⟨_, .inl rfl, hv⟩ => .inl hv | ⟨b, .inr hb, hv⟩ => .inr ⟨b, hb, hv⟩⟩

/-- Membership in `Atom.vars a` is equivalent to the inductive predicate `HasVar v a`. -/
@[simp] theorem mem_vars_iff_hasVar (v : String) : ∀ a : Atom, v ∈ Atom.vars a ↔ HasVar v a
  | .leaf (.var _) => by simp
  | .leaf (.lit _) => by simp
  | .node l => by
    change v ∈ Atom.vars.varsList l ↔ HasVar v (.node l)
    rw [mem_varsList_iff_exists, hasVar_node_iff]
    exact ⟨fun ⟨a, ha, hv⟩ ↦ ⟨a, ha, (mem_vars_iff_hasVar v a).mp hv⟩,
      fun ⟨a, ha, hv⟩ ↦ ⟨a, ha, (mem_vars_iff_hasVar v a).mpr hv⟩⟩
termination_by a => sizeOf a
decreasing_by
  all_goals
    have _ := List.sizeOf_lt_of_mem ha
    decreasing_trivial

private theorem not_hasVar_map_lit (v : String) : ∀ f : Fact, ¬ HasVar v (f.map Constant.lit)
  | .leaf s => not_hasVar_lit v s
  | .node l => by
    rw [RoseTree.map_node, hasVar_node_iff]
    rintro ⟨_, ha, hv⟩
    rcases List.mem_map.mp ha with ⟨f', hf', rfl⟩
    exact not_hasVar_map_lit v f' hv
termination_by f => sizeOf f
decreasing_by
  have _ := List.sizeOf_lt_of_mem hf'
  decreasing_trivial

/-- Ground facts embedded as atoms via `Fact.toAtom` contain no variables. -/
@[simp] theorem not_hasVar_toAtom (v : String) (f : Fact) : ¬ HasVar v (Fact.toAtom f) :=
  not_hasVar_map_lit v f

/-- Computably decides whether variable `v` occurs in atom `a` via membership in `Atom.vars a`. -/
instance instDecidableHasVar (v : String) (a : Atom) : Decidable (HasVar v a) :=
  decidable_of_iff (v ∈ Atom.vars a) (mem_vars_iff_hasVar v a)

/-- A Slick rule is safe when every variable occurring in its head also occurs in a positive
truth-check condition in its body. -/
@[expose] def Rule.Safe (r : Rule) : Prop :=
  ∀ v, HasVar v r.head → ∃ a, (Sign.pos, Cond.trueAtom a) ∈ r.body ∧ HasVar v a
/-- Unfolding characterization of `Rule.Safe`. -/
theorem Rule.safe_iff {r : Rule} :
    r.Safe ↔ ∀ v, HasVar v r.head → ∃ a, (Sign.pos, Cond.trueAtom a) ∈ r.body ∧ HasVar v a :=
  Iff.rfl

/-- Boolean test checking whether a signed condition is a positive truth-check containing `v`. -/
@[expose] def Cond.hasPosVar (v : String) : Sign × Cond → Bool
  | (.pos, .trueAtom a) => decide (HasVar v a)
  | _ => false

/-- Equivalence between `Rule.Safe` and the computable Boolean check over `r.head.vars` and
`r.body`. -/
theorem Rule.all_hasPosVar_eq_true_iff (r : Rule) :
    (r.head.vars.all fun v ↦ r.body.any (Cond.hasPosVar v)) = true ↔ r.Safe := by
  simp only [List.all_eq_true, List.any_eq_true, mem_vars_iff_hasVar, Rule.safe_iff]
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · rcases h v hv with ⟨⟨s, c⟩, hp, hvp⟩
    match s, c with
    | .pos, .trueAtom a => exact ⟨a, hp, of_decide_eq_true hvp⟩
    | .pos, .same _ => nomatch hvp
    | .pos, .diff _ => nomatch hvp
    | .neg, _ => nomatch hvp
  · rcases h v hv with ⟨a, ha, hva⟩
    exact ⟨(.pos, .trueAtom a), ha, by simpa [Cond.hasPosVar] using hva⟩

/-- Constructive decision procedure determining whether an unrestricted Slick rule `r` is safe. -/
@[expose, instance_reducible]
def decSafe (r : Rule) : Decision r.Safe :=
  decidable_of_iff ((r.head.vars.all fun v ↦ r.body.any (Cond.hasPosVar v)) = true)
    (Rule.all_hasPosVar_eq_true_iff r)
/-- Typeclass instance equipping `Rule.Safe` with constructive decidability via `decSafe`. -/
instance instDecidableRuleSafe (r : Rule) : Decidable r.Safe := decSafe r

/-- Subtype of Slick rules certified as safe via `@decide r.Safe (decSafe r) = true`. -/
@[expose] def SafeRule : Type := { r : Rule // @decide r.Safe (decSafe r) = true }
/-- Computable equality decision instance for safe Slick rules. -/
instance instDecidableEqSafeRule : DecidableEq SafeRule := fun r₁ r₂ ↦
  if h : r₁.1 = r₂.1 then .isTrue (Subtype.ext h)
  else .isFalse fun hEq ↦ h (congrArg Subtype.val hEq)
/-- Packages a Slick rule `r` together with a proof `hr : r.Safe` into a `SafeRule`. -/
@[expose] def SafeRule.ofSafe (r : Rule) (hr : r.Safe) : SafeRule :=
  ⟨r, @decide_eq_true r.Safe (decSafe r) hr⟩
/-- Underlying rule of `SafeRule.ofSafe r hr` is `r`. -/
@[simp] theorem SafeRule.ofSafe_val (r : Rule) (hr : r.Safe) : (SafeRule.ofSafe r hr).1 = r := rfl
/-- Extracts the `Rule.Safe` proof certified by a `SafeRule`. -/
theorem SafeRule.safe (sr : SafeRule) : sr.1.Safe :=
  @of_decide_eq_true sr.1.Safe (decSafe sr.1) sr.2
/-- Two safe rules are equal whenever their underlying unrestricted rules are equal. -/
@[ext] theorem SafeRule.ext {r₁ r₂ : SafeRule} (h : r₁.1 = r₂.1) : r₁ = r₂ := Subtype.ext h

/-- A Slick policy is a finite list of safe rules. -/
abbrev Policy : Type := List SafeRule

/-- Distinguished Slick fact `"error"` whose derivation marks a policy as invalid. -/
@[expose] def errorFact : Fact := .leaf "error"
/-- Explicit leaf representation of `errorFact`. -/
theorem errorFact_eq : errorFact = .leaf "error" := rfl

/-- Fact `f` is true in policy `p` under evaluator `eval` when `f` appears in `eval p`. -/
@[expose] def slickTruth (eval : Policy → List Fact) (p : Policy) (f : Fact) : Prop := f ∈ eval p
/-- Unfolding characterization of `slickTruth`. -/
theorem slickTruth_iff {eval : Policy → List Fact} {p : Policy} {f : Fact} :
    slickTruth eval p f ↔ f ∈ eval p := Iff.rfl
/-- Computable decidability instance for `slickTruth` under a finite truth-enumerating evaluator. -/
instance instDecidableSlickTruth (eval : Policy → List Fact) (p : Policy) (f : Fact) :
    Decidable (slickTruth eval p f) := decidable_of_iff (f ∈ eval p) slickTruth_iff.symm

/-- Policy `p` is valid under evaluator `eval` when `errorFact` is not true in `p`. -/
@[expose] def slickValid (eval : Policy → List Fact) (p : Policy) : Prop :=
  ¬ slickTruth eval p errorFact
/-- Unfolding characterization of `slickValid` in terms of `slickTruth`. -/
theorem slickValid_iff {eval : Policy → List Fact} {p : Policy} :
    slickValid eval p ↔ ¬ slickTruth eval p errorFact := Iff.rfl
/-- Characterization of `slickValid` directly as non-membership of `errorFact` in `eval p`. -/
theorem slickValid_iff_not_mem {eval : Policy → List Fact} {p : Policy} :
    slickValid eval p ↔ errorFact ∉ eval p := Iff.rfl
/-- Constructively decides whether Slick policy `p` is valid under evaluator `eval`. -/
@[expose, instance_reducible]
def decValid (eval : Policy → List Fact) (p : Policy) : Decision (slickValid eval p) :=
  decidable_of_iff (errorFact ∉ eval p) slickValid_iff_not_mem.symm
/-- Typeclass instance equipping `slickValid` with constructive decidability via `decValid`. -/
instance instDecidableSlickValid (eval : Policy → List Fact) (p : Policy) :
    Decidable (slickValid eval p) := decValid eval p

/-- Agents in the Slick-instantiated framework are identified by ground Slick facts. -/
abbrev Agent : Type := Fact

/-- Transforms rule `r` to reflect authorship by `a`, wrapping `r.head` in `a "says" r.head`. -/
@[expose] def reflectAuthor (r : Rule) (a : Agent) : Rule :=
  ⟨.node [Fact.toAtom a, .leaf (.lit "says"), r.head], r.body⟩
/-- Head of an author-reflected rule `reflectAuthor r a`. -/
@[simp] theorem reflectAuthor_head (r : Rule) (a : Agent) :
    (reflectAuthor r a).head = .node [Fact.toAtom a, .leaf (.lit "says"), r.head] := rfl
/-- Body of an author-reflected rule `reflectAuthor r a`. -/
@[simp] theorem reflectAuthor_body (r : Rule) (a : Agent) : (reflectAuthor r a).body = r.body := rfl
/-- Explicit rule constructor equation for `reflectAuthor`. -/
theorem reflectAuthor_eq (r : Rule) (a : Agent) :
    reflectAuthor r a = ⟨.node [Fact.toAtom a, .leaf (.lit "says"), r.head], r.body⟩ := rfl

/-- Authorship reflection preserves Slick rule safety because neither `Fact.toAtom a` nor `"says"`
introduces variables. -/
theorem reflectAuthor_safe (r : Rule) (a : Agent) (hr : r.Safe) : (reflectAuthor r a).Safe := by
  rw [Rule.safe_iff] at hr ⊢
  intro v hv
  rw [reflectAuthor_head, hasVar_node_iff] at hv
  rcases hv with ⟨t, ht, hvt⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact absurd hvt (not_hasVar_toAtom v a)
  · exact absurd hvt (not_hasVar_lit v "says")
  · rw [reflectAuthor_body]; exact hr v hvt

/-- Lifts authorship reflection `reflectAuthor` from unrestricted rules to `SafeRule`. -/
@[expose] def reflectAuthorSafe (sr : SafeRule) (a : Agent) : SafeRule :=
  SafeRule.ofSafe (reflectAuthor sr.1 a) (reflectAuthor_safe sr.1 a sr.safe)
/-- Underlying rule of `reflectAuthorSafe sr a` is `reflectAuthor sr.1 a`. -/
@[simp] theorem reflectAuthorSafe_val (sr : SafeRule) (a : Agent) :
    (reflectAuthorSafe sr a).1 = reflectAuthor sr.1 a := rfl

/-! ### Generic Data-Exchange Runtime Carriers and Transition System -/

/-- Static data-plane effect relation identifying read and write access facts for an agent. -/
inductive Affects : Agent → Fact → Prop
  /-- Agent `a` affects the read-access fact `a "reads" f`. -/
  | reads (a f : Fact) : Affects a (.node [a, .leaf "reads", f])
  /-- Agent `a` affects the write-access fact `a "writes" f`. -/
  | writes (a f : Fact) : Affects a (.node [a, .leaf "writes", f])

/-- Characterization of `Affects a q` as either a read-access or write-access fact for `a`. -/
theorem affects_iff (a q : Fact) :
    Affects a q ↔
      (∃ f, q = .node [a, .leaf "reads", f]) ∨ (∃ f, q = .node [a, .leaf "writes", f]) := by
  refine ⟨?_, ?_⟩
  · rintro (_ | _); exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩]
  · rintro (⟨f, rfl⟩ | ⟨f, rfl⟩); exacts [Affects.reads a f, Affects.writes a f]

/-- Static control-plane message pairing an authoring agent with a Slick policy. -/
@[ext]
structure Message : Type where
  /-- Agent who authored the message. -/
  author : Agent
  /-- Slick policy carried by the message. -/
  contents : Policy

/-- Computable equality decision instance for `Message`. -/
instance instDecidableEqMessage : DecidableEq Message
  | ⟨a₁, c₁⟩, ⟨a₂, c₂⟩ =>
    if ha : a₁ = a₂ then
      if hc : c₁ = c₂ then .isTrue (by subst ha hc; rfl)
      else .isFalse fun e ↦ hc (congrArg Message.contents e)
    else .isFalse fun e ↦ ha (congrArg Message.author e)

/-- Extracts the authorship-reflective policy from a single message. -/
@[expose] def extractOne (m : Message) : Policy :=
  m.contents.flatMap fun r ↦ [r, reflectAuthorSafe r m.author]
/-- Unfolding equation for `extractOne`. -/
theorem extractOne_eq (m : Message) :
    extractOne m = m.contents.flatMap fun r ↦ [r, reflectAuthorSafe r m.author] := rfl
/-- Evaluation of `extractOne` on an explicit message record. -/
@[simp] theorem extractOne_mk (a : Agent) (c : Policy) :
    extractOne ⟨a, c⟩ = c.flatMap fun r ↦ [r, reflectAuthorSafe r a] := rfl
/-- Membership characterization for `extractOne m`. -/
@[simp] theorem mem_extractOne_iff {m : Message} {sr : SafeRule} :
    sr ∈ extractOne m ↔ sr ∈ m.contents ∨ ∃ r ∈ m.contents, sr = reflectAuthorSafe r m.author := by
  simp only [extractOne, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨fun ⟨r, hr, h⟩ ↦ h.elim (fun e ↦ .inl (e ▸ hr)) (fun e ↦ .inr ⟨r, hr, e⟩),
    fun | .inl hm => ⟨sr, hm, .inl rfl⟩ | .inr ⟨r, hr, e⟩ => ⟨r, hr, .inr e⟩⟩

/-- Extracts the combined authorship-reflective policy from a list of messages. -/
@[expose] def extract (l : List Message) : Policy := l.flatMap extractOne
/-- Unfolding equation for `extract`. -/
theorem extract_eq (l : List Message) : extract l = l.flatMap extractOne := rfl
/-- Extracting from the empty message list yields the empty policy. -/
@[simp] theorem extract_nil : extract [] = [] := rfl
/-- Extracting from `m :: ms` prepends `extractOne m` to `extract ms`. -/
@[simp] theorem extract_cons (m : Message) (ms : List Message) :
    extract (m :: ms) = extractOne m ++ extract ms := by
  change (m :: ms).flatMap extractOne = extractOne m ++ ms.flatMap extractOne
  exact List.flatMap_cons
/-- Policy extraction distributes over message-list concatenation. -/
@[simp] theorem extract_append (l₁ l₂ : List Message) :
    extract (l₁ ++ l₂) = extract l₁ ++ extract l₂ := List.flatMap_append
/-- Safe rule `sr` belongs to `extract l` iff it belongs to `extractOne m` for some `m ∈ l`. -/
@[simp] theorem mem_extract_iff {l : List Message} {sr : SafeRule} :
    sr ∈ extract l ↔ ∃ m ∈ l, sr ∈ extractOne m := List.mem_flatMap

/-- Ground fact asserting that agent `a` is the actor of an action. -/
@[expose] def reflectActor (a : Agent) : Fact := .node [.leaf "actor", a]
/-- Explicit rose-tree equation for `reflectActor`. -/
theorem reflectActor_eq (a : Agent) : reflectActor a = .node [.leaf "actor", a] := rfl
/-- Every unconditional ground fact rule `⟨Fact.toAtom f, []⟩` is vacuously safe. -/
theorem factRule_safe (f : Fact) : (Rule.mk (Fact.toAtom f) []).Safe :=
  fun v hv ↦ absurd hv (not_hasVar_toAtom v f)
/-- Packages a ground Slick fact `f` as an unconditional safe rule with empty body. -/
@[expose] def factRule (f : Fact) : SafeRule :=
  SafeRule.ofSafe ⟨Fact.toAtom f, []⟩ (factRule_safe f)
/-- Underlying unrestricted rule of `factRule f`. -/
@[simp] theorem factRule_val (f : Fact) : (factRule f).1 = ⟨Fact.toAtom f, []⟩ := rfl

/-- Synthetic self-authored message asserting that agent `a` is the actor of an action. -/
@[expose] def actorMessage (a : Agent) : Message := ⟨a, [factRule (reflectActor a)]⟩
/-- Author of `actorMessage a` is `a`. -/
@[simp] theorem actorMessage_author (a : Agent) : (actorMessage a).author = a := rfl
/-- Contents of `actorMessage a` consist of the single ground rule `factRule (reflectActor a)`. -/
@[simp] theorem actorMessage_contents (a : Agent) :
    (actorMessage a).contents = [factRule (reflectActor a)] := rfl
/-- Explicit message record equation for `actorMessage`. -/
theorem actorMessage_eq (a : Agent) : actorMessage a = ⟨a, [factRule (reflectActor a)]⟩ := rfl

/-- Static control-plane action comprising an actor, a basis message, and extra messages. -/
@[ext]
structure Action : Type where
  /-- Agent performing the action. -/
  actor : Agent
  /-- Designated agreement message serving as the action's basis. -/
  basis : Message
  /-- Additional supporting messages supplied by the actor. -/
  extra : List Message

/-- Computable equality decision instance for `Action`. -/
instance instDecidableEqAction : DecidableEq Action
  | ⟨a₁, b₁, e₁⟩, ⟨a₂, b₂, e₂⟩ =>
    if ha : a₁ = a₂ then
      if hb : b₁ = b₂ then
        if he : e₁ = e₂ then .isTrue (by subst ha hb he; rfl)
        else .isFalse fun e ↦ he (congrArg Action.extra e)
      else .isFalse fun e ↦ hb (congrArg Action.basis e)
    else .isFalse fun e ↦ ha (congrArg Action.actor e)

/-- Complete message payload of an action: `[a.basis, actorMessage a.actor] ++ a.extra`. -/
@[expose] def Action.payload (a : Action) : List Message :=
  [a.basis, actorMessage a.actor] ++ a.extra
/-- Explicit list-cons equation for `Action.payload`. -/
theorem Action.payload_eq (a : Action) :
    a.payload = a.basis :: actorMessage a.actor :: a.extra := rfl
/-- Membership characterization for `a.payload`. -/
@[simp] theorem Action.mem_payload_iff {a : Action} {m : Message} :
    m ∈ a.payload ↔ m = a.basis ∨ m = actorMessage a.actor ∨ m ∈ a.extra := by
  simp [Action.payload]

/-- Dynamic runtime configuration recording enacted actions, stated messages, and agreements. -/
@[ext]
structure Config : Type where
  /-- Underlying set of actions recorded as enacted. -/
  enactedSet : Set Action
  /-- Underlying set of messages directly recorded as stated. -/
  statedSet : Set Message
  /-- Synchronized finite list of currently agreed messages. -/
  agreedList : List Message

/-- Action `a` is enacted in configuration `c` when it belongs to `c.enactedSet`. -/
@[expose] def Config.Enacted (c : Config) (a : Action) : Prop := a ∈ c.enactedSet
/-- Unfolding characterization of `Config.Enacted`. -/
@[simp] theorem Config.enacted_iff {c : Config} {a : Action} :
    c.Enacted a ↔ a ∈ c.enactedSet := Iff.rfl
/-- Message `m` is stated in `c` when in `c.statedSet` or in some enacted action's payload. -/
@[expose] def Config.Stated (c : Config) (m : Message) : Prop :=
  m ∈ c.statedSet ∨ ∃ a, c.Enacted a ∧ m ∈ a.payload
/-- Unfolding characterization of `Config.Stated`. -/
theorem Config.stated_iff {c : Config} {m : Message} :
    c.Stated m ↔ m ∈ c.statedSet ∨ ∃ a, c.Enacted a ∧ m ∈ a.payload := Iff.rfl
/-- Message `m` is agreed in configuration `c` when it belongs to `c.agreedList`. -/
@[expose] def Config.Agreed (c : Config) (m : Message) : Prop := m ∈ c.agreedList
/-- Unfolding characterization of `Config.Agreed`. -/
theorem Config.agreed_iff {c : Config} {m : Message} : c.Agreed m ↔ m ∈ c.agreedList := Iff.rfl

/-- Instantiation of `Ontology` with Slick policies (under `eval`) and runtime configurations. -/
@[expose] def runtimeOntology (eval : Policy → List Fact) : Ontology where
  Policy := Policy
  Fact := Fact
  truth p := {f | slickTruth eval p f}
  valid := {p | slickValid eval p}
  Agent := Agent
  Action := Action
  Message := Message
  author := Message.author
  actor := Action.actor
  basis := Action.basis
  payload := Action.payload
  affects α := {f | Affects α f}
  extract := extract
  Config := Config
  enacted c := {a | c.Enacted a}
  stated c := {m | c.Stated m}
  agreed c := {m | c.Agreed m}

/-- Membership in `(runtimeOntology eval).truth p` coincides with `slickTruth eval p`. -/
@[simp] theorem mem_runtimeOntology_truth_iff (eval : Policy → List Fact) (p : Policy) (f : Fact) :
    f ∈ (runtimeOntology eval).truth p ↔ slickTruth eval p f := Iff.rfl
/-- Membership in `(runtimeOntology eval).valid` coincides with `slickValid eval`. -/
@[simp] theorem mem_runtimeOntology_valid_iff (eval : Policy → List Fact) (p : Policy) :
    p ∈ (runtimeOntology eval).valid ↔ slickValid eval p := Iff.rfl
/-- Membership in `(runtimeOntology eval).affects α` coincides with `Affects α`. -/
@[simp] theorem mem_runtimeOntology_affects_iff (eval : Policy → List Fact) (α : Agent) (f : Fact) :
    f ∈ (runtimeOntology eval).affects α ↔ Affects α f := Iff.rfl
/-- Membership in `(runtimeOntology eval).enacted c` simplifies to `c.enactedSet` membership. -/
@[simp] theorem mem_runtimeOntology_enacted_iff (eval : Policy → List Fact) (c : Config)
    (a : Action) : a ∈ (runtimeOntology eval).enacted c ↔ a ∈ c.enactedSet := by
  change a ∈ c.enactedSet ↔ a ∈ c.enactedSet
  exact Iff.rfl
/-- Membership in `(runtimeOntology eval).stated c` coincides with `c.Stated`. -/
@[simp] theorem mem_runtimeOntology_stated_iff (eval : Policy → List Fact) (c : Config)
    (m : Message) : m ∈ (runtimeOntology eval).stated c ↔ c.Stated m := by
  change c.Stated m ↔ c.Stated m
  exact Iff.rfl
/-- Membership in `(runtimeOntology eval).agreed c` coincides with `c.Agreed`. -/
@[simp] theorem mem_runtimeOntology_agreed_iff (eval : Policy → List Fact) (c : Config)
    (m : Message) : m ∈ (runtimeOntology eval).agreed c ↔ c.Agreed m := by
  change c.Agreed m ↔ c.Agreed m
  exact Iff.rfl
/-- The `author` projection of `runtimeOntology eval` is `Message.author`. -/
@[simp] theorem runtimeOntology_author (eval : Policy → List Fact) :
    (runtimeOntology eval).author = Message.author := rfl
/-- The `actor` projection of `runtimeOntology eval` is `Action.actor`. -/
@[simp] theorem runtimeOntology_actor (eval : Policy → List Fact) :
    (runtimeOntology eval).actor = Action.actor := rfl
/-- The `basis` projection of `runtimeOntology eval` is `Action.basis`. -/
@[simp] theorem runtimeOntology_basis (eval : Policy → List Fact) :
    (runtimeOntology eval).basis = Action.basis := rfl
/-- The `payload` projection of `runtimeOntology eval` is `Action.payload`. -/
@[simp] theorem runtimeOntology_payload (eval : Policy → List Fact) :
    (runtimeOntology eval).payload = Action.payload := rfl
/-- The `extract` projection of `runtimeOntology eval` is `extract`. -/
@[simp] theorem runtimeOntology_extract (eval : Policy → List Fact) :
    (runtimeOntology eval).extract = extract := rfl

/-- Elementary control-plane configuration update label. -/
inductive Reconfiguration : Type
  /-- Record a newly stated message. -/
  | state : Message → Reconfiguration
  /-- Record a newly enacted action. -/
  | enact : Action → Reconfiguration
  /-- Replace the current list of agreed messages. -/
  | agree : List Message → Reconfiguration

/-- Computable equality decision instance for `Reconfiguration`. -/
instance instDecidableEqReconfiguration : DecidableEq Reconfiguration
  | .state m₁, .state m₂ =>
    if h : m₁ = m₂ then .isTrue (h ▸ rfl) else .isFalse fun e ↦ h (Reconfiguration.state.inj e)
  | .enact a₁, .enact a₂ =>
    if h : a₁ = a₂ then .isTrue (h ▸ rfl) else .isFalse fun e ↦ h (Reconfiguration.enact.inj e)
  | .agree l₁, .agree l₂ =>
    if h : l₁ = l₂ then .isTrue (h ▸ rfl) else .isFalse fun e ↦ h (Reconfiguration.agree.inj e)
  | .state _, .enact _ | .state _, .agree _ | .enact _, .state _ | .enact _, .agree _
  | .agree _, .state _ | .agree _, .enact _ => .isFalse nofun

/-- Applies an elementary reconfiguration label to a runtime configuration. -/
@[expose] def reconfigure (c : Config) : Reconfiguration → Config
  | .state m => ⟨c.enactedSet, insert m c.statedSet, c.agreedList⟩
  | .enact a => ⟨insert a c.enactedSet, c.statedSet, c.agreedList⟩
  | .agree A' => ⟨c.enactedSet, c.statedSet, A'⟩
/-- Reconfiguring by `.state m` inserts `m` into `c.statedSet`. -/
@[simp] theorem reconfigure_state (c : Config) (m : Message) :
    reconfigure c (.state m) = ⟨c.enactedSet, insert m c.statedSet, c.agreedList⟩ := rfl
/-- Reconfiguring by `.enact a` inserts `a` into `c.enactedSet`. -/
@[simp] theorem reconfigure_enact (c : Config) (a : Action) :
    reconfigure c (.enact a) = ⟨insert a c.enactedSet, c.statedSet, c.agreedList⟩ := rfl
/-- Reconfiguring by `.agree A'` replaces `c.agreedList` with `A'`. -/
@[simp] theorem reconfigure_agree (c : Config) (A' : List Message) :
    reconfigure c (.agree A') = ⟨c.enactedSet, c.statedSet, A'⟩ := rfl

/-- Per-agent local views mapping each agent to its stored list of stated messages. -/
abbrev Views : Type := Agent → List Message

/-- Complete runtime state combining shared configuration and per-agent local message views. -/
@[ext]
structure System : Type where
  /-- Shared control-plane configuration. -/
  config : Config
  /-- Per-agent local views of stated messages. -/
  views : Views

/-- Functionally updates agent `α`'s local message view to `ms`. -/
@[expose] def updateView (v : Views) (α : Agent) (ms : List Message) : Views :=
  fun β ↦ if β = α then ms else v β
/-- Pointwise evaluation equation for `updateView`. -/
theorem updateView_apply (v : Views) (α β : Agent) (ms : List Message) :
    updateView v α ms β = if β = α then ms else v β := rfl
/-- Evaluating `updateView v α ms` at `α` yields `ms`. -/
@[simp] theorem updateView_self (v : Views) (α : Agent) (ms : List Message) :
    updateView v α ms α = ms := by simp [updateView]
/-- Evaluating `updateView v α ms` at any agent `β ≠ α` preserves `v β`. -/
@[simp] theorem updateView_of_ne (v : Views) {α β : Agent} (ms : List Message) (h : β ≠ α) :
    updateView v α ms β = v β := by simp [updateView, h]

/-- Removes all occurrences of message `m` from message list `l`. -/
@[expose] def removeMsg (m : Message) (l : List Message) : List Message := l.filter (· != m)
/-- Unfolding equation for `removeMsg`. -/
theorem removeMsg_eq (m : Message) (l : List Message) : removeMsg m l = l.filter (· != m) := rfl
/-- Membership in `removeMsg m l` holds iff the message lies in `l` and differs from `m`. -/
@[simp] theorem mem_removeMsg_iff {l : List Message} {x m : Message} :
    x ∈ removeMsg m l ↔ x ∈ l ∧ x ≠ m := by simp [removeMsg]
/-- Message `m` never belongs to `removeMsg m l`. -/
theorem not_mem_removeMsg_self (m : Message) (l : List Message) : m ∉ removeMsg m l :=
  fun (hm : m ∈ removeMsg m l) ↦ (mem_removeMsg_iff.mp hm).2 rfl

/-- Single-step asynchronous runtime transition relation over `System`, matching Definition 5.16
(`payload(a) ⊆ v(α)` on `enact`). -/
inductive UpdateStep : System → System → Prop
  /-- Author `α = m.author` states fresh message `m ∉ v α`, updating `c` and `v α`. -/
  | state {c : Config} {v : Views} {m : Message} {α : Agent} :
      m ∉ v α → α = m.author →
      UpdateStep ⟨c, v⟩ ⟨reconfigure c (.state m), updateView v α (m :: v α)⟩
  /-- Enacts `a` once every `m ∈ a.payload` lies in `v α` for some agent `α`. -/
  | enact {c : Config} {v : Views} {a : Action} (α : Agent) :
      (∀ m ∈ a.payload, m ∈ v α) →
      UpdateStep ⟨c, v⟩ ⟨reconfigure c (.enact a), v⟩
  /-- Agents synchronously replace the configuration's agreement list with `M`. -/
  | agree {c : Config} {v : Views} (M : List Message) :
      UpdateStep ⟨c, v⟩ ⟨reconfigure c (.agree M), v⟩
  /-- Agent `αSender` gossips a message `m ∈ v αSender` into recipient `α`'s view. -/
  | gossip {c : Config} {v : Views} {m : Message} {αSender α : Agent} :
      m ∈ v αSender →
      UpdateStep ⟨c, v⟩ ⟨c, updateView v α (m :: v α)⟩
  /-- Agent `α` forgets a message `m ∈ v α` by filtering all occurrences of `m` from `v α`. -/
  | forget {c : Config} {v : Views} {m : Message} {α : Agent} :
      m ∈ v α →
      UpdateStep ⟨c, v⟩ ⟨c, updateView v α ((v α).filter (· != m))⟩

/-- Actor-pinned specialization of `UpdateStep.enact` matching the Section 5.5 prose, requiring
every `m ∈ a.payload` to lie in `a.actor`'s local view `v a.actor`. -/
theorem UpdateStep.enactActor {c : Config} {v : Views} {a : Action}
    (h : ∀ m ∈ a.payload, m ∈ v a.actor) :
    UpdateStep ⟨c, v⟩ ⟨reconfigure c (.enact a), v⟩ :=
  UpdateStep.enact a.actor h

/-- Reflexive-transitive closure of `UpdateStep`, modeling finite runtime execution traces. -/
inductive UpdateChain : System → System → Prop
  /-- Zero-step empty trace from any runtime state `s` to itself. -/
  | refl (s : System) : UpdateChain s s
  /-- Appends a single `UpdateStep` transition onto an existing `UpdateChain` trace. -/
  | step {s s' s'' : System} : UpdateChain s s' → UpdateStep s' s'' → UpdateChain s s''
/-- A single `UpdateStep` forms a one-step `UpdateChain`. -/
theorem UpdateChain.single {s s' : System} (h : UpdateStep s s') : UpdateChain s s' :=
  UpdateChain.step (UpdateChain.refl s) h
/-- Concatenation (transitivity) of `UpdateChain` execution traces. -/
theorem UpdateChain.trans {s₁ s₂ s₃ : System} (h₁₂ : UpdateChain s₁ s₂)
    (h₂₃ : UpdateChain s₂ s₃) : UpdateChain s₁ s₃ := by
  induction h₂₃ with
  | refl => exact h₁₂
  | step _ hStep ih => exact UpdateChain.step ih hStep

/-- Counterpart to `UpdateStep` whose `enact` constructor reverses the payload inclusion to
`∀ m ∈ v α, m ∈ a.payload` for an arbitrary agent `α`, retained for comparison with `UpdateStep`. -/
inductive LiteralUpdateStep : System → System → Prop
  /-- Author `α = m.author` states a fresh message `m ∉ v α`. -/
  | state {c : Config} {v : Views} {m : Message} {α : Agent} :
      m ∉ v α → α = m.author →
      LiteralUpdateStep ⟨c, v⟩ ⟨reconfigure c (.state m), updateView v α (m :: v α)⟩
  /-- Reversed-inclusion `enact` rule requiring `v α ⊆ a.payload` for some agent `α`. -/
  | enact {c : Config} {v : Views} {a : Action} (α : Agent) :
      (∀ m ∈ v α, m ∈ a.payload) →
      LiteralUpdateStep ⟨c, v⟩ ⟨reconfigure c (.enact a), v⟩
  /-- Replaces the configuration's agreement list with `M`. -/
  | agree {c : Config} {v : Views} (M : List Message) :
      LiteralUpdateStep ⟨c, v⟩ ⟨reconfigure c (.agree M), v⟩
  /-- Copies message `m` from `v αSender` into `v α`. -/
  | gossip {c : Config} {v : Views} {m : Message} {αSender α : Agent} :
      m ∈ v αSender →
      LiteralUpdateStep ⟨c, v⟩ ⟨c, updateView v α (m :: v α)⟩
  /-- Removes all occurrences of `m ∈ v α` from `v α`. -/
  | forget {c : Config} {v : Views} {m : Message} {α : Agent} :
      m ∈ v α →
      LiteralUpdateStep ⟨c, v⟩ ⟨c, updateView v α ((v α).filter (· != m))⟩

/-- Reflexive-transitive closure of `LiteralUpdateStep`. -/
inductive LiteralUpdateChain : System → System → Prop
  /-- Zero-step trace under `LiteralUpdateStep`. -/
  | refl (s : System) : LiteralUpdateChain s s
  /-- Appends a single `LiteralUpdateStep` onto an existing `LiteralUpdateChain` trace. -/
  | step {s s' s'' : System} :
      LiteralUpdateChain s s' → LiteralUpdateStep s' s'' → LiteralUpdateChain s s''
/-- A single `LiteralUpdateStep` forms a one-step `LiteralUpdateChain`. -/
theorem LiteralUpdateChain.single {s s' : System} (h : LiteralUpdateStep s s') :
    LiteralUpdateChain s s' := LiteralUpdateChain.step (LiteralUpdateChain.refl s) h
/-- Concatenation (transitivity) of `LiteralUpdateChain` traces. -/
theorem LiteralUpdateChain.trans {s₁ s₂ s₃ : System} (h₁₂ : LiteralUpdateChain s₁ s₂)
    (h₂₃ : LiteralUpdateChain s₂ s₃) : LiteralUpdateChain s₁ s₃ := by
  induction h₂₃ with
  | refl => exact h₁₂
  | step _ hStep ih => exact LiteralUpdateChain.step ih hStep

/-- State `s` has accurate views when every message in any view is stated in `s.config`. -/
@[expose] def Accurate (s : System) : Prop := ∀ α, ∀ m ∈ s.views α, s.config.Stated m
/-- Unfolding characterization of `Accurate`. -/
theorem accurate_iff {s : System} : Accurate s ↔ ∀ α, ∀ m ∈ s.views α, s.config.Stated m :=
  Iff.rfl

/-- Empty initial configuration with no enacted actions, no stated messages, and no agreements. -/
@[expose] def initialConfig : Config := ⟨∅, ∅, []⟩
/-- Enacted-action set of `initialConfig` is empty. -/
@[simp] theorem initialConfig_enactedSet : initialConfig.enactedSet = ∅ := rfl
/-- Directly stated message set of `initialConfig` is empty. -/
@[simp] theorem initialConfig_statedSet : initialConfig.statedSet = ∅ := rfl
/-- Agreement list of `initialConfig` is empty. -/
@[simp] theorem initialConfig_agreedList : initialConfig.agreedList = [] := rfl
/-- Explicit record equation for `initialConfig`. -/
theorem initialConfig_eq : initialConfig = ⟨∅, ∅, []⟩ := rfl
/-- No action is enacted in `initialConfig`. -/
theorem not_initialConfig_enacted (a : Action) : ¬ initialConfig.Enacted a :=
  fun (ha : a ∈ initialConfig.enactedSet) ↦ ha
/-- No message is stated in `initialConfig`. -/
@[simp] theorem not_initialConfig_stated (m : Message) : ¬ initialConfig.Stated m := by
  rw [Config.stated_iff]
  exact not_or.mpr ⟨Set.notMem_empty m, fun ⟨_, ha, _⟩ ↦ ha⟩
/-- No message is agreed in `initialConfig`. -/
@[simp] theorem not_initialConfig_agreed (m : Message) : ¬ initialConfig.Agreed m := by
  rw [Config.agreed_iff]
  exact List.not_mem_nil (a := m)

/-- Empty initial runtime state pairing `initialConfig` with empty message views for all agents. -/
@[expose] def initialSystem : System := ⟨initialConfig, fun _ ↦ []⟩
/-- Configuration component of `initialSystem` is `initialConfig`. -/
@[simp] theorem initialSystem_config : initialSystem.config = initialConfig := rfl
/-- Local message views of `initialSystem` are empty for every agent. -/
@[simp] theorem initialSystem_views : initialSystem.views = fun _ ↦ [] := rfl
/-- Explicit record equation for `initialSystem`. -/
theorem initialSystem_eq : initialSystem = ⟨initialConfig, fun _ ↦ []⟩ := rfl

end Papers.arxiv_2502_00138
