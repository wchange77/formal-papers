module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Di Stefano, "Symbolic ω-automata with
   obligations", arXiv:2512.02873, https://arxiv.org/abs/2512.02873. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2512_02873.Operations

import Mathlib.Tactic.Linarith

/-!
# The `HOApp` Format: Syntax, Subtyping, Typing Rules, Semantics, and Examples

This module formalizes Section 3 (`\label{sec:hoapp}`, `main.tex:758-1292`) and the VMT-LIB
Emerson-Lei-to-LTL reduction of Section 4 (`main.tex:1346-1353`) of Luca Di Stefano,
*Symbolic ω-automata with obligations* (`arXiv:2512.02873`).

## Main definitions

- `DataType`, `HOAppType`, `instPartialOrderHOAppType`, `typeMax`: the data types `bool`,
  `int`, `real`, the internal formula type `ltl_t`, the subtyping partial order
  (`int ≤ real`, `bool ≤ ltl_t`), and the partial join `max(τ₁, τ₂)` (`main.tex:963-973`).
- `HOAppExpr`, `HasType`, `HasTypeAssign`: extended expression/LTL grammar (Table 1) and
  typing judgement rules (Table 2, `main.tex:991-1051`).
- `evalVal`, `hoappTheory`: denotational semantics (Table 3, `main.tex:1070-1106`) and the
  multi-sorted `HOApp` theory instance.
- `evalLTL`, `ltlLanguage`, `emersonLeiToLTL`: LTL semantics over valuation ω-sequences and
  the VMT-LIB translation of Emerson-Lei acceptance conditions to LTL (`main.tex:1346-1353`).
- `arbiterAutomaton`: the 3-state arbiter game automaton from Section 3.5 / Figure 4
  (`main.tex:1156-1194`).

## Main results

- `hasType_sound`: type soundness of Table 2 with respect to Table 3's denotational semantics.
- `assign_subsumption_leak`: formal witness explaining why Table 2's assignment rule requires
  a non-subsumptive left-hand side (`type(lhs) = τ`) rather than subsumptive `lhs : τ`.
- `hoapp_guarantee_language` and `hoapp_assume_guarantee_language`: exact language semantics
  of `guarantee` and `assume` header items (`main.tex:1109-1134`).
- `emersonLei_satisfies_iff_evalLTL` and `emptiness_iff_vmt_model_check`: correctness of the
  VMT-LIB emptiness reduction (`main.tex:1346-1353`).
- `arbiterAutomaton_sink_unaccepting` and `arbiterAutomaton_nonempty`: behavioral and
  non-vacuity verification of the Section 3.5 arbiter example.
-/

public section

namespace Papers.arxiv_2512_02873

open Cslib Cslib.Automata Filter

/-! ### Types, Domains, and Subtyping (`main.tex:961-976`) -/

/-- The three variable data types of `HOApp` (`main.tex:963-966`). -/
inductive DataType : Type
  /-- Boolean data type (`dom(bool) = Bool`). -/
  | bool : DataType
  /-- Integer data type (`dom(int) = ℤ`). -/
  | int : DataType
  /-- Real data type (`dom(real) = ℝ`). -/
  | real : DataType
  deriving DecidableEq

/-- Semantic domain `dom(τ)` of each `DataType` (`main.tex:965-966`). -/
@[expose] def DataType.Dom : DataType → Type
  | .bool => Bool
  | .int => ℤ
  | .real => ℝ

/-- The four types of the `HOApp` type system (`main.tex:963-968`). -/
inductive HOAppType : Type
  /-- Boolean expression type. -/
  | bool : HOAppType
  /-- Integer expression type. -/
  | int : HOAppType
  /-- Real expression type. -/
  | real : HOAppType
  /-- Well-typed LTL formula type (`ltl_t`). -/
  | ltl : HOAppType
  deriving DecidableEq

/-- Embedding of `DataType` into `HOAppType`. -/
@[expose] def DataType.toHOAppType : DataType → HOAppType
  | .bool => .bool
  | .int => .int
  | .real => .real

/-- Subtyping relation on `HOAppType`: reflexive closure of `int ≤ real` and `bool ≤ ltl_t`
(`main.tex:968-970`). -/
@[expose] def HOAppType.sub (τ₁ τ₂ : HOAppType) : Prop :=
  τ₁ = τ₂ ∨ (τ₁ = .int ∧ τ₂ = .real) ∨ (τ₁ = .bool ∧ τ₂ = .ltl)

/-- Decidability of `HOAppType.sub`. -/
instance instDecidableRelHOAppTypeSub : DecidableRel HOAppType.sub := fun τ₁ τ₂ ↦ by
  unfold HOAppType.sub
  infer_instance

/-- Subtyping forms a partial order on `HOAppType` (`main.tex:970`). -/
instance instPartialOrderHOAppType : PartialOrder HOAppType where
  le := HOAppType.sub
  le_refl τ := Or.inl rfl
  le_trans τ₁ τ₂ τ₃ h₁₂ h₂₃ := by
    cases τ₁ <;> cases τ₂ <;> cases τ₃ <;> simp_all [HOAppType.sub]
  le_antisymm τ₁ τ₂ h₁₂ h₂₁ := by
    cases τ₁ <;> cases τ₂ <;> simp_all [HOAppType.sub]

/-- Decidability of `≤` on `HOAppType`. -/
instance instDecidableLEHOAppType : DecidableRel (· ≤ · : HOAppType → HOAppType → Prop) :=
  instDecidableRelHOAppTypeSub

theorem hoappType_int_le_real : (HOAppType.int : HOAppType) ≤ .real :=
  Or.inr (Or.inl ⟨rfl, rfl⟩)

theorem hoappType_bool_le_ltl : (HOAppType.bool : HOAppType) ≤ .ltl :=
  Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- Partial join `max(τ₁, τ₂)` on `HOAppType` (`main.tex:971-973`). -/
@[expose] def typeMax : HOAppType → HOAppType → Option HOAppType
  | .bool, .bool => some .bool
  | .bool, .ltl => some .ltl
  | .ltl, .bool => some .ltl
  | .ltl, .ltl => some .ltl
  | .int, .int => some .int
  | .int, .real => some .real
  | .real, .int => some .real
  | .real, .real => some .real
  | _, _ => none

/-- Characterization of `typeMax` as the partial join under `≤` (`main.tex:971-973`). -/
theorem typeMax_eq_ite (τ₁ τ₂ : HOAppType) :
    typeMax τ₁ τ₂ = if τ₂ ≤ τ₁ then some τ₁ else if τ₁ ≤ τ₂ then some τ₂ else none := by
  cases τ₁ <;> cases τ₂ <;> decide

theorem typeMax_self (τ : HOAppType) : typeMax τ τ = some τ := by
  cases τ <;> rfl

theorem typeMax_comm (τ₁ τ₂ : HOAppType) : typeMax τ₁ τ₂ = typeMax τ₂ τ₁ := by
  cases τ₁ <;> cases τ₂ <;> rfl

theorem typeMax_int_real : typeMax .int .real = some .real := rfl

theorem typeMax_bool_real : typeMax .bool .real = none := rfl

theorem typeMax_le_real {τ₁ τ₂ : HOAppType} (h₁ : τ₁ ≤ .real) (h₂ : τ₂ ≤ .real) :
    ∃ τ, typeMax τ₁ τ₂ = some τ ∧ τ ≤ .real := by
  cases τ₁ <;> cases τ₂ <;> simp_all [LE.le, HOAppType.sub, typeMax]

theorem typeMax_le_ltl {τ₁ τ₂ : HOAppType} (h₁ : τ₁ ≤ .ltl) (h₂ : τ₂ ≤ .ltl) :
    ∃ τ, typeMax τ₁ τ₂ = some τ ∧ τ ≤ .ltl := by
  cases τ₁ <;> cases τ₂ <;> simp_all [LE.le, HOAppType.sub, typeMax]

/-! ### Extended Expression and LTL Syntax (Table 1, `main.tex:879-927`) -/

/-- Binary arithmetic operators `OP` (`main.tex:915-916`). -/
inductive ArithOp : Type
  /-- Addition `+`. -/
  | add : ArithOp
  /-- Subtraction `-`. -/
  | sub : ArithOp
  /-- Multiplication `*`. -/
  | mul : ArithOp
  deriving DecidableEq

/-- Ordered comparison operators `CMP` (`main.tex:917-918`). -/
inductive CmpOp : Type
  /-- Strict less-than `<`. -/
  | lt : CmpOp
  /-- Less-than-or-equal `<=`. -/
  | le : CmpOp
  /-- Strict greater-than `>`. -/
  | gt : CmpOp
  /-- Greater-than-or-equal `>=`. -/
  | ge : CmpOp
  deriving DecidableEq

/-- Equality/inequality test operators `TEST` (`main.tex:919-920`). -/
inductive TestOp : Type
  /-- Equality `==`. -/
  | eq : TestOp
  /-- Disequality `!=`. -/
  | ne : TestOp
  deriving DecidableEq

/-- Unary LTL temporal modalities `MOD` (`main.tex:910`). -/
inductive LTLMod : Type
  /-- Eventually `F`. -/
  | F : LTLMod
  /-- Globally `G`. -/
  | G : LTLMod
  /-- Next `X`. -/
  | X : LTLMod
  deriving DecidableEq

/-- Unified AST for `HOApp` label expressions and LTL formulas (Table 1, `main.tex:884-924`). -/
inductive HOAppExpr : Type
  /-- Boolean constant `t` or `f`. -/
  | litBool : Bool → HOAppExpr
  /-- Integer literal `i κ`. -/
  | litInt : ℤ → HOAppExpr
  /-- Real literal `r ρ`. -/
  | litReal : ℝ → HOAppExpr
  /-- Variable reference by 0-based AP index `κ`. -/
  | var : ℕ → HOAppExpr
  /-- Unary arithmetic negation `- e`. -/
  | neg : HOAppExpr → HOAppExpr
  /-- Unary Boolean/LTL negation `! e`. -/
  | not : HOAppExpr → HOAppExpr
  /-- Binary arithmetic `e₁ OP e₂`. -/
  | arith : ArithOp → HOAppExpr → HOAppExpr → HOAppExpr
  /-- Binary comparison `e₁ CMP e₂`. -/
  | cmp : CmpOp → HOAppExpr → HOAppExpr → HOAppExpr
  /-- Equality/disequality test `e₁ TEST e₂`. -/
  | test : TestOp → HOAppExpr → HOAppExpr → HOAppExpr
  /-- Conjunction `e₁ & e₂`. -/
  | and : HOAppExpr → HOAppExpr → HOAppExpr
  /-- Disjunction `e₁ | e₂`. -/
  | or : HOAppExpr → HOAppExpr → HOAppExpr
  /-- Unary LTL modality `F`, `G`, or `X`. -/
  | mod : LTLMod → HOAppExpr → HOAppExpr
  /-- Binary LTL until `φ₁ U φ₂`. -/
  | ltlUntil : HOAppExpr → HOAppExpr → HOAppExpr

/-! ### Typing Rules (Table 2, `main.tex:977-1051`) -/

/-- Typing judgement `Γ ⊢ e : τ` implementing every expression and LTL typing rule of Table 2
(`main.tex:995-1048`). -/
inductive HasType {n : ℕ} (Γ : Fin n → DataType) : HOAppExpr → HOAppType → Prop
  | litBool (b : Bool) : HasType Γ (.litBool b) .bool
  | litInt (k : ℤ) : HasType Γ (.litInt k) .int
  | litReal (r : ℝ) : HasType Γ (.litReal r) .real
  | var (i : Fin n) : HasType Γ (.var i.1) (Γ i).toHOAppType
  | sub {e : HOAppExpr} {σ τ : HOAppType} : HasType Γ e σ → σ ≤ τ → HasType Γ e τ
  | neg {e : HOAppExpr} {τ : HOAppType} : HasType Γ e τ → τ ≤ .real → HasType Γ (.neg e) τ
  | cmp {op : CmpOp} {e₁ e₂ : HOAppExpr} {τ₁ τ₂ : HOAppType} :
      HasType Γ e₁ τ₁ → HasType Γ e₂ τ₂ → τ₁ ≤ .real → τ₂ ≤ .real →
      HasType Γ (.cmp op e₁ e₂) .bool
  | testNum {op : TestOp} {e₁ e₂ : HOAppExpr} {τ₁ τ₂ : HOAppType} :
      HasType Γ e₁ τ₁ → HasType Γ e₂ τ₂ → τ₁ ≤ .real → τ₂ ≤ .real →
      HasType Γ (.test op e₁ e₂) .bool
  | arith {op : ArithOp} {e₁ e₂ : HOAppExpr} {τ₁ τ₂ τ : HOAppType} :
      HasType Γ e₁ τ₁ → HasType Γ e₂ τ₂ → τ₁ ≤ .real → τ₂ ≤ .real →
      typeMax τ₁ τ₂ = some τ → HasType Γ (.arith op e₁ e₂) τ
  | testBool {op : TestOp} {e₁ e₂ : HOAppExpr} {τ₁ τ₂ τ : HOAppType} :
      HasType Γ e₁ τ₁ → HasType Γ e₂ τ₂ → τ₁ ≤ .ltl → τ₂ ≤ .ltl →
      typeMax τ₁ τ₂ = some τ → HasType Γ (.test op e₁ e₂) τ
  | and {e₁ e₂ : HOAppExpr} {τ₁ τ₂ τ : HOAppType} :
      HasType Γ e₁ τ₁ → HasType Γ e₂ τ₂ → τ₁ ≤ .ltl → τ₂ ≤ .ltl →
      typeMax τ₁ τ₂ = some τ → HasType Γ (.and e₁ e₂) τ
  | or {e₁ e₂ : HOAppExpr} {τ₁ τ₂ τ : HOAppType} :
      HasType Γ e₁ τ₁ → HasType Γ e₂ τ₂ → τ₁ ≤ .ltl → τ₂ ≤ .ltl →
      typeMax τ₁ τ₂ = some τ → HasType Γ (.or e₁ e₂) τ
  | not {e : HOAppExpr} {τ : HOAppType} :
      HasType Γ e τ → τ ≤ .ltl → HasType Γ (.not e) τ
  | mod {m : LTLMod} {φ : HOAppExpr} :
      HasType Γ φ .ltl → HasType Γ (.mod m φ) .ltl
  | ltlUntil {φ₁ φ₂ : HOAppExpr} :
      HasType Γ φ₁ .ltl → HasType Γ φ₂ .ltl → HasType Γ (.ltlUntil φ₁ φ₂) .ltl

/-- Sound well-typed assignment judgement `x := e : ◇`: the RHS expression `e` must have
(possibly via subsumption `int ≤ real`) the declared data type `Γ x` of variable `x`. -/
def HasTypeAssign {n : ℕ} (Γ : Fin n → DataType) (x : Fin n) (e : HOAppExpr) : Prop :=
  HasType Γ e (Γ x).toHOAppType

/-- **Typing note on Table 2 (`main.tex:1046`):** Under a literal reading of `lhs : τ, e : τ ⊢
lhs := e : ◇` where subsumption (`main.tex:1007`) is allowed on `lhs`, an `int`-typed variable
can be assigned a non-integer `real` expression (and a `bool` variable an `ltl_t` formula).
`HasTypeAssign` therefore checks `type(lhs) = τ` directly without subsumption on `lhs`. -/
theorem assign_subsumption_leak :
    let Γ : Fin 2 → DataType := ![.int, .bool]
    (HasType Γ (.var 0) .real ∧ HasType Γ (.litReal (3 / 2 : ℝ)) .real) ∧
    (HasType Γ (.var 1) .ltl ∧ HasType Γ (.mod .G (.litBool true)) .ltl) := by
  intro Γ
  refine ⟨⟨HasType.sub (HasType.var (Γ := Γ) 0) hoappType_int_le_real, HasType.litReal _⟩,
    ⟨HasType.sub (HasType.var (Γ := Γ) 1) hoappType_bool_le_ltl,
      HasType.mod (HasType.sub (HasType.litBool true) hoappType_bool_le_ltl)⟩⟩

/-! ### Denotational Semantics and Type Soundness (Table 3, `main.tex:1070-1106`) -/

/-- A well-typed `HOApp` valuation assigns each variable `x : Fin n` a value in `dom(Γ x)`. -/
abbrev HOAppValuation {n : ℕ} (Γ : Fin n → DataType) : Type :=
  (x : Fin n) → (Γ x).Dom

/-- Tagged runtime values for expression evaluation. -/
inductive HOAppVal : Type
  /-- Boolean value. -/
  | bool : Bool → HOAppVal
  /-- Integer value. -/
  | int : ℤ → HOAppVal
  /-- Real value. -/
  | real : ℝ → HOAppVal

/-- Coerce a numeric `HOAppVal` (`int` or `real`) to `ℝ`. -/
def HOAppVal.asReal : HOAppVal → Option ℝ
  | .int k => some (k : ℝ)
  | .real r => some r
  | .bool _ => none

/-- Embed a typed value `x : τ.Dom` into `HOAppVal`. -/
def HOAppVal.ofDom : ∀ {τ : DataType}, τ.Dom → HOAppVal
  | .bool, b => .bool b
  | .int, k => .int k
  | .real, r => .real r

/-- Apply an integer binary arithmetic operator. -/
def evalArithInt : ArithOp → ℤ → ℤ → ℤ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b

/-- Apply a real binary arithmetic operator. -/
def evalArithReal : ArithOp → ℝ → ℝ → ℝ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b

theorem evalArithReal_intCast (op : ArithOp) (a b : ℤ) :
    evalArithReal op (a : ℝ) (b : ℝ) = (evalArithInt op a b : ℝ) := by
  cases op <;> simp [evalArithReal, evalArithInt]

/-- Evaluate a real comparison operator. -/
noncomputable def evalCmpReal (op : CmpOp) (a b : ℝ) : Bool := by
  classical
  exact match op with
    | .lt => decide (a < b)
    | .le => decide (a ≤ b)
    | .gt => decide (a > b)
    | .ge => decide (a ≥ b)

/-- Evaluate an equality/disequality test on values of matching (or `int`/`real`) type. -/
noncomputable def evalTestVal (op : TestOp) (v₁ v₂ : HOAppVal) : Option Bool := by
  classical
  exact match v₁, v₂ with
    | .bool b₁, .bool b₂ => some (match op with | .eq => decide (b₁ = b₂) | .ne => decide (b₁ ≠ b₂))
    | .int k₁, .int k₂ => some (match op with | .eq => decide (k₁ = k₂) | .ne => decide (k₁ ≠ k₂))
    | .int k₁, .real r₂ =>
      some (match op with | .eq => decide ((k₁ : ℝ) = r₂) | .ne => decide ((k₁ : ℝ) ≠ r₂))
    | .real r₁, .int k₂ =>
      some (match op with | .eq => decide (r₁ = (k₂ : ℝ)) | .ne => decide (r₁ ≠ (k₂ : ℝ)))
    | .real r₁, .real r₂ =>
      some (match op with | .eq => decide (r₁ = r₂) | .ne => decide (r₁ ≠ r₂))
    | _, _ => none

/-- Denotational semantics `⟦e⟧ v` of `HOApp` data expressions (Table 3, `main.tex:1070-1106`).
Returns `none` for LTL temporal operators (`X`, `F`, `G`, `U`) or ill-typed expressions. -/
noncomputable def evalVal {n : ℕ} (Γ : Fin n → DataType) (v : HOAppValuation Γ) :
    HOAppExpr → Option HOAppVal
  | .litBool b => some (.bool b)
  | .litInt k => some (.int k)
  | .litReal r => some (.real r)
  | .var i =>
    if h : i < n then some (HOAppVal.ofDom (v ⟨i, h⟩)) else none
  | .neg e =>
    match evalVal Γ v e with
    | some (.int k) => some (.int (-k))
    | some (.real r) => some (.real (-r))
    | _ => none
  | .not e =>
    match evalVal Γ v e with
    | some (.bool b) => some (.bool (!b))
    | _ => none
  | .arith op e₁ e₂ =>
    match evalVal Γ v e₁, evalVal Γ v e₂ with
    | some (.int k₁), some (.int k₂) => some (.int (evalArithInt op k₁ k₂))
    | some v₁, some v₂ =>
      match v₁.asReal, v₂.asReal with
      | some r₁, some r₂ => some (.real (evalArithReal op r₁ r₂))
      | _, _ => none
    | _, _ => none
  | .cmp op e₁ e₂ =>
    match (evalVal Γ v e₁).bind HOAppVal.asReal, (evalVal Γ v e₂).bind HOAppVal.asReal with
    | some r₁, some r₂ => some (.bool (evalCmpReal op r₁ r₂))
    | _, _ => none
  | .test op e₁ e₂ =>
    match evalVal Γ v e₁, evalVal Γ v e₂ with
    | some v₁, some v₂ => (evalTestVal op v₁ v₂).map HOAppVal.bool
    | _, _ => none
  | .and e₁ e₂ =>
    match evalVal Γ v e₁, evalVal Γ v e₂ with
    | some (.bool b₁), some (.bool b₂) => some (.bool (b₁ && b₂))
    | _, _ => none
  | .or e₁ e₂ =>
    match evalVal Γ v e₁, evalVal Γ v e₂ with
    | some (.bool b₁), some (.bool b₂) => some (.bool (b₁ || b₂))
    | _, _ => none
  | .mod _ _ => none
  | .ltlUntil _ _ => none

/-- Runtime value typing predicate matching `HOAppType` (with `int` values valid at `real`). -/
def ValHasType : Option HOAppVal → HOAppType → Prop
  | some (.bool _), .bool => True
  | some (.int _), .int => True
  | some (.int _), .real => True
  | some (.real _), .real => True
  | _, .ltl => True
  | _, _ => False

private theorem valHasType_bool_iff {ov : Option HOAppVal} :
    ValHasType ov .bool ↔ ∃ b, ov = some (.bool b) := by
  cases ov with
  | none => simp [ValHasType]
  | some w => cases w <;> simp [ValHasType]

private theorem valHasType_int_iff {ov : Option HOAppVal} :
    ValHasType ov .int ↔ ∃ k, ov = some (.int k) := by
  cases ov with
  | none => simp [ValHasType]
  | some w => cases w <;> simp [ValHasType]

private theorem valHasType_real_iff {ov : Option HOAppVal} :
    ValHasType ov .real ↔ (∃ k, ov = some (.int k)) ∨ (∃ r, ov = some (.real r)) := by
  cases ov with
  | none => simp [ValHasType]
  | some w => cases w <;> simp [ValHasType]

private theorem valHasType_ltl (ov : Option HOAppVal) : ValHasType ov .ltl := by
  cases ov with
  | none => trivial
  | some w => cases w <;> trivial

private theorem valHasType_ofDom {τ : DataType} (x : τ.Dom) :
    ValHasType (some (HOAppVal.ofDom x)) τ.toHOAppType := by
  cases τ <;> trivial

theorem valHasType_sub {ov : Option HOAppVal} {σ τ : HOAppType}
    (hv : ValHasType ov σ) (hsub : σ ≤ τ) : ValHasType ov τ := by
  rcases hsub with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hv
  · rcases valHasType_int_iff.mp hv with ⟨k, rfl⟩
    trivial
  · exact valHasType_ltl ov

private theorem cases_le_real {τ : HOAppType} (h : τ ≤ .real) : τ = .int ∨ τ = .real := by
  rcases h with rfl | ⟨rfl, _⟩ | ⟨_, hbad⟩
  · exact Or.inr rfl
  · exact Or.inl rfl
  · cases hbad

private theorem cases_le_ltl {τ : HOAppType} (h : τ ≤ .ltl) : τ = .bool ∨ τ = .ltl := by
  rcases h with rfl | ⟨_, hbad⟩ | ⟨rfl, _⟩
  · exact Or.inr rfl
  · cases hbad
  · exact Or.inl rfl

/-- **Type Soundness of Table 2 (`main.tex:991-1106`):** Every well-typed data expression
evaluates to a value matching its type (with `int` implicitly usable as `real`). -/
theorem hasType_sound {n : ℕ} {Γ : Fin n → DataType} {e : HOAppExpr} {τ : HOAppType}
    (ht : HasType Γ e τ) (v : HOAppValuation Γ) :
    ValHasType (evalVal Γ v e) τ := by
  induction ht with
  | litBool _ => trivial
  | litInt _ => trivial
  | litReal _ => trivial
  | var i =>
    simp only [evalVal, i.isLt, ↓reduceDIte]
    exact valHasType_ofDom (v i)
  | sub _ hle ih =>
    exact valHasType_sub ih hle
  | neg _ hle ih =>
    rcases hle with rfl | ⟨rfl, _⟩ | ⟨_, hbad⟩
    · rcases valHasType_real_iff.mp ih with ⟨k, hk⟩ | ⟨r, hr⟩
      · simp [evalVal, hk, ValHasType]
      · simp [evalVal, hr, ValHasType]
    · rcases valHasType_int_iff.mp ih with ⟨k, hk⟩
      simp [evalVal, hk, ValHasType]
    · cases hbad
  | cmp _ _ h1 h2 ih1 ih2 =>
    have hr1 := valHasType_real_iff.mp (valHasType_sub ih1 h1)
    have hr2 := valHasType_real_iff.mp (valHasType_sub ih2 h2)
    rcases hr1 with ⟨k₁, h₁⟩ | ⟨r₁, h₁⟩ <;> rcases hr2 with ⟨k₂, h₂⟩ | ⟨r₂, h₂⟩ <;>
      simp [evalVal, h₁, h₂, HOAppVal.asReal, ValHasType]
  | testNum _ _ h1 h2 ih1 ih2 =>
    have hr1 := valHasType_real_iff.mp (valHasType_sub ih1 h1)
    have hr2 := valHasType_real_iff.mp (valHasType_sub ih2 h2)
    rcases hr1 with ⟨k₁, h₁⟩ | ⟨r₁, h₁⟩ <;> rcases hr2 with ⟨k₂, h₂⟩ | ⟨r₂, h₂⟩ <;>
      simp [evalVal, h₁, h₂, evalTestVal, ValHasType]
  | @arith op e₁ e₂ τ₁ τ₂ τ _ _ h1 h2 hmax ih1 ih2 =>
    rcases cases_le_real h1 with rfl | rfl <;> rcases cases_le_real h2 with rfl | rfl <;>
      cases hmax
    · rcases valHasType_int_iff.mp ih1 with ⟨k₁, h₁⟩
      rcases valHasType_int_iff.mp ih2 with ⟨k₂, h₂⟩
      simp [evalVal, h₁, h₂, ValHasType]
    · rcases valHasType_int_iff.mp ih1 with ⟨k₁, h₁⟩
      rcases valHasType_real_iff.mp ih2 with ⟨k₂, h₂⟩ | ⟨r₂, h₂⟩ <;>
        simp [evalVal, h₁, h₂, HOAppVal.asReal, ValHasType]
    · rcases valHasType_real_iff.mp ih1 with ⟨k₁, h₁⟩ | ⟨r₁, h₁⟩ <;>
        rcases valHasType_int_iff.mp ih2 with ⟨k₂, h₂⟩ <;>
        simp [evalVal, h₁, h₂, HOAppVal.asReal, ValHasType]
    · rcases valHasType_real_iff.mp ih1 with ⟨k₁, h₁⟩ | ⟨r₁, h₁⟩ <;>
        rcases valHasType_real_iff.mp ih2 with ⟨k₂, h₂⟩ | ⟨r₂, h₂⟩ <;>
        simp [evalVal, h₁, h₂, HOAppVal.asReal, ValHasType]
  | @testBool op e₁ e₂ τ₁ τ₂ τ _ _ h1 h2 hmax ih1 ih2 =>
    rcases cases_le_ltl h1 with rfl | rfl <;> rcases cases_le_ltl h2 with rfl | rfl <;>
      cases hmax
    · rcases valHasType_bool_iff.mp ih1 with ⟨b₁, h₁⟩
      rcases valHasType_bool_iff.mp ih2 with ⟨b₂, h₂⟩
      simp [evalVal, h₁, h₂, evalTestVal, ValHasType]
    · exact valHasType_ltl _
    · exact valHasType_ltl _
    · exact valHasType_ltl _
  | @and e₁ e₂ τ₁ τ₂ τ _ _ h1 h2 hmax ih1 ih2 =>
    rcases cases_le_ltl h1 with rfl | rfl <;> rcases cases_le_ltl h2 with rfl | rfl <;>
      cases hmax
    · rcases valHasType_bool_iff.mp ih1 with ⟨b₁, h₁⟩
      rcases valHasType_bool_iff.mp ih2 with ⟨b₂, h₂⟩
      simp [evalVal, h₁, h₂, ValHasType]
    · exact valHasType_ltl _
    · exact valHasType_ltl _
    · exact valHasType_ltl _
  | @or e₁ e₂ τ₁ τ₂ τ _ _ h1 h2 hmax ih1 ih2 =>
    rcases cases_le_ltl h1 with rfl | rfl <;> rcases cases_le_ltl h2 with rfl | rfl <;>
      cases hmax
    · rcases valHasType_bool_iff.mp ih1 with ⟨b₁, h₁⟩
      rcases valHasType_bool_iff.mp ih2 with ⟨b₂, h₂⟩
      simp [evalVal, h₁, h₂, ValHasType]
    · exact valHasType_ltl _
    · exact valHasType_ltl _
    · exact valHasType_ltl _
  | not _ hle ih =>
    rcases hle with rfl | ⟨_, hbad⟩ | ⟨rfl, _⟩
    · exact valHasType_ltl _
    · cases hbad
    · rcases valHasType_bool_iff.mp ih with ⟨b, hb⟩
      simp [evalVal, hb, ValHasType]
  | mod _ _ => exact valHasType_ltl _
  | ltlUntil _ _ _ _ => exact valHasType_ltl _

/-! ### Multi-Sorted `HOApp` Theory (`main.tex:1053-1106`) -/

/-- A well-typed `HOApp` expression of data type `τ` under context `Γ`. -/
@[ext]
structure TypedExpr {n : ℕ} (Γ : Fin n → DataType) (τ : DataType) where
  /-- Underlying syntactic expression. -/
  expr : HOAppExpr
  /-- Proof that `expr` has type `τ` under `Γ`. -/
  typed : HasType Γ expr τ.toHOAppType

/-- Evaluate a well-typed `TypedExpr Γ τ` into its semantic domain `τ.Dom`. -/
noncomputable def TypedExpr.eval {n : ℕ} {Γ : Fin n → DataType} :
    ∀ {τ : DataType}, TypedExpr Γ τ → HOAppValuation Γ → τ.Dom
  | .bool, t, v =>
    match evalVal Γ v t.expr with
    | some (.bool b) => b
    | _ => false
  | .int, t, v =>
    match evalVal Γ v t.expr with
    | some (.int k) => k
    | _ => (0 : ℤ)
  | .real, t, v =>
    match evalVal Γ v t.expr with
    | some (.int k) => (k : ℝ)
    | some (.real r) => r
    | _ => (0 : ℝ)

/-- The multi-sorted theory `hoappTheory Γ` induced by a `HOApp` variable type context `Γ`
(`main.tex:1055-1062`). -/
@[expose] noncomputable def hoappTheory {n : ℕ} (Γ : Fin n → DataType) :
    Theory.{0, 0, 0, 0, 0} where
  SortTy := DataType
  Dom := DataType.Dom
  Var := Fin n
  varSort := Γ
  Term τ := TypedExpr Γ τ
  Pred := TypedExpr Γ .bool
  evalTerm t v := t.eval v
  evalPred p v := p.eval v = true
  topPred := ⟨.litBool true, HasType.litBool true⟩
  andPred p q :=
    ⟨.and p.expr q.expr,
      HasType.and p.typed q.typed hoappType_bool_le_ltl hoappType_bool_le_ltl (typeMax_self .bool)⟩
  eqTerm {s} t₁ t₂ :=
    match s, t₁, t₂ with
    | .bool, t₁, t₂ =>
      ⟨.test .eq t₁.expr t₂.expr,
        HasType.testBool t₁.typed t₂.typed hoappType_bool_le_ltl hoappType_bool_le_ltl
          (typeMax_self .bool)⟩
    | .int, t₁, t₂ =>
      ⟨.test .eq t₁.expr t₂.expr,
        HasType.testNum t₁.typed t₂.typed hoappType_int_le_real hoappType_int_le_real⟩
    | .real, t₁, t₂ =>
      ⟨.test .eq t₁.expr t₂.expr,
        HasType.testNum t₁.typed t₂.typed le_rfl le_rfl⟩
  evalPred_top v := by
    simp only [TypedExpr.eval, evalVal]
    rfl
  evalPred_and p q v := by
    rcases valHasType_bool_iff.mp (hasType_sound p.typed v) with ⟨bp, hbp⟩
    rcases valHasType_bool_iff.mp (hasType_sound q.typed v) with ⟨bq, hbq⟩
    simp only [TypedExpr.eval, evalVal, hbp, hbq]
    change ((bp && bq) = true) ↔ (bp = true ∧ bq = true)
    simp
  evalPred_eqTerm {s} t₁ t₂ v := by
    cases s with
    | bool =>
      rcases valHasType_bool_iff.mp (hasType_sound t₁.typed v) with ⟨b₁, hb₁⟩
      rcases valHasType_bool_iff.mp (hasType_sound t₂.typed v) with ⟨b₂, hb₂⟩
      simp only [TypedExpr.eval, evalVal, evalTestVal, hb₁, hb₂, Option.map_some]
      exact decide_eq_true_iff
    | int =>
      rcases valHasType_int_iff.mp (hasType_sound t₁.typed v) with ⟨k₁, hk₁⟩
      rcases valHasType_int_iff.mp (hasType_sound t₂.typed v) with ⟨k₂, hk₂⟩
      simp only [TypedExpr.eval, evalVal, evalTestVal, hk₁, hk₂, Option.map_some]
      exact decide_eq_true_iff
    | real =>
      rcases valHasType_real_iff.mp (hasType_sound t₁.typed v) with ⟨k₁, h₁⟩ | ⟨r₁, h₁⟩ <;>
        rcases valHasType_real_iff.mp (hasType_sound t₂.typed v) with ⟨k₂, h₂⟩ | ⟨r₂, h₂⟩
      · simp only [TypedExpr.eval, evalVal, evalTestVal, h₁, h₂, Option.map_some]
        change (decide (k₁ = k₂) = true) ↔ (k₁ : ℝ) = (k₂ : ℝ)
        rw [decide_eq_true_iff, Int.cast_inj]
      · simp only [TypedExpr.eval, evalVal, evalTestVal, h₁, h₂, Option.map_some]
        exact decide_eq_true_iff
      · simp only [TypedExpr.eval, evalVal, evalTestVal, h₁, h₂, Option.map_some]
        exact decide_eq_true_iff
      · simp only [TypedExpr.eval, evalVal, evalTestVal, h₁, h₂, Option.map_some]
        exact decide_eq_true_iff

/-! ### LTL Semantics, `assume`/`guarantee`, and VMT-LIB Translation -/

/-- LTL satisfaction semantics `w ⊨ φ` on valuation sequences `ωSequence (HOAppValuation Γ)`
(`main.tex:1109-1134`). State predicates are evaluated at `w 0` via `evalVal`, while temporal
operators shift along `ωSequence.tail` and `ωSequence.drop`. -/
noncomputable def evalLTL {n : ℕ} (Γ : Fin n → DataType) :
    HOAppExpr → ωSequence (HOAppValuation Γ) → Prop
  | .litBool b, _ => b = true
  | .litInt _, _ => False
  | .litReal _, _ => False
  | .var i, w => evalVal Γ (w 0) (.var i) = some (.bool true)
  | .neg _, _ => False
  | .not φ, w => ¬ evalLTL Γ φ w
  | .arith _ _ _, _ => False
  | .cmp op e₁ e₂, w => evalVal Γ (w 0) (.cmp op e₁ e₂) = some (.bool true)
  | .test op e₁ e₂, w =>
    match evalVal Γ (w 0) (.test op e₁ e₂) with
    | some (.bool b) => b = true
    | _ =>
      match op with
      | .eq => evalLTL Γ e₁ w ↔ evalLTL Γ e₂ w
      | .ne => ¬ (evalLTL Γ e₁ w ↔ evalLTL Γ e₂ w)
  | .and φ₁ φ₂, w => evalLTL Γ φ₁ w ∧ evalLTL Γ φ₂ w
  | .or φ₁ φ₂, w => evalLTL Γ φ₁ w ∨ evalLTL Γ φ₂ w
  | .mod .X φ, w => evalLTL Γ φ w.tail
  | .mod .F φ, w => ∃ k : ℕ, evalLTL Γ φ (w.drop k)
  | .mod .G φ, w => ∀ k : ℕ, evalLTL Γ φ (w.drop k)
  | .ltlUntil φ₁ φ₂, w =>
    ∃ k : ℕ, evalLTL Γ φ₂ (w.drop k) ∧ ∀ j < k, evalLTL Γ φ₁ (w.drop j)

/-- Coherence between Boolean expression evaluation and LTL evaluation at `w 0`. -/
theorem evalLTL_of_hasType_bool {n : ℕ} {Γ : Fin n → DataType} {e : HOAppExpr}
    (ht : HasType Γ e .bool) (w : ωSequence (HOAppValuation Γ)) :
    evalLTL Γ e w ↔ evalVal Γ (w 0) e = some (.bool true) := by
  generalize hτ : (HOAppType.bool : HOAppType) = τ at ht
  induction ht with
  | litBool b => simp [evalLTL, evalVal]
  | litInt _ => cases hτ
  | litReal _ => cases hτ
  | var i => rfl
  | sub _ hle ih =>
    cases hτ
    rcases hle with rfl | ⟨_, h2⟩ | ⟨_, h2⟩
    · exact ih rfl
    · cases h2
    · cases h2
  | neg _ hle _ =>
    cases hτ
    rcases hle with h | ⟨h1, _⟩ | ⟨_, h2⟩
    · cases h
    · cases h1
    · cases h2
  | cmp _ _ _ _ _ _ => rfl
  | @testNum op e₁ e₂ τ₁ τ₂ h₁ h₂ hle₁ hle₂ _ _ =>
    rcases valHasType_bool_iff.mp (hasType_sound (HasType.testNum (op := op) h₁ h₂ hle₁ hle₂) (w 0))
      with ⟨b, hb⟩
    simp [evalLTL, hb]
  | @arith op e₁ e₂ τ₁ τ₂ τ _ _ h1 h2 hmax _ _ =>
    cases hτ
    cases τ₁ <;> cases τ₂ <;> simp_all [LE.le, HOAppType.sub, typeMax]
  | @testBool op e₁ e₂ τ₁ τ₂ τ h₁ h₂ hle₁ hle₂ hmax _ _ =>
    have hs := hasType_sound (HasType.testBool (op := op) h₁ h₂ hle₁ hle₂ hmax) (w 0)
    rw [← hτ] at hs
    rcases valHasType_bool_iff.mp hs with ⟨b, hb⟩
    simp [evalLTL, hb]
  | @and e₁ e₂ τ₁ τ₂ τ h₁ h₂ hle₁ hle₂ hmax ih1 ih2 =>
    cases hτ
    cases τ₁ <;> cases τ₂ <;> simp [LE.le, HOAppType.sub, typeMax] at hle₁ hle₂ hmax
    rcases valHasType_bool_iff.mp (hasType_sound h₁ (w 0)) with ⟨b₁, hb₁⟩
    rcases valHasType_bool_iff.mp (hasType_sound h₂ (w 0)) with ⟨b₂, hb₂⟩
    rw [evalLTL, ih1 rfl, ih2 rfl]
    simp [evalVal, hb₁, hb₂]
  | @or e₁ e₂ τ₁ τ₂ τ h₁ h₂ hle₁ hle₂ hmax ih1 ih2 =>
    cases hτ
    cases τ₁ <;> cases τ₂ <;> simp [LE.le, HOAppType.sub, typeMax] at hle₁ hle₂ hmax
    rcases valHasType_bool_iff.mp (hasType_sound h₁ (w 0)) with ⟨b₁, hb₁⟩
    rcases valHasType_bool_iff.mp (hasType_sound h₂ (w 0)) with ⟨b₂, hb₂⟩
    rw [evalLTL, ih1 rfl, ih2 rfl]
    simp [evalVal, hb₁, hb₂]
  | not h₁ _ ih =>
    cases hτ
    rcases valHasType_bool_iff.mp (hasType_sound h₁ (w 0)) with ⟨b, hb⟩
    rw [evalLTL, ih rfl]
    cases b <;> simp [evalVal, hb]
  | mod _ _ => cases hτ
  | ltlUntil _ _ _ _ => cases hτ

/-- The ω-language `ℒ_LTL(φ)` defined by a `HOApp` LTL formula `φ`. -/
def ltlLanguage {n : ℕ} (Γ : Fin n → DataType) (φ : HOAppExpr) :
    ωLanguage (HOAppValuation Γ) :=
  { w | evalLTL Γ φ w }

/-- **Semantics of `guarantee` (`main.tex:1109-1123`):** If `B_phi` recognizes the LTL
guarantee formula `φ`, then `A ⊗ B_phi` recognizes `ℒ(A) ∩ ℒ_LTL(φ)`. -/
theorem hoapp_guarantee_language {n : ℕ} {Γ : Fin n → DataType}
    {Q E Q' E' : Type*} {m m' : ℕ}
    (A : ObligationAutomaton (hoappTheory Γ) Q E m)
    (B_phi : ObligationAutomaton (hoappTheory Γ) Q' E' m')
    (φ : HOAppExpr) (hφ : B_phi.language = ltlLanguage Γ φ) :
    (A.prod B_phi).language = A.language ⊓ ltlLanguage Γ φ := by
  rw [ObligationAutomaton.language_prod_eq_inf, hφ]

/-- **Semantics of `assume` and `guarantee` (`main.tex:1126-1134`):** For an arbitrary
Emerson-Lei automaton `A` over `hoappTheory Γ`, if positive-`Inf` (e.g. Büchi) automata
`B_neg_alpha` and `B_phi` recognize `ℒ_LTL(α)ᶜ` and `ℒ_LTL(φ)` respectively, then
`B(¬α) ⊕ (A ⊗ B(φ))` recognizes `ℒ_LTL(α)ᶜ ∪ (ℒ(A) ∩ ℒ_LTL(φ))`. -/
theorem hoapp_assume_guarantee_language {n : ℕ} {Γ : Fin n → DataType}
    {Q E Q₁ E₁ Q₂ E₂ : Type*} {m m₁ m₂ : ℕ}
    (A : ObligationAutomaton (hoappTheory Γ) Q E m)
    (B_neg_alpha : ObligationAutomaton (hoappTheory Γ) Q₁ E₁ m₁)
    (B_phi : ObligationAutomaton (hoappTheory Γ) Q₂ E₂ m₂)
    (α φ : HOAppExpr)
    (hposα : B_neg_alpha.acc.IsPositiveInf) (hposφ : B_phi.acc.IsPositiveInf)
    (hα : B_neg_alpha.language = (ltlLanguage Γ α)ᶜ)
    (hφ : B_phi.language = ltlLanguage Γ φ) :
    (B_neg_alpha.sum (A.prod B_phi)).language =
      (ltlLanguage Γ α)ᶜ ⊔ (A.language ⊓ ltlLanguage Γ φ) := by
  rw [ObligationAutomaton.language_sum_assume_guarantee A B_neg_alpha B_phi hposα hposφ, hα, hφ]
  rfl

/-! ### VMT-LIB Emerson-Lei to LTL Emptiness Reduction (`main.tex:1346-1353`) -/

/-- Translates an Emerson-Lei acceptance condition `Acc` over `n` acceptance sets into an LTL
formula `φ_Acc` over Boolean acceptance-bit variables `ACC_0, …, ACC_{n-1}` (`main.tex:1349-1351`):
`Fin(k) ↦ F(G(¬ACC_k))` and `Inf(k) ↦ G(F(ACC_k))`. -/
def emersonLeiToLTL {n : ℕ} : EmersonLei n → HOAppExpr
  | .true => .litBool true
  | .false => .litBool false
  | .fin k => .mod .F (.mod .G (.not (.var k.1)))
  | .inf k => .mod .G (.mod .F (.var k.1))
  | .and ζ₁ ζ₂ => .and (emersonLeiToLTL ζ₁) (emersonLeiToLTL ζ₂)
  | .or ζ₁ ζ₂ => .or (emersonLeiToLTL ζ₁) (emersonLeiToLTL ζ₂)

/-- Every translated Emerson-Lei formula `φ_Acc` has type `ltl_t` under the all-Boolean
context `fun _ : Fin n ↦ DataType.bool`. -/
theorem hasType_emersonLeiToLTL {n : ℕ} (ζ : EmersonLei n) :
    HasType (fun _ : Fin n ↦ DataType.bool) (emersonLeiToLTL ζ) .ltl := by
  induction ζ with
  | true => exact HasType.sub (HasType.litBool true) hoappType_bool_le_ltl
  | false => exact HasType.sub (HasType.litBool false) hoappType_bool_le_ltl
  | fin k =>
    exact HasType.mod (HasType.mod
      (HasType.not (HasType.sub (HasType.var k) hoappType_bool_le_ltl) le_rfl))
  | inf k =>
    exact HasType.mod (HasType.mod (HasType.sub (HasType.var k) hoappType_bool_le_ltl))
  | and _ _ ih₁ ih₂ => exact HasType.and ih₁ ih₂ le_rfl le_rfl (typeMax_self .ltl)
  | or _ _ ih₁ ih₂ => exact HasType.or ih₁ ih₂ le_rfl le_rfl (typeMax_self .ltl)

/-- Boolean acceptance-bit ω-sequence `ACC_k(i) = true ↔ k ∈ trace i` (`main.tex:1349`). -/
noncomputable def accBitWord {n : ℕ} (trace : ℕ → Set (Fin n)) :
    ωSequence (HOAppValuation (fun _ : Fin n ↦ DataType.bool)) := by
  classical
  exact ⟨fun i k ↦ decide (k ∈ trace i)⟩

private theorem accBitWord_drop_drop_iff {n : ℕ} (trace : ℕ → Set (Fin n)) (N j : ℕ) (k : Fin n) :
    some (HOAppVal.bool ((((accBitWord trace).drop N).drop j) 0 ⟨k.1, k.isLt⟩)) =
      some (HOAppVal.bool true) ↔ k ∈ trace (N + j) := by
  classical
  rw [ωSequence.drop_drop, ωSequence.get_drop, Nat.add_zero]
  change some (HOAppVal.bool (decide (k ∈ trace (N + j)))) = some (HOAppVal.bool true) ↔
    k ∈ trace (N + j)
  simp

/-- **Correctness of the VMT-LIB Emerson-Lei-to-LTL translation (`main.tex:1349-1351`):**
A trace satisfies `ζ` iff its Boolean acceptance-bit sequence satisfies `emersonLeiToLTL ζ`. -/
theorem emersonLei_satisfies_iff_evalLTL {n : ℕ} (ζ : EmersonLei n)
    (trace : ℕ → Set (Fin n)) :
    ζ.Satisfies trace ↔
      evalLTL (fun _ : Fin n ↦ DataType.bool) (emersonLeiToLTL ζ) (accBitWord trace) := by
  induction ζ with
  | true => simp [emersonLeiToLTL, evalLTL]
  | false => simp [emersonLeiToLTL, evalLTL]
  | fin k =>
    rw [EmersonLei.satisfies_fin_iff_eventually, Filter.eventually_atTop]
    simp only [emersonLeiToLTL, evalLTL, evalVal, k.isLt, ↓reduceDIte, HOAppVal.ofDom,
      accBitWord_drop_drop_iff]
    constructor
    · rintro ⟨N, hN⟩
      exact ⟨N, fun j ↦ hN (N + j) (by omega)⟩
    · rintro ⟨N, hN⟩
      refine ⟨N, fun i hi ↦ ?_⟩
      have hj := hN (i - N)
      have heq : N + (i - N) = i := by omega
      rwa [heq] at hj
  | inf k =>
    rw [EmersonLei.satisfies_inf_iff_frequently, Filter.frequently_atTop]
    simp only [emersonLeiToLTL, evalLTL, evalVal, k.isLt, ↓reduceDIte, HOAppVal.ofDom,
      accBitWord_drop_drop_iff]
    constructor
    · intro h N
      rcases h N with ⟨i, hi, hmem⟩
      refine ⟨i - N, ?_⟩
      have heq : N + (i - N) = i := by omega
      rwa [heq]
    · intro h N
      rcases h N with ⟨j, hj⟩
      exact ⟨N + j, by omega, hj⟩
  | and ζ₁ ζ₂ ih₁ ih₂ =>
    rw [EmersonLei.satisfies_and_iff, emersonLeiToLTL, evalLTL, ih₁, ih₂]
  | or ζ₁ ζ₂ ih₁ ih₂ =>
    rw [EmersonLei.satisfies_or_iff, emersonLeiToLTL, evalLTL, ih₁, ih₂]

/-- **Emptiness checking via model checking (`main.tex:1352-1353`):** An obligation automaton `A`
is empty iff every run `ρ` over every word `w` models `¬ φ_Acc` on its acceptance-bit trace. -/
theorem emptiness_iff_vmt_model_check {T : Theory} {Q E : Type*} {n : ℕ}
    (A : ObligationAutomaton T Q E n) :
    A.IsEmpty ↔
      ∀ (w : T.Word) (ρ : ℕ → E), A.Run w ρ →
        evalLTL (fun _ : Fin n ↦ DataType.bool) (.not (emersonLeiToLTL A.acc))
          (accBitWord (A.accTrace ρ)) := by
  rw [ObligationAutomaton.isEmpty_iff]
  constructor
  · intro hemp w ρ hrun
    rw [evalLTL, ← emersonLei_satisfies_iff_evalLTL]
    intro hacc
    have hmem : w ∈ A.language :=
      (ObligationAutomaton.mem_language_iff A w).mpr
        ⟨ρ, (ObligationAutomaton.acceptingRun_iff A w ρ).mpr ⟨hrun, hacc⟩⟩
    rw [hemp] at hmem
    exact ωLanguage.notMem_bot w hmem
  · intro hall
    apply ωLanguage.mem_ext
    intro w
    simp only [ωLanguage.notMem_bot, iff_false, ObligationAutomaton.mem_language_iff]
    rintro ⟨ρ, haccRun⟩
    rcases (ObligationAutomaton.acceptingRun_iff A w ρ).mp haccRun with ⟨hrun, hacc⟩
    have hnot := hall w ρ hrun
    rw [evalLTL, ← emersonLei_satisfies_iff_evalLTL] at hnot
    exact hnot hacc

/-! ### Section 3.5 Example: A Simple Arbiter (Figure 4, `main.tex:1156-1194`) -/

/-- Variable typing context for the simple arbiter (`main.tex:1182-1183`):
`0 = x : int`, `1 = y : int`, `2 = dec : bool`, `3 = pause : bool`. -/
@[expose] def arbiterContext : Fin 4 → DataType
  | ⟨0, _⟩ => .int
  | ⟨1, _⟩ => .int
  | ⟨2, _⟩ => .bool
  | ⟨3, _⟩ => .bool

private def arbX : TypedExpr arbiterContext .int :=
  ⟨.var 0, HasType.var (Γ := arbiterContext) 0⟩

private def arbY : TypedExpr arbiterContext .int :=
  ⟨.var 1, HasType.var (Γ := arbiterContext) 1⟩

private def arbDec : TypedExpr arbiterContext .bool :=
  ⟨.var 2, HasType.var (Γ := arbiterContext) 2⟩

private def arbPause : TypedExpr arbiterContext .bool :=
  ⟨.var 3, HasType.var (Γ := arbiterContext) 3⟩

private def arbZero : TypedExpr arbiterContext .int :=
  ⟨.litInt 0, HasType.litInt 0⟩

private def arbOne : TypedExpr arbiterContext .int :=
  ⟨.litInt 1, HasType.litInt 1⟩

private def arbXMinusOne : TypedExpr arbiterContext .int :=
  ⟨.arith .sub (.var 0) (.litInt 1),
    HasType.arith arbX.typed arbOne.typed hoappType_int_le_real hoappType_int_le_real
      (typeMax_self .int)⟩

private def arbGuard01 : TypedExpr arbiterContext .bool :=
  ⟨.and (.test .eq (.var 0) (.litInt 0)) (.cmp .gt (.var 1) (.litInt 0)),
    HasType.and
      (HasType.testNum arbX.typed arbZero.typed hoappType_int_le_real hoappType_int_le_real)
      (HasType.cmp arbY.typed arbZero.typed hoappType_int_le_real hoappType_int_le_real)
      hoappType_bool_le_ltl hoappType_bool_le_ltl (typeMax_self .bool)⟩

private def arbGuard02 : TypedExpr arbiterContext .bool :=
  ⟨.test .ne (.var 0) (.litInt 0),
    HasType.testNum arbX.typed arbZero.typed hoappType_int_le_real hoappType_int_le_real⟩

private def arbGuard10 : TypedExpr arbiterContext .bool :=
  ⟨.and (.not (.var 2)) (.not (.var 3)),
    HasType.and
      (HasType.not arbDec.typed hoappType_bool_le_ltl)
      (HasType.not arbPause.typed hoappType_bool_le_ltl)
      hoappType_bool_le_ltl hoappType_bool_le_ltl (typeMax_self .bool)⟩

private def arbGuard11Dec : TypedExpr arbiterContext .bool :=
  ⟨.and (.var 2) (.not (.var 3)),
    HasType.and arbDec.typed (HasType.not arbPause.typed hoappType_bool_le_ltl)
      hoappType_bool_le_ltl hoappType_bool_le_ltl (typeMax_self .bool)⟩

/-- The 3-state Büchi obligation automaton of the simple arbiter (Section 3.5 / Figure 4,
`main.tex:1156-1194`) over `hoappTheory arbiterContext`:
- `e0`: `s₀ --(x = 0 ∧ y > 0, {x ↦ y})--> s₁` (accepting)
- `e1`: `s₀ --(x ≠ 0, {x ↦ x})--> s₂` (accepting)
- `e2`: `s₁ --(¬dec ∧ ¬pause, {x ↦ x})--> s₀`
- `e3`: `s₁ --(dec ∧ ¬pause, {x ↦ x - 1})--> s₁`
- `e4`: `s₁ --(pause, {x ↦ x})--> s₁`
- `e5`: `s₂ --(true, {x ↦ x})--> s₂`. -/
noncomputable def arbiterAutomaton :
    ObligationAutomaton (hoappTheory arbiterContext) (Fin 3) (Fin 6) 1 where
  src
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 1
    | ⟨4, _⟩ => 1
    | ⟨5, _⟩ => 2
  tgt
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => 1
    | ⟨4, _⟩ => 1
    | ⟨5, _⟩ => 2
  guard
    | ⟨0, _⟩ => arbGuard01
    | ⟨1, _⟩ => arbGuard02
    | ⟨2, _⟩ => arbGuard10
    | ⟨3, _⟩ => arbGuard11Dec
    | ⟨4, _⟩ => arbPause
    | ⟨5, _⟩ => (hoappTheory arbiterContext).topPred
  obl
    | ⟨0, _⟩ => Obligation.singleton (T := hoappTheory arbiterContext) (0 : Fin 4) arbY
    | ⟨1, _⟩ => Obligation.singleton (T := hoappTheory arbiterContext) (0 : Fin 4) arbX
    | ⟨2, _⟩ => Obligation.singleton (T := hoappTheory arbiterContext) (0 : Fin 4) arbX
    | ⟨3, _⟩ => Obligation.singleton (T := hoappTheory arbiterContext) (0 : Fin 4) arbXMinusOne
    | ⟨4, _⟩ => Obligation.singleton (T := hoappTheory arbiterContext) (0 : Fin 4) arbX
    | ⟨5, _⟩ => Obligation.singleton (T := hoappTheory arbiterContext) (0 : Fin 4) arbX
  initial := {0}
  accSet _ := {0, 1}
  acc := EmersonLei.buchi

private theorem arbiter_edge_eq_five_of_src_two {e : Fin 6}
    (h : arbiterAutomaton.src e = 2) : e = 5 := by
  rcases e with ⟨val, hlt⟩
  match val, hlt with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp [arbiterAutomaton] at h
  | 5, _ => rfl

/-- **Sink property of the arbiter (`main.tex:1192-1193`):** Once the arbiter enters the sink
state `s₂`, it remains in `s₂` forever and can never satisfy the Büchi condition; hence no
accepting run ever visits `s₂`. -/
theorem arbiterAutomaton_sink_unaccepting
    (w : (hoappTheory arbiterContext).Word) (ρ : ℕ → Fin 6)
    (haccRun : arbiterAutomaton.AcceptingRun w ρ) (i : ℕ) :
    arbiterAutomaton.src (ρ i) ≠ 2 := by
  rcases (ObligationAutomaton.acceptingRun_iff _ _ _).mp haccRun with ⟨hrun, hacc⟩
  intro h2
  have hstay : ∀ k : ℕ, ρ (i + k) = 5 := by
    intro k
    induction k with
    | zero => exact arbiter_edge_eq_five_of_src_two (by simpa using h2)
    | succ k ih =>
      have hc := hrun.consecutive (i + k)
      rw [ih] at hc
      have hsrc : arbiterAutomaton.src (ρ (i + (k + 1))) = 2 := by
        simpa [Nat.add_assoc, arbiterAutomaton] using hc.symm
      exact arbiter_edge_eq_five_of_src_two hsrc
  have hinf := (EmersonLei.satisfies_buchi_iff _).mp hacc
  have hfreq := Nat.frequently_atTop_iff_infinite.mpr hinf
  rcases (Filter.frequently_atTop.mp hfreq) i with ⟨j, hji, hj⟩
  rw [ObligationAutomaton.mem_accTrace_iff] at hj
  have heq : j = i + (j - i) := (Nat.add_sub_cancel' hji).symm
  rw [heq, hstay (j - i)] at hj
  simp [arbiterAutomaton] at hj

/-- **Non-emptiness and joint non-vacuity witness for the simple arbiter (`main.tex:1185-1193`):**
The periodic 3-step strategy cycling `s₀ --(x=0, y=1)--> s₁ --(x=1, dec=true)--> s₁ --(x=0,
dec=false)--> s₀` is an accepting run of `arbiterAutomaton`. -/
theorem arbiterAutomaton_nonempty :
    ∃ w : (hoappTheory arbiterContext).Word, w ∈ arbiterAutomaton.language := by
  let valAt : Fin 3 → HOAppValuation arbiterContext
    | ⟨0, _⟩, ⟨0, _⟩ => (0 : ℤ)
    | ⟨0, _⟩, ⟨1, _⟩ => (1 : ℤ)
    | ⟨0, _⟩, ⟨2, _⟩ => false
    | ⟨0, _⟩, ⟨3, _⟩ => false
    | ⟨1, _⟩, ⟨0, _⟩ => (1 : ℤ)
    | ⟨1, _⟩, ⟨1, _⟩ => (1 : ℤ)
    | ⟨1, _⟩, ⟨2, _⟩ => true
    | ⟨1, _⟩, ⟨3, _⟩ => false
    | ⟨2, _⟩, ⟨0, _⟩ => (0 : ℤ)
    | ⟨2, _⟩, ⟨1, _⟩ => (1 : ℤ)
    | ⟨2, _⟩, ⟨2, _⟩ => false
    | ⟨2, _⟩, ⟨3, _⟩ => false
  let edgeAt : Fin 3 → Fin 6
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 3
    | ⟨2, _⟩ => 2
  let w : (hoappTheory arbiterContext).Word :=
    ⟨fun i ↦ valAt ⟨i % 3, Nat.mod_lt i (by decide)⟩⟩
  let ρ : ℕ → Fin 6 := fun i ↦ edgeAt ⟨i % 3, Nat.mod_lt i (by decide)⟩
  have hw_eq : ∀ (k : ℕ) (r : Fin 3), k % 3 = r.1 → w k = valAt r := by
    intro k r hr
    change valAt ⟨k % 3, Nat.mod_lt k (by decide)⟩ = valAt r
    congr 1
    exact Fin.ext hr
  let x0 : (hoappTheory arbiterContext).Var := (0 : Fin 4)
  refine ⟨w, (ObligationAutomaton.mem_language_iff _ _).mpr
    ⟨ρ, (ObligationAutomaton.acceptingRun_iff _ _ _).mpr ⟨?_, ?_⟩⟩⟩
  · refine ⟨Set.mem_singleton _, ?_, ?_, ?_⟩
    · intro i
      have hm : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
      rcases hm with h0 | h1 | h2
      · have hnext : (i + 1) % 3 = 1 := by omega
        simp [ρ, h0, hnext, edgeAt, arbiterAutomaton]
      · have hnext : (i + 1) % 3 = 2 := by omega
        simp [ρ, h1, hnext, edgeAt, arbiterAutomaton]
      · have hnext : (i + 1) % 3 = 0 := by omega
        simp [ρ, h2, hnext, edgeAt, arbiterAutomaton]
    · intro i
      have hm : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
      rcases hm with h0 | h1 | h2
      · have hρi : ρ i = 0 := by simp [ρ, h0, edgeAt]
        have hwi : w i = valAt 0 := hw_eq i 0 h0
        rw [hρi, hwi]
        change arbGuard01.eval (valAt 0) = true
        simp [arbGuard01, TypedExpr.eval, evalVal, evalTestVal, evalCmpReal, HOAppVal.asReal,
          HOAppVal.ofDom, arbiterContext, valAt]
        rfl
      · have hρi : ρ i = 3 := by simp [ρ, h1, edgeAt]
        have hwi : w i = valAt 1 := hw_eq i 1 h1
        rw [hρi, hwi]
        change arbGuard11Dec.eval (valAt 1) = true
        simp [arbGuard11Dec, TypedExpr.eval, evalVal, HOAppVal.ofDom, arbiterContext, valAt]
        rfl
      · have hρi : ρ i = 2 := by simp [ρ, h2, edgeAt]
        have hwi : w i = valAt 2 := hw_eq i 2 h2
        rw [hρi, hwi]
        change arbGuard10.eval (valAt 2) = true
        simp [arbGuard10, TypedExpr.eval, evalVal, HOAppVal.ofDom, arbiterContext, valAt]
        rfl
    · intro i
      have hm : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
      rcases hm with h0 | h1 | h2
      · have hnext : (i + 1) % 3 = 1 := by omega
        have hρi : ρ i = 0 := by simp [ρ, h0, edgeAt]
        have hwi : w i = valAt 0 := hw_eq i 0 h0
        have hwi1 : w (i + 1) = valAt 1 := hw_eq (i + 1) 1 hnext
        rw [hρi, hwi, hwi1]
        refine (Obligation.satisfies_singleton (T := hoappTheory arbiterContext)
          (x := x0) (t := arbY) (valAt 0) (valAt 1)).mpr ?_
        change (1 : ℤ) = arbY.eval (valAt 0)
        simp [arbY, TypedExpr.eval, evalVal, HOAppVal.ofDom, arbiterContext, valAt]
      · have hnext : (i + 1) % 3 = 2 := by omega
        have hρi : ρ i = 3 := by simp [ρ, h1, edgeAt]
        have hwi : w i = valAt 1 := hw_eq i 1 h1
        have hwi1 : w (i + 1) = valAt 2 := hw_eq (i + 1) 2 hnext
        rw [hρi, hwi, hwi1]
        refine (Obligation.satisfies_singleton (T := hoappTheory arbiterContext)
          (x := x0) (t := arbXMinusOne) (valAt 1) (valAt 2)).mpr ?_
        change (0 : ℤ) = arbXMinusOne.eval (valAt 1)
        simp [arbXMinusOne, TypedExpr.eval, evalVal, evalArithInt, HOAppVal.ofDom,
          arbiterContext, valAt]
      · have hnext : (i + 1) % 3 = 0 := by omega
        have hρi : ρ i = 2 := by simp [ρ, h2, edgeAt]
        have hwi : w i = valAt 2 := hw_eq i 2 h2
        have hwi1 : w (i + 1) = valAt 0 := hw_eq (i + 1) 0 hnext
        rw [hρi, hwi, hwi1]
        refine (Obligation.satisfies_singleton (T := hoappTheory arbiterContext)
          (x := x0) (t := arbX) (valAt 2) (valAt 0)).mpr ?_
        change (0 : ℤ) = arbX.eval (valAt 2)
        simp [arbX, TypedExpr.eval, evalVal, HOAppVal.ofDom, arbiterContext, valAt]
  · change EmersonLei.buchi.Satisfies (arbiterAutomaton.accTrace ρ)
    rw [EmersonLei.satisfies_buchi_iff, ← Nat.frequently_atTop_iff_infinite,
      Filter.frequently_atTop]
    intro N
    refine ⟨3 * N, by omega, ?_⟩
    rw [ObligationAutomaton.mem_accTrace_iff]
    have h0 : (3 * N) % 3 = 0 := Nat.mul_mod_right 3 N
    have hρ0 : ρ (3 * N) = 0 := by simp [ρ, h0, edgeAt]
    rw [hρ0]
    exact Or.inl rfl

/-- Two-state symbolic Büchi automaton checking a well-typed Boolean state predicate `p` at
step `0` (used to instantiate `assume`/`guarantee` with concrete non-trivial LTL formulas). -/
private noncomputable def initPredBuchi {n : ℕ} {Γ : Fin n → DataType}
    (p : TypedExpr Γ .bool) :
    ObligationAutomaton (hoappTheory Γ) (Fin 2) (Fin 2) 1 where
  src
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
  tgt _ := 1
  guard
    | ⟨0, _⟩ => p
    | ⟨1, _⟩ => (hoappTheory Γ).topPred
  obl _ := Obligation.empty
  initial := {0}
  accSet _ := {1}
  acc := EmersonLei.buchi

private theorem initPredBuchi_language {n : ℕ} {Γ : Fin n → DataType}
    (p : TypedExpr Γ .bool) :
    (initPredBuchi p).language = ltlLanguage Γ p.expr := by
  apply ωLanguage.mem_ext
  intro w
  rw [ObligationAutomaton.mem_language_iff]
  let w' : ωSequence (HOAppValuation Γ) := w
  change (∃ ρ, (initPredBuchi p).AcceptingRun w ρ) ↔ evalLTL Γ p.expr w'
  rw [evalLTL_of_hasType_bool p.typed]
  constructor
  · rintro ⟨ρ, haccRun⟩
    have hrun := ((ObligationAutomaton.acceptingRun_iff _ _ _).mp haccRun).1
    have hρ0 : ρ 0 = 0 := by
      have hinit := hrun.init
      rcases h : ρ 0 with ⟨v, hv⟩
      match v, hv with
      | 0, _ => rfl
      | 1, _ => rw [h] at hinit; simp [initPredBuchi] at hinit
    have hg0 := hrun.guard_sat 0
    rw [hρ0] at hg0
    change p.eval (w' 0) = true at hg0
    rcases valHasType_bool_iff.mp (hasType_sound p.typed (w' 0)) with ⟨b, hb⟩
    simp only [TypedExpr.eval, hb] at hg0
    have hbtrue : b = true := hg0
    rw [hb, hbtrue]
  · intro hval
    let ρ : ℕ → Fin 2 := fun i ↦ if i = 0 then 0 else 1
    refine ⟨ρ, (ObligationAutomaton.acceptingRun_iff _ _ _).mpr ⟨?_, ?_⟩⟩
    · refine ⟨Set.mem_singleton _, ?_, ?_, ?_⟩
      · intro i
        simp [ρ, initPredBuchi]
      · intro i
        by_cases hi : i = 0
        · subst hi
          change p.eval (w' 0) = true
          simp only [TypedExpr.eval, hval]
          rfl
        · simp only [ρ, hi, ↓reduceIte]
          exact (hoappTheory Γ).evalPred_top (w i)
      · intro i
        exact Obligation.satisfies_empty (w i) (w (i + 1))
    · change EmersonLei.buchi.Satisfies ((initPredBuchi p).accTrace ρ)
      rw [EmersonLei.satisfies_buchi_iff, ← Nat.frequently_atTop_iff_infinite,
        Filter.frequently_atTop]
      intro N
      refine ⟨N + 1, by omega, ?_⟩
      rw [ObligationAutomaton.mem_accTrace_iff]
      simp [ρ, initPredBuchi]

/-- **Joint non-vacuity witness for `hoapp_assume_guarantee_language`:** Instantiating the
assume-guarantee construction on `arbiterAutomaton` with non-trivial assumption `α := (y > 0)`
and guarantee `φ := (x = 0)` satisfies every hypothesis of `hoapp_assume_guarantee_language` and
accepts a concrete word from `arbiterAutomaton.language`. -/
theorem hoapp_assume_guarantee_nonvacuous :
    let α : HOAppExpr := .cmp .gt (.var 1) (.litInt 0)
    let φ : HOAppExpr := .test .eq (.var 0) (.litInt 0)
    ∃ (B_neg_alpha B_phi : ObligationAutomaton (hoappTheory arbiterContext) (Fin 2) (Fin 2) 1),
      B_neg_alpha.acc.IsPositiveInf ∧ B_phi.acc.IsPositiveInf ∧
      B_neg_alpha.language = (ltlLanguage arbiterContext α)ᶜ ∧
      B_phi.language = ltlLanguage arbiterContext φ ∧
      (B_neg_alpha.sum (arbiterAutomaton.prod B_phi)).language =
        (ltlLanguage arbiterContext α)ᶜ ⊔
          (arbiterAutomaton.language ⊓ ltlLanguage arbiterContext φ) ∧
      ∃ w, w ∈ (B_neg_alpha.sum (arbiterAutomaton.prod B_phi)).language := by
  intro α φ
  let pNegα : TypedExpr arbiterContext .bool :=
    ⟨.not α, HasType.not
      (HasType.cmp arbY.typed arbZero.typed hoappType_int_le_real hoappType_int_le_real)
      hoappType_bool_le_ltl⟩
  let pφ : TypedExpr arbiterContext .bool :=
    ⟨φ, HasType.testNum arbX.typed arbZero.typed hoappType_int_le_real hoappType_int_le_real⟩
  refine ⟨initPredBuchi pNegα, initPredBuchi pφ,
    EmersonLei.isPositiveInf_buchi, EmersonLei.isPositiveInf_buchi, ?_, ?_, ?_, ?_⟩
  · rw [initPredBuchi_language]
    apply ωLanguage.mem_ext
    intro w
    rfl
  · exact initPredBuchi_language pφ
  · exact hoapp_assume_guarantee_language arbiterAutomaton
      (initPredBuchi pNegα) (initPredBuchi pφ) α φ
      EmersonLei.isPositiveInf_buchi EmersonLei.isPositiveInf_buchi
      (by rw [initPredBuchi_language]; apply ωLanguage.mem_ext; intro w; rfl)
      (initPredBuchi_language pφ)
  · rcases arbiterAutomaton_nonempty with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    rw [hoapp_assume_guarantee_language arbiterAutomaton
      (initPredBuchi pNegα) (initPredBuchi pφ) α φ
      EmersonLei.isPositiveInf_buchi EmersonLei.isPositiveInf_buchi
      (by rw [initPredBuchi_language]; apply ωLanguage.mem_ext; intro w; rfl)
      (initPredBuchi_language pφ)]
    by_cases hαw : w ∈ ltlLanguage arbiterContext α
    · right
      refine ⟨hw, ?_⟩
      rcases (ObligationAutomaton.mem_language_iff _ _).mp hw with ⟨ρ, haccRun⟩
      have hrun := ((ObligationAutomaton.acceptingRun_iff _ _ _).mp haccRun).1
      have hinit := hrun.init
      have hg0 := hrun.guard_sat 0
      have hno2 := arbiterAutomaton_sink_unaccepting w ρ haccRun 1
      have hρ0 : ρ 0 = 0 := by
        rcases h : ρ 0 with ⟨v, hv⟩
        match v, hv with
        | 0, _ => rfl
        | 1, _ =>
          have hcons := hrun.consecutive 0
          rw [h] at hcons
          exact absurd hcons.symm hno2
        | 2, _ | 3, _ | 4, _ | 5, _ => rw [h] at hinit; simp [arbiterAutomaton] at hinit
      rw [hρ0] at hg0
      let w' : ωSequence (HOAppValuation arbiterContext) := w
      refine (evalLTL_of_hasType_bool pφ.typed w').mpr ?_
      let pα : TypedExpr arbiterContext .bool :=
        ⟨α, HasType.cmp arbY.typed arbZero.typed hoappType_int_le_real hoappType_int_le_real⟩
      have hp : pφ.eval (w' 0) = true :=
        (((hoappTheory arbiterContext).evalPred_and pφ pα (w' 0)).mp hg0).1
      rcases valHasType_bool_iff.mp (hasType_sound pφ.typed (w' 0)) with ⟨b1, hb1⟩
      simp only [TypedExpr.eval, hb1] at hp
      have hb1t : b1 = true := hp
      rw [hb1, hb1t]
    · left
      exact hαw

end Papers.arxiv_2512_02873
