module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago Lopes Soares, "A Deductive
   Verification Framework For Higher Order Programs", arXiv:2011.14044,
   https://arxiv.org/abs/2011.14044. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_14044.CoreMLSemantics

/-!
# Full Appendix E Defunctionalization Compiler, GOSPEL `post` Emission, and First-Order Semantics

Formalizes the complete defunctionalization translation scheme of Section 4.1–4.2
(`main.tex:265-374`) and Appendix E (`main.tex:644-793`) of `arXiv:2011.14044v1`:

* Strictly first-order target language `FOExpr`, `FOVal`, and `FOTopLevel` (zero lambdas, zero
  higher-order applications; closure constructors `ctor` and type-indexed `applyCall`).
* GADT-free type-indexed `ApplyTable` (`LamEntry` carrying `recName : Option String` for
  `let rec` and `postClause : FOPostFormula` for automated GOSPEL `post` emission).
* Automated GOSPEL `post` formula translation (`defuncPostChain`, `defuncGospelFormula`,
  `defaultLamPost`, `defuncGospelSpec`) compiling curried `post (g : τ) a₁ ... aₙ r` into
  chained universal formulas (`main.tex:370`) and emitting `result = K1 y x` for curried
  closure-returning lambdas (`main.tex:316`).
* Full syntax-directed compiler `defuncExprWith` / `defuncExpr`, top-level `defuncProgram`,
  declarative relation `DefuncRelWith` / `DefuncRel`, and totality/monotonicity
  (`defuncExprWith_of_hasType`, `defuncExpr_of_hasType`).

## Main definitions

* `Papers.arxiv_2011_14044.FOExpr`, `FOVal`, `FOTopLevel`, `FOPostFormula`, `LamEntry`,
  `ApplyTable`, `FOEval`: First-order target language, GOSPEL postconditions, dispatch table,
  and big-step semantics.
* `Papers.arxiv_2011_14044.defuncExprWith`, `defuncExpr`, `defuncProgram`, `DefuncRelWith`,
  `DefuncRel`: Defunctionalization compiler and declarative relation.

## Main results

* `Papers.arxiv_2011_14044.defuncExprWith_of_hasType`, `defuncExpr_of_hasType`: Compilation
  totality and `ApplyTable` monotonicity for all well-typed Appendix E terms.
-/

public section

namespace Papers.arxiv_2011_14044

/-! ### Strictly First-Order Defunctionalized Language and GOSPEL Post Formulas -/

/-- Strictly first-order target expressions (zero lambdas, zero `let rec` binders, and zero
higher-order applications; closure constructors `ctor` and type-indexed `applyCall`,
`main.tex:321-322, 658-716`). -/
inductive FOExpr : Type where
  /-- Unit literal. -/
  | unit : FOExpr
  /-- Variable reference. -/
  | var (name : String) : FOExpr
  /-- Empty list. -/
  | nil : FOExpr
  /-- Integer literal. -/
  | intLit (n : ℤ) : FOExpr
  /-- Boolean literal. -/
  | boolLit (b : Bool) : FOExpr
  /-- Floating-point literal (modeled as `ℚ`). -/
  | floatLit (q : ℚ) : FOExpr
  /-- Pair construction. -/
  | pair (e₁ e₂ : FOExpr) : FOExpr
  /-- General `n`-tuple construction. -/
  | tuple (elems : List FOExpr) : FOExpr
  /-- ADT constructor application `C (e₁, ..., eₙ)`. -/
  | adtCtor (ctorName : String) (args : List FOExpr) : FOExpr
  /-- Record construction `{ f₁ = e₁; ... }`. -/
  | record (fields : List (String × FOExpr)) : FOExpr
  /-- Record field projection `e.field`. -/
  | proj (recExpr : FOExpr) (field : String) : FOExpr
  /-- Binary operator application. -/
  | binOp (op : BinOp) (e₁ e₂ : FOExpr) : FOExpr
  /-- List cons. -/
  | cons (e₁ e₂ : FOExpr) : FOExpr
  /-- Sequencing. -/
  | seq (e₁ e₂ : FOExpr) : FOExpr
  /-- Let binding. -/
  | letIn (x : String) (e₁ e₂ : FOExpr) : FOExpr
  /-- List match. -/
  | matchList (scrut nilBranch : FOExpr) (hx hxs : String) (consBranch : FOExpr) : FOExpr
  /-- General pattern match `match scrut with | p₁ -> e₁ | ...`. -/
  | matchExpr (scrut : FOExpr) (arms : List (Pattern × FOExpr)) : FOExpr
  /-- Conditional. -/
  | ite (cond thenBranch elseBranch : FOExpr) : FOExpr
  /-- First-order continuation constructor `K_tag (fv₁, ..., fvₖ)` for arrow type `arrowTy`. -/
  | ctor (arrowTy : Ty × Ty) (tag : ℕ) (captured : List FOExpr) : FOExpr
  /-- First-order type-indexed `apply_{arrowTy} fn arg` call (`main.tex:714`). -/
  | applyCall (arrowTy : Ty × Ty) (fn arg : FOExpr) : FOExpr
  deriving Repr

instance instInhabitedFOExpr : Inhabited FOExpr := ⟨.unit⟩

/-- Strictly first-order runtime values (closures replaced by tagged algebraic data `kont`). -/
inductive FOVal : Type where
  /-- Unit value. -/
  | unit : FOVal
  /-- Integer value. -/
  | int (n : ℤ) : FOVal
  /-- Boolean value. -/
  | bool (b : Bool) : FOVal
  /-- Floating-point value (modeled as `ℚ`). -/
  | float (q : ℚ) : FOVal
  /-- List value. -/
  | list (xs : List FOVal) : FOVal
  /-- Pair value. -/
  | pair (v₁ v₂ : FOVal) : FOVal
  /-- General `n`-tuple value. -/
  | tuple (vs : List FOVal) : FOVal
  /-- ADT constructor value `C (v₁, ..., vₙ)`. -/
  | adt (ctorName : String) (fields : List FOVal) : FOVal
  /-- Record value `{ f₁ = v₁; ... }`. -/
  | record (fields : List (String × FOVal)) : FOVal
  /-- First-order continuation constructor value `K_tag (v₁, ..., vₖ)`. -/
  | kont (arrowTy : Ty × Ty) (tag : ℕ) (fields : List FOVal) : FOVal

/-- Defunctionalized first-order GOSPEL `post` formula generated alongside each `apply` entry
(`main.tex:299-317, 355-374`). -/
inductive FOPostFormula : Type where
  /-- Default trivial postcondition `true` (`main.tex:300, 308`). -/
  | true : FOPostFormula
  /-- Equality `lhs = rhs`. -/
  | eq (lhs rhs : FOExpr) : FOPostFormula
  /-- Return-value equality `result = rhs` (`main.tex:316`). -/
  | eqResult (rhs : FOExpr) : FOPostFormula
  /-- Conjunction `P ∧ Q`. -/
  | and (p q : FOPostFormula) : FOPostFormula
  /-- Implication `P → Q`. -/
  | imp (p q : FOPostFormula) : FOPostFormula
  /-- Universal quantifier `∀ x : τ. P`. -/
  | forallVar (varName : String) (varTy : Ty) (body : FOPostFormula) : FOPostFormula
  /-- Type-indexed defunctionalized `post_{arrowTy} fn arg res` predicate call
  (`main.tex:364, 370`). -/
  | postCall (arrowTy : Ty × Ty) (fn arg res : FOExpr) : FOPostFormula
  deriving Repr

/-- Entry generated by `buildApply` (`main.tex:708`) for a single defunctionalized lambda or
`let rec` site, including its automated GOSPEL `post` specification (`main.tex:299-317`). -/
structure LamEntry : Type where
  /-- Arrow type `(dom, cod)` indexing the generated `kont`, `post`, and `apply` family. -/
  arrowTy : Ty × Ty
  /-- Fresh constructor tag. -/
  tag : ℕ
  /-- Captured free-variable names in constructor field order. -/
  capturedVars : List String
  /-- Optional recursive self-reference name for `let rec` entries. -/
  recName : Option String := none
  /-- Bound parameter name. -/
  param : String
  /-- Defunctionalized first-order body. -/
  body : FOExpr
  /-- Automatically emitted GOSPEL `post` clause for this entry. -/
  postClause : FOPostFormula := .true
  deriving Repr

/-- Type-indexed registry of defunctionalized lambdas (`apply_1, apply_2, ...`). -/
abbrev ApplyTable := List LamEntry

/-- Type-indexed dispatch lookup: searches only constructors belonging to `arrowTy`
(`main.tex:321-322, 714`). -/
@[expose]
def findEntry (tbl : ApplyTable) (arrowTy : Ty × Ty) (tag : ℕ) : Option LamEntry :=
  tbl.find? (fun e ↦ decide (e.arrowTy = arrowTy ∧ e.tag = tag))

/-- Well-formedness invariant on `ApplyTable`: entry `i` carries tag `i`. -/
@[expose]
def TableWellFormed (tbl : ApplyTable) : Prop :=
  ∀ (i : ℕ) (hi : i < tbl.length), tbl[i].tag = i

/-- Empty `ApplyTable` is vacuously well-formed. -/
theorem tableWellFormed_nil : TableWellFormed [] := by
  intro i hi
  simp at hi

/-- Extending a well-formed `ApplyTable` with a fresh-tag entry preserves well-formedness. -/
theorem tableWellFormed_append_singleton {tbl : ApplyTable} {entry : LamEntry}
    (hwf : TableWellFormed tbl) (htag : entry.tag = tbl.length) :
    TableWellFormed (tbl ++ [entry]) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < tbl.length
  · rw [List.getElem_append_left hlt]
    exact hwf i hlt
  · have heq : i = tbl.length := by omega
    subst heq
    simp [htag]

/-- `findEntry` is preserved under right-extension of `ApplyTable`. -/
theorem findEntry_append_of_some {tbl ext : ApplyTable} {arrowTy : Ty × Ty} {tag : ℕ}
    {entry : LamEntry} (h : findEntry tbl arrowTy tag = some entry) :
    findEntry (tbl ++ ext) arrowTy tag = some entry := by
  unfold findEntry at h ⊢
  rw [List.find?_append, h]
  rfl

/-- Appending a fresh-tag entry makes `findEntry` resolve directly to that entry. -/
theorem findEntry_append_singleton {tbl : ApplyTable} {entry : LamEntry}
    (hwf : TableWellFormed tbl) (htag : entry.tag = tbl.length) :
    findEntry (tbl ++ [entry]) entry.arrowTy entry.tag = some entry := by
  unfold findEntry
  rw [List.find?_append]
  have hnone : tbl.find? (fun e ↦ decide (e.arrowTy = entry.arrowTy ∧ e.tag = entry.tag)) = none :=
    List.find?_eq_none.mpr (by
      intro e he
      rcases List.getElem_of_mem he with ⟨i, hi, rfl⟩
      have hti := hwf i hi
      simp only [decide_eq_true_eq, not_and]
      intro _
      omega)
  rw [hnone]
  simp

/-! ### First-Order Binary Operators, Pattern Matching, and Big-Step Semantics -/

/-- Binary operator evaluation on first-order `FOVal`, matching `evalBinOpHO`. -/
@[expose]
def evalBinOpFO : BinOp → FOVal → FOVal → Option FOVal
  | .add, .int a, .int b => some (.int (a + b))
  | .sub, .int a, .int b => some (.int (a - b))
  | .mul, .int a, .int b => some (.int (a * b))
  | .div, .int a, .int b => if b ≠ 0 then some (.int (a / b)) else none
  | .fadd, .float a, .float b => some (.float (a + b))
  | .fsub, .float a, .float b => some (.float (a - b))
  | .fmul, .float a, .float b => some (.float (a * b))
  | .fdiv, .float a, .float b => if b ≠ 0 then some (.float (a / b)) else none
  | .and, .bool a, .bool b => some (.bool (a && b))
  | .or, .bool a, .bool b => some (.bool (a || b))
  | .eq, .int a, .int b => some (.bool (decide (a = b)))
  | _, _, _ => none

/-- Exact characterization of `evalBinOpFO op v₁ v₂ = some v`. -/
theorem evalBinOpFO_eq_some_iff (op : BinOp) (v₁ v₂ v : FOVal) :
    evalBinOpFO op v₁ v₂ = some v ↔
      (op = .add ∧ ∃ a b : ℤ, v₁ = .int a ∧ v₂ = .int b ∧ v = .int (a + b)) ∨
      (op = .sub ∧ ∃ a b : ℤ, v₁ = .int a ∧ v₂ = .int b ∧ v = .int (a - b)) ∨
      (op = .mul ∧ ∃ a b : ℤ, v₁ = .int a ∧ v₂ = .int b ∧ v = .int (a * b)) ∨
      (op = .div ∧ ∃ a b : ℤ, b ≠ 0 ∧ v₁ = .int a ∧ v₂ = .int b ∧ v = .int (a / b)) ∨
      (op = .fadd ∧ ∃ a b : ℚ, v₁ = .float a ∧ v₂ = .float b ∧ v = .float (a + b)) ∨
      (op = .fsub ∧ ∃ a b : ℚ, v₁ = .float a ∧ v₂ = .float b ∧ v = .float (a - b)) ∨
      (op = .fmul ∧ ∃ a b : ℚ, v₁ = .float a ∧ v₂ = .float b ∧ v = .float (a * b)) ∨
      (op = .fdiv ∧ ∃ a b : ℚ, b ≠ 0 ∧ v₁ = .float a ∧ v₂ = .float b ∧ v = .float (a / b)) ∨
      (op = .and ∧ ∃ a b : Bool, v₁ = .bool a ∧ v₂ = .bool b ∧ v = .bool (a && b)) ∨
      (op = .or ∧ ∃ a b : Bool, v₁ = .bool a ∧ v₂ = .bool b ∧ v = .bool (a || b)) ∨
      (op = .eq ∧ ∃ a b : ℤ, v₁ = .int a ∧ v₂ = .int b ∧ v = .bool (decide (a = b))) := by
  constructor
  · intro h
    cases op <;> cases v₁ <;> cases v₂ <;> simp only [evalBinOpFO, reduceCtorEq] at h
    · cases h; exact Or.inl ⟨rfl, _, _, rfl, rfl, rfl⟩
    · cases h; exact Or.inr (Or.inl ⟨rfl, _, _, rfl, rfl, rfl⟩)
    · cases h; exact Or.inr (Or.inr (Or.inl ⟨rfl, _, _, rfl, rfl, rfl⟩))
    · split_ifs at h with hne; cases h
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, _, _, hne, rfl, rfl, rfl⟩)))
    · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, _, _, rfl, rfl, rfl⟩))))
    · cases h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, _, _, rfl, rfl, rfl⟩)))))
    · cases h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, _, _, rfl, rfl, rfl⟩))))))
    · split_ifs at h with hne; cases h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨rfl, _, _, hne, rfl, rfl, rfl⟩)))))))
    · cases h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨rfl, _, _, rfl, rfl, rfl⟩))))))))
    · cases h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨rfl, _, _, rfl, rfl, rfl⟩)))))))))
    · cases h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, _, _, rfl, rfl, rfl⟩)))))))))
  · rintro (
      ⟨rfl, a, b, rfl, rfl, rfl⟩ | ⟨rfl, a, b, rfl, rfl, rfl⟩ | ⟨rfl, a, b, rfl, rfl, rfl⟩ |
      ⟨rfl, a, b, hne, rfl, rfl, rfl⟩ | ⟨rfl, a, b, rfl, rfl, rfl⟩ |
      ⟨rfl, a, b, rfl, rfl, rfl⟩ | ⟨rfl, a, b, rfl, rfl, rfl⟩ |
      ⟨rfl, a, b, hne, rfl, rfl, rfl⟩ | ⟨rfl, a, b, rfl, rfl, rfl⟩ |
      ⟨rfl, a, b, rfl, rfl, rfl⟩ | ⟨rfl, a, b, rfl, rfl, rfl⟩) <;>
      simp [evalBinOpFO, *]

/-- Equation lemma for `evalBinOpFO .div` on non-zero integer divisor. -/
theorem evalBinOpFO_div {a b : ℤ} (hne : b ≠ 0) :
    evalBinOpFO .div (.int a) (.int b) = some (.int (a / b)) := by simp [evalBinOpFO, hne]

/-- Equation lemma for `evalBinOpFO .fdiv` on non-zero rational divisor. -/
theorem evalBinOpFO_fdiv {a b : ℚ} (hne : b ≠ 0) :
    evalBinOpFO .fdiv (.float a) (.float b) = some (.float (a / b)) := by simp [evalBinOpFO, hne]

mutual
  /-- Computable pattern matching on first-order runtime values. -/
  @[expose]
  def matchPatternFO : Pattern → FOVal → Option (List (String × FOVal))
    | .unit, .unit => some []
    | .wildcard, _ => some []
    | .var x _, v => some [(x, v)]
    | .intLit n, .int m => if n = m then some [] else none
    | .boolLit b, .bool c => if b = c then some [] else none
    | .floatLit q, .float r => if q = r then some [] else none
    | .nil, .list [] => some []
    | .cons p₁ p₂, .list (hd :: tl) =>
        match matchPatternFO p₁ hd, matchPatternFO p₂ (.list tl) with
        | some b₁, some b₂ => some (b₁ ++ b₂)
        | _, _ => none
    | .tuple [p₁, p₂], .pair v₁ v₂ =>
        match matchPatternFO p₁ v₁, matchPatternFO p₂ v₂ with
        | some b₁, some b₂ => some (b₁ ++ b₂)
        | _, _ => none
    | .tuple ps, .tuple vs => matchPatternFOList ps vs
    | .ctor c _ ps, .adt c' vs =>
        if c = c' then matchPatternFOList ps vs else none
    | _, _ => none

  /-- Pointwise first-order pattern matching. -/
  @[expose]
  def matchPatternFOList : List Pattern → List FOVal → Option (List (String × FOVal))
    | [], [] => some []
    | p :: ps, v :: vs =>
        match matchPatternFO p v, matchPatternFOList ps vs with
        | some b, some bs => some (b ++ bs)
        | _, _ => none
    | _, _ => none
end

/-- Runtime body environment constructed by `apply_{arrowTy}` for a `LamEntry`: binds `param` to
`vArg`, optionally binds `fn` to the closure itself (`let rec`), and appends captured fields. -/
@[expose]
def LamEntry.callEnv (entry : LamEntry) (arrowTy : Ty × Ty) (tag : ℕ)
    (fields : List FOVal) (vArg : FOVal) : List (String × FOVal) :=
  match entry.recName with
  | none => (entry.param, vArg) :: entry.capturedVars.zip fields
  | some fn =>
      (entry.param, vArg) :: (fn, .kont arrowTy tag fields) :: entry.capturedVars.zip fields

/-- Equation lemma for `LamEntry.callEnv` on non-recursive closures. -/
theorem LamEntry.callEnv_none {entry : LamEntry} {arrowTy : Ty × Ty} {tag : ℕ}
    {fields : List FOVal} {vArg : FOVal} (h : entry.recName = none) :
    entry.callEnv arrowTy tag fields vArg =
      (entry.param, vArg) :: entry.capturedVars.zip fields := by
  simp [LamEntry.callEnv, h]

/-- Equation lemma for `LamEntry.callEnv` on recursive `let rec` closures. -/
theorem LamEntry.callEnv_some {entry : LamEntry} {arrowTy : Ty × Ty} {tag : ℕ}
    {fields : List FOVal} {vArg : FOVal} {fn : String} (h : entry.recName = some fn) :
    entry.callEnv arrowTy tag fields vArg =
      (entry.param, vArg) :: (fn, .kont arrowTy tag fields) :: entry.capturedVars.zip fields := by
  simp [LamEntry.callEnv, h]

mutual
  /-- First-order big-step operational semantics `FOEval tbl env e v`. -/
  inductive FOEval (tbl : ApplyTable) : List (String × FOVal) → FOExpr → FOVal → Prop where
    /-- Unit literal. -/
    | unit (env : List (String × FOVal)) : FOEval tbl env .unit .unit
    /-- Variable lookup. -/
    | var {env : List (String × FOVal)} {x : String} {v : FOVal}
        (h : lookupEnv env x = some v) : FOEval tbl env (.var x) v
    /-- Empty list. -/
    | nil (env : List (String × FOVal)) : FOEval tbl env .nil (.list [])
    /-- Integer literal. -/
    | intLit (env : List (String × FOVal)) (n : ℤ) : FOEval tbl env (.intLit n) (.int n)
    /-- Boolean literal. -/
    | boolLit (env : List (String × FOVal)) (b : Bool) : FOEval tbl env (.boolLit b) (.bool b)
    /-- Floating-point literal. -/
    | floatLit (env : List (String × FOVal)) (q : ℚ) : FOEval tbl env (.floatLit q) (.float q)
    /-- Pair construction. -/
    | pair {env : List (String × FOVal)} {e₁ e₂ : FOExpr} {v₁ v₂ : FOVal}
        (h₁ : FOEval tbl env e₁ v₁) (h₂ : FOEval tbl env e₂ v₂) :
        FOEval tbl env (.pair e₁ e₂) (.pair v₁ v₂)
    /-- General `n`-tuple construction. -/
    | tuple {env : List (String × FOVal)} {es : List FOExpr} {vs : List FOVal}
        (hes : FOEvalList tbl env es vs) : FOEval tbl env (.tuple es) (.tuple vs)
    /-- ADT constructor evaluation. -/
    | adtCtor {env : List (String × FOVal)} {c : String} {es : List FOExpr} {vs : List FOVal}
        (hes : FOEvalList tbl env es vs) : FOEval tbl env (.adtCtor c es) (.adt c vs)
    /-- Record construction evaluation. -/
    | record {env : List (String × FOVal)} {fields : List (String × FOExpr)} {fvals : List FOVal}
        (hes : FOEvalList tbl env (fields.map Prod.snd) fvals) :
        FOEval tbl env (.record fields) (.record ((fields.map Prod.fst).zip fvals))
    /-- Record field projection evaluation. -/
    | proj {env : List (String × FOVal)} {e : FOExpr} {field : String}
        {rfields : List (String × FOVal)} {v : FOVal}
        (he : FOEval tbl env e (.record rfields))
        (hf : lookupEnv rfields field = some v) :
        FOEval tbl env (.proj e field) v
    /-- Binary operator evaluation. -/
    | binOp {env : List (String × FOVal)} {op : BinOp} {e₁ e₂ : FOExpr} {v₁ v₂ v : FOVal}
        (h₁ : FOEval tbl env e₁ v₁) (h₂ : FOEval tbl env e₂ v₂)
        (hop : evalBinOpFO op v₁ v₂ = some v) :
        FOEval tbl env (.binOp op e₁ e₂) v
    /-- List cons. -/
    | cons {env : List (String × FOVal)} {e₁ e₂ : FOExpr} {hd : FOVal} {tl : List FOVal}
        (h₁ : FOEval tbl env e₁ hd) (h₂ : FOEval tbl env e₂ (.list tl)) :
        FOEval tbl env (.cons e₁ e₂) (.list (hd :: tl))
    /-- Sequencing. -/
    | seq {env : List (String × FOVal)} {e₁ e₂ : FOExpr} {v₁ v₂ : FOVal}
        (h₁ : FOEval tbl env e₁ v₁) (h₂ : FOEval tbl env e₂ v₂) :
        FOEval tbl env (.seq e₁ e₂) v₂
    /-- Let binding. -/
    | letIn {env : List (String × FOVal)} {x : String} {e₁ e₂ : FOExpr} {v₁ v₂ : FOVal}
        (h₁ : FOEval tbl env e₁ v₁) (h₂ : FOEval tbl ((x, v₁) :: env) e₂ v₂) :
        FOEval tbl env (.letIn x e₁ e₂) v₂
    /-- Pattern match on empty list. -/
    | matchNil {env : List (String × FOVal)} {s nb cb : FOExpr} {hx hxs : String} {v : FOVal}
        (hs : FOEval tbl env s (.list [])) (hn : FOEval tbl env nb v) :
        FOEval tbl env (.matchList s nb hx hxs cb) v
    /-- Pattern match on cons list. -/
    | matchCons {env : List (String × FOVal)} {s nb cb : FOExpr} {hx hxs : String}
        {hd v : FOVal} {tl : List FOVal}
        (hs : FOEval tbl env s (.list (hd :: tl)))
        (hc : FOEval tbl ((hxs, .list tl) :: (hx, hd) :: env) cb v) :
        FOEval tbl env (.matchList s nb hx hxs cb) v
    /-- General pattern match evaluation. -/
    | matchExpr {env : List (String × FOVal)} {scrut : FOExpr}
        {arms : List (Pattern × FOExpr)} {sv v : FOVal}
        (hs : FOEval tbl env scrut sv)
        (harms : FOEvalMatchArms tbl env arms sv v) :
        FOEval tbl env (.matchExpr scrut arms) v
    /-- Conditional true branch. -/
    | iteTrue {env : List (String × FOVal)} {c t f : FOExpr} {v : FOVal}
        (hc : FOEval tbl env c (.bool true)) (ht : FOEval tbl env t v) :
        FOEval tbl env (.ite c t f) v
    /-- Conditional false branch. -/
    | iteFalse {env : List (String × FOVal)} {c t f : FOExpr} {v : FOVal}
        (hc : FOEval tbl env c (.bool false)) (hf : FOEval tbl env f v) :
        FOEval tbl env (.ite c t f) v
    /-- Closure constructor evaluation. -/
    | ctor {env : List (String × FOVal)} {arrowTy : Ty × Ty} {tag : ℕ}
        {args : List FOExpr} {fields : List FOVal}
        (hargs : FOEvalList tbl env args fields) :
        FOEval tbl env (.ctor arrowTy tag args) (.kont arrowTy tag fields)
    /-- First-order type-indexed `apply_{arrowTy}` dispatch. -/
    | applyCall {env : List (String × FOVal)} {arrowTy : Ty × Ty} {fn arg : FOExpr}
        {tag : ℕ} {fields : List FOVal} {vArg v : FOVal} {entry : LamEntry}
        (hfn : FOEval tbl env fn (.kont arrowTy tag fields))
        (harg : FOEval tbl env arg vArg)
        (hfind : findEntry tbl arrowTy tag = some entry)
        (hlen : entry.capturedVars.length = fields.length)
        (hbody : FOEval tbl (entry.callEnv arrowTy tag fields vArg) entry.body v) :
        FOEval tbl env (.applyCall arrowTy fn arg) v

  /-- Pointwise first-order evaluation of an expression list. -/
  inductive FOEvalList (tbl : ApplyTable) :
      List (String × FOVal) → List FOExpr → List FOVal → Prop where
    /-- Empty argument list. -/
    | nil (env : List (String × FOVal)) : FOEvalList tbl env [] []
    /-- Cons argument list. -/
    | cons {env : List (String × FOVal)} {e : FOExpr} {es : List FOExpr}
        {v : FOVal} {vs : List FOVal}
        (he : FOEval tbl env e v) (hes : FOEvalList tbl env es vs) :
        FOEvalList tbl env (e :: es) (v :: vs)

  /-- First-match big-step evaluation of first-order pattern-match arms. -/
  inductive FOEvalMatchArms (tbl : ApplyTable) :
      List (String × FOVal) → List (Pattern × FOExpr) → FOVal → FOVal → Prop where
    /-- Matching head arm. -/
    | matchHit {env : List (String × FOVal)} {p : Pattern} {rhs : FOExpr}
        {arms : List (Pattern × FOExpr)} {sv v : FOVal} {binds : List (String × FOVal)}
        (hpat : matchPatternFO p sv = some binds)
        (hrhs : FOEval tbl (pushEnvMany env binds) rhs v) :
        FOEvalMatchArms tbl env ((p, rhs) :: arms) sv v
    /-- Non-matching head arm falling through to tail. -/
    | matchMiss {env : List (String × FOVal)} {p : Pattern} {rhs : FOExpr}
        {arms : List (Pattern × FOExpr)} {sv v : FOVal}
        (hpat : matchPatternFO p sv = none)
        (hrest : FOEvalMatchArms tbl env arms sv v) :
        FOEvalMatchArms tbl env ((p, rhs) :: arms) sv v
end

/-! ### Automated GOSPEL `post` Meta-Predicate Translation (`main.tex:299-317, 345-374`) -/

mutual
  /-- Translates a pure specification expression inside a GOSPEL formula to `FOExpr`. -/
  @[expose]
  def specExprToFO : Expr → FOExpr
    | .unit => .unit
    | .var x => .var x
    | .nil _ => .nil
    | .intLit n => .intLit n
    | .boolLit b => .boolLit b
    | .floatLit q => .floatLit q
    | .pair e₁ e₂ => .pair (specExprToFO e₁) (specExprToFO e₂)
    | .tuple es => .tuple (specExprListToFO es)
    | .adtCtor c _ es => .adtCtor c (specExprListToFO es)
    | .record _ _ fs => .record (specFieldListToFO fs)
    | .proj e f => .proj (specExprToFO e) f
    | .binOp op e₁ e₂ => .binOp op (specExprToFO e₁) (specExprToFO e₂)
    | .cons e₁ e₂ => .cons (specExprToFO e₁) (specExprToFO e₂)
    | .seq e₁ e₂ => .seq (specExprToFO e₁) (specExprToFO e₂)
    | .letIn x _ e₁ e₂ => .letIn x (specExprToFO e₁) (specExprToFO e₂)
    | .matchList s nb hx hxs cb =>
        .matchList (specExprToFO s) (specExprToFO nb) hx hxs (specExprToFO cb)
    | .matchExpr s arms => .matchExpr (specExprToFO s) (specArmsToFO arms)
    | .ite c t f => .ite (specExprToFO c) (specExprToFO t) (specExprToFO f)
    | .letRec _ _ _ _ _ _ | .lam _ _ _ _ | .lamAnnot _ _ _ _ _ | .app _ _ => .unit

  /-- Pointwise GOSPEL expression-list translation. -/
  @[expose]
  def specExprListToFO : List Expr → List FOExpr
    | [] => []
    | e :: es => specExprToFO e :: specExprListToFO es

  /-- Pointwise GOSPEL record-field translation. -/
  @[expose]
  def specFieldListToFO : List (String × Expr) → List (String × FOExpr)
    | [] => []
    | (f, e) :: fs => (f, specExprToFO e) :: specFieldListToFO fs

  /-- Pointwise GOSPEL match-arm translation. -/
  @[expose]
  def specArmsToFO : List (Pattern × Expr) → List (Pattern × FOExpr)
    | [] => []
    | (p, rhs) :: arms => (p, specExprToFO rhs) :: specArmsToFO arms
end

/-- Base-10 digits of a natural number in reverse order (for kernel-reducible binder names). -/
@[expose]
def natDigitsRevAux : ℕ → ℕ → List Char
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n => Char.ofNat ('0'.toNat + n % 10) :: natDigitsRevAux fuel (n / 10)

/-- Fresh binder name `var<idx>` emitted by `defuncPostChain`. -/
@[expose]
def postVarName (idx : ℕ) : String :=
  if idx = 0 then "var0"
  else String.ofList ("var".toList ++ (natDigitsRevAux (idx + 1) idx).reverse)

/-- Equation lemma for `postVarName 0`. -/
@[simp]
theorem postVarName_zero : postVarName 0 = "var0" := rfl

/-- Expands `post (fn : fnTy) a₁ ... aₙ res` into chained type-indexed `postCall` implications
(`∀ var₀ : τ₂, post_{(τ₁, τ₂)} fn a₁ var₀ → ...`, `main.tex:361-373`). -/
@[expose]
def defuncPostChain (freshIdx : ℕ) :
    FOExpr → Ty → List FOExpr → FOExpr → Option FOPostFormula
  | _, _, [], _ => none
  | fn, .arrow τ₁ τ₂, [arg], res => some (.postCall (τ₁, τ₂) fn arg res)
  | fn, .arrow τ₁ τ₂, arg :: args, res =>
      let vName := postVarName freshIdx
      match defuncPostChain (freshIdx + 1) (.var vName) τ₂ args res with
      | some rest =>
          some (.forallVar vName τ₂ (.imp (.postCall (τ₁, τ₂) fn arg (.var vName)) rest))
      | none => none
  | _, _, _ :: _, _ => none

/-- Translates a source `GospelFormula` into a first-order `FOPostFormula`. -/
@[expose]
def defuncGospelFormula (Δ : TypeEnv) : GospelFormula → FOPostFormula
  | .true => .true
  | .eq lhs rhs => .eq (specExprToFO lhs) (specExprToFO rhs)
  | .eqResult rhs => .eqResult (specExprToFO rhs)
  | .and p q => .and (defuncGospelFormula Δ p) (defuncGospelFormula Δ q)
  | .imp p q => .imp (defuncGospelFormula Δ p) (defuncGospelFormula Δ q)
  | .forallVar x τ body => .forallVar x (Δ.resolveTy τ) (defuncGospelFormula Δ body)
  | .postApp fn fnTy args res =>
      (defuncPostChain 0 (specExprToFO fn) (Δ.resolveTy fnTy)
        (args.map specExprToFO) (specExprToFO res)).getD .true

/-- Equation lemma for `defuncPostChain` on a single argument. -/
theorem defuncPostChain_one (idx : ℕ) (fn : FOExpr) (τ₁ τ₂ : Ty) (arg res : FOExpr) :
    defuncPostChain idx fn (.arrow τ₁ τ₂) [arg] res =
      some (.postCall (τ₁, τ₂) fn arg res) := rfl

/-- Equation lemma for `defuncPostChain` on two or more arguments. -/
theorem defuncPostChain_cons (idx : ℕ) (fn : FOExpr) (τ₁ τ₂ : Ty) (a₁ a₂ : FOExpr)
    (rest : List FOExpr) (res : FOExpr) :
    defuncPostChain idx fn (.arrow τ₁ τ₂) (a₁ :: a₂ :: rest) res =
      match defuncPostChain (idx + 1) (.var (postVarName idx)) τ₂ (a₂ :: rest) res with
      | some f =>
          some (.forallVar (postVarName idx) τ₂
            (.imp (.postCall (τ₁, τ₂) fn a₁ (.var (postVarName idx))) f))
      | none => none := rfl

/-- Equation lemma for `defuncGospelFormula` on `postApp`. -/
theorem defuncGospelFormula_postApp (Δ : TypeEnv) (fn : Expr) (fnTy : Ty) (args : List Expr)
    (res : Expr) :
    defuncGospelFormula Δ (.postApp fn fnTy args res) =
      (defuncPostChain 0 (specExprToFO fn) (Δ.resolveTy fnTy)
        (args.map specExprToFO) (specExprToFO res)).getD .true := rfl

/-- Automatically emits the `post` predicate body for an unannotated lambda (`main.tex:299-317`):
`result = K_tag (fvs...)` when returning a closure constructor, and `true` otherwise. -/
@[expose]
def defaultLamPost : FOExpr → FOPostFormula
  | .ctor arrowTy tag args => .eqResult (.ctor arrowTy tag args)
  | _ => .true

/-- Translates a `GospelSpec` attached to a lambda or `let` definition, falling back to
`defaultLamPost` when no explicit `ensures` clause is given. -/
@[expose]
def defuncGospelSpec (Δ : TypeEnv) (sp : GospelSpec) (foBody : FOExpr) : FOPostFormula :=
  match sp with
  | .mk _ [] => defaultLamPost foBody
  | .mk _ (f :: fs) =>
      fs.foldl (fun acc g ↦ .and acc (defuncGospelFormula Δ g)) (defuncGospelFormula Δ f)

/-! ### Full Syntax-Directed Defunctionalization Compiler (`main.tex:658-790`) -/

mutual
  /-- Syntax-directed defunctionalization compiler relative to `Δ` and `Γ`, covering the full
  Appendix E expression grammar and automatically emitting `postClause` metadata on every
  generated `ApplyTable` entry. -/
  @[expose]
  def defuncExprWith (Δ : TypeEnv) (Γ : VarTypeEnv) :
      Expr → ApplyTable → Option (FOExpr × ApplyTable)
    | .unit, tbl => some (.unit, tbl)
    | .var x, tbl => some (.var x, tbl)
    | .nil _, tbl => some (.nil, tbl)
    | .intLit n, tbl => some (.intLit n, tbl)
    | .boolLit b, tbl => some (.boolLit b, tbl)
    | .floatLit q, tbl => some (.floatLit q, tbl)
    | .pair e₁ e₂, tbl =>
        match defuncExprWith Δ Γ e₁ tbl with
        | some (fo₁, tbl₁) =>
            match defuncExprWith Δ Γ e₂ tbl₁ with
            | some (fo₂, tbl₂) => some (.pair fo₁ fo₂, tbl₂)
            | none => none
        | none => none
    | .tuple es, tbl =>
        match defuncExprList Δ Γ es tbl with
        | some (fos, tbl₁) => some (.tuple fos, tbl₁)
        | none => none
    | .adtCtor c _ es, tbl =>
        match defuncExprList Δ Γ es tbl with
        | some (fos, tbl₁) => some (.adtCtor c fos, tbl₁)
        | none => none
    | .record _ _ fields, tbl =>
        match defuncExprFields Δ Γ fields tbl with
        | some (fofields, tbl₁) => some (.record fofields, tbl₁)
        | none => none
    | .proj e field, tbl =>
        match defuncExprWith Δ Γ e tbl with
        | some (fo, tbl₁) => some (.proj fo field, tbl₁)
        | none => none
    | .binOp op e₁ e₂, tbl =>
        match defuncExprWith Δ Γ e₁ tbl with
        | some (fo₁, tbl₁) =>
            match defuncExprWith Δ Γ e₂ tbl₁ with
            | some (fo₂, tbl₂) => some (.binOp op fo₁ fo₂, tbl₂)
            | none => none
        | none => none
    | .cons e₁ e₂, tbl =>
        match defuncExprWith Δ Γ e₁ tbl with
        | some (fo₁, tbl₁) =>
            match defuncExprWith Δ Γ e₂ tbl₁ with
            | some (fo₂, tbl₂) => some (.cons fo₁ fo₂, tbl₂)
            | none => none
        | none => none
    | .seq e₁ e₂, tbl =>
        match defuncExprWith Δ Γ e₁ tbl with
        | some (fo₁, tbl₁) =>
            match defuncExprWith Δ Γ e₂ tbl₁ with
            | some (fo₂, tbl₂) => some (.seq fo₁ fo₂, tbl₂)
            | none => none
        | none => none
    | .letIn x τ e₁ e₂, tbl =>
        match defuncExprWith Δ Γ e₁ tbl with
        | some (fo₁, tbl₁) =>
            match defuncExprWith Δ (Γ.push x (Δ.resolveTy τ)) e₂ tbl₁ with
            | some (fo₂, tbl₂) => some (.letIn x fo₁ fo₂, tbl₂)
            | none => none
        | none => none
    | .letRec fn x τ₁ τ₂ body rest, tbl =>
        let τ₁r := Δ.resolveTy τ₁
        let τ₂r := Δ.resolveTy τ₂
        let Γfn := Γ.push fn (.arrow τ₁r τ₂r)
        match defuncExprWith Δ (Γfn.push x τ₁r) body tbl with
        | some (foBody, tbl₁) =>
            let fvs := (freeVarList (.lam x τ₁ τ₂ body)).filter (fun y ↦ decide (y ≠ fn))
            let tag := tbl₁.length
            let entry : LamEntry :=
              ⟨(τ₁r, τ₂r), tag, fvs, some fn, x, foBody, defaultLamPost foBody⟩
            match defuncExprWith Δ Γfn rest (tbl₁ ++ [entry]) with
            | some (foRest, tbl₂) =>
                some (.letIn fn (.ctor (τ₁r, τ₂r) tag (fvs.map FOExpr.var)) foRest, tbl₂)
            | none => none
        | none => none
    | .matchList s nb hx hxs cb, tbl =>
        match inferTypeWith Δ Γ s with
        | some (.list τElem) =>
            match defuncExprWith Δ Γ s tbl with
            | some (fos, tbl₁) =>
                match defuncExprWith Δ Γ nb tbl₁ with
                | some (fon, tbl₂) =>
                    match defuncExprWith Δ ((Γ.push hx τElem).push hxs (.list τElem)) cb tbl₂ with
                    | some (foc, tbl₃) => some (.matchList fos fon hx hxs foc, tbl₃)
                    | none => none
                | none => none
            | none => none
        | _ => none
    | .matchExpr scrut arms, tbl =>
        match inferTypeWith Δ Γ scrut with
        | some τScr =>
            match arms with
            | [] => none
            | _ :: _ =>
                match defuncExprWith Δ Γ scrut tbl with
                | some (foScr, tbl₁) =>
                    match defuncExprArms Δ Γ τScr arms tbl₁ with
                    | some (foArms, tbl₂) => some (.matchExpr foScr foArms, tbl₂)
                    | none => none
                | none => none
        | none => none
    | .ite c t f, tbl =>
        match defuncExprWith Δ Γ c tbl with
        | some (foc, tbl₁) =>
            match defuncExprWith Δ Γ t tbl₁ with
            | some (fot, tbl₂) =>
                match defuncExprWith Δ Γ f tbl₂ with
                | some (fof, tbl₃) => some (.ite foc fot fof, tbl₃)
                | none => none
            | none => none
        | none => none
    | .lam x τ₁ τ₂ body, tbl =>
        let τ₁r := Δ.resolveTy τ₁
        let τ₂r := Δ.resolveTy τ₂
        match defuncExprWith Δ (Γ.push x τ₁r) body tbl with
        | some (foBody, tbl₁) =>
            let fvs := freeVarList (.lam x τ₁ τ₂ body)
            let tag := tbl₁.length
            let entry : LamEntry :=
              ⟨(τ₁r, τ₂r), tag, fvs, none, x, foBody, defaultLamPost foBody⟩
            some (.ctor (τ₁r, τ₂r) tag (fvs.map FOExpr.var), tbl₁ ++ [entry])
        | none => none
    | .lamAnnot x τ₁ τ₂ sp body, tbl =>
        let τ₁r := Δ.resolveTy τ₁
        let τ₂r := Δ.resolveTy τ₂
        match defuncExprWith Δ (Γ.push x τ₁r) body tbl with
        | some (foBody, tbl₁) =>
            let fvs := freeVarList (.lamAnnot x τ₁ τ₂ sp body)
            let tag := tbl₁.length
            let entry : LamEntry :=
              ⟨(τ₁r, τ₂r), tag, fvs, none, x, foBody, defuncGospelSpec Δ sp foBody⟩
            some (.ctor (τ₁r, τ₂r) tag (fvs.map FOExpr.var), tbl₁ ++ [entry])
        | none => none
    | .app e₁ e₂, tbl =>
        match inferTypeWith Δ Γ e₁ with
        | some (.arrow τ₁ τ₂) =>
            match defuncExprWith Δ Γ e₁ tbl with
            | some (fo₁, tbl₁) =>
                match defuncExprWith Δ Γ e₂ tbl₁ with
                | some (fo₂, tbl₂) => some (.applyCall (τ₁, τ₂) fo₁ fo₂, tbl₂)
                | none => none
            | none => none
        | _ => none

  /-- Pointwise defunctionalization of an expression list. -/
  @[expose]
  def defuncExprList (Δ : TypeEnv) (Γ : VarTypeEnv) :
      List Expr → ApplyTable → Option (List FOExpr × ApplyTable)
    | [], tbl => some ([], tbl)
    | e :: es, tbl =>
        match defuncExprWith Δ Γ e tbl with
        | some (fo, tbl₁) =>
            match defuncExprList Δ Γ es tbl₁ with
            | some (fos, tbl₂) => some (fo :: fos, tbl₂)
            | none => none
        | none => none

  /-- Pointwise defunctionalization of record field expressions. -/
  @[expose]
  def defuncExprFields (Δ : TypeEnv) (Γ : VarTypeEnv) :
      List (String × Expr) → ApplyTable → Option (List (String × FOExpr) × ApplyTable)
    | [], tbl => some ([], tbl)
    | (f, e) :: fs, tbl =>
        match defuncExprWith Δ Γ e tbl with
        | some (fo, tbl₁) =>
            match defuncExprFields Δ Γ fs tbl₁ with
            | some (fofs, tbl₂) => some ((f, fo) :: fofs, tbl₂)
            | none => none
        | none => none

  /-- Pointwise defunctionalization of general pattern-match arms. -/
  @[expose]
  def defuncExprArms (Δ : TypeEnv) (Γ : VarTypeEnv) (τScr : Ty) :
      List (Pattern × Expr) → ApplyTable → Option (List (Pattern × FOExpr) × ApplyTable)
    | [], tbl => some ([], tbl)
    | (p, rhs) :: arms, tbl =>
        match checkPattern Δ p τScr with
        | some binds =>
            match defuncExprWith Δ (Γ.pushMany binds) rhs tbl with
            | some (foRhs, tbl₁) =>
                match defuncExprArms Δ Γ τScr arms tbl₁ with
                | some (foArms, tbl₂) => some ((p, foRhs) :: foArms, tbl₂)
                | none => none
            | none => none
        | none => none
end

/-- Defunctionalization compiler relative to `TypeEnv.empty`. -/
abbrev defuncExpr := defuncExprWith TypeEnv.empty

/-! ### Top-Level Items and Program Defunctionalization (`main.tex:773-790`) -/

/-- Strictly first-order top-level items (`t;;`, `let s = fo`, `let _ = fo`,
`main.tex:785-790`). -/
inductive FOTopLevel : Type where
  /-- Type declaration `t;;`. -/
  | typeDecl (decl : TypeDecl) : FOTopLevel
  /-- Top-level defunctionalized binding `var_def;;`. -/
  | varDef (name : String) (rhs : FOExpr) : FOTopLevel
  /-- Top-level expression `e;;`. -/
  | expr (e : FOExpr) : FOTopLevel
  deriving Repr

/-- Compiles a top-level `VarDef` (`let (rec)? s arg* : τ = e1`, `main.tex:773-783`) and returns
the updated variable-type dictionary and `ApplyTable`. -/
@[expose]
def defuncVarDef (Δ : TypeEnv) (Γ : VarTypeEnv) (vd : VarDef) (tbl : ApplyTable) :
    Option (FOTopLevel × VarTypeEnv × ApplyTable) :=
  match vd.isRec, vd.params with
  | false, _ =>
      let rhs :=
        match vd.params, vd.spec with
        | [(x, τ₁)], some sp => .lamAnnot x τ₁ vd.retTy sp vd.body
        | _, _ => multiLam vd.params vd.retTy vd.body
      match defuncExprWith Δ Γ rhs tbl with
      | some (foRhs, tbl₁) =>
          let vdTy := Δ.resolveTy (multiLamTy vd.params vd.retTy)
          some (.varDef vd.name foRhs, Γ.push vd.name vdTy, tbl₁)
      | none => none
  | true, [] =>
      match defuncExprWith Δ Γ vd.body tbl with
      | some (foRhs, tbl₁) =>
          some (.varDef vd.name foRhs, Γ.push vd.name (Δ.resolveTy vd.retTy), tbl₁)
      | none => none
  | true, (x, τ₁) :: more =>
      let τ₁r := Δ.resolveTy τ₁
      let τCodr := Δ.resolveTy (multiLamTy more vd.retTy)
      let fnTy := Ty.arrow τ₁r τCodr
      let fnBody :=
        match more, vd.spec with
        | [(y, τ₂)], some sp => .lamAnnot y τ₂ vd.retTy sp vd.body
        | _, _ => multiLam more vd.retTy vd.body
      match defuncExprWith Δ ((Γ.push vd.name fnTy).push x τ₁r) fnBody tbl with
      | some (foBody, tbl₁) =>
          let fvs :=
            (freeVarList (.lam x τ₁ (multiLamTy more vd.retTy) fnBody)).filter
              (fun y ↦ decide (y ≠ vd.name))
          let tag := tbl₁.length
          let post :=
            match more, vd.spec with
            | [], some sp => defuncGospelSpec Δ sp foBody
            | _, _ => defaultLamPost foBody
          let entry : LamEntry := ⟨(τ₁r, τCodr), tag, fvs, some vd.name, x, foBody, post⟩
          some (.varDef vd.name (.ctor (τ₁r, τCodr) tag (fvs.map FOExpr.var)),
            Γ.push vd.name fnTy, tbl₁ ++ [entry])
      | none => none

/-- Compiles a sequence of top-level declarations, definitions, and expressions starting from
`(Δ, Γ, tbl)`. -/
@[expose]
def defuncProgramWith (Δ : TypeEnv) (Γ : VarTypeEnv) :
    Program → ApplyTable → Option (List FOTopLevel × TypeEnv × VarTypeEnv × ApplyTable)
  | [], tbl => some ([], Δ, Γ, tbl)
  | .typeDecl decl :: rest, tbl =>
      match defuncProgramWith (Δ.addDecl decl) Γ rest tbl with
      | some (items, Δ', Γ', tbl') => some (.typeDecl decl :: items, Δ', Γ', tbl')
      | none => none
  | .varDef vd :: rest, tbl =>
      match defuncVarDef Δ Γ vd tbl with
      | some (item, Γ₁, tbl₁) =>
          match defuncProgramWith Δ Γ₁ rest tbl₁ with
          | some (items, Δ', Γ', tbl') => some (item :: items, Δ', Γ', tbl')
          | none => none
      | none => none
  | .expr e :: rest, tbl =>
      match defuncExprWith Δ Γ e tbl with
      | some (fo, tbl₁) =>
          match defuncProgramWith Δ Γ rest tbl₁ with
          | some (items, Δ', Γ', tbl') => some (.expr fo :: items, Δ', Γ', tbl')
          | none => none
      | none => none

/-- Full-program defunctionalization starting from empty `TypeEnv`, `VarTypeEnv`, and
`ApplyTable`. -/
@[expose]
def defuncProgram (p : Program) : Option (List FOTopLevel × ApplyTable) :=
  (defuncProgramWith TypeEnv.empty VarTypeEnv.empty p []).map (fun r ↦ (r.1, r.2.2.2))

/-! ### Declarative Defunctionalization Relation and Totality (`defuncExprWith_of_hasType`) -/

mutual
  /-- Declarative defunctionalization relation `DefuncRelWith tbl Δ Γ e fo` connecting source
  expressions to first-order translations relative to `ApplyTable` `tbl`. -/
  inductive DefuncRelWith (tbl : ApplyTable) (Δ : TypeEnv) :
      VarTypeEnv → Expr → FOExpr → Prop where
    /-- Unit. -/
    | unit (Γ : VarTypeEnv) : DefuncRelWith tbl Δ Γ .unit .unit
    /-- Variable. -/
    | var (Γ : VarTypeEnv) (x : String) : DefuncRelWith tbl Δ Γ (.var x) (.var x)
    /-- Empty list. -/
    | nil (Γ : VarTypeEnv) (τ : Ty) : DefuncRelWith tbl Δ Γ (.nil τ) .nil
    /-- Integer literal. -/
    | intLit (Γ : VarTypeEnv) (n : ℤ) : DefuncRelWith tbl Δ Γ (.intLit n) (.intLit n)
    /-- Boolean literal. -/
    | boolLit (Γ : VarTypeEnv) (b : Bool) : DefuncRelWith tbl Δ Γ (.boolLit b) (.boolLit b)
    /-- Floating-point literal. -/
    | floatLit (Γ : VarTypeEnv) (q : ℚ) : DefuncRelWith tbl Δ Γ (.floatLit q) (.floatLit q)
    /-- Pair. -/
    | pair {Γ : VarTypeEnv} {e₁ e₂ : Expr} {fo₁ fo₂ : FOExpr}
        (h₁ : DefuncRelWith tbl Δ Γ e₁ fo₁) (h₂ : DefuncRelWith tbl Δ Γ e₂ fo₂) :
        DefuncRelWith tbl Δ Γ (.pair e₁ e₂) (.pair fo₁ fo₂)
    /-- General `n`-tuple. -/
    | tuple {Γ : VarTypeEnv} {es : List Expr} {fos : List FOExpr}
        (hes : DefuncRelList tbl Δ Γ es fos) :
        DefuncRelWith tbl Δ Γ (.tuple es) (.tuple fos)
    /-- ADT constructor. -/
    | adtCtor {Γ : VarTypeEnv} {c : String} {tyArgs : List Ty}
        {es : List Expr} {fos : List FOExpr}
        (hes : DefuncRelList tbl Δ Γ es fos) :
        DefuncRelWith tbl Δ Γ (.adtCtor c tyArgs es) (.adtCtor c fos)
    /-- Record construction. -/
    | record {Γ : VarTypeEnv} {tn : String} {tyArgs : List Ty}
        {fields : List (String × Expr)} {fofields : List (String × FOExpr)}
        (hfs : DefuncRelFields tbl Δ Γ fields fofields) :
        DefuncRelWith tbl Δ Γ (.record tn tyArgs fields) (.record fofields)
    /-- Record field projection. -/
    | proj {Γ : VarTypeEnv} {e : Expr} {fo : FOExpr} {field : String}
        (he : DefuncRelWith tbl Δ Γ e fo) :
        DefuncRelWith tbl Δ Γ (.proj e field) (.proj fo field)
    /-- Binary operator. -/
    | binOp {Γ : VarTypeEnv} {op : BinOp} {e₁ e₂ : Expr} {fo₁ fo₂ : FOExpr}
        (h₁ : DefuncRelWith tbl Δ Γ e₁ fo₁) (h₂ : DefuncRelWith tbl Δ Γ e₂ fo₂) :
        DefuncRelWith tbl Δ Γ (.binOp op e₁ e₂) (.binOp op fo₁ fo₂)
    /-- Cons. -/
    | cons {Γ : VarTypeEnv} {e₁ e₂ : Expr} {fo₁ fo₂ : FOExpr}
        (h₁ : DefuncRelWith tbl Δ Γ e₁ fo₁) (h₂ : DefuncRelWith tbl Δ Γ e₂ fo₂) :
        DefuncRelWith tbl Δ Γ (.cons e₁ e₂) (.cons fo₁ fo₂)
    /-- Sequencing. -/
    | seq {Γ : VarTypeEnv} {e₁ e₂ : Expr} {fo₁ fo₂ : FOExpr}
        (h₁ : DefuncRelWith tbl Δ Γ e₁ fo₁) (h₂ : DefuncRelWith tbl Δ Γ e₂ fo₂) :
        DefuncRelWith tbl Δ Γ (.seq e₁ e₂) (.seq fo₁ fo₂)
    /-- Let binding. -/
    | letIn {Γ : VarTypeEnv} {x : String} {τ : Ty} {e₁ e₂ : Expr} {fo₁ fo₂ : FOExpr}
        (h₁ : DefuncRelWith tbl Δ Γ e₁ fo₁)
        (h₂ : DefuncRelWith tbl Δ (Γ.push x (Δ.resolveTy τ)) e₂ fo₂) :
        DefuncRelWith tbl Δ Γ (.letIn x τ e₁ e₂) (.letIn x fo₁ fo₂)
    /-- Recursive function binding translated to closure constructor + `letIn`. -/
    | letRec {Γ : VarTypeEnv} {fn x : String} {τ₁ τ₂ : Ty} {body rest : Expr}
        {foRest : FOExpr} {tag : ℕ} {entry : LamEntry}
        (hfind : findEntry tbl (Δ.resolveTy τ₁, Δ.resolveTy τ₂) tag = some entry)
        (hrec : entry.recName = some fn)
        (hparam : entry.param = x)
        (hvars : entry.capturedVars =
          (freeVarList (.lam x τ₁ τ₂ body)).filter (fun y ↦ decide (y ≠ fn)))
        (hpost : entry.postClause = defaultLamPost entry.body)
        (hbody : DefuncRelWith tbl Δ
          ((Γ.push fn (.arrow (Δ.resolveTy τ₁) (Δ.resolveTy τ₂))).push x (Δ.resolveTy τ₁))
          body entry.body)
        (hrest : DefuncRelWith tbl Δ
          (Γ.push fn (.arrow (Δ.resolveTy τ₁) (Δ.resolveTy τ₂))) rest foRest) :
        DefuncRelWith tbl Δ Γ (.letRec fn x τ₁ τ₂ body rest)
          (.letIn fn (.ctor (Δ.resolveTy τ₁, Δ.resolveTy τ₂) tag
            (((freeVarList (.lam x τ₁ τ₂ body)).filter
              (fun y ↦ decide (y ≠ fn))).map FOExpr.var)) foRest)
    /-- List pattern match. -/
    | matchList {Γ : VarTypeEnv} {s nb cb : Expr} {fos fon foc : FOExpr}
        {hx hxs : String} {τElem : Ty}
        (hsTy : HasTypeWith Δ Γ s (.list τElem))
        (hs : DefuncRelWith tbl Δ Γ s fos) (hn : DefuncRelWith tbl Δ Γ nb fon)
        (hc : DefuncRelWith tbl Δ ((Γ.push hx τElem).push hxs (.list τElem)) cb foc) :
        DefuncRelWith tbl Δ Γ (.matchList s nb hx hxs cb) (.matchList fos fon hx hxs foc)
    /-- General pattern match. -/
    | matchExpr {Γ : VarTypeEnv} {scrut : Expr} {arms : List (Pattern × Expr)}
        {foScr : FOExpr} {foArms : List (Pattern × FOExpr)} {τScr : Ty}
        (hsTy : HasTypeWith Δ Γ scrut τScr)
        (hs : DefuncRelWith tbl Δ Γ scrut foScr)
        (harms : DefuncRelArms tbl Δ Γ τScr arms foArms) :
        DefuncRelWith tbl Δ Γ (.matchExpr scrut arms) (.matchExpr foScr foArms)
    /-- Conditional. -/
    | ite {Γ : VarTypeEnv} {c t f : Expr} {foc fot fof : FOExpr}
        (hc : DefuncRelWith tbl Δ Γ c foc) (ht : DefuncRelWith tbl Δ Γ t fot)
        (hf : DefuncRelWith tbl Δ Γ f fof) :
        DefuncRelWith tbl Δ Γ (.ite c t f) (.ite foc fot fof)
    /-- Lambda translated to constructor backed by an entry in `tbl`. -/
    | lam {Γ : VarTypeEnv} {x : String} {τ₁ τ₂ : Ty} {body : Expr} {tag : ℕ}
        {entry : LamEntry}
        (hfind : findEntry tbl (Δ.resolveTy τ₁, Δ.resolveTy τ₂) tag = some entry)
        (hrec : entry.recName = none)
        (hparam : entry.param = x)
        (hvars : entry.capturedVars = freeVarList (.lam x τ₁ τ₂ body))
        (hpost : entry.postClause = defaultLamPost entry.body)
        (hbody : DefuncRelWith tbl Δ (Γ.push x (Δ.resolveTy τ₁)) body entry.body) :
        DefuncRelWith tbl Δ Γ (.lam x τ₁ τ₂ body)
          (.ctor (Δ.resolveTy τ₁, Δ.resolveTy τ₂) tag
            ((freeVarList (.lam x τ₁ τ₂ body)).map FOExpr.var))
    /-- GOSPEL-annotated lambda translated to constructor backed by `postClause` in `tbl`. -/
    | lamAnnot {Γ : VarTypeEnv} {x : String} {τ₁ τ₂ : Ty} {sp : GospelSpec} {body : Expr}
        {tag : ℕ} {entry : LamEntry}
        (hfind : findEntry tbl (Δ.resolveTy τ₁, Δ.resolveTy τ₂) tag = some entry)
        (hrec : entry.recName = none)
        (hparam : entry.param = x)
        (hvars : entry.capturedVars = freeVarList (.lamAnnot x τ₁ τ₂ sp body))
        (hpost : entry.postClause = defuncGospelSpec Δ sp entry.body)
        (hbody : DefuncRelWith tbl Δ (Γ.push x (Δ.resolveTy τ₁)) body entry.body) :
        DefuncRelWith tbl Δ Γ (.lamAnnot x τ₁ τ₂ sp body)
          (.ctor (Δ.resolveTy τ₁, Δ.resolveTy τ₂) tag
            ((freeVarList (.lamAnnot x τ₁ τ₂ sp body)).map FOExpr.var))
    /-- Application translated to type-indexed `applyCall`. -/
    | app {Γ : VarTypeEnv} {e₁ e₂ : Expr} {fo₁ fo₂ : FOExpr} {τ₁ τ₂ : Ty}
        (hfnTy : HasTypeWith Δ Γ e₁ (.arrow τ₁ τ₂))
        (h₁ : DefuncRelWith tbl Δ Γ e₁ fo₁) (h₂ : DefuncRelWith tbl Δ Γ e₂ fo₂) :
        DefuncRelWith tbl Δ Γ (.app e₁ e₂) (.applyCall (τ₁, τ₂) fo₁ fo₂)

  /-- Pointwise defunctionalization relation for expression lists. -/
  inductive DefuncRelList (tbl : ApplyTable) (Δ : TypeEnv) :
      VarTypeEnv → List Expr → List FOExpr → Prop where
    | nil (Γ : VarTypeEnv) : DefuncRelList tbl Δ Γ [] []
    | cons {Γ : VarTypeEnv} {e : Expr} {es : List Expr} {fo : FOExpr} {fos : List FOExpr}
        (he : DefuncRelWith tbl Δ Γ e fo) (hes : DefuncRelList tbl Δ Γ es fos) :
        DefuncRelList tbl Δ Γ (e :: es) (fo :: fos)

  /-- Pointwise defunctionalization relation for record field expressions. -/
  inductive DefuncRelFields (tbl : ApplyTable) (Δ : TypeEnv) :
      VarTypeEnv → List (String × Expr) → List (String × FOExpr) → Prop where
    | nil (Γ : VarTypeEnv) : DefuncRelFields tbl Δ Γ [] []
    | cons {Γ : VarTypeEnv} {f : String} {e : Expr} {fo : FOExpr}
        {fs : List (String × Expr)} {fofs : List (String × FOExpr)}
        (he : DefuncRelWith tbl Δ Γ e fo) (hfs : DefuncRelFields tbl Δ Γ fs fofs) :
        DefuncRelFields tbl Δ Γ ((f, e) :: fs) ((f, fo) :: fofs)

  /-- Pointwise defunctionalization relation for general pattern-match arms. -/
  inductive DefuncRelArms (tbl : ApplyTable) (Δ : TypeEnv) :
      VarTypeEnv → Ty → List (Pattern × Expr) → List (Pattern × FOExpr) → Prop where
    | nil (Γ : VarTypeEnv) (τScr : Ty) : DefuncRelArms tbl Δ Γ τScr [] []
    | cons {Γ : VarTypeEnv} {τScr : Ty} {p : Pattern} {rhs : Expr} {foRhs : FOExpr}
        {arms : List (Pattern × Expr)} {foArms : List (Pattern × FOExpr)}
        {binds : List (String × Ty)}
        (hpat : checkPattern Δ p τScr = some binds)
        (hrhs : DefuncRelWith tbl Δ (Γ.pushMany binds) rhs foRhs)
        (harms : DefuncRelArms tbl Δ Γ τScr arms foArms) :
        DefuncRelArms tbl Δ Γ τScr ((p, rhs) :: arms) ((p, foRhs) :: foArms)
end

/-- Declarative defunctionalization relation relative to `TypeEnv.empty`. -/
abbrev DefuncRel (tbl : ApplyTable) := DefuncRelWith tbl TypeEnv.empty

private theorem defuncRelWith_append_right_mut {tbl ext : ApplyTable} {Δ : TypeEnv} :
    (∀ {Γ : VarTypeEnv} {e : Expr} {fo : FOExpr},
      DefuncRelWith tbl Δ Γ e fo → DefuncRelWith (tbl ++ ext) Δ Γ e fo) ∧
    (∀ {Γ : VarTypeEnv} {es : List Expr} {fos : List FOExpr},
      DefuncRelList tbl Δ Γ es fos → DefuncRelList (tbl ++ ext) Δ Γ es fos) ∧
    (∀ {Γ : VarTypeEnv} {fs : List (String × Expr)} {fofs : List (String × FOExpr)},
      DefuncRelFields tbl Δ Γ fs fofs → DefuncRelFields (tbl ++ ext) Δ Γ fs fofs) ∧
    (∀ {Γ : VarTypeEnv} {τScr : Ty} {arms : List (Pattern × Expr)}
        {foArms : List (Pattern × FOExpr)},
      DefuncRelArms tbl Δ Γ τScr arms foArms →
      DefuncRelArms (tbl ++ ext) Δ Γ τScr arms foArms) := by
  have m₁ : ∀ {Γ : VarTypeEnv} {e : Expr} {fo : FOExpr},
      DefuncRelWith tbl Δ Γ e fo → DefuncRelWith (tbl ++ ext) Δ Γ e fo := by
    intro Γ e fo h
    refine @DefuncRelWith.rec tbl Δ
      (motive_1 := fun Γ e fo _ ↦ DefuncRelWith (tbl ++ ext) Δ Γ e fo)
      (motive_2 := fun Γ es fos _ ↦ DefuncRelList (tbl ++ ext) Δ Γ es fos)
      (motive_3 := fun Γ fs fofs _ ↦ DefuncRelFields (tbl ++ ext) Δ Γ fs fofs)
      (motive_4 := fun Γ τScr arms foArms _ ↦ DefuncRelArms (tbl ++ ext) Δ Γ τScr arms foArms)
      (fun Γ ↦ .unit Γ) (fun Γ x ↦ .var Γ x) (fun Γ τ ↦ .nil Γ τ)
      (fun Γ n ↦ .intLit Γ n) (fun Γ b ↦ .boolLit Γ b) (fun Γ q ↦ .floatLit Γ q)
      (fun _ _ ih₁ ih₂ ↦ .pair ih₁ ih₂) (fun _ ihL ↦ .tuple ihL) (fun _ ihL ↦ .adtCtor ihL)
      (fun _ ihF ↦ .record ihF) (fun _ ih ↦ .proj ih) (fun _ _ ih₁ ih₂ ↦ .binOp ih₁ ih₂)
      (fun _ _ ih₁ ih₂ ↦ .cons ih₁ ih₂) (fun _ _ ih₁ ih₂ ↦ .seq ih₁ ih₂)
      (fun _ _ ih₁ ih₂ ↦ .letIn ih₁ ih₂)
      (fun hfind hrec hparam hvars hpost _ _ ihb ihr ↦
        .letRec (findEntry_append_of_some hfind) hrec hparam hvars hpost ihb ihr)
      (fun hsTy _ _ _ ihs ihn ihc ↦ .matchList hsTy ihs ihn ihc)
      (fun hsTy _ _ ihs iha ↦ .matchExpr hsTy ihs iha)
      (fun _ _ _ ihc iht ihf ↦ .ite ihc iht ihf)
      (fun hfind hrec hparam hvars hpost _ ih ↦
        .lam (findEntry_append_of_some hfind) hrec hparam hvars hpost ih)
      (fun hfind hrec hparam hvars hpost _ ih ↦
        .lamAnnot (findEntry_append_of_some hfind) hrec hparam hvars hpost ih)
      (fun hfnTy _ _ ih₁ ih₂ ↦ .app hfnTy ih₁ ih₂)
      (fun Γ ↦ .nil Γ) (fun _ _ ihe ihes ↦ .cons ihe ihes)
      (fun Γ ↦ .nil Γ) (fun _ _ ihe ihfs ↦ .cons ihe ihfs)
      (fun Γ τScr ↦ .nil Γ τScr) (fun hpat _ _ ihr iha ↦ .cons hpat ihr iha)
      Γ e fo h
  let rec m₂ : ∀ {Γ : VarTypeEnv} {es : List Expr} {fos : List FOExpr},
      DefuncRelList tbl Δ Γ es fos → DefuncRelList (tbl ++ ext) Δ Γ es fos
    | _, _, _, .nil Γ => .nil Γ
    | _, _, _, .cons he hes => .cons (m₁ he) (m₂ hes)
  let rec m₃ : ∀ {Γ : VarTypeEnv} {fs : List (String × Expr)} {fofs : List (String × FOExpr)},
      DefuncRelFields tbl Δ Γ fs fofs → DefuncRelFields (tbl ++ ext) Δ Γ fs fofs
    | _, _, _, .nil Γ => .nil Γ
    | _, _, _, .cons he hfs => .cons (m₁ he) (m₃ hfs)
  let rec m₄ : ∀ {Γ : VarTypeEnv} {τScr : Ty} {arms : List (Pattern × Expr)}
      {foArms : List (Pattern × FOExpr)},
      DefuncRelArms tbl Δ Γ τScr arms foArms → DefuncRelArms (tbl ++ ext) Δ Γ τScr arms foArms
    | _, _, _, _, .nil Γ τScr => .nil Γ τScr
    | _, _, _, _, .cons hpat hrhs harms => .cons hpat (m₁ hrhs) (m₄ harms)
  exact ⟨m₁, m₂, m₃, m₄⟩

/-- Monotonicity of `DefuncRelWith` under table extension. -/
theorem DefuncRelWith.append_right {tbl ext : ApplyTable} {Δ : TypeEnv} {Γ : VarTypeEnv}
    {e : Expr} {fo : FOExpr} (h : DefuncRelWith tbl Δ Γ e fo) :
    DefuncRelWith (tbl ++ ext) Δ Γ e fo :=
  defuncRelWith_append_right_mut.1 h

/-- Monotonicity of `DefuncRelList` under table extension. -/
theorem DefuncRelList.append_right {tbl ext : ApplyTable} {Δ : TypeEnv} {Γ : VarTypeEnv}
    {es : List Expr} {fos : List FOExpr} (h : DefuncRelList tbl Δ Γ es fos) :
    DefuncRelList (tbl ++ ext) Δ Γ es fos :=
  defuncRelWith_append_right_mut.2.1 h

/-- Monotonicity of `DefuncRelFields` under table extension. -/
theorem DefuncRelFields.append_right {tbl ext : ApplyTable} {Δ : TypeEnv} {Γ : VarTypeEnv}
    {fs : List (String × Expr)} {fofs : List (String × FOExpr)}
    (h : DefuncRelFields tbl Δ Γ fs fofs) :
    DefuncRelFields (tbl ++ ext) Δ Γ fs fofs :=
  defuncRelWith_append_right_mut.2.2.1 h

/-- Monotonicity of `DefuncRelArms` under table extension. -/
theorem DefuncRelArms.append_right {tbl ext : ApplyTable} {Δ : TypeEnv} {Γ : VarTypeEnv}
    {τScr : Ty} {arms : List (Pattern × Expr)} {foArms : List (Pattern × FOExpr)}
    (h : DefuncRelArms tbl Δ Γ τScr arms foArms) :
    DefuncRelArms (tbl ++ ext) Δ Γ τScr arms foArms :=
  defuncRelWith_append_right_mut.2.2.2 h

/-- Monotonicity of `DefuncRel` under table extension. -/
theorem DefuncRel.append_right {tbl ext : ApplyTable} {Γ : VarTypeEnv} {e : Expr} {fo : FOExpr}
    (h : DefuncRel tbl Γ e fo) : DefuncRel (tbl ++ ext) Γ e fo :=
  DefuncRelWith.append_right h

private theorem defuncExprFields_of_list {Δ : TypeEnv} {Γ : VarTypeEnv} :
    ∀ {fs : List (String × Expr)} {tbl₀ : ApplyTable} {fos : List FOExpr} {tbl₁ : ApplyTable},
      defuncExprList Δ Γ (fs.map Prod.snd) tbl₀ = some (fos, tbl₁) →
      defuncExprFields Δ Γ fs tbl₀ = some ((fs.map Prod.fst).zip fos, tbl₁)
  | [], _, _, _, h => by
    simp only [defuncExprList, List.map_nil, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp only [defuncExprFields, List.map_nil, List.zip_nil_left]
  | (f, e) :: fs, tbl₀, fos, tbl₁, h => by
    simp only [List.map_cons, defuncExprList] at h
    cases hd : defuncExprWith Δ Γ e tbl₀ with
    | none => rw [hd] at h; simp at h
    | some p =>
      rcases p with ⟨fo, tblMid⟩
      rw [hd] at h; dsimp only at h
      cases hl : defuncExprList Δ Γ (fs.map Prod.snd) tblMid with
      | none => rw [hl] at h; simp at h
      | some q =>
        rcases q with ⟨fos', tbl₂⟩
        rw [hl] at h; simp only [Option.some.injEq] at h
        injection h with hfos htbl
        subst hfos; subst htbl
        have ih := defuncExprFields_of_list hl
        simp [defuncExprFields, hd, ih]

private theorem defuncRelFields_of_list {tbl : ApplyTable} {Δ : TypeEnv} {Γ : VarTypeEnv} :
    ∀ {fs : List (String × Expr)} {fos : List FOExpr},
      DefuncRelList tbl Δ Γ (fs.map Prod.snd) fos →
      DefuncRelFields tbl Δ Γ fs ((fs.map Prod.fst).zip fos)
  | [], _, h => by cases h; exact .nil Γ
  | (f, e) :: fs, _, h => by
    cases h with
    | cons he htl => exact .cons he (defuncRelFields_of_list htl)

private theorem sizeOf_map_snd_le :
    ∀ (fs : List (String × Expr)), sizeOf (fs.map Prod.snd) ≤ sizeOf fs
  | [] => Nat.le_refl _
  | (_, _) :: fs => by
      simp only [List.map_cons, List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]
      refine Nat.add_le_add ?_ (sizeOf_map_snd_le fs)
      omega

private theorem defuncExprWith_of_hasType_aux :
    ∀ n : ℕ,
      (∀ (Δ : TypeEnv) (Γ : VarTypeEnv) (e : Expr) (τ : Ty), sizeOf e ≤ n →
        HasTypeWith Δ Γ e τ →
        ∀ (tbl₀ : ApplyTable), TableWellFormed tbl₀ →
          ∃ fo tbl₁ ext,
            defuncExprWith Δ Γ e tbl₀ = some (fo, tbl₁) ∧
            tbl₁ = tbl₀ ++ ext ∧
            TableWellFormed tbl₁ ∧
            DefuncRelWith tbl₁ Δ Γ e fo) ∧
      (∀ (Δ : TypeEnv) (Γ : VarTypeEnv) (es : List Expr) (τs : List Ty), sizeOf es ≤ n →
        HasTypeList Δ Γ es τs →
        ∀ (tbl₀ : ApplyTable), TableWellFormed tbl₀ →
          ∃ fos tbl₁ ext,
            defuncExprList Δ Γ es tbl₀ = some (fos, tbl₁) ∧
            tbl₁ = tbl₀ ++ ext ∧
            TableWellFormed tbl₁ ∧
            DefuncRelList tbl₁ Δ Γ es fos) ∧
      (∀ (Δ : TypeEnv) (Γ : VarTypeEnv) (arms : List (Pattern × Expr)) (τScr τ : Ty),
        sizeOf arms ≤ n → HasTypeArms Δ Γ arms τScr τ →
        ∀ (tbl₀ : ApplyTable), TableWellFormed tbl₀ →
          ∃ foArms tbl₁ ext,
            defuncExprArms Δ Γ τScr arms tbl₀ = some (foArms, tbl₁) ∧
            tbl₁ = tbl₀ ++ ext ∧
            TableWellFormed tbl₁ ∧
            DefuncRelArms tbl₁ Δ Γ τScr arms foArms) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have ihE : ∀ Δ Γ e τ, sizeOf e < n → HasTypeWith Δ Γ e τ →
        ∀ tbl₀, TableWellFormed tbl₀ → ∃ fo tbl₁ ext,
          defuncExprWith Δ Γ e tbl₀ = some (fo, tbl₁) ∧
          tbl₁ = tbl₀ ++ ext ∧ TableWellFormed tbl₁ ∧ DefuncRelWith tbl₁ Δ Γ e fo :=
      fun Δ Γ e τ he ht ↦ (ih (sizeOf e) he).1 Δ Γ e τ (Nat.le_refl _) ht
    have ihL : ∀ Δ Γ es τs, sizeOf es < n → HasTypeList Δ Γ es τs →
        ∀ tbl₀, TableWellFormed tbl₀ → ∃ fos tbl₁ ext,
          defuncExprList Δ Γ es tbl₀ = some (fos, tbl₁) ∧
          tbl₁ = tbl₀ ++ ext ∧ TableWellFormed tbl₁ ∧ DefuncRelList tbl₁ Δ Γ es fos :=
      fun Δ Γ es τs hes ht ↦ (ih (sizeOf es) hes).2.1 Δ Γ es τs (Nat.le_refl _) ht
    have ihA : ∀ Δ Γ arms τScr τ, sizeOf arms < n → HasTypeArms Δ Γ arms τScr τ →
        ∀ tbl₀, TableWellFormed tbl₀ → ∃ foArms tbl₁ ext,
          defuncExprArms Δ Γ τScr arms tbl₀ = some (foArms, tbl₁) ∧
          tbl₁ = tbl₀ ++ ext ∧ TableWellFormed tbl₁ ∧ DefuncRelArms tbl₁ Δ Γ τScr arms foArms :=
      fun Δ Γ arms τScr τ ha ht ↦ (ih (sizeOf arms) ha).2.2 Δ Γ arms τScr τ (Nat.le_refl _) ht
    refine ⟨?_, ?_, ?_⟩
    · intro Δ Γ e τ he ht tbl₀ hwf
      cases ht with
      | unit Γ => exact ⟨.unit, tbl₀, [], rfl, (List.append_nil _).symm, hwf, .unit Γ⟩
      | var _ => exact ⟨.var _, tbl₀, [], rfl, (List.append_nil _).symm, hwf, .var _ _⟩
      | nil Γ τe => exact ⟨.nil, tbl₀, [], rfl, (List.append_nil _).symm, hwf, .nil Γ τe⟩
      | intLit Γ k =>
        exact ⟨.intLit k, tbl₀, [], rfl, (List.append_nil _).symm, hwf, .intLit Γ k⟩
      | boolLit Γ b =>
        exact ⟨.boolLit b, tbl₀, [], rfl, (List.append_nil _).symm, hwf, .boolLit Γ b⟩
      | floatLit Γ q =>
        exact ⟨.floatLit q, tbl₀, [], rfl, (List.append_nil _).symm, hwf, .floatLit Γ q⟩
      | pair h₁ h₂ =>
        rcases ihE Δ Γ _ _ (by simp at he; omega) h₁ tbl₀ hwf with
          ⟨fo₁, tbl₁, ext₁, hd₁, rfl, hwf₁, hr₁⟩
        rcases ihE Δ Γ _ _ (by simp at he; omega) h₂ (tbl₀ ++ ext₁) hwf₁ with
          ⟨fo₂, tbl₂, ext₂, hd₂, rfl, hwf₂, hr₂⟩
        exact ⟨.pair fo₁ fo₂, (tbl₀ ++ ext₁) ++ ext₂, ext₁ ++ ext₂,
          by simp [defuncExprWith, hd₁, hd₂], by rw [List.append_assoc], hwf₂,
          .pair hr₁.append_right hr₂⟩
      | tuple hes =>
        rcases ihL Δ Γ _ _ (by simp at he; omega) hes tbl₀ hwf with
          ⟨fos, tbl₁, ext₁, hd₁, rfl, hwf₁, hr₁⟩
        exact ⟨.tuple fos, tbl₀ ++ ext₁, ext₁,
          by simp [defuncExprWith, hd₁], rfl, hwf₁, .tuple hr₁⟩
      | adtCtor _ _ hes =>
        rcases ihL Δ Γ _ _ (by simp at he; omega) hes tbl₀ hwf with
          ⟨fos, tbl₁, ext₁, hd₁, rfl, hwf₁, hr₁⟩
        exact ⟨.adtCtor _ fos, tbl₀ ++ ext₁, ext₁,
          by simp [defuncExprWith, hd₁], rfl, hwf₁, .adtCtor hr₁⟩
      | @record _ _ _ fields _ _ _ _ _ hes =>
        have hsz : sizeOf (fields.map Prod.snd) < n := by
          have hle := sizeOf_map_snd_le fields
          simp at he; omega
        rcases ihL Δ Γ _ _ hsz hes tbl₀ hwf with ⟨fos, tbl₁, ext₁, hd₁, rfl, hwf₁, hr₁⟩
        exact ⟨.record ((fields.map Prod.fst).zip fos), tbl₀ ++ ext₁, ext₁,
          by simp [defuncExprWith, defuncExprFields_of_list hd₁], rfl, hwf₁,
          .record (defuncRelFields_of_list hr₁)⟩
      | proj h₁ _ _ _ =>
        rcases ihE Δ Γ _ _ (by simp at he; omega) h₁ tbl₀ hwf with
          ⟨fo₁, tbl₁, ext₁, hd₁, rfl, hwf₁, hr₁⟩
        exact ⟨.proj fo₁ _, tbl₀ ++ ext₁, ext₁,
          by simp [defuncExprWith, hd₁], rfl, hwf₁, .proj hr₁⟩
      | binOp h₁ h₂ =>
        rcases ihE Δ Γ _ _ (by simp at he; omega) h₁ tbl₀ hwf with
          ⟨fo₁, tbl₁, ext₁, hd₁, rfl, hwf₁, hr₁⟩
        rcases ihE Δ Γ _ _ (by simp at he; omega) h₂ (tbl₀ ++ ext₁) hwf₁ with
          ⟨fo₂, tbl₂, ext₂, hd₂, rfl, hwf₂, hr₂⟩
        exact ⟨.binOp _ fo₁ fo₂, (tbl₀ ++ ext₁) ++ ext₂, ext₁ ++ ext₂,
          by simp [defuncExprWith, hd₁, hd₂], by rw [List.append_assoc], hwf₂,
          .binOp hr₁.append_right hr₂⟩
      | cons h₁ h₂ =>
        rcases ihE Δ Γ _ _ (by simp at he; omega) h₁ tbl₀ hwf with
          ⟨fo₁, tbl₁, ext₁, hd₁, rfl, hwf₁, hr₁⟩
        rcases ihE Δ Γ _ _ (by simp at he; omega) h₂ (tbl₀ ++ ext₁) hwf₁ with
          ⟨fo₂, tbl₂, ext₂, hd₂, rfl, hwf₂, hr₂⟩
        exact ⟨.cons fo₁ fo₂, (tbl₀ ++ ext₁) ++ ext₂, ext₁ ++ ext₂,
          by simp [defuncExprWith, hd₁, hd₂], by rw [List.append_assoc], hwf₂,
          .cons hr₁.append_right hr₂⟩
      | seq h₁ h₂ =>
        rcases ihE Δ Γ _ _ (by simp at he; omega) h₁ tbl₀ hwf with
          ⟨fo₁, tbl₁, ext₁, hd₁, rfl, hwf₁, hr₁⟩
        rcases ihE Δ Γ _ _ (by simp at he; omega) h₂ (tbl₀ ++ ext₁) hwf₁ with
          ⟨fo₂, tbl₂, ext₂, hd₂, rfl, hwf₂, hr₂⟩
        exact ⟨.seq fo₁ fo₂, (tbl₀ ++ ext₁) ++ ext₂, ext₁ ++ ext₂,
          by simp [defuncExprWith, hd₁, hd₂], by rw [List.append_assoc], hwf₂,
          .seq hr₁.append_right hr₂⟩
      | letIn h₁ h₂ =>
        rcases ihE Δ Γ _ _ (by simp at he; omega) h₁ tbl₀ hwf with
          ⟨fo₁, tbl₁, ext₁, hd₁, rfl, hwf₁, hr₁⟩
        rcases ihE Δ _ _ _ (by simp at he; omega) h₂ (tbl₀ ++ ext₁) hwf₁ with
          ⟨fo₂, tbl₂, ext₂, hd₂, rfl, hwf₂, hr₂⟩
        exact ⟨.letIn _ fo₁ fo₂, (tbl₀ ++ ext₁) ++ ext₂, ext₁ ++ ext₂,
          by simp [defuncExprWith, hd₁, hd₂], by rw [List.append_assoc], hwf₂,
          .letIn hr₁.append_right hr₂⟩
      | @letRec _ fn x τ₁ τ₂ _ body rest hb hr =>
        rcases ihE Δ _ body _ (by simp at he; omega) hb tbl₀ hwf with
          ⟨foBody, tbl₁, ext₁, hdb, rfl, hwf₁, hrb⟩
        let fvs := (freeVarList (.lam x τ₁ τ₂ body)).filter (fun y ↦ decide (y ≠ fn))
        let entry : LamEntry :=
          ⟨(Δ.resolveTy τ₁, Δ.resolveTy τ₂), (tbl₀ ++ ext₁).length, fvs, some fn, x,
            foBody, defaultLamPost foBody⟩
        have hwfMid : TableWellFormed ((tbl₀ ++ ext₁) ++ [entry]) :=
          tableWellFormed_append_singleton hwf₁ rfl
        have hfindMid :
            findEntry ((tbl₀ ++ ext₁) ++ [entry]) (Δ.resolveTy τ₁, Δ.resolveTy τ₂)
              (tbl₀ ++ ext₁).length = some entry :=
          findEntry_append_singleton hwf₁ rfl
        rcases ihE Δ _ rest _ (by simp at he; omega) hr ((tbl₀ ++ ext₁) ++ [entry]) hwfMid with
          ⟨foRest, tbl₂, ext₂, hdr, rfl, hwf₂, hrr⟩
        refine ⟨.letIn fn (.ctor (Δ.resolveTy τ₁, Δ.resolveTy τ₂) (tbl₀ ++ ext₁).length
            (fvs.map FOExpr.var)) foRest,
          ((tbl₀ ++ ext₁) ++ [entry]) ++ ext₂, (ext₁ ++ [entry]) ++ ext₂, ?_,
          by simp [List.append_assoc], hwf₂, ?_⟩
        · simp only [defuncExprWith, hdb, fvs, entry, List.length_append,
            List.append_assoc] at hdr ⊢
          rw [hdr]
        · exact .letRec (findEntry_append_of_some hfindMid) rfl rfl rfl rfl
            hrb.append_right.append_right hrr
      | @matchList _ _ _ _ hx hxs _ _ hs hn hc =>
        have hinf : inferTypeWith Δ Γ _ = some (.list _) :=
          (inferTypeWith_eq_some_iff Δ Γ _ _).mpr hs
        rcases ihE Δ Γ _ _ (by simp at he; omega) hs tbl₀ hwf with
          ⟨fos, tbl₁, ext₁, hd₁, rfl, hwf₁, hr₁⟩
        rcases ihE Δ Γ _ _ (by simp at he; omega) hn (tbl₀ ++ ext₁) hwf₁ with
          ⟨fon, tbl₂, ext₂, hd₂, rfl, hwf₂, hr₂⟩
        rcases ihE Δ _ _ _ (by simp at he; omega) hc ((tbl₀ ++ ext₁) ++ ext₂) hwf₂ with
          ⟨foc, tbl₃, ext₃, hd₃, rfl, hwf₃, hr₃⟩
        exact ⟨.matchList fos fon hx hxs foc, ((tbl₀ ++ ext₁) ++ ext₂) ++ ext₃,
          (ext₁ ++ ext₂) ++ ext₃, by simp only [defuncExprWith, hinf, hd₁, hd₂, hd₃],
          by simp [List.append_assoc], hwf₃,
          .matchList hs hr₁.append_right.append_right hr₂.append_right hr₃⟩
      | @matchExpr _ scrut arms τScr _ hs hne harms =>
        have hinf : inferTypeWith Δ Γ scrut = some τScr :=
          (inferTypeWith_eq_some_iff Δ Γ scrut τScr).mpr hs
        rcases ihE Δ Γ scrut τScr (by simp at he; omega) hs tbl₀ hwf with
          ⟨foScr, tbl₁, ext₁, hd₁, rfl, hwf₁, hr₁⟩
        rcases ihA Δ Γ arms τScr _ (by simp at he; omega) harms (tbl₀ ++ ext₁) hwf₁ with
          ⟨foArms, tbl₂, ext₂, hd₂, rfl, hwf₂, hr₂⟩
        cases arms with
        | nil => exact absurd rfl hne
        | cons arm rest =>
          exact ⟨.matchExpr foScr foArms, (tbl₀ ++ ext₁) ++ ext₂, ext₁ ++ ext₂,
            by simp only [defuncExprWith, hinf, hd₁, hd₂],
            by rw [List.append_assoc], hwf₂,
            .matchExpr hs hr₁.append_right hr₂⟩
      | ite hc ht' hf' =>
        rcases ihE Δ Γ _ _ (by simp at he; omega) hc tbl₀ hwf with
          ⟨foc, tbl₁, ext₁, hd₁, rfl, hwf₁, hr₁⟩
        rcases ihE Δ Γ _ _ (by simp at he; omega) ht' (tbl₀ ++ ext₁) hwf₁ with
          ⟨fot, tbl₂, ext₂, hd₂, rfl, hwf₂, hr₂⟩
        rcases ihE Δ Γ _ _ (by simp at he; omega) hf' ((tbl₀ ++ ext₁) ++ ext₂) hwf₂ with
          ⟨fof, tbl₃, ext₃, hd₃, rfl, hwf₃, hr₃⟩
        exact ⟨.ite foc fot fof, ((tbl₀ ++ ext₁) ++ ext₂) ++ ext₃, (ext₁ ++ ext₂) ++ ext₃,
          by simp only [defuncExprWith, hd₁, hd₂, hd₃], by simp [List.append_assoc], hwf₃,
          .ite hr₁.append_right.append_right hr₂.append_right hr₃⟩
      | @lam _ x τ₁ τ₂ body hb =>
        rcases ihE Δ _ body _ (by simp at he; omega) hb tbl₀ hwf with
          ⟨foBody, tbl₁, ext₁, hdb, rfl, hwf₁, hrb⟩
        let fvs := freeVarList (.lam x τ₁ τ₂ body)
        let entry : LamEntry :=
          ⟨(Δ.resolveTy τ₁, Δ.resolveTy τ₂), (tbl₀ ++ ext₁).length, fvs, none, x,
            foBody, defaultLamPost foBody⟩
        have hwf₂ : TableWellFormed ((tbl₀ ++ ext₁) ++ [entry]) :=
          tableWellFormed_append_singleton hwf₁ rfl
        have hfind :
            findEntry ((tbl₀ ++ ext₁) ++ [entry]) (Δ.resolveTy τ₁, Δ.resolveTy τ₂)
              (tbl₀ ++ ext₁).length = some entry :=
          findEntry_append_singleton hwf₁ rfl
        exact ⟨.ctor (Δ.resolveTy τ₁, Δ.resolveTy τ₂) (tbl₀ ++ ext₁).length (fvs.map FOExpr.var),
          (tbl₀ ++ ext₁) ++ [entry], ext₁ ++ [entry],
          by simp [defuncExprWith, hdb, fvs, entry], by rw [List.append_assoc], hwf₂,
          .lam hfind rfl rfl rfl rfl hrb.append_right⟩
      | @lamAnnot _ x τ₁ τ₂ sp body hb =>
        rcases ihE Δ _ body _ (by simp at he; omega) hb tbl₀ hwf with
          ⟨foBody, tbl₁, ext₁, hdb, rfl, hwf₁, hrb⟩
        let fvs := freeVarList (.lamAnnot x τ₁ τ₂ sp body)
        let entry : LamEntry :=
          ⟨(Δ.resolveTy τ₁, Δ.resolveTy τ₂), (tbl₀ ++ ext₁).length, fvs, none, x,
            foBody, defuncGospelSpec Δ sp foBody⟩
        have hwf₂ : TableWellFormed ((tbl₀ ++ ext₁) ++ [entry]) :=
          tableWellFormed_append_singleton hwf₁ rfl
        have hfind :
            findEntry ((tbl₀ ++ ext₁) ++ [entry]) (Δ.resolveTy τ₁, Δ.resolveTy τ₂)
              (tbl₀ ++ ext₁).length = some entry :=
          findEntry_append_singleton hwf₁ rfl
        exact ⟨.ctor (Δ.resolveTy τ₁, Δ.resolveTy τ₂) (tbl₀ ++ ext₁).length (fvs.map FOExpr.var),
          (tbl₀ ++ ext₁) ++ [entry], ext₁ ++ [entry],
          by simp [defuncExprWith, hdb, fvs, entry], by rw [List.append_assoc], hwf₂,
          .lamAnnot hfind rfl rfl rfl rfl hrb.append_right⟩
      | app h₁ h₂ =>
        have hinf : inferTypeWith Δ Γ _ = some (.arrow _ _) :=
          (inferTypeWith_eq_some_iff Δ Γ _ _).mpr h₁
        rcases ihE Δ Γ _ _ (by simp at he; omega) h₁ tbl₀ hwf with
          ⟨fo₁, tbl₁, ext₁, hd₁, rfl, hwf₁, hr₁⟩
        rcases ihE Δ Γ _ _ (by simp at he; omega) h₂ (tbl₀ ++ ext₁) hwf₁ with
          ⟨fo₂, tbl₂, ext₂, hd₂, rfl, hwf₂, hr₂⟩
        exact ⟨.applyCall _ fo₁ fo₂, (tbl₀ ++ ext₁) ++ ext₂, ext₁ ++ ext₂,
          by simp [defuncExprWith, hinf, hd₁, hd₂], by rw [List.append_assoc], hwf₂,
          .app h₁ hr₁.append_right hr₂⟩
    · intro Δ Γ es τs hes ht tbl₀ hwf
      cases ht with
      | nil Γ => exact ⟨[], tbl₀, [], rfl, (List.append_nil _).symm, hwf, .nil Γ⟩
      | cons h₁ h₂ =>
        rcases ihE Δ Γ _ _ (by simp at hes; omega) h₁ tbl₀ hwf with
          ⟨fo, tbl₁, ext₁, hd₁, rfl, hwf₁, hr₁⟩
        rcases ihL Δ Γ _ _ (by simp at hes; omega) h₂ (tbl₀ ++ ext₁) hwf₁ with
          ⟨fos, tbl₂, ext₂, hd₂, rfl, hwf₂, hr₂⟩
        exact ⟨fo :: fos, (tbl₀ ++ ext₁) ++ ext₂, ext₁ ++ ext₂,
          by simp [defuncExprList, hd₁, hd₂], by rw [List.append_assoc], hwf₂,
          .cons hr₁.append_right hr₂⟩
    · intro Δ Γ arms τScr τ ha ht tbl₀ hwf
      cases ht with
      | nil Γ τScr => exact ⟨[], tbl₀, [], rfl, (List.append_nil _).symm, hwf, .nil Γ τScr⟩
      | cons hpat hrhs harms =>
        rcases ihE Δ _ _ _ (by simp at ha; omega) hrhs tbl₀ hwf with
          ⟨foRhs, tbl₁, ext₁, hd₁, rfl, hwf₁, hr₁⟩
        rcases ihA Δ Γ _ τScr _ (by simp at ha; omega) harms (tbl₀ ++ ext₁) hwf₁ with
          ⟨foArms, tbl₂, ext₂, hd₂, rfl, hwf₂, hr₂⟩
        exact ⟨(_, foRhs) :: foArms, (tbl₀ ++ ext₁) ++ ext₂, ext₁ ++ ext₂,
          by simp [defuncExprArms, hpat, hd₁, hd₂], by rw [List.append_assoc], hwf₂,
          .cons hpat hr₁.append_right hr₂⟩

/-- Every well-typed expression relative to `Δ` successfully compiles via `defuncExprWith`,
extending `tbl` monotonically and producing a `DefuncRelWith`-related first-order expression. -/
theorem defuncExprWith_of_hasType {Δ : TypeEnv} {Γ : VarTypeEnv} {e : Expr} {τ : Ty}
    (ht : HasTypeWith Δ Γ e τ) :
    ∀ (tbl₀ : ApplyTable), TableWellFormed tbl₀ →
      ∃ fo tbl₁ ext,
        defuncExprWith Δ Γ e tbl₀ = some (fo, tbl₁) ∧
        tbl₁ = tbl₀ ++ ext ∧
        TableWellFormed tbl₁ ∧
        DefuncRelWith tbl₁ Δ Γ e fo :=
  (defuncExprWith_of_hasType_aux (sizeOf e)).1 Δ Γ e τ (Nat.le_refl _) ht

/-- Every well-typed expression successfully compiles via `defuncExpr`, extending `tbl`
monotonically and producing a `DefuncRel`-related first-order expression. -/
theorem defuncExpr_of_hasType {Γ : VarTypeEnv} {e : Expr} {τ : Ty}
    (ht : HasType Γ e τ) :
    ∀ (tbl₀ : ApplyTable), TableWellFormed tbl₀ →
      ∃ fo tbl₁ ext,
        defuncExpr Γ e tbl₀ = some (fo, tbl₁) ∧
        tbl₁ = tbl₀ ++ ext ∧
        TableWellFormed tbl₁ ∧
        DefuncRel tbl₁ Γ e fo :=
  defuncExprWith_of_hasType ht

end Papers.arxiv_2011_14044
