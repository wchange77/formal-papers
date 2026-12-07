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

public import Papers.arxiv_2011_14044.CoreMLTyping

/-!
# Core ML Higher-Order Operational Semantics and Type Preservation

Formalizes the higher-order big-step operational semantics and type preservation theorem for the
full Appendix E core ML language (`Papers.arxiv_2011_14044.CoreML` and
`Papers.arxiv_2011_14044.CoreMLTyping`) from `arXiv:2011.14044v1`:

* Lexical environments (`lookupEnv`, `restrictEnv`, `pushEnvMany`).
* Higher-order runtime values `HOVal` (including floats, `n`-tuples, ADTs, records, closures,
  and recursive closures `recClosure`), pattern matching (`matchPatternHO`), and big-step
  semantics `HOEval`.
* Free-variable coincidence (`hoEval_env_congr`) and type preservation
  (`hoEval_preservation_with`, `hoEval_preservation`).

## Main definitions

* `Papers.arxiv_2011_14044.lookupEnv`, `restrictEnv`, `pushEnvMany`: Environment operations.
* `Papers.arxiv_2011_14044.HOVal`, `evalBinOpHO`, `matchPatternHO`, `HOEval`: Higher-order
  big-step operational semantics.
* `Papers.arxiv_2011_14044.ValHasTypeWith`, `ValHasType`: Runtime value typing.

## Main results

* `Papers.arxiv_2011_14044.hoEval_env_congr`: Free-variable coincidence for `HOEval`.
* `Papers.arxiv_2011_14044.hoEval_preservation_with`, `hoEval_preservation`: Type preservation.
-/

public section

namespace Papers.arxiv_2011_14044

/-! ### Environments and Higher-Order Big-Step Semantics -/

/-- Head-first environment lookup modeling lexical shadowing. -/
@[expose]
def lookupEnv {α : Type*} : List (String × α) → String → Option α
  | [], _ => none
  | (y, v) :: rest, x => if y = x then some v else lookupEnv rest x

/-- Equation lemma for `lookupEnv` on an empty environment. -/
@[simp] theorem lookupEnv_nil {α : Type*} (x : String) :
    lookupEnv ([] : List (String × α)) x = none := by simp [lookupEnv]

/-- Equation lemma for `lookupEnv` on a matching head entry. -/
@[simp] theorem lookupEnv_cons_self {α : Type*} (x : String) (v : α) (rest : List (String × α)) :
    lookupEnv ((x, v) :: rest) x = some v := by simp [lookupEnv]

/-- Equation lemma for `lookupEnv` on a non-matching head entry. -/
theorem lookupEnv_cons_ne {α : Type*} {x y : String} (v : α) (rest : List (String × α))
    (hne : y ≠ x) : lookupEnv ((y, v) :: rest) x = lookupEnv rest x := by
  simp [lookupEnv, hne]

/-- Push a list of bindings left-to-right onto a runtime environment, matching
`VarTypeEnv.pushMany`. -/
@[expose]
def pushEnvMany {α : Type*} (env : List (String × α)) : List (String × α) → List (String × α)
  | [] => env
  | (x, v) :: rest => pushEnvMany ((x, v) :: env) rest

/-- Restrict an environment to a deterministic list of variable names. -/
@[expose]
def restrictEnv {α : Type*} (vars : List String) (env : List (String × α)) : List (String × α) :=
  vars.filterMap (fun y ↦ (lookupEnv env y).map (fun v ↦ (y, v)))

/-- Lookup outside the restricted variable list returns `none`. -/
theorem lookupEnv_restrictEnv_of_notMem {α : Type*} {vars : List String}
    {env : List (String × α)} {z : String} (hz : z ∉ vars) :
    lookupEnv (restrictEnv vars env) z = none := by
  induction vars with
  | nil => simp [restrictEnv]
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at hz
    simp only [restrictEnv, List.filterMap_cons]
    cases h : lookupEnv env y with
    | none => simp only [Option.map_none]; exact ih hz.2
    | some v =>
      simp only [Option.map_some]
      rw [lookupEnv_cons_ne v _ (Ne.symm hz.1)]
      exact ih hz.2

/-- Lookup inside a duplicate-free restricted variable list matches the original environment. -/
theorem lookupEnv_restrictEnv_of_mem {α : Type*} {vars : List String}
    (hnodup : vars.Nodup) {env : List (String × α)} {z : String} (hz : z ∈ vars) :
    lookupEnv (restrictEnv vars env) z = lookupEnv env z := by
  induction vars with
  | nil => simp at hz
  | cons y ys ih =>
    rw [List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hz with rfl | hmem
    · simp only [restrictEnv, List.filterMap_cons]
      cases h : lookupEnv env z with
      | none =>
        simpa [restrictEnv] using lookupEnv_restrictEnv_of_notMem (env := env) hnodup.1
      | some v => simp
    · simp only [restrictEnv, List.filterMap_cons]
      cases h : lookupEnv env y with
      | none => simp only [Option.map_none]; exact ih hnodup.2 hmem
      | some v =>
        simp only [Option.map_some]
        have hne : y ≠ z := fun heq ↦ hnodup.1 (heq ▸ hmem)
        rw [lookupEnv_cons_ne v _ hne]
        exact ih hnodup.2 hmem

/-- Restriction depends only on lookups for variables in `vars`. -/
theorem restrictEnv_congr {α : Type*} (vars : List String)
    {env₁ env₂ : List (String × α)}
    (h : ∀ y ∈ vars, lookupEnv env₁ y = lookupEnv env₂ y) :
    restrictEnv vars env₁ = restrictEnv vars env₂ := by
  induction vars with
  | nil => rfl
  | cons y ys ih =>
    simp only [restrictEnv, List.filterMap_cons]
    have hrest : restrictEnv ys env₁ = restrictEnv ys env₂ :=
      ih (fun z hz ↦ h z (List.mem_cons_of_mem y hz))
    simp only [restrictEnv] at hrest
    rw [h y List.mem_cons_self]
    cases lookupEnv env₂ y <;> simp [hrest]

/-- Lookup in a zipped association list with duplicate-free keys retrieves the paired element. -/
theorem lookupEnv_zip_getElem {α : Type*} :
    ∀ {xs : List String} {vs : List α},
      xs.Nodup → (hlen : xs.length = vs.length) →
      ∀ (i : ℕ) (hi : i < xs.length),
        lookupEnv (xs.zip vs) xs[i] = some (vs[i]'(hlen ▸ hi))
  | [], _, _, _, i, hi => by simp at hi
  | x :: xs, v :: vs, hnd, hlen, 0, _ => by simp
  | x :: xs, v :: vs, hnd, hlen, i + 1, hi => by
    rw [List.nodup_cons] at hnd
    have hlt : i < xs.length := by simp at hi; omega
    have hne : x ≠ xs[i] := fun heq ↦ hnd.1 (heq ▸ List.getElem_mem hlt)
    simp only [List.zip_cons_cons, List.getElem_cons_succ]
    rw [lookupEnv_cons_ne v _ hne]
    exact lookupEnv_zip_getElem hnd.2 (by simpa using hlen) i hlt

/-- Higher-order runtime values covering the full Appendix E language. -/
inductive HOVal : Type where
  /-- Unit value. -/
  | unit : HOVal
  /-- Integer value. -/
  | int (n : ℤ) : HOVal
  /-- Boolean value. -/
  | bool (b : Bool) : HOVal
  /-- Floating-point value (modeled as `ℚ`). -/
  | float (q : ℚ) : HOVal
  /-- List value. -/
  | list (xs : List HOVal) : HOVal
  /-- Pair value. -/
  | pair (v₁ v₂ : HOVal) : HOVal
  /-- General `n`-tuple value. -/
  | tuple (vs : List HOVal) : HOVal
  /-- ADT constructor value `C (v₁, ..., vₙ)`. -/
  | adt (ctorName : String) (fields : List HOVal) : HOVal
  /-- Record value `{ f₁ = v₁; ... }`. -/
  | record (fields : List (String × HOVal)) : HOVal
  /-- Function closure capturing free variables, parameter, arrow type, and body. -/
  | closure (env : List (String × HOVal)) (x : String) (argTy retTy : Ty) (body : Expr) : HOVal
  /-- Recursive closure capturing free variables, self name, parameter, arrow type, and body. -/
  | recClosure (env : List (String × HOVal)) (fn x : String)
      (argTy retTy : Ty) (body : Expr) : HOVal

/-- Evaluation of binary operators on `HOVal`, guarding integer and rational division against
division by zero. -/
@[expose]
def evalBinOpHO : BinOp → HOVal → HOVal → Option HOVal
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

/-- Exact characterization of `evalBinOpHO op v₁ v₂ = some v`. -/
theorem evalBinOpHO_eq_some_iff (op : BinOp) (v₁ v₂ v : HOVal) :
    evalBinOpHO op v₁ v₂ = some v ↔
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
    cases op <;> cases v₁ <;> cases v₂ <;> simp only [evalBinOpHO, reduceCtorEq] at h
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
      simp [evalBinOpHO, *]

/-- Equation lemma for `evalBinOpHO .add` on integer values. -/
@[simp] theorem evalBinOpHO_add (a b : ℤ) :
    evalBinOpHO .add (.int a) (.int b) = some (.int (a + b)) := by simp [evalBinOpHO]

/-- Equation lemma for `evalBinOpHO .fmul` on rational values. -/
@[simp] theorem evalBinOpHO_fmul (a b : ℚ) :
    evalBinOpHO .fmul (.float a) (.float b) = some (.float (a * b)) := by simp [evalBinOpHO]

/-- Equation lemma for `evalBinOpHO .sub` on integer values. -/
@[simp] theorem evalBinOpHO_sub (a b : ℤ) :
    evalBinOpHO .sub (.int a) (.int b) = some (.int (a - b)) := by simp [evalBinOpHO]

/-- Equation lemma for `evalBinOpHO .eq` on integer values. -/
@[simp] theorem evalBinOpHO_eq (a b : ℤ) :
    evalBinOpHO .eq (.int a) (.int b) = some (.bool (decide (a = b))) := by simp [evalBinOpHO]

/-- Equation lemma for `evalBinOpHO .mul` on integer values. -/
@[simp] theorem evalBinOpHO_mul (a b : ℤ) :
    evalBinOpHO .mul (.int a) (.int b) = some (.int (a * b)) := rfl

/-- Equation lemma for `evalBinOpHO .div` on non-zero integer divisor. -/
theorem evalBinOpHO_div {a b : ℤ} (hne : b ≠ 0) :
    evalBinOpHO .div (.int a) (.int b) = some (.int (a / b)) := by simp [evalBinOpHO, hne]

/-- Equation lemma for `evalBinOpHO .fadd` on rational values. -/
@[simp] theorem evalBinOpHO_fadd (a b : ℚ) :
    evalBinOpHO .fadd (.float a) (.float b) = some (.float (a + b)) := rfl

/-- Equation lemma for `evalBinOpHO .fsub` on rational values. -/
@[simp] theorem evalBinOpHO_fsub (a b : ℚ) :
    evalBinOpHO .fsub (.float a) (.float b) = some (.float (a - b)) := rfl

/-- Equation lemma for `evalBinOpHO .fdiv` on non-zero rational divisor. -/
theorem evalBinOpHO_fdiv {a b : ℚ} (hne : b ≠ 0) :
    evalBinOpHO .fdiv (.float a) (.float b) = some (.float (a / b)) := by simp [evalBinOpHO, hne]

/-- Equation lemma for `evalBinOpHO .and` on boolean values. -/
@[simp] theorem evalBinOpHO_and (a b : Bool) :
    evalBinOpHO .and (.bool a) (.bool b) = some (.bool (a && b)) := rfl

/-- Equation lemma for `evalBinOpHO .or` on boolean values. -/
@[simp] theorem evalBinOpHO_or (a b : Bool) :
    evalBinOpHO .or (.bool a) (.bool b) = some (.bool (a || b)) := rfl

/-- Equation lemma for `pushEnvMany` on `[]`. -/
@[simp] theorem pushEnvMany_nil {α : Type*} (env : List (String × α)) :
    pushEnvMany env [] = env := rfl

/-- Equation lemma for `pushEnvMany` on cons. -/
@[simp] theorem pushEnvMany_cons {α : Type*} (env : List (String × α)) (x : String) (v : α)
    (rest : List (String × α)) :
    pushEnvMany env ((x, v) :: rest) = pushEnvMany ((x, v) :: env) rest := rfl

mutual
  /-- Computable pattern matching on higher-order runtime values. -/
  @[expose]
  def matchPatternHO : Pattern → HOVal → Option (List (String × HOVal))
    | .unit, .unit => some []
    | .wildcard, _ => some []
    | .var x _, v => some [(x, v)]
    | .intLit n, .int m => if n = m then some [] else none
    | .boolLit b, .bool c => if b = c then some [] else none
    | .floatLit q, .float r => if q = r then some [] else none
    | .nil, .list [] => some []
    | .cons p₁ p₂, .list (hd :: tl) =>
        match matchPatternHO p₁ hd, matchPatternHO p₂ (.list tl) with
        | some b₁, some b₂ => some (b₁ ++ b₂)
        | _, _ => none
    | .tuple [p₁, p₂], .pair v₁ v₂ =>
        match matchPatternHO p₁ v₁, matchPatternHO p₂ v₂ with
        | some b₁, some b₂ => some (b₁ ++ b₂)
        | _, _ => none
    | .tuple ps, .tuple vs => matchPatternHOList ps vs
    | .ctor c _ ps, .adt c' vs =>
        if c = c' then matchPatternHOList ps vs else none
    | _, _ => none

  /-- Pointwise higher-order pattern matching. -/
  @[expose]
  def matchPatternHOList : List Pattern → List HOVal → Option (List (String × HOVal))
    | [], [] => some []
    | p :: ps, v :: vs =>
        match matchPatternHO p v, matchPatternHOList ps vs with
        | some b, some bs => some (b ++ bs)
        | _, _ => none
    | _, _ => none
end

mutual
  /-- Higher-order call-by-value big-step operational semantics `HOEval env e v`. -/
  inductive HOEval : List (String × HOVal) → Expr → HOVal → Prop where
    /-- Unit literal evaluation. -/
    | unit (env : List (String × HOVal)) : HOEval env .unit .unit
    /-- Variable lookup. -/
    | var {env : List (String × HOVal)} {x : String} {v : HOVal}
        (h : lookupEnv env x = some v) : HOEval env (.var x) v
    /-- Empty list evaluation. -/
    | nil (env : List (String × HOVal)) (τ : Ty) : HOEval env (.nil τ) (.list [])
    /-- Integer literal evaluation. -/
    | intLit (env : List (String × HOVal)) (n : ℤ) : HOEval env (.intLit n) (.int n)
    /-- Boolean literal evaluation. -/
    | boolLit (env : List (String × HOVal)) (b : Bool) : HOEval env (.boolLit b) (.bool b)
    /-- Floating-point literal evaluation. -/
    | floatLit (env : List (String × HOVal)) (q : ℚ) : HOEval env (.floatLit q) (.float q)
    /-- Pair evaluation. -/
    | pair {env : List (String × HOVal)} {e₁ e₂ : Expr} {v₁ v₂ : HOVal}
        (h₁ : HOEval env e₁ v₁) (h₂ : HOEval env e₂ v₂) :
        HOEval env (.pair e₁ e₂) (.pair v₁ v₂)
    /-- General `n`-tuple evaluation. -/
    | tuple {env : List (String × HOVal)} {es : List Expr} {vs : List HOVal}
        (hes : HOEvalList env es vs) : HOEval env (.tuple es) (.tuple vs)
    /-- ADT constructor evaluation. -/
    | adtCtor {env : List (String × HOVal)} {c : String} {tyArgs : List Ty}
        {es : List Expr} {vs : List HOVal}
        (hes : HOEvalList env es vs) : HOEval env (.adtCtor c tyArgs es) (.adt c vs)
    /-- Record construction evaluation. -/
    | record {env : List (String × HOVal)} {tn : String} {tyArgs : List Ty}
        {fields : List (String × Expr)} {fvals : List HOVal}
        (hes : HOEvalList env (fields.map Prod.snd) fvals) :
        HOEval env (.record tn tyArgs fields) (.record ((fields.map Prod.fst).zip fvals))
    /-- Record projection evaluation. -/
    | proj {env : List (String × HOVal)} {e : Expr} {field : String}
        {rfields : List (String × HOVal)} {v : HOVal}
        (he : HOEval env e (.record rfields))
        (hf : lookupEnv rfields field = some v) :
        HOEval env (.proj e field) v
    /-- Binary operator evaluation. -/
    | binOp {env : List (String × HOVal)} {op : BinOp} {e₁ e₂ : Expr} {v₁ v₂ v : HOVal}
        (h₁ : HOEval env e₁ v₁) (h₂ : HOEval env e₂ v₂)
        (hop : evalBinOpHO op v₁ v₂ = some v) :
        HOEval env (.binOp op e₁ e₂) v
    /-- List cons evaluation. -/
    | cons {env : List (String × HOVal)} {e₁ e₂ : Expr} {hd : HOVal} {tl : List HOVal}
        (h₁ : HOEval env e₁ hd) (h₂ : HOEval env e₂ (.list tl)) :
        HOEval env (.cons e₁ e₂) (.list (hd :: tl))
    /-- Sequencing evaluation. -/
    | seq {env : List (String × HOVal)} {e₁ e₂ : Expr} {v₁ v₂ : HOVal}
        (h₁ : HOEval env e₁ v₁) (h₂ : HOEval env e₂ v₂) :
        HOEval env (.seq e₁ e₂) v₂
    /-- Let-binding evaluation. -/
    | letIn {env : List (String × HOVal)} {x : String} {τ : Ty} {e₁ e₂ : Expr} {v₁ v₂ : HOVal}
        (h₁ : HOEval env e₁ v₁) (h₂ : HOEval ((x, v₁) :: env) e₂ v₂) :
        HOEval env (.letIn x τ e₁ e₂) v₂
    /-- Recursive function binding evaluation. -/
    | letRec {env : List (String × HOVal)} {fn x : String} {τ₁ τ₂ : Ty}
        {body rest : Expr} {v : HOVal}
        (hrest : HOEval
          ((fn, .recClosure (restrictEnv (freeVarList (.lam x τ₁ τ₂ body) |>.filter
            (fun y ↦ decide (y ≠ fn))) env) fn x τ₁ τ₂ body) :: env) rest v) :
        HOEval env (.letRec fn x τ₁ τ₂ body rest) v
    /-- Pattern match on empty list. -/
    | matchNil {env : List (String × HOVal)} {s nb cb : Expr} {hx hxs : String} {v : HOVal}
        (hs : HOEval env s (.list [])) (hn : HOEval env nb v) :
        HOEval env (.matchList s nb hx hxs cb) v
    /-- Pattern match on cons list. -/
    | matchCons {env : List (String × HOVal)} {s nb cb : Expr} {hx hxs : String}
        {hd v : HOVal} {tl : List HOVal}
        (hs : HOEval env s (.list (hd :: tl)))
        (hc : HOEval ((hxs, .list tl) :: (hx, hd) :: env) cb v) :
        HOEval env (.matchList s nb hx hxs cb) v
    /-- General pattern match evaluation. -/
    | matchExpr {env : List (String × HOVal)} {scrut : Expr} {arms : List (Pattern × Expr)}
        {sv v : HOVal}
        (hs : HOEval env scrut sv)
        (harms : HOEvalMatchArms env arms sv v) :
        HOEval env (.matchExpr scrut arms) v
    /-- Conditional true branch. -/
    | iteTrue {env : List (String × HOVal)} {c t f : Expr} {v : HOVal}
        (hc : HOEval env c (.bool true)) (ht : HOEval env t v) :
        HOEval env (.ite c t f) v
    /-- Conditional false branch. -/
    | iteFalse {env : List (String × HOVal)} {c t f : Expr} {v : HOVal}
        (hc : HOEval env c (.bool false)) (hf : HOEval env f v) :
        HOEval env (.ite c t f) v
    /-- Lambda evaluation capturing only its free variables. -/
    | lam (env : List (String × HOVal)) (x : String) (τ₁ τ₂ : Ty) (body : Expr) :
        HOEval env (.lam x τ₁ τ₂ body)
          (.closure (restrictEnv (freeVarList (.lam x τ₁ τ₂ body)) env) x τ₁ τ₂ body)
    /-- GOSPEL-annotated lambda evaluation capturing only its free variables. -/
    | lamAnnot (env : List (String × HOVal)) (x : String) (τ₁ τ₂ : Ty) (sp : GospelSpec)
        (body : Expr) :
        HOEval env (.lamAnnot x τ₁ τ₂ sp body)
          (.closure (restrictEnv (freeVarList (.lamAnnot x τ₁ τ₂ sp body)) env) x τ₁ τ₂ body)
    /-- Non-recursive function application. -/
    | app {env cenv : List (String × HOVal)} {e₁ e₂ body : Expr} {x : String} {τ₁ τ₂ : Ty}
        {v₂ v : HOVal}
        (h₁ : HOEval env e₁ (.closure cenv x τ₁ τ₂ body))
        (h₂ : HOEval env e₂ v₂)
        (hb : HOEval ((x, v₂) :: cenv) body v) :
        HOEval env (.app e₁ e₂) v
    /-- Recursive function application. -/
    | appRec {env cenv : List (String × HOVal)} {e₁ e₂ body : Expr} {fn x : String}
        {τ₁ τ₂ : Ty} {v₂ v : HOVal}
        (h₁ : HOEval env e₁ (.recClosure cenv fn x τ₁ τ₂ body))
        (h₂ : HOEval env e₂ v₂)
        (hb : HOEval ((x, v₂) :: (fn, .recClosure cenv fn x τ₁ τ₂ body) :: cenv) body v) :
        HOEval env (.app e₁ e₂) v

  /-- Pointwise higher-order evaluation of an expression list. -/
  inductive HOEvalList : List (String × HOVal) → List Expr → List HOVal → Prop where
    | nil (env : List (String × HOVal)) : HOEvalList env [] []
    | cons {env : List (String × HOVal)} {e : Expr} {es : List Expr}
        {v : HOVal} {vs : List HOVal}
        (he : HOEval env e v) (hes : HOEvalList env es vs) :
        HOEvalList env (e :: es) (v :: vs)

  /-- First-match big-step evaluation of pattern-match arms. -/
  inductive HOEvalMatchArms :
      List (String × HOVal) → List (Pattern × Expr) → HOVal → HOVal → Prop where
    | matchHit {env : List (String × HOVal)} {p : Pattern} {rhs : Expr}
        {arms : List (Pattern × Expr)} {sv v : HOVal} {binds : List (String × HOVal)}
        (hpat : matchPatternHO p sv = some binds)
        (hrhs : HOEval (pushEnvMany env binds) rhs v) :
        HOEvalMatchArms env ((p, rhs) :: arms) sv v
    | matchMiss {env : List (String × HOVal)} {p : Pattern} {rhs : Expr}
        {arms : List (Pattern × Expr)} {sv v : HOVal}
        (hpat : matchPatternHO p sv = none)
        (hrest : HOEvalMatchArms env arms sv v) :
        HOEvalMatchArms env ((p, rhs) :: arms) sv v
end

private theorem matchPatternHO_keys_aux :
    ∀ n : ℕ,
      (∀ (p : Pattern) (v : HOVal) (binds : List (String × HOVal)), sizeOf p ≤ n →
        matchPatternHO p v = some binds → binds.map Prod.fst = p.boundVarNames) ∧
      (∀ (ps : List Pattern) (vs : List HOVal) (binds : List (String × HOVal)), sizeOf ps ≤ n →
        matchPatternHOList ps vs = some binds →
          binds.map Prod.fst = (ps.flatMap Pattern.boundVars).map Prod.fst) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine ⟨?_, ?_⟩
    · intro p v binds hp hm
      cases p with
      | unit =>
        cases v <;> simp only [matchPatternHO, reduceCtorEq] at hm
        cases hm; simp
      | wildcard => simp only [matchPatternHO] at hm; cases hm; simp
      | var x τ => simp only [matchPatternHO] at hm; cases hm; simp
      | intLit k =>
        cases v <;> simp only [matchPatternHO, reduceCtorEq] at hm
        split_ifs at hm; cases hm; simp
      | boolLit b =>
        cases v <;> simp only [matchPatternHO, reduceCtorEq] at hm
        split_ifs at hm; cases hm; simp
      | floatLit q =>
        cases v <;> simp only [matchPatternHO, reduceCtorEq] at hm
        split_ifs at hm; cases hm; simp
      | nil =>
        cases v with
        | list xs =>
          cases xs <;> simp only [matchPatternHO, reduceCtorEq] at hm
          cases hm; simp
        | _ => simp only [matchPatternHO, reduceCtorEq] at hm
      | cons p₁ p₂ =>
        cases v with
        | list xs =>
          cases xs with
          | nil => simp [matchPatternHO] at hm
          | cons hd tl =>
            simp only [matchPatternHO] at hm
            cases h₁ : matchPatternHO p₁ hd with
            | none => rw [h₁] at hm; simp at hm
            | some b₁ =>
              cases h₂ : matchPatternHO p₂ (.list tl) with
              | none => rw [h₁, h₂] at hm; simp at hm
              | some b₂ =>
                rw [h₁, h₂] at hm; simp only [Option.some.injEq] at hm; subst hm
                have e₁ := (ih (sizeOf p₁) (by simp_all; omega)).1 p₁ hd b₁ (Nat.le_refl _) h₁
                have e₂ := (ih (sizeOf p₂) (by simp_all; omega)).1 p₂ (.list tl) b₂
                  (Nat.le_refl _) h₂
                simpa [List.map_append] using congrArg₂ (· ++ ·) e₁ e₂
        | _ => simp [matchPatternHO] at hm
      | tuple ps =>
        cases v with
        | pair v₁ v₂ =>
          cases ps with
          | nil => simp [matchPatternHO] at hm
          | cons p₁ rest =>
            cases rest with
            | nil => simp [matchPatternHO] at hm
            | cons p₂ rest₂ =>
              cases rest₂ with
              | cons _ _ => simp [matchPatternHO] at hm
              | nil =>
                simp only [matchPatternHO] at hm
                cases h₁ : matchPatternHO p₁ v₁ with
                | none => rw [h₁] at hm; simp at hm
                | some b₁ =>
                  cases h₂ : matchPatternHO p₂ v₂ with
                  | none => rw [h₁, h₂] at hm; simp at hm
                  | some b₂ =>
                    rw [h₁, h₂] at hm; simp only [Option.some.injEq] at hm; subst hm
                    have e₁ := (ih (sizeOf p₁) (by simp_all; omega)).1 p₁ v₁ b₁
                      (Nat.le_refl _) h₁
                    have e₂ := (ih (sizeOf p₂) (by simp_all; omega)).1 p₂ v₂ b₂
                      (Nat.le_refl _) h₂
                    rw [Pattern.boundVarNames_def] at e₁ e₂
                    simpa [List.map_append] using congrArg₂ (· ++ ·) e₁ e₂
        | tuple vs =>
          simp only [matchPatternHO] at hm
          cases ps with
          | nil =>
            have eL := (ih (sizeOf ([] : List Pattern)) (by simp_all; omega)).2
              [] vs binds (Nat.le_refl _) hm
            simpa using eL
          | cons p₁ rest =>
            cases rest with
            | nil =>
              have eL := (ih (sizeOf [p₁]) (by simp_all; omega)).2
                [p₁] vs binds (Nat.le_refl _) hm
              simpa using eL
            | cons p₂ rest₂ =>
              cases rest₂ with
              | nil =>
                have eL := (ih (sizeOf [p₁, p₂]) (by simp_all; omega)).2
                  [p₁, p₂] vs binds (Nat.le_refl _) hm
                simpa using eL
              | cons p₃ rest₃ =>
                have eL := (ih (sizeOf (p₁ :: p₂ :: p₃ :: rest₃)) (by simp_all; omega)).2
                  (p₁ :: p₂ :: p₃ :: rest₃) vs binds (Nat.le_refl _) hm
                simpa using eL
        | _ =>
          cases ps with
          | nil => simp [matchPatternHO] at hm
          | cons _ r => cases r with | nil => simp [matchPatternHO] at hm | cons _ r₂ =>
            cases r₂ <;> simp [matchPatternHO] at hm
      | ctor c tyArgs ps =>
        cases v with
        | adt c' vs =>
          simp only [matchPatternHO] at hm
          split_ifs at hm
          have eL := (ih (sizeOf ps) (by simp_all; omega)).2 ps vs binds (Nat.le_refl _) hm
          simpa using eL
        | _ => simp [matchPatternHO] at hm
    · intro ps vs binds hps hm
      cases ps with
      | nil =>
        cases vs <;> simp only [matchPatternHOList, reduceCtorEq] at hm
        cases hm; simp
      | cons p ps =>
        cases vs with
        | nil => simp [matchPatternHOList] at hm
        | cons v vs =>
          simp only [matchPatternHOList] at hm
          cases h₁ : matchPatternHO p v with
          | none => rw [h₁] at hm; simp at hm
          | some b₁ =>
            cases h₂ : matchPatternHOList ps vs with
            | none => rw [h₁, h₂] at hm; simp at hm
            | some b₂ =>
              rw [h₁, h₂] at hm; simp only [Option.some.injEq] at hm; subst hm
              have e₁ := (ih (sizeOf p) (by simp_all; omega)).1 p v b₁ (Nat.le_refl _) h₁
              have e₂ := (ih (sizeOf ps) (by simp_all; omega)).2 ps vs b₂ (Nat.le_refl _) h₂
              rw [Pattern.boundVarNames_def] at e₁
              simp only [List.flatMap_cons, List.map_append]
              exact congrArg₂ (· ++ ·) e₁ e₂

/-- Variable names bound by `matchPatternHO` agree with `p.boundVarNames`. -/
theorem matchPatternHO_keys {p : Pattern} {v : HOVal} {binds : List (String × HOVal)}
    (h : matchPatternHO p v = some binds) : binds.map Prod.fst = p.boundVarNames :=
  (matchPatternHO_keys_aux (sizeOf p)).1 p v binds (Nat.le_refl _) h

private theorem pushEnvMany_agree {α : Type*} :
    ∀ {env₁ env₂ : List (String × α)} {binds : List (String × α)} {S : Finset String},
      (∀ y ∈ (binds.map Prod.fst).foldr (fun k s ↦ s.erase k) S,
        lookupEnv env₁ y = lookupEnv env₂ y) →
      ∀ y ∈ S, lookupEnv (pushEnvMany env₁ binds) y = lookupEnv (pushEnvMany env₂ binds) y
  | _, _, [], _, hagree, y, hy => hagree y hy
  | env₁, env₂, (x, v) :: rest, S, hagree, y, hy => by
    simp only [pushEnvMany_cons]
    refine pushEnvMany_agree (env₁ := (x, v) :: env₁) (env₂ := (x, v) :: env₂) (fun z hz ↦ ?_) y hy
    rw [mem_foldr_finsetErase] at hz
    by_cases hzx : z = x
    · subst hzx; simp
    · rw [lookupEnv_cons_ne v env₁ (Ne.symm hzx), lookupEnv_cons_ne v env₂ (Ne.symm hzx)]
      apply hagree z
      rw [mem_foldr_finsetErase]
      exact ⟨hz.1, by simp [hz.2, hzx]⟩

/-- Free-variable coincidence theorem: `HOEval` depends only on the values bound to variables in
`freeVars e`. -/
theorem hoEval_env_congr {env₁ env₂ : List (String × HOVal)} {e : Expr} {v : HOVal}
    (heval : HOEval env₁ e v)
    (hagree : ∀ y ∈ freeVars e, lookupEnv env₁ y = lookupEnv env₂ y) :
    HOEval env₂ e v := by
  refine @HOEval.rec
    (motive_1 := fun env₁ e v _ ↦
      ∀ {env₂ : List (String × HOVal)},
        (∀ y ∈ freeVars e, lookupEnv env₁ y = lookupEnv env₂ y) → HOEval env₂ e v)
    (motive_2 := fun env₁ es vs _ ↦
      ∀ {env₂ : List (String × HOVal)},
        (∀ y ∈ freeVarsList es, lookupEnv env₁ y = lookupEnv env₂ y) → HOEvalList env₂ es vs)
    (motive_3 := fun env₁ arms sv v _ ↦
      ∀ {env₂ : List (String × HOVal)},
        (∀ y ∈ freeVarsArms arms, lookupEnv env₁ y = lookupEnv env₂ y) →
        HOEvalMatchArms env₂ arms sv v)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ env₁ e v heval env₂ hagree
  · intro env₁ env₂ _; exact .unit env₂
  · intro env₁ x v hlk env₂ hagree
    have heq := hagree x (by simp)
    rw [hlk] at heq; exact .var heq.symm
  · intro env₁ τ env₂ _; exact .nil env₂ τ
  · intro env₁ n env₂ _; exact .intLit env₂ n
  · intro env₁ b env₂ _; exact .boolLit env₂ b
  · intro env₁ q env₂ _; exact .floatLit env₂ q
  · intro env₁ e₁ e₂ v₁ v₂ _ _ ih₁ ih₂ env₂ hagree
    exact .pair (ih₁ fun y hy ↦ hagree y (by simp [hy]))
      (ih₂ fun y hy ↦ hagree y (by simp [hy]))
  · intro env₁ es vs _ ihL env₂ hagree; exact .tuple (ihL hagree)
  · intro env₁ c tyArgs es vs _ ihL env₂ hagree; exact .adtCtor (ihL hagree)
  · intro env₁ tn tyArgs fields fvals _ ihL env₂ hagree
    refine .record (ihL fun y hy ↦ hagree y ?_)
    rw [freeVars_record, freeVarsFields_eq_list]; exact hy
  · intro env₁ e field rfields v _ hf ih env₂ hagree; exact .proj (ih hagree) hf
  · intro env₁ op e₁ e₂ v₁ v₂ v _ _ hop ih₁ ih₂ env₂ hagree
    exact .binOp (ih₁ fun y hy ↦ hagree y (by simp [hy]))
      (ih₂ fun y hy ↦ hagree y (by simp [hy])) hop
  · intro env₁ e₁ e₂ hd tl _ _ ih₁ ih₂ env₂ hagree
    exact .cons (ih₁ fun y hy ↦ hagree y (by simp [hy]))
      (ih₂ fun y hy ↦ hagree y (by simp [hy]))
  · intro env₁ e₁ e₂ v₁ v₂ _ _ ih₁ ih₂ env₂ hagree
    exact .seq (ih₁ fun y hy ↦ hagree y (by simp [hy]))
      (ih₂ fun y hy ↦ hagree y (by simp [hy]))
  · intro env₁ x τ e₁ e₂ v₁ v₂ _ _ ih₁ ih₂ env₂ hagree
    refine .letIn (ih₁ fun y hy ↦ hagree y (by simp [hy])) (ih₂ fun y hy ↦ ?_)
    by_cases hyx : y = x
    · subst hyx; simp
    · rw [lookupEnv_cons_ne v₁ env₁ (Ne.symm hyx), lookupEnv_cons_ne v₁ env₂ (Ne.symm hyx)]
      exact hagree y (by simp [hy, hyx])
  · intro env₁ fn x τ₁ τ₂ body rest v _ ihr env₂ hagree
    have hrest := restrictEnv_congr
      ((freeVarList (.lam x τ₁ τ₂ body)).filter (fun y ↦ !decide (y = fn)))
      (env₁ := env₁) (env₂ := env₂) (fun y hy ↦ by
        simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
          mem_freeVarList_iff, freeVars_lam, Finset.mem_erase] at hy
        exact hagree y (by simp [hy.1.1, hy.1.2, hy.2]))
    refine .letRec (ihr fun y hy ↦ ?_)
    by_cases hyf : y = fn
    · subst hyf; simp [hrest]
    · rw [lookupEnv_cons_ne _ env₁ (Ne.symm hyf), lookupEnv_cons_ne _ env₂ (Ne.symm hyf)]
      exact hagree y (by simp [hy, hyf])
  · intro env₁ s nb cb hx hxs v _ _ ihs ihn env₂ hagree
    exact .matchNil (ihs fun y hy ↦ hagree y (by simp [hy]))
      (ihn fun y hy ↦ hagree y (by simp [hy]))
  · intro env₁ s nb cb hx hxs hd v tl _ _ ihs ihc env₂ hagree
    refine .matchCons (ihs fun y hy ↦ hagree y (by simp [hy])) (ihc fun y hy ↦ ?_)
    by_cases hy2 : y = hxs
    · subst hy2; simp
    · rw [lookupEnv_cons_ne _ _ (Ne.symm hy2), lookupEnv_cons_ne _ _ (Ne.symm hy2)]
      by_cases hy1 : y = hx
      · subst hy1; simp
      · rw [lookupEnv_cons_ne _ _ (Ne.symm hy1), lookupEnv_cons_ne _ _ (Ne.symm hy1)]
        exact hagree y (by simp [hy, hy1, hy2])
  · intro env₁ scrut arms sv v _ _ ihs iha env₂ hagree
    exact .matchExpr (ihs fun y hy ↦ hagree y (by simp [hy]))
      (iha fun y hy ↦ hagree y (by simp [hy]))
  · intro env₁ c t f v _ _ ihc iht env₂ hagree
    exact .iteTrue (ihc fun y hy ↦ hagree y (by simp [hy]))
      (iht fun y hy ↦ hagree y (by simp [hy]))
  · intro env₁ c t f v _ _ ihc ihf env₂ hagree
    exact .iteFalse (ihc fun y hy ↦ hagree y (by simp [hy]))
      (ihf fun y hy ↦ hagree y (by simp [hy]))
  · intro env₁ x τ₁ τ₂ body env₂ hagree
    rw [restrictEnv_congr (freeVarList (.lam x τ₁ τ₂ body))
      (fun y hy ↦ hagree y ((mem_freeVarList_iff _ y).mp hy))]
    exact .lam env₂ x τ₁ τ₂ body
  · intro env₁ x τ₁ τ₂ sp body env₂ hagree
    rw [restrictEnv_congr (freeVarList (.lamAnnot x τ₁ τ₂ sp body))
      (fun y hy ↦ hagree y ((mem_freeVarList_iff _ y).mp hy))]
    exact .lamAnnot env₂ x τ₁ τ₂ sp body
  · intro env₁ cenv e₁ e₂ body x τ₁ τ₂ v₂ v _ _ _ ih₁ ih₂ _ env₂ hagree
    exact .app (ih₁ fun y hy ↦ hagree y (by simp [hy]))
      (ih₂ fun y hy ↦ hagree y (by simp [hy])) ‹_›
  · intro env₁ cenv e₁ e₂ body fn x τ₁ τ₂ v₂ v _ _ _ ih₁ ih₂ _ env₂ hagree
    exact .appRec (ih₁ fun y hy ↦ hagree y (by simp [hy]))
      (ih₂ fun y hy ↦ hagree y (by simp [hy])) ‹_›
  · intro env₁ env₂ _; exact .nil env₂
  · intro env₁ e es v vs _ _ ihe ihes env₂ hagree
    exact .cons (ihe fun y hy ↦ hagree y (by simp [hy]))
      (ihes fun y hy ↦ hagree y (by simp [hy]))
  · intro env₁ p rhs arms sv v binds hpat _ ihr env₂ hagree
    refine .matchHit hpat (ihr (pushEnvMany_agree fun y hy ↦ ?_))
    rw [matchPatternHO_keys hpat] at hy
    exact hagree y (by simp [hy])
  · intro env₁ p rhs arms sv v hpat _ iha env₂ hagree
    exact .matchMiss hpat (iha fun y hy ↦ hagree y (by simp [hy]))

mutual
  /-- Runtime value typing `ValHasTypeWith Δ v τ` for higher-order values. -/
  inductive ValHasTypeWith (Δ : TypeEnv) : HOVal → Ty → Prop where
    /-- Unit value has type `unit`. -/
    | unit : ValHasTypeWith Δ .unit .unit
    /-- Integer value has type `int`. -/
    | int (n : ℤ) : ValHasTypeWith Δ (.int n) .int
    /-- Boolean value has type `bool`. -/
    | bool (b : Bool) : ValHasTypeWith Δ (.bool b) .bool
    /-- Rational value has type `float`. -/
    | float (q : ℚ) : ValHasTypeWith Δ (.float q) .float
    /-- List value typing. -/
    | list {xs : List HOVal} {τ : Ty} (h : ∀ v ∈ xs, ValHasTypeWith Δ v τ) :
        ValHasTypeWith Δ (.list xs) (.list τ)
    /-- Pair value typing. -/
    | pair {v₁ v₂ : HOVal} {τ₁ τ₂ : Ty}
        (h₁ : ValHasTypeWith Δ v₁ τ₁) (h₂ : ValHasTypeWith Δ v₂ τ₂) :
        ValHasTypeWith Δ (.pair v₁ v₂) (.prod τ₁ τ₂)
    /-- General `n`-tuple value typing. -/
    | tuple {vs : List HOVal} {τs : List Ty}
        (hvs : ValHasTypeListWith Δ vs τs) :
        ValHasTypeWith Δ (.tuple vs) (.tuple τs)
    /-- ADT constructor value typing. -/
    | adt {c tyName : String} {tyArgs : List Ty} {vs : List HOVal}
        {params : List String} {fieldTys : List Ty}
        (hlk : assocLookup Δ.ctors c = some (params, tyName, fieldTys))
        (hlen : params.length = tyArgs.length)
        (hvs : ValHasTypeListWith Δ vs
          (fieldTys.map (fun t ↦ Δ.resolveTy (substTy (params.zip tyArgs) t)))) :
        ValHasTypeWith Δ (.adt c vs) (.named tyName tyArgs)
    /-- Record value typing. -/
    | record {tyName : String} {tyArgs : List Ty} {fields : List (String × HOVal)}
        {params : List String} {declFields : List (String × Ty)}
        (hlk : assocLookup Δ.records tyName = some (params, declFields))
        (hlen : params.length = tyArgs.length)
        (hnames : fields.map Prod.fst = declFields.map Prod.fst)
        (hvs : ValHasTypeListWith Δ (fields.map Prod.snd)
          (declFields.map (fun p ↦ Δ.resolveTy (substTy (params.zip tyArgs) p.2)))) :
        ValHasTypeWith Δ (.record fields) (.named tyName tyArgs)
    /-- Closure value typing (strictly positive formulation). -/
    | closure {Γ : VarTypeEnv} {cenv : List (String × HOVal)} {x : String} {τ₁ τ₂ : Ty}
        {body : Expr}
        (hb : HasTypeWith Δ (Γ.push x (Δ.resolveTy τ₁)) body (Δ.resolveTy τ₂))
        (hdom : ∀ y ∈ freeVars (.lam x τ₁ τ₂ body), ∃ σ hv,
          Γ.top y = some σ ∧ lookupEnv cenv y = some hv)
        (henv : ∀ y ∈ freeVars (.lam x τ₁ τ₂ body), ∀ σ hv,
          Γ.top y = some σ → lookupEnv cenv y = some hv → ValHasTypeWith Δ hv σ) :
        ValHasTypeWith Δ (.closure cenv x τ₁ τ₂ body)
          (.arrow (Δ.resolveTy τ₁) (Δ.resolveTy τ₂))
    /-- Recursive closure value typing (strictly positive formulation). -/
    | recClosure {Γ : VarTypeEnv} {cenv : List (String × HOVal)} {fn x : String}
        {τ₁ τ₂ : Ty} {body : Expr}
        (hb : HasTypeWith Δ ((Γ.push fn (.arrow (Δ.resolveTy τ₁) (Δ.resolveTy τ₂))).push x
          (Δ.resolveTy τ₁)) body (Δ.resolveTy τ₂))
        (hdom : ∀ y ∈ ((freeVars body).erase x).erase fn, ∃ σ hv,
          Γ.top y = some σ ∧ lookupEnv cenv y = some hv)
        (henv : ∀ y ∈ ((freeVars body).erase x).erase fn, ∀ σ hv,
          Γ.top y = some σ → lookupEnv cenv y = some hv → ValHasTypeWith Δ hv σ) :
        ValHasTypeWith Δ (.recClosure cenv fn x τ₁ τ₂ body)
          (.arrow (Δ.resolveTy τ₁) (Δ.resolveTy τ₂))

  /-- Pointwise higher-order value typing. -/
  inductive ValHasTypeListWith (Δ : TypeEnv) : List HOVal → List Ty → Prop where
    | nil : ValHasTypeListWith Δ [] []
    | cons {v : HOVal} {vs : List HOVal} {τ : Ty} {τs : List Ty}
        (hv : ValHasTypeWith Δ v τ) (hvs : ValHasTypeListWith Δ vs τs) :
        ValHasTypeListWith Δ (v :: vs) (τ :: τs)
end

/-- Runtime value typing relative to `TypeEnv.empty`. -/
abbrev ValHasType := ValHasTypeWith TypeEnv.empty

private theorem pushEnvMany_preserves_type {Δ : TypeEnv} :
    ∀ {S : Finset String} {Γ : VarTypeEnv} {env : List (String × HOVal)}
      {tbinds : List (String × Ty)} {hbinds : List (String × HOVal)}
      (hlen : tbinds.length = hbinds.length),
      (∀ (i : ℕ) (hi : i < tbinds.length),
        tbinds[i].1 = (hbinds[i]'(hlen ▸ hi)).1 ∧
        ValHasTypeWith Δ (hbinds[i]'(hlen ▸ hi)).2 tbinds[i].2) →
      (∀ y ∈ (tbinds.map Prod.fst).foldr (fun k s ↦ s.erase k) S, ∀ σ, Γ.top y = some σ →
        ∃ hv, lookupEnv env y = some hv ∧ ValHasTypeWith Δ hv σ) →
      ∀ y ∈ S, ∀ σ, (Γ.pushMany tbinds).top y = some σ →
        ∃ hv, lookupEnv (pushEnvMany env hbinds) y = some hv ∧ ValHasTypeWith Δ hv σ
  | _, _, _, [], [], _, _, henv, y, hy, σ, hσ => henv y hy σ hσ
  | S, Γ, env, (x, τ) :: ts, (x', v) :: hs, hlen, hall, henv, y, hy, σ, hσ => by
    have h0 := hall 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    rcases h0 with ⟨hx, hv⟩
    subst hx
    rw [VarTypeEnv.pushMany_cons] at hσ
    simp only [pushEnvMany] at hσ ⊢
    refine pushEnvMany_preserves_type (S := S) (Γ := Γ.push x τ) (env := (x, v) :: env)
      (tbinds := ts) (hbinds := hs) (by simpa using hlen)
      (fun i hi ↦ by
        have hi' := hall (i + 1) (by simp at hi ⊢; omega)
        simpa using hi')
      (fun z hz σ' hσ' ↦ by
        rw [mem_foldr_finsetErase] at hz
        by_cases hzx : z = x
        · subst hzx
          rw [VarTypeEnv.top_push_self] at hσ'
          injection hσ' with hEq; subst hEq
          exact ⟨v, by simp, hv⟩
        · rw [VarTypeEnv.top_push_ne _ _ hzx] at hσ'
          have hz' : z ∈ ((x, τ) :: ts |>.map Prod.fst).foldr (fun k s ↦ s.erase k) S := by
            rw [mem_foldr_finsetErase]
            exact ⟨hz.1, by simp [hz.2, hzx]⟩
          rcases henv z hz' σ' hσ' with ⟨hv', hlk, hvt⟩
          exact ⟨hv', by rw [lookupEnv_cons_ne v env (Ne.symm hzx)]; exact hlk, hvt⟩)
      y hy σ hσ

private theorem matchPatternHO_preserves_type_aux {Δ : TypeEnv} :
    ∀ n : ℕ,
      (∀ (p : Pattern) (τ : Ty) (hv : HOVal)
          (tbinds : List (String × Ty)) (hbinds : List (String × HOVal)),
        sizeOf p ≤ n →
        ValHasTypeWith Δ hv τ →
        checkPattern Δ p τ = some tbinds →
        matchPatternHO p hv = some hbinds →
        ∃ hlen : tbinds.length = hbinds.length,
        ∀ (i : ℕ) (hi : i < tbinds.length),
          tbinds[i].1 = (hbinds[i]'(hlen ▸ hi)).1 ∧
          ValHasTypeWith Δ (hbinds[i]'(hlen ▸ hi)).2 tbinds[i].2) ∧
      (∀ (ps : List Pattern) (τs : List Ty) (hvs : List HOVal)
          (tbinds : List (String × Ty)) (hbinds : List (String × HOVal)),
        sizeOf ps ≤ n →
        ValHasTypeListWith Δ hvs τs →
        checkPatternList Δ ps τs = some tbinds →
        matchPatternHOList ps hvs = some hbinds →
        ∃ hlen : tbinds.length = hbinds.length,
        ∀ (i : ℕ) (hi : i < tbinds.length),
          tbinds[i].1 = (hbinds[i]'(hlen ▸ hi)).1 ∧
          ValHasTypeWith Δ (hbinds[i]'(hlen ▸ hi)).2 tbinds[i].2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have ihP := fun p τ hv tb hb hp hvTy hc hm ↦
      (ih (sizeOf p) hp).1 p τ hv tb hb (Nat.le_refl _) hvTy hc hm
    have ihL := fun ps τs hvs tb hb hps hvsTy hc hm ↦
      (ih (sizeOf ps) hps).2 ps τs hvs tb hb (Nat.le_refl _) hvsTy hc hm
    refine ⟨?_, ?_⟩
    · intro p τ hv tbinds hbinds hp hvTy hc hm
      cases p with
      | unit =>
        cases τ <;> simp only [checkPattern, reduceCtorEq] at hc
        cases hc; cases hvTy; simp only [matchPatternHO] at hm; cases hm; simp
      | wildcard =>
        simp only [checkPattern, Option.some.injEq] at hc
        cases hc; simp only [matchPatternHO] at hm; cases hm; simp
      | var x τ' =>
        simp only [checkPattern] at hc
        split_ifs at hc with hEq
        injection hc with htb; subst htb
        simp only [matchPatternHO] at hm; cases hm
        exact ⟨rfl, fun i hi ↦ by
          have : i = 0 := by simp at hi; omega
          subst this; exact ⟨rfl, hEq ▸ hvTy⟩⟩
      | intLit k =>
        cases τ <;> simp only [checkPattern, reduceCtorEq] at hc
        cases hc; cases hvTy; simp only [matchPatternHO] at hm
        split_ifs at hm; cases hm; simp
      | boolLit b =>
        cases τ <;> simp only [checkPattern, reduceCtorEq] at hc
        cases hc; cases hvTy; simp only [matchPatternHO] at hm
        split_ifs at hm; cases hm; simp
      | floatLit q =>
        cases τ <;> simp only [checkPattern, reduceCtorEq] at hc
        cases hc; cases hvTy; simp only [matchPatternHO] at hm
        split_ifs at hm; cases hm; simp
      | nil =>
        cases τ <;> simp only [checkPattern, reduceCtorEq] at hc
        cases hc; cases hvTy with | @list xs _ _ =>
          cases xs with
          | nil => simp only [matchPatternHO] at hm; cases hm; simp
          | cons _ _ => simp [matchPatternHO] at hm
      | cons p₁ p₂ =>
        cases τ with
        | list τElem =>
          cases hvTy with
          | @list xs _ hall =>
            cases xs with
            | nil => simp [matchPatternHO] at hm
            | cons hd tl =>
              simp only [checkPattern] at hc
              cases hc₁ : checkPattern Δ p₁ τElem with
              | none => rw [hc₁] at hc; simp at hc
              | some tb₁ =>
                cases hc₂ : checkPattern Δ p₂ (.list τElem) with
                | none => rw [hc₁, hc₂] at hc; simp at hc
                | some tb₂ =>
                  rw [hc₁, hc₂] at hc; simp only [Option.some.injEq] at hc; subst hc
                  simp only [matchPatternHO] at hm
                  cases hm₁ : matchPatternHO p₁ hd with
                  | none => rw [hm₁] at hm; simp at hm
                  | some hb₁ =>
                    cases hm₂ : matchPatternHO p₂ (.list tl) with
                    | none => rw [hm₁, hm₂] at hm; simp at hm
                    | some hb₂ =>
                      rw [hm₁, hm₂] at hm; simp only [Option.some.injEq] at hm; subst hm
                      have r₁ := ihP p₁ τElem hd tb₁ hb₁ (by simp at hp; omega)
                        (hall hd List.mem_cons_self) hc₁ hm₁
                      have r₂ := ihP p₂ (.list τElem) (.list tl) tb₂ hb₂ (by simp at hp; omega)
                        (.list fun u hu ↦ hall u (List.mem_cons_of_mem _ hu)) hc₂ hm₂
                      refine ⟨by simp [r₁.1, r₂.1], fun i hi ↦ ?_⟩
                      by_cases hlt : i < tb₁.length
                      · rw [List.getElem_append_left hlt, List.getElem_append_left (r₁.1 ▸ hlt)]
                        exact r₁.2 i hlt
                      · have hge : tb₁.length ≤ i := Nat.le_of_not_lt hlt
                        have hge' : hb₁.length ≤ i := r₁.1 ▸ hge
                        rw [List.getElem_append_right hge, List.getElem_append_right hge']
                        simpa [r₁.1] using r₂.2 (i - tb₁.length) (by simp at hi; omega)
        | _ => simp [checkPattern] at hc
      | tuple ps =>
        cases τ with
        | tuple τs =>
          cases hvTy with
          | tuple hvsTy =>
            rcases ps with _ | ⟨p₁, _ | ⟨p₂, _ | _⟩⟩ <;>
              exact ihL _ τs _ tbinds hbinds (by simp at hp ⊢; omega) hvsTy hc
                (by simpa [matchPatternHO] using hm)
        | prod τ₁ τ₂ =>
          cases hvTy with
          | pair hv₁ hv₂ =>
            cases ps with
            | nil => simp [checkPattern] at hc
            | cons p₁ r₁ =>
              cases r₁ with
              | nil => simp [checkPattern] at hc
              | cons p₂ r₂ =>
                cases r₂ with
                | cons _ _ => simp [checkPattern] at hc
                | nil =>
                  simp only [checkPattern] at hc
                  cases hc₁ : checkPattern Δ p₁ τ₁ with
                  | none => rw [hc₁] at hc; simp at hc
                  | some tb₁ =>
                    cases hc₂ : checkPattern Δ p₂ τ₂ with
                    | none => rw [hc₁, hc₂] at hc; simp at hc
                    | some tb₂ =>
                      rw [hc₁, hc₂] at hc; simp only [Option.some.injEq] at hc; subst hc
                      simp only [matchPatternHO] at hm
                      cases hm₁ : matchPatternHO p₁ _ with
                      | none => rw [hm₁] at hm; simp at hm
                      | some hb₁ =>
                        cases hm₂ : matchPatternHO p₂ _ with
                        | none => rw [hm₁, hm₂] at hm; simp at hm
                        | some hb₂ =>
                          rw [hm₁, hm₂] at hm; simp only [Option.some.injEq] at hm; subst hm
                          have r₁ := ihP p₁ τ₁ _ tb₁ hb₁ (by simp at hp; omega) hv₁ hc₁ hm₁
                          have r₂ := ihP p₂ τ₂ _ tb₂ hb₂ (by simp at hp; omega) hv₂ hc₂ hm₂
                          refine ⟨by simp [r₁.1, r₂.1], fun i hi ↦ ?_⟩
                          by_cases hlt : i < tb₁.length
                          · rw [List.getElem_append_left hlt, List.getElem_append_left (r₁.1 ▸ hlt)]
                            exact r₁.2 i hlt
                          · have hge : tb₁.length ≤ i := Nat.le_of_not_lt hlt
                            have hge' : hb₁.length ≤ i := r₁.1 ▸ hge
                            rw [List.getElem_append_right hge, List.getElem_append_right hge']
                            simpa [r₁.1] using r₂.2 (i - tb₁.length) (by simp at hi; omega)
        | _ =>
          cases ps with
          | nil => simp [checkPattern] at hc
          | cons _ r => cases r with | nil => simp [checkPattern] at hc | cons _ r₂ =>
            cases r₂ <;> simp [checkPattern] at hc
      | ctor c tyArgs ps =>
        cases τ with
        | named tyName argTys =>
          cases hvTy with
          | record _ _ _ => simp [matchPatternHO] at hm
          | adt hlk hlen hvsTy =>
            simp only [checkPattern] at hc
            split_ifs at hc with hArgs
            simp only [matchPatternHO] at hm
            split_ifs at hm with hC
            subst hC
            rw [hlk] at hc; dsimp only at hc
            split_ifs at hc
            subst hArgs
            exact ihL ps _ _ tbinds hbinds (by simp at hp; omega) hvsTy hc hm
        | _ => simp [checkPattern] at hc
    · intro ps τs hvs tbinds hbinds hps hvsTy hc hm
      cases ps with
      | nil =>
        cases τs with
        | cons _ _ => simp [checkPatternList] at hc
        | nil =>
          cases hvsTy
          simp only [checkPatternList] at hc; cases hc
          simp only [matchPatternHOList] at hm; cases hm; simp
      | cons p ps =>
        cases τs with
        | nil => simp [checkPatternList] at hc
        | cons τ τs =>
          cases hvsTy with
          | cons hvTy hvsTy' =>
            simp only [checkPatternList] at hc
            cases hc₁ : checkPattern Δ p τ with
            | none => rw [hc₁] at hc; simp at hc
            | some tb₁ =>
              cases hc₂ : checkPatternList Δ ps τs with
              | none => rw [hc₁, hc₂] at hc; simp at hc
              | some tb₂ =>
                rw [hc₁, hc₂] at hc; simp only [Option.some.injEq] at hc; subst hc
                simp only [matchPatternHOList] at hm
                cases hm₁ : matchPatternHO p _ with
                | none => rw [hm₁] at hm; simp at hm
                | some hb₁ =>
                  cases hm₂ : matchPatternHOList ps _ with
                  | none => rw [hm₁, hm₂] at hm; simp at hm
                  | some hb₂ =>
                    rw [hm₁, hm₂] at hm; simp only [Option.some.injEq] at hm; subst hm
                    have r₁ := ihP p τ _ tb₁ hb₁ (by simp at hps; omega) hvTy hc₁ hm₁
                    have r₂ := ihL ps τs _ tb₂ hb₂ (by simp at hps; omega) hvsTy' hc₂ hm₂
                    refine ⟨by simp [r₁.1, r₂.1], fun i hi ↦ ?_⟩
                    by_cases hlt : i < tb₁.length
                    · rw [List.getElem_append_left hlt, List.getElem_append_left (r₁.1 ▸ hlt)]
                      exact r₁.2 i hlt
                    · have hge : tb₁.length ≤ i := Nat.le_of_not_lt hlt
                      have hge' : hb₁.length ≤ i := r₁.1 ▸ hge
                      rw [List.getElem_append_right hge, List.getElem_append_right hge']
                      simpa [r₁.1] using r₂.2 (i - tb₁.length) (by simp at hi; omega)

/-- Pattern matching on a well-typed higher-order value yields bindings matching the
static pattern types. -/
theorem matchPatternHO_preserves_type {Δ : TypeEnv} {p : Pattern} {τ : Ty} {v : HOVal}
    {tb : List (String × Ty)} {hb : List (String × HOVal)}
    (hv : ValHasTypeWith Δ v τ) (hc : checkPattern Δ p τ = some tb)
    (hm : matchPatternHO p v = some hb) :
    ∃ hlen : tb.length = hb.length,
      ∀ (i : ℕ) (hi : i < tb.length),
        tb[i].1 = (hb[i]'(hlen ▸ hi)).1 ∧
        ValHasTypeWith Δ (hb[i]'(hlen ▸ hi)).2 (tb[i]'hi).2 :=
  (matchPatternHO_preserves_type_aux (sizeOf p)).1 p τ v tb hb (Nat.le_refl _) hv hc hm

private theorem valHasTypeListWith_getElem {Δ : TypeEnv} :
    ∀ {vs : List HOVal} {τs : List Ty},
      ValHasTypeListWith Δ vs τs →
      ∃ hlen : vs.length = τs.length,
        ∀ (i : ℕ) (hi : i < vs.length), ValHasTypeWith Δ vs[i] (τs[i]'(hlen ▸ hi))
  | [], [], .nil => ⟨rfl, fun _ hi ↦ by simp at hi⟩
  | _ :: _, _ :: _, .cons hv hvs => by
    rcases valHasTypeListWith_getElem hvs with ⟨hlen, hget⟩
    refine ⟨by simp [hlen], fun i hi ↦ ?_⟩
    cases i with
    | zero => exact hv
    | succ j => exact hget j (by simp at hi; omega)

private theorem lookupEnv_zip_field_type {Δ : TypeEnv} :
    ∀ {fields : List (String × HOVal)} {declFields : List (String × Ty)},
      fields.map Prod.fst = declFields.map Prod.fst →
      ValHasTypeListWith Δ (fields.map Prod.snd) (declFields.map Prod.snd) →
      ∀ {field : String} {v : HOVal} {τ : Ty},
        lookupEnv fields field = some v →
        assocLookup declFields field = some τ →
        ValHasTypeWith Δ v τ
  | [], [], _, _, _, _, _, hlk, _ => by simp at hlk
  | (f₁, v₁) :: fs, (d₁, t₁) :: ds, hnames, .cons hv hvs, field, v, τ, hlk, hfld => by
    simp only [List.map_cons, List.cons.injEq] at hnames
    rcases hnames with ⟨rfl, hnames'⟩
    by_cases hEq : f₁ = field
    · subst hEq
      simp only [lookupEnv_cons_self, Option.some.injEq] at hlk
      simp only [assocLookup_cons, ↓reduceIte, Option.some.injEq] at hfld
      subst hlk; subst hfld; exact hv
    · rw [lookupEnv_cons_ne v₁ fs hEq] at hlk
      simp only [assocLookup_cons, hEq, ↓reduceIte] at hfld
      exact lookupEnv_zip_field_type hnames' hvs hlk hfld

private theorem hoEvalList_length {env : List (String × HOVal)} {es : List Expr}
    {vs : List HOVal} (h : HOEvalList env es vs) : es.length = vs.length := by
  refine @HOEvalList.rec
    (motive_1 := fun _ _ _ _ ↦ True)
    (motive_2 := fun _ es vs _ ↦ es.length = vs.length)
    (motive_3 := fun _ _ _ _ _ ↦ True)
    (fun _ ↦ trivial) (fun _ ↦ trivial) (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
    (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial) (fun _ _ ↦ trivial)
    (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) (fun _ _ _ ↦ trivial) (fun _ _ _ _ _ ↦ trivial)
    (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial) (fun _ _ ↦ trivial)
    (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ _ ↦ trivial)
    (fun _ _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ ↦ trivial)
    (fun _ ↦ rfl) (fun _ _ _ ih ↦ by simp [ih]) (fun _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial)
    env es vs h

private theorem hoEval_preservation_aux {Δ : TypeEnv} :
    (∀ {env : List (String × HOVal)} {e : Expr} {v : HOVal}, HOEval env e v →
      ∀ {Γ : VarTypeEnv} {τ : Ty}, HasTypeWith Δ Γ e τ →
        (∀ y ∈ freeVars e, ∀ σ, Γ.top y = some σ →
          ∃ hv, lookupEnv env y = some hv ∧ ValHasTypeWith Δ hv σ) →
        ValHasTypeWith Δ v τ) ∧
    (∀ {env : List (String × HOVal)} {es : List Expr} {vs : List HOVal}, HOEvalList env es vs →
      ∀ {Γ : VarTypeEnv} {τs : List Ty}, HasTypeList Δ Γ es τs →
        (∀ y ∈ freeVarsList es, ∀ σ, Γ.top y = some σ →
          ∃ hv, lookupEnv env y = some hv ∧ ValHasTypeWith Δ hv σ) →
        ValHasTypeListWith Δ vs τs) ∧
    (∀ {env : List (String × HOVal)} {arms : List (Pattern × Expr)} {sv v : HOVal},
      HOEvalMatchArms env arms sv v →
      ∀ {Γ : VarTypeEnv} {τScr τ : Ty},
        ValHasTypeWith Δ sv τScr →
        HasTypeArms Δ Γ arms τScr τ →
        (∀ y ∈ freeVarsArms arms, ∀ σ, Γ.top y = some σ →
          ∃ hv, lookupEnv env y = some hv ∧ ValHasTypeWith Δ hv σ) →
        ValHasTypeWith Δ v τ) := by
  have m₁ : ∀ {env : List (String × HOVal)} {e : Expr} {v : HOVal}, HOEval env e v →
      ∀ {Γ : VarTypeEnv} {τ : Ty}, HasTypeWith Δ Γ e τ →
        (∀ y ∈ freeVars e, ∀ σ, Γ.top y = some σ →
          ∃ hv, lookupEnv env y = some hv ∧ ValHasTypeWith Δ hv σ) →
        ValHasTypeWith Δ v τ := by
    intro env e v he
    refine @HOEval.rec
      (motive_1 := fun env e v _ ↦ ∀ {Γ : VarTypeEnv} {τ : Ty}, HasTypeWith Δ Γ e τ →
        (∀ y ∈ freeVars e, ∀ σ, Γ.top y = some σ →
          ∃ hv, lookupEnv env y = some hv ∧ ValHasTypeWith Δ hv σ) →
        ValHasTypeWith Δ v τ)
      (motive_2 := fun env es vs _ ↦ ∀ {Γ : VarTypeEnv} {τs : List Ty}, HasTypeList Δ Γ es τs →
        (∀ y ∈ freeVarsList es, ∀ σ, Γ.top y = some σ →
          ∃ hv, lookupEnv env y = some hv ∧ ValHasTypeWith Δ hv σ) →
        ValHasTypeListWith Δ vs τs)
      (motive_3 := fun env arms sv v _ ↦ ∀ {Γ : VarTypeEnv} {τScr τ : Ty},
        ValHasTypeWith Δ sv τScr → HasTypeArms Δ Γ arms τScr τ →
        (∀ y ∈ freeVarsArms arms, ∀ σ, Γ.top y = some σ →
          ∃ hv, lookupEnv env y = some hv ∧ ValHasTypeWith Δ hv σ) →
        ValHasTypeWith Δ v τ)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ env e v he
    · intro env Γ τ ht _; cases ht; exact .unit
    · intro env x v hlk Γ τ ht henv
      cases ht with | var htop =>
        rcases henv x (by simp) τ htop with ⟨hv, hlk', hvt⟩
        rw [hlk] at hlk'; injection hlk' with hEq; subst hEq; exact hvt
    · intro env τ₀ Γ τ ht _; cases ht; exact .list (fun _ h ↦ by simp at h)
    · intro env n Γ τ ht _; cases ht; exact .int n
    · intro env b Γ τ ht _; cases ht; exact .bool b
    · intro env q Γ τ ht _; cases ht; exact .float q
    · intro env e₁ e₂ v₁ v₂ _ _ ih₁ ih₂ Γ τ ht henv
      cases ht with | pair h₁ h₂ =>
        exact .pair (ih₁ h₁ fun y hy ↦ henv y (by simp [hy]))
          (ih₂ h₂ fun y hy ↦ henv y (by simp [hy]))
    · intro env es vs _ ihL Γ τ ht henv
      cases ht with | tuple hes => exact .tuple (ihL hes henv)
    · intro env c tyArgs es vs _ ihL Γ τ ht henv
      cases ht with | adtCtor hlk hlen hes =>
        exact .adt hlk (by simpa using hlen) (ihL hes henv)
    · intro env tn tyArgs fields fvals hev ihL Γ τ ht henv
      cases ht with | record hlk hlen hnames hes =>
        have hvs : ValHasTypeListWith Δ fvals _ := ihL hes fun y hy ↦ henv y (by
          rw [freeVars_record, freeVarsFields_eq_list]; exact hy)
        have hlenF : fields.length = fvals.length := by
          simpa using hoEvalList_length hev
        have hfst : ((fields.map Prod.fst).zip fvals).map Prod.fst =
            (fields.map Prod.fst) := by
          simp [List.map_fst_zip, hlenF]
        have hsnd : ((fields.map Prod.fst).zip fvals).map Prod.snd = fvals := by
          simp [List.map_snd_zip, hlenF]
        refine .record hlk (by simpa using hlen) (hfst.trans hnames) ?_
        rw [hsnd]
        simpa [List.map_map] using hvs
    · intro env e field rfields v _ hf ih Γ τ ht henv
      cases ht with | @proj _ _ _ _ tyArgs params declFields fieldTy he hlk _ hfld =>
        have hrec := ih he henv
        cases hrec with
        | @record _ _ _ params' declFields' hlk' _ hnames hvs =>
          rw [hlk] at hlk'; injection hlk' with hP; injection hP with hP₁ hP₂
          subst hP₁; subst hP₂
          have hfld' : assocLookup
              (declFields.map fun p ↦ (p.1, Δ.resolveTy (substTy (params.zip tyArgs) p.2)))
              field = some (Δ.resolveTy (substTy (params.zip tyArgs) fieldTy)) := by
            clear hlk hvs hnames hf he henv ih
            induction declFields with
            | nil => simp at hfld
            | cons p ds ih =>
              rcases p with ⟨fn, ft⟩
              simp only [List.map_cons, assocLookup_cons] at hfld ⊢
              split_ifs at hfld ⊢ with hEq
              · injection hfld with h; subst h; rfl
              · exact ih hfld
          exact lookupEnv_zip_field_type (by simpa [List.map_map, Function.comp_def] using hnames)
            (by simpa [List.map_map, Function.comp_def] using hvs) hf hfld'
    · intro env op e₁ e₂ v₁ v₂ v _ _ hop ih₁ ih₂ Γ τ ht henv
      cases ht with | binOp h₁ h₂ =>
        have hv₁ := ih₁ h₁ fun y hy ↦ henv y (by simp [hy])
        have hv₂ := ih₂ h₂ fun y hy ↦ henv y (by simp [hy])
        rw [evalBinOpHO_eq_some_iff] at hop
        rcases hop with
          ⟨rfl, _, _, _, _, rfl⟩ | ⟨rfl, _, _, _, _, rfl⟩ | ⟨rfl, _, _, _, _, rfl⟩ |
          ⟨rfl, _, _, _, _, _, rfl⟩ | ⟨rfl, _, _, _, _, rfl⟩ | ⟨rfl, _, _, _, _, rfl⟩ |
          ⟨rfl, _, _, _, _, rfl⟩ | ⟨rfl, _, _, _, _, _, rfl⟩ | ⟨rfl, _, _, _, _, rfl⟩ |
          ⟨rfl, _, _, _, _, rfl⟩ | ⟨rfl, _, _, _, _, rfl⟩ <;>
          simp <;> constructor
    · intro env e₁ e₂ hd tl _ _ ih₁ ih₂ Γ τ ht henv
      cases ht with | cons h₁ h₂ =>
        have hhd := ih₁ h₁ fun y hy ↦ henv y (by simp [hy])
        have htl := ih₂ h₂ fun y hy ↦ henv y (by simp [hy])
        cases htl with | list hall =>
          exact .list fun w hw ↦ by
            rcases List.mem_cons.mp hw with rfl | hmem
            · exact hhd
            · exact hall w hmem
    · intro env e₁ e₂ v₁ v₂ _ _ _ ih₂ Γ τ ht henv
      cases ht with | seq _ h₂ => exact ih₂ h₂ fun y hy ↦ henv y (by simp [hy])
    · intro env x τ₀ e₁ e₂ v₁ v₂ _ _ ih₁ ih₂ Γ τ ht henv
      cases ht with | letIn h₁ h₂ =>
        have hv₁ := ih₁ h₁ fun y hy ↦ henv y (by simp [hy])
        refine ih₂ h₂ fun y hy σ hσ ↦ ?_
        by_cases hyx : y = x
        · subst hyx; rw [VarTypeEnv.top_push_self] at hσ
          injection hσ with hEq; subst hEq; exact ⟨v₁, by simp, hv₁⟩
        · rw [VarTypeEnv.top_push_ne _ _ hyx] at hσ
          rcases henv y (by simp [hy, hyx]) σ hσ with ⟨hv, hlk, hvt⟩
          exact ⟨hv, by rw [lookupEnv_cons_ne v₁ env (Ne.symm hyx)]; exact hlk, hvt⟩
    · intro env fn x τ₁ τ₂ body rest v _ ihr Γ τ ht henv
      cases ht with | letRec hb hr =>
        have hrc : ValHasTypeWith Δ
            (.recClosure (restrictEnv (freeVarList (.lam x τ₁ τ₂ body) |>.filter
              (fun y ↦ decide (y ≠ fn))) env) fn x τ₁ τ₂ body)
            (.arrow (Δ.resolveTy τ₁) (Δ.resolveTy τ₂)) := by
          refine .recClosure hb ?_ ?_
          · intro y hy
            have hy' : y ∈ freeVars (.letRec fn x τ₁ τ₂ body rest) := by
              simp only [freeVars_letRec, Finset.mem_union]
              exact Or.inl hy
            have hy₁ : y ∈ (freeVars body).erase x := Finset.mem_of_mem_erase hy
            have hyf : y ≠ fn := Finset.ne_of_mem_erase hy
            have hy₀ : y ∈ freeVars body := Finset.mem_of_mem_erase hy₁
            have hyx : y ≠ x := Finset.ne_of_mem_erase hy₁
            rcases hasTypeWith_freeVar_bound (.letRec hb hr) y hy' with ⟨σ, hσ⟩
            rcases henv y hy' σ hσ with ⟨hv, hlk, _⟩
            have hmem : y ∈ (freeVarList (.lam x τ₁ τ₂ body)).filter (fun z ↦ decide (z ≠ fn)) := by
              simp [mem_freeVarList_iff, hy₀, hyx, hyf]
            refine ⟨σ, hv, hσ, ?_⟩
            rw [lookupEnv_restrictEnv_of_mem ((freeVarList_nodup _).filter _) hmem]
            exact hlk
          · intro y hy σ hv hσ hlk
            have hy' : y ∈ freeVars (.letRec fn x τ₁ τ₂ body rest) := by
              simp only [freeVars_letRec, Finset.mem_union]
              exact Or.inl hy
            have hy₁ : y ∈ (freeVars body).erase x := Finset.mem_of_mem_erase hy
            have hyf : y ≠ fn := Finset.ne_of_mem_erase hy
            have hy₀ : y ∈ freeVars body := Finset.mem_of_mem_erase hy₁
            have hyx : y ≠ x := Finset.ne_of_mem_erase hy₁
            have hmem : y ∈ (freeVarList (.lam x τ₁ τ₂ body)).filter (fun z ↦ decide (z ≠ fn)) := by
              simp [mem_freeVarList_iff, hy₀, hyx, hyf]
            rw [lookupEnv_restrictEnv_of_mem ((freeVarList_nodup _).filter _) hmem] at hlk
            rcases henv y hy' σ hσ with ⟨hv', hlk', hvt⟩
            rw [hlk] at hlk'; injection hlk' with hEq; subst hEq; exact hvt
        refine ihr hr fun y hy σ hσ ↦ ?_
        by_cases hyf : y = fn
        · subst hyf; rw [VarTypeEnv.top_push_self] at hσ
          injection hσ with hEq; subst hEq; exact ⟨_, by simp, hrc⟩
        · rw [VarTypeEnv.top_push_ne _ _ hyf] at hσ
          rcases henv y (by simp [hy, hyf]) σ hσ with ⟨hv, hlk, hvt⟩
          exact ⟨hv, by rw [lookupEnv_cons_ne _ env (Ne.symm hyf)]; exact hlk, hvt⟩
    · intro env s nb cb hx hxs v _ _ _ ihn Γ τ ht henv
      cases ht with | matchList _ hn _ => exact ihn hn fun y hy ↦ henv y (by simp [hy])
    · intro env s nb cb hx hxs hd v tl _ _ ihs ihc Γ τ ht henv
      cases ht with | matchList hts _ htc =>
        have hlist := ihs hts fun y hy ↦ henv y (by simp [hy])
        cases hlist with | list hall =>
          refine ihc htc fun y hy σ hσ ↦ ?_
          by_cases hy2 : y = hxs
          · subst hy2; rw [VarTypeEnv.top_push_self] at hσ
            injection hσ with hEq; subst hEq
            exact ⟨_, by simp, .list fun u hu ↦ hall u (List.mem_cons_of_mem _ hu)⟩
          · rw [VarTypeEnv.top_push_ne _ _ hy2] at hσ
            by_cases hy1 : y = hx
            · subst hy1; rw [VarTypeEnv.top_push_self] at hσ
              injection hσ with hEq; subst hEq
              exact ⟨_, by rw [lookupEnv_cons_ne _ _ (Ne.symm hy2), lookupEnv_cons_self],
                hall _ List.mem_cons_self⟩
            · rw [VarTypeEnv.top_push_ne _ _ hy1] at hσ
              rcases henv y (by simp [hy, hy1, hy2]) σ hσ with ⟨hv, hlk, hvt⟩
              exact ⟨hv, by
                rw [lookupEnv_cons_ne _ _ (Ne.symm hy2), lookupEnv_cons_ne _ _ (Ne.symm hy1)]
                exact hlk, hvt⟩
    · intro env scrut arms sv v _ _ ihs iha Γ τ ht henv
      cases ht with | matchExpr hs _ harms =>
        exact iha (ihs hs fun y hy ↦ henv y (by simp [hy])) harms
          fun y hy ↦ henv y (by simp [hy])
    · intro env c t f v _ _ _ iht Γ τ ht henv
      cases ht with | ite _ ht' _ => exact iht ht' fun y hy ↦ henv y (by simp [hy])
    · intro env c t f v _ _ _ ihf Γ τ ht henv
      cases ht with | ite _ _ hf' => exact ihf hf' fun y hy ↦ henv y (by simp [hy])
    · intro env x τ₁ τ₂ body Γ τ ht henv
      cases ht with | lam hb =>
        refine .closure hb ?_ ?_
        · intro y hy
          rcases hasTypeWith_freeVar_bound (.lam hb) y hy with ⟨σ, hσ⟩
          rcases henv y hy σ hσ with ⟨hv, hlk, _⟩
          refine ⟨σ, hv, hσ, ?_⟩
          rw [lookupEnv_restrictEnv_of_mem (freeVarList_nodup _) ((mem_freeVarList_iff _ y).mpr hy)]
          exact hlk
        · intro y hy σ hv hσ hlk
          rw [lookupEnv_restrictEnv_of_mem (freeVarList_nodup _)
            ((mem_freeVarList_iff _ y).mpr hy)] at hlk
          rcases henv y hy σ hσ with ⟨hv', hlk', hvt⟩
          rw [hlk] at hlk'; injection hlk' with hEq; subst hEq; exact hvt
    · intro env x τ₁ τ₂ sp body Γ τ ht henv
      cases ht with | lamAnnot hb =>
        refine .closure hb ?_ ?_
        · intro y hy
          rcases hasTypeWith_freeVar_bound (.lamAnnot (sp := sp) hb) y hy with ⟨σ, hσ⟩
          rcases henv y hy σ hσ with ⟨hv, hlk, _⟩
          refine ⟨σ, hv, hσ, ?_⟩
          rw [lookupEnv_restrictEnv_of_mem (freeVarList_nodup _)
            ((mem_freeVarList_iff (.lamAnnot x τ₁ τ₂ sp body) y).mpr hy)]
          exact hlk
        · intro y hy σ hv hσ hlk
          rw [lookupEnv_restrictEnv_of_mem (freeVarList_nodup _)
            ((mem_freeVarList_iff (.lamAnnot x τ₁ τ₂ sp body) y).mpr hy)] at hlk
          rcases henv y hy σ hσ with ⟨hv', hlk', hvt⟩
          rw [hlk] at hlk'; injection hlk' with hEq; subst hEq; exact hvt
    · intro env cenv e₁ e₂ body x τ₁ τ₂ v₂ v _ _ _ ih₁ ih₂ ihb Γ τ ht henv
      cases ht with | app h₁ h₂ =>
        have hv₁ := ih₁ h₁ fun y hy ↦ henv y (by simp [hy])
        have hv₂ := ih₂ h₂ fun y hy ↦ henv y (by simp [hy])
        cases hv₁ with
        | closure hb hdom hcenv =>
          refine ihb hb fun y hy σ hσ ↦ ?_
          by_cases hyx : y = x
          · subst hyx; rw [VarTypeEnv.top_push_self] at hσ
            injection hσ with hEq; subst hEq; exact ⟨v₂, by simp, hv₂⟩
          · rw [VarTypeEnv.top_push_ne _ _ hyx] at hσ
            have hyf : y ∈ freeVars (.lam x τ₁ τ₂ body) := by simp [hy, hyx]
            rcases hdom y hyf with ⟨σ', hv', hσ', hlk'⟩
            rw [hσ] at hσ'; injection hσ' with hEq; subst hEq
            exact ⟨hv', by rw [lookupEnv_cons_ne _ _ (Ne.symm hyx)]; exact hlk',
              hcenv y hyf σ hv' hσ hlk'⟩
    · intro env cenv e₁ e₂ body fn x τ₁ τ₂ v₂ v _ _ _ ih₁ ih₂ ihb Γ τ ht henv
      cases ht with | app h₁ h₂ =>
        have hv₁ := ih₁ h₁ fun y hy ↦ henv y (by simp [hy])
        have hv₂ := ih₂ h₂ fun y hy ↦ henv y (by simp [hy])
        cases hv₁ with
        | recClosure hb hdom hcenv =>
          let hrc := ValHasTypeWith.recClosure hb hdom hcenv
          refine ihb hb fun y hy σ hσ ↦ ?_
          by_cases hyx : y = x
          · subst hyx; rw [VarTypeEnv.top_push_self] at hσ
            injection hσ with hEq; subst hEq; exact ⟨v₂, by simp, hv₂⟩
          · rw [VarTypeEnv.top_push_ne _ _ hyx] at hσ
            by_cases hyf : y = fn
            · subst hyf; rw [VarTypeEnv.top_push_self] at hσ
              injection hσ with hEq; subst hEq
              exact ⟨_, by rw [lookupEnv_cons_ne _ _ (Ne.symm hyx)]; simp, hrc⟩
            · rw [VarTypeEnv.top_push_ne _ _ hyf] at hσ
              have hym : y ∈ ((freeVars body).erase x).erase fn := by simp [hy, hyx, hyf]
              rcases hdom y hym with ⟨σ', hv', hσ', hlk'⟩
              rw [hσ] at hσ'; injection hσ' with hEq; subst hEq
              exact ⟨hv', by
                rw [lookupEnv_cons_ne _ _ (Ne.symm hyx), lookupEnv_cons_ne _ _ (Ne.symm hyf)]
                exact hlk', hcenv y hym σ hv' hσ hlk'⟩
    · intro env Γ τs ht _; cases ht; exact .nil
    · intro env e es v vs _ _ ihe ihes Γ τs ht henv
      cases ht with | cons he hes =>
        exact .cons (ihe he fun y hy ↦ henv y (by simp [hy]))
          (ihes hes fun y hy ↦ henv y (by simp [hy]))
    · intro env p rhs arms sv v binds hpat _ ihr Γ τScr τ hsv harms henv
      cases harms with | cons hchk hrhs _ =>
        have hm := (matchPatternHO_preserves_type_aux (sizeOf p)).1
          p τScr sv _ binds (Nat.le_refl _) hsv hchk hpat
        refine ihr hrhs (pushEnvMany_preserves_type hm.1 hm.2 fun z hz σ' hσ' ↦ ?_)
        rw [checkPattern_boundVarNames hchk] at hz
        exact henv z (by simp [hz]) σ' hσ'
    · intro env p rhs arms sv v hpat _ iha Γ τScr τ hsv harms henv
      cases harms with | cons _ _ harms' =>
        exact iha hsv harms' fun y hy ↦ henv y (by simp [hy])
  refine ⟨m₁, ?_, ?_⟩
  · intro env es vs hes Γ τs ht henv
    refine @HOEvalList.rec
      (motive_1 := fun env e v _ ↦ ∀ {Γ : VarTypeEnv} {τ : Ty}, HasTypeWith Δ Γ e τ →
        (∀ y ∈ freeVars e, ∀ σ, Γ.top y = some σ →
          ∃ hv, lookupEnv env y = some hv ∧ ValHasTypeWith Δ hv σ) →
        ValHasTypeWith Δ v τ)
      (motive_2 := fun env es vs _ ↦ ∀ {Γ : VarTypeEnv} {τs : List Ty}, HasTypeList Δ Γ es τs →
        (∀ y ∈ freeVarsList es, ∀ σ, Γ.top y = some σ →
          ∃ hv, lookupEnv env y = some hv ∧ ValHasTypeWith Δ hv σ) →
        ValHasTypeListWith Δ vs τs)
      (motive_3 := fun _ _ _ _ _ ↦ True)
      (fun env ↦ m₁ (.unit env)) (fun h ↦ m₁ (.var h)) (fun env τ ↦ m₁ (.nil env τ))
      (fun env n ↦ m₁ (.intLit env n)) (fun env b ↦ m₁ (.boolLit env b))
      (fun env q ↦ m₁ (.floatLit env q)) (fun h₁ h₂ _ _ ↦ m₁ (.pair h₁ h₂))
      (fun hes _ ↦ m₁ (.tuple hes)) (fun hes _ ↦ m₁ (.adtCtor hes)) (fun hes _ ↦ m₁ (.record hes))
      (fun he hf _ ↦ m₁ (.proj he hf)) (fun h₁ h₂ hop _ _ ↦ m₁ (.binOp h₁ h₂ hop))
      (fun h₁ h₂ _ _ ↦ m₁ (.cons h₁ h₂)) (fun h₁ h₂ _ _ ↦ m₁ (.seq h₁ h₂))
      (fun h₁ h₂ _ _ ↦ m₁ (.letIn h₁ h₂)) (fun hr _ ↦ m₁ (.letRec hr))
      (fun hs hn _ _ ↦ m₁ (.matchNil hs hn)) (fun hs hc _ _ ↦ m₁ (.matchCons hs hc))
      (fun hs ha _ _ ↦ m₁ (.matchExpr hs ha)) (fun hc htf _ _ ↦ m₁ (.iteTrue hc htf))
      (fun hc htf _ _ ↦ m₁ (.iteFalse hc htf)) (fun env x τ₁ τ₂ body ↦ m₁ (.lam env x τ₁ τ₂ body))
      (fun env x τ₁ τ₂ sp body ↦ m₁ (.lamAnnot env x τ₁ τ₂ sp body))
      (fun h₁ h₂ hb _ _ _ ↦ m₁ (.app h₁ h₂ hb)) (fun h₁ h₂ hb _ _ _ ↦ m₁ (.appRec h₁ h₂ hb))
      (fun env Γ τs ht _ ↦ by cases ht; exact .nil)
      (fun he hes ihe ihes Γ τs ht henv ↦ by
        cases ht with | cons h₁ h₂ =>
          exact .cons (ihe h₁ fun y hy ↦ henv y (by simp [hy]))
            (ihes h₂ fun y hy ↦ henv y (by simp [hy])))
      (fun _ _ _ ↦ trivial)
      (fun _ _ _ ↦ trivial)
      env es vs hes Γ τs ht henv
  · intro env arms sv v harms Γ τScr τ hsv ht henv
    refine @HOEvalMatchArms.rec
      (motive_1 := fun env e v _ ↦ ∀ {Γ : VarTypeEnv} {τ : Ty}, HasTypeWith Δ Γ e τ →
        (∀ y ∈ freeVars e, ∀ σ, Γ.top y = some σ →
          ∃ hv, lookupEnv env y = some hv ∧ ValHasTypeWith Δ hv σ) →
        ValHasTypeWith Δ v τ)
      (motive_2 := fun _ _ _ _ ↦ True)
      (motive_3 := fun env arms sv v _ ↦ ∀ {Γ : VarTypeEnv} {τScr τ : Ty},
        ValHasTypeWith Δ sv τScr → HasTypeArms Δ Γ arms τScr τ →
        (∀ y ∈ freeVarsArms arms, ∀ σ, Γ.top y = some σ →
          ∃ hv, lookupEnv env y = some hv ∧ ValHasTypeWith Δ hv σ) →
        ValHasTypeWith Δ v τ)
      (fun env ↦ m₁ (.unit env)) (fun h ↦ m₁ (.var h)) (fun env τ ↦ m₁ (.nil env τ))
      (fun env n ↦ m₁ (.intLit env n)) (fun env b ↦ m₁ (.boolLit env b))
      (fun env q ↦ m₁ (.floatLit env q)) (fun h₁ h₂ _ _ ↦ m₁ (.pair h₁ h₂))
      (fun hes _ ↦ m₁ (.tuple hes)) (fun hes _ ↦ m₁ (.adtCtor hes)) (fun hes _ ↦ m₁ (.record hes))
      (fun he hf _ ↦ m₁ (.proj he hf)) (fun h₁ h₂ hop _ _ ↦ m₁ (.binOp h₁ h₂ hop))
      (fun h₁ h₂ _ _ ↦ m₁ (.cons h₁ h₂)) (fun h₁ h₂ _ _ ↦ m₁ (.seq h₁ h₂))
      (fun h₁ h₂ _ _ ↦ m₁ (.letIn h₁ h₂)) (fun hr _ ↦ m₁ (.letRec hr))
      (fun hs hn _ _ ↦ m₁ (.matchNil hs hn)) (fun hs hc _ _ ↦ m₁ (.matchCons hs hc))
      (fun hs ha _ _ ↦ m₁ (.matchExpr hs ha)) (fun hc htf _ _ ↦ m₁ (.iteTrue hc htf))
      (fun hc htf _ _ ↦ m₁ (.iteFalse hc htf)) (fun env x τ₁ τ₂ body ↦ m₁ (.lam env x τ₁ τ₂ body))
      (fun env x τ₁ τ₂ sp body ↦ m₁ (.lamAnnot env x τ₁ τ₂ sp body))
      (fun h₁ h₂ hb _ _ _ ↦ m₁ (.app h₁ h₂ hb)) (fun h₁ h₂ hb _ _ _ ↦ m₁ (.appRec h₁ h₂ hb))
      (fun _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
      (fun hpat hrhs ihr Γ τScr τ hsv harms henv ↦ by
        cases harms with | cons hchk htr _ =>
          rcases matchPatternHO_preserves_type hsv hchk hpat with ⟨hmLen, hm⟩
          refine ihr htr (pushEnvMany_preserves_type hmLen hm fun z hz σ' hσ' ↦ ?_)
          rw [checkPattern_boundVarNames hchk] at hz
          exact henv z (by simp [hz]) σ' hσ')
      (fun hpat _ iha Γ τScr τ hsv harms henv ↦ by
        cases harms with | cons _ _ harms' =>
          exact iha hsv harms' fun y hy ↦ henv y (by simp [hy]))
      env arms sv v harms Γ τScr τ hsv ht henv

/-- Type preservation for `HOEval` relative to a type declaration environment `Δ`. -/
theorem hoEval_preservation_with {Δ : TypeEnv} {Γ : VarTypeEnv}
    {env : List (String × HOVal)} {e : Expr} {τ : Ty} {v : HOVal}
    (ht : HasTypeWith Δ Γ e τ) (heval : HOEval env e v)
    (henv : ∀ y ∈ freeVars e, ∀ σ, Γ.top y = some σ →
      ∃ hv, lookupEnv env y = some hv ∧ ValHasTypeWith Δ hv σ) :
    ValHasTypeWith Δ v τ :=
  hoEval_preservation_aux.1 heval ht henv

/-- Type preservation for `HOEval`. -/
theorem hoEval_preservation {Γ : VarTypeEnv} {env : List (String × HOVal)} {e : Expr}
    {τ : Ty} {v : HOVal}
    (ht : HasType Γ e τ) (heval : HOEval env e v)
    (henv : ∀ y ∈ freeVars e, ∀ σ, Γ.top y = some σ →
      ∃ hv, lookupEnv env y = some hv ∧ ValHasType hv σ) :
    ValHasType v τ :=
  hoEval_preservation_with ht heval henv

end Papers.arxiv_2011_14044
