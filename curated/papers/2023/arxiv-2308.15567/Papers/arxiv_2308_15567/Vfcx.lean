module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Wils, Bart Jacobs, "Certifying C
   program correctness with respect to CH2O with VeriFast", arXiv:2308.15567,
   https://arxiv.org/abs/2308.15567. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Insert
public import Papers.arxiv_2308_15567.CoreC

/-!
# VeriFast Cx AST, Finite Stores, and Shallow Symbolic Execution

This module formalizes Section 3.1 and Section 3.2 of Stefan Wils and Bart Jacobs,
*"Certifying C program correctness with respect to CH2O with VeriFast"* (`arXiv:2308.15567`).

## Main definitions

- `VfcxStore`: finite partial map `String → Option ℤ` with explicit `Finset String` domain
  (`def:store.store`, modeling `stdpp`'s `stringmap Z`, `main.tex:460-469`).
- `VfcxExpr`: VeriFast Cx expressions including arithmetic and boolean comparison operators
  (`def:vfcx.expr`, `main.tex:412-423`).
- `VfcxStmt`: VeriFast Cx statements including `skip`, `seq`, `let`, `assign`, `if`,
  invariant-annotated `while`, and `return` (`def:vfcx.stmt`, `main.tex:425-453`), together
  with `simplifyVfStmt` (`main.tex:327`).
- `forZs`, `produce`, `consume`, `vfcxSymExecStmt`, `vfcxSymExecFuncCorrect`,
  `vfcxSymExecProgCorrect`: shallow embedding of VeriFast symbolic execution in Lean `Prop`
  (`def:vfcx_symexec.exec_func_correct`, `def:vfcx_symexec.exec_prog_correct`,
  `main.tex:475-496`).
-/

public section

namespace Papers.arxiv_2308_15567

/-! ### VeriFast Cx Finite Store (`def:store.store`) -/

/-- VeriFast Cx store represented as a finite partial map from variable names (`String`) to
integers (`ℤ`) with explicit finite domain (`def:store.store`, `main.tex:460-469`). -/
@[ext]
structure VfcxStore : Type where
  /-- Partial lookup function. -/
  lookup : String → Option ℤ
  /-- Finite set of bound variable names (`dom stringset σ`). -/
  dom : Finset String
  /-- Domain invariant linking `dom` and `lookup`. -/
  mem_dom_iff : ∀ x, x ∈ dom ↔ lookup x ≠ none

namespace VfcxStore

/-- Extensionality solely in terms of `lookup`. -/
theorem ext_lookup {σ₁ σ₂ : VfcxStore} (h : ∀ x, σ₁.lookup x = σ₂.lookup x) : σ₁ = σ₂ := by
  apply VfcxStore.ext
  · funext x; exact h x
  · ext x; rw [σ₁.mem_dom_iff, σ₂.mem_dom_iff, h x]

/-- Empty VeriFast Cx store. -/
def empty : VfcxStore where
  lookup := fun _ => none
  dom := ∅
  mem_dom_iff := by intro x; simp

@[simp] theorem lookup_empty (x : String) : empty.lookup x = none := by rfl

@[simp] theorem dom_empty : empty.dom = ∅ := by rfl

/-- Bind or update variable `x` to integer `z` in store `σ`. -/
def insert (σ : VfcxStore) (x : String) (z : ℤ) : VfcxStore where
  lookup := fun y => if y = x then some z else σ.lookup y
  dom := Insert.insert x σ.dom
  mem_dom_iff := by
    intro y
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [hyx, σ.mem_dom_iff]

@[simp] theorem lookup_insert_self (σ : VfcxStore) (x : String) (z : ℤ) :
    (σ.insert x z).lookup x = some z := by
  simp [insert]

@[simp] theorem lookup_insert_of_ne (σ : VfcxStore) {x y : String} (h : y ≠ x) (z : ℤ) :
    (σ.insert x z).lookup y = σ.lookup y := by
  simp [insert, h]

@[simp] theorem dom_insert (σ : VfcxStore) (x : String) (z : ℤ) :
    (σ.insert x z).dom = Insert.insert x σ.dom := by rfl

/-- Remove variable `x` from store `σ`. -/
def delete (σ : VfcxStore) (x : String) : VfcxStore where
  lookup := fun y => if y = x then none else σ.lookup y
  dom := σ.dom.erase x
  mem_dom_iff := by
    intro y
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [hyx, σ.mem_dom_iff]

@[simp] theorem lookup_delete_self (σ : VfcxStore) (x : String) :
    (σ.delete x).lookup x = none := by
  simp [delete]

@[simp] theorem lookup_delete_of_ne (σ : VfcxStore) {x y : String} (h : y ≠ x) :
    (σ.delete x).lookup y = σ.lookup y := by
  simp [delete, h]

@[simp] theorem dom_delete (σ : VfcxStore) (x : String) :
    (σ.delete x).dom = σ.dom.erase x := by rfl

theorem delete_insert_of_notMem {σ : VfcxStore} {x : String} (hx : x ∉ σ.dom) (z : ℤ) :
    (σ.insert x z).delete x = σ := by
  apply ext_lookup
  intro y
  by_cases hyx : y = x
  · subst hyx
    have hnone : σ.lookup y = none := by
      by_contra hne
      exact hx ((σ.mem_dom_iff y).mpr hne)
    simp [hnone]
  · simp [hyx]

/-- Well-boundedness predicate `wb σ`: every value stored in `σ` fits in `int` bounds for `K`
(`main.tex:547`). -/
def wb (K : Arch) (σ : VfcxStore) : Prop :=
  ∀ x z, σ.lookup x = some z → K.inRange z

theorem wb_empty (K : Arch) : empty.wb K := by
  intro x z h; simp at h

theorem wb_insert {K : Arch} {σ : VfcxStore} {x : String} {z : ℤ}
    (hwb : σ.wb K) (hz : K.inRange z) : (σ.insert x z).wb K := by
  intro y w hy
  by_cases hyx : y = x
  · subst hyx
    simp only [lookup_insert_self, Option.some.injEq] at hy
    subst hy; exact hz
  · rw [lookup_insert_of_ne _ hyx] at hy
    exact hwb y w hy

theorem wb_delete {K : Arch} {σ : VfcxStore} {x : String} (hwb : σ.wb K) :
    (σ.delete x).wb K := by
  intro y w hy
  by_cases hyx : y = x
  · subst hyx; simp at hy
  · rw [lookup_delete_of_ne _ hyx] at hy
    exact hwb y w hy

theorem lookup_of_mem_dom {σ : VfcxStore} {x : String} (hx : x ∈ σ.dom) :
    ∃ z, σ.lookup x = some z := by
  have hne := (σ.mem_dom_iff x).mp hx
  cases h : σ.lookup x with
  | none => exact False.elim (hne h)
  | some z => exact ⟨z, rfl⟩

/-- Store equivalence modulo a finite set of variables `xs` (`store_equiv_mod xs σ₁ σ₂`,
`main.tex:548`). -/
def storeEquivMod (xs : Finset String) (σ₁ σ₂ : VfcxStore) : Prop :=
  ∀ x, x ∉ xs → σ₁.lookup x = σ₂.lookup x

/-- Apply `storeEquivMod` at a variable outside `xs`. -/
theorem storeEquivMod.apply {xs : Finset String} {σ₁ σ₂ : VfcxStore}
    (h : storeEquivMod xs σ₁ σ₂) {x : String} (hx : x ∉ xs) :
    σ₁.lookup x = σ₂.lookup x :=
  h x hx

/-- Construct `storeEquivMod` from pointwise agreement outside `xs`. -/
theorem storeEquivMod.of_eq {xs : Finset String} {σ₁ σ₂ : VfcxStore}
    (h : ∀ x, x ∉ xs → σ₁.lookup x = σ₂.lookup x) : storeEquivMod xs σ₁ σ₂ :=
  h

end VfcxStore

/-! ### VeriFast Cx Expressions (`def:vfcx.expr`) and Statements (`def:vfcx.stmt`) -/

/-- Unary operators in VeriFast Cx expressions. -/
inductive VfcxUnOp : Type where
  | neg : VfcxUnOp
  | not : VfcxUnOp
  deriving DecidableEq, Repr

/-- Binary operators in VeriFast Cx expressions (arithmetic, comparison, and boolean). -/
inductive VfcxBinOp : Type where
  | add : VfcxBinOp
  | sub : VfcxBinOp
  | mul : VfcxBinOp
  | div : VfcxBinOp
  | mod : VfcxBinOp
  | eq : VfcxBinOp
  | ne : VfcxBinOp
  | lt : VfcxBinOp
  | le : VfcxBinOp
  | gt : VfcxBinOp
  | ge : VfcxBinOp
  | and : VfcxBinOp
  | or : VfcxBinOp
  deriving DecidableEq, Repr

/-- VeriFast Cx expressions (`def:vfcx.expr`, `main.tex:412-423`). -/
inductive VfcxExpr : Type where
  | eInt : ℤ → VfcxExpr
  | eBool : Bool → VfcxExpr
  | eVar : String → VfcxExpr
  | eUnOp : VfcxUnOp → VfcxExpr → VfcxExpr
  | eBinOp : VfcxBinOp → VfcxExpr → VfcxExpr → VfcxExpr
  deriving DecidableEq, Repr

/-- VeriFast Cx statements (`def:vfcx.stmt`, `main.tex:425-453`). -/
inductive VfcxStmt : Type where
  | sSkip : VfcxStmt
  | sSeq : VfcxStmt → VfcxStmt → VfcxStmt
  | sLet : String → VfcxExpr → VfcxStmt → VfcxStmt
  | sAssign : String → VfcxExpr → VfcxStmt
  | sIf : VfcxExpr → VfcxStmt → VfcxStmt → VfcxStmt
  | sWhile : VfcxExpr → VfcxExpr → VfcxStmt → VfcxStmt
  | sReturn : VfcxExpr → VfcxStmt
  deriving DecidableEq, Repr

/-- Simplify sequences of the form `sSeq s sSkip` to `s` (`simplify_vf_stmt`,
`main.tex:327`). -/
def simplifyVfStmt : VfcxStmt → VfcxStmt
  | .sSkip => .sSkip
  | .sSeq s1 s2 =>
    match simplifyVfStmt s1, simplifyVfStmt s2 with
    | s1', .sSkip => s1'
    | s1', s2' => .sSeq s1' s2'
  | .sLet x e body => .sLet x e (simplifyVfStmt body)
  | .sAssign x e => .sAssign x e
  | .sIf cond s1 s2 => .sIf cond (simplifyVfStmt s1) (simplifyVfStmt s2)
  | .sWhile cond inv body => .sWhile cond inv (simplifyVfStmt body)
  | .sReturn e => .sReturn e

/-! ### Expression Evaluation (Bounded C11 Semantics & Mathematical Spec Semantics) -/

/-- Bounded integer evaluation of a VeriFast Cx expression under architecture `K`.
Returns `none` on signed overflow, division/modulo by zero, unbound variable, or non-integer
operator. -/
def vfcxEvalInt (K : Arch) (σ : VfcxStore) : VfcxExpr → Option ℤ
  | .eInt z => if K.inRange z then some z else none
  | .eVar x =>
    match σ.lookup x with
    | some z => if K.inRange z then some z else none
    | none => none
  | .eUnOp .neg e =>
    match vfcxEvalInt K σ e with
    | some z => evalCUnOp K .neg z
    | none => none
  | .eBinOp .add e1 e2 =>
    match vfcxEvalInt K σ e1, vfcxEvalInt K σ e2 with
    | some z1, some z2 => evalCBinOp K .add z1 z2
    | _, _ => none
  | .eBinOp .sub e1 e2 =>
    match vfcxEvalInt K σ e1, vfcxEvalInt K σ e2 with
    | some z1, some z2 => evalCBinOp K .sub z1 z2
    | _, _ => none
  | .eBinOp .mul e1 e2 =>
    match vfcxEvalInt K σ e1, vfcxEvalInt K σ e2 with
    | some z1, some z2 => evalCBinOp K .mul z1 z2
    | _, _ => none
  | .eBinOp .div e1 e2 =>
    match vfcxEvalInt K σ e1, vfcxEvalInt K σ e2 with
    | some z1, some z2 => evalCBinOp K .div z1 z2
    | _, _ => none
  | .eBinOp .mod e1 e2 =>
    match vfcxEvalInt K σ e1, vfcxEvalInt K σ e2 with
    | some z1, some z2 => evalCBinOp K .mod z1 z2
    | _, _ => none
  | _ => none

/-- Bounded boolean/comparison evaluation of a VeriFast Cx expression under architecture `K`
(used for `if` and `while` conditions). -/
def vfcxEvalBool (K : Arch) (σ : VfcxStore) : VfcxExpr → Option Bool
  | .eBool b => some b
  | .eInt z => if K.inRange z then some (decide (z ≠ 0)) else none
  | .eUnOp .not e =>
    match vfcxEvalBool K σ e with
    | some b => some (!b)
    | none => none
  | .eBinOp .eq e1 e2 =>
    match vfcxEvalInt K σ e1, vfcxEvalInt K σ e2 with
    | some z1, some z2 => some (decide (z1 = z2))
    | _, _ => none
  | .eBinOp .ne e1 e2 =>
    match vfcxEvalInt K σ e1, vfcxEvalInt K σ e2 with
    | some z1, some z2 => some (decide (z1 ≠ z2))
    | _, _ => none
  | .eBinOp .lt e1 e2 =>
    match vfcxEvalInt K σ e1, vfcxEvalInt K σ e2 with
    | some z1, some z2 => some (decide (z1 < z2))
    | _, _ => none
  | .eBinOp .le e1 e2 =>
    match vfcxEvalInt K σ e1, vfcxEvalInt K σ e2 with
    | some z1, some z2 => some (decide (z1 ≤ z2))
    | _, _ => none
  | .eBinOp .gt e1 e2 =>
    match vfcxEvalInt K σ e1, vfcxEvalInt K σ e2 with
    | some z1, some z2 => some (decide (z1 > z2))
    | _, _ => none
  | .eBinOp .ge e1 e2 =>
    match vfcxEvalInt K σ e1, vfcxEvalInt K σ e2 with
    | some z1, some z2 => some (decide (z1 ≥ z2))
    | _, _ => none
  | .eBinOp .and e1 e2 =>
    match vfcxEvalBool K σ e1, vfcxEvalBool K σ e2 with
    | some b1, some b2 => some (b1 && b2)
    | _, _ => none
  | .eBinOp .or e1 e2 =>
    match vfcxEvalBool K σ e1, vfcxEvalBool K σ e2 with
    | some b1, some b2 => some (b1 || b2)
    | _, _ => none
  | _ => none

/-- Every successful `vfcxEvalInt` produces an in-range integer. -/
theorem vfcxEvalInt_inRange {K : Arch} {σ : VfcxStore} {e : VfcxExpr} {z : ℤ}
    (h : vfcxEvalInt K σ e = some z) : K.inRange z := by
  cases e with
  | eInt w =>
    simp only [vfcxEvalInt] at h
    by_cases hr : K.inRange w
    · simp only [hr, ↓reduceIte, Option.some.injEq] at h; subst h; exact hr
    · simp [hr] at h
  | eBool _ => simp [vfcxEvalInt] at h
  | eVar x =>
    simp only [vfcxEvalInt] at h
    cases hx : σ.lookup x with
    | none => simp [hx] at h
    | some w =>
      simp only [hx] at h
      by_cases hr : K.inRange w
      · simp only [hr, ↓reduceIte, Option.some.injEq] at h; subst h; exact hr
      · simp [hr] at h
  | eUnOp op e' =>
    cases op with
    | neg =>
      simp only [vfcxEvalInt] at h
      cases he : vfcxEvalInt K σ e' with
      | none => simp [he] at h
      | some w => simp only [he] at h; exact evalCUnOp_inRange h
    | not => simp [vfcxEvalInt] at h
  | eBinOp op e1 e2 =>
    cases op with
    | add | sub | mul | div | mod =>
      simp only [vfcxEvalInt] at h
      cases h1 : vfcxEvalInt K σ e1 with
      | none => simp [h1] at h
      | some w1 =>
        cases h2 : vfcxEvalInt K σ e2 with
        | none => simp [h1, h2] at h
        | some w2 => simp only [h1, h2] at h; exact evalCBinOp_inRange h
    | _ => simp [vfcxEvalInt] at h

/-- Unbounded mathematical integer evaluation of a VeriFast specification expression. -/
def vfcxEvalMathInt (σ : VfcxStore) : VfcxExpr → Option ℤ
  | .eInt z => some z
  | .eVar x => σ.lookup x
  | .eUnOp .neg e => (vfcxEvalMathInt σ e).map (fun z => -z)
  | .eBinOp .add e1 e2 =>
    match vfcxEvalMathInt σ e1, vfcxEvalMathInt σ e2 with
    | some z1, some z2 => some (z1 + z2)
    | _, _ => none
  | .eBinOp .sub e1 e2 =>
    match vfcxEvalMathInt σ e1, vfcxEvalMathInt σ e2 with
    | some z1, some z2 => some (z1 - z2)
    | _, _ => none
  | .eBinOp .mul e1 e2 =>
    match vfcxEvalMathInt σ e1, vfcxEvalMathInt σ e2 with
    | some z1, some z2 => some (z1 * z2)
    | _, _ => none
  | _ => none

/-- Embedding of VeriFast specification assertions (preconditions, postconditions, loop
invariants) as Lean `Prop` (`main.tex:484, 540`). -/
def vfcxEvalProp (σ : VfcxStore) : VfcxExpr → Prop
  | .eBool b => b = true
  | .eUnOp .not e => ¬ vfcxEvalProp σ e
  | .eBinOp .eq e1 e2 =>
    ∃ z1 z2, vfcxEvalMathInt σ e1 = some z1 ∧ vfcxEvalMathInt σ e2 = some z2 ∧ z1 = z2
  | .eBinOp .ne e1 e2 =>
    ∃ z1 z2, vfcxEvalMathInt σ e1 = some z1 ∧ vfcxEvalMathInt σ e2 = some z2 ∧ z1 ≠ z2
  | .eBinOp .lt e1 e2 =>
    ∃ z1 z2, vfcxEvalMathInt σ e1 = some z1 ∧ vfcxEvalMathInt σ e2 = some z2 ∧ z1 < z2
  | .eBinOp .le e1 e2 =>
    ∃ z1 z2, vfcxEvalMathInt σ e1 = some z1 ∧ vfcxEvalMathInt σ e2 = some z2 ∧ z1 ≤ z2
  | .eBinOp .gt e1 e2 =>
    ∃ z1 z2, vfcxEvalMathInt σ e1 = some z1 ∧ vfcxEvalMathInt σ e2 = some z2 ∧ z1 > z2
  | .eBinOp .ge e1 e2 =>
    ∃ z1 z2, vfcxEvalMathInt σ e1 = some z1 ∧ vfcxEvalMathInt σ e2 = some z2 ∧ z1 ≥ z2
  | .eBinOp .and e1 e2 => vfcxEvalProp σ e1 ∧ vfcxEvalProp σ e2
  | .eBinOp .or e1 e2 => vfcxEvalProp σ e1 ∨ vfcxEvalProp σ e2
  | _ => False

@[simp] theorem vfcxEvalProp_true (σ : VfcxStore) : vfcxEvalProp σ (.eBool true) = (true = true) :=
  by rfl

@[simp] theorem vfcxEvalInt_eInt (K : Arch) (σ : VfcxStore) (z : ℤ) :
    vfcxEvalInt K σ (.eInt z) = if K.inRange z then some z else none := by rfl

@[simp] theorem vfcxEvalInt_eVar (K : Arch) (σ : VfcxStore) (x : String) :
    vfcxEvalInt K σ (.eVar x) =
      match σ.lookup x with
      | some z => if K.inRange z then some z else none
      | none => none := by rfl

@[simp] theorem vfcxEvalInt_eUnOp_neg (K : Arch) (σ : VfcxStore) (e : VfcxExpr) :
    vfcxEvalInt K σ (.eUnOp .neg e) =
      match vfcxEvalInt K σ e with
      | some z => evalCUnOp K .neg z
      | none => none := by rfl

@[simp] theorem vfcxEvalInt_eBinOp_add (K : Arch) (σ : VfcxStore) (e1 e2 : VfcxExpr) :
    vfcxEvalInt K σ (.eBinOp .add e1 e2) =
      match vfcxEvalInt K σ e1, vfcxEvalInt K σ e2 with
      | some z1, some z2 => evalCBinOp K .add z1 z2
      | _, _ => none := by rfl

@[simp] theorem vfcxEvalInt_eBinOp_sub (K : Arch) (σ : VfcxStore) (e1 e2 : VfcxExpr) :
    vfcxEvalInt K σ (.eBinOp .sub e1 e2) =
      match vfcxEvalInt K σ e1, vfcxEvalInt K σ e2 with
      | some z1, some z2 => evalCBinOp K .sub z1 z2
      | _, _ => none := by rfl

@[simp] theorem vfcxEvalInt_eBinOp_mul (K : Arch) (σ : VfcxStore) (e1 e2 : VfcxExpr) :
    vfcxEvalInt K σ (.eBinOp .mul e1 e2) =
      match vfcxEvalInt K σ e1, vfcxEvalInt K σ e2 with
      | some z1, some z2 => evalCBinOp K .mul z1 z2
      | _, _ => none := by rfl

@[simp] theorem vfcxEvalInt_eBinOp_div (K : Arch) (σ : VfcxStore) (e1 e2 : VfcxExpr) :
    vfcxEvalInt K σ (.eBinOp .div e1 e2) =
      match vfcxEvalInt K σ e1, vfcxEvalInt K σ e2 with
      | some z1, some z2 => evalCBinOp K .div z1 z2
      | _, _ => none := by rfl

@[simp] theorem vfcxEvalInt_eBinOp_mod (K : Arch) (σ : VfcxStore) (e1 e2 : VfcxExpr) :
    vfcxEvalInt K σ (.eBinOp .mod e1 e2) =
      match vfcxEvalInt K σ e1, vfcxEvalInt K σ e2 with
      | some z1, some z2 => evalCBinOp K .mod z1 z2
      | _, _ => none := by rfl

@[simp] theorem vfcxEvalBool_eBool (K : Arch) (σ : VfcxStore) (b : Bool) :
    vfcxEvalBool K σ (.eBool b) = some b := by rfl

@[simp] theorem vfcxEvalBool_eInt (K : Arch) (σ : VfcxStore) (z : ℤ) :
    vfcxEvalBool K σ (.eInt z) = if K.inRange z then some (decide (z ≠ 0)) else none := by rfl

@[simp] theorem vfcxEvalBool_eUnOp_not (K : Arch) (σ : VfcxStore) (e : VfcxExpr) :
    vfcxEvalBool K σ (.eUnOp .not e) =
      match vfcxEvalBool K σ e with
      | some b => some (!b)
      | none => none := by rfl

@[simp] theorem vfcxEvalBool_eBinOp_eq (K : Arch) (σ : VfcxStore) (e1 e2 : VfcxExpr) :
    vfcxEvalBool K σ (.eBinOp .eq e1 e2) =
      match vfcxEvalInt K σ e1, vfcxEvalInt K σ e2 with
      | some z1, some z2 => some (decide (z1 = z2))
      | _, _ => none := by rfl

@[simp] theorem vfcxEvalBool_eBinOp_ne (K : Arch) (σ : VfcxStore) (e1 e2 : VfcxExpr) :
    vfcxEvalBool K σ (.eBinOp .ne e1 e2) =
      match vfcxEvalInt K σ e1, vfcxEvalInt K σ e2 with
      | some z1, some z2 => some (decide (z1 ≠ z2))
      | _, _ => none := by rfl

@[simp] theorem vfcxEvalBool_eBinOp_lt (K : Arch) (σ : VfcxStore) (e1 e2 : VfcxExpr) :
    vfcxEvalBool K σ (.eBinOp .lt e1 e2) =
      match vfcxEvalInt K σ e1, vfcxEvalInt K σ e2 with
      | some z1, some z2 => some (decide (z1 < z2))
      | _, _ => none := by rfl

@[simp] theorem vfcxEvalBool_eBinOp_le (K : Arch) (σ : VfcxStore) (e1 e2 : VfcxExpr) :
    vfcxEvalBool K σ (.eBinOp .le e1 e2) =
      match vfcxEvalInt K σ e1, vfcxEvalInt K σ e2 with
      | some z1, some z2 => some (decide (z1 ≤ z2))
      | _, _ => none := by rfl

@[simp] theorem vfcxEvalBool_eBinOp_gt (K : Arch) (σ : VfcxStore) (e1 e2 : VfcxExpr) :
    vfcxEvalBool K σ (.eBinOp .gt e1 e2) =
      match vfcxEvalInt K σ e1, vfcxEvalInt K σ e2 with
      | some z1, some z2 => some (decide (z1 > z2))
      | _, _ => none := by rfl

@[simp] theorem vfcxEvalBool_eBinOp_ge (K : Arch) (σ : VfcxStore) (e1 e2 : VfcxExpr) :
    vfcxEvalBool K σ (.eBinOp .ge e1 e2) =
      match vfcxEvalInt K σ e1, vfcxEvalInt K σ e2 with
      | some z1, some z2 => some (decide (z1 ≥ z2))
      | _, _ => none := by rfl

@[simp] theorem vfcxEvalMathInt_eInt (σ : VfcxStore) (z : ℤ) :
    vfcxEvalMathInt σ (.eInt z) = some z := by rfl

@[simp] theorem vfcxEvalMathInt_eVar (σ : VfcxStore) (x : String) :
    vfcxEvalMathInt σ (.eVar x) = σ.lookup x := by rfl

@[simp] theorem vfcxEvalProp_le (σ : VfcxStore) (e1 e2 : VfcxExpr) :
    vfcxEvalProp σ (.eBinOp .le e1 e2) =
      ∃ z1 z2, vfcxEvalMathInt σ e1 = some z1 ∧ vfcxEvalMathInt σ e2 = some z2 ∧ z1 ≤ z2 := by rfl

@[simp] theorem vfcxEvalProp_eq (σ : VfcxStore) (e1 e2 : VfcxExpr) :
    vfcxEvalProp σ (.eBinOp .eq e1 e2) =
      ∃ z1 z2, vfcxEvalMathInt σ e1 = some z1 ∧ vfcxEvalMathInt σ e2 = some z2 ∧ z1 = z2 := by rfl

/-! ### Shallow Symbolic Execution (`vfcx_symexec`, Section 3.2) -/

/-- List of outer variables potentially assigned by statement `s` (used for havocing modified
variables at `while` loop headers). -/
def modVars : VfcxStmt → List String
  | .sSkip => []
  | .sSeq s1 s2 => modVars s1 ++ modVars s2
  | .sLet x _ body => (modVars body).filter (· ≠ x)
  | .sAssign x _ => [x]
  | .sIf _ s1 s2 => modVars s1 ++ modVars s2
  | .sWhile _ _ body => modVars body
  | .sReturn _ => []

/-- Pick fresh in-range integer symbols for each variable in `xs` (`for_Zs`, `main.tex:484`). -/
def forZs (K : Arch) : List String → VfcxStore → (VfcxStore → Prop) → Prop
  | [], σ, k => k σ
  | x :: xs, σ, k => ∀ z, K.inRange z → forZs K xs (σ.insert x z) k

/-- Pick fresh in-range integer symbols for each variable in `xs` already in `σ.dom`
(used when havocing modified variables at a loop header). -/
def forZsInDom (K : Arch) : List String → VfcxStore → (VfcxStore → Prop) → Prop
  | [], σ, k => k σ
  | x :: xs, σ, k =>
    if x ∈ σ.dom then
      ∀ z, K.inRange z → forZsInDom K xs (σ.insert x z) k
    else
      forZsInDom K xs σ k

/-- Eliminator for `forZs`: instantiating `forZs K xs σ k` with any well-bounded store `σ'`
matching `σ` outside `xs` and binding every `x ∈ xs`. -/
theorem forZs_apply {K : Arch} {xs : List String} {σ σ' : VfcxStore} {k : VfcxStore → Prop}
    (h : forZs K xs σ k) (hwb : σ'.wb K)
    (heq : ∀ y, y ∉ xs → σ'.lookup y = σ.lookup y)
    (hdom : ∀ y ∈ xs, y ∈ σ'.dom) : k σ' := by
  induction xs generalizing σ with
  | nil =>
    have hσ : σ' = σ := VfcxStore.ext_lookup fun y => heq y (by simp)
    simpa [forZs, hσ] using h
  | cons x xs' ih =>
    obtain ⟨z, hz⟩ := VfcxStore.lookup_of_mem_dom (hdom x List.mem_cons_self)
    have hzr : K.inRange z := hwb x z hz
    apply ih (h z hzr)
    · intro y hy
      by_cases hyx : y = x
      · subst hyx; simp [hz]
      · simp only [VfcxStore.lookup_insert_of_ne _ hyx]
        exact heq y (by simp [hyx, hy])
    · intro y hy
      exact hdom y (List.mem_cons_of_mem x hy)

/-- Eliminator for `forZsInDom`: instantiating `forZsInDom K xs σ k` with any well-bounded
store `σ'` having the same domain as `σ` and agreeing with `σ` outside `xs`. -/
theorem forZsInDom_apply {K : Arch} {xs : List String} {σ σ' : VfcxStore} {k : VfcxStore → Prop}
    (h : forZsInDom K xs σ k) (hwb : σ'.wb K) (hdom : σ'.dom = σ.dom)
    (heq : ∀ y, y ∉ xs → σ'.lookup y = σ.lookup y) : k σ' := by
  induction xs generalizing σ with
  | nil =>
    have hσ : σ' = σ := VfcxStore.ext_lookup fun y => heq y (by simp)
    simpa [forZsInDom, hσ] using h
  | cons x xs' ih =>
    simp only [forZsInDom] at h
    by_cases hx : x ∈ σ.dom
    · simp only [hx, ↓reduceIte] at h
      obtain ⟨z, hz⟩ := VfcxStore.lookup_of_mem_dom (hdom ▸ hx)
      have hzr : K.inRange z := hwb x z hz
      apply ih (h z hzr)
      · rw [VfcxStore.dom_insert, Finset.insert_eq_of_mem hx, hdom]
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; simp [hz]
        · simp only [VfcxStore.lookup_insert_of_ne _ hyx]
          exact heq y (by simp [hyx, hy])
    · simp only [hx, ↓reduceIte] at h
      apply ih h hdom
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        have h1 : σ.lookup y = none := by
          by_contra hne; exact hx ((σ.mem_dom_iff y).mpr hne)
        have h2 : σ'.lookup y = none := by
          by_contra hne; exact hx (hdom ▸ (σ'.mem_dom_iff y).mpr hne)
        rw [h1, h2]
      · exact heq y (by simp [hyx, hy])

/-- Assume precondition `p` in symbolic execution (`produce`, `main.tex:484`). -/
def produce (p : VfcxExpr) (σ : VfcxStore) (k : Prop) : Prop :=
  vfcxEvalProp σ p → k

/-- Assert postcondition `q` in symbolic execution (`consume`, `main.tex:484`). -/
def consume (q : VfcxExpr) (σ : VfcxStore) : Prop :=
  vfcxEvalProp σ q

/-- Shallow embedding of VeriFast symbolic execution for a statement `s` with postcondition `q`
and normal-exit continuation `k` (`exec_stmt`, `main.tex:484`, Fig. 1). -/
def vfcxSymExecStmt (K : Arch) (q : VfcxExpr) :
    VfcxStmt → VfcxStore → (VfcxStore → Prop) → Prop
  | .sSkip, σ, k => k σ
  | .sSeq s1 s2, σ, k => vfcxSymExecStmt K q s1 σ fun σ' => vfcxSymExecStmt K q s2 σ' k
  | .sLet x e body, σ, k =>
    x ∉ σ.dom ∧ ∃ z, vfcxEvalInt K σ e = some z ∧
      vfcxSymExecStmt K q body (σ.insert x z) fun σ' => k (σ'.delete x)
  | .sAssign x e, σ, k =>
    x ∈ σ.dom ∧ ∃ z, vfcxEvalInt K σ e = some z ∧ k (σ.insert x z)
  | .sIf cond s1 s2, σ, k =>
    ∃ b, vfcxEvalBool K σ cond = some b ∧
      (b = true → vfcxSymExecStmt K q s1 σ k) ∧
      (b = false → vfcxSymExecStmt K q s2 σ k)
  | .sWhile cond inv body, σ, k =>
    vfcxEvalProp σ inv ∧
    forZsInDom K (modVars body) σ fun σ' =>
      vfcxEvalProp σ' inv →
      ∃ b, vfcxEvalBool K σ' cond = some b ∧
        (b = true → vfcxSymExecStmt K q body σ' fun σ'' => vfcxEvalProp σ'' inv) ∧
        (b = false → k σ')
  | .sReturn e, σ, _ =>
    ∃ z, vfcxEvalInt K σ e = some z ∧ consume q (VfcxStore.empty.insert "result" z)

/-- Correct symbolic execution of a VeriFast Cx function with arguments `xs`, precondition `p`,
body `s`, and postcondition `q` (`def:vfcx_symexec.exec_func_correct`, `main.tex:475-485`). -/
def vfcxSymExecFuncCorrect (K : Arch) (xs : List String)
    (p : VfcxExpr) (s : VfcxStmt) (q : VfcxExpr) : Prop :=
  forZs K xs VfcxStore.empty fun σ =>
    produce p σ (vfcxSymExecStmt K q s σ fun _ => False)

/-- Correct symbolic execution of a VeriFast Cx program (`main` taking no arguments with
precondition `p = true`, body `s`, and postcondition `q`;
`def:vfcx_symexec.exec_prog_correct`, `main.tex:487-496`). -/
def vfcxSymExecProgCorrect (K : Arch) (s : VfcxStmt) (q : VfcxExpr) : Prop :=
  vfcxSymExecFuncCorrect K [] (.eBool true) s q

@[simp] theorem modVars_skip : modVars .sSkip = [] := by rfl

@[simp] theorem modVars_seq (s1 s2 : VfcxStmt) :
    modVars (.sSeq s1 s2) = modVars s1 ++ modVars s2 := by rfl

@[simp] theorem modVars_let (x : String) (e : VfcxExpr) (body : VfcxStmt) :
    modVars (.sLet x e body) = (modVars body).filter (· ≠ x) := by rfl

@[simp] theorem modVars_assign (x : String) (e : VfcxExpr) : modVars (.sAssign x e) = [x] := by rfl

@[simp] theorem modVars_if (cond : VfcxExpr) (s1 s2 : VfcxStmt) :
    modVars (.sIf cond s1 s2) = modVars s1 ++ modVars s2 := by rfl

@[simp] theorem modVars_while (cond inv : VfcxExpr) (body : VfcxStmt) :
    modVars (.sWhile cond inv body) = modVars body := by rfl

@[simp] theorem modVars_return (e : VfcxExpr) : modVars (.sReturn e) = [] := by rfl

@[simp] theorem simplifyVfStmt_skip : simplifyVfStmt .sSkip = .sSkip := by rfl

@[simp] theorem simplifyVfStmt_seq (s1 s2 : VfcxStmt) :
    simplifyVfStmt (.sSeq s1 s2) =
      match simplifyVfStmt s1, simplifyVfStmt s2 with
      | s1', .sSkip => s1'
      | s1', s2' => .sSeq s1' s2' := by rfl

@[simp] theorem simplifyVfStmt_let (x : String) (e : VfcxExpr) (body : VfcxStmt) :
    simplifyVfStmt (.sLet x e body) = .sLet x e (simplifyVfStmt body) := by rfl

@[simp] theorem simplifyVfStmt_assign (x : String) (e : VfcxExpr) :
    simplifyVfStmt (.sAssign x e) = .sAssign x e := by rfl

@[simp] theorem simplifyVfStmt_if (cond : VfcxExpr) (s1 s2 : VfcxStmt) :
    simplifyVfStmt (.sIf cond s1 s2) = .sIf cond (simplifyVfStmt s1) (simplifyVfStmt s2) := by rfl

@[simp] theorem simplifyVfStmt_while (cond inv : VfcxExpr) (body : VfcxStmt) :
    simplifyVfStmt (.sWhile cond inv body) = .sWhile cond inv (simplifyVfStmt body) := by rfl

@[simp] theorem simplifyVfStmt_return (e : VfcxExpr) :
    simplifyVfStmt (.sReturn e) = .sReturn e := by rfl

/-- Relating `vfcxSymExecProgCorrect` to `vfcxSymExecFuncCorrect` on empty arguments. -/
theorem vfcxSymExecProgCorrect_eq_func (K : Arch) (s : VfcxStmt) (q : VfcxExpr) :
    vfcxSymExecProgCorrect K s q ↔ vfcxSymExecFuncCorrect K [] (.eBool true) s q := by
  rfl

@[simp] theorem forZs_nil (K : Arch) (σ : VfcxStore) (k : VfcxStore → Prop) :
    forZs K [] σ k = k σ := by rfl

@[simp] theorem forZs_cons (K : Arch) (x : String) (xs : List String) (σ : VfcxStore)
    (k : VfcxStore → Prop) :
    forZs K (x :: xs) σ k = ∀ z, K.inRange z → forZs K xs (σ.insert x z) k := by rfl

@[simp] theorem forZsInDom_nil (K : Arch) (σ : VfcxStore) (k : VfcxStore → Prop) :
    forZsInDom K [] σ k = k σ := by rfl

@[simp] theorem forZsInDom_cons (K : Arch) (x : String) (xs : List String) (σ : VfcxStore)
    (k : VfcxStore → Prop) :
    forZsInDom K (x :: xs) σ k =
      if x ∈ σ.dom then ∀ z, K.inRange z → forZsInDom K xs (σ.insert x z) k
      else forZsInDom K xs σ k := by rfl

/-- Characterization of `vfcxSymExecFuncCorrect`. -/
theorem vfcxSymExecFuncCorrect_iff (K : Arch) (xs : List String)
    (p : VfcxExpr) (s : VfcxStmt) (q : VfcxExpr) :
    vfcxSymExecFuncCorrect K xs p s q ↔
      forZs K xs VfcxStore.empty fun σ =>
        vfcxEvalProp σ p → vfcxSymExecStmt K q s σ fun _ => False := by
  rfl

/-- Characterization of `vfcxSymExecProgCorrect`. -/
theorem vfcxSymExecProgCorrect_iff (K : Arch) (s : VfcxStmt) (q : VfcxExpr) :
    vfcxSymExecProgCorrect K s q ↔ vfcxSymExecStmt K q s VfcxStore.empty fun _ => False := by
  simp [vfcxSymExecProgCorrect, vfcxSymExecFuncCorrect, produce]

@[simp] theorem vfcxSymExecStmt_skip (K : Arch) (q : VfcxExpr) (σ : VfcxStore)
    (k : VfcxStore → Prop) : vfcxSymExecStmt K q .sSkip σ k = k σ := by rfl

@[simp] theorem vfcxSymExecStmt_seq (K : Arch) (q : VfcxExpr) (s1 s2 : VfcxStmt) (σ : VfcxStore)
    (k : VfcxStore → Prop) :
    vfcxSymExecStmt K q (.sSeq s1 s2) σ k =
      vfcxSymExecStmt K q s1 σ fun σ' => vfcxSymExecStmt K q s2 σ' k := by rfl

@[simp] theorem vfcxSymExecStmt_let (K : Arch) (q : VfcxExpr) (x : String) (e : VfcxExpr)
    (body : VfcxStmt) (σ : VfcxStore) (k : VfcxStore → Prop) :
    vfcxSymExecStmt K q (.sLet x e body) σ k =
      (x ∉ σ.dom ∧ ∃ z, vfcxEvalInt K σ e = some z ∧
        vfcxSymExecStmt K q body (σ.insert x z) fun σ' => k (σ'.delete x)) := by rfl

@[simp] theorem vfcxSymExecStmt_assign (K : Arch) (q : VfcxExpr) (x : String) (e : VfcxExpr)
    (σ : VfcxStore) (k : VfcxStore → Prop) :
    vfcxSymExecStmt K q (.sAssign x e) σ k =
      (x ∈ σ.dom ∧ ∃ z, vfcxEvalInt K σ e = some z ∧ k (σ.insert x z)) := by rfl

@[simp] theorem vfcxSymExecStmt_if (K : Arch) (q cond : VfcxExpr) (s1 s2 : VfcxStmt)
    (σ : VfcxStore) (k : VfcxStore → Prop) :
    vfcxSymExecStmt K q (.sIf cond s1 s2) σ k =
      (∃ b, vfcxEvalBool K σ cond = some b ∧
        (b = true → vfcxSymExecStmt K q s1 σ k) ∧
        (b = false → vfcxSymExecStmt K q s2 σ k)) := by rfl

@[simp] theorem vfcxSymExecStmt_while (K : Arch) (q cond inv : VfcxExpr) (body : VfcxStmt)
    (σ : VfcxStore) (k : VfcxStore → Prop) :
    vfcxSymExecStmt K q (.sWhile cond inv body) σ k =
      (vfcxEvalProp σ inv ∧
        forZsInDom K (modVars body) σ fun σ' =>
          vfcxEvalProp σ' inv →
          ∃ b, vfcxEvalBool K σ' cond = some b ∧
            (b = true → vfcxSymExecStmt K q body σ' fun σ'' => vfcxEvalProp σ'' inv) ∧
            (b = false → k σ')) := by rfl

@[simp] theorem vfcxSymExecStmt_return (K : Arch) (q e : VfcxExpr) (σ : VfcxStore)
    (k : VfcxStore → Prop) :
    vfcxSymExecStmt K q (.sReturn e) σ k =
      (∃ z, vfcxEvalInt K σ e = some z ∧ vfcxEvalProp (VfcxStore.empty.insert "result" z) q) := by
  rfl

end Papers.arxiv_2308_15567
