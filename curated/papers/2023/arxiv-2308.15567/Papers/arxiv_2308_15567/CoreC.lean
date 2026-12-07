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

public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Relation
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.NormNum

/-!
# CH2O Core C Architecture, Syntax, Memory, and Small-Step Semantics

This module formalizes the CH2O Core C foundation targeted by Stefan Wils and Bart Jacobs,
*"Certifying C program correctness with respect to CH2O with VeriFast"* (`arXiv:2308.15567`),
building on Robbert Krebbers's CH2O formalization of C11.

## Main definitions

- `Arch` and `lp64`: C11 integer rank architecture parameters (Section 2.4.1).
- `CType`, `TypeEnv`, `TypeEnv.Valid`: Core C types and type environments `Γ`.
- `CExpr`, `CStmt`, `FunEnv`, `FunEnv.Valid`: Core C expressions, statements, and
  function environments `δ` with de Bruijn indexed local variables.
- `Mem`: heap memory mapping allocated addresses to values (including indeterminate
  uninitialized cells `Val.vIndet`), with disjoint union for separation logic.
- `RCStep`, `RCStepStar`, `rcStepLTS`: `ρ`-extended small-step operational semantics
  `Γ \ δ \ ρ ⊢_s S1 ⇒ S2` and its reflexive-transitive closure.
- `ch2oRsExecFuncCorrect`, `ch2oRsExecProgCorrect`: CH2O small-step function and program
  correctness predicates (`def:ch2o_rs.exec_func_correct`, `def:ch2o_rs.exec_prog_correct`).
-/

public section

namespace Papers.arxiv_2308_15567

/-! ### Architecture Rank and Integer Data Model -/

/-- Integer ranks in the C11 standard (`char`, `short`, `int`, `long`, `long long`). -/
inductive IntRank : Type where
  | char : IntRank
  | short : IntRank
  | int : IntRank
  | long : IntRank
  | longLong : IntRank
  deriving DecidableEq, Repr

/-- C11 architecture specification `K` providing bit-widths for integer ranks. -/
@[ext]
structure Arch : Type where
  /-- Bit-width of each integer rank. -/
  bitwidth : IntRank → ℕ
  /-- Minimum width of `char` is at least 8 bits (C11 §5.2.4.2.1). -/
  char_ge : 8 ≤ bitwidth .char
  /-- `short` is at least as wide as `char` and at least 16 bits. -/
  short_ge : max 16 (bitwidth .char) ≤ bitwidth .short
  /-- `int` is at least as wide as `short`. -/
  int_ge : bitwidth .short ≤ bitwidth .int
  /-- `long` is at least as wide as `int` and at least 32 bits. -/
  long_ge : max 32 (bitwidth .int) ≤ bitwidth .long
  /-- `long long` is at least as wide as `long` and at least 64 bits. -/
  longLong_ge : max 64 (bitwidth .long) ≤ bitwidth .longLong

/-- Minimum representable two's-complement signed `int` value under architecture `K`. -/
def Arch.intMin (K : Arch) : ℤ := -(2 ^ (K.bitwidth .int - 1) : ℤ)

/-- Maximum representable two's-complement signed `int` value under architecture `K`. -/
def Arch.intMax (K : Arch) : ℤ := (2 ^ (K.bitwidth .int - 1) : ℤ) - 1

/-- Predicate stating that an integer `z` fits within signed `int` bounds for `K`. -/
def Arch.inRange (K : Arch) (z : ℤ) : Prop :=
  K.intMin ≤ z ∧ z ≤ K.intMax

instance Arch.instDecidableInRange (K : Arch) (z : ℤ) : Decidable (K.inRange z) :=
  inferInstanceAs (Decidable (K.intMin ≤ z ∧ z ≤ K.intMax))

/-- Signed `int` bit-width is always at least 16 bits. -/
theorem Arch.int_bitwidth_ge_16 (K : Arch) : 16 ≤ K.bitwidth .int := by
  have h1 := K.short_ge
  have h2 := K.int_ge
  omega

/-- Lower bound on `K.intMin` (at most `-32768`). -/
theorem Arch.intMin_le_neg_32768 (K : Arch) : K.intMin ≤ -32768 := by
  unfold Arch.intMin
  have h16 : 15 ≤ K.bitwidth .int - 1 := by
    have := K.int_bitwidth_ge_16
    omega
  have hpow : (2 : ℤ) ^ 15 ≤ (2 : ℤ) ^ (K.bitwidth .int - 1) :=
    pow_le_pow_right₀ (by norm_num) h16
  omega

/-- Upper bound on `K.intMax` (at least `32767`). -/
theorem Arch.intMax_ge_32767 (K : Arch) : 32767 ≤ K.intMax := by
  unfold Arch.intMax
  have h16 : 15 ≤ K.bitwidth .int - 1 := by
    have := K.int_bitwidth_ge_16
    omega
  have hpow : (2 : ℤ) ^ 15 ≤ (2 : ℤ) ^ (K.bitwidth .int - 1) :=
    pow_le_pow_right₀ (by norm_num) h16
  omega

/-- Zero is always in the signed `int` range of any valid architecture `K`. -/
theorem Arch.inRange_zero (K : Arch) : K.inRange 0 := by
  have hmin := K.intMin_le_neg_32768
  have hmax := K.intMax_ge_32767
  exact ⟨by omega, by omega⟩

/-- One is always in the signed `int` range of any valid architecture `K`. -/
theorem Arch.inRange_one (K : Arch) : K.inRange 1 := by
  have hmin := K.intMin_le_neg_32768
  have hmax := K.intMax_ge_32767
  exact ⟨by omega, by omega⟩

/-- The LP64 architecture model (`char` 8, `short` 16, `int` 32, `long` 64, `long long` 64),
used in Section 2.4.1 (`main.tex:314`). -/
def lp64 : Arch where
  bitwidth
    | .char => 8
    | .short => 16
    | .int => 32
    | .long => 64
    | .longLong => 64
  char_ge := by decide
  short_ge := by decide
  int_ge := by decide
  long_ge := by decide
  longLong_ge := by decide

/-- Minimum signed `int` in LP64 (`-2147483648`). -/
@[simp]
theorem lp64_intMin : lp64.intMin = -2147483648 := by
  decide

/-- Maximum signed `int` in LP64 (`2147483647`). -/
@[simp]
theorem lp64_intMax : lp64.intMax = 2147483647 := by
  decide

/-- Explicit characterization of `lp64.inRange z`. -/
theorem lp64_inRange_iff (z : ℤ) : lp64.inRange z ↔ -2147483648 ≤ z ∧ z ≤ 2147483647 := by
  simp [Arch.inRange]

/-! ### Core C Types, Values, Operators, and Syntax -/

/-- Core C types (`void`, `int`, pointers, arrays, and named struct/union tags). -/
inductive CType : Type where
  | void : CType
  | int : CType
  | ptr : CType → CType
  | array : CType → ℕ → CType
  | compound : String → CType
  deriving DecidableEq, Repr

/-- Function signature in a Core C type environment `Γ`. -/
@[ext]
structure FunSig : Type where
  /-- Parameter types of the function. -/
  params : List CType
  /-- Return type of the function. -/
  ret : CType
  deriving DecidableEq, Repr

/-- Type environment `Γ` mapping compound tags to fields and function names to signatures
(Krebbers Def 3.3.3; `main.tex:765`). -/
@[ext]
structure TypeEnv : Type where
  /-- Field layouts of named `struct`/`union` compound types. -/
  compounds : String → Option (List CType)
  /-- Declared function signatures. -/
  funs : String → Option FunSig

/-- Validity predicate `✓ Γ` on a type environment `Γ` (Krebbers Def 3.3.6; `main.tex:780`):
every declared compound type has a non-empty field list. -/
def TypeEnv.Valid (Γ : TypeEnv) : Prop :=
  ∀ tag fs, Γ.compounds tag = some fs → fs ≠ []

/-- Construct `TypeEnv.Valid` pointwise. -/
theorem TypeEnv.Valid.of_forall {Γ : TypeEnv}
    (h : ∀ tag fs, Γ.compounds tag = some fs → fs ≠ []) : Γ.Valid :=
  h

/-- Empty type environment (valid). -/
def TypeEnv.empty : TypeEnv where
  compounds := fun _ => none
  funs := fun _ => none

/-- The empty type environment is valid. -/
theorem TypeEnv.valid_empty : TypeEnv.empty.Valid := by
  intro _ _ h
  simp [TypeEnv.empty] at h

/-- Runtime values in CH2O Core C: signed integers, memory addresses, or indeterminate
(uninitialized) values. -/
inductive Val : Type where
  | vInt : ℤ → Val
  | vPtr : ℕ → Val
  | vIndet : Val
  deriving DecidableEq, Repr

/-- Unary operators in Core C expressions. -/
inductive CUnOp : Type where
  | neg : CUnOp
  | not : CUnOp
  deriving DecidableEq, Repr

/-- Binary operators in Core C expressions (arithmetic and comparison). -/
inductive CBinOp : Type where
  | add : CBinOp
  | sub : CBinOp
  | mul : CBinOp
  | div : CBinOp
  | mod : CBinOp
  | eq : CBinOp
  | ne : CBinOp
  | lt : CBinOp
  | le : CBinOp
  | gt : CBinOp
  | ge : CBinOp
  deriving DecidableEq, Repr

/-- Checked C11 unary integer operation under architecture `K`.
Returns `none` on signed overflow (e.g. negating `intMin`). -/
def evalCUnOp (K : Arch) (op : CUnOp) (z : ℤ) : Option ℤ :=
  if K.inRange z then
    match op with
    | .neg => if K.inRange (-z) then some (-z) else none
    | .not => some (if z = 0 then 1 else 0)
  else
    none

/-- Checked C11 binary integer operation under architecture `K`.
Returns `none` on signed overflow, division/modulo by zero, or `intMin / (-1)`. -/
def evalCBinOp (K : Arch) (op : CBinOp) (z1 z2 : ℤ) : Option ℤ :=
  if K.inRange z1 ∧ K.inRange z2 then
    match op with
    | .add => if K.inRange (z1 + z2) then some (z1 + z2) else none
    | .sub => if K.inRange (z1 - z2) then some (z1 - z2) else none
    | .mul => if K.inRange (z1 * z2) then some (z1 * z2) else none
    | .div =>
      if z2 ≠ 0 ∧ K.inRange (Int.tdiv z1 z2) then some (Int.tdiv z1 z2) else none
    | .mod =>
      if z2 ≠ 0 ∧ K.inRange (Int.tdiv z1 z2) ∧ K.inRange (Int.tmod z1 z2) then
        some (Int.tmod z1 z2)
      else none
    | .eq => some (if z1 = z2 then 1 else 0)
    | .ne => some (if z1 ≠ z2 then 1 else 0)
    | .lt => some (if z1 < z2 then 1 else 0)
    | .le => some (if z1 ≤ z2 then 1 else 0)
    | .gt => some (if z1 > z2 then 1 else 0)
    | .ge => some (if z1 ≥ z2 then 1 else 0)
  else
    none

/-- Every successful unary evaluation produces an in-range `int`. -/
theorem evalCUnOp_inRange {K : Arch} {op : CUnOp} {z r : ℤ}
    (h : evalCUnOp K op z = some r) : K.inRange r := by
  unfold evalCUnOp at h
  by_cases hz : K.inRange z
  · simp only [hz, ↓reduceIte] at h
    cases op with
    | neg =>
      by_cases hneg : K.inRange (-z)
      · simp only [hneg, ↓reduceIte, Option.some.injEq] at h
        subst h; exact hneg
      · simp [hneg] at h
    | not =>
      simp only [Option.some.injEq] at h
      subst h
      by_cases h0 : z = 0
      · simp [h0, K.inRange_one]
      · simp [h0, K.inRange_zero]
  · simp [hz] at h

/-- Every successful binary evaluation produces an in-range `int`. -/
theorem evalCBinOp_inRange {K : Arch} {op : CBinOp} {z1 z2 r : ℤ}
    (h : evalCBinOp K op z1 z2 = some r) : K.inRange r := by
  unfold evalCBinOp at h
  by_cases hz : K.inRange z1 ∧ K.inRange z2
  · simp only [hz.1, hz.2, and_self, ↓reduceIte] at h
    cases op with
    | add =>
      by_cases hr : K.inRange (z1 + z2)
      · simp only [hr, ↓reduceIte] at h; cases h; exact hr
      · simp only [hr, ↓reduceIte] at h; cases h
    | sub =>
      by_cases hr : K.inRange (z1 - z2)
      · simp only [hr, ↓reduceIte] at h; cases h; exact hr
      · simp only [hr, ↓reduceIte] at h; cases h
    | mul =>
      by_cases hr : K.inRange (z1 * z2)
      · simp only [hr, ↓reduceIte] at h; cases h; exact hr
      · simp only [hr, ↓reduceIte] at h; cases h
    | div =>
      by_cases hr : z2 ≠ 0 ∧ K.inRange (Int.tdiv z1 z2)
      · simp only [hr.1, hr.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at h
        cases h; exact hr.2
      · simp only [hr, ↓reduceIte] at h; cases h
    | mod =>
      by_cases hr : z2 ≠ 0 ∧ K.inRange (Int.tdiv z1 z2) ∧ K.inRange (Int.tmod z1 z2)
      · simp only [hr.1, hr.2.1, hr.2.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at h
        cases h; exact hr.2.2
      · simp only [hr, ↓reduceIte] at h; cases h
    | eq => cases h; split_ifs <;> [exact K.inRange_one; exact K.inRange_zero]
    | ne => cases h; split_ifs <;> [exact K.inRange_one; exact K.inRange_zero]
    | lt => cases h; split_ifs <;> [exact K.inRange_one; exact K.inRange_zero]
    | le => cases h; split_ifs <;> [exact K.inRange_one; exact K.inRange_zero]
    | gt => cases h; split_ifs <;> [exact K.inRange_one; exact K.inRange_zero]
    | ge => cases h; split_ifs <;> [exact K.inRange_one; exact K.inRange_zero]
  · simp only [hz, ↓reduceIte] at h; cases h

/-- Evaluation of logical negation `not` on an in-range integer. -/
theorem evalCUnOp_not_of_inRange {K : Arch} {z : ℤ} (hz : K.inRange z) :
    evalCUnOp K .not z = some (if z = 0 then 1 else 0) := by
  simp [evalCUnOp, hz]

/-- Evaluation of equality comparison on in-range integers. -/
theorem evalCBinOp_eq_of_inRange {K : Arch} {z1 z2 : ℤ} (h1 : K.inRange z1) (h2 : K.inRange z2) :
    evalCBinOp K .eq z1 z2 = some (if z1 = z2 then 1 else 0) := by
  simp [evalCBinOp, h1, h2]

/-- Evaluation of inequality comparison on in-range integers. -/
theorem evalCBinOp_ne_of_inRange {K : Arch} {z1 z2 : ℤ} (h1 : K.inRange z1) (h2 : K.inRange z2) :
    evalCBinOp K .ne z1 z2 = some (if z1 ≠ z2 then 1 else 0) := by
  simp [evalCBinOp, h1, h2]

/-- Evaluation of `<` comparison on in-range integers. -/
theorem evalCBinOp_lt_of_inRange {K : Arch} {z1 z2 : ℤ} (h1 : K.inRange z1) (h2 : K.inRange z2) :
    evalCBinOp K .lt z1 z2 = some (if z1 < z2 then 1 else 0) := by
  simp [evalCBinOp, h1, h2]

/-- Evaluation of `≤` comparison on in-range integers. -/
theorem evalCBinOp_le_of_inRange {K : Arch} {z1 z2 : ℤ} (h1 : K.inRange z1) (h2 : K.inRange z2) :
    evalCBinOp K .le z1 z2 = some (if z1 ≤ z2 then 1 else 0) := by
  simp [evalCBinOp, h1, h2]

/-- Evaluation of `>` comparison on in-range integers. -/
theorem evalCBinOp_gt_of_inRange {K : Arch} {z1 z2 : ℤ} (h1 : K.inRange z1) (h2 : K.inRange z2) :
    evalCBinOp K .gt z1 z2 = some (if z1 > z2 then 1 else 0) := by
  simp [evalCBinOp, h1, h2]

/-- Evaluation of `≥` comparison on in-range integers. -/
theorem evalCBinOp_ge_of_inRange {K : Arch} {z1 z2 : ℤ} (h1 : K.inRange z1) (h2 : K.inRange z2) :
    evalCBinOp K .ge z1 z2 = some (if z1 ≥ z2 then 1 else 0) := by
  simp [evalCBinOp, h1, h2]

/-- Evaluation of subtraction on in-range integers whose difference is in range. -/
theorem evalCBinOp_sub_of_inRange {K : Arch} {z1 z2 : ℤ}
    (h1 : K.inRange z1) (h2 : K.inRange z2) (hr : K.inRange (z1 - z2)) :
    evalCBinOp K .sub z1 z2 = some (z1 - z2) := by
  simp [evalCBinOp, h1, h2, hr]

/-- Evaluation of addition on in-range integers whose sum is in range. -/
theorem evalCBinOp_add_of_inRange {K : Arch} {z1 z2 : ℤ}
    (h1 : K.inRange z1) (h2 : K.inRange z2) (hr : K.inRange (z1 + z2)) :
    evalCBinOp K .add z1 z2 = some (z1 + z2) := by
  simp [evalCBinOp, h1, h2, hr]

/-- Division by zero fails (`evalCBinOp K .div z 0 = none`). -/
theorem evalCBinOp_div_zero (K : Arch) (z : ℤ) : evalCBinOp K .div z 0 = none := by
  simp [evalCBinOp]

/-- Signed addition overflow fails (`evalCBinOp K .add z1 z2 = none`). -/
theorem evalCBinOp_add_of_not_inRange {K : Arch} {z1 z2 : ℤ} (h : ¬ K.inRange (z1 + z2)) :
    evalCBinOp K .add z1 z2 = none := by
  unfold evalCBinOp
  by_cases hz : K.inRange z1 ∧ K.inRange z2
  · simp only [hz.1, hz.2, and_self, ↓reduceIte, h]
  · simp only [hz, ↓reduceIte]

/-- CH2O Core C expressions `expr K` (Krebbers Def 6.1.4; `main.tex:610`).
Local variables are referenced by de Bruijn index `eVar n` (evaluating to their address);
reading a local variable uses `eLoad (eVar n)`. -/
inductive CExpr : Type where
  | eVar : ℕ → CExpr
  | eVal : Val → CExpr
  | eLoad : CExpr → CExpr
  | eAssign : CExpr → CExpr → CExpr
  | eUnOp : CUnOp → CExpr → CExpr
  | eBinOp : CBinOp → CExpr → CExpr → CExpr
  | eCall0 : String → CExpr
  | eCall1 : String → CExpr → CExpr
  | eIf : CExpr → CExpr → CExpr → CExpr
  | eComma : CExpr → CExpr → CExpr
  | eCast : CType → CExpr → CExpr
  | eAbort : CExpr
  deriving DecidableEq, Repr

/-- CH2O Core C statements `stmt K` (Krebbers Def 6.2.2; `main.tex:610`). -/
inductive CStmt : Type where
  | sSkip : CStmt
  | sDo : CExpr → CStmt
  | sGoto : String → CStmt
  | sThrow : ℕ → CStmt
  | sReturn : Option CExpr → CStmt
  | sCase : Option ℤ → CStmt
  | sComp : CStmt → CStmt → CStmt
  | sLoop : CStmt → CStmt
  | sIf : CExpr → CStmt → CStmt → CStmt
  | sSwitch : CExpr → CStmt → CStmt
  | sCatch : CStmt → CStmt
  | sLabel : String → CStmt → CStmt
  | sLocal : CType → CStmt → CStmt
  deriving DecidableEq, Repr

/-- Shift all de Bruijn indices in a Core C expression `e` at or above cutoff `c` by `1`. -/
def CExpr.shift (c : ℕ) : CExpr → CExpr
  | .eVar n => .eVar (if c ≤ n then n + 1 else n)
  | .eVal v => .eVal v
  | .eLoad e => .eLoad (e.shift c)
  | .eAssign e1 e2 => .eAssign (e1.shift c) (e2.shift c)
  | .eUnOp op e => .eUnOp op (e.shift c)
  | .eBinOp op e1 e2 => .eBinOp op (e1.shift c) (e2.shift c)
  | .eCall0 f => .eCall0 f
  | .eCall1 f arg => .eCall1 f (arg.shift c)
  | .eIf e0 e1 e2 => .eIf (e0.shift c) (e1.shift c) (e2.shift c)
  | .eComma e1 e2 => .eComma (e1.shift c) (e2.shift c)
  | .eCast τ e => .eCast τ (e.shift c)
  | .eAbort => .eAbort

@[simp] theorem CExpr.shift_eVar (c n : ℕ) :
    (CExpr.eVar n).shift c = .eVar (if c ≤ n then n + 1 else n) := by rfl

@[simp] theorem CExpr.shift_eVal (c : ℕ) (v : Val) :
    (CExpr.eVal v).shift c = .eVal v := by rfl

@[simp] theorem CExpr.shift_eLoad (c : ℕ) (e : CExpr) :
    (CExpr.eLoad e).shift c = .eLoad (e.shift c) := by rfl

@[simp] theorem CExpr.shift_eUnOp (c : ℕ) (op : CUnOp) (e : CExpr) :
    (CExpr.eUnOp op e).shift c = .eUnOp op (e.shift c) := by rfl

@[simp] theorem CExpr.shift_eBinOp (c : ℕ) (op : CBinOp) (e1 e2 : CExpr) :
    (CExpr.eBinOp op e1 e2).shift c = .eBinOp op (e1.shift c) (e2.shift c) := by rfl

/-- Core C function environment `δ` mapping function names to bodies
(Krebbers Def 6.2.5; `main.tex:766`). -/
abbrev FunEnv : Type := String → Option CStmt

/-- Static typing predicate for Core C expressions in a context of `n` `int` locals. -/
inductive CExprTyped (K : Arch) : ℕ → CExpr → Prop where
  | val {n : ℕ} {z : ℤ} : K.inRange z → CExprTyped K n (.eVal (.vInt z))
  | loadVar {n idx : ℕ} : idx < n → CExprTyped K n (.eLoad (.eVar idx))
  | assignVar {n idx : ℕ} {e : CExpr} :
      idx < n → CExprTyped K n e → CExprTyped K n (.eAssign (.eVar idx) e)
  | unOp {n : ℕ} {op : CUnOp} {e : CExpr} :
      CExprTyped K n e → CExprTyped K n (.eUnOp op e)
  | binOp {n : ℕ} {op : CBinOp} {e1 e2 : CExpr} :
      CExprTyped K n e1 → CExprTyped K n e2 → CExprTyped K n (.eBinOp op e1 e2)

/-- Static typing predicate for Core C statements returning `int` (or diverging) in a context of
`n` `int` locals (corresponding to Krebbers Def 6.2.7; `main.tex:780`). -/
inductive CStmtTyped (K : Arch) : ℕ → CStmt → Prop where
  | skip {n : ℕ} : CStmtTyped K n .sSkip
  | doExpr {n : ℕ} {e : CExpr} : CExprTyped K n e → CStmtTyped K n (.sDo e)
  | throw {n d : ℕ} : CStmtTyped K n (.sThrow d)
  | ret {n : ℕ} {e : CExpr} : CExprTyped K n e → CStmtTyped K n (.sReturn (some e))
  | comp {n : ℕ} {s1 s2 : CStmt} :
      CStmtTyped K n s1 → CStmtTyped K n s2 → CStmtTyped K n (.sComp s1 s2)
  | loop {n : ℕ} {s : CStmt} : CStmtTyped K n s → CStmtTyped K n (.sLoop s)
  | ifStmt {n : ℕ} {e : CExpr} {s1 s2 : CStmt} :
      CExprTyped K n e → CStmtTyped K n s1 → CStmtTyped K n s2 → CStmtTyped K n (.sIf e s1 s2)
  | catchStmt {n : ℕ} {s : CStmt} : CStmtTyped K n s → CStmtTyped K n (.sCatch s)
  | localInt {n : ℕ} {s : CStmt} : CStmtTyped K (n + 1) s → CStmtTyped K n (.sLocal .int s)

/-- Validity predicate `Γ ⊢ δ` on a Core C function environment `δ`
(Krebbers Def 6.2.9; `main.tex:780`). -/
def FunEnv.Valid (K : Arch) (Γ : TypeEnv) (δ : FunEnv) : Prop :=
  ∀ f s, δ f = some s → ∃ sig, Γ.funs f = some sig ∧ CStmtTyped K sig.params.length s

/-- Construct `FunEnv.Valid` pointwise. -/
theorem FunEnv.Valid.of_forall {K : Arch} {Γ : TypeEnv} {δ : FunEnv}
    (h : ∀ f s, δ f = some s → ∃ sig, Γ.funs f = some sig ∧ CStmtTyped K sig.params.length s) :
    FunEnv.Valid K Γ δ :=
  h

/-- Empty function environment. -/
def FunEnv.empty : FunEnv := fun _ => none

/-- The empty function environment is valid under any `Γ`. -/
theorem FunEnv.valid_empty (K : Arch) (Γ : TypeEnv) : FunEnv.Valid K Γ FunEnv.empty := by
  intro f s h
  simp [FunEnv.empty] at h

/-! ### Heap Memory with Finite Support and Separation Algebra -/

/-- Heap memory in Core C mapping allocated addresses `ℕ` to runtime values `Val`,
with finite allocated domain so fresh allocation is always possible. -/
@[ext]
structure Mem : Type where
  /-- Lookup function from address to optional stored value. -/
  cells : ℕ → Option Val
  /-- Only finitely many addresses are allocated. -/
  finite : { a : ℕ | cells a ≠ none }.Finite

namespace Mem

/-- Empty heap memory with no allocated cells. -/
def empty : Mem where
  cells := fun _ => none
  finite := by simp

@[simp]
theorem cells_empty (a : ℕ) : Mem.empty.cells a = none := by rfl

/-- Singleton heap memory containing one allocated cell `a ↦ v`. -/
def singleton (a : ℕ) (v : Val) : Mem where
  cells := fun b => if b = a then some v else none
  finite := by
    refine (Set.finite_singleton a).subset ?_
    intro b hb
    simp only [Set.mem_ofPred_eq] at hb
    by_contra hne
    rw [Set.mem_singleton_iff] at hne
    exact hb (by simp [hne])

@[simp]
theorem cells_singleton_self (a : ℕ) (v : Val) : (singleton a v).cells a = some v := by
  simp [singleton]

@[simp]
theorem cells_singleton_of_ne {a b : ℕ} (h : b ≠ a) (v : Val) :
    (singleton a v).cells b = none := by
  simp [singleton, h]

/-- Insert or overwrite cell `a` with value `v` in memory `m`. -/
def insert (m : Mem) (a : ℕ) (v : Val) : Mem where
  cells := fun b => if b = a then some v else m.cells b
  finite := by
    refine (m.finite.insert a).subset ?_
    intro b hb
    simp only [Set.mem_ofPred_eq] at hb
    by_cases hba : b = a
    · exact Set.mem_insert_iff.mpr (Or.inl hba)
    · simp only [hba, ↓reduceIte] at hb
      exact Set.mem_insert_of_mem a hb

@[simp]
theorem cells_insert_self (m : Mem) (a : ℕ) (v : Val) :
    (m.insert a v).cells a = some v := by
  simp [insert]

@[simp]
theorem cells_insert_of_ne (m : Mem) {a b : ℕ} (h : b ≠ a) (v : Val) :
    (m.insert a v).cells b = m.cells b := by
  simp [insert, h]

/-- Deallocate address `a` from memory `m`. -/
def free (m : Mem) (a : ℕ) : Mem where
  cells := fun b => if b = a then none else m.cells b
  finite := by
    refine m.finite.subset ?_
    intro b hb
    simp only [Set.mem_ofPred_eq] at hb ⊢
    by_cases hba : b = a
    · simp [hba] at hb
    · simpa [hba] using hb

@[simp]
theorem cells_free_self (m : Mem) (a : ℕ) : (m.free a).cells a = none := by
  simp [free]

@[simp]
theorem cells_free_of_ne (m : Mem) {a b : ℕ} (h : b ≠ a) :
    (m.free a).cells b = m.cells b := by
  simp [free, h]

/-- Disjointness of two heap memories (no address is allocated in both). -/
def Disjoint (m1 m2 : Mem) : Prop :=
  ∀ a, m1.cells a = none ∨ m2.cells a = none

/-- Left-biased union of two heap memories (commutative on disjoint heaps). -/
def union (m1 m2 : Mem) : Mem where
  cells := fun a => match m1.cells a with | some v => some v | none => m2.cells a
  finite := by
    refine (m1.finite.union m2.finite).subset ?_
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha
    cases h1 : m1.cells a with
    | some v => exact Or.inl (by simp [h1])
    | none =>
      simp only [h1] at ha
      exact Or.inr ha

/-- Lookup in a memory union. -/
theorem cells_union (m1 m2 : Mem) (a : ℕ) :
    (union m1 m2).cells a =
      match m1.cells a with | some v => some v | none => m2.cells a := by
  rfl

theorem disjoint_symm {m1 m2 : Mem} (h : Disjoint m1 m2) : Disjoint m2 m1 :=
  fun a => (h a).symm

/-- If two heaps are disjoint and `m1` holds a value at `a`, then `a` is unallocated in `m2`. -/
theorem Disjoint.cells_eq_none_of_some {m1 m2 : Mem} (hd : Disjoint m1 m2) {a : ℕ} {v : Val}
    (h : m1.cells a = some v) : m2.cells a = none := by
  rcases hd a with h1 | h2
  · rw [h] at h1; cases h1
  · exact h2

theorem disjoint_empty_left (m : Mem) : Disjoint empty m :=
  fun _ => Or.inl rfl

theorem disjoint_empty_right (m : Mem) : Disjoint m empty :=
  fun _ => Or.inr rfl

@[simp]
theorem union_empty_left (m : Mem) : union empty m = m := by
  ext a
  simp [union]

@[simp]
theorem union_empty_right (m : Mem) : union m empty = m := by
  ext a
  simp only [union]
  cases m.cells a <;> rfl

theorem union_comm {m1 m2 : Mem} (h : Disjoint m1 m2) : union m1 m2 = union m2 m1 := by
  ext a
  simp only [union]
  rcases h a with h1 | h2
  · cases m2.cells a <;> simp [h1]
  · cases m1.cells a <;> simp [h2]

theorem union_assoc (m1 m2 m3 : Mem) : union (union m1 m2) m3 = union m1 (union m2 m3) := by
  ext a
  simp only [union]
  cases m1.cells a <;> rfl

theorem disjoint_union_left {m1 m2 m3 : Mem} :
    Disjoint (union m1 m2) m3 ↔ Disjoint m1 m3 ∧ Disjoint m2 m3 := by
  constructor
  · intro h
    refine ⟨fun a => ?_, fun a => ?_⟩
    · rcases h a with h12 | h3
      · simp only [union] at h12
        cases h1 : m1.cells a with
        | none => exact Or.inl rfl
        | some v => simp [h1] at h12
      · exact Or.inr h3
    · rcases h a with h12 | h3
      · simp only [union] at h12
        cases h1 : m1.cells a with
        | none => exact Or.inl (by simpa [h1] using h12)
        | some v => simp [h1] at h12
      · exact Or.inr h3
  · rintro ⟨h13, h23⟩ a
    rcases h13 a with h1 | h3
    · rcases h23 a with h2 | h3'
      · exact Or.inl (by simp [union, h1, h2])
      · exact Or.inr h3'
    · exact Or.inr h3

theorem disjoint_union_right {m1 m2 m3 : Mem} :
    Disjoint m1 (union m2 m3) ↔ Disjoint m1 m2 ∧ Disjoint m1 m3 := by
  constructor
  · intro h
    have h' := disjoint_union_left.mp (disjoint_symm h)
    exact ⟨disjoint_symm h'.1, disjoint_symm h'.2⟩
  · rintro ⟨h12, h13⟩
    exact disjoint_symm (disjoint_union_left.mpr ⟨disjoint_symm h12, disjoint_symm h13⟩)

theorem disjoint_singleton_left {a : ℕ} {v : Val} {m : Mem} :
    Disjoint (singleton a v) m ↔ m.cells a = none := by
  constructor
  · intro h
    rcases h a with hs | hm
    · simp at hs
    · exact hm
  · intro hm b
    by_cases hba : b = a
    · subst hba; exact Or.inr hm
    · exact Or.inl (cells_singleton_of_ne hba v)

theorem union_singleton_eq_insert {a : ℕ} {v : Val} {m : Mem} :
    union (singleton a v) m = m.insert a v := by
  ext b
  by_cases hba : b = a
  · subst hba; simp [union]
  · simp [union, hba]

theorem cells_union_of_left {m1 m2 : Mem} {a : ℕ} {v : Val} (h : m1.cells a = some v) :
    (union m1 m2).cells a = some v := by
  simp [union, h]

theorem cells_union_of_right {m1 m2 : Mem} (hd : Disjoint m1 m2) {a : ℕ} {v : Val}
    (h : m2.cells a = some v) : (union m1 m2).cells a = some v := by
  rw [union_comm hd]
  exact cells_union_of_left h

theorem insert_union_left {m1 m2 : Mem} {a : ℕ} {v : Val} (h2 : m2.cells a = none) :
    (union m1 m2).insert a v = union (m1.insert a v) m2 := by
  ext b
  by_cases hba : b = a
  · subst hba; simp [union]
  · simp [union, hba]

theorem disjoint_insert_left {m1 m2 : Mem} {a : ℕ} {v : Val}
    (hd : Disjoint m1 m2) (h2 : m2.cells a = none) : Disjoint (m1.insert a v) m2 := by
  intro b
  by_cases hba : b = a
  · subst hba; exact Or.inr h2
  · simpa [hba] using hd b

theorem free_union_singleton {a : ℕ} {v : Val} {m : Mem} (hm : m.cells a = none) :
    (union (singleton a v) m).free a = m := by
  ext b
  by_cases hba : b = a
  · subst hba; simp [hm]
  · simp [union, hba]

theorem free_insert_of_none {m : Mem} {a : ℕ} {v : Val} (hm : m.cells a = none) :
    (m.insert a v).free a = m := by
  rw [← union_singleton_eq_insert]
  exact free_union_singleton hm

/-- Because every heap has a finite allocated domain, a fresh unallocated address always exists. -/
theorem exists_fresh (m : Mem) : ∃ a : ℕ, m.cells a = none := by
  have hinf : (Set.univ : Set ℕ).Infinite := Set.infinite_univ
  have hdiff : ((Set.univ : Set ℕ) \ { a : ℕ | m.cells a ≠ none }).Infinite :=
    hinf.sdiff m.finite
  obtain ⟨a, _, ha⟩ := hdiff.nonempty
  simp only [Set.mem_ofPred_eq, not_not] at ha
  exact ⟨a, ha⟩

end Mem

/-! ### Core C Expression Evaluation and `ρ`-Extended Small-Step Semantics (`rcstep`) -/

/-- Local variable stack `ρ` mapping de Bruijn indices to allocated heap addresses
(Krebbers Def 6.1.10; `main.tex:767`). -/
abbrev Stack : Type := List ℕ

/-- Evaluate a Core C expression as a signed integer rvalue in `(K, ρ, m)`.
Returns `none` on undefined behavior (out-of-bounds integer, unallocated or uninitialized
local variable read, division by zero, or unsupported expression). -/
def evalRVal (K : Arch) (ρ : Stack) (m : Mem) : CExpr → Option ℤ
  | .eVal (.vInt z) => if K.inRange z then some z else none
  | .eLoad (.eVar n) =>
    match ρ[n]? with
    | some a =>
      match m.cells a with
      | some (.vInt z) => if K.inRange z then some z else none
      | _ => none
    | none => none
  | .eUnOp op e =>
    match evalRVal K ρ m e with
    | some z => evalCUnOp K op z
    | none => none
  | .eBinOp op e1 e2 =>
    match evalRVal K ρ m e1, evalRVal K ρ m e2 with
    | some z1, some z2 => evalCBinOp K op z1 z2
    | _, _ => none
  | _ => none

/-- Every successful rvalue evaluation yields an in-range integer. -/
theorem evalRVal_inRange {K : Arch} {ρ : Stack} {m : Mem} {e : CExpr} {z : ℤ}
    (h : evalRVal K ρ m e = some z) : K.inRange z := by
  induction e generalizing z with
  | eVal v =>
    cases v with
    | vInt w =>
      simp only [evalRVal] at h
      by_cases hr : K.inRange w
      · simp only [hr, ↓reduceIte, Option.some.injEq] at h; subst h; exact hr
      · simp [hr] at h
    | vPtr _ => simp [evalRVal] at h
    | vIndet => simp [evalRVal] at h
  | eLoad e' _ =>
    cases e' with
    | eVar n =>
      simp only [evalRVal] at h
      cases hρ : ρ[n]? with
      | none => simp [hρ] at h
      | some a =>
        simp only [hρ] at h
        cases hm : m.cells a with
        | none => simp [hm] at h
        | some v =>
          cases v with
          | vInt w =>
            simp only [hm] at h
            by_cases hr : K.inRange w
            · simp only [hr, ↓reduceIte, Option.some.injEq] at h; subst h; exact hr
            · simp [hr] at h
          | vPtr _ => simp [hm] at h
          | vIndet => simp [hm] at h
    | _ => simp [evalRVal] at h
  | eUnOp op e' _ =>
    simp only [evalRVal] at h
    cases he : evalRVal K ρ m e' with
    | none => simp [he] at h
    | some w =>
      simp only [he] at h
      exact evalCUnOp_inRange h
  | eBinOp op e1 e2 _ _ =>
    simp only [evalRVal] at h
    cases h1 : evalRVal K ρ m e1 with
    | none => simp [h1] at h
    | some w1 =>
      cases h2 : evalRVal K ρ m e2 with
      | none => simp [h1, h2] at h
      | some w2 =>
        simp only [h1, h2] at h
        exact evalCBinOp_inRange h
  | _ => simp [evalRVal] at h

/-- Framing property of rvalue evaluation: extending memory with a disjoint frame preserves
successful evaluation. -/
theorem evalRVal_union_left {K : Arch} {ρ : Stack} {m1 m2 : Mem} {e : CExpr} {z : ℤ}
    (h : evalRVal K ρ m1 e = some z) : evalRVal K ρ (Mem.union m1 m2) e = some z := by
  induction e generalizing z with
  | eVal v =>
    cases v with
    | vInt w => exact h
    | vPtr _ => simp [evalRVal] at h
    | vIndet => simp [evalRVal] at h
  | eLoad e' _ =>
    cases e' with
    | eVar n =>
      simp only [evalRVal] at h ⊢
      cases hρ : ρ[n]? with
      | none => simp [hρ] at h
      | some a =>
        simp only [hρ] at h ⊢
        cases hm : m1.cells a with
        | none => simp [hm] at h
        | some v =>
          rw [Mem.cells_union_of_left hm]
          simpa [hm] using h
    | _ => simp [evalRVal] at h
  | eUnOp op e' ih =>
    simp only [evalRVal] at h ⊢
    cases he : evalRVal K ρ m1 e' with
    | none => simp [he] at h
    | some w =>
      rw [ih he]
      simpa [he] using h
  | eBinOp op e1 e2 ih1 ih2 =>
    simp only [evalRVal] at h ⊢
    cases h1 : evalRVal K ρ m1 e1 with
    | none => simp [h1] at h
    | some w1 =>
      cases h2 : evalRVal K ρ m1 e2 with
      | none => simp [h1, h2] at h
      | some w2 =>
        rw [ih1 h1, ih2 h2]
        simpa [h1, h2] using h
  | _ => simp [evalRVal] at h

/-- Evaluate a statement-expression `SDo e` in `(K, ρ, m)`:
handles local variable assignment `eAssign (eVar n) rhs` (allowing initialization of
`Val.vIndet` cells) as well as pure rvalue expressions. -/
def evalDo (K : Arch) (ρ : Stack) (m : Mem) : CExpr → Option Mem
  | .eAssign (.eVar n) rhs =>
    match ρ[n]?, evalRVal K ρ m rhs with
    | some a, some z =>
      match m.cells a with
      | some _ => some (m.insert a (.vInt z))
      | none => none
    | _, _ => none
  | e =>
    match evalRVal K ρ m e with
    | some _ => some m
    | none => none

@[simp] theorem evalRVal_eVal_vInt (K : Arch) (ρ : Stack) (m : Mem) (z : ℤ) :
    evalRVal K ρ m (.eVal (.vInt z)) = if K.inRange z then some z else none := by rfl

@[simp] theorem evalRVal_eLoad_eVar (K : Arch) (ρ : Stack) (m : Mem) (n : ℕ) :
    evalRVal K ρ m (.eLoad (.eVar n)) =
      match ρ[n]? with
      | some a =>
        match m.cells a with
        | some (.vInt z) => if K.inRange z then some z else none
        | _ => none
      | none => none := by rfl

@[simp] theorem evalRVal_eUnOp (K : Arch) (ρ : Stack) (m : Mem) (op : CUnOp) (e : CExpr) :
    evalRVal K ρ m (.eUnOp op e) =
      match evalRVal K ρ m e with
      | some z => evalCUnOp K op z
      | none => none := by rfl

@[simp] theorem evalRVal_eBinOp (K : Arch) (ρ : Stack) (m : Mem) (op : CBinOp) (e1 e2 : CExpr) :
    evalRVal K ρ m (.eBinOp op e1 e2) =
      match evalRVal K ρ m e1, evalRVal K ρ m e2 with
      | some z1, some z2 => evalCBinOp K op z1 z2
      | _, _ => none := by rfl

@[simp] theorem evalDo_eAssign_eVar (K : Arch) (ρ : Stack) (m : Mem) (n : ℕ) (rhs : CExpr) :
    evalDo K ρ m (.eAssign (.eVar n) rhs) =
      match ρ[n]?, evalRVal K ρ m rhs with
      | some a, some z =>
        match m.cells a with
        | some _ => some (m.insert a (.vInt z))
        | none => none
      | _, _ => none := by rfl

/-- Evaluating an assignment on a disjointly extended heap preserves the frame memory. -/
theorem evalDo_assign_union {K : Arch} {ρ : Stack} {m1 m2 : Mem} {n a : ℕ} {rhs : CExpr}
    {v : Val} {z : ℤ} (hd : Mem.Disjoint m1 m2) (hρ : ρ[n]? = some a)
    (hc : m1.cells a = some v) (hr : evalRVal K ρ m1 rhs = some z) :
    evalDo K ρ (Mem.union m1 m2) (.eAssign (.eVar n) rhs) =
      some (Mem.union (m1.insert a (.vInt z)) m2) := by
  have hm2 : m2.cells a = none := by
    rcases hd a with h1 | h2
    · rw [hc] at h1; cases h1
    · exact h2
  rw [evalDo_eAssign_eVar, hρ, evalRVal_union_left hr]
  dsimp only
  rw [Mem.cells_union_of_left hc]
  simp only [Mem.insert_union_left hm2]

/-- Single context frame in a Core C statement execution context. -/
inductive StmtCtxFrame : Type where
  | kComp : CStmt → StmtCtxFrame
  | kLoop : CStmt → StmtCtxFrame
  | kCatch : StmtCtxFrame
  | kLabel : String → StmtCtxFrame
  | kLocal : ℕ → CType → StmtCtxFrame
  deriving DecidableEq, Repr

/-- Local statement execution context (innermost frame at the head). -/
abbrev StmtCtx : Type := List StmtCtxFrame

/-- Effective de Bruijn stack inside execution context `k` extending outer stack `ρ`. -/
def effStack : StmtCtx → Stack → Stack
  | [], ρ => ρ
  | .kLocal a _ :: k, ρ => a :: effStack k ρ
  | _ :: k, ρ => effStack k ρ

@[simp] theorem effStack_nil (ρ : Stack) : effStack [] ρ = ρ := by rfl

@[simp] theorem effStack_kLocal (a : ℕ) (τ : CType) (k : StmtCtx) (ρ : Stack) :
    effStack (.kLocal a τ :: k) ρ = a :: effStack k ρ := by rfl

@[simp] theorem effStack_kComp (s : CStmt) (k : StmtCtx) (ρ : Stack) :
    effStack (.kComp s :: k) ρ = effStack k ρ := by rfl

@[simp] theorem effStack_kLoop (s : CStmt) (k : StmtCtx) (ρ : Stack) :
    effStack (.kLoop s :: k) ρ = effStack k ρ := by rfl

@[simp] theorem effStack_kCatch (k : StmtCtx) (ρ : Stack) :
    effStack (.kCatch :: k) ρ = effStack k ρ := by rfl

@[simp] theorem effStack_kLabel (l : String) (k : StmtCtx) (ρ : Stack) :
    effStack (.kLabel l :: k) ρ = effStack k ρ := by rfl

/-- Focus / direction of a CH2O Core C small-step machine state (Krebbers Ch. 6). -/
inductive Focus : Type where
  | down : CStmt → Focus
  | up : Focus
  | ret : Val → Focus
  | throw : ℕ → Focus
  | goto : String → Focus
  | switch : Option ℤ → Focus
  deriving DecidableEq, Repr

/-- Execution state of CH2O Core C small-step semantics: statement context, focus, and heap. -/
@[ext]
structure CState : Type where
  /-- Local execution context surrounding the focus. -/
  ctx : StmtCtx
  /-- Current control focus / direction. -/
  focus : Focus
  /-- Heap memory. -/
  mem : Mem

/-- Initial state entering statement `s` with memory `m`. -/
def CState.init (s : CStmt) (m : Mem) : CState := ⟨[], .down s, m⟩

@[simp] theorem CState.init_eq (s : CStmt) (m : Mem) :
    CState.init s m = ⟨[], .down s, m⟩ := by rfl

/-- Terminal return state with integer value `z` and memory `m`. -/
def CState.retVal (z : ℤ) (m : Mem) : CState := ⟨[], .ret (.vInt z), m⟩

@[simp] theorem CState.retVal_eq (z : ℤ) (m : Mem) :
    CState.retVal z m = ⟨[], .ret (.vInt z), m⟩ := by rfl

/-- CH2O `ρ`-extended small-step operational semantics `Γ \ δ \ ρ ⊢_s S1 ⇒ S2`
(Krebbers Def 8.6.3; `main.tex:763-769`).
All local variables declared via `sLocal` are heap-allocated at fresh addresses with
initial indeterminate value `Val.vIndet` and deallocated on scope exit. -/
inductive RCStep (K : Arch) (Γ : TypeEnv) (δ : FunEnv) (ρ : Stack) :
    CState → CState → Prop where
  | skip {k : StmtCtx} {m : Mem} :
      RCStep K Γ δ ρ ⟨k, .down .sSkip, m⟩ ⟨k, .up, m⟩
  | doStep {k : StmtCtx} {e : CExpr} {m m' : Mem} :
      evalDo K (effStack k ρ) m e = some m' →
      RCStep K Γ δ ρ ⟨k, .down (.sDo e), m⟩ ⟨k, .up, m'⟩
  | gotoDown {k : StmtCtx} {l : String} {m : Mem} :
      RCStep K Γ δ ρ ⟨k, .down (.sGoto l), m⟩ ⟨k, .goto l, m⟩
  | throwDown {k : StmtCtx} {d : ℕ} {m : Mem} :
      RCStep K Γ δ ρ ⟨k, .down (.sThrow d), m⟩ ⟨k, .throw d, m⟩
  | retDown {k : StmtCtx} {e : CExpr} {z : ℤ} {m : Mem} :
      evalRVal K (effStack k ρ) m e = some z →
      RCStep K Γ δ ρ ⟨k, .down (.sReturn (some e)), m⟩ ⟨k, .ret (.vInt z), m⟩
  | compDown {k : StmtCtx} {s1 s2 : CStmt} {m : Mem} :
      RCStep K Γ δ ρ ⟨k, .down (.sComp s1 s2), m⟩ ⟨.kComp s2 :: k, .down s1, m⟩
  | compUp {k : StmtCtx} {s2 : CStmt} {m : Mem} :
      RCStep K Γ δ ρ ⟨.kComp s2 :: k, .up, m⟩ ⟨k, .down s2, m⟩
  | compRet {k : StmtCtx} {s2 : CStmt} {v : Val} {m : Mem} :
      RCStep K Γ δ ρ ⟨.kComp s2 :: k, .ret v, m⟩ ⟨k, .ret v, m⟩
  | compThrow {k : StmtCtx} {s2 : CStmt} {d : ℕ} {m : Mem} :
      RCStep K Γ δ ρ ⟨.kComp s2 :: k, .throw d, m⟩ ⟨k, .throw d, m⟩
  | compGoto {k : StmtCtx} {s2 : CStmt} {l : String} {m : Mem} :
      RCStep K Γ δ ρ ⟨.kComp s2 :: k, .goto l, m⟩ ⟨k, .goto l, m⟩
  | compSwitch {k : StmtCtx} {s2 : CStmt} {c : Option ℤ} {m : Mem} :
      RCStep K Γ δ ρ ⟨.kComp s2 :: k, .switch c, m⟩ ⟨k, .switch c, m⟩
  | loopDown {k : StmtCtx} {s : CStmt} {m : Mem} :
      RCStep K Γ δ ρ ⟨k, .down (.sLoop s), m⟩ ⟨.kLoop s :: k, .down s, m⟩
  | loopUp {k : StmtCtx} {s : CStmt} {m : Mem} :
      RCStep K Γ δ ρ ⟨.kLoop s :: k, .up, m⟩ ⟨k, .down (.sLoop s), m⟩
  | loopRet {k : StmtCtx} {s : CStmt} {v : Val} {m : Mem} :
      RCStep K Γ δ ρ ⟨.kLoop s :: k, .ret v, m⟩ ⟨k, .ret v, m⟩
  | loopThrow {k : StmtCtx} {s : CStmt} {d : ℕ} {m : Mem} :
      RCStep K Γ δ ρ ⟨.kLoop s :: k, .throw d, m⟩ ⟨k, .throw d, m⟩
  | loopGoto {k : StmtCtx} {s : CStmt} {l : String} {m : Mem} :
      RCStep K Γ δ ρ ⟨.kLoop s :: k, .goto l, m⟩ ⟨k, .goto l, m⟩
  | loopSwitch {k : StmtCtx} {s : CStmt} {c : Option ℤ} {m : Mem} :
      RCStep K Γ δ ρ ⟨.kLoop s :: k, .switch c, m⟩ ⟨k, .switch c, m⟩
  | ifTrue {k : StmtCtx} {e : CExpr} {s1 s2 : CStmt} {z : ℤ} {m : Mem} :
      evalRVal K (effStack k ρ) m e = some z → z ≠ 0 →
      RCStep K Γ δ ρ ⟨k, .down (.sIf e s1 s2), m⟩ ⟨k, .down s1, m⟩
  | ifFalse {k : StmtCtx} {e : CExpr} {s1 s2 : CStmt} {m : Mem} :
      evalRVal K (effStack k ρ) m e = some 0 →
      RCStep K Γ δ ρ ⟨k, .down (.sIf e s1 s2), m⟩ ⟨k, .down s2, m⟩
  | catchDown {k : StmtCtx} {s : CStmt} {m : Mem} :
      RCStep K Γ δ ρ ⟨k, .down (.sCatch s), m⟩ ⟨.kCatch :: k, .down s, m⟩
  | catchUp {k : StmtCtx} {m : Mem} :
      RCStep K Γ δ ρ ⟨.kCatch :: k, .up, m⟩ ⟨k, .up, m⟩
  | catchThrowZero {k : StmtCtx} {m : Mem} :
      RCStep K Γ δ ρ ⟨.kCatch :: k, .throw 0, m⟩ ⟨k, .up, m⟩
  | catchThrowSucc {k : StmtCtx} {d : ℕ} {m : Mem} :
      RCStep K Γ δ ρ ⟨.kCatch :: k, .throw (d + 1), m⟩ ⟨k, .throw d, m⟩
  | catchRet {k : StmtCtx} {v : Val} {m : Mem} :
      RCStep K Γ δ ρ ⟨.kCatch :: k, .ret v, m⟩ ⟨k, .ret v, m⟩
  | catchGoto {k : StmtCtx} {l : String} {m : Mem} :
      RCStep K Γ δ ρ ⟨.kCatch :: k, .goto l, m⟩ ⟨k, .goto l, m⟩
  | catchSwitch {k : StmtCtx} {c : Option ℤ} {m : Mem} :
      RCStep K Γ δ ρ ⟨.kCatch :: k, .switch c, m⟩ ⟨k, .switch c, m⟩
  | labelDown {k : StmtCtx} {l : String} {s : CStmt} {m : Mem} :
      RCStep K Γ δ ρ ⟨k, .down (.sLabel l s), m⟩ ⟨.kLabel l :: k, .down s, m⟩
  | labelUp {k : StmtCtx} {l : String} {m : Mem} :
      RCStep K Γ δ ρ ⟨.kLabel l :: k, .up, m⟩ ⟨k, .up, m⟩
  | labelRet {k : StmtCtx} {l : String} {v : Val} {m : Mem} :
      RCStep K Γ δ ρ ⟨.kLabel l :: k, .ret v, m⟩ ⟨k, .ret v, m⟩
  | labelThrow {k : StmtCtx} {l : String} {d : ℕ} {m : Mem} :
      RCStep K Γ δ ρ ⟨.kLabel l :: k, .throw d, m⟩ ⟨k, .throw d, m⟩
  | labelGoto {k : StmtCtx} {l l' : String} {m : Mem} :
      RCStep K Γ δ ρ ⟨.kLabel l :: k, .goto l', m⟩ ⟨k, .goto l', m⟩
  | labelSwitch {k : StmtCtx} {l : String} {c : Option ℤ} {m : Mem} :
      RCStep K Γ δ ρ ⟨.kLabel l :: k, .switch c, m⟩ ⟨k, .switch c, m⟩
  | localDown {k : StmtCtx} {τ : CType} {s : CStmt} {m : Mem} {a : ℕ} :
      m.cells a = none →
      RCStep K Γ δ ρ ⟨k, .down (.sLocal τ s), m⟩ ⟨.kLocal a τ :: k, .down s, m.insert a .vIndet⟩
  | localUp {k : StmtCtx} {a : ℕ} {τ : CType} {m : Mem} :
      m.cells a ≠ none →
      RCStep K Γ δ ρ ⟨.kLocal a τ :: k, .up, m⟩ ⟨k, .up, m.free a⟩
  | localRet {k : StmtCtx} {a : ℕ} {τ : CType} {v : Val} {m : Mem} :
      m.cells a ≠ none →
      RCStep K Γ δ ρ ⟨.kLocal a τ :: k, .ret v, m⟩ ⟨k, .ret v, m.free a⟩
  | localThrow {k : StmtCtx} {a : ℕ} {τ : CType} {d : ℕ} {m : Mem} :
      m.cells a ≠ none →
      RCStep K Γ δ ρ ⟨.kLocal a τ :: k, .throw d, m⟩ ⟨k, .throw d, m.free a⟩
  | localGoto {k : StmtCtx} {a : ℕ} {τ : CType} {l : String} {m : Mem} :
      m.cells a ≠ none →
      RCStep K Γ δ ρ ⟨.kLocal a τ :: k, .goto l, m⟩ ⟨k, .goto l, m.free a⟩
  | localSwitch {k : StmtCtx} {a : ℕ} {τ : CType} {c : Option ℤ} {m : Mem} :
      m.cells a ≠ none →
      RCStep K Γ δ ρ ⟨.kLocal a τ :: k, .switch c, m⟩ ⟨k, .switch c, m.free a⟩

/-- Reflexive-transitive closure `Γ \ δ \ ρ ⊢_s S1 ⇒* S2` of `RCStep` (`main.tex:769`). -/
abbrev RCStepStar (K : Arch) (Γ : TypeEnv) (δ : FunEnv) (ρ : Stack) : CState → CState → Prop :=
  Relation.ReflTransGen (RCStep K Γ δ ρ)

/-- `RCStep` packaged as an unlabelled `Cslib.LTS` transition system. -/
def rcStepLTS (K : Arch) (Γ : TypeEnv) (δ : FunEnv) (ρ : Stack) : Cslib.LTS CState Unit where
  Tr S _ S' := RCStep K Γ δ ρ S S'

/-- Multi-step reachability in `rcStepLTS` coincides with `RCStepStar`. -/
theorem rcStepLTS_canReach_iff (K : Arch) (Γ : TypeEnv) (δ : FunEnv) (ρ : Stack)
    (S1 S2 : CState) : (rcStepLTS K Γ δ ρ).CanReach S1 S2 ↔ RCStepStar K Γ δ ρ S1 S2 := by
  constructor
  · rintro ⟨μs, hmtr⟩
    induction hmtr with
    | refl => exact Relation.ReflTransGen.refl
    | stepL htr _ ih => exact Relation.ReflTransGen.head htr ih
  · intro hstar
    induction hstar with
    | refl => exact ⟨[], .refl⟩
    | tail _ hstep ih =>
      rcases ih with ⟨μs, hmtr⟩
      exact ⟨μs ++ [()], Cslib.LTS.MTr.stepR (lts := rcStepLTS K Γ δ ρ) hmtr hstep⟩

/-- A terminal return state `CState.retVal z m` cannot take any `RCStep` transition. -/
theorem not_rcStep_retVal (K : Arch) (Γ : TypeEnv) (δ : FunEnv) (ρ : Stack)
    (z : ℤ) (m : Mem) (S' : CState) : ¬ RCStep K Γ δ ρ (CState.retVal z m) S' := by
  intro h
  cases h

/-! ### CH2O Small-Step Correctness Predicates -/

/-- Well-typed heap stack initialization: `ρ` has `n` pairwise distinct allocated addresses in
`m`, each holding an in-range integer. -/
def HeapStackInit (K : Arch) (n : ℕ) (ρ : Stack) (m : Mem) : Prop :=
  ρ.length = n ∧ ρ.Nodup ∧
  ∀ a ∈ ρ, ∃ z, m.cells a = some (.vInt z) ∧ K.inRange z

/-- Unpack the components of `HeapStackInit`. -/
theorem HeapStackInit.unpack {K : Arch} {n : ℕ} {ρ : Stack} {m : Mem}
    (h : HeapStackInit K n ρ m) :
    ρ.length = n ∧ ρ.Nodup ∧ ∀ a ∈ ρ, ∃ z, m.cells a = some (.vInt z) ∧ K.inRange z :=
  h

/-- Construct `HeapStackInit` from its three components. -/
theorem HeapStackInit.of_parts {K : Arch} {n : ℕ} {ρ : Stack} {m : Mem}
    (hlen : ρ.length = n) (hnd : ρ.Nodup)
    (hall : ∀ a ∈ ρ, ∃ z, m.cells a = some (.vInt z) ∧ K.inRange z) :
    HeapStackInit K n ρ m :=
  ⟨hlen, hnd, hall⟩

/-- Correctness of a Core C function body `s` with `n` `int` parameters in CH2O small-step
semantics (`def:ch2o_rs.exec_func_correct`, `main.tex:771-785`).
Given valid `Γ` (`✓ Γ`), valid `δ` (`Γ ⊢ δ`), well-typedness of `s` returning `int`,
an initialized stack `ρ` of `n` `int` parameters in memory `m₀`, and any reachable state `S`
from `CState.init s m₀`, either `S` can take another `RCStep` (progress) or `S` is a return
state with an in-range integer value `z` and memory `m`. -/
def ch2oRsExecFuncCorrect (K : Arch) (n : ℕ) (s : CStmt) : Prop :=
  ∀ (Γ : TypeEnv) (δ : FunEnv) (ρ : Stack) (m₀ : Mem),
    Γ.Valid → δ.Valid K Γ → CStmtTyped K n s → HeapStackInit K n ρ m₀ →
    ∀ S, RCStepStar K Γ δ ρ (CState.init s m₀) S →
      (∃ S', RCStep K Γ δ ρ S S') ∨ (∃ z m, K.inRange z ∧ S = CState.retVal z m)

/-- Construct `ch2oRsExecFuncCorrect` from its defining safety property. -/
theorem ch2oRsExecFuncCorrect.of_forall {K : Arch} {n : ℕ} {s : CStmt}
    (h : ∀ (Γ : TypeEnv) (δ : FunEnv) (ρ : Stack) (m₀ : Mem),
      Γ.Valid → δ.Valid K Γ → CStmtTyped K n s → HeapStackInit K n ρ m₀ →
      ∀ S, RCStepStar K Γ δ ρ (CState.init s m₀) S →
        (∃ S', RCStep K Γ δ ρ S S') ∨ (∃ z m, K.inRange z ∧ S = CState.retVal z m)) :
    ch2oRsExecFuncCorrect K n s :=
  h

/-- Correctness of a Core C program (`main` taking no parameters) in CH2O small-step semantics
(`def:ch2o_rs.exec_prog_correct`, `main.tex:786-795`). -/
def ch2oRsExecProgCorrect (K : Arch) (s : CStmt) : Prop :=
  ch2oRsExecFuncCorrect K 0 s

/-- Equivalence between `ch2oRsExecProgCorrect` and 0-parameter `ch2oRsExecFuncCorrect`. -/
theorem ch2oRsExecProgCorrect_eq_func (K : Arch) (s : CStmt) :
    ch2oRsExecProgCorrect K s ↔ ch2oRsExecFuncCorrect K 0 s := by
  rfl

/-- Characterization of `ch2oRsExecProgCorrect`: entering `s` with empty stack `[]` and any
initial memory `m₀` never gets stuck before returning an `int`. -/
theorem ch2oRsExecProgCorrect_iff (K : Arch) (s : CStmt) :
    ch2oRsExecProgCorrect K s ↔
      ∀ (Γ : TypeEnv) (δ : FunEnv) (m₀ : Mem),
        Γ.Valid → δ.Valid K Γ → CStmtTyped K 0 s →
        ∀ S, RCStepStar K Γ δ [] (CState.init s m₀) S →
          (∃ S', RCStep K Γ δ [] S S') ∨ (∃ z m, K.inRange z ∧ S = CState.retVal z m) := by
  constructor
  · intro h Γ δ m₀ hΓ hδ ht S hstar
    exact h Γ δ [] m₀ hΓ hδ ht ⟨rfl, List.nodup_nil, fun _ ha => by simp at ha⟩ S hstar
  · intro h Γ δ ρ m₀ hΓ hδ ht hinit S hstar
    have hρ : ρ = [] := List.eq_nil_of_length_eq_zero hinit.1
    subst hρ
    exact h Γ δ m₀ hΓ hδ ht S hstar

end Papers.arxiv_2308_15567
