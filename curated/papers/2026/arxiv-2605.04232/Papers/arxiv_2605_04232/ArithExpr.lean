module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Tao, Hongfei Fu, Jiawei Chen,
   Jean-Baptiste Jeannin, "Probabilistic Floating-Point Round-Off Analysis via Concentration
   Inequalities", arXiv:2605.04232 (v1), https://arxiv.org/abs/2605.04232. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic Expressions, Floating-Point Model, and Symbolic Sensitivity

This module formalizes the arithmetic expression syntax, IEEE-style floating-point rounding
model, symbolic first-order error sensitivities, polynomial conversion, and brute-force
interval-magnitude bound of Yichen Tao, Hongfei Fu, Jiawei Chen, and Jean-Baptiste Jeannin,
"Probabilistic Floating-Point Round-Off Analysis via Concentration Inequalities"
(`arXiv:2605.04232v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_04232.ArithExpr`: expression AST over `m` real variables (`var`, `const`,
  `add`, `sub`, `mul`, `div`), with `eval`, `opCount`, `IsDivFree`, `IsConstDivFree`,
  `measurable_eval`, `IsConstDivFree.continuous_eval`, and `IsDivFree.continuous_eval`.
* `Papers.arxiv_2605_04232.ArithExpr.toMvPoly`,
  `Papers.arxiv_2605_04232.ArithExpr.eval_toMvPoly_of_isConstDivFree`, and
  `Papers.arxiv_2605_04232.ArithExpr.eval_toMvPoly`: conversion to `MvPolynomial (Fin m) ℝ`.
* `Papers.arxiv_2605_04232.leftSlice`, `rightSlice`, `lastErr`, `opSplit`,
  `ArithExpr.flModel`, `ArithExpr.flModel_zero`, `ArithExpr.absRoundoffErr`, and bridges to
  `FloatingPoint.IsFloatRound`.
* `Papers.arxiv_2605_04232.ArithExpr.partialE`, `partialD`, `partialEExpr`, `partialEPoly`,
  `firstOrderTerm`, and `taylorRem₂`: symbolic sensitivities and second-order remainder.
* `Papers.arxiv_2605_04232.ArithExpr.bfBound`, `bfBound_nonneg`, and `abs_eval_le_bfBound`:
  structural interval-magnitude bound for constant-denominator expressions.

## Source correspondence (`arXiv:2605.04232v1`)

* Section 2.1: `ArithExpr`, `ArithExpr.eval`,
  `ArithExpr.opCount`, `ArithExpr.flModel`, `ArithExpr.flModel_zero`,
  `ArithExpr.absRoundoffErr`, and `FloatingPoint.IsFloatRound` bridges.
* Section 2.2: `ArithExpr.partialE`, `ArithExpr.partialD`,
  `ArithExpr.partialEExpr`, `ArithExpr.partialEPoly`, `ArithExpr.firstOrderTerm`, and
  `ArithExpr.taylorRem₂`.
* Appendix D: `ArithExpr.bfBound`, `ArithExpr.bfBound_nonneg`, and
  `ArithExpr.abs_eval_le_bfBound`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_04232

/-! ### 1. Arithmetic Expressions, Evaluation, and Syntactic Predicates -/

/-- Arithmetic expressions in `m` real variables supporting variables, real constants, addition,
subtraction, multiplication, and division. -/
inductive ArithExpr (m : ℕ) : Type
  | var (j : Fin m) : ArithExpr m
  | const (c : ℝ) : ArithExpr m
  | add (l r : ArithExpr m) : ArithExpr m
  | sub (l r : ArithExpr m) : ArithExpr m
  | mul (l r : ArithExpr m) : ArithExpr m
  | div (l r : ArithExpr m) : ArithExpr m

namespace ArithExpr

instance (m : ℕ) : Inhabited (ArithExpr m) :=
  ⟨.const 0⟩

/-- Exact real-valued evaluation of an arithmetic expression at input vector `x : Fin m → ℝ`. -/
def eval {m : ℕ} (e : ArithExpr m) (x : Fin m → ℝ) : ℝ :=
  match e with
  | var j => x j
  | const c => c
  | add l r => l.eval x + r.eval x
  | sub l r => l.eval x - r.eval x
  | mul l r => l.eval x * r.eval x
  | div l r => l.eval x / r.eval x

theorem eval_def {m : ℕ} (e : ArithExpr m) (x : Fin m → ℝ) :
    e.eval x = match e with
      | var j => x j
      | const c => c
      | add l r => l.eval x + r.eval x
      | sub l r => l.eval x - r.eval x
      | mul l r => l.eval x * r.eval x
      | div l r => l.eval x / r.eval x := by
  cases e <;> rfl

@[simp, grind =] theorem eval_var {m : ℕ} (j : Fin m) (x : Fin m → ℝ) :
    (var j).eval x = x j := by rfl
@[simp, grind =] theorem eval_const {m : ℕ} (c : ℝ) (x : Fin m → ℝ) :
    (const c).eval x = c := by rfl
@[simp, grind =] theorem eval_add {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ) :
    (add l r).eval x = l.eval x + r.eval x := by rfl
@[simp, grind =] theorem eval_sub {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ) :
    (sub l r).eval x = l.eval x - r.eval x := by rfl
@[simp, grind =] theorem eval_mul {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ) :
    (mul l r).eval x = l.eval x * r.eval x := by rfl
@[simp, grind =] theorem eval_div {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ) :
    (div l r).eval x = l.eval x / r.eval x := by rfl

/-- Number of binary arithmetic operations (`+`, `-`, `*`, `/`) in `e`. -/
@[expose, reducible]
def opCount {m : ℕ} (e : ArithExpr m) : ℕ :=
  match e with
  | var _ => 0
  | const _ => 0
  | add l r => l.opCount + r.opCount + 1
  | sub l r => l.opCount + r.opCount + 1
  | mul l r => l.opCount + r.opCount + 1
  | div l r => l.opCount + r.opCount + 1

theorem opCount_def {m : ℕ} (e : ArithExpr m) :
    e.opCount = match e with
      | var _ => 0
      | const _ => 0
      | add l r => l.opCount + r.opCount + 1
      | sub l r => l.opCount + r.opCount + 1
      | mul l r => l.opCount + r.opCount + 1
      | div l r => l.opCount + r.opCount + 1 := by
  cases e <;> rfl

theorem opCount_var {m : ℕ} (j : Fin m) : (var j).opCount = 0 := by rfl
theorem opCount_const {m : ℕ} (c : ℝ) : (const (m := m) c).opCount = 0 := by rfl
theorem opCount_add {m : ℕ} (l r : ArithExpr m) :
    (add l r).opCount = l.opCount + r.opCount + 1 := by rfl
theorem opCount_sub {m : ℕ} (l r : ArithExpr m) :
    (sub l r).opCount = l.opCount + r.opCount + 1 := by rfl
theorem opCount_mul {m : ℕ} (l r : ArithExpr m) :
    (mul l r).opCount = l.opCount + r.opCount + 1 := by rfl
theorem opCount_div {m : ℕ} (l r : ArithExpr m) :
    (div l r).opCount = l.opCount + r.opCount + 1 := by rfl

/-- Syntactic predicate holding when `e` contains no `div` nodes. -/
def IsDivFree {m : ℕ} (e : ArithExpr m) : Prop :=
  match e with
  | var _ => True
  | const _ => True
  | add l r => l.IsDivFree ∧ r.IsDivFree
  | sub l r => l.IsDivFree ∧ r.IsDivFree
  | mul l r => l.IsDivFree ∧ r.IsDivFree
  | div _ _ => False

theorem isDivFree_def {m : ℕ} (e : ArithExpr m) :
    e.IsDivFree = match e with
      | var _ => True
      | const _ => True
      | add l r => l.IsDivFree ∧ r.IsDivFree
      | sub l r => l.IsDivFree ∧ r.IsDivFree
      | mul l r => l.IsDivFree ∧ r.IsDivFree
      | div _ _ => False := by
  cases e <;> rfl

@[simp] theorem isDivFree_var {m : ℕ} (j : Fin m) : (var j).IsDivFree := by trivial
@[simp] theorem isDivFree_const {m : ℕ} (c : ℝ) : (const (m := m) c).IsDivFree := by trivial
@[simp, grind =] theorem isDivFree_add {m : ℕ} (l r : ArithExpr m) :
    (add l r).IsDivFree ↔ l.IsDivFree ∧ r.IsDivFree := by rfl
@[simp, grind =] theorem isDivFree_sub {m : ℕ} (l r : ArithExpr m) :
    (sub l r).IsDivFree ↔ l.IsDivFree ∧ r.IsDivFree := by rfl
@[simp, grind =] theorem isDivFree_mul {m : ℕ} (l r : ArithExpr m) :
    (mul l r).IsDivFree ↔ l.IsDivFree ∧ r.IsDivFree := by rfl
@[simp] theorem isDivFree_div {m : ℕ} (l r : ArithExpr m) :
    ¬ (div l r).IsDivFree := by intro h; exact h

/-- Syntactic predicate holding when every division in `e` has a constant (`const c`)
denominator. -/
def IsConstDivFree {m : ℕ} (e : ArithExpr m) : Prop :=
  match e with
  | var _ => True
  | const _ => True
  | add l r => l.IsConstDivFree ∧ r.IsConstDivFree
  | sub l r => l.IsConstDivFree ∧ r.IsConstDivFree
  | mul l r => l.IsConstDivFree ∧ r.IsConstDivFree
  | div l (const _) => l.IsConstDivFree
  | div _ _ => False

theorem isConstDivFree_def {m : ℕ} (e : ArithExpr m) :
    e.IsConstDivFree = match e with
      | var _ => True
      | const _ => True
      | add l r => l.IsConstDivFree ∧ r.IsConstDivFree
      | sub l r => l.IsConstDivFree ∧ r.IsConstDivFree
      | mul l r => l.IsConstDivFree ∧ r.IsConstDivFree
      | div l (const _) => l.IsConstDivFree
      | div _ _ => False := by
  cases e with
  | div _ r => cases r <;> rfl
  | _ => rfl

@[simp] theorem isConstDivFree_var {m : ℕ} (j : Fin m) : (var j).IsConstDivFree := by trivial
@[simp] theorem isConstDivFree_const {m : ℕ} (c : ℝ) :
    (const (m := m) c).IsConstDivFree := by trivial
@[simp, grind =] theorem isConstDivFree_add {m : ℕ} (l r : ArithExpr m) :
    (add l r).IsConstDivFree ↔ l.IsConstDivFree ∧ r.IsConstDivFree := by rfl
@[simp, grind =] theorem isConstDivFree_sub {m : ℕ} (l r : ArithExpr m) :
    (sub l r).IsConstDivFree ↔ l.IsConstDivFree ∧ r.IsConstDivFree := by rfl
@[simp, grind =] theorem isConstDivFree_mul {m : ℕ} (l r : ArithExpr m) :
    (mul l r).IsConstDivFree ↔ l.IsConstDivFree ∧ r.IsConstDivFree := by rfl
@[simp, grind =] theorem isConstDivFree_div_const {m : ℕ} (l : ArithExpr m) (c : ℝ) :
    (div l (const c)).IsConstDivFree ↔ l.IsConstDivFree := by rfl

/-- Characterization of `IsConstDivFree` at a `div` node. -/
theorem isConstDivFree_div_iff {m : ℕ} (l r : ArithExpr m) :
    (div l r).IsConstDivFree ↔ l.IsConstDivFree ∧ ∃ c : ℝ, r = const c := by
  cases r with
  | const c => simp
  | var _ | add _ _ | sub _ _ | mul _ _ | div _ _ => simp [IsConstDivFree]

/-- Every division-free expression also satisfies `IsConstDivFree`. -/
theorem IsDivFree.isConstDivFree {m : ℕ} {e : ArithExpr m} (he : e.IsDivFree) :
    e.IsConstDivFree := by
  induction e with
  | var _ | const _ => trivial
  | add _ _ ihl ihr => exact ⟨ihl he.1, ihr he.2⟩
  | sub _ _ ihl ihr => exact ⟨ihl he.1, ihr he.2⟩
  | mul _ _ ihl ihr => exact ⟨ihl he.1, ihr he.2⟩
  | div _ _ => exact he.elim

/-- Measurability of `ArithExpr.eval` on `Fin m → ℝ` for every expression `e`. -/
@[fun_prop]
theorem measurable_eval {m : ℕ} (e : ArithExpr m) :
    Measurable (e.eval : (Fin m → ℝ) → ℝ) := by
  induction e with
  | var j => exact measurable_pi_apply j
  | const c => exact measurable_const
  | add _ _ ihl ihr => exact ihl.add ihr
  | sub _ _ ihl ihr => exact ihl.sub ihr
  | mul _ _ ihl ihr => exact ihl.mul ihr
  | div _ _ ihl ihr => exact ihl.div ihr

/-- Continuity of `ArithExpr.eval` for expressions whose divisions all have constant
denominators. -/
theorem IsConstDivFree.continuous_eval {m : ℕ} {e : ArithExpr m} (he : e.IsConstDivFree) :
    Continuous (e.eval : (Fin m → ℝ) → ℝ) := by
  induction e with
  | var j => exact continuous_apply j
  | const c => exact continuous_const
  | add _ _ ihl ihr => exact (ihl he.1).add (ihr he.2)
  | sub _ _ ihl ihr => exact (ihl he.1).sub (ihr he.2)
  | mul _ _ ihl ihr => exact (ihl he.1).mul (ihr he.2)
  | div l r ihl _ =>
      cases r with
      | const c =>
          have h_eq : (div l (const c)).eval = fun x ↦ l.eval x / c := funext fun _ ↦ by rfl
          rw [h_eq]
          exact (ihl he).div_const c
      | var _ | add _ _ | sub _ _ | mul _ _ | div _ _ => exact he.elim

/-- Continuity of `ArithExpr.eval` for division-free expressions. -/
theorem IsDivFree.continuous_eval {m : ℕ} {e : ArithExpr m} (he : e.IsDivFree) :
    Continuous (e.eval : (Fin m → ℝ) → ℝ) :=
  he.isConstDivFree.continuous_eval

/-! ### 2. Conversion to Multivariate Polynomials -/

/-- Canonical conversion of an arithmetic expression to `MvPolynomial (Fin m) ℝ`, mapping
constant-denominator divisions `div l (const c)` to `l.toMvPoly * MvPolynomial.C c⁻¹` and
non-constant divisions to `0`. -/
def toMvPoly {m : ℕ} (e : ArithExpr m) : MvPolynomial (Fin m) ℝ :=
  match e with
  | var j => MvPolynomial.X j
  | const c => MvPolynomial.C c
  | add l r => l.toMvPoly + r.toMvPoly
  | sub l r => l.toMvPoly - r.toMvPoly
  | mul l r => l.toMvPoly * r.toMvPoly
  | div l (const c) => l.toMvPoly * MvPolynomial.C c⁻¹
  | div _ _ => 0

theorem toMvPoly_def {m : ℕ} (e : ArithExpr m) :
    e.toMvPoly = match e with
      | var j => MvPolynomial.X j
      | const c => MvPolynomial.C c
      | add l r => l.toMvPoly + r.toMvPoly
      | sub l r => l.toMvPoly - r.toMvPoly
      | mul l r => l.toMvPoly * r.toMvPoly
      | div l (const c) => l.toMvPoly * MvPolynomial.C c⁻¹
      | div _ _ => 0 := by
  cases e with
  | div _ r => cases r <;> rfl
  | _ => rfl

@[simp, grind =] theorem toMvPoly_var {m : ℕ} (j : Fin m) :
    (var j).toMvPoly = MvPolynomial.X j := by rfl
@[simp, grind =] theorem toMvPoly_const {m : ℕ} (c : ℝ) :
    (const (m := m) c).toMvPoly = MvPolynomial.C c := by rfl
@[simp, grind =] theorem toMvPoly_add {m : ℕ} (l r : ArithExpr m) :
    (add l r).toMvPoly = l.toMvPoly + r.toMvPoly := by rfl
@[simp, grind =] theorem toMvPoly_sub {m : ℕ} (l r : ArithExpr m) :
    (sub l r).toMvPoly = l.toMvPoly - r.toMvPoly := by rfl
@[simp, grind =] theorem toMvPoly_mul {m : ℕ} (l r : ArithExpr m) :
    (mul l r).toMvPoly = l.toMvPoly * r.toMvPoly := by rfl
@[simp, grind =] theorem toMvPoly_div_const {m : ℕ} (l : ArithExpr m) (c : ℝ) :
    (div l (const c)).toMvPoly = l.toMvPoly * MvPolynomial.C c⁻¹ := by rfl

/-- Polynomial conversion maps a division with non-constant denominator to `0`. -/
theorem toMvPoly_div_of_not_const {m : ℕ} (l r : ArithExpr m) (hr : ∀ c, r ≠ const c) :
    (div l r).toMvPoly = 0 := by
  cases r with | const c => exact (hr c rfl).elim | _ => rfl

/-- Evaluation of `e.toMvPoly` agrees with `e.eval` whenever every division in `e` has a
constant denominator. -/
theorem eval_toMvPoly_of_isConstDivFree {m : ℕ} {e : ArithExpr m} (he : e.IsConstDivFree)
    (x : Fin m → ℝ) : MvPolynomial.eval x e.toMvPoly = e.eval x := by
  induction e with
  | var _ | const _ => simp
  | add _ _ ihl ihr => simp [ihl he.1, ihr he.2]
  | sub _ _ ihl ihr => simp [ihl he.1, ihr he.2]
  | mul _ _ ihl ihr => simp [ihl he.1, ihr he.2]
  | div _ r ihl _ =>
      cases r with
      | const c => simp [ihl he, div_eq_mul_inv]
      | var _ | add _ _ | sub _ _ | mul _ _ | div _ _ => exact he.elim

/-- Evaluation of `e.toMvPoly` agrees with `e.eval` whenever `e` is division-free. -/
theorem eval_toMvPoly {m : ℕ} {e : ArithExpr m} (he : e.IsDivFree) (x : Fin m → ℝ) :
    MvPolynomial.eval x e.toMvPoly = e.eval x :=
  eval_toMvPoly_of_isConstDivFree he.isConstDivFree x

end ArithExpr

/-! ### 3. Error-Vector Slicing and Floating-Point Model -/

/-- Left-child slice of an error vector of length `k₁ + k₂ + 1`. -/
@[expose]
def leftSlice {k₁ k₂ : ℕ} (v : Fin (k₁ + k₂ + 1) → ℝ) : Fin k₁ → ℝ :=
  fun i ↦ v (i.castAdd k₂).castSucc

/-- Right-child slice of an error vector of length `k₁ + k₂ + 1`. -/
@[expose]
def rightSlice {k₁ k₂ : ℕ} (v : Fin (k₁ + k₂ + 1) → ℝ) : Fin k₂ → ℝ :=
  fun i ↦ v (i.natAdd k₁).castSucc

/-- Root-operation entry (at index `k₁ + k₂`) of an error vector of length `k₁ + k₂ + 1`. -/
@[expose]
def lastErr {k₁ k₂ : ℕ} (v : Fin (k₁ + k₂ + 1) → ℝ) : ℝ :=
  v (Fin.last (k₁ + k₂))

/-- Dispatches an index `i : Fin (k₁ + k₂ + 1)` to left-child values, right-child values, or the
root-operation value. -/
def opSplit {α : Type*} {k₁ k₂ : ℕ}
    (fL : Fin k₁ → α) (fR : Fin k₂ → α) (v : α) (i : Fin (k₁ + k₂ + 1)) : α :=
  if h₁ : i.1 < k₁ then fL ⟨i.1, h₁⟩
  else if h₂ : i.1 < k₁ + k₂ then fR ⟨i.1 - k₁, by omega⟩
  else v

theorem leftSlice_def {k₁ k₂ : ℕ} (v : Fin (k₁ + k₂ + 1) → ℝ) :
    leftSlice v = fun i ↦ v (i.castAdd k₂).castSucc := by rfl
theorem rightSlice_def {k₁ k₂ : ℕ} (v : Fin (k₁ + k₂ + 1) → ℝ) :
    rightSlice v = fun i ↦ v (i.natAdd k₁).castSucc := by rfl
theorem lastErr_def {k₁ k₂ : ℕ} (v : Fin (k₁ + k₂ + 1) → ℝ) :
    lastErr v = v (Fin.last (k₁ + k₂)) := by rfl
theorem opSplit_def {α : Type*} {k₁ k₂ : ℕ}
    (fL : Fin k₁ → α) (fR : Fin k₂ → α) (v : α) (i : Fin (k₁ + k₂ + 1)) :
    opSplit fL fR v i =
      if h₁ : i.1 < k₁ then fL ⟨i.1, h₁⟩
      else if h₂ : i.1 < k₁ + k₂ then fR ⟨i.1 - k₁, by omega⟩
      else v := by rfl

@[simp, grind =] theorem leftSlice_apply {k₁ k₂ : ℕ} (v : Fin (k₁ + k₂ + 1) → ℝ) (i : Fin k₁) :
    leftSlice v i = v (i.castAdd k₂).castSucc := by rfl
@[simp, grind =] theorem rightSlice_apply {k₁ k₂ : ℕ} (v : Fin (k₁ + k₂ + 1) → ℝ) (i : Fin k₂) :
    rightSlice v i = v (i.natAdd k₁).castSucc := by rfl
@[simp, grind =] theorem leftSlice_zero {k₁ k₂ : ℕ} :
    leftSlice (0 : Fin (k₁ + k₂ + 1) → ℝ) = 0 := by rfl
@[simp, grind =] theorem rightSlice_zero {k₁ k₂ : ℕ} :
    rightSlice (0 : Fin (k₁ + k₂ + 1) → ℝ) = 0 := by rfl
@[simp, grind =] theorem lastErr_zero {k₁ k₂ : ℕ} :
    lastErr (0 : Fin (k₁ + k₂ + 1) → ℝ) = 0 := by rfl
@[simp, grind =] theorem leftSlice_smul {k₁ k₂ : ℕ} (t : ℝ) (v : Fin (k₁ + k₂ + 1) → ℝ) :
    leftSlice (t • v) = t • leftSlice v := by rfl
@[simp, grind =] theorem rightSlice_smul {k₁ k₂ : ℕ} (t : ℝ) (v : Fin (k₁ + k₂ + 1) → ℝ) :
    rightSlice (t • v) = t • rightSlice v := by rfl
@[simp, grind =] theorem lastErr_smul {k₁ k₂ : ℕ} (t : ℝ) (v : Fin (k₁ + k₂ + 1) → ℝ) :
    lastErr (t • v) = t * lastErr v := by rfl

@[simp, grind =] theorem opSplit_left {α : Type*} {k₁ k₂ : ℕ}
    (fL : Fin k₁ → α) (fR : Fin k₂ → α) (v : α) (j : Fin k₁) :
    opSplit fL fR v (j.castAdd k₂).castSucc = fL j := by
  simp [opSplit, j.isLt]

@[simp, grind =] theorem opSplit_right {α : Type*} {k₁ k₂ : ℕ}
    (fL : Fin k₁ → α) (fR : Fin k₂ → α) (v : α) (j : Fin k₂) :
    opSplit fL fR v (j.castSucc.natAdd k₁) = fR j := by
  have h1 : ¬ k₁ + j.1 < k₁ := by omega
  have h2 : k₁ + j.1 < k₁ + k₂ := by omega
  simp [opSplit, h1, h2]

@[simp, grind =] theorem opSplit_last {α : Type*} {k₁ k₂ : ℕ}
    (fL : Fin k₁ → α) (fR : Fin k₂ → α) (v : α) :
    opSplit fL fR v (Fin.last (k₁ + k₂)) = v := by
  have h1 : ¬ k₁ + k₂ < k₁ := by omega
  simp [opSplit, h1]

/-- Weighted sum over `Fin (k₁ + k₂ + 1)` splits into left-child, right-child, and root terms. -/
theorem sum_opSplit_mul {k₁ k₂ : ℕ} (fL : Fin k₁ → ℝ) (fR : Fin k₂ → ℝ) (v : ℝ)
    (w : Fin (k₁ + k₂ + 1) → ℝ) :
    ∑ i : Fin (k₁ + k₂ + 1), opSplit fL fR v i * w i =
      (∑ j : Fin k₁, fL j * leftSlice w j) +
      (∑ j : Fin k₂, fR j * rightSlice w j) +
      v * lastErr w := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_add]
  simp [lastErr_def]

/-- Function composition commutes with `opSplit`. -/
theorem opSplit_comp {α β : Type*} {k₁ k₂ : ℕ} (g : α → β)
    (fL : Fin k₁ → α) (fR : Fin k₂ → α) (v : α) (i : Fin (k₁ + k₂ + 1)) :
    g (opSplit fL fR v i) = opSplit (fun j ↦ g (fL j)) (fun j ↦ g (fR j)) (g v) i := by
  dsimp [opSplit]
  split_ifs <;> rfl

/-- Predicate lifting across `opSplit`. -/
theorem opSplit_pred {α : Type*} {k₁ k₂ : ℕ} (P : α → Prop)
    (fL : Fin k₁ → α) (fR : Fin k₂ → α) (v : α)
    (hL : ∀ j, P (fL j)) (hR : ∀ j, P (fR j)) (hv : P v) (i : Fin (k₁ + k₂ + 1)) :
    P (opSplit fL fR v i) := by
  dsimp [opSplit]
  split_ifs
  · exact hL _
  · exact hR _
  · exact hv

namespace ArithExpr

/-- Floating-point evaluation model `f̃(x, e, d)` of `e`, replacing each operation `∘` by
`(a ∘ b) * (1 + e_i) + d_i`. -/
def flModel {m : ℕ} (e : ArithExpr m) (x : Fin m → ℝ) (relErr absErr : Fin e.opCount → ℝ) : ℝ :=
  match e with
  | var j => x j
  | const c => c
  | add l r =>
      (l.flModel x (leftSlice relErr) (leftSlice absErr) +
        r.flModel x (rightSlice relErr) (rightSlice absErr)) *
        (1 + lastErr relErr) + lastErr absErr
  | sub l r =>
      (l.flModel x (leftSlice relErr) (leftSlice absErr) -
        r.flModel x (rightSlice relErr) (rightSlice absErr)) *
        (1 + lastErr relErr) + lastErr absErr
  | mul l r =>
      (l.flModel x (leftSlice relErr) (leftSlice absErr) *
        r.flModel x (rightSlice relErr) (rightSlice absErr)) *
        (1 + lastErr relErr) + lastErr absErr
  | div l r =>
      (l.flModel x (leftSlice relErr) (leftSlice absErr) /
        r.flModel x (rightSlice relErr) (rightSlice absErr)) *
        (1 + lastErr relErr) + lastErr absErr

theorem flModel_def {m : ℕ} (e : ArithExpr m) (x : Fin m → ℝ)
    (relErr absErr : Fin e.opCount → ℝ) :
    e.flModel x relErr absErr = match e with
      | var j => x j
      | const c => c
      | add l r =>
          (l.flModel x (leftSlice relErr) (leftSlice absErr) +
            r.flModel x (rightSlice relErr) (rightSlice absErr)) *
            (1 + lastErr relErr) + lastErr absErr
      | sub l r =>
          (l.flModel x (leftSlice relErr) (leftSlice absErr) -
            r.flModel x (rightSlice relErr) (rightSlice absErr)) *
            (1 + lastErr relErr) + lastErr absErr
      | mul l r =>
          (l.flModel x (leftSlice relErr) (leftSlice absErr) *
            r.flModel x (rightSlice relErr) (rightSlice absErr)) *
            (1 + lastErr relErr) + lastErr absErr
      | div l r =>
          (l.flModel x (leftSlice relErr) (leftSlice absErr) /
            r.flModel x (rightSlice relErr) (rightSlice absErr)) *
            (1 + lastErr relErr) + lastErr absErr := by
  cases e <;> rfl

@[simp, grind =] theorem flModel_var {m : ℕ} (j : Fin m) (x : Fin m → ℝ)
    (rel abs : Fin (var j).opCount → ℝ) :
    (var j).flModel x rel abs = x j := by rfl
@[simp, grind =] theorem flModel_const {m : ℕ} (c : ℝ) (x : Fin m → ℝ)
    (rel abs : Fin (const (m := m) c).opCount → ℝ) :
    (const c).flModel x rel abs = c := by rfl
@[simp, grind =] theorem flModel_add {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ)
    (rel abs : Fin (add l r).opCount → ℝ) :
    (add l r).flModel x rel abs =
      (l.flModel x (leftSlice rel) (leftSlice abs) +
        r.flModel x (rightSlice rel) (rightSlice abs)) *
        (1 + lastErr rel) + lastErr abs := by rfl
@[simp, grind =] theorem flModel_sub {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ)
    (rel abs : Fin (sub l r).opCount → ℝ) :
    (sub l r).flModel x rel abs =
      (l.flModel x (leftSlice rel) (leftSlice abs) -
        r.flModel x (rightSlice rel) (rightSlice abs)) *
        (1 + lastErr rel) + lastErr abs := by rfl
@[simp, grind =] theorem flModel_mul {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ)
    (rel abs : Fin (mul l r).opCount → ℝ) :
    (mul l r).flModel x rel abs =
      (l.flModel x (leftSlice rel) (leftSlice abs) *
        r.flModel x (rightSlice rel) (rightSlice abs)) *
        (1 + lastErr rel) + lastErr abs := by rfl
@[simp, grind =] theorem flModel_div {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ)
    (rel abs : Fin (div l r).opCount → ℝ) :
    (div l r).flModel x rel abs =
      (l.flModel x (leftSlice rel) (leftSlice abs) /
        r.flModel x (rightSlice rel) (rightSlice abs)) *
        (1 + lastErr rel) + lastErr abs := by rfl

/-- Evaluating `flModel` at zero rounding and underflow errors recovers exact `eval`. -/
@[simp, grind =] theorem flModel_zero {m : ℕ} (e : ArithExpr m) (x : Fin m → ℝ) :
    e.flModel x 0 0 = e.eval x := by
  induction e with
  | var _ | const _ => simp
  | add _ _ ihl ihr => simp [ihl, ihr]
  | sub _ _ ihl ihr => simp [ihl, ihr]
  | mul _ _ ihl ihr => simp [ihl, ihr]
  | div _ _ ihl ihr => simp [ihl, ihr]

/-- Absolute round-off error `|f̃(x, e(x), d(x)) - f(x)|` for state-dependent actual rounding
error assignments `relErr, absErr`. -/
def absRoundoffErr {m : ℕ} (e : ArithExpr m)
    (relErr absErr : (Fin m → ℝ) → Fin e.opCount → ℝ) (x : Fin m → ℝ) : ℝ :=
  |e.flModel x (relErr x) (absErr x) - e.eval x|

theorem absRoundoffErr_def {m : ℕ} (e : ArithExpr m)
    (relErr absErr : (Fin m → ℝ) → Fin e.opCount → ℝ) :
    e.absRoundoffErr relErr absErr =
      fun x ↦ |e.flModel x (relErr x) (absErr x) - e.eval x| := by rfl

@[simp, grind =] theorem absRoundoffErr_apply {m : ℕ} (e : ArithExpr m)
    (relErr absErr : (Fin m → ℝ) → Fin e.opCount → ℝ) (x : Fin m → ℝ) :
    e.absRoundoffErr relErr absErr x = |e.flModel x (relErr x) (absErr x) - e.eval x| := by rfl

/-! #### Bridge to `FloatingPoint.IsFloatRound` -/

theorem flModel_add_zero_abs_eq_flAdd {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ)
    (rel : Fin (add l r).opCount → ℝ) :
    (add l r).flModel x rel 0 = FloatingPoint.flAdd (l.flModel x (leftSlice rel) 0)
      (r.flModel x (rightSlice rel) 0) (lastErr rel) := by simp [FloatingPoint.flAdd_def]

theorem flModel_sub_zero_abs_eq_flSub {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ)
    (rel : Fin (sub l r).opCount → ℝ) :
    (sub l r).flModel x rel 0 = FloatingPoint.flSub (l.flModel x (leftSlice rel) 0)
      (r.flModel x (rightSlice rel) 0) (lastErr rel) := by simp [FloatingPoint.flSub_def]

theorem flModel_mul_zero_abs_eq_flMul {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ)
    (rel : Fin (mul l r).opCount → ℝ) :
    (mul l r).flModel x rel 0 = FloatingPoint.flMul (l.flModel x (leftSlice rel) 0)
      (r.flModel x (rightSlice rel) 0) (lastErr rel) := by simp [FloatingPoint.flMul_def]

/-- Root addition with zero underflow error satisfies `FloatingPoint.IsFloatRound`. -/
theorem isFloatRound_flModel_add {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ)
    (rel : Fin (add l r).opCount → ℝ) {ε : ℝ} (hε : ∀ i, |rel i| ≤ ε) :
    FloatingPoint.IsFloatRound ε
      (l.flModel x (leftSlice rel) 0 + r.flModel x (rightSlice rel) 0)
      ((add l r).flModel x rel 0) := by
  rw [flModel_add_zero_abs_eq_flAdd]
  exact FloatingPoint.isFloatRound_flAdd (hε (Fin.last (l.opCount + r.opCount)))

/-- Root subtraction with zero underflow error satisfies `FloatingPoint.IsFloatRound`. -/
theorem isFloatRound_flModel_sub {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ)
    (rel : Fin (sub l r).opCount → ℝ) {ε : ℝ} (hε : ∀ i, |rel i| ≤ ε) :
    FloatingPoint.IsFloatRound ε
      (l.flModel x (leftSlice rel) 0 - r.flModel x (rightSlice rel) 0)
      ((sub l r).flModel x rel 0) := by
  rw [flModel_sub_zero_abs_eq_flSub]
  exact FloatingPoint.isFloatRound_flSub (hε (Fin.last (l.opCount + r.opCount)))

/-- Root multiplication with zero underflow error satisfies `FloatingPoint.IsFloatRound`. -/
theorem isFloatRound_flModel_mul {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ)
    (rel : Fin (mul l r).opCount → ℝ) {ε : ℝ} (hε : ∀ i, |rel i| ≤ ε) :
    FloatingPoint.IsFloatRound ε
      (l.flModel x (leftSlice rel) 0 * r.flModel x (rightSlice rel) 0)
      ((mul l r).flModel x rel 0) := by
  rw [flModel_mul_zero_abs_eq_flMul]
  exact FloatingPoint.isFloatRound_flMul (hε (Fin.last (l.opCount + r.opCount)))

/-- Root division with zero underflow error satisfies `FloatingPoint.IsFloatRound`. -/
theorem isFloatRound_flModel_div {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ)
    (rel : Fin (div l r).opCount → ℝ) {ε : ℝ} (hε : ∀ i, |rel i| ≤ ε) :
    FloatingPoint.IsFloatRound ε
      (l.flModel x (leftSlice rel) 0 / r.flModel x (rightSlice rel) 0)
      ((div l r).flModel x rel 0) := by
  rw [FloatingPoint.isFloatRound_iff]
  refine ⟨lastErr rel, hε (Fin.last (l.opCount + r.opCount)), ?_⟩
  simp

private theorem flModel_eq_eval_of_opCount_zero {m : ℕ} {e : ArithExpr m} (he : e.opCount = 0)
    (x : Fin m → ℝ) (rel abs : Fin e.opCount → ℝ) : e.flModel x rel abs = e.eval x := by
  have hrel : rel = 0 := funext fun i ↦ False.elim (by have := i.isLt; omega)
  have habs : abs = 0 := funext fun i ↦ False.elim (by have := i.isLt; omega)
  subst hrel; subst habs
  exact e.flModel_zero x

/-- Single addition (`l.opCount = 0`, `r.opCount = 0`) with zero underflow satisfies
`FloatingPoint.IsFloatRound ε (l.eval x + r.eval x)`. -/
theorem isFloatRound_flModel_add_single {m : ℕ} {l r : ArithExpr m}
    (hl : l.opCount = 0) (hr : r.opCount = 0) (x : Fin m → ℝ)
    (rel : Fin (add l r).opCount → ℝ) {ε : ℝ} (hε : ∀ i, |rel i| ≤ ε) :
    FloatingPoint.IsFloatRound ε (l.eval x + r.eval x) ((add l r).flModel x rel 0) := by
  simpa [flModel_eq_eval_of_opCount_zero hl, flModel_eq_eval_of_opCount_zero hr] using
    isFloatRound_flModel_add l r x rel hε

/-- Single subtraction (`l.opCount = 0`, `r.opCount = 0`) with zero underflow satisfies
`FloatingPoint.IsFloatRound ε (l.eval x - r.eval x)`. -/
theorem isFloatRound_flModel_sub_single {m : ℕ} {l r : ArithExpr m}
    (hl : l.opCount = 0) (hr : r.opCount = 0) (x : Fin m → ℝ)
    (rel : Fin (sub l r).opCount → ℝ) {ε : ℝ} (hε : ∀ i, |rel i| ≤ ε) :
    FloatingPoint.IsFloatRound ε (l.eval x - r.eval x) ((sub l r).flModel x rel 0) := by
  simpa [flModel_eq_eval_of_opCount_zero hl, flModel_eq_eval_of_opCount_zero hr] using
    isFloatRound_flModel_sub l r x rel hε

/-- Single multiplication (`l.opCount = 0`, `r.opCount = 0`) with zero underflow satisfies
`FloatingPoint.IsFloatRound ε (l.eval x * r.eval x)`. -/
theorem isFloatRound_flModel_mul_single {m : ℕ} {l r : ArithExpr m}
    (hl : l.opCount = 0) (hr : r.opCount = 0) (x : Fin m → ℝ)
    (rel : Fin (mul l r).opCount → ℝ) {ε : ℝ} (hε : ∀ i, |rel i| ≤ ε) :
    FloatingPoint.IsFloatRound ε (l.eval x * r.eval x) ((mul l r).flModel x rel 0) := by
  simpa [flModel_eq_eval_of_opCount_zero hl, flModel_eq_eval_of_opCount_zero hr] using
    isFloatRound_flModel_mul l r x rel hε

/-- Single division (`l.opCount = 0`, `r.opCount = 0`) with zero underflow satisfies
`FloatingPoint.IsFloatRound ε (l.eval x / r.eval x)`. -/
theorem isFloatRound_flModel_div_single {m : ℕ} {l r : ArithExpr m}
    (hl : l.opCount = 0) (hr : r.opCount = 0) (x : Fin m → ℝ)
    (rel : Fin (div l r).opCount → ℝ) {ε : ℝ} (hε : ∀ i, |rel i| ≤ ε) :
    FloatingPoint.IsFloatRound ε (l.eval x / r.eval x) ((div l r).flModel x rel 0) := by
  simpa [flModel_eq_eval_of_opCount_zero hl, flModel_eq_eval_of_opCount_zero hr] using
    isFloatRound_flModel_div l r x rel hε

/-! ### 4. Symbolic Partial Derivatives and Taylor Terms -/

/-- Symbolic first-order partial derivative `∂f̃/∂e_i(x, 0, 0)` with respect to relative error
variable `e_i`. -/
def partialE {m : ℕ} (e : ArithExpr m) (x : Fin m → ℝ) : Fin e.opCount → ℝ :=
  match e with
  | var _ => Fin.elim0
  | const _ => Fin.elim0
  | add l r => opSplit (l.partialE x) (r.partialE x) (l.eval x + r.eval x)
  | sub l r => opSplit (l.partialE x) (fun j ↦ -r.partialE x j) (l.eval x - r.eval x)
  | mul l r =>
      opSplit (fun j ↦ l.partialE x j * r.eval x) (fun j ↦ l.eval x * r.partialE x j)
        (l.eval x * r.eval x)
  | div l r =>
      opSplit (fun j ↦ l.partialE x j / r.eval x)
        (fun j ↦ -(l.eval x * r.partialE x j) / (r.eval x * r.eval x))
        (l.eval x / r.eval x)

theorem partialE_add {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ) :
    (add l r).partialE x = opSplit (l.partialE x) (r.partialE x) (l.eval x + r.eval x) := by rfl
theorem partialE_sub {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ) :
    (sub l r).partialE x =
      opSplit (l.partialE x) (fun j ↦ -r.partialE x j) (l.eval x - r.eval x) := by rfl
theorem partialE_mul {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ) :
    (mul l r).partialE x =
      opSplit (fun j ↦ l.partialE x j * r.eval x) (fun j ↦ l.eval x * r.partialE x j)
        (l.eval x * r.eval x) := by rfl
theorem partialE_div {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ) :
    (div l r).partialE x =
      opSplit (fun j ↦ l.partialE x j / r.eval x)
        (fun j ↦ -(l.eval x * r.partialE x j) / (r.eval x * r.eval x))
        (l.eval x / r.eval x) := by rfl

/-- Symbolic first-order partial derivative `∂f̃/∂d_i(x, 0, 0)` with respect to absolute error
variable `d_i`. -/
def partialD {m : ℕ} (e : ArithExpr m) (x : Fin m → ℝ) : Fin e.opCount → ℝ :=
  match e with
  | var _ => Fin.elim0
  | const _ => Fin.elim0
  | add l r => opSplit (l.partialD x) (r.partialD x) 1
  | sub l r => opSplit (l.partialD x) (fun j ↦ -r.partialD x j) 1
  | mul l r =>
      opSplit (fun j ↦ l.partialD x j * r.eval x) (fun j ↦ l.eval x * r.partialD x j) 1
  | div l r =>
      opSplit (fun j ↦ l.partialD x j / r.eval x)
        (fun j ↦ -(l.eval x * r.partialD x j) / (r.eval x * r.eval x)) 1

theorem partialD_add {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ) :
    (add l r).partialD x = opSplit (l.partialD x) (r.partialD x) 1 := by rfl
theorem partialD_sub {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ) :
    (sub l r).partialD x = opSplit (l.partialD x) (fun j ↦ -r.partialD x j) 1 := by rfl
theorem partialD_mul {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ) :
    (mul l r).partialD x =
      opSplit (fun j ↦ l.partialD x j * r.eval x) (fun j ↦ l.eval x * r.partialD x j) 1 := by rfl
theorem partialD_div {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ) :
    (div l r).partialD x =
      opSplit (fun j ↦ l.partialD x j / r.eval x)
        (fun j ↦ -(l.eval x * r.partialD x j) / (r.eval x * r.eval x)) 1 := by rfl

/-- Syntactic arithmetic expression representing `∂f̃/∂e_i(x, 0, 0)`. -/
def partialEExpr {m : ℕ} (e : ArithExpr m) : Fin e.opCount → ArithExpr m :=
  match e with
  | var _ => Fin.elim0
  | const _ => Fin.elim0
  | add l r => opSplit l.partialEExpr r.partialEExpr (add l r)
  | sub l r => opSplit l.partialEExpr (fun j ↦ sub (const 0) (r.partialEExpr j)) (sub l r)
  | mul l r => opSplit (fun j ↦ mul (l.partialEExpr j) r)
      (fun j ↦ mul l (r.partialEExpr j)) (mul l r)
  | div l r =>
      opSplit (fun j ↦ div (l.partialEExpr j) r)
        (fun j ↦ div (sub (const 0) (mul l (r.partialEExpr j))) (mul r r))
        (div l r)

/-- Polynomial representation of `∂f̃/∂e_i(x, 0, 0)` for division-free and constant-denominator
expressions. -/
def partialEPoly {m : ℕ} (e : ArithExpr m) (i : Fin e.opCount) : MvPolynomial (Fin m) ℝ :=
  (e.partialEExpr i).toMvPoly

theorem partialEPoly_def {m : ℕ} (e : ArithExpr m) (i : Fin e.opCount) :
    e.partialEPoly i = (e.partialEExpr i).toMvPoly := by rfl

@[simp, grind =] theorem partialE_add_left {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ)
    (j : Fin l.opCount) :
    (add l r).partialE x (j.castAdd r.opCount).castSucc = l.partialE x j := by simp [partialE]
@[simp, grind =] theorem partialE_add_right {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ)
    (j : Fin r.opCount) :
    (add l r).partialE x (j.castSucc.natAdd l.opCount) = r.partialE x j := by simp [partialE]
@[simp, grind =] theorem partialE_add_last {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ) :
    (add l r).partialE x (Fin.last (l.opCount + r.opCount)) = l.eval x + r.eval x := by
  simp [partialE]
@[simp, grind =] theorem partialE_sub_left {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ)
    (j : Fin l.opCount) :
    (sub l r).partialE x (j.castAdd r.opCount).castSucc = l.partialE x j := by simp [partialE]
@[simp, grind =] theorem partialE_sub_right {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ)
    (j : Fin r.opCount) :
    (sub l r).partialE x (j.castSucc.natAdd l.opCount) = -r.partialE x j := by simp [partialE]
@[simp, grind =] theorem partialE_sub_last {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ) :
    (sub l r).partialE x (Fin.last (l.opCount + r.opCount)) = l.eval x - r.eval x := by
  simp [partialE]
@[simp, grind =] theorem partialE_mul_left {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ)
    (j : Fin l.opCount) :
    (mul l r).partialE x (j.castAdd r.opCount).castSucc = l.partialE x j * r.eval x := by
  simp [partialE]
@[simp, grind =] theorem partialE_mul_right {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ)
    (j : Fin r.opCount) :
    (mul l r).partialE x (j.castSucc.natAdd l.opCount) = l.eval x * r.partialE x j := by
  simp [partialE]
@[simp, grind =] theorem partialE_mul_last {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ) :
    (mul l r).partialE x (Fin.last (l.opCount + r.opCount)) = l.eval x * r.eval x := by
  simp [partialE]
@[simp, grind =] theorem partialE_div_left {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ)
    (j : Fin l.opCount) :
    (div l r).partialE x (j.castAdd r.opCount).castSucc = l.partialE x j / r.eval x := by
  simp [partialE]
@[simp, grind =] theorem partialE_div_right {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ)
    (j : Fin r.opCount) :
    (div l r).partialE x (j.castSucc.natAdd l.opCount) =
      -(l.eval x * r.partialE x j) / (r.eval x * r.eval x) := by simp [partialE]
@[simp, grind =] theorem partialE_div_last {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ) :
    (div l r).partialE x (Fin.last (l.opCount + r.opCount)) = l.eval x / r.eval x := by
  simp [partialE]

@[simp, grind =] theorem partialD_add_left {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ)
    (j : Fin l.opCount) :
    (add l r).partialD x (j.castAdd r.opCount).castSucc = l.partialD x j := by simp [partialD]
@[simp, grind =] theorem partialD_add_right {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ)
    (j : Fin r.opCount) :
    (add l r).partialD x (j.castSucc.natAdd l.opCount) = r.partialD x j := by simp [partialD]
@[simp, grind =] theorem partialD_add_last {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ) :
    (add l r).partialD x (Fin.last (l.opCount + r.opCount)) = 1 := by simp [partialD]
@[simp, grind =] theorem partialD_sub_left {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ)
    (j : Fin l.opCount) :
    (sub l r).partialD x (j.castAdd r.opCount).castSucc = l.partialD x j := by simp [partialD]
@[simp, grind =] theorem partialD_sub_right {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ)
    (j : Fin r.opCount) :
    (sub l r).partialD x (j.castSucc.natAdd l.opCount) = -r.partialD x j := by simp [partialD]
@[simp, grind =] theorem partialD_sub_last {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ) :
    (sub l r).partialD x (Fin.last (l.opCount + r.opCount)) = 1 := by simp [partialD]
@[simp, grind =] theorem partialD_mul_left {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ)
    (j : Fin l.opCount) :
    (mul l r).partialD x (j.castAdd r.opCount).castSucc = l.partialD x j * r.eval x := by
  simp [partialD]
@[simp, grind =] theorem partialD_mul_right {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ)
    (j : Fin r.opCount) :
    (mul l r).partialD x (j.castSucc.natAdd l.opCount) = l.eval x * r.partialD x j := by
  simp [partialD]
@[simp, grind =] theorem partialD_mul_last {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ) :
    (mul l r).partialD x (Fin.last (l.opCount + r.opCount)) = 1 := by simp [partialD]
@[simp, grind =] theorem partialD_div_left {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ)
    (j : Fin l.opCount) :
    (div l r).partialD x (j.castAdd r.opCount).castSucc = l.partialD x j / r.eval x := by
  simp [partialD]
@[simp, grind =] theorem partialD_div_right {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ)
    (j : Fin r.opCount) :
    (div l r).partialD x (j.castSucc.natAdd l.opCount) =
      -(l.eval x * r.partialD x j) / (r.eval x * r.eval x) := by simp [partialD]
@[simp, grind =] theorem partialD_div_last {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ) :
    (div l r).partialD x (Fin.last (l.opCount + r.opCount)) = 1 := by simp [partialD]

/-- If `e` is division-free, every symbolic partial derivative expression `e.partialEExpr i` is
also division-free. -/
theorem partialEExpr_isDivFree {m : ℕ} {e : ArithExpr m} (he : e.IsDivFree)
    (i : Fin e.opCount) : (e.partialEExpr i).IsDivFree := by
  induction e with
  | var _ | const _ => exact Fin.elim0 i
  | add _ _ ihl ihr =>
      exact opSplit_pred IsDivFree _ _ _ (fun j ↦ ihl he.1 j) (fun j ↦ ihr he.2 j) he i
  | sub _ _ ihl ihr =>
      exact opSplit_pred IsDivFree _ _ _ (fun j ↦ ihl he.1 j)
        (fun j ↦ (isDivFree_sub _ _).mpr ⟨isDivFree_const 0, ihr he.2 j⟩) he i
  | mul _ _ ihl ihr =>
      exact opSplit_pred IsDivFree _ _ _
        (fun j ↦ (isDivFree_mul _ _).mpr ⟨ihl he.1 j, he.2⟩)
        (fun j ↦ (isDivFree_mul _ _).mpr ⟨he.1, ihr he.2 j⟩) he i
  | div _ _ => exact he.elim

/-- If every division in `e` has a constant denominator, then every symbolic partial derivative
expression `e.partialEExpr i` also has only constant denominators. -/
theorem partialEExpr_isConstDivFree {m : ℕ} {e : ArithExpr m} (he : e.IsConstDivFree)
    (i : Fin e.opCount) : (e.partialEExpr i).IsConstDivFree := by
  induction e with
  | var _ | const _ => exact Fin.elim0 i
  | add _ _ ihl ihr =>
      exact opSplit_pred IsConstDivFree _ _ _ (fun j ↦ ihl he.1 j) (fun j ↦ ihr he.2 j) he i
  | sub _ _ ihl ihr =>
      exact opSplit_pred IsConstDivFree _ _ _ (fun j ↦ ihl he.1 j)
        (fun j ↦ (isConstDivFree_sub _ _).mpr ⟨isConstDivFree_const 0, ihr he.2 j⟩) he i
  | mul _ _ ihl ihr =>
      exact opSplit_pred IsConstDivFree _ _ _
        (fun j ↦ (isConstDivFree_mul _ _).mpr ⟨ihl he.1 j, he.2⟩)
        (fun j ↦ (isConstDivFree_mul _ _).mpr ⟨he.1, ihr he.2 j⟩) he i
  | div l r ihl _ =>
      cases r with
      | const c =>
          exact opSplit_pred IsConstDivFree _ _ _
            (fun j ↦ (isConstDivFree_div_const _ c).mpr (ihl he j))
            (fun j ↦ Fin.elim0 j) he i
      | var _ | add _ _ | sub _ _ | mul _ _ | div _ _ => exact he.elim

/-- Evaluating `e.partialEExpr i` at `x` yields `e.partialE x i` unconditionally. -/
theorem eval_partialEExpr {m : ℕ} (e : ArithExpr m) (x : Fin m → ℝ) (i : Fin e.opCount) :
    (e.partialEExpr i).eval x = e.partialE x i := by
  induction e with
  | var _ | const _ => exact Fin.elim0 i
  | add _ _ ihl ihr =>
      rw [partialEExpr, opSplit_comp (fun a : ArithExpr m ↦ a.eval x), partialE_add]
      simp only [eval_add]; congr 1 <;> funext j <;> simp [ihl, ihr]
  | sub _ _ ihl ihr =>
      rw [partialEExpr, opSplit_comp (fun a : ArithExpr m ↦ a.eval x), partialE_sub]
      simp only [eval_sub, eval_const, zero_sub]; congr 1 <;> funext j <;> simp [ihl, ihr]
  | mul _ _ ihl ihr =>
      rw [partialEExpr, opSplit_comp (fun a : ArithExpr m ↦ a.eval x), partialE_mul]
      simp only [eval_mul]; congr 1 <;> funext j <;> simp [ihl, ihr]
  | div _ _ ihl ihr =>
      rw [partialEExpr, opSplit_comp (fun a : ArithExpr m ↦ a.eval x), partialE_div]
      simp only [eval_div, eval_sub, eval_const, eval_mul, zero_sub]
      congr 1 <;> funext j <;> simp [ihl, ihr]

/-- Polynomial evaluation of `e.partialEPoly i` equals `e.partialE x i` whenever `e` has only
constant denominators. -/
theorem eval_partialEPoly_of_isConstDivFree {m : ℕ} {e : ArithExpr m} (he : e.IsConstDivFree)
    (x : Fin m → ℝ) (i : Fin e.opCount) :
    MvPolynomial.eval x (e.partialEPoly i) = e.partialE x i := by
  rw [partialEPoly_def, eval_toMvPoly_of_isConstDivFree (partialEExpr_isConstDivFree he i),
    eval_partialEExpr]

/-- Polynomial evaluation of `e.partialEPoly i` equals `e.partialE x i` for division-free `e`. -/
theorem eval_partialEPoly {m : ℕ} {e : ArithExpr m} (he : e.IsDivFree) (x : Fin m → ℝ)
    (i : Fin e.opCount) :
    MvPolynomial.eval x (e.partialEPoly i) = e.partialE x i :=
  eval_partialEPoly_of_isConstDivFree he.isConstDivFree x i

/-- First-order error term `F(x, e) = ∑ i, |∂f̃/∂e_i(x, 0, 0) * e_i|`. -/
def firstOrderTerm {m : ℕ} (e : ArithExpr m) (x : Fin m → ℝ)
    (relErr : Fin e.opCount → ℝ) : ℝ :=
  ∑ i : Fin e.opCount, |e.partialE x i * relErr i|

theorem firstOrderTerm_def {m : ℕ} (e : ArithExpr m) (x : Fin m → ℝ)
    (relErr : Fin e.opCount → ℝ) :
    e.firstOrderTerm x relErr = ∑ i : Fin e.opCount, |e.partialE x i * relErr i| := by rfl

/-- Nonnegativity of the first-order error functional `firstOrderTerm`. -/
theorem firstOrderTerm_nonneg {m : ℕ} (e : ArithExpr m) (x : Fin m → ℝ)
    (relErr : Fin e.opCount → ℝ) : 0 ≤ e.firstOrderTerm x relErr :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Second-order Taylor remainder
`R₂(x, e, d) = f̃(x, e, d) - f(x) - ∑ i, ∂f̃/∂e_i(x, 0, 0) * e_i`. -/
def taylorRem₂ {m : ℕ} (e : ArithExpr m) (x : Fin m → ℝ)
    (relErr absErr : Fin e.opCount → ℝ) : ℝ :=
  e.flModel x relErr absErr - e.eval x - ∑ i : Fin e.opCount, e.partialE x i * relErr i

theorem taylorRem₂_def {m : ℕ} (e : ArithExpr m) (x : Fin m → ℝ)
    (relErr absErr : Fin e.opCount → ℝ) :
    e.taylorRem₂ x relErr absErr =
      e.flModel x relErr absErr - e.eval x - ∑ i : Fin e.opCount, e.partialE x i * relErr i := by
  rfl

@[simp, grind =] theorem taylorRem₂_zero {m : ℕ} (e : ArithExpr m) (x : Fin m → ℝ) :
    e.taylorRem₂ x 0 0 = 0 := by simp [taylorRem₂]

/-! ### 5. Brute-Force Magnitude Bound for Constant-Denominator Expressions -/

/-- Structural interval-magnitude upper bound on `|e.eval x|` for expressions without
non-constant divisions. -/
def bfBound {m : ℕ} (e : ArithExpr m) (lo hi : Fin m → ℝ) : ℝ :=
  match e with
  | var j => max |lo j| |hi j|
  | const c => |c|
  | add l r => l.bfBound lo hi + r.bfBound lo hi
  | sub l r => l.bfBound lo hi + r.bfBound lo hi
  | mul l r => l.bfBound lo hi * r.bfBound lo hi
  | div l (const c) => l.bfBound lo hi / |c|
  | div _ _ => 0

theorem bfBound_def {m : ℕ} (e : ArithExpr m) (lo hi : Fin m → ℝ) :
    e.bfBound lo hi = match e with
      | var j => max |lo j| |hi j|
      | const c => |c|
      | add l r => l.bfBound lo hi + r.bfBound lo hi
      | sub l r => l.bfBound lo hi + r.bfBound lo hi
      | mul l r => l.bfBound lo hi * r.bfBound lo hi
      | div l (const c) => l.bfBound lo hi / |c|
      | div _ _ => 0 := by
  cases e with
  | div _ r => cases r <;> rfl
  | _ => rfl

@[simp, grind =] theorem bfBound_var {m : ℕ} (j : Fin m) (lo hi : Fin m → ℝ) :
    (var j).bfBound lo hi = max |lo j| |hi j| := by rfl
@[simp, grind =] theorem bfBound_const {m : ℕ} (c : ℝ) (lo hi : Fin m → ℝ) :
    (const c).bfBound lo hi = |c| := by rfl
@[simp, grind =] theorem bfBound_add {m : ℕ} (l r : ArithExpr m) (lo hi : Fin m → ℝ) :
    (add l r).bfBound lo hi = l.bfBound lo hi + r.bfBound lo hi := by rfl
@[simp, grind =] theorem bfBound_sub {m : ℕ} (l r : ArithExpr m) (lo hi : Fin m → ℝ) :
    (sub l r).bfBound lo hi = l.bfBound lo hi + r.bfBound lo hi := by rfl
@[simp, grind =] theorem bfBound_mul {m : ℕ} (l r : ArithExpr m) (lo hi : Fin m → ℝ) :
    (mul l r).bfBound lo hi = l.bfBound lo hi * r.bfBound lo hi := by rfl
@[simp, grind =] theorem bfBound_div_const {m : ℕ} (l : ArithExpr m) (c : ℝ) (lo hi : Fin m → ℝ) :
    (div l (const c)).bfBound lo hi = l.bfBound lo hi / |c| := by rfl

/-- Brute-force bound maps a division with non-constant denominator to `0`. -/
theorem bfBound_div_of_not_const {m : ℕ} (l r : ArithExpr m) (lo hi : Fin m → ℝ)
    (hr : ∀ c, r ≠ const c) : (div l r).bfBound lo hi = 0 := by
  cases r with
  | const c => exact (hr c rfl).elim
  | _ => rfl

/-- `ArithExpr.bfBound` is always nonnegative. -/
theorem bfBound_nonneg {m : ℕ} (e : ArithExpr m) (lo hi : Fin m → ℝ) :
    0 ≤ e.bfBound lo hi := by
  induction e with
  | var j => exact le_trans (abs_nonneg _) (le_max_left _ _)
  | const c => exact abs_nonneg c
  | add _ _ ihl ihr => exact add_nonneg ihl ihr
  | sub _ _ ihl ihr => exact add_nonneg ihl ihr
  | mul _ _ ihl ihr => exact mul_nonneg ihl ihr
  | div l r ihl _ =>
      cases r with
      | const c => exact div_nonneg ihl (abs_nonneg c)
      | var _ | add _ _ | sub _ _ | mul _ _ | div _ _ => exact le_rfl

/-- Soundness of the brute-force bound: if `e` involves no division by non-constant expressions
and every variable satisfies `lo j ≤ x j ≤ hi j`, then `|e.eval x| ≤ e.bfBound lo hi`. -/
theorem abs_eval_le_bfBound {m : ℕ} {e : ArithExpr m} (he : e.IsConstDivFree)
    {lo hi x : Fin m → ℝ} (hx : ∀ j, lo j ≤ x j ∧ x j ≤ hi j) :
    |e.eval x| ≤ e.bfBound lo hi := by
  induction e with
  | var j =>
      rcases hx j with ⟨hlo, hhi⟩
      rw [eval_var, bfBound_var, abs_le]
      exact ⟨(neg_le_neg (le_max_left |lo j| |hi j|)).trans ((neg_abs_le (lo j)).trans hlo),
        hhi.trans ((le_abs_self (hi j)).trans (le_max_right |lo j| |hi j|))⟩
  | const _ => simp
  | add _ _ ihl ihr => exact (abs_add_le _ _).trans (add_le_add (ihl he.1) (ihr he.2))
  | sub _ _ ihl ihr =>
      rw [eval_sub, bfBound_sub, sub_eq_add_neg]
      exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add (ihl he.1) (ihr he.2))
  | mul l _ ihl ihr =>
      rw [eval_mul, bfBound_mul, abs_mul]
      exact mul_le_mul (ihl he.1) (ihr he.2) (abs_nonneg _) (l.bfBound_nonneg lo hi)
  | div _ r ihl _ =>
      cases r with
      | const c =>
          rw [eval_div, eval_const, bfBound_div_const, abs_div]
          exact div_le_div_of_nonneg_right (ihl he) (abs_nonneg c)
      | var _ | add _ _ | sub _ _ | mul _ _ | div _ _ => exact False.elim he

end ArithExpr

end Papers.arxiv_2605_04232
