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

public import Papers.arxiv_2605_04232.ArithExpr
public import Papers.arxiv_2605_04232.TaylorExpansion

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Denominator Clearance for Fractional and General Arithmetic Expressions

This module formalizes polynomial denominator clearance of first-order floating-point
sensitivities for single-quotient fractional expressions $N(\mathbf{x}) / Q(\mathbf{x})$ and for
general arithmetic expressions with arbitrarily nested divisions from Yichen Tao, Hongfei Fu,
Jiawei Chen, and Jean-Baptiste Jeannin, "Probabilistic Floating-Point Round-Off Analysis via
Concentration Inequalities" (`arXiv:2605.04232v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_04232.fracClearedExpr`, `fracClearedExpr_isDivFree`,
  `fracClearedExpr_isConstDivFree`, and `eval_fracClearedExpr`: syntactic cleared sensitivity
  expressions $h_i(\mathbf{x}) = \frac{\partial \tilde f}{\partial e_i}(\mathbf{x}, \mathbf{0},
  \mathbf{0}) \cdot Q(\mathbf{x})^2$ for $f(\mathbf{x}) = N(\mathbf{x}) / Q(\mathbf{x})$.
* `Papers.arxiv_2605_04232.fracClearedPoly`, `eval_fracClearedPoly`,
  `eval_fracClearedPoly_of_isConstDivFree`, `firstOrderTerm_div_mul_sq`, and
  `firstOrderTerm_div_eq_div_sq`: canonical `MvPolynomial` representation of cleared sensitivities
  and scaled first-order error functional for fractional expressions.
* `Papers.arxiv_2605_04232.commonNumPoly`, `commonDenPoly`, `generalClearedPoly`,
  `eval_commonDenPoly_ne_zero`, `eval_eq_commonNumPoly_div_commonDenPoly`,
  `eval_generalClearedPoly`, and `firstOrderTerm_mul_commonDenPoly_sq`: recursive
  common-denominator polynomial clearance for general arithmetic expressions with nested
  divisions, together with polynomial specialization identities recovering `toMvPoly`,
  `partialEPoly`, and `fracClearedPoly`.

## Source correspondence (`arXiv:2605.04232v1`)

* Section 4.3, Lemma 1 and Appendix B full proof:
  `opSplit_index_cases`, `partialE_div_left_mul_sq`, `partialE_div_right_mul_sq`,
  `partialE_div_last_mul_sq`, `fracClearedExpr`, `fracClearedExpr_isDivFree`,
  `fracClearedExpr_isConstDivFree`, `eval_fracClearedExpr`, `fracClearedPoly`,
  `toMvPoly_fracClearedExpr`, `eval_fracClearedPoly`, `eval_fracClearedPoly_of_isConstDivFree`,
  `firstOrderTerm_div_mul_sq`, and `firstOrderTerm_div_eq_div_sq`.
* Section 4.3, Remark 2: `commonNumPoly`, `commonDenPoly`, `generalClearedPoly`,
  `eval_commonDenPoly_ne_zero`, `eval_eq_commonNumPoly_div_commonDenPoly`,
  `eval_generalClearedPoly`, `firstOrderTerm_mul_commonDenPoly_sq`,
  `firstOrderTerm_eq_div_commonDenPoly_sq`, and `generalClearedPoly_div_eq_fracClearedPoly`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_04232

/-! ### 1. Denominator-Squared Clearance for Fractional Expressions `N(x) / Q(x)` -/

/-- Every operation index in `Fin (k₁ + k₂ + 1)` belongs to the left subexpression, the right
subexpression, or the root binary operation. -/
theorem opSplit_index_cases {k₁ k₂ : ℕ} (i : Fin (k₁ + k₂ + 1)) :
    (∃ j : Fin k₁, i = (j.castAdd k₂).castSucc) ∨
    (∃ j : Fin k₂, i = j.castSucc.natAdd k₁) ∨ i = Fin.last (k₁ + k₂) := by
  by_cases h₁ : i.1 < k₁
  · exact Or.inl ⟨⟨i.1, h₁⟩, Fin.ext rfl⟩
  · by_cases h₂ : i.1 < k₁ + k₂
    · refine Or.inr (Or.inl ⟨⟨i.1 - k₁, by omega⟩, Fin.ext ?_⟩)
      simp only [Fin.val_natAdd, Fin.val_castSucc]; omega
    · refine Or.inr (Or.inr (Fin.ext ?_))
      have hi := i.isLt; simp only [Fin.val_last]; omega

/-- Multiplying the sensitivity of `div N Q` with respect to a numerator operation error by
`Q.eval x ^ 2` clears the denominator to `N.partialE x j * Q.eval x`. -/
theorem partialE_div_left_mul_sq {m : ℕ} (N : ArithExpr m) {Q : ArithExpr m} {x : Fin m → ℝ}
    (hQx : Q.eval x ≠ 0) (j : Fin N.opCount) :
    (ArithExpr.div N Q).partialE x (j.castAdd Q.opCount).castSucc * (Q.eval x) ^ 2 =
      N.partialE x j * Q.eval x := by
  rw [ArithExpr.partialE_div_left]; field_simp [hQx]

/-- Multiplying the sensitivity of `div N Q` with respect to a denominator operation error by
`Q.eval x ^ 2` clears the squared denominator to `-(N.eval x * Q.partialE x j)`. -/
theorem partialE_div_right_mul_sq {m : ℕ} (N : ArithExpr m) {Q : ArithExpr m} {x : Fin m → ℝ}
    (hQx : Q.eval x ≠ 0) (j : Fin Q.opCount) :
    (ArithExpr.div N Q).partialE x (j.castSucc.natAdd N.opCount) * (Q.eval x) ^ 2 =
      -(N.eval x * Q.partialE x j) := by
  rw [ArithExpr.partialE_div_right]; field_simp [hQx]

/-- Multiplying the sensitivity of `div N Q` with respect to the outermost division error by
`Q.eval x ^ 2` clears the denominator to `N.eval x * Q.eval x`. -/
theorem partialE_div_last_mul_sq {m : ℕ} (N : ArithExpr m) {Q : ArithExpr m} {x : Fin m → ℝ}
    (hQx : Q.eval x ≠ 0) :
    (ArithExpr.div N Q).partialE x (Fin.last (N.opCount + Q.opCount)) * (Q.eval x) ^ 2 =
      N.eval x * Q.eval x := by
  rw [ArithExpr.partialE_div_last]; field_simp [hQx]

/-- Syntactic arithmetic expression representing the cleared sensitivity
`∂f̃/∂e_i(x, 0, 0) * Q(x) ^ 2` of the fractional expression `N(x) / Q(x)` across numerator,
denominator, and outermost-division error indices. -/
def fracClearedExpr {m : ℕ} (N Q : ArithExpr m) :
    Fin (ArithExpr.div N Q).opCount → ArithExpr m :=
  opSplit (fun j ↦ .mul (N.partialEExpr j) Q)
    (fun j ↦ .sub (.const 0) (.mul N (Q.partialEExpr j))) (.mul N Q)

/-- Definitional characterization of `fracClearedExpr` via `opSplit`. -/
theorem fracClearedExpr_def {m : ℕ} (N Q : ArithExpr m) :
    fracClearedExpr N Q = opSplit (fun j ↦ .mul (N.partialEExpr j) Q)
      (fun j ↦ .sub (.const 0) (.mul N (Q.partialEExpr j))) (.mul N Q) := by rfl

/-- Left-branch reduction of `fracClearedExpr` for error indices in the numerator `N`. -/
@[simp, grind =] theorem fracClearedExpr_left {m : ℕ} (N Q : ArithExpr m) (j : Fin N.opCount) :
    fracClearedExpr N Q (j.castAdd Q.opCount).castSucc = .mul (N.partialEExpr j) Q := by
  simp [fracClearedExpr]

/-- Right-branch reduction of `fracClearedExpr` for error indices in the denominator `Q`. -/
@[simp, grind =] theorem fracClearedExpr_right {m : ℕ} (N Q : ArithExpr m) (j : Fin Q.opCount) :
    fracClearedExpr N Q (j.castSucc.natAdd N.opCount) =
      .sub (.const 0) (.mul N (Q.partialEExpr j)) := by simp [fracClearedExpr]

/-- Root-branch reduction of `fracClearedExpr` for the outermost division error index. -/
@[simp, grind =] theorem fracClearedExpr_last {m : ℕ} (N Q : ArithExpr m) :
    fracClearedExpr N Q (Fin.last (N.opCount + Q.opCount)) = .mul N Q := by simp [fracClearedExpr]

/-- If both `N` and `Q` are division-free, every cleared sensitivity expression
`fracClearedExpr N Q i` is division-free. -/
theorem fracClearedExpr_isDivFree {m : ℕ} {N Q : ArithExpr m}
    (hN : N.IsDivFree) (hQ : Q.IsDivFree) (i : Fin (ArithExpr.div N Q).opCount) :
    (fracClearedExpr N Q i).IsDivFree := by
  refine opSplit_pred ArithExpr.IsDivFree _ _ _ (fun j ↦ ?_) (fun j ↦ ?_)
    ((ArithExpr.isDivFree_mul _ _).mpr ⟨hN, hQ⟩) i
  · exact (ArithExpr.isDivFree_mul _ _).mpr ⟨ArithExpr.partialEExpr_isDivFree hN j, hQ⟩
  · exact (ArithExpr.isDivFree_sub _ _).mpr ⟨ArithExpr.isDivFree_const 0,
      (ArithExpr.isDivFree_mul _ _).mpr ⟨hN, ArithExpr.partialEExpr_isDivFree hQ j⟩⟩

/-- If every division in `N` and `Q` has a constant denominator, every cleared sensitivity
expression `fracClearedExpr N Q i` also has only constant denominators. -/
theorem fracClearedExpr_isConstDivFree {m : ℕ} {N Q : ArithExpr m}
    (hN : N.IsConstDivFree) (hQ : Q.IsConstDivFree) (i : Fin (ArithExpr.div N Q).opCount) :
    (fracClearedExpr N Q i).IsConstDivFree := by
  refine opSplit_pred ArithExpr.IsConstDivFree _ _ _ (fun j ↦ ?_) (fun j ↦ ?_)
    ((ArithExpr.isConstDivFree_mul _ _).mpr ⟨hN, hQ⟩) i
  · exact (ArithExpr.isConstDivFree_mul _ _).mpr ⟨ArithExpr.partialEExpr_isConstDivFree hN j, hQ⟩
  · exact (ArithExpr.isConstDivFree_sub _ _).mpr ⟨ArithExpr.isConstDivFree_const 0,
      (ArithExpr.isConstDivFree_mul _ _).mpr ⟨hN, ArithExpr.partialEExpr_isConstDivFree hQ j⟩⟩

/-- Evaluating `fracClearedExpr N Q i` at any `x` with `Q.eval x ≠ 0` yields the cleared
sensitivity `(ArithExpr.div N Q).partialE x i * (Q.eval x) ^ 2`. -/
theorem eval_fracClearedExpr {m : ℕ} (N : ArithExpr m) {Q : ArithExpr m} {x : Fin m → ℝ}
    (hQx : Q.eval x ≠ 0) (i : Fin (ArithExpr.div N Q).opCount) :
    (fracClearedExpr N Q i).eval x = (ArithExpr.div N Q).partialE x i * (Q.eval x) ^ 2 := by
  rcases opSplit_index_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl
  · rw [fracClearedExpr_left, ArithExpr.eval_mul, ArithExpr.eval_partialEExpr,
      partialE_div_left_mul_sq N hQx]
  · rw [fracClearedExpr_right, ArithExpr.eval_sub, ArithExpr.eval_const, ArithExpr.eval_mul,
      ArithExpr.eval_partialEExpr, zero_sub, partialE_div_right_mul_sq N hQx]
  · rw [fracClearedExpr_last, ArithExpr.eval_mul, partialE_div_last_mul_sq N hQx]

/-- Canonical multivariate polynomial representation of the cleared sensitivity
`∂f̃/∂e_i(x, 0, 0) * Q(x) ^ 2` for a fractional expression `N(x) / Q(x)`. -/
def fracClearedPoly {m : ℕ} (N Q : ArithExpr m) :
    Fin (ArithExpr.div N Q).opCount → MvPolynomial (Fin m) ℝ :=
  opSplit (fun j ↦ N.partialEPoly j * Q.toMvPoly) (fun j ↦ -(N.toMvPoly * Q.partialEPoly j))
    (N.toMvPoly * Q.toMvPoly)

/-- Definitional characterization of `fracClearedPoly` via `opSplit`. -/
theorem fracClearedPoly_def {m : ℕ} (N Q : ArithExpr m) :
    fracClearedPoly N Q = opSplit (fun j ↦ N.partialEPoly j * Q.toMvPoly)
      (fun j ↦ -(N.toMvPoly * Q.partialEPoly j)) (N.toMvPoly * Q.toMvPoly) := by rfl

/-- Left-branch reduction of `fracClearedPoly` for error indices in the numerator `N`. -/
@[simp, grind =] theorem fracClearedPoly_left {m : ℕ} (N Q : ArithExpr m) (j : Fin N.opCount) :
    fracClearedPoly N Q (j.castAdd Q.opCount).castSucc = N.partialEPoly j * Q.toMvPoly := by
  simp [fracClearedPoly]

/-- Right-branch reduction of `fracClearedPoly` for error indices in the denominator `Q`. -/
@[simp, grind =] theorem fracClearedPoly_right {m : ℕ} (N Q : ArithExpr m) (j : Fin Q.opCount) :
    fracClearedPoly N Q (j.castSucc.natAdd N.opCount) = -(N.toMvPoly * Q.partialEPoly j) := by
  simp [fracClearedPoly]

/-- Root-branch reduction of `fracClearedPoly` for the outermost division error index. -/
@[simp, grind =] theorem fracClearedPoly_last {m : ℕ} (N Q : ArithExpr m) :
    fracClearedPoly N Q (Fin.last (N.opCount + Q.opCount)) = N.toMvPoly * Q.toMvPoly := by
  simp [fracClearedPoly]

/-- Converting the syntactic cleared expression `fracClearedExpr N Q i` via `ArithExpr.toMvPoly`
yields `fracClearedPoly N Q i` identically. -/
@[simp, grind =] theorem toMvPoly_fracClearedExpr {m : ℕ} (N Q : ArithExpr m)
    (i : Fin (ArithExpr.div N Q).opCount) :
    (fracClearedExpr N Q i).toMvPoly = fracClearedPoly N Q i := by
  rcases opSplit_index_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl <;>
    simp [ArithExpr.partialEPoly_def]

/-- Polynomial clearance identity for fractional expressions `N(x) / Q(x)` whose numerator and
denominator contain only constant-denominator divisions. -/
theorem eval_fracClearedPoly_of_isConstDivFree {m : ℕ} {N Q : ArithExpr m} {x : Fin m → ℝ}
    (hN : N.IsConstDivFree) (hQ : Q.IsConstDivFree) (hQx : Q.eval x ≠ 0)
    (i : Fin (ArithExpr.div N Q).opCount) :
    MvPolynomial.eval x (fracClearedPoly N Q i) =
      (ArithExpr.div N Q).partialE x i * (Q.eval x) ^ 2 := by
  rw [← toMvPoly_fracClearedExpr,
    ArithExpr.eval_toMvPoly_of_isConstDivFree (fracClearedExpr_isConstDivFree hN hQ i),
    eval_fracClearedExpr N hQx]

/-- Polynomial clearance identity for fractional expressions `N(x) / Q(x)` with division-free
numerator and denominator: whenever `Q.eval x ≠ 0`, each cleared sensitivity
`(ArithExpr.div N Q).partialE x i * (Q.eval x) ^ 2` coincides with the polynomial evaluation
`MvPolynomial.eval x (fracClearedPoly N Q i)`. -/
theorem eval_fracClearedPoly {m : ℕ} {N Q : ArithExpr m} {x : Fin m → ℝ}
    (hN : N.IsDivFree) (hQ : Q.IsDivFree) (hQx : Q.eval x ≠ 0)
    (i : Fin (ArithExpr.div N Q).opCount) :
    MvPolynomial.eval x (fracClearedPoly N Q i) =
      (ArithExpr.div N Q).partialE x i * (Q.eval x) ^ 2 :=
  eval_fracClearedPoly_of_isConstDivFree hN.isConstDivFree hQ.isConstDivFree hQx i

/-- Scaling the first-order error functional of `N / Q` by `Q.eval x ^ 2` expresses every summand
via `fracClearedPoly` when `N` and `Q` have only constant denominators. -/
theorem firstOrderTerm_div_mul_sq_of_isConstDivFree {m : ℕ} {N Q : ArithExpr m} {x : Fin m → ℝ}
    (hN : N.IsConstDivFree) (hQ : Q.IsConstDivFree) (hQx : Q.eval x ≠ 0)
    (relErr : Fin (ArithExpr.div N Q).opCount → ℝ) :
    (ArithExpr.div N Q).firstOrderTerm x relErr * (Q.eval x) ^ 2 =
      ∑ i : Fin (ArithExpr.div N Q).opCount,
        |MvPolynomial.eval x (fracClearedPoly N Q i) * relErr i| := by
  rw [ArithExpr.firstOrderTerm_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    |(ArithExpr.div N Q).partialE x i * relErr i| * (Q.eval x) ^ 2
      = |(ArithExpr.div N Q).partialE x i * relErr i| * |(Q.eval x) ^ 2| := by
          rw [abs_of_nonneg (sq_nonneg (Q.eval x))]
    _ = |((ArithExpr.div N Q).partialE x i * (Q.eval x) ^ 2) * relErr i| := by
          rw [← abs_mul]; exact congrArg abs (by ring)
    _ = |MvPolynomial.eval x (fracClearedPoly N Q i) * relErr i| := by
          rw [eval_fracClearedPoly_of_isConstDivFree hN hQ hQx i]

/-- Scaling the first-order error functional of `N / Q` by `Q.eval x ^ 2` expresses every summand
via `fracClearedPoly` for division-free `N` and `Q`. -/
theorem firstOrderTerm_div_mul_sq {m : ℕ} {N Q : ArithExpr m} {x : Fin m → ℝ}
    (hN : N.IsDivFree) (hQ : Q.IsDivFree) (hQx : Q.eval x ≠ 0)
    (relErr : Fin (ArithExpr.div N Q).opCount → ℝ) :
    (ArithExpr.div N Q).firstOrderTerm x relErr * (Q.eval x) ^ 2 =
      ∑ i : Fin (ArithExpr.div N Q).opCount,
        |MvPolynomial.eval x (fracClearedPoly N Q i) * relErr i| :=
  firstOrderTerm_div_mul_sq_of_isConstDivFree hN.isConstDivFree hQ.isConstDivFree hQx relErr

/-- Quotient representation of `(ArithExpr.div N Q).firstOrderTerm` via `fracClearedPoly` when `N`
and `Q` have only constant denominators and `Q.eval x ≠ 0`. -/
theorem firstOrderTerm_div_eq_div_sq_of_isConstDivFree {m : ℕ} {N Q : ArithExpr m} {x : Fin m → ℝ}
    (hN : N.IsConstDivFree) (hQ : Q.IsConstDivFree) (hQx : Q.eval x ≠ 0)
    (relErr : Fin (ArithExpr.div N Q).opCount → ℝ) :
    (ArithExpr.div N Q).firstOrderTerm x relErr =
      (∑ i : Fin (ArithExpr.div N Q).opCount,
        |MvPolynomial.eval x (fracClearedPoly N Q i) * relErr i|) / (Q.eval x) ^ 2 := by
  have hsq_ne : (Q.eval x) ^ 2 ≠ 0 := pow_ne_zero 2 hQx
  rw [eq_div_iff hsq_ne]
  exact firstOrderTerm_div_mul_sq_of_isConstDivFree hN hQ hQx relErr

/-- Quotient representation of `(ArithExpr.div N Q).firstOrderTerm` via `fracClearedPoly` for
division-free `N` and `Q` with `Q.eval x ≠ 0`. -/
theorem firstOrderTerm_div_eq_div_sq {m : ℕ} {N Q : ArithExpr m} {x : Fin m → ℝ}
    (hN : N.IsDivFree) (hQ : Q.IsDivFree) (hQx : Q.eval x ≠ 0)
    (relErr : Fin (ArithExpr.div N Q).opCount → ℝ) :
    (ArithExpr.div N Q).firstOrderTerm x relErr =
      (∑ i : Fin (ArithExpr.div N Q).opCount,
        |MvPolynomial.eval x (fracClearedPoly N Q i) * relErr i|) / (Q.eval x) ^ 2 :=
  firstOrderTerm_div_eq_div_sq_of_isConstDivFree hN.isConstDivFree hQ.isConstDivFree hQx relErr

/-! ### 2. Common-Denominator Polynomial Clearance for General `ArithExpr` -/

mutual

/-- Recursive common-numerator polynomial `N_e(x)` of a general arithmetic expression `e` with
arbitrarily nested divisions, paired with `commonDenPoly e`. -/
def commonNumPoly {m : ℕ} : ArithExpr m → MvPolynomial (Fin m) ℝ
  | .var j => MvPolynomial.X j
  | .const c => MvPolynomial.C c
  | .add l r => commonNumPoly l * commonDenPoly r + commonNumPoly r * commonDenPoly l
  | .sub l r => commonNumPoly l * commonDenPoly r - commonNumPoly r * commonDenPoly l
  | .mul l r => commonNumPoly l * commonNumPoly r
  | .div l r => commonNumPoly l * commonDenPoly r

/-- Recursive common-denominator polynomial `D_e(x)` of a general arithmetic expression `e` with
arbitrarily nested divisions, paired with `commonNumPoly e`. -/
def commonDenPoly {m : ℕ} : ArithExpr m → MvPolynomial (Fin m) ℝ
  | .var _ => 1
  | .const _ => 1
  | .add l r => commonDenPoly l * commonDenPoly r
  | .sub l r => commonDenPoly l * commonDenPoly r
  | .mul l r => commonDenPoly l * commonDenPoly r
  | .div l r => commonDenPoly l * commonNumPoly r

end

/-- Definitional expansion of `commonNumPoly`. -/
theorem commonNumPoly_def {m : ℕ} (e : ArithExpr m) :
    commonNumPoly e = match e with
      | .var j => MvPolynomial.X j
      | .const c => MvPolynomial.C c
      | .add l r => commonNumPoly l * commonDenPoly r + commonNumPoly r * commonDenPoly l
      | .sub l r => commonNumPoly l * commonDenPoly r - commonNumPoly r * commonDenPoly l
      | .mul l r => commonNumPoly l * commonNumPoly r
      | .div l r => commonNumPoly l * commonDenPoly r := by
  cases e <;> simp [commonNumPoly]

/-- Definitional expansion of `commonDenPoly`. -/
theorem commonDenPoly_def {m : ℕ} (e : ArithExpr m) :
    commonDenPoly e = match e with
      | .var _ => 1
      | .const _ => 1
      | .add l r => commonDenPoly l * commonDenPoly r
      | .sub l r => commonDenPoly l * commonDenPoly r
      | .mul l r => commonDenPoly l * commonDenPoly r
      | .div l r => commonDenPoly l * commonNumPoly r := by
  cases e <;> simp [commonDenPoly]

@[simp, grind =] theorem commonNumPoly_var {m : ℕ} (j : Fin m) :
    commonNumPoly (.var j) = MvPolynomial.X j := by simp [commonNumPoly]
@[simp, grind =] theorem commonNumPoly_const {m : ℕ} (c : ℝ) :
    commonNumPoly (.const (m := m) c) = MvPolynomial.C c := by simp [commonNumPoly]
@[simp, grind =] theorem commonNumPoly_add {m : ℕ} (l r : ArithExpr m) :
    commonNumPoly (.add l r) =
      commonNumPoly l * commonDenPoly r + commonNumPoly r * commonDenPoly l := by
  simp [commonNumPoly]
@[simp, grind =] theorem commonNumPoly_sub {m : ℕ} (l r : ArithExpr m) :
    commonNumPoly (.sub l r) =
      commonNumPoly l * commonDenPoly r - commonNumPoly r * commonDenPoly l := by
  simp [commonNumPoly]
@[simp, grind =] theorem commonNumPoly_mul {m : ℕ} (l r : ArithExpr m) :
    commonNumPoly (.mul l r) = commonNumPoly l * commonNumPoly r := by simp [commonNumPoly]
@[simp, grind =] theorem commonNumPoly_div {m : ℕ} (l r : ArithExpr m) :
    commonNumPoly (.div l r) = commonNumPoly l * commonDenPoly r := by simp [commonNumPoly]

@[simp, grind =] theorem commonDenPoly_var {m : ℕ} (j : Fin m) :
    commonDenPoly (.var j) = 1 := by simp [commonDenPoly]
@[simp, grind =] theorem commonDenPoly_const {m : ℕ} (c : ℝ) :
    commonDenPoly (.const (m := m) c) = 1 := by simp [commonDenPoly]
@[simp, grind =] theorem commonDenPoly_add {m : ℕ} (l r : ArithExpr m) :
    commonDenPoly (.add l r) = commonDenPoly l * commonDenPoly r := by simp [commonDenPoly]
@[simp, grind =] theorem commonDenPoly_sub {m : ℕ} (l r : ArithExpr m) :
    commonDenPoly (.sub l r) = commonDenPoly l * commonDenPoly r := by simp [commonDenPoly]
@[simp, grind =] theorem commonDenPoly_mul {m : ℕ} (l r : ArithExpr m) :
    commonDenPoly (.mul l r) = commonDenPoly l * commonDenPoly r := by simp [commonDenPoly]
@[simp, grind =] theorem commonDenPoly_div {m : ℕ} (l r : ArithExpr m) :
    commonDenPoly (.div l r) = commonDenPoly l * commonNumPoly r := by simp [commonDenPoly]

/-- Recursive polynomial sensitivity `generalClearedPoly e i` representing
`∂f̃/∂e_i(x, 0, 0) * (commonDenPoly e)(x) ^ 2` for an arbitrary arithmetic expression `e` with
nested divisions. -/
def generalClearedPoly {m : ℕ} (e : ArithExpr m) : Fin e.opCount → MvPolynomial (Fin m) ℝ :=
  match e with
  | .var _ | .const _ => Fin.elim0
  | .add l r => opSplit (fun j ↦ generalClearedPoly l j * commonDenPoly r ^ 2)
      (fun j ↦ generalClearedPoly r j * commonDenPoly l ^ 2)
      ((commonNumPoly l * commonDenPoly r + commonNumPoly r * commonDenPoly l) *
        commonDenPoly l * commonDenPoly r)
  | .sub l r => opSplit (fun j ↦ generalClearedPoly l j * commonDenPoly r ^ 2)
      (fun j ↦ -(generalClearedPoly r j * commonDenPoly l ^ 2))
      ((commonNumPoly l * commonDenPoly r - commonNumPoly r * commonDenPoly l) *
        commonDenPoly l * commonDenPoly r)
  | .mul l r => opSplit (fun j ↦ generalClearedPoly l j * commonNumPoly r * commonDenPoly r)
      (fun j ↦ generalClearedPoly r j * commonNumPoly l * commonDenPoly l)
      (commonNumPoly l * commonNumPoly r * commonDenPoly l * commonDenPoly r)
  | .div l r => opSplit (fun j ↦ generalClearedPoly l j * commonDenPoly r * commonNumPoly r)
      (fun j ↦ -(commonNumPoly l * commonDenPoly l * generalClearedPoly r j))
      (commonNumPoly l * commonDenPoly l * commonDenPoly r * commonNumPoly r)

/-- Addition-node reduction of `generalClearedPoly`. -/
theorem generalClearedPoly_add {m : ℕ} (l r : ArithExpr m) :
    generalClearedPoly (.add l r) = opSplit
      (fun j ↦ generalClearedPoly l j * commonDenPoly r ^ 2)
      (fun j ↦ generalClearedPoly r j * commonDenPoly l ^ 2)
      ((commonNumPoly l * commonDenPoly r + commonNumPoly r * commonDenPoly l) *
        commonDenPoly l * commonDenPoly r) := by rfl

/-- Subtraction-node reduction of `generalClearedPoly`. -/
theorem generalClearedPoly_sub {m : ℕ} (l r : ArithExpr m) :
    generalClearedPoly (.sub l r) = opSplit
      (fun j ↦ generalClearedPoly l j * commonDenPoly r ^ 2)
      (fun j ↦ -(generalClearedPoly r j * commonDenPoly l ^ 2))
      ((commonNumPoly l * commonDenPoly r - commonNumPoly r * commonDenPoly l) *
        commonDenPoly l * commonDenPoly r) := by rfl

/-- Multiplication-node reduction of `generalClearedPoly`. -/
theorem generalClearedPoly_mul {m : ℕ} (l r : ArithExpr m) :
    generalClearedPoly (.mul l r) = opSplit
      (fun j ↦ generalClearedPoly l j * commonNumPoly r * commonDenPoly r)
      (fun j ↦ generalClearedPoly r j * commonNumPoly l * commonDenPoly l)
      (commonNumPoly l * commonNumPoly r * commonDenPoly l * commonDenPoly r) := by rfl

/-- Division-node reduction of `generalClearedPoly`. -/
theorem generalClearedPoly_div {m : ℕ} (l r : ArithExpr m) :
    generalClearedPoly (.div l r) = opSplit
      (fun j ↦ generalClearedPoly l j * commonDenPoly r * commonNumPoly r)
      (fun j ↦ -(commonNumPoly l * commonDenPoly l * generalClearedPoly r j))
      (commonNumPoly l * commonDenPoly l * commonDenPoly r * commonNumPoly r) := by rfl

private theorem eval_commonDenPoly_ne_zero_and_eval_eq {m : ℕ} {e : ArithExpr m} {x : Fin m → ℝ}
    (h : e.NonzeroDenomOn x 0 0) :
    MvPolynomial.eval x (commonDenPoly e) ≠ 0 ∧
      e.eval x =
        MvPolynomial.eval x (commonNumPoly e) / MvPolynomial.eval x (commonDenPoly e) := by
  induction e with
  | var _ | const _ => simp
  | add l r ihl ihr =>
      rw [ArithExpr.nonzeroDenomOn_add, leftSlice_zero, rightSlice_zero] at h
      rcases ihl h.1 with ⟨hDl, hl_eq⟩; rcases ihr h.2 with ⟨hDr, hr_eq⟩
      refine ⟨by simp [mul_ne_zero hDl hDr], ?_⟩
      simp only [ArithExpr.eval_add, hl_eq, hr_eq, commonNumPoly_add, commonDenPoly_add, map_add,
        map_mul]; field_simp [hDl, hDr]
  | sub l r ihl ihr =>
      rw [ArithExpr.nonzeroDenomOn_sub, leftSlice_zero, rightSlice_zero] at h
      rcases ihl h.1 with ⟨hDl, hl_eq⟩; rcases ihr h.2 with ⟨hDr, hr_eq⟩
      refine ⟨by simp [mul_ne_zero hDl hDr], ?_⟩
      simp only [ArithExpr.eval_sub, hl_eq, hr_eq, commonNumPoly_sub, commonDenPoly_sub, map_sub,
        map_mul]; field_simp [hDl, hDr]
  | mul l r ihl ihr =>
      rw [ArithExpr.nonzeroDenomOn_mul, leftSlice_zero, rightSlice_zero] at h
      rcases ihl h.1 with ⟨hDl, hl_eq⟩; rcases ihr h.2 with ⟨hDr, hr_eq⟩
      refine ⟨by simp [mul_ne_zero hDl hDr], ?_⟩
      simp only [ArithExpr.eval_mul, hl_eq, hr_eq, commonNumPoly_mul, commonDenPoly_mul, map_mul]
      field_simp [hDl, hDr]
  | div l r ihl ihr =>
      rw [ArithExpr.nonzeroDenomOn_div, leftSlice_zero, rightSlice_zero, ArithExpr.flModel_zero]
        at h
      rcases h with ⟨hl, hr, hr_ne⟩
      rcases ihl hl with ⟨hDl, hl_eq⟩; rcases ihr hr with ⟨hDr, hr_eq⟩
      have hNr : MvPolynomial.eval x (commonNumPoly r) ≠ 0 := fun hzero ↦
        hr_ne (by rw [hr_eq, hzero, zero_div])
      refine ⟨by simp [mul_ne_zero hDl hNr], ?_⟩
      simp only [ArithExpr.eval_div, hl_eq, hr_eq, commonNumPoly_div, commonDenPoly_div, map_mul]
      field_simp [hDl, hDr, hNr]

/-- Whenever `e` has non-vanishing denominators at zero error (`e.NonzeroDenomOn x 0 0`), its
common-denominator polynomial `commonDenPoly e` evaluates to a nonzero real at `x`. -/
theorem eval_commonDenPoly_ne_zero {m : ℕ} {e : ArithExpr m} {x : Fin m → ℝ}
    (h : e.NonzeroDenomOn x 0 0) : MvPolynomial.eval x (commonDenPoly e) ≠ 0 :=
  (eval_commonDenPoly_ne_zero_and_eval_eq h).1

/-- Whenever `e` has non-vanishing denominators at zero error (`e.NonzeroDenomOn x 0 0`), its
exact evaluation `e.eval x` equals the rational quotient of `commonNumPoly e` over
`commonDenPoly e`. -/
theorem eval_eq_commonNumPoly_div_commonDenPoly {m : ℕ} {e : ArithExpr m} {x : Fin m → ℝ}
    (h : e.NonzeroDenomOn x 0 0) :
    e.eval x = MvPolynomial.eval x (commonNumPoly e) / MvPolynomial.eval x (commonDenPoly e) :=
  (eval_commonDenPoly_ne_zero_and_eval_eq h).2

/-- Common-denominator polynomial clearance for general arithmetic expressions: whenever
`e.NonzeroDenomOn x 0 0`, multiplying any first-order sensitivity `e.partialE x i` by
`(MvPolynomial.eval x (commonDenPoly e)) ^ 2` equals the polynomial evaluation
`MvPolynomial.eval x (generalClearedPoly e i)`. -/
theorem eval_generalClearedPoly {m : ℕ} {e : ArithExpr m} {x : Fin m → ℝ}
    (h : e.NonzeroDenomOn x 0 0) (i : Fin e.opCount) :
    MvPolynomial.eval x (generalClearedPoly e i) =
      e.partialE x i * (MvPolynomial.eval x (commonDenPoly e)) ^ 2 := by
  induction e with
  | var _ | const _ => exact Fin.elim0 i
  | add l r ihl ihr =>
      rw [ArithExpr.nonzeroDenomOn_add, leftSlice_zero, rightSlice_zero] at h
      rcases eval_commonDenPoly_ne_zero_and_eval_eq h.1 with ⟨hDl, hl_eq⟩
      rcases eval_commonDenPoly_ne_zero_and_eval_eq h.2 with ⟨hDr, hr_eq⟩
      rcases opSplit_index_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl
      · simp only [generalClearedPoly_add, opSplit_left, map_mul, map_pow, ihl h.1 j,
          ArithExpr.partialE_add_left, commonDenPoly_add]; ring
      · simp only [generalClearedPoly_add, opSplit_right, map_mul, map_pow, ihr h.2 j,
          ArithExpr.partialE_add_right, commonDenPoly_add]; ring
      · simp only [generalClearedPoly_add, opSplit_last, map_mul, map_add,
          ArithExpr.partialE_add_last, hl_eq, hr_eq, commonDenPoly_add]; field_simp [hDl, hDr]
  | sub l r ihl ihr =>
      rw [ArithExpr.nonzeroDenomOn_sub, leftSlice_zero, rightSlice_zero] at h
      rcases eval_commonDenPoly_ne_zero_and_eval_eq h.1 with ⟨hDl, hl_eq⟩
      rcases eval_commonDenPoly_ne_zero_and_eval_eq h.2 with ⟨hDr, hr_eq⟩
      rcases opSplit_index_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl
      · simp only [generalClearedPoly_sub, opSplit_left, map_mul, map_pow, ihl h.1 j,
          ArithExpr.partialE_sub_left, commonDenPoly_sub]; ring
      · simp only [generalClearedPoly_sub, opSplit_right, map_neg, map_mul, map_pow, ihr h.2 j,
          ArithExpr.partialE_sub_right, commonDenPoly_sub]; ring
      · simp only [generalClearedPoly_sub, opSplit_last, map_mul, map_sub,
          ArithExpr.partialE_sub_last, hl_eq, hr_eq, commonDenPoly_sub]; field_simp [hDl, hDr]
  | mul l r ihl ihr =>
      rw [ArithExpr.nonzeroDenomOn_mul, leftSlice_zero, rightSlice_zero] at h
      rcases eval_commonDenPoly_ne_zero_and_eval_eq h.1 with ⟨hDl, hl_eq⟩
      rcases eval_commonDenPoly_ne_zero_and_eval_eq h.2 with ⟨hDr, hr_eq⟩
      rcases opSplit_index_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl
      · simp only [generalClearedPoly_mul, opSplit_left, map_mul, ihl h.1 j,
          ArithExpr.partialE_mul_left, hr_eq, commonDenPoly_mul]; field_simp [hDr]
      · simp only [generalClearedPoly_mul, opSplit_right, map_mul, ihr h.2 j,
          ArithExpr.partialE_mul_right, hl_eq, commonDenPoly_mul]; field_simp [hDl]
      · simp only [generalClearedPoly_mul, opSplit_last, map_mul,
          ArithExpr.partialE_mul_last, hl_eq, hr_eq, commonDenPoly_mul]; field_simp [hDl, hDr]
  | div l r ihl ihr =>
      rw [ArithExpr.nonzeroDenomOn_div, leftSlice_zero, rightSlice_zero, ArithExpr.flModel_zero]
        at h
      rcases h with ⟨hl, hr, hr_ne⟩
      rcases eval_commonDenPoly_ne_zero_and_eval_eq hl with ⟨hDl, hl_eq⟩
      rcases eval_commonDenPoly_ne_zero_and_eval_eq hr with ⟨hDr, hr_eq⟩
      have hNr : MvPolynomial.eval x (commonNumPoly r) ≠ 0 := fun hzero ↦
        hr_ne (by rw [hr_eq, hzero, zero_div])
      rcases opSplit_index_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl
      · simp only [generalClearedPoly_div, opSplit_left, map_mul, ihl hl j,
          ArithExpr.partialE_div_left, hr_eq, commonDenPoly_div]; field_simp [hDr, hNr]
      · simp only [generalClearedPoly_div, opSplit_right, map_neg, map_mul, ihr hr j,
          ArithExpr.partialE_div_right, hl_eq, hr_eq, commonDenPoly_div]
        field_simp [hDl, hDr, hNr]
      · simp only [generalClearedPoly_div, opSplit_last, map_mul,
          ArithExpr.partialE_div_last, hl_eq, hr_eq, commonDenPoly_div]
        field_simp [hDl, hDr, hNr]

/-- Scaling `e.firstOrderTerm x relErr` by `(MvPolynomial.eval x (commonDenPoly e)) ^ 2` expresses
every summand via the cleared sensitivity polynomials `generalClearedPoly e i`. -/
theorem firstOrderTerm_mul_commonDenPoly_sq {m : ℕ} {e : ArithExpr m} {x : Fin m → ℝ}
    (h : e.NonzeroDenomOn x 0 0) (relErr : Fin e.opCount → ℝ) :
    e.firstOrderTerm x relErr * (MvPolynomial.eval x (commonDenPoly e)) ^ 2 =
      ∑ i : Fin e.opCount, |MvPolynomial.eval x (generalClearedPoly e i) * relErr i| := by
  rw [ArithExpr.firstOrderTerm_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    |e.partialE x i * relErr i| * (MvPolynomial.eval x (commonDenPoly e)) ^ 2
      = |e.partialE x i * relErr i| * |(MvPolynomial.eval x (commonDenPoly e)) ^ 2| := by
          rw [abs_of_nonneg (sq_nonneg (MvPolynomial.eval x (commonDenPoly e)))]
    _ = |(e.partialE x i * (MvPolynomial.eval x (commonDenPoly e)) ^ 2) * relErr i| := by
          rw [← abs_mul]; exact congrArg abs (by ring)
    _ = |MvPolynomial.eval x (generalClearedPoly e i) * relErr i| := by
          rw [eval_generalClearedPoly h i]

/-- Quotient representation of `e.firstOrderTerm x relErr` via `generalClearedPoly` and
`(MvPolynomial.eval x (commonDenPoly e)) ^ 2` whenever `e.NonzeroDenomOn x 0 0`. -/
theorem firstOrderTerm_eq_div_commonDenPoly_sq {m : ℕ} {e : ArithExpr m} {x : Fin m → ℝ}
    (h : e.NonzeroDenomOn x 0 0) (relErr : Fin e.opCount → ℝ) :
    e.firstOrderTerm x relErr =
      (∑ i : Fin e.opCount, |MvPolynomial.eval x (generalClearedPoly e i) * relErr i|) /
        (MvPolynomial.eval x (commonDenPoly e)) ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 (eval_commonDenPoly_ne_zero h))]
  exact firstOrderTerm_mul_commonDenPoly_sq h relErr

/-! ### 3. Algebraic Specialization to Division-Free and Single-Quotient Expressions -/

/-- For a division-free expression `e`, the common-denominator polynomial `commonDenPoly e` is
identically `1`. -/
theorem commonDenPoly_eq_one_of_isDivFree {m : ℕ} {e : ArithExpr m} (he : e.IsDivFree) :
    commonDenPoly e = 1 := by
  induction e with
  | var _ | const _ => simp
  | add l r ihl ihr =>
      rcases (ArithExpr.isDivFree_add l r).mp he with ⟨hl, hr⟩; simp [ihl hl, ihr hr]
  | sub l r ihl ihr =>
      rcases (ArithExpr.isDivFree_sub l r).mp he with ⟨hl, hr⟩; simp [ihl hl, ihr hr]
  | mul l r ihl ihr =>
      rcases (ArithExpr.isDivFree_mul l r).mp he with ⟨hl, hr⟩; simp [ihl hl, ihr hr]
  | div l r => exact (ArithExpr.isDivFree_div l r he).elim

/-- For a division-free expression `e`, the common-numerator polynomial `commonNumPoly e` is
identically `e.toMvPoly`. -/
theorem commonNumPoly_eq_toMvPoly_of_isDivFree {m : ℕ} {e : ArithExpr m} (he : e.IsDivFree) :
    commonNumPoly e = e.toMvPoly := by
  induction e with
  | var _ | const _ => simp
  | add l r ihl ihr =>
      rcases (ArithExpr.isDivFree_add l r).mp he with ⟨hl, hr⟩
      simp [ihl hl, ihr hr, commonDenPoly_eq_one_of_isDivFree hl,
        commonDenPoly_eq_one_of_isDivFree hr]
  | sub l r ihl ihr =>
      rcases (ArithExpr.isDivFree_sub l r).mp he with ⟨hl, hr⟩
      simp [ihl hl, ihr hr, commonDenPoly_eq_one_of_isDivFree hl,
        commonDenPoly_eq_one_of_isDivFree hr]
  | mul l r ihl ihr =>
      rcases (ArithExpr.isDivFree_mul l r).mp he with ⟨hl, hr⟩; simp [ihl hl, ihr hr]
  | div l r => exact (ArithExpr.isDivFree_div l r he).elim

/-- For a division-free expression `e`, `generalClearedPoly e i` coincides as a polynomial with
`e.partialEPoly i`. -/
theorem generalClearedPoly_eq_partialEPoly_of_isDivFree {m : ℕ} {e : ArithExpr m}
    (he : e.IsDivFree) (i : Fin e.opCount) : generalClearedPoly e i = e.partialEPoly i := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [eval_generalClearedPoly (he.nonzeroDenomOn x 0 0) i,
    commonDenPoly_eq_one_of_isDivFree he, ArithExpr.eval_partialEPoly he x i]; simp

/-- For a fractional expression `div N Q` with division-free `N` and `Q`, the general
common-denominator cleared polynomial `generalClearedPoly (.div N Q) i` equals
`fracClearedPoly N Q i` identically in `MvPolynomial (Fin m) ℝ`. -/
theorem generalClearedPoly_div_eq_fracClearedPoly {m : ℕ} {N Q : ArithExpr m}
    (hN : N.IsDivFree) (hQ : Q.IsDivFree) (i : Fin (ArithExpr.div N Q).opCount) :
    generalClearedPoly (.div N Q) i = fracClearedPoly N Q i := by
  rcases opSplit_index_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl <;>
    simp [generalClearedPoly_div, generalClearedPoly_eq_partialEPoly_of_isDivFree hN,
      generalClearedPoly_eq_partialEPoly_of_isDivFree hQ, commonDenPoly_eq_one_of_isDivFree hN,
      commonDenPoly_eq_one_of_isDivFree hQ, commonNumPoly_eq_toMvPoly_of_isDivFree hN,
      commonNumPoly_eq_toMvPoly_of_isDivFree hQ]

end Papers.arxiv_2605_04232
