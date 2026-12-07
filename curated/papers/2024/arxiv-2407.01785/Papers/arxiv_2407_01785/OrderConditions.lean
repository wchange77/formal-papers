module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Calvo, J. I. Montijano, L. Rández,
   "Modified Singly-Runge–Kutta-TASE Methods for the Numerical Solution of Stiff Differential
   Equations", arXiv:2407.01785 (v1), https://arxiv.org/abs/2407.01785, DOI:
   https://doi.org/10.1007/s10915-025-02813-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01785.Defs

import Papers.arxiv_2407_01785.EquivalenceAndStability

/-!
# Algebraic Order Conditions and Order Barrier for Singly $W$-Methods and MSRKTASE Schemes

Algebraic order conditions for Steihaug–Wolfbrandt singly $W$-methods (Table 1), exact-Jacobian
($W = \partial f / \partial y$) Rosenbrock–Wanner reductions (Table 2), stage-wise
$\beta$-normalization and $\Gamma$-free underlying Runge–Kutta reduction, the nilpotency barrier
$(\Gamma - \alpha I)^r = 0$ ruling out algebraic order $r + 1$ when $\alpha \ne 0$, and the
explicit second-order discrepancy witness for row 2 of Table 2 (`arXiv:2407.01785v1`, Section 3).

## Main declarations

- `IsButcherOrderFour`: fourth-order classical Butcher tree conditions extending
  `ButcherTableau.IsOrderThree`.
- `SinglyWTableau.IsWOrderOne`, `SinglyWTableau.IsWOrderTwo`, `SinglyWTableau.IsWOrderThree`,
  `SinglyWTableau.IsWOrderFour`: all 21 cumulative algebraic $W$-method order conditions up to
  order 4 (Table 1) and their projections to `underlyingRKTableau`.
- `SinglyWTableau.IsRosenbrockOrderOne`, `SinglyWTableau.IsRosenbrockOrderTwo`,
  `SinglyWTableau.IsRosenbrockOrderThree`, `SinglyWTableau.IsRosenbrockOrderFour`: exact-Jacobian
  ($W = \partial f / \partial y$) Rosenbrock order conditions up to order 4 (Table 2) and reduction
  from Table 1.
- `ModifiedSinglyRKTaseTableau.normalizeBeta`,
  `ModifiedSinglyRKTaseTableau.normalizeBeta_isNormalizedBeta`,
  `ModifiedSinglyRKTaseTableau.normalizeBeta_toSinglyWTableau`,
  `ModifiedSinglyRKTaseTableau.normalizeBeta_stepNonauto`,
  `ModifiedSinglyRKTaseTableau.normalizeBeta_step`,
  `ModifiedSinglyRKTaseTableau.toSinglyWTableau_cHat_stageSubIndex`,
  `ModifiedSinglyRKTaseTableau.toSinglyWTableau_underlyingRKTableau_isOrderOne_iff`,
  `ModifiedSinglyRKTaseTableau.toSinglyWTableau_underlyingRKTableau_isOrderTwo_iff`,
  `ModifiedSinglyRKTaseTableau.toSinglyWTableau_underlyingRKTableau_isOrderThree_iff`,
  `ModifiedSinglyRKTaseTableau.toSinglyWTableau_underlyingRKTableau_isOrderFour_iff`:
  stage-wise $\beta$-normalization preserving one-step trajectories and the associated singly
  $W$-tableau, together with equivalence of $\Gamma$-free order conditions with the underlying
  Runge–Kutta tableau up to order 4.
- `lowerOnesMatrix_pow_eq_zero`, `ModifiedSinglyRKTaseTableau.gammaMat_sub_alpha_pow_eq_zero`,
  `ModifiedSinglyRKTaseTableau.gammaMat_sub_alpha_pow_mulVec_one_eq_zero`,
  `ModifiedSinglyRKTaseTableau.dotProduct_bHat_gammaMat_sub_alpha_pow_one`,
  `ModifiedSinglyRKTaseTableau.not_tallTree_order_succ_r`,
  `ModifiedSinglyRKTaseTableau.not_toSinglyWTableau_isWOrderOne_zero`,
  `ModifiedSinglyRKTaseTableau.not_toSinglyWTableau_isWOrderTwo_one`,
  `ModifiedSinglyRKTaseTableau.not_toSinglyWTableau_isWOrderThree_two`,
  `ModifiedSinglyRKTaseTableau.not_toSinglyWTableau_isWOrderFour_three`,
  `exists_alpha_zero_isWOrderTwo_one`: nilpotency of $L_r^r$ and $(\Gamma - \alpha I)^r$, algebraic
  impossibility of tall-tree order $r + 1$ when $\alpha \ne 0$, Table 1 corollaries for
  $r = 0, 1, 2, 3$, and sharpness at $\alpha = 0$.
- `srktaseTwoCounterexample`, `srktaseTwoCounterexample_isWellFormed`,
  `srktaseTwoCounterexample_isNormalizedBeta`, `srktaseTwoCounterexample_isWOrderTwo`,
  `srktaseTwoCounterexample_isRosenbrockOrderTwo`,
  `srktaseTwoCounterexample_not_literal_table2_cond`,
  `exists_msrktase_order_two_not_table2_literal_cond`: explicit well-formed normalized
  $(s = 2, r = 2)$ second-order MSRKTASE witness refuting the literal printed vector $c$ in place
  of $\mathbf{1}$ in the order-2 row of Table 2.

## Source correspondence

- `Modified-SINGLY_TASE.tex` (`arXiv:2407.01785v1`, Section 3):
  - `\label{table1}` (`lines 380–398`): `IsButcherOrderFour`, `SinglyWTableau.IsWOrderOne`,
    `SinglyWTableau.IsWOrderTwo`, `SinglyWTableau.IsWOrderThree`, `SinglyWTableau.IsWOrderFour`.
  - `\label{table2}` (`lines 399–420`): `SinglyWTableau.IsRosenbrockOrderOne`,
    `SinglyWTableau.IsRosenbrockOrderTwo`, `SinglyWTableau.IsRosenbrockOrderThree`,
    `SinglyWTableau.IsRosenbrockOrderFour`, `srktaseTwoCounterexample`,
    `exists_msrktase_order_two_not_table2_literal_cond`.
  - $\beta$-normalization and $\Gamma$-free Runge–Kutta reduction (`lines 422–426`):
    `ModifiedSinglyRKTaseTableau.normalizeBeta`,
    `ModifiedSinglyRKTaseTableau.toSinglyWTableau_cHat_stageSubIndex`,
    `ModifiedSinglyRKTaseTableau.dotProduct_toSinglyWTableau_bHat_one`,
    `ModifiedSinglyRKTaseTableau.dotProduct_toSinglyWTableau_bHat_cHat`,
    `ModifiedSinglyRKTaseTableau.dotProduct_toSinglyWTableau_bHat_cHat_pow`,
    `ModifiedSinglyRKTaseTableau.dotProduct_toSinglyWTableau_bHat_aHat_cHat`,
    `ModifiedSinglyRKTaseTableau.toSinglyWTableau_underlyingRKTableau_isOrderOne_iff`,
    `ModifiedSinglyRKTaseTableau.toSinglyWTableau_underlyingRKTableau_isOrderTwo_iff`,
    `ModifiedSinglyRKTaseTableau.toSinglyWTableau_underlyingRKTableau_isOrderThree_iff`,
    `ModifiedSinglyRKTaseTableau.toSinglyWTableau_underlyingRKTableau_isOrderFour_iff`.
  - Nilpotency of $L_r$ and algebraic order-$(r + 1)$ barrier (`lines 427–439`):
    `lowerOnesMatrix_pow_eq_zero`, `ModifiedSinglyRKTaseTableau.gammaMat_sub_alpha_pow_eq_zero`,
    `ModifiedSinglyRKTaseTableau.gammaMat_sub_alpha_pow_mulVec_one_eq_zero`,
    `ModifiedSinglyRKTaseTableau.dotProduct_bHat_gammaMat_sub_alpha_pow_one`,
    `ModifiedSinglyRKTaseTableau.not_tallTree_order_succ_r`.

## Formalization Notes

- In `arXiv:2407.01785v1`, Section 3, Table 2 (`\label{table2}`, line 410), the second-order
  Rosenbrock condition ($W = \partial f / \partial y$) is printed as
  $\hat b^T (\Gamma + \hat A) c = 1 / 2$ rather than $\hat b^T (\Gamma + \hat A) \mathbf{1} = 1 / 2$
  (equivalent under $\hat c = \hat A \mathbf{1}$ to $\hat b^T \hat c + \hat b^T \Gamma \mathbf{1}
  = 1 / 2$). `SinglyWTableau.IsRosenbrockOrderTwo` records the repaired condition
  $\hat b^T (\Gamma + \hat A) \mathbf{1} = 1 / 2$, while
  `exists_msrktase_order_two_not_table2_literal_cond` exhibits an explicit well-formed normalized
  $(s = 2, r = 2)$ second-order MSRKTASE scheme for which
  $\hat b^T (\Gamma + \hat A) \hat c = 0 \ne 1 / 2$.
- In the proof of the order-$(r + 1)$ barrier (`line 435`), expanding $(\Gamma - \alpha I)^r$ under
  $\hat b^T \mathbf{1} = 1$ and $\hat b^T \Gamma^k \mathbf{1} = 0$ ($1 \le k \le r$) yields
  $\hat b^T (\Gamma - \alpha I)^r \mathbf{1} = (-\alpha)^r$ rather than $\alpha^r$ for odd $r$
  (`ModifiedSinglyRKTaseTableau.dotProduct_bHat_gammaMat_sub_alpha_pow_one`,
  `exists_singlyW_order_two_odd_sign_ne`); both are nonzero under the standing $\alpha > 0$
  condition (`hα : M.alpha ≠ 0` in `ModifiedSinglyRKTaseTableau.not_tallTree_order_succ_r`, whose
  hypothesis sharpness at $\alpha = 0$ is recorded in `exists_alpha_zero_isWOrderTwo_one`).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2407_01785

open NumericalAnalysis

/-! ### 1. Classical Fourth-Order Butcher Conditions and Table 1 $W$-Method Conditions -/

section OrderFour
variable {s : ℕ}

/-- A Butcher tableau satisfies the classical order-4 conditions if `IsOrderThree` holds together
with the four fourth-order tree equations `∑ i, b_i c_i^3 = 1 / 4`,
`∑ i, ∑ j, b_i a_{ij} c_j c_i = 1 / 8`, `∑ i, ∑ j, b_i a_{ij} c_j^2 = 1 / 12`, and
`∑ i, ∑ j, ∑ k, b_i a_{ij} a_{jk} c_k = 1 / 24`. -/
def IsButcherOrderFour (T : ButcherTableau s) : Prop :=
  T.IsOrderThree ∧
    (∑ i : Fin s, T.weights i * T.nodes i ^ 3) = 1 / 4 ∧
    (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j * T.nodes i) = 1 / 8 ∧
    (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j ^ 2) = 1 / 12 ∧
    (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
      T.weights i * T.matrix i j * T.matrix j k * T.nodes k) = 1 / 24

lemma isButcherOrderFour_def (T : ButcherTableau s) :
    IsButcherOrderFour T =
      (T.IsOrderThree ∧
        (∑ i : Fin s, T.weights i * T.nodes i ^ 3) = 1 / 4 ∧
        (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j * T.nodes i) = 1 / 8 ∧
        (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j ^ 2) = 1 / 12 ∧
        (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
          T.weights i * T.matrix i j * T.matrix j k * T.nodes k) = 1 / 24) := rfl

@[simp, grind =] lemma isButcherOrderFour_iff {T : ButcherTableau s} :
    IsButcherOrderFour T ↔
      T.IsOrderThree ∧
        (∑ i : Fin s, T.weights i * T.nodes i ^ 3) = 1 / 4 ∧
        (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j * T.nodes i) = 1 / 8 ∧
        (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j ^ 2) = 1 / 12 ∧
        (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
          T.weights i * T.matrix i j * T.matrix j k * T.nodes k) = 1 / 24 := Iff.rfl

/-- Order-4 Butcher conditions imply the order-3 conditions. -/
theorem IsButcherOrderFour.isOrderThree {T : ButcherTableau s} (h : IsButcherOrderFour T) :
    T.IsOrderThree := h.1

/-- Order-4 Butcher conditions imply the order-2 conditions. -/
theorem IsButcherOrderFour.isOrderTwo {T : ButcherTableau s} (h : IsButcherOrderFour T) :
    T.IsOrderTwo := h.isOrderThree.isOrderTwo

/-- Order-4 Butcher conditions imply the order-1 condition. -/
theorem IsButcherOrderFour.isOrderOne {T : ButcherTableau s} (h : IsButcherOrderFour T) :
    T.IsOrderOne := h.isOrderThree.isOrderOne

end OrderFour

namespace SinglyWTableau

section Table1Algebraic
variable {sHat : ℕ}

/-- Algebraic order-1 condition `b̂ᵀ 1 = 1` for a singly $W$-method. -/
def IsWOrderOne (W : SinglyWTableau sHat) : Prop :=
  dotProduct W.bHat 1 = 1

lemma isWOrderOne_def (W : SinglyWTableau sHat) :
    W.IsWOrderOne = (dotProduct W.bHat 1 = 1) := rfl

@[simp, grind =] lemma isWOrderOne_iff {W : SinglyWTableau sHat} :
    W.IsWOrderOne ↔ dotProduct W.bHat 1 = 1 := Iff.rfl

/-- Cumulative algebraic order-2 conditions for a singly $W$-method:
`b̂ᵀ 1 = 1`, `b̂ᵀ ĉ = 1 / 2`, and `b̂ᵀ Γ 1 = 0`. -/
def IsWOrderTwo (W : SinglyWTableau sHat) : Prop :=
  W.IsWOrderOne ∧ dotProduct W.bHat W.cHat = 1 / 2 ∧ dotProduct W.bHat (W.gammaMat *ᵥ 1) = 0

lemma isWOrderTwo_def (W : SinglyWTableau sHat) :
    W.IsWOrderTwo =
      (W.IsWOrderOne ∧ dotProduct W.bHat W.cHat = 1 / 2 ∧
        dotProduct W.bHat (W.gammaMat *ᵥ 1) = 0) := rfl

@[simp, grind =] lemma isWOrderTwo_iff {W : SinglyWTableau sHat} :
    W.IsWOrderTwo ↔
      W.IsWOrderOne ∧ dotProduct W.bHat W.cHat = 1 / 2 ∧
        dotProduct W.bHat (W.gammaMat *ᵥ 1) = 0 := Iff.rfl

/-- Order-2 $W$-method conditions imply order-1 consistency. -/
theorem IsWOrderTwo.isWOrderOne {W : SinglyWTableau sHat} (h : W.IsWOrderTwo) : W.IsWOrderOne :=
  h.1

/-- Cumulative algebraic order-3 conditions for a singly $W$-method. -/
def IsWOrderThree (W : SinglyWTableau sHat) : Prop :=
  W.IsWOrderTwo ∧
    dotProduct W.bHat (W.cHat ^ 2) = 1 / 3 ∧
    dotProduct W.bHat (W.aHat *ᵥ W.cHat) = 1 / 6 ∧
    dotProduct W.bHat ((W.gammaMat ^ 2) *ᵥ 1) = 0 ∧
    dotProduct W.bHat ((W.aHat * W.gammaMat) *ᵥ 1) = 0 ∧
    dotProduct W.bHat ((W.gammaMat * W.aHat) *ᵥ 1) = 0

lemma isWOrderThree_def (W : SinglyWTableau sHat) :
    W.IsWOrderThree =
      (W.IsWOrderTwo ∧
        dotProduct W.bHat (W.cHat ^ 2) = 1 / 3 ∧
        dotProduct W.bHat (W.aHat *ᵥ W.cHat) = 1 / 6 ∧
        dotProduct W.bHat ((W.gammaMat ^ 2) *ᵥ 1) = 0 ∧
        dotProduct W.bHat ((W.aHat * W.gammaMat) *ᵥ 1) = 0 ∧
        dotProduct W.bHat ((W.gammaMat * W.aHat) *ᵥ 1) = 0) := rfl

@[simp, grind =] lemma isWOrderThree_iff {W : SinglyWTableau sHat} :
    W.IsWOrderThree ↔
      W.IsWOrderTwo ∧
        dotProduct W.bHat (W.cHat ^ 2) = 1 / 3 ∧
        dotProduct W.bHat (W.aHat *ᵥ W.cHat) = 1 / 6 ∧
        dotProduct W.bHat ((W.gammaMat ^ 2) *ᵥ 1) = 0 ∧
        dotProduct W.bHat ((W.aHat * W.gammaMat) *ᵥ 1) = 0 ∧
        dotProduct W.bHat ((W.gammaMat * W.aHat) *ᵥ 1) = 0 := Iff.rfl

/-- Order-3 $W$-method conditions imply order-2 conditions. -/
theorem IsWOrderThree.isWOrderTwo {W : SinglyWTableau sHat} (h : W.IsWOrderThree) :
    W.IsWOrderTwo := h.1

/-- Order-3 $W$-method conditions imply order-1 consistency. -/
theorem IsWOrderThree.isWOrderOne {W : SinglyWTableau sHat} (h : W.IsWOrderThree) :
    W.IsWOrderOne := h.1.1

/-- Cumulative algebraic order-4 conditions (all 21 tree equations) for a singly $W$-method. -/
def IsWOrderFour (W : SinglyWTableau sHat) : Prop :=
  W.IsWOrderThree ∧
    dotProduct W.bHat (W.cHat ^ 3) = 1 / 4 ∧
    dotProduct W.bHat ((W.aHat *ᵥ W.cHat) * W.cHat) = 1 / 8 ∧
    dotProduct W.bHat (W.aHat *ᵥ (W.cHat ^ 2)) = 1 / 12 ∧
    dotProduct W.bHat ((W.aHat ^ 2) *ᵥ W.cHat) = 1 / 24 ∧
    dotProduct W.bHat ((W.gammaMat ^ 3) *ᵥ 1) = 0 ∧
    dotProduct W.bHat ((W.aHat * W.gammaMat ^ 2) *ᵥ 1) = 0 ∧
    dotProduct W.bHat ((W.gammaMat * W.aHat * W.gammaMat) *ᵥ 1) = 0 ∧
    dotProduct W.bHat ((W.gammaMat ^ 2 * W.aHat) *ᵥ 1) = 0 ∧
    dotProduct W.bHat ((W.aHat ^ 2 * W.gammaMat) *ᵥ 1) = 0 ∧
    dotProduct W.bHat ((W.aHat * W.gammaMat * W.aHat) *ᵥ 1) = 0 ∧
    dotProduct W.bHat ((W.gammaMat * W.aHat ^ 2) *ᵥ 1) = 0 ∧
    dotProduct W.bHat (W.gammaMat *ᵥ (W.cHat ^ 2)) = 0 ∧
    dotProduct W.bHat (((W.aHat * W.gammaMat) *ᵥ 1) * W.cHat) = 0

lemma isWOrderFour_def (W : SinglyWTableau sHat) :
    W.IsWOrderFour =
      (W.IsWOrderThree ∧
        dotProduct W.bHat (W.cHat ^ 3) = 1 / 4 ∧
        dotProduct W.bHat ((W.aHat *ᵥ W.cHat) * W.cHat) = 1 / 8 ∧
        dotProduct W.bHat (W.aHat *ᵥ (W.cHat ^ 2)) = 1 / 12 ∧
        dotProduct W.bHat ((W.aHat ^ 2) *ᵥ W.cHat) = 1 / 24 ∧
        dotProduct W.bHat ((W.gammaMat ^ 3) *ᵥ 1) = 0 ∧
        dotProduct W.bHat ((W.aHat * W.gammaMat ^ 2) *ᵥ 1) = 0 ∧
        dotProduct W.bHat ((W.gammaMat * W.aHat * W.gammaMat) *ᵥ 1) = 0 ∧
        dotProduct W.bHat ((W.gammaMat ^ 2 * W.aHat) *ᵥ 1) = 0 ∧
        dotProduct W.bHat ((W.aHat ^ 2 * W.gammaMat) *ᵥ 1) = 0 ∧
        dotProduct W.bHat ((W.aHat * W.gammaMat * W.aHat) *ᵥ 1) = 0 ∧
        dotProduct W.bHat ((W.gammaMat * W.aHat ^ 2) *ᵥ 1) = 0 ∧
        dotProduct W.bHat (W.gammaMat *ᵥ (W.cHat ^ 2)) = 0 ∧
        dotProduct W.bHat (((W.aHat * W.gammaMat) *ᵥ 1) * W.cHat) = 0) := rfl

@[simp, grind =] lemma isWOrderFour_iff {W : SinglyWTableau sHat} :
    W.IsWOrderFour ↔
      W.IsWOrderThree ∧
        dotProduct W.bHat (W.cHat ^ 3) = 1 / 4 ∧
        dotProduct W.bHat ((W.aHat *ᵥ W.cHat) * W.cHat) = 1 / 8 ∧
        dotProduct W.bHat (W.aHat *ᵥ (W.cHat ^ 2)) = 1 / 12 ∧
        dotProduct W.bHat ((W.aHat ^ 2) *ᵥ W.cHat) = 1 / 24 ∧
        dotProduct W.bHat ((W.gammaMat ^ 3) *ᵥ 1) = 0 ∧
        dotProduct W.bHat ((W.aHat * W.gammaMat ^ 2) *ᵥ 1) = 0 ∧
        dotProduct W.bHat ((W.gammaMat * W.aHat * W.gammaMat) *ᵥ 1) = 0 ∧
        dotProduct W.bHat ((W.gammaMat ^ 2 * W.aHat) *ᵥ 1) = 0 ∧
        dotProduct W.bHat ((W.aHat ^ 2 * W.gammaMat) *ᵥ 1) = 0 ∧
        dotProduct W.bHat ((W.aHat * W.gammaMat * W.aHat) *ᵥ 1) = 0 ∧
        dotProduct W.bHat ((W.gammaMat * W.aHat ^ 2) *ᵥ 1) = 0 ∧
        dotProduct W.bHat (W.gammaMat *ᵥ (W.cHat ^ 2)) = 0 ∧
        dotProduct W.bHat (((W.aHat * W.gammaMat) *ᵥ 1) * W.cHat) = 0 := Iff.rfl

/-- Order-4 $W$-method conditions imply order-3 conditions. -/
theorem IsWOrderFour.isWOrderThree {W : SinglyWTableau sHat} (h : W.IsWOrderFour) :
    W.IsWOrderThree := h.1

/-- Order-4 $W$-method conditions imply order-2 conditions. -/
theorem IsWOrderFour.isWOrderTwo {W : SinglyWTableau sHat} (h : W.IsWOrderFour) :
    W.IsWOrderTwo := h.1.1

/-- Order-4 $W$-method conditions imply order-1 consistency. -/
theorem IsWOrderFour.isWOrderOne {W : SinglyWTableau sHat} (h : W.IsWOrderFour) :
    W.IsWOrderOne := h.1.1.1

/-- An order-1 singly $W$-method has an order-1 underlying Runge–Kutta tableau `(Â, b̂, ĉ)`. -/
theorem IsWOrderOne.underlyingRKTableau_isOrderOne {W : SinglyWTableau sHat}
    (h : W.IsWOrderOne) : W.underlyingRKTableau.IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff, underlyingRKTableau_weights]
  simpa [dotProduct] using isWOrderOne_iff.mp h

/-- An order-2 singly $W$-method has an order-2 underlying Runge–Kutta tableau `(Â, b̂, ĉ)`. -/
theorem IsWOrderTwo.underlyingRKTableau_isOrderTwo {W : SinglyWTableau sHat}
    (h : W.IsWOrderTwo) : W.underlyingRKTableau.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, underlyingRKTableau_weights, underlyingRKTableau_nodes]
  exact ⟨h.isWOrderOne.underlyingRKTableau_isOrderOne, h.2.1⟩

/-- An order-3 singly $W$-method has an order-3 underlying Runge–Kutta tableau `(Â, b̂, ĉ)`. -/
theorem IsWOrderThree.underlyingRKTableau_isOrderThree {W : SinglyWTableau sHat}
    (h : W.IsWOrderThree) : W.underlyingRKTableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, underlyingRKTableau_weights, underlyingRKTableau_nodes,
    underlyingRKTableau_matrix]
  refine ⟨h.isWOrderTwo.underlyingRKTableau_isOrderTwo, ?_, ?_⟩
  · simpa [dotProduct] using h.2.1
  · simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using h.2.2.1

/-- An order-4 singly $W$-method has an order-4 underlying Runge–Kutta tableau `(Â, b̂, ĉ)`. -/
theorem IsWOrderFour.underlyingRKTableau_isOrderFour {W : SinglyWTableau sHat}
    (h : W.IsWOrderFour) : IsButcherOrderFour W.underlyingRKTableau := by
  rw [isButcherOrderFour_iff, underlyingRKTableau_weights, underlyingRKTableau_nodes,
    underlyingRKTableau_matrix]
  refine ⟨h.isWOrderThree.underlyingRKTableau_isOrderThree, ?_, ?_, ?_, ?_⟩
  · simpa [dotProduct] using h.2.1
  · have hmix := h.2.2.1
    simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, mul_assoc] using hmix
  · simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using h.2.2.2.1
  · have hch := h.2.2.2.2.1
    rw [sq, ← Matrix.mulVec_mulVec] at hch
    have hsum : dotProduct W.bHat (W.aHat *ᵥ (W.aHat *ᵥ W.cHat)) =
        ∑ i : Fin sHat, ∑ j : Fin sHat, ∑ k : Fin sHat,
          W.bHat i * W.aHat i j * W.aHat j k * W.cHat k := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    exact hsum ▸ hch

end Table1Algebraic

/-! ### 2. Table 2 Rosenbrock ($W = \partial f / \partial y$) Order Conditions and Reduction -/

section Table2Rosenbrock
variable {sHat : ℕ}

/-- Exact-Jacobian Rosenbrock order-1 condition `b̂ᵀ 1 = 1`. -/
def IsRosenbrockOrderOne (W : SinglyWTableau sHat) : Prop :=
  dotProduct W.bHat 1 = 1

lemma isRosenbrockOrderOne_def (W : SinglyWTableau sHat) :
    W.IsRosenbrockOrderOne = (dotProduct W.bHat 1 = 1) := rfl

@[simp, grind =] lemma isRosenbrockOrderOne_iff {W : SinglyWTableau sHat} :
    W.IsRosenbrockOrderOne ↔ dotProduct W.bHat 1 = 1 := Iff.rfl

/-- Exact-Jacobian Rosenbrock order-2 conditions:
`b̂ᵀ 1 = 1` and `b̂ᵀ (Γ + Â) 1 = 1 / 2`. -/
def IsRosenbrockOrderTwo (W : SinglyWTableau sHat) : Prop :=
  W.IsRosenbrockOrderOne ∧ dotProduct W.bHat ((W.gammaMat + W.aHat) *ᵥ 1) = 1 / 2

lemma isRosenbrockOrderTwo_def (W : SinglyWTableau sHat) :
    W.IsRosenbrockOrderTwo =
      (W.IsRosenbrockOrderOne ∧ dotProduct W.bHat ((W.gammaMat + W.aHat) *ᵥ 1) = 1 / 2) := rfl

@[simp, grind =] lemma isRosenbrockOrderTwo_iff {W : SinglyWTableau sHat} :
    W.IsRosenbrockOrderTwo ↔
      W.IsRosenbrockOrderOne ∧ dotProduct W.bHat ((W.gammaMat + W.aHat) *ᵥ 1) = 1 / 2 := Iff.rfl

/-- Rosenbrock order-2 conditions imply order-1 consistency. -/
theorem IsRosenbrockOrderTwo.isRosenbrockOrderOne {W : SinglyWTableau sHat}
    (h : W.IsRosenbrockOrderTwo) : W.IsRosenbrockOrderOne := h.1

/-- Exact-Jacobian Rosenbrock order-3 conditions:
`IsRosenbrockOrderTwo`, `b̂ᵀ ĉ^2 = 1 / 3`, and `b̂ᵀ (Γ + Â)^2 1 = 1 / 6`. -/
def IsRosenbrockOrderThree (W : SinglyWTableau sHat) : Prop :=
  W.IsRosenbrockOrderTwo ∧
    dotProduct W.bHat (W.cHat ^ 2) = 1 / 3 ∧
    dotProduct W.bHat (((W.gammaMat + W.aHat) ^ 2) *ᵥ 1) = 1 / 6

lemma isRosenbrockOrderThree_def (W : SinglyWTableau sHat) :
    W.IsRosenbrockOrderThree =
      (W.IsRosenbrockOrderTwo ∧
        dotProduct W.bHat (W.cHat ^ 2) = 1 / 3 ∧
        dotProduct W.bHat (((W.gammaMat + W.aHat) ^ 2) *ᵥ 1) = 1 / 6) := rfl

@[simp, grind =] lemma isRosenbrockOrderThree_iff {W : SinglyWTableau sHat} :
    W.IsRosenbrockOrderThree ↔
      W.IsRosenbrockOrderTwo ∧
        dotProduct W.bHat (W.cHat ^ 2) = 1 / 3 ∧
        dotProduct W.bHat (((W.gammaMat + W.aHat) ^ 2) *ᵥ 1) = 1 / 6 := Iff.rfl

/-- Rosenbrock order-3 conditions imply order-2 conditions. -/
theorem IsRosenbrockOrderThree.isRosenbrockOrderTwo {W : SinglyWTableau sHat}
    (h : W.IsRosenbrockOrderThree) : W.IsRosenbrockOrderTwo := h.1

/-- Rosenbrock order-3 conditions imply order-1 consistency. -/
theorem IsRosenbrockOrderThree.isRosenbrockOrderOne {W : SinglyWTableau sHat}
    (h : W.IsRosenbrockOrderThree) : W.IsRosenbrockOrderOne := h.1.1

/-- Exact-Jacobian Rosenbrock order-4 conditions. -/
def IsRosenbrockOrderFour (W : SinglyWTableau sHat) : Prop :=
  W.IsRosenbrockOrderThree ∧
    dotProduct W.bHat (W.cHat ^ 3) = 1 / 4 ∧
    dotProduct W.bHat (((W.aHat * (W.gammaMat + W.aHat)) *ᵥ 1) * W.cHat) = 1 / 8 ∧
    dotProduct W.bHat ((W.gammaMat + W.aHat) *ᵥ (W.cHat ^ 2)) = 1 / 12 ∧
    dotProduct W.bHat (((W.gammaMat + W.aHat) ^ 3) *ᵥ 1) = 1 / 24

lemma isRosenbrockOrderFour_def (W : SinglyWTableau sHat) :
    W.IsRosenbrockOrderFour =
      (W.IsRosenbrockOrderThree ∧
        dotProduct W.bHat (W.cHat ^ 3) = 1 / 4 ∧
        dotProduct W.bHat (((W.aHat * (W.gammaMat + W.aHat)) *ᵥ 1) * W.cHat) = 1 / 8 ∧
        dotProduct W.bHat ((W.gammaMat + W.aHat) *ᵥ (W.cHat ^ 2)) = 1 / 12 ∧
        dotProduct W.bHat (((W.gammaMat + W.aHat) ^ 3) *ᵥ 1) = 1 / 24) := rfl

@[simp, grind =] lemma isRosenbrockOrderFour_iff {W : SinglyWTableau sHat} :
    W.IsRosenbrockOrderFour ↔
      W.IsRosenbrockOrderThree ∧
        dotProduct W.bHat (W.cHat ^ 3) = 1 / 4 ∧
        dotProduct W.bHat (((W.aHat * (W.gammaMat + W.aHat)) *ᵥ 1) * W.cHat) = 1 / 8 ∧
        dotProduct W.bHat ((W.gammaMat + W.aHat) *ᵥ (W.cHat ^ 2)) = 1 / 12 ∧
        dotProduct W.bHat (((W.gammaMat + W.aHat) ^ 3) *ᵥ 1) = 1 / 24 := Iff.rfl

/-- Rosenbrock order-4 conditions imply order-3 conditions. -/
theorem IsRosenbrockOrderFour.isRosenbrockOrderThree {W : SinglyWTableau sHat}
    (h : W.IsRosenbrockOrderFour) : W.IsRosenbrockOrderThree := h.1

/-- Rosenbrock order-4 conditions imply order-2 conditions. -/
theorem IsRosenbrockOrderFour.isRosenbrockOrderTwo {W : SinglyWTableau sHat}
    (h : W.IsRosenbrockOrderFour) : W.IsRosenbrockOrderTwo := h.1.1

/-- Rosenbrock order-4 conditions imply order-1 consistency. -/
theorem IsRosenbrockOrderFour.isRosenbrockOrderOne {W : SinglyWTableau sHat}
    (h : W.IsRosenbrockOrderFour) : W.IsRosenbrockOrderOne := h.1.1.1

/-- For an explicit singly $W$-method, `ĉ = Â *ᵥ 1`. -/
theorem IsExplicitSinglyW.cHat_eq_aHat_mulVec_one {W : SinglyWTableau sHat}
    (hW : W.IsExplicitSinglyW) : W.cHat = W.aHat *ᵥ 1 := by
  ext i
  simpa [Matrix.mulVec, dotProduct] using (isExplicitSinglyW_iff.mp hW).2.2 i

/-- Algebraic $W$-order 1 implies exact-Jacobian Rosenbrock order 1. -/
theorem IsWOrderOne.isRosenbrockOrderOne {W : SinglyWTableau sHat} (h : W.IsWOrderOne) :
    W.IsRosenbrockOrderOne := h

/-- Under `ĉ = Â *ᵥ 1`, algebraic $W$-order 2 implies exact-Jacobian Rosenbrock order 2. -/
theorem IsWOrderTwo.isRosenbrockOrderTwo_of_cHat_eq {W : SinglyWTableau sHat}
    (h : W.IsWOrderTwo) (hc : W.cHat = W.aHat *ᵥ 1) : W.IsRosenbrockOrderTwo := by
  refine ⟨h.isWOrderOne.isRosenbrockOrderOne, ?_⟩
  rw [Matrix.add_mulVec, ← hc, dotProduct_add, h.2.2, h.2.1, zero_add]

/-- For an explicit singly $W$-method, algebraic $W$-order 2 implies Rosenbrock order 2. -/
theorem IsWOrderTwo.isRosenbrockOrderTwo {W : SinglyWTableau sHat}
    (hW : W.IsExplicitSinglyW) (h : W.IsWOrderTwo) : W.IsRosenbrockOrderTwo :=
  h.isRosenbrockOrderTwo_of_cHat_eq hW.cHat_eq_aHat_mulVec_one

/-- Under `ĉ = Â *ᵥ 1`, algebraic $W$-order 3 implies exact-Jacobian Rosenbrock order 3. -/
theorem IsWOrderThree.isRosenbrockOrderThree_of_cHat_eq {W : SinglyWTableau sHat}
    (h : W.IsWOrderThree) (hc : W.cHat = W.aHat *ᵥ 1) : W.IsRosenbrockOrderThree := by
  refine ⟨h.isWOrderTwo.isRosenbrockOrderTwo_of_cHat_eq hc, h.2.1, ?_⟩
  have hexp : (W.gammaMat + W.aHat) ^ 2 =
      W.gammaMat ^ 2 + W.gammaMat * W.aHat + W.aHat * W.gammaMat + W.aHat * W.aHat := by
    noncomm_ring
  have ha2 : (W.aHat * W.aHat) *ᵥ (1 : Fin sHat → ℝ) = W.aHat *ᵥ W.cHat := by
    rw [← Matrix.mulVec_mulVec, ← hc]
  rw [hexp, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, ha2, dotProduct_add,
    dotProduct_add, dotProduct_add, h.2.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1, h.2.2.1]
  ring

/-- For an explicit singly $W$-method, algebraic $W$-order 3 implies Rosenbrock order 3. -/
theorem IsWOrderThree.isRosenbrockOrderThree {W : SinglyWTableau sHat}
    (hW : W.IsExplicitSinglyW) (h : W.IsWOrderThree) : W.IsRosenbrockOrderThree :=
  h.isRosenbrockOrderThree_of_cHat_eq hW.cHat_eq_aHat_mulVec_one

/-- Under `ĉ = Â *ᵥ 1`, algebraic $W$-order 4 implies exact-Jacobian Rosenbrock order 4. -/
theorem IsWOrderFour.isRosenbrockOrderFour_of_cHat_eq {W : SinglyWTableau sHat}
    (h : W.IsWOrderFour) (hc : W.cHat = W.aHat *ᵥ 1) : W.IsRosenbrockOrderFour := by
  rcases h with ⟨h3, hc3, hmix, hac2, ha2c, hg3, hag2, hgag, hg2a, ha2g, haga, hga2, hgc2, hagc⟩
  refine ⟨h3.isRosenbrockOrderThree_of_cHat_eq hc, hc3, ?_, ?_, ?_⟩
  · have hvec : ((W.aHat * (W.gammaMat + W.aHat)) *ᵥ (1 : Fin sHat → ℝ)) * W.cHat =
        ((W.aHat * W.gammaMat) *ᵥ 1) * W.cHat + (W.aHat *ᵥ W.cHat) * W.cHat := by
      rw [mul_add, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hc,
        add_mul]
    rw [hvec, dotProduct_add, hagc, hmix, zero_add]
  · rw [Matrix.add_mulVec, dotProduct_add, hgc2, hac2, zero_add]
  · have hexp : (W.gammaMat + W.aHat) ^ 3 =
        W.gammaMat ^ 3 + W.aHat * W.gammaMat ^ 2 + W.gammaMat * W.aHat * W.gammaMat +
          W.gammaMat ^ 2 * W.aHat + W.aHat ^ 2 * W.gammaMat + W.aHat * W.gammaMat * W.aHat +
          W.gammaMat * W.aHat ^ 2 + W.aHat ^ 2 * W.aHat := by
      noncomm_ring
    have ha3 : (W.aHat ^ 2 * W.aHat) *ᵥ (1 : Fin sHat → ℝ) = (W.aHat ^ 2) *ᵥ W.cHat := by
      rw [← Matrix.mulVec_mulVec, ← hc]
    rw [hexp]
    simp only [Matrix.add_mulVec, dotProduct_add, ha3, hg3, hag2, hgag, hg2a, ha2g, haga, hga2,
      ha2c]
    ring

/-- For an explicit singly $W$-method, algebraic $W$-order 4 implies Rosenbrock order 4. -/
theorem IsWOrderFour.isRosenbrockOrderFour {W : SinglyWTableau sHat}
    (hW : W.IsExplicitSinglyW) (h : W.IsWOrderFour) : W.IsRosenbrockOrderFour :=
  h.isRosenbrockOrderFour_of_cHat_eq hW.cHat_eq_aHat_mulVec_one

end Table2Rosenbrock

end SinglyWTableau

/-! ### 3. Stage-Wise $\beta$-Normalization and $\Gamma$-Free Runge–Kutta Reduction -/

namespace ModifiedSinglyRKTaseTableau

section BetaNormalization
variable {s r : ℕ}

/-- Stage-wise `β`-normalized MSRKTASE tableau obtained by dividing row `i` of `beta` by
`∑ l, M.beta i l` and absorbing the row sums into `rk.matrix` and `rk.weights`. -/
noncomputable def normalizeBeta (M : ModifiedSinglyRKTaseTableau s r) :
    ModifiedSinglyRKTaseTableau s r where
  rk := { matrix := Matrix.of fun i j ↦ M.rk.matrix i j * ∑ l : Fin r, M.beta j l
          weights := fun i ↦ M.rk.weights i * ∑ l : Fin r, M.beta i l
          nodes := M.rk.nodes }
  beta := Matrix.of fun i l ↦ M.beta i l / ∑ l' : Fin r, M.beta i l'
  alpha := M.alpha

lemma normalizeBeta_def (M : ModifiedSinglyRKTaseTableau s r) :
    M.normalizeBeta =
      { rk := { matrix := Matrix.of fun i j ↦ M.rk.matrix i j * ∑ l : Fin r, M.beta j l
                weights := fun i ↦ M.rk.weights i * ∑ l : Fin r, M.beta i l
                nodes := M.rk.nodes }
        beta := Matrix.of fun i l ↦ M.beta i l / ∑ l' : Fin r, M.beta i l'
        alpha := M.alpha } := rfl

@[simp, grind =] lemma normalizeBeta_rk_matrix_apply (M : ModifiedSinglyRKTaseTableau s r)
    (i j : Fin s) :
    M.normalizeBeta.rk.matrix i j = M.rk.matrix i j * ∑ l : Fin r, M.beta j l := rfl
@[simp, grind =] lemma normalizeBeta_rk_weights_apply (M : ModifiedSinglyRKTaseTableau s r)
    (i : Fin s) :
    M.normalizeBeta.rk.weights i = M.rk.weights i * ∑ l : Fin r, M.beta i l := rfl
@[simp, grind =] lemma normalizeBeta_rk_nodes (M : ModifiedSinglyRKTaseTableau s r) :
    M.normalizeBeta.rk.nodes = M.rk.nodes := rfl
@[simp, grind =] lemma normalizeBeta_beta_apply (M : ModifiedSinglyRKTaseTableau s r)
    (i : Fin s) (l : Fin r) :
    M.normalizeBeta.beta i l = M.beta i l / ∑ l' : Fin r, M.beta i l' := rfl
@[simp, grind =] lemma normalizeBeta_alpha (M : ModifiedSinglyRKTaseTableau s r) :
    M.normalizeBeta.alpha = M.alpha := rfl

/-- Stage-wise `β`-normalization preserves explicitness of the underlying Runge–Kutta tableau. -/
theorem normalizeBeta_rk_isExplicit {M : ModifiedSinglyRKTaseTableau s r}
    (hrk : M.rk.IsExplicit) : M.normalizeBeta.rk.IsExplicit := by
  rw [ButcherTableau.isExplicit_iff]; intro i j hij
  rw [normalizeBeta_rk_matrix_apply, ButcherTableau.isExplicit_iff.mp hrk i j hij, zero_mul]

/-- Whenever every stage `i` has nonzero `β`-sum `∑ l, M.beta i l ≠ 0`, `M.normalizeBeta`
satisfies `IsNormalizedBeta`. -/
theorem normalizeBeta_isNormalizedBeta {M : ModifiedSinglyRKTaseTableau s r}
    (hsum : ∀ i : Fin s, (∑ l : Fin r, M.beta i l) ≠ 0) :
    M.normalizeBeta.IsNormalizedBeta := by
  rw [isNormalizedBeta_iff]; intro i
  simp only [normalizeBeta_beta_apply, ← Finset.sum_div]; exact div_self (hsum i)

/-- Whenever every stage `i` has nonzero `β`-sum `∑ l, M.beta i l ≠ 0`, `M.normalizeBeta` induces
the exact same `(s * r)`-stage singly $W$-method tableau as `M`. -/
theorem normalizeBeta_toSinglyWTableau {M : ModifiedSinglyRKTaseTableau s r}
    (hsum : ∀ i : Fin s, (∑ l : Fin r, M.beta i l) ≠ 0) :
    M.normalizeBeta.toSinglyWTableau = M.toSinglyWTableau := by
  have haHat : M.normalizeBeta.toSinglyWTableau.aHat = M.toSinglyWTableau.aHat := by
    ext m n; rw [toSinglyWTableau_aHat_apply, toSinglyWTableau_aHat_apply]
    split_ifs with hlt
    · rw [normalizeBeta_rk_matrix_apply, normalizeBeta_beta_apply, mul_assoc,
        mul_div_cancel₀ _ (hsum (stageBlockIdx n))]
    · rfl
  ext m n
  · exact congrFun (congrFun haHat m) n
  · rw [toSinglyWTableau_lMat_apply, toSinglyWTableau_lMat_apply]
  · rw [toSinglyWTableau_bHat_apply, toSinglyWTableau_bHat_apply, normalizeBeta_rk_weights_apply,
      normalizeBeta_beta_apply, mul_assoc, mul_div_cancel₀ _ (hsum (stageBlockIdx m))]
  · rw [toSinglyWTableau_cHat_apply, toSinglyWTableau_cHat_apply, haHat]
  · rw [toSinglyWTableau_alpha, toSinglyWTableau_alpha, normalizeBeta_alpha]

section StepPreservation
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Rescaling identity `M.normalizeBeta.stageOperator i = (∑ l, M.beta i l)⁻¹ • M.stageOperator i`
for the `i`-th stage Singly-TASE operator. -/
theorem normalizeBeta_stageOperator (M : ModifiedSinglyRKTaseTableau s r) (i : Fin s)
    (WMat : Matrix n n ℝ) (h : ℝ) :
    M.normalizeBeta.stageOperator i WMat h =
      (∑ l : Fin r, M.beta i l)⁻¹ • M.stageOperator i WMat h := by
  rw [stageOperator_def, stageOperator_def, singlyTaseOperator_def, singlyTaseOperator_def,
    normalizeBeta_alpha, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [normalizeBeta_beta_apply, div_eq_inv_mul, mul_smul]

/-- Under `∀ i, ∑ l, M.beta i l ≠ 0`, each non-autonomous stage slope of `M.normalizeBeta` equals
`(∑ l, M.beta i l)⁻¹` times the corresponding stage slope of `M`. -/
theorem normalizeBeta_stagesNonauto {M : ModifiedSinglyRKTaseTableau s r}
    (hsum : ∀ i : Fin s, (∑ l : Fin r, M.beta i l) ≠ 0)
    (F : ℝ → (n → ℝ) → (n → ℝ)) (WMat : Matrix n n ℝ) (t₀ h : ℝ) (u₀ : n → ℝ) (i : Fin s) :
    M.normalizeBeta.stagesNonauto F WMat t₀ h u₀ i =
      (∑ l : Fin r, M.beta i l)⁻¹ • M.stagesNonauto F WMat t₀ h u₀ i := by
  suffices hrec : ∀ m : ℕ, ∀ i : Fin s, i.1 = m →
      M.normalizeBeta.stagesNonauto F WMat t₀ h u₀ i =
        (∑ l : Fin r, M.beta i l)⁻¹ • M.stagesNonauto F WMat t₀ h u₀ i from hrec i.1 i rfl
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro i hi
    rw [M.normalizeBeta.stagesNonauto_apply, M.stagesNonauto_apply,
      M.normalizeBeta_stageOperator, normalizeBeta_rk_nodes, Matrix.smul_mulVec]
    congr 2; congr 2; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j.1 < m := hi ▸ Fin.lt_def.mp (Finset.mem_filter.mp hj).2
    rw [ih j.1 hji j rfl, normalizeBeta_rk_matrix_apply, smul_smul, mul_assoc,
      mul_inv_cancel₀ (hsum j), mul_one]

/-- Stage-wise `β`-normalization preserves the non-autonomous one-step MSRKTASE update whenever
every stage `i` has nonzero `β`-sum `∑ l, M.beta i l ≠ 0`. -/
theorem normalizeBeta_stepNonauto {M : ModifiedSinglyRKTaseTableau s r}
    (hsum : ∀ i : Fin s, (∑ l : Fin r, M.beta i l) ≠ 0)
    (F : ℝ → (n → ℝ) → (n → ℝ)) (WMat : Matrix n n ℝ) (t₀ h : ℝ) (u₀ : n → ℝ) :
    M.normalizeBeta.stepNonauto F WMat t₀ h u₀ = M.stepNonauto F WMat t₀ h u₀ := by
  rw [M.normalizeBeta.stepNonauto_def, M.stepNonauto_def]; congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [M.normalizeBeta_stagesNonauto hsum, normalizeBeta_rk_weights_apply, smul_smul, mul_assoc,
    mul_inv_cancel₀ (hsum i), mul_one]

/-- Stage-wise `β`-normalization preserves the autonomous one-step MSRKTASE update whenever every
stage `i` has nonzero `β`-sum `∑ l, M.beta i l ≠ 0`. -/
theorem normalizeBeta_step {M : ModifiedSinglyRKTaseTableau s r}
    (hsum : ∀ i : Fin s, (∑ l : Fin r, M.beta i l) ≠ 0)
    (f : (n → ℝ) → (n → ℝ)) (WMat : Matrix n n ℝ) (h : ℝ) (y₀ : n → ℝ) :
    M.normalizeBeta.step f WMat h y₀ = M.step f WMat h y₀ := by
  rw [← M.normalizeBeta.toSinglyWTableau_step_eq, M.normalizeBeta_toSinglyWTableau hsum,
    M.toSinglyWTableau_step_eq]

end StepPreservation
end BetaNormalization

section GammaFreeReduction
variable {s r : ℕ}

private lemma dotProduct_bHat_of_stageSubIndex_eq {M : ModifiedSinglyRKTaseTableau s r}
    (hnorm : M.IsNormalizedBeta) {v : Fin (s * r) → ℝ} {w : Fin s → ℝ}
    (hv : ∀ i : Fin s, ∀ l : Fin r, v (stageSubIndex i l) = w i) :
    dotProduct M.toSinglyWTableau.bHat v = ∑ i : Fin s, M.rk.weights i * w i := by
  rw [dotProduct, sum_fin_mul_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm : ∀ l : Fin r,
      M.toSinglyWTableau.bHat (stageSubIndex i l) * v (stageSubIndex i l) =
        M.beta i l * (M.rk.weights i * w i) := fun l ↦ by
    rw [toSinglyWTableau_bHat_apply, stageBlockIdx_stageSubIndex, subStageIdx_stageSubIndex, hv i l]
    ring
  simp_rw [hterm, ← Finset.sum_mul, M.isNormalizedBeta_iff.mp hnorm i, one_mul]

private lemma aHat_mulVec_stageSubIndex_of_eq {M : ModifiedSinglyRKTaseTableau s r}
    (hrk : M.rk.IsExplicit) (hnorm : M.IsNormalizedBeta) {v : Fin (s * r) → ℝ} {w : Fin s → ℝ}
    (hv : ∀ j : Fin s, ∀ l : Fin r, v (stageSubIndex j l) = w j) (i : Fin s) (l : Fin r) :
    (M.toSinglyWTableau.aHat *ᵥ v) (stageSubIndex i l) = ∑ j : Fin s, M.rk.matrix i j * w j := by
  rw [Matrix.mulVec, dotProduct, sum_fin_mul_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hji : j < i
  · have hterm : ∀ l' : Fin r,
        M.toSinglyWTableau.aHat (stageSubIndex i l) (stageSubIndex j l') *
            v (stageSubIndex j l') = M.beta j l' * (M.rk.matrix i j * w j) := fun l' ↦ by
      rw [toSinglyWTableau_aHat_apply, stageBlockIdx_stageSubIndex, stageBlockIdx_stageSubIndex,
        subStageIdx_stageSubIndex, ite_eq_left hji, hv j l']; ring
    simp_rw [hterm, ← Finset.sum_mul, M.isNormalizedBeta_iff.mp hnorm j, one_mul]
  · rw [ButcherTableau.isExplicit_iff.mp hrk i j (le_of_not_gt hji), zero_mul]
    refine Finset.sum_eq_zero fun l' _ ↦ ?_
    rw [toSinglyWTableau_aHat_apply, stageBlockIdx_stageSubIndex, stageBlockIdx_stageSubIndex,
      ite_eq_right hji, zero_mul]

/-- Under `M.rk.IsExplicit`, `M.rk.IsNodeConsistent`, and `M.IsNormalizedBeta`, every substage in
block `i` of `M.toSinglyWTableau` has abscissa `ĉ_{r i + l} = c_i`. -/
theorem toSinglyWTableau_cHat_stageSubIndex {M : ModifiedSinglyRKTaseTableau s r}
    (hrk : M.rk.IsExplicit) (hc : M.rk.IsNodeConsistent) (hnorm : M.IsNormalizedBeta)
    (i : Fin s) (l : Fin r) :
    M.toSinglyWTableau.cHat (stageSubIndex i l) = M.rk.nodes i := by
  rw [M.toSinglyWTableau_isExplicitSinglyW.cHat_eq_aHat_mulVec_one,
    aHat_mulVec_stageSubIndex_of_eq hrk hnorm (w := fun _ ↦ 1) (fun _ _ ↦ rfl) i l,
    ButcherTableau.isNodeConsistent_iff.mp hc i]
  simp only [mul_one]

/-- Under `M.IsNormalizedBeta`, the `W`-method weight sum reduces to `b̂ᵀ 1 = ∑ i, b_i`. -/
theorem dotProduct_toSinglyWTableau_bHat_one {M : ModifiedSinglyRKTaseTableau s r}
    (hnorm : M.IsNormalizedBeta) :
    dotProduct M.toSinglyWTableau.bHat 1 = ∑ i : Fin s, M.rk.weights i := by
  simpa using dotProduct_bHat_of_stageSubIndex_eq hnorm (w := fun _ ↦ 1) (fun _ _ ↦ rfl)

/-- Under `M.rk.IsExplicit`, `M.rk.IsNodeConsistent`, and `M.IsNormalizedBeta`, the bushy-tree
moment `b̂ᵀ ĉ^k` reduces to `∑ i, b_i c_i^k` for every `k : ℕ`. -/
theorem dotProduct_toSinglyWTableau_bHat_cHat_pow {M : ModifiedSinglyRKTaseTableau s r}
    (hrk : M.rk.IsExplicit) (hc : M.rk.IsNodeConsistent) (hnorm : M.IsNormalizedBeta) (k : ℕ) :
    dotProduct M.toSinglyWTableau.bHat (M.toSinglyWTableau.cHat ^ k) =
      ∑ i : Fin s, M.rk.weights i * M.rk.nodes i ^ k :=
  dotProduct_bHat_of_stageSubIndex_eq hnorm fun i l ↦ by
    rw [Pi.pow_apply, M.toSinglyWTableau_cHat_stageSubIndex hrk hc hnorm i l]

/-- Under `M.rk.IsExplicit`, `M.rk.IsNodeConsistent`, and `M.IsNormalizedBeta`, `b̂ᵀ ĉ` reduces to
`∑ i, b_i c_i`. -/
theorem dotProduct_toSinglyWTableau_bHat_cHat {M : ModifiedSinglyRKTaseTableau s r}
    (hrk : M.rk.IsExplicit) (hc : M.rk.IsNodeConsistent) (hnorm : M.IsNormalizedBeta) :
    dotProduct M.toSinglyWTableau.bHat M.toSinglyWTableau.cHat =
      ∑ i : Fin s, M.rk.weights i * M.rk.nodes i := by
  simpa using M.dotProduct_toSinglyWTableau_bHat_cHat_pow hrk hc hnorm 1

/-- Under `M.rk.IsExplicit`, `M.rk.IsNodeConsistent`, and `M.IsNormalizedBeta`, the cubic tree
moment `b̂ᵀ Â ĉ` reduces to `∑ i, ∑ j, b_i a_{ij} c_j`. -/
theorem dotProduct_toSinglyWTableau_bHat_aHat_cHat {M : ModifiedSinglyRKTaseTableau s r}
    (hrk : M.rk.IsExplicit) (hc : M.rk.IsNodeConsistent) (hnorm : M.IsNormalizedBeta) :
    dotProduct M.toSinglyWTableau.bHat (M.toSinglyWTableau.aHat *ᵥ M.toSinglyWTableau.cHat) =
      ∑ i : Fin s, ∑ j : Fin s, M.rk.weights i * M.rk.matrix i j * M.rk.nodes j := by
  have hc_sub := M.toSinglyWTableau_cHat_stageSubIndex hrk hc hnorm
  rw [dotProduct_bHat_of_stageSubIndex_eq hnorm (aHat_mulVec_stageSubIndex_of_eq hrk hnorm hc_sub)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Under `M.rk.IsExplicit`, `M.rk.IsNodeConsistent`, and `M.IsNormalizedBeta`, the fourth-order
tree moment `b̂ᵀ ((Â ĉ) * ĉ)` reduces to `∑ i, ∑ j, b_i a_{ij} c_j c_i`. -/
theorem dotProduct_toSinglyWTableau_bHat_aHat_cHat_mul_cHat {M : ModifiedSinglyRKTaseTableau s r}
    (hrk : M.rk.IsExplicit) (hc : M.rk.IsNodeConsistent) (hnorm : M.IsNormalizedBeta) :
    dotProduct M.toSinglyWTableau.bHat
        ((M.toSinglyWTableau.aHat *ᵥ M.toSinglyWTableau.cHat) * M.toSinglyWTableau.cHat) =
      ∑ i : Fin s, ∑ j : Fin s,
        M.rk.weights i * M.rk.matrix i j * M.rk.nodes j * M.rk.nodes i := by
  have hc_sub := M.toSinglyWTableau_cHat_stageSubIndex hrk hc hnorm
  have hprod : ∀ i : Fin s, ∀ l : Fin r,
      ((M.toSinglyWTableau.aHat *ᵥ M.toSinglyWTableau.cHat) * M.toSinglyWTableau.cHat)
          (stageSubIndex i l) =
        (∑ j : Fin s, M.rk.matrix i j * M.rk.nodes j) * M.rk.nodes i := fun i l ↦ by
    rw [Pi.mul_apply, aHat_mulVec_stageSubIndex_of_eq hrk hnorm hc_sub i l, hc_sub i l]
  rw [dotProduct_bHat_of_stageSubIndex_eq hnorm hprod]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Under `M.rk.IsExplicit`, `M.rk.IsNodeConsistent`, and `M.IsNormalizedBeta`, the fourth-order
tree moment `b̂ᵀ Â ĉ^2` reduces to `∑ i, ∑ j, b_i a_{ij} c_j^2`. -/
theorem dotProduct_toSinglyWTableau_bHat_aHat_cHat_sq {M : ModifiedSinglyRKTaseTableau s r}
    (hrk : M.rk.IsExplicit) (hc : M.rk.IsNodeConsistent) (hnorm : M.IsNormalizedBeta) :
    dotProduct M.toSinglyWTableau.bHat (M.toSinglyWTableau.aHat *ᵥ (M.toSinglyWTableau.cHat ^ 2)) =
      ∑ i : Fin s, ∑ j : Fin s, M.rk.weights i * M.rk.matrix i j * M.rk.nodes j ^ 2 := by
  have hc2 : ∀ j : Fin s, ∀ l : Fin r,
      (M.toSinglyWTableau.cHat ^ 2) (stageSubIndex j l) = M.rk.nodes j ^ 2 := fun j l ↦ by
    rw [Pi.pow_apply, M.toSinglyWTableau_cHat_stageSubIndex hrk hc hnorm j l]
  rw [dotProduct_bHat_of_stageSubIndex_eq hnorm (aHat_mulVec_stageSubIndex_of_eq hrk hnorm hc2)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Under `M.rk.IsExplicit`, `M.rk.IsNodeConsistent`, and `M.IsNormalizedBeta`, the fourth-order
tall-RK tree moment `b̂ᵀ Â^2 ĉ` reduces to `∑ i, ∑ j, ∑ k, b_i a_{ij} a_{jk} c_k`. -/
theorem dotProduct_toSinglyWTableau_bHat_aHat_sq_cHat {M : ModifiedSinglyRKTaseTableau s r}
    (hrk : M.rk.IsExplicit) (hc : M.rk.IsNodeConsistent) (hnorm : M.IsNormalizedBeta) :
    dotProduct M.toSinglyWTableau.bHat ((M.toSinglyWTableau.aHat ^ 2) *ᵥ M.toSinglyWTableau.cHat) =
      ∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        M.rk.weights i * M.rk.matrix i j * M.rk.matrix j k * M.rk.nodes k := by
  have ha1 := aHat_mulVec_stageSubIndex_of_eq hrk hnorm
    (M.toSinglyWTableau_cHat_stageSubIndex hrk hc hnorm)
  have ha2 := aHat_mulVec_stageSubIndex_of_eq hrk hnorm ha1
  rw [sq, ← Matrix.mulVec_mulVec, dotProduct_bHat_of_stageSubIndex_eq hnorm ha2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Equivalence between the `Γ`-free order-1 condition on `M.toSinglyWTableau` and `M.rk.IsOrderOne`
under `M.IsNormalizedBeta`. -/
theorem toSinglyWTableau_underlyingRKTableau_isOrderOne_iff
    {M : ModifiedSinglyRKTaseTableau s r} (hnorm : M.IsNormalizedBeta) :
    M.toSinglyWTableau.underlyingRKTableau.IsOrderOne ↔ M.rk.IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff, ButcherTableau.isOrderOne_iff,
    SinglyWTableau.underlyingRKTableau_weights, ← M.dotProduct_toSinglyWTableau_bHat_one hnorm]
  simp [dotProduct]

/-- Equivalence between the `Γ`-free order-2 conditions on `M.toSinglyWTableau` and
`M.rk.IsOrderTwo` under `M.rk.IsExplicit`, `M.rk.IsNodeConsistent`, and `M.IsNormalizedBeta`. -/
theorem toSinglyWTableau_underlyingRKTableau_isOrderTwo_iff
    {M : ModifiedSinglyRKTaseTableau s r} (hrk : M.rk.IsExplicit) (hc : M.rk.IsNodeConsistent)
    (hnorm : M.IsNormalizedBeta) :
    M.toSinglyWTableau.underlyingRKTableau.IsOrderTwo ↔ M.rk.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderTwo_iff,
    M.toSinglyWTableau_underlyingRKTableau_isOrderOne_iff hnorm,
    SinglyWTableau.underlyingRKTableau_weights, SinglyWTableau.underlyingRKTableau_nodes,
    ← M.dotProduct_toSinglyWTableau_bHat_cHat hrk hc hnorm, dotProduct]

/-- Equivalence between the `Γ`-free order-3 conditions on `M.toSinglyWTableau` and
`M.rk.IsOrderThree` under `M.rk.IsExplicit`, `M.rk.IsNodeConsistent`, and `M.IsNormalizedBeta`. -/
theorem toSinglyWTableau_underlyingRKTableau_isOrderThree_iff
    {M : ModifiedSinglyRKTaseTableau s r} (hrk : M.rk.IsExplicit) (hc : M.rk.IsNodeConsistent)
    (hnorm : M.IsNormalizedBeta) :
    M.toSinglyWTableau.underlyingRKTableau.IsOrderThree ↔ M.rk.IsOrderThree := by
  have hac : (∑ m : Fin (s * r), ∑ n : Fin (s * r),
      M.toSinglyWTableau.bHat m * M.toSinglyWTableau.aHat m n * M.toSinglyWTableau.cHat n) =
      dotProduct M.toSinglyWTableau.bHat (M.toSinglyWTableau.aHat *ᵥ M.toSinglyWTableau.cHat) := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderThree_iff,
    M.toSinglyWTableau_underlyingRKTableau_isOrderTwo_iff hrk hc hnorm,
    SinglyWTableau.underlyingRKTableau_weights, SinglyWTableau.underlyingRKTableau_nodes,
    SinglyWTableau.underlyingRKTableau_matrix, hac,
    M.dotProduct_toSinglyWTableau_bHat_aHat_cHat hrk hc hnorm,
    ← M.dotProduct_toSinglyWTableau_bHat_cHat_pow hrk hc hnorm 2]
  simp [dotProduct]

/-- Equivalence between the `Γ`-free order-4 conditions on `M.toSinglyWTableau` and
`IsButcherOrderFour M.rk` under `M.rk.IsExplicit`, `M.rk.IsNodeConsistent`, and
`M.IsNormalizedBeta`. -/
theorem toSinglyWTableau_underlyingRKTableau_isOrderFour_iff
    {M : ModifiedSinglyRKTaseTableau s r} (hrk : M.rk.IsExplicit) (hc : M.rk.IsNodeConsistent)
    (hnorm : M.IsNormalizedBeta) :
    IsButcherOrderFour M.toSinglyWTableau.underlyingRKTableau ↔ IsButcherOrderFour M.rk := by
  let W := M.toSinglyWTableau
  have hmix : (∑ m : Fin (s * r), ∑ n : Fin (s * r),
      W.bHat m * W.aHat m n * W.cHat n * W.cHat m) =
      dotProduct W.bHat ((W.aHat *ᵥ W.cHat) * W.cHat) := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have hac2 : (∑ m : Fin (s * r), ∑ n : Fin (s * r), W.bHat m * W.aHat m n * W.cHat n ^ 2) =
      dotProduct W.bHat (W.aHat *ᵥ (W.cHat ^ 2)) := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  have ha2c : (∑ m : Fin (s * r), ∑ n : Fin (s * r), ∑ p : Fin (s * r),
      W.bHat m * W.aHat m n * W.aHat n p * W.cHat p) =
      dotProduct W.bHat ((W.aHat ^ 2) *ᵥ W.cHat) := by
    rw [sq, ← Matrix.mulVec_mulVec]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [isButcherOrderFour_iff, isButcherOrderFour_iff,
    M.toSinglyWTableau_underlyingRKTableau_isOrderThree_iff hrk hc hnorm,
    SinglyWTableau.underlyingRKTableau_weights, SinglyWTableau.underlyingRKTableau_nodes,
    SinglyWTableau.underlyingRKTableau_matrix]
  dsimp only [W] at hmix hac2 ha2c
  rw [hmix, hac2, ha2c,
    M.dotProduct_toSinglyWTableau_bHat_aHat_cHat_mul_cHat hrk hc hnorm,
    M.dotProduct_toSinglyWTableau_bHat_aHat_cHat_sq hrk hc hnorm,
    M.dotProduct_toSinglyWTableau_bHat_aHat_sq_cHat hrk hc hnorm,
    ← M.dotProduct_toSinglyWTableau_bHat_cHat_pow hrk hc hnorm 3]
  simp [dotProduct]

end GammaFreeReduction
end ModifiedSinglyRKTaseTableau

/-! ### 4. Nilpotency of $L_r$ and Algebraic Order-$(r + 1)$ Barrier -/

section OrderBarrier

private lemma lowerOnesMatrix_pow_apply_eq_zero (r : ℕ) :
    ∀ (k : ℕ) (u v : Fin r), u.1 < v.1 + k → (lowerOnesMatrix r ^ k) u v = 0
  | 0, u, v, huv => by simp [Matrix.one_apply_ne (show u ≠ v from fun h ↦ by subst h; omega)]
  | k + 1, u, v, huv => by
    rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hmv : m ≤ v
    · rw [lowerOnesMatrix_apply_of_le hmv, mul_zero]
    · have hvlt : v.1 < m.1 := Fin.lt_def.mp (lt_of_not_ge hmv)
      rw [lowerOnesMatrix_pow_apply_eq_zero r k u m (by omega), zero_mul]

/-- The strictly lower-triangular `r × r` matrix `lowerOnesMatrix r` is nilpotent of index `r`:
`lowerOnesMatrix r ^ r = 0`. -/
theorem lowerOnesMatrix_pow_eq_zero (r : ℕ) : lowerOnesMatrix r ^ r = 0 := by
  ext u v; exact lowerOnesMatrix_pow_apply_eq_zero r r u v (u.2.trans_le (Nat.le_add_left r v.1))

namespace ModifiedSinglyRKTaseTableau
variable {s r : ℕ}

/-- Block-diagonal power formula for `M.toSinglyWTableau.lMat ^ k`. -/
theorem toSinglyWTableau_lMat_pow_apply (M : ModifiedSinglyRKTaseTableau s r) :
    ∀ (k : ℕ) (m n : Fin (s * r)),
      (M.toSinglyWTableau.lMat ^ k) m n =
        if stageBlockIdx m = stageBlockIdx n then
          (lowerOnesMatrix r ^ k) (subStageIdx m) (subStageIdx n)
        else 0
  | 0, m, n => by
    by_cases hmn : m = n
    · subst hmn; simp
    · by_cases hb : stageBlockIdx m = stageBlockIdx n
      · have hs : subStageIdx m ≠ subStageIdx n := fun hs ↦ hmn <| by
          rw [← stageSubIndex_stageBlockIdx_subStageIdx m,
            ← stageSubIndex_stageBlockIdx_subStageIdx n, hb, hs]
        simp [hmn, hb, hs]
      · simp [hmn, hb]
  | k + 1, m, n => by
    rw [pow_succ, Matrix.mul_apply, sum_fin_mul_eq]
    by_cases hb : stageBlockIdx m = stageBlockIdx n
    · rw [ite_eq_left hb, Finset.sum_eq_single (stageBlockIdx m)]
      · rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [M.toSinglyWTableau_lMat_pow_apply k, toSinglyWTableau_lMat_apply,
          stageBlockIdx_stageSubIndex, subStageIdx_stageSubIndex, ite_eq_left rfl, ite_eq_left hb]
      · intro j _ hjm; refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [M.toSinglyWTableau_lMat_pow_apply k, stageBlockIdx_stageSubIndex,
          ite_eq_right hjm.symm, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ (stageBlockIdx m)) hm
    · rw [ite_eq_right hb]; refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      rw [M.toSinglyWTableau_lMat_pow_apply k, toSinglyWTableau_lMat_apply,
        stageBlockIdx_stageSubIndex, subStageIdx_stageSubIndex]
      by_cases hmj : stageBlockIdx m = j
      · rw [ite_eq_right (show j ≠ stageBlockIdx n from hmj ▸ hb), mul_zero]
      · rw [ite_eq_right hmj, zero_mul]

/-- The block-diagonal linearization matrix `M.toSinglyWTableau.lMat` satisfies `L^r = 0`. -/
theorem toSinglyWTableau_lMat_pow_eq_zero (M : ModifiedSinglyRKTaseTableau s r) :
    M.toSinglyWTableau.lMat ^ r = 0 := by
  ext m n; rw [M.toSinglyWTableau_lMat_pow_apply, lowerOnesMatrix_pow_eq_zero]; simp

/-- Diagonal-shift identity `Γ - α • I = α • L` for `M.toSinglyWTableau`. -/
theorem gammaMat_sub_alpha_eq_smul_lMat (M : ModifiedSinglyRKTaseTableau s r) :
    M.toSinglyWTableau.gammaMat - M.alpha • 1 = M.alpha • M.toSinglyWTableau.lMat := by
  ext m n
  rw [Matrix.sub_apply, SinglyWTableau.gammaMat_apply, toSinglyWTableau_alpha, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul]; ring

/-- Nilpotency `(Γ - α • I)^r = 0` for the `(s * r)`-stage singly $W$-method
`M.toSinglyWTableau`. -/
theorem gammaMat_sub_alpha_pow_eq_zero (M : ModifiedSinglyRKTaseTableau s r) :
    (M.toSinglyWTableau.gammaMat - M.alpha • 1) ^ r = 0 := by
  rw [M.gammaMat_sub_alpha_eq_smul_lMat, smul_pow, M.toSinglyWTableau_lMat_pow_eq_zero, smul_zero]

/-- Consequence `((Γ - α • I)^r) *ᵥ 1 = 0` for `M.toSinglyWTableau`. -/
theorem gammaMat_sub_alpha_pow_mulVec_one_eq_zero (M : ModifiedSinglyRKTaseTableau s r) :
    ((M.toSinglyWTableau.gammaMat - M.alpha • 1) ^ r) *ᵥ 1 = 0 := by
  rw [M.gammaMat_sub_alpha_pow_eq_zero, Matrix.zero_mulVec]

private lemma natCast_matrix_eq_smul_one (n m : ℕ) :
    (m : Matrix (Fin n) (Fin n) ℝ) = (m : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  induction m with
  | zero => simp
  | succ k ih => push_cast; rw [ih, add_smul, one_smul]

/-- Binomial evaluation of `b̂ᵀ ((Γ - α • I)^r *ᵥ 1)`: whenever `b̂ᵀ 1 = 1` and `b̂ᵀ (Γ^k *ᵥ 1) = 0`
for all `1 ≤ k ≤ r`, one has `b̂ᵀ ((Γ - α • I)^r *ᵥ 1) = (-α)^r`. -/
theorem dotProduct_bHat_gammaMat_sub_alpha_pow_one {M : ModifiedSinglyRKTaseTableau s r}
    (hb1 : dotProduct M.toSinglyWTableau.bHat 1 = 1)
    (hγ : ∀ k ∈ Finset.Icc 1 r,
      dotProduct M.toSinglyWTableau.bHat ((M.toSinglyWTableau.gammaMat ^ k) *ᵥ 1) = 0) :
    dotProduct M.toSinglyWTableau.bHat
      (((M.toSinglyWTableau.gammaMat - M.alpha • 1) ^ r) *ᵥ 1) = (-M.alpha) ^ r := by
  let Γ := M.toSinglyWTableau.gammaMat
  have hsub : Γ - M.alpha • 1 = Γ + (-M.alpha) • (1 : Matrix (Fin (s * r)) (Fin (s * r)) ℝ) := by
    rw [neg_smul, sub_eq_add_neg]
  have hcomm : Commute Γ ((-M.alpha) • (1 : Matrix (Fin (s * r)) (Fin (s * r)) ℝ)) :=
    (Commute.one_right Γ).smul_right (-M.alpha)
  have hterm : ∀ k : ℕ,
      dotProduct M.toSinglyWTableau.bHat
        ((Γ ^ k * ((-M.alpha) • (1 : Matrix (Fin (s * r)) (Fin (s * r)) ℝ)) ^ (r - k) *
            (r.choose k : Matrix (Fin (s * r)) (Fin (s * r)) ℝ)) *ᵥ 1) =
        ((-M.alpha) ^ (r - k) * (r.choose k : ℝ)) *
          dotProduct M.toSinglyWTableau.bHat ((Γ ^ k) *ᵥ 1) := fun k ↦ by
    rw [smul_pow, one_pow, natCast_matrix_eq_smul_one, mul_smul_comm, mul_one, mul_smul_comm,
      mul_one, smul_smul, mul_comm (r.choose k : ℝ), Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
  change dotProduct M.toSinglyWTableau.bHat (((Γ - M.alpha • 1) ^ r) *ᵥ 1) = (-M.alpha) ^ r
  rw [hsub, hcomm.add_pow r, Matrix.sum_mulVec, dotProduct_sum]; simp_rw [hterm]
  rw [Finset.sum_range_succ']
  have hpos : (∑ k ∈ Finset.range r,
      ((-M.alpha) ^ (r - (k + 1)) * (r.choose (k + 1) : ℝ)) *
        dotProduct M.toSinglyWTableau.bHat ((Γ ^ (k + 1)) *ᵥ 1)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [hγ (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩),
        mul_zero]
  rw [hpos, zero_add, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero,
    Matrix.one_mulVec, hb1, mul_one]

/-- Algebraic order-$(r + 1)$ barrier: when `M.alpha ≠ 0`, `M.toSinglyWTableau` cannot
simultaneously satisfy `b̂ᵀ 1 = 1` and the tall-tree conditions `b̂ᵀ (Γ^k *ᵥ 1) = 0` for all
`1 ≤ k ≤ r`. -/
theorem not_tallTree_order_succ_r {M : ModifiedSinglyRKTaseTableau s r} (hα : M.alpha ≠ 0) :
    ¬ (dotProduct M.toSinglyWTableau.bHat 1 = 1 ∧
        ∀ k ∈ Finset.Icc 1 r,
          dotProduct M.toSinglyWTableau.bHat ((M.toSinglyWTableau.gammaMat ^ k) *ᵥ 1) = 0) := by
  rintro ⟨hb1, hγ⟩
  have hval := M.dotProduct_bHat_gammaMat_sub_alpha_pow_one hb1 hγ
  rw [M.gammaMat_sub_alpha_pow_mulVec_one_eq_zero, dotProduct_zero] at hval
  exact pow_ne_zero r (neg_ne_zero.mpr hα) hval.symm

/-- For `r = 0` and `M.alpha ≠ 0`, `M.toSinglyWTableau` cannot satisfy `IsWOrderOne`. -/
theorem not_toSinglyWTableau_isWOrderOne_zero {M : ModifiedSinglyRKTaseTableau s 0}
    (hα : M.alpha ≠ 0) : ¬ M.toSinglyWTableau.IsWOrderOne := fun h ↦
  M.not_tallTree_order_succ_r hα
    ⟨SinglyWTableau.isWOrderOne_iff.mp h, fun _ hk ↦ absurd (Finset.mem_Icc.mp hk) (by omega)⟩

/-- For `r = 1` and `M.alpha ≠ 0`, `M.toSinglyWTableau` cannot satisfy `IsWOrderTwo`. -/
theorem not_toSinglyWTableau_isWOrderTwo_one {M : ModifiedSinglyRKTaseTableau s 1}
    (hα : M.alpha ≠ 0) : ¬ M.toSinglyWTableau.IsWOrderTwo := fun h ↦
  M.not_tallTree_order_succ_r hα ⟨SinglyWTableau.isWOrderOne_iff.mp h.isWOrderOne, fun k hk ↦ by
    have hk1 : k = 1 := by have := Finset.mem_Icc.mp hk; omega
    subst hk1; simpa using h.2.2⟩

/-- For `r = 2` and `M.alpha ≠ 0`, `M.toSinglyWTableau` cannot satisfy `IsWOrderThree`. -/
theorem not_toSinglyWTableau_isWOrderThree_two {M : ModifiedSinglyRKTaseTableau s 2}
    (hα : M.alpha ≠ 0) : ¬ M.toSinglyWTableau.IsWOrderThree := fun h ↦
  M.not_tallTree_order_succ_r hα ⟨SinglyWTableau.isWOrderOne_iff.mp h.isWOrderOne, fun k hk ↦ by
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩; interval_cases k
    · simpa using h.isWOrderTwo.2.2
    · exact h.2.2.2.1⟩

/-- For `r = 3` and `M.alpha ≠ 0`, `M.toSinglyWTableau` cannot satisfy `IsWOrderFour`. -/
theorem not_toSinglyWTableau_isWOrderFour_three {M : ModifiedSinglyRKTaseTableau s 3}
    (hα : M.alpha ≠ 0) : ¬ M.toSinglyWTableau.IsWOrderFour := fun h ↦
  M.not_tallTree_order_succ_r hα ⟨SinglyWTableau.isWOrderOne_iff.mp h.isWOrderOne, fun k hk ↦ by
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk3⟩; interval_cases k
    · simpa using h.isWOrderTwo.2.2
    · exact h.isWOrderThree.2.2.2.1
    · exact h.2.2.2.2.2.1⟩

end ModifiedSinglyRKTaseTableau
end OrderBarrier

/-! ### 5. Table 2 Row 2 Discrepancy Witness and $\alpha = 0$ Barrier Sharpness -/

section DiscrepancyAndSharpness

namespace ModifiedSinglyRKTaseTableau
variable {s r : ℕ}

/-- Explicit substage formula `(L *ᵥ v)_{r i + l} = l * w_i` whenever `v` is constant on each
block `j` with value `w_j`. -/
theorem toSinglyWTableau_lMat_mulVec_stageSubIndex_of_eq (M : ModifiedSinglyRKTaseTableau s r)
    {v : Fin (s * r) → ℝ} {w : Fin s → ℝ}
    (hv : ∀ j : Fin s, ∀ l : Fin r, v (stageSubIndex j l) = w j) (i : Fin s) (l : Fin r) :
    (M.toSinglyWTableau.lMat *ᵥ v) (stageSubIndex i l) = (l.1 : ℝ) * w i := by
  rw [Matrix.mulVec, dotProduct, sum_fin_mul_eq, Finset.sum_eq_single i]
  · have hsum : (∑ l' : Fin r,
        M.toSinglyWTableau.lMat (stageSubIndex i l) (stageSubIndex i l') *
          v (stageSubIndex i l')) = (∑ l' : Fin r, if l' < l then (1 : ℝ) else 0) * w i := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l' _ ↦ ?_
      rw [toSinglyWTableau_lMat_apply, stageBlockIdx_stageSubIndex, stageBlockIdx_stageSubIndex,
        subStageIdx_stageSubIndex, subStageIdx_stageSubIndex, ite_eq_left rfl,
        lowerOnesMatrix_apply, hv i l']
    have hfilter : Finset.univ.filter (· < l) = Finset.Iio l := by ext x; simp
    rw [hsum, Finset.sum_boole, hfilter, Fin.card_Iio]
  · intro j _ hji; refine Finset.sum_eq_zero fun l' _ ↦ ?_
    rw [toSinglyWTableau_lMat_apply, stageBlockIdx_stageSubIndex, stageBlockIdx_stageSubIndex,
      ite_eq_right hji.symm, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Explicit substage formula `(Γ *ᵥ v)_{r i + l} = α * (1 + l) * w_i` whenever `v` is constant on
each block `j` with value `w_j`. -/
theorem toSinglyWTableau_gammaMat_mulVec_stageSubIndex_of_eq (M : ModifiedSinglyRKTaseTableau s r)
    {v : Fin (s * r) → ℝ} {w : Fin s → ℝ}
    (hv : ∀ j : Fin s, ∀ l : Fin r, v (stageSubIndex j l) = w j) (i : Fin s) (l : Fin r) :
    (M.toSinglyWTableau.gammaMat *ᵥ v) (stageSubIndex i l) = M.alpha * (1 + (l.1 : ℝ)) * w i := by
  have hg : (M.toSinglyWTableau.gammaMat *ᵥ v) (stageSubIndex i l) =
      M.alpha * (v (stageSubIndex i l) +
        (M.toSinglyWTableau.lMat *ᵥ v) (stageSubIndex i l)) := by
    simp only [Matrix.mulVec, dotProduct, SinglyWTableau.gammaMat_apply, toSinglyWTableau_alpha]
    simp_rw [mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib]; simp [Matrix.one_apply]
  rw [hg, hv i l, M.toSinglyWTableau_lMat_mulVec_stageSubIndex_of_eq hv i l]; ring

/-- Explicit substage formula `(Γ *ᵥ 1)_{r i + l} = α * (1 + l)` for `M.toSinglyWTableau`. -/
theorem toSinglyWTableau_gammaMat_mulVec_one_stageSubIndex (M : ModifiedSinglyRKTaseTableau s r)
    (i : Fin s) (l : Fin r) :
    (M.toSinglyWTableau.gammaMat *ᵥ 1) (stageSubIndex i l) = M.alpha * (1 + (l.1 : ℝ)) := by
  simpa using
    M.toSinglyWTableau_gammaMat_mulVec_stageSubIndex_of_eq (w := fun _ ↦ 1) (fun _ _ ↦ rfl) i l

end ModifiedSinglyRKTaseTableau

/-- Explicit `(s = 2, r = 2)` second-order Singly-RKTASE scheme (`SRKTASE2`: Ralston's 2-stage RK2
tableau with `c_2 = a_{21} = 2 / 3`, `b = (1 / 4, 3 / 4)`, `α = 2`, and `β_i = (2, -1)`). -/
noncomputable def srktaseTwoCounterexample : ModifiedSinglyRKTaseTableau 2 2 where
  rk := { matrix := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then (2 / 3 : ℝ) else 0
          weights := ![1 / 4, 3 / 4]
          nodes := ![0, 2 / 3] }
  beta := Matrix.of fun _ ↦ ![2, -1]
  alpha := 2

lemma srktaseTwoCounterexample_def :
    srktaseTwoCounterexample =
      { rk := { matrix := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then (2 / 3 : ℝ) else 0
                weights := ![1 / 4, 3 / 4]
                nodes := ![0, 2 / 3] }
        beta := Matrix.of fun _ ↦ ![2, -1]
        alpha := 2 } := rfl

@[simp] lemma srktaseTwoCounterexample_rk_matrix_apply (i j : Fin 2) :
    srktaseTwoCounterexample.rk.matrix i j = if i = 1 ∧ j = 0 then (2 / 3 : ℝ) else 0 := rfl
@[simp] lemma srktaseTwoCounterexample_rk_weights :
    srktaseTwoCounterexample.rk.weights = ![1 / 4, 3 / 4] := rfl
@[simp] lemma srktaseTwoCounterexample_rk_nodes :
    srktaseTwoCounterexample.rk.nodes = ![0, 2 / 3] := rfl
@[simp] lemma srktaseTwoCounterexample_beta_apply (i l : Fin 2) :
    srktaseTwoCounterexample.beta i l = (![2, -1] : Fin 2 → ℝ) l := rfl
@[simp] lemma srktaseTwoCounterexample_alpha : srktaseTwoCounterexample.alpha = 2 := rfl

/-- `srktaseTwoCounterexample` is well-formed (`IsExplicit`, `IsNodeConsistent`, and `0 < α`). -/
theorem srktaseTwoCounterexample_isWellFormed : srktaseTwoCounterexample.IsWellFormed := by
  rw [ModifiedSinglyRKTaseTableau.isWellFormed_iff, ButcherTableau.isExplicit_iff,
    ButcherTableau.isNodeConsistent_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, by norm_num⟩
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · fin_cases i <;> simp

/-- `srktaseTwoCounterexample` satisfies the stage normalization `∑ l, β_{i,l} = 1`. -/
theorem srktaseTwoCounterexample_isNormalizedBeta :
    srktaseTwoCounterexample.IsNormalizedBeta := by
  rw [ModifiedSinglyRKTaseTableau.isNormalizedBeta_iff]; intro i; simp [Fin.sum_univ_two]; norm_num

/-- `srktaseTwoCounterexample` satisfies all algebraic order-2 $W$-method conditions
(`IsWOrderTwo`). -/
theorem srktaseTwoCounterexample_isWOrderTwo :
    srktaseTwoCounterexample.toSinglyWTableau.IsWOrderTwo := by
  obtain ⟨hrk, hc, _⟩ :=
    ModifiedSinglyRKTaseTableau.isWellFormed_iff.mp srktaseTwoCounterexample_isWellFormed
  have hnorm := srktaseTwoCounterexample_isNormalizedBeta
  rw [SinglyWTableau.isWOrderTwo_iff, SinglyWTableau.isWOrderOne_iff,
    srktaseTwoCounterexample.dotProduct_toSinglyWTableau_bHat_one hnorm,
    srktaseTwoCounterexample.dotProduct_toSinglyWTableau_bHat_cHat hrk hc hnorm]
  refine ⟨by simp [Fin.sum_univ_two]; norm_num, by simp [Fin.sum_univ_two]; norm_num, ?_⟩
  rw [dotProduct, sum_fin_mul_eq]
  simp_rw [ModifiedSinglyRKTaseTableau.toSinglyWTableau_bHat_apply, stageBlockIdx_stageSubIndex,
    subStageIdx_stageSubIndex,
    srktaseTwoCounterexample.toSinglyWTableau_gammaMat_mulVec_one_stageSubIndex]
  simp [Fin.sum_univ_two]; norm_num

/-- `srktaseTwoCounterexample` satisfies the exact-Jacobian Rosenbrock order-2 conditions
(`IsRosenbrockOrderTwo`). -/
theorem srktaseTwoCounterexample_isRosenbrockOrderTwo :
    srktaseTwoCounterexample.toSinglyWTableau.IsRosenbrockOrderTwo :=
  srktaseTwoCounterexample_isWOrderTwo.isRosenbrockOrderTwo
    srktaseTwoCounterexample.toSinglyWTableau_isExplicitSinglyW

/-- On `srktaseTwoCounterexample`, the inner product `b̂ᵀ ((Γ + Â) *ᵥ ĉ)` evaluates to `0`. -/
theorem srktaseTwoCounterexample_literal_table2_lhs_eq_zero :
    dotProduct srktaseTwoCounterexample.toSinglyWTableau.bHat
      ((srktaseTwoCounterexample.toSinglyWTableau.gammaMat +
          srktaseTwoCounterexample.toSinglyWTableau.aHat) *ᵥ
        srktaseTwoCounterexample.toSinglyWTableau.cHat) = 0 := by
  obtain ⟨hrk, hc, _⟩ :=
    ModifiedSinglyRKTaseTableau.isWellFormed_iff.mp srktaseTwoCounterexample_isWellFormed
  have hnorm := srktaseTwoCounterexample_isNormalizedBeta
  have hc_sub := srktaseTwoCounterexample.toSinglyWTableau_cHat_stageSubIndex hrk hc hnorm
  rw [Matrix.add_mulVec, dotProduct_add,
    srktaseTwoCounterexample.dotProduct_toSinglyWTableau_bHat_aHat_cHat hrk hc hnorm,
    dotProduct, sum_fin_mul_eq]
  simp_rw [ModifiedSinglyRKTaseTableau.toSinglyWTableau_bHat_apply, stageBlockIdx_stageSubIndex,
    subStageIdx_stageSubIndex,
    srktaseTwoCounterexample.toSinglyWTableau_gammaMat_mulVec_stageSubIndex_of_eq hc_sub]
  simp [Fin.sum_univ_two]; norm_num

/-- `srktaseTwoCounterexample` refutes the equation `b̂ᵀ ((Γ + Â) *ᵥ ĉ) = 1 / 2`. -/
theorem srktaseTwoCounterexample_not_literal_table2_cond :
    dotProduct srktaseTwoCounterexample.toSinglyWTableau.bHat
      ((srktaseTwoCounterexample.toSinglyWTableau.gammaMat +
          srktaseTwoCounterexample.toSinglyWTableau.aHat) *ᵥ
        srktaseTwoCounterexample.toSinglyWTableau.cHat) ≠ 1 / 2 := by
  rw [srktaseTwoCounterexample_literal_table2_lhs_eq_zero]; norm_num

/-- Packaged witness: there exists a well-formed, `β`-normalized `(s = 2, r = 2)` MSRKTASE scheme
satisfying both `IsWOrderTwo` and `IsRosenbrockOrderTwo` while `b̂ᵀ ((Γ + Â) *ᵥ ĉ) ≠ 1 / 2`. -/
theorem exists_msrktase_order_two_not_table2_literal_cond :
    ∃ M : ModifiedSinglyRKTaseTableau 2 2,
      M.IsWellFormed ∧ M.IsNormalizedBeta ∧
        M.toSinglyWTableau.IsWOrderTwo ∧
        M.toSinglyWTableau.IsRosenbrockOrderTwo ∧
        dotProduct M.toSinglyWTableau.bHat
          ((M.toSinglyWTableau.gammaMat + M.toSinglyWTableau.aHat) *ᵥ
            M.toSinglyWTableau.cHat) ≠ 1 / 2 :=
  ⟨srktaseTwoCounterexample, srktaseTwoCounterexample_isWellFormed,
    srktaseTwoCounterexample_isNormalizedBeta, srktaseTwoCounterexample_isWOrderTwo,
    srktaseTwoCounterexample_isRosenbrockOrderTwo,
    srktaseTwoCounterexample_not_literal_table2_cond⟩

/-- Sharpness of `M.alpha ≠ 0` in the algebraic order-$(r + 1)$ barrier: when `M.alpha = 0`, an
`(s = 2, r = 1)` tableau can satisfy `IsWOrderTwo` (`2 = r + 1`). -/
theorem exists_alpha_zero_isWOrderTwo_one :
    ∃ M : ModifiedSinglyRKTaseTableau 2 1,
      M.rk.IsExplicit ∧ M.rk.IsNodeConsistent ∧ M.IsNormalizedBeta ∧ M.alpha = 0 ∧
        M.toSinglyWTableau.IsWOrderTwo := by
  let M : ModifiedSinglyRKTaseTableau 2 1 :=
    { rk := srktaseTwoCounterexample.rk, beta := Matrix.of fun _ _ ↦ 1, alpha := 0 }
  obtain ⟨hrk, hc, _⟩ :=
    ModifiedSinglyRKTaseTableau.isWellFormed_iff.mp srktaseTwoCounterexample_isWellFormed
  have hnorm : M.IsNormalizedBeta :=
    ModifiedSinglyRKTaseTableau.isNormalizedBeta_iff.mpr fun _ ↦ by simp [M]
  refine ⟨M, hrk, hc, hnorm, rfl, ?_⟩
  rw [SinglyWTableau.isWOrderTwo_iff, SinglyWTableau.isWOrderOne_iff,
    M.dotProduct_toSinglyWTableau_bHat_one hnorm,
    M.dotProduct_toSinglyWTableau_bHat_cHat hrk hc hnorm]
  refine ⟨by simp [M, Fin.sum_univ_two]; norm_num, by simp [M, Fin.sum_univ_two]; norm_num, ?_⟩
  rw [dotProduct, sum_fin_mul_eq]
  simp_rw [M.toSinglyWTableau_gammaMat_mulVec_one_stageSubIndex]; simp [M]

/-- Odd-$r$ sign witness (`r = 1`): an explicit second-order (`r + 1 = 2`) singly $W$-tableau with
`0 < W.alpha` (`α = 1`) for which `b̂ᵀ ((Γ - α • I)^1 *ᵥ 1) = (-α)^1 = -1 ≠ 1 = α^1`. -/
theorem exists_singlyW_order_two_odd_sign_ne :
    ∃ W : SinglyWTableau 2,
      W.IsExplicitSinglyW ∧ 0 < W.alpha ∧ W.IsWOrderTwo ∧
        dotProduct W.bHat (((W.gammaMat - W.alpha • 1) ^ 1) *ᵥ 1) = (-W.alpha) ^ 1 ∧
        dotProduct W.bHat (((W.gammaMat - W.alpha • 1) ^ 1) *ᵥ 1) ≠ W.alpha ^ 1 := by
  let W : SinglyWTableau 2 :=
    { aHat := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 / 4 else 0
      lMat := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then -1 / 2 else 0
      bHat := ![-1, 2]
      cHat := ![0, 1 / 4]
      alpha := 1 }
  have hW : W.IsExplicitSinglyW := by
    rw [SinglyWTableau.isExplicitSinglyW_iff]
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [W] at hij ⊢
    · fin_cases i <;> fin_cases j <;> simp [W] at hij ⊢
    · fin_cases i <;> simp [W]
  have hord : W.IsWOrderTwo := by
    rw [SinglyWTableau.isWOrderTwo_iff, SinglyWTableau.isWOrderOne_iff]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [W, SinglyWTableau.gammaMat_apply, dotProduct, Matrix.mulVec] <;>
      norm_num
  refine ⟨W, hW, by simp [W], hord, ?_, ?_⟩ <;>
    simp [W, SinglyWTableau.gammaMat_apply, dotProduct, Matrix.mulVec] <;>
    norm_num

end DiscrepancyAndSharpness

end Papers.arxiv_2407_01785
