module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ovalle, Lorenz T. Biegler, Ignacio
   E. Grossmann, Carl D. Laird, Mateo Dulce Rubio, "Conformal Mixed-Integer Constraint Learning
   with Feasibility Guarantees", arXiv:2506.03531 (v1), https://arxiv.org/abs/2506.03531.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03531.ConformalReformulations

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Case Studies: Membrane Reactor and Food Basket (`arXiv:2506.03531v1`)

 Optimization formulations, polyhedral and MILP representability theorems, and feasible witnesses
for the two engineering and economic case studies from Appendix D of Ovalle, Biegler, Grossmann,
Laird, and Dulce Rubio (`arXiv:2506.03531v1`), verified under standard Lean axioms.

## Main declarations (`Papers.arxiv_2506_03531.*`)

- `reactorCost`, `ReactorRatioFeasible`, `ReactorLinearFeasible`, `ReactorBoxBounds`,
  `reactorRatioFeasible_iff_linear_and_pos`: membrane reactor operating cost, nonlinear ratio
  constraints, cleared-denominator linear polyhedron, and exact equivalence with positive
  denominators.
- `reactorMatrixQ`, `reactorMatrix`, `reactorLinearFeasible_eq_halfspacePolyhedron`,
  `isMilpRepresentable_reactorLinearFeasible`, `isMilpRepresentable_reactorConformal_affine`,
  `reactor_design_witness`: polyhedral representation, `Optimization.IsMilpRepresentable` proofs
  for the base and conformalized reactor regions, and concrete physical design witness.
- `basketCost`, `basketKDes`, `basketKUnd`, `BasketLinearFeasible`, `BasketLogitBigM`,
  `BasketFeasible`: 25-commodity food basket procurement cost, palatability class partition,
  nutritional/guideline constraints, and Big-$M$ logit desirability formulation.
- `BasketLogitBigM.exists_desired_ge_undesired`, `isMilpRepresentable_basketLinearFeasible`,
  `food_basket_witness`: desired-class logit dominance soundness, MILP representability of the
  linear nutritional region, and concrete 25-commodity witness.

## Source correspondence (`arXiv:2506.03531v1`)

- `app_impl_details.tex:35-39` and `app_impl_details.tex:251-320` (`(D.1a)–(D.1h)`):
  `reactorCost`, `ReactorRatioFeasible`, `ReactorLinearFeasible`, `ReactorBoxBounds`,
  `reactorRatioFeasible_iff_linear_and_pos`, `isMilpRepresentable_reactorLinearFeasible`,
  `isMilpRepresentable_reactorConformal_affine`, `reactor_design_witness`.
- `app_impl_details.tex:373-451` (`(D.2a)–(D.2h)`):
  `basketCost`, `basketKDes`, `basketKUnd`, `BasketLinearFeasible`, `BasketLogitBigM`,
  `BasketFeasible`, `BasketLogitBigM.exists_desired_ge_undesired`,
  `isMilpRepresentable_basketLinearFeasible`, `food_basket_witness`.

## Formalization Notes

None specific to this module (see `README.md#formalization-notes` for general classification MIP
notes).
-/

@[expose] public section

namespace Papers.arxiv_2506_03531

open Optimization Statistics Set
open scoped Matrix

/-! ### 1. Membrane Reactor Case Study -/

section ReactorCaseStudy

/-- Linear operating cost for the 5-variable membrane reactor design vector
`(v₀, vHe, T, dt, L) : Fin 5 → ℝ`. -/
def reactorCost (c x : Fin 5 → ℝ) : ℝ := ∑ i : Fin 5, c i * x i

/-- Definitional equality for `reactorCost`. -/
lemma reactorCost_def (c x : Fin 5 → ℝ) :
    reactorCost c x = ∑ i : Fin 5, c i * x i :=
  rfl

/-- Ratio feasibility and nonnegativity constraints on the reactor design vector
`x = (v₀, vHe, T, dt, L)`. -/
def ReactorRatioFeasible (x : Fin 5 → ℝ) : Prop :=
  (10 ≤ x 4 / x 3 ∧ x 4 / x 3 ≤ 150) ∧
    ((3 / 4 : ℝ) ≤ x 0 / x 1 ∧ x 0 / x 1 ≤ 3) ∧
    (20 ≤ x 0 / x 4 ∧ x 0 / x 4 ≤ 120) ∧
    (x 0 ≤ (11 / 10 : ℝ) * x 2) ∧
    (∀ i : Fin 5, 0 ≤ x i)

/-- Unfolding equivalence for `ReactorRatioFeasible`. -/
@[simp, grind =]
lemma reactorRatioFeasible_iff {x : Fin 5 → ℝ} :
    ReactorRatioFeasible x ↔
      (10 ≤ x 4 / x 3 ∧ x 4 / x 3 ≤ 150) ∧
        ((3 / 4 : ℝ) ≤ x 0 / x 1 ∧ x 0 / x 1 ≤ 3) ∧
        (20 ≤ x 0 / x 4 ∧ x 0 / x 4 ≤ 120) ∧
        (x 0 ≤ (11 / 10 : ℝ) * x 2) ∧
        (∀ i : Fin 5, 0 ≤ x i) :=
  Iff.rfl

/-- Cleared-denominator linear form of the membrane reactor design and nonnegativity constraints. -/
def ReactorLinearFeasible (x : Fin 5 → ℝ) : Prop :=
  (10 * x 3 ≤ x 4 ∧ x 4 ≤ 150 * x 3) ∧
    ((3 / 4 : ℝ) * x 1 ≤ x 0 ∧ x 0 ≤ 3 * x 1) ∧
    (20 * x 4 ≤ x 0 ∧ x 0 ≤ 120 * x 4) ∧
    (x 0 ≤ (11 / 10 : ℝ) * x 2) ∧
    (∀ i : Fin 5, 0 ≤ x i)

/-- Unfolding equivalence for `ReactorLinearFeasible`. -/
@[simp, grind =]
lemma reactorLinearFeasible_iff {x : Fin 5 → ℝ} :
    ReactorLinearFeasible x ↔
      (10 * x 3 ≤ x 4 ∧ x 4 ≤ 150 * x 3) ∧
        ((3 / 4 : ℝ) * x 1 ≤ x 0 ∧ x 0 ≤ 3 * x 1) ∧
        (20 * x 4 ≤ x 0 ∧ x 0 ≤ 120 * x 4) ∧
        (x 0 ≤ (11 / 10 : ℝ) * x 2) ∧
        (∀ i : Fin 5, 0 ≤ x i) :=
  Iff.rfl

/-- Physical box bounds on the reactor design variables `(v₀, vHe, T, dt, L)`. -/
def ReactorBoxBounds (x : Fin 5 → ℝ) : Prop :=
  x 0 ∈ Set.Icc 450 1500 ∧ x 1 ∈ Set.Icc 450 1500 ∧
    x 2 ∈ Set.Icc (99718 / 100) (134812 / 100) ∧
    x 3 ∈ Set.Icc (1 / 2) 2 ∧ x 4 ∈ Set.Icc 10 100

/-- Exact equivalence between the ratio constraints `ReactorRatioFeasible` and the cleared linear
constraints `ReactorLinearFeasible` together with strict positivity of the denominators
`x 1`, `x 3`, `x 4`. -/
theorem reactorRatioFeasible_iff_linear_and_pos {x : Fin 5 → ℝ} :
    ReactorRatioFeasible x ↔ ReactorLinearFeasible x ∧ 0 < x 1 ∧ 0 < x 3 ∧ 0 < x 4 := by
  constructor
  · rintro ⟨⟨h3a, h3b⟩, ⟨h1a, h1b⟩, ⟨h4a, h4b⟩, hT, hnn⟩
    have hx3 : 0 < x 3 := by
      refine lt_of_le_of_ne (hnn 3) fun h0 ↦ ?_
      rw [← h0, div_zero] at h3a; linarith
    have hx1 : 0 < x 1 := by
      refine lt_of_le_of_ne (hnn 1) fun h0 ↦ ?_
      rw [← h0, div_zero] at h1a; linarith
    have hx4 : 0 < x 4 := by
      refine lt_of_le_of_ne (hnn 4) fun h0 ↦ ?_
      rw [← h0, div_zero] at h4a; linarith
    refine ⟨⟨⟨(le_div_iff₀ hx3).mp h3a, (div_le_iff₀ hx3).mp h3b⟩,
      ⟨(le_div_iff₀ hx1).mp h1a, (div_le_iff₀ hx1).mp h1b⟩,
      ⟨(le_div_iff₀ hx4).mp h4a, (div_le_iff₀ hx4).mp h4b⟩, hT, hnn⟩, hx1, hx3, hx4⟩
  · rintro ⟨⟨⟨h3a, h3b⟩, ⟨h1a, h1b⟩, ⟨h4a, h4b⟩, hT, hnn⟩, hx1, hx3, hx4⟩
    exact ⟨⟨(le_div_iff₀ hx3).mpr h3a, (div_le_iff₀ hx3).mpr h3b⟩,
      ⟨(le_div_iff₀ hx1).mpr h1a, (div_le_iff₀ hx1).mpr h1b⟩,
      ⟨(le_div_iff₀ hx4).mpr h4a, (div_le_iff₀ hx4).mpr h4b⟩, hT, hnn⟩

/-- Rational coefficient matrix encoding the 12 linear constraints of `ReactorLinearFeasible`. -/
def reactorMatrixQ : Matrix (Fin 12) (Fin 5) ℚ :=
  Matrix.of fun i ↦ match i with
    | 0  => ![0, 0, 0, 10, -1]
    | 1  => ![0, 0, 0, -150, 1]
    | 2  => ![-1, 3 / 4, 0, 0, 0]
    | 3  => ![1, -3, 0, 0, 0]
    | 4  => ![-1, 0, 0, 0, 20]
    | 5  => ![1, 0, 0, 0, -120]
    | 6  => ![1, 0, -11 / 10, 0, 0]
    | 7  => ![-1, 0, 0, 0, 0]
    | 8  => ![0, -1, 0, 0, 0]
    | 9  => ![0, 0, -1, 0, 0]
    | 10 => ![0, 0, 0, -1, 0]
    | 11 => ![0, 0, 0, 0, -1]

/-- Rational matrix representation of `ReactorLinearFeasible`. -/
def reactorMatrix : Matrix (Fin 12) (Fin 5) ℝ :=
  reactorMatrixQ.map (Rat.cast : ℚ → ℝ)

/-- Presentation of `{x | ReactorLinearFeasible x}` as `reactorMatrix.halfspacePolyhedron 0`. -/
theorem reactorLinearFeasible_eq_halfspacePolyhedron :
    {x : Fin 5 → ℝ | ReactorLinearFeasible x} = reactorMatrix.halfspacePolyhedron 0 := by
  ext x
  simp only [Set.mem_ofPred_eq, reactorLinearFeasible_iff, Matrix.mem_halfspacePolyhedron_iff,
    Pi.le_def, Pi.zero_apply]
  constructor
  · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩, ⟨h4, h5⟩, h6, hnn⟩ i
    fin_cases i <;>
      simp [reactorMatrix, reactorMatrixQ, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;>
      linarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 4]
  · intro hA
    have hrow (i : Fin 12) : (reactorMatrix *ᵥ x) i ≤ 0 := hA i
    have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2; have h3 := hrow 3
    have h4 := hrow 4; have h5 := hrow 5; have h6 := hrow 6; have h7 := hrow 7
    have h8 := hrow 8; have h9 := hrow 9; have h10 := hrow 10; have h11 := hrow 11
    simp only [reactorMatrix, reactorMatrixQ, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Fin.sum_univ_five, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Rat.cast_zero, Rat.cast_neg, Rat.cast_one, Rat.cast_div, Rat.cast_ofNat,
      zero_mul, add_zero, zero_add, neg_mul, one_mul] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, by linarith, fun j ↦ ?_⟩
    fin_cases j <;> first
      | exact neg_nonpos.mp h7
      | exact neg_nonpos.mp h8
      | exact neg_nonpos.mp h9
      | exact neg_nonpos.mp h10
      | exact neg_nonpos.mp h11

/-- The linear reactor design region `{x | ReactorLinearFeasible x}` is MILP-representable. -/
theorem isMilpRepresentable_reactorLinearFeasible :
    IsMilpRepresentable {x : Fin 5 → ℝ | ReactorLinearFeasible x} := by
  rw [reactorLinearFeasible_eq_halfspacePolyhedron]
  exact isMilpRepresentable_halfspacePolyhedron ⟨reactorMatrixQ, rfl⟩ 0

/-- The regression C-MICL reactor feasible set combining `ReactorLinearFeasible` with the
conformal outlet requirement `C(x) ⊆ [50, 100]` is MILP-representable for rational-slope affine
`(hHat, uHat)` and positive `uHat` on the linear reactor region. -/
theorem isMilpRepresentable_reactorConformal_affine {a_h a_u : Fin 5 → ℝ}
    (ha_h : ∀ i, ∃ r : ℚ, a_h i = (r : ℝ)) (ha_u : ∀ i, ∃ r : ℚ, a_u i = (r : ℝ))
    (b_h b_u q : ℝ) (hq : 0 ≤ q) (hqRat : ∃ q₀ : ℚ, q = (q₀ : ℝ))
    (hu : ∀ x, ReactorLinearFeasible x → 0 < a_u ⬝ᵥ x + b_u) :
    let hHat := fun (x : Fin 5 → ℝ) ↦ a_h ⬝ᵥ x + b_h
    let uHat := fun (x : Fin 5 → ℝ) ↦ a_u ⬝ᵥ x + b_u
    IsMilpRepresentable {x : Fin 5 → ℝ |
      ReactorLinearFeasible x ∧ regressionConformalSetReal hHat uHat q x ⊆ Set.Icc 50 100} :=
  isMilpRepresentable_regressionConformal_affine ha_h ha_u b_h b_u 50 100 q hq hqRat
    isMilpRepresentable_reactorLinearFeasible hu

/-- Concrete physical design point `![1000, 1000, 1100, 1, 25]` satisfying `ReactorRatioFeasible`,
`ReactorBoxBounds`, and regression conformal feasibility `C(x) ⊆ [50, 100]`. -/
theorem reactor_design_witness :
    let x₀ : Fin 5 → ℝ := ![1000, 1000, 1100, 1, 25]
    ReactorRatioFeasible x₀ ∧ ReactorBoxBounds x₀ ∧
      regressionConformalSetReal (fun _ ↦ 60) (fun _ ↦ 1) 5 x₀ ⊆ Set.Icc 50 100 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [reactorRatioFeasible_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩, by norm_num, fun i ↦ ?_⟩
    fin_cases i <;> norm_num
  · simp only [ReactorBoxBounds, Set.mem_Icc]
    norm_num
  · rw [regressionConformalSetReal_subset_Icc_iff (by norm_num) (by norm_num)]
    norm_num

end ReactorCaseStudy

/-! ### 2. Food Basket Classification Case Study -/

section FoodBasketCaseStudy

/-- Linear procurement cost for a 25-commodity food basket `x : Fin 25 → ℝ`. -/
def basketCost (p x : Fin 25 → ℝ) : ℝ := ∑ m : Fin 25, p m * x m

/-- Desired palatability classes (`good = 2`, `veryGood = 3`) in `Fin 4`. -/
def basketKDes : Finset (Fin 4) := {2, 3}

/-- Undesired palatability classes (`bad = 0`, `regular = 1`) in `Fin 4`. -/
def basketKUnd : Finset (Fin 4) := {0, 1}

lemma basketKDes_disjoint_basketKUnd : Disjoint basketKDes basketKUnd := by
  decide

lemma basketKDes_union_basketKUnd : basketKDes ∪ basketKUnd = Finset.univ := by
  decide

/-- Linear nutritional, fixed-commodity guideline, and nonnegativity constraints for the
25-commodity food basket optimization problem. -/
def BasketLinearFeasible (nutval : Fin 25 → Fin 12 → ℝ) (nutreq : Fin 12 → ℝ)
    (saltIdx sugarIdx : Fin 25) (x : Fin 25 → ℝ) : Prop :=
  (∀ l : Fin 12, nutreq l ≤ ∑ m : Fin 25, nutval m l * x m) ∧
    x saltIdx = 5 ∧ x sugarIdx = 20 ∧ (∀ m : Fin 25, 0 ≤ x m)

/-- Unfolding equivalence for `BasketLinearFeasible`. -/
@[simp, grind =]
lemma basketLinearFeasible_iff {nutval : Fin 25 → Fin 12 → ℝ} {nutreq : Fin 12 → ℝ}
    {saltIdx sugarIdx : Fin 25} {x : Fin 25 → ℝ} :
    BasketLinearFeasible nutval nutreq saltIdx sugarIdx x ↔
      (∀ l : Fin 12, nutreq l ≤ ∑ m : Fin 25, nutval m l * x m) ∧
        x saltIdx = 5 ∧ x sugarIdx = 20 ∧ (∀ m : Fin 25, 0 ≤ x m) :=
  Iff.rfl

/-- Big-$M$ logit desirability constraints over desired categories `basketKDes` and undesired
categories `basketKUnd`. -/
def BasketLogitBigM (y : Fin 4 → ℝ) (M : ℝ) (w : Fin 4 → ℝ) : Prop :=
  (∀ k ∈ basketKDes, IsBinary (w k)) ∧
    (∀ k ∈ basketKDes, ∀ k' ∈ basketKUnd, y k' - y k ≤ M * (1 - w k)) ∧
    1 ≤ ∑ k ∈ basketKDes, w k

/-- Unfolding equivalence for `BasketLogitBigM`. -/
@[simp, grind =]
lemma basketLogitBigM_iff {y : Fin 4 → ℝ} {M : ℝ} {w : Fin 4 → ℝ} :
    BasketLogitBigM y M w ↔
      (∀ k ∈ basketKDes, IsBinary (w k)) ∧
        (∀ k ∈ basketKDes, ∀ k' ∈ basketKUnd, y k' - y k ≤ M * (1 - w k)) ∧
        1 ≤ ∑ k ∈ basketKDes, w k :=
  Iff.rfl

/-- Combined feasible predicate for the food basket problem with learned logit predictor `hHat`. -/
def BasketFeasible (nutval : Fin 25 → Fin 12 → ℝ) (nutreq : Fin 12 → ℝ)
    (saltIdx sugarIdx : Fin 25) (hHat : (Fin 25 → ℝ) → Fin 4 → ℝ) (M : ℝ)
    (x : Fin 25 → ℝ) (w : Fin 4 → ℝ) : Prop :=
  BasketLinearFeasible nutval nutreq saltIdx sugarIdx x ∧ BasketLogitBigM (hHat x) M w

/-- Soundness of `BasketLogitBigM`: feasibility implies that at least one desired palatability
class achieves logit greater than or equal to every undesired class. -/
theorem BasketLogitBigM.exists_desired_ge_undesired {y : Fin 4 → ℝ} {M : ℝ} {w : Fin 4 → ℝ}
    (h : BasketLogitBigM y M w) :
    ∃ k ∈ basketKDes, ∀ k' ∈ basketKUnd, y k' ≤ y k := by
  rcases h with ⟨hbin, hM, hsum⟩
  by_contra hnone
  push Not at hnone
  have hzero : ∀ k ∈ basketKDes, w k = 0 := fun k hk ↦
    (hbin k hk).eq_zero_of_ne_one fun hw1 ↦ by
      obtain ⟨k', hk', hlt⟩ := hnone k hk
      have hle := hM k hk k' hk'
      rw [hw1, sub_self, mul_zero] at hle
      linarith
  rw [Finset.sum_eq_zero hzero] at hsum
  linarith

/-- The linear food basket constraints `BasketLinearFeasible` form an MILP-representable polyhedron
whenever `nutval` is rational-valued. -/
theorem isMilpRepresentable_basketLinearFeasible {nutval : Fin 25 → Fin 12 → ℝ}
    (hnut : ∀ m l, ∃ r : ℚ, nutval m l = (r : ℝ)) (nutreq : Fin 12 → ℝ)
    (saltIdx sugarIdx : Fin 25) :
    IsMilpRepresentable
      {x : Fin 25 → ℝ | BasketLinearFeasible nutval nutreq saltIdx sugarIdx x} := by
  classical
  choose nutQ hnutQ using hnut
  let Aq : Matrix (Fin 12 ⊕ Fin 2 ⊕ Fin 2 ⊕ Fin 25) (Fin 25) ℚ := Matrix.of fun row m ↦
    match row with
    | Sum.inl l => -nutQ m l
    | Sum.inr (Sum.inl 0) => if m = saltIdx then 1 else 0
    | Sum.inr (Sum.inl 1) => if m = saltIdx then -1 else 0
    | Sum.inr (Sum.inr (Sum.inl 0)) => if m = sugarIdx then 1 else 0
    | Sum.inr (Sum.inr (Sum.inl 1)) => if m = sugarIdx then -1 else 0
    | Sum.inr (Sum.inr (Sum.inr m₀)) => if m = m₀ then -1 else 0
  let A : Matrix (Fin 12 ⊕ Fin 2 ⊕ Fin 2 ⊕ Fin 25) (Fin 25) ℝ := Aq.map (Rat.cast : ℚ → ℝ)
  let b : (Fin 12 ⊕ Fin 2 ⊕ Fin 2 ⊕ Fin 25) → ℝ := fun row ↦ match row with
    | Sum.inl l => -nutreq l
    | Sum.inr (Sum.inl 0) => 5
    | Sum.inr (Sum.inl 1) => -5
    | Sum.inr (Sum.inr (Sum.inl 0)) => 20
    | Sum.inr (Sum.inr (Sum.inl 1)) => -20
    | Sum.inr (Sum.inr (Sum.inr _)) => 0
  have heq : {x : Fin 25 → ℝ | BasketLinearFeasible nutval nutreq saltIdx sugarIdx x} =
      A.halfspacePolyhedron b := by
    ext x
    simp only [Set.mem_ofPred_eq, basketLinearFeasible_iff, Matrix.mem_halfspacePolyhedron_iff,
      Pi.le_def, Sum.forall, Fin.forall_fin_two]
    have hnut_row (l : Fin 12) :
        (A *ᵥ x) (Sum.inl l) = -∑ m : Fin 25, nutval m l * x m := by
      simp [A, Aq, Matrix.mulVec, dotProduct, hnutQ, Finset.sum_neg_distrib]
    have hsalt0 : (A *ᵥ x) (Sum.inr (Sum.inl 0)) = x saltIdx := by
      simp [A, Aq, Matrix.mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
    have hsalt1 : (A *ᵥ x) (Sum.inr (Sum.inl 1)) = -x saltIdx := by
      simp [A, Aq, Matrix.mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
    have hsugar0 : (A *ᵥ x) (Sum.inr (Sum.inr (Sum.inl 0))) = x sugarIdx := by
      simp [A, Aq, Matrix.mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
    have hsugar1 : (A *ᵥ x) (Sum.inr (Sum.inr (Sum.inl 1))) = -x sugarIdx := by
      simp [A, Aq, Matrix.mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
    have hnonneg (m₀ : Fin 25) :
        (A *ᵥ x) (Sum.inr (Sum.inr (Sum.inr m₀))) = -x m₀ := by
      simp [A, Aq, Matrix.mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
    simp only [hnut_row, hsalt0, hsalt1, hsugar0, hsugar1, hnonneg, b]
    constructor
    · rintro ⟨hnut_ok, hsalt, hsugar, hnn⟩
      exact ⟨fun l ↦ neg_le_neg (hnut_ok l), ⟨le_of_eq hsalt, neg_le_neg (ge_of_eq hsalt)⟩,
        ⟨le_of_eq hsugar, neg_le_neg (ge_of_eq hsugar)⟩, fun m ↦ neg_nonpos.mpr (hnn m)⟩
    · rintro ⟨hnut_ok, ⟨hs0, hs1⟩, ⟨hg0, hg1⟩, hnn⟩
      exact ⟨fun l ↦ by linarith [hnut_ok l], by linarith, by linarith,
        fun m ↦ by linarith [hnn m]⟩
  rw [heq]
  exact isMilpRepresentable_halfspacePolyhedron ⟨Aq, rfl⟩ b

/-- Concrete 25-commodity food basket instance satisfying `BasketFeasible`,
`SatisfiesClassConformalBigM`, and `classificationConformalSetReal ⊆ basketKDes`. -/
theorem food_basket_witness :
    let nutval : Fin 25 → Fin 12 → ℝ := fun _ _ ↦ 1
    let nutreq : Fin 12 → ℝ := fun _ ↦ 25
    let x₀ : Fin 25 → ℝ := fun m ↦ if m = 0 then 5 else if m = 1 then 20 else 0
    let hHat : (Fin 25 → ℝ) → Fin 4 → ℝ := fun _ ↦ ![0, 0, 2, 1]
    let w₀ : Fin 4 → ℝ := ![0, 0, 1, 1]
    let wLogit : Fin 4 → ℝ := ![0, 0, 1, 0]
    BasketFeasible nutval nutreq 0 1 hHat 8 x₀ wLogit ∧
      SatisfiesClassConformalBigM hHat basketKDes basketKUnd (-1) 8 (1 / 2) x₀ w₀ ∧
      classificationConformalSetReal hHat (-1) x₀ ⊆ (basketKDes : Set (Fin 4)) := by
  refine ⟨⟨⟨fun _ ↦ ?_, by simp, by simp, fun _ ↦ ?_⟩, ?_⟩, ?_, ?_⟩
  · have h01 : (1 : Fin 25) ∈ Finset.univ.erase (0 : Fin 25) :=
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ 1⟩
    have hsum : (∑ m : Fin 25, (1 : ℝ) * (if m = 0 then 5 else if m = 1 then 20 else 0)) = 25 := by
      simp only [one_mul]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 25)),
        ← Finset.add_sum_erase _ _ h01]
      have hrest : ∑ m ∈ (Finset.univ.erase (0 : Fin 25)).erase 1,
          (if m = (0 : Fin 25) then (5 : ℝ) else if m = 1 then 20 else 0) = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by
          have hm1 : m ≠ 1 := (Finset.mem_erase.mp hm).1
          have hm0 : m ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
          simp [hm0, hm1]
      simp [hrest]
      norm_num
    exact le_of_eq hsum.symm
  · dsimp only
    split_ifs <;> norm_num
  · refine ⟨fun k hk ↦ ?_, fun k hk k' hk' ↦ ?_, ?_⟩
    · fin_cases k <;> simp [basketKDes] at hk ⊢
    · fin_cases k <;> fin_cases k' <;> simp [basketKDes, basketKUnd] at hk hk' ⊢ <;> norm_num
    · have hsum : ∑ k ∈ basketKDes, (![0, 0, 1, 0] : Fin 4 → ℝ) k = 1 := by
        simp [basketKDes]
      linarith
  · rw [satisfiesClassConformalBigM_iff]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, ?_, fun k hk ↦ ?_⟩
    · fin_cases k <;> simp
    · fin_cases k <;> norm_num
    · fin_cases k <;> norm_num
    · have hsum : ∑ k ∈ basketKDes, (![0, 0, 1, 1] : Fin 4 → ℝ) k = 2 := by
        simp [basketKDes]; norm_num
      linarith
    · fin_cases k <;> simp [basketKUnd] at hk ⊢
  · rw [classificationConformalSetReal_subset_iff basketKDes_disjoint_basketKUnd
      basketKDes_union_basketKUnd]
    intro k hk
    fin_cases k <;> simp [basketKUnd] at hk ⊢

end FoodBasketCaseStudy

end Papers.arxiv_2506_03531
