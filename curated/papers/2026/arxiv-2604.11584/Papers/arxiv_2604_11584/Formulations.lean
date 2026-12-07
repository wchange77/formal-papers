module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Meng, Andrés Gómez, Rahul Mazumder,
   "Computation of Least Trimmed Squares: A Branch-and-Bound framework with Hyperplane
   Arrangement Enhancements", arXiv:2604.11584 (v1), https://arxiv.org/abs/2604.11584. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-!
# Least Trimmed Squares Formulations, Big-$M$ Equivalence, and Threshold Bands

This module formalizes the base optimization formulations, capped-loss reduction, Big-$M$
reformulation, continuous-relaxation weakness, optimal residual threshold geometry, and the
planar three-point arrangement example for penalized Least Trimmed Squares (LTS) regression
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_11584.rowVec`, `Papers.arxiv_2604_11584.residual`,
  `Papers.arxiv_2604_11584.IsBinaryVec`: Euclidean row vectors, regression residuals, and binary
  indicator vectors with `Bool` and `Finset (Fin n)` equivalences.
* `Papers.arxiv_2604_11584.ltsObj`, `Papers.arxiv_2604_11584.IsLTSOptimal`,
  `Papers.arxiv_2604_11584.cappedLoss`, `Papers.arxiv_2604_11584.cappedLTSObj`,
  `Papers.arxiv_2604_11584.optOutlierInd`, `Papers.arxiv_2604_11584.exists_isLTSOptimal`:
  penalized LTS objective, capped quadratic loss $\phi_{\mathrm{cap}}(r) = \min\{\tfrac{1}{2}r^2,
  \mu\}$, exact reduction over binary outlier indicators, and global minimizer existence for
  $\lambda > 0$.
* `Papers.arxiv_2604_11584.bigMObj`, `Papers.arxiv_2604_11584.IsBigMFeasible`,
  `Papers.arxiv_2604_11584.IsBigMRelaxFeasible`, `Papers.arxiv_2604_11584.IsBigMOptimal`:
  Big-$M$ reformulation, exact equivalence for sufficiently large $M$, and continuous-relaxation
  weakness at $(\beta, w, z) = (0, y, \varepsilon \mathbf{1})$.
* `Papers.arxiv_2604_11584.prop_optimal`, `Papers.arxiv_2604_11584.bandLe`,
  `Papers.arxiv_2604_11584.bandEq`, `Papers.arxiv_2604_11584.bandGe`,
  `Papers.arxiv_2604_11584.ex3_bandEq_inter_empty`,
  `Papers.arxiv_2604_11584.ex3_isLTSOptimal_hom_iff`,
  `Papers.arxiv_2604_11584.ex3_intercept_optimal_iff`: residual threshold optimality, hyperplane
  bands $B_i^\le, B_i^=, B_i^\ge$, and complete analysis of the planar three-point arrangement.

## Source correspondence

Read against `Sections/Introduction.tex` and
`Sections/Mathemetical_Formulation.tex`:
* `Introduction.tex`, Eq. `(1)` (`eq:LTS`) and Eq. `(2)` (`eq:capped_ls`):
  `ltsObj`, `IsLTSOptimal`, `cappedLoss`, `cappedLTSObj`, `optOutlierInd`,
  `isLTSOptimal_iff_cappedLTSObj`, `exists_isLTSOptimal`.
* `Mathemetical_Formulation.tex`, Eq. `(3)` (`eq:LTS_BigM`, lines 12–25):
  `bigMObj`, `IsBigMFeasible`, `IsBigMRelaxFeasible`, `IsBigMOptimal`,
  `isBigMOptimal_of_isLTSOptimal`, `isLTSOptimal_of_isBigMOptimal`,
  `bigMRelax_zero_beta_const`.
* `Mathemetical_Formulation.tex`, Proposition 1 (`prop:optimal`, lines 65–91):
  `prop_optimal_inlier_le`, `prop_optimal_outlier_ge`, `prop_optimal`, `bandLe`, `bandEq`,
  `bandGe`, `ltsObj_update_zero_le_one_of_mem_bandEq`,
  `ltsObj_update_one_le_zero_of_mem_bandLe_union_bandGe`.
* `Mathemetical_Formulation.tex`, Example 1 (`ex:3points`, lines 92–102):
  `ex3X`, `ex3y`, `ex3_bandEq_inter_empty`, `ex3_not_isLTSOptimal_zero`,
  `ex3_isLTSOptimal_hom_iff`, `ex3_intercept_optimal_iff`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Set Topology
open scoped BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2604_11584

/-! ### Euclidean regression carriers and binary outlier indicators -/

/-- The `i`-th row of `X : Matrix (Fin n) (Fin p) ℝ` as a vector in `EuclideanSpace ℝ (Fin p)`. -/
def rowVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (X i)

theorem rowVec_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) :
    rowVec X i = WithLp.toLp 2 (X i) := by rfl

@[simp, grind =]
theorem rowVec_apply {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) (j : Fin p) :
    rowVec X i j = X i j := by rfl

@[simp, grind =]
theorem ofLp_rowVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) :
    (rowVec X i).ofLp = X i := by rfl

@[simp, grind =]
theorem inner_rowVec_left {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (i : Fin n)
    (β : EuclideanSpace ℝ (Fin p)) :
    ⟪rowVec X i, β⟫_ℝ = ∑ j, X i j * β j := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [mul_comm]

@[simp, grind =]
theorem inner_rowVec_right {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (i : Fin n)
    (β : EuclideanSpace ℝ (Fin p)) :
    ⟪β, rowVec X i⟫_ℝ = ∑ j, X i j * β j := by rw [real_inner_comm, inner_rowVec_left]

theorem inner_rowVec_eq_mulVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (i : Fin n)
    (β : EuclideanSpace ℝ (Fin p)) :
    ⟪rowVec X i, β⟫_ℝ = (X *ᵥ β.ofLp) i := by rw [inner_rowVec_left]; rfl

theorem dotProduct_ofLp_self {p : ℕ} (β : EuclideanSpace ℝ (Fin p)) :
    dotProduct β.ofLp β.ofLp = ‖β‖ ^ 2 := by
  have hsq : ‖β‖ ^ 2 = ∑ j, (β j) ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using PiLp.norm_sq_eq_of_L2 (fun _ : Fin p ↦ ℝ) β
  rw [hsq, dotProduct]; exact Finset.sum_congr rfl fun j _ ↦ (sq (β j)).symm

/-- The `i`-th regression residual `y i - ⟪rowVec X i, β⟫_ℝ`. -/
def residual {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (i : Fin n) : ℝ := y i - ⟪rowVec X i, β⟫_ℝ

theorem residual_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    residual X y β i = y i - ⟪rowVec X i, β⟫_ℝ := by rfl

@[simp, grind =]
theorem residual_zero {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (i : Fin n) :
    residual X y 0 i = y i := by simp [residual]

theorem residual_eq_sub_sum {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    residual X y β i = y i - ∑ j, X i j * β j := by rw [residual_def, inner_rowVec_left]

theorem residual_eq_sub_mulVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    residual X y β i = y i - (X *ᵥ β.ofLp) i := by rw [residual_def, inner_rowVec_eq_mulVec]

/-- Predicate stating that every coordinate of `z : Fin n → ℝ` lies in `{0, 1}`. -/
@[expose] def IsBinaryVec {n : ℕ} (z : Fin n → ℝ) : Prop := ∀ i, z i = 0 ∨ z i = 1

theorem isBinaryVec_def {n : ℕ} (z : Fin n → ℝ) :
    IsBinaryVec z = ∀ i, z i = 0 ∨ z i = 1 := by rfl

@[simp, grind =]
theorem isBinaryVec_iff {n : ℕ} {z : Fin n → ℝ} :
    IsBinaryVec z ↔ ∀ i, z i = 0 ∨ z i = 1 := Iff.rfl

theorem isBinaryVec_zero {n : ℕ} : IsBinaryVec (0 : Fin n → ℝ) := fun _ ↦ .inl rfl

theorem isBinaryVec_const_zero {n : ℕ} : IsBinaryVec (fun _ : Fin n ↦ (0 : ℝ)) :=
  fun _ ↦ .inl rfl

theorem isBinaryVec_const_one {n : ℕ} : IsBinaryVec (fun _ : Fin n ↦ (1 : ℝ)) :=
  fun _ ↦ .inr rfl

theorem IsBinaryVec.nonneg {n : ℕ} {z : Fin n → ℝ} (hz : IsBinaryVec z) (i : Fin n) : 0 ≤ z i := by
  rcases hz i with h | h <;> linarith

theorem IsBinaryVec.le_one {n : ℕ} {z : Fin n → ℝ} (hz : IsBinaryVec z) (i : Fin n) : z i ≤ 1 := by
  rcases hz i with h | h <;> linarith

theorem IsBinaryVec.mem_Icc {n : ℕ} {z : Fin n → ℝ} (hz : IsBinaryVec z) (i : Fin n) :
    z i ∈ Set.Icc (0 : ℝ) 1 := ⟨hz.nonneg i, hz.le_one i⟩

theorem IsBinaryVec.one_sub_sq_eq {n : ℕ} {z : Fin n → ℝ} (hz : IsBinaryVec z) (i : Fin n) :
    (1 - z i) ^ 2 = 1 - z i := by rcases hz i with h | h <;> simp [h]

theorem IsBinaryVec.update_zero {n : ℕ} {z : Fin n → ℝ} (hz : IsBinaryVec z) (i : Fin n) :
    IsBinaryVec (Function.update z i 0) := fun j ↦ by
  by_cases hji : j = i
  · subst hji; simp
  · simpa [Function.update_of_ne hji] using hz j

theorem IsBinaryVec.update_one {n : ℕ} {z : Fin n → ℝ} (hz : IsBinaryVec z) (i : Fin n) :
    IsBinaryVec (Function.update z i 1) := fun j ↦ by
  by_cases hji : j = i
  · subst hji; simp
  · simpa [Function.update_of_ne hji] using hz j

/-- Real `{0, 1}` indicator vector associated to `b : Fin n → Bool`. -/
def boolIndicator {n : ℕ} (b : Fin n → Bool) : Fin n → ℝ := fun i ↦ if b i then 1 else 0

@[simp, grind =]
theorem boolIndicator_apply {n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    boolIndicator b i = if b i then 1 else 0 := by rfl

theorem isBinaryVec_boolIndicator {n : ℕ} (b : Fin n → Bool) : IsBinaryVec (boolIndicator b) :=
  fun i ↦ by cases b i <;> simp

/-- Equivalence between `{z : Fin n → ℝ // IsBinaryVec z}` and `Fin n → Bool`. -/
def binaryVecEquivBool (n : ℕ) : {z : Fin n → ℝ // IsBinaryVec z} ≃ (Fin n → Bool) where
  toFun z i := decide (z.1 i = 1)
  invFun b := ⟨boolIndicator b, isBinaryVec_boolIndicator b⟩
  left_inv z := by ext i; rcases z.2 i with h | h <;> simp [boolIndicator, h]
  right_inv b := by ext i; cases h : b i <;> simp [boolIndicator, h]

/-- Real `{0, 1}` indicator vector of an outlier set `S : Finset (Fin n)`. -/
def setIndicator {n : ℕ} (S : Finset (Fin n)) : Fin n → ℝ := fun i ↦ if i ∈ S then 1 else 0

@[simp, grind =]
theorem setIndicator_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    setIndicator S i = if i ∈ S then 1 else 0 := by rfl

theorem isBinaryVec_setIndicator {n : ℕ} (S : Finset (Fin n)) : IsBinaryVec (setIndicator S) :=
  fun i ↦ by by_cases hi : i ∈ S <;> simp [hi]

/-- Outlier index set `{i : Fin n | z i = 1}` of `z : Fin n → ℝ`. -/
def outlierFinset {n : ℕ} (z : Fin n → ℝ) : Finset (Fin n) := Finset.univ.filter fun i ↦ z i = 1

@[simp, grind =]
theorem mem_outlierFinset_iff {n : ℕ} {z : Fin n → ℝ} {i : Fin n} :
    i ∈ outlierFinset z ↔ z i = 1 := by simp [outlierFinset]

/-- Equivalence between `{z : Fin n → ℝ // IsBinaryVec z}` and `Finset (Fin n)`. -/
def binaryVecEquivFinset (n : ℕ) : {z : Fin n → ℝ // IsBinaryVec z} ≃ Finset (Fin n) where
  toFun z := outlierFinset z.1
  invFun S := ⟨setIndicator S, isBinaryVec_setIndicator S⟩
  left_inv z := by ext i; rcases z.2 i with h | h <;> simp [setIndicator, h]
  right_inv S := by ext i; by_cases hi : i ∈ S <;> simp [setIndicator, hi]

/-! ### Penalized Least Trimmed Squares and capped quadratic loss -/

/-- Penalized Least Trimmed Squares mixed-integer objective. -/
def ltsObj {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (z : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ i, (residual X y β i) ^ 2 * (1 - z i)) + (lam / 2) * ‖β‖ ^ 2 + μ * ∑ i, z i

theorem ltsObj_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (z : Fin n → ℝ) :
    ltsObj X y lam μ β z =
      (1 / 2 : ℝ) * (∑ i, (residual X y β i) ^ 2 * (1 - z i)) + (lam / 2) * ‖β‖ ^ 2 +
        μ * ∑ i, z i := by rfl

theorem ltsObj_eq_sum_term {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (z : Fin n → ℝ) :
    ltsObj X y lam μ β z =
      (∑ i, ((1 / 2 : ℝ) * (residual X y β i) ^ 2 * (1 - z i) + μ * z i)) +
        (lam / 2) * ‖β‖ ^ 2 := by
  rw [ltsObj_def, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  simp_rw [mul_assoc]; ring

theorem ltsObj_update_one_sub_zero {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam μ : ℝ) (β : EuclideanSpace ℝ (Fin p)) (z : Fin n → ℝ) (i : Fin n) :
    ltsObj X y lam μ β (Function.update z i 1) - ltsObj X y lam μ β (Function.update z i 0) =
      μ - (1 / 2 : ℝ) * (residual X y β i) ^ 2 := by
  classical
  simp only [ltsObj_eq_sum_term, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Function.update_of_ne hji]
  · simp

/-- Global optimality predicate for `(β, z)` in penalized LTS over binary `z`. -/
@[expose]
def IsLTSOptimal {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (z : Fin n → ℝ) : Prop :=
  IsBinaryVec z ∧
    ∀ (β' : EuclideanSpace ℝ (Fin p)) (z' : Fin n → ℝ),
      IsBinaryVec z' → ltsObj X y lam μ β z ≤ ltsObj X y lam μ β' z'

theorem isLTSOptimal_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (z : Fin n → ℝ) :
    IsLTSOptimal X y lam μ β z =
      (IsBinaryVec z ∧
        ∀ (β' : EuclideanSpace ℝ (Fin p)) (z' : Fin n → ℝ),
          IsBinaryVec z' → ltsObj X y lam μ β z ≤ ltsObj X y lam μ β' z') := by rfl

@[simp, grind =]
theorem isLTSOptimal_iff {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {lam μ : ℝ}
    {β : EuclideanSpace ℝ (Fin p)} {z : Fin n → ℝ} :
    IsLTSOptimal X y lam μ β z ↔
      IsBinaryVec z ∧
        ∀ (β' : EuclideanSpace ℝ (Fin p)) (z' : Fin n → ℝ),
          IsBinaryVec z' → ltsObj X y lam μ β z ≤ ltsObj X y lam μ β' z' := Iff.rfl

/-- Capped quadratic loss `ϕ_cap(r) = min((1 / 2) * r ^ 2, μ)`. -/
def cappedLoss (μ r : ℝ) : ℝ := min ((1 / 2 : ℝ) * r ^ 2) μ

theorem cappedLoss_def (μ r : ℝ) : cappedLoss μ r = min ((1 / 2 : ℝ) * r ^ 2) μ := by rfl

@[simp, grind =]
theorem cappedLoss_neg (μ r : ℝ) : cappedLoss μ (-r) = cappedLoss μ r := by simp [cappedLoss]

theorem cappedLoss_le_mu (μ r : ℝ) : cappedLoss μ r ≤ μ := min_le_right _ _

theorem cappedLoss_le_half_sq (μ r : ℝ) : cappedLoss μ r ≤ (1 / 2 : ℝ) * r ^ 2 := min_le_left _ _

/-- Reduced capped-loss LTS objective `∑ i, cappedLoss μ (residual X y β i) + (lam / 2) * ‖β‖ ^ 2`.
-/
def cappedLTSObj {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (∑ i, cappedLoss μ (residual X y β i)) + (lam / 2) * ‖β‖ ^ 2

theorem cappedLTSObj_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    cappedLTSObj X y lam μ β =
      (∑ i, cappedLoss μ (residual X y β i)) + (lam / 2) * ‖β‖ ^ 2 := by rfl

theorem continuous_cappedLTSObj {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam μ : ℝ) : Continuous (cappedLTSObj X y lam μ) := by
  refine (continuous_finsetSum Finset.univ fun i _ ↦ ?_).add
    (continuous_const.mul (continuous_norm.pow 2))
  exact ((continuous_const.mul (continuous_pow 2)).min continuous_const).comp
    (continuous_const.sub (continuous_const.inner continuous_id))

/-- Explicit binary outlier indicator minimizing `z ↦ ltsObj X y lam μ β z` for fixed `β`. -/
def optOutlierInd {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (μ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) : Fin n → ℝ :=
  fun i ↦ if μ < (1 / 2 : ℝ) * (residual X y β i) ^ 2 then 1 else 0

@[simp, grind =]
theorem optOutlierInd_apply {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (μ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    optOutlierInd X y μ β i =
      if μ < (1 / 2 : ℝ) * (residual X y β i) ^ 2 then 1 else 0 := by rfl

theorem isBinaryVec_optOutlierInd {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (μ : ℝ) (β : EuclideanSpace ℝ (Fin p)) : IsBinaryVec (optOutlierInd X y μ β) := by
  intro i; simp only [optOutlierInd_apply]; split_ifs <;> simp

theorem cappedLTSObj_le_ltsObj_of_mem_Icc {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam μ : ℝ) (β : EuclideanSpace ℝ (Fin p)) {z : Fin n → ℝ}
    (hz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1) :
    cappedLTSObj X y lam μ β ≤ ltsObj X y lam μ β z := by
  rw [cappedLTSObj_def, ltsObj_eq_sum_term]; gcongr with i
  have ⟨hz0, hz1⟩ := hz i
  have h1 := cappedLoss_le_half_sq μ (residual X y β i)
  have h2 := cappedLoss_le_mu μ (residual X y β i)
  nlinarith

theorem cappedLTSObj_le_ltsObj {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam μ : ℝ) (β : EuclideanSpace ℝ (Fin p)) {z : Fin n → ℝ} (hz : IsBinaryVec z) :
    cappedLTSObj X y lam μ β ≤ ltsObj X y lam μ β z :=
  cappedLTSObj_le_ltsObj_of_mem_Icc X y lam μ β hz.mem_Icc

@[simp, grind =]
theorem ltsObj_optOutlierInd {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam μ : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    ltsObj X y lam μ β (optOutlierInd X y μ β) = cappedLTSObj X y lam μ β := by
  rw [ltsObj_eq_sum_term, cappedLTSObj_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [optOutlierInd_apply, cappedLoss_def]
  split_ifs with h
  · rw [min_eq_right h.le]; ring
  · rw [min_eq_left (not_lt.mp h)]; ring

/-- Exact reduction over binary indicators. -/
theorem isLeast_ltsObj_binary {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam μ : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    IsLeast (ltsObj X y lam μ β '' {z | IsBinaryVec z}) (cappedLTSObj X y lam μ β) :=
  ⟨⟨optOutlierInd X y μ β, isBinaryVec_optOutlierInd X y μ β, ltsObj_optOutlierInd X y lam μ β⟩,
    fun _ ⟨_, hz, hfz⟩ ↦ hfz ▸ cappedLTSObj_le_ltsObj X y lam μ β hz⟩

theorem ltsObj_eq_cappedLTSObj_iff {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam μ : ℝ) (β : EuclideanSpace ℝ (Fin p)) {z : Fin n → ℝ} (hz : IsBinaryVec z) :
    ltsObj X y lam μ β z = cappedLTSObj X y lam μ β ↔
      ∀ i, (z i = 0 → (1 / 2 : ℝ) * (residual X y β i) ^ 2 ≤ μ) ∧
           (z i = 1 → μ ≤ (1 / 2 : ℝ) * (residual X y β i) ^ 2) := by
  rw [ltsObj_eq_sum_term, cappedLTSObj_def]
  have hle : ∀ i ∈ Finset.univ, cappedLoss μ (residual X y β i) ≤
      (1 / 2 : ℝ) * (residual X y β i) ^ 2 * (1 - z i) + μ * z i := fun i _ ↦ by
    rcases hz i with hi | hi <;> simp only [hi]
    · simpa using cappedLoss_le_half_sq μ (residual X y β i)
    · simpa using cappedLoss_le_mu μ (residual X y β i)
  constructor
  · intro heq i
    have hsum : ∑ j, ((1 / 2 : ℝ) * (residual X y β j) ^ 2 * (1 - z j) + μ * z j -
        cappedLoss μ (residual X y β j)) = 0 := by rw [Finset.sum_sub_distrib]; linarith
    have hi_eq := sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j hj ↦ sub_nonneg.mpr (hle j hj))).mp hsum i (Finset.mem_univ i))
    constructor <;> intro hzi
    · simp only [hzi, sub_zero, mul_one, mul_zero, add_zero, cappedLoss_def] at hi_eq
      linarith [min_le_right ((1 / 2 : ℝ) * (residual X y β i) ^ 2) μ]
    · simp only [hzi, sub_self, mul_zero, mul_one, zero_add, cappedLoss_def] at hi_eq
      linarith [min_le_left ((1 / 2 : ℝ) * (residual X y β i) ^ 2) μ]
  · intro h; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases hz i with hi | hi
    · simp only [hi, sub_zero, mul_one, mul_zero, add_zero, cappedLoss_def]
      exact (min_eq_left ((h i).1 hi)).symm
    · simp only [hi, sub_self, mul_zero, zero_add, mul_one, cappedLoss_def]
      exact (min_eq_right ((h i).2 hi)).symm

theorem isLTSOptimal_iff_cappedLTSObj {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam μ : ℝ) (β : EuclideanSpace ℝ (Fin p)) (z : Fin n → ℝ) :
    IsLTSOptimal X y lam μ β z ↔
      (∀ β', cappedLTSObj X y lam μ β ≤ cappedLTSObj X y lam μ β') ∧
        IsBinaryVec z ∧ ltsObj X y lam μ β z = cappedLTSObj X y lam μ β := by
  constructor
  · rintro ⟨hz, hopt⟩
    have hle : ltsObj X y lam μ β z ≤ cappedLTSObj X y lam μ β := by
      rw [← ltsObj_optOutlierInd X y lam μ β]
      exact hopt β (optOutlierInd X y μ β) (isBinaryVec_optOutlierInd X y μ β)
    have heq := le_antisymm hle (cappedLTSObj_le_ltsObj X y lam μ β hz)
    refine ⟨fun β' ↦ ?_, hz, heq⟩
    rw [← heq, ← ltsObj_optOutlierInd X y lam μ β']
    exact hopt β' (optOutlierInd X y μ β') (isBinaryVec_optOutlierInd X y μ β')
  · rintro ⟨hmin, hz, heq⟩
    refine ⟨hz, fun β' z' hz' ↦ ?_⟩
    rw [heq]; exact (hmin β').trans (cappedLTSObj_le_ltsObj X y lam μ β' hz')

theorem exists_min_cappedLTSObj {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (μ : ℝ) :
    ∃ β : EuclideanSpace ℝ (Fin p), ∀ β', cappedLTSObj X y lam μ β ≤ cappedLTSObj X y lam μ β' := by
  let c₀ : ℝ := cappedLTSObj X y lam μ 0
  let B : ℝ := (n : ℝ) * min 0 μ
  let R : ℝ := Real.sqrt (max 0 ((2 / lam) * (c₀ - B)))
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  obtain ⟨β, _, hβ_min⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin p)) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR_nonneg⟩ (continuous_cappedLTSObj X y lam μ).continuousOn
  refine ⟨β, fun β' ↦ ?_⟩
  by_cases hball : β' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R
  · exact hβ_min hball
  · have hβ0 : cappedLTSObj X y lam μ β ≤ c₀ := hβ_min (Metric.mem_closedBall_self hR_nonneg)
    have hnorm : R < ‖β'‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hball
    have hsq : R ^ 2 < ‖β'‖ ^ 2 := sq_lt_sq' (by linarith) hnorm
    have hR_sq : (2 / lam) * (c₀ - B) ≤ R ^ 2 := by
      rw [Real.sq_sqrt (le_max_left _ _)]; exact le_max_right _ _
    have hsum_lb : B ≤ ∑ i, cappedLoss μ (residual X y β' i) := by
      have : ∑ _i : Fin n, min 0 μ ≤ ∑ i, cappedLoss μ (residual X y β' i) :=
        Finset.sum_le_sum fun i _ ↦ min_le_min_right μ (by positivity)
      simpa [B] using this
    have hpen : c₀ - B < (lam / 2) * ‖β'‖ ^ 2 := by
      have h2 := mul_lt_mul_of_pos_left (hR_sq.trans_lt hsq) (by positivity : 0 < lam / 2)
      have hcancel : (lam / 2) * ((2 / lam) * (c₀ - B)) = c₀ - B := by field_simp [hlam.ne']
      linarith
    have hlt' : cappedLTSObj X y lam μ β < cappedLTSObj X y lam μ β' := by
      rw [cappedLTSObj_def]
      calc cappedLTSObj X y lam μ β ≤ c₀ := hβ0
        _ < B + (lam / 2) * ‖β'‖ ^ 2 := by linarith
        _ ≤ (∑ i, cappedLoss μ (residual X y β' i)) + (lam / 2) * ‖β'‖ ^ 2 :=
          add_le_add_left hsum_lb _
    exact hlt'.le

theorem exists_isLTSOptimal {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (μ : ℝ) :
    ∃ (β : EuclideanSpace ℝ (Fin p)) (z : Fin n → ℝ), IsLTSOptimal X y lam μ β z := by
  obtain ⟨β, hβ⟩ := exists_min_cappedLTSObj X y hlam μ
  refine ⟨β, optOutlierInd X y μ β, ?_⟩
  rw [isLTSOptimal_iff_cappedLTSObj]
  exact ⟨hβ, isBinaryVec_optOutlierInd X y μ β, ltsObj_optOutlierInd X y lam μ β⟩

/-! ### Big-$M$ mixed-integer quadratic formulation and continuous relaxation -/

/-- Big-$M$ reformulation objective. -/
def bigMObj {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (w z : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ i, (residual X y β i - w i) ^ 2) + (lam / 2) * ‖β‖ ^ 2 + μ * ∑ i, z i

theorem bigMObj_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (w z : Fin n → ℝ) :
    bigMObj X y lam μ β w z =
      (1 / 2 : ℝ) * (∑ i, (residual X y β i - w i) ^ 2) + (lam / 2) * ‖β‖ ^ 2 +
        μ * ∑ i, z i := by rfl

/-- Mixed-integer Big-`M` feasibility: `z ∈ {0, 1}^n` and `-M z_i ≤ w_i ≤ M z_i`. -/
def IsBigMFeasible {n : ℕ} (M : ℝ) (w z : Fin n → ℝ) : Prop :=
  IsBinaryVec z ∧ ∀ i, -M * z i ≤ w i ∧ w i ≤ M * z i

@[simp, grind =]
theorem isBigMFeasible_iff {n : ℕ} {M : ℝ} {w z : Fin n → ℝ} :
    IsBigMFeasible M w z ↔ IsBinaryVec z ∧ ∀ i, -M * z i ≤ w i ∧ w i ≤ M * z i := Iff.rfl

/-- Continuous Big-`M` relaxation feasibility: `z ∈ [0, 1]^n` and `-M z_i ≤ w_i ≤ M z_i`. -/
def IsBigMRelaxFeasible {n : ℕ} (M : ℝ) (w z : Fin n → ℝ) : Prop :=
  ∀ i, z i ∈ Set.Icc (0 : ℝ) 1 ∧ -M * z i ≤ w i ∧ w i ≤ M * z i

@[simp, grind =]
theorem isBigMRelaxFeasible_iff {n : ℕ} {M : ℝ} {w z : Fin n → ℝ} :
    IsBigMRelaxFeasible M w z ↔
      ∀ i, z i ∈ Set.Icc (0 : ℝ) 1 ∧ -M * z i ≤ w i ∧ w i ≤ M * z i := Iff.rfl

theorem IsBigMFeasible.isBigMRelaxFeasible {n : ℕ} {M : ℝ} {w z : Fin n → ℝ}
    (h : IsBigMFeasible M w z) : IsBigMRelaxFeasible M w z :=
  fun i ↦ ⟨h.1.mem_Icc i, h.2 i⟩

/-- Global optimality predicate for the mixed-integer Big-`M` formulation `(3)`. -/
def IsBigMOptimal {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ M : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (w z : Fin n → ℝ) : Prop :=
  IsBigMFeasible M w z ∧
    ∀ (β' : EuclideanSpace ℝ (Fin p)) (w' z' : Fin n → ℝ),
      IsBigMFeasible M w' z' → bigMObj X y lam μ β w z ≤ bigMObj X y lam μ β' w' z'

@[simp, grind =]
theorem isBigMOptimal_iff {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ}
    {lam μ M : ℝ} {β : EuclideanSpace ℝ (Fin p)} {w z : Fin n → ℝ} :
    IsBigMOptimal X y lam μ M β w z ↔
      IsBigMFeasible M w z ∧
        ∀ (β' : EuclideanSpace ℝ (Fin p)) (w' z' : Fin n → ℝ),
          IsBigMFeasible M w' z' → bigMObj X y lam μ β w z ≤ bigMObj X y lam μ β' w' z' :=
  Iff.rfl

theorem ltsObj_le_bigMObj_of_zero_on_inliers {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam μ : ℝ) (β : EuclideanSpace ℝ (Fin p)) {w z : Fin n → ℝ}
    (hz : IsBinaryVec z) (hw : ∀ i, z i = 0 → w i = 0) :
    ltsObj X y lam μ β z ≤ bigMObj X y lam μ β w z := by
  rw [ltsObj_def, bigMObj_def]; gcongr with i
  rcases hz i with hi | hi
  · rw [hi, hw i hi]; ring_nf; rfl
  · rw [hi, sub_self, mul_zero]; exact sq_nonneg _

theorem ltsObj_le_bigMObj_of_isBigMFeasible {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam μ : ℝ) {M : ℝ} (β : EuclideanSpace ℝ (Fin p)) {w z : Fin n → ℝ}
    (h : IsBigMFeasible M w z) :
    ltsObj X y lam μ β z ≤ bigMObj X y lam μ β w z := by
  refine ltsObj_le_bigMObj_of_zero_on_inliers X y lam μ β h.1 fun i hi ↦ ?_
  have ⟨h1, h2⟩ := h.2 i; rw [hi, mul_zero] at h1 h2; linarith

theorem bigMObj_mul_residual {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam μ : ℝ) (β : EuclideanSpace ℝ (Fin p)) {z : Fin n → ℝ} (hz : IsBinaryVec z) :
    bigMObj X y lam μ β (fun i ↦ z i * residual X y β i) z = ltsObj X y lam μ β z := by
  rw [bigMObj_def, ltsObj_def]
  have hsum : ∑ i, (residual X y β i - z i * residual X y β i) ^ 2 =
      ∑ i, (residual X y β i) ^ 2 * (1 - z i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc (residual X y β i - z i * residual X y β i) ^ 2
          = (residual X y β i) ^ 2 * (1 - z i) ^ 2 := by ring
      _ = (residual X y β i) ^ 2 * (1 - z i) := by rw [hz.one_sub_sq_eq i]
  rw [hsum]

theorem isBigMFeasible_mul_residual {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (M : ℝ) (β : EuclideanSpace ℝ (Fin p)) {z : Fin n → ℝ} (hz : IsBinaryVec z)
    (hres : ∀ i, |residual X y β i| ≤ M) :
    IsBigMFeasible M (fun i ↦ z i * residual X y β i) z := by
  refine ⟨hz, fun i ↦ ?_⟩
  rcases hz i with hi | hi
  · simp [hi]
  · have := abs_le.mp (hres i); simp only [hi, mul_one, one_mul]; exact ⟨by linarith, by linarith⟩

theorem isBigMOptimal_of_isLTSOptimal {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam μ : ℝ) {M : ℝ} {β : EuclideanSpace ℝ (Fin p)} {z : Fin n → ℝ}
    (hopt : IsLTSOptimal X y lam μ β z) (hres : ∀ i, |residual X y β i| ≤ M) :
    IsBigMOptimal X y lam μ M β (fun i ↦ z i * residual X y β i) z ∧
      bigMObj X y lam μ β (fun i ↦ z i * residual X y β i) z = ltsObj X y lam μ β z := by
  have hval := bigMObj_mul_residual X y lam μ β hopt.1
  refine ⟨⟨isBigMFeasible_mul_residual X y M β hopt.1 hres, fun β' w' z' hfeas' ↦ ?_⟩, hval⟩
  rw [hval]
  exact (hopt.2 β' z' hfeas'.1).trans (ltsObj_le_bigMObj_of_isBigMFeasible X y lam μ β' hfeas')

theorem isLTSOptimal_of_isBigMOptimal {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam μ : ℝ) {M : ℝ} {βStar : EuclideanSpace ℝ (Fin p)} {zStar : Fin n → ℝ}
    (hoptStar : IsLTSOptimal X y lam μ βStar zStar)
    (hresStar : ∀ i, |residual X y βStar i| ≤ M)
    {β : EuclideanSpace ℝ (Fin p)} {w z : Fin n → ℝ}
    (hBM : IsBigMOptimal X y lam μ M β w z) :
    IsLTSOptimal X y lam μ β z ∧
      w = (fun i ↦ z i * residual X y β i) ∧
      bigMObj X y lam μ β w z = ltsObj X y lam μ βStar zStar := by
  have hfeasStar := isBigMFeasible_mul_residual X y M βStar hoptStar.1 hresStar
  have hle1 : bigMObj X y lam μ β w z ≤ ltsObj X y lam μ βStar zStar := by
    rw [← bigMObj_mul_residual X y lam μ βStar hoptStar.1]; exact hBM.2 βStar _ zStar hfeasStar
  have hle2 := hoptStar.2 β z hBM.1.1
  have hle3 := ltsObj_le_bigMObj_of_isBigMFeasible X y lam μ β hBM.1
  have heq_val : bigMObj X y lam μ β w z = ltsObj X y lam μ βStar zStar := by linarith
  have heq_lts : ltsObj X y lam μ β z = bigMObj X y lam μ β w z := by linarith
  refine ⟨⟨hBM.1.1, fun β' z' hz' ↦ by linarith [hoptStar.2 β' z' hz']⟩, ?_, heq_val⟩
  ext i
  have hsum_zero : ∑ j, ((residual X y β j - w j) ^ 2 -
      (residual X y β j) ^ 2 * (1 - z j)) = 0 := by
    rw [Finset.sum_sub_distrib, ltsObj_def, bigMObj_def] at *; linarith
  have hterm_nonneg : ∀ j ∈ Finset.univ,
      0 ≤ (residual X y β j - w j) ^ 2 - (residual X y β j) ^ 2 * (1 - z j) := fun j _ ↦ by
    rcases hBM.1.1 j with hj | hj
    · have ⟨h1, h2⟩ := hBM.1.2 j; rw [hj, mul_zero] at h1 h2
      have hw0 : w j = 0 := by linarith
      simp [hj, hw0]
    · rw [hj, sub_self, mul_zero, sub_zero]; positivity
  have hi_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero i
    (Finset.mem_univ i)
  rcases hBM.1.1 i with hi | hi
  · have ⟨h1, h2⟩ := hBM.1.2 i; rw [hi, mul_zero] at h1 h2; simp [hi]; linarith
  · simp only [hi, sub_self, mul_zero, sub_zero, sq_eq_zero_iff, one_mul] at hi_zero ⊢; linarith

theorem bigMRelax_zero_beta_const {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam μ : ℝ) {M ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hy : ∀ i, |y i| ≤ M * ε) :
    IsBigMRelaxFeasible M y (fun _ ↦ ε) ∧
      bigMObj X y lam μ 0 y (fun _ ↦ ε) = μ * (n : ℝ) * ε := by
  refine ⟨fun i ↦ ⟨⟨hε0, hε1⟩, ?_⟩, ?_⟩
  · have := abs_le.mp (hy i); exact ⟨by linarith, by linarith⟩
  · simp [bigMObj]; ring

/-! ### Residual threshold optimality, hyperplane bands, and planar three-point arrangement -/

theorem prop_optimal_inlier_le {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ}
    {lam μ : ℝ} (hμ : 0 ≤ μ) {β : EuclideanSpace ℝ (Fin p)} {z : Fin n → ℝ}
    (hopt : IsLTSOptimal X y lam μ β z) {i : Fin n} (hzi : z i = 0) :
    |residual X y β i| ≤ Real.sqrt (2 * μ) := by
  have hup0 : Function.update z i 0 = z := Function.update_eq_self_iff.mpr hzi.symm
  have hle := hopt.2 β (Function.update z i 1) (hopt.1.update_one i)
  have hdiff := ltsObj_update_one_sub_zero X y lam μ β z i
  rw [hup0] at hdiff
  have hsq : (residual X y β i) ^ 2 ≤ 2 * μ := by linarith
  have hrt : (Real.sqrt (2 * μ)) ^ 2 = 2 * μ := Real.sq_sqrt (mul_nonneg zero_le_two hμ)
  exact abs_le.mpr (abs_le_of_sq_le_sq' (by linarith) (Real.sqrt_nonneg _))

theorem prop_optimal_outlier_ge {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ}
    {lam μ : ℝ} (hμ : 0 ≤ μ) {β : EuclideanSpace ℝ (Fin p)} {z : Fin n → ℝ}
    (hopt : IsLTSOptimal X y lam μ β z) {i : Fin n} (hzi : z i = 1) :
    Real.sqrt (2 * μ) ≤ |residual X y β i| := by
  have hup1 : Function.update z i 1 = z := Function.update_eq_self_iff.mpr hzi.symm
  have hle := hopt.2 β (Function.update z i 0) (hopt.1.update_zero i)
  have hdiff := ltsObj_update_one_sub_zero X y lam μ β z i
  rw [hup1] at hdiff
  have hsq : 2 * μ ≤ (residual X y β i) ^ 2 := by linarith
  have hrt : (Real.sqrt (2 * μ)) ^ 2 = 2 * μ := Real.sq_sqrt (mul_nonneg zero_le_two hμ)
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) (abs_nonneg _)).mp (by rw [hrt, sq_abs]; exact hsq)

theorem prop_optimal {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {lam μ : ℝ}
    (hμ : 0 ≤ μ) {β : EuclideanSpace ℝ (Fin p)} {z : Fin n → ℝ}
    (hopt : IsLTSOptimal X y lam μ β z) (i : Fin n) :
    (z i = 0 → |residual X y β i| ≤ Real.sqrt (2 * μ)) ∧
      (z i = 1 → Real.sqrt (2 * μ) ≤ |residual X y β i|) :=
  ⟨prop_optimal_inlier_le hμ hopt, prop_optimal_outlier_ge hμ hopt⟩

/-- Lower outlier halfspace `ℋ_i^≤ = {β | ⟪x_i, β⟫ ≤ y_i - √(2μ)}` where `y_i - x_iᵀ β ≥ √(2μ)`. -/
def bandLe {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (μ : ℝ) (i : Fin n) :
    Set (EuclideanSpace ℝ (Fin p)) := {β | ⟪rowVec X i, β⟫_ℝ ≤ y i - Real.sqrt (2 * μ)}

theorem bandLe_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (μ : ℝ) (i : Fin n) :
    bandLe X y μ i = {β | ⟪rowVec X i, β⟫_ℝ ≤ y i - Real.sqrt (2 * μ)} := by rfl

@[simp, grind =]
theorem mem_bandLe_iff {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {μ : ℝ}
    {i : Fin n} {β : EuclideanSpace ℝ (Fin p)} :
    β ∈ bandLe X y μ i ↔ ⟪rowVec X i, β⟫_ℝ ≤ y i - Real.sqrt (2 * μ) := Iff.rfl

theorem mem_bandLe_iff_residual {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {μ : ℝ}
    {i : Fin n} {β : EuclideanSpace ℝ (Fin p)} :
    β ∈ bandLe X y μ i ↔ Real.sqrt (2 * μ) ≤ residual X y β i := by
  rw [mem_bandLe_iff, residual_def]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Central inlier slab `ℋ_i^= = {β | y_i - √(2μ) ≤ ⟪x_i, β⟫ ≤ y_i + √(2μ)}`. -/
def bandEq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (μ : ℝ) (i : Fin n) :
    Set (EuclideanSpace ℝ (Fin p)) :=
  {β | y i - Real.sqrt (2 * μ) ≤ ⟪rowVec X i, β⟫_ℝ ∧
       ⟪rowVec X i, β⟫_ℝ ≤ y i + Real.sqrt (2 * μ)}

theorem bandEq_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (μ : ℝ) (i : Fin n) :
    bandEq X y μ i =
      {β | y i - Real.sqrt (2 * μ) ≤ ⟪rowVec X i, β⟫_ℝ ∧
           ⟪rowVec X i, β⟫_ℝ ≤ y i + Real.sqrt (2 * μ)} := by rfl

@[simp, grind =]
theorem mem_bandEq_iff {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {μ : ℝ}
    {i : Fin n} {β : EuclideanSpace ℝ (Fin p)} :
    β ∈ bandEq X y μ i ↔
      y i - Real.sqrt (2 * μ) ≤ ⟪rowVec X i, β⟫_ℝ ∧
        ⟪rowVec X i, β⟫_ℝ ≤ y i + Real.sqrt (2 * μ) := Iff.rfl

theorem mem_bandEq_iff_abs_residual {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ}
    {μ : ℝ} {i : Fin n} {β : EuclideanSpace ℝ (Fin p)} :
    β ∈ bandEq X y μ i ↔ |residual X y β i| ≤ Real.sqrt (2 * μ) := by
  rw [mem_bandEq_iff, residual_def, abs_le]
  exact ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
    fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩

/-- Upper outlier halfspace `ℋ_i^≥ = {β | y_i + √(2μ) ≤ ⟪x_i, β⟫}` where `y_i - x_iᵀ β ≤ -√(2μ)`. -/
def bandGe {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (μ : ℝ) (i : Fin n) :
    Set (EuclideanSpace ℝ (Fin p)) := {β | y i + Real.sqrt (2 * μ) ≤ ⟪rowVec X i, β⟫_ℝ}

theorem bandGe_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (μ : ℝ) (i : Fin n) :
    bandGe X y μ i = {β | y i + Real.sqrt (2 * μ) ≤ ⟪rowVec X i, β⟫_ℝ} := by rfl

@[simp, grind =]
theorem mem_bandGe_iff {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {μ : ℝ}
    {i : Fin n} {β : EuclideanSpace ℝ (Fin p)} :
    β ∈ bandGe X y μ i ↔ y i + Real.sqrt (2 * μ) ≤ ⟪rowVec X i, β⟫_ℝ := Iff.rfl

theorem mem_bandGe_iff_residual {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {μ : ℝ}
    {i : Fin n} {β : EuclideanSpace ℝ (Fin p)} :
    β ∈ bandGe X y μ i ↔ residual X y β i ≤ -Real.sqrt (2 * μ) := by
  rw [mem_bandGe_iff, residual_def]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem mem_bandLe_union_bandGe_iff_abs_residual {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {y : Fin n → ℝ} {μ : ℝ} {i : Fin n} {β : EuclideanSpace ℝ (Fin p)} :
    β ∈ bandLe X y μ i ∪ bandGe X y μ i ↔ Real.sqrt (2 * μ) ≤ |residual X y β i| := by
  rw [Set.mem_union, mem_bandLe_iff_residual, mem_bandGe_iff_residual, le_abs]
  exact or_congr_right ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem band_union_eq_univ {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (μ : ℝ)
    (i : Fin n) : bandLe X y μ i ∪ bandEq X y μ i ∪ bandGe X y μ i = Set.univ := by
  ext β
  simp only [Set.mem_union, mem_bandLe_iff, mem_bandEq_iff, mem_bandGe_iff, Set.mem_univ, iff_true]
  by_cases h1 : ⟪rowVec X i, β⟫_ℝ ≤ y i - Real.sqrt (2 * μ)
  · exact .inl (.inl h1)
  · by_cases h2 : ⟪rowVec X i, β⟫_ℝ ≤ y i + Real.sqrt (2 * μ)
    · exact .inl (.inr ⟨by linarith, h2⟩)
    · exact .inr (by linarith)

theorem prop_optimal_bands {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ}
    {lam μ : ℝ} (hμ : 0 ≤ μ) {β : EuclideanSpace ℝ (Fin p)} {z : Fin n → ℝ}
    (hopt : IsLTSOptimal X y lam μ β z) (i : Fin n) :
    (z i = 0 → β ∈ bandEq X y μ i) ∧ (z i = 1 → β ∈ bandLe X y μ i ∪ bandGe X y μ i) := by
  rw [mem_bandEq_iff_abs_residual, mem_bandLe_union_bandGe_iff_abs_residual]
  exact prop_optimal hμ hopt i

theorem ltsObj_update_zero_le_one_of_mem_bandEq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) {β : EuclideanSpace ℝ (Fin p)} (z : Fin n → ℝ)
    {i : Fin n} (hβ : β ∈ bandEq X y μ i) :
    ltsObj X y lam μ β (Function.update z i 0) ≤ ltsObj X y lam μ β (Function.update z i 1) := by
  rw [mem_bandEq_iff_abs_residual] at hβ
  have hsq : (residual X y β i) ^ 2 ≤ 2 * μ := by
    have := mul_self_le_mul_self (abs_nonneg _) hβ
    rwa [← sq, ← sq, sq_abs, Real.sq_sqrt (by positivity)] at this
  linarith [ltsObj_update_one_sub_zero X y lam μ β z i]

theorem ltsObj_update_one_le_zero_of_mem_bandLe_union_bandGe {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam : ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    {β : EuclideanSpace ℝ (Fin p)} (z : Fin n → ℝ) {i : Fin n}
    (hβ : β ∈ bandLe X y μ i ∪ bandGe X y μ i) :
    ltsObj X y lam μ β (Function.update z i 1) ≤ ltsObj X y lam μ β (Function.update z i 0) := by
  rw [mem_bandLe_union_bandGe_iff_abs_residual] at hβ
  have hsq : 2 * μ ≤ (residual X y β i) ^ 2 := by
    have := mul_self_le_mul_self (Real.sqrt_nonneg _) hβ
    rwa [← sq, ← sq, sq_abs, Real.sq_sqrt (by positivity)] at this
  linarith [ltsObj_update_one_sub_zero X y lam μ β z i]

/-- Planar three-point design matrix `X ∈ ℝ^{3×2}` from Example 1 (`ex:3points`). -/
def ex3X : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, -1], ![1, 0], ![1, 1]]

/-- Response vector `y = (8, 0.7, 1)` from Example 1 (`ex:3points`). -/
def ex3y : Fin 3 → ℝ := ![8, 7 / 10, 1]

/-- Unique optimal binary outlier indicator `(1, 0, 0)` for Example 1 (`ex:3points`). -/
def ex3ZStar : Fin 3 → ℝ := ![1, 0, 0]

/-- Optimal homogeneous ridge-LTS regression vector `(0.48, 0.26)` for Example 1. -/
def ex3BetaHom : EuclideanSpace ℝ (Fin 2) := !₂[12 / 25, 13 / 50]

/-- Optimal unpenalized-intercept LTS regression vector `(0.8, 0.1)` for Example 1. -/
def ex3BetaIntercept : EuclideanSpace ℝ (Fin 2) := !₂[4 / 5, 1 / 10]

/-- LTS objective with unpenalized intercept `β 0` and ridge penalty `(lam / 2) * (β 1)^2` on the
slope `β 1` in Example 1 (`ex:3points`). -/
def ltsInterceptObj {n : ℕ} (X : Matrix (Fin n) (Fin 2) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (β : EuclideanSpace ℝ (Fin 2)) (z : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ i, (residual X y β i) ^ 2 * (1 - z i)) + (lam / 2) * (β 1) ^ 2 +
    μ * ∑ i, z i

theorem ltsInterceptObj_def {n : ℕ} (X : Matrix (Fin n) (Fin 2) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (β : EuclideanSpace ℝ (Fin 2)) (z : Fin n → ℝ) :
    ltsInterceptObj X y lam μ β z =
      (1 / 2 : ℝ) * (∑ i, (residual X y β i) ^ 2 * (1 - z i)) + (lam / 2) * (β 1) ^ 2 +
        μ * ∑ i, z i := by rfl

theorem ex3_bandEq_inter_empty :
    bandEq ex3X ex3y 1 0 ∩ bandEq ex3X ex3y 1 1 ∩ bandEq ex3X ex3y 1 2 = ∅ := by
  ext β
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨h0, h1⟩ h2
  rw [mem_bandEq_iff] at h0 h1 h2
  have h0_val : 8 - Real.sqrt 2 ≤ β 0 - β 1 := by
    have h0l := h0.1
    simp only [inner_rowVec_left, Fin.sum_univ_two, ex3X, ex3y, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0l
    norm_num at h0l; linarith
  have h1_val : β 0 ≤ 7 / 10 + Real.sqrt 2 := by
    have h1r := h1.2
    simp only [inner_rowVec_left, Fin.sum_univ_two, ex3X, ex3y, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h1r
    norm_num at h1r; linarith
  have h2_val : 1 - Real.sqrt 2 ≤ β 0 + β 1 := by
    have h2l := h2.1
    simp only [inner_rowVec_left, Fin.sum_univ_two, ex3X, ex3y, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h2l
    norm_num at h2l; linarith
  have hsqrt : Real.sqrt 2 ≤ 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  linarith [h0_val, h1_val, h2_val, hsqrt]

theorem ex3_not_isLTSOptimal_zero (β : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsLTSOptimal ex3X ex3y 1 1 β (fun _ ↦ 0) := by
  intro hopt
  have h0 := (prop_optimal_bands (by norm_num) hopt 0).1 rfl
  have h1 := (prop_optimal_bands (by norm_num) hopt 1).1 rfl
  have h2 := (prop_optimal_bands (by norm_num) hopt 2).1 rfl
  have hmem : β ∈ bandEq ex3X ex3y 1 0 ∩ bandEq ex3X ex3y 1 1 ∩ bandEq ex3X ex3y 1 2 :=
    ⟨⟨h0, h1⟩, h2⟩
  rwa [ex3_bandEq_inter_empty] at hmem

theorem ex3_ltsObj_hom_unique (β : EuclideanSpace ℝ (Fin 2)) {z : Fin 3 → ℝ}
    (hz : IsBinaryVec z) :
    ltsObj ex3X ex3y 1 1 ex3BetaHom ex3ZStar ≤ ltsObj ex3X ex3y 1 1 β z ∧
      (ltsObj ex3X ex3y 1 1 β z ≤ ltsObj ex3X ex3y 1 1 ex3BetaHom ex3ZStar ↔
        β = ex3BetaHom ∧ z = ex3ZStar) := by
  have hval : ltsObj ex3X ex3y 1 1 ex3BetaHom ex3ZStar = 1207 / 1000 := by
    rw [ltsObj_def, ← dotProduct_ofLp_self]
    simp [Fin.sum_univ_three, Fin.sum_univ_two, residual_eq_sub_sum, ex3X, ex3y, ex3BetaHom,
      ex3ZStar, dotProduct]; norm_num
  have hstrict : ltsObj ex3X ex3y 1 1 β z = 1207 / 1000 ∧ β = ex3BetaHom ∧ z = ex3ZStar ∨
      1207 / 1000 < ltsObj ex3X ex3y 1 1 β z := by
    rw [ltsObj_def, ← dotProduct_ofLp_self]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, residual_eq_sub_sum, ex3X, ex3y,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul,
      neg_mul, zero_mul, add_zero, dotProduct]
    rcases hz 0 with h0 | h0 <;> rcases hz 1 with h1 | h1 <;> rcases hz 2 with h2 | h2
    · right; simp only [h0, h1, h2]
      nlinarith [sq_nonneg (β 0 - 3 / 2 + 2 / 3 * β 1), sq_nonneg (β 1 + 19 / 10)]
    · right; simp only [h0, h1, h2]
      nlinarith [sq_nonneg (β 0 - 1 / 2 * β 1 - 8 / 3), sq_nonneg (β 1 + 16 / 7)]
    · right; simp only [h0, h1, h2]
      nlinarith [sq_nonneg (β 0 - 1 / 5 * β 1 - 9 / 5), sq_nonneg (β 1 + 17 / 8)]
    · right; simp only [h0, h1, h2]
      nlinarith [sq_nonneg (β 0 - 1 / 2 * β 1 - 8 / 3), sq_nonneg (β 1 + 8 / 3)]
    · by_cases hb : β 0 = 12 / 25 ∧ β 1 = 13 / 50
      · left
        have hβ_eq : β = ex3BetaHom := by
          ext j; fin_cases j <;> simp [ex3BetaHom, hb.1, hb.2]
        have hz_eq : z = ex3ZStar := by
          ext i; fin_cases i <;> simp [ex3ZStar, h0, h1, h2]
        refine ⟨?_, hβ_eq, hz_eq⟩; simp [h0, h1, h2, hb.1, hb.2]; norm_num
      · right; simp only [h0, h1, h2]
        have hpos : 0 < 2 * (β 0 - 12 / 25) ^ 2 + (β 0 - 12 / 25 + (β 1 - 13 / 50)) ^ 2 +
            (β 1 - 13 / 50) ^ 2 := by by_contra hle; apply hb; exact ⟨by nlinarith, by nlinarith⟩
        nlinarith
    · right; simp only [h0, h1, h2]; nlinarith [sq_nonneg (7 / 10 - β 0), sq_nonneg (β 1)]
    · right; simp only [h0, h1, h2]; nlinarith [sq_nonneg (β 0 - 1 / 3), sq_nonneg (β 1 - 1 / 3)]
    · right; simp only [h0, h1, h2]; nlinarith [sq_nonneg (β 0), sq_nonneg (β 1)]
  rw [hval]
  rcases hstrict with ⟨heq, rfl, rfl⟩ | hlt
  · exact ⟨heq.symm.le, ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ heq.le⟩⟩
  · refine ⟨hlt.le, ⟨fun hle ↦ (not_lt_of_ge hle hlt).elim, ?_⟩⟩
    rintro ⟨rfl, rfl⟩; linarith

theorem ex3_isLTSOptimal_hom_iff (β : EuclideanSpace ℝ (Fin 2)) (z : Fin 3 → ℝ) :
    IsLTSOptimal ex3X ex3y 1 1 β z ↔ β = ex3BetaHom ∧ z = ex3ZStar := by
  have hzStar : IsBinaryVec ex3ZStar := fun i ↦ by fin_cases i <;> simp [ex3ZStar]
  constructor
  · intro hopt; exact (ex3_ltsObj_hom_unique β hopt.1).2.mp (hopt.2 ex3BetaHom ex3ZStar hzStar)
  · rintro ⟨rfl, rfl⟩; exact ⟨hzStar, fun β' z' hz' ↦ (ex3_ltsObj_hom_unique β' hz').1⟩

theorem ex3_intercept_optimal_iff (β : EuclideanSpace ℝ (Fin 2)) {z : Fin 3 → ℝ}
    (hz : IsBinaryVec z) :
    ltsInterceptObj ex3X ex3y 1 1 ex3BetaIntercept ex3ZStar ≤
        ltsInterceptObj ex3X ex3y 1 1 β z ∧
      (ltsInterceptObj ex3X ex3y 1 1 β z ≤
          ltsInterceptObj ex3X ex3y 1 1 ex3BetaIntercept ex3ZStar ↔
        β = ex3BetaIntercept ∧ z = ex3ZStar) := by
  have hval : ltsInterceptObj ex3X ex3y 1 1 ex3BetaIntercept ex3ZStar = 203 / 200 := by
    rw [ltsInterceptObj_def]
    simp [Fin.sum_univ_three, Fin.sum_univ_two, residual_eq_sub_sum, ex3X, ex3y,
      ex3BetaIntercept, ex3ZStar]; norm_num
  have hstrict : ltsInterceptObj ex3X ex3y 1 1 β z = 203 / 200 ∧
        β = ex3BetaIntercept ∧ z = ex3ZStar ∨
      203 / 200 < ltsInterceptObj ex3X ex3y 1 1 β z := by
    rw [ltsInterceptObj_def]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, residual_eq_sub_sum, ex3X, ex3y,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul,
      neg_mul, zero_mul, add_zero]
    rcases hz 0 with h0 | h0 <;> rcases hz 1 with h1 | h1 <;> rcases hz 2 with h2 | h2
    · right; simp only [h0, h1, h2]
      nlinarith [sq_nonneg (β 0 - 31 / 10 - β 1 / 5), sq_nonneg (β 1 + 47 / 20)]
    · right; simp only [h0, h1, h2]
      nlinarith [sq_nonneg (β 0 - 43 / 10 - β 1), sq_nonneg (β 1 + 73 / 30)]
    · right; simp only [h0, h1, h2]
      nlinarith [sq_nonneg (β 0 - 9 / 2), sq_nonneg (β 1 + 7 / 3)]
    · right; simp only [h0, h1, h2]; nlinarith [sq_nonneg (8 - (β 0 + -β 1)), sq_nonneg (β 1)]
    · by_cases hb : β 0 = 4 / 5 ∧ β 1 = 1 / 10
      · left
        have hβ_eq : β = ex3BetaIntercept := by
          ext j; fin_cases j <;> simp [ex3BetaIntercept, hb.1, hb.2]
        have hz_eq : z = ex3ZStar := by
          ext i; fin_cases i <;> simp [ex3ZStar, h0, h1, h2]
        refine ⟨?_, hβ_eq, hz_eq⟩; simp [h0, h1, h2, hb.1, hb.2]; norm_num
      · right; simp only [h0, h1, h2]
        have hpos : 0 < (β 0 - 4 / 5) ^ 2 + (β 0 - 4 / 5 + (β 1 - 1 / 10)) ^ 2 +
            (β 1 - 1 / 10) ^ 2 := by by_contra hle; apply hb; exact ⟨by nlinarith, by nlinarith⟩
        nlinarith
    · right; simp only [h0, h1, h2]; nlinarith [sq_nonneg (7 / 10 - β 0), sq_nonneg (β 1)]
    · right; simp only [h0, h1, h2]; nlinarith [sq_nonneg (1 - (β 0 + β 1)), sq_nonneg (β 1)]
    · right; simp only [h0, h1, h2]; nlinarith [sq_nonneg (β 1)]
  rw [hval]
  rcases hstrict with ⟨heq, rfl, rfl⟩ | hlt
  · exact ⟨heq.symm.le, ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ heq.le⟩⟩
  · refine ⟨hlt.le, ⟨fun hle ↦ (not_lt_of_ge hle hlt).elim, ?_⟩⟩
    rintro ⟨rfl, rfl⟩; linarith

attribute [nolint defsWithUnderscore] IsBigMFeasible IsBigMOptimal IsBigMRelaxFeasible
  IsBinaryVec IsLTSOptimal bandEq bandGe bandLe bigMObj binaryVecEquivBool
  binaryVecEquivFinset boolIndicator cappedLTSObj cappedLoss ex3BetaHom ex3BetaIntercept
  ex3X ex3ZStar ex3y ltsInterceptObj ltsObj optOutlierInd outlierFinset residual rowVec
  setIndicator

end Papers.arxiv_2604_11584
