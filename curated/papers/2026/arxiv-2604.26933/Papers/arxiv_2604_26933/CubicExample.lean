module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Alcalde, Giovanni Fantuzzi,
   "Data-driven discovery of polynomial ODEs with provably bounded solutions", arXiv:2604.26933v1,
   https://arxiv.org/abs/2604.26933v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AbsorbingSet
public import PaperLib.Optimization.SumOfSquares.ClosedCone
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2604_26933.PolynomialSOS

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Papers.arxiv_2604_26933.LyapunovAbsorbing

/-!
# Planar Cubic System Without a Coercive Quadratic Lyapunov Function

Formalization of Section 3.1 (`\label{ss:ex3}`, `\label{eq:ex3}`, `\label{eq:quarticLyap}`) and
Appendix A (`\label{app:analyticalEx3}`, Proposition A.1, Remark A.1, Proposition A.2) of
Albert Alcalde and Giovanni Fantuzzi, *Data-driven discovery of polynomial ODEs with provably
bounded solutions* (`arXiv:2604.26933`), proved in Lean with standard axioms:

1. **System (`\label{eq:ex3}`) and equilibria**: `cubicFieldPoly` and `cubicFieldEval`,
   exact polynomial factorizations `(X 0 - X 1) * (1 - X 1 ^ 2)` and
   `(X 0 + X 1) * (1 - X 0 ^ 2)`, total degree bound `≤ 3`, and exact classification of the five
   equilibria `(0, 0)` and `(±1, ±1)`.
2. **Quartic Lyapunov function (`\label{eq:quarticLyap}`) and Proposition A.1**:
   `quarticLyapPoly` and `quarticLyapEval`, coercivity via the sum-of-squares identity
   `6 * (v - (x₁² + x₂²)) = (x₁² + x₁ x₂)² + (x₁ x₂ - x₂²)² + (x₁² - x₂²)²`, exact Lie
   derivative and degree-6 leading homogeneous part
   `(1 / 6) * (x₁⁴ (x₁ + x₂)² + x₂⁴ (x₁ - x₂)² + (x₁⁴ + x₂⁴)(x₁² + x₂²))`, and existence of a
   nonnegative `b` certifying `IsFeasibleLyapNonneg` and a compact absorbing sublevel set
   (`exists_isFeasibleLyapNonneg_quartic`, `exists_absorbingSet_quartic`).
3. **Counterexamples (`b = 15`, `b ≤ 33`) and sharp repairs (`b = 34`, `b = 64`)**:
   explicit evaluation counterexamples at `(0, 2)` (`15 - ... = -23 / 3 < 0`) and `(-12/5, 1/2)`
   (`v + ⟨f*, ∇v⟩ = 100635719 / 3000000 > 33`), exact pointwise Lyapunov certificate at `b = 34`
   (`lyapunov_ineq_quartic_34`, `isAbsorbingSet_quartic_34`), and explicit degree-3 SOS certificate
   at `b = 64` (`isBoundedDegreeSOS_quartic_64`, `isFeasibleLyapSOS_quartic_64`,
   `isAbsorbingSet_quartic_64`).
4. **Proposition A.2 — No coercive quadratic Lyapunov function**: every degree-`≤ 2` polynomial
   `v` whose evaluation `polyScalarEval v` is norm-coercive fails the absorbing Lyapunov inequality
   for every `α > 0` and `b : ℝ`, proved both polynomially (`no_quadratic_lyapunov_cubicField`)
   and in Euclidean inner-product form (`no_quadratic_lyapunov_euclidean`).

## Main declarations

* `cubicFieldPoly`, `cubicFieldPoly_def`, `cubicFieldPoly_apply`, `cubicFieldPoly_factor_zero`,
  `cubicFieldPoly_factor_one`, `cubicFieldPoly_totalDegree_le`, `cubicFieldEval`,
  `cubicFieldEval_def`, `cubicFieldEval_apply`, `cubicFieldEval_eq_zero_iff`.
* `quarticLyapPoly`, `quarticLyapPoly_def`, `eval_quarticLyapPoly`,
  `quarticLyapPoly_totalDegree_le`, `quarticLyapEval`, `quarticLyapEval_def`,
  `quarticLyapEval_apply`, `isBoundedDegreeSOS_quarticLyap_sub_norm_sq`,
  `eval_quadPenaltyPoly_le_quarticLyapPoly`, `sq_add_sq_le_eval_quarticLyapPoly`,
  `isCoercive_quarticLyapEval`.
* `lieDerivPoly_cubicFieldPoly_quarticLyapPoly`, `quarticLyapPoly_plus_lieDeriv`,
  `homogeneousComponent_neg_quarticLyap_plus_lieDeriv`, `quarticLyapPoly_plus_lieDeriv_eval`,
  `exists_isFeasibleLyapNonneg_quartic`, `exists_absorbingSet_quartic`.
* `eval_lyapunov_quartic_15_at_0_2`, `not_lyapunov_ineq_quartic_15`,
  `not_isFeasibleLyapNonneg_quartic_15`, `not_isFeasibleLyapSOS_quartic_15`,
  `eval_quarticLyapPoly_plus_lieDeriv_at_counterexample`, `not_lyapunov_ineq_quartic_le_33`,
  `not_isFeasibleLyapNonneg_quartic_le_33`, `not_isFeasibleLyapSOS_quartic_le_33`.
* `lyapunov_ineq_quartic_34`, `isFeasibleLyapNonneg_quartic_34`, `isAbsorbingSet_quartic_34`,
  `sublevel_absorbing_trajectories_quartic_34`, `isBoundedDegreeSOS_quartic_64`,
  `isFeasibleLyapSOS_quartic_64`, `isAbsorbingSet_quartic_64`.
* `no_quadratic_lyapunov_cubicField`, `no_quadratic_lyapunov_euclidean`.

## Source correspondence

* `sections/03-numerics.tex` (`\label{ss:ex3}`):
  * `\label{eq:ex3}`: `cubicFieldPoly`, `cubicFieldEval`, `cubicFieldEval_eq_zero_iff`.
  * `\label{eq:quarticLyap}`: `quarticLyapPoly`, `quarticLyapEval`.
* `sections/appendix-A.tex` (`\label{app:analyticalEx3}`):
  * Proposition A.1: `isCoercive_quarticLyapEval`,
    `homogeneousComponent_neg_quarticLyap_plus_lieDeriv`, `exists_isFeasibleLyapNonneg_quartic`,
    `exists_absorbingSet_quartic`.
  * Remark A.1 (`b = 15`): disproved via `not_lyapunov_ineq_quartic_15`,
    `not_isFeasibleLyapSOS_quartic_15` and repaired via `lyapunov_ineq_quartic_34`,
    `isBoundedDegreeSOS_quartic_64`, `isFeasibleLyapSOS_quartic_64`.
  * Proposition A.2: `no_quadratic_lyapunov_cubicField`, `no_quadratic_lyapunov_euclidean`.

## Formalization notes

* `sections/03-numerics.tex` (line 21) and
  `sections/appendix-A.tex` (Remark A.1, lines 12–14) state that the
  quartic polynomial `v` in `\label{eq:quarticLyap}` satisfies the Lyapunov inequality
  `\label{e:lyapunov-inequality}` with `α = 1` and `b = 15`. Evaluating at `(0, 2)` yields
  `15 - v(0, 2) - ⟨f*(0, 2), ∇v(0, 2)⟩ = -23 / 3 < 0` (`not_lyapunov_ineq_quartic_15`), and
  evaluating at `(-12 / 5, 1 / 2)` yields `v + ⟨f*, ∇v⟩ = 100635719 / 3000000 > 33`, so every
  `b ≤ 33` fails pointwise nonnegativity and hence degree-3 SOS feasibility
  (`not_lyapunov_ineq_quartic_le_33`, `not_isFeasibleLyapNonneg_quartic_le_33`,
  `not_isFeasibleLyapSOS_quartic_le_33`). Proposition A.1 remains valid for sufficiently large
  `b ≥ 0`: pointwise nonnegativity holds at the sharp integer bound `b = 34`
  (`lyapunov_ineq_quartic_34`, `isAbsorbingSet_quartic_34`), and degree-3 SOS feasibility holds
  explicitly at `b = 64` (`isBoundedDegreeSOS_quartic_64`, `isFeasibleLyapSOS_quartic_64`,
  `isAbsorbingSet_quartic_64`).
-/

@[expose] public section

open Bornology Filter MvPolynomial Optimization.SumOfSquares
open scoped Gradient InnerProductSpace Matrix Topology

namespace Papers.arxiv_2604_26933

private lemma totalDegree_neg_eq {σ : Type*} (p : MvPolynomial σ ℝ) :
    (-p).totalDegree = p.totalDegree := by
  refine le_antisymm ?_ ?_
  · simpa only [neg_one_smul] using totalDegree_smul_le (-1 : ℝ) p
  · conv_lhs => rw [← neg_neg p]
    simpa only [neg_one_smul] using totalDegree_smul_le (-1 : ℝ) (-p)

private lemma totalDegree_sub_le {σ : Type*} {p q : MvPolynomial σ ℝ} :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  exact (totalDegree_add p (-q)).trans (by rw [totalDegree_neg_eq])

private lemma totalDegree_ofNat_mul_le {σ : Type*} (n : ℕ) (p : MvPolynomial σ ℝ) :
    ((n : MvPolynomial σ ℝ) * p).totalDegree ≤ p.totalDegree := by
  rw [show (n : MvPolynomial σ ℝ) = C (n : ℝ) from (map_natCast C n).symm]
  exact (totalDegree_mul (C (n : ℝ)) p).trans (by rw [totalDegree_C, zero_add])

private lemma totalDegree_C_mul_le {σ : Type*} (c : ℝ) (p : MvPolynomial σ ℝ) :
    (C c * p).totalDegree ≤ p.totalDegree :=
  (totalDegree_mul (C c) p).trans (by simp)

/-! ## 1. The Planar Cubic ODE System and Its Five Equilibria -/

section CubicSystem

/-- The planar cubic polynomial vector field
`f*(x₀, x₁) = (x₀ - x₁ - x₀ x₁² + x₁³, x₀ + x₁ - x₀² x₁ - x₀³)`. -/
noncomputable def cubicFieldPoly : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![X 0 - X 1 - X 0 * X 1 ^ 2 + X 1 ^ 3, X 0 + X 1 - X 0 ^ 2 * X 1 - X 0 ^ 3]

/-- Definitional formula for `cubicFieldPoly`. -/
theorem cubicFieldPoly_def :
    cubicFieldPoly =
      ![X 0 - X 1 - X 0 * X 1 ^ 2 + X 1 ^ 3, X 0 + X 1 - X 0 ^ 2 * X 1 - X 0 ^ 3] := rfl

/-- Coordinatewise formula for `cubicFieldPoly`. -/
@[simp, grind =]
theorem cubicFieldPoly_apply (i : Fin 2) :
    cubicFieldPoly i =
      (![X 0 - X 1 - X 0 * X 1 ^ 2 + X 1 ^ 3,
        X 0 + X 1 - X 0 ^ 2 * X 1 - X 0 ^ 3] : Fin 2 → MvPolynomial (Fin 2) ℝ) i := rfl

/-- Exact algebraic factorization of the first component of `cubicFieldPoly`. -/
theorem cubicFieldPoly_factor_zero :
    cubicFieldPoly 0 = (X 0 - X 1) * (1 - X 1 ^ 2) := by
  simp only [cubicFieldPoly_apply, Matrix.cons_val_zero]
  ring

/-- Exact algebraic factorization of the second component of `cubicFieldPoly`. -/
theorem cubicFieldPoly_factor_one :
    cubicFieldPoly 1 = (X 0 + X 1) * (1 - X 0 ^ 2) := by
  simp only [cubicFieldPoly_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

/-- Each component of `cubicFieldPoly` has total degree at most `3`. -/
theorem cubicFieldPoly_totalDegree_le (i : Fin 2) :
    (cubicFieldPoly i).totalDegree ≤ 3 := by
  fin_cases i
  · change (cubicFieldPoly 0).totalDegree ≤ 3
    rw [cubicFieldPoly_factor_zero]
    refine (totalDegree_mul _ _).trans ?_
    have h1 : (X (0 : Fin 2) - X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
      totalDegree_sub_le.trans (max_le (by simp [totalDegree_X]) (by simp [totalDegree_X]))
    have h2 : (1 - (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2).totalDegree ≤ 2 :=
      totalDegree_sub_le.trans (max_le (by simp) ((totalDegree_pow _ 2).trans
        (by simp [totalDegree_X])))
    omega
  · change (cubicFieldPoly 1).totalDegree ≤ 3
    rw [cubicFieldPoly_factor_one]
    refine (totalDegree_mul _ _).trans ?_
    have h1 : (X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans (max_le (by simp [totalDegree_X]) (by simp [totalDegree_X]))
    have h2 : (1 - (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2).totalDegree ≤ 2 :=
      totalDegree_sub_le.trans (max_le (by simp) ((totalDegree_pow _ 2).trans
        (by simp [totalDegree_X])))
    omega

/-- Euclidean evaluation of `cubicFieldPoly` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def cubicFieldEval :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  polyVectorFieldEval cubicFieldPoly

/-- Definitional formula for `cubicFieldEval`. -/
theorem cubicFieldEval_def :
    cubicFieldEval = polyVectorFieldEval cubicFieldPoly := rfl

/-- Pointwise evaluation formula for `cubicFieldEval`. -/
@[simp, grind =]
theorem cubicFieldEval_apply (x : EuclideanSpace ℝ (Fin 2)) :
    cubicFieldEval x = polyVectorFieldEval cubicFieldPoly x := rfl

/-- Exact classification of the five equilibria of `cubicFieldEval` at `(0, 0)` and `(±1, ±1)`. -/
theorem cubicFieldEval_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    cubicFieldEval x = 0 ↔
      (x 0 = 0 ∧ x 1 = 0) ∨ (x 0 = 1 ∧ x 1 = 1) ∨ (x 0 = -1 ∧ x 1 = -1) ∨
        (x 0 = 1 ∧ x 1 = -1) ∨ (x 0 = -1 ∧ x 1 = 1) := by
  have heq : cubicFieldEval x = 0 ↔
      (x 0 - x 1) * (1 - x 1 ^ 2) = 0 ∧ (x 0 + x 1) * (1 - x 0 ^ 2) = 0 := by
    rw [cubicFieldEval_apply, polyVectorFieldEval_apply]
    constructor
    · intro h
      have h0 : (WithLp.toLp 2 (fun i ↦ eval (fun j ↦ x j) (cubicFieldPoly i))) 0 = (0 : ℝ) := by
        rw [h]; rfl
      have h1 : (WithLp.toLp 2 (fun i ↦ eval (fun j ↦ x j) (cubicFieldPoly i))) 1 = (0 : ℝ) := by
        rw [h]; rfl
      change eval (fun j ↦ x j) (cubicFieldPoly 0) = 0 at h0
      change eval (fun j ↦ x j) (cubicFieldPoly 1) = 0 at h1
      rw [cubicFieldPoly_factor_zero] at h0
      rw [cubicFieldPoly_factor_one] at h1
      simp only [map_mul, map_sub, map_one, map_pow, eval_X] at h0
      simp only [map_mul, map_add, map_sub, map_one, map_pow, eval_X] at h1
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩
      ext i
      fin_cases i
      · change eval (fun j ↦ x j) (cubicFieldPoly 0) = 0
        rw [cubicFieldPoly_factor_zero]
        simpa only [map_mul, map_sub, map_one, map_pow, eval_X] using h0
      · change eval (fun j ↦ x j) (cubicFieldPoly 1) = 0
        rw [cubicFieldPoly_factor_one]
        simpa only [map_mul, map_add, map_sub, map_one, map_pow, eval_X] using h1
  rw [heq]
  constructor
  · rintro ⟨h0, h1⟩
    rcases mul_eq_zero.mp h0 with hdiff | hsq1
    · have hx : x 0 = x 1 := sub_eq_zero.mp hdiff
      rw [hx] at h1
      have hfac : 2 * x 1 * (1 - x 1) * (1 + x 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h21 | h1p
      · rcases mul_eq_zero.mp h21 with h2x | h1m
        · have hx1 : x 1 = 0 := by linarith
          left; exact ⟨hx.trans hx1, hx1⟩
        · have hx1 : x 1 = 1 := by linarith
          right; left; exact ⟨hx.trans hx1, hx1⟩
      · have hx1 : x 1 = -1 := by linarith
        right; right; left; exact ⟨hx.trans hx1, hx1⟩
    · have hfac1 : (1 - x 1) * (1 + x 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac1 with h1m | h1p
      · have hx1 : x 1 = 1 := by linarith
        rw [hx1] at h1
        have hfac0 : (x 0 + 1) * (1 - x 0) * (1 + x 0) = 0 := by linarith
        rcases mul_eq_zero.mp hfac0 with h01 | h0p
        · rcases mul_eq_zero.mp h01 with h0a | h0b
          · right; right; right; right; exact ⟨by linarith, hx1⟩
          · right; left; exact ⟨by linarith, hx1⟩
        · right; right; right; right; exact ⟨by linarith, hx1⟩
      · have hx1 : x 1 = -1 := by linarith
        rw [hx1] at h1
        have hfac0 : (x 0 - 1) * (1 - x 0) * (1 + x 0) = 0 := by linarith
        rcases mul_eq_zero.mp hfac0 with h01 | h0p
        · rcases mul_eq_zero.mp h01 with h0a | h0b
          · right; right; right; left; exact ⟨by linarith, hx1⟩
          · right; right; right; left; exact ⟨by linarith, hx1⟩
        · right; right; left; exact ⟨by linarith, hx1⟩
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩) <;>
      simp [h0, h1]

end CubicSystem

/-! ## 2. Quartic Lyapunov Function, Coercivity, and Absorbing Set Existence -/

section QuarticLyapunov

/-- The quartic polynomial Lyapunov function
`v(x₀, x₁) = x₀² + x₁² + (1 / 3) * (x₀⁴ + x₀³ x₁ - x₀ x₁³ + x₁⁴)`. -/
noncomputable def quarticLyapPoly : MvPolynomial (Fin 2) ℝ :=
  X 0 ^ 2 + X 1 ^ 2 + C (1 / 3 : ℝ) * (X 0 ^ 4 + X 0 ^ 3 * X 1 - X 0 * X 1 ^ 3 + X 1 ^ 4)

/-- Definitional formula for `quarticLyapPoly`. -/
theorem quarticLyapPoly_def :
    quarticLyapPoly =
      X 0 ^ 2 + X 1 ^ 2 + C (1 / 3 : ℝ) * (X 0 ^ 4 + X 0 ^ 3 * X 1 - X 0 * X 1 ^ 3 + X 1 ^ 4) :=
  rfl

/-- Pointwise evaluation formula for `quarticLyapPoly`. -/
@[simp, grind =]
theorem eval_quarticLyapPoly (x : Fin 2 → ℝ) :
    eval x quarticLyapPoly =
      x 0 ^ 2 + x 1 ^ 2 + (1 / 3 : ℝ) * (x 0 ^ 4 + x 0 ^ 3 * x 1 - x 0 * x 1 ^ 3 + x 1 ^ 4) := by
  rw [quarticLyapPoly_def]
  simp only [map_add, map_sub, map_mul, map_pow, eval_C, eval_X]

/-- `quarticLyapPoly` has total degree at most `4`. -/
theorem quarticLyapPoly_totalDegree_le : quarticLyapPoly.totalDegree ≤ 4 := by
  rw [quarticLyapPoly_def]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_pow _ 2).trans (by simp [totalDegree_X])
    · exact (totalDegree_pow _ 2).trans (by simp [totalDegree_X])
  · refine (totalDegree_C_mul_le _ _).trans ?_
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine totalDegree_sub_le.trans (max_le ?_ ?_)
      · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
        · exact (totalDegree_pow _ 4).trans (by simp [totalDegree_X])
        · exact (totalDegree_mul _ _).trans (by
            have h3 : ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 3).totalDegree ≤ 3 :=
              (totalDegree_pow _ 3).trans (by simp [totalDegree_X])
            have h1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
              simp [totalDegree_X]
            omega)
      · exact (totalDegree_mul _ _).trans (by
          have h1 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
            simp [totalDegree_X]
          have h3 : ((X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 3).totalDegree ≤ 3 :=
            (totalDegree_pow _ 3).trans (by simp [totalDegree_X])
          omega)
    · exact (totalDegree_pow _ 4).trans (by simp [totalDegree_X])

/-- Euclidean evaluation of `quarticLyapPoly` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def quarticLyapEval : EuclideanSpace ℝ (Fin 2) → ℝ :=
  polyScalarEval quarticLyapPoly

/-- Definitional formula for `quarticLyapEval`. -/
theorem quarticLyapEval_def :
    quarticLyapEval = polyScalarEval quarticLyapPoly := rfl

/-- Pointwise evaluation formula for `quarticLyapEval`. -/
@[simp, grind =]
theorem quarticLyapEval_apply (x : EuclideanSpace ℝ (Fin 2)) :
    quarticLyapEval x = polyScalarEval quarticLyapPoly x := rfl

private lemma quadPenaltyPoly_one_zero_eq :
    quadPenaltyPoly (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 = X 0 ^ 2 + X 1 ^ 2 := by
  rw [quadPenaltyPoly_def, Fin.sum_univ_two]
  simp [Fin.sum_univ_two]

/-- `quarticLyapPoly - quadPenaltyPoly 1 0` is a degree-4 (half-degree `4 / 2`) sum of squares via
`6 * (v - (x₀² + x₁²)) = (x₀² + x₀ x₁)² + (x₀ x₁ - x₁²)² + (x₀² - x₁²)²`. -/
theorem isBoundedDegreeSOS_quarticLyap_sub_norm_sq :
    IsBoundedDegreeSOS (4 / 2)
      (quarticLyapPoly - quadPenaltyPoly (1 : Matrix (Fin 2) (Fin 2) ℝ) 0) := by
  have hid : quarticLyapPoly - quadPenaltyPoly (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 =
      (1 / 6 : ℝ) • ((X 0 ^ 2 + X 0 * X 1) ^ 2 + (X 0 * X 1 - X 1 ^ 2) ^ 2 +
        (X 0 ^ 2 - X 1 ^ 2) ^ 2) := by
    rw [quarticLyapPoly_def, quadPenaltyPoly_one_zero_eq, smul_eq_C_mul]
    have hconst : (C (1 / 3 : ℝ) : MvPolynomial (Fin 2) ℝ) = C (1 / 6 : ℝ) * 2 := by
      rw [← map_ofNat C 2, ← map_mul]
      norm_num
    rw [hconst]
    ring
  rw [hid]
  refine IsBoundedDegreeSOS.smul (by norm_num) ?_
  have h1 : (X (0 : Fin 2) ^ 2 + X 0 * X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 4 / 2 := by
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_pow _ 2).trans (by simp [totalDegree_X])
    · exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])
  have h2 : (X (0 : Fin 2) * X 1 - X 1 ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 4 / 2 := by
    refine totalDegree_sub_le.trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])
    · exact (totalDegree_pow _ 2).trans (by simp [totalDegree_X])
  have h3 : (X (0 : Fin 2) ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 4 / 2 := by
    refine totalDegree_sub_le.trans (max_le ?_ ?_)
    · exact (totalDegree_pow _ 2).trans (by simp [totalDegree_X])
    · exact (totalDegree_pow _ 2).trans (by simp [totalDegree_X])
  exact ((isBoundedDegreeSOS_sq h1).add (isBoundedDegreeSOS_sq h2)).add (isBoundedDegreeSOS_sq h3)

/-- `quadPenaltyPoly 1 0` bounds `quarticLyapPoly` from below everywhere on `Fin 2 → ℝ`. -/
theorem eval_quadPenaltyPoly_le_quarticLyapPoly (x : Fin 2 → ℝ) :
    eval x (quadPenaltyPoly (1 : Matrix (Fin 2) (Fin 2) ℝ) 0) ≤ eval x quarticLyapPoly := by
  have hnn := isBoundedDegreeSOS_quarticLyap_sub_norm_sq.eval_nonneg x
  rw [map_sub] at hnn
  linarith

/-- Pointwise quadratic lower bound `x 0 ^ 2 + x 1 ^ 2 ≤ eval x quarticLyapPoly`. -/
theorem sq_add_sq_le_eval_quarticLyapPoly (x : Fin 2 → ℝ) :
    x 0 ^ 2 + x 1 ^ 2 ≤ eval x quarticLyapPoly := by
  have hle := eval_quadPenaltyPoly_le_quarticLyapPoly x
  rw [quadPenaltyPoly_one_zero_eq, map_add, map_pow, map_pow, eval_X, eval_X] at hle
  exact hle

/-- `quarticLyapEval` is norm-coercive on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCoercive_quarticLyapEval : ODE.IsCoercive quarticLyapEval :=
  isCoercive_polyScalarEval_of_quadPenaltyPoly_le isUnit_one eval_quadPenaltyPoly_le_quarticLyapPoly

/-- Exact degree-6 polynomial identity for `lieDerivPoly cubicFieldPoly quarticLyapPoly`. -/
theorem lieDerivPoly_cubicFieldPoly_quarticLyapPoly :
    lieDerivPoly cubicFieldPoly quarticLyapPoly =
      2 * (X 0 ^ 2 + X 1 ^ 2) +
        C (1 / 3 : ℝ) *
          (5 * X 0 ^ 4 - 6 * X 0 ^ 3 * X 1 - 18 * X 0 ^ 2 * X 1 ^ 2 +
            6 * X 0 * X 1 ^ 3 + 5 * X 1 ^ 4) -
        C (1 / 3 : ℝ) *
          (X 0 ^ 6 + X 0 ^ 5 * X 1 + X 0 ^ 4 * X 1 ^ 2 +
            X 0 ^ 2 * X 1 ^ 4 - X 0 * X 1 ^ 5 + X 1 ^ 6) := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [lieDerivPoly_def, Fin.sum_univ_two, cubicFieldPoly_def, quarticLyapPoly_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, map_one, map_natCast,
    map_ofNat, map_add, map_sub, map_mul, map_pow, pderiv_C, pderiv_pow, pderiv_mul,
    pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
    pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), eval_C, eval_X]
  ring

/-- Exact polynomial identity for `quarticLyapPoly + lieDerivPoly cubicFieldPoly quarticLyapPoly`.
-/
theorem quarticLyapPoly_plus_lieDeriv :
    quarticLyapPoly + lieDerivPoly cubicFieldPoly quarticLyapPoly =
      3 * (X 0 ^ 2 + X 1 ^ 2) +
        C (1 / 3 : ℝ) *
          (6 * X 0 ^ 4 - 5 * X 0 ^ 3 * X 1 - 18 * X 0 ^ 2 * X 1 ^ 2 +
            5 * X 0 * X 1 ^ 3 + 6 * X 1 ^ 4) -
        C (1 / 3 : ℝ) *
          (X 0 ^ 6 + X 0 ^ 5 * X 1 + X 0 ^ 4 * X 1 ^ 2 +
            X 0 ^ 2 * X 1 ^ 4 - X 0 * X 1 ^ 5 + X 1 ^ 6) := by
  rw [lieDerivPoly_cubicFieldPoly_quarticLyapPoly, quarticLyapPoly_def]
  ring

/-- The degree-6 leading homogeneous component of
`-(quarticLyapPoly + lieDerivPoly cubicFieldPoly quarticLyapPoly)` equals
`(1 / 6) * (x₀⁴ (x₀ + x₁)² + x₁⁴ (x₀ - x₁)² + (x₀⁴ + x₁⁴)(x₀² + x₁²))`. -/
theorem homogeneousComponent_neg_quarticLyap_plus_lieDeriv :
    homogeneousComponent 6 (-(quarticLyapPoly + lieDerivPoly cubicFieldPoly quarticLyapPoly)) =
      C (1 / 6 : ℝ) *
        (X 0 ^ 4 * (X 0 + X 1) ^ 2 + X 1 ^ 4 * (X 0 - X 1) ^ 2 +
          (X 0 ^ 4 + X 1 ^ 4) * (X 0 ^ 2 + X 1 ^ 2)) := by
  let h6 : MvPolynomial (Fin 2) ℝ :=
    C (1 / 6 : ℝ) *
      (X 0 ^ 4 * (X 0 + X 1) ^ 2 + X 1 ^ 4 * (X 0 - X 1) ^ 2 +
        (X 0 ^ 4 + X 1 ^ 4) * (X 0 ^ 2 + X 1 ^ 2))
  let rem : MvPolynomial (Fin 2) ℝ :=
    -(3 * (X 0 ^ 2 + X 1 ^ 2) +
      C (1 / 3 : ℝ) *
        (6 * X 0 ^ 4 - 5 * X 0 ^ 3 * X 1 - 18 * X 0 ^ 2 * X 1 ^ 2 +
          5 * X 0 * X 1 ^ 3 + 6 * X 1 ^ 4))
  have hsplit : -(quarticLyapPoly + lieDerivPoly cubicFieldPoly quarticLyapPoly) = h6 + rem := by
    rw [quarticLyapPoly_plus_lieDeriv]
    dsimp [h6, rem]
    have hconst : (C (1 / 3 : ℝ) : MvPolynomial (Fin 2) ℝ) = C (1 / 6 : ℝ) * 2 := by
      rw [← map_ofNat C 2, ← map_mul]
      norm_num
    rw [hconst]
    ring
  have hh6_hom : h6.IsHomogeneous 6 := by
    simpa only [zero_add] using (isHomogeneous_C (Fin 2) (1 / 6 : ℝ)).mul (by
      have hx0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 0
      have hx1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 1
      exact (((hx0.pow 4).mul ((hx0.add hx1).pow 2)).add
        ((hx1.pow 4).mul ((hx0.sub hx1).pow 2))).add
        (((hx0.pow 4).add (hx1.pow 4)).mul ((hx0.pow 2).add (hx1.pow 2))))
  have hrem_deg : rem.totalDegree ≤ 4 := by
    dsimp [rem]
    rw [totalDegree_neg_eq]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_ofNat_mul_le 3 _).trans ?_
      exact (totalDegree_add _ _).trans (max_le
        ((totalDegree_pow _ 2).trans (by simp [totalDegree_X]))
        ((totalDegree_pow _ 2).trans (by simp [totalDegree_X])))
    · refine (totalDegree_C_mul_le _ _).trans ?_
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
        · refine totalDegree_sub_le.trans (max_le ?_ ?_)
          · refine totalDegree_sub_le.trans (max_le ?_ ?_)
            · exact (totalDegree_ofNat_mul_le 6 _).trans
                ((totalDegree_pow _ 4).trans (by simp [totalDegree_X]))
            · refine (totalDegree_mul _ _).trans ?_
              have ha : (5 * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 3).totalDegree ≤ 3 :=
                (totalDegree_ofNat_mul_le 5 _).trans
                  ((totalDegree_pow _ 3).trans (by simp [totalDegree_X]))
              have hb : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
                simp [totalDegree_X]
              omega
          · refine (totalDegree_mul _ _).trans ?_
            have ha : (18 * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2).totalDegree ≤ 2 :=
              (totalDegree_ofNat_mul_le 18 _).trans
                ((totalDegree_pow _ 2).trans (by simp [totalDegree_X]))
            have hb : ((X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2).totalDegree ≤ 2 :=
              (totalDegree_pow _ 2).trans (by simp [totalDegree_X])
            omega
        · refine (totalDegree_mul _ _).trans ?_
          have ha : (5 * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ)).totalDegree ≤ 1 :=
            (totalDegree_ofNat_mul_le 5 _).trans (by simp [totalDegree_X])
          have hb : ((X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 3).totalDegree ≤ 3 :=
            (totalDegree_pow _ 3).trans (by simp [totalDegree_X])
          omega
      · exact (totalDegree_ofNat_mul_le 6 _).trans
          ((totalDegree_pow _ 4).trans (by simp [totalDegree_X]))
  rw [hsplit, map_add, homogeneousComponent_eq_zero 6 rem (by omega), add_zero]
  exact homogeneousComponent_eq_self hh6_hom

/-- Pointwise evaluation formula for `quarticLyapPoly + lieDerivPoly cubicFieldPoly quarticLyapPoly`
splitting into its degree-`≤ 4` terms and its negated degree-6 leading homogeneous part. -/
theorem quarticLyapPoly_plus_lieDeriv_eval (x : Fin 2 → ℝ) :
    eval x (quarticLyapPoly + lieDerivPoly cubicFieldPoly quarticLyapPoly) =
      3 * (x 0 ^ 2 + x 1 ^ 2) +
        (1 / 3 : ℝ) *
          (6 * x 0 ^ 4 - 5 * x 0 ^ 3 * x 1 - 18 * x 0 ^ 2 * x 1 ^ 2 +
            5 * x 0 * x 1 ^ 3 + 6 * x 1 ^ 4) -
        ((1 / 6 : ℝ) * x 0 ^ 4 * (x 0 + x 1) ^ 2 +
          (1 / 6 : ℝ) * x 1 ^ 4 * (x 0 - x 1) ^ 2 +
          (1 / 6 : ℝ) * (x 0 ^ 4 + x 1 ^ 4) * (x 0 ^ 2 + x 1 ^ 2)) := by
  rw [quarticLyapPoly_plus_lieDeriv]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, eval_C, eval_X]
  ring

/-- `quarticLyapPoly` satisfies `IsFeasibleLyapNonneg 1 4 1 0 cubicFieldPoly quarticLyapPoly b`
for sufficiently large `b ≥ 0`. -/
theorem exists_isFeasibleLyapNonneg_quartic :
    ∃ b : ℝ, 0 ≤ b ∧ IsFeasibleLyapNonneg 1 4 1 0 cubicFieldPoly quarticLyapPoly b := by
  refine ⟨560600, by norm_num, quarticLyapPoly_totalDegree_le,
    fun x ↦ isBoundedDegreeSOS_quarticLyap_sub_norm_sq.eval_nonneg x, fun x ↦ ?_⟩
  rw [map_sub, map_sub, map_mul, eval_C, eval_C, one_mul, sub_sub]
  have hev := quarticLyapPoly_plus_lieDeriv_eval x
  rw [map_add] at hev
  set s : ℝ := x 0 ^ 2 + x 1 ^ 2
  have hs : 0 ≤ s := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h6 : (1 / 12 : ℝ) * s ^ 3 ≤
      (1 / 6 : ℝ) * x 0 ^ 4 * (x 0 + x 1) ^ 2 +
        (1 / 6 : ℝ) * x 1 ^ 4 * (x 0 - x 1) ^ 2 +
        (1 / 6 : ℝ) * (x 0 ^ 4 + x 1 ^ 4) * (x 0 ^ 2 + x 1 ^ 2) := by
    have hsq1 : 0 ≤ (1 / 6 : ℝ) * x 0 ^ 4 * (x 0 + x 1) ^ 2 := by positivity
    have hsq2 : 0 ≤ (1 / 6 : ℝ) * x 1 ^ 4 * (x 0 - x 1) ^ 2 := by positivity
    have hsq3 : 0 ≤ (x 0 ^ 2 - x 1 ^ 2) ^ 2 := sq_nonneg _
    have hs4 : s ^ 2 ≤ 2 * (x 0 ^ 4 + x 1 ^ 4) := by
      dsimp [s]
      linarith
    have hmul : (1 / 12 : ℝ) * s ^ 3 ≤ (1 / 6 : ℝ) * (x 0 ^ 4 + x 1 ^ 4) * (x 0 ^ 2 + x 1 ^ 2) := by
      have hdiff : (1 / 6 : ℝ) * (x 0 ^ 4 + x 1 ^ 4) * s - (1 / 12 : ℝ) * s ^ 3 =
          (1 / 12 : ℝ) * s * (2 * (x 0 ^ 4 + x 1 ^ 4) - s ^ 2) := by ring
      have hpos : 0 ≤ (1 / 12 : ℝ) * s * (2 * (x 0 ^ 4 + x 1 ^ 4) - s ^ 2) := by
        nlinarith
      dsimp [s] at hdiff hpos ⊢
      linarith
    linarith
  have h4 : 3 * (x 0 ^ 2 + x 1 ^ 2) +
      (1 / 3 : ℝ) * (6 * x 0 ^ 4 - 5 * x 0 ^ 3 * x 1 - 18 * x 0 ^ 2 * x 1 ^ 2 +
        5 * x 0 * x 1 ^ 3 + 6 * x 1 ^ 4) ≤ 3 * s + 14 * s ^ 2 := by
    have hx0s : x 0 ^ 2 ≤ s := by dsimp [s]; linarith [sq_nonneg (x 1)]
    have hx1s : x 1 ^ 2 ≤ s := by dsimp [s]; linarith [sq_nonneg (x 0)]
    have hcross : 2 * |x 0 * x 1| ≤ s := by
      have hsq : 0 ≤ (|x 0| - |x 1|) ^ 2 := sq_nonneg _
      have hab : |x 0 * x 1| = |x 0| * |x 1| := abs_mul _ _
      have h0 : |x 0| ^ 2 = x 0 ^ 2 := sq_abs _
      have h1 : |x 1| ^ 2 = x 1 ^ 2 := sq_abs _
      dsimp [s]
      nlinarith
    have h4a : -(x 0 ^ 3 * x 1) ≤ s ^ 2 := by
      have hle : -(x 0 ^ 3 * x 1) ≤ |x 0 * x 1| * x 0 ^ 2 := by
        have h1 : -(x 0 ^ 3 * x 1) ≤ |x 0 ^ 3 * x 1| := neg_le_abs _
        have h2 : |x 0 ^ 3 * x 1| = |x 0 * x 1| * x 0 ^ 2 := by
          rw [show x 0 ^ 3 * x 1 = (x 0 * x 1) * x 0 ^ 2 by ring, abs_mul, abs_pow, sq_abs]
        linarith
      nlinarith
    have h4b : x 0 * x 1 ^ 3 ≤ s ^ 2 := by
      have hle : x 0 * x 1 ^ 3 ≤ |x 0 * x 1| * x 1 ^ 2 := by
        have h1 : x 0 * x 1 ^ 3 ≤ |x 0 * x 1 ^ 3| := le_abs_self _
        have h2 : |x 0 * x 1 ^ 3| = |x 0 * x 1| * x 1 ^ 2 := by
          rw [show x 0 * x 1 ^ 3 = (x 0 * x 1) * x 1 ^ 2 by ring, abs_mul, abs_pow, sq_abs]
        linarith
      nlinarith
    have hx04 : x 0 ^ 4 ≤ s ^ 2 := by nlinarith
    have hx14 : x 1 ^ 4 ≤ s ^ 2 := by nlinarith
    have hnn : 0 ≤ x 0 ^ 2 * x 1 ^ 2 := by positivity
    have h6a : 6 * x 0 ^ 4 ≤ 6 * s ^ 2 := by linarith
    have h5a : -(5 * x 0 ^ 3 * x 1) ≤ 5 * s ^ 2 := by linarith
    have h18 : -(18 * x 0 ^ 2 * x 1 ^ 2) ≤ 0 := by linarith
    have h5b : 5 * x 0 * x 1 ^ 3 ≤ 5 * s ^ 2 := by linarith
    have h6b : 6 * x 1 ^ 4 ≤ 6 * s ^ 2 := by linarith
    have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
    have hnum : 6 * x 0 ^ 4 - 5 * x 0 ^ 3 * x 1 - 18 * x 0 ^ 2 * x 1 ^ 2 +
        5 * x 0 * x 1 ^ 3 + 6 * x 1 ^ 4 ≤ 42 * s ^ 2 := by
      linarith
    dsimp [s] at hnum ⊢
    linarith
  have hpoly : (0 : ℝ) ≤ 560600 - (3 * s + 14 * s ^ 2 - (1 / 12 : ℝ) * s ^ 3) := by
    rcases le_or_gt s 200 with hsle | hsgt
    · have hs2 : s ^ 2 ≤ 40000 := by nlinarith
      have hs3 : 0 ≤ (1 / 12 : ℝ) * s ^ 3 := by positivity
      linarith
    · have hquad : 0 ≤ s * ((1 / 12 : ℝ) * s ^ 2 - 14 * s - 3) := by
        have hpos : 0 ≤ (1 / 12 : ℝ) * s ^ 2 - 14 * s - 3 := by nlinarith
        exact mul_nonneg hs hpos
      linarith
  linarith

/-- For the quartic Lyapunov function `quarticLyapEval`, there exists `b ≥ 0` such that the sublevel
set `{x | quarticLyapEval x ≤ b}` is a compact absorbing set for `cubicFieldEval`. -/
theorem exists_absorbingSet_quartic :
    ∃ b : ℝ, 0 ≤ b ∧
      ODE.IsAbsorbingSet cubicFieldEval {x : EuclideanSpace ℝ (Fin 2) | quarticLyapEval x ≤ b} := by
  obtain ⟨b, hb0, hfeas⟩ := exists_isFeasibleLyapNonneg_quartic
  exact ⟨b, hb0, hfeas.isAbsorbingSet isUnit_one zero_lt_one⟩

end QuarticLyapunov

/-! ## 3. Counterexamples (`b = 15`, `b ≤ 33`) and Explicit Repairs (`b = 34`, `b = 64`) -/

section CounterexamplesAndRepairs

/-- Explicit evaluation at `(0, 2)` showing `15 - v(0, 2) - ⟨f*(0, 2), ∇v(0, 2)⟩ = -23 / 3`. -/
theorem eval_lyapunov_quartic_15_at_0_2 :
    eval ![0, 2]
        (C (15 : ℝ) - quarticLyapPoly - C (1 : ℝ) * lieDerivPoly cubicFieldPoly quarticLyapPoly) =
      -23 / 3 := by
  rw [map_sub, map_sub, map_mul, eval_C, eval_C, one_mul, sub_sub, ← map_add,
    quarticLyapPoly_plus_lieDeriv_eval]
  norm_num

/-- Pointwise counterexample to `b = 15`: the Lyapunov inequality fails at `(0, 2)`. -/
theorem not_lyapunov_ineq_quartic_15 :
    ¬ ∀ x : Fin 2 → ℝ,
      0 ≤ eval x
        (C (15 : ℝ) - quarticLyapPoly -
          C (1 : ℝ) * lieDerivPoly cubicFieldPoly quarticLyapPoly) := by
  intro h
  have h02 := h ![0, 2]
  rw [eval_lyapunov_quartic_15_at_0_2] at h02
  norm_num at h02

/-- The quartic Lyapunov polynomial is not feasible at `b = 15` for `IsFeasibleLyapNonneg`. -/
theorem not_isFeasibleLyapNonneg_quartic_15 :
    ¬ IsFeasibleLyapNonneg 1 4 1 0 cubicFieldPoly quarticLyapPoly 15 :=
  fun hfeas ↦ not_lyapunov_ineq_quartic_15 hfeas.2.2

/-- The quartic Lyapunov polynomial is not feasible at `b = 15` for `IsFeasibleLyapSOS`. -/
theorem not_isFeasibleLyapSOS_quartic_15 :
    ¬ IsFeasibleLyapSOS 1 4 3 1 0 cubicFieldPoly quarticLyapPoly 15 :=
  fun hfeas ↦ not_isFeasibleLyapNonneg_quartic_15 hfeas.to_nonneg

/-- Explicit evaluation at `(-12 / 5, 1 / 2)` giving `100635719 / 3000000 > 33`. -/
theorem eval_quarticLyapPoly_plus_lieDeriv_at_counterexample :
    eval ![-12 / 5, 1 / 2] (quarticLyapPoly + lieDerivPoly cubicFieldPoly quarticLyapPoly) =
      100635719 / 3000000 := by
  rw [quarticLyapPoly_plus_lieDeriv_eval]
  norm_num

/-- Sharp counterexample: the pointwise Lyapunov inequality fails for every `b ≤ 33`. -/
theorem not_lyapunov_ineq_quartic_le_33 {b : ℝ} (hb : b ≤ 33) :
    ¬ ∀ x : Fin 2 → ℝ,
      0 ≤ eval x
        (C b - quarticLyapPoly - C (1 : ℝ) * lieDerivPoly cubicFieldPoly quarticLyapPoly) := by
  intro h
  have hpt := h ![-12 / 5, 1 / 2]
  rw [map_sub, map_sub, map_mul, eval_C, eval_C, one_mul, sub_sub, ← map_add,
    eval_quarticLyapPoly_plus_lieDeriv_at_counterexample] at hpt
  linarith

/-- Nonnegativity feasibility fails for `quarticLyapPoly` at every `b ≤ 33`. -/
theorem not_isFeasibleLyapNonneg_quartic_le_33 {b : ℝ} (hb : b ≤ 33) :
    ¬ IsFeasibleLyapNonneg 1 4 1 0 cubicFieldPoly quarticLyapPoly b :=
  fun hfeas ↦ not_lyapunov_ineq_quartic_le_33 hb hfeas.2.2

/-- Bounded-degree SOS feasibility fails for `quarticLyapPoly` at every `b ≤ 33`. -/
theorem not_isFeasibleLyapSOS_quartic_le_33 {b : ℝ} (hb : b ≤ 33) :
    ¬ IsFeasibleLyapSOS 1 4 3 1 0 cubicFieldPoly quarticLyapPoly b :=
  fun hfeas ↦ not_isFeasibleLyapNonneg_quartic_le_33 hb hfeas.to_nonneg

/-- Sharp pointwise repair at `b = 34`: `C 34 - quarticLyapPoly - lieDerivPoly` is globally
nonnegative on `Fin 2 → ℝ`, proved by an exact explicit sum-of-squares multiplier identity. -/
theorem lyapunov_ineq_quartic_34 :
    ∀ x : Fin 2 → ℝ,
      0 ≤ eval x
        (C (34 : ℝ) - quarticLyapPoly -
          C (1 : ℝ) * lieDerivPoly cubicFieldPoly quarticLyapPoly) := by
  intro x
  rw [map_sub, map_sub, map_mul, eval_C, eval_C, one_mul, sub_sub, ← map_add,
    quarticLyapPoly_plus_lieDeriv_eval]
  set s : ℝ := x 0 ^ 2 + x 1 ^ 2
  set c4 : ℝ := x 0 ^ 4 - 6 * x 0 ^ 2 * x 1 ^ 2 + x 1 ^ 4
  set s4 : ℝ := 4 * x 0 * x 1 * (x 0 ^ 2 - x 1 ^ 2)
  have hs : 0 ≤ s := add_nonneg (sq_nonneg _) (sq_nonneg _)
  rcases eq_or_lt_of_le hs with hs0 | hs_pos
  · have hx0 : x 0 = 0 := by
      have hsq : x 0 ^ 2 = 0 := le_antisymm (by dsimp [s] at hs0; linarith [sq_nonneg (x 1)])
        (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq
    have hx1 : x 1 = 0 := by
      have hsq : x 1 ^ 2 = 0 := le_antisymm (by dsimp [s] at hs0; linarith [sq_nonneg (x 0)])
        (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq
    dsimp [s]
    simp only [hx0, hx1]
    norm_num
  · have hid :
        1488 * s ^ 2 * (3 * s + 10) *
            (34 -
              (3 * (x 0 ^ 2 + x 1 ^ 2) +
                (1 / 3 : ℝ) *
                  (6 * x 0 ^ 4 - 5 * x 0 ^ 3 * x 1 - 18 * x 0 ^ 2 * x 1 ^ 2 +
                    5 * x 0 * x 1 ^ 3 + 6 * x 1 ^ 4) -
                ((1 / 6 : ℝ) * x 0 ^ 4 * (x 0 + x 1) ^ 2 +
                  (1 / 6 : ℝ) * x 1 ^ 4 * (x 0 - x 1) ^ 2 +
                  (1 / 6 : ℝ) * (x 0 ^ 4 + x 1 ^ 4) * (x 0 ^ 2 + x 1 ^ 2)))) =
          31 * ((3 * s + 10) * c4 + 2 * s ^ 2 * (s - 15)) ^ 2 +
            31 * ((3 * s + 10) * s4 + 2 * s ^ 2 * (s + 5)) ^ 2 +
            s ^ 2 *
              (589 * (s ^ 2 - s - 29) ^ 2 + 2170 * s * (s - 6) ^ 2 +
                (31 * s - 83) ^ 2 + 3682) := by
      dsimp [s, c4, s4]
      ring
    have hrhs :
        0 ≤ 31 * ((3 * s + 10) * c4 + 2 * s ^ 2 * (s - 15)) ^ 2 +
          31 * ((3 * s + 10) * s4 + 2 * s ^ 2 * (s + 5)) ^ 2 +
          s ^ 2 *
            (589 * (s ^ 2 - s - 29) ^ 2 + 2170 * s * (s - 6) ^ 2 +
              (31 * s - 83) ^ 2 + 3682) := by
      positivity
    have hfac : 0 < 1488 * s ^ 2 * (3 * s + 10) := by positivity
    nlinarith

/-- Nonnegativity feasibility for `quarticLyapPoly` at the sharp integer bound `b = 34`. -/
theorem isFeasibleLyapNonneg_quartic_34 :
    IsFeasibleLyapNonneg 1 4 1 0 cubicFieldPoly quarticLyapPoly 34 :=
  ⟨quarticLyapPoly_totalDegree_le,
    fun x ↦ isBoundedDegreeSOS_quarticLyap_sub_norm_sq.eval_nonneg x,
    lyapunov_ineq_quartic_34⟩

/-- The sublevel set `{x | quarticLyapEval x ≤ 34}` is a compact absorbing set for
`cubicFieldEval`. -/
theorem isAbsorbingSet_quartic_34 :
    ODE.IsAbsorbingSet cubicFieldEval
      {x : EuclideanSpace ℝ (Fin 2) | quarticLyapEval x ≤ 34} :=
  isFeasibleLyapNonneg_quartic_34.isAbsorbingSet isUnit_one zero_lt_one

/-- Every global forward trajectory of `cubicFieldEval` decays exponentially into the compact
absorbing sublevel set `{x | quarticLyapEval x ≤ 34}` with rate `exp (-t)`. -/
theorem sublevel_absorbing_trajectories_quartic_34 :
    {x : EuclideanSpace ℝ (Fin 2) | quarticLyapEval x ≤ 34}.Nonempty ∧
      IsCompact {x : EuclideanSpace ℝ (Fin 2) | quarticLyapEval x ≤ 34} ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin 2)) (x : ℝ → EuclideanSpace ℝ (Fin 2)),
        ODE.IsGlobalForwardODESol cubicFieldEval Set.univ x₀ x →
          (∀ t ≥ (0 : ℝ), quarticLyapEval (x t) ≤ 34 + (quarticLyapEval x₀ - 34) * Real.exp (-t)) ∧
            Filter.Tendsto
              (fun t ↦ Metric.infDist (x t)
                {x : EuclideanSpace ℝ (Fin 2) | quarticLyapEval x ≤ 34})
              Filter.atTop (𝓝 0) := by
  have hdiss : ∀ x : EuclideanSpace ℝ (Fin 2),
      0 ≤ (34 : ℝ) - quarticLyapEval x - 1 * ⟪cubicFieldEval x, ∇ quarticLyapEval x⟫_ℝ := fun x ↦ by
    rw [quarticLyapEval_apply, cubicFieldEval_apply, quarticLyapEval_def,
      inner_polyVectorFieldEval_gradient_polyScalarEval, polyScalarEval_apply]
    have hx := lyapunov_ineq_quartic_34 (fun i ↦ x i)
    simpa only [map_sub, map_mul, eval_C] using hx
  have hsub := sublevel_absorbing_trajectories_of_lyapunov_euclidean
    ((contDiff_polyScalarEval quarticLyapPoly).of_le le_top) isCoercive_quarticLyapEval
    zero_lt_one hdiss
  simpa only [quarticLyapEval_def, div_one] using hsub

/-- Explicit degree-3 SOS repair at `b = 64`:
`C 64 - quarticLyapPoly - C 1 * lieDerivPoly cubicFieldPoly quarticLyapPoly` belongs to
`IsBoundedDegreeSOS ((4 + 3 - 1) / 2)`. -/
theorem isBoundedDegreeSOS_quartic_64 :
    IsBoundedDegreeSOS ((4 + 3 - 1) / 2)
      (C (64 : ℝ) - quarticLyapPoly - C (1 : ℝ) * lieDerivPoly cubicFieldPoly quarticLyapPoly) := by
  let p1 : MvPolynomial (Fin 2) ℝ := X 0 ^ 3 + X 0 ^ 2 * X 1 - 4 * X 0 + 3 * X 1
  let r1 : MvPolynomial (Fin 2) ℝ := -X 1 ^ 3 + X 0 * X 1 ^ 2 + 4 * X 1 + 3 * X 0
  let p2 : MvPolynomial (Fin 2) ℝ := X 0 ^ 3 - 4 * X 0 + 3 * X 1
  let r2 : MvPolynomial (Fin 2) ℝ := -X 1 ^ 3 + 4 * X 1 + 3 * X 0
  let p3 : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 * X 1 + 3 * X 0
  let r3 : MvPolynomial (Fin 2) ℝ := X 0 * X 1 ^ 2 - 3 * X 1
  let q0 : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 + X 1 ^ 2 - C (77 / 8 : ℝ)
  let q1 : MvPolynomial (Fin 2) ℝ := X 0 * X 1
  have hid :
      C (64 : ℝ) - quarticLyapPoly - C (1 : ℝ) * lieDerivPoly cubicFieldPoly quarticLyapPoly =
        (1 / 6 : ℝ) • (p1 ^ 2 + r1 ^ 2 + p2 ^ 2 + r2 ^ 2 + p3 ^ 2 + r3 ^ 2) +
          (2 / 3 : ℝ) • q0 ^ 2 + (8 / 3 : ℝ) • q1 ^ 2 + C (215 / 96 : ℝ) := by
    refine MvPolynomial.funext fun x ↦ ?_
    rw [map_sub, map_sub, map_mul, eval_C, eval_C, one_mul, sub_sub, ← map_add,
      quarticLyapPoly_plus_lieDeriv_eval]
    simp only [p1, r1, p2, r2, p3, r3, q0, q1, smul_eq_C_mul, map_add, map_sub, map_mul,
      map_pow, map_neg, map_ofNat, eval_C, eval_X]
    ring
  rw [hid]
  have hdeg_p1 : p1.totalDegree ≤ 3 := by
    dsimp [p1]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine totalDegree_sub_le.trans (max_le ?_ ?_)
      · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
        · exact (totalDegree_pow _ 3).trans (by simp [totalDegree_X])
        · refine (totalDegree_mul _ _).trans ?_
          have h2 : ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2).totalDegree ≤ 2 :=
            (totalDegree_pow _ 2).trans (by simp [totalDegree_X])
          have h1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
            simp [totalDegree_X]
          omega
      · exact (totalDegree_ofNat_mul_le 4 _).trans (by simp [totalDegree_X])
    · exact (totalDegree_ofNat_mul_le 3 _).trans (by simp [totalDegree_X])
  have hdeg_r1 : r1.totalDegree ≤ 3 := by
    dsimp [r1]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
        · rw [totalDegree_neg_eq]
          exact (totalDegree_pow _ 3).trans (by simp [totalDegree_X])
        · refine (totalDegree_mul _ _).trans ?_
          have h1 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
            simp [totalDegree_X]
          have h2 : ((X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2).totalDegree ≤ 2 :=
            (totalDegree_pow _ 2).trans (by simp [totalDegree_X])
          omega
      · exact (totalDegree_ofNat_mul_le 4 _).trans (by simp [totalDegree_X])
    · exact (totalDegree_ofNat_mul_le 3 _).trans (by simp [totalDegree_X])
  have hdeg_p2 : p2.totalDegree ≤ 3 := by
    dsimp [p2]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine totalDegree_sub_le.trans (max_le ?_ ?_)
      · exact (totalDegree_pow _ 3).trans (by simp [totalDegree_X])
      · exact (totalDegree_ofNat_mul_le 4 _).trans (by simp [totalDegree_X])
    · exact (totalDegree_ofNat_mul_le 3 _).trans (by simp [totalDegree_X])
  have hdeg_r2 : r2.totalDegree ≤ 3 := by
    dsimp [r2]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · rw [totalDegree_neg_eq]
        exact (totalDegree_pow _ 3).trans (by simp [totalDegree_X])
      · exact (totalDegree_ofNat_mul_le 4 _).trans (by simp [totalDegree_X])
    · exact (totalDegree_ofNat_mul_le 3 _).trans (by simp [totalDegree_X])
  have hdeg_p3 : p3.totalDegree ≤ 3 := by
    dsimp [p3]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have h2 : ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2).totalDegree ≤ 2 :=
        (totalDegree_pow _ 2).trans (by simp [totalDegree_X])
      have h1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
        simp [totalDegree_X]
      omega
    · exact (totalDegree_ofNat_mul_le 3 _).trans (by simp [totalDegree_X])
  have hdeg_r3 : r3.totalDegree ≤ 3 := by
    dsimp [r3]
    refine totalDegree_sub_le.trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have h1 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
        simp [totalDegree_X]
      have h2 : ((X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2).totalDegree ≤ 2 :=
        (totalDegree_pow _ 2).trans (by simp [totalDegree_X])
      omega
    · exact (totalDegree_ofNat_mul_le 3 _).trans (by simp [totalDegree_X])
  have hdeg_q0 : q0.totalDegree ≤ 3 := by
    dsimp [q0]
    refine totalDegree_sub_le.trans (max_le ?_ (by simp))
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_pow _ 2).trans (by simp [totalDegree_X])
    · exact (totalDegree_pow _ 2).trans (by simp [totalDegree_X])
  have hdeg_q1 : q1.totalDegree ≤ 3 := by
    dsimp [q1]
    exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])
  have hsum6 : IsBoundedDegreeSOS ((4 + 3 - 1) / 2)
      ((1 / 6 : ℝ) • (p1 ^ 2 + r1 ^ 2 + p2 ^ 2 + r2 ^ 2 + p3 ^ 2 + r3 ^ 2)) := by
    refine IsBoundedDegreeSOS.smul (by norm_num) ?_
    exact (((((isBoundedDegreeSOS_sq hdeg_p1).add (isBoundedDegreeSOS_sq hdeg_r1)).add
      (isBoundedDegreeSOS_sq hdeg_p2)).add (isBoundedDegreeSOS_sq hdeg_r2)).add
      (isBoundedDegreeSOS_sq hdeg_p3)).add (isBoundedDegreeSOS_sq hdeg_r3)
  exact ((hsum6.add (IsBoundedDegreeSOS.smul (by norm_num) (isBoundedDegreeSOS_sq hdeg_q0))).add
    (IsBoundedDegreeSOS.smul (by norm_num) (isBoundedDegreeSOS_sq hdeg_q1))).add
    (isBoundedDegreeSOS_C _ (by norm_num))

/-- Bounded-degree SOS feasibility for `quarticLyapPoly` at `b = 64`. -/
theorem isFeasibleLyapSOS_quartic_64 :
    IsFeasibleLyapSOS 1 4 3 1 0 cubicFieldPoly quarticLyapPoly 64 :=
  ⟨quarticLyapPoly_totalDegree_le, isBoundedDegreeSOS_quarticLyap_sub_norm_sq,
    isBoundedDegreeSOS_quartic_64⟩

/-- The sublevel set `{x | quarticLyapEval x ≤ 64}` is a compact absorbing set for
`cubicFieldEval` certified by an explicit degree-3 SOS decomposition. -/
theorem isAbsorbingSet_quartic_64 :
    ODE.IsAbsorbingSet cubicFieldEval
      {x : EuclideanSpace ℝ (Fin 2) | quarticLyapEval x ≤ 64} :=
  isFeasibleLyapSOS_quartic_64.isAbsorbingSet isUnit_one zero_lt_one

end CounterexamplesAndRepairs

/-! ## 4. Nonexistence of Coercive Quadratic Lyapunov Functions -/

section NoQuadraticLyapunov

private lemma mvPoly_finTwo_eq_of_totalDegree_le_two (v : MvPolynomial (Fin 2) ℝ)
    (hv : v.totalDegree ≤ 2) :
    v =
      C (v.coeff 0) +
        C (v.coeff (Finsupp.single 0 1)) * X 0 +
        C (v.coeff (Finsupp.single 1 1)) * X 1 +
        C (v.coeff (Finsupp.single 0 2)) * X 0 ^ 2 +
        C (v.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) * X 0 * X 1 +
        C (v.coeff (Finsupp.single 1 2)) * X 1 ^ 2 := by
  let e01 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let e11 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  let e02 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let e12 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  let emix : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hC0 : (C (v.coeff 0) : MvPolynomial (Fin 2) ℝ) = monomial 0 (v.coeff 0) := C_apply
  have hCX0 : (C (v.coeff e01) * X 0 : MvPolynomial (Fin 2) ℝ) = monomial e01 (v.coeff e01) := by
    rw [C_apply, X, monomial_mul_monomial, zero_add, mul_one]
  have hCX1 : (C (v.coeff e11) * X 1 : MvPolynomial (Fin 2) ℝ) = monomial e11 (v.coeff e11) := by
    rw [C_apply, X, monomial_mul_monomial, zero_add, mul_one]
  have hCX02 :
      (C (v.coeff e02) * X 0 ^ 2 : MvPolynomial (Fin 2) ℝ) = monomial e02 (v.coeff e02) := by
    rw [X_pow_eq_monomial, C_apply, monomial_mul_monomial, zero_add, mul_one]
  have hCXmix :
      (C (v.coeff emix) * X 0 * X 1 : MvPolynomial (Fin 2) ℝ) = monomial emix (v.coeff emix) := by
    rw [mul_assoc, C_apply, X, X, monomial_mul_monomial, monomial_mul_monomial,
      zero_add, mul_one, mul_one]
  have hCX12 :
      (C (v.coeff e12) * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) = monomial e12 (v.coeff e12) := by
    rw [X_pow_eq_monomial, C_apply, monomial_mul_monomial, zero_add, mul_one]
  rw [hC0, hCX0, hCX1, hCX02, hCXmix, hCX12]
  ext s
  have hcoeff_add : ∀ p q : MvPolynomial (Fin 2) ℝ, (p + q).coeff s = p.coeff s + q.coeff s :=
    fun _ _ ↦ by simp
  simp only [hcoeff_add, coeff_monomial]
  by_cases hs : s 0 + s 1 ≤ 2
  · have hs_eq : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
      ext i
      fin_cases i <;> simp
    have hs0 : s 0 ≤ 2 := by omega
    have hs1 : s 1 ≤ 2 := by omega
    rcases h0 : s 0 with _ | _ | _ | _ <;> rcases h1 : s 1 with _ | _ | _ | _ <;> try omega
    all_goals
      rw [hs_eq, h0, h1]
      simp only [e01, e11, e02, e12, emix, Finsupp.ext_iff, Fin.forall_fin_two,
        Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_apply]
      norm_num
  · have hdeg : v.totalDegree < ∑ i ∈ s.support, s i := by
      have hsum : ∑ i ∈ s.support, s i = s 0 + s 1 := by
        have hf : ∑ i ∈ s.support, s i = ∑ i : Fin 2, s i :=
          Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
            Finsupp.notMem_support_iff.mp hi
        rw [hf, Fin.sum_univ_two]
      omega
    rw [coeff_eq_zero_of_totalDegree_lt hdeg]
    have hne0 : (0 : Fin 2 →₀ ℕ) ≠ s := fun h ↦ hs (by subst h; simp)
    have hne01 : e01 ≠ s := fun h ↦ hs (by subst h; simp [e01])
    have hne11 : e11 ≠ s := fun h ↦ hs (by subst h; simp [e11])
    have hne02 : e02 ≠ s := fun h ↦ hs (by subst h; simp [e02])
    have hnemix : emix ≠ s := fun h ↦ hs (by subst h; simp [emix])
    have hne12 : e12 ≠ s := fun h ↦ hs (by subst h; simp [e12])
    simp [hne0, hne01, hne11, hne02, hnemix, hne12]

private lemma neg_quartic_plus_quad_not_nonneg {c4 c2 c0 : ℝ} (hc4 : c4 < 0) :
    ¬ ∀ t : ℝ, 0 ≤ c4 * t ^ 4 + c2 * t ^ 2 + c0 := by
  intro h
  have hpos : 0 < -c4 := neg_pos.mpr hc4
  let t : ℝ := max 1 ((|c2| + |c0| + 1) / (-c4))
  have ht1 : 1 ≤ t := le_max_left 1 _
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  have hdiv : |c2| + |c0| + 1 ≤ (-c4) * t := by
    rw [mul_comm, ← div_le_iff₀ hpos]
    exact le_max_right 1 _
  have ht23 : t ^ 2 ≤ t ^ 3 := by nlinarith
  have ht13 : 1 ≤ t ^ 3 := by nlinarith
  have ht3_nn : 0 ≤ t ^ 3 := pow_nonneg ht0 3
  have hlead : (|c2| + |c0| + 1) * t ^ 3 ≤ (-c4) * t ^ 4 := by
    rw [show (-c4) * t ^ 4 = ((-c4) * t) * t ^ 3 by ring]
    exact mul_le_mul_of_nonneg_right hdiv ht3_nn
  have hc2_bound : c2 * t ^ 2 ≤ |c2| * t ^ 3 :=
    (mul_le_mul_of_nonneg_right (le_abs_self c2) (sq_nonneg t)).trans
      (mul_le_mul_of_nonneg_left ht23 (abs_nonneg c2))
  have hc0_bound : c0 ≤ |c0| * t ^ 3 :=
    (le_abs_self c0).trans (by nlinarith [abs_nonneg c0])
  have ht := h t
  linarith

private lemma pos_cubic_not_nonneg {c3 c2 c1 c0 : ℝ} (hc3 : 0 < c3) :
    ¬ ∀ t : ℝ, 0 ≤ c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0 := by
  intro h
  let M : ℝ := max 1 ((|c2| + |c1| + |c0| + 1) / c3)
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hdiv : |c2| + |c1| + |c0| + 1 ≤ c3 * M := by
    rw [mul_comm, ← div_le_iff₀ hc3]
    exact le_max_right 1 _
  have hM12 : M ≤ M ^ 2 := by nlinarith
  have h12 : 1 ≤ M ^ 2 := by nlinarith
  have hM2_nn : 0 ≤ M ^ 2 := sq_nonneg M
  have hlead : (|c2| + |c1| + |c0| + 1) * M ^ 2 ≤ c3 * M ^ 3 := by
    rw [show c3 * M ^ 3 = (c3 * M) * M ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hdiv hM2_nn
  have hc2_bound : c2 * M ^ 2 ≤ |c2| * M ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self c2) hM2_nn
  have hc1_bound : -c1 * M ≤ |c1| * M ^ 2 :=
    (mul_le_mul_of_nonneg_right (neg_le_abs c1) hM0).trans
      (mul_le_mul_of_nonneg_left hM12 (abs_nonneg c1))
  have hc0_bound : c0 ≤ |c0| * M ^ 2 :=
    (le_abs_self c0).trans (by nlinarith [abs_nonneg c0])
  have hval := h (-M)
  have heq : c3 * (-M) ^ 3 + c2 * (-M) ^ 2 + c1 * (-M) + c0 =
      -(c3 * M ^ 3) + c2 * M ^ 2 + (-c1 * M) + c0 := by ring
  rw [heq] at hval
  linarith

/-- Every quadratic (`totalDegree ≤ 2`) polynomial `v` whose evaluation `polyScalarEval v` is
norm-coercive fails the polynomial Lyapunov inequality for `cubicFieldPoly` for every `α > 0`
and `b : ℝ`. -/
theorem no_quadratic_lyapunov_cubicField {v : MvPolynomial (Fin 2) ℝ} (hv : v.totalDegree ≤ 2)
    (hcoerc : ODE.IsCoercive (polyScalarEval v)) {α : ℝ} (hα : 0 < α) (b : ℝ) :
    ¬ ∀ x : Fin 2 → ℝ, 0 ≤ eval x (C b - v - C α * lieDerivPoly cubicFieldPoly v) := by
  intro hdiss
  let D : ℝ := v.coeff 0
  let E0 : ℝ := v.coeff (Finsupp.single 0 1)
  let E1 : ℝ := v.coeff (Finsupp.single 1 1)
  let A : ℝ := v.coeff (Finsupp.single 0 2)
  let B : ℝ := v.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  let C2 : ℝ := v.coeff (Finsupp.single 1 2)
  have hv_eq :
      v = C D + C E0 * X 0 + C E1 * X 1 + C A * X 0 ^ 2 + C B * X 0 * X 1 + C C2 * X 1 ^ 2 :=
    mvPoly_finTwo_eq_of_totalDegree_le_two v hv
  let w : MvPolynomial (Fin 2) ℝ := C D + C A * X 0 ^ 2 + C B * X 0 * X 1 + C C2 * X 1 ^ 2
  have hw_eval : ∀ x : Fin 2 → ℝ, eval x w = (eval x v + eval (-x) v) / 2 := fun x ↦ by
    conv_lhs => dsimp [w]
    conv_rhs => rw [hv_eq]
    simp only [map_add, map_mul, map_pow, eval_C, eval_X, Pi.neg_apply]
    ring
  have hw_coerc : ODE.IsCoercive (polyScalarEval w) := by
    rw [ODE.isCoercive_iff_forall_exists_norm_le] at hcoerc ⊢
    intro M
    obtain ⟨R, hR⟩ := hcoerc M
    refine ⟨R, fun x hx ↦ ?_⟩
    have hx_neg : R ≤ ‖-x‖ := by simpa only [norm_neg] using hx
    have h1 : M ≤ eval (fun i ↦ x i) v := by
      simpa only [polyScalarEval_apply] using hR x hx
    have h2 : M ≤ eval (-(fun i ↦ x i)) v := hR (-x) hx_neg
    rw [polyScalarEval_apply, hw_eval (fun i ↦ x i)]
    linarith
  have hA_pos : 0 < A := by
    obtain ⟨R, hR⟩ := ODE.isCoercive_iff_forall_exists_norm_le.mp hw_coerc (D + 1)
    let t : ℝ := max R 1
    have ht1 : 1 ≤ t := le_max_right R 1
    have ht0 : 0 ≤ t := zero_le_one.trans ht1
    let xA : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, 0]
    have hxA_norm : ‖xA‖ = t := by
      have hsq : ‖xA‖ ^ 2 = t ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [xA]
      exact (sq_eq_sq₀ (norm_nonneg _) ht0).mp hsq
    have hxA_le : R ≤ ‖xA‖ := hxA_norm.symm ▸ le_max_left R 1
    have hval := hR xA hxA_le
    rw [polyScalarEval_apply] at hval
    have hxA0 : xA 0 = t := rfl
    have hxA1 : xA 1 = 0 := rfl
    have hev : eval (fun i ↦ xA i) w = D + A * t ^ 2 := by
      dsimp [w]
      simp only [map_add, map_mul, map_pow, eval_C, eval_X, hxA0, hxA1]
      ring
    rw [hev] at hval
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos (lt_of_lt_of_le zero_lt_one ht1)
    nlinarith
  have hC2_pos : 0 < C2 := by
    obtain ⟨R, hR⟩ := ODE.isCoercive_iff_forall_exists_norm_le.mp hw_coerc (D + 1)
    let t : ℝ := max R 1
    have ht1 : 1 ≤ t := le_max_right R 1
    have ht0 : 0 ≤ t := zero_le_one.trans ht1
    let xC : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, t]
    have hxC_norm : ‖xC‖ = t := by
      have hsq : ‖xC‖ ^ 2 = t ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [xC]
      exact (sq_eq_sq₀ (norm_nonneg _) ht0).mp hsq
    have hxC_le : R ≤ ‖xC‖ := hxC_norm.symm ▸ le_max_left R 1
    have hval := hR xC hxC_le
    rw [polyScalarEval_apply] at hval
    have hxC0 : xC 0 = 0 := rfl
    have hxC1 : xC 1 = t := rfl
    have hev : eval (fun i ↦ xC i) w = D + C2 * t ^ 2 := by
      dsimp [w]
      simp only [map_add, map_mul, map_pow, eval_C, eval_X, hxC0, hxC1]
      ring
    rw [hev] at hval
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos (lt_of_lt_of_le zero_lt_one ht1)
    nlinarith
  have hw_diss :
      ∀ x : Fin 2 → ℝ, 0 ≤ eval x (C b - w - C α * lieDerivPoly cubicFieldPoly w) := by
    intro x
    have havg :
        eval x (C b - w - C α * lieDerivPoly cubicFieldPoly w) =
          (eval x (C b - v - C α * lieDerivPoly cubicFieldPoly v) +
            eval (-x) (C b - v - C α * lieDerivPoly cubicFieldPoly v)) / 2 := by
      conv_lhs => dsimp [w]
      conv_rhs => rw [hv_eq]
      simp only [lieDerivPoly_def, Fin.sum_univ_two, cubicFieldPoly_def, Matrix.cons_val_zero,
        Matrix.cons_val_one, map_zero, map_one, map_natCast, map_add, map_sub,
        map_mul, map_pow, pderiv_C, pderiv_pow, pderiv_mul, pderiv_X_self,
        pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), eval_C, eval_X, Pi.neg_apply]
      ring
    linarith [hdiss x, hdiss (-x), havg]
  have hw_formula :
      ∀ x : Fin 2 → ℝ,
        eval x (C b - w - C α * lieDerivPoly cubicFieldPoly w) =
          b - D - (A + B * α + 2 * A * α) * x 0 ^ 2 -
            (B + 2 * B * α - 2 * A * α + 2 * C2 * α) * x 0 * x 1 -
            (C2 - B * α + 2 * C2 * α) * x 1 ^ 2 +
            B * α * x 0 ^ 4 + (B + 2 * C2) * α * x 0 ^ 3 * x 1 +
            2 * (A + C2) * α * x 0 ^ 2 * x 1 ^ 2 + (B - 2 * A) * α * x 0 * x 1 ^ 3 -
            B * α * x 1 ^ 4 := by
    intro x
    dsimp [w]
    simp only [lieDerivPoly_def, Fin.sum_univ_two, cubicFieldPoly_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_zero, map_one, map_natCast, map_add, map_sub,
      map_mul, map_pow, pderiv_C, pderiv_pow, pderiv_mul, pderiv_X_self,
      pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), eval_C, eval_X]
    ring
  have hBα_nonneg : 0 ≤ B * α := by
    by_contra hlt
    push Not at hlt
    have hpoly : ∀ t : ℝ,
        0 ≤ (B * α) * t ^ 4 + (-(A + B * α + 2 * A * α)) * t ^ 2 + (b - D) := fun t ↦ by
      have ht := hw_diss ![t, 0]
      rw [hw_formula] at ht
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ht
      linarith
    exact neg_quartic_plus_quad_not_nonneg hlt hpoly
  have hBα_nonpos : B * α ≤ 0 := by
    by_contra hlt
    have hneg : -(B * α) < 0 := by linarith
    have hpoly : ∀ t : ℝ,
        0 ≤ (-(B * α)) * t ^ 4 + (-(C2 - B * α + 2 * C2 * α)) * t ^ 2 + (b - D) := fun t ↦ by
      have ht := hw_diss ![0, t]
      rw [hw_formula] at ht
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ht
      linarith
    exact neg_quartic_plus_quad_not_nonneg hneg hpoly
  have hB0 : B = 0 := by
    have hmul0 : B * α = 0 := le_antisymm hBα_nonpos hBα_nonneg
    exact (mul_eq_zero.mp hmul0).resolve_right hα.ne'
  have hc3_pos : 0 < 2 * C2 * α := by positivity
  have hpoly3 : ∀ t : ℝ,
      0 ≤ (2 * C2 * α) * t ^ 3 + (2 * C2 * α - A) * t ^ 2 + (-2 * C2 * α) * t +
        (b - D - C2 * (1 + 2 * α)) := fun t ↦ by
    have ht := hw_diss ![t, 1]
    rw [hw_formula, hB0] at ht
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ht
    linarith
  exact pos_cubic_not_nonneg hc3_pos hpoly3

/-- Euclidean inner-product form of the no-quadratic-Lyapunov theorem: no degree-`≤ 2` polynomial
`v` with norm-coercive `polyScalarEval v` satisfies
`0 ≤ b - polyScalarEval v x - α * ⟪cubicFieldEval x, ∇ (polyScalarEval v) x⟫_ℝ` everywhere on
`EuclideanSpace ℝ (Fin 2)` for any `α > 0` and `b : ℝ`. -/
theorem no_quadratic_lyapunov_euclidean {v : MvPolynomial (Fin 2) ℝ} (hv : v.totalDegree ≤ 2)
    (hcoerc : ODE.IsCoercive (polyScalarEval v)) {α : ℝ} (hα : 0 < α) (b : ℝ) :
    ¬ ∀ x : EuclideanSpace ℝ (Fin 2),
      0 ≤ b - polyScalarEval v x - α * ⟪cubicFieldEval x, ∇ (polyScalarEval v) x⟫_ℝ := by
  intro hdiss
  refine no_quadratic_lyapunov_cubicField hv hcoerc hα b fun x ↦ ?_
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 x
  have hz := hdiss z
  rw [cubicFieldEval_apply, inner_polyVectorFieldEval_gradient_polyScalarEval, polyScalarEval_apply]
    at hz
  have hcoord : (fun i ↦ z i) = x := rfl
  rw [hcoord] at hz
  simpa only [map_sub, map_mul, eval_C] using hz

end NoQuadraticLyapunov

end Papers.arxiv_2604_26933
