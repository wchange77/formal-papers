module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Fashamiha, David Salac, "A
   Modified Hermite Radial Basis Function for Accurate Interpolation", arXiv:2503.05752,
   https://arxiv.org/abs/2503.05752. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05752.Hermite

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Symmetric Wu HRBF Gram Matrix and Gaussian Nonsingularity

This module formalizes Wu's symmetric Hermite--Birkhoff nonsingularity theory for the 2D Gaussian
HRBF system from Section 2.2 of Fashamiha and Salac, *A Modified Hermite Radial Basis Function for
Accurate Interpolation* (arXiv:2503.05752), together with counterexamples for the Section 2.2
discrepancies:

1. **Symmetric Wu HRBF Gram matrix**: `hrbf2dGaussianSymGramMatrix` is proved symmetric
   (`isSymm_hrbf2dGaussianSymGramMatrix`) and positive definite
   (`posDef_hrbf2dGaussianSymGramMatrix`) for all $\varepsilon \neq 0$ and injective nodes via 2D
   Gaussian Fourier transforms and integration by parts.
2. **Hermite unisolvency and saddle-point invertibility**: `IsHermiteUnisolvent2d` is proved
   both necessary and sufficient for invertibility of `hrbf2dGaussianSymSaddleMatrix`
   (`isUnit_hrbf2dGaussianSymSaddleMatrix_iff`), yielding invertibility of the sign-repaired system
   `hrbf2dGaussianSignRepairedMatrix` (`isUnit_hrbf2dGaussianSignRepairedMatrix`) and of
   `hrbf2dGaussianMatrix` at $l = 0$ (`isUnit_hrbf2dGaussianMatrix_zero`).
3. **Counterexamples and non-vacuity witnesses**: `not_isUnit_hrbf2dGaussianMatrix_one` exhibits an
   injective, Hermite-unisolvent 2-node configuration where the literal-sign system is singular at
   $l = 1$; `not_isUnit_hrbf2dGaussianSymSaddleMatrix_collinear_two` exhibits three distinct
   collinear nodes that fail quadratic Hermite unisolvency; and explicit 2-node witnesses verify
   joint satisfiability.

## Main declarations

* `hrbf2dGaussianSymGramMatrix`, `isSymm_hrbf2dGaussianSymGramMatrix`,
  `posDef_hrbf2dGaussianSymGramMatrix`, `isUnit_hrbf2dGaussianSymGramMatrix`.
* `IsHermiteUnisolvent2d`, `isHermiteUnisolvent2d_zero_of_nonempty`,
  `isHermiteUnisolvent2d_one_of_zero_mem`, `hrbf2dGaussianSymSaddleMatrix`,
  `isUnit_hrbf2dGaussianSymSaddleMatrix`, `isUnit_hrbf2dGaussianSymSaddleMatrix_iff`.
* `hrbf2dSignFlipDiag`, `isUnit_hrbf2dSignFlipDiag`, `hrbf2dGaussianSignRepairedMatrix`,
  `isUnit_hrbf2dGaussianSignRepairedMatrix`, `isUnit_hrbf2dGaussianMatrix_zero`.
* `not_isUnit_hrbf2dGaussianMatrix_one`, `not_isUnit_hrbf2dGaussianSymSaddleMatrix_collinear_two`.

## Source correspondence

`ANM.tex`, Section 2.2 (`\label{hermite-first}`, nonsingularity prose at line 244).

## Formalization Notes

In `ANM.tex` Section 2.2:
1. Even with `(2,3)` fixed to `\vec{A}_{xy}`, `hrbf2dGaussianMatrix` mixes `+\nabla_{\vec{x}}` in
   the kernel-derivative columns with `+\vec{P}_x^T, +\vec{P}_y^T` in the polynomial row; this is
   invertible for $l = 0$ (`isUnit_hrbf2dGaussianMatrix_zero`) and when signs are made consistent
   (`hrbf2dGaussianSignRepairedMatrix`, `hrbf2dGaussianSymSaddleMatrix`), but can be singular at
   $l = 1$ on injective Hermite-unisolvent nodes (`not_isUnit_hrbf2dGaussianMatrix_one`).
2. Distinctness alone does not suffice for $l \ge 1$ without Hermite unisolvency
   (`not_isUnit_hrbf2dGaussianSymSaddleMatrix_collinear_two`).
See `README.md#formalization-notes`.
-/

@[expose] public section

open Matrix Set
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2503_05752

/-! ### 1. Wu's Symmetric 2D Gaussian HRBF Gram Matrix -/

section SymmetricWuNonsingularity

/-- Wu's symmetric 2D Gaussian HRBF Gram matrix
$\begin{pmatrix} A & -A_x & -A_y \\ A_x & -A_{xx} & -A_{xy} \\ A_y & -A_{xy} & -A_{yy}
\end{pmatrix}$. -/
noncomputable def hrbf2dGaussianSymGramMatrix {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) : Matrix (ι ⊕ ι ⊕ ι) (ι ⊕ ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (gauss2dAMatrix ε x)
    (Matrix.fromCols (-gauss2dAxMatrix ε x) (-gauss2dAyMatrix ε x))
    (Matrix.fromRows (gauss2dAxMatrix ε x) (gauss2dAyMatrix ε x))
    (Matrix.fromBlocks (-gauss2dAxxMatrix ε x) (-gauss2dAxyMatrix ε x)
      (-gauss2dAxyMatrix ε x) (-gauss2dAyyMatrix ε x))

/-- Definitional formula for `hrbf2dGaussianSymGramMatrix`. -/
theorem hrbf2dGaussianSymGramMatrix_def {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) :
    hrbf2dGaussianSymGramMatrix ε x =
      Matrix.fromBlocks (gauss2dAMatrix ε x)
        (Matrix.fromCols (-gauss2dAxMatrix ε x) (-gauss2dAyMatrix ε x))
        (Matrix.fromRows (gauss2dAxMatrix ε x) (gauss2dAyMatrix ε x))
        (Matrix.fromBlocks (-gauss2dAxxMatrix ε x) (-gauss2dAxyMatrix ε x)
          (-gauss2dAxyMatrix ε x) (-gauss2dAyyMatrix ε x)) := rfl

/-- Entry `(Sum.inl p, Sum.inl i)` of `hrbf2dGaussianSymGramMatrix`. -/
@[simp, grind =]
theorem hrbf2dGaussianSymGramMatrix_inl_inl {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    hrbf2dGaussianSymGramMatrix ε x (Sum.inl p) (Sum.inl i) =
      gaussianProfile ε ‖x p - x i‖ := by
  simp [hrbf2dGaussianSymGramMatrix_def]

/-- Entry `(Sum.inl p, Sum.inr (Sum.inl i))` of `hrbf2dGaussianSymGramMatrix`. -/
@[simp, grind =]
theorem hrbf2dGaussianSymGramMatrix_inl_inr_inl {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    hrbf2dGaussianSymGramMatrix ε x (Sum.inl p) (Sum.inr (Sum.inl i)) =
      -gauss2dDx ε (x p) (x i) := by
  simp [hrbf2dGaussianSymGramMatrix_def]

/-- Entry `(Sum.inl p, Sum.inr (Sum.inr i))` of `hrbf2dGaussianSymGramMatrix`. -/
@[simp, grind =]
theorem hrbf2dGaussianSymGramMatrix_inl_inr_inr {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    hrbf2dGaussianSymGramMatrix ε x (Sum.inl p) (Sum.inr (Sum.inr i)) =
      -gauss2dDy ε (x p) (x i) := by
  simp [hrbf2dGaussianSymGramMatrix_def]

/-- Entry `(Sum.inr (Sum.inl p), Sum.inl i)` of `hrbf2dGaussianSymGramMatrix`. -/
@[simp, grind =]
theorem hrbf2dGaussianSymGramMatrix_inr_inl_inl {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    hrbf2dGaussianSymGramMatrix ε x (Sum.inr (Sum.inl p)) (Sum.inl i) =
      gauss2dDx ε (x p) (x i) := by
  simp [hrbf2dGaussianSymGramMatrix_def]

/-- Entry `(Sum.inr (Sum.inl p), Sum.inr (Sum.inl i))` of `hrbf2dGaussianSymGramMatrix`. -/
@[simp, grind =]
theorem hrbf2dGaussianSymGramMatrix_inr_inl_inr_inl {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    hrbf2dGaussianSymGramMatrix ε x (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inl i)) =
      -gauss2dDxx ε (x p) (x i) := by
  simp [hrbf2dGaussianSymGramMatrix_def]

/-- Entry `(Sum.inr (Sum.inl p), Sum.inr (Sum.inr i))` of `hrbf2dGaussianSymGramMatrix`. -/
@[simp, grind =]
theorem hrbf2dGaussianSymGramMatrix_inr_inl_inr_inr {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    hrbf2dGaussianSymGramMatrix ε x (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inr i)) =
      -gauss2dDxy ε (x p) (x i) := by
  simp [hrbf2dGaussianSymGramMatrix_def]

/-- Entry `(Sum.inr (Sum.inr p), Sum.inl i)` of `hrbf2dGaussianSymGramMatrix`. -/
@[simp, grind =]
theorem hrbf2dGaussianSymGramMatrix_inr_inr_inl {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    hrbf2dGaussianSymGramMatrix ε x (Sum.inr (Sum.inr p)) (Sum.inl i) =
      gauss2dDy ε (x p) (x i) := by
  simp [hrbf2dGaussianSymGramMatrix_def]

/-- Entry `(Sum.inr (Sum.inr p), Sum.inr (Sum.inl i))` of `hrbf2dGaussianSymGramMatrix`. -/
@[simp, grind =]
theorem hrbf2dGaussianSymGramMatrix_inr_inr_inr_inl {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    hrbf2dGaussianSymGramMatrix ε x (Sum.inr (Sum.inr p)) (Sum.inr (Sum.inl i)) =
      -gauss2dDxy ε (x p) (x i) := by
  simp [hrbf2dGaussianSymGramMatrix_def]

/-- Entry `(Sum.inr (Sum.inr p), Sum.inr (Sum.inr i))` of `hrbf2dGaussianSymGramMatrix`. -/
@[simp, grind =]
theorem hrbf2dGaussianSymGramMatrix_inr_inr_inr_inr {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    hrbf2dGaussianSymGramMatrix ε x (Sum.inr (Sum.inr p)) (Sum.inr (Sum.inr i)) =
      -gauss2dDyy ε (x p) (x i) := by
  simp [hrbf2dGaussianSymGramMatrix_def]

/-- Symmetry of `hrbf2dGaussianSymGramMatrix`. -/
theorem isSymm_hrbf2dGaussianSymGramMatrix {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) :
    (hrbf2dGaussianSymGramMatrix ε x).IsSymm := by
  ext r c
  rcases r with i | (i | i) <;> rcases c with j | (j | j) <;>
    simp only [Matrix.transpose_apply,
      hrbf2dGaussianSymGramMatrix_inl_inl, hrbf2dGaussianSymGramMatrix_inl_inr_inl,
      hrbf2dGaussianSymGramMatrix_inl_inr_inr, hrbf2dGaussianSymGramMatrix_inr_inl_inl,
      hrbf2dGaussianSymGramMatrix_inr_inl_inr_inl, hrbf2dGaussianSymGramMatrix_inr_inl_inr_inr,
      hrbf2dGaussianSymGramMatrix_inr_inr_inl, hrbf2dGaussianSymGramMatrix_inr_inr_inr_inl,
      hrbf2dGaussianSymGramMatrix_inr_inr_inr_inr]
  · rw [norm_sub_rev]
  · rw [gauss2dDx_swap]
  · rw [gauss2dDy_swap]
  · rw [gauss2dDx_swap, neg_neg]
  · rw [gauss2dDxx_swap]
  · rw [gauss2dDxy_swap]
  · rw [gauss2dDy_swap, neg_neg]
  · rw [gauss2dDxy_swap]
  · rw [gauss2dDyy_swap]

/-! #### 1a. Complex exponential linear-polynomial independence and separating vector -/

private lemma exists_separating_vector_2d {ι : Type*} [Finite ι]
    {x : ι → EuclideanSpace ℝ (Fin 2)} (hx : Function.Injective x) :
    ∃ u : EuclideanSpace ℝ (Fin 2), Function.Injective (fun a : ι ↦ ⟪x a, u⟫_ℝ) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices h : ∀ S : Finset (ι × ι), (∀ p ∈ S, p.1 ≠ p.2) →
      ∃ u : EuclideanSpace ℝ (Fin 2), ∀ p ∈ S, ⟪x p.1 - x p.2, u⟫_ℝ ≠ 0 by
    obtain ⟨u, hu⟩ := h (Finset.univ.filter fun p : ι × ι ↦ p.1 ≠ p.2)
      fun _ hp ↦ (Finset.mem_filter.mp hp).2
    refine ⟨u, fun a b hab ↦ ?_⟩
    dsimp only at hab
    by_contra hne
    exact hu (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      (by rw [inner_sub_left, hab, sub_self])
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨0, by simp⟩
  | insert q S _ ih =>
    intro hne
    obtain ⟨u, hu⟩ := ih fun p hp ↦ hne p (Finset.mem_insert_of_mem hp)
    let v : EuclideanSpace ℝ (Fin 2) := x q.1 - x q.2
    have hv : ⟪x q.1 - x q.2, v⟫_ℝ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr
        (sub_ne_zero.mpr fun heq ↦ hne q (Finset.mem_insert_self q S) (hx heq)))
    obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset
      ((insert q S).image fun p ↦ -⟪x p.1 - x p.2, u⟫_ℝ / ⟪x p.1 - x p.2, v⟫_ℝ)
    refine ⟨u + s • v, fun p hp hzero ↦ ?_⟩
    rw [inner_add_right, real_inner_smul_right] at hzero
    by_cases hpv : ⟪x p.1 - x p.2, v⟫_ℝ = 0
    · rw [hpv, mul_zero, add_zero] at hzero
      exact (Finset.mem_insert.mp hp).elim (fun h ↦ hv (h ▸ hpv)) (fun hpS ↦ hu p hpS hzero)
    · exact hs ((show s = -⟪x p.1 - x p.2, u⟫_ℝ / ⟪x p.1 - x p.2, v⟫_ℝ by
        field_simp [hpv]
        linarith) ▸ Finset.mem_image_of_mem _ hp)

private lemma eq_zero_of_sum_cexp_eq_zero_linear {ι : Type*} [Fintype ι] {z : ι → ℂ}
    (hz : Function.Injective z) {a b : ι → ℂ}
    (hsum : ∀ s : ℝ, ∑ i : ι, (a i + b i * (s : ℂ)) * Complex.exp (z i * (s : ℂ)) = 0) :
    ∀ i : ι, a i = 0 ∧ b i = 0 := by
  classical
  let coeff0 : ι → ℕ → ℂ := fun i k ↦
    if k = 0 then a i else a i * z i ^ k + (k : ℂ) * b i * z i ^ (k - 1)
  have hpow (k : ℕ) (s : ℝ) :
      ∑ i : ι, (coeff0 i k + b i * z i ^ k * (s : ℂ)) * Complex.exp (z i * (s : ℂ)) = 0 := by
    induction k generalizing s with
    | zero => simpa [coeff0] using hsum s
    | succ k ih =>
      have hderiv : HasDerivAt (fun t : ℝ ↦ ∑ i : ι, (coeff0 i k + b i * z i ^ k * (t : ℂ)) *
            Complex.exp (z i * (t : ℂ))) (∑ i : ι, (coeff0 i (k + 1) +
            b i * z i ^ (k + 1) * (s : ℂ)) * Complex.exp (z i * (s : ℂ))) s := by
        refine HasDerivAt.fun_sum fun i _ ↦ ?_
        convert ((by simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul
            (b i * z i ^ k)).const_add (coeff0 i k) : HasDerivAt (fun t : ℝ ↦ coeff0 i k +
            b i * z i ^ k * (t : ℂ)) (b i * z i ^ k) s).mul (by simpa [mul_comm] using
            ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (z i)).cexp)) using 1
        cases k with
        | zero =>
          simp [coeff0]
          ring
        | succ k =>
          simp only [coeff0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          rw [pow_succ (z i) (k + 1), pow_succ (z i) k]
          ring
      exact hderiv.unique (by
        rw [show (fun t : ℝ ↦ ∑ i : ι, (coeff0 i k + b i * z i ^ k *
          (t : ℂ)) * Complex.exp (z i * (t : ℂ))) = 0 from funext ih]
        exact hasDerivAt_const s 0)
  have hmom (k : ℕ) : ∑ i : ι, coeff0 i k = 0 := by simpa using hpow k 0
  have hpoly (P : Polynomial ℂ) :
      ∑ i : ι, (a i * P.eval (z i) + b i * P.derivative.eval (z i)) = 0 := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [show ∑ i : ι, (a i * (p + q).eval (z i) + b i * (p + q).derivative.eval (z i)) =
          (∑ i, (a i * p.eval (z i) + b i * p.derivative.eval (z i))) +
            (∑ i, (a i * q.eval (z i) + b i * q.derivative.eval (z i))) from by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp [Polynomial.eval_add, Polynomial.derivative_add]
          ring,
        hp, hq, add_zero]
    | monomial k c =>
      rw [show ∑ i : ι, (a i * (Polynomial.monomial k c).eval (z i) +
          b i * (Polynomial.monomial k c).derivative.eval (z i)) = c * ∑ i : ι, coeff0 i k from by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Polynomial.eval_monomial, Polynomial.derivative_monomial, Polynomial.eval_monomial]
        cases k with
        | zero =>
          simp [coeff0]
          ring
        | succ k =>
          simp only [coeff0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          ring,
        hmom k, mul_zero]
  let Q (i₀ : ι) : Polynomial ℂ := ∏ j ∈ Finset.univ.erase i₀, (Polynomial.X - Polynomial.C (z j))
  have hQ_zero (i₀ i) (hi : i ≠ i₀) : (Q i₀).eval (z i) = 0 := by
    simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) (sub_self _)
  have hQ_ne (i₀) : (Q i₀).eval (z i₀) ≠ 0 := by
    simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr fun heq ↦
      (Finset.mem_erase.mp hj).1 (hz heq).symm
  have hb_all (i₀ : ι) : b i₀ = 0 := by
    let P : Polynomial ℂ := (Polynomial.X - Polynomial.C (z i₀)) * (Q i₀ ^ 2)
    have hPe (i) : P.eval (z i) = 0 := by
      simp only [P, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow]
      by_cases hi : i = i₀ <;> simp [*, hQ_zero i₀ i]
    have hPd : P.derivative = Q i₀ ^ 2 + (Polynomial.X - Polynomial.C (z i₀)) * (2 * Q i₀ *
        (Q i₀).derivative) := by
      simp only [P, Polynomial.derivative_mul,
        Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
        one_mul, show (Q i₀ ^ 2).derivative = 2 * Q i₀ * (Q i₀).derivative by
          rw [sq, Polynomial.derivative_mul]
          ring]
    have hPde (i) : P.derivative.eval (z i) = if i = i₀ then ((Q i₀).eval (z i₀)) ^ 2 else 0 := by
      rw [hPd]
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      by_cases hi : i = i₀ <;> simp [*, hQ_zero i₀ i]
    have hP0 := hpoly P
    simp_rw [hPe, mul_zero, zero_add, hPde, mul_ite, mul_zero] at hP0
    rw [Finset.sum_ite_eq' Finset.univ i₀] at hP0
    simp only [Finset.mem_univ, ↓reduceIte] at hP0
    exact (mul_eq_zero.mp hP0).resolve_right (pow_ne_zero 2 (hQ_ne i₀))
  have ha_all (i₀ : ι) : a i₀ = 0 := by
    have hQ0 := hpoly (Q i₀)
    simp_rw [hb_all, zero_mul, add_zero] at hQ0
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [hQ_zero i₀ i hi, mul_zero])
      (fun h ↦ (h (Finset.mem_univ i₀)).elim)] at hQ0
    exact (mul_eq_zero.mp hQ0).resolve_right (hQ_ne i₀)
  exact fun i ↦ ⟨ha_all i, hb_all i⟩

/-! #### 1b. 1D Gaussian Fourier moments via integration by parts -/

private noncomputable def gaussFourierIntegrand (b u t : ℝ) : ℂ :=
  Complex.exp (-(b : ℂ) * (t : ℂ) ^ 2 + Complex.I * (u : ℂ) * (t : ℂ))

private lemma integrable_pow_mul_gaussFourierIntegrand {b : ℝ} (hb : 0 < b) (u : ℝ) :
    ∀ k ∈ ({0, 1, 2} : Finset ℕ),
      MeasureTheory.Integrable (fun t : ℝ ↦ (t : ℂ) ^ k * gaussFourierIntegrand b u t) := by
  intro k hk
  have hk_int : MeasureTheory.Integrable (fun t : ℝ ↦ |t| ^ k * Real.exp (-b * t ^ 2)) := by
    rcases Finset.mem_insert.mp hk with rfl | hk
    · simpa using integrable_exp_neg_mul_sq hb
    rcases Finset.mem_insert.mp hk with rfl | hk
    · simpa using (integrable_mul_exp_neg_mul_sq hb).norm
    · obtain rfl : k = 2 := Finset.mem_singleton.mp hk
      simpa [sq_abs, Real.rpow_two] using
        integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)
  refine hk_int.mono' (Continuous.aestronglyMeasurable (by unfold gaussFourierIntegrand; fun_prop))
    (Filter.Eventually.of_forall fun t ↦ ?_)
  have hnorm : ‖gaussFourierIntegrand b u t‖ = Real.exp (-b * t ^ 2) := by
    rw [gaussFourierIntegrand, Complex.norm_exp]
    congr 1
    simp [Complex.add_re, Complex.mul_re, sq]
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, hnorm, le_refl]

private lemma hasDerivAt_gaussFourierIntegrand (b u t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ gaussFourierIntegrand b u s)
      ((-2 * (b : ℂ) * (t : ℂ) + Complex.I * (u : ℂ)) * gaussFourierIntegrand b u t) t := by
  have ht : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have h1 : HasDerivAt (fun s : ℝ ↦ -((b : ℂ) * (s : ℂ) ^ 2) + Complex.I * (u : ℂ) * (s : ℂ))
      (-2 * (b : ℂ) * (t : ℂ) + Complex.I * (u : ℂ)) t := by
    convert ((ht.pow 2).const_mul (b : ℂ)).neg.add (ht.const_mul (Complex.I * (u : ℂ))) using 1
    ring
  convert h1.cexp using 1
  · ext s
    simp [gaussFourierIntegrand]
  · simp [gaussFourierIntegrand]
    ring

private lemma inv_two_mul_inv4 {ε : ℝ} (hε : ε ≠ 0) :
    (2 * (((4 * ε ^ 2)⁻¹ : ℝ) : ℂ))⁻¹ = ((2 * ε ^ 2 : ℝ) : ℂ) := by
  push_cast
  field_simp [hε]
  ring

private lemma integral_gaussFourierIntegrand_ibp (b u : ℝ)
    (f f' : ℝ → ℂ) (hf : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hf' : MeasureTheory.Integrable (fun t ↦ f' t * gaussFourierIntegrand b u t))
    (hf0 : MeasureTheory.Integrable (fun t ↦ f t * gaussFourierIntegrand b u t))
    (hf1 : MeasureTheory.Integrable (fun t ↦ f t * ((t : ℂ) * gaussFourierIntegrand b u t))) :
    (2 * (b : ℂ)) * ∫ t : ℝ, f t * ((t : ℂ) * gaussFourierIntegrand b u t) =
      (∫ t : ℝ, f' t * gaussFourierIntegrand b u t) +
        Complex.I * (u : ℂ) * ∫ t : ℝ, f t * gaussFourierIntegrand b u t := by
  have heq : ∀ t : ℝ, f t * ((-2 * (b : ℂ) * (t : ℂ) + Complex.I * (u : ℂ)) *
        gaussFourierIntegrand b u t) =
      (-2 * (b : ℂ)) * (f t * ((t : ℂ) * gaussFourierIntegrand b u t)) +
        (Complex.I * (u : ℂ)) * (f t * gaussFourierIntegrand b u t) := fun t ↦ by ring
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun t _ ↦ hf t) (fun t _ ↦ hasDerivAt_gaussFourierIntegrand b u t)
    ((hf1.const_mul (-2 * (b : ℂ))).add (hf0.const_mul (Complex.I * (u : ℂ))) |>.congr
      (Filter.Eventually.of_forall fun t ↦ (heq t).symm)) hf' hf0
  simp_rw [heq] at hibp
  rw [MeasureTheory.integral_add (hf1.const_mul _) (hf0.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hibp
  linear_combination -hibp

private lemma integral_gaussFourierIntegrand_zero {ε : ℝ} (hε : ε ≠ 0) (u : ℝ) :
    ∫ t : ℝ, gaussFourierIntegrand (4 * ε ^ 2)⁻¹ u t =
      ((Real.sqrt (Real.pi * (4 * ε ^ 2)) : ℝ) : ℂ) * ((Real.exp (-(ε ^ 2 * u ^ 2)) : ℝ) : ℂ) := by
  let b : ℝ := (4 * ε ^ 2)⁻¹
  have hb : 0 < b := by
    dsimp [b]
    positivity
  have hfg := fourierIntegral_gaussian (by simpa using hb : 0 < (b : ℂ).re) (u : ℂ)
  rw [show (fun t : ℝ ↦ Complex.exp (Complex.I * (u : ℂ) * (t : ℂ)) *
      Complex.exp (-(b : ℂ) * (t : ℂ) ^ 2)) = fun t ↦ gaussFourierIntegrand b u t from by
      ext t
      rw [← Complex.exp_add, gaussFourierIntegrand]
      congr 1
      ring] at hfg
  rw [hfg, show (Real.pi / (b : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi * (4 * ε ^ 2)) : ℝ) :
      ℂ) from by
      rw [show (Real.pi : ℂ) / (b : ℂ) = ((Real.pi * (4 * ε ^ 2) : ℝ) : ℂ) by
          dsimp [b]
          push_cast
          rw [div_inv_eq_mul],
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by
          push_cast
          rfl,
        ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow],
    show Complex.exp (-(u : ℂ) ^ 2 / (4 * (b : ℂ))) = ((Real.exp (-(ε ^ 2 * u ^ 2)) : ℝ) : ℂ) from
      by
      rw [show -(u : ℂ) ^ 2 / (4 * (b : ℂ)) = ((-(ε ^ 2 * u ^ 2) : ℝ) : ℂ) by
          dsimp [b]
          push_cast
          field_simp [hε],
        ← Complex.ofReal_exp]]

private lemma integral_gaussFourierIntegrand_one {ε : ℝ} (hε : ε ≠ 0) (u : ℝ) :
    ∫ t : ℝ, (t : ℂ) * gaussFourierIntegrand (4 * ε ^ 2)⁻¹ u t =
      Complex.I * ((2 * ε ^ 2 * u : ℝ) : ℂ) * ∫ t : ℝ, gaussFourierIntegrand (4 * ε ^ 2)⁻¹ u t := by
  let b : ℝ := (4 * ε ^ 2)⁻¹
  have hb : 0 < b := by
    dsimp [b]
    positivity
  have hsol := integral_gaussFourierIntegrand_ibp b u (fun _ ↦ 1) (fun _ ↦ 0)
    (fun t ↦ hasDerivAt_const t 1)
    (by simp only [zero_mul]; exact MeasureTheory.integrable_zero ℝ ℂ _)
    (by simpa using integrable_pow_mul_gaussFourierIntegrand hb u 0 (by simp))
    (by simpa using integrable_pow_mul_gaussFourierIntegrand hb u 1 (by simp))
  simp only [one_mul, zero_mul, MeasureTheory.integral_zero, zero_add] at hsol
  have hbne : (2 * (b : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne')
  rw [← inv_mul_cancel_left₀ hbne (∫ t : ℝ, (t : ℂ) * gaussFourierIntegrand b u t), hsol,
    show b = (4 * ε ^ 2)⁻¹ from rfl, inv_two_mul_inv4 hε]
  push_cast
  ring

private lemma integral_gaussFourierIntegrand_two {ε : ℝ} (hε : ε ≠ 0) (u : ℝ) :
    ∫ t : ℝ, (t : ℂ) ^ 2 * gaussFourierIntegrand (4 * ε ^ 2)⁻¹ u t =
      ((2 * ε ^ 2 - 4 * ε ^ 4 * u ^ 2 : ℝ) : ℂ) *
        ∫ t : ℝ, gaussFourierIntegrand (4 * ε ^ 2)⁻¹ u t := by
  let b : ℝ := (4 * ε ^ 2)⁻¹
  have hb : 0 < b := by
    dsimp [b]
    positivity
  have hsol := integral_gaussFourierIntegrand_ibp b u (fun t : ℝ ↦ (t : ℂ)) (fun _ ↦ 1)
    (fun _ ↦ Complex.ofRealCLM.hasDerivAt)
    (by simpa using integrable_pow_mul_gaussFourierIntegrand hb u 0 (by simp))
    (by simpa using integrable_pow_mul_gaussFourierIntegrand hb u 1 (by simp))
    ((integrable_pow_mul_gaussFourierIntegrand hb u 2 (by simp)).congr
      (.of_forall fun t ↦ by simp [sq, mul_assoc]))
  simp only [one_mul, show ∀ t : ℝ, (t : ℂ) * ((t : ℂ) * gaussFourierIntegrand b u t) =
    (t : ℂ) ^ 2 * gaussFourierIntegrand b u t from fun t ↦ by ring] at hsol
  rw [integral_gaussFourierIntegrand_one hε u] at hsol
  have hbne : (2 * (b : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne')
  rw [← inv_mul_cancel_left₀ hbne (∫ t : ℝ, (t : ℂ) ^ 2 * gaussFourierIntegrand b u t), hsol,
    show b = (4 * ε ^ 2)⁻¹ from rfl, inv_two_mul_inv4 hε]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-! #### 1c. Positive definiteness of Wu's symmetric Gram matrix -/

private lemma sum_fin9 {α : Type*} [AddCommMonoid α] (f : Fin 9 → α) :
    ∑ m : Fin 9, f m = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [show (Finset.univ : Finset (Fin 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

private noncomputable def hrbfPairTerm (wp αp βp wi αi βi b u v' : ℝ) (m : Fin 9)
    (z : ℝ × ℝ) : ℂ :=
  let f (k₁ k₂ : ℕ) : ℂ := ((z.1 : ℂ) ^ k₁ * gaussFourierIntegrand b u z.1) *
    ((z.2 : ℂ) ^ k₂ * gaussFourierIntegrand b v' z.2)
  match m with
  | 0 => (wp * wi : ℂ) * f 0 0
  | 1 => (-Complex.I * (wp * αi : ℂ)) * f 1 0
  | 2 => (-Complex.I * (wp * βi : ℂ)) * f 0 1
  | 3 => (Complex.I * (αp * wi : ℂ)) * f 1 0
  | 4 => (αp * αi : ℂ) * f 2 0
  | 5 => (αp * βi : ℂ) * f 1 1
  | 6 => (Complex.I * (βp * wi : ℂ)) * f 0 1
  | 7 => (βp * αi : ℂ) * f 1 1
  | 8 => (βp * βi : ℂ) * f 0 2

private lemma integrable_hrbfPairTerm (wp αp βp wi αi βi : ℝ) {b : ℝ} (hb : 0 < b) (u v' : ℝ)
    (m : Fin 9) : MeasureTheory.Integrable (hrbfPairTerm wp αp βp wi αi βi b u v' m) := by
  have hf (k₁ k₂) (hk₁ : k₁ ∈ ({0, 1, 2} : Finset ℕ)) (hk₂ : k₂ ∈ ({0, 1, 2} : Finset ℕ)) :
      MeasureTheory.Integrable (fun z : ℝ × ℝ ↦ ((z.1 : ℂ) ^ k₁ * gaussFourierIntegrand b u z.1) *
        ((z.2 : ℂ) ^ k₂ * gaussFourierIntegrand b v' z.2)) := by
    rw [MeasureTheory.Measure.volume_eq_prod]
    exact (integrable_pow_mul_gaussFourierIntegrand hb u k₁ hk₁).mul_prod
      (integrable_pow_mul_gaussFourierIntegrand hb v' k₂ hk₂)
  fin_cases m <;> exact (hf _ _ (by simp) (by simp)).const_mul _

private lemma integral_hrbfPair {ε : ℝ} (hε : ε ≠ 0) (wp αp βp wi αi βi : ℝ)
    (xp xi : EuclideanSpace ℝ (Fin 2)) :
    ∫ z : ℝ × ℝ, (∑ m : Fin 9, hrbfPairTerm wp αp βp wi αi βi (4 * ε ^ 2)⁻¹
        (ptX xp - ptX xi) (ptY xp - ptY xi) m z) =
      ((Real.pi * (4 * ε ^ 2) * (wp * wi * gaussianProfile ε ‖xp - xi‖ +
        wp * αi * (-gauss2dDx ε xp xi) + wp * βi * (-gauss2dDy ε xp xi) +
        αp * wi * (gauss2dDx ε xp xi) + αp * αi * (-gauss2dDxx ε xp xi) +
        αp * βi * (-gauss2dDxy ε xp xi) + βp * wi * (gauss2dDy ε xp xi) +
        βp * αi * (-gauss2dDxy ε xp xi) + βp * βi * (-gauss2dDyy ε xp xi)) : ℝ) : ℂ) := by
  set b : ℝ := (4 * ε ^ 2)⁻¹
  have hb : 0 < b := by
    dsimp [b]
    positivity
  set u := ptX xp - ptX xi
  set v' := ptY xp - ptY xi
  set C₁ : ℝ := Real.sqrt (Real.pi * (4 * ε ^ 2))
  have hC1_sq : (C₁ : ℂ) ^ 2 = ((Real.pi * (4 * ε ^ 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  have hint_f (k₁ k₂) : ∫ z : ℝ × ℝ, ((z.1 : ℂ) ^ k₁ * gaussFourierIntegrand b u z.1) *
      ((z.2 : ℂ) ^ k₂ * gaussFourierIntegrand b v' z.2) = (∫ s : ℝ, (s : ℂ) ^ k₁ *
        gaussFourierIntegrand b u s) * (∫ t : ℝ, (t : ℂ) ^ k₂ * gaussFourierIntegrand b v' t) := by
    rw [MeasureTheory.Measure.volume_eq_prod]
    exact MeasureTheory.integral_prod_mul (fun s : ℝ ↦ (s : ℂ) ^ k₁ * gaussFourierIntegrand b u s)
      (fun t : ℝ ↦ (t : ℂ) ^ k₂ * gaussFourierIntegrand b v' t)
  have hphi_split : gaussianProfile ε ‖xp - xi‖ =
      Real.exp (-(ε ^ 2 * u ^ 2)) * Real.exp (-(ε ^ 2 * v' ^ 2)) := by
    rw [gaussianProfile_def, ← Real.exp_add]
    congr 1
    have hnorm : ‖xp - xi‖ ^ 2 = u ^ 2 + v' ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [u, v', ptX_def, ptY_def]
    rw [mul_pow, hnorm]
    ring
  change ∫ z : ℝ × ℝ, (∑ m : Fin 9, hrbfPairTerm wp αp βp wi αi βi b u v' m z) = _
  rw [MeasureTheory.integral_finsetSum _ fun m _ ↦
      integrable_hrbfPairTerm wp αp βp wi αi βi hb u v' m, sum_fin9]
  dsimp only [hrbfPairTerm]
  simp only [MeasureTheory.integral_const_mul]
  simp_rw [hint_f]
  simp only [pow_zero, one_mul, pow_one]
  rw [show b = (4 * ε ^ 2)⁻¹ from rfl, integral_gaussFourierIntegrand_one hε u,
    integral_gaussFourierIntegrand_one hε v', integral_gaussFourierIntegrand_two hε u,
    integral_gaussFourierIntegrand_two hε v', integral_gaussFourierIntegrand_zero hε u,
    integral_gaussFourierIntegrand_zero hε v']
  simp only [gauss2dDx_def, gauss2dDy_def, gauss2dDxx_def, gauss2dDxy_def, gauss2dDyy_def,
    hphi_split, show Real.sqrt (Real.pi * (4 * ε ^ 2)) = C₁ from rfl,
    show ptX xp - ptX xi = u from rfl, show ptY xp - ptY xi = v' from rfl]
  push_cast
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  simp only [hI2, hC1_sq]
  push_cast
  ring

private noncomputable def hrbfFourierIntegrand {ι : Type*} [Fintype ι] (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (w α βv : ι → ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.exp (-((4 * ε ^ 2)⁻¹ * (z.1 ^ 2 + z.2 ^ 2))) *
    ‖∑ p : ι, ((w p : ℂ) + Complex.I * ((α p : ℂ) * z.1 + (βv p : ℂ) * z.2)) *
      Complex.exp (Complex.I * ((ptX (x p) : ℂ) * z.1 + (ptY (x p) : ℂ) * z.2))‖ ^ 2

private lemma hrbfSymGram_quadratic_integral {ι : Type*} [Fintype ι] {ε : ℝ} (hε : ε ≠ 0)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (w α βv : ι → ℝ) :
    MeasureTheory.Integrable (hrbfFourierIntegrand ε x w α βv) ∧
      Real.pi * (4 * ε ^ 2) *
          (star (Sum.elim w (Sum.elim α βv)) ⬝ᵥ
            hrbf2dGaussianSymGramMatrix ε x *ᵥ Sum.elim w (Sum.elim α βv)) =
        ∫ z : ℝ × ℝ, hrbfFourierIntegrand ε x w α βv z := by
  let b : ℝ := (4 * ε ^ 2)⁻¹
  have hb : 0 < b := by
    dsimp [b]
    positivity
  let L : ι → ℝ × ℝ → ℂ := fun p z ↦ (α p : ℂ) * z.1 + (βv p : ℂ) * z.2
  let θ : ι → ℝ × ℝ → ℂ := fun p z ↦ (ptX (x p) : ℂ) * z.1 + (ptY (x p) : ℂ) * z.2
  let cTerm : ι → ℝ × ℝ → ℂ := fun p z ↦ ((w p : ℂ) + Complex.I * L p z) *
    Complex.exp (Complex.I * θ p z)
  let pairFn : ι → ι → ℝ × ℝ → ℂ := fun p i z ↦ ∑ m : Fin 9, hrbfPairTerm (w p) (α p) (βv p)
    (w i) (α i) (βv i) b (ptX (x p) - ptX (x i)) (ptY (x p) - ptY (x i)) m z
  have hpair_int (p i) : MeasureTheory.Integrable (pairFn p i) :=
    MeasureTheory.integrable_finsetSum _ fun m _ ↦
      integrable_hrbfPairTerm (w p) (α p) (βv p) (w i) (α i) (βv i) hb _ _ m
  have hpoint : ∀ z : ℝ × ℝ,
      (∑ p : ι, ∑ i : ι, pairFn p i z) = (hrbfFourierIntegrand ε x w α βv z : ℂ) := by
    intro z
    let S : ℂ := ∑ p : ι, cTerm p z
    have hconj : starRingEnd ℂ S = ∑ i : ι, ((w i : ℂ) - Complex.I * L i z) *
        Complex.exp (-(Complex.I * θ i z)) := by
      simp only [S, cTerm, L, θ, map_sum, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I,
        ← Complex.exp_conj]
      exact Finset.sum_congr rfl fun i _ ↦ by congr 2 <;> ring
    have hexp_split (p i : ι) : ((Real.exp (-b * (z.1 ^ 2 + z.2 ^ 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * θ p z) * Complex.exp (-(Complex.I * θ i z)) =
        gaussFourierIntegrand b (ptX (x p) - ptX (x i)) z.1 *
          gaussFourierIntegrand b (ptY (x p) - ptY (x i)) z.2 := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, gaussFourierIntegrand,
        gaussFourierIntegrand, ← Complex.exp_add]
      congr 1
      simp only [θ]
      push_cast
      ring
    have hprod_expand : ((Real.exp (-b * (z.1 ^ 2 + z.2 ^ 2)) : ℝ) : ℂ) * (S * starRingEnd ℂ S) =
        ∑ p : ι, ∑ i : ι, pairFn p i z := by
      rw [hconj, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [pairFn, sum_fin9, hrbfPairTerm, pow_zero, pow_one, one_mul]
      calc ((Real.exp (-b * (z.1 ^ 2 + z.2 ^ 2)) : ℝ) : ℂ) * (cTerm p z *
            (((w i : ℂ) - Complex.I * L i z) * Complex.exp (-(Complex.I * θ i z))))
          = (((w p : ℂ) + Complex.I * L p z) * ((w i : ℂ) - Complex.I * L i z)) *
              (((Real.exp (-b * (z.1 ^ 2 + z.2 ^ 2)) : ℝ) : ℂ) *
                Complex.exp (Complex.I * θ p z) * Complex.exp (-(Complex.I * θ i z))) := by
            simp only [cTerm]
            ring
        _ = _ := by
          rw [hexp_split p i]
          simp only [L]
          have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
          ring_nf
          simp only [hI2]
          ring
    rw [← hprod_expand, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp [hrbfFourierIntegrand, S, cTerm, L, θ, b]
  have hH_int : MeasureTheory.Integrable (hrbfFourierIntegrand ε x w α βv) := by
    simpa [Complex.ofReal_re] using ((MeasureTheory.integrable_finsetSum _ fun p _ ↦
      MeasureTheory.integrable_finsetSum _ fun i _ ↦ hpair_int p i).congr (.of_forall hpoint)).re
  have hquad : star (Sum.elim w (Sum.elim α βv)) ⬝ᵥ
      hrbf2dGaussianSymGramMatrix ε x *ᵥ Sum.elim w (Sum.elim α βv) = ∑ p : ι, ∑ i : ι,
      (w p * w i * gaussianProfile ε ‖x p - x i‖ + w p * α i * (-gauss2dDx ε (x p) (x i)) +
        w p * βv i * (-gauss2dDy ε (x p) (x i)) + α p * w i * (gauss2dDx ε (x p) (x i)) +
        α p * α i * (-gauss2dDxx ε (x p) (x i)) + α p * βv i * (-gauss2dDxy ε (x p) (x i)) +
        βv p * w i * (gauss2dDy ε (x p) (x i)) + βv p * α i * (-gauss2dDxy ε (x p) (x i)) +
        βv p * βv i * (-gauss2dDyy ε (x p) (x i))) := by
    rw [star_trivial]
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      hrbf2dGaussianSymGramMatrix_inl_inl, hrbf2dGaussianSymGramMatrix_inl_inr_inl,
      hrbf2dGaussianSymGramMatrix_inl_inr_inr, hrbf2dGaussianSymGramMatrix_inr_inl_inl,
      hrbf2dGaussianSymGramMatrix_inr_inl_inr_inl, hrbf2dGaussianSymGramMatrix_inr_inl_inr_inr,
      hrbf2dGaussianSymGramMatrix_inr_inr_inl, hrbf2dGaussianSymGramMatrix_inr_inr_inr_inl,
      hrbf2dGaussianSymGramMatrix_inr_inr_inr_inr]
    simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  refine ⟨hH_int, Complex.ofReal_injective ?_⟩
  calc ((Real.pi * (4 * ε ^ 2) * (star (Sum.elim w (Sum.elim α βv)) ⬝ᵥ
        hrbf2dGaussianSymGramMatrix ε x *ᵥ Sum.elim w (Sum.elim α βv)) : ℝ) : ℂ)
      = ∑ p : ι, ∑ i : ι, ∫ z : ℝ × ℝ, pairFn p i z := by
        rw [hquad]
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simpa [pairFn, b] using (integral_hrbfPair hε (w p) (α p) (βv p)
          (w i) (α i) (βv i) (x p) (x i)).symm
    _ = ∫ z : ℝ × ℝ, ∑ p : ι, ∑ i : ι, pairFn p i z := by
        symm
        rw [MeasureTheory.integral_finsetSum _ fun p _ ↦ MeasureTheory.integrable_finsetSum
          _ fun i _ ↦ hpair_int p i]
        exact Finset.sum_congr rfl fun p _ ↦
          MeasureTheory.integral_finsetSum _ fun i _ ↦ hpair_int p i
    _ = ∫ z : ℝ × ℝ, (hrbfFourierIntegrand ε x w α βv z : ℂ) :=
        MeasureTheory.integral_congr_ae (.of_forall hpoint)
    _ = ((∫ z : ℝ × ℝ, hrbfFourierIntegrand ε x w α βv z : ℝ) : ℂ) := integral_ofReal

private lemma exists_hrbfFourierIntegrand_ne_zero {ι : Type*} [Fintype ι] (ε : ℝ)
    {x : ι → EuclideanSpace ℝ (Fin 2)} (hx : Function.Injective x) {w α βv : ι → ℝ}
    (hne : Sum.elim w (Sum.elim α βv) ≠ 0) :
    ∃ z₀ : ℝ × ℝ, hrbfFourierIntegrand ε x w α βv z₀ ≠ 0 := by
  let L : ι → ℝ × ℝ → ℂ := fun p z ↦ (α p : ℂ) * z.1 + (βv p : ℂ) * z.2
  let θ : ι → ℝ × ℝ → ℂ := fun p z ↦ (ptX (x p) : ℂ) * z.1 + (ptY (x p) : ℂ) * z.2
  let cTerm : ι → ℝ × ℝ → ℂ := fun p z ↦ ((w p : ℂ) + Complex.I * L p z) *
    Complex.exp (Complex.I * θ p z)
  by_contra hall
  push Not at hall
  have hS0 (z : ℝ × ℝ) : ∑ p : ι, cTerm p z = 0 := by
    have hz := hall z
    rw [hrbfFourierIntegrand] at hz
    exact norm_eq_zero.mp
      (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (Real.exp_pos _).ne'))
  obtain ⟨u, hu⟩ := exists_separating_vector_2d hx
  let zfun : ι → ℂ := fun p ↦ Complex.I * ((⟪x p, u⟫_ℝ : ℝ) : ℂ)
  have hz_inj : Function.Injective zfun := fun p q hpq ↦
    hu (Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hpq))
  have hshift (d₁ d₂ s : ℝ) : ∑ p : ι, (((w p : ℂ) + Complex.I * L p (d₁, d₂)) *
        Complex.exp (Complex.I * θ p (d₁, d₂)) + (Complex.I * L p (ptX u, ptY u) *
          Complex.exp (Complex.I * θ p (d₁, d₂))) * (s : ℂ)) *
        Complex.exp (zfun p * (s : ℂ)) = 0 := by
    convert hS0 (s * ptX u + d₁, s * ptY u + d₂) using 2 with p
    have hinner : ⟪x p, u⟫_ℝ = ptX (x p) * ptX u + ptY (x p) * ptY u := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, ptX_def, ptY_def]
      ring
    have hexp : Complex.exp (Complex.I * θ p (s * ptX u + d₁, s * ptY u + d₂)) =
        Complex.exp (Complex.I * θ p (d₁, d₂)) * Complex.exp (zfun p * (s : ℂ)) := by
      simp only [zfun, θ, hinner, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [cTerm, hexp, L]
    push_cast
    ring
  have h0 := eq_zero_of_sum_cexp_eq_zero_linear hz_inj (hshift 0 0)
  have hX := eq_zero_of_sum_cexp_eq_zero_linear hz_inj (hshift 1 0)
  have hY := eq_zero_of_sum_cexp_eq_zero_linear hz_inj (hshift 0 1)
  have hw0 (p) : w p = 0 := Complex.ofReal_injective (by simpa [L] using (h0 p).1)
  apply hne
  ext k
  rcases k with p | (p | p)
  · exact hw0 p
  · have hXp := (mul_eq_zero.mp (hX p).1).resolve_right (Complex.exp_ne_zero _)
    simp only [L, hw0 p, Complex.ofReal_zero, Complex.ofReal_one, mul_one, mul_zero, add_zero,
      zero_add] at hXp
    exact Complex.ofReal_injective ((mul_eq_zero.mp hXp).resolve_left Complex.I_ne_zero)
  · have hYp := (mul_eq_zero.mp (hY p).1).resolve_right (Complex.exp_ne_zero _)
    simp only [L, hw0 p, Complex.ofReal_zero, Complex.ofReal_one, mul_one, mul_zero,
      zero_add] at hYp
    exact Complex.ofReal_injective ((mul_eq_zero.mp hYp).resolve_left Complex.I_ne_zero)

/-- **Positive definiteness of Wu's symmetric 2D Gaussian HRBF Gram matrix**. -/
theorem posDef_hrbf2dGaussianSymGramMatrix {ι : Type*} [Finite ι]
    {ε : ℝ} (hε : ε ≠ 0) {x : ι → EuclideanSpace ℝ (Fin 2)} (hx : Function.Injective x) :
    (hrbf2dGaussianSymGramMatrix ε x).PosDef := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ((Matrix.conjTranspose_eq_transpose_of_trivial
    _).trans (isSymm_hrbf2dGaussianSymGramMatrix ε x)) fun v hv ↦ ?_
  let w : ι → ℝ := fun i ↦ v (Sum.inl i)
  let α : ι → ℝ := fun i ↦ v (Sum.inr (Sum.inl i))
  let βv : ι → ℝ := fun i ↦ v (Sum.inr (Sum.inr i))
  have hv_elim : v = Sum.elim w (Sum.elim α βv) := by
    ext k
    rcases k with i | (i | i) <;> rfl
  have hne : Sum.elim w (Sum.elim α βv) ≠ 0 := hv_elim ▸ hv
  obtain ⟨hH_int, hident⟩ := hrbfSymGram_quadratic_integral hε x w α βv
  obtain ⟨z₀, hz₀⟩ := exists_hrbfFourierIntegrand_ne_zero ε hx hne
  have hcont : Continuous (hrbfFourierIntegrand ε x w α βv) := by
    unfold hrbfFourierIntegrand
    fun_prop
  have hC : 0 < Real.pi * (4 * ε ^ 2) := by positivity
  rw [hv_elim]
  exact pos_of_mul_pos_right (hident ▸ MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero
    hcont hH_int (fun z ↦ by dsimp [hrbfFourierIntegrand]; positivity) hz₀) hC.le

/-- **Invertibility of Wu's symmetric 2D Gaussian HRBF Gram matrix**. -/
theorem isUnit_hrbf2dGaussianSymGramMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ℝ} (hε : ε ≠ 0) {x : ι → EuclideanSpace ℝ (Fin 2)} (hx : Function.Injective x) :
    IsUnit (hrbf2dGaussianSymGramMatrix ε x) :=
  (posDef_hrbf2dGaussianSymGramMatrix hε hx).isUnit

/-! ### 2. Hermite Unisolvency and Saddle-Point Invertibility -/

/-- A 2D node family `x : ι → EuclideanSpace ℝ (Fin 2)` is *Hermite-unisolvent* for degree-`l`
polynomials if the only $p \in \Pi_l(\mathbb{R}^2)$ whose values and first coordinate derivatives
vanish at every node `x i` is the zero polynomial. -/
def IsHermiteUnisolvent2d (l : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ p ∈ RadialBasis.euclideanPolySubspace 2 l, (∀ i, p (x i) = 0 ∧
    fderiv ℝ p (x i) (EuclideanSpace.single 0 1) = 0 ∧
    fderiv ℝ p (x i) (EuclideanSpace.single 1 1) = 0) → p = 0

/-- Definitional formula for `IsHermiteUnisolvent2d`. -/
theorem isHermiteUnisolvent2d_def (l : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2)) :
    IsHermiteUnisolvent2d l x =
      (∀ p ∈ RadialBasis.euclideanPolySubspace 2 l, (∀ i, p (x i) = 0 ∧
        fderiv ℝ p (x i) (EuclideanSpace.single 0 1) = 0 ∧
        fderiv ℝ p (x i) (EuclideanSpace.single 1 1) = 0) → p = 0) := rfl

/-- Characterization of `IsHermiteUnisolvent2d`. -/
@[simp, grind =]
theorem isHermiteUnisolvent2d_iff (l : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2)) :
    IsHermiteUnisolvent2d l x ↔
      ∀ p ∈ RadialBasis.euclideanPolySubspace 2 l, (∀ i, p (x i) = 0 ∧
        fderiv ℝ p (x i) (EuclideanSpace.single 0 1) = 0 ∧
        fderiv ℝ p (x i) (EuclideanSpace.single 1 1) = 0) → p = 0 := Iff.rfl

private lemma polySum_eval_and_deriv {l : ℕ} (lam : MvPolynomial.PrincipalLattice 2 l → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
      ∑ a : MvPolynomial.PrincipalLattice 2 l, lam a * RadialBasis.euclideanMonomial 2 a.1 y
    p ∈ RadialBasis.euclideanPolySubspace 2 l ∧ fderiv ℝ p z (EuclideanSpace.single 0 1) =
        ∑ a : MvPolynomial.PrincipalLattice 2 l, lam a * poly2dDx a.1 z ∧
      fderiv ℝ p z (EuclideanSpace.single 1 1) =
        ∑ a : MvPolynomial.PrincipalLattice 2 l, lam a * poly2dDy a.1 z := by
  intro p
  have hp_mem : p ∈ RadialBasis.euclideanPolySubspace 2 l := by
    rw [show p = ∑ a : MvPolynomial.PrincipalLattice 2 l, lam a •
        RadialBasis.euclideanMonomial 2 a.1 from by ext y; simp [p, Finset.sum_apply]]
    exact (RadialBasis.euclideanPolySubspace 2 l).sum_mem fun a _ ↦
      (RadialBasis.euclideanPolySubspace 2 l).smul_mem _
        (RadialBasis.euclideanMonomial_mem_euclideanPolySubspace a.2)
  have hdiff : ∀ a : MvPolynomial.PrincipalLattice 2 l,
      DifferentiableAt ℝ (fun y ↦ lam a * RadialBasis.euclideanMonomial 2 a.1 y) z := fun a ↦
    (hasFDerivAt_euclideanMonomial_two a.1 z).differentiableAt.const_mul (lam a)
  refine ⟨hp_mem, ?_, ?_⟩ <;>
  · change fderiv ℝ (fun y ↦ ∑ a, _) z _ = _
    rw [fderiv_fun_sum fun a _ ↦ hdiff a, sum_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [fderiv_const_mul (hasFDerivAt_euclideanMonomial_two a.1 z).differentiableAt,
        smul_apply, smul_eq_mul]
      first | rw [fderiv_euclideanMonomial_two_coordX] | rw [fderiv_euclideanMonomial_two_coordY]

private lemma poly_eq_sum_repr {l : ℕ} {p : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hp : p ∈ RadialBasis.euclideanPolySubspace 2 l) : p = fun z ↦
      ∑ a : MvPolynomial.PrincipalLattice 2 l, (RadialBasis.euclideanPolyBasis 2 l).repr ⟨p, hp⟩ a *
        RadialBasis.euclideanMonomial 2 a.1 z := by
  have h := congrArg (Submodule.subtype (RadialBasis.euclideanPolySubspace 2 l))
    ((RadialBasis.euclideanPolyBasis 2 l).sum_repr ⟨p, hp⟩)
  simp only [Submodule.subtype_apply, map_sum, map_smul, RadialBasis.coe_euclideanPolyBasis] at h
  ext z
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (congrFun h z).symm

private lemma principalLattice_2_1_cases (m : MvPolynomial.PrincipalLattice 2 1) :
    m.1 = ![0, 0] ∨ m.1 = ![1, 0] ∨ m.1 = ![0, 1] := by
  have hsum : m.1 0 + m.1 1 ≤ 1 := by simpa [Fin.sum_univ_two] using m.2
  rcases (by omega : m.1 0 = 0 ∨ m.1 0 = 1) with h0 | h0 <;>
    rcases (by omega : m.1 1 = 0 ∨ m.1 1 = 1) with h1 | h1
  · left
    ext j
    fin_cases j <;> simp [h0, h1]
  · right
    right
    ext j
    fin_cases j <;> simp [h0, h1]
  · right
    left
    ext j
    fin_cases j <;> simp [h0, h1]
  · omega

private lemma sum_principalLattice_2_1 (F : MvPolynomial.PrincipalLattice 2 1 → ℝ) :
    ∑ m : MvPolynomial.PrincipalLattice 2 1, F m =
      F ⟨![0, 0], by simp [Fin.sum_univ_two]⟩ + F ⟨![1, 0], by simp [Fin.sum_univ_two]⟩ +
        F ⟨![0, 1], by simp [Fin.sum_univ_two]⟩ := by
  let m00 : MvPolynomial.PrincipalLattice 2 1 := ⟨![0, 0], by simp [Fin.sum_univ_two]⟩
  let m10 : MvPolynomial.PrincipalLattice 2 1 := ⟨![1, 0], by simp [Fin.sum_univ_two]⟩
  let m01 : MvPolynomial.PrincipalLattice 2 1 := ⟨![0, 1], by simp [Fin.sum_univ_two]⟩
  rw [show (Finset.univ : Finset (MvPolynomial.PrincipalLattice 2 1)) = {m00, m10, m01} by
      ext m
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
        Subtype.ext_iff]
      exact principalLattice_2_1_cases m,
    Finset.sum_insert (by simp [m00, m10, m01, Subtype.ext_iff, funext_iff, Fin.forall_fin_two]),
    Finset.sum_insert (by simp [m10, m01, Subtype.ext_iff, funext_iff, Fin.forall_fin_two]),
    Finset.sum_singleton, add_assoc]

/-- Any nonempty 2D node family is Hermite-unisolvent for constant polynomials ($l = 0$). -/
theorem isHermiteUnisolvent2d_zero_of_nonempty {ι : Type*} [Nonempty ι]
    (x : ι → EuclideanSpace ℝ (Fin 2)) : IsHermiteUnisolvent2d 0 x := by
  intro p hp hvan
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hzero (α : MvPolynomial.PrincipalLattice 2 0) : α.1 = 0 := by
    ext j
    have := α.apply_le j
    simp only [Pi.zero_apply]
    omega
  have hrep := poly_eq_sum_repr hp
  have h0 : p (x i₀) = 0 := (hvan i₀).1
  rw [hrep] at h0
  have hconst (z) : ∑ α : MvPolynomial.PrincipalLattice 2 0, (RadialBasis.euclideanPolyBasis
      2 0).repr ⟨p, hp⟩ α * RadialBasis.euclideanMonomial 2 α.1 z = ∑ α :
      MvPolynomial.PrincipalLattice 2 0, (RadialBasis.euclideanPolyBasis 2 0).repr ⟨p, hp⟩ α :=
    Finset.sum_congr rfl fun α _ ↦ by simp [RadialBasis.euclideanMonomial_def, hzero α]
  ext z
  rw [hrep]
  dsimp only
  rw [hconst z, ← hconst (x i₀)]
  exact h0

/-- Any 2D node family containing the origin $0$ is Hermite-unisolvent for degree $l = 1$. -/
theorem isHermiteUnisolvent2d_one_of_zero_mem {ι : Type*}
    {x : ι → EuclideanSpace ℝ (Fin 2)} (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Set.range x) :
    IsHermiteUnisolvent2d 1 x := by
  obtain ⟨i₀, hi₀⟩ := h0
  intro p hp hvan
  let c := (RadialBasis.euclideanPolyBasis 2 1).repr ⟨p, hp⟩
  have hrep := poly_eq_sum_repr hp
  have hd := polySum_eval_and_deriv c 0
  have hc00 : c ⟨![0, 0], by simp [Fin.sum_univ_two]⟩ = 0 := by
    have hv := hi₀ ▸ (hvan i₀).1
    rw [hrep] at hv
    simpa [c, sum_principalLattice_2_1, RadialBasis.euclideanMonomial_def, Fin.prod_univ_two]
      using hv
  have hc10 : c ⟨![1, 0], by simp [Fin.sum_univ_two]⟩ = 0 := by
    have h := hi₀ ▸ (hvan i₀).2.1
    rw [hrep] at h
    change _ at h
    rw [hd.2.1, sum_principalLattice_2_1] at h
    simpa [poly2dDx_def] using h
  have hc01 : c ⟨![0, 1], by simp [Fin.sum_univ_two]⟩ = 0 := by
    have h := hi₀ ▸ (hvan i₀).2.2
    rw [hrep] at h
    change _ at h
    rw [hd.2.2, sum_principalLattice_2_1] at h
    simpa [poly2dDy_def] using h
  rw [hrep]
  ext z
  change ∑ α, c α * _ = 0
  rw [sum_principalLattice_2_1, hc00, hc10, hc01]
  simp

/-- Wu's symmetric 2D Gaussian HRBF saddle-point block matrix. -/
noncomputable def hrbf2dGaussianSymSaddleMatrix (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) :
    Matrix ((ι ⊕ ι ⊕ ι) ⊕ MvPolynomial.PrincipalLattice 2 l)
      ((ι ⊕ ι ⊕ ι) ⊕ MvPolynomial.PrincipalLattice 2 l) ℝ :=
  Matrix.fromBlocks (hrbf2dGaussianSymGramMatrix ε x) (hrbf2dPolyCol l x) (hrbf2dPolyCol l x)ᵀ 0

/-- Definitional formula for `hrbf2dGaussianSymSaddleMatrix`. -/
theorem hrbf2dGaussianSymSaddleMatrix_def (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) :
    hrbf2dGaussianSymSaddleMatrix l ε x =
      Matrix.fromBlocks (hrbf2dGaussianSymGramMatrix ε x)
        (hrbf2dPolyCol l x) (hrbf2dPolyCol l x)ᵀ 0 := rfl

/-- Top-left block entry of `hrbf2dGaussianSymSaddleMatrix`. -/
@[simp, grind =]
theorem hrbf2dGaussianSymSaddleMatrix_inl_inl (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (a b : ι ⊕ ι ⊕ ι) :
    hrbf2dGaussianSymSaddleMatrix l ε x (Sum.inl a) (Sum.inl b) =
      hrbf2dGaussianSymGramMatrix ε x a b := by
  simp [hrbf2dGaussianSymSaddleMatrix_def]

/-- Top-right block entry of `hrbf2dGaussianSymSaddleMatrix`. -/
@[simp, grind =]
theorem hrbf2dGaussianSymSaddleMatrix_inl_inr (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (a : ι ⊕ ι ⊕ ι)
    (α : MvPolynomial.PrincipalLattice 2 l) :
    hrbf2dGaussianSymSaddleMatrix l ε x (Sum.inl a) (Sum.inr α) = hrbf2dPolyCol l x a α := by
  simp [hrbf2dGaussianSymSaddleMatrix_def]

/-- Bottom-left block entry of `hrbf2dGaussianSymSaddleMatrix`. -/
@[simp, grind =]
theorem hrbf2dGaussianSymSaddleMatrix_inr_inl (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (α : MvPolynomial.PrincipalLattice 2 l)
    (b : ι ⊕ ι ⊕ ι) :
    hrbf2dGaussianSymSaddleMatrix l ε x (Sum.inr α) (Sum.inl b) = hrbf2dPolyCol l x b α := by
  simp [hrbf2dGaussianSymSaddleMatrix_def]

/-- Bottom-right zero block entry of `hrbf2dGaussianSymSaddleMatrix`. -/
@[simp, grind =]
theorem hrbf2dGaussianSymSaddleMatrix_inr_inr (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (α β : MvPolynomial.PrincipalLattice 2 l) :
    hrbf2dGaussianSymSaddleMatrix l ε x (Sum.inr α) (Sum.inr β) = 0 := by
  simp [hrbf2dGaussianSymSaddleMatrix_def]

/-- Symmetry of `hrbf2dGaussianSymSaddleMatrix`. -/
theorem isSymm_hrbf2dGaussianSymSaddleMatrix (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) : (hrbf2dGaussianSymSaddleMatrix l ε x).IsSymm :=
  Matrix.IsSymm.fromBlocks (isSymm_hrbf2dGaussianSymGramMatrix ε x) rfl Matrix.isSymm_zero

/-- **Nonsingularity of Wu's symmetric 2D Gaussian HRBF saddle-point matrix**. -/
theorem isUnit_hrbf2dGaussianSymSaddleMatrix {l : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ℝ} (hε : ε ≠ 0) {x : ι → EuclideanSpace ℝ (Fin 2)} (hx : Function.Injective x)
    (huni : IsHermiteUnisolvent2d l x) : IsUnit (hrbf2dGaussianSymSaddleMatrix l ε x) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine (LinearMap.ker_eq_bot (f := Matrix.mulVecLin (hrbf2dGaussianSymSaddleMatrix l ε x))).mp ?_
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hv0 : hrbf2dGaussianSymSaddleMatrix l ε x *ᵥ v = 0 := LinearMap.mem_ker.mp hv
  let u : ι ⊕ ι ⊕ ι → ℝ := fun k ↦ v (Sum.inl k)
  let lam := fun a ↦ v (Sum.inr a)
  have hv_elim : v = Sum.elim u lam := by
    ext k
    cases k <;> rfl
  rw [hv_elim, hrbf2dGaussianSymSaddleMatrix_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
    add_zero, show (Sum.elim u lam) ∘ Sum.inl = u from rfl,
    show (Sum.elim u lam) ∘ Sum.inr = lam from rfl] at hv0
  have htop : hrbf2dGaussianSymGramMatrix ε x *ᵥ u + hrbf2dPolyCol l x *ᵥ lam = 0 :=
    funext fun k ↦ congrFun hv0 (Sum.inl k)
  have hbot : (hrbf2dPolyCol l x)ᵀ *ᵥ u = 0 := funext fun a ↦ congrFun hv0 (Sum.inr a)
  have hu0 : u = 0 := by_contra fun hne ↦ by
    have h1 := congrArg (u ⬝ᵥ ·) htop
    rw [dotProduct_add, dotProduct_zero] at h1
    have h2 : u ⬝ᵥ (hrbf2dPolyCol l x *ᵥ lam) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hbot, zero_dotProduct]
    have hpos := (posDef_hrbf2dGaussianSymGramMatrix hε hx).dotProduct_mulVec_pos hne
    rw [star_trivial] at hpos
    linarith
  have hBlam : hrbf2dPolyCol l x *ᵥ lam = 0 := by simpa [hu0, Matrix.mulVec_zero] using htop
  rw [hrbf2dPolyCol_mulVec] at hBlam
  let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
    ∑ a : MvPolynomial.PrincipalLattice 2 l, lam a * RadialBasis.euclideanMonomial 2 a.1 z
  have hp0 := huni p (polySum_eval_and_deriv lam 0).1 fun i ↦ by
    have hd := polySum_eval_and_deriv lam (x i)
    exact ⟨by simpa [p, Matrix.mulVec, dotProduct, mul_comm] using congrFun hBlam (Sum.inl i),
      by rw [hd.2.1]; simpa [Matrix.mulVec, dotProduct, mul_comm] using
        congrFun hBlam (Sum.inr (Sum.inl i)),
      by rw [hd.2.2]; simpa [Matrix.mulVec, dotProduct, mul_comm] using
        congrFun hBlam (Sum.inr (Sum.inr i))⟩
  have hlam0 : lam = 0 := funext (Fintype.linearIndependent_iff.mp
    (RadialBasis.linearIndependent_euclideanMonomial 2 l) lam
    (by ext z; simpa [p, Finset.sum_apply] using congrFun hp0 z))
  rw [hv_elim, hu0, hlam0]
  ext k
  cases k <;> rfl

/-- Singularity of `hrbf2dGaussianSymSaddleMatrix` whenever `x` fails 2D Hermite unisolvency. -/
theorem not_isUnit_hrbf2dGaussianSymSaddleMatrix_of_not_isHermiteUnisolvent2d {l : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ℝ)
    {x : ι → EuclideanSpace ℝ (Fin 2)} (hnot : ¬ IsHermiteUnisolvent2d l x) :
    ¬ IsUnit (hrbf2dGaussianSymSaddleMatrix l ε x) := by
  rw [isHermiteUnisolvent2d_def] at hnot
  push Not at hnot
  obtain ⟨p, hp, hvan, hpne⟩ := hnot
  let lam := (RadialBasis.euclideanPolyBasis 2 l).repr ⟨p, hp⟩
  have hrep := poly_eq_sum_repr hp
  have hmul : hrbf2dGaussianSymSaddleMatrix l ε x *ᵥ Sum.elim (0 : ι ⊕ ι ⊕ ι → ℝ) lam = 0 := by
    rw [hrbf2dGaussianSymSaddleMatrix_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero,
      show (Sum.elim (0 : ι ⊕ ι ⊕ ι → ℝ) lam) ∘ Sum.inl = 0 from rfl,
      show (Sum.elim (0 : ι ⊕ ι ⊕ ι → ℝ) lam) ∘ Sum.inr = lam from rfl,
      Matrix.mulVec_zero, zero_add, Matrix.mulVec_zero, hrbf2dPolyCol_mulVec,
      show RadialBasis.polyEvalMatrix 2 l x *ᵥ lam = 0 from by
        ext i
        simpa [lam, Matrix.mulVec, dotProduct, mul_comm] using (congrFun hrep (x i)).symm.trans
          (hvan i).1,
      show polyDxMatrix l x *ᵥ lam = 0 from by
        ext i
        have hd := (polySum_eval_and_deriv lam (x i)).2.1
        rw [← show p = _ from hrep] at hd
        simp only [Matrix.mulVec, dotProduct, polyDxMatrix_apply, Pi.zero_apply]
        exact (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans (hd.symm.trans (hvan i).2.1),
      show polyDyMatrix l x *ᵥ lam = 0 from by
        ext i
        have hd := (polySum_eval_and_deriv lam (x i)).2.2
        rw [← show p = _ from hrep] at hd
        simp only [Matrix.mulVec, dotProduct, polyDyMatrix_apply, Pi.zero_apply]
        exact (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans (hd.symm.trans (hvan i).2.2)]
    ext k
    rcases k with (i | (i | i)) | a <;> simp
  have hne : Sum.elim (0 : ι ⊕ ι ⊕ ι → ℝ) lam ≠ 0 := fun h0 ↦ by
    have hlam0 : ∀ a, lam a = 0 := fun a ↦ congrFun h0 (Sum.inr a)
    exact hpne (by rw [hrep]; ext z; change ∑ a, lam a * _ = 0; simp [hlam0])
  exact fun hu ↦ hne (Matrix.mulVec_injective_iff_isUnit.mpr hu (by rw [hmul, Matrix.mulVec_zero]))

/-- **Exact invertibility characterization of `hrbf2dGaussianSymSaddleMatrix`**. -/
theorem isUnit_hrbf2dGaussianSymSaddleMatrix_iff {l : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ℝ} (hε : ε ≠ 0) {x : ι → EuclideanSpace ℝ (Fin 2)} (hx : Function.Injective x) :
    IsUnit (hrbf2dGaussianSymSaddleMatrix l ε x) ↔ IsHermiteUnisolvent2d l x :=
  ⟨fun hu ↦ by_contra fun hn ↦ not_isUnit_hrbf2dGaussianSymSaddleMatrix_of_not_isHermiteUnisolvent2d
      ε hn hu, fun huni ↦ isUnit_hrbf2dGaussianSymSaddleMatrix hε hx huni⟩

/-! ### 3. Sign Repair and Section 2.2 Counterexamples -/

/-- Diagonal column sign matrix negating the $\alpha$ and $\beta$ columns. -/
def hrbf2dSignFlipDiag (l : ℕ) {ι : Type*} [DecidableEq ι] :
    Matrix ((ι ⊕ ι ⊕ ι) ⊕ MvPolynomial.PrincipalLattice 2 l)
      ((ι ⊕ ι ⊕ ι) ⊕ MvPolynomial.PrincipalLattice 2 l) ℝ :=
  Matrix.diagonal
    (Sum.elim (Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ -1) (fun _ ↦ -1))) (fun _ ↦ 1))

/-- Definitional formula for `hrbf2dSignFlipDiag`. -/
theorem hrbf2dSignFlipDiag_def (l : ℕ) {ι : Type*} [DecidableEq ι] :
    hrbf2dSignFlipDiag l (ι := ι) = Matrix.diagonal
      (Sum.elim (Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ -1) (fun _ ↦ -1))) (fun _ ↦ 1)) :=
  rfl

/-- Entry formula for `hrbf2dSignFlipDiag`. -/
@[simp, grind =]
theorem hrbf2dSignFlipDiag_apply (l : ℕ) {ι : Type*} [DecidableEq ι]
    (r c : (ι ⊕ ι ⊕ ι) ⊕ MvPolynomial.PrincipalLattice 2 l) :
    hrbf2dSignFlipDiag l (ι := ι) r c = if r = c then
      Sum.elim (Sum.elim (fun _ ↦ (1 : ℝ)) (Sum.elim (fun _ ↦ -1) (fun _ ↦ -1)))
        (fun _ ↦ 1) r
    else 0 := rfl

/-- `hrbf2dSignFlipDiag` squares to the identity matrix. -/
theorem hrbf2dSignFlipDiag_mul_self (l : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] :
    hrbf2dSignFlipDiag l (ι := ι) * hrbf2dSignFlipDiag l (ι := ι) = 1 := by
  rw [hrbf2dSignFlipDiag_def, Matrix.diagonal_mul_diagonal]
  ext r c
  rcases r with (i | (i | i)) | a <;> rcases c with (j | (j | j)) | b <;>
    simp [Matrix.diagonal_apply, Matrix.one_apply]

/-- `hrbf2dSignFlipDiag` is an involution (and hence invertible). -/
theorem isUnit_hrbf2dSignFlipDiag (l : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsUnit (hrbf2dSignFlipDiag l (ι := ι)) :=
  ⟨⟨hrbf2dSignFlipDiag l, hrbf2dSignFlipDiag l,
    hrbf2dSignFlipDiag_mul_self l, hrbf2dSignFlipDiag_mul_self l⟩, rfl⟩

/-- Sign-consistent 2D Gaussian HRBF matrix with constraint row $[P^\top, -P_x^\top, -P_y^\top, 0]$.
-/
noncomputable def hrbf2dGaussianSignRepairedMatrix (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) :
    Matrix ((ι ⊕ ι ⊕ ι) ⊕ MvPolynomial.PrincipalLattice 2 l)
      ((ι ⊕ ι ⊕ ι) ⊕ MvPolynomial.PrincipalLattice 2 l) ℝ :=
  Matrix.fromBlocks (hrbf2dGaussianGramMatrix ε x) (hrbf2dPolyCol l x)
    (Matrix.fromRows (RadialBasis.polyEvalMatrix 2 l x)
      (Matrix.fromRows (-polyDxMatrix l x) (-polyDyMatrix l x)))ᵀ 0

/-- Definitional formula for `hrbf2dGaussianSignRepairedMatrix`. -/
theorem hrbf2dGaussianSignRepairedMatrix_def (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) :
    hrbf2dGaussianSignRepairedMatrix l ε x =
      Matrix.fromBlocks (hrbf2dGaussianGramMatrix ε x) (hrbf2dPolyCol l x)
        (Matrix.fromRows (RadialBasis.polyEvalMatrix 2 l x)
          (Matrix.fromRows (-polyDxMatrix l x) (-polyDyMatrix l x)))ᵀ 0 := rfl

/-- Top-left block entry of `hrbf2dGaussianSignRepairedMatrix`. -/
@[simp, grind =]
theorem hrbf2dGaussianSignRepairedMatrix_inl_inl (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (a b : ι ⊕ ι ⊕ ι) :
    hrbf2dGaussianSignRepairedMatrix l ε x (Sum.inl a) (Sum.inl b) =
      hrbf2dGaussianGramMatrix ε x a b := by
  simp [hrbf2dGaussianSignRepairedMatrix_def]

/-- Top-right block entry of `hrbf2dGaussianSignRepairedMatrix`. -/
@[simp, grind =]
theorem hrbf2dGaussianSignRepairedMatrix_inl_inr (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (a : ι ⊕ ι ⊕ ι)
    (α : MvPolynomial.PrincipalLattice 2 l) :
    hrbf2dGaussianSignRepairedMatrix l ε x (Sum.inl a) (Sum.inr α) =
      hrbf2dPolyCol l x a α := by
  simp [hrbf2dGaussianSignRepairedMatrix_def]

/-- Bottom-left block entry of `hrbf2dGaussianSignRepairedMatrix`. -/
@[simp, grind =]
theorem hrbf2dGaussianSignRepairedMatrix_inr_inl (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (α : MvPolynomial.PrincipalLattice 2 l)
    (b : ι ⊕ ι ⊕ ι) :
    hrbf2dGaussianSignRepairedMatrix l ε x (Sum.inr α) (Sum.inl b) =
      Matrix.fromRows (RadialBasis.polyEvalMatrix 2 l x)
        (Matrix.fromRows (-polyDxMatrix l x) (-polyDyMatrix l x)) b α := by
  simp [hrbf2dGaussianSignRepairedMatrix_def]

/-- Bottom-right zero block entry of `hrbf2dGaussianSignRepairedMatrix`. -/
@[simp, grind =]
theorem hrbf2dGaussianSignRepairedMatrix_inr_inr (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (α β : MvPolynomial.PrincipalLattice 2 l) :
    hrbf2dGaussianSignRepairedMatrix l ε x (Sum.inr α) (Sum.inr β) = 0 := by
  simp [hrbf2dGaussianSignRepairedMatrix_def]

/-- Relation `hrbf2dGaussianSignRepairedMatrix l ε x = hrbf2dGaussianSymSaddleMatrix l ε x *
hrbf2dSignFlipDiag l`. -/
theorem hrbf2dGaussianSignRepairedMatrix_eq_mul (l : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ℝ) (x : ι → EuclideanSpace ℝ (Fin 2)) :
    hrbf2dGaussianSignRepairedMatrix l ε x =
      hrbf2dGaussianSymSaddleMatrix l ε x * hrbf2dSignFlipDiag l := by
  ext r c
  rw [hrbf2dSignFlipDiag_def, Matrix.mul_diagonal]
  rcases r with (i | (i | i)) | a <;> rcases c with (j | (j | j)) | b <;>
    simp

/-- **Invertibility of the sign-consistent 2D Gaussian HRBF matrix**. -/
theorem isUnit_hrbf2dGaussianSignRepairedMatrix {l : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ℝ} (hε : ε ≠ 0) {x : ι → EuclideanSpace ℝ (Fin 2)} (hx : Function.Injective x)
    (huni : IsHermiteUnisolvent2d l x) : IsUnit (hrbf2dGaussianSignRepairedMatrix l ε x) :=
  (hrbf2dGaussianSignRepairedMatrix_eq_mul l ε x).symm ▸
    (isUnit_hrbf2dGaussianSymSaddleMatrix hε hx huni).mul (isUnit_hrbf2dSignFlipDiag l)

/-- At $l = 0$, `hrbf2dGaussianMatrix 0 ε x` equals `hrbf2dGaussianSignRepairedMatrix 0 ε x`. -/
theorem hrbf2dGaussianMatrix_zero_eq_signRepaired {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) :
    hrbf2dGaussianMatrix 0 ε x = hrbf2dGaussianSignRepairedMatrix 0 ε x := by
  ext r c
  rcases r with a | α
  · rcases c with b | β <;> simp
  · rcases c with (q | (q | q)) | β
    · simp
    · simp only [hrbf2dGaussianMatrix_inr_inl, hrbf2dGaussianSignRepairedMatrix_inr_inl,
        Matrix.fromRows_apply_inr, Matrix.fromRows_apply_inl, polyDxMatrix_zero, neg_zero,
        Matrix.zero_apply]
      exact hrbf2dPolyCol_zero_inr_inl x q α
    · simp only [hrbf2dGaussianMatrix_inr_inl, hrbf2dGaussianSignRepairedMatrix_inr_inl,
        Matrix.fromRows_apply_inr, polyDyMatrix_zero, neg_zero, Matrix.zero_apply]
      exact hrbf2dPolyCol_zero_inr_inr x q α
    · simp

/-- **Invertibility of `hrbf2dGaussianMatrix` at degree $l = 0$**. -/
theorem isUnit_hrbf2dGaussianMatrix_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ε : ℝ} (hε : ε ≠ 0) {x : ι → EuclideanSpace ℝ (Fin 2)} (hx : Function.Injective x) :
    IsUnit (hrbf2dGaussianMatrix 0 ε x) :=
  hrbf2dGaussianMatrix_zero_eq_signRepaired ε x ▸
    isUnit_hrbf2dGaussianSignRepairedMatrix hε hx (isHermiteUnisolvent2d_zero_of_nonempty x)

/-- **Singularity counterexample for the literal-sign system at degree $l = 1$**: there exists
$a \in (1, 2)$ such that `x = ![!₂[0, 0], !₂[a, 0]]` is injective and Hermite-unisolvent for
$\Pi_1(\mathbb{R}^2)$, yet `hrbf2dGaussianMatrix 1 1 x` is singular. -/
theorem not_isUnit_hrbf2dGaussianMatrix_one :
    ∃ a ∈ Set.Ioo (1 : ℝ) 2, let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[a, 0]]
      Function.Injective x ∧ IsHermiteUnisolvent2d 1 x ∧ ¬ IsUnit (hrbf2dGaussianMatrix 1 1 x) := by
  let g : ℝ → ℝ := fun a ↦ 2 - a ^ 2 + Real.exp (-(a ^ 2)) * (2 * a ^ 4 - a ^ 2 - 2)
  have hg1 : 0 < g 1 := by
    dsimp [g]
    rw [show -(1 : ℝ) ^ 2 = -1 by norm_num]
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hg2 : g 2 < 0 := by
    dsimp [g]
    rw [show -((2 : ℝ) ^ 2) = -4 by norm_num]
    have h4 : Real.exp (-4) < (1 / 16 : ℝ) := by
      have hp := pow_lt_pow_left₀ (by linarith [Real.add_one_lt_exp one_ne_zero] :
        (2 : ℝ) < Real.exp 1) (by norm_num) (by norm_num : 4 ≠ 0)
      rw [← Real.exp_nat_mul] at hp
      norm_num at hp ⊢
      rw [Real.exp_neg]
      simpa [one_div] using inv_strictAnti₀ (by norm_num) hp
    linarith
  obtain ⟨a, ha_icc, hga⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2)
    (Continuous.continuousOn (by dsimp [g]; fun_prop)) ⟨hg2.le, hg1.le⟩
  have ha1 : 1 < a := lt_of_le_of_ne ha_icc.1 fun h ↦ by
    subst h
    linarith
  have ha2 : a < 2 := lt_of_le_of_ne ha_icc.2 fun h ↦ by
    subst h
    linarith
  have ha0 : a ≠ 0 := by linarith
  refine ⟨a, ⟨ha1, ha2⟩, ?_, isHermiteUnisolvent2d_one_of_zero_mem ⟨0, by simp⟩, ?_⟩
  · intro i j hij
    have h0 := congrFun (congrArg WithLp.ofLp hij) 0
    fin_cases i <;> fin_cases j <;> simp only [Fin.isValue] at h0 ⊢
    · exact (ha0 h0.symm).elim
    · exact (ha0 h0).elim
  · intro hunit
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[a, 0]]
    let w : Fin 2 → ℝ := ![1, -1]
    let α : Fin 2 → ℝ := ![a / 2, a / 2]
    let β : Fin 2 → ℝ := ![0, 0]
    let E : ℝ := Real.exp (-(a ^ 2))
    let lam : MvPolynomial.PrincipalLattice 2 1 → ℝ := fun m ↦ if m.1 = ![0, 0] then
      -(1 - E + a ^ 2 * E) else if m.1 = ![1, 0] then 2 * (1 - E + a ^ 2 * E) / a else 0
    let v := Sum.elim (Sum.elim w (Sum.elim α β)) lam
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have hw0 := congrFun h0 (Sum.inl (Sum.inl 0))
      simp [v, w] at hw0
    have hmul : hrbf2dGaussianMatrix 1 1 x *ᵥ v = 0 := by
      rw [show (0 : (Fin 2 ⊕ Fin 2 ⊕ Fin 2) ⊕ MvPolynomial.PrincipalLattice 2 1 → ℝ) =
          Sum.elim (Sum.elim (0 : Fin 2 → ℝ) (Sum.elim (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ)))
            (0 : MvPolynomial.PrincipalLattice 2 1 → ℝ) from by
          ext k
          rcases k with (i | (i | i)) | m <;> rfl,
        hrbf2dGaussianMatrix_mulVec_iff]
      have hlam (F : MvPolynomial.PrincipalLattice 2 1 → ℝ) :
          ∑ m : MvPolynomial.PrincipalLattice 2 1, lam m * F m = -(1 - E + a ^ 2 * E) *
            F ⟨![0, 0], by simp [Fin.sum_univ_two]⟩ +
            (2 * (1 - E + a ^ 2 * E) / a) * F ⟨![1, 0], by simp [Fin.sum_univ_two]⟩ := by
        rw [sum_principalLattice_2_1]
        simp [lam, funext_iff, Fin.forall_fin_two]
      have hnorm01 : ‖(!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[a, 0]‖ ^ 2 = a ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp
      have hnorm10 : ‖(!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[0, 0]‖ ^ 2 = a ^ 2 :=
        norm_sub_rev (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, 0] ▸ hnorm01
      refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_, fun m ↦ ?_⟩
      · rw [hrbfInterpolant_gaussian_2d_apply, Fin.sum_univ_two, hlam]
        fin_cases p <;> simp [x, w, α, β, gauss2dDx_def, gauss2dDy_def, gaussianProfile_def,
          hnorm01, hnorm10, RadialBasis.euclideanMonomial_def, Fin.prod_univ_two, E] <;>
        · field_simp [ha0]
          ring
      · rw [fderiv_hrbfInterpolant_gaussian_2d_coordX, hlam]
        fin_cases p <;> dsimp
        · rw [show ∑ i : Fin 2, (w i * gauss2dDx 1 (x 0) (x i) + α i * gauss2dDxx 1 (x 0) (x i) +
              β i * gauss2dDxy 1 (x 0) (x i)) + (-(1 - E + a ^ 2 * E) * poly2dDx ![0, 0] (x 0) +
              (2 * (1 - E + a ^ 2 * E) / a) * poly2dDx ![1, 0] (x 0)) = g a / a by
            simp [Fin.sum_univ_two, x, w, α, β, gauss2dDx_def, gauss2dDxx_def, gauss2dDxy_def,
              gaussianProfile_def, hnorm01, poly2dDx_def, g, E]
            field_simp [ha0]
            ring, hga, zero_div]
        · rw [show ∑ i : Fin 2, (w i * gauss2dDx 1 (x 1) (x i) + α i * gauss2dDxx 1 (x 1) (x i) +
              β i * gauss2dDxy 1 (x 1) (x i)) + (-(1 - E + a ^ 2 * E) * poly2dDx ![0, 0] (x 1) +
              (2 * (1 - E + a ^ 2 * E) / a) * poly2dDx ![1, 0] (x 1)) = g a / a by
            simp [Fin.sum_univ_two, x, w, α, β, gauss2dDx_def, gauss2dDxx_def, gauss2dDxy_def,
              gaussianProfile_def, hnorm10, poly2dDx_def, g, E]
            field_simp [ha0]
            ring, hga, zero_div]
      · rw [fderiv_hrbfInterpolant_gaussian_2d_coordY, Fin.sum_univ_two, hlam]
        fin_cases p <;> simp [x, w, α, β, gauss2dDy_def, gauss2dDxy_def, gauss2dDyy_def,
          poly2dDy_def]
      · rcases principalLattice_2_1_cases m with hm | hm | hm <;>
          simp [Fin.sum_univ_two, x, w, α, β, hm, RadialBasis.euclideanMonomial_def,
            Fin.prod_univ_two, poly2dDx_def, poly2dDy_def]
        ring
    exact hv_ne (Matrix.mulVec_injective_iff_isUnit.mpr hunit (by rw [hmul, Matrix.mulVec_zero]))

/-- **Failure of distinctness alone for $l = 2$**: three collinear nodes fail 2D Hermite
unisolvency for quadratic polynomials ($y^2$ vanishes with its gradient on $y = 0$), making
`hrbf2dGaussianSymSaddleMatrix 2 1 x` singular. -/
theorem not_isUnit_hrbf2dGaussianSymSaddleMatrix_collinear_two :
    let x : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ !₂[(i : ℝ), 0]
    Function.Injective x ∧ ¬ IsHermiteUnisolvent2d 2 x ∧
      ¬ IsUnit (hrbf2dGaussianSymSaddleMatrix 2 1 x) := by
  intro x
  have hnot : ¬ IsHermiteUnisolvent2d 2 x := fun huni ↦ by
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := RadialBasis.euclideanMonomial 2 ![0, 2]
    have h1 := congrFun (huni p (RadialBasis.euclideanMonomial_mem_euclideanPolySubspace
        (by simp [Fin.sum_univ_two])) fun i ↦
      ⟨by simp [p, x, RadialBasis.euclideanMonomial_def, Fin.prod_univ_two],
       by rw [fderiv_euclideanMonomial_two_coordX]; simp [poly2dDx_def],
       by rw [fderiv_euclideanMonomial_two_coordY]; simp [poly2dDy_def, x]⟩) !₂[0, 1]
    simp [p, RadialBasis.euclideanMonomial_def, Fin.prod_univ_two] at h1
  exact ⟨fun _ _ hij ↦ Fin.ext (Nat.cast_injective (congrFun (congrArg WithLp.ofLp hij) 0)),
    hnot, not_isUnit_hrbf2dGaussianSymSaddleMatrix_of_not_isHermiteUnisolvent2d 1 hnot⟩

/-! #### 3a. Non-vacuity witnesses -/

private lemma witness_nodes_inj :
    Function.Injective (![(!₂[0, 0] : EuclideanSpace ℝ (Fin 2)), !₂[1, 0]]) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Non-vacuity witness: positive definiteness of `hrbf2dGaussianSymGramMatrix` on 2 nodes. -/
theorem posDef_hrbf2dGaussianSymGramMatrix_witness :
    (hrbf2dGaussianSymGramMatrix 1 (![(!₂[0, 0] : EuclideanSpace ℝ (Fin 2)), !₂[1, 0]])).PosDef :=
  posDef_hrbf2dGaussianSymGramMatrix one_ne_zero witness_nodes_inj

/-- Non-vacuity witness: invertibility of Wu's symmetric saddle-point matrix at $l = 1$. -/
theorem isUnit_hrbf2dGaussianSymSaddleMatrix_witness :
    IsUnit (hrbf2dGaussianSymSaddleMatrix 1 1
      (![(!₂[0, 0] : EuclideanSpace ℝ (Fin 2)), !₂[1, 0]])) :=
  isUnit_hrbf2dGaussianSymSaddleMatrix one_ne_zero witness_nodes_inj
    (isHermiteUnisolvent2d_one_of_zero_mem ⟨0, by simp⟩)

/-- Non-vacuity witness: invertibility of `hrbf2dGaussianMatrix` at $l = 0$ on 2 nodes. -/
theorem isUnit_hrbf2dGaussianMatrix_witness :
    IsUnit (hrbf2dGaussianMatrix 0 1 (![(!₂[0, 0] : EuclideanSpace ℝ (Fin 2)), !₂[1, 0]])) :=
  isUnit_hrbf2dGaussianMatrix_zero one_ne_zero witness_nodes_inj

end SymmetricWuNonsingularity

end Papers.arxiv_2503_05752
