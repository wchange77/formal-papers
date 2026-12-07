module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin K Tapley, "On the preservation of
   second integrals by Runge-Kutta methods", arXiv:2105.10929, https://arxiv.org/abs/2105.10929.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10929.Defs

import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Preservation of Affine Second Integrals, Rational Integrals, and Jacobian Divisibility

This module formalizes Section 3 (up to Subsection 3.1) of Tapley (`arXiv:2105.10929v1`):
local and global preservation of affine second integrals by Runge–Kutta methods with discrete
cofactor `1 + h bᵀ D_c (I - h A D_c)⁻¹ 1`, polynomiality of the discrete cofactor for explicit
Runge–Kutta methods on polynomial ODEs, preservation of rational first integrals `Q / R` with
affine `Q, R` directly from the first-integral hypothesis (and via skew-symmetric Poisson fields),
and divisibility of the Jacobian determinant by `cTilde^(m - 1)` for `m ≥ 2` linearly independent
shared-cofactor affine second integrals — both in `MvPolynomial (Fin n) ℝ` and via a global
`ContinuousOn` quotient for `C¹` maps on open domains.

## Main declarations

- `` (lines 171–195):
  `stageOut_affineForm_eq_discreteAffineCofactor_on`,
  `stageOut_affineForm_eq_discreteAffineCofactor`, `stageOut_dotProduct_eq_discreteAffineCofactor`,
  `isDiscreteSecondIntegral_rkStep_affineForm`,
  `isDiscreteSecondIntegralOn_explicitStep_affineForm`,
  `isDiscreteSecondIntegral_explicitStep_affineForm`.
- `` (lines 199–201): `explicitStagePoly`, `explicitDiscreteCofactorPoly`,
  `eval_explicitDiscreteCofactorPoly_of_isExplicit`, `explicitStepPoly`,
  `isDiscreteDarbouxPolynomial_explicitStep_of_affine`.
- `` (lines 204–222):
  `isSecondIntegralOn_of_isFirstIntegralOn_div_affineForm`,
  `stageOut_div_affineForm_eq_of_isFirstIntegralOn`,
  `isDiscreteFirstIntegralOn_explicitStep_div_affineForm_of_isFirstIntegralOn`,
  `stageOut_div_affineForm_eq`, `isDiscreteFirstIntegralOn_explicitStep_div_affineForm`,
  `skewRationalVectorField`, `skewRationalVectorField_isSecondIntegral`,
  `polyRescaledSkewField_isSecondIntegral`.
- `` (lines 279–332): `rowDecompDetQuotient`, `det_eq_mul_rowDecompDetQuotient`,
  `det_dvd_of_row_decomp_ring`, `det_jacobianMatrix_dvd_of_coord_discreteDarboux`,
  `det_jacobianMatrix_dvd_of_linearIndependent_affine_discreteDarboux`,
  `det_jacobianMatrix_explicitStepPoly_dvd_of_affine`,
  `exists_det_jacobianMatrix_explicitStepPoly_dvd_witness`,
  `det_fderiv_dvd_of_coord_discreteSecondIntegral_contDiffOn`,
  `det_fderiv_dvd_of_linearIndependent_affine_discreteSecondIntegral_contDiffOn`,
  `det_fderiv_dvd_of_coord_discreteSecondIntegral`,
  `det_fderiv_dvd_of_two_coord_discreteSecondIntegral`,
  `det_fderiv_dvd_of_linearIndependent_affine_discreteSecondIntegral`.

## Formalization Notes

None (note: `` line 176 writes `1 ∈ ℝ^n` for the all-ones vector in
`ℝ^s`; the dimension `s` from line 193 is used throughout).
-/

@[expose] public section

namespace Papers.arxiv_2105_10929

open scoped Matrix
open MvPolynomial ButcherTableau

/-! ### Preservation of Affine Second Integrals by Runge–Kutta Methods -/

section AffinePreservation
variable {s n : ℕ}

/-- **Local-Domain Preservation of Affine Second Integrals**: if `affineForm p r`
(`x ↦ p ⬝ᵥ x + r`) is a continuous second integral of `f` on `D` with cofactor `c`, then for any
stage solution `hY : T.IsStageSolution f h x g` whose stages lie in `D` (`∀ i, g i ∈ D`) with
nonsingular stage cofactor pencil `I_s - h A D_c`, `affineForm p r (T.stageOut f h x g)` equals
`discreteAffineCofactor T h (fun i ↦ c (g i)) * affineForm p r x`. -/
theorem stageOut_affineForm_eq_discreteAffineCofactor_on (T : ButcherTableau s)
    {D : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {p : Fin n → ℝ} {r : ℝ} {c : (Fin n → ℝ) → ℝ}
    (hp : IsSecondIntegralOn D f (affineForm p r) c)
    {h : ℝ} {x : Fin n → ℝ} {g : Fin s → Fin n → ℝ} (hY : T.IsStageSolution f h x g)
    (hg : ∀ i : Fin s, g i ∈ D)
    (hu : IsUnit (discreteCofactorPencil T h (fun i ↦ c (g i))).det) :
    affineForm p r (T.stageOut f h x g) =
      discreteAffineCofactor T h (fun i ↦ c (g i)) * affineForm p r x := by
  have hpc : ∀ i : Fin s, dotProduct p (f (g i)) = c (g i) * affineForm p r (g i) := fun i ↦ by
    have hi := hp.2 (g i) (hg i)
    rwa [fderiv_affineForm_apply] at hi
  let cVals : Fin s → ℝ := fun i ↦ c (g i)
  let P : Fin s → ℝ := fun i ↦ affineForm p r (g i)
  let M : Matrix (Fin s) (Fin s) ℝ := discreteCofactorPencil T h cVals
  have hMP : M *ᵥ P = affineForm p r x • (1 : Fin s → ℝ) := by
    ext i
    have hi := congrArg (dotProduct p) (isStageSolution_iff_forall.mp hY i).symm
    simp only [dotProduct_add, dotProduct_smul, dotProduct_sum, smul_eq_mul, hpc] at hi
    change (∑ j : Fin s, M i j * P j) = affineForm p r x * 1
    simp only [M, P, affineForm_apply, discreteCofactorPencil_apply, Matrix.one_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    have hmul : (∑ j : Fin s, h * (T.matrix i j * c (g j)) * (dotProduct p (g j) + r)) =
        h * ∑ j : Fin s, T.matrix i j * (c (g j) * (dotProduct p (g j) + r)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [affineForm_apply] at hi
    rw [hmul, hi]; ring
  have hP : P = affineForm p r x • (M⁻¹ *ᵥ 1) := by
    have hmul := congrArg (M⁻¹ *ᵥ ·) hMP
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hu, Matrix.one_mulVec,
      Matrix.mulVec_smul] at hmul
  rw [affineForm_apply, stageOut_apply, dotProduct_add, dotProduct_smul, dotProduct_sum]
  simp_rw [dotProduct_smul, smul_eq_mul, hpc]
  have hsum : (∑ i : Fin s, T.weights i * (c (g i) * affineForm p r (g i))) =
      dotProduct T.weights (Matrix.diagonal cVals *ᵥ P) := by
    simp [P, cVals, dotProduct, Matrix.mulVec_diagonal]
  rw [hsum, hP, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, discreteAffineCofactor_def,
    affineForm_apply]
  ring

/-- **Preservation of Affine Second Integrals**: if `affineForm p r` (`x ↦ p ⬝ᵥ x + r`) is a
continuous second integral of `f` with cofactor `c`, then for any stage solution
`hY : T.IsStageSolution f h x g` with nonsingular stage cofactor pencil `I_s - h A D_c`,
`affineForm p r (T.stageOut f h x g)` equals
`discreteAffineCofactor T h (fun i ↦ c (g i)) * affineForm p r x`. -/
theorem stageOut_affineForm_eq_discreteAffineCofactor (T : ButcherTableau s)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {p : Fin n → ℝ} {r : ℝ} {c : (Fin n → ℝ) → ℝ}
    (hp : IsSecondIntegral f (affineForm p r) c)
    {h : ℝ} {x : Fin n → ℝ} {g : Fin s → Fin n → ℝ} (hY : T.IsStageSolution f h x g)
    (hu : IsUnit (discreteCofactorPencil T h (fun i ↦ c (g i))).det) :
    affineForm p r (T.stageOut f h x g) =
      discreteAffineCofactor T h (fun i ↦ c (g i)) * affineForm p r x :=
  stageOut_affineForm_eq_discreteAffineCofactor_on T (hp.isSecondIntegralOn Set.univ) hY
    (fun _ ↦ Set.mem_univ _) hu

/-- Homogeneous linear specialization (`r = 0`) of `stageOut_affineForm_eq_discreteAffineCofactor`.
-/
theorem stageOut_dotProduct_eq_discreteAffineCofactor (T : ButcherTableau s)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {p : Fin n → ℝ} {c : (Fin n → ℝ) → ℝ}
    (hp : IsSecondIntegral f (fun x ↦ dotProduct p x) c)
    {h : ℝ} {x : Fin n → ℝ} {g : Fin s → Fin n → ℝ} (hY : T.IsStageSolution f h x g)
    (hu : IsUnit (discreteCofactorPencil T h (fun i ↦ c (g i))).det) :
    dotProduct p (T.stageOut f h x g) =
      discreteAffineCofactor T h (fun i ↦ c (g i)) * dotProduct p x := by
  have hp0 : IsSecondIntegral f (affineForm p 0) c := by
    simpa [affineForm_def] using hp
  simpa [affineForm_apply] using stageOut_affineForm_eq_discreteAffineCofactor T hp0 hY hu

/-- Contracted implicit/explicit Runge–Kutta step `T.rkStep` preserves every affine second
integral `affineForm p r` whenever the stage cofactor pencil is nonsingular at `T.stages`. -/
theorem isDiscreteSecondIntegral_rkStep_affineForm (T : ButcherTableau s)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {p : Fin n → ℝ} {r : ℝ} {c : (Fin n → ℝ) → ℝ}
    (hp : IsSecondIntegral f (affineForm p r) c)
    {L θ h : ℝ} (hf : ∀ u v : Fin n → ℝ, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh : |h| * T.rowSumNorm * L ≤ θ)
    (hu : ∀ x : Fin n → ℝ,
      IsUnit (discreteCofactorPencil T h (fun i ↦ c (T.stages hf hL hθ hh x i))).det) :
    IsDiscreteSecondIntegral (T.rkStep hf hL hθ hh) (affineForm p r)
      (fun x ↦ discreteAffineCofactor T h (fun i ↦ c (T.stages hf hL hθ hh x i))) := by
  rw [isDiscreteSecondIntegral_iff]
  intro x
  rw [rkStep_apply]
  exact stageOut_affineForm_eq_discreteAffineCofactor T hp
    (T.isStageSolution_stages hf hL hθ hh x) (hu x)

/-- Every **explicit** Runge–Kutta method `T.explicitStep f h` preserves every local affine second
integral `affineForm p r` on `{x | ∀ i, T.explicitStages f h x i ∈ D}`. -/
theorem isDiscreteSecondIntegralOn_explicitStep_affineForm {T : ButcherTableau s}
    (hT : T.IsExplicit) {D : Set (Fin n → ℝ)} (f : (Fin n → ℝ) → (Fin n → ℝ))
    {p : Fin n → ℝ} {r : ℝ} {c : (Fin n → ℝ) → ℝ}
    (hp : IsSecondIntegralOn D f (affineForm p r) c) (h : ℝ) :
    IsDiscreteSecondIntegralOn
      {x : Fin n → ℝ | ∀ i : Fin s, T.explicitStages f h x i ∈ D}
      (T.explicitStep f h) (affineForm p r)
      (fun x ↦ discreteAffineCofactor T h (fun i ↦ c (T.explicitStages f h x i))) := by
  rw [isDiscreteSecondIntegralOn_iff]
  intro x hx
  rw [explicitStep_apply]
  have hu : IsUnit (discreteCofactorPencil T h (fun i ↦ c (T.explicitStages f h x i))).det := by
    rw [det_discreteCofactorPencil_of_isExplicit hT]
    exact isUnit_one
  exact stageOut_affineForm_eq_discreteAffineCofactor_on T hp
    (T.isStageSolution_explicitStages hT f h x) hx hu

/-- Every **explicit** Runge–Kutta method `T.explicitStep f h` preserves every affine second
integral `affineForm p r` unconditionally for all `f` and all step sizes `h : ℝ`. -/
theorem isDiscreteSecondIntegral_explicitStep_affineForm {T : ButcherTableau s}
    (hT : T.IsExplicit) (f : (Fin n → ℝ) → (Fin n → ℝ))
    {p : Fin n → ℝ} {r : ℝ} {c : (Fin n → ℝ) → ℝ}
    (hp : IsSecondIntegral f (affineForm p r) c) (h : ℝ) :
    IsDiscreteSecondIntegral (T.explicitStep f h) (affineForm p r)
      (fun x ↦ discreteAffineCofactor T h (fun i ↦ c (T.explicitStages f h x i))) := fun x ↦
  isDiscreteSecondIntegralOn_explicitStep_affineForm hT f (hp.isSecondIntegralOn Set.univ) h x
    (fun _ ↦ Set.mem_univ _)

end AffinePreservation

/-! ### Polynomiality of the Discrete Cofactor for Explicit Runge–Kutta Methods -/

section ExplicitPolynomialCofactor
variable {s n : ℕ}

/-- The `i`-th stage map of an explicit Runge–Kutta method applied to a polynomial vector field
`f : Fin n → MvPolynomial (Fin n) ℝ` as a tuple of multivariate polynomials. -/
noncomputable def explicitStagePoly (T : ButcherTableau s)
    (f : Fin n → MvPolynomial (Fin n) ℝ) (h : ℝ) (i : Fin s) :
    Fin n → MvPolynomial (Fin n) ℝ :=
  Nat.strongRecOn (motive := fun k ↦ k < s → Fin n → MvPolynomial (Fin n) ℝ) i.1
    (fun k ih hk k' ↦
      X k' + C h * ∑ j : Fin s,
        if hj : j.1 < k then
          C (T.matrix ⟨k, hk⟩ j) * aeval (ih j.1 hj (lt_trans hj hk)) (f k')
        else 0) i.2

/-- Pointwise evaluation of `explicitStagePoly` agrees with `T.explicitStages` on the induced
polynomial vector field. -/
theorem eval_explicitStagePoly (T : ButcherTableau s)
    (f : Fin n → MvPolynomial (Fin n) ℝ) (h : ℝ) (x : Fin n → ℝ) (i : Fin s) (k : Fin n) :
    eval x (explicitStagePoly T f h i k) =
      T.explicitStages (fun y j ↦ eval y (f j)) h x i k := by
  obtain ⟨m, hm⟩ := i
  induction m using Nat.strong_induction_on generalizing k with
  | ind m ih =>
    simp only [explicitStagePoly]
    rw [Nat.strongRecOn_eq]
    rw [explicitStages_apply]
    simp only [map_add, eval_X, map_mul, eval_C, map_sum, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · simp only [map_mul, eval_C]
      congr 1
      have hev_inner : (fun r : Fin n ↦ eval x (explicitStagePoly T f h j r)) =
          T.explicitStages (fun y r ↦ eval y (f r)) h x j := by
        ext r
        exact ih j.1 hj r (lt_trans hj hm)
      rw [aeval_eq_bind₁, ← aeval_eq_eval, aeval_bind₁]
      change eval (fun r : Fin n ↦ eval x (explicitStagePoly T f h j r)) (f k) = _
      rw [hev_inner]
    · simp

/-- The polynomial discrete cofactor
`1 + h bᵀ D_c adj(I_s - h A D_c) 1 ∈ MvPolynomial (Fin n) ℝ` of an explicit Runge–Kutta method
applied to a polynomial vector field `f` with polynomial cofactor `c`. -/
noncomputable def explicitDiscreteCofactorPoly (T : ButcherTableau s)
    (f : Fin n → MvPolynomial (Fin n) ℝ) (c : MvPolynomial (Fin n) ℝ) (h : ℝ) :
    MvPolynomial (Fin n) ℝ :=
  let cPoly : Fin s → MvPolynomial (Fin n) ℝ := fun i ↦ aeval (explicitStagePoly T f h i) c
  let MPoly : Matrix (Fin s) (Fin s) (MvPolynomial (Fin n) ℝ) :=
    1 - (C h : MvPolynomial (Fin n) ℝ) •
      (T.matrix.map (C : ℝ →+* MvPolynomial (Fin n) ℝ) * Matrix.diagonal cPoly)
  1 + C h * ∑ i : Fin s, ∑ j : Fin s, C (T.weights i) * cPoly i * MPoly.adjugate i j

/-- For an explicit Runge–Kutta method applied to a polynomial vector field `f` with polynomial
cofactor `c`, `explicitDiscreteCofactorPoly` evaluates pointwise to `discreteAffineCofactor`. -/
theorem eval_explicitDiscreteCofactorPoly_of_isExplicit {T : ButcherTableau s} (hT : T.IsExplicit)
    (f : Fin n → MvPolynomial (Fin n) ℝ) (c : MvPolynomial (Fin n) ℝ) (h : ℝ) (x : Fin n → ℝ) :
    eval x (explicitDiscreteCofactorPoly T f c h) =
      discreteAffineCofactor T h
        (fun i ↦ eval (T.explicitStages (fun y j ↦ eval y (f j)) h x i) c) := by
  let cPoly : Fin s → MvPolynomial (Fin n) ℝ := fun i ↦ aeval (explicitStagePoly T f h i) c
  let MPoly : Matrix (Fin s) (Fin s) (MvPolynomial (Fin n) ℝ) :=
    1 - (C h : MvPolynomial (Fin n) ℝ) •
      (T.matrix.map (C : ℝ →+* MvPolynomial (Fin n) ℝ) * Matrix.diagonal cPoly)
  let cVals : Fin s → ℝ := fun i ↦ eval (T.explicitStages (fun y j ↦ eval y (f j)) h x i) c
  have hc_eval : ∀ i : Fin s, eval x (cPoly i) = cVals i := fun i ↦ by
    dsimp only [cPoly, cVals]
    rw [aeval_eq_bind₁, ← aeval_eq_eval, aeval_bind₁]
    have hst : (fun r : Fin n ↦ eval x (explicitStagePoly T f h i r)) =
        T.explicitStages (fun y j ↦ eval y (f j)) h x i := by
      ext r; exact eval_explicitStagePoly T f h x i r
    change eval (fun r : Fin n ↦ eval x (explicitStagePoly T f h i r)) c = _
    rw [hst]
  have hM_low : MPoly.IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := hij
    simp [MPoly, Matrix.one_apply_ne hij'.ne, hT i j hij'.le]
  have hM_det : MPoly.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ hM_low]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [MPoly, Matrix.one_apply_eq, hT i i le_rfl]
  have hM_mul : MPoly * MPoly.adjugate = 1 := by
    rw [Matrix.mul_adjugate, hM_det, one_smul]
  have hM_eval : MPoly.map (eval x) = discreteCofactorPencil T h cVals := by
    ext i j
    by_cases hij : i = j <;>
      simp [MPoly, discreteCofactorPencil_apply, hij, hc_eval]
  have hadj_inv : MPoly.adjugate.map (eval x) = (discreteCofactorPencil T h cVals)⁻¹ := by
    symm
    rw [← hM_eval]
    refine Matrix.inv_eq_right_inv ?_
    rw [← Matrix.map_mul, hM_mul, Matrix.map_one (eval x) (map_zero _) (map_one _)]
  simp only [explicitDiscreteCofactorPoly, map_add, map_one, map_mul, eval_C, map_sum]
  rw [discreteAffineCofactor_def]
  congr 2
  simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, ite_mul, zero_mul,
    Pi.one_apply, mul_one, Finset.mul_sum, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]
    have hc_i : eval x (aeval (explicitStagePoly T f h i) c) = cVals i := hc_eval i
    have hij : eval x (MPoly.adjugate i j) = (discreteCofactorPencil T h cVals)⁻¹ i j := by
      rw [← hadj_inv, Matrix.map_apply]
    rw [hc_i, hij]
    ring
  · intro y _ hyi; simp [Ne.symm hyi]
  · simp

/-- Polynomial explicit Runge–Kutta step map `Fin n → MvPolynomial (Fin n) ℝ` induced by `T` and
`f`. -/
noncomputable def explicitStepPoly (T : ButcherTableau s)
    (f : Fin n → MvPolynomial (Fin n) ℝ) (h : ℝ) (k : Fin n) : MvPolynomial (Fin n) ℝ :=
  X k + C h * ∑ i : Fin s, C (T.weights i) * aeval (explicitStagePoly T f h i) (f k)

/-- Pointwise evaluation of `explicitStepPoly` agrees with `T.explicitStep`. -/
theorem eval_explicitStepPoly (T : ButcherTableau s)
    (f : Fin n → MvPolynomial (Fin n) ℝ) (h : ℝ) (x : Fin n → ℝ) (k : Fin n) :
    eval x (explicitStepPoly T f h k) =
      T.explicitStep (fun y j ↦ eval y (f j)) h x k := by
  rw [explicitStep_eq_add_smul]
  simp only [explicitStepPoly, map_add, eval_X, map_mul, eval_C, map_sum, Pi.add_apply,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [aeval_eq_bind₁, ← aeval_eq_eval, aeval_bind₁]
  have hst : (fun r : Fin n ↦ eval x (explicitStagePoly T f h i r)) =
      T.explicitStages (fun y j ↦ eval y (f j)) h x i := by
    ext r; exact eval_explicitStagePoly T f h x i r
  change eval (fun r : Fin n ↦ eval x (explicitStagePoly T f h i r)) (f k) = _
  rw [hst]

/-- Every affine Darboux polynomial `pPoly = C r + ∑ j, C (p j) * X j` of a polynomial vector field
`f` with polynomial cofactor `c` is an algebraic discrete Darboux polynomial of
`explicitStepPoly T f h` with polynomial discrete cofactor `explicitDiscreteCofactorPoly T f c h`.
-/
theorem isDiscreteDarbouxPolynomial_explicitStep_of_affine {T : ButcherTableau s}
    (hT : T.IsExplicit) (f : Fin n → MvPolynomial (Fin n) ℝ)
    (p : Fin n → ℝ) (r : ℝ) (c : MvPolynomial (Fin n) ℝ)
    (hp : IsDarbouxPolynomial f (C r + ∑ j : Fin n, C (p j) * X j) c) (h : ℝ) :
    IsDiscreteDarbouxPolynomial (explicitStepPoly T f h)
      (C r + ∑ j : Fin n, C (p j) * X j) (explicitDiscreteCofactorPoly T f c h) := by
  rw [isDiscreteDarbouxPolynomial_iff_isDiscreteSecondIntegral]
  have hp_sec : IsSecondIntegral (fun y j ↦ eval y (f j)) (affineForm p r) (fun y ↦ eval y c) := by
    have h1 := isDarbouxPolynomial_iff_isSecondIntegral.mp hp
    have heq : (fun x : Fin n → ℝ ↦ eval x (C r + ∑ j : Fin n, C (p j) * X j)) =
        affineForm p r := by
      ext x; simp [affineForm_apply, dotProduct, mul_comm, add_comm]
    rwa [heq] at h1
  have hdisc :=
    isDiscreteSecondIntegral_explicitStep_affineForm hT (fun y j ↦ eval y (f j)) hp_sec h
  rw [isDiscreteSecondIntegral_iff] at hdisc ⊢
  intro x
  have hstep : (fun k : Fin n ↦ eval x (explicitStepPoly T f h k)) =
      T.explicitStep (fun y j ↦ eval y (f j)) h x := by
    ext k; exact eval_explicitStepPoly T f h x k
  have hp_eval : ∀ y : Fin n → ℝ, eval y (C r + ∑ j : Fin n, C (p j) * X j) = affineForm p r y :=
    fun y ↦ by simp [affineForm_apply, dotProduct, mul_comm, add_comm]
  rw [hstep, hp_eval, hp_eval, eval_explicitDiscreteCofactorPoly_of_isExplicit hT]
  exact hdisc x

end ExplicitPolynomialCofactor

/-! ### Preservation of Rational First Integrals with Affine Numerator and Denominator -/

section RationalFirstIntegrals
variable {s n : ℕ}

/-- **Shared-Cofactor Extraction from a Rational First Integral**: if the rational function
`H(x) = affineForm q r₁ x / affineForm r r₂ x` is a first integral of `f` on
`{x | affineForm r r₂ x ≠ 0}`, then both `affineForm q r₁` and `affineForm r r₂` are second
integrals of `f` on `{x | affineForm r r₂ x ≠ 0}` sharing the *same* cofactor
`x ↦ (r ⬝ᵥ f x) / affineForm r r₂ x`. -/
theorem isSecondIntegralOn_of_isFirstIntegralOn_div_affineForm
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {q r : Fin n → ℝ} {r₁ r₂ : ℝ}
    (hH : IsFirstIntegralOn {x : Fin n → ℝ | affineForm r r₂ x ≠ 0} f
      (fun x ↦ affineForm q r₁ x / affineForm r r₂ x)) :
    let c : (Fin n → ℝ) → ℝ := fun x ↦ dotProduct r (f x) / affineForm r r₂ x
    IsSecondIntegralOn {x : Fin n → ℝ | affineForm r r₂ x ≠ 0} f (affineForm q r₁) c ∧
      IsSecondIntegralOn {x : Fin n → ℝ | affineForm r r₂ x ≠ 0} f (affineForm r r₂) c := by
  intro c
  refine ⟨⟨fun x _ ↦ differentiable_affineForm q r₁ x, fun x hx ↦ ?_⟩,
    ⟨fun x _ ↦ differentiable_affineForm r r₂ x, fun x hx ↦ ?_⟩⟩
  · have hRx : affineForm r r₂ x ≠ 0 := hx
    have hinv : HasFDerivAt (fun y ↦ (affineForm r r₂ y)⁻¹)
        ((ContinuousLinearMap.toSpanSingleton ℝ (-(affineForm r r₂ x ^ 2)⁻¹)).comp
          (fderiv ℝ (affineForm r r₂) x)) x :=
      (hasFDerivAt_inv hRx).comp x (differentiable_affineForm r r₂ x).hasFDerivAt
    have hquot : HasFDerivAt (fun y ↦ affineForm q r₁ y / affineForm r r₂ y)
        (affineForm q r₁ x •
            ((ContinuousLinearMap.toSpanSingleton ℝ (-(affineForm r r₂ x ^ 2)⁻¹)).comp
              (fderiv ℝ (affineForm r r₂) x)) +
          (affineForm r r₂ x)⁻¹ • fderiv ℝ (affineForm q r₁) x) x := by
      have hfn : (fun y ↦ affineForm q r₁ y / affineForm r r₂ y) =
          fun y ↦ affineForm q r₁ y * (affineForm r r₂ y)⁻¹ :=
        funext fun _ ↦ div_eq_mul_inv _ _
      rw [hfn]
      exact (differentiable_affineForm q r₁ x).hasFDerivAt.fun_mul hinv
    have hzero := hH.2 x hRx
    rw [hquot.fderiv] at hzero
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, fderiv_affineForm_apply] at hzero
    rw [fderiv_affineForm_apply]
    dsimp only [c]
    field_simp [hRx] at hzero ⊢
    linarith
  · have hRx : affineForm r r₂ x ≠ 0 := hx
    rw [fderiv_affineForm_apply]
    dsimp only [c]
    field_simp [hRx]

/-- **Preservation of Rational First Integrals (``)**: assuming only
that `affineForm q r₁ / affineForm r r₂` is a continuous first integral of `f` on
`{x | affineForm r r₂ x ≠ 0}`, every Runge–Kutta stage solution `hY` whose stages lie off
`R = 0` (with nonsingular stage cofactor pencil and nonzero discrete cofactor) preserves both
`affineForm r r₂ ≠ 0` and the ratio `affineForm q r₁ / affineForm r r₂`. -/
theorem stageOut_div_affineForm_eq_of_isFirstIntegralOn (T : ButcherTableau s)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {q r : Fin n → ℝ} {r₁ r₂ : ℝ}
    (hH : IsFirstIntegralOn {x : Fin n → ℝ | affineForm r r₂ x ≠ 0} f
      (fun x ↦ affineForm q r₁ x / affineForm r r₂ x))
    {h : ℝ} {x : Fin n → ℝ} {g : Fin s → Fin n → ℝ} (hY : T.IsStageSolution f h x g)
    (hg : ∀ i : Fin s, affineForm r r₂ (g i) ≠ 0)
    (hRx : affineForm r r₂ x ≠ 0)
    (hu : IsUnit (discreteCofactorPencil T h
      (fun i ↦ dotProduct r (f (g i)) / affineForm r r₂ (g i))).det)
    (hc_ne : discreteAffineCofactor T h
      (fun i ↦ dotProduct r (f (g i)) / affineForm r r₂ (g i)) ≠ 0) :
    affineForm r r₂ (T.stageOut f h x g) ≠ 0 ∧
      affineForm q r₁ (T.stageOut f h x g) / affineForm r r₂ (T.stageOut f h x g) =
        affineForm q r₁ x / affineForm r r₂ x := by
  obtain ⟨hQ, hR⟩ := isSecondIntegralOn_of_isFirstIntegralOn_div_affineForm hH
  have hQ' := stageOut_affineForm_eq_discreteAffineCofactor_on T hQ hY hg hu
  have hR' := stageOut_affineForm_eq_discreteAffineCofactor_on T hR hY hg hu
  refine ⟨hR'.symm ▸ mul_ne_zero hc_ne hRx, ?_⟩
  rw [hQ', hR', mul_div_mul_left _ _ hc_ne]

/-- Every **explicit** Runge–Kutta method preserves any rational first integral
`affineForm q r₁ / affineForm r r₂` of `f` on the locus where the input and all stages stay off
`R = 0` and the induced discrete cofactor is nonzero. -/
theorem isDiscreteFirstIntegralOn_explicitStep_div_affineForm_of_isFirstIntegralOn
    {T : ButcherTableau s} (hT : T.IsExplicit) (f : (Fin n → ℝ) → (Fin n → ℝ))
    {q r : Fin n → ℝ} {r₁ r₂ : ℝ}
    (hH : IsFirstIntegralOn {x : Fin n → ℝ | affineForm r r₂ x ≠ 0} f
      (fun x ↦ affineForm q r₁ x / affineForm r r₂ x)) (h : ℝ) :
    IsDiscreteFirstIntegralOn
      {x : Fin n → ℝ |
        (∀ i : Fin s, affineForm r r₂ (T.explicitStages f h x i) ≠ 0) ∧
          affineForm r r₂ x ≠ 0 ∧
          discreteAffineCofactor T h
            (fun i ↦ dotProduct r (f (T.explicitStages f h x i)) /
              affineForm r r₂ (T.explicitStages f h x i)) ≠ 0}
      (T.explicitStep f h)
      (fun x ↦ affineForm q r₁ x / affineForm r r₂ x) := by
  rw [isDiscreteFirstIntegralOn_iff]
  intro x ⟨hg, hRx, hc_ne⟩
  rw [explicitStep_apply]
  have hu : IsUnit (discreteCofactorPencil T h
      (fun i ↦ dotProduct r (f (T.explicitStages f h x i)) /
        affineForm r r₂ (T.explicitStages f h x i))).det := by
    rw [det_discreteCofactorPencil_of_isExplicit hT]
    exact isUnit_one
  exact (stageOut_div_affineForm_eq_of_isFirstIntegralOn T hH
    (T.isStageSolution_explicitStages hT f h x) hg hRx hu hc_ne).2

/-- **Preservation of Rational First Integrals (Shared-Cofactor Form)**: if two affine forms
`Q = affineForm q r₁` and `R = affineForm r r₂` are second integrals of `f` sharing the *same*
cofactor `c`, then any Runge–Kutta stage solution `hY` (with nonsingular stage cofactor pencil)
preserves both `R ≠ 0` and `Q(x) / R(x)` whenever `R(x) ≠ 0` and `discreteAffineCofactor ≠ 0`. -/
theorem stageOut_div_affineForm_eq (T : ButcherTableau s) {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {q r : Fin n → ℝ} {r₁ r₂ : ℝ} {c : (Fin n → ℝ) → ℝ}
    (hQ : IsSecondIntegral f (affineForm q r₁) c)
    (hR : IsSecondIntegral f (affineForm r r₂) c)
    {h : ℝ} {x : Fin n → ℝ} {g : Fin s → Fin n → ℝ} (hY : T.IsStageSolution f h x g)
    (hu : IsUnit (discreteCofactorPencil T h (fun i ↦ c (g i))).det)
    (hc_ne : discreteAffineCofactor T h (fun i ↦ c (g i)) ≠ 0)
    (hRx : affineForm r r₂ x ≠ 0) :
    affineForm r r₂ (T.stageOut f h x g) ≠ 0 ∧
      affineForm q r₁ (T.stageOut f h x g) / affineForm r r₂ (T.stageOut f h x g) =
        affineForm q r₁ x / affineForm r r₂ x := by
  have hQ' := stageOut_affineForm_eq_discreteAffineCofactor T hQ hY hu
  have hR' := stageOut_affineForm_eq_discreteAffineCofactor T hR hY hu
  exact ⟨hR'.symm ▸ mul_ne_zero hc_ne hRx, by rw [hQ', hR', mul_div_mul_left _ _ hc_ne]⟩

/-- Every explicit Runge–Kutta method preserves `affineForm q r₁ / affineForm r r₂` on the
nonvanishing locus `{x | discreteAffineCofactor ≠ 0 ∧ affineForm r r₂ x ≠ 0}` whenever `Q` and `R`
share a cofactor `c`. -/
theorem isDiscreteFirstIntegralOn_explicitStep_div_affineForm {T : ButcherTableau s}
    (hT : T.IsExplicit) (f : (Fin n → ℝ) → (Fin n → ℝ))
    {q r : Fin n → ℝ} {r₁ r₂ : ℝ} {c : (Fin n → ℝ) → ℝ}
    (hQ : IsSecondIntegral f (affineForm q r₁) c)
    (hR : IsSecondIntegral f (affineForm r r₂) c) (h : ℝ) :
    IsDiscreteFirstIntegralOn
      {x : Fin n → ℝ |
        discreteAffineCofactor T h (fun i ↦ c (T.explicitStages f h x i)) ≠ 0 ∧
          affineForm r r₂ x ≠ 0}
      (T.explicitStep f h)
      (fun x ↦ affineForm q r₁ x / affineForm r r₂ x) :=
  (isDiscreteSecondIntegral_explicitStep_affineForm hT f hQ h).isDiscreteFirstIntegralOn_div
    (isDiscreteSecondIntegral_explicitStep_affineForm hT f hR h) rfl

/-- The skew-symmetric Poisson vector field `f(x) = S(x) ∇(Q(x)/R(x))` induced by a skew-symmetric
matrix field `S(x) = -S(x)ᵀ` and two affine forms `Q = affineForm q r₁` and
`R = affineForm r r₂`. -/
noncomputable def skewRationalVectorField
    (S : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (q r : Fin n → ℝ) (r₁ r₂ : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  (((affineForm r r₂ x) ^ 2)⁻¹ : ℝ) •
    (S x *ᵥ (affineForm r r₂ x • q - affineForm q r₁ x • r))

private lemma dotProduct_skew_mulVec_comm {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A)
    (u v : Fin n → ℝ) : dotProduct u (A *ᵥ v) = -dotProduct v (A *ᵥ u) := by
  calc dotProduct u (A *ᵥ v)
      = dotProduct (u ᵥ* A) v := Matrix.dotProduct_mulVec u A v
    _ = dotProduct (Aᵀ *ᵥ u) v := by rw [Matrix.mulVec_transpose]
    _ = dotProduct ((-A) *ᵥ u) v := by rw [hA]
    _ = -dotProduct (A *ᵥ u) v := by rw [Matrix.neg_mulVec, neg_dotProduct]
    _ = -dotProduct v (A *ᵥ u) := by rw [dotProduct_comm]

private lemma dotProduct_skew_mulVec_self {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A)
    (v : Fin n → ℝ) : dotProduct v (A *ᵥ v) = 0 := by
  have h1 := dotProduct_skew_mulVec_comm hA v v
  linarith

/-- For any skew-symmetric matrix field `S(x) = -S(x)ᵀ`, both `Q = affineForm q r₁` and
`R = affineForm r r₂` are second integrals of `skewRationalVectorField S q r r₁ r₂` on
`{x | affineForm r r₂ x ≠ 0}` with the *same* cofactor `x ↦ -dotProduct q (S x *ᵥ r) / R(x)^2`. -/
theorem skewRationalVectorField_isSecondIntegral
    (S : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (hS : ∀ x : Fin n → ℝ, (S x)ᵀ = -S x)
    (q r : Fin n → ℝ) (r₁ r₂ : ℝ) :
    let f := skewRationalVectorField S q r r₁ r₂
    let c : (Fin n → ℝ) → ℝ := fun x ↦ -dotProduct q (S x *ᵥ r) / (affineForm r r₂ x) ^ 2
    IsSecondIntegralOn {x | affineForm r r₂ x ≠ 0} f (affineForm q r₁) c ∧
      IsSecondIntegralOn {x | affineForm r r₂ x ≠ 0} f (affineForm r r₂) c := by
  intro f c
  refine ⟨⟨fun x _ ↦ (hasFDerivAt_affineForm q r₁ x).differentiableAt, fun x _ ↦ ?_⟩,
    ⟨fun x _ ↦ (hasFDerivAt_affineForm r r₂ x).differentiableAt, fun x _ ↦ ?_⟩⟩
  · rw [fderiv_affineForm_apply]
    dsimp only [f, c, skewRationalVectorField]
    simp only [dotProduct_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub,
      smul_eq_mul, dotProduct_skew_mulVec_self (hS x) q]
    rw [div_eq_mul_inv]; ring
  · rw [fderiv_affineForm_apply]
    dsimp only [f, c, skewRationalVectorField]
    simp only [dotProduct_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub,
      smul_eq_mul, dotProduct_skew_mulVec_self (hS x) r, dotProduct_skew_mulVec_comm (hS x) r q]
    rw [div_eq_mul_inv]; ring

/-- Polynomial rescaling (`a : ℕ`) of `skewRationalVectorField` has global second integrals
`affineForm q r₁` and `affineForm r r₂` sharing the polynomial cofactor
`x ↦ -affineForm r r₂ x ^ a * dotProduct q (S x *ᵥ r)`. -/
theorem polyRescaledSkewField_isSecondIntegral
    (S : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (hS : ∀ x : Fin n → ℝ, (S x)ᵀ = -S x)
    (q r : Fin n → ℝ) (r₁ r₂ : ℝ) (a : ℕ) :
    let f : (Fin n → ℝ) → (Fin n → ℝ) :=
      fun x ↦ ((affineForm r r₂ x) ^ a : ℝ) •
        (S x *ᵥ (affineForm r r₂ x • q - affineForm q r₁ x • r))
    let c : (Fin n → ℝ) → ℝ :=
      fun x ↦ -affineForm r r₂ x ^ a * dotProduct q (S x *ᵥ r)
    IsSecondIntegral f (affineForm q r₁) c ∧ IsSecondIntegral f (affineForm r r₂) c := by
  intro f c
  rw [isSecondIntegral_affineForm_iff, isSecondIntegral_affineForm_iff]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · dsimp only [f, c]
    simp only [dotProduct_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub,
      smul_eq_mul, dotProduct_skew_mulVec_self (hS x) q]
    ring
  · dsimp only [f, c]
    simp only [dotProduct_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub,
      smul_eq_mul, dotProduct_skew_mulVec_self (hS x) r, dotProduct_skew_mulVec_comm (hS x) r q]
    ring

end RationalFirstIntegrals

/-! ### Jacobian Determinant Divisibility for Shared-Cofactor Affine Second Integrals -/

section JacobianDeterminantDivisibility
variable {n : ℕ}

private lemma card_fin_lt {m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < m).card = m := by
  refine (Finset.card_bij
    (fun (a : Fin n) (ha : a ∈ Finset.univ.filter fun i : Fin n ↦ i.1 < m) ↦
      (⟨a.1, (Finset.mem_filter.mp ha).2⟩ : Fin m))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun b _ ↦ ⟨⟨b.1, Nat.lt_of_lt_of_le b.2 hm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, by ext; rfl⟩)).trans (Fintype.card_fin m)

private def splitRowMatrix {R : Type*} (J : Matrix (Fin n) (Fin n) R)
    (u v : Fin n → Fin n → R) (S T : Finset (Fin n)) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i ∈ S then (if i ∈ T then u i j else v i j) else J i j

private lemma det_eq_sum_powerset_splitRowMatrix {R : Type*} [CommRing R]
    (J : Matrix (Fin n) (Fin n) R) (u v : Fin n → Fin n → R) (S : Finset (Fin n))
    (hJ : ∀ i ∈ S, J i = u i + v i) :
    J.det = ∑ T ∈ S.powerset, (splitRowMatrix J u v S T).det := by
  induction S using Finset.induction generalizing J with
  | empty =>
    have hEq : splitRowMatrix J u v ∅ ∅ = J := by ext i j; simp [splitRowMatrix]
    simp [hEq]
  | insert a S' ha ih =>
    have ha_row : J a = u a + v a := hJ a (Finset.mem_insert_self a S')
    have hsplit : J.det = (J.updateRow a (u a)).det + (J.updateRow a (v a)).det := by
      have hJupd : J = J.updateRow a (u a + v a) := by
        ext i j
        by_cases hia : i = a
        · subst hia; simp [Matrix.updateRow_self, ha_row]
        · simp [Matrix.updateRow_ne hia]
      conv_lhs => rw [hJupd]
      exact Matrix.det_updateRow_add J a (u a) (v a)
    have hJu : ∀ i ∈ S', J.updateRow a (u a) i = u i + v i := fun i hi ↦ by
      have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
      rw [Matrix.updateRow_ne hia]
      exact hJ i (Finset.mem_insert_of_mem hi)
    have hJv : ∀ i ∈ S', J.updateRow a (v a) i = u i + v i := fun i hi ↦ by
      have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
      rw [Matrix.updateRow_ne hia]
      exact hJ i (Finset.mem_insert_of_mem hi)
    rw [hsplit, ih (J.updateRow a (u a)) hJu, ih (J.updateRow a (v a)) hJv]
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun T hT ↦ congrArg Matrix.det ?_
        have haT : a ∉ T := fun h ↦ ha (Finset.mem_powerset.mp hT h)
        ext i j
        by_cases hia : i = a
        · subst hia; simp [splitRowMatrix, ha, haT, Matrix.updateRow_self]
        · simp [splitRowMatrix, hia]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun T _ ↦ congrArg Matrix.det ?_
          ext i j
          by_cases hia : i = a
          · subst hia; simp [splitRowMatrix, ha, Matrix.updateRow_self]
          · simp [splitRowMatrix, hia]
        · intro T₁ hT₁ T₂ hT₂ hEq
          have ha₁ : a ∉ T₁ := fun h ↦ ha (Finset.mem_powerset.mp hT₁ h)
          have ha₂ : a ∉ T₂ := fun h ↦ ha (Finset.mem_powerset.mp hT₂ h)
          have := congrArg (fun X : Finset (Fin n) ↦ X.erase a) hEq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
    · rw [Finset.disjoint_left]
      intro T hT hTim
      rcases Finset.mem_image.mp hTim with ⟨T', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT (Finset.mem_insert_self a T'))

/-- Explicit cofactor polynomial `M` over any commutative ring `R` such that
`J.det = c ^ (m - 1) * rowDecompDetQuotient J p g c m` whenever the first `m` (`2 ≤ m ≤ n`) rows
of `J` have the rank-one plus scalar-diagonal form `J i j = p i * g j + (if i = j then c else 0)`.
-/
def rowDecompDetQuotient {R : Type*} [CommRing R]
    (J : Matrix (Fin n) (Fin n) R) (p g : Fin n → R) (c : R) (m : ℕ) : R :=
  c * (Matrix.of fun i j : Fin n ↦
        if i.1 < m then (if i = j then (1 : R) else 0) else J i j).det +
    ∑ k ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m),
      (Matrix.of fun i j : Fin n ↦
        if i = k then p k * g j
        else if i.1 < m then (if i = j then (1 : R) else 0)
        else J i j).det

/-- Definitional unfolding of `rowDecompDetQuotient`. -/
lemma rowDecompDetQuotient_def {R : Type*} [CommRing R]
    (J : Matrix (Fin n) (Fin n) R) (p g : Fin n → R) (c : R) (m : ℕ) :
    rowDecompDetQuotient J p g c m =
      c * (Matrix.of fun i j : Fin n ↦
            if i.1 < m then (if i = j then (1 : R) else 0) else J i j).det +
        ∑ k ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m),
          (Matrix.of fun i j : Fin n ↦
            if i = k then p k * g j
            else if i.1 < m then (if i = j then (1 : R) else 0)
            else J i j).det := rfl

/-- **Exact Ring-Theoretic Determinant Factorization**: over any commutative ring `R`, if the first
`m` rows (`2 ≤ m ≤ n`) of `J : Matrix (Fin n) (Fin n) R` satisfy
`J i j = p i * g j + (if i = j then c else 0)`, then
`J.det = c ^ (m - 1) * rowDecompDetQuotient J p g c m`. -/
theorem det_eq_mul_rowDecompDetQuotient {R : Type*} [CommRing R]
    (J : Matrix (Fin n) (Fin n) R) (p g : Fin n → R) (c : R)
    {m : ℕ} (hm : m ≤ n) (hm2 : 2 ≤ m)
    (hJ : ∀ i : Fin n, i.1 < m → ∀ j : Fin n,
      J i j = p i * g j + (if i = j then c else 0)) :
    J.det = c ^ (m - 1) * rowDecompDetQuotient J p g c m := by
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < m
  let u : Fin n → Fin n → R := fun i j ↦ p i * g j
  let v : Fin n → Fin n → R := fun i j ↦ if i = j then c else 0
  have hS_card : S.card = m := card_fin_lt hm
  have hJ_row : ∀ i ∈ S, J i = u i + v i := fun i hi ↦ by
    ext j
    exact hJ i (Finset.mem_filter.mp hi).2 j
  rw [det_eq_sum_powerset_splitRowMatrix J u v S hJ_row]
  let S1 : Finset (Finset (Fin n)) := insert ∅ (S.image singleton)
  have hS1_sub : S1 ⊆ S.powerset := by
    intro T hT
    rw [Finset.mem_powerset]
    rcases Finset.mem_insert.mp hT with rfl | hTim
    · exact Finset.empty_subset S
    · rcases Finset.mem_image.mp hTim with ⟨k, hk, rfl⟩
      exact Finset.singleton_subset_iff.mpr hk
  have hzero : ∀ T ∈ S.powerset, T ∉ S1 → (splitRowMatrix J u v S T).det = 0 := by
    intro T hT hT1
    have hTsub : T ⊆ S := Finset.mem_powerset.mp hT
    have hTne : T ≠ ∅ := fun h ↦ hT1 (h ▸ Finset.mem_insert_self ∅ _)
    have hcard_gt : 1 < T.card := by
      have hpos : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hTne)
      by_contra hle
      have h1 : T.card = 1 := by omega
      rcases Finset.card_eq_one.mp h1 with ⟨k, rfl⟩
      have hkS : k ∈ S := hTsub (Finset.mem_singleton_self k)
      exact hT1 (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, hkS, rfl⟩))
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hcard_gt
    let A : Matrix (Fin n) (Fin n) R := splitRowMatrix J u v S T
    have hA_i₁ : A = A.updateRow i₁ (p i₁ • g) := by
      ext i j
      by_cases h : i = i₁
      · subst h
        simp [A, splitRowMatrix, hTsub hi₁, hi₁, u, Matrix.updateRow_self]
      · simp [Matrix.updateRow_ne h]
    let B : Matrix (Fin n) (Fin n) R := A.updateRow i₁ g
    have hB_i₂ : B = B.updateRow i₂ (p i₂ • g) := by
      ext i j
      by_cases h : i = i₂
      · subst h
        simp [B, A, splitRowMatrix, hTsub hi₂, hi₂, u, Matrix.updateRow_self,
          Matrix.updateRow_ne (Ne.symm hne)]
      · simp [Matrix.updateRow_ne h]
    let C : Matrix (Fin n) (Fin n) R := B.updateRow i₂ g
    have hC_det : C.det = 0 := Matrix.det_zero_of_row_eq hne (by
      ext j
      simp [C, B, Matrix.updateRow_self, Matrix.updateRow_ne hne])
    change A.det = 0
    rw [hA_i₁, Matrix.det_updateRow_smul]
    change p i₁ * B.det = 0
    rw [hB_i₂, Matrix.det_updateRow_smul]
    change p i₁ * (p i₂ * C.det) = 0
    rw [hC_det, mul_zero, mul_zero]
  rw [← Finset.sum_subset hS1_sub hzero]
  have hEmpty_not_mem : (∅ : Finset (Fin n)) ∉ S.image singleton := by
    intro h
    rcases Finset.mem_image.mp h with ⟨k, _, hk⟩
    exact Finset.singleton_ne_empty k hk
  rw [Finset.sum_insert hEmpty_not_mem,
    Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h)]
  have hT_empty : (splitRowMatrix J u v S ∅).det =
      c ^ (m - 1) * (c * (Matrix.of fun i j : Fin n ↦
        if i.1 < m then (if i = j then (1 : R) else 0) else J i j).det) := by
    let M₀ : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦
      if i.1 < m then (if i = j then (1 : R) else 0) else J i j
    have hEq : splitRowMatrix J u v S ∅ =
        Matrix.diagonal (fun i : Fin n ↦ if i.1 < m then c else 1) * M₀ := by
      ext i j
      rw [Matrix.diagonal_mul]
      by_cases hi : i.1 < m
      · by_cases hij : i = j
        · subst hij; simp [splitRowMatrix, M₀, S, v, hi]
        · simp [splitRowMatrix, M₀, S, v, hi, hij]
      · have hiS : i ∉ S := fun h ↦ hi (Finset.mem_filter.mp h).2
        simp [splitRowMatrix, M₀, hi, hiS]
    rw [hEq, Matrix.det_mul, Matrix.det_diagonal]
    have hprod : (∏ i : Fin n, if i.1 < m then c else (1 : R)) = c ^ m := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, card_fin_lt hm]
    have hm_eq : m = (m - 1) + 1 := by omega
    rw [hprod]
    calc c ^ m * M₀.det = c ^ ((m - 1) + 1) * M₀.det := by rw [← hm_eq]
      _ = c ^ (m - 1) * (c * M₀.det) := by rw [pow_succ]; ring
  have hT_sing : ∀ k ∈ S, (splitRowMatrix J u v S {k}).det =
      c ^ (m - 1) * (Matrix.of fun i j : Fin n ↦
        if i = k then p k * g j
        else if i.1 < m then (if i = j then (1 : R) else 0)
        else J i j).det := by
    intro k hkS
    let M_k : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦
      if i = k then p k * g j
      else if i.1 < m then (if i = j then (1 : R) else 0)
      else J i j
    have hEq : splitRowMatrix J u v S {k} =
        Matrix.diagonal (fun i : Fin n ↦ if i ∈ S.erase k then c else 1) * M_k := by
      ext i j
      rw [Matrix.diagonal_mul]
      by_cases hik : i = k
      · subst hik
        simp [splitRowMatrix, M_k, hkS, u]
      · by_cases hi : i.1 < m
        · by_cases hij : i = j
          · subst hij; simp [splitRowMatrix, M_k, S, v, hik, hi]
          · simp [splitRowMatrix, M_k, S, v, hik, hi, hij]
        · have hiS : i ∉ S := fun h ↦ hi (Finset.mem_filter.mp h).2
          have hiE : i ∉ S.erase k := fun h ↦ hiS (Finset.mem_of_mem_erase h)
          simp [splitRowMatrix, M_k, hik, hi, hiS, hiE]
    rw [hEq, Matrix.det_mul, Matrix.det_diagonal]
    have hprod : (∏ i : Fin n, if i ∈ S.erase k then c else (1 : R)) = c ^ (m - 1) := by
      have hcard : (S.erase k).card = m - 1 := by
        rw [Finset.card_erase_of_mem hkS, hS_card]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
        Finset.filter_mem_eq_inter, Finset.univ_inter, hcard]
    rw [hprod]
  rw [hT_empty, Finset.sum_congr rfl hT_sing, ← Finset.mul_sum, ← mul_add]
  rfl

/-- **Ring-Theoretic Determinant Divisibility**: over any commutative ring `R`, if the first `m`
rows (`2 ≤ m ≤ n`) of `J : Matrix (Fin n) (Fin n) R` satisfy
`J i j = p i * g j + (if i = j then c else 0)`, then `c ^ (m - 1) ∣ J.det` in `R`. -/
theorem det_dvd_of_row_decomp_ring {R : Type*} [CommRing R]
    (J : Matrix (Fin n) (Fin n) R) (p g : Fin n → R) (c : R)
    {m : ℕ} (hm : m ≤ n) (hm2 : 2 ≤ m)
    (hJ : ∀ i : Fin n, i.1 < m → ∀ j : Fin n,
      J i j = p i * g j + (if i = j then c else 0)) :
    c ^ (m - 1) ∣ J.det :=
  ⟨rowDecompDetQuotient J p g c m, det_eq_mul_rowDecompDetQuotient J p g c hm hm2 hJ⟩

private lemma exists_matrix_prefix_of_linearIndependent {m : ℕ} (hm : m ≤ n) (hm1 : 1 ≤ m)
    {p : Fin m → Fin n → ℝ} (hp_lin : LinearIndependent ℝ p) :
    ∃ G : Matrix (Fin n) (Fin n) ℝ,
      IsUnit G.det ∧ ∀ (i : Fin n) (hi : i.1 < m), G i = p ⟨i.1, hi⟩ := by
  let _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let W : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range p)
  have hW_dim : Module.finrank ℝ W = m := by
    rw [finrank_span_eq_card hp_lin, Fintype.card_fin]
  obtain ⟨W', hW⟩ := Submodule.exists_isCompl W
  have hW'_dim : Module.finrank ℝ W' = n - m := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hW
    rw [hW_dim, Module.finrank_fin_fun] at hsum
    omega
  let bW : Module.Basis (Fin m) ℝ W := Module.Basis.span hp_lin
  let bW' : Module.Basis (Fin (n - m)) ℝ W' := Module.finBasisOfFinrankEq ℝ W' hW'_dim
  let v : Fin m ⊕ Fin (n - m) → (Fin n → ℝ) :=
    Sum.elim (fun k ↦ (bW k : Fin n → ℝ)) (fun j ↦ (bW' j : Fin n → ℝ))
  have hv_lin : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    simp only [v, Sum.elim_inl, Sum.elim_inr] at hg
    have hmemW : (∑ k : Fin m, g (Sum.inl k) • (bW k : Fin n → ℝ)) ∈ W :=
      Submodule.sum_mem W fun k _ ↦ Submodule.smul_mem W _ (bW k).2
    have hmemW' : (∑ j : Fin (n - m), g (Sum.inr j) • (bW' j : Fin n → ℝ)) ∈ W' :=
      Submodule.sum_mem W' fun j _ ↦ Submodule.smul_mem W' _ (bW' j).2
    have heq_neg : (∑ k : Fin m, g (Sum.inl k) • (bW k : Fin n → ℝ)) =
        -(∑ j : Fin (n - m), g (Sum.inr j) • (bW' j : Fin n → ℝ)) :=
      eq_neg_of_add_eq_zero_left hg
    have hmem_inf : (∑ k : Fin m, g (Sum.inl k) • (bW k : Fin n → ℝ)) ∈ W ⊓ W' :=
      ⟨hmemW, heq_neg ▸ Submodule.neg_mem W' hmemW'⟩
    rw [hW.inf_eq_bot, Submodule.mem_bot] at hmem_inf
    have hsumW : (∑ k : Fin m, g (Sum.inl k) • bW k) = 0 := by
      apply Subtype.ext
      simpa using hmem_inf
    have hsumW' : (∑ j : Fin (n - m), g (Sum.inr j) • bW' j) = 0 := by
      apply Subtype.ext
      have h0 : (∑ j : Fin (n - m), g (Sum.inr j) • (bW' j : Fin n → ℝ)) = 0 := by
        rw [hmem_inf, zero_add] at hg
        exact hg
      simpa using h0
    intro s
    rcases s with k | j
    · exact Fintype.linearIndependent_iff.mp bW.linearIndependent _ hsumW k
    · exact Fintype.linearIndependent_iff.mp bW'.linearIndependent _ hsumW' j
  let bSum : Module.Basis (Fin m ⊕ Fin (n - m)) ℝ (Fin n → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hv_lin (by simp; omega)
  let e : Fin m ⊕ Fin (n - m) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) := bSum.reindex e
  have hb_prefix : ∀ (i : Fin n) (hi : i.1 < m), b i = p ⟨i.1, hi⟩ := by
    intro i hi
    have he_symm : e.symm i = Sum.inl ⟨i.1, hi⟩ := by
      apply e.injective
      simp [e, finSumFinEquiv_apply_left]
    simp only [b, bSum, Module.Basis.reindex_apply, he_symm,
      coe_basisOfLinearIndependentOfCardEqFinrank, v, Sum.elim_inl, bW]
    exact congrArg Subtype.val (Module.Basis.span_apply hp_lin ⟨i.1, hi⟩)
  let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ b i j
  have hG_row : G.row = b := by ext i j; rfl
  have hG_unit : IsUnit G.det :=
    (Matrix.isUnit_iff_isUnit_det G).mp
      (Matrix.linearIndependent_row_iff_isUnit.mp (hG_row ▸ b.linearIndependent))
  exact ⟨G, hG_unit, fun i hi ↦ by ext j; exact congrFun (hb_prefix i hi) j⟩

private lemma pderiv_aeval {R : Type*} [CommRing R]
    (g : Fin n → MvPolynomial (Fin n) R) (P : MvPolynomial (Fin n) R) (j : Fin n) :
    pderiv j (aeval g P) = ∑ k : Fin n, aeval g (pderiv k P) * pderiv j (g k) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P₁ P₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂, add_mul, Finset.sum_add_distrib]
  | mul_X P k ih =>
    simp only [map_mul, aeval_X, pderiv_mul, ih, pderiv_X, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_mul, map_add, apply_ite (aeval g), map_zero,
      add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    congr 1
    exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma jacobianMatrix_comp_aeval {R : Type*} [CommRing R]
    (h g : Fin n → MvPolynomial (Fin n) R) :
    jacobianMatrix (fun i ↦ aeval g (h i)) =
      (jacobianMatrix h).map (aeval g) * jacobianMatrix g := by
  apply Matrix.ext
  intro i j
  rw [jacobianMatrix_apply, pderiv_aeval, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.map_apply, jacobianMatrix_apply]

/-- **Coordinate-Plane Polynomial Jacobian Divisibility**: over any commutative ring `R`, if a
polynomial map `φ : Fin n → MvPolynomial (Fin n) R` satisfies `φ i = cTilde * X i` for the first
`m` coordinates (`2 ≤ m ≤ n`), then `cTilde ^ (m - 1) ∣ (jacobianMatrix φ).det` in
`MvPolynomial (Fin n) R`. -/
theorem det_jacobianMatrix_dvd_of_coord_discreteDarboux {R : Type*} [CommRing R]
    (φ : Fin n → MvPolynomial (Fin n) R) (cTilde : MvPolynomial (Fin n) R)
    {m : ℕ} (hm : m ≤ n) (hm2 : 2 ≤ m)
    (hcoord : ∀ i : Fin n, i.1 < m → φ i = cTilde * X i) :
    cTilde ^ (m - 1) ∣ (jacobianMatrix φ).det := by
  refine det_dvd_of_row_decomp_ring (jacobianMatrix φ) X (fun j ↦ pderiv j cTilde) cTilde hm hm2
    fun i hi j ↦ ?_
  rw [jacobianMatrix_apply, hcoord i hi, pderiv_mul, pderiv_X, Pi.single_apply]
  by_cases hij : i = j
  · subst hij; simp [mul_comm]
  · simp [hij, mul_comm]

/-- **Polynomial-Ring Jacobian Divisibility (``)**: if a polynomial map
`φ : Fin n → MvPolynomial (Fin n) ℝ` possesses `m` (`2 ≤ m ≤ n`) linearly independent affine
discrete Darboux polynomials `C (r k) + ∑ j, C (p k j) * X j` sharing the *same* polynomial
discrete cofactor `cTilde`, then `cTilde ^ (m - 1) ∣ (jacobianMatrix φ).det` in
`MvPolynomial (Fin n) ℝ`. -/
theorem det_jacobianMatrix_dvd_of_linearIndependent_affine_discreteDarboux
    {m : ℕ} (hm : m ≤ n) (hm2 : 2 ≤ m)
    {p : Fin m → Fin n → ℝ} (hp_lin : LinearIndependent ℝ p) (r : Fin m → ℝ)
    {φ : Fin n → MvPolynomial (Fin n) ℝ} {cTilde : MvPolynomial (Fin n) ℝ}
    (hdisc : ∀ k : Fin m,
      IsDiscreteDarbouxPolynomial φ (C (r k) + ∑ j : Fin n, C (p k j) * X j) cTilde) :
    cTilde ^ (m - 1) ∣ (jacobianMatrix φ).det := by
  obtain ⟨G, hG_unit, hG_prefix⟩ :=
    exists_matrix_prefix_of_linearIndependent hm (by omega) hp_lin
  let rExt : Fin n → ℝ := fun i ↦ if hi : i.1 < m then r ⟨i.1, hi⟩ else 0
  let ψPoly : Fin n → MvPolynomial (Fin n) ℝ :=
    fun i ↦ C (rExt i) + ∑ j : Fin n, C (G i j) * X j
  let ψInvPoly : Fin n → MvPolynomial (Fin n) ℝ :=
    fun i ↦ ∑ j : Fin n, C (G⁻¹ i j) * (X j - C (rExt j))
  have hψ_inv : ∀ i : Fin n, aeval ψInvPoly (ψPoly i) = X i := fun i ↦ by
    simp only [ψPoly, ψInvPoly, map_add, aeval_C, algebraMap_eq, map_sum, map_mul, aeval_X,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ l : Fin n, (∑ j : Fin n, C (G i j) * (C (G⁻¹ j l) * (X l - C (rExt l)))) =
        C ((G * G⁻¹) i l) * (X l - C (rExt l)) := fun l ↦ by
      rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul]; ring
    simp only [hinner, Matrix.mul_nonsing_inv G hG_unit, Matrix.one_apply, apply_ite C, map_one,
      map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  have hψInv_ψ : ∀ i : Fin n, aeval ψPoly (ψInvPoly i) = X i := fun i ↦ by
    simp only [ψPoly, ψInvPoly, map_sum, map_mul, map_sub, aeval_C, algebraMap_eq, aeval_X,
      add_sub_cancel_left, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ l : Fin n, (∑ j : Fin n, C (G⁻¹ i j) * (C (G j l) * X l)) =
        C ((G⁻¹ * G) i l) * X l := fun l ↦ by
      rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul]; ring
    simp only [hinner, Matrix.nonsing_inv_mul G hG_unit, Matrix.one_apply, apply_ite C, map_one,
      map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have haeval_comp_id : ∀ P : MvPolynomial (Fin n) ℝ, aeval ψPoly (aeval ψInvPoly P) = P :=
    fun P ↦ by
      have h1 : (aeval ψPoly).comp (aeval ψInvPoly) = AlgHom.id ℝ (MvPolynomial (Fin n) ℝ) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, hψInv_ψ i]
      exact AlgHom.congr_fun h1 P
  let φ' : Fin n → MvPolynomial (Fin n) ℝ := fun i ↦ aeval ψInvPoly (aeval φ (ψPoly i))
  let cTilde' : MvPolynomial (Fin n) ℝ := aeval ψInvPoly cTilde
  have hφ'_coord : ∀ i : Fin n, i.1 < m → φ' i = cTilde' * X i := fun i hi ↦ by
    have hψ_i : ψPoly i = C (r ⟨i.1, hi⟩) + ∑ j : Fin n, C (p ⟨i.1, hi⟩ j) * X j := by
      simp only [ψPoly, rExt, hi, ↓reduceDIte]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [congrFun (hG_prefix i hi) j]
    dsimp only [φ', cTilde']
    rw [hψ_i, isDiscreteDarbouxPolynomial_iff.mp (hdisc ⟨i.1, hi⟩), ← hψ_i, map_mul, hψ_inv i]
  obtain ⟨M', hM'⟩ := det_jacobianMatrix_dvd_of_coord_discreteDarboux φ' cTilde' hm hm2 hφ'_coord
  have hJψ : jacobianMatrix ψPoly = G.map (C : ℝ →+* MvPolynomial (Fin n) ℝ) := by
    apply Matrix.ext
    intro i j
    simp only [jacobianMatrix_apply, ψPoly, map_add, pderiv_C, zero_add, map_sum, pderiv_mul,
      pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero, zero_mul, Matrix.map_apply]
    rw [Finset.sum_ite_eq']
    simp
  have hJψInv : jacobianMatrix ψInvPoly = G⁻¹.map (C : ℝ →+* MvPolynomial (Fin n) ℝ) := by
    apply Matrix.ext
    intro i j
    simp only [jacobianMatrix_apply, ψInvPoly, map_sum, pderiv_mul, pderiv_C, zero_mul, zero_add,
      map_sub, sub_zero, pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero, Matrix.map_apply]
    rw [Finset.sum_ite_eq']
    simp
  have hJφ' : jacobianMatrix φ' =
      G.map (C : ℝ →+* MvPolynomial (Fin n) ℝ) *
        (jacobianMatrix φ).map (aeval ψInvPoly) *
        G⁻¹.map (C : ℝ →+* MvPolynomial (Fin n) ℝ) := by
    have h1 : jacobianMatrix (fun i ↦ aeval φ (ψPoly i)) =
        G.map (C : ℝ →+* MvPolynomial (Fin n) ℝ) * jacobianMatrix φ := by
      rw [jacobianMatrix_comp_aeval, hJψ]
      congr 1
      apply Matrix.ext; intro i j; simp
    have h2 : jacobianMatrix φ' =
        (jacobianMatrix (fun i ↦ aeval φ (ψPoly i))).map (aeval ψInvPoly) *
          jacobianMatrix ψInvPoly :=
      jacobianMatrix_comp_aeval (fun i ↦ aeval φ (ψPoly i)) ψInvPoly
    rw [h2, h1, hJψInv, Matrix.map_mul]
    congr 2
    apply Matrix.ext; intro i j; simp
  have hdet_φ' : (jacobianMatrix φ').det = aeval ψInvPoly (jacobianMatrix φ).det := by
    have hdetG : (G.map (C : ℝ →+* MvPolynomial (Fin n) ℝ)).det = C G.det :=
      (RingHom.map_det (C : ℝ →+* MvPolynomial (Fin n) ℝ) G).symm
    have hdetGinv : (G⁻¹.map (C : ℝ →+* MvPolynomial (Fin n) ℝ)).det = C G⁻¹.det :=
      (RingHom.map_det (C : ℝ →+* MvPolynomial (Fin n) ℝ) G⁻¹).symm
    have hdetJ : ((jacobianMatrix φ).map (aeval ψInvPoly)).det =
        aeval ψInvPoly (jacobianMatrix φ).det := by
      simpa using (RingHom.map_det (aeval ψInvPoly).toRingHom (jacobianMatrix φ)).symm
    rw [hJφ', Matrix.det_mul, Matrix.det_mul, hdetG, hdetGinv, hdetJ, Matrix.det_nonsing_inv,
      mul_comm (C G.det), mul_assoc, ← map_mul, Ring.mul_inverse_cancel _ hG_unit, map_one, mul_one]
  refine ⟨aeval ψPoly M', ?_⟩
  have happ := congrArg (aeval ψPoly) (hdet_φ'.symm.trans hM')
  simp only [cTilde', map_mul, map_pow, haeval_comp_id] at happ
  exact happ

/-- **Explicit Runge–Kutta Polynomial Jacobian Divisibility**: if an explicit Runge–Kutta method
`T` is applied to a polynomial vector field `f : Fin n → MvPolynomial (Fin n) ℝ` possessing `m`
(`2 ≤ m ≤ n`) linearly independent affine Darboux polynomials sharing polynomial cofactor `c`,
then `explicitDiscreteCofactorPoly T f c h ^ (m - 1)` divides
`(jacobianMatrix (explicitStepPoly T f h)).det` in `MvPolynomial (Fin n) ℝ`. -/
theorem det_jacobianMatrix_explicitStepPoly_dvd_of_affine {s : ℕ}
    {T : ButcherTableau s} (hT : T.IsExplicit)
    (f : Fin n → MvPolynomial (Fin n) ℝ)
    {m : ℕ} (hm : m ≤ n) (hm2 : 2 ≤ m)
    {p : Fin m → Fin n → ℝ} (hp_lin : LinearIndependent ℝ p) (r : Fin m → ℝ)
    (c : MvPolynomial (Fin n) ℝ)
    (hp : ∀ k : Fin m, IsDarbouxPolynomial f (C (r k) + ∑ j : Fin n, C (p k j) * X j) c)
    (h : ℝ) :
    explicitDiscreteCofactorPoly T f c h ^ (m - 1) ∣
      (jacobianMatrix (explicitStepPoly T f h)).det :=
  det_jacobianMatrix_dvd_of_linearIndependent_affine_discreteDarboux hm hm2 hp_lin r fun k ↦
    isDiscreteDarbouxPolynomial_explicitStep_of_affine hT f (p k) (r k) c (hp k) h

/-- **Nontrivial 2D Lotka–Volterra Witness for Polynomial Jacobian Divisibility**: for
`f = ![X 0 * (X 0 - X 1), X 1 * (X 0 - X 1)]` and Forward Euler at `h = 1`, the polynomial
discrete cofactor equals the nonconstant polynomial `1 + (X 0 - X 1)`, the Jacobian determinant of
`explicitStepPoly forwardEulerTableau f 1` is nonzero, and `1 + (X 0 - X 1)` divides it in
`MvPolynomial (Fin 2) ℝ`. -/
theorem exists_det_jacobianMatrix_explicitStepPoly_dvd_witness :
    let f : Fin 2 → MvPolynomial (Fin 2) ℝ := ![X 0 * (X 0 - X 1), X 1 * (X 0 - X 1)]
    let c : MvPolynomial (Fin 2) ℝ := X 0 - X 1
    let cTilde : MvPolynomial (Fin 2) ℝ :=
      explicitDiscreteCofactorPoly forwardEulerTableau f c 1
    cTilde = 1 + (X 0 - X 1) ∧
      (∀ a : ℝ, cTilde ≠ C a) ∧
      (jacobianMatrix (explicitStepPoly forwardEulerTableau f 1)).det ≠ 0 ∧
      cTilde ∣ (jacobianMatrix (explicitStepPoly forwardEulerTableau f 1)).det := by
  intro f c cTilde
  have hstage0 : explicitStagePoly forwardEulerTableau f 1 0 = X := by
    ext k
    simp only [explicitStagePoly]
    rw [Nat.strongRecOn_eq]
    simp
  have hcTilde_eq : cTilde = 1 + (X 0 - X 1) := by
    have hM1 : (1 - (C (1 : ℝ) : MvPolynomial (Fin 2) ℝ) •
        (forwardEulerTableau.matrix.map (C : ℝ →+* MvPolynomial (Fin 2) ℝ) *
          Matrix.diagonal
            (fun i : Fin 1 ↦ aeval (explicitStagePoly forwardEulerTableau f 1 i) c))) =
        (1 : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 2) ℝ)) := by
      ext i j
      simp [forwardEulerTableau_matrix_apply]
    dsimp only [cTilde, explicitDiscreteCofactorPoly]
    rw [hM1, Matrix.adjugate_one]
    simp only [Fin.sum_univ_one, forwardEulerTableau_weights_apply, Matrix.one_apply_eq,
      map_one, one_mul, mul_one, hstage0, c, map_sub, aeval_X]
  have hnonconst : ∀ a : ℝ, cTilde ≠ C a := by
    intro a ha
    have h0 := congrArg (eval ![0, 0]) ha
    have h1 := congrArg (eval ![1, 0]) ha
    rw [hcTilde_eq] at h0 h1
    norm_num [eval_X, eval_C] at h0 h1
    linarith
  have hstep : explicitStepPoly forwardEulerTableau f 1 =
      ![X 0 + X 0 * (X 0 - X 1), X 1 + X 1 * (X 0 - X 1)] := by
    ext k
    fin_cases k <;>
      simp [explicitStepPoly, forwardEulerTableau_weights_apply, hstage0, f]
  have hdet_ne : (jacobianMatrix (explicitStepPoly forwardEulerTableau f 1)).det ≠ 0 := by
    intro h0
    have hev := congrArg (eval ![0, 0]) h0
    rw [hstep, Matrix.det_fin_two] at hev
    simp [jacobianMatrix_apply, pderiv_X] at hev
  have hdvd : cTilde ∣ (jacobianMatrix (explicitStepPoly forwardEulerTableau f 1)).det := by
    have hp_lin : LinearIndependent ℝ (Pi.basisFun ℝ (Fin 2)) :=
      (Pi.basisFun ℝ (Fin 2)).linearIndependent
    have hp_darb : ∀ k : Fin 2, IsDarbouxPolynomial f
        (C (0 : ℝ) + ∑ j : Fin 2, C ((Pi.basisFun ℝ (Fin 2) k) j) * X j) c := by
      intro k
      have hpoly : (C (0 : ℝ) + ∑ j : Fin 2,
          C ((Pi.basisFun ℝ (Fin 2) k) j) * X j) = X k := by
        fin_cases k <;> simp [Fin.sum_univ_two, Pi.basisFun_apply]
      rw [hpoly, isDarbouxPolynomial_iff, lieDeriv_X]
      fin_cases k <;> (dsimp [f, c]; ring)
    simpa [cTilde] using det_jacobianMatrix_explicitStepPoly_dvd_of_affine
      forwardEulerTableau_isExplicit f le_rfl le_rfl hp_lin (fun _ ↦ 0) c hp_darb 1
  exact ⟨hcTilde_eq, hnonconst, hdet_ne, hdvd⟩

private lemma continuousOn_sum_finset {ι : Type*} {U : Set (Fin n → ℝ)}
    (S : Finset ι) {f : ι → (Fin n → ℝ) → ℝ} (hf : ∀ i ∈ S, ContinuousOn (f i) U) :
    ContinuousOn (fun x ↦ ∑ i ∈ S, f i x) U := by
  classical
  induction S using Finset.induction with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : Fin n → ℝ ↦ (0 : ℝ)) U)
  | insert a S' ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a S', f i x) = fun x ↦ f a x + ∑ i ∈ S', f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a S')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_prod_finset {ι : Type*} {U : Set (Fin n → ℝ)}
    (S : Finset ι) {f : ι → (Fin n → ℝ) → ℝ} (hf : ∀ i ∈ S, ContinuousOn (f i) U) :
    ContinuousOn (fun x ↦ ∏ i ∈ S, f i x) U := by
  classical
  induction S using Finset.induction with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : Fin n → ℝ ↦ (1 : ℝ)) U)
  | insert a S' ha ih =>
    have hEq : (fun x ↦ ∏ i ∈ insert a S', f i x) = fun x ↦ f a x * ∏ i ∈ S', f i x :=
      funext fun x ↦ Finset.prod_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a S')).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_matrix_det {U : Set (Fin n → ℝ)}
    {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j : Fin n, ContinuousOn (fun x ↦ A x i j) U) :
    ContinuousOn (fun x ↦ (A x).det) U := by
  have hdet : (fun x ↦ (A x).det) =
      fun x ↦ ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, A x (σ i) i :=
    funext fun x ↦ Matrix.det_apply (A x)
  rw [hdet]
  refine continuousOn_sum_finset Finset.univ fun σ _ ↦ ?_
  have hprod : ContinuousOn (fun x ↦ ∏ i : Fin n, A x (σ i) i) U :=
    continuousOn_prod_finset Finset.univ fun i _ ↦ hA (σ i) i
  have hsmul : (fun x ↦ Equiv.Perm.sign σ • ∏ i : Fin n, A x (σ i) i) =
      fun x ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, A x (σ i) i := by
    ext x; simp [Units.smul_def, zsmul_eq_mul]
  rw [hsmul]
  exact continuousOn_const.mul hprod

private lemma continuousOn_rowDecompDetQuotient {U : Set (Fin n → ℝ)}
    {J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {p g : (Fin n → ℝ) → Fin n → ℝ} {c : (Fin n → ℝ) → ℝ} (m : ℕ)
    (hJ : ∀ i j : Fin n, ContinuousOn (fun x ↦ J x i j) U)
    (hp : ∀ i : Fin n, ContinuousOn (fun x ↦ p x i) U)
    (hg : ∀ j : Fin n, ContinuousOn (fun x ↦ g x j) U)
    (hc : ContinuousOn c U) :
    ContinuousOn (fun x ↦ rowDecompDetQuotient (J x) (p x) (g x) (c x) m) U := by
  simp only [rowDecompDetQuotient_def]
  refine (hc.mul (continuousOn_matrix_det fun i j ↦ ?_)).add
    (continuousOn_sum_finset _ fun k _ ↦ continuousOn_matrix_det fun i j ↦ ?_)
  · by_cases hi : i.1 < m
    · simp only [Matrix.of_apply, hi, ↓reduceIte]; exact continuousOn_const
    · simp only [Matrix.of_apply, hi, ↓reduceIte]; exact hJ i j
  · by_cases hik : i = k
    · subst hik; simp only [Matrix.of_apply, ↓reduceIte]; exact (hp i).mul (hg j)
    · by_cases hi : i.1 < m
      · simp only [Matrix.of_apply, hik, hi, ↓reduceIte]; exact continuousOn_const
      · simp only [Matrix.of_apply, hik, hi, ↓reduceIte]; exact hJ i j

private lemma hasFDerivAt_affineMap (G : Matrix (Fin n) (Fin n) ℝ) (rExt : Fin n → ℝ)
    (y : Fin n → ℝ) :
    HasFDerivAt (fun w : Fin n → ℝ ↦ G *ᵥ w + rExt) (Matrix.toLin' G).toContinuousLinearMap y := by
  have hlin : HasFDerivAt (fun w : Fin n → ℝ ↦ (Matrix.toLin' G).toContinuousLinearMap w)
      (Matrix.toLin' G).toContinuousLinearMap y :=
    (Matrix.toLin' G).toContinuousLinearMap.hasFDerivAt
  simpa [Matrix.toLin'_apply] using hlin.add_const rExt

private lemma hasFDerivAt_affineMapInv (G : Matrix (Fin n) (Fin n) ℝ) (rExt : Fin n → ℝ)
    (z : Fin n → ℝ) :
    HasFDerivAt (fun w : Fin n → ℝ ↦ G⁻¹ *ᵥ (w - rExt))
      (Matrix.toLin' G⁻¹).toContinuousLinearMap z := by
  have hsub : HasFDerivAt (fun w : Fin n → ℝ ↦ w - rExt)
      (ContinuousLinearMap.id ℝ (Fin n → ℝ)) z :=
    (hasFDerivAt_id z).sub_const rExt
  have hlin :
      HasFDerivAt (fun w : Fin n → ℝ ↦ (Matrix.toLin' G⁻¹).toContinuousLinearMap (w - rExt))
        ((Matrix.toLin' G⁻¹).toContinuousLinearMap.comp (ContinuousLinearMap.id ℝ (Fin n → ℝ)))
        z :=
    (Matrix.toLin' G⁻¹).toContinuousLinearMap.hasFDerivAt.comp z hsub
  simpa [Matrix.toLin'_apply] using hlin

private lemma det_fderiv_affine_conj {G : Matrix (Fin n) (Fin n) ℝ} (hG_unit : IsUnit G.det)
    (rExt : Fin n → ℝ) {φ : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hφ : DifferentiableAt ℝ φ x) :
    let ψ : (Fin n → ℝ) → (Fin n → ℝ) := fun y ↦ G *ᵥ y + rExt
    let ψInv : (Fin n → ℝ) → (Fin n → ℝ) := fun z ↦ G⁻¹ *ᵥ (z - rExt)
    (LinearMap.toMatrix' (fderiv ℝ (fun z ↦ ψ (φ (ψInv z))) (ψ x)).toLinearMap).det =
      (LinearMap.toMatrix' (fderiv ℝ φ x).toLinearMap).det := by
  intro ψ ψInv
  have hψInv_ψ : ψInv (ψ x) = x := by
    simp only [ψ, ψInv, add_sub_cancel_right, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul G hG_unit, Matrix.one_mulVec]
  have hchain : fderiv ℝ (fun z ↦ ψ (φ (ψInv z))) (ψ x) =
      ((Matrix.toLin' G).toContinuousLinearMap.comp (fderiv ℝ φ x)).comp
        (Matrix.toLin' G⁻¹).toContinuousLinearMap := by
    have h1 : HasFDerivAt ψInv (Matrix.toLin' G⁻¹).toContinuousLinearMap (ψ x) :=
      hasFDerivAt_affineMapInv G rExt (ψ x)
    have h2 : HasFDerivAt φ (fderiv ℝ φ x) (ψInv (ψ x)) := by
      rw [hψInv_ψ]; exact hφ.hasFDerivAt
    have h3 : HasFDerivAt ψ (Matrix.toLin' G).toContinuousLinearMap (φ (ψInv (ψ x))) :=
      hasFDerivAt_affineMap G rExt _
    exact (h3.comp (ψ x) (h2.comp (ψ x) h1)).fderiv
  have hmat : LinearMap.toMatrix' (fderiv ℝ (fun z ↦ ψ (φ (ψInv z))) (ψ x)).toLinearMap =
      G * LinearMap.toMatrix' (fderiv ℝ φ x).toLinearMap * G⁻¹ := by
    ext i j
    rw [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, hchain]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mul_apply,
      Matrix.mulVec, dotProduct]
    have hcol : G⁻¹ *ᵥ Pi.single j (1 : ℝ) =
        ∑ k : Fin n, G⁻¹ k j • Pi.single (M := fun _ ↦ ℝ) k 1 := by
      ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hcol, map_sum]
    simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
    mul_comm G.det, mul_assoc, Ring.mul_inverse_cancel _ hG_unit, mul_one]

/-- **Global `C¹` Coordinate-Plane Jacobian Divisibility**: on any open set `U ⊆ Fin n → ℝ`, if
`φ` and `cTilde` are `C¹` on `U` and `φ y i = cTilde y * y i` for all `y ∈ U` and `i.1 < m`
(`2 ≤ m ≤ n`), then there exists a single continuous quotient `M : (Fin n → ℝ) → ℝ` on `U` such
that `(LinearMap.toMatrix' (fderiv ℝ φ x).toLinearMap).det = cTilde x ^ (m - 1) * M x` for all
`x ∈ U`. -/
theorem det_fderiv_dvd_of_coord_discreteSecondIntegral_contDiffOn
    {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} {cTilde : (Fin n → ℝ) → ℝ}
    (hφ : ContDiffOn ℝ 1 φ U) (hc : ContDiffOn ℝ 1 cTilde U)
    {m : ℕ} (hm : m ≤ n) (hm2 : 2 ≤ m)
    (hcoord : ∀ y ∈ U, ∀ i : Fin n, i.1 < m → φ y i = cTilde y * y i) :
    ∃ M : (Fin n → ℝ) → ℝ, ContinuousOn M U ∧
      ∀ x ∈ U, (LinearMap.toMatrix' (fderiv ℝ φ x).toLinearMap).det = cTilde x ^ (m - 1) * M x := by
  let J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
    fun x ↦ LinearMap.toMatrix' (fderiv ℝ φ x).toLinearMap
  let g : (Fin n → ℝ) → Fin n → ℝ := fun x j ↦ fderiv ℝ cTilde x (Pi.single j 1)
  refine ⟨fun x ↦ rowDecompDetQuotient (J x) x (g x) (cTilde x) m, ?_, ?_⟩
  · have hJ_cont : ∀ i j : Fin n, ContinuousOn (fun x ↦ J x i j) U := fun i j ↦ by
      have hfd : ContinuousOn (fderiv ℝ φ) U := hφ.continuousOn_fderiv_of_isOpen hU le_rfl
      have h1 : ContinuousOn (fun x ↦ fderiv ℝ φ x (Pi.single j 1)) U :=
        (ContinuousLinearMap.apply ℝ (Fin n → ℝ) (Pi.single j 1)).continuous.comp_continuousOn hfd
      exact (continuous_apply i).comp_continuousOn h1
    have hg_cont : ∀ j : Fin n, ContinuousOn (fun x ↦ g x j) U := fun j ↦
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).continuous.comp_continuousOn
        (hc.continuousOn_fderiv_of_isOpen hU le_rfl)
    exact continuousOn_rowDecompDetQuotient m hJ_cont
      (fun i ↦ (continuous_apply i).continuousOn) hg_cont hc.continuousOn
  · intro x hx
    refine det_eq_mul_rowDecompDetQuotient (J x) x (g x) (cTilde x) hm hm2 fun i hi j ↦ ?_
    have hφx : DifferentiableAt ℝ φ x :=
      (hφ.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
    have hcx : DifferentiableAt ℝ cTilde x :=
      (hc.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
    dsimp only [J, g]
    rw [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
    have hcomp : HasFDerivAt (fun y : Fin n → ℝ ↦ φ y i)
        ((ContinuousLinearMap.proj i).comp (fderiv ℝ φ x)) x := by
      exact (ContinuousLinearMap.proj i).hasFDerivAt.comp x hφx.hasFDerivAt
    have hprod : HasFDerivAt (fun y : Fin n → ℝ ↦ cTilde y * y i)
        (cTilde x • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) +
          x i • fderiv ℝ cTilde x) x :=
      hcx.hasFDerivAt.fun_mul (hasFDerivAt_apply i x)
    have hev : (fun y : Fin n → ℝ ↦ φ y i) =ᶠ[nhds x] fun y ↦ cTilde y * y i :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, fun y hy ↦ hcoord y hy i hi⟩
    have hfderiv_eq := (hcomp.congr_of_eventuallyEq hev.symm).unique hprod
    have happly := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1)) hfderiv_eq
    simpa [Pi.single_apply, eq_comm, add_comm] using happly

/-- **Global `C¹` Coordinate-Free Jacobian Divisibility (``)**: on any open set
`U ⊆ Fin n → ℝ`, if `φ` and `cTilde` are `C¹` on `U` and `φ` possesses `m` (`2 ≤ m ≤ n`) linearly
independent affine discrete second integrals on `U` sharing `cTilde`, then there exists a single
continuous quotient `M : (Fin n → ℝ) → ℝ` on `U` such that
`(LinearMap.toMatrix' (fderiv ℝ φ x).toLinearMap).det = cTilde x ^ (m - 1) * M x` for all
`x ∈ U`. -/
theorem det_fderiv_dvd_of_linearIndependent_affine_discreteSecondIntegral_contDiffOn
    {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {m : ℕ} (hm : m ≤ n) (hm2 : 2 ≤ m)
    {p : Fin m → Fin n → ℝ} (hp_lin : LinearIndependent ℝ p) (r : Fin m → ℝ)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} {cTilde : (Fin n → ℝ) → ℝ}
    (hφ : ContDiffOn ℝ 1 φ U) (hc : ContDiffOn ℝ 1 cTilde U)
    (hdisc : ∀ k : Fin m, IsDiscreteSecondIntegralOn U φ (affineForm (p k) (r k)) cTilde) :
    ∃ M : (Fin n → ℝ) → ℝ, ContinuousOn M U ∧
      ∀ x ∈ U, (LinearMap.toMatrix' (fderiv ℝ φ x).toLinearMap).det = cTilde x ^ (m - 1) * M x := by
  obtain ⟨G, hG_unit, hG_prefix⟩ :=
    exists_matrix_prefix_of_linearIndependent hm (by omega) hp_lin
  let rExt : Fin n → ℝ := fun i ↦ if hi : i.1 < m then r ⟨i.1, hi⟩ else 0
  let ψ : (Fin n → ℝ) → (Fin n → ℝ) := fun y ↦ G *ᵥ y + rExt
  let ψInv : (Fin n → ℝ) → (Fin n → ℝ) := fun z ↦ G⁻¹ *ᵥ (z - rExt)
  have hψ_inv : ∀ z : Fin n → ℝ, ψ (ψInv z) = z := fun z ↦ by
    simp only [ψ, ψInv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hG_unit,
      Matrix.one_mulVec, sub_add_cancel]
  have hψInv_ψ : ∀ y : Fin n → ℝ, ψInv (ψ y) = y := fun y ↦ by
    simp only [ψ, ψInv, add_sub_cancel_right, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul G hG_unit, Matrix.one_mulVec]
  have hψ_cd : ContDiff ℝ 1 ψ := by
    have hlin : ContDiff ℝ 1 (fun w : Fin n → ℝ ↦ (Matrix.toLin' G).toContinuousLinearMap w) :=
      (Matrix.toLin' G).toContinuousLinearMap.contDiff
    simpa [ψ, Matrix.toLin'_apply] using hlin.add contDiff_const
  have hψInv_cd : ContDiff ℝ 1 ψInv := by
    have hlin : ContDiff ℝ 1
        (fun w : Fin n → ℝ ↦ (Matrix.toLin' G⁻¹).toContinuousLinearMap (w - rExt)) :=
      (Matrix.toLin' G⁻¹).toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
    simpa [ψInv, Matrix.toLin'_apply] using hlin
  let U' : Set (Fin n → ℝ) := ψInv ⁻¹' U
  have hU' : IsOpen U' := hU.preimage hψInv_cd.continuous
  let φ' : (Fin n → ℝ) → (Fin n → ℝ) := fun z ↦ ψ (φ (ψInv z))
  let cTilde' : (Fin n → ℝ) → ℝ := fun z ↦ cTilde (ψInv z)
  have hφ'_cd : ContDiffOn ℝ 1 φ' U' :=
    hψ_cd.contDiffOn.comp (hφ.comp hψInv_cd.contDiffOn (Set.mapsTo_preimage ψInv U))
      (Set.mapsTo_univ _ _)
  have hc'_cd : ContDiffOn ℝ 1 cTilde' U' :=
    hc.comp hψInv_cd.contDiffOn (Set.mapsTo_preimage ψInv U)
  have hφ'_coord : ∀ z ∈ U', ∀ i : Fin n, i.1 < m → φ' z i = cTilde' z * z i := by
    intro z hz i hi
    have hψ_i : ∀ y : Fin n → ℝ, ψ y i = affineForm (p ⟨i.1, hi⟩) (r ⟨i.1, hi⟩) y := fun y ↦ by
      simp only [ψ, Pi.add_apply, Matrix.mulVec, dotProduct, rExt, hi, ↓reduceDIte,
        affineForm_apply]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [congrFun (hG_prefix i hi) j]
    have hz_i : z i = affineForm (p ⟨i.1, hi⟩) (r ⟨i.1, hi⟩) (ψInv z) := by
      rw [← hψ_i (ψInv z), hψ_inv z]
    dsimp only [φ', cTilde']
    rw [hψ_i (φ (ψInv z)), hz_i]
    exact isDiscreteSecondIntegralOn_iff.mp (hdisc ⟨i.1, hi⟩) (ψInv z) hz
  obtain ⟨M', hM'_cont, hM'⟩ :=
    det_fderiv_dvd_of_coord_discreteSecondIntegral_contDiffOn hU' hφ'_cd hc'_cd hm hm2 hφ'_coord
  refine ⟨fun x ↦ M' (ψ x), hM'_cont.comp hψ_cd.continuous.continuousOn
    (fun x hx ↦ by simpa [U', hψInv_ψ] using hx), fun x hx ↦ ?_⟩
  have hψx : ψ x ∈ U' := by simpa [U', hψInv_ψ] using hx
  have hMx := hM' (ψ x) hψx
  have hc'_val : cTilde' (ψ x) = cTilde x := by simp [cTilde', hψInv_ψ]
  rw [hc'_val] at hMx
  have hφx : DifferentiableAt ℝ φ x :=
    (hφ.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
  exact (det_fderiv_affine_conj hG_unit rExt hφx) ▸ hMx

/-- **Coordinate-Plane Pointwise Jacobian Factorization**: if `φ : (Fin n → ℝ) → (Fin n → ℝ)` and
`cTilde : (Fin n → ℝ) → ℝ` are differentiable at `x`, and `φ y i = cTilde y * y i` for the first
`m` coordinates (`2 ≤ m ≤ n`), then `cTilde x ^ (m - 1)` divides
`(LinearMap.toMatrix' (fderiv ℝ φ x).toLinearMap).det` with explicit quotient
`rowDecompDetQuotient`. -/
theorem det_fderiv_dvd_of_coord_discreteSecondIntegral
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} {cTilde : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hc : DifferentiableAt ℝ cTilde x)
    {m : ℕ} (hm : m ≤ n) (hm2 : 2 ≤ m)
    (hcoord : ∀ (y : Fin n → ℝ) (i : Fin n), i.1 < m → φ y i = cTilde y * y i) :
    ∃ M : ℝ, (LinearMap.toMatrix' (fderiv ℝ φ x).toLinearMap).det = cTilde x ^ (m - 1) * M := by
  refine det_dvd_of_row_decomp_ring (LinearMap.toMatrix' (fderiv ℝ φ x).toLinearMap) x
    (fun j : Fin n ↦ fderiv ℝ cTilde x (Pi.single j 1)) (cTilde x) hm hm2 fun i hi j ↦ ?_
  rw [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
  have hcomp : HasFDerivAt (fun y : Fin n → ℝ ↦ φ y i)
      ((ContinuousLinearMap.proj i).comp (fderiv ℝ φ x)) x := by
    exact (ContinuousLinearMap.proj i).hasFDerivAt.comp x hφ.hasFDerivAt
  have hprod : HasFDerivAt (fun y : Fin n → ℝ ↦ cTilde y * y i)
      (cTilde x • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) +
        x i • fderiv ℝ cTilde x) x :=
    hc.hasFDerivAt.fun_mul (hasFDerivAt_apply i x)
  have heq_fn : (fun y : Fin n → ℝ ↦ φ y i) = fun y ↦ cTilde y * y i :=
    funext fun y ↦ hcoord y i hi
  rw [heq_fn] at hcomp
  have hfderiv_eq := hcomp.unique hprod
  have happly := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1)) hfderiv_eq
  simpa [Pi.single_apply, eq_comm, add_comm] using happly

/-- Two-coordinate specialization (`m = 2`) of `det_fderiv_dvd_of_coord_discreteSecondIntegral`:
if `φ y ⟨0, _⟩ = cTilde y * y ⟨0, _⟩` and `φ y ⟨1, _⟩ = cTilde y * y ⟨1, _⟩`, then `cTilde x`
factors out of the Jacobian determinant of `φ` at `x`. -/
theorem det_fderiv_dvd_of_two_coord_discreteSecondIntegral (hn : 2 ≤ n)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} {cTilde : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hc : DifferentiableAt ℝ cTilde x)
    (h0 : ∀ y : Fin n → ℝ, φ y ⟨0, by omega⟩ = cTilde y * y ⟨0, by omega⟩)
    (h1 : ∀ y : Fin n → ℝ, φ y ⟨1, by omega⟩ = cTilde y * y ⟨1, by omega⟩) :
    ∃ M : ℝ, (LinearMap.toMatrix' (fderiv ℝ φ x).toLinearMap).det = cTilde x * M := by
  have hres := det_fderiv_dvd_of_coord_discreteSecondIntegral hφ hc hn le_rfl fun y i hi ↦ by
    interval_cases hi' : i.1
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi'; rw [hi0]; exact h0 y
    · have hi1 : i = ⟨1, by omega⟩ := Fin.ext hi'; rw [hi1]; exact h1 y
  simpa using hres

/-- **Coordinate-Free Pointwise Jacobian Factorization**: if `φ : (Fin n → ℝ) → Fin n → ℝ`
possesses `m` (`2 ≤ m ≤ n`) linearly independent affine discrete second integrals
`affineForm (p k) (r k)` sharing the *same* differentiable discrete cofactor `cTilde`, then
`cTilde x ^ (m - 1)` factors out of `(LinearMap.toMatrix' (fderiv ℝ φ x).toLinearMap).det`. -/
theorem det_fderiv_dvd_of_linearIndependent_affine_discreteSecondIntegral
    {m : ℕ} (hm : m ≤ n) (hm2 : 2 ≤ m)
    {p : Fin m → Fin n → ℝ} (hp_lin : LinearIndependent ℝ p) (r : Fin m → ℝ)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} {cTilde : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hc : DifferentiableAt ℝ cTilde x)
    (hdisc : ∀ k : Fin m, IsDiscreteSecondIntegral φ (affineForm (p k) (r k)) cTilde) :
    ∃ M : ℝ, (LinearMap.toMatrix' (fderiv ℝ φ x).toLinearMap).det = cTilde x ^ (m - 1) * M := by
  obtain ⟨G, hG_unit, hG_prefix⟩ :=
    exists_matrix_prefix_of_linearIndependent hm (by omega) hp_lin
  let rExt : Fin n → ℝ := fun i ↦ if hi : i.1 < m then r ⟨i.1, hi⟩ else 0
  let ψ : (Fin n → ℝ) → (Fin n → ℝ) := fun y ↦ G *ᵥ y + rExt
  let ψInv : (Fin n → ℝ) → (Fin n → ℝ) := fun z ↦ G⁻¹ *ᵥ (z - rExt)
  have hψ_inv : ∀ z : Fin n → ℝ, ψ (ψInv z) = z := fun z ↦ by
    simp only [ψ, ψInv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hG_unit,
      Matrix.one_mulVec, sub_add_cancel]
  have hψInv_ψ : ∀ y : Fin n → ℝ, ψInv (ψ y) = y := fun y ↦ by
    simp only [ψ, ψInv, add_sub_cancel_right, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul G hG_unit, Matrix.one_mulVec]
  let φ' : (Fin n → ℝ) → (Fin n → ℝ) := fun z ↦ ψ (φ (ψInv z))
  let cTilde' : (Fin n → ℝ) → ℝ := fun z ↦ cTilde (ψInv z)
  have hφ'_diff : DifferentiableAt ℝ φ' (ψ x) := by
    have h1 : DifferentiableAt ℝ ψInv (ψ x) :=
      (hasFDerivAt_affineMapInv G rExt (ψ x)).differentiableAt
    have h2 : DifferentiableAt ℝ φ (ψInv (ψ x)) := by rwa [hψInv_ψ]
    have h3 : DifferentiableAt ℝ ψ (φ (ψInv (ψ x))) :=
      (hasFDerivAt_affineMap G rExt _).differentiableAt
    exact h3.comp (ψ x) (h2.comp (ψ x) h1)
  have hc'_diff : DifferentiableAt ℝ cTilde' (ψ x) := by
    have h1 : DifferentiableAt ℝ ψInv (ψ x) :=
      (hasFDerivAt_affineMapInv G rExt (ψ x)).differentiableAt
    have h2 : DifferentiableAt ℝ cTilde (ψInv (ψ x)) := by rwa [hψInv_ψ]
    exact h2.comp (ψ x) h1
  have hφ'_coord : ∀ (z : Fin n → ℝ) (i : Fin n), i.1 < m → φ' z i = cTilde' z * z i := by
    intro z i hi
    have hψ_i : ∀ y : Fin n → ℝ, ψ y i = affineForm (p ⟨i.1, hi⟩) (r ⟨i.1, hi⟩) y := fun y ↦ by
      simp only [ψ, Pi.add_apply, Matrix.mulVec, dotProduct, rExt, hi, ↓reduceDIte,
        affineForm_apply]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [congrFun (hG_prefix i hi) j]
    have hz_i : z i = affineForm (p ⟨i.1, hi⟩) (r ⟨i.1, hi⟩) (ψInv z) := by
      rw [← hψ_i (ψInv z), hψ_inv z]
    dsimp only [φ', cTilde']
    rw [hψ_i (φ (ψInv z)), hz_i]
    exact isDiscreteSecondIntegral_iff.mp (hdisc ⟨i.1, hi⟩) (ψInv z)
  obtain ⟨M, hM⟩ :=
    det_fderiv_dvd_of_coord_discreteSecondIntegral hφ'_diff hc'_diff hm hm2 hφ'_coord
  have hc'_val : cTilde' (ψ x) = cTilde x := by simp [cTilde', hψInv_ψ]
  rw [hc'_val] at hM
  exact ⟨M, (det_fderiv_affine_conj hG_unit rExt hφ) ▸ hM⟩

end JacobianDeterminantDivisibility

end Papers.arxiv_2105_10929
