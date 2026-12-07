module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lianggui Feng and Kaiming Zhao,
   "A new method of finding all Roots of simple quaternionic polynomials", arXiv:1109.2503v2,
   https://arxiv.org/abs/1109.2503. Original paper copyright (c) 2011 Lianggui Feng and Kaiming
   Zhao, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_1109_2503.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Algebra.Polynomial

/-!
# Classification of All Roots of Simple Quaternionic Polynomials

This module formalizes Section 2 of Lianggui Feng and Kaiming Zhao, *A new method of finding all
Roots of simple quaternionic polynomials* (`arXiv:1109.2503v2`), establishing the complete
classification and explicit closed-form description of all isolated and spherical zeros of a
nonzero left-coefficient simple quaternionic polynomial $p \in \mathbb{H}[X]$:

1. **Matrix polynomial Euclidean division and Cayley–Hamilton necessity**:
   - The quotient matrix polynomial `matrixPolyQuot` satisfying $P(t) = Q(t)(t I_2 - Y)
     + P_l(Y)$ (`matrixPoly_eq_matrixPolyQuot_mul_add_evalMatrixPoly`).
   - Divisibility $\chi_Y \mid \tilde{p}$ over $\mathbb{C}[X]$ and Cayley–Hamilton annihilation
     $\tilde{p}(Y) = 0$ whenever $P_l(Y) = 0$
     (`charpoly_dvd_discriminantPoly_of_evalMatrixPoly_eq_zero`,
     `aeval_discriminantPoly_eq_zero_of_evalMatrixPoly_eq_zero`), together with
     quaternionic evaluation consequences and Ostrowski/Jordan necessity
     (`mem_zeroSet_imp_real_or_conjClass_root`).
2. **Factorization of the discriminant polynomial $\tilde{p}(t)$**:
   - Even multiplicity of every real root of $\tilde{p}$
     (`even_rootMultiplicity_realDiscriminantPoly`,
     `even_rootMultiplicity_discriminantPoly_coe_real`) and conjugate symmetry of
     complex root multiplicities (`rootMultiplicity_discriminantPoly_star`).
   - Explicit real/conjugate-pair factorization `IsDiscriminantFactorization`, degree
     and root-count bounds $\sum_i r_i + \sum_j m_j = \deg p$ and $s + k \leq \deg p$, and
     existence over $\mathbb{C}$ (`exists_isDiscriminantFactorization`).
3. **Case 1 & Case 2 linear system and two-branch isolated root formula**:
   - The $2 \times 2$ Case 2 linear system matrix `case2SystemMatrix`, its determinant
     $-\tilde{p}(\bar{\eta})$ (`det_case2SystemMatrix`), and equivalence with evaluation
     on $[\eta]$ (`eval_conj_ofComplex_eq_zero_iff_case2System`).
   - The common-zero predicate `IsDerivedCommonZero` characterizing spherical classes
     $T_1$ (`isSphericalZero_of_isDerivedCommonZero`), and the two-branch closed-form
     isolated root formula `isolatedRootBranch1`, `isolatedRootBranch2`,
     `isolatedRootFormula` for $T_2$ with uniqueness
     (`eq_of_mem_conjClass_of_eval_eq_zero`) and branch coincidence
     (`isolatedRootBranch1_eq_isolatedRootBranch2`).
4. **Main classification theorem (Theorem 1)**:
   - Indexed factorization decomposition of `zeroSet p`, `isolatedZeroSet p`, and
     `sphericalZeroSet p` with pairwise disjointness and injectivity
     (`theorem1_zeroSet_of_isDiscriminantFactorization`,
     `theorem1_disjoint_and_injective_of_isDiscriminantFactorization`,
     `theorem1_sphericalAndIsolatedZeroSet_of_isDiscriminantFactorization`), canonical
     choice-free formulas (`zeroSet_eq_realRoots_union_isolated_union_spherical`,
     `isolatedZeroSet_and_sphericalZeroSet_eq_canonical`), and normalized Equation (2.2)
     specialization (`theorem1_normalized_const`).

## Main declarations

* `matrixPolyQuot`, `matrixPoly_eq_matrixPolyQuot_mul_add_evalMatrixPoly`,
  `charpoly_dvd_discriminantPoly_of_evalMatrixPoly_eq_zero`,
  `aeval_discriminantPoly_eq_zero_of_evalMatrixPoly_eq_zero`,
  `mem_zeroSet_imp_real_or_conjClass_root`.
* `even_rootMultiplicity_realDiscriminantPoly`, `even_rootMultiplicity_discriminantPoly_coe_real`,
  `rootMultiplicity_discriminantPoly_star`, `IsDiscriminantFactorization`,
  `exists_isDiscriminantFactorization_pos_im`, `exists_isDiscriminantFactorization`.
* `case2SystemMatrix`, `det_case2SystemMatrix`, `eval_conj_ofComplex_eq_zero_iff_case2System`,
  `exists_norm_sq_add_eq_one_conj_ofComplex_eq`, `IsDerivedCommonZero`, `isolatedRootBranch1`,
  `isolatedRootBranch2`, `isolatedRootFormula`, `isSphericalZero_of_isDerivedCommonZero`,
  `eq_of_mem_conjClass_of_eval_eq_zero`, `isIsolatedZero_isolatedRootFormula`.
* `theorem1_zeroSet_of_isDiscriminantFactorization`,
  `theorem1_disjoint_and_injective_of_isDiscriminantFactorization`,
  `theorem1_isolatedZeroSet_of_isDiscriminantFactorization`,
  `theorem1_sphericalZeroSet_of_isDiscriminantFactorization`,
  `zeroSet_eq_realRoots_union_isolated_union_spherical`,
  `isolatedZeroSet_eq_realRoots_union_isolated`, `sphericalZeroSet_eq_iUnion_conjClass`,
  `theorem1_normalized_const`.

## Source correspondence

* Section 2 (Equations `(2.4)` and `(2.6)`): `matrixPolyQuot`,
  `matrixPoly_eq_matrixPolyQuot_mul_add_evalMatrixPoly`,
  `charpoly_dvd_discriminantPoly_of_evalMatrixPoly_eq_zero`,
  `aeval_discriminantPoly_eq_zero_of_evalMatrixPoly_eq_zero`,
  `mem_zeroSet_imp_real_or_conjClass_root`.
* Section 2 (Equation `(2.5)`): `even_rootMultiplicity_realDiscriminantPoly`,
  `rootMultiplicity_discriminantPoly_star`, `IsDiscriminantFactorization`,
  `exists_isDiscriminantFactorization`.
* Section 2 (Equations `(2.7)`–`(2.9)`, `(2.11)`, and `(2.12)`):
  `case2SystemMatrix`, `det_case2SystemMatrix`, `eval_conj_ofComplex_eq_zero_iff_case2System`,
  `IsDerivedCommonZero`, `isolatedRootBranch1`, `isolatedRootBranch2`, `isolatedRootFormula`.
* Section 2 (Theorem 1, Equations `(2.2)` and `(2.10)`):
  `theorem1_zeroSet_of_isDiscriminantFactorization`,
  `theorem1_disjoint_and_injective_of_isDiscriminantFactorization`,
  `theorem1_sphericalAndIsolatedZeroSet_of_isDiscriminantFactorization`,
  `zeroSet_eq_realRoots_union_isolated_union_spherical`, `theorem1_normalized_const`.
-/

public section

open scoped Quaternion Matrix Polynomial

namespace Papers.arxiv_1109_2503

open Quaternion

/-! ### 1. Matrix polynomial Euclidean division and Cayley–Hamilton necessity -/

private lemma geom_sum_mul_smul_one_sub {R : Type*} [CommRing R] (Y : Matrix (Fin 2) (Fin 2) R)
    (t : R) (k : ℕ) :
    (∑ j ∈ Finset.range k, t ^ j • Y ^ (k - 1 - j)) * (t • 1 - Y) = t ^ k • 1 - Y ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    have hsum : (∑ j ∈ Finset.range n, t ^ (j + 1) • Y ^ (n - (j + 1))) =
        t • ∑ j ∈ Finset.range n, t ^ j • Y ^ (n - 1 - j) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ', smul_smul]; congr 2; omega
    rw [pow_zero, one_smul, hsum, add_mul, smul_mul_assoc, ih, mul_sub, mul_smul_comm, mul_one,
      smul_sub, smul_smul, ← pow_succ', ← pow_succ]
    abel

/-- The quotient matrix polynomial
$Q(t) = \sum_{k} p_k^\sigma \sum_{j=0}^{k-1} t^j Y^{k-1-j} \in M_2(\mathbb{C})$ in the right
Euclidean division $P(t) = Q(t)(t I_2 - Y) + P_l(Y)$. -/
noncomputable def matrixPolyQuot (p : ℍ[ℝ][X]) (Y : Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  p.sum fun k q ↦ toComplexMatrix q * ∑ j ∈ Finset.range k, t ^ j • Y ^ (k - 1 - j)

/-- Defining formula for `matrixPolyQuot`. -/
theorem matrixPolyQuot_def (p : ℍ[ℝ][X]) (Y : Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ) :
    matrixPolyQuot p Y t =
      p.sum fun k q ↦ toComplexMatrix q * ∑ j ∈ Finset.range k, t ^ j • Y ^ (k - 1 - j) := (rfl)

@[simp, grind =] theorem matrixPolyQuot_zero (Y : Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ) :
    matrixPolyQuot 0 Y t = 0 := by simp [matrixPolyQuot_def]
@[simp, grind =] theorem matrixPolyQuot_monomial (n : ℕ) (q : ℍ[ℝ])
    (Y : Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ) :
    matrixPolyQuot (Polynomial.monomial n q) Y t =
      toComplexMatrix q * ∑ j ∈ Finset.range n, t ^ j • Y ^ (n - 1 - j) := by
  simp [matrixPolyQuot_def]
@[simp, grind =] theorem matrixPolyQuot_C (q : ℍ[ℝ]) (Y : Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ) :
    matrixPolyQuot (Polynomial.C q) Y t = 0 := by
  rw [← Polynomial.monomial_zero_left, matrixPolyQuot_monomial, Finset.range_zero,
    Finset.sum_empty, mul_zero]
@[simp, grind =] theorem matrixPolyQuot_X (Y : Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ) :
    matrixPolyQuot Polynomial.X Y t = 1 := by
  rw [← Polynomial.monomial_one_one_eq_X, matrixPolyQuot_monomial, map_one, one_mul,
    Finset.sum_range_one, pow_zero, Nat.sub_self, pow_zero, one_smul]
@[simp, grind =] theorem matrixPolyQuot_add (p₁ p₂ : ℍ[ℝ][X])
    (Y : Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ) :
    matrixPolyQuot (p₁ + p₂) Y t = matrixPolyQuot p₁ Y t + matrixPolyQuot p₂ Y t :=
  Polynomial.sum_add_index p₁ p₂ _ (fun _ ↦ by simp) fun _ _ _ ↦ by rw [map_add, add_mul]
@[simp, grind =] theorem matrixPolyQuot_neg (p : ℍ[ℝ][X])
    (Y : Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ) :
    matrixPolyQuot (-p) Y t = -matrixPolyQuot p Y t :=
  eq_neg_iff_add_eq_zero.mpr (by rw [← matrixPolyQuot_add, neg_add_cancel, matrixPolyQuot_zero])
@[simp, grind =] theorem matrixPolyQuot_sub (p₁ p₂ : ℍ[ℝ][X])
    (Y : Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ) :
    matrixPolyQuot (p₁ - p₂) Y t = matrixPolyQuot p₁ Y t - matrixPolyQuot p₂ Y t := by
  rw [sub_eq_add_neg, matrixPolyQuot_add, matrixPolyQuot_neg, sub_eq_add_neg]
@[simp, grind =] theorem matrixPolyQuot_C_mul (c : ℍ[ℝ]) (p : ℍ[ℝ][X])
    (Y : Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ) :
    matrixPolyQuot (Polynomial.C c * p) Y t = toComplexMatrix c * matrixPolyQuot p Y t := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [mul_add, matrixPolyQuot_add, matrixPolyQuot_add, ih₁, ih₂, mul_add]
  | monomial n q =>
    rw [Polynomial.C_mul_monomial, matrixPolyQuot_monomial, matrixPolyQuot_monomial, map_mul,
      mul_assoc]

/-- **Right Euclidean division of the complex matrix polynomial $P(t)$**: for every simple
quaternionic polynomial $p \in \mathbb{H}[X]$, $Y \in M_2(\mathbb{C})$, and $t \in \mathbb{C}$,
$P(t) = Q(t)(t I_2 - Y) + P_l(Y)$. -/
theorem matrixPoly_eq_matrixPolyQuot_mul_add_evalMatrixPoly (p : ℍ[ℝ][X])
    (Y : Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ) :
    matrixPoly p t = matrixPolyQuot p Y t * (t • 1 - Y) + evalMatrixPoly p Y := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [matrixPoly_add, matrixPolyQuot_add, evalMatrixPoly_add, add_mul, ih₁, ih₂]; abel
  | monomial n q =>
    rw [matrixPoly_monomial, matrixPolyQuot_monomial, evalMatrixPoly_monomial, mul_assoc,
      geom_sum_mul_smul_one_sub, mul_sub, mul_smul_comm, mul_one, sub_add_cancel]

/-- Whenever $P_l(Y) = 0$, $\tilde{p}(t) = \chi_Y(t) \det Q(t)$ for all $t \in \mathbb{C}$. -/
theorem eval_discriminantPoly_eq_eval_charpoly_mul_det_matrixPolyQuot {p : ℍ[ℝ][X]}
    {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : evalMatrixPoly p Y = 0) (t : ℂ) :
    (discriminantPoly p).eval t = Y.charpoly.eval t * (matrixPolyQuot p Y t).det := by
  have hdiv := matrixPoly_eq_matrixPolyQuot_mul_add_evalMatrixPoly p Y t
  rw [hY, add_zero] at hdiv
  have hchar : Y.charpoly.eval t = (t • 1 - Y).det := by
    rw [Matrix.eval_charpoly]; congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
  rw [← det_matrixPoly, hdiv, Matrix.det_mul, hchar, mul_comm]

/-- If $P_l(Y) = 0$ and $\det(Y - t I_2) = 0$, then $\tilde{p}(t) = 0$. -/
theorem eval_discriminantPoly_eq_zero_of_evalMatrixPoly_eq_zero {p : ℍ[ℝ][X]}
    {Y : Matrix (Fin 2) (Fin 2) ℂ} {t : ℂ} (hY : evalMatrixPoly p Y = 0)
    (ht : (Y - t • 1).det = 0) : (discriminantPoly p).eval t = 0 := by
  have hdiv := matrixPoly_eq_matrixPolyQuot_mul_add_evalMatrixPoly p Y t
  rw [hY, add_zero] at hdiv
  have ht' : (t • 1 - Y).det = 0 := by
    rw [show t • 1 - Y = -(Y - t • 1) by abel, Matrix.det_neg, Fintype.card_fin, ht, mul_zero]
  rw [← det_matrixPoly, hdiv, Matrix.det_mul, ht', mul_zero]

/-- If $P_l(Y) = 0$, every root of the characteristic polynomial $\chi_Y$ is a root of
`discriminantPoly p`. -/
theorem isRoot_discriminantPoly_of_evalMatrixPoly_eq_zero {p : ℍ[ℝ][X]}
    {Y : Matrix (Fin 2) (Fin 2) ℂ} {t : ℂ} (hY : evalMatrixPoly p Y = 0)
    (ht : Y.charpoly.IsRoot t) : (discriminantPoly p).eval t = 0 := by
  rw [eval_discriminantPoly_eq_eval_charpoly_mul_det_matrixPolyQuot hY, ht.eq_zero, zero_mul]

private noncomputable def polyMatrixLift (p : ℍ[ℝ][X]) : Matrix (Fin 2) (Fin 2) ℂ[X] :=
  p.sum fun k q ↦ (Polynomial.C : ℂ →+* ℂ[X]).mapMatrix (toComplexMatrix q) *
    ((Polynomial.X : ℂ[X]) • (1 : Matrix (Fin 2) (Fin 2) ℂ[X])) ^ k

private noncomputable def polyMatrixQuotLift (p : ℍ[ℝ][X]) (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ[X] :=
  p.sum fun k q ↦ (Polynomial.C : ℂ →+* ℂ[X]).mapMatrix (toComplexMatrix q) *
    ∑ j ∈ Finset.range k,
      (Polynomial.X : ℂ[X]) ^ j • ((Polynomial.C : ℂ →+* ℂ[X]).mapMatrix Y) ^ (k - 1 - j)

private lemma polyMatrixLift_sum_add (p₁ p₂ : ℍ[ℝ][X])
    (f : ℕ → ℍ[ℝ] → Matrix (Fin 2) (Fin 2) ℂ[X]) (hf0 : ∀ n, f n 0 = 0)
    (hfadd : ∀ n a b, f n (a + b) = f n a + f n b) :
    (p₁ + p₂).sum f = p₁.sum f + p₂.sum f :=
  Polynomial.sum_add_index p₁ p₂ _ hf0 fun _ _ _ ↦ hfadd _ _ _

private lemma polyMatrixLift_eq_derived (p : ℍ[ℝ][X]) :
    polyMatrixLift p =
      Matrix.of ![![derivedFst p, derivedSnd p], ![-derivedSndConj p, derivedFstConj p]] := by
  unfold polyMatrixLift
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [polyMatrixLift_sum_add p₁ p₂ _ (fun _ ↦ by simp)
      fun _ _ _ ↦ by rw [map_add, map_add, add_mul], ih₁, ih₂]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [derivedFstConj_def, derivedSndConj_def]
    abel
  | monomial n q =>
    simp only [Polynomial.sum_monomial_index, map_zero, zero_mul]
    rw [toComplexMatrix_eq_matrix_cFst_cSnd, smul_pow, one_pow, mul_smul_comm, mul_one]
    ext i j k
    fin_cases i <;> fin_cases j <;> by_cases h : k = n <;>
      simp [derivedFstConj_def, derivedSndConj_def, Polynomial.coeff_monomial, h]

private lemma det_polyMatrixLift (p : ℍ[ℝ][X]) :
    (polyMatrixLift p).det = discriminantPoly p := by
  rw [polyMatrixLift_eq_derived, Matrix.det_fin_two_of, discriminantPoly_def]
  ring

private lemma polyMatrixLift_eq_quot_mul_charmatrix_add (p : ℍ[ℝ][X])
    (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    polyMatrixLift p =
      polyMatrixQuotLift p Y * Y.charmatrix +
        (Polynomial.C : ℂ →+* ℂ[X]).mapMatrix (evalMatrixPoly p Y) := by
  have hchar : Y.charmatrix =
      (Polynomial.X : ℂ[X]) • 1 - (Polynomial.C : ℂ →+* ℂ[X]).mapMatrix Y := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]
  rw [hchar]
  unfold polyMatrixLift polyMatrixQuotLift
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [polyMatrixLift_sum_add p₁ p₂ _ (fun _ ↦ by simp)
        fun _ _ _ ↦ by rw [map_add, map_add, add_mul],
      polyMatrixLift_sum_add p₁ p₂ _ (fun _ ↦ by simp)
        fun _ _ _ ↦ by rw [map_add, map_add, add_mul],
      evalMatrixPoly_add, map_add, add_mul, ih₁, ih₂]
    abel
  | monomial n q =>
    simp only [Polynomial.sum_monomial_index, map_zero, zero_mul]
    rw [evalMatrixPoly_monomial, map_mul, map_pow, mul_assoc, geom_sum_mul_smul_one_sub, mul_sub,
      smul_pow, one_pow, sub_add_cancel]

/-- **Characteristic-polynomial divisibility**: for any $Y \in M_2(\mathbb{C})$ solving
$P_l(Y) = 0$, the characteristic polynomial $\chi_Y \in \mathbb{C}[X]$ divides
`discriminantPoly p`. -/
theorem charpoly_dvd_discriminantPoly_of_evalMatrixPoly_eq_zero {p : ℍ[ℝ][X]}
    {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : evalMatrixPoly p Y = 0) :
    Y.charpoly ∣ discriminantPoly p := by
  refine ⟨(polyMatrixQuotLift p Y).det, ?_⟩
  have hlift := polyMatrixLift_eq_quot_mul_charmatrix_add p Y
  rw [hY, map_zero, add_zero] at hlift
  rw [← det_polyMatrixLift, hlift, Matrix.det_mul, Matrix.charpoly, mul_comm]

/-- **Cayley–Hamilton annihilation**: every matrix solution $Y \in M_2(\mathbb{C})$ of
$P_l(Y) = 0$ satisfies $\tilde{p}(Y) = 0$. -/
theorem aeval_discriminantPoly_eq_zero_of_evalMatrixPoly_eq_zero {p : ℍ[ℝ][X]}
    {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : evalMatrixPoly p Y = 0) :
    Polynomial.aeval Y (discriminantPoly p) = 0 := by
  obtain ⟨g, hg⟩ := charpoly_dvd_discriminantPoly_of_evalMatrixPoly_eq_zero hY
  rw [hg, map_mul, Matrix.aeval_self_charpoly, zero_mul]

/-- For every quaternionic root $x \in \mathbb{H}$ of $p \in \mathbb{H}[X]$, the characteristic
polynomial of $x^\sigma$ divides `discriminantPoly p`. -/
theorem charpoly_toComplexMatrix_dvd_discriminantPoly_of_eval_eq_zero {p : ℍ[ℝ][X]} {x : ℍ[ℝ]}
    (hx : p.eval x = 0) : (toComplexMatrix x).charpoly ∣ discriminantPoly p :=
  charpoly_dvd_discriminantPoly_of_evalMatrixPoly_eq_zero
    (evalMatrixPoly_toComplexMatrix_eq_zero_iff.mpr hx)

/-- Every quaternionic root $x \in \mathbb{H}$ of $p \in \mathbb{H}[X]$ is annihilated by the real
discriminant polynomial `realDiscriminantPoly p`. -/
theorem aeval_realDiscriminantPoly_eq_zero_of_eval_eq_zero {p : ℍ[ℝ][X]} {x : ℍ[ℝ]}
    (hx : p.eval x = 0) : Polynomial.aeval x (realDiscriminantPoly p) = 0 := by
  apply toComplexMatrix_injective
  rw [map_zero]
  have hmap :
      toComplexMatrix (Polynomial.aeval x (realDiscriminantPoly p)) =
        Polynomial.aeval (toComplexMatrix x) (discriminantPoly p) := by
    rw [← map_realDiscriminantPoly, Polynomial.aeval_map_algebraMap]
    exact (Polynomial.aeval_algHom_apply toComplexMatrix.toAlgHom x (realDiscriminantPoly p)).symm
  rw [hmap]
  exact aeval_discriminantPoly_eq_zero_of_evalMatrixPoly_eq_zero
    (evalMatrixPoly_toComplexMatrix_eq_zero_iff.mpr hx)

private lemma normSq_eq_re_sq_add_norm_im_sq (x : ℍ[ℝ]) :
    normSq x = x.re ^ 2 + ‖x.im‖ ^ 2 := by
  have hcross : ((x.re : ℍ[ℝ]) * star x.im).re = 0 := by simp [coe_mul_eq_smul]
  calc normSq x = normSq ((x.re : ℍ[ℝ]) + x.im) := by rw [re_add_im]
    _ = x.re ^ 2 + ‖x.im‖ ^ 2 := by
        rw [normSq_add, normSq_coe, normSq_eq_norm_mul_self, sq ‖x.im‖, hcross, mul_zero,
          add_zero]

private lemma charpoly_toComplexMatrix (x : ℍ[ℝ]) :
    (toComplexMatrix x).charpoly =
      Polynomial.X ^ 2 - Polynomial.C ((2 * x.re : ℝ) : ℂ) * Polynomial.X +
        Polynomial.C ((normSq x : ℝ) : ℂ) := by
  rw [Matrix.charpoly_fin_two, trace_toComplexMatrix, det_toComplexMatrix]

/-- Conjugate-linear factorization of $\chi_{x^\sigma}(X)$ over $\mathbb{C}$ with $\eta =
\mathrm{Re}(x) + \|\mathrm{Im}(x)\| i$. -/
theorem charpoly_toComplexMatrix_eq_mul (x : ℍ[ℝ]) :
    (toComplexMatrix x).charpoly =
      (Polynomial.X - Polynomial.C (⟨x.re, ‖x.im‖⟩ : ℂ)) *
        (Polynomial.X - Polynomial.C (star (⟨x.re, ‖x.im‖⟩ : ℂ))) := by
  have hadd : ((2 * x.re : ℝ) : ℂ) = (⟨x.re, ‖x.im‖⟩ : ℂ) + star (⟨x.re, ‖x.im‖⟩ : ℂ) := by
    apply Complex.ext <;> simp; ring
  have hmul : ((normSq x : ℝ) : ℂ) = (⟨x.re, ‖x.im‖⟩ : ℂ) * star (⟨x.re, ‖x.im‖⟩ : ℂ) := by
    rw [normSq_eq_re_sq_add_norm_im_sq]; apply Complex.ext <;> simp [pow_two]; ring
  rw [charpoly_toComplexMatrix, hadd, hmul, map_add, map_mul]; ring

/-- **Eigenvalue and conjugacy necessity for quaternionic roots**: if $p(x) = 0$, then either
$x \in \mathbb{R}$ with $\tilde{p}(\mathrm{Re}\,x) = 0$ and $x = \mathrm{Re}(x)$, or $x \notin
\mathbb{R}$ and $\eta = \mathrm{Re}(x) + \|\mathrm{Im}(x)\| i \in \mathbb{C}$ satisfies
$\mathrm{Im}(\eta) > 0$, $x \in [\eta]$, $\tilde{p}(\eta) = 0$, and $\tilde{p}(\bar{\eta}) = 0$. -/
theorem mem_zeroSet_imp_real_or_conjClass_root {p : ℍ[ℝ][X]} {x : ℍ[ℝ]} (hx : p.eval x = 0) :
    (x ∈ Set.range (algebraMap ℝ ℍ[ℝ]) ∧
      (realDiscriminantPoly p).eval x.re = 0 ∧ x = (x.re : ℍ[ℝ])) ∨
    (x ∉ Set.range (algebraMap ℝ ℍ[ℝ]) ∧
      let η : ℂ := ⟨x.re, ‖x.im‖⟩
      0 < η.im ∧ x ∈ conjClass (ofComplex η) ∧
        (discriminantPoly p).eval η = 0 ∧ (discriminantPoly p).eval (star η) = 0) := by
  by_cases hreal : x ∈ Set.range (algebraMap ℝ ℍ[ℝ])
  · have hxe : x = (x.re : ℍ[ℝ]) := mem_range_algebraMap_iff_eq_coe_re.mp hreal
    exact Or.inl ⟨hreal, eval_realDiscriminantPoly_eq_zero_iff.mpr (hxe ▸ hx), hxe⟩
  · let η : ℂ := ⟨x.re, ‖x.im‖⟩
    have hηpos : 0 < η.im := norm_pos_iff.mpr (mt mem_range_algebraMap_iff_im_eq_zero.mpr hreal)
    have hconj : x ∈ conjClass (ofComplex η) := by
      rw [mem_conjClass_iff_re_eq_and_normSq_eq, normSq_eq_re_sq_add_norm_im_sq]
      exact ⟨rfl, by simp [η, normSq_def', pow_two]⟩
    obtain ⟨g, hg⟩ := charpoly_toComplexMatrix_dvd_discriminantPoly_of_eval_eq_zero hx
    rw [charpoly_toComplexMatrix_eq_mul] at hg
    have hroot : (discriminantPoly p).eval η = 0 := by rw [hg]; simp [η]
    exact Or.inr ⟨hreal, hηpos, hconj, hroot, eval_discriminantPoly_star_eq_zero_iff.mpr hroot⟩

/-! ### 2. Factorization of `discriminantPoly p` with even real multiplicities -/

/-- Every real number $\xi \in \mathbb{R}$ has **even** root multiplicity in
`realDiscriminantPoly p` for any nonzero $p \in \mathbb{H}[X]$. -/
theorem even_rootMultiplicity_realDiscriminantPoly {p : ℍ[ℝ][X]} (hp : p ≠ 0) (ξ : ℝ) :
    Even ((realDiscriminantPoly p).rootMultiplicity ξ) := by
  let q : ℝ[X] := realDiscriminantPoly p
  have hq : q ≠ 0 := realDiscriminantPoly_ne_zero hp
  let m : ℕ := q.rootMultiplicity ξ
  obtain ⟨r, hqr, hndvd⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq ξ
  have hrξ : r.eval ξ ≠ 0 := by rwa [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def] at hndvd
  by_contra hnot_even
  have hm : Odd m := Nat.not_even_iff_odd.mp hnot_even
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (r.continuous.continuousAt (x := ξ))
    (|r.eval ξ| / 2) (half_pos (abs_pos.mpr hrξ))
  let δ' : ℝ := δ / 2
  have hδ' : 0 < δ' := half_pos hδ
  have hδ'_lt : δ' < δ := half_lt_self hδ
  have hc₁ : |r.eval (ξ + δ') - r.eval ξ| < |r.eval ξ| / 2 := by
    simpa [Real.dist_eq] using hcont (by rwa [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ'])
  have hc₂ : |r.eval (ξ - δ') - r.eval ξ| < |r.eval ξ| / 2 := by
    simpa [Real.dist_eq] using
      hcont (by rwa [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ'])
  have hprod_r : 0 < r.eval (ξ + δ') * r.eval (ξ - δ') := by
    rcases lt_or_gt_of_ne hrξ with hlt | hgt
    · rw [abs_of_neg hlt] at hc₁ hc₂
      exact mul_pos_of_neg_of_neg (by linarith [(abs_lt.mp hc₁).2])
        (by linarith [(abs_lt.mp hc₂).2])
    · rw [abs_of_pos hgt] at hc₁ hc₂
      exact mul_pos (by linarith [(abs_lt.mp hc₁).1]) (by linarith [(abs_lt.mp hc₂).1])
  have hev_pos : q.eval (ξ + δ') = δ' ^ m * r.eval (ξ + δ') := by
    rw [congrArg (fun f : ℝ[X] ↦ f.eval (ξ + δ')) hqr]; simp [m]
  have hev_neg : q.eval (ξ - δ') = -(δ' ^ m * r.eval (ξ - δ')) := by
    rw [congrArg (fun f : ℝ[X] ↦ f.eval (ξ - δ')) hqr, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, show ξ - δ' - ξ = -δ' by ring]
    change (-δ') ^ m * r.eval (ξ - δ') = -(δ' ^ m * r.eval (ξ - δ'))
    rw [hm.neg_pow, neg_mul]
  have hnonneg : 0 ≤ q.eval (ξ + δ') * q.eval (ξ - δ') :=
    mul_nonneg (eval_realDiscriminantPoly_nonneg p _) (eval_realDiscriminantPoly_nonneg p _)
  have hstrict : q.eval (ξ + δ') * q.eval (ξ - δ') < 0 := by
    rw [show q.eval (ξ + δ') * q.eval (ξ - δ') =
        -(δ' ^ m * δ' ^ m * (r.eval (ξ + δ') * r.eval (ξ - δ'))) by rw [hev_pos, hev_neg]; ring]
    exact neg_neg_of_pos (mul_pos (mul_pos (pow_pos hδ' m) (pow_pos hδ' m)) hprod_r)
  linarith

/-- Coercion from $\mathbb{R}$ to $\mathbb{C}$ preserves root multiplicity in
`discriminantPoly p`. -/
@[simp, grind =] theorem rootMultiplicity_discriminantPoly_coe_real (p : ℍ[ℝ][X]) (ξ : ℝ) :
    (discriminantPoly p).rootMultiplicity (ξ : ℂ) =
      (realDiscriminantPoly p).rootMultiplicity ξ := by
  rw [← map_realDiscriminantPoly]
  exact (Polynomial.eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective ξ).symm

/-- Every embedded real number $\xi \in \mathbb{R} \subseteq \mathbb{C}$ has **even** root
multiplicity in `discriminantPoly p` for any nonzero $p \in \mathbb{H}[X]$. -/
theorem even_rootMultiplicity_discriminantPoly_coe_real {p : ℍ[ℝ][X]} (hp : p ≠ 0) (ξ : ℝ) :
    Even ((discriminantPoly p).rootMultiplicity (ξ : ℂ)) := by
  rw [rootMultiplicity_discriminantPoly_coe_real]
  exact even_rootMultiplicity_realDiscriminantPoly hp ξ

/-- Complex conjugation preserves root multiplicities of `discriminantPoly p`:
$\mathrm{mult}(\bar{z}, \tilde{p}) = \mathrm{mult}(z, \tilde{p})$ for all $z \in \mathbb{C}$. -/
@[grind =] theorem rootMultiplicity_discriminantPoly_star (p : ℍ[ℝ][X]) (z : ℂ) :
    (discriminantPoly p).rootMultiplicity (star z) = (discriminantPoly p).rootMultiplicity z := by
  have h := Polynomial.eq_rootMultiplicity_map (p := discriminantPoly p)
    (RingHom.injective (starRingEnd ℂ)) z
  have hmap : (discriminantPoly p).map (starRingEnd ℂ) = discriminantPoly p := by
    rw [← conjCoeffPoly_apply, conjCoeffPoly_discriminantPoly]
  rw [hmap, ← Complex.star_def] at h
  exact h.symm

/-- **Real/conjugate-pair factorization of `discriminantPoly p`**: expresses
$\tilde{p}(X) = \|p_n\|^2 \prod_{i=1}^s (X - \xi_i)^{2 r_i} \prod_{j=1}^k (X - \eta_j)^{m_j}
(X - \bar{\eta}_j)^{m_j}$ with distinct real roots $\xi_i$, positive half-multiplicities
$r_i \ge 1$, pairwise non-conjugate distinct nonreal roots $\eta_j$, and positive multiplicities
$m_j \ge 1$. -/
def IsDiscriminantFactorization (p : ℍ[ℝ][X]) {s k : ℕ} (ξ : Fin s → ℝ) (r : Fin s → ℕ)
    (η : Fin k → ℂ) (m : Fin k → ℕ) : Prop :=
  Function.Injective ξ ∧
    (∀ i, 1 ≤ r i) ∧
    (∀ j, (η j).im ≠ 0) ∧
    (∀ j₁ j₂, j₁ ≠ j₂ → η j₁ ≠ η j₂ ∧ η j₁ ≠ star (η j₂)) ∧
    (∀ j, 1 ≤ m j) ∧
    discriminantPoly p =
      Polynomial.C ((Quaternion.normSq p.leadingCoeff : ℝ) : ℂ) *
        (∏ i, (Polynomial.X - Polynomial.C (ξ i : ℂ)) ^ (2 * r i)) *
        (∏ j, (Polynomial.X - Polynomial.C (η j)) ^ (m j) *
          (Polynomial.X - Polynomial.C (star (η j))) ^ (m j))

/-- Defining formula for `IsDiscriminantFactorization`. -/
theorem isDiscriminantFactorization_def (p : ℍ[ℝ][X]) {s k : ℕ} (ξ : Fin s → ℝ) (r : Fin s → ℕ)
    (η : Fin k → ℂ) (m : Fin k → ℕ) :
    IsDiscriminantFactorization p ξ r η m =
      (Function.Injective ξ ∧
        (∀ i, 1 ≤ r i) ∧
        (∀ j, (η j).im ≠ 0) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → η j₁ ≠ η j₂ ∧ η j₁ ≠ star (η j₂)) ∧
        (∀ j, 1 ≤ m j) ∧
        discriminantPoly p =
          Polynomial.C ((Quaternion.normSq p.leadingCoeff : ℝ) : ℂ) *
            (∏ i, (Polynomial.X - Polynomial.C (ξ i : ℂ)) ^ (2 * r i)) *
            (∏ j, (Polynomial.X - Polynomial.C (η j)) ^ (m j) *
              (Polynomial.X - Polynomial.C (star (η j))) ^ (m j))) := (rfl)

@[grind =] theorem isDiscriminantFactorization_iff {p : ℍ[ℝ][X]} {s k : ℕ} {ξ : Fin s → ℝ}
    {r : Fin s → ℕ} {η : Fin k → ℂ} {m : Fin k → ℕ} :
    IsDiscriminantFactorization p ξ r η m ↔
      Function.Injective ξ ∧
        (∀ i, 1 ≤ r i) ∧
        (∀ j, (η j).im ≠ 0) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → η j₁ ≠ η j₂ ∧ η j₁ ≠ star (η j₂)) ∧
        (∀ j, 1 ≤ m j) ∧
        discriminantPoly p =
          Polynomial.C ((Quaternion.normSq p.leadingCoeff : ℝ) : ℂ) *
            (∏ i, (Polynomial.X - Polynomial.C (ξ i : ℂ)) ^ (2 * r i)) *
            (∏ j, (Polynomial.X - Polynomial.C (η j)) ^ (m j) *
              (Polynomial.X - Polynomial.C (star (η j))) ^ (m j)) := Iff.rfl

/-- Under `IsDiscriminantFactorization p ξ r η m` for $p \neq 0$, the half-multiplicities satisfy
$\sum_i r_i + \sum_j m_j = \deg p$. -/
theorem IsDiscriminantFactorization.sum_add_sum_eq_natDegree {p : ℍ[ℝ][X]} {s k : ℕ}
    {ξ : Fin s → ℝ} {r : Fin s → ℕ} {η : Fin k → ℂ} {m : Fin k → ℕ} (hp : p ≠ 0)
    (hfac : IsDiscriminantFactorization p ξ r η m) :
    (∑ i, r i) + (∑ j, m j) = p.natDegree := by
  have hc : ((Quaternion.normSq p.leadingCoeff : ℝ) : ℂ) ≠ 0 := by
    rw [ne_eq, Complex.ofReal_eq_zero, normSq_eq_zero, Polynomial.leadingCoeff_eq_zero]; exact hp
  have hmon₁ : (∏ i, (Polynomial.X - Polynomial.C (ξ i : ℂ)) ^ (2 * r i)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C _).pow _
  have hmon₂ : (∏ j, (Polynomial.X - Polynomial.C (η j)) ^ (m j) *
      (Polynomial.X - Polynomial.C (star (η j))) ^ (m j)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦
      ((Polynomial.monic_X_sub_C _).pow _).mul ((Polynomial.monic_X_sub_C _).pow _)
  have hdeg₁ : (∏ i, (Polynomial.X - Polynomial.C (ξ i : ℂ)) ^ (2 * r i)).natDegree =
      2 * ∑ i, r i := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C _).pow _]
    simp [Finset.mul_sum]
  have hdeg₂ : (∏ j, (Polynomial.X - Polynomial.C (η j)) ^ (m j) *
      (Polynomial.X - Polynomial.C (star (η j))) ^ (m j)).natDegree = 2 * ∑ j, m j := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦
      ((Polynomial.monic_X_sub_C _).pow _).mul ((Polynomial.monic_X_sub_C _).pow _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [((Polynomial.monic_X_sub_C _).pow _).natDegree_mul ((Polynomial.monic_X_sub_C _).pow _)]
    simp [two_mul]
  have hdeg := natDegree_discriminantPoly hp
  rw [hfac.2.2.2.2.2, mul_assoc, Polynomial.natDegree_C_mul hc, hmon₁.natDegree_mul hmon₂,
    hdeg₁, hdeg₂] at hdeg
  omega

/-- Under `IsDiscriminantFactorization p ξ r η m` for $p \neq 0$, the total number $s + k$ of real
roots and nonreal conjugate pairs satisfies $s + k \leq \deg p$. -/
theorem IsDiscriminantFactorization.add_le_natDegree {p : ℍ[ℝ][X]} {s k : ℕ}
    {ξ : Fin s → ℝ} {r : Fin s → ℕ} {η : Fin k → ℂ} {m : Fin k → ℕ} (hp : p ≠ 0)
    (hfac : IsDiscriminantFactorization p ξ r η m) :
    s + k ≤ p.natDegree := by
  have hs : s ≤ ∑ i, r i :=
    calc s = ∑ _ : Fin s, 1 := by simp
      _ ≤ ∑ i, r i := Finset.sum_le_sum fun i _ ↦ hfac.2.1 i
  have hk : k ≤ ∑ j, m j :=
    calc k = ∑ _ : Fin k, 1 := by simp
      _ ≤ ∑ j, m j := Finset.sum_le_sum fun j _ ↦ hfac.2.2.2.2.1 j
  linarith [hfac.sum_add_sum_eq_natDegree hp]

/-- Under `IsDiscriminantFactorization p ξ r η m` for $p \neq 0$, the complex roots of
`discriminantPoly p` are precisely $\xi_1, \ldots, \xi_s$ and $\eta_1, \bar{\eta}_1, \ldots,
\eta_k, \bar{\eta}_k$. -/
theorem IsDiscriminantFactorization.eval_discriminantPoly_eq_zero_iff {p : ℍ[ℝ][X]} {s k : ℕ}
    {ξ : Fin s → ℝ} {r : Fin s → ℕ} {η : Fin k → ℂ} {m : Fin k → ℕ} (hp : p ≠ 0)
    (hfac : IsDiscriminantFactorization p ξ r η m) (z : ℂ) :
    (discriminantPoly p).eval z = 0 ↔
      (∃ i, z = (ξ i : ℂ)) ∨ (∃ j, z = η j ∨ z = star (η j)) := by
  have hc : ((Quaternion.normSq p.leadingCoeff : ℝ) : ℂ) ≠ 0 := by
    rw [ne_eq, Complex.ofReal_eq_zero, normSq_eq_zero, Polynomial.leadingCoeff_eq_zero]; exact hp
  rw [hfac.2.2.2.2.2, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_prod, mul_assoc, mul_eq_zero, or_iff_right hc,
    mul_eq_zero, Finset.prod_eq_zero_iff, Finset.prod_eq_zero_iff]
  refine or_congr ⟨fun ⟨i, _, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, ?_⟩⟩
      ⟨fun ⟨j, _, hj⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ⟨j, Finset.mem_univ j, ?_⟩⟩
  · simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      pow_eq_zero_iff', sub_eq_zero] at hi
    exact ⟨i, hi.1⟩
  · have hr0 : 2 * r i ≠ 0 := by linarith [hfac.2.1 i]
    simp [hi, hr0]
  · simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, mul_eq_zero, pow_eq_zero_iff', sub_eq_zero] at hj
    exact ⟨j, hj.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)⟩
  · have hm0 : m j ≠ 0 := Nat.pos_iff_ne_zero.mp (hfac.2.2.2.2.1 j)
    rcases hj with rfl | rfl <;> simp [hm0]

/-- Under `IsDiscriminantFactorization p ξ r η m` for $p \neq 0$, the real roots of
`realDiscriminantPoly p` are precisely $\xi_1, \ldots, \xi_s$. -/
theorem IsDiscriminantFactorization.eval_realDiscriminantPoly_eq_zero_iff {p : ℍ[ℝ][X]} {s k : ℕ}
    {ξ : Fin s → ℝ} {r : Fin s → ℕ} {η : Fin k → ℂ} {m : Fin k → ℕ} (hp : p ≠ 0)
    (hfac : IsDiscriminantFactorization p ξ r η m) (x : ℝ) :
    (realDiscriminantPoly p).eval x = 0 ↔ ∃ i, x = ξ i := by
  rw [← Complex.ofReal_eq_zero, coe_eval_realDiscriminantPoly,
    hfac.eval_discriminantPoly_eq_zero_iff hp]
  refine ⟨fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ ⟨i, Complex.ofReal_injective hi⟩) ?_,
    fun ⟨i, hi⟩ ↦ Or.inl ⟨i, by rw [hi]⟩⟩
  rintro ⟨j, hj | hj⟩
  · exfalso; exact hfac.2.2.1 j (by simpa using (congrArg Complex.im hj).symm)
  · exfalso; have him := congrArg Complex.im hj
    simp only [Complex.ofReal_im, Complex.star_def, Complex.conj_im, zero_eq_neg] at him
    exact hfac.2.2.1 j him

/-- **Existence of the upper-half-plane discriminant factorization**: for every nonzero simple
quaternionic polynomial $p \in \mathbb{H}[X]$, `discriminantPoly p` admits an
`IsDiscriminantFactorization` whose nonreal representatives $\eta_j$ all lie in the upper half-plane
$\mathrm{Im}(\eta_j) > 0$. -/
theorem exists_isDiscriminantFactorization_pos_im {p : ℍ[ℝ][X]} (hp : p ≠ 0) :
    ∃ (s k : ℕ) (ξ : Fin s → ℝ) (r : Fin s → ℕ) (η : Fin k → ℂ) (m : Fin k → ℕ),
      (∀ j, 0 < (η j).im) ∧ IsDiscriminantFactorization p ξ r η m := by
  classical
  set f : ℂ[X] := discriminantPoly p
  have hf : f ≠ 0 := discriminantPoly_ne_zero hp
  have hsplit : f = Polynomial.C f.leadingCoeff *
      ∏ z ∈ f.roots.toFinset, (Polynomial.X - Polynomial.C z) ^ f.rootMultiplicity z := by
    rw [← Polynomial.prod_multiset_root_eq_finset_root]
    exact (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      IsAlgClosed.card_roots_eq_natDegree).symm
  have hlead : f.leadingCoeff = ((Quaternion.normSq p.leadingCoeff : ℝ) : ℂ) := by
    rw [Polynomial.leadingCoeff, natDegree_discriminantPoly hp,
      coeff_two_mul_natDegree_discriminantPoly]
  let S : Finset ℂ := f.roots.toFinset
  let S₀ : Finset ℂ := S.filter fun z ↦ z.im = 0
  let Spos : Finset ℂ := S.filter fun z ↦ 0 < z.im
  let Sneg : Finset ℂ := S.filter fun z ↦ z.im < 0
  have hS_union : S = S₀ ∪ (Spos ∪ Sneg) := by
    ext z; simp only [S₀, Spos, Sneg, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hz ↦ (lt_trichotomy z.im 0).elim (fun hn ↦ Or.inr (Or.inr ⟨hz, hn⟩))
        (fun h0p ↦ h0p.elim (fun h0 ↦ Or.inl ⟨hz, h0⟩) (fun hp' ↦ Or.inr (Or.inl ⟨hz, hp'⟩))),
      fun h ↦ h.elim And.left (fun h' ↦ h'.elim And.left And.left)⟩
  have hdisj_pn : Disjoint Spos Sneg := Finset.disjoint_left.mpr fun z h₁ h₂ ↦
    lt_asymm (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  have hdisj_z : Disjoint S₀ (Spos ∪ Sneg) := Finset.disjoint_left.mpr fun z h₀ hpn ↦ by
    have hz0 := (Finset.mem_filter.mp h₀).2
    rcases Finset.mem_union.mp hpn with hp' | hn'
    · exact (Finset.mem_filter.mp hp').2.ne' hz0
    · exact (Finset.mem_filter.mp hn').2.ne hz0
  have hprod_neg :
      (∏ w ∈ Sneg, (Polynomial.X - Polynomial.C w) ^ f.rootMultiplicity w) =
        ∏ z ∈ Spos, (Polynomial.X - Polynomial.C (star z)) ^ f.rootMultiplicity z := by
    symm
    refine Finset.prod_bij (fun z _ ↦ star z) ?_ (fun _ _ _ _ h ↦ star_injective h) ?_
      fun z _ ↦ by rw [rootMultiplicity_discriminantPoly_star]
    · intro z hz; obtain ⟨hzS, hzpos⟩ := Finset.mem_filter.mp hz
      have hrs : f.IsRoot (star z) := eval_discriminantPoly_star_eq_zero_iff.mpr
        ((Polynomial.mem_roots hf).mp (Multiset.mem_toFinset.mp hzS))
      exact Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf).mpr hrs), by simpa using hzpos⟩
    · intro w hw; obtain ⟨hwS, hwneg⟩ := Finset.mem_filter.mp hw
      have hrs : f.IsRoot (star w) := eval_discriminantPoly_star_eq_zero_iff.mpr
        ((Polynomial.mem_roots hf).mp (Multiset.mem_toFinset.mp hwS))
      exact ⟨star w, Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf).mpr hrs),
          by simpa only [Complex.star_def, Complex.conj_im, Left.neg_pos_iff] using hwneg⟩,
        star_star w⟩
  let e₀ : Fin S₀.card ≃ S₀ := S₀.equivFin.symm
  let epos : Fin Spos.card ≃ Spos := Spos.equivFin.symm
  let ξ : Fin S₀.card → ℝ := fun i ↦ (e₀ i : ℂ).re
  let r : Fin S₀.card → ℕ := fun i ↦ f.rootMultiplicity (e₀ i : ℂ) / 2
  let η : Fin Spos.card → ℂ := fun j ↦ (epos j : ℂ)
  let m : Fin Spos.card → ℕ := fun j ↦ f.rootMultiplicity (epos j : ℂ)
  have hξ_coe : ∀ i, (ξ i : ℂ) = (e₀ i : ℂ) := fun i ↦
    Complex.ext rfl (Finset.mem_filter.mp (e₀ i).2).2.symm
  have hr_even : ∀ i, 2 * r i = f.rootMultiplicity (e₀ i : ℂ) := fun i ↦ by
    have hev : Even (f.rootMultiplicity (e₀ i : ℂ)) := by
      rw [← hξ_coe i]; exact even_rootMultiplicity_discriminantPoly_coe_real hp (ξ i)
    obtain ⟨d, hd⟩ := hev; dsimp only [r]; omega
  have hη_pos : ∀ j, 0 < (η j).im := fun j ↦ (Finset.mem_filter.mp (epos j).2).2
  have hprod₀ : (∏ z ∈ S₀, (Polynomial.X - Polynomial.C z) ^ f.rootMultiplicity z) =
      ∏ i, (Polynomial.X - Polynomial.C (ξ i : ℂ)) ^ (2 * r i) := by
    rw [← Finset.prod_coe_sort S₀, ← e₀.prod_comp]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hξ_coe i, hr_even i]
  have hprod_pos :
      (∏ z ∈ Spos, (Polynomial.X - Polynomial.C z) ^ f.rootMultiplicity z) *
        (∏ z ∈ Spos, (Polynomial.X - Polynomial.C (star z)) ^ f.rootMultiplicity z) =
        ∏ j, (Polynomial.X - Polynomial.C (η j)) ^ (m j) *
          (Polynomial.X - Polynomial.C (star (η j))) ^ (m j) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_coe_sort Spos, ← epos.prod_comp]
  refine ⟨S₀.card, Spos.card, ξ, r, η, m, hη_pos,
    fun i₁ i₂ h ↦ e₀.injective (Subtype.ext (by rw [← hξ_coe i₁, ← hξ_coe i₂, h])),
    fun i ↦ by
      have hpos : 0 < f.rootMultiplicity (e₀ i : ℂ) := (Polynomial.rootMultiplicity_pos hf).mpr
        ((Polynomial.mem_roots hf).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp (e₀ i).2).1))
      have heq := hr_even i; omega,
    fun j ↦ (hη_pos j).ne',
    fun j₁ j₂ hne ↦ ⟨fun heq ↦ hne (epos.injective (Subtype.ext heq)), fun hconj ↦ by
      have him := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at him; linarith [hη_pos j₁, hη_pos j₂]⟩,
    fun j ↦ (Polynomial.rootMultiplicity_pos hf).mpr
      ((Polynomial.mem_roots hf).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp (epos j).2).1)),
    by rw [show discriminantPoly p = f from rfl, hsplit, hlead, show f.roots.toFinset = S from rfl,
      hS_union, Finset.prod_union hdisj_z, Finset.prod_union hdisj_pn, hprod_neg, hprod₀,
      hprod_pos, mul_assoc]⟩

/-- **Existence of the discriminant factorization**: every nonzero simple quaternionic polynomial
$p \in \mathbb{H}[X]$ admits an `IsDiscriminantFactorization`. -/
theorem exists_isDiscriminantFactorization {p : ℍ[ℝ][X]} (hp : p ≠ 0) :
    ∃ (s k : ℕ) (ξ : Fin s → ℝ) (r : Fin s → ℕ) (η : Fin k → ℂ) (m : Fin k → ℕ),
      IsDiscriminantFactorization p ξ r η m := by
  obtain ⟨s, k, ξ, r, η, m, _, hfac⟩ := exists_isDiscriminantFactorization_pos_im hp
  exact ⟨s, k, ξ, r, η, m, hfac⟩

/-! ### 3. Case 1 & Case 2 linear system and two-branch isolated root formula -/

/-- The $2 \times 2$ complex coefficient matrix
$\begin{pmatrix} f_2(\bar{\eta}) & f_1(\bar{\eta}) \\
\bar{f}_1(\bar{\eta}) & -\bar{f}_2(\bar{\eta}) \end{pmatrix}$
of the homogeneous linear system governing roots in $[\eta]$. -/
noncomputable def case2SystemMatrix (p : ℍ[ℝ][X]) (η : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(derivedSnd p).eval (star η), (derivedFst p).eval (star η)],
    ![(derivedFstConj p).eval (star η), -(derivedSndConj p).eval (star η)]]

/-- Defining formula for `case2SystemMatrix`. -/
theorem case2SystemMatrix_def (p : ℍ[ℝ][X]) (η : ℂ) :
    case2SystemMatrix p η =
      Matrix.of ![![(derivedSnd p).eval (star η), (derivedFst p).eval (star η)],
        ![(derivedFstConj p).eval (star η), -(derivedSndConj p).eval (star η)]] := (rfl)

@[simp, grind =] theorem case2SystemMatrix_apply_00 (p : ℍ[ℝ][X]) (η : ℂ) :
    case2SystemMatrix p η 0 0 = (derivedSnd p).eval (star η) := (rfl)
@[simp, grind =] theorem case2SystemMatrix_apply_01 (p : ℍ[ℝ][X]) (η : ℂ) :
    case2SystemMatrix p η 0 1 = (derivedFst p).eval (star η) := (rfl)
@[simp, grind =] theorem case2SystemMatrix_apply_10 (p : ℍ[ℝ][X]) (η : ℂ) :
    case2SystemMatrix p η 1 0 = (derivedFstConj p).eval (star η) := (rfl)
@[simp, grind =] theorem case2SystemMatrix_apply_11 (p : ℍ[ℝ][X]) (η : ℂ) :
    case2SystemMatrix p η 1 1 = -(derivedSndConj p).eval (star η) := (rfl)

/-- Determinant of `case2SystemMatrix p η`: equals $-\tilde{p}(\bar{\eta})$. -/
@[simp, grind =] theorem det_case2SystemMatrix (p : ℍ[ℝ][X]) (η : ℂ) :
    (case2SystemMatrix p η).det = -(discriminantPoly p).eval (star η) := by
  rw [Matrix.det_fin_two, eval_discriminantPoly]
  simp only [case2SystemMatrix_apply_00, case2SystemMatrix_apply_01, case2SystemMatrix_apply_10,
    case2SystemMatrix_apply_11]
  ring

/-- Vanishing of `det (case2SystemMatrix p η)` is equivalent to $\tilde{p}(\eta) = 0$. -/
theorem det_case2SystemMatrix_eq_zero_iff {p : ℍ[ℝ][X]} {η : ℂ} :
    (case2SystemMatrix p η).det = 0 ↔ (discriminantPoly p).eval η = 0 := by
  rw [det_case2SystemMatrix, neg_eq_zero, eval_discriminantPoly_star_eq_zero_iff]

private lemma case2SystemMatrix_mulVec (p : ℍ[ℝ][X]) (η a b : ℂ) :
    (case2SystemMatrix p η *ᵥ ![a, b]) 0 =
        (derivedSnd p).eval (star η) * a + (derivedFst p).eval (star η) * b ∧
      (case2SystemMatrix p η *ᵥ ![a, b]) 1 =
        (derivedFstConj p).eval (star η) * a - (derivedSndConj p).eval (star η) * b := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

private lemma ofComplex_star_add_mul_quatJ_ne_zero {a b : ℂ} (hab : (a, b) ≠ (0, 0)) :
    ofComplex (star a) + ofComplex b * quatJ ≠ 0 := by
  rw [ne_eq, ← normSq_eq_zero, normSq_ofComplex_star_add_mul_quatJ]
  intro h0; apply hab
  have ha : ‖a‖ ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg ‖b‖]) (sq_nonneg _)
  have hb : ‖b‖ ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg ‖a‖]) (sq_nonneg _)
  rw [sq_eq_zero_iff, norm_eq_zero] at ha hb; exact Prod.ext ha hb

private lemma conj_pow_mul_right {x u : ℍ[ℝ]} (hu : u ≠ 0) (k : ℕ) :
    (u * x * u⁻¹) ^ k * u = u * x ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (u * x * u⁻¹) ^ (k + 1) * u
        = ((u * x * u⁻¹) ^ k * u) * x * (u⁻¹ * u) := by simp only [pow_succ, mul_assoc]
      _ = u * x ^ (k + 1) := by rw [ih, inv_mul_cancel₀ hu, mul_one, mul_assoc, ← pow_succ]

private lemma cFst_eval_conj_mul_eq (p : ℍ[ℝ][X]) (a b η : ℂ)
    (hu : ofComplex (star a) + ofComplex b * quatJ ≠ 0) :
    let u := ofComplex (star a) + ofComplex b * quatJ
    cFst (p.eval (u * ofComplex η * u⁻¹) * u) =
        (derivedFst p).eval η * star a - (derivedSnd p).eval η * star b ∧
      cSnd (p.eval (u * ofComplex η * u⁻¹) * u) =
        (derivedSnd p).eval (star η) * a + (derivedFst p).eval (star η) * b := by
  intro u
  have hcu1 : cFst u = star a := by apply Complex.ext <;> simp [u]
  have hcu2 : cSnd u = b := by apply Complex.ext <;> simp [u]
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.eval_add, add_mul, cFst_add, cSnd_add, ih₁.1, ih₁.2, ih₂.1, ih₂.2,
      derivedFst_add, derivedSnd_add]
    simp only [Polynomial.eval_add]; exact ⟨by ring, by ring⟩
  | monomial n q =>
    rw [Polynomial.eval_monomial, mul_assoc, conj_pow_mul_right hu n, ← map_pow, ← mul_assoc,
      derivedFst_monomial, derivedSnd_monomial, Polynomial.eval_monomial, Polynomial.eval_monomial,
      Polynomial.eval_monomial, Polynomial.eval_monomial]
    have hmul : cFst (q * u * ofComplex (η ^ n)) = cFst (q * u) * η ^ n ∧
        cSnd (q * u * ofComplex (η ^ n)) = cSnd (q * u) * (star η) ^ n := by
      simp [cFst_mul, cSnd_mul]
    rw [hmul.1, hmul.2, cFst_mul, cSnd_mul, hcu1, hcu2, star_star]; exact ⟨by ring, by ring⟩

/-- **Complex-coordinate equivalence for the Case 2 linear system**: for any $p \in \mathbb{H}[X]$,
$\eta \in \mathbb{C}$, and $(a, b) \in \mathbb{C}^2 \setminus \{(0, 0)\}$, the quaternion
$(\bar{a} + b\mathbf{j}) \eta (\bar{a} + b\mathbf{j})^{-1}$ is a root of $p$ if and only if
$(a, b)^T$ lies in the kernel of `case2SystemMatrix p η`. -/
theorem eval_conj_ofComplex_eq_zero_iff_case2System (p : ℍ[ℝ][X]) (a b η : ℂ)
    (hab : (a, b) ≠ (0, 0)) :
    p.eval ((ofComplex (star a) + ofComplex b * quatJ) * ofComplex η *
        (ofComplex (star a) + ofComplex b * quatJ)⁻¹) = 0 ↔
      case2SystemMatrix p η *ᵥ ![a, b] = 0 := by
  let u := ofComplex (star a) + ofComplex b * quatJ
  have hu : u ≠ 0 := ofComplex_star_add_mul_quatJ_ne_zero hab
  obtain ⟨hc1, hc2⟩ := cFst_eval_conj_mul_eq p a b η hu
  obtain ⟨hr0, hr1⟩ := case2SystemMatrix_mulVec p η a b
  have hstar : star ((derivedFst p).eval η * star a - (derivedSnd p).eval η * star b) =
      (derivedFstConj p).eval (star η) * a - (derivedSndConj p).eval (star η) * b := by
    simp only [star_sub, star_mul, star_star, eval_derivedFstConj_star, eval_derivedSndConj_star]
    ring
  calc p.eval (u * ofComplex η * u⁻¹) = 0
      ↔ p.eval (u * ofComplex η * u⁻¹) * u = 0 :=
        ⟨fun h ↦ by rw [h, zero_mul], fun h ↦ (mul_eq_zero.mp h).resolve_right hu⟩
    _ ↔ cFst (p.eval (u * ofComplex η * u⁻¹) * u) = 0 ∧
          cSnd (p.eval (u * ofComplex η * u⁻¹) * u) = 0 :=
        ⟨fun h ↦ ⟨by rw [h, cFst_zero], by rw [h, cSnd_zero]⟩,
          fun ⟨h1, h2⟩ ↦ ext_cFst_cSnd (by simpa using h1) (by simpa using h2)⟩
    _ ↔ (case2SystemMatrix p η *ᵥ ![a, b]) 1 = 0 ∧ (case2SystemMatrix p η *ᵥ ![a, b]) 0 = 0 := by
        rw [hc1, hc2, hr0, hr1, ← hstar, star_eq_zero]
    _ ↔ case2SystemMatrix p η *ᵥ ![a, b] = 0 :=
        ⟨fun ⟨h1, h0⟩ ↦ by ext i; fin_cases i <;> assumption,
          fun h ↦ ⟨congrFun h 1, congrFun h 0⟩⟩

/-- Every element $z \in [\eta]$ in the conjugacy class of an embedded complex number $\eta$ can be
represented as $(\bar{a} + b\mathbf{j}) \eta (\bar{a} + b\mathbf{j})^{-1}$ with
$|a|^2 + |b|^2 = 1$. -/
theorem exists_norm_sq_add_eq_one_conj_ofComplex_eq {η : ℂ} {z : ℍ[ℝ]}
    (hz : z ∈ conjClass (ofComplex η)) :
    ∃ a b : ℂ, ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 ∧
      (ofComplex (star a) + ofComplex b * quatJ) * ofComplex η *
        (ofComplex (star a) + ofComplex b * quatJ)⁻¹ = z := by
  obtain ⟨u, hu, rfl⟩ := mem_conjClass_iff.mp hz
  have hunorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  let u' : ℍ[ℝ] := ‖u‖⁻¹ • u
  have hu'normSq : Quaternion.normSq u' = 1 := by
    rw [normSq_eq_norm_mul_self, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)), inv_mul_cancel₀ hunorm, mul_one]
  let a : ℂ := star (cFst u')
  let b : ℂ := cSnd u'
  have hu'_eq : ofComplex (star a) + ofComplex b * quatJ = u' := by
    dsimp only [a, b]; rw [star_star]; exact ofComplex_cFst_add_ofComplex_cSnd_mul_quatJ u'
  have hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    rw [← normSq_ofComplex_star_add_mul_quatJ, hu'_eq, hu'normSq]
  refine ⟨a, b, hab, ?_⟩; rw [hu'_eq]
  have hcoe_ne : (‖u‖ : ℍ[ℝ]) ≠ 0 := fun h ↦ hunorm (by simpa using congrArg QuaternionAlgebra.re h)
  have hu_eq : u = (‖u‖ : ℍ[ℝ]) * u' := by
    dsimp only [u']; rw [coe_mul_eq_smul, smul_smul, mul_inv_cancel₀ hunorm, one_smul]
  calc u' * ofComplex η * u'⁻¹
      = (u' * (ofComplex η * u'⁻¹)) * ((‖u‖ : ℍ[ℝ]) * (‖u‖ : ℍ[ℝ])⁻¹) := by
          rw [mul_inv_cancel₀ hcoe_ne, mul_one, mul_assoc]
    _ = ((‖u‖ : ℍ[ℝ]) * u') * ofComplex η * (u'⁻¹ * (‖u‖ : ℍ[ℝ])⁻¹) := by
          simp only [coe_mul_eq_smul, smul_mul_assoc, mul_smul_comm, mul_assoc]
    _ = u * ofComplex η * u⁻¹ := by conv_rhs => rw [hu_eq, mul_inv_rev]

/-- **Common-zero predicate for derived polynomials**: $\eta \in \mathbb{C}$ satisfies
$f_1(\eta) = f_2(\eta) = \bar{f}_1(\eta) = \bar{f}_2(\eta) = 0$ (membership condition for $T_1$). -/
def IsDerivedCommonZero (p : ℍ[ℝ][X]) (η : ℂ) : Prop :=
  (derivedFst p).eval η = 0 ∧ (derivedSnd p).eval η = 0 ∧
    (derivedFstConj p).eval η = 0 ∧ (derivedSndConj p).eval η = 0

/-- Defining formula for `IsDerivedCommonZero`. -/
theorem isDerivedCommonZero_def (p : ℍ[ℝ][X]) (η : ℂ) :
    IsDerivedCommonZero p η =
      ((derivedFst p).eval η = 0 ∧ (derivedSnd p).eval η = 0 ∧
        (derivedFstConj p).eval η = 0 ∧ (derivedSndConj p).eval η = 0) := (rfl)

@[simp, grind =] theorem isDerivedCommonZero_iff {p : ℍ[ℝ][X]} {η : ℂ} :
    IsDerivedCommonZero p η ↔
      (derivedFst p).eval η = 0 ∧ (derivedSnd p).eval η = 0 ∧
        (derivedFstConj p).eval η = 0 ∧ (derivedSndConj p).eval η = 0 := Iff.rfl

/-- Characterization of `IsDerivedCommonZero p η` as common roots of $f_1, f_2$ at both $\eta$
and $\bar{\eta}$. -/
theorem isDerivedCommonZero_iff_eval_and_eval_star {p : ℍ[ℝ][X]} {η : ℂ} :
    IsDerivedCommonZero p η ↔
      (derivedFst p).eval η = 0 ∧ (derivedSnd p).eval η = 0 ∧
        (derivedFst p).eval (star η) = 0 ∧ (derivedSnd p).eval (star η) = 0 := by
  rw [isDerivedCommonZero_iff, eval_derivedFstConj, eval_derivedSndConj, star_eq_zero,
    star_eq_zero]

/-- Complex conjugation preserves `IsDerivedCommonZero p`. -/
@[grind =] theorem isDerivedCommonZero_star_iff {p : ℍ[ℝ][X]} {η : ℂ} :
    IsDerivedCommonZero p (star η) ↔ IsDerivedCommonZero p η := by
  rw [isDerivedCommonZero_iff_eval_and_eval_star, isDerivedCommonZero_iff_eval_and_eval_star,
    star_star]
  tauto

/-- `IsDerivedCommonZero p η` holds if and only if `case2SystemMatrix p η` vanishes identically. -/
theorem isDerivedCommonZero_iff_case2SystemMatrix_eq_zero {p : ℍ[ℝ][X]} {η : ℂ} :
    IsDerivedCommonZero p η ↔ case2SystemMatrix p η = 0 := by
  rw [isDerivedCommonZero_iff_eval_and_eval_star]
  constructor
  · rintro ⟨h1, h2, h1s, h2s⟩
    ext i j
    fin_cases i <;> fin_cases j
    · exact h2s
    · exact h1s
    · change (derivedFstConj p).eval (star η) = 0
      rw [eval_derivedFstConj_star, h1, star_zero]
    · change -(derivedSndConj p).eval (star η) = 0
      rw [eval_derivedSndConj_star, h2, star_zero, neg_zero]
  · intro hmat
    have h00 : (derivedSnd p).eval (star η) = 0 := congrFun (congrFun hmat 0) 0
    have h01 : (derivedFst p).eval (star η) = 0 := congrFun (congrFun hmat 0) 1
    have h10 : (derivedFstConj p).eval (star η) = 0 := congrFun (congrFun hmat 1) 0
    have h11 : -(derivedSndConj p).eval (star η) = 0 := congrFun (congrFun hmat 1) 1
    rw [eval_derivedFstConj_star, star_eq_zero] at h10
    rw [neg_eq_zero, eval_derivedSndConj_star, star_eq_zero] at h11
    exact ⟨h10, h11, h01, h00⟩

/-- If `IsDerivedCommonZero p η`, then $\eta$ is a root of `discriminantPoly p`. -/
theorem eval_discriminantPoly_eq_zero_of_isDerivedCommonZero {p : ℍ[ℝ][X]} {η : ℂ}
    (h : IsDerivedCommonZero p η) : (discriminantPoly p).eval η = 0 := by
  rw [eval_discriminantPoly, h.1, h.2.1, zero_mul, zero_mul, add_zero]

/-- If `IsDerivedCommonZero p η`, then every quaternion in $[\eta]$ is a root of $p$. -/
theorem eval_eq_zero_of_isDerivedCommonZero_of_mem_conjClass {p : ℍ[ℝ][X]} {η : ℂ}
    (h : IsDerivedCommonZero p η) {z : ℍ[ℝ]} (hz : z ∈ conjClass (ofComplex η)) :
    p.eval z = 0 := by
  obtain ⟨a, b, hab, rfl⟩ := exists_norm_sq_add_eq_one_conj_ofComplex_eq hz
  have hne : (a, b) ≠ (0, 0) := fun h0 ↦ by obtain ⟨rfl, rfl⟩ := h0; simp at hab
  rw [eval_conj_ofComplex_eq_zero_iff_case2System p a b η hne,
    isDerivedCommonZero_iff_case2SystemMatrix_eq_zero.mp h, Matrix.zero_mulVec]

/-- If `IsDerivedCommonZero p η` and $\mathrm{Im}(\eta) \neq 0$, then $\iota_{\mathbb{C}}(\eta)$
is a spherical zero of $p$ and `zeroSet p ∩ conjClass (ofComplex η) = conjClass (ofComplex η)`. -/
theorem isSphericalZero_of_isDerivedCommonZero {p : ℍ[ℝ][X]} {η : ℂ}
    (h : IsDerivedCommonZero p η) (hη : η.im ≠ 0) :
    IsSphericalZero p (ofComplex η) ∧
      zeroSet p ∩ conjClass (ofComplex η) = conjClass (ofComplex η) := by
  have hall : ∀ z ∈ conjClass (ofComplex η), p.eval z = 0 := fun z hz ↦
    eval_eq_zero_of_isDerivedCommonZero_of_mem_conjClass h hz
  refine ⟨isSphericalZero_iff.mpr ⟨hall _ (self_mem_conjClass _),
      mt ofComplex_mem_range_algebraMap_iff.mp hη, hall⟩, ?_⟩
  ext z
  simp only [Set.mem_inter_iff, mem_zeroSet_iff, and_iff_right_iff_imp]
  exact hall z

/-- First branch of the closed-form isolated root formula $\omega_i$ (Equation `(2.11)`):
$\frac{1}{|f_1(\eta)|^2 + |f_2(\eta)|^2} (|f_2(\eta)|^2 \eta + |f_1(\eta)|^2 \bar{\eta} -
2 f_2(\eta)\overline{f_1(\eta)} (\mathrm{Im}\,\eta) \mathbf{k})$. -/
noncomputable def isolatedRootBranch1 (p : ℍ[ℝ][X]) (η : ℂ) : ℍ[ℝ] :=
  (‖(derivedFst p).eval η‖ ^ 2 + ‖(derivedSnd p).eval η‖ ^ 2)⁻¹ •
    (ofComplex (‖(derivedSnd p).eval η‖ ^ 2 * η + ‖(derivedFst p).eval η‖ ^ 2 * star η) -
      ofComplex (2 * (derivedSnd p).eval η * star ((derivedFst p).eval η) * (η.im : ℂ)) * quatK)

/-- Defining formula for `isolatedRootBranch1`. -/
theorem isolatedRootBranch1_def (p : ℍ[ℝ][X]) (η : ℂ) :
    isolatedRootBranch1 p η =
      (‖(derivedFst p).eval η‖ ^ 2 + ‖(derivedSnd p).eval η‖ ^ 2)⁻¹ •
        (ofComplex (‖(derivedSnd p).eval η‖ ^ 2 * η + ‖(derivedFst p).eval η‖ ^ 2 * star η) -
          ofComplex (2 * (derivedSnd p).eval η * star ((derivedFst p).eval η) * (η.im : ℂ)) *
            quatK) := (rfl)

/-- Second branch of the closed-form isolated root formula $\omega_i$ (Equation `(2.12)`):
$\frac{1}{|f_1(\bar{\eta})|^2 + |f_2(\bar{\eta})|^2} (|f_1(\bar{\eta})|^2 \eta +
|f_2(\bar{\eta})|^2 \bar{\eta} + 2 f_2(\bar{\eta})\overline{f_1(\bar{\eta})}
(\mathrm{Im}\,\eta) \mathbf{k})$. -/
noncomputable def isolatedRootBranch2 (p : ℍ[ℝ][X]) (η : ℂ) : ℍ[ℝ] :=
  (‖(derivedFst p).eval (star η)‖ ^ 2 + ‖(derivedSnd p).eval (star η)‖ ^ 2)⁻¹ •
    (ofComplex (‖(derivedFst p).eval (star η)‖ ^ 2 * η +
        ‖(derivedSnd p).eval (star η)‖ ^ 2 * star η) +
      ofComplex (2 * (derivedSnd p).eval (star η) * star ((derivedFst p).eval (star η)) *
        (η.im : ℂ)) * quatK)

/-- Defining formula for `isolatedRootBranch2`. -/
theorem isolatedRootBranch2_def (p : ℍ[ℝ][X]) (η : ℂ) :
    isolatedRootBranch2 p η =
      (‖(derivedFst p).eval (star η)‖ ^ 2 + ‖(derivedSnd p).eval (star η)‖ ^ 2)⁻¹ •
        (ofComplex (‖(derivedFst p).eval (star η)‖ ^ 2 * η +
            ‖(derivedSnd p).eval (star η)‖ ^ 2 * star η) +
          ofComplex (2 * (derivedSnd p).eval (star η) * star ((derivedFst p).eval (star η)) *
            (η.im : ℂ)) * quatK) := (rfl)

/-- Two-branch closed-form isolated root formula $\omega_i$ for a nonreal root $\eta$ of
`discriminantPoly p` with `¬ IsDerivedCommonZero p η`. -/
noncomputable def isolatedRootFormula (p : ℍ[ℝ][X]) (η : ℂ) : ℍ[ℝ] :=
  @ite _ (‖(derivedFst p).eval η‖ ^ 2 + ‖(derivedSnd p).eval η‖ ^ 2 ≠ 0)
    (Classical.propDecidable _) (isolatedRootBranch1 p η) (isolatedRootBranch2 p η)

/-- Defining formula for `isolatedRootFormula`. -/
theorem isolatedRootFormula_def (p : ℍ[ℝ][X]) (η : ℂ) :
    isolatedRootFormula p η =
      @ite _ (‖(derivedFst p).eval η‖ ^ 2 + ‖(derivedSnd p).eval η‖ ^ 2 ≠ 0)
        (Classical.propDecidable _) (isolatedRootBranch1 p η) (isolatedRootBranch2 p η) := (rfl)

theorem isolatedRootFormula_of_ne_zero {p : ℍ[ℝ][X]} {η : ℂ}
    (h : ‖(derivedFst p).eval η‖ ^ 2 + ‖(derivedSnd p).eval η‖ ^ 2 ≠ 0) :
    isolatedRootFormula p η = isolatedRootBranch1 p η := by simp [isolatedRootFormula_def, h]

theorem isolatedRootFormula_of_eq_zero {p : ℍ[ℝ][X]} {η : ℂ}
    (h : ‖(derivedFst p).eval η‖ ^ 2 + ‖(derivedSnd p).eval η‖ ^ 2 = 0) :
    isolatedRootFormula p η = isolatedRootBranch2 p η := by simp [isolatedRootFormula_def, h]

private lemma eq_zero_of_norm_sq_add_eq_zero {z₁ z₂ : ℂ} (h : ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 = 0) :
    z₁ = 0 ∧ z₂ = 0 := by
  have h1 : ‖z₁‖ ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg ‖z₂‖]) (sq_nonneg _)
  have h2 : ‖z₂‖ ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg ‖z₁‖]) (sq_nonneg _)
  rw [sq_eq_zero_iff, norm_eq_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- If $\neg\,\mathrm{IsDerivedCommonZero}\; p\; \eta$, then at least one of
$|f_1(\eta)|^2 + |f_2(\eta)|^2$ and $|f_1(\bar{\eta})|^2 + |f_2(\bar{\eta})|^2$ is nonzero. -/
theorem norm_sq_derived_ne_zero_or_star_ne_zero {p : ℍ[ℝ][X]} {η : ℂ}
    (h : ¬ IsDerivedCommonZero p η) :
    ‖(derivedFst p).eval η‖ ^ 2 + ‖(derivedSnd p).eval η‖ ^ 2 ≠ 0 ∨
      ‖(derivedFst p).eval (star η)‖ ^ 2 + ‖(derivedSnd p).eval (star η)‖ ^ 2 ≠ 0 := by
  by_contra hboth
  push Not at hboth
  obtain ⟨ha, hb⟩ := eq_zero_of_norm_sq_add_eq_zero hboth.1
  obtain ⟨hc, hd⟩ := eq_zero_of_norm_sq_add_eq_zero hboth.2
  exact h (isDerivedCommonZero_iff_eval_and_eval_star.mpr ⟨ha, hb, hc, hd⟩)

private lemma conj_mem_and_eval_of_case2System {p : ℍ[ℝ][X]} {η a b : ℂ} {w : ℍ[ℝ]}
    (hab : (a, b) ≠ (0, 0))
    (hw : w = (ofComplex (star a) + ofComplex b * quatJ) * ofComplex η *
      (ofComplex (star a) + ofComplex b * quatJ)⁻¹)
    (hsys : case2SystemMatrix p η *ᵥ ![a, b] = 0) :
    w ∈ conjClass (ofComplex η) ∧ p.eval w = 0 :=
  ⟨hw ▸ conj_mem_conjClass (ofComplex_star_add_mul_quatJ_ne_zero hab) (ofComplex η),
    hw ▸ (eval_conj_ofComplex_eq_zero_iff_case2System p a b η hab).mpr hsys⟩

/-- When $|f_1(\eta)|^2 + |f_2(\eta)|^2 \neq 0$ and $\tilde{p}(\eta) = 0$,
`isolatedRootBranch1 p η` lies in $[\eta]$ and is a root of $p$. -/
theorem isolatedRootBranch1_mem_conjClass_and_eval_eq_zero {p : ℍ[ℝ][X]} {η : ℂ}
    (hroot : (discriminantPoly p).eval η = 0)
    (h1 : ‖(derivedFst p).eval η‖ ^ 2 + ‖(derivedSnd p).eval η‖ ^ 2 ≠ 0) :
    isolatedRootBranch1 p η ∈ conjClass (ofComplex η) ∧ p.eval (isolatedRootBranch1 p η) = 0 := by
  let a : ℂ := (derivedSndConj p).eval (star η)
  let b : ℂ := (derivedFstConj p).eval (star η)
  have ha_eq : a = star ((derivedSnd p).eval η) := eval_derivedSndConj_star p η
  have hb_eq : b = star ((derivedFst p).eval η) := eval_derivedFstConj_star p η
  have hab : (a, b) ≠ (0, 0) := fun h0 ↦ h1 (by
    have h1' : (derivedFst p).eval η = 0 := by
      simpa [hb_eq] using congrArg (fun x : ℂ × ℂ ↦ star x.2) h0
    have h2' : (derivedSnd p).eval η = 0 := by
      simpa [ha_eq] using congrArg (fun x : ℂ × ℂ ↦ star x.1) h0
    simp [h1', h2'])
  have hna : ‖a‖ = ‖(derivedSnd p).eval η‖ := by simp [ha_eq]
  have hnb : ‖b‖ = ‖(derivedFst p).eval η‖ := by simp [hb_eq]
  have hw : isolatedRootBranch1 p η = (ofComplex (star a) + ofComplex b * quatJ) * ofComplex η *
      (ofComplex (star a) + ofComplex b * quatJ)⁻¹ := by
    rw [conj_ofComplex_eq_inv_smul, hna, hnb, show star a = (derivedSnd p).eval η by
      rw [ha_eq, star_star], hb_eq, isolatedRootBranch1_def, add_comm (‖(derivedSnd p).eval η‖ ^ 2)]
  refine conj_mem_and_eval_of_case2System hab hw (by
    obtain ⟨hr0, hr1⟩ := case2SystemMatrix_mulVec p η a b
    have hp_star := eval_discriminantPoly_star_eq_zero_iff.mpr hroot
    rw [eval_discriminantPoly] at hp_star
    ext i; fin_cases i
    · change (case2SystemMatrix p η *ᵥ ![a, b]) 0 = 0; rw [hr0]
      change (derivedSnd p).eval (star η) * (derivedSndConj p).eval (star η) +
        (derivedFst p).eval (star η) * (derivedFstConj p).eval (star η) = 0
      linear_combination hp_star
    · change (case2SystemMatrix p η *ᵥ ![a, b]) 1 = 0; rw [hr1]; dsimp only [a, b]; ring)

/-- When $|f_1(\bar{\eta})|^2 + |f_2(\bar{\eta})|^2 \neq 0$ and $\tilde{p}(\eta) = 0$,
`isolatedRootBranch2 p η` lies in $[\eta]$ and is a root of $p$. -/
theorem isolatedRootBranch2_mem_conjClass_and_eval_eq_zero {p : ℍ[ℝ][X]} {η : ℂ}
    (hroot : (discriminantPoly p).eval η = 0)
    (h2 : ‖(derivedFst p).eval (star η)‖ ^ 2 + ‖(derivedSnd p).eval (star η)‖ ^ 2 ≠ 0) :
    isolatedRootBranch2 p η ∈ conjClass (ofComplex η) ∧ p.eval (isolatedRootBranch2 p η) = 0 := by
  let a : ℂ := (derivedFst p).eval (star η)
  let b : ℂ := -(derivedSnd p).eval (star η)
  have hab : (a, b) ≠ (0, 0) := fun h0 ↦ h2 (by
    have ha : (derivedFst p).eval (star η) = 0 := congrArg Prod.fst h0
    have hb : (derivedSnd p).eval (star η) = 0 := by
      simpa [b] using congrArg (fun x : ℂ × ℂ ↦ -x.2) h0
    rw [ha, hb]; simp)
  have hw : isolatedRootBranch2 p η = (ofComplex (star a) + ofComplex b * quatJ) * ofComplex η *
      (ofComplex (star a) + ofComplex b * quatJ)⁻¹ := by
    have hk : -(ofComplex (2 * star a * b * (η.im : ℂ)) * quatK) =
        ofComplex (2 * (derivedSnd p).eval (star η) * star ((derivedFst p).eval (star η)) *
          (η.im : ℂ)) * quatK := by
      rw [← neg_mul, ← map_neg, show -(2 * star a * b * (η.im : ℂ)) =
        2 * (derivedSnd p).eval (star η) * star ((derivedFst p).eval (star η)) * (η.im : ℂ) by
        dsimp only [a, b]; ring]
    rw [conj_ofComplex_eq_inv_smul, isolatedRootBranch2_def, sub_eq_add_neg, hk]; simp [a, b]
  refine conj_mem_and_eval_of_case2System hab hw (by
    obtain ⟨hr0, hr1⟩ := case2SystemMatrix_mulVec p η a b
    have hp_star := eval_discriminantPoly_star_eq_zero_iff.mpr hroot
    rw [eval_discriminantPoly] at hp_star
    ext i; fin_cases i
    · change (case2SystemMatrix p η *ᵥ ![a, b]) 0 = 0; rw [hr0]; dsimp only [a, b]; ring
    · change (case2SystemMatrix p η *ᵥ ![a, b]) 1 = 0; rw [hr1]; dsimp only [a, b]
      linear_combination hp_star)

private lemma matrix_fin2_kernel_collinear {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M ≠ 0)
    {a₁ b₁ a₂ b₂ : ℂ} (hv₁ : M *ᵥ ![a₁, b₁] = 0) (hv₂ : M *ᵥ ![a₂, b₂] = 0)
    (hne₁ : (a₁, b₁) ≠ (0, 0)) : ∃ l : ℂ, a₂ = l * a₁ ∧ b₂ = l * b₁ := by
  have hr : ∀ i : Fin 2, M i 0 * a₁ + M i 1 * b₁ = 0 ∧ M i 0 * a₂ + M i 1 * b₂ = 0 := fun i ↦
    ⟨by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv₁ i,
     by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv₂ i⟩
  have hcross : a₂ * b₁ - a₁ * b₂ = 0 := by
    by_contra hnz; apply hM; ext i j
    have hx : M i 0 * (a₂ * b₁ - a₁ * b₂) = 0 := by
      linear_combination b₁ * (hr i).2 - b₂ * (hr i).1
    have hy : M i 1 * (a₂ * b₁ - a₁ * b₂) = 0 := by
      linear_combination -a₁ * (hr i).2 + a₂ * (hr i).1
    fin_cases j
    · exact (mul_eq_zero.mp hx).resolve_right hnz
    · exact (mul_eq_zero.mp hy).resolve_right hnz
  by_cases ha₁ : a₁ ≠ 0
  · refine ⟨a₂ / a₁, (div_mul_cancel₀ a₂ ha₁).symm, ?_⟩
    calc b₂ = (a₁ * b₂) / a₁ := (mul_div_cancel_left₀ b₂ ha₁).symm
      _ = (a₂ * b₁) / a₁ := by rw [show a₁ * b₂ = a₂ * b₁ by linear_combination -hcross]
      _ = (a₂ / a₁) * b₁ := by ring
  · push Not at ha₁
    have hb₁ : b₁ ≠ 0 := fun hb ↦ hne₁ (Prod.ext ha₁ hb)
    have ha₂ : a₂ = 0 := by
      rw [ha₁, zero_mul, sub_zero] at hcross; exact (mul_eq_zero.mp hcross).resolve_right hb₁
    exact ⟨b₂ / b₁, by rw [ha₁, ha₂, mul_zero], (div_mul_cancel₀ b₂ hb₁).symm⟩

/-- **Uniqueness of roots in $[\eta]$ when $\eta \in T_2$**: if
$\neg\,\mathrm{IsDerivedCommonZero}\; p\; \eta$, then $p$ has at most one root in $[\eta]$. -/
theorem eq_of_mem_conjClass_of_eval_eq_zero {p : ℍ[ℝ][X]} {η : ℂ}
    (hnot : ¬ IsDerivedCommonZero p η) {z₁ z₂ : ℍ[ℝ]}
    (hz₁ : z₁ ∈ conjClass (ofComplex η)) (hp₁ : p.eval z₁ = 0)
    (hz₂ : z₂ ∈ conjClass (ofComplex η)) (hp₂ : p.eval z₂ = 0) : z₁ = z₂ := by
  obtain ⟨a₁, b₁, hab₁, rfl⟩ := exists_norm_sq_add_eq_one_conj_ofComplex_eq hz₁
  obtain ⟨a₂, b₂, hab₂, rfl⟩ := exists_norm_sq_add_eq_one_conj_ofComplex_eq hz₂
  have hne₁ : (a₁, b₁) ≠ (0, 0) := fun h ↦ by obtain ⟨rfl, rfl⟩ := h; simp at hab₁
  have hne₂ : (a₂, b₂) ≠ (0, 0) := fun h ↦ by obtain ⟨rfl, rfl⟩ := h; simp at hab₂
  obtain ⟨l, rfl, rfl⟩ := matrix_fin2_kernel_collinear
    (mt isDerivedCommonZero_iff_case2SystemMatrix_eq_zero.mpr hnot)
    ((eval_conj_ofComplex_eq_zero_iff_case2System p a₁ b₁ η hne₁).mp hp₁)
    ((eval_conj_ofComplex_eq_zero_iff_case2System p a₂ b₂ η hne₂).mp hp₂) hne₁
  have hl : l ≠ 0 := fun hl0 ↦ hne₂ (by simp [hl0])
  have hscale : ofComplex (star (l * a₁)) + ofComplex (l * b₁) * quatJ =
      (ofComplex (star a₁) + ofComplex b₁ * quatJ) * ofComplex (star l) := by ext <;> simp <;> ring
  have hl_q : ofComplex (star l) ≠ 0 := fun h0 ↦ hl (by simpa using congrArg cFst h0)
  have hcomm : ofComplex (star l) * ofComplex η = ofComplex η * ofComplex (star l) := by
    rw [← map_mul, ← map_mul, mul_comm]
  rw [hscale]
  calc (ofComplex (star a₁) + ofComplex b₁ * quatJ) * ofComplex η *
          (ofComplex (star a₁) + ofComplex b₁ * quatJ)⁻¹
      = (ofComplex (star a₁) + ofComplex b₁ * quatJ) *
          (ofComplex η * ((ofComplex (star l)) * (ofComplex (star l))⁻¹)) *
          (ofComplex (star a₁) + ofComplex b₁ * quatJ)⁻¹ := by rw [mul_inv_cancel₀ hl_q, mul_one]
    _ = ((ofComplex (star a₁) + ofComplex b₁ * quatJ) * ofComplex (star l)) * ofComplex η *
          ((ofComplex (star a₁) + ofComplex b₁ * quatJ) * ofComplex (star l))⁻¹ := by
        rw [mul_inv_rev]; simp only [mul_assoc, hcomm]

/-- Coincidence of the two isolated-root branches (Equations `(2.11)` and `(2.12)`) whenever
both denominators are nonzero and $\tilde{p}(\eta) = 0$ with
$\neg\,\mathrm{IsDerivedCommonZero}\; p\; \eta$. -/
theorem isolatedRootBranch1_eq_isolatedRootBranch2 {p : ℍ[ℝ][X]} {η : ℂ}
    (hroot : (discriminantPoly p).eval η = 0) (hnot : ¬ IsDerivedCommonZero p η)
    (h1 : ‖(derivedFst p).eval η‖ ^ 2 + ‖(derivedSnd p).eval η‖ ^ 2 ≠ 0)
    (h2 : ‖(derivedFst p).eval (star η)‖ ^ 2 + ‖(derivedSnd p).eval (star η)‖ ^ 2 ≠ 0) :
    isolatedRootBranch1 p η = isolatedRootBranch2 p η :=
  eq_of_mem_conjClass_of_eval_eq_zero hnot
    (isolatedRootBranch1_mem_conjClass_and_eval_eq_zero hroot h1).1
    (isolatedRootBranch1_mem_conjClass_and_eval_eq_zero hroot h1).2
    (isolatedRootBranch2_mem_conjClass_and_eval_eq_zero hroot h2).1
    (isolatedRootBranch2_mem_conjClass_and_eval_eq_zero hroot h2).2

/-- Membership in $[\eta]$ and vanishing of $p$ for `isolatedRootFormula p η` whenever
$\tilde{p}(\eta) = 0$ and $\neg\,\mathrm{IsDerivedCommonZero}\; p\; \eta$. -/
theorem isolatedRootFormula_mem_conjClass_and_eval_eq_zero {p : ℍ[ℝ][X]} {η : ℂ}
    (hroot : (discriminantPoly p).eval η = 0) (hnot : ¬ IsDerivedCommonZero p η) :
    isolatedRootFormula p η ∈ conjClass (ofComplex η) ∧
      p.eval (isolatedRootFormula p η) = 0 := by
  by_cases h1 : ‖(derivedFst p).eval η‖ ^ 2 + ‖(derivedSnd p).eval η‖ ^ 2 ≠ 0
  · rw [isolatedRootFormula_of_ne_zero h1]
    exact isolatedRootBranch1_mem_conjClass_and_eval_eq_zero hroot h1
  · have h2 := (norm_sq_derived_ne_zero_or_star_ne_zero hnot).resolve_left h1
    rw [isolatedRootFormula_of_eq_zero (not_ne_iff.mp h1)]
    exact isolatedRootBranch2_mem_conjClass_and_eval_eq_zero hroot h2

/-- When $\mathrm{Im}(\eta) \neq 0$, $\tilde{p}(\eta) = 0$, and
$\neg\,\mathrm{IsDerivedCommonZero}\; p\; \eta$, `isolatedRootFormula p η` is the unique root of
$p$ in $[\eta]$ and is an isolated zero of $p$. -/
theorem isIsolatedZero_isolatedRootFormula {p : ℍ[ℝ][X]} {η : ℂ} (hη : η.im ≠ 0)
    (hroot : (discriminantPoly p).eval η = 0) (hnot : ¬ IsDerivedCommonZero p η) :
    IsIsolatedZero p (isolatedRootFormula p η) ∧
      zeroSet p ∩ conjClass (ofComplex η) = {isolatedRootFormula p η} := by
  obtain ⟨hmem, heval⟩ := isolatedRootFormula_mem_conjClass_and_eval_eq_zero hroot hnot
  have huniq : zeroSet p ∩ conjClass (ofComplex η) = {isolatedRootFormula p η} := by
    ext z
    simp only [Set.mem_inter_iff, mem_zeroSet_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hpz, hcz⟩ ↦ eq_of_mem_conjClass_of_eval_eq_zero hnot hcz hpz hmem heval,
      fun h ↦ h ▸ ⟨heval, hmem⟩⟩
  refine ⟨isIsolatedZero_iff.mpr ⟨heval, fun hs ↦ ?_⟩, huniq⟩
  have hsub : conjClass (isolatedRootFormula p η) ⊆ zeroSet p ∩ conjClass (ofComplex η) :=
    fun z hz ↦ ⟨mem_zeroSet_iff.mpr ((isSphericalZero_iff.mp hs).2.2 z hz),
      by rwa [← conjClass_eq_of_mem hmem]⟩
  have hnr : isolatedRootFormula p η ∉ Set.range (algebraMap ℝ ℍ[ℝ]) :=
    not_mem_range_algebraMap_of_mem_conjClass (mt ofComplex_mem_range_algebraMap_iff.mp hη) hmem
  exact infinite_conjClass_of_not_mem_range_algebraMap hnr
    ((Set.finite_singleton _).subset (huniq ▸ hsub))

/-- Conjugating the parameter $\eta$ leaves `isolatedRootFormula p η` unchanged whenever
$\tilde{p}(\eta) = 0$ and $\neg\,\mathrm{IsDerivedCommonZero}\; p\; \eta$. -/
theorem isolatedRootFormula_star {p : ℍ[ℝ][X]} {η : ℂ}
    (hroot : (discriminantPoly p).eval η = 0) (hnot : ¬ IsDerivedCommonZero p η) :
    isolatedRootFormula p (star η) = isolatedRootFormula p η := by
  have hroots := eval_discriminantPoly_star_eq_zero_iff.mpr hroot
  have hnots : ¬ IsDerivedCommonZero p (star η) := by rwa [isDerivedCommonZero_star_iff]
  obtain ⟨hmem_s, heval_s⟩ := isolatedRootFormula_mem_conjClass_and_eval_eq_zero hroots hnots
  obtain ⟨hmem, heval⟩ := isolatedRootFormula_mem_conjClass_and_eval_eq_zero hroot hnot
  exact eq_of_mem_conjClass_of_eval_eq_zero hnot (conjClass_ofComplex_star η ▸ hmem_s)
    heval_s hmem heval

/-- Left-multiplying $p \in \mathbb{H}[X]$ by a nonzero quaternion $c$ preserves
`IsDerivedCommonZero p η`. -/
@[grind =] theorem isDerivedCommonZero_C_mul {c : ℍ[ℝ]} (hc : c ≠ 0) (p : ℍ[ℝ][X])
    (η : ℂ) : IsDerivedCommonZero (Polynomial.C c * p) η ↔ IsDerivedCommonZero p η := by
  have hc_ne : cFst c * star (cFst c) + cSnd c * star (cSnd c) ≠ 0 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add,
      ← normSq_eq_normSq_cFst_add_normSq_cSnd, ne_eq, Complex.ofReal_eq_zero, normSq_eq_zero]
    exact hc
  have hkill : ∀ u v x y : ℂ, u * x - v * star y = 0 → u * y + v * star x = 0 →
      (u * star u + v * star v) ≠ 0 → x = 0 ∧ y = 0 := fun u v x y h1 h2 hne ↦ by
    have h2s : star u * star y + star v * x = 0 := by
      simpa [star_add, star_mul, star_star, mul_comm] using congrArg star h2
    have h1s : star u * star x - star v * y = 0 := by
      simpa [star_sub, star_mul, star_star, mul_comm] using congrArg star h1
    exact ⟨(mul_eq_zero.mp (by linear_combination star u * h1 + v * h2s)).resolve_left hne,
      (mul_eq_zero.mp (by linear_combination star u * h2 - v * h1s)).resolve_left hne⟩
  rw [isDerivedCommonZero_iff_eval_and_eval_star, isDerivedCommonZero_iff_eval_and_eval_star]
  simp only [derivedFst_C_mul, derivedSnd_C_mul, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, eval_derivedFstConj, eval_derivedSndConj, star_star]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ?_, fun ⟨h1, h2, h3, h4⟩ ↦ by rw [h1, h2, h3, h4]; simp⟩
  obtain ⟨hf1, hf2s⟩ := hkill _ _ _ _ h1 h4 hc_ne
  obtain ⟨hf1s, hf2⟩ := hkill _ _ _ _ h3 h2 hc_ne
  exact ⟨hf1, hf2, hf1s, hf2s⟩

/-- Constant-term normalization preserves `IsDerivedCommonZero`. -/
@[grind =] theorem isDerivedCommonZero_normalizeConst (p : ℍ[ℝ][X]) (η : ℂ) :
    IsDerivedCommonZero (normalizeConst p) η ↔ IsDerivedCommonZero p η := by
  obtain ⟨c, hc, hcp⟩ := exists_ne_zero_C_mul_eq_normalizeConst p
  rw [← hcp, isDerivedCommonZero_C_mul hc]

/-- Left-multiplying $p \in \mathbb{H}[X]$ by a nonzero quaternion $c$ preserves
`isolatedRootFormula p η` whenever $\tilde{p}(\eta) = 0$ and
$\neg\,\mathrm{IsDerivedCommonZero}\; p\; \eta$. -/
theorem isolatedRootFormula_C_mul {c : ℍ[ℝ]} (hc : c ≠ 0) {p : ℍ[ℝ][X]} {η : ℂ}
    (hroot : (discriminantPoly p).eval η = 0) (hnot : ¬ IsDerivedCommonZero p η) :
    isolatedRootFormula (Polynomial.C c * p) η = isolatedRootFormula p η := by
  have hroot' : (discriminantPoly (Polynomial.C c * p)).eval η = 0 := by
    rw [discriminantPoly_C_mul, Polynomial.eval_mul, hroot, mul_zero]
  obtain ⟨hmem', heval'⟩ := isolatedRootFormula_mem_conjClass_and_eval_eq_zero hroot'
    (by rwa [isDerivedCommonZero_C_mul hc])
  obtain ⟨hmem, heval⟩ := isolatedRootFormula_mem_conjClass_and_eval_eq_zero hroot hnot
  rw [eval_C_mul, mul_eq_zero, or_iff_right hc] at heval'
  exact eq_of_mem_conjClass_of_eval_eq_zero hnot hmem' heval' hmem heval

/-- Constant-term normalization `normalizeConst p` preserves `isolatedRootFormula p η` whenever
$\tilde{p}(\eta) = 0$ and $\neg\,\mathrm{IsDerivedCommonZero}\; p\; \eta$. -/
theorem isolatedRootFormula_normalizeConst {p : ℍ[ℝ][X]} {η : ℂ}
    (hroot : (discriminantPoly p).eval η = 0) (hnot : ¬ IsDerivedCommonZero p η) :
    isolatedRootFormula (normalizeConst p) η = isolatedRootFormula p η := by
  obtain ⟨c, hc, hcp⟩ := exists_ne_zero_C_mul_eq_normalizeConst p
  rw [← hcp]; exact isolatedRootFormula_C_mul hc hroot hnot

/-! ### 4. Main classification theorem (Theorem 1) -/

/-- **Main zero-set classification (indexed factorization form, Theorem 1)**: given a
nonzero simple quaternionic polynomial $p \in \mathbb{H}[X]$ and any factorization
`IsDiscriminantFactorization p ξ r η m`, setting
$T_1 = \{j \mid \mathrm{IsDerivedCommonZero}\; p\; (\eta_j)\}$ and
$T_2 = \{j \mid \neg\,\mathrm{IsDerivedCommonZero}\; p\; (\eta_j)\}$, the quaternionic zero set
of $p$ is the disjoint union
$\{\xi_1, \ldots, \xi_s\} \;\dot{\cup}\; \bigcup_{j \in T_2} \{\omega_j\} \;\dot{\cup}\;
\bigcup_{j \in T_1} [\eta_j]$. -/
theorem theorem1_zeroSet_of_isDiscriminantFactorization {p : ℍ[ℝ][X]} (hp : p ≠ 0)
    {s k : ℕ} {ξ : Fin s → ℝ} {r : Fin s → ℕ} {η : Fin k → ℂ} {m : Fin k → ℕ}
    (hfac : IsDiscriminantFactorization p ξ r η m) :
    let T₁ : Set (Fin k) := {j | IsDerivedCommonZero p (η j)}
    let T₂ : Set (Fin k) := {j | ¬ IsDerivedCommonZero p (η j)}
    zeroSet p =
      Set.range (fun i ↦ (ξ i : ℍ[ℝ])) ∪
        (⋃ j ∈ T₂, {isolatedRootFormula p (η j)}) ∪
        (⋃ j ∈ T₁, conjClass (ofComplex (η j))) := by
  intro T₁ T₂
  have hη_root : ∀ j : Fin k, (discriminantPoly p).eval (η j) = 0 := fun j ↦
    (hfac.eval_discriminantPoly_eq_zero_iff hp (η j)).mpr (Or.inr ⟨j, Or.inl rfl⟩)
  ext x
  simp only [mem_zeroSet_iff, Set.mem_union, Set.mem_range, Set.mem_iUnion, Set.mem_singleton_iff,
    exists_prop]
  constructor
  · intro hx
    rcases mem_zeroSet_imp_real_or_conjClass_root hx with
      ⟨_, hreal_root, hxe⟩ | ⟨_, hηpos, hconj, hroot, _⟩
    · obtain ⟨i, hi⟩ := (hfac.eval_realDiscriminantPoly_eq_zero_iff hp x.re).mp hreal_root
      exact Or.inl (Or.inl ⟨i, by rw [← hi, ← hxe]⟩)
    · have hmem : ∃ j, x ∈ conjClass (ofComplex (η j)) := by
        rcases (hfac.eval_discriminantPoly_eq_zero_iff hp ⟨x.re, ‖x.im‖⟩).mp hroot with
          ⟨i, hi⟩ | ⟨j, hj | hj⟩
        · exfalso; have him := congrArg Complex.im hi
          simp only [Complex.ofReal_im, norm_eq_zero] at him; simp [him] at hηpos
        · exact ⟨j, by rwa [← hj]⟩
        · exact ⟨j, by rwa [← conjClass_ofComplex_star, ← hj]⟩
      obtain ⟨j, hmemj⟩ := hmem
      by_cases hT₁ : IsDerivedCommonZero p (η j)
      · exact Or.inr ⟨j, hT₁, hmemj⟩
      · have heq := eq_of_mem_conjClass_of_eval_eq_zero hT₁ hmemj hx
          (isolatedRootFormula_mem_conjClass_and_eval_eq_zero (hη_root j) hT₁).1
          (isolatedRootFormula_mem_conjClass_and_eval_eq_zero (hη_root j) hT₁).2
        exact Or.inl (Or.inr ⟨j, hT₁, heq⟩)
  · rintro ((⟨i, rfl⟩ | ⟨j, hjT₂, rfl⟩) | ⟨j, hjT₁, hxj⟩)
    · exact eval_realDiscriminantPoly_eq_zero_iff.mp
        ((hfac.eval_realDiscriminantPoly_eq_zero_iff hp (ξ i)).mpr ⟨i, rfl⟩)
    · exact (isolatedRootFormula_mem_conjClass_and_eval_eq_zero (hη_root j) hjT₂).2
    · exact eval_eq_zero_of_isDerivedCommonZero_of_mem_conjClass hjT₁ hxj

/-- **No repetition and pairwise disjointness in Theorem 1 (Equation `(2.10)`)**:
under `IsDiscriminantFactorization p ξ r η m` with $p \neq 0$, the three pieces (real roots,
nonreal isolated roots, and spherical classes) are pairwise disjoint, `i ↦ (ξ i : ℍ[ℝ])` is
injective, `j ∈ T₂ ↦ isolatedRootFormula p (η j)` is injective, and the spherical classes
`conjClass (ofComplex (η j))` for $j \in T_1$ are pairwise disjoint. -/
theorem theorem1_disjoint_and_injective_of_isDiscriminantFactorization {p : ℍ[ℝ][X]} (hp : p ≠ 0)
    {s k : ℕ} {ξ : Fin s → ℝ} {r : Fin s → ℕ} {η : Fin k → ℂ} {m : Fin k → ℕ}
    (hfac : IsDiscriminantFactorization p ξ r η m) :
    let T₁ : Set (Fin k) := {j | IsDerivedCommonZero p (η j)}
    let T₂ : Set (Fin k) := {j | ¬ IsDerivedCommonZero p (η j)}
    let Rset : Set ℍ[ℝ] := Set.range (fun i ↦ (ξ i : ℍ[ℝ]))
    let Iset : Set ℍ[ℝ] := ⋃ j ∈ T₂, {isolatedRootFormula p (η j)}
    let Sset : Set ℍ[ℝ] := ⋃ j ∈ T₁, conjClass (ofComplex (η j))
    Disjoint Rset Iset ∧ Disjoint Rset Sset ∧ Disjoint Iset Sset ∧
      Function.Injective (fun i ↦ (ξ i : ℍ[ℝ])) ∧
      (∀ j₁ ∈ T₂, ∀ j₂ ∈ T₂,
        isolatedRootFormula p (η j₁) = isolatedRootFormula p (η j₂) → j₁ = j₂) ∧
      (∀ j₁ ∈ T₁, ∀ j₂ ∈ T₁, j₁ ≠ j₂ →
        Disjoint (conjClass (ofComplex (η j₁))) (conjClass (ofComplex (η j₂)))) := by
  intro T₁ T₂ Rset Iset Sset
  have hη_root : ∀ j : Fin k, (discriminantPoly p).eval (η j) = 0 := fun j ↦
    (hfac.eval_discriminantPoly_eq_zero_iff hp (η j)).mpr (Or.inr ⟨j, Or.inl rfl⟩)
  have hdisj_classes : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
      Disjoint (conjClass (ofComplex (η j₁))) (conjClass (ofComplex (η j₂))) :=
    fun j₁ j₂ hne ↦ disjoint_conjClass_ofComplex (hfac.2.2.2.1 j₁ j₂ hne).1
      (hfac.2.2.2.1 j₁ j₂ hne).2
  refine ⟨Set.disjoint_left.mpr fun x hxR hxI ↦ ?_, Set.disjoint_left.mpr fun x hxR hxS ↦ ?_,
    Set.disjoint_left.mpr fun x hxI hxS ↦ ?_,
    fun i₁ i₂ h ↦ hfac.1 (by simpa using congrArg QuaternionAlgebra.re h),
    fun j₁ hj₁ j₂ hj₂ heq ↦ by_contra fun hne ↦ Set.disjoint_left.mp (hdisj_classes j₁ j₂ hne)
      (heq ▸ (isolatedRootFormula_mem_conjClass_and_eval_eq_zero (hη_root j₁) hj₁).1)
      (isolatedRootFormula_mem_conjClass_and_eval_eq_zero (hη_root j₂) hj₂).1,
    fun j₁ _ j₂ _ hne ↦ hdisj_classes j₁ j₂ hne⟩
  · obtain ⟨i, rfl⟩ := hxR
    simp only [Iset, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hxI
    obtain ⟨j, hjT₂, hjx⟩ := hxI
    have hmem := (isolatedRootFormula_mem_conjClass_and_eval_eq_zero (hη_root j) hjT₂).1
    exact Set.disjoint_left.mp (disjoint_conjClass_ofComplex_range_algebraMap (hfac.2.2.1 j))
      (hjx ▸ hmem) (coe_mem_range_algebraMap (ξ i))
  · obtain ⟨i, rfl⟩ := hxR
    simp only [Sset, Set.mem_iUnion, exists_prop] at hxS
    obtain ⟨j, _, hjx⟩ := hxS
    exact Set.disjoint_left.mp (disjoint_conjClass_ofComplex_range_algebraMap (hfac.2.2.1 j))
      hjx (coe_mem_range_algebraMap (ξ i))
  · simp only [Iset, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hxI
    simp only [Sset, Set.mem_iUnion, exists_prop] at hxS
    obtain ⟨j₁, hj₁, rfl⟩ := hxI; obtain ⟨j₂, hj₂, hmem₂⟩ := hxS
    have hmem₁ := (isolatedRootFormula_mem_conjClass_and_eval_eq_zero (hη_root j₁) hj₁).1
    by_cases heq : j₁ = j₂
    · exact hj₁ (heq ▸ hj₂)
    · exact Set.disjoint_left.mp (hdisj_classes j₁ j₂ heq) hmem₁ hmem₂

/-- **Isolated and spherical zero sets (Theorem 1)**: under
`IsDiscriminantFactorization p ξ r η m` with $p \neq 0$, the isolated zero set is
$\{\xi_1, \ldots, \xi_s\} \cup \{\omega_j \mid j \in T_2\}$ and the spherical zero set is
$\bigcup_{j \in T_1} [\eta_j]$. -/
theorem theorem1_sphericalAndIsolatedZeroSet_of_isDiscriminantFactorization {p : ℍ[ℝ][X]}
    (hp : p ≠ 0) {s k : ℕ} {ξ : Fin s → ℝ} {r : Fin s → ℕ} {η : Fin k → ℂ} {m : Fin k → ℕ}
    (hfac : IsDiscriminantFactorization p ξ r η m) :
    let T₁ : Set (Fin k) := {j | IsDerivedCommonZero p (η j)}
    let T₂ : Set (Fin k) := {j | ¬ IsDerivedCommonZero p (η j)}
    isolatedZeroSet p =
        Set.range (fun i ↦ (ξ i : ℍ[ℝ])) ∪ (⋃ j ∈ T₂, {isolatedRootFormula p (η j)}) ∧
      sphericalZeroSet p = ⋃ j ∈ T₁, conjClass (ofComplex (η j)) := by
  intro T₁ T₂
  let Rset : Set ℍ[ℝ] := Set.range (fun i ↦ (ξ i : ℍ[ℝ]))
  let Iset : Set ℍ[ℝ] := ⋃ j ∈ T₂, {isolatedRootFormula p (η j)}
  let Sset : Set ℍ[ℝ] := ⋃ j ∈ T₁, conjClass (ofComplex (η j))
  obtain ⟨_, hdisj_RS, hdisj_IS, _, _, _⟩ :=
    theorem1_disjoint_and_injective_of_isDiscriminantFactorization hp hfac
  have hfin : (Rset ∪ Iset).Finite := (Set.finite_range _).union
    ((Set.finite_range fun j ↦ isolatedRootFormula p (η j)).subset fun x hx ↦ by
      simp only [Iset, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hx
      obtain ⟨j, _, rfl⟩ := hx; exact ⟨j, rfl⟩)
  have hS : ∀ z ∈ Sset, z ∉ Set.range (algebraMap ℝ ℍ[ℝ]) ∧ conjClass z ⊆ Sset := fun z hz ↦ by
    simp only [Sset, Set.mem_iUnion, exists_prop] at hz; obtain ⟨j, hj, hmem⟩ := hz
    refine ⟨not_mem_range_algebraMap_of_mem_conjClass
      (mt ofComplex_mem_range_algebraMap_iff.mp (hfac.2.2.1 j)) hmem, fun w hw ↦ ?_⟩
    rw [conjClass_eq_of_mem hmem] at hw
    simp only [Sset, Set.mem_iUnion, exists_prop]; exact ⟨j, hj, hw⟩
  exact (sphericalZeroSet_and_isolatedZeroSet_of_zeroSet_eq_union
    (theorem1_zeroSet_of_isDiscriminantFactorization hp hfac)
    (Set.disjoint_union_left.mpr ⟨hdisj_RS, hdisj_IS⟩) hfin hS).symm

/-- **Isolated zero set (Theorem 1, indexed factorization form)**. -/
theorem theorem1_isolatedZeroSet_of_isDiscriminantFactorization {p : ℍ[ℝ][X]} (hp : p ≠ 0)
    {s k : ℕ} {ξ : Fin s → ℝ} {r : Fin s → ℕ} {η : Fin k → ℂ} {m : Fin k → ℕ}
    (hfac : IsDiscriminantFactorization p ξ r η m) :
    isolatedZeroSet p =
      Set.range (fun i ↦ (ξ i : ℍ[ℝ])) ∪
        (⋃ j ∈ {j | ¬ IsDerivedCommonZero p (η j)}, {isolatedRootFormula p (η j)}) :=
  (theorem1_sphericalAndIsolatedZeroSet_of_isDiscriminantFactorization hp hfac).1

/-- **Spherical zero set (Theorem 1, indexed factorization form)**. -/
theorem theorem1_sphericalZeroSet_of_isDiscriminantFactorization {p : ℍ[ℝ][X]} (hp : p ≠ 0)
    {s k : ℕ} {ξ : Fin s → ℝ} {r : Fin s → ℕ} {η : Fin k → ℂ} {m : Fin k → ℕ}
    (hfac : IsDiscriminantFactorization p ξ r η m) :
    sphericalZeroSet p =
      ⋃ j ∈ {j | IsDerivedCommonZero p (η j)}, conjClass (ofComplex (η j)) :=
  (theorem1_sphericalAndIsolatedZeroSet_of_isDiscriminantFactorization hp hfac).2

private lemma canonical_pieces_eq_of_pos_im {p : ℍ[ℝ][X]} (hp : p ≠ 0)
    {s k : ℕ} {ξ : Fin s → ℝ} {r : Fin s → ℕ} {η : Fin k → ℂ} {m : Fin k → ℕ}
    (hη_pos : ∀ j, 0 < (η j).im) (hfac : IsDiscriminantFactorization p ξ r η m) :
    Set.range (fun i ↦ (ξ i : ℍ[ℝ])) =
        ((fun t : ℝ ↦ (t : ℍ[ℝ])) '' {t : ℝ | (realDiscriminantPoly p).IsRoot t}) ∧
      (⋃ j ∈ {j | ¬ IsDerivedCommonZero p (η j)}, {isolatedRootFormula p (η j)}) =
        (isolatedRootFormula p ''
          {z : ℂ | 0 < z.im ∧ (discriminantPoly p).IsRoot z ∧ ¬ IsDerivedCommonZero p z}) ∧
      (⋃ j ∈ {j | IsDerivedCommonZero p (η j)}, conjClass (ofComplex (η j))) =
        ⋃ z ∈ {z : ℂ | 0 < z.im ∧ IsDerivedCommonZero p z}, conjClass (ofComplex z) := by
  have hη_root : ∀ j : Fin k, (discriminantPoly p).IsRoot (η j) := fun j ↦
    (hfac.eval_discriminantPoly_eq_zero_iff hp (η j)).mpr (Or.inr ⟨j, Or.inl rfl⟩)
  have him_find : ∀ z : ℂ, 0 < z.im → (discriminantPoly p).eval z = 0 → ∃ j, z = η j := by
    intro z hzpos hzroot
    rcases (hfac.eval_discriminantPoly_eq_zero_iff hp z).mp hzroot with ⟨i, hi⟩ | ⟨j, rfl | hj⟩
    · exfalso; have him := congrArg Complex.im hi; simp at him; linarith
    · exact ⟨j, rfl⟩
    · exfalso; have him := congrArg Complex.im hj
      simp only [Complex.star_def, Complex.conj_im] at him; linarith [hη_pos j]
  refine ⟨?_, ?_, ?_⟩
  · ext x; simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, Polynomial.IsRoot.def]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨ξ i, (hfac.eval_realDiscriminantPoly_eq_zero_iff hp (ξ i)).mpr ⟨i, rfl⟩,
        hi⟩,
      fun ⟨t, ht, hx⟩ ↦ let ⟨i, hi⟩ := (hfac.eval_realDiscriminantPoly_eq_zero_iff hp t).mp ht
        ⟨i, hi ▸ hx⟩⟩
  · ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_prop,
      Set.mem_image, Polynomial.IsRoot.def]
    exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨η j, ⟨hη_pos j, hη_root j, hj⟩, hx.symm⟩,
      fun ⟨z, ⟨hzpos, hzroot, hznot⟩, hx⟩ ↦ by
        obtain ⟨j, rfl⟩ := him_find z hzpos hzroot; exact ⟨j, hznot, hx.symm⟩⟩
  · ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨j, hj, hxj⟩ ↦ ⟨η j, ⟨hη_pos j, hj⟩, hxj⟩,
      fun ⟨z, ⟨hzpos, hz⟩, hxj⟩ ↦ by
        obtain ⟨j, rfl⟩ :=
          him_find z hzpos (eval_discriminantPoly_eq_zero_of_isDerivedCommonZero hz)
        exact ⟨j, hz, hxj⟩⟩

/-- **Canonical choice-free classification of `zeroSet p`**: for every nonzero simple
quaternionic polynomial $p \in \mathbb{H}[X]$,
$\mathrm{zeroSet}(p)$ is the union of the real roots of $\tilde{p}$, the isolated nonreal roots
`isolatedRootFormula p η` over upper-half-plane roots $\eta$ of $\tilde{p}$ with
`¬ IsDerivedCommonZero p η`, and the spherical conjugacy classes $[\eta]$ over upper-half-plane
`IsDerivedCommonZero p η`. -/
theorem zeroSet_eq_realRoots_union_isolated_union_spherical {p : ℍ[ℝ][X]} (hp : p ≠ 0) :
    zeroSet p =
      ((fun t : ℝ ↦ (t : ℍ[ℝ])) '' {t : ℝ | (realDiscriminantPoly p).IsRoot t}) ∪
        (isolatedRootFormula p ''
          {η : ℂ | 0 < η.im ∧ (discriminantPoly p).IsRoot η ∧ ¬ IsDerivedCommonZero p η}) ∪
        (⋃ η ∈ {η : ℂ | 0 < η.im ∧ IsDerivedCommonZero p η}, conjClass (ofComplex η)) := by
  obtain ⟨s, k, ξ, r, η, m, hη_pos, hfac⟩ := exists_isDiscriminantFactorization_pos_im hp
  obtain ⟨hreal, hiso, hsph⟩ := canonical_pieces_eq_of_pos_im hp hη_pos hfac
  rw [theorem1_zeroSet_of_isDiscriminantFactorization hp hfac, hreal, hiso, hsph]

/-- **Canonical choice-free classification of `isolatedZeroSet p` and `sphericalZeroSet p`**: for
every nonzero simple quaternionic polynomial $p \in \mathbb{H}[X]$, the isolated and spherical zero
sets admit exact formulas in terms of the real roots and upper-half-plane complex roots of
`discriminantPoly p`. -/
theorem isolatedZeroSet_and_sphericalZeroSet_eq_canonical {p : ℍ[ℝ][X]} (hp : p ≠ 0) :
    isolatedZeroSet p =
        ((fun t : ℝ ↦ (t : ℍ[ℝ])) '' {t : ℝ | (realDiscriminantPoly p).IsRoot t}) ∪
          (isolatedRootFormula p ''
            {η : ℂ | 0 < η.im ∧ (discriminantPoly p).IsRoot η ∧ ¬ IsDerivedCommonZero p η}) ∧
      sphericalZeroSet p =
        ⋃ η ∈ {η : ℂ | 0 < η.im ∧ IsDerivedCommonZero p η}, conjClass (ofComplex η) := by
  obtain ⟨s, k, ξ, r, η, m, hη_pos, hfac⟩ := exists_isDiscriminantFactorization_pos_im hp
  obtain ⟨hiso_set, hsph_set⟩ :=
    theorem1_sphericalAndIsolatedZeroSet_of_isDiscriminantFactorization hp hfac
  obtain ⟨hreal, hiso, hsph⟩ := canonical_pieces_eq_of_pos_im hp hη_pos hfac
  rw [hreal, hiso] at hiso_set; rw [hsph] at hsph_set
  exact ⟨hiso_set, hsph_set⟩

/-- **Canonical choice-free formula for `isolatedZeroSet p`**. -/
theorem isolatedZeroSet_eq_realRoots_union_isolated {p : ℍ[ℝ][X]} (hp : p ≠ 0) :
    isolatedZeroSet p =
      ((fun t : ℝ ↦ (t : ℍ[ℝ])) '' {t : ℝ | (realDiscriminantPoly p).IsRoot t}) ∪
        (isolatedRootFormula p ''
          {η : ℂ | 0 < η.im ∧ (discriminantPoly p).IsRoot η ∧ ¬ IsDerivedCommonZero p η}) :=
  (isolatedZeroSet_and_sphericalZeroSet_eq_canonical hp).1

/-- **Canonical choice-free formula for `sphericalZeroSet p`**. -/
theorem sphericalZeroSet_eq_iUnion_conjClass {p : ℍ[ℝ][X]} (hp : p ≠ 0) :
    sphericalZeroSet p =
      ⋃ η ∈ {η : ℂ | 0 < η.im ∧ IsDerivedCommonZero p η}, conjClass (ofComplex η) :=
  (isolatedZeroSet_and_sphericalZeroSet_eq_canonical hp).2

/-- **Normalized Equation `(2.2)` specialization**: for a nonzero simple
quaternionic polynomial $p \in \mathbb{H}[X]$ whose constant term satisfies $p_0 = 0$ or $p_0 = 1$,
its derived polynomials satisfy $(f_1(0) = 0 \vee f_1(0) = 1)$ and $f_2(0) = 0$, and any
`IsDiscriminantFactorization p ξ r η m` yields the exact disjoint decomposition of `zeroSet p`,
`isolatedZeroSet p`, and `sphericalZeroSet p`. -/
theorem theorem1_normalized_const {p : ℍ[ℝ][X]} (hp : p ≠ 0)
    (hconst : p.coeff 0 = 0 ∨ p.coeff 0 = 1) {s k : ℕ} {ξ : Fin s → ℝ} {r : Fin s → ℕ}
    {η : Fin k → ℂ} {m : Fin k → ℕ} (hfac : IsDiscriminantFactorization p ξ r η m) :
    let T₁ : Set (Fin k) := {j | IsDerivedCommonZero p (η j)}
    let T₂ : Set (Fin k) := {j | ¬ IsDerivedCommonZero p (η j)}
    ((derivedFst p).coeff 0 = 0 ∨ (derivedFst p).coeff 0 = 1) ∧ (derivedSnd p).coeff 0 = 0 ∧
      (zeroSet p = Set.range (fun i ↦ (ξ i : ℍ[ℝ])) ∪
        (⋃ j ∈ T₂, {isolatedRootFormula p (η j)}) ∪
        (⋃ j ∈ T₁, conjClass (ofComplex (η j)))) ∧
      (isolatedZeroSet p =
        Set.range (fun i ↦ (ξ i : ℍ[ℝ])) ∪ (⋃ j ∈ T₂, {isolatedRootFormula p (η j)})) ∧
      (sphericalZeroSet p = ⋃ j ∈ T₁, conjClass (ofComplex (η j))) :=
  ⟨hconst.elim (fun h0 ↦ Or.inl (by simp [h0])) (fun h1 ↦ Or.inr (by simp [h1])),
    hconst.elim (fun h0 ↦ by simp [h0]) (fun h1 ↦ by simp [h1]),
    theorem1_zeroSet_of_isDiscriminantFactorization hp hfac,
    theorem1_isolatedZeroSet_of_isDiscriminantFactorization hp hfac,
    theorem1_sphericalZeroSet_of_isDiscriminantFactorization hp hfac⟩

end Papers.arxiv_1109_2503

end
