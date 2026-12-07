module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, Chen Ling, Hong Yan, "Dual
   Quaternions and Dual Quaternion Vectors", arXiv:2111.04491, https://arxiv.org/abs/2111.04491.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04491.DualQuaternionMagnitude

import Mathlib.Tactic.Ring

/-!
# Norms, Inner Products, and Orthonormal Bases for Dual Quaternion Vectors

This module formalizes Section 6 of Liqun Qi, Chen Ling, and Hong Yan,
*Dual Quaternions and Dual Quaternion Vectors* (`arXiv:2111.04491`), inside
`namespace Papers.arxiv_2111_04491` under standard Lean axioms, building on
`Papers.arxiv_2111_04491.DualQuaternionMagnitude`:

1. **Realification and mixed product sum for quaternion vectors**: the linear equivalence
   `quatVecToReal : (Fin n → ℍ[ℝ]) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (4 * n))` preserving the
   component ordering $((x_1)_0, \dots, (x_n)_3)$, identification of `quatVecTwoNorm x` with
   `‖quatVecToReal n x‖`, the quaternion vector inner product `quatVecInner x y`, and
   Proposition 6.1 (`quatVecInner_add_quatVecInner_eq_coe`,
   `re_quatVecInner_add_quatVecInner_le`).
2. **Dual quaternion vectors and norm axioms**: standard and infinitesimal vector projections
   `vecFst` and `vecSnd`, and the norm predicate `IsDualQuatVecNorm`.
3. **The `1`-norm and `∞`-norm**: `dualVecOneNorm` (``) and `dualVecInftyNorm`
   (``, requiring `[NeZero n]`), together with Proposition 6.2
   (`isDualQuatVecNorm_dualVecOneNorm`, `isDualQuatVecNorm_dualVecInftyNorm`).
4. **The `2`-norm**: piecewise definition `dualVecTwoNorm` (`` and ``),
   Proposition 6.3 (`dualVecTwoNorm_eq_of_vecFst_ne_zero`,
   `dualVecTwoNorm_le_of_vecFst_ne_zero`), and Theorem 6.4 (`isDualQuatVecNorm_dualVecTwoNorm`).
5. **Norm comparison, orthogonality, unit vectors, and orthonormal bases**: the chain
   `dualVecInftyNorm x ≤ dualVecTwoNorm x ≤ dualVecOneNorm x`, `dualVecInner`, `IsOrthogonal`,
   `IsUnitDualQuatVec`, `dualVecInner_self_eq_one_iff_dualVecTwoNorm_eq_one`, `IsOrthonormalBasis`,
   and concrete `n = 2` non-vacuity witnesses (`dualVecNorm_strict_chain_witness`,
   `dualQuatOrthonormalBasis_witness`).

## Main declarations

- `quatCoordEquiv`, `quatVecToReal`, `quatVecTwoNorm`, `norm_quatVecToReal`,
  `quatVecTwoNorm_eq_norm_coords`, `inner_quatVecToReal`, `quatVecInner`,
  `quatVecInner_add_quatVecInner_eq_coe`, `re_quatVecInner_add_quatVecInner_le`
- `vecFst`, `vecSnd`, `vec_eq_inl_add_inr`, `IsDualQuatVecNorm`
- `dualVecOneNorm`, `dualVecInftyNorm`, `isDualQuatVecNorm_dualVecOneNorm`,
  `isDualQuatVecNorm_dualVecInftyNorm`, `isDualQuatVecNorm_dualVecOneNorm_and_dualVecInftyNorm`
- `dualVecTwoNorm`, `fst_dualVecTwoNorm`, `dualVecTwoNorm_sq`,
  `dualVecTwoNorm_eq_of_vecFst_ne_zero`, `dualVecTwoNorm_le_of_vecFst_ne_zero`,
  `dualVecTwoNorm_expansion_and_le`, `dualVecTwoNorm_nonneg`, `dualVecTwoNorm_eq_zero_iff`,
  `dualVecTwoNorm_smul`, `dualVecTwoNorm_add_le`, `isDualQuatVecNorm_dualVecTwoNorm`
- `dualVecInftyNorm_le_dualVecTwoNorm`, `dualVecTwoNorm_le_dualVecOneNorm`,
  `dualVecInner`, `IsOrthogonal`, `IsUnitDualQuatVec`,
  `dualVecInner_self_eq_one_iff_dualVecTwoNorm_eq_one`,
  `isUnitDualQuatVec_iff_dualVecInner_self_eq_one`, `IsOrthonormalBasis`,
  `dualVecNorm_strict_chain_witness`, `dualQuatOrthonormalBasis_witness`

## Source correspondence

- `main.tex`, Section 6 (*Norms of Dual Quaternion Vectors*,
  lines 444–673):
  - Realification $x^R \in \mathbb{R}^{4n}$, Euclidean $2$-norm $\|x\|_2$, and $x^* y$
    (lines 446–453): `quatCoordEquiv`, `quatVecToReal`, `quatVecToReal_def`,
    `quatVecToReal_apply_coord`, `quatVecTwoNorm`, `quatVecTwoNorm_def`, `norm_quatVecToReal`,
    `quatVecTwoNorm_eq_norm_coords`, `inner_quatVecToReal`, `quatVecInner`, `quatVecInner_def`.
  - Proposition 6.1 (``, lines 455–465): `quatVecInner_add_quatVecInner_eq_coe`,
    `quatVecInner_add_quatVecInner_re_eq`, `re_quatVecInner_add_quatVecInner_le`.
  - Standard/infinitesimal decomposition and norm axioms on $\mathbb{DQ}^n$ (lines 467–478):
    `vecFst`, `vecSnd`, `vec_eq_inl_add_inr`, `IsDualQuatVecNorm`, `isDualQuatVecNorm_def`.
  - $1$-norm ``, $\infty$-norm ``, and Proposition 6.2 (``,
    lines 480–508): `dualVecOneNorm`, `dualVecOneNorm_def`, `dualVecInftyNorm`,
    `dualVecInftyNorm_def`, `dualVecOneNorm_nonneg`, `dualVecOneNorm_eq_zero_iff`,
    `dualVecOneNorm_smul`, `dualVecOneNorm_add_le`, `isDualQuatVecNorm_dualVecOneNorm`,
    `dualVecInftyNorm_nonneg`, `dualVecInftyNorm_eq_zero_iff`, `dualVecInftyNorm_smul`,
    `dualVecInftyNorm_add_le`, `isDualQuatVecNorm_dualVecInftyNorm`,
    `isDualQuatVecNorm_dualVecOneNorm_and_dualVecInftyNorm`.
  - $2$-norm ``–`` (lines 511–518): `dualVecTwoNorm`, `dualVecTwoNorm_def`,
    `dualVecTwoNorm_of_vecFst_ne_zero`, `dualVecTwoNorm_of_vecFst_eq_zero`,
    `fst_dualVecTwoNorm`, `dualVecTwoNorm_sq`.
  - Proposition 6.3 (``, Equation ``, lines 520–553):
    `dualVecTwoNorm_eq_of_vecFst_ne_zero`, `dualVecTwoNorm_le_of_vecFst_ne_zero`,
    `dualVecTwoNorm_expansion_and_le`.
  - Theorem 6.4 (``, Equations ``–``, lines 555–668):
    `dualVecTwoNorm_nonneg`, `dualVecTwoNorm_eq_zero_iff`, `dualVecTwoNorm_smul`,
    `dualVecTwoNorm_add_le`, `isDualQuatVecNorm_dualVecTwoNorm`.
  - Norm equivalence, inner product, orthogonality, unit vectors, and orthonormal bases
    (lines 670–672): `dualVecInftyNorm_le_dualVecTwoNorm`, `dualVecTwoNorm_le_dualVecOneNorm`,
    `dualVecInner`, `dualVecInner_def`, `IsOrthogonal`, `isOrthogonal_def`,
    `isOrthogonal_symm`, `IsUnitDualQuatVec`, `isUnitDualQuatVec_def`,
    `dualVecInner_self_eq_one_iff_dualVecTwoNorm_eq_one`,
    `isUnitDualQuatVec_iff_dualVecInner_self_eq_one`, `IsOrthonormalBasis`,
    `isOrthonormalBasis_def`, `IsOrthonormalBasis.isUnitDualQuatVec`,
    `IsOrthonormalBasis.isOrthogonal`, `dualVecNorm_strict_chain_witness`,
    `dualQuatOrthonormalBasis_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open TrivSqZeroExt DualNumber Quaternion
open scoped DualNumber Quaternion Papers.arxiv_2111_04491

namespace Papers.arxiv_2111_04491

/-! ### 1. Quaternion vectors, realification, and Proposition 6.1 -/

section QuaternionVectors

/-- Coordinate bijection `Fin n × Fin 4 ≃ Fin (4 * n)` placing the four real parts of each
quaternion entry contiguously at indices `4 * i + 0, 4 * i + 1, 4 * i + 2, 4 * i + 3`. -/
def quatCoordEquiv (n : ℕ) : Fin n × Fin 4 ≃ Fin (4 * n) :=
  finProdFinEquiv.trans (Fin.castOrderIso (Nat.mul_comm n 4)).toEquiv

@[simp, grind =]
theorem quatCoordEquiv_apply_val (n : ℕ) (i : Fin n) (j : Fin 4) :
    (quatCoordEquiv n (i, j) : ℕ) = 4 * (i : ℕ) + (j : ℕ) := by
  simp [quatCoordEquiv, Nat.add_comm]

/-- Realification `x ↦ x^R` mapping `(Fin n → ℍ[ℝ])` linearly onto `EuclideanSpace ℝ (Fin (4 * n))`
with the component order `((x_0)_0, (x_0)_1, (x_0)_2, (x_0)_3, (x_1)_0, ...)`. -/
noncomputable def quatVecToReal (n : ℕ) :
    (Fin n → ℍ[ℝ]) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (4 * n)) where
  toFun x := WithLp.toLp 2 fun k ↦
    let p := (quatCoordEquiv n).symm k
    Quaternion.linearIsometryEquivTuple (x p.1) p.2
  invFun v i := Quaternion.linearIsometryEquivTuple.symm
    (WithLp.toLp 2 fun j ↦ v (quatCoordEquiv n (i, j)))
  left_inv x := by
    ext1 i
    apply Quaternion.linearIsometryEquivTuple.injective
    ext j
    simp only [PiLp.toLp_apply, LinearIsometryEquiv.apply_symm_apply, Equiv.symm_apply_apply]
  right_inv v := by
    ext k
    simp only [PiLp.toLp_apply, LinearIsometryEquiv.apply_symm_apply, Prod.mk.eta,
      Equiv.apply_symm_apply]
  map_add' x y := by
    ext k
    simp only [PiLp.add_apply, Pi.add_apply, map_add]
  map_smul' r x := by
    ext k
    simp only [PiLp.smul_apply, Pi.smul_apply, map_smul, RingHom.id_apply]

/-- Definitional unfolding of `quatVecToReal`. -/
theorem quatVecToReal_def (n : ℕ) (x : Fin n → ℍ[ℝ]) :
    quatVecToReal n x = WithLp.toLp 2 fun k ↦
      let p := (quatCoordEquiv n).symm k
      Quaternion.linearIsometryEquivTuple (x p.1) p.2 :=
  rfl

@[simp, grind =]
theorem quatVecToReal_apply_coord (n : ℕ) (x : Fin n → ℍ[ℝ]) (i : Fin n) (j : Fin 4) :
    quatVecToReal n x (quatCoordEquiv n (i, j)) = Quaternion.linearIsometryEquivTuple (x i) j := by
  simp only [quatVecToReal_def, PiLp.toLp_apply, Equiv.symm_apply_apply]

/-- Scalar (`0`-th) coordinate of the `i`-th block of `quatVecToReal n x`. -/
theorem quatVecToReal_apply_zero (n : ℕ) (x : Fin n → ℍ[ℝ]) (i : Fin n) :
    quatVecToReal n x (quatCoordEquiv n (i, 0)) = (x i).re := by
  simp [Quaternion.linearIsometryEquivTuple_apply]

/-- First imaginary (`1`-st) coordinate of the `i`-th block of `quatVecToReal n x`. -/
theorem quatVecToReal_apply_one (n : ℕ) (x : Fin n → ℍ[ℝ]) (i : Fin n) :
    quatVecToReal n x (quatCoordEquiv n (i, 1)) = (x i).imI := by
  simp [Quaternion.linearIsometryEquivTuple_apply]

/-- Second imaginary (`2`-nd) coordinate of the `i`-th block of `quatVecToReal n x`. -/
theorem quatVecToReal_apply_two (n : ℕ) (x : Fin n → ℍ[ℝ]) (i : Fin n) :
    quatVecToReal n x (quatCoordEquiv n (i, 2)) = (x i).imJ := by
  simp [Quaternion.linearIsometryEquivTuple_apply]

/-- Third imaginary (`3`-rd) coordinate of the `i`-th block of `quatVecToReal n x`. -/
theorem quatVecToReal_apply_three (n : ℕ) (x : Fin n → ℍ[ℝ]) (i : Fin n) :
    quatVecToReal n x (quatCoordEquiv n (i, 3)) = (x i).imK := by
  simp [Quaternion.linearIsometryEquivTuple_apply]

/-- Euclidean `2`-norm `‖x‖_2 = √(∑ i, ‖x i‖ ^ 2)` on quaternion vectors `Fin n → ℍ[ℝ]`. -/
noncomputable def quatVecTwoNorm {n : ℕ} (x : Fin n → ℍ[ℝ]) : ℝ :=
  √(∑ i, ‖x i‖ ^ 2)

/-- Definitional unfolding of `quatVecTwoNorm`. -/
theorem quatVecTwoNorm_def {n : ℕ} (x : Fin n → ℍ[ℝ]) :
    quatVecTwoNorm x = √(∑ i, ‖x i‖ ^ 2) :=
  rfl

/-- `quatVecTwoNorm x` coincides with the Euclidean norm `‖quatVecToReal n x‖` on `ℝ^{4n}`. -/
@[simp, grind =]
theorem norm_quatVecToReal {n : ℕ} (x : Fin n → ℍ[ℝ]) :
    ‖quatVecToReal n x‖ = quatVecTwoNorm x := by
  rw [quatVecTwoNorm_def, EuclideanSpace.norm_eq]
  congr 1
  calc ∑ k : Fin (4 * n), ‖quatVecToReal n x k‖ ^ 2
      = ∑ p : Fin n × Fin 4, ‖quatVecToReal n x (quatCoordEquiv n p)‖ ^ 2 := by
        exact (Fintype.sum_equiv (quatCoordEquiv n) _ _ fun p ↦ rfl).symm
    _ = ∑ i : Fin n, ∑ j : Fin 4, ‖Quaternion.linearIsometryEquivTuple (x i) j‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [quatVecToReal_apply_coord]
    _ = ∑ i : Fin n, ‖Quaternion.linearIsometryEquivTuple (x i)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq]
    _ = ∑ i : Fin n, ‖x i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [LinearIsometryEquiv.norm_map]

/-- Coordinate expansion of `quatVecTwoNorm x` in terms of all `4 * n` real components. -/
theorem quatVecTwoNorm_eq_norm_coords {n : ℕ} (x : Fin n → ℍ[ℝ]) :
    quatVecTwoNorm x =
      √(∑ i, ((x i).re ^ 2 + (x i).imI ^ 2 + (x i).imJ ^ 2 + (x i).imK ^ 2)) := by
  rw [quatVecTwoNorm_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (norm_and_star_properties (x i) (x i)).2.1.2.2

/-- Nonnegativity of `quatVecTwoNorm`. -/
theorem quatVecTwoNorm_nonneg {n : ℕ} (x : Fin n → ℍ[ℝ]) : 0 ≤ quatVecTwoNorm x := by
  rw [← norm_quatVecToReal]
  exact norm_nonneg _

/-- Squaring `quatVecTwoNorm x` gives `∑ i, ‖x i‖ ^ 2`. -/
@[simp, grind =]
theorem quatVecTwoNorm_sq {n : ℕ} (x : Fin n → ℍ[ℝ]) :
    quatVecTwoNorm x ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  rw [quatVecTwoNorm_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Definiteness of `quatVecTwoNorm`: `quatVecTwoNorm x = 0 ↔ x = 0`. -/
@[simp, grind =]
theorem quatVecTwoNorm_eq_zero_iff {n : ℕ} (x : Fin n → ℍ[ℝ]) :
    quatVecTwoNorm x = 0 ↔ x = 0 := by
  rw [← norm_quatVecToReal, norm_eq_zero,
    map_eq_zero_iff (quatVecToReal n) (quatVecToReal n).injective]

private theorem quatVecTwoNorm_pos_of_ne_zero {n : ℕ} {x : Fin n → ℍ[ℝ]} (hx : x ≠ 0) :
    0 < quatVecTwoNorm x :=
  lt_of_le_of_ne (quatVecTwoNorm_nonneg x) fun h ↦ hx ((quatVecTwoNorm_eq_zero_iff x).mp h.symm)

/-- Triangle inequality for `quatVecTwoNorm`. -/
theorem quatVecTwoNorm_add_le {n : ℕ} (x y : Fin n → ℍ[ℝ]) :
    quatVecTwoNorm (x + y) ≤ quatVecTwoNorm x + quatVecTwoNorm y := by
  rw [← norm_quatVecToReal, ← norm_quatVecToReal, ← norm_quatVecToReal, map_add]
  exact norm_add_le _ _

/-- The real inner product of `quatVecToReal n x` and `quatVecToReal n y` equals the sum of
quaternion real inner products `∑ i, inner ℝ (x i) (y i)`. -/
theorem inner_quatVecToReal {n : ℕ} (x y : Fin n → ℍ[ℝ]) :
    inner ℝ (quatVecToReal n x) (quatVecToReal n y) = ∑ i, inner ℝ (x i) (y i) := by
  rw [PiLp.inner_apply]
  calc ∑ k : Fin (4 * n), inner ℝ (quatVecToReal n x k) (quatVecToReal n y k)
      = ∑ p : Fin n × Fin 4,
          inner ℝ (quatVecToReal n x (quatCoordEquiv n p))
            (quatVecToReal n y (quatCoordEquiv n p)) := by
        exact (Fintype.sum_equiv (quatCoordEquiv n) _ _ fun p ↦ rfl).symm
    _ = ∑ i : Fin n, ∑ j : Fin 4,
          inner ℝ (Quaternion.linearIsometryEquivTuple (x i) j)
            (Quaternion.linearIsometryEquivTuple (y i) j) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [quatVecToReal_apply_coord, quatVecToReal_apply_coord]
    _ = ∑ i : Fin n,
          inner ℝ (Quaternion.linearIsometryEquivTuple (x i))
            (Quaternion.linearIsometryEquivTuple (y i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [PiLp.inner_apply]
    _ = ∑ i : Fin n, inner ℝ (x i) (y i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact LinearIsometryEquiv.inner_map_map Quaternion.linearIsometryEquivTuple (x i) (y i)

/-- Quaternion vector inner product `x^* y = ∑ i, star (x i) * y i` on `Fin n → ℍ[ℝ]`. -/
def quatVecInner {n : ℕ} (x y : Fin n → ℍ[ℝ]) : ℍ[ℝ] :=
  ∑ i, star (x i) * y i

/-- Definitional unfolding of `quatVecInner`. -/
theorem quatVecInner_def {n : ℕ} (x y : Fin n → ℍ[ℝ]) :
    quatVecInner x y = ∑ i, star (x i) * y i :=
  rfl

/-- Exact real scalar identification of the symmetric mixed product sum
`quatVecInner x y + quatVecInner y x`. -/
theorem quatVecInner_add_quatVecInner_eq_coe {n : ℕ} (x y : Fin n → ℍ[ℝ]) :
    quatVecInner x y + quatVecInner y x =
      ((2 * inner ℝ (quatVecToReal n x) (quatVecToReal n y) : ℝ) : ℍ[ℝ]) := by
  rw [quatVecInner_def, quatVecInner_def, ← Finset.sum_add_distrib, inner_quatVecToReal,
    Finset.mul_sum]
  calc ∑ i : Fin n, (star (x i) * y i + star (y i) * x i)
      = ∑ i : Fin n, ((2 * inner ℝ (x i) (y i) : ℝ) : ℍ[ℝ]) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact star_mul_add_star_mul_eq_two_inner (x i) (y i)
    _ = ((∑ i : Fin n, 2 * inner ℝ (x i) (y i) : ℝ) : ℍ[ℝ]) := by
        simp only [← algebraMap_def]
        exact (map_sum (algebraMap ℝ ℍ[ℝ]) _ _).symm

/-- Scalar-part identity `(quatVecInner x y + quatVecInner y x).re = 2 * ⟪x^R, y^R⟫`. -/
theorem quatVecInner_add_quatVecInner_re_eq {n : ℕ} (x y : Fin n → ℍ[ℝ]) :
    (quatVecInner x y + quatVecInner y x).re =
      2 * inner ℝ (quatVecToReal n x) (quatVecToReal n y) := by
  rw [quatVecInner_add_quatVecInner_eq_coe, re_coe]

/-- For quaternion vectors `x, y : Fin n → ℍ[ℝ]`, the real scalar `x^* y + y^* x` satisfies
`(quatVecInner x y + quatVecInner y x).re ≤ 2 * quatVecTwoNorm x * quatVecTwoNorm y`. -/
theorem re_quatVecInner_add_quatVecInner_le {n : ℕ} (x y : Fin n → ℍ[ℝ]) :
    (quatVecInner x y + quatVecInner y x).re ≤ 2 * quatVecTwoNorm x * quatVecTwoNorm y := by
  rw [quatVecInner_add_quatVecInner_re_eq, ← norm_quatVecToReal, ← norm_quatVecToReal, mul_assoc]
  exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by norm_num)

end QuaternionVectors

/-! ### 2. Dual quaternion vectors and norm axioms -/

section DualQuatVecPreliminaries

/-- Standard (primal) quaternion vector part `x_{st}` of a dual quaternion vector `x`. -/
def vecFst {n : ℕ} (x : Fin n → ℍ[ℝ][ε]) : Fin n → ℍ[ℝ] :=
  fun i ↦ (x i).fst

/-- Infinitesimal (dual) quaternion vector part `x_{\mathcal{I}}` of a dual quaternion vector
`x`. -/
def vecSnd {n : ℕ} (x : Fin n → ℍ[ℝ][ε]) : Fin n → ℍ[ℝ] :=
  fun i ↦ (x i).snd

/-- Definitional unfolding of `vecFst`. -/
theorem vecFst_def {n : ℕ} (x : Fin n → ℍ[ℝ][ε]) : vecFst x = fun i ↦ (x i).fst :=
  rfl

/-- Definitional unfolding of `vecSnd`. -/
theorem vecSnd_def {n : ℕ} (x : Fin n → ℍ[ℝ][ε]) : vecSnd x = fun i ↦ (x i).snd :=
  rfl

@[simp, grind =]
theorem vecFst_apply {n : ℕ} (x : Fin n → ℍ[ℝ][ε]) (i : Fin n) : vecFst x i = (x i).fst :=
  rfl

@[simp, grind =]
theorem vecSnd_apply {n : ℕ} (x : Fin n → ℍ[ℝ][ε]) (i : Fin n) : vecSnd x i = (x i).snd :=
  rfl

@[simp, grind =]
theorem vecFst_zero {n : ℕ} : vecFst (0 : Fin n → ℍ[ℝ][ε]) = 0 :=
  rfl

@[simp, grind =]
theorem vecSnd_zero {n : ℕ} : vecSnd (0 : Fin n → ℍ[ℝ][ε]) = 0 :=
  rfl

@[simp, grind =]
theorem vecFst_add {n : ℕ} (x y : Fin n → ℍ[ℝ][ε]) :
    vecFst (x + y) = vecFst x + vecFst y :=
  rfl

@[simp, grind =]
theorem vecSnd_add {n : ℕ} (x y : Fin n → ℍ[ℝ][ε]) :
    vecSnd (x + y) = vecSnd x + vecSnd y :=
  rfl

/-- Standard part of left scalar multiplication `q • x` is `q.fst • vecFst x` (entrywise
`q.fst * (x i).fst`). -/
@[simp, grind =]
theorem vecFst_smul {n : ℕ} (q : ℍ[ℝ][ε]) (x : Fin n → ℍ[ℝ][ε]) :
    vecFst (q • x) = q.fst • vecFst x := by
  ext1 i
  exact fst_mul q (x i)

/-- Every dual quaternion vector decomposes entrywise as `inl (vecFst x i) + inr (vecSnd x i)`. -/
theorem vec_eq_inl_add_inr {n : ℕ} (x : Fin n → ℍ[ℝ][ε]) (i : Fin n) :
    x i = inl (vecFst x i) + inr (vecSnd x i) :=
  (inl_fst_add_inr_snd_eq (x i)).symm

/-- Extensionality characterization of dual quaternion vectors via `vecFst` and `vecSnd`. -/
theorem vec_ext_iff {n : ℕ} {x y : Fin n → ℍ[ℝ][ε]} :
    x = y ↔ vecFst x = vecFst y ∧ vecSnd x = vecSnd y := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨hf, hs⟩
    ext i
    · exact congrArg (fun f ↦ (f i).re) hf
    · exact congrArg (fun f ↦ (f i).imI) hf
    · exact congrArg (fun f ↦ (f i).imJ) hf
    · exact congrArg (fun f ↦ (f i).imK) hf
    · exact congrArg (fun f ↦ (f i).re) hs
    · exact congrArg (fun f ↦ (f i).imI) hs
    · exact congrArg (fun f ↦ (f i).imJ) hs
    · exact congrArg (fun f ↦ (f i).imK) hs

/-- Norm axioms for a dual-number-valued function `v : (Fin n → ℍ[ℝ][ε]) → ℝ[ε]`:
positivity and definiteness, homogeneity under left multiplication by `q : ℍ[ℝ][ε]`, and the
triangle inequality. -/
def IsDualQuatVecNorm {n : ℕ} (v : (Fin n → ℍ[ℝ][ε]) → ℝ[ε]) : Prop :=
  (∀ x, 0 ≤ v x ∧ (v x = 0 ↔ x = 0)) ∧
    (∀ (q : ℍ[ℝ][ε]) (x : Fin n → ℍ[ℝ][ε]), v (q • x) = dualMagnitude q * v x) ∧
    (∀ x y, v (x + y) ≤ v x + v y)

/-- Definitional unfolding of `IsDualQuatVecNorm`. -/
theorem isDualQuatVecNorm_def {n : ℕ} (v : (Fin n → ℍ[ℝ][ε]) → ℝ[ε]) :
    IsDualQuatVecNorm v ↔
      (∀ x, 0 ≤ v x ∧ (v x = 0 ↔ x = 0)) ∧
        (∀ (q : ℍ[ℝ][ε]) (x : Fin n → ℍ[ℝ][ε]), v (q • x) = dualMagnitude q * v x) ∧
        (∀ x y, v (x + y) ≤ v x + v y) :=
  Iff.rfl

/-- Nonnegativity extracted from `IsDualQuatVecNorm`. -/
theorem IsDualQuatVecNorm.nonneg {n : ℕ} {v : (Fin n → ℍ[ℝ][ε]) → ℝ[ε]}
    (hv : IsDualQuatVecNorm v) (x : Fin n → ℍ[ℝ][ε]) : 0 ≤ v x :=
  (hv.1 x).1

/-- Definiteness extracted from `IsDualQuatVecNorm`. -/
theorem IsDualQuatVecNorm.eq_zero_iff {n : ℕ} {v : (Fin n → ℍ[ℝ][ε]) → ℝ[ε]}
    (hv : IsDualQuatVecNorm v) (x : Fin n → ℍ[ℝ][ε]) : v x = 0 ↔ x = 0 :=
  (hv.1 x).2

/-- Absolute homogeneity extracted from `IsDualQuatVecNorm`. -/
theorem IsDualQuatVecNorm.smul {n : ℕ} {v : (Fin n → ℍ[ℝ][ε]) → ℝ[ε]}
    (hv : IsDualQuatVecNorm v) (q : ℍ[ℝ][ε]) (x : Fin n → ℍ[ℝ][ε]) :
    v (q • x) = dualMagnitude q * v x :=
  hv.2.1 q x

/-- Triangle inequality extracted from `IsDualQuatVecNorm`. -/
theorem IsDualQuatVecNorm.add_le {n : ℕ} {v : (Fin n → ℍ[ℝ][ε]) → ℝ[ε]}
    (hv : IsDualQuatVecNorm v) (x y : Fin n → ℍ[ℝ][ε]) : v (x + y) ≤ v x + v y :=
  hv.2.2 x y

end DualQuatVecPreliminaries

/-! ### 3. The 1-norm, ∞-norm, and Proposition 6.2 -/

section OneAndInftyNorms

/-- Dual quaternion vector `1`-norm `‖x‖_1 = ∑ i, dualMagnitude (x i)`. -/
noncomputable def dualVecOneNorm {n : ℕ} (x : Fin n → ℍ[ℝ][ε]) : ℝ[ε] :=
  ∑ i, dualMagnitude (x i)

/-- Definitional unfolding of `dualVecOneNorm`. -/
theorem dualVecOneNorm_def {n : ℕ} (x : Fin n → ℍ[ℝ][ε]) :
    dualVecOneNorm x = ∑ i, dualMagnitude (x i) :=
  rfl

@[simp, grind =]
theorem dualVecOneNorm_zero {n : ℕ} : dualVecOneNorm (0 : Fin n → ℍ[ℝ][ε]) = 0 := by
  simp [dualVecOneNorm_def]

/-- Standard coordinate `(dualVecOneNorm x).fst = ∑ i, ‖(x i).fst‖`. -/
@[simp, grind =]
theorem fst_dualVecOneNorm {n : ℕ} (x : Fin n → ℍ[ℝ][ε]) :
    (dualVecOneNorm x).fst = ∑ i, ‖(x i).fst‖ := by
  rw [dualVecOneNorm_def]
  change (fstHom ℝ ℝ ℝ) (∑ i, dualMagnitude (x i)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ fst_dualMagnitude (x i)

/-- Evaluation of `dualVecOneNorm x` when `vecFst x = 0`. -/
theorem dualVecOneNorm_of_vecFst_eq_zero {n : ℕ} {x : Fin n → ℍ[ℝ][ε]} (hx : vecFst x = 0) :
    dualVecOneNorm x = inr (∑ i, ‖(x i).snd‖) := by
  rw [dualVecOneNorm_def]
  have hterm : ∀ i : Fin n, dualMagnitude (x i) = inr ‖(x i).snd‖ := fun i ↦ by
    have hi : IsInfinitesimal (x i) := isInfinitesimal_iff.mpr (congrFun hx i)
    exact dualMagnitude_of_isInfinitesimal hi
  simp_rw [hterm]
  induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.sum_cons, Finset.sum_cons, ih, inr_add]

/-- Nonnegativity of `dualVecOneNorm`. -/
theorem dualVecOneNorm_nonneg {n : ℕ} (x : Fin n → ℍ[ℝ][ε]) : 0 ≤ dualVecOneNorm x := by
  rw [dualVecOneNorm_def]
  exact Finset.sum_nonneg fun i _ ↦ dualMagnitude_nonneg (x i)

/-- Definiteness of `dualVecOneNorm`: `dualVecOneNorm x = 0 ↔ x = 0`. -/
@[simp, grind =]
theorem dualVecOneNorm_eq_zero_iff {n : ℕ} (x : Fin n → ℍ[ℝ][ε]) :
    dualVecOneNorm x = 0 ↔ x = 0 := by
  rw [dualVecOneNorm_def]
  constructor
  · intro h
    have hzero : ∀ i ∈ (Finset.univ : Finset (Fin n)), dualMagnitude (x i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ dualMagnitude_nonneg (x i)).mp h
    ext1 i
    exact (dualMagnitude_eq_zero_iff (x i)).mp (hzero i (Finset.mem_univ i))
  · rintro rfl
    simp

/-- Homogeneity of `dualVecOneNorm` under left scalar multiplication by `q : ℍ[ℝ][ε]`. -/
theorem dualVecOneNorm_smul {n : ℕ} (q : ℍ[ℝ][ε]) (x : Fin n → ℍ[ℝ][ε]) :
    dualVecOneNorm (q • x) = dualMagnitude q * dualVecOneNorm x := by
  simp only [dualVecOneNorm_def, Pi.smul_apply, smul_eq_mul, dualMagnitude_mul, ← Finset.mul_sum]

/-- Triangle inequality for `dualVecOneNorm`. -/
theorem dualVecOneNorm_add_le {n : ℕ} (x y : Fin n → ℍ[ℝ][ε]) :
    dualVecOneNorm (x + y) ≤ dualVecOneNorm x + dualVecOneNorm y := by
  simp only [dualVecOneNorm_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ dualMagnitude_add_le (x i) (y i)

/-- The dual quaternion vector `1`-norm `dualVecOneNorm` satisfies `IsDualQuatVecNorm`. -/
theorem isDualQuatVecNorm_dualVecOneNorm {n : ℕ} :
    IsDualQuatVecNorm (dualVecOneNorm (n := n)) :=
  ⟨fun x ↦ ⟨dualVecOneNorm_nonneg x, dualVecOneNorm_eq_zero_iff x⟩,
    dualVecOneNorm_smul, dualVecOneNorm_add_le⟩

/-- Dual quaternion vector `∞`-norm `‖x‖_∞ = max_{i} dualMagnitude (x i)` for positive
dimension (`[NeZero n]`). -/
noncomputable def dualVecInftyNorm {n : ℕ} [NeZero n] (x : Fin n → ℍ[ℝ][ε]) : ℝ[ε] :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ dualMagnitude (x i)

/-- Definitional unfolding of `dualVecInftyNorm`. -/
theorem dualVecInftyNorm_def {n : ℕ} [NeZero n] (x : Fin n → ℍ[ℝ][ε]) :
    dualVecInftyNorm x = Finset.univ.sup' Finset.univ_nonempty fun i ↦ dualMagnitude (x i) :=
  rfl

/-- Every coordinate magnitude is bounded above by `dualVecInftyNorm x`. -/
theorem le_dualVecInftyNorm {n : ℕ} [NeZero n] (x : Fin n → ℍ[ℝ][ε]) (i : Fin n) :
    dualMagnitude (x i) ≤ dualVecInftyNorm x :=
  Finset.le_sup' (fun j ↦ dualMagnitude (x j)) (Finset.mem_univ i)

/-- Characterization of upper bounds on `dualVecInftyNorm x`. -/
theorem dualVecInftyNorm_le_iff {n : ℕ} [NeZero n] {x : Fin n → ℍ[ℝ][ε]} {a : ℝ[ε]} :
    dualVecInftyNorm x ≤ a ↔ ∀ i, dualMagnitude (x i) ≤ a := by
  rw [dualVecInftyNorm_def, Finset.sup'_le_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

@[simp, grind =]
theorem dualVecInftyNorm_zero {n : ℕ} [NeZero n] :
    dualVecInftyNorm (0 : Fin n → ℍ[ℝ][ε]) = 0 := by
  rw [dualVecInftyNorm_def]
  exact Finset.sup'_eq_of_forall Finset.univ_nonempty _ fun i _ ↦ by simp

/-- Nonnegativity of `dualVecInftyNorm`. -/
theorem dualVecInftyNorm_nonneg {n : ℕ} [NeZero n] (x : Fin n → ℍ[ℝ][ε]) :
    0 ≤ dualVecInftyNorm x :=
  (dualMagnitude_nonneg (x 0)).trans (le_dualVecInftyNorm x 0)

/-- Definiteness of `dualVecInftyNorm`: `dualVecInftyNorm x = 0 ↔ x = 0`. -/
@[simp, grind =]
theorem dualVecInftyNorm_eq_zero_iff {n : ℕ} [NeZero n] (x : Fin n → ℍ[ℝ][ε]) :
    dualVecInftyNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hle : dualVecInftyNorm x ≤ 0 := h.le
    rw [dualVecInftyNorm_le_iff] at hle
    ext1 i
    exact (dualMagnitude_eq_zero_iff (x i)).mp
      (le_antisymm (hle i) (dualMagnitude_nonneg (x i)))
  · rintro rfl
    exact dualVecInftyNorm_zero

/-- Homogeneity of `dualVecInftyNorm` under left scalar multiplication by `q : ℍ[ℝ][ε]`. -/
theorem dualVecInftyNorm_smul {n : ℕ} [NeZero n] (q : ℍ[ℝ][ε]) (x : Fin n → ℍ[ℝ][ε]) :
    dualVecInftyNorm (q • x) = dualMagnitude q * dualVecInftyNorm x := by
  have hq : 0 ≤ dualMagnitude q := dualMagnitude_nonneg q
  apply le_antisymm
  · rw [dualVecInftyNorm_le_iff]
    intro i
    rw [Pi.smul_apply, smul_eq_mul, dualMagnitude_mul]
    exact mul_le_mul_of_nonneg_left (le_dualVecInftyNorm x i) hq
  · obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ dualMagnitude (x i)
    have hsup : dualVecInftyNorm x = dualMagnitude (x i₀) := by
      simpa only [dualVecInftyNorm_def] using hi₀
    rw [hsup, ← dualMagnitude_mul]
    exact le_dualVecInftyNorm (q • x) i₀

/-- Triangle inequality for `dualVecInftyNorm`. -/
theorem dualVecInftyNorm_add_le {n : ℕ} [NeZero n] (x y : Fin n → ℍ[ℝ][ε]) :
    dualVecInftyNorm (x + y) ≤ dualVecInftyNorm x + dualVecInftyNorm y := by
  rw [dualVecInftyNorm_le_iff]
  intro i
  calc dualMagnitude ((x + y) i)
      ≤ dualMagnitude (x i) + dualMagnitude (y i) := dualMagnitude_add_le (x i) (y i)
    _ ≤ dualVecInftyNorm x + dualVecInftyNorm y :=
        add_le_add (le_dualVecInftyNorm x i) (le_dualVecInftyNorm y i)

/-- The dual quaternion vector `∞`-norm `dualVecInftyNorm` satisfies `IsDualQuatVecNorm`. -/
theorem isDualQuatVecNorm_dualVecInftyNorm {n : ℕ} [NeZero n] :
    IsDualQuatVecNorm (dualVecInftyNorm (n := n)) :=
  ⟨fun x ↦ ⟨dualVecInftyNorm_nonneg x, dualVecInftyNorm_eq_zero_iff x⟩,
    dualVecInftyNorm_smul, dualVecInftyNorm_add_le⟩

/-- Both `dualVecOneNorm` and `dualVecInftyNorm` satisfy `IsDualQuatVecNorm` when `[NeZero n]`. -/
theorem isDualQuatVecNorm_dualVecOneNorm_and_dualVecInftyNorm {n : ℕ} [NeZero n] :
    IsDualQuatVecNorm (dualVecOneNorm (n := n)) ∧
      IsDualQuatVecNorm (dualVecInftyNorm (n := n)) :=
  ⟨isDualQuatVecNorm_dualVecOneNorm, isDualQuatVecNorm_dualVecInftyNorm⟩

end OneAndInftyNorms

/-! ### 4. The 2-norm, Proposition 6.3, and Theorem 6.4 -/

section TwoNorm

/-- Dual quaternion vector `2`-norm: when `vecFst x ≠ 0`, `sqrt (∑ i, dualMagnitude (x i) ^ 2)`;
when `vecFst x = 0`, `inr √(∑ i, ‖(x i).snd‖ ^ 2)`. -/
noncomputable def dualVecTwoNorm {n : ℕ} (x : Fin n → ℍ[ℝ][ε]) : ℝ[ε] :=
  if vecFst x ≠ 0 then
    sqrt (∑ i, dualMagnitude (x i) ^ 2)
  else
    inr (quatVecTwoNorm (vecSnd x))

/-- Definitional unfolding of `dualVecTwoNorm`. -/
theorem dualVecTwoNorm_def {n : ℕ} (x : Fin n → ℍ[ℝ][ε]) :
    dualVecTwoNorm x =
      if vecFst x ≠ 0 then
        sqrt (∑ i, dualMagnitude (x i) ^ 2)
      else
        inr (quatVecTwoNorm (vecSnd x)) :=
  rfl

/-- Appreciable branch formula for `dualVecTwoNorm`. -/
theorem dualVecTwoNorm_of_vecFst_ne_zero {n : ℕ} {x : Fin n → ℍ[ℝ][ε]} (hx : vecFst x ≠ 0) :
    dualVecTwoNorm x = sqrt (∑ i, dualMagnitude (x i) ^ 2) :=
  ite_eq_left hx

/-- Infinitesimal branch formula for `dualVecTwoNorm`. -/
theorem dualVecTwoNorm_of_vecFst_eq_zero {n : ℕ} {x : Fin n → ℍ[ℝ][ε]} (hx : vecFst x = 0) :
    dualVecTwoNorm x = inr (quatVecTwoNorm (vecSnd x)) :=
  ite_eq_right (not_not.mpr hx)

@[simp, grind =]
theorem dualVecTwoNorm_zero {n : ℕ} : dualVecTwoNorm (0 : Fin n → ℍ[ℝ][ε]) = 0 := by
  rw [dualVecTwoNorm_of_vecFst_eq_zero vecFst_zero]
  simp

private theorem fst_sum_dualNormSq {n : ℕ} (x : Fin n → ℍ[ℝ][ε]) :
    (∑ i, dualNormSq (x i)).fst = quatVecTwoNorm (vecFst x) ^ 2 := by
  rw [quatVecTwoNorm_sq]
  change (fstHom ℝ ℝ ℝ) (∑ i, dualNormSq (x i)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ fst_dualNormSq (x i)

private theorem snd_sum_dualNormSq {n : ℕ} (x : Fin n → ℍ[ℝ][ε]) :
    (∑ i, dualNormSq (x i)).snd =
      2 * inner ℝ (quatVecToReal n (vecFst x)) (quatVecToReal n (vecSnd x)) := by
  rw [inner_quatVecToReal, Finset.mul_sum]
  induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    simp only [Finset.sum_cons, snd_add, snd_dualNormSq_eq_two_inner, vecFst_apply, vecSnd_apply,
      ih]

private theorem sum_dualNormSq_fst_pos_of_vecFst_ne_zero {n : ℕ} {x : Fin n → ℍ[ℝ][ε]}
    (hx : vecFst x ≠ 0) : 0 < (∑ i, dualNormSq (x i)).fst := by
  rw [fst_sum_dualNormSq]
  exact sq_pos_of_pos (quatVecTwoNorm_pos_of_ne_zero hx)

/-- Standard coordinate `(dualVecTwoNorm x).fst = quatVecTwoNorm (vecFst x)` for every
`x : Fin n → ℍ[ℝ][ε]`. -/
@[simp, grind =]
theorem fst_dualVecTwoNorm {n : ℕ} (x : Fin n → ℍ[ℝ][ε]) :
    (dualVecTwoNorm x).fst = quatVecTwoNorm (vecFst x) := by
  by_cases hx : vecFst x = 0
  · rw [dualVecTwoNorm_of_vecFst_eq_zero hx, hx, fst_inr,
      (quatVecTwoNorm_eq_zero_iff (0 : Fin n → ℍ[ℝ])).mpr rfl]
  · rw [dualVecTwoNorm_of_vecFst_ne_zero hx]
    simp_rw [dualMagnitude_sq]
    have hpos := sum_dualNormSq_fst_pos_of_vecFst_ne_zero hx
    rw [fst_sqrt hpos.le, fst_sum_dualNormSq, Real.sqrt_sq (quatVecTwoNorm_nonneg _)]

/-- Unconditional squaring identity `dualVecTwoNorm x ^ 2 = ∑ i, dualNormSq (x i)`. -/
@[simp, grind =]
theorem dualVecTwoNorm_sq {n : ℕ} (x : Fin n → ℍ[ℝ][ε]) :
    dualVecTwoNorm x ^ 2 = ∑ i, dualNormSq (x i) := by
  by_cases hx : vecFst x = 0
  · rw [dualVecTwoNorm_of_vecFst_eq_zero hx, sq, inr_mul_inr]
    symm
    have hterm : ∀ i : Fin n, dualNormSq (x i) = 0 := fun i ↦ by
      have hi : IsInfinitesimal (x i) := isInfinitesimal_iff.mpr (congrFun hx i)
      exact (dualNormSq_eq_zero_iff_isInfinitesimal (x i)).mpr hi
    simp [hterm]
  · rw [dualVecTwoNorm_of_vecFst_ne_zero hx]
    simp_rw [dualMagnitude_sq]
    exact sq_sqrt_of_eq_zero_or_fst_pos (Or.inr (sum_dualNormSq_fst_pos_of_vecFst_ne_zero hx))

/-- Expansion of `dualVecTwoNorm x` whenever `vecFst x ≠ 0`:
`dualVecTwoNorm x = inl (quatVecTwoNorm (vecFst x)) + inr (inner ℝ (quatVecToReal n (vecFst x))
(quatVecToReal n (vecSnd x)) / quatVecTwoNorm (vecFst x))`. -/
theorem dualVecTwoNorm_eq_of_vecFst_ne_zero {n : ℕ} {x : Fin n → ℍ[ℝ][ε]} (hx : vecFst x ≠ 0) :
    dualVecTwoNorm x =
      inl (quatVecTwoNorm (vecFst x)) +
        inr (inner ℝ (quatVecToReal n (vecFst x)) (quatVecToReal n (vecSnd x)) /
          quatVecTwoNorm (vecFst x)) := by
  rw [dualVecTwoNorm_of_vecFst_ne_zero hx]
  simp_rw [dualMagnitude_sq]
  have hpos := sum_dualNormSq_fst_pos_of_vecFst_ne_zero hx
  have hnorm_pos : 0 < quatVecTwoNorm (vecFst x) := quatVecTwoNorm_pos_of_ne_zero hx
  rw [sqrt_of_fst_pos hpos, fst_sum_dualNormSq, snd_sum_dualNormSq,
    Real.sqrt_sq hnorm_pos.le, mul_div_mul_left _ _ two_ne_zero]

/-- Infinitesimal coordinate of `dualVecTwoNorm x` when `vecFst x ≠ 0`. -/
theorem snd_dualVecTwoNorm_of_vecFst_ne_zero {n : ℕ} {x : Fin n → ℍ[ℝ][ε]} (hx : vecFst x ≠ 0) :
    (dualVecTwoNorm x).snd =
      inner ℝ (quatVecToReal n (vecFst x)) (quatVecToReal n (vecSnd x)) /
        quatVecTwoNorm (vecFst x) := by
  rw [dualVecTwoNorm_eq_of_vecFst_ne_zero hx]
  simp

/-- Upper bound `dualVecTwoNorm x ≤ inl (quatVecTwoNorm (vecFst x)) + inr (quatVecTwoNorm
(vecSnd x))` whenever `vecFst x ≠ 0`. -/
theorem dualVecTwoNorm_le_of_vecFst_ne_zero {n : ℕ} {x : Fin n → ℍ[ℝ][ε]} (hx : vecFst x ≠ 0) :
    dualVecTwoNorm x ≤ inl (quatVecTwoNorm (vecFst x)) + inr (quatVecTwoNorm (vecSnd x)) := by
  rw [dualVecTwoNorm_eq_of_vecFst_ne_zero hx, le_def]
  right
  refine ⟨by simp, ?_⟩
  simp only [snd_add, snd_inl, snd_inr, zero_add]
  have hnorm_pos : 0 < quatVecTwoNorm (vecFst x) := quatVecTwoNorm_pos_of_ne_zero hx
  rw [div_le_iff₀ hnorm_pos]
  simpa only [norm_quatVecToReal, mul_comm] using
    real_inner_le_norm (quatVecToReal n (vecFst x)) (quatVecToReal n (vecSnd x))

/-- Combined expansion and upper bound for `dualVecTwoNorm x` when `vecFst x ≠ 0`. -/
theorem dualVecTwoNorm_expansion_and_le {n : ℕ} {x : Fin n → ℍ[ℝ][ε]} (hx : vecFst x ≠ 0) :
    dualVecTwoNorm x =
        inl (quatVecTwoNorm (vecFst x)) +
          inr (inner ℝ (quatVecToReal n (vecFst x)) (quatVecToReal n (vecSnd x)) /
            quatVecTwoNorm (vecFst x)) ∧
      dualVecTwoNorm x ≤ inl (quatVecTwoNorm (vecFst x)) + inr (quatVecTwoNorm (vecSnd x)) :=
  ⟨dualVecTwoNorm_eq_of_vecFst_ne_zero hx, dualVecTwoNorm_le_of_vecFst_ne_zero hx⟩

/-- Nonnegativity `0 ≤ dualVecTwoNorm x` for all `x : Fin n → ℍ[ℝ][ε]`. -/
theorem dualVecTwoNorm_nonneg {n : ℕ} (x : Fin n → ℍ[ℝ][ε]) : 0 ≤ dualVecTwoNorm x := by
  by_cases hx : vecFst x = 0
  · rw [dualVecTwoNorm_of_vecFst_eq_zero hx, ← inr_zero, inr_le_inr_iff]
    exact quatVecTwoNorm_nonneg _
  · rw [dualVecTwoNorm_of_vecFst_ne_zero hx]
    exact sqrt_nonneg _

/-- Definiteness `dualVecTwoNorm x = 0 ↔ x = 0` for all `x : Fin n → ℍ[ℝ][ε]`. -/
@[simp, grind =]
theorem dualVecTwoNorm_eq_zero_iff {n : ℕ} (x : Fin n → ℍ[ℝ][ε]) :
    dualVecTwoNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hfst0 : vecFst x = 0 := by
      have hf := congrArg TrivSqZeroExt.fst h
      rw [fst_dualVecTwoNorm, fst_zero, quatVecTwoNorm_eq_zero_iff] at hf
      exact hf
    have hsnd0 : vecSnd x = 0 := by
      rw [dualVecTwoNorm_of_vecFst_eq_zero hfst0, ← inr_zero] at h
      have hs := congrArg TrivSqZeroExt.snd h
      simpa only [snd_inr, quatVecTwoNorm_eq_zero_iff] using hs
    exact vec_ext_iff.mpr ⟨hfst0, hsnd0⟩
  · rintro rfl
    exact dualVecTwoNorm_zero

/-- Absolute homogeneity `dualVecTwoNorm (q • x) = dualMagnitude q * dualVecTwoNorm x` for all
`q : ℍ[ℝ][ε]` and `x : Fin n → ℍ[ℝ][ε]`. -/
theorem dualVecTwoNorm_smul {n : ℕ} (q : ℍ[ℝ][ε]) (x : Fin n → ℍ[ℝ][ε]) :
    dualVecTwoNorm (q • x) = dualMagnitude q * dualVecTwoNorm x := by
  rcases isAppreciable_or_isInfinitesimal q with hq | hq
  · by_cases hx : vecFst x = 0
    · have hqx : vecFst (q • x) = 0 := by rw [vecFst_smul, hx, smul_zero]
      rw [dualVecTwoNorm_of_vecFst_eq_zero hqx, dualVecTwoNorm_of_vecFst_eq_zero hx,
        dualMagnitude_of_isAppreciable hq]
      have hsnd : ∀ i : Fin n, ‖vecSnd (q • x) i‖ ^ 2 = ‖q.fst‖ ^ 2 * ‖vecSnd x i‖ ^ 2 :=
        fun i ↦ by
          have hxi0 : (x i).fst = 0 := congrFun hx i
          rw [vecSnd_apply, Pi.smul_apply, smul_eq_mul, DualNumber.snd_mul, hxi0, mul_zero,
            add_zero, norm_mul, mul_pow, vecSnd_apply]
      ext
      · simp
      · simp only [snd_inr, DualNumber.snd_mul, fst_add, fst_inl, fst_inr, add_zero, mul_zero]
        rw [quatVecTwoNorm_def, quatVecTwoNorm_def]
        simp_rw [hsnd, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg ‖q.fst‖),
          Real.sqrt_sq (norm_nonneg q.fst)]
    · have hqx : vecFst (q • x) ≠ 0 := by
        intro h0
        apply hx
        ext1 i
        have hi := congrFun h0 i
        rw [vecFst_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hi
        exact hi.resolve_left (isAppreciable_iff.mp hq)
      have hpos : 0 < (∑ i : Fin n, dualMagnitude ((q • x) i) ^ 2).fst := by
        simp_rw [dualMagnitude_sq]
        exact sum_dualNormSq_fst_pos_of_vecFst_ne_zero hqx
      have hnn : 0 ≤ dualMagnitude q * dualVecTwoNorm x :=
        mul_nonneg_dual (dualMagnitude_nonneg q) (dualVecTwoNorm_nonneg x)
      have hsq : (dualMagnitude q * dualVecTwoNorm x) ^ 2 =
          ∑ i, dualMagnitude ((q • x) i) ^ 2 := by
        rw [mul_pow, dualVecTwoNorm_sq, dualMagnitude_sq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Pi.smul_apply, smul_eq_mul, dualMagnitude_sq, dualNormSq_mul]
      rw [dualVecTwoNorm_of_vecFst_ne_zero hqx, (sq_eq_iff_eq_sqrt hnn hpos).mp hsq]
  · have hq0 : q.fst = 0 := isInfinitesimal_iff.mp hq
    have hqx : vecFst (q • x) = 0 := by ext1 i; simp [hq0]
    by_cases hx : vecFst x = 0
    · have hzero : q • x = 0 := by
        ext1 i
        have hxi0 : (x i).fst = 0 := congrFun hx i
        ext <;> simp [hq0, hxi0]
      rw [hzero, dualVecTwoNorm_zero, dualMagnitude_of_isInfinitesimal hq,
        dualVecTwoNorm_of_vecFst_eq_zero hx, inr_mul_inr]
    · rw [dualVecTwoNorm_of_vecFst_eq_zero hqx, dualMagnitude_of_isInfinitesimal hq,
        dualVecTwoNorm_eq_of_vecFst_ne_zero hx]
      have hsnd : ∀ i : Fin n, ‖vecSnd (q • x) i‖ ^ 2 = ‖q.snd‖ ^ 2 * ‖vecFst x i‖ ^ 2 :=
        fun i ↦ by
          rw [vecSnd_apply, Pi.smul_apply, smul_eq_mul, DualNumber.snd_mul, hq0, zero_mul,
            zero_add, norm_mul, mul_pow, vecFst_apply]
      ext
      · simp
      · simp only [snd_inr, DualNumber.snd_mul, fst_inr, zero_mul, zero_add, fst_add, fst_inl,
          add_zero]
        rw [quatVecTwoNorm_def, quatVecTwoNorm_def]
        simp_rw [hsnd, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg ‖q.snd‖),
          Real.sqrt_sq (norm_nonneg q.snd)]

private theorem le_norm_div_norm_inner_of_vecFst_eq_zero {n : ℕ} {x y : Fin n → ℍ[ℝ][ε]}
    (hy : vecFst y ≠ 0) :
    inner ℝ (quatVecToReal n (vecFst y)) (quatVecToReal n (vecSnd x)) /
        quatVecTwoNorm (vecFst y) ≤
      quatVecTwoNorm (vecSnd x) := by
  have hnorm_pos : 0 < quatVecTwoNorm (vecFst y) := quatVecTwoNorm_pos_of_ne_zero hy
  rw [div_le_iff₀ hnorm_pos]
  simpa only [norm_quatVecToReal, mul_comm] using
    real_inner_le_norm (quatVecToReal n (vecFst y)) (quatVecToReal n (vecSnd x))

/-- Triangle inequality `dualVecTwoNorm (x + y) ≤ dualVecTwoNorm x + dualVecTwoNorm y` for all
`x, y : Fin n → ℍ[ℝ][ε]`. -/
theorem dualVecTwoNorm_add_le {n : ℕ} (x y : Fin n → ℍ[ℝ][ε]) :
    dualVecTwoNorm (x + y) ≤ dualVecTwoNorm x + dualVecTwoNorm y := by
  rw [le_def, fst_dualVecTwoNorm, fst_add, fst_dualVecTwoNorm, fst_dualVecTwoNorm, vecFst_add]
  rcases (quatVecTwoNorm_add_le (vecFst x) (vecFst y)).lt_or_eq with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    rw [snd_add]
    by_cases hx : vecFst x = 0 <;> by_cases hy : vecFst y = 0
    · have hxy : vecFst (x + y) = 0 := by rw [vecFst_add, hx, hy, add_zero]
      rw [dualVecTwoNorm_of_vecFst_eq_zero hxy, dualVecTwoNorm_of_vecFst_eq_zero hx,
        dualVecTwoNorm_of_vecFst_eq_zero hy, snd_inr, snd_inr, snd_inr, vecSnd_add]
      exact quatVecTwoNorm_add_le (vecSnd x) (vecSnd y)
    · have hxy : vecFst (x + y) ≠ 0 := by rw [vecFst_add, hx, zero_add]; exact hy
      rw [snd_dualVecTwoNorm_of_vecFst_ne_zero hxy, dualVecTwoNorm_of_vecFst_eq_zero hx, snd_inr,
        snd_dualVecTwoNorm_of_vecFst_ne_zero hy, vecFst_add, hx, zero_add, vecSnd_add, map_add,
        inner_add_right, add_div]
      gcongr
      exact le_norm_div_norm_inner_of_vecFst_eq_zero hy
    · have hxy : vecFst (x + y) ≠ 0 := by rw [vecFst_add, hy, add_zero]; exact hx
      rw [snd_dualVecTwoNorm_of_vecFst_ne_zero hxy, snd_dualVecTwoNorm_of_vecFst_ne_zero hx,
        dualVecTwoNorm_of_vecFst_eq_zero hy, snd_inr, vecFst_add, hy, add_zero, vecSnd_add,
        map_add, inner_add_right, add_div]
      gcongr
      exact le_norm_div_norm_inner_of_vecFst_eq_zero hx
    · set a := quatVecToReal n (vecFst x)
      set b := quatVecToReal n (vecFst y)
      set a' := quatVecToReal n (vecSnd x)
      set b' := quatVecToReal n (vecSnd y)
      have ha_pos : 0 < ‖a‖ := by
        rw [norm_quatVecToReal]
        exact quatVecTwoNorm_pos_of_ne_zero hx
      have hb_pos : 0 < ‖b‖ := by
        rw [norm_quatVecToReal]
        exact quatVecTwoNorm_pos_of_ne_zero hy
      have heq' : ‖a + b‖ = ‖a‖ + ‖b‖ := by
        simpa only [a, b, ← map_add, norm_quatVecToReal, vecFst_add] using heq
      have hab_pos : 0 < ‖a + b‖ := by linarith
      have hxy : vecFst (x + y) ≠ 0 := by
        intro h0
        have hnorm0 : ‖a + b‖ = 0 := by
          rw [← map_add (quatVecToReal n), ← vecFst_add, h0, map_zero, norm_zero]
        linarith
      have hcol : ‖b‖ • a = ‖a‖ • b := norm_add_eq_iff_real.mp heq'
      let u : EuclideanSpace ℝ (Fin (4 * n)) := ‖a‖⁻¹ • a
      have hau : a = ‖a‖ • u := by simp [u, ha_pos.ne']
      have hbu : b = ‖b‖ • u := by
        calc b = ‖a‖⁻¹ • (‖a‖ • b) := by simp [ha_pos.ne']
          _ = ‖a‖⁻¹ • (‖b‖ • a) := by rw [← hcol]
          _ = ‖b‖ • u := smul_comm _ _ _
      have habu : a + b = ‖a + b‖ • u := by rw [heq', add_smul, ← hau, ← hbu]
      rw [snd_dualVecTwoNorm_of_vecFst_ne_zero hxy, snd_dualVecTwoNorm_of_vecFst_ne_zero hx,
        snd_dualVecTwoNorm_of_vecFst_ne_zero hy, vecFst_add, vecSnd_add, map_add, map_add,
        ← norm_quatVecToReal, ← norm_quatVecToReal, ← norm_quatVecToReal, map_add]
      change inner ℝ (a + b) (a' + b') / ‖a + b‖ ≤ inner ℝ a a' / ‖a‖ + inner ℝ b b' / ‖b‖
      have h1 : inner ℝ (a + b) (a' + b') / ‖a + b‖ = inner ℝ u (a' + b') := by
        conv_lhs => enter [1]; rw [habu, real_inner_smul_left]
        exact mul_div_cancel_left₀ _ hab_pos.ne'
      have h2 : inner ℝ a a' / ‖a‖ = inner ℝ u a' := by
        conv_lhs => enter [1]; rw [hau, real_inner_smul_left]
        exact mul_div_cancel_left₀ _ ha_pos.ne'
      have h3 : inner ℝ b b' / ‖b‖ = inner ℝ u b' := by
        conv_lhs => enter [1]; rw [hbu, real_inner_smul_left]
        exact mul_div_cancel_left₀ _ hb_pos.ne'
      rw [h1, h2, h3, inner_add_right]

/-- The dual quaternion vector `2`-norm `dualVecTwoNorm` satisfies `IsDualQuatVecNorm`. -/
theorem isDualQuatVecNorm_dualVecTwoNorm {n : ℕ} :
    IsDualQuatVecNorm (dualVecTwoNorm (n := n)) :=
  ⟨fun x ↦ ⟨dualVecTwoNorm_nonneg x, dualVecTwoNorm_eq_zero_iff x⟩,
    dualVecTwoNorm_smul, dualVecTwoNorm_add_le⟩

end TwoNorm

/-! ### 5. Norm comparison, inner product, orthogonality, and orthonormal bases -/

section ComparisonAndOrthogonality

private theorem le_of_sq_le_sq_of_fst_pos {a b : ℝ[ε]} (hb : 0 < b.fst) (ha : 0 ≤ a)
    (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hnot
  have hba : b < a := lt_of_not_ge hnot
  have hsub : 0 < a - b := sub_pos.mpr hba
  have hadd : 0 < a + b := add_pos_of_nonneg_of_pos ha (lt_def.mpr (Or.inl hb))
  have hadd_app : IsAppreciable (a + b) := by
    rw [isAppreciable_iff, fst_add]
    exact ne_of_gt (add_pos_of_nonneg_of_pos (fst_nonneg_of_nonneg ha) hb)
  have hdiff : 0 < a ^ 2 - b ^ 2 := by
    have heq : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
    rw [heq]
    exact mul_pos_of_isAppreciable hsub hadd (Or.inr hadd_app)
  exact not_le_of_gt (sub_pos.mp hdiff) h

private theorem sum_sq_le_sq_sum_of_nonneg {R ι : Type*} [CommRing R] [LinearOrder R]
    [IsOrderedRing R] (s : Finset ι) (f : ι → R) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, add_sq]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ih' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hcross : 0 ≤ 2 * f a * ∑ i ∈ s, f i :=
      mul_nonneg (mul_nonneg (by norm_num) ha0) hs0
    calc f a ^ 2 + ∑ i ∈ s, f i ^ 2
        ≤ f a ^ 2 + (∑ i ∈ s, f i) ^ 2 := by gcongr
      _ ≤ f a ^ 2 + (∑ i ∈ s, f i) ^ 2 + 2 * f a * ∑ i ∈ s, f i :=
          le_add_of_nonneg_right hcross
      _ = f a ^ 2 + 2 * f a * ∑ i ∈ s, f i + (∑ i ∈ s, f i) ^ 2 :=
          add_right_comm _ _ _

/-- Norm comparison `dualVecInftyNorm x ≤ dualVecTwoNorm x` for any `x : Fin n → ℍ[ℝ][ε]`
with positive dimension `[NeZero n]`. -/
theorem dualVecInftyNorm_le_dualVecTwoNorm {n : ℕ} [NeZero n] (x : Fin n → ℍ[ℝ][ε]) :
    dualVecInftyNorm x ≤ dualVecTwoNorm x := by
  rw [dualVecInftyNorm_le_iff]
  intro i
  by_cases hx : vecFst x = 0
  · have hi : IsInfinitesimal (x i) := isInfinitesimal_iff.mpr (congrFun hx i)
    rw [dualMagnitude_of_isInfinitesimal hi, dualVecTwoNorm_of_vecFst_eq_zero hx, inr_le_inr_iff,
      quatVecTwoNorm_def]
    exact Real.le_sqrt_of_sq_le
      (Finset.single_le_sum (f := fun j ↦ ‖(x j).snd‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  · have hbfst : 0 < (dualVecTwoNorm x).fst := by
      rw [fst_dualVecTwoNorm]
      exact quatVecTwoNorm_pos_of_ne_zero hx
    have hsq : dualMagnitude (x i) ^ 2 ≤ dualVecTwoNorm x ^ 2 := by
      rw [dualVecTwoNorm_sq]
      simp_rw [← dualMagnitude_sq]
      exact Finset.single_le_sum (f := fun j ↦ dualMagnitude (x j) ^ 2)
        (fun j _ ↦ even_pow_nonneg 1 _) (Finset.mem_univ i)
    exact le_of_sq_le_sq_of_fst_pos hbfst (dualMagnitude_nonneg _) hsq

/-- Norm comparison `dualVecTwoNorm x ≤ dualVecOneNorm x` for all `x : Fin n → ℍ[ℝ][ε]`. -/
theorem dualVecTwoNorm_le_dualVecOneNorm {n : ℕ} (x : Fin n → ℍ[ℝ][ε]) :
    dualVecTwoNorm x ≤ dualVecOneNorm x := by
  by_cases hx : vecFst x = 0
  · rw [dualVecTwoNorm_of_vecFst_eq_zero hx, dualVecOneNorm_of_vecFst_eq_zero hx, inr_le_inr_iff,
      quatVecTwoNorm_def]
    refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
    simpa only [vecSnd_apply] using
      sum_sq_le_sq_sum_of_nonneg Finset.univ (fun i : Fin n ↦ ‖(x i).snd‖) fun _ _ ↦ norm_nonneg _
  · have hsome : ∃ i : Fin n, (x i).fst ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    obtain ⟨i₀, hi₀⟩ := hsome
    have hbfst : 0 < (dualVecOneNorm x).fst := by
      rw [fst_dualVecOneNorm]
      exact lt_of_lt_of_le (norm_pos_iff.mpr hi₀)
        (Finset.single_le_sum (f := fun j ↦ ‖(x j).fst‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i₀))
    have hsq : dualVecTwoNorm x ^ 2 ≤ dualVecOneNorm x ^ 2 := by
      rw [dualVecTwoNorm_sq, dualVecOneNorm_def]
      simp_rw [← dualMagnitude_sq]
      exact sum_sq_le_sq_sum_of_nonneg Finset.univ (fun i : Fin n ↦ dualMagnitude (x i))
        fun _ _ ↦ dualMagnitude_nonneg _
    exact le_of_sq_le_sq_of_fst_pos hbfst (dualVecTwoNorm_nonneg x) hsq

/-- Dual quaternion vector inner product `x^* y = ∑ i, star (x i) * y i` in `ℍ[ℝ][ε]`. -/
def dualVecInner {n : ℕ} (x y : Fin n → ℍ[ℝ][ε]) : ℍ[ℝ][ε] :=
  ∑ i, star (x i) * y i

/-- Definitional unfolding of `dualVecInner`. -/
theorem dualVecInner_def {n : ℕ} (x y : Fin n → ℍ[ℝ][ε]) :
    dualVecInner x y = ∑ i, star (x i) * y i :=
  rfl

/-- Conjugating `dualVecInner x y` reverses the order of the arguments (`star (x^* y) = y^* x`). -/
@[simp, grind =]
theorem star_dualVecInner {n : ℕ} (x y : Fin n → ℍ[ℝ][ε]) :
    star (dualVecInner x y) = dualVecInner y x := by
  rw [dualVecInner_def, dualVecInner_def, star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_mul, star_star]

/-- Self-inner product `dualVecInner x x` is the dual quaternion embedding of
`∑ i, dualNormSq (x i)`. -/
theorem dualVecInner_self_eq_dualNumberMap_sum_dualNormSq {n : ℕ} (x : Fin n → ℍ[ℝ][ε]) :
    dualVecInner x x = (Algebra.ofId ℝ ℍ[ℝ]).dualNumberMap (∑ i, dualNormSq (x i)) := by
  rw [dualVecInner_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (dualNumberMap_dualNormSq_eq_star_mul (x i)).symm

/-- Orthogonality of dual quaternion vectors: `IsOrthogonal x y` holds when `x^* y = 0`. -/
def IsOrthogonal {n : ℕ} (x y : Fin n → ℍ[ℝ][ε]) : Prop :=
  dualVecInner x y = 0

/-- Definitional unfolding of `IsOrthogonal`. -/
theorem isOrthogonal_def {n : ℕ} (x y : Fin n → ℍ[ℝ][ε]) :
    IsOrthogonal x y ↔ dualVecInner x y = 0 :=
  Iff.rfl

/-- Symmetry of orthogonality on dual quaternion vectors. -/
theorem isOrthogonal_symm {n : ℕ} {x y : Fin n → ℍ[ℝ][ε]} :
    IsOrthogonal x y ↔ IsOrthogonal y x := by
  rw [isOrthogonal_def, isOrthogonal_def, ← star_dualVecInner y x, star_eq_zero]

/-- Unit dual quaternion vector predicate `dualVecTwoNorm x = 1`. -/
def IsUnitDualQuatVec {n : ℕ} (x : Fin n → ℍ[ℝ][ε]) : Prop :=
  dualVecTwoNorm x = 1

/-- Definitional unfolding of `IsUnitDualQuatVec`. -/
theorem isUnitDualQuatVec_def {n : ℕ} (x : Fin n → ℍ[ℝ][ε]) :
    IsUnitDualQuatVec x ↔ dualVecTwoNorm x = 1 :=
  Iff.rfl

private theorem dualNumberMap_inj : Function.Injective (Algebra.ofId ℝ ℍ[ℝ]).dualNumberMap := by
  intro a b h
  ext
  · have hf := congrArg TrivSqZeroExt.fst h
    simpa using hf
  · have hs := congrArg TrivSqZeroExt.snd h
    simpa using hs

/-- Equivalence `dualVecInner x x = 1 ↔ dualVecTwoNorm x = 1` for every dual quaternion vector
`x : Fin n → ℍ[ℝ][ε]`. -/
theorem dualVecInner_self_eq_one_iff_dualVecTwoNorm_eq_one {n : ℕ} (x : Fin n → ℍ[ℝ][ε]) :
    dualVecInner x x = 1 ↔ dualVecTwoNorm x = 1 := by
  rw [dualVecInner_self_eq_dualNumberMap_sum_dualNormSq,
    ← map_one (Algebra.ofId ℝ ℍ[ℝ]).dualNumberMap, dualNumberMap_inj.eq_iff]
  constructor
  · intro hsum
    have hx : vecFst x ≠ 0 := by
      intro hx0
      have h0 : (∑ i : Fin n, dualNormSq (x i)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi : IsInfinitesimal (x i) := isInfinitesimal_iff.mpr (congrFun hx0 i)
        exact (dualNormSq_eq_zero_iff_isInfinitesimal (x i)).mpr hi
      rw [h0] at hsum
      exact zero_ne_one hsum
    rw [dualVecTwoNorm_of_vecFst_ne_zero hx]
    simp_rw [dualMagnitude_sq]
    rw [hsum]
    ext <;> simp [sqrt_def]
  · intro hnorm
    rw [← dualVecTwoNorm_sq, hnorm, one_pow]

/-- `IsUnitDualQuatVec x` holds if and only if `dualVecInner x x = 1`. -/
theorem isUnitDualQuatVec_iff_dualVecInner_self_eq_one {n : ℕ} (x : Fin n → ℍ[ℝ][ε]) :
    IsUnitDualQuatVec x ↔ dualVecInner x x = 1 :=
  (dualVecInner_self_eq_one_iff_dualVecTwoNorm_eq_one x).symm

/-- Orthonormal basis predicate on `Fin n → ℍ[ℝ][ε]`: `dualVecInner (v i) (v j) = δ_{ij}`. -/
def IsOrthonormalBasis {n : ℕ} (v : Fin n → Fin n → ℍ[ℝ][ε]) : Prop :=
  ∀ i j, dualVecInner (v i) (v j) = if i = j then 1 else 0

/-- Definitional unfolding of `IsOrthonormalBasis`. -/
theorem isOrthonormalBasis_def {n : ℕ} (v : Fin n → Fin n → ℍ[ℝ][ε]) :
    IsOrthonormalBasis v ↔ ∀ i j, dualVecInner (v i) (v j) = if i = j then 1 else 0 :=
  Iff.rfl

/-- Every vector in an orthonormal basis is a unit dual quaternion vector. -/
theorem IsOrthonormalBasis.isUnitDualQuatVec {n : ℕ} {v : Fin n → Fin n → ℍ[ℝ][ε]}
    (hv : IsOrthonormalBasis v) (i : Fin n) : IsUnitDualQuatVec (v i) := by
  rw [isUnitDualQuatVec_iff_dualVecInner_self_eq_one, hv i i, ite_eq_left rfl]

/-- Distinct vectors in an orthonormal basis are orthogonal. -/
theorem IsOrthonormalBasis.isOrthogonal {n : ℕ} {v : Fin n → Fin n → ℍ[ℝ][ε]}
    (hv : IsOrthonormalBasis v) {i j : Fin n} (hij : i ≠ j) :
    IsOrthogonal (v i) (v j) := by
  rw [isOrthogonal_def, hv i j, ite_eq_right hij]

/-- Intended-domain non-vacuity witness for `n = 2`: a mixed appreciable/infinitesimal dual
quaternion vector `x : Fin 2 → ℍ[ℝ][ε]` witnessing that `dualVecOneNorm`, `dualVecTwoNorm`, and
`dualVecInftyNorm` are all `IsDualQuatVecNorm` norms and satisfy strict separation
`dualVecInftyNorm x < dualVecTwoNorm x < dualVecOneNorm x`. -/
theorem dualVecNorm_strict_chain_witness :
    ∃ x : Fin 2 → ℍ[ℝ][ε],
      IsDualQuatVecNorm (dualVecOneNorm (n := 2)) ∧
        IsDualQuatVecNorm (dualVecTwoNorm (n := 2)) ∧
        IsDualQuatVecNorm (dualVecInftyNorm (n := 2)) ∧
        dualVecInftyNorm x < dualVecTwoNorm x ∧
        dualVecTwoNorm x < dualVecOneNorm x := by
  let x₀ : ℍ[ℝ][ε] := inl ⟨3, 0, 0, 0⟩ + inr ⟨0, 1, 0, 0⟩
  let x₁ : ℍ[ℝ][ε] := inl ⟨0, 4, 0, 0⟩ + inr ⟨0, 0, 1, 0⟩
  let x : Fin 2 → ℍ[ℝ][ε] := ![x₀, x₁]
  have hx₀ : dualMagnitude x₀ = inl 3 := by
    have h0 : IsAppreciable x₀ := by
      rw [isAppreciable_iff]
      intro h
      have hre := congrArg QuaternionAlgebra.re h
      simp [x₀] at hre
    rw [dualMagnitude_of_isAppreciable h0]
    ext
    · simp [x₀, norm_eq_sqrt_coords]
    · simp [x₀]
  have hx₁ : dualMagnitude x₁ = inl 4 := by
    have h1 : IsAppreciable x₁ := by
      rw [isAppreciable_iff]
      intro h
      have himI := congrArg QuaternionAlgebra.imI h
      simp [x₁] at himI
    rw [dualMagnitude_of_isAppreciable h1]
    ext
    · simp [x₁, norm_eq_sqrt_coords]
    · simp [x₁]
  have h1 : dualVecOneNorm x = inl 7 := by
    rw [dualVecOneNorm_def, Fin.sum_univ_two]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, hx₀, hx₁, ← inl_add]
    norm_num
  have h2 : dualVecTwoNorm x = inl 5 := by
    have hfst : vecFst x ≠ 0 := by
      intro h
      have h0 := congrArg (fun f ↦ (f 0).re) h
      simp [x, x₀] at h0
    rw [dualVecTwoNorm_of_vecFst_ne_zero hfst, Fin.sum_univ_two]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, hx₀, hx₁]
    have h25 : ((inl 3 : ℝ[ε]) ^ 2 + (inl 4 : ℝ[ε]) ^ 2) = inl 25 := by
      ext <;> simp; norm_num
    have hsqrt25 : √(25 : ℝ) = 5 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h25, sqrt_of_fst_pos (by simp)]
    ext <;> simp [hsqrt25]
  have hinf : dualVecInftyNorm x = inl 4 := by
    rw [dualVecInftyNorm_def]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      fin_cases i
      · simp [x, hx₀]; norm_num
      · simp [x, hx₁]
    · have hle := le_dualVecInftyNorm x 1
      have hx1 : dualMagnitude (x 1) = inl 4 := by simp [x, hx₁]
      rwa [hx1] at hle
  refine ⟨x, isDualQuatVecNorm_dualVecOneNorm, isDualQuatVecNorm_dualVecTwoNorm,
    isDualQuatVecNorm_dualVecInftyNorm, ?_, ?_⟩
  · rw [hinf, h2, inl_lt_inl_iff]
    norm_num
  · rw [h2, h1, inl_lt_inl_iff]
    norm_num

/-- Intended-domain non-vacuity witness for `n = 2`: an explicit orthonormal basis of
`Fin 2 → ℍ[ℝ][ε]` with non-scalar unit dual quaternion entries having nonzero infinitesimal
parts. -/
theorem dualQuatOrthonormalBasis_witness :
    ∃ v : Fin 2 → Fin 2 → ℍ[ℝ][ε],
      IsOrthonormalBasis v ∧
        IsUnitDualQuatVec (v 0) ∧
        IsUnitDualQuatVec (v 1) ∧
        IsOrthogonal (v 0) (v 1) ∧
        (v 0 0).snd ≠ 0 ∧
        (v 1 1).snd ≠ 0 := by
  let p : ℍ[ℝ][ε] := inl ⟨0, 1, 0, 0⟩ + inr ⟨0, 0, 1, 0⟩
  let q : ℍ[ℝ][ε] := inl ⟨0, 0, 1, 0⟩ + inr ⟨0, 0, 0, 1⟩
  let r₃ : ℝ := 3 / 5
  let r₄ : ℝ := 4 / 5
  let c₃ : ℍ[ℝ][ε] := inl (r₃ : ℍ[ℝ])
  let c₄ : ℍ[ℝ][ε] := inl (r₄ : ℍ[ℝ])
  let v₀ : Fin 2 → ℍ[ℝ][ε] := ![c₃ * p, c₄ * q]
  let v₁ : Fin 2 → ℍ[ℝ][ε] := ![c₄ * p, -(c₃ * q)]
  let v : Fin 2 → Fin 2 → ℍ[ℝ][ε] := ![v₀, v₁]
  have hp_star : star p * p = 1 := by
    ext1 <;> ext <;> simp [p]
  have hq_star : star q * q = 1 := by
    ext1 <;> ext <;> simp [q]
  have hc₃_star : star c₃ = c₃ := by
    ext1 <;> ext <;> simp [c₃]
  have hc₄_star : star c₄ = c₄ := by
    ext1 <;> ext <;> simp [c₄]
  have hcomm : ∀ (r : ℝ) (x : ℍ[ℝ][ε]), inl (r : ℍ[ℝ]) * x = x * inl (r : ℍ[ℝ]) :=
    fun r x ↦ by ext1 <;> ext <;> simp <;> ring
  have hc₃_comm : ∀ x : ℍ[ℝ][ε], c₃ * x = x * c₃ := hcomm r₃
  have hc₄_comm : ∀ x : ℍ[ℝ][ε], c₄ * x = x * c₄ := hcomm r₄
  have hc_sq : c₃ * c₃ + c₄ * c₄ = 1 := by
    ext1 <;> ext <;> simp [c₃, c₄]; norm_num [r₃, r₄]
  have h00 : dualVecInner v₀ v₀ = 1 := by
    rw [dualVecInner_def, Fin.sum_univ_two]
    simp only [v₀, Matrix.cons_val_zero, Matrix.cons_val_one, star_mul, hc₃_star, hc₄_star]
    calc (star p * c₃) * (c₃ * p) + (star q * c₄) * (c₄ * q)
        = (c₃ * star p) * (c₃ * p) + (c₄ * star q) * (c₄ * q) := by
          have hs3 : star p * c₃ = c₃ * star p := by
            simpa only [star_mul, hc₃_star] using congrArg star (hc₃_comm p)
          have hs4 : star q * c₄ = c₄ * star q := by
            simpa only [star_mul, hc₄_star] using congrArg star (hc₄_comm q)
          rw [hs3, hs4]
      _ = (c₃ * (star p * p) * c₃) + (c₄ * (star q * q) * c₄) := by
          rw [hc₃_comm p, hc₄_comm q]
          simp only [mul_assoc]
      _ = c₃ * c₃ + c₄ * c₄ := by rw [hp_star, hq_star, mul_one, mul_one]
      _ = 1 := hc_sq
  have h11 : dualVecInner v₁ v₁ = 1 := by
    rw [dualVecInner_def, Fin.sum_univ_two]
    simp only [v₁, Matrix.cons_val_zero, Matrix.cons_val_one, star_neg, neg_mul, mul_neg,
      neg_neg, star_mul, hc₃_star, hc₄_star]
    calc (star p * c₄) * (c₄ * p) + (star q * c₃) * (c₃ * q)
        = (c₄ * star p) * (c₄ * p) + (c₃ * star q) * (c₃ * q) := by
          have hs4 : star p * c₄ = c₄ * star p := by
            simpa only [star_mul, hc₄_star] using congrArg star (hc₄_comm p)
          have hs3 : star q * c₃ = c₃ * star q := by
            simpa only [star_mul, hc₃_star] using congrArg star (hc₃_comm q)
          rw [hs4, hs3]
      _ = (c₄ * (star p * p) * c₄) + (c₃ * (star q * q) * c₃) := by
          rw [hc₄_comm p, hc₃_comm q]
          simp only [mul_assoc]
      _ = c₄ * c₄ + c₃ * c₃ := by rw [hp_star, hq_star, mul_one, mul_one]
      _ = 1 := by rw [add_comm]; exact hc_sq
  have h01 : dualVecInner v₀ v₁ = 0 := by
    rw [dualVecInner_def, Fin.sum_univ_two]
    simp only [v₀, v₁, Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, star_mul,
      hc₃_star, hc₄_star]
    calc (star p * c₃) * (c₄ * p) + -(star q * c₄ * (c₃ * q))
        = (c₃ * star p) * (p * c₄) + -((c₄ * star q) * (q * c₃)) := by
          have hs3 : star p * c₃ = c₃ * star p := by
            simpa only [star_mul, hc₃_star] using congrArg star (hc₃_comm p)
          have hs4 : star q * c₄ = c₄ * star q := by
            simpa only [star_mul, hc₄_star] using congrArg star (hc₄_comm q)
          rw [hs3, hs4, hc₄_comm p, hc₃_comm q]
      _ = c₃ * ((star p * p) * c₄) + -(c₄ * ((star q * q) * c₃)) := by
          simp only [mul_assoc]
      _ = c₃ * c₄ + -(c₄ * c₃) := by rw [hp_star, hq_star, one_mul, one_mul]
      _ = 0 := by rw [hc₃_comm c₄, add_neg_cancel]
  have h10 : dualVecInner v₁ v₀ = 0 := by
    rw [← star_dualVecInner v₀ v₁, h01, star_zero]
  have hb : IsOrthonormalBasis v := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [v, h00, h01, h10, h11]
  refine ⟨v, hb, hb.isUnitDualQuatVec 0, hb.isUnitDualQuatVec 1, hb.isOrthogonal (by decide),
    ?_, ?_⟩
  · intro h
    have hv00 : (v 0 0).snd = r₃ • (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) := by
      simp [v, v₀, c₃, p, coe_mul_eq_smul]
    have hj := congrArg QuaternionAlgebra.imJ h
    rw [hv00] at hj
    simp only [imJ_smul, smul_eq_mul, mul_one, imJ_zero, r₃] at hj
    norm_num at hj
  · intro h
    have hv11 : (v 1 1).snd = -(r₃ • (⟨0, 0, 0, 1⟩ : ℍ[ℝ])) := by
      simp [v, v₁, c₃, q, coe_mul_eq_smul]
    have hk := congrArg QuaternionAlgebra.imK h
    rw [hv11] at hk
    simp only [imK_neg, imK_smul, smul_eq_mul, mul_one, neg_eq_zero, imK_zero, r₃] at hk
    norm_num at hk

end ComparisonAndOrthogonality

end Papers.arxiv_2111_04491
