module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiping Li, Weisheng Yan, "Receding Horizon
   Control Based Consensus Scheme in General Linear Multi-agent Systems", arXiv:1406.6167v1,
   https://arxiv.org/abs/1406.6167. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.Control.Riccati.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_1406_6167.Graph
public import Papers.arxiv_1406_6167.RHC

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Sufficient Consensus Conditions for General and One-Dimensional LTI Systems

This module formalizes the sufficient consensus conditions for distributed receding horizon control
(RHC) in general linear time-invariant (LTI) and one-dimensional multi-agent systems from Huiping Li
and Weisheng Yan, *Receding Horizon Control Based Consensus Scheme in General Linear Multi-agent
Systems* (`arXiv:1406.6167v1`), proved under standard Lean axioms:

1. **Complex Hermitian LQR Lyapunov identity**: `hermitian_lyap_lqr_sub_eq`, repaired
   semidefinite (`lemma_special_G_i_posSemidef`) and positive-definite (`lemma_special_G_i_posDef`)
   bounds, and real specialization `closedLoop_lyap_sub_eq`.
2. **Euclidean operator-norm auxiliary bound**: `euclidOpNormBound`
   (`euclidOpNormBound_toEuclideanCLM`) and inductive bound `rhcDelta_euclid_bound`.
3. **General LTI sufficient consensus conditions**: Loewner monotonicity propagation
   (`posSemidef_riccatiIter_sub_succ`, `posDef_riccatiIter_of_posDef`), direct condition
   `col_sufficient_LTI_direct`, and Euclidean-norm condition `col_sufficient_LTI_norm`.
4. **One-dimensional sufficient consensus conditions**: `riccati1D`, `delta1D`, `Fin 1 × Fin 1`
   equivalence (`riccati1D_eq_riccatiIter`, `delta1D_eq_rhcDelta`), `abs_ac_lt_one_of_riccati1D_lt`,
   `abs_delta1D_le`, `theta1D`, repaired criteria (`cor_consensus_1D`, `cor_consensus_1D_add`,
   `cor_consensus_1D_of_ne_zero`), and `Fin 1 × Fin 1` spectral link
   (`finOne_closedLoop_charpoly_isRoot_iff`, `finOne_closedLoop_isRoot_norm_lt_one`).
5. **Non-vacuity and sharpness witnesses**: unit-circle boundary witness, `Fin 2` witness for
   `col_sufficient_LTI_norm`, and scalar benchmark witness for `cor_consensus_1D`.

## Main declarations

- `lambdaBar`, `one_sub_lambdaBar_eq_norm_sq`, `lambdaBar_nonneg_iff`, `lambdaBar_pos_iff`,
  `hermitian_lyap_lqr_sub_eq`, `lemma_special_G_i_posSemidef`, `lemma_special_G_i_posDef`,
  `closedLoop_lyap_sub_eq` (in `Papers.«arxiv-1406.6167»`).
- `euclidOpNormBound`, `euclidOpNormBound_toEuclideanCLM`,
  `dotProduct_mulVec_le_of_euclidOpNormBound`, `rhcDelta_euclid_bound`.
- `posSemidef_riccatiIter_sub_succ`, `posDef_riccatiIter_of_posDef`, `rhcClosedLoopMode`,
  `col_sufficient_LTI_direct`, `col_sufficient_LTI_norm`,
  `col_sufficient_LTI_norm_of_euclidOpNormBound`.
- `riccati1D`, `delta1D`, `riccati1D_eq_riccatiIter`, `delta1D_eq_rhcDelta`,
  `abs_ac_lt_one_of_riccati1D_lt`, `abs_delta1D_le`, `theta1D`, `cor_consensus_1D`,
  `cor_consensus_1D_add`, `cor_consensus_1D_of_ne_zero`,
  `finOne_closedLoop_charpoly_isRoot_iff`, `finOne_closedLoop_isRoot_norm_lt_one`.
- `exists_boundary_lemma_special_G_i_witness`, `exists_col_sufficient_LTI_finTwo_witness`,
  `exists_cor_consensus_1D_benchmark_witness`.

## Source correspondence

Corresponds to `Consensus_RHC_one_column.tex` (`arXiv:1406.6167v1`):
- Section 4.2, Lemma 4 (`Consensus_RHC_one_column.tex:421-428`): `hermitian_lyap_lqr_sub_eq`,
  `lemma_special_G_i_posSemidef`, `lemma_special_G_i_posDef`, `closedLoop_lyap_sub_eq`.
- Section 4.2, Lemma 5 (`Consensus_RHC_one_column.tex:458-464`): `euclidOpNormBound`,
  `rhcDelta_euclid_bound`.
- Section 4.2, Theorem 3 (`Consensus_RHC_one_column.tex:406-414`): `col_sufficient_LTI_direct`,
  `col_sufficient_LTI_norm`.
- Section 4.3, Corollary 1 (`Consensus_RHC_one_column.tex:515-525`): `riccati1D`, `delta1D`,
  `riccati1D_eq_riccatiIter`, `delta1D_eq_rhcDelta`, `theta1D`, `cor_consensus_1D`,
  `cor_consensus_1D_of_ne_zero`, `finOne_closedLoop_charpoly_isRoot_iff`.

## Formalization notes

Several statements in Sections 4.2–4.3 of `Consensus_RHC_one_column.tex` require repairs recorded
here and in `README.md` (`## Formalization Notes`):
- Lemma 4: strict definiteness fails on `‖μ - 1‖ = 1` (`lambdaBar μ = 0`,
  `exists_boundary_lemma_special_G_i_witness`), and `(QN - riccatiIter A B Q R QN 1).PosDef` does
  not force `(P₁ - P₀).PosDef` when `A = 0`; the repaired lemmas use `P - riccatiStep A B Q R P`.
- Lemma 5: `rhcDelta` is generally non-symmetric, spectral radius does not
  bound one-step norms, and the sum omits `l = 0`; `rhcDelta_euclid_bound` gives the sound bound.
- Theorem 3: mixes matrix quadratic forms with operator norms and omits `l = 0`;
  `col_sufficient_LTI_direct` and `col_sufficient_LTI_norm` give sound sufficient conditions.
- Corollary 1: `θ_i` and eq. (22) omit `l = 0` and
  `b^2 / (r + b^2 p₁)`, misplace `a_{ci}^2`, omit `μ = 1` / `b = 0` guards, and flip the sign of
  `(1 - μ) b^2 δ₁`; `cor_consensus_1D` and `finOne_closedLoop_charpoly_isRoot_iff` repair these.
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_1406_6167

/-! ### Private Matrix, Complex, and Riccati Positivity Helpers -/

section PrivateHelpers

private lemma posSemidef_of_isSymm_of_quad_nonneg {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) : S.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hS) fun x ↦ by
    simpa using h x

private lemma isSymm_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hS.eq, Matrix.mul_assoc]

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS.conjTranspose_mul_mul_same M

private lemma posSemidef_mul_mul_transpose {n m : Type*} [Fintype m]
    (M : Matrix n m ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (M * S * Mᵀ).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS.mul_mul_conjTranspose_same M

private lemma dotProduct_transpose_mul_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma map_ofReal_conjTranspose {m n : Type*} (M : Matrix m n ℝ) :
    (M.map Complex.ofRealHom)ᴴ = Mᵀ.map Complex.ofRealHom := by
  ext i j; simp [Matrix.conjTranspose_apply]

private lemma map_ofReal_mul {a b c : Type*} [Fintype b] (U : Matrix a b ℝ) (V : Matrix b c ℝ) :
    (U * V).map Complex.ofRealHom = U.map Complex.ofRealHom * V.map Complex.ofRealHom := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_ofReal_add {a b : Type*} (U V : Matrix a b ℝ) :
    (U + V).map Complex.ofRealHom = U.map Complex.ofRealHom + V.map Complex.ofRealHom := by
  ext i j; simp

private lemma map_ofReal_sub {a b : Type*} (U V : Matrix a b ℝ) :
    (U - V).map Complex.ofRealHom = U.map Complex.ofRealHom - V.map Complex.ofRealHom := by
  ext i j; simp

private lemma map_ofReal_smul {a b : Type*} (c : ℝ) (M : Matrix a b ℝ) :
    (c • M).map Complex.ofRealHom = c • M.map Complex.ofRealHom := by
  ext i j; simp [Complex.real_smul]

private lemma map_ofReal_neg {a b : Type*} (M : Matrix a b ℝ) :
    (-M).map Complex.ofRealHom = -M.map Complex.ofRealHom := by ext i j; simp

private lemma isHermitian_map_ofReal {n : Type*} {M : Matrix n n ℝ} (hM : M.IsSymm) :
    (M.map Complex.ofRealHom).IsHermitian := by
  rw [Matrix.IsHermitian, map_ofReal_conjTranspose, hM.eq]

private lemma complex_dotProduct_map_ofReal {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) (z : n → ℂ) :
    star z ⬝ᵥ ((M.map Complex.ofRealHom) *ᵥ z) =
      (((fun i ↦ (z i).re) ⬝ᵥ (M *ᵥ fun i ↦ (z i).re) +
        (fun i ↦ (z i).im) ⬝ᵥ (M *ᵥ fun i ↦ (z i).im) : ℝ) : ℂ) := by
  let x : n → ℝ := fun i ↦ (z i).re; let y : n → ℝ := fun i ↦ (z i).im
  have hre : (star z ⬝ᵥ ((M.map Complex.ofRealHom) *ᵥ z)).re =
      x ⬝ᵥ (M *ᵥ x) + y ⬝ᵥ (M *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec, Complex.re_sum, Pi.star_apply, RCLike.star_def,
      Matrix.map_apply, Complex.ofRealHom_eq_coe, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im]; dsimp only [x, y]; ring
  have him_swap : ∑ i : n, ∑ j : n, M i j * (x i * y j - y i * x j) = 0 := by
    have hneg : ∑ i : n, ∑ j : n, M i j * (x i * y j - y i * x j) =
        -(∑ i : n, ∑ j : n, M i j * (x i * y j - y i * x j)) := by
      rw [← Finset.sum_neg_distrib]; conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hM.apply i j]; ring
    linarith
  have him : (star z ⬝ᵥ ((M.map Complex.ofRealHom) *ᵥ z)).im = 0 := by
    have hexp : (star z ⬝ᵥ ((M.map Complex.ofRealHom) *ᵥ z)).im =
        ∑ i : n, ∑ j : n, M i j * (x i * y j - y i * x j) := by
      simp only [dotProduct, Matrix.mulVec, Complex.im_sum, Pi.star_apply, RCLike.star_def,
        Matrix.map_apply, Complex.ofRealHom_eq_coe, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im]; dsimp only [x, y]; ring
    exact hexp.trans him_swap
  exact Complex.ext hre (by simpa using him)

private lemma posSemidef_map_ofReal {n : Type*} [Finite n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) : (M.map Complex.ofRealHom).PosSemidef := by
  have := Fintype.ofFinite n; have hMsymm : M.IsSymm := hM.isHermitian.isSymm
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_map_ofReal hMsymm) fun z ↦ ?_
  rw [complex_dotProduct_map_ofReal hMsymm z, Complex.zero_le_real]
  exact add_nonneg (by simpa using hM.dotProduct_mulVec_nonneg (fun i ↦ (z i).re))
    (by simpa using hM.dotProduct_mulVec_nonneg (fun i ↦ (z i).im))

private lemma posDef_map_ofReal {n : Type*} [Finite n] {M : Matrix n n ℝ}
    (hM : M.PosDef) : (M.map Complex.ofRealHom).PosDef := by
  have := Fintype.ofFinite n; have hMsymm : M.IsSymm := hM.isHermitian.isSymm
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_map_ofReal hMsymm) fun z hz ↦ ?_
  rw [complex_dotProduct_map_ofReal hMsymm z, Complex.zero_lt_real]
  let x : n → ℝ := fun i ↦ (z i).re; let y : n → ℝ := fun i ↦ (z i).im
  have hxnn : 0 ≤ x ⬝ᵥ (M *ᵥ x) := by simpa using hM.posSemidef.dotProduct_mulVec_nonneg x
  have hynn : 0 ≤ y ⬝ᵥ (M *ᵥ y) := by simpa using hM.posSemidef.dotProduct_mulVec_nonneg y
  by_cases hx0 : x = 0
  · have hy0 : y ≠ 0 := fun hy ↦ hz (funext fun i ↦ Complex.ext (congrFun hx0 i) (congrFun hy i))
    exact add_pos_of_nonneg_of_pos hxnn (by simpa using hM.dotProduct_mulVec_pos hy0)
  · exact add_pos_of_pos_of_nonneg (by simpa using hM.dotProduct_mulVec_pos hx0) hynn

private lemma smul_real_eq_smul_complex {m n : Type*} (c : ℝ) (M : Matrix m n ℂ) :
    c • M = (c : ℂ) • M := by ext i j; simp [Complex.real_smul]

private lemma posSemidef_smul_real_complex {n : Type*} {c : ℝ} (hc : 0 ≤ c)
    {M : Matrix n n ℂ} (hM : M.PosSemidef) : (c • M).PosSemidef := by
  rw [smul_real_eq_smul_complex]; exact hM.smul (Complex.zero_le_real.mpr hc)

private lemma posDef_smul_real_complex {n : Type*} {c : ℝ} (hc : 0 < c)
    {M : Matrix n n ℂ} (hM : M.PosDef) : (c • M).PosDef := by
  rw [smul_real_eq_smul_complex]; exact hM.smul (Complex.zero_lt_real.mpr hc)

private lemma norm_toLp_two_sq {n : Type*} [Fintype n] (x : n → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)

private lemma quad_sub_smul_expand {n : Type*} [Fintype n] (U V U' V' P : Matrix n n ℂ) (w : ℂ) :
    (U - star w • V) * P * (U' - w • V') =
      U * P * U' - w • (U * P * V') - star w • (V * P * U') + (star w * w) • (V * P * V') := by
  calc (U - star w • V) * P * (U' - w • V')
      = U * P * U' - w • (U * P * V') - star w • (V * P * U') +
          (w * star w) • (V * P * V') := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub,
          smul_smul]; abel
    _ = _ := by rw [mul_comm w (star w)]

private lemma norm_lt_one_of_posDef_stein {n : Type*} [Fintype n] [DecidableEq n]
    {P M : Matrix n n ℂ} (hP : P.PosDef) (hLyap : (P - Mᴴ * P * M).PosDef)
    {ζ : ℂ} (hζ : M.charpoly.IsRoot ζ) : ‖ζ‖ < 1 := by
  obtain ⟨v, hv_ne, hMv⟩ := (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul).mp
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hζ)
  have hquad : 0 < star v ⬝ᵥ ((P - Mᴴ * P * M) *ᵥ v) := hLyap.dotProduct_mulVec_pos hv_ne
  have hPquad : 0 < star v ⬝ᵥ (P *ᵥ v) := hP.dotProduct_mulVec_pos hv_ne
  have hconj :
      star v ⬝ᵥ ((Mᴴ * P * M) *ᵥ v) = ((‖ζ‖ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (P *ᵥ v)) := by
    have hstar : star ζ * ζ = ((‖ζ‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    calc star v ⬝ᵥ ((Mᴴ * P * M) *ᵥ v)
        = (star v ᵥ* Mᴴ) ⬝ᵥ (P *ᵥ (M *ᵥ v)) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec]
      _ = star (M *ᵥ v) ⬝ᵥ (P *ᵥ (M *ᵥ v)) := by rw [← Matrix.star_mulVec]
      _ = star (ζ • v) ⬝ᵥ (P *ᵥ (ζ • v)) := by rw [hMv]
      _ = (star ζ * ζ) * (star v ⬝ᵥ (P *ᵥ v)) := by
          simp [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, mul_assoc, mul_left_comm]
      _ = ((‖ζ‖ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (P *ᵥ v)) := by rw [hstar]
  have hdiff : star v ⬝ᵥ ((P - Mᴴ * P * M) *ᵥ v) =
      ((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (P *ᵥ v)) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, hconj]; push_cast; ring
  rw [hdiff] at hquad
  obtain ⟨hP_re, hP_im⟩ := Complex.pos_iff.mp hPquad; obtain ⟨hQ_re, _⟩ := Complex.pos_iff.mp hquad
  have hmul_re : ((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (P *ᵥ v)) =
      (((1 - ‖ζ‖ ^ 2) * (star v ⬝ᵥ (P *ᵥ v)).re : ℝ) : ℂ) :=
    Complex.ext (by simp [← hP_im]) (by simp [← hP_im])
  rw [hmul_re, Complex.ofReal_re] at hQ_re
  have h1 : 0 < 1 - ‖ζ‖ ^ 2 := pos_of_mul_pos_left hQ_re hP_re.le
  nlinarith [norm_nonneg ζ]

private lemma posSemidef_riccatiStep_sub {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef) :
    (Matrix.riccatiStep A B Q R P - Q).PosSemidef := by
  rw [Matrix.riccatiStep_eq_joseph A B hQ hR hP, add_assoc, add_sub_cancel_left]
  exact (posSemidef_transpose_mul_mul _ hR.posSemidef).add (posSemidef_transpose_mul_mul _ hP)

private lemma lqr_cross_identities {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} (hP : P.PosSemidef) (hR : R.PosDef) :
    let K := Matrix.lqrGain A B R P
    let S := Matrix.lqrControlHessian B R P
    Aᵀ * P * (B * K) = Kᵀ * S * K ∧ (B * K)ᵀ * P * A = Kᵀ * S * K ∧
      (B * K)ᵀ * P * (B * K) = Kᵀ * S * K - Kᵀ * R * K ∧
      Kᵀ * S * K = Q + Aᵀ * P * A - Matrix.riccatiStep A B Q R P := by
  intro K S; have hS : IsUnit S := (Matrix.posDef_lqrControlHessian B hR hP).isUnit
  have hSK : S * K = Bᵀ * P * A := Matrix.lqrControlHessian_mul_lqrGain A B hS
  have hKTS : Kᵀ * S = Aᵀ * P * B :=
    Matrix.transpose_lqrGain_mul_lqrControlHessian A B hR.isHermitian.isSymm
      hP.isHermitian.isSymm hS
  refine ⟨by rw [← Matrix.mul_assoc, hKTS],
    by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc, hSK], ?_, ?_⟩
  · calc (B * K)ᵀ * P * (B * K) = Kᵀ * (Bᵀ * P * B) * K := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Kᵀ * (S - R) * K := by congr 2; dsimp only [S]; rw [Matrix.lqrControlHessian_def]; abel
      _ = Kᵀ * S * K - Kᵀ * R * K := by rw [Matrix.mul_sub, Matrix.sub_mul]
  · rw [Matrix.riccatiStep_def]
    have hKTSK_ricc : Kᵀ * S * K = Aᵀ * P * B * S⁻¹ * (Bᵀ * P * A) := by
      rw [hKTS]; dsimp only [K, S]; rw [Matrix.lqrGain_def, ← Matrix.mul_assoc]
    rw [← hKTSK_ricc]; abel

end PrivateHelpers

/-! ### 1. Complex Hermitian LQR Lyapunov Identity -/

section HermitianLQR

/-- Real auxiliary scalar `lambdaBar μ = 2 * μ.re - ‖μ‖ ^ 2 = 1 - ‖μ - 1‖ ^ 2`. -/
@[expose] noncomputable def lambdaBar (μ : ℂ) : ℝ := 2 * μ.re - ‖μ‖ ^ 2

/-- Definitional formula for `lambdaBar`. -/
theorem lambdaBar_def (μ : ℂ) : lambdaBar μ = 2 * μ.re - ‖μ‖ ^ 2 := rfl

/-- Evaluation formula for `lambdaBar`. -/
@[simp, grind =]
lemma lambdaBar_eq (μ : ℂ) : lambdaBar μ = 2 * μ.re - ‖μ‖ ^ 2 := rfl

/-- Exact squared-distance identity `1 - (2 * μ.re - ‖μ‖ ^ 2) = ‖μ - 1‖ ^ 2`. -/
theorem one_sub_lambdaBar_eq_norm_sq (μ : ℂ) : 1 - lambdaBar μ = ‖μ - 1‖ ^ 2 := by
  rw [lambdaBar_eq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]; ring

/-- `0 ≤ lambdaBar μ` if and only if `μ` lies in the closed unit disc `‖μ - 1‖ ≤ 1`. -/
theorem lambdaBar_nonneg_iff (μ : ℂ) : 0 ≤ lambdaBar μ ↔ ‖μ - 1‖ ≤ 1 := by
  have h := one_sub_lambdaBar_eq_norm_sq μ
  refine ⟨fun hlb ↦ le_of_sq_le_sq (by linarith) zero_le_one, fun hle ↦ ?_⟩
  nlinarith [norm_nonneg (μ - 1)]

/-- `0 < lambdaBar μ` if and only if `μ` lies in the open unit disc `‖μ - 1‖ < 1`. -/
theorem lambdaBar_pos_iff (μ : ℂ) : 0 < lambdaBar μ ↔ ‖μ - 1‖ < 1 := by
  have h := one_sub_lambdaBar_eq_norm_sq μ
  refine ⟨fun hlb ↦ ?_, fun hlt ↦ ?_⟩ <;> nlinarith [norm_nonneg (μ - 1)]

/-- Lemma 4 (eq. (18), `Consensus_RHC_one_column.tex:421-428`):
complex Hermitian LQR Lyapunov identity decomposing `P.map ofReal - Aμᴴ * P.map ofReal * Aμ`
in terms of `Q`, `P - riccatiStep A B Q R P`, and `Kᵀ * R * K`. -/
theorem hermitian_lyap_lqr_sub_eq {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} (hP : P.PosSemidef) (hR : R.PosDef) (μ : ℂ) :
    let K := Matrix.lqrGain A B R P
    let lbar : ℝ := 2 * μ.re - ‖μ‖ ^ 2
    let Aμ := A.map Complex.ofRealHom - μ • (B * K).map Complex.ofRealHom
    P.map Complex.ofRealHom - Aμᴴ * P.map Complex.ofRealHom * Aμ =
      (1 - lbar) • P.map Complex.ofRealHom + (lbar - 1) • (Aᵀ * P * A).map Complex.ofRealHom +
        lbar • Q.map Complex.ofRealHom +
        lbar • (P - Matrix.riccatiStep A B Q R P).map Complex.ofRealHom +
        ‖μ‖ ^ 2 • (Kᵀ * R * K).map Complex.ofRealHom := by
  intro K lbar Aμ; let S := Matrix.lqrControlHessian B R P
  obtain ⟨hKTSK_eq1, hKTSK_eq2, hKBK, hRicc⟩ := lqr_cross_identities A B Q hP hR
  have hμ_sum : (star μ + μ) = ((2 * μ.re : ℝ) : ℂ) := by
    rw [RCLike.star_def, add_comm, Complex.add_conj]
  have hμ_prod : star μ * μ = ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hquad : Aμᴴ * P.map Complex.ofRealHom * Aμ =
      (Aᵀ * P * A).map Complex.ofRealHom - (star μ + μ) • (Kᵀ * S * K).map Complex.ofRealHom +
        (star μ * μ) • (Kᵀ * S * K - Kᵀ * R * K).map Complex.ofRealHom := by
    have hAμH : Aμᴴ = Aᵀ.map Complex.ofRealHom - star μ • ((B * K)ᵀ).map Complex.ofRealHom := by
      dsimp only [Aμ]; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        map_ofReal_conjTranspose, map_ofReal_conjTranspose]
    rw [hAμH]; dsimp only [Aμ]
    rw [quad_sub_smul_expand]; simp only [← map_ofReal_mul]
    rw [hKTSK_eq1, hKTSK_eq2, hKBK, add_smul]; abel
  rw [hquad, hμ_sum, hμ_prod, map_ofReal_sub, smul_sub, ← smul_real_eq_smul_complex,
    ← smul_real_eq_smul_complex, ← smul_real_eq_smul_complex]
  have hK_collect : P.map Complex.ofRealHom - ((Aᵀ * P * A).map Complex.ofRealHom -
      (2 * μ.re) • (Kᵀ * S * K).map Complex.ofRealHom +
      (‖μ‖ ^ 2 • (Kᵀ * S * K).map Complex.ofRealHom -
        ‖μ‖ ^ 2 • (Kᵀ * R * K).map Complex.ofRealHom)) =
      P.map Complex.ofRealHom - (Aᵀ * P * A).map Complex.ofRealHom +
        lbar • (Kᵀ * S * K).map Complex.ofRealHom +
        ‖μ‖ ^ 2 • (Kᵀ * R * K).map Complex.ofRealHom := by
    have hsmul : lbar • (Kᵀ * S * K).map Complex.ofRealHom =
        (2 * μ.re) • (Kᵀ * S * K).map Complex.ofRealHom -
          ‖μ‖ ^ 2 • (Kᵀ * S * K).map Complex.ofRealHom := by
      dsimp only [lbar]; exact sub_smul _ _ _
    rw [hsmul]; abel
  have h1 : (1 - lbar) • P.map Complex.ofRealHom =
      P.map Complex.ofRealHom - lbar • P.map Complex.ofRealHom := by rw [sub_smul, one_smul]
  have h2 : (lbar - 1) • (Aᵀ * P * A).map Complex.ofRealHom =
      lbar • (Aᵀ * P * A).map Complex.ofRealHom - (Aᵀ * P * A).map Complex.ofRealHom := by
    rw [sub_smul, one_smul]
  rw [hK_collect, hRicc, map_ofReal_sub, map_ofReal_add, smul_sub, smul_add, h1, h2,
    map_ofReal_sub, smul_sub]; abel

private lemma lemma_special_G_i_residual_eq {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} (hP : P.PosSemidef) (hR : R.PosDef) (μ : ℂ) :
    let K := Matrix.lqrGain A B R P
    let lbar : ℝ := 2 * μ.re - ‖μ‖ ^ 2
    let Aμ := A.map Complex.ofRealHom - μ • (B * K).map Complex.ofRealHom
    P.map Complex.ofRealHom - Aμᴴ * P.map Complex.ofRealHom * Aμ -
      ((1 - lbar) • P.map Complex.ofRealHom + (lbar - 1) • (Aᵀ * P * A).map Complex.ofRealHom +
        lbar • Q.map Complex.ofRealHom) =
      lbar • (P - Matrix.riccatiStep A B Q R P).map Complex.ofRealHom +
        ‖μ‖ ^ 2 • (Kᵀ * R * K).map Complex.ofRealHom := by
  intro K lbar Aμ; have hid := hermitian_lyap_lqr_sub_eq A B Q hP hR μ
  dsimp only at hid; rw [hid]; abel

/-- Lemma 4 (`Consensus_RHC_one_column.tex:421-428`), semidefinite:
when `‖μ - 1‖ ≤ 1` and `(P - Matrix.riccatiStep A B Q R P).PosSemidef`, the residual matrix is
positive semidefinite. -/
theorem lemma_special_G_i_posSemidef {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} (hP : P.PosSemidef) (hR : R.PosDef)
    (hmono : (P - Matrix.riccatiStep A B Q R P).PosSemidef) {μ : ℂ} (hμ : ‖μ - 1‖ ≤ 1) :
    let K := Matrix.lqrGain A B R P
    let lbar : ℝ := 2 * μ.re - ‖μ‖ ^ 2
    let Aμ := A.map Complex.ofRealHom - μ • (B * K).map Complex.ofRealHom
    (P.map Complex.ofRealHom - Aμᴴ * P.map Complex.ofRealHom * Aμ -
      ((1 - lbar) • P.map Complex.ofRealHom + (lbar - 1) • (Aᵀ * P * A).map Complex.ofRealHom +
        lbar • Q.map Complex.ofRealHom)).PosSemidef := by
  intro K lbar Aμ; rw [lemma_special_G_i_residual_eq A B Q hP hR μ]
  exact (posSemidef_smul_real_complex ((lambdaBar_nonneg_iff μ).mpr hμ)
    (posSemidef_map_ofReal hmono)).add (posSemidef_smul_real_complex (sq_nonneg _)
    (posSemidef_map_ofReal (posSemidef_transpose_mul_mul K hR.posSemidef)))

/-- Lemma 4 (`Consensus_RHC_one_column.tex:421-428`), strict form:
when `‖μ - 1‖ < 1` and `(P - Matrix.riccatiStep A B Q R P).PosDef`, the residual matrix is
positive definite. -/
theorem lemma_special_G_i_posDef {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} (hP : P.PosSemidef) (hR : R.PosDef)
    (hmono : (P - Matrix.riccatiStep A B Q R P).PosDef) {μ : ℂ} (hμ : ‖μ - 1‖ < 1) :
    let K := Matrix.lqrGain A B R P
    let lbar : ℝ := 2 * μ.re - ‖μ‖ ^ 2
    let Aμ := A.map Complex.ofRealHom - μ • (B * K).map Complex.ofRealHom
    (P.map Complex.ofRealHom - Aμᴴ * P.map Complex.ofRealHom * Aμ -
      ((1 - lbar) • P.map Complex.ofRealHom + (lbar - 1) • (Aᵀ * P * A).map Complex.ofRealHom +
        lbar • Q.map Complex.ofRealHom)).PosDef := by
  intro K lbar Aμ; rw [lemma_special_G_i_residual_eq A B Q hP hR μ]
  exact (posDef_smul_real_complex ((lambdaBar_pos_iff μ).mpr hμ)
    (posDef_map_ofReal hmono)).add_posSemidef (posSemidef_smul_real_complex (sq_nonneg _)
    (posSemidef_map_ofReal (posSemidef_transpose_mul_mul K hR.posSemidef)))

/-- Real `μ = 1` closed-loop LQR Lyapunov identity:
`P - (A - B * K)ᵀ * P * (A - B * K) = Q + Kᵀ * R * K + (P - Matrix.riccatiStep A B Q R P)`. -/
theorem closedLoop_lyap_sub_eq {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} (hP : P.PosSemidef) (hR : R.PosDef) :
    let K := Matrix.lqrGain A B R P
    P - (A - B * K)ᵀ * P * (A - B * K) =
      Q + Kᵀ * R * K + (P - Matrix.riccatiStep A B Q R P) := by
  intro K; let S := Matrix.lqrControlHessian B R P
  obtain ⟨hKTSK_eq1, hKTSK_eq2, hKBK, hRicc⟩ := lqr_cross_identities A B Q hP hR
  have hquad : (A - B * K)ᵀ * P * (A - B * K) = Aᵀ * P * A - Kᵀ * S * K - Kᵀ * R * K := by
    calc (A - B * K)ᵀ * P * (A - B * K)
        = Aᵀ * P * A - Aᵀ * P * (B * K) - (B * K)ᵀ * P * A + (B * K)ᵀ * P * (B * K) := by
          simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
      _ = Aᵀ * P * A - Kᵀ * S * K - Kᵀ * R * K := by rw [hKTSK_eq1, hKTSK_eq2, hKBK]; abel
  rw [hquad, hRicc]; abel

end HermitianLQR

/-! ### 2. Euclidean Operator Norm Bounds and Auxiliary Sequence Bound -/

section DeltaAuxiliary

/-- A real square matrix `M` satisfies a Euclidean `ℓ₂` operator-norm bound `c` if
`‖WithLp.toLp 2 (M *ᵥ x)‖ ≤ c * ‖WithLp.toLp 2 x‖` for every `x : n → ℝ`. -/
@[expose] def euclidOpNormBound {n : Type*} [Fintype n] (M : Matrix n n ℝ) (c : ℝ) : Prop :=
  ∀ x : n → ℝ, ‖WithLp.toLp 2 (M *ᵥ x)‖ ≤ c * ‖WithLp.toLp 2 x‖

/-- Definitional formula for `euclidOpNormBound`. -/
theorem euclidOpNormBound_def {n : Type*} [Fintype n] (M : Matrix n n ℝ) (c : ℝ) :
    euclidOpNormBound M c = ∀ x : n → ℝ, ‖WithLp.toLp 2 (M *ᵥ x)‖ ≤ c * ‖WithLp.toLp 2 x‖ := rfl

/-- Characterization of `euclidOpNormBound`. -/
@[simp, grind =]
lemma euclidOpNormBound_iff {n : Type*} [Fintype n] (M : Matrix n n ℝ) (c : ℝ) :
    euclidOpNormBound M c ↔ ∀ x : n → ℝ, ‖WithLp.toLp 2 (M *ᵥ x)‖ ≤ c * ‖WithLp.toLp 2 x‖ :=
  Iff.rfl

/-- Every matrix `M : Matrix n n ℝ` satisfies `euclidOpNormBound` with its exact `ℓ₂` operator norm
`‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖`. -/
theorem euclidOpNormBound_toEuclideanCLM {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : euclidOpNormBound M ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ := fun x ↦ by
  simpa only [Matrix.toEuclideanCLM_toLp] using
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm (WithLp.toLp 2 x)

/-- Quadratic-form upper bound deduced from `euclidOpNormBound` via Cauchy–Schwarz. -/
theorem dotProduct_mulVec_le_of_euclidOpNormBound {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} {c : ℝ} (hM : euclidOpNormBound M c) (x : n → ℝ) :
    x ⬝ᵥ (M *ᵥ x) ≤ c * (x ⬝ᵥ x) := by
  let u : EuclideanSpace ℝ n := WithLp.toLp 2 x
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 (M *ᵥ x)
  have hinner : x ⬝ᵥ (M *ᵥ x) = @inner ℝ (EuclideanSpace ℝ n) _ u v := by
    simp [u, v, dotProduct, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  calc x ⬝ᵥ (M *ᵥ x) = @inner ℝ (EuclideanSpace ℝ n) _ u v := hinner
    _ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
    _ ≤ ‖u‖ * (c * ‖u‖) := mul_le_mul_of_nonneg_left (hM x) (norm_nonneg u)
    _ = c * (‖u‖ ^ 2) := by ring
    _ = c * (x ⬝ᵥ x) := by rw [norm_toLp_two_sq]

/-- Lemma 5 (`Consensus_RHC_one_column.tex:458-464`, repaired):
Euclidean `ℓ₂` operator-norm bound on `rhcDelta A B Q QN R 1 s` over `0 .. s - 1`. -/
theorem rhcDelta_euclid_bound {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q QN : Matrix n n ℝ) (R : Matrix m m ℝ)
    (s : ℕ) {ρbar nQ nQN : ℝ} (hρ_nn : 0 ≤ ρbar)
    (hρ : ∀ k < s, euclidOpNormBound
      (Aᵀ * (1 + rhcP A B Q QN R 1 k * B * R⁻¹ * Bᵀ)⁻¹) ρbar)
    (hnQ : euclidOpNormBound Q nQ) (hnQN : euclidOpNormBound QN nQN) :
    euclidOpNormBound (rhcDelta A B Q QN R 1 s)
      (ρbar ^ s * nQN + ∑ l ∈ Finset.range s, ρbar ^ l * nQ) := by
  induction s with
  | zero =>
    intro x; simpa [rhcDelta_zero, Matrix.neg_mulVec, WithLp.toLp_neg, norm_neg] using hnQN x
  | succ s ih =>
    intro x; have ihs := ih (fun k hk ↦ hρ k (Nat.lt_succ_of_lt hk)) x
    let K_s := Aᵀ * (1 + rhcP A B Q QN R 1 s * B * R⁻¹ * Bᵀ)⁻¹
    have hstep : rhcDelta A B Q QN R 1 (s + 1) *ᵥ x =
        K_s *ᵥ (rhcDelta A B Q QN R 1 s *ᵥ x) - Q *ᵥ x := by
      dsimp only [K_s]; rw [rhcDelta_succ, Matrix.sub_mulVec, Matrix.mulVec_mulVec, one_smul]
    have hsum : ρbar ^ (s + 1) * nQN + ∑ l ∈ Finset.range (s + 1), ρbar ^ l * nQ =
        ρbar * (ρbar ^ s * nQN + ∑ l ∈ Finset.range s, ρbar ^ l * nQ) + nQ := by
      rw [Finset.sum_range_succ', pow_zero, one_mul, mul_add, Finset.mul_sum]
      simp_rw [pow_succ', mul_assoc]; ring
    calc ‖WithLp.toLp 2 (rhcDelta A B Q QN R 1 (s + 1) *ᵥ x)‖
        = ‖WithLp.toLp 2 (K_s *ᵥ (rhcDelta A B Q QN R 1 s *ᵥ x)) - WithLp.toLp 2 (Q *ᵥ x)‖ := by
          rw [hstep, WithLp.toLp_sub]
      _ ≤ ‖WithLp.toLp 2 (K_s *ᵥ (rhcDelta A B Q QN R 1 s *ᵥ x))‖ + ‖WithLp.toLp 2 (Q *ᵥ x)‖ :=
          norm_sub_le _ _
      _ ≤ ρbar * ‖WithLp.toLp 2 (rhcDelta A B Q QN R 1 s *ᵥ x)‖ + nQ * ‖WithLp.toLp 2 x‖ :=
          add_le_add (hρ s (Nat.lt_succ_self s) _) (hnQ x)
      _ ≤ ρbar * ((ρbar ^ s * nQN + ∑ l ∈ Finset.range s, ρbar ^ l * nQ) * ‖WithLp.toLp 2 x‖) +
            nQ * ‖WithLp.toLp 2 x‖ :=
          add_le_add (mul_le_mul_of_nonneg_left ihs hρ_nn) le_rfl
      _ = (ρbar ^ (s + 1) * nQN + ∑ l ∈ Finset.range (s + 1), ρbar ^ l * nQ) *
            ‖WithLp.toLp 2 x‖ := by rw [hsum]; ring

end DeltaAuxiliary

/-! ### 3. General LTI Sufficient Consensus Conditions -/

section GeneralLTISufficient

/-- Lemma 3 (`Consensus_RHC_one_column.tex:417-419`):
backward Loewner monotonicity propagation for `Matrix.riccatiIter A B Q R QN`. -/
theorem posSemidef_riccatiIter_sub_succ {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef)
    (hmono : (QN - Matrix.riccatiIter A B Q R QN 1).PosSemidef) (k : ℕ) :
    (Matrix.riccatiIter A B Q R QN k - Matrix.riccatiIter A B Q R QN (k + 1)).PosSemidef := by
  induction k with
  | zero => exact hmono
  | succ k ih =>
    rw [Matrix.riccatiIter_succ, Matrix.riccatiIter_succ]
    exact Matrix.posSemidef_riccatiStep_sub_riccatiStep A B hQ hR
      (Matrix.posSemidef_riccatiIter A B hQ hR hQN (k + 1)) ih

/-- Strict positive definiteness of all backward Riccati iterates under `Q.PosDef` and
`(QN - Matrix.riccatiIter A B Q R QN 1).PosSemidef`. -/
theorem posDef_riccatiIter_of_posDef {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosDef) (hQN : QN.PosSemidef) (hR : R.PosDef)
    (hmono : (QN - Matrix.riccatiIter A B Q R QN 1).PosSemidef) (k : ℕ) :
    (Matrix.riccatiIter A B Q R QN k).PosDef := by
  have hsucc : (Matrix.riccatiIter A B Q R QN (k + 1) - Q).PosSemidef := by
    rw [Matrix.riccatiIter_succ]
    exact posSemidef_riccatiStep_sub A B hQ.posSemidef hR
      (Matrix.posSemidef_riccatiIter A B hQ.posSemidef hR hQN k)
  exact Matrix.posDef_of_posDef_of_posSemidef_sub
    (Matrix.posDef_of_posDef_of_posSemidef_sub hQ hsucc)
    (posSemidef_riccatiIter_sub_succ A B hQ.posSemidef hQN hR hmono k)

/-- Complex closed-loop mode matrix `M_μ = (A - B * K) + (1 - μ) • (B * (-(S⁻¹ * Bᵀ * Δ₁)))`
for graph-Laplacian eigenvalue parameter `μ` in general LTI distributed RHC, where
`P₁ = Matrix.riccatiIter A B Q R QN (N - 1)`, `Δ₁ = rhcDelta A B Q QN R 1 (N - 1)`,
`K = Matrix.lqrGain A B R P₁`, and `S = Matrix.lqrControlHessian B R P₁`. -/
@[expose] noncomputable def rhcClosedLoopMode {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q QN : Matrix n n ℝ)
    (R : Matrix m m ℝ) (N : ℕ) (μ : ℂ) : Matrix n n ℂ :=
  let P₁ := Matrix.riccatiIter A B Q R QN (N - 1)
  let Δ₁ := rhcDelta A B Q QN R 1 (N - 1)
  let K := Matrix.lqrGain A B R P₁
  let S := Matrix.lqrControlHessian B R P₁
  (A + B * (-K)).map Complex.ofRealHom +
    (1 - μ) • (B * (-(S⁻¹ * Bᵀ * Δ₁))).map Complex.ofRealHom

/-- Definitional formula for `rhcClosedLoopMode`. -/
theorem rhcClosedLoopMode_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q QN : Matrix n n ℝ)
    (R : Matrix m m ℝ) (N : ℕ) (μ : ℂ) :
    rhcClosedLoopMode A B Q QN R N μ =
      (A + B * (-Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R QN (N - 1)))).map
          Complex.ofRealHom +
        (1 - μ) • (B * (-((Matrix.lqrControlHessian B R
          (Matrix.riccatiIter A B Q R QN (N - 1)))⁻¹ *
          Bᵀ * rhcDelta A B Q QN R 1 (N - 1)))).map Complex.ofRealHom := rfl

/-- Evaluation formula for `rhcClosedLoopMode`. -/
@[simp, grind =]
lemma rhcClosedLoopMode_apply {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q QN : Matrix n n ℝ)
    (R : Matrix m m ℝ) (N : ℕ) (μ : ℂ) :
    rhcClosedLoopMode A B Q QN R N μ =
      (A + B * (-Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R QN (N - 1)))).map
          Complex.ofRealHom +
        (1 - μ) • (B * (-((Matrix.lqrControlHessian B R
          (Matrix.riccatiIter A B Q R QN (N - 1)))⁻¹ *
          Bᵀ * rhcDelta A B Q QN R 1 (N - 1)))).map Complex.ofRealHom := rfl

/-- Theorem 3 (`Consensus_RHC_one_column.tex:406-414`), direct form:
matrix-quadratic sufficient condition for Schur stability of
`M_μ = rhcClosedLoopMode A B Q QN R N μ` for general LTI systems. -/
theorem col_sufficient_LTI_direct {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosDef) (hQN : QN.PosSemidef) (hR : R.PosDef) {N : ℕ} (hN : 0 < N)
    (hmono : (QN - Matrix.riccatiIter A B Q R QN 1).PosSemidef) (μ : ℂ)
    (hcond :
      let P₁ := Matrix.riccatiIter A B Q R QN (N - 1)
      let Δ₁ := rhcDelta A B Q QN R 1 (N - 1)
      let K := Matrix.lqrGain A B R P₁
      let S := Matrix.lqrControlHessian B R P₁
      let Abar := A - B * K
      (Q - (2 * ‖μ - 1‖ ^ 2) • (Δ₁ᵀ * B * S⁻¹ * Bᵀ * Δ₁) -
        Abarᵀ * P₁ * B * S⁻¹ * Bᵀ * P₁ * Abar).PosDef) :
    let P₁ := Matrix.riccatiIter A B Q R QN (N - 1)
    let M_μ := rhcClosedLoopMode A B Q QN R N μ
    (P₁.map Complex.ofRealHom - M_μᴴ * P₁.map Complex.ofRealHom * M_μ).PosDef ∧
      ∀ ζ : ℂ, M_μ.charpoly.IsRoot ζ → ‖ζ‖ < 1 := by
  intro P₁ M_μ; let Δ₁ := rhcDelta A B Q QN R 1 (N - 1); let K := Matrix.lqrGain A B R P₁
  let S := Matrix.lqrControlHessian B R P₁
  have hP₁_pos : P₁.PosDef := posDef_riccatiIter_of_posDef A B hQ hQN hR hmono (N - 1)
  have hP₁ : P₁.PosSemidef := hP₁_pos.posSemidef
  have hP₁₀ : (P₁ - Matrix.riccatiStep A B Q R P₁).PosSemidef := by
    have hsucc : Matrix.riccatiIter A B Q R QN N = Matrix.riccatiStep A B Q R P₁ := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, Matrix.riccatiIter_succ]
    rw [← hsucc]; simpa only [show (N - 1) + 1 = N by omega] using
      posSemidef_riccatiIter_sub_succ A B hQ.posSemidef hQN hR hmono (N - 1)
  have hS_pos : S.PosDef := Matrix.posDef_lqrControlHessian B hR hP₁
  have hSinv_pos : S⁻¹.PosDef := hS_pos.inv
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_pos.isUnit
  have hSinvSymm : S⁻¹.IsSymm := hSinv_pos.isHermitian.isSymm
  let Abar := A - B * K; let E : Matrix n n ℝ := B * S⁻¹ * Bᵀ * Δ₁; let z : ℂ := 1 - μ
  have hM_eq : M_μ = Abar.map Complex.ofRealHom - z • E.map Complex.ofRealHom := by
    dsimp only [M_μ, rhcClosedLoopMode, z, Abar, E, K, S, Δ₁, P₁]
    rw [Matrix.mul_neg, Matrix.mul_neg, ← sub_eq_add_neg, map_ofReal_neg, smul_neg,
      ← sub_eq_add_neg]; simp only [Matrix.mul_assoc]
  have hz_prod : star z * z = ((‖μ - 1‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [z]; rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_sub_rev]
  have hMquad : M_μᴴ * P₁.map Complex.ofRealHom * M_μ =
      (Abarᵀ * P₁ * Abar).map Complex.ofRealHom - z • (Abarᵀ * P₁ * E).map Complex.ofRealHom -
        star z • (Eᵀ * P₁ * Abar).map Complex.ofRealHom +
        ((‖μ - 1‖ ^ 2 : ℝ) : ℂ) • (Eᵀ * P₁ * E).map Complex.ofRealHom := by
    have hM_conj : M_μᴴ = Abarᵀ.map Complex.ofRealHom - star z • Eᵀ.map Complex.ofRealHom := by
      rw [hM_eq, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        map_ofReal_conjTranspose, map_ofReal_conjTranspose]
    rw [hM_conj, hM_eq, quad_sub_smul_expand, hz_prod]; simp only [map_ofReal_mul]
  have hET_eq : Eᵀ = Δ₁ᵀ * B * S⁻¹ * Bᵀ := by
    dsimp only [E]; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hSinvSymm.eq]; simp only [Matrix.mul_assoc]
  let X : Matrix m n ℂ := (Bᵀ * P₁ * Abar).map Complex.ofRealHom
  let Y : Matrix m n ℂ := z • (Bᵀ * Δ₁).map Complex.ofRealHom
  have hXY : (X + Y)ᴴ * S⁻¹.map Complex.ofRealHom * (X + Y) =
      (Abarᵀ * P₁ * B * S⁻¹ * Bᵀ * P₁ * Abar).map Complex.ofRealHom +
        z • (Abarᵀ * P₁ * E).map Complex.ofRealHom +
        star z • (Eᵀ * P₁ * Abar).map Complex.ofRealHom +
        ((‖μ - 1‖ ^ 2 : ℝ) : ℂ) • (Δ₁ᵀ * B * S⁻¹ * Bᵀ * Δ₁).map Complex.ofRealHom := by
    have hXH : Xᴴ = (Abarᵀ * P₁ * B).map Complex.ofRealHom := by
      dsimp only [X]; rw [map_ofReal_conjTranspose, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hP₁.isHermitian.isSymm.eq, Matrix.mul_assoc]
    have hYH : Yᴴ = star z • (Δ₁ᵀ * B).map Complex.ofRealHom := by
      dsimp only [Y]; rw [Matrix.conjTranspose_smul, map_ofReal_conjTranspose,
        Matrix.transpose_mul, Matrix.transpose_transpose]
    calc (X + Y)ᴴ * S⁻¹.map Complex.ofRealHom * (X + Y)
        = Xᴴ * S⁻¹.map Complex.ofRealHom * X + Xᴴ * S⁻¹.map Complex.ofRealHom * Y +
            Yᴴ * S⁻¹.map Complex.ofRealHom * X + Yᴴ * S⁻¹.map Complex.ofRealHom * Y := by
          simp only [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add]; abel
      _ = (Abarᵀ * P₁ * B * S⁻¹ * (Bᵀ * P₁ * Abar)).map Complex.ofRealHom +
            z • (Abarᵀ * P₁ * B * S⁻¹ * (Bᵀ * Δ₁)).map Complex.ofRealHom +
            star z • (Δ₁ᵀ * B * S⁻¹ * (Bᵀ * P₁ * Abar)).map Complex.ofRealHom +
            (star z * z) • (Δ₁ᵀ * B * S⁻¹ * (Bᵀ * Δ₁)).map Complex.ofRealHom := by
          rw [hXH, hYH]; dsimp only [X, Y]
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, map_ofReal_mul]
          rw [mul_comm z (star z)]
      _ = _ := by rw [hz_prod]; dsimp only [E]; rw [hET_eq]; simp only [Matrix.mul_assoc]
  have hSinv_R : S⁻¹ - S⁻¹ * (Bᵀ * P₁ * B) * S⁻¹ = S⁻¹ * R * S⁻¹ := by
    have hSR : S - Bᵀ * P₁ * B = R := by dsimp only [S]; rw [Matrix.lqrControlHessian_def]; abel
    calc S⁻¹ - S⁻¹ * (Bᵀ * P₁ * B) * S⁻¹
        = S⁻¹ * S * S⁻¹ - S⁻¹ * (Bᵀ * P₁ * B) * S⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mul]
      _ = S⁻¹ * (S - Bᵀ * P₁ * B) * S⁻¹ := by rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = S⁻¹ * R * S⁻¹ := by rw [hSR]
  have hETPE : Δ₁ᵀ * B * S⁻¹ * Bᵀ * Δ₁ - Eᵀ * P₁ * E = Δ₁ᵀ * B * (S⁻¹ * R * S⁻¹) * Bᵀ * Δ₁ := by
    have h2 : Eᵀ * P₁ * E = Δ₁ᵀ * B * (S⁻¹ * (Bᵀ * P₁ * B) * S⁻¹) * Bᵀ * Δ₁ := by
      rw [hET_eq]; dsimp only [E]; simp only [Matrix.mul_assoc]
    rw [h2, ← hSinv_R]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hclosed := closedLoop_lyap_sub_eq A B Q hP₁ hR
  change P₁ - Abarᵀ * P₁ * Abar = Q + Kᵀ * R * K + (P₁ - Matrix.riccatiStep A B Q R P₁) at hclosed
  let Dmat : Matrix n n ℝ :=
    Q - (2 * ‖μ - 1‖ ^ 2) • (Δ₁ᵀ * B * S⁻¹ * Bᵀ * Δ₁) - Abarᵀ * P₁ * B * S⁻¹ * Bᵀ * P₁ * Abar
  let Rem : Matrix n n ℝ := Δ₁ᵀ * B * (S⁻¹ * R * S⁻¹) * Bᵀ * Δ₁
  have hRem_psd : Rem.PosSemidef := by
    have h := posSemidef_transpose_mul_mul S⁻¹ hR.posSemidef; rw [hSinvSymm.eq] at h
    simpa only [Rem, Matrix.mul_assoc] using
      posSemidef_transpose_mul_mul Δ₁ (posSemidef_mul_mul_transpose B h)
  have hDmat_eq : Dmat.map Complex.ofRealHom + (Kᵀ * R * K).map Complex.ofRealHom +
        (P₁ - Matrix.riccatiStep A B Q R P₁).map Complex.ofRealHom =
      P₁.map Complex.ofRealHom - (Abarᵀ * P₁ * Abar).map Complex.ofRealHom -
        (2 * ‖μ - 1‖ ^ 2) • (Δ₁ᵀ * B * S⁻¹ * Bᵀ * Δ₁).map Complex.ofRealHom -
        (Abarᵀ * P₁ * B * S⁻¹ * Bᵀ * P₁ * Abar).map Complex.ofRealHom := by
    dsimp only [Dmat]; rw [← map_ofReal_add, ← map_ofReal_add]
    have hreal : Dmat + Kᵀ * R * K + (P₁ - Matrix.riccatiStep A B Q R P₁) =
        P₁ - Abarᵀ * P₁ * Abar - (2 * ‖μ - 1‖ ^ 2) • (Δ₁ᵀ * B * S⁻¹ * Bᵀ * Δ₁) -
          Abarᵀ * P₁ * B * S⁻¹ * Bᵀ * P₁ * Abar := by dsimp only [Dmat]; rw [hclosed]; abel
    rw [hreal, map_ofReal_sub, map_ofReal_sub, map_ofReal_sub, map_ofReal_smul]
  have hRem_eq : (‖μ - 1‖ ^ 2) • Rem.map Complex.ofRealHom =
      ((‖μ - 1‖ ^ 2 : ℝ) : ℂ) • (Δ₁ᵀ * B * S⁻¹ * Bᵀ * Δ₁).map Complex.ofRealHom -
        ((‖μ - 1‖ ^ 2 : ℝ) : ℂ) • (Eᵀ * P₁ * E).map Complex.ofRealHom := by
    dsimp only [Rem]; rw [← hETPE, map_ofReal_sub, smul_sub]; simp only [smul_real_eq_smul_complex]
  have h2eq : (2 * ‖μ - 1‖ ^ 2) • (Δ₁ᵀ * B * S⁻¹ * Bᵀ * Δ₁).map Complex.ofRealHom =
      ((‖μ - 1‖ ^ 2 : ℝ) : ℂ) • (Δ₁ᵀ * B * S⁻¹ * Bᵀ * Δ₁).map Complex.ofRealHom +
        ((‖μ - 1‖ ^ 2 : ℝ) : ℂ) • (Δ₁ᵀ * B * S⁻¹ * Bᵀ * Δ₁).map Complex.ofRealHom := by
    rw [two_mul, add_smul, smul_real_eq_smul_complex]
  have hLyap_pos : (P₁.map Complex.ofRealHom - M_μᴴ * P₁.map Complex.ofRealHom * M_μ).PosDef := by
    rw [show P₁.map Complex.ofRealHom - M_μᴴ * P₁.map Complex.ofRealHom * M_μ =
        Dmat.map Complex.ofRealHom + (Kᵀ * R * K).map Complex.ofRealHom +
          (P₁ - Matrix.riccatiStep A B Q R P₁).map Complex.ofRealHom +
          (X + Y)ᴴ * S⁻¹.map Complex.ofRealHom * (X + Y) +
          (‖μ - 1‖ ^ 2) • Rem.map Complex.ofRealHom by
      rw [hDmat_eq, hRem_eq, h2eq, hMquad, hXY]; abel]
    exact ((((posDef_map_ofReal hcond).add_posSemidef
      (posSemidef_map_ofReal (posSemidef_transpose_mul_mul K hR.posSemidef))).add_posSemidef
      (posSemidef_map_ofReal hP₁₀)).add_posSemidef
      ((posDef_map_ofReal hSinv_pos).posSemidef.conjTranspose_mul_mul_same (X + Y))).add_posSemidef
      (posSemidef_smul_real_complex (sq_nonneg _) (posSemidef_map_ofReal hRem_psd))
  exact ⟨hLyap_pos, fun ζ hζ ↦ norm_lt_one_of_posDef_stein (posDef_map_ofReal hP₁_pos) hLyap_pos hζ⟩

/-- Theorem 3 (`Consensus_RHC_one_column.tex:406-414`), norm form:
Euclidean-norm sufficient condition for Schur stability of `M_μ` using `rhcDelta_euclid_bound`. -/
theorem col_sufficient_LTI_norm {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] [Nonempty n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosDef) (hQN : QN.PosSemidef) (hR : R.PosDef) {N : ℕ} (hN : 0 < N)
    (hmono : (QN - Matrix.riccatiIter A B Q R QN 1).PosSemidef)
    {ρbar nQ nQN nSinv nXi : ℝ} (hρ_nn : 0 ≤ ρbar)
    (hρ : ∀ k < N - 1, euclidOpNormBound
      (Aᵀ * (1 + rhcP A B Q QN R 1 k * B * R⁻¹ * Bᵀ)⁻¹) ρbar)
    (hnQ : euclidOpNormBound Q nQ) (hnQN : euclidOpNormBound QN nQN)
    (hnSinv :
      let P₁ := Matrix.riccatiIter A B Q R QN (N - 1)
      let S := Matrix.lqrControlHessian B R P₁
      ∀ y : n → ℝ, y ⬝ᵥ ((B * S⁻¹ * Bᵀ) *ᵥ y) ≤ nSinv * (y ⬝ᵥ y))
    (hnXi :
      let P₁ := Matrix.riccatiIter A B Q R QN (N - 1)
      let K := Matrix.lqrGain A B R P₁
      let S := Matrix.lqrControlHessian B R P₁
      let Abar := A - B * K
      ∀ x : n → ℝ, x ⬝ᵥ ((Abarᵀ * P₁ * B * S⁻¹ * Bᵀ * P₁ * Abar) *ᵥ x) ≤ nXi * (x ⬝ᵥ x))
    (μ : ℂ)
    (hcond :
      let D := ρbar ^ (N - 1) * nQN + ∑ l ∈ Finset.range (N - 1), ρbar ^ l * nQ
      (Q - (2 * ‖μ - 1‖ ^ 2 * nSinv * D ^ 2 + nXi) • (1 : Matrix n n ℝ)).PosDef) :
    let P₁ := Matrix.riccatiIter A B Q R QN (N - 1)
    let M_μ := rhcClosedLoopMode A B Q QN R N μ
    (P₁.map Complex.ofRealHom - M_μᴴ * P₁.map Complex.ofRealHom * M_μ).PosDef ∧
      ∀ ζ : ℂ, M_μ.charpoly.IsRoot ζ → ‖ζ‖ < 1 := by
  intro P₁ M_μ; let Δ₁ := rhcDelta A B Q QN R 1 (N - 1); let K := Matrix.lqrGain A B R P₁
  let S := Matrix.lqrControlHessian B R P₁
  let D := ρbar ^ (N - 1) * nQN + ∑ l ∈ Finset.range (N - 1), ρbar ^ l * nQ; let Abar := A - B * K
  have hP₁ : P₁.PosSemidef := Matrix.posSemidef_riccatiIter A B hQ.posSemidef hR hQN (N - 1)
  have hSinv : S⁻¹.PosDef := (Matrix.posDef_lqrControlHessian B hR hP₁).inv
  have hBSB_psd : (B * S⁻¹ * Bᵀ).PosSemidef := posSemidef_mul_mul_transpose B hSinv.posSemidef
  have hnSinv_nn : 0 ≤ nSinv := by
    obtain ⟨i₀⟩ := ‹Nonempty n›; let e : n → ℝ := Pi.single i₀ 1
    have h0 : 0 ≤ e ⬝ᵥ ((B * S⁻¹ * Bᵀ) *ᵥ e) := by simpa using hBSB_psd.dotProduct_mulVec_nonneg e
    have hle := hnSinv e; have he1 : e ⬝ᵥ e = 1 := by simp [e]
    rw [he1, mul_one] at hle; exact h0.trans hle
  have hΔ_bd : euclidOpNormBound Δ₁ D :=
    rhcDelta_euclid_bound A B Q QN R (N - 1) hρ_nn hρ hnQ hnQN
  let M₁ : Matrix n n ℝ := Δ₁ᵀ * B * S⁻¹ * Bᵀ * Δ₁
  let M₂ : Matrix n n ℝ := Abarᵀ * P₁ * B * S⁻¹ * Bᵀ * P₁ * Abar
  have hM₁_symm : M₁.IsSymm := by
    simpa only [M₁, Matrix.mul_assoc] using isSymm_transpose_mul_mul Δ₁ hBSB_psd.isHermitian.isSymm
  have hM₂_symm : M₂.IsSymm := by
    have h2 := isSymm_transpose_mul_mul P₁ hBSB_psd.isHermitian.isSymm
    rw [hP₁.isHermitian.isSymm.eq] at h2
    simpa only [M₂, Matrix.mul_assoc] using isSymm_transpose_mul_mul Abar h2
  have hM₁_quad : ∀ x : n → ℝ, x ⬝ᵥ (M₁ *ᵥ x) ≤ (nSinv * D ^ 2) * (x ⬝ᵥ x) := fun x ↦ by
    have heq : x ⬝ᵥ (M₁ *ᵥ x) = (Δ₁ *ᵥ x) ⬝ᵥ ((B * S⁻¹ * Bᵀ) *ᵥ (Δ₁ *ᵥ x)) := by
      simpa only [M₁, Matrix.mul_assoc] using
        dotProduct_transpose_mul_mul_mulVec Δ₁ (B * S⁻¹ * Bᵀ) x
    have hsq : ‖WithLp.toLp 2 (Δ₁ *ᵥ x)‖ ^ 2 ≤ (D * ‖WithLp.toLp 2 x‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (WithLp.toLp 2 (Δ₁ *ᵥ x)), hΔ_bd x]) (hΔ_bd x)
    rw [norm_toLp_two_sq, mul_pow, norm_toLp_two_sq] at hsq
    calc x ⬝ᵥ (M₁ *ᵥ x) = (Δ₁ *ᵥ x) ⬝ᵥ ((B * S⁻¹ * Bᵀ) *ᵥ (Δ₁ *ᵥ x)) := heq
      _ ≤ nSinv * ((Δ₁ *ᵥ x) ⬝ᵥ (Δ₁ *ᵥ x)) := hnSinv (Δ₁ *ᵥ x)
      _ ≤ nSinv * (D ^ 2 * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left hsq hnSinv_nn
      _ = (nSinv * D ^ 2) * (x ⬝ᵥ x) := by ring
  have hgap_psd : ((2 * ‖μ - 1‖ ^ 2 * nSinv * D ^ 2 + nXi) • (1 : Matrix n n ℝ) -
      (2 * ‖μ - 1‖ ^ 2) • M₁ - M₂).PosSemidef := by
    refine posSemidef_of_isSymm_of_quad_nonneg
      (((Matrix.isSymm_one.smul _).sub (hM₁_symm.smul _)).sub hM₂_symm) fun x ↦ ?_
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hmul1 : (2 * ‖μ - 1‖ ^ 2) * (x ⬝ᵥ (M₁ *ᵥ x)) ≤
        (2 * ‖μ - 1‖ ^ 2) * ((nSinv * D ^ 2) * (x ⬝ᵥ x)) :=
      mul_le_mul_of_nonneg_left (hM₁_quad x) (by positivity)
    linarith [hnXi x]
  refine col_sufficient_LTI_direct A B hQ hQN hR hN hmono μ ?_
  change (Q - (2 * ‖μ - 1‖ ^ 2) • M₁ - M₂).PosDef
  rw [show Q - (2 * ‖μ - 1‖ ^ 2) • M₁ - M₂ =
      (Q - (2 * ‖μ - 1‖ ^ 2 * nSinv * D ^ 2 + nXi) • (1 : Matrix n n ℝ)) +
        ((2 * ‖μ - 1‖ ^ 2 * nSinv * D ^ 2 + nXi) • (1 : Matrix n n ℝ) -
          (2 * ‖μ - 1‖ ^ 2) • M₁ - M₂) by abel]
  exact hcond.add_posSemidef hgap_psd

/-- Theorem 3 (`Consensus_RHC_one_column.tex:406-414`), operator-norm
variant accepting `euclidOpNormBound` for `B * S⁻¹ * Bᵀ` and
`Abarᵀ * P₁ * B * S⁻¹ * Bᵀ * P₁ * Abar`. -/
theorem col_sufficient_LTI_norm_of_euclidOpNormBound {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosDef) (hQN : QN.PosSemidef) (hR : R.PosDef) {N : ℕ} (hN : 0 < N)
    (hmono : (QN - Matrix.riccatiIter A B Q R QN 1).PosSemidef)
    {ρbar nQ nQN nSinv nXi : ℝ} (hρ_nn : 0 ≤ ρbar)
    (hρ : ∀ k < N - 1, euclidOpNormBound
      (Aᵀ * (1 + rhcP A B Q QN R 1 k * B * R⁻¹ * Bᵀ)⁻¹) ρbar)
    (hnQ : euclidOpNormBound Q nQ) (hnQN : euclidOpNormBound QN nQN)
    (hnSinv :
      let P₁ := Matrix.riccatiIter A B Q R QN (N - 1)
      let S := Matrix.lqrControlHessian B R P₁
      euclidOpNormBound (B * S⁻¹ * Bᵀ) nSinv)
    (hnXi :
      let P₁ := Matrix.riccatiIter A B Q R QN (N - 1)
      let K := Matrix.lqrGain A B R P₁
      let S := Matrix.lqrControlHessian B R P₁
      let Abar := A - B * K
      euclidOpNormBound (Abarᵀ * P₁ * B * S⁻¹ * Bᵀ * P₁ * Abar) nXi)
    (μ : ℂ)
    (hcond :
      let D := ρbar ^ (N - 1) * nQN + ∑ l ∈ Finset.range (N - 1), ρbar ^ l * nQ
      (Q - (2 * ‖μ - 1‖ ^ 2 * nSinv * D ^ 2 + nXi) • (1 : Matrix n n ℝ)).PosDef) :
    let P₁ := Matrix.riccatiIter A B Q R QN (N - 1)
    let M_μ := rhcClosedLoopMode A B Q QN R N μ
    (P₁.map Complex.ofRealHom - M_μᴴ * P₁.map Complex.ofRealHom * M_μ).PosDef ∧
      ∀ ζ : ℂ, M_μ.charpoly.IsRoot ζ → ‖ζ‖ < 1 :=
  col_sufficient_LTI_norm A B hQ hQN hR hN hmono hρ_nn hρ hnQ hnQN
    (fun y ↦ dotProduct_mulVec_le_of_euclidOpNormBound hnSinv y)
    (fun x ↦ dotProduct_mulVec_le_of_euclidOpNormBound hnXi x) μ hcond

end GeneralLTISufficient

/-! ### 4. One-Dimensional Sufficient Consensus Conditions -/

section OneDimensionalSufficient

/-- Scalar backward Riccati recurrence for one-dimensional agent dynamics
`x(k + 1) = a x(k) + b u(k)`. -/
@[expose] noncomputable def riccati1D (a b q qN r : ℝ) : ℕ → ℝ
  | 0 => qN
  | s + 1 => a ^ 2 * r * riccati1D a b q qN r s / (r + b ^ 2 * riccati1D a b q qN r s) + q

/-- Structural recursion characterization of `riccati1D`. -/
theorem riccati1D_def (a b q qN r : ℝ) :
    riccati1D a b q qN r =
      Nat.rec qN (fun _ ps ↦ a ^ 2 * r * ps / (r + b ^ 2 * ps) + q) := by
  funext s; induction s with
  | zero => rfl
  | succ s ih => exact congrArg (fun ps ↦ a ^ 2 * r * ps / (r + b ^ 2 * ps) + q) ih

/-- At `s = 0`, `riccati1D` equals `qN`. -/
@[simp, grind =]
lemma riccati1D_zero (a b q qN r : ℝ) : riccati1D a b q qN r 0 = qN := rfl

/-- One-step recursion for `riccati1D`. -/
@[simp, grind =]
lemma riccati1D_succ (a b q qN r : ℝ) (s : ℕ) :
    riccati1D a b q qN r (s + 1) =
      a ^ 2 * r * riccati1D a b q qN r s / (r + b ^ 2 * riccati1D a b q qN r s) + q := rfl

/-- Scalar backward auxiliary recurrence `delta1D` for one-dimensional agent dynamics. -/
@[expose] noncomputable def delta1D (a b q qN r : ℝ) : ℕ → ℝ
  | 0 => -qN
  | s + 1 => a * r * delta1D a b q qN r s / (r + b ^ 2 * riccati1D a b q qN r s) - q

/-- Structural recursion characterization of `delta1D`. -/
theorem delta1D_def (a b q qN r : ℝ) :
    delta1D a b q qN r =
      Nat.rec (-qN) (fun s ds ↦ a * r * ds / (r + b ^ 2 * riccati1D a b q qN r s) - q) := by
  funext s; induction s with
  | zero => rfl
  | succ s ih => exact congrArg (fun ds ↦ a * r * ds / (r + b ^ 2 * riccati1D a b q qN r s) - q) ih

/-- At `s = 0`, `delta1D` equals `-qN`. -/
@[simp, grind =]
lemma delta1D_zero (a b q qN r : ℝ) : delta1D a b q qN r 0 = -qN := rfl

/-- One-step recursion for `delta1D`. -/
@[simp, grind =]
lemma delta1D_succ (a b q qN r : ℝ) (s : ℕ) :
    delta1D a b q qN r (s + 1) =
      a * r * delta1D a b q qN r s / (r + b ^ 2 * riccati1D a b q qN r s) - q := rfl

/-- Nonnegativity of `riccati1D` when `0 ≤ q`, `0 ≤ qN`, and `0 < r`. -/
theorem riccati1D_nonneg {a b q qN r : ℝ} (hq : 0 ≤ q) (hqN : 0 ≤ qN) (hr : 0 < r) (s : ℕ) :
    0 ≤ riccati1D a b q qN r s := by
  induction s with
  | zero => exact hqN
  | succ s ih =>
    rw [riccati1D_succ]; have hden : 0 < r + b ^ 2 * riccati1D a b q qN r s := by positivity
    positivity

/-- Strict positivity of `riccati1D` when `0 < q`, `0 < qN`, and `0 < r`. -/
theorem riccati1D_pos {a b q qN r : ℝ} (hq : 0 < q) (hqN : 0 < qN) (hr : 0 < r) (s : ℕ) :
    0 < riccati1D a b q qN r s := by
  induction s with
  | zero => exact hqN
  | succ s ih =>
    rw [riccati1D_succ]; have hden : 0 < r + b ^ 2 * riccati1D a b q qN r s := by positivity
    linarith [div_nonneg (by positivity : 0 ≤ a ^ 2 * r * riccati1D a b q qN r s) hden.le]

private lemma finOne_eq_of_apply {M N : Matrix (Fin 1) (Fin 1) ℝ} (h : M 0 0 = N 0 0) :
    M = N := by ext i j; fin_cases i; fin_cases j; exact h

private lemma finOne_inv_apply (M : Matrix (Fin 1) (Fin 1) ℝ) : M⁻¹ 0 0 = (M 0 0)⁻¹ := by
  by_cases h : M 0 0 = 0
  · simp [finOne_eq_of_apply (N := 0) h]
  · have hmul : M * (Matrix.of fun _ _ : Fin 1 ↦ (M 0 0)⁻¹) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_inv_cancel₀ h]
    rw [Matrix.inv_eq_right_inv hmul, Matrix.of_apply]

/-- Exact identification between `Matrix.riccatiIter` on `Fin 1 × Fin 1` matrices and `riccati1D`.
-/
theorem riccati1D_eq_riccatiIter (a b : ℝ) {q qN r : ℝ} (hq : 0 ≤ q) (hqN : 0 ≤ qN)
    (hr : 0 < r) (s : ℕ) :
    Matrix.riccatiIter (Matrix.of fun _ _ : Fin 1 ↦ a) (Matrix.of fun _ _ : Fin 1 ↦ b)
        (Matrix.of fun _ _ : Fin 1 ↦ q) (Matrix.of fun _ _ : Fin 1 ↦ r)
        (Matrix.of fun _ _ : Fin 1 ↦ qN) s =
      Matrix.of fun _ _ : Fin 1 ↦ riccati1D a b q qN r s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Matrix.riccatiIter_succ, ih, riccati1D_succ]; refine finOne_eq_of_apply ?_
    set ps := riccati1D a b q qN r s; have hps : 0 ≤ ps := riccati1D_nonneg hq hqN hr s
    have hden : r + b ^ 2 * ps ≠ 0 := (by positivity : 0 < r + b ^ 2 * ps).ne'
    rw [Matrix.riccatiStep_def, Matrix.lqrControlHessian_def]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_one, Matrix.of_apply, finOne_inv_apply]
    field_simp [hden]; ring

/-- Exact identification between `rhcDelta` on `Fin 1 × Fin 1` matrices and `delta1D`. -/
theorem delta1D_eq_rhcDelta (a b : ℝ) {q qN r : ℝ} (hq : 0 ≤ q) (hqN : 0 ≤ qN)
    (hr : 0 < r) (s : ℕ) :
    rhcDelta (Matrix.of fun _ _ : Fin 1 ↦ a) (Matrix.of fun _ _ : Fin 1 ↦ b)
        (Matrix.of fun _ _ : Fin 1 ↦ q) (Matrix.of fun _ _ : Fin 1 ↦ qN)
        (Matrix.of fun _ _ : Fin 1 ↦ r) 1 s =
      Matrix.of fun _ _ : Fin 1 ↦ delta1D a b q qN r s := by
  let A := Matrix.of fun _ _ : Fin 1 ↦ a; let B := Matrix.of fun _ _ : Fin 1 ↦ b
  let Q := Matrix.of fun _ _ : Fin 1 ↦ q; let QN := Matrix.of fun _ _ : Fin 1 ↦ qN
  let R := Matrix.of fun _ _ : Fin 1 ↦ r
  have hQ_psd : Q.PosSemidef := posSemidef_of_isSymm_of_quad_nonneg rfl fun x ↦ by
    simp only [Q, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply]
    nlinarith [mul_self_nonneg (x 0), hq]
  have hQN_psd : QN.PosSemidef := posSemidef_of_isSymm_of_quad_nonneg rfl fun x ↦ by
    simp only [QN, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply]
    nlinarith [mul_self_nonneg (x 0), hqN]
  have hR_pd : R.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos rfl fun x hx ↦ by
    have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
    simp only [R, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply]
    nlinarith [mul_self_pos.mpr hx0, hr]
  induction s with
  | zero => exact finOne_eq_of_apply rfl
  | succ s ih =>
    rw [rhcDelta_succ, ih, delta1D_succ]
    have hP : rhcP A B Q QN R 1 s = Matrix.of fun _ _ : Fin 1 ↦ riccati1D a b q qN r s := by
      rw [← riccati1D_eq_riccatiIter a b hq hqN hr s]
      simpa only [one_smul] using rhcP_smul_eq_riccatiIter A B zero_lt_one hQ_psd hQN_psd hR_pd s
    rw [hP, one_smul]; refine finOne_eq_of_apply ?_
    set ps := riccati1D a b q qN r s; have hps : 0 ≤ ps := riccati1D_nonneg hq hqN hr s
    have hden : r + b ^ 2 * ps ≠ 0 := (by positivity : 0 < r + b ^ 2 * ps).ne'
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply_eq, Fin.sum_univ_one, finOne_inv_apply, Matrix.of_apply]
    field_simp [hr.ne', hden]

/-- Monotone nonincreasing step property of `riccati1D` when `riccati1D ... 1 ≤ qN`. -/
theorem riccati1D_antitone_succ {a b q qN r : ℝ} (hq : 0 ≤ q) (hqN : 0 ≤ qN) (hr : 0 < r)
    (hmono : riccati1D a b q qN r 1 ≤ qN) (s : ℕ) :
    riccati1D a b q qN r (s + 1) ≤ riccati1D a b q qN r s := by
  induction s with
  | zero => exact hmono
  | succ s ih =>
    set x := riccati1D a b q qN r (s + 1); set y := riccati1D a b q qN r s
    have hx : 0 ≤ x := riccati1D_nonneg hq hqN hr (s + 1)
    have hy : 0 ≤ y := riccati1D_nonneg hq hqN hr s
    have hdx : 0 < r + b ^ 2 * x := by positivity
    have hdy : 0 < r + b ^ 2 * y := by positivity
    have hdiff : a ^ 2 * r * y / (r + b ^ 2 * y) - a ^ 2 * r * x / (r + b ^ 2 * x) =
        a ^ 2 * r ^ 2 * (y - x) / ((r + b ^ 2 * y) * (r + b ^ 2 * x)) := by
      field_simp [hdx.ne', hdy.ne']; ring
    have hnn : 0 ≤ a ^ 2 * r ^ 2 * (y - x) / ((r + b ^ 2 * y) * (r + b ^ 2 * x)) :=
      div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ih)) (mul_pos hdy hdx).le
    change a ^ 2 * r * x / (r + b ^ 2 * x) + q ≤ a ^ 2 * r * y / (r + b ^ 2 * y) + q; linarith

/-- Monotone nonincreasing order for `riccati1D`: `k ≤ s` implies
`riccati1D ... s ≤ riccati1D ... k`. -/
theorem riccati1D_antitone {a b q qN r : ℝ} (hq : 0 ≤ q) (hqN : 0 ≤ qN) (hr : 0 < r)
    (hmono : riccati1D a b q qN r 1 ≤ qN) {k s : ℕ} (hks : k ≤ s) :
    riccati1D a b q qN r s ≤ riccati1D a b q qN r k := by
  induction s, hks using Nat.le_induction with
  | base => exact le_rfl | succ s _ ih => exact (riccati1D_antitone_succ hq hqN hr hmono s).trans ih

/-- Strict contraction `|ac| < 1` for the scalar closed-loop factor
`ac = a * r / (r + b ^ 2 * p₁)` when `0 < q`, `0 < qN`, `0 < r`, `0 < N`, and
`riccati1D a b q qN r 1 < qN`. -/
theorem abs_ac_lt_one_of_riccati1D_lt {a b q qN r : ℝ} (hq : 0 < q) (hqN : 0 < qN) (hr : 0 < r)
    {N : ℕ} (hN : 0 < N) (hmono : riccati1D a b q qN r 1 < qN) :
    let p₁ := riccati1D a b q qN r (N - 1)
    |a * r / (r + b ^ 2 * p₁)| < 1 := by
  intro p₁; have hp₁ : 0 < p₁ := riccati1D_pos hq hqN hr (N - 1)
  have hden : 0 < r + b ^ 2 * p₁ := by positivity
  have hp₀_le : riccati1D a b q qN r N ≤ p₁ := by
    rw [show N = (N - 1) + 1 by omega]; exact riccati1D_antitone_succ hq.le hqN.le hr hmono.le _
  have hp₀_eq : riccati1D a b q qN r N = a ^ 2 * r * p₁ / (r + b ^ 2 * p₁) + q := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega, riccati1D_succ]
  have hfac : r / (r + b ^ 2 * p₁) ≤ 1 :=
    (div_le_one hden).mpr (by linarith [mul_nonneg (sq_nonneg b) hp₁.le])
  have hsq_lt : (a * r / (r + b ^ 2 * p₁)) ^ 2 * p₁ < p₁ := by
    calc (a * r / (r + b ^ 2 * p₁)) ^ 2 * p₁
        = (r / (r + b ^ 2 * p₁)) * (a ^ 2 * r * p₁ / (r + b ^ 2 * p₁)) := by ring
      _ ≤ 1 * (a ^ 2 * r * p₁ / (r + b ^ 2 * p₁)) :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
      _ < p₁ := by linarith
  have hsq1 : (a * r / (r + b ^ 2 * p₁)) ^ 2 < 1 := by nlinarith
  rw [abs_lt]; constructor <;> nlinarith

/-- Scalar auxiliary bound on `|delta1D a b q qN r s|` for `s ≤ N - 1` using the full geometric
range `0 .. s - 1`. -/
theorem abs_delta1D_le {a b q qN r : ℝ} (hq : 0 ≤ q) (hqN : 0 ≤ qN) (hr : 0 < r)
    {N : ℕ} (hmono : riccati1D a b q qN r 1 ≤ qN) {s : ℕ} (hs : s ≤ N - 1) :
    let p₁ := riccati1D a b q qN r (N - 1)
    let ac := a * r / (r + b ^ 2 * p₁)
    |delta1D a b q qN r s| ≤ |ac| ^ s * qN + ∑ l ∈ Finset.range s, |ac| ^ l * q := by
  intro p₁ ac; have hp₁ : 0 ≤ p₁ := riccati1D_nonneg hq hqN hr (N - 1)
  have hden₁ : 0 < r + b ^ 2 * p₁ := by positivity
  induction s with
  | zero => simp [delta1D_zero, abs_neg, abs_of_nonneg hqN]
  | succ s ih =>
    have hs_le : s ≤ N - 1 := Nat.le_of_succ_le hs; have ihs := ih hs_le; rw [delta1D_succ]
    have hps_ge : p₁ ≤ riccati1D a b q qN r s := riccati1D_antitone hq hqN hr hmono hs_le
    have hps_nn : 0 ≤ riccati1D a b q qN r s := riccati1D_nonneg hq hqN hr s
    have hden_s : 0 < r + b ^ 2 * riccati1D a b q qN r s := by positivity
    have hstep_le : |a * r / (r + b ^ 2 * riccati1D a b q qN r s)| ≤ |ac| := by
      rw [abs_div, abs_div, abs_of_pos hden_s, abs_of_pos hden₁]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hden₁ (by nlinarith [sq_nonneg b])
    have htri : |a * r * delta1D a b q qN r s / (r + b ^ 2 * riccati1D a b q qN r s) - q| ≤
        |a * r / (r + b ^ 2 * riccati1D a b q qN r s)| * |delta1D a b q qN r s| + q := by
      calc |a * r * delta1D a b q qN r s / (r + b ^ 2 * riccati1D a b q qN r s) - q|
          ≤ |a * r * delta1D a b q qN r s / (r + b ^ 2 * riccati1D a b q qN r s)| + |q| :=
            abs_sub _ _
        _ = |a * r / (r + b ^ 2 * riccati1D a b q qN r s)| * |delta1D a b q qN r s| + q := by
            rw [mul_div_right_comm, abs_mul, abs_of_nonneg hq]
    have hmul := mul_le_mul hstep_le ihs (abs_nonneg _) (abs_nonneg _)
    have hsum : |ac| * (|ac| ^ s * qN + ∑ l ∈ Finset.range s, |ac| ^ l * q) + q =
        |ac| ^ (s + 1) * qN + ∑ l ∈ Finset.range (s + 1), |ac| ^ l * q := by
      rw [Finset.sum_range_succ', pow_zero, one_mul, mul_add, Finset.mul_sum]
      simp_rw [pow_succ', mul_assoc]; ring
    linarith

/-- One-dimensional consensus margin threshold
`theta1D ac μ = (√((1 - ac ^ 2) * μ.im ^ 2 + (1 - μ.re) ^ 2) - |1 - μ.re| * |ac|) / ‖1 - μ‖ ^ 2`.
-/
@[expose] noncomputable def theta1D (ac : ℝ) (μ : ℂ) : ℝ :=
  (Real.sqrt ((1 - ac ^ 2) * μ.im ^ 2 + (1 - μ.re) ^ 2) - |1 - μ.re| * |ac|) / ‖1 - μ‖ ^ 2

/-- Definitional formula for `theta1D`. -/
theorem theta1D_def (ac : ℝ) (μ : ℂ) : theta1D ac μ =
    (Real.sqrt ((1 - ac ^ 2) * μ.im ^ 2 + (1 - μ.re) ^ 2) - |1 - μ.re| * |ac|) /
      ‖1 - μ‖ ^ 2 := rfl

/-- Evaluation formula for `theta1D`. -/
@[simp, grind =]
lemma theta1D_apply (ac : ℝ) (μ : ℂ) : theta1D ac μ =
    (Real.sqrt ((1 - ac ^ 2) * μ.im ^ 2 + (1 - μ.re) ^ 2) - |1 - μ.re| * |ac|) /
      ‖1 - μ‖ ^ 2 := rfl

/-- Strict positivity of `theta1D ac μ` when `|ac| < 1` and `μ ≠ 1`. -/
theorem theta1D_pos {ac : ℝ} (hac : |ac| < 1) {μ : ℂ} (hμ : μ ≠ 1) : 0 < theta1D ac μ := by
  have hden : 0 < ‖1 - μ‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hμ.symm)) 2
  have hac_sq : ac ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ac]
  have hnorm_pos : 0 < (1 - μ.re) ^ 2 + μ.im ^ 2 := by
    have hns : Complex.normSq (1 - μ) = (1 - μ.re) ^ 2 + μ.im ^ 2 := by
      rw [Complex.normSq_apply]; simp [sq]
    rw [← hns, Complex.normSq_pos]; exact sub_ne_zero.mpr hμ.symm
  have hexp : ((1 - ac ^ 2) * μ.im ^ 2 + (1 - μ.re) ^ 2) - (|1 - μ.re| * |ac|) ^ 2 =
      (1 - ac ^ 2) * ((1 - μ.re) ^ 2 + μ.im ^ 2) := by rw [mul_pow, sq_abs, sq_abs]; ring
  exact div_pos (sub_pos.mpr (Real.lt_sqrt_of_sq_lt
    (by nlinarith [mul_pos (sub_pos.mpr hac_sq) hnorm_pos]))) hden

private lemma norm_scalar_sub_lt_one_of_theta1D {ac b qN r δ : ℝ} (hden : 0 < r + b ^ 2 * qN)
    (hac : |ac| < 1) {μ : ℂ} (hμ : μ ≠ 1)
    (hy : b ^ 2 * |δ| / (r + b ^ 2 * qN) < theta1D ac μ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ‖(ac : ℂ) + s • (1 - μ) * ((b ^ 2 * δ : ℝ) : ℂ) / ((r + b ^ 2 * qN : ℝ) : ℂ)‖ < 1 := by
  let A : ℝ := ‖1 - μ‖ ^ 2; let B : ℝ := |1 - μ.re| * |ac|; let C : ℝ := 1 - ac ^ 2
  let y : ℝ := b ^ 2 * |δ| / (r + b ^ 2 * qN)
  have hA : 0 < A := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hμ.symm)) 2
  have hac_sq : ac ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ac]
  have hy_nn : 0 ≤ y := div_nonneg (mul_nonneg (sq_nonneg b) (abs_nonneg δ)) hden.le
  have hA_eq : A = (1 - μ.re) ^ 2 + μ.im ^ 2 := by
    dsimp only [A]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hdisc : B ^ 2 + A * C = (1 - ac ^ 2) * μ.im ^ 2 + (1 - μ.re) ^ 2 := by
    dsimp only [B, C]; rw [hA_eq, mul_pow, sq_abs, sq_abs]; ring
  have htheta : A * y + B < Real.sqrt (B ^ 2 + A * C) := by
    rw [hdisc]; rw [theta1D_apply] at hy; linarith [(lt_div_iff₀' hA).mp hy]
  have hsq : (A * y + B) ^ 2 < B ^ 2 + A * C := by
    have h1 : 0 ≤ A * y + B := add_nonneg (mul_nonneg hA.le hy_nn) (by positivity)
    have h2 : (A * y + B) ^ 2 < Real.sqrt (B ^ 2 + A * C) ^ 2 := by nlinarith
    rwa [Real.sq_sqrt (by positivity)] at h2
  have hquad : A * y ^ 2 + 2 * B * y + ac ^ 2 < 1 := by
    have hid : A * (A * y ^ 2 + 2 * B * y - C) = (A * y + B) ^ 2 - (B ^ 2 + A * C) := by ring
    have hneg : A * y ^ 2 + 2 * B * y - C < 0 := by nlinarith
    dsimp only [C] at hneg; linarith
  let w : ℂ := (ac : ℂ) + s • (1 - μ) * ((b ^ 2 * δ : ℝ) : ℂ) / ((r + b ^ 2 * qN : ℝ) : ℂ)
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hw_re : w.re = ac + s * (1 - μ.re) * (b ^ 2 * δ / (r + b ^ 2 * qN)) := by
    dsimp only [w]; rw [Complex.real_smul]; simp only [Complex.add_re, Complex.ofReal_re,
      Complex.div_ofReal_re, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, Complex.ofReal_im, mul_zero, sub_zero, zero_sub]; ring
  have hw_im : w.im = -(s * μ.im * (b ^ 2 * δ / (r + b ^ 2 * qN))) := by
    dsimp only [w]; rw [Complex.real_smul]; simp only [Complex.add_im, Complex.ofReal_im,
      zero_add, Complex.div_ofReal_im, Complex.mul_im, Complex.mul_re, Complex.sub_re,
      Complex.one_re, Complex.sub_im, Complex.one_im, Complex.ofReal_re, mul_zero, zero_sub]; ring
  have hre_le : (w.re) ^ 2 ≤ (|ac| + |1 - μ.re| * y) ^ 2 := by
    rw [← sq_abs w.re]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [hw_re]
    calc |ac + s * (1 - μ.re) * (b ^ 2 * δ / (r + b ^ 2 * qN))|
        ≤ |ac| + |s * (1 - μ.re) * (b ^ 2 * δ / (r + b ^ 2 * qN))| := abs_add_le _ _
      _ = |ac| + |s| * |1 - μ.re| * (b ^ 2 * |δ| / (r + b ^ 2 * qN)) := by
          rw [abs_mul, abs_mul, abs_div, abs_mul, abs_sq, abs_of_pos hden]
      _ = |ac| + |1 - μ.re| * y := by rw [hs_abs, one_mul]
  have him_eq : (w.im) ^ 2 = μ.im ^ 2 * y ^ 2 := by
    rw [hw_im, neg_sq, show y ^ 2 = (b ^ 2 * δ / (r + b ^ 2 * qN)) ^ 2 by
      dsimp only [y]; rw [div_pow, div_pow, mul_pow, mul_pow, sq_abs],
      mul_pow, mul_pow, hs_sq, one_mul]
  have hnorm_sq : ‖w‖ ^ 2 ≤ A * y ^ 2 + 2 * B * y + ac ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    calc w.re * w.re + w.im * w.im = w.re ^ 2 + w.im ^ 2 := by ring
      _ ≤ (|ac| + |1 - μ.re| * y) ^ 2 + μ.im ^ 2 * y ^ 2 := add_le_add hre_le him_eq.le
      _ = A * y ^ 2 + 2 * B * y + ac ^ 2 := by
          rw [hA_eq, add_sq, mul_pow, sq_abs, sq_abs]; dsimp only [B]; ring
  have hnorm_lt : ‖w‖ ^ 2 < 1 := hnorm_sq.trans_lt hquad; nlinarith [norm_nonneg w]

private lemma cor_consensus_1D_signed {a b q qN r : ℝ} (hq : 0 < q) (hqN : 0 < qN) (hr : 0 < r)
    {N : ℕ} (hN : 0 < N) (hmono : riccati1D a b q qN r 1 < qN) (μ : ℂ)
    (hcond :
      let p₁ := riccati1D a b q qN r (N - 1)
      let ac := a * r / (r + b ^ 2 * p₁)
      let D := |ac| ^ (N - 1) * qN + ∑ l ∈ Finset.range (N - 1), |ac| ^ l * q
      μ = 1 ∨ (μ ≠ 1 ∧ b ^ 2 * D / (r + b ^ 2 * p₁) < theta1D ac μ))
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let p₁ := riccati1D a b q qN r (N - 1)
    let δ₁ := delta1D a b q qN r (N - 1)
    ‖((a * r : ℂ) + s • (1 - μ) * (b : ℂ) ^ 2 * (δ₁ : ℂ)) /
        ((r : ℂ) + (b : ℂ) ^ 2 * (p₁ : ℂ))‖ < 1 := by
  intro p₁ δ₁; let ac := a * r / (r + b ^ 2 * p₁)
  have hp₁ : 0 < p₁ := riccati1D_pos hq hqN hr (N - 1)
  have hden : 0 < r + b ^ 2 * p₁ := by positivity
  have hac : |ac| < 1 := abs_ac_lt_one_of_riccati1D_lt hq hqN hr hN hmono
  rcases hcond with rfl | ⟨hμ_ne, hbound⟩
  · rw [show ((a * r : ℂ) + s • (1 - 1) * (b : ℂ) ^ 2 * (δ₁ : ℂ)) /
        ((r : ℂ) + (b : ℂ) ^ 2 * (p₁ : ℂ)) = (ac : ℂ) by
      simp only [sub_self, smul_zero, zero_mul, add_zero]; dsimp only [ac]; push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]; exact hac
  · have hδ : |δ₁| ≤ |ac| ^ (N - 1) * qN + ∑ l ∈ Finset.range (N - 1), |ac| ^ l * q :=
      abs_delta1D_le hq.le hqN.le hr hmono.le le_rfl
    have hy_le : b ^ 2 * |δ₁| / (r + b ^ 2 * p₁) ≤
        b ^ 2 * (|ac| ^ (N - 1) * qN + ∑ l ∈ Finset.range (N - 1), |ac| ^ l * q) /
          (r + b ^ 2 * p₁) := by gcongr
    have hlt := norm_scalar_sub_lt_one_of_theta1D hden hac hμ_ne (hy_le.trans_lt hbound) s hs
    have heq : ((a * r : ℂ) + s • (1 - μ) * (b : ℂ) ^ 2 * (δ₁ : ℂ)) /
          ((r : ℂ) + (b : ℂ) ^ 2 * (p₁ : ℂ)) =
        (ac : ℂ) + s • (1 - μ) * ((b ^ 2 * δ₁ : ℝ) : ℂ) / ((r + b ^ 2 * p₁ : ℝ) : ℂ) := by
      dsimp only [ac]; simp only [Complex.real_smul]; push_cast
      field_simp [(by exact_mod_cast hden.ne' : ((r : ℂ) + (b : ℂ) ^ 2 * (p₁ : ℂ)) ≠ 0)]
    rwa [heq]

/-- Corollary 1 (`Consensus_RHC_one_column.tex:515-525`), repaired:
for `0 < q`, `0 < qN`, `0 < r`, `0 < N`, and `riccati1D a b q qN r 1 < qN`, every `μ` with
`μ = 1` or `b ^ 2 * D / (r + b ^ 2 * p₁) < theta1D ac μ` gives closed-loop modulus `< 1`. -/
theorem cor_consensus_1D {a b q qN r : ℝ} (hq : 0 < q) (hqN : 0 < qN) (hr : 0 < r)
    {N : ℕ} (hN : 0 < N) (hmono : riccati1D a b q qN r 1 < qN) (μ : ℂ)
    (hcond :
      let p₁ := riccati1D a b q qN r (N - 1)
      let ac := a * r / (r + b ^ 2 * p₁)
      let D := |ac| ^ (N - 1) * qN + ∑ l ∈ Finset.range (N - 1), |ac| ^ l * q
      μ = 1 ∨ (μ ≠ 1 ∧ b ^ 2 * D / (r + b ^ 2 * p₁) < theta1D ac μ)) :
    let p₁ := riccati1D a b q qN r (N - 1)
    let δ₁ := delta1D a b q qN r (N - 1)
    ‖((a * r : ℂ) - (1 - μ) * (b : ℂ) ^ 2 * (δ₁ : ℂ)) /
        ((r : ℂ) + (b : ℂ) ^ 2 * (p₁ : ℂ))‖ < 1 := by
  have h := cor_consensus_1D_signed hq hqN hr hN hmono μ hcond (-1) (Or.inr rfl)
  rw [Complex.real_smul] at h
  simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, neg_mul, one_mul,
    ← sub_eq_add_neg] using h

/-- Corollary 1 (`Consensus_RHC_one_column.tex:515-525`) positive-sign
counterpart for `((a * r : ℂ) + (1 - μ) * b ^ 2 * δ₁) / (r + b ^ 2 * p₁)`. -/
theorem cor_consensus_1D_add {a b q qN r : ℝ} (hq : 0 < q) (hqN : 0 < qN) (hr : 0 < r)
    {N : ℕ} (hN : 0 < N) (hmono : riccati1D a b q qN r 1 < qN) (μ : ℂ)
    (hcond :
      let p₁ := riccati1D a b q qN r (N - 1)
      let ac := a * r / (r + b ^ 2 * p₁)
      let D := |ac| ^ (N - 1) * qN + ∑ l ∈ Finset.range (N - 1), |ac| ^ l * q
      μ = 1 ∨ (μ ≠ 1 ∧ b ^ 2 * D / (r + b ^ 2 * p₁) < theta1D ac μ)) :
    let p₁ := riccati1D a b q qN r (N - 1)
    let δ₁ := delta1D a b q qN r (N - 1)
    ‖((a * r : ℂ) + (1 - μ) * (b : ℂ) ^ 2 * (δ₁ : ℂ)) /
        ((r : ℂ) + (b : ℂ) ^ 2 * (p₁ : ℂ))‖ < 1 := by
  simpa using cor_consensus_1D_signed hq hqN hr hN hmono μ hcond 1 (Or.inl rfl)

/-- Corollary 1 (`Consensus_RHC_one_column.tex:515-525`), `b ≠ 0` form:
when `b ≠ 0`, `|ac| ^ (N - 1) * qN + ∑ l < N - 1, |ac| ^ l * q < ((r + b ^ 2 * p₁) / b ^ 2) *
theta1D ac μ` guarantees the open-unit-disc root bound. -/
theorem cor_consensus_1D_of_ne_zero {a b q qN r : ℝ} (hb : b ≠ 0) (hq : 0 < q) (hqN : 0 < qN)
    (hr : 0 < r) {N : ℕ} (hN : 0 < N) (hmono : riccati1D a b q qN r 1 < qN) {μ : ℂ}
    (hμ : μ ≠ 1)
    (hbound :
      let p₁ := riccati1D a b q qN r (N - 1)
      let ac := a * r / (r + b ^ 2 * p₁)
      |ac| ^ (N - 1) * qN + ∑ l ∈ Finset.range (N - 1), |ac| ^ l * q <
        ((r + b ^ 2 * p₁) / b ^ 2) * theta1D ac μ) :
    let p₁ := riccati1D a b q qN r (N - 1)
    let δ₁ := delta1D a b q qN r (N - 1)
    ‖((a * r : ℂ) - (1 - μ) * (b : ℂ) ^ 2 * (δ₁ : ℂ)) /
        ((r : ℂ) + (b : ℂ) ^ 2 * (p₁ : ℂ))‖ < 1 := by
  intro p₁ δ₁; have hp₁ : 0 < p₁ := riccati1D_pos hq hqN hr (N - 1)
  have hden : 0 < r + b ^ 2 * p₁ := by positivity
  have hb2 : 0 < b ^ 2 := sq_pos_iff.mpr hb
  have hrew : b ^ 2 * (|a * r / (r + b ^ 2 * p₁)| ^ (N - 1) * qN +
        ∑ l ∈ Finset.range (N - 1), |a * r / (r + b ^ 2 * p₁)| ^ l * q) / (r + b ^ 2 * p₁) <
      theta1D (a * r / (r + b ^ 2 * p₁)) μ := by
    rw [div_lt_iff₀ hden]
    calc b ^ 2 * (|a * r / (r + b ^ 2 * p₁)| ^ (N - 1) * qN +
            ∑ l ∈ Finset.range (N - 1), |a * r / (r + b ^ 2 * p₁)| ^ l * q)
        < b ^ 2 * (((r + b ^ 2 * p₁) / b ^ 2) * theta1D (a * r / (r + b ^ 2 * p₁)) μ) :=
          mul_lt_mul_of_pos_left hbound hb2
      _ = theta1D (a * r / (r + b ^ 2 * p₁)) μ * (r + b ^ 2 * p₁) := by field_simp [hb2.ne']
  exact cor_consensus_1D hq hqN hr hN hmono μ (Or.inr ⟨hμ, hrew⟩)

/-- Exact `Fin 1 × Fin 1` characteristic-root characterization linking the matrix closed-loop mode
`M_μ` of `col_sufficient_LTI_direct` directly to its scalar formula in terms of `riccati1D` and
`delta1D`. -/
theorem finOne_closedLoop_charpoly_isRoot_iff (a b : ℝ) {q qN r : ℝ} (hq : 0 ≤ q) (hqN : 0 ≤ qN)
    (hr : 0 < r) (N : ℕ) (μ ζ : ℂ) :
    let A := Matrix.of fun _ _ : Fin 1 ↦ a
    let B := Matrix.of fun _ _ : Fin 1 ↦ b
    let Q := Matrix.of fun _ _ : Fin 1 ↦ q
    let QN := Matrix.of fun _ _ : Fin 1 ↦ qN
    let R := Matrix.of fun _ _ : Fin 1 ↦ r
    let M_μ := rhcClosedLoopMode A B Q QN R N μ
    let p₁ := riccati1D a b q qN r (N - 1)
    let δ₁ := delta1D a b q qN r (N - 1)
    M_μ.charpoly.IsRoot ζ ↔
      ζ = ((a * r : ℂ) - (1 - μ) * (b : ℂ) ^ 2 * (δ₁ : ℂ)) /
        ((r : ℂ) + (b : ℂ) ^ 2 * (p₁ : ℂ)) := by
  intro A B Q QN R M_μ p₁ δ₁
  have hp₁ : 0 ≤ p₁ := riccati1D_nonneg hq hqN hr (N - 1)
  have hden : r + b ^ 2 * p₁ ≠ 0 := (by positivity : 0 < r + b ^ 2 * p₁).ne'
  have hM00 : M_μ 0 0 = ((a * r : ℂ) - (1 - μ) * (b : ℂ) ^ 2 * (δ₁ : ℂ)) /
      ((r : ℂ) + (b : ℂ) ^ 2 * (p₁ : ℂ)) := by
    dsimp only [M_μ, rhcClosedLoopMode, A, B, Q, QN, R]
    rw [riccati1D_eq_riccatiIter a b hq hqN hr (N - 1),
      delta1D_eq_rhcDelta a b hq hqN hr (N - 1), Matrix.lqrGain_def, Matrix.lqrControlHessian_def]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      smul_eq_mul, Matrix.mul_neg, Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_one, finOne_inv_apply, Matrix.of_apply]
    dsimp only [p₁, δ₁]; push_cast
    field_simp [(by exact_mod_cast hden :
      ((r : ℂ) + (b : ℂ) ^ 2 * ↑(riccati1D a b q qN r (N - 1))) ≠ 0)]
    ring
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, Matrix.det_unique]
  change (Matrix.scalar (Fin 1) ζ - M_μ) 0 0 = 0 ↔ _
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq, sub_eq_zero, hM00]

/-- Corollary 1 (`Consensus_RHC_one_column.tex:515-525`) root-modulus
theorem combining `finOne_closedLoop_charpoly_isRoot_iff` and `cor_consensus_1D`. -/
theorem finOne_closedLoop_isRoot_norm_lt_one (a b : ℝ) {q qN r : ℝ} (hq : 0 < q) (hqN : 0 < qN)
    (hr : 0 < r) {N : ℕ} (hN : 0 < N) (hmono : riccati1D a b q qN r 1 < qN) (μ : ℂ)
    (hcond :
      let p₁ := riccati1D a b q qN r (N - 1)
      let ac := a * r / (r + b ^ 2 * p₁)
      let D := |ac| ^ (N - 1) * qN + ∑ l ∈ Finset.range (N - 1), |ac| ^ l * q
      μ = 1 ∨ (μ ≠ 1 ∧ b ^ 2 * D / (r + b ^ 2 * p₁) < theta1D ac μ)) :
    let A := Matrix.of fun _ _ : Fin 1 ↦ a
    let B := Matrix.of fun _ _ : Fin 1 ↦ b
    let Q := Matrix.of fun _ _ : Fin 1 ↦ q
    let QN := Matrix.of fun _ _ : Fin 1 ↦ qN
    let R := Matrix.of fun _ _ : Fin 1 ↦ r
    let M_μ := rhcClosedLoopMode A B Q QN R N μ
    ∀ ζ : ℂ, M_μ.charpoly.IsRoot ζ → ‖ζ‖ < 1 := by
  intro A B Q QN R M_μ ζ hζ
  have hiff := finOne_closedLoop_charpoly_isRoot_iff a b hq.le hqN.le hr N μ ζ
  dsimp only at hiff hζ; rw [hiff] at hζ; rw [hζ]; exact cor_consensus_1D hq hqN hr hN hmono μ hcond

end OneDimensionalSufficient

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Boundary sharpness witness: at `μ = 2` (`‖μ - 1‖ = 1`), `lambdaBar 2 = 0`, and for
`A = 0`, `B = 1`, `Q = 1`, `P = 2 • 1`, `R = 1` on `Fin 1`, the residual of
`lemma_special_G_i_posSemidef` vanishes identically, refuting strict positive definiteness on the
circle `‖μ - 1‖ = 1`. -/
theorem exists_boundary_lemma_special_G_i_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let μ : ℂ := 2
    let K := Matrix.lqrGain A B R P
    let lbar : ℝ := 2 * μ.re - ‖μ‖ ^ 2
    let Aμ := A.map Complex.ofRealHom - μ • (B * K).map Complex.ofRealHom
    let res := P.map Complex.ofRealHom - Aμᴴ * P.map Complex.ofRealHom * Aμ -
      ((1 - lbar) • P.map Complex.ofRealHom +
        (lbar - 1) • (Aᵀ * P * A).map Complex.ofRealHom + lbar • Q.map Complex.ofRealHom)
    ‖μ - 1‖ = 1 ∧ (P - Matrix.riccatiStep A B Q R P).PosDef ∧ res.PosSemidef ∧ ¬ res.PosDef := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0; let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Q : Matrix (Fin 1) (Fin 1) ℝ := 1; let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let P : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1; let μ : ℂ := 2
  have hnorm : ‖μ - 1‖ = 1 := by norm_num [μ]
  have hmono : (P - Matrix.riccatiStep A B Q R P).PosDef := by
    rw [Matrix.riccatiStep_def]; simp only [A, Matrix.transpose_zero, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, sub_zero]
    dsimp only [P, Q]; rw [two_smul, add_sub_cancel_right]; exact Matrix.PosDef.one
  have hres_psd := lemma_special_G_i_posSemidef A B Q
    (Matrix.PosDef.one.smul (by norm_num)).posSemidef Matrix.PosDef.one hmono.posSemidef hnorm.le
  have hres_zero :
      P.map Complex.ofRealHom -
          (A.map Complex.ofRealHom - μ • (B * Matrix.lqrGain A B R P).map Complex.ofRealHom)ᴴ *
            P.map Complex.ofRealHom *
            (A.map Complex.ofRealHom - μ • (B * Matrix.lqrGain A B R P).map Complex.ofRealHom) -
        ((1 - (2 * μ.re - ‖μ‖ ^ 2)) • P.map Complex.ofRealHom +
          ((2 * μ.re - ‖μ‖ ^ 2) - 1) • (Aᵀ * P * A).map Complex.ofRealHom +
          (2 * μ.re - ‖μ‖ ^ 2) • Q.map Complex.ofRealHom) = 0 := by
    rw [show Matrix.lqrGain A B R P = 0 by rw [Matrix.lqrGain_def]; simp [A],
      show 2 * μ.re - ‖μ‖ ^ 2 = 0 by norm_num [μ]]; simp [A]
  have hnot : ¬ (0 : Matrix (Fin 1) (Fin 1) ℂ).PosDef := fun h ↦ by simpa using h.diag_pos (i := 0)
  rw [← hres_zero] at hnot; exact ⟨hnorm, hmono, hres_psd, hnot⟩

private lemma smul_one_inv {n : Type*} [Fintype n] [DecidableEq n] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix n n ℝ))⁻¹ = c⁻¹ • (1 : Matrix n n ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- Non-vacuity witness for `col_sufficient_LTI_direct` and `col_sufficient_LTI_norm` on
`Fin 2 × Fin 2` with `A = (1 / 2 : ℝ) • 1`, `B = 1`, `Q = 1`, `QN = (2 : ℝ) • 1`, `R = 1`,
`N = 2`, and `μ = (3 / 2 : ℂ)`. -/
theorem exists_col_sufficient_LTI_finTwo_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let QN : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let μ : ℂ := (3 / 2 : ℂ)
    let P₁ := Matrix.riccatiIter A B Q R QN (2 - 1)
    let M_μ := rhcClosedLoopMode A B Q QN R 2 μ
    (QN - Matrix.riccatiIter A B Q R QN 1).PosDef ∧
      (P₁.map Complex.ofRealHom - M_μᴴ * P₁.map Complex.ofRealHom * M_μ).PosDef ∧
      ∀ ζ : ℂ, M_μ.charpoly.IsRoot ζ → ‖ζ‖ < 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1; let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1; let QN : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  let R : Matrix (Fin 2) (Fin 2) ℝ := 1; let μ : ℂ := (3 / 2 : ℂ)
  have hS0_inv : (Matrix.lqrControlHessian B R QN)⁻¹ =
      (1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [show Matrix.lqrControlHessian B R QN = (3 : ℝ) • 1 by
        rw [Matrix.lqrControlHessian_def]
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [R, B, QN],
      smul_one_inv (by norm_num)]; congr 1; norm_num
  have hP₁_eq : Matrix.riccatiIter A B Q R QN 1 =
      (7 / 6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.riccatiIter_succ, Matrix.riccatiIter_zero, Matrix.riccatiStep_def, hS0_inv]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, B, Q, QN]
  have hmono_pd : (QN - Matrix.riccatiIter A B Q R QN 1).PosDef := by
    rw [hP₁_eq]; dsimp only [QN]; rw [← sub_smul]; exact Matrix.PosDef.one.smul (by norm_num)
  have hP1 : (1 + rhcP A B Q QN R 1 0 * B * R⁻¹ * Bᵀ)⁻¹ =
      (1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [show 1 + rhcP A B Q QN R 1 0 * B * R⁻¹ * Bᵀ = (3 : ℝ) • 1 by
        rw [rhcP_zero]; dsimp only [R]; rw [inv_one]
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [QN, B],
      smul_one_inv (by norm_num)]; congr 1; norm_num
  have hS1_inv : (Matrix.lqrControlHessian B R (Matrix.riccatiIter A B Q R QN (2 - 1)))⁻¹ =
      (6 / 13 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    change (Matrix.lqrControlHessian B R (Matrix.riccatiIter A B Q R QN 1))⁻¹ = _
    rw [show Matrix.lqrControlHessian B R (Matrix.riccatiIter A B Q R QN 1) = (13 / 6 : ℝ) • 1 by
        rw [Matrix.lqrControlHessian_def, hP₁_eq]
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [R, B],
      smul_one_inv (by norm_num)]; congr 1; norm_num
  have hρ : ∀ k < 2 - 1, euclidOpNormBound
      (Aᵀ * (1 + rhcP A B Q QN R 1 k * B * R⁻¹ * Bᵀ)⁻¹) (1 / 2 : ℝ) := by
    intro k hk
    obtain rfl : k = 0 := by omega
    intro x; rw [hP1]
    rw [show Aᵀ * ((1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = (1 / 6 : ℝ) • 1 by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]]
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
  have hnQ : euclidOpNormBound Q 1 := fun x ↦ by dsimp only [Q]; rw [Matrix.one_mulVec, one_mul]
  have hnQN : euclidOpNormBound QN 2 := fun x ↦ by
    dsimp only [QN]; rw [Matrix.smul_mulVec, Matrix.one_mulVec, WithLp.toLp_smul, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hnSinv : ∀ y : Fin 2 → ℝ,
      y ⬝ᵥ ((B * (Matrix.lqrControlHessian B R (Matrix.riccatiIter A B Q R QN (2 - 1)))⁻¹ * Bᵀ) *ᵥ
        y) ≤ (6 / 13 : ℝ) * (y ⬝ᵥ y) := fun y ↦ by
    rw [hS1_inv]; dsimp only [B]
    simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, le_refl]
  have hnXi : ∀ x : Fin 2 → ℝ,
      let P₁ := Matrix.riccatiIter A B Q R QN (2 - 1)
      let K := Matrix.lqrGain A B R P₁
      let S := Matrix.lqrControlHessian B R P₁
      let Abar := A - B * K
      x ⬝ᵥ ((Abarᵀ * P₁ * B * S⁻¹ * Bᵀ * P₁ * Abar) *ᵥ x) ≤ (1 / 25 : ℝ) * (x ⬝ᵥ x) := fun x ↦ by
    change x ⬝ᵥ _ ≤ (1 / 25 : ℝ) * (x ⬝ᵥ x)
    have hK : Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R QN (2 - 1)) =
        (7 / 26 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [Matrix.lqrGain_def, hS1_inv]
      change (6 / 13 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) *
          (Bᵀ * Matrix.riccatiIter A B Q R QN 1 * A) = _
      rw [show Matrix.riccatiIter A B Q R QN 1 = (7 / 6 : ℝ) • 1 from hP₁_eq]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, B]
    have hM_eq : (A - B * Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R QN (2 - 1)))ᵀ *
          Matrix.riccatiIter A B Q R QN (2 - 1) * B *
          (Matrix.lqrControlHessian B R (Matrix.riccatiIter A B Q R QN (2 - 1)))⁻¹ * Bᵀ *
          Matrix.riccatiIter A B Q R QN (2 - 1) *
          (A - B * Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R QN (2 - 1))) =
        (147 / 4394 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hK, hS1_inv]
      change (A - B * ((7 / 26 : ℝ) • 1))ᵀ * Matrix.riccatiIter A B Q R QN 1 * B *
          ((6 / 13 : ℝ) • 1) * Bᵀ * Matrix.riccatiIter A B Q R QN 1 *
          (A - B * ((7 / 26 : ℝ) • 1)) = _
      rw [show Matrix.riccatiIter A B Q R QN 1 = (7 / 6 : ℝ) • 1 from hP₁_eq]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, B, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] <;> norm_num
    rw [hM_eq, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hxx : 0 ≤ x ⬝ᵥ x := by simp only [dotProduct, Fin.sum_univ_two, ← sq]; positivity
    exact mul_le_mul_of_nonneg_right (by norm_num) hxx
  have hcond : (Q - (2 * ‖μ - 1‖ ^ 2 * (6 / 13 : ℝ) *
      ((1 / 2 : ℝ) ^ (2 - 1) * 2 + ∑ l ∈ Finset.range (2 - 1), (1 / 2 : ℝ) ^ l * 1) ^ 2 +
      (1 / 25 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
    have hnorm : ‖μ - 1‖ = 1 / 2 := by
      rw [show μ - 1 = ((1 / 2 : ℝ) : ℂ) by dsimp only [μ]; norm_num,
        Complex.norm_real, Real.norm_eq_abs]; norm_num
    rw [show Q - (2 * ‖μ - 1‖ ^ 2 * (6 / 13 : ℝ) *
        ((1 / 2 : ℝ) ^ (2 - 1) * 2 + ∑ l ∈ Finset.range (2 - 1), (1 / 2 : ℝ) ^ l * 1) ^ 2 +
        (1 / 25 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        (1 - (2 * (1 / 2) ^ 2 * (6 / 13) * 2 ^ 2 + 1 / 25 : ℝ)) • 1 by
      rw [hnorm]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q, Finset.sum_range_one]]
    exact Matrix.PosDef.one.smul (by norm_num)
  exact ⟨hmono_pd, col_sufficient_LTI_norm A B Matrix.PosDef.one (Matrix.PosDef.one.smul
    (by norm_num)).posSemidef Matrix.PosDef.one (by norm_num) hmono_pd.posSemidef (by norm_num) hρ
    hnQ hnQN hnSinv hnXi μ hcond⟩

/-- Non-vacuity witness for `cor_consensus_1D`: the scalar system `a = 2`, `b = 1`, `q = 2`,
`qN = 6`, `r = 1`, `N = 3` satisfies `riccati1D 2 1 2 6 1 1 < 6`, `|ac| < 1`, and
`cor_consensus_1D` at `μ = 2`, yielding closed-loop eigenvalue strictly inside the open unit disc.
-/
theorem exists_cor_consensus_1D_benchmark_witness :
    let p₁ := riccati1D 2 1 2 6 1 (3 - 1)
    let δ₁ := delta1D 2 1 2 6 1 (3 - 1)
    let ac := 2 * 1 / (1 + 1 ^ 2 * p₁)
    riccati1D 2 1 2 6 1 1 < 6 ∧ p₁ = 242 / 45 ∧ δ₁ = -142 / 45 ∧ |ac| < 1 ∧
      ‖((2 * 1 : ℂ) - (1 - (2 : ℂ)) * (1 : ℂ) ^ 2 * (δ₁ : ℂ)) /
          ((1 : ℂ) + (1 : ℂ) ^ 2 * (p₁ : ℂ))‖ < 1 := by
  have hp1_step : riccati1D 2 1 2 6 1 1 = 38 / 7 := by rw [riccati1D_succ, riccati1D_zero]; norm_num
  have hmono : riccati1D 2 1 2 6 1 1 < 6 := by rw [hp1_step]; norm_num
  have hp2 : riccati1D 2 1 2 6 1 (3 - 1) = 242 / 45 := by
    change riccati1D 2 1 2 6 1 2 = 242 / 45; rw [riccati1D_succ, hp1_step]; norm_num
  have hδ2 : delta1D 2 1 2 6 1 (3 - 1) = -142 / 45 := by
    change delta1D 2 1 2 6 1 2 = -142 / 45
    rw [delta1D_succ, delta1D_succ, delta1D_zero, riccati1D_zero, hp1_step]; norm_num
  refine ⟨hmono, hp2, hδ2,
    abs_ac_lt_one_of_riccati1D_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmono,
    cor_consensus_1D (a := 2) (b := 1) (q := 2) (qN := 6) (r := 1) (N := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmono 2
      (Or.inr ⟨by norm_num, ?_⟩)⟩
  rw [hp2]; norm_num [theta1D, Finset.sum_range_succ]

end Witnesses

end Papers.arxiv_1406_6167
