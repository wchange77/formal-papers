module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Salman Ahmadi-Asl, Valentin Leplat, and Mohammad S. Alkousa, "Iterative Methods for Computing
the Moore--Penrose Inverse of Split-Quaternion Matrices with Applications", arXiv:2607.29270,
https://arxiv.org/abs/2607.29270. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Charpoly.FaddeevLeVerrier
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2607_29270.RealNewtonSchulz

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse

/-!
# Polynomial Initialization for Real Newton--Schulz Iteration

Formalizes Section 4.5 (part 1) of Ahmadi-Asl, Leplat, and Alkousa (`arXiv:2607.29270`):
the general-initialization Newton--Schulz sequence `nsIter`, Souriau's finite matrix-inverse
recursion (bridged to `Matrix.faddeevMatrix` and `Matrix.cayleyHamiltonInvPoly`), the vectorized
and spectral LS--Gram objectives, degree-zero minimizer, fitted-matrix uniqueness, convergence
and iteration-count bounds for polynomially initialized Newton--Schulz iterations, and the
`1001 × 1001` non-contractive degree-zero LS--Gram counterexample.

## Main declarations

In `Papers.arxiv_2607_29270`:
- General Newton--Schulz: `nsIter`, `nsIter_zero`, `nsIter_succ`, `one_sub_mul_nsIter`,
  `one_sub_nsIter_mul`, `nsIter_eq_benIsraelIter`
- Souriau recursion: `souriauStep`, `souriauMat`, `souriauCoeff`,
  `souriauMat_succ_eq_faddeevMatrix`, `souriauCoeff_eq_coeff_charpolyRev`,
  `souriauMat_eq_sum_pow`, `souriau_identity`, `souriau_inverse`,
  `souriau_inverse_eq_cayleyHamiltonInvPoly`
- LS--Gram objective: `lsGram_vectorized_norm_sq_eq`, `lsGram_objective_spectral`,
  `lsGram_deg_zero_minimizer`, `lsGram_fitted_unique`
- Polynomial NS convergence & count: `realOpNorm_one_sub_mul_aeval_eq_sup'`,
  `polyInit_column_opNorm_eq`, `polyInit_column_convergence`, `polyInit_row_opNorm_eq`,
  `polyInit_row_convergence`, `polyInit_iteration_count_bound`,
  `polyInit_iteration_count_bound_ceil`
- Counterexample: `lsGram_deg_zero_counterexample`

## Source correspondence

- `\label{eq:polynomial-NS-iteration}` (`main_split_Q_for_proofreading.tex`): `nsIter`,
  `nsIter_zero`, `nsIter_succ`, `one_sub_mul_nsIter`, `one_sub_nsIter_mul`,
  `nsIter_eq_benIsraelIter`.
- `\label{eq:souriau-identity}`, `\label{eq:souriau-inverse}`: `souriauStep`, `souriauMat`,
  `souriauCoeff`, `souriauMat_succ_eq_faddeevMatrix`, `souriauCoeff_eq_coeff_charpolyRev`,
  `souriauMat_eq_sum_pow`, `souriau_identity`, `souriau_inverse`,
  `souriau_inverse_eq_cayleyHamiltonInvPoly`.
- `\label{eq:LS-Gram-problem}`, `\label{eq:degree-zero-LS-scaling}`:
  `lsGram_vectorized_norm_sq_eq`, `lsGram_objective_spectral`, `lsGram_deg_zero_minimizer`,
  `lsGram_fitted_unique`.
- `\label{thm:polynomial-NS}`,
  `\label{eq:row-polynomial-residual-rate}`: `realOpNorm_one_sub_mul_aeval_eq_sup'`,
  `polyInit_column_opNorm_eq`, `polyInit_column_convergence`, `polyInit_row_opNorm_eq`,
  `polyInit_row_convergence`.
- `\label{eq:polynomial-iteration-count}`: `polyInit_iteration_count_bound`,
  `polyInit_iteration_count_bound_ceil`.
- `\label{rem:LS-does-not-guarantee-NS}`: `lsGram_deg_zero_counterexample`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Polynomial
open scoped Matrix ComplexOrder Topology

namespace Papers.arxiv_2607_29270

/-! ### 1. General-initialization Newton--Schulz sequence -/
section GeneralNS
variable {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]

/-- General-initialization Newton--Schulz sequence `X_{k+1} = 2 X_k - X_k M X_k` starting from an
arbitrary initial matrix `X₀ : Matrix q p ℝ`. -/
def nsIter (M : Matrix p q ℝ) (X₀ : Matrix q p ℝ) : ℕ → Matrix q p ℝ
  | 0 => X₀
  | k + 1 => Matrix.benIsraelStep M (nsIter M X₀ k)

/-- Initial iterate of `nsIter`: `nsIter M X₀ 0 = X₀`. -/
@[simp, grind =]
theorem nsIter_zero (M : Matrix p q ℝ) (X₀ : Matrix q p ℝ) : nsIter M X₀ 0 = X₀ := by rfl

/-- Recursive step of `nsIter`: `nsIter M X₀ (k + 1) = Matrix.benIsraelStep M (nsIter M X₀ k)`. -/
@[simp, grind =]
theorem nsIter_succ (M : Matrix p q ℝ) (X₀ : Matrix q p ℝ) (k : ℕ) :
    nsIter M X₀ (k + 1) = Matrix.benIsraelStep M (nsIter M X₀ k) := by rfl

/-- Exact left-residual power law for `nsIter`: `1 - M * X_k = (1 - M * X₀) ^ (2 ^ k)`. -/
theorem one_sub_mul_nsIter (M : Matrix p q ℝ) (X₀ : Matrix q p ℝ) (k : ℕ) :
    1 - M * nsIter M X₀ k = (1 - M * X₀) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [nsIter_succ, Matrix.one_sub_mul_benIsraelStep, ih, ← pow_mul, ← pow_succ]

/-- Exact right-residual power law for `nsIter`: `1 - X_k * M = (1 - X₀ * M) ^ (2 ^ k)`. -/
theorem one_sub_nsIter_mul [DecidableEq q] (M : Matrix p q ℝ) (X₀ : Matrix q p ℝ) (k : ℕ) :
    1 - nsIter M X₀ k * M = (1 - X₀ * M) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [nsIter_succ, Matrix.one_sub_benIsraelStep_mul, ih, ← pow_mul, ← pow_succ]

/-- Compatibility with `Matrix.benIsraelIter`: when `X₀ = α • Mᵀ`,
`nsIter M (α • Mᵀ) k = Matrix.benIsraelIter M α k`. -/
theorem nsIter_eq_benIsraelIter (M : Matrix p q ℝ) (α : ℝ) (k : ℕ) :
    nsIter M (α • Mᵀ) k = Matrix.benIsraelIter M α k := by
  induction k with
  | zero => simp [Matrix.benIsraelIter_zero, Matrix.conjTranspose_eq_transpose_of_trivial]
  | succ k ih => rw [nsIter_succ, Matrix.benIsraelIter_succ, ih]

end GeneralNS

/-! ### 2. Souriau--Faddeev--LeVerrier finite matrix-inverse recursion -/
section Souriau
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- One step of Souriau's recursion returning `(P_r, k_r)` for `r ≥ 1` (indexed 0-based by
`m = r - 1`, so `souriauStep B 0 = (1, -B.trace)` and
`souriauStep B (m + 1) = (P_{m+1} * B + k_{m+1} • 1, -(1 / (m + 2)) * trace (P_{m+2} * B))`). -/
noncomputable def souriauStep (B : Matrix n n ℝ) : ℕ → Matrix n n ℝ × ℝ
  | 0 => (1, -B.trace)
  | m + 1 =>
    let prev := souriauStep B m
    let P := prev.1 * B + prev.2 • (1 : Matrix n n ℝ)
    (P, -((m + 2 : ℝ)⁻¹ * (P * B).trace))

/-- The `r`-th matrix iterate `P_r` of Souriau's recursion (`P_1 = 1`,
`P_{r+1} = P_r * B + k_r • 1`). -/
noncomputable def souriauMat (B : Matrix n n ℝ) (r : ℕ) : Matrix n n ℝ :=
  (souriauStep B (r - 1)).1

/-- The `r`-th scalar coefficient `k_r` of Souriau's recursion (`k_0 = 1`, `k_1 = -B.trace`,
`k_r = -r⁻¹ * trace (P_r * B)` for `r ≥ 1`). -/
noncomputable def souriauCoeff (B : Matrix n n ℝ) : ℕ → ℝ
  | 0 => 1
  | r + 1 => (souriauStep B r).2

/-- Closed-form identification of Souriau's matrix and scalar iterates with the coefficients of
`B.charpolyRev = det (1 - X * B)`. -/
private lemma souriauStep_eq_charpolyRev (B : Matrix n n ℝ) (m : ℕ) :
    (souriauStep B m).1 =
        ∑ j ∈ Finset.range (m + 1), B.charpolyRev.coeff j • B ^ (m - j) ∧
      (souriauStep B m).2 = B.charpolyRev.coeff (m + 1) := by
  induction m with
  | zero => exact ⟨by simp [souriauStep], by simp [souriauStep]⟩
  | succ m ih =>
    have hP : (souriauStep B (m + 1)).1 =
        ∑ j ∈ Finset.range (m + 2), B.charpolyRev.coeff j • B ^ (m + 1 - j) := by
      change (souriauStep B m).1 * B + (souriauStep B m).2 • (1 : Matrix n n ℝ) = _
      rw [ih.1, ih.2, Finset.sum_mul, Finset.sum_range_succ (n := m + 1), Nat.sub_self, pow_zero]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Matrix.smul_mul, ← pow_succ, show m - j + 1 = m + 1 - j by omega]
    refine ⟨hP, ?_⟩
    change -((m + 2 : ℝ)⁻¹ * ((souriauStep B (m + 1)).1 * B).trace) = _
    rw [hP, Finset.sum_mul, Matrix.trace_sum, ← Finset.sum_range_reflect]
    have hrew : ∑ x ∈ Finset.range (m + 2),
          ((B.charpolyRev.coeff (m + 2 - 1 - x) • B ^ (m + 1 - (m + 2 - 1 - x))) * B).trace =
        ∑ j ∈ Finset.range (m + 2), B.charpolyRev.coeff (m + 1 - j) * (B ^ (j + 1)).trace :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hj_lt : j < m + 2 := Finset.mem_range.mp hj
        rw [show m + 2 - 1 - j = m + 1 - j by omega, show m + 1 - (m + 1 - j) = j by omega,
          Matrix.smul_mul, ← pow_succ, Matrix.trace_smul, smul_eq_mul]
    have hnewt := B.mul_coeff_charpolyRev_eq_neg_sum (m + 2)
    have hpos : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hnewt hpos
    rw [hrew, neg_mul_eq_mul_neg, ← hnewt, inv_mul_cancel_left₀ hpos]

/-- **Souriau's Cayley--Hamilton identity (`eq:souriau-identity`):** For every square matrix
`B : Matrix n n ℝ` on a nonempty index type `n` with `N = Fintype.card n`,
`souriauMat B N * B + souriauCoeff B N • 1 = 0`, and `souriauCoeff B N = (-1) ^ N * B.det`. -/
theorem souriau_identity [Nonempty n] (B : Matrix n n ℝ) :
    let N : ℕ := Fintype.card n
    souriauMat B N * B + souriauCoeff B N • (1 : Matrix n n ℝ) = 0 ∧
      souriauCoeff B N = (-1) ^ N * B.det := by
  dsimp only
  set N : ℕ := Fintype.card n
  obtain ⟨m, hm⟩ : ∃ m, N = m + 1 := ⟨N - 1, (Nat.sub_add_cancel Fintype.card_pos).symm⟩
  have hstep := souriauStep_eq_charpolyRev B m
  refine ⟨?_, by rw [hm, souriauCoeff, hstep.2, ← hm, Matrix.coeff_charpolyRev_card]⟩
  have hP : souriauMat B N =
      ∑ j ∈ Finset.range N, B.charpolyRev.coeff j • B ^ (N - 1 - j) := by
    rw [souriauMat, hm, Nat.add_sub_cancel, hstep.1]
  have hsum : souriauMat B N * B + souriauCoeff B N • (1 : Matrix n n ℝ) =
      ∑ k ∈ Finset.range (N + 1), B.charpoly.coeff k • B ^ k := by
    rw [hP, Finset.sum_mul, hm, souriauCoeff, hstep.2, ← hm]
    have hterms : ∀ j ∈ Finset.range N,
        (B.charpolyRev.coeff j • B ^ (N - 1 - j)) * B = B.charpolyRev.coeff j • B ^ (N - j) :=
      fun j hj ↦ by
        have hj_lt : j < N := Finset.mem_range.mp hj
        rw [Matrix.smul_mul, ← pow_succ, show N - 1 - j + 1 = N - j by omega]
    rw [Finset.sum_congr rfl hterms, ← pow_zero B, ← Nat.sub_self N,
      ← Finset.sum_range_succ (fun j ↦ B.charpolyRev.coeff j • B ^ (N - j)) N,
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show N + 1 - 1 - k = N - k by omega, Matrix.charpolyRev_eq_reflect,
      Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.sub_le N k), Nat.sub_sub_self hk_le]
  rw [hsum, ← Polynomial.aeval_eq_sum_range'
      ((Matrix.charpoly_natDegree_eq_dim B).trans_lt (Nat.lt_succ_self N)) B,
    Matrix.aeval_self_charpoly]

/-- **Souriau's exact inverse formula (`eq:souriau-inverse`):** If `B : Matrix n n ℝ` is
nonsingular (`IsUnit B.det`) on nonempty `n` with `N = Fintype.card n`, then
`B⁻¹ = -(souriauCoeff B N)⁻¹ • souriauMat B N`. -/
theorem souriau_inverse [Nonempty n] {B : Matrix n n ℝ} (hB : IsUnit B.det) :
    let N : ℕ := Fintype.card n
    B⁻¹ = -(souriauCoeff B N)⁻¹ • souriauMat B N := by
  dsimp only
  set N : ℕ := Fintype.card n
  obtain ⟨hid, hdet⟩ := souriau_identity B
  have hk_ne : souriauCoeff B N ≠ 0 := by
    rw [hdet]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hB.ne_zero
  have hmul : (-(souriauCoeff B N)⁻¹ • souriauMat B N) * B = 1 := by
    rw [Matrix.smul_mul, eq_neg_of_add_eq_zero_left hid, smul_neg, neg_smul, neg_neg,
      smul_smul, inv_mul_cancel₀ hk_ne, one_smul]
  calc B⁻¹ = ((-(souriauCoeff B N)⁻¹ • souriauMat B N) * B) * B⁻¹ := by rw [hmul, Matrix.one_mul]
    _ = -(souriauCoeff B N)⁻¹ • souriauMat B N := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv B hB, Matrix.mul_one]

/-- Compatibility with `Matrix.faddeevMatrix`: `souriauMat B (m + 1) = B.faddeevMatrix m`. -/
theorem souriauMat_succ_eq_faddeevMatrix (B : Matrix n n ℝ) (m : ℕ) :
    souriauMat B (m + 1) = B.faddeevMatrix m := by
  rw [souriauMat, Nat.add_sub_cancel, (souriauStep_eq_charpolyRev B m).1, Matrix.faddeevMatrix_def]

/-- Compatibility of `souriauCoeff` with `B.charpolyRev`: for all `r : ℕ`,
`souriauCoeff B r = B.charpolyRev.coeff r`. -/
theorem souriauCoeff_eq_coeff_charpolyRev (B : Matrix n n ℝ) :
    ∀ r : ℕ, souriauCoeff B r = B.charpolyRev.coeff r
  | 0 => by simp [souriauCoeff]
  | r + 1 => (souriauStep_eq_charpolyRev B r).2

/-- Explicit polynomial expansion of Souriau's matrix iterates (`r ≥ 1`):
`souriauMat B r = ∑ j ∈ Finset.range r, souriauCoeff B j • B ^ (r - 1 - j)`. -/
theorem souriauMat_eq_sum_pow (B : Matrix n n ℝ) {r : ℕ} (hr : 1 ≤ r) :
    souriauMat B r = ∑ j ∈ Finset.range r, souriauCoeff B j • B ^ (r - 1 - j) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  rw [souriauMat, Nat.add_sub_cancel, (souriauStep_eq_charpolyRev B m).1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [souriauCoeff_eq_coeff_charpolyRev]

/-- Equivalence between Souriau's exact inverse formula and `Matrix.cayleyHamiltonInvPoly`. -/
theorem souriau_inverse_eq_cayleyHamiltonInvPoly [Nonempty n] {B : Matrix n n ℝ}
    (hB : IsUnit B.det) :
    -(souriauCoeff B (Fintype.card n))⁻¹ • souriauMat B (Fintype.card n) =
      Polynomial.aeval B (B.cayleyHamiltonInvPoly hB) :=
  (souriau_inverse hB).symm.trans (Matrix.aeval_cayleyHamiltonInvPoly_eq_inv B hB).symm

end Souriau

/-! ### 3. Vectorized and spectral forms of the LS--Gram objective -/
section LSGram
variable {q : Type*} [Fintype q] [DecidableEq q]

/-- **Vectorized LS--Gram equivalence (`eq:LS-Gram-problem`, `eq:vectorized-LS-Gram`):**
For `B : Matrix q q ℝ` and `c : Fin (d + 1) → ℝ`, the squared Euclidean norm of
`vec(I_q) - K_d c` equals `‖1 - B * p_d(B)‖_F ^ 2`, where `K_d` has columns `vec(B ^ (l + 1))`
and `p_d(t) = ∑ l, c l * t ^ l`. -/
theorem lsGram_vectorized_norm_sq_eq (B : Matrix q q ℝ) {d : ℕ} (c : Fin (d + 1) → ℝ) :
    let K : Matrix (q × q) (Fin (d + 1)) ℝ :=
      Matrix.of fun ij l ↦ (B ^ ((l : ℕ) + 1)) ij.1 ij.2
    let vI : q × q → ℝ := fun ij ↦ (1 : Matrix q q ℝ) ij.1 ij.2
    ∑ ij : q × q, (vI ij - (K *ᵥ c) ij) ^ 2 =
      Matrix.matrixFrobNorm
        (1 - B * Polynomial.aeval B
          (∑ l : Fin (d + 1), Polynomial.monomial (l : ℕ) (c l))) ^ 2 := by
  dsimp only
  set p : Polynomial ℝ := ∑ l : Fin (d + 1), Polynomial.monomial (l : ℕ) (c l)
  have hBp : B * Polynomial.aeval B p = ∑ l : Fin (d + 1), c l • B ^ ((l : ℕ) + 1) := by
    simp only [p, map_sum, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul, Finset.mul_sum, Matrix.mul_smul]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [← pow_succ']
  rw [Matrix.matrixFrobNorm_sq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hKc : ((Matrix.of fun ij (l : Fin (d + 1)) ↦ (B ^ ((l : ℕ) + 1)) ij.1 ij.2) *ᵥ c) (i, j) =
      (B * Polynomial.aeval B p) i j := by
    rw [hBp]; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, mul_comm]
  simp [hKc, Real.norm_eq_abs]

private lemma eigenvectorUnitary_transpose_mul_self {B : Matrix q q ℝ} (hB : B.IsHermitian) :
    (hB.eigenvectorUnitary : Matrix q q ℝ)ᵀ * (hB.eigenvectorUnitary : Matrix q q ℝ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_star_mul_self hB.eigenvectorUnitary

/-- Spectral diagonalization of `Polynomial.aeval B p` for a real Hermitian matrix `B`. -/
private lemma aeval_eq_eigenvectorUnitary_conj {B : Matrix q q ℝ} (hB : B.IsHermitian)
    (p : Polynomial ℝ) :
    Polynomial.aeval B p =
      (hB.eigenvectorUnitary : Matrix q q ℝ) *
        Matrix.diagonal (fun i ↦ p.eval (hB.eigenvalues i)) *
        (hB.eigenvectorUnitary : Matrix q q ℝ)ᵀ := by
  set U : Matrix q q ℝ := (hB.eigenvectorUnitary : Matrix q q ℝ)
  have hU_left : Uᵀ * U = 1 := eigenvectorUnitary_transpose_mul_self hB
  have hU_right : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hspec : B = U * Matrix.diagonal hB.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id] using
      hB.spectral_theorem
  have hpow : ∀ n : ℕ, B ^ n = U * Matrix.diagonal (fun i ↦ hB.eigenvalues i ^ n) * Uᵀ := by
    intro n; induction n with
    | zero => simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one, hU_right]
    | succ n ih =>
      rw [pow_succ, ih, congrArg (_ * ·) hspec]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᵀ U, hU_left, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      simp only [pow_succ]
  refine Polynomial.induction_on' p (fun p₁ p₂ hp₁ hp₂ ↦ ?_) (fun n a ↦ ?_)
  · rw [map_add, hp₁, hp₂, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
    congr 2; apply congrArg Matrix.diagonal; funext i; simp [Polynomial.eval_add]
  · rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, hpow n, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    congr 2; apply congrArg Matrix.diagonal; funext i; simp [Polynomial.eval_monomial]

/-- Spectral diagonalization of `1 - B * Polynomial.aeval B p` for a real symmetric matrix `B`. -/
private lemma one_sub_mul_aeval_eq_eigenvectorUnitary_conj {B : Matrix q q ℝ}
    (hB : B.IsHermitian) (p : Polynomial ℝ) :
    1 - B * Polynomial.aeval B p =
      (hB.eigenvectorUnitary : Matrix q q ℝ) *
        Matrix.diagonal (fun i ↦ 1 - hB.eigenvalues i * p.eval (hB.eigenvalues i)) *
        (hB.eigenvectorUnitary : Matrix q q ℝ)ᵀ := by
  have hpoly : 1 - B * Polynomial.aeval B p = Polynomial.aeval B (1 - Polynomial.X * p) := by
    simp [map_sub, map_mul]
  rw [hpoly, aeval_eq_eigenvectorUnitary_conj hB]
  congr 2; apply congrArg Matrix.diagonal; funext i; simp

/-- **Spectral form of the LS--Gram objective (`prop:LS-Gram-spectral`, `eq:spectral-LS-Gram`):**
For any real symmetric matrix `B : Matrix q q ℝ` (viewed via
`hBh := Matrix.isHermitian_iff_isSymm.mpr hB`) and polynomial `p : Polynomial ℝ`,
`‖1 - B * p(B)‖_F ^ 2 = ∑ i, (1 - λ_i * p(λ_i)) ^ 2`. -/
theorem lsGram_objective_spectral {B : Matrix q q ℝ} (hB : B.IsSymm) (p : Polynomial ℝ) :
    let hBh : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB
    Matrix.matrixFrobNorm (1 - B * Polynomial.aeval B p) ^ 2 =
      ∑ i : q, (1 - hBh.eigenvalues i * p.eval (hBh.eigenvalues i)) ^ 2 := by
  dsimp only
  set hBh : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB
  have hU := eigenvectorUnitary_transpose_mul_self hBh
  rw [one_sub_mul_aeval_eq_eigenvectorUnitary_conj hBh p,
    matrixFrobNorm_mul_transpose_of_transpose_mul_eq_one hU,
    matrixFrobNorm_mul_of_transpose_mul_eq_one hU, matrixFrobNorm_sq_diagonal]

/-- **Degree-zero LS--Gram minimizer (`eq:degree-zero-LS-scaling`):** For any nonzero real
symmetric matrix `B : Matrix q q ℝ`, `c₀ = B.trace / (B ^ 2).trace` is the unique global
minimizer of `c ↦ ‖1 - c • B‖_F ^ 2` over `c : ℝ`. -/
theorem lsGram_deg_zero_minimizer {B : Matrix q q ℝ} (hB : B.IsSymm) (hB0 : B ≠ 0) :
    let c₀ : ℝ := B.trace / (B ^ 2).trace
    (∀ c : ℝ, Matrix.matrixFrobNorm (1 - c₀ • B) ^ 2 ≤ Matrix.matrixFrobNorm (1 - c • B) ^ 2) ∧
      (∀ c : ℝ, Matrix.matrixFrobNorm (1 - c • B) ^ 2 =
        Matrix.matrixFrobNorm (1 - c₀ • B) ^ 2 ↔ c = c₀) := by
  dsimp only
  set c₀ : ℝ := B.trace / (B ^ 2).trace
  have hB2_pos : 0 < (B ^ 2).trace := by
    rw [show (B ^ 2).trace = Matrix.matrixFrobNorm B ^ 2 by
      rw [matrixFrobNorm_sq_eq_trace_transpose_mul, hB.eq, sq]]
    exact sq_pos_of_pos (matrixFrobNorm_pos_iff.mpr hB0)
  have hexpand (c : ℝ) : Matrix.matrixFrobNorm (1 - c • B) ^ 2 =
      (Fintype.card q : ℝ) - 2 * c * B.trace + c ^ 2 * (B ^ 2).trace := by
    have hsym : (1 - c • B)ᵀ = 1 - c • B := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hB.eq]
    have hmul : (1 - c • B) * (1 - c • B) =
        (1 : Matrix q q ℝ) - (2 * c) • B + (c ^ 2) • (B ^ 2) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, sq c, sq B]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [matrixFrobNorm_sq_eq_trace_transpose_mul, hsym, hmul, Matrix.trace_add, Matrix.trace_sub,
      Matrix.trace_one, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  have hquad (c : ℝ) : Matrix.matrixFrobNorm (1 - c • B) ^ 2 =
      Matrix.matrixFrobNorm (1 - c₀ • B) ^ 2 + (B ^ 2).trace * (c - c₀) ^ 2 := by
    rw [hexpand c, hexpand c₀]
    linear_combination (2 * c - 2 * c₀) * (div_mul_cancel₀ B.trace hB2_pos.ne')
  refine ⟨fun c ↦ ?_, fun c ↦ ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩⟩
  · rw [hquad c]; nlinarith [sq_nonneg (c - c₀)]
  · rw [hquad c] at heq
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (by linarith : (B ^ 2).trace * (c - c₀) ^ 2 = 0)).resolve_left hB2_pos.ne'))

/-- **Uniqueness of the fitted LS--Gram matrices (Section 4.5):** Any two degree-`≤ d`
minimizers `p₁, p₂ : Polynomial ℝ` of `p ↦ ‖1 - B * p(B)‖_F ^ 2` produce the same fitted matrix
`B * p₁(B) = B * p₂(B)`. Moreover, if `B` is nonsingular (`IsUnit B`), then `p₁(B) = p₂(B)` and
the induced initializers `ρ⁻¹ • (p₁(B) * Mᵀ)` and `ρ⁻¹ • (p₂(B) * Mᵀ)` coincide for every
`M : Matrix p q ℝ` and `ρ : ℝ`. -/
theorem lsGram_fitted_unique {B : Matrix q q ℝ} {d : ℕ} {p₁ p₂ : Polynomial ℝ}
    (hp₁ : p₁.natDegree ≤ d) (hp₂ : p₂.natDegree ≤ d)
    (hmin₁ : ∀ p : Polynomial ℝ, p.natDegree ≤ d →
      Matrix.matrixFrobNorm (1 - B * Polynomial.aeval B p₁) ^ 2 ≤
        Matrix.matrixFrobNorm (1 - B * Polynomial.aeval B p) ^ 2)
    (hmin₂ : ∀ p : Polynomial ℝ, p.natDegree ≤ d →
      Matrix.matrixFrobNorm (1 - B * Polynomial.aeval B p₂) ^ 2 ≤
        Matrix.matrixFrobNorm (1 - B * Polynomial.aeval B p) ^ 2) :
    B * Polynomial.aeval B p₁ = B * Polynomial.aeval B p₂ ∧
      (IsUnit B → Polynomial.aeval B p₁ = Polynomial.aeval B p₂ ∧
        ∀ {p : Type*} [Fintype p] (M : Matrix p q ℝ) (ρ : ℝ),
          ρ⁻¹ • (Polynomial.aeval B p₁ * Mᵀ) = ρ⁻¹ • (Polynomial.aeval B p₂ * Mᵀ)) := by
  let p_mid : Polynomial ℝ := (1 / 2 : ℝ) • (p₁ + p₂)
  have hp_mid : p_mid.natDegree ≤ d :=
    (Polynomial.natDegree_smul_le _ _).trans
      ((Polynomial.natDegree_add_le p₁ p₂).trans (max_le hp₁ hp₂))
  set X₁ : Matrix q q ℝ := 1 - B * Polynomial.aeval B p₁
  set X₂ : Matrix q q ℝ := 1 - B * Polynomial.aeval B p₂
  have hX_mid : 1 - B * Polynomial.aeval B p_mid = (1 / 2 : ℝ) • (X₁ + X₂) := by
    simp only [p_mid, map_smul, map_add, Matrix.mul_smul, Matrix.mul_add, X₁, X₂]
    ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul]
    ring
  have hparall :
      Matrix.matrixFrobNorm (X₁ - X₂) ^ 2 +
          4 * Matrix.matrixFrobNorm ((1 / 2 : ℝ) • (X₁ + X₂)) ^ 2 =
        2 * Matrix.matrixFrobNorm X₁ ^ 2 + 2 * Matrix.matrixFrobNorm X₂ ^ 2 := by
    simp only [Matrix.matrixFrobNorm_sq, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have h12 : Matrix.matrixFrobNorm X₁ ^ 2 ≤ Matrix.matrixFrobNorm X₂ ^ 2 := hmin₁ p₂ hp₂
  have h21 : Matrix.matrixFrobNorm X₂ ^ 2 ≤ Matrix.matrixFrobNorm X₁ ^ 2 := hmin₂ p₁ hp₁
  have hmid :
      Matrix.matrixFrobNorm X₁ ^ 2 ≤ Matrix.matrixFrobNorm ((1 / 2 : ℝ) • (X₁ + X₂)) ^ 2 := by
    rw [← hX_mid]
    exact hmin₁ p_mid hp_mid
  have hnorm_sq : Matrix.matrixFrobNorm (X₁ - X₂) ^ 2 = 0 := by
    have hnn := sq_nonneg (Matrix.matrixFrobNorm (X₁ - X₂))
    linarith
  have hnorm_zero : Matrix.matrixFrobNorm (X₁ - X₂) = 0 := sq_eq_zero_iff.mp hnorm_sq
  have hXeq : X₁ = X₂ := sub_eq_zero.mp (not_not.mp (mt matrixFrobNorm_pos_iff.mpr
    (by rw [hnorm_zero]; exact lt_irrefl 0)))
  have hBp : B * Polynomial.aeval B p₁ = B * Polynomial.aeval B p₂ := by
    have hsub := congrArg (fun Y : Matrix q q ℝ ↦ 1 - Y) hXeq
    simpa only [X₁, X₂, sub_sub_cancel] using hsub
  refine ⟨hBp, fun hB ↦ ?_⟩
  have haeval : Polynomial.aeval B p₁ = Polynomial.aeval B p₂ := hB.mul_left_cancel hBp
  exact ⟨haeval, fun M ρ ↦ by rw [haeval]⟩

end LSGram

/-! ### 4. Polynomially initialized Newton--Schulz and iteration count -/
section PolyInitConvergence
variable {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]

private lemma pi_norm_eq_sup'_abs_of_nonempty {s : Type*} [Fintype s] [Nonempty s] (d : s → ℝ) :
    ‖d‖ = Finset.univ.sup' Finset.univ_nonempty (fun i : s ↦ |d i|) := by
  set S : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : s ↦ |d i|)
  have hS_nn : 0 ≤ S := by
    obtain ⟨i0⟩ := ‹Nonempty s›
    exact le_trans (abs_nonneg _) (Finset.le_sup' (fun i ↦ |d i|) (Finset.mem_univ i0))
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg hS_nn).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]; exact Finset.le_sup' (fun j ↦ |d j|) (Finset.mem_univ i)
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    simpa [Real.norm_eq_abs] using norm_le_pi_norm d i

private lemma l2OpNorm_eigenvectorUnitary_conj {s : Type*} [Fintype s] [DecidableEq s]
    {A : Matrix s s ℝ} (hA : A.IsHermitian) (d : s → ℝ) :
    Matrix.l2OpNorm ((hA.eigenvectorUnitary : Matrix s s ℝ) * Matrix.diagonal d *
      (hA.eigenvectorUnitary : Matrix s s ℝ)ᵀ) = ‖d‖ := by
  have hU := eigenvectorUnitary_transpose_mul_self hA
  rw [l2OpNorm_mul_transpose_of_transpose_mul_eq_one hU,
    l2OpNorm_mul_of_transpose_mul_eq_one hU, l2OpNorm_diagonal]

private lemma isHermitian_one_sub_mul_aeval {s : Type*} [Fintype s] [DecidableEq s]
    {A : Matrix s s ℝ} (hA : A.IsHermitian) (poly : Polynomial ℝ) :
    (1 - A * Polynomial.aeval A poly).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, one_sub_mul_aeval_eq_eigenvectorUnitary_conj hA poly,
    Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- For a real symmetric matrix `B` on a nonempty index type `q`, the Euclidean operator norm of
`1 - B * p(B)` equals `max_i |1 - λ_i * p(λ_i)|`. -/
theorem realOpNorm_one_sub_mul_aeval_eq_sup' [DecidableEq q] [Nonempty q] {B : Matrix q q ℝ}
    (hB : B.IsSymm) (poly : Polynomial ℝ) :
    let hBh : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB
    Matrix.l2OpNorm (1 - B * Polynomial.aeval B poly) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : q ↦ |1 - hBh.eigenvalues i * poly.eval (hBh.eigenvalues i)|) := by
  dsimp only
  set hBh : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB
  rw [one_sub_mul_aeval_eq_eigenvectorUnitary_conj hBh poly, l2OpNorm_eigenvectorUnitary_conj,
    pi_norm_eq_sup'_abs_of_nonempty]

/-- Exact spectral norm of a power of a real symmetric matrix: `‖A ^ m‖_2 = ‖A‖_2 ^ m`
for `m ≥ 1`. -/
private lemma l2OpNorm_pow_of_isHermitian {s : Type*} [Fintype s] [DecidableEq s]
    {A : Matrix s s ℝ} (hA : A.IsHermitian) {m : ℕ} (hm : 0 < m) :
    Matrix.l2OpNorm (A ^ m) = Matrix.l2OpNorm A ^ m := by
  have hAm : A ^ m = (hA.eigenvectorUnitary : Matrix s s ℝ) *
      Matrix.diagonal (fun i ↦ hA.eigenvalues i ^ m) * (hA.eigenvectorUnitary : Matrix s s ℝ)ᵀ := by
    simpa [Polynomial.aeval_X_pow] using aeval_eq_eigenvectorUnitary_conj hA (Polynomial.X ^ m)
  have hnormA : Matrix.l2OpNorm A = ‖hA.eigenvalues‖ := by
    simpa [Polynomial.aeval_X, l2OpNorm_eigenvectorUnitary_conj] using
      congrArg Matrix.l2OpNorm (aeval_eq_eigenvectorUnitary_conj hA Polynomial.X)
  rw [hAm, l2OpNorm_eigenvectorUnitary_conj, hnormA]
  by_cases hs : Nonempty s
  · rw [pi_norm_eq_sup'_abs_of_nonempty, pi_norm_eq_sup'_abs_of_nonempty]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _)
        (Finset.le_sup' (fun j ↦ |hA.eigenvalues j|) (Finset.mem_univ i)) m
    · obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : s ↦ |hA.eigenvalues i|)
      rw [hi₀, ← abs_pow]
      exact Finset.le_sup' (fun i : s ↦ |hA.eigenvalues i ^ m|) (Finset.mem_univ i₀)
  · have : IsEmpty s := not_nonempty_iff.mp hs
    have hzero : ∀ f : s → ℝ, ‖f‖ = 0 := fun f ↦ by rw [Pi.norm_def]; simp
    rw [hzero, hzero, zero_pow hm.ne']

private lemma tendsto_of_l2OpNorm_sub_le_pow {X : ℕ → Matrix q p ℝ}
    {L : Matrix q p ℝ} {C η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hbound : ∀ k : ℕ, Matrix.l2OpNorm (L - X k) ≤ C * η ^ (2 ^ k)) :
    Tendsto X atTop (𝓝 L) ∧ Tendsto (fun k ↦ Matrix.matrixFrobNorm (X k - L)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun k : ℕ ↦ η ^ (2 ^ k)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hη0 hη1).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2))
  have htend_op : Tendsto (fun k ↦ Matrix.l2OpNorm (X k - L)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ Matrix.l2OpNorm_nonneg _) (fun k ↦ ?_)
      (by simpa only [mul_zero] using hpow.const_mul C)
    rw [show X k - L = -(L - X k) by abel, Matrix.l2OpNorm_neg]; exact hbound k
  have htend : Tendsto X atTop (𝓝 L) := by
    open scoped Matrix.Norms.L2Operator in
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    simpa only [l2OpNorm_eq_l2_opNorm] using htend_op
  open scoped Matrix.Norms.Frobenius in
  exact ⟨htend, by simpa only [Matrix.matrixFrobNorm_eq_frobenius_norm] using
    tendsto_iff_norm_sub_tendsto_zero.mp htend⟩

private lemma nsIter_mul_pinv_proj (M : Matrix p q ℝ) {X₀ : Matrix q p ℝ}
    (h₀ : X₀ * (M * M.pinv) = X₀) (k : ℕ) : nsIter M X₀ k * (M * M.pinv) = nsIter M X₀ k := by
  induction k with
  | zero => exact h₀
  | succ k ih =>
    rw [nsIter_succ, benIsraelStep_eq_two_smul_sub, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.mul_assoc, ih]

private lemma pinv_mul_nsIter_proj (M : Matrix p q ℝ) {X₀ : Matrix q p ℝ}
    (h₀ : (M.pinv * M) * X₀ = X₀) (k : ℕ) : (M.pinv * M) * nsIter M X₀ k = nsIter M X₀ k := by
  induction k with
  | zero => exact h₀
  | succ k ih =>
    rw [nsIter_succ, benIsraelStep_eq_two_smul_sub, Matrix.mul_sub, Matrix.mul_smul,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ih]

omit [DecidableEq p] in
/-- **Full-column-rank spectral characterization (`eq:column-polynomial-error`):**
For `B = ρ⁻¹ • (Mᵀ * M)` on nonempty `q`, `‖1 - B * p(B)‖_2` equals the maximum of
`|1 - λ * p(λ)|` over the eigenvalues of `B`. -/
theorem polyInit_column_opNorm_eq [DecidableEq q] [Nonempty q] (M : Matrix p q ℝ) (ρ : ℝ)
    (poly : Polynomial ℝ) :
    let B : Matrix q q ℝ := ρ⁻¹ • (Mᵀ * M)
    have hB : B.IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]
      simp [B, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul]
    Matrix.l2OpNorm (1 - B * Polynomial.aeval B poly) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : q ↦ |1 - hB.eigenvalues i * poly.eval (hB.eigenvalues i)|) := by
  intro B hB; exact realOpNorm_one_sub_mul_aeval_eq_sup' hB.isSymm poly

/-- **Full-column-rank polynomially initialized Newton--Schulz**
(`thm:polynomial-NS` (i), `eq:column-polynomial-residual-rate`):
For any `M : Matrix p q ℝ`, `ρ : ℝ`, and `poly : Polynomial ℝ`, letting `B = ρ⁻¹ • (Mᵀ * M)`,
`X₀ = ρ⁻¹ • (Polynomial.aeval B poly * Mᵀ)`, and `η = ‖1 - B * p(B)‖_2`:
1. `1 - nsIter M X₀ k * M = (1 - X₀ * M) ^ (2 ^ k)` and `‖1 - nsIter M X₀ k * M‖_2 = η ^ (2 ^ k)`;
2. If `η < 1`, then `nsIter M X₀ k → M.pinv` in `Matrix q p ℝ` and in Frobenius norm. -/
theorem polyInit_column_convergence [DecidableEq q] (M : Matrix p q ℝ) (ρ : ℝ)
    (poly : Polynomial ℝ) :
    let B : Matrix q q ℝ := ρ⁻¹ • (Mᵀ * M)
    let X₀ : Matrix q p ℝ := ρ⁻¹ • (Polynomial.aeval B poly * Mᵀ)
    let η : ℝ := Matrix.l2OpNorm (1 - B * Polynomial.aeval B poly)
    (∀ k : ℕ, 1 - nsIter M X₀ k * M = (1 - X₀ * M) ^ (2 ^ k) ∧
        Matrix.l2OpNorm (1 - nsIter M X₀ k * M) = η ^ (2 ^ k)) ∧
      (η < 1 → Tendsto (nsIter M X₀) atTop (𝓝 M.pinv) ∧
        Tendsto (fun k ↦ Matrix.matrixFrobNorm (nsIter M X₀ k - M.pinv)) atTop (𝓝 0)) := by
  dsimp only
  set B : Matrix q q ℝ := ρ⁻¹ • (Mᵀ * M)
  set X₀ : Matrix q p ℝ := ρ⁻¹ • (Polynomial.aeval B poly * Mᵀ)
  set η : ℝ := Matrix.l2OpNorm (1 - B * Polynomial.aeval B poly)
  have hB : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr
    (by simp [B, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul])
  have hX₀M : X₀ * M = B * Polynomial.aeval B poly := by
    have hcomm : Commute B (Polynomial.aeval B poly) := by
      simpa [Polynomial.aeval_X] using (Commute.all (Polynomial.X : Polynomial ℝ) poly).map
        (Polynomial.aeval B)
    calc X₀ * M = Polynomial.aeval B poly * B := by
          simp only [X₀, B, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_smul]
      _ = B * Polynomial.aeval B poly := hcomm.symm.eq
  have hX₀_proj : X₀ * (M * M.pinv) = X₀ := by
    have hMt : Mᵀ * (M * M.pinv) = Mᵀ := by
      simpa [Matrix.mul_assoc, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.conjTranspose_mul_self_mul_pinv M
    simp only [X₀, Matrix.smul_mul, Matrix.mul_assoc, hMt]
  have hrate : ∀ k : ℕ, 1 - nsIter M X₀ k * M = (1 - X₀ * M) ^ (2 ^ k) ∧
      Matrix.l2OpNorm (1 - nsIter M X₀ k * M) = η ^ (2 ^ k) := fun k ↦
    ⟨one_sub_nsIter_mul M X₀ k, by
      rw [one_sub_nsIter_mul M X₀ k, l2OpNorm_pow_of_isHermitian
        (hX₀M ▸ isHermitian_one_sub_mul_aeval hB poly) (pow_pos (by decide : 0 < 2) k), hX₀M]⟩
  refine ⟨hrate, fun hη ↦ tendsto_of_l2OpNorm_sub_le_pow (C := Matrix.l2OpNorm M.pinv)
    (Matrix.l2OpNorm_nonneg _) hη fun k ↦ ?_⟩
  rw [show M.pinv - nsIter M X₀ k = (1 - nsIter M X₀ k * M) * M.pinv by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, nsIter_mul_pinv_proj M hX₀_proj k]]
  exact (Matrix.l2OpNorm_mul_le _ _).trans_eq (by rw [(hrate k).2, mul_comm])

/-- **Full-row-rank spectral characterization (`eq:row-polynomial-error`):**
For `C = ρ⁻¹ • (M * Mᵀ)` on nonempty `p`, `‖1 - C * p(C)‖_2` equals the maximum of
`|1 - λ * p(λ)|` over the eigenvalues of `C`. -/
theorem polyInit_row_opNorm_eq [Nonempty p] (M : Matrix p q ℝ) (ρ : ℝ) (poly : Polynomial ℝ) :
    let C : Matrix p p ℝ := ρ⁻¹ • (M * Mᵀ)
    have hC : C.IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]
      simp [C, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul]
    Matrix.l2OpNorm (1 - C * Polynomial.aeval C poly) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : p ↦ |1 - hC.eigenvalues i * poly.eval (hC.eigenvalues i)|) := by
  intro C hC; exact realOpNorm_one_sub_mul_aeval_eq_sup' hC.isSymm poly

/-- **Full-row-rank polynomially initialized Newton--Schulz**
(`thm:polynomial-NS` (ii), `eq:row-polynomial-residual-rate`):
For any `M : Matrix p q ℝ`, `ρ : ℝ`, and `poly : Polynomial ℝ`, letting `C = ρ⁻¹ • (M * Mᵀ)`,
`X₀ = ρ⁻¹ • (Mᵀ * Polynomial.aeval C poly)`, and `η = ‖1 - C * p(C)‖_2`:
1. `1 - M * nsIter M X₀ k = (1 - M * X₀) ^ (2 ^ k)` and `‖1 - M * nsIter M X₀ k‖_2 = η ^ (2 ^ k)`;
2. If `η < 1`, then `nsIter M X₀ k → M.pinv` in `Matrix q p ℝ` and in Frobenius norm. -/
theorem polyInit_row_convergence (M : Matrix p q ℝ) (ρ : ℝ) (poly : Polynomial ℝ) :
    let C : Matrix p p ℝ := ρ⁻¹ • (M * Mᵀ)
    let X₀ : Matrix q p ℝ := ρ⁻¹ • (Mᵀ * Polynomial.aeval C poly)
    let η : ℝ := Matrix.l2OpNorm (1 - C * Polynomial.aeval C poly)
    (∀ k : ℕ, 1 - M * nsIter M X₀ k = (1 - M * X₀) ^ (2 ^ k) ∧
        Matrix.l2OpNorm (1 - M * nsIter M X₀ k) = η ^ (2 ^ k)) ∧
      (η < 1 → Tendsto (nsIter M X₀) atTop (𝓝 M.pinv) ∧
        Tendsto (fun k ↦ Matrix.matrixFrobNorm (nsIter M X₀ k - M.pinv)) atTop (𝓝 0)) := by
  dsimp only
  classical
  set C : Matrix p p ℝ := ρ⁻¹ • (M * Mᵀ)
  set X₀ : Matrix q p ℝ := ρ⁻¹ • (Mᵀ * Polynomial.aeval C poly)
  set η : ℝ := Matrix.l2OpNorm (1 - C * Polynomial.aeval C poly)
  have hC : C.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr
    (by simp [C, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul])
  have hMX₀ : M * X₀ = C * Polynomial.aeval C poly := by
    simp only [X₀, C, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hX₀_proj : (M.pinv * M) * X₀ = X₀ := by
    have hMt : (M.pinv * M) * Mᵀ = Mᵀ := by
      have hs : (M.pinv * M)ᵀ = M.pinv * M := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.isHermitian_pinv_mul M
      calc (M.pinv * M) * Mᵀ = (M.pinv * M)ᵀ * Mᵀ := by rw [hs]
        _ = (M * M.pinv * M)ᵀ := by rw [← Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Mᵀ := by rw [Matrix.mul_pinv_mul_self]
    simp only [X₀, Matrix.mul_smul, ← Matrix.mul_assoc, hMt]
  have hrate : ∀ k : ℕ, 1 - M * nsIter M X₀ k = (1 - M * X₀) ^ (2 ^ k) ∧
      Matrix.l2OpNorm (1 - M * nsIter M X₀ k) = η ^ (2 ^ k) := fun k ↦
    ⟨one_sub_mul_nsIter M X₀ k, by
      rw [one_sub_mul_nsIter M X₀ k, l2OpNorm_pow_of_isHermitian
        (hMX₀ ▸ isHermitian_one_sub_mul_aeval hC poly) (pow_pos (by decide : 0 < 2) k), hMX₀]⟩
  refine ⟨hrate, fun hη ↦ tendsto_of_l2OpNorm_sub_le_pow (C := Matrix.l2OpNorm M.pinv)
    (Matrix.l2OpNorm_nonneg _) hη fun k ↦ ?_⟩
  rw [show M.pinv - nsIter M X₀ k = M.pinv * (1 - M * nsIter M X₀ k) by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, pinv_mul_nsIter_proj M hX₀_proj k]]
  exact (Matrix.l2OpNorm_mul_le _ _).trans_eq (by rw [(hrate k).2])

/-- **Iteration-count bound (`eq:polynomial-iteration-count`):** If `0 < η < 1`, `0 < ε < 1`, and
`k : ℕ` satisfies `(k : ℝ) ≥ Real.logb 2 (Real.log ε / Real.log η)`, then `η ^ (2 ^ k) ≤ ε`. -/
theorem polyInit_iteration_count_bound {η ε : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) {k : ℕ}
    (hk : Real.logb 2 (Real.log ε / Real.log η) ≤ (k : ℝ)) :
    η ^ (2 ^ k) ≤ ε := by
  have hlogη : Real.log η < 0 := Real.log_neg hη0 hη1
  have hratio_pos : 0 < Real.log ε / Real.log η :=
    div_pos_of_neg_of_neg (Real.log_neg hε0 hε1) hlogη
  have h2k_ge : Real.log ε / Real.log η ≤ ((2 ^ k : ℕ) : ℝ) := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))] at hk
    calc Real.log ε / Real.log η
        = Real.exp (Real.log (Real.log ε / Real.log η)) := (Real.exp_log hratio_pos).symm
      _ ≤ Real.exp (Real.log 2 * (k : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = ((2 ^ k : ℕ) : ℝ) := by
          rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]; norm_cast
  rw [← Real.log_le_log_iff (pow_pos hη0 _) hε0, Real.log_pow]
  exact (div_le_iff_of_neg hlogη).mp h2k_ge

/-- **Ceiling iteration-count bound (`eq:polynomial-iteration-count`):** If `0 < η < 1`,
`0 < ε < 1`, and `k : ℕ` satisfies
`max (0 : ℤ) ⌈Real.logb 2 (Real.log ε / Real.log η)⌉ ≤ (k : ℤ)`, then `η ^ (2 ^ k) ≤ ε`. -/
theorem polyInit_iteration_count_bound_ceil {η ε : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) {k : ℕ}
    (hk : max (0 : ℤ) ⌈Real.logb 2 (Real.log ε / Real.log η)⌉ ≤ (k : ℤ)) :
    η ^ (2 ^ k) ≤ ε := by
  have hk_ceil : ⌈Real.logb 2 (Real.log ε / Real.log η)⌉ ≤ (k : ℤ) :=
    le_trans (le_max_right _ _) hk
  have hk_real : Real.logb 2 (Real.log ε / Real.log η) ≤ (k : ℝ) := by
    exact_mod_cast Int.ceil_le.mp hk_ceil
  exact polyInit_iteration_count_bound hη0 hη1 hε0 hε1 hk_real

end PolyInitConvergence

/-! ### 5. Non-contractive degree-zero LS--Gram counterexample -/
section Counterexample

/-- **Non-contractive degree-zero LS--Gram counterexample (`rem:LS-does-not-guarantee-NS`):**
For the `1001 × 1001` diagonal matrix `B = diag(1, 10⁻², ..., 10⁻²)`, the degree-zero LS--Gram
scaling is `c₀ = 10`, yielding `|1 - 1 * c₀| = 9` and `9 ≤ ‖1 - c₀ • B‖_2` (hence
`1 ≤ ‖1 - c₀ • B‖_2`), so minimizing the Frobenius LS--Gram objective does not guarantee
Newton--Schulz contraction. -/
theorem lsGram_deg_zero_counterexample :
    let B : Matrix (Fin 1001) (Fin 1001) ℝ :=
      Matrix.diagonal (fun i : Fin 1001 ↦ if i = 0 then (1 : ℝ) else 1 / 100)
    B.trace = 11 ∧ (B ^ 2).trace = 11 / 10 ∧
      B.trace / (B ^ 2).trace = 10 ∧
      9 ≤ Matrix.l2OpNorm (1 - (B.trace / (B ^ 2).trace) • B) ∧
      1 ≤ Matrix.l2OpNorm (1 - (B.trace / (B ^ 2).trace) • B) := by
  dsimp only
  let d : Fin 1001 → ℝ := fun i ↦ if i = 0 then (1 : ℝ) else 1 / 100
  set B : Matrix (Fin 1001) (Fin 1001) ℝ := Matrix.diagonal d
  have hsum_const (a b : ℝ) : ∑ i : Fin 1001, (if i = 0 then a else b) = a + 1000 * b := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 1001))]
    simp only [↓reduceIte]
    have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin 1001), (if i = 0 then a else b) =
        ∑ _i ∈ Finset.univ.erase (0 : Fin 1001), b :=
      Finset.sum_congr rfl fun i hi ↦
        ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Finset.ne_of_mem_erase hi)
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; norm_num
  have htr_diag (f : Fin 1001 → ℝ) : (Matrix.diagonal f).trace = ∑ i : Fin 1001, f i := by
    simp [Matrix.trace, Matrix.diag]
  have htrB : B.trace = 11 := by
    rw [show B = Matrix.diagonal d from rfl, htr_diag, hsum_const]; norm_num
  have htrB2 : (B ^ 2).trace = 11 / 10 := by
    have hB2 : B ^ 2 = Matrix.diagonal (fun i : Fin 1001 ↦ d i ^ 2) := by
      rw [sq, show B = Matrix.diagonal d from rfl, Matrix.diagonal_mul_diagonal]
      apply congrArg Matrix.diagonal; funext i; exact (sq (d i)).symm
    have hd2 : ∀ i, d i ^ 2 = if i = 0 then (1 : ℝ) else (1 / 100 : ℝ) ^ 2 := fun i ↦ by
      dsimp only [d]; split_ifs <;> norm_num
    rw [hB2, htr_diag, Finset.sum_congr rfl (fun i _ ↦ hd2 i), hsum_const]; norm_num
  have hc₀ : B.trace / (B ^ 2).trace = 10 := by rw [htrB, htrB2]; norm_num
  have hdiag_res : 1 - (B.trace / (B ^ 2).trace) • B =
      Matrix.diagonal (fun i : Fin 1001 ↦ 1 - 10 * d i) := by
    rw [hc₀]; ext i j; by_cases hij : i = j <;> simp [B, hij]
  have h9 : 9 ≤ Matrix.l2OpNorm (1 - (B.trace / (B ^ 2).trace) • B) := by
    rw [hdiag_res, l2OpNorm_diagonal]
    have h0 := norm_le_pi_norm (fun i : Fin 1001 ↦ 1 - 10 * d i) 0
    simp only [d, ↓reduceIte, mul_one, Real.norm_eq_abs] at h0; linarith
  exact ⟨htrB, htrB2, hc₀, h9, by linarith⟩

end Counterexample

end Papers.arxiv_2607_29270
