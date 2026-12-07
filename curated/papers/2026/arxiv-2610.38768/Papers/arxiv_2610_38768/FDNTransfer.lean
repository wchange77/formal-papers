module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Facundo Franchino, Karolina Prawda,
   "Structured Pruning of Feedback Delay Networks", arXiv:2610.38768 (v1),
   https://arxiv.org/abs/2610.38768. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Feedback Delay Network Transfer Function and Log-Spectral Distance

This module formalizes the $z$-domain transfer function, resolvent invertibility, resolvent
perturbation identity, log-spectral distance (LSD) objective, and channel-relabelling invariance
for single-input, single-output (SISO) feedback delay networks (FDNs) from
*Structured Pruning of Feedback Delay Networks* (Franchino & Prawda, `arXiv:2610.38768v1`).
All results are proved under standard Lean axioms.

## Main definitions

* `Papers.«arxiv-2610.38768».delayMatrix`: diagonal delay operator $\mathbf D_{\mathbf m}(z)$.
* `Papers.«arxiv-2610.38768».attenuationMatrix`: diagonal delay-proportional attenuation
  $\bm\Gamma = \mathrm{diag}(\gamma^{m_1}, \ldots, \gamma^{m_N})$.
* `Papers.«arxiv-2610.38768».fdnLoopMatrix`: feedback loop matrix $\mathbf A\bm\Gamma$.
* `Papers.«arxiv-2610.38768».fdnSystemMatrix`: system pencil
  $\mathbf D_{\mathbf m}(z) - \mathbf A\bm\Gamma$.
* `Papers.«arxiv-2610.38768».fdnResolvent`: resolvent
  $\mathbf R_{\mathbf A}(z) = [\mathbf D_{\mathbf m}(z) - \mathbf A\bm\Gamma]^{-1}$.
* `Papers.«arxiv-2610.38768».fdnTransfer`: SISO transfer function $H(z)$.
* `Papers.«arxiv-2610.38768».fdnFreqResponse`: frequency response $H_{\mathbf A}(\omega)$ at
  $z = e^{j\omega}$.
* `Papers.«arxiv-2610.38768».logSpectralGridFreq`,
  `Papers.«arxiv-2610.38768».logSpectralTerm`,
  `Papers.«arxiv-2610.38768».logSpectralDistance`,
  `Papers.«arxiv-2610.38768».defaultLogSpectralDistance`: log-spectral distance on a uniform
  $K$-bin grid ($K = 512$, offset $\varepsilon = 10^{-30}$).

## Main declarations

* `Papers.«arxiv-2610.38768».attenuationMatrix_one`: lossless attenuation ($\gamma = 1$) gives
  $\bm\Gamma = \mathbf I$.
* `Papers.«arxiv-2610.38768».mem_orthogonalGroup_iff_transpose_mul_self`: characterizes real
  orthogonal feedback matrices by $\mathbf A^\top \mathbf A = \mathbf I$.
* `Papers.«arxiv-2610.38768».isUnit_fdnSystemMatrix_of_norm_eq_one`,
  `Papers.«arxiv-2610.38768».isUnit_fdnSystemMatrix_of_one_lt_norm`: invertibility of
  $\mathbf D_{\mathbf m}(z) - \mathbf A\bm\Gamma$ on the unit circle ($0 \le \gamma < 1$) and on
  the exterior $|z| > 1$ ($0 \le \gamma \le 1$) for orthogonal $\mathbf A$ and $m_i \ge 1$.
* `Papers.«arxiv-2610.38768».fdnFreqResponse_sub_eq`: resolvent perturbation identity for
  $H_{\mathbf S}(\omega) - H_{\mathbf A}(\omega)$.
* `Papers.«arxiv-2610.38768».logSpectralDistance_nonneg`,
  `Papers.«arxiv-2610.38768».logSpectralDistance_self`,
  `Papers.«arxiv-2610.38768».logSpectralDistance_symm`,
  `Papers.«arxiv-2610.38768».logSpectralDistance_triangle`: pseudometric properties of LSD.
* `Papers.«arxiv-2610.38768».fdnTransfer_permConj`,
  `Papers.«arxiv-2610.38768».fdnTransfer_permConj_symm`: invariance of the transfer function under
  simultaneous permutation relabelling of channels, delays, and input/output gains.

## Source correspondence

* Section II-A, eq. `(1)` (`\eqref{eq:fdn_transfer}`): `delayMatrix`, `attenuationMatrix`,
  `fdnLoopMatrix`, `fdnSystemMatrix`, `fdnResolvent`, `fdnTransfer`, `fdnFreqResponse`.
* Section II-A, eq. `(2)` (`\eqref{eq:orthogonal}`): `attenuationMatrix_one`,
  `mem_orthogonalGroup_iff_transpose_mul_self`.
* Section IV, eq. `(10)` (`\eqref{eq:response_difference}`): `fdnResolvent_sub_eq`,
  `fdnTransfer_sub_eq`, `fdnFreqResponse_sub_eq`.
* Section IV, eq. `(11)` (`\eqref{eq:lsd}`): `logSpectralGridFreq`, `logSpectralTerm`,
  `logSpectralDistance`, `defaultLogSpectralDistance`.
* Section V (Export / channel relabelling): `fdnTransfer_permConj`,
  `fdnTransfer_permConj_symm`.

## Formalization notes: None.
-/

@[expose] public section

namespace Papers.arxiv_2610_38768

open scoped Matrix

noncomputable section

section Operators

/-- Diagonal delay matrix $\mathbf D_{\mathbf m}(z) = \mathrm{diag}(z^{m_1}, \ldots, z^{m_N})$
for integer delay lengths `m : Fin N → ℕ` and complex frequency variable `z : ℂ`. -/
def delayMatrix {N : ℕ} (m : Fin N → ℕ) (z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun i ↦ z ^ m i

/-- Definitional unfolding of `delayMatrix`. -/
theorem delayMatrix_def {N : ℕ} (m : Fin N → ℕ) (z : ℂ) :
    delayMatrix m z = Matrix.diagonal fun i ↦ z ^ m i := rfl

/-- Entrywise evaluation of `delayMatrix`. -/
@[simp]
theorem delayMatrix_apply {N : ℕ} (m : Fin N → ℕ) (z : ℂ) (i j : Fin N) :
    delayMatrix m z i j = if i = j then z ^ m i else 0 := by
  simp [delayMatrix_def, Matrix.diagonal_apply]

/-- Action of `delayMatrix` on a complex vector. -/
@[simp]
theorem delayMatrix_mulVec {N : ℕ} (m : Fin N → ℕ) (z : ℂ) (v : Fin N → ℂ) (i : Fin N) :
    (delayMatrix m z *ᵥ v) i = z ^ m i * v i := by
  simp [delayMatrix_def, Matrix.mulVec_diagonal]

/-- Evaluating `delayMatrix` at `z = 1` yields the identity matrix. -/
@[simp]
theorem delayMatrix_one {N : ℕ} (m : Fin N → ℕ) : delayMatrix m 1 = 1 := by
  simp [delayMatrix_def]

/-- Diagonal delay-proportional attenuation matrix
$\bm\Gamma = \mathrm{diag}(\gamma^{m_1}, \ldots, \gamma^{m_N})$. -/
def attenuationMatrix {N : ℕ} (γ : ℝ) (m : Fin N → ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i ↦ γ ^ m i

/-- Definitional unfolding of `attenuationMatrix`. -/
theorem attenuationMatrix_def {N : ℕ} (γ : ℝ) (m : Fin N → ℕ) :
    attenuationMatrix γ m = Matrix.diagonal fun i ↦ γ ^ m i := rfl

/-- Entrywise evaluation of `attenuationMatrix`. -/
@[simp]
theorem attenuationMatrix_apply {N : ℕ} (γ : ℝ) (m : Fin N → ℕ) (i j : Fin N) :
    attenuationMatrix γ m i j = if i = j then γ ^ m i else 0 := by
  simp [attenuationMatrix_def, Matrix.diagonal_apply]

/-- Action of `attenuationMatrix` on a real vector. -/
@[simp]
theorem attenuationMatrix_mulVec {N : ℕ} (γ : ℝ) (m : Fin N → ℕ) (v : Fin N → ℝ) (i : Fin N) :
    (attenuationMatrix γ m *ᵥ v) i = γ ^ m i * v i := by
  simp [attenuationMatrix_def, Matrix.mulVec_diagonal]

/-- Lossless attenuation (`γ = 1`) reduces `attenuationMatrix` to the identity matrix. -/
@[simp]
theorem attenuationMatrix_one {N : ℕ} (m : Fin N → ℕ) : attenuationMatrix 1 m = 1 := by
  simp [attenuationMatrix_def]

/-- `attenuationMatrix` is symmetric. -/
@[simp]
theorem attenuationMatrix_transpose {N : ℕ} (γ : ℝ) (m : Fin N → ℕ) :
    (attenuationMatrix γ m)ᵀ = attenuationMatrix γ m := by
  simp [attenuationMatrix_def]

/-- Feedback loop operator $\mathbf A\bm\Gamma$ combining mixing matrix `A` with delay-proportional
attenuation `attenuationMatrix γ m`. -/
def fdnLoopMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) (m : Fin N → ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  A * attenuationMatrix γ m

/-- Definitional unfolding of `fdnLoopMatrix`. -/
theorem fdnLoopMatrix_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) (m : Fin N → ℕ) :
    fdnLoopMatrix A γ m = A * attenuationMatrix γ m := rfl

/-- In the lossless case `γ = 1`, `fdnLoopMatrix` equals `A`. -/
@[simp]
theorem fdnLoopMatrix_one {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (m : Fin N → ℕ) :
    fdnLoopMatrix A 1 m = A := by
  simp [fdnLoopMatrix_def]

/-- FDN system pencil $\mathbf D_{\mathbf m}(z) - \mathbf A\bm\Gamma$. -/
def fdnSystemMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) (m : Fin N → ℕ) (z : ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  delayMatrix m z - (fdnLoopMatrix A γ m).map Complex.ofReal

/-- Definitional unfolding of `fdnSystemMatrix`. -/
theorem fdnSystemMatrix_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) (m : Fin N → ℕ) (z : ℂ) :
    fdnSystemMatrix A γ m z = delayMatrix m z - (fdnLoopMatrix A γ m).map Complex.ofReal := rfl

/-- Difference of two FDN system matrices sharing delays and attenuation. -/
theorem fdnSystemMatrix_sub_fdnSystemMatrix {N : ℕ} (A S : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    (m : Fin N → ℕ) (z : ℂ) :
    fdnSystemMatrix A γ m z - fdnSystemMatrix S γ m z =
      ((S - A) * attenuationMatrix γ m).map Complex.ofReal := by
  rw [fdnSystemMatrix_def, fdnSystemMatrix_def, fdnLoopMatrix_def, fdnLoopMatrix_def]
  ext i j
  simp [sub_mul]

/-- FDN resolvent
$\mathbf R_{\mathbf A}(z) = [\mathbf D_{\mathbf m}(z) - \mathbf A\bm\Gamma]^{-1}$. -/
def fdnResolvent {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) (m : Fin N → ℕ) (z : ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (fdnSystemMatrix A γ m z)⁻¹

/-- Definitional unfolding of `fdnResolvent`. -/
theorem fdnResolvent_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) (m : Fin N → ℕ) (z : ℂ) :
    fdnResolvent A γ m z = (fdnSystemMatrix A γ m z)⁻¹ := rfl

/-- Right-inverse property of `fdnResolvent` when the system matrix is a unit. -/
theorem fdnSystemMatrix_mul_fdnResolvent {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {γ : ℝ}
    {m : Fin N → ℕ} {z : ℂ} (h : IsUnit (fdnSystemMatrix A γ m z)) :
    fdnSystemMatrix A γ m z * fdnResolvent A γ m z = 1 :=
  Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp h)

/-- Left-inverse property of `fdnResolvent` when the system matrix is a unit. -/
theorem fdnResolvent_mul_fdnSystemMatrix {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {γ : ℝ}
    {m : Fin N → ℕ} {z : ℂ} (h : IsUnit (fdnSystemMatrix A γ m z)) :
    fdnResolvent A γ m z * fdnSystemMatrix A γ m z = 1 :=
  Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp h)

/-- SISO FDN transfer function
$H(z) = \mathbf c^\top [\mathbf D_{\mathbf m}(z) - \mathbf A\bm\Gamma]^{-1} \mathbf b + d$. -/
def fdnTransfer {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) (m : Fin N → ℕ)
    (b c : Fin N → ℝ) (d : ℝ) (z : ℂ) : ℂ :=
  dotProduct (Complex.ofReal ∘ c) (fdnResolvent A γ m z *ᵥ (Complex.ofReal ∘ b)) + (d : ℂ)

/-- Definitional unfolding of `fdnTransfer`. -/
theorem fdnTransfer_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) (m : Fin N → ℕ)
    (b c : Fin N → ℝ) (d : ℝ) (z : ℂ) :
    fdnTransfer A γ m b c d z =
      dotProduct (Complex.ofReal ∘ c) (fdnResolvent A γ m z *ᵥ (Complex.ofReal ∘ b)) + (d : ℂ) :=
  rfl

/-- Simplification of `fdnTransfer` when the direct path gain vanishes (`d = 0`). -/
@[simp]
theorem fdnTransfer_zero_direct {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) (m : Fin N → ℕ)
    (b c : Fin N → ℝ) (z : ℂ) :
    fdnTransfer A γ m b c 0 z =
      dotProduct (Complex.ofReal ∘ c) (fdnResolvent A γ m z *ᵥ (Complex.ofReal ∘ b)) := by
  simp [fdnTransfer_def]

/-- FDN frequency response $H_{\mathbf A}(\omega) = H(e^{j\omega})$ on the unit circle. -/
def fdnFreqResponse {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) (m : Fin N → ℕ)
    (b c : Fin N → ℝ) (d : ℝ) (ω : ℝ) : ℂ :=
  fdnTransfer A γ m b c d (Complex.exp (Complex.I * (ω : ℂ)))

/-- Definitional unfolding of `fdnFreqResponse`. -/
theorem fdnFreqResponse_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) (m : Fin N → ℕ)
    (b c : Fin N → ℝ) (d : ℝ) (ω : ℝ) :
    fdnFreqResponse A γ m b c d ω =
      fdnTransfer A γ m b c d (Complex.exp (Complex.I * (ω : ℂ))) := rfl

/-- A real square matrix belongs to the orthogonal group iff
$\mathbf A^\top \mathbf A = \mathbf I$. -/
theorem mem_orthogonalGroup_iff_transpose_mul_self {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} :
    A ∈ Matrix.orthogonalGroup (Fin N) ℝ ↔ Aᵀ * A = 1 :=
  Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ

end Operators

section ResolventInvertibility

private lemma map_ofReal_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_ofReal_conjTranspose {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    (A.map Complex.ofReal)ᴴ = (Aᵀ).map Complex.ofReal := by
  ext i j
  simp

private lemma re_star_dotProduct_self {N : ℕ} (v : Fin N → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i : Fin N, ‖v i‖ ^ 2 := by
  simp [dotProduct, Complex.re_sum, Complex.conj_mul', ← Complex.ofReal_pow]

/-- Applying the complexification of a real orthogonal matrix preserves Euclidean squared norm. -/
theorem sum_norm_sq_mulVec_of_mem_orthogonalGroup {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin N) ℝ) (v : Fin N → ℂ) :
    ∑ i : Fin N, ‖(A.map Complex.ofReal *ᵥ v) i‖ ^ 2 = ∑ i : Fin N, ‖v i‖ ^ 2 := by
  have hAtA : Aᵀ * A = 1 := mem_orthogonalGroup_iff_transpose_mul_self.mp hA
  have hherm :
      star (A.map Complex.ofReal *ᵥ v) ⬝ᵥ (A.map Complex.ofReal *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      map_ofReal_conjTranspose, ← map_ofReal_mul, hAtA,
      Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one, Matrix.vecMul_one]
  rw [← re_star_dotProduct_self, hherm, re_star_dotProduct_self]

/-- On the unit circle `‖z‖ = 1`, `delayMatrix m z` preserves Euclidean squared norm. -/
theorem sum_norm_sq_delayMatrix_mulVec_of_norm_eq_one {N : ℕ} (m : Fin N → ℕ) {z : ℂ}
    (hz : ‖z‖ = 1) (v : Fin N → ℂ) :
    ∑ i : Fin N, ‖(delayMatrix m z *ᵥ v) i‖ ^ 2 = ∑ i : Fin N, ‖v i‖ ^ 2 := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [delayMatrix_mulVec, norm_mul, norm_pow, hz, one_pow, one_mul]

/-- Outside the unit disk (`1 ≤ ‖z‖`) with positive delays (`1 ≤ m i`), `delayMatrix m z` scales
Euclidean squared norm by at least `‖z‖ ^ 2`. -/
theorem norm_sq_mul_sum_le_sum_norm_sq_delayMatrix_mulVec {N : ℕ} {m : Fin N → ℕ}
    (hm : ∀ i, 1 ≤ m i) {z : ℂ} (hz : 1 ≤ ‖z‖) (v : Fin N → ℂ) :
    ‖z‖ ^ 2 * ∑ i : Fin N, ‖v i‖ ^ 2 ≤ ∑ i : Fin N, ‖(delayMatrix m z *ᵥ v) i‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [delayMatrix_mulVec, norm_mul, norm_pow, mul_pow]
  have hpow : ‖z‖ ≤ ‖z‖ ^ m i := by simpa using pow_le_pow_right₀ hz (hm i)
  exact mul_le_mul_of_nonneg_right (by gcongr) (sq_nonneg _)

/-- For `0 ≤ γ ≤ 1` and `1 ≤ m i`, `attenuationMatrix γ m` contracts Euclidean squared norm by at
most `γ ^ 2`. -/
theorem sum_norm_sq_attenuationMatrix_mulVec_le {N : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {m : Fin N → ℕ} (hm : ∀ i, 1 ≤ m i) (v : Fin N → ℂ) :
    ∑ i : Fin N, ‖((attenuationMatrix γ m).map Complex.ofReal *ᵥ v) i‖ ^ 2 ≤
      γ ^ 2 * ∑ i : Fin N, ‖v i‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hentry :
      ((attenuationMatrix γ m).map Complex.ofReal *ᵥ v) i = ((γ ^ m i : ℝ) : ℂ) * v i := by
    simp [attenuationMatrix_def, Matrix.mulVec_diagonal]
  rw [hentry, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hγ0 _), mul_pow]
  have hpow : γ ^ m i ≤ γ := by simpa using pow_le_pow_of_le_one hγ0 hγ1 (hm i)
  exact mul_le_mul_of_nonneg_right (by gcongr) (sq_nonneg _)

private lemma eq_zero_of_sum_norm_sq_eq_zero {N : ℕ} {v : Fin N → ℂ}
    (hv : ∑ i : Fin N, ‖v i‖ ^ 2 = 0) : v = 0 := by
  funext i
  have hi : ‖v i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hv i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)

/-- Kernel triviality of `fdnSystemMatrix` on the unit circle for orthogonal `A`, `0 ≤ γ < 1`,
and `1 ≤ m i`. -/
theorem fdnSystemMatrix_mulVec_eq_zero_imp_of_norm_eq_one {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A ∈ Matrix.orthogonalGroup (Fin N) ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {m : Fin N → ℕ} (hm : ∀ i, 1 ≤ m i)
    {z : ℂ} (hz : ‖z‖ = 1) {v : Fin N → ℂ} (hv : fdnSystemMatrix A γ m z *ᵥ v = 0) :
    v = 0 := by
  have heq : delayMatrix m z *ᵥ v =
      A.map Complex.ofReal *ᵥ ((attenuationMatrix γ m).map Complex.ofReal *ᵥ v) := by
    have hsub : delayMatrix m z *ᵥ v - (fdnLoopMatrix A γ m).map Complex.ofReal *ᵥ v = 0 := by
      simpa [fdnSystemMatrix_def, Matrix.sub_mulVec] using hv
    rw [sub_eq_zero.mp hsub, fdnLoopMatrix_def, map_ofReal_mul, Matrix.mulVec_mulVec]
  have hnorm : ∑ i : Fin N, ‖v i‖ ^ 2 ≤ γ ^ 2 * ∑ i : Fin N, ‖v i‖ ^ 2 := by
    calc
      ∑ i : Fin N, ‖v i‖ ^ 2 = ∑ i : Fin N, ‖(delayMatrix m z *ᵥ v) i‖ ^ 2 :=
        (sum_norm_sq_delayMatrix_mulVec_of_norm_eq_one m hz v).symm
      _ = ∑ i : Fin N,
            ‖(A.map Complex.ofReal *ᵥ
              ((attenuationMatrix γ m).map Complex.ofReal *ᵥ v)) i‖ ^ 2 := by
        rw [heq]
      _ = ∑ i : Fin N, ‖((attenuationMatrix γ m).map Complex.ofReal *ᵥ v) i‖ ^ 2 :=
        sum_norm_sq_mulVec_of_mem_orthogonalGroup hA _
      _ ≤ γ ^ 2 * ∑ i : Fin N, ‖v i‖ ^ 2 :=
        sum_norm_sq_attenuationMatrix_mulVec_le hγ0 hγ1.le hm v
  have hsum_nonneg : 0 ≤ ∑ i : Fin N, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hfac : 0 < 1 - γ ^ 2 := by nlinarith
  have hsum_le : ∑ i : Fin N, ‖v i‖ ^ 2 ≤ 0 := by nlinarith
  exact eq_zero_of_sum_norm_sq_eq_zero (le_antisymm hsum_le hsum_nonneg)

/-- On the unit circle `‖z‖ = 1`, `fdnSystemMatrix A γ m z` is invertible whenever `A` is
orthogonal, `0 ≤ γ < 1`, and every delay length satisfies `1 ≤ m i`. -/
theorem isUnit_fdnSystemMatrix_of_norm_eq_one {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A ∈ Matrix.orthogonalGroup (Fin N) ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {m : Fin N → ℕ} (hm : ∀ i, 1 ≤ m i)
    {z : ℂ} (hz : ‖z‖ = 1) :
    IsUnit (fdnSystemMatrix A γ m z) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  rcases (Matrix.exists_mulVec_eq_zero_iff (M := fdnSystemMatrix A γ m z)).mpr hdet with
    ⟨v, hv_ne, hv_zero⟩
  exact hv_ne (fdnSystemMatrix_mulVec_eq_zero_imp_of_norm_eq_one hA hγ0 hγ1 hm hz hv_zero)

/-- Determinant unitness on the unit circle `‖z‖ = 1`. -/
theorem isUnit_det_fdnSystemMatrix_of_norm_eq_one {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A ∈ Matrix.orthogonalGroup (Fin N) ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {m : Fin N → ℕ} (hm : ∀ i, 1 ≤ m i)
    {z : ℂ} (hz : ‖z‖ = 1) :
    IsUnit (fdnSystemMatrix A γ m z).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_fdnSystemMatrix_of_norm_eq_one hA hγ0 hγ1 hm hz)

/-- Invertibility of `fdnSystemMatrix` at any frequency point $z = e^{j\omega}$. -/
theorem isUnit_fdnSystemMatrix_exp {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A ∈ Matrix.orthogonalGroup (Fin N) ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {m : Fin N → ℕ} (hm : ∀ i, 1 ≤ m i) (ω : ℝ) :
    IsUnit (fdnSystemMatrix A γ m (Complex.exp (Complex.I * (ω : ℂ)))) :=
  isUnit_fdnSystemMatrix_of_norm_eq_one hA hγ0 hγ1 hm (Complex.norm_exp_I_mul_ofReal ω)

/-- Kernel triviality of `fdnSystemMatrix` outside the closed unit disk (`1 < ‖z‖`) for
orthogonal `A`, `0 ≤ γ ≤ 1`, and `1 ≤ m i`. -/
theorem fdnSystemMatrix_mulVec_eq_zero_imp_of_one_lt_norm {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A ∈ Matrix.orthogonalGroup (Fin N) ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {m : Fin N → ℕ} (hm : ∀ i, 1 ≤ m i)
    {z : ℂ} (hz : 1 < ‖z‖) {v : Fin N → ℂ} (hv : fdnSystemMatrix A γ m z *ᵥ v = 0) :
    v = 0 := by
  have heq : delayMatrix m z *ᵥ v =
      A.map Complex.ofReal *ᵥ ((attenuationMatrix γ m).map Complex.ofReal *ᵥ v) := by
    have hsub : delayMatrix m z *ᵥ v - (fdnLoopMatrix A γ m).map Complex.ofReal *ᵥ v = 0 := by
      simpa [fdnSystemMatrix_def, Matrix.sub_mulVec] using hv
    rw [sub_eq_zero.mp hsub, fdnLoopMatrix_def, map_ofReal_mul, Matrix.mulVec_mulVec]
  have hsum_nonneg : 0 ≤ ∑ i : Fin N, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hγ_sq : γ ^ 2 ≤ 1 := by nlinarith
  have hnorm : ‖z‖ ^ 2 * ∑ i : Fin N, ‖v i‖ ^ 2 ≤ ∑ i : Fin N, ‖v i‖ ^ 2 := by
    calc
      ‖z‖ ^ 2 * ∑ i : Fin N, ‖v i‖ ^ 2 ≤ ∑ i : Fin N, ‖(delayMatrix m z *ᵥ v) i‖ ^ 2 :=
        norm_sq_mul_sum_le_sum_norm_sq_delayMatrix_mulVec hm hz.le v
      _ = ∑ i : Fin N,
            ‖(A.map Complex.ofReal *ᵥ
              ((attenuationMatrix γ m).map Complex.ofReal *ᵥ v)) i‖ ^ 2 := by
        rw [heq]
      _ = ∑ i : Fin N, ‖((attenuationMatrix γ m).map Complex.ofReal *ᵥ v) i‖ ^ 2 :=
        sum_norm_sq_mulVec_of_mem_orthogonalGroup hA _
      _ ≤ γ ^ 2 * ∑ i : Fin N, ‖v i‖ ^ 2 :=
        sum_norm_sq_attenuationMatrix_mulVec_le hγ0 hγ1 hm v
      _ ≤ 1 * ∑ i : Fin N, ‖v i‖ ^ 2 := mul_le_mul_of_nonneg_right hγ_sq hsum_nonneg
      _ = ∑ i : Fin N, ‖v i‖ ^ 2 := one_mul _
  have hfac : 0 < ‖z‖ ^ 2 - 1 := by nlinarith
  have hsum_le : ∑ i : Fin N, ‖v i‖ ^ 2 ≤ 0 := by nlinarith
  exact eq_zero_of_sum_norm_sq_eq_zero (le_antisymm hsum_le hsum_nonneg)

/-- In the causal exterior `1 < ‖z‖`, `fdnSystemMatrix A γ m z` is invertible whenever `A` is
orthogonal, `0 ≤ γ ≤ 1`, and `1 ≤ m i`. -/
theorem isUnit_fdnSystemMatrix_of_one_lt_norm {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A ∈ Matrix.orthogonalGroup (Fin N) ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {m : Fin N → ℕ} (hm : ∀ i, 1 ≤ m i)
    {z : ℂ} (hz : 1 < ‖z‖) :
    IsUnit (fdnSystemMatrix A γ m z) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  rcases (Matrix.exists_mulVec_eq_zero_iff (M := fdnSystemMatrix A γ m z)).mpr hdet with
    ⟨v, hv_ne, hv_zero⟩
  exact hv_ne (fdnSystemMatrix_mulVec_eq_zero_imp_of_one_lt_norm hA hγ0 hγ1 hm hz hv_zero)

/-- Determinant unitness in the causal exterior `1 < ‖z‖`. -/
theorem isUnit_det_fdnSystemMatrix_of_one_lt_norm {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A ∈ Matrix.orthogonalGroup (Fin N) ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {m : Fin N → ℕ} (hm : ∀ i, 1 ≤ m i)
    {z : ℂ} (hz : 1 < ‖z‖) :
    IsUnit (fdnSystemMatrix A γ m z).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_fdnSystemMatrix_of_one_lt_norm hA hγ0 hγ1 hm hz)

end ResolventInvertibility

section PerturbationIdentity

/-- Resolvent perturbation identity
$\mathbf R_{\mathbf S}(z) - \mathbf R_{\mathbf A}(z) =
\mathbf R_{\mathbf S}(z)(\mathbf S - \mathbf A)\bm\Gamma\mathbf R_{\mathbf A}(z)$. -/
theorem fdnResolvent_sub_eq {N : ℕ} {A S : Matrix (Fin N) (Fin N) ℝ} {γ : ℝ} {m : Fin N → ℕ}
    {z : ℂ} (hS : IsUnit (fdnSystemMatrix S γ m z)) (hA : IsUnit (fdnSystemMatrix A γ m z)) :
    fdnResolvent S γ m z - fdnResolvent A γ m z =
      fdnResolvent S γ m z * ((S - A) * attenuationMatrix γ m).map Complex.ofReal *
        fdnResolvent A γ m z := by
  rw [fdnResolvent_def, fdnResolvent_def, Matrix.inv_sub_inv (iff_of_true hS hA),
    fdnSystemMatrix_sub_fdnSystemMatrix]

/-- Transfer-function perturbation identity for two FDNs sharing delays, gains, and attenuation. -/
theorem fdnTransfer_sub_eq {N : ℕ} {A S : Matrix (Fin N) (Fin N) ℝ} {γ : ℝ} {m : Fin N → ℕ}
    (b c : Fin N → ℝ) (d : ℝ) {z : ℂ} (hS : IsUnit (fdnSystemMatrix S γ m z))
    (hA : IsUnit (fdnSystemMatrix A γ m z)) :
    fdnTransfer S γ m b c d z - fdnTransfer A γ m b c d z =
      dotProduct (Complex.ofReal ∘ c)
        ((fdnResolvent S γ m z * ((S - A) * attenuationMatrix γ m).map Complex.ofReal *
          fdnResolvent A γ m z) *ᵥ (Complex.ofReal ∘ b)) := by
  rw [fdnTransfer_def, fdnTransfer_def, add_sub_add_right_eq_sub, ← dotProduct_sub,
    ← Matrix.sub_mulVec, fdnResolvent_sub_eq hS hA]

/-- Frequency-response perturbation identity
$H_{\mathbf S}(\omega) - H_{\mathbf A}(\omega) =
\mathbf c^\top \mathbf R_{\mathbf S}(e^{j\omega})(\mathbf S - \mathbf A)\bm\Gamma
\mathbf R_{\mathbf A}(e^{j\omega})\mathbf b$ for zero direct gain (`d = 0`). -/
theorem fdnFreqResponse_sub_eq {N : ℕ} {A S : Matrix (Fin N) (Fin N) ℝ} {γ : ℝ} {m : Fin N → ℕ}
    (b c : Fin N → ℝ) (ω : ℝ)
    (hS : IsUnit (fdnSystemMatrix S γ m (Complex.exp (Complex.I * (ω : ℂ)))))
    (hA : IsUnit (fdnSystemMatrix A γ m (Complex.exp (Complex.I * (ω : ℂ))))) :
    fdnFreqResponse S γ m b c 0 ω - fdnFreqResponse A γ m b c 0 ω =
      dotProduct (Complex.ofReal ∘ c)
        ((fdnResolvent S γ m (Complex.exp (Complex.I * (ω : ℂ))) *
            ((S - A) * attenuationMatrix γ m).map Complex.ofReal *
            fdnResolvent A γ m (Complex.exp (Complex.I * (ω : ℂ)))) *ᵥ
          (Complex.ofReal ∘ b)) := by
  simpa [fdnFreqResponse_def] using fdnTransfer_sub_eq b c 0 hS hA

/-- Frequency-response perturbation identity specialized to orthogonal matrices `A, S` with
`0 ≤ γ < 1` and `1 ≤ m i`. -/
theorem fdnFreqResponse_sub_eq_of_mem_orthogonalGroup {N : ℕ}
    {A S : Matrix (Fin N) (Fin N) ℝ} (hA : A ∈ Matrix.orthogonalGroup (Fin N) ℝ)
    (hS : S ∈ Matrix.orthogonalGroup (Fin N) ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {m : Fin N → ℕ} (hm : ∀ i, 1 ≤ m i) (b c : Fin N → ℝ) (ω : ℝ) :
    fdnFreqResponse S γ m b c 0 ω - fdnFreqResponse A γ m b c 0 ω =
      dotProduct (Complex.ofReal ∘ c)
        ((fdnResolvent S γ m (Complex.exp (Complex.I * (ω : ℂ))) *
            ((S - A) * attenuationMatrix γ m).map Complex.ofReal *
            fdnResolvent A γ m (Complex.exp (Complex.I * (ω : ℂ)))) *ᵥ
          (Complex.ofReal ∘ b)) :=
  fdnFreqResponse_sub_eq b c ω
    (isUnit_fdnSystemMatrix_exp hS hγ0 hγ1 hm ω)
    (isUnit_fdnSystemMatrix_exp hA hγ0 hγ1 hm ω)

end PerturbationIdentity

section LogSpectralDistance

/-- Uniform frequency grid point $\omega_k = \pi k / K$ (`0 ≤ k < K`). -/
def logSpectralGridFreq (K : ℕ) (k : Fin K) : ℝ :=
  Real.pi * (k.1 : ℝ) / (K : ℝ)

/-- Definitional unfolding of `logSpectralGridFreq`. -/
theorem logSpectralGridFreq_def (K : ℕ) (k : Fin K) :
    logSpectralGridFreq K k = Real.pi * (k.1 : ℝ) / (K : ℝ) := rfl

/-- Every grid frequency is non-negative. -/
theorem logSpectralGridFreq_nonneg (K : ℕ) (k : Fin K) : 0 ≤ logSpectralGridFreq K k := by
  rw [logSpectralGridFreq_def]
  positivity

/-- For positive `K`, every grid frequency lies strictly below `π`. -/
theorem logSpectralGridFreq_lt_pi {K : ℕ} (hK : 0 < K) (k : Fin K) :
    logSpectralGridFreq K k < Real.pi := by
  rw [logSpectralGridFreq_def, div_lt_iff₀ (Nat.cast_pos.mpr hK)]
  have hk : (k.1 : ℝ) < (K : ℝ) := Nat.cast_lt.mpr k.2
  nlinarith [Real.pi_pos]

/-- Binwise log-magnitude ratio $20 \log_{10}((|H_A| + \varepsilon) / (|H_S| + \varepsilon))$ in
decibels with stability offset `ε`. -/
def logSpectralTerm (H_A H_S : ℂ) (ε : ℝ) : ℝ :=
  20 * Real.logb 10 ((‖H_A‖ + ε) / (‖H_S‖ + ε))

/-- Definitional unfolding of `logSpectralTerm`. -/
theorem logSpectralTerm_def (H_A H_S : ℂ) (ε : ℝ) :
    logSpectralTerm H_A H_S ε = 20 * Real.logb 10 ((‖H_A‖ + ε) / (‖H_S‖ + ε)) := rfl

/-- Comparing a response with itself yields zero log-spectral term. -/
@[simp]
theorem logSpectralTerm_self (H : ℂ) (ε : ℝ) : logSpectralTerm H H ε = 0 := by
  rw [logSpectralTerm_def]
  by_cases h0 : ‖H‖ + ε = 0
  · simp [h0]
  · rw [div_self h0, Real.logb_one, mul_zero]

/-- Antisymmetry of `logSpectralTerm` when `0 < ε`. -/
theorem logSpectralTerm_symm {H_A H_S : ℂ} {ε : ℝ} (hε : 0 < ε) :
    logSpectralTerm H_A H_S ε = -logSpectralTerm H_S H_A ε := by
  have hA : ‖H_A‖ + ε ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (norm_nonneg _) hε)
  have hS : ‖H_S‖ + ε ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (norm_nonneg _) hε)
  rw [logSpectralTerm_def, logSpectralTerm_def, Real.logb_div hA hS, Real.logb_div hS hA]
  ring

/-- Additivity (cocycle property) of `logSpectralTerm` across three responses when `0 < ε`. -/
theorem logSpectralTerm_add {H_A H_B H_C : ℂ} {ε : ℝ} (hε : 0 < ε) :
    logSpectralTerm H_A H_C ε = logSpectralTerm H_A H_B ε + logSpectralTerm H_B H_C ε := by
  have hA : ‖H_A‖ + ε ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (norm_nonneg _) hε)
  have hB : ‖H_B‖ + ε ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (norm_nonneg _) hε)
  have hC : ‖H_C‖ + ε ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (norm_nonneg _) hε)
  rw [logSpectralTerm_def, logSpectralTerm_def, logSpectralTerm_def,
    Real.logb_div hA hC, Real.logb_div hA hB, Real.logb_div hB hC]
  ring

/-- Log-spectral distance (LSD) in dB between FDNs with feedback matrices `A` and `S` evaluated on
the uniform `K`-point frequency grid with offset `ε` and zero direct gain (`d = 0`). -/
def logSpectralDistance {N : ℕ} (A S : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) (m : Fin N → ℕ)
    (b c : Fin N → ℝ) (K : ℕ) (ε : ℝ) : ℝ :=
  Real.sqrt ((1 / (K : ℝ)) *
    ∑ k : Fin K,
      (logSpectralTerm
        (fdnFreqResponse A γ m b c 0 (logSpectralGridFreq K k))
        (fdnFreqResponse S γ m b c 0 (logSpectralGridFreq K k)) ε) ^ 2)

/-- Definitional unfolding of `logSpectralDistance`. -/
theorem logSpectralDistance_def {N : ℕ} (A S : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    (m : Fin N → ℕ) (b c : Fin N → ℝ) (K : ℕ) (ε : ℝ) :
    logSpectralDistance A S γ m b c K ε =
      Real.sqrt ((1 / (K : ℝ)) *
        ∑ k : Fin K,
          (logSpectralTerm
            (fdnFreqResponse A γ m b c 0 (logSpectralGridFreq K k))
            (fdnFreqResponse S γ m b c 0 (logSpectralGridFreq K k)) ε) ^ 2) :=
  rfl

/-- Default evaluation protocol for LSD using `K = 512` bins and offset `ε = 10 ^ (-30 : ℤ)`. -/
def defaultLogSpectralDistance {N : ℕ} (A S : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    (m : Fin N → ℕ) (b c : Fin N → ℝ) : ℝ :=
  logSpectralDistance A S γ m b c 512 ((10 : ℝ) ^ (-30 : ℤ))

/-- Definitional unfolding of `defaultLogSpectralDistance`. -/
theorem defaultLogSpectralDistance_def {N : ℕ} (A S : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    (m : Fin N → ℕ) (b c : Fin N → ℝ) :
    defaultLogSpectralDistance A S γ m b c =
      logSpectralDistance A S γ m b c 512 ((10 : ℝ) ^ (-30 : ℤ)) :=
  rfl

/-- Non-negativity of `logSpectralDistance`. -/
theorem logSpectralDistance_nonneg {N : ℕ} (A S : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    (m : Fin N → ℕ) (b c : Fin N → ℝ) (K : ℕ) (ε : ℝ) :
    0 ≤ logSpectralDistance A S γ m b c K ε :=
  Real.sqrt_nonneg _

/-- Identity of indiscernibles (reflexivity) for `logSpectralDistance`. -/
@[simp]
theorem logSpectralDistance_self {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    (m : Fin N → ℕ) (b c : Fin N → ℝ) (K : ℕ) (ε : ℝ) :
    logSpectralDistance A A γ m b c K ε = 0 := by
  simp [logSpectralDistance_def]

/-- Symmetry of `logSpectralDistance` for positive offset `0 < ε`. -/
theorem logSpectralDistance_symm {N : ℕ} (A S : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    (m : Fin N → ℕ) (b c : Fin N → ℝ) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    logSpectralDistance A S γ m b c K ε = logSpectralDistance S A γ m b c K ε := by
  rw [logSpectralDistance_def, logSpectralDistance_def]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [logSpectralTerm_symm hε, neg_sq]

private lemma sqrt_sum_add_sq_le {K : ℕ} (u v : Fin K → ℝ) :
    Real.sqrt (∑ k : Fin K, (u k + v k) ^ 2) ≤
      Real.sqrt (∑ k : Fin K, u k ^ 2) + Real.sqrt (∑ k : Fin K, v k ^ 2) := by
  set U : ℝ := ∑ k : Fin K, u k ^ 2
  set V : ℝ := ∑ k : Fin K, v k ^ 2
  have hU : 0 ≤ U := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hcs : ∑ k : Fin K, u k * v k ≤ Real.sqrt U * Real.sqrt V := by
    by_cases hdot : ∑ k : Fin K, u k * v k ≤ 0
    · exact hdot.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · push Not at hdot
      have hsq : (∑ k : Fin K, u k * v k) ^ 2 ≤ (Real.sqrt U * Real.sqrt V) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hU, Real.sq_sqrt hV]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
      nlinarith [mul_nonneg (Real.sqrt_nonneg U) (Real.sqrt_nonneg V)]
  have hexp : ∑ k : Fin K, (u k + v k) ^ 2 = U + 2 * (∑ k : Fin K, u k * v k) + V := by
    dsimp only [U, V]
    simp only [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, add_sq, Real.sq_sqrt hU, Real.sq_sqrt hV]
  linarith

/-- Triangle inequality for `logSpectralDistance` for positive offset `0 < ε`. -/
theorem logSpectralDistance_triangle {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    (m : Fin N → ℕ) (b c : Fin N → ℝ) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    logSpectralDistance A C γ m b c K ε ≤
      logSpectralDistance A B γ m b c K ε + logSpectralDistance B C γ m b c K ε := by
  let u : Fin K → ℝ := fun k ↦
    logSpectralTerm
      (fdnFreqResponse A γ m b c 0 (logSpectralGridFreq K k))
      (fdnFreqResponse B γ m b c 0 (logSpectralGridFreq K k)) ε
  let v : Fin K → ℝ := fun k ↦
    logSpectralTerm
      (fdnFreqResponse B γ m b c 0 (logSpectralGridFreq K k))
      (fdnFreqResponse C γ m b c 0 (logSpectralGridFreq K k)) ε
  have hsum :
      ∑ k : Fin K,
        (logSpectralTerm
          (fdnFreqResponse A γ m b c 0 (logSpectralGridFreq K k))
          (fdnFreqResponse C γ m b c 0 (logSpectralGridFreq K k)) ε) ^ 2 =
      ∑ k : Fin K, (u k + v k) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [logSpectralTerm_add hε]
  have hα : 0 ≤ 1 / (K : ℝ) := by positivity
  rw [logSpectralDistance_def, logSpectralDistance_def, logSpectralDistance_def, hsum,
    Real.sqrt_mul hα, Real.sqrt_mul hα, Real.sqrt_mul hα, ← mul_add]
  exact mul_le_mul_of_nonneg_left (sqrt_sum_add_sq_le u v) (Real.sqrt_nonneg _)

end LogSpectralDistance

section ChannelRelabelling

private lemma permMatrix_mul_transpose_self {N : ℕ} (R : Type*) [CommRing R]
    (σ : Equiv.Perm (Fin N)) :
    σ.permMatrix R * (σ.permMatrix R)ᵀ = 1 := by
  have hinv : σ⁻¹ * σ = 1 := by ext x; simp
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, hinv, Matrix.permMatrix_one]

private lemma permMatrix_transpose_mul_self {N : ℕ} (R : Type*) [CommRing R]
    (σ : Equiv.Perm (Fin N)) :
    (σ.permMatrix R)ᵀ * σ.permMatrix R = 1 := by
  have hinv : σ * σ⁻¹ = 1 := by ext x; simp
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, hinv, Matrix.permMatrix_one]

private lemma map_ofReal_permMatrix {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (σ.permMatrix ℝ).map Complex.ofReal = σ.permMatrix ℂ := by
  ext i j
  simp only [Matrix.map_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  split_ifs <;> simp

private lemma map_ofReal_permMatrix_transpose {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    ((σ.permMatrix ℝ)ᵀ).map Complex.ofReal = (σ.permMatrix ℂ)ᵀ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.transpose_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  split_ifs <;> simp

/-- Conjugating a matrix by `(σ.permMatrix R)ᵀ` on the left and `σ.permMatrix R` on the right
permutes both indices by `σ.symm`. -/
theorem permMatrix_transpose_mul_mul_permMatrix {N : ℕ} {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin N)) (M : Matrix (Fin N) (Fin N) R) (i j : Fin N) :
    ((σ.permMatrix R)ᵀ * M * σ.permMatrix R) i j = M (σ.symm i) (σ.symm j) := by
  rw [Matrix.transpose_permMatrix, Equiv.Perm.permMatrix, Equiv.Perm.permMatrix,
    Matrix.mul_apply]
  simp only [Matrix.mul_apply, PEquiv.toMatrix_apply, Equiv.Perm.inv_def]
  rw [Finset.sum_eq_single (σ.symm j)]
  · simp
  · intro x _ hne
    have hneq : σ x ≠ j := fun h ↦ hne (σ.injective (h.trans (Equiv.apply_symm_apply σ j).symm))
    simp [hneq]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma permMatrix_mul_mul_permMatrix_transpose {N : ℕ} {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin N)) (M : Matrix (Fin N) (Fin N) R) (i j : Fin N) :
    (σ.permMatrix R * M * (σ.permMatrix R)ᵀ) i j = M (σ i) (σ j) := by
  have h := permMatrix_transpose_mul_mul_permMatrix σ.symm M i j
  have hinv1 : (Equiv.Perm.permMatrix R σ.symm)ᵀ = σ.permMatrix R := by
    rw [Matrix.transpose_permMatrix, ← Equiv.Perm.inv_def, inv_inv]
  have hinv2 : Equiv.Perm.permMatrix R σ.symm = (σ.permMatrix R)ᵀ := by
    rw [Matrix.transpose_permMatrix, Equiv.Perm.inv_def]
  rw [hinv1, hinv2] at h
  exact h

private lemma permMatrix_transpose_mul_inv_mul_permMatrix {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (M : Matrix (Fin N) (Fin N) ℂ) :
    ((σ.permMatrix ℂ)ᵀ * M * σ.permMatrix ℂ)⁻¹ =
      (σ.permMatrix ℂ)ᵀ * M⁻¹ * σ.permMatrix ℂ := by
  have hP : (σ.permMatrix ℂ)⁻¹ = (σ.permMatrix ℂ)ᵀ :=
    Matrix.inv_eq_right_inv (permMatrix_mul_transpose_self ℂ σ)
  have hPt : ((σ.permMatrix ℂ)ᵀ)⁻¹ = σ.permMatrix ℂ :=
    Matrix.inv_eq_right_inv (permMatrix_transpose_mul_self ℂ σ)
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hP, hPt, Matrix.mul_assoc]

/-- Conjugating `attenuationMatrix γ m` by `(σ.permMatrix ℝ)ᵀ · (σ.permMatrix ℝ)` relabels the
delays by `σ.symm`. -/
theorem attenuationMatrix_permConj {N : ℕ} (γ : ℝ) (m : Fin N → ℕ) (σ : Equiv.Perm (Fin N)) :
    attenuationMatrix γ (m ∘ σ.symm) =
      (σ.permMatrix ℝ)ᵀ * attenuationMatrix γ m * σ.permMatrix ℝ := by
  ext i j
  rw [permMatrix_transpose_mul_mul_permMatrix]
  simp [attenuationMatrix_apply]

/-- Conjugating `attenuationMatrix γ m` by `(σ.permMatrix ℝ) · (σ.permMatrix ℝ)ᵀ` relabels the
delays by `σ`. -/
theorem attenuationMatrix_permConj_symm {N : ℕ} (γ : ℝ) (m : Fin N → ℕ) (σ : Equiv.Perm (Fin N)) :
    attenuationMatrix γ (m ∘ σ) =
      σ.permMatrix ℝ * attenuationMatrix γ m * (σ.permMatrix ℝ)ᵀ := by
  ext i j
  rw [permMatrix_mul_mul_permMatrix_transpose]
  simp [attenuationMatrix_apply]

/-- Conjugating `delayMatrix m z` by `((σ.permMatrix ℝ)ᵀ).map Complex.ofReal` and
`(σ.permMatrix ℝ).map Complex.ofReal` relabels the delays by `σ.symm`. -/
theorem delayMatrix_permConj {N : ℕ} (m : Fin N → ℕ) (z : ℂ) (σ : Equiv.Perm (Fin N)) :
    delayMatrix (m ∘ σ.symm) z =
      ((σ.permMatrix ℝ)ᵀ).map Complex.ofReal * delayMatrix m z *
        (σ.permMatrix ℝ).map Complex.ofReal := by
  rw [map_ofReal_permMatrix, map_ofReal_permMatrix_transpose]
  ext i j
  rw [permMatrix_transpose_mul_mul_permMatrix]
  simp [delayMatrix_apply]

/-- Conjugating `delayMatrix m z` by `(σ.permMatrix ℝ).map Complex.ofReal` and
`((σ.permMatrix ℝ)ᵀ).map Complex.ofReal` relabels the delays by `σ`. -/
theorem delayMatrix_permConj_symm {N : ℕ} (m : Fin N → ℕ) (z : ℂ) (σ : Equiv.Perm (Fin N)) :
    delayMatrix (m ∘ σ) z =
      (σ.permMatrix ℝ).map Complex.ofReal * delayMatrix m z *
        ((σ.permMatrix ℝ)ᵀ).map Complex.ofReal := by
  rw [map_ofReal_permMatrix, map_ofReal_permMatrix_transpose]
  ext i j
  rw [permMatrix_mul_mul_permMatrix_transpose]
  simp [delayMatrix_apply]

/-- Conjugation law for `fdnSystemMatrix` under channel relabelling by `P = σ.permMatrix ℝ`. -/
theorem fdnSystemMatrix_permConj {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) (m : Fin N → ℕ)
    (z : ℂ) (σ : Equiv.Perm (Fin N)) :
    let P := σ.permMatrix ℝ
    fdnSystemMatrix (Pᵀ * A * P) γ (m ∘ σ.symm) z =
      (Pᵀ).map Complex.ofReal * fdnSystemMatrix A γ m z * P.map Complex.ofReal := by
  intro P
  have hPPt : P * Pᵀ = 1 := permMatrix_mul_transpose_self ℝ σ
  have hloop :
      (Pᵀ * A * P) * attenuationMatrix γ (m ∘ σ.symm) =
        Pᵀ * (A * attenuationMatrix γ m) * P := by
    rw [attenuationMatrix_permConj]
    calc
      (Pᵀ * A * P) * (Pᵀ * attenuationMatrix γ m * P) =
          Pᵀ * A * (P * Pᵀ) * attenuationMatrix γ m * P := by
        simp only [Matrix.mul_assoc]
      _ = Pᵀ * (A * attenuationMatrix γ m) * P := by
        rw [hPPt, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
  rw [fdnSystemMatrix_def, fdnSystemMatrix_def, fdnLoopMatrix_def, fdnLoopMatrix_def,
    delayMatrix_permConj, hloop, map_ofReal_mul, map_ofReal_mul, Matrix.mul_sub, Matrix.sub_mul]

/-- Conjugation law for `fdnResolvent` under channel relabelling by `P = σ.permMatrix ℝ`. -/
theorem fdnResolvent_permConj {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) (m : Fin N → ℕ)
    (z : ℂ) (σ : Equiv.Perm (Fin N)) :
    let P := σ.permMatrix ℝ
    fdnResolvent (Pᵀ * A * P) γ (m ∘ σ.symm) z =
      (Pᵀ).map Complex.ofReal * fdnResolvent A γ m z * P.map Complex.ofReal := by
  intro P
  rw [fdnResolvent_def, fdnResolvent_def, fdnSystemMatrix_permConj, map_ofReal_permMatrix,
    map_ofReal_permMatrix_transpose, permMatrix_transpose_mul_inv_mul_permMatrix]

/-- Channel-relabelling invariance of the FDN transfer function: simultaneously conjugating `A` by
`P = σ.permMatrix ℝ` and relabelling delays and gains by `Pᵀ` preserves `fdnTransfer` for every
`z : ℂ`. -/
theorem fdnTransfer_permConj {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) (m : Fin N → ℕ)
    (b c : Fin N → ℝ) (d : ℝ) (z : ℂ) (σ : Equiv.Perm (Fin N)) :
    let P := σ.permMatrix ℝ
    fdnTransfer (Pᵀ * A * P) γ (m ∘ σ.symm) (Pᵀ *ᵥ b) (Pᵀ *ᵥ c) d z =
      fdnTransfer A γ m b c d z := by
  intro P
  have hb : Complex.ofReal ∘ (Pᵀ *ᵥ b) = (σ.permMatrix ℂ)ᵀ *ᵥ (Complex.ofReal ∘ b) := by
    ext i
    simp [P, Matrix.transpose_permMatrix, Matrix.permMatrix_mulVec]
  have hc : Complex.ofReal ∘ (Pᵀ *ᵥ c) = (σ.permMatrix ℂ)ᵀ *ᵥ (Complex.ofReal ∘ c) := by
    ext i
    simp [P, Matrix.transpose_permMatrix, Matrix.permMatrix_mulVec]
  have hPPt : σ.permMatrix ℂ * (σ.permMatrix ℂ)ᵀ = 1 := permMatrix_mul_transpose_self ℂ σ
  have hinner :
      σ.permMatrix ℂ *ᵥ ((σ.permMatrix ℂ)ᵀ *ᵥ (Complex.ofReal ∘ b)) =
        Complex.ofReal ∘ b := by
    ext i
    simp [Matrix.transpose_permMatrix, Matrix.permMatrix_mulVec]
  rw [fdnTransfer_def, fdnTransfer_def, fdnResolvent_permConj, map_ofReal_permMatrix,
    map_ofReal_permMatrix_transpose, hb, hc]
  congr 1
  calc
    ((σ.permMatrix ℂ)ᵀ *ᵥ (Complex.ofReal ∘ c)) ⬝ᵥ
        (((σ.permMatrix ℂ)ᵀ * fdnResolvent A γ m z * σ.permMatrix ℂ) *ᵥ
          ((σ.permMatrix ℂ)ᵀ *ᵥ (Complex.ofReal ∘ b)))
        = ((Complex.ofReal ∘ c) ᵥ* σ.permMatrix ℂ) ⬝ᵥ
            ((σ.permMatrix ℂ)ᵀ *ᵥ (fdnResolvent A γ m z *ᵥ
              (σ.permMatrix ℂ *ᵥ ((σ.permMatrix ℂ)ᵀ *ᵥ (Complex.ofReal ∘ b))))) := by
          rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose,
            ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = ((Complex.ofReal ∘ c) ᵥ* σ.permMatrix ℂ) ⬝ᵥ
          ((σ.permMatrix ℂ)ᵀ *ᵥ (fdnResolvent A γ m z *ᵥ (Complex.ofReal ∘ b))) := by
          rw [hinner]
    _ = ((Complex.ofReal ∘ c) ᵥ* (σ.permMatrix ℂ * (σ.permMatrix ℂ)ᵀ)) ⬝ᵥ
          (fdnResolvent A γ m z *ᵥ (Complex.ofReal ∘ b)) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    _ = (Complex.ofReal ∘ c) ⬝ᵥ (fdnResolvent A γ m z *ᵥ (Complex.ofReal ∘ b)) := by
          rw [hPPt, Matrix.vecMul_one]

/-- Channel-relabelling invariance in the inverse permutation convention `P * A * Pᵀ`, `m ∘ σ`,
`P *ᵥ b`, `P *ᵥ c`. -/
theorem fdnTransfer_permConj_symm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) (m : Fin N → ℕ)
    (b c : Fin N → ℝ) (d : ℝ) (z : ℂ) (σ : Equiv.Perm (Fin N)) :
    let P := σ.permMatrix ℝ
    fdnTransfer (P * A * Pᵀ) γ (m ∘ σ) (P *ᵥ b) (P *ᵥ c) d z =
      fdnTransfer A γ m b c d z := by
  dsimp only
  have h := fdnTransfer_permConj A γ m b c d z σ.symm
  dsimp only at h
  have hinv1 : (Equiv.Perm.permMatrix ℝ σ.symm)ᵀ = σ.permMatrix ℝ := by
    rw [Matrix.transpose_permMatrix, ← Equiv.Perm.inv_def, inv_inv]
  have hinv2 : Equiv.Perm.permMatrix ℝ σ.symm = (σ.permMatrix ℝ)ᵀ := by
    rw [Matrix.transpose_permMatrix, Equiv.Perm.inv_def]
  rw [hinv1, hinv2] at h
  exact h

/-- Channel-relabelling invariance of the FDN frequency response $H_{\mathbf A}(\omega)$. -/
theorem fdnFreqResponse_permConj {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) (m : Fin N → ℕ)
    (b c : Fin N → ℝ) (d : ℝ) (ω : ℝ) (σ : Equiv.Perm (Fin N)) :
    let P := σ.permMatrix ℝ
    fdnFreqResponse (Pᵀ * A * P) γ (m ∘ σ.symm) (Pᵀ *ᵥ b) (Pᵀ *ᵥ c) d ω =
      fdnFreqResponse A γ m b c d ω :=
  fdnTransfer_permConj A γ m b c d (Complex.exp (Complex.I * (ω : ℂ))) σ

/-- Channel-relabelling invariance of the FDN frequency response in the `m ∘ σ` convention. -/
theorem fdnFreqResponse_permConj_symm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    (m : Fin N → ℕ) (b c : Fin N → ℝ) (d : ℝ) (ω : ℝ) (σ : Equiv.Perm (Fin N)) :
    let P := σ.permMatrix ℝ
    fdnFreqResponse (P * A * Pᵀ) γ (m ∘ σ) (P *ᵥ b) (P *ᵥ c) d ω =
      fdnFreqResponse A γ m b c d ω :=
  fdnTransfer_permConj_symm A γ m b c d (Complex.exp (Complex.I * (ω : ℂ))) σ

end ChannelRelabelling

end

end Papers.arxiv_2610_38768
