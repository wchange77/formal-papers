module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Lang, Tomas Sauer, "Feature-Adaptive
   Interactive Thresholding of Large 3D Volumes", arXiv:2210.06961 (v1),
   https://arxiv.org/abs/2210.06961. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Euclidean Matrix-Vector Operators and Gram Spectral Norms

This module provides the Euclidean matrix-vector operator and Gram spectral operator-norm
machinery used in Section 3 of Lang and Sauer,
*Feature-Adaptive Interactive Thresholding of Large 3D Volumes* (`arXiv:2210.06961v1`).

## Main declarations

* `matVecMul`, `matVecCLM`: Euclidean matrix-vector action and continuous linear map on
  `EuclideanSpace ℝ κ`.
* `isHermitian_gram`, `posSemidef_gram`: symmetry and positive semidefiniteness of `FFᵀ * FF`.
* `maxEigenvalueGram`, `eigenvalue_gram_nonneg`, `eigenvalue_le_maxEigenvalueGram`,
  `maxEigenvalueGram_nonneg`, `maxEigenvalueGram_row_eq`: maximal eigenvalue `EigMax(FFᵀ FF)` of
  the Gram matrix and its rank-one evaluation `EigMax(u uᵀ) = ‖u‖^2`.
* `norm_matVecMul_gram_le`, `opNorm_matVecCLM_gram_eq`, `opNorm_matVecCLM_one_eq`,
  `smoothLipschitz`, `smoothLipschitz_pos`, `opNorm_matVecCLM_gram_add_smul_one_eq`,
  `opNorm_matVecCLM_gram_add_smul_one_eq_split`: Euclidean operator norms
  `‖FFᵀ FF‖_2 = EigMax(FFᵀ FF)`, `‖I‖_2 = 1`, and
  `‖FFᵀ FF + λ(1 - μ) I‖_2 = ‖FFᵀ FF‖_2 + λ(1 - μ) ‖I‖_2 = EigMax(FFᵀ FF) + λ(1 - μ)`.

## Source correspondence

Read against `FAITH_arXiv.tex` (`arXiv:2210.06961v1`,
lines 459–483).

## Formalization notes

None.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2210_06961

/-! ### Euclidean Matrix-Vector Operations -/

/-- Action of a real `ι × κ` matrix `A` on `EuclideanSpace ℝ κ`. -/
noncomputable def matVecMul {ι κ : Type*} [Fintype κ]
    (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (A.mulVec (WithLp.ofLp x))

/-- Defining formula for `matVecMul`. -/
theorem matVecMul_def {ι κ : Type*} [Fintype κ]
    (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    matVecMul A x = WithLp.toLp 2 (A.mulVec (WithLp.ofLp x)) := rfl

/-- `matVecMul A x` coincides definitionally with Mathlib's `Matrix.toEuclideanLin A x`. -/
theorem matVecMul_eq_toEuclideanLin {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    matVecMul A x = Matrix.toEuclideanLin A x := rfl

/-- Coordinate formula for `matVecMul A x`. -/
@[simp]
theorem matVecMul_apply {ι κ : Type*} [Fintype κ]
    (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) (j : ι) :
    matVecMul A x j = ∑ i : κ, A j i * x i := rfl

/-- `matVecMul A` maps `0` to `0`. -/
@[simp]
theorem matVecMul_zero {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) :
    matVecMul A 0 = 0 := by
  ext j
  simp

/-- `matVecMul A` is additive. -/
theorem matVecMul_add {ι κ : Type*} [Fintype κ]
    (A : Matrix ι κ ℝ) (x y : EuclideanSpace ℝ κ) :
    matVecMul A (x + y) = matVecMul A x + matVecMul A y := by
  ext j
  simp [mul_add, Finset.sum_add_distrib]

/-- `matVecMul A` respects subtraction. -/
theorem matVecMul_sub {ι κ : Type*} [Fintype κ]
    (A : Matrix ι κ ℝ) (x y : EuclideanSpace ℝ κ) :
    matVecMul A (x - y) = matVecMul A x - matVecMul A y := by
  ext j
  simp [mul_sub, Finset.sum_sub_distrib]

/-- `matVecMul A` is homogeneous under real scalar multiplication. -/
theorem matVecMul_smul {ι κ : Type*} [Fintype κ]
    (A : Matrix ι κ ℝ) (c : ℝ) (x : EuclideanSpace ℝ κ) :
    matVecMul A (c • x) = c • matVecMul A x := by
  ext j
  simp [Finset.mul_sum, mul_left_comm]

/-- Associativity of matrix multiplication with `matVecMul`. -/
theorem matVecMul_mul {ι μ κ : Type*} [Fintype μ] [Fintype κ]
    (A : Matrix ι μ ℝ) (B : Matrix μ κ ℝ) (x : EuclideanSpace ℝ κ) :
    matVecMul (A * B) x = matVecMul A (matVecMul B x) := by
  ext j
  simp only [matVecMul_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Adjoint identity `⟪A x, y⟫ = ⟪x, Aᵀ y⟫` in Euclidean inner product spaces. -/
theorem inner_matVecMul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ ι) :
    ⟪matVecMul A x, y⟫ = ⟪x, matVecMul Aᵀ y⟫ := by
  simp only [PiLp.inner_apply, matVecMul_apply, Matrix.transpose_apply,
    RCLike.inner_apply, conj_trivial]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Bundled continuous linear map induced by `matVecMul A`. -/
noncomputable def matVecCLM {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := matVecMul A
      map_add' := matVecMul_add A
      map_smul' := matVecMul_smul A }

/-- Evaluation of `matVecCLM A`. -/
@[simp]
theorem matVecCLM_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    matVecCLM A x = matVecMul A x := rfl

/-! ### Gram Matrix Spectrum and Euclidean Operator Norms -/

/-- The Gram matrix `FFᵀ * FF` is Hermitian. -/
theorem isHermitian_gram {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ) :
    (FFᵀ * FF).IsHermitian := by
  ext i j
  simp [Matrix.mul_apply, mul_comm]

/-- The Gram matrix `FFᵀ * FF` is positive semidefinite. -/
theorem posSemidef_gram {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ) :
    (FFᵀ * FF).PosSemidef := by
  refine ⟨isHermitian_gram FF, fun x => ?_⟩
  simp only [star_trivial, Matrix.mul_apply, Matrix.transpose_apply, Finsupp.sum]
  have hrew : (∑ i ∈ x.support, ∑ j ∈ x.support,
      (x i * ∑ k : Fin M, FF k i * FF k j) * x j) =
      ∑ k : Fin M, (∑ i ∈ x.support, FF k i * x i) ^ 2 := by
    simp only [sq, Finset.mul_sum, Finset.sum_mul]
    conv_rhs =>
      rw [Finset.sum_comm]
      arg 2; ext i; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  rw [hrew]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Maximal eigenvalue `EigMax(FFᵀ FF)` of the symmetric positive-semidefinite Gram matrix
`FFᵀ * FF` (defined as `0` when `d = 0`). -/
noncomputable def maxEigenvalueGram {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ) : ℝ :=
  if h : 0 < d then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (isHermitian_gram FF).eigenvalues
  else
    0

/-- Defining formula for `maxEigenvalueGram`. -/
theorem maxEigenvalueGram_def {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ) :
    maxEigenvalueGram FF =
      if h : 0 < d then
        Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (isHermitian_gram FF).eigenvalues
      else 0 := rfl

/-- When `0 < d`, `maxEigenvalueGram FF` equals the `Finset.univ.sup'` of eigenvalues. -/
theorem maxEigenvalueGram_eq_sup' {M d : ℕ} (hd : 0 < d) (FF : Matrix (Fin M) (Fin d) ℝ) :
    maxEigenvalueGram FF =
      Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (isHermitian_gram FF).eigenvalues := by
  rw [maxEigenvalueGram_def]
  exact dite_eq_left hd

/-- Every eigenvalue of `FFᵀ * FF` is nonnegative. -/
theorem eigenvalue_gram_nonneg {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ) (i : Fin d) :
    0 ≤ (isHermitian_gram FF).eigenvalues i := by
  have hH := isHermitian_gram FF
  have hpsd := (posSemidef_gram FF).2 (Finsupp.equivFunOnFinite.symm (⇑(hH.eigenvectorBasis i)))
  rw [hH.eigenvalues_eq i]
  simpa [dotProduct, Matrix.mulVec, Finsupp.sum_fintype, Finset.mul_sum, mul_assoc] using hpsd

/-- Every eigenvalue of `FFᵀ * FF` is bounded above by `maxEigenvalueGram FF`. -/
theorem eigenvalue_le_maxEigenvalueGram {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ) (j : Fin d) :
    (isHermitian_gram FF).eigenvalues j ≤ maxEigenvalueGram FF := by
  rw [maxEigenvalueGram_def]
  split_ifs with h
  · exact Finset.le_sup' _ (Finset.mem_univ j)
  · exact absurd (lt_of_le_of_lt (Nat.zero_le _) j.isLt) h

/-- `maxEigenvalueGram FF` is nonnegative. -/
theorem maxEigenvalueGram_nonneg {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ) :
    0 ≤ maxEigenvalueGram FF := by
  unfold maxEigenvalueGram
  split_ifs with h
  · exact (eigenvalue_gram_nonneg FF ⟨0, h⟩).trans (Finset.le_sup' _ (Finset.mem_univ _))
  · exact le_rfl

/-- Spectral norm bound `‖FFᵀ FF v‖ ≤ EigMax(FFᵀ FF) * ‖v‖`. -/
theorem norm_matVecMul_gram_le {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖matVecMul (FFᵀ * FF) v‖ ≤ maxEigenvalueGram FF * ‖v‖ := by
  by_cases hd : 0 < d
  · set hH := isHermitian_gram FF
    set b := hH.eigenvectorBasis
    set lamMax := maxEigenvalueGram FF
    have hlam_ge : ∀ j : Fin d, hH.eigenvalues j ≤ lamMax :=
      eigenvalue_le_maxEigenvalueGram FF
    have hlam_nonneg : 0 ≤ lamMax := maxEigenvalueGram_nonneg FF
    have hv_expand : v = ∑ j : Fin d, ⟪b j, v⟫ • b j := by
      simpa [b.repr_apply_apply] using (b.sum_repr v).symm
    have hGv : matVecMul (FFᵀ * FF) v = ∑ j : Fin d, (hH.eigenvalues j * ⟪b j, v⟫) • b j := by
      conv_lhs => rw [hv_expand]
      have hlin : ∀ s : Finset (Fin d),
          matVecMul (FFᵀ * FF) (∑ j ∈ s, ⟪b j, v⟫ • b j) =
            ∑ j ∈ s, ⟪b j, v⟫ • matVecMul (FFᵀ * FF) (b j) := fun s =>
        s.induction_on (by simp) fun a s ha ih => by
          rw [Finset.sum_insert ha, Finset.sum_insert ha, matVecMul_add, matVecMul_smul, ih]
      rw [hlin]
      refine Finset.sum_congr rfl fun j _ => ?_
      have heig : matVecMul (FFᵀ * FF) (b j) = (hH.eigenvalues j) • b j := by
        ext i; simpa [matVecMul] using congr_fun (hH.mulVec_eigenvectorBasis j) i
      rw [heig, smul_smul, mul_comm]
    have hnorm_Gv : ‖matVecMul (FFᵀ * FF) v‖ ^ 2 =
        ∑ j : Fin d, (hH.eigenvalues j * ⟪b j, v⟫) ^ 2 := by
      rw [← b.repr.norm_map (matVecMul (FFᵀ * FF) v), hGv, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]; simp [b.repr_self, Pi.single_apply, Real.norm_eq_abs, mul_pow, sq_abs]
    have hnorm_v : ‖v‖ ^ 2 = ∑ j : Fin d, ⟪b j, v⟫ ^ 2 := by
      rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [b.repr_apply_apply, Real.norm_eq_abs, sq_abs]
    have hsq_le : ‖matVecMul (FFᵀ * FF) v‖ ^ 2 ≤ (lamMax * ‖v‖) ^ 2 := by
      rw [hnorm_Gv, mul_pow, hnorm_v, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have heig0 : 0 ≤ hH.eigenvalues j := eigenvalue_gram_nonneg FF j
      have heig_sq : (hH.eigenvalues j) ^ 2 ≤ lamMax ^ 2 := by nlinarith [hlam_ge j]
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right heig_sq (sq_nonneg _)
    nlinarith [norm_nonneg (matVecMul (FFᵀ * FF) v), mul_nonneg hlam_nonneg (norm_nonneg v)]
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    have hv0 : v = 0 := Subsingleton.elim v 0
    simp [hv0]

/-- Action of `A + c • I` under `matVecMul`. -/
private theorem matVecMul_add_smul_one {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    matVecMul (A + c • (1 : Matrix (Fin d) (Fin d) ℝ)) v = matVecMul A v + c • v := by
  ext j
  simp [Matrix.one_apply, add_mul, Finset.sum_add_distrib]

/-- When `0 < d`, there exists a unit eigenvector of `FFᵀ * FF` attaining `maxEigenvalueGram FF`. -/
private theorem exists_eigenvector_maxEigenvalueGram {M d : ℕ} (hd : 0 < d)
    (FF : Matrix (Fin M) (Fin d) ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin d),
      ‖v‖ = 1 ∧ matVecMul (FFᵀ * FF) v = (maxEigenvalueGram FF) • v := by
  set hH := isHermitian_gram FF
  set b := hH.eigenvectorBasis
  have huniv : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' huniv hH.eigenvalues
  have hmax : maxEigenvalueGram FF = hH.eigenvalues i₀ := by
    unfold maxEigenvalueGram; split_ifs; exact hi₀
  refine ⟨b i₀, b.orthonormal.1 i₀, ?_⟩
  rw [hmax]; ext j
  simpa [matVecMul] using congr_fun (hH.mulVec_eigenvectorBasis i₀) j

/-- Exact Euclidean operator norm `‖FFᵀ FF‖_2 = EigMax(FFᵀ FF)`. -/
theorem opNorm_matVecCLM_gram_eq {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ) :
    ‖matVecCLM (FFᵀ * FF)‖ = maxEigenvalueGram FF := by
  by_cases hd : 0 < d
  · refine le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ (maxEigenvalueGram_nonneg FF)
        (norm_matVecMul_gram_le FF)) ?_
    obtain ⟨v, hv_norm, hv_eig⟩ := exists_eigenvector_maxEigenvalueGram hd FF
    have hle := (matVecCLM (FFᵀ * FF)).le_opNorm v
    rw [matVecCLM_apply, hv_eig, norm_smul,
      Real.norm_of_nonneg (maxEigenvalueGram_nonneg FF), hv_norm, mul_one, mul_one] at hle
    exact hle
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    have hzero : matVecCLM (FFᵀ * FF) = 0 := by ext v j; exact Fin.elim0 j
    rw [hzero, norm_zero, maxEigenvalueGram]; split_ifs; rfl

/-- Spectral Lipschitz constant `L = EigMax(FFᵀ FF) + λ(1 - μ)` of `∇f`. -/
noncomputable def smoothLipschitz {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ) (lam mu : ℝ) : ℝ :=
  maxEigenvalueGram FF + lam * (1 - mu)

/-- Defining formula for `smoothLipschitz`. -/
theorem smoothLipschitz_def {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ) (lam mu : ℝ) :
    smoothLipschitz FF lam mu = maxEigenvalueGram FF + lam * (1 - mu) := rfl

/-- `smoothLipschitz FF lam mu > 0` whenever `λ > 0` and `μ < 1`. -/
theorem smoothLipschitz_pos {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : mu < 1) :
    0 < smoothLipschitz FF lam mu := by
  have h1 : 0 ≤ maxEigenvalueGram FF := maxEigenvalueGram_nonneg FF
  have h2 : 0 < lam * (1 - mu) := mul_pos hlam (sub_pos.mpr hmu)
  unfold smoothLipschitz
  linarith

/-- Exact Euclidean operator norm `‖FFᵀ FF + λ(1 - μ) I‖_2 = EigMax(FFᵀ FF) + λ(1 - μ)`
for `d > 0`, `λ ≥ 0`, and `μ ≤ 1` (`FAITH_arXiv.tex` lines 472–481). -/
theorem opNorm_matVecCLM_gram_add_smul_one_eq {M d : ℕ} (hd : 0 < d)
    (FF : Matrix (Fin M) (Fin d) ℝ) {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : mu ≤ 1) :
    ‖matVecCLM (FFᵀ * FF + (lam * (1 - mu)) • (1 : Matrix (Fin d) (Fin d) ℝ))‖ =
      smoothLipschitz FF lam mu := by
  set c := lam * (1 - mu)
  have hc : 0 ≤ c := mul_nonneg hlam (sub_nonneg.mpr hmu)
  have hL : 0 ≤ smoothLipschitz FF lam mu := add_nonneg (maxEigenvalueGram_nonneg FF) hc
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ hL fun v => ?_) ?_
  · rw [matVecCLM_apply, matVecMul_add_smul_one]
    calc
      ‖matVecMul (FFᵀ * FF) v + c • v‖
          ≤ ‖matVecMul (FFᵀ * FF) v‖ + ‖c • v‖ := norm_add_le _ _
      _ ≤ maxEigenvalueGram FF * ‖v‖ + c * ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg hc]
        exact add_le_add (norm_matVecMul_gram_le FF v) le_rfl
      _ = smoothLipschitz FF lam mu * ‖v‖ := by rw [smoothLipschitz_def]; ring
  · obtain ⟨v, hv_norm, hv_eig⟩ := exists_eigenvector_maxEigenvalueGram hd FF
    have hact : matVecCLM (FFᵀ * FF + c • (1 : Matrix (Fin d) (Fin d) ℝ)) v =
        smoothLipschitz FF lam mu • v := by
      rw [matVecCLM_apply, matVecMul_add_smul_one, hv_eig, ← add_smul, smoothLipschitz_def]
    have hle := (matVecCLM (FFᵀ * FF + c • (1 : Matrix (Fin d) (Fin d) ℝ))).le_opNorm v
    rw [hact, norm_smul, Real.norm_of_nonneg hL, hv_norm, mul_one, mul_one] at hle
    exact hle

/-- Euclidean operator norm of the `d × d` identity matrix is `1` when `0 < d`. -/
theorem opNorm_matVecCLM_one_eq {d : ℕ} (hd : 0 < d) :
    ‖matVecCLM (1 : Matrix (Fin d) (Fin d) ℝ)‖ = 1 := by
  have hact : ∀ v : EuclideanSpace ℝ (Fin d),
      matVecCLM (1 : Matrix (Fin d) (Fin d) ℝ) v = v := by
    intro v
    ext j
    simp [Matrix.one_apply]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_) ?_
  · rw [hact v, one_mul]
  · set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩
    have he_norm : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 ⟨0, hd⟩
    have hle := (matVecCLM (1 : Matrix (Fin d) (Fin d) ℝ)).le_opNorm e
    rw [hact e, he_norm, mul_one] at hle
    exact hle

/-- Split operator-norm identity `‖FFᵀ FF + λ(1 - μ) I‖_2 = ‖FFᵀ FF‖_2 + λ(1 - μ) ‖I‖_2`
matching `FAITH_arXiv.tex` lines 474–478. -/
theorem opNorm_matVecCLM_gram_add_smul_one_eq_split {M d : ℕ} (hd : 0 < d)
    (FF : Matrix (Fin M) (Fin d) ℝ) {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : mu ≤ 1) :
    ‖matVecCLM (FFᵀ * FF + (lam * (1 - mu)) • (1 : Matrix (Fin d) (Fin d) ℝ))‖ =
      ‖matVecCLM (FFᵀ * FF)‖ + lam * (1 - mu) * ‖matVecCLM (1 : Matrix (Fin d) (Fin d) ℝ)‖ := by
  rw [opNorm_matVecCLM_gram_add_smul_one_eq hd FF hlam hmu, smoothLipschitz_def,
    opNorm_matVecCLM_gram_eq, opNorm_matVecCLM_one_eq hd, mul_one]

/-- Maximal Gram eigenvalue of a `1 × d` row matrix `[uᵀ]` equals `‖u‖ ^ 2`. -/
theorem maxEigenvalueGram_row_eq {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    maxEigenvalueGram (Matrix.of fun (_ : Fin 1) (i : Fin d) => u i) = ‖u‖ ^ 2 := by
  set FF : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun (_ : Fin 1) (i : Fin d) => u i
  have hact : ∀ v : EuclideanSpace ℝ (Fin d), matVecMul (FFᵀ * FF) v = ⟪u, v⟫ • u := by
    intro v
    ext j
    simp only [FF, matVecMul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.smul_apply, smul_eq_mul,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hupper : ‖matVecCLM (FFᵀ * FF)‖ ≤ ‖u‖ ^ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun v => ?_
    rw [matVecCLM_apply, hact v, norm_smul, Real.norm_eq_abs]
    calc
      |⟪u, v⟫| * ‖u‖ ≤ (‖u‖ * ‖v‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm u v) (norm_nonneg u)
      _ = ‖u‖ ^ 2 * ‖v‖ := by ring
  have hlower : ‖u‖ ^ 2 ≤ ‖matVecCLM (FFᵀ * FF)‖ := by
    by_cases hu : u = 0
    · subst hu
      simp
    · have hle := (matVecCLM (FFᵀ * FF)).le_opNorm u
      rw [matVecCLM_apply, hact u, norm_smul, real_inner_self_eq_norm_sq,
        Real.norm_of_nonneg (sq_nonneg _)] at hle
      exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hu)
  rw [← opNorm_matVecCLM_gram_eq FF]
  exact le_antisymm hupper hlower

end Papers.arxiv_2210_06961
