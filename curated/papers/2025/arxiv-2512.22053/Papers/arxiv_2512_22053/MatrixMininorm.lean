/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. S. Shalgin, "Local identifiability of a
   parameter function in a system of differential equations", arXiv:2512.22053v1,
   https://arxiv.org/abs/2512.22053v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.MinEigenvalueViscosity

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Matrix Mininorm, Gram Spectra, and Singular-Value Bounds

This module formalizes the Euclidean matrix mininorm $\mu(A) = \min_{|v|=1} |Av|$ for real
$n \times l$ matrices, together with its Gram-matrix, minimum-eigenvalue, inverse-norm,
adjugate/Cramer, determinant, kernel, and singular-value characterizations used in the local
parametric identifiability analysis of `arXiv:2512.22053v1`
(`main.tex`).

Because `Mathlib.LinearAlgebra.Matrix.Symmetric` already declares
`Matrix.isSymm_transpose_mul_self` for square matrices, the rectangular Gram symmetry lemma is
named `isSymm_transpose_mul_self_rect`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2512_22053`:

- **Matrix mininorm (`mininorm`)**:
  - `mininorm`, `mininorm_def`, `mininorm_nonneg`, `mininorm_le_norm_toEuclideanLin`,
    `exists_sphere_norm_toEuclideanLin_eq_mininorm`, `mininorm_mul_norm_le_norm_toEuclideanLin`,
    `mininorm_pos_iff_ker_eq_bot`, `mininorm_eq_zero_of_lt`, `abs_mininorm_sub_le_l2OpNorm`,
    `continuous_mininorm`.
- **Adjugate and inverse-norm bounds**:
  - `mininorm_eq_inv_l2OpNorm_inv`, `l2OpNorm_inv_eq_inv_abs_det_mul_l2OpNorm_adjugate`,
    `l2OpNorm_adjugate_pos`, `mininorm_eq_abs_det_div_l2OpNorm_adjugate`,
    `abs_det_le_mininorm_mul_l2OpNorm_adjugate`, `mininorm_ge_abs_det_div_l2OpNorm_adjugate`.
- **Gram matrix, eigenvalues, and singular-value identities**:
  - `isSymm_transpose_mul_self_rect`, `posSemidef_transpose_mul_self_rect`,
    `ker_toEuclideanLin_transpose_mul_self`, `det_transpose_mul_self_nonneg`,
    `det_transpose_mul_self_sq`.
  - `mininorm_sq_eq_minEigenvalue`, `mininorm_eq_sqrt_minEigenvalue`,
    `mininorm_eq_singularValues_last`, `mininorm_eq_inf_singularValues`,
    `mininorm_eq_compactSVD_last`, `mininorm_eq_fullSVD_last`.
  - `mininorm_pos_iff_det_transpose_mul_self_ne_zero`,
    `ker_toEuclideanLin_eq_bot_iff_det_transpose_mul_self_ne_zero`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2512.22053v1`, V. S. Shalgin):
- Lines 341–349 (`\mu(A)` definition and inverse-norm identity $\mu(A) = \|A^{-1}\|^{-1}$):
  `mininorm`, `mininorm_def`, `mininorm_eq_inv_l2OpNorm_inv`.
- Lines 399–407 and 433–444 (adjugate inverse formula
  $A(t)^{-1} = \mathrm{adj}(A(t)) / \det A(t)$ and mininorm lower bound
  $\mu(A) = |\det A| / \|\mathrm{adj}(A)\|$):
  `l2OpNorm_inv_eq_inv_abs_det_mul_l2OpNorm_adjugate`, `l2OpNorm_adjugate_pos`,
  `mininorm_eq_abs_det_div_l2OpNorm_adjugate`, `abs_det_le_mininorm_mul_l2OpNorm_adjugate`,
  `mininorm_ge_abs_det_div_l2OpNorm_adjugate`.
- Line 575 (symmetry, positive semidefiniteness, and nonnegative determinant of
  $\mathcal{B} = \mathcal{D}^T \mathcal{D}$):
  `isSymm_transpose_mul_self_rect`, `posSemidef_transpose_mul_self_rect`,
  `det_transpose_mul_self_nonneg`.
- Lines 589–590 (square-case determinant identity
  $\det(\mathcal{D}^T \mathcal{D}) = (\det \mathcal{D})^2$ and kernel coincidence):
  `det_transpose_mul_self_sq`, `ker_toEuclideanLin_transpose_mul_self`.
- Lines 639–675 and Eq. (32) (`main.tex:645`, kernel/dimension degeneracy, Rayleigh/eigenvalue
  formula $\mu(A) = \min_i \sqrt{\lambda_i(A^T A)}$, singular-value characterization
  $\mu(A) = \min_{1 \le i \le l} \sigma_i(A)$, Lipschitz continuity):
  `mininorm_nonneg`, `mininorm_le_norm_toEuclideanLin`,
  `exists_sphere_norm_toEuclideanLin_eq_mininorm`,
  `mininorm_mul_norm_le_norm_toEuclideanLin`, `mininorm_pos_iff_ker_eq_bot`,
  `mininorm_eq_zero_of_lt`, `abs_mininorm_sub_le_l2OpNorm`,
  `continuous_mininorm`, `mininorm_sq_eq_minEigenvalue`,
  `mininorm_eq_sqrt_minEigenvalue`, `mininorm_eq_singularValues_last`,
  `mininorm_eq_inf_singularValues`, `mininorm_eq_compactSVD_last`,
  `mininorm_eq_fullSVD_last`, `mininorm_pos_iff_det_transpose_mul_self_ne_zero`,
  `ker_toEuclideanLin_eq_bot_iff_det_transpose_mul_self_ne_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_22053

open Filter Topology
open scoped InnerProductSpace Matrix

/-! ### 1. Matrix Mininorm -/

section Mininorm

/-- The Euclidean mininorm $\mu(A) = \inf_{\|v\|_2 = 1} \|A v\|_2$ of a real $n \times l$
matrix (evaluating to `0` when `l = 0`, where the unit sphere is empty). -/
@[nolint defsWithUnderscore]
noncomputable def mininorm {n l : ℕ} (A : Matrix (Fin n) (Fin l) ℝ) : ℝ :=
  sInf ((fun v : EuclideanSpace ℝ (Fin l) ↦ ‖A.toEuclideanLin v‖) '' Metric.sphere 0 1)

/-- Definitional expansion of `mininorm`. -/
theorem mininorm_def {n l : ℕ} (A : Matrix (Fin n) (Fin l) ℝ) :
    mininorm A =
      sInf ((fun v : EuclideanSpace ℝ (Fin l) ↦ ‖A.toEuclideanLin v‖) '' Metric.sphere 0 1) := by
  rw [mininorm]

/-- The matrix mininorm is always nonnegative. -/
theorem mininorm_nonneg {n l : ℕ} (A : Matrix (Fin n) (Fin l) ℝ) : 0 ≤ mininorm A := by
  rw [mininorm_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨v, _, rfl⟩
  exact norm_nonneg _

private lemma mininorm_fin_zero {n : ℕ} (A : Matrix (Fin n) (Fin 0) ℝ) : mininorm A = 0 := by
  rw [mininorm_def]
  have hS : Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 = ∅ := by
    ext v; simp [Subsingleton.elim v 0]
  simp [hS]

private lemma bddBelow_mininormSet {n l : ℕ} (A : Matrix (Fin n) (Fin l) ℝ) :
    BddBelow ((fun v : EuclideanSpace ℝ (Fin l) ↦ ‖A.toEuclideanLin v‖) '' Metric.sphere 0 1) :=
  ⟨0, by rintro _ ⟨v, _, rfl⟩; exact norm_nonneg _⟩

/-- For any unit vector `v` in `EuclideanSpace ℝ (Fin l)`, `mininorm A ≤ ‖A.toEuclideanLin v‖`. -/
theorem mininorm_le_norm_toEuclideanLin {n l : ℕ} (A : Matrix (Fin n) (Fin l) ℝ)
    {v : EuclideanSpace ℝ (Fin l)} (hv : ‖v‖ = 1) :
    mininorm A ≤ ‖A.toEuclideanLin v‖ := by
  rw [mininorm_def]
  exact csInf_le (bddBelow_mininormSet A) ⟨v, mem_sphere_zero_iff_norm.mpr hv, rfl⟩

/-- Compactness of the unit sphere guarantees a unit vector attaining `mininorm A` when `l ≠ 0`. -/
theorem exists_sphere_norm_toEuclideanLin_eq_mininorm {n l : ℕ} [NeZero l]
    (A : Matrix (Fin n) (Fin l) ℝ) :
    ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin l)) 1,
      ‖A.toEuclideanLin v‖ = mininorm A := by
  let S : Set (EuclideanSpace ℝ (Fin l)) := Metric.sphere 0 1
  have hS_ne : S.Nonempty := ⟨EuclideanSpace.single 0 (1 : ℝ), by
    simp [S, PiLp.norm_single]⟩
  have hS_compact : IsCompact S := isCompact_sphere 0 1
  have hf_cont : Continuous fun v : EuclideanSpace ℝ (Fin l) ↦ ‖A.toEuclideanLin v‖ :=
    (LinearMap.continuous_of_finiteDimensional A.toEuclideanLin).norm
  obtain ⟨v, hvS, hvMin⟩ := hS_compact.exists_isMinOn hS_ne hf_cont.continuousOn
  refine ⟨v, hvS, le_antisymm ?_
    (mininorm_le_norm_toEuclideanLin A (mem_sphere_zero_iff_norm.mp hvS))⟩
  rw [mininorm_def]
  refine le_csInf (hS_ne.image _) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact hvMin hw

/-- Scaling lower bound: `mininorm A * ‖v‖ ≤ ‖A.toEuclideanLin v‖` for every `v`. -/
theorem mininorm_mul_norm_le_norm_toEuclideanLin {n l : ℕ} (A : Matrix (Fin n) (Fin l) ℝ)
    (v : EuclideanSpace ℝ (Fin l)) :
    mininorm A * ‖v‖ ≤ ‖A.toEuclideanLin v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : EuclideanSpace ℝ (Fin l) := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hnv_pos.ne']
    have hle := mininorm_le_norm_toEuclideanLin A hu
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv_pos.le)] at hle
    calc mininorm A * ‖v‖
        ≤ (‖v‖⁻¹ * ‖A.toEuclideanLin v‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right hle hnv_pos.le
      _ = ‖A.toEuclideanLin v‖ := by
          rw [mul_right_comm, inv_mul_cancel₀ hnv_pos.ne', one_mul]

/-- For `l ≠ 0`, `mininorm A` is strictly positive iff `A.toEuclideanLin` has trivial kernel. -/
theorem mininorm_pos_iff_ker_eq_bot {n l : ℕ} [NeZero l] (A : Matrix (Fin n) (Fin l) ℝ) :
    0 < mininorm A ↔ LinearMap.ker A.toEuclideanLin = ⊥ := by
  constructor
  · intro hpos
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hle := mininorm_mul_norm_le_norm_toEuclideanLin A v
    rw [hv, norm_zero] at hle
    have hnv : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
    exact norm_eq_zero.mp hnv
  · intro hker
    obtain ⟨v, hvS, hveq⟩ := exists_sphere_norm_toEuclideanLin_eq_mininorm A
    rw [← hveq, norm_pos_iff]
    intro hAv
    have hv_mem : v ∈ LinearMap.ker A.toEuclideanLin := LinearMap.mem_ker.mpr hAv
    rw [hker, Submodule.mem_bot] at hv_mem
    have h1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hvS
    rw [hv_mem, norm_zero] at h1
    exact zero_ne_one h1

/-- If a real matrix has strictly more columns than rows (`n < l`), its mininorm vanishes. -/
theorem mininorm_eq_zero_of_lt {n l : ℕ} (hlt : n < l) (A : Matrix (Fin n) (Fin l) ℝ) :
    mininorm A = 0 := by
  have : NeZero l := ⟨by omega⟩
  have hnot : ¬ (0 < mininorm A) := by
    rw [mininorm_pos_iff_ker_eq_bot]
    intro hker
    have hrn := A.toEuclideanLin.finrank_range_add_finrank_ker
    rw [hker, finrank_bot, add_zero, finrank_euclideanSpace_fin] at hrn
    have hle : Module.finrank ℝ (LinearMap.range A.toEuclideanLin) ≤ n := by
      simpa only [finrank_euclideanSpace_fin] using
        Submodule.finrank_le (LinearMap.range A.toEuclideanLin)
    omega
  exact le_antisymm (not_lt.mp hnot) (mininorm_nonneg A)

section
open scoped Matrix.Norms.L2Operator

/-- The mininorm is `1`-Lipschitz with respect to the Euclidean `ℓ²` operator norm. -/
theorem abs_mininorm_sub_le_l2OpNorm {n l : ℕ} (A B : Matrix (Fin n) (Fin l) ℝ) :
    |mininorm A - mininorm B| ≤ ‖A - B‖ := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp [mininorm_fin_zero A, mininorm_fin_zero B]
  · have : NeZero l := ⟨hl.ne'⟩
    have hhalf : ∀ M N : Matrix (Fin n) (Fin l) ℝ, mininorm M - mininorm N ≤ ‖M - N‖ :=
      fun M N ↦ by
        obtain ⟨v, hvS, hveq⟩ := exists_sphere_norm_toEuclideanLin_eq_mininorm N
        have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hvS
        have hM : mininorm M ≤ ‖M.toEuclideanLin v‖ := mininorm_le_norm_toEuclideanLin M hv1
        have htri : ‖M.toEuclideanLin v‖ ≤ ‖N.toEuclideanLin v‖ + ‖(M - N).toEuclideanLin v‖ := by
          have hadd : M.toEuclideanLin v = N.toEuclideanLin v + (M - N).toEuclideanLin v := by
            rw [map_sub, LinearMap.sub_apply, add_sub_cancel]
          rw [hadd]
          exact norm_add_le _ _
        have hop : ‖(M - N).toEuclideanLin v‖ ≤ ‖M - N‖ := by
          have h := (M - N).l2_opNorm_mulVec v
          change ‖WithLp.toLp 2 ((M - N) *ᵥ v.ofLp)‖ ≤ ‖M - N‖ * ‖v‖ at h
          simpa only [Matrix.toLpLin_apply, hv1, mul_one] using h
        linarith
    refine abs_le.mpr ⟨?_, hhalf A B⟩
    have hBA := hhalf B A
    rw [norm_sub_rev] at hBA
    linarith

/-- Continuity of `mininorm` as a function on `Matrix (Fin n) (Fin l) ℝ`. -/
@[fun_prop]
theorem continuous_mininorm {n l : ℕ} :
    Continuous (mininorm : Matrix (Fin n) (Fin l) ℝ → ℝ) := by
  let T : Matrix (Fin n) (Fin l) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toEuclideanLin.toLinearMap
  have hT : Continuous T := LinearMap.continuous_of_finiteDimensional T
  rw [continuous_iff_continuousAt]
  intro A
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hT_lt : ∀ᶠ B in 𝓝 A, ‖T B - T A‖ < ε := by
    have hdist : Continuous fun B : Matrix (Fin n) (Fin l) ℝ ↦ ‖T B - T A‖ :=
      (hT.sub continuous_const).norm
    have h0 : ‖T A - T A‖ < ε := by simpa using hε
    exact hdist.continuousAt.eventually_lt continuousAt_const h0
  filter_upwards [hT_lt] with B hB
  rw [Real.dist_eq]
  have hnorm :
      @Norm.norm (Matrix (Fin n) (Fin l) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm (B - A) =
        ‖T B - T A‖ := by
    rw [← map_sub T B A]
    rfl
  exact (abs_mininorm_sub_le_l2OpNorm B A).trans_lt (hnorm ▸ hB)

end

end Mininorm

/-! ### 2. Gram Matrix, Eigenvalues, and Singular Value Identities -/

section GramAndSpectral

/-- For any rectangular matrix `A : Matrix m n α` over a non-unital commutative semiring,
`Aᵀ * A` is symmetric. -/
theorem isSymm_transpose_mul_self_rect {m n α : Type*} [Fintype m] [NonUnitalCommSemiring α]
    (A : Matrix m n α) : (Aᵀ * A).IsSymm :=
  Matrix.transpose_mul _ _

/-- For any real rectangular matrix `A : Matrix m n ℝ`, the Gram matrix `Aᵀ * A` is positive
semidefinite. -/
theorem posSemidef_transpose_mul_self_rect {m n : Type*} [Fintype m]
    (A : Matrix m n ℝ) : (Aᵀ * A).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self A

/-- The kernels of the Euclidean linear maps of `Aᵀ * A` and `A` coincide. -/
theorem ker_toEuclideanLin_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    LinearMap.ker (Aᵀ * A).toEuclideanLin = LinearMap.ker A.toEuclideanLin := by
  ext v
  simp only [LinearMap.mem_ker, Matrix.toLpLin_apply]
  have hv : (WithLp.toLp 2 ((Aᵀ * A) *ᵥ v.ofLp) : EuclideanSpace ℝ n) = 0 ↔
      (Aᵀ * A) *ᵥ v.ofLp = 0 := by
    rw [← WithLp.toLp_zero 2, (WithLp.toLp_injective 2).eq_iff]
  have hvA : (WithLp.toLp 2 (A *ᵥ v.ofLp) : EuclideanSpace ℝ m) = 0 ↔ A *ᵥ v.ofLp = 0 := by
    rw [← WithLp.toLp_zero 2, (WithLp.toLp_injective 2).eq_iff]
  rw [hv, hvA]
  have hker := congrArg (v.ofLp ∈ ·) (Matrix.ker_mulVecLin_transpose_mul_self A)
  simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply] using eq_iff_iff.mp hker

/-- The determinant of the real Gram matrix `Aᵀ * A` is always nonnegative. -/
theorem det_transpose_mul_self_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : 0 ≤ (Aᵀ * A).det :=
  (posSemidef_transpose_mul_self_rect A).det_nonneg

/-- For any square matrix `A : Matrix n n R` over a commutative ring,
`(Aᵀ * A).det = A.det ^ 2`. -/
theorem det_transpose_mul_self_sq {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) : (Aᵀ * A).det = A.det ^ 2 := by
  rw [Matrix.det_mul, Matrix.det_transpose, sq]

private lemma norm_toEuclideanLin_sq_eq_dotProduct_gram {n l : ℕ}
    (A : Matrix (Fin n) (Fin l) ℝ) (v : EuclideanSpace ℝ (Fin l)) :
    ‖A.toEuclideanLin v‖ ^ 2 = v.ofLp ⬝ᵥ ((Aᵀ * A) *ᵥ v.ofLp) := by
  rw [← real_inner_self_eq_norm_sq]
  have h1 : ⟪A.toEuclideanLin v, A.toEuclideanLin v⟫_ℝ = ⟪v, (Aᵀ * A).toEuclideanLin v⟫_ℝ := by
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      A.inner_toEuclideanLin_toEuclideanLin 1 v
  rw [h1, ← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]

private lemma dotProduct_self_eq_one_iff_norm_eq_one {l : ℕ} (v : EuclideanSpace ℝ (Fin l)) :
    v.ofLp ⬝ᵥ v.ofLp = 1 ↔ ‖v‖ = 1 := by
  have hnorm_sq : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Real.norm_eq_abs, sq]
  rw [← hnorm_sq]
  exact ⟨fun h ↦ (sq_eq_sq₀ (norm_nonneg v) zero_le_one).mp (by simpa only [one_pow] using h),
    fun h ↦ by rw [h, one_pow]⟩

/-- The squared mininorm of `A` equals `Matrix.minEigenvalue (Aᵀ * A)`. -/
theorem mininorm_sq_eq_minEigenvalue {n l : ℕ} (A : Matrix (Fin n) (Fin l) ℝ) :
    mininorm A ^ 2 = Matrix.minEigenvalue (Aᵀ * A) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have heig0 : Matrix.minEigenvalue (Aᵀ * A) = 0 := by
      rw [Matrix.minEigenvalue_def]
      have hE : IsEmpty {v : Fin 0 → ℝ // v ⬝ᵥ v = 1} := ⟨fun v ↦ by
        have hv := v.2
        simp [Subsingleton.elim v.1 0] at hv⟩
      rw [Set.range_eq_empty, Real.sInf_empty]
    rw [mininorm_fin_zero A, zero_pow two_ne_zero, heig0]
  · have : NeZero l := ⟨hl.ne'⟩
    refine le_antisymm ?_ ?_
    · obtain ⟨w, hw_unit, hweq⟩ := Matrix.exists_unit_dotProduct_eq_minEigenvalue (Aᵀ * A)
      let v : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 w
      have hv1 : ‖v‖ = 1 := (dotProduct_self_eq_one_iff_norm_eq_one v).mp hw_unit
      have hle := mininorm_le_norm_toEuclideanLin A hv1
      have hsq : mininorm A ^ 2 ≤ ‖A.toEuclideanLin v‖ ^ 2 :=
        pow_le_pow_left₀ (mininorm_nonneg A) hle 2
      rwa [norm_toEuclideanLin_sq_eq_dotProduct_gram, hweq] at hsq
    · obtain ⟨v, hvS, hveq⟩ := exists_sphere_norm_toEuclideanLin_eq_mininorm A
      have hv_unit : v.ofLp ⬝ᵥ v.ofLp = 1 :=
        (dotProduct_self_eq_one_iff_norm_eq_one v).mpr (mem_sphere_zero_iff_norm.mp hvS)
      have hle := Matrix.minEigenvalue_le_dotProduct (Aᵀ * A) hv_unit
      rwa [← norm_toEuclideanLin_sq_eq_dotProduct_gram, hveq] at hle

/-- The mininorm of `A` equals `Real.sqrt (Matrix.minEigenvalue (Aᵀ * A))`. -/
theorem mininorm_eq_sqrt_minEigenvalue {n l : ℕ} (A : Matrix (Fin n) (Fin l) ℝ) :
    mininorm A = Real.sqrt (Matrix.minEigenvalue (Aᵀ * A)) := by
  rw [← mininorm_sq_eq_minEigenvalue, Real.sqrt_sq (mininorm_nonneg A)]

section
open scoped Matrix.Norms.L2Operator

/-- For an invertible square real matrix `A`, `mininorm A = ‖A⁻¹‖⁻¹`. -/
theorem mininorm_eq_inv_l2OpNorm_inv {l : ℕ} (A : Matrix (Fin l) (Fin l) ℝ) (hA : A.det ≠ 0) :
    mininorm A = ‖A⁻¹‖⁻¹ := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have hinv0 : A⁻¹ = 0 := Subsingleton.elim _ _
    simp [mininorm_fin_zero A, hinv0]
  · have : NeZero l := ⟨hl.ne'⟩
    have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
    have hcancel_left : ∀ w : EuclideanSpace ℝ (Fin l),
        A⁻¹.toEuclideanLin (A.toEuclideanLin w) = w := fun w ↦ by
      apply WithLp.ofLp_injective 2
      change A⁻¹ *ᵥ (A *ᵥ w.ofLp) = w.ofLp
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hAu, Matrix.one_mulVec]
    have hcancel_right : ∀ w : EuclideanSpace ℝ (Fin l),
        A.toEuclideanLin (A⁻¹.toEuclideanLin w) = w := fun w ↦ by
      simpa only [Matrix.toEuclideanCLM_apply] using
        Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hA w
    have hnorm_pos : 0 < ‖A⁻¹‖ := by
      by_contra hle
      have h0 : ‖A⁻¹‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
      let e : EuclideanSpace ℝ (Fin l) := EuclideanSpace.single 0 1
      have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
      have hop := A⁻¹.l2_opNorm_mulVec (A.toEuclideanLin e)
      change ‖A⁻¹.toEuclideanLin (A.toEuclideanLin e)‖ ≤ ‖A⁻¹‖ * ‖A.toEuclideanLin e‖ at hop
      rw [hcancel_left, he, h0, zero_mul] at hop
      linarith
    have hlo : ‖A⁻¹‖⁻¹ ≤ mininorm A := by
      obtain ⟨v, hvS, hveq⟩ := exists_sphere_norm_toEuclideanLin_eq_mininorm A
      have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hvS
      have hop := A⁻¹.l2_opNorm_mulVec (A.toEuclideanLin v)
      change ‖A⁻¹.toEuclideanLin (A.toEuclideanLin v)‖ ≤ ‖A⁻¹‖ * ‖A.toEuclideanLin v‖ at hop
      rw [hcancel_left, hv1, hveq] at hop
      exact (inv_le_iff_one_le_mul₀' hnorm_pos).mpr hop
    have hmin_pos : 0 < mininorm A := (inv_pos.mpr hnorm_pos).trans_le hlo
    have hup : mininorm A ≤ ‖A⁻¹‖⁻¹ := by
      rw [le_inv_comm₀ hmin_pos hnorm_pos, Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hmin_pos.le) fun w ↦ ?_
      change ‖A⁻¹.toEuclideanLin w‖ ≤ (mininorm A)⁻¹ * ‖w‖
      have hmul := mininorm_mul_norm_le_norm_toEuclideanLin A (A⁻¹.toEuclideanLin w)
      rw [hcancel_right] at hmul
      exact (le_inv_mul_iff₀ hmin_pos).mpr hmul
    exact le_antisymm hup hlo

/-- The Euclidean `ℓ²` operator norm of `A⁻¹` satisfies
`‖A⁻¹‖ = |A.det|⁻¹ * ‖A.adjugate‖`. -/
theorem l2OpNorm_inv_eq_inv_abs_det_mul_l2OpNorm_adjugate {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A⁻¹‖ = |A.det|⁻¹ * ‖A.adjugate‖ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, norm_smul, Real.norm_eq_abs, abs_inv]

/-- For a nonsingular square real matrix `A` of positive dimension, `0 < ‖A.adjugate‖`. -/
theorem l2OpNorm_adjugate_pos {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.det ≠ 0) :
    0 < ‖A.adjugate‖ := by
  rw [norm_pos_iff]
  intro hadj
  have hmul : A * A.adjugate = A.det • (1 : Matrix (Fin n) (Fin n) ℝ) := Matrix.mul_adjugate A
  rw [hadj, Matrix.mul_zero] at hmul
  have h00 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M 0 0) hmul.symm
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Matrix.zero_apply] at h00
  exact hA h00

/-- For a nonsingular square real matrix `A` of positive dimension,
`mininorm A = |A.det| / ‖A.adjugate‖`. -/
theorem mininorm_eq_abs_det_div_l2OpNorm_adjugate {n : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) :
    mininorm A = |A.det| / ‖A.adjugate‖ := by
  have hadj_pos : 0 < ‖A.adjugate‖ := l2OpNorm_adjugate_pos A hA
  refine eq_div_of_mul_eq hadj_pos.ne' ?_
  rw [mininorm_eq_inv_l2OpNorm_inv A hA, l2OpNorm_inv_eq_inv_abs_det_mul_l2OpNorm_adjugate A]
  field_simp [abs_ne_zero.mpr hA, hadj_pos.ne']

/-- Adjugate lower bound on the mininorm for any square real matrix of positive dimension:
`|A.det| ≤ mininorm A * ‖A.adjugate‖`. -/
theorem abs_det_le_mininorm_mul_l2OpNorm_adjugate {n : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.det| ≤ mininorm A * ‖A.adjugate‖ := by
  rcases eq_or_ne A.det 0 with h0 | hA
  · rw [h0, abs_zero]
    exact mul_nonneg (mininorm_nonneg A) (norm_nonneg _)
  · have hadj_pos : 0 < ‖A.adjugate‖ := l2OpNorm_adjugate_pos A hA
    rw [mininorm_eq_abs_det_div_l2OpNorm_adjugate A hA, div_mul_cancel₀ _ hadj_pos.ne']

/-- For a nonsingular square real matrix `A` of positive dimension,
`|A.det| / ‖A.adjugate‖ ≤ mininorm A`. -/
theorem mininorm_ge_abs_det_div_l2OpNorm_adjugate {n : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) :
    |A.det| / ‖A.adjugate‖ ≤ mininorm A :=
  (div_le_iff₀ (l2OpNorm_adjugate_pos A hA)).mpr (abs_det_le_mininorm_mul_l2OpNorm_adjugate A)

end

/-- The mininorm of `A : Matrix (Fin n) (Fin l) ℝ` equals its `(l - 1)`-th singular value
`A.toEuclideanLin.singularValues (l - 1)`. -/
theorem mininorm_eq_singularValues_last {n l : ℕ} (A : Matrix (Fin n) (Fin l) ℝ) :
    mininorm A = A.toEuclideanLin.singularValues (l - 1) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have hsv0 : A.toEuclideanLin.singularValues (0 - 1) = 0 :=
      A.toEuclideanLin.singularValues_of_finrank_le (by simp)
    rw [mininorm_fin_zero A, hsv0]
  · have : NeZero l := ⟨hl.ne'⟩
    refine (sq_eq_sq₀ (mininorm_nonneg A) (A.toEuclideanLin.singularValues_nonneg (l - 1))).mp ?_
    rw [mininorm_sq_eq_minEigenvalue]
    have hG : (Aᵀ * A).IsHermitian := (posSemidef_transpose_mul_self_rect A).isHermitian
    rw [Matrix.minEigenvalue_eq_isHermitian_minEigenvalue hG,
      hG.minEigenvalue_eq_eigenvalues₀_last]
    have hadj : (LinearMap.adjoint A.toEuclideanLin) ∘ₗ A.toEuclideanLin =
        (Aᵀ * A).toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      ext v i
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    have hsq_sv := A.toEuclideanLin.sq_singularValues_of_lt finrank_euclideanSpace_fin
      (Nat.sub_lt hl one_pos)
    rw [hsq_sv]
    have hcard : Fintype.card (Fin l) = l := Fintype.card_fin l
    have hcast := LinearMap.IsSymmetric.eigenvalues_cast
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hG) finrank_euclideanSpace
      finrank_euclideanSpace_fin hcard
      ⟨Fintype.card (Fin l) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have hcongr := LinearMap.IsSymmetric.eigenvalues_congr hadj
      A.toEuclideanLin.isSymmetric_adjoint_comp_self
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hG) finrank_euclideanSpace_fin
    have hcongr_at := congrFun hcongr ⟨l - 1, Nat.sub_lt hl one_pos⟩
    have hfin_eq :
        Fin.cast hcard ⟨Fintype.card (Fin l) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
          ⟨l - 1, Nat.sub_lt hl one_pos⟩ :=
      Fin.ext (by simp [hcard])
    change (Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace
        ⟨Fintype.card (Fin l) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = _
    rw [hcast, hfin_eq, ← hcongr_at]

/-- For `l ≠ 0`, `mininorm A` equals the minimum of the `l` singular values
`A.toEuclideanLin.singularValues i` over `i : Fin l`. -/
theorem mininorm_eq_inf_singularValues {n l : ℕ} [NeZero l] (A : Matrix (Fin n) (Fin l) ℝ) :
    mininorm A =
      Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin l ↦ A.toEuclideanLin.singularValues i) := by
  rw [mininorm_eq_singularValues_last]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
    exact A.toEuclideanLin.singularValues_antitone (Nat.le_pred_of_lt i.isLt)
  · exact Finset.inf'_le (fun i : Fin l ↦ A.toEuclideanLin.singularValues i)
      (Finset.mem_univ ⟨l - 1, Nat.sub_lt (NeZero.pos l) one_pos⟩)

/-- For `l ≤ n` and `l ≠ 0`, the mininorm of `A` equals the `(l - 1)`-th singular value
in any ordered thin SVD of `A`. -/
theorem mininorm_eq_compactSVD_last {n l : ℕ} [NeZero l] (hln : l ≤ n)
    {D : Matrix.CompactSVD n l (min n l)} {A : Matrix (Fin n) (Fin l) ℝ}
    (hD : D.IsOrderedThinSVD A) :
    mininorm A = D.s ⟨l - 1, lt_min ((Nat.sub_lt (NeZero.pos l) one_pos).trans_le hln)
      (Nat.sub_lt (NeZero.pos l) one_pos)⟩ := by
  rw [hD.singularValues_eq, Fin.val_mk, mininorm_eq_singularValues_last]

/-- For `l ≤ n` and `l ≠ 0`, the mininorm of `A` equals the `(l - 1)`-th singular value
in any full SVD of `A`. -/
theorem mininorm_eq_fullSVD_last {n l : ℕ} [NeZero l] (hln : l ≤ n)
    {D : Matrix.FullSVD n l} {A : Matrix (Fin n) (Fin l) ℝ} (hD : D.IsFullSVD A) :
    mininorm A = D.s ⟨l - 1, lt_min ((Nat.sub_lt (NeZero.pos l) one_pos).trans_le hln)
      (Nat.sub_lt (NeZero.pos l) one_pos)⟩ :=
  mininorm_eq_compactSVD_last hln hD.toOrderedThinSVD

/-- `A.toEuclideanLin` has trivial kernel iff `(Aᵀ * A).det ≠ 0`. -/
theorem ker_toEuclideanLin_eq_bot_iff_det_transpose_mul_self_ne_zero {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    LinearMap.ker A.toEuclideanLin = ⊥ ↔ (Aᵀ * A).det ≠ 0 := by
  rw [← ker_toEuclideanLin_transpose_mul_self, LinearMap.ker_eq_bot]
  have hinj : Function.Injective (Aᵀ * A).toEuclideanLin ↔
      Function.Injective (Aᵀ * A).mulVecLin := by
    refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
    · have h0 : (Aᵀ * A).toEuclideanLin (WithLp.toLp 2 x) =
          (Aᵀ * A).toEuclideanLin (WithLp.toLp 2 y) := by
        apply WithLp.ofLp_injective 2
        simpa only [Matrix.toLpLin_apply, Matrix.mulVecLin_apply] using hxy
      simpa only [WithLp.ofLp_toLp] using congrArg WithLp.ofLp (h h0)
    · apply WithLp.ofLp_injective 2
      exact h (by
        have h0 := congrArg WithLp.ofLp hxy
        simpa only [Matrix.toLpLin_apply, Matrix.mulVecLin_apply] using h0)
  rw [hinj, Matrix.coe_mulVecLin, Matrix.mulVec_injective_iff_isUnit]
  exact (Matrix.isUnit_iff_isUnit_det _).trans isUnit_iff_ne_zero

/-- For `l ≠ 0`, `0 < mininorm A ↔ (Aᵀ * A).det ≠ 0`. -/
theorem mininorm_pos_iff_det_transpose_mul_self_ne_zero {n l : ℕ} [NeZero l]
    (A : Matrix (Fin n) (Fin l) ℝ) :
    0 < mininorm A ↔ (Aᵀ * A).det ≠ 0 :=
  (mininorm_pos_iff_ker_eq_bot A).trans
    (ker_toEuclideanLin_eq_bot_iff_det_transpose_mul_self_ne_zero A)

end GramAndSpectral

end Papers.arxiv_2512_22053
