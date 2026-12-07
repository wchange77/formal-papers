module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Lion, Liang Zhang, Bingcong Li, Niao
   He, "PoLAR: Polar-Decomposed Low-Rank Adapter Representation", arXiv:2506.03133 (v1),
   https://arxiv.org/abs/2506.03133v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Analysis.Matrix.SpectralConcentration
public import PaperLib.Analysis.Matrix.StiefelCanonicalGrad
public import PaperLib.Analysis.Matrix.MatrixSign.PolarFactor
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Definitions for PoLAR: Polar-Decomposed Low-Rank Adapter Representation

Core definitions, algorithms, structural identities, and optimization objectives from Sections 1–3
and Appendix C of Kai Lion, Liang Zhang, Bingcong Li, and Niao He, *PoLAR: Polar-Decomposed
Low-Rank Adapter Representation* (`arXiv:2506.03133v1`), on canonical `Mathlib`, `TauCeti`, and
`PaperLib` matrix carriers inside `namespace Papers.arxiv_2506_03133`.

## Main declarations

* `stableRank`, `rowVec`, `unitRowDir`, `pairwiseRowDist`: stable rank via
  `Matrix.spectralConcentration`, row normalization onto the unit sphere, and Eq. `(1)` directional
  diversity identities and rank-one collapse bounds (`eq.low-directional-diversity`).
* `polarUpdate`, `exists_polarDecomposition_of_le`, `exists_polarFactorization_pair`: Definition 1
  (`def:polar`) and Eq. `(2)` (`eq.polar-para`).
* `asymBMObj`, `asymPolarObj`, `AsymRGDState`, `asymTheta`, `asymE`, `asymF`, `asymRGDStep`,
  `asymRGDIter`: asymmetric factorization objectives `(3)–(4)` (`eq.asym-bm`, `eq.asym-r`) and
  Algorithm 1 (`alg.rgd`, `(5a)–(5c)`).
* `symPolarObj`, `SymRGDState`, `symTheta`, `symG`, `symRGDStep`, `symRGDIter`: symmetric
  factorization objective (`eq.sym-r`) and Algorithm 3 (`alg.rgd-sym`, `(40)–(48)`).
* `skewPart`, `landingPsi`, `infeasibilityPenalty`, `infeasibilityGrad`, `frobeniusDualCLM`,
  `landingField`, `landingLoRAStep`, `hasFDerivAt_infeasibilityPenalty`,
  `inner_landingPsi_mul_infeasibilityGrad`, `landingPsi_mul_eq_half_stiefelCanonicalGrad`:
  Section 3 landing field `(6)` (`eq.landing-field`), Algorithm 2 (`alg:landing-lora`),
  Fréchet gradient of `‖Xᵀ * X - 1‖_F ^ 2`, and exact orthogonality between the Riemannian and
  infeasibility components for every `X : Matrix m r ℝ`.

## Source correspondence

* `main.tex:138-140`: `Matrix.stiefelMatrixSet`, `Matrix.PosSemidef`, `skewPart`.
* `main.tex:165-176`: `stableRank`, `unitRowDir`, `pairwiseRowDist`, `pairwiseRowDist_le_two`,
  `unitRowDir_eq_svd_sum`, `unitRowDir_eq_sign_col_of_rank_one`.
* `main.tex:186-191`: `exists_polarDecomposition_of_le`,
  `exists_polarFactorization_pair`.
* `main.tex:199-201`: `polarUpdate`.
* `main.tex:212-261`:
  `asymBMObj`, `asymPolarObj`, `asymTheta`, `asymE`, `asymF`, `asymRGDStep`, `asymRGDIter`.
* `main.tex:340-366`: `landingPsi`,
  `infeasibilityPenalty`, `infeasibilityGrad`, `frobeniusDualCLM`, `landingField`,
  `landingLoRAStep`, `hasFDerivAt_infeasibilityPenalty`, `inner_landingPsi_mul_infeasibilityGrad`.
* `appendix/proofs-symmetric-mf.tex:7-51`:
  `symPolarObj`, `symTheta`, `symG`, `symRGDStep`, `symRGDIter`.

## Formalization Notes

None in the definitions covered by this module; see `README.md#formalization-notes` for
the two discrepancies verified in Appendix A.2 and Appendix B.3.
-/

public section

noncomputable section

open Matrix
open scoped MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2506_03133

/-! ### 1. Stable Rank and Directional Diversity (`main.tex` §2.1, Eq. `(1)`) -/

section StableRankAndDiversity

/-- Stable rank `sr(ΔW) = ‖ΔW‖_F^2 / ‖ΔW‖_op^2 = (Matrix.spectralConcentration ΔW)⁻¹`
(equal to `0` when `ΔW = 0`). -/
def stableRank {m n : Type*} [Fintype m] [Fintype n] (W : Matrix m n ℝ) : ℝ :=
  (W.spectralConcentration)⁻¹

theorem stableRank_def {m n : Type*} [Fintype m] [Fintype n] (W : Matrix m n ℝ) :
    stableRank W = (W.spectralConcentration)⁻¹ := by rfl

@[simp]
theorem stableRank_zero {m n : Type*} [Fintype m] [Fintype n] :
    stableRank (0 : Matrix m n ℝ) = 0 := by
  simp [stableRank_def]

theorem stableRank_eq_frobenius_sq_div_l2_opNorm_sq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (W : Matrix m n ℝ) :
    stableRank W = ‖W‖ ^ 2 / (open scoped Matrix.Norms.L2Operator in ‖W‖ ^ 2) := by
  rw [stableRank_def, Matrix.spectralConcentration_eq_l2_opNorm_sq_div_frobenius_norm_sq, inv_div]

theorem one_le_stableRank {m n : Type*} [Fintype m] [Fintype n] {W : Matrix m n ℝ}
    (hW : W ≠ 0) : 1 ≤ stableRank W := by
  rw [stableRank_def]
  exact (one_le_inv₀ (W.spectralConcentration_pos_iff.mpr hW)).mpr W.spectralConcentration_le_one

theorem stableRank_le_rank {m n : Type*} [Fintype m] [Fintype n] {W : Matrix m n ℝ}
    (hW : W ≠ 0) : stableRank W ≤ (W.rank : ℝ) := by
  classical
  have hrank_pos : 0 < W.rank := by
    refine Nat.pos_of_ne_zero fun hr ↦ hW (Matrix.ext fun i j ↦ ?_)
    have hbot : LinearMap.range W.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp (by simpa [Matrix.rank] using hr)
    have hmem : W.col j ∈ LinearMap.range W.mulVecLin := ⟨Pi.single j 1, by ext k; simp⟩
    rw [hbot] at hmem
    exact congrFun hmem i
  have hr : (0 : ℝ) < (W.rank : ℝ) := Nat.cast_pos.mpr hrank_pos
  rw [stableRank_def, inv_le_comm₀ (W.spectralConcentration_pos_iff.mpr hW) hr]
  simpa only [one_div] using Matrix.inv_rank_le_spectralConcentration hW

/-- Row vector `w_i ∈ EuclideanSpace ℝ n` of a matrix `W : Matrix m n ℝ`. -/
def rowVec {m n : Type*} (W : Matrix m n ℝ) (i : m) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (fun j ↦ W i j)

theorem rowVec_def {m n : Type*} (W : Matrix m n ℝ) (i : m) :
    rowVec W i = WithLp.toLp 2 (fun j ↦ W i j) := by rfl

@[simp]
theorem rowVec_apply {m n : Type*} (W : Matrix m n ℝ) (i : m) (j : n) :
    (rowVec W i).ofLp j = W i j := by rfl

/-- Unit-sphere projection `w_i / ‖w_i‖` of the `i`-th row of `W` (defined as `0` if `w_i = 0`). -/
def unitRowDir {m n : Type*} [Fintype n] (W : Matrix m n ℝ) (i : m) : EuclideanSpace ℝ n :=
  ‖rowVec W i‖⁻¹ • rowVec W i

theorem unitRowDir_def {m n : Type*} [Fintype n] (W : Matrix m n ℝ) (i : m) :
    unitRowDir W i = ‖rowVec W i‖⁻¹ • rowVec W i := by rfl

theorem norm_unitRowDir_of_ne_zero {m n : Type*} [Fintype n] {W : Matrix m n ℝ} {i : m}
    (hi : rowVec W i ≠ 0) : ‖unitRowDir W i‖ = 1 := by
  rw [unitRowDir_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi)]

/-- Pairwise Euclidean distance between normalized row directions of `W`. -/
def pairwiseRowDist {m n : Type*} [Fintype n] (W : Matrix m n ℝ) (i₁ i₂ : m) : ℝ :=
  ‖unitRowDir W i₁ - unitRowDir W i₂‖

theorem pairwiseRowDist_def {m n : Type*} [Fintype n] (W : Matrix m n ℝ) (i₁ i₂ : m) :
    pairwiseRowDist W i₁ i₂ = ‖unitRowDir W i₁ - unitRowDir W i₂‖ := by rfl

/-- Normalized pairwise row distances always lie in `[0, 2]`. -/
theorem pairwiseRowDist_mem_Icc {m n : Type*} [Fintype n] {W : Matrix m n ℝ} {i₁ i₂ : m}
    (h₁ : rowVec W i₁ ≠ 0) (h₂ : rowVec W i₂ ≠ 0) :
    pairwiseRowDist W i₁ i₂ ∈ Set.Icc (0 : ℝ) 2 := by
  refine ⟨norm_nonneg _, (norm_sub_le _ _).trans ?_⟩
  rw [norm_unitRowDir_of_ne_zero h₁, norm_unitRowDir_of_ne_zero h₂]; norm_num

/-- Exact compact-SVD expansion of the unit-normalized `i`-th row direction (`main.tex` Eq. `(1)`):
`unitRowDir W i = (√(∑ j, (σ j * U i j)^2))⁻¹ • ∑ j, (σ j * U i j) • v_j`. -/
theorem unitRowDir_eq_svd_sum {m n r : ℕ} {W : Matrix (Fin m) (Fin n) ℝ}
    {D : CompactSVD m n r} (hD : D.IsCompactSVD W) (i : Fin m) :
    unitRowDir W i =
      (Real.sqrt (∑ j : Fin r, D.s j ^ 2 * D.U i j ^ 2))⁻¹ •
        ∑ j : Fin r, (D.s j * D.U i j) • WithLp.toLp 2 (fun k ↦ D.V k j) := by
  have hrow : rowVec W i =
      ∑ j : Fin r, (D.s j * D.U i j) • WithLp.toLp 2 (fun k ↦ D.V k j) := by
    ext k
    simp only [rowVec_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul]
    rw [hD.2.2.2, CompactSVD.eval_apply]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hV_ortho : Orthonormal ℝ (fun j : Fin r ↦ WithLp.toLp 2 (fun k ↦ D.V k j)) := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using
      hD.dotProduct_col_V j₁ j₂
  have hnorm_sq : ‖rowVec W i‖ ^ 2 = ∑ j : Fin r, D.s j ^ 2 * D.U i j ^ 2 := by
    rw [hrow, ← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp hV_ortho]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      conj_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hnorm : ‖rowVec W i‖ = Real.sqrt (∑ j : Fin r, D.s j ^ 2 * D.U i j ^ 2) := by
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [unitRowDir_def, hnorm, hrow]

/-- Under rank-1 collapse (`σ_j = 0` for `j ≠ 0`), every nonzero row direction aligns with
`sign (σ_0 * U_{i,0}) • v_0` (`main.tex` Eq. `(1)`). -/
theorem unitRowDir_eq_sign_col_of_rank_one {m n r : ℕ} (hr : 0 < r)
    {W : Matrix (Fin m) (Fin n) ℝ} {D : CompactSVD m n r} (hD : D.IsCompactSVD W)
    (h1 : ∀ j : Fin r, j ≠ ⟨0, hr⟩ → D.s j = 0) {i : Fin m} (hi : rowVec W i ≠ 0) :
    unitRowDir W i =
      Real.sign (D.s ⟨0, hr⟩ * D.U i ⟨0, hr⟩) • WithLp.toLp 2 (fun k ↦ D.V k ⟨0, hr⟩) := by
  let j0 : Fin r := ⟨0, hr⟩
  have hsum : (∑ j : Fin r, (D.s j * D.U i j) • WithLp.toLp 2 (fun k ↦ D.V k j)) =
      (D.s j0 * D.U i j0) • WithLp.toLp 2 (fun k ↦ D.V k j0) := by
    refine Finset.sum_eq_single j0 (fun j _ hj ↦ by simp [h1 j hj]) (fun h ↦ by simp at h)
  have hsq : ∑ j : Fin r, D.s j ^ 2 * D.U i j ^ 2 = (D.s j0 * D.U i j0) ^ 2 := by
    rw [Finset.sum_eq_single j0 (fun j _ hj ↦ by simp [h1 j hj]) (fun h ↦ by simp at h)]
    ring
  have hcoef : D.s j0 * D.U i j0 ≠ 0 := by
    intro h0
    apply hi
    have hns : ‖rowVec W i‖ ^ 2 = 0 := by
      have hrow : rowVec W i = (D.s j0 * D.U i j0) • WithLp.toLp 2 (fun k ↦ D.V k j0) := by
        ext k
        simp only [rowVec_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        rw [hD.2.2.2, CompactSVD.eval_apply,
          Finset.sum_eq_single j0 (fun j _ hj ↦ by simp [h1 j hj]) (fun hn ↦ by simp at hn)]
        ring
      rw [hrow, h0, zero_smul, norm_zero, zero_pow two_ne_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hns)
  rw [unitRowDir_eq_svd_sum hD i, hsq, hsum, Real.sqrt_sq_eq_abs, smul_smul]
  rcases lt_trichotomy (D.s j0 * D.U i j0) 0 with hlt | h0 | hgt
  · rw [abs_of_neg hlt, inv_neg, neg_mul, inv_mul_cancel₀ hcoef, Real.sign_of_neg hlt, neg_smul,
      one_smul]
  · exact (hcoef h0).elim
  · rw [abs_of_pos hgt, inv_mul_cancel₀ hcoef, Real.sign_of_pos hgt, one_smul]

end StableRankAndDiversity

/-! ### 2. Polar Decomposition and PoLAR Parameterization (`def:polar`, `eq.polar-para`) -/

section PolarDecomposition

/-- **PoLAR parameterization** (`main.tex` Eq. `(2)`): `ΔW = X * Θ * Yᵀ`. -/
def polarUpdate {m n r : Type*} [Fintype r] (X : Matrix m r ℝ) (Θ : Matrix r r ℝ)
    (Y : Matrix n r ℝ) : Matrix m n ℝ :=
  X * Θ * Yᵀ

theorem polarUpdate_def {m n r : Type*} [Fintype r] (X : Matrix m r ℝ) (Θ : Matrix r r ℝ)
    (Y : Matrix n r ℝ) : polarUpdate X Θ Y = X * Θ * Yᵀ := by rfl

@[simp]
theorem polarUpdate_apply {m n r : Type*} [Fintype r] (X : Matrix m r ℝ) (Θ : Matrix r r ℝ)
    (Y : Matrix n r ℝ) (i : m) (j : n) :
    polarUpdate X Θ Y i j = ∑ a : r, ∑ b : r, X i a * Θ a b * Y j b := by
  simp only [polarUpdate_def, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Single-factor polar decomposition (`def:polar`): every real `m × r` matrix `Z` with `r ≤ m`
factors as `Z = X * Θ` with `X ∈ stiefelMatrixSet (Fin m) (Fin r)` and `Θ.PosSemidef`. -/
theorem exists_polarDecomposition_of_le {m r : ℕ} (hr : r ≤ m) (Z : Matrix (Fin m) (Fin r) ℝ) :
    ∃ (X : Matrix (Fin m) (Fin r) ℝ) (Θ : Matrix (Fin r) (Fin r) ℝ),
      X ∈ stiefelMatrixSet (Fin m) (Fin r) ∧ Θ.PosSemidef ∧ Z = X * Θ := by
  obtain ⟨D, hU, hV, hs, -, hZ⟩ := Matrix.exists_fullSVD Z
  let U_sub : Matrix (Fin m) (Fin r) ℝ := D.U.submatrix id (Fin.castLE hr)
  let σ_r : Fin r → ℝ := fun k ↦ D.s (Fin.castLE (Nat.le_min.mpr ⟨hr, le_rfl⟩) k)
  let X : Matrix (Fin m) (Fin r) ℝ := U_sub * D.Vᵀ
  let Θ : Matrix (Fin r) (Fin r) ℝ := D.V * Matrix.diagonal σ_r * D.Vᵀ
  have hUgram : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  have hVgram : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hV
  have hVVt : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hV
  have hU_sub_gram : U_subᵀ * U_sub = 1 := by
    ext a b
    have hab := congrFun (congrFun hUgram (Fin.castLE hr a)) (Fin.castLE hr b)
    simp only [U_sub, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply] at hab ⊢
    simpa only [(Fin.castLE_injective hr).eq_iff] using hab
  have hX_mem : X ∈ stiefelMatrixSet (Fin m) (Fin r) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    calc Xᵀ * X
        = (D.V * U_subᵀ) * (U_sub * D.Vᵀ) := by
          simp only [X, Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = D.V * (U_subᵀ * U_sub) * D.Vᵀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU_sub_gram, Matrix.mul_one, hVVt]
  have hΘ_psd : Θ.PosSemidef := by
    have hdiag : (Matrix.diagonal σ_r).PosSemidef := Matrix.PosSemidef.diagonal fun k ↦ hs _
    simpa only [Θ, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hdiag.mul_mul_conjTranspose_same D.V
  have hU_sig : U_sub * Matrix.diagonal σ_r = D.U * D.sigmaMatrix := by
    ext i j
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, FullSVD.sigmaMatrix_apply, U_sub, σ_r, Matrix.submatrix_apply,
      id_eq]
    symm
    rw [Finset.sum_eq_single (Fin.castLE hr j)]
    · simp only [Fin.val_castLE, ↓reduceDIte, mul_eq_mul_left_iff]; left; rfl
    · intro k _ hk
      split_ifs with hkj
      · exact False.elim (hk (Fin.ext hkj))
      · simp
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hXΘ : X * Θ = D.eval := by
    calc X * Θ
        = (U_sub * D.Vᵀ) * (D.V * Matrix.diagonal σ_r * D.Vᵀ) := rfl
      _ = U_sub * (D.Vᵀ * D.V) * Matrix.diagonal σ_r * D.Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = (U_sub * Matrix.diagonal σ_r) * D.Vᵀ := by
          rw [hVgram, Matrix.mul_one]
      _ = (D.U * D.sigmaMatrix) * D.Vᵀ := by rw [hU_sig]
      _ = D.eval := by rw [FullSVD.eval_def]
  exact ⟨X, Θ, hX_mem, hΘ_psd, hZ.trans hXΘ.symm⟩

/-- **Definition 1 (Polar Decomposition, `def:polar`)**: given `Z₁ ∈ ℝ^{m×r}` (`r ≤ m`) and
`Z₂ ∈ ℝ^{n×r}` (`r ≤ n`), there exist `X ∈ St(m, r)`, `Y ∈ St(n, r)`, and PSD `Θ₁, Θ₂ ∈ ℝ^{r×r}`
such that `Z₁ = X * Θ₁` and `Z₂ = Y * Θ₂` (hence `Z₁ * Z₂ᵀ = polarUpdate X (Θ₁ * Θ₂ᵀ) Y`). -/
theorem exists_polarFactorization_pair {m n r : ℕ} (hm : r ≤ m) (hn : r ≤ n)
    (Z₁ : Matrix (Fin m) (Fin r) ℝ) (Z₂ : Matrix (Fin n) (Fin r) ℝ) :
    ∃ (X : Matrix (Fin m) (Fin r) ℝ) (Y : Matrix (Fin n) (Fin r) ℝ)
      (Θ₁ Θ₂ : Matrix (Fin r) (Fin r) ℝ),
      X ∈ stiefelMatrixSet (Fin m) (Fin r) ∧ Y ∈ stiefelMatrixSet (Fin n) (Fin r) ∧
      Θ₁.PosSemidef ∧ Θ₂.PosSemidef ∧ Z₁ = X * Θ₁ ∧ Z₂ = Y * Θ₂ ∧
      Z₁ * Z₂ᵀ = polarUpdate X (Θ₁ * Θ₂ᵀ) Y := by
  obtain ⟨X, Θ₁, hX, hΘ₁, hZ₁⟩ := exists_polarDecomposition_of_le hm Z₁
  obtain ⟨Y, Θ₂, hY, hΘ₂, hZ₂⟩ := exists_polarDecomposition_of_le hn Z₂
  refine ⟨X, Y, Θ₁, Θ₂, hX, hY, hΘ₁, hΘ₂, hZ₁, hZ₂, ?_⟩
  rw [hZ₁, hZ₂, Matrix.transpose_mul, polarUpdate_def]
  simp only [Matrix.mul_assoc]

end PolarDecomposition

/-! ### 3. Matrix Factorization Objectives and RGD Algorithms (`alg.rgd`, `alg.rgd-sym`) -/

section MatrixFactorizationAlgorithms

/-- Asymmetric Burer–Monteiro objective (`main.tex` Eq. `(3)`):
`(1 / 2) * ‖Z₁ * Z₂ᵀ - A‖_F^2`. -/
def asymBMObj {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix m n ℝ) (Z₁ : Matrix m r ℝ) (Z₂ : Matrix n r ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖Z₁ * Z₂ᵀ - A‖ ^ 2

theorem asymBMObj_def {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix m n ℝ) (Z₁ : Matrix m r ℝ) (Z₂ : Matrix n r ℝ) :
    asymBMObj A Z₁ Z₂ = (1 / 2 : ℝ) * ‖Z₁ * Z₂ᵀ - A‖ ^ 2 := by rfl

/-- Asymmetric PoLAR matrix factorization objective (`main.tex` Eq. `(4)`):
`f(X, Y, Θ) = (1 / 2) * ‖X * Θ * Yᵀ - A‖_F^2`. -/
def asymPolarObj {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix m n ℝ) (X : Matrix m r ℝ) (Y : Matrix n r ℝ) (Θ : Matrix r r ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖polarUpdate X Θ Y - A‖ ^ 2

theorem asymPolarObj_def {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix m n ℝ) (X : Matrix m r ℝ) (Y : Matrix n r ℝ) (Θ : Matrix r r ℝ) :
    asymPolarObj A X Y Θ = (1 / 2 : ℝ) * ‖X * Θ * Yᵀ - A‖ ^ 2 := by rfl

/-- State `(X_t, Y_t, Θ_{t-1})` maintained across iterations of Algorithm 1 (`alg.rgd`). -/
@[ext]
structure AsymRGDState (m n r : Type*) where
  /-- Current left directional factor `X_t`. -/
  X : Matrix m r ℝ
  /-- Current right directional factor `Y_t`. -/
  Y : Matrix n r ℝ
  /-- Previous scale factor `Θ_{t-1}` (used when `γ ≠ 1`). -/
  Θ_prev : Matrix r r ℝ

/-- Scale matrix `Θ_t = (1 - γ) • Θ_{t-1} + γ • (X_tᵀ * A * Y_t)` at step `t` (`eq.update-theta`).
-/
def asymTheta {m n r : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (γ : ℝ) (s : AsymRGDState m n r) : Matrix r r ℝ :=
  (1 - γ) • s.Θ_prev + γ • (s.Xᵀ * A * s.Y)

theorem asymTheta_def {m n r : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (γ : ℝ) (s : AsymRGDState m n r) :
    asymTheta A γ s = (1 - γ) • s.Θ_prev + γ • (s.Xᵀ * A * s.Y) := by rfl

@[simp]
theorem asymTheta_one {m n r : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (s : AsymRGDState m n r) :
    asymTheta A 1 s = s.Xᵀ * A * s.Y := by
  simp [asymTheta_def]

/-- Riemannian gradient `E_t = -(1 - X_t * X_tᵀ) * A * Y_t * Θ_tᵀ` for `X_t` (`alg.rgd`). -/
def asymE {m n r : Type*} [Fintype m] [Fintype n] [Fintype r] [DecidableEq m]
    (A : Matrix m n ℝ) (X : Matrix m r ℝ) (Y : Matrix n r ℝ) (Θ : Matrix r r ℝ) : Matrix m r ℝ :=
  -((1 : Matrix m m ℝ) - X * Xᵀ) * A * Y * Θᵀ

theorem asymE_def {m n r : Type*} [Fintype m] [Fintype n] [Fintype r] [DecidableEq m]
    (A : Matrix m n ℝ) (X : Matrix m r ℝ) (Y : Matrix n r ℝ) (Θ : Matrix r r ℝ) :
    asymE A X Y Θ = -((1 : Matrix m m ℝ) - X * Xᵀ) * A * Y * Θᵀ := by rfl

/-- Riemannian gradient `F_t = -(1 - Y_t * Y_tᵀ) * Aᵀ * X_t * Θ_t` for `Y_t` (`alg.rgd`). -/
def asymF {m n r : Type*} [Fintype m] [Fintype n] [Fintype r] [DecidableEq n]
    (A : Matrix m n ℝ) (X : Matrix m r ℝ) (Y : Matrix n r ℝ) (Θ : Matrix r r ℝ) : Matrix n r ℝ :=
  -((1 : Matrix n n ℝ) - Y * Yᵀ) * Aᵀ * X * Θ

theorem asymF_def {m n r : Type*} [Fintype m] [Fintype n] [Fintype r] [DecidableEq n]
    (A : Matrix m n ℝ) (X : Matrix m r ℝ) (Y : Matrix n r ℝ) (Θ : Matrix r r ℝ) :
    asymF A X Y Θ = -((1 : Matrix n n ℝ) - Y * Yᵀ) * Aᵀ * X * Θ := by rfl

/-- Polar retraction update `(Z - η * D) * (CFC.sqrt (1 + η^2 • (Dᵀ * D)))⁻¹` (`eq.update-x`). -/
def polarRetractStep {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (η : ℝ) (Z D : Matrix m r ℝ) : Matrix m r ℝ :=
  (Z - η • D) * (CFC.sqrt ((1 : Matrix r r ℝ) + (η ^ 2) • (Dᵀ * D)))⁻¹

theorem polarRetractStep_def {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (η : ℝ) (Z D : Matrix m r ℝ) :
    polarRetractStep η Z D =
      (Z - η • D) * (CFC.sqrt ((1 : Matrix r r ℝ) + (η ^ 2) • (Dᵀ * D)))⁻¹ := by rfl

/-- One iteration of Algorithm 1 (`alg.rgd`, Eqs. `(5a)–(5c)`). -/
def asymRGDStep {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq m] [DecidableEq n] [DecidableEq r]
    (A : Matrix m n ℝ) (η γ : ℝ) (s : AsymRGDState m n r) : AsymRGDState m n r :=
  let Θ := asymTheta A γ s
  let E := asymE A s.X s.Y Θ
  let F := asymF A s.X s.Y Θ
  ⟨polarRetractStep η s.X E, polarRetractStep η s.Y F, Θ⟩

theorem asymRGDStep_def {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq m] [DecidableEq n] [DecidableEq r]
    (A : Matrix m n ℝ) (η γ : ℝ) (s : AsymRGDState m n r) :
    asymRGDStep A η γ s =
      let Θ := asymTheta A γ s
      ⟨polarRetractStep η s.X (asymE A s.X s.Y Θ),
        polarRetractStep η s.Y (asymF A s.X s.Y Θ), Θ⟩ := by rfl

/-- Iterate sequence of Algorithm 1 (`alg.rgd`) starting from `(X₀, Y₀, Θ_init)`. -/
def asymRGDIter {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq m] [DecidableEq n] [DecidableEq r]
    (A : Matrix m n ℝ) (η γ : ℝ) (s₀ : AsymRGDState m n r) : ℕ → AsymRGDState m n r
  | 0 => s₀
  | t + 1 => asymRGDStep A η γ (asymRGDIter A η γ s₀ t)

@[simp]
theorem asymRGDIter_zero {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq m] [DecidableEq n] [DecidableEq r]
    (A : Matrix m n ℝ) (η γ : ℝ) (s₀ : AsymRGDState m n r) :
    asymRGDIter A η γ s₀ 0 = s₀ := by rfl

@[simp]
theorem asymRGDIter_succ {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq m] [DecidableEq n] [DecidableEq r]
    (A : Matrix m n ℝ) (η γ : ℝ) (s₀ : AsymRGDState m n r) (t : ℕ) :
    asymRGDIter A η γ s₀ (t + 1) = asymRGDStep A η γ (asymRGDIter A η γ s₀ t) := by rfl

/-- Symmetric PoLAR matrix factorization objective (`eq.sym-r`):
`f_sym(X, Θ) = (1 / 2) * ‖X * Θ * Xᵀ - B‖_F^2`. -/
def symPolarObj {m r : Type*} [Fintype m] [Fintype r]
    (B : Matrix m m ℝ) (X : Matrix m r ℝ) (Θ : Matrix r r ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖X * Θ * Xᵀ - B‖ ^ 2

theorem symPolarObj_def {m r : Type*} [Fintype m] [Fintype r]
    (B : Matrix m m ℝ) (X : Matrix m r ℝ) (Θ : Matrix r r ℝ) :
    symPolarObj B X Θ = (1 / 2 : ℝ) * ‖X * Θ * Xᵀ - B‖ ^ 2 := by rfl

/-- State `(X_t, Θ_{t-1})` maintained across iterations of symmetric RGD (`alg.rgd-sym`). -/
@[ext]
structure SymRGDState (m r : Type*) where
  /-- Current directional factor `X_t`. -/
  X : Matrix m r ℝ
  /-- Previous scale factor `Θ_{t-1}`. -/
  Θ_prev : Matrix r r ℝ

/-- Symmetric scale update `Θ_t = (1 - γ) • Θ_{t-1} + γ • (X_tᵀ * B * X_t)` (`eq.update-theta-sym`).
-/
def symTheta {m r : Type*} [Fintype m]
    (B : Matrix m m ℝ) (γ : ℝ) (s : SymRGDState m r) : Matrix r r ℝ :=
  (1 - γ) • s.Θ_prev + γ • (s.Xᵀ * B * s.X)

theorem symTheta_def {m r : Type*} [Fintype m]
    (B : Matrix m m ℝ) (γ : ℝ) (s : SymRGDState m r) :
    symTheta B γ s = (1 - γ) • s.Θ_prev + γ • (s.Xᵀ * B * s.X) := by rfl

@[simp]
theorem symTheta_one {m r : Type*} [Fintype m]
    (B : Matrix m m ℝ) (s : SymRGDState m r) :
    symTheta B 1 s = s.Xᵀ * B * s.X := by
  simp [symTheta_def]

/-- Symmetric Riemannian gradient `G_t = -(1 - X_t * X_tᵀ) * B * X_t * X_tᵀ * B * X_t`
(`eq.rgrad-x-sym`). -/
def symG {m r : Type*} [Fintype m] [Fintype r] [DecidableEq m]
    (B : Matrix m m ℝ) (X : Matrix m r ℝ) : Matrix m r ℝ :=
  -((1 : Matrix m m ℝ) - X * Xᵀ) * B * X * Xᵀ * B * X

theorem symG_def {m r : Type*} [Fintype m] [Fintype r] [DecidableEq m]
    (B : Matrix m m ℝ) (X : Matrix m r ℝ) :
    symG B X = -((1 : Matrix m m ℝ) - X * Xᵀ) * B * X * Xᵀ * B * X := by rfl

/-- One iteration of Algorithm 3 (`alg.rgd-sym`, Eqs. `(40)–(48)`). -/
def symRGDStep {m r : Type*} [Fintype m] [Fintype r] [DecidableEq m] [DecidableEq r]
    (B : Matrix m m ℝ) (η γ : ℝ) (s : SymRGDState m r) : SymRGDState m r :=
  ⟨polarRetractStep η s.X (symG B s.X), symTheta B γ s⟩

theorem symRGDStep_def {m r : Type*} [Fintype m] [Fintype r] [DecidableEq m] [DecidableEq r]
    (B : Matrix m m ℝ) (η γ : ℝ) (s : SymRGDState m r) :
    symRGDStep B η γ s = ⟨polarRetractStep η s.X (symG B s.X), symTheta B γ s⟩ := by rfl

/-- Iterate sequence of symmetric RGD (`alg.rgd-sym`). -/
def symRGDIter {m r : Type*} [Fintype m] [Fintype r] [DecidableEq m] [DecidableEq r]
    (B : Matrix m m ℝ) (η γ : ℝ) (s₀ : SymRGDState m r) : ℕ → SymRGDState m r
  | 0 => s₀
  | t + 1 => symRGDStep B η γ (symRGDIter B η γ s₀ t)

@[simp]
theorem symRGDIter_zero {m r : Type*} [Fintype m] [Fintype r] [DecidableEq m] [DecidableEq r]
    (B : Matrix m m ℝ) (η γ : ℝ) (s₀ : SymRGDState m r) :
    symRGDIter B η γ s₀ 0 = s₀ := by rfl

@[simp]
theorem symRGDIter_succ {m r : Type*} [Fintype m] [Fintype r] [DecidableEq m] [DecidableEq r]
    (B : Matrix m m ℝ) (η γ : ℝ) (s₀ : SymRGDState m r) (t : ℕ) :
    symRGDIter B η γ s₀ (t + 1) = symRGDStep B η γ (symRGDIter B η γ s₀ t) := by rfl

end MatrixFactorizationAlgorithms

/-! ### 4. Landing Field & Retraction-Free PoLAR Update (`eq.landing-field`, `alg:landing-lora`) -/

section LandingField

/-- Skew-symmetric part `Skew(M) = (1 / 2) • (M - Mᵀ)` (`main.tex:139`). -/
def skewPart {m : Type*} (M : Matrix m m ℝ) : Matrix m m ℝ :=
  (1 / 2 : ℝ) • (M - Mᵀ)

theorem skewPart_def {m : Type*} (M : Matrix m m ℝ) :
    skewPart M = (1 / 2 : ℝ) • (M - Mᵀ) := by rfl

@[simp]
theorem transpose_skewPart {m : Type*} (M : Matrix m m ℝ) :
    (skewPart M)ᵀ = -skewPart M := by
  ext i j; simp [skewPart_def]; ring

/-- Landing Riemannian factor `ψ(X) = Skew(G * Xᵀ)` for Euclidean gradient `G`
(`main.tex:364`). -/
def landingPsi {m r : Type*} [Fintype r] (G X : Matrix m r ℝ) : Matrix m m ℝ :=
  skewPart (G * Xᵀ)

theorem landingPsi_def {m r : Type*} [Fintype r] (G X : Matrix m r ℝ) :
    landingPsi G X = skewPart (G * Xᵀ) := by rfl

/-- Stiefel infeasibility penalty `N(X) = ‖Xᵀ * X - 1‖_F^2` (`main.tex:364`). -/
def infeasibilityPenalty {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (X : Matrix m r ℝ) : ℝ :=
  ‖Xᵀ * X - 1‖ ^ 2

theorem infeasibilityPenalty_def {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (X : Matrix m r ℝ) : infeasibilityPenalty X = ‖Xᵀ * X - 1‖ ^ 2 := by rfl

@[simp]
theorem infeasibilityPenalty_eq_zero_iff {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    {X : Matrix m r ℝ} : infeasibilityPenalty X = 0 ↔ X ∈ stiefelMatrixSet m r := by
  rw [infeasibilityPenalty_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero,
    Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]

/-- Euclidean gradient `∇N(X) = 4 • (X * (Xᵀ * X - 1))` of `infeasibilityPenalty` (`main.tex:364`).
-/
def infeasibilityGrad {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (X : Matrix m r ℝ) : Matrix m r ℝ :=
  (4 : ℝ) • (X * (Xᵀ * X - 1))

theorem infeasibilityGrad_def {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (X : Matrix m r ℝ) : infeasibilityGrad X = (4 : ℝ) • (X * (Xᵀ * X - 1)) := by rfl

/-- Continuous linear functional `H ↦ ∑ i, ∑ j, A i j * H i j` representing the Frobenius
pairing `⟪A, H⟫` on `Matrix.frobeniusNormedSpace` without needing `InnerProductSpace`. -/
def frobeniusDualCLM {m r : Type*} [Fintype m] [Fintype r] (A : Matrix m r ℝ) :
    Matrix m r ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.mk
    { toFun := fun H ↦ ∑ i : m, ∑ j : r, A i j * H i j
      map_add' := fun H₁ H₂ ↦ by
        simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c H ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring }
    (by fun_prop)

theorem frobeniusDualCLM_def {m r : Type*} [Fintype m] [Fintype r] (A : Matrix m r ℝ) :
    (frobeniusDualCLM A : Matrix m r ℝ → ℝ) = fun H ↦ ∑ i : m, ∑ j : r, A i j * H i j := by rfl

@[simp]
theorem frobeniusDualCLM_apply {m r : Type*} [Fintype m] [Fintype r] (A H : Matrix m r ℝ) :
    frobeniusDualCLM A H = ∑ i : m, ∑ j : r, A i j * H i j := by rfl

theorem frobeniusDualCLM_eq_inner {m r : Type*} [Fintype m] [Fintype r] (A H : Matrix m r ℝ) :
    frobeniusDualCLM A H = ⟪A, H⟫ :=
  (Matrix.frobenius_real_inner_eq_sum_mul A H).symm

/-- Exact Fréchet derivative of `infeasibilityPenalty` at `X`, represented in the Frobenius
pairing by `infeasibilityGrad X`. -/
theorem hasFDerivAt_infeasibilityPenalty {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (X : Matrix m r ℝ) :
    HasFDerivAt (infeasibilityPenalty (m := m) (r := r))
      (frobeniusDualCLM (infeasibilityGrad X)) X := by
  let coord : m → r → (Matrix m r ℝ →L[ℝ] ℝ) := fun k i ↦
    ContinuousLinearMap.mk
      { toFun := fun H ↦ H k i
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      ((continuous_apply i).comp (continuous_apply k))
  have hcoord : ∀ k i, HasFDerivAt (fun Z : Matrix m r ℝ ↦ Z k i) (coord k i) X :=
    fun k i ↦ (coord k i).hasFDerivAt
  have hterm : ∀ i j : r, HasFDerivAt
      (fun Z : Matrix m r ℝ ↦ ((∑ k : m, Z k i * Z k j) - (if i = j then (1 : ℝ) else 0)) ^ 2)
      ((((∑ k : m, X k i * X k j) - (if i = j then (1 : ℝ) else 0)) •
          ∑ k : m, ((X k i) • coord k j + (X k j) • coord k i)) +
        (((∑ k : m, X k i * X k j) - (if i = j then (1 : ℝ) else 0)) •
          ∑ k : m, ((X k i) • coord k j + (X k j) • coord k i))) X := by
    intro i j
    have hsum : HasFDerivAt (fun Z : Matrix m r ℝ ↦ ∑ k : m, Z k i * Z k j)
        (∑ k : m, ((X k i) • coord k j + (X k j) • coord k i)) X :=
      HasFDerivAt.fun_sum fun k _ ↦ (hcoord k i).mul (hcoord k j)
    have hsub : HasFDerivAt
        (fun Z : Matrix m r ℝ ↦ (∑ k : m, Z k i * Z k j) - (if i = j then (1 : ℝ) else 0))
        (∑ k : m, ((X k i) • coord k j + (X k j) • coord k i)) X :=
      hsum.sub_const _
    have hsq : (fun Z : Matrix m r ℝ ↦
          ((∑ k : m, Z k i * Z k j) - (if i = j then (1 : ℝ) else 0)) ^ 2) =
        fun Z ↦ ((∑ k : m, Z k i * Z k j) - (if i = j then (1 : ℝ) else 0)) *
          ((∑ k : m, Z k i * Z k j) - (if i = j then (1 : ℝ) else 0)) :=
      funext fun Z ↦ sq _
    rw [hsq]
    exact hsub.mul hsub
  have hsum_all := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hterm i j
  have hfun : (fun Z : Matrix m r ℝ ↦ ∑ i : r, ∑ j : r,
      ((∑ k : m, Z k i * Z k j) - (if i = j then (1 : ℝ) else 0)) ^ 2) =
      infeasibilityPenalty (m := m) (r := r) := by
    funext Z
    rw [infeasibilityPenalty_def, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, sq]
  rw [hfun] at hsum_all
  refine hsum_all.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  have hcoord_apply : ∀ k i, coord k i H = H k i := fun _ _ ↦ rfl
  change (∑ i : r, ∑ j : r,
      ((((∑ k : m, X k i * X k j) - (if i = j then (1 : ℝ) else 0)) •
          ∑ k : m, (X k i • coord k j + X k j • coord k i)) +
        (((∑ k : m, X k i * X k j) - (if i = j then (1 : ℝ) else 0)) •
          ∑ k : m, (X k i • coord k j + X k j • coord k i)))) H =
    (frobeniusDualCLM (infeasibilityGrad X)) H
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, hcoord_apply, ← two_mul, ← mul_assoc]
  rw [frobeniusDualCLM_apply]
  simp only [infeasibilityGrad_def, Matrix.smul_apply, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.transpose_apply, Matrix.one_apply, smul_eq_mul]
  let S : r → r → ℝ := fun i j ↦ (∑ k : m, X k i * X k j) - (if i = j then (1 : ℝ) else 0)
  have hsym : ∀ i j : r, S i j = S j i := fun i j ↦ by
    dsimp only [S]
    rw [show (if i = j then (1 : ℝ) else 0) = if j = i then (1 : ℝ) else 0 from by
      simp only [eq_comm]]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hLHS : ∑ i : r, ∑ j : r, 2 * S i j * ∑ k : m, (X k i * H k j + X k j * H k i) =
      4 * ∑ k : m, ∑ j : r, ∑ i : r, S i j * X k i * H k j := by
    have hstep : ∀ i j : r,
        2 * S i j * ∑ k : m, (X k i * H k j + X k j * H k i) =
          (∑ k : m, 2 * (S i j * X k i * H k j)) + (∑ k : m, 2 * (S j i * X k j * H k i)) := by
      intro i j
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hsym i j]; ring
    simp_rw [hstep, Finset.sum_add_distrib]
    have hswap : ∑ i : r, ∑ j : r, ∑ k : m, 2 * (S j i * X k j * H k i) =
        ∑ i : r, ∑ j : r, ∑ k : m, 2 * (S i j * X k i * H k j) := Finset.sum_comm
    rw [hswap, ← two_mul]
    simp_rw [← Finset.mul_sum]
    rw [← mul_assoc]
    norm_num only
    congr 1
    rw [Finset.sum_comm]
    calc (∑ j : r, ∑ i : r, ∑ k : m, S i j * X k i * H k j)
        = ∑ j : r, ∑ k : m, ∑ i : r, S i j * X k i * H k j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : m, ∑ j : r, ∑ i : r, S i j * X k i * H k j := Finset.sum_comm
  have hRHS : ∑ k : m, ∑ j : r, (4 * ∑ i : r, X k i * S i j) * H k j =
      4 * ∑ k : m, ∑ j : r, ∑ i : r, S i j * X k i * H k j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  exact hLHS.trans hRHS.symm

theorem fderiv_infeasibilityPenalty_apply {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (X H : Matrix m r ℝ) :
    fderiv ℝ (infeasibilityPenalty (m := m) (r := r)) X H = ⟪infeasibilityGrad X, H⟫ := by
  rw [(hasFDerivAt_infeasibilityPenalty X).fderiv, frobeniusDualCLM_eq_inner]

/-- Landing field `Γ(X) = ψ(X) * X + λ • ∇N(X)` (`main.tex` Eq. `(6)`). -/
def landingField {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (lam : ℝ) (G X : Matrix m r ℝ) : Matrix m r ℝ :=
  landingPsi G X * X + lam • infeasibilityGrad X

theorem landingField_def {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (lam : ℝ) (G X : Matrix m r ℝ) :
    landingField lam G X = landingPsi G X * X + lam • infeasibilityGrad X := by rfl

/-- The Riemannian term `ψ(X) * X` and infeasibility gradient `∇N(X)` in the landing field are
exact Frobenius-orthogonal for **every** matrix `X : Matrix m r ℝ` (`main.tex:365`). -/
theorem inner_landingPsi_mul_infeasibilityGrad {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (G X : Matrix m r ℝ) :
    ⟪landingPsi G X * X, infeasibilityGrad X⟫ = 0 := by
  have htr : ∀ A B : Matrix m r ℝ, ⟪A, B⟫ = (Aᵀ * B).trace := fun A B ↦ by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B
  let M : Matrix r r ℝ := Xᵀ * (landingPsi G X)ᵀ * X
  let S : Matrix r r ℝ := Xᵀ * X - 1
  have hM_skew : Mᵀ = -M := by
    dsimp only [M]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose, landingPsi_def, transpose_skewPart, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_assoc, neg_neg]
  have hS_sym : Sᵀ = S := by
    simp [S, Matrix.transpose_sub, Matrix.transpose_mul]
  have hneg : (M * S).trace = -(M * S).trace := by
    calc (M * S).trace
        = ((M * S)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (S * (-M)).trace := by rw [Matrix.transpose_mul, hM_skew, hS_sym]
      _ = -(S * M).trace := by rw [Matrix.mul_neg, Matrix.trace_neg]
      _ = -(M * S).trace := by rw [Matrix.trace_mul_comm]
  rw [htr, infeasibilityGrad_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.transpose_mul, ← Matrix.mul_assoc (Xᵀ * (landingPsi G X)ᵀ) X _]
  change 4 * (M * S).trace = 0
  linarith

/-- On the Stiefel manifold `X ∈ stiefelMatrixSet m r`, the Riemannian term `ψ(X) * X` equals
`(1 / 2) • Matrix.stiefelCanonicalGrad X G` (`main.tex:364`). -/
theorem landingPsi_mul_eq_half_stiefelCanonicalGrad {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq r] {X : Matrix m r ℝ} (hX : X ∈ stiefelMatrixSet m r) (G : Matrix m r ℝ) :
    landingPsi G X * X = (1 / 2 : ℝ) • Matrix.stiefelCanonicalGrad X G := by
  have hXtX : Xᵀ * X = 1 := Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hX)
  rw [landingPsi_def, skewPart_def, Matrix.smul_mul, Matrix.sub_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc G Xᵀ X, hXtX, Matrix.mul_one,
    Matrix.stiefelCanonicalGrad_def]

/-- One step of retraction-free PoLAR fine-tuning (`alg:landing-lora`), parameterized by generic
gradient maps and stateful gradient transformations `transformX`, `transformY`, `transformTheta`. -/
def landingLoRAStep {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r]
    (lam η : ℝ)
    (gradX : Matrix m r ℝ → Matrix n r ℝ → Matrix r r ℝ → Matrix m r ℝ)
    (gradY : Matrix m r ℝ → Matrix n r ℝ → Matrix r r ℝ → Matrix n r ℝ)
    (gradTheta : Matrix m r ℝ → Matrix n r ℝ → Matrix r r ℝ → Matrix r r ℝ)
    (transformX : Matrix m r ℝ → Matrix m r ℝ)
    (transformY : Matrix n r ℝ → Matrix n r ℝ)
    (transformTheta : Matrix r r ℝ → Matrix r r ℝ)
    (X : Matrix m r ℝ) (Y : Matrix n r ℝ) (Θ : Matrix r r ℝ) :
    Matrix m r ℝ × Matrix n r ℝ × Matrix r r ℝ :=
  let γX := landingField lam (gradX X Y Θ) X
  let γY := landingField lam (gradY X Y Θ) Y
  (X - η • transformX γX, Y - η • transformY γY, Θ - η • transformTheta (gradTheta X Y Θ))

theorem landingLoRAStep_def {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r]
    (lam η : ℝ)
    (gradX : Matrix m r ℝ → Matrix n r ℝ → Matrix r r ℝ → Matrix m r ℝ)
    (gradY : Matrix m r ℝ → Matrix n r ℝ → Matrix r r ℝ → Matrix n r ℝ)
    (gradTheta : Matrix m r ℝ → Matrix n r ℝ → Matrix r r ℝ → Matrix r r ℝ)
    (transformX : Matrix m r ℝ → Matrix m r ℝ)
    (transformY : Matrix n r ℝ → Matrix n r ℝ)
    (transformTheta : Matrix r r ℝ → Matrix r r ℝ)
    (X : Matrix m r ℝ) (Y : Matrix n r ℝ) (Θ : Matrix r r ℝ) :
    landingLoRAStep lam η gradX gradY gradTheta transformX transformY transformTheta X Y Θ =
      (X - η • transformX (landingField lam (gradX X Y Θ) X),
        Y - η • transformY (landingField lam (gradY X Y Θ) Y),
        Θ - η • transformTheta (gradTheta X Y Θ)) := by rfl

end LandingField

end Papers.arxiv_2506_03133
